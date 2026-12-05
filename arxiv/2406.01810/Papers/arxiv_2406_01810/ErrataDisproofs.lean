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

public import PaperLib.GroupTheory.PGroup.Frattini
public import PaperLib.GroupTheory.PGroup.MaximalClass
public import Papers.arxiv_2406_01810.GroupStructure
public import Papers.arxiv_2406_01810.ModularInvariants
public import Papers.arxiv_2406_01810.OddPrimeWitnesses

import PaperLib.GroupTheory.PGroup.NormalAbelian
import TauCeti.GroupTheory.PGroup

/-!
# Errata Disproofs and $p = 2$ Derived-Centralizer Contrast

We formalize three companion results for `arXiv:2406.01810v1`:

1. **Proposition 8 proof errata (`arXiv:2406.01810v1`, lines 368–380)**: using the concrete
   $2$-generated finite $3$-group `errataG81` $= \langle (s, c, 1), (s_1, 1, d) \rangle \le
   \mathrm{WitnessK81} \times C_3 \times C_9$ (order $3^7 = 2187$), we verify every standing
   hypothesis of Proposition 8 (including $N = C_G(G'/\Phi(G'))$ abelian of index $3$ and
   $\Phi(N) \ne 1$) while disproving both key proof assertions in lines 368–380:
   * there exists a non-central element of `errataG81` whose cube lies in $Z(G)$, refuting
     the claim that $\Phi(N) - Z(N)$ equals all $p$-th powers of non-central elements;
   * taking $H = \langle h, y \rangle = \mathrm{errataG81}$ with $y = (s_1, 1, d) \in M$ and
     $\Phi(M) \ne 1$, we have $y^3 \notin \Phi(H') = 1$ yet $y^3 = (1, 1, d^3) \in Z(H)$,
     directly refuting the implication $y^p \notin \Phi(H') \implies y^p \notin Z(H)$ (lines
     378–380) and showing $|H' \cap Z(H)| = p$ gives $H' \cap Z(H) \le \Phi(H')$ only inside
     $H'$, not for arbitrary elements of $M$.
2. **Lemma 1(iii) proof erratum (`arXiv:2406.01810v1`, line 212)**: proves the true formula
   $z^2 = (ts)^2 d^2$ (`zElem_sq_eq`) and constructs a concrete parameter witness showing
   $z^2 \ne (ts)^2 c^2$ (`zElem_sq_ne_ts_sq_c_sq`).
3. **Line 387 $p = 2$ contrast**: proves $C_G(G' / \Phi(G')) = G$ and $C_H(H' / \Phi(H')) = H$
   for the $2$-group counterexample groups $G$ and $H$ (`derivedFrattiniCentralizer_groupG_eq_top`,
   `derivedFrattiniCentralizer_groupH_eq_top`), explaining why Proposition 8 does not apply at
   $p = 2$.

## Main declarations

* `Papers.«arxiv-2406.01810».errataG81`,
  `Papers.«arxiv-2406.01810».errataG81_refutes_prop8_proof`: refutation of Proposition 8 proof
  claims (lines 368–380).
* `Papers.«arxiv-2406.01810».zElem_sq_eq`,
  `Papers.«arxiv-2406.01810».zElem_sq_ne_ts_sq_c_sq`: repair and disproof for line 212.
* `Papers.«arxiv-2406.01810».derivedFrattiniCentralizer_groupG_eq_top`,
  `Papers.«arxiv-2406.01810».derivedFrattiniCentralizer_groupH_eq_top`: line 387 $p = 2$ contrast.

## Source correspondence

* `main.tex` (`arXiv:2406.01810v1`):
  * Line 212 (Lemma 1(iii) proof): `zElem_sq_eq`, `zElem_sq_ne_ts_sq_c_sq`.
  * Lines 368–380 (Proposition 8 proof): `errataG81`, `errataG81_refutes_prop8_proof`.
  * Line 387: `derivedFrattiniCentralizer_groupG_eq_top`,
    `derivedFrattiniCentralizer_groupH_eq_top`.

## Formalization notes

* Formalizes disproofs and sharp repairs for the source discrepancies in `arXiv:2406.01810v1`,
  lines 212 and 368–380; see `## Formalization Notes` in `Papers/arxiv-2406.01810/README.md`.
-/

public section

open Subgroup
open scoped commutatorElement IsMulCommutative

namespace Papers.arxiv_2406_01810

/-! ### 1. Disproof of the Proposition 8 Proof Claims (Lines 368–380) -/

section Prop8ProofErrata

/-- Concrete $2$-generated finite $3$-group
`errataG81 = ⟨(s, c, 1), (s_1, 1, d)⟩ ≤ WitnessK81 × C_3 × C_9` satisfying every hypothesis of
Proposition 8 while refuting both claims in lines 368–380 of `arXiv:2406.01810v1`. -/
@[expose] def errataG81 : Subgroup (OddPrimeAmbient WitnessK81 3 1 2) :=
  oddPrimeMaxClassSubgroup s81 s1_81 3 1 2

private lemma zmod3_neg_one : (-1 : ZMod 3) = 2 := by decide

private lemma zmod3_two_ne_zero : (2 : ZMod 3) ≠ 0 := by decide

/-- `errataG81` satisfies every standing hypothesis of Proposition 8 (`IsPGroup 3`, rank $2$,
abelian index-$3$ $N = C_G(G'/\Phi(G'))$, $\Phi(N) \ne 1$, $\Phi(G') = 1$, $|G' \cap Z(G)| = 3$),
while simultaneously refuting both proof assertions in `arXiv:2406.01810v1` (lines 368–380):
1. `x = (s, c, 1)` is non-central in `errataG81`, yet `x^3 = (1, c^3, 1) = 1` lies in
   `Z(errataG81)`, refuting line 368.
2. Taking the generating pair `errataG81 = ⟨h, y⟩` with `y = (s_1, 1, d) ∈ N = M` and `Φ(M) ≠ 1`,
   `y^3 = (1, 1, d^3)` satisfies `y^3 ∉ Φ(errataG81')` yet `y^3 ∈ Z(errataG81)`, directly
   refuting the implication `y^p ∉ Φ(H') → y^p ∉ Z(H)` at lines 379–380. -/
theorem errataG81_refutes_prop8_proof :
    IsPGroup 3 ↥errataG81 ∧
      Group.rank ↥errataG81 = 2 ∧
      (derivedFrattiniCentralizer ↥errataG81).index = 3 ∧
      IsMulCommutative ↥(derivedFrattiniCentralizer ↥errataG81) ∧
      frattini ↥(derivedFrattiniCentralizer ↥errataG81) ≠ ⊥ ∧
      derivedFrattini ↥errataG81 = ⊥ ∧
      Nat.card ↥(commutator ↥errataG81 ⊓ Subgroup.center ↥errataG81) = 3 ∧
      (∃ x : ↥errataG81, x ∉ Subgroup.center ↥errataG81 ∧ x ^ 3 ∈ Subgroup.center ↥errataG81) ∧
      (∃ (h y : ↥errataG81),
        y ∈ derivedFrattiniCentralizer ↥errataG81 ∧
        Subgroup.closure ({h, y} : Set ↥errataG81) = ⊤ ∧
        y ^ 3 ∉ derivedFrattini ↥errataG81 ∧
        y ^ 3 ∈ Subgroup.center ↥errataG81) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hpg : IsPGroup 3 ↥errataG81 := isPGroup_oddPrimeSubgroup_witnessK81 1 2
  have hrank : Group.rank ↥errataG81 = 2 := rank_oddPrimeSubgroup_witnessK81 1 2
  have hdcf := oddPrimeMaxClassSubgroup_derivedFrattiniCentralizer (by decide : Odd 3)
    isMaximalClassPGroup_witnessK81 natCard_witnessK81 le_rfl
    index_and_isMulCommutative_MK81.1 index_and_isMulCommutative_MK81.2 closure_s81_s1_81 1 2
  change derivedFrattiniCentralizer ↥errataG81 = (MK81.prod ⊤).subgroupOf errataG81 ∧
      (derivedFrattiniCentralizer ↥errataG81).index = 3 ∧
      IsMulCommutative ↥(derivedFrattiniCentralizer ↥errataG81) at hdcf
  have hderived : derivedFrattini ↥errataG81 = ⊥ := by
    rw [← Subgroup.map_subtype_inj, Subgroup.map_bot]
    change (derivedFrattini ↥(oddPrimeMaxClassSubgroup s81 s1_81 3 1 2)).map
        (oddPrimeMaxClassSubgroup s81 s1_81 3 1 2).subtype = ⊥
    rw [oddPrimeMaxClassSubgroup_derivedFrattini_eq isMaximalClassPGroup_witnessK81.isPGroup
        closure_s81_s1_81 1 2,
      derivedFrattini_witnessK81]
    exact Subgroup.bot_prod_bot
  let xE : ↥errataG81 := ⟨(s81, Multiplicative.ofAdd (1 : ZMod 3), 1),
    Subgroup.subset_closure (by simp)⟩
  let yE : ↥errataG81 := ⟨(s1_81, 1, Multiplicative.ofAdd (1 : ZMod 9)),
    Subgroup.subset_closure (by simp)⟩
  have hxE_not_center : xE ∉ Subgroup.center ↥errataG81 := by
    intro hx
    have hcomm := Subgroup.mem_center_iff.mp hx yE
    have hK := congrArg (fun u : ↥errataG81 ↦ (u : OddPrimeAmbient WitnessK81 3 1 2).1) hcomm
    change yE.1.1 * xE.1.1 = xE.1.1 * yE.1.1 at hK
    have hcomm_K : s1_81 * s81 = s81 * s1_81 := hK
    have hcomm_elem : ⁅s1_81, s81⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.mpr hcomm_K
    have hcoord : (Multiplicative.toAdd ⁅s1_81, s81⁆.left) 1 = 0 := by
      rw [hcomm_elem]; rfl
    have hcoord_ne : (Multiplicative.toAdd ⁅s1_81, s81⁆.left) 1 ≠ 0 := by
      have hcomm1 : ⁅s1_81, s81⁆ =
          SemidirectProduct.inl (Multiplicative.ofAdd (fun i : Fin 3 ↦
            if i = 1 then (2 : ZMod 3) else 0)) := by
        have hs1 : s1_81 = SemidirectProduct.inl (Multiplicative.ofAdd
            (fun i : Fin 3 ↦ if i = 2 then (1 : ZMod 3) else 0)) := rfl
        have hs : s81 = SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 3)) := rfl
        have hinl_inr : ∀ (n : Multiplicative (Fin 3 → ZMod 3)) (g : Multiplicative (ZMod 3)),
            ⁅(SemidirectProduct.inl n : WitnessK81), SemidirectProduct.inr g⁆ =
              SemidirectProduct.inl (n * (unipotentShiftThreeThreeHom g n)⁻¹) := fun n g ↦ by
          have ha := SemidirectProduct.inl_aut (φ := unipotentShiftThreeThreeHom) g n⁻¹
          rw [map_inv] at ha
          rw [commutatorElement_def, ← map_inv, ← map_inv,
            mul_assoc (SemidirectProduct.inl n), mul_assoc (SemidirectProduct.inl n), ← ha,
            ← map_mul]
        rw [hs1, hs, hinl_inr]
        congr 1; apply Multiplicative.toAdd.injective
        rw [unipotentShiftThreeThreeHom_def, toAdd_mul, toAdd_inv, toAdd_ofAdd, toAdd_ofAdd,
          toAdd_ofAdd]
        funext i
        fin_cases i
        · simp
        · simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, add_zero, mul_one, sub_self,
            zero_add, Fin.mk_one, Pi.add_apply, Pi.neg_apply]
          exact zmod3_neg_one
        · simp
      have hval : (Multiplicative.toAdd ⁅s1_81, s81⁆.left) 1 = (2 : ZMod 3) := by
        rw [hcomm1, SemidirectProduct.left_inl, toAdd_ofAdd]; rfl
      rw [hval]
      exact zmod3_two_ne_zero
    exact hcoord_ne hcoord
  have hxE_cube : xE ^ 3 = 1 := by
    apply Subtype.ext
    refine prod3_ext ?_ ?_ (by simp [xE])
    · exact s81_pow_three
    · change (Multiplicative.ofAdd (1 : ZMod 3)) ^ 3 = 1
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, toAdd_ofAdd, toAdd_one, nsmul_eq_mul, mul_one]
      exact ZMod.natCast_self 3
  have hxE_cube_center : xE ^ 3 ∈ Subgroup.center ↥errataG81 := by
    rw [hxE_cube]; exact one_mem _
  have hyE_mem_N : yE ∈ derivedFrattiniCentralizer ↥errataG81 := by
    rw [hdcf.1, Subgroup.mem_subgroupOf, Subgroup.mem_prod, and_iff_left (Subgroup.mem_top _)]
    change s1_81 ∈ MK81
    rfl
  have hyE_cube_val : (yE ^ 3 : ↥errataG81).1 = (1, 1, Multiplicative.ofAdd (3 : ZMod 9)) := by
    refine prod3_ext ?_ (by simp [yE]) ?_
    · change s1_81 ^ 3 = 1
      exact pow_three_of_mem_MK81 (by rfl : s1_81 ∈ MK81)
    · change (Multiplicative.ofAdd (1 : ZMod 9)) ^ 3 = Multiplicative.ofAdd (3 : ZMod 9)
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, toAdd_ofAdd, toAdd_ofAdd, nsmul_eq_mul, mul_one]
      decide
  have hyE_cube_center : yE ^ 3 ∈ Subgroup.center ↥errataG81 := by
    rw [Subgroup.mem_center_iff]; intro g
    apply Subtype.ext
    have h1 := hyE_cube_val
    change g.1 * (yE ^ 3).1 = (yE ^ 3).1 * g.1
    rw [h1]
    refine prod3_ext (by simp) (by simp) (mul_comm _ _)
  have hyE_cube_ne_one : yE ^ 3 ≠ 1 := fun h ↦ by
    have hv := congrArg (fun u : ↥errataG81 ↦ (u : OddPrimeAmbient WitnessK81 3 1 2).2.2) h
    have hv' : (Multiplicative.ofAdd (1 : ZMod 9)) ^ 3 = 1 := by simpa [yE] using hv
    have hv_ne : (Multiplicative.ofAdd (1 : ZMod 9)) ^ 3 ≠ 1 := by decide
    exact hv_ne hv'
  have hyE_cube_not_df : yE ^ 3 ∉ derivedFrattini ↥errataG81 := by
    rw [hderived, Subgroup.mem_bot]; exact hyE_cube_ne_one
  have hfratN : frattini ↥(derivedFrattiniCentralizer ↥errataG81) ≠ ⊥ := by
    intro hbot
    have h3 : (⟨yE, hyE_mem_N⟩ : ↥(derivedFrattiniCentralizer ↥errataG81)) ^ 3 = 1 :=
      ((hpg.to_subgroup _).frattini_eq_bot_iff.mp hbot).2 _
    exact hyE_cube_ne_one (congrArg Subtype.val h3)
  have hgen : Subgroup.closure ({xE, yE} : Set ↥errataG81) = ⊤ := by
    rw [← Subgroup.map_subtype_inj, Subgroup.map_top, Subgroup.range_subtype, MonoidHom.map_closure]
    simp only [Set.image_insert_eq, Set.image_singleton, Subgroup.coe_subtype, xE, yE]
    rfl
  have hcomm_center_card :
      Nat.card ↥(commutator ↥errataG81 ⊓ Subgroup.center ↥errataG81) = 3 := by
    let Z0 : Subgroup WitnessK81 := Subgroup.zpowers z0_81
    have hz0 := z0_81_mem_center_and_commutator
    let πK : ↥errataG81 →* WitnessK81 :=
      (MonoidHom.fst WitnessK81 _).comp errataG81.subtype
    have hπK_surj : Function.Surjective πK := fun k ↦ by
      have hk :=
        (map_fst_oddPrimeMaxClassSubgroup_eq_top 3 1 2 closure_s81_s1_81).symm ▸ mem_top k
      obtain ⟨g, hg, rfl⟩ := hk
      exact ⟨⟨g, hg⟩, rfl⟩
    have hZ0_mem_E : (z0_81, (1 : Multiplicative (ZMod 3)), (1 : Multiplicative (ZMod 9))) ∈
        (commutator ↥errataG81).map errataG81.subtype := by
      change _ ∈ (commutator ↥(oddPrimeMaxClassSubgroup s81 s1_81 3 1 2)).map
        (oddPrimeMaxClassSubgroup s81 s1_81 3 1 2).subtype
      rw [oddPrimeMaxClassSubgroup_commutator s81 s1_81 3 1 2 closure_s81_s1_81]
      exact ⟨hz0.2.1, rfl⟩
    obtain ⟨zE, hzE_comm, hzE_eq⟩ := hZ0_mem_E
    have hzE_val : zE.1 = (z0_81, (1 : Multiplicative (ZMod 3)), (1 : Multiplicative (ZMod 9))) :=
      hzE_eq
    have hzE_center : zE ∈ Subgroup.center ↥errataG81 := by
      rw [Subgroup.mem_center_iff]; intro g
      apply Subtype.ext
      change g.1 * zE.1 = zE.1 * g.1
      rw [hzE_val]
      exact prod3_ext (Subgroup.mem_center_iff.mp hz0.1 g.1.1) (by simp) (by simp)
    have hle_zpow : Subgroup.zpowers zE ≤ commutator ↥errataG81 ⊓ Subgroup.center ↥errataG81 :=
      Subgroup.zpowers_le.mpr ⟨hzE_comm, hzE_center⟩
    have hmap_inf :
        (commutator ↥errataG81 ⊓ Subgroup.center ↥errataG81).map πK ≤
          commutator WitnessK81 ⊓ Subgroup.center WitnessK81 := by
      rintro k ⟨u, ⟨huC, huZ⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · have hmap_eq : (commutator ↥errataG81).map πK = commutator WitnessK81 := by
          rw [_root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator,
            Subgroup.map_top_of_surjective πK hπK_surj]
        rw [← hmap_eq]
        exact ⟨u, huC, rfl⟩
      · change πK u ∈ Subgroup.center WitnessK81
        rw [Subgroup.mem_center_iff]; intro w
        obtain ⟨g, rfl⟩ := hπK_surj w
        have hg := congrArg πK (Subgroup.mem_center_iff.mp huZ g)
        simpa only [map_mul] using hg
    have hK_inf_card : Nat.card ↥(commutator WitnessK81 ⊓ Subgroup.center WitnessK81) = 3 := by
      have hZ_le_K' : Subgroup.center WitnessK81 ≤ commutator WitnessK81 := by
        have hz_le : Subgroup.zpowers z0_81 ≤ Subgroup.center WitnessK81 :=
          Subgroup.zpowers_le.mpr hz0.1
        have hord_z0 : orderOf z0_81 = 3 := by
          have hdvd : orderOf z0_81 ∣ 3 :=
            orderOf_dvd_iff_pow_eq_one.mpr (pow_three_of_mem_MK81 (by rfl : z0_81 ∈ MK81))
          exact (Nat.prime_three.eq_one_or_self_of_dvd _ hdvd).resolve_left
            (by rw [orderOf_eq_one_iff]; exact hz0.2.2)
        have hcard_z : Nat.card ↥(Subgroup.zpowers z0_81) = 3 := by
          rw [Nat.card_zpowers, hord_z0]
        have hcard_Z : Nat.card ↥(Subgroup.center WitnessK81) = 3 :=
          isMaximalClassPGroup_witnessK81.natCard_center
        have heq_Z : Subgroup.zpowers z0_81 = Subgroup.center WitnessK81 :=
          Subgroup.eq_of_le_of_card_ge hz_le (by rw [hcard_z, hcard_Z])
        rw [← heq_Z, Subgroup.zpowers_le]
        exact hz0.2.1
      rw [inf_of_le_right hZ_le_K']
      exact isMaximalClassPGroup_witnessK81.natCard_center
    have hzE_ord : orderOf zE = 3 := by
      have h1 : orderOf zE = orderOf z0_81 := by
        rw [← orderOf_injective errataG81.subtype Subtype.coe_injective]
        change orderOf zE.1 = orderOf z0_81
        rw [hzE_val]
        rw [Prod.orderOf, Prod.orderOf, orderOf_one, orderOf_one, Nat.lcm_one_right,
          Nat.lcm_one_right]
      rw [h1]
      have hdvd : orderOf z0_81 ∣ 3 :=
        orderOf_dvd_iff_pow_eq_one.mpr (pow_three_of_mem_MK81 (by rfl : z0_81 ∈ MK81))
      exact (Nat.prime_three.eq_one_or_self_of_dvd _ hdvd).resolve_left
        (by rw [orderOf_eq_one_iff]; exact hz0.2.2)
    have hinj :
        Function.Injective
          (fun x : ↥(commutator ↥errataG81 ⊓ Subgroup.center ↥errataG81) ↦ πK x.1) := by
      intro a b hab
      have ha_map : a.1.1 ∈ (commutator ↥errataG81).map errataG81.subtype := ⟨a.1, a.2.1, rfl⟩
      have hb_map : b.1.1 ∈ (commutator ↥errataG81).map errataG81.subtype := ⟨b.1, b.2.1, rfl⟩
      change _ ∈ (commutator ↥(oddPrimeMaxClassSubgroup s81 s1_81 3 1 2)).map
        (oddPrimeMaxClassSubgroup s81 s1_81 3 1 2).subtype at ha_map hb_map
      rw [oddPrimeMaxClassSubgroup_commutator s81 s1_81 3 1 2 closure_s81_s1_81,
        Subgroup.mem_prod] at ha_map hb_map
      have ha12 : a.1.1.2 = (1, 1) := ha_map.2
      have hb12 : b.1.1.2 = (1, 1) := hb_map.2
      apply Subtype.ext; apply Subtype.ext
      exact Prod.ext hab (ha12.trans hb12.symm)
    have hcard_le :
        Nat.card ↥(commutator ↥errataG81 ⊓ Subgroup.center ↥errataG81) ≤ 3 := by
      have hle_img :
          Nat.card ↥(commutator ↥errataG81 ⊓ Subgroup.center ↥errataG81) ≤
            Nat.card ↥((commutator ↥errataG81 ⊓ Subgroup.center ↥errataG81).map πK) := by
        let e : ↥(commutator ↥errataG81 ⊓ Subgroup.center ↥errataG81) ≃
            ↥((commutator ↥errataG81 ⊓ Subgroup.center ↥errataG81).map πK) :=
          Equiv.ofBijective
            (fun x ↦ ⟨πK x.1, x.1, x.2, rfl⟩)
            ⟨fun a b h ↦ hinj (congrArg Subtype.val h),
              fun ⟨k, u, hu, hku⟩ ↦ ⟨⟨u, hu⟩, Subtype.ext hku⟩⟩
        rw [Nat.card_congr e]
      exact hle_img.trans ((Subgroup.card_le_of_le hmap_inf).trans_eq hK_inf_card)
    have hcard_ge :
        3 ≤ Nat.card ↥(commutator ↥errataG81 ⊓ Subgroup.center ↥errataG81) := by
      calc 3 = Nat.card ↥(Subgroup.zpowers zE) := by rw [Nat.card_zpowers, hzE_ord]
        _ ≤ Nat.card ↥(commutator ↥errataG81 ⊓ Subgroup.center ↥errataG81) :=
          Subgroup.card_le_of_le hle_zpow
    exact le_antisymm hcard_le hcard_ge
  exact ⟨hpg, hrank, hdcf.2.1, hdcf.2.2, hfratN, hderived, hcomm_center_card,
    ⟨xE, hxE_not_center, hxE_cube_center⟩,
    ⟨xE, yE, hyE_mem_N, hgen, hyE_cube_not_df, hyE_cube_center⟩⟩

end Prop8ProofErrata

/-! ### 2. Lemma 1(iii) Line 212 Proof Repair and Disproof (`z^2 ≠ (ts)^2 c^2`) -/

section Lemma1Line212

/-- True identity for $z^2$ in $P = K \times C \times D$ (`main.tex` line 212 repair):
$z^2 = (ts)^2 d^2$. -/
theorem zElem_sq_eq (k m n : ℕ) :
    zElem k m n ^ 2 = (tElem k m n * sElem k m n) ^ 2 * dElem k m n ^ 2 := by
  refine prod3_ext ?_ ?_ ?_ <;> simp [sq]

/-- Concrete witness refuting the literal line 212 misprint $z^2 = (ts)^2 c^2$ in
`arXiv:2406.01810v1` for $k = 3, m = 3, n = 4$: $z^2 = (ts)^2 d^2 \ne (ts)^2 c^2$. -/
theorem zElem_sq_ne_ts_sq_c_sq :
    zElem 3 3 4 ^ 2 ≠ (tElem 3 3 4 * sElem 3 3 4) ^ 2 * cElem 3 3 4 ^ 2 := by
  intro h
  have hc := congrArg (fun g : AmbientGroup 3 3 4 ↦ g.2.1) h
  have h1 : (1 : Multiplicative (ZMod 16)) = cGen 4 ^ 2 := by
    simpa [zElem_eq, tElem_mul_sElem, rElem_eq, cElem_eq, sq] using hc
  have h2 : (cGen 4 ^ 2) ≠ 1 := by
    have hord := orderOf_cGen_sq (n := 4) (by decide)
    intro heq
    rw [heq, orderOf_one] at hord
    exact absurd hord (by decide)
  exact h2 h1.symm

end Lemma1Line212

/-! ### 3. Line 387 $p = 2$ Contrast: $C_G(G' / \Phi(G')) = G$ and $C_H(H' / \Phi(H')) = H$ -/

section P2Contrast

private lemma derivedFrattiniCentralizer_subgroup_eq_top_of_commutator {k m n : ℕ}
    (S : Subgroup (AmbientGroup k m n))
    (hcommS : (commutator ↥S).map S.subtype = Subgroup.zpowers ((tElem k m n * sElem k m n) ^ 2)) :
    derivedFrattiniCentralizer ↥S = ⊤ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hk0 : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
  have hm0 : NeZero (2 ^ m) := ⟨pow_ne_zero m (by decide)⟩
  have hn0 : NeZero (2 ^ n) := ⟨pow_ne_zero n (by decide)⟩
  have hS_pg : IsPGroup 2 ↥S := (isPGroup_ambientGroup k m n).to_subgroup S
  let r2 : AmbientGroup k m n := (tElem k m n * sElem k m n) ^ 2
  have hr2_eq : r2 = (DihedralGroup.r (2 : ZMod (2 ^ k)), (1 : C n), (1 : D m)) := by
    refine prod3_ext ?_ (by simp [r2]) (by simp [r2])
    change (tK k * sK k) ^ 2 = DihedralGroup.r (2 : ZMod (2 ^ k))
    rw [tK_mul_sK, rK_def, sq, DihedralGroup.r_mul_r]
    exact congrArg DihedralGroup.r (by norm_num)
  have hr2_mem : r2 ∈ (commutator ↥S).map S.subtype := hcommS ▸ Subgroup.mem_zpowers r2
  obtain ⟨r2S, hr2S_mem, hr2S_val⟩ := hr2_mem
  have hr2C_gen :
      ∀ u : ↥(commutator ↥S), u ∈ Subgroup.zpowers (⟨r2S, hr2S_mem⟩ : ↥(commutator ↥S)) := by
    intro u
    have hu_map : u.1.1 ∈ (commutator ↥S).map S.subtype := ⟨u.1, u.2, rfl⟩
    rw [hcommS, Subgroup.mem_zpowers_iff] at hu_map
    obtain ⟨j, hj⟩ := hu_map
    refine ⟨j, Subtype.ext (Subtype.ext ?_)⟩
    change (r2S ^ j).1 = u.1.1
    rw [Subgroup.coe_zpow]
    change (S.subtype r2S) ^ j = u.1.1
    rw [hr2S_val]
    exact hj
  have hS'_cyc : IsCyclic ↥(commutator ↥S) := ⟨⟨⟨r2S, hr2S_mem⟩, hr2C_gen⟩⟩
  have hS'_comm : IsMulCommutative ↥(commutator ↥S) := hS'_cyc.isMulCommutative
  have hfrat_S' :
      frattini ↥(commutator ↥S) =
        (Subgroup.zpowers (⟨r2S, hr2S_mem⟩ : ↥(commutator ↥S))).agemo 2 1 := by
    have hS'_pg : IsPGroup 2 ↥(commutator ↥S) := hS_pg.to_subgroup (commutator ↥S)
    have htop_eq :
        Subgroup.zpowers (⟨r2S, hr2S_mem⟩ : ↥(commutator ↥S)) = ⊤ := by
      rw [eq_top_iff]; intro u _; exact hr2C_gen u
    rw [hS'_pg.frattini_eq_top_agemo_one, htop_eq]
  rw [eq_top_iff]; intro g _
  rw [mem_derivedFrattiniCentralizer_iff]; intro u hu
  have hu_gen := hr2C_gen ⟨u, hu⟩
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hu_gen
  have hgr2 : ⁅g, r2S⁆ ∈ derivedFrattini ↥S := by
    rw [mem_derivedFrattini_iff]
    refine ⟨Subgroup.commutator_mem_commutator (mem_top g) (mem_top r2S), ?_⟩
    rw [hfrat_S', Subgroup.mem_agemo_iff_exists_pow]
    have hconj_or : g.1 * r2 * g.1⁻¹ = r2 ∨ g.1 * r2 * g.1⁻¹ = r2⁻¹ := by
      have h1 : g.1 * r2 * g.1⁻¹ =
          (g.1.1 * r2.1 * g.1.1⁻¹, (1 : C n), (1 : D m)) := by
        refine prod3_ext rfl ?_ ?_
        · simp [hr2_eq]
        · simp [hr2_eq]
      cases hg1 : g.1.1 with
      | r i =>
        left
        rw [h1, hr2_eq, hg1]
        refine prod3_ext ?_ rfl rfl
        simp
      | sr i =>
        right
        rw [h1, hr2_eq, hg1]
        refine prod3_ext ?_ (by simp) (by simp)
        simp
    rcases hconj_or with h | h
    · have hcomm1 : ⁅g, r2S⁆ = 1 := by
        apply Subtype.ext
        change g.1 * r2S.1 * g.1⁻¹ * r2S.1⁻¹ = 1
        have hval : r2S.1 = r2 := hr2S_val
        rw [hval, h, mul_inv_cancel]
      refine ⟨1, one_mem _, ?_⟩
      apply Subtype.ext
      change (1 : ↥S) ^ (2 ^ 1 : ℕ) = ⁅g, r2S⁆
      rw [one_pow, hcomm1]
    · have hcomm_inv : ⁅g, r2S⁆ = r2S ^ (-2 : ℤ) := by
        apply Subtype.ext
        rw [Subgroup.coe_zpow]
        change g.1 * r2S.1 * g.1⁻¹ * r2S.1⁻¹ = r2S.1 ^ (-2 : ℤ)
        have hval : r2S.1 = r2 := hr2S_val
        rw [hval, h, show r2⁻¹ * r2⁻¹ = r2 ^ (-2 : ℤ) by
          rw [zpow_neg, zpow_two, mul_inv_rev]]
      have hmem_inv : (⟨r2S⁻¹, inv_mem hr2S_mem⟩ : ↥(commutator ↥S)) ∈
          Subgroup.zpowers (⟨r2S, hr2S_mem⟩ : ↥(commutator ↥S)) :=
        ⟨-1, Subtype.ext (by simp)⟩
      refine ⟨⟨r2S⁻¹, inv_mem hr2S_mem⟩, hmem_inv, ?_⟩
      apply Subtype.ext
      change r2S⁻¹ ^ (2 ^ 1 : ℕ) = ⁅g, r2S⁆
      rw [pow_one, hcomm_inv, inv_pow, ← zpow_natCast, ← zpow_neg]
      rfl
  let π := QuotientGroup.mk' (derivedFrattini ↥S)
  have hπ_comm : π g * π r2S = π r2S * π g := by
    have h1 : QuotientGroup.mk' (derivedFrattini ↥S) ⁅g, r2S⁆ = 1 :=
      (QuotientGroup.eq_one_iff _).mpr hgr2
    change π ⁅g, r2S⁆ = 1 at h1
    rw [commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv] at h1
    exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp h1)
  have hu_eq : u = r2S ^ j := congrArg Subtype.val hj.symm
  rw [← QuotientGroup.eq_one_iff]
  change QuotientGroup.mk' (derivedFrattini ↥S) ⁅g, u⁆ = 1
  change π ⁅g, u⁆ = 1
  rw [hu_eq, commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv, map_zpow,
    (Commute.zpow_right hπ_comm j).eq]
  group

/-- Contrast at $p = 2$ (`main.tex`, line 387): for the $2$-group counterexample $G$,
$C_G(G' / \Phi(G')) = G$. -/
theorem derivedFrattiniCentralizer_groupG_eq_top (k m n : ℕ) :
    derivedFrattiniCentralizer ↥(groupG k m n) = ⊤ :=
  derivedFrattiniCentralizer_subgroup_eq_top_of_commutator (groupG k m n)
    (map_subtype_commutator_groupG k m n)

/-- Contrast at $p = 2$ (`main.tex`, line 387): for the $2$-group counterexample $H$,
$C_H(H' / \Phi(H')) = H$. -/
theorem derivedFrattiniCentralizer_groupH_eq_top (k m n : ℕ) :
    derivedFrattiniCentralizer ↥(groupH k m n) = ⊤ :=
  derivedFrattiniCentralizer_subgroup_eq_top_of_commutator (groupH k m n)
    (map_subtype_commutator_groupH k m n)

end P2Contrast

end Papers.arxiv_2406_01810

end
