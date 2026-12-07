module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Czesław Bagiński, Kamil Zabielski, "The
   Modular Isomorphism Problem – the alternative perspective on counterexamples",
   arXiv:2406.01810 (v2), https://arxiv.org/abs/2406.01810, DOI:
   https://doi.org/10.1016/j.jpaa.2024.107826. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.PGroup.Frattini
public import PaperLib.GroupTheory.PGroup.MaximalClass
public import Mathlib.GroupTheory.SemidirectProduct
public import Papers.arxiv_2406_01810.GroupStructure
public import Papers.arxiv_2406_01810.OddPrimeObstruction

import PaperLib.GroupTheory.PGroup.MaximalClassBlackburn
import PaperLib.GroupTheory.PGroup.NormalAbelian
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.GroupTheory.PGroup

/-!
# Odd-Prime Construction and Concrete $p = 3$ Joint Non-Vacuity Witness

We formalize the general Section 2 $p > 2$ construction of Bagiński and Zabielski
(`arXiv:2406.01810v2`, lines 333–339) together with an explicit concrete $p = 3$ joint
non-vacuity witness (`WitnessK81`, `witnessG81`):

1. **General Section 2 $p > 2$ construction (`main.tex`, lines 333–339)**: given an odd prime
   $p$, a maximal-class $p$-group $K = \langle s, s_1 \rangle$ with an abelian subgroup $M_K$ of
   index $p$ and nilpotency class $c \ge 3$ ($|K| = p^{c+1}$), and cyclic groups $C = C_{p^m}$
   and $D = C_{p^n}$ ($m, n \ge 0$), the subgroup `oddPrimeMaxClassSubgroup`
   $G = \langle (s, c, 1), (s_1, 1, d) \rangle \le K \times C \times D$ satisfies
   $G' = K' \times 1 \times 1$, $\Phi(G') = \Phi(K') \times 1 \times 1$, and
   `IsMulCommutative ↥(derivedFrattiniCentralizer G)` with index $p$.
2. **Concrete $p = 3$ joint non-vacuity witness**: an explicit maximal-class $3$-group
   `WitnessK81` $= (\mathbb{Z}/3\mathbb{Z})^3 \rtimes \mathbb{Z}/3\mathbb{Z}$ of order $81$ and
   nilpotency class $3$ embedded into `WitnessK81 × C_27 × C_3` (`witnessG81`), verifying every
   hypothesis of the Section 2 construction and Proposition 8 simultaneously
   (`witnessG81_satisfies_prop8`).

See `Papers/arxiv-2406.01810/ErrataDisproofs.lean` for the compiling errata disproofs and line 387
$p = 2$ contrast.

## Main declarations

* `Papers.«arxiv-2406.01810».oddPrimeMaxClassSubgroup`,
  `Papers.«arxiv-2406.01810».oddPrimeMaxClassSubgroup_commutator`,
  `Papers.«arxiv-2406.01810».derivedFrattiniCentralizer_eq_of_isMaximalClassPGroup`,
  `Papers.«arxiv-2406.01810».oddPrimeMaxClassSubgroup_derivedFrattiniCentralizer`:
  general Section 2 $p > 2$ construction and abelian index-$p$ centralizer.
* `Papers.«arxiv-2406.01810».WitnessK81`, `Papers.«arxiv-2406.01810».witnessG81`,
  `Papers.«arxiv-2406.01810».witnessG81_satisfies_prop8`:
  concrete $p = 3$ joint non-vacuity witness.

## Source correspondence

* `main.tex` (`arXiv:2406.01810v2`), lines 333–339:
  `oddPrimeMaxClassSubgroup`, `oddPrimeMaxClassSubgroup_commutator`,
  `derivedFrattiniCentralizer_eq_of_isMaximalClassPGroup`,
  `oddPrimeMaxClassSubgroup_derivedFrattiniCentralizer`, `WitnessK81`, `witnessG81`,
  `witnessG81_satisfies_prop8`.

## Formalization notes

None (see `Papers/arxiv-2406.01810/ErrataDisproofs.lean` for compiling disproofs of the source
errata in lines 212 and 368–380).
-/

public section

open Subgroup
open scoped commutatorElement IsMulCommutative

namespace Papers.arxiv_2406_01810

/-! ### 1. General Section 2 $p > 2$ Maximal-Class Product Construction -/

section OddPrimeConstruction

/-- Ambient product $K \times C_{p^m} \times C_{p^n}$ for the Section 2 $p > 2$ construction. -/
abbrev OddPrimeAmbient (K : Type*) (p m n : ℕ) : Type _ :=
  K × Multiplicative (ZMod (p ^ m)) × Multiplicative (ZMod (p ^ n))

/-- Subgroup $G = \langle (s, c, 1), (s_1, 1, d) \rangle \le K \times C_{p^m} \times C_{p^n}$. -/
@[expose] def oddPrimeMaxClassSubgroup {K : Type*} [Group K] (s s₁ : K) (p m n : ℕ) :
    Subgroup (OddPrimeAmbient K p m n) :=
  Subgroup.closure
    { (s, Multiplicative.ofAdd (1 : ZMod (p ^ m)), (1 : Multiplicative (ZMod (p ^ n)))),
      (s₁, (1 : Multiplicative (ZMod (p ^ m))), Multiplicative.ofAdd (1 : ZMod (p ^ n))) }

/-- Unfolding equation for `oddPrimeMaxClassSubgroup`. -/
theorem oddPrimeMaxClassSubgroup_def {K : Type*} [Group K] (s s₁ : K) (p m n : ℕ) :
    oddPrimeMaxClassSubgroup s s₁ p m n = Subgroup.closure
      { (s, Multiplicative.ofAdd (1 : ZMod (p ^ m)), (1 : Multiplicative (ZMod (p ^ n)))),
        (s₁, (1 : Multiplicative (ZMod (p ^ m))), Multiplicative.ofAdd (1 : ZMod (p ^ n))) } :=
  rfl

private lemma map_fst_oddPrimeMaxClassSubgroup {K : Type*} [Group K] {s s₁ : K} (p m n : ℕ)
    (hgen : Subgroup.closure ({s, s₁} : Set K) = ⊤) :
    (oddPrimeMaxClassSubgroup s s₁ p m n).map (MonoidHom.fst K _) = ⊤ := by
  rw [eq_top_iff, ← hgen, Subgroup.closure_le]
  rintro k (rfl | rfl)
  · exact ⟨_, Subgroup.subset_closure (Set.mem_insert _ _), rfl⟩
  · exact ⟨_, Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl), rfl⟩

/-- The commutator subgroup of $G = \langle (s, c, 1), (s_1, 1, d) \rangle$ satisfies
$G' = K' \times 1 \times 1$ whenever $K = \langle s, s_1 \rangle$. -/
theorem oddPrimeMaxClassSubgroup_commutator {K : Type*} [Group K] (s s₁ : K) (p m n : ℕ)
    (hgen : Subgroup.closure ({s, s₁} : Set K) = ⊤) :
    (commutator ↥(oddPrimeMaxClassSubgroup s s₁ p m n)).map
        (oddPrimeMaxClassSubgroup s s₁ p m n).subtype =
      (commutator K).prod ⊥ := by
  let G := oddPrimeMaxClassSubgroup s s₁ p m n
  let πK : G →* K := (MonoidHom.fst K _).comp G.subtype
  have hπ_surj : Function.Surjective πK := fun k ↦ by
    have hk : k ∈ G.map (MonoidHom.fst K _) :=
      (map_fst_oddPrimeMaxClassSubgroup p m n hgen).symm ▸ mem_top k
    obtain ⟨g, hg, rfl⟩ := hk
    exact ⟨⟨g, hg⟩, rfl⟩
  have hmap_comm : (commutator ↥G).map πK = commutator K := by
    rw [_root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator,
      Subgroup.map_top_of_surjective _ hπ_surj]
  have hle_prod : (commutator ↥G).map G.subtype ≤ (commutator K).prod ⊥ := by
    rw [Subgroup.map_le_iff_le_comap, _root_.commutator_def, Subgroup.commutator_le]
    intro a _ b _
    rw [Subgroup.mem_comap, map_commutatorElement]
    exact ⟨Subgroup.commutator_mem_commutator (mem_top _) (mem_top _),
      Prod.ext (by simp [commutatorElement_def]) (by simp [commutatorElement_def])⟩
  refine le_antisymm hle_prod ?_
  rintro ⟨k, c₁, c₂⟩ ⟨hk, hc12⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc12
  have hk_map : k ∈ (commutator ↥G).map πK := hmap_comm.symm ▸ hk
  obtain ⟨u, hu, rfl⟩ := hk_map
  have hu' : u.1 ∈ (commutator ↥G).map G.subtype := ⟨u, hu, rfl⟩
  obtain ⟨-, hcd⟩ := hle_prod hu'
  obtain ⟨h1, h2⟩ := Prod.mk.inj hcd
  change (u.1.1, (1 : Multiplicative (ZMod (p ^ m))), (1 : Multiplicative (ZMod (p ^ n)))) ∈ _
  rwa [← h1, ← h2]

private lemma one_add_pow_eq_sum_range' {R : Type*} [Ring R] (d : R) (n : ℕ) :
    (1 + d) ^ n = ∑ m ∈ Finset.range (n + 1), n.choose m • d ^ m := by
  rw [add_comm 1 d, (Commute.one_right d).add_pow n]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [one_pow, mul_one, ← nsmul_eq_mul']

/-- For an odd prime $p$, in a maximal-class $p$-group $K$ of order $p^{n_K}$ ($n_K \ge 4$) with
an abelian index-$p$ subgroup $M_K$, the derived-Frattini centralizer $C_K(K' / \Phi(K'))$ equals
$M_K$. -/
theorem derivedFrattiniCentralizer_eq_of_isMaximalClassPGroup {K : Type*} [Group K] {p : ℕ}
    [hp : Fact p.Prime] (hp_odd : Odd p) (hK : IsMaximalClassPGroup p K) {nK : ℕ}
    (hKcard : Nat.card K = p ^ nK) (hnK : 4 ≤ nK) {MK : Subgroup K} (hMK_idx : MK.index = p)
    (hMK_comm : IsMulCommutative ↥MK) :
    derivedFrattiniCentralizer K = MK := by
  have : Finite K := hK.finite
  have : Group.IsNilpotent K := hK.isNilpotent
  have hp3 : 3 ≤ p := by obtain ⟨t, rfl⟩ := hp_odd; have := hp.out.two_le; omega
  have hMK_norm : MK.Normal :=
    (hK.isPGroup.normal_and_index_eq_prime_of_isCoatom
      (Subgroup.isCoatom_of_index_prime (hMK_idx ▸ hp.out))).1
  have hMK_cyc : IsCyclic (K ⧸ MK) :=
    isCyclic_of_prime_card (p := p) (MK.index_eq_card.symm.trans hMK_idx)
  have hK'_le_MK : commutator K ≤ MK :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mp hMK_cyc.isMulCommutative
  have hMK_le_dcf : MK ≤ derivedFrattiniCentralizer K := fun m hm ↦ by
    rw [mem_derivedFrattiniCentralizer_iff]
    intro u hu
    have hcomm1 : ⁅m, u⁆ = 1 :=
      commutatorElement_eq_one_iff_mul_comm.mpr
        (congrArg Subtype.val (hMK_comm.is_comm.comm ⟨m, hm⟩ ⟨u, hK'_le_MK hu⟩))
    rw [hcomm1]
    exact one_mem _
  have hdcf_ne_top : derivedFrattiniCentralizer K ≠ ⊤ := by
    intro htop
    have hg2_le_frat : (⊤ : Subgroup K).lowerCentralSeries 2 ≤ derivedFrattini K := by
      rw [Subgroup.lowerCentralSeries_succ, Subgroup.top_lowerCentralSeries_one,
        Subgroup.commutator_comm, Subgroup.commutator_le]
      intro k _ u hu
      exact mem_derivedFrattiniCentralizer_iff.mp (htop.symm ▸ mem_top k) u hu
    have hK'_pg : IsPGroup p ↥(commutator K) := hK.isPGroup.to_subgroup _
    have hK'_comm : IsMulCommutative ↥(commutator K) := ⟨⟨fun a b ↦ Subtype.ext <| by
      simpa only [Subgroup.coe_mul] using congrArg Subtype.val
        (hMK_comm.is_comm.comm (⟨a.1, hK'_le_MK a.2⟩ : ↥MK) ⟨b.1, hK'_le_MK b.2⟩)⟩⟩
    have hg2_card : Nat.card ↥((⊤ : Subgroup K).lowerCentralSeries 2) = p ^ (nK - 3) :=
      hK.natCard_lowerCentralSeries hKcard (by decide) (by omega)
    have hK'_card : Nat.card ↥(commutator K) = p ^ (nK - 2) :=
      hK.natCard_commutator hKcard
    let ΦK' : Subgroup ↥(commutator K) := frattini ↥(commutator K)
    have hg2_le_K' : (⊤ : Subgroup K).lowerCentralSeries 2 ≤ commutator K := by
      rw [← Subgroup.top_lowerCentralSeries_one]
      exact (⊤ : Subgroup K).lowerCentralSeries_antitone (by decide)
    have hg2_sub_le : ((⊤ : Subgroup K).lowerCentralSeries 2).subgroupOf (commutator K) ≤ ΦK' := by
      rintro ⟨x, hx⟩ hxg2
      obtain ⟨_, hxfr⟩ := mem_derivedFrattini_iff.mp (hg2_le_frat hxg2)
      exact hxfr
    have hg2_sub_card :
        Nat.card ↥(((⊤ : Subgroup K).lowerCentralSeries 2).subgroupOf (commutator K)) =
          p ^ (nK - 3) := by
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hg2_le_K').toEquiv, hg2_card]
    have hg2_le_card : p ^ (nK - 3) ≤ Nat.card ↥ΦK' :=
      hg2_sub_card ▸ Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le hg2_sub_le)
    have hquot_card_le : Nat.card (↥(commutator K) ⧸ ΦK') ≤ p := by
      have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup ΦK'
      rw [hK'_card, show p ^ (nK - 2) = p * p ^ (nK - 3) by
        rw [← pow_succ', show nK - 3 + 1 = nK - 2 by omega]] at hmul
      by_contra! hgt
      have hlt : p * p ^ (nK - 3) < Nat.card (↥(commutator K) ⧸ ΦK') * Nat.card ↥ΦK' :=
        calc p * p ^ (nK - 3) < Nat.card (↥(commutator K) ⧸ ΦK') * p ^ (nK - 3) :=
              Nat.mul_lt_mul_of_pos_right hgt (pow_pos hp.out.pos _)
          _ ≤ Nat.card (↥(commutator K) ⧸ ΦK') * Nat.card ↥ΦK' :=
              Nat.mul_le_mul_left _ hg2_le_card
      omega
    have hK'_cyc : IsCyclic ↥(commutator K) :=
      hK'_pg.isCyclic_iff_natCard_quotient_frattini_le.mpr hquot_card_le
    have hMK_ne_top : MK ≠ ⊤ := fun h ↦ by
      rw [h, Subgroup.index_top] at hMK_idx; exact hp.out.ne_one hMK_idx.symm
    obtain ⟨s, -, hs_not⟩ : ∃ s ∈ (⊤ : Subgroup K), s ∉ MK := by
      by_contra! hall; exact hMK_ne_top (eq_top_iff.mpr hall)
    have hK_sup : MK ⊔ Subgroup.zpowers s = ⊤ :=
      (Subgroup.isCoatom_of_index_prime (hMK_idx ▸ hp.out)).2 _
        (lt_of_le_of_ne le_sup_left fun h ↦ hs_not (le_sup_right.trans h.symm.le (mem_zpowers s)))
    let τ_mul : ↥MK →* ↥MK :=
      { toFun := fun m ↦ ⟨s * m.1 * s⁻¹, hMK_norm.conj_mem m.1 m.2 s⟩
        map_one' := by ext; simp
        map_mul' := fun a b ↦ by ext; simp [mul_assoc] }
    let τ : Module.End ℤ (Additive ↥MK) := τ_mul.toAdditive.toIntLinearMap
    let δ : Module.End ℤ (Additive ↥MK) := τ - 1
    have hδ_apply : ∀ m : ↥MK, (Additive.toMul (δ (Additive.ofMul m))).1 = ⁅s, m.1⁆ := fun m ↦ by
      have hsub : δ (Additive.ofMul m) = τ (Additive.ofMul m) - Additive.ofMul m := rfl
      rw [hsub, toMul_sub, div_eq_mul_inv]
      change (s * m.1 * s⁻¹) * m.1⁻¹ = ⁅s, m.1⁆
      simp [commutatorElement_def, mul_assoc]
    have hδ_mem_comm : ∀ m : ↥MK, (Additive.toMul (δ (Additive.ofMul m))).1 ∈ commutator K :=
      fun m ↦ by rw [hδ_apply]; exact Subgroup.commutator_mem_commutator (mem_top s) (mem_top m.1)
    let R_sub : Subgroup ↥MK := δ.toAddMonoidHom.range.toSubgroup
    let R : Subgroup K := R_sub.map MK.subtype
    have hR_le_K' : R ≤ commutator K := by
      rw [Subgroup.map_le_iff_le_comap]
      rintro m ⟨x, hx⟩
      have hx' : (Additive.toMul (δ x)).1 = m.1 :=
        congrArg (fun a : Additive ↥MK ↦ (Additive.toMul a).1) hx
      rw [Subgroup.mem_comap, Subgroup.coe_subtype, ← hx']
      exact hδ_mem_comm (Additive.toMul x)
    have hR_le_MK : R ≤ MK := hR_le_K'.trans hK'_le_MK
    have hR_norm : R.Normal := by
      refine ⟨fun r hr g ↦ ?_⟩
      have hle : MK ⊔ Subgroup.zpowers s ≤ Subgroup.normalizer (R : Set K) := by
        rw [sup_le_iff]
        refine ⟨fun u hu ↦ Subgroup.mem_normalizer_iff.mpr fun w ↦ ?_,
          fun u ⟨k, hk⟩ ↦ ?_⟩
        · have hw : ∀ v ∈ MK, ∀ z ∈ R, v * z * v⁻¹ ∈ R := by
            intro v hv z hz
            have hzMK : z ∈ MK := hR_le_MK hz
            have hcomm : v * z = z * v :=
              congrArg Subtype.val (hMK_comm.is_comm.comm ⟨v, hv⟩ ⟨z, hzMK⟩)
            rwa [hcomm, mul_inv_cancel_right]
          exact ⟨hw u hu w, fun hw' ↦ by
            have hinv : u⁻¹ * (u * w * u⁻¹) * (u⁻¹)⁻¹ = w := by group
            exact hinv ▸ hw u⁻¹ (inv_mem hu) _ hw'⟩
        · subst hk; rw [Subgroup.mem_normalizer_iff]
          have hs_conj : ∀ z ∈ R, s * z * s⁻¹ ∈ R := by
            rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
            have hcomm_τδ : τ (δ x) = δ (τ x) := by simp [δ, LinearMap.sub_apply]
            exact ⟨Additive.toMul (τ (δ x)), ⟨τ x, hcomm_τδ.symm⟩, rfl⟩
          have hs_inv_conj : ∀ z ∈ R, s⁻¹ * z * s ∈ R := by
            rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
            have hx_eq : s⁻¹ * (Additive.toMul (δ x)).1 * s =
                ⁅s, s⁻¹ * (Additive.toMul x).1 * s⁆ := by
              have h1 := hδ_apply (Additive.toMul x)
              rw [show Additive.ofMul (Additive.toMul x) = x from rfl] at h1
              rw [h1]; simp [commutatorElement_def, mul_assoc]
            change s⁻¹ * (Additive.toMul (δ x)).1 * s ∈ R
            rw [hx_eq]
            have hm_conj : s⁻¹ * (Additive.toMul x).1 * s ∈ MK := by
              simpa using hMK_norm.conj_mem (Additive.toMul x).1 (Additive.toMul x).2 s⁻¹
            exact ⟨Additive.toMul (δ (Additive.ofMul ⟨s⁻¹ * (Additive.toMul x).1 * s, hm_conj⟩)),
              ⟨_, rfl⟩, hδ_apply _⟩
          have hpow : ∀ t : ℤ, ∀ z ∈ R, s ^ t * z * (s ^ t)⁻¹ ∈ R := by
            intro t z hz; induction t using Int.induction_on generalizing z with
            | zero => simpa using hz
            | succ a ih =>
              rw [zpow_add, zpow_one, show s ^ (a : ℤ) * s * z * (s ^ (a : ℤ) * s)⁻¹ =
                s ^ (a : ℤ) * (s * z * s⁻¹) * (s ^ (a : ℤ))⁻¹ by group]
              exact ih _ (hs_conj z hz)
            | pred a ih =>
              rw [sub_eq_add_neg, zpow_add, zpow_neg_one,
                show s ^ (-(a : ℤ)) * s⁻¹ * z * (s ^ (-(a : ℤ)) * s⁻¹)⁻¹ =
                  s ^ (-(a : ℤ)) * (s⁻¹ * z * s) * (s ^ (-(a : ℤ)))⁻¹ by group]
              exact ih _ (hs_inv_conj z hz)
          intro w; exact ⟨fun hw ↦ hpow k w hw, fun hw ↦ by
            have h' := hpow (-k) (s ^ k * w * (s ^ k)⁻¹) hw
            simpa [mul_assoc] using h'⟩
      have htop_norm : Subgroup.normalizer (R : Set K) = ⊤ := eq_top_iff.mpr (hK_sup.symm ▸ hle)
      exact (Subgroup.mem_normalizer_iff.mp (htop_norm.symm ▸ mem_top g) _).mp hr
    have hK_mod_R_comm : IsMulCommutative (K ⧸ R) := by
      let π := QuotientGroup.mk' R
      have hsupR : MK.map π ⊔ Subgroup.zpowers (s : K ⧸ R) = ⊤ := by
        rw [eq_top_iff]; intro q _; obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective R q
        have hw : w ∈ MK ⊔ Subgroup.zpowers s := hK_sup.symm ▸ mem_top w
        have hle' : MK ⊔ Subgroup.zpowers s ≤
            (MK.map π ⊔ Subgroup.zpowers (s : K ⧸ R)).comap π := by
          rw [sup_le_iff]
          refine ⟨fun a ha ↦ Subgroup.mem_sup_left ⟨a, ha, rfl⟩, fun u ⟨k, hk⟩ ↦ ?_⟩
          subst hk; exact Subgroup.mem_sup_right ⟨k, rfl⟩
        exact hle' hw
      have hMK_map_comm : IsMulCommutative ↥(MK.map π) :=
        ⟨⟨fun a b ↦ by
          obtain ⟨a', ha', ha⟩ := a.2; obtain ⟨b', hb', hb⟩ := b.2
          exact Subtype.ext (by
            change a.1 * b.1 = b.1 * a.1
            rw [← ha, ← hb, ← map_mul, ← map_mul, show a' * b' = b' * a' from
              congrArg Subtype.val (hMK_comm.is_comm.comm ⟨a', ha'⟩ ⟨b', hb'⟩)])⟩⟩
      have hsR_cent : (s : K ⧸ R) ∈ Subgroup.center (K ⧸ R) := by
        rw [Subgroup.mem_center_iff]; intro q; obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
        have hle : MK ⊔ Subgroup.zpowers s ≤
            Subgroup.comap π (Subgroup.centralizer {(s : K ⧸ R)}) := by
          rw [sup_le_iff]; refine ⟨fun m hm ↦ ?_, fun u ⟨k, hk⟩ ↦ ?_⟩
          · simp only [Subgroup.mem_comap, Subgroup.mem_centralizer_singleton_iff,
              commute_iff_eq]
            rw [QuotientGroup.mk'_apply, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
              QuotientGroup.eq]
            have hmem : (m * s)⁻¹ * (s * m) = s⁻¹ * ⁅s, m⁻¹⁆⁻¹ * s := by
              simp [commutatorElement_def]; group
            rw [hmem]
            have h1 : ⁅s, m⁻¹⁆ ∈ R := ⟨Additive.toMul (δ (Additive.ofMul ⟨m⁻¹, inv_mem hm⟩)),
              ⟨_, rfl⟩, hδ_apply ⟨m⁻¹, inv_mem hm⟩⟩
            simpa [mul_assoc] using hR_norm.conj_mem _ (inv_mem h1) s⁻¹
          · subst hk
            simp only [Subgroup.mem_comap, Subgroup.mem_centralizer_singleton_iff,
              commute_iff_eq]
            rw [QuotientGroup.mk'_apply, QuotientGroup.mk_zpow]
            exact ((Commute.refl (s : K ⧸ R)).zpow_left k).eq
        exact Subgroup.mem_centralizer_singleton_iff.mp (hle (hK_sup.symm ▸ mem_top y))
      refine ⟨⟨fun u v ↦ ?_⟩⟩
      have hle : MK.map π ⊔ Subgroup.zpowers (s : K ⧸ R) ≤
          Subgroup.closure ((MK.map π : Set (K ⧸ R)) ∪
            (Subgroup.zpowers (s : K ⧸ R) : Set (K ⧸ R))) :=
        sup_le (Subgroup.subset_closure.trans (Subgroup.closure_mono Set.subset_union_left))
          (Subgroup.subset_closure.trans (Subgroup.closure_mono Set.subset_union_right))
      have hpair : ∀ a ∈ (MK.map π : Set (K ⧸ R)) ∪ (Subgroup.zpowers (s : K ⧸ R) : Set (K ⧸ R)),
          ∀ b ∈ (MK.map π : Set (K ⧸ R)) ∪ (Subgroup.zpowers (s : K ⧸ R) : Set (K ⧸ R)),
          a * b = b * a := by
        rintro a (ha | ha) b (hb | hb)
        · exact congrArg Subtype.val (hMK_map_comm.is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩)
        · exact Subgroup.mem_center_iff.mp (Subgroup.zpowers_le.mpr hsR_cent hb) a
        · exact (Subgroup.mem_center_iff.mp (Subgroup.zpowers_le.mpr hsR_cent ha) b).symm
        · exact (Subgroup.mem_center_iff.mp (Subgroup.zpowers_le.mpr hsR_cent ha) b).symm
      have hu' := hle (hsupR.symm ▸ mem_top u)
      have hv' := hle (hsupR.symm ▸ mem_top v)
      induction hu' using Subgroup.closure_induction with
      | mem a ha =>
        induction hv' using Subgroup.closure_induction with
        | mem b hb => exact hpair a ha b hb
        | one => simp
        | mul x y _ _ hx hy => rw [← mul_assoc, hx, mul_assoc, hy, mul_assoc]
        | inv x _ hx => exact (Commute.inv_left hx.symm).eq.symm
      | one => simp
      | mul x y _ _ hx hy => rw [mul_assoc, hy, ← mul_assoc, hx, mul_assoc]
      | inv x _ hx => exact (Commute.inv_left hx).eq
    have hR_eq_K' : R = commutator K :=
      le_antisymm hR_le_K' (Subgroup.Normal.quotient_commutative_iff_commutator_le.mp hK_mod_R_comm)
    obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := ↥(commutator K))
    have hu_mem_R : u.1 ∈ R := hR_eq_K'.symm ▸ u.2
    obtain ⟨u_sub, hu_sub, hu_eq⟩ := hu_mem_R
    obtain ⟨x_gen, hx_gen⟩ := hu_sub
    let s₁ : ↥MK := Additive.toMul x_gen
    have hs1_gen : (Additive.toMul (δ (Additive.ofMul s₁))).1 = u.1 := by
      have h1 : δ x_gen = Additive.ofMul u_sub := hx_gen
      rw [show Additive.ofMul s₁ = x_gen from rfl, h1]
      exact hu_eq
    have hsp_mem : s ^ p ∈ MK := by
      have hqp : (s : K ⧸ MK) ^ p = 1 := by
        rw [← (by rw [← Subgroup.index_eq_card, hMK_idx] : Nat.card (K ⧸ MK) = p)]
        exact pow_card_eq_one'
      rwa [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hqp
    have hτ_pow_p : τ ^ p = 1 := by
      ext x
      have hτ_pow : ∀ k : ℕ, (Additive.toMul ((τ ^ k) x)).1 =
          s ^ k * (Additive.toMul x).1 * (s ^ k)⁻¹ := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', mul_apply_eq_comp]
          change s * (Additive.toMul ((τ ^ k) x)).1 * s⁻¹ = _
          rw [ih, pow_succ', mul_inv_rev]; group
      rw [one_apply_eq_self]
      have h1 : (Additive.toMul ((τ ^ p) x) : ↥MK) = Additive.toMul x := Subtype.ext (by
        rw [hτ_pow p]
        have hc := congrArg Subtype.val
          (hMK_comm.is_comm.comm ⟨s ^ p, hsp_mem⟩ (Additive.toMul x))
        simp only [Subgroup.coe_mul] at hc
        rw [hc, mul_inv_cancel_right])
      exact congrArg Subtype.val h1
    have hτ_eq_add : τ = 1 + δ := by ext a; simp [δ]
    have hexpand :
        ∑ m ∈ Finset.range p, p.choose (m + 1) • (δ ^ (m + 1)) (Additive.ofMul s₁) = 0 := by
      have hbin := one_add_pow_eq_sum_range' δ p
      rw [← hτ_eq_add, hτ_pow_p, Finset.sum_range_succ'] at hbin
      simp only [pow_zero, Nat.choose_zero_right, one_smul] at hbin
      have hsum : (1 : Module.End ℤ (Additive ↥MK)) =
          (1 : Module.End ℤ (Additive ↥MK)) +
            ∑ m ∈ Finset.range p, p.choose (m + 1) • δ ^ (m + 1) := by
        rw [add_comm _ 1] at hbin; exact hbin
      have happ := congrArg (fun f : Module.End ℤ (Additive ↥MK) ↦ f (Additive.ofMul s₁)) hsum
      rw [LinearMap.add_apply, one_apply_eq_self, LinearMap.sum_apply, left_eq_add] at happ
      simpa only [LinearMap.smul_apply] using happ
    let u_MK : Additive ↥MK := Additive.ofMul ⟨u.1, hK'_le_MK u.2⟩
    let K'1 : AddSubgroup (Additive ↥MK) := AddSubgroup.zmultiples (p • u_MK)
    let K'2 : AddSubgroup (Additive ↥MK) := AddSubgroup.zmultiples (p ^ 2 • u_MK)
    have hK'2_le_K'1 : K'2 ≤ K'1 := by
      rintro _ ⟨c, rfl⟩
      refine ⟨c * p, ?_⟩
      change (c * (p : ℤ)) • (p • u_MK) = c • (p ^ 2 • u_MK)
      simp only [← natCast_zsmul, ← mul_zsmul]
      congr 1; push_cast; ring
    have hδ_u : δ u_MK ∈ K'1 := by
      have hg2 : (Additive.toMul (δ u_MK)).1 ∈ (⊤ : Subgroup K).lowerCentralSeries 2 := by
        rw [hδ_apply, Subgroup.lowerCentralSeries_succ, Subgroup.top_lowerCentralSeries_one,
          Subgroup.commutator_comm]
        exact Subgroup.commutator_mem_commutator (mem_top s) u.2
      obtain ⟨_, hfrat⟩ := mem_derivedFrattini_iff.mp (hg2_le_frat hg2)
      rw [hK'_pg.frattini_eq_top_agemo_one, Subgroup.mem_top_agemo_iff_exists_pow] at hfrat
      obtain ⟨w, hw⟩ := hfrat
      obtain ⟨c, hc⟩ := Subgroup.mem_zpowers_iff.mp (hu w)
      refine ⟨c, ?_⟩
      apply Additive.toMul.injective; apply Subtype.ext
      have hval : ((w ^ p : ↥(commutator K)) : K) = u.1 ^ (c * p) := by
        rw [← hc, Subgroup.coe_pow, Subgroup.coe_zpow, ← zpow_natCast, ← zpow_mul]
      have hval2 : (Additive.toMul (δ u_MK)).1 = u.1 ^ (c * p) := by
        have := congrArg (fun a : ↥(commutator K) ↦ (a : K)) hw
        simpa [hval] using this.symm
      rw [hval2]
      change ((c • (p • u_MK) : Additive ↥MK).toMul : K) = u.1 ^ (c * p)
      rw [toMul_zsmul, toMul_nsmul, Subgroup.coe_zpow, Subgroup.coe_pow, ← zpow_natCast,
        ← zpow_mul, mul_comm (p : ℤ) c]
      rfl
    have hδ_K'1 : ∀ x ∈ K'1, δ x ∈ K'2 := by
      rintro _ ⟨c, rfl⟩
      rw [map_zsmul, map_nsmul]
      obtain ⟨d, hd⟩ := hδ_u
      change c • (p • δ u_MK) ∈ K'2
      rw [← hd]
      refine ⟨c * d, ?_⟩
      change (c * d) • (p ^ 2 • u_MK) = c • (p • (d • (p • u_MK)))
      simp only [← natCast_zsmul, ← mul_zsmul]
      congr 1; push_cast; ring
    have hδ_ge2 : ∀ j : ℕ, 2 ≤ j → (δ ^ j) (Additive.ofMul s₁) ∈ K'1 := fun j hj ↦ by
      have hu_eq : δ (Additive.ofMul s₁) = u_MK := by
        apply Additive.toMul.injective; apply Subtype.ext; exact hs1_gen
      have hid : ∀ m : ℕ, 1 ≤ m → (δ ^ (m + 1)) (Additive.ofMul s₁) ∈ K'1 := by
        intro m hm
        induction m with
        | zero => omega
        | succ a ih =>
          rcases Nat.eq_zero_or_pos a with rfl | hapos
          · rw [zero_add, pow_succ', mul_apply_eq_comp, pow_one, hu_eq]; exact hδ_u
          · rw [pow_succ', mul_apply_eq_comp]; exact hK'2_le_K'1 (hδ_K'1 _ (ih hapos))
      rw [show j = (j - 1) + 1 by omega]
      exact hid (j - 1) (by omega)
    have hδ_ge3 : ∀ j : ℕ, 3 ≤ j → (δ ^ j) (Additive.ofMul s₁) ∈ K'2 := fun j hj ↦ by
      rw [show j = (j - 1) + 1 by omega, pow_succ', mul_apply_eq_comp]
      exact hδ_K'1 _ (hδ_ge2 (j - 1) (by omega))
    have hsum_split : p • u_MK +
        (∑ m ∈ Finset.Ico 1 (p - 1), p.choose (m + 1) • (δ ^ (m + 1)) (Additive.ofMul s₁)) +
        (δ ^ p) (Additive.ofMul s₁) = 0 := by
      have h0 : p.choose (0 + 1) • (δ ^ (0 + 1)) (Additive.ofMul s₁) = p • u_MK := by
        have hu_eq : δ (Additive.ofMul s₁) = u_MK := by
          apply Additive.toMul.injective; apply Subtype.ext; exact hs1_gen
        simp [hu_eq]
      have hlast : p.choose ((p - 1) + 1) • (δ ^ ((p - 1) + 1)) (Additive.ofMul s₁) =
          (δ ^ p) (Additive.ofMul s₁) := by
        rw [show p - 1 + 1 = p by omega, Nat.choose_self, one_nsmul]
      rw [show Finset.range p = insert 0 (insert (p - 1) (Finset.Ico 1 (p - 1))) from by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega] at hexpand
      have h1 : 0 ∉ insert (p - 1) (Finset.Ico 1 (p - 1)) := by simp; omega
      have h2 : p - 1 ∉ Finset.Ico 1 (p - 1) := by simp
      rw [Finset.sum_insert h1, Finset.sum_insert h2, h0, hlast] at hexpand
      rw [add_comm ((δ ^ p) _), ← add_assoc] at hexpand
      exact hexpand
    have hmid_mem : (∑ m ∈ Finset.Ico 1 (p - 1),
        p.choose (m + 1) • (δ ^ (m + 1)) (Additive.ofMul s₁)) ∈ K'2 := by
      refine AddSubgroup.sum_mem _ fun m hm ↦ ?_
      have hm_lt : m < p - 1 := (Finset.mem_Ico.mp hm).2
      have hm_ge : 1 ≤ m := (Finset.mem_Ico.mp hm).1
      obtain ⟨q, hq⟩ := hp.out.dvd_choose_self (by omega : m + 1 ≠ 0) (by omega : m + 1 < p)
      rw [hq, mul_comm p q, mul_nsmul]
      have hmem1 := hδ_ge2 (m + 1) (by omega)
      have hpin : q • (δ ^ (m + 1)) (Additive.ofMul s₁) ∈ K'1 := AddSubgroup.nsmul_mem K'1 hmem1 q
      obtain ⟨d, hd⟩ := hpin
      change p • (q • (δ ^ (m + 1)) (Additive.ofMul s₁)) ∈ K'2
      rw [← hd]
      refine ⟨d, ?_⟩
      change d • (p ^ 2 • u_MK) = p • (d • (p • u_MK))
      simp only [← natCast_zsmul, ← mul_zsmul]
      congr 1; push_cast; ring
    have hlast_mem : (δ ^ p) (Additive.ofMul s₁) ∈ K'2 := hδ_ge3 p hp3
    have hpu_mem : p • u_MK ∈ K'2 := by
      have heq : p • u_MK =
          -((∑ m ∈ Finset.Ico 1 (p - 1),
            p.choose (m + 1) • (δ ^ (m + 1)) (Additive.ofMul s₁)) +
          (δ ^ p) (Additive.ofMul s₁)) := by
        rw [add_assoc] at hsum_split
        exact eq_neg_of_add_eq_zero_left hsum_split
      rw [heq]
      exact AddSubgroup.neg_mem _ (AddSubgroup.add_mem _ hmid_mem hlast_mem)
    obtain ⟨c, hc⟩ := hpu_mem
    have hord : orderOf u = p ^ (nK - 2) := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hu, hK'_card]
    have hpow_eq : u ^ (p : ℤ) = u ^ (c * (p : ℤ) ^ 2) := by
      have hval := congrArg (fun a : Additive ↥MK ↦ (Additive.toMul a).1) hc
      change ((c • (p ^ 2 • u_MK) : Additive ↥MK).toMul : K) =
        ((p • u_MK : Additive ↥MK).toMul : K) at hval
      rw [toMul_zsmul, toMul_nsmul, toMul_nsmul] at hval
      apply Subtype.ext
      rw [Subgroup.coe_zpow, Subgroup.coe_zpow]
      have hu_mk : ((Additive.toMul u_MK : ↥MK) : K) = u.1 := rfl
      rw [Subgroup.coe_zpow, Subgroup.coe_pow, Subgroup.coe_pow, hu_mk, ← zpow_natCast,
        ← zpow_natCast, ← zpow_mul] at hval
      have heq' : (u.1 : K) ^ (p : ℤ) = (u.1 : K) ^ (((p ^ 2 : ℕ) : ℤ) * c) := hval.symm
      rwa [show ((p ^ 2 : ℕ) : ℤ) * c = c * (p : ℤ) ^ 2 by push_cast; ring] at heq'
    have hdvd : (p ^ (nK - 2) : ℤ) ∣ (p : ℤ) - c * (p : ℤ) ^ 2 := by
      rw [show (p : ℤ) ^ (nK - 2) = ((p ^ (nK - 2) : ℕ) : ℤ) by push_cast; rfl,
        ← hord, orderOf_dvd_iff_zpow_eq_one, zpow_sub, mul_inv_eq_one]
      exact hpow_eq
    have hdvd_p : (p ^ 2 : ℤ) ∣ (p : ℤ) - c * (p : ℤ) ^ 2 :=
      dvd_trans (by exact_mod_cast pow_dvd_pow p (by omega : 2 ≤ nK - 2)) hdvd
    have hdvd_p2 : (p ^ 2 : ℤ) ∣ (p : ℤ) := (dvd_sub_left (dvd_mul_left _ _)).mp hdvd_p
    have hp_le := Int.le_of_dvd (by exact_mod_cast hp.out.pos) hdvd_p2
    nlinarith [show (3 : ℤ) ≤ p by exact_mod_cast hp3]
  have hco : IsCoatom MK := Subgroup.isCoatom_of_index_prime (hMK_idx ▸ hp.out)
  rcases hco.le_iff.mp hMK_le_dcf with h | h
  · exact absurd h hdcf_ne_top
  · exact h

private lemma oddPrimeMaxClassSubgroup_derivedFrattini {K : Type*} [Group K] {p : ℕ}
    [hp : Fact p.Prime] [Finite K] (hK : IsPGroup p K) {s s₁ : K}
    (hgen : Subgroup.closure ({s, s₁} : Set K) = ⊤) (m n : ℕ) :
    (derivedFrattini ↥(oddPrimeMaxClassSubgroup s s₁ p m n)).map
        (oddPrimeMaxClassSubgroup s s₁ p m n).subtype =
      (derivedFrattini K).prod ⊥ := by
  let G := oddPrimeMaxClassSubgroup s s₁ p m n
  have hG_pg : IsPGroup p ↥G := by
    have hp_m : IsPGroup p (Multiplicative (ZMod (p ^ m))) := IsPGroup.of_card (n := m) (by
      have hm0 : NeZero (p ^ m) := ⟨pow_ne_zero m hp.out.ne_zero⟩
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])
    have hp_n : IsPGroup p (Multiplicative (ZMod (p ^ n))) := IsPGroup.of_card (n := n) (by
      have hn0 : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])
    exact (IsPGroup.prod hK (IsPGroup.prod hp_m hp_n)).to_subgroup G
  let hcomm_iso : ↥(commutator ↥G) ≃* ↥(commutator K) :=
    let e1 : ↥(commutator ↥G) ≃* ↥((commutator K).prod
        (⊥ : Subgroup (Multiplicative (ZMod (p ^ m)) × Multiplicative (ZMod (p ^ n))))) :=
      (Subgroup.equivMapOfInjective _ G.subtype Subtype.coe_injective).trans
        (MulEquiv.subgroupCongr (oddPrimeMaxClassSubgroup_commutator s s₁ p m n hgen))
    let e2 : ↥((commutator K).prod
        (⊥ : Subgroup (Multiplicative (ZMod (p ^ m)) × Multiplicative (ZMod (p ^ n))))) ≃*
        ↥(commutator K) :=
      { toFun := fun x ↦ ⟨x.1.1, x.2.1⟩
        invFun := fun k ↦ ⟨(k.1, 1, 1), k.2, rfl⟩
        left_inv := fun ⟨⟨k, c₁, c₂⟩, hk, hc⟩ ↦ by
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc; rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl }
    e1.trans e2
  have hfrat_map : (frattini ↥(commutator ↥G)).map hcomm_iso.toMonoidHom =
      frattini ↥(commutator K) :=
    (hG_pg.to_subgroup (commutator ↥G)).map_frattini_eq_of_surjective hcomm_iso.surjective
  ext ⟨k, c₁, c₂⟩
  rw [derivedFrattini_def, Subgroup.map_map]
  constructor
  · rintro ⟨x, hx, hxq⟩
    have hx' : hcomm_iso x ∈ (frattini ↥(commutator ↥G)).map hcomm_iso.toMonoidHom := ⟨x, hx, rfl⟩
    rw [hfrat_map] at hx'
    have hval : ((hcomm_iso x : ↥(commutator K)) : K) = k :=
      congrArg Prod.fst hxq
    have hcd : (c₁, c₂) = 1 := by
      have hu : (G.subtype.comp (commutator ↥G).subtype x) ∈ (commutator K).prod ⊥ :=
        (oddPrimeMaxClassSubgroup_commutator s s₁ p m n hgen) ▸ ⟨x, x.2, rfl⟩
      have hu' : (k, c₁, c₂) ∈ (commutator K).prod ⊥ := hxq ▸ hu
      exact hu'.2
    refine ⟨mem_derivedFrattini_iff.mpr ⟨?_, ?_⟩, hcd⟩
    · rw [← hval]; exact (hcomm_iso x).2
    · convert hx' using 1; exact Subtype.ext hval.symm
  · rintro ⟨hk, hcd⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hcd
    obtain ⟨hk_comm, hk_frat⟩ := mem_derivedFrattini_iff.mp hk
    let y : ↥(commutator K) := ⟨k, hk_comm⟩
    have hy : y ∈ (frattini ↥(commutator ↥G)).map hcomm_iso.toMonoidHom := hfrat_map.symm ▸ hk_frat
    obtain ⟨x, hx, hxy⟩ := hy
    refine ⟨x, hx, ?_⟩
    have hfst : ((G.subtype.comp (commutator ↥G).subtype) x).1 = k := congrArg Subtype.val hxy
    have hu : (G.subtype.comp (commutator ↥G).subtype x) ∈ (commutator K).prod ⊥ :=
      (oddPrimeMaxClassSubgroup_commutator s s₁ p m n hgen) ▸ ⟨x, x.2, rfl⟩
    have hcd' : ((G.subtype.comp (commutator ↥G).subtype x).2.1,
        (G.subtype.comp (commutator ↥G).subtype x).2.2) = (1, 1) := hu.2
    exact Prod.ext hfst hcd'

/-- In a maximal-class $p$-group $K$ ($p$ odd prime, $|K| = p^{n_K}$, $n_K \ge 4$) having an abelian
index-$p$ subgroup $M_K$, for any generating pair $K = \langle s, s_1 \rangle$, the Section 2
subgroup $G = \langle (s, c, 1), (s_1, 1, d) \rangle$ has
$N = C_G(G' / \Phi(G')) = G \cap (M_K \times C \times D)$, which is abelian and of index $p$
in $G$. -/
theorem oddPrimeMaxClassSubgroup_derivedFrattiniCentralizer {K : Type*} [Group K] {p : ℕ}
    [hp : Fact p.Prime] (hp_odd : Odd p) (hK : IsMaximalClassPGroup p K) {nK : ℕ}
    (hKcard : Nat.card K = p ^ nK) (hnK : 4 ≤ nK) {MK : Subgroup K} (hMK_idx : MK.index = p)
    (hMK_comm : IsMulCommutative ↥MK) {s s₁ : K} (hgen : Subgroup.closure ({s, s₁} : Set K) = ⊤)
    (m n : ℕ) :
    derivedFrattiniCentralizer ↥(oddPrimeMaxClassSubgroup s s₁ p m n) =
        (MK.prod ⊤).subgroupOf (oddPrimeMaxClassSubgroup s s₁ p m n) ∧
      (derivedFrattiniCentralizer ↥(oddPrimeMaxClassSubgroup s s₁ p m n)).index = p ∧
      IsMulCommutative ↥(derivedFrattiniCentralizer ↥(oddPrimeMaxClassSubgroup s s₁ p m n)) := by
  have : Finite K := hK.finite
  have : Group.IsNilpotent K := hK.isNilpotent
  let G := oddPrimeMaxClassSubgroup s s₁ p m n
  let πK : G →* K := (MonoidHom.fst K _).comp G.subtype
  have hπ_surj : Function.Surjective πK := fun k ↦ by
    obtain ⟨g, hg, rfl⟩ :=
      (map_fst_oddPrimeMaxClassSubgroup p m n hgen).symm ▸ (mem_top k : k ∈ (⊤ : Subgroup K))
    exact ⟨⟨g, hg⟩, rfl⟩
  have hK_dcf := derivedFrattiniCentralizer_eq_of_isMaximalClassPGroup hp_odd hK hKcard hnK
    hMK_idx hMK_comm
  have hG_dcf : derivedFrattiniCentralizer ↥G = (MK.prod ⊤).subgroupOf G := by
    rw [← hK_dcf]
    ext ⟨⟨k, c₁, c₂⟩, hgG⟩
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_prod, and_iff_left (Subgroup.mem_top _),
      mem_derivedFrattiniCentralizer_iff, mem_derivedFrattiniCentralizer_iff]
    constructor
    · intro h u hu
      have huG : (u, (1 : Multiplicative (ZMod (p ^ m))), (1 : Multiplicative (ZMod (p ^ n)))) ∈
          (commutator ↥G).map G.subtype :=
        (oddPrimeMaxClassSubgroup_commutator s s₁ p m n hgen).symm ▸ ⟨hu, rfl⟩
      obtain ⟨v, hv, hv_eq⟩ := huG
      have hvg := h v hv
      have hmap_in : G.subtype ⁅(⟨(k, c₁, c₂), hgG⟩ : ↥G), v⁆ ∈
          (derivedFrattini ↥G).map G.subtype := ⟨_, hvg, rfl⟩
      rw [oddPrimeMaxClassSubgroup_derivedFrattini hK.isPGroup hgen m n,
        Subgroup.mem_prod] at hmap_in
      have hv_fst : (v : OddPrimeAmbient K p m n).1 = u := congrArg Prod.fst hv_eq
      have hfst : (G.subtype ⁅(⟨(k, c₁, c₂), hgG⟩ : ↥G), v⁆).1 = ⁅k, u⁆ := by
        simp [commutatorElement_def, hv_fst]
      exact hfst ▸ hmap_in.1
    · intro h v hv
      have hv_map : (v : OddPrimeAmbient K p m n) ∈ (commutator ↥G).map G.subtype := ⟨v, hv, rfl⟩
      rw [oddPrimeMaxClassSubgroup_commutator s s₁ p m n hgen, Subgroup.mem_prod] at hv_map
      have hcomm_fr : ⁅k, (v : OddPrimeAmbient K p m n).1⁆ ∈ derivedFrattini K := h _ hv_map.1
      have hmem_fr : G.subtype ⁅(⟨(k, c₁, c₂), hgG⟩ : ↥G), v⁆ ∈
          (derivedFrattini ↥G).map G.subtype := by
        rw [oddPrimeMaxClassSubgroup_derivedFrattini hK.isPGroup hgen m n, Subgroup.mem_prod]
        refine ⟨?_, Prod.ext ?_ ?_⟩
        · have hfst : (G.subtype ⁅(⟨(k, c₁, c₂), hgG⟩ : ↥G), v⁆).1 =
              ⁅k, (v : OddPrimeAmbient K p m n).1⁆ := by
            simp [commutatorElement_def]
          exact hfst ▸ hcomm_fr
        · have hv21 : (v : OddPrimeAmbient K p m n).2.1 = 1 := congrArg Prod.fst hv_map.2
          simp [commutatorElement_def, hv21]
        · have hv22 : (v : OddPrimeAmbient K p m n).2.2 = 1 := congrArg Prod.snd hv_map.2
          simp [commutatorElement_def, hv22]
      obtain ⟨w, hw, hw_eq⟩ := hmem_fr
      have hw' : w = ⁅(⟨(k, c₁, c₂), hgG⟩ : ↥G), v⁆ := Subtype.ext hw_eq
      exact hw' ▸ hw
  have hMK_norm : MK.Normal :=
    (hK.isPGroup.normal_and_index_eq_prime_of_isCoatom
      (Subgroup.isCoatom_of_index_prime (hMK_idx ▸ hp.out))).1
  have hidx : (derivedFrattiniCentralizer ↥G).index = p := by
    let φ : G →* K ⧸ MK := (QuotientGroup.mk' MK).comp πK
    have hker : φ.ker = derivedFrattiniCentralizer ↥G := by
      rw [hG_dcf]; ext g
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf, Subgroup.mem_prod,
        and_iff_left (Subgroup.mem_top _)]
      rfl
    have hsurj : Function.Surjective φ := (QuotientGroup.mk'_surjective MK).comp hπ_surj
    rw [← hker, Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj, Subgroup.card_top,
      ← Subgroup.index_eq_card, hMK_idx]
  have hcomm : IsMulCommutative ↥(derivedFrattiniCentralizer ↥G) := by
    let A : Subgroup (OddPrimeAmbient K p m n) := MK.prod ⊤
    have hAcomm : IsMulCommutative ↥A := by
      refine ⟨⟨fun ⟨⟨a1, a2, a3⟩, ha, _⟩ ⟨⟨b1, b2, b3⟩, hb, _⟩ ↦ Subtype.ext ?_⟩⟩
      exact Prod.ext (congrArg Subtype.val (hMK_comm.is_comm.comm ⟨a1, ha⟩ ⟨b1, hb⟩))
        (Prod.ext (mul_comm a2 b2) (mul_comm a3 b3))
    rw [hG_dcf]
    refine ⟨⟨fun a b ↦ Subtype.ext (Subtype.ext ?_)⟩⟩
    exact congrArg (fun x : ↥A ↦ (x : OddPrimeAmbient K p m n))
      (hAcomm.is_comm.comm ⟨a.1.1, a.2⟩ ⟨b.1.1, b.2⟩)
  exact ⟨hG_dcf, hidx, hcomm⟩

end OddPrimeConstruction

/-! ### 2. Concrete $p = 3$ Joint Non-Vacuity Witness (`WitnessK81` and `witnessG81`) -/

section ConcreteWitnessK81

private lemma commutatorElement_inl_inr' {N G : Type*} [Group N] [Group G]
    (φ : G →* MulAut N) (n : N) (g : G) :
    ⁅(SemidirectProduct.inl n : N ⋊[φ] G), (SemidirectProduct.inr g : N ⋊[φ] G)⁆ =
      SemidirectProduct.inl (n * (φ g n)⁻¹) := by
  have h := SemidirectProduct.inl_aut (φ := φ) g n⁻¹
  rw [map_inv] at h
  rw [commutatorElement_def, ← map_inv, ← map_inv, mul_assoc (SemidirectProduct.inl n),
    mul_assoc (SemidirectProduct.inl n), ← h, ← map_mul]

private def shiftThreeThreeVec (t : ZMod 3) (v : Fin 3 → ZMod 3) : Fin 3 → ZMod 3 :=
  fun i ↦ match i with
    | ⟨0, _⟩ => v 0 + t * v 1 + 2 * t * (t - 1) * v 2
    | ⟨1, _⟩ => v 1 + t * v 2
    | ⟨2, _⟩ => v 2

private lemma shiftThreeThreeVec_zero (v : Fin 3 → ZMod 3) : shiftThreeThreeVec 0 v = v := by
  funext ⟨i, hi⟩; interval_cases i <;> simp [shiftThreeThreeVec]

private lemma shiftThreeThreeVec_add_apply (s t : ZMod 3) (v : Fin 3 → ZMod 3) :
    shiftThreeThreeVec s (shiftThreeThreeVec t v) = shiftThreeThreeVec (s + t) v := by
  have hc2 : 2 * t * (t - 1) + s * t + 2 * s * (s - 1) = 2 * (s + t) * (s + t - 1) := by
    revert s t; decide
  funext ⟨i, hi⟩; interval_cases i
  · change (v 0 + t * v 1 + 2 * t * (t - 1) * v 2) + s * (v 1 + t * v 2) +
        2 * s * (s - 1) * v 2 = v 0 + (s + t) * v 1 + 2 * (s + t) * (s + t - 1) * v 2
    rw [← hc2]; ring
  · change (v 1 + t * v 2) + s * v 2 = v 1 + (s + t) * v 2; ring
  · rfl

private lemma shiftThreeThreeVec_map_add (t : ZMod 3) (v w : Fin 3 → ZMod 3) :
    shiftThreeThreeVec t (v + w) = shiftThreeThreeVec t v + shiftThreeThreeVec t w := by
  funext ⟨i, hi⟩; interval_cases i <;> simp only [shiftThreeThreeVec, Pi.add_apply] <;> ring

/-- Unipotent shift action of $\mathrm{Multiplicative}(\mathbb{Z}/3\mathbb{Z})$ on
$\mathrm{Multiplicative}((\mathbb{Z}/3\mathbb{Z})^3)$ sending $1 \mapsto (v \mapsto
(v_0 + v_1, v_1 + v_2, v_2))$. -/
def unipotentShiftThreeThreeHom :
    Multiplicative (ZMod 3) →* MulAut (Multiplicative (Fin 3 → ZMod 3)) where
  toFun t :=
    { toFun := fun v ↦ Multiplicative.ofAdd
        (shiftThreeThreeVec (Multiplicative.toAdd t) (Multiplicative.toAdd v))
      invFun := fun v ↦ Multiplicative.ofAdd
        (shiftThreeThreeVec (-Multiplicative.toAdd t) (Multiplicative.toAdd v))
      left_inv := fun v ↦ by simp [shiftThreeThreeVec_add_apply, shiftThreeThreeVec_zero]
      right_inv := fun v ↦ by simp [shiftThreeThreeVec_add_apply, shiftThreeThreeVec_zero]
      map_mul' := fun v w ↦ by simp [← ofAdd_add, shiftThreeThreeVec_map_add] }
  map_one' := MulEquiv.ext fun v ↦ by simp [shiftThreeThreeVec_zero]
  map_mul' s t := MulEquiv.ext fun v ↦ by simp [MulAut.mul_apply, shiftThreeThreeVec_add_apply]

/-- Definitional evaluation of `unipotentShiftThreeThreeHom`. -/
theorem unipotentShiftThreeThreeHom_def (t : ZMod 3) (v : Fin 3 → ZMod 3) :
    unipotentShiftThreeThreeHom (Multiplicative.ofAdd t) (Multiplicative.ofAdd v) =
      Multiplicative.ofAdd (fun i ↦ match i with
        | ⟨0, _⟩ => v 0 + t * v 1 + 2 * t * (t - 1) * v 2
        | ⟨1, _⟩ => v 1 + t * v 2
        | ⟨2, _⟩ => v 2) := by
  rw [unipotentShiftThreeThreeHom]; rfl

/-- Concrete maximal-class $3$-group $(\mathbb{Z}/3\mathbb{Z})^3 \rtimes (\mathbb{Z}/3\mathbb{Z})$
of order $3^4 = 81$ and nilpotency class $3$ with abelian index-$3$ subgroup
$(\mathbb{Z}/3\mathbb{Z})^3$. -/
abbrev WitnessK81 : Type :=
  Multiplicative (Fin 3 → ZMod 3) ⋊[unipotentShiftThreeThreeHom] Multiplicative (ZMod 3)

/-- Generator $s \in K_{81} \setminus M_K$. -/
@[expose] def s81 : WitnessK81 := SemidirectProduct.inr (Multiplicative.ofAdd 1)

/-- Basis vector $e_2 \in (\mathbb{Z}/3\mathbb{Z})^3$. -/
private def e2Vec81 : Fin 3 → ZMod 3 := fun i ↦ if i = 2 then 1 else 0

/-- Basis vector $e_1 \in (\mathbb{Z}/3\mathbb{Z})^3$. -/
private def e1Vec81 : Fin 3 → ZMod 3 := fun i ↦ if i = 1 then 1 else 0

/-- Basis vector $e_0 \in (\mathbb{Z}/3\mathbb{Z})^3$. -/
private def e0Vec81 : Fin 3 → ZMod 3 := fun i ↦ if i = 0 then 1 else 0

/-- Generator $s_1 = \mathrm{inl}(e_2) \in M_K \setminus K_{81}'$. -/
@[expose] def s1_81 : WitnessK81 :=
  SemidirectProduct.inl (Multiplicative.ofAdd (fun i : Fin 3 ↦ if i = 2 then (1 : ZMod 3) else 0))

/-- Abelian normal subgroup $M_K = \ker(\mathrm{rightHom}) \cong (\mathbb{Z}/3\mathbb{Z})^3$ of
$K_{81}$. -/
@[expose] def MK81 : Subgroup WitnessK81 := SemidirectProduct.rightHom.ker

/-- Central commutator element $z_0 = \mathrm{inl}(e_0) \in K_{81}' \cap Z(K_{81})$. -/
@[expose] def z0_81 : WitnessK81 :=
  SemidirectProduct.inl (Multiplicative.ofAdd (fun i : Fin 3 ↦ if i = 0 then (1 : ZMod 3) else 0))

private lemma s1_81_eq : s1_81 = SemidirectProduct.inl (Multiplicative.ofAdd e2Vec81) := rfl

private lemma z0_81_eq : z0_81 = SemidirectProduct.inl (Multiplicative.ofAdd e0Vec81) := rfl

/-- `WitnessK81` has cardinality $3^4 = 81$. -/
theorem natCard_witnessK81 : Nat.card WitnessK81 = 3 ^ 4 := by
  let e : WitnessK81 ≃ Multiplicative (Fin 3 → ZMod 3) × Multiplicative (ZMod 3) :=
    ⟨fun x ↦ (x.left, x.right), fun p ↦ ⟨p.1, p.2⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_congr Multiplicative.toAdd,
    Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  decide

private lemma blackburn_step_witnessK81 (v : Fin 3 → ZMod 3) :
    ⁅(SemidirectProduct.inl (Multiplicative.ofAdd v) : WitnessK81), s81⁆ =
      SemidirectProduct.inl (Multiplicative.ofAdd (v - shiftThreeThreeVec 1 v)) := by
  rw [s81, commutatorElement_inl_inr', unipotentShiftThreeThreeHom_def]
  congr 1; change Multiplicative.ofAdd v * (Multiplicative.ofAdd (shiftThreeThreeVec 1 v))⁻¹ = _
  rw [← ofAdd_neg, ← ofAdd_add, ← sub_eq_add_neg]

/-- `WitnessK81` has nilpotency class $3$. -/
theorem nilpotencyClass_witnessK81 : Group.nilpotencyClass WitnessK81 = 3 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hcard := natCard_witnessK81
  have : Finite WitnessK81 := Nat.finite_of_card_ne_zero (by rw [hcard]; decide)
  have : Group.IsNilpotent WitnessK81 := (IsPGroup.of_card hcard).isNilpotent
  have hle : Group.nilpotencyClass WitnessK81 ≤ 3 :=
    IsPGroup.nilpotencyClass_le_pred_of_natCard_eq_pow (p := 3) (by decide : 2 ≤ 4) hcard
  have hnle : ¬ Group.nilpotencyClass WitnessK81 ≤ 2 := by
    rw [← Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le]
    intro hbot
    let d : (Fin 3 → ZMod 3) → (Fin 3 → ZMod 3) := fun v ↦ v - shiftThreeThreeVec 1 v
    have h1_step : Group.blackburnSeq s81 s1_81 1 =
        SemidirectProduct.inl (Multiplicative.ofAdd (d e2Vec81)) := by
      rw [Group.blackburnSeq_succ, Group.blackburnSeq_zero, s1_81_eq, blackburn_step_witnessK81]
    have h2 : Group.blackburnSeq s81 s1_81 2 =
        SemidirectProduct.inl (Multiplicative.ofAdd (d (d e2Vec81))) := by
      rw [Group.blackburnSeq_succ, h1_step, blackburn_step_witnessK81]
    have heq1 : Group.blackburnSeq s81 s1_81 2 = 1 :=
      Subgroup.mem_bot.mp (hbot ▸ Group.blackburnSeq_mem_lowerCentralSeries s81 s1_81 2)
    have h1_coord : (Multiplicative.toAdd (Group.blackburnSeq s81 s1_81 2).left) 0 = 1 := by
      rw [h2, SemidirectProduct.left_inl, toAdd_ofAdd]
      have hd1 : d e2Vec81 = fun i ↦ match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => -1 | ⟨2, _⟩ => 0 := by
        funext ⟨i, hi⟩; interval_cases i <;> simp [d, shiftThreeThreeVec, e2Vec81]
      have hd2 : (d (d e2Vec81)) 0 = 1 := by
        rw [hd1]
        change 0 - (0 + 1 * (-1 : ZMod 3) + 2 * 1 * (1 - 1) * 0) = 1
        ring
      exact hd2
    rw [heq1] at h1_coord; exact zero_ne_one h1_coord
  omega

/-- `WitnessK81` is a maximal-class $3$-group of order $3^4 = 81$. -/
theorem isMaximalClassPGroup_witnessK81 : IsMaximalClassPGroup 3 WitnessK81 :=
  isMaximalClassPGroup_iff.mpr
    ⟨4, by decide, natCard_witnessK81, nilpotencyClass_witnessK81⟩

/-- Finite instance on `WitnessK81`. -/
instance instFiniteWitnessK81 : Finite WitnessK81 := isMaximalClassPGroup_witnessK81.finite

/-- `MK81` is an abelian index-$3$ subgroup of `WitnessK81`. -/
theorem index_and_isMulCommutative_MK81 : MK81.index = 3 ∧ IsMulCommutative ↥MK81 := by
  have hsurj : Function.Surjective (SemidirectProduct.rightHom :
      WitnessK81 →* Multiplicative (ZMod 3)) := fun y ↦ ⟨SemidirectProduct.inr y, by simp⟩
  have hidx : MK81.index = 3 := by
    rw [MK81, Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj, Subgroup.card_top,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hcomm : IsMulCommutative ↥MK81 := by
    refine ⟨⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext ?_⟩⟩
    have ha' : a.right = 1 := ha
    have hb' : b.right = 1 := hb
    have h1 : ∀ x : WitnessK81, x.right = 1 → x = SemidirectProduct.inl x.left := fun x hx ↦ by
      ext; exacts [rfl, hx]
    change a * b = b * a
    rw [h1 a ha', h1 b hb', ← map_mul, ← map_mul, mul_comm a.left b.left]
  exact ⟨hidx, hcomm⟩

private lemma witnessK81_cube_formula (v : Fin 3 → ZMod 3) (t : ZMod 3) :
    (⟨Multiplicative.ofAdd v, Multiplicative.ofAdd t⟩ : WitnessK81) ^ 3 =
      SemidirectProduct.inl (Multiplicative.ofAdd
        (v + shiftThreeThreeVec t v + shiftThreeThreeVec (t + t) v)) := by
  have ht3 : t + t + t = 0 := by revert t; decide
  have hmul : ∀ a b : WitnessK81,
      (a * b).left = a.left * unipotentShiftThreeThreeHom a.right b.left := fun _ _ ↦ rfl
  have hr2 : (⟨Multiplicative.ofAdd v, Multiplicative.ofAdd t⟩ *
      ⟨Multiplicative.ofAdd v, Multiplicative.ofAdd t⟩ : WitnessK81).right =
      Multiplicative.ofAdd (t + t) := rfl
  rw [pow_succ, pow_two]
  ext
  · simp only [SemidirectProduct.left_inl, toAdd_ofAdd]
    rw [hmul, hmul, hr2, unipotentShiftThreeThreeHom_def, unipotentShiftThreeThreeHom_def]
    rfl
  · simp only [SemidirectProduct.right_inl]
    change Multiplicative.ofAdd t * Multiplicative.ofAdd t * Multiplicative.ofAdd t = 1
    rw [← ofAdd_add, ← ofAdd_add, ht3]; rfl

/-- Any element of `MK81` has order dividing $3$. -/
theorem pow_three_of_mem_MK81 {x : WitnessK81} (hx : x ∈ MK81) : x ^ 3 = 1 := by
  have hx' : x.right = 1 := hx
  have h1 : x = SemidirectProduct.inl x.left := by ext; exacts [rfl, hx']
  rw [h1, ← map_pow]
  convert SemidirectProduct.inl.map_one
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, toAdd_one, nsmul_eq_mul]
  funext i
  have h3z : ∀ a : ZMod 3, (3 : ZMod 3) * a = 0 := by decide
  exact h3z (Multiplicative.toAdd x.left i)

/-- The generator `s81` has order dividing $3$. -/
theorem s81_pow_three : s81 ^ 3 = 1 := by
  rw [s81, ← map_pow]
  convert SemidirectProduct.inr.map_one
  decide

/-- The central element `z0_81` lies in $Z(K_{81})$, lies in $K_{81}'$, and is nontrivial. -/
theorem z0_81_mem_center_and_commutator :
    z0_81 ∈ Subgroup.center WitnessK81 ∧ z0_81 ∈ commutator WitnessK81 ∧ z0_81 ≠ 1 := by
  have hcent : z0_81 ∈ Subgroup.center WitnessK81 := by
    rw [Subgroup.mem_center_iff]; intro k
    have hk_split : k = SemidirectProduct.inl k.left * SemidirectProduct.inr k.right := by
      ext <;> simp
    have hcomm_inl : ∀ l, Commute z0_81 (SemidirectProduct.inl l) := fun l ↦ by
      rw [Commute, SemiconjBy, z0_81_eq, ← map_mul, ← map_mul, mul_comm]
    have hcomm_inr : ∀ t : ZMod 3,
        z0_81 * SemidirectProduct.inr (Multiplicative.ofAdd t) =
          SemidirectProduct.inr (Multiplicative.ofAdd t) * z0_81 := fun t ↦ by
      rw [z0_81_eq]
      refine SemidirectProduct.ext ?_ (by simp)
      simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
        SemidirectProduct.left_inr, SemidirectProduct.right_inl,
        SemidirectProduct.right_inr, map_one, mul_one, one_mul]
      rw [unipotentShiftThreeThreeHom_def]
      congr 1; funext ⟨i, hi⟩; interval_cases i <;> simp [e0Vec81]
    have hswap : (SemidirectProduct.inr k.right : WitnessK81) * z0_81 =
        z0_81 * SemidirectProduct.inr k.right :=
      (hcomm_inr (Multiplicative.toAdd k.right)).symm
    rw [hk_split, mul_assoc (SemidirectProduct.inl k.left : WitnessK81)
      (SemidirectProduct.inr k.right) z0_81, hswap, ← mul_assoc,
      ← (hcomm_inl k.left).eq, mul_assoc]
  have hcomm : z0_81 ∈ commutator WitnessK81 := by
    have h0 :
        ⁅(SemidirectProduct.inl (Multiplicative.ofAdd (-e1Vec81)) : WitnessK81), s81⁆ = z0_81 := by
      rw [blackburn_step_witnessK81, z0_81_eq]
      refine SemidirectProduct.ext (congrArg Multiplicative.ofAdd ?_) rfl
      funext ⟨i, hi⟩; interval_cases i <;> simp [shiftThreeThreeVec, e1Vec81, e0Vec81]
    rw [← h0]; exact Subgroup.commutator_mem_commutator (mem_top _) (mem_top _)
  have hne : z0_81 ≠ 1 := fun h ↦ by
    have hv : (1 : ZMod 3) = 0 := by
      simpa [z0_81, e0Vec81] using
        congrArg (fun x : WitnessK81 ↦ Multiplicative.toAdd x.left 0) h
    exact one_ne_zero hv
  exact ⟨hcent, hcomm, hne⟩

/-- Generating pair $(s, s_1)$ generates all of `WitnessK81`. -/
theorem closure_s81_s1_81 : Subgroup.closure ({s81, s1_81} : Set WitnessK81) = ⊤ := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let S := Subgroup.closure ({s81, s1_81} : Set WitnessK81)
  have hs : s81 ∈ S := Subgroup.subset_closure (by simp)
  have hs1 : s1_81 ∈ S := Subgroup.subset_closure (by simp)
  have hcomm_mem : ∀ a ∈ S, ∀ b ∈ S, ⁅a, b⁆ ∈ S := fun a ha b hb ↦ by
    rw [commutatorElement_def]
    exact S.mul_mem (S.mul_mem (S.mul_mem ha hb) (S.inv_mem ha)) (S.inv_mem hb)
  have hu1_eq : ⁅s1_81, s81⁆ = SemidirectProduct.inl (Multiplicative.ofAdd (-e1Vec81)) := by
    rw [s1_81_eq, blackburn_step_witnessK81]
    refine SemidirectProduct.ext (congrArg Multiplicative.ofAdd ?_) rfl
    funext ⟨i, hi⟩; interval_cases i <;> simp [shiftThreeThreeVec, e2Vec81, e1Vec81]
  have hu2_eq : ⁅(SemidirectProduct.inl (Multiplicative.ofAdd (-e1Vec81)) : WitnessK81), s81⁆ =
      SemidirectProduct.inl (Multiplicative.ofAdd e0Vec81) := by
    rw [blackburn_step_witnessK81]
    refine SemidirectProduct.ext (congrArg Multiplicative.ofAdd ?_) rfl
    funext ⟨i, hi⟩; interval_cases i <;> simp [shiftThreeThreeVec, e1Vec81, e0Vec81]
  have hu1_mem : SemidirectProduct.inl (Multiplicative.ofAdd (-e1Vec81)) ∈ S :=
    hu1_eq ▸ hcomm_mem s1_81 hs1 s81 hs
  have he1 : SemidirectProduct.inl (Multiplicative.ofAdd e1Vec81) ∈ S := by
    have hneg := S.inv_mem hu1_mem
    have hEq : (SemidirectProduct.inl (Multiplicative.ofAdd (-e1Vec81)) : WitnessK81)⁻¹ =
        SemidirectProduct.inl (Multiplicative.ofAdd e1Vec81) := by
      rw [← map_inv, ← ofAdd_neg, neg_neg]
    exact hEq ▸ hneg
  have he0 : SemidirectProduct.inl (Multiplicative.ofAdd e0Vec81) ∈ S :=
    hu2_eq ▸ hcomm_mem _ hu1_mem s81 hs
  have he2 : SemidirectProduct.inl (Multiplicative.ofAdd e2Vec81) ∈ S := hs1
  rw [eq_top_iff]; intro g _
  have hg_split : g = SemidirectProduct.inl g.left * SemidirectProduct.inr g.right := by
    ext <;> simp
  have hleft : SemidirectProduct.inl g.left ∈ S := by
    let v := Multiplicative.toAdd g.left
    have hv_vec : v = v 0 • e0Vec81 + v 1 • e1Vec81 + v 2 • e2Vec81 := by
      funext ⟨i, hi⟩
      interval_cases i <;>
        simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e0Vec81, e1Vec81, e2Vec81]
    have hleft_eq : g.left = Multiplicative.ofAdd (v 0 • e0Vec81 + v 1 • e1Vec81 + v 2 • e2Vec81) :=
      congrArg Multiplicative.ofAdd hv_vec
    have hpow_vec : ∀ (c : ZMod 3) (e : Fin 3 → ZMod 3),
        Multiplicative.ofAdd (c • e) =
          (Multiplicative.ofAdd e) ^ (ZMod.cast c : ℤ) := fun c e ↦ by
      apply Multiplicative.toAdd.injective
      rw [toAdd_zpow, toAdd_ofAdd, toAdd_ofAdd]
      funext i
      rw [Pi.smul_apply, smul_eq_mul, Pi.smul_apply, zsmul_eq_mul, ZMod.intCast_zmod_cast]
    have hinl_zpow : ∀ (x : Multiplicative (Fin 3 → ZMod 3)) (k : ℤ),
        (SemidirectProduct.inl x : WitnessK81) ^ k = SemidirectProduct.inl (x ^ k) :=
      fun x k ↦ (MonoidHom.map_zpow (SemidirectProduct.inl :
        Multiplicative (Fin 3 → ZMod 3) →* WitnessK81) x k).symm
    have hprod : SemidirectProduct.inl g.left =
        (SemidirectProduct.inl (Multiplicative.ofAdd e0Vec81) :
            WitnessK81) ^ (ZMod.cast (v 0) : ℤ) *
        (SemidirectProduct.inl (Multiplicative.ofAdd e1Vec81) :
            WitnessK81) ^ (ZMod.cast (v 1) : ℤ) *
        (SemidirectProduct.inl (Multiplicative.ofAdd e2Vec81) :
            WitnessK81) ^ (ZMod.cast (v 2) : ℤ) := by
      rw [hinl_zpow, hinl_zpow, hinl_zpow, ← MonoidHom.map_mul, ← MonoidHom.map_mul]
      congr 1
      rw [hleft_eq, ofAdd_add, ofAdd_add, hpow_vec, hpow_vec, hpow_vec]
    rw [hprod]
    exact mul_mem (mul_mem (zpow_mem he0 _) (zpow_mem he1 _)) (zpow_mem he2 _)
  have hright : SemidirectProduct.inr g.right ∈ S := by
    have hr : g.right = (Multiplicative.ofAdd (1 : ZMod 3)) ^
        (ZMod.cast (Multiplicative.toAdd g.right) : ℤ) := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul, ZMod.intCast_zmod_cast, mul_one]
    rw [hr, map_zpow]; exact zpow_mem hs _
  rw [hg_split]; exact mul_mem hleft hright

/-- First projection out of `oddPrimeMaxClassSubgroup s s₁ p m n` onto $K$ is surjective when
$K = \langle s, s_1 \rangle$. -/
theorem map_fst_oddPrimeMaxClassSubgroup_eq_top {K : Type*} [Group K] {s s₁ : K} (p m n : ℕ)
    (hgen : Subgroup.closure ({s, s₁} : Set K) = ⊤) :
    (oddPrimeMaxClassSubgroup s s₁ p m n).map (MonoidHom.fst K _) = ⊤ :=
  map_fst_oddPrimeMaxClassSubgroup p m n hgen

/-- $\Phi(K_{81}') = 1$ since $K_{81}' \cong (\mathbb{Z}/3\mathbb{Z})^2$ is elementary abelian. -/
theorem derivedFrattini_witnessK81 : derivedFrattini WitnessK81 = ⊥ := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [derivedFrattini_def, Subgroup.map_eq_bot_iff]
  have hK'_le_MK : commutator WitnessK81 ≤ MK81 := by
    have hMK_norm : MK81.Normal := SemidirectProduct.rightHom.normal_ker
    have hMK_cyc : IsCyclic (WitnessK81 ⧸ MK81) :=
      isCyclic_of_prime_card (p := 3)
        (MK81.index_eq_card.symm.trans index_and_isMulCommutative_MK81.1)
    exact Subgroup.Normal.quotient_commutative_iff_commutator_le.mp hMK_cyc.isMulCommutative
  have hK'3 : ∀ u : ↥(commutator WitnessK81), u ^ 3 = 1 := fun u ↦
    Subtype.ext (by simp [pow_three_of_mem_MK81 (hK'_le_MK u.2)])
  have hK'_comm : IsMulCommutative ↥(commutator WitnessK81) := by
    refine ⟨⟨fun a b ↦ Subtype.ext ?_⟩⟩
    change (a : WitnessK81) * b = b * a
    exact congrArg Subtype.val
      (index_and_isMulCommutative_MK81.2.is_comm.comm ⟨a.1, hK'_le_MK a.2⟩
        ⟨b.1, hK'_le_MK b.2⟩)
  have hfrat : frattini ↥(commutator WitnessK81) = ⊥ :=
    (isMaximalClassPGroup_witnessK81.isPGroup.to_subgroup _).frattini_eq_bot_iff.mpr
      ⟨hK'_comm, hK'3⟩
  rw [hfrat]; exact bot_le

/-- Derived Frattini subgroup of `oddPrimeMaxClassSubgroup s s₁ p m n` embeds as
$\Phi(K') \times 1 \times 1$. -/
theorem oddPrimeMaxClassSubgroup_derivedFrattini_eq {K : Type*} [Group K] {p : ℕ}
    [Fact p.Prime] [Finite K] (hK : IsPGroup p K) {s s₁ : K}
    (hgen : Subgroup.closure ({s, s₁} : Set K) = ⊤) (m n : ℕ) :
    (derivedFrattini ↥(oddPrimeMaxClassSubgroup s s₁ p m n)).map
        (oddPrimeMaxClassSubgroup s s₁ p m n).subtype =
      (derivedFrattini K).prod ⊥ :=
  oddPrimeMaxClassSubgroup_derivedFrattini hK hgen m n

/-- Every `oddPrimeMaxClassSubgroup s81 s1_81 3 m n` is a finite $3$-group. -/
theorem isPGroup_oddPrimeSubgroup_witnessK81 (m n : ℕ) :
    IsPGroup 3 ↥(oddPrimeMaxClassSubgroup s81 s1_81 3 m n) := by
  have hc : IsPGroup 3 (Multiplicative (ZMod (3 ^ m))) := IsPGroup.of_card (n := m) (by
    have : NeZero (3 ^ m) := ⟨pow_ne_zero m (by decide)⟩
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])
  have hd : IsPGroup 3 (Multiplicative (ZMod (3 ^ n))) := IsPGroup.of_card (n := n) (by
    have : NeZero (3 ^ n) := ⟨pow_ne_zero n (by decide)⟩
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])
  exact (IsPGroup.prod isMaximalClassPGroup_witnessK81.isPGroup (IsPGroup.prod hc hd)).to_subgroup _

/-- Every `oddPrimeMaxClassSubgroup s81 s1_81 3 m n` has rank $2$. -/
theorem rank_oddPrimeSubgroup_witnessK81 (m n : ℕ) :
    Group.rank ↥(oddPrimeMaxClassSubgroup s81 s1_81 3 m n) = 2 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let G := oddPrimeMaxClassSubgroup s81 s1_81 3 m n
  let xG0 : ↥G := ⟨(s81, Multiplicative.ofAdd (1 : ZMod (3 ^ m)), 1),
    Subgroup.subset_closure (by simp)⟩
  let yG0 : ↥G := ⟨(s1_81, 1, Multiplicative.ofAdd (1 : ZMod (3 ^ n))),
    Subgroup.subset_closure (by simp)⟩
  have hle2 : Group.rank ↥G ≤ 2 := by
    have hgen : Subgroup.closure ({xG0, yG0} : Set ↥G) = ⊤ := by
      rw [← Subgroup.map_subtype_inj, Subgroup.map_top, Subgroup.range_subtype,
        MonoidHom.map_closure]
      simp only [Set.image_insert_eq, Set.image_singleton, Subgroup.coe_subtype, xG0, yG0]
      rfl
    classical
    let S : Finset ↥G := insert xG0 {yG0}
    have hS : Subgroup.closure (S : Set ↥G) = ⊤ := by simpa [S] using hgen
    have hcardS : S.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
    exact (Group.rank_le (G := ↥G) hS).trans hcardS
  have hne1 : ¬ Group.rank ↥G ≤ 1 := fun h1 ↦ by
    have hcyc : IsCyclic ↥G := Group.isCyclic_iff_rank_le_one.mpr h1
    have hcomm : IsMulCommutative ↥G := hcyc.isMulCommutative
    have hbot : (commutator ↥G).map G.subtype = ⊥ := by
      rw [_root_.commutator_eq_bot, Subgroup.map_bot]
    rw [oddPrimeMaxClassSubgroup_commutator s81 s1_81 3 m n closure_s81_s1_81] at hbot
    have hcard : Nat.card ↥(commutator WitnessK81) = 9 :=
      isMaximalClassPGroup_witnessK81.natCard_commutator natCard_witnessK81
    have hKbot : commutator WitnessK81 = ⊥ := by
      ext k
      have hk : (k, (1 : Multiplicative (ZMod (3 ^ m))), (1 : Multiplicative (ZMod (3 ^ n)))) ∈
          (commutator WitnessK81).prod ⊥ ↔ k = 1 := by
        simpa [Subgroup.mem_bot] using SetLike.ext_iff.mp hbot (k, 1, 1)
      simpa [Subgroup.mem_prod] using hk
    rw [hKbot, Subgroup.card_bot] at hcard
    exact absurd hcard (by decide)
  exact le_antisymm hle2 (Nat.lt_of_not_ge hne1)

/-- Concrete Section 2 subgroup
`witnessG81 = ⟨(s, c, 1), (s_1, 1, d)⟩ ≤ WitnessK81 × C_27 × C_3` providing a joint non-vacuity
witness for Proposition 8 with $p = 3$ and $\Phi(G') = 1$ while $\Phi(N) \ne 1$. -/
@[expose] def witnessG81 : Subgroup (OddPrimeAmbient WitnessK81 3 3 1) :=
  oddPrimeMaxClassSubgroup s81 s1_81 3 3 1

/-- **Joint non-vacuity witness for Proposition 8 and the Section 2 construction (`p = 3`)**:
`witnessG81` satisfies every hypothesis of Section 2 (`main.tex`, lines 333–339) and Proposition 8
simultaneously, has $\Phi(G') = \bot$ while $\Phi(N) \ne \bot$, and instantiates
`nonempty_mulEquiv_derivedFrattiniCentralizer_of_rank_two`. -/
theorem witnessG81_satisfies_prop8 :
    IsPGroup 3 ↥witnessG81 ∧
      Group.rank ↥witnessG81 = 2 ∧
      (derivedFrattiniCentralizer ↥witnessG81).index = 3 ∧
      IsMulCommutative ↥(derivedFrattiniCentralizer ↥witnessG81) ∧
      derivedFrattini ↥witnessG81 = ⊥ ∧
      frattini ↥(derivedFrattiniCentralizer ↥witnessG81) ≠ ⊥ ∧
      Nonempty (↥(derivedFrattiniCentralizer ↥witnessG81) ≃*
        ↥(derivedFrattiniCentralizer ↥witnessG81)) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hpg : IsPGroup 3 ↥witnessG81 := isPGroup_oddPrimeSubgroup_witnessK81 3 1
  have hdcf := oddPrimeMaxClassSubgroup_derivedFrattiniCentralizer (by decide : Odd 3)
    isMaximalClassPGroup_witnessK81 natCard_witnessK81 le_rfl
    index_and_isMulCommutative_MK81.1 index_and_isMulCommutative_MK81.2 closure_s81_s1_81 3 1
  change derivedFrattiniCentralizer ↥witnessG81 = (MK81.prod ⊤).subgroupOf witnessG81 ∧
      (derivedFrattiniCentralizer ↥witnessG81).index = 3 ∧
      IsMulCommutative ↥(derivedFrattiniCentralizer ↥witnessG81) at hdcf
  have hderived : derivedFrattini ↥witnessG81 = ⊥ := by
    rw [← Subgroup.map_subtype_inj, Subgroup.map_bot]
    change (derivedFrattini ↥(oddPrimeMaxClassSubgroup s81 s1_81 3 3 1)).map
        (oddPrimeMaxClassSubgroup s81 s1_81 3 3 1).subtype = ⊥
    rw [oddPrimeMaxClassSubgroup_derivedFrattini isMaximalClassPGroup_witnessK81.isPGroup
        closure_s81_s1_81 3 1,
      derivedFrattini_witnessK81]
    exact Subgroup.bot_prod_bot
  let xG0 : ↥witnessG81 := ⟨(s81, Multiplicative.ofAdd (1 : ZMod (3 ^ 3)), 1),
    Subgroup.subset_closure (by simp)⟩
  have hxG0_3_in_N : xG0 ^ 3 ∈ derivedFrattiniCentralizer ↥witnessG81 := by
    rw [hdcf.1, Subgroup.mem_subgroupOf, Subgroup.mem_prod, and_iff_left (Subgroup.mem_top _)]
    change s81 ^ 3 ∈ MK81
    rw [s81_pow_three]; exact one_mem _
  have hxG0_9 : (xG0 ^ 3 : ↥witnessG81) ^ 3 ≠ 1 := fun h ↦ by
    have hv := congrArg (fun u : ↥witnessG81 ↦ (u : OddPrimeAmbient WitnessK81 3 3 1).2.1) h
    have hv' : (Multiplicative.ofAdd (1 : ZMod 27) ^ 3) ^ 3 = 1 := by
      simpa [xG0] using hv
    have hv_false : (Multiplicative.ofAdd (1 : ZMod 27) ^ 3) ^ 3 ≠ 1 := by decide
    exact hv_false hv'
  have hfratN : frattini ↥(derivedFrattiniCentralizer ↥witnessG81) ≠ ⊥ := by
    intro hbot
    have : Finite ↥(derivedFrattiniCentralizer ↥witnessG81) := inferInstance
    have h3 : (⟨xG0 ^ 3, hxG0_3_in_N⟩ : ↥(derivedFrattiniCentralizer ↥witnessG81)) ^ 3 = 1 :=
      ((hpg.to_subgroup _).frattini_eq_bot_iff.mp hbot).2 _
    exact hxG0_9 (congrArg Subtype.val h3)
  have hrank : Group.rank ↥witnessG81 = 2 := rank_oddPrimeSubgroup_witnessK81 3 1
  have hprop := nonempty_mulEquiv_derivedFrattiniCentralizer_of_rank_two
    (F := ZMod 3) (hNcomm := hdcf.2.2) hpg hpg hrank hdcf.2.1 AlgEquiv.refl
  exact ⟨hpg, hprop.1, hdcf.2.1, hdcf.2.2, hderived, hfratN, hprop.2.2.2⟩

end ConcreteWitnessK81

end Papers.arxiv_2406_01810

end

