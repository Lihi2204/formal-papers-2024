module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon R. Blackburn, William Cocke, Andrew
   Misseldine, Geetha Venkataraman, "Exponent-Critical Groups", arXiv:2401.07834,
   https://arxiv.org/abs/2401.07834, DOI: https://doi.org/10.1515/jgth-2024-0177. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07834.ClassTwoPresentationBase
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.PGroup

import PaperLib.GroupTheory.FiniteAbelian.InvariantFactors
import PaperLib.GroupTheory.PGroup.Frattini
import PaperLib.GroupTheory.QuotientGroup.CentralQuotient
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Int.GCD
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.Commutator

/-!
# Existence and Complete Classification of $2$-Generated $p$-Groups with $|P'| = p$

Building on `Papers.arxiv_2401_07834.ClassTwoPresentationBase`, this module proves that every
finite non-abelian $2$-generated $p$-group $P$ of order $p^n$ with $|P'| = p$ is isomorphic to
`Papers.arxiv_2401_07834.ClassTwoPresentedGroup p α β ρ σ` for suitable parameters
$1 \le \beta \le \alpha$, $\alpha + \beta = n - 1$, and $\rho, \sigma \in \{0, 1\}$, and
establishes the complete existence and uniqueness (`∃!`) classification for both odd primes $p$ and
$p = 2$.

## Main declarations

* `Papers.arxiv_2401_07834.exists_mulEquiv_classTwoPresentedGroup`: every finite non-abelian
  $2$-generated $p$-group of order $p^n$ with $|P'| = p$ is isomorphic to
  `ClassTwoPresentedGroup p α β ρ σ` with $1 \le \beta \le \alpha$, $\alpha + \beta = n - 1$,
  and $\rho, \sigma \le 1$.
* `Papers.arxiv_2401_07834.existsUnique_oddClassTwoParam_mulEquiv`: for an odd prime $p$, every
  such $P$ is isomorphic to `ClassTwoPresentedGroup p q.1 q.2.1 q.2.2.1 q.2.2.2` for a unique
  canonical parameter tuple `q` satisfying `Papers.arxiv_2401_07834.IsOddClassTwoParam n q`.
* `Papers.arxiv_2401_07834.existsUnique_twoClassTwoParam_mulEquiv`: for $p = 2$, every such $P$
  is isomorphic to `ClassTwoPresentedGroup 2 q.1 q.2.1 q.2.2.1 q.2.2.2` for a unique canonical
  parameter tuple `q` satisfying `Papers.arxiv_2401_07834.IsTwoClassTwoParam n q`.

## Source correspondence

* `main.tex`, `\label{expcriticalpgrp_nc2}` (Theorem 4.2,
  lines 276–310): existence and exact uniqueness classification of finite non-abelian
  $2$-generated $p$-groups of order $p^n$ with derived subgroup of order $p$.

## Formalization Notes

None.
-/

public section

open scoped commutatorElement

namespace Papers.arxiv_2401_07834

/-! ### 5. Existence of Canonical Presentations and Full Classification (`∃!`) -/

private lemma commutator_le_center_of_card_eq_prime {P : Type*} [Group P] {p n : ℕ}
    (hp : p.Prime) (hcard : Nat.card P = p ^ n) (hcomm : Nat.card (commutator P) = p) :
    commutator P ≤ Subgroup.center P := by
  have : Fact p.Prime := ⟨hp⟩
  have : Finite P := Nat.finite_of_card_ne_zero (hcard ▸ pow_ne_zero n hp.ne_zero)
  have hP : IsPGroup p P := IsPGroup.of_card hcard
  have hfix : (1 : commutator P) ∈ MulAction.fixedPoints (ConjAct P) (commutator P) :=
    fun g ↦ smul_one g
  have hPconj : IsPGroup p (ConjAct P) := hP.of_equiv ConjAct.toConjAct
  obtain ⟨u, hu_fix, hu_ne⟩ :=
    hPconj.exists_fixed_point_of_prime_dvd_card_of_fixed_point (α := commutator P)
      (by rw [hcomm]) hfix
  have hu_ord : orderOf u = p := by
    rcases (Nat.dvd_prime hp).mp (hcomm ▸ orderOf_dvd_natCard u) with h1 | hp_eq
    · exact absurd (orderOf_eq_one_iff.mp h1).symm hu_ne
    · exact hp_eq
  have htop : Subgroup.zpowers u = ⊤ :=
    Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hu_ord, hcomm])
  have hu_cent : (u : P) ∈ Subgroup.center P := by
    rw [Subgroup.mem_center_iff]; intro g
    exact mul_inv_eq_iff_eq_mul.mp (congrArg Subtype.val (hu_fix (ConjAct.toConjAct g)))
  intro x hx
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (htop ▸ Subgroup.mem_top (⟨x, hx⟩ : commutator P))
  rw [show x = ((⟨x, hx⟩ : commutator P) : P) from rfl, ← hk]
  exact zpow_mem hu_cent k

private lemma exists_mulEquiv_prod_of_invariantFactors_eq_two {Q : Type*} [CommGroup Q] [Finite Q]
    {d₁ d₂ : ℕ} (h1 : 1 < d₁) (hdvd : d₁ ∣ d₂) (h2 : 1 < d₂)
    (hd : CommGroup.invariantFactors Q = [d₁, d₂]) :
    Nonempty (Q ≃* Multiplicative (ZMod d₁) × Multiplicative (ZMod d₂)) := by
  have : NeZero d₁ := ⟨by omega⟩
  have : NeZero d₂ := ⟨by omega⟩
  have hchain : AddCommGroup.IsInvariantFactorChain [d₁, d₂] :=
    AddCommGroup.isInvariantFactorChain_cons_cons_iff.mpr
      ⟨h1, hdvd, AddCommGroup.isInvariantFactorChain_singleton_iff.mpr h2⟩
  have hinv_prod : CommGroup.invariantFactors
      (Multiplicative (ZMod d₁) × Multiplicative (ZMod d₂)) = [d₁, d₂] := by
    refine CommGroup.invariantFactors_eq_iff.mpr ⟨hchain, ⟨?_⟩⟩
    exact
      { toFun := fun xy i ↦ Fin.cases xy.1 (fun j ↦ Fin.cases xy.2 (fun k ↦ Fin.elim0 k) j) i
        invFun := fun f ↦ (f ⟨0, Nat.zero_lt_succ _⟩, f ⟨1, Nat.one_lt_succ_succ _⟩)
        left_inv := fun _ ↦ rfl
        right_inv := fun f ↦ by ext i; fin_cases i <;> rfl
        map_mul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl }
  exact CommGroup.nonempty_mulEquiv_iff_invariantFactors_eq.mpr (hd.trans hinv_prod.symm)

private lemma exists_abelianization_generators {P : Type*} [Group P] {p n : ℕ}
    (hp : p.Prime) (hnc : ¬ IsMulCommutative P) (hcard : Nat.card P = p ^ n)
    (hgen : ∃ x y : P, Subgroup.closure ({x, y} : Set P) = ⊤)
    (hcomm : Nat.card (commutator P) = p) :
    ∃ α β : ℕ, 1 ≤ β ∧ β ≤ α ∧ α + β + 1 = n ∧
      ∃ a₀ b₀ : P, Subgroup.closure ({a₀, b₀} : Set P) = ⊤ ∧
        a₀ ^ (p ^ α) ∈ commutator P ∧ b₀ ^ (p ^ β) ∈ commutator P := by
  have : Fact p.Prime := ⟨hp⟩
  have : Finite P := Nat.finite_of_card_ne_zero (hcard ▸ pow_ne_zero n hp.ne_zero)
  have hP : IsPGroup p P := IsPGroup.of_card hcard
  have hcz := commutator_le_center_of_card_eq_prime hp hcard hcomm
  let Q := Group.Abelianization P
  have : Finite Q := Quotient.finite _
  have : Group.FG Q := Monoid.fg_of_finite
  have hrk_le : Group.rank Q ≤ 2 := by
    classical
    obtain ⟨x, y, hxy⟩ := hgen
    let qx : Q := Group.Abelianization.of x
    let qy : Q := Group.Abelianization.of y
    let S : Finset Q := {qx, qy}
    have hS_cl : Subgroup.closure (S : Set Q) = ⊤ := by
      have hmap := congrArg (Subgroup.map Group.Abelianization.of) hxy
      rw [MonoidHom.map_closure, Set.image_pair,
        Subgroup.map_top_of_surjective _ QuotientGroup.mk_surjective] at hmap
      simpa [S] using hmap
    exact (Group.rank_le hS_cl).trans (by
      simpa [S] using Finset.card_le_two (a := qx) (b := qy))
  have hnot_cyc : ¬ IsCyclic Q := by
    intro hcyc
    let πZ : Q →* P ⧸ Subgroup.center P :=
      QuotientGroup.lift (commutator P) (QuotientGroup.mk' (Subgroup.center P))
        (fun x hx ↦ MonoidHom.mem_ker.mpr
          ((QuotientGroup.eq_one_iff (N := Subgroup.center P) x).mpr (hcz hx)))
    have hπZ_surj : Function.Surjective πZ := fun z ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center P) z
      exact ⟨Group.Abelianization.of g, rfl⟩
    obtain ⟨q₀, hq₀⟩ := IsCyclic.exists_generator (α := Q)
    have hZ_cyc : IsCyclic (P ⧸ Subgroup.center P) :=
      ⟨⟨πZ q₀, fun z ↦ by
        obtain ⟨q, rfl⟩ := hπZ_surj z; obtain ⟨k, rfl⟩ := hq₀ q
        exact ⟨k, (map_zpow πZ q₀ k).symm⟩⟩⟩
    exact hnc (MonoidHom.isMulCommutative_of_isCyclic_of_ker_le_center
      (QuotientGroup.mk' (Subgroup.center P)) (QuotientGroup.ker_mk' _).le)
  have hlen_gt1 : ¬ (CommGroup.invariantFactors Q).length ≤ 1 :=
    mt CommGroup.isCyclic_iff_length_invariantFactors_le_one.mpr hnot_cyc
  have hlen2 : (CommGroup.invariantFactors Q).length = 2 := by
    have hle := (CommGroup.rank_eq_length_invariantFactors Q).symm.trans_le hrk_le
    omega
  obtain ⟨d₁, d₂, hd_eq⟩ : ∃ d₁ d₂, CommGroup.invariantFactors Q = [d₁, d₂] := by
    rcases hL : CommGroup.invariantFactors Q with _ | ⟨d₁, _ | ⟨d₂, _ | _⟩⟩
    · rw [hL] at hlen2; cases hlen2
    · rw [hL] at hlen2; cases hlen2
    · exact ⟨d₁, d₂, rfl⟩
    · rw [hL] at hlen2; simp only [List.length_cons] at hlen2; omega
  obtain ⟨hd₁_gt1, hd_dvd, hd₂_chain⟩ := AddCommGroup.isInvariantFactorChain_cons_cons_iff.mp
    (hd_eq ▸ CommGroup.isInvariantFactorChain_invariantFactors Q)
  have hd₂_gt1 : 1 < d₂ := AddCommGroup.isInvariantFactorChain_singleton_iff.mp hd₂_chain
  have hn_pos : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · have : Subsingleton P := (Nat.card_eq_one_iff_unique.mp (by simpa using hcard)).1
      exact absurd ⟨⟨fun a b ↦ Subsingleton.elim _ _⟩⟩ hnc
    · exact hpos
  have hcardQ : Nat.card Q = p ^ (n - 1) := by
    have hprod := Subgroup.card_eq_card_quotient_mul_card_subgroup (commutator P)
    change Nat.card P = Nat.card Q * Nat.card (commutator P) at hprod
    rw [hcard, hcomm, show p ^ n = p ^ (n - 1) * p by
      conv_lhs => rw [← Nat.sub_add_cancel hn_pos]; rw [pow_succ]] at hprod
    exact Nat.eq_of_mul_eq_mul_right hp.pos hprod.symm
  have hd_prod : d₁ * d₂ = p ^ (n - 1) := by
    have h1 := CommGroup.prod_invariantFactors Q
    rw [hd_eq, List.prod_cons, List.prod_singleton, hcardQ] at h1; exact h1
  obtain ⟨β, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp ⟨d₂, hd_prod.symm⟩
  obtain ⟨α, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp ⟨p ^ β, by rw [mul_comm, hd_prod]⟩
  have hβ1 : 1 ≤ β := by
    rcases Nat.eq_zero_or_pos β with rfl | hpos
    · simp at hd₁_gt1
    · exact hpos
  have hβα : β ≤ α := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hd_dvd
  have hn_eq : α + β + 1 = n := by
    rw [← pow_add, add_comm β α] at hd_prod
    have h1 := Nat.pow_right_injective hp.two_le hd_prod; omega
  obtain ⟨eQ⟩ := exists_mulEquiv_prod_of_invariantFactors_eq_two hd₁_gt1 hd_dvd hd₂_gt1 hd_eq
  let qA : Q := eQ.symm (1, Multiplicative.ofAdd (1 : ZMod (p ^ α)))
  let qB : Q := eQ.symm (Multiplicative.ofAdd (1 : ZMod (p ^ β)), 1)
  obtain ⟨a₀, ha₀⟩ := QuotientGroup.mk_surjective qA
  obtain ⟨b₀, hb₀⟩ := QuotientGroup.mk_surjective qB
  have ha₀' : Group.Abelianization.of a₀ = qA := ha₀
  have hb₀' : Group.Abelianization.of b₀ = qB := hb₀
  have hclQ : Subgroup.closure ({qA, qB} : Set Q) = ⊤ := by
    rw [eq_top_iff]; intro q _
    obtain ⟨k₁, hk₁⟩ := ZMod.intCast_surjective (Multiplicative.toAdd (eQ q).1)
    obtain ⟨k₂, hk₂⟩ := ZMod.intCast_surjective (Multiplicative.toAdd (eQ q).2)
    have hq_eq : q = qA ^ k₂ * qB ^ k₁ := by
      apply eQ.injective
      rw [map_mul, map_zpow, map_zpow, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
      ext
      · change (eQ q).1 = 1 ^ k₂ * Multiplicative.ofAdd (1 : ZMod (p ^ β)) ^ k₁
        rw [one_zpow, one_mul, ← ofAdd_zsmul, zsmul_one, hk₁, ofAdd_toAdd]
      · change (eQ q).2 = Multiplicative.ofAdd (1 : ZMod (p ^ α)) ^ k₂ * 1 ^ k₁
        rw [one_zpow, mul_one, ← ofAdd_zsmul, zsmul_one, hk₂, ofAdd_toAdd]
    rw [hq_eq]
    exact mul_mem (zpow_mem (Subgroup.subset_closure (Set.mem_insert _ _)) k₂)
      (zpow_mem (Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))) k₁)
  have hclP : Subgroup.closure ({a₀, b₀} : Set P) = ⊤ := by
    refine (Subgroup.closure_eq_top_iff_quotient_frattini (G := P)).mpr ?_
    have : IsMulCommutative (P ⧸ frattini P) := hP.isMulCommutative_quotient_frattini
    let πF : Q →* P ⧸ frattini P := Group.Abelianization.lift (QuotientGroup.mk' (frattini P))
    have hmap := congrArg (Subgroup.map πF) hclQ
    rw [MonoidHom.map_closure, Set.image_pair,
      Subgroup.map_top_of_surjective _ (fun z ↦ by
        obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (frattini P) z
        exact ⟨Group.Abelianization.of g, Group.Abelianization.lift_apply_of _ g⟩)] at hmap
    have hπA : πF qA = QuotientGroup.mk' (frattini P) a₀ := by
      rw [← ha₀']; exact Group.Abelianization.lift_apply_of _ a₀
    have hπB : πF qB = QuotientGroup.mk' (frattini P) b₀ := by
      rw [← hb₀']; exact Group.Abelianization.lift_apply_of _ b₀
    rwa [Set.image_pair, ← hπA, ← hπB]
  have ha_mem : a₀ ^ (p ^ α) ∈ commutator P := by
    rw [← Group.Abelianization.ker_of P, MonoidHom.mem_ker, map_pow, ha₀']
    apply eQ.injective
    rw [map_pow, MulEquiv.apply_symm_apply]
    have h1 : eQ 1 = (1 : Multiplicative (ZMod (p ^ β)) × Multiplicative (ZMod (p ^ α))) :=
      map_one eQ
    rw [h1]
    apply Prod.ext
    · change (1 : Multiplicative (ZMod (p ^ β))) ^ (p ^ α) = 1; rw [one_pow]
    · change Multiplicative.ofAdd (1 : ZMod (p ^ α)) ^ (p ^ α) = 1
      rw [← ofAdd_nsmul, nsmul_one, ZMod.natCast_self]; rfl
  have hb_mem : b₀ ^ (p ^ β) ∈ commutator P := by
    rw [← Group.Abelianization.ker_of P, MonoidHom.mem_ker, map_pow, hb₀']
    apply eQ.injective
    rw [map_pow, MulEquiv.apply_symm_apply]
    have h1 : eQ 1 = (1 : Multiplicative (ZMod (p ^ β)) × Multiplicative (ZMod (p ^ α))) :=
      map_one eQ
    rw [h1]
    apply Prod.ext
    · change Multiplicative.ofAdd (1 : ZMod (p ^ β)) ^ (p ^ β) = 1
      rw [← ofAdd_nsmul, nsmul_one, ZMod.natCast_self]; rfl
    · change (1 : Multiplicative (ZMod (p ^ α))) ^ (p ^ β) = 1; rw [one_pow]
  exact ⟨α, β, hβ1, hβα, hn_eq, a₀, b₀, hclP, ha_mem, hb_mem⟩

private lemma exists_mulEquiv_of_relations {P : Type*} [Group P] {p n α β ρ σ : ℕ}
    (hp : p.Prime) (hα : 1 ≤ α) (hβ : 1 ≤ β) (hcard : Nat.card P = p ^ n)
    (hn : α + β + 1 = n) (hcomm : Nat.card (commutator P) = p)
    {a b : P} (hgen : Subgroup.closure ({a, b} : Set P) = ⊤)
    (ha : a ^ (p ^ α) = (a⁻¹ * b⁻¹ * a * b) ^ (p ^ ρ))
    (hb : b ^ (p ^ β) = (a⁻¹ * b⁻¹ * a * b) ^ (p ^ σ)) :
    Nonempty (P ≃* ClassTwoPresentedGroup p α β ρ σ) := by
  have : Finite P := Nat.finite_of_card_ne_zero (hcard ▸ pow_ne_zero n hp.ne_zero)
  have hcz := commutator_le_center_of_card_eq_prime hp hcard hcomm
  set c : P := a⁻¹ * b⁻¹ * a * b
  have hc_mem : c ∈ commutator P := by
    have h1 : ⁅a⁻¹, b⁻¹⁆ = c := by simp [c, commutatorElement_def]
    rw [← h1]; exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hcp : c ^ p = 1 := by
    have hdvd : orderOf (⟨c, hc_mem⟩ : commutator P) ∣ p := hcomm ▸ orderOf_dvd_natCard _
    exact congrArg Subtype.val (orderOf_dvd_iff_pow_eq_one.mp hdvd)
  have hca : Commute c a := (Subgroup.mem_center_iff.mp (hcz hc_mem) a).symm
  have hcb : Commute c b := (Subgroup.mem_center_iff.mp (hcz hc_mem) b).symm
  let φ := classTwoLift (p := p) (α := α) (β := β) (ρ := ρ) (σ := σ) a b hcp hca hcb ha hb
  have hsurj : Function.Surjective φ := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← hgen, Subgroup.closure_le]
    intro x hx; rcases Set.mem_insert_iff.mp hx with rfl | hxB
    · exact ⟨classTwoGenA p α β ρ σ, classTwoLift_genA _ _ _ _ _ _ _⟩
    · rw [Set.mem_singleton_iff.mp hxB]
      exact ⟨classTwoGenB p α β ρ σ, classTwoLift_genB _ _ _ _ _ _ _⟩
  have : Finite (ClassTwoPresentedGroup p α β ρ σ) := finite_classTwoPresentedGroup hp α β ρ σ
  have hcard_eq : Nat.card (ClassTwoPresentedGroup p α β ρ σ) = Nat.card P := by
    rw [natCard_classTwoPresentedGroup hp hα hβ ρ σ, hn, hcard]
  exact ⟨(MulEquiv.ofBijective φ (hsurj.bijective_of_nat_card_le hcard_eq.le)).symm⟩

private lemma commutator_eq_zpowers_of_pair {P : Type*} [Group P] {p n : ℕ}
    (hp : p.Prime) (hnc : ¬ IsMulCommutative P) (hcard : Nat.card P = p ^ n)
    (hcomm : Nat.card (commutator P) = p) {a b : P}
    (hgen : Subgroup.closure ({a, b} : Set P) = ⊤) :
    (a⁻¹ * b⁻¹ * a * b) ≠ 1 ∧ commutator P = Subgroup.zpowers (a⁻¹ * b⁻¹ * a * b) := by
  have : Finite P := Nat.finite_of_card_ne_zero (hcard ▸ pow_ne_zero n hp.ne_zero)
  set c : P := a⁻¹ * b⁻¹ * a * b
  have hc_mem : c ∈ commutator P := by
    rw [show c = ⁅a⁻¹, b⁻¹⁆ by simp [c, commutatorElement_def]]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hc_ne1 : c ≠ 1 := by
    intro hc1
    have hab : Commute a b := by
      rw [commute_iff_eq]; calc a * b = b * a * (a⁻¹ * b⁻¹ * a * b) := by group
        _ = b * a := by rw [show a⁻¹ * b⁻¹ * a * b = c from rfl, hc1, mul_one]
    have : IsMulCommutative P := ⟨⟨fun x y ↦ by
      have hx : x ∈ Subgroup.closure ({a, b} : Set P) := hgen ▸ Subgroup.mem_top x
      have hy : y ∈ Subgroup.closure ({a, b} : Set P) := hgen ▸ Subgroup.mem_top y
      have hle1 : Subgroup.closure ({a, b} : Set P) ≤ Subgroup.centralizer ({a, b} : Set P) := by
        rw [Subgroup.closure_le]; intro u hu; rcases Set.mem_insert_iff.mp hu with rfl | huB
        · rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]; intro v hv
          rcases Set.mem_insert_iff.mp hv with rfl | hvB
          · rfl
          · rw [Set.mem_singleton_iff.mp hvB]; exact hab.symm.eq
        · rw [Set.mem_singleton_iff.mp huB, SetLike.mem_coe, Subgroup.mem_centralizer_iff]
          intro v hv; rcases Set.mem_insert_iff.mp hv with rfl | hvB
          · exact hab.eq
          · rw [Set.mem_singleton_iff.mp hvB]
      have hle2 : Subgroup.closure ({a, b} : Set P) ≤ Subgroup.centralizer {x} := by
        rw [Subgroup.closure_le]; intro v hv; rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
        intro _ hz; rw [Set.mem_singleton_iff.mp hz]
        exact (Subgroup.mem_centralizer_iff.mp (hle1 hx) v hv).symm
      exact Subgroup.mem_centralizer_iff.mp (hle2 hy) x rfl⟩⟩
    exact hnc this
  have hcp : (⟨c, hc_mem⟩ : commutator P) ^ p = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (hcomm ▸ orderOf_dvd_natCard _)
  have hord : orderOf (⟨c, hc_mem⟩ : commutator P) = p := by
    rcases (Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one hcp) with h1 | hp_eq
    · exact absurd (congrArg Subtype.val (orderOf_eq_one_iff.mp h1)) hc_ne1
    · exact hp_eq
  have htop : Subgroup.zpowers (⟨c, hc_mem⟩ : commutator P) = ⊤ :=
    Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hord, hcomm])
  refine ⟨hc_ne1, le_antisymm (fun x hx ↦ ?_) (Subgroup.zpowers_le.mpr hc_mem)⟩
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (htop ▸ Subgroup.mem_top (⟨x, hx⟩ : commutator P))
  exact Subgroup.mem_zpowers_iff.mpr ⟨k, congrArg Subtype.val hk⟩

private lemma exists_nat_lt_pow_eq_of_mem_zpowers {P : Type*} [Group P] {p : ℕ} (hp : p.Prime)
    {c : P} (hord : orderOf c = p) {g : P} (hg : g ∈ Subgroup.zpowers c) :
    ∃ k : ℕ, k < p ∧ g = c ^ k := by
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
  have hcp : c ^ p = 1 := hord ▸ pow_orderOf_eq_one c
  refine ⟨(m % (p : ℤ)).toNat, ?_, ?_⟩
  · have h1 : m % (p : ℤ) < p := Int.emod_lt_of_pos m (Int.natCast_pos.mpr hp.pos)
    have h0 : 0 ≤ m % (p : ℤ) := Int.emod_nonneg m (Int.natCast_ne_zero.mpr hp.ne_zero)
    omega
  · have h0 : 0 ≤ m % (p : ℤ) := Int.emod_nonneg m (Int.natCast_ne_zero.mpr hp.ne_zero)
    have hmod : m = (p : ℤ) * (m / p) + ((m % (p : ℤ)).toNat : ℤ) := by
      have h1 := Int.mul_ediv_add_emod m (p : ℤ)
      omega
    conv_lhs => rw [hmod]
    rw [zpow_add, zpow_mul, zpow_natCast, hcp, one_zpow, one_mul, zpow_natCast]

/-- Every finite non-abelian $2$-generated $p$-group of order $p^n$ with $|P'| = p$ admits a
presentation `ClassTwoPresentedGroup p α β ρ σ` with $1 \le \beta \le \alpha$,
$\alpha + \beta = n - 1$, and $\rho, \sigma \le 1$. -/
theorem exists_mulEquiv_classTwoPresentedGroup {P : Type*} [Group P] {p n : ℕ} (hp : p.Prime)
    (hnc : ¬ IsMulCommutative P) (hcard : Nat.card P = p ^ n)
    (hgen : ∃ x y : P, Subgroup.closure ({x, y} : Set P) = ⊤)
    (hcomm : Nat.card (commutator P) = p) :
    ∃ α β ρ σ : ℕ, 1 ≤ β ∧ β ≤ α ∧ α + β + 1 = n ∧ ρ ≤ 1 ∧ σ ≤ 1 ∧
      Nonempty (P ≃* ClassTwoPresentedGroup p α β ρ σ) := by
  have : Finite P := Nat.finite_of_card_ne_zero (hcard ▸ pow_ne_zero n hp.ne_zero)
  have hcz := commutator_le_center_of_card_eq_prime hp hcard hcomm
  obtain ⟨α, β, hβ1, hβα, hn_eq, a₀, b₀, hcl₀, ha₀_mem, hb₀_mem⟩ :=
    exists_abelianization_generators hp hnc hcard hgen hcomm
  have hα1 : 1 ≤ α := hβ1.trans hβα
  obtain ⟨hc₀_ne1, hcomm_eq₀⟩ := commutator_eq_zpowers_of_pair hp hnc hcard hcomm hcl₀
  set c₀ := a₀⁻¹ * b₀⁻¹ * a₀ * b₀
  have hc₀_mem : c₀ ∈ commutator P := by rw [hcomm_eq₀]; exact Subgroup.mem_zpowers c₀
  have hc₀_ord : orderOf c₀ = p := by
    have hcp : c₀ ^ p = 1 := by
      have h1 : (⟨c₀, hc₀_mem⟩ : commutator P) ^ p = 1 :=
        orderOf_dvd_iff_pow_eq_one.mp (hcomm ▸ orderOf_dvd_natCard _)
      exact congrArg Subtype.val h1
    rcases (Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one hcp) with h1 | hp_eq
    · exact absurd (orderOf_eq_one_iff.mp h1) hc₀_ne1
    · exact hp_eq
  have hcp : c₀ ^ p = 1 := hc₀_ord ▸ pow_orderOf_eq_one c₀
  rw [hcomm_eq₀] at ha₀_mem hb₀_mem
  obtain ⟨r, hr_lt, ha₀_pow⟩ := exists_nat_lt_pow_eq_of_mem_zpowers hp hc₀_ord ha₀_mem
  obtain ⟨s, hs_lt, hb₀_pow⟩ := exists_nat_lt_pow_eq_of_mem_zpowers hp hc₀_ord hb₀_mem
  have ha₀_ord : a₀ ^ (p ^ (α + 1)) = 1 := by
    have h1 : (a₀ ^ (p ^ α)) ^ p = 1 := by
      rw [ha₀_pow, ← pow_mul, mul_comm r p, pow_mul, hcp]
      exact one_pow r
    rwa [← pow_mul, ← pow_succ] at h1
  have hb₀_ord : b₀ ^ (p ^ (β + 1)) = 1 := by
    have h1 : (b₀ ^ (p ^ β)) ^ p = 1 := by
      rw [hb₀_pow, ← pow_mul, mul_comm s p, pow_mul, hcp]
      exact one_pow s
    rwa [← pow_mul, ← pow_succ] at h1
  have hc₀_pow_comm :
      ∀ u v : ℕ, (a₀ ^ u)⁻¹ * (b₀ ^ v)⁻¹ * (a₀ ^ u) * (b₀ ^ v) = c₀ ^ (u * v) := by
    intro u v
    have hca_inv : Commute a₀⁻¹ ⁅a₀⁻¹, b₀⁻¹⁆ := by
      have hmem : ⁅a₀⁻¹, b₀⁻¹⁆ ∈ Subgroup.zpowers c₀ := by
        rw [← hcomm_eq₀]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
      rw [commute_iff_eq]; exact Subgroup.mem_center_iff.mp (hcz (hcomm_eq₀ ▸ hmem)) a₀⁻¹
    have hcb_inv : Commute b₀⁻¹ ⁅a₀⁻¹, b₀⁻¹⁆ := by
      have hmem : ⁅a₀⁻¹, b₀⁻¹⁆ ∈ Subgroup.zpowers c₀ := by
        rw [← hcomm_eq₀]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
      rw [commute_iff_eq]; exact Subgroup.mem_center_iff.mp (hcz (hcomm_eq₀ ▸ hmem)) b₀⁻¹
    have hinv_c : ⁅a₀⁻¹, b₀⁻¹⁆ = c₀ := by simp [c₀, commutatorElement_def]
    have h1 : ⁅(a₀⁻¹) ^ u, (b₀⁻¹) ^ v⁆ = c₀ ^ (u * v) := by
      have ha_pow : ⁅(a₀⁻¹) ^ u, b₀⁻¹⁆ = ⁅a₀⁻¹, b₀⁻¹⁆ ^ u :=
        (hca_inv.commutatorElement_pow_left u).symm
      have hb_comp : Commute b₀⁻¹ ⁅(a₀⁻¹) ^ u, b₀⁻¹⁆ := ha_pow ▸ hcb_inv.pow_right u
      rw [← hb_comp.commutatorElement_pow_right v, ha_pow, hinv_c, pow_mul]
    rw [show (a₀ ^ u)⁻¹ * (b₀ ^ v)⁻¹ * (a₀ ^ u) * (b₀ ^ v) = ⁅(a₀⁻¹) ^ u, (b₀⁻¹) ^ v⁆ by
      simp [commutatorElement_def, inv_pow], h1]
  have hgen_pow : ∀ {u v : ℕ}, Nat.Coprime u p → Nat.Coprime v p →
      Subgroup.closure ({a₀ ^ u, b₀ ^ v} : Set P) = ⊤ := by
    intro u v hu hv
    rw [eq_top_iff, ← hcl₀, Subgroup.closure_le]
    intro g hg; rcases Set.mem_insert_iff.mp hg with hga | hgB
    · obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime (hu.pow_right (α + 1))
        (one_lt_pow' hp.one_lt (Nat.succ_ne_zero α))
      have hdiv : p ^ (α + 1) * (u * m / p ^ (α + 1)) + 1 = u * m := by
        have h := Nat.div_add_mod (u * m) (p ^ (α + 1))
        rwa [hm] at h
      have hq : a₀ = (a₀ ^ u) ^ m := by
        calc a₀ = a₀ ^ 1 := (pow_one a₀).symm
          _ = (a₀ ^ (p ^ (α + 1))) ^ (u * m / p ^ (α + 1)) * a₀ ^ 1 := by
              rw [ha₀_ord, one_pow, one_mul]
          _ = a₀ ^ (p ^ (α + 1) * (u * m / p ^ (α + 1)) + 1) := by
              rw [← pow_mul, ← pow_add]
          _ = a₀ ^ (u * m) := by rw [hdiv]
          _ = (a₀ ^ u) ^ m := pow_mul a₀ u m
      have ha_mem : a₀ ∈ Subgroup.closure ({a₀ ^ u, b₀ ^ v} : Set P) := by
        have hmem : (a₀ ^ u) ^ m ∈ Subgroup.closure ({a₀ ^ u, b₀ ^ v} : Set P) :=
          pow_mem (Subgroup.subset_closure (Set.mem_insert (a₀ ^ u) {b₀ ^ v})) m
        rwa [← hq] at hmem
      rwa [hga]
    · rw [Set.mem_singleton_iff.mp hgB]
      obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime (hv.pow_right (β + 1))
        (one_lt_pow' hp.one_lt (Nat.succ_ne_zero β))
      have hdiv : p ^ (β + 1) * (v * m / p ^ (β + 1)) + 1 = v * m := by
        have h := Nat.div_add_mod (v * m) (p ^ (β + 1))
        rwa [hm] at h
      have hq : b₀ = (b₀ ^ v) ^ m := by
        calc b₀ = b₀ ^ 1 := (pow_one b₀).symm
          _ = (b₀ ^ (p ^ (β + 1))) ^ (v * m / p ^ (β + 1)) * b₀ ^ 1 := by
              rw [hb₀_ord, one_pow, one_mul]
          _ = b₀ ^ (p ^ (β + 1) * (v * m / p ^ (β + 1)) + 1) := by
              rw [← pow_mul, ← pow_add]
          _ = b₀ ^ (v * m) := by rw [hdiv]
          _ = (b₀ ^ v) ^ m := pow_mul b₀ v m
      have hmem : (b₀ ^ v) ^ m ∈ Subgroup.closure ({a₀ ^ u, b₀ ^ v} : Set P) :=
        pow_mem (Subgroup.subset_closure (Set.mem_insert_of_mem (a₀ ^ u)
          (Set.mem_singleton (b₀ ^ v)))) m
      rwa [← hq] at hmem
  by_cases hr0 : r = 0 <;> by_cases hs0 : s = 0
  · refine ⟨α, β, 1, 1, hβ1, hβα, hn_eq, le_rfl, le_rfl, ?_⟩
    exact exists_mulEquiv_of_relations hp hα1 hβ1 hcard hn_eq hcomm hcl₀
      (by rw [ha₀_pow, hr0, pow_zero, pow_one, hcp])
      (by rw [hb₀_pow, hs0, pow_zero, pow_one, hcp])
  · have hs_cop : Nat.Coprime s p :=
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hs0) hs_lt)).symm
    refine ⟨α, β, 1, 0, hβ1, hβα, hn_eq, le_rfl, zero_le_one, ?_⟩
    refine exists_mulEquiv_of_relations hp hα1 hβ1 hcard hn_eq hcomm
      (hgen_pow hs_cop (Nat.coprime_one_left p)) ?_ ?_
    · rw [pow_one, pow_one, show (a₀ ^ s)⁻¹ * b₀⁻¹ * a₀ ^ s * b₀ =
          (a₀ ^ s)⁻¹ * (b₀ ^ 1)⁻¹ * a₀ ^ s * b₀ ^ 1 by simp, hc₀_pow_comm s 1, mul_one,
        ← pow_mul, mul_comm s (p ^ α), pow_mul, ha₀_pow, hr0, pow_zero, one_pow,
        ← pow_mul, mul_comm s p, pow_mul, hcp, one_pow]
    · rw [pow_one, pow_zero, pow_one, show (a₀ ^ s)⁻¹ * b₀⁻¹ * a₀ ^ s * b₀ =
          (a₀ ^ s)⁻¹ * (b₀ ^ 1)⁻¹ * a₀ ^ s * b₀ ^ 1 by simp, hc₀_pow_comm s 1, mul_one, hb₀_pow]
  · have hr_cop : Nat.Coprime r p :=
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hr0) hr_lt)).symm
    refine ⟨α, β, 0, 1, hβ1, hβα, hn_eq, zero_le_one, le_rfl, ?_⟩
    refine exists_mulEquiv_of_relations hp hα1 hβ1 hcard hn_eq hcomm
      (hgen_pow (Nat.coprime_one_left p) hr_cop) ?_ ?_
    · rw [pow_one, pow_zero, pow_one, show a₀⁻¹ * (b₀ ^ r)⁻¹ * a₀ * b₀ ^ r =
          (a₀ ^ 1)⁻¹ * (b₀ ^ r)⁻¹ * a₀ ^ 1 * b₀ ^ r by simp, hc₀_pow_comm 1 r, one_mul, ha₀_pow]
    · rw [pow_one, pow_one, show a₀⁻¹ * (b₀ ^ r)⁻¹ * a₀ * b₀ ^ r =
          (a₀ ^ 1)⁻¹ * (b₀ ^ r)⁻¹ * a₀ ^ 1 * b₀ ^ r by simp, hc₀_pow_comm 1 r, one_mul,
        ← pow_mul, mul_comm r (p ^ β), pow_mul, hb₀_pow, hs0, pow_zero, one_pow,
        ← pow_mul, mul_comm r p, pow_mul, hcp, one_pow]
  · have hr_cop : Nat.Coprime r p :=
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hr0) hr_lt)).symm
    have hs_cop : Nat.Coprime s p :=
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hs0) hs_lt)).symm
    refine ⟨α, β, 0, 0, hβ1, hβα, hn_eq, zero_le_one, zero_le_one, ?_⟩
    refine exists_mulEquiv_of_relations hp hα1 hβ1 hcard hn_eq hcomm
      (hgen_pow hs_cop hr_cop) ?_ ?_
    · rw [pow_zero, pow_one, hc₀_pow_comm s r, ← pow_mul, mul_comm s (p ^ α), pow_mul, ha₀_pow,
        ← pow_mul, mul_comm r s]
    · rw [pow_zero, pow_one, hc₀_pow_comm s r, ← pow_mul, mul_comm r (p ^ β), pow_mul, hb₀_pow,
        ← pow_mul]

private lemma mulEquiv_zero_one_of_zero_zero {p α β : ℕ} (hp : p.Prime)
    (hβ : 1 ≤ β) (hβα : β ≤ α) (hdvd : p ∣ p ^ (α - β) * (p ^ β).choose 2) :
    Nonempty (ClassTwoPresentedGroup p α β 0 0 ≃* ClassTwoPresentedGroup p α β 0 1) := by
  have hα : 1 ≤ α := hβ.trans hβα
  have : Finite (ClassTwoPresentedGroup p α β 0 0) := finite_classTwoPresentedGroup hp α β 0 0
  have : Finite (ClassTwoPresentedGroup p α β 0 1) := finite_classTwoPresentedGroup hp α β 0 1
  set G := ClassTwoPresentedGroup p α β 0 1
  set a := classTwoGenA p α β 0 1; set b := classTwoGenB p α β 0 1
  set c := classTwoComm p α β 0 1
  have hcp : c ^ p = 1 := classTwoComm_pow_eq_one p α β 0 1
  have hca : Commute c a := commute_classTwoComm_genA p α β 0 1
  have hcb : Commute c b := commute_classTwoComm_genB p α β 0 1
  set m := p ^ (α - β)
  set a' := a; set b' := b * a ^ m
  have hcomm_ab' : a'⁻¹ * b'⁻¹ * a' * b' = c := by
    have hca_m : Commute c (a ^ m) := hca.pow_right m
    calc a'⁻¹ * b'⁻¹ * a' * b'
        = a⁻¹ * ((a ^ m)⁻¹ * b⁻¹) * a * (b * a ^ m) := by
          simp only [a', b', mul_inv_rev, mul_assoc]
      _ = (a ^ m)⁻¹ * (a⁻¹ * b⁻¹ * a * b) * a ^ m := by
          have hcomm_a_m : Commute a⁻¹ (a ^ m)⁻¹ := (Commute.pow_right rfl m).inv_left.inv_right
          calc a⁻¹ * ((a ^ m)⁻¹ * b⁻¹) * a * (b * a ^ m)
              = (a⁻¹ * (a ^ m)⁻¹) * b⁻¹ * a * b * a ^ m := by simp only [mul_assoc]
            _ = ((a ^ m)⁻¹ * a⁻¹) * b⁻¹ * a * b * a ^ m := by rw [hcomm_a_m.eq]
            _ = (a ^ m)⁻¹ * (a⁻¹ * b⁻¹ * a * b) * a ^ m := by simp only [mul_assoc]
      _ = (a ^ m)⁻¹ * c * a ^ m := by rw [← classTwoComm_def]
      _ = (a ^ m)⁻¹ * (a ^ m * c) := by rw [mul_assoc, hca_m.eq]
      _ = c := by group
  have ha' : a' ^ (p ^ α) = (a'⁻¹ * b'⁻¹ * a' * b') ^ (p ^ 0) := by
    rw [hcomm_ab', pow_zero, pow_one, classTwoGenA_pow_eq, pow_zero, pow_one]
  have hb' : b' ^ (p ^ β) = (a'⁻¹ * b'⁻¹ * a' * b') ^ (p ^ 0) := by
    rw [hcomm_ab', pow_zero, pow_one]
    have hba_m : ⁅a ^ m, b⁆ = c ^ m := by
      have h1 : Commute a ⁅a, b⁆ := by rw [commutatorElement_genA_genB]; exact hca.symm
      rw [← h1.commutatorElement_pow_left m, commutatorElement_genA_genB]
    have hc_b : Commute b ⁅a ^ m, b⁆ := by rw [hba_m]; exact hcb.symm.pow_right m
    have hc_am : Commute (a ^ m) ⁅a ^ m, b⁆ := by
      rw [hba_m]; exact (hca.symm.pow_left m).pow_right m
    rw [show b' = b * a ^ m from rfl,
      hc_b.mul_pow_eq_pow_mul_pow_mul_commutatorElement_pow_choose_two hc_am (p ^ β),
      classTwoGenB_pow_eq, pow_one, hcp, one_mul, ← pow_mul,
      show m * p ^ β = p ^ α by rw [← pow_add, Nat.sub_add_cancel hβα],
      classTwoGenA_pow_eq, pow_zero, pow_one, hba_m, ← pow_mul]
    obtain ⟨q, hq⟩ := hdvd
    rw [hq, mul_comm p q, pow_mul]
    calc c * (c ^ q) ^ p = c * (c ^ p) ^ q := by rw [← pow_mul, mul_comm q p, pow_mul]
      _ = c := by rw [hcp, one_pow, mul_one]
  have hcl' : Subgroup.closure ({a', b'} : Set G) = ⊤ := by
    rw [eq_top_iff, ← closure_classTwoGenA_genB p α β 0 1, Subgroup.closure_le]
    intro g hg; rcases Set.mem_insert_iff.mp hg with rfl | hgB
    · exact Subgroup.subset_closure (Set.mem_insert _ _)
    · rw [Set.mem_singleton_iff.mp hgB]
      have ha_mem : a ∈ Subgroup.closure ({a', b'} : Set G) :=
        Subgroup.subset_closure (Set.mem_insert _ _)
      have hb'_mem : b' ∈ Subgroup.closure ({a', b'} : Set G) :=
        Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      have hb_eq : classTwoGenB p α β 0 1 = b' * (a ^ m)⁻¹ := by
        change b = b * a ^ m * (a ^ m)⁻¹; group
      rw [hb_eq]; exact mul_mem hb'_mem (inv_mem (pow_mem ha_mem m))
  let φ := classTwoLift (p := p) (α := α) (β := β) (ρ := 0) (σ := 0) a' b'
    (by rw [hcomm_ab', hcp]) (by rw [hcomm_ab']; exact hca)
    (by rw [hcomm_ab']; exact hcb.mul_right (hca.pow_right m)) ha' hb'
  have hsurj : Function.Surjective φ := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← hcl', Subgroup.closure_le]
    intro x hx; rcases Set.mem_insert_iff.mp hx with rfl | hxB
    · exact ⟨classTwoGenA p α β 0 0, classTwoLift_genA _ _ _ _ _ _ _⟩
    · rw [Set.mem_singleton_iff.mp hxB]
      exact ⟨classTwoGenB p α β 0 0, classTwoLift_genB _ _ _ _ _ _ _⟩
  have hcard_eq : Nat.card (ClassTwoPresentedGroup p α β 0 0) = Nat.card G := by
    rw [natCard_classTwoPresentedGroup hp hα hβ 0 0,
      natCard_classTwoPresentedGroup hp hα hβ 0 1]
  exact ⟨MulEquiv.ofBijective φ (hsurj.bijective_of_nat_card_le hcard_eq.le)⟩

private lemma mulEquiv_zero_one_of_one_zero_of_eq {p α : ℕ} (hp : p.Prime) (hα : 1 ≤ α) :
    Nonempty (ClassTwoPresentedGroup p α α 1 0 ≃* ClassTwoPresentedGroup p α α 0 1) := by
  have : Finite (ClassTwoPresentedGroup p α α 1 0) := finite_classTwoPresentedGroup hp α α 1 0
  have : Finite (ClassTwoPresentedGroup p α α 0 1) := finite_classTwoPresentedGroup hp α α 0 1
  set G := ClassTwoPresentedGroup p α α 0 1
  set a := classTwoGenA p α α 0 1; set b := classTwoGenB p α α 0 1
  set c := classTwoComm p α α 0 1
  have hcp : c ^ p = 1 := classTwoComm_pow_eq_one p α α 0 1
  have hca : Commute c a := commute_classTwoComm_genA p α α 0 1
  have hcb : Commute c b := commute_classTwoComm_genB p α α 0 1
  set a' := b⁻¹; set b' := a
  have hcomm_ab' : a'⁻¹ * b'⁻¹ * a' * b' = c := by
    have hinv : b * a⁻¹ * b⁻¹ = c * a⁻¹ := by
      have h1 : b * a * b⁻¹ = a * c⁻¹ := by
        have hba : b * a = a * b * c⁻¹ := by
          rw [show c = a⁻¹ * b⁻¹ * a * b from classTwoComm_def p α α 0 1]; group
        calc b * a * b⁻¹ = (a * b * c⁻¹) * b⁻¹ := by rw [hba]
          _ = a * (b * (c⁻¹ * b⁻¹)) := by group
          _ = a * (b * (b⁻¹ * c⁻¹)) := by rw [hcb.inv_left.inv_right.eq]
          _ = a * c⁻¹ := by group
      have h2 : (b * a * b⁻¹)⁻¹ = (a * c⁻¹)⁻¹ := congrArg Inv.inv h1
      calc b * a⁻¹ * b⁻¹ = (b * a * b⁻¹)⁻¹ := by group
        _ = (a * c⁻¹)⁻¹ := h2
        _ = c * a⁻¹ := by rw [mul_inv_rev, inv_inv]
    calc a'⁻¹ * b'⁻¹ * a' * b' = (b * a⁻¹ * b⁻¹) * a := by simp only [a', b', inv_inv, mul_assoc]
      _ = c := by rw [hinv]; group
  have ha' : a' ^ (p ^ α) = (a'⁻¹ * b'⁻¹ * a' * b') ^ (p ^ 1) := by
    rw [hcomm_ab', pow_one, hcp, inv_pow, classTwoGenB_pow_eq, pow_one, hcp, inv_one]
  have hb' : b' ^ (p ^ α) = (a'⁻¹ * b'⁻¹ * a' * b') ^ (p ^ 0) := by
    rw [hcomm_ab', pow_zero, pow_one, classTwoGenA_pow_eq, pow_zero, pow_one]
  have hcl' : Subgroup.closure ({a', b'} : Set G) = ⊤ := by
    rw [eq_top_iff, ← closure_classTwoGenA_genB p α α 0 1, Subgroup.closure_le]
    intro g hg; rcases Set.mem_insert_iff.mp hg with rfl | hgB
    · exact Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    · rw [Set.mem_singleton_iff.mp hgB]
      change b ∈ Subgroup.closure ({a', b'} : Set G)
      rw [show b = a'⁻¹ by simp [a']]
      exact inv_mem (Subgroup.subset_closure (Set.mem_insert _ _))
  let φ := classTwoLift (p := p) (α := α) (β := α) (ρ := 1) (σ := 0) a' b'
    (by rw [hcomm_ab', hcp]) (by rw [hcomm_ab']; exact hcb.inv_right)
    (by rw [hcomm_ab']; exact hca) ha' hb'
  have hsurj : Function.Surjective φ := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← hcl', Subgroup.closure_le]
    intro x hx; rcases Set.mem_insert_iff.mp hx with rfl | hxB
    · exact ⟨classTwoGenA p α α 1 0, classTwoLift_genA _ _ _ _ _ _ _⟩
    · rw [Set.mem_singleton_iff.mp hxB]
      exact ⟨classTwoGenB p α α 1 0, classTwoLift_genB _ _ _ _ _ _ _⟩
  have hcard_eq : Nat.card (ClassTwoPresentedGroup p α α 1 0) = Nat.card G := by
    rw [natCard_classTwoPresentedGroup hp hα hα 1 0,
      natCard_classTwoPresentedGroup hp hα hα 0 1]
  exact ⟨MulEquiv.ofBijective φ (hsurj.bijective_of_nat_card_le hcard_eq.le)⟩

private lemma mulEquiv_one_one_of_zero_one_of_two_one :
    Nonempty (ClassTwoPresentedGroup 2 1 1 0 1 ≃* ClassTwoPresentedGroup 2 1 1 1 1) := by
  have : Finite (ClassTwoPresentedGroup 2 1 1 0 1) :=
    finite_classTwoPresentedGroup Nat.prime_two 1 1 0 1
  have : Finite (ClassTwoPresentedGroup 2 1 1 1 1) :=
    finite_classTwoPresentedGroup Nat.prime_two 1 1 1 1
  set G := ClassTwoPresentedGroup 2 1 1 1 1
  set a := classTwoGenA 2 1 1 1 1; set b := classTwoGenB 2 1 1 1 1
  set c := classTwoComm 2 1 1 1 1
  have hc2 : c ^ 2 = 1 := classTwoComm_pow_eq_one 2 1 1 1 1
  have hca : Commute c a := commute_classTwoComm_genA 2 1 1 1 1
  have hcb : Commute c b := commute_classTwoComm_genB 2 1 1 1 1
  set a' := a * b; set b' := b
  have hcomm_ab' : a'⁻¹ * b'⁻¹ * a' * b' = c := by
    calc a'⁻¹ * b'⁻¹ * a' * b' = b⁻¹ * (a⁻¹ * b⁻¹ * a * b) * b := by simp [a', b', mul_assoc]
      _ = b⁻¹ * (c * b) := by
        rw [show c = a⁻¹ * b⁻¹ * a * b from classTwoComm_def 2 1 1 1 1, mul_assoc]
      _ = b⁻¹ * (b * c) := by rw [hcb.eq]
      _ = c := by group
  have ha' : a' ^ (2 ^ 1) = (a'⁻¹ * b'⁻¹ * a' * b') ^ (2 ^ 0) := by
    rw [hcomm_ab', pow_zero, pow_one, pow_one]
    have ha2 : a ^ 2 = 1 := by simpa [hc2] using classTwoGenA_pow_eq 2 1 1 1 1
    have hb2 : b ^ 2 = 1 := by simpa [hc2] using classTwoGenB_pow_eq 2 1 1 1 1
    have hcinv : c⁻¹ = c := inv_eq_of_mul_eq_one_right (by simpa [sq] using hc2)
    have hba : b * a = a * b * c⁻¹ := by
      rw [show c = a⁻¹ * b⁻¹ * a * b from classTwoComm_def 2 1 1 1 1]; group
    calc (a * b) ^ 2 = a * b * (a * b) := sq _
      _ = a * (b * a) * b := by simp only [mul_assoc]
      _ = a * (a * b * c⁻¹) * b := by rw [hba]
      _ = (a * a) * (b * c⁻¹ * b) := by simp only [mul_assoc]
      _ = a ^ 2 * (b * b * c⁻¹) := by
          rw [← sq, mul_assoc b c⁻¹, hcb.inv_left.eq, ← mul_assoc b b]
      _ = c := by rw [ha2, ← sq, hb2, hcinv, one_mul, one_mul]
  have hb' : b' ^ (2 ^ 1) = (a'⁻¹ * b'⁻¹ * a' * b') ^ (2 ^ 1) := by
    rw [hcomm_ab']; exact classTwoGenB_pow_eq 2 1 1 1 1
  have hcl' : Subgroup.closure ({a', b'} : Set G) = ⊤ := by
    rw [eq_top_iff, ← closure_classTwoGenA_genB 2 1 1 1 1, Subgroup.closure_le]
    intro g hg; rcases Set.mem_insert_iff.mp hg with rfl | hgB
    · have ha'_mem : a' ∈ Subgroup.closure ({a', b'} : Set G) :=
        Subgroup.subset_closure (Set.mem_insert _ _)
      have hb'_mem : b' ∈ Subgroup.closure ({a', b'} : Set G) :=
        Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      change a ∈ Subgroup.closure ({a', b'} : Set G)
      rw [show a = a' * b'⁻¹ by simp [a', b']]
      exact mul_mem ha'_mem (inv_mem hb'_mem)
    · rw [Set.mem_singleton_iff.mp hgB]
      exact Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  let φ := classTwoLift (p := 2) (α := 1) (β := 1) (ρ := 0) (σ := 1) a' b'
    (by rw [hcomm_ab', hc2]) (by rw [hcomm_ab']; exact hca.mul_right hcb)
    (by rw [hcomm_ab']; exact hcb) ha' hb'
  have hsurj : Function.Surjective φ := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← hcl', Subgroup.closure_le]
    intro x hx; rcases Set.mem_insert_iff.mp hx with rfl | hxB
    · exact ⟨classTwoGenA 2 1 1 0 1, classTwoLift_genA _ _ _ _ _ _ _⟩
    · rw [Set.mem_singleton_iff.mp hxB]
      exact ⟨classTwoGenB 2 1 1 0 1, classTwoLift_genB _ _ _ _ _ _ _⟩
  have hcard_eq : Nat.card (ClassTwoPresentedGroup 2 1 1 0 1) = Nat.card G := by
    rw [natCard_classTwoPresentedGroup Nat.prime_two le_rfl le_rfl 0 1,
      natCard_classTwoPresentedGroup Nat.prime_two le_rfl le_rfl 1 1]
  exact ⟨MulEquiv.ofBijective φ (hsurj.bijective_of_nat_card_le hcard_eq.le)⟩

private lemma dvd_choose_of_odd {p α β : ℕ} (hodd : Odd p) (hβ : 1 ≤ β) :
    p ∣ p ^ (α - β) * (p ^ β).choose 2 := by
  refine dvd_mul_of_dvd_right ?_ _
  rw [Nat.choose_two_right]
  obtain ⟨t, ht⟩ := hodd.pow (n := β)
  have hsub : p ^ β - 1 = 2 * t := by rw [ht]; omega
  rw [hsub, mul_comm (p ^ β) (2 * t), mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
  exact dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) t

private lemma two_dvd_choose_of_two_lt {α β : ℕ} (hβ : 1 ≤ β) (hβα : β ≤ α) (hα2 : 2 ≤ α) :
    2 ∣ 2 ^ (α - β) * (2 ^ β).choose 2 := by
  rcases eq_or_lt_of_le hβα with rfl | hlt
  · rw [Nat.choose_two_right]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hα2
    rw [show 2 ^ (k + 2) = 2 * 2 ^ (k + 1) by ring, mul_assoc,
      Nat.mul_div_cancel_left _ (by omega)]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self 2 (Nat.succ_ne_zero k)) _) _
  · exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _

/-- Every finite non-abelian $2$-generated $p$-group of odd-prime power order $p^n$ with
$|P'| = p$ is isomorphic to `ClassTwoPresentedGroup p q.1 q.2.1 q.2.2.1 q.2.2.2` for a unique
canonical parameter tuple `q` satisfying `Papers.arxiv_2401_07834.IsOddClassTwoParam n q`. -/
theorem existsUnique_oddClassTwoParam_mulEquiv {P : Type*} [Group P] {p n : ℕ} (hp : p.Prime)
    (hodd : Odd p) (hnc : ¬ IsMulCommutative P) (hcard : Nat.card P = p ^ n)
    (hgen : ∃ x y : P, Subgroup.closure ({x, y} : Set P) = ⊤)
    (hcomm : Nat.card (commutator P) = p) :
    ∃! q : ℕ × ℕ × ℕ × ℕ, IsOddClassTwoParam n q ∧
      Nonempty (P ≃* ClassTwoPresentedGroup p q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  obtain ⟨α, β, ρ, σ, hβ, hβα, hn, hρ, hσ, ⟨e⟩⟩ :=
    exists_mulEquiv_classTwoPresentedGroup hp hnc hcard hgen hcomm
  have hnorm : ∃ q : ℕ × ℕ × ℕ × ℕ, IsOddClassTwoParam n q ∧
      Nonempty (P ≃* ClassTwoPresentedGroup p q.1 q.2.1 q.2.2.1 q.2.2.2) := by
    have hρ' : ρ = 0 ∨ ρ = 1 := by omega
    have hσ' : σ = 0 ∨ σ = 1 := by omega
    rcases eq_or_lt_of_le hβα with rfl | hlt
    · rcases hρ' with rfl | rfl <;> rcases hσ' with rfl | rfl
      · obtain ⟨e'⟩ := mulEquiv_zero_one_of_zero_zero hp hβ le_rfl (dvd_choose_of_odd hodd hβ)
        exact ⟨(β, β, 0, 1), isOddClassTwoParam_iff.mpr ⟨hn, Or.inr ⟨hβ, rfl, Or.inl ⟨rfl, rfl⟩⟩⟩,
          ⟨e.trans e'⟩⟩
      · exact ⟨(β, β, 0, 1), isOddClassTwoParam_iff.mpr ⟨hn, Or.inr ⟨hβ, rfl, Or.inl ⟨rfl, rfl⟩⟩⟩,
          ⟨e⟩⟩
      · obtain ⟨e'⟩ := mulEquiv_zero_one_of_one_zero_of_eq hp hβ
        exact ⟨(β, β, 0, 1), isOddClassTwoParam_iff.mpr ⟨hn, Or.inr ⟨hβ, rfl, Or.inl ⟨rfl, rfl⟩⟩⟩,
          ⟨e.trans e'⟩⟩
      · exact ⟨(β, β, 1, 1), isOddClassTwoParam_iff.mpr ⟨hn, Or.inr ⟨hβ, rfl, Or.inr ⟨rfl, rfl⟩⟩⟩,
          ⟨e⟩⟩
    · rcases hρ' with rfl | rfl <;> rcases hσ' with rfl | rfl
      · obtain ⟨e'⟩ := mulEquiv_zero_one_of_zero_zero hp hβ hβα (dvd_choose_of_odd hodd hβ)
        exact ⟨(α, β, 0, 1), isOddClassTwoParam_iff.mpr ⟨hn, Or.inl ⟨hβ, hlt, Or.inl ⟨rfl, rfl⟩⟩⟩,
          ⟨e.trans e'⟩⟩
      · exact ⟨(α, β, 0, 1), isOddClassTwoParam_iff.mpr ⟨hn, Or.inl ⟨hβ, hlt, Or.inl ⟨rfl, rfl⟩⟩⟩,
          ⟨e⟩⟩
      · exact ⟨(α, β, 1, 0),
          isOddClassTwoParam_iff.mpr ⟨hn, Or.inl ⟨hβ, hlt, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩⟩, ⟨e⟩⟩
      · exact ⟨(α, β, 1, 1),
          isOddClassTwoParam_iff.mpr ⟨hn, Or.inl ⟨hβ, hlt, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩⟩, ⟨e⟩⟩
  obtain ⟨q, hq, ⟨eq⟩⟩ := hnorm
  refine ⟨q, ⟨hq, ⟨eq⟩⟩, ?_⟩
  rintro q' ⟨hq', ⟨eq'⟩⟩
  exact (oddClassTwoParam_eq_of_mulEquiv hp hodd hq' hq (eq'.symm.trans eq)).2

/-- Every finite non-abelian $2$-generated $2$-group of order $2^n$ with $|P'| = 2$ is isomorphic
to `ClassTwoPresentedGroup 2 q.1 q.2.1 q.2.2.1 q.2.2.2` for a unique canonical parameter tuple
`q` satisfying `Papers.arxiv_2401_07834.IsTwoClassTwoParam n q`. -/
theorem existsUnique_twoClassTwoParam_mulEquiv {P : Type*} [Group P] {n : ℕ}
    (hnc : ¬ IsMulCommutative P) (hcard : Nat.card P = 2 ^ n)
    (hgen : ∃ x y : P, Subgroup.closure ({x, y} : Set P) = ⊤)
    (hcomm : Nat.card (commutator P) = 2) :
    ∃! q : ℕ × ℕ × ℕ × ℕ, IsTwoClassTwoParam n q ∧
      Nonempty (P ≃* ClassTwoPresentedGroup 2 q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  obtain ⟨α, β, ρ, σ, hβ, hβα, hn, hρ, hσ, ⟨e⟩⟩ :=
    exists_mulEquiv_classTwoPresentedGroup Nat.prime_two hnc hcard hgen hcomm
  have hnorm : ∃ q : ℕ × ℕ × ℕ × ℕ, IsTwoClassTwoParam n q ∧
      Nonempty (P ≃* ClassTwoPresentedGroup 2 q.1 q.2.1 q.2.2.1 q.2.2.2) := by
    have hρ' : ρ = 0 ∨ ρ = 1 := by omega
    have hσ' : σ = 0 ∨ σ = 1 := by omega
    rcases eq_or_lt_of_le hβα with rfl | hlt
    · rcases eq_or_lt_of_le hβ with hβ1 | hβ_gt
      · subst hβ1
        rcases hρ' with rfl | rfl <;> rcases hσ' with rfl | rfl
        · exact ⟨(1, 1, 0, 0),
            isTwoClassTwoParam_iff.mpr ⟨hn, Or.inr (Or.inr ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩)⟩, ⟨e⟩⟩
        · obtain ⟨e'⟩ := mulEquiv_one_one_of_zero_one_of_two_one
          exact ⟨(1, 1, 1, 1),
            isTwoClassTwoParam_iff.mpr ⟨hn, Or.inr (Or.inr ⟨rfl, rfl, Or.inr ⟨rfl, rfl⟩⟩)⟩,
            ⟨e.trans e'⟩⟩
        · obtain ⟨e₁⟩ := mulEquiv_zero_one_of_one_zero_of_eq Nat.prime_two le_rfl
          obtain ⟨e₂⟩ := mulEquiv_one_one_of_zero_one_of_two_one
          exact ⟨(1, 1, 1, 1),
            isTwoClassTwoParam_iff.mpr ⟨hn, Or.inr (Or.inr ⟨rfl, rfl, Or.inr ⟨rfl, rfl⟩⟩)⟩,
            ⟨e.trans (e₁.trans e₂)⟩⟩
        · exact ⟨(1, 1, 1, 1),
            isTwoClassTwoParam_iff.mpr ⟨hn, Or.inr (Or.inr ⟨rfl, rfl, Or.inr ⟨rfl, rfl⟩⟩)⟩, ⟨e⟩⟩
      · rcases hρ' with rfl | rfl <;> rcases hσ' with rfl | rfl
        · obtain ⟨e'⟩ := mulEquiv_zero_one_of_zero_zero Nat.prime_two hβ le_rfl
            (two_dvd_choose_of_two_lt hβ le_rfl hβ_gt)
          exact ⟨(β, β, 0, 1),
            isTwoClassTwoParam_iff.mpr ⟨hn, Or.inr (Or.inl ⟨hβ_gt, rfl, Or.inl ⟨rfl, rfl⟩⟩)⟩,
            ⟨e.trans e'⟩⟩
        · exact ⟨(β, β, 0, 1),
            isTwoClassTwoParam_iff.mpr ⟨hn, Or.inr (Or.inl ⟨hβ_gt, rfl, Or.inl ⟨rfl, rfl⟩⟩)⟩, ⟨e⟩⟩
        · obtain ⟨e'⟩ := mulEquiv_zero_one_of_one_zero_of_eq Nat.prime_two hβ
          exact ⟨(β, β, 0, 1),
            isTwoClassTwoParam_iff.mpr ⟨hn, Or.inr (Or.inl ⟨hβ_gt, rfl, Or.inl ⟨rfl, rfl⟩⟩)⟩,
            ⟨e.trans e'⟩⟩
        · exact ⟨(β, β, 1, 1),
            isTwoClassTwoParam_iff.mpr ⟨hn, Or.inr (Or.inl ⟨hβ_gt, rfl, Or.inr ⟨rfl, rfl⟩⟩)⟩, ⟨e⟩⟩
    · rcases hρ' with rfl | rfl <;> rcases hσ' with rfl | rfl
      · obtain ⟨e'⟩ := mulEquiv_zero_one_of_zero_zero Nat.prime_two hβ hβα
          (two_dvd_choose_of_two_lt hβ hβα (by omega))
        exact ⟨(α, β, 0, 1),
          isTwoClassTwoParam_iff.mpr ⟨hn, Or.inl ⟨hβ, hlt, Or.inl ⟨rfl, rfl⟩⟩⟩, ⟨e.trans e'⟩⟩
      · exact ⟨(α, β, 0, 1),
          isTwoClassTwoParam_iff.mpr ⟨hn, Or.inl ⟨hβ, hlt, Or.inl ⟨rfl, rfl⟩⟩⟩, ⟨e⟩⟩
      · exact ⟨(α, β, 1, 0),
          isTwoClassTwoParam_iff.mpr ⟨hn, Or.inl ⟨hβ, hlt, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩⟩, ⟨e⟩⟩
      · exact ⟨(α, β, 1, 1),
          isTwoClassTwoParam_iff.mpr ⟨hn, Or.inl ⟨hβ, hlt, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩⟩, ⟨e⟩⟩
  obtain ⟨q, hq, ⟨eq⟩⟩ := hnorm
  refine ⟨q, ⟨hq, ⟨eq⟩⟩, ?_⟩
  rintro q' ⟨hq', ⟨eq'⟩⟩
  exact (twoClassTwoParam_eq_of_mulEquiv hq' hq (eq'.symm.trans eq)).2

end Papers.arxiv_2401_07834
