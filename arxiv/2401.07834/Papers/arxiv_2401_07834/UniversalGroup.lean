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

public import Mathlib.GroupTheory.PresentedGroup
public import Papers.arxiv_2401_07834.RightCommutator
public import Papers.arxiv_2401_07834.UniversalGroupBase

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Group.IsCommutative
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Tactic.Group

/-!
# Presentation, Minimal Normal Subgroup in $U'$, and Quotient $U / D$ of the Universal $p$-Group

This module completes the theory of the universal $2$-generated $p$-group
$U = W \rtimes \langle b_0 \rangle$ for Simon R. Blackburn, William Cocke, Andrew Misseldine, and
Geetha Venkataraman, *Exponent-Critical Groups* (`arXiv:2401.07834`), re-exporting
`Papers.arxiv_2401_07834.RightCommutator` and `Papers.arxiv_2401_07834.UniversalGroupBase` and
establishing:

* Frattini-coset decomposition in $M = \langle b_0^p \rangle W$;
* the minimal normal subgroup $\langle [a_0, _{p-1} b_0]^{p^{m-2}} \rangle$ inside $U'$;
* the universal lift `Papers.arxiv_2401_07834.universalGroupULift` and presentation isomorphism
  `Papers.arxiv_2401_07834.presentedUniversalGroupUEquiv` for $U$;
* membership $D \in \mathcal{N}$, $N \cap U' = \{1\}$ for all $N \in \mathcal{N}$, the element
  order bound outside $M / D$ in $U / D$, and $\exp(U / D) = p^m$.

## Main declarations

* `Papers.arxiv_2401_07834.exists_pow_uGenA_zero_mul_mem_frattini_of_mem_universalMaximalM`,
  `Papers.arxiv_2401_07834.orderOf_iterRightComm_uGenA_zero_pow`,
  `Papers.arxiv_2401_07834.iterRightComm_uGenA_zero_pow_ne_one`,
  `Papers.arxiv_2401_07834.iterRightComm_pow_mem_of_normal_le_commutator`.
* `Papers.arxiv_2401_07834.universalGroupULift`,
  `Papers.arxiv_2401_07834.universalGroupULift_uGenA`,
  `Papers.arxiv_2401_07834.universalGroupULift_uGenA_zero`,
  `Papers.arxiv_2401_07834.universalGroupULift_uGenB`,
  `Papers.arxiv_2401_07834.universalRelators`,
  `Papers.arxiv_2401_07834.presentedUniversalGroupUEquiv`,
  `Papers.arxiv_2401_07834.nonempty_presentedUniversalGroupUEquiv`.
* `Papers.arxiv_2401_07834.universalSubgroupD_le_universalMaximalM`,
  `Papers.arxiv_2401_07834.universalSubgroupD_mem_universalNormalSetN`,
  `Papers.arxiv_2401_07834.inf_commutator_eq_bot_of_mem_universalNormalSetN`,
  `Papers.arxiv_2401_07834.natCard_quotient_universalSubgroupD`,
  `Papers.arxiv_2401_07834.orderOf_dvd_of_notMem_map_universalMaximalM`,
  `Papers.arxiv_2401_07834.exponent_quotient_universalSubgroupD`.

## Source correspondence

* `main.tex`:
  * `\label{lem:basic_U_facts}` (Lemma 4.6, parts (iii), (vi), (vii)):
    `Papers.arxiv_2401_07834.universalRelators`,
    `Papers.arxiv_2401_07834.universalGroupULift`,
    `Papers.arxiv_2401_07834.presentedUniversalGroupUEquiv`,
    `Papers.arxiv_2401_07834.nonempty_presentedUniversalGroupUEquiv`,
    `Papers.arxiv_2401_07834.exists_pow_uGenA_zero_mul_mem_frattini_of_mem_universalMaximalM`,
    `Papers.arxiv_2401_07834.iterRightComm_pow_mem_of_normal_le_commutator`,
    `Papers.arxiv_2401_07834.iterRightComm_uGenA_zero_pow_ne_one`.
  * `\label{eqn:expt}` (Eq. 4.4):
    `Papers.arxiv_2401_07834.universalSubgroupD_mem_universalNormalSetN`,
    `Papers.arxiv_2401_07834.orderOf_dvd_of_notMem_map_universalMaximalM`,
    `Papers.arxiv_2401_07834.exponent_quotient_universalSubgroupD`.

## Formalization Notes

* None.
-/

public section

namespace Papers.arxiv_2401_07834

open scoped commutatorElement IsMulCommutative

/-! ### 1. Frattini Decomposition, Minimal Normal Subgroup in $U'$, and Presentation of $U$ -/

private lemma ofAdd_one_pow_eq {n : ℕ} (k : ℕ) :
    (Multiplicative.ofAdd (1 : ZMod n)) ^ k = Multiplicative.ofAdd (k : ZMod n) := by
  rw [← ofAdd_nsmul, nsmul_one]

private lemma pow_mod_eq_pow_of_pow_eq_one {M : Type*} [Monoid M] {x : M} {n : ℕ}
    (hx : x ^ n = 1) (a : ℕ) : x ^ (a % n) = x ^ a := by
  conv_rhs => rw [← Nat.div_add_mod a n, pow_add, pow_mul, hx, one_pow, one_mul]

private lemma list_prod_Ico_eq_finset_prod {M : Type*} [CommMonoid M] (a b : ℕ) (f : ℕ → M) :
    ((List.Ico a b).map f).prod = ∏ j ∈ Finset.Ico a b, f j := by
  have hfin : (List.Ico a b).toFinset = Finset.Ico a b := by ext x; simp [List.Ico.mem]
  rw [← hfin, List.prod_toFinset f (List.Ico.nodup a b)]

private lemma coe_list_prod_subgroup {G : Type*} [Group G] (A : Subgroup G) (l : List A) :
    ((l.prod : A) : G) = (l.map Subtype.val).prod := by
  induction l with
  | nil => rfl
  | cons _ _ ih => rw [List.prod_cons, Subgroup.coe_mul, ih, List.map_cons, List.prod_cons]

section UniversalPresentation

variable {p m : ℕ} [hp : Fact p.Prime]

/-- Every element $h \in M$ decomposes as $a_0^r x$ with $r < p$ and $x \in \Phi(U)$ for
$2 \le m$. -/
theorem exists_pow_uGenA_zero_mul_mem_frattini_of_mem_universalMaximalM (hm : 2 ≤ m)
    {h : UniversalGroupU p m} (hh : h ∈ universalMaximalM p m) :
    ∃ r < p, ∃ x ∈ _root_.frattini (UniversalGroupU p m),
      h = uGenA p m ⟨0, hp.out.pos⟩ ^ r * x := by
  let r := (Multiplicative.toAdd (h.left ⟨0, hp.out.pos⟩)).val % p
  refine ⟨r, Nat.mod_lt _ hp.out.pos, (uGenA p m ⟨0, hp.out.pos⟩ ^ r)⁻¹ * h, ?_, by group⟩
  rw [← ker_universalModPHom_eq_frattini hm, mem_ker_universalModPHom_iff hm]
  have hl : (((uGenA p m ⟨0, hp.out.pos⟩ ^ r)⁻¹ * h).left ⟨0, hp.out.pos⟩) =
      (Multiplicative.ofAdd 1) ^
        (p * ((Multiplicative.toAdd (h.left ⟨0, hp.out.pos⟩)).val / p)) := by
    have hmul : ((uGenA p m ⟨0, hp.out.pos⟩ ^ r)⁻¹ * h).left =
        (wGenA p m ⟨0, hp.out.pos⟩ ^ r)⁻¹ * h.left := by
      simp [uGenA_def, ← map_pow, ← map_inv]
    rw [hmul, Pi.mul_apply, Pi.inv_apply, Pi.pow_apply, wGenA_apply_self]
    have hh0 : h.left ⟨0, hp.out.pos⟩ =
        (Multiplicative.ofAdd 1) ^ (Multiplicative.toAdd (h.left ⟨0, hp.out.pos⟩)).val := by
      rw [ofAdd_one_pow_eq, ZMod.natCast_zmod_val, ofAdd_toAdd]
    conv_lhs => rw [hh0, ← Nat.div_add_mod (Multiplicative.toAdd (h.left ⟨0, hp.out.pos⟩)).val p]
    rw [Nat.add_comm, pow_add, inv_mul_cancel_left]
  refine ⟨?_, ?_⟩
  · rw [hl, ofAdd_one_pow_eq, toAdd_ofAdd, ZMod.val_natCast]
    have hmod_dvd : p ∣ universalBaseModulus p m ⟨0, hp.out.pos⟩ := by
      rw [universalBaseModulus_zero]; exact dvd_pow_self p (by omega : m ≠ 0)
    exact (Nat.dvd_mod_iff hmod_dvd).mpr (dvd_mul_right p _)
  · have hr_eq : ((uGenA p m ⟨0, hp.out.pos⟩ ^ r)⁻¹ * h).right = h.right := by
      simp [uGenA_def, ← map_pow]
    rw [hr_eq]
    rw [universalMaximalM_eq_comap] at hh
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp hh
    change ((Multiplicative.ofAdd 1) ^ p) ^ z = h.right at hz
    let hdvd := dvd_pow_self p (by omega : m - 1 ≠ 0)
    have hcast : zmodModPHom p hdvd h.right = 1 := by
      rw [← hz, map_zpow, map_pow]
      have hpow := pow_card_eq_one' (x := zmodModPHom p hdvd (Multiplicative.ofAdd 1))
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at hpow
      rw [hpow, one_zpow]
    rw [zmodModPHom_apply, ofAdd_eq_one] at hcast
    conv_lhs at hcast => rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd h.right)]
    rw [map_natCast, ZMod.natCast_eq_zero_iff] at hcast
    exact hcast

private lemma exists_ne_one_of_subgroup_ne_bot {G : Type*} [Group G] {H : Subgroup G}
    (hH : H ≠ ⊥) : ∃ x ∈ H, x ≠ 1 := by
  by_contra! h
  exact hH ((Subgroup.eq_bot_iff_forall H).mpr h)

private lemma normal_inf_center_ne_bot {G : Type*} [Group G] [hG : Group.IsNilpotent G]
    {K : Subgroup G} [hKnorm : K.Normal] (hK : K ≠ ⊥) : K ⊓ Subgroup.center G ≠ ⊥ := by
  classical
  obtain ⟨N, hN⟩ := hG.nilpotent
  have hne : {n : ℕ | K ⊓ Subgroup.upperCentralSeries G n ≠ ⊥}.Nonempty :=
    ⟨N, by rw [Set.mem_ofPred_eq, hN, inf_top_eq]; exact hK⟩
  let n := sInf {k : ℕ | K ⊓ Subgroup.upperCentralSeries G k ≠ ⊥}
  have hn_mem : K ⊓ Subgroup.upperCentralSeries G n ≠ ⊥ := Nat.sInf_mem hne
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦
    hn_mem (by rw [h0, Subgroup.upperCentralSeries_zero, inf_bot_eq])
  obtain ⟨j, hj_eq⟩ := Nat.exists_eq_add_of_le' hn_pos
  have hj_bot : K ⊓ Subgroup.upperCentralSeries G j = ⊥ :=
    Decidable.byContradiction fun hj ↦
      Nat.not_lt_of_ge (Nat.sInf_le hj) (by omega : j < n)
  rw [hj_eq] at hn_mem
  obtain ⟨x, ⟨hxK, hxU⟩, hx1⟩ := exists_ne_one_of_subgroup_ne_bot hn_mem
  refine mt (Subgroup.eq_bot_iff_forall _).mp (not_forall.mpr ⟨x, fun h ↦ hx1 (h ⟨hxK, ?_⟩)⟩)
  change x ∈ Subgroup.center G
  rw [Subgroup.mem_center_iff]; intro g
  have hcomm_U : x * g * x⁻¹ * g⁻¹ ∈ Subgroup.upperCentralSeries G j :=
    (Subgroup.mem_upperCentralSeries_succ_iff.mp hxU) g
  have hcomm_K : x * g * x⁻¹ * g⁻¹ ∈ K := by
    simpa [mul_assoc] using K.mul_mem hxK (hKnorm.conj_mem x⁻¹ (K.inv_mem hxK) g)
  have h1 : x * g * x⁻¹ * g⁻¹ = 1 := Subgroup.mem_bot.mp (hj_bot ▸ ⟨hcomm_K, hcomm_U⟩)
  calc g * x = (x * g * x⁻¹ * g⁻¹)⁻¹ * x * g := by group
    _ = x * g := by rw [h1, inv_one, one_mul]

/-- For $2 \le m$, $[a_0, _{p-1} b_0]^{p^{m-2}}$ has order $p$. -/
theorem orderOf_iterRightComm_uGenA_zero_pow (hm : 2 ≤ m) :
    orderOf (iterRightComm (uGenA p m ⟨0, hp.out.pos⟩) (uGenB p m) (p - 1) ^ (p ^ (m - 2))) =
      p := by
  let iL : Fin p := ⟨p - 1, Nat.sub_lt hp.out.pos Nat.one_pos⟩
  have heq : iterRightComm (uGenA p m ⟨0, hp.out.pos⟩) (uGenB p m) (p - 1) = uGenA p m iL :=
    (uGenA_eq_iterRightComm hm iL).symm
  have hiL : 1 ≤ iL.val := by have := hp.out.two_le; dsimp [iL]; omega
  rw [heq, orderOf_pow' _ (pow_ne_zero _ hp.out.ne_zero), orderOf_uGenA_of_pos hiL,
    Nat.gcd_eq_right (pow_dvd_pow p (by omega)),
    show p ^ (m - 1) = p ^ (m - 2) * p by rw [← pow_succ, show m - 2 + 1 = m - 1 by omega],
    Nat.mul_div_cancel_left _ (pow_pos hp.out.pos (m - 2))]

/-- For $2 \le m$, $[a_0, _{p-1} b_0]^{p^{m-2}} \ne 1$. -/
theorem iterRightComm_uGenA_zero_pow_ne_one (hm : 2 ≤ m) :
    iterRightComm (uGenA p m ⟨0, hp.out.pos⟩) (uGenB p m) (p - 1) ^ (p ^ (m - 2)) ≠ 1 := by
  intro h1
  have hord := orderOf_iterRightComm_uGenA_zero_pow (p := p) hm
  rw [h1, orderOf_one] at hord
  exact hp.out.ne_one hord.symm

private lemma mem_zpowers_socle_of_mem_commutator_of_rightComm_eq_one (hm : 2 ≤ m)
    {x : UniversalGroupU p m} (hx : x ∈ _root_.commutator (UniversalGroupU p m))
    (hc : rightComm x (uGenB p m) = 1) :
    x ∈ Subgroup.zpowers
      (iterRightComm (uGenA p m ⟨0, hp.out.pos⟩) (uGenB p m) (p - 1) ^ (p ^ (m - 2))) := by
  let i0 : Fin p := ⟨0, hp.out.pos⟩
  let i1 : Fin p := ⟨1, hp.out.one_lt⟩
  let iL : Fin p := ⟨p - 1, Nat.sub_lt hp.out.pos Nat.one_pos⟩
  have hxker : x ∈ (universalAbProj p m).ker := by
    rw [ker_universalAbProj_eq_commutator hm]; exact hx
  rw [MonoidHom.mem_ker, universalAbProj_apply] at hxker
  obtain ⟨hw0, hxr⟩ : x.left i0 = 1 ∧ x.right = 1 := Prod.mk.inj hxker
  let w := x.left
  have hxinl : x = SemidirectProduct.inl w := by
    conv_lhs => rw [← SemidirectProduct.inl_left_mul_inr_right x]
    rw [hxr, map_one, mul_one]
  rw [hxinl, rightComm_inl_uGenB hm, universalAutPhi_apply, ← map_one SemidirectProduct.inl] at hc
  have hfix : w⁻¹ * universalEndPhi p m w = 1 := SemidirectProduct.inl_injective hc
  let c (j : Fin p) : ℕ := (Multiplicative.toAdd (w j)).val
  have hc0 : c i0 = 0 := by change (Multiplicative.toAdd (x.left i0)).val = 0; rw [hw0]; simp
  have hw_prod : (∏ j : Fin p, wGenA p m j ^ c j) = w := universalBaseW_eq_prod_wGenA p m w
  have hdiff :
      (∏ j : Fin p, (wGenA p m j ^ c j)⁻¹ * universalEndPhi p m (wGenA p m j ^ c j)) = 1 := by
    rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, ← map_prod, hw_prod, hfix]
  have hterm_zero : (wGenA p m i0 ^ c i0)⁻¹ * universalEndPhi p m (wGenA p m i0 ^ c i0) = 1 := by
    rw [hc0, pow_zero, inv_one, map_one, one_mul]
  have hterm_lt {j : Fin p} (hj : j.val + 1 < p) :
      (wGenA p m j ^ c j)⁻¹ * universalEndPhi p m (wGenA p m j ^ c j) =
        wGenA p m ⟨j.val + 1, hj⟩ ^ c j := by
    rw [map_pow, universalEndPhi_wGenA_of_lt p m hj, mul_pow, inv_mul_cancel_left]
  have hterm_last :
      (wGenA p m iL ^ c iL)⁻¹ * universalEndPhi p m (wGenA p m iL ^ c iL) =
        ∏ k ∈ Finset.univ.filter (fun k : Fin p ↦ 1 ≤ k.val),
          wGenA p m k ^ (-(Nat.choose p k.val : ℤ) * (c iL : ℤ)) := by
    rw [map_pow, universalEndPhi_wGenA_last, mul_pow, inv_mul_cancel_left, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun k _ ↦ by rw [← zpow_natCast, ← zpow_mul]
  have hi1_eval := congrFun hdiff i1
  rw [Finset.prod_apply, Pi.one_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ iL)]
    at hi1_eval
  have herase_i1 : (∏ j ∈ Finset.univ.erase iL,
      ((wGenA p m j ^ c j)⁻¹ * universalEndPhi p m (wGenA p m j ^ c j)) i1) = 1 := by
    refine Finset.prod_eq_one fun j hj ↦ ?_
    rcases eq_zero_or_pos j.val with hj0 | hjpos
    · have hj : j = i0 := Fin.ext hj0
      rw [hj, hterm_zero, Pi.one_apply]
    · have hjlt : j.val + 1 < p := by
        have hjne : j.val ≠ p - 1 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
        have := j.isLt; omega
      rw [hterm_lt hjlt, Pi.pow_apply, wGenA_apply_ne p m
        (fun h ↦ by have hv := congrArg Fin.val h; dsimp [i1] at hv; omega), one_pow]
  let ev1 := Pi.evalMonoidHom
    (fun j ↦ Multiplicative (ZMod (universalBaseModulus p m j))) i1
  rw [herase_i1, mul_one, hterm_last, Finset.prod_apply] at hi1_eval
  have hi1_single : (∏ k ∈ Finset.univ.filter (fun k : Fin p ↦ 1 ≤ k.val),
        (wGenA p m k ^ (-(Nat.choose p k.val : ℤ) * (c iL : ℤ))) i1) =
      (wGenA p m i1 ^ (-(Nat.choose p i1.val : ℤ) * (c iL : ℤ))) i1 :=
    Finset.prod_eq_single i1 (fun k _ hk ↦ by
      have h1 : ev1 (wGenA p m k ^ (-(Nat.choose p k.val : ℤ) * (c iL : ℤ))) =
          (ev1 (wGenA p m k)) ^ (-(Nat.choose p k.val : ℤ) * (c iL : ℤ)) := map_zpow ev1 _ _
      change ev1 (wGenA p m k ^ (-(Nat.choose p k.val : ℤ) * (c iL : ℤ))) = 1
      rw [h1]; change (wGenA p m k i1) ^ _ = 1
      rw [wGenA_apply_ne p m hk.symm, one_zpow])
      (fun h ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i1, le_rfl⟩) h)
  rw [hi1_single] at hi1_eval
  have hi1_pow : wGenA p m i1 i1 ^ (p * c iL) = 1 := by
    change ev1 (wGenA p m i1 ^ (-(Nat.choose p i1.val : ℤ) * (c iL : ℤ))) = 1 at hi1_eval
    rw [map_zpow] at hi1_eval
    change (wGenA p m i1 i1) ^ (-(Nat.choose p 1 : ℤ) * (c iL : ℤ)) = 1 at hi1_eval
    rw [Nat.choose_one_right, neg_mul, zpow_neg, inv_eq_one, ← Nat.cast_mul, zpow_natCast]
      at hi1_eval
    exact hi1_eval
  rw [wGenA_apply_self, ofAdd_one_pow_eq] at hi1_pow
  have hdvd_p : p ^ (m - 1) ∣ p * c iL := by
    have h := (ZMod.natCast_eq_zero_iff (p * c iL) (universalBaseModulus p m i1)).mp
      (Multiplicative.ofAdd.injective hi1_pow)
    rwa [universalBaseModulus_of_pos (i := i1) le_rfl] at h
  obtain ⟨q, hq⟩ : p ^ (m - 2) ∣ c iL := by
    rw [show p ^ (m - 1) = p * p ^ (m - 2) by
      rw [mul_comm, ← pow_succ, show m - 2 + 1 = m - 1 by omega]] at hdvd_p
    exact (Nat.mul_dvd_mul_iff_left hp.out.pos).mp hdvd_p
  have hlast_one : (wGenA p m iL ^ c iL)⁻¹ * universalEndPhi p m (wGenA p m iL ^ c iL) = 1 := by
    rw [hterm_last]
    refine Finset.prod_eq_one fun k hk ↦ ?_
    have hk1 : 1 ≤ k.val := (Finset.mem_filter.mp hk).2
    obtain ⟨t, ht⟩ := hp.out.dvd_choose_self (by omega) k.isLt
    have hexp : Nat.choose p k.val * c iL = p ^ (m - 1) * (t * q) := by
      calc Nat.choose p k.val * c iL = (p ^ (m - 2) * p) * (t * q) := by rw [ht, hq]; ring
        _ = p ^ (m - 1) * (t * q) := by rw [← pow_succ, show m - 2 + 1 = m - 1 by omega]
    have hkpow : wGenA p m k ^ (p ^ (m - 1)) = 1 := by
      have h := wGenA_pow_modulus p m k; rwa [universalBaseModulus_of_pos hk1] at h
    rw [neg_mul, zpow_neg, ← Nat.cast_mul, zpow_natCast, hexp, pow_mul, hkpow, one_pow, inv_one]
  have hcj_zero {j : Fin p} (hj_ne : j ≠ iL) : c j = 0 := by
    rcases eq_zero_or_pos j.val with hj0 | hjpos
    · have hj : j = i0 := Fin.ext hj0
      rw [hj]; exact hc0
    · have hjlt : j.val + 1 < p := by
        have := j.isLt; have : j.val ≠ p - 1 := fun h ↦ hj_ne (Fin.ext h); omega
      let j1 : Fin p := ⟨j.val + 1, hjlt⟩
      have heval := congrFun hdiff j1
      rw [Finset.prod_apply, Pi.one_apply, Finset.prod_eq_single j] at heval
      · rw [hterm_lt hjlt, Pi.pow_apply, wGenA_apply_self, ofAdd_one_pow_eq] at heval
        have hdvd := (ZMod.natCast_eq_zero_iff (c j) (universalBaseModulus p m j1)).mp
          (Multiplicative.ofAdd.injective heval)
        rw [universalBaseModulus_of_pos (i := j1) (Nat.le_add_left 1 j.val)] at hdvd
        have hlt_c : c j < p ^ (m - 1) :=
          (ZMod.val_lt (Multiplicative.toAdd (w j))).trans_eq (universalBaseModulus_of_pos hjpos)
        exact Nat.eq_zero_of_dvd_of_lt hdvd hlt_c
      · intro r _ hrj
        rcases eq_or_ne r iL with rfl | hrL
        · rw [hlast_one, Pi.one_apply]
        · rcases eq_zero_or_pos r.val with hr0 | hrpos
          · have hr : r = i0 := Fin.ext hr0
            rw [hr, hterm_zero, Pi.one_apply]
          · have hrlt : r.val + 1 < p := by
              have := r.isLt; have : r.val ≠ p - 1 := fun h ↦ hrL (Fin.ext h); omega
            rw [hterm_lt hrlt, Pi.pow_apply, wGenA_apply_ne p m
              (fun h ↦ hrj (Fin.ext (Nat.add_right_cancel (congrArg Fin.val h)).symm)), one_pow]
      · intro hj_mem; exact absurd (Finset.mem_univ j) hj_mem
  have hw_eq : w = (wGenA p m iL ^ (p ^ (m - 2))) ^ q := by
    rw [← hw_prod, Finset.prod_eq_single iL]
    · rw [hq, pow_mul]
    · intro j _ hjL; rw [hcj_zero hjL, pow_zero]
    · intro h; exact absurd (Finset.mem_univ iL) h
  rw [← uGenA_eq_iterRightComm hm iL, hxinl, hw_eq, map_pow, map_pow, ← uGenA_def]
  exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) q

private lemma exists_pow_lt_of_mem_zpowers_of_pow_eq_one {G : Type*} [Group G] {g x : G} {n : ℕ}
    (hn : 0 < n) (hg : g ^ n = 1) (hx : x ∈ Subgroup.zpowers g) : ∃ r < n, x = g ^ r := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  let r : ℕ := (k % (n : ℤ)).toNat
  have hr_nonneg : 0 ≤ k % (n : ℤ) := Int.emod_nonneg k (Nat.cast_ne_zero.mpr hn.ne')
  have hr_lt : r < n := by
    have hlt : k % (n : ℤ) < n := Int.emod_lt_of_pos k (Nat.cast_pos.mpr hn)
    omega
  refine ⟨r, hr_lt, ?_⟩
  have hk_mod : k = (n : ℤ) * (k / (n : ℤ)) + (r : ℤ) := by
    rw [Int.toNat_of_nonneg hr_nonneg, Int.mul_ediv_add_emod]
  rw [hk_mod, zpow_add, zpow_mul, zpow_natCast, hg, one_zpow, one_mul, zpow_natCast]

/-- Every nontrivial subgroup $K \le U'$ that is normal in $U$ contains
$[a_0, _{p-1} b_0]^{p^{m-2}}$ (for $2 \le m$). -/
theorem iterRightComm_pow_mem_of_normal_le_commutator (hm : 2 ≤ m)
    {K : Subgroup (UniversalGroupU p m)} [K.Normal]
    (hK_le : K ≤ _root_.commutator (UniversalGroupU p m)) (hK_ne : K ≠ ⊥) :
    iterRightComm (uGenA p m ⟨0, hp.out.pos⟩) (uGenB p m) (p - 1) ^ (p ^ (m - 2)) ∈ K := by
  have : Group.IsNilpotent (UniversalGroupU p m) := (isPGroup_universalGroupU p m).isNilpotent
  obtain ⟨x, ⟨hxK, hxZ⟩, hx1⟩ := exists_ne_one_of_subgroup_ne_bot (normal_inf_center_ne_bot hK_ne)
  have hc : rightComm x (uGenB p m) = 1 :=
    rightComm_eq_one_iff.mpr ((Subgroup.mem_center_iff.mp hxZ (uGenB p m)).symm)
  let z := iterRightComm (uGenA p m ⟨0, hp.out.pos⟩) (uGenB p m) (p - 1) ^ (p ^ (m - 2))
  have hzp : z ^ p = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (by rw [orderOf_iterRightComm_uGenA_zero_pow hm])
  obtain ⟨r, hr_lt, hxr⟩ := exists_pow_lt_of_mem_zpowers_of_pow_eq_one hp.out.pos hzp
    (mem_zpowers_socle_of_mem_commutator_of_rightComm_eq_one hm (hK_le hxK) hc)
  have hr_pos : 0 < r := Nat.pos_of_ne_zero fun hr0 ↦ hx1 (by rw [hxr, hr0, pow_zero])
  have hcop : Nat.Coprime r p :=
    (hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hr_pos hr_lt)).symm
  have hbez := Nat.gcd_eq_gcd_ab r p
  rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
  have hz_eq : z = x ^ Nat.gcdA r p := by
    calc z = z ^ (1 : ℤ) := (zpow_one z).symm
      _ = z ^ ((r : ℤ) * Nat.gcdA r p + (p : ℤ) * Nat.gcdB r p) := by rw [← hbez]
      _ = (z ^ r) ^ Nat.gcdA r p * (z ^ p) ^ Nat.gcdB r p := by
          rw [zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
      _ = x ^ Nat.gcdA r p := by rw [← hxr, hzp, one_zpow, mul_one]
  change z ∈ K; rw [hz_eq]; exact K.zpow_mem hxK _

private lemma closure_isMulCommutative_of_commute {G : Type*} [Group G] {S : Set G}
    (hS : ∀ x ∈ S, ∀ y ∈ S, Commute x y) : IsMulCommutative (Subgroup.closure S) := by
  have h1 : Subgroup.closure S ≤ Subgroup.centralizer S := by
    rw [Subgroup.closure_le]; exact fun x hx y hy ↦ (hS y hy x hx).eq
  have h2 : S ⊆ Subgroup.centralizer (Subgroup.closure S : Set G) := fun x hx y hy ↦
    (Subgroup.mem_centralizer_iff.mp (h1 hy) x hx).symm
  have hcl_le : Subgroup.closure S ≤ Subgroup.centralizer (Subgroup.closure S : Set G) := by
    rw [Subgroup.closure_le]; exact h2
  exact ⟨⟨fun a b ↦ Subtype.ext (Subgroup.mem_centralizer_iff.mp (hcl_le b.2) a.1 a.2)⟩⟩

private def universalLiftBaseHom {G : Type*} [Group G] (a b : G)
    (hcomm : ∀ i j : ℕ, i < j → j < p → rightComm (iterRightComm a b i) (iterRightComm a b j) = 1)
    (ha : a ^ (p ^ m) = 1)
    (hpow : ∀ i : ℕ, 1 ≤ i → i < p → iterRightComm a b i ^ (p ^ (m - 1)) = 1) :
    UniversalBaseW p m →* G :=
  let g (i : Fin p) : G := iterRightComm a b i.val
  let K : Subgroup G := Subgroup.closure (Set.range g)
  have hpair : ∀ x ∈ Set.range g, ∀ y ∈ Set.range g, Commute x y := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    rcases lt_trichotomy i.val j.val with hij | hij | hji
    · exact rightComm_eq_one_iff.mp (hcomm i.val j.val hij j.isLt)
    · rw [Fin.ext hij]
    · exact (rightComm_eq_one_iff.mp (hcomm j.val i.val hji i.isLt)).symm
  have : IsMulCommutative K := closure_isMulCommutative_of_commute hpair
  let gK (i : Fin p) : K := ⟨g i, Subgroup.subset_closure (Set.mem_range_self i)⟩
  have hgK : ∀ i : Fin p, gK i ^ universalBaseModulus p m i = 1 := fun i ↦ Subtype.ext <| by
    change g i ^ universalBaseModulus p m i = 1
    rcases eq_zero_or_pos i.val with hi0 | hipos
    · simp only [g, hi0, iterRightComm_zero, universalBaseModulus_def, ↓reduceIte, ha]
    · rw [universalBaseModulus_of_pos hipos]; exact hpow i.val hipos i.isLt
  K.subtype.comp (universalBaseWLift gK hgK)

private lemma universalLiftBaseHom_wGenA {G : Type*} [Group G] (a b : G)
    (hcomm : ∀ i j : ℕ, i < j → j < p → rightComm (iterRightComm a b i) (iterRightComm a b j) = 1)
    (ha : a ^ (p ^ m) = 1)
    (hpow : ∀ i : ℕ, 1 ≤ i → i < p → iterRightComm a b i ^ (p ^ (m - 1)) = 1) (i : Fin p) :
    universalLiftBaseHom a b hcomm ha hpow (wGenA p m i) = iterRightComm a b i.val := by
  simp [universalLiftBaseHom]

private def universalLiftRightHom {G : Type*} [Group G] (b : G) (hb : b ^ (p ^ (m - 1)) = 1) :
    Multiplicative (ZMod (p ^ (m - 1))) →* G where
  toFun z := b ^ (Multiplicative.toAdd z).val
  map_one' := by simp
  map_mul' z₁ z₂ := by
    change b ^ (Multiplicative.toAdd z₁ + Multiplicative.toAdd z₂).val = _
    rw [ZMod.val_add, pow_mod_eq_pow_of_pow_eq_one hb, pow_add]

/-- Universal lift out of `UniversalGroupU p m`: given any group `G` and `a b : G` satisfying
the five defining relation families on $\{a_0, b_0\}$, there is a group homomorphism
`UniversalGroupU p m →* G` sending `uGenA p m 0 ↦ a` and (for $2 \le m$) `uGenB p m ↦ b`. -/
def universalGroupULift {G : Type*} [Group G] (a b : G)
    (hcomm : ∀ i j : ℕ, i < j → j < p → rightComm (iterRightComm a b i) (iterRightComm a b j) = 1)
    (hiter : iterRightComm a b p =
      ((List.Ico 1 p).map (fun j ↦ iterRightComm a b j ^ (-(Nat.choose p j : ℤ)))).prod)
    (ha : a ^ (p ^ m) = 1)
    (hpow : ∀ i : ℕ, 1 ≤ i → i < p → iterRightComm a b i ^ (p ^ (m - 1)) = 1)
    (hb : b ^ (p ^ (m - 1)) = 1) : UniversalGroupU p m →* G :=
  SemidirectProduct.lift (universalLiftBaseHom a b hcomm ha hpow)
    (universalLiftRightHom b hb) <| by
      let fn := universalLiftBaseHom (p := p) (m := m) a b hcomm ha hpow
      have hconj_phi : fn.comp (universalEndPhi p m) =
          (MulAut.conj b⁻¹).toMonoidHom.comp fn := by
        refine universalBaseW_hom_ext fun i ↦ ?_
        simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
        rw [universalLiftBaseHom_wGenA, conj_eq_mul_rightComm]
        by_cases hi : i.val + 1 < p
        · rw [universalEndPhi_wGenA_of_lt p m hi, map_mul, universalLiftBaseHom_wGenA,
            universalLiftBaseHom_wGenA]
          simp only [iterRightComm_succ]
        · have hiL : i = ⟨p - 1, Nat.sub_lt hp.out.pos Nat.one_pos⟩ := by
            apply Fin.ext; dsimp only; have := i.isLt; have := hp.out.pos; omega
          rw [hiL, universalEndPhi_wGenA_last, map_mul, universalLiftBaseHom_wGenA]
          congr 1
          let g (k : Fin p) : G := iterRightComm a b k.val
          let K : Subgroup G := Subgroup.closure (Set.range g)
          have hpair : ∀ x ∈ Set.range g, ∀ y ∈ Set.range g, Commute x y := by
            rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
            rcases lt_trichotomy i.val j.val with hij | hij | hji
            · exact rightComm_eq_one_iff.mp (hcomm i.val j.val hij j.isLt)
            · rw [Fin.ext hij]
            · exact (rightComm_eq_one_iff.mp (hcomm j.val i.val hji i.isLt)).symm
          have : IsMulCommutative K := closure_isMulCommutative_of_commute hpair
          let gK (k : Fin p) : K := ⟨g k, Subgroup.subset_closure (Set.mem_range_self k)⟩
          have hsub : ∀ j : Fin p, fn (wGenA p m j) = (gK j : G) :=
            fun j ↦ universalLiftBaseHom_wGenA a b hcomm ha hpow j
          let fnK : UniversalBaseW p m →* K :=
            universalBaseWLift gK fun k ↦ Subtype.ext <| by
              change g k ^ universalBaseModulus p m k = 1
              rcases eq_zero_or_pos k.val with hk0 | hkpos
              · simp only [g, hk0, iterRightComm_zero, universalBaseModulus_def, ↓reduceIte, ha]
              · rw [universalBaseModulus_of_pos hkpos]; exact hpow k.val hkpos k.isLt
          have hfn_eq : fn = K.subtype.comp fnK :=
            universalBaseW_hom_ext fun k ↦ by simp [fnK, hsub k]
          rw [hfn_eq, MonoidHom.comp_apply, map_prod]
          have hprodK : (∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ 1 ≤ j.val),
                fnK (wGenA p m j ^ (-(Nat.choose p j.val : ℤ)))) =
              ∏ j ∈ Finset.Ico 1 p,
                (if hj : j < p then gK ⟨j, hj⟩ ^ (-(Nat.choose p j : ℤ)) else 1) := by
            refine Finset.prod_bij (fun j _ ↦ j.val) ?_ ?_ ?_ ?_
            · intro j hj; exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩
            · intro _ _ _ _ h; exact Fin.ext h
            · intro j hj
              obtain ⟨hj1, hjlt⟩ := Finset.mem_Ico.mp hj
              exact ⟨⟨j, hjlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1⟩, rfl⟩
            · intro j _; simp only [j.isLt, ↓reduceDIte, map_zpow, fnK, universalBaseWLift_wGenA]
          rw [hprodK, ← list_prod_Ico_eq_finset_prod, Subgroup.coe_subtype,
            coe_list_prod_subgroup, List.map_map]
          have hlist : (List.map (Subtype.val ∘ fun j ↦
                if hj : j < p then gK ⟨j, hj⟩ ^ (-(Nat.choose p j : ℤ)) else 1) (List.Ico 1 p)) =
              (List.Ico 1 p).map (fun j ↦ iterRightComm a b j ^ (-(Nat.choose p j : ℤ))) :=
            List.map_congr_left fun j hj ↦ by
              have hjlt : j < p := (List.Ico.mem.mp hj).2
              simp [Function.comp_apply, hjlt, gK, g]
          rw [hlist, ← hiter, ← iterRightComm_succ, Nat.sub_add_cancel hp.out.one_le]
      have hconj_inv (w : UniversalBaseW p m) :
          fn ((universalAutPhi p m)⁻¹ w) = b * fn w * b⁻¹ := by
        have h := DFunLike.congr_fun hconj_phi ((universalAutPhi p m)⁻¹ w)
        simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv,
          ← universalAutPhi_apply, MulAut.apply_inv_self] at h
        calc fn ((universalAutPhi p m)⁻¹ w)
            = b * (b⁻¹ * fn ((universalAutPhi p m)⁻¹ w) * b) * b⁻¹ := by group
          _ = b * fn w * b⁻¹ := by rw [← h]
      intro z; ext w
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, universalActHom_apply,
        MulAut.conj_apply]
      change fn (((universalAutPhi p m)⁻¹ ^ (Multiplicative.toAdd z).val) w) =
        b ^ (Multiplicative.toAdd z).val * fn w * (b ^ (Multiplicative.toAdd z).val)⁻¹
      induction (Multiplicative.toAdd z).val generalizing w with
      | zero => simp
      | succ k ih => rw [pow_succ, MulAut.mul_apply, ih, hconj_inv, pow_succ]; group

@[simp, grind =]
theorem universalGroupULift_uGenA {G : Type*} [Group G] (a b : G)
    (hcomm : ∀ i j : ℕ, i < j → j < p → rightComm (iterRightComm a b i) (iterRightComm a b j) = 1)
    (hiter : iterRightComm a b p =
      ((List.Ico 1 p).map (fun j ↦ iterRightComm a b j ^ (-(Nat.choose p j : ℤ)))).prod)
    (ha : a ^ (p ^ m) = 1)
    (hpow : ∀ i : ℕ, 1 ≤ i → i < p → iterRightComm a b i ^ (p ^ (m - 1)) = 1)
    (hb : b ^ (p ^ (m - 1)) = 1) (i : Fin p) :
    universalGroupULift a b hcomm hiter ha hpow hb (uGenA p m i) = iterRightComm a b i.val := by
  rw [universalGroupULift, uGenA_def, SemidirectProduct.lift_inl, universalLiftBaseHom_wGenA]

theorem universalGroupULift_uGenA_zero {G : Type*} [Group G] (a b : G)
    (hcomm : ∀ i j : ℕ, i < j → j < p → rightComm (iterRightComm a b i) (iterRightComm a b j) = 1)
    (hiter : iterRightComm a b p =
      ((List.Ico 1 p).map (fun j ↦ iterRightComm a b j ^ (-(Nat.choose p j : ℤ)))).prod)
    (ha : a ^ (p ^ m) = 1)
    (hpow : ∀ i : ℕ, 1 ≤ i → i < p → iterRightComm a b i ^ (p ^ (m - 1)) = 1)
    (hb : b ^ (p ^ (m - 1)) = 1) :
    universalGroupULift a b hcomm hiter ha hpow hb (uGenA p m ⟨0, hp.out.pos⟩) = a := by
  simp

@[simp, grind =]
theorem universalGroupULift_uGenB (hm : 2 ≤ m) {G : Type*} [Group G] (a b : G)
    (hcomm : ∀ i j : ℕ, i < j → j < p → rightComm (iterRightComm a b i) (iterRightComm a b j) = 1)
    (hiter : iterRightComm a b p =
      ((List.Ico 1 p).map (fun j ↦ iterRightComm a b j ^ (-(Nat.choose p j : ℤ)))).prod)
    (ha : a ^ (p ^ m) = 1)
    (hpow : ∀ i : ℕ, 1 ≤ i → i < p → iterRightComm a b i ^ (p ^ (m - 1)) = 1)
    (hb : b ^ (p ^ (m - 1)) = 1) :
    universalGroupULift a b hcomm hiter ha hpow hb (uGenB p m) = b := by
  have : Fact (1 < p ^ (m - 1)) := ⟨one_lt_pow₀ hp.out.one_lt (by omega)⟩
  rw [universalGroupULift, uGenB_def, SemidirectProduct.lift_inr]
  change b ^ (1 : ZMod (p ^ (m - 1))).val = b
  rw [ZMod.val_one, pow_one]

/-- Defining relator set on `FreeGroup (Fin 2)` presenting `UniversalGroupU p m`. -/
def universalRelators (p m : ℕ) : Set (FreeGroup (Fin 2)) :=
  let a0 := FreeGroup.of (0 : Fin 2)
  let b0 := FreeGroup.of (1 : Fin 2)
  {rightComm (iterRightComm a0 b0 i) (iterRightComm a0 b0 j) |
      (i : ℕ) (j : ℕ) (_ : i < j ∧ j < p)} ∪
    {iterRightComm a0 b0 p *
      (((List.Ico 1 p).map (fun j ↦ iterRightComm a0 b0 j ^ (-(Nat.choose p j : ℤ)))).prod)⁻¹} ∪
    {a0 ^ (p ^ m)} ∪
    {iterRightComm a0 b0 i ^ (p ^ (m - 1)) | (i : ℕ) (_ : 1 ≤ i ∧ i < p)} ∪
    {b0 ^ (p ^ (m - 1))}

/-- Definitional expansion of `universalRelators`. -/
theorem universalRelators_def (p m : ℕ) :
    universalRelators p m =
      let a0 := FreeGroup.of (0 : Fin 2)
      let b0 := FreeGroup.of (1 : Fin 2)
      {rightComm (iterRightComm a0 b0 i) (iterRightComm a0 b0 j) |
          (i : ℕ) (j : ℕ) (_ : i < j ∧ j < p)} ∪
        {iterRightComm a0 b0 p *
          (((List.Ico 1 p).map
            (fun j ↦ iterRightComm a0 b0 j ^ (-(Nat.choose p j : ℤ)))).prod)⁻¹} ∪
        {a0 ^ (p ^ m)} ∪
        {iterRightComm a0 b0 i ^ (p ^ (m - 1)) | (i : ℕ) (_ : 1 ≤ i ∧ i < p)} ∪
        {b0 ^ (p ^ (m - 1))} := by rfl

/-- Explicit isomorphism `PresentedGroup (universalRelators p m) ≃* UniversalGroupU p m` for
$2 \le m$. -/
def presentedUniversalGroupUEquiv (hm : 2 ≤ m) :
    PresentedGroup (universalRelators p m) ≃* UniversalGroupU p m := by
  let fGen : Fin 2 → UniversalGroupU p m := ![uGenA p m ⟨0, hp.out.pos⟩, uGenB p m]
  have hfGen0 : FreeGroup.lift fGen (FreeGroup.of 0) = uGenA p m ⟨0, hp.out.pos⟩ := by simp [fGen]
  have hfGen1 : FreeGroup.lift fGen (FreeGroup.of 1) = uGenB p m := by simp [fGen]
  have hrels : ∀ r ∈ universalRelators p m, FreeGroup.lift fGen r = 1 := by
    intro r hr
    rcases hr with (((⟨i, j, ⟨hij, hjp⟩, rfl⟩ | hr2) | hr3) | ⟨i, ⟨hi1, hip⟩, rfl⟩) | hr5
    · simp only [map_rightComm, map_iterRightComm, hfGen0, hfGen1]
      rw [← uGenA_eq_iterRightComm hm ⟨i, Nat.lt_trans hij hjp⟩,
        ← uGenA_eq_iterRightComm hm ⟨j, hjp⟩, rightComm_eq_one_iff, uGenA_def, uGenA_def]
      exact (Commute.all _ _).map SemidirectProduct.inl
    · rw [Set.mem_singleton_iff.mp hr2, map_mul, map_inv, map_iterRightComm, map_list_prod,
        List.map_map, hfGen0, hfGen1]
      have ha0_mem : uGenA p m ⟨0, hp.out.pos⟩ ∈ universalMaximalM p m := by
        rw [universalMaximalM_def]
        exact Subgroup.mem_sup_right ⟨wGenA p m ⟨0, hp.out.pos⟩, (uGenA_def _ _ _).symm⟩
      have hiterU := iterRightComm_prime_eq_list_prod_of_isCoatom
        (isPGroup_universalGroupU p m) (isCoatom_universalMaximalM hm) (uGenB p m) ha0_mem
      rw [hiterU]
      have hl : (List.map (FreeGroup.lift fGen ∘ fun j ↦
            iterRightComm (FreeGroup.of 0) (FreeGroup.of 1) j ^ (-(Nat.choose p j : ℤ)))
          (List.Ico 1 p)) =
          (List.Ico 1 p).map (fun j ↦
            iterRightComm (uGenA p m ⟨0, hp.out.pos⟩) (uGenB p m) j ^ (-(Nat.choose p j : ℤ))) :=
        List.map_congr_left fun j _ ↦ by
          simp [Function.comp_apply, map_iterRightComm, hfGen0, hfGen1]
      rw [hl, mul_inv_cancel]
    · rw [Set.mem_singleton_iff.mp hr3, map_pow, hfGen0, uGenA_zero_pow_eq_one]
    · simp only [map_pow, map_iterRightComm, hfGen0, hfGen1]
      rw [← uGenA_eq_iterRightComm hm ⟨i, hip⟩, uGenA_pow_eq_one_of_pos hi1]
    · rw [Set.mem_singleton_iff.mp hr5, map_pow, hfGen1, uGenB_pow_eq_one]
  let toU : PresentedGroup (universalRelators p m) →* UniversalGroupU p m :=
    PresentedGroup.toGroup hrels
  let pA : PresentedGroup (universalRelators p m) := PresentedGroup.of 0
  let pB : PresentedGroup (universalRelators p m) := PresentedGroup.of 1
  have hmk_of (k : Fin 2) : PresentedGroup.mk (universalRelators p m) (FreeGroup.of k) =
      PresentedGroup.of k := rfl
  let fromU : UniversalGroupU p m →* PresentedGroup (universalRelators p m) :=
    universalGroupULift pA pB
      (fun i j hij hjp ↦ by
        have hmem : rightComm (iterRightComm (FreeGroup.of 0) (FreeGroup.of 1) i)
            (iterRightComm (FreeGroup.of 0) (FreeGroup.of 1) j) ∈ universalRelators p m :=
          Or.inl (Or.inl (Or.inl (Or.inl ⟨i, j, ⟨hij, hjp⟩, rfl⟩)))
        simpa [map_rightComm, map_iterRightComm, hmk_of, pA, pB] using
          PresentedGroup.one_of_mem hmem)
      (by
        have hmem : iterRightComm (FreeGroup.of 0) (FreeGroup.of 1) p *
            (((List.Ico 1 p).map (fun j ↦
              iterRightComm (FreeGroup.of 0) (FreeGroup.of 1) j ^
                (-(Nat.choose p j : ℤ)))).prod)⁻¹ ∈
            universalRelators p m := Or.inl (Or.inl (Or.inl (Or.inr rfl)))
        have h1 := PresentedGroup.one_of_mem hmem
        rw [map_mul, map_inv, map_iterRightComm, map_list_prod, List.map_map, hmk_of, hmk_of] at h1
        have hl : (List.map (PresentedGroup.mk (universalRelators p m) ∘ fun j ↦
              iterRightComm (FreeGroup.of 0) (FreeGroup.of 1) j ^ (-(Nat.choose p j : ℤ)))
            (List.Ico 1 p)) =
            (List.Ico 1 p).map (fun j ↦ iterRightComm pA pB j ^ (-(Nat.choose p j : ℤ))) :=
          List.map_congr_left fun j _ ↦ by
            simp [Function.comp_apply, map_iterRightComm, hmk_of, pA, pB]
        rw [hl] at h1; exact mul_inv_eq_one.mp h1)
      (by
        have hmem : FreeGroup.of (0 : Fin 2) ^ (p ^ m) ∈ universalRelators p m :=
          Or.inl (Or.inl (Or.inr rfl))
        simpa [map_pow, hmk_of, pA] using PresentedGroup.one_of_mem hmem)
      (fun i hi1 hip ↦ by
        have hmem : iterRightComm (FreeGroup.of 0) (FreeGroup.of 1) i ^ (p ^ (m - 1)) ∈
            universalRelators p m := Or.inl (Or.inr ⟨i, ⟨hi1, hip⟩, rfl⟩)
        simpa [map_pow, map_iterRightComm, hmk_of, pA, pB] using PresentedGroup.one_of_mem hmem)
      (by
        have hmem : FreeGroup.of (1 : Fin 2) ^ (p ^ (m - 1)) ∈ universalRelators p m := Or.inr rfl
        simpa [map_pow, hmk_of, pB] using PresentedGroup.one_of_mem hmem)
  refine MonoidHom.toMulEquiv toU fromU ?_ ?_
  · refine PresentedGroup.ext fun k ↦ ?_
    fin_cases k <;> simp [toU, fromU, hm, fGen, pA, pB]
  · have hle : (⊤ : Subgroup (UniversalGroupU p m)) ≤
        (toU.comp fromU).eqLocus (MonoidHom.id _) := by
      rw [← closure_uGenA_zero_uGenB hm, Subgroup.closure_le]
      intro g hg
      rcases hg with rfl | hg1
      · change toU (fromU (uGenA p m ⟨0, hp.out.pos⟩)) = uGenA p m ⟨0, hp.out.pos⟩
        simp [toU, fromU, fGen, pA, pB]
      · rw [Set.mem_singleton_iff.mp hg1]
        change toU (fromU (uGenB p m)) = uGenB p m
        simp [toU, fromU, hm, fGen, pA, pB]
    exact MonoidHom.ext fun g ↦ hle (Subgroup.mem_top g)

/-- Nonempty isomorphism witnessing the presentation of `UniversalGroupU p m` ($2 \le m$). -/
theorem nonempty_presentedUniversalGroupUEquiv (hm : 2 ≤ m) :
    Nonempty (PresentedGroup (universalRelators p m) ≃* UniversalGroupU p m) :=
  ⟨presentedUniversalGroupUEquiv hm⟩

end UniversalPresentation

/-! ### 2. The Universal Quotient $U / D$ and Element Orders Outside $M / D$ -/

section UniversalQuotient

variable {p m : ℕ} [hp : Fact p.Prime]

private lemma universalSubgroupD_le_frattini (hm : 2 ≤ m) :
    universalSubgroupD p m ≤ _root_.frattini (UniversalGroupU p m) := by
  rw [universalSubgroupD_le_iff, uGenD_def]
  have hexp0 : uGenA p m ⟨0, hp.out.pos⟩ ^ (p ^ (m - 1)) =
      (uGenA p m ⟨0, hp.out.pos⟩ ^ p) ^ (p ^ (m - 2)) := by
    rw [← pow_mul, mul_comm, ← pow_succ, show m - 2 + 1 = m - 1 by omega]
  have ha0p : uGenA p m ⟨0, hp.out.pos⟩ ^ (p ^ (m - 1)) ∈
      _root_.frattini (UniversalGroupU p m) := by
    rw [hexp0, frattini_universalGroupU_eq_closure hm]
    exact Subgroup.pow_mem _ (Subgroup.subset_closure (Or.inl (by simp))) _
  have haL : uGenA p m ⟨p - 1, Nat.sub_lt hp.out.pos Nat.one_pos⟩ ^ (p ^ (m - 2)) ∈
      _root_.frattini (UniversalGroupU p m) := by
    rw [frattini_universalGroupU_eq_closure hm]
    exact Subgroup.pow_mem _ (Subgroup.subset_closure
      (Or.inr ⟨_, by have := hp.out.two_le; dsimp; omega, rfl⟩)) _
  exact (_root_.frattini (UniversalGroupU p m)).mul_mem ha0p haL

/-- For $2 \le m$, $D \le M$. -/
theorem universalSubgroupD_le_universalMaximalM (hm : 2 ≤ m) :
    universalSubgroupD p m ≤ universalMaximalM p m :=
  (universalSubgroupD_le_frattini hm).trans (frattini_universalGroupU_le_universalMaximalM hm)

/-- For $2 \le m$, the central subgroup $D$ belongs to $\mathcal{N}$. -/
theorem universalSubgroupD_mem_universalNormalSetN (hm : 2 ≤ m) :
    universalSubgroupD p m ∈ universalNormalSetN p m := by
  rw [mem_universalNormalSetN_iff]
  have hdp : uGenD p m ^ p = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (by rw [orderOf_uGenD hm])
  let i0 : Fin p := ⟨0, hp.out.pos⟩
  let iL : Fin p := ⟨p - 1, Nat.sub_lt hp.out.pos Nat.one_pos⟩
  have hcommD : Commute (uGenA p m i0 ^ (p ^ (m - 1))) (uGenA p m iL ^ (p ^ (m - 2))) := by
    simp only [uGenA_def, ← map_pow]; exact (Commute.all _ _).map SemidirectProduct.inl
  refine ⟨inferInstance, le_rfl, universalSubgroupD_le_frattini hm, ?_, ?_⟩
  · rw [eq_bot_iff]; intro x ⟨hxD, hxa0⟩
    rw [universalSubgroupD_def] at hxD
    obtain ⟨r, hr_lt, rfl⟩ := exists_pow_lt_of_mem_zpowers_of_pow_eq_one hp.out.pos hdp hxD
    obtain ⟨s, hs⟩ := Subgroup.mem_zpowers_iff.mp hxa0
    have hne : iL ≠ i0 := fun h ↦ by
      have hv := congrArg Fin.val h; have := hp.out.two_le; dsimp [i0, iL] at hv; omega
    have heval : (uGenD p m ^ r).left iL = (uGenA p m i0 ^ s).left iL := by rw [hs]
    have hlhs : (uGenD p m ^ r).left iL =
        Multiplicative.ofAdd ((p ^ (m - 2) * r : ℕ) : ZMod (universalBaseModulus p m iL)) := by
      have huDr : (uGenD p m ^ r).left =
          wGenA p m i0 ^ (p ^ (m - 1) * r) * wGenA p m iL ^ (p ^ (m - 2) * r) := by
        rw [uGenD_def, hcommD.mul_pow, ← pow_mul, ← pow_mul]
        simp [uGenA_def, ← map_pow, ← map_mul, i0, iL]
      rw [huDr, Pi.mul_apply, Pi.pow_apply, Pi.pow_apply, wGenA_apply_ne p m hne,
        one_pow, one_mul, wGenA_apply_self, ofAdd_one_pow_eq]
    have hrhs : (uGenA p m i0 ^ s).left iL = 1 := by
      let evL := Pi.evalMonoidHom
        (fun i ↦ Multiplicative (ZMod (universalBaseModulus p m i))) iL
      rw [uGenA_def, ← map_zpow, SemidirectProduct.left_inl]
      change evL (wGenA p m i0 ^ s) = 1
      rw [map_zpow]; change (wGenA p m i0 iL) ^ s = 1
      rw [wGenA_apply_ne p m hne, one_zpow]
    rw [hlhs, hrhs] at heval
    have hdvd := (ZMod.natCast_eq_zero_iff (p ^ (m - 2) * r) (universalBaseModulus p m iL)).mp
      (Multiplicative.ofAdd.injective heval)
    rw [universalBaseModulus_of_pos (i := iL) (by have := hp.out.two_le; dsimp [iL]; omega),
      show p ^ (m - 1) = p ^ (m - 2) * p by
        rw [← pow_succ, show m - 2 + 1 = m - 1 by omega]] at hdvd
    have hpr : p ∣ r := (Nat.mul_dvd_mul_iff_left (pow_pos hp.out.pos (m - 2))).mp hdvd
    rw [Nat.eq_zero_of_dvd_of_lt hpr hr_lt, pow_zero]; exact Subgroup.one_mem _
  · intro hcomm_le
    have hiL1 : 1 ≤ iL.val := by have := hp.out.two_le; dsimp [iL]; omega
    have haL_mem : uGenA p m iL ∈ universalSubgroupD p m := by
      refine hcomm_le ?_
      rw [commutator_universalGroupU_eq_closure_uGenA hm]
      exact Subgroup.subset_closure ⟨iL, hiL1, rfl⟩
    rw [universalSubgroupD_def] at haL_mem
    obtain ⟨r, hr_lt, hkr⟩ := exists_pow_lt_of_mem_zpowers_of_pow_eq_one hp.out.pos hdp haL_mem
    have hne0 : i0 ≠ iL := fun h ↦ by
      have hv := congrArg Fin.val h; have := hp.out.two_le; dsimp [i0, iL] at hv; omega
    have heval0 : (uGenD p m ^ r).left i0 = (uGenA p m iL).left i0 := by rw [hkr]
    have huDr : (uGenD p m ^ r).left =
        wGenA p m i0 ^ (p ^ (m - 1) * r) * wGenA p m iL ^ (p ^ (m - 2) * r) := by
      rw [uGenD_def, hcommD.mul_pow, ← pow_mul, ← pow_mul]
      simp [uGenA_def, ← map_pow, ← map_mul, i0, iL]
    rw [huDr, uGenA_def, SemidirectProduct.left_inl, Pi.mul_apply, Pi.pow_apply, Pi.pow_apply,
      wGenA_apply_self, wGenA_apply_ne p m hne0, one_pow, mul_one, ofAdd_one_pow_eq] at heval0
    have hdvd := (ZMod.natCast_eq_zero_iff (p ^ (m - 1) * r) (universalBaseModulus p m i0)).mp
      (Multiplicative.ofAdd.injective heval0)
    rw [universalBaseModulus_zero, show p ^ m = p ^ (m - 1) * p by
      rw [← pow_succ, show m - 1 + 1 = m by omega]] at hdvd
    have hr0 : r = 0 := Nat.eq_zero_of_dvd_of_lt
      ((Nat.mul_dvd_mul_iff_left (pow_pos hp.out.pos (m - 1))).mp hdvd) hr_lt
    rw [hr0, pow_zero] at hkr
    have hord := orderOf_uGenA_of_pos (p := p) (m := m) hiL1
    rw [hkr, orderOf_one] at hord
    have := one_lt_pow₀ hp.out.one_lt (by omega : m - 1 ≠ 0); omega

/-- For $2 \le m$ and any $N \in \mathcal{N}$, $N \cap U' = \{1\}$. -/
theorem inf_commutator_eq_bot_of_mem_universalNormalSetN (hm : 2 ≤ m)
    {N : Subgroup (UniversalGroupU p m)} (hN : N ∈ universalNormalSetN p m) :
    N ⊓ _root_.commutator (UniversalGroupU p m) = ⊥ := by
  obtain ⟨hNnorm, hDN, _, hNa0, _⟩ := (mem_universalNormalSetN_iff).mp hN
  by_contra hne
  have hz_mem : iterRightComm (uGenA p m ⟨0, hp.out.pos⟩) (uGenB p m) (p - 1) ^ (p ^ (m - 2)) ∈
      N ⊓ _root_.commutator (UniversalGroupU p m) :=
    iterRightComm_pow_mem_of_normal_le_commutator hm inf_le_right hne
  have huD_mem : uGenD p m ∈ N := universalSubgroupD_le_iff.mp hDN
  rw [uGenD_def, uGenA_eq_iterRightComm hm ⟨p - 1, Nat.sub_lt hp.out.pos Nat.one_pos⟩] at huD_mem
  have ha0_mem : uGenA p m ⟨0, hp.out.pos⟩ ^ (p ^ (m - 1)) ∈ N := by
    simpa using N.mul_mem huD_mem (N.inv_mem hz_mem.1)
  have ha0_bot : uGenA p m ⟨0, hp.out.pos⟩ ^ (p ^ (m - 1)) ∈
      N ⊓ Subgroup.zpowers (uGenA p m ⟨0, hp.out.pos⟩) :=
    ⟨ha0_mem, Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _⟩
  rw [hNa0, Subgroup.mem_bot] at ha0_bot
  have hord := orderOf_uGenA_zero p m
  have hdvd : orderOf (uGenA p m ⟨0, hp.out.pos⟩) ∣ p ^ (m - 1) :=
    orderOf_dvd_iff_pow_eq_one.mpr ha0_bot
  rw [hord] at hdvd
  exact Nat.not_dvd_of_pos_of_lt (pow_pos hp.out.pos (m - 1))
    (Nat.pow_lt_pow_right hp.out.one_lt (by omega)) hdvd

/-- For $2 \le m$, $|U / D| = p^{(m - 1)(p + 1)}$. -/
theorem natCard_quotient_universalSubgroupD (hm : 2 ≤ m) :
    Nat.card (UniversalGroupU p m ⧸ universalSubgroupD p m) = p ^ ((m - 1) * (p + 1)) := by
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (universalSubgroupD p m)
  rw [natCard_universalGroupU hm, natCard_universalSubgroupD hm, pow_succ] at hlag
  exact (Nat.mul_right_cancel hp.out.pos hlag).symm

private lemma mul_mem_universalMaximalM_pow_mem_D (hm : 2 ≤ m) {x : UniversalGroupU p m}
    (hx : x ∈ universalMaximalM p m) :
    (uGenB p m * x) ^ (p ^ (m - 1)) ∈ universalSubgroupD p m := by
  let M := universalMaximalM p m
  let κ := normalAbelianCommEnd M (uGenB p m)
  let xM : M := ⟨x, hx⟩
  have hb0p_mem : uGenB p m ^ p ∈ M := by
    rw [show M = universalMaximalM p m from rfl, universalMaximalM_def]
    exact Subgroup.mem_sup_left (Subgroup.mem_zpowers _)
  let bpM : M := ⟨uGenB p m ^ p, hb0p_mem⟩
  have hpow_p : (uGenB p m * x) ^ p =
      ((bpM * xM ^ p * ∏ j ∈ Finset.Ico 1 p, (κ ^ j) xM ^ Nat.choose p (j + 1) : M) :
        UniversalGroupU p m) := by
    have h := mul_pow_eq_of_normal_commutative M (uGenB p m) xM p
    simpa [bpM, xM, Subgroup.coe_mul, Subgroup.coe_pow, mul_assoc] using h
  have hpow_m1 : (uGenB p m * x) ^ (p ^ (m - 1)) =
      x ^ (p ^ (m - 1)) * iterRightComm x (uGenB p m) (p - 1) ^ (p ^ (m - 2)) := by
    have hexp_lhs : (uGenB p m * x) ^ (p ^ (m - 1)) = ((uGenB p m * x) ^ p) ^ (p ^ (m - 2)) := by
      rw [← pow_mul, mul_comm, ← pow_succ, show m - 2 + 1 = m - 1 by omega]
    have hexp_xM : (xM ^ p) ^ (p ^ (m - 2)) = xM ^ (p ^ (m - 1)) := by
      rw [← pow_mul, mul_comm, ← pow_succ, show m - 2 + 1 = m - 1 by omega]
    rw [hexp_lhs, hpow_p, ← Subgroup.coe_pow]
    have hbp_vanish : bpM ^ (p ^ (m - 2)) = 1 := Subtype.ext <| by
      change (uGenB p m ^ p) ^ (p ^ (m - 2)) = 1
      rw [← pow_mul, show p * p ^ (m - 2) = p ^ (m - 1) by
        rw [mul_comm, ← pow_succ, show m - 2 + 1 = m - 1 by omega], uGenB_pow_eq_one]
    have hprod_split : (∏ j ∈ Finset.Ico 1 p, (κ ^ j) xM ^ Nat.choose p (j + 1)) ^ (p ^ (m - 2)) =
        ((κ ^ (p - 1)) xM) ^ (p ^ (m - 2)) := by
      have hp1 : 1 ≤ p - 1 := by have := hp.out.two_le; omega
      have hIco : Finset.Ico 1 p = Finset.Ico 1 ((p - 1) + 1) := by
        rw [Nat.sub_add_cancel hp.out.one_le]
      rw [hIco, Finset.prod_Ico_succ_top hp1]
      have hmid_one : (∏ k ∈ Finset.Ico 1 (p - 1),
          (κ ^ k) xM ^ Nat.choose p (k + 1)) ^ (p ^ (m - 2)) = 1 := by
        rw [← Finset.prod_pow]
        refine Finset.prod_eq_one fun k hk ↦ Subtype.ext ?_
        obtain ⟨hk1, hklt⟩ := Finset.mem_Ico.mp hk
        obtain ⟨q, hq⟩ := hp.out.dvd_choose_self (by omega) (by omega : k + 1 < p)
        have hexp : p.choose (k + 1) * p ^ (m - 2) = p ^ (m - 1) * q := by
          calc p.choose (k + 1) * p ^ (m - 2) = (p ^ (m - 2) * p) * q := by rw [hq]; ring
            _ = p ^ (m - 1) * q := by rw [← pow_succ, show m - 2 + 1 = m - 1 by omega]
        have hmem_comm : iterRightComm x (uGenB p m) k ∈
            _root_.commutator (UniversalGroupU p m) := iterRightComm_mem_commutator _ _ hk1
        let ck : _root_.commutator (UniversalGroupU p m) :=
          ⟨iterRightComm x (uGenB p m) k, hmem_comm⟩
        have hcomm_pow : ck ^ (p ^ (m - 1)) = 1 :=
          orderOf_dvd_iff_pow_eq_one.mp
            ((Monoid.order_dvd_exponent ck).trans
              (exponent_commutator_universalGroupU (p := p) (m := m) hm).dvd)
        have hcomm_powG : iterRightComm x (uGenB p m) k ^ (p ^ (m - 1)) = 1 :=
          congrArg Subtype.val hcomm_pow
        rw [Subgroup.coe_pow, Subgroup.coe_pow, Subgroup.coe_one,
          coe_normalAbelianCommEnd_pow_apply, ← pow_mul, hexp, pow_mul, hcomm_powG, one_pow]
      rw [mul_pow, hmid_one, one_mul, show p.choose (p - 1 + 1) = 1 by
        rw [Nat.sub_add_cancel hp.out.one_le, Nat.choose_self], pow_one]
    rw [mul_pow, mul_pow, hbp_vanish, one_mul, hexp_xM, hprod_split, Subgroup.coe_mul,
      Subgroup.coe_pow, Subgroup.coe_pow, coe_normalAbelianCommEnd_pow_apply]
  let ψ : M →* M :=
    { toFun := fun y ↦ y ^ (p ^ (m - 1)) * (κ ^ (p - 1)) y ^ (p ^ (m - 2))
      map_one' := by simp
      map_mul' := fun y₁ y₂ ↦ by rw [mul_pow, map_mul, mul_pow, mul_mul_mul_comm] }
  let S : Subgroup M := (universalSubgroupD p m).comap (M.subtype.comp ψ)
  have hψ_coe (y : M) : (ψ y : UniversalGroupU p m) =
      (y : UniversalGroupU p m) ^ (p ^ (m - 1)) *
        iterRightComm (y : UniversalGroupU p m) (uGenB p m) (p - 1) ^ (p ^ (m - 2)) := by
    change ((y ^ (p ^ (m - 1)) * (κ ^ (p - 1)) y ^ (p ^ (m - 2)) : M) : UniversalGroupU p m) = _
    rw [Subgroup.coe_mul, Subgroup.coe_pow, Subgroup.coe_pow, coe_normalAbelianCommEnd_pow_apply]
  suffices xM ∈ S by
    have hmem : (ψ xM : UniversalGroupU p m) ∈ universalSubgroupD p m := this
    rwa [hψ_coe xM, ← hpow_m1] at hmem
  have haM (i : Fin p) : uGenA p m i ∈ M := by
    rw [show M = universalMaximalM p m from rfl, universalMaximalM_def]
    exact Subgroup.mem_sup_right ⟨wGenA p m i, (uGenA_def _ _ _).symm⟩
  have hgenM : Subgroup.closure (({bpM} : Set M) ∪
      {⟨uGenA p m i, haM i⟩ | i : Fin p}) = ⊤ := by
    rw [eq_top_iff]; intro u _
    let T := (Subgroup.closure (({bpM} : Set M) ∪
      {⟨uGenA p m i, haM i⟩ | i : Fin p})).map M.subtype
    have hT : M ≤ T := by
      dsimp only [M]
      rw [universalMaximalM_def, sup_le_iff]
      refine ⟨Subgroup.zpowers_le.mpr ⟨bpM, Subgroup.subset_closure (Or.inl rfl), rfl⟩, ?_⟩
      rintro _ ⟨w, rfl⟩
      change w ∈ T.comap SemidirectProduct.inl
      rw [← universalBaseW_eq_prod_wGenA p m w]
      refine Subgroup.prod_mem (T.comap SemidirectProduct.inl) fun i _ ↦ Subgroup.pow_mem _ ?_ _
      exact ⟨⟨uGenA p m i, haM i⟩, Subgroup.subset_closure (Or.inr ⟨i, rfl⟩), uGenA_def _ _ i⟩
    obtain ⟨v, hv, hveq⟩ := hT u.2
    rwa [← Subtype.ext hveq]
  have hleS : (⊤ : Subgroup M) ≤ S := by
    rw [← hgenM, Subgroup.closure_le]
    rintro _ (rfl | ⟨i, rfl⟩)
    · rw [SetLike.mem_coe, Subgroup.mem_comap, MonoidHom.comp_apply, Subgroup.coe_subtype, hψ_coe]
      have h1 : (bpM : UniversalGroupU p m) ^ (p ^ (m - 1)) = 1 := by
        change (uGenB p m ^ p) ^ (p ^ (m - 1)) = 1
        rw [← pow_mul, mul_comm, pow_mul, uGenB_pow_eq_one, one_pow]
      have h2 : iterRightComm (uGenB p m ^ p) (uGenB p m) (p - 1) = 1 := by
        obtain ⟨t, ht⟩ : ∃ t, p - 1 = 1 + t := ⟨p - 2, by have := hp.out.two_le; omega⟩
        rw [ht, iterRightComm_add (uGenB p m ^ p) (uGenB p m) 1 t, iterRightComm_one,
          rightComm_eq_one_iff.mpr ((Commute.refl (uGenB p m)).pow_left p),
          iterRightComm_one_left]
      change (bpM : UniversalGroupU p m) ^ (p ^ (m - 1)) *
        iterRightComm (uGenB p m ^ p) (uGenB p m) (p - 1) ^ (p ^ (m - 2)) ∈ _
      rw [h1, h2, one_pow, mul_one]; exact (universalSubgroupD p m).one_mem
    · rcases eq_zero_or_pos i.val with hi0 | hipos
      · have hi : i = ⟨0, hp.out.pos⟩ := Fin.ext hi0
        subst hi
        rw [SetLike.mem_coe, Subgroup.mem_comap, MonoidHom.comp_apply, Subgroup.coe_subtype, hψ_coe]
        change uGenA p m ⟨0, hp.out.pos⟩ ^ (p ^ (m - 1)) *
          iterRightComm (uGenA p m ⟨0, hp.out.pos⟩) (uGenB p m) (p - 1) ^ (p ^ (m - 2)) ∈ _
        rw [← uGenA_eq_iterRightComm hm ⟨p - 1, Nat.sub_lt hp.out.pos Nat.one_pos⟩, ← uGenD_def,
          universalSubgroupD_def]
        exact Subgroup.mem_zpowers _
      · rw [SetLike.mem_coe, Subgroup.mem_comap, MonoidHom.comp_apply, Subgroup.coe_subtype, hψ_coe]
        change uGenA p m i ^ (p ^ (m - 1)) *
          iterRightComm (uGenA p m i) (uGenB p m) (p - 1) ^ (p ^ (m - 2)) ∈ _
        rw [uGenA_pow_eq_one_of_pos hipos, one_mul]
        let a0M : M := ⟨uGenA p m ⟨0, hp.out.pos⟩, haM ⟨0, hp.out.pos⟩⟩
        have hp_pow : ((κ ^ p) a0M) ^ (p ^ (m - 2)) = 1 := by
          have hp_eq := iterRightComm_eq_of_pow_mem_normal_commutative M hp.out.one_le hb0p_mem a0M
          rw [hp_eq, ← Finset.prod_pow]
          refine Finset.prod_eq_one fun j hj ↦ Subtype.ext ?_
          obtain ⟨hj1, hjlt⟩ := Finset.mem_Ico.mp hj
          obtain ⟨q, hq⟩ := hp.out.dvd_choose_self (by omega) hjlt
          have hexp : p.choose j * p ^ (m - 2) = p ^ (m - 1) * q := by
            calc p.choose j * p ^ (m - 2) = (p ^ (m - 2) * p) * q := by rw [hq]; ring
              _ = p ^ (m - 1) * q := by rw [← pow_succ, show m - 2 + 1 = m - 1 by omega]
          rw [Subgroup.coe_pow, Subgroup.coe_zpow, Subgroup.coe_one,
            coe_normalAbelianCommEnd_pow_apply]
          change (iterRightComm (uGenA p m ⟨0, hp.out.pos⟩) (uGenB p m) j ^
            (-(p.choose j : ℤ))) ^ (p ^ (m - 2)) = 1
          rw [← uGenA_eq_iterRightComm hm ⟨j, hjlt⟩, zpow_neg, zpow_natCast, inv_pow,
            ← pow_mul, hexp, pow_mul, uGenA_pow_eq_one_of_pos hj1, one_pow, inv_one]
        have hshift : iterRightComm (uGenA p m i) (uGenB p m) (p - 1) ^ (p ^ (m - 2)) = 1 := by
          let apM : M := (κ ^ p) a0M
          have heq : iterRightComm (uGenA p m i) (uGenB p m) (p - 1) =
              (((κ ^ (i.val - 1)) apM : M) : UniversalGroupU p m) := by
            rw [coe_normalAbelianCommEnd_pow_apply, coe_normalAbelianCommEnd_pow_apply]
            change _ = iterRightComm (iterRightComm (uGenA p m ⟨0, hp.out.pos⟩) (uGenB p m) p)
              (uGenB p m) (i.val - 1)
            rw [← iterRightComm_add, uGenA_eq_iterRightComm hm i, ← iterRightComm_add]
            congr 1; omega
          rw [heq, ← Subgroup.coe_pow, ← map_pow, hp_pow, map_one, Subgroup.coe_one]
        rw [hshift]; exact (universalSubgroupD p m).one_mem
  exact hleS (Subgroup.mem_top xM)

/-- Every element $g \in (U / D) \setminus (M / D)$ has order dividing $p^{m-1}$ ($2 \le m$). -/
theorem orderOf_dvd_of_notMem_map_universalMaximalM (hm : 2 ≤ m)
    {g : UniversalGroupU p m ⧸ universalSubgroupD p m}
    (hg : g ∉ (universalMaximalM p m).map (QuotientGroup.mk' (universalSubgroupD p m))) :
    orderOf g ∣ p ^ (m - 1) := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective (universalSubgroupD p m) g
  have huM : u ∉ universalMaximalM p m := fun h ↦ hg ⟨u, h, rfl⟩
  let r := (Multiplicative.toAdd u.right).val % p
  let q := (Multiplicative.toAdd u.right).val / p
  have hxM : (uGenB p m ^ r)⁻¹ * u ∈ universalMaximalM p m := by
    rw [universalMaximalM_eq_comap, Subgroup.mem_comap]
    change SemidirectProduct.rightHom ((uGenB p m ^ r)⁻¹ * u) ∈ _
    rw [map_mul, map_inv, map_pow, uGenB_def, SemidirectProduct.rightHom_inr]
    have hur : ((Multiplicative.ofAdd 1 : Multiplicative (ZMod (p ^ (m - 1)))) ^ r)⁻¹ * u.right =
        ((Multiplicative.ofAdd 1) ^ p) ^ q := by
      have hu1 : u.right = (Multiplicative.ofAdd 1) ^ (Multiplicative.toAdd u.right).val := by
        rw [ofAdd_one_pow_eq, ZMod.natCast_zmod_val, ofAdd_toAdd]
      conv_lhs => rw [hu1, ← Nat.div_add_mod (Multiplicative.toAdd u.right).val p]
      rw [Nat.add_comm, pow_add, inv_mul_cancel_left, pow_mul]
    change ((Multiplicative.ofAdd 1) ^ r)⁻¹ * u.right ∈ _
    rw [hur]; exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) q
  have hr_pos : 0 < r := Nat.pos_of_ne_zero fun hr0 ↦ huM (by simpa [hr0] using hxM)
  have hr_lt : r < p := Nat.mod_lt _ hp.out.pos
  have hcop_rp : Nat.Coprime r p :=
    (hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hr_pos hr_lt)).symm
  let k : ℕ := ((r.gcdA p) % (p : ℤ)).toNat
  have hk_nonneg : 0 ≤ (r.gcdA p) % (p : ℤ) :=
    Int.emod_nonneg _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hrk_mod : (r * k) % p = 1 := by
    have hbez := Nat.gcd_eq_gcd_ab r p
    rw [hcop_rp.gcd_eq_one, Nat.cast_one] at hbez
    have hmodZ : ((r : ℤ) * (k : ℤ)) % (p : ℤ) = 1 % (p : ℤ) := by
      rw [Int.toNat_of_nonneg hk_nonneg, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
      have h1 : (r : ℤ) * r.gcdA p = 1 + (p : ℤ) * (-r.gcdB p) := by linarith
      rw [h1, Int.add_mul_emod_self_left]
    have hp_gt1 : (1 : ℤ) % (p : ℤ) = 1 :=
      Int.emod_eq_of_lt zero_le_one (by exact_mod_cast hp.out.one_lt)
    rw [hp_gt1, ← Int.natCast_mul, ← Int.natCast_emod] at hmodZ
    exact_mod_cast hmodZ
  have hyM : (uGenB p m)⁻¹ * u ^ k ∈ universalMaximalM p m := by
    let πM := QuotientGroup.mk' (universalMaximalM p m)
    have hker : πM.ker = universalMaximalM p m := QuotientGroup.ker_mk' _
    rw [← hker, MonoidHom.mem_ker, map_mul, map_inv, map_pow]
    have hu_coset : πM u = πM (uGenB p m ^ r) := by
      symm
      refine inv_mul_eq_one.mp ?_
      rw [← map_inv, ← map_mul, ← MonoidHom.mem_ker, hker]
      exact hxM
    have hbp_one : πM (uGenB p m ^ p) = 1 := by
      rw [← MonoidHom.mem_ker, hker, universalMaximalM_def]
      exact Subgroup.mem_sup_left (Subgroup.mem_zpowers _)
    rw [hu_coset, ← map_pow, ← pow_mul, ← Nat.div_add_mod (r * k) p, hrk_mod,
      Nat.add_comm (p * _) 1, pow_add, pow_one, map_mul, ← mul_assoc, inv_mul_cancel, one_mul,
      pow_mul, map_pow, hbp_one, one_pow]
  have huk_pow : (u ^ k) ^ (p ^ (m - 1)) ∈ universalSubgroupD p m := by
    have heq : u ^ k = uGenB p m * ((uGenB p m)⁻¹ * u ^ k) := by group
    rw [heq]; exact mul_mem_universalMaximalM_pow_mem_D hm hyM
  have hg_pow : (QuotientGroup.mk' (universalSubgroupD p m) u) ^ (k * p ^ (m - 1)) = 1 := by
    rw [pow_mul, ← map_pow, ← map_pow, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
    exact huk_pow
  have hdvd_mul : orderOf (QuotientGroup.mk' (universalSubgroupD p m) u) ∣ k * p ^ (m - 1) :=
    orderOf_dvd_iff_pow_eq_one.mpr hg_pow
  have hQ : IsPGroup p (UniversalGroupU p m ⧸ universalSubgroupD p m) :=
    (isPGroup_universalGroupU p m).to_quotient (universalSubgroupD p m)
  have hcop_kp : Nat.Coprime p k := by
    refine hp.out.coprime_iff_not_dvd.mpr fun hpk ↦ ?_
    have h0 : (r * k) % p = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hpk r)
    rw [hrk_mod] at h0; exact one_ne_zero h0
  exact (hQ.orderOf_coprime hcop_kp _).dvd_of_dvd_mul_left hdvd_mul

/-- For $2 \le m$, $\exp(U / D) = p^m$. -/
theorem exponent_quotient_universalSubgroupD (hm : 2 ≤ m) :
    Monoid.exponent (UniversalGroupU p m ⧸ universalSubgroupD p m) = p ^ m := by
  let π := QuotientGroup.mk' (universalSubgroupD p m)
  refine Nat.dvd_antisymm ?_ ?_
  · refine Monoid.exponent_dvd_of_forall_pow_eq_one fun g ↦ ?_
    by_cases hg : g ∈ (universalMaximalM p m).map π
    · obtain ⟨x, hxM, rfl⟩ := hg
      have hxpow : (⟨x, hxM⟩ : universalMaximalM p m) ^ (p ^ m) = 1 := by
        rw [← exponent_universalMaximalM p m]; exact Monoid.pow_exponent_eq_one _
      have hxpowU : x ^ (p ^ m) = 1 := congrArg Subtype.val hxpow
      rw [← map_pow, hxpowU, map_one]
    · obtain ⟨q, hq⟩ := pow_dvd_pow p (Nat.sub_le m 1)
      have hpow1 : g ^ (p ^ (m - 1)) = 1 :=
        orderOf_dvd_iff_pow_eq_one.mp (orderOf_dvd_of_notMem_map_universalMaximalM hm hg)
      rw [hq, pow_mul, hpow1, one_pow]
  · obtain ⟨_, _, _, hDa0, _⟩ :=
      (mem_universalNormalSetN_iff (p := p) (m := m)).mp
        (universalSubgroupD_mem_universalNormalSetN (p := p) (m := m) hm)
    let a0 := uGenA p m ⟨0, hp.out.pos⟩
    have hord_eq : orderOf (π a0) = orderOf a0 := by
      refine orderOf_eq_orderOf_iff.mpr fun n ↦ ?_
      rw [← map_pow, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
      refine ⟨fun hn ↦ Subgroup.mem_bot.mp
          (hDa0 ▸ ⟨hn, Subgroup.pow_mem _ (Subgroup.mem_zpowers _) n⟩),
        fun hn ↦ by rw [hn]; exact (universalSubgroupD p m).one_mem⟩
    rw [← orderOf_uGenA_zero p m, ← hord_eq]
    exact Monoid.order_dvd_exponent (π a0)

end UniversalQuotient

end Papers.arxiv_2401_07834

