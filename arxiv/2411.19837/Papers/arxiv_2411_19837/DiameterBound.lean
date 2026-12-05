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

public import Mathlib.GroupTheory.Solvable
public import Papers.arxiv_2411_19837.Graphs
public import TauCeti.GroupTheory.TrivialIntersection

import PaperLib.GroupTheory.Finite.Fitting
import PaperLib.GroupTheory.Finite.Hall.PiGroup
import PaperLib.GroupTheory.Finite.Hall.Solvable
import PaperLib.GroupTheory.PGroup.ElemAbelian
import PaperLib.GroupTheory.Subgroup.ChiefSeries
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Sylow
import Papers.arxiv_2411_19837.DiameterClaims
import Papers.arxiv_2411_19837.MinimalNormalDistance
import Papers.arxiv_2411_19837.Preliminaries

/-!
# Diameter Bound $\mathrm{diam}(\Gamma(G)) \le 6$ for Non-Frobenius Finite Soluble Groups

This module formalizes Section 5 of Farrell and Parker (2024): every finite soluble group $G$
that is not a Frobenius group has connected normalising graph $\Gamma(G)$ of diameter at most $6$,
completely under standard Lean axioms.

## Main declarations

* `normalisingGraph_ediam_le_six_of_not_frobenius`: extended diameter bound
  $(\Gamma(G)).\mathrm{ediam} \le 6$ when $G$ is finite soluble and admits no Frobenius
  complement.
* `normalisingGraph_preconnected_of_not_frobenius`: preconnectedness of $\Gamma(G)$ when $G$ is
  finite soluble and not a Frobenius group.
* `normalisingGraph_diam_le_six_of_not_frobenius`: natural-number diameter bound
  $(\Gamma(G)).\mathrm{diam} \le 6$ when $G$ is finite soluble and not a Frobenius group.
* `normalisingGraph_connected_of_not_frobenius`: connectedness of $\Gamma(G)$ when $G$ is
  non-trivial, finite soluble, and not a Frobenius group.

## Source correspondence

* `Normalising_and_Permuting_Graphs.tex`, Section 5 (Claims (4)–(7)
  and the non-Frobenius portion of the proof of Theorem `\label{Diam 6}` (i) and (ii), building on
  Claims (1)–(3.5), (6), and (7) from `DiameterClaims.lean`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_19837

open Subgroup
open scoped Pointwise

/-! ### 1. Main Contradiction for $\mathrm{diam}(\Gamma(G)) \ge 7$ (Claims (4)–(7)) -/

private lemma exists_gt_six_normalisingGraph_contradiction {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] [Nontrivial G]
    (hfrob : ¬ ∃ C : Subgroup G, TauCeti.IsFrobeniusComplement C)
    (hF_ne_top : Subgroup.fittingSubgroup G ≠ ⊤)
    (hex : ∃ x₀ xStar₀ : NonTrivialElem G, (6 : ℕ∞) < (normalisingGraph G).edist x₀ xStar₀) :
    False := by
  classical
  let F := Subgroup.fittingSubgroup G
  obtain ⟨x₀, xStar₀, hx₀_dist⟩ := hex
  obtain ⟨M₀, hM₀, _⟩ :=
    exists_isMinimalNormal_le_of_normal (K := (⊤ : Subgroup G)) inferInstance top_ne_bot
  have hN_quot : Nontrivial (G ⧸ F) := QuotientGroup.nontrivial_iff.mpr hF_ne_top
  have hFit_quot : Subgroup.fittingSubgroup (G ⧸ F) ≠ ⊥ :=
    Subgroup.fittingSubgroup_ne_bot_of_isSolvable
  have hex_t : ∃ t ∈ (Nat.card (G ⧸ F)).primeFactors, Subgroup.pCore t (G ⧸ F) ≠ ⊥ := by
    by_contra hall
    push Not at hall
    apply hFit_quot
    rw [Subgroup.fittingSubgroup_eq_iSup_pCore]
    exact iSup₂_eq_bot.mpr hall
  obtain ⟨t, ht_mem, hOt_ne⟩ := hex_t
  have ht : t.Prime := Nat.prime_of_mem_primeFactors ht_mem
  have : Fact t.Prime := ⟨ht⟩
  let π_quot := QuotientGroup.mk' F
  let Qbar : Subgroup (G ⧸ F) := Subgroup.pCore t (G ⧸ F)
  let K : Subgroup G := Qbar.comap π_quot
  have hK_norm : K.Normal := Subgroup.Normal.comap (Subgroup.instNormalPCore t) π_quot
  have hFK : F ≤ K := fun f hf ↦ by
    change QuotientGroup.mk' F f ∈ Qbar
    rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff f).mpr hf]
    exact Qbar.one_mem
  have hF_lt_K : F < K := lt_of_le_of_ne hFK fun hEq ↦ hOt_ne <| by
    rw [Subgroup.eq_bot_iff_forall]
    intro q hq
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective F q
    exact (QuotientGroup.eq_one_iff g).mpr (hEq ▸ hq)
  obtain ⟨T⟩ := Sylow.nonempty (p := t) (G := K)
  let T_G : Subgroup G := (T : Subgroup K).map K.subtype
  let H : Subgroup G := Subgroup.normalizer (T_G : Set G)
  have hTG_p : IsPGroup t T_G := T.isPGroup.map K.subtype
  have hK_eq_FT : F ⊔ T_G = K := by
    apply le_antisymm (sup_le hFK (by rintro _ ⟨a, _, rfl⟩; exact a.2))
    let F_K : Subgroup K := F.subgroupOf K
    have : F_K.Normal := Subgroup.Normal.subgroupOf (inferInstance : F.Normal) K
    let π_K : K →* K ⧸ F_K := QuotientGroup.mk' F_K
    have hK_mod_F : IsPGroup t (K ⧸ F_K) := by
      let ψ : K ⧸ F_K →* Qbar := QuotientGroup.lift F_K
        { toFun := fun a ↦ ⟨π_quot a.1, a.2⟩
          map_one' := Subtype.ext (map_one π_quot)
          map_mul' := fun _ _ ↦ Subtype.ext (map_mul π_quot _ _) }
        fun a ha ↦ Subtype.ext (by
          change π_quot a.1 = 1
          rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff a.1).mpr ha])
      have hψ_inj : Function.Injective ψ := (injective_iff_map_eq_one ψ).mpr fun q hq ↦ by
        obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
        have ha_eq1 : (a.1 : G ⧸ F) = 1 := congrArg Subtype.val hq
        exact (QuotientGroup.eq_one_iff a).mpr ((QuotientGroup.eq_one_iff a.1).mp ha_eq1)
      exact (Subgroup.isPGroup_pCore t (G ⧸ F)).of_injective ψ hψ_inj
    have hT_map_top : (T : Subgroup K).map π_K = ⊤ := by
      have hind1 : ((T : Subgroup K).map π_K).index ∣ (T : Subgroup K).index :=
        Subgroup.index_map_dvd (T : Subgroup K) (QuotientGroup.mk'_surjective F_K)
      have hnot : ¬ t ∣ ((T : Subgroup K).map π_K).index :=
        fun h ↦ T.not_dvd_index (h.trans hind1)
      have hind2 : ((T : Subgroup K).map π_K).index ∣ Nat.card (K ⧸ F_K) :=
        Subgroup.index_dvd_card _
      obtain ⟨m, hm⟩ := hK_mod_F.exists_card_eq
      rw [hm] at hind2
      exact Subgroup.index_eq_one.mp (Nat.eq_one_of_dvd_coprimes
        ((ht.coprime_iff_not_dvd.mpr hnot).pow_left m) hind2 dvd_rfl)
    intro k hk
    have h1 : π_K ⟨k, hk⟩ ∈ (T : Subgroup K).map π_K := hT_map_top.symm ▸ Subgroup.mem_top _
    rcases Subgroup.mem_map.mp h1 with ⟨a, haT, ha_eq⟩
    have hf : k * a.1⁻¹ ∈ F := (QuotientGroup.eq_one_iff (⟨k, hk⟩ * a⁻¹)).mp (by
      change π_K (⟨k, hk⟩ * a⁻¹) = 1
      rw [map_mul, map_inv, ha_eq, mul_inv_cancel])
    have hk_eq : k = (k * a.1⁻¹) * a.1 := by group
    rw [hk_eq]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hf) (Subgroup.mem_sup_right ⟨a, haT, rfl⟩)
  have hFH_top : F ⊔ H = ⊤ := by
    have hfrat : H ⊔ K = ⊤ := Sylow.normalizer_sup_eq_top T
    calc F ⊔ H = H ⊔ F := sup_comm F H
      _ = H ⊔ (T_G ⊔ F) := by
          rw [← sup_assoc, sup_eq_left.mpr (Subgroup.le_normalizer : T_G ≤ H)]
      _ = H ⊔ K := by rw [sup_comm T_G F, hK_eq_FT]
      _ = ⊤ := hfrat
  let π' : Set ℕ := {q : ℕ | q.Prime ∧ ¬ q ∣ Nat.card F}
  have : Group.IsSolvable H := inferInstance
  obtain ⟨L₀, hL₀⟩ := Group.IsSolvable.exists_isHallPiSubgroup (G := H) π'
  let L : Subgroup G := L₀.map H.subtype
  have hL_hall : L.IsHallPiSubgroup π' :=
    isHallPiSubgroup_in_normal_sup hFH_top π' (fun _ hq _ ↦ hq.2) hL₀
  have hL_le_H : L ≤ H := fun _ ⟨a, _, ha⟩ ↦ ha ▸ a.2
  have hx₀_cop : Nat.Coprime (orderOf x₀.1) (Nat.card F) :=
    (minimalNormal_obstruction_claims hfrob hx₀_dist hM₀).2.2.2.2.2.2.2.1
  have hx₀_pi : IsPiGroup π' (Subgroup.zpowers x₀.1) := by
    rw [isPiGroup_iff_prime_dvd_card]
    intro q hq hqdvd
    rw [Nat.card_zpowers] at hqdvd
    exact ⟨hq, fun hqF ↦ hq.ne_one (Nat.eq_one_of_dvd_coprimes hx₀_cop hqdvd hqF)⟩
  obtain ⟨c₁, hc₁⟩ := hL_hall.exists_conj_le_of_isPiGroup hx₀_pi
  let x : NonTrivialElem G := normalisingGraphConjIso c₁ x₀
  let xStar : NonTrivialElem G := normalisingGraphConjIso c₁ xStar₀
  have hx_dist : (6 : ℕ∞) < (normalisingGraph G).edist x xStar := by
    rwa [(normalisingGraphConjIso c₁).edist_eq]
  have hx_H : x.1 ∈ H := hL_le_H (hc₁ (Subgroup.smul_mem_pointwise_smul x₀.1
    (MulAut.conj c₁) (Subgroup.zpowers x₀.1) (Subgroup.mem_zpowers x₀.1)))
  have hxStar_cop : Nat.Coprime (orderOf xStar.1) (Nat.card F) :=
    (minimalNormal_obstruction_claims hfrob hx_dist hM₀).2.2.2.2.2.2.2.2
  have hxStar_pi : IsPiGroup π' (Subgroup.zpowers xStar.1) := by
    rw [isPiGroup_iff_prime_dvd_card]
    intro q hq hqdvd
    rw [Nat.card_zpowers] at hqdvd
    exact ⟨hq, fun hqF ↦ hq.ne_one (Nat.eq_one_of_dvd_coprimes hxStar_cop hqdvd hqF)⟩
  obtain ⟨c₂, hc₂⟩ := hL_hall.exists_conj_le_of_isPiGroup hxStar_pi
  have hc₂_mul : c₂⁻¹ ∈ (F : Set G) * (H : Set G) := by
    rw [← Subgroup.normal_mul, hFH_top]; exact Subgroup.mem_top _
  rcases Set.mem_mul.mp hc₂_mul with ⟨g, hgF, h, hhH, hgh⟩
  have hxStar_Hg : xStar.1 ∈ MulAut.conj g • H := by
    have hxStar_c : xStar.1 ∈ MulAut.conj c₂⁻¹ • H := by
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, inv_inv]
      exact hL_le_H (hc₂ (Subgroup.smul_mem_pointwise_smul xStar.1 (MulAut.conj c₂)
        (Subgroup.zpowers xStar.1) (Subgroup.mem_zpowers xStar.1)))
    have hsmul_eq : MulAut.conj c₂⁻¹ • H = MulAut.conj g • H := by
      rw [← hgh, map_mul, mul_smul]
      have hfix : MulAut.conj h • H = H := by
        ext u
        rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def, MulAut.conj_inv_apply]
        exact ⟨fun hu ↦ by simpa [mul_assoc] using H.mul_mem (H.mul_mem hhH hu) (H.inv_mem hhH),
          fun hu ↦ H.mul_mem (H.mul_mem (H.inv_mem hhH) hu) hhH⟩
      rw [hfix]
    rwa [hsmul_eq] at hxStar_c
  -- Claim (4): t ∉ π(F)
  have hclm4 : ¬ t ∣ Nat.card F := by
    intro ht_F
    obtain ⟨M, hM, hM_le_Ot⟩ := exists_isMinimalNormal_le_of_normal
      (Subgroup.instNormalPCore t) (pCore_ne_bot_of_prime_dvd_fitting ht ht_F)
    have hM_le_K : M ≤ K := (hM_le_Ot.trans Subgroup.pCore_le_fittingSubgroup).trans hFK
    have hM_p : IsPGroup t M := (Subgroup.isPGroup_pCore t G).to_le hM_le_Ot
    have : M.Normal := hM.normal
    have : (M.subgroupOf K).Normal := Subgroup.Normal.subgroupOf hM.normal K
    have hM_sub_p : IsPGroup t (M.subgroupOf K) := hM_p.of_injective
      { toFun := fun a ↦ ⟨a.1.1, a.2⟩
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl }
      fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun x : M ↦ (x : G)) h))
    have hM_le_TG : M ≤ T_G :=
      fun m hm ↦ ⟨⟨m, hM_le_K hm⟩, hM_sub_p.le_sylow_of_normal T hm, rfl⟩
    have : Group.IsNilpotent T_G := hTG_p.isNilpotent
    have hM_TG_ne : M.subgroupOf T_G ≠ ⊥ := by
      intro hbot
      obtain ⟨⟨m, hmM⟩, hm1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hM.ne_bot
      have hmem : (⟨m, hM_le_TG hmM⟩ : T_G) ∈ M.subgroupOf T_G := hmM
      rw [hbot] at hmem
      exact hm1 (Subtype.ext (congrArg (fun u : T_G ↦ (u : G)) (Subgroup.mem_bot.mp hmem)))
    obtain ⟨⟨⟨m, hmTG⟩, hm_mem⟩, hm1⟩ :=
      Subgroup.ne_bot_iff_exists_ne_one.mp (Group.IsNilpotent.inf_center_ne_bot_of_normal hM_TG_ne)
    have hm_ne : m ≠ 1 := fun h1 ↦ hm1 (Subtype.ext (Subtype.ext h1))
    have hF_eq_CM := (minimalNormal_obstruction_claims hfrob hx_dist hM).2.2.2.2.2.2.1
    have hm_CK : m ∈ M ⊓ Subgroup.centralizer (K : Set G) := by
      refine ⟨hm_mem.1, ?_⟩
      rw [← hK_eq_FT]
      change m ∈ Subgroup.centralizer ((F ⊔ T_G : Subgroup G) : Set G)
      rw [Subgroup.mem_centralizer_iff]
      intro k hk
      have hF_le : F ≤ Subgroup.centralizer ({m} : Set G) := fun f hf ↦ by
        rw [Subgroup.mem_centralizer_iff]
        intro x hx
        rw [Set.mem_singleton_iff.mp hx]
        exact Subgroup.mem_centralizer_iff.mp
          (hF_eq_CM ▸ hf : f ∈ Subgroup.centralizer (M : Set G)) m hm_mem.1
      have hTG_le : T_G ≤ Subgroup.centralizer ({m} : Set G) := fun u hu ↦ by
        rw [Subgroup.mem_centralizer_iff]
        intro x hx
        rw [Set.mem_singleton_iff.mp hx]
        exact (congrArg Subtype.val (Subgroup.mem_center_iff.mp hm_mem.2 ⟨u, hu⟩)).symm
      exact (Subgroup.mem_centralizer_iff.mp (sup_le hF_le hTG_le hk) m
        (Set.mem_singleton m)).symm
    have hinf_ne : M ⊓ Subgroup.centralizer (K : Set G) ≠ ⊥ := fun hbot ↦ by
      have hmem := hm_CK
      rw [hbot] at hmem
      exact hm_ne (Subgroup.mem_bot.mp hmem)
    have : K.Normal := hK_norm
    have : M.Normal := hM.normal
    have : (Subgroup.centralizer (K : Set G)).Normal := Subgroup.normal_centralizer
    have hinf_eq_M : M ⊓ Subgroup.centralizer (K : Set G) = M :=
      (hM.eq_bot_or_eq_self inferInstance inf_le_left).resolve_left hinf_ne
    have hK_le_F : K ≤ F := by
      change K ≤ Subgroup.fittingSubgroup G
      rw [hF_eq_CM]
      intro k hk n hn
      exact (Subgroup.mem_centralizer_iff.mp ((hinf_eq_M ▸ hn).2) k hk).symm
    exact not_lt_of_ge hK_le_F hF_lt_K
  have hTG_ne : T_G ≠ ⊥ := fun hbot ↦ hF_lt_K.ne <| by
    rw [← hK_eq_FT, hbot, sup_bot_eq]
  have : Group.IsNilpotent T_G := hTG_p.isNilpotent
  have hZG_ne : (Subgroup.center T_G).map T_G.subtype ≠ ⊥ := by
    have : Nontrivial T_G := by
      obtain ⟨a, ha⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hTG_ne
      exact ⟨⟨a, 1, ha⟩⟩
    obtain ⟨⟨a, haZ⟩, ha⟩ :=
      Subgroup.ne_bot_iff_exists_ne_one.mp (Group.IsNilpotent.center_ne_bot T_G)
    exact fun hbot ↦ ha <| by
      have hmem : (a : G) ∈ (Subgroup.center T_G).map T_G.subtype :=
        Subgroup.mem_map_of_mem T_G.subtype haZ
      rw [hbot] at hmem
      exact Subtype.ext (Subtype.ext (Subgroup.mem_bot.mp hmem))
  obtain ⟨hxM₀, _, hclm1_x, hclm1_xStar, hclm2_x, hclm2_xStar, hF_eq_CM₀, hx_cop, hxStar_cop⟩ :=
    minimalNormal_obstruction_claims hfrob hx_dist hM₀
  have hF_eq_M₀ : F = Subgroup.centralizer (M₀ : Set G) := hF_eq_CM₀
  have hx_gt2 : (2 : ℕ∞) < setEdist (normalisingGraph G) x (subgroupVerts F) :=
    hF_eq_M₀ ▸ hclm1_x
  have hxStar_gt2 : (2 : ℕ∞) < setEdist (normalisingGraph G) xStar (subgroupVerts F) :=
    hF_eq_M₀ ▸ hclm1_xStar
  -- Claim (5): Z(T_G) is not cyclic
  have hclm5 : ¬ IsCyclic (Subgroup.center T_G) := by
    intro hcyc
    obtain ⟨n, hnM₀, hn_ed⟩ :=
      exists_edist_eq_setEdist (normalisingGraph G) x (subgroupVerts_nonempty hM₀.ne_bot)
    have hn_le3 : (normalisingGraph G).edist x n ≤ 3 := hn_ed ▸ hxM₀
    have hn_ne_top : (normalisingGraph G).edist x n ≠ ⊤ :=
      ne_top_of_le_ne_top (by decide) hn_le3
    obtain ⟨w, hw_len⟩ := SimpleGraph.exists_walk_of_edist_ne_top hn_ne_top
    have hw_nat_le : w.length ≤ 3 :=
      Nat.cast_le.mp (hw_len.symm ▸ hn_le3 : (w.length : ℕ∞) ≤ (3 : ℕ))
    have hw_eq3 : w.length = 3 := by
      by_contra hne
      have hle2 : w.length ≤ 2 := by omega
      exact not_lt_of_ge (setEdist_le_of_mem (H := subgroupVerts F) (h := n)
        (hM₀.le_fittingSubgroup_of_isSolvable hnM₀)
        (((normalisingGraph G).edist_le w).trans (by exact_mod_cast hle2))) hx_gt2
    have hget_b : ∃ a b₀ : NonTrivialElem G,
        (normalisingGraph G).Adj x a ∧ (normalisingGraph G).Adj a b₀ ∧
          (normalisingGraph G).Adj b₀ n := by
      cases w with
      | nil => simp at hw_eq3
      | cons h1 w1 =>
        cases w1 with
        | nil => simp at hw_eq3
        | cons h2 w2 =>
          cases w2 with
          | nil => simp at hw_eq3
          | cons h3 w3 =>
            cases w3 with
            | nil => exact ⟨_, _, h1, h2, h3⟩
            | cons _ _ => simp at hw_eq3
    obtain ⟨a, b₀, hxa, hab₀, hb₀n⟩ := hget_b
    obtain ⟨b, hb_ord, hb_zpow⟩ := exists_prime_order_mem_zpowers b₀
    have hab : (normalisingGraph G).edist a b ≤ 1 :=
      normalisingGraph_edist_le_one_of_mem_zpowers_right
        ((normalisingGraph G).edist_le hab₀.toWalk) hb_zpow
    have hbn : (normalisingGraph G).edist b n ≤ 1 := by
      rw [SimpleGraph.edist_comm]
      exact normalisingGraph_edist_le_one_of_mem_zpowers_right
        ((normalisingGraph G).edist_le hb₀n.symm.toWalk) hb_zpow
    have hb_not_F : b.1 ∉ F := fun hbF ↦ by
      have hxb : (normalisingGraph G).edist x b ≤ 2 :=
        ((normalisingGraph G).edist_triangle.trans (add_le_add
          ((normalisingGraph G).edist_le hxa.toWalk) hab)).trans (by norm_num)
      exact not_lt_of_ge (setEdist_le_of_mem (H := subgroupVerts F) (h := b) hbF hxb) hx_gt2
    have hbn_ne : b ≠ n := fun hEq ↦
      hb_not_F (hM₀.le_fittingSubgroup_of_isSolvable (hEq ▸ hnM₀))
    have hed_bn_eq1 : (normalisingGraph G).edist b n = 1 := le_antisymm hbn
      (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr
        fun h0 ↦ hbn_ne (SimpleGraph.edist_eq_zero_iff.mp h0)))
    have hadj_bn : (normalisingGraph G).Adj b n :=
      SimpleGraph.edist_eq_one_iff_adj.mp hed_bn_eq1
    have hb_norm_n : b.1 ∈ Subgroup.normalizer (Subgroup.zpowers n.1 : Set G) := by
      rcases ((normalisingGraph_adj G).mp hadj_bn).2 with hn_norm_b | hb_norm_n
      · have hinf_bot : Subgroup.zpowers b.1 ⊓ M₀ = ⊥ := by
          rw [Subgroup.eq_bot_iff_forall]
          intro z hz
          by_contra hz1
          have hz_eq : Subgroup.zpowers z = Subgroup.zpowers b.1 :=
            Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hz.1) <| by
              rw [Nat.card_zpowers, Nat.card_zpowers]
              have hd : orderOf z ∣ orderOf b.1 :=
                Nat.card_zpowers b.1 ▸ Subgroup.orderOf_dvd_natCard (Subgroup.zpowers b.1) hz.1
              have hne1 : orderOf z ≠ 1 := mt orderOf_eq_one_iff.mp hz1
              rw [(hb_ord.eq_one_or_self_of_dvd _ hd).resolve_left hne1]
          have hb_in_M₀ : b.1 ∈ M₀ := by
            have : b.1 ∈ Subgroup.zpowers z := hz_eq ▸ Subgroup.mem_zpowers b.1
            exact (Subgroup.zpowers_le.mpr hz.2) this
          exact hb_not_F (hM₀.le_fittingSubgroup_of_isSolvable hb_in_M₀)
        have hcomm_nb : n.1 * b.1 = b.1 * n.1 := by
          have h1 : n.1 * b.1 * n.1⁻¹ * b.1⁻¹ ∈ Subgroup.zpowers b.1 :=
            (Subgroup.zpowers b.1).mul_mem
              ((Subgroup.mem_normalizer_iff.mp (Subgroup.zpowers_le.mp hn_norm_b) b.1).mp
                (Subgroup.mem_zpowers b.1))
              ((Subgroup.zpowers b.1).inv_mem (Subgroup.mem_zpowers b.1))
          have h2 : n.1 * b.1 * n.1⁻¹ * b.1⁻¹ ∈ M₀ := by
            have hrew : n.1 * b.1 * n.1⁻¹ * b.1⁻¹ = n.1 * (b.1 * n.1⁻¹ * b.1⁻¹) := by group
            rw [hrew]
            exact M₀.mul_mem hnM₀ (hM₀.normal.conj_mem n.1⁻¹ (M₀.inv_mem hnM₀) b.1)
          have hbot : n.1 * b.1 * n.1⁻¹ * b.1⁻¹ = 1 :=
            Subgroup.mem_bot.mp (hinf_bot ▸ ⟨h1, h2⟩)
          calc n.1 * b.1 = (n.1 * b.1 * n.1⁻¹ * b.1⁻¹) * b.1 * n.1 := by group
            _ = b.1 * n.1 := by rw [hbot]; group
        exact Subgroup.centralizer_le_normalizer _
          (Subgroup.mem_centralizer_iff.mpr fun a ha ↦ by
            obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
            exact (Commute.zpow_left hcomm_nb k).eq)
      · exact Subgroup.zpowers_le.mp hb_norm_n
    let Nn : Subgroup G := Subgroup.normalizer (Subgroup.zpowers n.1 : Set G)
    have hF_le_Nn : F ≤ Nn := fun f hf ↦ Subgroup.centralizer_le_normalizer _
      (Subgroup.mem_centralizer_iff.mpr fun a ha ↦ by
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
        have hcomm : Commute n.1 f :=
          Subgroup.mem_centralizer_iff.mp (hF_eq_M₀ ▸ hf : f ∈ Subgroup.centralizer (M₀ : Set G))
            n.1 hnM₀
        exact (hcomm.zpow_left k).eq)
    have hF_lt_Nn : F < Nn := lt_of_le_of_ne hF_le_Nn fun hEq ↦ hb_not_F (hEq ▸ hb_norm_n)
    have hFH_conj_top : F ⊔ (MulAut.conj g • H) = ⊤ := by
      have hconj_F : MulAut.conj g • F = F := by
        ext z
        rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def, MulAut.conj_inv_apply]
        exact ⟨fun hz ↦ by
            have h1 := (Subgroup.instNormalFittingSubgroup (G := G)).conj_mem _ hz g
            simpa [mul_assoc] using h1,
          fun hz ↦ by
            have h1 := (Subgroup.instNormalFittingSubgroup (G := G)).conj_mem _ hz g⁻¹
            simpa [mul_assoc] using h1⟩
      calc F ⊔ (MulAut.conj g • H) = (MulAut.conj g • F) ⊔ (MulAut.conj g • H) := by rw [hconj_F]
        _ = MulAut.conj g • (F ⊔ H) := (Subgroup.smul_sup (MulAut.conj g) F H).symm
        _ = MulAut.conj g • ⊤ := by rw [hFH_top]
        _ = ⊤ := by ext z; simp
    have hHn_ne : H ⊓ Nn ≠ ⊥ := fun hbot ↦ hF_lt_Nn.ne <| by
      have hmod := sup_inf_assoc_of_le_subgroup (H := H) hF_le_Nn
      rw [hFH_top, top_inf_eq, hbot, sup_bot_eq] at hmod
      exact hmod.symm
    have hHgn_ne : (MulAut.conj g • H) ⊓ Nn ≠ ⊥ := fun hbot ↦ hF_lt_Nn.ne <| by
      have hmod := sup_inf_assoc_of_le_subgroup (H := MulAut.conj g • H) hF_le_Nn
      rw [hFH_conj_top, top_inf_eq, hbot, sup_bot_eq] at hmod
      exact hmod.symm
    obtain ⟨⟨w₁, hw₁_mem⟩, hw₁_ne'⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hHn_ne
    have hw₁_ne : w₁ ≠ 1 := fun h1 ↦ hw₁_ne' (Subtype.ext h1)
    obtain ⟨⟨w₂, hw₂_mem⟩, hw₂_ne'⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hHgn_ne
    have hw₂_ne : w₂ ≠ 1 := fun h1 ↦ hw₂_ne' (Subtype.ext h1)
    let Z_G : Subgroup G := (Subgroup.center T_G).map T_G.subtype
    have hZG_cyc : IsCyclic Z_G := isCyclic_of_surjective _
      (Subgroup.equivMapOfInjective (Subgroup.center T_G) T_G.subtype
        T_G.subtype_injective).surjective
    obtain ⟨u₀, hu₀⟩ := IsCyclic.exists_generator (α := Z_G)
    have hu₀_ne : u₀.1 ≠ 1 := fun h1 ↦ hZG_ne <| Subgroup.eq_bot_iff_forall _ |>.mpr fun z hz ↦ by
      obtain ⟨k, hk⟩ := hu₀ ⟨z, hz⟩
      change u₀ ^ k = ⟨z, hz⟩ at hk
      have hk' : u₀.1 ^ k = z := congrArg Subtype.val hk
      rw [← hk', h1, one_zpow]
    let u : NonTrivialElem G := ⟨u₀.1, hu₀_ne⟩
    have hzp_u : Subgroup.zpowers u.1 = Z_G := by
      apply le_antisymm (Subgroup.zpowers_le.mpr u₀.2)
      intro z hz
      obtain ⟨k, hk⟩ := hu₀ ⟨z, hz⟩
      exact Subgroup.mem_zpowers_iff.mpr ⟨k, congrArg Subtype.val hk⟩
    have hxu : (normalisingGraph G).edist x u ≤ 1 := by
      rw [SimpleGraph.edist_comm]
      exact normalisingGraph_edist_le_one_of_mem_normalizer (hzp_u ▸ mem_normalizer_centerMap hx_H)
    have huw₁ : (normalisingGraph G).edist u ⟨w₁, hw₁_ne⟩ ≤ 1 :=
      normalisingGraph_edist_le_one_of_mem_normalizer (hzp_u ▸ mem_normalizer_centerMap hw₁_mem.1)
    have hw₁n : (normalisingGraph G).edist ⟨w₁, hw₁_ne⟩ n ≤ 1 := by
      rw [SimpleGraph.edist_comm]
      exact normalisingGraph_edist_le_one_of_mem_normalizer hw₁_mem.2
    have hnw₂ : (normalisingGraph G).edist n ⟨w₂, hw₂_ne⟩ ≤ 1 :=
      normalisingGraph_edist_le_one_of_mem_normalizer hw₂_mem.2
    let ug : NonTrivialElem G := normalisingGraphConjIso g u
    have hw₂ug : (normalisingGraph G).edist ⟨w₂, hw₂_ne⟩ ug ≤ 1 := by
      rw [← (normalisingGraphConjIso g).apply_symm_apply ⟨w₂, hw₂_ne⟩,
        (normalisingGraphConjIso g).edist_eq, SimpleGraph.edist_comm]
      have hw₂_H : ((normalisingGraphConjIso g).symm ⟨w₂, hw₂_ne⟩).1 ∈ H := by
        have hm : w₂ ∈ MulAut.conj g • H := hw₂_mem.1
        rwa [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def,
          MulAut.conj_inv_apply] at hm
      exact normalisingGraph_edist_le_one_of_mem_normalizer
        (hzp_u ▸ mem_normalizer_centerMap hw₂_H)
    have hugxStar : (normalisingGraph G).edist ug xStar ≤ 1 := by
      rw [← (normalisingGraphConjIso g).apply_symm_apply xStar,
        (normalisingGraphConjIso g).edist_eq]
      have hxStar_H : ((normalisingGraphConjIso g).symm xStar).1 ∈ H := by
        have hm := hxStar_Hg
        rwa [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def,
          MulAut.conj_inv_apply] at hm
      exact normalisingGraph_edist_le_one_of_mem_normalizer
        (hzp_u ▸ mem_normalizer_centerMap hxStar_H)
    have htot : (normalisingGraph G).edist x xStar ≤ 6 := calc
      (normalisingGraph G).edist x xStar
          ≤ (normalisingGraph G).edist x u + (normalisingGraph G).edist u xStar :=
            (normalisingGraph G).edist_triangle
      _ ≤ (normalisingGraph G).edist x u + ((normalisingGraph G).edist u ⟨w₁, hw₁_ne⟩ +
            ((normalisingGraph G).edist ⟨w₁, hw₁_ne⟩ n +
              ((normalisingGraph G).edist n ⟨w₂, hw₂_ne⟩ +
                ((normalisingGraph G).edist ⟨w₂, hw₂_ne⟩ ug +
                  (normalisingGraph G).edist ug xStar)))) :=
            add_le_add le_rfl ((normalisingGraph G).edist_triangle.trans
              (add_le_add le_rfl ((normalisingGraph G).edist_triangle.trans
                (add_le_add le_rfl ((normalisingGraph G).edist_triangle.trans
                  (add_le_add le_rfl (normalisingGraph G).edist_triangle))))))
      _ ≤ 1 + (1 + (1 + (1 + (1 + 1)))) :=
            add_le_add hxu (add_le_add huw₁
              (add_le_add hw₁n (add_le_add hnw₂ (add_le_add hw₂ug hugxStar))))
      _ = 6 := rfl
    exact not_lt_of_ge htot hx_dist
  -- Obtain prime p₀ of M₀ and note t ≠ p₀
  obtain ⟨hM₀_comm, p₀, hp₀, hM₀_p, hM₀_exp⟩ :=
    hM₀.exists_prime_isPGroup_exponent_of_isSolvable
  have hM₀_elem : M₀.IsElemAbelian p₀ := Subgroup.isElemAbelian_iff.mpr ⟨hM₀_comm, hM₀_exp⟩
  have hp₀_dvd_F : p₀ ∣ Nat.card F := by
    have : Fact p₀.Prime := ⟨hp₀⟩
    obtain ⟨⟨m, hmM₀⟩, hm1'⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hM₀.ne_bot
    have hm1 : m ≠ 1 := fun h1 ↦ hm1' (Subtype.ext h1)
    have hm_ord : orderOf m = p₀ := orderOf_eq_prime (hM₀_exp m hmM₀) hm1
    exact hm_ord ▸ Subgroup.orderOf_dvd_natCard F (hM₀.le_fittingSubgroup_of_isSolvable hmM₀)
  have hpt₀ : t ≠ p₀ := fun hEq ↦ hclm4 (hEq ▸ hp₀_dvd_F)
  -- Claim (6): x and x* are not t-elements
  have hTG_g_p : IsPGroup t (MulAut.conj g • T_G : Subgroup G) :=
    hTG_p.map (MulAut.conj g).toMonoidHom
  have hTG_g_nc : ¬ IsCyclic (Subgroup.center (MulAut.conj g • T_G : Subgroup G)) := fun hcyc ↦ by
    let T_Gg : Subgroup G := MulAut.conj g • T_G
    let Z_Gg : Subgroup G := (Subgroup.center T_Gg).map T_Gg.subtype
    have : IsCyclic Z_Gg := isCyclic_of_surjective _
      (Subgroup.equivMapOfInjective (Subgroup.center T_Gg) T_Gg.subtype
        T_Gg.subtype_injective).surjective
    let Z_G : Subgroup G := (Subgroup.center T_G).map T_G.subtype
    have hZG_eq : Z_G.map (MulAut.conj g).toMonoidHom = Z_Gg :=
      (center_conj_smul_eq g T_G).symm
    have : IsCyclic Z_G := isCyclic_of_surjective _
      ((Subgroup.equivMapOfInjective Z_G (MulAut.conj g).toMonoidHom
        (MulAut.conj g).injective).trans (MulEquiv.subgroupCongr hZG_eq)).symm.surjective
    exact hclm5 (isCyclic_of_surjective _
      (Subgroup.equivMapOfInjective (Subgroup.center T_G) T_G.subtype
        T_G.subtype_injective).symm.surjective)
  have hx_not_t : ¬ IsPGroup t (Subgroup.zpowers x.1) :=
    not_isPGroup_of_mem_normalizer hM₀ hp₀ ht hpt₀ hM₀_elem hTG_p hclm4 hF_eq_M₀ hclm5 hx_H
      hx_gt2 hM₀.le_fittingSubgroup_of_isSolvable
  have hxStar_not_t : ¬ IsPGroup t (Subgroup.zpowers xStar.1) :=
    not_isPGroup_of_mem_normalizer hM₀ hp₀ ht hpt₀ hM₀_elem hTG_g_p hclm4 hF_eq_M₀ hTG_g_nc
      ((mem_normalizer_conj_smul_iff g T_G xStar.1).mpr hxStar_Hg)
      hxStar_gt2 hM₀.le_fittingSubgroup_of_isSolvable
  -- Claim (7) and final contradiction
  obtain ⟨r, hr, hrt, hr_dvd_x⟩ := exists_prime_dvd_not_eq_of_not_isPGroup ht hx_not_t
  obtain ⟨rStar, hrStar, hrStar_t, hrStar_dvd_x⟩ :=
    exists_prime_dvd_not_eq_of_not_isPGroup ht hxStar_not_t
  let y : NonTrivialElem G := ⟨x.1 ^ (orderOf x.1 / r), fun h1 ↦ by
    have hord : orderOf (x.1 ^ (orderOf x.1 / r)) = r := by
      rw [orderOf_pow x.1, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hr_dvd_x),
        Nat.div_div_self hr_dvd_x (orderOf_pos x.1).ne']
    exact hr.ne_one (by rw [← hord, h1, orderOf_one])⟩
  have hy_ord : orderOf y.1 = r := by
    rw [orderOf_pow x.1, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hr_dvd_x),
      Nat.div_div_self hr_dvd_x (orderOf_pos x.1).ne']
  have hy_mem : y.1 ∈ Subgroup.zpowers x.1 := Subgroup.pow_mem _ (Subgroup.mem_zpowers x.1) _
  let yStar : NonTrivialElem G := ⟨xStar.1 ^ (orderOf xStar.1 / rStar), fun h1 ↦ by
    have hord : orderOf (xStar.1 ^ (orderOf xStar.1 / rStar)) = rStar := by
      rw [orderOf_pow xStar.1, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hrStar_dvd_x),
        Nat.div_div_self hrStar_dvd_x (orderOf_pos xStar.1).ne']
    exact hrStar.ne_one (by rw [← hord, h1, orderOf_one])⟩
  have hyStar_ord : orderOf yStar.1 = rStar := by
    rw [orderOf_pow xStar.1, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hrStar_dvd_x),
      Nat.div_div_self hrStar_dvd_x (orderOf_pos xStar.1).ne']
  have hyStar_mem : yStar.1 ∈ Subgroup.zpowers xStar.1 :=
    Subgroup.pow_mem _ (Subgroup.mem_zpowers xStar.1) _
  have hpr : r ≠ p₀ :=
    fun hEq ↦ hp₀.ne_one (Nat.eq_one_of_dvd_coprimes hx_cop (hEq ▸ hr_dvd_x) hp₀_dvd_F)
  have hprStar : rStar ≠ p₀ :=
    fun hEq ↦ hp₀.ne_one (Nat.eq_one_of_dvd_coprimes hxStar_cop (hEq ▸ hrStar_dvd_x) hp₀_dvd_F)
  have hy_F_cop : Nat.Coprime (orderOf y.1) (Nat.card F) :=
    hx_cop.coprime_dvd_left (hy_ord ▸ hr_dvd_x)
  have hyStar_F_cop : Nat.Coprime (orderOf yStar.1) (Nat.card F) :=
    hxStar_cop.coprime_dvd_left (hyStar_ord ▸ hrStar_dvd_x)
  have hy_norm_TG : y.1 ∈ Subgroup.normalizer (T_G : Set G) := (Subgroup.zpowers_le.mpr hx_H) hy_mem
  have hyStar_norm_TGg :
      yStar.1 ∈ Subgroup.normalizer ((MulAut.conj g • T_G : Subgroup G) : Set G) :=
    (Subgroup.zpowers_le.mpr
      ((mem_normalizer_conj_smul_iff g T_G xStar.1).mpr hxStar_Hg)) hyStar_mem
  have : M₀.Normal := hM₀.normal
  have hclm7_y := center_le_centralizer_of_prime_order hp₀ ht hr hpt₀ hpr hrt.symm hM₀_elem
    hTG_p hclm4 hF_eq_M₀ hy_ord hy_norm_TG hy_F_cop (hclm2_x y hy_mem (hy_ord ▸ hr))
  have hclm7_yStar := center_le_centralizer_of_prime_order hp₀ ht hrStar hpt₀ hprStar
    hrStar_t.symm hM₀_elem hTG_g_p hclm4 hF_eq_M₀ hyStar_ord hyStar_norm_TGg hyStar_F_cop
    (hclm2_xStar yStar hyStar_mem (hyStar_ord ▸ hrStar))
  let Z_G : Subgroup G := (Subgroup.center T_G).map T_G.subtype
  have hZG_p : IsPGroup t Z_G := (hTG_p.to_subgroup (Subgroup.center T_G)).map T_G.subtype
  have : IsMulCommutative Z_G := ⟨⟨fun a b ↦ by
    rcases Subgroup.mem_map.mp a.2 with ⟨a', ha', haEq⟩
    rcases Subgroup.mem_map.mp b.2 with ⟨b', _, hbEq⟩
    apply Subtype.ext; change a.1 * b.1 = b.1 * a.1; rw [← haEq, ← hbEq]
    exact (congrArg Subtype.val (Subgroup.mem_center_iff.mp ha' b')).symm⟩⟩
  have hZG_nc : ¬ IsCyclic Z_G := fun _ ↦ hclm5 (isCyclic_of_surjective _
    (Subgroup.equivMapOfInjective (Subgroup.center T_G) T_G.subtype
      T_G.subtype_injective).symm.surjective)
  have hZG_faith : Z_G ⊓ Subgroup.centralizer (M₀ : Set G) = ⊥ := by
    rw [← hF_eq_M₀]
    obtain ⟨k, hk⟩ := hZG_p.exists_card_eq
    exact Subgroup.eq_bot_of_card_eq _ (Nat.eq_one_of_dvd_coprimes
      ((ht.coprime_iff_not_dvd.mpr hclm4).pow_left k)
      (hk ▸ Subgroup.card_dvd_of_le inf_le_left) (Subgroup.card_dvd_of_le inf_le_right))
  obtain ⟨u, huZG, hu1, m, hmM₀, hm1, hcomm_um⟩ :=
    exists_mem_centralizer_ne_one_of_not_isCyclic_abelian hp₀ ht hpt₀.symm hM₀_elem hM₀.ne_bot
      hZG_p hZG_nc hZG_faith
  have hcomm_gm : g * m = m * g :=
    (Subgroup.mem_centralizer_iff.mp (hF_eq_M₀ ▸ hgF : g ∈ Subgroup.centralizer (M₀ : Set G))
      m hmM₀).symm
  have hgu_ne : g * u * g⁻¹ ≠ 1 := fun h1 ↦ hu1 <| by
    calc u = g⁻¹ * (g * u * g⁻¹) * g := by group
      _ = 1 := by rw [h1]; group
  have hgu_mem : g * u * g⁻¹ ∈ (Subgroup.center (MulAut.conj g • T_G : Subgroup G)).map
      (MulAut.conj g • T_G).subtype := by
    rw [center_conj_smul_eq, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def,
      MulAut.conj_inv_apply]
    change g⁻¹ * (g * u * g⁻¹) * g ∈ Z_G
    rw [show g⁻¹ * (g * u * g⁻¹) * g = u by group]
    exact huZG
  have hcomm_yu : Commute y.1 u :=
    Subgroup.mem_centralizer_iff.mp (hclm7_y huZG) y.1 (Set.mem_singleton y.1)
  have hcomm_ystargu : Commute yStar.1 (g * u * g⁻¹) :=
    Subgroup.mem_centralizer_iff.mp (hclm7_yStar hgu_mem) yStar.1 (Set.mem_singleton yStar.1)
  have hcomm_mgu : Commute m (g * u * g⁻¹) := by
    have hcomm_ginv_m : g⁻¹ * m = m * g⁻¹ := by
      calc g⁻¹ * m = g⁻¹ * (m * g) * g⁻¹ := by group
        _ = g⁻¹ * (g * m) * g⁻¹ := by rw [← hcomm_gm]
        _ = m * g⁻¹ := by group
    change m * (g * u * g⁻¹) = (g * u * g⁻¹) * m
    calc m * (g * u * g⁻¹) = (m * g) * u * g⁻¹ := by group
      _ = g * (m * u) * g⁻¹ := by rw [← hcomm_gm]; group
      _ = g * u * (m * g⁻¹) := by rw [hcomm_um.symm.eq]; group
      _ = g * u * (g⁻¹ * m) := by rw [← hcomm_ginv_m]
      _ = (g * u * g⁻¹) * m := by group
  have hed1 : (normalisingGraph G).edist x y ≤ 1 :=
    normalisingGraph_edist_le_one_of_mem_zpowers hy_mem
  have hed2 : (normalisingGraph G).edist y ⟨u, hu1⟩ ≤ 1 :=
    normalisingGraph_edist_le_one_of_commute hcomm_yu
  have hed3 : (normalisingGraph G).edist ⟨u, hu1⟩ ⟨m, hm1⟩ ≤ 1 :=
    normalisingGraph_edist_le_one_of_commute hcomm_um
  have hed4 : (normalisingGraph G).edist ⟨m, hm1⟩ ⟨g * u * g⁻¹, hgu_ne⟩ ≤ 1 :=
    normalisingGraph_edist_le_one_of_commute hcomm_mgu
  have hed5 : (normalisingGraph G).edist ⟨g * u * g⁻¹, hgu_ne⟩ yStar ≤ 1 :=
    normalisingGraph_edist_le_one_of_commute hcomm_ystargu.symm
  have hed6 : (normalisingGraph G).edist yStar xStar ≤ 1 := by
    rw [SimpleGraph.edist_comm]; exact normalisingGraph_edist_le_one_of_mem_zpowers hyStar_mem
  have htot : (normalisingGraph G).edist x xStar ≤ 6 := calc
    (normalisingGraph G).edist x xStar
        ≤ (normalisingGraph G).edist x y + (normalisingGraph G).edist y xStar :=
          (normalisingGraph G).edist_triangle
    _ ≤ (normalisingGraph G).edist x y + ((normalisingGraph G).edist y ⟨u, hu1⟩ +
          ((normalisingGraph G).edist ⟨u, hu1⟩ ⟨m, hm1⟩ +
            ((normalisingGraph G).edist ⟨m, hm1⟩ ⟨g * u * g⁻¹, hgu_ne⟩ +
              ((normalisingGraph G).edist ⟨g * u * g⁻¹, hgu_ne⟩ yStar +
                (normalisingGraph G).edist yStar xStar)))) :=
          add_le_add le_rfl ((normalisingGraph G).edist_triangle.trans
            (add_le_add le_rfl ((normalisingGraph G).edist_triangle.trans
              (add_le_add le_rfl ((normalisingGraph G).edist_triangle.trans
                (add_le_add le_rfl (normalisingGraph G).edist_triangle))))))
    _ ≤ 1 + (1 + (1 + (1 + (1 + 1)))) :=
          add_le_add hed1 (add_le_add hed2
            (add_le_add hed3 (add_le_add hed4 (add_le_add hed5 hed6))))
    _ = 6 := rfl
  exact not_lt_of_ge htot hx_dist

/-! ### 2. Public Diameter and Connectivity Bounds -/

/-- If a finite soluble group $G$ is not a Frobenius group, then the extended diameter of its
normalising graph $\Gamma(G)$ is at most $6$. -/
theorem normalisingGraph_ediam_le_six_of_not_frobenius {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] (hfrob : ¬ ∃ C : Subgroup G, TauCeti.IsFrobeniusComplement C) :
    (normalisingGraph G).ediam ≤ 6 := by
  refine SimpleGraph.ediam_le_of_edist_le fun x xStar ↦ ?_
  by_cases hsub : Subsingleton G
  · exact (x.2 (Subsingleton.elim x.1 1)).elim
  · have : Nontrivial G := not_subsingleton_iff_nontrivial.mp hsub
    by_cases hF_top : Subgroup.fittingSubgroup G = ⊤
    · have : Group.IsNilpotent G := Subgroup.fittingSubgroup_eq_top_iff.mp hF_top
      have hdiam2 := (normalisingGraph_diam_le_two_of_isNilpotent (G := G)).2
      have hed2 : (normalisingGraph G).ediam ≤ 2 := by
        have hne : (normalisingGraph G).ediam ≠ ⊤ :=
          (SimpleGraph.connected_iff_ediam_ne_top).mp
            (normalisingGraph_diam_le_two_of_isNilpotent (G := G)).1
        calc (normalisingGraph G).ediam = ((normalisingGraph G).diam : ℕ∞) :=
              (ENat.natCast_toNat hne).symm
          _ ≤ 2 := by exact_mod_cast hdiam2
      exact (SimpleGraph.edist_le_ediam.trans hed2).trans (by decide)
    · by_contra hgt
      exact exists_gt_six_normalisingGraph_contradiction hfrob hF_top ⟨x, xStar, not_le.mp hgt⟩

/-- If a finite soluble group $G$ is not a Frobenius group, then its normalising graph $\Gamma(G)$
is preconnected. -/
theorem normalisingGraph_preconnected_of_not_frobenius {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] (hfrob : ¬ ∃ C : Subgroup G, TauCeti.IsFrobeniusComplement C) :
    (normalisingGraph G).Preconnected :=
  SimpleGraph.preconnected_of_ediam_ne_top
    (ne_top_of_le_ne_top (by decide) (normalisingGraph_ediam_le_six_of_not_frobenius hfrob))

/-- If a finite soluble group $G$ is not a Frobenius group, then the diameter of its normalising
graph $\Gamma(G)$ is at most $6$. -/
theorem normalisingGraph_diam_le_six_of_not_frobenius {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] (hfrob : ¬ ∃ C : Subgroup G, TauCeti.IsFrobeniusComplement C) :
    (normalisingGraph G).diam ≤ 6 :=
  ENat.toNat_le_of_le_natCast (normalisingGraph_ediam_le_six_of_not_frobenius hfrob)

/-- If a non-trivial finite soluble group $G$ is not a Frobenius group, then its normalising graph
$\Gamma(G)$ is connected (and has diameter at most $6$). -/
theorem normalisingGraph_connected_of_not_frobenius {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] [Nontrivial G]
    (hfrob : ¬ ∃ C : Subgroup G, TauCeti.IsFrobeniusComplement C) :
    (normalisingGraph G).Connected :=
  have : Nonempty (NonTrivialElem G) := let ⟨x, hx⟩ := exists_ne (1 : G); ⟨⟨x, hx⟩⟩
  SimpleGraph.connected_of_ediam_ne_top
    (ne_top_of_le_ne_top (by decide) (normalisingGraph_ediam_le_six_of_not_frobenius hfrob))

end Papers.arxiv_2411_19837
