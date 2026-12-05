module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damian Głodkowski, Piotr Koszmider,
   "Products of C*-algebras that do not embed into the Calkin algebra", arXiv:2412.11191,
   https://arxiv.org/abs/2412.11191, DOI: https://doi.org/10.4064/fm250516-22-9. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11191.CohenDecision
public import PaperLib.SetTheory.IteratedProperForcing.SolovayTennenbaum.ModelCombinatorics

/-!
# Countable Chain Condition, Cardinal Preservation, and Involution Families under CH

This module establishes the countable chain condition and internal Schröder–Bernstein theorem
for Cohen forcing $\mathbb{P} = \mathrm{Fn}(\omega_2^M, 2)$ from Section 2.5 ("The Cohen model")
of Damian Głodkowski and Piotr Koszmider, *Products of C*-algebras that do not embed into the
Calkin algebra* (`arXiv:2412.11191`), under standard Lean axioms:

1. **Countable chain condition (`hasModelCCC_cohen`)**:
   $\mathbb{P} = \mathrm{Fn}(\omega_2^M, 2)$ satisfies `M.HasModelCCC` inside any transitive
   $\mathrm{ZFC}$-model class `M`, proved via the internal $\Delta$-system lemma on $(\omega_1)^M$
   (`ZFClass.IsZFCModel.deltaSystem_modelOmegaOne`) and finite-domain pigeonhole.
2. **Internal Schröder–Bernstein (`exists_isZFBijection_of_injections`)**:
   constructs an internal bijection inside `M` from two internal injections `A → B` and `B → A`.
-/

public section

open FirstOrder FirstOrder.Language Set ZFClass
open scoped Cardinal Ordinal

namespace Papers.arxiv_2412_11191

/-! ### 1. Internal `M`-Membership and Countable Chain Condition of Cohen Forcing -/

section CohenCCC

universe u

private lemma exists_cohenCond_of_isModelFinite {M : ZFClass.{u}} (hZF : M.IsZFModel)
    {z : ZFSet.{u}} (hsub : z ⊆ M.modelOmegaTwo.toZFSet.prod ({∅, {∅}} : ZFSet.{u}))
    (hpf : ZFSet.IsZFPartialFunc z) (hfin : M.IsModelFinite z) :
    ∃ p : CohenCond (OmegaTwoIdx M), p.toZFSet = z := by
  classical
  obtain ⟨_, hlt⟩ := hZF.isModelFinite_iff_card_lt_aleph0.mp hfin
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp hlt
  clear hlt
  induction n generalizing z with
  | zero =>
    have hz0 : z = ∅ := ZFSet.ext fun w ↦
      ⟨fun hw ↦ by
        have h1 : (1 : Cardinal.{u}) ≤ z.card := by
          have hc := ZFSet.card_le_of_subset (x := {w}) (fun u hu ↦ ZFSet.mem_singleton.mp hu ▸ hw)
          rwa [show ({w} : ZFSet.{u}) = insert w ∅ from rfl,
            ZFSet.card_insert_of_notMem (ZFSet.notMem_empty w), ZFSet.card_empty, zero_add] at hc
        rw [hn, Nat.cast_zero] at h1
        exact (not_le_of_gt zero_lt_one h1).elim, fun hw ↦ (ZFSet.notMem_empty w hw).elim⟩
    exact ⟨CohenCond.empty, by rw [hz0, CohenCond.toZFSet_empty]⟩
  | succ n ih =>
    have hne : ∃ w, w ∈ z := by
      by_contra h
      have hz0 : z = ∅ := ZFSet.ext fun w ↦
        ⟨fun hw ↦ (h ⟨w, hw⟩).elim, fun hw ↦ (ZFSet.notMem_empty w hw).elim⟩
      rw [hz0, ZFSet.card_empty] at hn
      exact Nat.succ_ne_zero n (Nat.cast_injective (R := Cardinal.{u}) hn.symm)
    obtain ⟨w, hwz⟩ := hne
    obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp (hsub hwz)
    have hbBool : ∃ bit : Bool, b = boolToZF bit := by
      rcases ZFSet.mem_insert_iff.mp hb with rfl | hb1
      · exact ⟨false, rfl⟩
      · exact ⟨true, ZFSet.mem_singleton.mp hb1⟩
    obtain ⟨bit, rfl⟩ := hbBool
    let z' := z \ {ZFSet.pair a (boolToZF bit)}
    have hz'sub : z' ⊆ z := fun u hu ↦ (ZFSet.mem_sdiff.mp hu).1
    have hwz' : ZFSet.pair a (boolToZF bit) ∉ z' := fun h ↦
      (ZFSet.mem_sdiff.mp h).2 (ZFSet.mem_singleton.mpr rfl)
    have hzz' : insert (ZFSet.pair a (boolToZF bit)) z' = z := ZFSet.ext fun u ↦ by
      simp only [ZFSet.mem_insert_iff, z', ZFSet.mem_sdiff, ZFSet.mem_singleton]
      exact ⟨fun h ↦ h.elim (· ▸ hwz) And.left, fun hu ↦ (em (u = _)).imp id (⟨hu, ·⟩)⟩
    have hz'card : z'.card = (n : Cardinal.{u}) := by
      have h1 : z'.card + 1 = ((n + 1 : ℕ) : Cardinal.{u}) := by
        rw [← ZFSet.card_insert_of_notMem hwz', hzz', hn]
      have hlt' : z'.card < ℵ₀ := (le_self_add.trans_eq h1).trans_lt Cardinal.natCast_lt_aleph0
      obtain ⟨k, hk⟩ := Cardinal.lt_aleph0.mp hlt'
      rw [hk, ← Nat.cast_add_one] at h1
      exact hk.trans (congrArg Nat.cast (Nat.succ.inj (Nat.cast_injective h1)))
    have hz'M : z' ∈ M := hZF.isRudimentaryClosed.sdiff_mem hfin.1
      (hZF.isRudimentaryClosed.singleton_mem (hZF.isTransitiveClass.mem_of_mem hfin.1 hwz))
    have hz'fin : M.IsModelFinite z' := hZF.isModelFinite_iff_card_lt_aleph0.mpr
      ⟨hz'M, hz'card ▸ Cardinal.natCast_lt_aleph0⟩
    obtain ⟨p', hp'Eq⟩ := ih (hz'sub.trans hsub)
      ⟨fun u hu ↦ hpf.1 u (hz'sub hu),
       fun x y₁ y₂ h1 h2 ↦ hpf.2 x y₁ y₂ (hz'sub h1) (hz'sub h2)⟩ hz'fin hz'M hz'card
    let α : OmegaTwoIdx M := ⟨a, ha⟩
    have hαNotDom : α ∉ p'.dom := by
      intro hdom
      obtain ⟨bit', hmem'⟩ := CohenCond.mem_dom_iff.mp hdom
      have hmemZ' : ZFSet.pair a (boolToZF bit') ∈ z' :=
        hp'Eq ▸ CohenCond.mem_toZFSet_iff.mpr ⟨(α, bit'), hmem', rfl⟩
      have hbitEq : bit' = bit := boolToZF_injective
        (hpf.2 a (boolToZF bit') (boolToZF bit) (hz'sub hmemZ') hwz)
      exact hwz' (hbitEq ▸ hmemZ')
    let p : CohenCond (OmegaTwoIdx M) :=
      { graph := insert (α, bit) p'.graph
        singleVal := by
          intro x hx y hy hxy
          rcases Finset.mem_insert.mp hx with rfl | hx' <;>
          rcases Finset.mem_insert.mp hy with rfl | hy'
          · rfl
          · exact (hαNotDom (CohenCond.mem_dom_iff.mpr ⟨y.2, by
              rw [show α = y.1 from hxy]; exact hy'⟩)).elim
          · exact (hαNotDom (CohenCond.mem_dom_iff.mpr ⟨x.2, by
              rw [show α = x.1 from hxy.symm]; exact hx'⟩)).elim
          · exact p'.singleVal x hx' y hy' hxy }
    refine ⟨p, ZFSet.ext fun u ↦ ?_⟩
    rw [CohenCond.mem_toZFSet_iff, ← hzz', ZFSet.mem_insert_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact .inl rfl
      · exact .inr (hp'Eq ▸ CohenCond.mem_toZFSet_iff.mpr ⟨x, hx', rfl⟩)
    · rintro (rfl | hu)
      · exact ⟨(α, bit), Finset.mem_insert_self _ _, rfl⟩
      · obtain ⟨x, hx', rfl⟩ := CohenCond.mem_toZFSet_iff.mp (hp'Eq.symm ▸ hu)
        exact ⟨x, Finset.mem_insert_of_mem hx', rfl⟩

/-- `cohenPSet M` and `cohenLeSet M` belong to any transitive `ZF`-model class `M` containing
`(ω₂)^M`. -/
theorem cohenPSet_mem_and_cohenLeSet_mem {M : ZFClass.{u}} (hZF : M.IsZFModel)
    (hΩ₂ : M.modelOmegaTwo.toZFSet ∈ M) :
    cohenPSet M ∈ M ∧ cohenLeSet M ∈ M := by
  let htr := hZF.isTransitiveClass
  let hrud := hZF.isRudimentaryClosed
  let hcomp := hZF.satisfiesComprehension
  have hωM : Ordinal.omega0.toZFSet ∈ M := hZF.stOmg0_toZFSet_mem
  let two : ZFSet.{u} := {∅, {∅}}
  have htwoM : two ∈ M := hrud.upair_mem hrud.empty_mem (hrud.singleton_mem hrud.empty_mem)
  let domProd := M.modelOmegaTwo.toZFSet.prod two
  have hdomProdM : domProd ∈ M := hrud.prod_mem hΩ₂ htwoM
  let PSub := M.powersetIn domProd
  have hPSubM : PSub ∈ M := hZF.powersetIn_mem hdomProdM
  have hPEq : cohenPSet M = PSub.sep (fun z ↦ ZFSet.IsZFPartialFunc z ∧ M.IsModelFinite z) := by
    ext z
    rw [mem_cohenPSet_iff hZF hΩ₂, ZFSet.mem_sep, mem_powersetIn_iff]
    constructor
    · rintro ⟨p, rfl⟩
      have hfin : M.IsModelFinite p.toZFSet := by
        refine hZF.isModelFinite_iff_card_lt_aleph0.mpr ⟨p.toZFSet_mem hZF hΩ₂, ?_⟩
        apply Cardinal.lift_lt.{u, u + 1}.mp
        rw [← ZFSet.cardinalMk_coe_sort, Cardinal.lift_aleph0]
        have hsurj : Function.Surjective
            (fun x : p.graph ↦ (⟨ZFSet.pair x.1.1.1 (boolToZF x.1.2),
              CohenCond.mem_toZFSet_iff.mpr ⟨x.1, x.2, rfl⟩⟩ : ↥p.toZFSet)) := by
          rintro ⟨u, hu⟩
          obtain ⟨x, hx, rfl⟩ := CohenCond.mem_toZFSet_iff.mp hu
          exact ⟨⟨x, hx⟩, rfl⟩
        exact (Cardinal.mk_le_of_surjective hsurj).trans_lt Cardinal.mk_lt_aleph0
      refine ⟨⟨fun u hu ↦ ?_, p.toZFSet_mem hZF hΩ₂⟩, p.toZFSet_isZFPartialFunc, hfin⟩
      obtain ⟨x, _, rfl⟩ := CohenCond.mem_toZFSet_iff.mp hu
      exact ZFSet.pair_mem_prod.mpr ⟨x.1.2, boolToZF_mem_twoSet x.2⟩
    · rintro ⟨⟨hsub, _⟩, hpf, hfin⟩
      obtain ⟨p, rfl⟩ := exists_cohenCond_of_isModelFinite hZF hsub hpf hfin
      exact ⟨p, rfl⟩
  have hPM : cohenPSet M ∈ M := by
    rw [hPEq]
    exact ((isDef_isPartialFunc htr).and (isDef_isModelFinite htr hωM)).sep_mem
      htr hcomp hPSubM
  have hLeEq : cohenLeSet M = ((cohenPSet M).prod (cohenPSet M)).sep
      (fun z ↦ ∃ q p : M, z = ZFSet.pair q.1 p.1 ∧ p.1 ⊆ q.1) := by
    ext z
    rw [ZFSet.mem_sep]
    constructor
    · intro hz
      obtain ⟨q₀, p₀, hEq, hqp⟩ := (mem_cohenLeSet_iff hZF hΩ₂).mp hz
      have hqP := (mem_cohenPSet_iff hZF hΩ₂).mpr ⟨q₀, rfl⟩
      have hpP := (mem_cohenPSet_iff hZF hΩ₂).mpr ⟨p₀, rfl⟩
      exact ⟨hEq ▸ ZFSet.pair_mem_prod.mpr ⟨hqP, hpP⟩, ⟨q₀.toZFSet, htr.mem_of_mem hPM hqP⟩,
        ⟨p₀.toZFSet, htr.mem_of_mem hPM hpP⟩, hEq, CohenCond.toZFSet_le_iff.mp hqp⟩
    · rintro ⟨hprod, q, p, hEq, hsub⟩
      obtain ⟨hqP, hpP⟩ := ZFSet.pair_mem_prod.mp (hEq ▸ hprod)
      obtain ⟨q₀, hq₀⟩ := (mem_cohenPSet_iff hZF hΩ₂).mp hqP
      obtain ⟨p₀, hp₀⟩ := (mem_cohenPSet_iff hZF hΩ₂).mp hpP
      rw [hEq]
      exact (pair_mem_cohenLeSet_iff hZF hΩ₂).mpr ⟨q₀, p₀, hq₀, hp₀,
        CohenCond.toZFSet_le_iff.mpr (hq₀ ▸ hp₀ ▸ hsub)⟩
  have hLeM : cohenLeSet M ∈ M := by
    rw [hLeEq]
    exact (StDef.ex (StDef.ex (((isDef_isPair htr).relabel ![1, 0, 2]).and
      ((isDef_sub htr).relabel ![0, 1])))).sep_mem htr hcomp (hrud.prod_mem hPM hPM)
  exact ⟨hPM, hLeM⟩

/-- **Countable Chain Condition for Cohen forcing**: $\mathbb{P} = \mathrm{Fn}(\omega_2^M, 2)$
satisfies `M.HasModelCCC` inside any transitive $\mathrm{ZFC}$-model class `M`. -/
theorem hasModelCCC_cohen {M : ZFClass.{u}} (hM : M.IsZFCModel) :
    M.HasModelCCC (cohenPSet M) (cohenLeSet M) ∅ := by
  classical
  let hZF := hM.isZFModel
  let htr := hZF.isTransitiveClass
  let hrud := hZF.isRudimentaryClosed
  let hcomp := hZF.satisfiesComprehension
  have hωM : Ordinal.omega0.toZFSet ∈ M := hZF.stOmg0_toZFSet_mem
  have hω1Spec := hZF.modelOmegaOne_spec
  have hω1Card : M.IsInnerModelCardinal M.modelOmegaOne := hω1Spec.2.1
  have hω1M : M.modelOmegaOne.toZFSet ∈ M := hω1Card.1
  have hω1Reg : M.IsInnerModelRegularCardinal M.modelOmegaOne :=
    hM.stInnerModelRegCardinal_modelOmegaOneCard
  have hω2M : M.modelOmegaTwo.toZFSet ∈ M :=
    (hZF.stInnrModelOrdSucc_spc hω1M).2.1.1
  obtain ⟨hPM, hLeM⟩ := cohenPSet_mem_and_cohenLeSet_mem hZF hω2M
  refine ⟨isZFForcingPoset_cohen hZF hω2M, hPM, hLeM, hrud.empty_mem, hω1Card,
    fun A hAM hAP hAC ↦ ?_⟩
  by_contra hNoInj
  obtain ⟨θ, hθM, enum, henumM, henum⟩ := hM.exists_wellOrder hAM
  have hω1_le_θ : M.modelOmegaOne ≤ θ := by
    by_contra hlt
    push Not at hlt
    exact hNoInj ⟨θ, hlt, ZFSet.funcInv A θ.toZFSet enum,
      hZF.funcInv_mem hθM hAM henumM,
      ⟨(ZFSet.isZFBijection_funcInv henum).1, (ZFSet.isZFBijection_funcInv henum).2.1⟩⟩
  have hω1Subθ : M.modelOmegaOne.toZFSet ⊆ θ.toZFSet := fun z hz ↦ by
    obtain ⟨ξ, hξ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hξ.trans_le hω1_le_θ)
  let PΩ₂ := M.powersetIn M.modelOmegaTwo.toZFSet
  have hPΩ₂M : PΩ₂ ∈ M := hZF.powersetIn_mem hω2M
  let F := (M.modelOmegaOne.toZFSet.prod PΩ₂).sep fun z ↦
    ∃ α p d : M, α.1 ∈ M.modelOmegaOne.toZFSet ∧ ZFSet.pair α.1 p.1 ∈ enum ∧
      d.1 = p.1.dom ∧ z = ZFSet.pair α.1 d.1
  have hFM : F ∈ M :=
    (StDef.congr (fun xs ↦ by simp only [Function.comp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]) <|
      StDef.ex (StDef.ex (StDef.ex <|
        (StDef.of_mem_const 2 ⟨_, hω1M⟩).and <|
        (stDef_pairMem_const htr ⟨enum, henumM⟩ 2 1).and <|
        ((isDef_isDom htr).relabel ![1, 0]).and <|
        ((isDef_isPair htr).relabel ![2, 0, 3])))).sep_mem
      htr hcomp (hrud.prod_mem hω1M hPΩ₂M)
  have hFIff : ∀ α s, ZFSet.pair α s ∈ F ↔
      α ∈ M.modelOmegaOne.toZFSet ∧ ∃ p, ZFSet.pair α p ∈ enum ∧ s = p.dom := fun α s ↦ by
    simp only [F, ZFSet.mem_sep, ZFSet.pair_mem_prod]
    constructor
    · rintro ⟨_, _, p, d, hα, hαp, hdEq, hEq⟩
      obtain ⟨h1, h2⟩ := ZFSet.pair_injective hEq
      subst h1 h2
      exact ⟨hα, p.1, hαp, hdEq⟩
    · rintro ⟨hα, p, hαp, rfl⟩
      have hpA := (ZFSet.pair_mem_prod.mp (henum.1.1 hαp)).2
      have hpM := htr.mem_of_mem hAM hpA
      have hdSub : p.dom ⊆ M.modelOmegaTwo.toZFSet := fun u hu ↦ by
        obtain ⟨v, huv⟩ := ZFSet.mem_dom_iff.mp hu
        obtain ⟨q, hqEq⟩ := (mem_cohenPSet_iff hZF hω2M).mp (hAP hpA)
        rw [hqEq] at huv
        obtain ⟨x, _, hpair⟩ := CohenCond.mem_toZFSet_iff.mp huv
        exact (ZFSet.pair_injective hpair).1 ▸ x.1.2
      exact ⟨⟨hα, mem_powersetIn_iff.mpr ⟨hdSub, hZF.stDmMem hpM⟩⟩,
        ⟨α, htr.mem_of_mem hω1M hα⟩, ⟨p, hpM⟩, ⟨p.dom, hZF.stDmMem hpM⟩, hα, hαp, rfl, rfl⟩
  have hFPF : ZFSet.IsPartialFunc F := by
    refine ⟨fun z hz ↦ ?_, fun α s₁ s₂ h1 h2 ↦ ?_⟩
    · obtain ⟨a, _, b, _, rfl⟩ := ZFSet.mem_prod.mp (ZFSet.mem_sep.mp hz).1
      exact ⟨a, b, rfl⟩
    · obtain ⟨hα, p₁, hp₁, rfl⟩ := (hFIff α s₁).mp h1
      obtain ⟨_, p₂, hp₂, rfl⟩ := (hFIff α s₂).mp h2
      rw [(henum.1.2 α (hω1Subθ hα)).unique hp₁ hp₂]
  have hFdom : F.dom = M.modelOmegaOne.toZFSet := by
    ext α
    rw [ZFSet.mem_dom_iff]
    refine ⟨fun ⟨s, hs⟩ ↦ ((hFIff α s).mp hs).1, fun hα ↦ ?_⟩
    obtain ⟨p, hαp, _⟩ := henum.1.2 α (hω1Subθ hα)
    exact ⟨p.dom, (hFIff α p.dom).mpr ⟨hα, p, hαp, rfl⟩⟩
  have hFin : ∀ α s, ZFSet.pair α s ∈ F → M.IsModelFinite s := by
    intro α s hαs
    obtain ⟨_, p, hαp, rfl⟩ := (hFIff α s).mp hαs
    have hpA := (ZFSet.pair_mem_prod.mp (henum.1.1 hαp)).2
    have hpM := htr.mem_of_mem hAM hpA
    refine hZF.isModelFinite_iff_card_lt_aleph0.mpr ⟨hZF.stDmMem hpM, ?_⟩
    obtain ⟨q, rfl⟩ := (mem_cohenPSet_iff hZF hω2M).mp (hAP hpA)
    have hsub : q.toZFSet.dom ⊆ ZFSet.iUnion fun x : q.dom ↦ {x.1.1} := by
      intro u hu
      obtain ⟨v, huv⟩ := ZFSet.mem_dom_iff.mp hu
      obtain ⟨x, hx, hpair⟩ := CohenCond.mem_toZFSet_iff.mp huv
      obtain ⟨rfl, _⟩ := ZFSet.pair_injective hpair
      exact ZFSet.mem_iUnion.mpr ⟨⟨x.1, CohenCond.mem_dom_iff.mpr ⟨x.2, hx⟩⟩,
        ZFSet.mem_singleton.mpr rfl⟩
    refine (ZFSet.card_le_of_subset hsub).trans_lt ?_
    apply Cardinal.lift_lt.{u, u + 1}.mp
    rw [← ZFSet.cardinalMk_coe_sort, Cardinal.lift_aleph0]
    have hsurj : Function.Surjective
        (fun x : q.dom ↦ (⟨x.1.1, ZFSet.mem_iUnion.mpr ⟨x, ZFSet.mem_singleton.mpr rfl⟩⟩ :
          ↥(ZFSet.iUnion fun y : q.dom ↦ {y.1.1}))) := by
      rintro ⟨u, hu⟩
      obtain ⟨x, hx⟩ := ZFSet.mem_iUnion.mp hu
      exact ⟨x, Subtype.ext (ZFSet.mem_singleton.mp hx).symm⟩
    exact (Cardinal.mk_le_of_surjective hsurj).trans_lt Cardinal.mk_lt_aleph0
  obtain ⟨W, hWM, r, hrM, hWSub, hWUnb, hWDelta⟩ :=
    hM.deltaSystem_modelOmegaOne hFM hFPF hFdom hFin
  have h0ω1 : (∅ : ZFSet.{u}) ∈ M.modelOmegaOne.toZFSet :=
    Ordinal.toZFSet_zero ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr
      (Ordinal.omega0_pos.trans hω1Spec.1)
  obtain ⟨α₀, hα₀W, _⟩ := hWUnb ∅ h0ω1
  obtain ⟨s₀, hα₀s₀⟩ := ZFSet.mem_dom_iff.mp (hFdom.symm ▸ hWSub hα₀W)
  obtain ⟨_, p₀, hα₀p₀, rfl⟩ := (hFIff α₀ s₀).mp hα₀s₀
  have hrSub : r ⊆ p₀.dom := by
    obtain ⟨α₁, hα₁W, hα₀α₁⟩ := hWUnb α₀ (hWSub hα₀W)
    have hne01 : α₀ ≠ α₁ := fun hEq ↦ ZFSet.mem_irrefl α₀ (hEq ▸ hα₀α₁)
    obtain ⟨s₁, hα₁s₁⟩ := ZFSet.mem_dom_iff.mp (hFdom.symm ▸ hWSub hα₁W)
    rw [← hWDelta α₀ hα₀W α₁ hα₁W hne01 p₀.dom s₁ hα₀s₀ hα₁s₁]
    exact fun u hu ↦ (ZFSet.mem_inter.mp hu).1
  have hrFin : M.IsModelFinite r := hZF.isModelFinite_mono hrM hrSub (hFin α₀ p₀.dom hα₀s₀)
  let two : ZFSet.{u} := {∅, {∅}}
  have htwoM : two ∈ M := hrud.upair_mem hrud.empty_mem (hrud.singleton_mem hrud.empty_mem)
  let B := M.finPartialFuncsIn r two
  have hBM : B ∈ M := hZF.finPartialFuncsIn_mem hrM htwoM
  have hBFin : M.IsModelFinite B := by
    refine hZF.isModelFinite_iff_card_lt_aleph0.mpr ⟨hBM, ?_⟩
    have hrCard := (hZF.isModelFinite_iff_card_lt_aleph0.mp hrFin).2
    obtain ⟨nr, hnr⟩ := Cardinal.lt_aleph0.mp hrCard
    have hcardInsertLe : ∀ a (s : ZFSet.{u}), (insert a s).card ≤ s.card + 1 := by
      intro a s
      by_cases h : a ∈ s
      · have heq : insert a s = s := ZFSet.ext fun z ↦
          ⟨fun hz ↦ (ZFSet.mem_insert_iff.mp hz).elim (· ▸ h) id,
           fun hz ↦ ZFSet.mem_insert_iff.mpr (.inr hz)⟩
        rw [heq]; exact le_self_add
      · rw [ZFSet.card_insert_of_notMem h]
    have htwoCard : two.card ≤ 2 := by
      let s1 : ZFSet.{u} := insert ({∅} : ZFSet.{u}) ∅
      have hEq : two = insert (∅ : ZFSet.{u}) s1 := rfl
      rw [hEq]
      calc (insert (∅ : ZFSet.{u}) s1).card
          ≤ s1.card + 1 := hcardInsertLe _ _
        _ ≤ (∅ : ZFSet.{u}).card + 1 + 1 := add_le_add_left (hcardInsertLe _ _) 1
        _ = 2 := by rw [ZFSet.card_empty]; norm_num
    have hprodCard : (r.prod two).card ≤ ((nr * 2 : ℕ) : Cardinal.{u}) := by
      have eProd : ↥(r.prod two) ≃ ↥r × ↥two :=
        ⟨fun u ↦ ⟨⟨(ZFSet.mem_prod.mp u.2).choose, (ZFSet.mem_prod.mp u.2).choose_spec.1⟩,
          ⟨(ZFSet.mem_prod.mp u.2).choose_spec.2.choose,
            (ZFSet.mem_prod.mp u.2).choose_spec.2.choose_spec.1⟩⟩,
         fun p ↦ ⟨ZFSet.pair p.1.1 p.2.1, ZFSet.pair_mem_prod.mpr ⟨p.1.2, p.2.2⟩⟩,
         fun u ↦ Subtype.ext (ZFSet.mem_prod.mp u.2).choose_spec.2.choose_spec.2.symm,
         fun p ↦ Prod.ext
           (Subtype.ext (ZFSet.pair_injective
             (ZFSet.mem_prod.mp (ZFSet.pair_mem_prod.mpr
               ⟨p.1.2, p.2.2⟩)).choose_spec.2.choose_spec.2).1.symm)
           (Subtype.ext (ZFSet.pair_injective
             (ZFSet.mem_prod.mp (ZFSet.pair_mem_prod.mpr
               ⟨p.1.2, p.2.2⟩)).choose_spec.2.choose_spec.2).2.symm)⟩
      apply Cardinal.lift_le.{u + 1, u}.mp
      rw [← ZFSet.cardinalMk_coe_sort, Cardinal.mk_congr eProd, Cardinal.mk_prod,
        ZFSet.cardinalMk_coe_sort, ZFSet.cardinalMk_coe_sort, hnr, Cardinal.lift_natCast,
        Cardinal.lift_id, Nat.cast_mul, Cardinal.lift_mul, Cardinal.lift_natCast,
        Cardinal.lift_natCast]
      simp only [Cardinal.lift_id]
      simpa only [Cardinal.lift_ofNat, Nat.cast_ofNat] using
        (mul_le_mul_right (Cardinal.lift_le.{u + 1, u}.mpr htwoCard) (nr : Cardinal.{u + 1}))
    have hBsub : B ⊆ (r.prod two).powerset := fun f hf ↦
      ZFSet.mem_powerset.mpr (mem_finPartialFuncsIn_iff.mp hf).1
    have hpowCard : ((r.prod two).powerset).card < ℵ₀ := by
      rw [ZFSet.card_powerset]
      exact (Cardinal.power_le_power_left (by norm_num) hprodCard).trans_lt
        (Cardinal.power_lt_aleph0 (by norm_num) Cardinal.natCast_lt_aleph0)
    exact (ZFSet.card_le_of_subset hBsub).trans_lt hpowCard
  let rTwo := r.prod two
  have hrTwoM : rTwo ∈ M := hrud.prod_mem hrM htwoM
  let proj := (W.prod B).sep fun z ↦
    ∃ α p b : M, α.1 ∈ W ∧ ZFSet.pair α.1 p.1 ∈ enum ∧
      (∀ u : M, u.1 ∈ b.1 ↔ u.1 ∈ p.1 ∧ u.1 ∈ rTwo) ∧ z = ZFSet.pair α.1 b.1
  have hprojM : proj ∈ M :=
    (StDef.congr (fun xs ↦ by simp only [Function.comp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]) <|
      StDef.ex (StDef.ex (StDef.ex <|
        (StDef.of_mem_const 2 ⟨W, hWM⟩).and <|
        (stDef_pairMem_const htr ⟨enum, henumM⟩ 2 1).and <|
        (StDef.all ((StDef.of_mem 0 1).iff ((StDef.of_mem 0 2).and
          (StDef.of_mem_const 0 ⟨rTwo, hrTwoM⟩)))).and <|
        ((isDef_isPair htr).relabel ![2, 0, 3])))).sep_mem
      htr hcomp (hrud.prod_mem hWM hBM)
  have hprojFunc : ZFSet.IsFunc W B proj := by
    refine ⟨fun z hz ↦ (ZFSet.mem_sep.mp hz).1, fun α hαW ↦ ?_⟩
    obtain ⟨p, hαp, _⟩ := henum.1.2 α (hω1Subθ (hWSub hαW))
    have hpA := (ZFSet.pair_mem_prod.mp (henum.1.1 hαp)).2
    have hpM := htr.mem_of_mem hAM hpA
    have hpPF : ZFSet.IsZFPartialFunc p := by
      obtain ⟨q, rfl⟩ := (mem_cohenPSet_iff hZF hω2M).mp (hAP hpA)
      exact q.toZFSet_isZFPartialFunc
    let b := p ∩ rTwo
    have hbM : b ∈ M := hrud.inter_mem hpM hrTwoM
    have hbSub : b ⊆ rTwo := fun u hu ↦ (ZFSet.mem_inter.mp hu).2
    have hbB : b ∈ B := mem_finPartialFuncsIn_iff.mpr
      ⟨hbSub, hbM,
       ⟨fun u hu ↦ hpPF.1 u (ZFSet.mem_inter.mp hu).1,
        fun x y₁ y₂ h1 h2 ↦ hpPF.2 x y₁ y₂ (ZFSet.mem_inter.mp h1).1 (ZFSet.mem_inter.mp h2).1⟩,
       hZF.isModelFinite_mono (hZF.stDmMem hbM) (fun u hu ↦ by
         obtain ⟨v, huv⟩ := ZFSet.mem_dom_iff.mp hu
         exact (ZFSet.pair_mem_prod.mp (hbSub huv)).1) hrFin⟩
    refine ⟨b, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hαW, hbB⟩,
      ⟨α, htr.mem_of_mem hWM hαW⟩, ⟨p, hpM⟩, ⟨b, hbM⟩, hαW, hαp,
      fun u ↦ ZFSet.mem_inter, rfl⟩, fun b' hb' ↦ ?_⟩
    obtain ⟨_, _, p', b'', _, hαp', hb''Iff, hEq⟩ := ZFSet.mem_sep.mp hb'
    obtain ⟨h1, h2⟩ := ZFSet.pair_injective hEq
    subst h1 h2
    have hpEq : p'.1 = p := (henum.1.2 _ (hω1Subθ (hWSub hαW))).unique hαp' hαp
    exact ZFSet.ext fun u ↦
      ⟨fun hu ↦ ZFSet.mem_inter.mpr (hpEq ▸ (hb''Iff ⟨u, htr.mem_of_mem b''.2 hu⟩).mp hu),
       fun hu ↦ by
         have hu' : u ∈ p'.1 ∩ rTwo := hpEq ▸ hu
         exact (hb''Iff ⟨u, htr.mem_of_mem p'.2 (ZFSet.mem_inter.mp hu').1⟩).mpr
           (ZFSet.mem_inter.mp hu')⟩
  have hnotInj : ¬ ZFSet.IsZFInjection W B proj := by
    intro hinj
    obtain ⟨_, m, hmω, fB, hfBM, hfB⟩ := hBFin
    obtain ⟨k, hkω, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hmω
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hkω
    let g := ZFSet.funcComp W ((n : Ordinal.{u}).toZFSet) proj fB
    have hgM : g ∈ M := hZF.funcComp_mem hWM hBM (hrud.natCast_toZFSet_mem n) hprojM hfBM
      hprojFunc.1
    have hgInj : ZFSet.IsZFInjection W ((n : Ordinal.{u}).toZFSet) g :=
      ZFSet.isZFInjection_funcComp hinj hfB.isZFInjection
    have hWFin : M.IsModelFinite W := by
      refine hZF.isModelFinite_iff_card_lt_aleph0.mpr ⟨hWM, ?_⟩
      have hle := ZFSet.card_le_of_isZFInjection hgInj
      rw [Ordinal.card_toZFSet, Ordinal.card_nat] at hle
      exact hle.trans_lt Cardinal.natCast_lt_aleph0
    obtain ⟨_, hWlt⟩ := hZF.isModelFinite_iff_card_lt_aleph0.mp hWFin
    obtain ⟨c, hc⟩ := Cardinal.lt_aleph0.mp hWlt
    obtain ⟨eW, heWM, heW⟩ := hZF.exists_bij_nat_of_card_eq c hWM hc
    let eInv := ZFSet.funcInv ((c : Ordinal.{u}).toZFSet) W eW
    have heInvM : eInv ∈ M := hZF.funcInv_mem hWM (hrud.natCast_toZFSet_mem c) heWM
    have heInvFunc : ZFSet.IsFunc ((c : Ordinal.{u}).toZFSet) M.modelOmegaOne.toZFSet eInv := by
      have hbij := ZFSet.isZFBijection_funcInv heW
      dsimp only [eInv]
      refine ⟨fun q hq ↦ ?_, hbij.1.2⟩
      obtain ⟨u, hu, v, hv, rfl⟩ := ZFSet.mem_prod.mp (hbij.1.1 hq)
      exact ZFSet.pair_mem_prod.mpr ⟨hu, hWSub hv⟩
    obtain ⟨γ, hγω1, hγBnd⟩ := hZF.bdd_of_isInnerModelRegularCardinal hω1Reg
      ((Ordinal.natCast_lt_omega0 c).trans hω1Spec.1) heInvM heInvFunc
    obtain ⟨α₁, hα₁W, hγα₁⟩ := hWUnb γ.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hγω1)
    obtain ⟨u, huα₁, _⟩ := heW.1.2 α₁ hα₁W
    have huDom := (ZFSet.pair_mem_prod.mp (heW.1.1 huα₁)).2
    have huEq : ZFSet.pair u α₁ ∈ eInv :=
      ZFSet.pair_mem_funcInv_iff.mpr ⟨huDom, hα₁W, huα₁⟩
    exact ZFSet.mem_asymm (hγBnd u huDom α₁ huEq) hγα₁
  have hexDup : ∃ α₁ ∈ W, ∃ α₂ ∈ W, α₁ ≠ α₂ ∧
      ∃ b ∈ B, ZFSet.pair α₁ b ∈ proj ∧ ZFSet.pair α₂ b ∈ proj := by
    by_contra hnone
    apply hnotInj
    refine ⟨hprojFunc, fun α₁ hα₁ α₂ hα₂ b h1 h2 ↦ ?_⟩
    by_contra hne
    exact hnone ⟨α₁, hα₁, α₂, hα₂, hne, b, (ZFSet.pair_mem_prod.mp (hprojFunc.1 h1)).2, h1, h2⟩
  obtain ⟨α₁, hα₁W, α₂, hα₂W, hne12, b, _, h1, h2⟩ := hexDup
  obtain ⟨_, α₁', p₁, b₁, _, hα₁p₁, hb₁Iff, hEq1⟩ := ZFSet.mem_sep.mp h1
  obtain ⟨_, α₂', p₂, b₂, _, hα₂p₂, hb₂Iff, hEq2⟩ := ZFSet.mem_sep.mp h2
  obtain ⟨h1a, h1b⟩ := ZFSet.pair_injective hEq1
  obtain ⟨h2a, h2b⟩ := ZFSet.pair_injective hEq2
  have h1a' : α₁ = α₁'.1 := h1a
  have h2a' : α₂ = α₂'.1 := h2a
  subst h1b
  rw [← h1a'] at hα₁p₁
  rw [← h2a'] at hα₂p₂
  have hinterEq : p₁.1 ∩ rTwo = p₂.1 ∩ rTwo := ZFSet.ext fun u ↦ by
    simp only [ZFSet.mem_inter]
    constructor
    · intro ⟨hu1, hu2⟩
      have hub : u ∈ b₁.1 := (hb₁Iff ⟨u, htr.mem_of_mem p₁.2 hu1⟩).mpr ⟨hu1, hu2⟩
      rw [h2b] at hub
      exact (hb₂Iff ⟨u, htr.mem_of_mem b₂.2 hub⟩).mp hub
    · intro ⟨hu1, hu2⟩
      have hub : u ∈ b₂.1 := (hb₂Iff ⟨u, htr.mem_of_mem p₂.2 hu1⟩).mpr ⟨hu1, hu2⟩
      rw [← h2b] at hub
      exact (hb₁Iff ⟨u, htr.mem_of_mem b₁.2 hub⟩).mp hub
  have hp₁A : p₁.1 ∈ A := (ZFSet.pair_mem_prod.mp (henum.1.1 hα₁p₁)).2
  have hp₂A : p₂.1 ∈ A := (ZFSet.pair_mem_prod.mp (henum.1.1 hα₂p₂)).2
  have hpne : p₁.1 ≠ p₂.1 := fun hpEq ↦
    hne12 (henum.2.1 α₁ (hω1Subθ (hWSub hα₁W)) α₂ (hω1Subθ (hWSub hα₂W)) p₁.1 hα₁p₁
      (hpEq ▸ hα₂p₂))
  obtain ⟨q₁, hq₁⟩ := (mem_cohenPSet_iff hZF hω2M).mp (hAP hp₁A)
  obtain ⟨q₂, hq₂⟩ := (mem_cohenPSet_iff hZF hω2M).mp (hAP hp₂A)
  have hdomInter : p₁.1.dom ∩ p₂.1.dom = r :=
    hWDelta α₁ hα₁W α₂ hα₂W hne12 p₁.1.dom p₂.1.dom
      ((hFIff α₁ p₁.1.dom).mpr ⟨hWSub hα₁W, p₁.1, hα₁p₁, rfl⟩)
      ((hFIff α₂ p₂.1.dom).mpr ⟨hWSub hα₂W, p₂.1, hα₂p₂, rfl⟩)
  have hcompat : q₁.compat q₂ := by
    intro a ha b' hb' hab
    rcases a with ⟨β, c₁⟩
    rcases b' with ⟨β', c₂⟩
    dsimp only at hab
    subst hab
    have hβdom1 : β.1 ∈ p₁.1.dom := ZFSet.mem_dom_iff.mpr ⟨boolToZF c₁,
      hq₁ ▸ CohenCond.mem_toZFSet_iff.mpr ⟨(β, c₁), ha, rfl⟩⟩
    have hβdom2 : β.1 ∈ p₂.1.dom := ZFSet.mem_dom_iff.mpr ⟨boolToZF c₂,
      hq₂ ▸ CohenCond.mem_toZFSet_iff.mpr ⟨(β, c₂), hb', rfl⟩⟩
    have hβr : β.1 ∈ r := hdomInter ▸ ZFSet.mem_inter.mpr ⟨hβdom1, hβdom2⟩
    have hmem1 : ZFSet.pair β.1 (boolToZF c₁) ∈ p₁.1 ∩ rTwo :=
      ZFSet.mem_inter.mpr ⟨hq₁ ▸ CohenCond.mem_toZFSet_iff.mpr ⟨(β, c₁), ha, rfl⟩,
        ZFSet.pair_mem_prod.mpr ⟨hβr, boolToZF_mem_twoSet c₁⟩⟩
    rw [hinterEq] at hmem1
    obtain ⟨x₂, hx₂, hpair₂⟩ := CohenCond.mem_toZFSet_iff.mp (hq₂ ▸ (ZFSet.mem_inter.mp hmem1).1)
    obtain ⟨hβx, hcx⟩ := ZFSet.pair_injective hpair₂
    have hβEq : x₂.1 = β := Subtype.ext hβx.symm
    have hcEq : x₂.2 = c₁ := boolToZF_injective hcx.symm
    exact hcEq ▸ q₂.singleVal x₂ hx₂ (β, c₂) hb' hβEq
  let q := q₁.union q₂ hcompat
  exact hAC p₁.1 hp₁A p₂.1 hp₂A hpne
    ⟨q.toZFSet, (mem_cohenPSet_iff hZF hω2M).mpr ⟨q, rfl⟩,
     (pair_mem_cohenLeSet_iff hZF hω2M).mpr ⟨q, q₁, rfl, hq₁, CohenCond.union_le_left _ _ _⟩,
     (pair_mem_cohenLeSet_iff hZF hω2M).mpr ⟨q, q₂, rfl, hq₂, CohenCond.union_le_right _ _ _⟩⟩

end CohenCCC

/-! ### 2. Internal Schröder–Bernstein and Cohen Model Cardinals/Continuum -/

section CohenCardinals

universe u

private lemma isDef_schroederBernsteinChain {M : ZFClass.{u}} (hZF : M.IsZFModel)
    {X Y f g : ZFSet.{u}} (hXM : X ∈ M) (hYM : Y ∈ M) (hfM : f ∈ M) (hgM : g ∈ M) :
    M.StDef 1 (fun xs ↦
      ∃ n s : M, n.1 ∈ Ordinal.omega0.toZFSet ∧ ZFSet.IsFunc (insert n.1 n.1) X s.1 ∧
        ZFSet.pair n.1 (xs 0).1 ∈ s.1 ∧ (∀ y : M, y.1 ∈ Y → ZFSet.pair y.1 (xs 0).1 ∉ g ∨
          ∃ k : M, k.1 ∈ n.1) ∧
        (∀ z : M, z.1 ∈ insert n.1 n.1 → ∀ a : M, ZFSet.pair z.1 a.1 ∈ s.1 →
          (z.1 = ∅ → ∀ y : M, y.1 ∈ Y → ZFSet.pair y.1 a.1 ∉ g) ∧
          (∀ k : M, z.1 = insert k.1 k.1 →
            ∃ a₀ y : M, ZFSet.pair k.1 a₀.1 ∈ s.1 ∧ ZFSet.pair a₀.1 y.1 ∈ f ∧
              ZFSet.pair y.1 a.1 ∈ g))) := by
  let htr := hZF.isTransitiveClass
  let hrud := hZF.isRudimentaryClosed
  have hωM : Ordinal.omega0.toZFSet ∈ M := hZF.stOmg0_toZFSet_mem
  have hIns : M.StDef 3 (fun xs ↦ (xs 2).1 = insert (xs 0).1 (xs 1).1) :=
    StDef.congr (fun xs ↦ by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Subtype.ext_iff]
      exact ⟨fun h u ↦ by rw [h, ZFSet.mem_insert_iff],
        fun hall ↦ ZFSet.ext fun u ↦ by
          by_cases hu : u ∈ M
          · exact (hall ⟨u, hu⟩).trans ZFSet.mem_insert_iff.symm
          · refine ⟨fun h ↦ (hu (htr.mem_of_mem (xs 2).2 h)).elim, fun h ↦ ?_⟩
            rcases ZFSet.mem_insert_iff.mp h with rfl | h'
            · exact (hu (xs 0).2).elim
            · exact (hu (htr.mem_of_mem (xs 1).2 h')).elim⟩) <|
    StDef.all ((StDef.of_mem 0 3).iff ((StDef.of_eq 0 1).or (StDef.of_mem 0 2)))
  have hIsF : M.StDef 2 (fun ys ↦ ZFSet.IsFunc (insert (ys 0).1 (ys 0).1) X (ys 1).1) :=
    StDef.congr (fun ys ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨fun h ↦ ⟨⟨insert (ys 0).1 (ys 0).1, hrud.insert_mem (ys 0).2 (ys 0).2⟩, rfl, h⟩,
        fun ⟨d, hd, h⟩ ↦ hd ▸ h⟩) <|
    StDef.ex ((hIns.relabel (![1, 1, 0] : Fin 3 → Fin 3)).and
      ((((isDef_isFunc htr).relabel (![1, 0, 2] : Fin 3 → Fin 3)).fix ⟨X, hXM⟩).relabel
        (![0, 2] : Fin 2 → Fin 3)))
  have hZ0 : M.StDef 2 (fun zs ↦ (zs 0).1 = ∅ →
      ∀ y : M, y.1 ∈ Y → ZFSet.pair y.1 (zs 1).1 ∉ g) :=
    (StDef.of_const_eq 0 ⟨∅, hrud.empty_mem⟩).congr (fun zs ↦ by
      simp only [Subtype.ext_iff]) |>.imp <|
      StDef.all ((StDef.of_mem_const 0 ⟨Y, hYM⟩).imp
        ((stDef_pairMem_const htr ⟨g, hgM⟩ 0 2).not))
  have hZSucc : M.StDef 3 (fun zs ↦ ∀ k : M, (zs 1).1 = insert k.1 k.1 →
      ∃ a₀ y : M, ZFSet.pair k.1 a₀.1 ∈ (zs 0).1 ∧ ZFSet.pair a₀.1 y.1 ∈ f ∧
        ZFSet.pair y.1 (zs 2).1 ∈ g) :=
    StDef.all ((hIns.relabel (![0, 0, 2] : Fin 3 → Fin 4)).imp <|
      StDef.ex (StDef.ex <|
        ((isDef_pairMem htr).relabel (![2, 1, 3] : Fin 3 → Fin 6)).and <|
        (stDef_pairMem_const htr ⟨f, hfM⟩ 1 0).and <|
        (stDef_pairMem_const htr ⟨g, hgM⟩ 0 5)))
  have hAllZ : M.StDef 2 (fun ys ↦ ∀ z : M, z.1 ∈ insert (ys 0).1 (ys 0).1 →
      ∀ a : M, ZFSet.pair z.1 a.1 ∈ (ys 1).1 →
      (z.1 = ∅ → ∀ y : M, y.1 ∈ Y → ZFSet.pair y.1 a.1 ∉ g) ∧
      (∀ k : M, z.1 = insert k.1 k.1 →
        ∃ a₀ y : M, ZFSet.pair k.1 a₀.1 ∈ (ys 1).1 ∧ ZFSet.pair a₀.1 y.1 ∈ f ∧
          ZFSet.pair y.1 a.1 ∈ g)) :=
    StDef.congr (fun ys ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨fun h z ⟨_, hd, hz⟩ a hza ↦ h z (hd ▸ hz) a hza,
        fun h z hz a hza ↦
          h z ⟨Subtype.mk (insert (ys 0).1 (ys 0).1) (hrud.insert_mem (ys 0).2 (ys 0).2),
            rfl, hz⟩ a hza⟩) <|
    StDef.all <|
      (StDef.ex ((hIns.relabel (![2, 2, 0] : Fin 3 → Fin 4)).and (StDef.of_mem 1 0))).imp <|
      StDef.all (((isDef_pairMem htr).relabel (![1, 0, 3] : Fin 3 → Fin 4)).imp <|
        (hZ0.relabel (![1, 0] : Fin 2 → Fin 4)).and
        (hZSucc.relabel (![3, 1, 0] : Fin 3 → Fin 4)))
  have hYCheck : M.StDef 2 (fun ys ↦
      ∀ y : M, y.1 ∈ Y → ZFSet.pair y.1 (ys 1).1 ∉ g ∨ ∃ k : M, k.1 ∈ (ys 0).1) :=
    StDef.all ((StDef.of_mem_const 0 ⟨Y, hYM⟩).imp <|
      ((stDef_pairMem_const htr ⟨g, hgM⟩ 0 2).not).or (StDef.ex (StDef.of_mem 0 2)))
  exact StDef.ex (StDef.ex <|
    (StDef.of_mem_const 1 ⟨_, hωM⟩).and <|
    (hIsF.relabel (![1, 0] : Fin 2 → Fin 3)).and <|
    ((isDef_pairMem htr).relabel (![1, 2, 0] : Fin 3 → Fin 3)).and <|
    (hYCheck.relabel (![1, 2] : Fin 2 → Fin 3)).and
    (hAllZ.relabel (![1, 0] : Fin 2 → Fin 3)))

/-- **Internal Schröder–Bernstein theorem**: inside any transitive `ZF`-model class `M`, if `f ∈ M`
injects `X` into `Y` and `g ∈ M` injects `Y` into `X`, then there exists `h ∈ M` with
`ZFSet.IsZFBijection X Y h`. -/
theorem exists_isZFBijection_of_injections {M : ZFClass.{u}} (hZF : M.IsZFModel)
    {X Y f g : ZFSet.{u}} (hXM : X ∈ M) (hYM : Y ∈ M) (hfM : f ∈ M) (hgM : g ∈ M)
    (hf : ZFSet.IsZFInjection X Y f) (hg : ZFSet.IsZFInjection Y X g) :
    ∃ h ∈ M, ZFSet.IsZFBijection X Y h := by
  let htr := hZF.isTransitiveClass
  let hrud := hZF.isRudimentaryClosed
  let hcomp := hZF.satisfiesComprehension
  -- König–Bernstein chain closure `C = ⋃_{n ∈ ω} (g ∘ f)^n [X \ ran(g)]`.
  obtain ⟨C, hCM, hCMem⟩ : ∃ C ∈ M, ∀ x, x ∈ C ↔ x ∈ X ∧
      ∃ n s : M, n.1 ∈ Ordinal.omega0.toZFSet ∧ ZFSet.IsFunc (insert n.1 n.1) X s.1 ∧
        ZFSet.pair n.1 x ∈ s.1 ∧ (∀ y : M, y.1 ∈ Y → ZFSet.pair y.1 x ∉ g ∨
          ∃ k : M, k.1 ∈ n.1) ∧
        (∀ z : M, z.1 ∈ insert n.1 n.1 → ∀ a : M, ZFSet.pair z.1 a.1 ∈ s.1 →
          (z.1 = ∅ → ∀ y : M, y.1 ∈ Y → ZFSet.pair y.1 a.1 ∉ g) ∧
          (∀ k : M, z.1 = insert k.1 k.1 →
            ∃ a₀ y : M, ZFSet.pair k.1 a₀.1 ∈ s.1 ∧ ZFSet.pair a₀.1 y.1 ∈ f ∧
              ZFSet.pair y.1 a.1 ∈ g)) :=
    ⟨X.sep _, (isDef_schroederBernsteinChain hZF hXM hYM hfM hgM).sep_mem htr hcomp hXM,
      fun _ ↦ ZFSet.mem_sep⟩
  have hCStep : ∀ x ∈ X, x ∈ C ↔
      (∀ y ∈ Y, ZFSet.pair y x ∉ g) ∨
      (∃ y ∈ Y, ZFSet.pair y x ∈ g ∧ ∃ x₀ ∈ C, ZFSet.pair x₀ y ∈ f) := by
    intro x hxX
    have hxM := htr.mem_of_mem hXM hxX
    constructor
    · intro hxC
      obtain ⟨_, n, s, hnω, hsF, hnx, _, hall⟩ := (hCMem x).mp hxC
      obtain ⟨α, hαω, hnEq⟩ := Ordinal.mem_toZFSet_iff.mp hnω
      obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.mp hαω
      cases m with
      | zero =>
        have hn0 : n.1 = ∅ := hnEq.symm.trans (by rw [Nat.cast_zero, Ordinal.toZFSet_zero])
        refine .inl fun y hyY hyx ↦ ?_
        have hnIn : n.1 ∈ insert n.1 n.1 := ZFSet.mem_insert_iff.mpr (.inl rfl)
        exact (hall n hnIn ⟨x, hxM⟩ hnx).1 hn0 ⟨y, htr.mem_of_mem hYM hyY⟩ hyY hyx
      | succ k =>
        let kZ : ZFSet.{u} := (k : Ordinal.{u}).toZFSet
        have hkM : kZ ∈ M := hrud.natCast_toZFSet_mem k
        have hnk : n.1 = insert kZ kZ := hnEq.symm.trans (by
          simp only [Nat.cast_add, Nat.cast_one, Ordinal.toZFSet_add_one, kZ])
        have hnIn : n.1 ∈ insert n.1 n.1 := ZFSet.mem_insert_iff.mpr (.inl rfl)
        obtain ⟨a₀, y, hka₀, ha₀y, hyx⟩ := (hall n hnIn ⟨x, hxM⟩ hnx).2 ⟨kZ, hkM⟩ hnk
        have ha₀X : a₀.1 ∈ X := (ZFSet.pair_mem_prod.mp (hsF.1 hka₀)).2
        have hyY : y.1 ∈ Y := (ZFSet.pair_mem_prod.mp (hf.1.1 ha₀y)).2
        have hkIn : kZ ∈ insert n.1 n.1 := by
          rw [hnk]; exact ZFSet.mem_insert_iff.mpr (.inr (ZFSet.mem_insert_iff.mpr (.inl rfl)))
        let s' := ZFSet.funcRestrict s.1 (insert kZ kZ)
        have hs'M : s' ∈ M := hZF.funcRestrict_mem s.2 (hrud.insert_mem hkM hkM)
        have hsub' : insert kZ kZ ⊆ insert n.1 n.1 := fun u hu ↦ by
          rw [hnk]; exact ZFSet.mem_insert_iff.mpr (.inr hu)
        have hs'F : ZFSet.IsFunc (insert kZ kZ) X s' := hsF.restrict hsub'
        have ha₀C : a₀.1 ∈ C := (hCMem a₀.1).mpr ⟨ha₀X, ⟨kZ, hkM⟩, ⟨s', hs'M⟩,
          Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 k), hs'F,
          ZFSet.pair_mem_funcRestrict_iff.mpr ⟨hka₀, ZFSet.mem_insert_iff.mpr (.inl rfl)⟩,
          fun w hwY ↦ by
            by_cases hk0 : kZ = ∅
            · exact .inl ((hall ⟨kZ, hkM⟩ hkIn a₀ hka₀).1 hk0 w hwY)
            · obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := by
                cases k with
                | zero => exact (hk0 (by simp only [kZ, Nat.cast_zero, Ordinal.toZFSet_zero])).elim
                | succ j => exact ⟨j, rfl⟩
              refine .inr ⟨⟨(j : Ordinal.{u}).toZFSet, hrud.natCast_toZFSet_mem j⟩, ?_⟩
              have hkEq : kZ = insert ((j : Ordinal.{u}).toZFSet) ((j : Ordinal.{u}).toZFSet) := by
                simp only [kZ, hj, Nat.cast_add, Nat.cast_one, Ordinal.toZFSet_add_one]
              change (j : Ordinal.{u}).toZFSet ∈ kZ
              rw [hkEq]; exact ZFSet.mem_insert_iff.mpr (.inl rfl),
          fun z hz a hza ↦ by
            have hza0 := (ZFSet.pair_mem_funcRestrict_iff.mp hza).1
            have hspec := hall z (hsub' hz) a hza0
            refine ⟨hspec.1, fun j hj ↦ ?_⟩
            obtain ⟨b₀, w, hjb₀, hb₀w, hwa⟩ := hspec.2 j hj
            have hkIn2 : j.1 ∈ insert kZ kZ := by
              have hzj : j.1 ∈ z.1 := by rw [hj]; exact ZFSet.mem_insert_iff.mpr (.inl rfl)
              change z.1 ∈ insert kZ kZ at hz
              rcases ZFSet.mem_insert_iff.mp hz with hzEq | hz'
              · exact ZFSet.mem_insert_iff.mpr (.inr (hzEq ▸ hzj))
              · exact ZFSet.mem_insert_iff.mpr
                  (.inr ((ZFSet.isOrdinal_toZFSet k).isTransitive z.1 hz' hzj))
            exact ⟨b₀, w, ZFSet.pair_mem_funcRestrict_iff.mpr ⟨hjb₀, hkIn2⟩, hb₀w, hwa⟩⟩
        exact .inr ⟨y.1, hyY, hyx, a₀.1, ha₀C, ha₀y⟩
    · rintro (hno | ⟨y, hyY, hyx, x₀, hx₀C, hx₀y⟩)
      · let s0 : ZFSet.{u} := {ZFSet.pair ∅ x}
        have hs0M : s0 ∈ M := hrud.singleton_mem (hrud.pair_mem hrud.empty_mem hxM)
        have h00 : (insert (∅ : ZFSet.{u}) ∅ : ZFSet.{u}) = {∅} := rfl
        have hs0F : ZFSet.IsFunc (insert ∅ ∅) X s0 := by
          refine ⟨fun z hz ↦ ?_, fun u hu ↦ ?_⟩
          · rw [ZFSet.mem_singleton.mp hz, h00]
            exact ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_singleton.mpr rfl, hxX⟩
          · rw [h00] at hu
            rw [ZFSet.mem_singleton.mp hu]
            exact ⟨x, ZFSet.mem_singleton.mpr rfl, fun w hw ↦
              (ZFSet.pair_injective (ZFSet.mem_singleton.mp hw)).2⟩
        have h0ω : (∅ : ZFSet.{u}) ∈ Ordinal.omega0.toZFSet := by
          rw [← Ordinal.toZFSet_zero]
          exact Ordinal.toZFSet_mem_toZFSet_iff.mpr Ordinal.omega0_pos
        refine (hCMem x).mpr ⟨hxX, ⟨∅, hrud.empty_mem⟩, ⟨s0, hs0M⟩,
          h0ω, hs0F,
          ZFSet.mem_singleton.mpr rfl, fun w hwY ↦ .inl (hno w.1 hwY), fun z hz a hza ↦ ?_⟩
        obtain ⟨hz0, ha0⟩ := ZFSet.pair_injective (ZFSet.mem_singleton.mp hza)
        refine ⟨fun _ w hwY ↦ ha0 ▸ hno w.1 hwY, fun k hk ↦ ?_⟩
        have hkMem : k.1 ∈ (∅ : ZFSet.{u}) := by
          rw [← hz0, hk]; exact ZFSet.mem_insert_iff.mpr (.inl rfl)
        exact (ZFSet.notMem_empty k.1 hkMem).elim
      · obtain ⟨hx₀X, m, s, hmω, hsF, hmx₀, _, hall⟩ := (hCMem x₀).mp hx₀C
        obtain ⟨α, hαω, hmEq⟩ := Ordinal.mem_toZFSet_iff.mp hmω
        obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp hαω
        let nZ : ZFSet.{u} := ((k + 1 : ℕ) : Ordinal.{u}).toZFSet
        have hnM : nZ ∈ M := hrud.natCast_toZFSet_mem (k + 1)
        have hnm : nZ = insert m.1 m.1 := by
          simp only [nZ, ← hmEq, Nat.cast_add, Nat.cast_one, Ordinal.toZFSet_add_one]
        have hnNotMem : nZ ∉ nZ := ZFSet.mem_irrefl nZ
        have hs'M : insert (ZFSet.pair nZ x) s.1 ∈ M :=
          hrud.insert_mem (hrud.pair_mem hnM hxM) s.2
        have hs'F : ZFSet.IsFunc (insert nZ nZ) X (insert (ZFSet.pair nZ x) s.1) := by
          refine ⟨fun z hz ↦ ?_, fun u hu ↦ ?_⟩
          · rcases ZFSet.mem_insert_iff.mp hz with rfl | hzs
            · exact ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_insert_iff.mpr (.inl rfl), hxX⟩
            · obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp (hsF.1 hzs)
              exact ZFSet.pair_mem_prod.mpr
                ⟨ZFSet.mem_insert_iff.mpr (.inr (hnm.symm ▸ ha)), hb⟩
          · rcases ZFSet.mem_insert_iff.mp hu with rfl | hum
            · refine ⟨x, ZFSet.mem_insert_iff.mpr (.inl rfl), fun w hw ↦ ?_⟩
              rcases ZFSet.mem_insert_iff.mp hw with hEq | hws
              · exact (ZFSet.pair_injective hEq).2
              · have hmem := (ZFSet.pair_mem_prod.mp (hsF.1 hws)).1
                rw [← hnm] at hmem; exact (hnNotMem hmem).elim
            · obtain ⟨b, hub, huniq⟩ := hsF.2 u (hnm ▸ hum)
              refine ⟨b, ZFSet.mem_insert_iff.mpr (.inr hub), fun w hw ↦ ?_⟩
              rcases ZFSet.mem_insert_iff.mp hw with hEq | hws
              · have huEq := (ZFSet.pair_injective hEq).1
                rw [huEq] at hum; exact (hnNotMem hum).elim
              · exact huniq w hws
        refine (hCMem x).mpr ⟨hxX, ⟨nZ, hnM⟩, ⟨insert (ZFSet.pair nZ x) s.1, hs'M⟩,
          Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 (k + 1)), hs'F,
          ZFSet.mem_insert_iff.mpr (.inl rfl),
          fun _ _ ↦ .inr ⟨m, by
            change m.1 ∈ nZ; rw [hnm]; exact ZFSet.mem_insert_iff.mpr (.inl rfl)⟩,
          fun z hz a hza ↦ ?_⟩
        rcases ZFSet.mem_insert_iff.mp hza with hEq | hzas
        · obtain ⟨hzEq, haEq⟩ := ZFSet.pair_injective hEq
          refine ⟨fun hz0 ↦ ?_, fun j hj ↦ ?_⟩
          · have hmMem : m.1 ∈ (∅ : ZFSet.{u}) := by
              rw [← hz0, hzEq, hnm]; exact ZFSet.mem_insert_iff.mpr (.inl rfl)
            exact (ZFSet.notMem_empty m.1 hmMem).elim
          · have hjm : j.1 = m.1 := by
              have h1 : insert j.1 j.1 = insert m.1 m.1 := hj.symm.trans (hzEq.trans hnm)
              have hmj : m.1 = j.1 ∨ m.1 ∈ j.1 :=
                ZFSet.mem_insert_iff.mp (h1 ▸ ZFSet.mem_insert_iff.mpr (.inl rfl))
              have hjm' : j.1 = m.1 ∨ j.1 ∈ m.1 :=
                ZFSet.mem_insert_iff.mp (h1.symm ▸ ZFSet.mem_insert_iff.mpr (.inl rfl))
              rcases hmj with hEqm | hmem1
              · exact hEqm.symm
              · rcases hjm' with hEqj | hmem2
                · exact hEqj
                · exact (ZFSet.mem_asymm hmem1 hmem2).elim
            exact ⟨⟨x₀, htr.mem_of_mem hXM hx₀X⟩, ⟨y, htr.mem_of_mem hYM hyY⟩,
              ZFSet.mem_insert_iff.mpr (.inr (hjm.symm ▸ hmx₀)), hx₀y, haEq ▸ hyx⟩
        · have hzIn : z.1 ∈ insert m.1 m.1 := (ZFSet.pair_mem_prod.mp (hsF.1 hzas)).1
          have hspec := hall z hzIn a hzas
          refine ⟨hspec.1, fun j hj ↦ ?_⟩
          obtain ⟨b₀, w, hjb₀, hb₀w, hwa⟩ := hspec.2 j hj
          exact ⟨b₀, w, ZFSet.mem_insert_iff.mpr (.inr hjb₀), hb₀w, hwa⟩
  let h := (X.prod Y).sep fun z ↦ ∃ x y : M, z = ZFSet.pair x.1 y.1 ∧
    ((x.1 ∈ C ∧ ZFSet.pair x.1 y.1 ∈ f) ∨ (x.1 ∉ C ∧ ZFSet.pair y.1 x.1 ∈ g))
  have hhM : h ∈ M :=
    (StDef.congr (fun xs ↦ by simp only [Function.comp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]) <|
      StDef.ex (StDef.ex <|
        ((isDef_isPair htr).relabel ![1, 0, 2]).and <|
        (((StDef.of_mem_const 1 ⟨C, hCM⟩).and (stDef_pairMem_const htr ⟨f, hfM⟩ 1 0)).or
         (((StDef.of_mem_const 1 ⟨C, hCM⟩).not).and
           (stDef_pairMem_const htr ⟨g, hgM⟩ 0 1))))).sep_mem
      htr hcomp (hrud.prod_mem hXM hYM)
  refine ⟨h, hhM, ⟨ZFSet.sep_subset, fun x hxX ↦ ?_⟩, fun x₁ hx₁X x₂ hx₂X y h1 h2 ↦ ?_,
    fun y hyY ↦ ?_⟩
  · by_cases hxC : x ∈ C
    · obtain ⟨y, hxy, hyU⟩ := hf.1.2 x hxX
      have hyY := (ZFSet.pair_mem_prod.mp (hf.1.1 hxy)).2
      refine ⟨y, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hxX, hyY⟩,
        ⟨x, htr.mem_of_mem hXM hxX⟩, ⟨y, htr.mem_of_mem hYM hyY⟩, rfl, .inl ⟨hxC, hxy⟩⟩,
        fun y' hy' ↦ ?_⟩
      obtain ⟨_, x', y'', hEq, hdisj⟩ := ZFSet.mem_sep.mp hy'
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
      rcases hdisj with ⟨_, hxy'⟩ | ⟨hnotC, _⟩
      · exact hyU y''.1 hxy'
      · exact (hnotC hxC).elim
    · have hexG : ∃ y ∈ Y, ZFSet.pair y x ∈ g := by
        by_contra hno
        exact hxC ((hCStep x hxX).mpr (.inl fun y hyY hyx ↦ hno ⟨y, hyY, hyx⟩))
      obtain ⟨y, hyY, hyx⟩ := hexG
      refine ⟨y, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hxX, hyY⟩,
        ⟨x, htr.mem_of_mem hXM hxX⟩, ⟨y, htr.mem_of_mem hYM hyY⟩, rfl, .inr ⟨hxC, hyx⟩⟩,
        fun y' hy' ↦ ?_⟩
      obtain ⟨_, x', y'', hEq, hdisj⟩ := ZFSet.mem_sep.mp hy'
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
      rcases hdisj with ⟨hxC', _⟩ | ⟨_, hy'x⟩
      · exact (hxC hxC').elim
      · exact hg.2 y''.1 (ZFSet.pair_mem_prod.mp (hg.1.1 hy'x)).1 y hyY x'.1 hy'x hyx
  · obtain ⟨_, x₁', y₁', hEq1, hd1⟩ := ZFSet.mem_sep.mp h1
    obtain ⟨_, x₂', y₂', hEq2, hd2⟩ := ZFSet.mem_sep.mp h2
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq1
    obtain ⟨rfl, hyEq⟩ := ZFSet.pair_injective hEq2
    rcases hd1 with ⟨hx1C, h1f⟩ | ⟨hx1N, h1g⟩ <;> rcases hd2 with ⟨hx2C, h2f⟩ | ⟨hx2N, h2g⟩
    · exact hf.2 x₁'.1 hx₁X x₂'.1 hx₂X y₁'.1 h1f (hyEq ▸ h2f)
    · exact (hx2N ((hCStep x₂'.1 hx₂X).mpr
        (.inr ⟨y₁'.1, (ZFSet.pair_mem_prod.mp (hf.1.1 h1f)).2, hyEq ▸ h2g,
          x₁'.1, hx1C, h1f⟩))).elim
    · exact (hx1N ((hCStep x₁'.1 hx₁X).mpr
        (.inr ⟨y₁'.1, hyEq ▸ (ZFSet.pair_mem_prod.mp (hf.1.1 h2f)).2, h1g,
          x₂'.1, hx2C, hyEq ▸ h2f⟩))).elim
    · exact (hg.1.2 y₁'.1 (ZFSet.pair_mem_prod.mp (hg.1.1 h1g)).1).unique h1g (hyEq ▸ h2g)
  · obtain ⟨x, hyx, _⟩ := hg.1.2 y hyY
    have hxX := (ZFSet.pair_mem_prod.mp (hg.1.1 hyx)).2
    by_cases hxC : x ∈ C
    · obtain ⟨w, hyw, hwyx, x₀, hx₀C, hx₀y⟩ :=
        ((hCStep x hxX).mp hxC).resolve_left fun hno ↦ hno y hyY hyx
      have hwy : w = y := hg.2 w hyw y hyY x hwyx hyx
      have hx₀X := ((hCMem x₀).mp hx₀C).1
      exact ⟨x₀, hx₀X, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hx₀X, hyY⟩,
        ⟨x₀, htr.mem_of_mem hXM hx₀X⟩, ⟨y, htr.mem_of_mem hYM hyY⟩, rfl,
        .inl ⟨hx₀C, hwy ▸ hx₀y⟩⟩⟩
    · exact ⟨x, hxX, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hxX, hyY⟩,
        ⟨x, htr.mem_of_mem hXM hxX⟩, ⟨y, htr.mem_of_mem hYM hyY⟩, rfl, .inr ⟨hxC, hyx⟩⟩⟩

end CohenCardinals

end Papers.arxiv_2412_11191

end
