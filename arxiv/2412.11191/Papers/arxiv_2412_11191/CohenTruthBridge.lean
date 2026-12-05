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

public import PaperLib.SetTheory.Forcing.CohenModel
public import Papers.arxiv_2412_11191.CohenBitFlips
public import Papers.arxiv_2412_11191.CohenDeltaExtraction
public import Papers.arxiv_2412_11191.CohenForcingBridge
public import Papers.arxiv_2412_11191.InternalSetCombinatorics

/-!
# Cohen Forcing Truth Bridge and Internal Combinatorial Collision

This module bridges the canonical Cohen model predicate `ZFClass.IsCohenModel`
(`PaperLib.SetTheory.Forcing.CohenModel`) with the concrete Cohen poset `cohenPSet M` /
`cohenLeSet M`, establishes the continuum value $2^{\aleph_0} = \aleph_2$ and index-set cardinality
$|(\omega_2)^M| = \aleph_2$ in `ZFClass.IsCohenModel`, and proves the set-theoretic and forcing
collision core of Proposition `\label{non-compact}` from Damian Głodkowski and Piotr Koszmider,
*Products of C*-algebras that do not embed into the Calkin algebra* (`arXiv:2412.11191`), under
standard Lean axioms (`main.tex:755-958`):

1. **Poset equivalence and continuum value**:
   - `cohenForcingPoset_eq_cohenPSet`, `cohenForcingLe_eq_cohenLeSet`;
   - `modelOmegaTwo_eq_aleph_two_of_cohenExtension_univ`;
   - `continuum_eq_aleph_two_of_isCohenModel`.
2. **Master Cohen forcing and internal combinatorics (`exists_cohen_combinatorial_pair`)**:
   currying `c : ℕ → OmegaTwoIdx M → ℕ → ℕ` and `hOfSeq : (ℕ → OmegaTwoIdx M) → ℕ → ℕ` into
   ground-model nice names, extracting cross-disjoint sequences `γ₁, γ₂ : ℕ → OmegaTwoIdx M` via
   internal $\Delta$-systems, involutions, and transfinite sequence selection, and executing the
   5-subset truth-lemma and symmetric-extension contradiction (`s ≤ p_η ≤ p_ξ ≤ p`).
-/

public section

open FirstOrder FirstOrder.Language Set ZFClass
open scoped Cardinal Ordinal

namespace Papers.arxiv_2412_11191

/-! ### 1. Poset Equivalence and Continuum Value in `ZFClass.IsCohenModel` -/

universe u

section PosetEquivalenceAndContinuum

private lemma exists_cohenCond_of_isModelFinite_aux {M : ZFClass.{u}} (hZF : M.IsZFModel)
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

/-- The canonical internal Cohen poset `M.cohenForcingPoset M.modelOmegaTwo.toZFSet` coincides with
`cohenPSet M` for every transitive `ZF`-model `M` containing `M.modelOmegaTwo.toZFSet`. -/
theorem cohenForcingPoset_eq_cohenPSet {M : ZFClass.{u}} (hZF : M.IsZFModel)
    (hΩ₂ : M.modelOmegaTwo.toZFSet ∈ M) :
    M.cohenForcingPoset M.modelOmegaTwo.toZFSet = cohenPSet M := by
  ext z
  rw [ZFClass.mem_cohenForcingPoset_iff, mem_cohenPSet_iff hZF hΩ₂]
  constructor
  · rintro ⟨hsub, hzM, hpf, hdomFin⟩
    have hzpf : ZFSet.IsZFPartialFunc z :=
      ZFSet.isZFPartialFunc_iff.mpr (ZFSet.isPartialFunc_iff.mp hpf)
    have hdomCard := (hZF.isModelFinite_iff_card_lt_aleph0.mp hdomFin).2
    have hcard_lt : z.card < ℵ₀ := by
      have hsub_dom : z ⊆ z.dom.prod ({∅, {∅}} : ZFSet.{u}) := fun w hw ↦ by
        obtain ⟨a, b, rfl⟩ := hpf.1 w hw
        have hw' := hsub hw
        have hb := (ZFSet.pair_mem_prod.mp hw').2
        exact ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_dom_iff.mpr ⟨b, hw⟩, hb⟩
      refine (ZFSet.card_le_of_subset hsub_dom).trans_lt ?_
      apply Cardinal.lift_lt.{u, u + 1}.mp
      rw [← ZFSet.cardinalMk_coe_sort, Cardinal.lift_aleph0]
      have hfinDom : Finite ↥z.dom := by
        rw [← Cardinal.lt_aleph0_iff_finite, ZFSet.cardinalMk_coe_sort,
          ← Cardinal.lift_aleph0.{u + 1, u}]
        exact Cardinal.lift_lt.mpr hdomCard
      let g : ↥z.dom × Bool → ↥(z.dom.prod ({∅, {∅}} : ZFSet.{u})) := fun x ↦
        ⟨ZFSet.pair x.1.1 (boolToZF x.2), ZFSet.pair_mem_prod.mpr ⟨x.1.2, boolToZF_mem_twoSet x.2⟩⟩
      have hsurj : Function.Surjective g := by
        rintro ⟨w, hw⟩
        obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp hw
        rcases ZFSet.mem_insert_iff.mp hb with rfl | hb1
        · exact ⟨(⟨a, ha⟩, false), rfl⟩
        · exact ⟨(⟨a, ha⟩, true),
            Subtype.ext (congrArg (ZFSet.pair a) (ZFSet.mem_singleton.mp hb1).symm)⟩
      exact (Cardinal.mk_le_of_surjective hsurj).trans_lt
        (Cardinal.lt_aleph0_iff_finite.mpr inferInstance)
    obtain ⟨p, hp⟩ := exists_cohenCond_of_isModelFinite_aux hZF hsub hzpf
      (hZF.isModelFinite_iff_card_lt_aleph0.mpr ⟨hzM, hcard_lt⟩)
    exact ⟨p, hp.symm⟩
  · rintro ⟨q, rfl⟩
    have hsub : q.toZFSet ⊆ M.modelOmegaTwo.toZFSet.prod ({∅, {∅}} : ZFSet.{u}) := fun w hw ↦ by
      obtain ⟨x, _, rfl⟩ := CohenCond.mem_toZFSet_iff.mp hw
      exact ZFSet.pair_mem_prod.mpr ⟨x.1.2, boolToZF_mem_twoSet x.2⟩
    have hpf : ZFSet.IsPartialFunc q.toZFSet :=
      ZFSet.isPartialFunc_iff.mpr (ZFSet.isZFPartialFunc_iff.mp q.toZFSet_isZFPartialFunc)
    have hdomFin : M.IsModelFinite q.toZFSet.dom := by
      refine hZF.isModelFinite_iff_card_lt_aleph0.mpr
        ⟨hZF.stDmMem (q.toZFSet_mem hZF hΩ₂), ?_⟩
      have hsubDom : q.toZFSet.dom ⊆ ZFSet.iUnion fun x : q.dom ↦ {x.1.1} := fun u hu ↦ by
        obtain ⟨v, huv⟩ := ZFSet.mem_dom_iff.mp hu
        obtain ⟨x, hx, hpair⟩ := CohenCond.mem_toZFSet_iff.mp huv
        obtain ⟨rfl, _⟩ := ZFSet.pair_injective hpair
        exact ZFSet.mem_iUnion.mpr ⟨⟨x.1, CohenCond.mem_dom_iff.mpr ⟨x.2, hx⟩⟩,
          ZFSet.mem_singleton.mpr rfl⟩
      refine (ZFSet.card_le_of_subset hsubDom).trans_lt ?_
      apply Cardinal.lift_lt.{u, u + 1}.mp
      rw [← ZFSet.cardinalMk_coe_sort, Cardinal.lift_aleph0]
      have hsurj : Function.Surjective
          (fun x : q.dom ↦ (⟨x.1.1, ZFSet.mem_iUnion.mpr ⟨x, ZFSet.mem_singleton.mpr rfl⟩⟩ :
            ↥(ZFSet.iUnion fun y : q.dom ↦ {y.1.1}))) := by
        rintro ⟨u, hu⟩
        obtain ⟨x, hx⟩ := ZFSet.mem_iUnion.mp hu
        exact ⟨x, Subtype.ext (ZFSet.mem_singleton.mp hx).symm⟩
      exact (Cardinal.mk_le_of_surjective hsurj).trans_lt Cardinal.mk_lt_aleph0
    exact ⟨hsub, q.toZFSet_mem hZF hΩ₂, hpf, hdomFin⟩

/-- The canonical internal Cohen order `M.cohenForcingLe M.modelOmegaTwo.toZFSet` coincides with
`cohenLeSet M` for every transitive `ZF`-model `M` containing `M.modelOmegaTwo.toZFSet`. -/
theorem cohenForcingLe_eq_cohenLeSet {M : ZFClass.{u}} (hZF : M.IsZFModel)
    (hΩ₂ : M.modelOmegaTwo.toZFSet ∈ M) :
    M.cohenForcingLe M.modelOmegaTwo.toZFSet = cohenLeSet M := by
  ext z
  rw [ZFClass.cohenForcingLe_def, ZFSet.mem_sep, ZFSet.mem_prod,
    cohenForcingPoset_eq_cohenPSet hZF hΩ₂, mem_cohenLeSet_iff hZF hΩ₂]
  constructor
  · rintro ⟨⟨q', hq', p', hp', hEq⟩, q, p, hqp, hsub⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective (hEq.symm.trans hqp)
    obtain ⟨q₀, hq₀⟩ := (mem_cohenPSet_iff hZF hΩ₂).mp hq'
    obtain ⟨p₀, hp₀⟩ := (mem_cohenPSet_iff hZF hΩ₂).mp hp'
    exact ⟨q₀, p₀, hq₀ ▸ hp₀ ▸ hEq, CohenCond.toZFSet_le_iff.mpr (hq₀ ▸ hp₀ ▸ hsub)⟩
  · rintro ⟨q, p, rfl, hqp⟩
    exact ⟨⟨q.toZFSet, (mem_cohenPSet_iff hZF hΩ₂).mpr ⟨q, rfl⟩,
      p.toZFSet, (mem_cohenPSet_iff hZF hΩ₂).mpr ⟨p, rfl⟩, rfl⟩,
      q.toZFSet, p.toZFSet, rfl, CohenCond.toZFSet_le_iff.mp hqp⟩

/-- In any Cohen generic extension `M[G] = Set.univ` at `M.modelOmegaTwo`, the ambient universe
satisfies `M.modelOmegaTwo = (Cardinal.aleph 2).ord`, `#(OmegaTwoIdx M) = ℵ₂`, and
`Cardinal.continuum = ℵ₂`. -/
theorem modelOmegaTwo_eq_aleph_two_of_cohenExtension_univ {M : ZFClass.{u}} {G : Set ZFSet.{u}}
    (hExt : M.IsCohenExtensionAt M.modelOmegaTwo G) (hUniv : M.genericExtension G = Set.univ) :
    M.modelOmegaTwo = (Cardinal.aleph 2 : Cardinal.{u}).ord ∧
      Cardinal.mk (OmegaTwoIdx M) = Cardinal.aleph 2 ∧
      Cardinal.continuum.{u} = Cardinal.aleph 2 := by
  rw [ZFClass.isCohenExtensionAt_iff] at hExt
  obtain ⟨hM, hCH, hΩ₂M, hGen⟩ := hExt
  have hZF := hM.isZFModel
  rw [cohenForcingPoset_eq_cohenPSet hZF hΩ₂M, cohenForcingLe_eq_cohenLeSet hZF hΩ₂M] at hGen
  obtain ⟨_, _, hω2Eq, hCont⟩ := cohenModel_cardinals_and_continuum hM hCH hGen
  rw [hUniv, ZFClass.modelOmegaTwo_univ] at hω2Eq hCont
  have hω2 : M.modelOmegaTwo = (Cardinal.aleph 2 : Cardinal.{u}).ord := hω2Eq.symm
  have hmk : Cardinal.mk (OmegaTwoIdx M) = Cardinal.aleph 2 := by
    change Cardinal.mk ↥(M.modelOmegaTwo.toZFSet) = Cardinal.aleph 2
    rw [ZFSet.cardinalMk_coe_sort, hω2, Ordinal.card_toZFSet, Cardinal.card_ord,
      Cardinal.lift_aleph]
    simp
  have hcont : Cardinal.continuum.{u} = Cardinal.aleph 2 := by
    rw [ZFClass.hasModelContinuumEq_iff] at hCont
    obtain ⟨_, p, _, hp, _, _, f, _, hf⟩ := hCont
    have hp_eq : p = Ordinal.omega0.toZFSet.powerset := by
      ext z
      rw [hp z, ZFSet.mem_powerset]
      simp
    rw [hp_eq] at hf
    have hcard := ZFSet.card_eq_of_isZFBijection hf
    rw [ZFSet.card_powerset, Ordinal.card_toZFSet, Ordinal.card_omega0,
      Ordinal.card_toZFSet, Cardinal.card_ord, ← Cardinal.continuum] at hcard
    exact hcard
  exact ⟨hω2, hmk, hcont⟩

/-- In the Cohen model (`ZFClass.IsCohenModel`), the continuum has cardinality $\aleph_2$. -/
theorem continuum_eq_aleph_two_of_isCohenModel (hCohen : ZFClass.IsCohenModel.{u}) :
    Cardinal.continuum.{u} = Cardinal.aleph 2 := by
  obtain ⟨M, G, hExt, hUniv⟩ := ZFClass.isCohenModel_iff.mp hCohen
  exact (modelOmegaTwo_eq_aleph_two_of_cohenExtension_univ hExt hUniv).2.2

end PosetEquivalenceAndContinuum

/-! ### 2. Master Cohen Forcing and Internal Combinatorics Collision -/

private lemma exists_nat_of_mem_omega0 {z : ZFSet.{u}} (hz : z ∈ Ordinal.omega0.toZFSet) :
    ∃ n : ℕ, z = (n : Ordinal.{u}).toZFSet := by
  obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hα
  exact ⟨n, rfl⟩

private lemma exists_nat_mem_from_gen {M : ZFClass.{u}} {G : Set ZFSet.{u}}
    (hM : M.IsZFCModel) (hΩ₂M : M.modelOmegaTwo.toZFSet ∈ M)
    (hGen : M.IsGenericFilter (cohenPSet M) (cohenLeSet M) ∅ G)
    (hUniv : M.genericExtension G = Set.univ)
    {P : ℕ → ℕ → Prop} :
    ∃ PDot ∈ M,
      ZFSet.nameVal G PDot = (Ordinal.omega0.toZFSet.prod Ordinal.omega0.toZFSet).sep
        (fun z ↦ ∃ n m : ℕ, P n m ∧
          z = ZFSet.pair (n : Ordinal.{u}).toZFSet (m : Ordinal.{u}).toZFSet) := by
  let hzf := hM.isZFModel; let hrud := hzf.isRudimentaryClosed
  have hωM := hzf.stOmg0_toZFSet_mem
  obtain ⟨hPM, hLeM⟩ := cohenPSet_mem_and_cohenLeSet_mem hzf hΩ₂M
  have hP := isZFForcingPoset_cohen hzf hΩ₂M
  let X := Ordinal.omega0.toZFSet.prod Ordinal.omega0.toZFSet
  have hXM : X ∈ M := hrud.prod_mem hωM hωM
  let PSet := X.sep fun z ↦ ∃ n m : ℕ, P n m ∧
    z = ZFSet.pair (n : Ordinal.{u}).toZFSet (m : Ordinal.{u}).toZFSet
  obtain ⟨τ, hτM, hτVal⟩ := show PSet ∈ M.genericExtension G from hUniv ▸ Set.mem_univ _
  obtain ⟨F, hFFunc, hFVal⟩ := hM.exists_niceSubName hP hPM hLeM hXM hτM
  obtain ⟨_, hFM⟩ := mem_funcSpaceM_iff.mp hFFunc
  refine ⟨niceSubName ∅ X (cohenPSet M) F, hzf.niceSubName_mem hrud.empty_mem hXM hPM hFM, ?_⟩
  ext z
  rw [hFVal G hGen z, hτVal]
  simp only [PSet, ZFSet.mem_sep]
  refine ⟨fun ⟨_, h⟩ ↦ h, fun ⟨hx, h⟩ ↦ ⟨hx, hx, h⟩⟩

private lemma exists_nat_subset_from_gen {M : ZFClass.{u}} {G : Set ZFSet.{u}}
    (hM : M.IsZFCModel) (hΩ₂M : M.modelOmegaTwo.toZFSet ∈ M)
    (hGen : M.IsGenericFilter (cohenPSet M) (cohenLeSet M) ∅ G)
    (hUniv : M.genericExtension G = Set.univ)
    {Z : ℕ → Prop} :
    ∃ ZDot ∈ M,
      ZFSet.nameVal G ZDot = Ordinal.omega0.toZFSet.sep
        (fun z ↦ ∃ m : ℕ, Z m ∧ z = (m : Ordinal.{u}).toZFSet) := by
  let hzf := hM.isZFModel
  have hωM := hzf.stOmg0_toZFSet_mem
  obtain ⟨hPM, hLeM⟩ := cohenPSet_mem_and_cohenLeSet_mem hzf hΩ₂M
  have hP := isZFForcingPoset_cohen hzf hΩ₂M
  let ZSet := Ordinal.omega0.toZFSet.sep fun z ↦ ∃ m : ℕ, Z m ∧ z = (m : Ordinal.{u}).toZFSet
  obtain ⟨τ, hτM, hτVal⟩ := show ZSet ∈ M.genericExtension G from hUniv ▸ Set.mem_univ _
  obtain ⟨F, hFFunc, hFVal⟩ := hM.exists_niceSubName hP hPM hLeM hωM hτM
  obtain ⟨_, hFM⟩ := mem_funcSpaceM_iff.mp hFFunc
  refine ⟨niceSubName ∅ Ordinal.omega0.toZFSet (cohenPSet M) F,
    hzf.niceSubName_mem hzf.isRudimentaryClosed.empty_mem hωM hPM hFM, ?_⟩
  ext z
  rw [hFVal G hGen z, hτVal]
  simp only [ZSet, ZFSet.mem_sep]
  refine ⟨fun ⟨_, h⟩ ↦ h, fun ⟨hx, h⟩ ↦ ⟨hx, hx, h⟩⟩

private noncomputable def lvar {α : Type*} {n : ℕ} (i : Fin n) :
    Language.set.Term (α ⊕ Fin n) :=
  Term.var (Sum.inr i)

private noncomputable def lconst {α : Type*} {n : ℕ} (a : α) :
    Language.set.Term (α ⊕ Fin n) :=
  Term.var (Sum.inl a)

@[simp]
private lemma evalSetTerm_lvar {α : Type*} {n : ℕ} (i : Fin n)
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    evalSetTerm (lvar i) v xs = xs i := rfl

@[simp]
private lemma realize_lvar {N : Type*} [Language.set.Structure N] {α : Type*} {n : ℕ}
    (i : Fin n) (v : α → N) (xs : Fin n → N) :
    (lvar i).realize (Sum.elim v xs) = xs i := rfl

@[simp]
private lemma evalSetTerm_lconst {α : Type*} {n : ℕ} (a : α)
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    evalSetTerm (lconst a) v xs = v a := rfl

@[simp]
private lemma realize_lconst {N : Type*} [Language.set.Structure N] {α : Type*} {n : ℕ}
    (a : α) (v : α → N) (xs : Fin n → N) :
    (lconst a).realize (Sum.elim v xs) = v a := rfl

private noncomputable def natFunTotFormula (cω chDot : Fin 12) : Language.set.Formula (Fin 12) :=
  bdAllIn cω
    ((((Term.var (Sum.inr (Fin.last 1))).bdMem (Term.var (Sum.inl cω))) ⊓
      pairInSetBForm (lvar 0) (lvar 1) (lconst chDot)).ex)

private noncomputable def uImplFormula (cω clow cΓ cU : Fin 12) :
    Language.set.Formula (Fin 12) :=
  bdAllIn cω (bdAllIn cω (bdAllIn cω
    (((natLeBForm (lconst clow) (lvar 1)) ⊓
        (tripleMatchBForm cω cΓ (lvar 0) (lvar 1) (lvar 2))).imp
      (pairInSetBForm (lvar 0) (lvar 2) (lconst cU)))))

private noncomputable def wImplFormula (cω chDot cΓ cW : Fin 12) :
    Language.set.Formula (Fin 12) :=
  bdAllIn cω (bdAllIn cω (bdAllIn cω (bdAllIn cω
    (((pairInSetBForm (lvar 0) (lvar 2) (lconst chDot)) ⊓
        (natLeBForm (lvar 2) (lvar 1)) ⊓
        (tripleMatchBForm cω cΓ (lvar 0) (lvar 1) (lvar 3))).imp
      (pairInSetBForm (lvar 0) (lvar 3) (lconst cW))))))

private noncomputable def zImplFormula (cω cm cΓ₁ cZ : Fin 12) :
    Language.set.Formula (Fin 12) :=
  bdAllIn cω (bdAllIn cω (bdAllIn cω
    (((natLeBForm (lconst cm) (lvar 1)) ⊓
        (tripleMatchBForm cω cΓ₁ (lvar 0) (lvar 1) (lvar 2))).imp
      ((lvar 2).bdMem (lconst cZ)))))

private noncomputable def gammaMatchExistsFormula (cω cΓ₁ : Fin 12) :
    Language.set.Formula (Fin 12) :=
  bdAllIn cω (bdAllIn cω (bdExIn cω (tripleMatchBForm cω cΓ₁ (lvar 0) (lvar 1) (lvar 2))))

private noncomputable def fiveDisjFormula (cω cU₁ cU₂ cW₁ cW₂ cZ : Fin 12) :
    Language.set.Formula (Fin 12) :=
  bdAllIn cω (bdAllIn cω
    (((pairInSetBForm (lvar 0) (lvar 1) (lconst cU₁)) ⊓
      (pairInSetBForm (lvar 0) (lvar 1) (lconst cU₂)) ⊓
      (pairInSetBForm (lvar 0) (lvar 1) (lconst cW₁)) ⊓
      (pairInSetBForm (lvar 0) (lvar 1) (lconst cW₂)) ⊓
      ((lvar 1).bdMem (lconst cZ))).not))

private lemma snoc2_0 {α : Type*} (xs : Fin 0 → α) (a b : α) :
    (Fin.snoc (Fin.snoc xs a) b : Fin 2 → α) 0 = a := by
  simp [Fin.snoc]

private lemma snoc2_1 {α : Type*} (xs : Fin 0 → α) (a b : α) :
    (Fin.snoc (Fin.snoc xs a) b : Fin 2 → α) 1 = b := by
  simp [Fin.snoc]

private lemma snoc3_0 {α : Type*} (xs : Fin 0 → α) (a b c : α) :
    (Fin.snoc (Fin.snoc (Fin.snoc xs a) b) c : Fin 3 → α) 0 = a := by
  simp [Fin.snoc]

private lemma snoc3_1 {α : Type*} (xs : Fin 0 → α) (a b c : α) :
    (Fin.snoc (Fin.snoc (Fin.snoc xs a) b) c : Fin 3 → α) 1 = b := by
  simp [Fin.snoc]

private lemma snoc3_2 {α : Type*} (xs : Fin 0 → α) (a b c : α) :
    (Fin.snoc (Fin.snoc (Fin.snoc xs a) b) c : Fin 3 → α) 2 = c := by
  simp [Fin.snoc]

private lemma snoc4_0 {α : Type*} (xs : Fin 0 → α) (a b c d : α) :
    (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs a) b) c) d : Fin 4 → α) 0 = a := by
  simp [Fin.snoc]

private lemma snoc4_1 {α : Type*} (xs : Fin 0 → α) (a b c d : α) :
    (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs a) b) c) d : Fin 4 → α) 1 = b := by
  simp [Fin.snoc]

private lemma snoc4_2 {α : Type*} (xs : Fin 0 → α) (a b c d : α) :
    (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs a) b) c) d : Fin 4 → α) 2 = c := by
  simp [Fin.snoc]

private lemma snoc4_3 {α : Type*} (xs : Fin 0 → α) (a b c d : α) :
    (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs a) b) c) d : Fin 4 → α) 3 = d := by
  simp [Fin.snoc]

private lemma tripleMatch_realize_nat_eq {M : ZFClass.{u}} {G : Set ZFSet.{u}}
    (hMG : (M.genericExtension G).IsZFModel) (hUniv : M.genericExtension G = Set.univ)
    {c : ℕ → OmegaTwoIdx M → ℕ → ℕ} {γ : ℕ → OmegaTwoIdx M} {Γ : ZFSet.{u}}
    (hΓVal : ∀ z : ZFSet.{u}, z ∈ ZFSet.nameVal G Γ ↔
      ∃ (n l j : ℕ), j < c n (γ n) l ∧
        z = ZFSet.pair (ZFSet.pair (n : Ordinal.{u}).toZFSet (l : Ordinal.{u}).toZFSet)
          (j : Ordinal.{u}).toZFSet)
    {cω cΓ : Fin 12} {k n l c₀ : ℕ} {tn tl tc₀ : Language.set.Term (Fin 12 ⊕ Fin k)}
    {v : Fin 12 → M} {xs : Fin k → M.genericExtension G}
    (hvω : (v cω).1 = ZFSet.checkName ∅ Ordinal.omega0.toZFSet)
    (hvΓ : (v cΓ).1 = Γ) (hOne : (∅ : ZFSet.{u}) ∈ G)
    (htn : (tn.realize (Sum.elim (fun a ↦ (⟨ZFSet.nameVal G (v a).1, ⟨(v a).1, (v a).2, rfl⟩⟩ :
      M.genericExtension G)) xs)).1 = (n : Ordinal.{u}).toZFSet)
    (htl : (tl.realize (Sum.elim (fun a ↦ (⟨ZFSet.nameVal G (v a).1, ⟨(v a).1, (v a).2, rfl⟩⟩ :
      M.genericExtension G)) xs)).1 = (l : Ordinal.{u}).toZFSet)
    (htc₀ : (tc₀.realize (Sum.elim (fun a ↦ (⟨ZFSet.nameVal G (v a).1, ⟨(v a).1, (v a).2, rfl⟩⟩ :
      M.genericExtension G)) xs)).1 = (c₀ : Ordinal.{u}).toZFSet)
    (hreal : (tripleMatchBForm cω cΓ tn tl tc₀).Realize
      (fun a ↦ (⟨ZFSet.nameVal G (v a).1, ⟨(v a).1, (v a).2, rfl⟩⟩ :
        M.genericExtension G)) xs) :
    c₀ = c n (γ n) l := by
  rw [realize_tripleMatchBForm hMG] at hreal
  have hmatch : ∀ j ∈ Ordinal.omega0.toZFSet,
      j ∈ (c₀ : Ordinal.{u}).toZFSet ↔
        ZFSet.pair (ZFSet.pair (n : Ordinal.{u}).toZFSet (l : Ordinal.{u}).toZFSet) j ∈
          ZFSet.nameVal G Γ := fun j hj ↦ by
    have hjM : j ∈ M.genericExtension G := hUniv ▸ Set.mem_univ j
    have h1 := hreal ⟨j, hjM⟩ (by simpa [hvω, ZFSet.nameVal_checkName hOne] using hj)
    simpa [htn, htl, htc₀, hvΓ] using h1
  exact Nat.cast_injective (Ordinal.toZFSet_injective
    (nat_eq_of_gamma_match hΓVal (nat_toZFSet_mem_omega0 c₀) hmatch))

private lemma pfaForces_bdAllIn_nat {M : ZFClass.{u}} (hM : M.IsZFModel)
    (hΩ₂M : M.modelOmegaTwo.toZFSet ∈ M) {s : ZFSet.{u}} (hs : s ∈ cohenPSet M)
    {cω : Fin 12} {k : ℕ} {φ : Language.set.BoundedFormula (Fin 12) (k + 1)}
    {v : Fin 12 → ZFSet.{u}} {xs : Fin k → ZFSet.{u}}
    (hvω : v cω = ZFSet.checkName ∅ Ordinal.omega0.toZFSet)
    (hall : PfaForces M (cohenPSet M) (cohenLeSet M) s (bdAllIn cω φ) v xs) (n : ℕ) :
    PfaForces M (cohenPSet M) (cohenLeSet M) s φ v
      (Fin.snoc xs (ZFSet.checkName ∅ (n : Ordinal.{u}).toZFSet)) := by
  have hP := isZFForcingPoset_cohen hM hΩ₂M
  have hnω := nat_toZFSet_mem_omega0 n
  have hnM := hM.isTransitiveClass.mem_of_mem hM.stOmg0_toZFSet_mem hnω
  have hnChkM := hM.checkName_mem hM.isRudimentaryClosed.empty_mem hnM
  exact pfaForces_bdAllIn_elim hP cω hall hnChkM
    (by rw [hvω]; exact (forcesMem_checkName_iff hP hs).mpr hnω)

private lemma decide_natFun_from_totFormula {M : ZFClass.{u}}
    (hM : M.IsZFCModel) (hΩ₂M : M.modelOmegaTwo.toZFSet ∈ M)
    {pCond : CohenCond (OmegaTwoIdx M)} {cω chDot : Fin 12}
    {v : Fin 12 → ZFSet.{u}} (hvω : v cω = ZFSet.checkName ∅ Ordinal.omega0.toZFSet)
    (hpTot : PfaForces M (cohenPSet M) (cohenLeSet M) pCond.toZFSet
      (natFunTotFormula cω chDot) v default)
    {R : Set (OmegaTwoIdx M)} (hhSupp : HasSupport R (v chDot))
    {p₀ : CohenCond (OmegaTwoIdx M)} (hp₀le : p₀ ≤ pCond) (n : ℕ) :
    ∃ q : CohenCond (OmegaTwoIdx M), ∃ k : ℕ,
      q ≤ p₀ ∧ ((q.dom : Set (OmegaTwoIdx M)) \ (p₀.dom : Set (OmegaTwoIdx M)) ⊆ R) ∧
      ForcesMem (cohenPSet M) (cohenLeSet M) q.toZFSet
        (ZFSet.checkName ∅ (ZFSet.pair (n : Ordinal.{u}).toZFSet (k : Ordinal.{u}).toZFSet))
        (v chDot) := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass
  let hrud := hzf.isRudimentaryClosed
  have hP := isZFForcingPoset_cohen hzf hΩ₂M
  have hp₀P : p₀.toZFSet ∈ cohenPSet M := (mem_cohenPSet_iff hzf hΩ₂M).mpr ⟨p₀, rfl⟩
  have hp₀p : ZFSet.pair p₀.toZFSet pCond.toZFSet ∈ cohenLeSet M :=
    (pair_mem_cohenLeSet_iff hzf hΩ₂M).mpr ⟨p₀, pCond, rfl, rfl, hp₀le⟩
  have hnω := nat_toZFSet_mem_omega0 n
  have hnM := htr.mem_of_mem hzf.stOmg0_toZFSet_mem hnω
  have hpTot' := hpTot.mono hP hp₀P hp₀p
  rw [natFunTotFormula] at hpTot'
  have hex := pfaForces_bdAllIn_nat hzf hΩ₂M hp₀P hvω hpTot' n
  rw [pfa_ex_iff] at hex
  obtain ⟨r₁Z, hr₁P, hr₁p₀, τ, _, hinf⟩ := hex.2 p₀.toZFSet hp₀P (hP.2.2.1 p₀.toZFSet hp₀P)
  rw [pfa_inf_iff hP, pfa_bdMem, evalSetTerm_var_inr, Fin.snoc_last, evalSetTerm_var_inl,
    hvω] at hinf
  obtain ⟨r₂Z, hr₂P, hr₂r₁, y, hyω, hτEq⟩ :=
    forcesMem_checkName_left hinf.1 r₁Z hr₁P (hP.2.2.1 r₁Z hr₁P)
  obtain ⟨k, rfl⟩ := exists_nat_of_mem_omega0 hyω
  have hkM := htr.mem_of_mem hzf.stOmg0_toZFSet_mem hyω
  let xs₂ : Fin 2 → ZFSet.{u} :=
    Fin.snoc (Fin.snoc (default : Fin 0 → ZFSet.{u})
      (ZFSet.checkName ∅ (n : Ordinal.{u}).toZFSet)) (ZFSet.checkName ∅ (k : Ordinal.{u}).toZFSet)
  have hpairF := PfaForces.congr_eq hP (v' := v) (xs' := xs₂) (fun _ ↦ forcesEq_refl hP hr₂P)
    (fun i ↦ Fin.lastCases (by simp only [xs₂, Fin.snoc_last]; exact hτEq)
      (fun j ↦ by simp only [xs₂, Fin.snoc_castSucc]; exact forcesEq_refl hP hr₂P) i)
    (hinf.2.mono hP hr₂P hr₂r₁)
  rw [forces_pairInSetBForm_checkName_iff hzf hP hrud.empty_mem hnM hkM hr₂P _ _ _ _ _
    (by simp [xs₂, Fin.snoc]) (by simp [xs₂, Fin.snoc])] at hpairF
  simp only [evalSetTerm_lconst] at hpairF
  obtain ⟨r₂, rfl⟩ := (mem_cohenPSet_iff hzf hΩ₂M).mp hr₂P
  have hr₂p₀ : r₂ ≤ p₀ := (pair_mem_cohenLeSet_iff hzf hΩ₂M).mp
    (hP.2.2.2.1 r₂.toZFSet hr₂P r₁Z hr₁P p₀.toZFSet hp₀P hr₂r₁ hr₁p₀) |>.elim
    fun q' hrest ↦ hrest.elim fun p' hq' ↦
      CohenCond.toZFSet_injective hq'.1 ▸ CohenCond.toZFSet_injective hq'.2.1 ▸ hq'.2.2
  obtain ⟨q, hqp₀, hqdom, hqmem⟩ := exists_decide_natFun_small_dom' hM hhSupp n k hr₂p₀ hpairF
  exact ⟨q, k, hqp₀, hqdom, hqmem⟩

/-- **Master Cohen Forcing and Internal Combinatorics Collision Theorem**
(forcing and set-theoretic core of Proposition `\label{non-compact}`, `main.tex:755-958`):
in any Cohen generic extension $M[G] = V$ over a transitive model $M \models \mathrm{ZFC} +
\mathsf{CH}$ by $\mathrm{Fn}^M((\omega_2)^M, 2)$, given any family
`c : ℕ → OmegaTwoIdx M → ℕ → ℕ` and any map `hOfSeq : (ℕ → OmegaTwoIdx M) → ℕ → ℕ`, there exist
pointwise distinct sequences `γ₁, γ₂ : ℕ → OmegaTwoIdx M` colliding simultaneously across all
5 family predicates `U₁, U₂, W₁, W₂, Z` above any threshold `m : ℕ`. -/
theorem exists_cohen_combinatorial_pair
    {M : ZFClass.{u}} {G : Set ZFSet.{u}}
    (hExt : M.IsCohenExtensionAt M.modelOmegaTwo G)
    (hUniv : M.genericExtension G = Set.univ)
    (c : ℕ → OmegaTwoIdx M → ℕ → ℕ)
    (hOfSeq : (ℕ → OmegaTwoIdx M) → ℕ → ℕ) :
    ∃ γ₁ γ₂ : ℕ → OmegaTwoIdx M,
      (∀ n : ℕ, γ₁ n ≠ γ₂ n) ∧
      ∀ (m : ℕ) (U₁ U₂ W₁ W₂ : ℕ → ℕ → Prop) (Z : ℕ → Prop),
        (∀ n l : ℕ, 99 < l → U₁ n (c n (γ₁ n) l)) →
        (∀ n l : ℕ, 99 < l → U₂ n (c n (γ₂ n) l)) →
        (∀ n l : ℕ, hOfSeq γ₁ n ≤ l → W₁ n (c n (γ₁ n) l)) →
        (∀ n l : ℕ, hOfSeq γ₂ n ≤ l → W₂ n (c n (γ₂ n) l)) →
        (∀ n l : ℕ, m ≤ l → Z (c n (γ₁ n) l)) →
        ∃ n c₀ : ℕ, U₁ n c₀ ∧ U₂ n c₀ ∧ W₁ n c₀ ∧ W₂ n c₀ ∧ Z c₀ := by
  classical
  rw [ZFClass.isCohenExtensionAt_iff] at hExt
  obtain ⟨hM, hCH, hΩ₂M, hGen⟩ := hExt
  have hzf := hM.isZFModel; have htr := hzf.isTransitiveClass
  have hrud := hzf.isRudimentaryClosed
  rw [cohenForcingPoset_eq_cohenPSet hzf hΩ₂M, cohenForcingLe_eq_cohenLeSet hzf hΩ₂M] at hGen
  let Ω0 := Ordinal.omega0.toZFSet; let Ω2 := M.modelOmegaTwo.toZFSet
  have hωM : Ω0 ∈ M := hzf.stOmg0_toZFSet_mem
  obtain ⟨hPM, hLeM⟩ := cohenPSet_mem_and_cohenLeSet_mem hzf hΩ₂M
  have hP := isZFForcingPoset_cohen hzf hΩ₂M
  have h0M : (∅ : ZFSet.{u}) ∈ M := hrud.empty_mem
  have hChckωM : ZFSet.checkName ∅ Ω0 ∈ M := hzf.stChckNam_mem h0M hωM
  obtain ⟨F_big, _, CurryF, _, vDotAll, hvDotAllM, Sfam, hSfamM,
      _, hvDotAllFunc, hSfamFunc, hCurryF_iff, hvDotAll_eq, hF_big_val,
      hSfamCnt, hvDotAllSupp⟩ :=
    build_vDot_Sfam hM hΩ₂M hGen hUniv c
  have hBuildV : ∀ n : ℕ, ∃ fn ∈ M,
      ZFSet.IsFunc (Ω2.prod Ω0) (M.powersetIn ((checkNameOmegaSet.{u}).prod (cohenPSet M))) fn ∧
      ∀ α ∈ Ω2, ∀ l ∈ Ω0,
        ZFSet.zfApp fn (ZFSet.pair α l) =
          ZFSet.zfApp vDotAll (ZFSet.pair (ZFSet.pair (n : Ordinal.{u}).toZFSet α) l) :=
    fun n ↦ build_restricted_vDotFam hM hΩ₂M hvDotAllM hvDotAllFunc (nat_toZFSet_mem_omega0 n)
      hΩ₂M Subset.rfl
  let vDotFam : ℕ → ZFSet.{u} := fun n ↦ Classical.choose (hBuildV n)
  have hvDotFam_app : ∀ (n : ℕ) (α : OmegaTwoIdx M) (l : ℕ),
      ZFSet.zfApp (vDotFam n) (ZFSet.pair α.1 (l : Ordinal.{u}).toZFSet) =
        ZFSet.zfApp vDotAll (ZFSet.pair (ZFSet.pair (n : Ordinal.{u}).toZFSet α.1)
          (l : Ordinal.{u}).toZFSet) :=
    fun n α l ↦ (Classical.choose_spec (hBuildV n)).2.2 α.1 α.2 _ (nat_toZFSet_mem_omega0 l)
  obtain ⟨Afam, hAfamM, Δfam, hΔfamM, γFam, hγFamM, hAfamFunc, hΔfamFunc, hγFamFunc,
      hADelta, hAfamInv, hγMem, hγPetDisj, hγDisj⟩ :=
    exists_delta_involution_seqs hM hCH hΩ₂M hSfamM hvDotAllM hSfamFunc hSfamCnt
      hvDotAllFunc hvDotAllSupp vDotFam hvDotFam_app
  let γSeq : OmegaTwoIdx M → ℕ → OmegaTwoIdx M := fun ζ n ↦
    ⟨ZFSet.zfApp (ZFSet.zfApp γFam ζ.1) (n : Ordinal.{u}).toZFSet,
      zfApp_mem_of_isFunc (mem_funcSpaceIn_iff.mp (zfApp_mem_of_isFunc hγFamFunc ζ.2)).2
        (nat_toZFSet_mem_omega0 n)⟩
  obtain ⟨ξ, η, hξηNe, hDotξ, hDotη, Rξ, Rη, hhDotξM, hhDotηM, _, _,
      hSupp_hξ, hSupp_hη, hhDotξVal, hhDotηVal, hCross_ξη, hCross_ηξ⟩ :=
    exists_hDot_and_crossDisjoint_pair hM hCH hΩ₂M hGen hUniv hSfamM hΔfamM hγFamM
      hSfamFunc hSfamCnt hΔfamFunc hγFamFunc hγPetDisj hOfSeq
  let γ₁ : ℕ → OmegaTwoIdx M := γSeq ξ
  let γ₂ : ℕ → OmegaTwoIdx M := γSeq η
  have hγ₁_ne_γ₂ : ∀ n : ℕ, γ₁ n ≠ γ₂ n := fun n hEq ↦
    (hγDisj ξ.1 ξ.2 η.1 η.2 (fun h ↦ hξηNe (Subtype.ext h))).2
      (n : Ordinal.{u}).toZFSet (nat_toZFSet_mem_omega0 n)
      (n : Ordinal.{u}).toZFSet (nat_toZFSet_mem_omega0 n) (congrArg Subtype.val hEq)
  let gξ := ZFSet.zfApp γFam ξ.1
  let gη := ZFSet.zfApp γFam η.1
  obtain ⟨hgξM, hgξFunc⟩ := mem_funcSpaceIn_iff.mp (zfApp_mem_of_isFunc hγFamFunc ξ.2)
  obtain ⟨hgηM, hgηFunc⟩ := mem_funcSpaceIn_iff.mp (zfApp_mem_of_isFunc hγFamFunc η.2)
  obtain ⟨Γ₁, hΓ₁M, _, hΓ₁Iff, hΓ₁Sub⟩ :=
    build_gamma_from_vDotAll hM hΩ₂M hvDotAllM hgξM hvDotAllFunc hgξFunc
  obtain ⟨Γ₂, hΓ₂M, _, hΓ₂Iff, hΓ₂Sub⟩ :=
    build_gamma_from_vDotAll hM hΩ₂M hvDotAllM hgηM hvDotAllFunc hgηFunc
  have hvVal : ∀ (n : ℕ) (α : OmegaTwoIdx M) (l : ℕ),
      ZFSet.nameVal G (ZFSet.zfApp vDotAll (ZFSet.pair (ZFSet.pair (n : Ordinal.{u}).toZFSet α.1)
        (l : Ordinal.{u}).toZFSet)) = (c n α l : Ordinal.{u}).toZFSet :=
    nameVal_vDotAll_eq hGen hCurryF_iff hvDotAll_eq hF_big_val
  have hΓ₁Val := nameVal_build_gamma hGen hvDotAllFunc (fun _ ↦ rfl) hΓ₁Iff hΓ₁Sub
    (fun n l ↦ hvVal n (γ₁ n) l)
  have hΓ₂Val := nameVal_build_gamma hGen hvDotAllFunc (fun _ ↦ rfl) hΓ₂Iff hΓ₂Sub
    (fun n l ↦ hvVal n (γ₂ n) l)
  refine ⟨γ₁, γ₂, hγ₁_ne_γ₂, fun m U₁ U₂ W₁ W₂ Z hU₁ hU₂ hW₁ hW₂ hZ ↦ ?_⟩
  by_contra hNo
  push Not at hNo
  obtain ⟨UDot₁, hUDot₁M, hUDot₁Val⟩ := exists_nat_mem_from_gen hM hΩ₂M hGen hUniv (P := U₁)
  obtain ⟨UDot₂, hUDot₂M, hUDot₂Val⟩ := exists_nat_mem_from_gen hM hΩ₂M hGen hUniv (P := U₂)
  obtain ⟨WDot₁, hWDot₁M, hWDot₁Val⟩ := exists_nat_mem_from_gen hM hΩ₂M hGen hUniv (P := W₁)
  obtain ⟨WDot₂, hWDot₂M, hWDot₂Val⟩ := exists_nat_mem_from_gen hM hΩ₂M hGen hUniv (P := W₂)
  obtain ⟨ZDot, hZDotM, hZDotVal⟩ := exists_nat_subset_from_gen hM hΩ₂M hGen hUniv (Z := Z)
  let Chkω : M := ⟨ZFSet.checkName ∅ Ω0, hChckωM⟩
  let Chk100 : M := ⟨ZFSet.checkName ∅ (100 : Ordinal.{u}).toZFSet,
    hzf.stChckNam_mem h0M (htr.mem_of_mem hωM (nat_toZFSet_mem_omega0 100))⟩
  let Chkm : M := ⟨ZFSet.checkName ∅ (m : Ordinal.{u}).toZFSet,
    hzf.stChckNam_mem h0M (htr.mem_of_mem hωM (nat_toZFSet_mem_omega0 m))⟩
  let vM : Fin 12 → M :=
    ![Chkω, Chk100, Chkm, ⟨hDotξ, hhDotξM⟩, ⟨hDotη, hhDotηM⟩,
      ⟨UDot₁, hUDot₁M⟩, ⟨UDot₂, hUDot₂M⟩, ⟨WDot₁, hWDot₁M⟩, ⟨WDot₂, hWDot₂M⟩,
      ⟨ZDot, hZDotM⟩, ⟨Γ₁, hΓ₁M⟩, ⟨Γ₂, hΓ₂M⟩]
  let Φ₁ := natFunTotFormula 0 3 ⊓ natFunTotFormula 0 4
  let Φ₂ := uImplFormula 0 1 10 5 ⊓ uImplFormula 0 1 11 6
  let Φ₃ := wImplFormula 0 3 10 7 ⊓ wImplFormula 0 4 11 8
  let Φ₄ := zImplFormula 0 2 10 9 ⊓ gammaMatchExistsFormula 0 10
  let Φ : Language.set.Formula (Fin 12) :=
    ((Φ₁ ⊓ Φ₂) ⊓ (Φ₃ ⊓ Φ₄)) ⊓ fiveDisjFormula 0 5 6 7 8 9
  have hMG : (M.genericExtension G).IsZFModel :=
    ZFClass.genericExtension_isZFModel hzf hP hPM hLeM hGen
  let vExt : Fin 12 → M.genericExtension G := fun a ↦
    ⟨ZFSet.nameVal G (vM a).1, ⟨(vM a).1, (vM a).2, rfl⟩⟩
  have hOne : (∅ : ZFSet.{u}) ∈ G := hGen.2.1
  have hvω : (vExt 0).1 = Ω0 := ZFSet.nameVal_checkName hOne Ω0
  have hv100 : (vExt 1).1 = (100 : Ordinal.{u}).toZFSet := ZFSet.nameVal_checkName hOne _
  have hvm : (vExt 2).1 = (m : Ordinal.{u}).toZFSet := ZFSet.nameVal_checkName hOne _
  have hv10 : (vM 10).1 = Γ₁ := rfl
  have hv11 : (vM 11).1 = Γ₂ := rfl
  have hReal_totξ : (natFunTotFormula 0 3).Realize vExt := by
    unfold Formula.Realize
    rw [natFunTotFormula, realize_bdAllIn]
    intro a ha
    obtain ⟨n, hn⟩ := exists_nat_of_mem_omega0 (hvω ▸ ha)
    let k := hOfSeq γ₁ n
    simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf]
    refine ⟨⟨(k : Ordinal.{u}).toZFSet, hUniv ▸ Set.mem_univ _⟩, ?_, ?_⟩
    · rw [Term.realize_bdMem, ZFClass.relMap_memSymb]
      simp only [Term.realize_var, Sum.elim_inr, Fin.snoc_last, Sum.elim_inl,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hvω]
      exact nat_toZFSet_mem_omega0 k
    · rw [realize_pairInSetBForm hMG]
      simp only [realize_lvar, realize_lconst, snoc2_0, snoc2_1]
      change ZFSet.pair a.1 (k : Ordinal.{u}).toZFSet ∈ ZFSet.nameVal G hDotξ
      rw [hn, hhDotξVal, ZFSet.mem_sep]
      exact ⟨ZFSet.pair_mem_prod.mpr ⟨nat_toZFSet_mem_omega0 n, nat_toZFSet_mem_omega0 k⟩,
        n, rfl⟩
  have hReal_totη : (natFunTotFormula 0 4).Realize vExt := by
    unfold Formula.Realize
    rw [natFunTotFormula, realize_bdAllIn]
    intro a ha
    obtain ⟨n, hn⟩ := exists_nat_of_mem_omega0 (hvω ▸ ha)
    let k := hOfSeq γ₂ n
    simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf]
    refine ⟨⟨(k : Ordinal.{u}).toZFSet, hUniv ▸ Set.mem_univ _⟩, ?_, ?_⟩
    · rw [Term.realize_bdMem, ZFClass.relMap_memSymb]
      simp only [Term.realize_var, Sum.elim_inr, Fin.snoc_last, Sum.elim_inl,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hvω]
      exact nat_toZFSet_mem_omega0 k
    · rw [realize_pairInSetBForm hMG]
      simp only [realize_lvar, realize_lconst, snoc2_0, snoc2_1]
      change ZFSet.pair a.1 (k : Ordinal.{u}).toZFSet ∈ ZFSet.nameVal G hDotη
      rw [hn, hhDotηVal, ZFSet.mem_sep]
      exact ⟨ZFSet.pair_mem_prod.mpr ⟨nat_toZFSet_mem_omega0 n, nat_toZFSet_mem_omega0 k⟩,
        n, rfl⟩
  have hReal_u1 : (uImplFormula 0 1 10 5).Realize vExt := by
    unfold Formula.Realize
    rw [uImplFormula, realize_bdAllIn]
    intro a ha; obtain ⟨n, hn⟩ := exists_nat_of_mem_omega0 (hvω ▸ ha)
    rw [realize_bdAllIn]
    intro b hb; obtain ⟨l, hl⟩ := exists_nat_of_mem_omega0 (hvω ▸ hb)
    rw [realize_bdAllIn]
    intro c₀ hc₀; obtain ⟨c₀N, hc₀E⟩ := exists_nat_of_mem_omega0 (hvω ▸ hc₀)
    rw [BoundedFormula.realize_imp, BoundedFormula.realize_inf]
    rintro ⟨h100, hmatch⟩
    have hle : 100 ≤ l := (realize_natLeBForm _ _ _ _
      (by simpa using hv100) (by rw [realize_lvar, snoc3_1, hl])).mp h100
    have hc₀Eq := tripleMatch_realize_nat_eq hMG hUniv hΓ₁Val rfl hv10 hOne
      (by rw [realize_lvar, snoc3_0, hn]) (by rw [realize_lvar, snoc3_1, hl])
      (by rw [realize_lvar, snoc3_2, hc₀E]) hmatch
    rw [realize_pairInSetBForm hMG]
    simp only [realize_lvar, realize_lconst, snoc3_0, snoc3_2]
    change ZFSet.pair a.1 c₀.1 ∈ ZFSet.nameVal G UDot₁
    rw [hn, hc₀E, hUDot₁Val, ZFSet.mem_sep]
    exact ⟨ZFSet.pair_mem_prod.mpr ⟨nat_toZFSet_mem_omega0 n, nat_toZFSet_mem_omega0 c₀N⟩,
      n, c₀N, hc₀Eq ▸ hU₁ n l (by omega), rfl⟩
  have hReal_u2 : (uImplFormula 0 1 11 6).Realize vExt := by
    unfold Formula.Realize
    rw [uImplFormula, realize_bdAllIn]
    intro a ha; obtain ⟨n, hn⟩ := exists_nat_of_mem_omega0 (hvω ▸ ha)
    rw [realize_bdAllIn]
    intro b hb; obtain ⟨l, hl⟩ := exists_nat_of_mem_omega0 (hvω ▸ hb)
    rw [realize_bdAllIn]
    intro c₀ hc₀; obtain ⟨c₀N, hc₀E⟩ := exists_nat_of_mem_omega0 (hvω ▸ hc₀)
    rw [BoundedFormula.realize_imp, BoundedFormula.realize_inf]
    rintro ⟨h100, hmatch⟩
    have hle : 100 ≤ l := (realize_natLeBForm _ _ _ _
      (by simpa using hv100) (by rw [realize_lvar, snoc3_1, hl])).mp h100
    have hc₀Eq := tripleMatch_realize_nat_eq hMG hUniv hΓ₂Val rfl hv11 hOne
      (by rw [realize_lvar, snoc3_0, hn]) (by rw [realize_lvar, snoc3_1, hl])
      (by rw [realize_lvar, snoc3_2, hc₀E]) hmatch
    rw [realize_pairInSetBForm hMG]
    simp only [realize_lvar, realize_lconst, snoc3_0, snoc3_2]
    change ZFSet.pair a.1 c₀.1 ∈ ZFSet.nameVal G UDot₂
    rw [hn, hc₀E, hUDot₂Val, ZFSet.mem_sep]
    exact ⟨ZFSet.pair_mem_prod.mpr ⟨nat_toZFSet_mem_omega0 n, nat_toZFSet_mem_omega0 c₀N⟩,
      n, c₀N, hc₀Eq ▸ hU₂ n l (by omega), rfl⟩
  have hReal_w1 : (wImplFormula 0 3 10 7).Realize vExt := by
    unfold Formula.Realize
    rw [wImplFormula, realize_bdAllIn]
    intro a ha; obtain ⟨n, hn⟩ := exists_nat_of_mem_omega0 (hvω ▸ ha)
    rw [realize_bdAllIn]
    intro b hb; obtain ⟨l, hl⟩ := exists_nat_of_mem_omega0 (hvω ▸ hb)
    rw [realize_bdAllIn]
    intro d hd; obtain ⟨k, hk⟩ := exists_nat_of_mem_omega0 (hvω ▸ hd)
    rw [realize_bdAllIn]
    intro c₀ hc₀; obtain ⟨c₀N, hc₀E⟩ := exists_nat_of_mem_omega0 (hvω ▸ hc₀)
    rw [BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_inf]
    rintro ⟨⟨hmemH, hkl⟩, hmatch⟩
    rw [realize_pairInSetBForm hMG] at hmemH
    simp only [realize_lvar, realize_lconst, snoc4_0, snoc4_2] at hmemH
    change ZFSet.pair a.1 d.1 ∈ ZFSet.nameVal G hDotξ at hmemH
    rw [hn, hk, hhDotξVal, ZFSet.mem_sep] at hmemH
    obtain ⟨_, n', hEq⟩ := hmemH
    obtain ⟨en, ek⟩ := ZFSet.pair_injective hEq
    have hn' : n = n' := Nat.cast_injective (Ordinal.toZFSet_injective en)
    have hkEq : k = hOfSeq γ₁ n := hn' ▸ Nat.cast_injective (Ordinal.toZFSet_injective ek)
    have hle : k ≤ l := (realize_natLeBForm _ _ _ _
      (by rw [realize_lvar, snoc4_2, hk]) (by rw [realize_lvar, snoc4_1, hl])).mp hkl
    have hc₀Eq := tripleMatch_realize_nat_eq hMG hUniv hΓ₁Val rfl hv10 hOne
      (by rw [realize_lvar, snoc4_0, hn]) (by rw [realize_lvar, snoc4_1, hl])
      (by rw [realize_lvar, snoc4_3, hc₀E]) hmatch
    rw [realize_pairInSetBForm hMG]
    simp only [realize_lvar, realize_lconst, snoc4_0, snoc4_3]
    change ZFSet.pair a.1 c₀.1 ∈ ZFSet.nameVal G WDot₁
    rw [hn, hc₀E, hWDot₁Val, ZFSet.mem_sep]
    exact ⟨ZFSet.pair_mem_prod.mpr ⟨nat_toZFSet_mem_omega0 n, nat_toZFSet_mem_omega0 c₀N⟩,
      n, c₀N, hc₀Eq ▸ hW₁ n l (hkEq ▸ hle), rfl⟩
  have hReal_w2 : (wImplFormula 0 4 11 8).Realize vExt := by
    unfold Formula.Realize
    rw [wImplFormula, realize_bdAllIn]
    intro a ha; obtain ⟨n, hn⟩ := exists_nat_of_mem_omega0 (hvω ▸ ha)
    rw [realize_bdAllIn]
    intro b hb; obtain ⟨l, hl⟩ := exists_nat_of_mem_omega0 (hvω ▸ hb)
    rw [realize_bdAllIn]
    intro d hd; obtain ⟨k, hk⟩ := exists_nat_of_mem_omega0 (hvω ▸ hd)
    rw [realize_bdAllIn]
    intro c₀ hc₀; obtain ⟨c₀N, hc₀E⟩ := exists_nat_of_mem_omega0 (hvω ▸ hc₀)
    rw [BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_inf]
    rintro ⟨⟨hmemH, hkl⟩, hmatch⟩
    rw [realize_pairInSetBForm hMG] at hmemH
    simp only [realize_lvar, realize_lconst, snoc4_0, snoc4_2] at hmemH
    change ZFSet.pair a.1 d.1 ∈ ZFSet.nameVal G hDotη at hmemH
    rw [hn, hk, hhDotηVal, ZFSet.mem_sep] at hmemH
    obtain ⟨_, n', hEq⟩ := hmemH
    obtain ⟨en, ek⟩ := ZFSet.pair_injective hEq
    have hn' : n = n' := Nat.cast_injective (Ordinal.toZFSet_injective en)
    have hkEq : k = hOfSeq γ₂ n := hn' ▸ Nat.cast_injective (Ordinal.toZFSet_injective ek)
    have hle : k ≤ l := (realize_natLeBForm _ _ _ _
      (by rw [realize_lvar, snoc4_2, hk]) (by rw [realize_lvar, snoc4_1, hl])).mp hkl
    have hc₀Eq := tripleMatch_realize_nat_eq hMG hUniv hΓ₂Val rfl hv11 hOne
      (by rw [realize_lvar, snoc4_0, hn]) (by rw [realize_lvar, snoc4_1, hl])
      (by rw [realize_lvar, snoc4_3, hc₀E]) hmatch
    rw [realize_pairInSetBForm hMG]
    simp only [realize_lvar, realize_lconst, snoc4_0, snoc4_3]
    change ZFSet.pair a.1 c₀.1 ∈ ZFSet.nameVal G WDot₂
    rw [hn, hc₀E, hWDot₂Val, ZFSet.mem_sep]
    exact ⟨ZFSet.pair_mem_prod.mpr ⟨nat_toZFSet_mem_omega0 n, nat_toZFSet_mem_omega0 c₀N⟩,
      n, c₀N, hc₀Eq ▸ hW₂ n l (hkEq ▸ hle), rfl⟩
  have hReal_z : (zImplFormula 0 2 10 9).Realize vExt := by
    unfold Formula.Realize
    rw [zImplFormula, realize_bdAllIn]
    intro a ha; obtain ⟨n, hn⟩ := exists_nat_of_mem_omega0 (hvω ▸ ha)
    rw [realize_bdAllIn]
    intro b hb; obtain ⟨l, hl⟩ := exists_nat_of_mem_omega0 (hvω ▸ hb)
    rw [realize_bdAllIn]
    intro c₀ hc₀; obtain ⟨c₀N, hc₀E⟩ := exists_nat_of_mem_omega0 (hvω ▸ hc₀)
    rw [BoundedFormula.realize_imp, BoundedFormula.realize_inf]
    rintro ⟨hmle, hmatch⟩
    have hle : m ≤ l := (realize_natLeBForm _ _ _ _
      (by simpa using hvm) (by rw [realize_lvar, snoc3_1, hl])).mp hmle
    have hc₀Eq := tripleMatch_realize_nat_eq hMG hUniv hΓ₁Val rfl hv10 hOne
      (by rw [realize_lvar, snoc3_0, hn]) (by rw [realize_lvar, snoc3_1, hl])
      (by rw [realize_lvar, snoc3_2, hc₀E]) hmatch
    rw [Term.realize_bdMem]
    simp only [realize_lvar, realize_lconst, snoc3_2]
    change c₀.1 ∈ ZFSet.nameVal G ZDot
    rw [hc₀E, hZDotVal, ZFSet.mem_sep]
    exact ⟨nat_toZFSet_mem_omega0 c₀N, c₀N, hc₀Eq ▸ hZ n l hle, rfl⟩
  have hReal_gamEx : (gammaMatchExistsFormula 0 10).Realize vExt := by
    unfold Formula.Realize
    rw [gammaMatchExistsFormula, realize_bdAllIn]
    intro a ha; obtain ⟨n, hn⟩ := exists_nat_of_mem_omega0 (hvω ▸ ha)
    rw [realize_bdAllIn]
    intro b hb; obtain ⟨l, hl⟩ := exists_nat_of_mem_omega0 (hvω ▸ hb)
    rw [realize_bdExIn]
    let c₀N := c n (γ₁ n) l
    refine ⟨⟨(c₀N : Ordinal.{u}).toZFSet, hUniv ▸ Set.mem_univ _⟩,
      by rw [hvω]; exact nat_toZFSet_mem_omega0 c₀N, ?_⟩
    rw [realize_tripleMatchBForm hMG]
    intro j hj
    have hjω : j.1 ∈ Ω0 := by simpa [hvω] using hj
    obtain ⟨jN, hjE⟩ := exists_nat_of_mem_omega0 hjω
    simp only [realize_lvar, snoc3_0, snoc3_1, snoc3_2]
    change j.1 ∈ (c₀N : Ordinal.{u}).toZFSet ↔
      ZFSet.pair (ZFSet.pair a.1 b.1) j.1 ∈ ZFSet.nameVal G Γ₁
    rw [hn, hl, hjE, hΓ₁Val]
    constructor
    · intro hjc
      obtain ⟨k, hk, hkE⟩ := mem_nat_toZFSet_iff.mp hjc
      exact ⟨n, l, jN, Nat.cast_injective (Ordinal.toZFSet_injective hkE) ▸ hk, rfl⟩
    · rintro ⟨n', l', j', hjlt, hEq⟩
      obtain ⟨e1, ej⟩ := ZFSet.pair_injective hEq
      obtain ⟨en, el⟩ := ZFSet.pair_injective e1
      have hn' : n = n' := Nat.cast_injective (Ordinal.toZFSet_injective en)
      have hl' : l = l' := Nat.cast_injective (Ordinal.toZFSet_injective el)
      have hj' : jN = j' := Nat.cast_injective (Ordinal.toZFSet_injective ej)
      subst hn' hl' hj'
      exact mem_nat_toZFSet_iff.mpr ⟨jN, hjlt, rfl⟩
  have hReal_disj : (fiveDisjFormula 0 5 6 7 8 9).Realize vExt := by
    unfold Formula.Realize
    rw [fiveDisjFormula, realize_bdAllIn]
    intro a ha; obtain ⟨n, hn⟩ := exists_nat_of_mem_omega0 (hvω ▸ ha)
    rw [realize_bdAllIn]
    intro b hb; obtain ⟨c₀N, hc₀E⟩ := exists_nat_of_mem_omega0 (hvω ▸ hb)
    rw [BoundedFormula.realize_not, BoundedFormula.realize_inf, BoundedFormula.realize_inf,
      BoundedFormula.realize_inf, BoundedFormula.realize_inf]
    rintro ⟨⟨⟨⟨hu1, hu2⟩, hw1⟩, hw2⟩, hz⟩
    rw [realize_pairInSetBForm hMG] at hu1 hu2 hw1 hw2
    rw [Term.realize_bdMem] at hz
    simp only [realize_lvar, realize_lconst, snoc2_0, snoc2_1] at hu1 hu2 hw1 hw2 hz
    change ZFSet.pair a.1 b.1 ∈ ZFSet.nameVal G UDot₁ at hu1
    change ZFSet.pair a.1 b.1 ∈ ZFSet.nameVal G UDot₂ at hu2
    change ZFSet.pair a.1 b.1 ∈ ZFSet.nameVal G WDot₁ at hw1
    change ZFSet.pair a.1 b.1 ∈ ZFSet.nameVal G WDot₂ at hw2
    change b.1 ∈ ZFSet.nameVal G ZDot at hz
    rw [hn, hc₀E] at hu1 hu2 hw1 hw2
    rw [hc₀E] at hz
    rw [hUDot₁Val, ZFSet.mem_sep] at hu1
    rw [hUDot₂Val, ZFSet.mem_sep] at hu2
    rw [hWDot₁Val, ZFSet.mem_sep] at hw1
    rw [hWDot₂Val, ZFSet.mem_sep] at hw2
    rw [hZDotVal, ZFSet.mem_sep] at hz
    obtain ⟨_, n1, c1, hU1', e1⟩ := hu1
    obtain ⟨e1n, e1c⟩ := ZFSet.pair_injective e1
    have h1n : n = n1 := Nat.cast_injective (Ordinal.toZFSet_injective e1n)
    have h1c : c₀N = c1 := Nat.cast_injective (Ordinal.toZFSet_injective e1c)
    obtain ⟨_, n2, c2, hU2', e2⟩ := hu2
    obtain ⟨e2n, e2c⟩ := ZFSet.pair_injective e2
    have h2n : n = n2 := Nat.cast_injective (Ordinal.toZFSet_injective e2n)
    have h2c : c₀N = c2 := Nat.cast_injective (Ordinal.toZFSet_injective e2c)
    obtain ⟨_, n3, c3, hW1', e3⟩ := hw1
    obtain ⟨e3n, e3c⟩ := ZFSet.pair_injective e3
    have h3n : n = n3 := Nat.cast_injective (Ordinal.toZFSet_injective e3n)
    have h3c : c₀N = c3 := Nat.cast_injective (Ordinal.toZFSet_injective e3c)
    obtain ⟨_, n4, c4, hW2', e4⟩ := hw2
    obtain ⟨e4n, e4c⟩ := ZFSet.pair_injective e4
    have h4n : n = n4 := Nat.cast_injective (Ordinal.toZFSet_injective e4n)
    have h4c : c₀N = c4 := Nat.cast_injective (Ordinal.toZFSet_injective e4c)
    obtain ⟨_, c5, hZ', e5⟩ := hz
    have h5c : c₀N = c5 := Nat.cast_injective (Ordinal.toZFSet_injective e5)
    exact hNo n c₀N (h1n ▸ h1c ▸ hU1') (h2n ▸ h2c ▸ hU2')
      (h3n ▸ h3c ▸ hW1') (h4n ▸ h4c ▸ hW2') (h5c ▸ hZ')
  have hΦ_real : Φ.Realize vExt := by
    unfold Formula.Realize
    refine BoundedFormula.realize_inf.mpr ⟨BoundedFormula.realize_inf.mpr
      ⟨BoundedFormula.realize_inf.mpr ⟨hReal_totξ, hReal_totη⟩,
       BoundedFormula.realize_inf.mpr ⟨hReal_u1, hReal_u2⟩⟩,
      BoundedFormula.realize_inf.mpr ⟨BoundedFormula.realize_inf.mpr ⟨hReal_w1, hReal_w2⟩,
       BoundedFormula.realize_inf.mpr ⟨hReal_z, hReal_gamEx⟩⟩⟩ |>
      (fun h ↦ BoundedFormula.realize_inf.mpr ⟨h, hReal_disj⟩)
  obtain ⟨pZ, hpG, hpFor⟩ :=
    (forces_formula_truth_iff hzf hP hPM hLeM hGen vM Φ).mp hΦ_real
  obtain ⟨pCond, rfl⟩ := (mem_cohenPSet_iff hzf hΩ₂M).mp (hGen.1 pZ hpG)
  let v : Fin 12 → ZFSet.{u} := fun a ↦ (vM a).1
  change PfaForces M (cohenPSet M) (cohenLeSet M) pCond.toZFSet Φ v default at hpFor
  rw [show Φ = ((Φ₁ ⊓ Φ₂) ⊓ (Φ₃ ⊓ Φ₄)) ⊓ fiveDisjFormula 0 5 6 7 8 9 from rfl] at hpFor
  obtain ⟨hForL, hForDisj⟩ := (pfa_inf_iff hP _ _ _ _).mp hpFor
  obtain ⟨hFor12, hFor34⟩ := (pfa_inf_iff hP _ _ _ _).mp hForL
  obtain ⟨hFor1, hFor2⟩ := (pfa_inf_iff hP _ _ _ _).mp hFor12
  obtain ⟨hFor3, hFor4⟩ := (pfa_inf_iff hP _ _ _ _).mp hFor34
  obtain ⟨hForTotξ, hForTotη⟩ := (pfa_inf_iff hP _ _ _ _).mp hFor1
  obtain ⟨hForU₁, hForU₂⟩ := (pfa_inf_iff hP _ _ _ _).mp hFor2
  obtain ⟨hForW₁, hForW₂⟩ := (pfa_inf_iff hP _ _ _ _).mp hFor3
  obtain ⟨hForZ, hForGamEx⟩ := (pfa_inf_iff hP _ _ _ _).mp hFor4
  let S_of : ℕ → OmegaTwoIdx M → Set (OmegaTwoIdx M) := fun n α ↦
    {x : OmegaTwoIdx M | x.1 ∈ ZFSet.zfApp Sfam (ZFSet.pair (n : Ordinal.{u}).toZFSet α.1)}
  let Δ_of : ℕ → Set (OmegaTwoIdx M) := fun n ↦
    {x : OmegaTwoIdx M | x.1 ∈ ZFSet.zfApp Δfam (n : Ordinal.{u}).toZFSet}
  let bad₁ : Set ℕ := {n : ℕ | ∃ x ∈ pCond.dom, x ∈ S_of n (γ₁ n) \ Δ_of n}
  let bad₂ : Set ℕ := {n : ℕ | ∃ x ∈ pCond.dom, x ∈ S_of n (γ₂ n) \ Δ_of n}
  have hbad₁Fin : bad₁.Finite := by
    let f : bad₁ → pCond.dom := fun n ↦ ⟨Classical.choose n.2, (Classical.choose_spec n.2).1⟩
    have hfInj : Function.Injective f := by
      intro n₁ n₂ hEq
      by_contra hne
      have hxEq : Classical.choose n₁.2 = Classical.choose n₂.2 := congrArg Subtype.val hEq
      have h1 := (Classical.choose_spec n₁.2).2
      have h2 := (Classical.choose_spec n₂.2).2
      rw [← hxEq] at h2
      have hinter : (Classical.choose n₁.2).1 ∈
          (ZFSet.zfApp Sfam (ZFSet.pair (n₁.1 : Ordinal.{u}).toZFSet
              (ZFSet.zfApp (ZFSet.zfApp γFam ξ.1) (n₁.1 : Ordinal.{u}).toZFSet)) \
            ZFSet.zfApp Δfam (n₁.1 : Ordinal.{u}).toZFSet) ∩
          (ZFSet.zfApp Sfam (ZFSet.pair (n₂.1 : Ordinal.{u}).toZFSet
              (ZFSet.zfApp (ZFSet.zfApp γFam ξ.1) (n₂.1 : Ordinal.{u}).toZFSet)) \
            ZFSet.zfApp Δfam (n₂.1 : Ordinal.{u}).toZFSet) :=
        ZFSet.mem_inter.mpr ⟨ZFSet.mem_sdiff.mpr h1, ZFSet.mem_sdiff.mpr h2⟩
      rw [hγPetDisj ξ.1 ξ.2 _ (nat_toZFSet_mem_omega0 n₁.1)
        ξ.1 ξ.2 _ (nat_toZFSet_mem_omega0 n₂.1) fun hp ↦
          hne (Subtype.ext (Nat.cast_injective (Ordinal.toZFSet_injective
            (ZFSet.pair_injective hp).2)))] at hinter
      exact ZFSet.notMem_empty _ hinter
    exact Finite.of_injective f hfInj
  have hbad₂Fin : bad₂.Finite := by
    let f : bad₂ → pCond.dom := fun n ↦ ⟨Classical.choose n.2, (Classical.choose_spec n.2).1⟩
    have hfInj : Function.Injective f := by
      intro n₁ n₂ hEq
      by_contra hne
      have hxEq : Classical.choose n₁.2 = Classical.choose n₂.2 := congrArg Subtype.val hEq
      have h1 := (Classical.choose_spec n₁.2).2
      have h2 := (Classical.choose_spec n₂.2).2
      rw [← hxEq] at h2
      have hinter : (Classical.choose n₁.2).1 ∈
          (ZFSet.zfApp Sfam (ZFSet.pair (n₁.1 : Ordinal.{u}).toZFSet
              (ZFSet.zfApp (ZFSet.zfApp γFam η.1) (n₁.1 : Ordinal.{u}).toZFSet)) \
            ZFSet.zfApp Δfam (n₁.1 : Ordinal.{u}).toZFSet) ∩
          (ZFSet.zfApp Sfam (ZFSet.pair (n₂.1 : Ordinal.{u}).toZFSet
              (ZFSet.zfApp (ZFSet.zfApp γFam η.1) (n₂.1 : Ordinal.{u}).toZFSet)) \
            ZFSet.zfApp Δfam (n₂.1 : Ordinal.{u}).toZFSet) :=
        ZFSet.mem_inter.mpr ⟨ZFSet.mem_sdiff.mpr h1, ZFSet.mem_sdiff.mpr h2⟩
      rw [hγPetDisj η.1 η.2 _ (nat_toZFSet_mem_omega0 n₁.1)
        η.1 η.2 _ (nat_toZFSet_mem_omega0 n₂.1) fun hp ↦
          hne (Subtype.ext (Nat.cast_injective (Ordinal.toZFSet_injective
            (ZFSet.pair_injective hp).2)))] at hinter
      exact ZFSet.notMem_empty _ hinter
    exact Finite.of_injective f hfInj
  obtain ⟨n, hnNotBad⟩ := (Set.infinite_univ.sdiff (hbad₁Fin.union hbad₂Fin)).nonempty
  have hn1 : ∀ x ∈ pCond.dom, x ∉ S_of n (γ₁ n) \ Δ_of n := fun x hx hmem ↦
    hnNotBad.2 (.inl ⟨x, hx, hmem⟩)
  have hn2 : ∀ x ∈ pCond.dom, x ∉ S_of n (γ₂ n) \ Δ_of n := fun x hx hmem ↦
    hnNotBad.2 (.inr ⟨x, hx, hmem⟩)
  let nZ := (n : Ordinal.{u}).toZFSet
  have hnω := nat_toZFSet_mem_omega0 n
  have hnM := htr.mem_of_mem hωM hnω
  have hσEx := hAfamInv n (γ₁ n) (γ₂ n) (hγMem ξ.1 ξ.2 nZ hnω) (hγMem η.1 η.2 nZ hnω)
    (hγ₁_ne_γ₂ n)
  let σ := Classical.choice hσEx
  let S₁ : Set (OmegaTwoIdx M) := S_of n (γ₁ n)
  let S₂ : Set (OmegaTwoIdx M) := S_of n (γ₂ n)
  let Δ : Set (OmegaTwoIdx M) := Δ_of n
  have hΔEq : S₁ ∩ S₂ = Δ := by
    ext x
    have hD := hADelta nZ hnω (γ₁ n).1 (hγMem ξ.1 ξ.2 nZ hnω) (γ₂ n).1
      (hγMem η.1 η.2 nZ hnω) fun hEq ↦ hγ₁_ne_γ₂ n (Subtype.ext hEq)
    change (x.1 ∈ ZFSet.zfApp Sfam (ZFSet.pair nZ (γ₁ n).1) ∧
      x.1 ∈ ZFSet.zfApp Sfam (ZFSet.pair nZ (γ₂ n).1)) ↔ x.1 ∈ ZFSet.zfApp Δfam nZ
    rw [← ZFSet.mem_inter, hD]
  have hS₁₂ : σ.perm.perm '' S₁ = S₂ := by
    ext y
    refine ⟨?_, fun hy ↦ ⟨σ.perm.perm y, ?_, σ.involutive y⟩⟩
    · rintro ⟨x, hx, rfl⟩
      exact (σ.maps_supp x).mp hx
    · change (σ.perm.perm y).1 ∈ Sfam.zfApp (nZ.pair (γ₁ n).1)
      rw [σ.maps_supp (σ.perm.perm y), σ.involutive y]
      exact hy
  have hS₂₁ : σ.perm.perm '' S₂ = S₁ := by
    ext x
    refine ⟨?_, fun hx ↦ ⟨σ.perm.perm x, ?_, σ.involutive x⟩⟩
    · rintro ⟨y, hy, rfl⟩
      change (σ.perm.perm y).1 ∈ Sfam.zfApp (nZ.pair (γ₁ n).1)
      rw [σ.maps_supp (σ.perm.perm y), σ.involutive y]
      exact hy
    · exact (σ.maps_supp x).mp hx
  have hFixInter : ∀ x ∈ S₁ ∩ S₂, σ.perm.perm x = x := fun x hx ↦
    σ.fixes_root x (by
      have hx' : x ∈ Δ := hΔEq ▸ hx
      exact hx')
  have hFixInter' : ∀ x ∈ S₂ ∩ S₁, σ.perm.perm x = x := fun x hx ↦
    hFixInter x ⟨hx.2, hx.1⟩
  have hpSymm : pCond.IsSymmetricCond σ.perm.perm S₁ S₂ := by
    have hResEq : pCond.restrict S₁ = pCond.restrict S₂ := by
      ext ⟨x, b⟩
      simp only [CohenCond.mem_restrict_graph]
      refine ⟨fun ⟨hx, hx1⟩ ↦ ⟨hx, ?_⟩, fun ⟨hx, hx2⟩ ↦ ⟨hx, ?_⟩⟩
      · have hxΔ : x ∈ Δ := by_contra fun hnot ↦
          hn1 x (CohenCond.mem_dom_iff.mpr ⟨b, hx⟩) ⟨hx1, hnot⟩
        exact (hΔEq ▸ hxΔ).2
      · have hxΔ : x ∈ Δ := by_contra fun hnot ↦
          hn2 x (CohenCond.mem_dom_iff.mpr ⟨b, hx⟩) ⟨hx2, hnot⟩
        exact (hΔEq ▸ hxΔ).1
    have hFix1 : ∀ x ∈ (pCond.restrict S₁).dom, σ.perm.perm x = x := fun x hx ↦ by
      obtain ⟨b, hb⟩ := CohenCond.mem_dom_iff.mp hx
      obtain ⟨hxDom, hx1⟩ := CohenCond.mem_restrict_graph.mp hb
      have hxΔ : x ∈ Δ := by_contra fun hnot ↦
        hn1 x (CohenCond.mem_dom_iff.mpr ⟨b, hxDom⟩) ⟨hx1, hnot⟩
      exact σ.fixes_root x hxΔ
    change CohenCond.permLiftCond σ.perm.perm (pCond.restrict S₁) = pCond.restrict S₂
    rw [permLiftCond_eq_of_fix_dom hFix1, hResEq]
  have hvωEq : v 0 = ZFSet.checkName ∅ Ω0 := rfl
  obtain ⟨q_ξ, k_ξ, hq_ξ_le, hq_ξ_dom, hq_ξ_mem⟩ :=
    decide_natFun_from_totFormula hM hΩ₂M (chDot := 3) hvωEq hForTotξ hSupp_hξ le_rfl n
  have hdom_ξ :
      ((q_ξ.dom : Set (OmegaTwoIdx M)) \ (pCond.dom : Set (OmegaTwoIdx M))) ∩ S₂ ⊆ S₁ := by
    intro x ⟨hxDiff, hx2⟩
    by_contra hx1
    have hxR : x.1 ∈ Rξ := hq_ξ_dom hxDiff
    have hxNotΔ : x ∉ Δ := fun hxΔ ↦ hx1 (hΔEq ▸ hxΔ).1
    have hxS₂Diff : x.1 ∈ ZFSet.zfApp Sfam (ZFSet.pair nZ (γ₂ n).1) \ ZFSet.zfApp Δfam nZ :=
      ZFSet.mem_sdiff.mpr ⟨hx2, hxNotΔ⟩
    exact ZFSet.notMem_empty x.1 (hCross_ηξ n ▸ ZFSet.mem_inter.mpr ⟨hxS₂Diff, hxR⟩)
  let p_ξ := q_ξ.union (CohenCond.permLiftCond σ.perm.perm (q_ξ.restrict S₁))
    (CohenCond.compat_permLiftCond_restrict σ.involutive hS₁₂ hFixInter hpSymm hq_ξ_le hdom_ξ)
  have hp_ξ_symm : p_ξ.IsSymmetricCond σ.perm.perm S₁ S₂ :=
    CohenCond.isSymmetricCond_union_permLiftCond_restrict σ.involutive hS₁₂ hFixInter hpSymm
      hq_ξ_le hdom_ξ
  have hp_ξ_symm' : p_ξ.IsSymmetricCond σ.perm.perm S₂ S₁ :=
    (CohenCond.IsSymmetricCond.symm σ.involutive).mp hp_ξ_symm
  have hp_ξ_le_q_ξ : p_ξ ≤ q_ξ := CohenCond.union_le_left ..
  have hp_ξ_le_p : p_ξ ≤ pCond := hp_ξ_le_q_ξ.trans hq_ξ_le
  obtain ⟨q_η, k_η, hq_η_le, hq_η_dom, hq_η_mem⟩ :=
    decide_natFun_from_totFormula hM hΩ₂M (chDot := 4) hvωEq hForTotη hSupp_hη hp_ξ_le_p n
  have hdom_η :
      ((q_η.dom : Set (OmegaTwoIdx M)) \ (p_ξ.dom : Set (OmegaTwoIdx M))) ∩ S₁ ⊆ S₂ := by
    intro x ⟨hxDiff, hx1⟩
    by_contra hx2
    have hxR : x.1 ∈ Rη := hq_η_dom hxDiff
    have hxNotΔ : x ∉ Δ := fun hxΔ ↦ hx2 (hΔEq ▸ hxΔ).2
    have hxS₁Diff : x.1 ∈ ZFSet.zfApp Sfam (ZFSet.pair nZ (γ₁ n).1) \ ZFSet.zfApp Δfam nZ :=
      ZFSet.mem_sdiff.mpr ⟨hx1, hxNotΔ⟩
    exact ZFSet.notMem_empty x.1 (hCross_ξη n ▸ ZFSet.mem_inter.mpr ⟨hxS₁Diff, hxR⟩)
  let p_η := q_η.union (CohenCond.permLiftCond σ.perm.perm (q_η.restrict S₂))
    (CohenCond.compat_permLiftCond_restrict σ.involutive hS₂₁ hFixInter' hp_ξ_symm' hq_η_le hdom_η)
  have hp_η_symm' : p_η.IsSymmetricCond σ.perm.perm S₂ S₁ :=
    CohenCond.isSymmetricCond_union_permLiftCond_restrict σ.involutive hS₂₁ hFixInter' hp_ξ_symm'
      hq_η_le hdom_η
  have hp_η_symm : p_η.IsSymmetricCond σ.perm.perm S₁ S₂ :=
    (CohenCond.IsSymmetricCond.symm σ.involutive).mp hp_η_symm'
  have hp_η_le_q_η : p_η ≤ q_η := CohenCond.union_le_left ..
  have hp_η_le_p_ξ : p_η ≤ p_ξ := hp_η_le_q_η.trans hq_η_le
  have hp_η_le_p : p_η ≤ pCond := hp_η_le_p_ξ.trans hp_ξ_le_p
  let l := max (max k_ξ k_η) (max m 99) + 1
  let lZ := (l : Ordinal.{u}).toZFSet
  have hlω := nat_toZFSet_mem_omega0 l
  have hlM := htr.mem_of_mem hωM hlω
  let vDot₁ := ZFSet.zfApp vDotAll (ZFSet.pair (ZFSet.pair nZ (γ₁ n).1) lZ)
  let vDot₂ := ZFSet.zfApp vDotAll (ZFSet.pair (ZFSet.pair nZ (γ₂ n).1) lZ)
  have hvDot₁P := zfApp_mem_of_isFunc hvDotAllFunc
    (ZFSet.pair_mem_prod.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hnω, (γ₁ n).2⟩, hlω⟩)
  have hvDot₂P := zfApp_mem_of_isFunc hvDotAllFunc
    (ZFSet.pair_mem_prod.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hnω, (γ₂ n).2⟩, hlω⟩)
  have hvDot₁Sub := (mem_powersetIn_iff.mp hvDot₁P).1
  have hvDot₁M := (mem_powersetIn_iff.mp hvDot₁P).2
  have hvDot₂Sub := (mem_powersetIn_iff.mp hvDot₂P).1
  have hvDot₁Supp : HasSupport S₁ vDot₁ := hvDotAllSupp nZ hnω (γ₁ n).1 (γ₁ n).2 lZ hlω
  have hp_ηP : p_η.toZFSet ∈ cohenPSet M := (mem_cohenPSet_iff hzf hΩ₂M).mpr ⟨p_η, rfl⟩
  have hp_η_le_pZ : ZFSet.pair p_η.toZFSet pCond.toZFSet ∈ cohenLeSet M :=
    (pair_mem_cohenLeSet_iff hzf hΩ₂M).mpr ⟨p_η, pCond, rfl, rfl, hp_η_le_p⟩
  have hpη_gamEx := pfaForces_bdAllIn_nat hzf hΩ₂M hp_ηP hvωEq
    (pfaForces_bdAllIn_nat hzf hΩ₂M hp_ηP hvωEq
      (hForGamEx.mono hP hp_ηP hp_η_le_pZ) n) l
  have hvDot₁Memω := forces_vDot_mem_omega_of_tripleMatch hzf hΩ₂M hΓ₁Sub (hΓ₁Iff n l)
    hvDot₁M hvDot₁Sub 0 10 (lvar 0) (lvar 1) v _ rfl rfl
    (by simp [Fin.snoc]) (by simp [Fin.snoc]) hp_ηP hpη_gamEx
  obtain ⟨r, y, hyω, _, hr_le_pη, hr_dom, hr_eq⟩ :=
    exists_decide_groundMem_small_dom hM hvDot₁Supp hωM hvDot₁Memω
  obtain ⟨c₀, rfl⟩ := exists_nat_of_mem_omega0 hyω
  let c₀Z := (c₀ : Ordinal.{u}).toZFSet
  have hc₀M : c₀Z ∈ M := htr.mem_of_mem hωM hyω
  have hdom_r : ((r.dom : Set (OmegaTwoIdx M)) \ (p_η.dom : Set (OmegaTwoIdx M))) ∩ S₂ ⊆ S₁ :=
    Set.inter_subset_left.trans hr_dom
  let s := r.union (CohenCond.permLiftCond σ.perm.perm (r.restrict S₁))
    (CohenCond.compat_permLiftCond_restrict σ.involutive hS₁₂ hFixInter hp_η_symm hr_le_pη hdom_r)
  have hs_symm : s.IsSymmetricCond σ.perm.perm S₁ S₂ :=
    CohenCond.isSymmetricCond_union_permLiftCond_restrict σ.involutive hS₁₂ hFixInter hp_η_symm
      hr_le_pη hdom_r
  have hs_le_r : s ≤ r := CohenCond.union_le_left ..
  have hs_le_pη : s ≤ p_η := hs_le_r.trans hr_le_pη
  have hs_le_pξ : s ≤ p_ξ := hs_le_pη.trans hp_η_le_p_ξ
  have hs_le_p : s ≤ pCond := hs_le_pη.trans hp_η_le_p
  have hsP : s.toZFSet ∈ cohenPSet M := (mem_cohenPSet_iff hzf hΩ₂M).mpr ⟨s, rfl⟩
  have hs_rZ : ZFSet.pair s.toZFSet r.toZFSet ∈ cohenLeSet M :=
    (pair_mem_cohenLeSet_iff hzf hΩ₂M).mpr ⟨s, r, rfl, rfl, hs_le_r⟩
  have hs_pZ : ZFSet.pair s.toZFSet pCond.toZFSet ∈ cohenLeSet M :=
    (pair_mem_cohenLeSet_iff hzf hΩ₂M).mpr ⟨s, pCond, rfl, rfl, hs_le_p⟩
  have hs_qξZ : ZFSet.pair s.toZFSet q_ξ.toZFSet ∈ cohenLeSet M :=
    (pair_mem_cohenLeSet_iff hzf hΩ₂M).mpr ⟨s, q_ξ, rfl, rfl, hs_le_pξ.trans hp_ξ_le_q_ξ⟩
  have hs_qηZ : ZFSet.pair s.toZFSet q_η.toZFSet ∈ cohenLeSet M :=
    (pair_mem_cohenLeSet_iff hzf hΩ₂M).mpr ⟨s, q_η, rfl, rfl, hs_le_pη.trans hp_η_le_q_η⟩
  have hs_eq₁ : ForcesEq (cohenPSet M) (cohenLeSet M) s.toZFSet (ZFSet.checkName ∅ c₀Z) vDot₁ :=
    ForcesEq.mono hP hsP hs_rZ hr_eq
  have hs_eq₂ : ForcesEq (cohenPSet M) (cohenLeSet M) s.toZFSet (ZFSet.checkName ∅ c₀Z) vDot₂ := by
    let vc₀ : Fin 1 → M := ![⟨c₀Z, hc₀M⟩]
    have hfor_eq : PfaForces M (cohenPSet M) (cohenLeSet M) s.toZFSet
        ((Term.var (.inl (0 : Fin 1))).bdEqual (Term.var (.inr 0)))
        (fun a ↦ ZFSet.checkName ∅ (vc₀ a).1) ![vDot₁] := by
      rw [Term.bdEqual, pfa_equal]; exact hs_eq₁
    have hlift := (forces_iff_of_isSymmetricCond' hM σ.involutive hS₁₂ hs_symm
      ((Term.var (.inl (0 : Fin 1))).bdEqual (Term.var (.inr 0)))
      vc₀ ![vDot₁] (fun i ↦ by fin_cases i; exact hvDot₁Supp)).mp hfor_eq
    rw [Term.bdEqual, pfa_equal] at hlift
    have hpermV : permLiftName σ.perm.perm vDot₁ = vDot₂ := by
      have hL := σ.lifts_names lZ hlω
      rwa [hvDotFam_app n (γ₁ n) l, hvDotFam_app n (γ₂ n) l] at hL
    simpa [vc₀, hpermV] using hlift
  have hs_match₁ : ∀ {k : ℕ} (tn tl tc₀ : Language.set.Term (Fin 12 ⊕ Fin k))
      (xs : Fin k → ZFSet.{u}),
      evalSetTerm tn v xs = ZFSet.checkName ∅ nZ →
      evalSetTerm tl v xs = ZFSet.checkName ∅ lZ →
      evalSetTerm tc₀ v xs = ZFSet.checkName ∅ c₀Z →
      PfaForces M (cohenPSet M) (cohenLeSet M) s.toZFSet
        (tripleMatchBForm 0 10 tn tl tc₀) v xs := fun tn tl tc₀ xs h1 h2 h3 ↦
    forces_tripleMatch_of_eq_nat hzf hΩ₂M hsP hΓ₁Sub (hΓ₁Iff n l) hvDot₁Sub hs_eq₁ 0 10
      tn tl tc₀ v xs rfl h1 h2 h3
  have hs_match₂ : ∀ {k : ℕ} (tn tl tc₀ : Language.set.Term (Fin 12 ⊕ Fin k))
      (xs : Fin k → ZFSet.{u}),
      evalSetTerm tn v xs = ZFSet.checkName ∅ nZ →
      evalSetTerm tl v xs = ZFSet.checkName ∅ lZ →
      evalSetTerm tc₀ v xs = ZFSet.checkName ∅ c₀Z →
      PfaForces M (cohenPSet M) (cohenLeSet M) s.toZFSet
        (tripleMatchBForm 0 11 tn tl tc₀) v xs := fun tn tl tc₀ xs h1 h2 h3 ↦
    forces_tripleMatch_of_eq_nat hzf hΩ₂M hsP hΓ₂Sub (hΓ₂Iff n l) hvDot₂Sub hs_eq₂ 0 11
      tn tl tc₀ v xs rfl h1 h2 h3
  let tc₀Chk := ZFSet.checkName ∅ c₀Z
  have hc₀M' : c₀Z ∈ M := hc₀M
  have hs_U₁ : ForcesMem (cohenPSet M) (cohenLeSet M) s.toZFSet
      (ZFSet.checkName ∅ (ZFSet.pair nZ c₀Z)) UDot₁ := by
    have h3 := pfaForces_bdAllIn_nat hzf hΩ₂M hsP hvωEq (pfaForces_bdAllIn_nat hzf hΩ₂M hsP hvωEq
      (pfaForces_bdAllIn_nat hzf hΩ₂M hsP hvωEq (hForU₁.mono hP hsP hs_pZ) n) l) c₀
    rw [pfa_imp] at h3
    have hcon := h3.2 s.toZFSet hsP (hP.2.2.1 s.toZFSet hsP) ((pfa_inf_iff hP _ _ _ _).mpr
      ⟨forces_natLeBForm_checkName hP hsP (lconst 1) (lvar 1) v _ (a := 100) (b := l)
        rfl (by simp [Fin.snoc]) (by omega),
       hs_match₁ (lvar 0) (lvar 1) (lvar 2) _
         (by simp [Fin.snoc]; rfl) (by simp [Fin.snoc]; rfl) (by simp [Fin.snoc]; rfl)⟩)
    rw [forces_pairInSetBForm_checkName_iff hzf hP h0M hnM hc₀M' hsP _ _ _ _ _
      (by simp [Fin.snoc]) (by simp [Fin.snoc]; rfl)] at hcon
    exact hcon
  have hs_U₂ : ForcesMem (cohenPSet M) (cohenLeSet M) s.toZFSet
      (ZFSet.checkName ∅ (ZFSet.pair nZ c₀Z)) UDot₂ := by
    have h3 := pfaForces_bdAllIn_nat hzf hΩ₂M hsP hvωEq (pfaForces_bdAllIn_nat hzf hΩ₂M hsP hvωEq
      (pfaForces_bdAllIn_nat hzf hΩ₂M hsP hvωEq (hForU₂.mono hP hsP hs_pZ) n) l) c₀
    rw [pfa_imp] at h3
    have hcon := h3.2 s.toZFSet hsP (hP.2.2.1 s.toZFSet hsP) ((pfa_inf_iff hP _ _ _ _).mpr
      ⟨forces_natLeBForm_checkName hP hsP (lconst 1) (lvar 1) v _ (a := 100) (b := l)
        rfl (by simp [Fin.snoc]) (by omega),
       hs_match₂ (lvar 0) (lvar 1) (lvar 2) _
         (by simp [Fin.snoc]; rfl) (by simp [Fin.snoc]; rfl) (by simp [Fin.snoc]; rfl)⟩)
    rw [forces_pairInSetBForm_checkName_iff hzf hP h0M hnM hc₀M' hsP _ _ _ _ _
      (by simp [Fin.snoc]) (by simp [Fin.snoc]; rfl)] at hcon
    exact hcon
  have hkξM : (k_ξ : Ordinal.{u}).toZFSet ∈ M := htr.mem_of_mem hωM (nat_toZFSet_mem_omega0 k_ξ)
  have hs_W₁ : ForcesMem (cohenPSet M) (cohenLeSet M) s.toZFSet
      (ZFSet.checkName ∅ (ZFSet.pair nZ c₀Z)) WDot₁ := by
    have h4 := pfaForces_bdAllIn_nat hzf hΩ₂M hsP hvωEq (pfaForces_bdAllIn_nat hzf hΩ₂M hsP hvωEq
      (pfaForces_bdAllIn_nat hzf hΩ₂M hsP hvωEq
        (pfaForces_bdAllIn_nat hzf hΩ₂M hsP hvωEq (hForW₁.mono hP hsP hs_pZ) n) l) k_ξ) c₀
    rw [pfa_imp] at h4
    let xs4 : Fin 4 → ZFSet.{u} :=
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (default : Fin 0 → ZFSet.{u})
        (ZFSet.checkName ∅ nZ)) (ZFSet.checkName ∅ lZ))
        (ZFSet.checkName ∅ (k_ξ : Ordinal.{u}).toZFSet)) tc₀Chk
    have hmemH : PfaForces M (cohenPSet M) (cohenLeSet M) s.toZFSet
        (pairInSetBForm (lvar (n := 4) 0) (lvar 2) (lconst 3)) v xs4 :=
      (forces_pairInSetBForm_checkName_iff hzf hP h0M hnM hkξM hsP _ _ _ _ xs4
        (by dsimp [xs4]; rw [snoc4_0])
        (by dsimp [xs4]; rw [snoc4_2])).mpr (hq_ξ_mem.mono hP hsP hs_qξZ)
    have hcon := h4.2 s.toZFSet hsP (hP.2.2.1 s.toZFSet hsP) ((pfa_inf_iff hP _ _ _ _).mpr
      ⟨(pfa_inf_iff hP _ _ _ _).mpr ⟨hmemH,
        forces_natLeBForm_checkName hP hsP (lvar 2) (lvar 1) v xs4 (a := k_ξ) (b := l)
          (by dsimp [xs4]; rw [snoc4_2])
          (by dsimp [xs4]; rw [snoc4_1]) (by omega)⟩,
       hs_match₁ (lvar 0) (lvar 1) (lvar 3) xs4
         (by dsimp [xs4]; rw [snoc4_0])
         (by dsimp [xs4]; rw [snoc4_1])
         (by dsimp [xs4]; rw [snoc4_3])⟩)
    rw [forces_pairInSetBForm_checkName_iff hzf hP h0M hnM hc₀M' hsP _ _ _ _ xs4
      (by dsimp [xs4]; rw [snoc4_0])
      (by dsimp [xs4]; rw [snoc4_3])] at hcon
    exact hcon
  have hkηM : (k_η : Ordinal.{u}).toZFSet ∈ M := htr.mem_of_mem hωM (nat_toZFSet_mem_omega0 k_η)
  have hs_W₂ : ForcesMem (cohenPSet M) (cohenLeSet M) s.toZFSet
      (ZFSet.checkName ∅ (ZFSet.pair nZ c₀Z)) WDot₂ := by
    have h4 := pfaForces_bdAllIn_nat hzf hΩ₂M hsP hvωEq (pfaForces_bdAllIn_nat hzf hΩ₂M hsP hvωEq
      (pfaForces_bdAllIn_nat hzf hΩ₂M hsP hvωEq
        (pfaForces_bdAllIn_nat hzf hΩ₂M hsP hvωEq (hForW₂.mono hP hsP hs_pZ) n) l) k_η) c₀
    rw [pfa_imp] at h4
    let xs4 : Fin 4 → ZFSet.{u} :=
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (default : Fin 0 → ZFSet.{u})
        (ZFSet.checkName ∅ nZ)) (ZFSet.checkName ∅ lZ))
        (ZFSet.checkName ∅ (k_η : Ordinal.{u}).toZFSet)) tc₀Chk
    have hmemH : PfaForces M (cohenPSet M) (cohenLeSet M) s.toZFSet
        (pairInSetBForm (lvar (n := 4) 0) (lvar 2) (lconst 4)) v xs4 :=
      (forces_pairInSetBForm_checkName_iff hzf hP h0M hnM hkηM hsP _ _ _ _ xs4
        (by dsimp [xs4]; rw [snoc4_0])
        (by dsimp [xs4]; rw [snoc4_2])).mpr (hq_η_mem.mono hP hsP hs_qηZ)
    have hcon := h4.2 s.toZFSet hsP (hP.2.2.1 s.toZFSet hsP) ((pfa_inf_iff hP _ _ _ _).mpr
      ⟨(pfa_inf_iff hP _ _ _ _).mpr ⟨hmemH,
        forces_natLeBForm_checkName hP hsP (lvar 2) (lvar 1) v xs4 (a := k_η) (b := l)
          (by dsimp [xs4]; rw [snoc4_2])
          (by dsimp [xs4]; rw [snoc4_1]) (by omega)⟩,
       hs_match₂ (lvar 0) (lvar 1) (lvar 3) xs4
         (by dsimp [xs4]; rw [snoc4_0])
         (by dsimp [xs4]; rw [snoc4_1])
         (by dsimp [xs4]; rw [snoc4_3])⟩)
    rw [forces_pairInSetBForm_checkName_iff hzf hP h0M hnM hc₀M' hsP _ _ _ _ xs4
      (by dsimp [xs4]; rw [snoc4_0])
      (by dsimp [xs4]; rw [snoc4_3])] at hcon
    exact hcon
  have hs_Z : ForcesMem (cohenPSet M) (cohenLeSet M) s.toZFSet tc₀Chk ZDot := by
    have h3 := pfaForces_bdAllIn_nat hzf hΩ₂M hsP hvωEq (pfaForces_bdAllIn_nat hzf hΩ₂M hsP hvωEq
      (pfaForces_bdAllIn_nat hzf hΩ₂M hsP hvωEq (hForZ.mono hP hsP hs_pZ) n) l) c₀
    rw [pfa_imp] at h3
    have hcon := h3.2 s.toZFSet hsP (hP.2.2.1 s.toZFSet hsP) ((pfa_inf_iff hP _ _ _ _).mpr
      ⟨forces_natLeBForm_checkName hP hsP (lconst 2) (lvar 1) v _ (a := m) (b := l)
        rfl (by simp [Fin.snoc]) (by omega),
       hs_match₁ (lvar 0) (lvar 1) (lvar 2) _
         (by simp [Fin.snoc]; rfl) (by simp [Fin.snoc]; rfl) (by simp [Fin.snoc]; rfl)⟩)
    rw [pfa_bdMem, evalSetTerm_lvar, evalSetTerm_lconst] at hcon
    simp only [Fin.snoc] at hcon
    exact hcon
  have hs_no := pfaForces_bdAllIn_nat hzf hΩ₂M hsP hvωEq (pfaForces_bdAllIn_nat hzf hΩ₂M hsP hvωEq
    (hForDisj.mono hP hsP hs_pZ) n) c₀
  rw [pfa_not_iff] at hs_no
  refine hs_no.2 s.toZFSet hsP (hP.2.2.1 s.toZFSet hsP) ?_
  simp only [pfa_inf_iff hP, pfa_bdMem]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [forces_pairInSetBForm_checkName_iff hzf hP h0M hnM hc₀M' hsP _ _ _ _ _
      (by simp [Fin.snoc]) (by simp [Fin.snoc]; rfl)]
    exact hs_U₁
  · rw [forces_pairInSetBForm_checkName_iff hzf hP h0M hnM hc₀M' hsP _ _ _ _ _
      (by simp [Fin.snoc]) (by simp [Fin.snoc]; rfl)]
    exact hs_U₂
  · rw [forces_pairInSetBForm_checkName_iff hzf hP h0M hnM hc₀M' hsP _ _ _ _ _
      (by simp [Fin.snoc]) (by simp [Fin.snoc]; rfl)]
    exact hs_W₁
  · rw [forces_pairInSetBForm_checkName_iff hzf hP h0M hnM hc₀M' hsP _ _ _ _ _
      (by simp [Fin.snoc]) (by simp [Fin.snoc]; rfl)]
    exact hs_W₂
  · simp only [evalSetTerm_lvar, evalSetTerm_lconst, Fin.snoc]
    exact hs_Z

end Papers.arxiv_2412_11191

end
