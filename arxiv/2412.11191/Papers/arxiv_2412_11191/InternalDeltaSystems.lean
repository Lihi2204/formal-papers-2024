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

public import Papers.arxiv_2412_11191.InvolutionFamily
public import PaperLib.SetTheory.IteratedProperForcing.SolovayTennenbaum.ModelCombinatorics

/-!
# Internal $\Delta$-Systems, Cross-Disjointness, and Disjoint Sequences in `M`

This module relativizes the set-theoretic $\Delta$-system and transfinite extraction lemmas from
Section 2.4 of Damian Głodkowski and Piotr Koszmider, *Products of C*-algebras that do not embed
into the Calkin algebra* (`arXiv:2412.11191`), to any transitive $\mathrm{ZFC}$-model class
`M : ZFClass.{u}` (`hM : M.IsZFCModel`), under standard Lean axioms:

1. **Unbounded subsets of $(\omega_2)^M$ (`hasModelEquinumerous_omegaTwo_of_unbounded`,
   `unbounded_of_hasModelEquinumerous_omegaTwo`)**: equivalence between unboundedness in
   $(\omega_2)^M$ and internal equinumerosity with $(\omega_2)^M$.
2. **Countable supports of nice $\mathbb{P}$-names (`exists_countable_support_niceSubName`)**:
   using the ccc of $\mathbb{P} = \mathrm{Fn}(\omega_2^M, 2)$ (`hasModelCCC_cohen`).
-/

public section

open FirstOrder FirstOrder.Language Set ZFClass
open scoped Cardinal Ordinal

namespace Papers.arxiv_2412_11191

universe u

section InternalDeltaSystems

/-- Any unbounded subset `W ⊆ M.modelOmegaTwo.toZFSet` in `M` has internal cardinality
`M.modelOmegaTwo` (`M.HasModelEquinumerous W M.modelOmegaTwo.toZFSet`). -/
theorem hasModelEquinumerous_omegaTwo_of_unbounded {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {W : ZFSet.{u}} (hWM : W ∈ M) (hWSub : W ⊆ M.modelOmegaTwo.toZFSet)
    (hWUnb : ∀ β ∈ M.modelOmegaTwo.toZFSet, ∃ α ∈ W, β ∈ α) :
    M.HasModelEquinumerous W M.modelOmegaTwo.toZFSet := by
  let hZF := hM.isZFModel; let htr := hZF.isTransitiveClass
  let hrud := hZF.isRudimentaryClosed; let hcomp := hZF.satisfiesComprehension
  have hωSpec := hZF.modelOmegaOne_spec
  have hω1Card : M.IsInnerModelCardinal M.modelOmegaOne := hωSpec.2.1
  have hω1M : M.modelOmegaOne.toZFSet ∈ M := hω1Card.1
  have hω2Spec := hZF.stInnrModelOrdSucc_spc hω1M
  have hω2Card : M.IsInnerModelCardinal M.modelOmegaTwo := hω2Spec.2.1
  have hω2M : M.modelOmegaTwo.toZFSet ∈ M := hω2Card.1
  have hω2Reg : M.IsInnerModelRegularCardinal M.modelOmegaTwo :=
    hM.stInnerModelRegCardinal_innerModelOrdSuccCard hωSpec.1.le hω1Card
  let RW := (W.prod W).sep fun p ↦ ∃ a b : M, p = ZFSet.pair a.1 b.1 ∧ a.1 ∈ b.1
  have hRWM : RW ∈ M :=
    (StDef.congr (fun xs ↦ by simp only [Function.comp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]) <|
      StDef.ex <| StDef.ex <|
        ((isDef_isPair htr).relabel (![1, 0, 2] : Fin 3 → Fin 3)).and
        (StDef.of_mem 1 0)).sep_mem htr hcomp (hrud.prod_mem hWM hWM)
  have hRWIff : ∀ a ∈ W, ∀ b ∈ W, ZFSet.pair a b ∈ RW ↔ a ∈ b := by
    intro a ha b hb
    simp only [RW, ZFSet.mem_sep, ZFSet.pair_mem_prod]
    refine ⟨fun ⟨_, a', b', hp, hab⟩ ↦ ?_, fun hab ↦
      ⟨⟨ha, hb⟩, ⟨a, htr.mem_of_mem hWM ha⟩, ⟨b, htr.mem_of_mem hWM hb⟩, rfl, hab⟩⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hp; exact hab
  obtain ⟨θ, hθM, iso, hisoM, hiso⟩ := hZF.exists_ord_relIso_internal hWM hRWM
    (fun x hx y hy z hz hxy hyz ↦ by
      obtain ⟨ξ, _, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (hWSub hx)
      obtain ⟨η, _, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (hWSub hy)
      obtain ⟨ζ, _, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (hWSub hz)
      exact (hRWIff _ hx _ hz).mpr (Ordinal.toZFSet_mem_toZFSet_iff.mpr
        ((Ordinal.toZFSet_mem_toZFSet_iff.mp ((hRWIff _ hx _ hy).mp hxy)).trans
          (Ordinal.toZFSet_mem_toZFSet_iff.mp ((hRWIff _ hy _ hz).mp hyz)))))
    (fun x hx y hy ↦ by
      obtain ⟨ξ, _, hξ⟩ := Ordinal.mem_toZFSet_iff.mp (hWSub hx)
      obtain ⟨η, _, hη⟩ := Ordinal.mem_toZFSet_iff.mp (hWSub hy)
      rcases lt_trichotomy ξ η with hlt | rfl | hgt
      · exact .inl ((hRWIff x hx y hy).mpr (hξ ▸ hη ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt))
      · exact .inr (.inl (hξ.symm.trans hη))
      · exact .inr (.inr ((hRWIff y hy x hx).mpr
          (hξ ▸ hη ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt))))
    (fun S _ hSB ⟨x, hxS⟩ ↦ by
      let m := WellFounded.min ZFSet.mem_wf {y : ZFSet.{u} | y ∈ S} ⟨x, hxS⟩
      exact ⟨m, WellFounded.min_mem ZFSet.mem_wf {y : ZFSet.{u} | y ∈ S} ⟨x, hxS⟩,
        fun y hyS hyR ↦ WellFounded.not_lt_min ZFSet.mem_wf {y : ZFSet.{u} | y ∈ S} hyS
          ((hRWIff y (hSB hyS) m (hSB (WellFounded.min_mem ZFSet.mem_wf _ ⟨x, hxS⟩))).mp hyR)⟩)
  have hisoBij : ZFSet.IsZFBijection θ.toZFSet W iso := by
    refine ⟨hiso.2.1, fun a₁ ha₁ a₂ ha₂ b h1 h2 ↦ ?_, hiso.2.2.1⟩
    have hbW := (ZFSet.pair_mem_prod.mp (hiso.2.1.1 h1)).2
    obtain ⟨ξ₁, _, hξ₁⟩ := Ordinal.mem_toZFSet_iff.mp ha₁
    obtain ⟨ξ₂, _, hξ₂⟩ := Ordinal.mem_toZFSet_iff.mp ha₂
    rcases lt_trichotomy ξ₁ ξ₂ with hlt | rfl | hgt
    · have ha12 : a₁ ∈ a₂ := hξ₁ ▸ hξ₂ ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt
      have hR := (hiso.2.2.2 a₁ ha₁ a₂ ha₂ b hbW b hbW h1 h2).mp ha12
      exact (ZFSet.mem_irrefl b ((hRWIff b hbW b hbW).mp hR)).elim
    · exact hξ₁.symm.trans hξ₂
    · have ha21 : a₂ ∈ a₁ := hξ₁ ▸ hξ₂ ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt
      have hR := (hiso.2.2.2 a₂ ha₂ a₁ ha₁ b hbW b hbW h2 h1).mp ha21
      exact (ZFSet.mem_irrefl b ((hRWIff b hbW b hbW).mp hR)).elim
  have hθEq : θ = M.modelOmegaTwo := by
    have hθLe : θ ≤ M.modelOmegaTwo := by
      by_contra hgt
      push Not at hgt
      obtain ⟨y, hyf, _⟩ := hiso.2.1.2 M.modelOmegaTwo.toZFSet
        (Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt)
      have hyW := (ZFSet.pair_mem_prod.mp (hiso.2.1.1 hyf)).2
      let inj := ZFSet.funcRestrict iso M.modelOmegaTwo.toZFSet
      have hinjM : inj ∈ M := hZF.funcRestrict_mem hisoM hω2M
      have hinj : ZFSet.IsZFInjection M.modelOmegaTwo.toZFSet W inj :=
        hisoBij.isZFInjection.restrict fun u hu ↦
          (ZFSet.isOrdinal_toZFSet θ).isTransitive.mem_trans hu
            (Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt)
      obtain ⟨γ, hγLt, hyEq⟩ := Ordinal.mem_toZFSet_iff.mp (hWSub hyW)
      have hinjγ : ZFSet.IsZFInjection M.modelOmegaTwo.toZFSet γ.toZFSet inj := by
        refine ⟨⟨fun z hz ↦ ?_, hinj.1.2⟩, hinj.2⟩
        obtain ⟨u, hu, v, _, rfl⟩ := ZFSet.mem_prod.mp (hinj.1.1 hz)
        have huf := (ZFSet.pair_mem_funcRestrict_iff.mp hz).1
        have hvW := (ZFSet.pair_mem_prod.mp (hiso.2.1.1 huf)).2
        have hR := (hiso.2.2.2 u ((ZFSet.isOrdinal_toZFSet θ).isTransitive.mem_trans hu
            (Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt))
          M.modelOmegaTwo.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt)
          v hvW y hyW huf hyf).mp hu
        have hvy := (hRWIff v hvW y hyW).mp hR
        exact ZFSet.pair_mem_prod.mpr ⟨hu, hyEq ▸ hvy⟩
      exact hZF.stNot_exists_isZFInjection_of_isInnerModelCrdnal hω2Card hγLt ⟨inj, hinjM, hinjγ⟩
    refine le_antisymm hθLe ?_
    by_contra hlt
    push Not at hlt
    let fB := ZFSet.funcRestrict iso θ.toZFSet
    have hfBM : fB ∈ M := hZF.funcRestrict_mem hisoM hθM
    have hfBF : ZFSet.IsFunc θ.toZFSet M.modelOmegaTwo.toZFSet fB :=
      ⟨fun z hz ↦ by
        obtain ⟨u, _, v, _, rfl⟩ := ZFSet.mem_prod.mp (hiso.2.1.1 (ZFSet.sep_subset hz))
        have huf := (ZFSet.pair_mem_funcRestrict_iff.mp hz).1
        exact ZFSet.pair_mem_prod.mpr ⟨(ZFSet.pair_mem_funcRestrict_iff.mp hz).2,
          hWSub (ZFSet.pair_mem_prod.mp (hiso.2.1.1 huf)).2⟩,
       fun u hu ↦ by
        obtain ⟨v, hv, hvU⟩ := hiso.2.1.2 u hu
        exact ⟨v, ZFSet.pair_mem_funcRestrict_iff.mpr ⟨hv, hu⟩,
          fun w hw ↦ hvU w (ZFSet.pair_mem_funcRestrict_iff.mp hw).1⟩⟩
    obtain ⟨δ, hδLt, hδBnd⟩ := hZF.bdd_of_isInnerModelRegularCardinal hω2Reg hlt hfBM hfBF
    obtain ⟨α, hαW, hδα⟩ := hWUnb δ.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hδLt)
    obtain ⟨u, huθ, huα⟩ := hisoBij.2.2 α hαW
    have hαLt := hδBnd u huθ α (ZFSet.pair_mem_funcRestrict_iff.mpr ⟨huα, huθ⟩)
    exact ZFSet.mem_asymm hδα hαLt
  exact ⟨hWM, hω2M, ZFSet.funcInv W θ.toZFSet iso,
    hZF.funcInv_mem hθM hWM hisoM, hθEq ▸ ZFSet.isZFBijection_funcInv hisoBij⟩

/-- Any `A ⊆ M.modelOmegaTwo.toZFSet` in `M` with `M.HasModelEquinumerous A M.modelOmegaTwo.toZFSet`
is unbounded in `M.modelOmegaTwo.toZFSet`. -/
theorem unbounded_of_hasModelEquinumerous_omegaTwo {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {A : ZFSet.{u}} (hAM : A ∈ M) (hASub : A ⊆ M.modelOmegaTwo.toZFSet)
    (hACard : M.HasModelEquinumerous A M.modelOmegaTwo.toZFSet) :
    ∀ β ∈ M.modelOmegaTwo.toZFSet, ∃ α ∈ A, β ∈ α := by
  let hZF := hM.isZFModel
  have hωSpec := hZF.modelOmegaOne_spec
  have hω1Card : M.IsInnerModelCardinal M.modelOmegaOne := hωSpec.2.1
  have hω2Spec := hZF.stInnrModelOrdSucc_spc hω1Card.1
  have hω2Card : M.IsInnerModelCardinal M.modelOmegaTwo := hω2Spec.2.1
  have hω2M : M.modelOmegaTwo.toZFSet ∈ M := hω2Card.1
  intro β hβ
  by_contra hno
  push Not at hno
  obtain ⟨γ, hγLt, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hβ
  have hSub : A ⊆ (γ + 1).toZFSet := by
    intro α hαA
    obtain ⟨δ, _, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (hASub hαA)
    rcases lt_or_ge γ δ with hlt | hle
    · exact (hno _ hαA (Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt)).elim
    · exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (Order.lt_add_one_iff.mpr hle)
  obtain ⟨_, _, bBij, hbBijM, hbBij⟩ := hACard
  have hinjM : ZFSet.funcInv M.modelOmegaTwo.toZFSet A bBij ∈ M :=
    hZF.funcInv_mem hAM hω2M hbBijM
  have hinjBij := ZFSet.isZFBijection_funcInv hbBij
  have hinj : ZFSet.IsZFInjection M.modelOmegaTwo.toZFSet (γ + 1).toZFSet
      (ZFSet.funcInv M.modelOmegaTwo.toZFSet A bBij) :=
    ⟨⟨fun z hz ↦ by
      obtain ⟨u, hu, v, hv, rfl⟩ := ZFSet.mem_prod.mp (hinjBij.1.1 hz)
      exact ZFSet.pair_mem_prod.mpr ⟨hu, hSub hv⟩,
      hinjBij.1.2⟩, hinjBij.2.1⟩
  have hγ1Lt : γ + 1 < M.modelOmegaTwo := by
    let hrud := hZF.isRudimentaryClosed
    let htr := hZF.isTransitiveClass
    have hωM := hZF.stOmg0_toZFSet_mem
    have hγM : γ.toZFSet ∈ M := htr.mem_of_mem hω2M (Ordinal.toZFSet_mem_toZFSet_iff.mpr hγLt)
    have hω2Reg : M.IsInnerModelRegularCardinal M.modelOmegaTwo :=
      hM.stInnerModelRegCardinal_innerModelOrdSuccCard hωSpec.1.le hω1Card
    let constγ := Ordinal.omega0.toZFSet.prod {γ.toZFSet}
    have hconstM : constγ ∈ M := hrud.prod_mem hωM (hrud.singleton_mem hγM)
    have hconstFunc : ZFSet.IsFunc Ordinal.omega0.toZFSet M.modelOmegaTwo.toZFSet constγ := by
      refine ⟨fun z hz ↦ ?_, fun n hn ↦ ⟨γ.toZFSet,
        ZFSet.pair_mem_prod.mpr ⟨hn, ZFSet.mem_singleton.mpr rfl⟩, fun w hw ↦
          ZFSet.mem_singleton.mp (ZFSet.pair_mem_prod.mp hw).2⟩⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp hz
      rw [ZFSet.mem_singleton.mp hb]
      exact ZFSet.pair_mem_prod.mpr ⟨ha, Ordinal.toZFSet_mem_toZFSet_iff.mpr hγLt⟩
    obtain ⟨δ, hδLt, hδBnd⟩ := hZF.bdd_of_isInnerModelRegularCardinal hω2Reg
      (hωSpec.1.trans hω2Spec.1) hconstM hconstFunc
    have h0ω : (∅ : ZFSet.{u}) ∈ Ordinal.omega0.toZFSet :=
      Ordinal.toZFSet_zero ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr Ordinal.omega0_pos
    have hγInδ := hδBnd ∅ h0ω γ.toZFSet
      (ZFSet.pair_mem_prod.mpr ⟨h0ω, ZFSet.mem_singleton.mpr rfl⟩)
    exact (Order.add_one_le_of_lt (Ordinal.toZFSet_mem_toZFSet_iff.mp hγInδ)).trans_lt hδLt
  exact hZF.stNot_exists_isZFInjection_of_isInnerModelCrdnal hω2Card hγ1Lt
    ⟨ZFSet.funcInv M.modelOmegaTwo.toZFSet A bBij, hinjM, hinj⟩

/-- Helper: in `M.IsZFCModel`, if `X ∈ M` is `M`-countable and `f ∈ M` is a surjection `X → Y`,
then `Y` is `M`-countable. -/
theorem isModelCountable_of_surj_in {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {X Y f : ZFSet.{u}} (hXM : X ∈ M) (hYM : Y ∈ M) (hXCnt : M.IsModelCountable X)
    (hfM : f ∈ M) (hfFunc : ZFSet.IsFunc X Y f)
    (hfSurj : ∀ y ∈ Y, ∃ x ∈ X, ZFSet.pair x y ∈ f) :
    M.IsModelCountable Y := by
  let hZF := hM.isZFModel; let htr := hZF.isTransitiveClass
  let hrud := hZF.isRudimentaryClosed; let hcomp := hZF.satisfiesComprehension
  let R := (Y.prod X).sep fun q ↦ ∃ y x : M, q = ZFSet.pair y.1 x.1 ∧ ZFSet.pair x.1 y.1 ∈ f
  have hRM : R ∈ M :=
    (StDef.congr (fun xs ↦ by simp only [Function.comp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]) <|
      StDef.ex <| StDef.ex <|
        ((isDef_isPair htr).relabel ![1, 0, 2]).and
        (stDef_pairMem_const htr ⟨f, hfM⟩ 0 1)).sep_mem htr hcomp (hrud.prod_mem hYM hXM)
  obtain ⟨g, hgM, hgFunc, hgR⟩ := hM.exists_choice_func hYM hXM hRM fun y hy ↦ by
    obtain ⟨x, hxX, hxy⟩ := hfSurj y hy
    exact ⟨x, hxX, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hy, hxX⟩,
      ⟨y, htr.mem_of_mem hYM hy⟩, ⟨x, htr.mem_of_mem hXM hxX⟩, rfl, hxy⟩⟩
  have hgInj : ZFSet.IsZFInjection Y X g := by
    refine ⟨hgFunc, fun y₁ _ y₂ _ x h1 h2 ↦ ?_⟩
    obtain ⟨_, _, _, hp1, hx1⟩ := ZFSet.mem_sep.mp (hgR y₁ x h1)
    obtain ⟨_, _, _, hp2, hx2⟩ := ZFSet.mem_sep.mp (hgR y₂ x h2)
    obtain ⟨ey1, ex1⟩ := ZFSet.pair_injective hp1
    obtain ⟨ey2, ex2⟩ := ZFSet.pair_injective hp2
    obtain ⟨w, _, hwU⟩ := hfFunc.2 x (ZFSet.pair_mem_prod.mp (hgFunc.1 h1)).2
    have hx1' : ZFSet.pair x y₁ ∈ f := by rw [ey1, ex1]; exact hx1
    have hx2' : ZFSet.pair x y₂ ∈ f := by rw [ey2, ex2]; exact hx2
    exact (hwU y₁ hx1').trans (hwU y₂ hx2').symm
  refine (hM.isModelCountable_iff_modelCard_le_omega0 hYM).mpr ?_
  calc M.modelCard Y ≤ M.modelCard X :=
        (hM.modelCard_le_iff_exists_injection hYM hXM).mpr ⟨g, hgM, hgInj⟩
    _ ≤ Ordinal.omega0 := (hM.isModelCountable_iff_modelCard_le_omega0 hXM).mp hXCnt

/-- Every antichain `A ∈ M` in `cohenPSet M` is `M`-countable (`M.IsModelCountable A`). -/
theorem isModelCountable_cohenAntichain {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {A : ZFSet.{u}} (hAM : A ∈ M) (hAnti : IsModelAntichain (cohenPSet M) (cohenLeSet M) A) :
    M.IsModelCountable A := by
  let hZF := hM.isZFModel; let htr := hZF.isTransitiveClass
  have hω1M : M.modelOmegaOne.toZFSet ∈ M := hZF.modelOmegaOne_spec.2.1.1
  have hωSpec := hZF.modelOmegaOne_spec
  have hCCC := hasModelCCC_cohen hM
  obtain ⟨α, hαLt, f, hfM, hfInj⟩ := hCCC.2.2.2.2.2 A hAM hAnti.1
    fun p hp q hq hpq hcompat ↦ hAnti.2 p hp q hq hpq ⟨hAnti.1 hp, hAnti.1 hq, hcompat⟩
  have hαM : α.toZFSet ∈ M := htr.mem_of_mem hω1M (Ordinal.toZFSet_mem_toZFSet_iff.mpr hαLt)
  refine (hM.isModelCountable_iff_modelCard_le_omega0 hAM).mpr ?_
  by_contra hnot
  push Not at hnot
  have hCardLe : M.modelCard A ≤ α := by
    calc M.modelCard A ≤ M.modelCard α.toZFSet :=
          (hM.modelCard_le_iff_exists_injection hAM hαM).mpr ⟨f, hfM, hfInj⟩
      _ ≤ α := hM.modelCard_toZFSet_le hαM
  have hCardOmega1 : M.modelOmegaOne ≤ M.modelCard A :=
    hωSpec.2.2 (M.modelCard A) hnot (hM.isInnerModelCardinal_modelCard hAM)
  exact (hCardOmega1.trans hCardLe).not_gt hαLt

/-- Every nice subset name `niceSubName ∅ X (cohenPSet M) F` for a subset of an `M`-countable set
`X ∈ M` has an `M`-countable support `S ∈ M` (`HasSupport {x | x.1 ∈ S} τ`). -/
theorem exists_countable_support_niceSubName {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {X F : ZFSet.{u}} (hXM : X ∈ M) (hXCnt : M.IsModelCountable X)
    (hFM : F ∈ M) (hFFunc : ZFSet.IsFunc X (antichainsM M (cohenPSet M) (cohenLeSet M)) F) :
    let τ := niceSubName ∅ X (cohenPSet M) F
    ∃ S ∈ M, S ⊆ M.modelOmegaTwo.toZFSet ∧ M.IsModelCountable S ∧
      HasSupport ({x : OmegaTwoIdx M | x.1 ∈ S} : Set (OmegaTwoIdx M)) τ := by
  let hZF := hM.isZFModel; let htr := hZF.isTransitiveClass
  let hrud := hZF.isRudimentaryClosed; let hcomp := hZF.satisfiesComprehension
  have hωM := hZF.stOmg0_toZFSet_mem
  have hω2M : M.modelOmegaTwo.toZFSet ∈ M :=
    (hZF.stInnrModelOrdSucc_spc hZF.modelOmegaOne_spec.2.1.1).2.1.1
  obtain ⟨hPM, _⟩ := cohenPSet_mem_and_cohenLeSet_mem hZF hω2M
  let τ := niceSubName ∅ X (cohenPSet M) F
  have hτM : τ ∈ M := hZF.niceSubName_mem hrud.empty_mem hXM hPM hFM
  let S := M.modelOmegaTwo.toZFSet.sep fun α ↦
    ∃ c p : M, ZFSet.pair c.1 p.1 ∈ τ ∧ ∃ b : M, ZFSet.pair α b.1 ∈ p.1
  have hSM : S ∈ M :=
    (StDef.congr (fun xs ↦ by simp only [Function.comp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]) <|
      StDef.ex <| StDef.ex <|
        (stDef_pairMem_const htr ⟨τ, hτM⟩ 1 0).and <|
        StDef.ex ((isDef_pairMem htr).relabel (![3, 0, 1] : Fin 3 → Fin 4))).sep_mem
      htr hcomp hω2M
  have hEmptyCnt : M.IsModelCountable (∅ : ZFSet.{u}) := by
    refine (hM.isModelCountable_iff_modelCard_le_omega0 hrud.empty_mem).mpr ?_
    calc M.modelCard (∅ : ZFSet.{u}) ≤ M.modelCard Ordinal.omega0.toZFSet :=
          (hM.modelCard_le_iff_exists_injection hrud.empty_mem hωM).mpr
            ⟨∅, hrud.empty_mem, ⟨fun _ hz ↦ (ZFSet.notMem_empty _ hz).elim,
              fun a ha ↦ (ZFSet.notMem_empty a ha).elim⟩,
             fun a ha ↦ (ZFSet.notMem_empty a ha).elim⟩
      _ = Ordinal.omega0 :=
          hM.modelCard_toZFSet_of_isInnerModelCardinal hM.isInnerModelCardinal_omega0
  let FamA := (M.powersetIn (cohenPSet M)).sep fun A ↦ ∃ x : M, x.1 ∈ X ∧ ZFSet.pair x.1 A ∈ F
  have hFamAM : FamA ∈ M :=
    (StDef.ex ((StDef.of_mem_const 0 ⟨X, hXM⟩).and
      (stDef_pairMem_const htr ⟨F, hFM⟩ 0 1))).sep_mem htr hcomp (hZF.powersetIn_mem hPM)
  have hFamACnt : M.IsModelCountable FamA := by
    by_cases hXne : X = ∅
    · have hEmpty : FamA = ∅ := by
        ext A
        simp only [FamA, ZFSet.mem_sep, hXne, ZFSet.notMem_empty, false_and, exists_false,
          and_false]
      rw [hEmpty]; exact hEmptyCnt
    · let surj := (X.prod FamA).sep fun q ↦ ∃ x A : M,
        x.1 ∈ X ∧ A.1 ∈ FamA ∧ q = ZFSet.pair x.1 A.1 ∧ ZFSet.pair x.1 A.1 ∈ F
      have hsurjM : surj ∈ M :=
        (StDef.congr (fun xs ↦ by simp only [Function.comp_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val]) <|
          StDef.ex <| StDef.ex <| (StDef.of_mem_const 1 ⟨X, hXM⟩).and <|
            (StDef.of_mem_const 0 ⟨FamA, hFamAM⟩).and <|
            ((isDef_isPair htr).relabel ![1, 0, 2]).and
            (stDef_pairMem_const htr ⟨F, hFM⟩ 1 0)).sep_mem htr hcomp (hrud.prod_mem hXM hFamAM)
      refine isModelCountable_of_surj_in hM hXM hFamAM hXCnt hsurjM
        ⟨fun q hq ↦ (ZFSet.mem_sep.mp hq).1, fun x hx ↦ ?_⟩ ?_
      · obtain ⟨A, hxA, hxAU⟩ := hFFunc.2 x hx
        have hAAnti := mem_antichainsM_iff.mp (ZFSet.pair_mem_prod.mp (hFFunc.1 hxA)).2
        have hAFam : A ∈ FamA := ZFSet.mem_sep.mpr ⟨mem_powersetIn_iff.mpr ⟨hAAnti.2.1, hAAnti.1⟩,
          ⟨x, htr.mem_of_mem hXM hx⟩, hx, hxA⟩
        refine ⟨A, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hx, hAFam⟩,
          ⟨x, htr.mem_of_mem hXM hx⟩, ⟨A, hAAnti.1⟩, hx, hAFam, rfl, hxA⟩, fun A' hA' ↦ ?_⟩
        obtain ⟨_, x', A'', _, _, hpEq, hxA'⟩ := ZFSet.mem_sep.mp hA'
        obtain ⟨ex, eA⟩ := ZFSet.pair_injective hpEq
        rw [eA]; exact hxAU A''.1 (ex ▸ hxA')
      · intro A hAFam
        obtain ⟨_, x, hxX, hxA⟩ := ZFSet.mem_sep.mp hAFam
        exact ⟨x.1, hxX, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hxX, hAFam⟩,
          x, ⟨A, htr.mem_of_mem hFamAM hAFam⟩, hxX, hAFam, rfl, hxA⟩⟩
  have hAllCondsCnt : M.IsModelCountable (ZFSet.sUnion FamA) := by
    refine hM.pfa_countable_sUnion hFamACnt fun A hAFam ↦ ?_
    obtain ⟨_, x, hxX, hxA⟩ := ZFSet.mem_sep.mp hAFam
    have hAAnti := mem_antichainsM_iff.mp (ZFSet.pair_mem_prod.mp (hFFunc.1 hxA)).2
    exact isModelCountable_cohenAntichain hM hAAnti.1 hAAnti.2
  let UConds := ZFSet.sUnion FamA
  have hUCondsM : UConds ∈ M := hrud.sUnion_mem hFamAM
  let DomFam := (M.powersetIn M.modelOmegaTwo.toZFSet).sep fun D ↦
    ∃ p : M, p.1 ∈ UConds ∧ ∀ a : M, a.1 ∈ D ↔ ∃ b : M, ZFSet.pair a.1 b.1 ∈ p.1
  have hDomFamM : DomFam ∈ M :=
    (StDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val]) <|
      StDef.ex <| (StDef.of_mem_const 0 ⟨UConds, hUCondsM⟩).and <|
        StDef.all ((StDef.of_mem 0 2).iff
          (StDef.ex ((isDef_pairMem htr).relabel (![1, 0, 2] : Fin 3 → Fin 4))))).sep_mem
      htr hcomp (hZF.powersetIn_mem hω2M)
  have hDomIff : ∀ D, D ∈ DomFam ↔
      D ∈ M.powersetIn M.modelOmegaTwo.toZFSet ∧ ∃ p ∈ UConds, D = p.dom := by
    intro D
    simp only [DomFam, ZFSet.mem_sep]
    refine and_congr_right fun hDP ↦ ?_
    have hDM := (mem_powersetIn_iff.mp hDP).2
    constructor
    · rintro ⟨p, hpU, hiff⟩
      refine ⟨p.1, hpU, ?_⟩
      ext a
      rw [ZFSet.mem_dom_iff]
      constructor
      · intro haD
        obtain ⟨b, hab⟩ := (hiff ⟨a, htr.mem_of_mem hDM haD⟩).mp haD
        exact ⟨b.1, hab⟩
      · rintro ⟨b, hab⟩
        exact (hiff ⟨a, pair_left_mem htr (htr.mem_of_mem p.2 hab)⟩).mpr
          ⟨⟨b, pair_right_mem htr (htr.mem_of_mem p.2 hab)⟩, hab⟩
    · rintro ⟨p, hpU, rfl⟩
      refine ⟨⟨p, htr.mem_of_mem hUCondsM hpU⟩, hpU, fun a ↦ ?_⟩
      rw [ZFSet.mem_dom_iff]
      exact ⟨fun ⟨b, hab⟩ ↦
          ⟨⟨b, pair_right_mem htr (htr.mem_of_mem (htr.mem_of_mem hUCondsM hpU) hab)⟩, hab⟩,
        fun ⟨b, hab⟩ ↦ ⟨b.1, hab⟩⟩
  have hDomFamCnt : M.IsModelCountable DomFam := by
    by_cases hUne : UConds = ∅
    · have hEmpty : DomFam = ∅ := by ext D; rw [hDomIff]; simp [hUne]
      rw [hEmpty]; exact hEmptyCnt
    · let surj := (UConds.prod DomFam).sep fun q ↦ ∃ p D : M,
        p.1 ∈ UConds ∧ D.1 ∈ DomFam ∧ q = ZFSet.pair p.1 D.1 ∧
        ∀ a : M, a.1 ∈ D.1 ↔ ∃ b : M, ZFSet.pair a.1 b.1 ∈ p.1
      have hsurjM : surj ∈ M :=
        (StDef.congr (fun xs ↦ by simp only [Function.comp_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val]) <|
          StDef.ex <| StDef.ex <| (StDef.of_mem_const 1 ⟨UConds, hUCondsM⟩).and <|
            (StDef.of_mem_const 0 ⟨DomFam, hDomFamM⟩).and <|
            ((isDef_isPair htr).relabel ![1, 0, 2]).and
            (StDef.all ((StDef.of_mem 0 1).iff
              (StDef.ex ((isDef_pairMem htr).relabel (![1, 0, 3] : Fin 3 → Fin 5)))))).sep_mem
          htr hcomp (hrud.prod_mem hUCondsM hDomFamM)
      refine isModelCountable_of_surj_in hM hUCondsM hDomFamM hAllCondsCnt hsurjM
        ⟨fun q hq ↦ (ZFSet.mem_sep.mp hq).1, fun p hp ↦ ?_⟩ ?_
      · obtain ⟨A, hAFam, hpA⟩ := ZFSet.mem_sUnion.mp hp
        obtain ⟨_, x, hxX, hxA⟩ := ZFSet.mem_sep.mp hAFam
        have hAAnti := mem_antichainsM_iff.mp (ZFSet.pair_mem_prod.mp (hFFunc.1 hxA)).2
        have hpP : p ∈ cohenPSet M := hAAnti.2.1 hpA
        obtain ⟨q₀, hq₀Eq⟩ := (mem_cohenPSet_iff hZF hω2M).mp hpP
        have hdomSub : p.dom ⊆ M.modelOmegaTwo.toZFSet := fun u hu ↦ by
          obtain ⟨v, huv⟩ := ZFSet.mem_dom_iff.mp hu
          rw [hq₀Eq] at huv
          obtain ⟨y, _, hpEq⟩ := (CohenCond.mem_toZFSet_iff (p := q₀)).mp huv
          exact (ZFSet.pair_injective hpEq).1 ▸ y.1.2
        have hDFam : p.dom ∈ DomFam := (hDomIff _).mpr
          ⟨mem_powersetIn_iff.mpr ⟨hdomSub, hZF.stDmMem (htr.mem_of_mem hPM hpP)⟩, p, hp, rfl⟩
        have hiff0 : ∀ a : M, a.1 ∈ p.dom ↔ ∃ b : M, ZFSet.pair a.1 b.1 ∈ p := fun a ↦ by
          rw [ZFSet.mem_dom_iff]
          exact ⟨fun ⟨b, hab⟩ ↦
              ⟨⟨b, pair_right_mem htr (htr.mem_of_mem (htr.mem_of_mem hPM hpP) hab)⟩, hab⟩,
            fun ⟨b, hab⟩ ↦ ⟨b.1, hab⟩⟩
        refine ⟨p.dom, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hp, hDFam⟩,
          ⟨p, htr.mem_of_mem hPM hpP⟩, ⟨p.dom, hZF.stDmMem (htr.mem_of_mem hPM hpP)⟩,
          hp, hDFam, rfl, hiff0⟩, fun D' hD' ↦ ?_⟩
        obtain ⟨_, p', D'', _, _, hpEq, hiff'⟩ := ZFSet.mem_sep.mp hD'
        obtain ⟨ep, eD⟩ := ZFSet.pair_injective hpEq
        rw [eD]
        ext a
        rw [ZFSet.mem_dom_iff]
        constructor
        · intro haD
          obtain ⟨b, hab⟩ := (hiff' ⟨a, htr.mem_of_mem D''.2 haD⟩).mp haD
          exact ⟨b.1, ep ▸ hab⟩
        · rintro ⟨b, hab⟩
          exact (hiff' ⟨a, pair_left_mem htr (htr.mem_of_mem (htr.mem_of_mem hPM hpP) hab)⟩).mpr
            ⟨⟨b, pair_right_mem htr (htr.mem_of_mem (htr.mem_of_mem hPM hpP) hab)⟩, ep.symm ▸ hab⟩
      · intro D hDFam
        obtain ⟨_, p, hpU, rfl⟩ := (hDomIff D).mp hDFam
        have hpM := htr.mem_of_mem hUCondsM hpU
        refine ⟨p, hpU, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hpU, hDFam⟩,
          ⟨p, hpM⟩, ⟨p.dom, hZF.stDmMem hpM⟩, hpU, hDFam, rfl, fun a ↦ ?_⟩⟩
        rw [ZFSet.mem_dom_iff]
        exact ⟨fun ⟨b, hab⟩ ↦ ⟨⟨b, pair_right_mem htr (htr.mem_of_mem hpM hab)⟩, hab⟩,
          fun ⟨b, hab⟩ ↦ ⟨b.1, hab⟩⟩
  have hUDomCnt : M.IsModelCountable (ZFSet.sUnion DomFam) := by
    refine hM.pfa_countable_sUnion hDomFamCnt fun D hDFam ↦ ?_
    obtain ⟨_, p, hpU, rfl⟩ := (hDomIff D).mp hDFam
    obtain ⟨A, hAFam, hpA⟩ := ZFSet.mem_sUnion.mp hpU
    obtain ⟨_, x, hxX, hxA⟩ := ZFSet.mem_sep.mp hAFam
    have hAAnti := mem_antichainsM_iff.mp (ZFSet.pair_mem_prod.mp (hFFunc.1 hxA)).2
    have hpP : p ∈ cohenPSet M := hAAnti.2.1 hpA
    obtain ⟨q₀, hq₀Eq⟩ := (mem_cohenPSet_iff hZF hω2M).mp hpP
    have hFin : M.IsModelFinite p.dom := by
      refine hZF.isModelFinite_iff_card_lt_aleph0.mpr
        ⟨hZF.stDmMem (htr.mem_of_mem hPM hpP), ?_⟩
      have hsub : p.dom ⊆ ZFSet.iUnion fun y : q₀.dom ↦ {y.1.1} := fun u hu ↦ by
        obtain ⟨v, huv⟩ := ZFSet.mem_dom_iff.mp hu
        rw [hq₀Eq] at huv
        obtain ⟨y, hy, hpEq⟩ := (CohenCond.mem_toZFSet_iff (p := q₀)).mp huv
        obtain ⟨rfl, _⟩ := ZFSet.pair_injective hpEq
        exact ZFSet.mem_iUnion.mpr ⟨⟨y.1, CohenCond.mem_dom_iff.mpr ⟨y.2, hy⟩⟩,
          ZFSet.mem_singleton.mpr rfl⟩
      refine (ZFSet.card_le_of_subset hsub).trans_lt ?_
      apply Cardinal.lift_lt.{u, u + 1}.mp
      rw [← ZFSet.cardinalMk_coe_sort, Cardinal.lift_aleph0]
      have hsurj : Function.Surjective
          (fun y : q₀.dom ↦ (⟨y.1.1, ZFSet.mem_iUnion.mpr ⟨y, ZFSet.mem_singleton.mpr rfl⟩⟩ :
            ↥(ZFSet.iUnion fun z : q₀.dom ↦ {z.1.1}))) := by
        rintro ⟨u, hu⟩
        obtain ⟨y, hy⟩ := ZFSet.mem_iUnion.mp hu
        exact ⟨y, Subtype.ext (ZFSet.mem_singleton.mp hy).symm⟩
      exact (Cardinal.mk_le_of_surjective hsurj).trans_lt Cardinal.mk_lt_aleph0
    obtain ⟨_, nFin, hnFinω, fFin, hfFinM, hfFinBij⟩ := hFin
    obtain ⟨mFin, hmFinLt, hmFinEq⟩ := Ordinal.mem_toZFSet_iff.mp hnFinω
    refine (hM.isModelCountable_iff_modelCard_le_omega0
      (hZF.stDmMem (htr.mem_of_mem hPM hpP))).mpr ?_
    calc M.modelCard p.dom ≤ M.modelCard Ordinal.omega0.toZFSet :=
          (hM.modelCard_le_iff_exists_injection (hZF.stDmMem (htr.mem_of_mem hPM hpP)) hωM).mpr
            ⟨fFin, hfFinM, ⟨fun z hz ↦ by
              obtain ⟨u, hu, v, hv, rfl⟩ := ZFSet.mem_prod.mp (hfFinBij.1.1 hz)
              obtain ⟨α, hαLt, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (hmFinEq ▸ hv)
              exact ZFSet.pair_mem_prod.mpr ⟨hu, Ordinal.toZFSet_mem_toZFSet_iff.mpr
                (hαLt.trans hmFinLt)⟩,
              hfFinBij.1.2⟩, hfFinBij.2.1⟩
      _ = Ordinal.omega0 :=
          hM.modelCard_toZFSet_of_isInnerModelCardinal hM.isInnerModelCardinal_omega0
  have hSSubUDom : S ⊆ ZFSet.sUnion DomFam := by
    intro α hαS
    obtain ⟨_, c, p, hcp, b, hαb⟩ := ZFSet.mem_sep.mp hαS
    obtain ⟨x, hxX, w, hpP, hEq, A, hxA, hpA⟩ := mem_niceSubName_iff.mp hcp
    obtain ⟨_, rfl⟩ := ZFSet.pair_injective hEq
    have hAAnti := mem_antichainsM_iff.mp (ZFSet.pair_mem_prod.mp (hFFunc.1 hxA)).2
    have hAFam : A ∈ FamA := ZFSet.mem_sep.mpr ⟨mem_powersetIn_iff.mpr ⟨hAAnti.2.1, hAAnti.1⟩,
      ⟨x, htr.mem_of_mem hXM hxX⟩, hxX, hxA⟩
    have hpU : p.1 ∈ UConds := ZFSet.mem_sUnion.mpr ⟨A, hAFam, hpA⟩
    obtain ⟨q₀, hq₀Eq⟩ := (mem_cohenPSet_iff hZF hω2M).mp hpP
    have hDFam : p.1.dom ∈ DomFam := (hDomIff _).mpr
      ⟨mem_powersetIn_iff.mpr ⟨fun u hu ↦ by
        obtain ⟨v, huv⟩ := ZFSet.mem_dom_iff.mp hu
        rw [hq₀Eq] at huv
        obtain ⟨y, _, hpEq⟩ := (CohenCond.mem_toZFSet_iff (p := q₀)).mp huv
        exact (ZFSet.pair_injective hpEq).1 ▸ y.1.2, hZF.stDmMem p.2⟩, p.1, hpU, rfl⟩
    exact ZFSet.mem_sUnion.mpr ⟨p.1.dom, hDFam, ZFSet.mem_dom_iff.mpr ⟨b.1, hαb⟩⟩
  refine ⟨S, hSM, ZFSet.sep_subset, ?_, ?_⟩
  · refine (hM.isModelCountable_iff_modelCard_le_omega0 hSM).mpr ?_
    calc M.modelCard S ≤ M.modelCard (ZFSet.sUnion DomFam) :=
          hM.modelCard_le_of_subset hSM (hrud.sUnion_mem hDomFamM) hSSubUDom
      _ ≤ Ordinal.omega0 :=
          (hM.isModelCountable_iff_modelCard_le_omega0 (hrud.sUnion_mem hDomFamM)).mp hUDomCnt
  · rw [hasSupport_iff]
    intro c p hcp
    obtain ⟨x, hxX, w, hpP, hEq, _⟩ := mem_niceSubName_iff.mp hcp
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
    obtain ⟨q₀, hq₀Eq⟩ := (mem_cohenPSet_iff hZF hω2M).mp hpP
    refine ⟨⟨q₀, hq₀Eq, fun β hβ ↦ ?_⟩, hasSupport_checkName _ x⟩
    obtain ⟨b, hb⟩ := CohenCond.mem_dom_iff.mp hβ
    have hbM : boolToZF b ∈ M := by
      cases b
      · exact hrud.empty_mem
      · exact hrud.singleton_mem hrud.empty_mem
    have hmemP : ZFSet.pair β.1 (boolToZF b) ∈ p := by
      rw [hq₀Eq]
      exact (CohenCond.mem_toZFSet_iff (p := q₀)).mpr ⟨(β, b), hb, rfl⟩
    exact ZFSet.mem_sep.mpr ⟨β.2, ⟨ZFSet.checkName ∅ x, hZF.stChckNam_mem hrud.empty_mem
        (htr.mem_of_mem hXM hxX)⟩, ⟨p, htr.mem_of_mem hPM hpP⟩, hcp, ⟨boolToZF b, hbM⟩, hmemP⟩

end InternalDeltaSystems

end Papers.arxiv_2412_11191

end
