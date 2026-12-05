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


public import Papers.arxiv_2412_11191.InternalDeltaExtraction

/-!
# Internal $\Delta$-System Lemma on $\omega_2^M$ under $\mathsf{CH}$

This module proves the $\Delta$-system lemma from Section 2.4 of Damian Głodkowski and Piotr
Koszmider, *Products of C*-algebras that do not embed into the Calkin algebra*
(`arXiv:2412.11191`), relativized to any transitive $\mathrm{ZFC}$-model class `M : ZFClass.{u}`
(`hM : M.IsZFCModel`) satisfying internal $\mathsf{CH}$ (`M.HasModelContinuumEq M.modelOmegaOne`),
under standard Lean axioms, together with internal $\omega_1^M$-bounding and hitting helpers.

## Main declarations

- `Papers.arxiv_2412_11191.exists_deltaSystem_omegaTwo_in_model`: internal $\Delta$-system lemma
  on $\omega_2^M$ under internal $\mathsf{CH}$ (`M.HasModelContinuumEq M.modelOmegaOne`).
- `Papers.arxiv_2412_11191.bad_hitting_inj_omegaOne`,
  `Papers.arxiv_2412_11191.sUnion_ran_countable_inj_omegaOne`,
  `Papers.arxiv_2412_11191.bounded_omegaTwo_of_inj_omegaOne`,
  `Papers.arxiv_2412_11191.ran_inj_omegaOne_of_dom_inj_omegaOne`: internal cardinality and
  hitting bounds below $\omega_2^M$.

## Source correspondence

- Lemma `\label{Delta_lemma_CH}` (relativized to `M`): `exists_deltaSystem_omegaTwo_in_model`.

## Formalization Notes

None.
-/

public section

open FirstOrder FirstOrder.Language Set ZFClass
open scoped Cardinal Ordinal

namespace Papers.arxiv_2412_11191

universe u

section InternalDeltaSystemModel

/-! ### 0. Internal Cardinality, Bounding, and Hitting Helpers -/

private lemma zfApp_eq_of_isPartialFunc {f x v : ZFSet.{u}}
    (hf : ZFSet.IsPartialFunc f) (hxv : ZFSet.pair x v ∈ f) :
    ZFSet.zfApp f x = v :=
  ZFSet.zfApp_eq_of_pair_mem ⟨fun z hz ↦ by
    obtain ⟨a, b, rfl⟩ := hf.1 z hz
    exact ⟨a, b, rfl⟩, hf.2⟩ hxv

private lemma zfApp_mem_of_isFunc {A B f x : ZFSet.{u}}
    (hf : ZFSet.IsFunc A B f) (hx : x ∈ A) :
    ZFSet.zfApp f x ∈ B :=
  (ZFSet.pair_mem_prod.mp (hf.1 (isFunc_pair_zfApp_mem hf hx))).2

private lemma succ_lt_modelOmegaTwo {M : ZFClass.{u}} (hZF : M.IsZFModel) {γ : Ordinal.{u}}
    (hγ : γ < M.modelOmegaTwo) : γ + 1 < M.modelOmegaTwo := by
  have hωSpec := hZF.modelOmegaOne_spec
  have hω2Spec := hZF.stInnrModelOrdSucc_spc hωSpec.2.1.1
  exact (hZF.stSuccLimit_of_isInnerModelCardinal (hωSpec.1.trans hω2Spec.1).le
    hω2Spec.2.1).succ_lt hγ

private lemma countable_inj_modelOmegaOne {M : ZFClass.{u}} (hZF : M.IsZFModel)
    {K : ZFSet.{u}} (hKCnt : M.IsModelCountable K) :
    ∃ ι ∈ M, ZFSet.IsZFInjection K M.modelOmegaOne.toZFSet ι := by
  obtain ⟨_, ι, hιM, hι⟩ := isModelCountable_iff.mp hKCnt
  have hωSub : Ordinal.omega0.toZFSet ⊆ M.modelOmegaOne.toZFSet := fun u hu ↦ by
    obtain ⟨n, hn, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hu
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hn.trans hZF.modelOmegaOne_spec.1)
  exact ⟨ι, hιM, hι.mono_codomain hωSub⟩

private lemma sUnion_ordinals_mem_omegaTwo {M : ZFClass.{u}} {R : ZFSet.{u}} {δ₀ : Ordinal.{u}}
    (hδ₀Lt : δ₀ < M.modelOmegaTwo)
    (hR : ∀ y ∈ R, y ∈ M.modelOmegaTwo.toZFSet ∧ y ⊆ δ₀.toZFSet) :
    ZFSet.sUnion R ∈ M.modelOmegaTwo.toZFSet := by
  let δ := ZFSet.sUnion R
  have hδSubδ₀ : δ ⊆ δ₀.toZFSet := fun z hz ↦ by
    obtain ⟨y, hyR, hzy⟩ := ZFSet.mem_sUnion.mp hz
    exact (hR y hyR).2 hzy
  let SSup : Set Ordinal.{u} := {ζ : Ordinal.{u} | δ ⊆ ζ.toZFSet}
  have hSSupNe : SSup.Nonempty := ⟨δ₀, hδSubδ₀⟩
  let δo := WellFounded.min (wellFounded_lt (α := Ordinal.{u})) SSup hSSupNe
  have hδSubδo : δ ⊆ δo.toZFSet :=
    WellFounded.min_mem (wellFounded_lt (α := Ordinal.{u})) SSup hSSupNe
  have hδoLe : δo ≤ δ₀ := WellFoundedLT.min_le hδSubδ₀
  have hδEq : δ = δo.toZFSet := by
    refine ZFSet.ext fun z ↦ ⟨fun hz ↦ hδSubδo hz, fun hz ↦ ?_⟩
    obtain ⟨ζ, hζLt, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
    by_contra hnotδ
    have hSubζ : δ ⊆ ζ.toZFSet := fun u hu ↦ by
      obtain ⟨y, hyR, huy⟩ := ZFSet.mem_sUnion.mp hu
      obtain ⟨oy, _, hoyEq⟩ := Ordinal.mem_toZFSet_iff.mp (hR y hyR).1
      have hySubδ : y ⊆ δ := fun w hw ↦ ZFSet.mem_sUnion.mpr ⟨y, hyR, hw⟩
      have hoyLe : oy ≤ ζ := not_lt.mp fun hgt ↦
        hnotδ (hySubδ (hoyEq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt))
      obtain ⟨ou, houLt, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (hoyEq.symm ▸ huy)
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (houLt.trans_le hoyLe)
    exact WellFounded.not_lt_min (wellFounded_lt (α := Ordinal.{u})) SSup hSubζ hζLt
  change δ ∈ M.modelOmegaTwo.toZFSet
  rw [hδEq]
  exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hδoLe.trans_lt hδ₀Lt)

/-- Any subset `U ⊆ ω_2^M` in `M` that injects into `ω_1^M` inside `M` is bounded below
some ordinal in `ω_2^M`. -/
theorem bounded_omegaTwo_of_inj_omegaOne {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {U : ZFSet.{u}} (hUM : U ∈ M) (hUSub : U ⊆ M.modelOmegaTwo.toZFSet)
    (hUInj : ∃ ι ∈ M, ZFSet.IsZFInjection U M.modelOmegaOne.toZFSet ι) :
    ∃ δ ∈ M.modelOmegaTwo.toZFSet, U ⊆ δ := by
  let hZF := hM.isZFModel
  have hωSpec := hZF.modelOmegaOne_spec
  have hω1M : M.modelOmegaOne.toZFSet ∈ M := hωSpec.2.1.1
  have hω2Spec := hZF.stInnrModelOrdSucc_spc hω1M
  have hω2Card : M.IsInnerModelCardinal M.modelOmegaTwo := hω2Spec.2.1
  have hNotUnb : ¬ ∀ β ∈ M.modelOmegaTwo.toZFSet, ∃ α ∈ U, β ∈ α := by
    intro hUnb
    obtain ⟨_, _, fU, hfUM, hfUBij⟩ := hasModelEquinumerous_omegaTwo_of_unbounded hM hUM hUSub hUnb
    obtain ⟨ι, hιM, hι⟩ := hUInj
    let g := ZFSet.funcComp M.modelOmegaTwo.toZFSet M.modelOmegaOne.toZFSet
      (ZFSet.funcInv M.modelOmegaTwo.toZFSet U fU) ι
    have hgM : g ∈ M := hZF.funcComp_mem hω2Card.1 hUM hω1M
      (hZF.funcInv_mem hUM hω2Card.1 hfUM) hιM (ZFSet.isZFBijection_funcInv hfUBij).1.1
    have hgInj : ZFSet.IsZFInjection M.modelOmegaTwo.toZFSet M.modelOmegaOne.toZFSet g :=
      ZFSet.isZFInjection_funcComp (ZFSet.isZFBijection_funcInv hfUBij).isZFInjection hι
    exact hZF.stNot_exists_isZFInjection_of_isInnerModelCrdnal hω2Card hω2Spec.1 ⟨g, hgM, hgInj⟩
  push Not at hNotUnb
  obtain ⟨β, hβΩ2, hβNo⟩ := hNotUnb
  obtain ⟨βo, hβoLt, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hβΩ2
  refine ⟨(βo + 1).toZFSet,
    Ordinal.toZFSet_mem_toZFSet_iff.mpr (succ_lt_modelOmegaTwo hZF hβoLt), fun α hαU ↦ ?_⟩
  obtain ⟨αo, _, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (hUSub hαU)
  have hle : αo ≤ βo := not_lt.mp fun hlt ↦ hβNo αo.toZFSet hαU
    (Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt)
  exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (Order.lt_add_one_iff.mpr hle)

/-- For any partial function `f ∈ M` whose domain injects into `ω_1^M` inside `M`, its range
also injects into `ω_1^M` inside `M`. -/
theorem ran_inj_omegaOne_of_dom_inj_omegaOne {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {f : ZFSet.{u}} (hfM : f ∈ M) (hfPF : ZFSet.IsPartialFunc f)
    (hDomInj : ∃ ι ∈ M, ZFSet.IsZFInjection f.dom M.modelOmegaOne.toZFSet ι) :
    ∃ ι ∈ M, ZFSet.IsZFInjection f.ran M.modelOmegaOne.toZFSet ι := by
  let hZF := hM.isZFModel
  have hDM : f.dom ∈ M := hZF.stDmMem hfM
  have hRM : f.ran ∈ M := hZF.ran_mem hfM
  have hω1M : M.modelOmegaOne.toZFSet ∈ M := hZF.modelOmegaOne_spec.2.1.1
  let rel := ZFSet.funcInv f.ran f.dom f
  have hrelM : rel ∈ M := hZF.funcInv_mem hDM hRM hfM
  obtain ⟨g, hgM, hgFunc, hgRel⟩ := hM.exists_choice_func hRM hDM hrelM fun y hyR ↦ by
    obtain ⟨x, hxy⟩ := ZFSet.mem_ran_iff.mp hyR
    have hxD : x ∈ f.dom := ZFSet.mem_dom_iff.mpr ⟨y, hxy⟩
    exact ⟨x, hxD, ZFSet.pair_mem_funcInv_iff.mpr ⟨hyR, hxD, hxy⟩⟩
  have hgInj : ZFSet.IsZFInjection f.ran f.dom g :=
    ⟨hgFunc, fun y₁ _ y₂ _ x h1 h2 ↦
      hfPF.2 x y₁ y₂ (ZFSet.pair_mem_funcInv_iff.mp (hgRel y₁ x h1)).2.2
        (ZFSet.pair_mem_funcInv_iff.mp (hgRel y₂ x h2)).2.2⟩
  obtain ⟨ι, hιM, hι⟩ := hDomInj
  exact ⟨ZFSet.funcComp f.ran M.modelOmegaOne.toZFSet g ι,
    hZF.funcComp_mem hRM hDM hω1M hgM hιM hgFunc.1, ZFSet.isZFInjection_funcComp hgInj hι⟩

/-- For a pairwise disjoint internal family `P : A → P^M(X)` and a set `K ∈ M` injecting
into `ω_1^M`, the set `{α ∈ A | P(α) ∩ K ≠ ∅}` belongs to `M` and injects into `ω_1^M`. -/
theorem bad_hitting_inj_omegaOne {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {A X P K : ZFSet.{u}} (hAM : A ∈ M) (hPM : P ∈ M) (hKM : K ∈ M)
    (hPFunc : ZFSet.IsFunc A (M.powersetIn X) P)
    (hPDisj : ∀ α ∈ A, ∀ β ∈ A, α ≠ β → ZFSet.zfApp P α ∩ ZFSet.zfApp P β = ∅)
    (hKInj : ∃ ιK ∈ M, ZFSet.IsZFInjection K M.modelOmegaOne.toZFSet ιK) :
    let Bad := A.sep fun α ↦ ZFSet.zfApp P α ∩ K ≠ ∅
    Bad ∈ M ∧ ∃ ι ∈ M, ZFSet.IsZFInjection Bad M.modelOmegaOne.toZFSet ι := by
  let hZF := hM.isZFModel; let htr := hZF.isTransitiveClass
  let hrud := hZF.isRudimentaryClosed; let hcomp := hZF.satisfiesComprehension
  have hω1M : M.modelOmegaOne.toZFSet ∈ M := hZF.modelOmegaOne_spec.2.1.1
  let Bad := A.sep fun α ↦ ZFSet.zfApp P α ∩ K ≠ ∅
  have hBadEq : Bad = A.sep fun α ↦
      α ∈ A ∧ ∃ x Y : ZFSet.{u}, x ∈ K ∧ ZFSet.pair α Y ∈ P ∧ x ∈ Y := by
    ext α
    simp only [Bad, ZFSet.mem_sep]
    refine and_congr_right fun hαA ↦ ⟨fun hne ↦ ?_, fun ⟨_, x, Y, hxK, hαY, hxY⟩ hEmpty ↦ ?_⟩
    · refine ⟨hαA, ?_⟩
      by_contra hno
      push Not at hno
      refine hne (ZFSet.ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ (ZFSet.notMem_empty x hx).elim⟩)
      obtain ⟨hxP, hxK⟩ := ZFSet.mem_inter.mp hx
      exact (hno x (ZFSet.zfApp P α) hxK (isFunc_pair_zfApp_mem hPFunc hαA) hxP).elim
    · rw [← zfApp_eq_of_isPartialFunc hPFunc.isPartialFunc hαY] at hxY
      have hxInter : x ∈ ZFSet.zfApp P α ∩ K := ZFSet.mem_inter.mpr ⟨hxY, hxK⟩
      rw [hEmpty] at hxInter
      exact ZFSet.notMem_empty x hxInter
  have hBadM : Bad ∈ M := by
    rw [hBadEq]
    exact (StDef.congr (fun xs ↦ by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        exact and_congr_right fun _ ↦
          ⟨fun ⟨x, Y, hxK, hαY, hxY⟩ ↦ ⟨⟨x, htr.mem_of_mem hKM hxK⟩,
            ⟨Y, pair_right_mem htr (htr.mem_of_mem hPM hαY)⟩, hxK, hαY, hxY⟩,
           fun ⟨x, Y, hxK, hαY, hxY⟩ ↦ ⟨x.1, Y.1, hxK, hαY, hxY⟩⟩) <|
      (StDef.of_mem_const 0 ⟨A, hAM⟩).and <|
      StDef.ex <| StDef.ex <|
        (StDef.of_mem_const 1 ⟨K, hKM⟩).and <|
        (stDef_pairMem_const htr ⟨P, hPM⟩ 2 0).and (StDef.of_mem 1 0)).sep_mem htr hcomp hAM
  refine ⟨hBadM, ?_⟩
  let Rhit := (Bad.prod K).sep fun q ↦
    ∃ α x Y : ZFSet.{u}, q = ZFSet.pair α x ∧ ZFSet.pair α Y ∈ P ∧ x ∈ Y
  have hRhitM : Rhit ∈ M :=
    (StDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        exact ⟨fun ⟨α, x, Y, hq, hαY, hxY⟩ ↦
            ⟨⟨α, pair_left_mem htr (hq ▸ (xs 0).2)⟩,
             ⟨x, pair_right_mem htr (hq ▸ (xs 0).2)⟩,
             ⟨Y, pair_right_mem htr (htr.mem_of_mem hPM hαY)⟩, hq, hαY, hxY⟩,
          fun ⟨α, x, Y, hq, hαY, hxY⟩ ↦ ⟨α.1, x.1, Y.1, hq, hαY, hxY⟩⟩) <|
      StDef.ex <| StDef.ex <| StDef.ex <|
        ((isDef_isPair htr).relabel (![2, 1, 3] : Fin 3 → Fin 4)).and <|
        (stDef_pairMem_const htr ⟨P, hPM⟩ 2 0).and (StDef.of_mem 1 0)).sep_mem
      htr hcomp (hrud.prod_mem hBadM hKM)
  obtain ⟨φ, hφM, hφFunc, hφRel⟩ := hM.exists_choice_func hBadM hKM hRhitM fun α hαBad ↦ by
    have hα' := hαBad; rw [hBadEq] at hα'
    obtain ⟨_, _, x, Y, hxK, hαY, hxY⟩ := ZFSet.mem_sep.mp hα'
    exact ⟨x, hxK,
      ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hαBad, hxK⟩, α, x, Y, rfl, hαY, hxY⟩⟩
  have hφInj : ZFSet.IsZFInjection Bad K φ := by
    refine ⟨hφFunc, fun α₁ hα₁ α₂ hα₂ x h1 h2 ↦ ?_⟩
    by_contra hne
    obtain ⟨_, a₁, x₁, Y₁, hp1, ha₁Y₁, hx₁Y₁⟩ := ZFSet.mem_sep.mp (hφRel α₁ x h1)
    obtain ⟨_, a₂, x₂, Y₂, hp2, ha₂Y₂, hx₂Y₂⟩ := ZFSet.mem_sep.mp (hφRel α₂ x h2)
    obtain ⟨ea1, ex1⟩ := ZFSet.pair_injective hp1
    obtain ⟨ea2, ex2⟩ := ZFSet.pair_injective hp2
    subst ea1 ex1 ea2 ex2
    rw [← zfApp_eq_of_isPartialFunc hPFunc.isPartialFunc ha₁Y₁] at hx₁Y₁
    rw [← zfApp_eq_of_isPartialFunc hPFunc.isPartialFunc ha₂Y₂] at hx₂Y₂
    have hxInter : x ∈ ZFSet.zfApp P α₁ ∩ ZFSet.zfApp P α₂ := ZFSet.mem_inter.mpr ⟨hx₁Y₁, hx₂Y₂⟩
    rw [hPDisj α₁ (ZFSet.mem_sep.mp hα₁).1 α₂ (ZFSet.mem_sep.mp hα₂).1 hne] at hxInter
    exact ZFSet.notMem_empty x hxInter
  obtain ⟨ιK, hιKM, hιK⟩ := hKInj
  exact ⟨ZFSet.funcComp Bad M.modelOmegaOne.toZFSet φ ιK,
    hZF.funcComp_mem hBadM hKM hω1M hφM hιKM hφFunc.1, ZFSet.isZFInjection_funcComp hφInj hιK⟩

/-- For an index set `I ∈ M` injecting into `ω_1^M` and an internal family
`F : I → P^M(ω_2^M)` of `M`-countable subsets, `⋃ ran(F)` belongs to `M`, lies in `ω_2^M`,
and injects into `ω_1^M`. -/
theorem sUnion_ran_countable_inj_omegaOne {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {I F : ZFSet.{u}} (hIM : I ∈ M) (hFM : F ∈ M)
    (hIInj : ∃ ιI ∈ M, ZFSet.IsZFInjection I M.modelOmegaOne.toZFSet ιI)
    (hFFunc : ZFSet.IsFunc I (M.powersetIn M.modelOmegaTwo.toZFSet) F)
    (hFCnt : ∀ i ∈ I, M.IsModelCountable (ZFSet.zfApp F i)) :
    let U := ZFSet.sUnion (ZFSet.ran F)
    U ∈ M ∧ U ⊆ M.modelOmegaTwo.toZFSet ∧
      ∃ ι ∈ M, ZFSet.IsZFInjection U M.modelOmegaOne.toZFSet ι := by
  let hZF := hM.isZFModel
  have hωSpec := hZF.modelOmegaOne_spec
  have hω1Card : M.IsInnerModelCardinal M.modelOmegaOne := hωSpec.2.1
  have hω1M : M.modelOmegaOne.toZFSet ∈ M := hω1Card.1
  have hRanM : F.ran ∈ M := hZF.ran_mem hFM
  let U := F.ran.sUnion
  have hUM : U ∈ M := hZF.isRudimentaryClosed.sUnion_mem hRanM
  have hUSub : U ⊆ M.modelOmegaTwo.toZFSet := fun x hx ↦ by
    obtain ⟨Y, hyR, hxY⟩ := ZFSet.mem_sUnion.mp hx
    obtain ⟨i, hiY⟩ := ZFSet.mem_ran_iff.mp hyR
    exact (mem_powersetIn_iff.mp (ZFSet.pair_mem_prod.mp (hFFunc.1 hiY)).2).1 hxY
  have hICard : M.modelCard I ≤ M.modelOmegaOne :=
    ((hM.modelCard_le_iff_exists_injection hIM hω1M).mpr hIInj).trans_eq
      (hM.modelCard_toZFSet_of_isInnerModelCardinal hω1Card)
  have hFDomRan : ZFSet.IsFunc I F.ran F := by
    have hf := hFFunc.isPartialFunc.isFunc_dom_ran
    rwa [ZFSet.isFunc_iff_dom hFFunc] at hf
  have hRanCard : M.modelCard F.ran ≤ M.modelOmegaOne :=
    (hM.modelCard_le_of_surjection hIM hRanM hFM hFDomRan fun y hy ↦ by
      obtain ⟨i, hiy⟩ := ZFSet.mem_ran_iff.mp hy
      exact ⟨i, (ZFSet.pair_mem_prod.mp (hFFunc.1 hiy)).1, hiy⟩).trans hICard
  have hUCard : M.modelCard U ≤ M.modelOmegaOne :=
    hM.modelCard_sUnion_le hRanM hωSpec.1.le hω1Card hRanCard fun Y hY ↦ by
      obtain ⟨i, hiY⟩ := ZFSet.mem_ran_iff.mp hY
      have hiI := (ZFSet.pair_mem_prod.mp (hFFunc.1 hiY)).1
      have hYM := (mem_powersetIn_iff.mp (ZFSet.pair_mem_prod.mp (hFFunc.1 hiY)).2).2
      rw [← zfApp_eq_of_isPartialFunc hFFunc.isPartialFunc hiY] at hYM ⊢
      exact ((hM.isModelCountable_iff_modelCard_le_omega0 hYM).mp
        (hFCnt i hiI)).trans hωSpec.1.le
  exact ⟨hUM, hUSub, (hM.modelCard_le_iff_exists_injection hUM hω1M).mp
    (hUCard.trans_eq (hM.modelCard_toZFSet_of_isInnerModelCardinal hω1Card).symm)⟩

/-! ### 1. Internal $\Delta$-System Lemma on $\omega_2^M$ under $\mathsf{CH}$ -/

private noncomputable def cofOmegaOneSet (M : ZFClass.{u}) : ZFSet.{u} :=
  M.modelOmegaTwo.toZFSet.sep fun ξ ↦
    ∃ s ∈ M.funcSpaceIn M.modelOmegaOne.toZFSet M.modelOmegaTwo.toZFSet,
      (∀ i j y₁ y₂ : ZFSet.{u},
        ZFSet.pair i y₁ ∈ s → ZFSet.pair j y₂ ∈ s → i ∈ j → y₁ ∈ y₂) ∧
      (∀ i y : ZFSet.{u}, ZFSet.pair i y ∈ s → y ∈ ξ) ∧
      (∀ α ∈ ξ, ∃ i y : ZFSet.{u}, ZFSet.pair i y ∈ s ∧ α ∈ y)

private lemma cofOmegaOneSet_mem {M : ZFClass.{u}} (hZF : M.IsZFModel) :
    cofOmegaOneSet M ∈ M := by
  let htr := hZF.isTransitiveClass
  have hω1M : M.modelOmegaOne.toZFSet ∈ M := hZF.modelOmegaOne_spec.2.1.1
  have hω2M : M.modelOmegaTwo.toZFSet ∈ M := (hZF.stInnrModelOrdSucc_spc hω1M).2.1.1
  let Fω1 := M.funcSpaceIn M.modelOmegaOne.toZFSet M.modelOmegaTwo.toZFSet
  have hFω1M : Fω1 ∈ M := hZF.funcSpaceIn_mem hω1M hω2M
  exact (StDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · rintro ⟨s, hsF, hmono, hlt, hcof⟩
        refine ⟨⟨s, htr.mem_of_mem hFω1M hsF⟩, hsF,
          fun i j y₁ y₂ h1 h2 hij ↦ hmono i.1 j.1 y₁.1 y₂.1 h1 h2 hij,
          fun i y hiy ↦ hlt i.1 y.1 hiy, fun α hαξ ↦ ?_⟩
        obtain ⟨i, y, hiy, hαy⟩ := hcof α.1 hαξ
        have hiyM := htr.mem_of_mem (htr.mem_of_mem hFω1M hsF) hiy
        exact ⟨⟨i, pair_left_mem htr hiyM⟩, ⟨y, pair_right_mem htr hiyM⟩, hiy, hαy⟩
      · rintro ⟨s, hsF, hmono, hlt, hcof⟩
        refine ⟨s.1, hsF, fun i j y₁ y₂ h1 h2 hij ↦ ?_, fun i y hiy ↦ ?_, fun α hαξ ↦ ?_⟩
        · have h1M := htr.mem_of_mem s.2 h1; have h2M := htr.mem_of_mem s.2 h2
          exact hmono ⟨i, pair_left_mem htr h1M⟩ ⟨j, pair_left_mem htr h2M⟩
            ⟨y₁, pair_right_mem htr h1M⟩ ⟨y₂, pair_right_mem htr h2M⟩ h1 h2 hij
        · have hm := htr.mem_of_mem s.2 hiy
          exact hlt ⟨i, pair_left_mem htr hm⟩ ⟨y, pair_right_mem htr hm⟩ hiy
        · obtain ⟨i, y, hiy, hαy⟩ := hcof ⟨α, htr.mem_of_mem (xs 0).2 hαξ⟩ hαξ
          exact ⟨i.1, y.1, hiy, hαy⟩) <|
    StDef.ex <|
      (StDef.of_mem_const 0 ⟨Fω1, hFω1M⟩).and <|
      (StDef.all <| StDef.all <| StDef.all <| StDef.all <|
        ((isDef_pairMem htr).relabel (![3, 1, 4] : Fin 3 → Fin 6)).imp <|
        ((isDef_pairMem htr).relabel (![2, 0, 4] : Fin 3 → Fin 6)).imp <|
        (StDef.of_mem 3 2).imp (StDef.of_mem 1 0)).and <|
      (StDef.all <| StDef.all <|
        ((isDef_pairMem htr).relabel (![1, 0, 2] : Fin 3 → Fin 4)).imp (StDef.of_mem 0 3)).and <|
      (StDef.all <| (StDef.of_mem 0 2).imp <| StDef.ex <| StDef.ex <|
        ((isDef_pairMem htr).relabel (![1, 0, 3] : Fin 3 → Fin 5)).and
        (StDef.of_mem 2 0))).sep_mem htr hZF.satisfiesComprehension hω2M

private lemma bounded_of_mem_cofOmegaOneSet {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {ξ X : ZFSet.{u}} (hξE : ξ ∈ cofOmegaOneSet M) (hXM : X ∈ M) (hXSub : X ⊆ ξ)
    (hXCnt : M.IsModelCountable X) :
    ξ ≠ ∅ ∧ ∃ γ ∈ ξ, X ⊆ γ := by
  let hZF := hM.isZFModel; let htr := hZF.isTransitiveClass
  let hrud := hZF.isRudimentaryClosed; let hcomp := hZF.satisfiesComprehension
  have hωSpec := hZF.modelOmegaOne_spec
  have hω1M : M.modelOmegaOne.toZFSet ∈ M := hωSpec.2.1.1
  have hωM : Ordinal.omega0.toZFSet ∈ M := hZF.stOmg0_toZFSet_mem
  obtain ⟨hξΩ2, s, hsF, hmono, hlt, hcof⟩ := ZFSet.mem_sep.mp hξE
  obtain ⟨hsM, hsFunc⟩ := mem_funcSpaceIn_iff.mp hsF
  have h0ω1 : (∅ : ZFSet.{u}) ∈ M.modelOmegaOne.toZFSet :=
    Ordinal.toZFSet_zero ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.omega0_pos.trans hωSpec.1)
  have hξne : ξ ≠ ∅ := fun h0 ↦
    ZFSet.notMem_empty _ (h0 ▸ hlt ∅ _ (isFunc_pair_zfApp_mem hsFunc h0ω1))
  refine ⟨hξne, ?_⟩
  obtain ⟨_, ι, hιM, hι⟩ := isModelCountable_iff.mp hXCnt
  let Ridx := (Ordinal.omega0.toZFSet.prod M.modelOmegaOne.toZFSet).sep fun q ↦
    ∃ n i : ZFSet.{u}, q = ZFSet.pair n i ∧
      ((∃ x y : ZFSet.{u}, x ∈ X ∧ ZFSet.pair x n ∈ ι ∧ ZFSet.pair i y ∈ s ∧ x ∈ y) ∨
       ((∀ x ∈ X, ZFSet.pair x n ∉ ι) ∧ i = ∅))
  have hRidxM : Ridx ∈ M :=
    (StDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Subtype.ext_iff]
        constructor
        · rintro ⟨n, i, hq, hdisj⟩
          refine ⟨⟨n, pair_left_mem htr (hq ▸ (xs 0).2)⟩,
            ⟨i, pair_right_mem htr (hq ▸ (xs 0).2)⟩, hq, ?_⟩
          rcases hdisj with ⟨x, y, hxX, hxn, hiy, hxy⟩ | ⟨hno, hi0⟩
          · exact .inl ⟨⟨x, htr.mem_of_mem hXM hxX⟩,
              ⟨y, pair_right_mem htr (htr.mem_of_mem hsM hiy)⟩, hxX, hxn, hiy, hxy⟩
          · exact .inr ⟨fun x hxX ↦ hno x.1 hxX, hi0⟩
        · rintro ⟨n, i, hq, ⟨x, y, hxX, hxn, hiy, hxy⟩ | ⟨hno, hi0⟩⟩
          · exact ⟨n.1, i.1, hq, .inl ⟨x.1, y.1, hxX, hxn, hiy, hxy⟩⟩
          · exact ⟨n.1, i.1, hq,
              .inr ⟨fun x hxX ↦ hno ⟨x, htr.mem_of_mem hXM hxX⟩ hxX, hi0⟩⟩) <|
      StDef.ex <| StDef.ex <|
        ((isDef_isPair htr).relabel (![1, 0, 2] : Fin 3 → Fin 3)).and <|
        ((StDef.ex <| StDef.ex <|
          (StDef.of_mem_const 1 ⟨X, hXM⟩).and <|
          (stDef_pairMem_const htr ⟨ι, hιM⟩ 1 3).and <|
          (stDef_pairMem_const htr ⟨s, hsM⟩ 2 0).and (StDef.of_mem 1 0)).or
         ((StDef.all <| (StDef.of_mem_const 0 ⟨X, hXM⟩).imp
           ((stDef_pairMem_const htr ⟨ι, hιM⟩ 0 2).not)).and
          (StDef.of_const_eq 0 ⟨∅, hrud.empty_mem⟩)))).sep_mem
      htr hcomp (hrud.prod_mem hωM hω1M)
  obtain ⟨g, hgM, hgFunc, hgRel⟩ := hM.exists_choice_func hωM hω1M hRidxM fun n hnω ↦ by
    by_cases hex : ∃ x ∈ X, ZFSet.pair x n ∈ ι
    · obtain ⟨x, hxX, hxn⟩ := hex
      obtain ⟨i, y, hiy, hxy⟩ := hcof x (hXSub hxX)
      have hiω1 := (ZFSet.pair_mem_prod.mp (hsFunc.1 hiy)).1
      exact ⟨i, hiω1, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hnω, hiω1⟩, n, i, rfl,
        .inl ⟨x, y, hxX, hxn, hiy, hxy⟩⟩⟩
    · push Not at hex
      exact ⟨∅, h0ω1, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hnω, h0ω1⟩, n, ∅, rfl,
        .inr ⟨hex, rfl⟩⟩⟩
  obtain ⟨i₀, hi₀Lt, hi₀Bnd⟩ := hZF.bdd_of_isInnerModelRegularCardinal
    hM.stInnerModelRegCardinal_modelOmegaOneCard hωSpec.1 hgM hgFunc
  have hi₀M := Ordinal.toZFSet_mem_toZFSet_iff.mpr hi₀Lt
  have hsi₀ := isFunc_pair_zfApp_mem hsFunc hi₀M
  refine ⟨ZFSet.zfApp s i₀.toZFSet, hlt _ _ hsi₀, fun x hxX ↦ ?_⟩
  obtain ⟨n, hxn, _⟩ := hι.1.2 x hxX
  have hnω := (ZFSet.pair_mem_prod.mp (hι.1.1 hxn)).2
  have hgn := isFunc_pair_zfApp_mem hgFunc hnω
  obtain ⟨_, n', i', hpEq, hdisj⟩ := ZFSet.mem_sep.mp (hgRel n _ hgn)
  obtain ⟨en, ei⟩ := ZFSet.pair_injective hpEq
  subst en ei
  rcases hdisj with ⟨x', y', hx'X, hx'n, hi'y', hx'y'⟩ | ⟨hno, _⟩
  · have hxEq : x = x' := hι.2 x hxX x' hx'X n hxn hx'n
    have hi'Lt : ZFSet.zfApp g n ∈ i₀.toZFSet := hi₀Bnd n hnω _ hgn
    have hy'Lt : y' ∈ ZFSet.zfApp s i₀.toZFSet := hmono _ i₀.toZFSet y' _ hi'y' hsi₀ hi'Lt
    obtain ⟨oγ, _, hoγEq⟩ := Ordinal.mem_toZFSet_iff.mp
      ((ZFSet.isOrdinal_toZFSet M.modelOmegaTwo).isTransitive.mem_trans (hlt _ _ hsi₀) hξΩ2)
    rw [← hoγEq]
    exact (ZFSet.isOrdinal_toZFSet oγ).isTransitive.mem_trans (hxEq ▸ hx'y') (hoγEq ▸ hy'Lt)
  · exact (hno x hxX hxn).elim

private lemma exists_unbounded_regressive_fiber_cofOmegaOneSet {M : ZFClass.{u}}
    (hM : M.IsZFCModel) {f : ZFSet.{u}} (hfM : f ∈ M)
    (hfFunc : ZFSet.IsFunc (cofOmegaOneSet M) M.modelOmegaTwo.toZFSet f)
    (hReg : ∀ ξ ∈ cofOmegaOneSet M, ZFSet.zfApp f ξ ∈ ξ) :
    ∃ γ₀ ∈ M.modelOmegaTwo.toZFSet,
      (cofOmegaOneSet M).sep (fun ξ ↦ ZFSet.zfApp f ξ = γ₀) ∈ M ∧
      ∀ α ∈ M.modelOmegaTwo.toZFSet,
        ∃ ξ ∈ (cofOmegaOneSet M).sep (fun ξ ↦ ZFSet.zfApp f ξ = γ₀), α ∈ ξ := by
  let hZF := hM.isZFModel; let htr := hZF.isTransitiveClass; let hrud := hZF.isRudimentaryClosed
  let hcomp := hZF.satisfiesComprehension
  have hωSpec := hZF.modelOmegaOne_spec
  have hω1Card : M.IsInnerModelCardinal M.modelOmegaOne := hωSpec.2.1
  have hω1M : M.modelOmegaOne.toZFSet ∈ M := hω1Card.1
  have hω1Lim := hZF.stSuccLimit_of_isInnerModelCardinal hωSpec.1.le hω1Card
  have hω2Spec := hZF.stInnrModelOrdSucc_spc hω1M
  have hω2M : M.modelOmegaTwo.toZFSet ∈ M := hω2Spec.2.1.1
  have hω2Reg := hM.stInnerModelRegCardinal_innerModelOrdSuccCard hωSpec.1.le hω1Card
  let E := cofOmegaOneSet M
  have hEM : E ∈ M := cofOmegaOneSet_mem hZF
  have hFibM : ∀ γ ∈ M.modelOmegaTwo.toZFSet,
      E.sep (fun ξ ↦ ZFSet.zfApp f ξ = γ) ∈ M := by
    intro γ hγ
    have hEq : E.sep (fun ξ ↦ ZFSet.zfApp f ξ = γ) =
        E.sep (fun ξ ↦ ξ ∈ E ∧ ZFSet.zfApp f ξ = γ) := by
      ext ξ; simp only [ZFSet.mem_sep]; tauto
    rw [hEq]
    exact (StDef.congr (fun xs ↦ by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        refine and_congr_right fun hξE ↦ ⟨fun h ↦ h ▸ isFunc_pair_zfApp_mem hfFunc hξE,
          fun h ↦ zfApp_eq_of_isPartialFunc hfFunc.isPartialFunc h⟩) <|
      (StDef.of_mem_const 0 ⟨E, hEM⟩).and <|
      (stDef_pairMem_const htr ⟨f, hfM⟩ 1 0).fix ⟨γ, htr.mem_of_mem hω2M hγ⟩).sep_mem
      htr hcomp hEM
  by_contra hno
  push Not at hno
  let Pb : ZFSet.{u} → ZFSet.{u} → Prop := fun γ δ ↦
    ∀ ξ : ZFSet.{u}, ξ ∈ E → ZFSet.pair ξ γ ∈ f → ξ ∈ δ
  have hPb : M.StDef 2 (fun xs ↦ Pb (xs 0).1 (xs 1).1) :=
    StDef.congr (fun xs ↦ by
        simp only [Pb, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact ⟨fun h ξ hξE hξγ ↦ h ξ.1 hξE hξγ,
          fun h ξ hξE hξγ ↦ h ⟨ξ, htr.mem_of_mem hEM hξE⟩ hξE hξγ⟩) <|
      StDef.all <| (StDef.of_mem_const 0 ⟨E, hEM⟩).imp <|
        (stDef_pairMem_const htr ⟨f, hfM⟩ 0 1).imp (StDef.of_mem 0 2)
  obtain ⟨b, hbM, hbFunc, hbSpec⟩ := exists_least_ord_in_model hZF hω2M hω2M hPb fun γ hγ ↦ by
    obtain ⟨α, hαΩ2, hαNo⟩ := hno γ hγ (hFibM γ hγ)
    obtain ⟨αo, hαoLt, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hαΩ2
    refine ⟨(αo + 1).toZFSet,
      Ordinal.toZFSet_mem_toZFSet_iff.mpr (succ_lt_modelOmegaTwo hZF hαoLt), fun ξ hξE hξγ ↦ ?_⟩
    obtain ⟨ξo, _, hξEq⟩ := Ordinal.mem_toZFSet_iff.mp (ZFSet.sep_subset hξE)
    have hξFib : ξ ∈ E.sep (fun ξ ↦ ZFSet.zfApp f ξ = γ) :=
      ZFSet.mem_sep.mpr ⟨hξE, zfApp_eq_of_isPartialFunc hfFunc.isPartialFunc hξγ⟩
    have hle : ξo ≤ αo := not_lt.mp fun hlt ↦
      hαNo ξ hξFib (hξEq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt)
    rw [← hξEq]
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (Order.lt_add_one_iff.mpr hle)
  let PBase := M.powersetIn (M.modelOmegaOne.toZFSet.prod M.modelOmegaTwo.toZFSet)
  have hPBaseM : PBase ∈ M := hZF.powersetIn_mem (hrud.prod_mem hω1M hω2M)
  let PG : ZFSet.{u} → ZFSet.{u} → Prop := fun h β ↦
    ZFSet.IsPartialFunc h →
      ∀ i v : ZFSet.{u}, ZFSet.pair i v ∈ h →
        v ∈ β ∧ ∀ γ w : ZFSet.{u}, γ ∈ v → ZFSet.pair γ w ∈ b → w ∈ β
  have hPG : M.StDef 2 (fun xs ↦ PG (xs 0).1 (xs 1).1) :=
    StDef.congr (fun xs ↦ by
        simp only [PG, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        refine imp_congr Iff.rfl ⟨fun h i v hiv ↦ ⟨(h i.1 v.1 hiv).1,
            fun γ w hγv hγw ↦ (h i.1 v.1 hiv).2 γ.1 w.1 hγv hγw⟩, fun h i v hiv ↦ ?_⟩
        have hm := htr.mem_of_mem (xs 0).2 hiv
        have hvM := pair_right_mem htr hm
        refine ⟨(h ⟨i, pair_left_mem htr hm⟩ ⟨v, hvM⟩ hiv).1, fun γ w hγv hγw ↦ ?_⟩
        exact (h ⟨i, pair_left_mem htr hm⟩ ⟨v, hvM⟩ hiv).2 ⟨γ, htr.mem_of_mem hvM hγv⟩
          ⟨w, pair_right_mem htr (htr.mem_of_mem hbM hγw)⟩ hγv hγw) <|
      ((isDef_isPartialFunc htr).relabel (![0] : Fin 1 → Fin 2)).imp <|
      StDef.all <| StDef.all <|
        ((isDef_pairMem htr).relabel (![1, 0, 2] : Fin 3 → Fin 4)).imp <|
        (StDef.of_mem 0 3).and <|
        StDef.all <| StDef.all <|
          (StDef.of_mem 1 2).imp <|
          (stDef_pairMem_const htr ⟨b, hbM⟩ 1 0).imp (StDef.of_mem 0 5)
  obtain ⟨G, hGM, hGFunc, hGSpec⟩ := exists_least_ord_in_model hZF hω2M hPBaseM hPG fun h hh ↦ by
    by_cases hPF : ZFSet.IsPartialFunc h
    · obtain ⟨hhSub, hhM⟩ := mem_powersetIn_iff.mp hh
      have hDomSub : h.dom ⊆ M.modelOmegaOne.toZFSet := fun i hi ↦ by
        obtain ⟨v, hiv⟩ := ZFSet.mem_dom_iff.mp hi
        exact (ZFSet.pair_mem_prod.mp (hhSub hiv)).1
      have hRanSub : h.ran ⊆ M.modelOmegaTwo.toZFSet := fun v hv ↦ by
        obtain ⟨i, hiv⟩ := ZFSet.mem_ran_iff.mp hv
        exact (ZFSet.pair_mem_prod.mp (hhSub hiv)).2
      have hDomInj : ∃ ι ∈ M, ZFSet.IsZFInjection h.dom M.modelOmegaOne.toZFSet ι :=
        ⟨ZFSet.funcId h.dom, hZF.funcId_mem (hZF.stDmMem hhM),
          (ZFSet.isZFBijection_funcId h.dom).isZFInjection.mono_codomain hDomSub⟩
      obtain ⟨δ₁, hδ₁Ω2, hδ₁Sub⟩ := bounded_omegaTwo_of_inj_omegaOne hM (hZF.ran_mem hhM) hRanSub
        (ran_inj_omegaOne_of_dom_inj_omegaOne hM hhM hPF hDomInj)
      obtain ⟨δ₁o, hδ₁Lt, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hδ₁Ω2
      let bRes := ZFSet.funcRestrict b δ₁o.toZFSet
      have hbResM : bRes ∈ M := hZF.funcRestrict_mem hbM (htr.mem_of_mem hω2M hδ₁Ω2)
      have hbResFunc : ZFSet.IsFunc δ₁o.toZFSet M.modelOmegaTwo.toZFSet bRes :=
        hbFunc.restrict fun z hz ↦
          (ZFSet.isOrdinal_toZFSet M.modelOmegaTwo).isTransitive.mem_trans hz hδ₁Ω2
      obtain ⟨δ₂o, hδ₂Lt, hδ₂Bnd⟩ := hZF.bdd_of_isInnerModelRegularCardinal hω2Reg hδ₁Lt
        hbResM hbResFunc
      let βo := max δ₁o δ₂o + 1
      have hβoLt : βo < M.modelOmegaTwo := succ_lt_modelOmegaTwo hZF (max_lt hδ₁Lt hδ₂Lt)
      refine ⟨βo.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hβoLt,
        fun _ i v hiv ↦ ⟨?_, fun γ w hγv hγw ↦ ?_⟩⟩
      · have hvδ₁ : v ∈ δ₁o.toZFSet := hδ₁Sub (ZFSet.mem_ran_iff.mpr ⟨i, hiv⟩)
        exact (ZFSet.isOrdinal_toZFSet βo).isTransitive.mem_trans hvδ₁
          (Ordinal.toZFSet_mem_toZFSet_iff.mpr ((le_max_left _ _).trans_lt (lt_add_one _)))
      · have hvδ₁ : v ∈ δ₁o.toZFSet := hδ₁Sub (ZFSet.mem_ran_iff.mpr ⟨i, hiv⟩)
        have hγδ₁ : γ ∈ δ₁o.toZFSet :=
          (ZFSet.isOrdinal_toZFSet δ₁o).isTransitive.mem_trans hγv hvδ₁
        have hwδ₂ : w ∈ δ₂o.toZFSet :=
          hδ₂Bnd γ hγδ₁ w (ZFSet.pair_mem_funcRestrict_iff.mpr ⟨hγw, hγδ₁⟩)
        exact (ZFSet.isOrdinal_toZFSet βo).isTransitive.mem_trans hwδ₂
          (Ordinal.toZFSet_mem_toZFSet_iff.mpr ((le_max_right _ _).trans_lt (lt_add_one _)))
    · exact ⟨∅, Ordinal.toZFSet_zero ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr
        (Ordinal.omega0_pos.trans (hωSpec.1.trans hω2Spec.1)), fun h ↦ (hPF h).elim⟩
  obtain ⟨s, hsM, hsFunc, hsRec⟩ := exists_ord_rec_in_model hZF hω1M hω2M hGM hGFunc
  have hsStep : ∀ j ∈ M.modelOmegaOne.toZFSet, ∀ i ∈ j,
      ZFSet.zfApp s i ∈ ZFSet.zfApp s j ∧
      ∀ γ ∈ ZFSet.zfApp s i, ZFSet.zfApp b γ ∈ ZFSet.zfApp s j := by
    intro j hj i hij
    have hResP : ZFSet.funcRestrict s j ∈ PBase :=
      mem_powersetIn_iff.mpr ⟨fun z hz ↦ hsFunc.1 (ZFSet.sep_subset hz),
        hZF.funcRestrict_mem hsM (htr.mem_of_mem hω1M hj)⟩
    have hSpec := (hGSpec _ hResP).1 hsFunc.isPartialFunc.restrict
    rw [← hsRec j hj] at hSpec
    have hiω1 := (ZFSet.isOrdinal_toZFSet M.modelOmegaOne).isTransitive.mem_trans hij hj
    have hiv := ZFSet.pair_mem_funcRestrict_iff.mpr ⟨isFunc_pair_zfApp_mem hsFunc hiω1, hij⟩
    refine ⟨(hSpec i _ hiv).1, fun γ hγ ↦ ?_⟩
    have hγΩ2 := (ZFSet.isOrdinal_toZFSet M.modelOmegaTwo).isTransitive.mem_trans hγ
      (zfApp_mem_of_isFunc hsFunc hiω1)
    exact (hSpec i _ hiv).2 γ _ hγ (isFunc_pair_zfApp_mem hbFunc hγΩ2)
  obtain ⟨δ₀, hδ₀Lt, hδ₀Bnd⟩ := hZF.bdd_of_isInnerModelRegularCardinal hω2Reg hω2Spec.1 hsM hsFunc
  let ξ := ZFSet.sUnion (ZFSet.ran s)
  have hξΩ2 : ξ ∈ M.modelOmegaTwo.toZFSet :=
    sUnion_ordinals_mem_omegaTwo hδ₀Lt fun y hyR ↦ by
      obtain ⟨i, hiy⟩ := ZFSet.mem_ran_iff.mp hyR
      obtain ⟨hiω1, hyΩ2⟩ := ZFSet.pair_mem_prod.mp (hsFunc.1 hiy)
      exact ⟨hyΩ2, fun z hzy ↦
        (ZFSet.isOrdinal_toZFSet δ₀).isTransitive.mem_trans hzy (hδ₀Bnd i hiω1 y hiy)⟩
  have hsiInξ : ∀ i y : ZFSet.{u}, ZFSet.pair i y ∈ s → y ∈ ξ := by
    intro i y hiy
    have hiω1 := (ZFSet.pair_mem_prod.mp (hsFunc.1 hiy)).1
    obtain ⟨io, hioLt, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hiω1
    have hjω1 : (io + 1).toZFSet ∈ M.modelOmegaOne.toZFSet :=
      Ordinal.toZFSet_mem_toZFSet_iff.mpr (hω1Lim.succ_lt hioLt)
    rw [← zfApp_eq_of_isPartialFunc hsFunc.isPartialFunc hiy]
    exact ZFSet.mem_sUnion.mpr ⟨ZFSet.zfApp s (io + 1).toZFSet,
      ZFSet.mem_ran_iff.mpr ⟨_, isFunc_pair_zfApp_mem hsFunc hjω1⟩,
      (hsStep _ hjω1 io.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt_add_one io))).1⟩
  have hξE : ξ ∈ E := by
    refine ZFSet.mem_sep.mpr ⟨hξΩ2, s, mem_funcSpaceIn_iff.mpr ⟨hsM, hsFunc⟩, ?_, hsiInξ, ?_⟩
    · intro i j y₁ y₂ h1 h2 hij
      rw [← zfApp_eq_of_isPartialFunc hsFunc.isPartialFunc h1,
        ← zfApp_eq_of_isPartialFunc hsFunc.isPartialFunc h2]
      exact (hsStep j (ZFSet.pair_mem_prod.mp (hsFunc.1 h2)).1 i hij).1
    · intro α hαξ
      obtain ⟨y, hyR, hαy⟩ := ZFSet.mem_sUnion.mp hαξ
      obtain ⟨i, hiy⟩ := ZFSet.mem_ran_iff.mp hyR
      exact ⟨i, y, hiy, hαy⟩
  let γ₀ := ZFSet.zfApp f ξ
  have hγ₀ξ : γ₀ ∈ ξ := hReg ξ hξE
  obtain ⟨y, hyR, hγ₀y⟩ := ZFSet.mem_sUnion.mp hγ₀ξ
  obtain ⟨i, hiy⟩ := ZFSet.mem_ran_iff.mp hyR
  obtain ⟨io, hioLt, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (ZFSet.pair_mem_prod.mp (hsFunc.1 hiy)).1
  have hjω1 : (io + 1).toZFSet ∈ M.modelOmegaOne.toZFSet :=
    Ordinal.toZFSet_mem_toZFSet_iff.mpr (hω1Lim.succ_lt hioLt)
  have hγ₀si : γ₀ ∈ ZFSet.zfApp s io.toZFSet := by
    rwa [zfApp_eq_of_isPartialFunc hsFunc.isPartialFunc hiy]
  have hbInSj : ZFSet.zfApp b γ₀ ∈ ZFSet.zfApp s (io + 1).toZFSet :=
    (hsStep _ hjω1 io.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt_add_one io))).2 γ₀ hγ₀si
  have hbInξ : ZFSet.zfApp b γ₀ ∈ ξ :=
    ZFSet.mem_sUnion.mpr ⟨_, ZFSet.mem_ran_iff.mpr ⟨_, isFunc_pair_zfApp_mem hsFunc hjω1⟩, hbInSj⟩
  have hγ₀Ω2 : γ₀ ∈ M.modelOmegaTwo.toZFSet :=
    (ZFSet.isOrdinal_toZFSet M.modelOmegaTwo).isTransitive.mem_trans hγ₀ξ hξΩ2
  have hξInB : ξ ∈ ZFSet.zfApp b γ₀ := (hbSpec γ₀ hγ₀Ω2).1 ξ hξE (isFunc_pair_zfApp_mem hfFunc hξE)
  exact ZFSet.mem_asymm hbInξ hξInB

private lemma exists_unbounded_root_fiber {M : ZFClass.{u}} (hM : M.IsZFCModel)
    (hCH : M.HasModelContinuumEq M.modelOmegaOne)
    {T : ZFSet.{u}} (hTM : T ∈ M)
    (hTFunc : ZFSet.IsFunc M.modelOmegaTwo.toZFSet (M.powersetIn M.modelOmegaTwo.toZFSet) T)
    (hTCnt : ∀ ξ ∈ M.modelOmegaTwo.toZFSet, M.IsModelCountable (ZFSet.zfApp T ξ)) :
    ∃ E₂ ∈ M, ∃ Δ ∈ M,
      E₂ ⊆ M.modelOmegaTwo.toZFSet ∧
      (∀ β ∈ M.modelOmegaTwo.toZFSet, ∃ ξ ∈ E₂, β ∈ ξ) ∧
      Δ ⊆ M.modelOmegaTwo.toZFSet ∧
      M.IsModelCountable Δ ∧
      ∀ ξ ∈ E₂, ZFSet.zfApp T ξ ∩ ξ = Δ := by
  let hZF := hM.isZFModel; let htr := hZF.isTransitiveClass
  let hrud := hZF.isRudimentaryClosed; let hcomp := hZF.satisfiesComprehension
  have hωSpec := hZF.modelOmegaOne_spec
  have hω1M : M.modelOmegaOne.toZFSet ∈ M := hωSpec.2.1.1
  have hω2Spec := hZF.stInnrModelOrdSucc_spc hω1M
  have hω2M : M.modelOmegaTwo.toZFSet ∈ M := hω2Spec.2.1.1
  have hω2Reg := hM.stInnerModelRegCardinal_innerModelOrdSuccCard hωSpec.1.le hωSpec.2.1
  let E := cofOmegaOneSet M
  have hEM : E ∈ M := cofOmegaOneSet_mem hZF
  let Preg : ZFSet.{u} → ZFSet.{u} → Prop := fun ξ γ ↦
    γ ∈ ξ ∧ ∀ y Z : ZFSet.{u}, ZFSet.pair ξ Z ∈ T → y ∈ Z → y ∈ ξ → y ∈ γ
  have hPreg : M.StDef 2 (fun xs ↦ Preg (xs 0).1 (xs 1).1) :=
    StDef.congr (fun xs ↦ by
        simp only [Preg, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        refine and_congr_right fun _ ↦
          ⟨fun h y Z hξZ hyZ hyξ ↦ h y.1 Z.1 hξZ hyZ hyξ, fun h y Z hξZ hyZ hyξ ↦ ?_⟩
        exact h ⟨y, htr.mem_of_mem (xs 0).2 hyξ⟩
          ⟨Z, pair_right_mem htr (htr.mem_of_mem hTM hξZ)⟩ hξZ hyZ hyξ) <|
      (StDef.of_mem 1 0).and <|
      StDef.all <| StDef.all <|
        (stDef_pairMem_const htr ⟨T, hTM⟩ 2 0).imp <|
        (StDef.of_mem 1 0).imp <| (StDef.of_mem 1 2).imp (StDef.of_mem 1 3)
  obtain ⟨freg, hfregM, hfregFunc, hfregSpec⟩ := exists_least_ord_in_model hZF hω2M hEM hPreg
    fun ξ hξE ↦ by
      have hξΩ2 : ξ ∈ M.modelOmegaTwo.toZFSet := ZFSet.sep_subset hξE
      have hTξM := (mem_powersetIn_iff.mp (zfApp_mem_of_isFunc hTFunc hξΩ2)).2
      have hInterM : ZFSet.zfApp T ξ ∩ ξ ∈ M :=
        hrud.inter_mem hTξM (htr.mem_of_mem hω2M hξΩ2)
      have hInterCnt : M.IsModelCountable (ZFSet.zfApp T ξ ∩ ξ) :=
        hZF.isModelCountable_mono hInterM (fun _ hz ↦ (ZFSet.mem_inter.mp hz).1) (hTCnt ξ hξΩ2)
      obtain ⟨_, γ, hγξ, hSubγ⟩ := bounded_of_mem_cofOmegaOneSet hM hξE hInterM
        (fun _ hz ↦ (ZFSet.mem_inter.mp hz).2) hInterCnt
      refine ⟨γ, (ZFSet.isOrdinal_toZFSet M.modelOmegaTwo).isTransitive.mem_trans hγξ hξΩ2,
        hγξ, fun y Z hξZ hyZ hyξ ↦ ?_⟩
      rw [← zfApp_eq_of_isPartialFunc hTFunc.isPartialFunc hξZ] at hyZ
      exact hSubγ (ZFSet.mem_inter.mpr ⟨hyZ, hyξ⟩)
  obtain ⟨γ₀, hγ₀Ω2, hE₁M, hE₁Unb⟩ := exists_unbounded_regressive_fiber_cofOmegaOneSet hM
    hfregM hfregFunc fun ξ hξE ↦ (hfregSpec ξ hξE).1.1
  let E₁ := E.sep fun ξ ↦ ZFSet.zfApp freg ξ = γ₀
  have hE₁Sub : E₁ ⊆ M.modelOmegaTwo.toZFSet := Subset.trans ZFSet.sep_subset ZFSet.sep_subset
  have hγ₀M : γ₀ ∈ M := htr.mem_of_mem hω2M hγ₀Ω2
  obtain ⟨γ₀o, hγ₀oLt, hγ₀Eq⟩ := Ordinal.mem_toZFSet_iff.mp hγ₀Ω2
  obtain ⟨ι₀, hι₀M, hι₀⟩ := hZF.stExst_isZFInjection_of_lt_innerModelOrdSucc hω1M hγ₀oLt
  obtain ⟨hCγ₀M, gcnt, hgcntM, hgcntInj⟩ := hM.countableSubsets_inj_of_hasModelWeakPowerEq
    hωSpec.1 hM.stInnerModelRegCardinal_modelOmegaOneCard
    (hasModelWeakPowerEq_omegaOne_of_ch hM hCH) hγ₀M hι₀M (hγ₀Eq ▸ hι₀)
  let Cγ₀ := (M.powersetIn γ₀).sep M.IsModelCountable
  have hInterInC : ∀ ξ ∈ E₁, ZFSet.zfApp T ξ ∩ ξ ∈ Cγ₀ := by
    intro ξ hξE₁
    obtain ⟨hξE, hfEq⟩ := ZFSet.mem_sep.mp hξE₁
    have hξΩ2 : ξ ∈ M.modelOmegaTwo.toZFSet := ZFSet.sep_subset hξE
    have hTξM := (mem_powersetIn_iff.mp (zfApp_mem_of_isFunc hTFunc hξΩ2)).2
    have hIM : ZFSet.zfApp T ξ ∩ ξ ∈ M := hrud.inter_mem hTξM (htr.mem_of_mem hω2M hξΩ2)
    have hISub : ZFSet.zfApp T ξ ∩ ξ ⊆ γ₀ := fun y hy ↦ by
      obtain ⟨hyT, hyξ⟩ := ZFSet.mem_inter.mp hy
      rw [← hfEq]
      exact (hfregSpec ξ hξE).1.2 y _ (isFunc_pair_zfApp_mem hTFunc hξΩ2) hyT hyξ
    exact ZFSet.mem_sep.mpr ⟨mem_powersetIn_iff.mpr ⟨hISub, hIM⟩,
      hZF.isModelCountable_mono hIM (fun _ hz ↦ (ZFSet.mem_inter.mp hz).1) (hTCnt ξ hξΩ2)⟩
  have hFibM : ∀ Δ ∈ Cγ₀, E₁.sep (fun ξ ↦ ZFSet.zfApp T ξ ∩ ξ = Δ) ∈ M := by
    intro Δ hΔC
    have hΔM : Δ ∈ M := (mem_powersetIn_iff.mp (ZFSet.mem_sep.mp hΔC).1).2
    have hEq : E₁.sep (fun ξ ↦ ZFSet.zfApp T ξ ∩ ξ = Δ) =
        E₁.sep (fun ξ ↦ ξ ∈ E₁ ∧ ∀ y : ZFSet.{u},
          (∃ Z : ZFSet.{u}, ZFSet.pair ξ Z ∈ T ∧ y ∈ Z ∧ y ∈ ξ) ↔ y ∈ Δ) := by
      ext ξ; simp only [ZFSet.mem_sep]
      refine and_congr_right fun hξE₁ ↦ ⟨fun hEq' ↦ ⟨hξE₁, fun y ↦ ?_⟩, fun ⟨_, hiff⟩ ↦ ?_⟩
      · rw [← hEq', ZFSet.mem_inter]
        refine ⟨fun ⟨Z, hξZ, hyZ, hyξ⟩ ↦
            ⟨zfApp_eq_of_isPartialFunc hTFunc.isPartialFunc hξZ ▸ hyZ, hyξ⟩,
          fun ⟨hyT, hyξ⟩ ↦ ⟨_, isFunc_pair_zfApp_mem hTFunc (hE₁Sub hξE₁), hyT, hyξ⟩⟩
      · refine ZFSet.ext fun y ↦ ?_
        rw [ZFSet.mem_inter, ← hiff]
        exact ⟨fun ⟨hyT, hyξ⟩ ↦ ⟨_, isFunc_pair_zfApp_mem hTFunc (hE₁Sub hξE₁), hyT, hyξ⟩,
          fun ⟨Z, hξZ, hyZ, hyξ⟩ ↦
            ⟨zfApp_eq_of_isPartialFunc hTFunc.isPartialFunc hξZ ▸ hyZ, hyξ⟩⟩
    rw [hEq]
    exact (StDef.congr (fun xs ↦ by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        refine and_congr_right fun _ ↦
          ⟨fun h y ↦ ⟨fun ⟨Z, hξZ, hyZ, hyξ⟩ ↦ (h y.1).mp ⟨Z.1, hξZ, hyZ, hyξ⟩,
            fun hyΔ ↦ let ⟨Z, hξZ, hyZ, hyξ⟩ := (h y.1).mpr hyΔ
              ⟨⟨Z, pair_right_mem htr (htr.mem_of_mem hTM hξZ)⟩, hξZ, hyZ, hyξ⟩⟩,
           fun h y ↦ ⟨fun ⟨Z, hξZ, hyZ, hyξ⟩ ↦
              (h ⟨y, htr.mem_of_mem (xs 0).2 hyξ⟩).mp
                ⟨⟨Z, pair_right_mem htr (htr.mem_of_mem hTM hξZ)⟩, hξZ, hyZ, hyξ⟩,
            fun hyΔ ↦ let ⟨Z, hξZ, hyZ, hyξ⟩ := (h ⟨y, htr.mem_of_mem hΔM hyΔ⟩).mpr hyΔ
              ⟨Z.1, hξZ, hyZ, hyξ⟩⟩⟩) <|
      (StDef.of_mem_const 0 ⟨E₁, hE₁M⟩).and <|
      StDef.all <|
        (StDef.ex <| (stDef_pairMem_const htr ⟨T, hTM⟩ 2 0).and <|
          (StDef.of_mem 1 0).and (StDef.of_mem 1 2)).iff
        (StDef.of_mem_const 0 ⟨Δ, hΔM⟩)).sep_mem htr hcomp hE₁M
  by_contra hno
  push Not at hno
  let cMap := (E₁.prod M.modelOmegaOne.toZFSet).sep fun q ↦
    ∃ ξ i Δ : ZFSet.{u}, q = ZFSet.pair ξ i ∧ Δ ∈ Cγ₀ ∧ ZFSet.pair Δ i ∈ gcnt ∧
      ∀ y : ZFSet.{u}, (∃ Z : ZFSet.{u}, ZFSet.pair ξ Z ∈ T ∧ y ∈ Z ∧ y ∈ ξ) ↔ y ∈ Δ
  have hcMapM : cMap ∈ M :=
    (StDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        constructor
        · rintro ⟨ξ, i, Δ, hq, hΔC, hΔi, hiff⟩
          have hΔM := htr.mem_of_mem hCγ₀M hΔC
          exact ⟨⟨ξ, pair_left_mem htr (hq ▸ (xs 0).2)⟩,
            ⟨i, pair_right_mem htr (hq ▸ (xs 0).2)⟩, ⟨Δ, hΔM⟩, hq, hΔC, hΔi, fun y ↦
              ⟨fun ⟨Z, h1, h2, h3⟩ ↦ (hiff y.1).mp ⟨Z.1, h1, h2, h3⟩,
               fun hyΔ ↦ let ⟨Z, h1, h2, h3⟩ := (hiff y.1).mpr hyΔ
                 ⟨⟨Z, pair_right_mem htr (htr.mem_of_mem hTM h1)⟩, h1, h2, h3⟩⟩⟩
        · rintro ⟨ξ, i, Δ, hq, hΔC, hΔi, hiff⟩
          refine ⟨ξ.1, i.1, Δ.1, hq, hΔC, hΔi, fun y ↦ ⟨fun ⟨Z, h1, h2, h3⟩ ↦ ?_, fun hyΔ ↦ ?_⟩⟩
          · exact (hiff ⟨y, htr.mem_of_mem ξ.2 h3⟩).mp
              ⟨⟨Z, pair_right_mem htr (htr.mem_of_mem hTM h1)⟩, h1, h2, h3⟩
          · obtain ⟨Z, h1, h2, h3⟩ := (hiff ⟨y, htr.mem_of_mem Δ.2 hyΔ⟩).mpr hyΔ
            exact ⟨Z.1, h1, h2, h3⟩) <|
      StDef.ex <| StDef.ex <| StDef.ex <|
        ((isDef_isPair htr).relabel (![2, 1, 3] : Fin 3 → Fin 4)).and <|
        (StDef.of_mem_const 0 ⟨Cγ₀, hCγ₀M⟩).and <|
        (stDef_pairMem_const htr ⟨gcnt, hgcntM⟩ 0 1).and <|
        StDef.all <|
          (StDef.ex <| (stDef_pairMem_const htr ⟨T, hTM⟩ 4 0).and <|
            (StDef.of_mem 1 0).and (StDef.of_mem 1 4)).iff
          (StDef.of_mem 0 1)).sep_mem htr hcomp (hrud.prod_mem hE₁M hω1M)
  let Pbnd : ZFSet.{u} → ZFSet.{u} → Prop := fun i δ ↦
    ∀ ξ : ZFSet.{u}, ZFSet.pair ξ i ∈ cMap → ξ ∈ δ
  have hPbnd : M.StDef 2 (fun xs ↦ Pbnd (xs 0).1 (xs 1).1) :=
    StDef.congr (fun xs ↦ by
        simp only [Pbnd, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact ⟨fun h ξ hξi ↦ h ξ.1 hξi,
          fun h ξ hξi ↦ h ⟨ξ, pair_left_mem htr (htr.mem_of_mem hcMapM hξi)⟩ hξi⟩) <|
      StDef.all ((stDef_pairMem_const htr ⟨cMap, hcMapM⟩ 0 1).imp (StDef.of_mem 0 2))
  obtain ⟨bMap, hbMapM, hbMapFunc, hbMapSpec⟩ := exists_least_ord_in_model hZF hω2M hω1M hPbnd
    fun i hiω1 ↦ by
      by_cases hex : ∃ Δ ∈ Cγ₀, ZFSet.pair Δ i ∈ gcnt
      · obtain ⟨Δ, hΔC, hΔi⟩ := hex
        obtain ⟨hΔSub, hΔM⟩ := mem_powersetIn_iff.mp (ZFSet.mem_sep.mp hΔC).1
        have hΔSubΩ2 : Δ ⊆ M.modelOmegaTwo.toZFSet :=
          hΔSub.trans fun z hz ↦ (ZFSet.isOrdinal_toZFSet M.modelOmegaTwo).isTransitive.mem_trans
            hz hγ₀Ω2
        have hNotUnb : ¬ ∀ β ∈ M.modelOmegaTwo.toZFSet,
            ∃ ξ ∈ E₁.sep (fun ξ ↦ ZFSet.zfApp T ξ ∩ ξ = Δ), β ∈ ξ := fun hUnb ↦ by
          obtain ⟨ξ', hξ'F, hne'⟩ := hno (E₁.sep fun ξ ↦ ZFSet.zfApp T ξ ∩ ξ = Δ) (hFibM Δ hΔC)
            Δ hΔM (Subset.trans ZFSet.sep_subset hE₁Sub) hUnb hΔSubΩ2 (ZFSet.mem_sep.mp hΔC).2
          exact hne' (ZFSet.mem_sep.mp hξ'F).2
        push Not at hNotUnb
        obtain ⟨β, hβΩ2, hβNo⟩ := hNotUnb
        obtain ⟨βo, hβoLt, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hβΩ2
        refine ⟨(βo + 1).toZFSet,
          Ordinal.toZFSet_mem_toZFSet_iff.mpr (succ_lt_modelOmegaTwo hZF hβoLt), fun ξ hξi ↦ ?_⟩
        obtain ⟨hp, ξ', i', Δ', hpEq, hΔ'C, hΔ'i, hiff⟩ := ZFSet.mem_sep.mp hξi
        obtain ⟨eξ, ei⟩ := ZFSet.pair_injective hpEq
        subst eξ ei
        have hΔEq : Δ' = Δ := hgcntInj.2 Δ' hΔ'C Δ hΔC i hΔ'i hΔi
        have hξE₁ := (ZFSet.pair_mem_prod.mp hp).1
        have hξFib : ξ ∈ E₁.sep (fun ξ ↦ ZFSet.zfApp T ξ ∩ ξ = Δ) := by
          refine ZFSet.mem_sep.mpr ⟨hξE₁, ZFSet.ext fun y ↦ ?_⟩
          rw [ZFSet.mem_inter, ← hΔEq, ← hiff y]
          exact ⟨fun ⟨hyT, hyξ⟩ ↦
              ⟨_, isFunc_pair_zfApp_mem hTFunc (hE₁Sub hξE₁), hyT, hyξ⟩,
            fun ⟨Z, hξZ, hyZ, hyξ⟩ ↦
              ⟨zfApp_eq_of_isPartialFunc hTFunc.isPartialFunc hξZ ▸ hyZ, hyξ⟩⟩
        obtain ⟨ξo, _, hξEq⟩ := Ordinal.mem_toZFSet_iff.mp (hE₁Sub hξE₁)
        have hle : ξo ≤ βo := not_lt.mp fun hlt ↦
          hβNo ξ hξFib (hξEq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt)
        rw [← hξEq]
        exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (Order.lt_add_one_iff.mpr hle)
      · refine ⟨∅, Ordinal.toZFSet_zero ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr
          (Ordinal.omega0_pos.trans (hωSpec.1.trans hω2Spec.1)), fun ξ hξi ↦ ?_⟩
        obtain ⟨_, _, i', Δ', hpEq, hΔ'C, hΔ'i, _⟩ := ZFSet.mem_sep.mp hξi
        obtain ⟨_, rfl⟩ := ZFSet.pair_injective hpEq
        exact (hex ⟨Δ', hΔ'C, hΔ'i⟩).elim
  obtain ⟨δStar, hδStarLt, hδStarBnd⟩ := hZF.bdd_of_isInnerModelRegularCardinal hω2Reg hω2Spec.1
    hbMapM hbMapFunc
  obtain ⟨ξ, hξE₁, hδStarξ⟩ := hE₁Unb δStar.toZFSet
    (Ordinal.toZFSet_mem_toZFSet_iff.mpr hδStarLt)
  have hIC := hInterInC ξ hξE₁
  obtain ⟨i, hIi, _⟩ := hgcntInj.1.2 _ hIC
  have hiω1 := (ZFSet.pair_mem_prod.mp (hgcntInj.1.1 hIi)).2
  have hξi : ZFSet.pair ξ i ∈ cMap := by
    refine ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hξE₁, hiω1⟩,
      ξ, i, ZFSet.zfApp T ξ ∩ ξ, rfl, hIC, hIi, fun y ↦ ?_⟩
    rw [ZFSet.mem_inter]
    exact ⟨fun ⟨Z, hξZ, hyZ, hyξ⟩ ↦
        ⟨zfApp_eq_of_isPartialFunc hTFunc.isPartialFunc hξZ ▸ hyZ, hyξ⟩,
      fun ⟨hyT, hyξ⟩ ↦ ⟨_, isFunc_pair_zfApp_mem hTFunc (hE₁Sub hξE₁), hyT, hyξ⟩⟩
  have hξInBi := (hbMapSpec i hiω1).1 ξ hξi
  have hBiInδ := hδStarBnd i hiω1 _ (isFunc_pair_zfApp_mem hbMapFunc hiω1)
  have hξInδ := (ZFSet.isOrdinal_toZFSet δStar).isTransitive.mem_trans hξInBi hBiInδ
  exact ZFSet.mem_asymm hδStarξ hξInδ

private lemma exists_deltaSystem_omegaTwo_indexed {M : ZFClass.{u}} (hM : M.IsZFCModel)
    (hCH : M.HasModelContinuumEq M.modelOmegaOne)
    {T : ZFSet.{u}} (hTM : T ∈ M)
    (hTFunc : ZFSet.IsFunc M.modelOmegaTwo.toZFSet (M.powersetIn M.modelOmegaTwo.toZFSet) T)
    (hTCnt : ∀ ξ ∈ M.modelOmegaTwo.toZFSet, M.IsModelCountable (ZFSet.zfApp T ξ)) :
    ∃ B₀ ∈ M, ∃ Δ ∈ M,
      B₀ ⊆ M.modelOmegaTwo.toZFSet ∧
      M.HasModelEquinumerous B₀ M.modelOmegaTwo.toZFSet ∧
      Δ ⊆ M.modelOmegaTwo.toZFSet ∧
      M.IsModelCountable Δ ∧
      ∀ ξ ∈ B₀, ∀ η ∈ B₀, ξ ≠ η → ZFSet.zfApp T ξ ∩ ZFSet.zfApp T η = Δ := by
  let hZF := hM.isZFModel; let htr := hZF.isTransitiveClass; let hrud := hZF.isRudimentaryClosed
  have hω1M : M.modelOmegaOne.toZFSet ∈ M := hZF.modelOmegaOne_spec.2.1.1
  have hω2M : M.modelOmegaTwo.toZFSet ∈ M := (hZF.stInnrModelOrdSucc_spc hω1M).2.1.1
  obtain ⟨E₂, hE₂M, Δ, hΔM, hE₂Sub, hE₂Unb, hΔSub, hΔCnt, hE₂Inter⟩ :=
    exists_unbounded_root_fiber hM hCH hTM hTFunc hTCnt
  let PBase := M.powersetIn (M.modelOmegaTwo.toZFSet.prod M.modelOmegaTwo.toZFSet)
  have hPBaseM : PBase ∈ M := hZF.powersetIn_mem (hrud.prod_mem hω2M hω2M)
  let Pthin : ZFSet.{u} → ZFSet.{u} → Prop := fun f ξ ↦
    (ZFSet.IsPartialFunc f ∧ f.dom ∈ M.modelOmegaTwo.toZFSet) →
      ξ ∈ E₂ ∧ ∀ β v : ZFSet.{u}, ZFSet.pair β v ∈ f →
        v ∈ ξ ∧ ∀ z Z : ZFSet.{u}, ZFSet.pair v Z ∈ T → z ∈ Z → z ∈ ξ
  have hPthin : M.StDef 2 (fun xs ↦ Pthin (xs 0).1 (xs 1).1) :=
    StDef.congr (fun xs ↦ by
        simp only [Pthin, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        refine imp_congr (and_congr_right fun _ ↦
          ⟨fun hd ↦ ⟨⟨(xs 0).1.dom, hZF.stDmMem (xs 0).2⟩, rfl, hd⟩,
           fun ⟨d, hdEq, hd⟩ ↦ hdEq ▸ hd⟩)
          (and_congr_right fun _ ↦ ⟨fun h β v hβv ↦ ⟨(h β.1 v.1 hβv).1,
              fun z Z hvZ hzZ ↦ (h β.1 v.1 hβv).2 z.1 Z.1 hvZ hzZ⟩,
            fun h β v hβv ↦ ?_⟩)
        have hm := htr.mem_of_mem (xs 0).2 hβv
        refine ⟨(h ⟨β, pair_left_mem htr hm⟩ ⟨v, pair_right_mem htr hm⟩ hβv).1,
          fun z Z hvZ hzZ ↦ ?_⟩
        have hZM := pair_right_mem htr (htr.mem_of_mem hTM hvZ)
        exact (h ⟨β, pair_left_mem htr hm⟩ ⟨v, pair_right_mem htr hm⟩ hβv).2
          ⟨z, htr.mem_of_mem hZM hzZ⟩ ⟨Z, hZM⟩ hvZ hzZ) <|
      (((isDef_isPartialFunc htr).relabel (![0] : Fin 1 → Fin 2)).and <|
        StDef.ex (((isDef_isDom htr).relabel (![1, 0] : Fin 2 → Fin 3)).and
          (StDef.of_mem_const 0 ⟨_, hω2M⟩))).imp <|
      (StDef.of_mem_const 1 ⟨E₂, hE₂M⟩).and <|
      StDef.all <| StDef.all <|
        ((isDef_pairMem htr).relabel (![1, 0, 2] : Fin 3 → Fin 4)).imp <|
        (StDef.of_mem 0 3).and <|
        StDef.all <| StDef.all <|
          (stDef_pairMem_const htr ⟨T, hTM⟩ 2 0).imp <|
          (StDef.of_mem 1 0).imp (StDef.of_mem 1 5)
  obtain ⟨G, hGM, hGFunc, hGSpec⟩ := exists_least_ord_in_model hZF hω2M hPBaseM hPthin
    fun f hf ↦ by
      by_cases hCond : ZFSet.IsPartialFunc f ∧ f.dom ∈ M.modelOmegaTwo.toZFSet
      · obtain ⟨hPF, hDomΩ2⟩ := hCond
        obtain ⟨hfSub, hfM⟩ := mem_powersetIn_iff.mp hf
        obtain ⟨αo, hαoLt, hDomEq⟩ := Ordinal.mem_toZFSet_iff.mp hDomΩ2
        obtain ⟨ιD, hιDM, hιD⟩ := hZF.stExst_isZFInjection_of_lt_innerModelOrdSucc hω1M hαoLt
        have hDomInj : ∃ ι ∈ M, ZFSet.IsZFInjection f.dom M.modelOmegaOne.toZFSet ι :=
          ⟨ιD, hιDM, hDomEq ▸ hιD⟩
        have hDomM : f.dom ∈ M := hZF.stDmMem hfM
        have hRanSub : f.ran ⊆ M.modelOmegaTwo.toZFSet := fun v hv ↦ by
          obtain ⟨β, hβv⟩ := ZFSet.mem_ran_iff.mp hv
          exact (ZFSet.pair_mem_prod.mp (hfSub hβv)).2
        obtain ⟨δ₁, hδ₁Ω2, hδ₁Sub⟩ := bounded_omegaTwo_of_inj_omegaOne hM (hZF.ran_mem hfM)
          hRanSub (ran_inj_omegaOne_of_dom_inj_omegaOne hM hfM hPF hDomInj)
        have hfIsFunc : ZFSet.IsFunc f.dom M.modelOmegaTwo.toZFSet f :=
          ⟨fun p hp ↦ by
            obtain ⟨a, b, rfl⟩ := hPF.1 p hp
            exact ZFSet.pair_mem_prod.mpr
              ⟨ZFSet.mem_dom_iff.mpr ⟨b, hp⟩, (ZFSet.pair_mem_prod.mp (hfSub hp)).2⟩,
           fun a ha ↦ let ⟨b, hab⟩ := ZFSet.mem_dom_iff.mp ha
             ⟨b, hab, fun b' hab' ↦ hPF.2 a b' b hab' hab⟩⟩
        let TF := ZFSet.funcComp f.dom (M.powersetIn M.modelOmegaTwo.toZFSet) f T
        have hTFM : TF ∈ M := hZF.funcComp_mem hDomM hω2M (hZF.powersetIn_mem hω2M) hfM hTM
          hfIsFunc.1
        have hTFFunc : ZFSet.IsFunc f.dom (M.powersetIn M.modelOmegaTwo.toZFSet) TF :=
          ZFSet.isFunc_funcComp hfIsFunc hTFunc
        have hTFCnt : ∀ β ∈ f.dom, M.IsModelCountable (ZFSet.zfApp TF β) := by
          intro β hβ
          have hmem := isFunc_pair_zfApp_mem hTFFunc hβ
          obtain ⟨_, _, v, hβv, hvZ⟩ := ZFSet.pair_mem_funcComp_iff.mp hmem
          have hvΩ2 := (ZFSet.pair_mem_prod.mp (hfIsFunc.1 hβv)).2
          rw [← zfApp_eq_of_isPartialFunc hTFunc.isPartialFunc hvZ]
          exact hTCnt v hvΩ2
        obtain ⟨hUM, hUSub, hUInj⟩ :=
          sUnion_ran_countable_inj_omegaOne hM hDomM hTFM hDomInj hTFFunc hTFCnt
        obtain ⟨δ₂, hδ₂Ω2, hδ₂Sub⟩ := bounded_omegaTwo_of_inj_omegaOne hM hUM hUSub hUInj
        obtain ⟨δ₁o, hδ₁Lt, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hδ₁Ω2
        obtain ⟨δ₂o, hδ₂Lt, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hδ₂Ω2
        obtain ⟨ξ, hξE₂, hMaxξ⟩ := hE₂Unb (max δ₁o δ₂o).toZFSet
          (Ordinal.toZFSet_mem_toZFSet_iff.mpr (max_lt hδ₁Lt hδ₂Lt))
        obtain ⟨ξo, _, hξEq⟩ := Ordinal.mem_toZFSet_iff.mp (hE₂Sub hξE₂)
        have hMaxLtξ : max δ₁o δ₂o < ξo := Ordinal.toZFSet_mem_toZFSet_iff.mp (hξEq ▸ hMaxξ)
        refine ⟨ξ, hE₂Sub hξE₂, fun _ ↦ ⟨hξE₂, fun β v hβv ↦ ⟨?_, fun z Z hvZ hzZ ↦ ?_⟩⟩⟩
        · have hvδ₁ : v ∈ δ₁o.toZFSet := hδ₁Sub (ZFSet.mem_ran_iff.mpr ⟨β, hβv⟩)
          rw [← hξEq]
          exact (ZFSet.isOrdinal_toZFSet ξo).isTransitive.mem_trans hvδ₁
            (Ordinal.toZFSet_mem_toZFSet_iff.mpr ((le_max_left _ _).trans_lt hMaxLtξ))
        · have hβDom : β ∈ f.dom := ZFSet.mem_dom_iff.mpr ⟨v, hβv⟩
          have hZIn : Z ∈ M.powersetIn M.modelOmegaTwo.toZFSet :=
            (ZFSet.pair_mem_prod.mp (hTFunc.1 hvZ)).2
          have hβZ : ZFSet.pair β Z ∈ TF :=
            ZFSet.pair_mem_funcComp_iff.mpr ⟨hβDom, hZIn, v, hβv, hvZ⟩
          have hzδ₂ : z ∈ δ₂o.toZFSet :=
            hδ₂Sub (ZFSet.mem_sUnion.mpr ⟨Z, ZFSet.mem_ran_iff.mpr ⟨β, hβZ⟩, hzZ⟩)
          rw [← hξEq]
          exact (ZFSet.isOrdinal_toZFSet ξo).isTransitive.mem_trans hzδ₂
            (Ordinal.toZFSet_mem_toZFSet_iff.mpr ((le_max_right _ _).trans_lt hMaxLtξ))
      · exact ⟨∅, Ordinal.toZFSet_zero ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr
          (Ordinal.omega0_pos.trans
            (hZF.modelOmegaOne_spec.1.trans (hZF.stInnrModelOrdSucc_spc hω1M).1)),
          fun h ↦ (hCond h).elim⟩
  obtain ⟨h, hhM, hhFunc, hhRec⟩ := exists_ord_rec_in_model hZF hω2M hω2M hGM hGFunc
  have hhStep : ∀ α ∈ M.modelOmegaTwo.toZFSet,
      ZFSet.zfApp h α ∈ E₂ ∧ ∀ β ∈ α, ZFSet.zfApp h β ∈ ZFSet.zfApp h α ∧
        ZFSet.zfApp T (ZFSet.zfApp h β) ⊆ ZFSet.zfApp h α := by
    intro α hα
    have hαSub : α ⊆ h.dom := by
      rw [ZFSet.isFunc_iff_dom hhFunc]
      exact fun β hβα ↦ (ZFSet.isOrdinal_toZFSet M.modelOmegaTwo).isTransitive.mem_trans hβα hα
    have hResP : ZFSet.funcRestrict h α ∈ PBase :=
      mem_powersetIn_iff.mpr ⟨fun z hz ↦ hhFunc.1 (ZFSet.sep_subset hz),
        hZF.funcRestrict_mem hhM (htr.mem_of_mem hω2M hα)⟩
    have hSpec := (hGSpec _ hResP).1 ⟨hhFunc.isPartialFunc.restrict,
      (ZFSet.IsPartialFunc.dom_funcRestrict hαSub).symm ▸ hα⟩
    rw [← hhRec α hα] at hSpec
    refine ⟨hSpec.1, fun β hβα ↦ ?_⟩
    have hβΩ2 := (ZFSet.isOrdinal_toZFSet M.modelOmegaTwo).isTransitive.mem_trans hβα hα
    have hβv := ZFSet.pair_mem_funcRestrict_iff.mpr ⟨isFunc_pair_zfApp_mem hhFunc hβΩ2, hβα⟩
    exact ⟨(hSpec.2 β _ hβv).1, fun z hz ↦
      (hSpec.2 β _ hβv).2 z _ (isFunc_pair_zfApp_mem hTFunc
        (zfApp_mem_of_isFunc hhFunc hβΩ2)) hz⟩
  let B₀ := h.ran
  have hB₀M : B₀ ∈ M := hZF.ran_mem hhM
  have hB₀SubE₂ : B₀ ⊆ E₂ := fun ξ hξ ↦ by
    obtain ⟨α, hαξ⟩ := ZFSet.mem_ran_iff.mp hξ
    rw [← zfApp_eq_of_isPartialFunc hhFunc.isPartialFunc hαξ]
    exact (hhStep α (ZFSet.pair_mem_prod.mp (hhFunc.1 hαξ)).1).1
  have hhBij : ZFSet.IsZFBijection M.modelOmegaTwo.toZFSet B₀ h := by
    refine ⟨hhFunc.isPartialFunc.isFunc_dom_ran |> fun hf ↦ by
        rwa [ZFSet.isFunc_iff_dom hhFunc] at hf,
      fun α₁ hα₁ α₂ hα₂ ξ h1 h2 ↦ ?_,
      fun ξ hξ ↦ let ⟨α, hαξ⟩ := ZFSet.mem_ran_iff.mp hξ
        ⟨α, (ZFSet.pair_mem_prod.mp (hhFunc.1 hαξ)).1, hαξ⟩⟩
    obtain ⟨o₁, _, ho₁⟩ := Ordinal.mem_toZFSet_iff.mp hα₁
    obtain ⟨o₂, _, ho₂⟩ := Ordinal.mem_toZFSet_iff.mp hα₂
    rcases lt_trichotomy o₁ o₂ with hlt | rfl | hgt
    · have h12 := (hhStep α₂ hα₂).2 α₁ (ho₁ ▸ ho₂ ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt)
      rw [zfApp_eq_of_isPartialFunc hhFunc.isPartialFunc h1,
        zfApp_eq_of_isPartialFunc hhFunc.isPartialFunc h2] at h12
      exact (ZFSet.mem_irrefl ξ h12.1).elim
    · exact ho₁.symm.trans ho₂
    · have h21 := (hhStep α₁ hα₁).2 α₂ (ho₁ ▸ ho₂ ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt)
      rw [zfApp_eq_of_isPartialFunc hhFunc.isPartialFunc h1,
        zfApp_eq_of_isPartialFunc hhFunc.isPartialFunc h2] at h21
      exact (ZFSet.mem_irrefl ξ h21.1).elim
  have hB₀Card : M.HasModelEquinumerous B₀ M.modelOmegaTwo.toZFSet :=
    ⟨hB₀M, hω2M, ZFSet.funcInv B₀ M.modelOmegaTwo.toZFSet h,
      hZF.funcInv_mem hω2M hB₀M hhM, ZFSet.isZFBijection_funcInv hhBij⟩
  refine ⟨B₀, hB₀M, Δ, hΔM, hB₀SubE₂.trans hE₂Sub, hB₀Card, hΔSub, hΔCnt,
    fun ξ hξ η hη hne ↦ ?_⟩
  obtain ⟨α, hαΩ2, hαξ⟩ := hhBij.2.2 ξ hξ
  obtain ⟨β, hβΩ2, hβη⟩ := hhBij.2.2 η hη
  have hαEq : ZFSet.zfApp h α = ξ := zfApp_eq_of_isPartialFunc hhFunc.isPartialFunc hαξ
  have hβEq : ZFSet.zfApp h β = η := zfApp_eq_of_isPartialFunc hhFunc.isPartialFunc hβη
  obtain ⟨oα, _, hoα⟩ := Ordinal.mem_toZFSet_iff.mp hαΩ2
  obtain ⟨oβ, _, hoβ⟩ := Ordinal.mem_toZFSet_iff.mp hβΩ2
  have hPair : ∀ u ∈ M.modelOmegaTwo.toZFSet, ∀ v ∈ M.modelOmegaTwo.toZFSet,
      u ∈ v → ZFSet.zfApp T (ZFSet.zfApp h u) ∩ ZFSet.zfApp T (ZFSet.zfApp h v) = Δ := by
    intro u hu v hv huv
    have hSub := (hhStep v hv).2 u huv |>.2
    have hEq1 : ZFSet.zfApp T (ZFSet.zfApp h u) ∩ ZFSet.zfApp T (ZFSet.zfApp h v) =
        ZFSet.zfApp T (ZFSet.zfApp h u) ∩ (ZFSet.zfApp T (ZFSet.zfApp h v) ∩ ZFSet.zfApp h v) := by
      ext z; simp only [ZFSet.mem_inter]
      exact ⟨fun ⟨hzu, hzv⟩ ↦ ⟨hzu, hzv, hSub hzu⟩, fun ⟨hzu, hzv, _⟩ ↦ ⟨hzu, hzv⟩⟩
    rw [hEq1, hE₂Inter _ (hhStep v hv).1]
    have hΔSubU : Δ ⊆ ZFSet.zfApp T (ZFSet.zfApp h u) := by
      rw [← hE₂Inter _ (hhStep u hu).1]
      exact fun _ hz ↦ (ZFSet.mem_inter.mp hz).1
    ext z; simp only [ZFSet.mem_inter]
    exact ⟨fun ⟨_, hzΔ⟩ ↦ hzΔ, fun hzΔ ↦ ⟨hΔSubU hzΔ, hzΔ⟩⟩
  rcases lt_trichotomy oα oβ with hlt | rfl | hgt
  · rw [← hαEq, ← hβEq]
    exact hPair α hαΩ2 β hβΩ2 (hoα ▸ hoβ ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt)
  · exact (hne (hαEq.symm.trans (hoα.symm.trans hoβ ▸ hβEq))).elim
  · have hComm : ZFSet.zfApp T ξ ∩ ZFSet.zfApp T η = ZFSet.zfApp T η ∩ ZFSet.zfApp T ξ := by
      ext z; simp only [ZFSet.mem_inter, and_comm]
    rw [hComm, ← hαEq, ← hβEq]
    exact hPair β hβΩ2 α hαΩ2 (hoα ▸ hoβ ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt)

/-- Internal $\Delta$-system lemma on $\omega_2^M$ under internal $\mathsf{CH}$
(`\label{Delta_lemma_CH}` relativized to `M`): for every index set `A ∈ M` with
`A ⊆ M.modelOmegaTwo.toZFSet` equinumerous in `M` to `M.modelOmegaTwo.toZFSet` and every internal
family `S : A → P^M(ω_2^M)` of `M`-countable subsets of `ω_2^M`, there exist `B ∈ M` and an
`M`-countable root `Δ ∈ M` such that `B ⊆ A`, `B` is equinumerous in `M` to `ω_2^M`, and
`(S(α))_{α ∈ B}` has constant pairwise intersection `Δ`. -/
theorem exists_deltaSystem_omegaTwo_in_model {M : ZFClass.{u}} (hM : M.IsZFCModel)
    (hCH : M.HasModelContinuumEq M.modelOmegaOne)
    {A S : ZFSet.{u}} (hAM : A ∈ M) (hASub : A ⊆ M.modelOmegaTwo.toZFSet)
    (hACard : M.HasModelEquinumerous A M.modelOmegaTwo.toZFSet)
    (hSM : S ∈ M) (hSFunc : ZFSet.IsFunc A (M.powersetIn M.modelOmegaTwo.toZFSet) S)
    (hSCnt : ∀ α ∈ A, M.IsModelCountable (ZFSet.zfApp S α)) :
    ∃ B ∈ M, ∃ Δ ∈ M,
      B ⊆ A ∧
      M.HasModelEquinumerous B M.modelOmegaTwo.toZFSet ∧
      Δ ⊆ M.modelOmegaTwo.toZFSet ∧
      M.IsModelCountable Δ ∧
      ∀ α ∈ B, ∀ β ∈ B, α ≠ β → ZFSet.zfApp S α ∩ ZFSet.zfApp S β = Δ := by
  let hZF := hM.isZFModel; let htr := hZF.isTransitiveClass
  obtain ⟨_, hω2M, fA, hfAM, hfABij⟩ := hACard
  let e := ZFSet.funcInv M.modelOmegaTwo.toZFSet A fA
  have heM : e ∈ M := hZF.funcInv_mem hAM hω2M hfAM
  have heBij : ZFSet.IsZFBijection M.modelOmegaTwo.toZFSet A e :=
    ZFSet.isZFBijection_funcInv hfABij
  let PΩ2 := M.powersetIn M.modelOmegaTwo.toZFSet
  let T := ZFSet.funcComp M.modelOmegaTwo.toZFSet PΩ2 e S
  have hTM : T ∈ M := hZF.funcComp_mem hω2M hAM (hZF.powersetIn_mem hω2M) heM hSM heBij.1.1
  have hTFunc : ZFSet.IsFunc M.modelOmegaTwo.toZFSet PΩ2 T := ZFSet.isFunc_funcComp heBij.1 hSFunc
  have hTApp : ∀ ξ ∈ M.modelOmegaTwo.toZFSet,
      ZFSet.zfApp T ξ = ZFSet.zfApp S (ZFSet.zfApp e ξ) := by
    intro ξ hξ
    obtain ⟨_, _, α, hξα, hαZ⟩ := ZFSet.pair_mem_funcComp_iff.mp (isFunc_pair_zfApp_mem hTFunc hξ)
    rw [zfApp_eq_of_isPartialFunc heBij.1.isPartialFunc hξα]
    exact (zfApp_eq_of_isPartialFunc hSFunc.isPartialFunc hαZ).symm
  obtain ⟨B₀, hB₀M, Δ, hΔM, hB₀Sub, hB₀Card, hΔSub, hΔCnt, hTDelta⟩ :=
    exists_deltaSystem_omegaTwo_indexed hM hCH hTM hTFunc fun ξ hξ ↦ by
      rw [hTApp ξ hξ]; exact hSCnt _ (zfApp_mem_of_isFunc heBij.1 hξ)
  let B := M.modelOmegaTwo.toZFSet.sep fun α ↦ ∃ ξ ∈ B₀, ZFSet.pair ξ α ∈ e
  have hBM : B ∈ M :=
    (StDef.congr (fun xs ↦ by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        exact ⟨fun ⟨ξ, hξB₀, hξα⟩ ↦ ⟨⟨ξ, htr.mem_of_mem hB₀M hξB₀⟩, hξB₀, hξα⟩,
          fun ⟨ξ, hξB₀, hξα⟩ ↦ ⟨ξ.1, hξB₀, hξα⟩⟩) <|
      StDef.ex ((StDef.of_mem_const 0 ⟨B₀, hB₀M⟩).and
        (stDef_pairMem_const htr ⟨e, heM⟩ 0 1))).sep_mem htr hZF.satisfiesComprehension hω2M
  have hBSubA : B ⊆ A := fun α hαB ↦ by
    obtain ⟨_, ξ, _, hξα⟩ := ZFSet.mem_sep.mp hαB
    exact (ZFSet.pair_mem_prod.mp (heBij.1.1 hξα)).2
  let eB := ZFSet.funcRestrict e B₀
  have heBM : eB ∈ M := hZF.funcRestrict_mem heM hB₀M
  have heBBij : ZFSet.IsZFBijection B₀ B eB := by
    refine ⟨⟨fun p hp ↦ ?_, fun ξ hξB₀ ↦ ?_⟩, fun ξ₁ hξ₁ ξ₂ hξ₂ α h1 h2 ↦ ?_,
      fun α hαB ↦ ?_⟩
    · obtain ⟨hpE, ξ, hξB₀, α, rfl⟩ := ZFSet.mem_funcRestrict_iff.mp hp
      have hαA := (ZFSet.pair_mem_prod.mp (heBij.1.1 hpE)).2
      exact ZFSet.pair_mem_prod.mpr ⟨hξB₀, ZFSet.mem_sep.mpr ⟨hASub hαA, ξ, hξB₀, hpE⟩⟩
    · obtain ⟨α, hξα, hαU⟩ := heBij.1.2 ξ (hB₀Sub hξB₀)
      exact ⟨α, ZFSet.pair_mem_funcRestrict_iff.mpr ⟨hξα, hξB₀⟩,
        fun α' h' ↦ hαU α' (ZFSet.pair_mem_funcRestrict_iff.mp h').1⟩
    · exact heBij.2.1 ξ₁ (hB₀Sub hξ₁) ξ₂ (hB₀Sub hξ₂) α
        (ZFSet.pair_mem_funcRestrict_iff.mp h1).1 (ZFSet.pair_mem_funcRestrict_iff.mp h2).1
    · obtain ⟨_, ξ, hξB₀, hξα⟩ := ZFSet.mem_sep.mp hαB
      exact ⟨ξ, hξB₀, ZFSet.pair_mem_funcRestrict_iff.mpr ⟨hξα, hξB₀⟩⟩
  obtain ⟨_, _, fB₀, hfB₀M, hfB₀Bij⟩ := hB₀Card
  let fB := ZFSet.funcComp B M.modelOmegaTwo.toZFSet (ZFSet.funcInv B B₀ eB) fB₀
  have hfBM : fB ∈ M := hZF.funcComp_mem hBM hB₀M hω2M
    (hZF.funcInv_mem hB₀M hBM heBM) hfB₀M (ZFSet.isZFBijection_funcInv heBBij).1.1
  have hBCard : M.HasModelEquinumerous B M.modelOmegaTwo.toZFSet :=
    ⟨hBM, hω2M, fB, hfBM,
      ZFSet.isZFBijection_funcComp (ZFSet.isZFBijection_funcInv heBBij) hfB₀Bij⟩
  refine ⟨B, hBM, Δ, hΔM, hBSubA, hBCard, hΔSub, hΔCnt, fun α hαB β hβB hαβ ↦ ?_⟩
  obtain ⟨_, ξ, hξB₀, hξα⟩ := ZFSet.mem_sep.mp hαB
  obtain ⟨_, η, hηB₀, hηβ⟩ := ZFSet.mem_sep.mp hβB
  have hξEq : ZFSet.zfApp e ξ = α := zfApp_eq_of_isPartialFunc heBij.1.isPartialFunc hξα
  have hηEq : ZFSet.zfApp e η = β := zfApp_eq_of_isPartialFunc heBij.1.isPartialFunc hηβ
  have hξη : ξ ≠ η := fun hEq ↦ hαβ (hξEq.symm.trans (hEq ▸ hηEq))
  rw [← hξEq, ← hηEq, ← hTApp ξ (hB₀Sub hξB₀), ← hTApp η (hB₀Sub hηB₀)]
  exact hTDelta ξ hξB₀ η hηB₀ hξη

end InternalDeltaSystemModel

end Papers.arxiv_2412_11191

end
