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


public import Papers.arxiv_2412_11191.InternalDeltaSystemModel

/-!
# Internal Cross-Disjointness and Disjoint Sequences in $(\omega_2^M)^\omega$

This module proves the remaining two set-theoretic combinatorics lemmas from Section 2.4 of Damian
Głodkowski and Piotr Koszmider, *Products of C*-algebras that do not embed into the Calkin algebra*
(`arXiv:2412.11191`), relativized to any transitive $\mathrm{ZFC}$-model class `M : ZFClass.{u}`
(`hM : M.IsZFCModel`), under standard Lean axioms (and re-exports
`exists_deltaSystem_omegaTwo_in_model` from `InternalDeltaSystemModel`):

## Main declarations

- `Papers.arxiv_2412_11191.exists_disjoint_cross_in_model`: internal cross-disjointness for a
  pairwise disjoint countable family and an arbitrary countable family on $\omega_2^M$ under
  internal $\mathsf{CH}$.
- `Papers.arxiv_2412_11191.exists_disjoint_omegaTwo_seqs_in_model`: internal lexicographic
  transfinite extraction of $(\omega_2)^M$ sequences in $(\omega_2^M)^\omega$ with pairwise
  disjoint off-root petals and pairwise disjoint function graphs.

## Source correspondence

- Lemma `\label{RcapS}` (relativized to `M`): `exists_disjoint_cross_in_model`.
- Lemma `\label{functions}` (relativized to `M`): `exists_disjoint_omegaTwo_seqs_in_model`.

## Formalization Notes

None.
-/

public section

open FirstOrder FirstOrder.Language Set ZFClass
open scoped Cardinal Ordinal

namespace Papers.arxiv_2412_11191

universe u

section InternalSetCombinatorics

/-! ### 0. Internal Set-Difference and Currying Helpers -/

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

private lemma sdiff_const_family {M : ZFClass.{u}} (hZF : M.IsZFModel)
    {I X F Δ : ZFSet.{u}} (hIM : I ∈ M) (hXM : X ∈ M) (hFM : F ∈ M) (hΔM : Δ ∈ M)
    (hFFunc : ZFSet.IsFunc I (M.powersetIn X) F) :
    ∃ PF ∈ M, ZFSet.IsFunc I (M.powersetIn X) PF ∧
      ∀ i ∈ I, ZFSet.zfApp PF i = ZFSet.zfApp F i \ Δ := by
  let htr := hZF.isTransitiveClass; let hrud := hZF.isRudimentaryClosed
  let PX := M.powersetIn X
  have hPXM : PX ∈ M := hZF.powersetIn_mem hXM
  let PF := (I.prod PX).sep fun q ↦
    ∃ i Y W : ZFSet.{u}, q = ZFSet.pair i Y ∧ ZFSet.pair i W ∈ F ∧
      ∀ z : ZFSet.{u}, z ∈ Y ↔ z ∈ W ∧ z ∉ Δ
  have hPFM : PF ∈ M :=
    (StDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        constructor
        · rintro ⟨i, Y, W, hq, hiW, hiff⟩
          exact ⟨⟨i, pair_left_mem htr (hq ▸ (xs 0).2)⟩,
            ⟨Y, pair_right_mem htr (hq ▸ (xs 0).2)⟩,
            ⟨W, pair_right_mem htr (htr.mem_of_mem hFM hiW)⟩, hq, hiW, fun z ↦ hiff z.1⟩
        · rintro ⟨i, Y, W, hq, hiW, hiff⟩
          exact ⟨i.1, Y.1, W.1, hq, hiW, fun z ↦
            ⟨fun hzY ↦ (hiff ⟨z, htr.mem_of_mem Y.2 hzY⟩).mp hzY,
             fun ⟨hzW, hzΔ⟩ ↦ (hiff ⟨z, htr.mem_of_mem W.2 hzW⟩).mpr ⟨hzW, hzΔ⟩⟩⟩) <|
      StDef.ex <| StDef.ex <| StDef.ex <|
        ((isDef_isPair htr).relabel (![2, 1, 3] : Fin 3 → Fin 4)).and <|
        (stDef_pairMem_const htr ⟨F, hFM⟩ 2 0).and <|
        StDef.all ((StDef.of_mem 0 2).iff
          ((StDef.of_mem 0 1).and ((StDef.of_mem_const 0 ⟨Δ, hΔM⟩).not)))).sep_mem
      htr hZF.satisfiesComprehension (hrud.prod_mem hIM hPXM)
  have hPFFunc : ZFSet.IsFunc I PX PF := by
    refine ⟨ZFSet.sep_subset, fun i hiI ↦ ?_⟩
    obtain ⟨hFiSub, hFiM⟩ := mem_powersetIn_iff.mp (zfApp_mem_of_isFunc hFFunc hiI)
    let Y := ZFSet.zfApp F i \ Δ
    have hYP : Y ∈ PX := mem_powersetIn_iff.mpr
      ⟨fun _ hz ↦ hFiSub (ZFSet.mem_sdiff.mp hz).1, hrud.sdiff_mem hFiM hΔM⟩
    refine ⟨Y, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hiI, hYP⟩, i, Y, ZFSet.zfApp F i,
        rfl, isFunc_pair_zfApp_mem hFFunc hiI, fun _ ↦ ZFSet.mem_sdiff⟩, fun Y' hY' ↦ ?_⟩
    obtain ⟨_, i', Y'', W', hpEq, hi'W, hiff⟩ := ZFSet.mem_sep.mp hY'
    obtain ⟨ei, eY⟩ := ZFSet.pair_injective hpEq
    subst ei eY
    rw [← zfApp_eq_of_isPartialFunc hFFunc.isPartialFunc hi'W] at hiff
    exact ZFSet.ext fun z ↦ (hiff z).trans ZFSet.mem_sdiff.symm
  refine ⟨PF, hPFM, hPFFunc, fun i hiI ↦ ?_⟩
  obtain ⟨_, i', Y', W', hpEq, hi'W, hiff⟩ :=
    ZFSet.mem_sep.mp (isFunc_pair_zfApp_mem hPFFunc hiI)
  obtain ⟨ei, eY⟩ := ZFSet.pair_injective hpEq
  subst ei eY
  rw [← zfApp_eq_of_isPartialFunc hFFunc.isPartialFunc hi'W] at hiff
  exact ZFSet.ext fun z ↦ (hiff z).trans ZFSet.mem_sdiff.symm

private lemma curry_func_in_model {M : ZFClass.{u}} (hZF : M.IsZFModel)
    {A B C F : ZFSet.{u}} (hAM : A ∈ M) (hBM : B ∈ M) (hCM : C ∈ M) (hFM : F ∈ M)
    (hFFunc : ZFSet.IsFunc (A.prod B) C F) :
    ∃ CF ∈ M, ZFSet.IsFunc A (M.funcSpaceIn B C) CF ∧
      ∀ a ∈ A, ∀ b ∈ B,
        ZFSet.zfApp (ZFSet.zfApp CF a) b = ZFSet.zfApp F (ZFSet.pair a b) := by
  let htr := hZF.isTransitiveClass; let hrud := hZF.isRudimentaryClosed
  let hcomp := hZF.satisfiesComprehension
  let FBC := M.funcSpaceIn B C
  have hFBCM : FBC ∈ M := hZF.funcSpaceIn_mem hBM hCM
  let CF := (A.prod FBC).sep fun r ↦
    ∃ a g : ZFSet.{u}, r = ZFSet.pair a g ∧
      ∀ b c : ZFSet.{u}, ZFSet.pair b c ∈ g ↔
        ∃ p : ZFSet.{u}, p = ZFSet.pair a b ∧ ZFSet.pair p c ∈ F
  have hCFM : CF ∈ M :=
    (StDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        constructor
        · rintro ⟨a, g, hr, hiff⟩
          have haM := pair_left_mem htr (hr ▸ (xs 0).2)
          exact ⟨⟨a, haM⟩, ⟨g, pair_right_mem htr (hr ▸ (xs 0).2)⟩, hr, fun b c ↦
            ⟨fun hbc ↦ let ⟨p, hp, hpc⟩ := (hiff b.1 c.1).mp hbc
              ⟨⟨p, hp ▸ hrud.pair_mem haM b.2⟩, hp, hpc⟩,
             fun ⟨p, hp, hpc⟩ ↦ (hiff b.1 c.1).mpr ⟨p.1, hp, hpc⟩⟩⟩
        · rintro ⟨a, g, hr, hiff⟩
          refine ⟨a.1, g.1, hr, fun b c ↦ ⟨fun hbc ↦ ?_, fun ⟨p, hp, hpc⟩ ↦ ?_⟩⟩
          · have hm := htr.mem_of_mem g.2 hbc
            obtain ⟨p, hp, hpc⟩ :=
              (hiff ⟨b, pair_left_mem htr hm⟩ ⟨c, pair_right_mem htr hm⟩).mp hbc
            exact ⟨p.1, hp, hpc⟩
          · have hm := htr.mem_of_mem hFM hpc
            have hpM := pair_left_mem htr hm
            exact (hiff ⟨b, pair_right_mem htr (hp ▸ hpM)⟩ ⟨c, pair_right_mem htr hm⟩).mpr
              ⟨⟨p, hpM⟩, hp, hpc⟩) <|
      StDef.ex <| StDef.ex <|
        ((isDef_isPair htr).relabel (![1, 0, 2] : Fin 3 → Fin 3)).and <|
        StDef.all <| StDef.all <|
          ((isDef_pairMem htr).relabel (![1, 0, 2] : Fin 3 → Fin 5)).iff <|
          StDef.ex (((isDef_isPair htr).relabel (![4, 2, 0] : Fin 3 → Fin 6)).and
            (stDef_pairMem_const htr ⟨F, hFM⟩ 0 1))).sep_mem
      htr hcomp (hrud.prod_mem hAM hFBCM)
  have hCFFunc : ZFSet.IsFunc A FBC CF := by
    refine ⟨ZFSet.sep_subset, fun a haA ↦ ?_⟩
    have haM := htr.mem_of_mem hAM haA
    let ga := (B.prod C).sep fun q ↦
      ∃ b c p a' : ZFSet.{u}, a' = a ∧ q = ZFSet.pair b c ∧ p = ZFSet.pair a' b ∧
        ZFSet.pair p c ∈ F
    have hgaM : ga ∈ M :=
      (StDef.congr (fun xs ↦ by
          simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, Subtype.ext_iff]
          exact ⟨fun ⟨b, c, p, a', ha', hq, hp, hpc⟩ ↦
              ⟨⟨b, pair_left_mem htr (hq ▸ (xs 0).2)⟩,
               ⟨c, pair_right_mem htr (hq ▸ (xs 0).2)⟩,
               ⟨p, pair_left_mem htr (htr.mem_of_mem hFM hpc)⟩,
               ⟨a', ha' ▸ haM⟩, ha', hq, hp, hpc⟩,
            fun ⟨b, c, p, a', ha', hq, hp, hpc⟩ ↦ ⟨b.1, c.1, p.1, a'.1, ha', hq, hp, hpc⟩⟩) <|
        StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <|
          (StDef.of_const_eq 0 ⟨a, haM⟩).and <|
          ((isDef_isPair htr).relabel (![3, 2, 4] : Fin 3 → Fin 5)).and <|
          ((isDef_isPair htr).relabel (![0, 3, 1] : Fin 3 → Fin 5)).and
          (stDef_pairMem_const htr ⟨F, hFM⟩ 1 2)).sep_mem htr hcomp (hrud.prod_mem hBM hCM)
    have hgaIff : ∀ b c, ZFSet.pair b c ∈ ga ↔ ZFSet.pair (ZFSet.pair a b) c ∈ F := fun b c ↦ by
      simp only [ga, ZFSet.mem_sep, ZFSet.pair_mem_prod]
      refine ⟨fun ⟨_, b', c', p, a', ha', hq, hp, hpc⟩ ↦ ?_, fun hpc ↦ ?_⟩
      · obtain ⟨eb, ec⟩ := ZFSet.pair_injective hq
        rwa [eb, ec, ← ha', ← hp]
      · have hpP := ZFSet.pair_mem_prod.mp (hFFunc.1 hpc)
        exact ⟨⟨(ZFSet.pair_mem_prod.mp hpP.1).2, hpP.2⟩, b, c, ZFSet.pair a b, a, rfl, rfl, rfl,
          hpc⟩
    have hgaFunc : ZFSet.IsFunc B C ga :=
      ⟨ZFSet.sep_subset, fun b hbB ↦ by
        obtain ⟨c, hpc, hcU⟩ := hFFunc.2 (ZFSet.pair a b) (ZFSet.pair_mem_prod.mpr ⟨haA, hbB⟩)
        exact ⟨c, (hgaIff b c).mpr hpc, fun c' hc' ↦ hcU c' ((hgaIff b c').mp hc')⟩⟩
    have hgaFBC : ga ∈ FBC := mem_funcSpaceIn_iff.mpr ⟨hgaM, hgaFunc⟩
    refine ⟨ga, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨haA, hgaFBC⟩, a, ga, rfl,
        fun b c ↦ (hgaIff b c).trans ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨_, hp, h⟩ ↦ hp ▸ h⟩⟩,
      fun g' hg' ↦ ?_⟩
    obtain ⟨hgp, a', g'', hr, hiff⟩ := ZFSet.mem_sep.mp hg'
    obtain ⟨ea, eg⟩ := ZFSet.pair_injective hr
    subst ea eg
    have hg'Sub := (mem_funcSpaceIn_iff.mp (ZFSet.pair_mem_prod.mp hgp).2).2.1
    refine ZFSet.ext fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · obtain ⟨b, _, c, _, rfl⟩ := ZFSet.mem_prod.mp (hg'Sub hz)
      obtain ⟨p, rfl, hpc⟩ := (hiff b c).mp hz
      exact (hgaIff b c).mpr hpc
    · obtain ⟨b, _, c, _, rfl⟩ := ZFSet.mem_prod.mp (ZFSet.sep_subset hz)
      exact (hiff b c).mpr ⟨_, rfl, (hgaIff b c).mp hz⟩
  refine ⟨CF, hCFM, hCFFunc, fun a haA b hbB ↦ ?_⟩
  have hgaFunc := (mem_funcSpaceIn_iff.mp (zfApp_mem_of_isFunc hCFFunc haA)).2
  obtain ⟨_, a', g', hr, hiff⟩ := ZFSet.mem_sep.mp (isFunc_pair_zfApp_mem hCFFunc haA)
  obtain ⟨ea, eg⟩ := ZFSet.pair_injective hr
  subst ea eg
  obtain ⟨p, rfl, hpc⟩ := (hiff b _).mp (isFunc_pair_zfApp_mem hgaFunc hbB)
  exact (zfApp_eq_of_isPartialFunc hFFunc.isPartialFunc hpc).symm

/-! ### 2. Internal Cross-Disjointness on $\omega_2^M$ under $\mathsf{CH}$ -/

/-- Internal cross-disjointness lemma on $\omega_2^M$ under internal $\mathsf{CH}$
(`\label{RcapS}` relativized to `M`): for every internal family `S : ω_2^M → P^M(ω_2^M)` of
pairwise disjoint `M`-countable subsets of `ω_2^M` and every internal family
`R : ω_2^M → P^M(ω_2^M)` of `M`-countable subsets of `ω_2^M`, there exist distinct
`ξ, η ∈ ω_2^M` with `S(ξ) ∩ R(η) = ∅` and `S(η) ∩ R(ξ) = ∅`. -/
theorem exists_disjoint_cross_in_model {M : ZFClass.{u}} (hM : M.IsZFCModel)
    (hCH : M.HasModelContinuumEq M.modelOmegaOne)
    {S R : ZFSet.{u}} (hSM : S ∈ M) (hRM : R ∈ M)
    (hSFunc : ZFSet.IsFunc M.modelOmegaTwo.toZFSet (M.powersetIn M.modelOmegaTwo.toZFSet) S)
    (hRFunc : ZFSet.IsFunc M.modelOmegaTwo.toZFSet (M.powersetIn M.modelOmegaTwo.toZFSet) R)
    (hSCnt : ∀ α ∈ M.modelOmegaTwo.toZFSet, M.IsModelCountable (ZFSet.zfApp S α))
    (hRCnt : ∀ α ∈ M.modelOmegaTwo.toZFSet, M.IsModelCountable (ZFSet.zfApp R α))
    (hSDisj : ∀ α ∈ M.modelOmegaTwo.toZFSet, ∀ β ∈ M.modelOmegaTwo.toZFSet,
      α ≠ β → ZFSet.zfApp S α ∩ ZFSet.zfApp S β = ∅) :
    ∃ ξ ∈ M.modelOmegaTwo.toZFSet, ∃ η ∈ M.modelOmegaTwo.toZFSet,
      ξ ≠ η ∧
      ZFSet.zfApp S ξ ∩ ZFSet.zfApp R η = ∅ ∧
      ZFSet.zfApp S η ∩ ZFSet.zfApp R ξ = ∅ := by
  let hZF := hM.isZFModel; let htr := hZF.isTransitiveClass
  let hrud := hZF.isRudimentaryClosed; let hcomp := hZF.satisfiesComprehension
  have hωSpec := hZF.modelOmegaOne_spec
  have hω2Spec := hZF.stInnrModelOrdSucc_spc hωSpec.2.1.1
  let Ω2 := M.modelOmegaTwo.toZFSet
  have hω2M : Ω2 ∈ M := hω2Spec.2.1.1
  let PΩ2 := M.powersetIn Ω2
  have hPΩ2M : PΩ2 ∈ M := hZF.powersetIn_mem hω2M
  have hΩ2Card : M.HasModelEquinumerous Ω2 Ω2 :=
    ⟨hω2M, hω2M, ZFSet.funcId Ω2, hZF.funcId_mem hω2M, ZFSet.isZFBijection_funcId Ω2⟩
  obtain ⟨A, hAM, Δ, hΔM, hASub, hACard, _, hΔCnt, hRDelta⟩ :=
    exists_deltaSystem_omegaTwo_in_model hM hCH hω2M Subset.rfl hΩ2Card hRM hRFunc hRCnt
  have hAUnb := unbounded_of_hasModelEquinumerous_omegaTwo hM hAM hASub hACard
  obtain ⟨hBad1M, hBad1Inj⟩ := bad_hitting_inj_omegaOne hM hω2M hSM hΔM hSFunc hSDisj
    (countable_inj_modelOmegaOne hZF hΔCnt)
  let Bad1 := Ω2.sep fun α ↦ ZFSet.zfApp S α ∩ Δ ≠ ∅
  let B := A \ Bad1
  have hBM : B ∈ M := hrud.sdiff_mem hAM hBad1M
  have hBSub : B ⊆ Ω2 := fun _ hz ↦ hASub (ZFSet.mem_sdiff.mp hz).1
  have hBUnb := unbounded_sdiff_of_inj_omegaOne hM hAM hBad1M hASub hAUnb hBad1Inj
  have h0Ω2 : (∅ : ZFSet.{u}) ∈ Ω2 :=
    Ordinal.toZFSet_zero ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr
      (Ordinal.omega0_pos.trans (hωSpec.1.trans hω2Spec.1))
  obtain ⟨ξ, hξB, _⟩ := hBUnb ∅ h0Ω2
  have hξA : ξ ∈ A := (ZFSet.mem_sdiff.mp hξB).1
  have hξΩ2 : ξ ∈ Ω2 := hASub hξA
  have hSξΔ : ZFSet.zfApp S ξ ∩ Δ = ∅ := by
    by_contra hne
    exact (ZFSet.mem_sdiff.mp hξB).2 (ZFSet.mem_sep.mpr ⟨hξΩ2, hne⟩)
  have hRξM : ZFSet.zfApp R ξ ∈ M := (mem_powersetIn_iff.mp (zfApp_mem_of_isFunc hRFunc hξΩ2)).2
  obtain ⟨hBad2M, hBad2Inj⟩ := bad_hitting_inj_omegaOne hM hω2M hSM hRξM hSFunc hSDisj
    (countable_inj_modelOmegaOne hZF (hRCnt ξ hξΩ2))
  let Bad2 := Ω2.sep fun α ↦ ZFSet.zfApp S α ∩ ZFSet.zfApp R ξ ≠ ∅
  let C := B \ Bad2
  have hCM : C ∈ M := hrud.sdiff_mem hBM hBad2M
  have hCSub : C ⊆ Ω2 := fun _ hz ↦ hBSub (ZFSet.mem_sdiff.mp hz).1
  have hCUnb := unbounded_sdiff_of_inj_omegaOne hM hBM hBad2M hBSub hBUnb hBad2Inj
  obtain ⟨PR₀, hPR₀M, hPR₀Func, hPR₀App⟩ := sdiff_const_family hZF hω2M hω2M hRM hΔM hRFunc
  let PR := ZFSet.funcRestrict PR₀ A
  have hPRM : PR ∈ M := hZF.funcRestrict_mem hPR₀M hAM
  have hPRFunc : ZFSet.IsFunc A PΩ2 PR := hPR₀Func.restrict hASub
  have hPRApp : ∀ η ∈ A, ZFSet.zfApp PR η = ZFSet.zfApp R η \ Δ := fun η hηA ↦ by
    have hmem := (ZFSet.pair_mem_funcRestrict_iff.mp (isFunc_pair_zfApp_mem hPRFunc hηA)).1
    exact (zfApp_eq_of_isPartialFunc hPR₀Func.isPartialFunc hmem).symm.trans
      (hPR₀App η (hASub hηA))
  have hPRDisj : ∀ α ∈ A, ∀ β ∈ A, α ≠ β → ZFSet.zfApp PR α ∩ ZFSet.zfApp PR β = ∅ := by
    intro α hα β hβ hne
    rw [hPRApp α hα, hPRApp β hβ]
    refine ZFSet.ext fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ (ZFSet.notMem_empty z hz).elim⟩
    obtain ⟨hz1, hz2⟩ := ZFSet.mem_inter.mp hz
    obtain ⟨hzRα, hzNotΔ⟩ := ZFSet.mem_sdiff.mp hz1
    have hzΔ : z ∈ Δ := hRDelta α hα β hβ hne ▸
      ZFSet.mem_inter.mpr ⟨hzRα, (ZFSet.mem_sdiff.mp hz2).1⟩
    exact (hzNotΔ hzΔ).elim
  have hSξM : ZFSet.zfApp S ξ ∈ M := (mem_powersetIn_iff.mp (zfApp_mem_of_isFunc hSFunc hξΩ2)).2
  obtain ⟨hBad3M, hBad3Inj⟩ := bad_hitting_inj_omegaOne hM hAM hPRM hSξM hPRFunc hPRDisj
    (countable_inj_modelOmegaOne hZF (hSCnt ξ hξΩ2))
  let Bad3 := A.sep fun η ↦ ZFSet.zfApp PR η ∩ ZFSet.zfApp S ξ ≠ ∅
  obtain ⟨η, hηD, hξη⟩ :=
    unbounded_sdiff_of_inj_omegaOne hM hCM hBad3M hCSub hCUnb hBad3Inj ξ hξΩ2
  obtain ⟨hηC, hηNotBad3⟩ := ZFSet.mem_sdiff.mp hηD
  obtain ⟨hηB, hηNotBad2⟩ := ZFSet.mem_sdiff.mp hηC
  have hηA : η ∈ A := (ZFSet.mem_sdiff.mp hηB).1
  have hηΩ2 : η ∈ Ω2 := hASub hηA
  have hSηRξ : ZFSet.zfApp S η ∩ ZFSet.zfApp R ξ = ∅ := by
    by_contra hne
    exact hηNotBad2 (ZFSet.mem_sep.mpr ⟨hηΩ2, hne⟩)
  have hPRηSξ : (ZFSet.zfApp R η \ Δ) ∩ ZFSet.zfApp S ξ = ∅ := by
    rw [← hPRApp η hηA]
    by_contra hne
    exact hηNotBad3 (ZFSet.mem_sep.mpr ⟨hηA, hne⟩)
  refine ⟨ξ, hξΩ2, η, hηΩ2, fun hEq ↦ ZFSet.mem_irrefl ξ (hEq ▸ hξη), ?_, hSηRξ⟩
  refine ZFSet.ext fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ (ZFSet.notMem_empty z hz).elim⟩
  obtain ⟨hzSξ, hzRη⟩ := ZFSet.mem_inter.mp hz
  by_cases hzΔ : z ∈ Δ
  · have hm : z ∈ ZFSet.zfApp S ξ ∩ Δ := ZFSet.mem_inter.mpr ⟨hzSξ, hzΔ⟩
    rw [hSξΔ] at hm; exact hm
  · have hm : z ∈ (ZFSet.zfApp R η \ Δ) ∩ ZFSet.zfApp S ξ :=
      ZFSet.mem_inter.mpr ⟨ZFSet.mem_sdiff.mpr ⟨hzRη, hzΔ⟩, hzSξ⟩
    rw [hPRηSξ] at hm; exact hm

/-! ### 3. Internal Transfinite Sequence Extraction in $(\omega_2^M)^\omega$ -/

private lemma ord_mem_trans {θ : Ordinal.{u}} {a b c : ZFSet.{u}}
    (ha : a ∈ θ.toZFSet) (hb : b ∈ θ.toZFSet) (hc : c ∈ θ.toZFSet)
    (hab : a ∈ b) (hbc : b ∈ c) : a ∈ c := by
  obtain ⟨o₁, _, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
  obtain ⟨o₂, _, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hb
  obtain ⟨o₃, _, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hc
  exact Ordinal.toZFSet_mem_toZFSet_iff.mpr
    ((Ordinal.toZFSet_mem_toZFSet_iff.mp hab).trans (Ordinal.toZFSet_mem_toZFSet_iff.mp hbc))

/-- Internal transfinite sequence extraction in $(\omega_2^M)^\omega$ (`\label{functions}`
relativized to `M`): given internal sequences `Afam : ω → P^M(ω_2^M)` with each `Afam(n)`
equinumerous in `M` to `ω_2^M`, `Sfam : (ω × ω_2^M) → P^M(ω_2^M)` with each `Sfam(n, α)`
`M`-countable, and `Δfam : ω → P^M(ω_2^M)` such that `(Sfam(n, α))_{α ∈ Afam(n)}` is a
`Δ`-system with root `Δfam(n)` and `(⋃_{k ∈ ω} Δfam(k)) ∩ Sfam(n, α) = Δfam(n)` for all
`α ∈ Afam(n)`, there exists an internal family `γFam : ω_2^M → (ω →^M ω_2^M)` such that
`γ_ξ(n) ∈ Afam(n)`, the off-root petals `Sfam(n, γ_ξ(n)) \ Δfam(n)` are pairwise disjoint for
distinct `(ξ, n) ≠ (η, m)`, and `γ_ξ` and `γ_η` have disjoint graphs and disjoint ranges for
`ξ ≠ η`. -/
theorem exists_disjoint_omegaTwo_seqs_in_model {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {Afam Sfam Δfam : ZFSet.{u}} (hAfamM : Afam ∈ M) (hSfamM : Sfam ∈ M) (hΔfamM : Δfam ∈ M)
    (hAfamFunc : ZFSet.IsFunc Ordinal.omega0.toZFSet
      (M.powersetIn M.modelOmegaTwo.toZFSet) Afam)
    (hAfamCard : ∀ n ∈ Ordinal.omega0.toZFSet,
      M.HasModelEquinumerous (ZFSet.zfApp Afam n) M.modelOmegaTwo.toZFSet)
    (hSfamFunc : ZFSet.IsFunc (Ordinal.omega0.toZFSet.prod M.modelOmegaTwo.toZFSet)
      (M.powersetIn M.modelOmegaTwo.toZFSet) Sfam)
    (hSfamCnt : ∀ n ∈ Ordinal.omega0.toZFSet, ∀ α ∈ M.modelOmegaTwo.toZFSet,
      M.IsModelCountable (ZFSet.zfApp Sfam (ZFSet.pair n α)))
    (hΔfamFunc : ZFSet.IsFunc Ordinal.omega0.toZFSet
      (M.powersetIn M.modelOmegaTwo.toZFSet) Δfam)
    (hDelta : ∀ n ∈ Ordinal.omega0.toZFSet,
      ∀ α ∈ ZFSet.zfApp Afam n, ∀ β ∈ ZFSet.zfApp Afam n, α ≠ β →
        ZFSet.zfApp Sfam (ZFSet.pair n α) ∩ ZFSet.zfApp Sfam (ZFSet.pair n β) =
          ZFSet.zfApp Δfam n)
    (hInter : ∀ n ∈ Ordinal.omega0.toZFSet, ∀ α ∈ ZFSet.zfApp Afam n,
      ZFSet.sUnion (ZFSet.ran Δfam) ∩ ZFSet.zfApp Sfam (ZFSet.pair n α) =
        ZFSet.zfApp Δfam n) :
    ∃ γFam ∈ M,
      ZFSet.IsFunc M.modelOmegaTwo.toZFSet
        (M.funcSpaceIn Ordinal.omega0.toZFSet M.modelOmegaTwo.toZFSet) γFam ∧
      (∀ ξ ∈ M.modelOmegaTwo.toZFSet, ∀ n ∈ Ordinal.omega0.toZFSet,
        ZFSet.zfApp (ZFSet.zfApp γFam ξ) n ∈ ZFSet.zfApp Afam n) ∧
      (∀ ξ ∈ M.modelOmegaTwo.toZFSet, ∀ n ∈ Ordinal.omega0.toZFSet,
        ∀ η ∈ M.modelOmegaTwo.toZFSet, ∀ m ∈ Ordinal.omega0.toZFSet,
        ZFSet.pair ξ n ≠ ZFSet.pair η m →
        (ZFSet.zfApp Sfam (ZFSet.pair n (ZFSet.zfApp (ZFSet.zfApp γFam ξ) n)) \
            ZFSet.zfApp Δfam n) ∩
          (ZFSet.zfApp Sfam (ZFSet.pair m (ZFSet.zfApp (ZFSet.zfApp γFam η) m)) \
            ZFSet.zfApp Δfam m) = ∅) ∧
      (∀ ξ ∈ M.modelOmegaTwo.toZFSet, ∀ η ∈ M.modelOmegaTwo.toZFSet, ξ ≠ η →
        ZFSet.zfApp γFam ξ ∩ ZFSet.zfApp γFam η = ∅ ∧
        ∀ n ∈ Ordinal.omega0.toZFSet, ∀ m ∈ Ordinal.omega0.toZFSet,
          ZFSet.zfApp (ZFSet.zfApp γFam ξ) n ≠ ZFSet.zfApp (ZFSet.zfApp γFam η) m) := by
  let hZF := hM.isZFModel; let htr := hZF.isTransitiveClass
  let hrud := hZF.isRudimentaryClosed; let hcomp := hZF.satisfiesComprehension
  have hωSpec := hZF.modelOmegaOne_spec
  have hω1Card : M.IsInnerModelCardinal M.modelOmegaOne := hωSpec.2.1
  have hω2Spec := hZF.stInnrModelOrdSucc_spc hω1Card.1
  let Ω0 := Ordinal.omega0.toZFSet
  let Ω1 := M.modelOmegaOne.toZFSet
  let Ω2 := M.modelOmegaTwo.toZFSet
  have hωM : Ω0 ∈ M := hZF.stOmg0_toZFSet_mem
  have hω1M : Ω1 ∈ M := hω1Card.1
  have hω2M : Ω2 ∈ M := hω2Spec.2.1.1
  let PΩ2 := M.powersetIn Ω2
  have hPΩ2M : PΩ2 ∈ M := hZF.powersetIn_mem hω2M
  let D := Ω2.prod Ω0
  have hDM : D ∈ M := hrud.prod_mem hω2M hωM
  let Δall := Ω2 ∩ (ZFSet.ran Δfam).sUnion
  have hΔallM : Δall ∈ M := hrud.inter_mem hω2M (hrud.sUnion_mem (hZF.ran_mem hΔfamM))
  have hΔallEq : Δall = (ZFSet.ran Δfam).sUnion :=
    ZFSet.ext fun x ↦ ⟨fun hx ↦ (ZFSet.mem_inter.mp hx).2, fun hx ↦ by
      obtain ⟨Y, hYR, hxY⟩ := ZFSet.mem_sUnion.mp hx
      obtain ⟨n, hnY⟩ := ZFSet.mem_ran_iff.mp hYR
      exact ZFSet.mem_inter.mpr
        ⟨(mem_powersetIn_iff.mp (ZFSet.pair_mem_prod.mp (hΔfamFunc.1 hnY)).2).1 hxY, hx⟩⟩
  obtain ⟨PS, hPSM, hPSFunc, hPSApp⟩ :=
    sdiff_const_family hZF (hrud.prod_mem hωM hω2M) hω2M hSfamM hΔallM hSfamFunc
  obtain ⟨CPS, _, hCPSFunc, hCPSApp⟩ := curry_func_in_model hZF hωM hω2M hPΩ2M hPSM hPSFunc
  have hPS_eq_sdiff : ∀ n ∈ Ω0, ∀ α ∈ ZFSet.zfApp Afam n,
      ZFSet.zfApp PS (ZFSet.pair n α) =
        ZFSet.zfApp Sfam (ZFSet.pair n α) \ ZFSet.zfApp Δfam n := by
    intro n hn α hα
    have hαΩ2 : α ∈ Ω2 := (mem_powersetIn_iff.mp (zfApp_mem_of_isFunc hAfamFunc hn)).1 hα
    rw [hPSApp _ (ZFSet.pair_mem_prod.mpr ⟨hn, hαΩ2⟩), hΔallEq]
    refine ZFSet.ext fun x ↦ ?_
    simp only [ZFSet.mem_sdiff, ← hInter n hn α hα, ZFSet.mem_inter]
    exact ⟨fun ⟨hxS, hxNot⟩ ↦ ⟨hxS, fun ⟨hxΔ, _⟩ ↦ hxNot hxΔ⟩,
      fun ⟨hxS, hxNot⟩ ↦ ⟨hxS, fun hxΔ ↦ hxNot ⟨hxΔ, hxS⟩⟩⟩
  let swap23 := ((D.prod Ω2).prod (Ω0.prod Ω2)).sep fun r ↦
    ∃ z q η m α u : ZFSet.{u}, r = ZFSet.pair z u ∧ z = ZFSet.pair q α ∧
      q = ZFSet.pair η m ∧ u = ZFSet.pair m α
  have hSwapM : swap23 ∈ M :=
    (StDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        constructor
        · rintro ⟨z, q, η, m, α, u, hr, hz, hq, hu⟩
          have hzM := pair_left_mem htr (hr ▸ (xs 0).2)
          have hqM := pair_left_mem htr (hz ▸ hzM)
          exact ⟨⟨z, hzM⟩, ⟨q, hqM⟩, ⟨η, pair_left_mem htr (hq ▸ hqM)⟩,
            ⟨m, pair_right_mem htr (hq ▸ hqM)⟩, ⟨α, pair_right_mem htr (hz ▸ hzM)⟩,
            ⟨u, pair_right_mem htr (hr ▸ (xs 0).2)⟩, hr, hz, hq, hu⟩
        · rintro ⟨z, q, η, m, α, u, hr, hz, hq, hu⟩
          exact ⟨z.1, q.1, η.1, m.1, α.1, u.1, hr, hz, hq, hu⟩) <|
      StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <|
        ((isDef_isPair htr).relabel (![5, 0, 6] : Fin 3 → Fin 7)).and <|
        ((isDef_isPair htr).relabel (![4, 1, 5] : Fin 3 → Fin 7)).and <|
        ((isDef_isPair htr).relabel (![3, 2, 4] : Fin 3 → Fin 7)).and
        ((isDef_isPair htr).relabel (![2, 1, 0] : Fin 3 → Fin 7))).sep_mem
      htr hcomp (hrud.prod_mem (hrud.prod_mem hDM hω2M) (hrud.prod_mem hωM hω2M))
  have hSwapFunc : ZFSet.IsFunc (D.prod Ω2) (Ω0.prod Ω2) swap23 := by
    refine ⟨ZFSet.sep_subset, fun z hz ↦ ?_⟩
    obtain ⟨q, hqD, α, hαΩ2, rfl⟩ := ZFSet.mem_prod.mp hz
    obtain ⟨η, hηΩ2, m, hmΩ0, rfl⟩ := ZFSet.mem_prod.mp hqD
    refine ⟨ZFSet.pair m α, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr
        ⟨hz, ZFSet.pair_mem_prod.mpr ⟨hmΩ0, hαΩ2⟩⟩, _, _, η, m, α, _, rfl, rfl, rfl, rfl⟩,
      fun u' hu' ↦ ?_⟩
    obtain ⟨_, z', q', η', m', α', u'', hr, hz', hq', hu''⟩ := ZFSet.mem_sep.mp hu'
    obtain ⟨ez, eu⟩ := ZFSet.pair_injective hr
    obtain ⟨eq', eα⟩ := ZFSet.pair_injective (ez.trans hz')
    obtain ⟨_, em⟩ := ZFSet.pair_injective (eq'.trans hq')
    rw [eu, hu'', em, eα]
  let QPet := ZFSet.funcComp (D.prod Ω2) PΩ2 swap23 PS
  have hQPetM : QPet ∈ M := hZF.funcComp_mem (hrud.prod_mem hDM hω2M) (hrud.prod_mem hωM hω2M)
    hPΩ2M hSwapM hPSM hSwapFunc.1
  have hQPetFunc : ZFSet.IsFunc (D.prod Ω2) PΩ2 QPet := ZFSet.isFunc_funcComp hSwapFunc hPSFunc
  have hQPetApp : ∀ η ∈ Ω2, ∀ m ∈ Ω0, ∀ α ∈ Ω2,
      ZFSet.zfApp QPet (ZFSet.pair (ZFSet.pair η m) α) = ZFSet.zfApp PS (ZFSet.pair m α) := by
    intro η hη m hm α hα
    have hz : ZFSet.pair (ZFSet.pair η m) α ∈ D.prod Ω2 :=
      ZFSet.pair_mem_prod.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hη, hm⟩, hα⟩
    obtain ⟨_, _, u, hzu, huY⟩ :=
      ZFSet.pair_mem_funcComp_iff.mp (isFunc_pair_zfApp_mem hQPetFunc hz)
    have hzu0 : ZFSet.pair (ZFSet.pair (ZFSet.pair η m) α) (ZFSet.pair m α) ∈ swap23 :=
      ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hz, ZFSet.pair_mem_prod.mpr ⟨hm, hα⟩⟩,
        _, _, η, m, α, _, rfl, rfl, rfl, rfl⟩
    have huEq : u = ZFSet.pair m α := (hSwapFunc.2 _ hz).unique hzu hzu0
    exact (zfApp_eq_of_isPartialFunc hPSFunc.isPartialFunc (huEq ▸ huY)).symm
  let Rlex := (D.prod D).sep fun r ↦
    ∃ p₁ p₂ η m ξ n : ZFSet.{u}, r = ZFSet.pair p₁ p₂ ∧ p₁ = ZFSet.pair η m ∧
      p₂ = ZFSet.pair ξ n ∧ (η ∈ ξ ∨ (η = ξ ∧ m ∈ n))
  have hRlexM : Rlex ∈ M :=
    (StDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Subtype.ext_iff]
        constructor
        · rintro ⟨p₁, p₂, η, m, ξ, n, hr, hp₁, hp₂, hlex⟩
          have hp₁M := pair_left_mem htr (hr ▸ (xs 0).2)
          have hp₂M := pair_right_mem htr (hr ▸ (xs 0).2)
          exact ⟨⟨p₁, hp₁M⟩, ⟨p₂, hp₂M⟩, ⟨η, pair_left_mem htr (hp₁ ▸ hp₁M)⟩,
            ⟨m, pair_right_mem htr (hp₁ ▸ hp₁M)⟩, ⟨ξ, pair_left_mem htr (hp₂ ▸ hp₂M)⟩,
            ⟨n, pair_right_mem htr (hp₂ ▸ hp₂M)⟩, hr, hp₁, hp₂, hlex⟩
        · rintro ⟨p₁, p₂, η, m, ξ, n, hr, hp₁, hp₂, hlex⟩
          exact ⟨p₁.1, p₂.1, η.1, m.1, ξ.1, n.1, hr, hp₁, hp₂, hlex⟩) <|
      StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <|
        ((isDef_isPair htr).relabel (![5, 4, 6] : Fin 3 → Fin 7)).and <|
        ((isDef_isPair htr).relabel (![3, 2, 5] : Fin 3 → Fin 7)).and <|
        ((isDef_isPair htr).relabel (![1, 0, 4] : Fin 3 → Fin 7)).and <|
        (StDef.of_mem 3 1).or ((StDef.of_eq 3 1).and (StDef.of_mem 2 0))).sep_mem
      htr hcomp (hrud.prod_mem hDM hDM)
  have hRlexIff : ∀ {η m ξ n}, η ∈ Ω2 → m ∈ Ω0 → ξ ∈ Ω2 → n ∈ Ω0 →
      (ZFSet.pair (ZFSet.pair η m) (ZFSet.pair ξ n) ∈ Rlex ↔ η ∈ ξ ∨ (η = ξ ∧ m ∈ n)) := by
    intro η m ξ n hη hm hξ hn
    simp only [Rlex, D, ZFSet.mem_sep, ZFSet.pair_mem_prod]
    refine ⟨fun ⟨_, p₁, p₂, η', m', ξ', n', hr, hp₁, hp₂, hlex⟩ ↦ ?_,
      fun hlex ↦ ⟨⟨⟨hη, hm⟩, ⟨hξ, hn⟩⟩, _, _, η, m, ξ, n, rfl, rfl, rfl, hlex⟩⟩
    obtain ⟨ep₁, ep₂⟩ := ZFSet.pair_injective hr
    obtain ⟨eη, em⟩ := ZFSet.pair_injective (ep₁.trans hp₁)
    obtain ⟨eξ, en⟩ := ZFSet.pair_injective (ep₂.trans hp₂)
    rwa [eη, em, eξ, en]
  have hRlexWf : WellFounded (fun a b : ZFSet.{u} ↦ a ∈ D ∧ b ∈ D ∧ ZFSet.pair a b ∈ Rlex) := by
    classical
    let unpairZ : ZFSet.{u} → ZFSet.{u} × ZFSet.{u} := fun p ↦
      if hp : ∃ a b : ZFSet.{u}, p = ZFSet.pair a b then
        (Classical.choose hp, Classical.choose (Classical.choose_spec hp))
      else (∅, ∅)
    have hunpair : ∀ a b : ZFSet.{u}, unpairZ (ZFSet.pair a b) = (a, b) := fun a b ↦ by
      dsimp only [unpairZ]
      split_ifs with hp
      · obtain ⟨ea, eb⟩ := ZFSet.pair_injective (Classical.choose_spec (Classical.choose_spec hp))
        exact Prod.ext ea.symm eb.symm
      · exact (hp ⟨a, b, rfl⟩).elim
    refine Subrelation.wf (r := InvImage (Prod.Lex (· ∈ ·) (· ∈ ·)) unpairZ)
      (fun {p₁ p₂} ⟨hp₁, hp₂, h12⟩ ↦ ?_)
      ((WellFounded.prod_lex ZFSet.mem_wf ZFSet.mem_wf).onFun)
    obtain ⟨η, hη, m, hm, rfl⟩ := ZFSet.mem_prod.mp hp₁
    obtain ⟨ξ, hξ, n, hn, rfl⟩ := ZFSet.mem_prod.mp hp₂
    change Prod.Lex (· ∈ ·) (· ∈ ·) (unpairZ (ZFSet.pair η m)) (unpairZ (ZFSet.pair ξ n))
    rw [hunpair, hunpair]
    rcases (hRlexIff hη hm hξ hn).mp h12 with h | ⟨rfl, h⟩
    · exact Prod.Lex.left _ _ h
    · exact Prod.Lex.right _ h
  have hRlexTrans : ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D,
      ZFSet.pair a b ∈ Rlex → ZFSet.pair b c ∈ Rlex → ZFSet.pair a c ∈ Rlex := by
    intro a ha b hb c hc hab hbc
    obtain ⟨ξ₁, hξ₁, n₁, hn₁, rfl⟩ := ZFSet.mem_prod.mp ha
    obtain ⟨ξ₂, hξ₂, n₂, hn₂, rfl⟩ := ZFSet.mem_prod.mp hb
    obtain ⟨ξ₃, hξ₃, n₃, hn₃, rfl⟩ := ZFSet.mem_prod.mp hc
    rw [hRlexIff hξ₁ hn₁ hξ₃ hn₃]
    rcases (hRlexIff hξ₁ hn₁ hξ₂ hn₂).mp hab with h1 | ⟨rfl, h1⟩ <;>
    rcases (hRlexIff hξ₂ hn₂ hξ₃ hn₃).mp hbc with h2 | ⟨rfl, h2⟩
    · exact .inl (ord_mem_trans hξ₁ hξ₂ hξ₃ h1 h2)
    · exact .inl h1
    · exact .inl h2
    · exact .inr ⟨rfl, ord_mem_trans hn₁ hn₂ hn₃ h1 h2⟩
  have hRlexTri : ∀ p₁ ∈ D, ∀ p₂ ∈ D,
      p₁ = p₂ ∨ ZFSet.pair p₁ p₂ ∈ Rlex ∨ ZFSet.pair p₂ p₁ ∈ Rlex := by
    intro p₁ hp₁ p₂ hp₂
    obtain ⟨ξ₁, hξ₁, n₁, hn₁, rfl⟩ := ZFSet.mem_prod.mp hp₁
    obtain ⟨ξ₂, hξ₂, n₂, hn₂, rfl⟩ := ZFSet.mem_prod.mp hp₂
    obtain ⟨o₁, _, ho₁⟩ := Ordinal.mem_toZFSet_iff.mp hξ₁
    obtain ⟨o₂, _, ho₂⟩ := Ordinal.mem_toZFSet_iff.mp hξ₂
    obtain ⟨k₁, _, hk₁⟩ := Ordinal.mem_toZFSet_iff.mp hn₁
    obtain ⟨k₂, _, hk₂⟩ := Ordinal.mem_toZFSet_iff.mp hn₂
    rcases lt_trichotomy o₁ o₂ with hlt | rfl | hgt
    · exact .inr (.inl ((hRlexIff hξ₁ hn₁ hξ₂ hn₂).mpr
        (.inl (ho₁ ▸ ho₂ ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt))))
    · have hξEq : ξ₁ = ξ₂ := ho₁.symm.trans ho₂
      rcases lt_trichotomy k₁ k₂ with hlt' | rfl | hgt'
      · exact .inr (.inl ((hRlexIff hξ₁ hn₁ hξ₂ hn₂).mpr
          (.inr ⟨hξEq, hk₁ ▸ hk₂ ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt'⟩)))
      · rw [hξEq, hk₁.symm.trans hk₂]; exact .inl rfl
      · exact .inr (.inr ((hRlexIff hξ₂ hn₂ hξ₁ hn₁).mpr
          (.inr ⟨hξEq.symm, hk₁ ▸ hk₂ ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt'⟩)))
    · exact .inr (.inr ((hRlexIff hξ₂ hn₂ hξ₁ hn₁).mpr
        (.inl (ho₁ ▸ ho₂ ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt))))
  have hRlexIrrefl : ∀ p ∈ D, ZFSet.pair p p ∉ Rlex := fun p hp hpp ↦ by
    obtain ⟨ξ, hξ, n, hn, rfl⟩ := ZFSet.mem_prod.mp hp
    rcases (hRlexIff hξ hn hξ hn).mp hpp with h | ⟨_, h⟩
    · exact ZFSet.mem_irrefl ξ h
    · exact ZFSet.mem_irrefl n h
  let PBase := M.powersetIn (D.prod Ω2)
  have hPBaseM : PBase ∈ M := hZF.powersetIn_mem (hrud.prod_mem hDM hω2M)
  let PG : ZFSet.{u} → ZFSet.{u} → Prop := fun h β ↦
    ∀ ξ n p : ZFSet.{u},
      (ZFSet.IsPartialFunc h ∧ ξ ∈ Ω2 ∧ n ∈ Ω0 ∧ p = ZFSet.pair ξ n ∧
        ∀ q : ZFSet.{u}, q ∈ D →
          ((∃ v : ZFSet.{u}, ZFSet.pair q v ∈ h) ↔ ZFSet.pair q p ∈ Rlex)) →
      (∃ An : ZFSet.{u}, ZFSet.pair n An ∈ Afam ∧ β ∈ An) ∧
      (∀ q v : ZFSet.{u}, ZFSet.pair q v ∈ h → v ∈ β) ∧
      (∀ z Y₁ u Y₂ x : ZFSet.{u},
        z ∈ h → ZFSet.pair z Y₁ ∈ QPet → u = ZFSet.pair n β →
        ZFSet.pair u Y₂ ∈ PS → x ∈ Y₁ → x ∉ Y₂)
  have hPG : M.StDef 2 (fun xs ↦ PG (xs 0).1 (xs 1).1) :=
    StDef.congr (fun xs ↦ by
        simp only [PG, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        constructor
        · intro hH ξ n p ⟨hPF, hξ, hn, hp, hDom⟩
          have hDom' : ∀ q : ZFSet.{u}, q ∈ D →
              ((∃ v : ZFSet.{u}, ZFSet.pair q v ∈ (xs 0).1) ↔ ZFSet.pair q p.1 ∈ Rlex) :=
            fun q hq ↦ ⟨fun ⟨v, hqv⟩ ↦ (hDom ⟨q, htr.mem_of_mem hDM hq⟩ hq).mp
                ⟨⟨v, pair_right_mem htr (htr.mem_of_mem (xs 0).2 hqv)⟩, hqv⟩,
              fun hqp ↦ let ⟨v, hqv⟩ := (hDom ⟨q, htr.mem_of_mem hDM hq⟩ hq).mpr hqp
                ⟨v.1, hqv⟩⟩
          obtain ⟨⟨An, hnAn, hβAn⟩, hSup, hDisj⟩ := hH ξ.1 n.1 p.1 ⟨hPF, hξ, hn, hp, hDom'⟩
          exact ⟨⟨⟨An, pair_right_mem htr (htr.mem_of_mem hAfamM hnAn)⟩, hnAn, hβAn⟩,
            fun q v hqv ↦ hSup q.1 v.1 hqv,
            fun z Y₁ u Y₂ x hzh hzY₁ hu huY₂ hxY₁ ↦
              hDisj z.1 Y₁.1 u.1 Y₂.1 x.1 hzh hzY₁ hu huY₂ hxY₁⟩
        · intro hH ξ n p ⟨hPF, hξ, hn, hp, hDom⟩
          have hξM := htr.mem_of_mem hω2M hξ
          have hnM := htr.mem_of_mem hωM hn
          have hpM : p ∈ M := hp ▸ hrud.pair_mem hξM hnM
          have hDom' : ∀ q : M, q.1 ∈ D →
              ((∃ v : M, ZFSet.pair q.1 v.1 ∈ (xs 0).1) ↔ ZFSet.pair q.1 p ∈ Rlex) :=
            fun q hq ↦ ⟨fun ⟨v, hqv⟩ ↦ (hDom q.1 hq).mp ⟨v.1, hqv⟩,
              fun hqp ↦ let ⟨v, hqv⟩ := (hDom q.1 hq).mpr hqp
                ⟨⟨v, pair_right_mem htr (htr.mem_of_mem (xs 0).2 hqv)⟩, hqv⟩⟩
          obtain ⟨⟨An, hnAn, hβAn⟩, hSup, hDisj⟩ :=
            hH ⟨ξ, hξM⟩ ⟨n, hnM⟩ ⟨p, hpM⟩ ⟨hPF, hξ, hn, hp, hDom'⟩
          refine ⟨⟨An.1, hnAn, hβAn⟩, fun q v hqv ↦ ?_, fun z Y₁ u Y₂ x hzh hzY₁ hu huY₂ hxY₁ ↦ ?_⟩
          · have hm := htr.mem_of_mem (xs 0).2 hqv
            exact hSup ⟨q, pair_left_mem htr hm⟩ ⟨v, pair_right_mem htr hm⟩ hqv
          · have hzM := htr.mem_of_mem (xs 0).2 hzh
            have hY₁M := pair_right_mem htr (htr.mem_of_mem hQPetM hzY₁)
            have huM : u ∈ M := hu ▸ hrud.pair_mem hnM (xs 1).2
            have hY₂M := pair_right_mem htr (htr.mem_of_mem hPSM huY₂)
            exact hDisj ⟨z, hzM⟩ ⟨Y₁, hY₁M⟩ ⟨u, huM⟩ ⟨Y₂, hY₂M⟩
              ⟨x, htr.mem_of_mem hY₁M hxY₁⟩ hzh hzY₁ hu huY₂ hxY₁) <|
      StDef.all <| StDef.all <| StDef.all <|
        ((((isDef_isPartialFunc htr).relabel (![3] : Fin 1 → Fin 5)).and <|
          (StDef.of_mem_const 2 ⟨Ω2, hω2M⟩).and <|
          (StDef.of_mem_const 1 ⟨Ω0, hωM⟩).and <|
          ((isDef_isPair htr).relabel (![2, 1, 0] : Fin 3 → Fin 5)).and <|
          StDef.all ((StDef.of_mem_const 0 ⟨D, hDM⟩).imp <|
            (StDef.ex ((isDef_pairMem htr).relabel (![1, 0, 5] : Fin 3 → Fin 7))).iff
            (stDef_pairMem_const htr ⟨Rlex, hRlexM⟩ 0 1))).imp <|
        (StDef.ex ((stDef_pairMem_const htr ⟨Afam, hAfamM⟩ 2 0).and (StDef.of_mem 5 0))).and <|
        (StDef.all <| StDef.all <|
          ((isDef_pairMem htr).relabel (![1, 0, 5] : Fin 3 → Fin 7)).imp
          (StDef.of_mem 0 6)).and <|
        StDef.all <| StDef.all <| StDef.all <| StDef.all <| StDef.all <|
          (StDef.of_mem 4 8).imp <|
          (stDef_pairMem_const htr ⟨QPet, hQPetM⟩ 4 3).imp <|
          ((isDef_isPair htr).relabel (![6, 9, 2] : Fin 3 → Fin 10)).imp <|
          (stDef_pairMem_const htr ⟨PS, hPSM⟩ 2 1).imp <|
          (StDef.of_mem 0 3).imp ((StDef.of_mem 0 1).not))
  obtain ⟨G, hGM, hGFunc, hGSpec⟩ := exists_least_ord_in_model hZF hω2M hPBaseM hPG fun h hh ↦ by
    by_cases hEx : ∃ ξ n p : ZFSet.{u}, ZFSet.IsPartialFunc h ∧ ξ ∈ Ω2 ∧ n ∈ Ω0 ∧
        p = ZFSet.pair ξ n ∧ ∀ q : ZFSet.{u}, q ∈ D →
          ((∃ v : ZFSet.{u}, ZFSet.pair q v ∈ h) ↔ ZFSet.pair q p ∈ Rlex)
    · obtain ⟨ξ₀, n₀, p₀, hPF, hξ₀, hn₀, hp₀Eq, hDom₀⟩ := hEx
      obtain ⟨hhSub, hhM⟩ := mem_powersetIn_iff.mp hh
      have hDomM : h.dom ∈ M := hZF.stDmMem hhM
      have hRanM : h.ran ∈ M := hZF.ran_mem hhM
      have hDomSubD : h.dom ⊆ D := fun q hq ↦ by
        obtain ⟨v, hqv⟩ := ZFSet.mem_dom_iff.mp hq
        exact (ZFSet.pair_mem_prod.mp (hhSub hqv)).1
      have hRanSubΩ2 : h.ran ⊆ Ω2 := fun v hv ↦ by
        obtain ⟨q, hqv⟩ := ZFSet.mem_ran_iff.mp hv
        exact (ZFSet.pair_mem_prod.mp (hhSub hqv)).2
      obtain ⟨ξ₀o, hξ₀oLt, hξ₀Eq⟩ := Ordinal.mem_toZFSet_iff.mp hξ₀
      have hξ1Lt : ξ₀o + 1 < M.modelOmegaTwo := succ_lt_modelOmegaTwo hZF hξ₀oLt
      have hξ1M : (ξ₀o + 1).toZFSet ∈ M :=
        htr.mem_of_mem hω2M (Ordinal.toZFSet_mem_toZFSet_iff.mpr hξ1Lt)
      have hDomSubBox : h.dom ⊆ (ξ₀o + 1).toZFSet.prod Ω0 := fun q hq ↦ by
        obtain ⟨η, hη, m, hm, rfl⟩ := ZFSet.mem_prod.mp (hDomSubD hq)
        have hlt := (hRlexIff hη hm hξ₀ hn₀).mp (hp₀Eq ▸ (hDom₀ _ (hDomSubD hq)).mp
          (ZFSet.mem_dom_iff.mp hq))
        obtain ⟨ηo, _, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hη
        have hle : ηo ≤ ξ₀o := by
          rcases hlt with h1 | ⟨hEq, _⟩
          · exact (Ordinal.toZFSet_mem_toZFSet_iff.mp (hξ₀Eq ▸ h1)).le
          · refine not_lt.mp fun hgt ↦ ?_
            have hgt' : ξ₀ ∈ ηo.toZFSet := hξ₀Eq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt
            exact ZFSet.mem_irrefl ξ₀ (hEq ▸ hgt')
        exact ZFSet.pair_mem_prod.mpr
          ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr (Order.lt_add_one_iff.mpr hle), hm⟩
      obtain ⟨ι₁, hι₁M, hι₁⟩ := hZF.stExst_isZFInjection_of_lt_innerModelOrdSucc hω1M hξ1Lt
      have hCardω1Eq := hM.modelCard_toZFSet_of_isInnerModelCardinal hω1Card
      have hBoxCard : M.modelCard ((ξ₀o + 1).toZFSet.prod Ω0) ≤ M.modelOmegaOne :=
        hM.modelCard_prod_le hξ1M hωM hωSpec.1.le hω1Card
          (((hM.modelCard_le_iff_exists_injection hξ1M hω1M).mpr ⟨ι₁, hι₁M, hι₁⟩).trans_eq
            hCardω1Eq)
          ((hM.modelCard_toZFSet_of_isInnerModelCardinal hM.isInnerModelCardinal_omega0).trans_le
            hωSpec.1.le)
      have hDomCard : M.modelCard h.dom ≤ M.modelOmegaOne :=
        (hM.modelCard_le_of_subset hDomM (hrud.prod_mem hξ1M hωM) hDomSubBox).trans hBoxCard
      have hDomInj : ∃ ιD ∈ M, ZFSet.IsZFInjection h.dom Ω1 ιD :=
        (hM.modelCard_le_iff_exists_injection hDomM hω1M).mp (hDomCard.trans_eq hCardω1Eq.symm)
      have hRanInj := ran_inj_omegaOne_of_dom_inj_omegaOne hM hhM hPF hDomInj
      obtain ⟨δ₁, hδ₁Ω2, hδ₁Sub⟩ := bounded_omegaTwo_of_inj_omegaOne hM hRanM hRanSubΩ2 hRanInj
      have hRanCard : M.modelCard h.ran ≤ M.modelOmegaOne :=
        ((hM.modelCard_le_iff_exists_injection hRanM hω1M).mpr hRanInj).trans_eq hCardω1Eq
      have hhSubDR : h ⊆ h.dom.prod h.ran := fun z hz ↦ by
        obtain ⟨q, v, rfl⟩ := hPF.1 z hz
        exact ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_dom_iff.mpr ⟨v, hz⟩,
          ZFSet.mem_ran_iff.mpr ⟨q, hz⟩⟩
      have hhCard : M.modelCard h ≤ M.modelOmegaOne :=
        (hM.modelCard_le_of_subset hhM (hrud.prod_mem hDomM hRanM) hhSubDR).trans
          (hM.modelCard_prod_le hDomM hRanM hωSpec.1.le hω1Card hDomCard hRanCard)
      have hhInj : ∃ ιh ∈ M, ZFSet.IsZFInjection h Ω1 ιh :=
        (hM.modelCard_le_iff_exists_injection hhM hω1M).mp (hhCard.trans_eq hCardω1Eq.symm)
      let QRes := ZFSet.funcRestrict QPet h
      have hQResM : QRes ∈ M := hZF.funcRestrict_mem hQPetM hhM
      have hQResFunc : ZFSet.IsFunc h PΩ2 QRes := hQPetFunc.restrict hhSub
      have hQResCnt : ∀ z ∈ h, M.IsModelCountable (ZFSet.zfApp QRes z) := by
        intro z hzh
        obtain ⟨q, hqD, α, hαΩ2, rfl⟩ := ZFSet.mem_prod.mp (hhSub hzh)
        obtain ⟨η, hηΩ2, m, hmΩ0, rfl⟩ := ZFSet.mem_prod.mp hqD
        have hmem := (ZFSet.pair_mem_funcRestrict_iff.mp (isFunc_pair_zfApp_mem hQResFunc hzh)).1
        rw [(zfApp_eq_of_isPartialFunc hQPetFunc.isPartialFunc hmem).symm,
          hQPetApp η hηΩ2 m hmΩ0 α hαΩ2, hPSApp _ (ZFSet.pair_mem_prod.mpr ⟨hmΩ0, hαΩ2⟩)]
        have hSmM := (mem_powersetIn_iff.mp
          (zfApp_mem_of_isFunc hSfamFunc (ZFSet.pair_mem_prod.mpr ⟨hmΩ0, hαΩ2⟩))).2
        exact hZF.isModelCountable_mono (hrud.sdiff_mem hSmM hΔallM)
          (fun _ hx ↦ (ZFSet.mem_sdiff.mp hx).1) (hSfamCnt m hmΩ0 α hαΩ2)
      obtain ⟨hUM, _, hUInj⟩ :=
        sUnion_ran_countable_inj_omegaOne hM hhM hQResM hhInj hQResFunc hQResCnt
      let U := QRes.ran.sUnion
      let An := ZFSet.zfApp Afam n₀
      obtain ⟨hAnSub, hAnM⟩ := mem_powersetIn_iff.mp (zfApp_mem_of_isFunc hAfamFunc hn₀)
      obtain ⟨hCPSnM, hCPSnFunc⟩ := mem_funcSpaceIn_iff.mp (zfApp_mem_of_isFunc hCPSFunc hn₀)
      let PSn := ZFSet.funcRestrict (ZFSet.zfApp CPS n₀) An
      have hPSnM : PSn ∈ M := hZF.funcRestrict_mem hCPSnM hAnM
      have hPSnFunc : ZFSet.IsFunc An PΩ2 PSn := hCPSnFunc.restrict hAnSub
      have hPSnApp : ∀ α ∈ An, ZFSet.zfApp PSn α = ZFSet.zfApp PS (ZFSet.pair n₀ α) :=
        fun α hαAn ↦ by
          have hm := (ZFSet.pair_mem_funcRestrict_iff.mp (isFunc_pair_zfApp_mem hPSnFunc hαAn)).1
          exact (zfApp_eq_of_isPartialFunc hCPSnFunc.isPartialFunc hm).symm.trans
            (hCPSApp n₀ hn₀ α (hAnSub hαAn))
      have hPSnDisj : ∀ α₁ ∈ An, ∀ α₂ ∈ An, α₁ ≠ α₂ →
          ZFSet.zfApp PSn α₁ ∩ ZFSet.zfApp PSn α₂ = ∅ := by
        intro α₁ h1 α₂ h2 hne
        rw [hPSnApp α₁ h1, hPSnApp α₂ h2, hPS_eq_sdiff n₀ hn₀ α₁ h1, hPS_eq_sdiff n₀ hn₀ α₂ h2]
        refine ZFSet.ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ (ZFSet.notMem_empty x hx).elim⟩
        obtain ⟨hx1, hx2⟩ := ZFSet.mem_inter.mp hx
        obtain ⟨hxS1, hxNot⟩ := ZFSet.mem_sdiff.mp hx1
        exact (hxNot (hDelta n₀ hn₀ α₁ h1 α₂ h2 hne ▸
          ZFSet.mem_inter.mpr ⟨hxS1, (ZFSet.mem_sdiff.mp hx2).1⟩)).elim
      obtain ⟨hBadM, hBadInj⟩ := bad_hitting_inj_omegaOne hM hAnM hPSnM hUM hPSnFunc hPSnDisj hUInj
      obtain ⟨β, hβDiff, hδ₁β⟩ := unbounded_sdiff_of_inj_omegaOne hM hAnM hBadM hAnSub
        (unbounded_of_hasModelEquinumerous_omegaTwo hM hAnM hAnSub (hAfamCard n₀ hn₀))
        hBadInj δ₁ hδ₁Ω2
      obtain ⟨hβAn, hβNotBad⟩ := ZFSet.mem_sdiff.mp hβDiff
      have hβΩ2 : β ∈ Ω2 := hAnSub hβAn
      refine ⟨β, hβΩ2, fun ξ n p ⟨_, hξ, hn, hpEq, hDom⟩ ↦ ?_⟩
      have hpD : p ∈ D := hpEq ▸ ZFSet.pair_mem_prod.mpr ⟨hξ, hn⟩
      have hp₀D : p₀ ∈ D := hp₀Eq ▸ ZFSet.pair_mem_prod.mpr ⟨hξ₀, hn₀⟩
      have hpEq₀ : p = p₀ := by
        rcases hRlexTri p hpD p₀ hp₀D with hEq | h12 | h21
        · exact hEq
        · exact (hRlexIrrefl p hpD ((hDom p hpD).mp ((hDom₀ p hpD).mpr h12))).elim
        · exact (hRlexIrrefl p₀ hp₀D ((hDom₀ p₀ hp₀D).mp ((hDom p₀ hp₀D).mpr h21))).elim
      obtain ⟨eξ, en⟩ := ZFSet.pair_injective (hpEq.symm.trans (hpEq₀.trans hp₀Eq))
      subst eξ en
      refine ⟨⟨An, isFunc_pair_zfApp_mem hAfamFunc hn, hβAn⟩, fun q v hqv ↦ ?_,
        fun z Y₁ u Y₂ x hzh hzY₁ huEq huY₂ hxY₁ hxY₂ ↦ ?_⟩
      · exact ord_mem_trans (hRanSubΩ2 (ZFSet.mem_ran_iff.mpr ⟨q, hqv⟩)) hδ₁Ω2 hβΩ2
          (hδ₁Sub (ZFSet.mem_ran_iff.mpr ⟨q, hqv⟩)) hδ₁β
      · have hxU : x ∈ U := ZFSet.mem_sUnion.mpr
          ⟨Y₁, ZFSet.mem_ran_iff.mpr ⟨z, ZFSet.pair_mem_funcRestrict_iff.mpr ⟨hzY₁, hzh⟩⟩, hxY₁⟩
        have hY₂Eq : Y₂ = ZFSet.zfApp PSn β := by
          rw [hPSnApp β hβAn, ← huEq]
          exact (zfApp_eq_of_isPartialFunc hPSFunc.isPartialFunc huY₂).symm
        refine hβNotBad (ZFSet.mem_sep.mpr ⟨hβAn, fun hEmp ↦ ?_⟩)
        have hm : x ∈ ZFSet.zfApp PSn β ∩ U := ZFSet.mem_inter.mpr ⟨hY₂Eq ▸ hxY₂, hxU⟩
        rw [hEmp] at hm; exact ZFSet.notMem_empty x hm
    · exact ⟨∅, Ordinal.toZFSet_zero ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr
        (Ordinal.omega0_pos.trans (hωSpec.1.trans hω2Spec.1)),
        fun ξ n p hc ↦ (hEx ⟨ξ, n, p, hc⟩).elim⟩
  obtain ⟨F, hFM, hFFunc, hFRec⟩ :=
    exists_transfinite_rec_in_model hZF hDM hRlexM hω2M hGM hRlexWf hRlexTrans hGFunc
  have hFStep : ∀ ξ ∈ Ω2, ∀ n ∈ Ω0,
      ZFSet.zfApp F (ZFSet.pair ξ n) ∈ ZFSet.zfApp Afam n ∧
      ∀ η ∈ Ω2, ∀ m ∈ Ω0, ZFSet.pair (ZFSet.pair η m) (ZFSet.pair ξ n) ∈ Rlex →
        ZFSet.zfApp F (ZFSet.pair η m) ∈ ZFSet.zfApp F (ZFSet.pair ξ n) ∧
        ZFSet.zfApp PS (ZFSet.pair m (ZFSet.zfApp F (ZFSet.pair η m))) ∩
          ZFSet.zfApp PS (ZFSet.pair n (ZFSet.zfApp F (ZFSet.pair ξ n))) = ∅ := by
    intro ξ hξ n hn
    let p := ZFSet.pair ξ n
    have hpD : p ∈ D := ZFSet.pair_mem_prod.mpr ⟨hξ, hn⟩
    let Ip := D.sep fun q ↦ ZFSet.pair q p ∈ Rlex
    have hIpM : Ip ∈ M :=
      (StDef.congr (fun xs ↦ by simp only [Matrix.cons_val_zero]; rfl)
        ((stDef_pairMem_const htr ⟨Rlex, hRlexM⟩ 1 0).fix ⟨p, htr.mem_of_mem hDM hpD⟩)).sep_mem
        htr hcomp hDM
    let h := ZFSet.funcRestrict F Ip
    have hhP : h ∈ PBase := mem_powersetIn_iff.mpr
      ⟨fun z hz ↦ hFFunc.1 (ZFSet.sep_subset hz), hZF.funcRestrict_mem hFM hIpM⟩
    have hSpec := (hGSpec h hhP).1 ξ n p ⟨hFFunc.isPartialFunc.restrict, hξ, hn, rfl, fun q hqD ↦
      ⟨fun ⟨v, hqv⟩ ↦ (ZFSet.mem_sep.mp (ZFSet.pair_mem_funcRestrict_iff.mp hqv).2).2,
       fun hqp ↦ ⟨ZFSet.zfApp F q, ZFSet.pair_mem_funcRestrict_iff.mpr
         ⟨isFunc_pair_zfApp_mem hFFunc hqD, ZFSet.mem_sep.mpr ⟨hqD, hqp⟩⟩⟩⟩⟩
    rw [← hFRec p hpD] at hSpec
    obtain ⟨⟨An, hnAn, hβAn⟩, hSup, hDisj⟩ := hSpec
    rw [← zfApp_eq_of_isPartialFunc hAfamFunc.isPartialFunc hnAn] at hβAn
    refine ⟨hβAn, fun η hη m hm hlt ↦ ?_⟩
    have hqD : ZFSet.pair η m ∈ D := ZFSet.pair_mem_prod.mpr ⟨hη, hm⟩
    have hqv : ZFSet.pair (ZFSet.pair η m) (ZFSet.zfApp F (ZFSet.pair η m)) ∈ h :=
      ZFSet.pair_mem_funcRestrict_iff.mpr
        ⟨isFunc_pair_zfApp_mem hFFunc hqD, ZFSet.mem_sep.mpr ⟨hqD, hlt⟩⟩
    refine ⟨hSup _ _ hqv, ZFSet.ext fun x ↦
      ⟨fun hx ↦ ?_, fun hx ↦ (ZFSet.notMem_empty x hx).elim⟩⟩
    obtain ⟨hx1, hx2⟩ := ZFSet.mem_inter.mp hx
    have hαΩ2 := zfApp_mem_of_isFunc hFFunc hqD
    have hβΩ2 := zfApp_mem_of_isFunc hFFunc hpD
    have hzD : ZFSet.pair (ZFSet.pair η m) (ZFSet.zfApp F (ZFSet.pair η m)) ∈ D.prod Ω2 :=
      ZFSet.pair_mem_prod.mpr ⟨hqD, hαΩ2⟩
    have hzQ := isFunc_pair_zfApp_mem hQPetFunc hzD
    rw [hQPetApp η hη m hm _ hαΩ2] at hzQ
    exact (hDisj _ _ _ _ x hqv hzQ rfl
      (isFunc_pair_zfApp_mem hPSFunc (ZFSet.pair_mem_prod.mpr ⟨hn, hβΩ2⟩)) hx1 hx2).elim
  obtain ⟨γFam, hγFamM, hγFamFunc, hγApp⟩ := curry_func_in_model hZF hω2M hωM hω2M hFM hFFunc
  have hFNe : ∀ ξ ∈ Ω2, ∀ n ∈ Ω0, ∀ η ∈ Ω2, ∀ m ∈ Ω0,
      ZFSet.pair ξ n ≠ ZFSet.pair η m →
        ZFSet.zfApp F (ZFSet.pair ξ n) ≠ ZFSet.zfApp F (ZFSet.pair η m) := by
    intro ξ hξ n hn η hη m hm hne hEq
    rcases hRlexTri _ (ZFSet.pair_mem_prod.mpr ⟨hξ, hn⟩) _ (ZFSet.pair_mem_prod.mpr ⟨hη, hm⟩) with
      hEqP | h12 | h21
    · exact hne hEqP
    · have hm' := ((hFStep η hη m hm).2 ξ hξ n hn h12).1
      rw [hEq] at hm'; exact ZFSet.mem_irrefl _ hm'
    · have hm' := ((hFStep ξ hξ n hn).2 η hη m hm h21).1
      rw [hEq] at hm'; exact ZFSet.mem_irrefl _ hm'
  refine ⟨γFam, hγFamM, hγFamFunc,
    fun ξ hξ n hn ↦ by rw [hγApp ξ hξ n hn]; exact (hFStep ξ hξ n hn).1,
    fun ξ hξ n hn η hη m hm hne ↦ ?_,
    fun ξ hξ η hη hne ↦ ⟨?_, fun n hn m hm ↦ ?_⟩⟩
  · rw [hγApp ξ hξ n hn, hγApp η hη m hm, ← hPS_eq_sdiff n hn _ (hFStep ξ hξ n hn).1,
      ← hPS_eq_sdiff m hm _ (hFStep η hη m hm).1]
    rcases hRlexTri _ (ZFSet.pair_mem_prod.mpr ⟨hξ, hn⟩) _ (ZFSet.pair_mem_prod.mpr ⟨hη, hm⟩) with
      hEqP | h12 | h21
    · exact (hne hEqP).elim
    · exact ((hFStep η hη m hm).2 ξ hξ n hn h12).2
    · have hComm : ZFSet.zfApp PS (ZFSet.pair n (ZFSet.zfApp F (ZFSet.pair ξ n))) ∩
          ZFSet.zfApp PS (ZFSet.pair m (ZFSet.zfApp F (ZFSet.pair η m))) =
          ZFSet.zfApp PS (ZFSet.pair m (ZFSet.zfApp F (ZFSet.pair η m))) ∩
          ZFSet.zfApp PS (ZFSet.pair n (ZFSet.zfApp F (ZFSet.pair ξ n))) := by
        ext x; simp only [ZFSet.mem_inter, and_comm]
      rw [hComm]
      exact ((hFStep ξ hξ n hn).2 η hη m hm h21).2
  · refine ZFSet.ext fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ (ZFSet.notMem_empty z hz).elim⟩
    obtain ⟨hz1, hz2⟩ := ZFSet.mem_inter.mp hz
    have hgξ := (mem_funcSpaceIn_iff.mp (zfApp_mem_of_isFunc hγFamFunc hξ)).2
    have hgη := (mem_funcSpaceIn_iff.mp (zfApp_mem_of_isFunc hγFamFunc hη)).2
    obtain ⟨n, hn, β, _, rfl⟩ := ZFSet.mem_prod.mp (hgξ.1 hz1)
    have hEq1 := (zfApp_eq_of_isPartialFunc hgξ.isPartialFunc hz1).symm.trans (hγApp ξ hξ n hn)
    have hEq2 := (zfApp_eq_of_isPartialFunc hgη.isPartialFunc hz2).symm.trans (hγApp η hη n hn)
    exact (hFNe ξ hξ n hn η hη n hn
      (fun hp ↦ hne (ZFSet.pair_injective hp).1) (hEq1.symm.trans hEq2)).elim
  · rw [hγApp ξ hξ n hn, hγApp η hη m hm]
    exact hFNe ξ hξ n hn η hη m hm fun hp ↦ hne (ZFSet.pair_injective hp).1


end InternalSetCombinatorics

end Papers.arxiv_2412_11191

end
