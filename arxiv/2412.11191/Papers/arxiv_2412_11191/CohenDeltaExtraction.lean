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

public import Papers.arxiv_2412_11191.CohenNiceCurrying

/-!
# Delta-System Involution Sequences and Cross-Disjoint Generic Function Names

This module extracts internal $\Delta$-system involution families, pairwise petal-disjoint
sequences in $(\omega_2^M)^\omega$, and cross-disjoint curried generic function names
`hDot_ξ, hDot_η` for Proposition `\label{non-compact}` of Damian Głodkowski and Piotr Koszmider,
*Products of C*-algebras that do not embed into the Calkin algebra* (`arXiv:2412.11191`),
under standard Lean axioms:

- `stDef_isModelCountable`: internal definability of `M.IsModelCountable` in `M`.
- `exists_delta_involution_seqs`: internal $\Delta$-system thinning, involution families
  `Afam`, and petal-disjoint sequence family `γFam`.
- `exists_hDot_and_crossDisjoint_pair`: curried generic function names `hDot_ξ, hDot_η` with
  cross-disjoint supports `R_ξ, R_η` via `exists_disjoint_cross_in_model`.
-/

public section

open FirstOrder FirstOrder.Language Set ZFClass
open scoped Cardinal Ordinal

namespace Papers.arxiv_2412_11191

section DeltaAndCrossExtraction

universe u

/-- Internal definability of `M.IsModelCountable` inside a transitive `ZF`-model `M`. -/
theorem stDef_isModelCountable {M : ZFClass.{u}} (hZF : M.IsZFModel) :
    M.StDef 1 (fun xs ↦ M.IsModelCountable (xs 0).1) := by
  let htr := hZF.isTransitiveClass
  have hωM := hZF.stOmg0_toZFSet_mem
  exact StDef.congr (fun xs ↦ by
      simp only [isModelCountable_iff, (xs 0).2, true_and, Function.comp_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨fun ⟨f, hfM, hf⟩ ↦ ⟨⟨f, hfM⟩, hf⟩, fun ⟨f, hf⟩ ↦ ⟨f.1, f.2, hf⟩⟩) <|
    StDef.ex (((isDef_isInj htr).relabel (![2, 0, 1] : Fin 3 → Fin 3)).fix ⟨_, hωM⟩)

/-- Extracts thinned $\Delta$-system involution families `(Afam, Δfam)` and petal-disjoint
sequence family `γFam` inside `M` for `vDotFam` with countable supports `Sfam`. -/
theorem exists_delta_involution_seqs {M : ZFClass.{u}} (hM : M.IsZFCModel)
    (hCH : M.HasModelContinuumEq M.modelOmegaOne) (hΩ₂M : M.modelOmegaTwo.toZFSet ∈ M)
    {Sfam vDotAll : ZFSet.{u}} (hSfamM : Sfam ∈ M) (hvDotAllM : vDotAll ∈ M)
    (hSfamFunc : ZFSet.IsFunc (Ordinal.omega0.toZFSet.prod M.modelOmegaTwo.toZFSet)
      (M.powersetIn M.modelOmegaTwo.toZFSet) Sfam)
    (hSfamCnt : ∀ n ∈ Ordinal.omega0.toZFSet, ∀ α ∈ M.modelOmegaTwo.toZFSet,
      M.IsModelCountable (ZFSet.zfApp Sfam (ZFSet.pair n α)))
    (hvDotAllFunc : ZFSet.IsFunc
      ((Ordinal.omega0.toZFSet.prod M.modelOmegaTwo.toZFSet).prod Ordinal.omega0.toZFSet)
      (M.powersetIn ((checkNameOmegaSet.{u}).prod (cohenPSet M))) vDotAll)
    (hvDotAllSupp : ∀ n ∈ Ordinal.omega0.toZFSet, ∀ α ∈ M.modelOmegaTwo.toZFSet,
      ∀ l ∈ Ordinal.omega0.toZFSet,
        HasSupport {x : OmegaTwoIdx M | x.1 ∈ ZFSet.zfApp Sfam (ZFSet.pair n α)}
          (ZFSet.zfApp vDotAll (ZFSet.pair (ZFSet.pair n α) l)))
    (vDotFam : ℕ → ZFSet.{u})
    (hvDotFam_app : ∀ (n : ℕ) (α : OmegaTwoIdx M) (l : ℕ),
      ZFSet.zfApp (vDotFam n) (ZFSet.pair α.1 (l : Ordinal.{u}).toZFSet) =
        ZFSet.zfApp vDotAll (ZFSet.pair (ZFSet.pair (n : Ordinal.{u}).toZFSet α.1)
          (l : Ordinal.{u}).toZFSet)) :
    ∃ Afam ∈ M, ∃ Δfam ∈ M, ∃ γFam ∈ M,
      ZFSet.IsFunc Ordinal.omega0.toZFSet (M.powersetIn M.modelOmegaTwo.toZFSet) Afam ∧
      ZFSet.IsFunc Ordinal.omega0.toZFSet (M.powersetIn M.modelOmegaTwo.toZFSet) Δfam ∧
      ZFSet.IsFunc M.modelOmegaTwo.toZFSet
        (M.funcSpaceIn Ordinal.omega0.toZFSet M.modelOmegaTwo.toZFSet) γFam ∧
      (∀ n ∈ Ordinal.omega0.toZFSet,
        ∀ α ∈ ZFSet.zfApp Afam n, ∀ β ∈ ZFSet.zfApp Afam n, α ≠ β →
          ZFSet.zfApp Sfam (ZFSet.pair n α) ∩ ZFSet.zfApp Sfam (ZFSet.pair n β) =
            ZFSet.zfApp Δfam n) ∧
      (∀ (n : ℕ) (α β : OmegaTwoIdx M),
        α.1 ∈ ZFSet.zfApp Afam (n : Ordinal.{u}).toZFSet →
        β.1 ∈ ZFSet.zfApp Afam (n : Ordinal.{u}).toZFSet →
        α ≠ β →
        Nonempty (MatchingInvolution M
          (ZFSet.zfApp Sfam (ZFSet.pair (n : Ordinal.{u}).toZFSet α.1))
          (ZFSet.zfApp Sfam (ZFSet.pair (n : Ordinal.{u}).toZFSet β.1))
          (ZFSet.zfApp Δfam (n : Ordinal.{u}).toZFSet) (vDotFam n) α.1 β.1)) ∧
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
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass
  let hrud := hzf.isRudimentaryClosed; let hcomp := hzf.satisfiesComprehension
  have hωM := hzf.stOmg0_toZFSet_mem
  let Ω0 := Ordinal.omega0.toZFSet; let Ω2 := M.modelOmegaTwo.toZFSet
  let PΩ2 := M.powersetIn Ω2
  have hPΩ2M : PΩ2 ∈ M := hzf.powersetIn_mem hΩ₂M
  let PPair := PΩ2.prod PΩ2
  have hPPairM : PPair ∈ M := hrud.prod_mem hPΩ2M hPΩ2M
  let hEquivDef := stDef_hasModelEquinumerous_omegaTwo hzf hΩ₂M
  let hCntDef := stDef_isModelCountable hzf
  let hSfamAppDef := stDef_pairPairMem_const hzf ⟨Sfam, hSfamM⟩
  let RΔ := (Ω0.prod PPair).sep fun r ↦ ∃ n p A₀ Δ : M,
    n.1 ∈ Ω0 ∧ r = ZFSet.pair n.1 p.1 ∧ p.1 = ZFSet.pair A₀.1 Δ.1 ∧
    A₀.1 ∈ PΩ2 ∧ Δ.1 ∈ PΩ2 ∧ M.HasModelEquinumerous A₀.1 Ω2 ∧ M.IsModelCountable Δ.1 ∧
    ∀ α β : M, α.1 ∈ A₀.1 → β.1 ∈ A₀.1 → α.1 ≠ β.1 →
      ∀ z : M, (∃ Sα : M, ZFSet.pair (ZFSet.pair n.1 α.1) Sα.1 ∈ Sfam ∧ z.1 ∈ Sα.1) ∧
          (∃ Sβ : M, ZFSet.pair (ZFSet.pair n.1 β.1) Sβ.1 ∈ Sfam ∧ z.1 ∈ Sβ.1) ↔
        z.1 ∈ Δ.1
  have hRΔM : RΔ ∈ M :=
    (StDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Ne.eq_def, Subtype.ext_iff]; rfl) <|
      StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <|
        (StDef.of_mem_const 3 ⟨Ω0, hωM⟩).and <|
        ((isDef_isPair htr).relabel (![3, 2, 4] : Fin 3 → Fin 5)).and <|
        ((isDef_isPair htr).relabel (![1, 0, 2] : Fin 3 → Fin 5)).and <|
        (StDef.of_mem_const 1 ⟨PΩ2, hPΩ2M⟩).and <|
        (StDef.of_mem_const 0 ⟨PΩ2, hPΩ2M⟩).and <|
        (hEquivDef.relabel (![1] : Fin 1 → Fin 5)).and <|
        (hCntDef.relabel (![0] : Fin 1 → Fin 5)).and <|
        StDef.all <| StDef.all <|
          (StDef.of_mem 1 3).imp <| (StDef.of_mem 0 3).imp <| (StDef.of_eq 1 0).not.imp <|
          StDef.all <|
            ((StDef.ex ((hSfamAppDef.relabel (![7, 3, 0] : Fin 3 → Fin 9)).and
                (StDef.of_mem 1 0))).and
              (StDef.ex ((hSfamAppDef.relabel (![7, 2, 0] : Fin 3 → Fin 9)).and
                (StDef.of_mem 1 0)))).iff
            (StDef.of_mem 0 3)).sep_mem htr hcomp (hrud.prod_mem hωM hPPairM)
  have hRΔTot : ∀ n ∈ Ω0, ∃ p ∈ PPair, ZFSet.pair n p ∈ RΔ := by
    intro n hn
    have hnM := htr.mem_of_mem hωM hn
    obtain ⟨Sn, hSnM, hSnFunc, hSnApp⟩ :=
      build_slice_func hzf hωM hPΩ2M hSfamM hSfamFunc hn hΩ₂M Subset.rfl
    have hΩ₂Card : M.HasModelEquinumerous Ω2 Ω2 :=
      ⟨hΩ₂M, hΩ₂M, ZFSet.funcId Ω2, hzf.funcId_mem hΩ₂M, ZFSet.isZFBijection_funcId Ω2⟩
    obtain ⟨A₀, hA₀M, Δ, hΔM, hA₀Sub, hA₀Card, hΔSub, hΔCnt, hDelta⟩ :=
      exists_deltaSystem_omegaTwo_in_model hM hCH hΩ₂M Subset.rfl hΩ₂Card hSnM hSnFunc
        fun α hα ↦ by rw [hSnApp α hα]; exact hSfamCnt n hn α hα
    have hA₀P : A₀ ∈ PΩ2 := mem_powersetIn_iff.mpr ⟨hA₀Sub, hA₀M⟩
    have hΔP : Δ ∈ PΩ2 := mem_powersetIn_iff.mpr ⟨hΔSub, hΔM⟩
    refine ⟨ZFSet.pair A₀ Δ, ZFSet.pair_mem_prod.mpr ⟨hA₀P, hΔP⟩, ZFSet.mem_sep.mpr
      ⟨ZFSet.pair_mem_prod.mpr ⟨hn, ZFSet.pair_mem_prod.mpr ⟨hA₀P, hΔP⟩⟩,
       ⟨n, hnM⟩, ⟨ZFSet.pair A₀ Δ, hrud.pair_mem hA₀M hΔM⟩, ⟨A₀, hA₀M⟩, ⟨Δ, hΔM⟩,
       hn, rfl, rfl, hA₀P, hΔP, hA₀Card, hΔCnt, fun α β hα hβ hne z ↦ ?_⟩⟩
    have hαΩ := hA₀Sub hα; have hβΩ := hA₀Sub hβ
    have hSαM := (mem_powersetIn_iff.mp (zfApp_mem_of_isFunc hSfamFunc
      (ZFSet.pair_mem_prod.mpr ⟨hn, hαΩ⟩))).2
    have hSβM := (mem_powersetIn_iff.mp (zfApp_mem_of_isFunc hSfamFunc
      (ZFSet.pair_mem_prod.mpr ⟨hn, hβΩ⟩))).2
    have hD : ZFSet.zfApp Sfam (ZFSet.pair n α.1) ∩
        ZFSet.zfApp Sfam (ZFSet.pair n β.1) = Δ := by
      rw [← hSnApp α.1 hαΩ, ← hSnApp β.1 hβΩ]
      exact hDelta α.1 hα β.1 hβ hne
    have hIff : (z.1 ∈ ZFSet.zfApp Sfam (ZFSet.pair n α.1) ∧
        z.1 ∈ ZFSet.zfApp Sfam (ZFSet.pair n β.1)) ↔ z.1 ∈ Δ := by
      rw [← hD, ZFSet.mem_inter]
    refine Iff.trans ?_ hIff
    constructor
    · rintro ⟨⟨Sα, hSα, hz1⟩, ⟨Sβ, hSβ, hz2⟩⟩
      exact ⟨(zfApp_eq_of_isPartialFunc hSfamFunc.isPartialFunc hSα).symm ▸ hz1,
        (zfApp_eq_of_isPartialFunc hSfamFunc.isPartialFunc hSβ).symm ▸ hz2⟩
    · rintro ⟨hz1, hz2⟩
      exact ⟨⟨⟨_, hSαM⟩, isFunc_pair_zfApp_mem hSfamFunc (ZFSet.pair_mem_prod.mpr ⟨hn, hαΩ⟩), hz1⟩,
        ⟨⟨_, hSβM⟩, isFunc_pair_zfApp_mem hSfamFunc (ZFSet.pair_mem_prod.mpr ⟨hn, hβΩ⟩), hz2⟩⟩
  obtain ⟨pairΔ, hpairΔM, hpairΔFunc, hpairΔR⟩ := hM.exists_choice_func hωM hPPairM hRΔM hRΔTot
  have hpairΔSpec : ∀ n ∈ Ω0, ∃ A₀ Δ : ZFSet.{u}, ZFSet.zfApp pairΔ n = ZFSet.pair A₀ Δ ∧
      A₀ ∈ PΩ2 ∧ Δ ∈ PΩ2 ∧ M.HasModelEquinumerous A₀ Ω2 ∧ M.IsModelCountable Δ ∧
      ∀ α ∈ A₀, ∀ β ∈ A₀, α ≠ β →
        ZFSet.zfApp Sfam (ZFSet.pair n α) ∩ ZFSet.zfApp Sfam (ZFSet.pair n β) = Δ := by
    intro n hn
    obtain ⟨_, n', p', A₀', Δ', _, hr, hp, hA₀P, hΔP, hCard, hCnt, hDelta⟩ :=
      ZFSet.mem_sep.mp (hpairΔR n _ (isFunc_pair_zfApp_mem hpairΔFunc hn))
    obtain ⟨en, ep⟩ := ZFSet.pair_injective hr
    have hA₀Sub := (mem_powersetIn_iff.mp hA₀P).1
    refine ⟨A₀'.1, Δ'.1, ep.trans hp, hA₀P, hΔP, hCard, hCnt, fun α hα β hβ hne ↦ ?_⟩
    have hαΩ := hA₀Sub hα; have hβΩ := hA₀Sub hβ
    have hSαM := (mem_powersetIn_iff.mp (zfApp_mem_of_isFunc hSfamFunc
      (ZFSet.pair_mem_prod.mpr ⟨hn, hαΩ⟩))).2
    have hSβM := (mem_powersetIn_iff.mp (zfApp_mem_of_isFunc hSfamFunc
      (ZFSet.pair_mem_prod.mpr ⟨hn, hβΩ⟩))).2
    ext z; rw [ZFSet.mem_inter]
    constructor
    · rintro ⟨hz1, hz2⟩
      exact (hDelta ⟨α, htr.mem_of_mem hΩ₂M hαΩ⟩ ⟨β, htr.mem_of_mem hΩ₂M hβΩ⟩ hα hβ hne
        ⟨z, htr.mem_of_mem hSαM hz1⟩).mp
        ⟨⟨⟨_, hSαM⟩, en ▸ isFunc_pair_zfApp_mem hSfamFunc (ZFSet.pair_mem_prod.mpr ⟨hn, hαΩ⟩), hz1⟩,
         ⟨⟨_, hSβM⟩, en ▸ isFunc_pair_zfApp_mem hSfamFunc (ZFSet.pair_mem_prod.mpr ⟨hn, hβΩ⟩), hz2⟩⟩
    · intro hzΔ
      have hzM := htr.mem_of_mem (mem_powersetIn_iff.mp hΔP).2 hzΔ
      obtain ⟨⟨Sα, hSα, hz1⟩, ⟨Sβ, hSβ, hz2⟩⟩ :=
        (hDelta ⟨α, htr.mem_of_mem hΩ₂M hαΩ⟩ ⟨β, htr.mem_of_mem hΩ₂M hβΩ⟩ hα hβ hne
          ⟨z, hzM⟩).mpr hzΔ
      have hSαEq := (zfApp_eq_of_isPartialFunc hSfamFunc.isPartialFunc (en ▸ hSα)).symm
      have hSβEq := (zfApp_eq_of_isPartialFunc hSfamFunc.isPartialFunc (en ▸ hSβ)).symm
      exact ⟨hSαEq ▸ hz1, hSβEq ▸ hz2⟩
  obtain ⟨A₁fam, hA₁famM, Δfam, hΔfamM, hA₁famFunc, hΔfamFunc, hA₁Card, hA₁Delta, hA₁Inter⟩ :=
    extract_pairΔ_families hM hΩ₂M hSfamM hpairΔM hSfamFunc hpairΔFunc hpairΔSpec
  obtain ⟨Afam, hAfamM, hAfamFunc, hAfamSub, hAfamCard, hAfamInv⟩ :=
    extract_involution_Afam hM hCH hΩ₂M hA₁famM hSfamM hΔfamM hvDotAllM
      hA₁famFunc hA₁Card hSfamFunc hSfamCnt hΔfamFunc hA₁Delta hvDotAllFunc hvDotAllSupp
      vDotFam hvDotFam_app
  obtain ⟨γFam, hγFamM, hγFamFunc, hγMem, hγPetDisj, hγDisj⟩ :=
    exists_disjoint_omegaTwo_seqs_in_model hM hAfamM hSfamM hΔfamM hAfamFunc hAfamCard
      hSfamFunc hSfamCnt hΔfamFunc
      (fun n hn α hα β hβ hne ↦ hA₁Delta n hn α (hAfamSub n hn hα) β (hAfamSub n hn hβ) hne)
      (fun n hn α hα ↦ hA₁Inter n hn α (hAfamSub n hn hα))
  exact ⟨Afam, hAfamM, Δfam, hΔfamM, γFam, hγFamM, hAfamFunc, hΔfamFunc, hγFamFunc,
    fun n hn α hα β hβ hne ↦ hA₁Delta n hn α (hAfamSub n hn hα) β (hAfamSub n hn hβ) hne,
    hAfamInv, hγMem, hγPetDisj, hγDisj⟩

/-- Curries `hOfSeq ∘ γSeq` into ground-model nice names `hDotFam` and selects distinct
`ξ, η : OmegaTwoIdx M` whose petal unions `S_ξ, S_η` are cross-disjoint from supports `R_η, R_ξ`.
-/
theorem exists_hDot_and_crossDisjoint_pair {M : ZFClass.{u}} {G : Set ZFSet.{u}}
    (hM : M.IsZFCModel) (hCH : M.HasModelContinuumEq M.modelOmegaOne)
    (hΩ₂M : M.modelOmegaTwo.toZFSet ∈ M)
    (hGen : M.IsGenericFilter (cohenPSet M) (cohenLeSet M) ∅ G)
    (hUniv : M.genericExtension G = Set.univ)
    {Sfam Δfam γFam : ZFSet.{u}} (hSfamM : Sfam ∈ M) (hΔfamM : Δfam ∈ M) (hγFamM : γFam ∈ M)
    (hSfamFunc : ZFSet.IsFunc (Ordinal.omega0.toZFSet.prod M.modelOmegaTwo.toZFSet)
      (M.powersetIn M.modelOmegaTwo.toZFSet) Sfam)
    (hSfamCnt : ∀ n ∈ Ordinal.omega0.toZFSet, ∀ α ∈ M.modelOmegaTwo.toZFSet,
      M.IsModelCountable (ZFSet.zfApp Sfam (ZFSet.pair n α)))
    (hΔfamFunc : ZFSet.IsFunc Ordinal.omega0.toZFSet (M.powersetIn M.modelOmegaTwo.toZFSet) Δfam)
    (hγFamFunc : ZFSet.IsFunc M.modelOmegaTwo.toZFSet
      (M.funcSpaceIn Ordinal.omega0.toZFSet M.modelOmegaTwo.toZFSet) γFam)
    (hγPetDisj : ∀ ξ ∈ M.modelOmegaTwo.toZFSet, ∀ n ∈ Ordinal.omega0.toZFSet,
      ∀ η ∈ M.modelOmegaTwo.toZFSet, ∀ m ∈ Ordinal.omega0.toZFSet,
        ZFSet.pair ξ n ≠ ZFSet.pair η m →
        (ZFSet.zfApp Sfam (ZFSet.pair n (ZFSet.zfApp (ZFSet.zfApp γFam ξ) n)) \
            ZFSet.zfApp Δfam n) ∩
          (ZFSet.zfApp Sfam (ZFSet.pair m (ZFSet.zfApp (ZFSet.zfApp γFam η) m)) \
            ZFSet.zfApp Δfam m) = ∅)
    (hOfSeq : (ℕ → OmegaTwoIdx M) → ℕ → ℕ) :
    ∃ ξ η : OmegaTwoIdx M, ξ ≠ η ∧
      ∃ hDotξ hDotη Rξ Rη : ZFSet.{u},
        hDotξ ∈ M ∧ hDotη ∈ M ∧ Rξ ⊆ M.modelOmegaTwo.toZFSet ∧ Rη ⊆ M.modelOmegaTwo.toZFSet ∧
        HasSupport {x : OmegaTwoIdx M | x.1 ∈ Rξ} hDotξ ∧
        HasSupport {x : OmegaTwoIdx M | x.1 ∈ Rη} hDotη ∧
        ZFSet.nameVal G hDotξ = (Ordinal.omega0.toZFSet.prod Ordinal.omega0.toZFSet).sep
          (fun p ↦ ∃ n : ℕ, p = ZFSet.pair (n : Ordinal.{u}).toZFSet
            (hOfSeq (fun k ↦ ⟨ZFSet.zfApp (ZFSet.zfApp γFam ξ.1) (k : Ordinal.{u}).toZFSet,
              zfApp_mem_of_isFunc (mem_funcSpaceIn_iff.mp (zfApp_mem_of_isFunc hγFamFunc ξ.2)).2
                (nat_toZFSet_mem_omega0 k)⟩) n : Ordinal.{u}).toZFSet) ∧
        ZFSet.nameVal G hDotη = (Ordinal.omega0.toZFSet.prod Ordinal.omega0.toZFSet).sep
          (fun p ↦ ∃ n : ℕ, p = ZFSet.pair (n : Ordinal.{u}).toZFSet
            (hOfSeq (fun k ↦ ⟨ZFSet.zfApp (ZFSet.zfApp γFam η.1) (k : Ordinal.{u}).toZFSet,
              zfApp_mem_of_isFunc (mem_funcSpaceIn_iff.mp (zfApp_mem_of_isFunc hγFamFunc η.2)).2
                (nat_toZFSet_mem_omega0 k)⟩) n : Ordinal.{u}).toZFSet) ∧
        (∀ n : ℕ,
          (ZFSet.zfApp Sfam (ZFSet.pair (n : Ordinal.{u}).toZFSet
              (ZFSet.zfApp (ZFSet.zfApp γFam ξ.1) (n : Ordinal.{u}).toZFSet)) \
            ZFSet.zfApp Δfam (n : Ordinal.{u}).toZFSet) ∩ Rη = ∅) ∧
        (∀ n : ℕ,
          (ZFSet.zfApp Sfam (ZFSet.pair (n : Ordinal.{u}).toZFSet
              (ZFSet.zfApp (ZFSet.zfApp γFam η.1) (n : Ordinal.{u}).toZFSet)) \
            ZFSet.zfApp Δfam (n : Ordinal.{u}).toZFSet) ∩ Rξ = ∅) := by
  classical
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass
  let hrud := hzf.isRudimentaryClosed; let hcomp := hzf.satisfiesComprehension
  have hωM := hzf.stOmg0_toZFSet_mem
  obtain ⟨hPM, hLeM⟩ := cohenPSet_mem_and_cohenLeSet_mem hzf hΩ₂M
  have hP := isZFForcingPoset_cohen hzf hΩ₂M
  let Ω0 := Ordinal.omega0.toZFSet; let Ω2 := M.modelOmegaTwo.toZFSet
  let PΩ2 := M.powersetIn Ω2
  have hPΩ2M : PΩ2 ∈ M := hzf.powersetIn_mem hΩ₂M
  let γSeq : OmegaTwoIdx M → ℕ → OmegaTwoIdx M := fun ξ n ↦
    ⟨ZFSet.zfApp (ZFSet.zfApp γFam ξ.1) (n : Ordinal.{u}).toZFSet,
      zfApp_mem_of_isFunc (mem_funcSpaceIn_iff.mp (zfApp_mem_of_isFunc hγFamFunc ξ.2)).2
        (nat_toZFSet_mem_omega0 n)⟩
  let Y_H := Ω0.prod Ω0
  have hY_HM : Y_H ∈ M := hrud.prod_mem hωM hωM
  let X_H := Ω2.prod Y_H
  have hX_HM : X_H ∈ M := hrud.prod_mem hΩ₂M hY_HM
  have hY_HCnt : M.IsModelCountable Y_H := by
    have hωCnt := hasModelCountable_nat_omega0 hzf
    have hωCard : M.modelCard Ω0 ≤ Ordinal.omega0 :=
      (hM.isModelCountable_iff_modelCard_le_omega0 hωM).mp hωCnt
    exact (hM.isModelCountable_iff_modelCard_le_omega0 hY_HM).mpr
      (hM.modelCard_prod_le hωM hωM le_rfl hM.isInnerModelCardinal_omega0 hωCard hωCard)
  let H_big := X_H.sep fun z ↦
    ∃ (ξ : OmegaTwoIdx M) (n : ℕ),
      z = ZFSet.pair ξ.1 (ZFSet.pair (n : Ordinal.{u}).toZFSet
        (hOfSeq (γSeq ξ) n : Ordinal.{u}).toZFSet)
  obtain ⟨HDot, hHDotM, hHDotVal⟩ := show H_big ∈ M.genericExtension G from hUniv ▸ Set.mem_univ _
  obtain ⟨F_H, hF_HFunc, hF_HVal⟩ := hM.exists_niceSubName hP hPM hLeM hX_HM hHDotM
  obtain ⟨hF_HIsFunc, hF_HM⟩ := mem_funcSpaceM_iff.mp hF_HFunc
  obtain ⟨CurryH, _, hDotFam, _, Rfam, hRfamM, hCurryHFunc, hDotFamFunc, hRfamFunc,
      hCurryH_iff, hDotFam_eq, hRfam_spec⟩ :=
    niceName_curry_and_supp hM hΩ₂M hΩ₂M hY_HM hY_HCnt hF_HM hF_HIsFunc
  let hSfamApp := stDef_pairPairMem_const hzf ⟨Sfam, hSfamM⟩
  let hΔfamApp := ZFClass.stDef_pairMem_const htr (n := 2) ⟨Δfam, hΔfamM⟩ 0 1
  let hγFamApp := ZFClass.stDef_pairMem_const htr (n := 2) ⟨γFam, hγFamM⟩ 0 1
  let RSUnion := (Ω2.prod PΩ2).sep fun r ↦ ∃ ξ S : M,
    r = ZFSet.pair ξ.1 S.1 ∧
    ∀ z : M, z.1 ∈ S.1 ↔ ∃ n gξ γn Sα Δn : M,
      n.1 ∈ Ω0 ∧ ZFSet.pair ξ.1 gξ.1 ∈ γFam ∧ ZFSet.pair n.1 γn.1 ∈ gξ.1 ∧
      ZFSet.pair (ZFSet.pair n.1 γn.1) Sα.1 ∈ Sfam ∧ ZFSet.pair n.1 Δn.1 ∈ Δfam ∧
      z.1 ∈ Sα.1 ∧ z.1 ∉ Δn.1
  have hRSUnionM : RSUnion ∈ M :=
    (StDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]) <|
      StDef.ex <| StDef.ex <|
        ((isDef_isPair htr).relabel (![1, 0, 2] : Fin 3 → Fin 3)).and <|
        StDef.all <| (StDef.of_mem 0 1).iff <|
          StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <|
            (StDef.of_mem_const (n := 9) 4 ⟨Ω0, hωM⟩).and <|
            (ZFClass.stDef_pairMem_const htr (n := 9) ⟨γFam, hγFamM⟩ 7 3).and <|
            ((isDef_pairMem htr).relabel (![4, 2, 3] : Fin 3 → Fin 9)).and <|
            (hSfamApp.relabel (![4, 2, 1] : Fin 3 → Fin 9)).and <|
            (ZFClass.stDef_pairMem_const htr (n := 9) ⟨Δfam, hΔfamM⟩ 4 0).and <|
            (StDef.of_mem (n := 9) 5 1).and (StDef.of_mem (n := 9) 5 0).not).sep_mem
      htr hcomp (hrud.prod_mem hΩ₂M hPΩ2M)
  have hRSUnionBuild : ∀ ξ ∈ Ω2,
      ∃ Fξ ∈ M, ZFSet.IsFunc Ω0 PΩ2 Fξ ∧
        (∀ n ∈ Ω0, ZFSet.zfApp Fξ n =
          ZFSet.zfApp Sfam (ZFSet.pair n (ZFSet.zfApp (ZFSet.zfApp γFam ξ) n)) \
            ZFSet.zfApp Δfam n) ∧
        M.IsModelCountable Fξ.ran.sUnion := by
    intro ξ hξ
    have hξM := htr.mem_of_mem hΩ₂M hξ
    have hgξP := zfApp_mem_of_isFunc hγFamFunc hξ
    obtain ⟨hgξM, hgξFunc⟩ := mem_funcSpaceIn_iff.mp hgξP
    let gξ := ZFSet.zfApp γFam ξ
    let RFξ := (Ω0.prod PΩ2).sep fun r ↦ ∃ n T γn Sα Δn : M,
      r = ZFSet.pair n.1 T.1 ∧ ZFSet.pair n.1 γn.1 ∈ gξ ∧
      ZFSet.pair (ZFSet.pair n.1 γn.1) Sα.1 ∈ Sfam ∧ ZFSet.pair n.1 Δn.1 ∈ Δfam ∧
      ∀ z : M, z.1 ∈ T.1 ↔ z.1 ∈ Sα.1 ∧ z.1 ∉ Δn.1
    have hRFξM : RFξ ∈ M :=
      (StDef.congr (fun xs ↦ by
          simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]) <|
        StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <|
          ((isDef_isPair htr).relabel (![4, 3, 5] : Fin 3 → Fin 6)).and <|
          ((ZFClass.stDef_pairMem_const htr (n := 6) ⟨gξ, hgξM⟩ 4 2).and <|
          ((hSfamApp.relabel (![4, 2, 1] : Fin 3 → Fin 6)).and <|
          ((hΔfamApp.relabel (![4, 0] : Fin 2 → Fin 6)).and <|
          StDef.all <| (StDef.of_mem 0 4).iff <|
            (StDef.of_mem 0 2).and (StDef.of_mem 0 1).not)))).sep_mem
        htr hcomp (hrud.prod_mem hωM hPΩ2M)
    have hRFξTot : ∀ n ∈ Ω0, ∃ T ∈ PΩ2, ZFSet.pair n T ∈ RFξ := by
      intro n hn
      have hnM := htr.mem_of_mem hωM hn
      let γn := ZFSet.zfApp gξ n
      have hγnΩ : γn ∈ Ω2 := zfApp_mem_of_isFunc hgξFunc hn
      have hγnM := htr.mem_of_mem hΩ₂M hγnΩ
      let Sα := ZFSet.zfApp Sfam (ZFSet.pair n γn)
      obtain ⟨hSαSub, hSαM⟩ :=
        mem_powersetIn_iff.mp (zfApp_mem_of_isFunc hSfamFunc (ZFSet.pair_mem_prod.mpr ⟨hn, hγnΩ⟩))
      let Δn := ZFSet.zfApp Δfam n
      have hΔnM := (mem_powersetIn_iff.mp (zfApp_mem_of_isFunc hΔfamFunc hn)).2
      let T := Sα \ Δn
      have hTM : T ∈ M := hrud.sdiff_mem hSαM hΔnM
      have hTP : T ∈ PΩ2 := mem_powersetIn_iff.mpr
        ⟨fun z hz ↦ hSαSub (ZFSet.mem_sdiff.mp hz).1, hTM⟩
      refine ⟨T, hTP, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hn, hTP⟩,
        ⟨n, hnM⟩, ⟨T, hTM⟩, ⟨γn, hγnM⟩, ⟨Sα, hSαM⟩, ⟨Δn, hΔnM⟩, rfl,
        isFunc_pair_zfApp_mem hgξFunc hn,
        isFunc_pair_zfApp_mem hSfamFunc (ZFSet.pair_mem_prod.mpr ⟨hn, hγnΩ⟩),
        isFunc_pair_zfApp_mem hΔfamFunc hn, fun _ ↦ ZFSet.mem_sdiff⟩⟩
    obtain ⟨Fξ, hFξM, hFξFunc, hFξR⟩ := hM.exists_choice_func hωM hPΩ2M hRFξM hRFξTot
    have hFξApp : ∀ n ∈ Ω0, ZFSet.zfApp Fξ n =
        ZFSet.zfApp Sfam (ZFSet.pair n (ZFSet.zfApp gξ n)) \ ZFSet.zfApp Δfam n := by
      intro n hn
      obtain ⟨_, n', T', γn', Sα', Δn', hr, h1, h2, h3, hiff⟩ :=
        ZFSet.mem_sep.mp (hFξR n _ (isFunc_pair_zfApp_mem hFξFunc hn))
      obtain ⟨en, eT⟩ := ZFSet.pair_injective hr
      have hγnEq : γn'.1 = ZFSet.zfApp gξ n :=
        (zfApp_eq_of_isPartialFunc hgξFunc.isPartialFunc (en ▸ h1)).symm
      have h2' : ZFSet.pair (ZFSet.pair n γn'.1) Sα'.1 ∈ Sfam := en ▸ h2
      rw [hγnEq] at h2'
      have hSαEq : Sα'.1 = ZFSet.zfApp Sfam (ZFSet.pair n (ZFSet.zfApp gξ n)) :=
        (zfApp_eq_of_isPartialFunc hSfamFunc.isPartialFunc h2').symm
      have hΔnEq : Δn'.1 = ZFSet.zfApp Δfam n :=
        (zfApp_eq_of_isPartialFunc hΔfamFunc.isPartialFunc (en ▸ h3)).symm
      have hTM := (mem_powersetIn_iff.mp (zfApp_mem_of_isFunc hFξFunc hn)).2
      have hγnΩ := zfApp_mem_of_isFunc hgξFunc hn
      have hSαM := (mem_powersetIn_iff.mp (zfApp_mem_of_isFunc hSfamFunc
        (ZFSet.pair_mem_prod.mpr ⟨hn, hγnΩ⟩))).2
      ext z; rw [ZFSet.mem_sdiff]
      constructor
      · intro hz
        have hz' : z ∈ T'.1 := eT ▸ hz
        obtain ⟨hzS, hzNot⟩ := (hiff ⟨z, htr.mem_of_mem hTM (eT ▸ hz)⟩).mp hz'
        exact ⟨hSαEq ▸ hzS, hΔnEq ▸ hzNot⟩
      · rintro ⟨hzS, hzNot⟩
        have hz' := (hiff ⟨z, htr.mem_of_mem hSαM hzS⟩).mpr ⟨hSαEq.symm ▸ hzS, hΔnEq.symm ▸ hzNot⟩
        rwa [← eT] at hz'
    have hFξDomRan : ZFSet.IsFunc Ω0 Fξ.ran Fξ :=
      ⟨fun z hz ↦ by
        obtain ⟨n, hn, _, _, rfl⟩ := ZFSet.mem_prod.mp (hFξFunc.1 hz)
        exact ZFSet.pair_mem_prod.mpr ⟨hn, ZFSet.mem_ran_iff.mpr ⟨n, hz⟩⟩, hFξFunc.2⟩
    have hRanCnt : M.IsModelCountable Fξ.ran :=
      isModelCountable_of_surj_in hM hωM (hzf.ran_mem hFξM) (hasModelCountable_nat_omega0 hzf)
        hFξM hFξDomRan fun T hT ↦ by
        obtain ⟨n, hnT⟩ := ZFSet.mem_ran_iff.mp hT
        exact ⟨n, (ZFSet.pair_mem_prod.mp (hFξFunc.1 hnT)).1, hnT⟩
    have hUCnt : M.IsModelCountable Fξ.ran.sUnion :=
      hM.isModelCountable_sUnion hRanCnt fun T hT ↦ by
        obtain ⟨n, hnT⟩ := ZFSet.mem_ran_iff.mp hT
        have hn := (ZFSet.pair_mem_prod.mp (hFξFunc.1 hnT)).1
        rw [(zfApp_eq_of_isPartialFunc hFξFunc.isPartialFunc hnT).symm.trans (hFξApp n hn)]
        have hγnΩ := zfApp_mem_of_isFunc hgξFunc hn
        have hSαM := (mem_powersetIn_iff.mp (zfApp_mem_of_isFunc hSfamFunc
          (ZFSet.pair_mem_prod.mpr ⟨hn, hγnΩ⟩))).2
        have hΔnM := (mem_powersetIn_iff.mp (zfApp_mem_of_isFunc hΔfamFunc hn)).2
        exact hzf.isModelCountable_mono (hrud.sdiff_mem hSαM hΔnM)
          (fun _ hz ↦ (ZFSet.mem_sdiff.mp hz).1) (hSfamCnt n hn _ hγnΩ)
    exact ⟨Fξ, hFξM, hFξFunc, hFξApp, hUCnt⟩
  have hRSUnionTot : ∀ ξ ∈ Ω2, ∃ S ∈ PΩ2, ZFSet.pair ξ S ∈ RSUnion := by
    intro ξ hξ
    have hξM := htr.mem_of_mem hΩ₂M hξ
    obtain ⟨Fξ, hFξM, hFξFunc, hFξApp, _⟩ := hRSUnionBuild ξ hξ
    let S := Fξ.ran.sUnion
    have hSM : S ∈ M := hrud.sUnion_mem (hzf.ran_mem hFξM)
    have hSSub : S ⊆ Ω2 := fun z hz ↦ by
      obtain ⟨T, hTR, hzT⟩ := ZFSet.mem_sUnion.mp hz
      obtain ⟨n, hnT⟩ := ZFSet.mem_ran_iff.mp hTR
      exact (mem_powersetIn_iff.mp (ZFSet.pair_mem_prod.mp (hFξFunc.1 hnT)).2).1 hzT
    have hSP : S ∈ PΩ2 := mem_powersetIn_iff.mpr ⟨hSSub, hSM⟩
    have hgξP := zfApp_mem_of_isFunc hγFamFunc hξ
    obtain ⟨hgξM, hgξFunc⟩ := mem_funcSpaceIn_iff.mp hgξP
    refine ⟨S, hSP, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hξ, hSP⟩,
      ⟨ξ, hξM⟩, ⟨S, hSM⟩, rfl, fun z ↦ ?_⟩⟩
    change z.1 ∈ S ↔ _
    constructor
    · intro hzS
      obtain ⟨T, hTR, hzT⟩ := ZFSet.mem_sUnion.mp hzS
      obtain ⟨n, hnT⟩ := ZFSet.mem_ran_iff.mp hTR
      have hn := (ZFSet.pair_mem_prod.mp (hFξFunc.1 hnT)).1
      have hTEq : T = ZFSet.zfApp Sfam (ZFSet.pair n (ZFSet.zfApp (ZFSet.zfApp γFam ξ) n)) \
          ZFSet.zfApp Δfam n :=
        (zfApp_eq_of_isPartialFunc hFξFunc.isPartialFunc hnT).symm.trans (hFξApp n hn)
      obtain ⟨hzSα, hzNotΔ⟩ := ZFSet.mem_sdiff.mp (hTEq ▸ hzT)
      have hγnΩ := zfApp_mem_of_isFunc hgξFunc hn
      have hSαM := (mem_powersetIn_iff.mp (zfApp_mem_of_isFunc hSfamFunc
        (ZFSet.pair_mem_prod.mpr ⟨hn, hγnΩ⟩))).2
      have hΔnM := (mem_powersetIn_iff.mp (zfApp_mem_of_isFunc hΔfamFunc hn)).2
      exact ⟨⟨n, htr.mem_of_mem hωM hn⟩, ⟨_, hgξM⟩, ⟨_, htr.mem_of_mem hΩ₂M hγnΩ⟩,
        ⟨_, hSαM⟩, ⟨_, hΔnM⟩, hn, isFunc_pair_zfApp_mem hγFamFunc hξ,
        isFunc_pair_zfApp_mem hgξFunc hn,
        isFunc_pair_zfApp_mem hSfamFunc (ZFSet.pair_mem_prod.mpr ⟨hn, hγnΩ⟩),
        isFunc_pair_zfApp_mem hΔfamFunc hn, hzSα, hzNotΔ⟩
    · rintro ⟨n, gξ, γn, Sα, Δn, hn, h1, h2, h3, h4, hzSα, hzNotΔ⟩
      have hgξEq : gξ.1 = ZFSet.zfApp γFam ξ :=
        (zfApp_eq_of_isPartialFunc hγFamFunc.isPartialFunc h1).symm
      have hγnEq : γn.1 = ZFSet.zfApp (ZFSet.zfApp γFam ξ) n.1 :=
        (zfApp_eq_of_isPartialFunc hgξFunc.isPartialFunc (hgξEq ▸ h2)).symm
      have hSαEq : Sα.1 =
          ZFSet.zfApp Sfam (ZFSet.pair n.1 (ZFSet.zfApp (ZFSet.zfApp γFam ξ) n.1)) :=
        (zfApp_eq_of_isPartialFunc hSfamFunc.isPartialFunc (hγnEq ▸ h3)).symm
      have hΔnEq : Δn.1 = ZFSet.zfApp Δfam n.1 :=
        (zfApp_eq_of_isPartialFunc hΔfamFunc.isPartialFunc h4).symm
      have hzF : z.1 ∈ ZFSet.zfApp Fξ n.1 := by
        rw [hFξApp n.1 hn, ← hSαEq, ← hΔnEq]
        exact ZFSet.mem_sdiff.mpr ⟨hzSα, hzNotΔ⟩
      exact ZFSet.mem_sUnion.mpr
        ⟨ZFSet.zfApp Fξ n.1, ZFSet.mem_ran_iff.mpr ⟨n.1, isFunc_pair_zfApp_mem hFξFunc hn⟩, hzF⟩
  obtain ⟨S_union_fam, hSUFamM, hSUFamFunc, hSUFamR⟩ :=
    hM.exists_choice_func hΩ₂M hPΩ2M hRSUnionM hRSUnionTot
  have hSUFam_iff : ∀ ξ ∈ Ω2, ∀ z : ZFSet.{u},
      z ∈ ZFSet.zfApp S_union_fam ξ ↔
        ∃ n ∈ Ω0, z ∈ ZFSet.zfApp Sfam (ZFSet.pair n (ZFSet.zfApp (ZFSet.zfApp γFam ξ) n)) \
          ZFSet.zfApp Δfam n := by
    intro ξ hξ z
    obtain ⟨_, ξ', S', hr, hiff⟩ :=
      ZFSet.mem_sep.mp (hSUFamR ξ _ (isFunc_pair_zfApp_mem hSUFamFunc hξ))
    obtain ⟨eξ, eS⟩ := ZFSet.pair_injective hr
    have hSM := (mem_powersetIn_iff.mp (zfApp_mem_of_isFunc hSUFamFunc hξ)).2
    have hgξFunc := (mem_funcSpaceIn_iff.mp (zfApp_mem_of_isFunc hγFamFunc hξ)).2
    have hgξM := (mem_funcSpaceIn_iff.mp (zfApp_mem_of_isFunc hγFamFunc hξ)).1
    constructor
    · intro hz
      have hz' : z ∈ S'.1 := eS ▸ hz
      obtain ⟨n, gξ, γn, Sα, Δn, hn, h1, h2, h3, h4, hzSα, hzNotΔ⟩ :=
        (hiff ⟨z, htr.mem_of_mem hSM (eS ▸ hz)⟩).mp hz'
      have hgξEq : gξ.1 = ZFSet.zfApp γFam ξ :=
        (zfApp_eq_of_isPartialFunc hγFamFunc.isPartialFunc (eξ ▸ h1)).symm
      have hγnEq : γn.1 = ZFSet.zfApp (ZFSet.zfApp γFam ξ) n.1 :=
        (zfApp_eq_of_isPartialFunc hgξFunc.isPartialFunc (hgξEq ▸ h2)).symm
      have hSαEq : Sα.1 =
          ZFSet.zfApp Sfam (ZFSet.pair n.1 (ZFSet.zfApp (ZFSet.zfApp γFam ξ) n.1)) :=
        (zfApp_eq_of_isPartialFunc hSfamFunc.isPartialFunc (hγnEq ▸ h3)).symm
      have hΔnEq : Δn.1 = ZFSet.zfApp Δfam n.1 :=
        (zfApp_eq_of_isPartialFunc hΔfamFunc.isPartialFunc h4).symm
      exact ⟨n.1, hn, ZFSet.mem_sdiff.mpr ⟨hSαEq ▸ hzSα, hΔnEq ▸ hzNotΔ⟩⟩
    · rintro ⟨n, hn, hz⟩
      obtain ⟨hzSα, hzNotΔ⟩ := ZFSet.mem_sdiff.mp hz
      have hγnΩ := zfApp_mem_of_isFunc hgξFunc hn
      have hSαM := (mem_powersetIn_iff.mp (zfApp_mem_of_isFunc hSfamFunc
        (ZFSet.pair_mem_prod.mpr ⟨hn, hγnΩ⟩))).2
      have hΔnM := (mem_powersetIn_iff.mp (zfApp_mem_of_isFunc hΔfamFunc hn)).2
      have hz' := (hiff ⟨z, htr.mem_of_mem hSαM hzSα⟩).mpr
        ⟨⟨n, htr.mem_of_mem hωM hn⟩, ⟨_, hgξM⟩, ⟨_, htr.mem_of_mem hΩ₂M hγnΩ⟩,
         ⟨_, hSαM⟩, ⟨_, hΔnM⟩, hn, eξ ▸ isFunc_pair_zfApp_mem hγFamFunc hξ,
         isFunc_pair_zfApp_mem hgξFunc hn,
         isFunc_pair_zfApp_mem hSfamFunc (ZFSet.pair_mem_prod.mpr ⟨hn, hγnΩ⟩),
         isFunc_pair_zfApp_mem hΔfamFunc hn, hzSα, hzNotΔ⟩
      rwa [← eS] at hz'
  have hSUCnt : ∀ ξ ∈ Ω2, M.IsModelCountable (ZFSet.zfApp S_union_fam ξ) := by
    intro ξ hξ
    obtain ⟨Fξ, _, hFξFunc, hFξApp, hUCnt⟩ := hRSUnionBuild ξ hξ
    have hSM := (mem_powersetIn_iff.mp (zfApp_mem_of_isFunc hSUFamFunc hξ)).2
    have hSub : ZFSet.zfApp S_union_fam ξ ⊆ Fξ.ran.sUnion := fun z hz ↦ by
      obtain ⟨n, hn, hzDiff⟩ := (hSUFam_iff ξ hξ z).mp hz
      exact ZFSet.mem_sUnion.mpr ⟨ZFSet.zfApp Fξ n,
        ZFSet.mem_ran_iff.mpr ⟨n, isFunc_pair_zfApp_mem hFξFunc hn⟩,
        (hFξApp n hn).symm ▸ hzDiff⟩
    exact hzf.isModelCountable_mono hSM hSub hUCnt
  have hSUDisj : ∀ ξ ∈ Ω2, ∀ η ∈ Ω2, ξ ≠ η →
      ZFSet.zfApp S_union_fam ξ ∩ ZFSet.zfApp S_union_fam η = ∅ := by
    intro ξ hξ η hη hne
    refine ZFSet.ext fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ (ZFSet.notMem_empty z hz).elim⟩
    obtain ⟨hz1, hz2⟩ := ZFSet.mem_inter.mp hz
    obtain ⟨n, hn, hz1'⟩ := (hSUFam_iff ξ hξ z).mp hz1
    obtain ⟨m, hm, hz2'⟩ := (hSUFam_iff η hη z).mp hz2
    have hm' : z ∈ (ZFSet.zfApp Sfam (ZFSet.pair n (ZFSet.zfApp (ZFSet.zfApp γFam ξ) n)) \
          ZFSet.zfApp Δfam n) ∩
        (ZFSet.zfApp Sfam (ZFSet.pair m (ZFSet.zfApp (ZFSet.zfApp γFam η) m)) \
          ZFSet.zfApp Δfam m) := ZFSet.mem_inter.mpr ⟨hz1', hz2'⟩
    rw [hγPetDisj ξ hξ n hn η hη m hm (fun hp ↦ hne (ZFSet.pair_injective hp).1)] at hm'
    exact (ZFSet.notMem_empty z hm').elim
  obtain ⟨ξv, hξΩ2, ηv, hηΩ2, hξηNe, hCross1, hCross2⟩ :=
    exists_disjoint_cross_in_model hM hCH hSUFamM hRfamM hSUFamFunc hRfamFunc
      hSUCnt (fun α hα ↦ (hRfam_spec α hα).1) hSUDisj
  let ξ : OmegaTwoIdx M := ⟨ξv, hξΩ2⟩
  let η : OmegaTwoIdx M := ⟨ηv, hηΩ2⟩
  have hξ_ne : ξ ≠ η := fun hEq ↦ hξηNe (congrArg Subtype.val hEq)
  have hDotVal : ∀ ζ : OmegaTwoIdx M,
      ZFSet.nameVal G (ZFSet.zfApp hDotFam ζ.1) =
        (Ω0.prod Ω0).sep fun p ↦ ∃ n : ℕ, p = ZFSet.pair (n : Ordinal.{u}).toZFSet
          (hOfSeq (γSeq ζ) n : Ordinal.{u}).toZFSet := by
    intro ζ
    rw [hDotFam_eq ζ.1 ζ.2]
    ext p
    rw [nameVal_niceSubName_iff hGen.2.1 hGen.1, ZFSet.mem_sep]
    constructor
    · rintro ⟨hpY, A, hpA, q, hqA, hqG⟩
      rw [hCurryH_iff ζ.1 ζ.2 p hpY A] at hpA
      have h1 : ZFSet.pair ζ.1 p ∈ ZFSet.nameVal G (niceSubName ∅ X_H (cohenPSet M) F_H) :=
        (nameVal_niceSubName_iff (one := ∅) (X := X_H) (pSet := cohenPSet M) (F := F_H)
          hGen.2.1 hGen.1 (y := ZFSet.pair ζ.1 p)).mpr
          ⟨ZFSet.pair_mem_prod.mpr ⟨ζ.2, hpY⟩, A, hpA, q, hqA, hqG⟩
      have h2 := ((hF_HVal G hGen (ZFSet.pair ζ.1 p)).mp h1).2
      rw [hHDotVal] at h2
      obtain ⟨_, ζ', n, hEq⟩ := ZFSet.mem_sep.mp h2
      obtain ⟨eζ, ep⟩ := ZFSet.pair_injective hEq
      have hζEq : ζ = ζ' := Subtype.ext eζ
      subst hζEq
      exact ⟨hpY, n, ep⟩
    · rintro ⟨hpY, n, rfl⟩
      have hmemH : ZFSet.pair ζ.1 (ZFSet.pair (n : Ordinal.{u}).toZFSet
          (hOfSeq (γSeq ζ) n : Ordinal.{u}).toZFSet) ∈ H_big :=
        ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨ζ.2, hpY⟩, ζ, n, rfl⟩
      rw [← hHDotVal] at hmemH
      obtain ⟨_, A, hpA, q, hqA, hqG⟩ := (nameVal_niceSubName_iff hGen.2.1 hGen.1).mp
        ((hF_HVal G hGen _).mpr ⟨ZFSet.pair_mem_prod.mpr ⟨ζ.2, hpY⟩, hmemH⟩)
      exact ⟨hpY, A, (hCurryH_iff ζ.1 ζ.2 _ hpY A).mpr hpA, q, hqA, hqG⟩
  refine ⟨ξ, η, hξ_ne, ZFSet.zfApp hDotFam ξ.1, ZFSet.zfApp hDotFam η.1,
    ZFSet.zfApp Rfam ξ.1, ZFSet.zfApp Rfam η.1,
    (mem_powersetIn_iff.mp (zfApp_mem_of_isFunc hDotFamFunc ξ.2)).2,
    (mem_powersetIn_iff.mp (zfApp_mem_of_isFunc hDotFamFunc η.2)).2,
    (mem_powersetIn_iff.mp (zfApp_mem_of_isFunc hRfamFunc ξ.2)).1,
    (mem_powersetIn_iff.mp (zfApp_mem_of_isFunc hRfamFunc η.2)).1,
    (hRfam_spec ξ.1 ξ.2).2, (hRfam_spec η.1 η.2).2, hDotVal ξ, hDotVal η,
    fun n ↦ ?_, fun n ↦ ?_⟩
  · ext z; rw [ZFSet.mem_inter]
    refine ⟨fun ⟨hzS, hzR⟩ ↦ ?_, fun hz ↦ (ZFSet.notMem_empty z hz).elim⟩
    have hzSU : z ∈ ZFSet.zfApp S_union_fam ξ.1 :=
      (hSUFam_iff ξ.1 ξ.2 z).mpr ⟨_, nat_toZFSet_mem_omega0 n, hzS⟩
    exact hCross1 ▸ ZFSet.mem_inter.mpr ⟨hzSU, hzR⟩
  · ext z; rw [ZFSet.mem_inter]
    refine ⟨fun ⟨hzS, hzR⟩ ↦ ?_, fun hz ↦ (ZFSet.notMem_empty z hz).elim⟩
    have hzSU : z ∈ ZFSet.zfApp S_union_fam η.1 :=
      (hSUFam_iff η.1 η.2 z).mpr ⟨_, nat_toZFSet_mem_omega0 n, hzS⟩
    exact hCross2 ▸ ZFSet.mem_inter.mpr ⟨hzSU, hzR⟩

end DeltaAndCrossExtraction

end Papers.arxiv_2412_11191

end
