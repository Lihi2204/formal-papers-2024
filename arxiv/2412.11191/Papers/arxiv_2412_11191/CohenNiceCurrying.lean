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

public import Papers.arxiv_2412_11191.CohenBitFlips
public import Papers.arxiv_2412_11191.InternalSetCombinatorics

/-!
# Curried Nice Names, Delta-System Thinning, and Cross-Disjoint Extraction

This module builds the internal nice-name currying and $\Delta$-system / involution / disjoint-
sequence extraction infrastructure inside a Cohen generic extension model `M[G] = Set.univ`
needed for Proposition `\label{non-compact}` of Damian Głodkowski and Piotr Koszmider,
*Products of C*-algebras that do not embed into the Calkin algebra* (`arXiv:2412.11191`),
under standard Lean axioms:

- **Curried nice-name and involution extraction (`niceName_curry_and_supp`, `build_vDot_Sfam`,
  `build_slice_func`, `extract_pairΔ_families`, `build_restricted_vDotFam`,
  `extract_involution_Afam`)**: currying `c : ℕ → OmegaTwoIdx M → ℕ → ℕ` into nice names
  `vDotAll` supported on `Sfam(n, α)`, plus the thinning, slice, and involution-family builders.
-/

public section

open FirstOrder FirstOrder.Language Set ZFClass
open scoped Cardinal Ordinal

namespace Papers.arxiv_2412_11191

/-! ### 1. Definability, Curried Nice Names, and $\Delta$-System/Involution Extraction -/

section CurryingAndExtraction

universe u

/-- Evaluates `ZFSet.zfApp f x = v` from `ZFSet.IsPartialFunc f` and `pair x v ∈ f`. -/
theorem zfApp_eq_of_isPartialFunc {f x v : ZFSet.{u}}
    (hf : ZFSet.IsPartialFunc f) (hxv : ZFSet.pair x v ∈ f) :
    ZFSet.zfApp f x = v :=
  ZFSet.zfApp_eq_of_pair_mem ⟨fun z hz ↦ by
    obtain ⟨a, b, rfl⟩ := hf.1 z hz
    exact ⟨a, b, rfl⟩, hf.2⟩ hxv

/-- Membership of `ZFSet.zfApp f x ∈ B` for `ZFSet.IsFunc A B f` and `x ∈ A`. -/
theorem zfApp_mem_of_isFunc {A B f x : ZFSet.{u}}
    (hf : ZFSet.IsFunc A B f) (hx : x ∈ A) :
    ZFSet.zfApp f x ∈ B :=
  (ZFSet.pair_mem_prod.mp (hf.1 (isFunc_pair_zfApp_mem hf hx))).2

/-- Every natural number's von Neumann ordinal belongs to `Ordinal.omega0.toZFSet`. -/
theorem nat_toZFSet_mem_omega0 (n : ℕ) :
    (n : Ordinal.{u}).toZFSet ∈ Ordinal.omega0.toZFSet :=
  Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n)

/-- Membership in `(n : Ordinal.{u}).toZFSet` characterizes von Neumann naturals `k < n`. -/
theorem mem_nat_toZFSet_iff {n : ℕ} {j : ZFSet.{u}} :
    j ∈ (n : Ordinal.{u}).toZFSet ↔ ∃ k : ℕ, k < n ∧ j = (k : Ordinal.{u}).toZFSet := by
  constructor
  · intro hj
    obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hj
    obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp (hα.trans (Ordinal.natCast_lt_omega0 n))
    exact ⟨k, Nat.cast_lt.mp hα, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (Nat.cast_lt.mpr hk)

/-- Definability of equinumerosity with `M.modelOmegaTwo.toZFSet` inside a `ZF`-model `M`. -/
theorem stDef_hasModelEquinumerous_omegaTwo {M : ZFClass.{u}} (hZF : M.IsZFModel)
    (hΩ₂M : M.modelOmegaTwo.toZFSet ∈ M) :
    M.StDef 1 (fun xs ↦ M.HasModelEquinumerous (xs 0).1 M.modelOmegaTwo.toZFSet) := by
  let htr := hZF.isTransitiveClass
  exact StDef.congr (fun xs ↦ by
      simp only [hasModelEquinumerous_iff, (xs 0).2, hΩ₂M, true_and, Function.comp_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨fun ⟨f, hfM, hf⟩ ↦ ⟨⟨f, hfM⟩, hf⟩, fun ⟨f, hf⟩ ↦ ⟨f.1, f.2, hf⟩⟩) <|
    StDef.ex (((isDef_isBij htr).relabel (![2, 0, 1] : Fin 3 → Fin 3)).fix ⟨_, hΩ₂M⟩)

/-- `Ordinal.omega0.toZFSet` is internally countable in any transitive `ZF`-model `M`. -/
theorem hasModelCountable_nat_omega0 {M : ZFClass.{u}} (hZF : M.IsZFModel) :
    M.IsModelCountable Ordinal.omega0.toZFSet :=
  ⟨hZF.stOmg0_toZFSet_mem, ZFSet.funcId Ordinal.omega0.toZFSet,
    hZF.funcId_mem hZF.stOmg0_toZFSet_mem, (ZFSet.isZFBijection_funcId _).isZFInjection⟩

/-- Definability of `ZFSet.pair (ZFSet.pair x y) z ∈ π` for a fixed `π ∈ M`. -/
theorem stDef_pairPairMem_const {M : ZFClass.{u}} (hZF : M.IsZFModel) (π : M) :
    M.StDef 3 (fun xs ↦ ZFSet.pair (ZFSet.pair (xs 0).1 (xs 1).1) (xs 2).1 ∈ π.1) :=
  StDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨fun h ↦ ⟨⟨_, hZF.isRudimentaryClosed.pair_mem (xs 0).2 (xs 1).2⟩, rfl, h⟩,
        fun ⟨_, e, h⟩ ↦ e ▸ h⟩) <|
    StDef.ex (((isDef_isPair hZF.isTransitiveClass).relabel ![1, 2, 0]).and
      (stDef_pairMem_const hZF.isTransitiveClass π 0 3))

private lemma stDef_triplePairMem_const {M : ZFClass.{u}} (hZF : M.IsZFModel) (π : M) :
    M.StDef 4 (fun xs ↦
      ZFSet.pair (ZFSet.pair (ZFSet.pair (xs 0).1 (xs 1).1) (xs 2).1) (xs 3).1 ∈ π.1) :=
  StDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨fun h ↦ ⟨⟨_, hZF.isRudimentaryClosed.pair_mem (xs 0).2 (xs 1).2⟩, rfl, h⟩,
        fun ⟨_, e, h⟩ ↦ e ▸ h⟩) <|
    StDef.ex (((isDef_isPair hZF.isTransitiveClass).relabel ![1, 2, 0]).and
      ((stDef_pairPairMem_const hZF π).relabel ![0, 3, 4]))

/-- Slices a two-argument internal function `F : A × B → C` at `a ∈ A` restricted to `D ⊆ B`. -/
theorem build_slice_func {M : ZFClass.{u}} (hZF : M.IsZFModel)
    {A B C F : ZFSet.{u}} (hAM : A ∈ M) (hCM : C ∈ M) (hFM : F ∈ M)
    (hFFunc : ZFSet.IsFunc (A.prod B) C F) {a : ZFSet.{u}} (haA : a ∈ A)
    {D : ZFSet.{u}} (hDM : D ∈ M) (hDB : D ⊆ B) :
    ∃ fn ∈ M, ZFSet.IsFunc D C fn ∧
      ∀ b ∈ D, ZFSet.zfApp fn b = ZFSet.zfApp F (ZFSet.pair a b) := by
  let htr := hZF.isTransitiveClass
  let hrud := hZF.isRudimentaryClosed; let hcomp := hZF.satisfiesComprehension
  have haM := htr.mem_of_mem hAM haA
  let fn := (D.prod C).sep fun r ↦
    ∃ b c : M, r = ZFSet.pair b.1 c.1 ∧ ZFSet.pair (ZFSet.pair a b.1) c.1 ∈ F
  have hfnM : fn ∈ M :=
    (StDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]) <|
      StDef.ex <| StDef.ex <|
        ((isDef_isPair htr).relabel (![1, 0, 2] : Fin 3 → Fin 3)).and <|
        ((stDef_pairPairMem_const hZF ⟨F, hFM⟩).fix ⟨a, haM⟩).relabel ![1, 0]).sep_mem
      htr hcomp (hrud.prod_mem hDM hCM)
  have hfnFunc : ZFSet.IsFunc D C fn := by
    refine ⟨ZFSet.sep_subset, fun b hbD ↦ ?_⟩
    have hp := ZFSet.pair_mem_prod.mpr ⟨haA, hDB hbD⟩
    have hcC := zfApp_mem_of_isFunc hFFunc hp
    refine ⟨ZFSet.zfApp F (ZFSet.pair a b), ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hbD, hcC⟩,
        ⟨b, htr.mem_of_mem hDM hbD⟩, ⟨_, htr.mem_of_mem hCM hcC⟩, rfl,
        isFunc_pair_zfApp_mem hFFunc hp⟩, fun c' hc' ↦ ?_⟩
    obtain ⟨_, b', c'', hr, hmem⟩ := ZFSet.mem_sep.mp hc'
    obtain ⟨eb, ec⟩ := ZFSet.pair_injective hr
    exact ec.trans (zfApp_eq_of_isPartialFunc hFFunc.isPartialFunc (eb ▸ hmem)).symm
  refine ⟨fn, hfnM, hfnFunc, fun b hbD ↦ ?_⟩
  obtain ⟨_, b', c', hr, hmem⟩ := ZFSet.mem_sep.mp (isFunc_pair_zfApp_mem hfnFunc hbD)
  obtain ⟨eb, ec⟩ := ZFSet.pair_injective hr
  exact ec.trans (zfApp_eq_of_isPartialFunc hFFunc.isPartialFunc (eb ▸ hmem)).symm

/-- Projects `pairΔ : ω → P^M(ω₂^M) × P^M(ω₂^M)` into thinned $\Delta$-system subfamilies
`(A₁fam, Δfam)` satisfying `sUnion (ran Δfam) ∩ Sfam(n, α) = Δfam(n)`. -/
theorem extract_pairΔ_families {M : ZFClass.{u}} (hM : M.IsZFCModel)
    (hΩ₂M : M.modelOmegaTwo.toZFSet ∈ M)
    {Sfam pairΔ : ZFSet.{u}} (hSfamM : Sfam ∈ M) (hpairΔM : pairΔ ∈ M)
    (hSfamFunc : ZFSet.IsFunc (Ordinal.omega0.toZFSet.prod M.modelOmegaTwo.toZFSet)
      (M.powersetIn M.modelOmegaTwo.toZFSet) Sfam)
    (hpairΔFunc : ZFSet.IsFunc Ordinal.omega0.toZFSet
      ((M.powersetIn M.modelOmegaTwo.toZFSet).prod (M.powersetIn M.modelOmegaTwo.toZFSet)) pairΔ)
    (hpairΔSpec : ∀ n ∈ Ordinal.omega0.toZFSet,
      ∃ A₀ Δ : ZFSet.{u}, ZFSet.zfApp pairΔ n = ZFSet.pair A₀ Δ ∧
        A₀ ∈ M.powersetIn M.modelOmegaTwo.toZFSet ∧
        Δ ∈ M.powersetIn M.modelOmegaTwo.toZFSet ∧
        M.HasModelEquinumerous A₀ M.modelOmegaTwo.toZFSet ∧
        M.IsModelCountable Δ ∧
        ∀ α ∈ A₀, ∀ β ∈ A₀, α ≠ β →
          ZFSet.zfApp Sfam (ZFSet.pair n α) ∩ ZFSet.zfApp Sfam (ZFSet.pair n β) = Δ) :
    ∃ A₁fam ∈ M, ∃ Δfam ∈ M,
      ZFSet.IsFunc Ordinal.omega0.toZFSet (M.powersetIn M.modelOmegaTwo.toZFSet) A₁fam ∧
      ZFSet.IsFunc Ordinal.omega0.toZFSet (M.powersetIn M.modelOmegaTwo.toZFSet) Δfam ∧
      (∀ n ∈ Ordinal.omega0.toZFSet,
        M.HasModelEquinumerous (ZFSet.zfApp A₁fam n) M.modelOmegaTwo.toZFSet) ∧
      (∀ n ∈ Ordinal.omega0.toZFSet,
        ∀ α ∈ ZFSet.zfApp A₁fam n, ∀ β ∈ ZFSet.zfApp A₁fam n, α ≠ β →
          ZFSet.zfApp Sfam (ZFSet.pair n α) ∩ ZFSet.zfApp Sfam (ZFSet.pair n β) =
            ZFSet.zfApp Δfam n) ∧
      (∀ n ∈ Ordinal.omega0.toZFSet, ∀ α ∈ ZFSet.zfApp A₁fam n,
        ZFSet.sUnion (ZFSet.ran Δfam) ∩ ZFSet.zfApp Sfam (ZFSet.pair n α) =
          ZFSet.zfApp Δfam n) := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass
  let hrud := hzf.isRudimentaryClosed; let hcomp := hzf.satisfiesComprehension
  have hωM := hzf.stOmg0_toZFSet_mem
  let Ω0 := Ordinal.omega0.toZFSet; let Ω2 := M.modelOmegaTwo.toZFSet
  let PΩ2 := M.powersetIn Ω2
  have hPΩ2M : PΩ2 ∈ M := hzf.powersetIn_mem hΩ₂M
  let R₀ := (Ω0.prod PΩ2).sep fun r ↦ ∃ n A₀ p Δ : M,
    n.1 ∈ Ω0 ∧ r = ZFSet.pair n.1 A₀.1 ∧ p.1 = ZFSet.pair A₀.1 Δ.1 ∧ ZFSet.pair n.1 p.1 ∈ pairΔ
  have hR₀M : R₀ ∈ M :=
    (StDef.congr (fun xs ↦ by simp only [Function.comp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]) <|
      StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <|
        (StDef.of_mem_const 3 ⟨Ω0, hωM⟩).and <|
        ((isDef_isPair htr).relabel (![3, 2, 4] : Fin 3 → Fin 5)).and <|
        ((isDef_isPair htr).relabel (![2, 0, 1] : Fin 3 → Fin 5)).and <|
        (stDef_pairMem_const htr ⟨pairΔ, hpairΔM⟩ 3 1)).sep_mem htr hcomp (hrud.prod_mem hωM hPΩ2M)
  obtain ⟨A₀fam, hA₀famM, hA₀famFunc, hA₀famR⟩ :=
    hM.exists_choice_func hωM hPΩ2M hR₀M fun n hn ↦ by
      obtain ⟨A₀, Δ, hEq, hA₀P, hΔP, _⟩ := hpairΔSpec n hn
      have hA₀M := (mem_powersetIn_iff.mp hA₀P).2
      have hΔM := (mem_powersetIn_iff.mp hΔP).2
      refine ⟨A₀, hA₀P, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hn, hA₀P⟩,
        ⟨n, htr.mem_of_mem hωM hn⟩, ⟨A₀, hA₀M⟩, ⟨ZFSet.pair A₀ Δ, hrud.pair_mem hA₀M hΔM⟩,
        ⟨Δ, hΔM⟩, hn, rfl, rfl, ?_⟩⟩
      dsimp only; rw [← hEq]; exact isFunc_pair_zfApp_mem hpairΔFunc hn
  let R₁ := (Ω0.prod PΩ2).sep fun r ↦ ∃ n Δ p A₀ : M,
    n.1 ∈ Ω0 ∧ r = ZFSet.pair n.1 Δ.1 ∧ p.1 = ZFSet.pair A₀.1 Δ.1 ∧ ZFSet.pair n.1 p.1 ∈ pairΔ
  have hR₁M : R₁ ∈ M :=
    (StDef.congr (fun xs ↦ by simp only [Function.comp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]) <|
      StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <|
        (StDef.of_mem_const 3 ⟨Ω0, hωM⟩).and <|
        ((isDef_isPair htr).relabel (![3, 2, 4] : Fin 3 → Fin 5)).and <|
        ((isDef_isPair htr).relabel (![0, 2, 1] : Fin 3 → Fin 5)).and <|
        (stDef_pairMem_const htr ⟨pairΔ, hpairΔM⟩ 3 1)).sep_mem htr hcomp (hrud.prod_mem hωM hPΩ2M)
  obtain ⟨Δfam, hΔfamM, hΔfamFunc, hΔfamR⟩ :=
    hM.exists_choice_func hωM hPΩ2M hR₁M fun n hn ↦ by
      obtain ⟨A₀, Δ, hEq, hA₀P, hΔP, _⟩ := hpairΔSpec n hn
      have hA₀M := (mem_powersetIn_iff.mp hA₀P).2
      have hΔM := (mem_powersetIn_iff.mp hΔP).2
      refine ⟨Δ, hΔP, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hn, hΔP⟩,
        ⟨n, htr.mem_of_mem hωM hn⟩, ⟨Δ, hΔM⟩, ⟨ZFSet.pair A₀ Δ, hrud.pair_mem hA₀M hΔM⟩,
        ⟨A₀, hA₀M⟩, hn, rfl, rfl, ?_⟩⟩
      dsimp only; rw [← hEq]; exact isFunc_pair_zfApp_mem hpairΔFunc hn
  have hProj : ∀ n ∈ Ω0, ∃ A₀ Δ : ZFSet.{u},
      ZFSet.zfApp A₀fam n = A₀ ∧ ZFSet.zfApp Δfam n = Δ ∧
      A₀ ∈ PΩ2 ∧ Δ ∈ PΩ2 ∧ M.HasModelEquinumerous A₀ Ω2 ∧ M.IsModelCountable Δ ∧
      ∀ α ∈ A₀, ∀ β ∈ A₀, α ≠ β →
        ZFSet.zfApp Sfam (ZFSet.pair n α) ∩ ZFSet.zfApp Sfam (ZFSet.pair n β) = Δ := by
    intro n hn
    obtain ⟨A₀, Δ, hEq, hA₀P, hΔP, hCard, hCnt, hDelta⟩ := hpairΔSpec n hn
    obtain ⟨_, n', A₀', p', Δ', _, hr0, hp0, hmem0⟩ :=
      ZFSet.mem_sep.mp (hA₀famR n _ (isFunc_pair_zfApp_mem hA₀famFunc hn))
    obtain ⟨en0, eA0⟩ := ZFSet.pair_injective hr0
    have hp0Eq : ZFSet.zfApp pairΔ n = p'.1 :=
      zfApp_eq_of_isPartialFunc hpairΔFunc.isPartialFunc (en0 ▸ hmem0)
    obtain ⟨eA', _⟩ := ZFSet.pair_injective (hp0.symm.trans (hp0Eq.symm.trans hEq))
    obtain ⟨_, n'', Δ'', p'', A₀'', _, hr1, hp1, hmem1⟩ :=
      ZFSet.mem_sep.mp (hΔfamR n _ (isFunc_pair_zfApp_mem hΔfamFunc hn))
    obtain ⟨en1, eΔ1⟩ := ZFSet.pair_injective hr1
    have hp1Eq : ZFSet.zfApp pairΔ n = p''.1 :=
      zfApp_eq_of_isPartialFunc hpairΔFunc.isPartialFunc (en1 ▸ hmem1)
    obtain ⟨_, eΔ'⟩ := ZFSet.pair_injective (hp1.symm.trans (hp1Eq.symm.trans hEq))
    exact ⟨A₀, Δ, eA0.trans eA', eΔ1.trans eΔ', hA₀P, hΔP, hCard, hCnt, hDelta⟩
  have hωInj : ∃ ι ∈ M, ZFSet.IsZFInjection Ω0 M.modelOmegaOne.toZFSet ι := by
    have hωSub : Ω0 ⊆ M.modelOmegaOne.toZFSet := fun u hu ↦ by
      obtain ⟨o, ho, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hu
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (ho.trans hzf.modelOmegaOne_spec.1)
    exact ⟨ZFSet.funcId Ω0, hzf.funcId_mem hωM,
      (ZFSet.isZFBijection_funcId Ω0).isZFInjection.mono_codomain hωSub⟩
  obtain ⟨hΔallM, hΔallSub, hΔallInj⟩ :=
    sUnion_ran_countable_inj_omegaOne hM hωM hΔfamM hωInj hΔfamFunc fun n hn ↦ by
      obtain ⟨_, Δ, _, hΔEq, _, _, _, hCnt, _⟩ := hProj n hn
      exact hΔEq ▸ hCnt
  let Δall := ZFSet.sUnion (ZFSet.ran Δfam)
  let hSfamAppDef := stDef_pairPairMem_const hzf ⟨Sfam, hSfamM⟩
  let RA1 := (Ω0.prod PΩ2).sep fun r ↦ ∃ n A₁ A₀ Δ : M,
    n.1 ∈ Ω0 ∧ r = ZFSet.pair n.1 A₁.1 ∧ ZFSet.pair n.1 A₀.1 ∈ A₀fam ∧
    ZFSet.pair n.1 Δ.1 ∈ Δfam ∧
    ∀ α : M, α.1 ∈ A₁.1 ↔ α.1 ∈ A₀.1 ∧
      ∀ z : M, (z.1 ∈ Δall ∧ ∃ S : M, ZFSet.pair (ZFSet.pair n.1 α.1) S.1 ∈ Sfam ∧ z.1 ∈ S.1) ↔
        z.1 ∈ Δ.1
  have hRA1M : RA1 ∈ M :=
    (StDef.congr (fun xs ↦ by simp only [Function.comp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]) <|
      StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <|
        (StDef.of_mem_const 3 ⟨Ω0, hωM⟩).and <|
        ((isDef_isPair htr).relabel (![3, 2, 4] : Fin 3 → Fin 5)).and <|
        (stDef_pairMem_const htr ⟨A₀fam, hA₀famM⟩ 3 1).and <|
        (stDef_pairMem_const htr ⟨Δfam, hΔfamM⟩ 3 0).and <|
        StDef.all <| (StDef.of_mem 0 3).iff <|
          (StDef.of_mem 0 2).and <| StDef.all <|
            ((StDef.of_mem_const 0 ⟨Δall, hΔallM⟩).and <|
              StDef.ex <|
                (hSfamAppDef.relabel (![6, 2, 0] : Fin 3 → Fin 8)).and <|
                (StDef.of_mem 1 0)).iff (StDef.of_mem 0 2)).sep_mem
      htr hcomp (hrud.prod_mem hωM hPΩ2M)
  have hRA1Tot : ∀ n ∈ Ω0, ∃ A₁ ∈ PΩ2, ZFSet.pair n A₁ ∈ RA1 := by
    intro n hn
    have hnM := htr.mem_of_mem hωM hn
    obtain ⟨A₀, Δ, hA₀Eq, hΔEq, hA₀P, hΔP, _, _, _⟩ := hProj n hn
    obtain ⟨hA₀Sub, hA₀M⟩ := mem_powersetIn_iff.mp hA₀P
    obtain ⟨hΔSub, hΔM⟩ := mem_powersetIn_iff.mp hΔP
    let A₁ := A₀.sep fun α ↦ α ∈ A₀ ∧
      ∀ z : M, (z.1 ∈ Δall ∧ ∃ S : M, ZFSet.pair (ZFSet.pair n α) S.1 ∈ Sfam ∧ z.1 ∈ S.1) ↔
        z.1 ∈ Δ
    have hA₁M : A₁ ∈ M :=
      (StDef.congr (fun xs ↦ by simp only [Function.comp_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]) <|
        (StDef.of_mem_const 0 ⟨A₀, hA₀M⟩).and <| StDef.all <|
          ((StDef.of_mem_const 0 ⟨Δall, hΔallM⟩).and <|
            StDef.ex <|
              ((hSfamAppDef.fix ⟨n, hnM⟩).relabel (![2, 0] : Fin 2 → Fin 3)).and <|
              (StDef.of_mem 1 0)).iff (StDef.of_mem_const 0 ⟨Δ, hΔM⟩)).sep_mem htr hcomp hA₀M
    have hA₁P : A₁ ∈ PΩ2 :=
      mem_powersetIn_iff.mpr ⟨fun α hα ↦ hA₀Sub (ZFSet.mem_sep.mp hα).1, hA₁M⟩
    refine ⟨A₁, hA₁P, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hn, hA₁P⟩,
      ⟨n, hnM⟩, ⟨A₁, hA₁M⟩, ⟨A₀, hA₀M⟩, ⟨Δ, hΔM⟩, hn, rfl,
      hA₀Eq ▸ isFunc_pair_zfApp_mem hA₀famFunc hn, hΔEq ▸ isFunc_pair_zfApp_mem hΔfamFunc hn,
      fun α ↦ ?_⟩⟩
    simp only [A₁, ZFSet.mem_sep]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨hα, h⟩ ↦ ⟨hα, hα, h⟩⟩
  obtain ⟨A₁fam, hA₁famM, hA₁famFunc, hA₁famR⟩ := hM.exists_choice_func hωM hPΩ2M hRA1M hRA1Tot
  have hA₁Spec : ∀ n ∈ Ω0,
      ZFSet.zfApp A₁fam n ⊆ ZFSet.zfApp A₀fam n ∧
      ∀ α ∈ ZFSet.zfApp A₀fam n,
        (α ∈ ZFSet.zfApp A₁fam n ↔
          Δall ∩ ZFSet.zfApp Sfam (ZFSet.pair n α) = ZFSet.zfApp Δfam n) := by
    intro n hn
    obtain ⟨_, n', A₁', A₀', Δ', _, hrEq, hA₀', hΔ', hiff⟩ :=
      ZFSet.mem_sep.mp (hA₁famR n _ (isFunc_pair_zfApp_mem hA₁famFunc hn))
    obtain ⟨en, eA1⟩ := ZFSet.pair_injective hrEq
    have eA₀ : A₀'.1 = ZFSet.zfApp A₀fam n :=
      (zfApp_eq_of_isPartialFunc hA₀famFunc.isPartialFunc (en ▸ hA₀')).symm
    have eΔ : Δ'.1 = ZFSet.zfApp Δfam n :=
      (zfApp_eq_of_isPartialFunc hΔfamFunc.isPartialFunc (en ▸ hΔ')).symm
    have hSub : ZFSet.zfApp A₁fam n ⊆ ZFSet.zfApp A₀fam n := fun α hα ↦ by
      have hαM := htr.mem_of_mem (mem_powersetIn_iff.mp (zfApp_mem_of_isFunc hA₁famFunc hn)).2 hα
      exact eA₀ ▸ ((hiff ⟨α, hαM⟩).mp (eA1 ▸ hα)).1
    refine ⟨hSub, fun α hαA₀ ↦ ?_⟩
    obtain ⟨A₀, Δ, hA₀Eq, hΔEq, hA₀P, _, _, _, _⟩ := hProj n hn
    have hαΩ : α ∈ Ω2 := (mem_powersetIn_iff.mp hA₀P).1 (hA₀Eq ▸ hαA₀)
    have hαM := htr.mem_of_mem hΩ₂M hαΩ
    have hSαP := zfApp_mem_of_isFunc hSfamFunc (ZFSet.pair_mem_prod.mpr ⟨hn, hαΩ⟩)
    have hSαM := (mem_powersetIn_iff.mp hSαP).2
    have hInterEq : (∀ z : M, (z.1 ∈ Δall ∧
        ∃ S : M, ZFSet.pair (ZFSet.pair n'.1 α) S.1 ∈ Sfam ∧ z.1 ∈ S.1) ↔ z.1 ∈ Δ'.1) ↔
        Δall ∩ ZFSet.zfApp Sfam (ZFSet.pair n α) = ZFSet.zfApp Δfam n := by
      have hn'Eq : n'.1 = n := en.symm
      rw [hn'Eq, eΔ]
      constructor
      · intro h
        ext z; rw [ZFSet.mem_inter]
        constructor
        · rintro ⟨hzD, hzS⟩
          exact (h ⟨z, htr.mem_of_mem hΔallM hzD⟩).mp ⟨hzD, ⟨_, hSαM⟩,
            isFunc_pair_zfApp_mem hSfamFunc (ZFSet.pair_mem_prod.mpr ⟨hn, hαΩ⟩), hzS⟩
        · intro hzΔ
          have hzM := htr.mem_of_mem (mem_powersetIn_iff.mp (zfApp_mem_of_isFunc hΔfamFunc hn)).2
            hzΔ
          obtain ⟨hzD, S, hmem, hzS⟩ := (h ⟨z, hzM⟩).mpr hzΔ
          have hSEq : S.1 = ZFSet.zfApp Sfam (ZFSet.pair n α) :=
            (zfApp_eq_of_isPartialFunc hSfamFunc.isPartialFunc hmem).symm
          exact ⟨hzD, hSEq ▸ hzS⟩
      · intro hEq z
        rw [← hEq, ZFSet.mem_inter]
        constructor
        · rintro ⟨hzD, S, hmem, hzS⟩
          have hSEq : S.1 = ZFSet.zfApp Sfam (ZFSet.pair n α) :=
            (zfApp_eq_of_isPartialFunc hSfamFunc.isPartialFunc hmem).symm
          exact ⟨hzD, hSEq ▸ hzS⟩
        · rintro ⟨hzD, hzS⟩
          exact ⟨hzD, ⟨_, hSαM⟩,
            isFunc_pair_zfApp_mem hSfamFunc (ZFSet.pair_mem_prod.mpr ⟨hn, hαΩ⟩), hzS⟩
    have h1 := hiff ⟨α, hαM⟩
    rw [← eA1, eA₀] at h1
    rw [h1, and_iff_right hαA₀, hInterEq]
  refine ⟨A₁fam, hA₁famM, Δfam, hΔfamM, hA₁famFunc, hΔfamFunc, fun n hn ↦ ?_,
    fun n hn α hα β hβ hne ↦ ?_, fun n hn α hα ↦ ?_⟩
  · obtain ⟨A₀, Δ, hA₀Eq, hΔEq, hA₀P, hΔP, hA₀Card, _, hDelta⟩ := hProj n hn
    obtain ⟨hA₀Sub, hA₀M⟩ := mem_powersetIn_iff.mp hA₀P
    obtain ⟨hΔSub, hΔM⟩ := mem_powersetIn_iff.mp hΔP
    have hA₁P := zfApp_mem_of_isFunc hA₁famFunc hn
    obtain ⟨hA₁Sub, hA₁M⟩ := mem_powersetIn_iff.mp hA₁P
    obtain ⟨Sn, hSnM, hSnFunc, hSnApp⟩ :=
      build_slice_func hzf hωM hPΩ2M hSfamM hSfamFunc hn hA₀M hA₀Sub
    let K := Δall \ Δ
    have hKM : K ∈ M := hrud.sdiff_mem hΔallM hΔM
    have hKInj : ∃ ι ∈ M, ZFSet.IsZFInjection K M.modelOmegaOne.toZFSet ι := by
      obtain ⟨ι, hιM, hι⟩ := hΔallInj
      exact ⟨ZFSet.funcRestrict ι K, hzf.funcRestrict_mem hιM hKM,
        hι.restrict fun z hz ↦ (ZFSet.mem_sdiff.mp hz).1⟩
    let PSn := (A₀.prod PΩ2).sep fun r ↦ ∃ α T S : M,
      r = ZFSet.pair α.1 T.1 ∧ ZFSet.pair α.1 S.1 ∈ Sn ∧
      ∀ z : M, z.1 ∈ T.1 ↔ z.1 ∈ S.1 ∧ z.1 ∉ Δ
    have hPSnM : PSn ∈ M :=
      (StDef.congr (fun xs ↦ by simp only [Function.comp_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]) <|
        StDef.ex <| StDef.ex <| StDef.ex <|
          ((isDef_isPair htr).relabel (![2, 1, 3] : Fin 3 → Fin 4)).and <|
          (stDef_pairMem_const htr ⟨Sn, hSnM⟩ 2 0).and <|
          StDef.all <| (StDef.of_mem 0 2).iff <|
            (StDef.of_mem 0 1).and (StDef.of_mem_const 0 ⟨Δ, hΔM⟩).not).sep_mem
        htr hcomp (hrud.prod_mem hA₀M hPΩ2M)
    have hPSnFunc : ZFSet.IsFunc A₀ PΩ2 PSn := by
      refine ⟨ZFSet.sep_subset, fun α hα ↦ ?_⟩
      have hSP := zfApp_mem_of_isFunc hSnFunc hα
      obtain ⟨hSSub, hSM⟩ := mem_powersetIn_iff.mp hSP
      let T := ZFSet.zfApp Sn α \ Δ
      have hTM : T ∈ M := hrud.sdiff_mem hSM hΔM
      have hTP : T ∈ PΩ2 := mem_powersetIn_iff.mpr
        ⟨fun z hz ↦ hSSub (ZFSet.mem_sdiff.mp hz).1, hTM⟩
      refine ⟨T, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hα, hTP⟩,
          ⟨α, htr.mem_of_mem hA₀M hα⟩, ⟨T, hTM⟩, ⟨_, hSM⟩, rfl, isFunc_pair_zfApp_mem hSnFunc hα,
          fun z ↦ ZFSet.mem_sdiff⟩, fun T' hT' ↦ ?_⟩
      obtain ⟨_, α', T'', S', hr, hmem, hiff⟩ := ZFSet.mem_sep.mp hT'
      obtain ⟨eα, eT⟩ := ZFSet.pair_injective hr
      have hSEq : S'.1 = ZFSet.zfApp Sn α :=
        (zfApp_eq_of_isPartialFunc hSnFunc.isPartialFunc (eα ▸ hmem)).symm
      rw [eT]
      refine ZFSet.ext fun z ↦ ?_
      constructor
      · intro hz
        obtain ⟨hzS, hzNot⟩ := (hiff ⟨z, htr.mem_of_mem T''.2 hz⟩).mp hz
        exact ZFSet.mem_sdiff.mpr ⟨hSEq ▸ hzS, hzNot⟩
      · intro hz
        obtain ⟨hzS, hzNot⟩ := ZFSet.mem_sdiff.mp hz
        exact (hiff ⟨z, htr.mem_of_mem hSM hzS⟩).mpr ⟨hSEq.symm ▸ hzS, hzNot⟩
    have hPSnApp : ∀ α ∈ A₀, ZFSet.zfApp PSn α = ZFSet.zfApp Sn α \ Δ := by
      intro α hα
      obtain ⟨_, α', T', S', hr, hmem, hiff⟩ :=
        ZFSet.mem_sep.mp (isFunc_pair_zfApp_mem hPSnFunc hα)
      obtain ⟨eα, eT⟩ := ZFSet.pair_injective hr
      have hSEq : S'.1 = ZFSet.zfApp Sn α :=
        (zfApp_eq_of_isPartialFunc hSnFunc.isPartialFunc (eα ▸ hmem)).symm
      rw [eT]
      refine ZFSet.ext fun z ↦ ?_
      constructor
      · intro hz
        obtain ⟨hzS, hzNot⟩ := (hiff ⟨z, htr.mem_of_mem T'.2 hz⟩).mp hz
        exact ZFSet.mem_sdiff.mpr ⟨hSEq ▸ hzS, hzNot⟩
      · intro hz
        obtain ⟨hzS, hzNot⟩ := ZFSet.mem_sdiff.mp hz
        have hSM := (mem_powersetIn_iff.mp (zfApp_mem_of_isFunc hSnFunc hα)).2
        exact (hiff ⟨z, htr.mem_of_mem hSM hzS⟩).mpr ⟨hSEq.symm ▸ hzS, hzNot⟩
    have hPSnDisj : ∀ α ∈ A₀, ∀ β ∈ A₀, α ≠ β → ZFSet.zfApp PSn α ∩ ZFSet.zfApp PSn β = ∅ := by
      intro α hα β hβ hne
      rw [hPSnApp α hα, hPSnApp β hβ, hSnApp α hα, hSnApp β hβ]
      refine ZFSet.ext fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ (ZFSet.notMem_empty z hz).elim⟩
      obtain ⟨hz1, hz2⟩ := ZFSet.mem_inter.mp hz
      obtain ⟨hzS1, hzNotΔ⟩ := ZFSet.mem_sdiff.mp hz1
      exact (hzNotΔ (hDelta α hα β hβ hne ▸
        ZFSet.mem_inter.mpr ⟨hzS1, (ZFSet.mem_sdiff.mp hz2).1⟩)).elim
    obtain ⟨hBadM, hBadInj⟩ := bad_hitting_inj_omegaOne hM hA₀M hPSnM hKM hPSnFunc hPSnDisj hKInj
    have hDiffEq : ZFSet.zfApp A₁fam n = A₀ \ A₀.sep (fun α ↦ ZFSet.zfApp PSn α ∩ K ≠ ∅) := by
      ext α; rw [ZFSet.mem_sdiff, ZFSet.mem_sep]
      constructor
      · intro hα
        have hαA₀ : α ∈ A₀ := hA₀Eq ▸ (hA₁Spec n hn).1 hα
        refine ⟨hαA₀, fun ⟨_, hne⟩ ↦ hne ?_⟩
        have hInt := (hA₁Spec n hn).2 α (hA₀Eq.symm ▸ hαA₀) |>.mp hα
        rw [hΔEq] at hInt
        rw [hPSnApp α hαA₀, hSnApp α hαA₀]
        refine ZFSet.ext fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ (ZFSet.notMem_empty z hz).elim⟩
        obtain ⟨hzP, hzK⟩ := ZFSet.mem_inter.mp hz
        obtain ⟨hzS, hzNotΔ⟩ := ZFSet.mem_sdiff.mp hzP
        obtain ⟨hzΔall, _⟩ := ZFSet.mem_sdiff.mp hzK
        exact (hzNotΔ (hInt ▸ ZFSet.mem_inter.mpr ⟨hzΔall, hzS⟩)).elim
      · rintro ⟨hαA₀, hNotBad⟩
        rw [← hA₀Eq] at hαA₀
        refine ((hA₁Spec n hn).2 α hαA₀).mpr ?_
        rw [hΔEq]
        refine ZFSet.ext fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
        · obtain ⟨hzΔall, hzS⟩ := ZFSet.mem_inter.mp hz
          by_contra hzNotΔ
          apply hNotBad
          refine ⟨hA₀Eq ▸ hαA₀, fun hEmp ↦ ?_⟩
          have hzMem : z ∈ ZFSet.zfApp PSn α ∩ K := by
            rw [hPSnApp α (hA₀Eq ▸ hαA₀), hSnApp α (hA₀Eq ▸ hαA₀)]
            exact ZFSet.mem_inter.mpr ⟨ZFSet.mem_sdiff.mpr ⟨hzS, hzNotΔ⟩,
              ZFSet.mem_sdiff.mpr ⟨hzΔall, hzNotΔ⟩⟩
          rw [hEmp] at hzMem; exact ZFSet.notMem_empty z hzMem
        · have hzΔall : z ∈ Δall := ZFSet.mem_sUnion.mpr
            ⟨Δ, ZFSet.mem_ran_iff.mpr ⟨n, hΔEq ▸ isFunc_pair_zfApp_mem hΔfamFunc hn⟩, hz⟩
          have hSαSub : Δ ⊆ ZFSet.zfApp Sfam (ZFSet.pair n α) := by
            have hUnb := unbounded_of_hasModelEquinumerous_omegaTwo hM hA₀M hA₀Sub hA₀Card
            obtain ⟨β, hβA₀, hαβ⟩ := hUnb α (hA₀Sub (hA₀Eq ▸ hαA₀))
            have hne : α ≠ β := fun hEq ↦ ZFSet.mem_irrefl α (hEq ▸ hαβ)
            rw [← hDelta α (hA₀Eq ▸ hαA₀) β hβA₀ hne]
            exact fun w hw ↦ (ZFSet.mem_inter.mp hw).1
          exact ZFSet.mem_inter.mpr ⟨hzΔall, hSαSub hz⟩
    have hA₁Unb := unbounded_sdiff_of_inj_omegaOne hM hA₀M hBadM hA₀Sub
      (unbounded_of_hasModelEquinumerous_omegaTwo hM hA₀M hA₀Sub hA₀Card) hBadInj
    rw [← hDiffEq] at hA₁Unb
    exact hasModelEquinumerous_omegaTwo_of_unbounded hM hA₁M hA₁Sub hA₁Unb
  · obtain ⟨_, _, hA₀Eq, hΔEq, _, _, _, _, hDelta⟩ := hProj n hn
    exact hΔEq ▸ hDelta α (hA₀Eq ▸ (hA₁Spec n hn).1 hα) β (hA₀Eq ▸ (hA₁Spec n hn).1 hβ) hne
  · exact ((hA₁Spec n hn).2 α ((hA₁Spec n hn).1 hα)).mp hα

/-- Extracts the fixed-`n` slice `vDotFam n : A × ω → PNice` inside `M` from `vDotAll`. -/
theorem build_restricted_vDotFam {M : ZFClass.{u}} (hM : M.IsZFCModel)
    (hΩ₂M : M.modelOmegaTwo.toZFSet ∈ M)
    {vDotAll : ZFSet.{u}} (hvDotAllM : vDotAll ∈ M)
    (hvDotAllFunc : ZFSet.IsFunc
      (((Ordinal.omega0.toZFSet.prod M.modelOmegaTwo.toZFSet).prod Ordinal.omega0.toZFSet))
      (M.powersetIn ((checkNameOmegaSet.{u}).prod (cohenPSet M))) vDotAll)
    {n : ZFSet.{u}} (hnω : n ∈ Ordinal.omega0.toZFSet) {A : ZFSet.{u}} (hAM : A ∈ M)
    (hASub : A ⊆ M.modelOmegaTwo.toZFSet) :
    ∃ fn ∈ M,
      ZFSet.IsFunc (A.prod Ordinal.omega0.toZFSet)
        (M.powersetIn ((checkNameOmegaSet.{u}).prod (cohenPSet M))) fn ∧
      ∀ α ∈ A, ∀ l ∈ Ordinal.omega0.toZFSet,
        ZFSet.zfApp fn (ZFSet.pair α l) = ZFSet.zfApp vDotAll (ZFSet.pair (ZFSet.pair n α) l) := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass
  let hrud := hzf.isRudimentaryClosed; let hcomp := hzf.satisfiesComprehension
  have hωM := hzf.stOmg0_toZFSet_mem
  obtain ⟨hPM, _⟩ := cohenPSet_mem_and_cohenLeSet_mem hzf hΩ₂M
  let PNice := M.powersetIn ((checkNameOmegaSet.{u}).prod (cohenPSet M))
  have hPNiceM : PNice ∈ M :=
    hzf.powersetIn_mem (hrud.prod_mem (checkNameOmegaSet_mem_and_bij hzf).1 hPM)
  have hnM := htr.mem_of_mem hωM hnω
  let Xω := A.prod Ordinal.omega0.toZFSet
  let fn := (Xω.prod PNice).sep fun r ↦ ∃ α l p τ : M,
    α.1 ∈ A ∧ l.1 ∈ Ordinal.omega0.toZFSet ∧ r = ZFSet.pair p.1 τ.1 ∧
    p.1 = ZFSet.pair α.1 l.1 ∧ ZFSet.pair (ZFSet.pair (ZFSet.pair n α.1) l.1) τ.1 ∈ vDotAll
  have hfnM : fn ∈ M :=
    (StDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]) <|
      StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <|
        (StDef.of_mem_const 3 ⟨A, hAM⟩).and <|
        (StDef.of_mem_const 2 ⟨Ordinal.omega0.toZFSet, hωM⟩).and <|
        ((isDef_isPair htr).relabel (![1, 0, 4] : Fin 3 → Fin 5)).and <|
        ((isDef_isPair htr).relabel (![3, 2, 1] : Fin 3 → Fin 5)).and <|
        ((stDef_triplePairMem_const hzf ⟨vDotAll, hvDotAllM⟩).fix ⟨n, hnM⟩).relabel
          ![3, 2, 0]).sep_mem
      htr hcomp (hrud.prod_mem (hrud.prod_mem hAM hωM) hPNiceM)
  have hfnFunc : ZFSet.IsFunc Xω PNice fn := by
    refine ⟨ZFSet.sep_subset, fun u hu ↦ ?_⟩
    obtain ⟨α, hα, l, hl, rfl⟩ := ZFSet.mem_prod.mp hu
    let p₃ := ZFSet.pair (ZFSet.pair n α) l
    have hp₃X₂ := ZFSet.pair_mem_prod.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hnω, hASub hα⟩, hl⟩
    have hτP := zfApp_mem_of_isFunc hvDotAllFunc hp₃X₂
    refine ⟨ZFSet.zfApp vDotAll p₃, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hu, hτP⟩,
        ⟨α, htr.mem_of_mem hAM hα⟩, ⟨l, htr.mem_of_mem hωM hl⟩,
        ⟨ZFSet.pair α l, hrud.pair_mem (htr.mem_of_mem hAM hα) (htr.mem_of_mem hωM hl)⟩,
        ⟨_, (mem_powersetIn_iff.mp hτP).2⟩, hα, hl, rfl, rfl,
        isFunc_pair_zfApp_mem hvDotAllFunc hp₃X₂⟩, fun τ' hτ' ↦ ?_⟩
    obtain ⟨_, α', l', p₁', τ'', _, _, hr, hp₁, hmem⟩ := ZFSet.mem_sep.mp hτ'
    obtain ⟨ep, eτ⟩ := ZFSet.pair_injective hr
    obtain ⟨eα, el⟩ := ZFSet.pair_injective (ep.symm ▸ hp₁)
    rw [← eα, ← el] at hmem
    exact eτ.trans (zfApp_eq_of_isPartialFunc hvDotAllFunc.isPartialFunc hmem).symm
  refine ⟨fn, hfnM, hfnFunc, fun α hα l hl ↦ ?_⟩
  obtain ⟨_, α', l', p₁', τ', _, _, hr, hp₁, hmem⟩ :=
    ZFSet.mem_sep.mp (isFunc_pair_zfApp_mem hfnFunc (ZFSet.pair_mem_prod.mpr ⟨hα, hl⟩))
  obtain ⟨ep, eτ⟩ := ZFSet.pair_injective hr
  obtain ⟨eα, el⟩ := ZFSet.pair_injective (ep.symm ▸ hp₁)
  rw [← eα, ← el] at hmem
  exact eτ.trans (zfApp_eq_of_isPartialFunc hvDotAllFunc.isPartialFunc hmem).symm

/-- Applies `exists_involution_family_of_ch` uniformly across `n ∈ ω` inside `M` to obtain
`Afam ⊆ A₁fam` equipped with `MatchingInvolution`s for distinct indices. -/
theorem extract_involution_Afam {M : ZFClass.{u}} (hM : M.IsZFCModel)
    (hCH : M.HasModelContinuumEq M.modelOmegaOne) (hΩ₂M : M.modelOmegaTwo.toZFSet ∈ M)
    {A₁fam Sfam Δfam vDotAll : ZFSet.{u}}
    (hA₁famM : A₁fam ∈ M) (hSfamM : Sfam ∈ M) (hΔfamM : Δfam ∈ M) (hvDotAllM : vDotAll ∈ M)
    (hA₁famFunc : ZFSet.IsFunc Ordinal.omega0.toZFSet (M.powersetIn M.modelOmegaTwo.toZFSet) A₁fam)
    (hA₁Card : ∀ n ∈ Ordinal.omega0.toZFSet,
      M.HasModelEquinumerous (ZFSet.zfApp A₁fam n) M.modelOmegaTwo.toZFSet)
    (hSfamFunc : ZFSet.IsFunc (Ordinal.omega0.toZFSet.prod M.modelOmegaTwo.toZFSet)
      (M.powersetIn M.modelOmegaTwo.toZFSet) Sfam)
    (hSfamCnt : ∀ n ∈ Ordinal.omega0.toZFSet, ∀ α ∈ M.modelOmegaTwo.toZFSet,
      M.IsModelCountable (ZFSet.zfApp Sfam (ZFSet.pair n α)))
    (hΔfamFunc : ZFSet.IsFunc Ordinal.omega0.toZFSet (M.powersetIn M.modelOmegaTwo.toZFSet) Δfam)
    (hDelta : ∀ n ∈ Ordinal.omega0.toZFSet,
      ∀ α ∈ ZFSet.zfApp A₁fam n, ∀ β ∈ ZFSet.zfApp A₁fam n, α ≠ β →
        ZFSet.zfApp Sfam (ZFSet.pair n α) ∩ ZFSet.zfApp Sfam (ZFSet.pair n β) =
          ZFSet.zfApp Δfam n)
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
    ∃ Afam ∈ M, ZFSet.IsFunc Ordinal.omega0.toZFSet (M.powersetIn M.modelOmegaTwo.toZFSet) Afam ∧
      (∀ n ∈ Ordinal.omega0.toZFSet, ZFSet.zfApp Afam n ⊆ ZFSet.zfApp A₁fam n) ∧
      (∀ n ∈ Ordinal.omega0.toZFSet,
        M.HasModelEquinumerous (ZFSet.zfApp Afam n) M.modelOmegaTwo.toZFSet) ∧
      (∀ (n : ℕ) (α β : OmegaTwoIdx M),
        α.1 ∈ ZFSet.zfApp Afam (n : Ordinal.{u}).toZFSet →
        β.1 ∈ ZFSet.zfApp Afam (n : Ordinal.{u}).toZFSet →
        α ≠ β →
        Nonempty (MatchingInvolution M
          (ZFSet.zfApp Sfam (ZFSet.pair (n : Ordinal.{u}).toZFSet α.1))
          (ZFSet.zfApp Sfam (ZFSet.pair (n : Ordinal.{u}).toZFSet β.1))
          (ZFSet.zfApp Δfam (n : Ordinal.{u}).toZFSet) (vDotFam n) α.1 β.1)) := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass
  let hrud := hzf.isRudimentaryClosed; let hcomp := hzf.satisfiesComprehension
  have hωM := hzf.stOmg0_toZFSet_mem
  obtain ⟨hPM, _⟩ := cohenPSet_mem_and_cohenLeSet_mem hzf hΩ₂M
  let Ω0 := Ordinal.omega0.toZFSet; let Ω2 := M.modelOmegaTwo.toZFSet
  let PΩ2 := M.powersetIn Ω2
  have hPΩ2M : PΩ2 ∈ M := hzf.powersetIn_mem hΩ₂M
  let BijΩ2 := (M.funcSpaceIn Ω2 Ω2).sep (ZFSet.IsZFBijection Ω2 Ω2)
  have hBijΩ2M : BijΩ2 ∈ M :=
    ((((isDef_isBij htr).fix ⟨Ω2, hΩ₂M⟩).fix ⟨Ω2, hΩ₂M⟩).congr fun _ ↦ Iff.rfl).sep_mem
      htr hcomp (hzf.funcSpaceIn_mem hΩ₂M hΩ₂M)
  let hEquivDef := stDef_hasModelEquinumerous_omegaTwo hzf hΩ₂M
  let hSfamAppDef := stDef_pairPairMem_const hzf ⟨Sfam, hSfamM⟩
  let hVAllAppDef := stDef_triplePairMem_const hzf ⟨vDotAll, hvDotAllM⟩
  have hPermLiftDef : M.StDef 3 (fun xs ↦
      ∀ c q : M, ZFSet.pair c.1 q.1 ∈ (xs 1).1 ↔
        q.1 ∈ cohenPSet M ∧ ∃ p : M, ZFSet.pair c.1 p.1 ∈ (xs 2).1 ∧
          (∀ β b : M, ZFSet.pair β.1 b.1 ∈ q.1 ↔
            ∃ a : M, ZFSet.pair a.1 β.1 ∈ (xs 0).1 ∧ ZFSet.pair a.1 b.1 ∈ p.1)) :=
    StDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]) <|
      StDef.all <| StDef.all <|
        ((isDef_pairMem htr).relabel (![1, 0, 3] : Fin 3 → Fin 5)).iff <|
        (StDef.of_mem_const 0 ⟨cohenPSet M, hPM⟩).and <|
        StDef.ex <|
          ((isDef_pairMem htr).relabel (![2, 0, 5] : Fin 3 → Fin 6)).and <|
          StDef.all <| StDef.all <|
            ((isDef_pairMem htr).relabel (![1, 0, 3] : Fin 3 → Fin 8)).iff <|
            StDef.ex <|
              ((isDef_pairMem htr).relabel (![0, 2, 6] : Fin 3 → Fin 9)).and
              ((isDef_pairMem htr).relabel (![0, 1, 3] : Fin 3 → Fin 9))
  let RC := (Ω0.prod PΩ2).sep fun r ↦ ∃ n C A₁ Δ : M,
    n.1 ∈ Ω0 ∧ r = ZFSet.pair n.1 C.1 ∧ ZFSet.pair n.1 A₁.1 ∈ A₁fam ∧
    ZFSet.pair n.1 Δ.1 ∈ Δfam ∧
    (∀ α : M, α.1 ∈ C.1 → α.1 ∈ A₁.1) ∧
    M.HasModelEquinumerous C.1 Ω2 ∧
    ∀ α β : M, α.1 ∈ C.1 → β.1 ∈ C.1 → α.1 ≠ β.1 →
      ∃ g Sα Sβ : M, g.1 ∈ BijΩ2 ∧
        ZFSet.pair (ZFSet.pair n.1 α.1) Sα.1 ∈ Sfam ∧
        ZFSet.pair (ZFSet.pair n.1 β.1) Sβ.1 ∈ Sfam ∧
        (∀ a b : M, ZFSet.pair a.1 b.1 ∈ g.1 → ZFSet.pair b.1 a.1 ∈ g.1) ∧
        (∀ x y : M, ZFSet.pair x.1 y.1 ∈ g.1 → (x.1 ∈ Sα.1 ↔ y.1 ∈ Sβ.1)) ∧
        (∀ x : M, x.1 ∈ Δ.1 → ZFSet.pair x.1 x.1 ∈ g.1) ∧
        ∀ l vα vβ : M, l.1 ∈ Ω0 →
          ZFSet.pair (ZFSet.pair (ZFSet.pair n.1 α.1) l.1) vα.1 ∈ vDotAll →
          ZFSet.pair (ZFSet.pair (ZFSet.pair n.1 β.1) l.1) vβ.1 ∈ vDotAll →
          ∀ c q : M, ZFSet.pair c.1 q.1 ∈ vβ.1 ↔
            q.1 ∈ cohenPSet M ∧ ∃ p : M, ZFSet.pair c.1 p.1 ∈ vα.1 ∧
              ∀ γ b : M, ZFSet.pair γ.1 b.1 ∈ q.1 ↔
                ∃ a : M, ZFSet.pair a.1 γ.1 ∈ g.1 ∧ ZFSet.pair a.1 b.1 ∈ p.1
  have hRCM : RC ∈ M :=
    (StDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Ne.eq_def, Subtype.ext_iff]; rfl) <|
      StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <|
        (StDef.of_mem_const 3 ⟨Ω0, hωM⟩).and <|
        ((isDef_isPair htr).relabel (![3, 2, 4] : Fin 3 → Fin 5)).and <|
        (stDef_pairMem_const htr ⟨A₁fam, hA₁famM⟩ 3 1).and <|
        (stDef_pairMem_const htr ⟨Δfam, hΔfamM⟩ 3 0).and <|
        (StDef.all ((StDef.of_mem 0 3).imp (StDef.of_mem 0 2))).and <|
        (hEquivDef.relabel (![2] : Fin 1 → Fin 5)).and <|
        StDef.all <| StDef.all <|
          (StDef.of_mem 1 4).imp <| (StDef.of_mem 0 4).imp <| (StDef.of_eq 1 0).not.imp <|
          StDef.ex <| StDef.ex <| StDef.ex <|
            (StDef.of_mem_const 2 ⟨BijΩ2, hBijΩ2M⟩).and <|
            (hSfamAppDef.relabel (![8, 4, 1] : Fin 3 → Fin 10)).and <|
            (hSfamAppDef.relabel (![8, 3, 0] : Fin 3 → Fin 10)).and <|
            (StDef.all <| StDef.all <|
              ((isDef_pairMem htr).relabel (![1, 0, 4] : Fin 3 → Fin 12)).imp
              ((isDef_pairMem htr).relabel (![0, 1, 4] : Fin 3 → Fin 12))).and <|
            (StDef.all <| StDef.all <|
              ((isDef_pairMem htr).relabel (![1, 0, 4] : Fin 3 → Fin 12)).imp
              ((StDef.of_mem 1 3).iff (StDef.of_mem 0 2))).and <|
            (StDef.all ((StDef.of_mem 0 6).imp
              ((isDef_pairMem htr).relabel (![0, 0, 3] : Fin 3 → Fin 11)))).and <|
            StDef.all <| StDef.all <| StDef.all <|
              (StDef.of_mem_const 2 ⟨Ω0, hωM⟩).imp <|
              (hVAllAppDef.relabel (![11, 7, 2, 1] : Fin 4 → Fin 13)).imp <|
              (hVAllAppDef.relabel (![11, 6, 2, 0] : Fin 4 → Fin 13)).imp <|
              (hPermLiftDef.relabel (![5, 0, 1] : Fin 3 → Fin 13))).sep_mem
      htr hcomp (hrud.prod_mem hωM hPΩ2M)
  have hPermZFGraph : ∀ (σ : ModelOmegaTwoPerm M) (p r : ZFSet.{u}),
      p ∈ cohenPSet M → r ∈ cohenPSet M →
      (r = permZF σ.perm p ↔
        ∀ γ b : M, ZFSet.pair γ.1 b.1 ∈ r ↔
          ∃ a : M, ZFSet.pair a.1 γ.1 ∈ σ.graph ∧ ZFSet.pair a.1 b.1 ∈ p) := by
    intro σ p r hpP hrP
    obtain ⟨p₀, rfl⟩ := (mem_cohenPSet_iff hzf hΩ₂M).mp hpP
    obtain ⟨r₀, rfl⟩ := (mem_cohenPSet_iff hzf hΩ₂M).mp hrP
    rw [permZF_toZFSet, CohenCond.toZFSet_injective.eq_iff]
    constructor
    · rintro rfl γ b
      rw [CohenCond.mem_toZFSet_iff]
      constructor
      · rintro ⟨x, hm, hpair⟩
        obtain ⟨hγEq, eb⟩ := ZFSet.pair_injective hpair
        rw [CohenCond.mem_permLiftCond_graph] at hm
        exact ⟨⟨(σ.perm.symm x.1).1, htr.mem_of_mem hΩ₂M (σ.perm.symm x.1).2⟩,
          hγEq ▸ (σ.mem_graph_iff (σ.perm.symm x.1) x.1).mpr (σ.perm.apply_symm_apply x.1),
          (CohenCond.mem_toZFSet_iff (p := p₀)).mpr ⟨(σ.perm.symm x.1, x.2), hm, eb ▸ rfl⟩⟩
      · rintro ⟨a, haγ, hap⟩
        obtain ⟨x, hm, hpair⟩ := (CohenCond.mem_toZFSet_iff (p := p₀)).mp hap
        obtain ⟨ea, eb⟩ := ZFSet.pair_injective hpair
        have hγΩ := (ZFSet.pair_mem_prod.mp (σ.isZFBijection.1.1 (ea ▸ haγ))).2
        have hsym : σ.perm.symm ⟨γ.1, hγΩ⟩ = x.1 :=
          (Equiv.symm_apply_eq σ.perm).mpr ((σ.mem_graph_iff x.1 ⟨γ.1, hγΩ⟩).mp (ea ▸ haγ)).symm
        exact ⟨(⟨γ.1, hγΩ⟩, x.2), by rw [CohenCond.mem_permLiftCond_graph]; exact hsym ▸ hm,
          eb ▸ rfl⟩
    · intro hiff
      ext ⟨γ, b⟩; rw [CohenCond.mem_permLiftCond_graph]
      have h1 := hiff ⟨γ.1, htr.mem_of_mem hΩ₂M γ.2⟩ ⟨boolToZF b, by
        cases b <;> [exact hrud.empty_mem; exact hrud.singleton_mem hrud.empty_mem]⟩
      rw [CohenCond.mem_toZFSet_iff] at h1
      constructor
      · intro hm
        obtain ⟨a, haγ, hap⟩ := h1.mp ⟨(γ, b), hm, rfl⟩
        obtain ⟨x, hm', hpair⟩ := (CohenCond.mem_toZFSet_iff (p := p₀)).mp hap
        obtain ⟨ea, eb⟩ := ZFSet.pair_injective hpair
        have hsym : σ.perm.symm γ = x.1 :=
          (Equiv.symm_apply_eq σ.perm).mpr ((σ.mem_graph_iff x.1 γ).mp (ea ▸ haγ)).symm
        exact hsym ▸ (boolToZF_injective eb.symm) ▸ hm'
      · intro hm
        obtain ⟨x, hm', hpair⟩ := h1.mpr
          ⟨⟨(σ.perm.symm γ).1, htr.mem_of_mem hΩ₂M (σ.perm.symm γ).2⟩,
           (σ.mem_graph_iff (σ.perm.symm γ) γ).mpr (σ.perm.apply_symm_apply γ),
           (CohenCond.mem_toZFSet_iff (p := p₀)).mpr ⟨(σ.perm.symm γ, b), hm, rfl⟩⟩
        obtain ⟨eγ, eb⟩ := ZFSet.pair_injective hpair
        exact (Subtype.ext eγ.symm : x.1 = γ) ▸ (boolToZF_injective eb.symm) ▸ hm'
  have hRCTot : ∀ n ∈ Ω0, ∃ C ∈ PΩ2, ZFSet.pair n C ∈ RC := by
    intro n hn
    have hnM := htr.mem_of_mem hωM hn
    obtain ⟨hA₁Sub, hA₁M⟩ := mem_powersetIn_iff.mp (zfApp_mem_of_isFunc hA₁famFunc hn)
    obtain ⟨hΔSub, hΔM⟩ := mem_powersetIn_iff.mp (zfApp_mem_of_isFunc hΔfamFunc hn)
    let A₁ := ZFSet.zfApp A₁fam n; let Δn := ZFSet.zfApp Δfam n
    obtain ⟨Sn, hSnM, hSnFunc, hSnApp⟩ :=
      build_slice_func hzf hωM hPΩ2M hSfamM hSfamFunc hn hA₁M hA₁Sub
    obtain ⟨vn, hvnM, hvnFunc, hvnApp⟩ :=
      build_restricted_vDotFam hM hΩ₂M hvDotAllM hvDotAllFunc hn hA₁M hA₁Sub
    obtain ⟨C, hCM, hCSubA₁, hCCard, hInv⟩ := exists_involution_family_of_ch hM hCH hA₁M
      (hA₁Card n hn) hSnM hSnFunc
      (fun α hα ↦ by rw [hSnApp α hα]; exact hSfamCnt n hn α (hA₁Sub hα))
      hΔM (fun α hα β hβ hne ↦ by
        rw [hSnApp α hα, hSnApp β hβ]; exact hDelta n hn α hα β hβ hne)
      hvnM hvnFunc
      (fun α hα l hl ↦ by
        rw [hvnApp α hα l hl]
        exact (mem_powersetIn_iff.mp (zfApp_mem_of_isFunc hvDotAllFunc
          (ZFSet.pair_mem_prod.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hn, hA₁Sub hα⟩, hl⟩))).1)
      (fun α hα l hl ↦ by
        rw [hvnApp α hα l hl, hSnApp α hα]
        exact hvDotAllSupp n hn α (hA₁Sub hα) l hl)
    have hCP : C ∈ PΩ2 := mem_powersetIn_iff.mpr ⟨hCSubA₁.trans hA₁Sub, hCM⟩
    refine ⟨C, hCP, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hn, hCP⟩,
      ⟨n, hnM⟩, ⟨C, hCM⟩, ⟨A₁, hA₁M⟩, ⟨Δn, hΔM⟩, hn, rfl, isFunc_pair_zfApp_mem hA₁famFunc hn,
      isFunc_pair_zfApp_mem hΔfamFunc hn, fun α hα ↦ hCSubA₁ hα, hCCard,
      fun α β hαC hβC hne ↦ ?_⟩⟩
    obtain ⟨σ⟩ := hInv α.1 hαC β.1 hβC hne
    have hαA₁ : α.1 ∈ A₁ := hCSubA₁ hαC; have hβA₁ : β.1 ∈ A₁ := hCSubA₁ hβC
    have hαΩ := hA₁Sub hαA₁; have hβΩ := hA₁Sub hβA₁
    let Sα := ZFSet.zfApp Sfam (ZFSet.pair n α.1); let Sβ := ZFSet.zfApp Sfam (ZFSet.pair n β.1)
    have hSαM := (mem_powersetIn_iff.mp (zfApp_mem_of_isFunc hSfamFunc
      (ZFSet.pair_mem_prod.mpr ⟨hn, hαΩ⟩))).2
    have hSβM := (mem_powersetIn_iff.mp (zfApp_mem_of_isFunc hSfamFunc
      (ZFSet.pair_mem_prod.mpr ⟨hn, hβΩ⟩))).2
    have hgBij : σ.perm.graph ∈ BijΩ2 := ZFSet.mem_sep.mpr
      ⟨mem_funcSpaceIn_iff.mpr ⟨σ.perm.graph_mem, σ.perm.isZFBijection.1⟩, σ.perm.isZFBijection⟩
    refine ⟨⟨σ.perm.graph, σ.perm.graph_mem⟩, ⟨Sα, hSαM⟩, ⟨Sβ, hSβM⟩, hgBij,
      isFunc_pair_zfApp_mem hSfamFunc (ZFSet.pair_mem_prod.mpr ⟨hn, hαΩ⟩),
      isFunc_pair_zfApp_mem hSfamFunc (ZFSet.pair_mem_prod.mpr ⟨hn, hβΩ⟩),
      fun a b hab ↦ ?_, fun x y hxy ↦ ?_, fun x hxΔ ↦ ?_, fun l vα vβ hl hvα hvβ c q ↦ ?_⟩
    · have haΩ := (ZFSet.pair_mem_prod.mp (σ.perm.isZFBijection.1.1 hab)).1
      have hbΩ := (ZFSet.pair_mem_prod.mp (σ.perm.isZFBijection.1.1 hab)).2
      have hApp := (σ.perm.mem_graph_iff ⟨a.1, haΩ⟩ ⟨b.1, hbΩ⟩).mp hab
      exact (σ.perm.mem_graph_iff ⟨b.1, hbΩ⟩ ⟨a.1, haΩ⟩).mpr (hApp ▸ σ.involutive ⟨a.1, haΩ⟩)
    · have hxΩ := (ZFSet.pair_mem_prod.mp (σ.perm.isZFBijection.1.1 hxy)).1
      have hyΩ := (ZFSet.pair_mem_prod.mp (σ.perm.isZFBijection.1.1 hxy)).2
      have hApp : (σ.perm.perm ⟨x.1, hxΩ⟩).1 = y.1 :=
        congrArg Subtype.val ((σ.perm.mem_graph_iff ⟨x.1, hxΩ⟩ ⟨y.1, hyΩ⟩).mp hxy)
      have hms := σ.maps_supp ⟨x.1, hxΩ⟩
      change x.1 ∈ ZFSet.zfApp Sfam (ZFSet.pair n α.1) ↔
        y.1 ∈ ZFSet.zfApp Sfam (ZFSet.pair n β.1)
      rw [← hSnApp α.1 hαA₁, ← hSnApp β.1 hβA₁, ← hApp]
      exact hms
    · exact (σ.perm.mem_graph_iff ⟨x.1, hΔSub hxΔ⟩ ⟨x.1, hΔSub hxΔ⟩).mpr
        (σ.fixes_root ⟨x.1, hΔSub hxΔ⟩ hxΔ)
    · have hvαEq : vα.1 = ZFSet.zfApp vn (ZFSet.pair α.1 l.1) := by
        rw [hvnApp α.1 hαA₁ l.1 hl]
        exact (zfApp_eq_of_isPartialFunc hvDotAllFunc.isPartialFunc hvα).symm
      have hvβEq : vβ.1 = ZFSet.zfApp vn (ZFSet.pair β.1 l.1) := by
        rw [hvnApp β.1 hβA₁ l.1 hl]
        exact (zfApp_eq_of_isPartialFunc hvDotAllFunc.isPartialFunc hvβ).symm
      have hLift := σ.lifts_names l.1 hl
      rw [← hvαEq, ← hvβEq] at hLift
      have hvαSub : vα.1 ⊆ (checkNameOmegaSet.{u}).prod (cohenPSet M) := by
        rw [hvαEq, hvnApp α.1 hαA₁ l.1 hl]
        exact (mem_powersetIn_iff.mp (zfApp_mem_of_isFunc hvDotAllFunc
          (ZFSet.pair_mem_prod.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hn, hαΩ⟩, hl⟩))).1
      rw [← hLift, pair_mem_permLiftName_iff]
      constructor
      · rintro ⟨c₀, p, hcp, hcEq, hqEq⟩
        have hcpProd := ZFSet.pair_mem_prod.mp (hvαSub hcp)
        obtain ⟨k, rfl⟩ := (mem_checkNameOmegaSet_iff c₀).mp hcpProd.1
        rw [permLiftName_checkName] at hcEq
        have hqP : q.1 ∈ cohenPSet M := by
          rw [hqEq, permZF_mem_cohenPSet_iff hzf hΩ₂M]; exact hcpProd.2
        have hcM : ZFSet.pair c.1 p ∈ vα.1 := by rw [hcEq]; exact hcp
        exact ⟨hqP, ⟨p, htr.mem_of_mem hPM hcpProd.2⟩, hcM,
          (hPermZFGraph σ.perm p q.1 hcpProd.2 hqP).mp hqEq⟩
      · rintro ⟨hqP, p, hcp, hqiff⟩
        have hcpProd := ZFSet.pair_mem_prod.mp (hvαSub hcp)
        obtain ⟨k, hcEqk⟩ := (mem_checkNameOmegaSet_iff c.1).mp hcpProd.1
        have hcp' : ZFSet.pair (ZFSet.checkName ∅ (k : Ordinal.{u}).toZFSet) p.1 ∈ vα.1 := by
          rw [← hcEqk]; exact hcp
        exact ⟨ZFSet.checkName ∅ (k : Ordinal.{u}).toZFSet, p.1, hcp',
          hcEqk.trans (permLiftName_checkName σ.perm.perm _).symm,
          (hPermZFGraph σ.perm p.1 q.1 hcpProd.2 hqP).mpr hqiff⟩
  obtain ⟨Afam, hAfamM, hAfamFunc, hAfamR⟩ := hM.exists_choice_func hωM hPΩ2M hRCM hRCTot
  refine ⟨Afam, hAfamM, hAfamFunc, fun n hn α hα ↦ ?_, fun n hn ↦ ?_, fun n α β hα hβ hne ↦ ?_⟩
  · obtain ⟨_, n', C', A₁', _, _, hr, hA₁', _, hSub, _, _⟩ :=
      ZFSet.mem_sep.mp (hAfamR n _ (isFunc_pair_zfApp_mem hAfamFunc hn))
    obtain ⟨en, eC⟩ := ZFSet.pair_injective hr
    have hA₁Eq : A₁'.1 = ZFSet.zfApp A₁fam n :=
      (zfApp_eq_of_isPartialFunc hA₁famFunc.isPartialFunc (en ▸ hA₁')).symm
    rw [← hA₁Eq]
    exact hSub ⟨α, htr.mem_of_mem (mem_powersetIn_iff.mp (zfApp_mem_of_isFunc hAfamFunc hn)).2 hα⟩
      (eC ▸ hα)
  · obtain ⟨_, _, C', _, _, _, hr, _, _, _, hCard, _⟩ :=
      ZFSet.mem_sep.mp (hAfamR n _ (isFunc_pair_zfApp_mem hAfamFunc hn))
    exact (ZFSet.pair_injective hr).2 ▸ hCard
  · let nZ := (n : Ordinal.{u}).toZFSet
    have hnω : nZ ∈ Ω0 := nat_toZFSet_mem_omega0 n
    have hnM := htr.mem_of_mem hωM hnω
    obtain ⟨_, n', C', _, Δ', _, hr, _, hΔ', _, _, hPairs⟩ :=
      ZFSet.mem_sep.mp (hAfamR nZ _ (isFunc_pair_zfApp_mem hAfamFunc hnω))
    obtain ⟨en, eC⟩ := ZFSet.pair_injective hr
    have hΔEq : Δ'.1 = ZFSet.zfApp Δfam nZ :=
      (zfApp_eq_of_isPartialFunc hΔfamFunc.isPartialFunc (en ▸ hΔ')).symm
    have hαM := htr.mem_of_mem hΩ₂M α.2; have hβM := htr.mem_of_mem hΩ₂M β.2
    obtain ⟨g, Sα, Sβ, hgBij, hSαMem, hSβMem, hSym, hMap, hFix, hLifts⟩ := hPairs
      ⟨α.1, hαM⟩ ⟨β.1, hβM⟩ (eC ▸ hα) (eC ▸ hβ) (fun hEq ↦ hne (Subtype.ext hEq))
    obtain ⟨hgFunc, hgBij'⟩ := ZFSet.mem_sep.mp hgBij
    have hgM : g.1 ∈ M := (mem_funcSpaceIn_iff.mp hgFunc).1
    let σ : ModelOmegaTwoPerm M := ModelOmegaTwoPerm.ofZFBijection hgM hgBij'
    have hSαEq : Sα.1 = ZFSet.zfApp Sfam (ZFSet.pair nZ α.1) :=
      (zfApp_eq_of_isPartialFunc hSfamFunc.isPartialFunc (en ▸ hSαMem)).symm
    have hSβEq : Sβ.1 = ZFSet.zfApp Sfam (ZFSet.pair nZ β.1) :=
      (zfApp_eq_of_isPartialFunc hSfamFunc.isPartialFunc (en ▸ hSβMem)).symm
    have hInv : ∀ x : OmegaTwoIdx M, σ.perm (σ.perm x) = x := fun x ↦ by
      have hg1 : ZFSet.pair x.1 (σ.perm x).1 ∈ g.1 := (σ.mem_graph_iff x (σ.perm x)).mpr rfl
      have hg2 := hSym ⟨x.1, htr.mem_of_mem hΩ₂M x.2⟩
        ⟨(σ.perm x).1, htr.mem_of_mem hΩ₂M (σ.perm x).2⟩ hg1
      exact (σ.mem_graph_iff (σ.perm x) x).mp hg2
    have hMaps : ∀ x : OmegaTwoIdx M, x.1 ∈ ZFSet.zfApp Sfam (ZFSet.pair nZ α.1) ↔
        (σ.perm x).1 ∈ ZFSet.zfApp Sfam (ZFSet.pair nZ β.1) := fun x ↦ by
      have h1 := hMap ⟨x.1, htr.mem_of_mem hΩ₂M x.2⟩
        ⟨(σ.perm x).1, htr.mem_of_mem hΩ₂M (σ.perm x).2⟩ ((σ.mem_graph_iff x (σ.perm x)).mpr rfl)
      rwa [hSαEq, hSβEq] at h1
    have hFixes : ∀ x : OmegaTwoIdx M, x.1 ∈ ZFSet.zfApp Δfam nZ → σ.perm x = x := fun x hx ↦
      (σ.mem_graph_iff x x).mp (hFix ⟨x.1, htr.mem_of_mem hΩ₂M x.2⟩ (hΔEq ▸ hx))
    refine ⟨⟨σ, hInv, hMaps, hFixes, fun l hl ↦ ?_⟩⟩
    obtain ⟨mOrd, hmLt, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hl
    obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp hmLt
    rw [hvDotFam_app n α k, hvDotFam_app n β k]
    let lZ := (k : Ordinal.{u}).toZFSet
    let vα := ZFSet.zfApp vDotAll (ZFSet.pair (ZFSet.pair nZ α.1) lZ)
    let vβ := ZFSet.zfApp vDotAll (ZFSet.pair (ZFSet.pair nZ β.1) lZ)
    have hpαX₂ := ZFSet.pair_mem_prod.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hnω, α.2⟩, hl⟩
    have hpβX₂ := ZFSet.pair_mem_prod.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hnω, β.2⟩, hl⟩
    have hvαSub := (mem_powersetIn_iff.mp (zfApp_mem_of_isFunc hvDotAllFunc hpαX₂)).1
    have hvαM := (mem_powersetIn_iff.mp (zfApp_mem_of_isFunc hvDotAllFunc hpαX₂)).2
    have hvβSub := (mem_powersetIn_iff.mp (zfApp_mem_of_isFunc hvDotAllFunc hpβX₂)).1
    have hvβM := (mem_powersetIn_iff.mp (zfApp_mem_of_isFunc hvDotAllFunc hpβX₂)).2
    have hLiftV := hLifts ⟨lZ, htr.mem_of_mem hωM hl⟩ ⟨vα, hvαM⟩ ⟨vβ, hvβM⟩ hl
      (en ▸ isFunc_pair_zfApp_mem hvDotAllFunc hpαX₂)
      (en ▸ isFunc_pair_zfApp_mem hvDotAllFunc hpβX₂)
    ext z
    by_cases hpz : ∃ c q, z = ZFSet.pair c q
    · obtain ⟨c, q, rfl⟩ := hpz
      rw [pair_mem_permLiftName_iff]
      constructor
      · rintro ⟨c₀, p, hcp, hcEq, hqEq⟩
        have hcpProd := ZFSet.pair_mem_prod.mp (hvαSub hcp)
        obtain ⟨k₀, rfl⟩ := (mem_checkNameOmegaSet_iff c₀).mp hcpProd.1
        rw [permLiftName_checkName] at hcEq
        have hqP : q ∈ cohenPSet M := by
          rw [hqEq, permZF_mem_cohenPSet_iff hzf hΩ₂M]; exact hcpProd.2
        have hcM := htr.mem_of_mem (checkNameOmegaSet_mem_and_bij hzf).1
          ((mem_checkNameOmegaSet_iff _).mpr ⟨k₀, rfl⟩)
        exact (hLiftV ⟨c, hcEq ▸ hcM⟩ ⟨q, htr.mem_of_mem hPM hqP⟩).mpr
          ⟨hqP, ⟨p, htr.mem_of_mem hPM hcpProd.2⟩, hcEq ▸ hcp,
            (hPermZFGraph σ p q hcpProd.2 hqP).mp hqEq⟩
      · intro hz
        have hcq := ZFSet.pair_mem_prod.mp (hvβSub hz)
        obtain ⟨hqP, p, hcp, hqiff⟩ :=
          (hLiftV ⟨c, htr.mem_of_mem (checkNameOmegaSet_mem_and_bij hzf).1 hcq.1⟩
            ⟨q, htr.mem_of_mem hPM hcq.2⟩).mp hz
        have hcpProd := ZFSet.pair_mem_prod.mp (hvαSub hcp)
        obtain ⟨k₀, rfl⟩ := (mem_checkNameOmegaSet_iff c).mp hcpProd.1
        exact ⟨ZFSet.checkName ∅ (k₀ : Ordinal.{u}).toZFSet, p.1, hcp,
          (permLiftName_checkName σ.perm _).symm,
          (hPermZFGraph σ p.1 q hcpProd.2 hcq.2).mpr hqiff⟩
    · rw [nonpair_mem_permLiftName_iff _ hpz]
      constructor
      · intro hz
        obtain ⟨a, _, b, _, hEq⟩ := ZFSet.mem_prod.mp (hvαSub hz)
        exact (hpz ⟨a, b, hEq⟩).elim
      · intro hz
        obtain ⟨a, _, b, _, hEq⟩ := ZFSet.mem_prod.mp (hvβSub hz)
        exact (hpz ⟨a, b, hEq⟩).elim

/-- Curries an internal antichain map `F : I × Y → antichainsM` into `(CurryF, TauFam, SuppFam)`
inside `M`, producing nice names `TauFam(u)` with countable supports `SuppFam(u)`. -/
theorem niceName_curry_and_supp {M : ZFClass.{u}} (hM : M.IsZFCModel)
    (hΩ₂M : M.modelOmegaTwo.toZFSet ∈ M)
    {I Y F : ZFSet.{u}} (hIM : I ∈ M) (hYM : Y ∈ M) (hYCnt : M.IsModelCountable Y)
    (hFM : F ∈ M)
    (hFFunc : ZFSet.IsFunc (I.prod Y) (M.antichainsM (cohenPSet M) (cohenLeSet M)) F) :
    ∃ CurryF ∈ M, ∃ TauFam ∈ M, ∃ SuppFam ∈ M,
      ZFSet.IsFunc I (M.funcSpaceM Y (M.antichainsM (cohenPSet M) (cohenLeSet M))) CurryF ∧
      ZFSet.IsFunc I (M.powersetIn ((ZFSet.iUnion fun y : Y ↦ {ZFSet.checkName ∅ y.1}).prod
        (cohenPSet M))) TauFam ∧
      ZFSet.IsFunc I (M.powersetIn M.modelOmegaTwo.toZFSet) SuppFam ∧
      (∀ u ∈ I, ∀ y ∈ Y, ∀ A,
        ZFSet.pair y A ∈ ZFSet.zfApp CurryF u ↔ ZFSet.pair (ZFSet.pair u y) A ∈ F) ∧
      (∀ u ∈ I,
        ZFSet.zfApp TauFam u = niceSubName ∅ Y (cohenPSet M) (ZFSet.zfApp CurryF u)) ∧
      (∀ u ∈ I,
        M.IsModelCountable (ZFSet.zfApp SuppFam u) ∧
        HasSupport {x : OmegaTwoIdx M | x.1 ∈ ZFSet.zfApp SuppFam u} (ZFSet.zfApp TauFam u)) := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass
  let hrud := hzf.isRudimentaryClosed; let hcomp := hzf.satisfiesComprehension
  have h0M : (∅ : ZFSet.{u}) ∈ M := hrud.empty_mem
  have hωM := hzf.stOmg0_toZFSet_mem
  obtain ⟨hPM, hLeM⟩ := cohenPSet_mem_and_cohenLeSet_mem hzf hΩ₂M
  have hAntiM : antichainsM M (cohenPSet M) (cohenLeSet M) ∈ M := hzf.antichainsM_mem hPM hLeM
  let Anti := antichainsM M (cohenPSet M) (cohenLeSet M)
  let FSpace := M.funcSpaceM Y Anti
  have hFSpaceM : FSpace ∈ M := hzf.funcSpaceM_mem hYM hAntiM
  let hPairF : M.StDef 3 (fun xs ↦
      ∃ p : M, p.1 = ZFSet.pair (xs 0).1 (xs 1).1 ∧ ZFSet.pair p.1 (xs 2).1 ∈ F) :=
    StDef.congr (fun xs ↦ by simp only [Function.comp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]) <|
      StDef.ex <| ((isDef_isPair htr).relabel (![1, 2, 0] : Fin 3 → Fin 4)).and
        (stDef_pairMem_const htr ⟨F, hFM⟩ 0 3)
  let RFn := (I.prod FSpace).sep fun r ↦ ∃ u g : M,
    r = ZFSet.pair u.1 g.1 ∧ ∀ y A : M, y.1 ∈ Y →
      (ZFSet.pair y.1 A.1 ∈ g.1 ↔ ZFSet.pair (ZFSet.pair u.1 y.1) A.1 ∈ F)
  have hRFnM : RFn ∈ M :=
    (StDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        refine exists_congr fun u ↦ exists_congr fun g ↦ and_congr_right fun _ ↦
          forall_congr' fun y ↦ forall_congr' fun A ↦ imp_congr_right fun _ ↦
          iff_congr Iff.rfl ?_
        exact ⟨fun h ↦ ⟨⟨_, hrud.pair_mem u.2 y.2⟩, rfl, h⟩, fun ⟨_, hp, h⟩ ↦ hp ▸ h⟩) <|
      StDef.ex <| StDef.ex <|
        ((isDef_isPair htr).relabel (![1, 0, 2] : Fin 3 → Fin 3)).and <|
        StDef.all <| StDef.all <|
          (StDef.of_mem_const 1 ⟨Y, hYM⟩).imp <|
          ((isDef_pairMem htr).relabel (![1, 0, 2] : Fin 3 → Fin 5)).iff <|
          hPairF.relabel (![3, 1, 0] : Fin 3 → Fin 5)).sep_mem
      htr hcomp (hrud.prod_mem hIM hFSpaceM)
  have hRFnTot : ∀ u ∈ I, ∃ g ∈ FSpace, ZFSet.pair u g ∈ RFn := by
    intro u hu
    have huM := htr.mem_of_mem hIM hu
    let gu := (Y.prod Anti).sep fun q ↦
      ∃ y A p : M, q = ZFSet.pair y.1 A.1 ∧ p.1 = ZFSet.pair u y.1 ∧ ZFSet.pair p.1 A.1 ∈ F
    have hguM : gu ∈ M :=
      (StDef.congr (fun xs ↦ by
          simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]
          exact exists_congr fun y ↦ exists_congr fun A ↦
            ⟨fun ⟨p, hq, hp, hpA⟩ ↦ ⟨hq, p, hp, hpA⟩, fun ⟨hq, p, hp, hpA⟩ ↦ ⟨p, hq, hp, hpA⟩⟩) <|
        StDef.ex <| StDef.ex <|
          ((isDef_isPair htr).relabel (![1, 0, 2] : Fin 3 → Fin 3)).and <|
          (hPairF.fix ⟨u, huM⟩).relabel (![1, 0] : Fin 2 → Fin 3)).sep_mem
        htr hcomp (hrud.prod_mem hYM hAntiM)
    have hguIff : ∀ y A, ZFSet.pair y A ∈ gu ↔ y ∈ Y ∧ ZFSet.pair (ZFSet.pair u y) A ∈ F := by
      intro y A
      simp only [gu, ZFSet.mem_sep, ZFSet.pair_mem_prod]
      constructor
      · rintro ⟨⟨hy, _⟩, y', A', p, hq, hp, hpA⟩
        obtain ⟨ey, eA⟩ := ZFSet.pair_injective hq; subst ey eA; exact ⟨hy, hp ▸ hpA⟩
      · rintro ⟨hy, hpA⟩
        have hAM' := (ZFSet.pair_mem_prod.mp (hFFunc.1 hpA)).2
        exact ⟨⟨hy, hAM'⟩, ⟨y, htr.mem_of_mem hYM hy⟩, ⟨A, htr.mem_of_mem hAntiM hAM'⟩,
          ⟨ZFSet.pair u y, hrud.pair_mem huM (htr.mem_of_mem hYM hy)⟩, rfl, rfl, hpA⟩
    have hguFunc : ZFSet.IsFunc Y Anti gu := by
      refine ⟨ZFSet.sep_subset, fun y hy ↦ ?_⟩
      obtain ⟨A, hyA, hAU⟩ := hFFunc.2 (ZFSet.pair u y) (ZFSet.pair_mem_prod.mpr ⟨hu, hy⟩)
      exact ⟨A, (hguIff y A).mpr ⟨hy, hyA⟩, fun A' hA' ↦ hAU A' ((hguIff y A').mp hA').2⟩
    have hguFS : gu ∈ FSpace := mem_funcSpaceM_iff.mpr ⟨hguFunc, hguM⟩
    refine ⟨gu, hguFS, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hu, hguFS⟩,
      ⟨u, huM⟩, ⟨gu, hguM⟩, rfl, fun y A hy ↦ (hguIff y.1 A.1).trans (and_iff_right hy)⟩⟩
  obtain ⟨CurryF, hCurryFM, hCurryFFunc, hCurryFR⟩ :=
    hM.exists_choice_func hIM hFSpaceM hRFnM hRFnTot
  have hCurryF_iff : ∀ u ∈ I, ∀ y ∈ Y, ∀ A,
      ZFSet.pair y A ∈ ZFSet.zfApp CurryF u ↔ ZFSet.pair (ZFSet.pair u y) A ∈ F := by
    intro u hu y hy A
    obtain ⟨_, u', g', hEq, hiff⟩ := ZFSet.mem_sep.mp
      (hCurryFR u _ (isFunc_pair_zfApp_mem hCurryFFunc hu))
    obtain ⟨eu, eg⟩ := ZFSet.pair_injective hEq
    have hguFunc := (mem_funcSpaceM_iff.mp (zfApp_mem_of_isFunc hCurryFFunc hu)).1
    have hyM := htr.mem_of_mem hYM hy
    constructor
    · intro hyA
      have hAM' := htr.mem_of_mem hAntiM (ZFSet.pair_mem_prod.mp (hguFunc.1 hyA)).2
      rw [eu]; exact (hiff ⟨y, hyM⟩ ⟨A, hAM'⟩ hy).mp (eg ▸ hyA)
    · intro hpA
      have hAM' := htr.mem_of_mem hAntiM (ZFSet.pair_mem_prod.mp (hFFunc.1 hpA)).2
      rw [eg]; exact (hiff ⟨y, hyM⟩ ⟨A, hAM'⟩ hy).mpr (eu ▸ hpA)
  let ChkY := ZFSet.iUnion fun y : Y ↦ {ZFSet.checkName ∅ y.1}
  obtain ⟨cf, hcfM, hcfpf, hcfdom, hcfval⟩ := hzf.exists_checkName_func h0M hYM
  have hChkYEq : ChkY = ZFSet.pfaRn cf := by
    ext c
    simp only [ChkY, ZFSet.mem_iUnion, ZFSet.mem_singleton, Subtype.exists, ZFSet.pfa_mem_ran_i]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨y, hcfval y hy⟩
    · rintro ⟨y, hyc⟩
      have hyY : y ∈ Y := hcfdom ▸ ZFSet.pfa_mem_dom_i.mpr ⟨c, hyc⟩
      exact ⟨y, hyY, hcfpf.2 y c _ hyc (hcfval y hyY)⟩
  have hChkYM : ChkY ∈ M := hChkYEq ▸ hzf.zfRan_mem hcfM
  let PNice := M.powersetIn (ChkY.prod (cohenPSet M))
  have hPNiceM : PNice ∈ M := hzf.powersetIn_mem (hrud.prod_mem hChkYM hPM)
  let RNice := (I.prod PNice).sep fun r ↦ ∃ u τ : M,
    r = ZFSet.pair u.1 τ.1 ∧
    (∀ c p : M, ZFSet.pair c.1 p.1 ∈ τ.1 ↔
      ∃ y : M, y.1 ∈ Y ∧ c.1 = ZFSet.checkName ∅ y.1 ∧
      p.1 ∈ cohenPSet M ∧ ∃ A g : M, ZFSet.pair u.1 g.1 ∈ CurryF ∧
      ZFSet.pair y.1 A.1 ∈ g.1 ∧ p.1 ∈ A.1)
  have hChkPairDef : M.StDef 2 (fun xs ↦ (xs 1).1 = ZFSet.checkName ∅ (xs 0).1) :=
    (isDef_isCheckName hzf).fix ⟨∅, h0M⟩
  have hRNiceM : RNice ∈ M :=
    (StDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]) <|
      StDef.ex <| StDef.ex <|
        ((isDef_isPair htr).relabel (![1, 0, 2] : Fin 3 → Fin 3)).and <|
        StDef.all <| StDef.all <|
          ((isDef_pairMem htr).relabel (![1, 0, 2] : Fin 3 → Fin 5)).iff <|
          StDef.ex <| (StDef.of_mem_const 0 ⟨Y, hYM⟩).and <|
            (hChkPairDef.relabel (![0, 2] : Fin 2 → Fin 6)).and <|
            (StDef.of_mem_const 1 ⟨cohenPSet M, hPM⟩).and <|
            StDef.ex <| StDef.ex <|
              (stDef_pairMem_const htr ⟨CurryF, hCurryFM⟩ 6 0).and <|
              ((isDef_pairMem htr).relabel (![2, 1, 0] : Fin 3 → Fin 8)).and <|
              (StDef.of_mem 3 1)).sep_mem htr hcomp (hrud.prod_mem hIM hPNiceM)
  have hRNiceTot : ∀ u ∈ I, ∃ τ ∈ PNice, ZFSet.pair u τ ∈ RNice := by
    intro u hu
    have huM := htr.mem_of_mem hIM hu
    let g := ZFSet.zfApp CurryF u
    obtain ⟨hgFunc, hgM⟩ := mem_funcSpaceM_iff.mp (zfApp_mem_of_isFunc hCurryFFunc hu)
    let τ := niceSubName ∅ Y (cohenPSet M) g
    have hτM : τ ∈ M := hzf.niceSubName_mem h0M hYM hPM hgM
    have hτSub : τ ⊆ ChkY.prod (cohenPSet M) := fun z hz ↦ by
      obtain ⟨y, hy, p, hpP, rfl, _⟩ := mem_niceSubName_iff.mp hz
      exact ZFSet.pair_mem_prod.mpr
        ⟨ZFSet.mem_iUnion.mpr ⟨⟨y, hy⟩, ZFSet.mem_singleton.mpr rfl⟩, hpP⟩
    have hτPN : τ ∈ PNice := mem_powersetIn_iff.mpr ⟨hτSub, hτM⟩
    refine ⟨τ, hτPN, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hu, hτPN⟩,
      ⟨u, huM⟩, ⟨τ, hτM⟩, rfl, fun c p ↦ ?_⟩⟩
    rw [mem_niceSubName_iff]
    constructor
    · rintro ⟨y, hy, p', hp'P, hEq, A, hyA, hp'A⟩
      obtain ⟨ec, ep⟩ := ZFSet.pair_injective hEq
      have hyM := htr.mem_of_mem hYM hy
      have hAM' := htr.mem_of_mem hAntiM (ZFSet.pair_mem_prod.mp (hgFunc.1 hyA)).2
      exact ⟨⟨y, hyM⟩, hy, ec, ep ▸ hp'P, ⟨A, hAM'⟩, ⟨g, hgM⟩,
        isFunc_pair_zfApp_mem hCurryFFunc hu, hyA, ep ▸ hp'A⟩
    · rintro ⟨y, hy, hc, hpP, A, g', hug', hyA, hpA⟩
      have hg'Eq : g' = g := zfApp_eq_of_isPartialFunc hCurryFFunc.isPartialFunc hug' ▸ rfl
      exact ⟨y.1, hy, p.1, hpP, hc ▸ rfl, A.1, hg'Eq ▸ hyA, hpA⟩
  obtain ⟨TauFam, hTauFamM, hTauFamFunc, hTauFamR⟩ :=
    hM.exists_choice_func hIM hPNiceM hRNiceM hRNiceTot
  have hTauFam_eq : ∀ u ∈ I,
      ZFSet.zfApp TauFam u = niceSubName ∅ Y (cohenPSet M) (ZFSet.zfApp CurryF u) := by
    intro u hu
    obtain ⟨_, u', τ', hEq, hiff⟩ := ZFSet.mem_sep.mp
      (hTauFamR u _ (isFunc_pair_zfApp_mem hTauFamFunc hu))
    obtain ⟨eu, eτ⟩ := ZFSet.pair_injective hEq
    have hτPN := zfApp_mem_of_isFunc hTauFamFunc hu
    have hτM := (mem_powersetIn_iff.mp hτPN).2; have hτSub := (mem_powersetIn_iff.mp hτPN).1
    obtain ⟨hgFunc, hgM⟩ := mem_funcSpaceM_iff.mp (zfApp_mem_of_isFunc hCurryFFunc hu)
    ext z
    constructor
    · intro hz
      obtain ⟨c, _, p, _, rfl⟩ := ZFSet.mem_prod.mp (hτSub hz)
      obtain ⟨y, hy, hc, hpP, A, g', hug', hyA, hpA⟩ := (hiff
        ⟨c, pair_left_mem htr (htr.mem_of_mem hτM hz)⟩
        ⟨p, pair_right_mem htr (htr.mem_of_mem hτM hz)⟩).mp (eτ ▸ hz)
      have hg'Eq : g' = ZFSet.zfApp CurryF u :=
        (zfApp_eq_of_isPartialFunc hCurryFFunc.isPartialFunc (eu ▸ hug')).symm
      exact mem_niceSubName_iff.mpr ⟨y.1, hy, p, hpP, hc ▸ rfl, A.1, hg'Eq ▸ hyA, hpA⟩
    · intro hz
      obtain ⟨y, hy, p, hpP, rfl, A, hyA, hpA⟩ := mem_niceSubName_iff.mp hz
      have hyM := htr.mem_of_mem hYM hy
      have hcM := hzf.stChckNam_mem h0M hyM
      have hAM' := htr.mem_of_mem hAntiM (ZFSet.pair_mem_prod.mp (hgFunc.1 hyA)).2
      rw [eτ]
      exact (hiff ⟨ZFSet.checkName ∅ y, hcM⟩ ⟨p, htr.mem_of_mem hPM hpP⟩).mpr
        ⟨⟨y, hyM⟩, hy, rfl, hpP, ⟨A, hAM'⟩, ⟨_, hgM⟩,
          eu ▸ isFunc_pair_zfApp_mem hCurryFFunc hu, hyA, hpA⟩
  let PΩ2 := M.powersetIn M.modelOmegaTwo.toZFSet
  have hPΩ2M : PΩ2 ∈ M := hzf.powersetIn_mem hΩ₂M
  let RSupp := (I.prod PΩ2).sep fun r ↦ ∃ u S : M,
    r = ZFSet.pair u.1 S.1 ∧
    ∀ α : M, α.1 ∈ M.modelOmegaTwo.toZFSet →
      (α.1 ∈ S.1 ↔ ∃ τ c p b : M, ZFSet.pair u.1 τ.1 ∈ TauFam ∧
        ZFSet.pair c.1 p.1 ∈ τ.1 ∧ ZFSet.pair α.1 b.1 ∈ p.1)
  have hRSuppM : RSupp ∈ M :=
    (StDef.congr (fun xs ↦ by simp only [Function.comp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]) <|
      StDef.ex <| StDef.ex <|
        ((isDef_isPair htr).relabel (![1, 0, 2] : Fin 3 → Fin 3)).and <|
        StDef.all <|
          (StDef.of_mem_const 0 ⟨M.modelOmegaTwo.toZFSet, hΩ₂M⟩).imp <|
          (StDef.of_mem 0 1).iff <|
          StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <|
            (stDef_pairMem_const htr ⟨TauFam, hTauFamM⟩ 6 3).and <|
            ((isDef_pairMem htr).relabel (![2, 1, 3] : Fin 3 → Fin 8)).and <|
            ((isDef_pairMem htr).relabel (![4, 0, 1] : Fin 3 → Fin 8))).sep_mem
      htr hcomp (hrud.prod_mem hIM hPΩ2M)
  have hRSuppTot : ∀ u ∈ I, ∃ S ∈ PΩ2, ZFSet.pair u S ∈ RSupp := by
    intro u hu
    have huM := htr.mem_of_mem hIM hu
    let τ := ZFSet.zfApp TauFam u
    have hτM : τ ∈ M := (mem_powersetIn_iff.mp (zfApp_mem_of_isFunc hTauFamFunc hu)).2
    let S := M.modelOmegaTwo.toZFSet.sep fun α ↦
      ∃ c p : M, ZFSet.pair c.1 p.1 ∈ τ ∧ ∃ b : M, ZFSet.pair α b.1 ∈ p.1
    have hSM : S ∈ M :=
      (StDef.congr (fun xs ↦ by simp only [Function.comp_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]) <|
        StDef.ex <| StDef.ex <|
          (stDef_pairMem_const htr ⟨τ, hτM⟩ 1 0).and <|
          StDef.ex ((isDef_pairMem htr).relabel (![3, 0, 1] : Fin 3 → Fin 4))).sep_mem
        htr hcomp hΩ₂M
    have hSP : S ∈ PΩ2 := mem_powersetIn_iff.mpr ⟨ZFSet.sep_subset, hSM⟩
    refine ⟨S, hSP, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hu, hSP⟩,
      ⟨u, huM⟩, ⟨S, hSM⟩, rfl, fun α hαΩ ↦ ?_⟩⟩
    simp only [S, ZFSet.mem_sep, hαΩ, true_and]
    constructor
    · rintro ⟨c, p, hcp, b, hpb⟩
      exact ⟨⟨τ, hτM⟩, c, p, b, isFunc_pair_zfApp_mem hTauFamFunc hu, hcp, hpb⟩
    · rintro ⟨τ', c, p, b, huτ', hcp, hpb⟩
      have hτ'Eq : τ' = ⟨τ, hτM⟩ :=
        Subtype.ext (zfApp_eq_of_isPartialFunc hTauFamFunc.isPartialFunc huτ').symm
      rw [hτ'Eq] at hcp; exact ⟨c, p, hcp, b, hpb⟩
  obtain ⟨SuppFam, hSuppFamM, hSuppFamFunc, hSuppFamR⟩ :=
    hM.exists_choice_func hIM hPΩ2M hRSuppM hRSuppTot
  refine ⟨CurryF, hCurryFM, TauFam, hTauFamM, SuppFam, hSuppFamM,
    hCurryFFunc, hTauFamFunc, hSuppFamFunc, hCurryF_iff, hTauFam_eq, fun u hu ↦ ?_⟩
  obtain ⟨hgFunc, hgM⟩ := mem_funcSpaceM_iff.mp (zfApp_mem_of_isFunc hCurryFFunc hu)
  obtain ⟨S₀, hS₀M, hS₀Sub, hS₀Cnt, hS₀Supp⟩ :=
    exists_countable_support_niceSubName hM hYM hYCnt hgM hgFunc
  obtain ⟨_, u', S', hEq, hiff⟩ := ZFSet.mem_sep.mp
    (hSuppFamR u _ (isFunc_pair_zfApp_mem hSuppFamFunc hu))
  obtain ⟨eu, eS⟩ := ZFSet.pair_injective hEq
  have hSuSub := (mem_powersetIn_iff.mp (zfApp_mem_of_isFunc hSuppFamFunc hu)).1
  have hSuM := (mem_powersetIn_iff.mp (zfApp_mem_of_isFunc hSuppFamFunc hu)).2
  have hSuSubS₀ : ZFSet.zfApp SuppFam u ⊆ S₀ := by
    intro α hα
    have hαΩ := hSuSub hα
    obtain ⟨τ, c, p, b, huτ, hcp, hpb⟩ :=
      (hiff ⟨α, htr.mem_of_mem hΩ₂M hαΩ⟩ hαΩ).mp (eS ▸ hα)
    have hτEq : τ.1 = niceSubName ∅ Y (cohenPSet M) (ZFSet.zfApp CurryF u) :=
      (zfApp_eq_of_isPartialFunc hTauFamFunc.isPartialFunc (eu ▸ huτ)).symm.trans
        (hTauFam_eq u hu)
    rw [hτEq] at hcp
    obtain ⟨y, hy, p', hp'P, hcpEq, _, _, _⟩ := mem_niceSubName_iff.mp hcp
    obtain ⟨_, rfl⟩ := ZFSet.pair_injective hcpEq
    obtain ⟨q, hqEq⟩ := (mem_cohenPSet_iff hzf hΩ₂M).mp hp'P
    have hqDom : (⟨α, hαΩ⟩ : OmegaTwoIdx M) ∈ q.dom := by
      have hsubq : q.toZFSet ⊆ M.modelOmegaTwo.toZFSet.prod ({∅, {∅}} : ZFSet.{u}) :=
        fun z hz ↦ by
          obtain ⟨x, _, rfl⟩ := CohenCond.mem_toZFSet_iff.mp hz
          exact ZFSet.pair_mem_prod.mpr ⟨x.1.2, boolToZF_mem_twoSet x.2⟩
      have hb2 := (ZFSet.pair_mem_prod.mp (hsubq (hqEq ▸ hpb))).2
      have hbBool : ∃ bit : Bool, b.1 = boolToZF bit := by
        rcases ZFSet.mem_insert_iff.mp hb2 with hb0 | hb1
        · exact ⟨false, hb0⟩
        · exact ⟨true, ZFSet.mem_singleton.mp hb1⟩
      obtain ⟨bit, hbit⟩ := hbBool
      have hmemq : ZFSet.pair α (boolToZF bit) ∈ q.toZFSet := hqEq ▸ hbit ▸ hpb
      obtain ⟨x, hx, hpq⟩ := CohenCond.mem_toZFSet_iff.mp hmemq
      obtain ⟨ex, _⟩ := ZFSet.pair_injective hpq
      exact CohenCond.mem_dom_iff.mpr ⟨x.2, (Subtype.ext ex : ⟨α, hαΩ⟩ = x.1) ▸ hx⟩
    obtain ⟨⟨q', hq'Eq, hq'S⟩, _⟩ := (hasSupport_iff.mp hS₀Supp) _ _ hcp
    exact hq'S (CohenCond.toZFSet_injective (hqEq.symm.trans hq'Eq) ▸ hqDom)
  refine ⟨hzf.isModelCountable_mono hSuM hSuSubS₀ hS₀Cnt, ?_⟩
  rw [hTauFam_eq u hu, hasSupport_iff]
  intro c p hcp
  obtain ⟨y, hy, p', hp'P, hcpEq, _⟩ := mem_niceSubName_iff.mp hcp
  obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hcpEq
  obtain ⟨q, hqEq⟩ := (mem_cohenPSet_iff hzf hΩ₂M).mp hp'P
  refine ⟨⟨q, hqEq, fun β hβ ↦ ?_⟩, hasSupport_checkName _ y⟩
  obtain ⟨bit, hbit⟩ := CohenCond.mem_dom_iff.mp hβ
  have hmemP : ZFSet.pair β.1 (boolToZF bit) ∈ p :=
    hqEq ▸ CohenCond.mem_toZFSet_iff.mpr ⟨(β, bit), hbit, rfl⟩
  have hbM : boolToZF bit ∈ M := by
    cases bit <;> [exact h0M; exact hrud.singleton_mem h0M]
  have hmemV : ZFSet.pair u'.1 (ZFSet.zfApp TauFam u) ∈ TauFam :=
    eu ▸ isFunc_pair_zfApp_mem hTauFamFunc hu
  have hcp' : ZFSet.pair (ZFSet.checkName ∅ y) p ∈ ZFSet.zfApp TauFam u := by
    rw [hTauFam_eq u hu]; exact hcp
  rw [eS]
  exact (hiff ⟨β.1, htr.mem_of_mem hΩ₂M β.2⟩ β.2).mpr
    ⟨⟨ZFSet.zfApp TauFam u, (mem_powersetIn_iff.mp (zfApp_mem_of_isFunc hTauFamFunc hu)).2⟩,
     ⟨ZFSet.checkName ∅ y, hzf.stChckNam_mem h0M (htr.mem_of_mem hYM hy)⟩,
     ⟨p, htr.mem_of_mem hPM hp'P⟩, ⟨boolToZF bit, hbM⟩, hmemV, hcp', hmemP⟩

/-- Curries `c : ℕ → OmegaTwoIdx M → ℕ → ℕ` in `M[G] = Set.univ` into nice names `vDotAll`
with countable support family `Sfam` on `ω × ω₂^M` inside `M`. -/
theorem build_vDot_Sfam
    {M : ZFClass.{u}} {G : Set ZFSet.{u}} (hM : M.IsZFCModel) (hΩ₂M : M.modelOmegaTwo.toZFSet ∈ M)
    (hGen : M.IsGenericFilter (cohenPSet M) (cohenLeSet M) ∅ G)
    (hUniv : M.genericExtension G = Set.univ) (c : ℕ → OmegaTwoIdx M → ℕ → ℕ) :
    ∃ F_big ∈ M.funcSpaceM
        (((Ordinal.omega0.toZFSet.prod M.modelOmegaTwo.toZFSet).prod Ordinal.omega0.toZFSet).prod
          Ordinal.omega0.toZFSet)
        (M.antichainsM (cohenPSet M) (cohenLeSet M)),
      ∃ CurryF ∈ M, ∃ vDotAll ∈ M, ∃ Sfam ∈ M,
        ZFSet.IsFunc
          ((Ordinal.omega0.toZFSet.prod M.modelOmegaTwo.toZFSet).prod Ordinal.omega0.toZFSet)
          (M.funcSpaceM Ordinal.omega0.toZFSet (M.antichainsM (cohenPSet M) (cohenLeSet M)))
          CurryF ∧
        ZFSet.IsFunc
          ((Ordinal.omega0.toZFSet.prod M.modelOmegaTwo.toZFSet).prod Ordinal.omega0.toZFSet)
          (M.powersetIn ((checkNameOmegaSet.{u}).prod (cohenPSet M))) vDotAll ∧
        ZFSet.IsFunc (Ordinal.omega0.toZFSet.prod M.modelOmegaTwo.toZFSet)
          (M.powersetIn M.modelOmegaTwo.toZFSet) Sfam ∧
        (∀ u ∈ (Ordinal.omega0.toZFSet.prod M.modelOmegaTwo.toZFSet).prod Ordinal.omega0.toZFSet,
          ∀ j ∈ Ordinal.omega0.toZFSet, ∀ A,
            ZFSet.pair j A ∈ ZFSet.zfApp CurryF u ↔ ZFSet.pair (ZFSet.pair u j) A ∈ F_big) ∧
        (∀ u ∈ (Ordinal.omega0.toZFSet.prod M.modelOmegaTwo.toZFSet).prod Ordinal.omega0.toZFSet,
          ZFSet.zfApp vDotAll u =
            niceSubName ∅ Ordinal.omega0.toZFSet (cohenPSet M) (ZFSet.zfApp CurryF u)) ∧
        (∀ (n : ℕ) (α : OmegaTwoIdx M) (l : ℕ) (j : ZFSet.{u}), j ∈ Ordinal.omega0.toZFSet →
          ((∃ A, ZFSet.pair (ZFSet.pair (ZFSet.pair (ZFSet.pair (n : Ordinal.{u}).toZFSet α.1)
            (l : Ordinal.{u}).toZFSet) j) A ∈ F_big ∧ ∃ p ∈ A, p ∈ G) ↔
          j ∈ (c n α l : Ordinal.{u}).toZFSet)) ∧
        (∀ n ∈ Ordinal.omega0.toZFSet, ∀ α ∈ M.modelOmegaTwo.toZFSet,
          M.IsModelCountable (ZFSet.zfApp Sfam (ZFSet.pair n α))) ∧
        (∀ n ∈ Ordinal.omega0.toZFSet, ∀ α ∈ M.modelOmegaTwo.toZFSet,
          ∀ l ∈ Ordinal.omega0.toZFSet,
            HasSupport {x : OmegaTwoIdx M | x.1 ∈ ZFSet.zfApp Sfam (ZFSet.pair n α)}
              (ZFSet.zfApp vDotAll (ZFSet.pair (ZFSet.pair n α) l))) := by
  classical
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass
  let hrud := hzf.isRudimentaryClosed; let hcomp := hzf.satisfiesComprehension
  let Ω0 := Ordinal.omega0.toZFSet; let Ω2 := M.modelOmegaTwo.toZFSet
  have hωM : Ω0 ∈ M := hzf.stOmg0_toZFSet_mem
  obtain ⟨hPM, hLeM⟩ := cohenPSet_mem_and_cohenLeSet_mem hzf hΩ₂M
  have hP := isZFForcingPoset_cohen hzf hΩ₂M
  have hωCnt : M.IsModelCountable Ω0 := hasModelCountable_nat_omega0 hzf
  let X₁ := Ω0.prod Ω2; let X₂ := X₁.prod Ω0; let X_big := X₂.prod Ω0
  have hX₁M : X₁ ∈ M := hrud.prod_mem hωM hΩ₂M
  have hX₂M : X₂ ∈ M := hrud.prod_mem hX₁M hωM
  have hX_bigM : X_big ∈ M := hrud.prod_mem hX₂M hωM
  let BigSet := X_big.sep fun z ↦
    ∃ (n : ℕ) (α : OmegaTwoIdx M) (l j : ℕ), j < c n α l ∧
      z = ZFSet.pair (ZFSet.pair (ZFSet.pair (n : Ordinal.{u}).toZFSet α.1)
        (l : Ordinal.{u}).toZFSet) (j : Ordinal.{u}).toZFSet
  obtain ⟨BigDot, hBigDotM, hBigDotVal⟩ := show BigSet ∈ M.genericExtension G from
    hUniv ▸ Set.mem_univ _
  obtain ⟨F_big, hF_big_func, hF_big_val⟩ :=
    hM.exists_niceSubName hP hPM hLeM hX_bigM hBigDotM
  obtain ⟨hF_bigIsFunc, hF_bigM⟩ := mem_funcSpaceM_iff.mp hF_big_func
  have hF_big_val' : ∀ (n : ℕ) (α : OmegaTwoIdx M) (l : ℕ) (j : ZFSet.{u}), j ∈ Ω0 →
      ((∃ A, ZFSet.pair (ZFSet.pair (ZFSet.pair (ZFSet.pair (n : Ordinal.{u}).toZFSet α.1)
        (l : Ordinal.{u}).toZFSet) j) A ∈ F_big ∧ ∃ p ∈ A, p ∈ G) ↔
      j ∈ (c n α l : Ordinal.{u}).toZFSet) := by
    intro n α l j hjω
    let x := ZFSet.pair (ZFSet.pair (ZFSet.pair (n : Ordinal.{u}).toZFSet α.1)
      (l : Ordinal.{u}).toZFSet) j
    have hxX : x ∈ X_big := ZFSet.pair_mem_prod.mpr ⟨ZFSet.pair_mem_prod.mpr
      ⟨ZFSet.pair_mem_prod.mpr ⟨nat_toZFSet_mem_omega0 n, α.2⟩,
        nat_toZFSet_mem_omega0 l⟩, hjω⟩
    have h1 := nameVal_niceSubName_iff (one := ∅) (X := X_big) (pSet := cohenPSet M) (F := F_big)
      hGen.2.1 hGen.1 (y := x)
    have h2 := hF_big_val G hGen x; rw [hBigDotVal] at h2
    have h3 : x ∈ BigSet ↔ j ∈ (c n α l : Ordinal.{u}).toZFSet := by
      simp only [BigSet, ZFSet.mem_sep, x]
      refine ⟨fun ⟨_, n', α', l', j', hj', hEq⟩ ↦ ?_, fun hjc ↦ ?_⟩
      · obtain ⟨e1, ej⟩ := ZFSet.pair_injective hEq
        obtain ⟨e2, el⟩ := ZFSet.pair_injective e1
        obtain ⟨en, eα⟩ := ZFSet.pair_injective e2
        have hnEq : n = n' := Nat.cast_injective (Ordinal.toZFSet_injective en)
        have hαEq : α = α' := Subtype.ext eα
        have hlEq : l = l' := Nat.cast_injective (Ordinal.toZFSet_injective el)
        subst hnEq hαEq hlEq
        exact ej ▸ mem_nat_toZFSet_iff.mpr ⟨j', hj', rfl⟩
      · obtain ⟨j', hj', rfl⟩ := mem_nat_toZFSet_iff.mp hjc
        exact ⟨hxX, n, α, l, j', hj', rfl⟩
    have h12 := h1.symm.trans h2
    simp only [hxX, true_and] at h12
    exact h12.trans h3
  obtain ⟨CurryF, hCurryFM, vDotAll, hvDotAllM, SSuppAll, hSSuppAllM,
      hCurryFFunc, hvDotAllFunc0, hSSuppAllFunc, hCurryF_iff, hvDotAll_eq, hSSuppAll_spec⟩ :=
    niceName_curry_and_supp hM hΩ₂M hX₂M hωM hωCnt hF_bigM hF_bigIsFunc
  let Chkω := checkNameOmegaSet.{u}
  have hChkωEq : (ZFSet.iUnion fun y : Ω0 ↦ {ZFSet.checkName ∅ y.1}) = Chkω := by
    ext z; rw [ZFSet.mem_iUnion, mem_checkNameOmegaSet_iff]
    constructor
    · rintro ⟨⟨y, hy⟩, hz⟩
      obtain ⟨_, hl, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hy
      obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp hl
      exact ⟨k, ZFSet.mem_singleton.mp hz⟩
    · rintro ⟨k, rfl⟩; exact ⟨⟨_, nat_toZFSet_mem_omega0 k⟩, ZFSet.mem_singleton.mpr rfl⟩
  let PNice := M.powersetIn (Chkω.prod (cohenPSet M))
  have hvDotAllFunc : ZFSet.IsFunc X₂ PNice vDotAll := by
    dsimp only [PNice]; rw [← hChkωEq]; exact hvDotAllFunc0
  let PΩ2 := M.powersetIn Ω2
  have hPΩ2M : PΩ2 ∈ M := hzf.powersetIn_mem hΩ₂M
  let hPairSSupp := stDef_pairPairMem_const hzf ⟨SSuppAll, hSSuppAllM⟩
  let RSfam := (X₁.prod PΩ2).sep fun r ↦ ∃ u S : M,
    r = ZFSet.pair u.1 S.1 ∧
    ∀ α : M, α.1 ∈ Ω2 →
      (α.1 ∈ S.1 ↔ ∃ l S₀ : M, l.1 ∈ Ω0 ∧ ZFSet.pair (ZFSet.pair u.1 l.1) S₀.1 ∈ SSuppAll ∧
        α.1 ∈ S₀.1)
  have hRSfamM : RSfam ∈ M :=
    (StDef.congr (fun xs ↦ by simp only [Function.comp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]) <|
      StDef.ex <| StDef.ex <|
        ((isDef_isPair htr).relabel (![1, 0, 2] : Fin 3 → Fin 3)).and <|
        StDef.all <| (StDef.of_mem_const 0 ⟨Ω2, hΩ₂M⟩).imp <|
          (StDef.of_mem 0 1).iff <| StDef.ex <| StDef.ex <|
            (StDef.of_mem_const 1 ⟨Ω0, hωM⟩).and <|
            (hPairSSupp.relabel (![4, 1, 0] : Fin 3 → Fin 6)).and (StDef.of_mem 2 0)).sep_mem
      htr hcomp (hrud.prod_mem hX₁M hPΩ2M)
  have hSωBuild : ∀ u ∈ X₁,
      ∃ Fω ∈ M, ZFSet.IsFunc Ω0 PΩ2 Fω ∧
        (∀ l ∈ Ω0, ZFSet.zfApp Fω l = ZFSet.zfApp SSuppAll (ZFSet.pair u l)) ∧
        M.IsModelCountable Fω.ran.sUnion := by
    intro u hu
    obtain ⟨Fω, hFωM, hFωFunc, hFωApp⟩ := build_slice_func hzf hX₁M hPΩ2M hSSuppAllM
      hSSuppAllFunc hu hωM Subset.rfl
    have hRanM : Fω.ran ∈ M := hzf.ran_mem hFωM
    have hFωDomRan : ZFSet.IsFunc Ω0 Fω.ran Fω :=
      ⟨fun z hz ↦ by
        obtain ⟨l, hl, _, _, rfl⟩ := ZFSet.mem_prod.mp (hFωFunc.1 hz)
        exact ZFSet.pair_mem_prod.mpr ⟨hl, ZFSet.mem_ran_iff.mpr ⟨l, hz⟩⟩, hFωFunc.2⟩
    have hRanCnt : M.IsModelCountable Fω.ran :=
      isModelCountable_of_surj_in hM hωM hRanM hωCnt hFωM hFωDomRan fun S₀ hS₀ ↦ by
        obtain ⟨l, hlS₀⟩ := ZFSet.mem_ran_iff.mp hS₀
        exact ⟨l, (ZFSet.pair_mem_prod.mp (hFωFunc.1 hlS₀)).1, hlS₀⟩
    have hUnionCnt : M.IsModelCountable Fω.ran.sUnion :=
      hM.isModelCountable_sUnion hRanCnt fun S₀ hS₀ ↦ by
        obtain ⟨l, hlS₀⟩ := ZFSet.mem_ran_iff.mp hS₀
        have hl := (ZFSet.pair_mem_prod.mp (hFωFunc.1 hlS₀)).1
        rw [(zfApp_eq_of_isPartialFunc hFωFunc.isPartialFunc hlS₀).symm.trans (hFωApp l hl)]
        exact (hSSuppAll_spec (ZFSet.pair u l) (ZFSet.pair_mem_prod.mpr ⟨hu, hl⟩)).1
    exact ⟨Fω, hFωM, hFωFunc, hFωApp, hUnionCnt⟩
  have hRSfamTot : ∀ u ∈ X₁, ∃ S ∈ PΩ2, ZFSet.pair u S ∈ RSfam := by
    intro u hu
    have huM := htr.mem_of_mem hX₁M hu
    obtain ⟨Fω, hFωM, hFωFunc, hFωApp, _⟩ := hSωBuild u hu
    let S := Fω.ran.sUnion
    have hSM : S ∈ M := hrud.sUnion_mem (hzf.ran_mem hFωM)
    have hSSub : S ⊆ Ω2 := fun α hα ↦ by
      obtain ⟨S₀, hS₀R, hαS₀⟩ := ZFSet.mem_sUnion.mp hα
      obtain ⟨l, hlS₀⟩ := ZFSet.mem_ran_iff.mp hS₀R
      exact (mem_powersetIn_iff.mp (ZFSet.pair_mem_prod.mp (hFωFunc.1 hlS₀)).2).1 hαS₀
    have hSP : S ∈ PΩ2 := mem_powersetIn_iff.mpr ⟨hSSub, hSM⟩
    refine ⟨S, hSP, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hu, hSP⟩,
      ⟨u, huM⟩, ⟨S, hSM⟩, rfl, fun α _ ↦ ?_⟩⟩
    change α.1 ∈ S ↔ _
    constructor
    · intro hαS
      obtain ⟨S₀, hS₀R, hαS₀⟩ := ZFSet.mem_sUnion.mp hαS
      obtain ⟨l, hlS₀⟩ := ZFSet.mem_ran_iff.mp hS₀R
      have hl := (ZFSet.pair_mem_prod.mp (hFωFunc.1 hlS₀)).1
      have hS₀Eq := (zfApp_eq_of_isPartialFunc hFωFunc.isPartialFunc hlS₀).symm.trans (hFωApp l hl)
      have hS₀M := (mem_powersetIn_iff.mp (zfApp_mem_of_isFunc hSSuppAllFunc
        (ZFSet.pair_mem_prod.mpr ⟨hu, hl⟩))).2
      exact ⟨⟨l, htr.mem_of_mem hωM hl⟩, ⟨S₀, hS₀Eq ▸ hS₀M⟩, hl,
        hS₀Eq ▸ isFunc_pair_zfApp_mem hSSuppAllFunc (ZFSet.pair_mem_prod.mpr ⟨hu, hl⟩), hαS₀⟩
    · rintro ⟨l, S₀, hl, hmem, hαS₀⟩
      have hS₀Eq : S₀.1 = ZFSet.zfApp Fω l.1 :=
        (zfApp_eq_of_isPartialFunc hSSuppAllFunc.isPartialFunc hmem).symm.trans
          (hFωApp l.1 hl).symm
      exact ZFSet.mem_sUnion.mpr ⟨S₀.1, ZFSet.mem_ran_iff.mpr
        ⟨l.1, hS₀Eq ▸ isFunc_pair_zfApp_mem hFωFunc hl⟩, hαS₀⟩
  obtain ⟨Sfam, hSfamM, hSfamFunc, hSfamR⟩ :=
    hM.exists_choice_func hX₁M hPΩ2M hRSfamM hRSfamTot
  have hSfam_supp : ∀ u ∈ X₁, ∀ l ∈ Ω0,
      ZFSet.zfApp SSuppAll (ZFSet.pair u l) ⊆ ZFSet.zfApp Sfam u := by
    intro u hu l hl α hα
    obtain ⟨_, u', S', hEq, hiff⟩ := ZFSet.mem_sep.mp
      (hSfamR u _ (isFunc_pair_zfApp_mem hSfamFunc hu))
    obtain ⟨eu, eS⟩ := ZFSet.pair_injective hEq
    have hSuSub := (mem_powersetIn_iff.mp (zfApp_mem_of_isFunc hSSuppAllFunc
      (ZFSet.pair_mem_prod.mpr ⟨hu, hl⟩))).1
    have hαΩ := hSuSub hα; rw [eS]
    exact (hiff ⟨α, htr.mem_of_mem hΩ₂M hαΩ⟩ hαΩ).mpr ⟨⟨l, htr.mem_of_mem hωM hl⟩,
      ⟨_, (mem_powersetIn_iff.mp (zfApp_mem_of_isFunc hSSuppAllFunc
        (ZFSet.pair_mem_prod.mpr ⟨hu, hl⟩))).2⟩,
      hl, eu ▸ isFunc_pair_zfApp_mem hSSuppAllFunc (ZFSet.pair_mem_prod.mpr ⟨hu, hl⟩), hα⟩
  have hSfamCnt : ∀ n ∈ Ω0, ∀ α ∈ Ω2, M.IsModelCountable (ZFSet.zfApp Sfam (ZFSet.pair n α)) := by
    intro n hn α hα
    have hu : ZFSet.pair n α ∈ X₁ := ZFSet.pair_mem_prod.mpr ⟨hn, hα⟩
    obtain ⟨Fω, _, hFωFunc, hFωApp, hUCnt⟩ := hSωBuild _ hu
    obtain ⟨_, u', S', hEq, hiff⟩ := ZFSet.mem_sep.mp
      (hSfamR _ _ (isFunc_pair_zfApp_mem hSfamFunc hu))
    obtain ⟨eu, eS⟩ := ZFSet.pair_injective hEq
    have hSub := (mem_powersetIn_iff.mp (zfApp_mem_of_isFunc hSfamFunc hu)).1
    have hSM := (mem_powersetIn_iff.mp (zfApp_mem_of_isFunc hSfamFunc hu)).2
    have hSubU : ZFSet.zfApp Sfam (ZFSet.pair n α) ⊆ Fω.ran.sUnion := by
      intro β hβ
      have hβΩ := hSub hβ
      obtain ⟨l, S₀, hl, hmem, hβS₀⟩ := (hiff ⟨β, htr.mem_of_mem hΩ₂M hβΩ⟩ hβΩ).mp (eS ▸ hβ)
      have hS₀Eq := (zfApp_eq_of_isPartialFunc hSSuppAllFunc.isPartialFunc (eu ▸ hmem)).symm.trans
        (hFωApp l.1 hl).symm
      exact ZFSet.mem_sUnion.mpr
        ⟨S₀.1, ZFSet.mem_ran_iff.mpr ⟨l.1, hS₀Eq ▸ isFunc_pair_zfApp_mem hFωFunc hl⟩, hβS₀⟩
    exact hzf.isModelCountable_mono hSM hSubU hUCnt
  refine ⟨F_big, hF_big_func, CurryF, hCurryFM, vDotAll, hvDotAllM, Sfam, hSfamM,
    hCurryFFunc, hvDotAllFunc, hSfamFunc, hCurryF_iff, hvDotAll_eq, hF_big_val', hSfamCnt,
    fun n hn α hα l hl ↦ ?_⟩
  have hu : ZFSet.pair n α ∈ X₁ := ZFSet.pair_mem_prod.mpr ⟨hn, hα⟩
  exact hasSupport_mono (fun x hx ↦ hSfam_supp _ hu l hl hx)
    (hSSuppAll_spec _ (ZFSet.pair_mem_prod.mpr ⟨hu, hl⟩)).2

end CurryingAndExtraction

end Papers.arxiv_2412_11191

end
