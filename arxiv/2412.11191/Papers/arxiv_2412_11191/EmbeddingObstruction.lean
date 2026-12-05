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

public import Papers.arxiv_2412_11191.CohenContinuum

/-!
# Uniform Bijection Extensions and Matching Involutions on $(\omega_2)^M$

This module develops the internal permutation-extension and involution-gluing machinery inside any
transitive $\mathrm{ZFC}$-model class `M : ZFClass.{u}` used to prove Lemma `\label{permutations13}`
in Section 3 of Damian Głodkowski and Piotr Koszmider, *Products of C*-algebras that do not embed
into the Calkin algebra* (`arXiv:2412.11191`), under standard Lean axioms:

1. **Internal bijections and matching involutions (`ModelOmegaTwoPerm.ofZFBijection`,
   `MatchingInvolution`, `glueMatchingInvolution`)**: constructing internal permutations of
   $(\omega_2)^M$ and gluing involutions $\sigma_{\alpha,\beta}$ matching $S_\alpha \leftrightarrow
   S_\beta$, fixing $\Delta = S_\alpha \cap S_\beta$ pointwise, and transporting nice
   $\mathbb{P}$-names.
2. **Countable bijection extension (`exists_bij_extension_omegaTwo`)**: extending any internal
   bijection between countable subsets $U, V \subseteq (\omega_2)^M$ to an internal permutation of
   $(\omega_2)^M$.
3. **Uniform permutation family over a $\Delta$-system (`exists_uniform_family_perm_of_ch`)**:
   thinning an $(\omega_2)^M$-sized $\Delta$-system $(S_\alpha)_{\alpha \in A}$ to a uniform petal
   order-type and selecting an internal family of permutations mapping each $S_\alpha$ onto a
   common subset $V_0 \subseteq \omega$ while agreeing on the root $\Delta$.

## Main declarations

- `Papers.arxiv_2412_11191.ModelOmegaTwoPerm.ofZFBijection`
- `Papers.arxiv_2412_11191.MatchingInvolution`
- `Papers.arxiv_2412_11191.glueMatchingInvolution`
- `Papers.arxiv_2412_11191.exists_bij_extension_omegaTwo`
- `Papers.arxiv_2412_11191.exists_uniform_family_perm_of_ch`

## Source correspondence

- `main.tex` (`arXiv:2412.11191`, Section 3, proof of
  `\label{permutations13}`, lines 705–731).

## Formalization Notes

None.
-/

public section

open Set FirstOrder Language ZFClass

namespace Papers.arxiv_2412_11191

universe u

/-! ### 1. Involution Extraction from $\Delta$-Systems under $\mathsf{CH}$ -/

section InvolutionFamily

theorem isFunc_pair_zfApp_mem {A B F a : ZFSet.{u}}
    (hF : ZFSet.IsFunc A B F) (ha : a ∈ A) :
    ZFSet.pair a (ZFSet.zfApp F a) ∈ F := by
  obtain ⟨y, hy, _⟩ := hF.2 a ha
  exact ZFSet.pair_zfApp_mem (ZFSet.mem_dom_iff.mpr ⟨y, hy⟩)

/-- Construct a `ModelOmegaTwoPerm M` directly from an internal bijection `fBij ∈ M` of
`M.modelOmegaTwo.toZFSet`. -/
@[expose] noncomputable def ModelOmegaTwoPerm.ofZFBijection {M : ZFClass.{u}}
    {fBij : ZFSet.{u}} (hfBijM : fBij ∈ M)
    (hfBij : ZFSet.IsZFBijection M.modelOmegaTwo.toZFSet M.modelOmegaTwo.toZFSet fBij) :
    ModelOmegaTwoPerm M where
  perm :=
    { toFun := fun α ↦
        let h := hfBij.1.2 α.1 α.2
        ⟨Classical.choose h, (ZFSet.pair_mem_prod.mp (hfBij.1.1 (Classical.choose_spec h).1)).2⟩
      invFun := fun β ↦
        let h := hfBij.2.2 β.1 β.2
        ⟨Classical.choose h, (Classical.choose_spec h).1⟩
      left_inv := fun α ↦ Subtype.ext <| by
        let h1 := hfBij.1.2 α.1 α.2; let y := Classical.choose h1
        have hy : ZFSet.pair α.1 y ∈ fBij := (Classical.choose_spec h1).1
        have hyΩ := (ZFSet.pair_mem_prod.mp (hfBij.1.1 hy)).2; let h2 := hfBij.2.2 y hyΩ
        exact hfBij.2.1 (Classical.choose h2) (Classical.choose_spec h2).1 α.1 α.2 y
          (Classical.choose_spec h2).2 hy
      right_inv := fun β ↦ Subtype.ext <| by
        let h2 := hfBij.2.2 β.1 β.2; let x := Classical.choose h2
        have hxΩ : x ∈ M.modelOmegaTwo.toZFSet := (Classical.choose_spec h2).1
        have hxy : ZFSet.pair x β.1 ∈ fBij := (Classical.choose_spec h2).2
        exact ((Classical.choose_spec (hfBij.1.2 x hxΩ)).2 β.1 hxy).symm }
  graph := fBij
  graph_mem := hfBijM
  isZFBijection := hfBij
  mem_graph_iff := fun α β ↦ by
    dsimp only [Equiv.coe_fn_mk]; let h1 := hfBij.1.2 α.1 α.2
    refine ⟨fun hmem ↦ Subtype.ext ((Classical.choose_spec h1).2 β.1 hmem).symm, fun hEq ↦ ?_⟩
    rw [← congrArg Subtype.val hEq]; exact (Classical.choose_spec h1).1

@[simp]
theorem ModelOmegaTwoPerm.ofZFBijection_graph {M : ZFClass.{u}}
    {fBij : ZFSet.{u}} (hfBijM : fBij ∈ M)
    (hfBij : ZFSet.IsZFBijection M.modelOmegaTwo.toZFSet M.modelOmegaTwo.toZFSet fBij) :
    (ModelOmegaTwoPerm.ofZFBijection hfBijM hfBij).graph = fBij := rfl

/-- An internal involution on $(\omega_2)^M$ in `M` matching `S₁` and `S₂`, fixing `Δ`
pointwise, and transporting `vDot(α, l) ↦ vDot(β, l)` for all `l ∈ ω`. -/
structure MatchingInvolution (M : ZFClass.{u}) (S₁ S₂ Δ vDot α β : ZFSet.{u}) where
  /-- The underlying `M`-definable permutation of $(\omega_2)^M$. -/
  perm : ModelOmegaTwoPerm M
  /-- The permutation is an involution ($\sigma \circ \sigma = \mathrm{id}$). -/
  involutive : ∀ x : OmegaTwoIdx M, perm.perm (perm.perm x) = x
  /-- The permutation maps `S₁` bijectively onto `S₂`. -/
  maps_supp : ∀ x : OmegaTwoIdx M, x.1 ∈ S₁ ↔ (perm.perm x).1 ∈ S₂
  /-- The permutation fixes the $\Delta$-system root `Δ` pointwise. -/
  fixes_root : ∀ x : OmegaTwoIdx M, x.1 ∈ Δ → perm.perm x = x
  /-- Lifting along `perm` sends `vDot(α, l)` to `vDot(β, l)` for every `l ∈ ω`. -/
  lifts_names : ∀ l ∈ Ordinal.omega0.toZFSet,
    permLiftName perm.perm (ZFSet.zfApp vDot (ZFSet.pair α l)) =
      ZFSet.zfApp vDot (ZFSet.pair β l)

/-- Gluing an involution on `OmegaTwoIdx M` from a bijection `τ : OmegaTwoIdx M ≃ OmegaTwoIdx M`
that maps `S₁` onto `S₂` and fixes `Δ = S₁ ∩ S₂` pointwise:
define `σ(x) = τ(x)` on `S₁`, `τ⁻¹(x)` on `S₂ \ S₁`, and `x` outside `S₁ ∪ S₂`. -/
noncomputable def glueMatchingInvolution {M : ZFClass.{u}}
    (τ : Equiv.Perm (OmegaTwoIdx M)) (S₁ S₂ : Set (OmegaTwoIdx M))
    (hBij : ∀ x, x ∈ S₁ ↔ τ x ∈ S₂)
    (hFix : ∀ x ∈ S₁ ∩ S₂, τ x = x) : Equiv.Perm (OmegaTwoIdx M) where
  toFun x := by
    classical
    exact if hx₁ : x ∈ S₁ then τ x
    else if hx₂ : x ∈ S₂ then τ.symm x
    else x
  invFun x := by
    classical
    exact if hx₁ : x ∈ S₁ then τ x
    else if hx₂ : x ∈ S₂ then τ.symm x
    else x
  left_inv x := by
    classical
    by_cases hx₁ : x ∈ S₁
    · have hτx₂ : τ x ∈ S₂ := (hBij x).mp hx₁
      by_cases hτx₁ : τ x ∈ S₁
      · have hinter : τ x ∈ S₁ ∩ S₂ := ⟨hτx₁, hτx₂⟩
        have hτfix : τ (τ x) = τ x := hFix (τ x) hinter
        have hxEq : τ x = x := τ.injective hτfix
        simp [hx₁, hxEq]
      · simp [hx₁, hτx₁, hτx₂]
    · by_cases hx₂ : x ∈ S₂
      · have hsym₁ : τ.symm x ∈ S₁ := (hBij (τ.symm x)).mpr (by simp [hx₂])
        simp [hx₁, hx₂, hsym₁]
      · simp [hx₁, hx₂]
  right_inv x := by
    classical
    by_cases hx₁ : x ∈ S₁
    · have hτx₂ : τ x ∈ S₂ := (hBij x).mp hx₁
      by_cases hτx₁ : τ x ∈ S₁
      · have hinter : τ x ∈ S₁ ∩ S₂ := ⟨hτx₁, hτx₂⟩
        have hτfix : τ (τ x) = τ x := hFix (τ x) hinter
        have hxEq : τ x = x := τ.injective hτfix
        simp [hx₁, hxEq]
      · simp [hx₁, hτx₁, hτx₂]
    · by_cases hx₂ : x ∈ S₂
      · have hsym₁ : τ.symm x ∈ S₁ := (hBij (τ.symm x)).mpr (by simp [hx₂])
        simp [hx₁, hx₂, hsym₁]
      · simp [hx₁, hx₂]

theorem glueMatchingInvolution_apply {M : ZFClass.{u}}
    (τ : Equiv.Perm (OmegaTwoIdx M)) (S₁ S₂ : Set (OmegaTwoIdx M))
    (hBij : ∀ x, x ∈ S₁ ↔ τ x ∈ S₂)
    (hFix : ∀ x ∈ S₁ ∩ S₂, τ x = x) (x : OmegaTwoIdx M) :
    glueMatchingInvolution τ S₁ S₂ hBij hFix x = by
      classical
      exact if x ∈ S₁ then τ x else if x ∈ S₂ then τ.symm x else x := by
  classical
  rfl

theorem glueMatchingInvolution_involutive {M : ZFClass.{u}}
    (τ : Equiv.Perm (OmegaTwoIdx M)) (S₁ S₂ : Set (OmegaTwoIdx M))
    (hBij : ∀ x, x ∈ S₁ ↔ τ x ∈ S₂)
    (hFix : ∀ x ∈ S₁ ∩ S₂, τ x = x) (x : OmegaTwoIdx M) :
    glueMatchingInvolution τ S₁ S₂ hBij hFix
      (glueMatchingInvolution τ S₁ S₂ hBij hFix x) = x :=
  (glueMatchingInvolution τ S₁ S₂ hBij hFix).left_inv x

theorem glueMatchingInvolution_maps_supp {M : ZFClass.{u}}
    (τ : Equiv.Perm (OmegaTwoIdx M)) (S₁ S₂ : Set (OmegaTwoIdx M))
    (hBij : ∀ x, x ∈ S₁ ↔ τ x ∈ S₂)
    (hFix : ∀ x ∈ S₁ ∩ S₂, τ x = x) (x : OmegaTwoIdx M) :
    x ∈ S₁ ↔ glueMatchingInvolution τ S₁ S₂ hBij hFix x ∈ S₂ := by
  classical
  dsimp [glueMatchingInvolution, Equiv.coe_fn_mk]
  split_ifs with hx₁ hx₂
  · exact hBij x
  · refine ⟨fun h ↦ (hx₁ h).elim, fun h ↦ ?_⟩
    have h1 : τ.symm x ∈ S₁ := (hBij (τ.symm x)).mpr (by simp [hx₂])
    have hinter : τ.symm x ∈ S₁ ∩ S₂ := ⟨h1, h⟩
    have hfix := hFix (τ.symm x) hinter
    rw [Equiv.apply_symm_apply] at hfix
    exact (hx₁ (hfix ▸ h1)).elim
  · exact ⟨fun h ↦ (hx₁ h).elim, fun h ↦ (hx₂ h).elim⟩

theorem glueMatchingInvolution_fixes_root {M : ZFClass.{u}}
    (τ : Equiv.Perm (OmegaTwoIdx M)) (S₁ S₂ : Set (OmegaTwoIdx M))
    (hBij : ∀ x, x ∈ S₁ ↔ τ x ∈ S₂)
    (hFix : ∀ x ∈ S₁ ∩ S₂, τ x = x) {x : OmegaTwoIdx M} (hx : x ∈ S₁ ∩ S₂) :
    glueMatchingInvolution τ S₁ S₂ hBij hFix x = x := by
  classical
  have hx₁ : x ∈ S₁ := hx.1
  dsimp [glueMatchingInvolution, Equiv.coe_fn_mk]
  split_ifs
  exact hFix x hx

theorem glueMatchingInvolution_lifts_names {M : ZFClass.{u}}
    (τ : Equiv.Perm (OmegaTwoIdx M)) (S₁ S₂ : Set (OmegaTwoIdx M))
    (hBij : ∀ x, x ∈ S₁ ↔ τ x ∈ S₂)
    (hFix : ∀ x ∈ S₁ ∩ S₂, τ x = x)
    {v : ZFSet.{u}} (hv : HasSupport S₁ v) :
    permLiftName (glueMatchingInvolution τ S₁ S₂ hBij hFix) v = permLiftName τ v := by
  classical
  have hagree : ∀ x ∈ S₁, glueMatchingInvolution τ S₁ S₂ hBij hFix x = τ x := by
    intro x hx
    dsimp [glueMatchingInvolution, Equiv.coe_fn_mk]
    split_ifs
    rfl
  induction v using (InvImage.wf ZFSet.rank wellFounded_lt).induction with
  | h v ih =>
    ext z
    by_cases hp : ∃ y p, z = ZFSet.pair y p
    · obtain ⟨y', p', rfl⟩ := hp
      rw [pair_mem_permLiftName_iff, pair_mem_permLiftName_iff]
      refine ⟨fun ⟨y, p, hmem, hyEq, hpEq⟩ ↦ ⟨y, p, hmem, ?_, ?_⟩,
        fun ⟨y, p, hmem, hyEq, hpEq⟩ ↦ ⟨y, p, hmem, ?_, ?_⟩⟩
      · obtain ⟨_, hvy⟩ := (hasSupport_iff.mp hv) y p hmem
        exact hyEq.trans (ih y (ZFSet.rank_lt_of_pair_mem hmem) hvy)
      · obtain ⟨⟨q, rfl, hqS⟩, _⟩ := (hasSupport_iff.mp hv) y p hmem
        rw [hpEq, permZF_toZFSet, permZF_toZFSet]
        refine congrArg CohenCond.toZFSet ?_
        ext ⟨β, b⟩
        rw [CohenCond.mem_permLiftCond_graph, CohenCond.mem_permLiftCond_graph]
        constructor
        · intro hm
          have hsymS : (glueMatchingInvolution τ S₁ S₂ hBij hFix).symm β ∈ S₁ :=
            hqS (CohenCond.mem_dom_iff.mpr ⟨b, hm⟩)
          have hβEq : τ ((glueMatchingInvolution τ S₁ S₂ hBij hFix).symm β) = β := by
            rw [← hagree _ hsymS, Equiv.apply_symm_apply]
          have hsymEq : τ.symm β = (glueMatchingInvolution τ S₁ S₂ hBij hFix).symm β :=
            (Equiv.symm_apply_eq τ).mpr hβEq.symm
          rwa [hsymEq]
        · intro hm
          have hsymS : τ.symm β ∈ S₁ := hqS (CohenCond.mem_dom_iff.mpr ⟨b, hm⟩)
          have hβEq : glueMatchingInvolution τ S₁ S₂ hBij hFix (τ.symm β) = β := by
            rw [hagree _ hsymS, Equiv.apply_symm_apply]
          have hsymEq : (glueMatchingInvolution τ S₁ S₂ hBij hFix).symm β = τ.symm β :=
            (Equiv.symm_apply_eq _).mpr hβEq.symm
          rwa [hsymEq]
      · obtain ⟨_, hvy⟩ := (hasSupport_iff.mp hv) y p hmem
        exact hyEq.trans (ih y (ZFSet.rank_lt_of_pair_mem hmem) hvy).symm
      · obtain ⟨⟨q, rfl, hqS⟩, _⟩ := (hasSupport_iff.mp hv) y p hmem
        rw [hpEq, permZF_toZFSet, permZF_toZFSet]
        refine congrArg CohenCond.toZFSet ?_
        ext ⟨β, b⟩
        rw [CohenCond.mem_permLiftCond_graph, CohenCond.mem_permLiftCond_graph]
        constructor
        · intro hm
          have hsymS : τ.symm β ∈ S₁ := hqS (CohenCond.mem_dom_iff.mpr ⟨b, hm⟩)
          have hβEq : glueMatchingInvolution τ S₁ S₂ hBij hFix (τ.symm β) = β := by
            rw [hagree _ hsymS, Equiv.apply_symm_apply]
          have hsymEq : (glueMatchingInvolution τ S₁ S₂ hBij hFix).symm β = τ.symm β :=
            (Equiv.symm_apply_eq _).mpr hβEq.symm
          rwa [hsymEq]
        · intro hm
          have hsymS : (glueMatchingInvolution τ S₁ S₂ hBij hFix).symm β ∈ S₁ :=
            hqS (CohenCond.mem_dom_iff.mpr ⟨b, hm⟩)
          have hβEq : τ ((glueMatchingInvolution τ S₁ S₂ hBij hFix).symm β) = β := by
            rw [← hagree _ hsymS, Equiv.apply_symm_apply]
          have hsymEq : τ.symm β = (glueMatchingInvolution τ S₁ S₂ hBij hFix).symm β :=
            (Equiv.symm_apply_eq τ).mpr hβEq.symm
          rwa [hsymEq]
    · rw [nonpair_mem_permLiftName_iff _ hp, nonpair_mem_permLiftName_iff _ hp]

private theorem toZFSet_subset_of_le {α β : Ordinal.{u}} (h : α ≤ β) :
    α.toZFSet ⊆ β.toZFSet := by
  intro x hx
  obtain ⟨ξ, hξ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
  exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hξ.trans_le h)

private lemma modelOmegaTwo_card_mem_obs {M : ZFClass.{u}} (hZF : M.IsZFModel) :
    M.IsInnerModelCardinal M.modelOmegaOne ∧ M.modelOmegaOne.toZFSet ∈ M ∧
    M.IsInnerModelCardinal M.modelOmegaTwo ∧ M.modelOmegaTwo.toZFSet ∈ M :=
  ⟨hZF.modelOmegaOne_spec.2.1, hZF.modelOmegaOne_spec.2.1.1,
   (hZF.stInnrModelOrdSucc_spc hZF.modelOmegaOne_spec.2.1.1).2.1,
   (hZF.stInnrModelOrdSucc_spc hZF.modelOmegaOne_spec.2.1.1).2.1.1⟩

/-- Bijection extension in `M`: any bijection `ψ ∈ M` between two internally countable subsets
`U, V ⊆ M.modelOmegaTwo.toZFSet` extends to an internal bijection `σ : ModelOmegaTwoPerm M`
of `M.modelOmegaTwo.toZFSet`. -/
theorem exists_bij_extension_omegaTwo {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {U V ψ : ZFSet.{u}} (hUM : U ∈ M) (hVM : V ∈ M) (hψM : ψ ∈ M)
    (hUSub : U ⊆ M.modelOmegaTwo.toZFSet) (hVSub : V ⊆ M.modelOmegaTwo.toZFSet)
    (hUCnt : M.IsModelCountable U) (hVCnt : M.IsModelCountable V)
    (hψ : ZFSet.IsZFBijection U V ψ) :
    ∃ σ : ModelOmegaTwoPerm M,
      ∀ x (hx : x ∈ U), ZFSet.pair x (σ.perm ⟨x, hUSub hx⟩).1 ∈ ψ := by
  classical
  let hZF := hM.isZFModel; let htr := hZF.isTransitiveClass
  let hrud := hZF.isRudimentaryClosed; let hcomp := hZF.satisfiesComprehension
  have hωM := hZF.stOmg0_toZFSet_mem; have hωSpec := hZF.modelOmegaOne_spec
  obtain ⟨hω1Card, hω1M, hω2Card, hω2M⟩ := modelOmegaTwo_card_mem_obs hZF
  have hω2Spec := hZF.stInnrModelOrdSucc_spc hω1M
  have hComplementEquiv : ∀ W ∈ M, W ⊆ M.modelOmegaTwo.toZFSet → M.IsModelCountable W →
      ∃ e ∈ M, ZFSet.IsZFBijection M.modelOmegaTwo.toZFSet (M.modelOmegaTwo.toZFSet \ W) e := by
    intro W hWM hWSub hWCnt
    have hDiffM : M.modelOmegaTwo.toZFSet \ W ∈ M := hrud.sdiff_mem hω2M hWM
    let idDiff := ((M.modelOmegaTwo.toZFSet \ W).prod M.modelOmegaTwo.toZFSet).sep fun z ↦
      ∃ x : M, x.1 ∈ M.modelOmegaTwo.toZFSet \ W ∧ z = ZFSet.pair x.1 x.1
    have hidDiffM : idDiff ∈ M :=
      (StDef.congr (fun xs ↦ by simp only [Function.comp_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]) <|
        StDef.ex ((StDef.of_mem_const 0 ⟨_, hDiffM⟩).and
          ((isDef_isPair htr).relabel (![0, 0, 1] : Fin 3 → Fin 2)))).sep_mem
        htr hcomp (hrud.prod_mem hDiffM hω2M)
    have hidDiffInj :
        ZFSet.IsZFInjection (M.modelOmegaTwo.toZFSet \ W) M.modelOmegaTwo.toZFSet idDiff :=
      ⟨⟨ZFSet.sep_subset, fun x hx ↦ ⟨x, ZFSet.mem_sep.mpr
          ⟨ZFSet.pair_mem_prod.mpr ⟨hx, (ZFSet.mem_sdiff.mp hx).1⟩,
            ⟨x, htr.mem_of_mem hDiffM hx⟩, hx, rfl⟩,
        fun y hy ↦ by
          obtain ⟨_, x', _, hpEq⟩ := ZFSet.mem_sep.mp hy
          obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hpEq
          rfl⟩⟩,
       fun x₁ _ x₂ _ y h1 h2 ↦ by
        obtain ⟨_, a₁, _, hp1⟩ := ZFSet.mem_sep.mp h1
        obtain ⟨_, a₂, _, hp2⟩ := ZFSet.mem_sep.mp h2
        obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hp1
        obtain ⟨rfl, ey⟩ := ZFSet.pair_injective hp2
        exact ey⟩
    obtain ⟨π2, hπ2M, hπ2⟩ :=
      hZF.stExst_isZFInjection_prod_self (hωSpec.1.le.trans hω2Spec.1.le) hω2Card
    have hAppDef : M.StDef 3 (fun zs ↦ ZFSet.pair (ZFSet.pair (zs 0).1 (zs 1).1) (zs 2).1 ∈ π2) :=
      StDef.congr (fun zs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        exact ⟨fun h ↦ ⟨⟨_, hrud.pair_mem (zs 0).2 (zs 1).2⟩, rfl, h⟩,
          fun ⟨_, e, h⟩ ↦ by rw [← e]; exact h⟩) <|
      StDef.ex (((isDef_isPair htr).relabel (![1, 2, 0] : Fin 3 → Fin 4)).and
        (stDef_pairMem_const htr ⟨π2, hπ2M⟩ 0 3))
    let R := (M.modelOmegaTwo.toZFSet.prod (M.modelOmegaTwo.toZFSet \ W)).sep fun z ↦
      ∃ α β y : M, α.1 ∈ M.modelOmegaTwo.toZFSet ∧ β.1 ∈ M.modelOmegaOne.toZFSet ∧
        y.1 ∈ M.modelOmegaTwo.toZFSet \ W ∧ z = ZFSet.pair α.1 y.1 ∧
        ZFSet.pair (ZFSet.pair β.1 α.1) y.1 ∈ π2
    have hRM : R ∈ M :=
      (StDef.congr (fun xs ↦ by simp only [Function.comp_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]) <|
        StDef.ex <| StDef.ex <| StDef.ex <|
          (StDef.of_mem_const 2 ⟨_, hω2M⟩).and <|
          (StDef.of_mem_const 1 ⟨_, hω1M⟩).and <|
          (StDef.of_mem_const 0 ⟨_, hDiffM⟩).and <|
          ((isDef_isPair htr).relabel (![2, 0, 3] : Fin 3 → Fin 4)).and <|
          (hAppDef.relabel (![1, 2, 0] : Fin 3 → Fin 4))).sep_mem
        htr hcomp (hrud.prod_mem hω2M hDiffM)
    have hRTot : ∀ α ∈ M.modelOmegaTwo.toZFSet,
        ∃ y ∈ M.modelOmegaTwo.toZFSet \ W, ZFSet.pair α y ∈ R := by
      intro α hα
      by_contra hno
      push Not at hno
      let f1 := (M.modelOmegaOne.toZFSet.prod W).sep fun q ↦
        ∃ β w : M, β.1 ∈ M.modelOmegaOne.toZFSet ∧
          q = ZFSet.pair β.1 w.1 ∧ ZFSet.pair (ZFSet.pair β.1 α) w.1 ∈ π2
      have hf1M : f1 ∈ M := by
        refine (StDef.congr (fun xs ↦ ?_) <|
          StDef.ex <| StDef.ex <|
            (StDef.of_mem_const 1 ⟨_, hω1M⟩).and <|
            ((isDef_isPair htr).relabel (![1, 0, 2] : Fin 3 → Fin 3)).and <|
            (((hAppDef.relabel (![2, 0, 1] : Fin 3 → Fin 3)).fix
              ⟨α, htr.mem_of_mem hω2M hα⟩).relabel (![0, 1] : Fin 2 → Fin 3))).sep_mem
          htr hcomp (hrud.prod_mem hω1M hWM)
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hf1Inj : ZFSet.IsZFInjection M.modelOmegaOne.toZFSet W f1 := by
        refine ⟨⟨ZFSet.sep_subset, fun β hβ ↦ ?_⟩, fun β₁ _ β₂ _ w h1 h2 ↦ ?_⟩
        · have hβ2 : β ∈ M.modelOmegaTwo.toZFSet := toZFSet_subset_of_le hω2Spec.1.le hβ
          obtain ⟨y, hy, hyU⟩ := hπ2.1.2 (ZFSet.pair β α) (ZFSet.pair_mem_prod.mpr ⟨hβ2, hα⟩)
          have hy2 := (ZFSet.pair_mem_prod.mp (hπ2.1.1 hy)).2
          have hyW : y ∈ W := by
            by_contra hyNW
            have hyDiff : y ∈ M.modelOmegaTwo.toZFSet \ W := ZFSet.mem_sdiff.mpr ⟨hy2, hyNW⟩
            exact hno y hyDiff (ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hα, hyDiff⟩,
              ⟨α, htr.mem_of_mem hω2M hα⟩, ⟨β, htr.mem_of_mem hω1M hβ⟩,
              ⟨y, htr.mem_of_mem hDiffM hyDiff⟩, hα, hβ, hyDiff, rfl, hy⟩)
          refine ⟨y, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hβ, hyW⟩,
            ⟨β, htr.mem_of_mem hω1M hβ⟩, ⟨y, htr.mem_of_mem hWM hyW⟩, hβ, rfl, hy⟩, fun y' hy' ↦ ?_⟩
          obtain ⟨_, _, _, _, hEq, hy'π⟩ := ZFSet.mem_sep.mp hy'
          obtain ⟨eβ, ey⟩ := ZFSet.pair_injective hEq
          exact ey.trans (hyU _ (eβ ▸ hy'π))
        · obtain ⟨_, _, _, _, hEq1, h1π⟩ := ZFSet.mem_sep.mp h1
          obtain ⟨_, _, _, _, hEq2, h2π⟩ := ZFSet.mem_sep.mp h2
          obtain ⟨eβ1, ew1⟩ := ZFSet.pair_injective hEq1
          obtain ⟨eβ2, ew2⟩ := ZFSet.pair_injective hEq2
          have hp := hπ2.2 _ (ZFSet.pair_mem_prod.mp (hπ2.1.1 h1π)).1
            _ (ZFSet.pair_mem_prod.mp (hπ2.1.1 h2π)).1 _ h1π (ew1.symm.trans ew2 ▸ h2π)
          exact eβ1.trans ((ZFSet.pair_injective hp).1.trans eβ2.symm)
      obtain ⟨_, gW, hgWM, hgW⟩ := hWCnt
      have hCompM := hZF.funcComp_mem hω1M hWM hωM hf1M hgWM hf1Inj.1.1
      have hCompInj := ZFSet.isZFInjection_funcComp hf1Inj hgW
      let idω := (Ordinal.omega0.toZFSet.prod M.modelOmegaOne.toZFSet).sep fun z ↦
        ∃ n : M, n.1 ∈ Ordinal.omega0.toZFSet ∧ z = ZFSet.pair n.1 n.1
      have hidωM : idω ∈ M :=
        (StDef.congr (fun xs ↦ by simp only [Function.comp_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val]) <|
          StDef.ex ((StDef.of_mem_const 0 ⟨_, hωM⟩).and
            ((isDef_isPair htr).relabel (![0, 0, 1] : Fin 3 → Fin 2)))).sep_mem
          htr hcomp (hrud.prod_mem hωM hω1M)
      have hidωInj : ZFSet.IsZFInjection Ordinal.omega0.toZFSet M.modelOmegaOne.toZFSet idω :=
        ⟨⟨ZFSet.sep_subset, fun n hn ↦ ⟨n, ZFSet.mem_sep.mpr
            ⟨ZFSet.pair_mem_prod.mpr ⟨hn, toZFSet_subset_of_le hωSpec.1.le hn⟩,
              ⟨n, htr.mem_of_mem hωM hn⟩, hn, rfl⟩,
          fun y hy ↦ by
            obtain ⟨_, n', _, hpEq⟩ := ZFSet.mem_sep.mp hy
            obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hpEq
            rfl⟩⟩,
         fun n₁ _ n₂ _ y h1 h2 ↦ by
          obtain ⟨_, a₁, _, hp1⟩ := ZFSet.mem_sep.mp h1
          obtain ⟨_, a₂, _, hp2⟩ := ZFSet.mem_sep.mp h2
          obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hp1
          obtain ⟨rfl, ey⟩ := ZFSet.pair_injective hp2
          exact ey⟩
      obtain ⟨b, hbM, hb⟩ :=
        exists_isZFBijection_of_injections hZF hωM hω1M hidωM hCompM hidωInj hCompInj
      exact hω1Card.2 Ordinal.omega0 hωSpec.1 ⟨b, hbM, hb⟩
    obtain ⟨sel, hselM, hselF, hselR⟩ := hM.exists_choice_func hω2M hDiffM hRM hRTot
    have hselInj :
        ZFSet.IsZFInjection M.modelOmegaTwo.toZFSet (M.modelOmegaTwo.toZFSet \ W) sel := by
      refine ⟨hselF, fun α₁ hα₁ α₂ hα₂ y h1 h2 ↦ ?_⟩
      obtain ⟨_, α₁', β₁, y₁, hα₁', _, _, hp1, hπ1⟩ := ZFSet.mem_sep.mp (hselR α₁ y h1)
      obtain ⟨_, α₂', β₂, y₂, hα₂', _, _, hp2, hπ2'⟩ := ZFSet.mem_sep.mp (hselR α₂ y h2)
      obtain ⟨eα1, ey1⟩ := ZFSet.pair_injective hp1
      obtain ⟨eα2, ey2⟩ := ZFSet.pair_injective hp2
      have hp := hπ2.2 _ (ZFSet.pair_mem_prod.mp (hπ2.1.1 hπ1)).1
        _ (ZFSet.pair_mem_prod.mp (hπ2.1.1 hπ2')).1 _ hπ1 (ey1.symm.trans ey2 ▸ hπ2')
      exact eα1.trans ((ZFSet.pair_injective hp).2.trans eα2.symm)
    exact exists_isZFBijection_of_injections hZF hω2M hDiffM hselM hidDiffM hselInj hidDiffInj
  obtain ⟨eU, heUM, heU⟩ := hComplementEquiv U hUM hUSub hUCnt
  obtain ⟨eV, heVM, heV⟩ := hComplementEquiv V hVM hVSub hVCnt
  let eUInv := ZFSet.funcInv (M.modelOmegaTwo.toZFSet \ U) M.modelOmegaTwo.toZFSet eU
  have heUInvM : eUInv ∈ M := hZF.funcInv_mem hω2M (hrud.sdiff_mem hω2M hUM) heUM
  have heUInv : ZFSet.IsZFBijection (M.modelOmegaTwo.toZFSet \ U) M.modelOmegaTwo.toZFSet eUInv :=
    ZFSet.isZFBijection_funcInv heU
  let eComp := ZFSet.funcComp (M.modelOmegaTwo.toZFSet \ U) (M.modelOmegaTwo.toZFSet \ V) eUInv eV
  have heCompM : eComp ∈ M :=
    hZF.funcComp_mem (hrud.sdiff_mem hω2M hUM) hω2M (hrud.sdiff_mem hω2M hVM)
      heUInvM heVM heUInv.1.1
  have heComp :
      ZFSet.IsZFBijection (M.modelOmegaTwo.toZFSet \ U) (M.modelOmegaTwo.toZFSet \ V) eComp :=
    ZFSet.isZFBijection_funcComp heUInv heV
  let fBij := ψ ∪ eComp
  have hfBijM : fBij ∈ M := hrud.union_mem hψM heCompM
  have hfBij : ZFSet.IsZFBijection M.modelOmegaTwo.toZFSet M.modelOmegaTwo.toZFSet fBij := by
    refine ⟨⟨fun z hz ↦ ?_, fun x hx ↦ ?_⟩, fun x₁ _ x₂ _ y h1 h2 ↦ ?_, fun y hy ↦ ?_⟩
    · rcases ZFSet.mem_union.mp hz with hz1 | hz2
      · obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp (hψ.1.1 hz1)
        exact ZFSet.pair_mem_prod.mpr ⟨hUSub ha, hVSub hb⟩
      · obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp (heComp.1.1 hz2)
        exact ZFSet.pair_mem_prod.mpr ⟨(ZFSet.mem_sdiff.mp ha).1, (ZFSet.mem_sdiff.mp hb).1⟩
    · by_cases hxU : x ∈ U
      · obtain ⟨y, hy, hyU⟩ := hψ.1.2 x hxU
        refine ⟨y, ZFSet.mem_union.mpr (.inl hy), fun y' hy' ↦ ?_⟩
        rcases ZFSet.mem_union.mp hy' with h1 | h2
        · exact hyU y' h1
        · exact ((ZFSet.mem_sdiff.mp (ZFSet.pair_mem_prod.mp (heComp.1.1 h2)).1).2 hxU).elim
      · have hxD : x ∈ M.modelOmegaTwo.toZFSet \ U := ZFSet.mem_sdiff.mpr ⟨hx, hxU⟩
        obtain ⟨y, hy, hyU⟩ := heComp.1.2 x hxD
        refine ⟨y, ZFSet.mem_union.mpr (.inr hy), fun y' hy' ↦ ?_⟩
        rcases ZFSet.mem_union.mp hy' with h1 | h2
        · exact (hxU (ZFSet.pair_mem_prod.mp (hψ.1.1 h1)).1).elim
        · exact hyU y' h2
    · rcases ZFSet.mem_union.mp h1 with h1a | h1b <;> rcases ZFSet.mem_union.mp h2 with h2a | h2b
      · exact hψ.2.1 _ (ZFSet.pair_mem_prod.mp (hψ.1.1 h1a)).1
          _ (ZFSet.pair_mem_prod.mp (hψ.1.1 h2a)).1 y h1a h2a
      · exact ((ZFSet.mem_sdiff.mp (ZFSet.pair_mem_prod.mp (heComp.1.1 h2b)).2).2
          (ZFSet.pair_mem_prod.mp (hψ.1.1 h1a)).2).elim
      · exact ((ZFSet.mem_sdiff.mp (ZFSet.pair_mem_prod.mp (heComp.1.1 h1b)).2).2
          (ZFSet.pair_mem_prod.mp (hψ.1.1 h2a)).2).elim
      · exact heComp.2.1 _ (ZFSet.pair_mem_prod.mp (heComp.1.1 h1b)).1
          _ (ZFSet.pair_mem_prod.mp (heComp.1.1 h2b)).1 y h1b h2b
    · by_cases hyV : y ∈ V
      · obtain ⟨x, hxU, hxy⟩ := hψ.2.2 y hyV
        exact ⟨x, hUSub hxU, ZFSet.mem_union.mpr (.inl hxy)⟩
      · have hyD : y ∈ M.modelOmegaTwo.toZFSet \ V := ZFSet.mem_sdiff.mpr ⟨hy, hyV⟩
        obtain ⟨x, hxD, hxy⟩ := heComp.2.2 y hyD
        exact ⟨x, (ZFSet.mem_sdiff.mp hxD).1, ZFSet.mem_union.mpr (.inr hxy)⟩
  let σ : ModelOmegaTwoPerm M := ModelOmegaTwoPerm.ofZFBijection hfBijM hfBij
  refine ⟨σ, fun x hxU ↦ ?_⟩
  have hmem : ZFSet.pair x (σ.perm ⟨x, hUSub hxU⟩).1 ∈ fBij :=
    (σ.mem_graph_iff ⟨x, hUSub hxU⟩ (σ.perm ⟨x, hUSub hxU⟩)).mpr rfl
  rcases ZFSet.mem_union.mp hmem with h1 | h2
  · exact h1
  · exact ((ZFSet.mem_sdiff.mp (ZFSet.pair_mem_prod.mp (heComp.1.1 h2)).1).2 hxU).elim

/-- Composition of two internal permutations of $(\omega_2)^M$ in `M`. -/
@[expose] noncomputable def ModelOmegaTwoPerm.mul {M : ZFClass.{u}} (hZF : M.IsZFModel)
    (hω2M : M.modelOmegaTwo.toZFSet ∈ M) (σ₁ σ₂ : ModelOmegaTwoPerm M) :
    ModelOmegaTwoPerm M :=
  let g := ZFSet.funcComp M.modelOmegaTwo.toZFSet M.modelOmegaTwo.toZFSet
    σ₂.graph σ₁.graph
  have hgM : g ∈ M :=
    hZF.funcComp_mem hω2M hω2M hω2M σ₂.graph_mem σ₁.graph_mem σ₂.isZFBijection.1.1
  have hgBij : ZFSet.IsZFBijection M.modelOmegaTwo.toZFSet M.modelOmegaTwo.toZFSet g :=
    ZFSet.isZFBijection_funcComp σ₂.isZFBijection σ₁.isZFBijection
  { perm := σ₁.perm * σ₂.perm
    graph := g
    graph_mem := hgM
    isZFBijection := hgBij
    mem_graph_iff := fun α β ↦ by
      simp only [g, ZFSet.pair_mem_funcComp_iff]
      constructor
      · rintro ⟨_, _, y, hy2, hy1⟩
        have hyΩ2 := (ZFSet.pair_mem_prod.mp (σ₂.isZFBijection.1.1 hy2)).2
        have hy2' : (σ₂.perm α).1 = y :=
          congrArg Subtype.val ((σ₂.mem_graph_iff α ⟨y, hyΩ2⟩).mp hy2)
        have hy1' := (σ₁.mem_graph_iff ⟨y, hyΩ2⟩ β).mp hy1
        rw [Equiv.Perm.mul_apply]
        convert hy1' using 2
        exact Subtype.ext hy2'
      · intro hEq
        refine ⟨α.2, β.2, (σ₂.perm α).1,
          (σ₂.mem_graph_iff α (σ₂.perm α)).mpr rfl,
          (σ₁.mem_graph_iff (σ₂.perm α) β).mpr ?_⟩
        simpa [Equiv.Perm.mul_apply] using hEq }

@[simp]
theorem ModelOmegaTwoPerm.mul_perm {M : ZFClass.{u}} (hZF : M.IsZFModel)
    (hω2M : M.modelOmegaTwo.toZFSet ∈ M) (σ₁ σ₂ : ModelOmegaTwoPerm M) :
    (ModelOmegaTwoPerm.mul hZF hω2M σ₁ σ₂).perm = σ₁.perm * σ₂.perm := rfl

/-- Every internally countable set `U ∈ M` is equinumerous in `M` with a unique ordinal
`μ ≤ Ordinal.omega0`. -/
private theorem exists_ord_bijection_of_isModelCountable {M : ZFClass.{u}} (hZF : M.IsZFModel)
    {U : ZFSet.{u}} (hUCnt : M.IsModelCountable U) :
    ∃ (μ : Ordinal.{u}), μ ≤ Ordinal.omega0 ∧ μ.toZFSet ∈ M ∧
      ∃ e ∈ M, ZFSet.IsZFBijection U μ.toZFSet e := by
  let htr := hZF.isTransitiveClass
  let hrud := hZF.isRudimentaryClosed
  let hcomp := hZF.satisfiesComprehension
  have hωM := hZF.stOmg0_toZFSet_mem
  obtain ⟨hUM, g, hgM, hg⟩ := hUCnt
  let B := g.ran
  have hBM : B ∈ M := hZF.ran_mem hgM
  have hBSub : B ⊆ Ordinal.omega0.toZFSet := fun y hy ↦ by
    obtain ⟨x, hxy⟩ := ZFSet.mem_ran_iff.mp hy
    exact (ZFSet.pair_mem_prod.mp (hg.1.1 hxy)).2
  have hgBij : ZFSet.IsZFBijection U B g := by
    refine ⟨⟨fun z hz ↦ ?_, hg.1.2⟩, hg.2, fun y hy ↦ ?_⟩
    · obtain ⟨a, ha, b, _, rfl⟩ := ZFSet.mem_prod.mp (hg.1.1 hz)
      exact ZFSet.pair_mem_prod.mpr ⟨ha, ZFSet.mem_ran_iff.mpr ⟨a, hz⟩⟩
    · obtain ⟨x, hxy⟩ := ZFSet.mem_ran_iff.mp hy
      exact ⟨x, (ZFSet.pair_mem_prod.mp (hg.1.1 hxy)).1, hxy⟩
  let R := (B.prod B).sep fun p ↦ ∃ a b : M, p = ZFSet.pair a.1 b.1 ∧ a.1 ∈ b.1
  have hRM : R ∈ M :=
    (StDef.congr (fun xs ↦ by simp only [Function.comp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]) <|
      StDef.ex <| StDef.ex <|
        ((isDef_isPair htr).relabel (![1, 0, 2] : Fin 3 → Fin 3)).and
        (StDef.of_mem 1 0)).sep_mem htr hcomp (hrud.prod_mem hBM hBM)
  have hRIff : ∀ a ∈ B, ∀ b ∈ B, ZFSet.pair a b ∈ R ↔ a ∈ b := by
    intro a ha b hb
    simp only [R, ZFSet.mem_sep, ZFSet.pair_mem_prod]
    refine ⟨fun ⟨_, a', b', hp, hab⟩ ↦ ?_, fun hab ↦
      ⟨⟨ha, hb⟩, ⟨a, htr.mem_of_mem hBM ha⟩, ⟨b, htr.mem_of_mem hBM hb⟩, rfl, hab⟩⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hp
    exact hab
  obtain ⟨μ, hμM, f, hfM, hfIso⟩ := hZF.exists_ord_relIso_internal hBM hRM
    (fun x hx y hy z hz hxy hyz ↦ by
      obtain ⟨ξ, _, hξ⟩ := Ordinal.mem_toZFSet_iff.mp (hBSub hx)
      obtain ⟨η, _, hη⟩ := Ordinal.mem_toZFSet_iff.mp (hBSub hy)
      obtain ⟨ζ, _, hζ⟩ := Ordinal.mem_toZFSet_iff.mp (hBSub hz)
      have h1 := (hRIff x hx y hy).mp hxy
      have h2 := (hRIff y hy z hz).mp hyz
      rw [← hξ, ← hη] at h1
      rw [← hη, ← hζ] at h2
      rw [hRIff x hx z hz, ← hξ, ← hζ]
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr
        ((Ordinal.toZFSet_mem_toZFSet_iff.mp h1).trans (Ordinal.toZFSet_mem_toZFSet_iff.mp h2)))
    (fun x hx y hy ↦ by
      obtain ⟨ξ, _, hξ⟩ := Ordinal.mem_toZFSet_iff.mp (hBSub hx)
      obtain ⟨η, _, hη⟩ := Ordinal.mem_toZFSet_iff.mp (hBSub hy)
      rcases lt_trichotomy ξ η with hlt | rfl | hgt
      · exact .inl ((hRIff x hx y hy).mpr (hξ ▸ hη ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt))
      · exact .inr (.inl (hξ.symm.trans hη))
      · exact .inr (.inr ((hRIff y hy x hx).mpr
          (hξ ▸ hη ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt))))
    (fun S _ hSB ⟨x, hxS⟩ ↦ by
      let m := WellFounded.min ZFSet.mem_wf {y : ZFSet.{u} | y ∈ S} ⟨x, hxS⟩
      exact ⟨m, WellFounded.min_mem ZFSet.mem_wf {y : ZFSet.{u} | y ∈ S} ⟨x, hxS⟩,
        fun y hyS hyR ↦ WellFounded.not_lt_min ZFSet.mem_wf {y : ZFSet.{u} | y ∈ S} hyS
          ((hRIff y (hSB hyS) m (hSB (WellFounded.min_mem ZFSet.mem_wf _ ⟨x, hxS⟩))).mp hyR)⟩)
  have hfBij : ZFSet.IsZFBijection μ.toZFSet B f := by
    refine ⟨hfIso.2.1, fun a₁ ha₁ a₂ ha₂ b h1 h2 ↦ ?_, hfIso.2.2.1⟩
    have hbB := (ZFSet.pair_mem_prod.mp (hfIso.2.1.1 h1)).2
    obtain ⟨ξ₁, _, hξ₁⟩ := Ordinal.mem_toZFSet_iff.mp ha₁
    obtain ⟨ξ₂, _, hξ₂⟩ := Ordinal.mem_toZFSet_iff.mp ha₂
    rcases lt_trichotomy ξ₁ ξ₂ with hlt | rfl | hgt
    · have ha12 : a₁ ∈ a₂ := hξ₁ ▸ hξ₂ ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt
      have hR := (hfIso.2.2.2 a₁ ha₁ a₂ ha₂ b hbB b hbB h1 h2).mp ha12
      exact (ZFSet.mem_irrefl b ((hRIff b hbB b hbB).mp hR)).elim
    · exact hξ₁.symm.trans hξ₂
    · have ha21 : a₂ ∈ a₁ := hξ₁ ▸ hξ₂ ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt
      have hR := (hfIso.2.2.2 a₂ ha₂ a₁ ha₁ b hbB b hbB h2 h1).mp ha21
      exact (ZFSet.mem_irrefl b ((hRIff b hbB b hbB).mp hR)).elim
  have hμLe : μ ≤ Ordinal.omega0 := by
    by_contra hlt
    push Not at hlt
    have hmono : ∀ n : ℕ, ∃ m : ℕ, n ≤ m ∧
        ZFSet.pair (n : Ordinal.{u}).toZFSet ((m : Ordinal.{u}).toZFSet) ∈ f := by
      intro n
      induction n with
      | zero =>
        have h0μ : (0 : Ordinal.{u}).toZFSet ∈ μ.toZFSet :=
          Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.omega0_pos.trans hlt)
        obtain ⟨y, hyf, _⟩ := hfIso.2.1.2 _ h0μ
        have hyB := (ZFSet.pair_mem_prod.mp (hfIso.2.1.1 hyf)).2
        obtain ⟨α, hαω, hyEq⟩ := Ordinal.mem_toZFSet_iff.mp (hBSub hyB)
        obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.mp hαω
        exact ⟨m, Nat.zero_le m, hyEq ▸ hyf⟩
      | succ n ih =>
        obtain ⟨m₀, hnm₀, hf0⟩ := ih
        have hn1μ : ((n + 1 : ℕ) : Ordinal.{u}).toZFSet ∈ μ.toZFSet :=
          Ordinal.toZFSet_mem_toZFSet_iff.mpr ((Ordinal.natCast_lt_omega0 (n + 1)).trans hlt)
        have hnμ : (n : Ordinal.{u}).toZFSet ∈ μ.toZFSet :=
          Ordinal.toZFSet_mem_toZFSet_iff.mpr ((Ordinal.natCast_lt_omega0 n).trans hlt)
        obtain ⟨y, hyf, _⟩ := hfIso.2.1.2 _ hn1μ
        have hyB := (ZFSet.pair_mem_prod.mp (hfIso.2.1.1 hyf)).2
        have hy0B := (ZFSet.pair_mem_prod.mp (hfIso.2.1.1 hf0)).2
        obtain ⟨α, hαω, hyEq⟩ := Ordinal.mem_toZFSet_iff.mp (hBSub hyB)
        obtain ⟨m₁, rfl⟩ := Ordinal.lt_omega0.mp hαω
        have hltOrd : (n : Ordinal.{u}) < (m₁ : Ordinal.{u}) := by
          have hmem : (n : Ordinal.{u}).toZFSet ∈ ((n + 1 : ℕ) : Ordinal.{u}).toZFSet :=
            Ordinal.toZFSet_mem_toZFSet_iff.mpr (Nat.cast_lt.mpr (Nat.lt_succ_self n))
          have hR := (hfIso.2.2.2 _ hnμ _ hn1μ _ hy0B _ hyB hf0 hyf).mp hmem
          have hm01 := (hRIff _ hy0B _ hyB).mp hR
          rw [← hyEq] at hm01
          exact lt_of_le_of_lt (Nat.cast_le.mpr hnm₀)
            (Ordinal.toZFSet_mem_toZFSet_iff.mp hm01)
        exact ⟨m₁, Nat.succ_le_of_lt (Nat.cast_lt.mp hltOrd), hyEq ▸ hyf⟩
    obtain ⟨yω, hyωf, _⟩ := hfIso.2.1.2 Ordinal.omega0.toZFSet
      (Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt)
    have hyωB := (ZFSet.pair_mem_prod.mp (hfIso.2.1.1 hyωf)).2
    obtain ⟨α, hαω, hyωEq⟩ := Ordinal.mem_toZFSet_iff.mp (hBSub hyωB)
    obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp hαω
    obtain ⟨m, hkm, hfm⟩ := hmono (k + 1)
    have hk1μ : ((k + 1 : ℕ) : Ordinal.{u}).toZFSet ∈ μ.toZFSet :=
      Ordinal.toZFSet_mem_toZFSet_iff.mpr ((Ordinal.natCast_lt_omega0 (k + 1)).trans hlt)
    have hmB := (ZFSet.pair_mem_prod.mp (hfIso.2.1.1 hfm)).2
    have hmem : ((k + 1 : ℕ) : Ordinal.{u}).toZFSet ∈ Ordinal.omega0.toZFSet :=
      Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 (k + 1))
    have hR := (hfIso.2.2.2 _ hk1μ _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt)
      _ hmB _ hyωB hfm hyωf).mp hmem
    have hmk := (hRIff _ hmB _ hyωB).mp hR
    rw [← hyωEq] at hmk
    have hlt' := Nat.cast_lt.mp (Ordinal.toZFSet_mem_toZFSet_iff.mp hmk)
    omega
  let fInv := ZFSet.funcInv B μ.toZFSet f
  have hfInvM : fInv ∈ M := hZF.funcInv_mem hμM hBM hfM
  have hfInv : ZFSet.IsZFBijection B μ.toZFSet fInv := ZFSet.isZFBijection_funcInv hfBij
  refine ⟨μ, hμLe, hμM, ZFSet.funcComp U μ.toZFSet g fInv,
    hZF.funcComp_mem hUM hBM hμM hgM hfInvM hgBij.1.1,
    ZFSet.isZFBijection_funcComp hgBij hfInv⟩

/-- Canonical set `{ZFSet.checkName ∅ n : n ∈ ω}` of check names of natural numbers. -/
@[expose] noncomputable def checkNameOmegaSet : ZFSet.{u} :=
  ZFSet.iUnion fun k : ℕ ↦ {ZFSet.checkName ∅ (k : Ordinal.{u}).toZFSet}

theorem mem_checkNameOmegaSet_iff (z : ZFSet.{u}) :
    z ∈ checkNameOmegaSet.{u} ↔ ∃ k : ℕ, z = ZFSet.checkName ∅ (k : Ordinal.{u}).toZFSet := by
  simp [checkNameOmegaSet]

theorem checkNameOmegaSet_mem_and_bij {M : ZFClass.{u}} (hZF : M.IsZFModel) :
    checkNameOmegaSet.{u} ∈ M ∧
      ∃ f ∈ M, ZFSet.IsZFBijection Ordinal.omega0.toZFSet checkNameOmegaSet.{u} f := by
  let hrud := hZF.isRudimentaryClosed
  have hωM := hZF.stOmg0_toZFSet_mem
  obtain ⟨cf, hcfM, hcfpf, hcfdom, hcfval⟩ := hZF.exists_checkName_func hrud.empty_mem hωM
  have hchkInj : ∀ m n : ℕ,
      ZFSet.checkName ∅ (m : Ordinal.{u}).toZFSet =
        ZFSet.checkName ∅ (n : Ordinal.{u}).toZFSet → m = n := by
    have hsub : ∀ m n : ℕ,
        ZFSet.checkName ∅ (m : Ordinal.{u}).toZFSet =
          ZFSet.checkName ∅ (n : Ordinal.{u}).toZFSet → m ≤ n := by
      intro m
      induction m with
      | zero => intro _ _; exact Nat.zero_le _
      | succ m ih =>
        intro n hEq
        have hmMem : ZFSet.pair (ZFSet.checkName ∅ (m : Ordinal.{u}).toZFSet) ∅ ∈
            ZFSet.checkName ∅ ((m + 1 : ℕ) : Ordinal.{u}).toZFSet :=
          ZFSet.pfa_mem_check_iff.mpr ⟨(m : Ordinal.{u}).toZFSet,
            Ordinal.toZFSet_mem_toZFSet_iff.mpr (Nat.cast_lt.mpr (Nat.lt_succ_self m)), rfl⟩
        rw [hEq, ZFSet.pfa_mem_check_iff] at hmMem
        obtain ⟨y, hy, hpEq⟩ := hmMem
        obtain ⟨ey, _⟩ := ZFSet.pair_injective hpEq
        obtain ⟨k, hkn, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hy
        obtain ⟨k', rfl⟩ := Ordinal.lt_omega0.mp (hkn.trans (Ordinal.natCast_lt_omega0 n))
        exact Nat.succ_le_of_lt ((ih k' ey).trans_lt (Nat.cast_lt.mp hkn))
    intro m n hEq
    exact Nat.le_antisymm (hsub m n hEq) (hsub n m hEq.symm)
  have hranEq : cf.ran = checkNameOmegaSet.{u} := by
    ext z
    rw [ZFSet.mem_ran_iff, checkNameOmegaSet, ZFSet.mem_iUnion]
    constructor
    · rintro ⟨n, hnc⟩
      have hnω : n ∈ Ordinal.omega0.toZFSet := hcfdom ▸ ZFSet.mem_dom_iff.mpr ⟨z, hnc⟩
      obtain ⟨o, ho, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hnω
      obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp ho
      exact ⟨k, ZFSet.mem_singleton.mpr (hcfpf.2 _ _ _ hnc (hcfval _ hnω))⟩
    · rintro ⟨k, hz⟩
      rw [ZFSet.mem_singleton.mp hz]
      have hkω : (k : Ordinal.{u}).toZFSet ∈ Ordinal.omega0.toZFSet :=
        Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 k)
      exact ⟨(k : Ordinal.{u}).toZFSet, hcfval _ hkω⟩
  refine ⟨hranEq ▸ hZF.ran_mem hcfM, cf, hcfM, ?_⟩
  refine ⟨⟨fun z hz ↦ ?_, fun n hn ↦ ?_⟩, fun n₁ hn₁ n₂ hn₂ y h1 h2 ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨a, b, rfl⟩ := @hcfpf.1 z hz
    have haω : a ∈ Ordinal.omega0.toZFSet := hcfdom ▸ ZFSet.mem_dom_iff.mpr ⟨b, hz⟩
    exact ZFSet.pair_mem_prod.mpr ⟨haω, hranEq ▸ ZFSet.mem_ran_iff.mpr ⟨a, hz⟩⟩
  · exact ⟨ZFSet.checkName ∅ n, hcfval n hn, fun y hy ↦ hcfpf.2 n y _ hy (hcfval n hn)⟩
  · obtain ⟨o₁, ho₁, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hn₁
    obtain ⟨o₂, ho₂, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hn₂
    obtain ⟨k₁, rfl⟩ := Ordinal.lt_omega0.mp ho₁
    obtain ⟨k₂, rfl⟩ := Ordinal.lt_omega0.mp ho₂
    have e1 : y = ZFSet.checkName ∅ (k₁ : Ordinal.{u}).toZFSet := hcfpf.2 _ y _ h1 (hcfval _ hn₁)
    have e2 : y = ZFSet.checkName ∅ (k₂ : Ordinal.{u}).toZFSet := hcfpf.2 _ y _ h2 (hcfval _ hn₂)
    rw [hchkInj k₁ k₂ (e1.symm.trans e2)]
  · obtain ⟨n, hny⟩ := ZFSet.mem_ran_iff.mp (hranEq.symm ▸ hy)
    exact ⟨n, hcfdom ▸ ZFSet.mem_dom_iff.mpr ⟨y, hny⟩, hny⟩

/-- Helper stage for `exists_uniform_family_perm_of_ch`: thins `A` to an $(\omega_2)^M$-sized
subfamily `A' ⊆ A` in `M` on which `S(α) \ Δ` has a constant countable ordinal type `μ₀ ≤ ω`,
and collapses `Δ` to a canonical ordinal `μΔ ≤ ω`. -/
private theorem exists_constant_ord_subfamily_of_ch {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {A S Δ : ZFSet.{u}} (hAM : A ∈ M)
    (hACard : M.HasModelEquinumerous A M.modelOmegaTwo.toZFSet)
    (hSM : S ∈ M) (hSFunc : ZFSet.IsFunc A (M.powersetIn M.modelOmegaTwo.toZFSet) S)
    (hSCnt : ∀ α ∈ A, M.IsModelCountable (ZFSet.zfApp S α))
    (hΔM : Δ ∈ M)
    (hDeltaSys : ∀ α ∈ A, ∀ β ∈ A, α ≠ β →
      ZFSet.zfApp S α ∩ ZFSet.zfApp S β = Δ) :
    ∃ A' ∈ M, A' ⊆ A ∧ M.HasModelEquinumerous A' M.modelOmegaTwo.toZFSet ∧
      (∀ α ∈ A', Δ ⊆ ZFSet.zfApp S α) ∧
      (∃ μΔ : Ordinal.{u}, μΔ ≤ Ordinal.omega0 ∧ μΔ.toZFSet ∈ M ∧
        ∃ eΔ ∈ M, ZFSet.IsZFBijection Δ μΔ.toZFSet eΔ) ∧
      ∃ μ₀ ∈ M, μ₀ ⊆ Ordinal.omega0.toZFSet ∧
        ∀ α ∈ A', ∃ gDiff ∈ M, ZFSet.IsZFBijection (ZFSet.zfApp S α \ Δ) μ₀ gDiff := by
  classical
  let hZF := hM.isZFModel; let htr := hZF.isTransitiveClass
  let hrud := hZF.isRudimentaryClosed; let hcomp := hZF.satisfiesComprehension
  have hωM := hZF.stOmg0_toZFSet_mem; have hωSpec := hZF.modelOmegaOne_spec
  obtain ⟨hω1Card, hω1M, hω2Card, hω2M⟩ := modelOmegaTwo_card_mem_obs hZF
  have hω2Spec := hZF.stInnrModelOrdSucc_spc hω1M
  have hω2Reg : M.IsInnerModelRegularCardinal M.modelOmegaTwo :=
    hM.stInnerModelRegCardinal_innerModelOrdSuccCard hωSpec.1.le hω1Card
  obtain ⟨hPM, _⟩ := cohenPSet_mem_and_cohenLeSet_mem hZF hω2M
  obtain ⟨_, _, eA, heAM, heA⟩ := hACard
  -- `A` has at least two distinct elements, so `Δ = S(α₀) ∩ S(α₁) ⊆ S(α₀)` is countable in `M`.
  have h0ω2 : (∅ : ZFSet.{u}) ∈ M.modelOmegaTwo.toZFSet :=
    Ordinal.toZFSet_zero ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr
      (Ordinal.omega0_pos.trans (hωSpec.1.trans hω2Spec.1))
  have h1ω2 : (insert (∅ : ZFSet.{u}) ∅ : ZFSet.{u}) ∈ M.modelOmegaTwo.toZFSet := by
    have h1 : (insert (∅ : ZFSet.{u}) ∅ : ZFSet.{u}) = ((1 : ℕ) : Ordinal.{u}).toZFSet := by
      rw [Nat.cast_one, show (1 : Ordinal.{u}) = 0 + 1 from (zero_add 1).symm,
        Ordinal.toZFSet_add_one, Ordinal.toZFSet_zero]
    rw [h1]
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr
      ((Ordinal.natCast_lt_omega0 1).trans (hωSpec.1.trans hω2Spec.1))
  obtain ⟨α₀, hα₀A, hα₀0⟩ := heA.2.2 ∅ h0ω2
  obtain ⟨α₁, hα₁A, hα₁1⟩ := heA.2.2 (insert ∅ ∅) h1ω2
  have hα₀₁ : α₀ ≠ α₁ := fun hEq ↦ by
    have h01 := (heA.1.2 α₀ hα₀A).unique hα₀0 (hEq ▸ hα₁1)
    have hmem : (∅ : ZFSet.{u}) ∈ insert (∅ : ZFSet.{u}) ∅ := ZFSet.mem_insert_iff.mpr (.inl rfl)
    rw [← h01] at hmem; exact ZFSet.notMem_empty ∅ hmem
  have hΔSubS0 : Δ ⊆ ZFSet.zfApp S α₀ := by
    rw [← hDeltaSys α₀ hα₀A α₁ hα₁A hα₀₁]
    exact fun _ hx ↦ (ZFSet.mem_inter.mp hx).1
  have hΔCnt : M.IsModelCountable Δ :=
    hZF.isModelCountable_mono hΔM hΔSubS0 (hSCnt α₀ hα₀A)
  -- Collapse `Δ` to a canonical ordinal `μΔ ≤ ω` in `M`.
  obtain ⟨μΔ, hμΔLe, hμΔM, eΔ, heΔM, heΔ⟩ := exists_ord_bijection_of_isModelCountable hZF hΔCnt
  have hμΔSubω : μΔ.toZFSet ⊆ Ordinal.omega0.toZFSet := toZFSet_subset_of_le hμΔLe
  -- Thin `A` to an `(ω₂)^M`-sized subfamily `A'` where `S(α) \ Δ` has a fixed order type `μ₀ ≤ ω`.
  let ωPlus1 := (Ordinal.omega0 + 1).toZFSet
  have hωPlus1M : ωPlus1 ∈ M := by
    dsimp [ωPlus1]
    rw [Ordinal.toZFSet_add_one]
    exact hrud.insert_mem hωM hωM
  have hωPlus1Lt : Ordinal.omega0 + 1 < M.modelOmegaTwo :=
    (Order.add_one_le_of_lt hωSpec.1).trans_lt hω2Spec.1
  let Pω2 := M.powersetIn (M.modelOmegaTwo.toZFSet.prod M.modelOmegaTwo.toZFSet)
  have hPω2M : Pω2 ∈ M := hZF.powersetIn_mem (hrud.prod_mem hω2M hω2M)
  let Rord := (A.prod ωPlus1).sep fun q ↦ ∃ α μ : M,
    α.1 ∈ A ∧ μ.1 ∈ ωPlus1 ∧ q = ZFSet.pair α.1 μ.1 ∧
    ∃ f : M, ZFSet.IsZFBijection (ZFSet.zfApp S α.1 \ Δ) μ.1 f.1
  have hRordM : Rord ∈ M := by
    have hDiffDef : M.StDef 2 (fun xs ↦
        ∃ z : M, ZFSet.pair (xs 0).1 z.1 ∈ S ∧ (xs 1).1 = z.1 \ Δ) :=
      StDef.congr (fun xs ↦ by simp only [Function.comp_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]) <|
        StDef.ex ((stDef_pairMem_const htr ⟨S, hSM⟩ 1 0).and
          ((((isDef_isSdiff htr).relabel (![2, 0, 1] : Fin 3 → Fin 3)).fix ⟨Δ, hΔM⟩).relabel
            (![2, 0] : Fin 2 → Fin 3)))
    refine (StDef.congr (fun xs ↦ ?_) <|
      StDef.ex <| StDef.ex <|
        (StDef.of_mem_const 1 ⟨A, hAM⟩).and <|
        (StDef.of_mem_const 0 ⟨ωPlus1, hωPlus1M⟩).and <|
        ((isDef_isPair htr).relabel (![1, 0, 2] : Fin 3 → Fin 3)).and <|
        StDef.ex <| StDef.ex <|
          (hDiffDef.relabel (![3, 0] : Fin 2 → Fin 5)).and
          ((isDef_isBij htr).relabel (![0, 2, 1] : Fin 3 → Fin 5))).sep_mem
      htr hcomp (hrud.prod_mem hAM hωPlus1M)
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hPairS : ∀ u v : M,
        ZFSet.pair u.1 v.1 ∈ S ↔ u.1 ∈ A ∧ v.1 = ZFSet.zfApp S u.1 := fun u v ↦
      ⟨fun h ↦ ⟨(ZFSet.pair_mem_prod.mp (hSFunc.1 h)).1,
          (hSFunc.2 _ (ZFSet.pair_mem_prod.mp (hSFunc.1 h)).1).unique h
            (isFunc_pair_zfApp_mem hSFunc (ZFSet.pair_mem_prod.mp (hSFunc.1 h)).1)⟩,
       fun ⟨hu, hv⟩ ↦ hv ▸ isFunc_pair_zfApp_mem hSFunc hu⟩
    constructor
    · rintro ⟨α, μ, hαA, hμM', hq, f, hf⟩
      refine ⟨α, μ, hαA, hμM', hq, f,
        ⟨ZFSet.zfApp S α.1 \ Δ, hrud.sdiff_mem
          ((mem_powersetIn_iff.mp (ZFSet.pair_mem_prod.mp
            (hSFunc.1 (isFunc_pair_zfApp_mem hSFunc hαA))).2).2) hΔM⟩,
        ⟨⟨ZFSet.zfApp S α.1, hZF.zfApp_mem hSM⟩,
          (hPairS _ _).mpr ⟨hαA, rfl⟩, rfl⟩, hf⟩
    · rintro ⟨α, μ, hαA, hμM', hq, f, d, ⟨z, hzS, hdDiff⟩, hf⟩
      obtain ⟨_, hzEq⟩ := (hPairS _ _).mp hzS
      rw [hzEq] at hdDiff
      exact ⟨α, μ, hαA, hμM', hq, f, hdDiff ▸ hf⟩
  have hRordTot : ∀ α ∈ A, ∃ μ ∈ ωPlus1, ZFSet.pair α μ ∈ Rord := by
    intro α hα
    let Sα := ZFSet.zfApp S α
    have hSαMem := isFunc_pair_zfApp_mem hSFunc hα
    have hSαM : Sα ∈ M := (mem_powersetIn_iff.mp (ZFSet.pair_mem_prod.mp (hSFunc.1 hSαMem)).2).2
    have hDiffM : Sα \ Δ ∈ M := hrud.sdiff_mem hSαM hΔM
    obtain ⟨μ, hμLe, hμM, f, hfM, hf⟩ := exists_ord_bijection_of_isModelCountable hZF
      (hZF.isModelCountable_mono hDiffM (fun _ hx ↦ (ZFSet.mem_sdiff.mp hx).1) (hSCnt α hα))
    have hμMem : μ.toZFSet ∈ ωPlus1 :=
      Ordinal.toZFSet_mem_toZFSet_iff.mpr (Order.lt_add_one_iff.mpr hμLe)
    exact ⟨μ.toZFSet, hμMem, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hα, hμMem⟩,
      ⟨α, htr.mem_of_mem hAM hα⟩, ⟨μ.toZFSet, hμM⟩, hα, hμMem, rfl, ⟨f, hfM⟩, hf⟩⟩
  obtain ⟨selOrd, hselOrdM, hselOrdF, hselOrdR⟩ :=
    hM.exists_choice_func hAM hωPlus1M hRordM hRordTot
  -- By regularity of `(ω₂)^M`, some single `μ₀ ∈ ωPlus1` has unbounded fiber in `(ω₂)^M`.
  have hExistsFiber : ∃ μ₀ ∈ ωPlus1,
      ∀ δ ∈ M.modelOmegaTwo.toZFSet, ∃ α ∈ A,
        ZFSet.pair α μ₀ ∈ selOrd ∧ ∃ ξ ∈ M.modelOmegaTwo.toZFSet,
          ZFSet.pair α ξ ∈ eA ∧ δ ∈ ξ := by
    by_contra hno
    push Not at hno
    let Rbnd := (ωPlus1.prod M.modelOmegaTwo.toZFSet).sep fun q ↦ ∃ μ δ : M,
      μ.1 ∈ ωPlus1 ∧ δ.1 ∈ M.modelOmegaTwo.toZFSet ∧ q = ZFSet.pair μ.1 δ.1 ∧
      ∀ α ξ : M, α.1 ∈ A → ZFSet.pair α.1 μ.1 ∈ selOrd → ZFSet.pair α.1 ξ.1 ∈ eA →
        ξ.1 ∈ δ.1 ∨ ξ.1 = δ.1
    have hRbndM : Rbnd ∈ M := by
      refine (StDef.congr (fun xs ↦ ?_) <|
        StDef.ex <| StDef.ex <|
          (StDef.of_mem_const 1 ⟨ωPlus1, hωPlus1M⟩).and <|
          (StDef.of_mem_const 0 ⟨_, hω2M⟩).and <|
          ((isDef_isPair htr).relabel (![1, 0, 2] : Fin 3 → Fin 3)).and <|
          StDef.all <| StDef.all <|
            (StDef.of_mem_const 1 ⟨A, hAM⟩).imp <|
            (stDef_pairMem_const htr ⟨selOrd, hselOrdM⟩ 1 3).imp <|
            (stDef_pairMem_const htr ⟨eA, heAM⟩ 1 0).imp <|
            ((StDef.of_mem 0 2).or (StDef.of_eq 0 2))).sep_mem
        htr hcomp (hrud.prod_mem hωPlus1M hω2M)
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Subtype.ext_iff]
    have hRbndTot : ∀ μ ∈ ωPlus1, ∃ δ ∈ M.modelOmegaTwo.toZFSet, ZFSet.pair μ δ ∈ Rbnd := by
      intro μ hμ
      obtain ⟨δ, hδ, hb⟩ := hno μ hμ
      refine ⟨δ, hδ, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hμ, hδ⟩,
        ⟨μ, htr.mem_of_mem hωPlus1M hμ⟩, ⟨δ, htr.mem_of_mem hω2M hδ⟩, hμ, hδ, rfl,
        fun α ξ hα hαμ hαξ ↦ ?_⟩⟩
      have hξ := (ZFSet.pair_mem_prod.mp (heA.1.1 hαξ)).2
      obtain ⟨o₁, _, ho₁⟩ := Ordinal.mem_toZFSet_iff.mp hξ
      obtain ⟨o₂, _, ho₂⟩ := Ordinal.mem_toZFSet_iff.mp hδ
      rcases lt_trichotomy o₁ o₂ with hlt | rfl | hgt
      · exact .inl (ho₁ ▸ ho₂ ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt)
      · exact .inr (ho₁.symm.trans ho₂)
      · exact (hb α hα hαμ ξ.1 hξ hαξ (ho₁ ▸ ho₂ ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt)).elim
    obtain ⟨bnd, hbndM, hbndF, hbndR⟩ := hM.exists_choice_func hωPlus1M hω2M hRbndM hRbndTot
    obtain ⟨γ, hγLt, hγBnd⟩ := hZF.bdd_of_isInnerModelRegularCardinal hω2Reg hωPlus1Lt hbndM hbndF
    obtain ⟨α, hαA, hαγ⟩ := heA.2.2 γ.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hγLt)
    obtain ⟨μ, hαμ, _⟩ := hselOrdF.2 α hαA
    have hμ := (ZFSet.pair_mem_prod.mp (hselOrdF.1 hαμ)).2
    obtain ⟨δ, hμδ, _⟩ := hbndF.2 μ hμ
    obtain ⟨_, wμ, wδ, _, _, hpEq, hle⟩ := ZFSet.mem_sep.mp (hbndR μ δ hμδ)
    obtain ⟨eμ, eδ⟩ := ZFSet.pair_injective hpEq
    have hδLt := hγBnd μ hμ δ hμδ
    have hαμ0 : ZFSet.pair α wμ.1 ∈ selOrd := by rwa [← eμ]
    have hδLt' : wδ.1 ∈ γ.toZFSet := by rwa [← eδ]
    have hγLe := hle ⟨α, htr.mem_of_mem hAM hαA⟩
      ⟨γ.toZFSet, htr.mem_of_mem hω2M (Ordinal.toZFSet_mem_toZFSet_iff.mpr hγLt)⟩
      hαA hαμ0 hαγ
    rcases hγLe with h1 | h2
    · exact ZFSet.mem_irrefl γ.toZFSet
        ((ZFSet.isOrdinal_toZFSet γ).isTransitive.mem_trans h1 hδLt')
    · have h2' : γ.toZFSet = wδ.1 := h2
      rw [← h2'] at hδLt'
      exact ZFSet.mem_irrefl γ.toZFSet hδLt'
  obtain ⟨μ₀, hμ₀Mem, hμ₀Unb⟩ := hExistsFiber
  let A' := A.sep fun α ↦ ZFSet.pair α μ₀ ∈ selOrd
  have hA'M : A' ∈ M := by
    refine (StDef.congr (fun xs ↦ ?_)
      ((stDef_pairMem_const htr ⟨selOrd, hselOrdM⟩ 1 0).fix
        ⟨μ₀, htr.mem_of_mem hωPlus1M hμ₀Mem⟩)).sep_mem htr hcomp hAM
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hA'SubA : A' ⊆ A := ZFSet.sep_subset
  -- `A'` is equinumerous in `M` to `(ω₂)^M` since its image `B' = eA[A'] ⊆ (ω₂)^M` is unbounded.
  let B' := M.modelOmegaTwo.toZFSet.sep fun ξ ↦ ∃ α : M, α.1 ∈ A' ∧ ZFSet.pair α.1 ξ ∈ eA
  have hB'M : B' ∈ M := by
    refine (StDef.congr (fun xs ↦ ?_) <|
      StDef.ex ((StDef.of_mem_const 0 ⟨A', hA'M⟩).and
        (stDef_pairMem_const htr ⟨eA, heAM⟩ 0 1))).sep_mem htr hcomp hω2M
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hB'Sub : B' ⊆ M.modelOmegaTwo.toZFSet := ZFSet.sep_subset
  let Rω2 := (B'.prod B').sep fun p ↦ ∃ a b : M, p = ZFSet.pair a.1 b.1 ∧ a.1 ∈ b.1
  have hRω2M : Rω2 ∈ M :=
    (StDef.congr (fun xs ↦ by simp only [Function.comp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]) <|
      StDef.ex <| StDef.ex <|
        ((isDef_isPair htr).relabel (![1, 0, 2] : Fin 3 → Fin 3)).and
        (StDef.of_mem 1 0)).sep_mem htr hcomp (hrud.prod_mem hB'M hB'M)
  have hRω2Iff : ∀ a ∈ B', ∀ b ∈ B', ZFSet.pair a b ∈ Rω2 ↔ a ∈ b := by
    intro a ha b hb
    simp only [Rω2, ZFSet.mem_sep, ZFSet.pair_mem_prod]
    refine ⟨fun ⟨_, a', b', hp, hab⟩ ↦ ?_, fun hab ↦
      ⟨⟨ha, hb⟩, ⟨a, htr.mem_of_mem hB'M ha⟩, ⟨b, htr.mem_of_mem hB'M hb⟩, rfl, hab⟩⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hp; exact hab
  obtain ⟨θB', hθB'M, isoB', hisoB'M, hisoB'⟩ := hZF.exists_ord_relIso_internal hB'M hRω2M
    (fun x hx y hy z hz hxy hyz ↦ by
      obtain ⟨ζ, _, hζ⟩ := Ordinal.mem_toZFSet_iff.mp (hB'Sub hz)
      have hyz' : y ∈ ζ.toZFSet := hζ ▸ (hRω2Iff y hy z hz).mp hyz
      exact (hRω2Iff x hx z hz).mpr
        (hζ ▸ (ZFSet.isOrdinal_toZFSet ζ).isTransitive.mem_trans
          ((hRω2Iff x hx y hy).mp hxy) hyz'))
    (fun x hx y hy ↦ by
      obtain ⟨ξ, _, hξ⟩ := Ordinal.mem_toZFSet_iff.mp (hB'Sub hx)
      obtain ⟨η, _, hη⟩ := Ordinal.mem_toZFSet_iff.mp (hB'Sub hy)
      rcases lt_trichotomy ξ η with hlt | rfl | hgt
      · exact .inl ((hRω2Iff x hx y hy).mpr (hξ ▸ hη ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt))
      · exact .inr (.inl (hξ.symm.trans hη))
      · exact .inr (.inr ((hRω2Iff y hy x hx).mpr
          (hξ ▸ hη ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt))))
    (fun S _ hSB ⟨x, hxS⟩ ↦ by
      let m := WellFounded.min ZFSet.mem_wf {y : ZFSet.{u} | y ∈ S} ⟨x, hxS⟩
      exact ⟨m, WellFounded.min_mem ZFSet.mem_wf {y : ZFSet.{u} | y ∈ S} ⟨x, hxS⟩,
        fun y hyS hyR ↦ WellFounded.not_lt_min ZFSet.mem_wf {y : ZFSet.{u} | y ∈ S} hyS
          ((hRω2Iff y (hSB hyS) m (hSB (WellFounded.min_mem ZFSet.mem_wf _ ⟨x, hxS⟩))).mp hyR)⟩)
  have hisoB'Bij : ZFSet.IsZFBijection θB'.toZFSet B' isoB' := by
    refine ⟨hisoB'.2.1, fun a₁ ha₁ a₂ ha₂ b h1 h2 ↦ ?_, hisoB'.2.2.1⟩
    have hbB' := (ZFSet.pair_mem_prod.mp (hisoB'.2.1.1 h1)).2
    obtain ⟨ξ₁, _, hξ₁⟩ := Ordinal.mem_toZFSet_iff.mp ha₁
    obtain ⟨ξ₂, _, hξ₂⟩ := Ordinal.mem_toZFSet_iff.mp ha₂
    rcases lt_trichotomy ξ₁ ξ₂ with hlt | rfl | hgt
    · have ha12 : a₁ ∈ a₂ := hξ₁ ▸ hξ₂ ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt
      have hR := (hisoB'.2.2.2 a₁ ha₁ a₂ ha₂ b hbB' b hbB' h1 h2).mp ha12
      exact (ZFSet.mem_irrefl b ((hRω2Iff b hbB' b hbB').mp hR)).elim
    · exact hξ₁.symm.trans hξ₂
    · have ha21 : a₂ ∈ a₁ := hξ₁ ▸ hξ₂ ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt
      have hR := (hisoB'.2.2.2 a₂ ha₂ a₁ ha₁ b hbB' b hbB' h2 h1).mp ha21
      exact (ZFSet.mem_irrefl b ((hRω2Iff b hbB' b hbB').mp hR)).elim
  -- Since `B' ⊆ (ω₂)^M` is unbounded in `(ω₂)^M`, `θB' = (ω₂)^M`.
  have hθB'Eq : θB' = M.modelOmegaTwo := by
    have hθLe : θB' ≤ M.modelOmegaTwo := by
      by_contra hgt
      push Not at hgt
      obtain ⟨y, hyf, _⟩ := hisoB'.2.1.2 M.modelOmegaTwo.toZFSet
        (Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt)
      have hyB' := (ZFSet.pair_mem_prod.mp (hisoB'.2.1.1 hyf)).2
      let inj := ZFSet.funcRestrict isoB' M.modelOmegaTwo.toZFSet
      have hinjM : inj ∈ M := hZF.funcRestrict_mem hisoB'M hω2M
      have hinjB' : ZFSet.IsZFInjection M.modelOmegaTwo.toZFSet B' inj :=
        hisoB'Bij.isZFInjection.restrict fun u hu ↦
          (ZFSet.isOrdinal_toZFSet θB').isTransitive.mem_trans hu
            (Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt)
      obtain ⟨γ, hγLt, hyEq⟩ := Ordinal.mem_toZFSet_iff.mp (hB'Sub hyB')
      have hinjγ : ZFSet.IsZFInjection M.modelOmegaTwo.toZFSet γ.toZFSet inj := by
        refine ⟨⟨fun z hz ↦ ?_, hinjB'.1.2⟩, hinjB'.2⟩
        rcases ZFSet.mem_prod.mp (hinjB'.1.1 hz) with ⟨u, hu, v, _, rfl⟩
        have huf := (ZFSet.pair_mem_funcRestrict_iff.mp hz).1
        have hvB' := (ZFSet.pair_mem_prod.mp (hisoB'.2.1.1 huf)).2
        have hR := (hisoB'.2.2.2 u ((ZFSet.isOrdinal_toZFSet θB').isTransitive.mem_trans hu
            (Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt))
          M.modelOmegaTwo.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt)
          v hvB' y hyB' huf hyf).mp hu
        have hvy := (hRω2Iff v hvB' y hyB').mp hR
        exact ZFSet.pair_mem_prod.mpr ⟨hu, hyEq ▸ hvy⟩
      exact hZF.stNot_exists_isZFInjection_of_isInnerModelCrdnal hω2Card hγLt ⟨inj, hinjM, hinjγ⟩
    refine le_antisymm hθLe ?_
    by_contra hlt
    push Not at hlt
    let fB := ZFSet.funcRestrict isoB' θB'.toZFSet
    have hfBM : fB ∈ M := hZF.funcRestrict_mem hisoB'M hθB'M
    have hfBF : ZFSet.IsFunc θB'.toZFSet M.modelOmegaTwo.toZFSet fB :=
      ⟨fun z hz ↦ by
        rcases ZFSet.mem_prod.mp
          ((hisoB'Bij.isZFInjection.restrict (fun _ hu ↦ hu)).1.1 hz) with ⟨u, hu, v, _, rfl⟩
        exact ZFSet.pair_mem_prod.mpr ⟨hu, hB'Sub
          (ZFSet.pair_mem_prod.mp (hisoB'.2.1.1 (ZFSet.pair_mem_funcRestrict_iff.mp hz).1)).2⟩,
       fun u hu ↦ by
        obtain ⟨v, hv, hvU⟩ := hisoB'.2.1.2 u hu
        exact ⟨v, ZFSet.pair_mem_funcRestrict_iff.mpr ⟨hv, hu⟩,
          fun w hw ↦ hvU w (ZFSet.pair_mem_funcRestrict_iff.mp hw).1⟩⟩
    obtain ⟨δ, hδLt, hδBnd⟩ := hZF.bdd_of_isInnerModelRegularCardinal hω2Reg hlt hfBM hfBF
    obtain ⟨α, hαA, hαμ₀, ξ, hξΩ2, hαξ, hδξ⟩ := hμ₀Unb δ.toZFSet
      (Ordinal.toZFSet_mem_toZFSet_iff.mpr hδLt)
    have hξB' : ξ ∈ B' := ZFSet.mem_sep.mpr ⟨hξΩ2,
      ⟨α, htr.mem_of_mem hAM hαA⟩, ZFSet.mem_sep.mpr ⟨hαA, hαμ₀⟩, hαξ⟩
    obtain ⟨u, huθ, huξ⟩ := hisoB'Bij.2.2 ξ hξB'
    have hξLt := hδBnd u huθ ξ (ZFSet.pair_mem_funcRestrict_iff.mpr ⟨huξ, huθ⟩)
    exact ZFSet.mem_irrefl δ.toZFSet
      ((ZFSet.isOrdinal_toZFSet δ).isTransitive.mem_trans hδξ hξLt)
  have hB'Equiv : M.HasModelEquinumerous B' M.modelOmegaTwo.toZFSet :=
    ⟨hB'M, hω2M, ZFSet.funcInv B' θB'.toZFSet isoB',
      hZF.funcInv_mem hθB'M hB'M hisoB'M,
      hθB'Eq ▸ ZFSet.isZFBijection_funcInv hisoB'Bij⟩
  have hA'B'Bij : ZFSet.IsZFBijection A' B' (ZFSet.funcRestrict eA A') := by
    refine ⟨⟨fun z hz ↦ ?_, fun α hα ↦ ?_⟩,
      fun α₁ hα₁ α₂ hα₂ y h1 h2 ↦ heA.2.1 α₁ (hA'SubA hα₁) α₂ (hA'SubA hα₂) y
        (ZFSet.pair_mem_funcRestrict_iff.mp h1).1 (ZFSet.pair_mem_funcRestrict_iff.mp h2).1,
      fun ξ hξ ↦ ?_⟩
    · rcases ZFSet.mem_prod.mp ((heA.isZFInjection.restrict hA'SubA).1.1 hz) with
        ⟨a, _, b, _, rfl⟩
      obtain ⟨hze, hαA'⟩ := ZFSet.pair_mem_funcRestrict_iff.mp hz
      have hbΩ2 := (ZFSet.pair_mem_prod.mp (heA.1.1 hze)).2
      exact ZFSet.pair_mem_prod.mpr ⟨hαA', ZFSet.mem_sep.mpr
        ⟨hbΩ2, ⟨a, htr.mem_of_mem hA'M hαA'⟩, hαA', hze⟩⟩
    · obtain ⟨y, hy, hyU⟩ := heA.1.2 α (hA'SubA hα)
      exact ⟨y, ZFSet.pair_mem_funcRestrict_iff.mpr ⟨hy, hα⟩,
        fun w hw ↦ hyU w (ZFSet.pair_mem_funcRestrict_iff.mp hw).1⟩
    · obtain ⟨_, α, hαA', hαξ⟩ := ZFSet.mem_sep.mp hξ
      exact ⟨α.1, hαA', ZFSet.pair_mem_funcRestrict_iff.mpr ⟨hαξ, hαA'⟩⟩
  have hA'Card : M.HasModelEquinumerous A' M.modelOmegaTwo.toZFSet := by
    obtain ⟨_, _, bB', hbB'M, hbB'⟩ := hB'Equiv
    exact ⟨hA'M, hω2M, ZFSet.funcComp A' M.modelOmegaTwo.toZFSet (ZFSet.funcRestrict eA A') bB',
      hZF.funcComp_mem hA'M hB'M hω2M (hZF.funcRestrict_mem heAM hA'M) hbB'M hA'B'Bij.1.1,
      ZFSet.isZFBijection_funcComp hA'B'Bij hbB'⟩
  have hμ₀Subω : μ₀ ⊆ Ordinal.omega0.toZFSet := by
    obtain ⟨ξ₀, hξ₀, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hμ₀Mem
    exact toZFSet_subset_of_le (Order.lt_add_one_iff.mp hξ₀)
  refine ⟨A', hA'M, hA'SubA, hA'Card, fun α hαA' ↦ ?_,
    ⟨μΔ, hμΔLe, hμΔM, eΔ, heΔM, heΔ⟩, μ₀, htr.mem_of_mem hωPlus1M hμ₀Mem, hμ₀Subω, fun α hαA' ↦ ?_⟩
  · by_cases hα0 : α = α₀
    · subst hα0; exact hΔSubS0
    · rw [← hDeltaSys α (hA'SubA hαA') α₀ hα₀A hα0]; exact fun _ hx ↦ (ZFSet.mem_inter.mp hx).1
  · have hαμ₀ : ZFSet.pair α μ₀ ∈ selOrd := (ZFSet.mem_sep.mp hαA').2
    obtain ⟨_, _, _, _, _, hpEq, gDiff, hgDiff⟩ := ZFSet.mem_sep.mp (hselOrdR α μ₀ hαμ₀)
    obtain ⟨eα, eμ⟩ := ZFSet.pair_injective hpEq
    rw [← eα, ← eμ] at hgDiff
    exact ⟨gDiff.1, gDiff.2, hgDiff⟩

/-- Helper stage for `exists_uniform_family_perm_of_ch`: embeds `Δ` and `μ₀` into disjoint
halves of `ω` in `M`, returning opaque sets `VΔ, VOdd, V₀, ψΔ, fOdd₀ ∈ M` so downstream proofs
do not unfold large `let`-definitions during unification. -/
private theorem exists_uniform_target_omega0 {M : ZFClass.{u}} (hZF : M.IsZFModel)
    {Δ μ₀ : ZFSet.{u}} (hΔM : Δ ∈ M) (hμ₀M : μ₀ ∈ M) (hμ₀Subω : μ₀ ⊆ Ordinal.omega0.toZFSet)
    {μΔ : Ordinal.{u}} (hμΔLe : μΔ ≤ Ordinal.omega0) (hμΔM : μΔ.toZFSet ∈ M)
    {eΔ : ZFSet.{u}} (heΔM : eΔ ∈ M) (heΔ : ZFSet.IsZFBijection Δ μΔ.toZFSet eΔ) :
    ∃ (VΔ VOdd V₀ ψΔ fOdd₀ : ZFSet.{u}),
      VΔ ∈ M ∧ VOdd ∈ M ∧ V₀ ∈ M ∧ ψΔ ∈ M ∧ fOdd₀ ∈ M ∧
      VΔ ∩ VOdd = ∅ ∧ V₀ = VΔ ∪ VOdd ∧
      V₀ ⊆ Ordinal.omega0.toZFSet ∧ M.IsModelCountable V₀ ∧
      ZFSet.IsZFBijection Δ VΔ ψΔ ∧ ZFSet.IsZFBijection μ₀ VOdd fOdd₀ := by
  let htr := hZF.isTransitiveClass
  let hrud := hZF.isRudimentaryClosed
  let hcomp := hZF.satisfiesComprehension
  have hωM := hZF.stOmg0_toZFSet_mem
  have hμΔSubω : μΔ.toZFSet ⊆ Ordinal.omega0.toZFSet := toZFSet_subset_of_le hμΔLe
  have hω0Card : M.IsInnerModelCardinal Ordinal.omega0 :=
    Cardinal.ord_aleph0 ▸ isInnerModelCardinal_ord Cardinal.aleph0
      (Cardinal.ord_aleph0.symm ▸ hωM)
  obtain ⟨πω, hπωM, hπω⟩ := hZF.stExst_isZFInjection_prod_self le_rfl hω0Card
  have h0ω : (∅ : ZFSet.{u}) ∈ Ordinal.omega0.toZFSet :=
    Ordinal.toZFSet_zero ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr Ordinal.omega0_pos
  have h1ω : (insert (∅ : ZFSet.{u}) ∅ : ZFSet.{u}) ∈ Ordinal.omega0.toZFSet := by
    have h1 : (insert (∅ : ZFSet.{u}) ∅ : ZFSet.{u}) = ((1 : ℕ) : Ordinal.{u}).toZFSet := by
      rw [Nat.cast_one, show (1 : Ordinal.{u}) = 0 + 1 from (zero_add 1).symm,
        Ordinal.toZFSet_add_one, Ordinal.toZFSet_zero]
    rw [h1]
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 1)
  have h01Ne : (∅ : ZFSet.{u}) ≠ insert ∅ ∅ := fun hEq ↦ by
    have hm : (∅ : ZFSet.{u}) ∈ insert (∅ : ZFSet.{u}) ∅ := ZFSet.mem_insert_iff.mpr (.inl rfl)
    rw [← hEq] at hm; exact ZFSet.notMem_empty ∅ hm
  let evenSet := Ordinal.omega0.toZFSet.sep fun y ↦
    ∃ n : M, n.1 ∈ Ordinal.omega0.toZFSet ∧ ZFSet.pair (ZFSet.pair ∅ n.1) y ∈ πω
  let oddSet := Ordinal.omega0.toZFSet.sep fun y ↦
    ∃ n : M, n.1 ∈ Ordinal.omega0.toZFSet ∧ ZFSet.pair (ZFSet.pair (insert ∅ ∅) n.1) y ∈ πω
  have hEvenSub : evenSet ⊆ Ordinal.omega0.toZFSet := ZFSet.sep_subset
  have hOddSub : oddSet ⊆ Ordinal.omega0.toZFSet := ZFSet.sep_subset
  have hDisjEO : evenSet ∩ oddSet = ∅ := by
    apply ZFSet.ext; intro m
    refine ⟨fun hm ↦ ?_, fun hm ↦ (ZFSet.notMem_empty m hm).elim⟩
    obtain ⟨hm1, hm2⟩ := ZFSet.mem_inter.mp hm
    obtain ⟨_, n₁, hn1, hp1⟩ := ZFSet.mem_sep.mp hm1
    obtain ⟨_, n₂, hn2, hp2⟩ := ZFSet.mem_sep.mp hm2
    have hp := hπω.2 _ (ZFSet.pair_mem_prod.mpr ⟨h0ω, hn1⟩)
      _ (ZFSet.pair_mem_prod.mpr ⟨h1ω, hn2⟩) m hp1 hp2
    exact (h01Ne (ZFSet.pair_injective hp).1).elim
  let fEven := (Ordinal.omega0.toZFSet.prod evenSet).sep fun z ↦
    ∃ n y : M, n.1 ∈ Ordinal.omega0.toZFSet ∧ z = ZFSet.pair n.1 y.1 ∧
      ZFSet.pair (ZFSet.pair ∅ n.1) y.1 ∈ πω
  let fOdd := (Ordinal.omega0.toZFSet.prod oddSet).sep fun z ↦
    ∃ n y : M, n.1 ∈ Ordinal.omega0.toZFSet ∧ z = ZFSet.pair n.1 y.1 ∧
      ZFSet.pair (ZFSet.pair (insert ∅ ∅) n.1) y.1 ∈ πω
  have hPairPairDef : ∀ c : M, M.StDef 2 fun xs ↦
      ZFSet.pair (ZFSet.pair c.1 (xs 0).1) (xs 1).1 ∈ πω := fun c ↦
    StDef.congr (fun xs ↦
        ⟨fun h ↦ ⟨⟨ZFSet.pair c.1 (xs 0).1, hrud.pair_mem c.2 (xs 0).2⟩, rfl, h⟩,
         fun ⟨_, ha, h⟩ ↦ ha ▸ h⟩) <|
      StDef.ex <|
        ((((isDef_isPair htr).relabel (![0, 2, 1] : Fin 3 → Fin 3)).fix c).relabel
          (![0, 1] : Fin 2 → Fin 3)).and
        (stDef_pairMem_const htr ⟨πω, hπωM⟩ 0 2)
  have hEvenM : evenSet ∈ M := by
    refine (StDef.congr (fun xs ↦ ?_) <|
      StDef.ex ((StDef.of_mem_const 0 ⟨_, hωM⟩).and
        (hPairPairDef ⟨∅, hrud.empty_mem⟩))).sep_mem htr hcomp hωM
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hOddM : oddSet ∈ M := by
    refine (StDef.congr (fun xs ↦ ?_) <|
      StDef.ex ((StDef.of_mem_const 0 ⟨_, hωM⟩).and
        (hPairPairDef ⟨insert ∅ ∅, hrud.insert_mem hrud.empty_mem hrud.empty_mem⟩))).sep_mem
      htr hcomp hωM
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hfEvenM : fEven ∈ M := by
    refine (StDef.congr (fun xs ↦ ?_) <|
      StDef.ex <| StDef.ex <|
        (StDef.of_mem_const 1 ⟨_, hωM⟩).and <|
        ((isDef_isPair htr).relabel (![1, 0, 2] : Fin 3 → Fin 3)).and <|
        ((hPairPairDef ⟨∅, hrud.empty_mem⟩).relabel (![1, 0] : Fin 2 → Fin 3))).sep_mem
      htr hcomp (hrud.prod_mem hωM hEvenM)
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hfOddM : fOdd ∈ M := by
    refine (StDef.congr (fun xs ↦ ?_) <|
      StDef.ex <| StDef.ex <|
        (StDef.of_mem_const 1 ⟨_, hωM⟩).and <|
        ((isDef_isPair htr).relabel (![1, 0, 2] : Fin 3 → Fin 3)).and <|
        ((hPairPairDef ⟨insert ∅ ∅, hrud.insert_mem hrud.empty_mem hrud.empty_mem⟩).relabel
          (![1, 0] : Fin 2 → Fin 3))).sep_mem
      htr hcomp (hrud.prod_mem hωM hOddM)
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hfEvenInj : ZFSet.IsZFInjection Ordinal.omega0.toZFSet evenSet fEven := by
    refine ⟨⟨ZFSet.sep_subset, fun n hn ↦ ?_⟩, fun n₁ hn₁ n₂ hn₂ y h1 h2 ↦ ?_⟩
    · obtain ⟨y, hy, hyU⟩ := hπω.1.2 (ZFSet.pair ∅ n) (ZFSet.pair_mem_prod.mpr ⟨h0ω, hn⟩)
      have hyω := (ZFSet.pair_mem_prod.mp (hπω.1.1 hy)).2
      have hyE : y ∈ evenSet := ZFSet.mem_sep.mpr ⟨hyω, ⟨n, htr.mem_of_mem hωM hn⟩, hn, hy⟩
      refine ⟨y, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hn, hyE⟩,
        ⟨n, htr.mem_of_mem hωM hn⟩, ⟨y, htr.mem_of_mem hωM hyω⟩, hn, rfl, hy⟩, fun y' hy' ↦ ?_⟩
      obtain ⟨_, n', _, _, hEq, hy'π⟩ := ZFSet.mem_sep.mp hy'
      obtain ⟨en, ey⟩ := ZFSet.pair_injective hEq
      exact ey.trans (hyU _ (en ▸ hy'π))
    · obtain ⟨_, n₁', _, _, hEq1, h1π⟩ := ZFSet.mem_sep.mp h1
      obtain ⟨_, n₂', _, _, hEq2, h2π⟩ := ZFSet.mem_sep.mp h2
      obtain ⟨en1, ey1⟩ := ZFSet.pair_injective hEq1
      obtain ⟨en2, ey2⟩ := ZFSet.pair_injective hEq2
      have hp := hπω.2 _ (ZFSet.pair_mem_prod.mpr ⟨h0ω, hn₁⟩)
        _ (ZFSet.pair_mem_prod.mpr ⟨h0ω, hn₂⟩) y (en1 ▸ ey1 ▸ h1π) (en2 ▸ ey2 ▸ h2π)
      exact (ZFSet.pair_injective hp).2
  have hfOddInj : ZFSet.IsZFInjection Ordinal.omega0.toZFSet oddSet fOdd := by
    refine ⟨⟨ZFSet.sep_subset, fun n hn ↦ ?_⟩, fun n₁ hn₁ n₂ hn₂ y h1 h2 ↦ ?_⟩
    · obtain ⟨y, hy, hyU⟩ := hπω.1.2 (ZFSet.pair (insert ∅ ∅) n) (ZFSet.pair_mem_prod.mpr ⟨h1ω, hn⟩)
      have hyω := (ZFSet.pair_mem_prod.mp (hπω.1.1 hy)).2
      have hyO : y ∈ oddSet := ZFSet.mem_sep.mpr ⟨hyω, ⟨n, htr.mem_of_mem hωM hn⟩, hn, hy⟩
      refine ⟨y, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hn, hyO⟩,
        ⟨n, htr.mem_of_mem hωM hn⟩, ⟨y, htr.mem_of_mem hωM hyω⟩, hn, rfl, hy⟩, fun y' hy' ↦ ?_⟩
      obtain ⟨_, n', _, _, hEq, hy'π⟩ := ZFSet.mem_sep.mp hy'
      obtain ⟨en, ey⟩ := ZFSet.pair_injective hEq
      exact ey.trans (hyU _ (en ▸ hy'π))
    · obtain ⟨_, n₁', _, _, hEq1, h1π⟩ := ZFSet.mem_sep.mp h1
      obtain ⟨_, n₂', _, _, hEq2, h2π⟩ := ZFSet.mem_sep.mp h2
      obtain ⟨en1, ey1⟩ := ZFSet.pair_injective hEq1
      obtain ⟨en2, ey2⟩ := ZFSet.pair_injective hEq2
      have hp := hπω.2 _ (ZFSet.pair_mem_prod.mpr ⟨h1ω, hn₁⟩)
        _ (ZFSet.pair_mem_prod.mpr ⟨h1ω, hn₂⟩) y (en1 ▸ ey1 ▸ h1π) (en2 ▸ ey2 ▸ h2π)
      exact (ZFSet.pair_injective hp).2
  let fEvenΔ := ZFSet.funcRestrict fEven μΔ.toZFSet
  let fOdd₀ := ZFSet.funcRestrict fOdd μ₀
  have hfEvenΔM : fEvenΔ ∈ M := hZF.funcRestrict_mem hfEvenM hμΔM
  have hfOdd₀M : fOdd₀ ∈ M := hZF.funcRestrict_mem hfOddM hμ₀M
  let VΔ := fEvenΔ.ran
  let VOdd := fOdd₀.ran
  have hVΔM : VΔ ∈ M := hZF.ran_mem hfEvenΔM
  have hVOddM : VOdd ∈ M := hZF.ran_mem hfOdd₀M
  let V₀ := VΔ ∪ VOdd
  have hV₀M : V₀ ∈ M := hrud.union_mem hVΔM hVOddM
  have hVΔSubE : VΔ ⊆ evenSet := fun y hy ↦ by
    obtain ⟨x, hxy⟩ := ZFSet.mem_ran_iff.mp hy
    exact (ZFSet.pair_mem_prod.mp (hfEvenInj.1.1 (ZFSet.pair_mem_funcRestrict_iff.mp hxy).1)).2
  have hVOddSubO : VOdd ⊆ oddSet := fun y hy ↦ by
    obtain ⟨x, hxy⟩ := ZFSet.mem_ran_iff.mp hy
    exact (ZFSet.pair_mem_prod.mp (hfOddInj.1.1 (ZFSet.pair_mem_funcRestrict_iff.mp hxy).1)).2
  have hDisjV : VΔ ∩ VOdd = ∅ := by
    apply ZFSet.ext; intro y
    refine ⟨fun hy ↦ ?_, fun hy ↦ (ZFSet.notMem_empty y hy).elim⟩
    obtain ⟨hy1, hy2⟩ := ZFSet.mem_inter.mp hy
    have hmem : y ∈ evenSet ∩ oddSet := ZFSet.mem_inter.mpr ⟨hVΔSubE hy1, hVOddSubO hy2⟩
    rw [hDisjEO] at hmem
    exact hmem
  have hV₀Subω : V₀ ⊆ Ordinal.omega0.toZFSet := fun y hy ↦ by
    rcases ZFSet.mem_union.mp hy with h1 | h2
    · exact hEvenSub (hVΔSubE h1)
    · exact hOddSub (hVOddSubO h2)
  have hV₀Cnt : M.IsModelCountable V₀ :=
    hZF.isModelCountable_mono hV₀M hV₀Subω
      ⟨hωM, ZFSet.funcId Ordinal.omega0.toZFSet, hZF.funcId_mem hωM,
        (ZFSet.isZFBijection_funcId Ordinal.omega0.toZFSet).isZFInjection⟩
  have hfEvenΔBij : ZFSet.IsZFBijection μΔ.toZFSet VΔ fEvenΔ := by
    have hinj := hfEvenInj.restrict hμΔSubω
    refine ⟨⟨fun z hz ↦ ?_, hinj.1.2⟩, hinj.2, fun y hy ↦ ?_⟩
    · rcases ZFSet.mem_prod.mp (hinj.1.1 hz) with ⟨a, ha, b, _, rfl⟩
      exact ZFSet.pair_mem_prod.mpr ⟨ha, ZFSet.mem_ran_iff.mpr ⟨a, hz⟩⟩
    · obtain ⟨x, hxy⟩ := ZFSet.mem_ran_iff.mp hy
      exact ⟨x, (ZFSet.pair_mem_prod.mp (hinj.1.1 hxy)).1, hxy⟩
  have hfOdd₀Bij : ZFSet.IsZFBijection μ₀ VOdd fOdd₀ := by
    have hinj := hfOddInj.restrict hμ₀Subω
    refine ⟨⟨fun z hz ↦ ?_, hinj.1.2⟩, hinj.2, fun y hy ↦ ?_⟩
    · rcases ZFSet.mem_prod.mp (hinj.1.1 hz) with ⟨a, ha, b, _, rfl⟩
      exact ZFSet.pair_mem_prod.mpr ⟨ha, ZFSet.mem_ran_iff.mpr ⟨a, hz⟩⟩
    · obtain ⟨x, hxy⟩ := ZFSet.mem_ran_iff.mp hy
      exact ⟨x, (ZFSet.pair_mem_prod.mp (hinj.1.1 hxy)).1, hxy⟩
  let ψΔ := ZFSet.funcComp Δ VΔ eΔ fEvenΔ
  have hψΔM : ψΔ ∈ M := hZF.funcComp_mem hΔM hμΔM hVΔM heΔM hfEvenΔM heΔ.1.1
  have hψΔBij : ZFSet.IsZFBijection Δ VΔ ψΔ := ZFSet.isZFBijection_funcComp heΔ hfEvenΔBij
  exact ⟨VΔ, VOdd, V₀, ψΔ, fOdd₀, hVΔM, hVOddM, hV₀M, hψΔM, hfOdd₀M,
    hDisjV, rfl, hV₀Subω, hV₀Cnt, hψΔBij, hfOdd₀Bij⟩

/-- First stage of Lemma `\label{permutations13}`: given an $(\omega_2)^M$-sized $\Delta$-system
`S : A → P^M(ω₂^M)` of internally countable sets with root `Δ`, extracts an $(\omega_2)^M$-sized
subfamily `A' ⊆ A` in `M`, a countable target set `V₀ ⊆ ω`, a bijection `ψΔ : Δ → VΔ`, and a
family `σFam ∈ M` of internal permutations mapping each `S(α)` onto `V₀` and extending `ψΔ`. -/
theorem exists_uniform_family_perm_of_ch {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {A S Δ : ZFSet.{u}} (hAM : A ∈ M)
    (hACard : M.HasModelEquinumerous A M.modelOmegaTwo.toZFSet)
    (hSM : S ∈ M) (hSFunc : ZFSet.IsFunc A (M.powersetIn M.modelOmegaTwo.toZFSet) S)
    (hSCnt : ∀ α ∈ A, M.IsModelCountable (ZFSet.zfApp S α))
    (hΔM : Δ ∈ M)
    (hDeltaSys : ∀ α ∈ A, ∀ β ∈ A, α ≠ β →
      ZFSet.zfApp S α ∩ ZFSet.zfApp S β = Δ) :
    ∃ A' ∈ M, A' ⊆ A ∧ M.HasModelEquinumerous A' M.modelOmegaTwo.toZFSet ∧
      ∃ (V₀ ψΔ σFam : ZFSet.{u}),
        V₀ ⊆ Ordinal.omega0.toZFSet ∧ V₀ ∈ M ∧ ψΔ ∈ M ∧
        ZFSet.IsFunc Δ V₀ ψΔ ∧ σFam ∈ M ∧
        ZFSet.IsFunc A'
          (M.powersetIn (M.modelOmegaTwo.toZFSet.prod M.modelOmegaTwo.toZFSet)) σFam ∧
        ∀ α ∈ A', ∃ σ : ModelOmegaTwoPerm M,
          σ.graph = ZFSet.zfApp σFam α ∧
          (∀ x : OmegaTwoIdx M, x.1 ∈ ZFSet.zfApp S α ↔ (σ.perm x).1 ∈ V₀) ∧
          (∀ x : OmegaTwoIdx M, x.1 ∈ Δ → ZFSet.pair x.1 (σ.perm x).1 ∈ ψΔ) := by
  classical
  let hZF := hM.isZFModel; let htr := hZF.isTransitiveClass
  let hrud := hZF.isRudimentaryClosed; let hcomp := hZF.satisfiesComprehension
  obtain ⟨hω1Card, hω1M, hω2Card, hω2M⟩ := modelOmegaTwo_card_mem_obs hZF
  have hω2Spec := hZF.stInnrModelOrdSucc_spc hω1M
  let Pω2 := M.powersetIn (M.modelOmegaTwo.toZFSet.prod M.modelOmegaTwo.toZFSet)
  have hPω2M : Pω2 ∈ M := hZF.powersetIn_mem (hrud.prod_mem hω2M hω2M)
  obtain ⟨A', hA'M, hA'SubA, hA'Card, hΔSubS,
      ⟨μΔ, hμΔLe, hμΔM, eΔ, heΔM, heΔ⟩, μ₀, hμ₀M, hμ₀Subω, hDiffBij⟩ :=
    exists_constant_ord_subfamily_of_ch hM hAM hACard hSM hSFunc hSCnt hΔM hDeltaSys
  obtain ⟨VΔ, VOdd, V₀, ψΔ, fOdd₀, hVΔM, hVOddM, hV₀M, hψΔM, hfOdd₀M,
      hDisjV, hV₀Union, hV₀Subω, hV₀Cnt, hψΔBij, hfOdd₀Bij⟩ :=
    exists_uniform_target_omega0 hZF hΔM hμ₀M hμ₀Subω hμΔLe hμΔM heΔM heΔ
  -- For each `α ∈ A'`, construct `σ̃_α : ModelOmegaTwoPerm M` mapping `S(α)` bijectively onto `V₀`
  -- and extending `ψΔ` on `Δ`.
  have hExistsTilde : ∀ α ∈ A', ∃ σ : ModelOmegaTwoPerm M,
      (∀ x : OmegaTwoIdx M, x.1 ∈ ZFSet.zfApp S α ↔ (σ.perm x).1 ∈ V₀) ∧
      (∀ x : OmegaTwoIdx M, x.1 ∈ Δ → ZFSet.pair x.1 (σ.perm x).1 ∈ ψΔ) := by
    intro α hαA'
    have hαA : α ∈ A := hA'SubA hαA'
    obtain ⟨gDiff, hgDiffM, hgDiff⟩ := hDiffBij α hαA'
    let Sα := ZFSet.zfApp S α
    have hSαMem := isFunc_pair_zfApp_mem hSFunc hαA
    have hSαSub : Sα ⊆ M.modelOmegaTwo.toZFSet :=
      (mem_powersetIn_iff.mp (ZFSet.pair_mem_prod.mp (hSFunc.1 hSαMem)).2).1
    have hSαM : Sα ∈ M := (mem_powersetIn_iff.mp (ZFSet.pair_mem_prod.mp (hSFunc.1 hSαMem)).2).2
    have hDiffM : Sα \ Δ ∈ M := hrud.sdiff_mem hSαM hΔM
    let ψDiff := ZFSet.funcComp (Sα \ Δ) VOdd gDiff fOdd₀
    have hψDiffM : ψDiff ∈ M := hZF.funcComp_mem hDiffM hμ₀M hVOddM hgDiffM hfOdd₀M hgDiff.1.1
    have hψDiffBij : ZFSet.IsZFBijection (Sα \ Δ) VOdd ψDiff :=
      ZFSet.isZFBijection_funcComp hgDiff hfOdd₀Bij
    have hΔSubSα : Δ ⊆ Sα := hΔSubS α hαA'
    let ψSα := ψΔ ∪ ψDiff
    have hψSαM : ψSα ∈ M := hrud.union_mem hψΔM hψDiffM
    have hψSαBij : ZFSet.IsZFBijection Sα V₀ ψSα := by
      refine ⟨⟨fun z hz ↦ ?_, fun x hx ↦ ?_⟩, fun x₁ _ x₂ _ y h1 h2 ↦ ?_, fun y hy ↦ ?_⟩
      · rcases ZFSet.mem_union.mp hz with h1 | h2
        · rcases ZFSet.mem_prod.mp (hψΔBij.1.1 h1) with ⟨a, ha, b, hb, rfl⟩
          exact ZFSet.pair_mem_prod.mpr ⟨hΔSubSα ha, hV₀Union ▸ ZFSet.mem_union.mpr (.inl hb)⟩
        · rcases ZFSet.mem_prod.mp (hψDiffBij.1.1 h2) with ⟨a, ha, b, hb, rfl⟩
          exact ZFSet.pair_mem_prod.mpr
            ⟨(ZFSet.mem_sdiff.mp ha).1, hV₀Union ▸ ZFSet.mem_union.mpr (.inr hb)⟩
      · by_cases hxΔ : x ∈ Δ
        · obtain ⟨y, hy, hyU⟩ := hψΔBij.1.2 x hxΔ
          refine ⟨y, ZFSet.mem_union.mpr (.inl hy), fun y' hy' ↦ ?_⟩
          rcases ZFSet.mem_union.mp hy' with h1 | h2
          · exact hyU y' h1
          · exact ((ZFSet.mem_sdiff.mp (ZFSet.pair_mem_prod.mp (hψDiffBij.1.1 h2)).1).2 hxΔ).elim
        · have hxD : x ∈ Sα \ Δ := ZFSet.mem_sdiff.mpr ⟨hx, hxΔ⟩
          obtain ⟨y, hy, hyU⟩ := hψDiffBij.1.2 x hxD
          refine ⟨y, ZFSet.mem_union.mpr (.inr hy), fun y' hy' ↦ ?_⟩
          rcases ZFSet.mem_union.mp hy' with h1 | h2
          · exact (hxΔ (ZFSet.pair_mem_prod.mp (hψΔBij.1.1 h1)).1).elim
          · exact hyU y' h2
      · rcases ZFSet.mem_union.mp h1 with h1a | h1b <;> rcases ZFSet.mem_union.mp h2 with h2a | h2b
        · exact hψΔBij.2.1 x₁ (ZFSet.pair_mem_prod.mp (hψΔBij.1.1 h1a)).1
            x₂ (ZFSet.pair_mem_prod.mp (hψΔBij.1.1 h2a)).1 y h1a h2a
        · have hy1 := (ZFSet.pair_mem_prod.mp (hψΔBij.1.1 h1a)).2
          have hy2 := (ZFSet.pair_mem_prod.mp (hψDiffBij.1.1 h2b)).2
          have hmem : y ∈ (∅ : ZFSet.{u}) := by
            rw [← hDisjV]; exact ZFSet.mem_inter.mpr ⟨hy1, hy2⟩
          exact (ZFSet.notMem_empty y hmem).elim
        · have hy1 := (ZFSet.pair_mem_prod.mp (hψΔBij.1.1 h2a)).2
          have hy2 := (ZFSet.pair_mem_prod.mp (hψDiffBij.1.1 h1b)).2
          have hmem : y ∈ (∅ : ZFSet.{u}) := by
            rw [← hDisjV]; exact ZFSet.mem_inter.mpr ⟨hy1, hy2⟩
          exact (ZFSet.notMem_empty y hmem).elim
        · exact hψDiffBij.2.1 x₁ (ZFSet.pair_mem_prod.mp (hψDiffBij.1.1 h1b)).1
            x₂ (ZFSet.pair_mem_prod.mp (hψDiffBij.1.1 h2b)).1 y h1b h2b
      · rcases ZFSet.mem_union.mp (hV₀Union ▸ hy) with hy1 | hy2
        · obtain ⟨x, hxΔ, hxy⟩ := hψΔBij.2.2 y hy1
          exact ⟨x, hΔSubSα hxΔ, ZFSet.mem_union.mpr (.inl hxy)⟩
        · obtain ⟨x, hxD, hxy⟩ := hψDiffBij.2.2 y hy2
          exact ⟨x, (ZFSet.mem_sdiff.mp hxD).1, ZFSet.mem_union.mpr (.inr hxy)⟩
    obtain ⟨σ, hσExt⟩ := exists_bij_extension_omegaTwo hM hSαM hV₀M hψSαM hSαSub
      (fun _ hy ↦ toZFSet_subset_of_le (hZF.modelOmegaOne_spec.1.le.trans hω2Spec.1.le)
        (hV₀Subω hy))
      (hSCnt α hαA) hV₀Cnt hψSαBij
    refine ⟨σ, fun x ↦ ?_, fun x hxΔ ↦ ?_⟩
    · constructor
      · intro hxS
        exact (ZFSet.pair_mem_prod.mp (hψSαBij.1.1 (hσExt x.1 hxS))).2
      · intro hσV₀
        obtain ⟨y, hyS, hyV₀⟩ := hψSαBij.2.2 (σ.perm x).1 hσV₀
        have hyExt := hσExt y hyS
        obtain ⟨w, _, hwU⟩ := hψSαBij.1.2 y hyS
        have hyEq : (σ.perm ⟨y, hSαSub hyS⟩).1 = (σ.perm x).1 :=
          (hwU _ hyExt).trans (hwU _ hyV₀).symm
        have hxEq : (⟨y, hSαSub hyS⟩ : OmegaTwoIdx M) = x := σ.perm.injective (Subtype.ext hyEq)
        exact congrArg Subtype.val hxEq ▸ hyS
    · have hmem := hσExt x.1 (hΔSubSα hxΔ)
      rcases ZFSet.mem_union.mp hmem with h1 | h2
      · exact h1
      · exact ((ZFSet.mem_sdiff.mp (ZFSet.pair_mem_prod.mp (hψDiffBij.1.1 h2)).1).2 hxΔ).elim
  -- Choose `σ̃Fam ∈ M` selecting `σ̃_α.graph` for each `α ∈ A'`.
  let BijΩ₂ := Pω2.sep fun g ↦
    ZFSet.IsZFBijection M.modelOmegaTwo.toZFSet M.modelOmegaTwo.toZFSet g
  have hBijΩ₂M : BijΩ₂ ∈ M :=
    (((isDef_isBij htr).fix ⟨_, hω2M⟩).fix ⟨_, hω2M⟩).sep_mem htr hcomp hPω2M
  let Rσ := (A'.prod BijΩ₂).sep fun q ↦ ∃ α g : M,
    α.1 ∈ A' ∧ g.1 ∈ BijΩ₂ ∧ q = ZFSet.pair α.1 g.1 ∧
    (∀ x y : M, x.1 ∈ ZFSet.zfApp S α.1 → ZFSet.pair x.1 y.1 ∈ g.1 → y.1 ∈ V₀) ∧
    (∀ y : M, y.1 ∈ V₀ → ∃ x : M, x.1 ∈ ZFSet.zfApp S α.1 ∧ ZFSet.pair x.1 y.1 ∈ g.1) ∧
    (∀ x y : M, x.1 ∈ Δ → ZFSet.pair x.1 y.1 ∈ g.1 → ZFSet.pair x.1 y.1 ∈ ψΔ)
  have hRσM : Rσ ∈ M := by
    have hMemS : M.StDef 2 (fun xs ↦
        ∃ z : M, ZFSet.pair (xs 0).1 z.1 ∈ S ∧ (xs 1).1 ∈ z.1) :=
      StDef.congr (fun xs ↦ by simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]) <|
        StDef.ex ((stDef_pairMem_const htr ⟨S, hSM⟩ 1 0).and (StDef.of_mem 2 0))
    refine (StDef.congr (fun xs ↦ ?_) <|
      StDef.ex <| StDef.ex <|
        (StDef.of_mem_const 1 ⟨A', hA'M⟩).and <|
        (StDef.of_mem_const 0 ⟨BijΩ₂, hBijΩ₂M⟩).and <|
        ((isDef_isPair htr).relabel (![1, 0, 2] : Fin 3 → Fin 3)).and <|
        (StDef.all <| StDef.all <|
          (hMemS.relabel (![3, 1] : Fin 2 → Fin 5)).imp <|
          ((isDef_pairMem htr).relabel (![1, 0, 2] : Fin 3 → Fin 5)).imp <|
          (StDef.of_mem_const 0 ⟨V₀, hV₀M⟩)).and <|
        (StDef.all <|
          (StDef.of_mem_const 0 ⟨V₀, hV₀M⟩).imp <|
          StDef.ex <|
            (hMemS.relabel (![3, 0] : Fin 2 → Fin 5)).and <|
            ((isDef_pairMem htr).relabel (![0, 1, 2] : Fin 3 → Fin 5))).and <|
        (StDef.all <| StDef.all <|
          (StDef.of_mem_const 1 ⟨Δ, hΔM⟩).imp <|
          ((isDef_pairMem htr).relabel (![1, 0, 2] : Fin 3 → Fin 5)).imp <|
          (stDef_pairMem_const htr ⟨ψΔ, hψΔM⟩ 1 0))).sep_mem
      htr hcomp (hrud.prod_mem hA'M hBijΩ₂M)
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hIffS : ∀ α : M, α.1 ∈ A' → ∀ u : M,
        u.1 ∈ ZFSet.zfApp S α.1 ↔ ∃ z : M, ZFSet.pair α.1 z.1 ∈ S ∧ u.1 ∈ z.1 := by
      intro α hαA' u
      constructor
      · intro hu
        exact ⟨⟨ZFSet.zfApp S α.1, hZF.zfApp_mem hSM⟩,
          isFunc_pair_zfApp_mem hSFunc (hA'SubA hαA'), hu⟩
      · rintro ⟨z, hzS, huz⟩
        have hzEq : z.1 = ZFSet.zfApp S α.1 :=
          (hSFunc.2 α.1 (hA'SubA hαA')).unique hzS (isFunc_pair_zfApp_mem hSFunc (hA'SubA hαA'))
        rwa [← hzEq]
    constructor
    · rintro ⟨α, g, hαA', hgB, hq, h1, h2, h3⟩
      exact ⟨α, g, hαA', hgB, hq,
        fun x y hx hxy ↦ h1 x y ((hIffS α hαA' x).mpr hx) hxy,
        fun y hy ↦ by
          obtain ⟨x, hx, hxy⟩ := h2 y hy
          exact ⟨x, (hIffS α hαA' x).mp hx, hxy⟩,
        h3⟩
    · rintro ⟨α, g, hαA', hgB, hq, h1, h2, h3⟩
      exact ⟨α, g, hαA', hgB, hq,
        fun x y hx hxy ↦ h1 x y ((hIffS α hαA' x).mp hx) hxy,
        fun y hy ↦ by
          obtain ⟨x, hx, hxy⟩ := h2 y hy
          exact ⟨x, (hIffS α hαA' x).mpr hx, hxy⟩,
        h3⟩
  have hRσTot : ∀ α ∈ A', ∃ g ∈ BijΩ₂, ZFSet.pair α g ∈ Rσ := by
    intro α hαA'
    obtain ⟨σ, hσV₀, hσΔ⟩ := hExistsTilde α hαA'
    have hgBij : σ.graph ∈ BijΩ₂ := ZFSet.mem_sep.mpr
      ⟨mem_powersetIn_iff.mpr ⟨σ.isZFBijection.1.1, σ.graph_mem⟩, σ.isZFBijection⟩
    refine ⟨σ.graph, hgBij, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hαA', hgBij⟩,
      ⟨α, htr.mem_of_mem hA'M hαA'⟩, ⟨σ.graph, σ.graph_mem⟩, hαA', hgBij, rfl,
      fun x y hxS hxy ↦ ?_, fun y hyV₀ ↦ ?_, fun x y hxΔ hxy ↦ ?_⟩⟩
    · have hxΩ2 := (ZFSet.pair_mem_prod.mp (σ.isZFBijection.1.1 hxy)).1
      have hyEq : (σ.perm ⟨x.1, hxΩ2⟩).1 = y.1 :=
        congrArg Subtype.val ((σ.mem_graph_iff ⟨x.1, hxΩ2⟩ ⟨y.1,
          (ZFSet.pair_mem_prod.mp (σ.isZFBijection.1.1 hxy)).2⟩).mp hxy)
      exact hyEq ▸ (hσV₀ ⟨x.1, hxΩ2⟩).mp hxS
    · have hyΩ2 : y.1 ∈ M.modelOmegaTwo.toZFSet :=
        toZFSet_subset_of_le (hZF.modelOmegaOne_spec.1.le.trans hω2Spec.1.le) (hV₀Subω hyV₀)
      let x := σ.perm.symm ⟨y.1, hyΩ2⟩
      have hxV₀ : (σ.perm x).1 ∈ V₀ := by simpa [x] using hyV₀
      refine ⟨⟨x.1, htr.mem_of_mem hω2M x.2⟩, (hσV₀ x).mpr hxV₀, ?_⟩
      have hgr := (σ.mem_graph_iff x ⟨y.1, hyΩ2⟩).mpr (by simp [x])
      exact hgr
    · have hxΩ2 := (ZFSet.pair_mem_prod.mp (σ.isZFBijection.1.1 hxy)).1
      have hyEq : (σ.perm ⟨x.1, hxΩ2⟩).1 = y.1 :=
        congrArg Subtype.val ((σ.mem_graph_iff ⟨x.1, hxΩ2⟩ ⟨y.1,
          (ZFSet.pair_mem_prod.mp (σ.isZFBijection.1.1 hxy)).2⟩).mp hxy)
      exact hyEq ▸ hσΔ ⟨x.1, hxΩ2⟩ hxΔ
  obtain ⟨σFam, hσFamM, hσFamF, hσFamR⟩ := hM.exists_choice_func hA'M hBijΩ₂M hRσM hRσTot
  have hσFamPerm : ∀ α (hα : α ∈ A'), ∃ σ : ModelOmegaTwoPerm M,
      σ.graph = ZFSet.zfApp σFam α ∧
      (∀ x : OmegaTwoIdx M, x.1 ∈ ZFSet.zfApp S α ↔ (σ.perm x).1 ∈ V₀) ∧
      (∀ x : OmegaTwoIdx M, x.1 ∈ Δ → ZFSet.pair x.1 (σ.perm x).1 ∈ ψΔ) := by
    intro α hαA'
    have hmem := isFunc_pair_zfApp_mem hσFamF hαA'
    obtain ⟨_, _, _, _, hgBij, hpEq, hV₀p, hSurjV₀, hΔp⟩ := ZFSet.mem_sep.mp (hσFamR α _ hmem)
    obtain ⟨eα, eg⟩ := ZFSet.pair_injective hpEq
    rw [← eα] at hV₀p hSurjV₀
    rw [← eg] at hgBij hV₀p hSurjV₀ hΔp
    have hgM : ZFSet.zfApp σFam α ∈ M := (mem_powersetIn_iff.mp (ZFSet.mem_sep.mp hgBij).1).2
    have hBij := (ZFSet.mem_sep.mp hgBij).2
    let σ := ModelOmegaTwoPerm.ofZFBijection hgM hBij
    refine ⟨σ, rfl, fun x ↦ ?_, fun x hxΔ ↦ ?_⟩
    · refine ⟨fun hxS ↦ hV₀p ⟨x.1, htr.mem_of_mem hω2M x.2⟩
        ⟨(σ.perm x).1, htr.mem_of_mem hω2M (σ.perm x).2⟩ hxS
        ((σ.mem_graph_iff x (σ.perm x)).mpr rfl), fun hσV₀ ↦ ?_⟩
      obtain ⟨x', hx'S, hx'y⟩ := hSurjV₀
        ⟨(σ.perm x).1, htr.mem_of_mem hω2M (σ.perm x).2⟩ hσV₀
      have hx'Ω2 := (ZFSet.pair_mem_prod.mp (hBij.1.1 hx'y)).1
      exact hBij.2.1 x'.1 hx'Ω2 x.1 x.2 (σ.perm x).1 hx'y
        ((σ.mem_graph_iff x (σ.perm x)).mpr rfl) ▸ hx'S
    · exact hΔp ⟨x.1, htr.mem_of_mem hω2M x.2⟩
        ⟨(σ.perm x).1, htr.mem_of_mem hω2M (σ.perm x).2⟩ hxΔ
        ((σ.mem_graph_iff x (σ.perm x)).mpr rfl)
  refine ⟨A', hA'M, hA'SubA, hA'Card, V₀, ψΔ, σFam, hV₀Subω, hV₀M, hψΔM,
    ⟨fun z hz ↦ ?_, hψΔBij.1.2⟩, hσFamM,
    ⟨fun z hz ↦ ?_, hσFamF.2⟩, hσFamPerm⟩
  · obtain ⟨x, hx, y, hy, rfl⟩ := ZFSet.mem_prod.mp (hψΔBij.1.1 hz)
    exact ZFSet.pair_mem_prod.mpr ⟨hx, hV₀Union ▸ ZFSet.mem_union.mpr (.inl hy)⟩
  · obtain ⟨a, ha, g, hg, rfl⟩ := ZFSet.mem_prod.mp (hσFamF.1 hz)
    exact ZFSet.pair_mem_prod.mpr ⟨ha, (ZFSet.mem_sep.mp hg).1⟩

end InvolutionFamily

end Papers.arxiv_2412_11191

end
