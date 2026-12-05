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

public import Papers.arxiv_2412_11191.EmbeddingObstruction

/-!
# Section 3 (Involution Family Lemma): Extraction of Matching Involutions under $\mathsf{CH}$

This module proves Lemma `\label{permutations13}` (`exists_involution_family_of_ch`) of Damian
Głodkowski and Piotr Koszmider, *Products of C*-algebras that do not embed into the Calkin algebra*
(`arXiv:2412.11191`), under standard Lean axioms:

- Given an $(\omega_2)^M$-sized $\Delta$-system $(S_\alpha)_{\alpha \in A}$ of countable subsets
  of $(\omega_2)^M$ with root $\Delta$ and nice $\mathbb{P}$-names $(\dot{v}_\alpha(l))_{l \in
  \mathbb{N}}$ supported in $S_\alpha$, under $\mathsf{CH}$ in $M$ there exists an
  $(\omega_2)^M$-sized subfamily $C \subseteq A$ in $M$ and internal involutions
  $\sigma_{\alpha,\beta} \in \mathrm{ModelOmegaTwoPerm}\ M$ matching $S_\alpha \leftrightarrow
  S_\beta$, fixing $\Delta$ pointwise, and transporting $\dot{v}_\alpha(l) \mapsto
  \dot{v}_\beta(l)$.
-/

public section

open Set FirstOrder Language ZFClass

namespace Papers.arxiv_2412_11191

universe u

section InvolutionFamily

private theorem permLiftName_mul_of_hasSupport {M : ZFClass.{u}} {S : Set (OmegaTwoIdx M)}
    (σ₁ σ₂ : Equiv.Perm (OmegaTwoIdx M)) {x : ZFSet.{u}} (hx : HasSupport S x) :
    permLiftName (σ₁ * σ₂) x = permLiftName σ₁ (permLiftName σ₂ x) := by
  induction x using (InvImage.wf ZFSet.rank wellFounded_lt).induction with
  | h x ih =>
    ext z
    by_cases hp : ∃ y p, z = ZFSet.pair y p
    · obtain ⟨y', p', rfl⟩ := hp
      rw [pair_mem_permLiftName_iff, pair_mem_permLiftName_iff]
      constructor
      · rintro ⟨y, p, hmem, hyEq, hpEq⟩
        obtain ⟨⟨q, rfl, _⟩, hxy⟩ := (hasSupport_iff.mp hx) y p hmem
        refine ⟨permLiftName σ₂ y, permZF σ₂ q.toZFSet,
          (pair_mem_permLiftName_iff σ₂ x _ _).mpr ⟨y, q.toZFSet, hmem, rfl, rfl⟩, ?_, ?_⟩
        · rw [hyEq, ih y (ZFSet.rank_lt_of_pair_mem hmem) hxy]
        · rw [hpEq, permZF_toZFSet, permZF_toZFSet, permZF_toZFSet,
            ← CohenCond.permLiftCond_mul]
      · rintro ⟨y₂, p₂, hmem₂, hyEq, hpEq⟩
        obtain ⟨y, p, hmem, rfl, rfl⟩ := (pair_mem_permLiftName_iff σ₂ x y₂ p₂).mp hmem₂
        obtain ⟨⟨q, rfl, _⟩, hxy⟩ := (hasSupport_iff.mp hx) y p hmem
        refine ⟨y, q.toZFSet, hmem, ?_, ?_⟩
        · rw [hyEq, ih y (ZFSet.rank_lt_of_pair_mem hmem) hxy]
        · rw [hpEq, permZF_toZFSet, permZF_toZFSet, permZF_toZFSet,
            ← CohenCond.permLiftCond_mul]
    · rw [nonpair_mem_permLiftName_iff _ hp, nonpair_mem_permLiftName_iff _ hp,
        nonpair_mem_permLiftName_iff _ hp]

/-- Glue an internal involution `σ_{α,β}` matching `S(α) ↔ S(β)` and fixing `Δ` from two
permutations `σα, σβ` mapping `S(α), S(β)` onto a common countable target `V₀ ⊆ ω`, extending a
bijection `ψΔ : Δ → V₀`, and producing identical lifted names on `vDot(α, l)` and `vDot(β, l)`. -/
private theorem exists_matchingInvolution_of_same_lift {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {A S Δ vDot V₀ ψΔ α β : ZFSet.{u}}
    (hSFunc : ZFSet.IsFunc A (M.powersetIn M.modelOmegaTwo.toZFSet) S)
    (hDeltaSys : ∀ α' ∈ A, ∀ β' ∈ A, α' ≠ β' →
      ZFSet.zfApp S α' ∩ ZFSet.zfApp S β' = Δ)
    (hvDotSupp : ∀ α' ∈ A, ∀ l ∈ Ordinal.omega0.toZFSet,
      HasSupport ({x : OmegaTwoIdx M | x.1 ∈ ZFSet.zfApp S α'} : Set (OmegaTwoIdx M))
        (ZFSet.zfApp vDot (ZFSet.pair α' l)))
    (hψΔFunc : ZFSet.IsFunc Δ V₀ ψΔ)
    (hαA : α ∈ A) (hβA : β ∈ A) (hαβ : α ≠ β)
    (σα σβ : ModelOmegaTwoPerm M)
    (hσαS : ∀ x : OmegaTwoIdx M, x.1 ∈ ZFSet.zfApp S α ↔ (σα.perm x).1 ∈ V₀)
    (hσαΔ : ∀ x : OmegaTwoIdx M, x.1 ∈ Δ → ZFSet.pair x.1 (σα.perm x).1 ∈ ψΔ)
    (hσβS : ∀ x : OmegaTwoIdx M, x.1 ∈ ZFSet.zfApp S β ↔ (σβ.perm x).1 ∈ V₀)
    (hσβΔ : ∀ x : OmegaTwoIdx M, x.1 ∈ Δ → ZFSet.pair x.1 (σβ.perm x).1 ∈ ψΔ)
    (hLiftEq : ∀ l ∈ Ordinal.omega0.toZFSet,
      permLiftName σα.perm (ZFSet.zfApp vDot (ZFSet.pair α l)) =
        permLiftName σβ.perm (ZFSet.zfApp vDot (ZFSet.pair β l))) :
    Nonempty (MatchingInvolution M (ZFSet.zfApp S α) (ZFSet.zfApp S β) Δ vDot α β) := by
  classical
  let hZF := hM.isZFModel
  let htr := hZF.isTransitiveClass
  let hrud := hZF.isRudimentaryClosed
  let hcomp := hZF.satisfiesComprehension
  have hω2M : M.modelOmegaTwo.toZFSet ∈ M :=
    (hZF.stInnrModelOrdSucc_spc hZF.modelOmegaOne_spec.2.1.1).2.1.1
  let τ : ModelOmegaTwoPerm M :=
    ModelOmegaTwoPerm.mul hZF hω2M (ModelOmegaTwoPerm.symm hZF hω2M σβ) σα
  let Sα := ZFSet.zfApp S α
  let Sβ := ZFSet.zfApp S β
  have hSαMem := isFunc_pair_zfApp_mem hSFunc hαA
  have hSβMem := isFunc_pair_zfApp_mem hSFunc hβA
  have hSαM : Sα ∈ M := (mem_powersetIn_iff.mp (ZFSet.pair_mem_prod.mp (hSFunc.1 hSαMem)).2).2
  have hSβM : Sβ ∈ M := (mem_powersetIn_iff.mp (ZFSet.pair_mem_prod.mp (hSFunc.1 hSβMem)).2).2
  have hInter : Sα ∩ Sβ = Δ := hDeltaSys α hαA β hβA hαβ
  have hτBij : ∀ x : OmegaTwoIdx M, x.1 ∈ Sα ↔ (τ.perm x).1 ∈ Sβ := by
    intro x
    have hmul : τ.perm = σβ.perm.symm * σα.perm := rfl
    rw [hmul, Equiv.Perm.mul_apply, hσαS x, hσβS (σβ.perm.symm (σα.perm x)), Equiv.apply_symm_apply]
  have hτFix : ∀ x : OmegaTwoIdx M, x.1 ∈ Sα ∧ x.1 ∈ Sβ → τ.perm x = x := by
    intro x ⟨hxα, hxβ⟩
    have hxΔ : x.1 ∈ Δ := hInter ▸ ZFSet.mem_inter.mpr ⟨hxα, hxβ⟩
    obtain ⟨w, _, hwU⟩ := hψΔFunc.2 x.1 hxΔ
    have hyEq : (σα.perm x).1 = (σβ.perm x).1 :=
      (hwU _ (hσαΔ x hxΔ)).trans (hwU _ (hσβΔ x hxΔ)).symm
    have hmul : τ.perm = σβ.perm.symm * σα.perm := rfl
    rw [hmul, Equiv.Perm.mul_apply]
    have hpermEq : σα.perm x = σβ.perm x := Subtype.ext hyEq
    rw [hpermEq, Equiv.symm_apply_apply]
  let πGlued := glueMatchingInvolution τ.perm {x : OmegaTwoIdx M | x.1 ∈ Sα}
    {x : OmegaTwoIdx M | x.1 ∈ Sβ} hτBij (fun x hx ↦ hτFix x hx)
  let gInv := (M.modelOmegaTwo.toZFSet.prod M.modelOmegaTwo.toZFSet).sep fun z ↦
    ∃ x y : M, x.1 ∈ M.modelOmegaTwo.toZFSet ∧ y.1 ∈ M.modelOmegaTwo.toZFSet ∧
      z = ZFSet.pair x.1 y.1 ∧
      ((x.1 ∈ Sα ∧ ZFSet.pair x.1 y.1 ∈ τ.graph) ∨
       (x.1 ∉ Sα ∧ x.1 ∈ Sβ ∧ ZFSet.pair y.1 x.1 ∈ τ.graph) ∨
       (x.1 ∉ Sα ∧ x.1 ∉ Sβ ∧ y.1 = x.1))
  have hgInvM : gInv ∈ M :=
    (StDef.congr (fun xs ↦ by simp only [Function.comp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Subtype.ext_iff]) <|
      StDef.ex <| StDef.ex <|
        (StDef.of_mem_const 1 ⟨_, hω2M⟩).and <|
        (StDef.of_mem_const 0 ⟨_, hω2M⟩).and <|
        ((isDef_isPair htr).relabel (![1, 0, 2] : Fin 3 → Fin 3)).and <|
        (((StDef.of_mem_const 1 ⟨Sα, hSαM⟩).and
            (stDef_pairMem_const htr ⟨τ.graph, τ.graph_mem⟩ 1 0)).or <|
          (((StDef.of_mem_const 1 ⟨Sα, hSαM⟩).not.and
            ((StDef.of_mem_const 1 ⟨Sβ, hSβM⟩).and
              (stDef_pairMem_const htr ⟨τ.graph, τ.graph_mem⟩ 0 1))).or <|
            ((StDef.of_mem_const 1 ⟨Sα, hSαM⟩).not.and
              ((StDef.of_mem_const 1 ⟨Sβ, hSβM⟩).not.and (StDef.of_eq 0 1)))))).sep_mem
      htr hcomp (hrud.prod_mem hω2M hω2M)
  have hgInvIff : ∀ x y : OmegaTwoIdx M,
      ZFSet.pair x.1 y.1 ∈ gInv ↔ πGlued x = y := by
    intro x y
    simp only [gInv, ZFSet.mem_sep, ZFSet.pair_mem_prod]
    dsimp only [πGlued]
    rw [glueMatchingInvolution_apply]
    constructor
    · rintro ⟨_, x', y', _, _, hpEq, hcases⟩
      obtain ⟨ex, ey⟩ := ZFSet.pair_injective hpEq
      rcases hcases with ⟨hxα, hgr⟩ | ⟨hxNα, hxβ, hgr⟩ | ⟨hxNα, hxNβ, hyx⟩
      · have hxα' : x ∈ {x : OmegaTwoIdx M | x.1 ∈ Sα} := show x.1 ∈ Sα from ex ▸ hxα
        rw [ite_eq_left hxα']
        exact (τ.mem_graph_iff x y).mp (ex ▸ ey ▸ hgr)
      · have hxNα' : x ∉ {x : OmegaTwoIdx M | x.1 ∈ Sα} :=
          fun h ↦ hxNα (show x'.1 ∈ Sα from ex.symm ▸ h)
        have hxβ' : x ∈ {x : OmegaTwoIdx M | x.1 ∈ Sβ} := show x.1 ∈ Sβ from ex ▸ hxβ
        rw [ite_eq_right hxNα', ite_eq_left hxβ']
        exact (Equiv.symm_apply_eq τ.perm).mpr ((τ.mem_graph_iff y x).mp (ex ▸ ey ▸ hgr)).symm
      · have hxNα' : x ∉ {x : OmegaTwoIdx M | x.1 ∈ Sα} :=
          fun h ↦ hxNα (show x'.1 ∈ Sα from ex.symm ▸ h)
        have hxNβ' : x ∉ {x : OmegaTwoIdx M | x.1 ∈ Sβ} :=
          fun h ↦ hxNβ (show x'.1 ∈ Sβ from ex.symm ▸ h)
        rw [ite_eq_right hxNα', ite_eq_right hxNβ']
        exact Subtype.ext (ex.trans (hyx.symm.trans ey.symm))
    · intro hEq
      refine ⟨⟨x.2, y.2⟩, ⟨x.1, htr.mem_of_mem hω2M x.2⟩, ⟨y.1, htr.mem_of_mem hω2M y.2⟩,
        x.2, y.2, rfl, ?_⟩
      by_cases hxα : x ∈ {x : OmegaTwoIdx M | x.1 ∈ Sα}
      · rw [ite_eq_left hxα] at hEq
        exact .inl ⟨hxα, (τ.mem_graph_iff x y).mpr hEq⟩
      · rw [ite_eq_right hxα] at hEq
        by_cases hxβ : x ∈ {x : OmegaTwoIdx M | x.1 ∈ Sβ}
        · rw [ite_eq_left hxβ] at hEq
          exact .inr (.inl ⟨hxα, hxβ,
            (τ.mem_graph_iff y x).mpr ((Equiv.symm_apply_eq τ.perm).mp hEq).symm⟩)
        · rw [ite_eq_right hxβ] at hEq
          exact .inr (.inr ⟨hxα, hxβ,
            congrArg (Subtype.val : OmegaTwoIdx M → ZFSet.{u}) hEq.symm⟩)
  have hgInvBij : ZFSet.IsZFBijection M.modelOmegaTwo.toZFSet M.modelOmegaTwo.toZFSet gInv := by
    refine ⟨⟨ZFSet.sep_subset, fun a ha ↦ ?_⟩, fun a₁ ha₁ a₂ ha₂ b h1 h2 ↦ ?_, fun b hb ↦ ?_⟩
    · refine ⟨(πGlued ⟨a, ha⟩).1, (hgInvIff ⟨a, ha⟩ (πGlued ⟨a, ha⟩)).mpr rfl, fun w hw ↦ ?_⟩
      have hwΩ2 := (ZFSet.pair_mem_prod.mp (ZFSet.sep_subset hw)).2
      exact congrArg Subtype.val ((hgInvIff ⟨a, ha⟩ ⟨w, hwΩ2⟩).mp hw).symm
    · have hbΩ2 := (ZFSet.pair_mem_prod.mp (ZFSet.sep_subset h1)).2
      have e1 := (hgInvIff ⟨a₁, ha₁⟩ ⟨b, hbΩ2⟩).mp h1
      have e2 := (hgInvIff ⟨a₂, ha₂⟩ ⟨b, hbΩ2⟩).mp h2
      exact congrArg Subtype.val (πGlued.injective (e1.trans e2.symm))
    · refine ⟨(πGlued.symm ⟨b, hb⟩).1, (πGlued.symm ⟨b, hb⟩).2,
        (hgInvIff (πGlued.symm ⟨b, hb⟩) ⟨b, hb⟩).mpr (πGlued.apply_symm_apply ⟨b, hb⟩)⟩
  let σInv : ModelOmegaTwoPerm M :=
    { perm := πGlued
      graph := gInv
      graph_mem := hgInvM
      isZFBijection := hgInvBij
      mem_graph_iff := hgInvIff }
  refine ⟨⟨σInv,
    fun x ↦ glueMatchingInvolution_involutive τ.perm {x : OmegaTwoIdx M | x.1 ∈ Sα}
      {x : OmegaTwoIdx M | x.1 ∈ Sβ} hτBij (fun x hx ↦ hτFix x hx) x,
    fun x ↦ glueMatchingInvolution_maps_supp τ.perm {x : OmegaTwoIdx M | x.1 ∈ Sα}
      {x : OmegaTwoIdx M | x.1 ∈ Sβ} hτBij (fun x hx ↦ hτFix x hx) x,
    fun x hxΔ ↦ by
      apply glueMatchingInvolution_fixes_root τ.perm {x : OmegaTwoIdx M | x.1 ∈ Sα}
        {x : OmegaTwoIdx M | x.1 ∈ Sβ} hτBij (fun x hx ↦ hτFix x hx)
      have hinter : x.1 ∈ Sα ∩ Sβ := hInter.symm ▸ hxΔ
      exact ZFSet.mem_inter.mp hinter,
    fun l hl ↦ ?_⟩⟩
  change permLiftName πGlued (ZFSet.zfApp vDot (ZFSet.pair α l)) =
    ZFSet.zfApp vDot (ZFSet.pair β l)
  rw [glueMatchingInvolution_lifts_names τ.perm {x : OmegaTwoIdx M | x.1 ∈ Sα}
    {x : OmegaTwoIdx M | x.1 ∈ Sβ} hτBij (fun x hx ↦ hτFix x hx) (hvDotSupp α hαA l hl)]
  have hmul : τ.perm = σβ.perm.symm * σα.perm := rfl
  rw [hmul, permLiftName_mul_of_hasSupport _ _ (hvDotSupp α hαA l hl),
    hLiftEq l hl, permLiftName_symm_left]

/-- **Lemma `\label{permutations13}` (Involution Family Lemma under $\mathsf{CH}$)**:
assume `M` is a transitive $\mathrm{ZFC}$-model class satisfying $\mathsf{CH}$
(`M.HasModelContinuumEq M.modelOmegaOne`). Given an $(\omega_2)^M$-sized $\Delta$-system
`S : A → P^M(ω₂^M)` of internally countable sets with root `Δ` and nice $\mathbb{P}$-names
`vDot(α, l)` supported in `S(α)`, there exists an $(\omega_2)^M$-sized subfamily `C ⊆ A` in `M`
together with internal involutions `σ_{α,β} ∈ ModelOmegaTwoPerm M` for distinct `α, β ∈ C` such
that `σ_{α,β}² = id`, `σ_{α,β}[S(α)] = S(β)`, `σ_{α,β} ↾ Δ = id_Δ`, and
`permLiftName σ_{α,β} (vDot(α, l)) = vDot(β, l)` for all `l ∈ ω`. -/
theorem exists_involution_family_of_ch {M : ZFClass.{u}} (hM : M.IsZFCModel)
    (hCH : M.HasModelContinuumEq M.modelOmegaOne)
    {A S Δ vDot : ZFSet.{u}} (hAM : A ∈ M)
    (hACard : M.HasModelEquinumerous A M.modelOmegaTwo.toZFSet)
    (hSM : S ∈ M) (hSFunc : ZFSet.IsFunc A (M.powersetIn M.modelOmegaTwo.toZFSet) S)
    (hSCnt : ∀ α ∈ A, M.IsModelCountable (ZFSet.zfApp S α))
    (hΔM : Δ ∈ M)
    (hDeltaSys : ∀ α ∈ A, ∀ β ∈ A, α ≠ β →
      ZFSet.zfApp S α ∩ ZFSet.zfApp S β = Δ)
    (hvDotM : vDot ∈ M)
    (hvDotFunc : ZFSet.IsFunc (A.prod Ordinal.omega0.toZFSet)
      (M.powersetIn ((checkNameOmegaSet.{u}).prod (cohenPSet M))) vDot)
    (hvDotNice : ∀ α ∈ A, ∀ l ∈ Ordinal.omega0.toZFSet,
      ZFSet.zfApp vDot (ZFSet.pair α l) ⊆
        (checkNameOmegaSet.{u}).prod (cohenPSet M))
    (hvDotSupp : ∀ α ∈ A, ∀ l ∈ Ordinal.omega0.toZFSet,
      HasSupport ({x : OmegaTwoIdx M | x.1 ∈ ZFSet.zfApp S α} : Set (OmegaTwoIdx M))
        (ZFSet.zfApp vDot (ZFSet.pair α l))) :
    ∃ C ∈ M, C ⊆ A ∧ M.HasModelEquinumerous C M.modelOmegaTwo.toZFSet ∧
      ∀ α ∈ C, ∀ β ∈ C, α ≠ β →
        Nonempty (MatchingInvolution M (ZFSet.zfApp S α) (ZFSet.zfApp S β) Δ vDot α β) := by
  classical
  let hZF := hM.isZFModel
  let htr := hZF.isTransitiveClass
  let hrud := hZF.isRudimentaryClosed
  let hcomp := hZF.satisfiesComprehension
  have hωM := hZF.stOmg0_toZFSet_mem
  have hωSpec := hZF.modelOmegaOne_spec
  have hω1Card : M.IsInnerModelCardinal M.modelOmegaOne := hωSpec.2.1
  have hω1M : M.modelOmegaOne.toZFSet ∈ M := hω1Card.1
  have hω2Spec := hZF.stInnrModelOrdSucc_spc hω1M
  have hω2Card : M.IsInnerModelCardinal M.modelOmegaTwo := hω2Spec.2.1
  have hω2M : M.modelOmegaTwo.toZFSet ∈ M := hω2Card.1
  have hω2Reg : M.IsInnerModelRegularCardinal M.modelOmegaTwo :=
    hM.stInnerModelRegCardinal_innerModelOrdSuccCard hωSpec.1.le hω1Card
  obtain ⟨hPM, _⟩ := cohenPSet_mem_and_cohenLeSet_mem hZF hω2M
  obtain ⟨A', hA'M, hA'SubA, hA'Card, V₀, ψΔ, σFam,
      hV₀Subω, hV₀M, hψΔM, hψΔFunc, hσFamM, hσFamF, hσFamPerm⟩ :=
    exists_uniform_family_perm_of_ch hM hAM hACard hSM hSFunc hSCnt hΔM hDeltaSys
  -- Count possible sequences `l ↦ permLiftName (σ̃_α) (vDot(α, l))` using `CH` (`2^ω = ω₁`).
  obtain ⟨hChkωM, fChk, hfChkM, hfChk⟩ := checkNameOmegaSet_mem_and_bij hZF
  let Chkω := checkNameOmegaSet.{u}
  let FinCondω := (cohenPSet M).sep fun q ↦ q.dom ⊆ Ordinal.omega0.toZFSet
  have hFinCondωM : FinCondω ∈ M :=
    (StDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      refine ⟨fun h a b hab ↦ h (ZFSet.mem_dom_iff.mpr ⟨b.1, hab⟩), fun h a ha ↦ ?_⟩
      obtain ⟨b, hab⟩ := ZFSet.mem_dom_iff.mp ha
      exact h ⟨a, pair_left_mem htr (htr.mem_of_mem (xs 0).2 hab)⟩
        ⟨b, pair_right_mem htr (htr.mem_of_mem (xs 0).2 hab)⟩ hab) <|
      StDef.all <| StDef.all <|
        (((isDef_pairMem htr).relabel (![1, 0, 2] : Fin 3 → Fin 3)).imp
          (StDef.of_mem_const 1 ⟨_, hωM⟩))).sep_mem
      htr hcomp hPM
  have hFinCondωSub :
      FinCondω ⊆ M.finPartialFuncsIn Ordinal.omega0.toZFSet Ordinal.omega0.toZFSet := by
    intro q hq
    obtain ⟨hqP, hqDom⟩ := ZFSet.mem_sep.mp hq
    obtain ⟨q₀, rfl⟩ := (mem_cohenPSet_iff hZF hω2M).mp hqP
    have hqM := htr.mem_of_mem hPM hqP
    have hqPF : ZFSet.IsPartialFunc q₀.toZFSet := by
      refine ⟨fun z hz ↦ ?_, fun a b₁ b₂ h1 h2 ↦ ?_⟩
      · obtain ⟨x, _, hp⟩ := (CohenCond.mem_toZFSet_iff (p := q₀)).mp hz
        exact ⟨x.1.1, boolToZF x.2, hp⟩
      · obtain ⟨x₁, hm1, hp1⟩ := (CohenCond.mem_toZFSet_iff (p := q₀)).mp h1
        obtain ⟨x₂, hm2, hp2⟩ := (CohenCond.mem_toZFSet_iff (p := q₀)).mp h2
        obtain ⟨ea1, eb1⟩ := ZFSet.pair_injective hp1
        obtain ⟨ea2, eb2⟩ := ZFSet.pair_injective hp2
        have ha12 : x₁.1 = x₂.1 := Subtype.ext (ea1.symm.trans ea2)
        have hb12 := q₀.singleVal _ hm1 _ hm2 ha12
        exact eb1.trans ((congrArg boolToZF hb12).trans eb2.symm)
    have hqDomFin : M.IsModelFinite q₀.toZFSet.dom := by
      apply hZF.isModelFinite_iff_card_lt_aleph0.mpr
      refine ⟨hZF.stDmMem hqM, ?_⟩
      apply Cardinal.lift_lt.{u, u + 1}.mp
      rw [← ZFSet.cardinalMk_coe_sort, Cardinal.lift_aleph0]
      have hsurj : Function.Surjective (fun x : q₀.dom ↦ (⟨x.1.1, by
          obtain ⟨b, hb⟩ := CohenCond.mem_dom_iff.mp x.2
          exact ZFSet.mem_dom_iff.mpr ⟨boolToZF b,
            (CohenCond.mem_toZFSet_iff (p := q₀)).mpr ⟨(x.1, b), hb, rfl⟩⟩⟩ : q₀.toZFSet.dom)) := by
        rintro ⟨a, ha⟩
        obtain ⟨y, hy⟩ := ZFSet.mem_dom_iff.mp ha
        obtain ⟨x, hm, hp⟩ := (CohenCond.mem_toZFSet_iff (p := q₀)).mp hy
        obtain ⟨ea, _⟩ := ZFSet.pair_injective hp
        exact ⟨⟨x.1, CohenCond.mem_dom_iff.mpr ⟨x.2, hm⟩⟩, Subtype.ext ea.symm⟩
      exact (Cardinal.mk_le_of_surjective hsurj).trans_lt
        (by rw [Cardinal.mk_fintype]; exact Cardinal.natCast_lt_aleph0)
    refine mem_finPartialFuncsIn_iff.mpr ⟨fun z hz ↦ ?_, hqM, hqPF, hqDomFin⟩
    obtain ⟨x, _, rfl⟩ := (CohenCond.mem_toZFSet_iff (p := q₀)).mp hz
    have haDom : x.1.1 ∈ q₀.toZFSet.dom := ZFSet.mem_dom_iff.mpr ⟨boolToZF x.2, hz⟩
    have hbω : boolToZF x.2 ∈ Ordinal.omega0.toZFSet := by
      cases hxb : x.2
      · rw [boolToZF_false]
        exact Ordinal.toZFSet_zero ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr Ordinal.omega0_pos
      · rw [boolToZF_true]
        have h1 : ({∅} : ZFSet.{u}) = ((1 : ℕ) : Ordinal.{u}).toZFSet := by
          rw [Nat.cast_one, show (1 : Ordinal.{u}) = 0 + 1 from (zero_add 1).symm,
            Ordinal.toZFSet_add_one, Ordinal.toZFSet_zero]
          rfl
        rw [h1]
        exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 1)
    exact ZFSet.pair_mem_prod.mpr ⟨hqDom haDom, hbω⟩
  have hω0Card : M.IsInnerModelCardinal Ordinal.omega0 :=
    Cardinal.ord_aleph0 ▸ isInnerModelCardinal_ord Cardinal.aleph0
      (Cardinal.ord_aleph0.symm ▸ hωM)
  obtain ⟨eFinAll, heFinAllM, heFinAllInj⟩ := hZF.finPartialFuncsIn_inj le_rfl hω0Card
  let eFinCond := ZFSet.funcRestrict eFinAll FinCondω
  have heFinCondM : eFinCond ∈ M := hZF.funcRestrict_mem heFinAllM hFinCondωM
  have heFinCondInj : ZFSet.IsZFInjection FinCondω Ordinal.omega0.toZFSet eFinCond :=
    heFinAllInj.restrict hFinCondωSub
  let fChkInv := ZFSet.funcInv Chkω Ordinal.omega0.toZFSet fChk
  have hfChkInvM : fChkInv ∈ M := hZF.funcInv_mem hωM hChkωM hfChkM
  have hfChkInv : ZFSet.IsZFBijection Chkω Ordinal.omega0.toZFSet fChkInv := by
    dsimp only [Chkω, fChkInv]
    exact ZFSet.isZFBijection_funcInv hfChk
  obtain ⟨πω, hπωM, hπω⟩ := hZF.stExst_isZFInjection_prod_self le_rfl hω0Card
  let Base := Chkω.prod FinCondω
  have hBaseM : Base ∈ M := hrud.prod_mem hChkωM hFinCondωM
  let pairBase := (Base.prod (Ordinal.omega0.toZFSet.prod Ordinal.omega0.toZFSet)).sep fun z ↦
    ∃ c q a b : M, ZFSet.pair c.1 a.1 ∈ fChkInv ∧ ZFSet.pair q.1 b.1 ∈ eFinCond ∧
      z = ZFSet.pair (ZFSet.pair c.1 q.1) (ZFSet.pair a.1 b.1)
  have hpairBaseM : pairBase ∈ M := by
    have hp4 : M.StDef 5 (fun xs ↦ (xs 4).1 = ZFSet.pair (ZFSet.pair (xs 0).1 (xs 1).1)
        (ZFSet.pair (xs 2).1 (xs 3).1)) :=
      StDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        exact ⟨fun e ↦ ⟨⟨_, hrud.pair_mem (xs 0).2 (xs 1).2⟩,
          ⟨_, hrud.pair_mem (xs 2).2 (xs 3).2⟩, rfl, rfl, e⟩,
          fun ⟨_, _, e1, e2, e⟩ ↦ e1 ▸ e2 ▸ e⟩) <|
      StDef.ex (StDef.ex (((isDef_isPair htr).relabel (![2, 3, 1] : Fin 3 → Fin 7)).and <|
        ((isDef_isPair htr).relabel (![4, 5, 0] : Fin 3 → Fin 7)).and
        ((isDef_isPair htr).relabel (![1, 0, 6] : Fin 3 → Fin 7))))
    exact (StDef.congr (fun xs ↦ by simp only [Function.comp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]) <|
      StDef.ex (StDef.ex (StDef.ex (StDef.ex <|
        (stDef_pairMem_const htr ⟨fChkInv, hfChkInvM⟩ 3 1).and <|
        (stDef_pairMem_const htr ⟨eFinCond, heFinCondM⟩ 2 0).and <|
        (hp4.relabel (![3, 2, 1, 0, 4] : Fin 5 → Fin 5)))))).sep_mem
      htr hcomp (hrud.prod_mem hBaseM (hrud.prod_mem hωM hωM))
  have hpairBaseInj : ZFSet.IsZFInjection Base
      (Ordinal.omega0.toZFSet.prod Ordinal.omega0.toZFSet) pairBase := by
    refine ⟨⟨ZFSet.sep_subset, fun p hp ↦ ?_⟩, fun p₁ hp₁ p₂ hp₂ w h1 h2 ↦ ?_⟩
    · obtain ⟨c, hc, q, hq, rfl⟩ := ZFSet.mem_prod.mp hp
      obtain ⟨a, hca, haU⟩ := hfChkInv.1.2 c hc
      obtain ⟨b, hqb, hbU⟩ := heFinCondInj.1.2 q hq
      have haω := (ZFSet.pair_mem_prod.mp (hfChkInv.1.1 hca)).2
      have hbω := (ZFSet.pair_mem_prod.mp (heFinCondInj.1.1 hqb)).2
      refine ⟨ZFSet.pair a b, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr
          ⟨hp, ZFSet.pair_mem_prod.mpr ⟨haω, hbω⟩⟩,
        ⟨c, htr.mem_of_mem hChkωM hc⟩, ⟨q, htr.mem_of_mem hFinCondωM hq⟩,
        ⟨a, htr.mem_of_mem hωM haω⟩, ⟨b, htr.mem_of_mem hωM hbω⟩, hca, hqb, rfl⟩, fun w hw ↦ ?_⟩
      obtain ⟨_, c', q', a', b', hca', hqb', hpEq⟩ := ZFSet.mem_sep.mp hw
      obtain ⟨ep, ew⟩ := ZFSet.pair_injective hpEq
      obtain ⟨ec, eq⟩ := ZFSet.pair_injective ep
      rw [ew, haU a'.1 (ec ▸ hca'), hbU b'.1 (eq ▸ hqb')]
    · obtain ⟨_, c₁, q₁, a₁, b₁, hca₁, hqb₁, hp1⟩ := ZFSet.mem_sep.mp h1
      obtain ⟨_, c₂, q₂, a₂, b₂, hca₂, hqb₂, hp2⟩ := ZFSet.mem_sep.mp h2
      obtain ⟨ep1, ew1⟩ := ZFSet.pair_injective hp1
      obtain ⟨ep2, ew2⟩ := ZFSet.pair_injective hp2
      obtain ⟨ea, eb⟩ := ZFSet.pair_injective (ew1.symm.trans ew2)
      have ec := hfChkInv.2.1 c₁.1 (ZFSet.pair_mem_prod.mp (hfChkInv.1.1 hca₁)).1
        c₂.1 (ZFSet.pair_mem_prod.mp (hfChkInv.1.1 hca₂)).1 a₁.1 hca₁ (ea ▸ hca₂)
      have eq := heFinCondInj.2 q₁.1 (ZFSet.pair_mem_prod.mp (heFinCondInj.1.1 hqb₁)).1
        q₂.1 (ZFSet.pair_mem_prod.mp (heFinCondInj.1.1 hqb₂)).1 b₁.1 hqb₁ (eb ▸ hqb₂)
      rw [ep1, ep2, ec, eq]
  let eBase := ZFSet.funcComp Base Ordinal.omega0.toZFSet pairBase πω
  have heBaseM : eBase ∈ M :=
    hZF.funcComp_mem hBaseM (hrud.prod_mem hωM hωM) hωM hpairBaseM hπωM hpairBaseInj.1.1
  have heBaseInj : ZFSet.IsZFInjection Base Ordinal.omega0.toZFSet eBase :=
    ZFSet.isZFInjection_funcComp hpairBaseInj hπω
  -- Unpack `CH`: `P^M(ω)` is equinumerous in `M` with `M.modelOmegaOne.toZFSet`.
  obtain ⟨_, Pω, hPωM, hPωIff, _, _, bCH, hbCHM, hbCH⟩ := hCH
  let bCHInv := ZFSet.funcInv M.modelOmegaOne.toZFSet Pω bCH
  have hbCHInvM : bCHInv ∈ M := hZF.funcInv_mem hPωM hω1M hbCHM
  have hbCHInv : ZFSet.IsZFBijection M.modelOmegaOne.toZFSet Pω bCHInv := by
    dsimp only [bCHInv]
    exact ZFSet.isZFBijection_funcInv hbCH
  let PBase := M.powersetIn Base
  have hPBaseM : PBase ∈ M := hZF.powersetIn_mem hBaseM
  -- Inject `PBase ↪ Pω` via `X ↦ eBase '' X`.
  let imgBase := (PBase.prod Pω).sep fun q ↦ ∃ X Y : M,
    X.1 ∈ PBase ∧ Y.1 ∈ Pω ∧ q = ZFSet.pair X.1 Y.1 ∧
    ∀ n : M, n.1 ∈ Y.1 ↔ ∃ z : M, z.1 ∈ X.1 ∧ ZFSet.pair z.1 n.1 ∈ eBase
  have himgBaseM : imgBase ∈ M :=
    (StDef.congr (fun xs ↦ by simp only [Function.comp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]) <|
      StDef.ex <| StDef.ex <|
        (StDef.of_mem_const 1 ⟨PBase, hPBaseM⟩).and <|
        (StDef.of_mem_const 0 ⟨Pω, hPωM⟩).and <|
        ((isDef_isPair htr).relabel (![1, 0, 2] : Fin 3 → Fin 3)).and <|
        StDef.all ((StDef.of_mem 0 1).iff (StDef.ex ((StDef.of_mem 0 3).and
          (stDef_pairMem_const htr ⟨eBase, heBaseM⟩ 0 1))))).sep_mem
      htr hcomp (hrud.prod_mem hPBaseM hPωM)
  have himgBaseInj : ZFSet.IsZFInjection PBase Pω imgBase := by
    refine ⟨⟨ZFSet.sep_subset, fun X hX ↦ ?_⟩, fun X₁ hX₁ X₂ hX₂ Y h1 h2 ↦ ?_⟩
    · obtain ⟨hXSub, hXM⟩ := mem_powersetIn_iff.mp hX
      let Y := Ordinal.omega0.toZFSet.sep fun n ↦ ∃ z : M, z.1 ∈ X ∧ ZFSet.pair z.1 n ∈ eBase
      have hYM : Y ∈ M := (StDef.ex ((StDef.of_mem_const 0 ⟨X, hXM⟩).and
        (stDef_pairMem_const htr ⟨eBase, heBaseM⟩ 0 1))).sep_mem htr hcomp hωM
      have hYPω : Y ∈ Pω := (hPωIff Y).mpr ⟨hYM, ZFSet.sep_subset⟩
      have hch : ∀ n : M, n.1 ∈ Y ↔ ∃ z : M, z.1 ∈ X ∧ ZFSet.pair z.1 n ∈ eBase := fun n ↦ by
        simp only [Y, ZFSet.mem_sep]
        exact ⟨And.right, fun ⟨z, hzX, hzn⟩ ↦
          ⟨(ZFSet.pair_mem_prod.mp (heBaseInj.1.1 hzn)).2, z, hzX, hzn⟩⟩
      refine ⟨Y, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hX, hYPω⟩,
          ⟨X, hXM⟩, ⟨Y, hYM⟩, hX, hYPω, rfl, hch⟩, fun Y' hY' ↦ ?_⟩
      obtain ⟨_, _, Y'', _, _, hpEq, hch'⟩ := ZFSet.mem_sep.mp hY'
      obtain ⟨eX, eY⟩ := ZFSet.pair_injective hpEq
      rw [eY]
      apply ZFSet.ext; intro n
      refine ⟨fun hn ↦ (hch ⟨n, htr.mem_of_mem Y''.2 hn⟩).mpr
          (eX ▸ (hch' ⟨n, htr.mem_of_mem Y''.2 hn⟩).mp hn),
        fun hn ↦ (hch' ⟨n, htr.mem_of_mem hYM hn⟩).mpr
          (eX.symm ▸ (hch ⟨n, htr.mem_of_mem hYM hn⟩).mp hn)⟩
    · obtain ⟨_, X₁', Y₁, hX₁', _, hp1, hch1⟩ := ZFSet.mem_sep.mp h1
      obtain ⟨_, X₂', Y₂, hX₂', _, hp2, hch2⟩ := ZFSet.mem_sep.mp h2
      obtain ⟨eX1, eY1⟩ := ZFSet.pair_injective hp1
      obtain ⟨eX2, eY2⟩ := ZFSet.pair_injective hp2
      have hX₁Sub := (mem_powersetIn_iff.mp hX₁').1
      have hX₂Sub := (mem_powersetIn_iff.mp hX₂').1
      rw [eX1, eX2]
      apply ZFSet.ext; intro z
      refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
      · obtain ⟨n, hzn, _⟩ := heBaseInj.1.2 z (hX₁Sub hz)
        have hnM := pair_right_mem htr (htr.mem_of_mem heBaseM hzn)
        have hnY1 : n ∈ Y₁.1 := (hch1 ⟨n, hnM⟩).mpr ⟨⟨z, htr.mem_of_mem X₁'.2 hz⟩, hz, hzn⟩
        obtain ⟨z₂, hz₂, hz₂n⟩ := (hch2 ⟨n, hnM⟩).mp (eY1.symm.trans eY2 ▸ hnY1)
        exact (heBaseInj.2 z (hX₁Sub hz) z₂.1 (hX₂Sub hz₂) n hzn hz₂n) ▸ hz₂
      · obtain ⟨n, hzn, _⟩ := heBaseInj.1.2 z (hX₂Sub hz)
        have hnM := pair_right_mem htr (htr.mem_of_mem heBaseM hzn)
        have hnY2 : n ∈ Y₂.1 := (hch2 ⟨n, hnM⟩).mpr ⟨⟨z, htr.mem_of_mem X₂'.2 hz⟩, hz, hzn⟩
        obtain ⟨z₁, hz₁, hz₁n⟩ := (hch1 ⟨n, hnM⟩).mp (eY2.symm.trans eY1 ▸ hnY2)
        exact (heBaseInj.2 z (hX₂Sub hz) z₁.1 (hX₁Sub hz₁) n hzn hz₁n) ▸ hz₁
  let ePBase := ZFSet.funcComp PBase M.modelOmegaOne.toZFSet imgBase bCH
  have hePBaseM : ePBase ∈ M := hZF.funcComp_mem hPBaseM hPωM hω1M himgBaseM hbCHM himgBaseInj.1.1
  have hePBaseInj : ZFSet.IsZFInjection PBase M.modelOmegaOne.toZFSet ePBase :=
    ZFSet.isZFInjection_funcComp himgBaseInj hbCH.isZFInjection
  -- Inject `SeqSpace = (PBase^ω)^M` into `ω₁^M` via `seq ↦ bCH(πω '' {⟨l, m⟩ : m ∈ ...})`.
  let SeqSpace := M.funcSpaceIn Ordinal.omega0.toZFSet PBase
  have hSeqSpaceM : SeqSpace ∈ M := hZF.funcSpaceIn_mem hωM hPBaseM
  let seqToPω := (SeqSpace.prod Pω).sep fun q ↦ ∃ f Y : M,
    f.1 ∈ SeqSpace ∧ Y.1 ∈ Pω ∧ q = ZFSet.pair f.1 Y.1 ∧
    ∀ k : M, k.1 ∈ Y.1 ↔ ∃ l m X ξ S : M,
      l.1 ∈ Ordinal.omega0.toZFSet ∧ m.1 ∈ Ordinal.omega0.toZFSet ∧
      ZFSet.pair l.1 X.1 ∈ f.1 ∧ ZFSet.pair X.1 ξ.1 ∈ ePBase ∧
      ZFSet.pair ξ.1 S.1 ∈ bCHInv ∧ m.1 ∈ S.1 ∧
      ZFSet.pair (ZFSet.pair l.1 m.1) k.1 ∈ πω
  have hseqToPωM : seqToPω ∈ M := by
    have hp3 : M.StDef 3 (fun xs ↦ ZFSet.pair (ZFSet.pair (xs 0).1 (xs 1).1) (xs 2).1 ∈ πω) :=
      StDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        exact ⟨fun h ↦ ⟨⟨_, hrud.pair_mem (xs 0).2 (xs 1).2⟩, rfl, h⟩,
          fun ⟨_, e, h⟩ ↦ e ▸ h⟩) <|
      StDef.ex (((isDef_isPair htr).relabel (![1, 2, 0] : Fin 3 → Fin 4)).and
        (stDef_pairMem_const htr ⟨πω, hπωM⟩ 0 3))
    exact (StDef.congr (fun xs ↦ by simp only [Function.comp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]) <|
      StDef.ex <| StDef.ex <|
        (StDef.of_mem_const 1 ⟨SeqSpace, hSeqSpaceM⟩).and <|
        (StDef.of_mem_const 0 ⟨Pω, hPωM⟩).and <|
        ((isDef_isPair htr).relabel (![1, 0, 2] : Fin 3 → Fin 3)).and <|
        StDef.all ((StDef.of_mem 0 1).iff <|
          StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <|
            (StDef.of_mem_const 4 ⟨_, hωM⟩).and <|
            (StDef.of_mem_const 3 ⟨_, hωM⟩).and <|
            ((isDef_pairMem htr).relabel (![4, 2, 7] : Fin 3 → Fin 9)).and <|
            (stDef_pairMem_const htr ⟨ePBase, hePBaseM⟩ 2 1).and <|
            (stDef_pairMem_const htr ⟨bCHInv, hbCHInvM⟩ 1 0).and <|
            (StDef.of_mem 3 0).and <|
            (hp3.relabel (![4, 3, 5] : Fin 3 → Fin 9)))).sep_mem
      htr hcomp (hrud.prod_mem hSeqSpaceM hPωM)
  have hseqToPωInj : ZFSet.IsZFInjection SeqSpace Pω seqToPω := by
    refine ⟨⟨ZFSet.sep_subset, fun f hf ↦ ?_⟩, fun f₁ hf₁ f₂ hf₂ Y h1 h2 ↦ ?_⟩
    · have hfM := htr.mem_of_mem hSeqSpaceM hf
      let Y := Ordinal.omega0.toZFSet.sep fun k ↦ ∃ l m X ξ S : M,
        l.1 ∈ Ordinal.omega0.toZFSet ∧ m.1 ∈ Ordinal.omega0.toZFSet ∧
        ZFSet.pair l.1 X.1 ∈ f ∧ ZFSet.pair X.1 ξ.1 ∈ ePBase ∧
        ZFSet.pair ξ.1 S.1 ∈ bCHInv ∧ m.1 ∈ S.1 ∧
        ZFSet.pair (ZFSet.pair l.1 m.1) k ∈ πω
      have hYM : Y ∈ M := by
        have hp3 : M.StDef 3 (fun xs ↦ ZFSet.pair (ZFSet.pair (xs 0).1 (xs 1).1) (xs 2).1 ∈ πω) :=
          StDef.congr (fun xs ↦ by
            simp only [Function.comp_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val]
            exact ⟨fun h ↦ ⟨⟨_, hrud.pair_mem (xs 0).2 (xs 1).2⟩, rfl, h⟩,
              fun ⟨_, e, h⟩ ↦ e ▸ h⟩) <|
          StDef.ex (((isDef_isPair htr).relabel (![1, 2, 0] : Fin 3 → Fin 4)).and
            (stDef_pairMem_const htr ⟨πω, hπωM⟩ 0 3))
        exact (StDef.congr (fun xs ↦ by simp only [Function.comp_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val]) <|
          StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <|
            (StDef.of_mem_const 4 ⟨_, hωM⟩).and <|
            (StDef.of_mem_const 3 ⟨_, hωM⟩).and <|
            (stDef_pairMem_const htr ⟨f, hfM⟩ 4 2).and <|
            (stDef_pairMem_const htr ⟨ePBase, hePBaseM⟩ 2 1).and <|
            (stDef_pairMem_const htr ⟨bCHInv, hbCHInvM⟩ 1 0).and <|
            (StDef.of_mem 3 0).and <|
            (hp3.relabel (![4, 3, 5] : Fin 3 → Fin 6))).sep_mem htr hcomp hωM
      have hYPω : Y ∈ Pω := (hPωIff Y).mpr ⟨hYM, ZFSet.sep_subset⟩
      have hch : ∀ k : M, k.1 ∈ Y ↔ ∃ l m X ξ S : M,
          l.1 ∈ Ordinal.omega0.toZFSet ∧ m.1 ∈ Ordinal.omega0.toZFSet ∧
          ZFSet.pair l.1 X.1 ∈ f ∧ ZFSet.pair X.1 ξ.1 ∈ ePBase ∧
          ZFSet.pair ξ.1 S.1 ∈ bCHInv ∧ m.1 ∈ S.1 ∧
          ZFSet.pair (ZFSet.pair l.1 m.1) k.1 ∈ πω := fun k ↦ by
        simp only [Y, ZFSet.mem_sep]
        exact ⟨And.right, fun h ↦ by
          obtain ⟨l, m, X, ξ, S, hl, hm, h1, h2, h3, h4, hlk⟩ := h
          exact ⟨(ZFSet.pair_mem_prod.mp (hπω.1.1 hlk)).2,
            l, m, X, ξ, S, hl, hm, h1, h2, h3, h4, hlk⟩⟩
      refine ⟨Y, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hf, hYPω⟩,
          ⟨f, hfM⟩, ⟨Y, hYM⟩, hf, hYPω, rfl, hch⟩, fun Y' hY' ↦ ?_⟩
      obtain ⟨_, _, Y'', _, _, hpEq, hch'⟩ := ZFSet.mem_sep.mp hY'
      obtain ⟨ef, eY⟩ := ZFSet.pair_injective hpEq
      rw [eY]
      apply ZFSet.ext; intro k
      refine ⟨fun hk ↦ (hch ⟨k, htr.mem_of_mem Y''.2 hk⟩).mpr
          (ef ▸ (hch' ⟨k, htr.mem_of_mem Y''.2 hk⟩).mp hk),
        fun hk ↦ (hch' ⟨k, htr.mem_of_mem hYM hk⟩).mpr
          (ef.symm ▸ (hch ⟨k, htr.mem_of_mem hYM hk⟩).mp hk)⟩
    · obtain ⟨_, f₁', Y₁, hf₁', _, hp1, hch1⟩ := ZFSet.mem_sep.mp h1
      obtain ⟨_, f₂', Y₂, hf₂', _, hp2, hch2⟩ := ZFSet.mem_sep.mp h2
      obtain ⟨ef1, eY1⟩ := ZFSet.pair_injective hp1
      obtain ⟨ef2, eY2⟩ := ZFSet.pair_injective hp2
      have hf₁F := (mem_funcSpaceIn_iff.mp hf₁').2
      have hf₂F := (mem_funcSpaceIn_iff.mp hf₂').2
      rw [ef1, ef2]
      apply ZFSet.ext; intro z
      suffices hall : ∀ l ∈ Ordinal.omega0.toZFSet, ∀ X,
          ZFSet.pair l X ∈ f₁'.1 ↔ ZFSet.pair l X ∈ f₂'.1 by
        constructor
        · intro hz
          obtain ⟨l, hl, X, _, rfl⟩ := ZFSet.mem_prod.mp (hf₁F.1 hz)
          exact (hall l hl X).mp hz
        · intro hz
          obtain ⟨l, hl, X, _, rfl⟩ := ZFSet.mem_prod.mp (hf₂F.1 hz)
          exact (hall l hl X).mpr hz
      intro l hl X
      suffices hval : ∀ X₁ X₂, ZFSet.pair l X₁ ∈ f₁'.1 → ZFSet.pair l X₂ ∈ f₂'.1 → X₁ = X₂ by
        constructor
        · intro h1l
          obtain ⟨X₂, h2l, _⟩ := hf₂F.2 l hl
          exact hval X X₂ h1l h2l ▸ h2l
        · intro h2l
          obtain ⟨X₁, h1l, _⟩ := hf₁F.2 l hl
          exact hval X₁ X h1l h2l ▸ h1l
      intro X₁ X₂ h1l h2l
      have hX₁P := (ZFSet.pair_mem_prod.mp (hf₁F.1 h1l)).2
      have hX₂P := (ZFSet.pair_mem_prod.mp (hf₂F.1 h2l)).2
      obtain ⟨ξ₁, hX₁ξ₁, _⟩ := hePBaseInj.1.2 X₁ hX₁P
      obtain ⟨ξ₂, hX₂ξ₂, _⟩ := hePBaseInj.1.2 X₂ hX₂P
      have hξ₁ω1 := (ZFSet.pair_mem_prod.mp (hePBaseInj.1.1 hX₁ξ₁)).2
      have hξ₂ω1 := (ZFSet.pair_mem_prod.mp (hePBaseInj.1.1 hX₂ξ₂)).2
      obtain ⟨S₁, hξ₁S₁, _⟩ := hbCHInv.1.2 ξ₁ hξ₁ω1
      obtain ⟨S₂, hξ₂S₂, _⟩ := hbCHInv.1.2 ξ₂ hξ₂ω1
      have hS₁P := (ZFSet.pair_mem_prod.mp (hbCHInv.1.1 hξ₁S₁)).2
      have hS₂P := (ZFSet.pair_mem_prod.mp (hbCHInv.1.1 hξ₂S₂)).2
      have hS₁Sub := ((hPωIff S₁).mp hS₁P).2
      have hS₂Sub := ((hPωIff S₂).mp hS₂P).2
      have hSEq : S₁ = S₂ := by
        apply ZFSet.ext; intro m
        refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
        · have hmω := hS₁Sub hm
          obtain ⟨k, hlmk, _⟩ := hπω.1.2 (ZFSet.pair l m) (ZFSet.pair_mem_prod.mpr ⟨hl, hmω⟩)
          have hkω := (ZFSet.pair_mem_prod.mp (hπω.1.1 hlmk)).2
          have hkY1 : k ∈ Y₁.1 := (hch1 ⟨k, htr.mem_of_mem hωM hkω⟩).mpr
            ⟨⟨l, htr.mem_of_mem hωM hl⟩, ⟨m, htr.mem_of_mem hωM hmω⟩,
             ⟨X₁, htr.mem_of_mem hPBaseM hX₁P⟩, ⟨ξ₁, htr.mem_of_mem hω1M hξ₁ω1⟩,
             ⟨S₁, htr.mem_of_mem hPωM hS₁P⟩, hl, hmω, h1l, hX₁ξ₁, hξ₁S₁, hm, hlmk⟩
          obtain ⟨l', m', X₂', ξ₂', S₂', hl', hm', h2l', hX₂'ξ₂', hξ₂'S₂', hmS₂', hlmk'⟩ :=
            (hch2 ⟨k, htr.mem_of_mem hωM hkω⟩).mp (eY1.symm.trans eY2 ▸ hkY1)
          have hp := hπω.2 _ (ZFSet.pair_mem_prod.mpr ⟨hl, hmω⟩)
            _ (ZFSet.pair_mem_prod.mpr ⟨hl', hm'⟩) k hlmk hlmk'
          obtain ⟨el, em⟩ := ZFSet.pair_injective hp
          obtain ⟨wX, _, hwXU⟩ := hf₂F.2 l hl
          have eX2 : X₂'.1 = X₂ := (hwXU _ (el ▸ h2l')).trans (hwXU _ h2l).symm
          obtain ⟨wξ, _, hwξU⟩ := hePBaseInj.1.2 X₂ hX₂P
          have eξ2 : ξ₂'.1 = ξ₂ := (hwξU _ (eX2 ▸ hX₂'ξ₂')).trans (hwξU _ hX₂ξ₂).symm
          obtain ⟨wS, _, hwSU⟩ := hbCHInv.1.2 ξ₂ hξ₂ω1
          have eS2 : S₂'.1 = S₂ := (hwSU _ (eξ2 ▸ hξ₂'S₂')).trans (hwSU _ hξ₂S₂).symm
          exact em ▸ eS2 ▸ hmS₂'
        · have hmω := hS₂Sub hm
          obtain ⟨k, hlmk, _⟩ := hπω.1.2 (ZFSet.pair l m) (ZFSet.pair_mem_prod.mpr ⟨hl, hmω⟩)
          have hkω := (ZFSet.pair_mem_prod.mp (hπω.1.1 hlmk)).2
          have hkY2 : k ∈ Y₂.1 := (hch2 ⟨k, htr.mem_of_mem hωM hkω⟩).mpr
            ⟨⟨l, htr.mem_of_mem hωM hl⟩, ⟨m, htr.mem_of_mem hωM hmω⟩,
             ⟨X₂, htr.mem_of_mem hPBaseM hX₂P⟩, ⟨ξ₂, htr.mem_of_mem hω1M hξ₂ω1⟩,
             ⟨S₂, htr.mem_of_mem hPωM hS₂P⟩, hl, hmω, h2l, hX₂ξ₂, hξ₂S₂, hm, hlmk⟩
          obtain ⟨l', m', X₁', ξ₁', S₁', hl', hm', h1l', hX₁'ξ₁', hξ₁'S₁', hmS₁', hlmk'⟩ :=
            (hch1 ⟨k, htr.mem_of_mem hωM hkω⟩).mp (eY2.symm.trans eY1 ▸ hkY2)
          have hp := hπω.2 _ (ZFSet.pair_mem_prod.mpr ⟨hl, hmω⟩)
            _ (ZFSet.pair_mem_prod.mpr ⟨hl', hm'⟩) k hlmk hlmk'
          obtain ⟨el, em⟩ := ZFSet.pair_injective hp
          obtain ⟨wX, _, hwXU⟩ := hf₁F.2 l hl
          have eX1 : X₁'.1 = X₁ := (hwXU _ (el ▸ h1l')).trans (hwXU _ h1l).symm
          obtain ⟨wξ, _, hwξU⟩ := hePBaseInj.1.2 X₁ hX₁P
          have eξ1 : ξ₁'.1 = ξ₁ := (hwξU _ (eX1 ▸ hX₁'ξ₁')).trans (hwξU _ hX₁ξ₁).symm
          obtain ⟨wS, _, hwSU⟩ := hbCHInv.1.2 ξ₁ hξ₁ω1
          have eS1 : S₁'.1 = S₁ := (hwSU _ (eξ1 ▸ hξ₁'S₁')).trans (hwSU _ hξ₁S₁).symm
          exact em ▸ eS1 ▸ hmS₁'
      have hξEq : ξ₁ = ξ₂ := hbCHInv.2.1 ξ₁ hξ₁ω1 ξ₂ hξ₂ω1 S₁ hξ₁S₁ (hSEq ▸ hξ₂S₂)
      exact hePBaseInj.2 X₁ hX₁P X₂ hX₂P ξ₁ hX₁ξ₁ (hξEq ▸ hX₂ξ₂)
  let encSeq := ZFSet.funcComp SeqSpace M.modelOmegaOne.toZFSet seqToPω bCH
  have hencSeqM : encSeq ∈ M :=
    hZF.funcComp_mem hSeqSpaceM hPωM hω1M hseqToPωM hbCHM hseqToPωInj.1.1
  have hencSeqInj : ZFSet.IsZFInjection SeqSpace M.modelOmegaOne.toZFSet encSeq :=
    ZFSet.isZFInjection_funcComp hseqToPωInj hbCH.isZFInjection
  -- Construct `liftFn : A' → SeqSpace` in `M` mapping `α ↦ (l ↦ permLiftName σ̃_α (vDot(α, l)))`.
  let Rlift := (A'.prod SeqSpace).sep fun q ↦ ∃ α seq g : M,
    α.1 ∈ A' ∧ seq.1 ∈ SeqSpace ∧ ZFSet.pair α.1 g.1 ∈ σFam ∧ q = ZFSet.pair α.1 seq.1 ∧
    ∀ l X : M, l.1 ∈ Ordinal.omega0.toZFSet → ZFSet.pair l.1 X.1 ∈ seq.1 →
      ∀ c r : M, c.1 ∈ Chkω → r.1 ∈ FinCondω →
        (ZFSet.pair c.1 r.1 ∈ X.1 ↔ ∃ v p : M,
          ZFSet.pair (ZFSet.pair α.1 l.1) v.1 ∈ vDot ∧
          ZFSet.pair c.1 p.1 ∈ v.1 ∧
          ∀ β b : M, ZFSet.pair β.1 b.1 ∈ r.1 ↔
            ∃ a : M, ZFSet.pair a.1 β.1 ∈ g.1 ∧ ZFSet.pair a.1 b.1 ∈ p.1)
  have hRliftM : Rlift ∈ M := by
    have hpPair : M.StDef 3 (fun xs ↦ ZFSet.pair (ZFSet.pair (xs 0).1 (xs 1).1) (xs 2).1 ∈ vDot) :=
      StDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        exact ⟨fun h ↦ ⟨⟨_, hrud.pair_mem (xs 0).2 (xs 1).2⟩, rfl, h⟩,
          fun ⟨_, e, h⟩ ↦ e ▸ h⟩) <|
      StDef.ex (((isDef_isPair htr).relabel (![1, 2, 0] : Fin 3 → Fin 4)).and
        (stDef_pairMem_const htr ⟨vDot, hvDotM⟩ 0 3))
    exact (StDef.congr (fun xs ↦ by simp only [Function.comp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]) <|
      StDef.ex <| StDef.ex <| StDef.ex <|
        (StDef.of_mem_const 2 ⟨A', hA'M⟩).and <|
        (StDef.of_mem_const 1 ⟨SeqSpace, hSeqSpaceM⟩).and <|
        (stDef_pairMem_const htr ⟨σFam, hσFamM⟩ 2 0).and <|
        ((isDef_isPair htr).relabel (![2, 1, 3] : Fin 3 → Fin 4)).and <|
        StDef.all <| StDef.all <|
          (StDef.of_mem_const 1 ⟨_, hωM⟩).imp <|
          ((isDef_pairMem htr).relabel (![1, 0, 3] : Fin 3 → Fin 6)).imp <|
          StDef.all <| StDef.all <|
            (StDef.of_mem_const 1 ⟨Chkω, hChkωM⟩).imp <|
            (StDef.of_mem_const 0 ⟨FinCondω, hFinCondωM⟩).imp <|
            (((isDef_pairMem htr).relabel (![1, 0, 2] : Fin 3 → Fin 8)).iff <|
              StDef.ex <| StDef.ex <|
                (hpPair.relabel (![8, 5, 1] : Fin 3 → Fin 10)).and <|
                ((isDef_pairMem htr).relabel (![3, 0, 1] : Fin 3 → Fin 10)).and <|
                StDef.all <| StDef.all <|
                  (((isDef_pairMem htr).relabel (![1, 0, 4] : Fin 3 → Fin 12)).iff <|
                    StDef.ex <|
                      ((isDef_pairMem htr).relabel (![0, 2, 9] : Fin 3 → Fin 13)).and <|
                      ((isDef_pairMem htr).relabel (![0, 1, 3] : Fin 3 → Fin 13))))).sep_mem
      htr hcomp (hrud.prod_mem hA'M hSeqSpaceM)
  -- Helper characterizing `permZF σ p` in terms of `σ.graph`.
  have hPermZFGraph : ∀ (σ : ModelOmegaTwoPerm M) (p : CohenCond (OmegaTwoIdx M))
      (r : ZFSet.{u}), r ∈ cohenPSet M →
      (r = permZF σ.perm p.toZFSet ↔
        ∀ β b : M, ZFSet.pair β.1 b.1 ∈ r ↔
          ∃ a : M, ZFSet.pair a.1 β.1 ∈ σ.graph ∧ ZFSet.pair a.1 b.1 ∈ p.toZFSet) := by
    intro σ p r hrP
    obtain ⟨r₀, rfl⟩ := (mem_cohenPSet_iff hZF hω2M).mp hrP
    rw [permZF_toZFSet, CohenCond.toZFSet_injective.eq_iff]
    constructor
    · rintro rfl β b
      rw [CohenCond.mem_toZFSet_iff]
      constructor
      · rintro ⟨x, hm, hp⟩
        obtain ⟨hβEq, eb⟩ := ZFSet.pair_injective hp
        rw [CohenCond.mem_permLiftCond_graph] at hm
        refine ⟨⟨(σ.perm.symm x.1).1, htr.mem_of_mem hω2M (σ.perm.symm x.1).2⟩,
          hβEq ▸ (σ.mem_graph_iff (σ.perm.symm x.1) x.1).mpr (σ.perm.apply_symm_apply x.1),
          (CohenCond.mem_toZFSet_iff (p := p)).mpr ⟨(σ.perm.symm x.1, x.2), hm, eb ▸ rfl⟩⟩
      · rintro ⟨a, haβ, hap⟩
        obtain ⟨x, hm, hp⟩ := (CohenCond.mem_toZFSet_iff (p := p)).mp hap
        obtain ⟨ea, eb⟩ := ZFSet.pair_injective hp
        have hβΩ2 := (ZFSet.pair_mem_prod.mp (σ.isZFBijection.1.1 (ea ▸ haβ))).2
        have hpermEq : σ.perm x.1 = ⟨β.1, hβΩ2⟩ := (σ.mem_graph_iff x.1 ⟨β.1, hβΩ2⟩).mp (ea ▸ haβ)
        have hsym : σ.perm.symm ⟨β.1, hβΩ2⟩ = x.1 := (Equiv.symm_apply_eq σ.perm).mpr hpermEq.symm
        exact ⟨(⟨β.1, hβΩ2⟩, x.2),
          by rw [CohenCond.mem_permLiftCond_graph]; exact hsym ▸ hm, eb ▸ rfl⟩
    · intro hiff
      ext ⟨β, b⟩
      rw [CohenCond.mem_permLiftCond_graph]
      have h1 := hiff ⟨β.1, htr.mem_of_mem hω2M β.2⟩ ⟨boolToZF b, by
        cases b
        · exact hrud.empty_mem
        · exact hrud.singleton_mem hrud.empty_mem⟩
      rw [CohenCond.mem_toZFSet_iff] at h1
      constructor
      · intro hm
        obtain ⟨a, haβ, hap⟩ := h1.mp ⟨(β, b), hm, rfl⟩
        obtain ⟨x, hm', hp⟩ := (CohenCond.mem_toZFSet_iff (p := p)).mp hap
        obtain ⟨ea, eb⟩ := ZFSet.pair_injective hp
        have hbEq : x.2 = b := boolToZF_injective eb.symm
        have hpermEq : σ.perm x.1 = β := (σ.mem_graph_iff x.1 β).mp (ea ▸ haβ)
        have hsym : σ.perm.symm β = x.1 := (Equiv.symm_apply_eq σ.perm).mpr hpermEq.symm
        exact hsym ▸ hbEq ▸ hm'
      · intro hm
        have hex : ∃ a : M,
            ZFSet.pair a.1 β.1 ∈ σ.graph ∧ ZFSet.pair a.1 (boolToZF b) ∈ p.toZFSet :=
          ⟨⟨(σ.perm.symm β).1, htr.mem_of_mem hω2M (σ.perm.symm β).2⟩,
           (σ.mem_graph_iff (σ.perm.symm β) β).mpr (σ.perm.apply_symm_apply β),
           (CohenCond.mem_toZFSet_iff (p := p)).mpr ⟨(σ.perm.symm β, b), hm, rfl⟩⟩
        obtain ⟨x, hm', hp⟩ := h1.mpr hex
        obtain ⟨eβ, eb⟩ := ZFSet.pair_injective hp
        have hβEq : x.1 = β := Subtype.ext eβ.symm
        have hbEq : x.2 = b := boolToZF_injective eb.symm
        exact hβEq ▸ hbEq ▸ hm'
  have hRliftTot : ∀ α ∈ A', ∃ seq ∈ SeqSpace, ZFSet.pair α seq ∈ Rlift := by
    intro α hαA'
    have hαA := hA'SubA hαA'
    obtain ⟨σ, hσGraph, hσV₀, _⟩ := hσFamPerm α hαA'
    have hσαg : ZFSet.pair α σ.graph ∈ σFam := hσGraph ▸ isFunc_pair_zfApp_mem hσFamF hαA'
    let seq := (Ordinal.omega0.toZFSet.prod PBase).sep fun z ↦ ∃ l : M,
      l.1 ∈ Ordinal.omega0.toZFSet ∧
      z = ZFSet.pair l.1 (permLiftName σ.perm (ZFSet.zfApp vDot (ZFSet.pair α l.1)))
    have hLiftMemPBase : ∀ l ∈ Ordinal.omega0.toZFSet,
        permLiftName σ.perm (ZFSet.zfApp vDot (ZFSet.pair α l)) ∈ PBase := by
      intro l hl
      let v := ZFSet.zfApp vDot (ZFSet.pair α l)
      have hvMem := isFunc_pair_zfApp_mem hvDotFunc (ZFSet.pair_mem_prod.mpr ⟨hαA, hl⟩)
      have hvM : v ∈ M :=
        (mem_powersetIn_iff.mp (ZFSet.pair_mem_prod.mp (hvDotFunc.1 hvMem)).2).2
      have hvNice := hvDotNice α hαA l hl
      have hvSupp := hvDotSupp α hαA l hl
      have hLiftSubBase : permLiftName σ.perm v ⊆ Base := by
        intro z hz
        by_cases hp : ∃ c' r', z = ZFSet.pair c' r'
        · obtain ⟨c', r', rfl⟩ := hp
          obtain ⟨c, r, hcr, rfl, rfl⟩ := (pair_mem_permLiftName_iff σ.perm v c' r').mp hz
          obtain ⟨hcChk, hrP⟩ := ZFSet.pair_mem_prod.mp (hvNice hcr)
          obtain ⟨⟨q, rfl, hqS⟩, _⟩ := (hasSupport_iff.mp hvSupp) c r hcr
          obtain ⟨n, rfl⟩ := (mem_checkNameOmegaSet_iff c).mp hcChk
          have hcEq : permLiftName σ.perm (ZFSet.checkName ∅ (n : Ordinal.{u}).toZFSet) =
              ZFSet.checkName ∅ (n : Ordinal.{u}).toZFSet :=
            permLiftName_checkName σ.perm _
          have hrLiftP : permZF σ.perm q.toZFSet ∈ FinCondω := by
            refine ZFSet.mem_sep.mpr
              ⟨(permZF_mem_cohenPSet_iff hZF hω2M σ.perm).mpr hrP, fun β hβ ↦ ?_⟩
            rw [permZF_toZFSet] at hβ
            obtain ⟨y, hy⟩ := ZFSet.mem_dom_iff.mp hβ
            obtain ⟨x, hm, hp⟩ :=
              (CohenCond.mem_toZFSet_iff (p := CohenCond.permLiftCond σ.perm q)).mp hy
            obtain ⟨hβEq, _⟩ := ZFSet.pair_injective hp
            rw [CohenCond.mem_permLiftCond_graph] at hm
            have hsymS : σ.perm.symm x.1 ∈ {x : OmegaTwoIdx M | x.1 ∈ ZFSet.zfApp S α} :=
              hqS (CohenCond.mem_dom_iff.mpr ⟨x.2, hm⟩)
            have hV₀ := (hσV₀ (σ.perm.symm x.1)).mp hsymS
            rw [σ.perm.apply_symm_apply] at hV₀
            exact hβEq ▸ hV₀Subω hV₀
          exact ZFSet.pair_mem_prod.mpr
            ⟨(mem_checkNameOmegaSet_iff _).mpr ⟨n, hcEq⟩, hrLiftP⟩
        · obtain ⟨a, _, b, _, rfl⟩ :=
            ZFSet.mem_prod.mp (hvNice ((nonpair_mem_permLiftName_iff σ.perm hp).mp hz))
          exact (hp ⟨a, b, rfl⟩).elim
      have hLiftM : permLiftName σ.perm v ∈ M := by
        let w := Base.sep fun z ↦ ∃ c r : M, z = ZFSet.pair c.1 r.1 ∧
          ∃ p : M, ZFSet.pair c.1 p.1 ∈ v ∧ p.1 ∈ cohenPSet M ∧
            ∀ β b : M, ZFSet.pair β.1 b.1 ∈ r.1 ↔
              ∃ a : M, ZFSet.pair a.1 β.1 ∈ σ.graph ∧ ZFSet.pair a.1 b.1 ∈ p.1
        have hwM : w ∈ M :=
          (StDef.congr (fun xs ↦ by simp only [Function.comp_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val]) <|
            StDef.ex <| StDef.ex <|
              ((isDef_isPair htr).relabel (![1, 0, 2] : Fin 3 → Fin 3)).and <|
              StDef.ex <|
                (stDef_pairMem_const htr ⟨v, hvM⟩ 2 0).and <|
                (StDef.of_mem_const 0 ⟨cohenPSet M, hPM⟩).and <|
                StDef.all <| StDef.all <|
                  (((isDef_pairMem htr).relabel (![1, 0, 3] : Fin 3 → Fin 6)).iff <|
                    StDef.ex <|
                      (stDef_pairMem_const htr ⟨σ.graph, σ.graph_mem⟩ 0 2).and <|
                      ((isDef_pairMem htr).relabel (![0, 1, 3] : Fin 3 → Fin 7)))).sep_mem
            htr hcomp hBaseM
        have hwEq : w = permLiftName σ.perm v := by
          ext z
          simp only [w, ZFSet.mem_sep]
          constructor
          · rintro ⟨hzBase, c, r, rfl, p, hcpv, hpP, hiff⟩
            obtain ⟨hcChk, hrFin⟩ := ZFSet.pair_mem_prod.mp hzBase
            have hrP : r.1 ∈ cohenPSet M := (ZFSet.mem_sep.mp hrFin).1
            obtain ⟨p₀, hp₀Eq⟩ := (mem_cohenPSet_iff hZF hω2M).mp hpP
            obtain ⟨n, hnEq⟩ := (mem_checkNameOmegaSet_iff c.1).mp hcChk
            have hcEq : permLiftName σ.perm c.1 = c.1 := by
              rw [hnEq]; exact permLiftName_checkName σ.perm _
            have hrEq : r.1 = permZF σ.perm p₀.toZFSet :=
              (hPermZFGraph σ p₀ r.1 hrP).mpr (hp₀Eq ▸ hiff)
            exact (pair_mem_permLiftName_iff σ.perm v c.1 r.1).mpr
              ⟨c.1, p.1, hcpv, hcEq.symm, hp₀Eq ▸ hrEq⟩
          · intro hzLift
            have hzBase := hLiftSubBase hzLift
            obtain ⟨c', _, r', _, rfl⟩ := ZFSet.mem_prod.mp hzBase
            obtain ⟨c, r, hcr, rfl, rfl⟩ := (pair_mem_permLiftName_iff σ.perm v c' r').mp hzLift
            obtain ⟨hcChk, hrP⟩ := ZFSet.pair_mem_prod.mp (hvNice hcr)
            obtain ⟨n, rfl⟩ := (mem_checkNameOmegaSet_iff c).mp hcChk
            have hcEq : permLiftName σ.perm (ZFSet.checkName ∅ (n : Ordinal.{u}).toZFSet) =
                ZFSet.checkName ∅ (n : Ordinal.{u}).toZFSet :=
              permLiftName_checkName σ.perm _
            obtain ⟨p₀, hp₀Eq⟩ := (mem_cohenPSet_iff hZF hω2M).mp hrP
            have hrFin := (ZFSet.pair_mem_prod.mp hzBase).2
            refine ⟨hzBase,
              ⟨ZFSet.checkName ∅ (n : Ordinal.{u}).toZFSet, htr.mem_of_mem hChkωM hcChk⟩,
              ⟨permZF σ.perm r, htr.mem_of_mem hFinCondωM hrFin⟩, by rw [hcEq],
              ⟨r, htr.mem_of_mem hPM (ZFSet.pair_mem_prod.mp (hvNice hcr)).2⟩, hcr, hrP,
              hp₀Eq ▸ (hPermZFGraph σ p₀ (permZF σ.perm p₀.toZFSet)
                (hp₀Eq ▸ (ZFSet.mem_sep.mp hrFin).1)).mp rfl⟩
        exact hwEq ▸ hwM
      exact mem_powersetIn_iff.mpr ⟨hLiftSubBase, hLiftM⟩
    have hseqM : seq ∈ M := by
      -- Express `seq` via `StDef` over `Ordinal.omega0.toZFSet.prod PBase`.
      have hpPair : M.StDef 3 (fun xs ↦
          ZFSet.pair (ZFSet.pair (xs 0).1 (xs 1).1) (xs 2).1 ∈ vDot) :=
        StDef.congr (fun xs ↦ by
          simp only [Function.comp_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val]
          exact ⟨fun h ↦ ⟨⟨_, hrud.pair_mem (xs 0).2 (xs 1).2⟩, rfl, h⟩,
            fun ⟨_, e, h⟩ ↦ e ▸ h⟩) <|
        StDef.ex (((isDef_isPair htr).relabel (![1, 2, 0] : Fin 3 → Fin 4)).and
          (stDef_pairMem_const htr ⟨vDot, hvDotM⟩ 0 3))
      let seq' := (Ordinal.omega0.toZFSet.prod PBase).sep fun z ↦ ∃ l X : M,
        l.1 ∈ Ordinal.omega0.toZFSet ∧ X.1 ∈ PBase ∧ z = ZFSet.pair l.1 X.1 ∧
        ∀ c r : M, c.1 ∈ Chkω → r.1 ∈ FinCondω →
          (ZFSet.pair c.1 r.1 ∈ X.1 ↔ ∃ v p : M,
            ZFSet.pair (ZFSet.pair α l.1) v.1 ∈ vDot ∧
            ZFSet.pair c.1 p.1 ∈ v.1 ∧
            ∀ β b : M, ZFSet.pair β.1 b.1 ∈ r.1 ↔
              ∃ a : M, ZFSet.pair a.1 β.1 ∈ σ.graph ∧ ZFSet.pair a.1 b.1 ∈ p.1)
      have hseq'M : seq' ∈ M :=
        (StDef.congr (fun xs ↦ by simp only [Function.comp_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val]) <|
          StDef.ex <| StDef.ex <|
            (StDef.of_mem_const 1 ⟨_, hωM⟩).and <|
            (StDef.of_mem_const 0 ⟨PBase, hPBaseM⟩).and <|
            ((isDef_isPair htr).relabel (![1, 0, 2] : Fin 3 → Fin 3)).and <|
            StDef.all <| StDef.all <|
              (StDef.of_mem_const 1 ⟨Chkω, hChkωM⟩).imp <|
              (StDef.of_mem_const 0 ⟨FinCondω, hFinCondωM⟩).imp <|
              (((isDef_pairMem htr).relabel (![1, 0, 2] : Fin 3 → Fin 5)).iff <|
                StDef.ex <| StDef.ex <|
                  (((hpPair.fix ⟨α, htr.mem_of_mem hA'M hαA'⟩).relabel
                    (![5, 1] : Fin 2 → Fin 7))).and <|
                  ((isDef_pairMem htr).relabel (![3, 0, 1] : Fin 3 → Fin 7)).and <|
                  StDef.all <| StDef.all <|
                    (((isDef_pairMem htr).relabel (![1, 0, 4] : Fin 3 → Fin 9)).iff <|
                      StDef.ex <|
                        (stDef_pairMem_const htr ⟨σ.graph, σ.graph_mem⟩ 0 2).and <|
                        ((isDef_pairMem htr).relabel (![0, 1, 3] : Fin 3 → Fin 10))))).sep_mem
          htr hcomp (hrud.prod_mem hωM hPBaseM)
      have hseqEq : seq = seq' := by
        ext z
        simp only [seq, seq', ZFSet.mem_sep]
        constructor
        · rintro ⟨hzProd, l, hl, rfl⟩
          have hXP := hLiftMemPBase l.1 hl
          refine ⟨hzProd, l, ⟨_, htr.mem_of_mem hPBaseM hXP⟩, hl, hXP, rfl, fun c r hc hr ↦ ?_⟩
          let v := ZFSet.zfApp vDot (ZFSet.pair α l.1)
          have hvMem := isFunc_pair_zfApp_mem hvDotFunc (ZFSet.pair_mem_prod.mpr ⟨hαA, hl⟩)
          have hvM : v ∈ M :=
            (mem_powersetIn_iff.mp (ZFSet.pair_mem_prod.mp (hvDotFunc.1 hvMem)).2).2
          have hvNice := hvDotNice α hαA l.1 hl
          constructor
          · intro hcrLift
            obtain ⟨c₀, p₀, hcpv, hcEq, hrEq⟩ :=
              (pair_mem_permLiftName_iff σ.perm v c.1 r.1).mp hcrLift
            obtain ⟨hc₀Chk, hp₀P⟩ := ZFSet.pair_mem_prod.mp (hvNice hcpv)
            obtain ⟨n, rfl⟩ := (mem_checkNameOmegaSet_iff c₀).mp hc₀Chk
            have hc₀Fix : permLiftName σ.perm (ZFSet.checkName ∅ (n : Ordinal.{u}).toZFSet) =
                ZFSet.checkName ∅ (n : Ordinal.{u}).toZFSet :=
              permLiftName_checkName σ.perm _
            have hcEq' : c.1 = ZFSet.checkName ∅ (n : Ordinal.{u}).toZFSet := hcEq.trans hc₀Fix
            obtain ⟨q₀, hq₀Eq⟩ := (mem_cohenPSet_iff hZF hω2M).mp hp₀P
            exact ⟨⟨v, hvM⟩, ⟨p₀, htr.mem_of_mem hPM hp₀P⟩, hvMem, hcEq' ▸ hcpv,
              hq₀Eq ▸ (hPermZFGraph σ q₀ r.1 (ZFSet.mem_sep.mp hr).1).mp (hq₀Eq ▸ hrEq)⟩
          · rintro ⟨v', p, hv'Mem, hcpv', hiff⟩
            obtain ⟨wv, _, hwvU⟩ := hvDotFunc.2 _ (ZFSet.pair_mem_prod.mpr ⟨hαA, hl⟩)
            have hvEq : v'.1 = v := (hwvU _ hv'Mem).trans (hwvU _ hvMem).symm
            have hpP : p.1 ∈ cohenPSet M := (ZFSet.pair_mem_prod.mp (hvNice (hvEq ▸ hcpv'))).2
            obtain ⟨q₀, hq₀Eq⟩ := (mem_cohenPSet_iff hZF hω2M).mp hpP
            obtain ⟨n, hnEq⟩ := (mem_checkNameOmegaSet_iff c.1).mp hc
            have hcFix : permLiftName σ.perm c.1 = c.1 := by
              rw [hnEq]; exact permLiftName_checkName σ.perm _
            have hrEq : r.1 = permZF σ.perm q₀.toZFSet :=
              (hPermZFGraph σ q₀ r.1 (ZFSet.mem_sep.mp hr).1).mpr (hq₀Eq ▸ hiff)
            exact (pair_mem_permLiftName_iff σ.perm v c.1 r.1).mpr
              ⟨c.1, p.1, hvEq ▸ hcpv', hcFix.symm, hq₀Eq ▸ hrEq⟩
        · rintro ⟨hzProd, l, X, hl, hXP, rfl, hiff⟩
          refine ⟨hzProd, l, hl, ?_⟩
          congr 1
          let v := ZFSet.zfApp vDot (ZFSet.pair α l.1)
          have hvMem := isFunc_pair_zfApp_mem hvDotFunc (ZFSet.pair_mem_prod.mpr ⟨hαA, hl⟩)
          have hvM : v ∈ M :=
            (mem_powersetIn_iff.mp (ZFSet.pair_mem_prod.mp (hvDotFunc.1 hvMem)).2).2
          have hvNice := hvDotNice α hαA l.1 hl
          have hXSub := (mem_powersetIn_iff.mp hXP).1
          have hLiftSub := (mem_powersetIn_iff.mp (hLiftMemPBase l.1 hl)).1
          ext z
          constructor
          · intro hzX
            obtain ⟨c, hcChk, r, hrFin, rfl⟩ := ZFSet.mem_prod.mp (hXSub hzX)
            obtain ⟨v', p, hv'Mem, hcpv', hiff'⟩ :=
              (hiff ⟨c, htr.mem_of_mem hChkωM hcChk⟩
                ⟨r, htr.mem_of_mem hFinCondωM hrFin⟩ hcChk hrFin).mp hzX
            obtain ⟨wv, _, hwvU⟩ := hvDotFunc.2 _ (ZFSet.pair_mem_prod.mpr ⟨hαA, hl⟩)
            have hvEq : v'.1 = v := (hwvU _ hv'Mem).trans (hwvU _ hvMem).symm
            have hpP : p.1 ∈ cohenPSet M := (ZFSet.pair_mem_prod.mp (hvNice (hvEq ▸ hcpv'))).2
            obtain ⟨q₀, hq₀Eq⟩ := (mem_cohenPSet_iff hZF hω2M).mp hpP
            obtain ⟨n, rfl⟩ := (mem_checkNameOmegaSet_iff c).mp hcChk
            have hcFix : permLiftName σ.perm (ZFSet.checkName ∅ (n : Ordinal.{u}).toZFSet) =
                ZFSet.checkName ∅ (n : Ordinal.{u}).toZFSet :=
              permLiftName_checkName σ.perm _
            have hrEq : r = permZF σ.perm q₀.toZFSet :=
              (hPermZFGraph σ q₀ r (ZFSet.mem_sep.mp hrFin).1).mpr (hq₀Eq ▸ hiff')
            exact (pair_mem_permLiftName_iff σ.perm v _ r).mpr
              ⟨_, p.1, hvEq ▸ hcpv', hcFix.symm, hq₀Eq ▸ hrEq⟩
          · intro hzLift
            obtain ⟨c, hcChk, r, hrFin, rfl⟩ := ZFSet.mem_prod.mp (hLiftSub hzLift)
            obtain ⟨c₀, p₀, hcpv, hcEq, hrEq⟩ := (pair_mem_permLiftName_iff σ.perm v c r).mp hzLift
            obtain ⟨hc₀Chk, hp₀P⟩ := ZFSet.pair_mem_prod.mp (hvNice hcpv)
            obtain ⟨n, rfl⟩ := (mem_checkNameOmegaSet_iff c₀).mp hc₀Chk
            have hc₀Fix : permLiftName σ.perm (ZFSet.checkName ∅ (n : Ordinal.{u}).toZFSet) =
                ZFSet.checkName ∅ (n : Ordinal.{u}).toZFSet :=
              permLiftName_checkName σ.perm _
            have hcEq' : c = ZFSet.checkName ∅ (n : Ordinal.{u}).toZFSet := hcEq.trans hc₀Fix
            obtain ⟨q₀, hq₀Eq⟩ := (mem_cohenPSet_iff hZF hω2M).mp hp₀P
            exact (hiff ⟨c, htr.mem_of_mem hChkωM hcChk⟩
              ⟨r, htr.mem_of_mem hFinCondωM hrFin⟩ hcChk hrFin).mpr
              ⟨⟨v, hvM⟩, ⟨p₀, htr.mem_of_mem hPM hp₀P⟩, hvMem, hcEq' ▸ hcpv,
                hq₀Eq ▸ (hPermZFGraph σ q₀ r (ZFSet.mem_sep.mp hrFin).1).mp (hq₀Eq ▸ hrEq)⟩
      exact hseqEq ▸ hseq'M
    have hseqFunc : ZFSet.IsFunc Ordinal.omega0.toZFSet PBase seq := by
      refine ⟨ZFSet.sep_subset, fun l hl ↦ ?_⟩
      refine ⟨permLiftName σ.perm (ZFSet.zfApp vDot (ZFSet.pair α l)),
        ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hl, hLiftMemPBase l hl⟩,
          ⟨l, htr.mem_of_mem hωM hl⟩, hl, rfl⟩, fun Y hY ↦ ?_⟩
      obtain ⟨_, l', hl', hpEq⟩ := ZFSet.mem_sep.mp hY
      obtain ⟨el, eY⟩ := ZFSet.pair_injective hpEq
      rw [eY, el]
    have hseqMemSpace : seq ∈ SeqSpace := mem_funcSpaceIn_iff.mpr ⟨hseqM, hseqFunc.1, hseqFunc.2⟩
    refine ⟨seq, hseqMemSpace, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hαA', hseqMemSpace⟩,
      ⟨α, htr.mem_of_mem hA'M hαA'⟩, ⟨seq, hseqM⟩, ⟨σ.graph, σ.graph_mem⟩,
      hαA', hseqMemSpace, hσαg, rfl, fun l X hl hlX c r hc hr ↦ ?_⟩⟩
    obtain ⟨_, l', hl', hpEq⟩ := ZFSet.mem_sep.mp (show ZFSet.pair l.1 X.1 ∈ seq from hlX)
    obtain ⟨el, eX⟩ := ZFSet.pair_injective hpEq
    have hlEq : l = l' := Subtype.ext el
    subst hlEq
    rw [eX]
    let v := ZFSet.zfApp vDot (ZFSet.pair α l.1)
    have hvMem := isFunc_pair_zfApp_mem hvDotFunc (ZFSet.pair_mem_prod.mpr ⟨hαA, hl⟩)
    have hvM : v ∈ M := (mem_powersetIn_iff.mp (ZFSet.pair_mem_prod.mp (hvDotFunc.1 hvMem)).2).2
    have hvNice := hvDotNice α hαA l.1 hl
    constructor
    · intro hcrLift
      obtain ⟨c₀, p₀, hcpv, hcEq, hrEq⟩ :=
        (pair_mem_permLiftName_iff σ.perm v c.1 r.1).mp hcrLift
      obtain ⟨hc₀Chk, hp₀P⟩ := ZFSet.pair_mem_prod.mp (hvNice hcpv)
      obtain ⟨n, rfl⟩ := (mem_checkNameOmegaSet_iff c₀).mp hc₀Chk
      have hc₀Fix : permLiftName σ.perm (ZFSet.checkName ∅ (n : Ordinal.{u}).toZFSet) =
          ZFSet.checkName ∅ (n : Ordinal.{u}).toZFSet :=
        permLiftName_checkName σ.perm _
      have hcEq' : c.1 = ZFSet.checkName ∅ (n : Ordinal.{u}).toZFSet := hcEq.trans hc₀Fix
      obtain ⟨q₀, hq₀Eq⟩ := (mem_cohenPSet_iff hZF hω2M).mp hp₀P
      exact ⟨⟨v, hvM⟩, ⟨p₀, htr.mem_of_mem hPM hp₀P⟩, hvMem, hcEq' ▸ hcpv,
        hq₀Eq ▸ (hPermZFGraph σ q₀ r.1 (ZFSet.mem_sep.mp hr).1).mp (hq₀Eq ▸ hrEq)⟩
    · rintro ⟨v', p, hv'Mem, hcpv', hiff⟩
      obtain ⟨wv, _, hwvU⟩ := hvDotFunc.2 _ (ZFSet.pair_mem_prod.mpr ⟨hαA, hl⟩)
      have hvEq : v'.1 = v := (hwvU _ hv'Mem).trans (hwvU _ hvMem).symm
      have hpP : p.1 ∈ cohenPSet M := (ZFSet.pair_mem_prod.mp (hvNice (hvEq ▸ hcpv'))).2
      obtain ⟨q₀, hq₀Eq⟩ := (mem_cohenPSet_iff hZF hω2M).mp hpP
      obtain ⟨n, hnEq⟩ := (mem_checkNameOmegaSet_iff c.1).mp hc
      have hcFix : permLiftName σ.perm c.1 = c.1 := by
        rw [hnEq]; exact permLiftName_checkName σ.perm _
      have hrEq : r.1 = permZF σ.perm q₀.toZFSet :=
        (hPermZFGraph σ q₀ r.1 (ZFSet.mem_sep.mp hr).1).mpr (hq₀Eq ▸ hiff)
      exact (pair_mem_permLiftName_iff σ.perm v c.1 r.1).mpr
        ⟨c.1, p.1, hvEq ▸ hcpv', hcFix.symm, hq₀Eq ▸ hrEq⟩
  obtain ⟨liftFn, hliftFnM, hliftFnF, hliftFnR⟩ :=
    hM.exists_choice_func hA'M hSeqSpaceM hRliftM hRliftTot
  -- By regularity of `(ω₂)^M` and `ω₁^M < ω₂^M`, some fiber `C = {α ∈ A' : encSeq(liftFn(α)) = ξ₀}`
  -- is unbounded in `(ω₂)^M`, hence equinumerous in `M` with `(ω₂)^M`.
  obtain ⟨_, _, eA', heA'M, heA'⟩ := hA'Card
  have hExistsConstFiber : ∃ ξ₀ ∈ M.modelOmegaOne.toZFSet,
      ∀ δ ∈ M.modelOmegaTwo.toZFSet, ∃ α ∈ A',
        (∃ seq ∈ SeqSpace, ZFSet.pair α seq ∈ liftFn ∧ ZFSet.pair seq ξ₀ ∈ encSeq) ∧
        ∃ η ∈ M.modelOmegaTwo.toZFSet, ZFSet.pair α η ∈ eA' ∧ δ ∈ η := by
    by_contra hno
    push Not at hno
    let Rbnd := (M.modelOmegaOne.toZFSet.prod M.modelOmegaTwo.toZFSet).sep fun q ↦ ∃ ξ δ : M,
      ξ.1 ∈ M.modelOmegaOne.toZFSet ∧ δ.1 ∈ M.modelOmegaTwo.toZFSet ∧ q = ZFSet.pair ξ.1 δ.1 ∧
      ∀ α η : M, α.1 ∈ A' →
        (∃ seq : M, ZFSet.pair α.1 seq.1 ∈ liftFn ∧ ZFSet.pair seq.1 ξ.1 ∈ encSeq) →
        ZFSet.pair α.1 η.1 ∈ eA' → η.1 ∈ δ.1 ∨ η.1 = δ.1
    have hRbndM : Rbnd ∈ M :=
      (StDef.congr (fun xs ↦ by simp only [Function.comp_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Subtype.ext_iff]) <|
        StDef.ex <| StDef.ex <|
          (StDef.of_mem_const 1 ⟨_, hω1M⟩).and <|
          (StDef.of_mem_const 0 ⟨_, hω2M⟩).and <|
          ((isDef_isPair htr).relabel (![1, 0, 2] : Fin 3 → Fin 3)).and <|
          StDef.all <| StDef.all <|
            (StDef.of_mem_const 1 ⟨A', hA'M⟩).imp <|
            (StDef.ex <|
              (stDef_pairMem_const htr ⟨liftFn, hliftFnM⟩ 2 0).and
              (stDef_pairMem_const htr ⟨encSeq, hencSeqM⟩ 0 4)).imp <|
            (stDef_pairMem_const htr ⟨eA', heA'M⟩ 1 0).imp <|
            ((StDef.of_mem 0 2).or (StDef.of_eq 0 2))).sep_mem
        htr hcomp (hrud.prod_mem hω1M hω2M)
    have hRbndTot : ∀ ξ ∈ M.modelOmegaOne.toZFSet,
        ∃ δ ∈ M.modelOmegaTwo.toZFSet, ZFSet.pair ξ δ ∈ Rbnd := by
      intro ξ hξ
      obtain ⟨δ, hδ, hb⟩ := hno ξ hξ
      refine ⟨δ, hδ, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hξ, hδ⟩,
        ⟨ξ, htr.mem_of_mem hω1M hξ⟩, ⟨δ, htr.mem_of_mem hω2M hδ⟩, hξ, hδ, rfl,
        fun α η hα ⟨seq, hαs, hsξ⟩ hαη ↦ ?_⟩⟩
      have hseqS := (ZFSet.pair_mem_prod.mp (hliftFnF.1 hαs)).2
      have hη := (ZFSet.pair_mem_prod.mp (heA'.1.1 hαη)).2
      obtain ⟨o₁, _, ho₁⟩ := Ordinal.mem_toZFSet_iff.mp hη
      obtain ⟨o₂, _, ho₂⟩ := Ordinal.mem_toZFSet_iff.mp hδ
      rcases lt_trichotomy o₁ o₂ with hlt | rfl | hgt
      · exact .inl (ho₁ ▸ ho₂ ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt)
      · exact .inr (ho₁.symm.trans ho₂)
      · exact (hb α hα ⟨seq.1, hseqS, hαs, hsξ⟩ η.1 hη hαη
          (ho₁ ▸ ho₂ ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt)).elim
    obtain ⟨bnd, hbndM, hbndF, hbndR⟩ := hM.exists_choice_func hω1M hω2M hRbndM hRbndTot
    obtain ⟨γ, hγLt, hγBnd⟩ := hZF.bdd_of_isInnerModelRegularCardinal hω2Reg hω2Spec.1 hbndM hbndF
    obtain ⟨α, hαA', hαγ⟩ := heA'.2.2 γ.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hγLt)
    obtain ⟨seq, hαs, _⟩ := hliftFnF.2 α hαA'
    have hseqS := (ZFSet.pair_mem_prod.mp (hliftFnF.1 hαs)).2
    obtain ⟨ξ, hsξ, _⟩ := hencSeqInj.1.2 seq hseqS
    have hξ := (ZFSet.pair_mem_prod.mp (hencSeqInj.1.1 hsξ)).2
    obtain ⟨δ, hξδ, _⟩ := hbndF.2 ξ hξ
    obtain ⟨_, _, _, _, _, hpEq, hle⟩ := ZFSet.mem_sep.mp (hbndR ξ δ hξδ)
    obtain ⟨eξ, eδ⟩ := ZFSet.pair_injective hpEq
    have hδLt := hγBnd ξ hξ δ hξδ
    have hγLe := hle ⟨α, htr.mem_of_mem hA'M hαA'⟩ ⟨γ.toZFSet, htr.mem_of_mem hω2M
      (Ordinal.toZFSet_mem_toZFSet_iff.mpr hγLt)⟩ hαA'
      ⟨⟨seq, htr.mem_of_mem hSeqSpaceM hseqS⟩, hαs, eξ ▸ hsξ⟩ hαγ
    rcases hγLe with h1 | h2
    · exact ZFSet.mem_irrefl γ.toZFSet
        ((ZFSet.isOrdinal_toZFSet γ).isTransitive.mem_trans (eδ ▸ h1) hδLt)
    · exact ZFSet.mem_irrefl γ.toZFSet ((show γ.toZFSet = δ from h2.trans eδ.symm) ▸ hδLt)
  obtain ⟨ξ₀, hξ₀Mem, hξ₀Unb⟩ := hExistsConstFiber
  let C := A'.sep fun α ↦ ∃ seq : M, ZFSet.pair α seq.1 ∈ liftFn ∧ ZFSet.pair seq.1 ξ₀ ∈ encSeq
  have hCM : C ∈ M :=
    (StDef.congr (fun xs ↦ by simp only [Function.comp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]) <|
      StDef.ex <|
        (stDef_pairMem_const htr ⟨liftFn, hliftFnM⟩ 1 0).and <|
        (((stDef_pairMem_const htr ⟨encSeq, hencSeqM⟩ 0 1).relabel (![1, 0] : Fin 2 → Fin 2)).fix
          ⟨ξ₀, htr.mem_of_mem hω1M hξ₀Mem⟩).relabel (![0] : Fin 1 → Fin 2)).sep_mem
      htr hcomp hA'M
  have hCSubA' : C ⊆ A' := ZFSet.sep_subset
  have hCSubA : C ⊆ A := hCSubA'.trans hA'SubA
  -- Since `eA'[C] ⊆ (ω₂)^M` is unbounded in `(ω₂)^M`, `C` has cardinality `(ω₂)^M` in `M`.
  let BC := M.modelOmegaTwo.toZFSet.sep fun η ↦ ∃ α : M, α.1 ∈ C ∧ ZFSet.pair α.1 η ∈ eA'
  have hBCM : BC ∈ M :=
    (StDef.ex ((StDef.of_mem_const 0 ⟨C, hCM⟩).and
      (stDef_pairMem_const htr ⟨eA', heA'M⟩ 0 1))).sep_mem
      htr hcomp hω2M
  have hBCSub : BC ⊆ M.modelOmegaTwo.toZFSet := ZFSet.sep_subset
  let RBC := (BC.prod BC).sep fun p ↦ ∃ a b : M, p = ZFSet.pair a.1 b.1 ∧ a.1 ∈ b.1
  have hRBCM : RBC ∈ M :=
    (StDef.congr (fun xs ↦ by simp only [Function.comp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]) <|
      StDef.ex <| StDef.ex <|
        ((isDef_isPair htr).relabel (![1, 0, 2] : Fin 3 → Fin 3)).and
        (StDef.of_mem 1 0)).sep_mem htr hcomp (hrud.prod_mem hBCM hBCM)
  have hRBCIff : ∀ a ∈ BC, ∀ b ∈ BC, ZFSet.pair a b ∈ RBC ↔ a ∈ b := by
    intro a ha b hb
    simp only [RBC, ZFSet.mem_sep, ZFSet.pair_mem_prod]
    refine ⟨fun ⟨_, a', b', hp, hab⟩ ↦ ?_, fun hab ↦
      ⟨⟨ha, hb⟩, ⟨a, htr.mem_of_mem hBCM ha⟩, ⟨b, htr.mem_of_mem hBCM hb⟩, rfl, hab⟩⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hp; exact hab
  obtain ⟨θBC, hθBCM, isoBC, hisoBCM, hisoBC⟩ := hZF.exists_ord_relIso_internal hBCM hRBCM
    (fun x hx y hy z hz hxy hyz ↦ by
      obtain ⟨ξ, _, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (hBCSub hx)
      obtain ⟨η, _, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (hBCSub hy)
      obtain ⟨ζ, _, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (hBCSub hz)
      exact (hRBCIff _ hx _ hz).mpr (Ordinal.toZFSet_mem_toZFSet_iff.mpr
        ((Ordinal.toZFSet_mem_toZFSet_iff.mp ((hRBCIff _ hx _ hy).mp hxy)).trans
          (Ordinal.toZFSet_mem_toZFSet_iff.mp ((hRBCIff _ hy _ hz).mp hyz)))))
    (fun x hx y hy ↦ by
      obtain ⟨ξ, _, hξ⟩ := Ordinal.mem_toZFSet_iff.mp (hBCSub hx)
      obtain ⟨η, _, hη⟩ := Ordinal.mem_toZFSet_iff.mp (hBCSub hy)
      rcases lt_trichotomy ξ η with hlt | rfl | hgt
      · exact .inl ((hRBCIff x hx y hy).mpr (hξ ▸ hη ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt))
      · exact .inr (.inl (hξ.symm.trans hη))
      · exact .inr (.inr ((hRBCIff y hy x hx).mpr
          (hξ ▸ hη ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt))))
    (fun S _ hSB ⟨x, hxS⟩ ↦ by
      let m := WellFounded.min ZFSet.mem_wf {y : ZFSet.{u} | y ∈ S} ⟨x, hxS⟩
      exact ⟨m, WellFounded.min_mem ZFSet.mem_wf {y : ZFSet.{u} | y ∈ S} ⟨x, hxS⟩,
        fun y hyS hyR ↦ WellFounded.not_lt_min ZFSet.mem_wf {y : ZFSet.{u} | y ∈ S} hyS
          ((hRBCIff y (hSB hyS) m (hSB (WellFounded.min_mem ZFSet.mem_wf _ ⟨x, hxS⟩))).mp hyR)⟩)
  have hisoBCBij : ZFSet.IsZFBijection θBC.toZFSet BC isoBC := by
    refine ⟨hisoBC.2.1, fun a₁ ha₁ a₂ ha₂ b h1 h2 ↦ ?_, hisoBC.2.2.1⟩
    have hbBC := (ZFSet.pair_mem_prod.mp (hisoBC.2.1.1 h1)).2
    obtain ⟨ξ₁, _, hξ₁⟩ := Ordinal.mem_toZFSet_iff.mp ha₁
    obtain ⟨ξ₂, _, hξ₂⟩ := Ordinal.mem_toZFSet_iff.mp ha₂
    rcases lt_trichotomy ξ₁ ξ₂ with hlt | rfl | hgt
    · have ha12 : a₁ ∈ a₂ := hξ₁ ▸ hξ₂ ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt
      have hR := (hisoBC.2.2.2 a₁ ha₁ a₂ ha₂ b hbBC b hbBC h1 h2).mp ha12
      exact (ZFSet.mem_irrefl b ((hRBCIff b hbBC b hbBC).mp hR)).elim
    · exact hξ₁.symm.trans hξ₂
    · have ha21 : a₂ ∈ a₁ := hξ₁ ▸ hξ₂ ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt
      have hR := (hisoBC.2.2.2 a₂ ha₂ a₁ ha₁ b hbBC b hbBC h2 h1).mp ha21
      exact (ZFSet.mem_irrefl b ((hRBCIff b hbBC b hbBC).mp hR)).elim
  have hθBCEq : θBC = M.modelOmegaTwo := by
    have hθLe : θBC ≤ M.modelOmegaTwo := by
      by_contra hgt
      push Not at hgt
      obtain ⟨y, hyf, _⟩ := hisoBC.2.1.2 M.modelOmegaTwo.toZFSet
        (Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt)
      have hyBC := (ZFSet.pair_mem_prod.mp (hisoBC.2.1.1 hyf)).2
      let inj := ZFSet.funcRestrict isoBC M.modelOmegaTwo.toZFSet
      have hinjM : inj ∈ M := hZF.funcRestrict_mem hisoBCM hω2M
      have hinj : ZFSet.IsZFInjection M.modelOmegaTwo.toZFSet BC inj :=
        hisoBCBij.isZFInjection.restrict fun u hu ↦
          (ZFSet.isOrdinal_toZFSet θBC).isTransitive.mem_trans hu
            (Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt)
      obtain ⟨γ, hγLt, hyEq⟩ := Ordinal.mem_toZFSet_iff.mp (hBCSub hyBC)
      have hinjγ : ZFSet.IsZFInjection M.modelOmegaTwo.toZFSet γ.toZFSet inj := by
        refine ⟨⟨fun z hz ↦ ?_, hinj.1.2⟩, hinj.2⟩
        obtain ⟨u, hu, v, _, rfl⟩ := ZFSet.mem_prod.mp (hinj.1.1 hz)
        have huf := (ZFSet.pair_mem_funcRestrict_iff.mp hz).1
        have hvBC := (ZFSet.pair_mem_prod.mp (hisoBC.2.1.1 huf)).2
        have hR := (hisoBC.2.2.2 u ((ZFSet.isOrdinal_toZFSet θBC).isTransitive.mem_trans hu
            (Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt))
          M.modelOmegaTwo.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt)
          v hvBC y hyBC huf hyf).mp hu
        have hvy := (hRBCIff v hvBC y hyBC).mp hR
        exact ZFSet.pair_mem_prod.mpr ⟨hu, hyEq ▸ hvy⟩
      exact hZF.stNot_exists_isZFInjection_of_isInnerModelCrdnal hω2Card hγLt ⟨inj, hinjM, hinjγ⟩
    refine le_antisymm hθLe ?_
    by_contra hlt
    push Not at hlt
    let fB := ZFSet.funcRestrict isoBC θBC.toZFSet
    have hfBM : fB ∈ M := hZF.funcRestrict_mem hisoBCM hθBCM
    have hfBF : ZFSet.IsFunc θBC.toZFSet M.modelOmegaTwo.toZFSet fB :=
      ⟨fun z hz ↦ by
        obtain ⟨u, _, v, _, rfl⟩ :=
          ZFSet.mem_prod.mp (hisoBC.2.1.1 (ZFSet.sep_subset hz))
        have huf := (ZFSet.pair_mem_funcRestrict_iff.mp hz).1
        exact ZFSet.pair_mem_prod.mpr ⟨(ZFSet.pair_mem_funcRestrict_iff.mp hz).2,
          hBCSub (ZFSet.pair_mem_prod.mp (hisoBC.2.1.1 huf)).2⟩,
       fun u hu ↦ by
        obtain ⟨v, hv, hvU⟩ := hisoBC.2.1.2 u hu
        exact ⟨v, ZFSet.pair_mem_funcRestrict_iff.mpr ⟨hv, hu⟩,
          fun w hw ↦ hvU w (ZFSet.pair_mem_funcRestrict_iff.mp hw).1⟩⟩
    obtain ⟨δ, hδLt, hδBnd⟩ := hZF.bdd_of_isInnerModelRegularCardinal hω2Reg hlt hfBM hfBF
    obtain ⟨α, hαA', ⟨seq, hseqS, hαs, hsξ⟩, η, hηΩ2, hαη, hδη⟩ := hξ₀Unb δ.toZFSet
      (Ordinal.toZFSet_mem_toZFSet_iff.mpr hδLt)
    have hηBC : η ∈ BC := ZFSet.mem_sep.mpr ⟨hηΩ2,
      ⟨α, htr.mem_of_mem hA'M hαA'⟩,
      ZFSet.mem_sep.mpr ⟨hαA', ⟨seq, htr.mem_of_mem hSeqSpaceM hseqS⟩, hαs, hsξ⟩, hαη⟩
    obtain ⟨u, huθ, huη⟩ := hisoBCBij.2.2 η hηBC
    have hηLt := hδBnd u huθ η (ZFSet.pair_mem_funcRestrict_iff.mpr ⟨huη, huθ⟩)
    exact ZFSet.mem_asymm hδη hηLt
  have hBCEquiv : M.HasModelEquinumerous BC M.modelOmegaTwo.toZFSet :=
    ⟨hBCM, hω2M, ZFSet.funcInv BC θBC.toZFSet isoBC,
      hZF.funcInv_mem hθBCM hBCM hisoBCM,
      hθBCEq ▸ ZFSet.isZFBijection_funcInv hisoBCBij⟩
  have hCBCBij : ZFSet.IsZFBijection C BC (ZFSet.funcRestrict eA' C) := by
    refine ⟨⟨fun z hz ↦ ?_, fun α hα ↦ ?_⟩,
      fun α₁ hα₁ α₂ hα₂ y h1 h2 ↦ heA'.2.1 α₁ (hCSubA' hα₁) α₂ (hCSubA' hα₂) y
        (ZFSet.pair_mem_funcRestrict_iff.mp h1).1 (ZFSet.pair_mem_funcRestrict_iff.mp h2).1,
      fun η hη ↦ ?_⟩
    · obtain ⟨a, _, b, _, rfl⟩ :=
        ZFSet.mem_prod.mp (heA'.1.1 (ZFSet.sep_subset hz))
      obtain ⟨hze, hαC⟩ := ZFSet.pair_mem_funcRestrict_iff.mp hz
      have hbΩ2 := (ZFSet.pair_mem_prod.mp (heA'.1.1 hze)).2
      exact ZFSet.pair_mem_prod.mpr ⟨hαC, ZFSet.mem_sep.mpr
        ⟨hbΩ2, ⟨a, htr.mem_of_mem hCM hαC⟩, hαC, hze⟩⟩
    · obtain ⟨y, hy, hyU⟩ := heA'.1.2 α (hCSubA' hα)
      exact ⟨y, ZFSet.pair_mem_funcRestrict_iff.mpr ⟨hy, hα⟩,
        fun w hw ↦ hyU w (ZFSet.pair_mem_funcRestrict_iff.mp hw).1⟩
    · obtain ⟨_, α, hαC, hαη⟩ := ZFSet.mem_sep.mp hη
      exact ⟨α.1, hαC, ZFSet.pair_mem_funcRestrict_iff.mpr ⟨hαη, hαC⟩⟩
  have hCCard : M.HasModelEquinumerous C M.modelOmegaTwo.toZFSet := by
    obtain ⟨_, _, bBC, hbBCM, hbBC⟩ := hBCEquiv
    exact ⟨hCM, hω2M, ZFSet.funcComp C M.modelOmegaTwo.toZFSet (ZFSet.funcRestrict eA' C) bBC,
      hZF.funcComp_mem hCM hBCM hω2M (hZF.funcRestrict_mem heA'M hCM) hbBCM hCBCBij.1.1,
      ZFSet.isZFBijection_funcComp hCBCBij hbBC⟩
  -- For any `α, β ∈ C`, `liftFn(α) = liftFn(β)`, so `exists_matchingInvolution_of_same_lift`
  -- produces `MatchingInvolution`.
  refine ⟨C, hCM, hCSubA, hCCard, fun α hαC β hβC hαβ ↦ ?_⟩
  have hαA' := hCSubA' hαC
  have hβA' := hCSubA' hβC
  obtain ⟨σα, hσαGr, hσαS, hσαΔ⟩ := hσFamPerm α hαA'
  obtain ⟨σβ, hσβGr, hσβS, hσβΔ⟩ := hσFamPerm β hβA'
  obtain ⟨_, seqα, hαs, hsαξ⟩ := ZFSet.mem_sep.mp hαC
  obtain ⟨_, seqβ, hβs, hsβξ⟩ := ZFSet.mem_sep.mp hβC
  have hseqαS := (ZFSet.pair_mem_prod.mp (hliftFnF.1 hαs)).2
  have hseqβS := (ZFSet.pair_mem_prod.mp (hliftFnF.1 hβs)).2
  have hseqEq : seqα.1 = seqβ.1 := hencSeqInj.2 seqα.1 hseqαS seqβ.1 hseqβS ξ₀ hsαξ hsβξ
  obtain ⟨_, α₁, seq₁, gα, _, _, hαgα, hpEqα, hiffα⟩ := ZFSet.mem_sep.mp (hliftFnR α seqα.1 hαs)
  obtain ⟨eα, eseqα⟩ := ZFSet.pair_injective hpEqα
  obtain ⟨_, β₁, seq₂, gβ, _, _, hβgβ, hpEqβ, hiffβ⟩ := ZFSet.mem_sep.mp (hliftFnR β seqβ.1 hβs)
  obtain ⟨eβ, eseqβ⟩ := ZFSet.pair_injective hpEqβ
  obtain ⟨wgα, _, hwgαU⟩ := hσFamF.2 α hαA'
  have hgαEq : gα.1 = σα.graph :=
    ((hwgαU gα.1 (eα ▸ hαgα)).trans (hwgαU _ (isFunc_pair_zfApp_mem hσFamF hαA')).symm).trans
      hσαGr.symm
  obtain ⟨wgβ, _, hwgβU⟩ := hσFamF.2 β hβA'
  have hgβEq : gβ.1 = σβ.graph :=
    ((hwgβU gβ.1 (eβ ▸ hβgβ)).trans (hwgβU _ (isFunc_pair_zfApp_mem hσFamF hβA')).symm).trans
      hσβGr.symm
  apply exists_matchingInvolution_of_same_lift hM hSFunc hDeltaSys hvDotSupp
    hψΔFunc (hA'SubA hαA') (hA'SubA hβA') hαβ σα σβ hσαS hσαΔ hσβS hσβΔ
  intro l hl
  have hseqαF := mem_funcSpaceIn_iff.mp hseqαS
  obtain ⟨X, hlX, _⟩ := hseqαF.2.2 l hl
  have hXP := (ZFSet.pair_mem_prod.mp (hseqαF.2.1 hlX)).2
  have hXSub := (mem_powersetIn_iff.mp hXP).1
  let vα := ZFSet.zfApp vDot (ZFSet.pair α l)
  let vβ := ZFSet.zfApp vDot (ZFSet.pair β l)
  have hvαMem := isFunc_pair_zfApp_mem hvDotFunc (ZFSet.pair_mem_prod.mpr ⟨hA'SubA hαA', hl⟩)
  have hvβMem := isFunc_pair_zfApp_mem hvDotFunc (ZFSet.pair_mem_prod.mpr ⟨hA'SubA hβA', hl⟩)
  have hvαM : vα ∈ M :=
    (mem_powersetIn_iff.mp (ZFSet.pair_mem_prod.mp (hvDotFunc.1 hvαMem)).2).2
  have hvβM : vβ ∈ M :=
    (mem_powersetIn_iff.mp (ZFSet.pair_mem_prod.mp (hvDotFunc.1 hvβMem)).2).2
  have hvαNice := hvDotNice α (hA'SubA hαA') l hl
  have hvβNice := hvDotNice β (hA'SubA hβA') l hl
  have hLiftαEqX : permLiftName σα.perm vα = X := by
    ext z
    constructor
    · intro hz
      by_cases hp : ∃ c' r', z = ZFSet.pair c' r'
      · obtain ⟨c', r', rfl⟩ := hp
        obtain ⟨c, r, hcr, rfl, rfl⟩ := (pair_mem_permLiftName_iff σα.perm vα c' r').mp hz
        obtain ⟨hcChk, hpP⟩ := ZFSet.pair_mem_prod.mp (hvαNice hcr)
        obtain ⟨q₀, hq₀Eq⟩ := (mem_cohenPSet_iff hZF hω2M).mp hpP
        obtain ⟨n, rfl⟩ := (mem_checkNameOmegaSet_iff c).mp hcChk
        have hcFix : permLiftName σα.perm (ZFSet.checkName ∅ (n : Ordinal.{u}).toZFSet) =
            ZFSet.checkName ∅ (n : Ordinal.{u}).toZFSet :=
          permLiftName_checkName σα.perm _
        have hrFin : permZF σα.perm r ∈ FinCondω := by
          refine ZFSet.mem_sep.mpr
            ⟨(permZF_mem_cohenPSet_iff hZF hω2M σα.perm).mpr hpP, fun β' hβ' ↦ ?_⟩
          rw [hq₀Eq, permZF_toZFSet] at hβ'
          obtain ⟨y, hy⟩ := ZFSet.mem_dom_iff.mp hβ'
          obtain ⟨x, hm, hp⟩ :=
            (CohenCond.mem_toZFSet_iff (p := CohenCond.permLiftCond σα.perm q₀)).mp hy
          obtain ⟨hβEq, _⟩ := ZFSet.pair_injective hp
          rw [CohenCond.mem_permLiftCond_graph] at hm
          obtain ⟨⟨q₁, hq₁Eq, hq₁S⟩, _⟩ :=
            (hasSupport_iff.mp (hvDotSupp α (hA'SubA hαA') l hl)) _ r hcr
          have hq01 : q₁ = q₀ := CohenCond.toZFSet_injective (hq₁Eq.symm.trans hq₀Eq)
          have hxDom : σα.perm.symm x.1 ∈ q₁.dom := hq01.symm ▸ CohenCond.mem_dom_iff.mpr ⟨x.2, hm⟩
          have hV₀ := (hσαS (σα.perm.symm x.1)).mp (hq₁S hxDom)
          rw [σα.perm.apply_symm_apply] at hV₀
          exact hβEq ▸ hV₀Subω hV₀
        rw [hcFix]
        exact (hiffα ⟨l, htr.mem_of_mem hωM hl⟩ ⟨X, htr.mem_of_mem hPBaseM hXP⟩ hl (eseqα ▸ hlX)
          ⟨_, htr.mem_of_mem hChkωM hcChk⟩ ⟨permZF σα.perm r, htr.mem_of_mem hFinCondωM hrFin⟩
          hcChk hrFin).mpr ⟨⟨vα, hvαM⟩,
            ⟨r, htr.mem_of_mem hPM (ZFSet.pair_mem_prod.mp (hvαNice hcr)).2⟩,
            eα ▸ hvαMem, hcr, hgαEq ▸ hq₀Eq ▸ (hPermZFGraph σα q₀ (permZF σα.perm q₀.toZFSet)
              (hq₀Eq ▸ (ZFSet.mem_sep.mp hrFin).1)).mp rfl⟩
      · obtain ⟨a, _, b, _, rfl⟩ :=
          ZFSet.mem_prod.mp (hvαNice ((nonpair_mem_permLiftName_iff σα.perm hp).mp hz))
        exact (hp ⟨a, b, rfl⟩).elim
    · intro hzX
      obtain ⟨c, hcChk, r, hrFin, rfl⟩ := ZFSet.mem_prod.mp (hXSub hzX)
      obtain ⟨v', p, hv'Mem, hcpv', hiff'⟩ :=
        (hiffα ⟨l, htr.mem_of_mem hωM hl⟩ ⟨X, htr.mem_of_mem hPBaseM hXP⟩ hl (eseqα ▸ hlX)
          ⟨c, htr.mem_of_mem hChkωM hcChk⟩ ⟨r, htr.mem_of_mem hFinCondωM hrFin⟩ hcChk hrFin).mp hzX
      obtain ⟨wv, _, hwvU⟩ := hvDotFunc.2 _ (ZFSet.pair_mem_prod.mpr ⟨hA'SubA hαA', hl⟩)
      have hvEq : v'.1 = vα := (hwvU v'.1 (eα ▸ hv'Mem)).trans (hwvU _ hvαMem).symm
      have hpP : p.1 ∈ cohenPSet M := (ZFSet.pair_mem_prod.mp (hvαNice (hvEq ▸ hcpv'))).2
      obtain ⟨q₀, hq₀Eq⟩ := (mem_cohenPSet_iff hZF hω2M).mp hpP
      obtain ⟨n, hnEq⟩ := (mem_checkNameOmegaSet_iff c).mp hcChk
      have hcFix : permLiftName σα.perm c = c := by
        rw [hnEq]; exact permLiftName_checkName σα.perm _
      have hrEq : r = permZF σα.perm q₀.toZFSet :=
        (hPermZFGraph σα q₀ r (ZFSet.mem_sep.mp hrFin).1).mpr (hgαEq ▸ hq₀Eq ▸ hiff')
      exact (pair_mem_permLiftName_iff σα.perm vα c r).mpr
        ⟨c, p.1, hvEq ▸ hcpv', hcFix.symm, hq₀Eq ▸ hrEq⟩
  have hLiftβEqX : permLiftName σβ.perm vβ = X := by
    have hlXβ : ZFSet.pair l X ∈ seq₂.1 := eseqβ ▸ hseqEq ▸ hlX
    ext z
    constructor
    · intro hz
      by_cases hp : ∃ c' r', z = ZFSet.pair c' r'
      · obtain ⟨c', r', rfl⟩ := hp
        obtain ⟨c, r, hcr, rfl, rfl⟩ := (pair_mem_permLiftName_iff σβ.perm vβ c' r').mp hz
        obtain ⟨hcChk, hpP⟩ := ZFSet.pair_mem_prod.mp (hvβNice hcr)
        obtain ⟨q₀, hq₀Eq⟩ := (mem_cohenPSet_iff hZF hω2M).mp hpP
        obtain ⟨n, rfl⟩ := (mem_checkNameOmegaSet_iff c).mp hcChk
        have hcFix : permLiftName σβ.perm (ZFSet.checkName ∅ (n : Ordinal.{u}).toZFSet) =
            ZFSet.checkName ∅ (n : Ordinal.{u}).toZFSet :=
          permLiftName_checkName σβ.perm _
        have hrFin : permZF σβ.perm r ∈ FinCondω := by
          refine ZFSet.mem_sep.mpr
            ⟨(permZF_mem_cohenPSet_iff hZF hω2M σβ.perm).mpr hpP, fun β' hβ' ↦ ?_⟩
          rw [hq₀Eq, permZF_toZFSet] at hβ'
          obtain ⟨y, hy⟩ := ZFSet.mem_dom_iff.mp hβ'
          obtain ⟨x, hm, hp⟩ :=
            (CohenCond.mem_toZFSet_iff (p := CohenCond.permLiftCond σβ.perm q₀)).mp hy
          obtain ⟨hβEq, _⟩ := ZFSet.pair_injective hp
          rw [CohenCond.mem_permLiftCond_graph] at hm
          obtain ⟨⟨q₁, hq₁Eq, hq₁S⟩, _⟩ :=
            (hasSupport_iff.mp (hvDotSupp β (hA'SubA hβA') l hl)) _ r hcr
          have hq01 : q₁ = q₀ := CohenCond.toZFSet_injective (hq₁Eq.symm.trans hq₀Eq)
          have hxDom : σβ.perm.symm x.1 ∈ q₁.dom := hq01.symm ▸ CohenCond.mem_dom_iff.mpr ⟨x.2, hm⟩
          have hV₀ := (hσβS (σβ.perm.symm x.1)).mp (hq₁S hxDom)
          rw [σβ.perm.apply_symm_apply] at hV₀
          exact hβEq ▸ hV₀Subω hV₀
        rw [hcFix]
        exact (hiffβ ⟨l, htr.mem_of_mem hωM hl⟩ ⟨X, htr.mem_of_mem hPBaseM hXP⟩ hl hlXβ
          ⟨_, htr.mem_of_mem hChkωM hcChk⟩ ⟨permZF σβ.perm r, htr.mem_of_mem hFinCondωM hrFin⟩
          hcChk hrFin).mpr ⟨⟨vβ, hvβM⟩,
            ⟨r, htr.mem_of_mem hPM (ZFSet.pair_mem_prod.mp (hvβNice hcr)).2⟩,
            eβ ▸ hvβMem, hcr, hgβEq ▸ hq₀Eq ▸ (hPermZFGraph σβ q₀ (permZF σβ.perm q₀.toZFSet)
              (hq₀Eq ▸ (ZFSet.mem_sep.mp hrFin).1)).mp rfl⟩
      · obtain ⟨a, _, b, _, rfl⟩ :=
          ZFSet.mem_prod.mp (hvβNice ((nonpair_mem_permLiftName_iff σβ.perm hp).mp hz))
        exact (hp ⟨a, b, rfl⟩).elim
    · intro hzX
      obtain ⟨c, hcChk, r, hrFin, rfl⟩ := ZFSet.mem_prod.mp (hXSub hzX)
      obtain ⟨v', p, hv'Mem, hcpv', hiff'⟩ :=
        (hiffβ ⟨l, htr.mem_of_mem hωM hl⟩ ⟨X, htr.mem_of_mem hPBaseM hXP⟩ hl hlXβ
          ⟨c, htr.mem_of_mem hChkωM hcChk⟩ ⟨r, htr.mem_of_mem hFinCondωM hrFin⟩ hcChk hrFin).mp hzX
      obtain ⟨wv, _, hwvU⟩ := hvDotFunc.2 _ (ZFSet.pair_mem_prod.mpr ⟨hA'SubA hβA', hl⟩)
      have hvEq : v'.1 = vβ := (hwvU v'.1 (eβ ▸ hv'Mem)).trans (hwvU _ hvβMem).symm
      have hpP : p.1 ∈ cohenPSet M := (ZFSet.pair_mem_prod.mp (hvβNice (hvEq ▸ hcpv'))).2
      obtain ⟨q₀, hq₀Eq⟩ := (mem_cohenPSet_iff hZF hω2M).mp hpP
      obtain ⟨n, hnEq⟩ := (mem_checkNameOmegaSet_iff c).mp hcChk
      have hcFix : permLiftName σβ.perm c = c := by
        rw [hnEq]; exact permLiftName_checkName σβ.perm _
      have hrEq : r = permZF σβ.perm q₀.toZFSet :=
        (hPermZFGraph σβ q₀ r (ZFSet.mem_sep.mp hrFin).1).mpr (hgβEq ▸ hq₀Eq ▸ hiff')
      exact (pair_mem_permLiftName_iff σβ.perm vβ c r).mpr
        ⟨c, p.1, hvEq ▸ hcpv', hcFix.symm, hq₀Eq ▸ hrEq⟩
  exact hLiftαEqX.trans hLiftβEqX.symm

end InvolutionFamily

end Papers.arxiv_2412_11191

end

