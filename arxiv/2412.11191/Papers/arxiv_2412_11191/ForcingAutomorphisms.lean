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

public import PaperLib.SetTheory.IteratedProperForcing.ForcingProps

/-!
# General Forcing Automorphisms and the Permutation Lemma

This module proves the general **Permutation Lemma** (`\label{permutation}`, `[Jech, Lemma 14.37]`)
for arbitrary internal forcing preorders `(pSet, leSet, one)` and arbitrary internal forcing
automorphisms `π : pSet → pSet` inside any transitive $\mathrm{ZF}$-model `M : ZFClass.{u}`
(`arXiv:2412.11191`, Section 2.5):

1. `IsForcingAut pSet leSet π`: internal bijection `π : pSet → pSet` preserving `leSet` in both
   directions, closed under converse `ZFSet.pfaIv pSet pSet π`.
2. `forcingAutLiftName pSet π`: well-founded recursive extension of `π` to arbitrary forcing names,
   fixing check names when `forcingAutAction pSet π one = one` and preserving membership in `M`.
3. `pfaForces_forcingAutAction_iff` & `pfaForces_forcingAutLiftName_iff`: for any bounded
   `Language.set` formula $\varphi$, $p \Vdash^* \varphi(\dot{x}_1, \dots, \dot{x}_n)$ iff
   $\pi(p) \Vdash^* \varphi(\pi^{\dot{\mathbb{P}}}(\dot{x}_1), \dots,
   \pi^{\dot{\mathbb{P}}}(\dot{x}_n))$.
-/

public section

open FirstOrder FirstOrder.Language Set ZFClass

namespace Papers.arxiv_2412_11191

section ForcingAutomorphisms

universe u

/-- Predicate asserting that `π` is an internal order-automorphism graph of `(pSet, leSet)`. -/
@[expose] def IsForcingAut (pSet leSet π : ZFSet.{u}) : Prop :=
  ZFSet.IsZFBijection pSet pSet π ∧
    ∀ q ∈ pSet, ∀ p ∈ pSet,
      ZFSet.pair q p ∈ leSet ↔ ZFSet.pair (ZFSet.zfApp π q) (ZFSet.zfApp π p) ∈ leSet

/-- Pointwise extension of a forcing poset bijection graph `π : pSet → pSet`, acting identically
outside `pSet`. -/
noncomputable def forcingAutAction (pSet π z : ZFSet.{u}) : ZFSet.{u} := by
  classical
  exact if z ∈ pSet then ZFSet.zfApp π z else z

@[simp]
theorem forcingAutAction_of_mem {pSet π z : ZFSet.{u}} (hz : z ∈ pSet) :
    forcingAutAction pSet π z = ZFSet.zfApp π z := by
  classical
  simp [forcingAutAction, hz]

@[simp]
theorem forcingAutAction_of_notMem {pSet π z : ZFSet.{u}} (hz : z ∉ pSet) :
    forcingAutAction pSet π z = z := by
  classical
  simp [forcingAutAction, hz]

theorem forcingAutAction_mem_iff {pSet π z : ZFSet.{u}}
    (hBij : ZFSet.IsZFBijection pSet pSet π) :
    forcingAutAction pSet π z ∈ pSet ↔ z ∈ pSet := by
  by_cases hz : z ∈ pSet
  · rw [forcingAutAction_of_mem hz]
    have hdm : z ∈ ZFSet.pfaDm π := (ZFSet.isFunc_iff_partialFunc.mp hBij.1).2.1.symm ▸ hz
    have happ := (ZFSet.pair_mem_prod.mp (hBij.1.1 (ZFSet.pair_zfApp_mem hdm))).2
    exact ⟨fun _ ↦ hz, fun _ ↦ happ⟩
  · rw [forcingAutAction_of_notMem hz]

theorem forcingAutAction_inv_left {pSet π : ZFSet.{u}}
    (hBij : ZFSet.IsZFBijection pSet pSet π) (z : ZFSet.{u}) :
    forcingAutAction pSet (ZFSet.pfaIv pSet pSet π) (forcingAutAction pSet π z) = z := by
  by_cases hz : z ∈ pSet
  · rw [forcingAutAction_of_mem hz]
    have hdm : z ∈ ZFSet.pfaDm π := (ZFSet.isFunc_iff_partialFunc.mp hBij.1).2.1.symm ▸ hz
    have hpair : ZFSet.pair z (ZFSet.zfApp π z) ∈ π := ZFSet.pair_zfApp_mem hdm
    have hw : ZFSet.zfApp π z ∈ pSet := (ZFSet.pair_mem_prod.mp (hBij.1.1 hpair)).2
    rw [forcingAutAction_of_mem hw]
    exact ZFSet.zfApp_eq_of_pair_mem (ZFSet.pfaIv_isZFBij hBij).1.isZFPartialFunc
      (ZFSet.pair_mem_zfInv_iff.mpr ⟨hw, hz, hpair⟩)
  · rw [forcingAutAction_of_notMem hz, forcingAutAction_of_notMem hz]

theorem forcingAutAction_inv_right {pSet π : ZFSet.{u}}
    (hBij : ZFSet.IsZFBijection pSet pSet π) (z : ZFSet.{u}) :
    forcingAutAction pSet π (forcingAutAction pSet (ZFSet.pfaIv pSet pSet π) z) = z := by
  by_cases hz : z ∈ pSet
  · have hBijInv := ZFSet.pfaIv_isZFBij hBij
    rw [forcingAutAction_of_mem hz]
    have hdm : z ∈ ZFSet.pfaDm (ZFSet.pfaIv pSet pSet π) :=
      (ZFSet.isFunc_iff_partialFunc.mp hBijInv.1).2.1.symm ▸ hz
    have hpairInv : ZFSet.pair z (ZFSet.zfApp (ZFSet.pfaIv pSet pSet π) z) ∈
        ZFSet.pfaIv pSet pSet π :=
      ZFSet.pair_zfApp_mem hdm
    obtain ⟨_, hpre, hpair⟩ := ZFSet.pair_mem_zfInv_iff.mp hpairInv
    rw [forcingAutAction_of_mem hpre]
    exact ZFSet.zfApp_eq_of_pair_mem hBij.1.isZFPartialFunc hpair
  · rw [forcingAutAction_of_notMem hz, forcingAutAction_of_notMem hz]

theorem IsForcingAut.inv {pSet leSet π : ZFSet.{u}} (hAut : IsForcingAut pSet leSet π) :
    IsForcingAut pSet leSet (ZFSet.pfaIv pSet pSet π) := by
  have hBijInv := ZFSet.pfaIv_isZFBij hAut.1
  refine ⟨hBijInv, fun q hq p hp ↦ ?_⟩
  let q' := ZFSet.zfApp (ZFSet.pfaIv pSet pSet π) q
  let p' := ZFSet.zfApp (ZFSet.pfaIv pSet pSet π) p
  have hq' : q' ∈ pSet := by
    have h1 := forcingAutAction_mem_iff hBijInv (z := q) |>.mpr hq
    rwa [forcingAutAction_of_mem hq] at h1
  have hp' : p' ∈ pSet := by
    have h1 := forcingAutAction_mem_iff hBijInv (z := p) |>.mpr hp
    rwa [forcingAutAction_of_mem hp] at h1
  have hqq' : ZFSet.zfApp π q' = q := by
    have h1 := forcingAutAction_inv_right hAut.1 q
    rwa [forcingAutAction_of_mem hq, forcingAutAction_of_mem hq'] at h1
  have hpp' : ZFSet.zfApp π p' = p := by
    have h1 := forcingAutAction_inv_right hAut.1 p
    rwa [forcingAutAction_of_mem hp, forcingAutAction_of_mem hp'] at h1
  exact (hAut.2 q' hq' p' hp' |>.trans (by rw [hqq', hpp'])).symm

theorem forcingAutAction_le_iff {pSet leSet π q p : ZFSet.{u}}
    (hAut : IsForcingAut pSet leSet π) (hq : q ∈ pSet) (hp : p ∈ pSet) :
    ZFSet.pair (forcingAutAction pSet π q) (forcingAutAction pSet π p) ∈ leSet ↔
      ZFSet.pair q p ∈ leSet := by
  rw [forcingAutAction_of_mem hq, forcingAutAction_of_mem hp]
  exact (hAut.2 q hq p hp).symm

private noncomputable def forcingAutLiftNameElem (pSet π : ZFSet.{u})
    (x : ZFSet.{u}) (ih : ∀ y, ZFSet.rank y < ZFSet.rank x → ZFSet.{u}) (z : x) : ZFSet.{u} := by
  classical
  exact if h : ∃ y p, z.1 = ZFSet.pair y p then
    let y := Classical.choose h
    let p := Classical.choose (Classical.choose_spec h)
    have hEq : z.1 = ZFSet.pair y p := Classical.choose_spec (Classical.choose_spec h)
    {ZFSet.pair (ih y (ZFSet.rank_lt_of_pair_mem (hEq ▸ z.2))) (forcingAutAction pSet π p)}
  else {z.1}

private theorem forcingAutLiftNameElem_of_pair (pSet π : ZFSet.{u})
    (x : ZFSet.{u}) (ih : ∀ y, ZFSet.rank y < ZFSet.rank x → ZFSet.{u})
    {y p : ZFSet.{u}} (hmem : ZFSet.pair y p ∈ x) :
    forcingAutLiftNameElem pSet π x ih ⟨ZFSet.pair y p, hmem⟩ =
      {ZFSet.pair (ih y (ZFSet.rank_lt_of_pair_mem hmem)) (forcingAutAction pSet π p)} := by
  classical
  have h : ∃ y' p', (⟨ZFSet.pair y p, hmem⟩ : x).1 = ZFSet.pair y' p' := ⟨y, p, rfl⟩
  simp only [forcingAutLiftNameElem, h, ↓reduceDIte]
  have hEq : ZFSet.pair y p =
      ZFSet.pair (Classical.choose h) (Classical.choose (Classical.choose_spec h)) :=
    Classical.choose_spec (Classical.choose_spec h)
  have hy' := (ZFSet.pair_injective hEq).1
  have hp' := (ZFSet.pair_injective hEq).2
  have h1 : ih (Classical.choose h) (ZFSet.rank_lt_of_pair_mem (hEq ▸ hmem)) =
      ih y (ZFSet.rank_lt_of_pair_mem hmem) := by
    congr 1; exact hy'.symm
  rw [h1, ← hp']

private theorem forcingAutLiftNameElem_of_not_pair (pSet π : ZFSet.{u})
    (x : ZFSet.{u}) (ih : ∀ y, ZFSet.rank y < ZFSet.rank x → ZFSet.{u})
    (z : x) (h : ¬ ∃ y p, z.1 = ZFSet.pair y p) :
    forcingAutLiftNameElem pSet π x ih z = {z.1} := by
  classical
  simp [forcingAutLiftNameElem, h]

private noncomputable def forcingAutLiftNameStep (pSet π : ZFSet.{u})
    (x : ZFSet.{u}) (ih : ∀ y, ZFSet.rank y < ZFSet.rank x → ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.iUnion (forcingAutLiftNameElem pSet π x ih)

/-- Well-founded recursive lift $\pi^{\dot{\mathbb{P}}}(\dot{x}) =
\{(\pi^{\dot{\mathbb{P}}}(\dot{y}), \pi(p)) \mid (\dot{y}, p) \in \dot{x}\}$ of a forcing
automorphism graph `π : pSet → pSet` (`[Jech, p. 221]`). -/
noncomputable def forcingAutLiftName (pSet π : ZFSet.{u}) : ZFSet.{u} → ZFSet.{u} :=
  WellFounded.fix (InvImage.wf ZFSet.rank wellFounded_lt) (forcingAutLiftNameStep pSet π)

theorem pair_mem_forcingAutLiftName_iff (pSet π x y' p' : ZFSet.{u}) :
    ZFSet.pair y' p' ∈ forcingAutLiftName pSet π x ↔
      ∃ y p, ZFSet.pair y p ∈ x ∧ y' = forcingAutLiftName pSet π y ∧
        p' = forcingAutAction pSet π p := by
  classical
  have hfix : forcingAutLiftName pSet π x =
      forcingAutLiftNameStep pSet π x (fun y _ ↦ forcingAutLiftName pSet π y) :=
    WellFounded.fix_eq (InvImage.wf ZFSet.rank wellFounded_lt)
      (forcingAutLiftNameStep pSet π) x
  rw [hfix, forcingAutLiftNameStep, ZFSet.mem_iUnion]
  constructor
  · rintro ⟨⟨z, hzx⟩, hz⟩
    by_cases hp : ∃ y p, z = ZFSet.pair y p
    · obtain ⟨y, p, rfl⟩ := hp
      rw [forcingAutLiftNameElem_of_pair, ZFSet.mem_singleton] at hz
      obtain ⟨hyEq, hpEq⟩ := ZFSet.pair_injective hz
      exact ⟨y, p, hzx, hyEq, hpEq⟩
    · rw [forcingAutLiftNameElem_of_not_pair _ _ _ _ _ hp, ZFSet.mem_singleton] at hz
      exact (hp ⟨y', p', hz.symm⟩).elim
  · rintro ⟨y, p, hmem, rfl, rfl⟩
    refine ⟨⟨ZFSet.pair y p, hmem⟩, ?_⟩
    rw [forcingAutLiftNameElem_of_pair, ZFSet.mem_singleton]

theorem nonpair_mem_forcingAutLiftName_iff (pSet π : ZFSet.{u})
    {x z : ZFSet.{u}} (hnp : ¬ ∃ y p, z = ZFSet.pair y p) :
    z ∈ forcingAutLiftName pSet π x ↔ z ∈ x := by
  classical
  have hfix : forcingAutLiftName pSet π x =
      forcingAutLiftNameStep pSet π x (fun y _ ↦ forcingAutLiftName pSet π y) :=
    WellFounded.fix_eq (InvImage.wf ZFSet.rank wellFounded_lt)
      (forcingAutLiftNameStep pSet π) x
  rw [hfix, forcingAutLiftNameStep, ZFSet.mem_iUnion]
  constructor
  · rintro ⟨⟨w, hwx⟩, hw⟩
    by_cases hp : ∃ y p, w = ZFSet.pair y p
    · obtain ⟨y, p, rfl⟩ := hp
      rw [forcingAutLiftNameElem_of_pair, ZFSet.mem_singleton] at hw
      exact (hnp ⟨_, _, hw⟩).elim
    · rw [forcingAutLiftNameElem_of_not_pair _ _ _ _ _ hp, ZFSet.mem_singleton] at hw
      rwa [hw]
  · intro hzx
    refine ⟨⟨z, hzx⟩, ?_⟩
    rw [forcingAutLiftNameElem_of_not_pair _ _ _ _ _ hnp, ZFSet.mem_singleton]

theorem forcingAutLiftName_inv_left {pSet π : ZFSet.{u}}
    (hBij : ZFSet.IsZFBijection pSet pSet π) (x : ZFSet.{u}) :
    forcingAutLiftName pSet (ZFSet.pfaIv pSet pSet π)
      (forcingAutLiftName pSet π x) = x := by
  classical
  induction x using (InvImage.wf ZFSet.rank wellFounded_lt).induction with
  | h x ih =>
    ext z
    by_cases hp : ∃ y p, z = ZFSet.pair y p
    · obtain ⟨y, p, rfl⟩ := hp
      rw [pair_mem_forcingAutLiftName_iff]
      constructor
      · rintro ⟨y', p', hmem', hyEq, hpEq⟩
        obtain ⟨y₀, p₀, hmem₀, rfl, rfl⟩ :=
          (pair_mem_forcingAutLiftName_iff pSet π x y' p').mp hmem'
        rw [ih y₀ (ZFSet.rank_lt_of_pair_mem hmem₀)] at hyEq
        rw [forcingAutAction_inv_left hBij] at hpEq
        rwa [hyEq, hpEq]
      · intro hzx
        refine ⟨forcingAutLiftName pSet π y, forcingAutAction pSet π p,
          (pair_mem_forcingAutLiftName_iff pSet π x _ _).mpr ⟨y, p, hzx, rfl, rfl⟩, ?_, ?_⟩
        · exact (ih y (ZFSet.rank_lt_of_pair_mem hzx)).symm
        · exact (forcingAutAction_inv_left hBij p).symm
    · rw [nonpair_mem_forcingAutLiftName_iff pSet (ZFSet.pfaIv pSet pSet π) hp,
        nonpair_mem_forcingAutLiftName_iff pSet π hp]

theorem forcingAutLiftName_inv_right {pSet π : ZFSet.{u}}
    (hBij : ZFSet.IsZFBijection pSet pSet π) (x : ZFSet.{u}) :
    forcingAutLiftName pSet π
      (forcingAutLiftName pSet (ZFSet.pfaIv pSet pSet π) x) = x := by
  classical
  induction x using (InvImage.wf ZFSet.rank wellFounded_lt).induction with
  | h x ih =>
    ext z
    by_cases hp : ∃ y p, z = ZFSet.pair y p
    · obtain ⟨y, p, rfl⟩ := hp
      rw [pair_mem_forcingAutLiftName_iff]
      constructor
      · rintro ⟨y', p', hmem', hyEq, hpEq⟩
        obtain ⟨y₀, p₀, hmem₀, rfl, rfl⟩ :=
          (pair_mem_forcingAutLiftName_iff pSet (ZFSet.pfaIv pSet pSet π) x y' p').mp hmem'
        rw [ih y₀ (ZFSet.rank_lt_of_pair_mem hmem₀)] at hyEq
        rw [forcingAutAction_inv_right hBij] at hpEq
        rwa [hyEq, hpEq]
      · intro hzx
        refine ⟨forcingAutLiftName pSet (ZFSet.pfaIv pSet pSet π) y,
          forcingAutAction pSet (ZFSet.pfaIv pSet pSet π) p,
          (pair_mem_forcingAutLiftName_iff pSet (ZFSet.pfaIv pSet pSet π) x _ _).mpr
            ⟨y, p, hzx, rfl, rfl⟩, ?_, ?_⟩
        · exact (ih y (ZFSet.rank_lt_of_pair_mem hzx)).symm
        · exact (forcingAutAction_inv_right hBij p).symm
    · rw [nonpair_mem_forcingAutLiftName_iff pSet π hp,
        nonpair_mem_forcingAutLiftName_iff pSet (ZFSet.pfaIv pSet pSet π) hp]

theorem forcingAutLiftName_checkName {pSet π one : ZFSet.{u}}
    (hone : forcingAutAction pSet π one = one) (z : ZFSet.{u}) :
    forcingAutLiftName pSet π (ZFSet.checkName one z) = ZFSet.checkName one z := by
  induction z using (InvImage.wf ZFSet.rank wellFounded_lt).induction with
  | h z ih =>
    ext w
    rw [ZFSet.pfa_mem_check_iff]
    constructor
    · intro hw
      have hfix : forcingAutLiftName pSet π (ZFSet.checkName one z) =
          forcingAutLiftNameStep pSet π (ZFSet.checkName one z)
            (fun y _ ↦ forcingAutLiftName pSet π y) :=
        WellFounded.fix_eq (InvImage.wf ZFSet.rank wellFounded_lt)
          (forcingAutLiftNameStep pSet π) (ZFSet.checkName one z)
      rw [hfix, forcingAutLiftNameStep, ZFSet.mem_iUnion] at hw
      obtain ⟨⟨u, hu⟩, hsing⟩ := hw
      obtain ⟨y, hyz, rfl⟩ := ZFSet.pfa_mem_check_iff.mp hu
      rw [forcingAutLiftNameElem_of_pair, ZFSet.mem_singleton, hone,
        ih y (ZFSet.rank_lt_of_mem hyz)] at hsing
      exact ⟨y, hyz, hsing⟩
    · rintro ⟨y, hyz, rfl⟩
      have hu : ZFSet.pair (ZFSet.checkName one y) one ∈ ZFSet.checkName one z :=
        ZFSet.pfa_mem_check_iff.mpr ⟨y, hyz, rfl⟩
      have h1 := (pair_mem_forcingAutLiftName_iff pSet π (ZFSet.checkName one z)
        (forcingAutLiftName pSet π (ZFSet.checkName one y))
        (forcingAutAction pSet π one)).mpr ⟨ZFSet.checkName one y, one, hu, rfl, rfl⟩
      simpa [hone, ih y (ZFSet.rank_lt_of_mem hyz)] using h1

/-- Any internal bijection `π : pSet → pSet` in `M` maps `M`-names to `M`-names under
`forcingAutLiftName pSet π`. -/
theorem forcingAutLiftName_mem {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet π x : ZFSet.{u}} (hpSet : pSet ∈ M) (hπM : π ∈ M)
    (hBij : ZFSet.IsZFBijection pSet pSet π) (hxM : x ∈ M) :
    forcingAutLiftName pSet π x ∈ M := by
  let htr := hM.isTransitiveClass
  let hrud := hM.isRudimentaryClosed
  let S : ZFSet.{u} := ZFSet.trcl ({x} : ZFSet.{u})
  have hSM : S ∈ M := hM.trcl_mem (hrud.singleton_mem hxM)
  have hxS : x ∈ S := ZFSet.subset_trcl _ (ZFSet.mem_singleton.mpr rfl)
  have hSsub : ∀ y ∈ S, y ⊆ S := fun y hy z hzy ↦
    (ZFSet.isTransitive_trcl ({x} : ZFSet.{u})).mem_trans hzy hy
  have huS_of_pair : ∀ y ∈ S, ∀ u p, ZFSet.pair u p ∈ y → u ∈ S := fun y hy u p hup ↦ by
    have hpairS : ZFSet.pair u p ∈ S := hSsub y hy hup
    have hsingS : ({u} : ZFSet.{u}) ∈ S :=
      hSsub _ hpairS (by rw [ZFSet.pair]; exact ZFSet.mem_insert _ _)
    exact hSsub _ hsingS (ZFSet.mem_singleton.mpr rfl)
  let E : ZFSet.{u} := (S.prod S).sep fun w ↦
    ∃ a b : ZFSet.{u}, w = ZFSet.pair a b ∧
      (a ∈ b ∨ ∃ c d : M, a ∈ c.1 ∧ c.1 ∈ d.1 ∧ d.1 ∈ b)
  have hEM : E ∈ M :=
    (ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨fun ⟨a, b, hw, hab⟩ ↦
          ⟨⟨a, pfa_pairL_mem htr (hw ▸ (xs 0).2)⟩, ⟨b, pfa_pairR_mem htr (hw ▸ (xs 0).2)⟩,
            hw, hab⟩,
        fun ⟨a, b, hw, hab⟩ ↦ ⟨a.1, b.1, hw, hab⟩⟩) <|
      ModelDef.ex (ModelDef.ex <|
        ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and
          ((ModelDef.of_mem 1 0).or <|
            ModelDef.ex (ModelDef.ex <|
              (ModelDef.of_mem 3 1).and <|
                (ModelDef.of_mem 1 0).and (ModelDef.of_mem 0 2))))).sep_mem
      htr hM.satisfiesComprehension (hrud.prod_mem hSM hSM)
  have hEiff : ∀ a b, ZFSet.pair a b ∈ E ↔
      a ∈ S ∧ b ∈ S ∧ (a ∈ b ∨ ∃ c d : ZFSet.{u}, a ∈ c ∧ c ∈ d ∧ d ∈ b) := fun a b ↦ by
    simp only [E, ZFSet.mem_sep, ZFSet.pair_mem_prod]
    constructor
    · rintro ⟨⟨h1, h2⟩, a', b', hEq, hab⟩
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
      exact ⟨h1, h2, hab.imp id fun ⟨c, d, hc1, hc2, hc3⟩ ↦ ⟨c.1, d.1, hc1, hc2, hc3⟩⟩
    · rintro ⟨h1, h2, hab⟩
      refine ⟨⟨h1, h2⟩, a, b, rfl, hab.imp id fun ⟨c, d, hc1, hc2, hc3⟩ ↦ ?_⟩
      have hbM : b ∈ M := htr.mem_of_mem hSM h2
      have hdM : d ∈ M := htr.mem_of_mem hbM hc3
      exact ⟨⟨c, htr.mem_of_mem hdM hc2⟩, ⟨d, hdM⟩, hc1, hc2, hc3⟩
  have hwf : IsModelWellFounded M S E :=
    isModelWellFounded_of_wellFounded M <|
      Subrelation.wf (r := InvImage (· < ·) (fun z : S ↦ z.1.rank))
        (fun h ↦ by
          rcases ((hEiff _ _).mp h).2.2 with hab | ⟨c, d, h1, h2, h3⟩
          · exact ZFSet.rank_lt_of_mem hab
          · exact (ZFSet.rank_lt_of_mem h1).trans
              ((ZFSet.rank_lt_of_mem h2).trans (ZFSet.rank_lt_of_mem h3)))
        (InvImage.wf _ wellFounded_lt)
  let G : M → M → M → Prop := fun a h y ↦
    ∀ z : M, z.1 ∈ y.1 ↔
      (∃ u p v q : M, ZFSet.pair u.1 p.1 ∈ a.1 ∧ ZFSet.pair u.1 v.1 ∈ h.1 ∧
        (ZFSet.pair p.1 q.1 ∈ π ∨ (p.1 ∉ pSet ∧ q.1 = p.1)) ∧
        z.1 = ZFSet.pair v.1 q.1) ∨
      (z.1 ∈ a.1 ∧ ¬ ∃ u p : M, z.1 = ZFSet.pair u.1 p.1)
  have hG : ModelDef M 3 fun xs ↦ G (xs 0) (xs 1) (xs 2) :=
    ModelDef.congr (fun xs ↦ by
      simp only [G, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      refine forall_congr' fun z ↦ iff_congr Iff.rfl (or_congr ?_ Iff.rfl)
      constructor
      · rintro ⟨u, p, v, q, hup, huv, hpq, hz⟩
        exact ⟨u, p, v, q, ⟨⟨_, hrud.pair_mem u.2 p.2⟩, rfl, hup⟩,
          ⟨⟨_, hrud.pair_mem u.2 v.2⟩, rfl, huv⟩,
          hpq.imp id fun ⟨h1, h2⟩ ↦ ⟨h1, Subtype.ext h2⟩, hz⟩
      · rintro ⟨u, p, v, q, ⟨up, hupEq, hup⟩, ⟨uv, huvEq, huv⟩, hpq, hz⟩
        rw [hupEq] at hup; rw [huvEq] at huv
        exact ⟨u, p, v, q, hup, huv,
          hpq.imp id fun ⟨h1, h2⟩ ↦ ⟨h1, congrArg Subtype.val h2⟩, hz⟩) <|
      ModelDef.all <| (ModelDef.of_mem 0 3).iff <|
        (ModelDef.ex <| ModelDef.ex <| ModelDef.ex <| ModelDef.ex <|
          (ModelDef.ex <| ((uDef_isPair.toModelDef htr).relabel ![4, 3, 0]).and
            (ModelDef.of_mem 0 6)).and <|
          (ModelDef.ex <| ((uDef_isPair.toModelDef htr).relabel ![4, 2, 0]).and
            (ModelDef.of_mem 0 7)).and <|
          ((mDef_pairMem_const htr ⟨π, hπM⟩ 2 0).or <|
            ((ModelDef.of_mem_const 2 ⟨pSet, hpSet⟩).not.and (ModelDef.of_eq 0 2))).and <|
          ((uDef_isPair.toModelDef htr).relabel ![1, 0, 4])).or <|
        ((ModelDef.of_mem 0 1).and <|
          (ModelDef.ex <| ModelDef.ex <|
            ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2])).not)
  have hstep_mem : ∀ a : M, a.1 ∈ S → ∀ h : M, ∃ y : M, G a h y := fun a _ h ↦ by
    let B : ZFSet.{u} :=
      a.1 ∪ ((ZFSet.pfaRn h.1).prod (ZFSet.pfaRn π ∪ ZFSet.trcl a.1))
    have hBM : B ∈ M := hrud.union_mem a.2 (hrud.prod_mem (hM.zfRan_mem h.2)
      (hrud.union_mem (hM.zfRan_mem hπM) (hM.trcl_mem a.2)))
    let y : ZFSet.{u} := B.sep fun z ↦
      (∃ u p v q : M, ZFSet.pair u.1 p.1 ∈ a.1 ∧ ZFSet.pair u.1 v.1 ∈ h.1 ∧
        (ZFSet.pair p.1 q.1 ∈ π ∨ (p.1 ∉ pSet ∧ q.1 = p.1)) ∧
        z = ZFSet.pair v.1 q.1) ∨
      (z ∈ a.1 ∧ ¬ ∃ u p : M, z = ZFSet.pair u.1 p.1)
    have hyM : y ∈ M :=
      (ModelDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        refine or_congr ?_ Iff.rfl
        constructor
        · rintro ⟨u, p, v, q, hup, huv, hpq, hz⟩
          exact ⟨u, p, v, q, ⟨⟨_, hrud.pair_mem u.2 p.2⟩, rfl, hup⟩,
            ⟨⟨_, hrud.pair_mem u.2 v.2⟩, rfl, huv⟩,
            hpq.imp id fun ⟨h1, h2⟩ ↦ ⟨h1, Subtype.ext h2⟩, hz⟩
        · rintro ⟨u, p, v, q, ⟨up, hupEq, hup⟩, ⟨uv, huvEq, huv⟩, hpq, hz⟩
          rw [hupEq] at hup; rw [huvEq] at huv
          exact ⟨u, p, v, q, hup, huv,
            hpq.imp id fun ⟨h1, h2⟩ ↦ ⟨h1, congrArg Subtype.val h2⟩, hz⟩) <|
        (ModelDef.ex <| ModelDef.ex <| ModelDef.ex <| ModelDef.ex <|
          (ModelDef.ex <| ((uDef_isPair.toModelDef htr).relabel ![4, 3, 0]).and
            (ModelDef.of_mem_const 0 a)).and <|
          (ModelDef.ex <| ((uDef_isPair.toModelDef htr).relabel ![4, 2, 0]).and
            (ModelDef.of_mem_const 0 h)).and <|
          ((mDef_pairMem_const htr ⟨π, hπM⟩ 2 0).or <|
            ((ModelDef.of_mem_const 2 ⟨pSet, hpSet⟩).not.and (ModelDef.of_eq 0 2))).and <|
          ((uDef_isPair.toModelDef htr).relabel ![1, 0, 4])).or <|
        ((ModelDef.of_mem_const 0 a).and <|
          (ModelDef.ex <| ModelDef.ex <|
            ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2])).not)).sep_mem
        htr hM.satisfiesComprehension hBM
    refine ⟨⟨y, hyM⟩, fun z ↦ ?_⟩
    rw [ZFSet.mem_sep]
    refine ⟨fun hz ↦ hz.2, fun hcond ↦ ⟨?_, hcond⟩⟩
    rcases hcond with ⟨u, p, v, q, hup, huv, hpq | ⟨_, hqp⟩, hzEq⟩ | ⟨hza, _⟩
    · exact ZFSet.mem_union.mpr (.inr (hzEq ▸ ZFSet.pair_mem_prod.mpr
        ⟨ZFSet.pfa_mem_ran_i.mpr ⟨u.1, huv⟩,
          ZFSet.mem_union.mpr (.inl (ZFSet.pfa_mem_ran_i.mpr ⟨p.1, hpq⟩))⟩))
    · have hp_tc : p.1 ∈ ZFSet.trcl a.1 :=
        pfa_pairR_mem (ZFSet.isTransitive_trcl a.1) (ZFSet.subset_trcl a.1 hup)
      exact ZFSet.mem_union.mpr (.inr (hzEq ▸ ZFSet.pair_mem_prod.mpr
        ⟨ZFSet.pfa_mem_ran_i.mpr ⟨u.1, huv⟩, ZFSet.mem_union.mpr (.inr (hqp ▸ hp_tc))⟩))
    · exact ZFSet.mem_union.mpr (.inl hza)
  have htot : ∀ a : M, a.1 ∈ S → ∀ h : M, ZFSet.IsZFPartialFunc h.1 →
      ZFSet.pfaDm h.1 = ZFSet.predRel S E a.1 → ∃! y : M, G a h y := fun a haS h _ _ ↦ by
    obtain ⟨y, hyG⟩ := hstep_mem a haS h
    refine ⟨y, hyG, fun y' hy'G ↦ Subtype.ext (ZFSet.ext fun z ↦ ?_)⟩
    constructor
    · intro hzy'
      exact (hyG ⟨z, htr.mem_of_mem y'.2 hzy'⟩).mpr ((hy'G ⟨z, htr.mem_of_mem y'.2 hzy'⟩).mp hzy')
    · intro hzy
      exact (hy'G ⟨z, htr.mem_of_mem y.2 hzy⟩).mpr ((hyG ⟨z, htr.mem_of_mem y.2 hzy⟩).mp hzy)
  obtain ⟨F, hFM, hFpf, hFdom, hFrec⟩ := hM.exists_wfRec hSM hEM hwf hG htot
  have hpred : ∀ a ∈ S, ∀ u, u ∈ ZFSet.predRel S E a → u.rank < a.rank := fun a _ u hu ↦ by
    obtain ⟨_, hE⟩ := ZFSet.mem_predRel_iff.mp hu
    rcases ((hEiff u a).mp hE).2.2 with hua | ⟨c, d, h1, h2, h3⟩
    · exact ZFSet.rank_lt_of_mem hua
    · exact (ZFSet.rank_lt_of_mem h1).trans
        ((ZFSet.rank_lt_of_mem h2).trans (ZFSet.rank_lt_of_mem h3))
  have hF_eq : ∀ y : ZFSet.{u}, y ∈ S → ZFSet.zfApp F y = forcingAutLiftName pSet π y := by
    intro y
    induction y using (InvImage.wf ZFSet.rank wellFounded_lt).induction with
    | h y ih =>
      intro hyS
      have hyM : y ∈ M := htr.mem_of_mem hSM hyS
      have hrec := hFrec ⟨y, hyM⟩ hyS
      ext z
      by_cases hpair : ∃ v q, z = ZFSet.pair v q
      · obtain ⟨v₀, q₀, rfl⟩ := hpair
        rw [pair_mem_forcingAutLiftName_iff]
        constructor
        · intro hzApp
          obtain ⟨u, p, v', q', hup, huv', hpq', hEq⟩ | ⟨hmem, hnp⟩ :=
            (hrec ⟨ZFSet.pair v₀ q₀, htr.mem_of_mem (hM.zfApp_mem hFM) hzApp⟩).mp hzApp
          · obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
            obtain ⟨huv_res, hu_pred⟩ := ZFSet.pair_mem_zfRestrict_iff.mp huv'
            have huS : u.1 ∈ S := huS_of_pair y hyS u.1 p.1 hup
            have hu_lt : u.1.rank < y.rank := hpred y hyS u.1 hu_pred
            have hv_eq : v'.1 = forcingAutLiftName pSet π u.1 :=
              (hFpf.2 u.1 v'.1 (ZFSet.zfApp F u.1) huv_res
                (ZFSet.pair_zfApp_mem (hFdom.symm ▸ huS))).trans (ih u.1 hu_lt huS)
            have hq_eq : q'.1 = forcingAutAction pSet π p.1 := by
              rcases hpq' with hpq_π | ⟨hp_notP, hqp⟩
              · have hpP : p.1 ∈ pSet := (ZFSet.pair_mem_prod.mp (hBij.1.1 hpq_π)).1
                rw [forcingAutAction_of_mem hpP]
                exact (ZFSet.zfApp_eq_of_pair_mem hBij.1.isZFPartialFunc hpq_π).symm
              · rw [hqp, forcingAutAction_of_notMem hp_notP]
            exact ⟨u.1, p.1, hup, hv_eq, hq_eq⟩
          · have hpairM : ZFSet.pair v₀ q₀ ∈ M := htr.mem_of_mem hyM hmem
            exact (hnp ⟨⟨v₀, pfa_pairL_mem htr hpairM⟩, ⟨q₀, pfa_pairR_mem htr hpairM⟩, rfl⟩).elim
        · rintro ⟨u, p, hup, rfl, rfl⟩
          have huS : u ∈ S := huS_of_pair y hyS u p hup
          have hu_lt : u.rank < y.rank := ZFSet.rank_lt_of_pair_mem hup
          have huM : u ∈ M := htr.mem_of_mem hSM huS
          have hpM : p ∈ M := pfa_pairR_mem htr (htr.mem_of_mem hyM hup)
          have hApp_u : ZFSet.zfApp F u = forcingAutLiftName pSet π u := ih u hu_lt huS
          have hu_pred : u ∈ ZFSet.predRel S E y := by
            refine ZFSet.mem_predRel_iff.mpr ⟨huS, (hEiff u y).mpr ⟨huS, hyS, .inr ?_⟩⟩
            refine ⟨{u}, ZFSet.pair u p, ZFSet.mem_singleton.mpr rfl, ?_, hup⟩
            rw [ZFSet.pair]; exact ZFSet.mem_insert _ _
          have huv_res : ZFSet.pair u (forcingAutLiftName pSet π u) ∈
              ZFSet.zfRestrict F (ZFSet.predRel S E y) :=
            ZFSet.pair_mem_zfRestrict_iff.mpr
              ⟨hApp_u ▸ ZFSet.pair_zfApp_mem (hFdom.symm ▸ huS), hu_pred⟩
          have hqM : forcingAutAction pSet π p ∈ M := by
            by_cases hpP : p ∈ pSet
            · rw [forcingAutAction_of_mem hpP]
              exact hM.zfApp_mem hπM
            · rw [forcingAutAction_of_notMem hpP]
              exact hpM
          have hpq_cond : ZFSet.pair p (forcingAutAction pSet π p) ∈ π ∨
              (p ∉ pSet ∧ forcingAutAction pSet π p = p) := by
            by_cases hpP : p ∈ pSet
            · rw [forcingAutAction_of_mem hpP]
              have hdm : p ∈ ZFSet.pfaDm π :=
                (ZFSet.isFunc_iff_partialFunc.mp hBij.1).2.1.symm ▸ hpP
              exact .inl (ZFSet.pair_zfApp_mem hdm)
            · exact .inr ⟨hpP, forcingAutAction_of_notMem hpP⟩
          refine (hrec ⟨ZFSet.pair (forcingAutLiftName pSet π u) (forcingAutAction pSet π p),
            hrud.pair_mem (hApp_u ▸ hM.zfApp_mem hFM) hqM⟩).mpr
            (.inl ⟨⟨u, huM⟩, ⟨p, hpM⟩, ⟨forcingAutLiftName pSet π u, hApp_u ▸ hM.zfApp_mem hFM⟩,
              ⟨forcingAutAction pSet π p, hqM⟩, hup, huv_res, hpq_cond, rfl⟩)
      · rw [nonpair_mem_forcingAutLiftName_iff pSet π hpair]
        constructor
        · intro hzApp
          obtain ⟨_, _, _, _, _, _, _, hEq⟩ | ⟨hmem, _⟩ :=
            (hrec ⟨z, htr.mem_of_mem (hM.zfApp_mem hFM) hzApp⟩).mp hzApp
          · exact (hpair ⟨_, _, hEq⟩).elim
          · exact hmem
        · intro hzy
          have hzM : z ∈ M := htr.mem_of_mem hyM hzy
          refine (hrec ⟨z, hzM⟩).mpr (.inr ⟨hzy, fun ⟨u, p, hEq⟩ ↦ hpair ⟨u.1, p.1, hEq⟩⟩)
  rw [← hF_eq x hxS]
  exact hM.zfApp_mem hFM

private noncomputable def pairRank (x : ZFSet.{u} × ZFSet.{u}) : Ordinal.{u} :=
  max x.1.rank x.2.rank

private theorem wf_pairRank : WellFounded (InvImage (· < ·) pairRank.{u}) :=
  InvImage.wf pairRank wellFounded_lt

private theorem forcesSub_forcingAutLiftName_imp {pSet leSet π : ZFSet.{u}}
    (hAut : IsForcingAut pSet leSet π) (p τ₁ τ₂ : ZFSet.{u})
    (h : ForcesSub pSet leSet (forcingAutAction pSet π p)
      (forcingAutLiftName pSet π τ₁) (forcingAutLiftName pSet π τ₂)) :
    ForcesSub pSet leSet p τ₁ τ₂ := by
  suffices hall : ∀ x : ZFSet.{u} × ZFSet.{u}, ∀ p : ZFSet.{u},
      ForcesSub pSet leSet (forcingAutAction pSet π p)
        (forcingAutLiftName pSet π x.1) (forcingAutLiftName pSet π x.2) →
      ForcesSub pSet leSet p x.1 x.2 from hall (τ₁, τ₂) p h
  intro x
  induction x using wf_pairRank.induction with
  | h x ih =>
    rcases x with ⟨a, b⟩
    intro p hab
    obtain ⟨hp', hab'⟩ := forcesSub_iff.mp hab
    have hp : p ∈ pSet := (forcingAutAction_mem_iff hAut.1).mp hp'
    refine forcesSub_iff.mpr ⟨hp, fun s₀ s hs₀s hs q hq hqp hqs ↦ ?_⟩
    have hs₀s' : ZFSet.pair (forcingAutLiftName pSet π s₀) (forcingAutAction pSet π s) ∈
        forcingAutLiftName pSet π a :=
      (pair_mem_forcingAutLiftName_iff pSet π a _ _).mpr ⟨s₀, s, hs₀s, rfl, rfl⟩
    have hs' : forcingAutAction pSet π s ∈ pSet := (forcingAutAction_mem_iff hAut.1).mpr hs
    have hq' : forcingAutAction pSet π q ∈ pSet := (forcingAutAction_mem_iff hAut.1).mpr hq
    have hq'p' : ZFSet.pair (forcingAutAction pSet π q) (forcingAutAction pSet π p) ∈ leSet :=
      (forcingAutAction_le_iff hAut hq hp).mpr hqp
    have hq's' : ZFSet.pair (forcingAutAction pSet π q) (forcingAutAction pSet π s) ∈ leSet :=
      (forcingAutAction_le_iff hAut hq hs).mpr hqs
    obtain ⟨r', hr', hr'q', s₀', s', hs₀'s', hs'P, hr's', h1, h2⟩ :=
      hab' (forcingAutLiftName pSet π s₀) (forcingAutAction pSet π s) hs₀s' hs'
        (forcingAutAction pSet π q) hq' hq'p' hq's'
    obtain ⟨s₂, t₂, hs₂t₂, rfl, rfl⟩ :=
      (pair_mem_forcingAutLiftName_iff pSet π b s₀' s').mp hs₀'s'
    let πInv := ZFSet.pfaIv pSet pSet π
    let r : ZFSet.{u} := forcingAutAction pSet πInv r'
    have hr'_eq : r' = forcingAutAction pSet π r := (forcingAutAction_inv_right hAut.1 r').symm
    have hr : r ∈ pSet := (forcingAutAction_mem_iff hAut.inv.1).mpr hr'
    have ht₂ : t₂ ∈ pSet := (forcingAutAction_mem_iff hAut.1).mp hs'P
    have hrq : ZFSet.pair r q ∈ leSet :=
      (forcingAutAction_le_iff hAut hr hq).mp (hr'_eq ▸ hr'q')
    have hrt₂ : ZFSet.pair r t₂ ∈ leSet :=
      (forcingAutAction_le_iff hAut hr ht₂).mp (hr'_eq ▸ hr's')
    have hrank1 : pairRank (s₀, s₂) < pairRank (a, b) :=
      max_lt_iff.mpr ⟨(ZFSet.rank_lt_of_pair_mem hs₀s).trans_le (le_max_left _ _),
        (ZFSet.rank_lt_of_pair_mem hs₂t₂).trans_le (le_max_right _ _)⟩
    have hrank2 : pairRank (s₂, s₀) < pairRank (a, b) :=
      max_lt_iff.mpr ⟨(ZFSet.rank_lt_of_pair_mem hs₂t₂).trans_le (le_max_right _ _),
        (ZFSet.rank_lt_of_pair_mem hs₀s).trans_le (le_max_left _ _)⟩
    exact ⟨r, hr, hrq, s₂, t₂, hs₂t₂, ht₂, hrt₂,
      ih (s₀, s₂) hrank1 r (hr'_eq ▸ h1), ih (s₂, s₀) hrank2 r (hr'_eq ▸ h2)⟩

theorem forcesSub_forcingAutAction_iff {pSet leSet π : ZFSet.{u}}
    (hAut : IsForcingAut pSet leSet π) (p τ₁ τ₂ : ZFSet.{u}) :
    ForcesSub pSet leSet (forcingAutAction pSet π p)
      (forcingAutLiftName pSet π τ₁) (forcingAutLiftName pSet π τ₂) ↔
    ForcesSub pSet leSet p τ₁ τ₂ := by
  refine ⟨forcesSub_forcingAutLiftName_imp hAut p τ₁ τ₂, fun h ↦ ?_⟩
  apply forcesSub_forcingAutLiftName_imp hAut.inv (forcingAutAction pSet π p)
    (forcingAutLiftName pSet π τ₁) (forcingAutLiftName pSet π τ₂)
  rw [forcingAutAction_inv_left hAut.1 p,
    forcingAutLiftName_inv_left hAut.1 τ₁,
    forcingAutLiftName_inv_left hAut.1 τ₂]
  exact h

theorem forcesEq_forcingAutAction_iff {pSet leSet π : ZFSet.{u}}
    (hAut : IsForcingAut pSet leSet π) (p τ₁ τ₂ : ZFSet.{u}) :
    ForcesEq pSet leSet (forcingAutAction pSet π p)
      (forcingAutLiftName pSet π τ₁) (forcingAutLiftName pSet π τ₂) ↔
    ForcesEq pSet leSet p τ₁ τ₂ := by
  rw [forcesEq_iff, forcesEq_iff,
    forcesSub_forcingAutAction_iff hAut p τ₁ τ₂,
    forcesSub_forcingAutAction_iff hAut p τ₂ τ₁]

theorem forcesMem_forcingAutAction_iff {pSet leSet π : ZFSet.{u}}
    (hAut : IsForcingAut pSet leSet π) (p τ₁ τ₂ : ZFSet.{u}) :
    ForcesMem pSet leSet (forcingAutAction pSet π p)
      (forcingAutLiftName pSet π τ₁) (forcingAutLiftName pSet π τ₂) ↔
    ForcesMem pSet leSet p τ₁ τ₂ := by
  have himp : ∀ (π' p' a b : ZFSet.{u}), IsForcingAut pSet leSet π' →
      ForcesMem pSet leSet (forcingAutAction pSet π' p')
        (forcingAutLiftName pSet π' a) (forcingAutLiftName pSet π' b) →
      ForcesMem pSet leSet p' a b := by
    intro π' p' a b hAut' hm
    have hp' : p' ∈ pSet := (forcingAutAction_mem_iff hAut'.1).mp hm.1
    refine ⟨hp', fun q hq hqp ↦ ?_⟩
    have hq'p' : ZFSet.pair (forcingAutAction pSet π' q) (forcingAutAction pSet π' p') ∈ leSet :=
      (forcingAutAction_le_iff hAut' hq hp').mpr hqp
    obtain ⟨r', hr', hr'q', s₀', s', hs₀'s', hs'P, hr's', heq⟩ :=
      hm.2 (forcingAutAction pSet π' q) ((forcingAutAction_mem_iff hAut'.1).mpr hq) hq'p'
    obtain ⟨s₂, t₂, hs₂t₂, rfl, rfl⟩ :=
      (pair_mem_forcingAutLiftName_iff pSet π' b s₀' s').mp hs₀'s'
    let π'Inv := ZFSet.pfaIv pSet pSet π'
    let r : ZFSet.{u} := forcingAutAction pSet π'Inv r'
    have hr'_eq : r' = forcingAutAction pSet π' r := (forcingAutAction_inv_right hAut'.1 r').symm
    have hr : r ∈ pSet := (forcingAutAction_mem_iff hAut'.inv.1).mpr hr'
    have ht₂ : t₂ ∈ pSet := (forcingAutAction_mem_iff hAut'.1).mp hs'P
    refine ⟨r, hr, (forcingAutAction_le_iff hAut' hr hq).mp (hr'_eq ▸ hr'q'), s₂, t₂, hs₂t₂, ht₂,
      (forcingAutAction_le_iff hAut' hr ht₂).mp (hr'_eq ▸ hr's'),
      (forcesEq_forcingAutAction_iff hAut' r a s₂).mp (hr'_eq ▸ heq)⟩
  refine ⟨himp π p τ₁ τ₂ hAut, fun h ↦ ?_⟩
  apply himp (ZFSet.pfaIv pSet pSet π) (forcingAutAction pSet π p)
    (forcingAutLiftName pSet π τ₁) (forcingAutLiftName pSet π τ₂) hAut.inv
  rw [forcingAutAction_inv_left hAut.1 p,
    forcingAutLiftName_inv_left hAut.1 τ₁,
    forcingAutLiftName_inv_left hAut.1 τ₂]
  exact h

private lemma evalSetTerm_forcingAutLiftName (pSet π : ZFSet.{u})
    {α : Type*} {n : ℕ} (t : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    evalSetTerm t (fun a ↦ forcingAutLiftName pSet π (v a))
        (fun i ↦ forcingAutLiftName pSet π (xs i)) =
      forcingAutLiftName pSet π (evalSetTerm t v xs) := by
  cases t with
  | var x => cases x <;> rfl
  | func f _ => exact Empty.elim f

/-- General weak-forcing invariance under any internal forcing automorphism `π : pSet → pSet`
extending identically outside `pSet` (`forcingAutAction pSet π p`). -/
theorem pfaForces_forcingAutAction_iff {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet π : ZFSet.{u}} (hpSet : pSet ∈ M) (hπM : π ∈ M)
    (hAut : IsForcingAut pSet leSet π)
    {α : Type*} {n : ℕ} (φ : Language.set.BoundedFormula α n) :
    ∀ (p : ZFSet.{u}) (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}),
      PfaForces M pSet leSet (forcingAutAction pSet π p) φ
        (fun a ↦ forcingAutLiftName pSet π (v a))
        (fun i ↦ forcingAutLiftName pSet π (xs i)) ↔
      PfaForces M pSet leSet p φ v xs := by
  induction φ with
  | falsum =>
    intro p v xs; simp
  | equal t₁ t₂ =>
    intro p v xs
    simp only [pfa_equal, evalSetTerm_forcingAutLiftName,
      forcesEq_forcingAutAction_iff hAut p]
  | rel R ts =>
    intro p v xs
    cases R
    simp only [forces_mem, evalSetTerm_forcingAutLiftName,
      forcesMem_forcingAutAction_iff hAut p]
  | imp φ ψ ihφ ihψ =>
    intro p v xs
    simp only [pfa_imp]
    constructor
    · rintro ⟨hp', h⟩
      have hp : p ∈ pSet := (forcingAutAction_mem_iff hAut.1).mp hp'
      refine ⟨hp, fun q hq hqp hφ ↦ ?_⟩
      have hq' := (forcingAutAction_mem_iff hAut.1).mpr hq
      have hq'p' := (forcingAutAction_le_iff hAut hq hp).mpr hqp
      exact (ihψ q v xs).mp (h _ hq' hq'p' ((ihφ q v xs).mpr hφ))
    · rintro ⟨hp, h⟩
      have hp' := (forcingAutAction_mem_iff hAut.1).mpr hp
      refine ⟨hp', fun q' hq' hq'p' hφ ↦ ?_⟩
      let r : ZFSet.{u} := forcingAutAction pSet (ZFSet.pfaIv pSet pSet π) q'
      have hq'_eq : q' = forcingAutAction pSet π r := (forcingAutAction_inv_right hAut.1 q').symm
      have hr : r ∈ pSet := (forcingAutAction_mem_iff hAut.inv.1).mpr hq'
      have hrp : ZFSet.pair r p ∈ leSet :=
        (forcingAutAction_le_iff hAut hr hp).mp (hq'_eq ▸ hq'p')
      have hφ' : PfaForces M pSet leSet r φ v xs :=
        (ihφ r v xs).mp (hq'_eq ▸ hφ)
      exact hq'_eq ▸ (ihψ r v xs).mpr (h r hr hrp hφ')
  | all φ ih =>
    intro p v xs
    simp only [pfa_all]
    constructor
    · rintro ⟨hp', h⟩
      refine ⟨(forcingAutAction_mem_iff hAut.1).mp hp', fun τ hτ ↦ ?_⟩
      have hsnoc : Fin.snoc (fun i ↦ forcingAutLiftName pSet π (xs i))
            (forcingAutLiftName pSet π τ) =
          fun i ↦ forcingAutLiftName pSet π (Fin.snoc (α := fun _ ↦ ZFSet.{u}) xs τ i) :=
        funext fun j ↦ Fin.lastCases (by simp) (fun i ↦ by simp) j
      exact (ih p v (Fin.snoc xs τ)).mp
        (hsnoc ▸ h (forcingAutLiftName pSet π τ) (forcingAutLiftName_mem hM hpSet hπM hAut.1 hτ))
    · rintro ⟨hp, h⟩
      refine ⟨(forcingAutAction_mem_iff hAut.1).mpr hp, fun τ' hτ' ↦ ?_⟩
      let πInv := ZFSet.pfaIv pSet pSet π
      let τ : ZFSet.{u} := forcingAutLiftName pSet πInv τ'
      have hπInvM : πInv ∈ M := hM.pfaInv_mem hpSet hpSet hπM
      have hτM : τ ∈ M := forcingAutLiftName_mem hM hpSet hπInvM hAut.inv.1 hτ'
      have hτ'_eq : forcingAutLiftName pSet π τ = τ' := forcingAutLiftName_inv_right hAut.1 τ'
      have hsnoc : Fin.snoc (fun i ↦ forcingAutLiftName pSet π (xs i)) τ' =
          fun i ↦ forcingAutLiftName pSet π (Fin.snoc (α := fun _ ↦ ZFSet.{u}) xs τ i) :=
        funext fun j ↦ Fin.lastCases (by simp [hτ'_eq]) (fun i ↦ by simp) j
      exact hsnoc ▸ (ih p v (Fin.snoc xs τ)).mpr (h τ hτM)

/-- **Permutation Lemma** (`\label{permutation}`, `[Jech, Lemma 14.37]`): for any internal
forcing preorder `(pSet, leSet)` in `M`, any internal forcing automorphism `π ∈ M`
(`IsForcingAut pSet leSet π`), any condition `p ∈ pSet`, and any first-order `Language.set`
bounded formula $\varphi(\dot{x}_1, \dots, \dot{x}_n)$,
$p \Vdash^* \varphi(\dot{x}_1, \dots, \dot{x}_n)$ iff
$\pi(p) \Vdash^* \varphi(\pi^{\dot{\mathbb{P}}}(\dot{x}_1), \dots,
\pi^{\dot{\mathbb{P}}}(\dot{x}_n))$. -/
theorem pfaForces_forcingAutLiftName_iff {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet π : ZFSet.{u}} (hpSet : pSet ∈ M) (hπM : π ∈ M)
    (hAut : IsForcingAut pSet leSet π)
    {α : Type*} {n : ℕ} (φ : Language.set.BoundedFormula α n)
    {p : ZFSet.{u}} (hp : p ∈ pSet) (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    PfaForces M pSet leSet (ZFSet.zfApp π p) φ
      (fun a ↦ forcingAutLiftName pSet π (v a))
      (fun i ↦ forcingAutLiftName pSet π (xs i)) ↔
    PfaForces M pSet leSet p φ v xs := by
  rw [← forcingAutAction_of_mem hp]
  exact pfaForces_forcingAutAction_iff hM hpSet hπM hAut φ p v xs

end ForcingAutomorphisms

end Papers.arxiv_2412_11191

end
