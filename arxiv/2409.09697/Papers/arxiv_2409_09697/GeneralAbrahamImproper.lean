module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Golshani, Rouholah Hoseini Naveh,
   "Adding Abraham clubs and $\alpha$-properness", arXiv:2409.09697 (v1),
   https://arxiv.org/abs/2409.09697v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09697.GeneralAbrahamDefs

import Mathlib.SetTheory.Ordinal.Principal

/-!
# Failure of $\alpha$-Properness for $\mathbb{P}[\alpha]$

This module formalizes the refutation of $\alpha$-tower genericity and the non-$\alpha$-properness
of the general Abraham forcing notion $\mathbb{P}[\alpha]$ from Mohammad Golshani and Rouholah
Hoseini Naveh, *"Adding Abraham clubs and $\alpha$-properness"* (`arXiv:2409.09697v1`), under
standard Lean axioms:

1. **Stage-genericity and submodel heights**: any $(N, \mathbb{P}[\alpha])$-generic condition $q$
   over a countable elementary submodel $N \prec (H(\lambda), \in)$ containing $\mathbb{P}[\alpha]$
   forces $\delta_N$ to be a limit point of the canonical club name $\dot{C}$, hence forces
   $\check{\delta}_N \in \dot{C}$.
2. **Indecomposability and disjoint tower-height gaps**: for an infinite additively indecomposable
   countable ordinal $\alpha$, left multiplication by $2$ preserves $[0, \alpha)$, so any condition
   $q \in \mathbb{P}[\alpha]$ (having $\gamma_q < \alpha$) misses some interval
   $[\delta_{N_\zeta}, \delta_{N_{\zeta + 2}})$ with $\zeta < \alpha$.
3. **Model insertion and gap freezing**: inserting a model $\tilde{M} \in \mathcal{S}$ of height
   $\delta_{N_\zeta}$ between $M^q_\eta$ and $M^q_{\eta + 1}$ with side condition
   $f_r(\tilde{M}) = \{\delta_{N_{\zeta + 1}} + 1\}$ and witness set
   $\mathcal{W}_r = \mathcal{W}_q$ yields an extension $r \le q$ forcing
   $\check{\delta}_{N_{\zeta + 1}} \notin \dot{C}$.
4. **Tower-genericity refutation and non-$\alpha$-properness**: no condition in
   $\mathbb{P}[\alpha]$ is $(\mathcal{N}, \mathbb{P}[\alpha])$-generic for any $\alpha$-tower
   $\mathcal{N}$ containing $\mathbb{P}[\alpha]$ in $N_0$, and therefore $\mathbb{P}[\alpha]$ is
   not $\alpha$-proper.

## Source correspondence

* `main.tex`, Section 3 (Lemma 3.9, lines 314–335).

## Formalization notes

* **Infinite additively indecomposable ordinals (`main.tex:82, 96, 99, 205–207, 231–232, 315`)**:
  Section 3 requires $\omega \le \alpha$ (`IsInfAddIndecomposableCountable α`); the finite
  additively indecomposable ordinals $\alpha = 0$ and $\alpha = 1$ fail non-$\alpha$-properness
  (see `GeneralAbrahamProper.lean` and `Papers/arxiv_2409_09697/README.md`).
-/

public section

universe u

open scoped Cardinal Ordinal ZFSet

namespace Papers.arxiv_2409_09697

open FirstOrder FirstOrder.Language

/-! ### 1. Stage-Genericity Forces Submodel Height into $\dot{C}$ -/

private def fMemI {n : ℕ} (i j : Fin n) : Language.setTheory.BoundedFormula Empty n :=
  setTheory.memSymb.boundedFormula₂ (Term.var (Sum.inr i)) (Term.var (Sum.inr j))

private def fEqI {n : ℕ} (i j : Fin n) : Language.setTheory.BoundedFormula Empty n :=
  (Term.var (Sum.inr i)).bdEqual (Term.var (Sum.inr j))

private lemma realize_fMemI_H {κ : Cardinal.{u}} (v : Empty → ↥((H_ κ).toSubstructure))
    {n : ℕ} (xs : Fin n → ↥((H_ κ).toSubstructure)) (i j : Fin n) :
    (fMemI i j).Realize v xs ↔ (xs i).1 ∈ (xs j).1 := by
  simp only [fMemI, BoundedFormula.realize_rel₂]; rfl

private lemma realize_fEqI_H {κ : Cardinal.{u}} (v : Empty → ↥((H_ κ).toSubstructure))
    {n : ℕ} (xs : Fin n → ↥((H_ κ).toSubstructure)) (i j : Fin n) :
    (fEqI i j).Realize v xs ↔ (xs i).1 = (xs j).1 := by
  simp only [fEqI, BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr, Subtype.ext_iff]

private def fIsUpairI {n : ℕ} (i j k : Fin n) : Language.setTheory.BoundedFormula Empty n :=
  ∀' ((fMemI (Fin.last n) k.castSucc) ⇔
    (fEqI (Fin.last n) i.castSucc ⊔ fEqI (Fin.last n) j.castSucc))

private lemma realize_fIsUpairI {κ : Cardinal.{u}} (v : Empty → ↥((H_ κ).toSubstructure))
    {n : ℕ} (xs : Fin n → ↥((H_ κ).toSubstructure)) (i j k : Fin n) :
    (fIsUpairI i j k).Realize v xs ↔ (xs k).1 = {(xs i).1, (xs j).1} := by
  have htr : ZFSet.IsTransitiveClass (H_ κ : Set ZFSet.{u}) :=
    (ZFSet.isTransitive_hereditarilyLt κ).isTransitiveClass
  simp only [fIsUpairI, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    BoundedFormula.realize_sup, realize_fMemI_H, realize_fEqI_H, Fin.snoc_last, Fin.snoc_castSucc]
  rw [← ZFSet.IsTransitiveClass.forall_mem_iff_eq_or_eq_iff_eq_pair
    (M := (H_ κ : Set ZFSet.{u})) (ZFSet.mem_toSubstructure_iff.mp (xs i).2)
    (ZFSet.mem_toSubstructure_iff.mp (xs j).2) (ZFSet.mem_toSubstructure_iff.mp (xs k).2)]
  exact ⟨fun h w hw ↦ h ⟨w, ZFSet.mem_toSubstructure_iff.mpr hw⟩,
    fun h w ↦ h w.1 (ZFSet.mem_toSubstructure_iff.mp w.2)⟩

private def fIsPairI {n : ℕ} (i j k : Fin n) : Language.setTheory.BoundedFormula Empty n :=
  ∃' ∃' ((fIsUpairI i.castSucc.castSucc i.castSucc.castSucc (Fin.last n).castSucc) ⊓
    (fIsUpairI i.castSucc.castSucc j.castSucc.castSucc (Fin.last (n + 1))) ⊓
    (fIsUpairI (Fin.last n).castSucc (Fin.last (n + 1)) k.castSucc.castSucc))

private lemma realize_fIsPairI {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ)
    (v : Empty → ↥((H_ κ).toSubstructure))
    {n : ℕ} (xs : Fin n → ↥((H_ κ).toSubstructure)) (i j k : Fin n) :
    (fIsPairI i j k).Realize v xs ↔ (xs k).1 = ZFSet.pair (xs i).1 (xs j).1 := by
  simp only [fIsPairI, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_fIsUpairI,
    Fin.snoc_castSucc, Fin.snoc_last]
  refine ⟨fun ⟨a, b, ⟨ha, hb⟩, hk⟩ ↦ by rw [hk, ha, hb, ZFSet.pair_eq_singleton]; rfl,
    fun hk ↦ ?_⟩
  have hi : (xs i).1 ∈ H_ κ := ZFSet.mem_toSubstructure_iff.mp (xs i).2
  have hj : (xs j).1 ∈ H_ κ := ZFSet.mem_toSubstructure_iff.mp (xs j).2
  exact ⟨⟨{(xs i).1}, ZFSet.mem_toSubstructure_iff.mpr (ZFSet.singleton_mem_hereditarilyLt hκ hi)⟩,
    ⟨{(xs i).1, (xs j).1},
      ZFSet.mem_toSubstructure_iff.mpr (ZFSet.upair_mem_hereditarilyLt hκ hi hj)⟩,
    ⟨by simp [ZFSet.pair_eq_singleton], rfl⟩, by simp [hk, ZFSet.pair]⟩

private lemma elemSubmodel_union_memI {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ) {N : ZFSet.{u}}
    (hN : ZFSet.IsElemSubmodelIn κ N) {x y : ZFSet.{u}} (hx : x ∈ N) (hy : y ∈ N) :
    x ∪ y ∈ N := by
  have htr := (ZFSet.isTransitive_hereditarilyLt κ).isTransitiveClass
  let φ : Language.setTheory.BoundedFormula Empty (2 + 1) :=
    ∀' (fMemI (Fin.last 3) 2 ⇔ (fMemI (Fin.last 3) 0 ⊔ fMemI (Fin.last 3) 1))
  refine hN.mem_of_unique_formula φ ![x, y] (Fin.cases hx (Fin.cases hy fun i ↦ i.elim0))
    (ZFSet.union_mem_hereditarilyLt hκ (hN.1 hx) (hN.1 hy)) ?_ fun z hz ↦ ?_
  · simp only [φ, BoundedFormula.realize_all, BoundedFormula.realize_iff,
      BoundedFormula.realize_sup, realize_fMemI_H, Fin.snoc_last]
    exact fun _ ↦ ZFSet.mem_union
  · simp only [φ, BoundedFormula.realize_all, BoundedFormula.realize_iff,
      BoundedFormula.realize_sup, realize_fMemI_H, Fin.snoc_last] at hz
    refine Subtype.ext (ZFSet.ext fun w ↦ ?_)
    rw [ZFSet.mem_union]
    exact ⟨fun hw ↦ (hz ⟨w, ZFSet.mem_toSubstructure_iff.mpr
        (htr.mem_of_mem (ZFSet.mem_toSubstructure_iff.mp z.2) hw)⟩).1 hw,
      fun hw ↦ (hz ⟨w, ZFSet.mem_toSubstructure_iff.mpr
        (hw.elim (fun h ↦ htr.mem_of_mem (hN.1 hx) h)
          (fun h ↦ htr.mem_of_mem (hN.1 hy) h))⟩).2 hw⟩

private lemma elemSubmodel_insert_memI {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ)
    {N : ZFSet.{u}} (hN : ZFSet.IsElemSubmodelIn κ N) {a x : ZFSet.{u}} (ha : a ∈ N)
    (hx : x ∈ N) : insert a x ∈ N := by
  have heq : (insert a x : ZFSet.{u}) = ({a} : ZFSet.{u}) ∪ x := ZFSet.ext fun _ ↦ by simp
  exact heq ▸ elemSubmodel_union_memI hκ hN (hN.singleton_mem hκ ha) hx

private lemma mem_of_pair_mem_of_isTransitiveI {N x y : ZFSet.{u}} (htr : N.IsTransitive)
    (hp : ZFSet.pair x y ∈ N) : x ∈ N ∧ y ∈ N :=
  ⟨htr.mem_trans (ZFSet.mem_singleton.mpr rfl)
    (htr.mem_trans (ZFSet.mem_insert_iff.mpr (.inl rfl)) hp),
   htr.mem_trans (ZFSet.mem_insert_iff.mpr (.inr (ZFSet.mem_singleton.mpr rfl)))
    (htr.mem_trans (ZFSet.mem_insert_iff.mpr (.inr (ZFSet.mem_singleton.mpr rfl))) hp)⟩

private lemma abrahamUnboundedZFDense_add_one_mem_of_mem {α : Ordinal.{u}} {lam : Cardinal.{u}}
    (hlam0 : Cardinal.aleph0 ≤ lam) {N : ZFSet.{u}} (hN : ZFSet.IsElemSubmodelIn lam N)
    (hpSet : generalAbrahamPoset α ∈ N) {β : Ordinal.{u}} (hβN : β.toZFSet ∈ N) :
    abrahamUnboundedZFDense α (β + 1) ∈ N := by
  have htrH := ZFSet.isTransitive_hereditarilyLt lam
  have htr := htrH.isTransitiveClass
  have hyH : abrahamUnboundedZFDense α (β + 1) ∈ H_ lam := ZFSet.mem_hereditarilyLt_of_subset
    (by rw [abrahamUnboundedZFDense_def]; exact ZFSet.sep_subset) (hN.1 hpSet)
  let φ : Language.setTheory.BoundedFormula Empty (2 + 1) :=
    ∀' (fMemI 3 2 ⇔ (fMemI 3 0 ⊓ ∃' ∃' (fIsPairI 4 5 3 ⊓ ∃' (fMemI 6 4 ⊓ fMemI 1 6))))
  have hiff (z : ↥((H_ lam).toSubstructure)) : z.1 ∈ abrahamUnboundedZFDense α (β + 1) ↔
      z.1 ∈ generalAbrahamPoset α ∧
        ∃ mSet rest : ↥((H_ lam).toSubstructure), z.1 = ZFSet.pair mSet.1 rest.1 ∧
          ∃ M : ↥((H_ lam).toSubstructure), M.1 ∈ mSet.1 ∧ β.toZFSet ∈ M.1 := by
    rw [mem_abrahamUnboundedZFDense_iff]; constructor
    · rintro ⟨c, hcz, ξ, hξ, hβle⟩
      have hpair : z.1 = ZFSet.pair c.modelsSet (ZFSet.pair c.sideGraph c.witnessSet) := by
        rw [← hcz, GeneralAbrahamCond.toZFSet_def, zfTriple_def]
      obtain ⟨hmH, hrH⟩ :=
        mem_of_pair_mem_of_isTransitiveI htrH (hpair ▸ ZFSet.mem_toSubstructure_iff.mp z.2)
      have hMm : c.models ξ ∈ c.modelsSet := GeneralAbrahamCond.mem_modelsSet_iff.mpr ⟨ξ, hξ, rfl⟩
      have hβM : β.toZFSet ∈ c.models ξ :=
        (ZFSet.lt_ordHeight_iff_of_mem_countableElemSubmodels (c.models_mem ξ hξ)).mp
          ((Order.lt_add_one_iff.mpr le_rfl).trans_le hβle)
      exact ⟨hcz ▸ mem_generalAbrahamPoset_iff.mpr ⟨c, rfl⟩,
        ⟨c.modelsSet, ZFSet.mem_toSubstructure_iff.mpr hmH⟩,
        ⟨ZFSet.pair c.sideGraph c.witnessSet, ZFSet.mem_toSubstructure_iff.mpr hrH⟩, hpair,
        ⟨c.models ξ, ZFSet.mem_toSubstructure_iff.mpr (htr.mem_of_mem hmH hMm)⟩, hMm, hβM⟩
    · rintro ⟨hzP, mSet, rest, hzeq, M, hMm, hβM⟩
      obtain ⟨c, hcz⟩ := mem_generalAbrahamPoset_iff.mp hzP
      have hpair : c.toZFSet = ZFSet.pair c.modelsSet (ZFSet.pair c.sideGraph c.witnessSet) := by
        rw [GeneralAbrahamCond.toZFSet_def, zfTriple_def]
      have hm_eq : mSet.1 = c.modelsSet :=
        (ZFSet.pair_injective (hzeq.symm.trans (hcz.symm.trans hpair))).1
      obtain ⟨ξ, hξ, hMξ⟩ := GeneralAbrahamCond.mem_modelsSet_iff.mp (hm_eq ▸ hMm)
      exact ⟨c, hcz, ξ, hξ, Order.add_one_le_of_lt
        ((ZFSet.lt_ordHeight_iff_of_mem_countableElemSubmodels (c.models_mem ξ hξ)).mpr
          (hMξ.symm ▸ hβM))⟩
  refine hN.mem_of_unique_formula φ ![generalAbrahamPoset α, β.toZFSet]
    (Fin.cases hpSet (Fin.cases hβN fun i ↦ i.elim0)) hyH ?_ fun y' hy' ↦ ?_
  · simp only [φ, BoundedFormula.realize_all, BoundedFormula.realize_iff,
      BoundedFormula.realize_inf, BoundedFormula.realize_ex, realize_fMemI_H,
      realize_fIsPairI hlam0]
    exact fun z ↦ by simpa [Fin.snoc] using hiff z
  · simp only [φ, BoundedFormula.realize_all, BoundedFormula.realize_iff,
      BoundedFormula.realize_inf, BoundedFormula.realize_ex, realize_fMemI_H,
      realize_fIsPairI hlam0] at hy'
    refine Subtype.ext (ZFSet.ext fun w ↦ ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩)
    · have hwH : w ∈ H_ lam := htr.mem_of_mem (ZFSet.mem_toSubstructure_iff.mp y'.2) hw
      exact (hiff ⟨w, ZFSet.mem_toSubstructure_iff.mpr hwH⟩).mpr
        (by simpa [Fin.snoc] using (hy' ⟨w, ZFSet.mem_toSubstructure_iff.mpr hwH⟩).1 hw)
    · have hwH : w ∈ H_ lam := htr.mem_of_mem hyH hw
      exact (hy' ⟨w, ZFSet.mem_toSubstructure_iff.mpr hwH⟩).2
        (by simpa [Fin.snoc] using (hiff ⟨w, ZFSet.mem_toSubstructure_iff.mpr hwH⟩).mp hw)

private lemma ordHeight_models_lt_of_toZFSet_mem {α : Ordinal.{u}} (c : GeneralAbrahamCond α)
    {M : ZFSet.{u}} (hM : M ∈ ZFSet.countableElemSubmodels) (hcM : c.toZFSet ∈ M)
    {ξ : Ordinal.{u}} (hξ : ξ ≤ c.len) :
    ZFSet.ordHeight (c.models ξ) < ZFSet.ordHeight M := by
  have htr := ZFSet.isTransitive_of_mem_countableElemSubmodels hM
  rw [GeneralAbrahamCond.toZFSet_def, zfTriple_def] at hcM
  obtain ⟨hmM, _⟩ := mem_of_pair_mem_of_isTransitiveI htr hcM
  exact ZFSet.ordHeight_lt_of_mem_countableElemSubmodels (c.models_mem ξ hξ) hM
    (htr.mem_trans (GeneralAbrahamCond.mem_modelsSet_iff.mpr ⟨ξ, hξ, rfl⟩) hmM)

/-- Any $(N, \mathbb{P}[\alpha])$-generic condition $q$ over a countable elementary submodel
$N \prec (H(\lambda), \in)$ ($\aleph_1 \le \lambda$) containing $\mathbb{P}[\alpha]$ forces
$\delta_N$ to be a limit point of the canonical club name $\dot{C}$. -/
theorem toRegularOpen_le_bvIsOrdLimitPoint_of_isZFGenericCond {α : Ordinal.{u}}
    (hα : IsInfAddIndecomposableCountable α) {lam : Cardinal.{u}} (hlam : Cardinal.aleph 1 ≤ lam)
    {N : ZFSet.{u}} (hN : ZFSet.IsElemSubmodelIn lam N) (hN_cnt : N.card ≤ ℵ₀)
    (hpSet : generalAbrahamPoset α ∈ N) (q : GeneralAbrahamCond α)
    (hgen : ZFSet.IsZFGenericCond (generalAbrahamPoset α) (generalAbrahamLe α) N q.toZFSet) :
    Forcing.toRegularOpen (generalAbrahamOrderIso α q) ≤
      bvIsOrdLimitPoint (abrahamClubBVName α) (ZFSet.ordHeight N) := by
  have hlam0 : Cardinal.aleph0 ≤ lam := Cardinal.aleph0_lt_aleph_one.le.trans hlam
  let N' : ZFSet.{u} := N ∩ H_ (Cardinal.aleph 1)
  have hN' : N' ∈ ZFSet.countableElemSubmodels :=
    ⟨(ZFSet.card_mono fun _ hz ↦ (ZFSet.mem_inter.mp hz).1).trans hN_cnt,
      hN.hereditarilyLt_aleph_one_inter hlam⟩
  let δ := ZFSet.ordHeight N
  have hδ_eq : ZFSet.ordHeight N' = δ := ZFSet.ordHeight_inter_hereditarilyLt_aleph_one N
  have hδ_lt : δ < (Cardinal.aleph 1).ord := hδ_eq ▸ ZFSet.ordHeight_lt_omega_one hN'
  have hδ_pos : (0 : Ordinal.{u}) < δ := Ordinal.omega0_pos.trans_le
    (hδ_eq ▸ ZFSet.omega0_le_ordHeight_of_mem_countableElemSubmodels hN')
  have hδ_lim : Order.IsSuccLimit δ :=
    hδ_eq ▸ ZFSet.isSuccLimit_ordHeight_of_mem_countableElemSubmodels hN'
  have hstep (β : Set.Iio δ) : Forcing.toRegularOpen (generalAbrahamOrderIso α q) ≤
      ⨆ ξ : Set.Ioo β.1 δ,
        Forcing.BVSet.bvMem (Forcing.BVSet.checkZF ξ.1.toZFSet) (abrahamClubBVName α) := by
    have hβ1_lt_ω1 : β.1 + 1 < (Cardinal.aleph 1).ord := (hδ_lim.add_one_lt β.2).trans hδ_lt
    have hβN : β.1.toZFSet ∈ N :=
      ((ZFSet.lt_ordHeight_iff_of_isElemSubmodelIn hlam hN hN_cnt).mp β.2).2
    have hDN : abrahamUnboundedZFDense α (β.1 + 1) ∈ N :=
      abrahamUnboundedZFDense_add_one_mem_of_mem hlam0 hN hpSet hβN
    have hpred_zf : ZFSet.IsZFPredenseBelow (generalAbrahamPoset α) (generalAbrahamLe α)
        (generalAbrahamOrderIso α q).val (abrahamUnboundedZFDense α (β.1 + 1) ∩ N) := by
      rw [generalAbrahamOrderIso_apply_val]
      exact hgen.2 _ hDN (isZFDenseOpen_abrahamUnboundedZFDense hα hβ1_lt_ω1)
    have hpred :=
      (ZFSet.isZFPredenseBelow_iff_forcingCond (q := generalAbrahamOrderIso α q)).mp hpred_zf
    rw [Forcing.isPredenseBelow_iff_toRegularOpen_le_biSup] at hpred
    refine hpred.trans (iSup₂_le fun s hs ↦ ?_)
    obtain ⟨hsD, hsN⟩ := ZFSet.mem_inter.mp hs
    obtain ⟨c, hcs, ν, hν, hβ1_le⟩ := mem_abrahamUnboundedZFDense_iff.mp hsD
    have hcN' : c.toZFSet ∈ N' :=
      ZFSet.mem_inter.mpr ⟨hcs.symm ▸ hsN, c.toZFSet_mem_hereditarilyLt_aleph_one⟩
    have hν_lt_δ : ZFSet.ordHeight (c.models ν) < δ :=
      hδ_eq ▸ ordHeight_models_lt_of_toZFSet_mem c hN' hcN' hν
    refine le_iSup_of_le
      ⟨ZFSet.ordHeight (c.models ν), (Order.lt_add_one_iff.mpr le_rfl).trans_le hβ1_le, hν_lt_δ⟩ ?_
    rw [abrahamClubBVName_def, ZFSet.bvMem_checkZF_bvOrdSetName_of_lt _ (hν_lt_δ.trans hδ_lt)]
    exact le_biSup Forcing.toRegularOpen (mem_abrahamClubWitness_iff.mpr ⟨c, hcs, ν, hν, rfl⟩)
  rw [bvIsOrdLimitPoint_def]
  exact le_inf ((hstep ⟨0, hδ_pos⟩).trans (iSup_le fun ξ ↦ le_iSup
    (fun γ : Set.Iio δ ↦
      Forcing.BVSet.bvMem (Forcing.BVSet.checkZF γ.1.toZFSet) (abrahamClubBVName α))
    ⟨ξ.1, ξ.2.2⟩)) (le_iInf hstep)

/-- Any $(N, \mathbb{P}[\alpha])$-generic condition $q$ over a countable elementary submodel
$N \prec (H(\lambda), \in)$ ($\aleph_1 \le \lambda$) containing $\mathbb{P}[\alpha]$ forces
$\check{\delta}_N \in \dot{C}$. -/
theorem toRegularOpen_le_bvMem_abrahamClubBVName_of_isZFGenericCond {α : Ordinal.{u}}
    (hα : IsInfAddIndecomposableCountable α) {lam : Cardinal.{u}} (hlam : Cardinal.aleph 1 ≤ lam)
    {N : ZFSet.{u}} (hN : ZFSet.IsElemSubmodelIn lam N) (hN_cnt : N.card ≤ ℵ₀)
    (hpSet : generalAbrahamPoset α ∈ N) (q : GeneralAbrahamCond α)
    (hgen : ZFSet.IsZFGenericCond (generalAbrahamPoset α) (generalAbrahamLe α) N q.toZFSet) :
    Forcing.toRegularOpen (generalAbrahamOrderIso α q) ≤
      Forcing.BVSet.bvMem (Forcing.BVSet.checkZF (ZFSet.ordHeight N).toZFSet)
        (abrahamClubBVName α) :=
  (toRegularOpen_le_bvIsOrdLimitPoint_of_isZFGenericCond hα hlam hN hN_cnt hpSet q hgen).trans
    (bvIsOrdLimitPoint_le_bvMem_abrahamClubBVName hα
      (ZFSet.ordHeight_lt_omega_one_of_card_le hN_cnt))

/-- If $q \Vdash \check{\gamma} \in \dot{C}$ for $\gamma < \omega_1$, then every extension
$r \le q$ admits a further extension $s \le r$ containing a model of height $\gamma$. -/
theorem exists_le_ordHeight_eq_of_forces_mem_abrahamClubBVName {α : Ordinal.{u}}
    (q : GeneralAbrahamCond α) {γ : Ordinal.{u}} (hγ : γ < (Cardinal.aleph 1).ord)
    (hq : Forcing.toRegularOpen (generalAbrahamOrderIso α q) ≤
      Forcing.BVSet.bvMem (Forcing.BVSet.checkZF γ.toZFSet) (abrahamClubBVName α))
    {r : GeneralAbrahamCond α} (hrq : r ≤ q) :
    ∃ s : GeneralAbrahamCond α, s ≤ r ∧ ∃ ξ ≤ s.len, ZFSet.ordHeight (s.models ξ) = γ := by
  have hpred : Forcing.IsPredenseBelow (generalAbrahamOrderIso α q)
      (abrahamClubWitness α ⟨γ, hγ⟩) := by
    rwa [abrahamClubBVName_def, ZFSet.toRegularOpen_le_bvMem_bvOrdSetName_iff] at hq
  obtain ⟨w, hw, hrw⟩ := Forcing.isPredenseBelow_iff.mp hpred
    (generalAbrahamOrderIso α r) ((generalAbrahamOrderIso α).map_rel_iff.mpr hrq)
  obtain ⟨t, htr, htw⟩ := Forcing.compat_iff.mp hrw
  obtain ⟨s, hst, ξ, hξ, hγeq⟩ :=
    mem_abrahamClubWitness_iff.mp (isLowerSet_abrahamClubWitness α ⟨γ, hγ⟩ htw hw)
  have hs_eq : (generalAbrahamOrderIso α).symm t = s :=
    GeneralAbrahamCond.toZFSet_injective ((generalAbrahamOrderIso_symm_toZFSet t).trans hst.symm)
  refine ⟨s, ?_, ξ, hξ, hγeq⟩
  rw [← hs_eq, ← (generalAbrahamOrderIso α).symm_apply_apply r]
  exact (generalAbrahamOrderIso α).symm.map_rel_iff.mpr htr

/-! ### 2. Indecomposability and Disjoint Tower-Height Gaps -/

/-- Left multiplication by $2$ preserves $[0, \alpha)$ for every infinite additively
indecomposable countable ordinal $\alpha$. -/
theorem IsInfAddIndecomposableCountable.two_mul_lt {α ξ : Ordinal.{u}}
    (hα : IsInfAddIndecomposableCountable α) (hξ : ξ < α) : 2 * ξ < α := by
  have h2ω : (2 : Ordinal.{u}) * Ordinal.omega0 = Ordinal.omega0 :=
    Ordinal.mul_omega0 zero_lt_two (Ordinal.natCast_lt_omega0 2)
  have hdiv : 2 * ξ = Ordinal.omega0 * (ξ / Ordinal.omega0) + 2 * (ξ % Ordinal.omega0) := by
    conv_lhs => rw [← Ordinal.div_add_mod ξ Ordinal.omega0]
    rw [mul_add, ← mul_assoc, h2ω]
  rw [hdiv]
  exact hα.add_lt ((Ordinal.mul_div_le ξ Ordinal.omega0).trans_lt hξ)
    ((Ordinal.isPrincipal_mul_omega0 (Ordinal.natCast_lt_omega0 2)
      (Ordinal.mod_lt ξ Ordinal.omega0_ne_zero)).trans_le hα.omega0_le)

private lemma exists_ordHeight_gap_of_strictMono {α : Ordinal.{u}}
    (hα : IsInfAddIndecomposableCountable α) (q : GeneralAbrahamCond α)
    {d : Ordinal.{u} → Ordinal.{u}} (hd : ∀ ⦃ξ η : Ordinal.{u}⦄, ξ < η → η ≤ α → d ξ < d η) :
    ∃ ζ : Ordinal.{u}, 1 ≤ ζ ∧ ζ + 2 < α ∧
      ∀ ν ≤ q.len, ¬ (d ζ ≤ ZFSet.ordHeight (q.models ν) ∧
        ZFSet.ordHeight (q.models ν) < d (ζ + 2)) := by
  by_contra! hall
  let idx (ξ : Set.Iio α) : Ordinal.{u} := 2 * (1 + ξ.1)
  have hidx_ge (ξ : Set.Iio α) : 1 ≤ idx ξ :=
    le_self_add.trans (Ordinal.le_mul_right (1 + ξ.1) zero_lt_two)
  have hidx_lt (ξ : Set.Iio α) : idx ξ < α := hα.two_mul_lt (hα.add_lt hα.one_lt ξ.2)
  have hidx2_lt (ξ : Set.Iio α) : idx ξ + 2 < α := hα.add_lt (hidx_lt ξ) (hα.natCast_lt 2)
  choose ν hν_le hν_ge hν_lt using fun ξ : Set.Iio α ↦ hall (idx ξ) (hidx_ge ξ) (hidx2_lt ξ)
  have hν_strict : ∀ ⦃ξ₁ ξ₂ : Set.Iio α⦄, ξ₁ < ξ₂ → ν ξ₁ < ν ξ₂ := fun ξ₁ ξ₂ hlt ↦ by
    have hstep : idx ξ₁ + 2 ≤ idx ξ₂ := by
      simpa [idx, mul_add] using
        (Ordinal.isNormal_mul_right (a := (2 : Ordinal.{u})) zero_lt_two).monotone
          (Order.add_one_le_of_lt ((Ordinal.isNormal_add_right 1).strictMono hlt))
    have hd_le : d (idx ξ₁ + 2) ≤ d (idx ξ₂) :=
      (eq_or_lt_of_le hstep).elim (fun h ↦ h ▸ le_rfl) fun hlt' ↦ (hd hlt' (hidx_lt ξ₂).le).le
    have hord_lt : ZFSet.ordHeight (q.models (ν ξ₁)) < ZFSet.ordHeight (q.models (ν ξ₂)) :=
      ((hν_lt ξ₁).trans_le hd_le).trans_le (hν_ge ξ₂)
    exact lt_of_not_ge fun hge ↦ (hord_lt.trans_le (q.ordHeight_models_mono hge (hν_le ξ₁))).false
  have hle_ν (ξ : Ordinal.{u}) : ∀ hξ : ξ < α, ξ ≤ ν ⟨ξ, hξ⟩ := by
    induction ξ using WellFoundedLT.induction with
    | ind ξ ih =>
      exact fun hξ ↦ le_of_forall_lt fun ξ' hξ' ↦
        (ih ξ' hξ' (hξ'.trans hξ)).trans_lt (hν_strict (Subtype.mk_lt_mk.mpr hξ'))
  have hlen1 : q.len + 1 < α := hα.add_one_lt q.len_lt
  exact (not_le_of_gt (Order.lt_add_one_iff.mpr le_rfl))
    ((hle_ν (q.len + 1) hlen1).trans (hν_le ⟨q.len + 1, hlen1⟩))

private lemma exists_max_lt_and_succ_ge_of_gap {α : Ordinal.{u}} (q : GeneralAbrahamCond α)
    {δ₀ δ₂ : Ordinal.{u}} (hδ₀₂ : δ₀ < δ₂) (h0 : ZFSet.ordHeight (q.models 0) < δ₀)
    (htop : δ₂ ≤ ZFSet.ordHeight (q.models q.len))
    (hgap : ∀ ν ≤ q.len,
      ¬ (δ₀ ≤ ZFSet.ordHeight (q.models ν) ∧ ZFSet.ordHeight (q.models ν) < δ₂)) :
    ∃ η < q.len, ZFSet.ordHeight (q.models η) < δ₀ ∧
      δ₂ ≤ ZFSet.ordHeight (q.models (η + 1)) := by
  let I : Set Ordinal.{u} := {ξ : Ordinal.{u} | ξ ≤ q.len ∧ ZFSet.ordHeight (q.models ξ) < δ₀}
  have h0I : (0 : Ordinal.{u}) ∈ I := ⟨zero_le, h0⟩
  have hI_bdd : BddAbove I := ⟨q.len, fun _ h ↦ h.1⟩
  let η : Ordinal.{u} := sSup I
  have hη_le : η ≤ q.len := csSup_le ⟨0, h0I⟩ fun _ h ↦ h.1
  have hηI : η ∈ I := by
    by_contra hnotI
    have hη_lim : Order.IsSuccLimit η := by
      rcases Ordinal.zero_or_succ_or_isSuccLimit η with h | ⟨θ, hθ⟩ | hlim
      · exact False.elim (hnotI (h ▸ h0I))
      · rw [Order.succ_eq_add_one] at hθ
        have hle_θ : η ≤ θ := csSup_le ⟨0, h0I⟩ fun ξ hξ ↦
          Order.lt_add_one_iff.mp (lt_of_le_of_ne (hθ.symm ▸ le_csSup hI_bdd hξ)
            fun heq ↦ hnotI (hθ ▸ heq ▸ hξ))
        exact absurd (hθ.symm ▸ hle_θ) (not_le_of_gt (Order.lt_add_one_iff.mpr le_rfl))
      · exact hlim
    have hlim_le : ZFSet.ordHeight (q.models η) ≤ δ₀ := by
      rw [q.ordHeight_models_limit hη_le hη_lim]; refine ciSup_le' fun ξ ↦ ?_
      obtain ⟨ξ', hξ'I, hξlt⟩ := (lt_csSup_iff hI_bdd ⟨0, h0I⟩).mp ξ.2
      exact ((q.ordHeight_models_strictMono hξlt hξ'I.1).trans hξ'I.2).le
    have hge_δ₀ : δ₀ ≤ ZFSet.ordHeight (q.models η) := le_of_not_gt fun hlt ↦ hnotI ⟨hη_le, hlt⟩
    exact hgap η hη_le ⟨hge_δ₀, (le_antisymm hlim_le hge_δ₀) ▸ hδ₀₂⟩
  have hη_lt_len : η < q.len :=
    lt_of_le_of_ne hη_le fun h ↦ ((hηI.2.trans hδ₀₂).trans_le (h ▸ htop)).false
  have hη1_le : η + 1 ≤ q.len := Order.add_one_le_of_lt hη_lt_len
  have hsucc_ge_δ₀ : δ₀ ≤ ZFSet.ordHeight (q.models (η + 1)) :=
    le_of_not_gt fun hlt ↦ (not_le_of_gt (Order.lt_add_one_iff.mpr le_rfl))
      (le_csSup hI_bdd ⟨hη1_le, hlt⟩)
  exact ⟨η, hη_lt_len, hηI.2, le_of_not_gt fun hlt ↦ hgap (η + 1) hη1_le ⟨hsucc_ge_δ₀, hlt⟩⟩

/-! ### 3. Model Insertion and Gap-Freezing Extension -/

private noncomputable def shiftIdx (η ξ : Ordinal.{u}) : Ordinal.{u} :=
  if ξ ≤ η then ξ else if ξ < η + Ordinal.omega0 then ξ + 1 else ξ

private lemma lt_add_omega0_self (η : Ordinal.{u}) : η < η + Ordinal.omega0 := by
  simp [Ordinal.omega0_pos]

private lemma add_one_lt_add_omega0_self (η : Ordinal.{u}) : η + 1 < η + Ordinal.omega0 :=
  (Ordinal.isNormal_add_right η).strictMono Ordinal.one_lt_omega0

private lemma shiftIdx_of_le {η ξ : Ordinal.{u}} (h : ξ ≤ η) : shiftIdx η ξ = ξ :=
  ite_eq_left_iff.mpr fun hc ↦ absurd h hc

private lemma shiftIdx_of_gt_of_lt_add_omega0 {η ξ : Ordinal.{u}} (h₁ : η < ξ)
    (h₂ : ξ < η + Ordinal.omega0) : shiftIdx η ξ = ξ + 1 := by
  simp [shiftIdx, not_le_of_gt h₁, h₂]

private lemma shiftIdx_of_add_omega0_le {η ξ : Ordinal.{u}} (h : η + Ordinal.omega0 ≤ ξ) :
    shiftIdx η ξ = ξ := by
  simp [shiftIdx, not_le_of_gt ((lt_add_omega0_self η).trans_le h), not_lt_of_ge h]

private lemma add_omega0_le_of_gt_of_isSuccLimit {η δ : Ordinal.{u}} (hgt : η < δ)
    (hlim : Order.IsSuccLimit δ) : η + Ordinal.omega0 ≤ δ := by
  rw [Ordinal.add_le_iff_of_isSuccLimit Ordinal.isSuccLimit_omega0]
  intro d hd; obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hd
  suffices hlt : ∀ k : ℕ, η + (k : Ordinal.{u}) < δ from (hlt n).le
  intro k; induction k with
  | zero => simpa using hgt
  | succ k ih => rw [Nat.cast_add_one, ← add_assoc]; exact hlim.add_one_lt ih

private lemma shiftIdx_strictMono (η : Ordinal.{u}) : StrictMono (shiftIdx η) := by
  intro ξ₁ ξ₂ hlt
  have hlimω : Order.IsSuccLimit (η + Ordinal.omega0) :=
    Ordinal.isSuccLimit_add η Ordinal.isSuccLimit_omega0
  by_cases h₁ : ξ₁ ≤ η
  · rw [shiftIdx_of_le h₁]
    by_cases h₂ : ξ₂ ≤ η
    · rwa [shiftIdx_of_le h₂]
    · by_cases h₂ω : ξ₂ < η + Ordinal.omega0
      · rw [shiftIdx_of_gt_of_lt_add_omega0 (lt_of_not_ge h₂) h₂ω]
        exact hlt.trans (Order.lt_add_one_iff.mpr le_rfl)
      · rwa [shiftIdx_of_add_omega0_le (le_of_not_gt h₂ω)]
  · have h₁gt : η < ξ₁ := lt_of_not_ge h₁
    by_cases h₁ω : ξ₁ < η + Ordinal.omega0
    · rw [shiftIdx_of_gt_of_lt_add_omega0 h₁gt h₁ω]
      by_cases h₂ω : ξ₂ < η + Ordinal.omega0
      · rw [shiftIdx_of_gt_of_lt_add_omega0 (h₁gt.trans hlt) h₂ω, ← Order.succ_eq_add_one,
          ← Order.succ_eq_add_one]
        exact Order.succ_lt_succ hlt
      · rw [shiftIdx_of_add_omega0_le (le_of_not_gt h₂ω)]
        exact (hlimω.add_one_lt h₁ω).trans_le (le_of_not_gt h₂ω)
    · rw [shiftIdx_of_add_omega0_le (le_of_not_gt h₁ω),
        shiftIdx_of_add_omega0_le ((le_of_not_gt h₁ω).trans hlt.le)]
      exact hlt

private lemma eq_add_one_or_exists_shiftIdx (η ζ : Ordinal.{u}) :
    ζ = η + 1 ∨ ∃ ξ, shiftIdx η ξ = ζ := by
  by_cases hle : ζ ≤ η
  · exact .inr ⟨ζ, shiftIdx_of_le hle⟩
  have hgt : η < ζ := lt_of_not_ge hle
  by_cases heq : ζ = η + 1
  · exact .inl heq
  have hgt1 : η + 1 < ζ := lt_of_le_of_ne (Order.add_one_le_of_lt hgt) (Ne.symm heq)
  by_cases hω : ζ < η + Ordinal.omega0
  · rcases Ordinal.zero_or_succ_or_isSuccLimit ζ with rfl | ⟨θ, hθ⟩ | hlim
    · exact absurd hgt (not_lt_of_ge zero_le)
    · rw [Order.succ_eq_add_one] at hθ
      have hηθ : η < θ := lt_of_not_ge fun hθle ↦ (not_le_of_gt hgt1) (hθ ▸ Order.succ_le_succ hθle)
      have hθω : θ < η + Ordinal.omega0 := (Order.lt_add_one_iff.mpr le_rfl).trans (hθ.symm ▸ hω)
      exact .inr ⟨θ, (shiftIdx_of_gt_of_lt_add_omega0 hηθ hθω).trans hθ⟩
    · exact absurd hω (not_lt_of_ge (add_omega0_le_of_gt_of_isSuccLimit hgt hlim))
  · exact .inr ⟨ζ, shiftIdx_of_add_omega0_le (le_of_not_gt hω)⟩

private lemma shiftIdx_add_one_of_gt {η ξ : Ordinal.{u}} (hgt : η < ξ) :
    shiftIdx η ξ + 1 = shiftIdx η (ξ + 1) := by
  have hlimω : Order.IsSuccLimit (η + Ordinal.omega0) :=
    Ordinal.isSuccLimit_add η Ordinal.isSuccLimit_omega0
  by_cases hω : ξ < η + Ordinal.omega0
  · rw [shiftIdx_of_gt_of_lt_add_omega0 hgt hω,
      shiftIdx_of_gt_of_lt_add_omega0 (hgt.trans (Order.lt_add_one_iff.mpr le_rfl))
        (hlimω.add_one_lt hω)]
  · have hge : η + Ordinal.omega0 ≤ ξ := le_of_not_gt hω
    rw [shiftIdx_of_add_omega0_le hge,
      shiftIdx_of_add_omega0_le (hge.trans (Order.lt_add_one_iff.mpr le_rfl).le)]

/-- Inserting a single countable elementary submodel $\tilde{M} \in \mathcal{S}$ strictly between
$M^q_\eta$ and $M^q_{\eta + 1}$ with $f_q(M^q_\eta) \subseteq \tilde{M}$,
$f_r(\tilde{M}) = \{(\gamma_1 + 1).\text{toZFSet}\}$, and $\mathcal{W}_r = \mathcal{W}_q$ yields a
valid extension $r \le q$ in $\mathbb{P}[\alpha]$ that excludes $(\delta_{\tilde{M}}, \gamma_1 + 1]$
from the model heights of all further extensions. -/
theorem GeneralAbrahamCond.exists_insert_model_extension {α : Ordinal.{u}}
    (hα : IsInfAddIndecomposableCountable α) (q : GeneralAbrahamCond α) {η : Ordinal.{u}}
    (hη : η < q.len) {mTilde : ZFSet.{u}} (hmTilde : mTilde ∈ ZFSet.countableElemSubmodels)
    (hη_mem : q.models η ∈ mTilde) (hm_mem_succ : mTilde ∈ q.models (η + 1))
    (hside_sub : q.side η ⊆ mTilde) {γ₁ : Ordinal.{u}}
    (hγ₁_mem : (γ₁ + 1).toZFSet ∈ q.models (η + 1)) :
    ∃ r : GeneralAbrahamCond α, r ≤ q ∧
      r.modelsSet = insert mTilde q.modelsSet ∧
      r.witnessSet = q.witnessSet ∧
      ∀ t : GeneralAbrahamCond α, t ≤ r → ∀ ν ≤ t.len,
        ZFSet.ordHeight (t.models ν) ≤ ZFSet.ordHeight mTilde ∨
          γ₁ + 1 < ZFSet.ordHeight (t.models ν) := by
  have hη1_le : η + 1 ≤ q.len := Order.add_one_le_of_lt hη
  have hord_lt_m : ZFSet.ordHeight (q.models η) < ZFSet.ordHeight mTilde :=
    ZFSet.ordHeight_lt_of_mem_countableElemSubmodels (q.models_mem η hη.le) hmTilde hη_mem
  have hord_m_lt : ZFSet.ordHeight mTilde < ZFSet.ordHeight (q.models (η + 1)) :=
    ZFSet.ordHeight_lt_of_mem_countableElemSubmodels hmTilde (q.models_mem (η + 1) hη1_le)
      hm_mem_succ
  have hm_notMem_q : mTilde ∉ q.modelsSet := fun hmem ↦ by
    obtain ⟨ν, hν, hνeq⟩ := GeneralAbrahamCond.mem_modelsSet_iff.mp hmem
    rcases le_or_gt ν η with hνη | hην
    · exact ((q.ordHeight_models_mono hνη hη.le).trans_lt (hνeq ▸ hord_lt_m)).false
    · exact ((hνeq ▸ hord_m_lt).trans_le
        (q.ordHeight_models_mono (Order.add_one_le_of_lt hην) hν)).false
  let z₀ : ZFSet.{u} := (γ₁ + 1).toZFSet
  let len' : Ordinal.{u} := shiftIdx η q.len
  let stepFn (f : Ordinal.{u} → ZFSet.{u}) (v : ZFSet.{u}) (ζ : Ordinal.{u}) : ZFSet.{u} :=
    if ζ ≤ η then f ζ else if ζ = η + 1 then v
    else if ζ < η + Ordinal.omega0 then f (Ordinal.pred ζ) else f ζ
  let models' : Ordinal.{u} → ZFSet.{u} := stepFn q.models mTilde
  let side' : Ordinal.{u} → ZFSet.{u} := stepFn q.side {z₀}
  let witness' : Set Ordinal.{u} := shiftIdx η '' q.witness
  have hstep_add_one (f : Ordinal.{u} → ZFSet.{u}) (v : ZFSet.{u}) :
      stepFn f v (η + 1) = v := by simp [stepFn, not_le_of_gt (Order.lt_add_one_iff.mpr le_rfl)]
  have hstep_shift (f : Ordinal.{u} → ZFSet.{u}) (v : ZFSet.{u}) (ξ : Ordinal.{u}) :
      stepFn f v (shiftIdx η ξ) = f ξ := by
    have hlimω := Ordinal.isSuccLimit_add η Ordinal.isSuccLimit_omega0
    by_cases h₁ : ξ ≤ η
    · rw [shiftIdx_of_le h₁]; simp [stepFn, h₁]
    · have hgt : η < ξ := lt_of_not_ge h₁
      by_cases hω : ξ < η + Ordinal.omega0
      · have hne1 : ξ + 1 ≠ η + 1 :=
          ((Order.add_one_le_of_lt hgt).trans_lt (Order.lt_add_one_iff.mpr le_rfl)).ne'
        rw [shiftIdx_of_gt_of_lt_add_omega0 hgt hω]
        simp [stepFn, not_le_of_gt (hgt.trans (Order.lt_add_one_iff.mpr le_rfl)), hne1,
          hlimω.add_one_lt hω, Ordinal.pred_add_one]
      · have hge : η + Ordinal.omega0 ≤ ξ := le_of_not_gt hω
        rw [shiftIdx_of_add_omega0_le hge]
        simp [stepFn, not_le_of_gt hgt, ((add_one_lt_add_omega0_self η).trans_le hge).ne', hω]
  have hm_add_one : models' (η + 1) = mTilde := hstep_add_one q.models mTilde
  have hs_add_one : side' (η + 1) = {z₀} := hstep_add_one q.side {z₀}
  have hm_shift (ξ : Ordinal.{u}) : models' (shiftIdx η ξ) = q.models ξ :=
    hstep_shift q.models mTilde ξ
  have hs_shift (ξ : Ordinal.{u}) : side' (shiftIdx η ξ) = q.side ξ := hstep_shift q.side {z₀} ξ
  have hη1_lt_len' : η + 1 < len' := by
    change η + 1 < shiftIdx η q.len; by_cases hω : q.len < η + Ordinal.omega0
    · exact (shiftIdx_of_gt_of_lt_add_omega0 hη hω).symm ▸
        hη1_le.trans_lt (Order.lt_add_one_iff.mpr le_rfl)
    · exact (shiftIdx_of_add_omega0_le (le_of_not_gt hω)).symm ▸
        (add_one_lt_add_omega0_self η).trans_le (le_of_not_gt hω)
  have hlen'_lt : len' < α := by
    change shiftIdx η q.len < α; by_cases hω : q.len < η + Ordinal.omega0
    · exact (shiftIdx_of_gt_of_lt_add_omega0 hη hω).symm ▸ hα.add_one_lt q.len_lt
    · exact (shiftIdx_of_add_omega0_le (le_of_not_gt hω)).symm ▸ q.len_lt
  have hM_range : (ZFSet.range fun ζ : Set.Iic len' ↦ models' ζ.1) = insert mTilde q.modelsSet := by
    ext z; rw [ZFSet.mem_range, ZFSet.mem_insert_iff, GeneralAbrahamCond.mem_modelsSet_iff]
    refine ⟨fun ⟨⟨ζ, hζ⟩, hzeq⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases eq_add_one_or_exists_shiftIdx η ζ with rfl | ⟨ξ, rfl⟩
      · exact .inl (hzeq.symm.trans hm_add_one)
      · exact .inr ⟨ξ, (shiftIdx_strictMono η).le_iff_le.mp hζ, (hm_shift ξ).symm.trans hzeq⟩
    · exact h.elim (fun hz ↦ ⟨⟨η + 1, hη1_lt_len'.le⟩, hm_add_one.trans hz.symm⟩)
        fun ⟨ξ, hξ, hz⟩ ↦ ⟨⟨shiftIdx η ξ, (shiftIdx_strictMono η).monotone hξ⟩,
          (hm_shift ξ).trans hz⟩
  have hF_range : (ZFSet.range fun ζ : Set.Iic len' ↦ ZFSet.pair (models' ζ.1) (side' ζ.1)) =
      insert (ZFSet.pair mTilde {z₀}) q.sideGraph := by
    ext z; rw [ZFSet.mem_range, ZFSet.mem_insert_iff, GeneralAbrahamCond.mem_sideGraph_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨ζ, hζ⟩, rfl⟩; rcases eq_add_one_or_exists_shiftIdx η ζ with rfl | ⟨ξ, rfl⟩
      · left; rw [hm_add_one, hs_add_one]
      · right; refine ⟨ξ, (shiftIdx_strictMono η).le_iff_le.mp hζ, ?_⟩; rw [hm_shift, hs_shift]
    · rintro (rfl | ⟨ξ, hξ, rfl⟩)
      · refine ⟨⟨η + 1, hη1_lt_len'.le⟩, ?_⟩; rw [hm_add_one, hs_add_one]
      · refine ⟨⟨shiftIdx η ξ, (shiftIdx_strictMono η).monotone hξ⟩, ?_⟩; rw [hm_shift, hs_shift]
  have hW_set : ((ZFSet.range fun ζ : Set.Iic len' ↦ models' ζ.1).sep
      fun z ↦ ∃ ζ ∈ witness', ζ ≤ len' ∧ models' ζ = z) = q.witnessSet := by
    ext z; rw [ZFSet.mem_sep, GeneralAbrahamCond.mem_witnessSet_iff]
    refine ⟨fun ⟨_, _, ⟨ξ, hξw, rfl⟩, _, hz⟩ ↦ ⟨ξ, hξw, (hm_shift ξ).symm.trans hz⟩,
      fun ⟨ξ, hξw, hz⟩ ↦ ?_⟩
    have hξle : shiftIdx η ξ ≤ len' := (shiftIdx_strictMono η).monotone (q.witness_subset hξw)
    exact ⟨ZFSet.mem_range.mpr ⟨⟨shiftIdx η ξ, hξle⟩, (hm_shift ξ).trans hz⟩,
      shiftIdx η ξ, ⟨ξ, hξw, rfl⟩, hξle, (hm_shift ξ).trans hz⟩
  let r : GeneralAbrahamCond α :=
    { len := len', models := models', side := side', witness := witness', len_lt := hlen'_lt
      models_mem := fun ζ hζ ↦ (eq_add_one_or_exists_shiftIdx η ζ).elim
        (fun h ↦ h ▸ hm_add_one ▸ hmTilde)
        fun ⟨ξ, hξ⟩ ↦ hξ ▸ hm_shift ξ ▸ q.models_mem ξ ((shiftIdx_strictMono η).le_iff_le.mp
          (hξ.symm ▸ hζ))
      models_strictMem := fun ζ₁ ζ₂ hlt hζ₂ ↦ by
        rcases eq_add_one_or_exists_shiftIdx η ζ₁ with rfl | ⟨ξ₁, rfl⟩
        · rcases eq_add_one_or_exists_shiftIdx η ζ₂ with rfl | ⟨ξ₂, rfl⟩
          · exact hlt.false.elim
          · have hη_lt_ξ₂ : η < ξ₂ := lt_of_not_ge fun hle ↦
              ((shiftIdx_of_le hle ▸ hlt).trans_le
                (hle.trans (Order.lt_add_one_iff.mpr le_rfl).le)).false
            rw [hm_add_one, hm_shift]
            exact q.models_subset_of_le (Order.add_one_le_of_lt hη_lt_ξ₂)
              ((shiftIdx_strictMono η).le_iff_le.mp hζ₂) hm_mem_succ
        · rcases eq_add_one_or_exists_shiftIdx η ζ₂ with rfl | ⟨ξ₂, rfl⟩
          · have hξ₁_le : ξ₁ ≤ η := le_of_not_gt fun hgt ↦ by
              have h2 := (shiftIdx_strictMono η).monotone (Order.add_one_le_of_lt hgt)
              rw [shiftIdx_of_gt_of_lt_add_omega0 (Order.lt_add_one_iff.mpr le_rfl)
                (add_one_lt_add_omega0_self η)] at h2
              exact (((Order.lt_add_one_iff.mpr le_rfl).trans_le h2).trans hlt).false
            rw [hm_shift, hm_add_one]
            exact (eq_or_lt_of_le hξ₁_le).elim (fun h ↦ h ▸ hη_mem) fun hξ₁_lt ↦
              (ZFSet.isTransitive_of_mem_countableElemSubmodels hmTilde).mem_trans
                (q.models_strictMem hξ₁_lt hη.le) hη_mem
          · rw [hm_shift, hm_shift]
            exact q.models_strictMem ((shiftIdx_strictMono η).lt_iff_lt.mp hlt)
              ((shiftIdx_strictMono η).le_iff_le.mp hζ₂)
      models_continuous := fun δ hδ hlim ↦ by
        rcases le_or_gt δ η with hδη | hηδ
        · have hδ_eq : shiftIdx η δ = δ := shiftIdx_of_le hδη
          rw [← hδ_eq, hm_shift, hδ_eq, q.models_continuous δ (hδη.trans hη.le) hlim]
          refine congrArg ZFSet.iUnion (funext fun ξ ↦ ?_)
          have hξ_eq : shiftIdx η ξ.1 = ξ.1 := shiftIdx_of_le (ξ.2.le.trans hδη)
          rw [← hξ_eq, hm_shift, hξ_eq]
        · have hω_le : η + Ordinal.omega0 ≤ δ := add_omega0_le_of_gt_of_isSuccLimit hηδ hlim
          have hδ_eq : shiftIdx η δ = δ := shiftIdx_of_add_omega0_le hω_le
          have hδ_q : δ ≤ q.len := (shiftIdx_strictMono η).le_iff_le.mp (hδ_eq.symm ▸ hδ)
          rw [← hδ_eq, hm_shift, hδ_eq, q.models_continuous δ hδ_q hlim]
          ext w; rw [ZFSet.mem_iUnion, ZFSet.mem_iUnion]; constructor
          · exact fun ⟨ξ, hw⟩ ↦ ⟨⟨shiftIdx η ξ.1, (shiftIdx_strictMono η ξ.2).trans_eq hδ_eq⟩,
              (hm_shift ξ.1).symm ▸ hw⟩
          · rintro ⟨ζ, hw⟩
            rcases eq_add_one_or_exists_shiftIdx η ζ.1 with hζ1 | ⟨ξ, hξeq⟩
            · exact ⟨⟨η + 1, (add_one_lt_add_omega0_self η).trans_le hω_le⟩,
                (ZFSet.isTransitive_of_mem_countableElemSubmodels
                  (q.models_mem (η + 1) hη1_le)).mem_trans (hm_add_one ▸ hζ1 ▸ hw) hm_mem_succ⟩
            · exact ⟨⟨ξ, (shiftIdx_strictMono η).lt_iff_lt.mp
                  ((hξeq.trans_lt ζ.2).trans_eq hδ_eq.symm)⟩, hm_shift ξ ▸ hξeq ▸ hw⟩
      models_gt := fun ζ hζ ↦ (eq_add_one_or_exists_shiftIdx η ζ).elim
        (fun h ↦ (hη1_lt_len'.trans (h ▸ hζ)).false.elim)
        fun ⟨ξ, hξ⟩ ↦ hξ ▸ (hm_shift ξ).trans
          (q.models_gt ξ ((shiftIdx_strictMono η).lt_iff_lt.mp (hξ.symm ▸ hζ)))
      side_finite := fun ζ hζ ↦ (eq_add_one_or_exists_shiftIdx η ζ).elim
        (fun h ↦ by rw [h, hs_add_one, ZFSet.coe_singleton]; exact Set.finite_singleton _)
        fun ⟨ξ, hξ⟩ ↦ by
          rw [← hξ, hs_shift]
          exact q.side_finite ξ ((shiftIdx_strictMono η).le_iff_le.mp (hξ ▸ hζ))
      side_subset_succ := fun ζ hζ ↦ by
        rcases eq_add_one_or_exists_shiftIdx η ζ with rfl | ⟨ξ, rfl⟩
        · have hsucc_eq : (η + 1) + 1 = shiftIdx η (η + 1) :=
            (shiftIdx_of_gt_of_lt_add_omega0 (Order.lt_add_one_iff.mpr le_rfl)
              (add_one_lt_add_omega0_self η)).symm
          rw [hs_add_one, hsucc_eq, hm_shift]
          exact fun w hw ↦ ZFSet.mem_singleton.mp hw ▸ hγ₁_mem
        · have hξ_lt : ξ < q.len := (shiftIdx_strictMono η).lt_iff_lt.mp hζ
          rcases lt_trichotomy ξ η with hξη | rfl | hηξ
          · rw [hs_shift, shiftIdx_of_le hξη.le,
              ← shiftIdx_of_le (Order.add_one_le_of_lt hξη), hm_shift]
            exact q.side_subset_succ ξ hξ_lt
          · rw [hs_shift, shiftIdx_of_le le_rfl, hm_add_one]; exact hside_sub
          · rw [hs_shift, shiftIdx_add_one_of_gt hηξ, hm_shift]; exact q.side_subset_succ ξ hξ_lt
      side_len_subset := (hs_shift q.len).symm ▸ q.side_len_subset
      side_gt := fun ζ hζ ↦ (eq_add_one_or_exists_shiftIdx η ζ).elim
        (fun h ↦ (hη1_lt_len'.trans (h ▸ hζ)).false.elim)
        fun ⟨ξ, hξ⟩ ↦ hξ ▸ (hs_shift ξ).trans
          (q.side_gt ξ ((shiftIdx_strictMono η).lt_iff_lt.mp (hξ.symm ▸ hζ)))
      witness_subset := fun _ ⟨ξ, hξw, hξeq⟩ ↦
        hξeq ▸ (shiftIdx_strictMono η).monotone (q.witness_subset hξw)
      witness_restrict_mem := by
        rintro _ ⟨ξ, hξw, rfl⟩
        have hξle : ξ ≤ q.len := q.witness_subset hξw
        rw [hm_shift, rawRestrictZF_def, hW_set, hM_range, hF_range]
        let Q := q.models ξ
        have hQ : Q ∈ ZFSet.countableElemSubmodels := q.models_mem ξ hξle
        have hQ_tr := ZFSet.isTransitive_of_mem_countableElemSubmodels hQ
        have hq_mem : q.restrictZF Q ∈ Q := q.restrictZF_mem_of_mem_witness hξw
        rw [GeneralAbrahamCond.restrictZF_def] at hq_mem
        rcases le_or_gt ξ η with hξη | hηξ
        · have hm_notQ : mTilde ∉ Q := fun hmQ ↦
            (((q.ordHeight_models_mono hξη hη.le).trans_lt hord_lt_m).trans
              (ZFSet.ordHeight_lt_of_mem_countableElemSubmodels hmTilde hQ hmQ)).false
          have hA_eq : insert mTilde q.modelsSet ∩ Q = q.modelsSet ∩ Q := by
            ext w; simp only [ZFSet.mem_inter, ZFSet.mem_insert_iff]
            exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.resolve_left fun heq ↦ hm_notQ (heq ▸ h2), h2⟩,
              fun ⟨h1, h2⟩ ↦ ⟨.inr h1, h2⟩⟩
          have hB_eq : ZFSet.zfRestrict (insert (ZFSet.pair mTilde {z₀}) q.sideGraph)
              (q.modelsSet ∩ Q) = ZFSet.zfRestrict q.sideGraph (q.modelsSet ∩ Q) := by
            ext w; simp only [ZFSet.mem_zfRestrict_iff, ZFSet.mem_insert_iff, ZFSet.mem_inter]
            exact and_congr_left fun ⟨x, ⟨_, hxQ⟩, y, hwxy⟩ ↦
              ⟨fun h ↦ h.resolve_left fun heq ↦ hm_notQ
                ((ZFSet.pair_injective (hwxy.symm.trans heq)).1 ▸ hxQ), fun h ↦ .inr h⟩
          rw [hA_eq, hB_eq]; exact hq_mem
        · rw [zfTriple_def] at hq_mem ⊢
          obtain ⟨hA_Q, hBC_Q⟩ := mem_of_pair_mem_of_isTransitiveI hQ_tr hq_mem
          obtain ⟨hB_Q, hC_Q⟩ := mem_of_pair_mem_of_isTransitiveI hQ_tr hBC_Q
          have hsubQ : q.models (η + 1) ⊆ Q :=
            q.models_subset_of_le (Order.add_one_le_of_lt hηξ) hξle
          have hmQ : mTilde ∈ Q := hsubQ hm_mem_succ
          have hz₀Q : z₀ ∈ Q := hsubQ hγ₁_mem
          have hA_eq : insert mTilde q.modelsSet ∩ Q = insert mTilde (q.modelsSet ∩ Q) := by
            ext w; simp only [ZFSet.mem_inter, ZFSet.mem_insert_iff]
            exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim .inl fun hM ↦ .inr ⟨hM, h2⟩,
              fun h ↦ h.elim (fun hw ↦ ⟨.inl hw, hw ▸ hmQ⟩) fun ⟨hM, h2⟩ ↦ ⟨.inr hM, h2⟩⟩
          have hB_eq : ZFSet.zfRestrict (insert (ZFSet.pair mTilde {z₀}) q.sideGraph)
              (insert mTilde (q.modelsSet ∩ Q)) =
              insert (ZFSet.pair mTilde {z₀})
                (ZFSet.zfRestrict q.sideGraph (q.modelsSet ∩ Q)) := by
            ext w; simp only [ZFSet.mem_zfRestrict_iff, ZFSet.mem_insert_iff, ZFSet.mem_inter]
            constructor
            · rintro ⟨rfl | hwG, x, rfl | ⟨hxM, hxQ⟩, y, hw_eq⟩
              · exact .inl rfl
              · obtain ⟨rfl, _⟩ := ZFSet.pair_injective hw_eq; exact .inl rfl
              · obtain ⟨ν, hν, hνp⟩ := GeneralAbrahamCond.mem_sideGraph_iff.mp hwG
                obtain ⟨hνm, _⟩ := ZFSet.pair_injective (hνp.trans hw_eq)
                exact absurd (GeneralAbrahamCond.mem_modelsSet_iff.mpr ⟨ν, hν, hνm⟩) hm_notMem_q
              · exact .inr ⟨hwG, x, ⟨hxM, hxQ⟩, y, hw_eq⟩
            · rintro (rfl | ⟨hwG, x, ⟨hxM, hxQ⟩, y, hw_eq⟩)
              · exact ⟨.inl rfl, mTilde, .inl rfl, {z₀}, rfl⟩
              · exact ⟨.inr hwG, x, .inr ⟨hxM, hxQ⟩, y, hw_eq⟩
          have h1 : Cardinal.aleph0 ≤ Cardinal.aleph 1 := Cardinal.aleph0_lt_aleph_one.le
          rw [hA_eq, hB_eq]
          exact hQ.2.pair_mem h1 (elemSubmodel_insert_memI h1 hQ.2 hmQ hA_Q)
            (hQ.2.pair_mem h1 (elemSubmodel_insert_memI h1 hQ.2
              (hQ.2.pair_mem h1 hmQ (hQ.2.singleton_mem h1 hz₀Q)) hB_Q) hC_Q) }
  have hr_modelsSet : r.modelsSet = insert mTilde q.modelsSet := by
    rw [GeneralAbrahamCond.modelsSet_def]; exact hM_range
  have hr_witnessSet : r.witnessSet = q.witnessSet := by
    rw [GeneralAbrahamCond.witnessSet_def, GeneralAbrahamCond.modelsSet_def]; exact hW_set
  have hrq : r ≤ q := by
    rw [GeneralAbrahamCond.le_iff, hr_modelsSet, hr_witnessSet]
    refine ⟨fun _ hz ↦ ZFSet.mem_insert_iff.mpr (.inr hz), fun ξ hξ ζ hζ heq ↦ ?_, fun _ hz ↦ hz⟩
    have hζ_ne : ζ ≠ η + 1 := fun h ↦
      hm_notMem_q (GeneralAbrahamCond.mem_modelsSet_iff.mpr
        ⟨ξ, hξ, (hm_add_one.symm.trans (h ▸ heq)).symm⟩)
    obtain ⟨ξ', rfl⟩ := (eq_add_one_or_exists_shiftIdx η ζ).resolve_left hζ_ne
    obtain rfl : ξ' = ξ := q.models_inj_of_le ((shiftIdx_strictMono η).le_iff_le.mp hζ) hξ
      ((hm_shift ξ').symm.trans heq)
    change q.side ξ' ⊆ side' (shiftIdx η ξ'); rw [hs_shift]
  refine ⟨r, hrq, hr_modelsSet, hr_witnessSet, fun t htr ν hν ↦ ?_⟩
  obtain ⟨μ, hμ, hμeq⟩ := GeneralAbrahamCond.mem_modelsSet_iff.mp
    ((GeneralAbrahamCond.le_iff.mp htr).1 (hr_modelsSet ▸ ZFSet.mem_insert_iff.mpr (.inl rfl)))
  rcases le_or_gt ν μ with hνμ | hμν
  · exact .inl (hμeq ▸ t.ordHeight_models_mono hνμ hμ)
  · right
    have hz₀_r : z₀ ∈ r.side (η + 1) := by
      change z₀ ∈ side' (η + 1); rw [hs_add_one]; exact ZFSet.mem_singleton.mpr rfl
    have hz₀_t : z₀ ∈ t.side μ :=
      (GeneralAbrahamCond.le_iff.mp htr).2.1 (η + 1) hη1_lt_len'.le μ hμ
        (hμeq.trans hm_add_one.symm) hz₀_r
    exact (ZFSet.lt_ordHeight_iff_of_mem_countableElemSubmodels (t.models_mem ν hν)).mpr
      (t.models_subset_of_le (Order.add_one_le_of_lt hμν) hν
        (t.side_subset_succ μ (hμν.trans_le hν) hz₀_t))

/-- Any condition $r \in \mathbb{P}[\alpha]$ whose extensions contain no model of height
$\gamma_1 < \omega_1$ forces $\check{\gamma}_1 \notin \dot{C}$ in `Forcing.RegularOpenAlgebra`. -/
theorem GeneralAbrahamCond.toRegularOpen_le_compl_bvMem_abrahamClubBVName {α : Ordinal.{u}}
    (r : GeneralAbrahamCond α) {γ₁ : Ordinal.{u}} (hγ₁ : γ₁ < (Cardinal.aleph 1).ord)
    (hexcl : ∀ t : GeneralAbrahamCond α, t ≤ r → ∀ ν ≤ t.len,
      ZFSet.ordHeight (t.models ν) ≠ γ₁) :
    Forcing.toRegularOpen (generalAbrahamOrderIso α r) ≤
      (Forcing.BVSet.bvMem (Forcing.BVSet.checkZF γ₁.toZFSet) (abrahamClubBVName α))ᶜ := by
  rw [le_compl_iff_disjoint_right, disjoint_iff, abrahamClubBVName_def,
    ZFSet.bvMem_checkZF_bvOrdSetName_of_lt _ hγ₁, inf_iSup_eq, iSup_eq_bot]
  intro s; rw [inf_iSup_eq, iSup_eq_bot]; intro hs
  refine Forcing.toRegularOpen_inf_eq_bot_iff.mpr fun hc ↦ ?_
  obtain ⟨w, hwr, hws⟩ := Forcing.compat_iff.mp hc
  obtain ⟨t, htw, ν, hν, hν_eq⟩ :=
    mem_abrahamClubWitness_iff.mp (isLowerSet_abrahamClubWitness α ⟨γ₁, hγ₁⟩ hws hs)
  have heq : (generalAbrahamOrderIso α).symm w = t :=
    GeneralAbrahamCond.toZFSet_injective ((generalAbrahamOrderIso_symm_toZFSet w).trans htw.symm)
  have htr : t ≤ r := by
    rw [← heq, ← (generalAbrahamOrderIso α).symm_apply_apply r]
    exact (generalAbrahamOrderIso α).symm.map_rel_iff.mpr hwr
  exact hexcl t htr ν hν hν_eq

/-! ### 4. Refutation of $\alpha$-Tower Genericity and Failure of $\alpha$-Properness -/

/-- **Refutation of $\alpha$-Tower Genericity**: for every infinite additively indecomposable
countable ordinal $\alpha$, every cardinal $\lambda$, every binary relation $\lhd^*$ on
$H(\lambda)$, and every $\alpha$-tower $\mathcal{N}$ over $(H(\lambda), \in, \lhd^*)$ with
$\mathbb{P}[\alpha] \in N_0$, no condition $q \in \mathbb{P}[\alpha]$ is
$(\mathcal{N}, \mathbb{P}[\alpha])$-generic. -/
theorem not_isZFTowerGeneric_generalAbraham {α : Ordinal.{u}}
    (hα : IsInfAddIndecomposableCountable α) {lam : Cardinal.{u}}
    {wo : ↥(H_ lam) → ↥(H_ lam) → Prop} {N : Ordinal.{u} → ZFSet.{u}}
    (hN : ZFSet.IsAlphaTower lam wo α N) (hpSet : generalAbrahamPoset α ∈ N 0)
    (qZF : ZFSet.{u}) :
    ¬ ZFSet.IsZFTowerGeneric (generalAbrahamPoset α) (generalAbrahamLe α) α N qZF := by
  intro hg
  obtain ⟨q, rfl⟩ := mem_generalAbrahamPoset_iff.mp hg.1
  have hlam1 : Cardinal.aleph 1 ≤ lam := by
    have hnot := not_generalAbrahamPoset_mem_hereditarilyLt_aleph_one hα.pos
    rw [ZFSet.mem_hereditarilyLt_iff, not_lt] at hnot
    exact (hnot.trans_lt
      (ZFSet.mem_hereditarilyLt_iff.mp ((hN.isElemSubmodelIn zero_le).1 hpSet))).le
  have hq_forces (ξ : Ordinal.{u}) (hξ : ξ ≤ α) :
      Forcing.toRegularOpen (generalAbrahamOrderIso α q) ≤
        Forcing.BVSet.bvMem (Forcing.BVSet.checkZF (ZFSet.ordHeight (N ξ)).toZFSet)
          (abrahamClubBVName α) :=
    toRegularOpen_le_bvMem_abrahamClubBVName_of_isZFGenericCond hα hlam1
      (hN.isElemSubmodelIn hξ) (hN.countable ξ hξ) (hN.subset_of_le hlam1 zero_le hξ hpSet) q
      (hg.isZFGenericCond hξ)
  obtain ⟨q₀, hq₀_q, ν₀, hν₀, hν₀_eq⟩ := exists_le_ordHeight_eq_of_forces_mem_abrahamClubBVName q
    (ZFSet.ordHeight_lt_omega_one_of_card_le (hN.countable 0 zero_le)) (hq_forces 0 zero_le) le_rfl
  obtain ⟨q₁, hq₁_q₀, htop_gt⟩ := exists_extension_gt_ordHeight hα q₀
    (ZFSet.ordHeight_lt_omega_one_of_card_le (hN.countable α le_rfl))
  have hq₁_q : q₁ ≤ q := hq₁_q₀.trans hq₀_q
  have hq₁_zero_le : ZFSet.ordHeight (q₁.models 0) ≤ ZFSet.ordHeight (N 0) := by
    obtain ⟨μ₀, hμ₀, hμ₀_eq⟩ := GeneralAbrahamCond.mem_modelsSet_iff.mp
      ((GeneralAbrahamCond.le_iff.mp hq₁_q₀).1
        (GeneralAbrahamCond.mem_modelsSet_iff.mpr ⟨ν₀, hν₀, rfl⟩))
    exact (q₁.ordHeight_models_mono zero_le hμ₀).trans (hμ₀_eq ▸ hν₀_eq.le)
  obtain ⟨ζ, hζ_ge1, hζ2_lt, hgap⟩ := exists_ordHeight_gap_of_strictMono hα q₁
    (d := fun ξ ↦ ZFSet.ordHeight (N ξ)) (fun ξ η hξη hη ↦ hN.ordHeight_strictMono hlam1 hξη hη)
  have hζ_lt : ζ < α := le_self_add.trans_lt hζ2_lt
  have hζ1_lt : ζ + 1 < α := ((Ordinal.isNormal_add_right ζ).strictMono one_lt_two).trans hζ2_lt
  have hδ0_lt_δζ : ZFSet.ordHeight (N 0) < ZFSet.ordHeight (N ζ) :=
    hN.ordHeight_strictMono hlam1 (zero_lt_one.trans_le hζ_ge1) hζ_lt.le
  have hδζ_lt_δζ1 : ZFSet.ordHeight (N ζ) < ZFSet.ordHeight (N (ζ + 1)) :=
    hN.ordHeight_strictMono hlam1 (Order.lt_add_one_iff.mpr le_rfl) hζ1_lt.le
  have hδζ1_lt_δζ2 : ZFSet.ordHeight (N (ζ + 1)) < ZFSet.ordHeight (N (ζ + 2)) :=
    hN.ordHeight_strictMono hlam1 ((Ordinal.isNormal_add_right ζ).strictMono one_lt_two) hζ2_lt.le
  have hδζ2_le_top : ZFSet.ordHeight (N (ζ + 2)) ≤ ZFSet.ordHeight (q₁.models q₁.len) :=
    ((hN.ordHeight_strictMono hlam1 hζ2_lt le_rfl).trans htop_gt).le
  obtain ⟨η, hη_lt, hη_ord_lt, hη1_ord_ge⟩ := exists_max_lt_and_succ_ge_of_gap q₁
    (hδζ_lt_δζ1.trans hδζ1_lt_δζ2) (hq₁_zero_le.trans_lt hδ0_lt_δζ) hδζ2_le_top hgap
  obtain ⟨s, hsq₁, ξ₁, hξ₁, hξ₁_ord⟩ := exists_le_ordHeight_eq_of_forces_mem_abrahamClubBVName q
    (ZFSet.ordHeight_lt_omega_one_of_card_le (hN.countable ζ hζ_lt.le))
    (hq_forces ζ hζ_lt.le) hq₁_q
  let mTilde := s.models ξ₁
  obtain ⟨ξ₀, hξ₀, hξ₀_eq⟩ := GeneralAbrahamCond.mem_modelsSet_iff.mp
    ((GeneralAbrahamCond.le_iff.mp hsq₁).1
      (GeneralAbrahamCond.mem_modelsSet_iff.mpr ⟨η, hη_lt.le, rfl⟩))
  have hξ₀_lt_ξ₁ : ξ₀ < ξ₁ := lt_of_not_ge fun hge ↦
    ((hξ₀_eq ▸ hη_ord_lt).trans_le (hξ₁_ord ▸ s.ordHeight_models_mono hge hξ₀)).false
  have hside_sub : q₁.side η ⊆ mTilde :=
    ((GeneralAbrahamCond.le_iff.mp hsq₁).2.1 η hη_lt.le ξ₀ hξ₀ hξ₀_eq).trans
      ((s.side_subset_succ ξ₀ (hξ₀_lt_ξ₁.trans_le hξ₁)).trans
        (s.models_subset_of_le (Order.add_one_le_of_lt hξ₀_lt_ξ₁) hξ₁))
  have hη1_le : η + 1 ≤ q₁.len := Order.add_one_le_of_lt hη_lt
  obtain ⟨ξ₂, hξ₂, hξ₂_eq⟩ := GeneralAbrahamCond.mem_modelsSet_iff.mp
    ((GeneralAbrahamCond.le_iff.mp hsq₁).1
      (GeneralAbrahamCond.mem_modelsSet_iff.mpr ⟨η + 1, hη1_le, rfl⟩))
  have hξ₁_lt_ξ₂ : ξ₁ < ξ₂ := lt_of_not_ge fun hge ↦
    (((hξ₁_ord.symm ▸ hδζ_lt_δζ1.trans hδζ1_lt_δζ2).trans_le (hξ₂_eq ▸ hη1_ord_ge)).trans_le
      (s.ordHeight_models_mono hge hξ₁)).false
  have hδζ2_lim : Order.IsSuccLimit (ZFSet.ordHeight (N (ζ + 2))) :=
    ZFSet.ordHeight_inter_hereditarilyLt_aleph_one (N (ζ + 2)) ▸
      ZFSet.isSuccLimit_ordHeight_of_mem_countableElemSubmodels
        (hN.inter_mem_countableElemSubmodels hlam1 hζ2_lt.le)
  have hγ₁_mem : (ZFSet.ordHeight (N (ζ + 1)) + 1).toZFSet ∈ q₁.models (η + 1) :=
    (ZFSet.lt_ordHeight_iff_of_mem_countableElemSubmodels (q₁.models_mem (η + 1) hη1_le)).mp
      ((hδζ2_lim.add_one_lt hδζ1_lt_δζ2).trans_le hη1_ord_ge)
  obtain ⟨r, hrq₁, _, _, hr_excl⟩ := q₁.exists_insert_model_extension hα hη_lt
    (s.models_mem ξ₁ hξ₁) (hξ₀_eq ▸ s.models_strictMem hξ₀_lt_ξ₁ hξ₁)
    (hξ₂_eq ▸ s.models_strictMem hξ₁_lt_ξ₂ hξ₂) hside_sub hγ₁_mem
  have hδζ1_lt_ω1 : ZFSet.ordHeight (N (ζ + 1)) < (Cardinal.aleph 1).ord :=
    ZFSet.ordHeight_lt_omega_one_of_card_le (hN.countable (ζ + 1) hζ1_lt.le)
  have hr_notMem : Forcing.toRegularOpen (generalAbrahamOrderIso α r) ≤
      (Forcing.BVSet.bvMem (Forcing.BVSet.checkZF (ZFSet.ordHeight (N (ζ + 1))).toZFSet)
        (abrahamClubBVName α))ᶜ :=
    r.toRegularOpen_le_compl_bvMem_abrahamClubBVName hδζ1_lt_ω1 fun t htr ν hν hν_eq ↦
      (hr_excl t htr ν hν).elim (fun hle ↦ (hδζ_lt_δζ1.trans_le (hξ₁_ord ▸ hν_eq ▸ hle)).false)
        fun hgt ↦ ((Order.lt_add_one_iff.mpr le_rfl).trans (hν_eq ▸ hgt)).false
  have hr_mem : Forcing.toRegularOpen (generalAbrahamOrderIso α r) ≤
      Forcing.BVSet.bvMem (Forcing.BVSet.checkZF (ZFSet.ordHeight (N (ζ + 1))).toZFSet)
        (abrahamClubBVName α) :=
    (Forcing.toRegularOpen.monotone ((generalAbrahamOrderIso α).map_rel_iff.mpr
      (hrq₁.trans hq₁_q))).trans (hq_forces (ζ + 1) hζ1_lt.le)
  exact Forcing.toRegularOpen_ne_bot (generalAbrahamOrderIso α r)
    (le_bot_iff.mp (by simpa using le_inf hr_mem hr_notMem))

/-- Typed condition form of `not_isZFTowerGeneric_generalAbraham`. -/
theorem GeneralAbrahamCond.not_isZFTowerGeneric {α : Ordinal.{u}}
    (hα : IsInfAddIndecomposableCountable α) {lam : Cardinal.{u}}
    {wo : ↥(H_ lam) → ↥(H_ lam) → Prop} {N : Ordinal.{u} → ZFSet.{u}}
    (hN : ZFSet.IsAlphaTower lam wo α N) (hpSet : generalAbrahamPoset α ∈ N 0)
    (q : GeneralAbrahamCond α) :
    ¬ ZFSet.IsZFTowerGeneric (generalAbrahamPoset α) (generalAbrahamLe α) α N q.toZFSet :=
  not_isZFTowerGeneric_generalAbraham hα hN hpSet q.toZFSet

/-- **Failure of $\alpha$-Properness for $\mathbb{P}[\alpha]$**: for every infinite additively
indecomposable countable ordinal $\alpha$, the forcing notion
`(generalAbrahamPoset α, generalAbrahamLe α)` is not $\alpha$-proper. -/
theorem not_isZFAlphaProper_generalAbraham {α : Ordinal.{u}}
    (hα : IsInfAddIndecomposableCountable α) :
    ¬ ZFSet.IsZFAlphaProper (generalAbrahamPoset α) (generalAbrahamLe α) α := by
  classical
  intro hprop
  obtain ⟨lam, hlam1, hlam⟩ :=
    ZFSet.exists_isLargeEnoughRegCard_ge (generalAbrahamPoset α) (Cardinal.aleph 1)
  obtain ⟨p₀⟩ := GeneralAbrahamCond.nonempty_of_pos hα.pos
  let wo : ↥(H_ lam) → ↥(H_ lam) → Prop := WellOrderingRel
  have hp₀H : p₀.toZFSet ∈ H_ lam :=
    ZFSet.hereditarilyLt_mono hlam1 p₀.toZFSet_mem_hereditarilyLt_aleph_one
  let S : Set ZFSet.{u} := {generalAbrahamPoset α, generalAbrahamLe α, p₀.toZFSet}
  obtain ⟨N, hN, hSN⟩ := ZFSet.exists_isAlphaTower hlam.1 hlam1 wo hα.lt_omega_one
    (Set.to_countable S) (by
      rintro z (rfl | rfl | rfl)
      · exact hlam.mem_hereditarilyLt
      · exact hlam.prod_mem_hereditarilyLt (isZFPreorder_generalAbraham α).1
      · exact hp₀H)
  have hpSetN : generalAbrahamPoset α ∈ N 0 := hSN (Set.mem_insert _ _)
  have hleSetN : generalAbrahamLe α ∈ N 0 := hSN (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hp₀N : p₀.toZFSet ∈ N 0 :=
    hSN (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  obtain ⟨qZF, _, hq_gen⟩ := hprop.2 lam wo inferInstance hlam N hN hpSetN hleSetN
    p₀.toZFSet (mem_generalAbrahamPoset_iff.mpr ⟨p₀, rfl⟩) hp₀N
  exact not_isZFTowerGeneric_generalAbraham hα hN hpSetN qZF hq_gen

/-- Base-case specialization at $\alpha = \omega$: `(generalAbrahamPoset ω, generalAbrahamLe ω)`
is not $\omega$-proper. -/
theorem not_isZFAlphaProper_generalAbraham_omega0 :
    ¬ ZFSet.IsZFAlphaProper (generalAbrahamPoset Ordinal.omega0)
      (generalAbrahamLe Ordinal.omega0) Ordinal.omega0 :=
  not_isZFAlphaProper_generalAbraham isInfAddIndecomposableCountable_omega0

end Papers.arxiv_2409_09697
