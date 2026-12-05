module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Houshan Fu, Baoren Peng, Suijie Wang,
   Jinxing Yang, "Two Bijections on NBC Subsets", arXiv:2408.03719,
   https://arxiv.org/abs/2408.03719. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_03719.AffineArrangementBasics

/-!
# Bijection Between Regions and Affine NBC Subsets for Real Hyperplane Arrangements

Formalizes Section 3.3 and Section 1 of Fu–Peng–Wang–Yang
(`arXiv:2408.03719`), building on `AffineArrangementBasics`:
- Coning bijection `affineRegionEquivNBCByConing` via `mem_cone_linearRegionEquivNBC_top_iff`.
- Direct affine pairings `AffPairingDomain` ($\mathscr{B}_k$), step map `affPhiStep` ($\phi_k$),
  and `posCone` conjugation `affToConePairing` commuting with `linearPhiStep`.
- Explicit inverse `affPhiStepInv` (`Remark \ref{inverse1}`), step equivalence `affPhiStepEquiv`,
  and iterated prefix equivalence `affPhiPrefixEquiv`.
- Direct affine bijection `affRegionEquivNBC` agreeing with `affineRegionEquivNBCByConing`,
  `Theorem \ref{Regions}` (Fu–Wang–Yang 2024, Theorem 4.2), and `Theorem \ref{Region-NBC}`
  (Zaslavsky / Orlik–Terao) in both indexed `(g, s, hg)` and `Finset (AffineHyperplane ℝ V)`
  forms.
-/

public section

namespace Papers.arxiv_2408_03719

open Set HyperplaneArrangement

/-! ### 1. Private Helpers and Coning Bijection via `cA` -/

section PrivateHelpers

private noncomputable def regionEquivOfEq {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A₁ A₂ : Finset (AffineHyperplane ℝ W)} (h : A₁ = A₂) : Region A₁ ≃ Region A₂ where
  toFun R := ⟨R.1, h ▸ R.2⟩; invFun R := ⟨R.1, h.symm ▸ R.2⟩
  left_inv _ := SetLike.coe_injective rfl; right_inv _ := SetLike.coe_injective rfl

private lemma coe_regionEquivOfEq {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A₁ A₂ : Finset (AffineHyperplane ℝ W)} (h : A₁ = A₂) (R : Region A₁) :
    (regionEquivOfEq h R : Set W) = (R : Set W) := rfl

private def affContractRegionEquivOfT {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : ι → Module.Dual ℝ V × ℝ} {s : Finset ι} {T₁ T₂ B : Set ι} (h : T₁ = T₂) :
    AffContractRegion g s T₁ B ≃ AffContractRegion g s T₂ B where
  toFun R := ⟨R.1, h ▸ R.2⟩; invFun R := ⟨R.1, h.symm ▸ R.2⟩
  left_inv _ := SetLike.coe_injective rfl; right_inv _ := SetLike.coe_injective rfl

private lemma coe_affContractRegionEquivOfT {V ι : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {g : ι → Module.Dual ℝ V × ℝ} {s : Finset ι} {T₁ T₂ B : Set ι}
    (h : T₁ = T₂) (R : AffContractRegion g s T₁ B) :
    (affContractRegionEquivOfT h R : Set V) = (R : Set V) := rfl

private lemma coe_affContractRegionEquivOfT_symm {V ι : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {g : ι → Module.Dual ℝ V × ℝ} {s : Finset ι} {T₁ T₂ B : Set ι}
    (h : T₁ = T₂) (R : AffContractRegion g s T₂ B) :
    ((affContractRegionEquivOfT h).symm R : Set V) = (R : Set V) := rfl

private def affContractRegionEquivOfB {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : ι → Module.Dual ℝ V × ℝ} {s : Finset ι} {T B₁ B₂ : Set ι} (h : B₁ = B₂) :
    AffContractRegion g s T B₁ ≃ AffContractRegion g s T B₂ where
  toFun R := ⟨R.1, h ▸ R.2⟩; invFun R := ⟨R.1, h.symm ▸ R.2⟩
  left_inv _ := SetLike.coe_injective rfl; right_inv _ := SetLike.coe_injective rfl

private lemma coe_affContractRegionEquivOfB {V ι : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {g : ι → Module.Dual ℝ V × ℝ} {s : Finset ι} {T B₁ B₂ : Set ι}
    (h : B₁ = B₂) (R : AffContractRegion g s T B₁) :
    (affContractRegionEquivOfB h R : Set V) = (R : Set V) := rfl

private lemma isLoopless_vectorMatroid_of_ne_zero {W α : Type*} [AddCommGroup W] [Module ℝ W]
    {f : α → Module.Dual ℝ W} {s : Finset α} (hf : ∀ e ∈ s, f e ≠ 0) :
    (Matroid.vectorMatroid ℝ f (s : Set α)).Loopless := by
  rw [Matroid.loopless_iff_forall_not_isLoop]; intro e heE hloop
  rw [Matroid.vectorMatroid_ground] at heE; rw [← Matroid.singleton_isCircuit] at hloop
  refine hloop.not_indep ((Matroid.vectorMatroid_indep_iff_linearIndepOn).mpr
    ⟨singleton_subset_iff.mpr heE, linearIndepOn_iff'.mpr fun t c hts hsum x hxt ↦ ?_⟩)
  have hxe : x = e := hts hxt; subst hxe; by_contra hcx; apply hf x heE
  rw [Finset.sum_eq_single x (fun y hyt hyx ↦ absurd (hts hyt) hyx)
    fun hx ↦ absurd hxt hx] at hsum
  exact (smul_eq_zero.mp hsum).resolve_left hcx

private lemma lt_of_mem_orderPrefix_of_mem_sdiff {α : Type*} [LinearOrder α] {s : Finset α}
    {k : ℕ} {x y : α} (hx : x ∈ orderPrefix s k) (hy : y ∈ (s : Set α) \ orderPrefix s k) :
    x < y := by
  rw [orderPrefix_def] at hx hy; obtain ⟨i, _, rfl⟩ := hx
  obtain ⟨j, rfl⟩ : y ∈ Set.range (s.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]; exact hy.1
  have hnot : ¬ j.1 < k := fun h ↦ hy.2 ⟨j, h, rfl⟩
  exact (s.orderEmbOfFin rfl).strictMono (show i < j from by change i.1 < j.1; omega)

private lemma resFunctional_coneFun_coe_ne_zero {V ι : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [LinearOrder ι] {g : ι → Module.Dual ℝ V × ℝ}
    {s : Finset ι} {m : ℕ} {B : Set ι} (hBm : B ⊆ orderPrefix s m) (hNBC : IsAffineNBC g s B)
    {e : ι} (he : e ∈ (s : Set ι) \ orderPrefix s m) :
    resFunctional (coneFun g) (((↑) : ι → WithTop ι) '' B) (e : WithTop ι) ≠ 0 := by
  intro h0; rw [resFunctional_eq_zero_iff_mem_span] at h0
  have hNBC_c := (isAffineNBC_iff_cone_isNBCMax g s B).mp hNBC
  have hB_ind := hNBC_c.indep
  have he_not : (e : WithTop ι) ∉ ((↑) : ι → WithTop ι) '' B := fun ⟨x, hxB, hEq⟩ ↦
    he.2 (hBm ((WithTop.coe_inj.mp hEq) ▸ hxB))
  have hnot : ¬ (Matroid.vectorMatroid ℝ (coneFun g) (coneIdx s : Set (WithTop ι))).Indep
      (insert (e : WithTop ι) (((↑) : ι → WithTop ι) '' B)) := fun hind ↦
    ((linearIndepOn_insert he_not).mp
      ((Matroid.vectorMatroid_indep_iff_linearIndepOn).mp hind).2).2 h0
  have hdep : (Matroid.vectorMatroid ℝ (coneFun g) (coneIdx s : Set (WithTop ι))).Dep
      (insert (e : WithTop ι) (((↑) : ι → WithTop ι) '' B)) :=
    ⟨hnot, by rw [Matroid.vectorMatroid_ground]
              exact insert_subset (coe_mem_coneIdx_iff.mpr he.1) hB_ind.subset_ground⟩
  obtain ⟨C, hCB, hC⟩ := hdep.exists_isCircuit_subset
  have heC : (e : WithTop ι) ∈ C := by_contra fun hn ↦
    hC.not_indep (hB_ind.subset fun x hx ↦ (hCB hx).resolve_left fun hEq ↦ hn (hEq ▸ hx))
  have hmax : IsGreatest C (e : WithTop ι) := ⟨heC, fun u huC ↦ by
    rcases hCB huC with rfl | ⟨x, hxB, rfl⟩
    · exact le_rfl
    · exact WithTop.coe_le_coe.mpr (lt_of_mem_orderPrefix_of_mem_sdiff (hBm hxB) he).le⟩
  rw [isNBCMax_def] at hNBC_c
  exact hNBC_c.2 ((isBrokenCircuitMax_def _ _).mpr ⟨C, (e : WithTop ι), hC, hmax, rfl⟩)
    fun u ⟨huC, hue⟩ ↦ (hCB huC).resolve_left hue

private lemma region_sub_pos_or_neg_of_contract {W α : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] [LinearOrder α] {f : α → Module.Dual ℝ W}
    {s : Finset α} {m : ℕ} {B : Set α}
    (R : Region (contractArrFinset f s ((s : Set α) \ orderPrefix s m) B))
    {e : α} (hes : e ∈ s) (hek : e ∉ orderPrefix s m) (hne : resFunctional f B e ≠ 0) :
    Subtype.val '' (R : Set ↥(subspaceOf f B)) ⊆ linHalfspacePos f e ∨
      Subtype.val '' (R : Set ↥(subspaceOf f B)) ⊆ linHalfspaceNeg f e :=
  (convex_subset_pos_or_neg_of_ne_zero R.convex (resFunctional f B e) fun y hy ↦ by
    rw [resFunctional_apply]
    exact (mem_setAffineComplement_contractArrFinset_iff.mp (R.subset_setAffineComplement hy))
      e hes ⟨hes, hek⟩ hne).imp
    (fun hp _ ⟨y, hyR, hyx⟩ ↦
      hyx ▸ mem_linHalfspacePos_iff.mpr ((resFunctional_apply f B e y).symm ▸ hp hyR))
    (fun hn _ ⟨y, hyR, hyx⟩ ↦
      hyx ▸ mem_linHalfspaceNeg_iff.mpr ((resFunctional_apply f B e y).symm ▸ hn hyR))

private lemma existsUnique_affContractRegion_of_subset {V ι : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {g : ι → Module.Dual ℝ V × ℝ} {s : Finset ι} {T₁ T₂ B₁ B₂ : Set ι}
    {Δ : Set V} (R : AffContractRegion g s T₁ B₁) (hΔ : Δ = (R : Set V))
    (hcomp_sub : affContractComplement g s T₁ B₁ ⊆ affContractComplement g s T₂ B₂) :
    ∃! R' : AffContractRegion g s T₂ B₂, Δ ⊆ (R' : Set V) := by
  obtain ⟨x₀, hx₀⟩ := R.nonempty
  have hx₀_comp := hcomp_sub (R.subset_affContractComplement hx₀)
  refine ⟨affContractRegionOfPoint hx₀_comp, by
    dsimp only; rw [hΔ, coe_affContractRegionOfPoint]
    exact R.isConnected.isPreconnected.subset_connectedComponentIn hx₀
      (R.subset_affContractComplement.trans hcomp_sub), fun R'' hR'' ↦ ?_⟩
  exact (eq_affContractRegionOfPoint_of_mem (hR'' (hΔ ▸ hx₀))).trans
    (eq_affContractRegionOfPoint_of_mem (mem_affContractRegionOfPoint_self hx₀_comp)).symm

private lemma linearPhiPrefixEquiv_congr_idx {W α : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] [LinearOrder α] (f : α → Module.Dual ℝ W)
    (s : Finset α) {a b : ℕ} (hab : a = b) (ha : a ≤ s.card) (hb : b ≤ s.card)
    (p : LinearPairingDomain f s 0) :
    (linearPhiPrefixEquiv f s a ha p).1 = (linearPhiPrefixEquiv f s b hb p).1 := by
  subst hab; rfl

private lemma linearRegionEquivNBC_eq_prefix {W α : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] [LinearOrder α] (f : α → Module.Dual ℝ W)
    (s : Finset α) (hf : ∀ e ∈ s, f e ≠ 0) (R₀ : Region (linearArrFinset f s hf)) :
    (linearRegionEquivNBC f s hf R₀ : Set α) =
      (linearPhiPrefixEquiv f s s.card le_rfl
        ((linearPairingZeroEquivRegion f s hf).symm R₀)).1.1 := by
  have hll : (linearArrSM f s).toMatroid.Loopless := by
    rw [linearArrSM_toMatroid_eq]; exact isLoopless_vectorMatroid_of_ne_zero hf
  rw [linearRegionEquivNBC_eq_trans, acyclicReorientationsEquivNBC_apply_of_loopless]
  let sM := (linearArrSM f s).toMatroid.ground_finite.toFinset
  have hsM_eq : sM = s :=
    Finset.coe_injective (by rw [Set.Finite.coe_toFinset, linearArrOM_ground])
  have htau0 : tauEquiv f s 0 ((linearPairingZeroEquivRegion f s hf).symm R₀) =
      acyclicEquivPairingZero (linearArrOM f s) (linearArrOM_ground f s).symm
        (regionEquivAcyclic f s hf R₀) := Subtype.ext (by
    rw [tauEquiv_apply, linearPairingZeroEquivRegion_symm_apply, tauMap_apply, orderPrefix_zero,
      Set.sdiff_empty, acyclicEquivPairingZero_apply, regionEquivAcyclic_apply,
      regionSignSubset_def])
  have hsM_subst : ∀ (t : Finset α) (ht : (t : Set α) = (linearArrSM f s).toMatroid.E)
      (_ : t = s),
      (psiPrefixEquiv (linearArrOM f s) ht t.card le_rfl
        (acyclicEquivPairingZero (linearArrOM f s) ht (regionEquivAcyclic f s hf R₀))).1.1 =
      (psiPrefixEquiv (linearArrOM f s) (linearArrOM_ground f s).symm s.card le_rfl
        (acyclicEquivPairingZero (linearArrOM f s) (linearArrOM_ground f s).symm
          (regionEquivAcyclic f s hf R₀))).1.1 := by rintro t ht rfl; rfl
  rw [pairingCardEquivNBC_apply,
    hsM_subst sM (linearArrSM f s).toMatroid.ground_finite.coe_toFinset hsM_eq,
    ← htau0, ← tauEquiv_linearPhiPrefixEquiv f s s.card le_rfl
      ((linearPairingZeroEquivRegion f s hf).symm R₀), tauEquiv_apply, tauMap_fst]

end PrivateHelpers

section ConingBijection
variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [LinearOrder ι]

private lemma resFunctional_coneFun_top_ne_zero_of_mem {g : ι → Module.Dual ℝ V × ℝ}
    {s : Finset ι} {k : ℕ} (hk : k ≤ s.card) {p : Set (WithTop ι) × Set (V × ℝ)}
    (hp : p ∈ LinearPairingDomain (coneFun g) (coneIdx s) k) :
    resFunctional (coneFun g) p.1 ⊤ ≠ 0 := by
  rw [mem_linearPairingDomain_iff] at hp
  have hsub_img : p.1 ⊆ ((↑) : ι → WithTop ι) '' orderPrefix s k :=
    hp.1.trans (orderPrefix_coneIdx_of_le hk).subset
  let B₀ : Set ι := ((↑) : ι → WithTop ι) ⁻¹' p.1
  have hB₀_eq : ((↑) : ι → WithTop ι) '' B₀ = p.1 :=
    Set.image_preimage_eq_iff.mpr (hsub_img.trans (Set.image_subset_range _ _))
  have hne : (affInter g B₀).Nonempty := (isAffineNBC_of_cone_isNBCMax hp.2.1).nonempty_affInter
  rw [← hB₀_eq]; exact (resFunctional_coneFun_top_ne_zero_iff g B₀).mpr hne

private lemma cone_prefix_side_invariant (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι)
    (hg : ∀ e ∈ s, (g e).1 ≠ 0)
    (R : Region (linearArrFinset (coneFun g) (coneIdx s) (coneFun_ne_zero g s hg))) :
    ∀ (k : ℕ) (hk : k ≤ s.card),
      (((R : Set (V × ℝ)) ∩ Set.range (embedOne V)).Nonempty →
        (linearPhiPrefixEquiv (coneFun g) (coneIdx s) k
          (hk.trans (by rw [card_coneIdx]; exact Nat.le_succ s.card))
          ((linearPairingZeroEquivRegion (coneFun g) (coneIdx s)
            (coneFun_ne_zero g s hg)).symm R)).1.2 ⊆ linHalfspacePos (coneFun g) ⊤) ∧
      (¬ ((R : Set (V × ℝ)) ∩ Set.range (embedOne V)).Nonempty →
        (linearPhiPrefixEquiv (coneFun g) (coneIdx s) k
          (hk.trans (by rw [card_coneIdx]; exact Nat.le_succ s.card))
          ((linearPairingZeroEquivRegion (coneFun g) (coneIdx s)
            (coneFun_ne_zero g s hg)).symm R)).1.2 ⊆ linHalfspaceNeg (coneFun g) ⊤) := by
  classical
  let f_c := coneFun g; let s_c := coneIdx s; let hf_c := coneFun_ne_zero g s hg
  let p0 := (linearPairingZeroEquivRegion f_c s_c hf_c).symm R
  intro k; induction k with
  | zero =>
    intro _; rw [linearPhiPrefixEquiv_zero, linearPairingZeroEquivRegion_symm_apply]
    exact ⟨fun hne ↦ (mem_linHalfspacePos_top_iff_inter_range_embedOne (hg := hg) R).mpr hne,
      fun hnot ↦ (region_subset_pos_or_neg_of_mem R (top_mem_coneIdx s)).resolve_left
        fun hp ↦ hnot ((mem_linHalfspacePos_top_iff_inter_range_embedOne (hg := hg) R).mp hp)⟩
  | succ k ih =>
    intro hk1; have hk : k ≤ s.card := Nat.le_of_succ_le hk1
    have hk' : k ≤ s_c.card := hk.trans (by rw [card_coneIdx]; exact Nat.le_succ s.card)
    have hk1' : k + 1 ≤ s_c.card := hk1.trans (by rw [card_coneIdx]; exact Nat.le_succ s.card)
    let pk := linearPhiPrefixEquiv f_c s_c k hk' p0
    obtain ⟨_, _, Rk, hRk⟩ := mem_linearPairingDomain_iff.mp pk.2
    have hΔk_ne : pk.1.2.Nonempty := by rw [hRk]; exact Rk.nonempty.image _
    obtain ⟨⟨R', hR'_sub, _⟩, hnext_eq⟩ := existsUnique_nextRegion hk1' pk.2
    let Δ' := uniqueNextRegion f_c s_c hk1' pk.1.1 pk.1.2
    have hΔ'_eq : Δ' = Subtype.val '' (R' : Set ↥(subspaceOf f_c pk.1.1)) := hnext_eq R' hR'_sub
    have htop_not : (⊤ : WithTop ι) ∉ orderPrefix s_c (k + 1) := by
      rw [orderPrefix_coneIdx_of_le hk1]; rintro ⟨_, _, h⟩; exact WithTop.coe_ne_top h
    have hΔ'_sides : Δ' ⊆ linHalfspacePos f_c ⊤ ∨ Δ' ⊆ linHalfspaceNeg f_c ⊤ :=
      hΔ'_eq ▸ region_sub_pos_or_neg_of_contract R' (top_mem_coneIdx s) htop_not
        (resFunctional_coneFun_top_ne_zero_of_mem hk pk.2)
    have hsucc : (linearPhiPrefixEquiv f_c s_c (k + 1) hk1' p0).1 =
        linearPhiStep f_c s_c hk1' pk.1 := by
      rw [linearPhiPrefixEquiv_succ, linearPhiStepEquiv_apply]
    obtain ⟨ih_pos, ih_neg⟩ := ih hk; rw [hsucc]
    refine ⟨fun hne ↦ ?_, fun hnot ↦ ?_⟩
    · have hΔk_pos := ih_pos hne
      have hΔ'_pos : Δ' ⊆ linHalfspacePos f_c ⊤ := hΔ'_sides.resolve_right fun hneg ↦ by
        obtain ⟨x, hx⟩ := hΔk_ne
        exact lt_asymm (mem_linHalfspacePos_iff.mp (hΔk_pos hx))
          (mem_linHalfspaceNeg_iff.mp (hneg (hΔ'_eq ▸ hR'_sub hx)))
      rw [linearPhiStep_def]; split_ifs; exacts [hΔk_pos, fun _ hx ↦ hΔ'_pos hx.1, hΔ'_pos]
    · have hΔk_neg := ih_neg hnot
      have hΔ'_neg : Δ' ⊆ linHalfspaceNeg f_c ⊤ := hΔ'_sides.resolve_left fun hpos ↦ by
        obtain ⟨x, hx⟩ := hΔk_ne
        exact lt_asymm (mem_linHalfspacePos_iff.mp (hpos (hΔ'_eq ▸ hR'_sub hx)))
          (mem_linHalfspaceNeg_iff.mp (hΔk_neg hx))
      rw [linearPhiStep_def]; split_ifs; exacts [hΔk_neg, fun _ hx ↦ hΔ'_neg hx.1, hΔ'_neg]

private lemma cone_prefix_card_succ_eq (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι)
    (hg : ∀ e ∈ s, (g e).1 ≠ 0)
    (R : Region (linearArrFinset (coneFun g) (coneIdx s) (coneFun_ne_zero g s hg))) :
    let p0 := (linearPairingZeroEquivRegion (coneFun g) (coneIdx s)
      (coneFun_ne_zero g s hg)).symm R
    let pm := linearPhiPrefixEquiv (coneFun g) (coneIdx s) s.card
      (by rw [card_coneIdx]; exact Nat.le_succ s.card) p0
    let p_end := linearPhiPrefixEquiv (coneFun g) (coneIdx s) (coneIdx s).card le_rfl p0
    (((R : Set (V × ℝ)) ∩ Set.range (embedOne V)).Nonempty → p_end.1.1 = insert ⊤ pm.1.1) ∧
    (¬ ((R : Set (V × ℝ)) ∩ Set.range (embedOne V)).Nonempty → p_end.1.1 = pm.1.1) := by
  intro p0 pm p_end
  let f_c := coneFun g; let s_c := coneIdx s; let hk_lt : s.card < s_c.card := (card_coneIdx s).ge
  have hcongr : p_end.1 = linearPhiStep f_c s_c hk_lt pm.1 := by
    dsimp only [p_end, pm]
    rw [linearPhiPrefixEquiv_congr_idx f_c s_c (card_coneIdx s) le_rfl (card_coneIdx s).ge p0,
      linearPhiPrefixEquiv_succ, linearPhiStepEquiv_apply]
  have helem : orderElem s_c hk_lt = ⊤ := orderElem_coneIdx_card s
  obtain ⟨hside_pos, hside_neg⟩ := cone_prefix_side_invariant g s hg R s.card le_rfl
  obtain ⟨_, _, Rm, hRm⟩ := mem_linearPairingDomain_iff.mp pm.2
  have hΔm_ne : pm.1.2.Nonempty := by rw [hRm]; exact Rm.nonempty.image _
  obtain ⟨⟨R', hR'_sub, _⟩, hnext_eq⟩ := existsUnique_nextRegion hk_lt pm.2
  have h0_mem : (0 : V × ℝ) ∈ uniqueNextRegion f_c s_c hk_lt pm.1.1 pm.1.2 := by
    have hempty : contractArrFinset f_c s_c ((s_c : Set (WithTop ι)) \
        orderPrefix s_c (s.card + 1)) pm.1.1 = ∅ := by
      rw [← card_coneIdx s, orderPrefix_card, Set.sdiff_self, Finset.eq_empty_iff_forall_notMem]
      intro H hH; rw [mem_contractArrFinset_iff] at hH; exact hH.choose_spec.2.1
    obtain ⟨w₀, hw₀⟩ := R'.nonempty
    have hUniv : (R' : Set ↥(subspaceOf f_c pm.1.1)) = Set.univ := by
      rw [eq_regionOfPoint_of_mem hw₀, coe_regionOfPoint, hempty, setAffineComplement_empty]
      exact convex_univ.isPreconnected.connectedComponentIn (Set.mem_univ w₀)
    rw [hnext_eq R' hR'_sub, hUniv, Set.image_univ]; exact ⟨(0 : ↥(subspaceOf f_c pm.1.1)), rfl⟩
  rw [hcongr]; refine ⟨fun hne ↦ ?_, fun hnot ↦ ?_⟩
  · have hpos : pm.1.2 ⊆ linHalfspacePos f_c (orderElem s_c hk_lt) := by
      rw [helem]; exact hside_pos hne
    have hne_next : pm.1.2 ≠ uniqueNextRegion f_c s_c hk_lt pm.1.1 pm.1.2 := fun hEq ↦ by
      have h0_pos : (0 : V × ℝ) ∈ linHalfspacePos f_c ⊤ := hside_pos hne (hEq ▸ h0_mem)
      simp [mem_linHalfspacePos_iff] at h0_pos
    rw [show pm.1 = (pm.1.1, pm.1.2) from rfl,
      linearPhiStep_of_pos_of_ne f_c s_c hk_lt pm.1.1 pm.1.2 hpos hne_next, helem]
  · have hneg : pm.1.2 ⊆ linHalfspaceNeg f_c (orderElem s_c hk_lt) := by
      rw [helem]; exact hside_neg hnot
    rw [show pm.1 = (pm.1.1, pm.1.2) from rfl,
      linearPhiStep_of_neg f_c s_c hk_lt pm.1.1 pm.1.2 hΔm_ne hneg]

/-- **Coning Top-Membership Criterion (`main.tex` L622–626)**:
the image of `R ∈ R(cA)` under `linearRegionEquivNBC` contains `⊤` iff `R` meets `K₁`. -/
theorem mem_cone_linearRegionEquivNBC_top_iff (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι)
    (hg : ∀ e ∈ s, (g e).1 ≠ 0)
    (R : Region (linearArrFinset (coneFun g) (coneIdx s) (coneFun_ne_zero g s hg))) :
    (⊤ : WithTop ι) ∈
        (linearRegionEquivNBC (coneFun g) (coneIdx s) (coneFun_ne_zero g s hg) R :
          Set (WithTop ι)) ↔
      ((R : Set (V × ℝ)) ∩ Set.range (embedOne V)).Nonempty := by
  rw [linearRegionEquivNBC_eq_prefix]
  obtain ⟨h1, h2⟩ := cone_prefix_card_succ_eq g s hg R
  refine ⟨fun hmem ↦ by_contra fun hnot ↦ ?_,
    fun hne ↦ by rw [h1 hne]; exact Set.mem_insert ⊤ _⟩
  rw [h2 hnot] at hmem
  have hsub := (mem_linearPairingDomain_iff.mp ((linearPhiPrefixEquiv (coneFun g) (coneIdx s)
    s.card (by rw [card_coneIdx]; exact Nat.le_succ _)
    ((linearPairingZeroEquivRegion (coneFun g) (coneIdx s)
      (coneFun_ne_zero g s hg)).symm R)).2)).1
  rw [orderPrefix_coneIdx_of_le le_rfl] at hsub
  obtain ⟨_, _, h⟩ := hsub hmem; exact WithTop.coe_ne_top h

/-- Bijection `R(A) ≃ {B : Set ι // IsAffineNBC g s B}` constructed via coning (`cA`). -/
noncomputable def affineRegionEquivNBCByConing (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι)
    (hg : ∀ e ∈ s, (g e).1 ≠ 0) :
    Region (affineArrFinset g s hg) ≃ {B : Set ι // IsAffineNBC g s B} :=
  let f_c := coneFun g; let s_c := coneIdx s; let hf_c := coneFun_ne_zero g s hg
  let e_mid :
      {R : Region (linearArrFinset f_c s_c hf_c) //
        ((R : Set (V × ℝ)) ∩ Set.range (embedOne V)).Nonempty} ≃
      {cB : nbcSubsets (Matroid.vectorMatroid ℝ f_c (s_c : Set (WithTop ι))) //
        (⊤ : WithTop ι) ∈ (cB : Set (WithTop ι))} :=
    Equiv.subtypeEquiv (linearRegionEquivNBC f_c s_c hf_c) fun R ↦
      (mem_cone_linearRegionEquivNBC_top_iff g s hg R).symm
  let e_bot :
      {cB : nbcSubsets (Matroid.vectorMatroid ℝ f_c (s_c : Set (WithTop ι))) //
        (⊤ : WithTop ι) ∈ (cB : Set (WithTop ι))} ≃
      {B : Set ι // IsAffineNBC g s B} :=
    { toFun := fun cB ↦ ⟨((↑) : ι → WithTop ι) ⁻¹' (cB.1 : Set (WithTop ι)),
        isAffineNBC_of_cone_isNBCMax (mem_nbcSubsets_iff.mp cB.1.2)⟩
      invFun := fun B ↦ ⟨⟨insert ⊤ (((↑) : ι → WithTop ι) '' B.1),
        mem_nbcSubsets_iff.mpr ((isAffineNBC_iff_cone_insert_top_isNBCMax g s B.1).mp B.2)⟩,
        Set.mem_insert ⊤ _⟩
      left_inv := fun ⟨⟨cB, _⟩, htop⟩ ↦ Subtype.ext <| Subtype.ext <| by
        ext u; cases u with
        | top => exact iff_of_true (Set.mem_insert ⊤ _) htop
        | coe e => simp [WithTop.coe_ne_top]
      right_inv := fun ⟨B, _⟩ ↦ Subtype.ext <| by ext e; simp [WithTop.coe_ne_top] }
  (affineRegionEquivConeRegion g s hg).trans (e_mid.trans e_bot)

@[simp] theorem affineRegionEquivNBCByConing_apply (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι)
    (hg : ∀ e ∈ s, (g e).1 ≠ 0) (R : Region (affineArrFinset g s hg)) :
    (affineRegionEquivNBCByConing g s hg R : Set ι) =
      ((↑) : ι → WithTop ι) ⁻¹'
        (linearRegionEquivNBC (coneFun g) (coneIdx s) (coneFun_ne_zero g s hg)
          (affineRegionEquivConeRegion g s hg R).1 : Set (WithTop ι)) := by rfl

end ConingBijection

/-! ### 2. Direct Affine Pairings, Step Map `affPhiStep`, and `posCone` Conjugation -/

section AffPairingDefs
variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [LinearOrder ι]

/-- The direct affine pairing domain `\mathscr{B}_k` of Section 3.3. -/
def AffPairingDomain (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι) (k : ℕ) :
    Set (Set ι × Set V) :=
  {p | p.1 ⊆ orderPrefix s k ∧ IsAffineNBC g s p.1 ∧
    ∃ R : AffContractRegion g s ((s : Set ι) \ orderPrefix s k) p.1, p.2 = (R : Set V)}
lemma affPairingDomain_def (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι) (k : ℕ) :
    AffPairingDomain g s k =
      {p | p.1 ⊆ orderPrefix s k ∧ IsAffineNBC g s p.1 ∧
        ∃ R : AffContractRegion g s ((s : Set ι) \ orderPrefix s k) p.1,
          p.2 = (R : Set V)} := by rfl
@[simp] theorem mem_affPairingDomain_iff {g : ι → Module.Dual ℝ V × ℝ} {s : Finset ι} {k : ℕ}
    {p : Set ι × Set V} :
    p ∈ AffPairingDomain g s k ↔
      p.1 ⊆ orderPrefix s k ∧ IsAffineNBC g s p.1 ∧
      ∃ R : AffContractRegion g s ((s : Set ι) \ orderPrefix s k) p.1, p.2 = (R : Set V) := by rfl

private lemma mem_affPairingDomain_pair {g : ι → Module.Dual ℝ V × ℝ} {s : Finset ι} {k : ℕ}
    {B : Set ι} {Δ : Set V} (hp : (B, Δ) ∈ AffPairingDomain g s k) :
    B ⊆ orderPrefix s k ∧ IsAffineNBC g s B ∧
      ∃ R : AffContractRegion g s ((s : Set ι) \ orderPrefix s k) B, Δ = (R : Set V) :=
  mem_affPairingDomain_iff.mp hp

/-- The unique region `\Delta_k'` of `A_k^c / B` containing `\Delta`. -/
noncomputable def affUniqueNextRegion (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι) {k : ℕ}
    (_hk : k < s.card) (B : Set ι) (Δ : Set V) : Set V := by
  classical
  exact if h : ∃ R' : AffContractRegion g s ((s : Set ι) \ orderPrefix s (k + 1)) B,
      Δ ⊆ (R' : Set V) then ((Classical.choose h : _) : Set V) else Δ
lemma affUniqueNextRegion_def (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι) {k : ℕ}
    (hk : k < s.card) (B : Set ι) (Δ : Set V) :
    affUniqueNextRegion g s hk B Δ = by
      classical
      exact if h : ∃ R' : AffContractRegion g s ((s : Set ι) \ orderPrefix s (k + 1)) B,
          Δ ⊆ (R' : Set V) then ((Classical.choose h : _) : Set V) else Δ := by rfl

private lemma affUniqueNextRegion_eq_of_region {g : ι → Module.Dual ℝ V × ℝ} {s : Finset ι}
    {k : ℕ} (hk : k < s.card) {B : Set ι} {Δ : Set V} (hΔ_ne : Δ.Nonempty)
    {R' : AffContractRegion g s ((s : Set ι) \ orderPrefix s (k + 1)) B}
    (hsub : Δ ⊆ (R' : Set V)) : affUniqueNextRegion g s hk B Δ = (R' : Set V) := by
  classical
  rw [affUniqueNextRegion_def]; split_ifs with h
  · obtain ⟨_, hxΔ⟩ := hΔ_ne
    rw [show Classical.choose h = R' from by_contra fun hne ↦
      Set.disjoint_left.mp (AffContractRegion.disjoint_of_ne hne)
        ((Classical.choose_spec h) hxΔ) (hsub hxΔ)]
  · exact (h ⟨R', hsub⟩).elim

theorem existsUnique_affNextRegion {g : ι → Module.Dual ℝ V × ℝ} {s : Finset ι} {k : ℕ}
    (hk : k < s.card) {B : Set ι} {Δ : Set V} (hp : (B, Δ) ∈ AffPairingDomain g s k) :
    (∃! R' : AffContractRegion g s ((s : Set ι) \ orderPrefix s (k + 1)) B,
      Δ ⊆ (R' : Set V)) ∧
    ∀ R' : AffContractRegion g s ((s : Set ι) \ orderPrefix s (k + 1)) B,
      Δ ⊆ (R' : Set V) → affUniqueNextRegion g s hk B Δ = (R' : Set V) := by
  obtain ⟨_, _, R, hΔ⟩ := mem_affPairingDomain_pair hp
  have hcomp_sub : affContractComplement g s ((s : Set ι) \ orderPrefix s k) B ⊆
      affContractComplement g s ((s : Set ι) \ orderPrefix s (k + 1)) B :=
    affContractComplement_mono fun _ ⟨hx, hxk1⟩ ↦
      ⟨hx, fun hxk ↦ hxk1 (orderPrefix_mono (Nat.le_succ k) hxk)⟩
  exact ⟨existsUnique_affContractRegion_of_subset R hΔ hcomp_sub,
    fun _ hsub ↦ affUniqueNextRegion_eq_of_region hk (hΔ ▸ R.nonempty) hsub⟩

/-- The direct affine forward step map `\phi_k : \mathscr{B}_{k-1} \to \mathscr{B}_k`. -/
noncomputable def affPhiStep (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι) {k : ℕ}
    (hk : k < s.card) (p : Set ι × Set V) : Set ι × Set V := by
  classical
  exact if p.2 ⊆ affHalfspacePos g (orderElem s hk) then
    if p.2 = affUniqueNextRegion g s hk p.1 p.2 then p
    else (insert (orderElem s hk) p.1,
      affUniqueNextRegion g s hk p.1 p.2 ∩ affHyperplane g (orderElem s hk))
  else (p.1, affUniqueNextRegion g s hk p.1 p.2)
lemma affPhiStep_def (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι) {k : ℕ}
    (hk : k < s.card) (p : Set ι × Set V) :
    affPhiStep g s hk p = by
      classical
      exact if p.2 ⊆ affHalfspacePos g (orderElem s hk) then
        if p.2 = affUniqueNextRegion g s hk p.1 p.2 then p
        else (insert (orderElem s hk) p.1,
          affUniqueNextRegion g s hk p.1 p.2 ∩ affHyperplane g (orderElem s hk))
      else (p.1, affUniqueNextRegion g s hk p.1 p.2) := by rfl

theorem affPhiStep_of_pos_of_ne (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι) {k : ℕ}
    (hk : k < s.card) (B : Set ι) (Δ : Set V)
    (hpos : Δ ⊆ affHalfspacePos g (orderElem s hk))
    (hne : Δ ≠ affUniqueNextRegion g s hk B Δ) :
    affPhiStep g s hk (B, Δ) =
      (insert (orderElem s hk) B,
        affUniqueNextRegion g s hk B Δ ∩ affHyperplane g (orderElem s hk)) := by
  classical
  rw [affPhiStep_def]; dsimp only
  rw [ite_eq_left_iff.mpr fun h ↦ (h hpos).elim, ite_eq_right_iff.mpr fun h ↦ (hne h).elim]

theorem affPhiStep_of_pos_of_eq (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι) {k : ℕ}
    (hk : k < s.card) (B : Set ι) (Δ : Set V)
    (hpos : Δ ⊆ affHalfspacePos g (orderElem s hk))
    (heq : Δ = affUniqueNextRegion g s hk B Δ) :
    affPhiStep g s hk (B, Δ) = (B, Δ) := by
  classical
  rw [affPhiStep_def]; dsimp only
  rw [ite_eq_left_iff.mpr fun h ↦ (h hpos).elim, ite_eq_left_iff.mpr fun h ↦ (h heq).elim]

theorem affPhiStep_of_neg (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι) {k : ℕ}
    (hk : k < s.card) (B : Set ι) (Δ : Set V) (hΔ_ne : Δ.Nonempty)
    (hneg : Δ ⊆ affHalfspaceNeg g (orderElem s hk)) :
    affPhiStep g s hk (B, Δ) = (B, affUniqueNextRegion g s hk B Δ) := by
  classical
  have hnot : ¬ Δ ⊆ affHalfspacePos g (orderElem s hk) := fun hpos ↦
    let ⟨_, hx⟩ := hΔ_ne
    lt_asymm (mem_affHalfspacePos_iff.mp (hpos hx)) (mem_affHalfspaceNeg_iff.mp (hneg hx))
  rw [affPhiStep_def]; dsimp only; rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim]

end AffPairingDefs

section AffToConePairing
variable {V ι : Type*} [AddCommGroup V] [Module ℝ V]

/-- Coning map on pairings sending `(B, Δ)` to `((↑) '' B, posCone Δ)`. -/
def affToConePairing (p : Set ι × Set V) : Set (WithTop ι) × Set (V × ℝ) :=
  (((↑) : ι → WithTop ι) '' p.1, posCone p.2)
lemma affToConePairing_def (p : Set ι × Set V) :
    affToConePairing p = (((↑) : ι → WithTop ι) '' p.1, posCone p.2) := by rfl
@[simp] theorem affToConePairing_apply (B : Set ι) (Δ : Set V) :
    affToConePairing (B, Δ) = (((↑) : ι → WithTop ι) '' B, posCone Δ) := by rfl
@[simp] theorem affToConePairing_fst (p : Set ι × Set V) :
    (affToConePairing p).1 = ((↑) : ι → WithTop ι) '' p.1 := by rfl
@[simp] theorem affToConePairing_snd (p : Set ι × Set V) :
    (affToConePairing p).2 = posCone p.2 := by rfl
theorem affToConePairing_injective : Function.Injective (affToConePairing (V := V) (ι := ι)) :=
  fun _ _ h ↦ Prod.ext (Set.image_injective.mpr WithTop.coe_injective (congrArg Prod.fst h))
    (posCone_injective (congrArg Prod.snd h))

end AffToConePairing

section AffPairingConeCompat
variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [LinearOrder ι]

private noncomputable def affContractToConeRegion (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι)
    {k : ℕ} (hk : k ≤ s.card) (B : Set ι) :
    AffContractRegion g s ((s : Set ι) \ orderPrefix s k) B ≃
      {R : Region (contractArrFinset (coneFun g) (coneIdx s)
        ((coneIdx s : Set (WithTop ι)) \ orderPrefix (coneIdx s) k)
        (((↑) : ι → WithTop ι) '' B)) //
        Subtype.val '' (R : Set ↥(subspaceOf (coneFun g) (((↑) : ι → WithTop ι) '' B))) ⊆
          linHalfspacePos (coneFun g) ⊤} :=
  let heq : contractArrFinset (coneFun g) (coneIdx s)
      (insert ⊤ (((↑) : ι → WithTop ι) '' ((s : Set ι) \ orderPrefix s k)))
      (((↑) : ι → WithTop ι) '' B) =
      contractArrFinset (coneFun g) (coneIdx s)
        ((coneIdx s : Set (WithTop ι)) \ orderPrefix (coneIdx s) k)
        (((↑) : ι → WithTop ι) '' B) :=
    congrArg (fun T ↦ contractArrFinset (coneFun g) (coneIdx s) T
      (((↑) : ι → WithTop ι) '' B)) (sdiff_orderPrefix_coneIdx_of_le hk).symm
  (affContractRegionEquivPosCone g s ((s : Set ι) \ orderPrefix s k) B).trans
    (Equiv.subtypeEquiv (regionEquivOfEq heq) fun R ↦ by rw [coe_regionEquivOfEq])

private lemma coe_affContractToConeRegion (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι) {k : ℕ}
    (hk : k ≤ s.card) (B : Set ι)
    (R : AffContractRegion g s ((s : Set ι) \ orderPrefix s k) B) :
    Subtype.val '' ((affContractToConeRegion g s hk B R).1 :
      Set ↥(subspaceOf (coneFun g) (((↑) : ι → WithTop ι) '' B))) = posCone (R : Set V) :=
  coe_affContractRegionEquivPosCone g s ((s : Set ι) \ orderPrefix s k) B R

private lemma coe_affContractToConeRegion_symm (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι)
    {k : ℕ} (hk : k ≤ s.card) (B : Set ι)
    (R : {R : Region (contractArrFinset (coneFun g) (coneIdx s)
      ((coneIdx s : Set (WithTop ι)) \ orderPrefix (coneIdx s) k)
      (((↑) : ι → WithTop ι) '' B)) //
      Subtype.val '' (R : Set ↥(subspaceOf (coneFun g) (((↑) : ι → WithTop ι) '' B))) ⊆
        linHalfspacePos (coneFun g) ⊤}) :
    ((affContractToConeRegion g s hk B).symm R : Set V) =
      embedOne V ⁻¹' (Subtype.val '' (R.1 :
        Set ↥(subspaceOf (coneFun g) (((↑) : ι → WithTop ι) '' B)))) :=
  coe_affContractRegionEquivPosCone_symm g s ((s : Set ι) \ orderPrefix s k) B ⟨_, _⟩

theorem mem_affPairingDomain_iff_affToConePairing_mem {g : ι → Module.Dual ℝ V × ℝ}
    {s : Finset ι} {k : ℕ} (hk : k ≤ s.card) {p : Set ι × Set V} :
    p ∈ AffPairingDomain g s k ↔
      affToConePairing p ∈ LinearPairingDomain (coneFun g) (coneIdx s) k := by
  rcases p with ⟨B, Δ⟩
  rw [mem_affPairingDomain_iff, mem_linearPairingDomain_iff, affToConePairing_apply]; dsimp only
  have hpref : (((↑) : ι → WithTop ι) '' B ⊆ orderPrefix (coneIdx s) k) ↔
      B ⊆ orderPrefix s k := by
    rw [orderPrefix_coneIdx_of_le hk, Set.image_subset_image_iff WithTop.coe_injective]
  have hnbc : IsNBCMax (Matroid.vectorMatroid ℝ (coneFun g) (coneIdx s : Set (WithTop ι)))
      (((↑) : ι → WithTop ι) '' B) ↔ IsAffineNBC g s B :=
    (isAffineNBC_iff_cone_isNBCMax g s B).symm
  rw [hpref, hnbc]; refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨R, hΔ⟩
    exact ⟨(affContractToConeRegion g s hk B R).1, by rw [coe_affContractToConeRegion, hΔ]⟩
  · rintro ⟨R_c, hΔ⟩
    have hpos : Subtype.val ''
        (R_c : Set ↥(subspaceOf (coneFun g) (((↑) : ι → WithTop ι) '' B))) ⊆
        linHalfspacePos (coneFun g) ⊤ := hΔ ▸ posCone_subset_linHalfspacePos_top Δ g
    exact ⟨(affContractToConeRegion g s hk B).symm ⟨R_c, hpos⟩, by
      rw [coe_affContractToConeRegion_symm, ← hΔ, embedOne_preimage_posCone]⟩

theorem affToConePairing_mem {g : ι → Module.Dual ℝ V × ℝ} {s : Finset ι} {k : ℕ}
    (hk : k ≤ s.card) {p : Set ι × Set V} (hp : p ∈ AffPairingDomain g s k) :
    affToConePairing p ∈ LinearPairingDomain (coneFun g) (coneIdx s) k :=
  (mem_affPairingDomain_iff_affToConePairing_mem hk).mp hp

theorem posCone_affUniqueNextRegion {g : ι → Module.Dual ℝ V × ℝ} {s : Finset ι} {k : ℕ}
    (hk : k < s.card) {B : Set ι} {Δ : Set V} (hp : (B, Δ) ∈ AffPairingDomain g s k) :
    posCone (affUniqueNextRegion g s hk B Δ) =
      uniqueNextRegion (coneFun g) (coneIdx s)
        (k := k) (by rw [card_coneIdx]; exact Nat.lt_succ_of_lt hk)
        (((↑) : ι → WithTop ι) '' B) (posCone Δ) := by
  let hk' : k < (coneIdx s).card := by rw [card_coneIdx]; exact Nat.lt_succ_of_lt hk
  obtain ⟨⟨R', hR'_sub, _⟩, hnext_aff⟩ := existsUnique_affNextRegion hk hp
  obtain ⟨_, hnext_cone⟩ :=
    existsUnique_nextRegion hk' (affToConePairing_mem (Nat.le_of_lt hk) hp)
  let R'_c := (affContractToConeRegion g s (Nat.succ_le_of_lt hk) B R').1
  have hR'_coe : Subtype.val '' SetLike.coe R'_c = posCone (R' : Set V) :=
    coe_affContractToConeRegion g s (Nat.succ_le_of_lt hk) B R'
  change posCone (affUniqueNextRegion g s hk B Δ) =
    uniqueNextRegion (coneFun g) (coneIdx s) hk' (((↑) : ι → WithTop ι) '' B) (posCone Δ)
  rw [hnext_aff R' hR'_sub, hnext_cone R'_c (hR'_coe ▸ posCone_mono hR'_sub), hR'_coe]

private lemma affPairing_pos_or_neg {g : ι → Module.Dual ℝ V × ℝ} {s : Finset ι} {m : ℕ}
    (hm : m ≤ s.card) {B : Set ι} {Δ : Set V} (hp : (B, Δ) ∈ AffPairingDomain g s m)
    {e : ι} (he : e ∈ (s : Set ι) \ orderPrefix s m) :
    Δ ⊆ affHalfspacePos g e ∨ Δ ⊆ affHalfspaceNeg g e := by
  have hpc := affToConePairing_mem hm hp
  simp only [mem_linearPairingDomain_iff, affToConePairing_apply] at hpc
  obtain ⟨hBk_c, _, R_c, hΔ⟩ := hpc
  obtain ⟨hBk, hNBC, _, _⟩ := mem_affPairingDomain_pair hp
  have he_not_c : (e : WithTop ι) ∉ orderPrefix (coneIdx s) m := by
    rw [orderPrefix_coneIdx_of_le hm]; rintro ⟨x, hx, hEq⟩
    exact he.2 ((WithTop.coe_inj.mp hEq) ▸ hx)
  rw [← posCone_subset_linHalfspacePos_iff, ← posCone_subset_linHalfspaceNeg_iff, hΔ]
  exact region_sub_pos_or_neg_of_contract R_c (coe_mem_coneIdx_iff.mpr he.1) he_not_c
    (resFunctional_coneFun_coe_ne_zero hBk hNBC he)

/-- Compatibility of `affPhiStep` with `linearPhiStep` on `cA` via `affToConePairing`. -/
theorem affToConePairing_affPhiStep (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι) {k : ℕ}
    (hk : k < s.card) {p : Set ι × Set V} (hp : p ∈ AffPairingDomain g s k) :
    affToConePairing (affPhiStep g s hk p) =
      linearPhiStep (coneFun g) (coneIdx s)
        (k := k) (by rw [card_coneIdx]; exact Nat.lt_succ_of_lt hk) (affToConePairing p) := by
  rcases p with ⟨B, Δ⟩
  let hk' : k < (coneIdx s).card := by rw [card_coneIdx]; exact Nat.lt_succ_of_lt hk
  have helem : orderElem (coneIdx s) hk' = ((orderElem s hk : ι) : WithTop ι) :=
    orderElem_coneIdx_of_lt hk
  have hnext := posCone_affUniqueNextRegion hk hp
  have hpos_iff : Δ ⊆ affHalfspacePos g (orderElem s hk) ↔
      posCone Δ ⊆ linHalfspacePos (coneFun g) (orderElem (coneIdx s) hk') := by
    rw [helem, posCone_subset_linHalfspacePos_iff]
  obtain ⟨_, _, R, hR⟩ := mem_affPairingDomain_pair hp
  have hΔ_ne : Δ.Nonempty := hR ▸ R.nonempty
  have he_sdiff : orderElem s hk ∈ (s : Set ι) \ orderPrefix s k :=
    ⟨Finset.mem_coe.mpr (orderElem_mem hk), orderElem_notMem_orderPrefix hk⟩
  rcases affPairing_pos_or_neg (Nat.le_of_lt hk) hp he_sdiff with hpos | hneg
  · by_cases hEq : Δ = affUniqueNextRegion g s hk B Δ
    · rw [affPhiStep_of_pos_of_eq g s hk B Δ hpos hEq, affToConePairing_apply,
        linearPhiStep_of_pos_of_eq (coneFun g) (coneIdx s) hk' _ _ (hpos_iff.mp hpos)
          ((congrArg posCone hEq).trans hnext)]
    · have hne_c : posCone Δ ≠
          uniqueNextRegion (coneFun g) (coneIdx s) hk' (((↑) : ι → WithTop ι) '' B)
            (posCone Δ) :=
        fun h ↦ hEq (posCone_injective (h.trans hnext.symm))
      rw [affPhiStep_of_pos_of_ne g s hk B Δ hpos (fun h ↦ hEq h), affToConePairing_apply,
        affToConePairing_apply, linearPhiStep_of_pos_of_ne (coneFun g) (coneIdx s) hk' _ _
          (hpos_iff.mp hpos) hne_c, helem, Set.image_insert_eq, posCone_inter,
        posCone_affHyperplane, ← Set.inter_assoc, ← hnext]
      congr 1
      exact Set.inter_eq_left.mpr
        (inter_subset_left.trans (posCone_subset_linHalfspacePos_top _ g))
  · rw [affPhiStep_of_neg g s hk B Δ hΔ_ne hneg, affToConePairing_apply, affToConePairing_apply,
      linearPhiStep_of_neg (coneFun g) (coneIdx s) hk' _ _ (posCone_nonempty_iff.mpr hΔ_ne)
        (by rw [helem, posCone_subset_linHalfspaceNeg_iff]; exact hneg), hnext]

theorem affPhiStep_mem (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι) {k : ℕ}
    (hk : k < s.card) {p : Set ι × Set V} (hp : p ∈ AffPairingDomain g s k) :
    affPhiStep g s hk p ∈ AffPairingDomain g s (k + 1) := by
  have hk' : k < (coneIdx s).card := by rw [card_coneIdx]; exact Nat.lt_succ_of_lt hk
  rw [mem_affPairingDomain_iff_affToConePairing_mem (Nat.succ_le_of_lt hk),
    affToConePairing_affPhiStep g s hk hp]
  exact linearPhiStep_mem (coneFun g) (coneIdx s) hk' (affToConePairing_mem (Nat.le_of_lt hk) hp)

end AffPairingConeCompat

/-! ### 3. Explicit Inverse `affPhiStepInv` (`Remark \ref{inverse1}`) -/

section AffInverse
variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [LinearOrder ι]

/-- The unique region `\Delta_k'` of `A_k^c / (B_k \ {H_k})` containing `\Delta_k`. -/
noncomputable def affPrevUniqueRegion (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι) {k : ℕ}
    (hk : k < s.card) (B : Set ι) (Δ : Set V) : Set V := by
  classical
  exact if h : ∃ R' : AffContractRegion g s ((s : Set ι) \ orderPrefix s (k + 1))
      (B \ {orderElem s hk}), Δ ⊆ (R' : Set V) then ((Classical.choose h : _) : Set V) else Δ
lemma affPrevUniqueRegion_def (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι) {k : ℕ}
    (hk : k < s.card) (B : Set ι) (Δ : Set V) :
    affPrevUniqueRegion g s hk B Δ = by
      classical
      exact if h : ∃ R' : AffContractRegion g s ((s : Set ι) \ orderPrefix s (k + 1))
          (B \ {orderElem s hk}), Δ ⊆ (R' : Set V) then
        ((Classical.choose h : _) : Set V) else Δ := by rfl

private lemma affPrevUniqueRegion_eq_of_region {g : ι → Module.Dual ℝ V × ℝ} {s : Finset ι}
    {k : ℕ} (hk : k < s.card) {B : Set ι} {Δ : Set V} (hΔ_ne : Δ.Nonempty)
    {R' : AffContractRegion g s ((s : Set ι) \ orderPrefix s (k + 1)) (B \ {orderElem s hk})}
    (hsub : Δ ⊆ (R' : Set V)) : affPrevUniqueRegion g s hk B Δ = (R' : Set V) := by
  classical
  rw [affPrevUniqueRegion_def]; split_ifs with h
  · obtain ⟨_, hxΔ⟩ := hΔ_ne
    rw [show Classical.choose h = R' from by_contra fun hne ↦
      Set.disjoint_left.mp (AffContractRegion.disjoint_of_ne hne)
        ((Classical.choose_spec h) hxΔ) (hsub hxΔ)]
  · exact (h ⟨R', hsub⟩).elim

/-- The explicit inverse step map `\phi_k^{-1} : \mathscr{B}_k \to \mathscr{B}_{k-1}`
(`Remark \ref{inverse1}`). -/
noncomputable def affPhiStepInv (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι) {k : ℕ}
    (hk : k < s.card) (p : Set ι × Set V) : Set ι × Set V := by
  classical
  exact if p.2 ⊆ affHyperplane g (orderElem s hk) then
    (p.1 \ {orderElem s hk},
      affPrevUniqueRegion g s hk p.1 p.2 ∩ affHalfspacePos g (orderElem s hk))
  else if Disjoint p.2 (affHyperplane g (orderElem s hk)) then p
  else (p.1, affPrevUniqueRegion g s hk p.1 p.2 ∩ affHalfspaceNeg g (orderElem s hk))
lemma affPhiStepInv_def (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι) {k : ℕ}
    (hk : k < s.card) (p : Set ι × Set V) :
    affPhiStepInv g s hk p = by
      classical
      exact if p.2 ⊆ affHyperplane g (orderElem s hk) then
        (p.1 \ {orderElem s hk},
          affPrevUniqueRegion g s hk p.1 p.2 ∩ affHalfspacePos g (orderElem s hk))
      else if Disjoint p.2 (affHyperplane g (orderElem s hk)) then p
      else (p.1, affPrevUniqueRegion g s hk p.1 p.2 ∩ affHalfspaceNeg g (orderElem s hk)) := by
  rfl

theorem affPhiStepInv_of_subset (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι) {k : ℕ}
    (hk : k < s.card) (B : Set ι) (Δ : Set V)
    (hsub : Δ ⊆ affHyperplane g (orderElem s hk)) :
    affPhiStepInv g s hk (B, Δ) =
      (B \ {orderElem s hk},
        affPrevUniqueRegion g s hk B Δ ∩ affHalfspacePos g (orderElem s hk)) := by
  classical
  rw [affPhiStepInv_def]; dsimp only; rw [ite_eq_left_iff.mpr fun h ↦ (h hsub).elim]

theorem affPhiStepInv_of_disjoint (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι) {k : ℕ}
    (hk : k < s.card) (B : Set ι) (Δ : Set V) (hΔ_ne : Δ.Nonempty)
    (hdisj : Disjoint Δ (affHyperplane g (orderElem s hk))) :
    affPhiStepInv g s hk (B, Δ) = (B, Δ) := by
  classical
  have hnot : ¬ Δ ⊆ affHyperplane g (orderElem s hk) := fun hsub ↦
    let ⟨_, hx⟩ := hΔ_ne; Set.disjoint_left.mp hdisj hx (hsub hx)
  rw [affPhiStepInv_def]; dsimp only
  rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim, ite_eq_left_iff.mpr fun h ↦ (h hdisj).elim]

theorem affPhiStepInv_of_inter_not_subset (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι) {k : ℕ}
    (hk : k < s.card) (B : Set ι) (Δ : Set V)
    (hinter : (Δ ∩ affHyperplane g (orderElem s hk)).Nonempty)
    (hnot : ¬ Δ ⊆ affHyperplane g (orderElem s hk)) :
    affPhiStepInv g s hk (B, Δ) =
      (B, affPrevUniqueRegion g s hk B Δ ∩ affHalfspaceNeg g (orderElem s hk)) := by
  classical
  have hnd : ¬ Disjoint Δ (affHyperplane g (orderElem s hk)) :=
    Set.not_disjoint_iff_nonempty_inter.mpr hinter
  rw [affPhiStepInv_def]; dsimp only
  rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim, ite_eq_right_iff.mpr fun h ↦ (hnd h).elim]

variable [FiniteDimensional ℝ V]

/-- If `B ⊆ orderPrefix s m`, `IsAffineNBC g s B`, and `e ∈ s \ orderPrefix s m`, then
`affInter g B` is not contained in `affHyperplane g e`. -/
theorem not_affInter_subset_affHyperplane_of_isAffineNBC {g : ι → Module.Dual ℝ V × ℝ}
    {s : Finset ι} {m : ℕ} {B : Set ι} (hBm : B ⊆ orderPrefix s m) (hNBC : IsAffineNBC g s B)
    {e : ι} (he : e ∈ (s : Set ι) \ orderPrefix s m) :
    ¬ affInter g B ⊆ affHyperplane g e := by
  rw [← resFunctional_coneFun_coe_eq_zero_iff g hNBC.nonempty_affInter e]
  exact resFunctional_coneFun_coe_ne_zero hBm hNBC he

theorem existsUnique_affPrevRegion {g : ι → Module.Dual ℝ V × ℝ} {s : Finset ι} {k : ℕ}
    (hk : k < s.card) {B : Set ι} {Δ : Set V} (hq : (B, Δ) ∈ AffPairingDomain g s (k + 1)) :
    (∃! R' : AffContractRegion g s ((s : Set ι) \ orderPrefix s (k + 1))
        (B \ {orderElem s hk}), Δ ⊆ (R' : Set V)) ∧
    ∀ R' : AffContractRegion g s ((s : Set ι) \ orderPrefix s (k + 1))
        (B \ {orderElem s hk}), Δ ⊆ (R' : Set V) →
      affPrevUniqueRegion g s hk B Δ = (R' : Set V) := by
  obtain ⟨hBk1, hNBC, R, hΔ⟩ := mem_affPairingDomain_pair hq
  have hcomp_sub : affContractComplement g s ((s : Set ι) \ orderPrefix s (k + 1)) B ⊆
      affContractComplement g s ((s : Set ι) \ orderPrefix s (k + 1)) (B \ {orderElem s hk}) :=
    fun _ hx ↦ mem_affContractComplement_iff.mpr
      ⟨affInter_anti sdiff_subset (mem_affContractComplement_iff.mp hx).1,
        fun e hes hek1 _ ↦ (mem_affContractComplement_iff.mp hx).2 e hes hek1
          (not_affInter_subset_affHyperplane_of_isAffineNBC hBk1 hNBC hek1)⟩
  exact ⟨existsUnique_affContractRegion_of_subset R hΔ hcomp_sub,
    fun _ hsub ↦ affPrevUniqueRegion_eq_of_region hk (hΔ ▸ R.nonempty) hsub⟩

private lemma mem_affHyperplane_iff_mem_of_affPairingDomain {g : ι → Module.Dual ℝ V × ℝ}
    {s : Finset ι} {k : ℕ} (hk : k < s.card) {B : Set ι} {Δ : Set V}
    (hq : (B, Δ) ∈ AffPairingDomain g s (k + 1)) :
    Δ ⊆ affHyperplane g (orderElem s hk) ↔ orderElem s hk ∈ B := by
  let e := orderElem s hk
  refine ⟨fun hsub ↦ by_contra fun heB ↦ ?_, fun heB ↦ ?_⟩
  · have hpc := affToConePairing_mem (Nat.succ_le_of_lt hk) hq
    simp only [mem_linearPairingDomain_iff, affToConePairing_apply] at hpc
    obtain ⟨_, _, R_c, hR_c⟩ := hpc
    obtain ⟨hBk1, hNBC, _, _⟩ := mem_affPairingDomain_pair hq
    have hBk : B ⊆ orderPrefix s k := fun x hx ↦ by
      have h1 := hBk1 hx; rw [orderPrefix_succ hk, mem_insert_iff] at h1
      exact h1.resolve_left fun hEq ↦ heB (by subst hEq; exact hx)
    have hne := resFunctional_coneFun_coe_ne_zero hBk hNBC
      ⟨Finset.mem_coe.mpr (orderElem_mem hk), orderElem_notMem_orderPrefix hk⟩
    obtain ⟨w, hw⟩ : ∃ w, resFunctional (coneFun g) (((↑) : ι → WithTop ι) '' B)
        (e : WithTop ι) w ≠ 0 := by_contra fun h ↦ by push Not at h; exact hne (LinearMap.ext h)
    obtain ⟨y₀, hy₀⟩ := R_c.nonempty
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp R_c.isOpen y₀ hy₀
    let δ : ℝ := ε / (2 * (‖w‖ + 1)); have hδ : 0 < δ := by positivity
    have hmem : y₀ + δ • w ∈ R_c := hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hδ.le]
      have hmul : δ * (2 * (‖w‖ + 1)) = ε := div_mul_cancel₀ ε (by positivity)
      nlinarith [norm_nonneg w])
    have hsub_c : Subtype.val '' SetLike.coe R_c ⊆ linHyperplane (coneFun g) (e : WithTop ι) := by
      rw [← hR_c]
      exact (posCone_mono hsub).trans (by rw [posCone_affHyperplane]; exact inter_subset_left)
    have h0 := mem_linHyperplane_iff.mp (hsub_c ⟨y₀, hy₀, rfl⟩)
    have h1 := mem_linHyperplane_iff.mp (hsub_c ⟨y₀ + δ • w, hmem, rfl⟩)
    rw [← resFunctional_apply (coneFun g) (((↑) : ι → WithTop ι) '' B) (e : WithTop ι)] at h0 h1
    rw [map_add, map_smul, smul_eq_mul, h0, zero_add, mul_eq_zero] at h1
    exact hw (h1.resolve_left hδ.ne')
  · obtain ⟨_, _, R, hΔ⟩ := mem_affPairingDomain_pair hq
    rw [hΔ]; exact fun _ hx ↦
      mem_affHyperplane_iff.mpr (mem_affInter_iff.mp (R.subset_affInter hx) e heB)

private lemma affPrevUniqueRegion_eq_self_of_not_subset {g : ι → Module.Dual ℝ V × ℝ}
    {s : Finset ι} {k : ℕ} (hk : k < s.card) {B : Set ι} {Δ : Set V}
    (hq : (B, Δ) ∈ AffPairingDomain g s (k + 1))
    (hsub : ¬ Δ ⊆ affHyperplane g (orderElem s hk)) :
    orderElem s hk ∉ B ∧ B ⊆ orderPrefix s k ∧ affPrevUniqueRegion g s hk B Δ = Δ := by
  let e := orderElem s hk
  have heB : e ∉ B := fun h ↦ hsub ((mem_affHyperplane_iff_mem_of_affPairingDomain hk hq).mpr h)
  obtain ⟨hBk1, _, R, hΔ⟩ := mem_affPairingDomain_pair hq
  have hBk : B ⊆ orderPrefix s k := fun x hxB ↦ by
    have h1 := hBk1 hxB; rw [orderPrefix_succ hk, mem_insert_iff] at h1
    exact h1.resolve_left fun hEq ↦ heB (by subst hEq; exact hxB)
  have hBsdiff : B \ {e} = B := Set.sdiff_singleton_eq_self heB
  obtain ⟨_, hprev⟩ := existsUnique_affPrevRegion hk hq
  have hprev_eq : affPrevUniqueRegion g s hk B Δ = Δ :=
    (hprev (affContractRegionEquivOfB hBsdiff.symm R)
      (by rw [coe_affContractRegionEquivOfB, hΔ])).trans
      ((coe_affContractRegionEquivOfB hBsdiff.symm R).trans hΔ.symm)
  exact ⟨heB, hBk, hprev_eq⟩

omit [LinearOrder ι] [FiniteDimensional ℝ V] in
private lemma posCone_inter_affHalfspacePos (g : ι → Module.Dual ℝ V × ℝ) (e : ι) (Δ : Set V) :
    posCone (Δ ∩ affHalfspacePos g e) =
      posCone Δ ∩ linHalfspacePos (coneFun g) (e : WithTop ι) := by
  ext ⟨v, z⟩; simp only [mem_posCone_iff, mem_inter_iff, mem_affHalfspacePos_iff,
    mem_linHalfspacePos_iff, coneFun_coe, coneForm_apply, map_smul, smul_eq_mul]
  exact ⟨fun ⟨hz, hv, hlt⟩ ↦ ⟨⟨hz, hv⟩, by rw [lt_inv_mul_iff₀ hz] at hlt; linarith⟩,
    fun ⟨⟨hz, hv⟩, hlt⟩ ↦ ⟨hz, hv, by rw [lt_inv_mul_iff₀ hz]; linarith⟩⟩

omit [LinearOrder ι] [FiniteDimensional ℝ V] in
private lemma posCone_inter_affHalfspaceNeg (g : ι → Module.Dual ℝ V × ℝ) (e : ι) (Δ : Set V) :
    posCone (Δ ∩ affHalfspaceNeg g e) =
      posCone Δ ∩ linHalfspaceNeg (coneFun g) (e : WithTop ι) := by
  ext ⟨v, z⟩; simp only [mem_posCone_iff, mem_inter_iff, mem_affHalfspaceNeg_iff,
    mem_linHalfspaceNeg_iff, coneFun_coe, coneForm_apply, map_smul, smul_eq_mul]
  exact ⟨fun ⟨hz, hv, hlt⟩ ↦ ⟨⟨hz, hv⟩, by rw [inv_mul_lt_iff₀ hz] at hlt; linarith⟩,
    fun ⟨⟨hz, hv⟩, hlt⟩ ↦ ⟨hz, hv, by rw [inv_mul_lt_iff₀ hz]; linarith⟩⟩

omit [LinearOrder ι] [FiniteDimensional ℝ V] in
private lemma exists_cone_mem_hyperplane {g : ι → Module.Dual ℝ V × ℝ} {B : Set ι} {e : ι}
    {Δ : Set V} {x : V} (hxΔ : x ∈ Δ) (hxH : x ∈ affHyperplane g e)
    {R_c : Set ↥(subspaceOf (coneFun g) (((↑) : ι → WithTop ι) '' B))}
    (hR_coe : Subtype.val '' R_c = posCone Δ) :
    (R_c ∩ {y | coneFun g (e : WithTop ι) y.1 = 0}).Nonempty := by
  have hx_pos : embedOne V x ∈ posCone Δ := embedOne_mem_posCone_iff.mpr hxΔ
  rw [← hR_coe] at hx_pos; obtain ⟨y₀, hy₀R, hy₀_eq⟩ := hx_pos
  refine ⟨y₀, hy₀R, ?_⟩
  rw [Set.mem_ofPred_eq, hy₀_eq, coneFun_coe, coneForm_apply, embedOne_apply, mul_one,
    sub_eq_zero]
  exact mem_affHyperplane_iff.mp hxH

private lemma exists_region_inter_halfspace {g : ι → Module.Dual ℝ V × ℝ} {s : Finset ι}
    {k : ℕ} (hk : k < s.card) {B₀ : Set ι} (hB₀ : B₀ ⊆ orderPrefix s k)
    (hNBC : IsAffineNBC g s B₀)
    (R' : Region (contractArrFinset (coneFun g) (coneIdx s)
      ((coneIdx s : Set (WithTop ι)) \ orderPrefix (coneIdx s) (k + 1))
      (((↑) : ι → WithTop ι) '' B₀)))
    {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (hinter : ((R' : Set ↥(subspaceOf (coneFun g) (((↑) : ι → WithTop ι) '' B₀))) ∩
      {y | coneFun g ((orderElem s hk : ι) : WithTop ι) y.1 = 0}).Nonempty) :
    ∃ R₀ : Region (contractArrFinset (coneFun g) (coneIdx s)
      ((coneIdx s : Set (WithTop ι)) \ orderPrefix (coneIdx s) k)
      (((↑) : ι → WithTop ι) '' B₀)),
      Subtype.val '' (R₀ : Set ↥(subspaceOf (coneFun g) (((↑) : ι → WithTop ι) '' B₀))) =
        Subtype.val '' (R' : Set ↥(subspaceOf (coneFun g) (((↑) : ι → WithTop ι) '' B₀))) ∩
          {p : V × ℝ | 0 < sgn * coneFun g ((orderElem s hk : ι) : WithTop ι) p} := by
  classical
  let f_c := coneFun g; let s_c := coneIdx s; let e := orderElem s hk
  have hk' : k < s_c.card := by rw [card_coneIdx]; exact Nat.lt_succ_of_lt hk
  have hes : e ∈ (s : Set ι) \ orderPrefix s k :=
    ⟨Finset.mem_coe.mpr (orderElem_mem hk), orderElem_notMem_orderPrefix hk⟩
  have helem : orderElem s_c hk' = (e : WithTop ι) := orderElem_coneIdx_of_lt hk
  have hne := resFunctional_coneFun_coe_ne_zero hB₀ hNBC hes
  let W := ↥(subspaceOf f_c (((↑) : ι → WithTop ι) '' B₀))
  let φ : Module.Dual ℝ W := sgn • resFunctional f_c (((↑) : ι → WithTop ι) '' B₀) (e : WithTop ι)
  have hφ : φ ≠ 0 := by rcases hsgn with rfl | rfl <;> [simpa [φ] using hne; simpa [φ] using hne]
  have hφ_apply : ∀ y : W, φ y = sgn * f_c (e : WithTop ι) y.1 := fun y ↦ by
    rw [LinearMap.smul_apply, smul_eq_mul, resFunctional_apply]
  let A_k := contractArrFinset f_c s_c ((s_c : Set (WithTop ι)) \ orderPrefix s_c k)
    (((↑) : ι → WithTop ι) '' B₀)
  let A_k1 := contractArrFinset f_c s_c ((s_c : Set (WithTop ι)) \ orderPrefix s_c (k + 1))
    (((↑) : ι → WithTop ι) '' B₀)
  have hAk_eq : A_k = insert (AffineHyperplane.mkOfDual hne 0) A_k1 := by
    ext H; rw [Finset.mem_insert, mem_contractArrFinset_iff, mem_contractArrFinset_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, hus, huk, hneu, rfl⟩; by_cases hu : u = (e : WithTop ι)
      · left; subst hu; rfl
      · right; refine ⟨u, hus, ⟨hus, fun huk1 ↦ ?_⟩, hneu, rfl⟩
        rw [orderPrefix_succ hk', helem, mem_insert_iff] at huk1; exact huk1.elim hu huk.2
    · rintro (rfl | ⟨u, hus, huk1, hneu, rfl⟩)
      · refine ⟨(e : WithTop ι), coe_mem_coneIdx_iff.mpr hes.1,
          ⟨coe_mem_coneIdx_iff.mpr hes.1, ?_⟩, hne, rfl⟩
        rw [← helem]; exact orderElem_notMem_orderPrefix hk'
      · exact ⟨u, hus, ⟨hus, fun huk ↦ huk1.2 (orderPrefix_mono (Nat.le_succ k) huk)⟩, hneu, rfl⟩
  let U : Set W := {y ∈ (R' : Set W) | 0 < φ y}
  obtain ⟨z₀, hz₀_R', hz₀_0⟩ := hinter
  obtain ⟨w, hw⟩ : ∃ w : W, φ w ≠ 0 :=
    by_contra fun h ↦ by push Not at h; exact hφ (LinearMap.ext h)
  let v : W := (φ w)⁻¹ • w; have hφv : φ v = 1 := by simp [v, inv_mul_cancel₀ hw]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp R'.isOpen z₀ hz₀_R'
  let δ : ℝ := ε / (2 * (‖v‖ + 1)); have hδ : 0 < δ := by positivity
  have hy₀_mem : z₀ + δ • v ∈ U := ⟨hball (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le]
    have hmul : δ * (2 * (‖v‖ + 1)) = ε := div_mul_cancel₀ ε (by positivity)
    nlinarith [norm_nonneg v]), by
    rw [map_add, map_smul, smul_eq_mul, hφ_apply, hz₀_0, mul_zero, zero_add, hφv, mul_one]
    exact hδ⟩
  have hU_conv : Convex ℝ U := fun x hx y hy a b ha hb hab ↦ ⟨R'.convex hx.1 hy.1 ha hb hab, by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [show b = 1 by linarith, zero_mul, zero_add, one_mul]; exact hy.2
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx.2) (mul_nonneg hb hy.2.le)⟩
  have hU_sub : U ⊆ setAffineComplement A_k := fun y hy ↦ by
    rw [hAk_eq, setAffineComplement_insert, Set.mem_sdiff, SetLike.mem_coe,
      AffineHyperplane.mem_mkOfDual_iff, resFunctional_apply]
    exact ⟨R'.subset_setAffineComplement hy.1, fun h0 ↦ by
      have hgt := hy.2; rw [hφ_apply, h0, mul_zero] at hgt; exact lt_irrefl 0 hgt⟩
  have hcc_eq : connectedComponentIn (setAffineComplement A_k) (z₀ + δ • v) = U := by
    refine Subset.antisymm (fun z hz ↦ ⟨?_, ?_⟩)
      (hU_conv.isPreconnected.subset_connectedComponentIn hy₀_mem hU_sub)
    · have hz' := connectedComponentIn_mono (z₀ + δ • v)
        (show setAffineComplement A_k ⊆ setAffineComplement A_k1 by
          rw [hAk_eq, setAffineComplement_insert]; exact Set.sdiff_subset) hz
      rwa [← coe_regionOfPoint (R'.subset_setAffineComplement hy₀_mem.1),
        ← eq_regionOfPoint_of_mem hy₀_mem.1] at hz'
    · have hcov : connectedComponentIn (setAffineComplement A_k) (z₀ + δ • v) ⊆
          {y : W | 0 < φ y} ∪ {y : W | φ y < 0} := fun y hy ↦ by
        have hyc := connectedComponentIn_subset _ _ hy
        rw [hAk_eq, setAffineComplement_insert, Set.mem_sdiff, SetLike.mem_coe,
          AffineHyperplane.mem_mkOfDual_iff, resFunctional_apply] at hyc
        exact lt_or_gt_of_ne (show φ y ≠ 0 from by
          rw [hφ_apply]
          exact mul_ne_zero (by rcases hsgn with rfl | rfl <;> norm_num) hyc.2).symm
      exact isPreconnected_connectedComponentIn.subset_left_of_subset_union
        (isOpen_lt continuous_const φ.continuous_of_finiteDimensional)
        (isOpen_lt φ.continuous_of_finiteDimensional continuous_const)
        (Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1 h2) hcov
        ⟨z₀ + δ • v, mem_connectedComponentIn (hU_sub hy₀_mem), hy₀_mem.2⟩ hz
  refine ⟨⟨U, isRegion_iff.mpr ⟨z₀ + δ • v, hU_sub hy₀_mem, hcc_eq.symm⟩⟩, ?_⟩
  ext p; simp only [U, mem_image, SetLike.mem_coe, mem_inter_iff, mem_ofPred_eq]
  exact ⟨by rintro ⟨y, ⟨hyR', hyφ⟩, rfl⟩; exact ⟨⟨y, hyR', rfl⟩, by rwa [← hφ_apply]⟩,
    by rintro ⟨⟨y, hyR', rfl⟩, hp⟩; exact ⟨y, ⟨hyR', by rwa [hφ_apply]⟩, rfl⟩⟩

private lemma mem_affPairingDomain_of_cone_region {g : ι → Module.Dual ℝ V × ℝ} {s : Finset ι}
    {k : ℕ} (hk : k ≤ s.card) {B : Set ι} {Δ : Set V} (hBk : B ⊆ orderPrefix s k)
    (hNBC : IsAffineNBC g s B)
    (R_c : Region (contractArrFinset (coneFun g) (coneIdx s)
      ((coneIdx s : Set (WithTop ι)) \ orderPrefix (coneIdx s) k)
      (((↑) : ι → WithTop ι) '' B)))
    (hΔ : posCone Δ = Subtype.val '' SetLike.coe R_c) :
    (B, Δ) ∈ AffPairingDomain g s k := by
  refine (mem_affPairingDomain_iff_affToConePairing_mem hk).mpr ?_
  rw [mem_linearPairingDomain_iff, affToConePairing_apply]; dsimp only
  refine ⟨?_, (isAffineNBC_iff_cone_isNBCMax g s B).mp hNBC, R_c, hΔ⟩
  rw [orderPrefix_coneIdx_of_le hk]; exact Set.image_mono hBk

theorem affPhiStepInv_mem (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι) {k : ℕ}
    (hk : k < s.card) {q : Set ι × Set V} (hq : q ∈ AffPairingDomain g s (k + 1)) :
    affPhiStepInv g s hk q ∈ AffPairingDomain g s k := by
  rcases q with ⟨B, Δ⟩; have hk1 : k + 1 ≤ s.card := Nat.succ_le_of_lt hk
  obtain ⟨hBk1, hNBC, R, hΔ⟩ := mem_affPairingDomain_pair hq
  have hΔ_ne : Δ.Nonempty := hΔ ▸ R.nonempty
  by_cases hsub : Δ ⊆ affHyperplane g (orderElem s hk)
  · rw [affPhiStepInv_of_subset g s hk B Δ hsub]
    have hB₀ : B \ {orderElem s hk} ⊆ orderPrefix s k := fun x ⟨hxB, hxe⟩ ↦ by
      have h1 := hBk1 hxB; rw [orderPrefix_succ hk, mem_insert_iff] at h1
      exact h1.resolve_left hxe
    have hNBC₀ := hNBC.subset (sdiff_subset (t := {orderElem s hk}))
    obtain ⟨⟨R', hR'_sub, _⟩, hprev_eq⟩ := existsUnique_affPrevRegion hk hq
    have hΔ' : affPrevUniqueRegion g s hk B Δ = (R' : Set V) := hprev_eq R' hR'_sub
    let R'_c := (affContractToConeRegion g s hk1 (B \ {orderElem s hk}) R').1
    have hR'_coe := coe_affContractToConeRegion g s hk1 (B \ {orderElem s hk}) R'
    obtain ⟨x₀, hx₀Δ⟩ := hΔ_ne
    have hinter_c := exists_cone_mem_hyperplane (hR'_sub hx₀Δ) (hsub hx₀Δ) hR'_coe
    obtain ⟨R₀_c, hR₀_eq⟩ := exists_region_inter_halfspace hk hB₀ hNBC₀ R'_c (Or.inl rfl) hinter_c
    exact mem_affPairingDomain_of_cone_region (Nat.le_of_lt hk) hB₀ hNBC₀ R₀_c (by
      rw [hR₀_eq, hR'_coe, ← hΔ', posCone_inter_affHalfspacePos]
      congr 1; ext p; simp [mem_linHalfspacePos_iff])
  · obtain ⟨_, hBk, hprev_eq⟩ := affPrevUniqueRegion_eq_self_of_not_subset hk hq hsub
    by_cases hdisj : Disjoint Δ (affHyperplane g (orderElem s hk))
    · rw [affPhiStepInv_of_disjoint g s hk B Δ hΔ_ne hdisj]
      have hΔ_comp : Δ ⊆ affContractComplement g s ((s : Set ι) \ orderPrefix s k) B := fun x hx ↦
        mem_affContractComplement_iff.mpr
          ⟨(mem_affContractComplement_iff.mp (R.subset_affContractComplement (hΔ ▸ hx))).1,
            fun e' hes he'k hns hx' ↦ by
              rcases eq_or_ne e' (orderElem s hk) with rfl | hne
              · exact Set.disjoint_left.mp hdisj hx hx'
              · exact (mem_affContractComplement_iff.mp
                  (R.subset_affContractComplement (hΔ ▸ hx))).2 e' hes
                  ⟨hes, fun hk1' ↦ by
                    rw [orderPrefix_succ hk, mem_insert_iff] at hk1'; exact hk1'.elim hne he'k.2⟩
                  hns hx'⟩
      obtain ⟨x₀, hx₀Δ⟩ := hΔ_ne; let R₀ := affContractRegionOfPoint (hΔ_comp hx₀Δ)
      have hcomp_sub : affContractComplement g s ((s : Set ι) \ orderPrefix s k) B ⊆
          affContractComplement g s ((s : Set ι) \ orderPrefix s (k + 1)) B :=
        affContractComplement_mono fun _ ⟨hx, hxk1⟩ ↦
          ⟨hx, fun hxk ↦ hxk1 (orderPrefix_mono (Nat.le_succ k) hxk)⟩
      have hR₀_eq : (R₀ : Set V) = Δ := Subset.antisymm
        ((coe_affContractRegionOfPoint (hΔ_comp hx₀Δ)).symm ▸
          (connectedComponentIn_mono x₀ hcomp_sub).trans (by
            rw [← coe_affContractRegionOfPoint (R.subset_affContractComplement (hΔ ▸ hx₀Δ)),
              ← eq_affContractRegionOfPoint_of_mem (hΔ ▸ hx₀Δ), hΔ]))
        ((coe_affContractRegionOfPoint (hΔ_comp hx₀Δ)).symm ▸
          (hΔ ▸ R.isConnected.isPreconnected).subset_connectedComponentIn hx₀Δ hΔ_comp)
      exact mem_affPairingDomain_iff.mpr ⟨hBk, hNBC, R₀, hR₀_eq.symm⟩
    · obtain ⟨x_int, hx_int⟩ := Set.not_disjoint_iff_nonempty_inter.mp hdisj
      rw [affPhiStepInv_of_inter_not_subset g s hk B Δ ⟨x_int, hx_int⟩ hsub]
      let R_c := (affContractToConeRegion g s hk1 B R).1
      have hR_coe : Subtype.val '' SetLike.coe R_c = posCone Δ := by
        rw [coe_affContractToConeRegion, hΔ]
      have hinter_c := exists_cone_mem_hyperplane hx_int.1 hx_int.2 hR_coe
      obtain ⟨R₀_c, hR₀_eq⟩ := exists_region_inter_halfspace hk hBk hNBC R_c (Or.inr rfl) hinter_c
      exact mem_affPairingDomain_of_cone_region (Nat.le_of_lt hk) hBk hNBC R₀_c (by
        rw [hprev_eq, hR₀_eq, hR_coe, posCone_inter_affHalfspaceNeg]
        congr 1; ext p; simp [mem_linHalfspaceNeg_iff])

theorem affPhiStep_affPhiStepInv (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι) {k : ℕ}
    (hk : k < s.card) {q : Set ι × Set V} (hq : q ∈ AffPairingDomain g s (k + 1)) :
    affPhiStep g s hk (affPhiStepInv g s hk q) = q := by
  rcases q with ⟨B, Δ⟩; let e := orderElem s hk; have hk1 : k + 1 ≤ s.card := Nat.succ_le_of_lt hk
  obtain ⟨_, _, R, hΔ⟩ := mem_affPairingDomain_pair hq
  have hΔ_ne : Δ.Nonempty := hΔ ▸ R.nonempty
  by_cases hsub : Δ ⊆ affHyperplane g e
  · have heB : e ∈ B := (mem_affHyperplane_iff_mem_of_affPairingDomain hk hq).mp hsub
    have hinv_mem := affPhiStepInv_mem g s hk hq
    rw [affPhiStepInv_of_subset g s hk B Δ hsub] at hinv_mem ⊢
    obtain ⟨⟨R', hR'_sub, _⟩, hprev_eq⟩ := existsUnique_affPrevRegion hk hq
    have hΔ' : affPrevUniqueRegion g s hk B Δ = (R' : Set V) := hprev_eq R' hR'_sub
    have hnext_eq : affUniqueNextRegion g s hk (B \ {e})
        (affPrevUniqueRegion g s hk B Δ ∩ affHalfspacePos g e) =
        affPrevUniqueRegion g s hk B Δ := by
      obtain ⟨_, hnext⟩ := existsUnique_affNextRegion hk hinv_mem
      exact (hnext R' (by rw [hΔ']; exact inter_subset_left)).trans hΔ'.symm
    have hnot_eq : affPrevUniqueRegion g s hk B Δ ∩ affHalfspacePos g e ≠
        affUniqueNextRegion g s hk (B \ {e})
          (affPrevUniqueRegion g s hk B Δ ∩ affHalfspacePos g e) := fun hEq ↦ by
      obtain ⟨x₀, hx₀Δ⟩ := hΔ_ne
      have hx₀_mem : x₀ ∈ affPrevUniqueRegion g s hk B Δ ∩ affHalfspacePos g e := by
        rw [hEq, hnext_eq, hΔ']; exact hR'_sub hx₀Δ
      exact (mem_affHyperplane_iff.mp (hsub hx₀Δ)).symm.not_lt
        (mem_affHalfspacePos_iff.mp hx₀_mem.2)
    rw [affPhiStep_of_pos_of_ne g s hk (B \ {e}) _ inter_subset_right hnot_eq, hnext_eq,
      Set.insert_sdiff_singleton, insert_eq_of_mem heB]
    congr 1; apply posCone_injective
    let W := ↥(subspaceOf (coneFun g) (((↑) : ι → WithTop ι) '' (B \ {e})))
    let W₁ := ↥(subspaceOf (coneFun g) (((↑) : ι → WithTop ι) '' B))
    let ι₁ : W₁ →ₗ[ℝ] W := Submodule.inclusion (subspaceOf_mono (Set.image_mono sdiff_subset))
    let R'_c := (affContractToConeRegion g s hk1 (B \ {e}) R').1
    let R_c := (affContractToConeRegion g s hk1 B R).1
    have hR'_coe : Subtype.val '' (R'_c : Set W) = posCone (R' : Set V) :=
      coe_affContractToConeRegion g s hk1 (B \ {e}) R'
    have hR_coe : Subtype.val '' (R_c : Set W₁) = posCone Δ :=
      (coe_affContractToConeRegion g s hk1 B R).trans (congrArg posCone hΔ.symm)
    obtain ⟨w₀, hw₀R⟩ := R_c.nonempty
    have hw₀_pre : ι₁ w₀ ∈ (R'_c : Set W) := by
      have hp : (w₀ : V × ℝ) ∈ posCone (R' : Set V) :=
        posCone_mono hR'_sub (hR_coe ▸ ⟨w₀, hw₀R, rfl⟩)
      rw [← hR'_coe] at hp; obtain ⟨w', hw', hEq⟩ := hp
      exact (Subtype.ext hEq.symm : ι₁ w₀ = w') ▸ hw'
    have hpre_sub : ι₁ ⁻¹' (R'_c : Set W) ⊆ setAffineComplement (contractArrFinset (coneFun g)
        (coneIdx s) ((coneIdx s : Set (WithTop ι)) \ orderPrefix (coneIdx s) (k + 1))
        (((↑) : ι → WithTop ι) '' B)) := fun w hw ↦ by
      rw [mem_setAffineComplement_contractArrFinset_iff]; intro u hus huk1 hne_w
      refine (mem_setAffineComplement_contractArrFinset_iff.mp
        (R'_c.subset_setAffineComplement hw)) u hus huk1 fun h0 ↦ hne_w (LinearMap.ext fun y ↦ ?_)
      rw [resFunctional_apply]
      exact (resFunctional_apply (coneFun g) (((↑) : ι → WithTop ι) '' (B \ {e})) u
        (ι₁ y)).symm.trans (DFunLike.congr_fun h0 (ι₁ y))
    have hpre_sub_R : ι₁ ⁻¹' (R'_c : Set W) ⊆ (R_c : Set W₁) := by
      rw [eq_regionOfPoint_of_mem hw₀R, coe_regionOfPoint]
      exact (R'_c.convex.linear_preimage ι₁).isPreconnected.subset_connectedComponentIn
        hw₀_pre hpre_sub
    rw [posCone_inter, posCone_affHyperplane, hΔ']
    refine Subset.antisymm (fun p ⟨hpΔ', hpH, _⟩ ↦ ?_) fun p hp ↦ ⟨posCone_mono hR'_sub hp,
      posCone_affHyperplane g e ▸ posCone_mono hsub hp⟩
    rw [← hR'_coe] at hpΔ'; obtain ⟨w', hw', rfl⟩ := hpΔ'
    have hw'_W₁ : w'.1 ∈ subspaceOf (coneFun g) (((↑) : ι → WithTop ι) '' B) := by
      rw [mem_subspaceOf_iff]; rintro u ⟨x, hxB, rfl⟩
      rcases eq_or_ne x e with rfl | hxe
      · rw [mem_linHyperplane_iff.mp hpH]
      · exact mem_subspaceOf_iff.mp w'.2 _ ⟨x, ⟨hxB, hxe⟩, rfl⟩
    rw [← hR_coe]
    exact ⟨⟨w'.1, hw'_W₁⟩, hpre_sub_R (show ι₁ ⟨w'.1, hw'_W₁⟩ ∈ R'_c from hw'), rfl⟩
  · obtain ⟨_, _, hprev_eq⟩ := affPrevUniqueRegion_eq_self_of_not_subset hk hq hsub
    by_cases hdisj : Disjoint Δ (affHyperplane g e)
    · rw [affPhiStepInv_of_disjoint g s hk B Δ hΔ_ne hdisj]
      have hinv_mem := affPhiStepInv_mem g s hk hq
      rw [affPhiStepInv_of_disjoint g s hk B Δ hΔ_ne hdisj] at hinv_mem
      have hnext_eq : affUniqueNextRegion g s hk B Δ = Δ :=
        ((existsUnique_affNextRegion hk hinv_mem).2 R (hΔ ▸ Subset.rfl)).trans hΔ.symm
      rcases affPairing_pos_or_neg (Nat.le_of_lt hk) hinv_mem
          ⟨Finset.mem_coe.mpr (orderElem_mem hk), orderElem_notMem_orderPrefix hk⟩ with
          hpos | hneg
      · exact affPhiStep_of_pos_of_eq g s hk B Δ hpos hnext_eq.symm
      · rw [affPhiStep_of_neg g s hk B Δ hΔ_ne hneg, hnext_eq]
    · obtain ⟨x_int, hx_int⟩ := Set.not_disjoint_iff_nonempty_inter.mp hdisj
      have hinv_mem := affPhiStepInv_mem g s hk hq
      rw [affPhiStepInv_of_inter_not_subset g s hk B Δ ⟨x_int, hx_int⟩ hsub,
        hprev_eq] at hinv_mem ⊢
      have hinv_ne : (Δ ∩ affHalfspaceNeg g e).Nonempty := by
        obtain ⟨_, _, R₀, hR₀⟩ := mem_affPairingDomain_pair hinv_mem; exact hR₀ ▸ R₀.nonempty
      have hnext_eq : affUniqueNextRegion g s hk B (Δ ∩ affHalfspaceNeg g e) = Δ :=
        ((existsUnique_affNextRegion hk hinv_mem).2 R (hΔ ▸ inter_subset_left)).trans hΔ.symm
      rw [affPhiStep_of_neg g s hk B (Δ ∩ affHalfspaceNeg g e) hinv_ne inter_subset_right,
        hnext_eq]

theorem affPhiStep_injOn (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι) {k : ℕ}
    (hk : k < s.card) : Set.InjOn (affPhiStep g s hk) (AffPairingDomain g s k) := by
  intro p₁ hp₁ p₂ hp₂ hEq
  let hk' : k < (coneIdx s).card := by rw [card_coneIdx]; exact Nat.lt_succ_of_lt hk
  have hcone_eq : linearPhiStep (coneFun g) (coneIdx s) hk' (affToConePairing p₁) =
      linearPhiStep (coneFun g) (coneIdx s) hk' (affToConePairing p₂) := by
    rw [← affToConePairing_affPhiStep g s hk hp₁, ← affToConePairing_affPhiStep g s hk hp₂, hEq]
  have hinj := (linearPhiStepEquiv (coneFun g) (coneIdx s) hk').injective (Subtype.ext (by
    rw [linearPhiStepEquiv_apply, linearPhiStepEquiv_apply]; exact hcone_eq) :
      linearPhiStepEquiv (coneFun g) (coneIdx s) hk'
        ⟨affToConePairing p₁, affToConePairing_mem (Nat.le_of_lt hk) hp₁⟩ =
      linearPhiStepEquiv (coneFun g) (coneIdx s) hk'
        ⟨affToConePairing p₂, affToConePairing_mem (Nat.le_of_lt hk) hp₂⟩)
  exact affToConePairing_injective (congrArg Subtype.val hinj)

theorem affPhiStepInv_affPhiStep (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι) {k : ℕ}
    (hk : k < s.card) {p : Set ι × Set V} (hp : p ∈ AffPairingDomain g s k) :
    affPhiStepInv g s hk (affPhiStep g s hk p) = p := by
  have hp1 := affPhiStep_mem g s hk hp
  exact affPhiStep_injOn g s hk (affPhiStepInv_mem g s hk hp1) hp
    (affPhiStep_affPhiStepInv g s hk hp1)

/-- Single-step equivalence `\mathscr{B}_k \simeq \mathscr{B}_{k+1}` built from `affPhiStep`
and `affPhiStepInv`. -/
noncomputable def affPhiStepEquiv (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι) {k : ℕ}
    (hk : k < s.card) : AffPairingDomain g s k ≃ AffPairingDomain g s (k + 1) where
  toFun p := ⟨affPhiStep g s hk p.1, affPhiStep_mem g s hk p.2⟩
  invFun q := ⟨affPhiStepInv g s hk q.1, affPhiStepInv_mem g s hk q.2⟩
  left_inv p := Subtype.ext (affPhiStepInv_affPhiStep g s hk p.2)
  right_inv q := Subtype.ext (affPhiStep_affPhiStepInv g s hk q.2)

@[simp] theorem affPhiStepEquiv_apply (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι) {k : ℕ}
    (hk : k < s.card) (p : AffPairingDomain g s k) :
    (affPhiStepEquiv g s hk p).1 = affPhiStep g s hk p.1 := by rfl
@[simp] theorem affPhiStepEquiv_symm_apply (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι) {k : ℕ}
    (hk : k < s.card) (q : AffPairingDomain g s (k + 1)) :
    ((affPhiStepEquiv g s hk).symm q).1 = affPhiStepInv g s hk q.1 := by rfl

/-- Iterated prefix equivalence `\mathscr{B}_0 \simeq \mathscr{B}_k` (`k ≤ s.card`). -/
noncomputable def affPhiPrefixEquiv (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι) :
    ∀ k : ℕ, k ≤ s.card → (AffPairingDomain g s 0 ≃ AffPairingDomain g s k)
  | 0, _ => Equiv.refl _
  | k + 1, hk => (affPhiPrefixEquiv g s k (Nat.le_of_succ_le hk)).trans (affPhiStepEquiv g s hk)

@[simp] theorem affPhiPrefixEquiv_zero (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι)
    (h0 : 0 ≤ s.card) (p : AffPairingDomain g s 0) :
    affPhiPrefixEquiv g s 0 h0 p = p := by rfl
@[simp] theorem affPhiPrefixEquiv_succ (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι)
    {k : ℕ} (hk : k + 1 ≤ s.card) (p : AffPairingDomain g s 0) :
    affPhiPrefixEquiv g s (k + 1) hk p =
      affPhiStepEquiv g s hk (affPhiPrefixEquiv g s k (Nat.le_of_succ_le hk) p) := by rfl

theorem affToConePairing_affPhiPrefixEquiv (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι) :
    ∀ (k : ℕ) (hk : k ≤ s.card) (p : AffPairingDomain g s 0),
      affToConePairing (affPhiPrefixEquiv g s k hk p).1 =
        (linearPhiPrefixEquiv (coneFun g) (coneIdx s) k
          (hk.trans (by rw [card_coneIdx]; exact Nat.le_succ s.card))
          ⟨affToConePairing p.1, affToConePairing_mem (Nat.zero_le s.card) p.2⟩).1
  | 0, hk, p => by rw [affPhiPrefixEquiv_zero, linearPhiPrefixEquiv_zero]
  | k + 1, hk, p => by
    rw [affPhiPrefixEquiv_succ, linearPhiPrefixEquiv_succ, affPhiStepEquiv_apply,
      linearPhiStepEquiv_apply, affToConePairing_affPhiStep g s hk
        (affPhiPrefixEquiv g s k (Nat.le_of_succ_le hk) p).2,
      affToConePairing_affPhiPrefixEquiv g s k (Nat.le_of_succ_le hk) p]

end AffInverse

/-! ### 4. Direct Affine Bijection, `Theorem \ref{Regions}`, and `Theorem \ref{Region-NBC}` -/

section DirectBijectionAndMainTheorems
variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [LinearOrder ι]

/-- Canonical bijection `\mathscr{B}_0 \simeq \mathcal{R}(\mathcal{A})`. -/
noncomputable def affPairingZeroEquivRegion (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι)
    (hg : ∀ e ∈ s, (g e).1 ≠ 0) :
    AffPairingDomain g s 0 ≃ Region (affineArrFinset g s hg) :=
  let hs0 : (s : Set ι) \ orderPrefix s 0 = (s : Set ι) := by
    rw [orderPrefix_zero, Set.sdiff_empty]
  let e0 := (affContractRegionEquivOfT (g := g) (s := s) (B := ∅) hs0).trans
    (affContractRegionZeroEquivRegion g s hg)
  { toFun := fun p ↦ ⟨p.1.2, by
      have hp := p.2; rw [mem_affPairingDomain_iff] at hp
      have hB : p.1.1 = ∅ := subset_empty_iff.mp (orderPrefix_zero s ▸ hp.1)
      obtain ⟨R, hR⟩ := hp.2.2
      have hcoe : (e0 (affContractRegionEquivOfB hB R) : Set V) = p.1.2 := by
        rw [hR]; change (affContractRegionZeroEquivRegion g s hg _ : Set V) = _
        rw [coe_affContractRegionZeroEquivRegion, coe_affContractRegionEquivOfT,
          coe_affContractRegionEquivOfB]
      exact hcoe ▸ (e0 (affContractRegionEquivOfB hB R)).isRegion⟩
    invFun := fun R₀ ↦ ⟨(∅, (R₀ : Set V)), mem_affPairingDomain_iff.mpr
      ⟨by rw [orderPrefix_zero], isAffineNBC_empty g s hg,
        (affContractRegionEquivOfT hs0).symm ((affContractRegionZeroEquivRegion g s hg).symm R₀),
        by rw [coe_affContractRegionEquivOfT_symm, coe_affContractRegionZeroEquivRegion_symm]⟩⟩
    left_inv := fun ⟨⟨_, _⟩, hp⟩ ↦ Subtype.ext <| by
      rw [mem_affPairingDomain_iff, orderPrefix_zero, subset_empty_iff] at hp
      exact Prod.ext hp.1.symm rfl
    right_inv := fun _ ↦ SetLike.coe_injective rfl }

@[simp] theorem affPairingZeroEquivRegion_apply (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι)
    (hg : ∀ e ∈ s, (g e).1 ≠ 0) (p : AffPairingDomain g s 0) :
    (affPairingZeroEquivRegion g s hg p : Set V) = p.1.2 := by rfl

@[simp] theorem affPairingZeroEquivRegion_symm_apply (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι)
    (hg : ∀ e ∈ s, (g e).1 ≠ 0) (R₀ : Region (affineArrFinset g s hg)) :
    ((affPairingZeroEquivRegion g s hg).symm R₀).1 = (∅, (R₀ : Set V)) := by rfl

/-- Canonical bijection `\mathscr{B}_m \simeq \mathrm{NBC}(\mathcal{A})`. -/
noncomputable def affPairingCardEquivNBC (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι) :
    AffPairingDomain g s s.card ≃ {B : Set ι // IsAffineNBC g s B} :=
  let hsc : (s : Set ι) \ orderPrefix s s.card = ∅ := by rw [orderPrefix_card, Set.sdiff_self]
  { toFun := fun p ↦ ⟨p.1.1, (mem_affPairingDomain_iff.mp p.2).2.1⟩
    invFun := fun B ↦ ⟨(B.1, affInter g B.1), mem_affPairingDomain_iff.mpr
      ⟨(orderPrefix_card s).symm ▸ B.2.subset_ground, B.2,
        (affContractRegionEquivOfT (g := g) (s := s) (B := B.1) hsc).symm
          ((affContractRegionEmptyEquiv g s B.2.nonempty_affInter).symm ()),
        by rw [coe_affContractRegionEquivOfT_symm, coe_affContractRegionEmptyEquiv_symm]⟩⟩
    left_inv := fun ⟨⟨_, _⟩, hp⟩ ↦ Subtype.ext <| by
      obtain ⟨_, _, R, hΔ⟩ := mem_affPairingDomain_pair hp
      exact Prod.ext rfl (hΔ.trans (affContractRegion_empty_eq g s
        (affContractRegionEquivOfT hsc R))).symm
    right_inv := fun _ ↦ Subtype.ext rfl }

omit [FiniteDimensional ℝ V] in
@[simp] theorem affPairingCardEquivNBC_apply (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι)
    (p : AffPairingDomain g s s.card) : (affPairingCardEquivNBC g s p).1 = p.1.1 := by rfl

omit [FiniteDimensional ℝ V] in
@[simp] theorem affPairingCardEquivNBC_symm_apply (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι)
    (B : {B : Set ι // IsAffineNBC g s B}) :
    ((affPairingCardEquivNBC g s).symm B).1 = (B.1, affInter g B.1) := by rfl

/-- Explicit direct bijection `\mathcal{R}(\mathcal{A}) \simeq \mathrm{NBC}(\mathcal{A})`
constructed via `\phi := \phi_m \circ \dots \circ \phi_1`. -/
noncomputable def affRegionEquivNBC (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι)
    (hg : ∀ e ∈ s, (g e).1 ≠ 0) :
    Region (affineArrFinset g s hg) ≃ {B : Set ι // IsAffineNBC g s B} :=
  (affPairingZeroEquivRegion g s hg).symm.trans
    ((affPhiPrefixEquiv g s s.card le_rfl).trans (affPairingCardEquivNBC g s))

/-- The direct affine bijection `affRegionEquivNBC` agrees pointwise with the coning bijection
`affineRegionEquivNBCByConing`. -/
theorem affRegionEquivNBC_eq_byConing (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι)
    (hg : ∀ e ∈ s, (g e).1 ≠ 0) :
    affRegionEquivNBC g s hg = affineRegionEquivNBCByConing g s hg := by
  ext1 R; apply Subtype.ext
  let f_c := coneFun g; let s_c := coneIdx s; let hf_c := coneFun_ne_zero g s hg
  let R_c := (affineRegionEquivConeRegion g s hg R).1
  let p₀ := (affPairingZeroEquivRegion g s hg).symm R
  let q₀ := (linearPairingZeroEquivRegion f_c s_c hf_c).symm R_c
  have hpq₀ : ⟨affToConePairing p₀.1, affToConePairing_mem (Nat.zero_le s.card) p₀.2⟩ = q₀ :=
    Subtype.ext (by
      change affToConePairing p₀.1 = q₀.1
      rw [affPairingZeroEquivRegion_symm_apply, affToConePairing_apply, Set.image_empty,
        linearPairingZeroEquivRegion_symm_apply, coe_affineRegionEquivConeRegion])
  have hcomm := affToConePairing_affPhiPrefixEquiv g s s.card le_rfl p₀
  rw [hpq₀] at hcomm
  have htop := (cone_prefix_card_succ_eq g s hg R_c).1 (affineRegionEquivConeRegion g s hg R).2
  rw [affineRegionEquivNBCByConing_apply, linearRegionEquivNBC_eq_prefix, htop, ← hcomm,
    affToConePairing_fst]
  have hL : (affRegionEquivNBC g s hg R : Set ι) =
      (affPhiPrefixEquiv g s s.card le_rfl p₀).1.1 := rfl
  rw [hL]; ext e; simp [WithTop.coe_ne_top]

section FintypeInstances
/-- Scoped `Fintype` instance on `{B : Set ι // IsAffineNBC g s B}`. -/
noncomputable scoped instance instFintypeAffineNBC (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι) :
    Fintype {B : Set ι // IsAffineNBC g s B} := by
  classical
  let e0 : {B : Set ι // B ⊆ (s : Set ι)} ≃ s.powerset :=
    { toFun := fun B ↦ ⟨s.filter (· ∈ B.1), Finset.mem_powerset.mpr (Finset.filter_subset _ s)⟩
      invFun := fun T ↦
        ⟨(T : Set ι), fun _ hx ↦ Finset.mem_coe.mpr (Finset.mem_powerset.mp T.2 hx)⟩
      left_inv := fun B ↦ Subtype.ext <| by ext x; simpa using fun hx ↦ B.2 hx
      right_inv := fun T ↦ Subtype.ext <| by
        ext x; simpa using fun hx ↦ Finset.mem_powerset.mp T.2 hx }
  let e1 : {B : Set ι // IsAffineNBC g s B} ≃
      {B : {B : Set ι // B ⊆ (s : Set ι)} // IsAffineNBC g s B.1} :=
    { toFun := fun B ↦ ⟨⟨B.1, B.2.subset_ground⟩, B.2⟩
      invFun := fun B ↦ ⟨B.1.1, B.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext rfl }
  have : Fintype {B : Set ι // B ⊆ (s : Set ι)} := Fintype.ofEquiv _ e0.symm
  exact Fintype.ofEquiv _ e1.symm

/-- Scoped `Fintype` instance on `{B : Set ι // B ⊆ orderPrefix s k ∧ IsAffineNBC g s B}`. -/
noncomputable scoped instance instFintypeAffineNBCPrefix (g : ι → Module.Dual ℝ V × ℝ)
    (s : Finset ι) (k : ℕ) :
    Fintype {B : Set ι // B ⊆ orderPrefix s k ∧ IsAffineNBC g s B} := by
  classical
  exact Fintype.ofEquiv {B : {B : Set ι // IsAffineNBC g s B} // B.1 ⊆ orderPrefix s k}
    { toFun := fun B ↦ ⟨B.1.1, B.2, B.1.2⟩, invFun := fun B ↦ ⟨⟨B.1, B.2.2⟩, B.2.1⟩
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext rfl }

/-- Sigma decomposition of `\mathscr{B}_k` over NBC prefixes `B ⊆ orderPrefix s k`. -/
noncomputable def affPairingDomainEquivSigma (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι)
    (k : ℕ) :
    AffPairingDomain g s k ≃
      Σ B : {B : Set ι // B ⊆ orderPrefix s k ∧ IsAffineNBC g s B},
        AffContractRegion g s ((s : Set ι) \ orderPrefix s k) B.1 where
  toFun p := ⟨⟨p.1.1, (mem_affPairingDomain_iff.mp p.2).1,
    (mem_affPairingDomain_iff.mp p.2).2.1⟩, (mem_affPairingDomain_iff.mp p.2).2.2.choose⟩
  invFun x := ⟨(x.1.1, (x.2 : Set V)), mem_affPairingDomain_iff.mpr ⟨x.1.2.1, x.1.2.2, x.2, rfl⟩⟩
  left_inv p := Subtype.ext <| Prod.ext rfl (mem_affPairingDomain_iff.mp p.2).2.2.choose_spec.symm
  right_inv x := Sigma.ext rfl (heq_of_eq (SetLike.coe_injective
    (mem_affPairingDomain_iff.mp (mem_affPairingDomain_iff.mpr
      ⟨x.1.2.1, x.1.2.2, x.2, rfl⟩)).2.2.choose_spec.symm))

end FintypeInstances

/-- **Theorem (`\ref{Regions}`, Fu–Wang–Yang 2024, Theorem 4.2, indexed form)**:
for `k ≤ s.card`, `|\mathcal{R}(\mathcal{A})|` equals the sum over affine NBC subsets
`B ⊆ A_k` of `|\mathcal{R}(\mathcal{A}_k^c / \mathcal{B})|`. -/
theorem card_affineRegion_eq_sum_affContractRegion (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι)
    (hg : ∀ e ∈ s, (g e).1 ≠ 0) {k : ℕ} (hk : k ≤ s.card) :
    Nat.card (Region (affineArrFinset g s hg)) =
      ∑ B : {B : Set ι // B ⊆ orderPrefix s k ∧ IsAffineNBC g s B},
        Nat.card (AffContractRegion g s ((s : Set ι) \ orderPrefix s k) B.1) := by
  have heq : Region (affineArrFinset g s hg) ≃
      Σ B : {B : Set ι // B ⊆ orderPrefix s k ∧ IsAffineNBC g s B},
        AffContractRegion g s ((s : Set ι) \ orderPrefix s k) B.1 :=
    (affPairingZeroEquivRegion g s hg).symm.trans
      ((affPhiPrefixEquiv g s k hk).trans (affPairingDomainEquivSigma g s k))
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun B _ ↦ (Nat.card_eq_fintype_card).symm

/-- `Fintype.card` variant of `Theorem \ref{Regions}` (indexed form). -/
theorem fintypeCard_affineRegion_eq_sum_affContractRegion (g : ι → Module.Dual ℝ V × ℝ)
    (s : Finset ι) (hg : ∀ e ∈ s, (g e).1 ≠ 0) {k : ℕ} (hk : k ≤ s.card) :
    Fintype.card (Region (affineArrFinset g s hg)) =
      ∑ B : {B : Set ι // B ⊆ orderPrefix s k ∧ IsAffineNBC g s B},
        Fintype.card (AffContractRegion g s ((s : Set ι) \ orderPrefix s k) B.1) := by
  simpa only [← Nat.card_eq_fintype_card] using
    card_affineRegion_eq_sum_affContractRegion g s hg hk

/-- `regionCount` variant of `Theorem \ref{Regions}` (indexed form). -/
theorem regionCount_affineArrFinset_eq_sum_affContractRegion (g : ι → Module.Dual ℝ V × ℝ)
    (s : Finset ι) (hg : ∀ e ∈ s, (g e).1 ≠ 0) {k : ℕ} (hk : k ≤ s.card) :
    regionCount (affineArrFinset g s hg) =
      ∑ B : {B : Set ι // B ⊆ orderPrefix s k ∧ IsAffineNBC g s B},
        Nat.card (AffContractRegion g s ((s : Set ι) \ orderPrefix s k) B.1) := by
  rw [regionCount_def]; exact card_affineRegion_eq_sum_affContractRegion g s hg hk

/-- **Theorem (`\ref{Region-NBC}`, Zaslavsky 1975 / Orlik–Terao 1992, indexed form)**:
`|\mathcal{R}(\mathcal{A})| = |\mathrm{NBC}(\mathcal{A})|` for an indexed real affine
arrangement `(g, s)`. -/
theorem card_affineRegion_eq_card_affineNBC (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι)
    (hg : ∀ e ∈ s, (g e).1 ≠ 0) :
    Nat.card (Region (affineArrFinset g s hg)) = Nat.card {B : Set ι // IsAffineNBC g s B} :=
  Nat.card_congr (affRegionEquivNBC g s hg)

/-- `Fintype.card` variant of `Theorem \ref{Region-NBC}` (indexed form). -/
theorem fintypeCard_affineRegion_eq_fintypeCard_affineNBC (g : ι → Module.Dual ℝ V × ℝ)
    (s : Finset ι) (hg : ∀ e ∈ s, (g e).1 ≠ 0) :
    Fintype.card (Region (affineArrFinset g s hg)) =
      Fintype.card {B : Set ι // IsAffineNBC g s B} := by
  simpa only [← Nat.card_eq_fintype_card] using card_affineRegion_eq_card_affineNBC g s hg

/-- `regionCount` / `Set.ncard` variant of `Theorem \ref{Region-NBC}` (indexed form). -/
theorem regionCount_affineArrFinset_eq_ncard_affineNBC (g : ι → Module.Dual ℝ V × ℝ)
    (s : Finset ι) (hg : ∀ e ∈ s, (g e).1 ≠ 0) :
    regionCount (affineArrFinset g s hg) = (affineNBCSubsets g s).ncard := by
  have heq : ↥(affineNBCSubsets g s) ≃ {B : Set ι // IsAffineNBC g s B} :=
    Equiv.subtypeEquivRight fun _ ↦ mem_affineNBCSubsets_iff
  rw [regionCount_def, ← Nat.card_coe_set_eq, Nat.card_congr heq]
  exact card_affineRegion_eq_card_affineNBC g s hg

section SetArrangementForms

omit [FiniteDimensional ℝ V] in
theorem affineArrFinset_toDualPair (A : Finset (AffineHyperplane ℝ V)) :
    affineArrFinset (fun H : AffineHyperplane ℝ V ↦ H.toDualPair) A
      (fun H _ ↦ H.toDualPair_fst_ne_zero) = A := by
  ext H'; rw [mem_affineArrFinset_iff]; constructor
  · rintro ⟨H, hHA, hEq⟩; rwa [← hEq, AffineHyperplane.mkOfDual_toDualPair]
  · intro hH'; exact ⟨H', hH', AffineHyperplane.mkOfDual_toDualPair H'⟩

omit [FiniteDimensional ℝ V] in
theorem affHyperplane_toDualPair (H : AffineHyperplane ℝ V) :
    affHyperplane (fun K : AffineHyperplane ℝ V ↦ K.toDualPair) H = (H : Set V) := by
  ext x; rw [mem_affHyperplane_iff, ← AffineHyperplane.mem_mkOfDual_iff H.toDualPair_fst_ne_zero,
    AffineHyperplane.mkOfDual_toDualPair]; rfl

omit [FiniteDimensional ℝ V] in
theorem affInter_toDualPair (B : Set (AffineHyperplane ℝ V)) :
    affInter (fun H : AffineHyperplane ℝ V ↦ H.toDualPair) B = ⋂ H ∈ B, (H : Set V) := by
  ext x; simp only [mem_affInter_iff, mem_iInter, SetLike.mem_coe]
  exact forall₂_congr fun H _ ↦ by rw [← mem_affHyperplane_iff, affHyperplane_toDualPair]; rfl

omit [FiniteDimensional ℝ V] in
theorem affContractComplement_toDualPair (A : Finset (AffineHyperplane ℝ V))
    (T B : Set (AffineHyperplane ℝ V)) :
    affContractComplement (fun H : AffineHyperplane ℝ V ↦ H.toDualPair) A T B =
      {x ∈ ⋂ H ∈ B, (H : Set V) | ∀ H ∈ A, H ∈ T →
        ¬ (⋂ H' ∈ B, (H' : Set V)) ⊆ (H : Set V) → x ∉ (H : Set V)} := by
  ext x; simp [affInter_toDualPair, affHyperplane_toDualPair]

/-- Bijection `Region A ≃ {B // IsAffineNBC ... A B}` for `A : Finset (AffineHyperplane ℝ V)`
given a total order `ord` on hyperplanes. -/
noncomputable def setAffineRegionEquivNBC (ord : LinearOrder (AffineHyperplane ℝ V))
    (A : Finset (AffineHyperplane ℝ V)) :
    Region A ≃ {B : Set (AffineHyperplane ℝ V) //
      @IsAffineNBC _ _ _ _ ord (fun H : AffineHyperplane ℝ V ↦ H.toDualPair) A B} :=
  let _ := ord; (regionEquivOfEq (affineArrFinset_toDualPair A).symm).trans
    (affRegionEquivNBC (fun H : AffineHyperplane ℝ V ↦ H.toDualPair) A
      (fun H _ ↦ H.toDualPair_fst_ne_zero))

theorem setAffineRegionEquivNBC_eq_byConing (ord : LinearOrder (AffineHyperplane ℝ V))
    (A : Finset (AffineHyperplane ℝ V)) (R : Region A) :
    setAffineRegionEquivNBC ord A R =
      @affineRegionEquivNBCByConing _ _ _ _ _ ord (fun H : AffineHyperplane ℝ V ↦ H.toDualPair) A
        (fun H _ ↦ H.toDualPair_fst_ne_zero) ⟨R.1, (affineArrFinset_toDualPair A).symm ▸ R.2⟩ := by
  let _ := ord
  change affRegionEquivNBC _ A _ ⟨R.1, _⟩ = affineRegionEquivNBCByConing _ A _ ⟨R.1, _⟩
  rw [affRegionEquivNBC_eq_byConing]

/-- **Theorem (`\ref{Regions}`, Fu–Wang–Yang 2024, Theorem 4.2, `Finset` form)**:
for `A : Finset (AffineHyperplane ℝ V)` and `k ≤ A.card`, `|\mathcal{R}(\mathcal{A})|` equals
the sum over `B ⊆ A_k` in `\mathrm{NBC}(\mathcal{A})` of `|\mathcal{R}(A_k^c / B)|`. -/
theorem card_region_eq_sum_affContractRegion (ord : LinearOrder (AffineHyperplane ℝ V))
    (A : Finset (AffineHyperplane ℝ V)) {k : ℕ} (hk : k ≤ A.card) :
    Nat.card (Region A) = ∑ B : {B : Set (AffineHyperplane ℝ V) // B ⊆ @orderPrefix _ ord A k ∧
        @IsAffineNBC _ _ _ _ ord (fun H : AffineHyperplane ℝ V ↦ H.toDualPair) A B},
      Nat.card (AffContractRegion (fun H : AffineHyperplane ℝ V ↦ H.toDualPair) A
        ((A : Set (AffineHyperplane ℝ V)) \ @orderPrefix _ ord A k) B.1) := by
  let _ := ord; rw [Nat.card_congr (regionEquivOfEq (affineArrFinset_toDualPair A).symm)]
  exact card_affineRegion_eq_sum_affContractRegion
    (fun H : AffineHyperplane ℝ V ↦ H.toDualPair) A (fun H _ ↦ H.toDualPair_fst_ne_zero) hk

/-- `Fintype.card` variant of `Theorem \ref{Regions}` for `Finset (AffineHyperplane ℝ V)`. -/
theorem fintypeCard_region_eq_sum_affContractRegion (ord : LinearOrder (AffineHyperplane ℝ V))
    (A : Finset (AffineHyperplane ℝ V)) {k : ℕ} (hk : k ≤ A.card) :
    Fintype.card (Region A) = ∑ B : {B : Set (AffineHyperplane ℝ V) // B ⊆ @orderPrefix _ ord A k ∧
        @IsAffineNBC _ _ _ _ ord (fun H : AffineHyperplane ℝ V ↦ H.toDualPair) A B},
      Fintype.card (AffContractRegion (fun H : AffineHyperplane ℝ V ↦ H.toDualPair) A
        ((A : Set (AffineHyperplane ℝ V)) \ @orderPrefix _ ord A k) B.1) := by
  let _ := ord
  simpa only [← Nat.card_eq_fintype_card] using card_region_eq_sum_affContractRegion ord A hk

/-- `regionCount` variant of `Theorem \ref{Regions}` for `Finset (AffineHyperplane ℝ V)`. -/
theorem regionCount_eq_sum_affContractRegion (ord : LinearOrder (AffineHyperplane ℝ V))
    (A : Finset (AffineHyperplane ℝ V)) {k : ℕ} (hk : k ≤ A.card) :
    regionCount A = ∑ B : {B : Set (AffineHyperplane ℝ V) // B ⊆ @orderPrefix _ ord A k ∧
        @IsAffineNBC _ _ _ _ ord (fun H : AffineHyperplane ℝ V ↦ H.toDualPair) A B},
      Nat.card (AffContractRegion (fun H : AffineHyperplane ℝ V ↦ H.toDualPair) A
        ((A : Set (AffineHyperplane ℝ V)) \ @orderPrefix _ ord A k) B.1) := by
  rw [regionCount_def]; exact card_region_eq_sum_affContractRegion ord A hk

/-- **Theorem (`\ref{Region-NBC}`, Zaslavsky 1975 / Orlik–Terao 1992, `Finset` form)**:
for any finite real hyperplane arrangement `A : Finset (AffineHyperplane ℝ V)`,
`|\mathcal{R}(A)| = |\mathrm{NBC}(A)|`. -/
theorem card_region_eq_card_affineNBC (ord : LinearOrder (AffineHyperplane ℝ V))
    (A : Finset (AffineHyperplane ℝ V)) :
    Nat.card (Region A) = Nat.card {B : Set (AffineHyperplane ℝ V) //
      @IsAffineNBC _ _ _ _ ord (fun H : AffineHyperplane ℝ V ↦ H.toDualPair) A B} :=
  Nat.card_congr (setAffineRegionEquivNBC ord A)

/-- `Fintype.card` variant of `Theorem \ref{Region-NBC}` for `Finset (AffineHyperplane ℝ V)`. -/
theorem fintypeCard_region_eq_fintypeCard_affineNBC (ord : LinearOrder (AffineHyperplane ℝ V))
    (A : Finset (AffineHyperplane ℝ V)) :
    Fintype.card (Region A) = Fintype.card {B : Set (AffineHyperplane ℝ V) //
      @IsAffineNBC _ _ _ _ ord (fun H : AffineHyperplane ℝ V ↦ H.toDualPair) A B} := by
  let _ := ord; simpa only [← Nat.card_eq_fintype_card] using card_region_eq_card_affineNBC ord A

/-- `regionCount` / `Set.ncard` variant of `Theorem \ref{Region-NBC}`. -/
theorem regionCount_eq_ncard_affineNBC (ord : LinearOrder (AffineHyperplane ℝ V))
    (A : Finset (AffineHyperplane ℝ V)) :
    regionCount A = (@affineNBCSubsets _ _ _ _ ord
      (fun H : AffineHyperplane ℝ V ↦ H.toDualPair) A).ncard := by
  let _ := ord; rw [regionCount_def, ← Nat.card_coe_set_eq,
    Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ mem_affineNBCSubsets_iff)]
  exact card_region_eq_card_affineNBC ord A

end SetArrangementForms

end DirectBijectionAndMainTheorems

end Papers.arxiv_2408_03719
