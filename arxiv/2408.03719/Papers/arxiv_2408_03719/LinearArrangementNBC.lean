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

public import Papers.arxiv_2408_03719.LinearArrangementBasics
public import Papers.arxiv_2408_03719.OrientedMatroidNBC

/-!
# Bijection Between Regions and NBC Subsets for Real Linear Arrangements

Formalizes Sections 3.1–3.2 of Fu–Peng–Wang–Yang (`arXiv:2408.03719`), building on
`LinearArrangementBasics` and `OrientedMatroidNBC`:
- Contracted region-to-acyclic equivalence `minorRegionEquivAcyclic` and natural map
  `tauEquiv` (`\tau_k : \mathscr{B}_k \simeq \mathscr{N}_k`).
- Linear pairings `LinearPairingDomain` ($\mathscr{B}_k$) and step map
  `linearPhiStep` ($\phi_k$).
- Commutative square `tauMap_linearPhiStep` ($\tau_k \circ \phi_k = \psi_k \circ \tau_{k-1}$
  across all 3 cases), step equivalence `linearPhiStepEquiv`, iterated equivalence
  `linearPhiPrefixEquiv`, and `Theorem \ref{Region-NBC}` for linear arrangements
  (`linearRegionEquivNBC`, `card_linearRegion_eq_card_nbcSubsets`).
-/

public section

namespace Papers.arxiv_2408_03719

open Set HyperplaneArrangement

/-! ### 3. Linear Pairings, Step Map `linearPhiStep`, Natural Map `tauMap`, and `Region-NBC` -/

section LinearPairingDefs

variable {V ι : Type*} [AddCommGroup V] [Module ℝ V] [LinearOrder ι]

/-- The natural identification `\tau_k : \mathscr{B}_k \to \mathscr{N}_k`. -/
def tauMap (f : ι → Module.Dual ℝ V) (s : Finset ι) (k : ℕ) (p : Set ι × Set V) :
    Set ι × Set ι :=
  (p.1, {e ∈ (s : Set ι) \ orderPrefix s k | p.2 ⊆ linHalfspaceNeg f e})
lemma tauMap_def (f : ι → Module.Dual ℝ V) (s : Finset ι) (k : ℕ) (p : Set ι × Set V) :
    tauMap f s k p =
      (p.1, {e ∈ (s : Set ι) \ orderPrefix s k | p.2 ⊆ linHalfspaceNeg f e}) := by rfl
@[simp] theorem tauMap_apply (f : ι → Module.Dual ℝ V) (s : Finset ι) (k : ℕ)
    (B : Set ι) (Δ : Set V) :
    tauMap f s k (B, Δ) =
      (B, {e ∈ (s : Set ι) \ orderPrefix s k | Δ ⊆ linHalfspaceNeg f e}) := by rfl
@[simp] theorem tauMap_fst (f : ι → Module.Dual ℝ V) (s : Finset ι) (k : ℕ) (p : Set ι × Set V) :
    (tauMap f s k p).1 = p.1 := by rfl
@[simp] theorem tauMap_snd (f : ι → Module.Dual ℝ V) (s : Finset ι) (k : ℕ) (p : Set ι × Set V) :
    (tauMap f s k p).2 = {e ∈ (s : Set ι) \ orderPrefix s k | p.2 ⊆ linHalfspaceNeg f e} := by rfl

end LinearPairingDefs

section LinearPairingNoFiniteDim

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [LinearOrder ι]

private noncomputable def regionEquivOfEq {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A₁ A₂ : Finset (AffineHyperplane ℝ W)} (h : A₁ = A₂) : Region A₁ ≃ Region A₂ where
  toFun R := ⟨R.1, h ▸ R.2⟩
  invFun R := ⟨R.1, h.symm ▸ R.2⟩
  left_inv _ := SetLike.coe_injective rfl
  right_inv _ := SetLike.coe_injective rfl

/-- The pairing domain `\mathscr{B}_k` of linear NBC prefixes and contracted regions. -/
def LinearPairingDomain (f : ι → Module.Dual ℝ V) (s : Finset ι) (k : ℕ) : Set (Set ι × Set V) :=
  {p | p.1 ⊆ orderPrefix s k ∧ IsNBCMax (Matroid.vectorMatroid ℝ f (s : Set ι)) p.1 ∧
    ∃ R : Region (contractArrFinset f s ((s : Set ι) \ orderPrefix s k) p.1),
      p.2 = Subtype.val '' (R : Set ↥(subspaceOf f p.1))}
lemma linearPairingDomain_def (f : ι → Module.Dual ℝ V) (s : Finset ι) (k : ℕ) :
    LinearPairingDomain f s k =
      {p | p.1 ⊆ orderPrefix s k ∧ IsNBCMax (Matroid.vectorMatroid ℝ f (s : Set ι)) p.1 ∧
        ∃ R : Region (contractArrFinset f s ((s : Set ι) \ orderPrefix s k) p.1),
          p.2 = Subtype.val '' (R : Set ↥(subspaceOf f p.1))} := by rfl
@[simp] theorem mem_linearPairingDomain_iff {f : ι → Module.Dual ℝ V} {s : Finset ι} {k : ℕ}
    {p : Set ι × Set V} :
    p ∈ LinearPairingDomain f s k ↔
      p.1 ⊆ orderPrefix s k ∧ IsNBCMax (Matroid.vectorMatroid ℝ f (s : Set ι)) p.1 ∧
      ∃ R : Region (contractArrFinset f s ((s : Set ι) \ orderPrefix s k) p.1),
        p.2 = Subtype.val '' (R : Set ↥(subspaceOf f p.1)) := by rfl

/-- The unique region `\Delta'_k` of `A_k^c / B` containing `Δ`. -/
noncomputable def uniqueNextRegion (f : ι → Module.Dual ℝ V) (s : Finset ι) {k : ℕ}
    (_hk : k < s.card) (B : Set ι) (Δ : Set V) : Set V := by
  classical
  exact if h : ∃ R' : Region (contractArrFinset f s ((s : Set ι) \ orderPrefix s (k + 1)) B),
      Δ ⊆ Subtype.val '' (R' : Set ↥(subspaceOf f B)) then
    Subtype.val '' ((Classical.choose h : _) : Set ↥(subspaceOf f B)) else Δ
lemma uniqueNextRegion_def (f : ι → Module.Dual ℝ V) (s : Finset ι) {k : ℕ}
    (hk : k < s.card) (B : Set ι) (Δ : Set V) :
    uniqueNextRegion f s hk B Δ = by
      classical
      exact if h : ∃ R' : Region (contractArrFinset f s ((s : Set ι) \ orderPrefix s (k + 1)) B),
          Δ ⊆ Subtype.val '' (R' : Set ↥(subspaceOf f B)) then
        Subtype.val '' ((Classical.choose h : _) : Set ↥(subspaceOf f B)) else Δ := by rfl

private lemma uniqueNextRegion_eq_of_region {f : ι → Module.Dual ℝ V} {s : Finset ι} {k : ℕ}
    (hk : k < s.card) {B : Set ι} {Δ : Set V} (hΔ_ne : Δ.Nonempty)
    {R' : Region (contractArrFinset f s ((s : Set ι) \ orderPrefix s (k + 1)) B)}
    (hsub : Δ ⊆ Subtype.val '' (R' : Set ↥(subspaceOf f B))) :
    uniqueNextRegion f s hk B Δ = Subtype.val '' (R' : Set ↥(subspaceOf f B)) := by
  classical
  rw [uniqueNextRegion_def]; split_ifs with h
  · obtain ⟨x, hxΔ⟩ := hΔ_ne
    obtain ⟨y₁, hy₁, hy₁_eq⟩ := (Classical.choose_spec h) hxΔ
    obtain ⟨y₂, hy₂, hy₂_eq⟩ := hsub hxΔ
    have hy_eq : y₁ = y₂ := Subtype.ext (hy₁_eq.trans hy₂_eq.symm); subst hy_eq
    rw [show Classical.choose h = R' from by_contra fun hne ↦
      Set.disjoint_left.mp (Region.disjoint_of_ne hne) hy₁ hy₂]
  · exact (h ⟨R', hsub⟩).elim

private lemma existsUnique_nextRegion_of_mem {f : ι → Module.Dual ℝ V} {s : Finset ι} {k : ℕ}
    (_hk : k < s.card) {B : Set ι} {Δ : Set V}
    (R : Region (contractArrFinset f s ((s : Set ι) \ orderPrefix s k) B))
    (hΔ : Δ = Subtype.val '' (R : Set ↥(subspaceOf f B))) :
    ∃! R' : Region (contractArrFinset f s ((s : Set ι) \ orderPrefix s (k + 1)) B),
      Δ ⊆ Subtype.val '' (R' : Set ↥(subspaceOf f B)) := by
  have hsub_arr : contractArrFinset f s ((s : Set ι) \ orderPrefix s (k + 1)) B ⊆
      contractArrFinset f s ((s : Set ι) \ orderPrefix s k) B := fun H hH ↦ by
    rw [mem_contractArrFinset_iff] at hH ⊢; obtain ⟨e, hes, hek1, hne, rfl⟩ := hH
    exact ⟨e, hes, ⟨hes, fun hxk ↦ hek1.2 (orderPrefix_mono (Nat.le_succ k) hxk)⟩, hne, rfl⟩
  have hcomp_sub : setAffineComplement (contractArrFinset f s ((s : Set ι) \ orderPrefix s k) B) ⊆
      setAffineComplement (contractArrFinset f s ((s : Set ι) \ orderPrefix s (k + 1)) B) :=
    fun x hx ↦ by rw [mem_setAffineComplement_iff] at hx ⊢; exact fun H hH ↦ hx H (hsub_arr hH)
  obtain ⟨y₀, hy₀⟩ := R.nonempty; have hy₀_comp := hcomp_sub (R.subset_setAffineComplement hy₀)
  refine ⟨regionOfPoint hy₀_comp, hΔ ▸ Set.image_mono (by
    rw [coe_regionOfPoint]; exact R.isConnected.isPreconnected.subset_connectedComponentIn hy₀
      (R.subset_setAffineComplement.trans hcomp_sub)), fun R'' hR'' ↦ ?_⟩
  obtain ⟨y', hy', hy'_eq⟩ := hR'' (show (y₀ : V) ∈ Δ from hΔ ▸ ⟨y₀, hy₀, rfl⟩)
  have : y' = y₀ := Subtype.ext hy'_eq; subst this
  exact (eq_regionOfPoint_of_mem hy').trans
    (eq_regionOfPoint_of_mem (mem_regionOfPoint_self hy₀_comp)).symm

theorem existsUnique_nextRegion {f : ι → Module.Dual ℝ V} {s : Finset ι} {k : ℕ}
    (hk : k < s.card) {B : Set ι} {Δ : Set V} (hp : (B, Δ) ∈ LinearPairingDomain f s k) :
    (∃! R' : Region (contractArrFinset f s ((s : Set ι) \ orderPrefix s (k + 1)) B),
      Δ ⊆ Subtype.val '' (R' : Set ↥(subspaceOf f B))) ∧
    ∀ R' : Region (contractArrFinset f s ((s : Set ι) \ orderPrefix s (k + 1)) B),
      Δ ⊆ Subtype.val '' (R' : Set ↥(subspaceOf f B)) →
        uniqueNextRegion f s hk B Δ = Subtype.val '' (R' : Set ↥(subspaceOf f B)) := by
  rw [mem_linearPairingDomain_iff] at hp; dsimp only at hp; obtain ⟨_, _, R, hΔ⟩ := hp
  exact ⟨existsUnique_nextRegion_of_mem hk R hΔ, fun _ hsub ↦
    uniqueNextRegion_eq_of_region hk (hΔ ▸ R.nonempty.image _) hsub⟩

/-- The forward step map `\phi_k : \mathscr{B}_{k-1} \to \mathscr{B}_k` (`\eqref{phi_k}`). -/
noncomputable def linearPhiStep (f : ι → Module.Dual ℝ V) (s : Finset ι) {k : ℕ}
    (hk : k < s.card) (p : Set ι × Set V) : Set ι × Set V := by
  classical
  exact if p.2 ⊆ linHalfspacePos f (orderElem s hk) then
    if p.2 = uniqueNextRegion f s hk p.1 p.2 then p
    else (insert (orderElem s hk) p.1,
      uniqueNextRegion f s hk p.1 p.2 ∩ linHyperplane f (orderElem s hk))
  else (p.1, uniqueNextRegion f s hk p.1 p.2)
lemma linearPhiStep_def (f : ι → Module.Dual ℝ V) (s : Finset ι) {k : ℕ}
    (hk : k < s.card) (p : Set ι × Set V) :
    linearPhiStep f s hk p = by
      classical
      exact if p.2 ⊆ linHalfspacePos f (orderElem s hk) then
        if p.2 = uniqueNextRegion f s hk p.1 p.2 then p
        else (insert (orderElem s hk) p.1,
          uniqueNextRegion f s hk p.1 p.2 ∩ linHyperplane f (orderElem s hk))
      else (p.1, uniqueNextRegion f s hk p.1 p.2) := by rfl

theorem linearPhiStep_of_pos_of_ne (f : ι → Module.Dual ℝ V) (s : Finset ι) {k : ℕ}
    (hk : k < s.card) (B : Set ι) (Δ : Set V)
    (hpos : Δ ⊆ linHalfspacePos f (orderElem s hk)) (hne : Δ ≠ uniqueNextRegion f s hk B Δ) :
    linearPhiStep f s hk (B, Δ) =
      (insert (orderElem s hk) B,
        uniqueNextRegion f s hk B Δ ∩ linHyperplane f (orderElem s hk)) := by
  classical
  rw [linearPhiStep_def]; dsimp only
  rw [ite_eq_left_iff.mpr fun h ↦ (h hpos).elim, ite_eq_right_iff.mpr fun h ↦ (hne h).elim]

theorem linearPhiStep_of_pos_of_eq (f : ι → Module.Dual ℝ V) (s : Finset ι) {k : ℕ}
    (hk : k < s.card) (B : Set ι) (Δ : Set V)
    (hpos : Δ ⊆ linHalfspacePos f (orderElem s hk)) (heq : Δ = uniqueNextRegion f s hk B Δ) :
    linearPhiStep f s hk (B, Δ) = (B, Δ) := by
  classical
  rw [linearPhiStep_def]; dsimp only
  rw [ite_eq_left_iff.mpr fun h ↦ (h hpos).elim, ite_eq_left_iff.mpr fun h ↦ (h heq).elim]

theorem linearPhiStep_of_neg (f : ι → Module.Dual ℝ V) (s : Finset ι) {k : ℕ}
    (hk : k < s.card) (B : Set ι) (Δ : Set V) (hΔ_ne : Δ.Nonempty)
    (hneg : Δ ⊆ linHalfspaceNeg f (orderElem s hk)) :
    linearPhiStep f s hk (B, Δ) = (B, uniqueNextRegion f s hk B Δ) := by
  classical
  have hnot : ¬ Δ ⊆ linHalfspacePos f (orderElem s hk) := fun hpos ↦
    let ⟨_, hx⟩ := hΔ_ne
    lt_asymm (mem_linHalfspacePos_iff.mp (hpos hx)) (mem_linHalfspaceNeg_iff.mp (hneg hx))
  rw [linearPhiStep_def]; dsimp only; rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim]

end LinearPairingNoFiniteDim

section LinearPairingsAndCommutativeSquare

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [LinearOrder ι]

private lemma lt_of_mem_orderPrefix_of_mem_sdiff {s : Finset ι} {k : ℕ} {x y : ι}
    (hx : x ∈ orderPrefix s k) (hy : y ∈ (s : Set ι) \ orderPrefix s k) : x < y := by
  rw [orderPrefix_def] at hx hy; obtain ⟨i, _, rfl⟩ := hx
  obtain ⟨j, rfl⟩ : y ∈ Set.range (s.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]; exact hy.1
  have hnot : ¬ j.1 < k := fun h ↦ hy.2 ⟨j, h, rfl⟩
  exact (s.orderEmbOfFin rfl).strictMono (show i < j from by change i.1 < j.1; omega)

private noncomputable def sdiffPrefixFinset (s : Finset ι) (k : ℕ) : Finset ι := by
  classical exact s.filter (fun e ↦ e ∉ orderPrefix s k)
private lemma coe_sdiffPrefixFinset (s : Finset ι) (k : ℕ) :
    (sdiffPrefixFinset s k : Set ι) = (s : Set ι) \ orderPrefix s k := by
  classical ext e; simp [sdiffPrefixFinset]
private lemma mem_sdiffPrefixFinset_iff {s : Finset ι} {k : ℕ} {e : ι} :
    e ∈ sdiffPrefixFinset s k ↔ e ∈ (s : Set ι) \ orderPrefix s k := by
  rw [← Finset.mem_coe, coe_sdiffPrefixFinset]

private lemma sdiffPrefixFinset_union_eq (s : Finset ι) {k : ℕ} {B : Set ι}
    (hBk : B ⊆ orderPrefix s k) :
    (sdiffPrefixFinset s k : Set ι) = (s : Set ι) \ ((orderPrefix s k \ B) ∪ B) := by
  rw [coe_sdiffPrefixFinset]; ext x; simp only [mem_sdiff, mem_union]
  refine ⟨fun ⟨hx, hxk⟩ ↦ ⟨hx, fun h ↦ h.elim (fun h' ↦ hxk h'.1) (fun h' ↦ hxk (hBk h'))⟩,
    fun ⟨hx, hxu⟩ ↦ ⟨hx, fun hxk ↦ ?_⟩⟩
  by_cases hxB : x ∈ B; exacts [hxu (Or.inr hxB), hxu (Or.inl ⟨hxk, hxB⟩)]

private lemma contractArrFinset_sdiffPrefix_eq (f : ι → Module.Dual ℝ V) (s : Finset ι)
    {k : ℕ} {B : Set ι} (ht : ∀ e ∈ sdiffPrefixFinset s k, resFunctional f B e ≠ 0) :
    contractArrFinset f s ((s : Set ι) \ orderPrefix s k) B =
      linearArrFinset (resFunctional f B) (sdiffPrefixFinset s k) ht := by
  classical ext H; rw [mem_contractArrFinset_iff, mem_linearArrFinset_iff]; constructor
  · rintro ⟨e, _, hek, _, rfl⟩; exact ⟨e, mem_sdiffPrefixFinset_iff.mpr hek, rfl⟩
  · rintro ⟨e, het, rfl⟩; have hek := mem_sdiffPrefixFinset_iff.mp het
    exact ⟨e, hek.1, hek, ht e het, rfl⟩

private lemma mem_acyclic_minor_of_pairing (f : ι → Module.Dual ℝ V) (s : Finset ι) {k : ℕ}
    {B A : Set ι} (hBk : B ⊆ orderPrefix s k) (hAk : A ⊆ (s : Set ι) \ orderPrefix s k)
    (hacyc : IsAcyclic ((minorOrientation (linearArrOM f s) s k B).reorient A)) :
    A ∈ acyclicReorientations (minorOrientation (linearArrOM f s) s k B) := by
  rw [mem_acyclicReorientations_iff, Matroid.contract_ground, Matroid.delete_ground,
    linearArrOM_ground]
  exact ⟨fun x hx ↦ ⟨⟨(hAk hx).1, fun h ↦ (hAk hx).2 h.1⟩, fun hxB ↦ (hAk hx).2 (hBk hxB)⟩, hacyc⟩

private lemma mem_contractRegion_of_same_signs {f : ι → Module.Dual ℝ V} {s : Finset ι} {m : ℕ}
    {B : Set ι} (ht : ∀ e ∈ sdiffPrefixFinset s m, resFunctional f B e ≠ 0)
    (R : Region (contractArrFinset f s ((s : Set ι) \ orderPrefix s m) B))
    {y₁ y₂ : ↥(subspaceOf f B)} (hy₁ : y₁ ∈ R)
    (hy₂_comp : ∀ e ∈ sdiffPrefixFinset s m, resFunctional f B e y₂ ≠ 0)
    (hsgn : ∀ e ∈ sdiffPrefixFinset s m, resFunctional f B e y₁ < 0 ↔ resFunctional f B e y₂ < 0) :
    y₂ ∈ R :=
  mem_region_of_same_signs (regionEquivOfEq (contractArrFinset_sdiffPrefix_eq f s ht) R)
    hy₁ hy₂_comp hsgn

private lemma insert_contractArr_eq {f : ι → Module.Dual ℝ V} {s : Finset ι} {k : ℕ}
    (hk : k < s.card) {B : Set ι} [DecidableEq (AffineHyperplane ℝ ↥(subspaceOf f B))]
    (hne : resFunctional f B (orderElem s hk) ≠ 0) :
    contractArrFinset f s ((s : Set ι) \ orderPrefix s k) B =
      insert (AffineHyperplane.mkOfDual hne 0)
        (contractArrFinset f s ((s : Set ι) \ orderPrefix s (k + 1)) B) := by
  classical
  ext H; rw [Finset.mem_insert, mem_contractArrFinset_iff, mem_contractArrFinset_iff]; constructor
  · rintro ⟨e', hes, hek, hne', rfl⟩; by_cases hEq : e' = orderElem s hk
    · left; subst hEq; rfl
    · right; refine ⟨e', hes, ⟨hes, fun hxk1 ↦ ?_⟩, hne', rfl⟩
      rw [orderPrefix_succ hk, mem_insert_iff] at hxk1; exact hxk1.elim hEq hek.2
  · rintro (rfl | ⟨e', hes, hek1, hne', rfl⟩)
    · exact ⟨orderElem s hk, orderElem_mem hk,
        ⟨Finset.mem_coe.mpr (orderElem_mem hk), orderElem_notMem_orderPrefix hk⟩, hne, rfl⟩
    · exact ⟨e', hes, ⟨hes, fun hxk ↦ hek1.2 (orderPrefix_mono (Nat.le_succ k) hxk)⟩, hne', rfl⟩

private lemma mem_sdiff_orderPrefix_succ_iff {s : Finset ι} {k : ℕ} (hk : k < s.card) {e' : ι} :
    e' ∈ (s : Set ι) \ orderPrefix s (k + 1) ↔
      e' ∈ (s : Set ι) \ orderPrefix s k ∧ e' ≠ orderElem s hk := by
  simp only [mem_sdiff, orderPrefix_succ hk, mem_insert_iff, not_or]; tauto

omit [LinearOrder ι] in
private lemma isLoopless_vectorMatroid_of_ne_zero {f : ι → Module.Dual ℝ V} {s : Finset ι}
    (hf : ∀ e ∈ s, f e ≠ 0) : (Matroid.vectorMatroid ℝ f (s : Set ι)).Loopless := by
  rw [Matroid.loopless_iff_forall_not_isLoop]; intro e heE hloop
  rw [Matroid.vectorMatroid_ground] at heE; rw [← Matroid.singleton_isCircuit] at hloop
  refine hloop.not_indep ((Matroid.vectorMatroid_indep_iff_linearIndepOn).mpr
    ⟨singleton_subset_iff.mpr heE, linearIndepOn_iff'.mpr fun t g hts hsum x hxt ↦ ?_⟩)
  have hxe : x = e := hts hxt; subst hxe; by_contra hgx; apply hf x heE
  rw [Finset.sum_eq_single x (fun y hyt hyx ↦ absurd (hts hyt) hyx) fun hx ↦ absurd hxt hx] at hsum
  exact (smul_eq_zero.mp hsum).resolve_left hgx

private noncomputable def zeroTopAffineEquiv (f : ι → Module.Dual ℝ V) :
    ↥(subspaceOf f ∅) ≃ᵃ[ℝ] V :=
  ((LinearEquiv.ofEq _ _ (subspaceOf_empty f)).trans Submodule.topEquiv).toAffineEquiv

private lemma mapAffine_contractArr_zero (f : ι → Module.Dual ℝ V) (s : Finset ι)
    (hf : ∀ e ∈ s, f e ≠ 0) :
    mapAffine (zeroTopAffineEquiv f) (contractArrFinset f s ((s : Set ι) \ orderPrefix s 0) ∅) =
      linearArrFinset f s hf := by
  classical ext H
  simp only [mem_mapAffine_iff_exists, mem_contractArrFinset_iff, mem_linearArrFinset_iff]
  constructor
  · rintro ⟨_, ⟨e, hes, _, hne, rfl⟩, rfl⟩; refine ⟨e, hes, ?_⟩; ext x
    rw [AffineHyperplane.mem_mkOfDual_iff, AffineHyperplane.mem_map_iff,
      AffineHyperplane.mem_mkOfDual_iff, resFunctional_apply]; rfl
  · rintro ⟨e, hes, rfl⟩
    have hne : resFunctional f ∅ e ≠ 0 := fun h0 ↦ hf e hes <| LinearMap.ext fun x ↦
      (resFunctional_apply f ∅ e ⟨x, (subspaceOf_empty f).symm ▸ Submodule.mem_top⟩).symm.trans
        (DFunLike.congr_fun h0 ⟨x, (subspaceOf_empty f).symm ▸ Submodule.mem_top⟩)
    refine ⟨AffineHyperplane.mkOfDual hne 0,
      ⟨e, hes, ⟨hes, by simp [orderPrefix_zero]⟩, hne, rfl⟩, ?_⟩; ext x
    rw [AffineHyperplane.mem_map_iff, AffineHyperplane.mem_mkOfDual_iff,
      AffineHyperplane.mem_mkOfDual_iff, resFunctional_apply]; rfl

private lemma contractArrFinset_card_eq_empty (f : ι → Module.Dual ℝ V) (s : Finset ι)
    (B : Set ι) :
    contractArrFinset f s ((s : Set ι) \ orderPrefix s s.card) B = ∅ := by
  rw [orderPrefix_card, Set.sdiff_self, Finset.eq_empty_iff_forall_notMem]
  intro H hH; rw [mem_contractArrFinset_iff] at hH; exact hH.choose_spec.2.1

private lemma region_contractArr_card_eq_univ (f : ι → Module.Dual ℝ V) (s : Finset ι)
    (B : Set ι) (R : Region (contractArrFinset f s ((s : Set ι) \ orderPrefix s s.card) B)) :
    (R : Set ↥(subspaceOf f B)) = Set.univ := by
  obtain ⟨x, hx⟩ := R.nonempty
  rw [eq_regionOfPoint_of_mem hx, coe_regionOfPoint, contractArrFinset_card_eq_empty,
    setAffineComplement_empty]
  exact convex_univ.isPreconnected.connectedComponentIn (Set.mem_univ x)

private lemma isNBCMax_linearArrSM_iff (f : ι → Module.Dual ℝ V) (s : Finset ι) (B : Set ι) :
    IsNBCMax (linearArrSM f s).toMatroid B ↔
      IsNBCMax (Matroid.vectorMatroid ℝ f (s : Set ι)) B := by
  rw [linearArrSM_toMatroid_eq]

section FiniteDimPairings

variable [FiniteDimensional ℝ V]

theorem mem_linearPairingDomain_iff_isLinearNBC {f : ι → Module.Dual ℝ V} {s : Finset ι} {k : ℕ}
    {p : Set ι × Set V} :
    p ∈ LinearPairingDomain f s k ↔
      p.1 ⊆ orderPrefix s k ∧ IsLinearNBC f s p.1 ∧
      ∃ R : Region (contractArrFinset f s ((s : Set ι) \ orderPrefix s k) p.1),
        p.2 = Subtype.val '' (R : Set ↥(subspaceOf f p.1)) := by
  rw [mem_linearPairingDomain_iff, isLinearNBC_iff]

private lemma resFunctional_ne_zero_of_isNBCMax {f : ι → Module.Dual ℝ V} {s : Finset ι}
    {k : ℕ} {B : Set ι} (hBk : B ⊆ orderPrefix s k)
    (hNBC : IsNBCMax (Matroid.vectorMatroid ℝ f (s : Set ι)) B)
    {e : ι} (he : e ∈ (s : Set ι) \ orderPrefix s k) :
    resFunctional f B e ≠ 0 := by
  intro h0; rw [resFunctional_eq_zero_iff_mem_span] at h0; have hB_ind := hNBC.indep
  have hnot_indep : ¬ (Matroid.vectorMatroid ℝ f (s : Set ι)).Indep (insert e B) := fun hind ↦
    ((linearIndepOn_insert (fun h ↦ he.2 (hBk h))).mp
      ((Matroid.vectorMatroid_indep_iff_linearIndepOn).mp hind).2).2 h0
  have hdep : (Matroid.vectorMatroid ℝ f (s : Set ι)).Dep (insert e B) := ⟨hnot_indep, by
    rw [Matroid.vectorMatroid_ground]; exact insert_subset he.1 hB_ind.subset_ground⟩
  obtain ⟨C, hCB, hC⟩ := hdep.exists_isCircuit_subset
  have heC : e ∈ C := by_contra fun he_not ↦
    hC.not_indep (hB_ind.subset fun x hx ↦ (hCB hx).resolve_left fun hxe ↦ he_not (hxe ▸ hx))
  have hmax : IsGreatest C e := ⟨heC, fun x hxC ↦ (hCB hxC).elim le_of_eq fun hxB ↦
    (lt_of_mem_orderPrefix_of_mem_sdiff (hBk hxB) he).le⟩
  rw [isNBCMax_def] at hNBC
  exact hNBC.2 ((isBrokenCircuitMax_def _ _).mpr ⟨C, e, hC, hmax, rfl⟩)
    fun x ⟨hxC, hxe⟩ ↦ (hCB hxC).resolve_left hxe

private lemma minorOrientation_circuits_eq (f : ι → Module.Dual ℝ V) (s : Finset ι) {k : ℕ}
    {B : Set ι} (hBk : B ⊆ orderPrefix s k) :
    (minorOrientation (linearArrOM f s) s k B).circuits =
      (linearArrOM (resFunctional f B) (sdiffPrefixFinset s k)).circuits := by
  rw [minorOrientation_def]
  exact linearArr_minor_circuits_eq f s (sdiffPrefixFinset s k) disjoint_sdiff_left
    (hBk.trans (orderPrefix_subset s k)) (sdiffPrefixFinset_union_eq s hBk)

private lemma acyclicReorientations_minor_eq (f : ι → Module.Dual ℝ V) (s : Finset ι)
    {k : ℕ} {B : Set ι} (hBk : B ⊆ orderPrefix s k) :
    acyclicReorientations (minorOrientation (linearArrOM f s) s k B) =
      acyclicReorientations (linearArrOM (resFunctional f B) (sdiffPrefixFinset s k)) := by
  have hm_ground : (((linearArrSM f s).toMatroid.delete (orderPrefix s k \ B)).contract B).E =
      (linearArrSM (resFunctional f B) (sdiffPrefixFinset s k)).toMatroid.E := by
    rw [linearArr_minor_matroid_eq f s disjoint_sdiff_left (hBk.trans (orderPrefix_subset s k)),
      linearArrSM_toMatroid_eq, Matroid.vectorMatroid_ground, Matroid.vectorMatroid_ground,
      sdiffPrefixFinset_union_eq s hBk]
  ext A; simp only [mem_acyclicReorientations_iff, hm_ground, isAcyclic_def]
  refine and_congr_right fun _ ↦ ?_
  have hrc : ((minorOrientation (linearArrOM f s) s k B).reorient A).circuits =
      ((linearArrOM (resFunctional f B) (sdiffPrefixFinset s k)).reorient A).circuits := by
    ext C; simp only [Matroid.Orientation.mem_reorient_circuits_iff,
      minorOrientation_circuits_eq f s hBk]
  rw [hrc]

/-- Contracted region-to-acyclic equivalence on `↥(subspaceOf f B)` for an NBC prefix `B`. -/
noncomputable def minorRegionEquivAcyclic (f : ι → Module.Dual ℝ V) (s : Finset ι) {k : ℕ}
    {B : Set ι} (hBk : B ⊆ orderPrefix s k)
    (hNBC : IsNBCMax (Matroid.vectorMatroid ℝ f (s : Set ι)) B) :
    Region (contractArrFinset f s ((s : Set ι) \ orderPrefix s k) B) ≃
      acyclicReorientations (minorOrientation (linearArrOM f s) s k B) :=
  let ht : ∀ e ∈ sdiffPrefixFinset s k, resFunctional f B e ≠ 0 := fun _ he ↦
    resFunctional_ne_zero_of_isNBCMax hBk hNBC (mem_sdiffPrefixFinset_iff.mp he)
  (regionEquivOfEq (contractArrFinset_sdiffPrefix_eq f s ht)).trans
    ((regionEquivAcyclic (resFunctional f B) (sdiffPrefixFinset s k) ht).trans
      (Equiv.subtypeEquivRight fun _ ↦ by rw [acyclicReorientations_minor_eq f s hBk]))

@[simp] theorem minorRegionEquivAcyclic_apply (f : ι → Module.Dual ℝ V) (s : Finset ι) {k : ℕ}
    {B : Set ι} (hBk : B ⊆ orderPrefix s k)
    (hNBC : IsNBCMax (Matroid.vectorMatroid ℝ f (s : Set ι)) B)
    (R : Region (contractArrFinset f s ((s : Set ι) \ orderPrefix s k) B)) :
    (minorRegionEquivAcyclic f s hBk hNBC R : Set ι) =
      {e ∈ (s : Set ι) \ orderPrefix s k |
        Subtype.val '' (R : Set ↥(subspaceOf f B)) ⊆ linHalfspaceNeg f e} := by
  ext e; dsimp [minorRegionEquivAcyclic]
  rw [Equiv.subtypeEquivRight_apply, Subtype.coe_mk, regionEquivAcyclic_apply,
    mem_regionSignSubset_iff, ← Finset.mem_coe, coe_sdiffPrefixFinset]
  exact and_congr_right fun _ ↦
    ⟨fun h _ ⟨y, hyR, hyx⟩ ↦ hyx ▸ mem_linHalfspaceNeg_iff.mpr
        ((resFunctional_apply f B e y).symm ▸ mem_linHalfspaceNeg_iff.mp (h hyR)),
      fun h y hyR ↦ mem_linHalfspaceNeg_iff.mpr
        ((resFunctional_apply f B e y).symm ▸ mem_linHalfspaceNeg_iff.mp (h ⟨y, hyR, rfl⟩))⟩

theorem tauMap_mem {f : ι → Module.Dual ℝ V} {s : Finset ι} {k : ℕ}
    {p : Set ι × Set V} (hp : p ∈ LinearPairingDomain f s k) :
    tauMap f s k p ∈ PairingDomain (linearArrOM f s) s k := by
  rcases p with ⟨B, Δ⟩; rw [mem_linearPairingDomain_iff] at hp; dsimp only at hp
  rcases hp with ⟨hBk, hNBC, R, hΔ⟩
  rw [tauMap_apply, mem_pairingDomain_iff, isNBCMax_linearArrSM_iff, hΔ]
  have hmem := (minorRegionEquivAcyclic f s hBk hNBC R).2
  rw [minorRegionEquivAcyclic_apply, mem_acyclicReorientations_iff] at hmem
  exact ⟨hBk, fun _ he ↦ he.1, hNBC, hmem.2⟩

private lemma tauMap_injOn (f : ι → Module.Dual ℝ V) (s : Finset ι) (k : ℕ) :
    Set.InjOn (tauMap f s k) (LinearPairingDomain f s k) := by
  rintro ⟨B₁, Δ₁⟩ h₁ ⟨B₂, Δ₂⟩ h₂ hEq
  have hB : B₁ = B₂ := congrArg Prod.fst hEq; subst hB
  rw [mem_linearPairingDomain_iff] at h₁ h₂
  obtain ⟨hBk, hNBC, R₁, hΔ₁⟩ := h₁; obtain ⟨_, _, R₂, hΔ₂⟩ := h₂
  have hR : R₁ = R₂ := (minorRegionEquivAcyclic f s hBk hNBC).injective <| Subtype.ext <| by
    rw [minorRegionEquivAcyclic_apply, minorRegionEquivAcyclic_apply, ← hΔ₁, ← hΔ₂]
    exact congrArg Prod.snd hEq
  exact Prod.ext rfl (hΔ₁.trans (hR ▸ hΔ₂.symm))

private noncomputable def tauInv (f : ι → Module.Dual ℝ V) (s : Finset ι) (k : ℕ)
    (q : PairingDomain (linearArrOM f s) s k) : LinearPairingDomain f s k :=
  let hq : q.1.1 ⊆ orderPrefix s k ∧ q.1.2 ⊆ (s : Set ι) \ orderPrefix s k ∧
      IsNBCMax (Matroid.vectorMatroid ℝ f (s : Set ι)) q.1.1 ∧
      IsAcyclic ((minorOrientation (linearArrOM f s) s k q.1.1).reorient q.1.2) := by
    have h := q.2; rwa [mem_pairingDomain_iff, isNBCMax_linearArrSM_iff] at h
  let R := (minorRegionEquivAcyclic f s hq.1 hq.2.2.1).symm
    ⟨q.1.2, mem_acyclic_minor_of_pairing f s hq.1 hq.2.1 hq.2.2.2⟩
  ⟨(q.1.1, Subtype.val '' (R : Set ↥(subspaceOf f q.1.1))),
    mem_linearPairingDomain_iff.mpr ⟨hq.1, hq.2.2.1, R, rfl⟩⟩

private lemma tauInv_right_inv (f : ι → Module.Dual ℝ V) (s : Finset ι) (k : ℕ)
    (q : PairingDomain (linearArrOM f s) s k) :
    tauMap f s k (tauInv f s k q).1 = q.1 := by
  rcases q with ⟨⟨B, A⟩, hq⟩; have hq' := hq
  rw [mem_pairingDomain_iff, isNBCMax_linearArrSM_iff] at hq'
  let R := (minorRegionEquivAcyclic f s hq'.1 hq'.2.2.1).symm
    ⟨A, mem_acyclic_minor_of_pairing f s hq'.1 hq'.2.1 hq'.2.2.2⟩
  have hR_spec : (minorRegionEquivAcyclic f s hq'.1 hq'.2.2.1 R : Set ι) = A := by
    dsimp [R]; rw [Equiv.apply_symm_apply]
  dsimp [tauInv]
  rw [tauMap_apply, ← minorRegionEquivAcyclic_apply f s hq'.1 hq'.2.2.1 R, hR_spec]

/-- Natural bijection `\tau_k : \mathscr{B}_k \simeq \mathscr{N}_k`. -/
noncomputable def tauEquiv (f : ι → Module.Dual ℝ V) (s : Finset ι) (k : ℕ) :
    LinearPairingDomain f s k ≃ PairingDomain (linearArrOM f s) s k where
  toFun p := ⟨tauMap f s k p.1, tauMap_mem p.2⟩
  invFun := tauInv f s k
  left_inv p := Subtype.ext <| tauMap_injOn f s k
    (tauInv f s k ⟨tauMap f s k p.1, tauMap_mem p.2⟩).2 p.2
    (tauInv_right_inv f s k ⟨tauMap f s k p.1, tauMap_mem p.2⟩)
  right_inv q := Subtype.ext (tauInv_right_inv f s k q)

@[simp] theorem tauEquiv_apply (f : ι → Module.Dual ℝ V) (s : Finset ι) (k : ℕ)
    (p : LinearPairingDomain f s k) : (tauEquiv f s k p).1 = tauMap f s k p.1 := by rfl

private lemma region_sub_pos_or_neg_of_contract {f : ι → Module.Dual ℝ V} {s : Finset ι}
    {m : ℕ} {B : Set ι} (R : Region (contractArrFinset f s ((s : Set ι) \ orderPrefix s m) B))
    {e : ι} (hes : e ∈ s) (hek : e ∉ orderPrefix s m) (hne : resFunctional f B e ≠ 0) :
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

private lemma isRegion_slice_insert {f : ι → Module.Dual ℝ V} {s : Finset ι} {k : ℕ}
    (hk : k < s.card) {B : Set ι}
    (R' : Region (contractArrFinset f s ((s : Set ι) \ orderPrefix s (k + 1)) B))
    (hne : resFunctional f B (orderElem s hk) ≠ 0)
    (hinter : ((R' : Set ↥(subspaceOf f B)) ∩
      (AffineHyperplane.mkOfDual hne 0 : Set ↥(subspaceOf f B))).Nonempty) :
    ∃ R₁ : Region (contractArrFinset f s ((s : Set ι) \ orderPrefix s (k + 1))
        (insert (orderElem s hk) B)),
      Subtype.val '' (R' : Set ↥(subspaceOf f B)) ∩ linHyperplane f (orderElem s hk) =
        Subtype.val '' (R₁ : Set ↥(subspaceOf f (insert (orderElem s hk) B))) := by
  let e := orderElem s hk
  let W := ↥(subspaceOf f B); let W₁ := ↥(subspaceOf f (insert e B))
  let ι₁ : W₁ →ₗ[ℝ] W := Submodule.inclusion (subspaceOf_mono (subset_insert e B))
  let A' := contractArrFinset f s ((s : Set ι) \ orderPrefix s (k + 1)) B
  let B' := contractArrFinset f s ((s : Set ι) \ orderPrefix s (k + 1)) (insert e B)
  let U₁ : Set W₁ := ι₁ ⁻¹' (R' : Set W)
  obtain ⟨z₀, hz₀_R', hz₀_H⟩ := hinter
  rw [SetLike.mem_coe, AffineHyperplane.mem_mkOfDual_iff, resFunctional_apply] at hz₀_H
  let w₀ : W₁ := ⟨z₀.1, (subspaceOf_insert f e B).symm ▸ ⟨LinearMap.mem_ker.mpr hz₀_H, z₀.2⟩⟩
  have hcomp_B' : ∀ z : W₁, z ∈ setAffineComplement B' → ι₁ z ∈ setAffineComplement A' :=
    fun z hz ↦ by
      rw [mem_setAffineComplement_contractArrFinset_iff] at hz ⊢; intro e' hes hek1 hne_W
      exact hz e' hes hek1 fun h0 ↦ (mem_setAffineComplement_contractArrFinset_iff.mp
        (R'.subset_setAffineComplement hz₀_R')) e' hes hek1 hne_W
        ((resFunctional_apply f (insert e B) e' w₀).symm.trans (DFunLike.congr_fun h0 w₀))
  have hU₁_sub : U₁ ⊆ setAffineComplement B' := fun z hz ↦ by
    rw [mem_setAffineComplement_contractArrFinset_iff]; intro e' hes hek1 hne_W₁
    exact (mem_setAffineComplement_contractArrFinset_iff.mp (R'.subset_setAffineComplement hz))
      e' hes hek1 fun h0 ↦ hne_W₁ (LinearMap.ext fun w ↦ by
        rw [resFunctional_apply]
        exact (resFunctional_apply f B e' (ι₁ w)).symm.trans (DFunLike.congr_fun h0 (ι₁ w)))
  have hcont : Continuous ι₁ := ι₁.continuous_of_finiteDimensional
  let V_open : Set W₁ := ⋃ T : {T : Region A' // T ≠ R'}, ι₁ ⁻¹' (T.1 : Set W)
  have hdisj : Disjoint U₁ V_open := Set.disjoint_left.mpr fun z hzU hzV ↦ by
    obtain ⟨⟨T, hTR⟩, hzT⟩ := Set.mem_iUnion.mp hzV
    exact Set.disjoint_left.mp (Region.disjoint_of_ne hTR.symm) hzU hzT
  have hcov : connectedComponentIn (setAffineComplement B') w₀ ⊆ U₁ ∪ V_open := fun z hz ↦ by
    have hιzA' := hcomp_B' z (connectedComponentIn_subset _ w₀ hz)
    let T := regionOfPoint hιzA'; by_cases hTR : T = R'
    · left; change ι₁ z ∈ R'; rw [← hTR]; exact mem_regionOfPoint_self hιzA'
    · right; exact Set.mem_iUnion.mpr ⟨⟨T, hTR⟩, mem_regionOfPoint_self hιzA'⟩
  have hcc_eq : connectedComponentIn (setAffineComplement B') w₀ = U₁ :=
    subset_antisymm (isPreconnected_connectedComponentIn.subset_left_of_subset_union
        (R'.isOpen.preimage hcont) (isOpen_iUnion fun T ↦ T.1.isOpen.preimage hcont) hdisj hcov
        ⟨w₀, mem_connectedComponentIn (hU₁_sub hz₀_R'), hz₀_R'⟩)
      ((R'.convex.linear_preimage ι₁).isPreconnected.subset_connectedComponentIn hz₀_R' hU₁_sub)
  refine ⟨⟨U₁, isRegion_iff.mpr ⟨w₀, hU₁_sub hz₀_R', hcc_eq.symm⟩⟩, ?_⟩
  ext x; simp only [Set.mem_inter_iff, Set.mem_image, SetLike.mem_coe, mem_linHyperplane_iff]
  constructor
  · rintro ⟨⟨y, hyR', rfl⟩, hfx⟩
    exact ⟨⟨y.1, (subspaceOf_insert f e B).symm ▸ ⟨LinearMap.mem_ker.mpr hfx, y.2⟩⟩, hyR', rfl⟩
  · rintro ⟨y, hyU₁, rfl⟩
    exact ⟨⟨ι₁ y, hyU₁, rfl⟩, mem_subspaceOf_iff.mp y.2 e (Set.mem_insert e B)⟩

private lemma exists_neg_point_of_inter_hyperplane {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] {A' : Finset (AffineHyperplane ℝ W)}
    (R' : Region A') {φ : Module.Dual ℝ W} (hφ : φ ≠ 0)
    (hinter : ((R' : Set W) ∩ (AffineHyperplane.mkOfDual hφ 0 : Set W)).Nonempty) :
    ∃ xNeg ∈ R', φ xNeg < 0 := by
  obtain ⟨z₀, hz₀_R', hz₀_H⟩ := hinter
  rw [SetLike.mem_coe, AffineHyperplane.mem_mkOfDual_iff] at hz₀_H
  obtain ⟨w, hw⟩ : ∃ w : W, φ w ≠ 0 := by_contra fun h ↦ by
    push Not at h; exact hφ (LinearMap.ext h)
  let v : W := (φ w)⁻¹ • w; have hφv : φ v = 1 := by simp [v, inv_mul_cancel₀ hw]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp R'.isOpen z₀ hz₀_R'
  let δ : ℝ := ε / (2 * (‖v‖ + 1)); have hδ : 0 < δ := by positivity
  refine ⟨z₀ - δ • v, hball (by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg hδ.le]
    have hmul : δ * (2 * (‖v‖ + 1)) = ε := div_mul_cancel₀ ε (by positivity)
    nlinarith [norm_nonneg v]), by simp [map_sub, map_smul, hz₀_H, hφv, hδ]⟩

/-- **Commutative Diagram & Preservation**: for every `p ∈ LinearPairingDomain f s k`,
`linearPhiStep f s hk p ∈ LinearPairingDomain f s (k + 1)` and
`tauMap f s (k + 1) (linearPhiStep f s hk p) = psiStep (linearArrOM f s) s hk (tauMap f s k p)`
across all 3 cases of `\eqref{phi_k}` and `\eqref{psi_k}`. -/
theorem linearPhiStep_mem_and_tauMap_comm (f : ι → Module.Dual ℝ V) (s : Finset ι) {k : ℕ}
    (hk : k < s.card) {p : Set ι × Set V} (hp : p ∈ LinearPairingDomain f s k) :
    linearPhiStep f s hk p ∈ LinearPairingDomain f s (k + 1) ∧
      tauMap f s (k + 1) (linearPhiStep f s hk p) =
        psiStep (linearArrOM f s) s hk (tauMap f s k p) := by
  classical
  rcases p with ⟨B, Δ⟩; have hp' := hp; rw [mem_linearPairingDomain_iff] at hp'; dsimp only at hp'
  rcases hp' with ⟨hBk, hNBC, R, hΔ⟩
  let e := orderElem s hk; have hes : e ∈ s := orderElem_mem hk
  have he_not_k : e ∉ orderPrefix s k := orderElem_notMem_orderPrefix hk
  have hne_e := resFunctional_ne_zero_of_isNBCMax hBk hNBC ⟨Finset.mem_coe.mpr hes, he_not_k⟩
  obtain ⟨⟨R', hR'_sub, _⟩, hnext_eq⟩ := existsUnique_nextRegion hk hp
  have hΔ' : uniqueNextRegion f s hk B Δ = Subtype.val '' (R' : Set ↥(subspaceOf f B)) :=
    hnext_eq R' hR'_sub
  have hΔ_ne : Δ.Nonempty := hΔ ▸ R.nonempty.image _
  have hsub_R : (R : Set ↥(subspaceOf f B)) ⊆ (R' : Set ↥(subspaceOf f B)) := fun y hyR ↦
    let ⟨y', hy', hy'_eq⟩ := hR'_sub (show (y : V) ∈ Δ from hΔ ▸ ⟨y, hyR, rfl⟩)
    Subtype.ext hy'_eq ▸ hy'
  let A_set : Set ι := {e' ∈ (s : Set ι) \ orderPrefix s k | Δ ⊆ linHalfspaceNeg f e'}
  have htau_k : tauMap f s k (B, Δ) = (B, A_set) := tauMap_apply f s k B Δ
  have hA_same : ∀ e' ∈ (s : Set ι) \ orderPrefix s (k + 1),
      (Δ ⊆ linHalfspaceNeg f e' ↔
        Subtype.val '' (R' : Set ↥(subspaceOf f B)) ⊆ linHalfspaceNeg f e') := fun e' hek1 ↦ by
    have hne' := resFunctional_ne_zero_of_isNBCMax hBk hNBC
      ((mem_sdiff_orderPrefix_succ_iff hk).mp hek1).1
    refine ⟨fun hneg ↦ (region_sub_pos_or_neg_of_contract R' hek1.1 hek1.2 hne').resolve_left
      fun hpos' ↦ let ⟨_, hxΔ⟩ := hΔ_ne
      lt_asymm (mem_linHalfspacePos_iff.mp (hpos' (hR'_sub hxΔ)))
        (mem_linHalfspaceNeg_iff.mp (hneg hxΔ)), fun hneg' ↦ hR'_sub.trans hneg'⟩
  have hminor_cyc : ∀ A' : Set ι,
      IsAcyclic ((minorOrientation (linearArrOM f s) s k B).reorient A') ↔
        ∃ y : ↥(subspaceOf f B), ∀ e' ∈ sdiffPrefixFinset s k,
          if e' ∈ A' then resFunctional f B e' y < 0 else 0 < resFunctional f B e' y := fun A' ↦ by
    have hcir : ((minorOrientation (linearArrOM f s) s k B).reorient A').circuits =
        ((linearArrOM (resFunctional f B) (sdiffPrefixFinset s k)).reorient A').circuits := by
      ext C; simp only [Matroid.Orientation.mem_reorient_circuits_iff,
        minorOrientation_circuits_eq f s hBk]
    rw [isAcyclic_def, hcir, ← isAcyclic_def, exists_point_sign_iff_isAcyclic]
  rcases hΔ ▸ region_sub_pos_or_neg_of_contract R hes he_not_k hne_e with hpos_e | hneg_e
  · have he_not_A : e ∉ A_set := fun h ↦ let ⟨_, hxΔ⟩ := hΔ_ne
      lt_asymm (mem_linHalfspacePos_iff.mp (hpos_e hxΔ)) (mem_linHalfspaceNeg_iff.mp (h.2 hxΔ))
    by_cases hEq : Δ = uniqueNextRegion f s hk B Δ
    · -- Case 2: `Δ ⊆ H_e⁺` and `Δ = Δ'`
      have hphi := linearPhiStep_of_pos_of_eq f s hk B Δ hpos_e hEq
      have htau_succ : tauMap f s (k + 1) (B, Δ) = (B, A_set) := by
        rw [tauMap_apply]; congr 1; ext e'
        simp only [A_set, mem_sep_iff, mem_sdiff_orderPrefix_succ_iff hk]
        exact ⟨fun ⟨h, hn⟩ ↦ ⟨h.1, hn⟩, fun ⟨h, hn⟩ ↦
          ⟨⟨h, fun heq ↦ he_not_A (show orderElem s hk ∈ A_set from heq ▸ ⟨h, hn⟩)⟩, hn⟩⟩
      have hnot_acyc : ¬ IsAcyclic
          (((minorOrientation (linearArrOM f s) s k B).reorient A_set).reorient {e}) := by
        intro hflip; rw [← isAcyclic_reorient_insert_iff _ he_not_A, hminor_cyc] at hflip
        obtain ⟨yNeg, hyNeg⟩ := hflip; obtain ⟨yPos, hyPos⟩ := R.nonempty
        let ht1 : ∀ e' ∈ sdiffPrefixFinset s (k + 1), resFunctional f B e' ≠ 0 := fun e' he' ↦
          resFunctional_ne_zero_of_isNBCMax hBk hNBC
            ((mem_sdiff_orderPrefix_succ_iff hk).mp (mem_sdiffPrefixFinset_iff.mp he')).1
        have hyNeg_R' : yNeg ∈ R' := mem_contractRegion_of_same_signs ht1 R' (hsub_R hyPos)
          (fun e' he' ↦ by
            have hval := hyNeg e' (mem_sdiffPrefixFinset_iff.mpr
              ((mem_sdiff_orderPrefix_succ_iff hk).mp (mem_sdiffPrefixFinset_iff.mp he')).1)
            split_ifs at hval <;> [exact hval.ne; exact hval.ne'])
          (fun e' he' ↦ by
            obtain ⟨hek, he'_ne⟩ := (mem_sdiff_orderPrefix_succ_iff hk).mp
              (mem_sdiffPrefixFinset_iff.mp he')
            have hval := hyNeg e' (mem_sdiffPrefixFinset_iff.mpr hek)
            have hside' := region_sub_pos_or_neg_of_contract R hek.1 hek.2
              (resFunctional_ne_zero_of_isNBCMax hBk hNBC hek)
            refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
            · have he'A : e' ∈ insert e A_set := Or.inr ⟨hek, hΔ.symm ▸ hside'.resolve_left
                fun hp ↦ lt_asymm ((resFunctional_apply f B e' yPos).symm ▸ hlt)
                  (mem_linHalfspacePos_iff.mp (hp ⟨yPos, hyPos, rfl⟩))⟩
              simp only [he'A, ↓reduceIte] at hval; exact hval
            · have he'A : e' ∈ insert e A_set := by_contra fun hnot ↦ by
                simp only [hnot, ↓reduceIte] at hval; exact lt_asymm hlt hval
              rw [resFunctional_apply]
              exact mem_linHalfspaceNeg_iff.mp
                ((he'A.resolve_left he'_ne).2 (hΔ ▸ ⟨yPos, hyPos, rfl⟩)))
        have hyPos_pos : 0 < f e yPos.1 := mem_linHalfspacePos_iff.mp
          (hpos_e (hΔ ▸ ⟨yPos, hyPos, rfl⟩))
        have hyNeg_neg : f e yNeg.1 < 0 := by
          have hval := hyNeg e (mem_sdiffPrefixFinset_iff.mpr ⟨hes, he_not_k⟩)
          simp only [Set.mem_insert, ↓reduceIte] at hval
          exact (resFunctional_apply f B e yNeg).symm ▸ hval
        let t : ℝ := (f e yPos.1) / (f e yPos.1 - f e yNeg.1)
        have hden : 0 < f e yPos.1 - f e yNeg.1 := sub_pos.mpr (hyNeg_neg.trans hyPos_pos)
        let z₀ : ↥(subspaceOf f B) := (1 - t) • yPos + t • yNeg
        have hz₀_R' : z₀ ∈ R' := R'.convex (hsub_R hyPos) hyNeg_R'
          (sub_nonneg.mpr ((div_lt_one hden).mpr (by linarith)).le)
          (div_pos hyPos_pos hden).le (by ring)
        have hRR' : (R : Set ↥(subspaceOf f B)) = (R' : Set ↥(subspaceOf f B)) :=
          Set.image_injective.mpr Subtype.val_injective (by rw [← hΔ, hEq, hΔ'])
        have hz₀_zero : f e z₀.1 = 0 := by
          change f e ((1 - t) • yPos.1 + t • yNeg.1) = 0
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
          dsimp [t]; field_simp [hden.ne']; ring
        exact (mem_setAffineComplement_contractArrFinset_iff.mp
          (R.subset_setAffineComplement (hRR' ▸ hz₀_R'))) e hes ⟨hes, he_not_k⟩ hne_e hz₀_zero
      exact ⟨by
          rw [hphi, mem_linearPairingDomain_iff]
          exact ⟨hBk.trans (orderPrefix_mono (Nat.le_succ k)), hNBC, R', hEq.trans hΔ'⟩,
        by
          rw [hphi, htau_succ, htau_k,
            psiStep_of_notMem_of_not_acyclic _ s hk B A_set he_not_A hnot_acyc]⟩
    · -- Case 1: `Δ ⊆ H_e⁺` and `Δ ≠ Δ'`
      have hinter : ((R' : Set ↥(subspaceOf f B)) ∩
          (AffineHyperplane.mkOfDual hne_e 0 : Set ↥(subspaceOf f B))).Nonempty := by
        by_contra hmt; rw [not_nonempty_iff_eq_empty] at hmt
        have hR'_comp : (R' : Set ↥(subspaceOf f B)) ⊆
            setAffineComplement (contractArrFinset f s ((s : Set ι) \ orderPrefix s k) B) := by
          rw [insert_contractArr_eq hk hne_e, setAffineComplement_insert]
          exact fun z hz ↦ ⟨R'.subset_setAffineComplement hz,
            Set.disjoint_left.mp (Set.disjoint_iff_inter_eq_empty.mpr hmt) hz⟩
        obtain ⟨y₀, hy₀⟩ := R.nonempty
        have hR'_sub_R : (R' : Set ↥(subspaceOf f B)) ⊆ (R : Set ↥(subspaceOf f B)) := by
          rw [eq_regionOfPoint_of_mem hy₀, coe_regionOfPoint]
          exact R'.isConnected.isPreconnected.subset_connectedComponentIn (hsub_R hy₀) hR'_comp
        exact hEq (hΔ.trans <|
          (congrArg _ (Subset.antisymm hsub_R hR'_sub_R)).trans hΔ'.symm)
      obtain ⟨xNeg, hxNeg_R', hxNeg_lt⟩ := exists_neg_point_of_inter_hyperplane R' hne_e hinter
      have hacyc_flip : IsAcyclic
          (((minorOrientation (linearArrOM f s) s k B).reorient A_set).reorient {e}) := by
        rw [← isAcyclic_reorient_insert_iff _ he_not_A, hminor_cyc]
        refine ⟨xNeg, fun e' he' ↦ ?_⟩; have he'k := mem_sdiffPrefixFinset_iff.mp he'
        by_cases he'e : e' = e
        · subst he'e; simp only [Set.mem_insert, ↓reduceIte]; exact hxNeg_lt
        · have he'k1 := (mem_sdiff_orderPrefix_succ_iff hk).mpr ⟨he'k, he'e⟩
          rcases region_sub_pos_or_neg_of_contract R' he'k1.1 he'k1.2
              (resFunctional_ne_zero_of_isNBCMax hBk hNBC he'k) with hpos' | hneg'
          · have hnot : e' ∉ insert e A_set := fun h ↦ let ⟨_, hxΔ⟩ := hΔ_ne
              lt_asymm (mem_linHalfspacePos_iff.mp (hpos' (hR'_sub hxΔ)))
                (mem_linHalfspaceNeg_iff.mp ((h.resolve_left he'e).2 hxΔ))
            simp only [hnot, ↓reduceIte]
            exact (resFunctional_apply f B e' xNeg).symm ▸
              mem_linHalfspacePos_iff.mp (hpos' ⟨xNeg, hxNeg_R', rfl⟩)
          · have hin : e' ∈ insert e A_set := Or.inr ⟨he'k, hR'_sub.trans hneg'⟩
            simp only [hin, ↓reduceIte]
            exact (resFunctional_apply f B e' xNeg).symm ▸
              mem_linHalfspaceNeg_iff.mp (hneg' ⟨xNeg, hxNeg_R', rfl⟩)
      have hphi := linearPhiStep_of_pos_of_ne f s hk B Δ hpos_e hEq
      have htau_succ : tauMap f s (k + 1) (linearPhiStep f s hk (B, Δ)) =
          (insert e B, A_set) := by
        rw [hphi, tauMap_apply, hΔ']; congr 1; ext e'; simp only [A_set, mem_sep_iff]; constructor
        · rintro ⟨he'k1, hneg_inter⟩; have he'k := ((mem_sdiff_orderPrefix_succ_iff hk).mp he'k1).1
          obtain ⟨z₀, hz₀_R', hz₀_H⟩ := hinter
          rw [SetLike.mem_coe, AffineHyperplane.mem_mkOfDual_iff, resFunctional_apply] at hz₀_H
          have hR'_neg := (region_sub_pos_or_neg_of_contract R' he'k1.1 he'k1.2
              (resFunctional_ne_zero_of_isNBCMax hBk hNBC he'k)).resolve_left
            fun hpos' ↦ lt_asymm (mem_linHalfspacePos_iff.mp (hpos' ⟨z₀, hz₀_R', rfl⟩))
              (mem_linHalfspaceNeg_iff.mp
                (hneg_inter ⟨⟨z₀, hz₀_R', rfl⟩, mem_linHyperplane_iff.mpr hz₀_H⟩))
          exact ⟨he'k, (hA_same e' he'k1).mpr hR'_neg⟩
        · rintro ⟨he'k, hneg⟩
          have he'k1 := (mem_sdiff_orderPrefix_succ_iff hk).mpr
            ⟨he'k, fun he'e ↦ he_not_A (show orderElem s hk ∈ A_set from he'e ▸ ⟨he'k, hneg⟩)⟩
          exact ⟨he'k1, Subset.trans inter_subset_left ((hA_same e' he'k1).mp hneg)⟩
      have hpsi_eq : psiStep (linearArrOM f s) s hk (tauMap f s k (B, Δ)) =
          (insert e B, A_set) := by
        rw [htau_k]; exact psiStep_of_notMem_of_acyclic _ s hk B A_set he_not_A hacyc_flip
      have hpsi_mem := psiStep_mem (linearArrOM f s) (linearArrOM_ground f s).symm hk
        (tauMap_mem hp)
      rw [hpsi_eq, mem_pairingDomain_iff, isNBCMax_linearArrSM_iff] at hpsi_mem
      obtain ⟨R₁, hR₁_eq⟩ := isRegion_slice_insert hk R' hne_e hinter
      exact ⟨by
          rw [hphi, mem_linearPairingDomain_iff]
          exact ⟨hpsi_mem.1, hpsi_mem.2.2.1, R₁,
            (congrArg (· ∩ linHyperplane f e) hΔ').trans hR₁_eq⟩,
        htau_succ.trans hpsi_eq.symm⟩
  · -- Case 3: `Δ ⊆ H_e⁻`
    have he_in_A : e ∈ A_set := ⟨⟨Finset.mem_coe.mpr hes, he_not_k⟩, hneg_e⟩
    have hphi := linearPhiStep_of_neg f s hk B Δ hΔ_ne hneg_e
    have htau_succ : tauMap f s (k + 1) (linearPhiStep f s hk (B, Δ)) = (B, A_set \ {e}) := by
      rw [hphi, tauMap_apply, hΔ']; congr 1; ext e'
      simp only [A_set, mem_sdiff_orderPrefix_succ_iff hk, mem_sdiff, mem_singleton_iff]
      exact ⟨fun ⟨⟨hek, hne'⟩, hn'⟩ ↦ ⟨⟨hek, (hA_same e'
          ((mem_sdiff_orderPrefix_succ_iff hk).mpr ⟨hek, hne'⟩)).mpr hn'⟩, hne'⟩,
        fun ⟨⟨hek, hn⟩, hne'⟩ ↦ ⟨⟨hek, hne'⟩, (hA_same e'
          ((mem_sdiff_orderPrefix_succ_iff hk).mpr ⟨hek, hne'⟩)).mp hn⟩⟩
    have hpsi_eq : psiStep (linearArrOM f s) s hk (tauMap f s k (B, Δ)) = (B, A_set \ {e}) := by
      rw [htau_k]; exact psiStep_of_mem _ s hk B A_set he_in_A
    exact ⟨by
        rw [hphi, mem_linearPairingDomain_iff]
        exact ⟨hBk.trans (orderPrefix_mono (Nat.le_succ k)), hNBC, R', hΔ'⟩,
      htau_succ.trans hpsi_eq.symm⟩

theorem linearPhiStep_mem (f : ι → Module.Dual ℝ V) (s : Finset ι) {k : ℕ}
    (hk : k < s.card) {p : Set ι × Set V} (hp : p ∈ LinearPairingDomain f s k) :
    linearPhiStep f s hk p ∈ LinearPairingDomain f s (k + 1) :=
  (linearPhiStep_mem_and_tauMap_comm f s hk hp).1

/-- Commutative square (`\tau_k \circ \phi_k = \psi_k \circ \tau_{k-1}`) on
`LinearPairingDomain f s k`. -/
theorem tauMap_linearPhiStep (f : ι → Module.Dual ℝ V) (s : Finset ι) {k : ℕ}
    (hk : k < s.card) {p : Set ι × Set V} (hp : p ∈ LinearPairingDomain f s k) :
    tauMap f s (k + 1) (linearPhiStep f s hk p) =
      psiStep (linearArrOM f s) s hk (tauMap f s k p) :=
  (linearPhiStep_mem_and_tauMap_comm f s hk hp).2

/-- Single-step bijection `linearPhiStepEquiv : \mathscr{B}_{k} \simeq \mathscr{B}_{k+1}`. -/
noncomputable def linearPhiStepEquiv (f : ι → Module.Dual ℝ V) (s : Finset ι) {k : ℕ}
    (hk : k < s.card) :
    LinearPairingDomain f s k ≃ LinearPairingDomain f s (k + 1) where
  toFun p := ⟨linearPhiStep f s hk p.1, linearPhiStep_mem f s hk p.2⟩
  invFun q := (tauEquiv f s k).symm
    ((psiStepEquiv (linearArrOM f s) (linearArrOM_ground f s).symm hk).symm
      (tauEquiv f s (k + 1) q))
  left_inv p := by
    apply (tauEquiv f s k).injective; rw [Equiv.apply_symm_apply]
    apply (psiStepEquiv (linearArrOM f s) (linearArrOM_ground f s).symm hk).injective
    rw [Equiv.apply_symm_apply]; apply Subtype.ext
    rw [psiStepEquiv_apply, tauEquiv_apply, tauEquiv_apply]
    exact tauMap_linearPhiStep f s hk p.2
  right_inv q := by
    apply (tauEquiv f s (k + 1)).injective; apply Subtype.ext; dsimp only; rw [tauEquiv_apply]
    let p₀ := (tauEquiv f s k).symm
      ((psiStepEquiv (linearArrOM f s) (linearArrOM_ground f s).symm hk).symm
        (tauEquiv f s (k + 1) q))
    change tauMap f s (k + 1) (linearPhiStep f s hk p₀.1) = (tauEquiv f s (k + 1) q).1
    rw [tauMap_linearPhiStep f s hk p₀.2, show tauMap f s k p₀.1 =
        ((psiStepEquiv (linearArrOM f s) (linearArrOM_ground f s).symm hk).symm
          (tauEquiv f s (k + 1) q)).1 from by
        rw [← tauEquiv_apply f s k p₀, Equiv.apply_symm_apply],
      ← psiStepEquiv_apply (linearArrOM f s) (linearArrOM_ground f s).symm hk]
    exact congrArg Subtype.val
      ((psiStepEquiv (linearArrOM f s) (linearArrOM_ground f s).symm hk).right_inv
        (tauEquiv f s (k + 1) q))

@[simp] theorem linearPhiStepEquiv_apply (f : ι → Module.Dual ℝ V) (s : Finset ι) {k : ℕ}
    (hk : k < s.card) (p : LinearPairingDomain f s k) :
    (linearPhiStepEquiv f s hk p).1 = linearPhiStep f s hk p.1 := by rfl

/-- Iterated prefix equivalence `\mathscr{B}_0 \simeq \mathscr{B}_k` (`k ≤ s.card`). -/
noncomputable def linearPhiPrefixEquiv (f : ι → Module.Dual ℝ V) (s : Finset ι) :
    ∀ k : ℕ, k ≤ s.card → (LinearPairingDomain f s 0 ≃ LinearPairingDomain f s k)
  | 0, _ => Equiv.refl _
  | k + 1, hk =>
    (linearPhiPrefixEquiv f s k (Nat.le_of_succ_le hk)).trans (linearPhiStepEquiv f s hk)

@[simp] theorem linearPhiPrefixEquiv_zero (f : ι → Module.Dual ℝ V) (s : Finset ι)
    (h0 : 0 ≤ s.card) (p : LinearPairingDomain f s 0) :
    linearPhiPrefixEquiv f s 0 h0 p = p := by rfl

@[simp] theorem linearPhiPrefixEquiv_succ (f : ι → Module.Dual ℝ V) (s : Finset ι)
    {k : ℕ} (hk : k + 1 ≤ s.card) (p : LinearPairingDomain f s 0) :
    linearPhiPrefixEquiv f s (k + 1) hk p =
      linearPhiStepEquiv f s hk (linearPhiPrefixEquiv f s k (Nat.le_of_succ_le hk) p) := by rfl

/-- Naturality of `tauEquiv` along `linearPhiPrefixEquiv` and `psiPrefixEquiv`. -/
theorem tauEquiv_linearPhiPrefixEquiv (f : ι → Module.Dual ℝ V) (s : Finset ι) :
    ∀ (k : ℕ) (hk : k ≤ s.card) (p : LinearPairingDomain f s 0),
      tauEquiv f s k (linearPhiPrefixEquiv f s k hk p) =
        psiPrefixEquiv (linearArrOM f s) (linearArrOM_ground f s).symm k hk
          (tauEquiv f s 0 p)
  | 0, hk, p => by rw [linearPhiPrefixEquiv_zero, psiPrefixEquiv_zero]
  | k + 1, hk, p => by
    rw [linearPhiPrefixEquiv_succ, psiPrefixEquiv_succ]; apply Subtype.ext
    rw [tauEquiv_apply, linearPhiStepEquiv_apply, tauMap_linearPhiStep f s hk
      (linearPhiPrefixEquiv f s k (Nat.le_of_succ_le hk) p).2,
      psiStepEquiv_apply, ← tauEquiv_linearPhiPrefixEquiv f s k (Nat.le_of_succ_le hk) p]
    rfl

private lemma isRegion_of_mem_linearPairingDomain_zero {f : ι → Module.Dual ℝ V} {s : Finset ι}
    (hf : ∀ e ∈ s, f e ≠ 0) {p : Set ι × Set V} (hp : p ∈ LinearPairingDomain f s 0) :
    IsRegion (linearArrFinset f s hf) p.2 := by
  rcases p with ⟨B, Δ⟩; rw [mem_linearPairingDomain_iff] at hp; dsimp only at hp
  rcases hp with ⟨hBk, _, R, hΔ⟩
  have hB : B = ∅ := subset_empty_iff.mp (orderPrefix_zero s ▸ hBk); subst hB
  let R' := regionEquivOfEq (mapAffine_contractArr_zero f s hf)
    (regionEquivMapAffine (zeroTopAffineEquiv f) _ R)
  have hcoe : (R' : Set V) = Subtype.val '' (R : Set ↥(subspaceOf f ∅)) :=
    (show (R' : Set V) = (regionEquivMapAffine (zeroTopAffineEquiv f) _ R : Set V) from rfl).trans
      (by rw [coe_regionEquivMapAffine]; rfl)
  exact hΔ ▸ hcoe ▸ R'.isRegion

/-- Canonical bijection `\mathscr{B}_0 \simeq \mathcal{R}(\mathcal{A})`. -/
noncomputable def linearPairingZeroEquivRegion (f : ι → Module.Dual ℝ V) (s : Finset ι)
    (hf : ∀ e ∈ s, f e ≠ 0) :
    LinearPairingDomain f s 0 ≃ Region (linearArrFinset f s hf) :=
  let eMap := (regionEquivMapAffine (zeroTopAffineEquiv f)
    (contractArrFinset f s ((s : Set ι) \ orderPrefix s 0) ∅)).trans
    (regionEquivOfEq (mapAffine_contractArr_zero f s hf))
  { toFun := fun p ↦ ⟨p.1.2, isRegion_of_mem_linearPairingDomain_zero hf p.2⟩
    invFun := fun R₀ ↦ ⟨(∅, (R₀ : Set V)), mem_linearPairingDomain_iff.mpr
      ⟨by rw [orderPrefix_zero],
        isNBCMax_empty_iff_loopless.mpr (isLoopless_vectorMatroid_of_ne_zero hf),
        eMap.symm R₀, by
          have hcoe : ∀ R, (eMap R : Set V) = Subtype.val '' (R : Set ↥(subspaceOf f ∅)) :=
            fun R ↦ (show (eMap R : Set V) = (regionEquivMapAffine (zeroTopAffineEquiv f) _ R :
              Set V) from rfl).trans (by rw [coe_regionEquivMapAffine]; rfl)
          rw [← hcoe (eMap.symm R₀), Equiv.apply_symm_apply]⟩⟩
    left_inv := fun ⟨⟨_, _⟩, hp⟩ ↦ Subtype.ext <| by
      rw [mem_linearPairingDomain_iff, orderPrefix_zero, subset_empty_iff] at hp
      exact Prod.ext hp.1.symm rfl
    right_inv := fun _ ↦ SetLike.coe_injective rfl }

@[simp] theorem linearPairingZeroEquivRegion_apply (f : ι → Module.Dual ℝ V) (s : Finset ι)
    (hf : ∀ e ∈ s, f e ≠ 0) (p : LinearPairingDomain f s 0) :
    (linearPairingZeroEquivRegion f s hf p : Set V) = p.1.2 := by rfl

@[simp] theorem linearPairingZeroEquivRegion_symm_apply (f : ι → Module.Dual ℝ V) (s : Finset ι)
    (hf : ∀ e ∈ s, f e ≠ 0) (R₀ : Region (linearArrFinset f s hf)) :
    ((linearPairingZeroEquivRegion f s hf).symm R₀).1 = (∅, (R₀ : Set V)) := by rfl

omit [FiniteDimensional ℝ V] in
/-- Canonical bijection `\mathscr{B}_m \simeq \mathrm{NBC}(M(A))`. -/
noncomputable def linearPairingCardEquivNBC (f : ι → Module.Dual ℝ V) (s : Finset ι) :
    LinearPairingDomain f s s.card ≃ nbcSubsets (Matroid.vectorMatroid ℝ f (s : Set ι)) where
  toFun p := ⟨p.1.1, by
    have hp := p.2; rw [mem_linearPairingDomain_iff] at hp; exact mem_nbcSubsets_iff.mpr hp.2.1⟩
  invFun N := ⟨(N.1, (subspaceOf f N.1 : Set V)), by
    have hN := mem_nbcSubsets_iff.mp N.2
    have hN_sub : N.1 ⊆ (s : Set ι) := by
      have h1 := hN.subset_ground; rwa [Matroid.vectorMatroid_ground] at h1
    let R0 : Region (contractArrFinset f s ((s : Set ι) \ orderPrefix s s.card) N.1) :=
      regionOfPoint (x := (0 : ↥(subspaceOf f N.1)))
        (by rw [contractArrFinset_card_eq_empty]; simp)
    rw [mem_linearPairingDomain_iff]; dsimp only
    refine ⟨(orderPrefix_card s).symm ▸ hN_sub, hN, R0, ?_⟩
    rw [region_contractArr_card_eq_univ f s N.1 R0, Set.image_univ, Subtype.range_coe]⟩
  left_inv p := by
    rcases p with ⟨⟨B, Δ⟩, hp⟩; rw [mem_linearPairingDomain_iff] at hp; dsimp only at hp
    rcases hp with ⟨_, _, R, hΔ⟩; apply Subtype.ext; ext1; · rfl
    dsimp only; rw [hΔ, region_contractArr_card_eq_univ f s B R, Set.image_univ, Subtype.range_coe]
  right_inv _ := Subtype.ext rfl

omit [FiniteDimensional ℝ V] in
@[simp] theorem linearPairingCardEquivNBC_apply (f : ι → Module.Dual ℝ V) (s : Finset ι)
    (p : LinearPairingDomain f s s.card) :
    (linearPairingCardEquivNBC f s p).1 = p.1.1 := by rfl

omit [FiniteDimensional ℝ V] in
@[simp] theorem linearPairingCardEquivNBC_symm_apply (f : ι → Module.Dual ℝ V) (s : Finset ι)
    (N : nbcSubsets (Matroid.vectorMatroid ℝ f (s : Set ι))) :
    ((linearPairingCardEquivNBC f s).symm N).1 = (N.1, (subspaceOf f N.1 : Set V)) := by rfl

/-- Identification `{B : Set ι // IsLinearNBC f s B} ≃ nbcSubsets (Matroid.vectorMatroid ℝ f s)`
(`\eqref{two-NBC}`). -/
def linearNBCSubtypeEquiv (f : ι → Module.Dual ℝ V) (s : Finset ι) :
    {B : Set ι // IsLinearNBC f s B} ≃ nbcSubsets (Matroid.vectorMatroid ℝ f (s : Set ι)) where
  toFun B := ⟨B.1, mem_nbcSubsets_iff.mpr ((isLinearNBC_iff f s B.1).mp B.2)⟩
  invFun N := ⟨N.1, (isLinearNBC_iff f s N.1).mpr (mem_nbcSubsets_iff.mp N.2)⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

/-- Explicit bijection between regions of the linear arrangement `(f, s)` and NBC subsets of
`Matroid.vectorMatroid ℝ f s` (`Theorem \ref{Region-NBC}`, linear case), constructed via
`\phi := \phi_m \circ \dots \circ \phi_1`. -/
noncomputable def linearRegionEquivNBC (f : ι → Module.Dual ℝ V) (s : Finset ι)
    (hf : ∀ e ∈ s, f e ≠ 0) :
    Region (linearArrFinset f s hf) ≃ nbcSubsets (Matroid.vectorMatroid ℝ f (s : Set ι)) :=
  (linearPairingZeroEquivRegion f s hf).symm.trans
    ((linearPhiPrefixEquiv f s s.card le_rfl).trans (linearPairingCardEquivNBC f s))

/-- Explicit bijection between regions of `linearArrFinset f s hf` and geometric NBC subsets
`{B : Set ι // IsLinearNBC f s B}` (`Theorem \ref{Region-NBC}`, linear case). -/
noncomputable def linearRegionEquivLinearNBC (f : ι → Module.Dual ℝ V) (s : Finset ι)
    (hf : ∀ e ∈ s, f e ≠ 0) :
    Region (linearArrFinset f s hf) ≃ {B : Set ι // IsLinearNBC f s B} :=
  (linearRegionEquivNBC f s hf).trans (linearNBCSubtypeEquiv f s).symm

/-- Compatibility of `linearRegionEquivNBC` with
`(regionEquivAcyclic).trans (acyclicReorientationsEquivNBC)`. -/
theorem linearRegionEquivNBC_eq_trans (f : ι → Module.Dual ℝ V) (s : Finset ι)
    (hf : ∀ e ∈ s, f e ≠ 0) (R₀ : Region (linearArrFinset f s hf)) :
    (linearRegionEquivNBC f s hf R₀ : Set ι) =
      (acyclicReorientationsEquivNBC (linearArrOM f s) (regionEquivAcyclic f s hf R₀) :
        Set ι) := by
  have hll : (linearArrSM f s).toMatroid.Loopless := by
    rw [linearArrSM_toMatroid_eq]; exact isLoopless_vectorMatroid_of_ne_zero hf
  rw [acyclicReorientationsEquivNBC_apply_of_loopless (linearArrOM f s)
    (regionEquivAcyclic f s hf R₀)]
  let sM := (linearArrSM f s).toMatroid.ground_finite.toFinset
  have hsM_eq : sM = s := Finset.coe_injective (by rw [Set.Finite.coe_toFinset, linearArrOM_ground])
  have htau0 : tauEquiv f s 0 ((linearPairingZeroEquivRegion f s hf).symm R₀) =
      acyclicEquivPairingZero (linearArrOM f s) (linearArrOM_ground f s).symm
        (regionEquivAcyclic f s hf R₀) :=
    Subtype.ext (by
      rw [tauEquiv_apply, linearPairingZeroEquivRegion_symm_apply, tauMap_apply, orderPrefix_zero,
        Set.sdiff_empty, acyclicEquivPairingZero_apply, regionEquivAcyclic_apply,
        regionSignSubset_def])
  have hcomm := tauEquiv_linearPhiPrefixEquiv f s s.card le_rfl
    ((linearPairingZeroEquivRegion f s hf).symm R₀)
  have hfst : (tauEquiv f s s.card (linearPhiPrefixEquiv f s s.card le_rfl
      ((linearPairingZeroEquivRegion f s hf).symm R₀))).1.1 =
      (linearRegionEquivNBC f s hf R₀ : Set ι) := rfl
  rw [← hfst, hcomm, htau0]
  have hsM_subst : ∀ (t : Finset ι) (ht : (t : Set ι) = (linearArrSM f s).toMatroid.E)
      (_ : t = s),
      (psiPrefixEquiv (linearArrOM f s) ht t.card le_rfl
        (acyclicEquivPairingZero (linearArrOM f s) ht (regionEquivAcyclic f s hf R₀))).1.1 =
      (psiPrefixEquiv (linearArrOM f s) (linearArrOM_ground f s).symm s.card le_rfl
        (acyclicEquivPairingZero (linearArrOM f s) (linearArrOM_ground f s).symm
          (regionEquivAcyclic f s hf R₀))).1.1 := by
    rintro t ht rfl; rfl
  rw [pairingCardEquivNBC_apply]
  exact (hsM_subst sM (linearArrSM f s).toMatroid.ground_finite.coe_toFinset hsM_eq).symm

/-- **Theorem (`\ref{Region-NBC}`, linear case)**:
`|\mathcal{R}(\mathcal{A})| = |\mathrm{NBC}(\underline{\mathcal{M}(\mathcal{A})})|` for any
real linear multi-arrangement `(f, s)` with `∀ e ∈ s, f e ≠ 0`. -/
theorem card_linearRegion_eq_card_nbcSubsets (f : ι → Module.Dual ℝ V) (s : Finset ι)
    (hf : ∀ e ∈ s, f e ≠ 0) :
    Nat.card (Region (linearArrFinset f s hf)) =
      Nat.card (nbcSubsets (Matroid.vectorMatroid ℝ f (s : Set ι))) :=
  Nat.card_congr (linearRegionEquivNBC f s hf)

/-- **Theorem (`\ref{Region-NBC}`, linear case, geometric NBC form)**:
`|\mathcal{R}(\mathcal{A})| = |\mathrm{NBC}(\mathcal{A})|`. -/
theorem card_linearRegion_eq_card_linearNBC (f : ι → Module.Dual ℝ V) (s : Finset ι)
    (hf : ∀ e ∈ s, f e ≠ 0) :
    Nat.card (Region (linearArrFinset f s hf)) = Nat.card {B : Set ι // IsLinearNBC f s B} :=
  Nat.card_congr (linearRegionEquivLinearNBC f s hf)

/-- `regionCount` / `Set.ncard` form of `Theorem \ref{Region-NBC}` for real linear
multi-arrangements. -/
theorem regionCount_linearArrFinset_eq_ncard_linearNBC (f : ι → Module.Dual ℝ V) (s : Finset ι)
    (hf : ∀ e ∈ s, f e ≠ 0) :
    regionCount (linearArrFinset f s hf) = {B : Set ι | IsLinearNBC f s B}.ncard := by
  rw [regionCount_def, ← Nat.card_coe_set_eq]
  exact card_linearRegion_eq_card_linearNBC f s hf

end FiniteDimPairings

end LinearPairingsAndCommutativeSquare

end Papers.arxiv_2408_03719
