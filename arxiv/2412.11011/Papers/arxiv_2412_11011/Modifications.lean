module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Santos Monteiro, "Algebraic
   Topology Without Open Sets: A Net Approach to Homotopy Theory in Limit Spaces",
   arXiv:2412.11011 (v1), https://arxiv.org/abs/2412.11011v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2412_11011.InitialFinal

import Mathlib.Analysis.Real.Cardinality

/-!
# Topological Modification, Limit Modification, and Categorical Adjunctions

Inherence, `L`-open sets, the topological modification functor and adjunction
`PrConvCat.toTopCat ⊣ PrConvCat.fromTopCat`, topological modification of `seqReal`, the limit
modification functor and adjunction `KentConvCat.toConvCat ⊣ KentConvCat.fromConvCat`, and
supremum vs. infimum characterization for Section 2.2 of `arXiv:2412.11011v1` (Rodrigo Santos
Monteiro).

## Main declarations

- `Papers.arxiv_2412_11011.Preconvergence.inherence_ofTopologicalSpace`,
  `topologicalModification_seqReal`,
  `isTopological_iff_eq_ofTopologicalSpace_topologicalModification`,
  `CategoryTheory.PrConvCat.toTopCatAdjunction`: inherence and topological modification.
- `Papers.arxiv_2412_11011.Preconvergence.convergesNet_limitModification_iff`,
  `IsConvergence.isLimit_limitModification`, `IsConvergence.limitModification_eq_sSup`,
  `limitModification_ofTopologicalSpace_real_ne_sInf`,
  `CategoryTheory.KentConvCat.toConvCatAdjunction`: limit modification and adjunction.

## Source correspondence

- Preprint: Rodrigo Santos Monteiro, `arXiv:2412.11011v1` (`TCC-Arxiv.tex`):
  `\label{symbol:inherence}`,
  `\label{symbol:limitMod}` (noting that `TCC-Arxiv.tex:1268` cites `\ref{215}` where `\ref{seq}`
  is meant for sequential convergence on `ℝ`, formalized on `Preconvergence.seqReal` in
  `Preconvergence.topologicalModification_seqReal`).

## Formalization Notes

- `TCC-Arxiv.tex:1329`: states $\sqcup(L)$ is the *infimum* of limit convergences coarser than
  $L$; under `TCC-Arxiv.tex:1029` ($M \le L$ iff $M$ is coarser than $L$), $\sqcup(L)$ is the
  *supremum* (`Preconvergence.IsConvergence.limitModification_eq_sSup`), while `sInf` is
  `chaotic X` (`Preconvergence.sInf_isLimit_le_eq_chaotic`,
  `Preconvergence.limitModification_ofTopologicalSpace_real_ne_sInf`).
-/

@[expose] public section

namespace Papers.arxiv_2412_11011

open _root_.Filter _root_.Set _root_.Topology Topology
open scoped Filter

/-! ### Section 2.2: Topological Modification, Limit Modification, and Adjunctions -/

section Modifications
universe u v

namespace Preconvergence
variable {X : Type u} {Y : Type v}

theorem mem_inherence_iff_forall_net (L : Preconvergence X) {S : Set X} {x : X} :
    x ∈ L.inherence S ↔ ∀ φ : Net X, L.ConvergesNet φ.toFun x → S ∈ φ.inducedFilter := by
  rw [mem_inherence_iff]; refine ⟨fun h φ hφ ↦ h φ.inducedFilter hφ, fun h F hF hFx ↦ ?_⟩
  have hmem := h (@Net.ofFilter X F hF) ((L.convergesNet_ofFilter_iff F x).mpr hFx)
  rwa [@Net.inducedFilter_ofFilter X F hF] at hmem
theorem isOpen_iff_forall_net (L : Preconvergence X) {S : Set X} :
    L.IsOpen S ↔ ∀ x ∈ S, ∀ φ : Net X, L.ConvergesNet φ.toFun x → S ∈ φ.inducedFilter := by
  rw [isOpen_iff]; exact forall₂_congr fun _ _ ↦ mem_inherence_iff_forall_net L
@[simp] theorem isOpen_empty (L : Preconvergence X) : L.IsOpen ∅ := empty_subset _
@[simp] theorem isOpen_univ (L : Preconvergence X) : L.IsOpen Set.univ :=
  fun _ _ _ _ _ ↦ Filter.univ_mem
@[simp] theorem inherence_ofTopologicalSpace [TopologicalSpace X] (S : Set X) :
    (ofTopologicalSpace X).inherence S = interior S := by
  ext x; rw [mem_inherence_iff, mem_interior_iff_mem_nhds]
  exact ⟨fun h ↦ h (𝓝 x) ((convergesFilter_ofTopologicalSpace_iff (𝓝 x) x).mpr le_rfl),
    fun hx _ _ hFx ↦ hFx hx⟩
@[simp] theorem isOpen_ofTopologicalSpace_iff [TopologicalSpace X] {S : Set X} :
    (ofTopologicalSpace X).IsOpen S ↔ _root_.IsOpen S := by
  rw [isOpen_iff, inherence_ofTopologicalSpace, subset_interior_iff_isOpen]
@[simp] theorem topologicalModification_ofTopologicalSpace (X : Type u) [τ : TopologicalSpace X] :
    (ofTopologicalSpace X).topologicalModification = τ :=
  TopologicalSpace.ext_iff.mpr fun _ ↦ isOpen_ofTopologicalSpace_iff
/-- In a centered preconvergence space, `L.inherence S ⊆ S`. -/
theorem IsCentered.inherence_subset {L : Preconvergence X} (hL : L.IsCentered) (S : Set X) :
    L.inherence S ⊆ S :=
  fun x hx ↦ mem_pure.mp
    ((mem_inherence_iff L).mp hx (pure x) (isCentered_iff_forall_pure.mp hL x))
theorem IsCentered.isOpen_iff_inherence_eq {L : Preconvergence X} (hL : L.IsCentered) {S : Set X} :
    L.IsOpen S ↔ L.inherence S = S := by
  rw [isOpen_iff]; exact ⟨fun h ↦ Subset.antisymm (hL.inherence_subset S) h, fun h ↦ h.ge⟩
@[simp] theorem inherence_empty_preconvergence (X : Type u) (S : Set X) :
    (empty X).inherence S = Set.univ :=
  eq_univ_iff_forall.mpr fun _ ↦ (mem_inherence_iff (empty X)).mpr fun _ _ h ↦ False.elim h

/-- The topological modification of `Preconvergence.seqReal` coincides with Euclidean `ℝ`. -/
@[simp] theorem topologicalModification_seqReal :
    seqReal.topologicalModification = (inferInstance : TopologicalSpace ℝ) := by
  refine TopologicalSpace.ext_iff.mpr fun U ↦ ⟨fun hU ↦ ?_, fun hU _ hx F _ hFx ↦
    (ofTopologicalSpace_le_seqReal F inferInstance hFx) (hU.mem_nhds hx)⟩
  rw [isOpen_iff_mem_nhds]; intro x hx; by_contra hxU
  have hball : ∀ n : ℕ, ∃ y : ℝ, dist y x < 1 / ((n : ℝ) + 1) ∧ y ∉ U := fun n ↦ by
    by_contra hsub; push Not at hsub
    exact hxU (Metric.mem_nhds_iff.mpr ⟨1 / ((n : ℝ) + 1), by positivity, hsub⟩)
  choose s hs_dist hs_notMem using hball
  have hs_tendsto : Filter.Tendsto s Filter.atTop (𝓝 x) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ (hs_dist n).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  obtain ⟨N, hN⟩ := Filter.mem_seqTailFilter_iff.mp
    (hU hx (Filter.seqTailFilter s) ⟨s, hs_tendsto, le_rfl⟩)
  exact hs_notMem N (hN N le_rfl)

/-- Continuous maps of preconvergence spaces induce continuous maps on topological modifications. -/
theorem IsContinuous.continuous_topologicalModification {L : Preconvergence X}
    {L' : Preconvergence Y} {f : X → Y} (hf : IsContinuous L L' f) :
    @Continuous X Y L.topologicalModification L'.topologicalModification f :=
  @continuous_def X Y L.topologicalModification L'.topologicalModification f |>.mpr
    fun _ hV _ hx F _ hFx ↦ Filter.mem_map.mp (hV hx (Filter.map f F) (hf hFx))
/-- `@ofTopologicalSpace X L.topologicalModification` is coarser than `L`. -/
theorem ofTopologicalSpace_topologicalModification_le (L : Preconvergence X) :
    @ofTopologicalSpace X L.topologicalModification ≤ L := by
  rw [le_iff_convergesFilter]; intro F _ x hFx V hV
  obtain ⟨U, hUV, hUopen, hxU⟩ := (@mem_nhds_iff X L.topologicalModification x V).mp hV
  exact Filter.mem_of_superset (hUopen hxU F hFx) hUV
theorem isContinuous_ofTopologicalSpace_rng_iff {L : Preconvergence X} [τY : TopologicalSpace Y]
    {f : X → Y} :
    IsContinuous L (ofTopologicalSpace Y) f ↔ @Continuous X Y L.topologicalModification τY f := by
  refine ⟨fun hf ↦ ?_, fun hf F _ x hFx ↦
    (Filter.map_mono (ofTopologicalSpace_topologicalModification_le L F inferInstance hFx)).trans
      (@Continuous.tendsto X Y L.topologicalModification τY f hf x)⟩
  have hc := hf.continuous_topologicalModification
  rwa [topologicalModification_ofTopologicalSpace] at hc
theorem isTopological_iff_eq_ofTopologicalSpace_topologicalModification {L : Preconvergence X} :
    L.IsTopological ↔ L = @ofTopologicalSpace X L.topologicalModification := by
  refine ⟨fun ⟨τ, hτ⟩ ↦ ?_, fun h ↦ ⟨L.topologicalModification, h.symm⟩⟩
  subst hτ; rw [topologicalModification_ofTopologicalSpace]
/-- Sequential convergence `seqReal` on `ℝ` is not topological. -/
theorem not_isTopological_seqReal : ¬ seqReal.IsTopological := by
  rw [isTopological_iff_eq_ofTopologicalSpace_topologicalModification,
    topologicalModification_seqReal]
  exact ofTopologicalSpace_lt_seqReal.ne'

private lemma mem_finset_sup_filter_iff {α : Type*} (s : Finset α) (f : α → Filter X)
    (A : Set X) : A ∈ s.sup f ↔ ∀ a ∈ s, A ∈ f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t _ ih => rw [Finset.sup_insert, Filter.mem_sup, ih, Finset.forall_mem_insert]

theorem convergesNet_limitModification_iff {D : Type*}
    [Preorder D] [IsDirected D (· ≤ ·)] [Nonempty D] (L : Preconvergence X) (φ : D → X) (x : X) :
    L.limitModification.ConvergesNet φ x ↔ ∃ (n : ℕ) (ψ : Fin (n + 1) → Net X),
      (∀ i, L.ConvergesNet (ψ i).toFun x) ∧
        (⋂ i, (ψ i).inducedFilter.sets) ⊆ (inducedNetFilter φ).sets := by
  classical
  rw [convergesNet_iff, convergesFilter_limitModification_iff]; constructor
  · rintro ⟨s, hs, hconv, hle⟩
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr hs).ne'
    let e : Fin (n + 1) ≃ ↥s := (finCongr hn.symm).trans s.equivFin.symm
    let ψ : Fin (n + 1) → Net X := fun i ↦ @Net.ofFilter X (e i).1.1 (e i).1.2
    refine ⟨n, ψ, fun i ↦ (L.convergesNet_ofFilter_iff (e i).1.1 x).mpr (hconv (e i).1 (e i).2),
      fun A hA ↦ hle ((mem_finset_sup_filter_iff s Subtype.val A).mpr fun G hG ↦ ?_)⟩
    have hi := Set.mem_iInter.mp hA (e.symm ⟨G, hG⟩)
    have heq : (e (e.symm ⟨G, hG⟩)).1 = G := congrArg Subtype.val (e.apply_symm_apply ⟨G, hG⟩)
    have hψeq : (ψ (e.symm ⟨G, hG⟩)).inducedFilter = G.1 := by
      dsimp only [ψ]
      rw [@Net.inducedFilter_ofFilter X (e (e.symm ⟨G, hG⟩)).1.1 (e (e.symm ⟨G, hG⟩)).1.2, heq]
    rwa [hψeq] at hi
  · rintro ⟨n, ψ, hconv, hsub⟩
    let s := Finset.univ.image (fun i : Fin (n + 1) ↦ (⟨(ψ i).inducedFilter, inferInstance⟩ :
      {G : Filter X // G.NeBot}))
    refine ⟨s, ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩,
      Finset.forall_mem_image.mpr fun i _ ↦ hconv i, fun A hA ↦ hsub ?_⟩
    rw [mem_finset_sup_filter_iff] at hA
    exact Set.mem_iInter.mpr fun i ↦ hA _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

/-- `L.limitModification` is coarser than `L` (`L.limitModification ≤ L`). -/
theorem limitModification_le (L : Preconvergence X) : L.limitModification ≤ L :=
  le_iff_convergesFilter.mpr fun F hF _ hFx ↦
    ⟨{⟨F, hF⟩}, Finset.singleton_nonempty _, by simp [hFx], by simp⟩
/-- Monotonicity of `limitModification` with respect to fineness. -/
theorem limitModification_mono {L₁ L₂ : Preconvergence X} (h : L₁ ≤ L₂) :
    L₁.limitModification ≤ L₂.limitModification :=
  le_iff_convergesFilter.mpr fun _ _ _ ⟨s, hs, hconv, hle⟩ ↦
    ⟨s, hs, fun G hG ↦ h G.1 G.2 (hconv G hG), hle⟩

private lemma convergesFilter_of_le_finset_sup {L : Preconvergence X} (hL : L.IsLimit)
    {s : Finset {G : Filter X // G.NeBot}} (hs : s.Nonempty) {x : X}
    (hconv : ∀ G ∈ s, L.ConvergesFilter G.1 x) :
    ∃ hnb : (s.sup Subtype.val).NeBot, @ConvergesFilter X L (s.sup Subtype.val) hnb x := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    let hnb : (({a} : Finset _).sup Subtype.val).NeBot := by rw [Finset.sup_singleton]; exact a.2
    exact ⟨hnb, (@convergesFilter_congr X L a.1 _ a.2 hnb Finset.sup_singleton.symm x).mp
      (hconv a (Finset.mem_singleton_self a))⟩
  | cons a t hat _ ih =>
    obtain ⟨ht_nb, ht_conv⟩ := ih (fun G hG ↦ hconv G (Finset.mem_cons_of_mem hG))
    let hsup_nb : (a.1 ⊔ t.sup Subtype.val).NeBot := @Filter.neBot_sup_of_left _ a.1 _ a.2
    let hcons_nb : ((t.cons a hat).sup Subtype.val).NeBot := by rw [Finset.sup_cons]; exact hsup_nb
    have heq : (t.cons a hat).sup Subtype.val = a.1 ⊔ t.sup Subtype.val := Finset.sup_cons hat
    exact ⟨hcons_nb, (@convergesFilter_congr X L _ _ hsup_nb hcons_nb heq.symm x).mp
      (@IsStable.sup X L hL.2 a.1 (t.sup Subtype.val) a.2 ht_nb x
        (hconv a (Finset.mem_cons_self a t)) ht_conv)⟩

@[simp] theorem IsLimit.limitModification_eq {L : Preconvergence X} (hL : L.IsLimit) :
    L.limitModification = L := by
  refine le_antisymm (limitModification_le L) (le_iff_convergesFilter.mpr ?_)
  rintro F _ x ⟨s, hs, hconv, hle⟩
  obtain ⟨_, hsup_conv⟩ := convergesFilter_of_le_finset_sup hL hs hconv
  exact (isLimit_iff_filter.mp hL).2.1 (F := s.sup Subtype.val) (G := F) (x := x) hle hsup_conv
/-- For any convergence `L`, `L.limitModification` is a limit convergence. -/
theorem IsConvergence.isLimit_limitModification {L : Preconvergence X} (hL : L.IsConvergence) :
    L.limitModification.IsLimit := by
  classical
  rw [isLimit_iff_filter]
  refine ⟨fun x ↦ limitModification_le L (pure x) inferInstance
      (isCentered_iff_forall_pure.mp hL.1 x),
    fun _ _ _ _ _ hGF ⟨s, hs, hconv, hle⟩ ↦ ⟨s, hs, hconv, hGF.trans hle⟩,
    fun _ _ _ _ _ ⟨s₁, hs₁, hc₁, hle₁⟩ ⟨s₂, _, hc₂, hle₂⟩ ↦
      ⟨s₁ ∪ s₂, hs₁.mono Finset.subset_union_left, fun G hG ↦ ?_, ?_⟩⟩
  · rcases Finset.mem_union.mp hG with h₁ | h₂ <;> [exact hc₁ G h₁; exact hc₂ G h₂]
  · rw [Finset.sup_union]; exact sup_le_sup hle₁ hle₂

/-- For a convergence `L`, `L.limitModification` is `sSup {M | M.IsLimit ∧ M ≤ L}`. -/
theorem IsConvergence.limitModification_eq_sSup {L : Preconvergence X} (hL : L.IsConvergence) :
    L.limitModification = SupSet.sSup {M : Preconvergence X | M.IsLimit ∧ M ≤ L} :=
  le_antisymm (le_sSup ⟨hL.isLimit_limitModification, limitModification_le L⟩)
    (sSup_le fun _ ⟨hM, hML⟩ ↦ hM.limitModification_eq.symm.trans_le (limitModification_mono hML))
@[simp] theorem sInf_isLimit_le_eq_chaotic (L : Preconvergence X) :
    InfSet.sInf {M : Preconvergence X | M.IsLimit ∧ M ≤ L} = chaotic X :=
  eq_bot_iff.mpr (sInf_le ⟨isLimit_chaotic X, bot_le⟩)
/-- Discrepancy witness on `ℝ`: `(ofTopologicalSpace ℝ).limitModification ≠ sInf {M | ...}`. -/
theorem limitModification_ofTopologicalSpace_real_ne_sInf :
    (ofTopologicalSpace ℝ).limitModification ≠
      InfSet.sInf {M : Preconvergence ℝ | M.IsLimit ∧ M ≤ ofTopologicalSpace ℝ} := by
  rw [(isLimit_ofTopologicalSpace ℝ).limitModification_eq, sInf_isLimit_le_eq_chaotic]; intro heq
  have h01 : (ofTopologicalSpace ℝ).ConvergesFilter (pure (0 : ℝ)) 1 := by rw [heq]; trivial
  have hmem : (0 : ℝ) ∈ Set.Ioo (1 / 2 : ℝ) 2 :=
    mem_pure.mp (h01 (Ioo_mem_nhds (by norm_num) (by norm_num)))
  linarith [hmem.1]

/-- Functoriality of `limitModification` along continuous maps of preconvergence spaces. -/
theorem IsContinuous.limitModification {L : Preconvergence X} {L' : Preconvergence Y}
    {f : X → Y} (hf : IsContinuous L L' f) :
    IsContinuous L.limitModification L'.limitModification f := by
  classical
  rw [isContinuous_iff]; rintro F _ x ⟨s, hs, hconv, hle⟩
  let s' : Finset {H : Filter Y // H.NeBot} :=
    s.image (fun G ↦ let _ := G.2; ⟨Filter.map f G.1, Filter.map_neBot⟩)
  refine ⟨s', hs.image _, Finset.forall_mem_image.mpr fun G hG ↦ @hf G.1 G.2 x (hconv G hG),
    (Filter.map_mono hle).trans fun B hB ↦ Filter.mem_map.mpr ?_⟩
  rw [mem_finset_sup_filter_iff] at hB
  exact (mem_finset_sup_filter_iff s Subtype.val (f ⁻¹' B)).mpr fun G hG ↦
    Filter.mem_map.mp (hB (let _ := G.2; ⟨Filter.map f G.1, Filter.map_neBot⟩)
      (Finset.mem_image_of_mem _ hG))

/-- Continuity from `(X, L)` into `ofConvergenceSpace Y` matches continuity from
`L.limitModification.toConvergenceSpace` into `Y`. -/
theorem isContinuous_ofConvergenceSpace_rng_limitModification_iff
    {L : Preconvergence X} (hL : L.IsConvergence) [C : ConvergenceSpace Y] {f : X → Y} :
    IsContinuous L (ofConvergenceSpace Y) f ↔
      @ConvergenceSpace.IsContinuous X Y
        (L.limitModification.toConvergenceSpace hL.isLimit_limitModification) C f := by
  refine ⟨fun hf ↦ ?_, fun hg F _ x hFx ↦ ?_⟩
  · have hm := hf.limitModification
    rw [(isLimit_ofConvergenceSpace Y).limitModification_eq] at hm
    have hc := (isContinuous_toConvergenceSpace_iff hL.isLimit_limitModification
      (isLimit_ofConvergenceSpace Y)).mpr hm
    rwa [@toConvergenceSpace_ofConvergenceSpace Y C] at hc
  · have hlim := isLimit_ofConvergenceSpace Y
    have hg' : @ConvergenceSpace.IsContinuous X Y
        (L.limitModification.toConvergenceSpace hL.isLimit_limitModification)
        ((ofConvergenceSpace Y).toConvergenceSpace hlim) f := by
      rwa [@toConvergenceSpace_ofConvergenceSpace Y C]
    exact ((isContinuous_toConvergenceSpace_iff hL.isLimit_limitModification hlim).mp hg')
      (L.limitModification_le F inferInstance hFx)
end Preconvergence

namespace CategoryTheory
open _root_.CategoryTheory
namespace PrConvCat
/-- Topological modification functor `𝒪(•) : PrConvCat ⥤ TopCat`. -/
def toTopCat : PrConvCat.{u} ⥤ TopCat.{u} where
  obj X := let _ : TopologicalSpace X := X.str.topologicalModification; TopCat.of X
  map {X Y} f :=
    let _ : TopologicalSpace X := X.str.topologicalModification
    let _ : TopologicalSpace Y := Y.str.topologicalModification
    TopCat.ofHom ⟨f.toFun, f.isContinuous.continuous_topologicalModification⟩
theorem toTopCat_def : toTopCat.{u} = { obj := toTopCat.{u}.obj, map := toTopCat.{u}.map } := rfl
@[simp] theorem toTopCat_obj_carrier (X : PrConvCat.{u}) : (toTopCat.obj X : Type u) = X := rfl
@[simp] theorem toTopCat_map_apply {X Y : PrConvCat.{u}} (f : X ⟶ Y) (x : X) :
    dsimp% (toTopCat.map f) x = f x := rfl

/-- Canonical embedding functor `lim_(•) : TopCat ⥤ PrConvCat`. -/
def fromTopCat : TopCat.{u} ⥤ PrConvCat.{u} where
  obj T := PrConvCat.of T (Preconvergence.ofTopologicalSpace T)
  map f := ⟨f, Preconvergence.isContinuous_ofTopologicalSpace_iff.mpr f.hom.continuous⟩
theorem fromTopCat_def :
    fromTopCat.{u} = { obj := fromTopCat.{u}.obj, map := fromTopCat.{u}.map } := rfl
@[simp] theorem fromTopCat_obj (T : TopCat.{u}) :
    fromTopCat.obj T = PrConvCat.of T (Preconvergence.ofTopologicalSpace T) := rfl
@[simp] theorem fromTopCat_map_apply {T₁ T₂ : TopCat.{u}} (f : T₁ ⟶ T₂) (x : T₁) :
    dsimp% (fromTopCat.map f) x = f x := rfl

/-- Left-adjoint reflection `PrConvCat.toTopCat ⊣ PrConvCat.fromTopCat`. -/
def toTopCatAdjunction : toTopCat.{u} ⊣ fromTopCat.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X T ↦
        { toFun := fun g ↦ ⟨g.hom, (@Preconvergence.isContinuous_ofTopologicalSpace_rng_iff
            X T X.str T.str g.hom).mpr g.hom.continuous⟩
          invFun := fun f ↦ let _ : TopologicalSpace X := X.str.topologicalModification
            TopCat.ofHom ⟨f.toFun, Preconvergence.isContinuous_ofTopologicalSpace_rng_iff.mp
              f.isContinuous⟩
          left_inv := fun _ ↦ by ext x; rfl
          right_inv := fun _ ↦ PrConvCat.hom_ext fun _ ↦ rfl }
      homEquiv_naturality_left_symm := fun _ _ ↦ by ext x; rfl
      homEquiv_naturality_right := fun _ _ ↦ PrConvCat.hom_ext fun _ ↦ rfl }
end PrConvCat

namespace KentConvCat
/-- Limit modification functor `⊔(•) : KentConvCat ⥤ ConvCat`. -/
def toConvCat : KentConvCat.{u} ⥤ ConvCat.{u} where
  obj X := @ConvCat.of X
    (X.str.limitModification.toConvergenceSpace X.isConvergence.isLimit_limitModification)
  map {X Y} f :=
    @ConvergenceSpace.ContinuousMap.mk X Y
      (X.str.limitModification.toConvergenceSpace X.isConvergence.isLimit_limitModification)
      (Y.str.limitModification.toConvergenceSpace Y.isConvergence.isLimit_limitModification)
      f.toFun ((Preconvergence.isContinuous_toConvergenceSpace_iff
        X.isConvergence.isLimit_limitModification
        Y.isConvergence.isLimit_limitModification).mpr f.isContinuous.limitModification)
theorem toConvCat_def :
    toConvCat.{u} = { obj := toConvCat.{u}.obj, map := toConvCat.{u}.map } := rfl
@[simp] theorem toConvCat_obj_carrier (X : KentConvCat.{u}) : (toConvCat.obj X : Type u) = X := rfl
@[simp] theorem toConvCat_map_apply {X Y : KentConvCat.{u}} (f : X ⟶ Y) (x : X) :
    dsimp% (toConvCat.map f) x = f x := rfl

/-- Inclusion functor `ConvCat ⥤ KentConvCat`. -/
def fromConvCat : ConvCat.{u} ⥤ KentConvCat.{u} where
  obj C := KentConvCat.of C (Preconvergence.ofConvergenceSpace C)
    (Preconvergence.isLimit_ofConvergenceSpace C).1
  map f := ⟨f.toFun, Preconvergence.isContinuous_ofConvergenceSpace_iff.mpr f.isContinuous⟩
theorem fromConvCat_def :
    fromConvCat.{u} = { obj := fromConvCat.{u}.obj, map := fromConvCat.{u}.map } := rfl
@[simp] theorem fromConvCat_obj (C : ConvCat.{u}) :
    fromConvCat.obj C = KentConvCat.of C (Preconvergence.ofConvergenceSpace C)
      (Preconvergence.isLimit_ofConvergenceSpace C).1 := rfl
@[simp] theorem fromConvCat_map_apply {C₁ C₂ : ConvCat.{u}} (f : C₁ ⟶ C₂) (x : C₁) :
    dsimp% (fromConvCat.map f) x = f x := rfl

/-- Left-adjoint reflection `KentConvCat.toConvCat ⊣ KentConvCat.fromConvCat`. -/
def toConvCatAdjunction : toConvCat.{u} ⊣ fromConvCat.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X C ↦
        { toFun := fun g ↦ ⟨g.toFun,
            (@Preconvergence.isContinuous_ofConvergenceSpace_rng_limitModification_iff
              X C X.str X.isConvergence C.str g.toFun).mpr g.isContinuous⟩
          invFun := fun f ↦ @ConvergenceSpace.ContinuousMap.mk X C
            (X.str.limitModification.toConvergenceSpace X.isConvergence.isLimit_limitModification)
            C.str f.toFun
            ((@Preconvergence.isContinuous_ofConvergenceSpace_rng_limitModification_iff
              X C X.str X.isConvergence C.str f.toFun).mp f.isContinuous)
          left_inv := fun _ ↦ @ConvCat.hom_ext (toConvCat.obj X) C _ _ fun _ ↦ rfl
          right_inv := fun _ ↦ KentConvCat.hom_ext fun _ ↦ rfl }
      homEquiv_naturality_left_symm := fun _ _ ↦ @ConvCat.hom_ext _ _ _ _ fun _ ↦ rfl
      homEquiv_naturality_right := fun _ _ ↦ KentConvCat.hom_ext fun _ ↦ rfl }
end KentConvCat
end CategoryTheory
end Modifications

end Papers.arxiv_2412_11011
