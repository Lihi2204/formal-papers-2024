module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Santos Monteiro, "Algebraic
   Topology Without Open Sets: A Net Approach to Homotopy Theory in Limit Spaces",
   arXiv:2412.11011 (v1), https://arxiv.org/abs/2412.11011v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2412_11011.Modifications
public import Papers.arxiv_2412_11011.HomotopyDefs

/-!
# Continuous Convergence, Exponential Objects, Adherence, Covers, and Compactness

Continuous convergence, evaluation universal property and isotonicity sharpness witness on `Bool`,
exponential currying and composition continuity, and topological notions (adherence, closed sets,
convergence covers, and compactness) for Sections 2.3--2.4 of `arXiv:2412.11011v1` (Rodrigo Santos
Monteiro).

## Main declarations

- `Papers.arxiv_2412_11011.Preconvergence.convergesNet_continuousConvergence_iff`,
  `IsLimit.continuousConvergence`, `continuousConvergence_le_of_isContinuous_eval`,
  `IsIsotone.isContinuous_eval_continuousConvergence`, `not_isContinuous_eval_topOnlyBool`,
  `IsCentered.existsUnique_continuousMap_curry`, `continuousMapCurryEquiv`,
  `IsIsotone.isContinuous_comp_continuousConvergence`: continuous convergence, evaluation universal
  property, sharpness without isotonicity, currying, and composition.
- `Papers.arxiv_2412_11011.Preconvergence.adherence_ofTopologicalSpace`,
  `IsIsotone.mem_adherence_iff_exists_net`, `isClosed_iff_adherence_subset`,
  `IsIsotone.isClosed_iff_forall_net`, `isCompact_iff_forall_ultrafilter`,
  `IsIsotone.isCompact_iff_forall_isConvergenceCover_exists_finset`,
  `Topology.compactSpace_iff_isCompact_ofTopologicalSpace`, `IsCompact.of_surjective`: adherence,
  closedness, covers, and compactness.

## Source correspondence

- Preprint: Rodrigo Santos Monteiro, `arXiv:2412.11011v1` (`TCC-Arxiv.tex`, Sections 2.3--2.4):
  `\label{sec2.4}`, `\label{reclosed}`.

## Formalization Notes

- `TCC-Arxiv.tex:1420`: states evaluation continuity of continuous convergence for arbitrary
  preconvergence spaces $X$ and $Y$, while both proofs (`TCC-Arxiv.tex:1428,1434`) use isotonicity
  on $Y$; coarseness holds unconditionally
  (`Preconvergence.continuousConvergence_le_of_isContinuous_eval`), while evaluation continuity
  holds under `L'.IsIsotone`
  (`Preconvergence.IsIsotone.isContinuous_eval_continuousConvergence`) and fails in general without
  isotonicity on $Y$ (`Preconvergence.not_isContinuous_eval_topOnlyBool`).
-/

@[expose] public section

namespace Papers.arxiv_2412_11011

open _root_.Filter _root_.Set _root_.Topology Topology
open scoped Filter

/-! ### Section 2.3: Continuous Convergence, Exponential Objects, and Composition -/

section ContinuousConvergence
universe u v w

private lemma filter_eval_comp_le {A B C X Y Z : Type*}
    (ev₁ : A × X → Y) (ev₂ : B × Y → Z) (ev₃ : C × X → Z) (comp : A × B → C)
    (hcomp : ∀ a b x, ev₃ (comp (a, b), x) = ev₂ (b, ev₁ (a, x)))
    (G : Filter (A × B)) (H : Filter X) :
    Filter.map ev₃ (Filter.map comp G ×ˢ H) ≤
      Filter.map ev₂ (Filter.map Prod.snd G ×ˢ Filter.map ev₁ (Filter.map Prod.fst G ×ˢ H)) := by
  rw [Filter.prod_map_left, Filter.map_map]
  have hmid : Filter.map (fun r : (A × B) × X ↦ (r.1.2, ev₁ (r.1.1, r.2))) (G ×ˢ H) ≤
      Filter.map Prod.snd G ×ˢ Filter.map ev₁ (Filter.map Prod.fst G ×ˢ H) := by
    refine Filter.tendsto_iff_forall_eventually_mem.mpr fun S hS ↦ ?_
    obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.mp hS
    rw [Filter.prod_map_left, Filter.mem_map] at hV
    obtain ⟨U', hU', W, hW, hU'W⟩ := Filter.mem_prod_iff.mp hV
    refine Filter.mem_of_superset (Filter.prod_mem_prod (Filter.inter_mem hU' hU) hW) ?_
    rintro ⟨⟨a, b⟩, x⟩ ⟨⟨ha, hb⟩, hx⟩; exact hUV ⟨hb, hU'W ⟨ha, hx⟩⟩
  refine le_of_eq_of_le ?_ (Filter.map_mono hmid)
  rw [Filter.map_map]; congr 1; ext ⟨⟨a, b⟩, x⟩; exact hcomp a b x

namespace Preconvergence
variable {X : Type u} {Y : Type v} {Z : Type w}

/-- Set-theoretic basis identity `F(H) = {A B : A ∈ F, B ∈ H}^↑` for continuous convergence. -/
theorem continuousConvergence_eval_sets {L : Preconvergence X} {L' : Preconvergence Y}
    (F : Filter (ContinuousMap L L')) (H : Filter X) :
    (Filter.map (fun p : ContinuousMap L L' × X ↦ p.1 p.2) (F ×ˢ H)).sets =
      Filter.upwardClosure {S : Set Y | ∃ A ∈ F, ∃ B ∈ H,
        S = Set.image2 (fun (f : ContinuousMap L L') x ↦ f x) A B} := by
  ext T; rw [Filter.mem_sets, Filter.mem_map, Filter.mem_prod_iff, Filter.mem_upwardClosure_iff]
  refine ⟨fun ⟨A, hA, B, hB, hAB⟩ ↦ ⟨_, ⟨A, hA, B, hB, rfl⟩, ?_⟩,
    fun ⟨_, ⟨A, hA, B, hB, rfl⟩, hsub⟩ ↦
      ⟨A, hA, B, hB, fun ⟨f, x⟩ ⟨hf, hx⟩ ↦ hsub ⟨f, hf, x, hx, rfl⟩⟩⟩
  rintro _ ⟨f, hf, x, hx, rfl⟩; exact @hAB (f, x) ⟨hf, hx⟩

private lemma inducedNetFilter_eval_prod {D₁ D₂ : Type*} [Preorder D₁] [Preorder D₂]
    {L : Preconvergence X} {L' : Preconvergence Y}
    (φ : D₁ → ContinuousMap L L') (ψ : D₂ → X) :
    inducedNetFilter (fun p : D₁ × D₂ ↦ φ p.1 (ψ p.2)) =
      Filter.map (fun q : ContinuousMap L L' × X ↦ q.1 q.2)
        (inducedNetFilter φ ×ˢ inducedNetFilter ψ) := by
  rw [inducedNetFilter_def, inducedNetFilter_def, inducedNetFilter_def,
    ← Filter.prod_atTop_atTop_eq, Filter.prod_map_map_eq, Filter.map_map]; rfl

theorem convergesNet_continuousConvergence_iff {D : Type*}
    [Preorder D] [IsDirected D (· ≤ ·)] [Nonempty D]
    {L : Preconvergence X} {L' : Preconvergence Y}
    (φ : D → ContinuousMap L L') (f : ContinuousMap L L') :
    (continuousConvergence L L').ConvergesNet φ f ↔
      ∀ (ψ : Net X) (x : X), L.ConvergesNet ψ.toFun x →
        L'.ConvergesNet (fun p : D × ψ.Dom ↦ φ p.1 (ψ.toFun p.2)) (f x) := by
  rw [convergesNet_iff, convergesFilter_continuousConvergence_iff]
  refine ⟨fun h ψ x hψ ↦ ?_, fun h H hH x hHx ↦ ?_⟩
  · rw [convergesNet_iff]
    exact (L'.convergesFilter_congr (inducedNetFilter_eval_prod φ ψ.toFun).symm).mp
      (h ψ.inducedFilter x hψ)
  · have hres := h (@Net.ofFilter X H hH) x ((L.convergesNet_ofFilter_iff H x).mpr hHx)
    rw [convergesNet_iff] at hres
    exact (L'.convergesFilter_congr (by
      rw [inducedNetFilter_eval_prod, ← Net.inducedFilter_def,
        @Net.inducedFilter_ofFilter X H hH])).mp hres

/-- Continuous convergence is always centered. -/
theorem isCentered_continuousConvergence (L : Preconvergence X) (L' : Preconvergence Y) :
    (continuousConvergence L L').IsCentered := by
  rw [isCentered_iff_forall_pure]; intro g; rw [convergesFilter_continuousConvergence_iff]
  intro H _ x hHx
  have heq : Filter.map (fun p : ContinuousMap L L' × X ↦ p.1 p.2) (pure g ×ˢ H) =
      Filter.map (⇑g) H := by rw [Filter.pure_prod, Filter.map_map]; rfl
  exact (L'.convergesFilter_congr heq.symm).mp (g.isContinuous hHx)
/-- Continuous convergence inherits isotonicity from `L'`. -/
theorem IsIsotone.continuousConvergence (L : Preconvergence X) {L' : Preconvergence Y}
    (hL' : L'.IsIsotone) : (Preconvergence.continuousConvergence L L').IsIsotone :=
  isIsotone_iff_forall_le.mpr fun _ _ _ _ _ hGF hFf H _ x hHx ↦
    isIsotone_iff_forall_le.mp hL' (Filter.map_mono (Filter.prod_mono_left H hGF)) (hFf H x hHx)
/-- Continuous convergence `continuousConvergence L L'` is a limit convergence whenever `L'` is. -/
theorem IsLimit.continuousConvergence (L : Preconvergence X) {L' : Preconvergence Y}
    (hL' : L'.IsLimit) : (Preconvergence.continuousConvergence L L').IsLimit := by
  rw [isLimit_iff_filter]
  refine ⟨isCentered_iff_forall_pure.mp (isCentered_continuousConvergence L L'),
    isIsotone_iff_forall_le.mp (hL'.1.2.continuousConvergence L),
    fun F G _ _ f hFf hGf H _ x hHx ↦ ?_⟩
  have heq : Filter.map (fun p : ContinuousMap L L' × X ↦ p.1 p.2) ((F ⊔ G) ×ˢ H) =
      Filter.map (fun p : ContinuousMap L L' × X ↦ p.1 p.2) (F ×ˢ H) ⊔
        Filter.map (fun p : ContinuousMap L L' × X ↦ p.1 p.2) (G ×ˢ H) := by
    rw [Filter.sup_prod, Filter.map_sup]
  exact (L'.convergesFilter_congr heq.symm).mp (hL'.2.sup (hFf H x hHx) (hGf H x hHx))

/-- Any preconvergence `M` on `ContinuousMap L L'` making evaluation continuous is finer than
`continuousConvergence L L'`. -/
theorem continuousConvergence_le_of_isContinuous_eval {L : Preconvergence X}
    {L' : Preconvergence Y} {M : Preconvergence (ContinuousMap L L')}
    (hev : IsContinuous (M.prod L) L' (fun p ↦ p.1 p.2)) :
    continuousConvergence L L' ≤ M :=
  le_iff_convergesFilter.mpr fun F _ f hFf H _ x hHx ↦ hev (F := F ×ˢ H) (x := (f, x))
    ⟨(M.convergesFilter_congr (Filter.map_fst_prod F H).symm).mp hFf,
     (L.convergesFilter_congr (Filter.map_snd_prod F H).symm).mp hHx⟩

/-- Under `L'.IsIsotone`, evaluation `(f, x) ↦ f x` is continuous on
`(continuousConvergence L L').prod L`. -/
theorem IsIsotone.isContinuous_eval_continuousConvergence {L : Preconvergence X}
    {L' : Preconvergence Y} (hL' : L'.IsIsotone) :
    IsContinuous ((Preconvergence.continuousConvergence L L').prod L) L' (fun p ↦ p.1 p.2) := by
  rw [isContinuous_iff]; rintro G _ ⟨f, x⟩ ⟨hF, hH⟩
  exact isIsotone_iff_forall_le.mp hL'
    (Filter.map_mono (Filter.tendsto_map.prodMk Filter.tendsto_map))
    (hF (Filter.map Prod.snd G) x hH)

theorem IsIsotone.isContinuous_eval_iff_continuousConvergence_le {L : Preconvergence X}
    {L' : Preconvergence Y} (hL' : L'.IsIsotone) {M : Preconvergence (ContinuousMap L L')} :
    IsContinuous (M.prod L) L' (fun p ↦ p.1 p.2) ↔
      Preconvergence.continuousConvergence L L' ≤ M :=
  ⟨continuousConvergence_le_of_isContinuous_eval, fun hle _ _ _ ⟨hF, hH⟩ ↦
    IsIsotone.isContinuous_eval_continuousConvergence hL' ⟨hle _ inferInstance hF, hH⟩⟩

/-- Non-isotone preconvergence on `Bool` where only the indiscrete filter `⊤` converges. -/
def topOnlyBool : Preconvergence Bool where
  lim K _ := {b : Bool | K = ⊤ ∧ (b = false ∨ b = true)}
theorem topOnlyBool_def :
    topOnlyBool = { lim := fun K _ ↦ {b : Bool | K = ⊤ ∧ (b = false ∨ b = true)} } := rfl
@[simp, grind =] theorem convergesFilter_topOnlyBool_iff (K : Filter Bool) [K.NeBot] (b : Bool) :
    topOnlyBool.ConvergesFilter K b ↔ K = ⊤ := by
  rw [convergesFilter_iff, topOnlyBool_def]; cases b <;> simp

/-- Sharpness witness on `Bool`: without `L'.IsIsotone`, evaluation on
`(continuousConvergence L L').prod L` can fail to be continuous. -/
theorem not_isContinuous_eval_topOnlyBool :
    ¬ IsContinuous ((continuousConvergence topOnlyBool topOnlyBool).prod topOnlyBool)
        topOnlyBool (fun p ↦ p.1 p.2) := by
  intro hev
  have hsup : (pure false ⊔ pure true : Filter Bool) = ⊤ := by
    ext S; simp only [Filter.mem_sup, Filter.mem_pure, Filter.mem_top]
    exact ⟨fun ⟨hf, ht⟩ ↦ eq_univ_of_forall fun b ↦ by cases b <;> assumption,
      fun h ↦ ⟨h ▸ mem_univ _, h ▸ mem_univ _⟩⟩
  let fId : ContinuousMap topOnlyBool topOnlyBool := ContinuousMap.id topOnlyBool
  let fNot : ContinuousMap topOnlyBool topOnlyBool := ⟨Bool.not, by
    rw [isContinuous_iff]; intro K _ b hK; rw [convergesFilter_topOnlyBool_iff] at hK ⊢; subst hK
    rw [← hsup, Filter.map_sup, Filter.map_pure, Filter.map_pure, Bool.not_false, Bool.not_true,
      sup_comm]⟩
  let G := (pure (fId, false) ⊔ pure (fNot, true) :
    Filter (ContinuousMap topOnlyBool topOnlyBool × Bool))
  let ev : ContinuousMap topOnlyBool topOnlyBool × Bool → Bool := fun p ↦ p.1 p.2
  have hfId_le : pure fId ≤ Filter.map Prod.fst G :=
    (Filter.map_pure (f := Prod.fst) (a := (fId, false))).symm.trans_le
      (Filter.map_mono le_sup_left)
  have hF : (continuousConvergence topOnlyBool topOnlyBool).ConvergesFilter
      (Filter.map Prod.fst G) fId := by
    rw [convergesFilter_continuousConvergence_iff]; intro H _ b hHb
    rw [convergesFilter_topOnlyBool_iff] at hHb ⊢; subst hHb; refine top_unique fun S hS ↦ ?_
    obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.mp (Filter.mem_map.mp hS)
    have hfA : fId ∈ A := hfId_le hA
    have hfalse : false ∈ S := @hAB (fId, false) ⟨hfA, Filter.mem_top.mp hB ▸ Set.mem_univ false⟩
    have htrue : true ∈ S := @hAB (fId, true) ⟨hfA, Filter.mem_top.mp hB ▸ Set.mem_univ true⟩
    exact Filter.mem_top.mpr (eq_univ_of_forall fun c ↦ by cases c <;> assumption)
  have hH : topOnlyBool.ConvergesFilter (Filter.map Prod.snd G) false := by
    rw [convergesFilter_topOnlyBool_iff]; simpa only [G, Filter.map_sup, Filter.map_pure] using hsup
  have hout := (convergesFilter_topOnlyBool_iff _ _).mp (hev (F := G) (x := (fId, false)) ⟨hF, hH⟩)
  rw [show Filter.map ev G = pure false by
    simp only [G, Filter.map_sup, Filter.map_pure, ev, fId, fNot, ContinuousMap.id_apply,
      ContinuousMap.coe_mk, Bool.not_true, sup_idem]] at hout
  have hmem : ({false} : Set Bool) ∈ (⊤ : Filter Bool) :=
    hout ▸ mem_pure.mpr (Set.mem_singleton false)
  exact (by decide : true ≠ false)
    (Set.mem_singleton_iff.mp (Filter.mem_top.mp hmem ▸ Set.mem_univ true))

/-- Slice continuity `x ↦ h (z, x)` for `h : ContinuousMap (LZ.prod LX) LY` under
`LZ.IsCentered`. -/
theorem IsCentered.isContinuous_curry_slice {LZ : Preconvergence Z} {LX : Preconvergence X}
    {LY : Preconvergence Y} (hLZ : LZ.IsCentered) (h : ContinuousMap (LZ.prod LX) LY) (z : Z) :
    IsContinuous LX LY (fun x ↦ h (z, x)) := by
  rw [isContinuous_iff]; intro H _ x hHx
  have hprod : (LZ.prod LX).ConvergesFilter (Filter.map (fun x' ↦ (z, x')) H) (z, x) :=
    ⟨(LZ.convergesFilter_congr (by rw [Filter.map_map]; exact Filter.map_const.symm)).mp
       (isCentered_iff_forall_pure.mp hLZ z),
     (LX.convergesFilter_congr (by rw [Filter.map_map]; exact Filter.map_id.symm)).mp hHx⟩
  have heq : Filter.map (⇑h) (Filter.map (fun x' ↦ (z, x')) H) =
      Filter.map (fun x' ↦ h (z, x')) H := by rw [Filter.map_map]; rfl
  exact (LY.convergesFilter_congr heq).mp (h.isContinuous hprod)

/-- Curried continuous map `Z → ContinuousMap LX LY` associated to `h` under `LZ.IsCentered`. -/
def IsCentered.curryContinuousMap {LZ : Preconvergence Z} {LX : Preconvergence X}
    {LY : Preconvergence Y} (hLZ : LZ.IsCentered) (h : ContinuousMap (LZ.prod LX) LY) :
    ContinuousMap LZ (Preconvergence.continuousConvergence LX LY) where
  toFun z := ⟨fun x ↦ h (z, x), hLZ.isContinuous_curry_slice h z⟩
  isContinuous_toFun := by
    rw [isContinuous_iff]; intro F _ z hFz; rw [convergesFilter_continuousConvergence_iff]
    intro H _ x hHx
    have hprod : (LZ.prod LX).ConvergesFilter (F ×ˢ H) (z, x) :=
      ⟨(LZ.convergesFilter_congr (Filter.map_fst_prod F H).symm).mp hFz,
       (LX.convergesFilter_congr (Filter.map_snd_prod F H).symm).mp hHx⟩
    have heq : Filter.map (fun p : ContinuousMap LX LY × X ↦ p.1 p.2)
        (Filter.map (fun z' : Z ↦ (⟨fun x' ↦ h (z', x'),
          hLZ.isContinuous_curry_slice h z'⟩ : ContinuousMap LX LY)) F ×ˢ H) =
        Filter.map (⇑h) (F ×ˢ H) := by rw [Filter.prod_map_left, Filter.map_map]; rfl
    exact (LY.convergesFilter_congr heq.symm).mp (h.isContinuous hprod)
@[simp, grind =] theorem IsCentered.curryContinuousMap_apply {LZ : Preconvergence Z}
    {LX : Preconvergence X} {LY : Preconvergence Y} (hLZ : LZ.IsCentered)
    (h : ContinuousMap (LZ.prod LX) LY) (z : Z) (x : X) :
    hLZ.curryContinuousMap h z x = h (z, x) := rfl

/-- Exponential universal property on `Preconvergence` under `LZ.IsCentered`. -/
theorem IsCentered.existsUnique_continuousMap_curry {LZ : Preconvergence Z}
    {LX : Preconvergence X} {LY : Preconvergence Y} (hLZ : LZ.IsCentered)
    (h : ContinuousMap (LZ.prod LX) LY) :
    ∃! k : ContinuousMap LZ (Preconvergence.continuousConvergence LX LY),
      ∀ (z : Z) (x : X), k z x = h (z, x) :=
  ⟨hLZ.curryContinuousMap h, fun _ _ ↦ rfl, fun k hk ↦ by ext z x; exact hk z x⟩
/-- Limit-space specialization of `IsCentered.existsUnique_continuousMap_curry`. -/
theorem IsLimit.existsUnique_continuousMap_curry {LZ : Preconvergence Z}
    {LX : Preconvergence X} {LY : Preconvergence Y} (hLZ : LZ.IsLimit)
    (h : ContinuousMap (LZ.prod LX) LY) :
    ∃! k : ContinuousMap LZ (Preconvergence.continuousConvergence LX LY),
      ∀ (z : Z) (x : X), k z x = h (z, x) :=
  hLZ.1.1.existsUnique_continuousMap_curry h

/-- Full currying bijection under `LZ.IsCentered` and `LY.IsIsotone`. -/
def continuousMapCurryEquiv (LX : Preconvergence X) {LZ : Preconvergence Z}
    {LY : Preconvergence Y} (hLZ : LZ.IsCentered) (hLY : LY.IsIsotone) :
    ContinuousMap (LZ.prod LX) LY ≃ ContinuousMap LZ (continuousConvergence LX LY) where
  toFun := hLZ.curryContinuousMap
  invFun k := ⟨fun p ↦ k p.1 p.2,
    hLY.isContinuous_eval_continuousConvergence.comp (k.isContinuous.prodMap (IsContinuous.id LX))⟩
  left_inv _ := by ext ⟨z, x⟩; rfl
  right_inv _ := by ext z x; rfl
theorem continuousMapCurryEquiv_def (LX : Preconvergence X) {LZ : Preconvergence Z}
    {LY : Preconvergence Y} (hLZ : LZ.IsCentered) (hLY : LY.IsIsotone) :
    continuousMapCurryEquiv LX hLZ hLY =
      { toFun := hLZ.curryContinuousMap, invFun := (continuousMapCurryEquiv LX hLZ hLY).invFun
        left_inv := (continuousMapCurryEquiv LX hLZ hLY).left_inv
        right_inv := (continuousMapCurryEquiv LX hLZ hLY).right_inv } := rfl
@[simp, grind =] theorem continuousMapCurryEquiv_apply (LX : Preconvergence X)
    {LZ : Preconvergence Z} {LY : Preconvergence Y} (hLZ : LZ.IsCentered) (hLY : LY.IsIsotone)
    (h : ContinuousMap (LZ.prod LX) LY) (z : Z) (x : X) :
    continuousMapCurryEquiv LX hLZ hLY h z x = h (z, x) := rfl
@[simp, grind =] theorem continuousMapCurryEquiv_symm_apply (LX : Preconvergence X)
    {LZ : Preconvergence Z} {LY : Preconvergence Y} (hLZ : LZ.IsCentered) (hLY : LY.IsIsotone)
    (k : ContinuousMap LZ (continuousConvergence LX LY)) (p : Z × X) :
    (continuousMapCurryEquiv LX hLZ hLY).symm k p = k p.1 p.2 := rfl

/-- Continuity of composition `(g, f) ↦ f.comp g` under `LZ.IsIsotone`. -/
theorem IsIsotone.isContinuous_comp_continuousConvergence {LX : Preconvergence X}
    {LY : Preconvergence Y} {LZ : Preconvergence Z} (hLZ : LZ.IsIsotone) :
    IsContinuous ((Preconvergence.continuousConvergence LX LY).prod
      (Preconvergence.continuousConvergence LY LZ))
      (Preconvergence.continuousConvergence LX LZ) (fun p ↦ p.2.comp p.1) := by
  rw [isContinuous_iff]; rintro G _ ⟨g, f⟩ ⟨hG₁, hG₂⟩
  rw [convergesFilter_continuousConvergence_iff]; intro H _ x hHx
  exact isIsotone_iff_forall_le.mp hLZ
    (filter_eval_comp_le (fun q : ContinuousMap LX LY × X ↦ q.1 q.2)
      (fun q : ContinuousMap LY LZ × Y ↦ q.1 q.2) (fun q : ContinuousMap LX LZ × X ↦ q.1 q.2)
      (fun p : ContinuousMap LX LY × ContinuousMap LY LZ ↦ p.2.comp p.1) (fun _ _ _ ↦ rfl) G H)
    (hG₂ _ (g x) (hG₁ H x hHx))
end Preconvergence

namespace ConvergenceSpace
open _root_.ConvergenceSpace
open _root_.ConvergenceSpace (ContinuousMap)
variable {X : Type u} {Y : Type v} {Z : Type w}
variable [ConvergenceSpace X] [ConvergenceSpace Y] [ConvergenceSpace Z]

theorem isContinuous_eval_iff_converges_imp (C : ConvergenceSpace (ContinuousMap X Y)) :
    @IsContinuous (ContinuousMap X Y × X) Y (@instConvergenceSpaceProd _ _ C _) _
      (fun p ↦ p.1 p.2) ↔
      ∀ (𝔉 : Filter (ContinuousMap X Y)) (f : ContinuousMap X Y),
        @Converges _ C 𝔉 f → @Converges _ instConvergenceSpaceContinuousMap 𝔉 f := by
  refine ⟨fun hev 𝔉 f h𝔉 𝔵 x h𝔵 ↦ hev (𝔉 ×ˢ 𝔵) (f, x)
    (Set.mem_ofPred.mpr ⟨@Converges.of_le _ C _ _ _ h𝔉 Filter.tendsto_fst,
      h𝔵.of_le Filter.tendsto_snd⟩), fun himp 𝔴 ⟨f, x⟩ h𝔴 ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := Set.mem_ofPred.mp h𝔴
  have h1 : @Converges (ContinuousMap X Y) instConvergenceSpaceContinuousMap
      (Filter.map Prod.fst 𝔴) f := himp (Filter.map Prod.fst 𝔴) f h₁
  exact @isContinuous_eval X Y _ _ (Filter.map (fun p : ContinuousMap X Y × X ↦ (p.2, p.1)) 𝔴)
    (f, x).swap ⟨h₂, h1⟩

/-- Exponential universal property on `ConvergenceSpace`. -/
theorem existsUnique_continuousMap_curry (h : ContinuousMap (Z × X) Y) :
    ∃! k : ContinuousMap Z (ContinuousMap X Y), ∀ (z : Z) (x : X), k z x = h (z, x) := by
  have hswap : IsContinuous (fun p : X × Z ↦ h (p.2, p.1)) :=
    h.isContinuous.comp (isContinuous_snd.prodMk isContinuous_fst)
  exact ⟨⟨_, isContinuous_curry hswap⟩, fun _ _ ↦ rfl, fun k hk ↦ by ext z x; exact hk z x⟩

/-- Continuity of composition `(g, f) ↦ f.comp g` on `ConvergenceSpace.ContinuousMap`. -/
theorem isContinuous_comp_continuousMap :
    IsContinuous (fun p : ContinuousMap X Y × ContinuousMap Y Z ↦ p.2.comp p.1) :=
  fun 𝔴 ⟨g, _⟩ ⟨h₁, h₂⟩ ↦ (converges_continuousMap_iff _ _).mpr fun 𝔵 x h𝔵 ↦
    (h₂ _ (g x) (h₁ 𝔵 x h𝔵)).of_le
      (filter_eval_comp_le (fun q : ContinuousMap X Y × X ↦ q.1 q.2)
        (fun q : ContinuousMap Y Z × Y ↦ q.1 q.2) (fun q : ContinuousMap X Z × X ↦ q.1 q.2)
        (fun p : ContinuousMap X Y × ContinuousMap Y Z ↦ p.2.comp p.1) (fun _ _ _ ↦ rfl) 𝔴 𝔵)
end ConvergenceSpace
end ContinuousConvergence

/-! ### Section 2.4: Topological Notions, Adherence, Covers, and Compactness -/

section TopologicalNotionsAndCompactness
universe u v

namespace Topology
theorem mem_closure_iff_nhds_meshes {X : Type*} [TopologicalSpace X] {S : Set X} {x : X} :
    x ∈ closure S ↔ Filter.Meshes (𝓝 x) S := by rw [mem_closure_iff_nhds, Filter.meshes_iff]
end Topology

namespace Preconvergence
variable {X : Type u} {Y : Type v}

@[simp] theorem adherence_ofTopologicalSpace [TopologicalSpace X] (S : Set X) :
    (ofTopologicalSpace X).adherence S = closure S := by
  ext x; rw [mem_adherence_iff, Topology.mem_closure_iff_nhds_meshes]
  exact ⟨fun ⟨_, _, hm, hFx⟩ _ hV ↦ hm (hFx hV),
    fun hm ↦ ⟨𝓝 x, inferInstance, hm,
      (convergesFilter_ofTopologicalSpace_iff (𝓝 x) x).mpr le_rfl⟩⟩
/-- In a centered preconvergence space, `S ⊆ L.adherence S`. -/
theorem IsCentered.subset_adherence {L : Preconvergence X} (hL : L.IsCentered) (S : Set X) :
    S ⊆ L.adherence S :=
  fun x hx ↦ ⟨pure x, inferInstance, fun _ hA ↦ ⟨x, mem_pure.mp hA, hx⟩,
    isCentered_iff_forall_pure.mp hL x⟩
@[simp] theorem adherence_empty_preconvergence (X : Type u) (S : Set X) :
    (empty X).adherence S = ∅ := eq_empty_iff_forall_notMem.mpr fun _ ⟨_, _, _, h⟩ ↦ h
@[simp] theorem adherence_empty (L : Preconvergence X) : L.adherence ∅ = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun _ ⟨_, _, hm, _⟩ ↦
    let ⟨_, _, hx⟩ := hm Filter.univ_mem; False.elim hx

theorem IsIsotone.mem_adherence_iff_exists_net {L : Preconvergence X} (hL : L.IsIsotone)
    {S : Set X} {x : X} :
    x ∈ L.adherence S ↔ ∃ φ : Net ↥S, L.ConvergesNet (Subtype.val ∘ φ.toFun) x := by
  rw [mem_adherence_iff]
  refine ⟨fun ⟨F, hF, hm, hFx⟩ ↦ ?_, fun ⟨φ, hφ⟩ ↦ ⟨inducedNetFilter (Subtype.val ∘ φ.toFun),
    inferInstance, fun A hA ↦ ?_, hφ⟩⟩
  · let _ := hF
    have hnb : (Filter.comap Subtype.val F).NeBot :=
      Filter.comap_neBot_of_preimage_nonempty fun A hA ↦
        let ⟨y, hyA, hyS⟩ := hm hA; ⟨⟨y, hyS⟩, hyA⟩
    refine ⟨@Net.ofFilter ↥S (Filter.comap Subtype.val F) hnb, ?_⟩; rw [convergesNet_iff]
    exact isIsotone_iff_forall_le.mp hL (by
      rw [inducedNetFilter_comp, ← Net.inducedFilter_def,
        @Net.inducedFilter_ofFilter ↥S _ hnb]; exact Filter.map_comap_le) hFx
  · obtain ⟨d, hd⟩ := mem_inducedNetFilter_iff.mp hA
    exact ⟨(φ.toFun d).1, hd d le_rfl, (φ.toFun d).2⟩

/-- Monotonicity of `inherence` under set inclusion. -/
theorem inherence_mono (L : Preconvergence X) {A B : Set X} (hAB : A ⊆ B) :
    L.inherence A ⊆ L.inherence B :=
  fun _ hx F _ hFx ↦ Filter.mem_of_superset (hx F hFx) hAB
/-- Monotonicity of `adherence` under set inclusion. -/
theorem adherence_mono (L : Preconvergence X) {A B : Set X} (hAB : A ⊆ B) :
    L.adherence A ⊆ L.adherence B :=
  fun _ ⟨F, hF, hm, hFx⟩ ↦ ⟨F, hF, fun _ hC ↦ (hm hC).mono (inter_subset_inter_right _ hAB), hFx⟩
@[simp] theorem adherence_union (L : Preconvergence X) (A B : Set X) :
    L.adherence (A ∪ B) = L.adherence A ∪ L.adherence B := by
  refine Subset.antisymm (fun x ⟨F, hF, hm, hFx⟩ ↦ ?_)
    (union_subset (L.adherence_mono subset_union_left) (L.adherence_mono subset_union_right))
  let _ := hF; by_contra hnot; rw [Set.mem_union, not_or] at hnot; obtain ⟨hnA, hnB⟩ := hnot
  have h1 : ¬ Filter.Meshes F A := fun hA ↦ hnA ⟨F, hF, hA, hFx⟩
  have h2 : ¬ Filter.Meshes F B := fun hB ↦ hnB ⟨F, hF, hB, hFx⟩
  rw [Filter.meshes_iff] at h1 h2; push Not at h1 h2
  obtain ⟨F₁, hF₁, he₁⟩ := h1; obtain ⟨F₂, hF₂, he₂⟩ := h2
  obtain ⟨y, ⟨hy₁, hy₂⟩, hyAB⟩ := hm (Filter.inter_mem hF₁ hF₂)
  rcases hyAB with hyA | hyB <;>
    [exact Set.notMem_empty y (he₁ ▸ ⟨hy₁, hyA⟩); exact Set.notMem_empty y (he₂ ▸ ⟨hy₂, hyB⟩)]
@[simp] theorem inherence_inter (L : Preconvergence X) (A B : Set X) :
    L.inherence (A ∩ B) = L.inherence A ∩ L.inherence B := by
  ext x; simp only [mem_inherence_iff, Set.mem_inter_iff]
  exact ⟨fun h ↦ ⟨fun F _ hFx ↦ Filter.mem_of_superset (h F hFx) inter_subset_left,
      fun F _ hFx ↦ Filter.mem_of_superset (h F hFx) inter_subset_right⟩,
    fun ⟨hA, hB⟩ F _ hFx ↦ Filter.inter_mem (hA F hFx) (hB F hFx)⟩

/-- Complement duality `L.inherence Sᶜ = (L.adherence S)ᶜ`. -/
theorem inherence_compl (L : Preconvergence X) (S : Set X) :
    L.inherence Sᶜ = (L.adherence S)ᶜ := by
  ext x; simp only [mem_inherence_iff, Set.mem_compl_iff, mem_adherence_iff, not_exists, not_and]
  refine ⟨fun h F _ hm hFx ↦ let ⟨_, hySc, hyS⟩ := hm (h F hFx); hySc hyS, fun h F hF hFx ↦ ?_⟩
  by_contra hSc; refine h F hF (fun A hAF ↦ ?_) hFx
  by_contra hemp; exact hSc (Filter.mem_of_superset hAF fun y hyA hyS ↦ hemp ⟨y, hyA, hyS⟩)
theorem isClosed_iff_adherence_subset (L : Preconvergence X) {S : Set X} :
    L.IsClosed S ↔ L.adherence S ⊆ S := by
  rw [isClosed_iff, isOpen_iff, inherence_compl, compl_subset_compl]
theorem IsCentered.isClosed_iff_adherence_eq {L : Preconvergence X} (hL : L.IsCentered)
    {S : Set X} : L.IsClosed S ↔ L.adherence S = S := by
  rw [L.isClosed_iff_adherence_subset]
  exact ⟨fun h ↦ Subset.antisymm h (hL.subset_adherence S), fun h ↦ h.le⟩
theorem IsIsotone.isClosed_iff_forall_net {L : Preconvergence X} (hL : L.IsIsotone) {S : Set X} :
    L.IsClosed S ↔ ∀ (φ : Net ↥S) (x : X), L.ConvergesNet (Subtype.val ∘ φ.toFun) x → x ∈ S := by
  rw [L.isClosed_iff_adherence_subset, Set.subset_def]
  simp only [hL.mem_adherence_iff_exists_net, forall_exists_index]
  exact ⟨fun h φ x hφ ↦ h x φ hφ, fun h x φ hφ ↦ h φ x hφ⟩

theorem isCompact_iff_forall_filter_exists_le {L : Preconvergence X} :
    L.IsCompact ↔ ∀ (F : Filter X) [F.NeBot],
      ∃ (G : Filter X) (hG : G.NeBot) (x : X), G ≤ F ∧ @ConvergesFilter X L G hG x := by
  rw [isCompact_iff]; refine ⟨fun h F hF ↦ ?_, fun h φ ↦ ?_⟩
  · obtain ⟨ψ, x, hsub, hψ⟩ := h (@Net.ofFilter X F hF)
    refine ⟨ψ.inducedFilter, inferInstance, x, ?_, hψ⟩
    have hle := isAASubnet_iff_le.mp hsub
    rwa [← Net.inducedFilter_def, ← Net.inducedFilter_def, @Net.inducedFilter_ofFilter X F hF]
      at hle
  · obtain ⟨G, hG, x, hGF, hGx⟩ := h φ.inducedFilter
    refine ⟨@Net.ofFilter X G hG, x, ?_, (L.convergesNet_ofFilter_iff G x).mpr hGx⟩
    rw [isAASubnet_iff_le, ← Net.inducedFilter_def, ← Net.inducedFilter_def,
      @Net.inducedFilter_ofFilter X G hG]; exact hGF
theorem isCompact_iff_forall_ultrafilter {L : Preconvergence X} :
    L.IsCompact ↔ ∀ U : Ultrafilter X, ∃ x : X, L.ConvergesFilter (U : Filter X) x := by
  rw [isCompact_iff_forall_filter_exists_le]; refine ⟨fun h U ↦ ?_, fun h F _ ↦ ?_⟩
  · obtain ⟨G, hG, x, hGU, hGx⟩ := h (U : Filter X)
    have heq : G = (U : Filter X) := le_antisymm hGU fun A hAG ↦ by
      by_contra hAU; exact hG.ne (Filter.empty_mem_iff_bot.mp
        (by simpa using Filter.inter_mem hAG (hGU (Ultrafilter.compl_mem_iff_notMem.mpr hAU))))
    exact ⟨x, (@convergesFilter_congr X L G (U : Filter X) hG inferInstance heq x).mp hGx⟩
  · obtain ⟨x, hx⟩ := h (Ultrafilter.of F); exact ⟨_, inferInstance, x, Ultrafilter.of_le F, hx⟩

theorem isLocalConvergenceCover_iff_forall_net (L : Preconvergence X) {𝒞 : Set (Set X)} {x : X} :
    L.isLocalConvergenceCover 𝒞 x ↔
      ∀ φ : Net X, L.ConvergesNet φ.toFun x → ∃ C ∈ 𝒞, C ∈ φ.inducedFilter := by
  rw [isLocalConvergenceCover_iff]
  refine ⟨fun h φ hφ ↦ h φ.inducedFilter hφ, fun h F hF hFx ↦ ?_⟩
  obtain ⟨C, hC, hmem⟩ := h (@Net.ofFilter X F hF) ((L.convergesNet_ofFilter_iff F x).mpr hFx)
  refine ⟨C, hC, ?_⟩; rwa [@Net.inducedFilter_ofFilter X F hF] at hmem
theorem isConvergenceCover_iff_forall_net (L : Preconvergence X) {𝒞 : Set (Set X)} :
    L.isConvergenceCover 𝒞 ↔
      ∀ (x : X) (φ : Net X), L.ConvergesNet φ.toFun x → ∃ C ∈ 𝒞, C ∈ φ.inducedFilter := by
  rw [isConvergenceCover_iff]; exact forall_congr' fun _ ↦ L.isLocalConvergenceCover_iff_forall_net
/-- In a centered preconvergence space, every convergence cover covers `X`. -/
theorem IsCentered.sUnion_eq_univ_of_isConvergenceCover {L : Preconvergence X} (hL : L.IsCentered)
    {𝒞 : Set (Set X)} (h𝒞 : L.isConvergenceCover 𝒞) : ⋃₀ 𝒞 = Set.univ :=
  eq_univ_iff_forall.mpr fun x ↦
    let ⟨C, hC, hxC⟩ := h𝒞 x (pure x) (isCentered_iff_forall_pure.mp hL x)
    ⟨C, hC, mem_pure.mp hxC⟩
/-- Without centeredness, `∅` is a convergence cover of `empty X`. -/
theorem isConvergenceCover_empty_preconvergence_empty (X : Type u) :
    (empty X).isConvergenceCover ∅ := fun _ _ _ h ↦ False.elim h
/-- Pullback of a convergence cover along a continuous map is a convergence cover. -/
theorem IsContinuous.isConvergenceCover_preimage {L : Preconvergence X} {L' : Preconvergence Y}
    {f : X → Y} (hf : IsContinuous L L' f) {𝒞 : Set (Set Y)} (h𝒞 : L'.isConvergenceCover 𝒞) :
    L.isConvergenceCover ((fun C : Set Y ↦ f ⁻¹' C) '' 𝒞) :=
  fun x F _ hFx ↦ let ⟨C, hC, hCF⟩ := h𝒞 (f x) (Filter.map f F) (hf hFx)
    ⟨f ⁻¹' C, ⟨C, hC, rfl⟩, Filter.mem_map.mp hCF⟩

theorem IsIsotone.isCompact_iff_forall_isConvergenceCover_exists_finset {L : Preconvergence X}
    (hL : L.IsIsotone) :
    L.IsCompact ↔ ∀ 𝒞 : Set (Set X), L.isConvergenceCover 𝒞 →
      ∃ s : Finset (Set X), (↑s : Set (Set X)) ⊆ 𝒞 ∧ ⋃ C ∈ s, C = Set.univ := by
  classical
  rw [isCompact_iff_forall_ultrafilter]; refine ⟨fun hcomp 𝒞 h𝒞 ↦ ?_, fun hcov U ↦ ?_⟩
  · by_cases hemp : IsEmpty X
    · exact ⟨∅, by simp, by simp [Set.eq_empty_of_isEmpty (Set.univ : Set X)]⟩
    · have _ : Nonempty X := not_isEmpty_iff.mp hemp; by_contra hno
      have hfip : Filter.HasFiniteIntersectionProperty (compl '' 𝒞) :=
        Filter.hasFiniteIntersectionProperty_iff.mpr fun t ht ↦ by
          by_contra hinter; rw [Set.not_nonempty_iff_eq_empty] at hinter
          refine hno ⟨t.image compl, fun B hB ↦ ?_, ?_⟩
          · obtain ⟨A, hAt, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hB)
            obtain ⟨C, hC𝒞, rfl⟩ := ht hAt; rwa [compl_compl]
          · rw [Finset.set_biUnion_finset_image, ← compl_iInter₂, hinter, compl_empty]
      obtain ⟨U, hU⟩ := hfip.exists_ultrafilter
      obtain ⟨x, hx⟩ := hcomp U; obtain ⟨C, hC𝒞, hCU⟩ := h𝒞 x (U : Filter X) hx
      exact (U : Filter X).neBot_iff.mp inferInstance (Filter.empty_mem_iff_bot.mp
        (by simpa using Filter.inter_mem hCU (hU ⟨C, hC𝒞, rfl⟩)))
  · by_contra hnot; push Not at hnot
    let 𝒞 : Set (Set X) := compl '' (U : Filter X).sets
    have h𝒞 : L.isConvergenceCover 𝒞 := fun x F _ hFx ↦ by
      have hnotle : ¬ ((U : Filter X) ≤ F) :=
        fun hUF ↦ hnot x (isIsotone_iff_forall_le.mp hL hUF hFx)
      obtain ⟨A, hAF, hAU⟩ : ∃ A ∈ F, A ∉ U := by
        by_contra hall; push Not at hall; exact hnotle fun A hA ↦ hall A hA
      exact ⟨A, ⟨Aᶜ, Ultrafilter.compl_mem_iff_notMem.mpr hAU, compl_compl A⟩, hAF⟩
    obtain ⟨s, hs𝒞, hunion⟩ := hcov 𝒞 h𝒞
    have hinter : (⋂ C ∈ s, Cᶜ) ∈ (U : Filter X) :=
      (Filter.biInter_finset_mem s).mpr fun C hCs ↦ by
        obtain ⟨B, hBU, rfl⟩ := hs𝒞 hCs; rwa [compl_compl]
    rw [← compl_iUnion₂, hunion, compl_univ] at hinter
    exact (U : Filter X).neBot_iff.mp inferInstance (Filter.empty_mem_iff_bot.mp hinter)
theorem IsConvergence.isCompact_iff_forall_isConvergenceCover_exists_finset {L : Preconvergence X}
    (hL : L.IsConvergence) :
    L.IsCompact ↔ ∀ 𝒞 : Set (Set X), L.isConvergenceCover 𝒞 →
      ∃ s : Finset (Set X), (↑s : Set (Set X)) ⊆ 𝒞 ∧ ⋃ C ∈ s, C = Set.univ :=
  hL.2.isCompact_iff_forall_isConvergenceCover_exists_finset

/-- Surjective continuous images of compact preconvergence spaces are compact across arbitrary
universes. -/
theorem IsCompact.of_surjective {LX : Preconvergence X} {LY : Preconvergence Y} {f : X → Y}
    (hX : LX.IsCompact) (hf : IsContinuous LX LY f) (hsurj : Function.Surjective f) :
    LY.IsCompact := by
  rw [isCompact_iff_forall_ultrafilter] at hX ⊢; intro V
  have hnb : (Filter.comap f (V : Filter Y)).NeBot :=
    Filter.comap_neBot_of_preimage_nonempty fun B hBV ↦
      let ⟨y, hyB⟩ := Filter.nonempty_of_mem hBV
      let ⟨x, hxy⟩ := hsurj y; ⟨x, by simpa only [Set.mem_preimage, hxy] using hyB⟩
  let U : Ultrafilter X := Ultrafilter.of (Filter.comap f (V : Filter Y))
  obtain ⟨x, hx⟩ := hX U
  have hle : Filter.map f (U : Filter X) ≤ (V : Filter Y) :=
    Filter.map_le_iff_le_comap.mpr (Ultrafilter.of_le _)
  have heq : Filter.map f (U : Filter X) = (V : Filter Y) := le_antisymm hle fun B hB ↦ by
    by_contra hBV; exact (Filter.map_neBot (f := U) (m := f)).ne (Filter.empty_mem_iff_bot.mp
      (by simpa using Filter.inter_mem hB (hle (Ultrafilter.compl_mem_iff_notMem.mpr hBV))))
  exact ⟨f x, (LY.convergesFilter_congr heq).mp (hf hx)⟩
end Preconvergence

namespace Topology
theorem compactSpace_iff_isCompact_ofTopologicalSpace {X : Type u} [TopologicalSpace X] :
    CompactSpace X ↔ (Preconvergence.ofTopologicalSpace X).IsCompact := by
  rw [compactSpace_iff_forall_ultrafilter_le_nhds, Preconvergence.isCompact_iff_forall_ultrafilter]
  simp only [Preconvergence.convergesFilter_ofTopologicalSpace_iff]
end Topology

namespace ConvergenceSpace
open _root_.ConvergenceSpace
open _root_.ConvergenceSpace (ContinuousMap)
variable {X : Type u} {Y : Type v} [ConvergenceSpace X] [ConvergenceSpace Y]

/-- In a `ConvergenceSpace`, `S ⊆ adherence S`. -/
theorem subset_adherence (S : Set X) : S ⊆ adherence S :=
  (Preconvergence.isLimit_ofConvergenceSpace X).1.1.subset_adherence S
/-- In a `ConvergenceSpace`, `inherence S ⊆ S`. -/
theorem inherence_subset (S : Set X) : inherence S ⊆ S :=
  (Preconvergence.isLimit_ofConvergenceSpace X).1.1.inherence_subset S
theorem mem_adherence_iff_exists_net {S : Set X} {x : X} :
    x ∈ adherence S ↔ ∃ φ : Net ↥S, Converges (inducedNetFilter (Subtype.val ∘ φ.toFun)) x :=
  (Preconvergence.isLimit_ofConvergenceSpace X).1.2.mem_adherence_iff_exists_net
/-- Monotonicity of `ConvergenceSpace.inherence`. -/
theorem inherence_mono {A B : Set X} (hAB : A ⊆ B) : inherence A ⊆ inherence B :=
  (Preconvergence.ofConvergenceSpace X).inherence_mono hAB
/-- Monotonicity of `ConvergenceSpace.adherence`. -/
theorem adherence_mono {A B : Set X} (hAB : A ⊆ B) : adherence A ⊆ adherence B :=
  (Preconvergence.ofConvergenceSpace X).adherence_mono hAB
@[simp] theorem adherence_union (A B : Set X) : adherence (A ∪ B) = adherence A ∪ adherence B :=
  (Preconvergence.ofConvergenceSpace X).adherence_union A B
@[simp] theorem inherence_inter (A B : Set X) : inherence (A ∩ B) = inherence A ∩ inherence B :=
  (Preconvergence.ofConvergenceSpace X).inherence_inter A B
theorem isClosed_iff_adherence_subset {S : Set X} : IsClosed S ↔ adherence S ⊆ S :=
  (Preconvergence.ofConvergenceSpace X).isClosed_iff_adherence_subset
theorem isClosed_iff_forall_net {S : Set X} :
    IsClosed S ↔ ∀ (φ : Net ↥S) (x : X),
      Converges (inducedNetFilter (Subtype.val ∘ φ.toFun)) x → x ∈ S :=
  (Preconvergence.isLimit_ofConvergenceSpace X).1.2.isClosed_iff_forall_net
theorem isCompact_iff_forall_filter_exists_le :
    IsCompact X ↔ ∀ (F : Filter X) [F.NeBot],
      ∃ (G : Filter X), G.NeBot ∧ ∃ x : X, G ≤ F ∧ Converges G x := by
  rw [isCompact_def, Preconvergence.isCompact_iff_forall_filter_exists_le]
  exact forall_congr' fun _ ↦ forall_congr' fun _ ↦ exists_congr fun _ ↦
    ⟨fun ⟨hG, x, hle, hc⟩ ↦ ⟨hG, x, hle, hc⟩, fun ⟨hG, x, hle, hc⟩ ↦ ⟨hG, x, hle, hc⟩⟩
theorem isCompact_iff_forall_ultrafilter :
    IsCompact X ↔ ∀ U : Ultrafilter X, ∃ x : X, Converges (U : Filter X) x :=
  Preconvergence.isCompact_iff_forall_ultrafilter
/-- Every convergence cover of a `ConvergenceSpace` covers `X`. -/
theorem sUnion_eq_univ_of_isConvergenceCover {𝒞 : Set (Set X)} (h𝒞 : isConvergenceCover 𝒞) :
    ⋃₀ 𝒞 = Set.univ :=
  (Preconvergence.isLimit_ofConvergenceSpace X).1.1.sUnion_eq_univ_of_isConvergenceCover h𝒞
/-- Pullback of a convergence cover along a continuous map of convergence spaces. -/
theorem IsContinuous.isConvergenceCover_preimage {f : X → Y} (hf : IsContinuous f)
    {𝒞 : Set (Set Y)} (h𝒞 : isConvergenceCover 𝒞) :
    isConvergenceCover ((fun C : Set Y ↦ f ⁻¹' C) '' 𝒞) :=
  (Preconvergence.isContinuous_ofConvergenceSpace_iff.mpr hf).isConvergenceCover_preimage h𝒞
theorem isCompact_iff_forall_isConvergenceCover_exists_finset :
    IsCompact X ↔ ∀ 𝒞 : Set (Set X), isConvergenceCover 𝒞 →
      ∃ s : Finset (Set X), (↑s : Set (Set X)) ⊆ 𝒞 ∧ ⋃ C ∈ s, C = Set.univ :=
  (Preconvergence.isLimit_ofConvergenceSpace
    X).1.2.isCompact_iff_forall_isConvergenceCover_exists_finset
theorem compactSpace_iff_isCompact_ofTopologicalSpace {T : Type u} [TopologicalSpace T] :
    CompactSpace T ↔ @IsCompact T (ofTopologicalSpace T) := by
  rw [Topology.compactSpace_iff_isCompact_ofTopologicalSpace, isCompact_def,
    Preconvergence.ofConvergenceSpace_ofTopologicalSpace]
/-- Surjective continuous images of compact convergence spaces are compact across arbitrary
universes. -/
theorem IsCompact.of_surjective {f : X → Y} (hX : IsCompact X) (hf : IsContinuous f)
    (hsurj : Function.Surjective f) : IsCompact Y :=
  Preconvergence.IsCompact.of_surjective hX
    (Preconvergence.isContinuous_ofConvergenceSpace_iff.mpr hf) hsurj
end ConvergenceSpace
end TopologicalNotionsAndCompactness

end Papers.arxiv_2412_11011
