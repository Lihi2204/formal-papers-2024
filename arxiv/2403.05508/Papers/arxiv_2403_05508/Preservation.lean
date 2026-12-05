module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mbekezeli Nxumalo, "On maximal nowhere
   dense sublocales", arXiv:2403.05508, https://arxiv.org/abs/2403.05508. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_05508.HomogeneousMaximalNowhereDense
public import Papers.arxiv_2403_05508.InaccessibleSublocales
public import Papers.arxiv_2403_05508.LocalicMaps

/-!
# Preservation and Reflection under Localic Maps

Preservation and reflection of maximal nowhere dense, weakly homogeneous and homogeneous maximal
nowhere dense, and inaccessible and almost inaccessible sublocales along localic maps under
standard Lean axioms for Mbekezeli Nxumalo, *On maximal nowhere dense sublocales*
(`arXiv:2403.05508v1`).

## Main declarations

- `Papers.«arxiv-2403.05508».LocalicMap.IsWeaklyOpen.preimage_isNowhereDenseSublocale`,
  `Papers.«arxiv-2403.05508».LocalicMap.PreservesDense.image_isNowhereDenseSublocale`,
  `Papers.«arxiv-2403.05508».LocalicMap.preimage_closure_isMaximalNowhereDense`,
  `Papers.«arxiv-2403.05508».LocalicMap.preimage_isMaximalNowhereDense_of_isClosedSublocale`,
  `Papers.«arxiv-2403.05508».LocalicMap.IsOpen.preimage_isMaximalNowhereDense_of_surjective`,
  `Papers.«arxiv-2403.05508».boolToFinThreeLocalicMap_counterexample`,
  `Papers.«arxiv-2403.05508».finFourToProdLocalicMap_counterexample`: reflection of nowhere
  dense and maximal nowhere dense sublocales along localic preimages and counterexamples on
  `Bool → Fin 3` and `Fin 4 → Fin 4 × Fin 3`.
- `Papers.«arxiv-2403.05508».terminalLocalicMap`,
  `Papers.«arxiv-2403.05508».isOpen_terminalLocalicMap`,
  `Papers.«arxiv-2403.05508».not_preservesDense_terminalLocalicMap_of_not_isBooleanFrame`,
  `Papers.«arxiv-2403.05508».terminalLocalicMap_fin_three_open_not_preservesDense`: openness of
  the terminal localic map `L → Bool` and failure of dense-element preservation on non-Boolean
  frames.
- `Papers.«arxiv-2403.05508».LocalicMap.IsOpen.image_isMaximalNowhereDense`,
  `Papers.«arxiv-2403.05508».LocalicMap.IsOpen.image_and_preimage_isMaximalNowhereDense`:
  preservation and surjective reflection of maximal nowhere dense sublocales under open
  dense-preserving localic maps.
- `Papers.«arxiv-2403.05508».LocalicMap.IsOpen.image_isWeaklyHomogeneousMaximalNowhereDense`,
  `Papers.«arxiv-2403.05508».LocalicMap.IsOpen.preimage_isWeaklyHomogeneousMaximalNowhereDense`,
  `Papers.«arxiv-2403.05508».LocalicMap.IsOpen.preimage_isHomogeneousMaximalNowhereDense`,
  `Papers.«arxiv-2403.05508».LocalicMap.IsOpen.image_isHomogeneousMaximalNowhereDense`,
  `Papers.«arxiv-2403.05508».finThreeToFinFourLocalicMap_counterexample`: unconditional
  preservation of weakly homogeneous maximal nowhere density, unconditional injective reflection
  of weakly homogeneous and homogeneous maximal nowhere density, and the closedness requirement
  for homogeneous direct images.
- `Papers.«arxiv-2403.05508».LocalicMap.IsOpen.image_isInaccessibleSublocale`,
  `Papers.«arxiv-2403.05508».LocalicMap.IsOpen.image_isAlmostInaccessibleSublocale`,
  `Papers.«arxiv-2403.05508».LocalicMap.preimage_isInaccessibleSublocale`,
  `Papers.«arxiv-2403.05508».LocalicMap.IsOpen.preimage_isAlmostInaccessibleSublocale`,
  `Papers.«arxiv-2403.05508».upperBoolProd_not_preimage_isInaccessibleSublocale`: preservation
  and reflection of inaccessible and almost inaccessible sublocales and the Alexandroff
  `Bool × Bool` $T_D$-space counterexample.

## Source correspondence

- Section 6 (`Preservation of maximal nowhere density`, lines 930–1068) of
  `main.tex` (`arXiv:2403.05508v1`): Proposition 6.1
  (`\label{mapmnd}`), Observation 6.2 (`\label{obsopen}`), Proposition 6.3 (`\label{smndmap}`),
  Corollary 6.4, Proposition 6.5 (`\label{hmndpresereflec}`), Observation 6.6, Proposition 6.7
  (`\label{inaccmap}`), and Proposition 6.8 (`\label{inacclocalicmap}`).

## Formalization notes

1. In Proposition 6.1 (`\label{mapmnd}`, lines 934–940) and the reflection half of Corollary 6.4
   (lines 965–967), the proof assumes $f(f^*(\bigwedge N)) = \bigwedge N$ when passing from
   $b \le f^*(\bigwedge N)$ to $f(b) \le \bigwedge N$ and identifies $f_{-1}[N]$ with
   $f_{-1}[\overline{N}]$: without surjectivity (or $f(f^*(\bigwedge N)) = \bigwedge N$), open
   injective dense-preserving localic maps refute reflection both via void preimage on
   `Bool → Fin 3` (`boolToFinThreeLocalicMap_counterexample`) and via non-void closed nowhere
   dense preimage on `Fin 4 → Fin 4 × Fin 3` (`finFourToProdLocalicMap_counterexample`). Note
   that Proposition 6.5(2) holds unconditionally as stated without relying on unguarded
   Proposition 6.1 (`LocalicMap.IsOpen.preimage_isWeaklyHomogeneousMaximalNowhereDense`,
   `LocalicMap.IsOpen.preimage_isHomogeneousMaximalNowhereDense`).
2. In Proposition 6.8(2) (`\label{inacclocalicmap}`, line 1047), the statement displays
   $\mathcal{S}_{\mathrm{Inac}}(f_{-1}[T])$ in place of the proof's actual conclusion
   $\mathcal{S}_{\mathrm{Ainac}}(f_{-1}[T])$ (line 1066); the literal strengthening to
   inaccessibility fails even for the identity localic map on the open-set frame of `Bool × Bool`
   with the Alexandroff upper-set $T_D$-topology
   (`upperBoolProd_not_preimage_isInaccessibleSublocale`).
-/

public section

namespace Papers.arxiv_2403_05508

/-! ### Identity, closedness, injectivity, and nowhere-dense transport on `LocalicMap` -/

section LocalicMapPreliminaries

namespace LocalicMap

section SingleFrame

/-- The identity localic map on a frame `L`, associated to `FrameHom.id L`. -/
def id (L : Type*) [Order.Frame L] : LocalicMap L L := ⟨FrameHom.id L⟩

variable {L : Type*} [Order.Frame L]

@[simp]
theorem frameHom_id : (LocalicMap.id L).frameHom = FrameHom.id L := by rfl

@[simp]
theorem id_apply (a : L) : LocalicMap.id L a = a :=
  le_antisymm ((LocalicMap.id L).frameHom_apply_le a) ((LocalicMap.id L).le_apply_frameHom a)

@[simp]
theorem image_id (S : Sublocale L) : (LocalicMap.id L).image S = S := by
  ext a
  simp

@[simp]
theorem preimage_id (T : Sublocale L) : (LocalicMap.id L).preimage T = T :=
  le_antisymm
    (fun a ha ↦ by simpa using (LocalicMap.id L).preimage_subset T ha)
    (((LocalicMap.id L).image_le_iff_le_preimage).mp (by simp))

/-- The identity localic map is open. -/
theorem isOpen_id : (LocalicMap.id L).IsOpen :=
  isOpen_iff.mpr fun U hU ↦ by rwa [image_id]

/-- The identity localic map preserves dense elements. -/
theorem preservesDense_id : (LocalicMap.id L).PreservesDense :=
  preservesDense_iff.mpr fun a ha ↦ by rwa [id_apply]

/-- The identity localic map is weakly open. -/
theorem isWeaklyOpen_id : (LocalicMap.id L).IsWeaklyOpen := isOpen_id.isWeaklyOpen

end SingleFrame

section TwoFrames

variable {L M : Type*} [Order.Frame L] [Order.Frame M]

/-- A localic map `f : LocalicMap L M` is closed if `f.image C` is closed in `M` for every closed
sublocale `C : Sublocale L`. -/
def IsClosed (f : LocalicMap L M) : Prop :=
  ∀ C : Sublocale L, IsClosedSublocale C → IsClosedSublocale (f.image C)

/-- Unfolding equation for `LocalicMap.IsClosed`. -/
theorem isClosed_def (f : LocalicMap L M) :
    f.IsClosed = ∀ C : Sublocale L, IsClosedSublocale C → IsClosedSublocale (f.image C) := by rfl

@[simp]
theorem isClosed_iff {f : LocalicMap L M} :
    f.IsClosed ↔ ∀ C : Sublocale L, IsClosedSublocale C → IsClosedSublocale (f.image C) := by rfl

/-- Localic preimage preserves closed sublocales under any localic map. -/
theorem preimage_isClosedSublocale (f : LocalicMap L M) {T : Sublocale M}
    (hT : IsClosedSublocale T) : IsClosedSublocale (f.preimage T) := by
  obtain ⟨b, rfl⟩ := isClosedSublocale_iff.mp hT
  rw [f.preimage_closedSublocale]
  exact isClosedSublocale_closedSublocale (f.frameHom b)

/-- Unit `S ≤ f.preimage (f.image S)` of the localic image-preimage adjunction. -/
theorem le_preimage_image (f : LocalicMap L M) (S : Sublocale L) :
    S ≤ f.preimage (f.image S) :=
  f.gc_image_preimage.le_u_l S

/-- Counit `f.image (f.preimage T) ≤ T` of the localic image-preimage adjunction. -/
theorem image_preimage_le (f : LocalicMap L M) (T : Sublocale M) :
    f.image (f.preimage T) ≤ T :=
  f.gc_image_preimage.l_u_le T

/-- When `f : LocalicMap L M` is injective, `f.preimage (f.image S) = S` for every sublocale
`S : Sublocale L`. -/
theorem preimage_image_of_injective (f : LocalicMap L M) (hinj : Function.Injective f)
    (S : Sublocale L) : f.preimage (f.image S) = S := by
  refine le_antisymm (fun a ha ↦ ?_) (f.le_preimage_image S)
  obtain ⟨s, hsS, hfs⟩ := mem_image.mp (f.preimage_subset (f.image S) ha)
  exact hinj hfs ▸ hsS

/-- Weakly open localic maps reflect nowhere dense sublocales under `LocalicMap.preimage`. -/
theorem IsWeaklyOpen.preimage_isNowhereDenseSublocale {f : LocalicMap L M} (hf : f.IsWeaklyOpen)
    {N : Sublocale M} (hN : IsNowhereDenseSublocale N) :
    IsNowhereDenseSublocale (f.preimage N) := by
  have hd : IsDenseElement (f.frameHom (N.toNucleus ⊥)) :=
    isWeaklyOpen_iff.mp hf (isNowhereDenseSublocale_iff_isDenseElement_toNucleus_bot.mp hN)
  have hcl_nd : IsNowhereDenseSublocale (f.preimage N.closure) := by
    rw [Sublocale.closure_eq_closedSublocale_toNucleus_bot N, f.preimage_closedSublocale]
    exact isNowhereDenseSublocale_closedSublocale_iff.mpr hd
  exact hcl_nd.mono (f.preimage_mono N.le_closure)

/-- Localic maps that preserve dense elements send nowhere dense sublocales to nowhere dense
sublocales under `LocalicMap.image`. -/
theorem PreservesDense.image_isNowhereDenseSublocale {f : LocalicMap L M} (hf : f.PreservesDense)
    {N : Sublocale L} (hN : IsNowhereDenseSublocale N) :
    IsNowhereDenseSublocale (f.image N) := by
  have hd : IsDenseElement (sInf (N : Set L)) := by
    rw [← Sublocale.toNucleus_bot_eq_sInf]
    exact isNowhereDenseSublocale_iff_isDenseElement_toNucleus_bot.mp hN
  rw [← isNowhereDenseSublocale_closure_iff, f.closure_image_eq_closedSublocale]
  exact isNowhereDenseSublocale_closedSublocale_iff.mpr (preservesDense_iff.mp hf hd)

end TwoFrames

end LocalicMap

end LocalicMapPreliminaries

/-! ### Reflection of maximal nowhere dense sublocales and counterexamples -/

section ReflectionMaximalNowhereDense

private lemma isMaximalNowhereDense_closedSublocale_frameHom_of_forall_le
    {L M : Type*} [Order.Frame L] [Order.Frame M] {f : LocalicMap L M}
    (hf_dense : f.PreservesDense) (hf_weak : f.IsWeaklyOpen) {y : M}
    (hmnd : IsMaximalNowhereDense (Sublocale.closedSublocale y))
    (hfb : ∀ b : L, IsDenseElement b → b ≤ f.frameHom y → f b ≤ y) :
    IsMaximalNowhereDense (Sublocale.closedSublocale (f.frameHom y)) := by
  have hy_dense : IsDenseElement y :=
    isNowhereDenseSublocale_closedSublocale_iff.mp hmnd.isNowhereDenseSublocale
  have hfy_nd : IsNowhereDenseSublocale (Sublocale.closedSublocale (f.frameHom y)) :=
    isNowhereDenseSublocale_closedSublocale_iff.mpr
      (LocalicMap.isWeaklyOpen_iff.mp hf_weak hy_dense)
  refine (isMaximalNowhereDense_iff_not_exists_isClosedSublocale hfy_nd).mpr ?_
  rintro ⟨K, hK_cl, hK_nd, hnd_in⟩
  obtain ⟨b, rfl⟩ := isClosedSublocale_iff.mp hK_cl
  have hb_dense : IsDenseElement b := isNowhereDenseSublocale_closedSublocale_iff.mp hK_nd
  have hb_le : b ≤ f.frameHom y := Sublocale.closedSublocale_le_closedSublocale_iff.mp hnd_in.le
  have hfb_le : f b ≤ y := hfb b hb_dense hb_le
  have hy_sub_fb : Sublocale.closedSublocale y ≤ Sublocale.closedSublocale (f b) :=
    Sublocale.closedSublocale_le_closedSublocale_iff.mpr hfb_le
  have hfb_nd : IsNowhereDenseSublocale (Sublocale.closedSublocale (f b)) :=
    isNowhereDenseSublocale_closedSublocale_iff.mpr
      (LocalicMap.preservesDense_iff.mp hf_dense hb_dense)
  have hy_nd_in_fb : IsNowhereDenseIn (Sublocale.closedSublocale y)
      (Sublocale.closedSublocale (f b)) := by
    rw [isNowhereDenseIn_iff_interiorIn_closureIn_eq_bot, interiorIn_def]
    refine ⟨hy_sub_fb, le_bot_iff.mp (sSup_le fun W ⟨hW_open, hW_le⟩ ↦ ?_)⟩
    obtain ⟨x, rfl⟩ := isOpenSublocaleIn_iff.mp hW_open
    rw [closureIn_apply, Sublocale.closure_closedSublocale] at hW_le
    have hWx_le_y : Sublocale.closedSublocale (f b) ⊓ Sublocale.openSublocale x ≤
        Sublocale.closedSublocale y :=
      hW_le.trans inf_le_right
    have hpre_le : Sublocale.closedSublocale (f.frameHom (f b)) ⊓
        Sublocale.openSublocale (f.frameHom x) ≤ Sublocale.closedSublocale (f.frameHom y) := by
      simpa only [f.preimage_inf, f.preimage_closedSublocale, f.preimage_openSublocale] using
        f.preimage_mono hWx_le_y
    have hb_le_fhb : Sublocale.closedSublocale b ≤
        Sublocale.closedSublocale (f.frameHom (f b)) :=
      Sublocale.closedSublocale_le_closedSublocale_iff.mpr (f.frameHom_apply_le b)
    let U : Sublocale L := Sublocale.closedSublocale b ⊓ Sublocale.openSublocale (f.frameHom x)
    have hU_open : IsOpenSublocaleIn U (Sublocale.closedSublocale b) :=
      isOpenSublocaleIn_iff.mpr ⟨f.frameHom x, rfl⟩
    have hU_le : U ≤ closureIn (Sublocale.closedSublocale b)
        (Sublocale.closedSublocale (f.frameHom y)) := by
      rw [closureIn_apply, Sublocale.closure_closedSublocale]
      exact le_inf inf_le_left ((inf_le_inf_right _ hb_le_fhb).trans hpre_le)
    have hU_bot : U = ⊥ := le_bot_iff.mp <|
      ((le_interiorIn_iff hU_open).mpr hU_le).trans_eq
        (isNowhereDenseIn_iff_interiorIn_closureIn_eq_bot.mp hnd_in).2
    have hb_le_fx : Sublocale.closedSublocale b ≤ Sublocale.closedSublocale (f.frameHom x) := by
      rw [← supplement_openSublocale (f.frameHom x)]
      exact (isComplementedSublocale_openSublocale (f.frameHom x)).inf_eq_bot_iff_le_hnot.mp
        hU_bot
    have himg_le_x : f.image (Sublocale.closedSublocale b) ≤ Sublocale.closedSublocale x := by
      rw [f.image_le_iff_le_preimage, f.preimage_closedSublocale]
      exact hb_le_fx
    have hfb_le_x : Sublocale.closedSublocale (f b) ≤ Sublocale.closedSublocale x := by
      rw [← f.closure_image_closedSublocale b]
      exact Sublocale.closure_le_closedSublocale_iff.mpr himg_le_x
    exact ((inf_le_inf_right (Sublocale.openSublocale x) hfb_le_x).trans_eq
      (Sublocale.closedSublocale_inf_openSublocale x))
  exact (isMaximalNowhereDense_iff.mp hmnd).2
    ⟨Sublocale.closedSublocale (f b), hfb_nd, hy_nd_in_fb⟩

namespace LocalicMap

variable {L M : Type*} [Order.Frame L] [Order.Frame M]

/-- If `f : LocalicMap L M` preserves dense elements and is weakly open, `N : Sublocale M` is
maximal nowhere dense, and `f (f.frameHom (sInf N)) = sInf N`, then `f.preimage N.closure` is
maximal nowhere dense in `L`. -/
theorem preimage_closure_isMaximalNowhereDense {f : LocalicMap L M} (hf_dense : f.PreservesDense)
    (hf_weak : f.IsWeaklyOpen) {N : Sublocale M} (hN : IsMaximalNowhereDense N)
    (heq : f (f.frameHom (sInf (N : Set M))) = sInf (N : Set M)) :
    IsMaximalNowhereDense (f.preimage N.closure) := by
  set y : M := sInf (N : Set M)
  have hNcl : N.closure = Sublocale.closedSublocale y :=
    Sublocale.closure_eq_closedSublocale_sInf N
  have hmnd : IsMaximalNowhereDense (Sublocale.closedSublocale y) :=
    hNcl ▸ isMaximalNowhereDense_closure_iff.mpr hN
  rw [hNcl, f.preimage_closedSublocale]
  exact isMaximalNowhereDense_closedSublocale_frameHom_of_forall_le hf_dense hf_weak hmnd
    fun b _ hb ↦ (f.monotone hb).trans_eq heq

/-- Surjective weakly open localic maps that preserve dense elements reflect closed maximal
nowhere dense sublocales under `LocalicMap.preimage`. -/
theorem preimage_isMaximalNowhereDense_of_isClosedSublocale {f : LocalicMap L M}
    (hf_dense : f.PreservesDense) (hf_weak : f.IsWeaklyOpen) (hsurj : Function.Surjective f)
    {N : Sublocale M} (hN_cl : IsClosedSublocale N) (hN : IsMaximalNowhereDense N) :
    IsMaximalNowhereDense (f.preimage N) := by
  rw [← isClosedSublocale_iff_closure_eq.mp hN_cl]
  exact f.preimage_closure_isMaximalNowhereDense hf_dense hf_weak hN
    (f.apply_frameHom_eq_of_surjective hsurj (sInf (N : Set M)))

/-- Surjective open localic maps that preserve dense elements reflect arbitrary maximal nowhere
dense sublocales under `LocalicMap.preimage`. -/
theorem IsOpen.preimage_isMaximalNowhereDense_of_surjective {f : LocalicMap L M}
    (hf_open : f.IsOpen) (hf_dense : f.PreservesDense) (hsurj : Function.Surjective f)
    {N : Sublocale M} (hN : IsMaximalNowhereDense N) :
    IsMaximalNowhereDense (f.preimage N) := by
  rw [← isMaximalNowhereDense_closure_iff, ← hf_open.preimage_closure N]
  exact f.preimage_closure_isMaximalNowhereDense hf_dense hf_open.isWeaklyOpen hN
    (f.apply_frameHom_eq_of_surjective hsurj (sInf (N : Set M)))

end LocalicMap

/-! #### Counterexample 1: Void preimage under `Bool → Fin 3` -/

private def finThreeToBoolFrameHom : FrameHom (Fin 3) Bool where
  toFun x := if x = 0 then false else true
  map_inf' a b := by fin_cases a <;> fin_cases b <;> decide
  map_top' := by decide
  map_sSup' s := by
    let g : Fin 3 → Bool := fun x ↦ if x = 0 then false else true
    have hg_mono : Monotone g := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> revert hab <;> decide
    refine le_antisymm ?_ (sSup_le ?_)
    · by_cases hs0 : sSup s = 0
      · change g (sSup s) ≤ sSup (g '' s)
        rw [hs0]
        exact bot_le
      · have hnot_le : ¬ sSup s ≤ 0 := fun hle ↦ hs0 (le_antisymm hle bot_le)
        have hex : ∃ x ∈ s, ¬ x ≤ 0 := by
          by_contra! hall
          exact hnot_le (sSup_le hall)
        obtain ⟨x, hxs, hx0⟩ := hex
        have hx_ne : x ≠ 0 := fun h ↦ hx0 (h ▸ le_rfl)
        have hgx : g x = ⊤ := by simp [g, hx_ne]
        exact le_top.trans (hgx ▸ le_sSup (Set.mem_image_of_mem g hxs))
    · rintro _ ⟨x, hxs, rfl⟩
      exact hg_mono (le_sSup hxs)

/-- Concrete open injective dense-preserving localic map `Bool → Fin 3` (`false ↦ 0, true ↦ 2`)
sending the maximal nowhere dense sublocale `Sublocale.closedSublocale 1` to `⊥` under
preimage. -/
def boolToFinThreeLocalicMap : LocalicMap Bool (Fin 3) := ⟨finThreeToBoolFrameHom⟩

private lemma boolToFinThreeLocalicMap_false : boolToFinThreeLocalicMap false = 0 := by
  rw [LocalicMap.toFun_def]
  refine le_antisymm (sSup_le fun y hy ↦ ?_) bot_le
  change finThreeToBoolFrameHom y ≤ false at hy
  fin_cases y <;> revert hy <;> decide

private lemma boolToFinThreeLocalicMap_true : boolToFinThreeLocalicMap true = 2 :=
  boolToFinThreeLocalicMap.map_top

/-- Counterexample on `Bool → Fin 3` showing that an open, injective, dense-preserving (and hence
weakly open) localic map can pull back the closed maximal nowhere dense sublocale
`Sublocale.closedSublocale (1 : Fin 3)` to `⊥`, which is not maximal nowhere dense. -/
theorem boolToFinThreeLocalicMap_counterexample :
    boolToFinThreeLocalicMap.IsOpen ∧
      Function.Injective boolToFinThreeLocalicMap ∧
      boolToFinThreeLocalicMap.PreservesDense ∧
      boolToFinThreeLocalicMap.IsWeaklyOpen ∧
      IsMaximalNowhereDense (Sublocale.closedSublocale (1 : Fin 3)) ∧
      boolToFinThreeLocalicMap.preimage (Sublocale.closedSublocale (1 : Fin 3)) = ⊥ ∧
      ¬ IsMaximalNowhereDense
          (boolToFinThreeLocalicMap.preimage (Sublocale.closedSublocale (1 : Fin 3))) := by
  have hopen : boolToFinThreeLocalicMap.IsOpen := by
    rw [LocalicMap.isOpen_iff]
    intro U hU
    obtain ⟨b, rfl⟩ := isOpenSublocale_iff.mp hU
    cases b
    · change IsOpenSublocale (boolToFinThreeLocalicMap.image (Sublocale.openSublocale ⊥))
      rw [openSublocale_bot, LocalicMap.image_bot]
      exact isOpenSublocale_bot
    · have himg :
          boolToFinThreeLocalicMap.image (Sublocale.openSublocale true) =
            Sublocale.openSublocale (1 : Fin 3) := by
        change boolToFinThreeLocalicMap.image (Sublocale.openSublocale ⊤) = _
        rw [openSublocale_top]
        ext y
        rw [LocalicMap.mem_image, Sublocale.mem_openSublocale_iff]
        refine ⟨?_, fun hy ↦ ?_⟩
        · rintro ⟨a, -, rfl⟩
          cases a
          · rw [boolToFinThreeLocalicMap_false]; decide
          · rw [boolToFinThreeLocalicMap_true]; decide
        · fin_cases y
          · exact ⟨false, Sublocale.mem_top false, boolToFinThreeLocalicMap_false⟩
          · exact absurd hy (by decide)
          · exact ⟨true, Sublocale.mem_top true, boolToFinThreeLocalicMap_true⟩
      rw [himg]
      exact isOpenSublocale_openSublocale (1 : Fin 3)
  have hinj : Function.Injective boolToFinThreeLocalicMap := by
    intro a b hab
    cases a <;> cases b
    · rfl
    · rw [boolToFinThreeLocalicMap_false, boolToFinThreeLocalicMap_true] at hab
      exact absurd hab (by decide)
    · rw [boolToFinThreeLocalicMap_true, boolToFinThreeLocalicMap_false] at hab
      exact absurd hab (by decide)
    · rfl
  have hdense : boolToFinThreeLocalicMap.PreservesDense := by
    rw [LocalicMap.preservesDense_iff]
    intro a ha
    cases a
    · rw [isDenseElement_iff] at ha
      exact absurd ha (by decide)
    · rw [boolToFinThreeLocalicMap_true]
      exact isDenseElement_top
  have hpre : boolToFinThreeLocalicMap.preimage (Sublocale.closedSublocale (1 : Fin 3)) = ⊥ := by
    rw [LocalicMap.preimage_closedSublocale]
    have hf1 : boolToFinThreeLocalicMap.frameHom 1 = ⊤ := by decide
    rw [hf1, closedSublocale_top]
  exact ⟨hopen, hinj, hdense, hopen.isWeaklyOpen,
    isMaximalNowhereDense_closedSublocale_one_fin_three, hpre,
    fun h ↦ not_isMaximalNowhereDense_bot (hpre ▸ h)⟩

/-! #### Counterexample 2: Non-void closed nowhere dense preimage under `Fin 4 → Fin 4 × Fin 3` -/

private def prodFstFrameHom : FrameHom (Fin 4 × Fin 3) (Fin 4) where
  toFun := Prod.fst
  map_inf' _ _ := rfl
  map_top' := rfl
  map_sSup' s := by
    refine le_antisymm ?_ (sSup_le ?_)
    · have hs_le : sSup s ≤ (sSup (Prod.fst '' s), (⊤ : Fin 3)) :=
        sSup_le fun p hp ↦ ⟨le_sSup (Set.mem_image_of_mem Prod.fst hp), le_top⟩
      exact hs_le.1
    · rintro _ ⟨p, hps, rfl⟩
      exact (le_sSup hps).1

/-- Concrete open injective dense-preserving localic map `Fin 4 → Fin 4 × Fin 3` (`a ↦ (a, 2)`)
induced by first projection `Prod.fst : Fin 4 × Fin 3 → Fin 4`. -/
def finFourToProdLocalicMap : LocalicMap (Fin 4) (Fin 4 × Fin 3) := ⟨prodFstFrameHom⟩

private lemma finFourToProdLocalicMap_apply (a : Fin 4) :
    finFourToProdLocalicMap a = (a, (⊤ : Fin 3)) := by
  refine le_antisymm ?_ ?_
  · have hle : finFourToProdLocalicMap.frameHom (finFourToProdLocalicMap a) ≤ a :=
      finFourToProdLocalicMap.frameHom_apply_le a
    exact ⟨hle, le_top⟩
  · exact finFourToProdLocalicMap.frameHom_le_iff.mp le_rfl

private lemma prod_himp_eq {α β : Type*} [Order.Frame α] [Order.Frame β] (p q : α × β) :
    p ⇨ q = (p.1 ⇨ q.1, p.2 ⇨ q.2) := by
  refine le_antisymm ?_ ?_
  · exact ⟨le_himp_iff.mpr (himp_inf_le (a := p) (b := q)).1,
      le_himp_iff.mpr (himp_inf_le (a := p) (b := q)).2⟩
  · rw [le_himp_iff]
    exact ⟨himp_inf_le, himp_inf_le⟩

/-- Counterexample on `Fin 4 → Fin 4 × Fin 3` showing that even when `f` is open, injective,
dense-preserving, and weakly open and `f.preimage N` is non-void, a closed maximal nowhere dense
sublocale `N = Sublocale.closedSublocale (2, 1)` can pull back to a non-maximal closed nowhere
dense sublocale `Sublocale.closedSublocale 2 ≠ ⊥`. -/
theorem finFourToProdLocalicMap_counterexample :
    finFourToProdLocalicMap.IsOpen ∧
      Function.Injective finFourToProdLocalicMap ∧
      finFourToProdLocalicMap.PreservesDense ∧
      finFourToProdLocalicMap.IsWeaklyOpen ∧
      IsMaximalNowhereDense (Sublocale.closedSublocale ((2 : Fin 4), (1 : Fin 3))) ∧
      finFourToProdLocalicMap.preimage (Sublocale.closedSublocale ((2 : Fin 4), (1 : Fin 3))) =
        Sublocale.closedSublocale (2 : Fin 4) ∧
      Sublocale.closedSublocale (2 : Fin 4) ≠ ⊥ ∧
      ¬ IsMaximalNowhereDense
          (finFourToProdLocalicMap.preimage
            (Sublocale.closedSublocale ((2 : Fin 4), (1 : Fin 3)))) := by
  have hopen : finFourToProdLocalicMap.IsOpen := by
    rw [LocalicMap.isOpen_iff]
    intro U hU
    obtain ⟨a, rfl⟩ := isOpenSublocale_iff.mp hU
    have himg : finFourToProdLocalicMap.image (Sublocale.openSublocale a) =
        Sublocale.openSublocale (a, (⊥ : Fin 3)) := by
      ext p
      rcases p with ⟨u, v⟩
      rw [LocalicMap.mem_image, Sublocale.mem_openSublocale_iff, prod_himp_eq]
      simp only [bot_himp, Prod.mk.injEq]
      refine ⟨?_, fun ⟨hau, hvt⟩ ↦ ?_⟩
      · rintro ⟨x, hx, hfx⟩
        rw [finFourToProdLocalicMap_apply, Prod.mk.injEq] at hfx
        rcases hfx with ⟨rfl, rfl⟩
        exact ⟨Sublocale.mem_openSublocale_iff.mp hx, rfl⟩
      · exact ⟨u, Sublocale.mem_openSublocale_iff.mpr hau,
          by rw [finFourToProdLocalicMap_apply, hvt]⟩
    rw [himg]
    exact isOpenSublocale_openSublocale (a, (⊥ : Fin 3))
  have hinj : Function.Injective finFourToProdLocalicMap := fun a b hab ↦ by
    rw [finFourToProdLocalicMap_apply, finFourToProdLocalicMap_apply, Prod.mk.injEq] at hab
    exact hab.1
  have hdense : finFourToProdLocalicMap.PreservesDense := by
    rw [LocalicMap.preservesDense_iff]
    intro a ha
    rw [finFourToProdLocalicMap_apply, isDenseElement_iff_forall_inf_eq_bot]
    rintro ⟨u, v⟩ huv
    have hu : a ⊓ u = ⊥ := congrArg Prod.fst huv
    have hv : (⊤ : Fin 3) ⊓ v = ⊥ := congrArg Prod.snd huv
    rw [isDenseElement_iff_forall_inf_eq_bot.mp ha u hu, (top_inf_eq v).symm.trans hv]
    rfl
  have hmnd : IsMaximalNowhereDense (Sublocale.closedSublocale ((2 : Fin 4), (1 : Fin 3))) := by
    rw [isMaximalNowhereDense_closedSublocale_iff]
    refine ⟨?_, ?_⟩
    · rw [isDenseElement_iff_forall_inf_eq_bot]
      rintro ⟨u, v⟩ huv
      have hu : (2 : Fin 4) ⊓ u = 0 := congrArg Prod.fst huv
      have hv : (1 : Fin 3) ⊓ v = 0 := congrArg Prod.snd huv
      have hu0 : u = 0 := by fin_cases u <;> revert hu <;> decide
      have hv0 : v = 0 := by fin_cases v <;> revert hv <;> decide
      subst hu0 hv0
      rfl
    · rintro ⟨⟨u, v⟩, hd, ⟨-, hv_le⟩, hhimp⟩
      rw [prod_himp_eq, Prod.mk.injEq] at hhimp
      dsimp only at hhimp hv_le
      have hv_ne : v ≠ 0 := fun hv0 ↦ by
        subst hv0
        have hinf : ((u, (0 : Fin 3)) ⊓ ((0 : Fin 4), (2 : Fin 3))) = ⊥ := by
          fin_cases u <;> decide
        have hbot := isDenseElement_iff_forall_inf_eq_bot.mp hd ((0 : Fin 4), (2 : Fin 3)) hinf
        exact absurd (congrArg Prod.snd hbot) (by decide)
      have hv1 : v = 1 := by fin_cases v <;> revert hv_ne hv_le <;> decide
      subst hv1
      exact absurd hhimp.2 (by decide)
  have hpre :
      finFourToProdLocalicMap.preimage (Sublocale.closedSublocale ((2 : Fin 4), (1 : Fin 3))) =
        Sublocale.closedSublocale (2 : Fin 4) := by
    rw [LocalicMap.preimage_closedSublocale]
    rfl
  have hne : Sublocale.closedSublocale (2 : Fin 4) ≠ ⊥ :=
    closedSublocale_ne_bot_iff.mpr (by decide)
  have hnot_mnd : ¬ IsMaximalNowhereDense (Sublocale.closedSublocale (2 : Fin 4)) := by
    rw [isMaximalNowhereDense_closedSublocale_iff]
    rintro ⟨-, hno⟩
    exact hno ⟨1, by rw [isDenseElement_iff]; decide, by decide, by decide⟩
  exact ⟨hopen, hinj, hdense, hopen.isWeaklyOpen, hmnd, hpre, hne,
    fun h ↦ hnot_mnd (hpre ▸ h)⟩

end ReflectionMaximalNowhereDense

/-! ### Open localic maps need not preserve dense elements -/

section TerminalLocalicMap

/-- Every sublocale of the two-element Boolean frame `Bool` is open. -/
theorem isOpenSublocale_of_bool (S : Sublocale Bool) : IsOpenSublocale S := by
  by_cases hf : false ∈ S
  · have htop : S = ⊤ := by
      ext b
      cases b
      · exact ⟨fun _ ↦ Sublocale.mem_top false, fun _ ↦ hf⟩
      · exact ⟨fun _ ↦ Sublocale.mem_top true, fun _ ↦ S.top_mem⟩
    exact htop ▸ isOpenSublocale_top
  · have hbot : S = ⊥ := by
      ext b
      cases b
      · exact ⟨fun h ↦ (hf h).elim, fun h ↦ absurd (Sublocale.mem_bot_iff.mp h) (by decide)⟩
      · exact ⟨fun _ ↦ Sublocale.mem_bot_iff.mpr rfl, fun _ ↦ S.top_mem⟩
    exact hbot ▸ isOpenSublocale_bot

private def initialBoolFrameHom (L : Type*) [Order.Frame L] : FrameHom Bool L where
  toFun b := if b then ⊤ else ⊥
  map_inf' a b := by cases a <;> cases b <;> simp
  map_top' := by simp
  map_sSup' s := by
    let g : Bool → L := fun b ↦ if b then ⊤ else ⊥
    by_cases ht : true ∈ s
    · have hs_top : sSup s = true := eq_top_iff.mpr (le_sSup ht : (⊤ : Bool) ≤ sSup s)
      have hgs_top : sSup (g '' s) = ⊤ :=
        eq_top_iff.mpr ((show g true = ⊤ by rfl) ▸ le_sSup (Set.mem_image_of_mem g ht))
      change g (sSup s) = sSup (g '' s)
      rw [hs_top, hgs_top]
      rfl
    · have hs_bot : sSup s = false :=
        le_bot_iff.mp (sSup_le fun b hbs ↦ by
          cases b
          · exact le_rfl
          · exact (ht hbs).elim)
      have hgs_bot : sSup (g '' s) = ⊥ :=
        le_bot_iff.mp (sSup_le fun x hx ↦ by
          rcases hx with ⟨b, hbs, rfl⟩
          cases b
          · exact le_rfl
          · exact (ht hbs).elim)
      change g (sSup s) = sSup (g '' s)
      rw [hs_bot, hgs_bot]
      rfl

/-- Canonical terminal localic map `L → Bool` induced by the initial frame homomorphism
`Bool → L` (`false ↦ ⊥, true ↦ ⊤`). -/
def terminalLocalicMap (L : Type*) [Order.Frame L] : LocalicMap L Bool :=
  ⟨initialBoolFrameHom L⟩

/-- An element `a : L` is mapped to `true` (`⊤ : Bool`) by `terminalLocalicMap L` if and only if
`a = ⊤`. -/
@[simp]
theorem terminalLocalicMap_eq_true_iff {L : Type*} [Order.Frame L] {a : L} :
    terminalLocalicMap L a = true ↔ a = ⊤ := by
  change terminalLocalicMap L a = ⊤ ↔ a = ⊤
  rw [← top_le_iff, ← (terminalLocalicMap L).frameHom_le_iff,
    TopHomClass.map_top (terminalLocalicMap L).frameHom, top_le_iff]

/-- Top-element reformulation of `terminalLocalicMap_eq_true_iff`. -/
theorem terminalLocalicMap_eq_top_iff {L : Type*} [Order.Frame L] {a : L} :
    terminalLocalicMap L a = ⊤ ↔ a = ⊤ :=
  terminalLocalicMap_eq_true_iff

/-- For every frame `L`, the canonical terminal localic map
`terminalLocalicMap L : LocalicMap L Bool` is open. -/
theorem isOpen_terminalLocalicMap (L : Type*) [Order.Frame L] :
    (terminalLocalicMap L).IsOpen :=
  LocalicMap.isOpen_iff.mpr fun U _ ↦ isOpenSublocale_of_bool ((terminalLocalicMap L).image U)

/-- `terminalLocalicMap L` preserves dense elements if and only if `L` is a Boolean frame. -/
theorem preservesDense_terminalLocalicMap_iff (L : Type*) [Order.Frame L] :
    (terminalLocalicMap L).PreservesDense ↔ IsBooleanFrame L where
  mp hd := (isBooleanFrame_iff_forall_isDenseElement_eq_top L).mpr fun a ha ↦ by
    have hda : IsDenseElement (terminalLocalicMap L a) :=
      LocalicMap.preservesDense_iff.mp hd ha
    have htop : terminalLocalicMap L a = ⊤ := by
      cases hb : terminalLocalicMap L a
      · rw [hb, isDenseElement_iff] at hda
        exact absurd hda (by decide)
      · rfl
    exact terminalLocalicMap_eq_top_iff.mp htop
  mpr hB := LocalicMap.preservesDense_iff.mpr fun a ha ↦ by
    have ha_top : a = ⊤ := (isBooleanFrame_iff_forall_isDenseElement_eq_top L).mp hB a ha
    rw [ha_top, LocalicMap.map_top]
    exact isDenseElement_top

/-- For every non-Boolean frame `L`, `terminalLocalicMap L` is open yet does not preserve dense
elements. -/
theorem not_preservesDense_terminalLocalicMap_of_not_isBooleanFrame {L : Type*} [Order.Frame L]
    (hnb : ¬ IsBooleanFrame L) : ¬ (terminalLocalicMap L).PreservesDense :=
  fun hd ↦ hnb ((preservesDense_terminalLocalicMap_iff L).mp hd)

/-- Concrete instance on the three-element chain `Fin 3`: `terminalLocalicMap (Fin 3)` is open
yet does not preserve dense elements. -/
theorem terminalLocalicMap_fin_three_open_not_preservesDense :
    (terminalLocalicMap (Fin 3)).IsOpen ∧ ¬ (terminalLocalicMap (Fin 3)).PreservesDense :=
  ⟨isOpen_terminalLocalicMap (Fin 3),
    not_preservesDense_terminalLocalicMap_of_not_isBooleanFrame not_isBooleanFrame_fin_three⟩

end TerminalLocalicMap

/-! ### Preservation and surjective reflection of maximal nowhere density under open maps -/

section PreservationMaximalNowhereDense

namespace LocalicMap

variable {L M : Type*} [Order.Frame L] [Order.Frame M]

/-- Every open localic map that preserves dense elements sends maximal nowhere dense sublocales of
`L` to maximal nowhere dense sublocales of `M`. -/
theorem IsOpen.image_isMaximalNowhereDense {f : LocalicMap L M} (hf_open : f.IsOpen)
    (hf_dense : f.PreservesDense) {N : Sublocale L} (hN : IsMaximalNowhereDense N) :
    IsMaximalNowhereDense (f.image N) := by
  rw [← isMaximalNowhereDense_closure_iff]
  have hcl_eq : (f.image N).closure = Sublocale.closedSublocale (f (sInf (N : Set L))) :=
    f.closure_image_eq_closedSublocale N
  have hcl_nd : IsNowhereDenseSublocale (f.image N).closure :=
    isNowhereDenseSublocale_closure_iff.mpr
      (hf_dense.image_isNowhereDenseSublocale hN.isNowhereDenseSublocale)
  refine (isMaximalNowhereDense_iff_not_exists_isClosedSublocale hcl_nd).mpr ?_
  rintro ⟨K, hK_cl, hK_nd, hnd_in⟩
  obtain ⟨y, rfl⟩ := isClosedSublocale_iff.mp hK_cl
  have hy_dense : IsDenseElement y := isNowhereDenseSublocale_closedSublocale_iff.mp hK_nd
  have hN_le_fhy : N ≤ Sublocale.closedSublocale (f.frameHom y) := by
    rw [← f.preimage_closedSublocale, ← f.image_le_iff_le_preimage]
    exact (f.image N).le_closure.trans hnd_in.le
  have hy_le_cl : Sublocale.closedSublocale y ≤
      (Sublocale.closedSublocale y ⊓ Sublocale.openSublocale (f (sInf (N : Set L)))).closure := by
    have hsup := (isNowhereDenseIn_iff_le_closure_inf_hnot_closure.mp hnd_in).2
    rwa [(f.image N).closure_idem, hcl_eq, supplement_closedSublocale] at hsup
  have hpre_le : Sublocale.closedSublocale (f.frameHom y) ≤
      (Sublocale.closedSublocale (f.frameHom y) ⊓ ￢N.closure).closure := by
    calc Sublocale.closedSublocale (f.frameHom y)
      _ = f.preimage (Sublocale.closedSublocale y) := (f.preimage_closedSublocale y).symm
      _ ≤ f.preimage
            (Sublocale.closedSublocale y ⊓
              Sublocale.openSublocale (f (sInf (N : Set L)))).closure :=
        f.preimage_mono hy_le_cl
      _ = (f.preimage
            (Sublocale.closedSublocale y ⊓
              Sublocale.openSublocale (f (sInf (N : Set L))))).closure :=
        hf_open.preimage_closure _
      _ = (Sublocale.closedSublocale (f.frameHom y) ⊓
            Sublocale.openSublocale (f.frameHom (f (sInf (N : Set L))))).closure := by
        rw [f.preimage_inf, f.preimage_closedSublocale, f.preimage_openSublocale]
      _ ≤ (Sublocale.closedSublocale (f.frameHom y) ⊓
            Sublocale.openSublocale (sInf (N : Set L))).closure :=
        Sublocale.closure_mono (inf_le_inf_left _
          (Sublocale.openSublocale_le_openSublocale_iff.mpr
            (f.frameHom_apply_le (sInf (N : Set L)))))
      _ = (Sublocale.closedSublocale (f.frameHom y) ⊓ ￢N.closure).closure := by
        rw [Sublocale.closure_eq_closedSublocale_sInf N, supplement_closedSublocale]
  have hfhy_nd : IsNowhereDenseSublocale (Sublocale.closedSublocale (f.frameHom y)) :=
    isNowhereDenseSublocale_closedSublocale_iff.mpr
      (isWeaklyOpen_iff.mp hf_open.isWeaklyOpen hy_dense)
  have hN_nd_in : IsNowhereDenseIn N (Sublocale.closedSublocale (f.frameHom y)) :=
    isNowhereDenseIn_iff_le_closure_inf_hnot_closure.mpr ⟨hN_le_fhy, hpre_le⟩
  exact (isMaximalNowhereDense_iff.mp hN).2
    ⟨Sublocale.closedSublocale (f.frameHom y), hfhy_nd, hN_nd_in⟩

/-- Every surjective open localic map that preserves dense elements both preserves and reflects
maximal nowhere dense sublocales. -/
theorem IsOpen.image_and_preimage_isMaximalNowhereDense {f : LocalicMap L M}
    (hf_open : f.IsOpen) (hf_dense : f.PreservesDense) (hsurj : Function.Surjective f) :
    (∀ N : Sublocale L, IsMaximalNowhereDense N → IsMaximalNowhereDense (f.image N)) ∧
      (∀ N : Sublocale M, IsMaximalNowhereDense N → IsMaximalNowhereDense (f.preimage N)) :=
  ⟨fun _ hN ↦ hf_open.image_isMaximalNowhereDense hf_dense hN,
   fun _ hN ↦ hf_open.preimage_isMaximalNowhereDense_of_surjective hf_dense hsurj hN⟩

end LocalicMap

end PreservationMaximalNowhereDense

/-! ### Preservation and reflection of homogeneous maximal nowhere dense sublocales -/

section HomogeneousPreservationAndReflection

namespace LocalicMap

variable {L M : Type*} [Order.Frame L] [Order.Frame M]

/-- Every open localic map that preserves dense elements sends weakly homogeneous maximal nowhere
dense sublocales of `L` to weakly homogeneous maximal nowhere dense sublocales of `M`. -/
theorem IsOpen.image_isWeaklyHomogeneousMaximalNowhereDense {f : LocalicMap L M}
    (hf_open : f.IsOpen) (hf_dense : f.PreservesDense) {F : Sublocale L}
    (hF : IsWeaklyHomogeneousMaximalNowhereDense F) :
    IsWeaklyHomogeneousMaximalNowhereDense (f.image F) := by
  have hF_img_nd : IsNowhereDenseSublocale (f.image F) :=
    hf_dense.image_isNowhereDenseSublocale hF.isNowhereDenseSublocale
  refine isWeaklyHomogeneousMaximalNowhereDense_iff.mpr ⟨hF_img_nd, fun B hB_rc hB_ne ↦ ?_⟩
  obtain ⟨y, rfl⟩ := isRegularClosedIn_iff_exists.mp hB_rc
  set A : Sublocale L := F ⊓ (F ⊓ Sublocale.openSublocale (f.frameHom y)).closure
  have hA_rc : IsRegularClosedIn A F := isRegularClosedIn_iff_exists.mpr ⟨f.frameHom y, rfl⟩
  have hA_ne : A ≠ ⊥ := by
    intro hA_bot
    have hFy_bot : F ⊓ Sublocale.openSublocale (f.frameHom y) = ⊥ :=
      le_bot_iff.mp ((le_inf inf_le_left (Sublocale.le_closure _)).trans_eq hA_bot)
    have hF_le_c : F ≤ Sublocale.closedSublocale (f.frameHom y) := by
      rw [← supplement_openSublocale]
      exact (isComplementedSublocale_openSublocale (f.frameHom y)).inf_eq_bot_iff_le_hnot.mp
        hFy_bot
    have himgF_le : f.image F ≤ Sublocale.closedSublocale y := by
      rw [f.image_le_iff_le_preimage, f.preimage_closedSublocale]
      exact hF_le_c
    have himgFy_bot : f.image F ⊓ Sublocale.openSublocale y = ⊥ :=
      le_bot_iff.mp
        ((inf_le_inf_right (Sublocale.openSublocale y) himgF_le).trans_eq
          (Sublocale.closedSublocale_inf_openSublocale y))
    have hB_bot : f.image F ⊓ (f.image F ⊓ Sublocale.openSublocale y).closure = ⊥ := by
      rw [himgFy_bot, isClosedSublocale_iff_closure_eq.mp isClosedSublocale_bot, inf_bot_eq]
    exact hB_ne hB_bot
  have hA_mnd : IsMaximalNowhereDense A :=
    (isWeaklyHomogeneousMaximalNowhereDense_iff.mp hF).2 A hA_rc hA_ne
  have himgA_mnd : IsMaximalNowhereDense (f.image A) :=
    hf_open.image_isMaximalNowhereDense hf_dense hA_mnd
  have himg_open_le : f.image (Sublocale.openSublocale (f.frameHom y)) ≤
      Sublocale.openSublocale y := by
    rw [f.image_le_iff_le_preimage, f.preimage_openSublocale]
  have himgA_le : f.image A ≤ f.image F ⊓ (f.image F ⊓ Sublocale.openSublocale y).closure := by
    calc f.image (F ⊓ (F ⊓ Sublocale.openSublocale (f.frameHom y)).closure)
      _ ≤ f.image F ⊓ f.image (F ⊓ Sublocale.openSublocale (f.frameHom y)).closure :=
        f.image_inf_le _ _
      _ ≤ f.image F ⊓ (f.image (F ⊓ Sublocale.openSublocale (f.frameHom y))).closure :=
        inf_le_inf_left _ (f.image_closure_le_closure_image _)
      _ ≤ f.image F ⊓
            (f.image F ⊓ f.image (Sublocale.openSublocale (f.frameHom y))).closure :=
        inf_le_inf_left _ (Sublocale.closure_mono (f.image_inf_le _ _))
      _ ≤ f.image F ⊓ (f.image F ⊓ Sublocale.openSublocale y).closure :=
        inf_le_inf_left _ (Sublocale.closure_mono (inf_le_inf_left _ himg_open_le))
  exact himgA_mnd.mono_of_isNowhereDenseSublocale (hF_img_nd.mono inf_le_left) himgA_le

/-- Every injective open localic map that preserves dense elements reflects weakly homogeneous
maximal nowhere dense sublocales under `LocalicMap.preimage`. -/
theorem IsOpen.preimage_isWeaklyHomogeneousMaximalNowhereDense {f : LocalicMap L M}
    (hf_open : f.IsOpen) (hf_dense : f.PreservesDense) (hf_inj : Function.Injective f)
    {K : Sublocale M} (hK : IsWeaklyHomogeneousMaximalNowhereDense K) :
    IsWeaklyHomogeneousMaximalNowhereDense (f.preimage K) := by
  have hpreK_nd : IsNowhereDenseSublocale (f.preimage K) :=
    hf_open.isWeaklyOpen.preimage_isNowhereDenseSublocale hK.isNowhereDenseSublocale
  refine isWeaklyHomogeneousMaximalNowhereDense_iff.mpr ⟨hpreK_nd, fun A hA_rc hA_ne ↦ ?_⟩
  obtain ⟨x, rfl⟩ := isRegularClosedIn_iff_exists.mp hA_rc
  set U : Sublocale M := f.image (Sublocale.openSublocale x)
  set W : Sublocale M := K ⊓ U
  set C : Sublocale M := K ⊓ W.closure
  have hC_rc : IsRegularClosedIn C K := by
    refine isRegularClosedIn_iff_exists.mpr ⟨hf_open.leftAdjoint x, ?_⟩
    rw [← hf_open.image_openSublocale x]
  have hpreU : f.preimage U = Sublocale.openSublocale x :=
    f.preimage_image_of_injective hf_inj (Sublocale.openSublocale x)
  have hpreW : f.preimage W = f.preimage K ⊓ Sublocale.openSublocale x := by
    rw [f.preimage_inf, hpreU]
  have hpreC :
      f.preimage C = f.preimage K ⊓ (f.preimage K ⊓ Sublocale.openSublocale x).closure := by
    rw [f.preimage_inf, hf_open.preimage_closure W, hpreW]
  have hC_ne : C ≠ ⊥ := fun hC_bot ↦
    hA_ne (by rw [← hpreC, hC_bot, f.preimage_bot])
  have hC_mnd : IsMaximalNowhereDense C :=
    (isWeaklyHomogeneousMaximalNowhereDense_iff.mp hK).2 C hC_rc hC_ne
  have hCcl_eq_Wcl : C.closure = W.closure :=
    le_antisymm
      ((Sublocale.closure_mono inf_le_right).trans_eq W.closure_idem)
      (Sublocale.closure_mono (le_inf inf_le_left W.le_closure))
  set c : M := sInf (W : Set M)
  have hWcl_eq : W.closure = Sublocale.closedSublocale c :=
    Sublocale.closure_eq_closedSublocale_sInf W
  have hc_mnd : IsMaximalNowhereDense (Sublocale.closedSublocale c) := by
    rw [← hWcl_eq, ← hCcl_eq_Wcl]
    exact isMaximalNowhereDense_closure_iff.mpr hC_mnd
  have hAcl_eq : (f.preimage K ⊓ (f.preimage K ⊓ Sublocale.openSublocale x).closure).closure =
      Sublocale.closedSublocale (f.frameHom c) := by
    have h1 : (f.preimage K ⊓ (f.preimage K ⊓ Sublocale.openSublocale x).closure).closure =
        (f.preimage W).closure := by
      rw [← hpreW]
      exact le_antisymm
        ((Sublocale.closure_mono inf_le_right).trans_eq (f.preimage W).closure_idem)
        (Sublocale.closure_mono (le_inf (hpreW.le.trans inf_le_left) (Sublocale.le_closure _)))
    rw [h1, ← hf_open.preimage_closure W, hWcl_eq, f.preimage_closedSublocale]
  have hfb : ∀ b : L, IsDenseElement b → b ≤ f.frameHom c → f b ≤ c := by
    intro b _ hb_le
    refine le_sInf fun z hzW ↦ ?_
    obtain ⟨w, -, rfl⟩ := mem_image.mp (Sublocale.mem_inf.mp hzW).2
    have hc_le_fw : c ≤ f w := sInf_le hzW
    have hb_le_w : b ≤ w :=
      hb_le.trans ((OrderHomClass.mono f.frameHom hc_le_fw).trans (f.frameHom_apply_le w))
    exact f.monotone hb_le_w
  rw [← isMaximalNowhereDense_closure_iff, hAcl_eq]
  exact isMaximalNowhereDense_closedSublocale_frameHom_of_forall_le
    hf_dense hf_open.isWeaklyOpen hc_mnd hfb

/-- Every injective open localic map that preserves dense elements reflects homogeneous maximal
nowhere dense sublocales under `LocalicMap.preimage`. -/
theorem IsOpen.preimage_isHomogeneousMaximalNowhereDense {f : LocalicMap L M}
    (hf_open : f.IsOpen) (hf_dense : f.PreservesDense) (hf_inj : Function.Injective f)
    {K : Sublocale M} (hK : IsHomogeneousMaximalNowhereDense K) :
    IsHomogeneousMaximalNowhereDense (f.preimage K) :=
  isHomogeneousMaximalNowhereDense_iff_isClosed_and_weakly.mpr
    ⟨f.preimage_isClosedSublocale hK.isClosedSublocale,
     hf_open.preimage_isWeaklyHomogeneousMaximalNowhereDense hf_dense hf_inj
       hK.isWeaklyHomogeneousMaximalNowhereDense⟩

/-- If an open localic map `f` preserves both dense elements and closed sublocales, then `f.image`
preserves homogeneous maximal nowhere dense sublocales. -/
theorem IsOpen.image_isHomogeneousMaximalNowhereDense {f : LocalicMap L M}
    (hf_open : f.IsOpen) (hf_dense : f.PreservesDense) (hf_closed : f.IsClosed) {F : Sublocale L}
    (hF : IsHomogeneousMaximalNowhereDense F) :
    IsHomogeneousMaximalNowhereDense (f.image F) :=
  isHomogeneousMaximalNowhereDense_iff_isClosed_and_weakly.mpr
    ⟨isClosed_iff.mp hf_closed F hF.isClosedSublocale,
     hf_open.image_isWeaklyHomogeneousMaximalNowhereDense hf_dense
       hF.isWeaklyHomogeneousMaximalNowhereDense⟩

end LocalicMap

/-! #### Witness on `Fin 3 → Fin 4`: closedness cannot be omitted for homogeneous direct images -/

private def finFourToFinThreeFrameHom : FrameHom (Fin 4) (Fin 3) where
  toFun x := if x = 0 then 0 else if x = 1 then 1 else 2
  map_inf' a b := by fin_cases a <;> fin_cases b <;> decide
  map_top' := by decide
  map_sSup' s := by
    let g : Fin 4 → Fin 3 := fun x ↦ if x = 0 then 0 else if x = 1 then 1 else 2
    have hg_mono : Monotone g := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> revert hab <;> decide
    refine le_antisymm ?_ (sSup_le ?_)
    · change g (sSup s) ≤ sSup (g '' s)
      by_cases hs0 : sSup s = 0
      · rw [hs0]
        exact bot_le
      · by_cases hs1 : sSup s = 1
        · have hnot0 : ¬ sSup s ≤ 0 := by rw [hs1]; decide
          have hex : ∃ x ∈ s, ¬ x ≤ 0 := by
            by_contra! hall
            exact hnot0 (sSup_le hall)
          obtain ⟨x, hxs, hx0⟩ := hex
          have hxm : x ≤ 1 := hs1 ▸ le_sSup hxs
          have hx1 : x = 1 := by fin_cases x <;> revert hx0 hxm <;> decide
          rw [hs1, ← hx1]
          exact le_sSup (Set.mem_image_of_mem g hxs)
        · have hnot1 : ¬ sSup s ≤ 1 := by
            have hm := sSup s
            intro hle
            have h01 : sSup s = 0 ∨ sSup s = 1 := by
              generalize sSup s = m at hle ⊢
              fin_cases m <;> revert hle <;> decide
            exact h01.elim hs0 hs1
          have hex : ∃ x ∈ s, ¬ x ≤ 1 := by
            by_contra! hall
            exact hnot1 (sSup_le hall)
          obtain ⟨x, hxs, hx1⟩ := hex
          have hgx : g x = ⊤ := by fin_cases x <;> revert hx1 <;> decide
          exact le_top.trans (hgx ▸ le_sSup (Set.mem_image_of_mem g hxs))
    · rintro _ ⟨x, hxs, rfl⟩
      exact hg_mono (le_sSup hxs)

/-- Concrete open injective dense-preserving localic map `Fin 3 → Fin 4` (`0 ↦ 0, 1 ↦ 1, 2 ↦ 3`)
whose image of the homogeneous maximal nowhere dense sublocale `Sublocale.closedSublocale 1` is
not closed in `Fin 4`. -/
def finThreeToFinFourLocalicMap : LocalicMap (Fin 3) (Fin 4) := ⟨finFourToFinThreeFrameHom⟩

private lemma finThreeToFinFourLocalicMap_zero : finThreeToFinFourLocalicMap 0 = 0 := by
  rw [LocalicMap.toFun_def]
  refine le_antisymm (sSup_le fun y hy ↦ ?_) bot_le
  change finFourToFinThreeFrameHom y ≤ 0 at hy
  fin_cases y <;> revert hy <;> decide

private lemma finThreeToFinFourLocalicMap_one : finThreeToFinFourLocalicMap 1 = 1 := by
  refine le_antisymm ?_ (finThreeToFinFourLocalicMap.frameHom_le_iff.mp (by decide))
  rw [LocalicMap.toFun_def]
  refine sSup_le fun y hy ↦ ?_
  change finFourToFinThreeFrameHom y ≤ 1 at hy
  fin_cases y <;> revert hy <;> decide

private lemma finThreeToFinFourLocalicMap_two : finThreeToFinFourLocalicMap 2 = 3 :=
  finThreeToFinFourLocalicMap.map_top

/-- On `Fin 3 → Fin 4`, `finThreeToFinFourLocalicMap` is open, injective, and dense-preserving,
and `Sublocale.closedSublocale (1 : Fin 3)` is homogeneous maximal nowhere dense, while its
localic image is weakly homogeneous maximal nowhere dense yet neither closed nor homogeneous
maximal nowhere dense in `Fin 4`. -/
theorem finThreeToFinFourLocalicMap_counterexample :
    finThreeToFinFourLocalicMap.IsOpen ∧
      Function.Injective finThreeToFinFourLocalicMap ∧
      finThreeToFinFourLocalicMap.PreservesDense ∧
      IsHomogeneousMaximalNowhereDense (Sublocale.closedSublocale (1 : Fin 3)) ∧
      IsWeaklyHomogeneousMaximalNowhereDense
        (finThreeToFinFourLocalicMap.image (Sublocale.closedSublocale (1 : Fin 3))) ∧
      ¬ IsClosedSublocale
          (finThreeToFinFourLocalicMap.image (Sublocale.closedSublocale (1 : Fin 3))) ∧
      ¬ IsHomogeneousMaximalNowhereDense
          (finThreeToFinFourLocalicMap.image (Sublocale.closedSublocale (1 : Fin 3))) := by
  have hf_val : ∀ x : Fin 3,
      finThreeToFinFourLocalicMap x = if x = 0 then 0 else if x = 1 then 1 else 3 := fun x ↦ by
    fin_cases x <;> dsimp only
    · exact finThreeToFinFourLocalicMap_zero
    · exact finThreeToFinFourLocalicMap_one
    · exact finThreeToFinFourLocalicMap_two
  have hopen : finThreeToFinFourLocalicMap.IsOpen := by
    rw [LocalicMap.isOpen_iff]
    intro U hU
    obtain ⟨a, rfl⟩ := isOpenSublocale_iff.mp hU
    fin_cases a
    · change IsOpenSublocale (finThreeToFinFourLocalicMap.image (Sublocale.openSublocale ⊥))
      rw [openSublocale_bot, LocalicMap.image_bot]
      exact isOpenSublocale_bot
    · change IsOpenSublocale
        (finThreeToFinFourLocalicMap.image (Sublocale.openSublocale (1 : Fin 3)))
      have himg : finThreeToFinFourLocalicMap.image (Sublocale.openSublocale (1 : Fin 3)) =
          Sublocale.openSublocale (1 : Fin 4) := by
        ext y
        rw [LocalicMap.mem_image, Sublocale.mem_openSublocale_iff]
        refine ⟨?_, fun hy ↦ ?_⟩
        · rintro ⟨x, hx, rfl⟩
          rw [Sublocale.mem_openSublocale_iff] at hx
          rw [hf_val x]
          fin_cases x <;> revert hx <;> decide
        · fin_cases y
          · exact ⟨0, by rw [Sublocale.mem_openSublocale_iff]; decide,
              finThreeToFinFourLocalicMap_zero⟩
          · exact absurd hy (by decide)
          · exact absurd hy (by decide)
          · exact ⟨2, by rw [Sublocale.mem_openSublocale_iff]; decide,
              finThreeToFinFourLocalicMap_two⟩
      rw [himg]
      exact isOpenSublocale_openSublocale (1 : Fin 4)
    · change IsOpenSublocale
        (finThreeToFinFourLocalicMap.image (Sublocale.openSublocale (2 : Fin 3)))
      have himg : finThreeToFinFourLocalicMap.image (Sublocale.openSublocale (2 : Fin 3)) =
          Sublocale.openSublocale (2 : Fin 4) := by
        ext y
        rw [LocalicMap.mem_image, Sublocale.mem_openSublocale_iff]
        refine ⟨?_, fun hy ↦ ?_⟩
        · rintro ⟨x, -, rfl⟩
          rw [hf_val x]
          fin_cases x <;> decide
        · fin_cases y
          · exact ⟨0, by rw [Sublocale.mem_openSublocale_iff]; decide,
              finThreeToFinFourLocalicMap_zero⟩
          · exact ⟨1, by rw [Sublocale.mem_openSublocale_iff]; decide,
              finThreeToFinFourLocalicMap_one⟩
          · exact absurd hy (by decide)
          · exact ⟨2, by rw [Sublocale.mem_openSublocale_iff]; decide,
              finThreeToFinFourLocalicMap_two⟩
      rw [himg]
      exact isOpenSublocale_openSublocale (2 : Fin 4)
  have hinj : Function.Injective finThreeToFinFourLocalicMap := fun a b hab ↦ by
    rw [hf_val a, hf_val b] at hab
    fin_cases a <;> fin_cases b <;> revert hab <;> decide
  have hdense : finThreeToFinFourLocalicMap.PreservesDense := by
    rw [LocalicMap.preservesDense_iff]
    intro a ha
    rw [isDenseElement_iff] at ha ⊢
    rw [hf_val a]
    fin_cases a <;> revert ha <;> decide
  have hmnd_hom : IsHomogeneousMaximalNowhereDense (Sublocale.closedSublocale (1 : Fin 3)) :=
    isHomogeneousMaximalNowhereDense_closedSublocale_one_fin_three
  have hweak_img : IsWeaklyHomogeneousMaximalNowhereDense
      (finThreeToFinFourLocalicMap.image (Sublocale.closedSublocale (1 : Fin 3))) :=
    hopen.image_isWeaklyHomogeneousMaximalNowhereDense hdense
      hmnd_hom.isWeaklyHomogeneousMaximalNowhereDense
  have hnot_cl :
      ¬ IsClosedSublocale
          (finThreeToFinFourLocalicMap.image (Sublocale.closedSublocale (1 : Fin 3))) := by
    intro hcl
    obtain ⟨c, hc⟩ := isClosedSublocale_iff.mp hcl
    have h1_mem : (1 : Fin 4) ∈
        finThreeToFinFourLocalicMap.image (Sublocale.closedSublocale (1 : Fin 3)) :=
      LocalicMap.mem_image.mpr
        ⟨1, Sublocale.mem_closedSublocale_iff.mpr le_rfl, finThreeToFinFourLocalicMap_one⟩
    have hc_le_one : c ≤ 1 := Sublocale.mem_closedSublocale_iff.mp (hc ▸ h1_mem)
    have h2_mem : (2 : Fin 4) ∈
        finThreeToFinFourLocalicMap.image (Sublocale.closedSublocale (1 : Fin 3)) := by
      rw [hc, Sublocale.mem_closedSublocale_iff]
      exact hc_le_one.trans (by decide : (1 : Fin 4) ≤ 2)
    obtain ⟨x, -, hfx⟩ := LocalicMap.mem_image.mp h2_mem
    rw [hf_val x] at hfx
    fin_cases x <;> revert hfx <;> decide
  exact ⟨hopen, hinj, hdense, hmnd_hom, hweak_img, hnot_cl,
    fun h ↦ hnot_cl h.isClosedSublocale⟩

end HomogeneousPreservationAndReflection

/-! ### Preservation and reflection of inaccessible and almost inaccessible sublocales -/

section InaccessibilityPreservationAndReflection

namespace LocalicMap

variable {L M : Type*} [Order.Frame L] [Order.Frame M]

/-- Open localic maps send `S`-inaccessible sublocales to `(f.image S)`-inaccessible sublocales
for every open sublocale `S : Sublocale L`. -/
theorem IsOpen.image_isInaccessibleSublocale {f : LocalicMap L M} (hf : f.IsOpen)
    {S A : Sublocale L} (hS : IsOpenSublocale S) (hA : IsInaccessibleSublocale A S) :
    IsInaccessibleSublocale (f.image A) (f.image S) :=
  (isOpen_iff.mp hf S hS).isInaccessibleSublocale_self.mono_left (f.image_mono hA.le)

/-- Open localic maps send almost `S`-inaccessible sublocales to almost `(f.image S)`-inaccessible
sublocales for every open sublocale `S : Sublocale L`. -/
theorem IsOpen.image_isAlmostInaccessibleSublocale {f : LocalicMap L M} (hf : f.IsOpen)
    {S A : Sublocale L} (hS : IsOpenSublocale S) (hA : IsAlmostInaccessibleSublocale A S) :
    IsAlmostInaccessibleSublocale (f.image A) (f.image S) :=
  ((isOpen_iff.mp hf S hS).isInaccessibleSublocale_self.mono_left
    (f.image_mono hA.le)).isAlmostInaccessibleSublocale

private lemma image_isNowhereDenseIn_sdiff_of_preimage {f : LocalicMap L M}
    (hf_dense : f.PreservesDense) (hf_weak : f.IsWeaklyOpen) {T : Sublocale M}
    (hT_cl : IsClosedSublocale T) (hT_nd : IsNowhereDenseSublocale T) {N : Sublocale L}
    (hN : IsNowhereDenseIn N ((⊤ : Sublocale L) \ f.preimage T)) :
    IsNowhereDenseIn (f.image N) ((⊤ : Sublocale M) \ T) := by
  have hpreT_cl : IsClosedSublocale (f.preimage T) := f.preimage_isClosedSublocale hT_cl
  have hpreT_nd : IsNowhereDenseSublocale (f.preimage T) :=
    hf_weak.preimage_isNowhereDenseSublocale hT_nd
  have hsdiffL_dense : ((⊤ : Sublocale L) \ f.preimage T).IsDense := by
    rw [top_sdiff', ← isClosedSublocale_iff_closure_eq.mp hpreT_cl]
    exact isNowhereDenseSublocale_hnot_closure_iff.mp hpreT_nd
  have hN_nd : IsNowhereDenseSublocale N :=
    ((isNowhereDenseIn_of_isDense_iff hsdiffL_dense).mp hN).2
  have himgN_nd : IsNowhereDenseSublocale (f.image N) :=
    hf_dense.image_isNowhereDenseSublocale hN_nd
  have himgN_le : f.image N ≤ (⊤ : Sublocale M) \ T := by
    rw [top_sdiff', f.image_le_iff_le_preimage]
    exact (top_sdiff' (f.preimage T) ▸ hN.le).trans (f.hnot_preimage_le_preimage_hnot T)
  have hsdiffM_dense : ((⊤ : Sublocale M) \ T).IsDense := by
    rw [top_sdiff', ← isClosedSublocale_iff_closure_eq.mp hT_cl]
    exact isNowhereDenseSublocale_hnot_closure_iff.mp hT_nd
  exact (isNowhereDenseIn_of_isDense_iff hsdiffM_dense).mpr ⟨himgN_le, himgN_nd⟩

/-- If `f : LocalicMap L M` preserves dense elements and is weakly open and `T : Sublocale M` is
closed and nowhere dense, then `f.preimage` sends `T`-inaccessible sublocales to
`(f.preimage T)`-inaccessible sublocales. -/
theorem preimage_isInaccessibleSublocale {f : LocalicMap L M} (hf_dense : f.PreservesDense)
    (hf_weak : f.IsWeaklyOpen) {T A : Sublocale M} (hT_cl : IsClosedSublocale T)
    (hT_nd : IsNowhereDenseSublocale T) (hA : IsInaccessibleSublocale A T) :
    IsInaccessibleSublocale (f.preimage A) (f.preimage T) := by
  refine isInaccessibleSublocale_iff.mpr ⟨f.preimage_mono hA.le, fun N hN ↦ ?_⟩
  have himgN_nd : IsNowhereDenseIn (f.image N) ((⊤ : Sublocale M) \ T) :=
    image_isNowhereDenseIn_sdiff_of_preimage hf_dense hf_weak hT_cl hT_nd hN
  have hA_meet_bot : A ⊓ (f.image N).closure = ⊥ :=
    (isInaccessibleSublocale_iff.mp hA).2 (f.image N) himgN_nd
  have hNcl_le : N.closure ≤ f.preimage (f.image N).closure := by
    rw [f.closure_image_eq_closedSublocale N, f.preimage_closedSublocale]
    exact Sublocale.closure_le_closedSublocale_iff.mpr <|
      (f.le_preimage_image N).trans <|
        (f.preimage_mono (f.image N).le_closure).trans_eq <| by
          rw [f.closure_image_eq_closedSublocale N, f.preimage_closedSublocale]
  have hpre_meet_bot : f.preimage A ⊓ f.preimage (f.image N).closure = ⊥ := by
    rw [← f.preimage_inf, hA_meet_bot, f.preimage_bot]
  exact le_bot_iff.mp ((inf_le_inf_left (f.preimage A) hNcl_le).trans_eq hpre_meet_bot)

/-- If `f : LocalicMap L M` is open and preserves dense elements and `T : Sublocale M` is closed
and nowhere dense, then `f.preimage` sends almost `T`-inaccessible sublocales to almost
`(f.preimage T)`-inaccessible sublocales. -/
theorem IsOpen.preimage_isAlmostInaccessibleSublocale {f : LocalicMap L M} (hf_open : f.IsOpen)
    (hf_dense : f.PreservesDense) {T A : Sublocale M} (hT_cl : IsClosedSublocale T)
    (hT_nd : IsNowhereDenseSublocale T) (hA : IsAlmostInaccessibleSublocale A T) :
    IsAlmostInaccessibleSublocale (f.preimage A) (f.preimage T) := by
  refine isAlmostInaccessibleSublocale_iff.mpr ⟨f.preimage_mono hA.le, fun N hN ↦ ?_⟩
  have himgN_nd : IsNowhereDenseIn (f.image N) ((⊤ : Sublocale M) \ T) :=
    image_isNowhereDenseIn_sdiff_of_preimage hf_dense hf_open.isWeaklyOpen hT_cl hT_nd hN
  obtain ⟨b, rfl⟩ := isClosedSublocale_iff.mp hT_cl
  have hA_le : A ≤ Sublocale.closedSublocale b ⊓
      (Sublocale.closedSublocale b ⊓ Sublocale.openSublocale (f (sInf (N : Set L)))).closure := by
    have h := (isAlmostInaccessibleSublocale_iff.mp hA).2 (f.image N) himgN_nd
    rwa [closureIn_apply, top_sdiff', f.closure_image_eq_closedSublocale N,
      supplement_closedSublocale] at h
  rw [closureIn_apply, f.preimage_closedSublocale]
  calc f.preimage A
    _ ≤ f.preimage (Sublocale.closedSublocale b ⊓
          (Sublocale.closedSublocale b ⊓
            Sublocale.openSublocale (f (sInf (N : Set L)))).closure) :=
      f.preimage_mono hA_le
    _ = Sublocale.closedSublocale (f.frameHom b) ⊓
          (Sublocale.closedSublocale (f.frameHom b) ⊓
            Sublocale.openSublocale (f.frameHom (f (sInf (N : Set L))))).closure := by
      rw [f.preimage_inf, f.preimage_closedSublocale, hf_open.preimage_closure,
        f.preimage_inf, f.preimage_closedSublocale, f.preimage_openSublocale]
    _ ≤ Sublocale.closedSublocale (f.frameHom b) ⊓
          (Sublocale.closedSublocale (f.frameHom b) ⊓
            Sublocale.openSublocale (sInf (N : Set L))).closure :=
      inf_le_inf_left _ (Sublocale.closure_mono (inf_le_inf_left _
        (Sublocale.openSublocale_le_openSublocale_iff.mpr
          (f.frameHom_apply_le (sInf (N : Set L))))))
    _ = Sublocale.closedSublocale (f.frameHom b) ⊓
          (Sublocale.closedSublocale (f.frameHom b) ⊓
            ((⊤ : Sublocale L) \ N.closure)).closure := by
      rw [top_sdiff', Sublocale.closure_eq_closedSublocale_sInf N, supplement_closedSublocale]

end LocalicMap

/-! #### Counterexample on `Bool × Bool` with the Alexandroff upper-set $T_D$-topology -/

/-- The Alexandroff upper-set topology on `Bool × Bool`, whose open sets are upper sets under the
product order. -/
@[instance_reducible]
def upperBoolProdTopology : TopologicalSpace (Bool × Bool) where
  IsOpen := IsUpperSet
  isOpen_univ := isUpperSet_univ
  isOpen_inter _ _ := IsUpperSet.inter
  isOpen_sUnion _ h := isUpperSet_sUnion h

/-- Open sets in `upperBoolProdTopology` are precisely upper sets of `Bool × Bool`. -/
theorem isOpen_upperBoolProdTopology_iff {s : Set (Bool × Bool)} :
    @IsOpen (Bool × Bool) upperBoolProdTopology s ↔ IsUpperSet s := Iff.rfl

/-- `Bool × Bool` equipped with `upperBoolProdTopology` is a `TDSpace`. -/
theorem tdSpace_upperBoolProd : @TDSpace (Bool × Bool) upperBoolProdTopology := by
  let _ : TopologicalSpace (Bool × Bool) := upperBoolProdTopology
  refine ⟨fun p ↦ ?_⟩
  have hopen : IsOpen (Set.Ici p) := isOpen_upperBoolProdTopology_iff.mpr (IsUpperSet.Ici p)
  have hclosed : IsClosed (Set.Iic p) := by
    rw [← isOpen_compl_iff, isOpen_upperBoolProdTopology_iff]
    intro a b hab ha hbp
    exact ha (hab.trans hbp)
  refine ⟨Set.Ici p, Set.Iic p, hopen, hclosed, ?_⟩
  ext q
  exact ⟨fun h ↦ let hqp := Set.mem_singleton_iff.mp h; ⟨hqp.ge, hqp.le⟩,
    fun ⟨hpq, hqp⟩ ↦ Set.mem_singleton_iff.mpr (le_antisymm hqp hpq)⟩

/-- Counterexample on `M = @TopologicalSpace.Opens (Bool × Bool) upperBoolProdTopology` showing
that an open, dense-preserving, weakly open localic map (`LocalicMap.id M`) does not send almost
`T`-inaccessible sublocales to `(f.preimage T)`-inaccessible sublocales for closed nowhere dense
`T`: taking `T = A = inducedSublocale {(false, false), (true, false)}`, `A` is almost
`T`-inaccessible while `f.preimage A` is not `(f.preimage T)`-inaccessible. -/
theorem upperBoolProd_not_preimage_isInaccessibleSublocale :
    let M := @TopologicalSpace.Opens (Bool × Bool) upperBoolProdTopology
    let f : LocalicMap M M := LocalicMap.id M
    let T : Sublocale M :=
      @inducedSublocale (Bool × Bool) upperBoolProdTopology {p : Bool × Bool | p.2 = false}
    f.IsOpen ∧ f.PreservesDense ∧ f.IsWeaklyOpen ∧
      IsClosedSublocale T ∧ IsNowhereDenseSublocale T ∧
      IsAlmostInaccessibleSublocale T T ∧
      ¬ IsInaccessibleSublocale (f.preimage T) (f.preimage T) := by
  let _ : TopologicalSpace (Bool × Bool) := upperBoolProdTopology
  let _ : TDSpace (Bool × Bool) := tdSpace_upperBoolProd
  let M := TopologicalSpace.Opens (Bool × Bool)
  let f : LocalicMap M M := LocalicMap.id M
  let E : Set (Bool × Bool) := {p : Bool × Bool | p.2 = false}
  let U₀ : M := ⟨Eᶜ, isOpen_upperBoolProdTopology_iff.mpr fun a b hab ha ↦ by
    have hap : a.2 = true := Bool.eq_true_of_not_eq_false ha
    have hbq : b.2 = true := eq_top_iff.mpr ((show (⊤ : Bool) ≤ a.2 from hap.ge).trans hab.2)
    change ¬ b.2 = false
    rw [hbq]
    decide⟩
  have hE_cl : IsClosed E := isOpen_compl_iff.mp U₀.isOpen
  have hT_eq : inducedSublocale E = Sublocale.closedSublocale U₀ :=
    inducedSublocale_of_isClosed hE_cl
  have htop_mem_of_dense : ∀ V : M, IsDenseElement V → (true, true) ∈ V := by
    intro V hV
    by_contra hnot
    have hV_bot : V = ⊥ :=
      TopologicalSpace.Opens.ext <| Set.eq_empty_iff_forall_notMem.mpr fun q hqV ↦
        hnot ((isOpen_upperBoolProdTopology_iff.mp V.isOpen) (le_top : q ≤ (true, true)) hqV)
    have hbot : (⊤ : M) = ⊥ :=
      isDenseElement_iff_forall_inf_eq_bot.mp (hV_bot ▸ hV) ⊤ (bot_inf_eq ⊤)
    have hmem : (true, true) ∈ (⊥ : M) := hbot ▸ Set.mem_univ (true, true)
    exact hmem
  have hU₀_dense : IsDenseElement U₀ := by
    rw [isDenseElement_iff_forall_inf_eq_bot]
    intro W hUW
    refine TopologicalSpace.Opens.ext (Set.eq_empty_iff_forall_notMem.mpr fun q hqW ↦ ?_)
    have httW : (true, true) ∈ W :=
      (isOpen_upperBoolProdTopology_iff.mp W.isOpen) (le_top : q ≤ (true, true)) hqW
    have httU : (true, true) ∈ U₀ := by change ¬ (true : Bool) = false; decide
    have htt : (true, true) ∈ (U₀ ⊓ W : M) := ⟨httU, httW⟩
    rw [hUW] at htt
    exact htt
  have hT_cl : IsClosedSublocale (inducedSublocale E) :=
    hT_eq ▸ isClosedSublocale_closedSublocale U₀
  have hT_nd : IsNowhereDenseSublocale (inducedSublocale E) :=
    hT_eq ▸ isNowhereDenseSublocale_closedSublocale_iff.mpr hU₀_dense
  have hsInf_U₀ : sInf ((Sublocale.closedSublocale U₀ : Sublocale M) : Set M) = U₀ :=
    le_antisymm
      (sInf_le (Sublocale.mem_closedSublocale_iff.mpr le_rfl))
      (le_sInf fun _ hz ↦ Sublocale.mem_closedSublocale_iff.mp hz)
  have hT_almost : IsAlmostInaccessibleSublocale (inducedSublocale E) (inducedSublocale E) := by
    rw [hT_eq, isAlmostInaccessibleSublocale_iff_himp_sInf_le
      (isClosedSublocale_closedSublocale U₀) le_rfl, hsInf_U₀]
    intro V hV_in
    rw [top_sdiff', supplement_closedSublocale] at hV_in
    have hU₀_open_dense : (Sublocale.openSublocale U₀).IsDense :=
      isDenseElement_iff_openSublocale_isDense.mp hU₀_dense
    obtain ⟨hV_mem_open, hV_dense⟩ := (isDenseElementIn_of_isDense_iff hU₀_open_dense).mp hV_in
    have hUV : U₀ ⇨ V = V := Sublocale.mem_openSublocale_iff.mp hV_mem_open
    have httV : (true, true) ∈ V := htop_mem_of_dense V hV_dense
    let W₁ : M :=
      ⟨Set.Ici (true, false), isOpen_upperBoolProdTopology_iff.mpr (IsUpperSet.Ici (true, false))⟩
    have htf_in_V : (true, false) ∈ V := by
      have hW₁_le : W₁ ≤ U₀ ⇨ V := le_himp_iff.mpr fun q ⟨hqW, hqU⟩ ↦ by
        have hq1 : q.1 = true := eq_top_iff.mpr hqW.1
        have hq2 : q.2 = true := Bool.eq_true_of_not_eq_false hqU
        have hq : q = (true, true) := Prod.ext hq1 hq2
        exact hq ▸ httV
      rw [hUV] at hW₁_le
      exact hW₁_le ⟨le_rfl, le_rfl⟩
    intro p hp
    by_contra hpU
    have hp2 : p.2 = false := by
      cases h : p.2
      · rfl
      · exfalso
        exact hpU (by change ¬ p.2 = false; rw [h]; decide)
    have hp_le : p ≤ (true, false) := ⟨le_top, hp2 ▸ le_rfl⟩
    have htf_himp : (true, false) ∈ V ⇨ U₀ :=
      (isOpen_upperBoolProdTopology_iff.mp (V ⇨ U₀).isOpen) hp_le hp
    have htf_U₀ : (true, false) ∈ U₀ :=
      (himp_inf_le (a := V) (b := U₀)) ⟨htf_himp, htf_in_V⟩
    exact htf_U₀ rfl
  have hnot_inac : ¬ IsInaccessibleSublocale (f.preimage (inducedSublocale E))
      (f.preimage (inducedSublocale E)) := by
    rw [LocalicMap.preimage_id, hT_eq,
      isInaccessibleSublocale_iff_forall_isDenseElementIn_inf_closedSublocale le_rfl]
    intro hall
    let V₂ : M :=
      ⟨Set.Ici (true, false), isOpen_upperBoolProdTopology_iff.mpr (IsUpperSet.Ici (true, false))⟩
    have hV₂_dense : IsDenseElement V₂ := by
      rw [isDenseElement_iff_forall_inf_eq_bot]
      intro W hVW
      refine TopologicalSpace.Opens.ext (Set.eq_empty_iff_forall_notMem.mpr fun q hqW ↦ ?_)
      have httW : (true, true) ∈ W :=
        (isOpen_upperBoolProdTopology_iff.mp W.isOpen) (le_top : q ≤ (true, true)) hqW
      have httV : (true, true) ∈ V₂ := ⟨le_rfl, le_top⟩
      have htt : (true, true) ∈ (V₂ ⊓ W : M) := ⟨httV, httW⟩
      rw [hVW] at htt
      exact htt
    have hV₂_open : V₂ ∈ Sublocale.openSublocale U₀ := by
      rw [Sublocale.mem_openSublocale_iff]
      refine le_antisymm (fun q hq ↦ ?_) le_himp
      by_cases hq1 : q.1 = true
      · exact ⟨hq1 ▸ le_rfl, bot_le⟩
      · exfalso
        have hq1_f : q.1 = false := Bool.eq_false_iff.mpr hq1
        have hq_le : q ≤ (false, true) := ⟨hq1_f ▸ le_rfl, le_top⟩
        have hft_himp : (false, true) ∈ U₀ ⇨ V₂ :=
          (isOpen_upperBoolProdTopology_iff.mp (U₀ ⇨ V₂).isOpen) hq_le hq
        have hft_U₀ : (false, true) ∈ U₀ := by change ¬ (true : Bool) = false; decide
        have hft_V₂ : (false, true) ∈ V₂ :=
          (himp_inf_le (a := U₀) (b := V₂)) ⟨hft_himp, hft_U₀⟩
        exact absurd hft_V₂.1 (by decide)
    have hU₀_open_dense : (Sublocale.openSublocale U₀).IsDense :=
      isDenseElement_iff_openSublocale_isDense.mp hU₀_dense
    have hV₂_in : IsDenseElementIn
        ((⊤ : Sublocale M) \ Sublocale.closedSublocale U₀) V₂ := by
      rw [top_sdiff', supplement_closedSublocale, isDenseElementIn_of_isDense_iff hU₀_open_dense]
      exact ⟨hV₂_open, hV₂_dense⟩
    have hbot := hall V₂ hV₂_in
    rw [← closedSublocale_sup, closedSublocale_eq_bot_iff] at hbot
    have hff : (false, false) ∈ (U₀ ⊔ V₂ : M) := hbot ▸ Set.mem_univ (false, false)
    rcases hff with hffU | hffV
    · exact hffU rfl
    · exact absurd hffV.1 (by decide)
  exact ⟨LocalicMap.isOpen_id, LocalicMap.preservesDense_id, LocalicMap.isWeaklyOpen_id,
    hT_cl, hT_nd, hT_almost, hnot_inac⟩

end InaccessibilityPreservationAndReflection

end Papers.arxiv_2403_05508
