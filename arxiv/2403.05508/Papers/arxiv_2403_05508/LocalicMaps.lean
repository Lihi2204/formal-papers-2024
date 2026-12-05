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

public import PaperLib.Order.Frame.Subframe
public import Papers.arxiv_2403_05508.RelativeSublocales

/-!
# Localic Maps, Sublocale Direct and Inverse Images, and Openness

Bundled localic maps, sublocale direct image and preimage adjunction, coframe homomorphism laws for
`LocalicMap.preimage`, Frobenius reciprocity for open localic maps, weak openness, and commutation
of preimage with closure under standard Lean axioms for Mbekezeli Nxumalo, *On maximal nowhere
dense sublocales* (`arXiv:2403.05508v1`).

## Main declarations

- `Papers.«arxiv-2403.05508».LocalicMap`, `Papers.«arxiv-2403.05508».LocalicMap.image`,
  `Papers.«arxiv-2403.05508».LocalicMap.preimage`: localic maps between frames and induced
  direct-image and preimage maps on sublocales.
- `Papers.«arxiv-2403.05508».LocalicMap.IsOpen`,
  `Papers.«arxiv-2403.05508».LocalicMap.PreservesDense`,
  `Papers.«arxiv-2403.05508».LocalicMap.IsWeaklyOpen`,
  `Papers.«arxiv-2403.05508».LocalicMap.IsOpen.leftAdjoint`,
  `Papers.«arxiv-2403.05508».LocalicMap.IsOpen.preimage_closure`: openness, dense-element
  preservation, weak openness, Frobenius left adjoint, and preimage-closure commutation.

## Source correspondence

- Section 1 (`Preliminaries`, lines 151 and 164) and Section 6 (`Preservation of maximal nowhere
  density`, lines 944 and 948) of `main.tex` (`arXiv:2403.05508v1`).
-/

public section

namespace Papers.arxiv_2403_05508

/-! ### Localic maps, openness, weak openness, and sublocale image/preimage -/

/-- A localic map `f : LocalicMap L M` is an infimum-preserving map whose left adjoint
`h : FrameHom M L` is a frame homomorphism (bundled as `f.frameHom`). -/
structure LocalicMap (L M : Type*) [Order.Frame L] [Order.Frame M] where
  /-- Underlying associated frame homomorphism `f* : FrameHom M L`. -/
  frameHom : FrameHom M L

section LocalicMaps

variable {L M : Type*} [Order.Frame L] [Order.Frame M]

namespace LocalicMap

/-- Underlying monotone point-free map `f : L → M` (right adjoint to `f.frameHom`). -/
def toFun (f : LocalicMap L M) (a : L) : M := sSup {y : M | f.frameHom y ≤ a}

instance instCoeFun : CoeFun (LocalicMap L M) (fun _ ↦ L → M) where
  coe := toFun

/-- Unfolding equation for `LocalicMap.toFun`. -/
theorem toFun_def (f : LocalicMap L M) (a : L) : f a = sSup {y : M | f.frameHom y ≤ a} := by rfl

/-- Adjunction `f.frameHom y ≤ a ↔ y ≤ f a` characterizing `f : LocalicMap L M`. -/
theorem frameHom_le_iff (f : LocalicMap L M) {y : M} {a : L} :
    f.frameHom y ≤ a ↔ y ≤ f a where
  mp h := le_sSup h
  mpr h := by
    have hsup : f.frameHom (f a) ≤ a := by
      change f.frameHom (sSup {y : M | f.frameHom y ≤ a}) ≤ a
      rw [map_sSup]
      exact sSup_le fun _ ⟨y, hy, hyeq⟩ ↦ hyeq ▸ hy
    exact (OrderHomClass.mono f.frameHom h).trans hsup

/-- Galois connection between `f.frameHom` and `f`. -/
theorem gc (f : LocalicMap L M) : GaloisConnection f.frameHom f := fun _ _ ↦ f.frameHom_le_iff

/-- `f.frameHom y ≤ f.frameHom (f a)` / unit: `y ≤ f (f.frameHom y)`. -/
theorem le_apply_frameHom (f : LocalicMap L M) (y : M) : y ≤ f (f.frameHom y) :=
  f.gc.le_u_l y

/-- Counit: `f.frameHom (f a) ≤ a`. -/
theorem frameHom_apply_le (f : LocalicMap L M) (a : L) : f.frameHom (f a) ≤ a :=
  f.gc.l_u_le a

/-- Monotonicity of a localic map. -/
theorem monotone (f : LocalicMap L M) : Monotone f := f.gc.monotone_u

/-- A localic map preserves `⊤`. -/
@[simp] theorem map_top (f : LocalicMap L M) : f ⊤ = ⊤ := f.gc.u_top

/-- A localic map preserves binary infima. -/
@[simp] theorem map_inf (f : LocalicMap L M) (a b : L) : f (a ⊓ b) = f a ⊓ f b :=
  f.gc.u_inf

/-- A localic map preserves arbitrary infima. -/
theorem map_sInf (f : LocalicMap L M) (s : Set L) : f (sInf s) = ⨅ a ∈ s, f a :=
  f.gc.u_sInf

/-- Extensionality for `LocalicMap L M` on underlying point-free functions `L → M`. -/
@[ext] theorem ext {f g : LocalicMap L M} (h : ∀ a : L, f a = g a) : f = g := by
  cases f with | mk hf =>
  cases g with | mk hg =>
  congr 1
  ext y
  exact GaloisConnection.l_unique (LocalicMap.gc ⟨hf⟩) (LocalicMap.gc ⟨hg⟩) h

/-- Heyting compatibility `f (f.frameHom y ⇨ a) = y ⇨ f a` (Picado–Pultr). -/
theorem map_frameHom_himp (f : LocalicMap L M) (y : M) (a : L) :
    f (f.frameHom y ⇨ a) = y ⇨ f a := by
  refine le_antisymm ?_ ?_
  · rw [le_himp_iff, ← f.frameHom_le_iff, InfHomClass.map_inf f.frameHom]
    exact (inf_le_inf_right _ (f.frameHom_apply_le _)).trans himp_inf_le
  · rw [← f.frameHom_le_iff, le_himp_iff, ← InfHomClass.map_inf f.frameHom]
    exact (OrderHomClass.mono f.frameHom himp_inf_le).trans (f.frameHom_apply_le a)

/-- When `f` is injective, `f.frameHom (f a) = a` for all `a : L`. -/
theorem frameHom_apply_eq_of_injective (f : LocalicMap L M) (hinj : Function.Injective f) (a : L) :
    f.frameHom (f a) = a := by
  apply hinj
  exact le_antisymm (f.monotone (f.frameHom_apply_le a)) (f.le_apply_frameHom (f a))

/-- Surjectivity of `f.frameHom` is equivalent to injectivity of `f`. -/
theorem injective_iff_surjective_frameHom (f : LocalicMap L M) :
    Function.Injective f ↔ Function.Surjective f.frameHom where
  mp hinj a := ⟨f a, f.frameHom_apply_eq_of_injective hinj a⟩
  mpr hsurj a₁ a₂ h := by
    obtain ⟨y₁, rfl⟩ := hsurj a₁
    obtain ⟨y₂, rfl⟩ := hsurj a₂
    have hle : ∀ u v : M, f (f.frameHom u) ≤ f (f.frameHom v) → f.frameHom u ≤ f.frameHom v :=
      fun u v huv ↦ f.frameHom_le_iff.mpr ((f.le_apply_frameHom u).trans huv)
    exact le_antisymm (hle y₁ y₂ h.le) (hle y₂ y₁ h.ge)

/-- When `f` is surjective, `f (f.frameHom y) = y` for all `y : M`. -/
theorem apply_frameHom_eq_of_surjective (f : LocalicMap L M) (hsurj : Function.Surjective f)
    (y : M) : f (f.frameHom y) = y := by
  obtain ⟨a, rfl⟩ := hsurj y
  exact le_antisymm (f.monotone (f.frameHom_apply_le a)) (f.le_apply_frameHom (f a))

/-- Surjectivity of `f` is equivalent to injectivity of `f.frameHom`. -/
theorem surjective_iff_injective_frameHom (f : LocalicMap L M) :
    Function.Surjective f ↔ Function.Injective f.frameHom where
  mp hsurj y₁ y₂ h := by
    rw [← f.apply_frameHom_eq_of_surjective hsurj y₁,
      ← f.apply_frameHom_eq_of_surjective hsurj y₂, h]
  mpr hinj y := ⟨f.frameHom y, hinj <|
    le_antisymm (f.frameHom_apply_le (f.frameHom y))
      (OrderHomClass.mono f.frameHom (f.le_apply_frameHom y))⟩

/-- Localic direct image $f[S]$ of `S : Sublocale L` under `f : LocalicMap L M`. -/
def image (f : LocalicMap L M) (S : Sublocale L) : Sublocale M where
  carrier := f '' (S : Set L)
  sInf_mem' t ht := by
    let u : Set L := {a : L | a ∈ S ∧ f a ∈ t}
    have htu : f '' u = t := Set.Subset.antisymm (by rintro _ ⟨a, ha, rfl⟩; exact ha.2)
      (fun y hy ↦ let ⟨a, haS, hfa⟩ := ht hy; ⟨a, ⟨haS, hfa.symm ▸ hy⟩, hfa⟩)
    rw [← htu, sInf_image]
    refine ⟨sInf u, S.sInf_mem (fun a ha ↦ ha.1), ?_⟩
    rw [f.map_sInf]
  himp_mem' := fun y _ ⟨a, haS, hfa⟩ ↦
    ⟨f.frameHom y ⇨ a, S.himp_mem haS, by rw [f.map_frameHom_himp, hfa]⟩

/-- Underlying set of `f.image S`. -/
@[simp] theorem coe_image (f : LocalicMap L M) (S : Sublocale L) :
    ((f.image S : Sublocale M) : Set M) = f '' (S : Set L) := by rfl

/-- Membership in `f.image S`. -/
@[simp] theorem mem_image {f : LocalicMap L M} {S : Sublocale L} {y : M} :
    y ∈ f.image S ↔ ∃ a ∈ S, f a = y := by rfl

/-- `f.image` is monotone. -/
theorem image_mono (f : LocalicMap L M) : Monotone f.image :=
  fun _ _ hST _ ⟨a, haS, hfa⟩ ↦ ⟨a, hST haS, hfa⟩

/-- `f.image ⊥ = ⊥`. -/
@[simp] theorem image_bot (f : LocalicMap L M) : f.image ⊥ = ⊥ := by
  ext y
  simp only [mem_image, Sublocale.mem_bot_iff]
  exact ⟨by rintro ⟨a, rfl, rfl⟩; exact f.map_top, fun hy ↦ ⟨⊤, rfl, hy ▸ f.map_top⟩⟩

/-- `f.image S = ⊥` if and only if `S = ⊥`. -/
@[simp] theorem image_eq_bot_iff {f : LocalicMap L M} {S : Sublocale L} :
    f.image S = ⊥ ↔ S = ⊥ where
  mp h := by
    rw [eq_bot_iff]
    intro a haS
    have hmem : f a ∈ (⊥ : Sublocale M) := h ▸ mem_image.mpr ⟨a, haS, rfl⟩
    have htop : f a = ⊤ := Sublocale.mem_bot_iff.mp hmem
    have hle : ⊤ ≤ f a := htop.ge
    rw [← f.frameHom_le_iff, TopHomClass.map_top f.frameHom] at hle
    exact Sublocale.mem_bot_iff.mpr (top_le_iff.mp hle)
  mpr h := h ▸ f.image_bot

/-- `f.image (S ⊓ T) ≤ f.image S ⊓ f.image T`. -/
theorem image_inf_le (f : LocalicMap L M) (S T : Sublocale L) :
    f.image (S ⊓ T) ≤ f.image S ⊓ f.image T :=
  le_inf (f.image_mono inf_le_left) (f.image_mono inf_le_right)

/-- `f.image (Sublocale.closedSublocale a) ≤ Sublocale.closedSublocale (f a)`. -/
theorem image_closedSublocale_le (f : LocalicMap L M) (a : L) :
    f.image (Sublocale.closedSublocale a) ≤ Sublocale.closedSublocale (f a) := by
  rintro _ ⟨x, hx, rfl⟩
  rw [SetLike.mem_coe, Sublocale.mem_closedSublocale_iff] at hx
  exact Sublocale.mem_closedSublocale_iff.mpr (f.monotone hx)

/-- Closure of `f.image (Sublocale.closedSublocale a)` is `Sublocale.closedSublocale (f a)`. -/
@[simp] theorem closure_image_closedSublocale (f : LocalicMap L M) (a : L) :
    (f.image (Sublocale.closedSublocale a)).closure = Sublocale.closedSublocale (f a) := by
  refine le_antisymm
    (Sublocale.closure_le_closedSublocale_iff.mpr (f.image_closedSublocale_le a)) ?_
  rw [Sublocale.closure_eq_closedSublocale_sInf (f.image (Sublocale.closedSublocale a)),
    Sublocale.closedSublocale_le_closedSublocale_iff]
  exact sInf_le (mem_image.mpr ⟨a, Sublocale.mem_closedSublocale_iff.mpr le_rfl, rfl⟩)

/-- `f.image S.closure ≤ (f.image S).closure` for all `S : Sublocale L`. -/
theorem image_closure_le_closure_image (f : LocalicMap L M) (S : Sublocale L) :
    f.image S.closure ≤ (f.image S).closure := by
  rw [Sublocale.closure_eq_closedSublocale_sInf S,
    Sublocale.closure_eq_closedSublocale_sInf (f.image S)]
  refine (f.image_closedSublocale_le _).trans
    (Sublocale.closedSublocale_le_closedSublocale_iff.mpr ?_)
  exact sInf_le (mem_image.mpr ⟨sInf (S : Set L), S.sInf_mem (Set.Subset.refl _), rfl⟩)

/-- Closure of `f.image S` equals `Sublocale.closedSublocale (f (sInf S))`. -/
theorem closure_image_eq_closedSublocale (f : LocalicMap L M) (S : Sublocale L) :
    (f.image S).closure = Sublocale.closedSublocale (f (sInf (S : Set L))) := by
  refine le_antisymm ?_ ?_
  · rw [Sublocale.closure_eq_closedSublocale_sInf (f.image S)]
    refine Sublocale.closedSublocale_le_closedSublocale_iff.mpr (le_sInf ?_)
    rintro _ ⟨a, haS, rfl⟩
    exact f.monotone (sInf_le haS)
  · have hsInf : sInf (S : Set L) ∈ S := S.sInf_mem (Set.Subset.refl _)
    rw [Sublocale.closure_eq_closedSublocale_sInf (f.image S),
      Sublocale.closedSublocale_le_closedSublocale_iff]
    exact sInf_le (mem_image.mpr ⟨sInf (S : Set L), hsInf, rfl⟩)

/-- Localic preimage $f_{-1}[T]$ of `T : Sublocale M` under `f : LocalicMap L M`. -/
def preimage (f : LocalicMap L M) (T : Sublocale M) : Sublocale L :=
  sSup {A : Sublocale L | (A : Set L) ⊆ f ⁻¹' (T : Set M)}

/-- For any `T : Sublocale M`, `f.preimage T` is contained in `f ⁻¹' T`. -/
theorem preimage_subset (f : LocalicMap L M) (T : Sublocale M) :
    ((f.preimage T : Sublocale L) : Set L) ⊆ f ⁻¹' (T : Set M) := by
  let 𝒜 : Set (Sublocale L) := {A : Sublocale L | (A : Set L) ⊆ f ⁻¹' (T : Set M)}
  let U : Set L := ⋃ A ∈ 𝒜, (A : Set L)
  have hU_himp : ∀ a : L, ∀ x ∈ U, a ⇨ x ∈ U := fun a x hx ↦ by
    obtain ⟨A, hA, hxA⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨A, hA, A.himp_mem hxA⟩
  have hU_sub : U ⊆ f ⁻¹' (T : Set M) := Set.iUnion₂_subset fun _ hA ↦ hA
  let C : Sublocale L :=
    { carrier := {x : L | ∃ u ⊆ U, sInf u = x}
      sInf_mem' := fun (s : Set L) hs ↦ by
        refine ⟨⋃ x : s, (hs x.2).choose,
          Set.iUnion_subset fun x ↦ (hs x.2).choose_spec.1, ?_⟩
        rw [sInf_iUnion]
        refine le_antisymm (le_sInf fun x hx ↦ ?_) (le_iInf fun x : s ↦ ?_)
        · rw [← (hs hx).choose_spec.2]
          exact iInf_le (fun z : s ↦ sInf (hs z.2).choose) ⟨x, hx⟩
        · calc sInf s
            _ ≤ (x : L) := sInf_le x.2
            _ = sInf (hs x.2).choose := (hs x.2).choose_spec.2.symm
      himp_mem' := fun a b ⟨u, huU, hub⟩ ↦ by
        refine ⟨(fun x ↦ a ⇨ x) '' u, by rintro _ ⟨x, hxu, rfl⟩; exact hU_himp a x (huU hxu), ?_⟩
        rw [← hub, sInf_image]
        refine le_antisymm (le_himp_iff.mpr (le_sInf fun x hxu ↦ ?_))
          (le_iInf fun x ↦ le_iInf fun hxu ↦ himp_le_himp_left (sInf_le hxu))
        exact le_himp_iff.mp (iInf₂_le x hxu) }
  have hC_mem : (C : Set L) ⊆ f ⁻¹' (T : Set M) := by
    rintro x ⟨u, huU, rfl⟩
    rw [Set.mem_preimage, SetLike.mem_coe, f.map_sInf, ← sInf_image]
    exact T.sInf_mem (by rintro _ ⟨y, hyu, rfl⟩; exact hU_sub (huU hyu))
  have hle : f.preimage T ≤ C :=
    sSup_le fun A hA x hx ↦ ⟨{x}, Set.singleton_subset_iff.mpr (Set.mem_iUnion₂.mpr ⟨A, hA, hx⟩),
      sInf_singleton⟩
  exact (SetLike.coe_subset_coe.mpr hle).trans hC_mem

/-- Adjunction `f.image S ≤ T ↔ S ≤ f.preimage T` between localic image and preimage. -/
theorem image_le_iff_le_preimage (f : LocalicMap L M) {S : Sublocale L} {T : Sublocale M} :
    f.image S ≤ T ↔ S ≤ f.preimage T where
  mp h := le_sSup (Set.image_subset_iff.mp (SetLike.coe_subset_coe.mpr h))
  mpr h := SetLike.coe_subset_coe.mp <|
    Set.image_subset_iff.mpr ((SetLike.coe_subset_coe.mpr h).trans (f.preimage_subset T))

/-- Galois connection between `f.image` and `f.preimage`. -/
theorem gc_image_preimage (f : LocalicMap L M) : GaloisConnection f.image f.preimage :=
  fun _ _ ↦ f.image_le_iff_le_preimage

/-- `f.preimage` is monotone. -/
theorem preimage_mono (f : LocalicMap L M) : Monotone f.preimage :=
  f.gc_image_preimage.monotone_u

/-- `f.preimage` preserves `⊤`. -/
@[simp] theorem preimage_top (f : LocalicMap L M) : f.preimage ⊤ = ⊤ :=
  f.gc_image_preimage.u_top

/-- `f.preimage` preserves binary meets. -/
@[simp] theorem preimage_inf (f : LocalicMap L M) (T₁ T₂ : Sublocale M) :
    f.preimage (T₁ ⊓ T₂) = f.preimage T₁ ⊓ f.preimage T₂ :=
  f.gc_image_preimage.u_inf

/-- Preimage of a closed sublocale:
`f.preimage (Sublocale.closedSublocale b) = Sublocale.closedSublocale (f.frameHom b)`. -/
@[simp] theorem preimage_closedSublocale (f : LocalicMap L M) (b : M) :
    f.preimage (Sublocale.closedSublocale b) = Sublocale.closedSublocale (f.frameHom b) := by
  refine le_antisymm ?_ ?_
  · intro a ha
    have hmem : f a ∈ Sublocale.closedSublocale b := f.preimage_subset _ ha
    rw [Sublocale.mem_closedSublocale_iff] at hmem ⊢
    exact f.frameHom_le_iff.mpr hmem
  · refine f.image_le_iff_le_preimage.mp ?_
    rintro _ ⟨a, ha, rfl⟩
    rw [SetLike.mem_coe, Sublocale.mem_closedSublocale_iff] at ha
    exact Sublocale.mem_closedSublocale_iff.mpr (f.frameHom_le_iff.mp ha)

/-- Preimage of `⊥` under any localic map is `⊥`. -/
@[simp] theorem preimage_bot (f : LocalicMap L M) : f.preimage ⊥ = ⊥ := by
  rw [eq_bot_iff]
  intro a ha
  have htop : f a = ⊤ := Sublocale.mem_bot_iff.mp (f.preimage_subset ⊥ ha)
  exact Sublocale.mem_bot_iff.mpr (top_le_iff.mp <|
    (TopHomClass.map_top f.frameHom).symm.trans_le (f.frameHom_le_iff.mpr htop.ge))

/-- Preimage of an open sublocale: `f.preimage (Sublocale.openSublocale b) = openSublocale (f* b)`.
-/
@[simp] theorem preimage_openSublocale (f : LocalicMap L M) (b : M) :
    f.preimage (Sublocale.openSublocale b) = Sublocale.openSublocale (f.frameHom b) := by
  refine le_antisymm ?_ ?_
  · have hdisj :
        f.preimage (Sublocale.openSublocale b) ⊓ Sublocale.closedSublocale (f.frameHom b) = ⊥ := by
      rw [← f.preimage_closedSublocale b, ← f.preimage_inf,
        inf_comm (Sublocale.openSublocale b), Sublocale.closedSublocale_inf_openSublocale,
        f.preimage_bot]
    exact ((isComplementedSublocale_closedSublocale (f.frameHom b)).inf_eq_bot_iff_le_hnot.mp
      hdisj).trans_eq (supplement_closedSublocale _)
  · refine f.image_le_iff_le_preimage.mp ?_
    rintro _ ⟨a, ha, rfl⟩
    rw [SetLike.mem_coe, Sublocale.mem_openSublocale_iff] at ha
    rw [Sublocale.mem_openSublocale_iff, ← f.map_frameHom_himp, ha]

private lemma isCompl_closedSublocale_sup_openSublocale {α : Type*} [Order.Frame α] (a b : α) :
    IsCompl (Sublocale.closedSublocale a ⊔ Sublocale.openSublocale b)
      (Sublocale.openSublocale a ⊓ Sublocale.closedSublocale b) :=
  (Sublocale.isCompl_closedSublocale_openSublocale a).sup_inf
    (Sublocale.isCompl_closedSublocale_openSublocale b).symm

/-- Preimage of an elementary sublocale `closedSublocale a ⊔ openSublocale b`. -/
theorem preimage_closedSublocale_sup_openSublocale (f : LocalicMap L M) (a b : M) :
    f.preimage (Sublocale.closedSublocale a ⊔ Sublocale.openSublocale b) =
      Sublocale.closedSublocale (f.frameHom a) ⊔ Sublocale.openSublocale (f.frameHom b) := by
  refine le_antisymm ?_ ?_
  · have hc := isCompl_closedSublocale_sup_openSublocale (f.frameHom a) (f.frameHom b)
    have hdisj :
        f.preimage (Sublocale.closedSublocale a ⊔ Sublocale.openSublocale b) ⊓
          (Sublocale.openSublocale (f.frameHom a) ⊓
            Sublocale.closedSublocale (f.frameHom b)) = ⊥ := by
      rw [← f.preimage_openSublocale a, ← f.preimage_closedSublocale b, ← f.preimage_inf,
        ← f.preimage_inf, (isCompl_closedSublocale_sup_openSublocale a b).inf_eq_bot,
        f.preimage_bot]
    calc f.preimage (Sublocale.closedSublocale a ⊔ Sublocale.openSublocale b)
      _ = f.preimage (Sublocale.closedSublocale a ⊔ Sublocale.openSublocale b) ⊓ ⊤ :=
        (inf_top_eq _).symm
      _ = f.preimage (Sublocale.closedSublocale a ⊔ Sublocale.openSublocale b) ⊓
            ((Sublocale.closedSublocale (f.frameHom a) ⊔
                Sublocale.openSublocale (f.frameHom b)) ⊔
              (Sublocale.openSublocale (f.frameHom a) ⊓
                Sublocale.closedSublocale (f.frameHom b))) := by
        rw [hc.sup_eq_top]
      _ ≤ Sublocale.closedSublocale (f.frameHom a) ⊔ Sublocale.openSublocale (f.frameHom b) := by
        rw [inf_sup_left, hdisj, sup_bot_eq]; exact inf_le_right
  · rw [← f.preimage_closedSublocale a, ← f.preimage_openSublocale b]
    exact sup_le (f.preimage_mono le_sup_left) (f.preimage_mono le_sup_right)

private lemma mem_sup_sublocale_iff {α : Type*} [Order.Frame α] {A B : Sublocale α} {x : α} :
    x ∈ A ⊔ B ↔ ∃ a ∈ A, ∃ b ∈ B, a ⊓ b = x := by
  let C : Sublocale α :=
    { carrier := {x : α | ∃ a ∈ A, ∃ b ∈ B, a ⊓ b = x}
      sInf_mem' := fun s hs ↦ by
        refine ⟨⨅ x : s, (hs x.2).choose, A.iInf_mem fun x ↦ (hs x.2).choose_spec.1,
          ⨅ x : s, (hs x.2).choose_spec.2.choose,
          B.iInf_mem fun x ↦ (hs x.2).choose_spec.2.choose_spec.1, ?_⟩
        rw [← iInf_inf_eq, iInf_congr fun x ↦ (hs x.2).choose_spec.2.choose_spec.2,
          ← sInf_eq_iInf']
      himp_mem' := fun z _ ⟨a, ha, b, hb, hab⟩ ↦
        ⟨z ⇨ a, A.himp_mem ha, z ⇨ b, B.himp_mem hb, by rw [← himp_inf_distrib, hab]⟩ }
  have hAC : A ≤ C := fun a ha ↦ ⟨a, ha, ⊤, B.top_mem, inf_top_eq a⟩
  have hBC : B ≤ C := fun b hb ↦ ⟨⊤, A.top_mem, b, hb, top_inf_eq b⟩
  have heq : A ⊔ B = C := le_antisymm (sup_le hAC hBC) (fun _ ⟨a, ha, b, hb, hab⟩ ↦
    hab ▸ (A ⊔ B).inf_mem ((le_sup_left : A ≤ A ⊔ B) ha) ((le_sup_right : B ≤ A ⊔ B) hb))
  exact heq ▸ Iff.rfl

private lemma sublocale_eq_iInf_closedSublocale_sup_openSublocale (T : Sublocale M) :
    T = ⨅ x : M, Sublocale.closedSublocale (T.toNucleus x) ⊔ Sublocale.openSublocale x := by
  refine le_antisymm (le_iInf fun x ↦ ?_) (fun x hx ↦ ?_)
  · have hc := isCompl_closedSublocale_sup_openSublocale (T.toNucleus x) x
    have hdisj :
        T ⊓ (Sublocale.openSublocale (T.toNucleus x) ⊓ Sublocale.closedSublocale x) = ⊥ := by
      rw [eq_bot_iff]
      intro z hz
      rw [Sublocale.mem_inf, Sublocale.mem_inf, Sublocale.mem_openSublocale_iff,
        Sublocale.mem_closedSublocale_iff] at hz
      have hz_eq : T.toNucleus z = z := congrArg Subtype.val (T.restrict_of_mem hz.1)
      have hle : T.toNucleus x ≤ z := (T.toNucleus.monotone hz.2.2).trans_eq hz_eq
      exact Sublocale.mem_bot_iff.mpr (hz.2.1.symm.trans (himp_eq_top_iff.mpr hle))
    calc T
      _ = T ⊓ ⊤ := (inf_top_eq T).symm
      _ = T ⊓ ((Sublocale.closedSublocale (T.toNucleus x) ⊔ Sublocale.openSublocale x) ⊔
            (Sublocale.openSublocale (T.toNucleus x) ⊓ Sublocale.closedSublocale x)) := by
        rw [hc.sup_eq_top]
      _ ≤ Sublocale.closedSublocale (T.toNucleus x) ⊔ Sublocale.openSublocale x := by
        rw [inf_sup_left, hdisj, sup_bot_eq]; exact inf_le_right
  · have hmem : x ∈ Sublocale.closedSublocale (T.toNucleus x) ⊔ Sublocale.openSublocale x :=
      Sublocale.mem_iInf.mp hx x
    obtain ⟨u, hu, v, hv, huv⟩ := mem_sup_sublocale_iff.mp hmem
    rw [Sublocale.mem_closedSublocale_iff] at hu
    rw [Sublocale.mem_openSublocale_iff] at hv
    have hv_top : v = ⊤ := hv.symm.trans (himp_eq_top_iff.mpr (huv ▸ inf_le_right))
    have hle : T.toNucleus x ≤ x := by
      calc T.toNucleus x
        _ ≤ u := hu
        _ = u ⊓ ⊤ := (inf_top_eq u).symm
        _ = u ⊓ v := by rw [hv_top]
        _ = x := huv
    have hx_mem : T.toNucleus x ∈ T :=
      SetLike.mem_coe.mp (T.range_toNucleus ▸ Set.mem_range_self x)
    exact le_antisymm hle T.toNucleus.le_apply ▸ hx_mem

private lemma openSublocale_sup {α : Type*} [Order.Frame α] (a b : α) :
    Sublocale.openSublocale (a ⊔ b) = Sublocale.openSublocale a ⊔ Sublocale.openSublocale b := by
  rw [← sSup_pair, Sublocale.openSublocale_sSup, Set.image_pair, sSup_pair]

private lemma preimage_iInf {ι : Sort*} (f : LocalicMap L M) (g : ι → Sublocale M) :
    f.preimage (⨅ i, g i) = ⨅ i, f.preimage (g i) :=
  f.gc_image_preimage.u_iInf

/-- `f.preimage` preserves binary joins (`f.preimage (T₁ ⊔ T₂) = f.preimage T₁ ⊔ f.preimage T₂`). -/
@[simp] theorem preimage_sup (f : LocalicMap L M) (T₁ T₂ : Sublocale M) :
    f.preimage (T₁ ⊔ T₂) = f.preimage T₁ ⊔ f.preimage T₂ := by
  let E₁ : M → Sublocale M :=
    fun x ↦ Sublocale.closedSublocale (T₁.toNucleus x) ⊔ Sublocale.openSublocale x
  let E₂ : M → Sublocale M :=
    fun y ↦ Sublocale.closedSublocale (T₂.toNucleus y) ⊔ Sublocale.openSublocale y
  have hT₁ : T₁ = ⨅ x : M, E₁ x := sublocale_eq_iInf_closedSublocale_sup_openSublocale T₁
  have hT₂ : T₂ = ⨅ y : M, E₂ y := sublocale_eq_iInf_closedSublocale_sup_openSublocale T₂
  have hsup : T₁ ⊔ T₂ = ⨅ x : M, ⨅ y : M, (E₁ x ⊔ E₂ y) := by
    conv_lhs => rw [hT₁, hT₂, iInf_sup_eq]
    refine iInf_congr fun x ↦ ?_
    rw [sup_iInf_eq]
  rw [hsup, f.preimage_iInf]
  have h_inner : ∀ x : M, f.preimage (⨅ y : M, (E₁ x ⊔ E₂ y)) = f.preimage (E₁ x) ⊔ f.preimage T₂ :=
    fun x ↦ by
      rw [f.preimage_iInf]
      have hterm : ∀ y : M, f.preimage (E₁ x ⊔ E₂ y) = f.preimage (E₁ x) ⊔ f.preimage (E₂ y) :=
        fun y ↦ by
          have heq : E₁ x ⊔ E₂ y = Sublocale.closedSublocale (T₁.toNucleus x ⊓ T₂.toNucleus y) ⊔
              Sublocale.openSublocale (x ⊔ y) := by
            simp only [E₁, E₂, Sublocale.closedSublocale_inf_eq_sup, openSublocale_sup]
            ac_rfl
          rw [heq, f.preimage_closedSublocale_sup_openSublocale,
            InfHomClass.map_inf f.frameHom, SupHomClass.map_sup f.frameHom,
            Sublocale.closedSublocale_inf_eq_sup, openSublocale_sup,
            f.preimage_closedSublocale_sup_openSublocale,
            f.preimage_closedSublocale_sup_openSublocale]
          ac_rfl
      simp_rw [hterm, ← sup_iInf_eq, ← f.preimage_iInf, ← hT₂]
  simp_rw [h_inner, ← iInf_sup_eq, ← f.preimage_iInf, ← hT₁]

/-- Monotonicity of localic preimage with respect to coframe difference:
`L \ f.preimage C ≤ f.preimage (M \ C)` (`(5.1)` of Ferreira–Picado–Pinto). -/
theorem hnot_preimage_le_preimage_hnot (f : LocalicMap L M) (C : Sublocale M) :
    ￢(f.preimage C) ≤ f.preimage (￢C) := by
  rw [← top_sdiff', sdiff_le_iff, ← f.preimage_sup, sup_hnot_self, f.preimage_top]

/-- Closure monotonicity under localic preimage: `(f.preimage T).closure ≤ f.preimage T.closure`. -/
theorem closure_preimage_le (f : LocalicMap L M) (T : Sublocale M) :
    (f.preimage T).closure ≤ f.preimage T.closure := by
  rw [Sublocale.closure_eq_closedSublocale_sInf T, f.preimage_closedSublocale]
  exact Sublocale.closure_le_closedSublocale_iff.mpr <|
    (f.preimage_mono T.le_closure).trans_eq <| by
      rw [Sublocale.closure_eq_closedSublocale_sInf T, f.preimage_closedSublocale]

/-- A localic map `f : LocalicMap L M` is open if `f.image U` is open for every open
`U : Sublocale L`. -/
def IsOpen (f : LocalicMap L M) : Prop :=
  ∀ U : Sublocale L, IsOpenSublocale U → IsOpenSublocale (f.image U)

/-- Unfolding equation for `LocalicMap.IsOpen`. -/
theorem isOpen_def (f : LocalicMap L M) :
    f.IsOpen = ∀ U : Sublocale L, IsOpenSublocale U → IsOpenSublocale (f.image U) := by rfl

@[simp] theorem isOpen_iff {f : LocalicMap L M} :
    f.IsOpen ↔ ∀ U : Sublocale L, IsOpenSublocale U → IsOpenSublocale (f.image U) := by rfl

/-- A localic map `f : LocalicMap L M` preserves dense elements if `IsDenseElement a` implies
`IsDenseElement (f a)` for all `a : L`. -/
def PreservesDense (f : LocalicMap L M) : Prop :=
  ∀ ⦃a : L⦄, IsDenseElement a → IsDenseElement (f a)

/-- Unfolding equation for `LocalicMap.PreservesDense`. -/
theorem preservesDense_def (f : LocalicMap L M) :
    f.PreservesDense = ∀ ⦃a : L⦄, IsDenseElement a → IsDenseElement (f a) := by rfl

@[simp] theorem preservesDense_iff {f : LocalicMap L M} :
    f.PreservesDense ↔ ∀ ⦃a : L⦄, IsDenseElement a → IsDenseElement (f a) := by rfl

/-- A localic map `f : LocalicMap L M` is weakly open if `f.frameHom` sends dense elements of `M`
to dense elements of `L`. -/
def IsWeaklyOpen (f : LocalicMap L M) : Prop :=
  ∀ ⦃b : M⦄, IsDenseElement b → IsDenseElement (f.frameHom b)

/-- Unfolding equation for `LocalicMap.IsWeaklyOpen`. -/
theorem isWeaklyOpen_def (f : LocalicMap L M) :
    f.IsWeaklyOpen = ∀ ⦃b : M⦄, IsDenseElement b → IsDenseElement (f.frameHom b) := by rfl

@[simp] theorem isWeaklyOpen_iff {f : LocalicMap L M} :
    f.IsWeaklyOpen ↔ ∀ ⦃b : M⦄, IsDenseElement b → IsDenseElement (f.frameHom b) := by rfl

/-- Every open localic map is weakly open (`f.frameHom` preserves dense elements). -/
theorem IsOpen.isWeaklyOpen {f : LocalicMap L M} (hf : f.IsOpen) : f.IsWeaklyOpen := by
  intro b hb
  rw [isDenseElement_iff_forall_inf_eq_bot]
  intro y hy
  have hle_c : Sublocale.openSublocale y ≤ Sublocale.closedSublocale (f.frameHom b) := by
    intro w hw
    rw [Sublocale.mem_openSublocale_iff] at hw
    rw [Sublocale.mem_closedSublocale_iff, ← hw]
    exact le_himp_iff.mpr (hy.trans_le bot_le)
  have himg_le : f.image (Sublocale.openSublocale y) ≤ Sublocale.closedSublocale b := by
    rw [f.image_le_iff_le_preimage, f.preimage_closedSublocale]
    exact hle_c
  obtain ⟨z, hz⟩ :=
    isOpenSublocale_iff.mp (hf (Sublocale.openSublocale y) (isOpenSublocale_openSublocale y))
  have hz_bot : Sublocale.openSublocale z = ⊥ := by
    have hopen : IsOpenSublocale (Sublocale.openSublocale z) := isOpenSublocale_openSublocale z
    have hbot_int : Sublocale.openSublocale z ≤ sublocaleInterior (Sublocale.closedSublocale b) :=
      (le_sublocaleInterior_iff hopen).mpr (hz ▸ himg_le)
    have hb_int : sublocaleInterior (Sublocale.closedSublocale b) = ⊥ := by
      have hnd : IsNowhereDenseSublocale (Sublocale.closedSublocale b) :=
        isNowhereDenseSublocale_closedSublocale_iff.mpr hb
      rw [← isNowhereDenseSublocale_iff_sublocaleInterior_closure_eq_bot.mp hnd,
        Sublocale.closure_closedSublocale]
    exact le_bot_iff.mp (hbot_int.trans_eq hb_int)
  have hy_bot : Sublocale.openSublocale y = Sublocale.openSublocale ⊥ := by
    rw [openSublocale_bot, ← f.image_eq_bot_iff, hz, hz_bot]
  exact le_bot_iff.mp (Sublocale.openSublocale_le_openSublocale_iff.mp hy_bot.le)

private lemma image_openSublocale_inf_frameHom (f : LocalicMap L M) (y : M) (a : L) :
    Sublocale.openSublocale y ⊓ f.image (Sublocale.openSublocale a) =
      f.image (Sublocale.openSublocale (f.frameHom y ⊓ a)) := by
  refine le_antisymm ?_ ?_
  · intro w hw
    rw [Sublocale.mem_inf, Sublocale.mem_openSublocale_iff, mem_image] at hw
    rcases hw with ⟨hyw, x, hax, rfl⟩
    rw [Sublocale.mem_openSublocale_iff] at hax
    refine mem_image.mpr ⟨f.frameHom y ⇨ x, ?_, by rw [f.map_frameHom_himp, hyw]⟩
    have hux : f.frameHom y ⇨ x = (f.frameHom y ⊓ a) ⇨ x := by rw [← himp_himp, hax]
    rw [Sublocale.mem_openSublocale_iff, hux, himp_himp, inf_idem]
  · refine le_inf ?_ (f.image_mono (Sublocale.openSublocale_le_openSublocale_iff.mpr inf_le_right))
    rw [f.image_le_iff_le_preimage, f.preimage_openSublocale,
      Sublocale.openSublocale_le_openSublocale_iff]
    exact inf_le_left

/-- Left adjoint `f_! : L → M` of `f.frameHom` for an open localic map `f : LocalicMap L M`,
satisfying Frobenius reciprocity `f_!(f.frameHom y ⊓ a) = y ⊓ f_! a`. -/
noncomputable def IsOpen.leftAdjoint {f : LocalicMap L M} (hf : f.IsOpen) (a : L) : M :=
  (isOpenSublocale_iff.mp
    (hf (Sublocale.openSublocale a) (isOpenSublocale_openSublocale a))).choose

/-- Direct image of an open sublocale under an open localic map via `hf.leftAdjoint`. -/
theorem IsOpen.image_openSublocale {f : LocalicMap L M} (hf : f.IsOpen) (a : L) :
    f.image (Sublocale.openSublocale a) = Sublocale.openSublocale (hf.leftAdjoint a) := by
  exact (isOpenSublocale_iff.mp
    (hf (Sublocale.openSublocale a) (isOpenSublocale_openSublocale a))).choose_spec

/-- Galois connection law `hf.leftAdjoint a ≤ y ↔ a ≤ f.frameHom y` for an open localic map. -/
theorem IsOpen.leftAdjoint_le_iff {f : LocalicMap L M} (hf : f.IsOpen) {a : L} {y : M} :
    hf.leftAdjoint a ≤ y ↔ a ≤ f.frameHom y := by
  rw [← Sublocale.openSublocale_le_openSublocale_iff, ← hf.image_openSublocale a,
    f.image_le_iff_le_preimage, f.preimage_openSublocale,
    Sublocale.openSublocale_le_openSublocale_iff]

/-- Galois connection `hf.leftAdjoint ⊣ f.frameHom` for an open localic map. -/
theorem IsOpen.gc_leftAdjoint {f : LocalicMap L M} (hf : f.IsOpen) :
    GaloisConnection hf.leftAdjoint f.frameHom :=
  fun _ _ ↦ hf.leftAdjoint_le_iff

/-- Frobenius reciprocity `hf.leftAdjoint (f.frameHom y ⊓ a) = y ⊓ hf.leftAdjoint a`. -/
theorem IsOpen.leftAdjoint_frobenius {f : LocalicMap L M} (hf : f.IsOpen) (y : M) (a : L) :
    hf.leftAdjoint (f.frameHom y ⊓ a) = y ⊓ hf.leftAdjoint a := by
  have heq : Sublocale.openSublocale (hf.leftAdjoint (f.frameHom y ⊓ a)) =
      Sublocale.openSublocale (y ⊓ hf.leftAdjoint a) := by
    rw [← hf.image_openSublocale (f.frameHom y ⊓ a), ← f.image_openSublocale_inf_frameHom,
      hf.image_openSublocale a, ← Sublocale.openSublocale_inf]
  exact le_antisymm
    (Sublocale.openSublocale_le_openSublocale_iff.mp heq.le)
    (Sublocale.openSublocale_le_openSublocale_iff.mp heq.ge)

/-- Heyting compatibility `f (x ⇨ f.frameHom t) = hf.leftAdjoint x ⇨ t` for an open localic map. -/
theorem IsOpen.map_himp_frameHom {f : LocalicMap L M} (hf : f.IsOpen) (x : L) (t : M) :
    f (x ⇨ f.frameHom t) = hf.leftAdjoint x ⇨ t := by
  refine le_antisymm ?_ ?_
  · rw [le_himp_iff, ← hf.leftAdjoint_frobenius, hf.leftAdjoint_le_iff, ← le_himp_iff]
    exact f.frameHom_apply_le _
  · rw [← f.frameHom_le_iff, le_himp_iff, ← hf.leftAdjoint_le_iff, hf.leftAdjoint_frobenius]
    exact himp_inf_le

/-- For an open localic map `f`, `t ∈ T` implies `f.frameHom t ∈ f.preimage T`. -/
theorem IsOpen.frameHom_mem_preimage {f : LocalicMap L M} (hf : f.IsOpen) {T : Sublocale M}
    {t : M} (ht : t ∈ T) : f.frameHom t ∈ f.preimage T := by
  have himp_sInf : ∀ (x : L) (s : Set L), x ⇨ sInf s = ⨅ w ∈ s, (x ⇨ w) := fun x s ↦
    le_antisymm
      (le_iInf₂ fun w hw ↦ himp_le_himp_left (sInf_le hw))
      (le_himp_iff.mpr (le_sInf fun w hw ↦ by
        have h_le : (⨅ z ∈ s, (x ⇨ z)) ≤ x ⇨ w := iInf₂_le w hw
        exact le_himp_iff.mp h_le))
  let A : Sublocale L :=
    { carrier := {w : L | ∀ x : L, f (x ⇨ w) ∈ T}
      sInf_mem' := fun s hs x ↦ by
        rw [himp_sInf x s, ← sInf_image, f.map_sInf]
        refine T.iInf_mem fun y ↦ T.iInf_mem fun hy ↦ ?_
        obtain ⟨w, hws, rfl⟩ := hy
        exact hs hws x
      himp_mem' := fun u w hw x ↦ by
        rw [himp_himp]
        exact hw (x ⊓ u) }
  have hA_sub : (A : Set L) ⊆ f ⁻¹' (T : Set M) := fun w hw ↦ by
    simpa only [Set.mem_preimage, SetLike.mem_coe, top_himp] using hw ⊤
  have hle : A ≤ f.preimage T := le_sSup hA_sub
  refine hle fun x ↦ ?_
  rw [hf.map_himp_frameHom]
  exact T.himp_mem ht

/-- Open localic maps preserve closures under preimage:
`f.preimage T.closure = (f.preimage T).closure` (Picado–Pultr–Tozzi). -/
theorem IsOpen.preimage_closure {f : LocalicMap L M} (hf : f.IsOpen) (T : Sublocale M) :
    f.preimage T.closure = (f.preimage T).closure := by
  refine le_antisymm ?_ (f.closure_preimage_le T)
  rw [Sublocale.closure_eq_closedSublocale_sInf T, f.preimage_closedSublocale,
    Sublocale.closure_eq_closedSublocale_sInf (f.preimage T),
    Sublocale.closedSublocale_le_closedSublocale_iff, ← hf.leftAdjoint_le_iff]
  refine le_sInf fun t ht ↦ hf.leftAdjoint_le_iff.mpr ?_
  exact sInf_le (hf.frameHom_mem_preimage ht)

end LocalicMap

end LocalicMaps


end Papers.arxiv_2403_05508
