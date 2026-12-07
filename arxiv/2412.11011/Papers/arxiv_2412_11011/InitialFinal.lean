module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Santos Monteiro, "Algebraic
   Topology Without Open Sets: A Net Approach to Homotopy Theory in Limit Spaces",
   arXiv:2412.11011 (v2), https://arxiv.org/abs/2412.11011v2. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2412_11011.PreconvergenceBasic

import Mathlib.Analysis.Real.Cardinality

/-!
# Initial and Final Preconvergences, Axiom Preservation, and Quotient Non-Stability

Initial and final preconvergence universal properties, subspaces, binary and indexed products,
quotients, coproducts, preservation of convergence axioms under initial structures and suprema, and
non-stability of the `[0, 1]` endpoint-identification quotient for Section 2.1 of
`arXiv:2412.11011v2` (Rodrigo Santos Monteiro).

## Main declarations

- `Papers.arxiv_2412_11011.Preconvergence.comap_eq_sInf`, `induced_eq_sInf`,
  `isContinuous_induced_rng_iff`, `convergesNet_map_iff`, `convergesNet_coinduced_iff`,
  `map_eq_sSup`, `coinduced_eq_sSup`, `isContinuous_coinduced_dom_iff`: initial and final
  structures.
- `Papers.arxiv_2412_11011.Preconvergence.IsLimit.sSup`, `IsLimit.induced`, `IsLimit.subspace`,
  `IsLimit.prod`, `IsLimit.pi`: preservation of centeredness, isotonicity, and stability.
- `Papers.arxiv_2412_11011.Topology.unitIntervalEndptSetoid`,
  `Preconvergence.not_isStable_quotient_unitIntervalEndptSetoid`: `[0, 1]` endpoint quotient
  failing stability.

## Source correspondence

- Preprint: Rodrigo Santos Monteiro, `arXiv:2412.11011v2` (`TCC-Arxiv.tex`, Section 2.1):
  `\label{symbol:initialPreconv}`,
  `\label{symbol:coproduct}` (noting that `TCC-Arxiv.tex:1134,1161` write
  $f(\varphi^\uparrow) = \psi^\uparrow$ and $f_j(\varphi^\uparrow) = \psi^\uparrow$ for
  $\varphi \in \mathrm{Nets}(Y)$ and $\psi \in \mathrm{Nets}(X_j)$, formalized type-correctly as
  `Filter.map (f i) ψ.inducedFilter = inducedNetFilter φ` matching `TCC-Arxiv.tex:1125`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_11011

open _root_.Filter _root_.Set _root_.Topology Topology
open scoped Filter

/-! ### Section 2.1 (continued): Initial & Final Structures, Preservation, and Quotient Witness -/

section InitialAndFinalStructures
universe u v w

namespace Preconvergence
variable {X : Type u} {Y : Type v} {Z : Type w} {ι : Type*}

/-- Pullback `comap f L` makes `f : X → Y` continuous. -/
theorem isContinuous_comap (f : X → Y) (L : Preconvergence Y) :
    IsContinuous (comap f L) L f := fun _ _ _ h ↦ h
@[simp] theorem comap_le_iff {f : X → Y} {L : Preconvergence Y} {M : Preconvergence X} :
    comap f L ≤ M ↔ IsContinuous M L f := Iff.rfl
/-- `comap f L` is the coarsest (`sInf`) preconvergence on `X` making `f` continuous. -/
theorem comap_eq_sInf (f : X → Y) (L : Preconvergence Y) :
    comap f L = InfSet.sInf {M : Preconvergence X | IsContinuous M L f} :=
  le_antisymm (le_sInf fun _ hM ↦ comap_le_iff.mpr hM) (sInf_le (isContinuous_comap f L))
@[simp] theorem isContinuous_comap_rng_iff {f : X → Y} {L : Preconvergence Y}
    {L' : Preconvergence Z} {g : Z → X} :
    IsContinuous L' (comap f L) g ↔ IsContinuous L' L (f ∘ g) :=
  forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ imp_congr_right fun _ ↦
    L.convergesFilter_congr Filter.map_map.symm
/-- Each generating map `f i` is continuous out of `induced f L`. -/
theorem isContinuous_induced_apply {Y' : ι → Type v} (f : ∀ i, X → Y' i)
    (L : ∀ i, Preconvergence (Y' i)) (i : ι) : IsContinuous (induced f L) (L i) (f i) :=
  fun _ _ _ h ↦ (convergesFilter_induced_iff f L _ _).mp h i
@[simp] theorem induced_le_iff {Y' : ι → Type v} {f : ∀ i, X → Y' i}
    {L : ∀ i, Preconvergence (Y' i)} {M : Preconvergence X} :
    induced f L ≤ M ↔ ∀ i, IsContinuous M (L i) (f i) := by
  rw [induced_def, iSup_le_iff]; simp only [comap_le_iff]
/-- `induced f L` is the coarsest (`sInf`) preconvergence on `X` making all `f i` continuous. -/
theorem induced_eq_sInf {Y' : ι → Type v} (f : ∀ i, X → Y' i) (L : ∀ i, Preconvergence (Y' i)) :
    induced f L = InfSet.sInf {M : Preconvergence X | ∀ i, IsContinuous M (L i) (f i)} :=
  le_antisymm (le_sInf fun _ hM ↦ induced_le_iff.mpr hM) (sInf_le (isContinuous_induced_apply f L))
@[simp] theorem isContinuous_induced_rng_iff {Y' : ι → Type v} {f : ∀ i, X → Y' i}
    {L : ∀ i, Preconvergence (Y' i)} {L' : Preconvergence Z} {g : Z → X} :
    IsContinuous L' (induced f L) g ↔ ∀ i, IsContinuous L' (L i) (f i ∘ g) :=
  ⟨fun hg i ↦ (isContinuous_induced_apply f L i).comp hg, fun hg _ _ _ hFz ↦
    (convergesFilter_induced_iff f L _ _).mpr fun i ↦
      (L i).convergesFilter_congr Filter.map_map |>.mpr (hg i hFz)⟩
/-- Inclusion `Subtype.val` is continuous from `L.subspace S` to `L`. -/
theorem isContinuous_subspace_val (L : Preconvergence X) (S : Set X) :
    IsContinuous (L.subspace S) L Subtype.val := isContinuous_comap Subtype.val L
@[simp] theorem isContinuous_subspace_rng_iff {L : Preconvergence X} {S : Set X}
    {L' : Preconvergence Z} {g : Z → ↥S} :
    IsContinuous L' (L.subspace S) g ↔ IsContinuous L' L (Subtype.val ∘ g) :=
  isContinuous_comap_rng_iff
/-- First projection `Prod.fst` is continuous on `L₁.prod L₂`. -/
theorem isContinuous_fst (L₁ : Preconvergence X) (L₂ : Preconvergence Y) :
    IsContinuous (L₁.prod L₂) L₁ Prod.fst := fun _ _ _ h ↦ h.1
/-- Second projection `Prod.snd` is continuous on `L₁.prod L₂`. -/
theorem isContinuous_snd (L₁ : Preconvergence X) (L₂ : Preconvergence Y) :
    IsContinuous (L₁.prod L₂) L₂ Prod.snd := fun _ _ _ h ↦ h.2
@[simp] theorem isContinuous_prod_rng_iff {L₁ : Preconvergence X} {L₂ : Preconvergence Y}
    {L' : Preconvergence Z} {g : Z → X × Y} :
    IsContinuous L' (L₁.prod L₂) g ↔
      IsContinuous L' L₁ (Prod.fst ∘ g) ∧ IsContinuous L' L₂ (Prod.snd ∘ g) :=
  ⟨fun hg ↦ ⟨(isContinuous_fst L₁ L₂).comp hg, (isContinuous_snd L₁ L₂).comp hg⟩,
   fun ⟨h₁, h₂⟩ _ _ _ hFz ↦ ⟨L₁.convergesFilter_congr Filter.map_map |>.mpr (h₁ hFz),
     L₂.convergesFilter_congr Filter.map_map |>.mpr (h₂ hFz)⟩⟩
/-- Pairing of continuous maps into `L₁.prod L₂` is continuous. -/
theorem IsContinuous.prodMk {L₁ : Preconvergence X} {L₂ : Preconvergence Y}
    {L' : Preconvergence Z} {f : Z → X} {g : Z → Y}
    (hf : IsContinuous L' L₁ f) (hg : IsContinuous L' L₂ g) :
    IsContinuous L' (L₁.prod L₂) (fun z ↦ (f z, g z)) := isContinuous_prod_rng_iff.mpr ⟨hf, hg⟩
/-- Product map of continuous maps between preconvergence spaces is continuous. -/
theorem IsContinuous.prodMap {X₁ X₂ Y₁ Y₂ : Type*}
    {LX₁ : Preconvergence X₁} {LX₂ : Preconvergence X₂}
    {LY₁ : Preconvergence Y₁} {LY₂ : Preconvergence Y₂} {f : X₁ → Y₁} {g : X₂ → Y₂}
    (hf : IsContinuous LX₁ LY₁ f) (hg : IsContinuous LX₂ LY₂ g) :
    IsContinuous (LX₁.prod LX₂) (LY₁.prod LY₂) (Prod.map f g) :=
  (hf.comp (isContinuous_fst LX₁ LX₂)).prodMk (hg.comp (isContinuous_snd LX₁ LX₂))
/-- Coordinate projection is continuous out of `Preconvergence.pi L`. -/
theorem isContinuous_pi_apply {X' : ι → Type u} (L : ∀ i, Preconvergence (X' i)) (i : ι) :
    IsContinuous (pi L) (L i) (fun g : ∀ j, X' j ↦ g i) :=
  isContinuous_induced_apply (fun i (g : ∀ j, X' j) ↦ g i) L i
@[simp] theorem isContinuous_pi_rng_iff {X' : ι → Type u} {L : ∀ i, Preconvergence (X' i)}
    {L' : Preconvergence Z} {g : Z → ∀ i, X' i} :
    IsContinuous L' (pi L) g ↔ ∀ i, IsContinuous L' (L i) (fun z ↦ g z i) :=
  isContinuous_induced_rng_iff

/-- Net characterization of `map f L`. -/
theorem convergesNet_map_iff {D : Type*} [Preorder D] [IsDirected D (· ≤ ·)] [Nonempty D]
    (f : X → Y) (L : Preconvergence X) (φ : D → Y) (y : Y) :
    (map f L).ConvergesNet φ y ↔ ∃ (x : X) (ψ : Net X),
      f x = y ∧ L.ConvergesNet ψ.toFun x ∧ Filter.map f ψ.inducedFilter = inducedNetFilter φ := by
  rw [convergesNet_iff, convergesFilter_map_iff]
  refine ⟨fun ⟨x, G, hG, hfx, hGx, hmap⟩ ↦ ⟨x, @Net.ofFilter X G hG, hfx,
    (L.convergesNet_ofFilter_iff G x).mpr hGx, ?_⟩,
    fun ⟨x, ψ, hfx, hψ, hmap⟩ ↦ ⟨x, ψ.inducedFilter, inferInstance, hfx, hψ, hmap⟩⟩
  rw [@Net.inducedFilter_ofFilter X G hG, hmap]
/-- Net characterization of `coinduced f L`. -/
theorem convergesNet_coinduced_iff {D : Type*} [Preorder D] [IsDirected D (· ≤ ·)] [Nonempty D]
    {X' : ι → Type u} (f : ∀ i, X' i → Y) (L : ∀ i, Preconvergence (X' i))
    (φ : D → Y) (y : Y) :
    (coinduced f L).ConvergesNet φ y ↔ ∃ (i : ι) (x : X' i) (ψ : Net (X' i)),
      f i x = y ∧ (L i).ConvergesNet ψ.toFun x ∧
        Filter.map (f i) ψ.inducedFilter = inducedNetFilter φ := by
  rw [convergesNet_iff, coinduced_def, convergesFilter_iInf_iff]
  exact exists_congr fun i ↦ convergesNet_map_iff (f i) (L i) φ y
/-- Pushforward `map f L` makes `f` continuous. -/
theorem isContinuous_map (f : X → Y) (L : Preconvergence X) :
    IsContinuous L (map f L) f := fun F hF x hFx ↦ ⟨x, F, hF, rfl, hFx, rfl⟩
@[simp] theorem le_map_iff {f : X → Y} {L : Preconvergence X} {M : Preconvergence Y} :
    M ≤ map f L ↔ IsContinuous L M f := by
  rw [le_iff_convergesFilter, isContinuous_iff]
  refine ⟨fun h F hF x hFx ↦ h (Filter.map f F) (f x) ⟨x, F, hF, rfl, hFx, rfl⟩,
    fun hf _ _ _ ⟨x, G, hG, hfx, hGx, hmap⟩ ↦ ?_⟩
  subst hfx; exact (M.convergesFilter_congr hmap).mp (@hf G hG x hGx)
/-- `map f L` is the finest (`sSup`) preconvergence on `Y` making `f` continuous. -/
theorem map_eq_sSup (f : X → Y) (L : Preconvergence X) :
    map f L = SupSet.sSup {M : Preconvergence Y | IsContinuous L M f} :=
  le_antisymm (le_sSup (isContinuous_map f L)) (sSup_le fun _ hM ↦ le_map_iff.mpr hM)
@[simp] theorem isContinuous_map_dom_iff {f : X → Y} {L : Preconvergence X}
    {L' : Preconvergence Z} {g : Y → Z} :
    IsContinuous (map f L) L' g ↔ IsContinuous L L' (g ∘ f) := by
  rw [← comap_le_iff (f := g), le_map_iff, isContinuous_comap_rng_iff]
/-- Each generating map `f i` is continuous into `coinduced f L`. -/
theorem isContinuous_coinduced_apply {X' : ι → Type u} (f : ∀ i, X' i → Y)
    (L : ∀ i, Preconvergence (X' i)) (i : ι) : IsContinuous (L i) (coinduced f L) (f i) :=
  fun F hF x hFx ↦ (convergesFilter_coinduced_iff f L _ _).mpr ⟨i, x, F, hF, rfl, hFx, rfl⟩
@[simp] theorem le_coinduced_iff {X' : ι → Type u} {f : ∀ i, X' i → Y}
    {L : ∀ i, Preconvergence (X' i)} {M : Preconvergence Y} :
    M ≤ coinduced f L ↔ ∀ i, IsContinuous (L i) M (f i) := by
  rw [coinduced_def, le_iInf_iff]; simp only [le_map_iff]
/-- `coinduced f L` is the finest (`sSup`) preconvergence on `Y` making all `f i` continuous. -/
theorem coinduced_eq_sSup {X' : ι → Type u} (f : ∀ i, X' i → Y) (L : ∀ i, Preconvergence (X' i)) :
    coinduced f L = SupSet.sSup {M : Preconvergence Y | ∀ i, IsContinuous (L i) M (f i)} :=
  le_antisymm (le_sSup (isContinuous_coinduced_apply f L))
    (sSup_le fun _ hM ↦ le_coinduced_iff.mpr hM)
@[simp] theorem isContinuous_coinduced_dom_iff {X' : ι → Type u} {f : ∀ i, X' i → Y}
    {L : ∀ i, Preconvergence (X' i)} {L' : Preconvergence Z} {g : Y → Z} :
    IsContinuous (coinduced f L) L' g ↔ ∀ i, IsContinuous (L i) L' (g ∘ f i) := by
  rw [← comap_le_iff (f := g), le_coinduced_iff]
  exact forall_congr' fun _ ↦ isContinuous_comap_rng_iff
/-- Canonical projection `Quotient.mk s` is continuous into `L.quotient s`. -/
theorem isContinuous_quotient_mk (s : Setoid X) (L : Preconvergence X) :
    IsContinuous L (L.quotient s) (Quotient.mk s) := isContinuous_map (Quotient.mk s) L
@[simp] theorem isContinuous_quotient_dom_iff {s : Setoid X} {L : Preconvergence X}
    {L' : Preconvergence Z} {g : Quotient s → Z} :
    IsContinuous (L.quotient s) L' g ↔ IsContinuous L L' (g ∘ Quotient.mk s) :=
  isContinuous_map_dom_iff
/-- Coproduct injection `Sigma.mk i` is continuous into `Preconvergence.coproduct L`. -/
theorem isContinuous_coproduct_mk {X' : ι → Type u} (L : ∀ i, Preconvergence (X' i)) (i : ι) :
    IsContinuous (L i) (coproduct L) (Sigma.mk i) := isContinuous_coinduced_apply Sigma.mk L i
@[simp] theorem isContinuous_coproduct_dom_iff {X' : ι → Type u}
    {L : ∀ i, Preconvergence (X' i)} {L' : Preconvergence Z} {g : (Σ i, X' i) → Z} :
    IsContinuous (coproduct L) L' g ↔ ∀ i, IsContinuous (L i) L' (g ∘ Sigma.mk i) :=
  isContinuous_coinduced_dom_iff

/-- Suprema in `Preconvergence X` preserve centeredness. -/
theorem IsCentered.sSup {𝒮 : Set (Preconvergence X)} (h : ∀ L ∈ 𝒮, L.IsCentered) :
    (SupSet.sSup 𝒮).IsCentered :=
  isCentered_iff_forall_pure.mpr fun x ↦
    (convergesFilter_sSup_iff 𝒮 (pure x) x).mpr fun L hL ↦ isCentered_iff_forall_pure.mp (h L hL) x
/-- Suprema in `Preconvergence X` preserve isotonicity. -/
theorem IsIsotone.sSup {𝒮 : Set (Preconvergence X)} (h : ∀ L ∈ 𝒮, L.IsIsotone) :
    (SupSet.sSup 𝒮).IsIsotone :=
  isIsotone_iff_forall_le.mpr fun F G _ _ x hGF hFx ↦
    (convergesFilter_sSup_iff 𝒮 G x).mpr fun L hL ↦
      isIsotone_iff_forall_le.mp (h L hL) hGF ((convergesFilter_sSup_iff 𝒮 F x).mp hFx L hL)
/-- Suprema in `Preconvergence X` preserve stability. -/
theorem IsStable.sSup {𝒮 : Set (Preconvergence X)} (h : ∀ L ∈ 𝒮, L.IsStable) :
    (SupSet.sSup 𝒮).IsStable := by
  rw [isStable_iff]; intro _ _ _ _ _ _ _ _ hφ hψ hmix
  rw [convergesNet_iff, convergesFilter_sSup_iff] at hφ hψ ⊢
  exact fun L hL ↦ isStable_iff.mp (h L hL) (hφ L hL) (hψ L hL) hmix
/-- Suprema in `Preconvergence X` preserve `IsConvergence`. -/
theorem IsConvergence.sSup {𝒮 : Set (Preconvergence X)} (h : ∀ L ∈ 𝒮, L.IsConvergence) :
    (SupSet.sSup 𝒮).IsConvergence :=
  ⟨IsCentered.sSup fun L hL ↦ (h L hL).1, IsIsotone.sSup fun L hL ↦ (h L hL).2⟩
/-- Suprema in `Preconvergence X` preserve limit preconvergences (`IsLimit`). -/
theorem IsLimit.sSup {𝒮 : Set (Preconvergence X)} (h : ∀ L ∈ 𝒮, L.IsLimit) :
    (SupSet.sSup 𝒮).IsLimit :=
  ⟨IsConvergence.sSup fun L hL ↦ (h L hL).1, IsStable.sSup fun L hL ↦ (h L hL).2⟩
/-- Pullback `comap` preserves centeredness. -/
theorem IsCentered.comap {L : Preconvergence Y} (hL : L.IsCentered) (f : X → Y) :
    (comap f L).IsCentered :=
  isCentered_iff_forall_pure.mpr fun x ↦ (L.convergesFilter_congr
    (Filter.map_pure (f := f) (a := x)).symm).mp (isCentered_iff_forall_pure.mp hL (f x))
/-- Pullback `comap` preserves isotonicity. -/
theorem IsIsotone.comap {L : Preconvergence Y} (hL : L.IsIsotone) (f : X → Y) :
    (comap f L).IsIsotone :=
  isIsotone_iff_forall_le.mpr fun _ _ _ _ _ hGF hFx ↦
    isIsotone_iff_forall_le.mp hL (Filter.map_mono hGF) hFx
/-- Pullback `comap` in the same universe preserves stability. -/
theorem IsStable.comap {X Y : Type u} {L : Preconvergence Y} (hL : L.IsStable) (f : X → Y) :
    (comap f L).IsStable := by
  rw [isStable_iff]; intro _ _ _ _ _ _ _ _ hφ hψ hmix
  rw [convergesNet_comap_iff] at hφ hψ ⊢; exact isStable_iff.mp hL hφ hψ (hmix.comp f)
/-- Pullback `comap` preserves `IsConvergence`. -/
theorem IsConvergence.comap {L : Preconvergence Y} (hL : L.IsConvergence) (f : X → Y) :
    (comap f L).IsConvergence := ⟨hL.1.comap f, hL.2.comap f⟩
/-- Pullback `comap` across arbitrary universes preserves `IsLimit`. -/
theorem IsLimit.comap {L : Preconvergence Y} (hL : L.IsLimit) (f : X → Y) :
    (comap f L).IsLimit := by
  rw [isLimit_iff_filter]; refine ⟨isCentered_iff_forall_pure.mp (hL.1.1.comap f),
    isIsotone_iff_forall_le.mp (hL.1.2.comap f), fun _ _ _ _ _ hFx hGx ↦ ?_⟩
  rw [convergesFilter_comap_iff] at hFx hGx ⊢
  exact (L.convergesFilter_congr Filter.map_sup.symm).mp (hL.2.sup hFx hGx)
/-- Initial `induced` preconvergences preserve centeredness. -/
theorem IsCentered.induced {Y' : ι → Type v} {L : ∀ i, Preconvergence (Y' i)}
    (hL : ∀ i, (L i).IsCentered) (f : ∀ i, X → Y' i) : (induced f L).IsCentered := by
  rw [induced_def, iSup]; exact IsCentered.sSup (forall_mem_range.mpr fun i ↦ (hL i).comap (f i))
/-- Initial `induced` preconvergences preserve isotonicity. -/
theorem IsIsotone.induced {Y' : ι → Type v} {L : ∀ i, Preconvergence (Y' i)}
    (hL : ∀ i, (L i).IsIsotone) (f : ∀ i, X → Y' i) : (induced f L).IsIsotone := by
  rw [induced_def, iSup]; exact IsIsotone.sSup (forall_mem_range.mpr fun i ↦ (hL i).comap (f i))
/-- Initial `induced` preconvergences preserve `IsConvergence`. -/
theorem IsConvergence.induced {Y' : ι → Type v} {L : ∀ i, Preconvergence (Y' i)}
    (hL : ∀ i, (L i).IsConvergence) (f : ∀ i, X → Y' i) : (induced f L).IsConvergence :=
  ⟨IsCentered.induced (fun i ↦ (hL i).1) f, IsIsotone.induced (fun i ↦ (hL i).2) f⟩
/-- Initial `induced` preconvergences preserve `IsLimit`. -/
theorem IsLimit.induced {Y' : ι → Type v} {L : ∀ i, Preconvergence (Y' i)}
    (hL : ∀ i, (L i).IsLimit) (f : ∀ i, X → Y' i) : (induced f L).IsLimit := by
  rw [induced_def, iSup]; exact IsLimit.sSup (forall_mem_range.mpr fun i ↦ (hL i).comap (f i))
/-- Subspace preconvergences preserve centeredness. -/
theorem IsCentered.subspace {L : Preconvergence X} (hL : L.IsCentered) (S : Set X) :
    (L.subspace S).IsCentered := hL.comap Subtype.val
/-- Subspace preconvergences preserve isotonicity. -/
theorem IsIsotone.subspace {L : Preconvergence X} (hL : L.IsIsotone) (S : Set X) :
    (L.subspace S).IsIsotone := hL.comap Subtype.val
/-- Subspace preconvergences preserve stability. -/
theorem IsStable.subspace {L : Preconvergence X} (hL : L.IsStable) (S : Set X) :
    (L.subspace S).IsStable := hL.comap Subtype.val
/-- Subspace preconvergences preserve `IsConvergence`. -/
theorem IsConvergence.subspace {L : Preconvergence X} (hL : L.IsConvergence) (S : Set X) :
    (L.subspace S).IsConvergence := hL.comap Subtype.val
/-- Subspace preconvergences preserve `IsLimit`. -/
theorem IsLimit.subspace {L : Preconvergence X} (hL : L.IsLimit) (S : Set X) :
    (L.subspace S).IsLimit := hL.comap Subtype.val
/-- Binary product preconvergences preserve centeredness. -/
theorem IsCentered.prod {L₁ : Preconvergence X} {L₂ : Preconvergence Y}
    (h₁ : L₁.IsCentered) (h₂ : L₂.IsCentered) : (L₁.prod L₂).IsCentered := by
  rw [prod_def, ← sSup_pair]; refine IsCentered.sSup fun M hM ↦ ?_
  rcases Set.mem_insert_iff.mp hM with rfl | hM₂
  · exact h₁.comap _
  · rw [Set.mem_singleton_iff.mp hM₂]; exact h₂.comap _
/-- Binary product preconvergences preserve isotonicity. -/
theorem IsIsotone.prod {L₁ : Preconvergence X} {L₂ : Preconvergence Y}
    (h₁ : L₁.IsIsotone) (h₂ : L₂.IsIsotone) : (L₁.prod L₂).IsIsotone := by
  rw [prod_def, ← sSup_pair]; refine IsIsotone.sSup fun M hM ↦ ?_
  rcases Set.mem_insert_iff.mp hM with rfl | hM₂
  · exact h₁.comap _
  · rw [Set.mem_singleton_iff.mp hM₂]; exact h₂.comap _
/-- Binary product preconvergences preserve `IsConvergence`. -/
theorem IsConvergence.prod {L₁ : Preconvergence X} {L₂ : Preconvergence Y}
    (h₁ : L₁.IsConvergence) (h₂ : L₂.IsConvergence) : (L₁.prod L₂).IsConvergence :=
  ⟨h₁.1.prod h₂.1, h₁.2.prod h₂.2⟩
/-- Binary product preconvergences preserve `IsLimit`. -/
theorem IsLimit.prod {L₁ : Preconvergence X} {L₂ : Preconvergence Y}
    (h₁ : L₁.IsLimit) (h₂ : L₂.IsLimit) : (L₁.prod L₂).IsLimit := by
  rw [prod_def, ← sSup_pair]; refine IsLimit.sSup fun M hM ↦ ?_
  rcases Set.mem_insert_iff.mp hM with rfl | hM₂
  · exact h₁.comap _
  · rw [Set.mem_singleton_iff.mp hM₂]; exact h₂.comap _
/-- Indexed `pi` preconvergences preserve centeredness. -/
theorem IsCentered.pi {X' : ι → Type u} {L : ∀ i, Preconvergence (X' i)}
    (hL : ∀ i, (L i).IsCentered) : (pi L).IsCentered :=
  IsCentered.induced hL (fun i (g : ∀ j, X' j) ↦ g i)
/-- Indexed `pi` preconvergences preserve isotonicity. -/
theorem IsIsotone.pi {X' : ι → Type u} {L : ∀ i, Preconvergence (X' i)}
    (hL : ∀ i, (L i).IsIsotone) : (pi L).IsIsotone :=
  IsIsotone.induced hL (fun i (g : ∀ j, X' j) ↦ g i)
/-- Indexed `pi` preconvergences preserve `IsConvergence`. -/
theorem IsConvergence.pi {X' : ι → Type u} {L : ∀ i, Preconvergence (X' i)}
    (hL : ∀ i, (L i).IsConvergence) : (pi L).IsConvergence :=
  IsConvergence.induced hL (fun i (g : ∀ j, X' j) ↦ g i)
/-- Indexed `pi` preconvergences preserve `IsLimit`. -/
theorem IsLimit.pi {X' : ι → Type u} {L : ∀ i, Preconvergence (X' i)}
    (hL : ∀ i, (L i).IsLimit) : (pi L).IsLimit :=
  IsLimit.induced hL (fun i (g : ∀ j, X' j) ↦ g i)
end Preconvergence

namespace Topology
private noncomputable def endptKey (x : unitInterval) : Option unitInterval :=
  by classical exact if x = 0 ∨ x = 1 then none else some x

/-- Equivalence relation on `unitInterval` (`[0, 1]`) identifying the endpoints `0` and `1`. -/
def unitIntervalEndptSetoid : Setoid unitInterval where
  r x y := x = y ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)
  iseqv := by
    have hiff : ∀ x y : unitInterval,
        (x = y ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)) ↔ endptKey x = endptKey y := by
      intro x y; classical dsimp only [endptKey]
      by_cases hx : x = 0 ∨ x = 1 <;> by_cases hy : y = 0 ∨ y = 1
      · simp only [hx, hy, ↓reduceIte, iff_true]
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> tauto
      · simp only [hx, hy, ↓reduceIte, reduceCtorEq, iff_false]
        rintro (rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩) <;> [exact hy hx; exact hy (Or.inr rfl);
          exact hy (Or.inl rfl)]
      · simp only [hx, hy, ↓reduceIte, reduceCtorEq, iff_false]
        rintro (rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩) <;> [exact hx hy; exact hx (Or.inl rfl);
          exact hx (Or.inr rfl)]
      · simp only [hx, hy, ↓reduceIte, Option.some.injEq]
        refine ⟨fun h ↦ ?_, Or.inl⟩
        rcases h with rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩
        · rfl
        · exact False.elim (hx (Or.inl rfl))
        · exact False.elim (hx (Or.inr rfl))
    exact ⟨fun _ ↦ Or.inl rfl, fun {x y} h ↦ (hiff y x).mpr ((hiff x y).mp h).symm,
      fun {x y z} h₁ h₂ ↦ (hiff x z).mpr (((hiff x y).mp h₁).trans ((hiff y z).mp h₂))⟩
theorem unitIntervalEndptSetoid_def :
    unitIntervalEndptSetoid = { r := fun x y ↦ x = y ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)
                                iseqv := unitIntervalEndptSetoid.iseqv } := rfl
@[simp, grind =] theorem unitIntervalEndptSetoid_rel_iff (x y : unitInterval) :
    unitIntervalEndptSetoid.r x y ↔ x = y ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) := Iff.rfl
end Topology

namespace Preconvergence
/-- The quotient preconvergence on `unitInterval` modulo `0 ~ 1` is not stable. -/
theorem not_isStable_quotient_unitIntervalEndptSetoid :
    ¬ ((ofTopologicalSpace unitInterval).quotient unitIntervalEndptSetoid).IsStable := by
  intro hstab
  let q : unitInterval → Quotient unitIntervalEndptSetoid := Quotient.mk unitIntervalEndptSetoid
  have h01 : q 0 = q 1 := @Quotient.sound _ unitIntervalEndptSetoid 0 1 (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hc0 : ((0 : unitInterval) : ℝ) = 0 := Set.Icc.coe_zero
  have hc1 : ((1 : unitInterval) : ℝ) = 1 := Set.Icc.coe_one
  let xSeq : ℕ → unitInterval := fun n ↦ ⟨1 / ((n : ℝ) + 3),
    ⟨by positivity, div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)⟩⟩
  let ySeq : ℕ → unitInterval := fun n ↦ ⟨1 - 1 / ((n : ℝ) + 3),
    ⟨by linarith [div_le_one_of_le₀ (a := (1 : ℝ)) (b := (n : ℝ) + 3)
          (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)],
     by linarith [show (0 : ℝ) ≤ 1 / ((n : ℝ) + 3) by positivity]⟩⟩
  have htend0 : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 3)) Filter.atTop (𝓝 (0 : ℝ)) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 2)).congr
      fun n ↦ by dsimp only [Function.comp_apply]; push_cast; ring
  have hqx := (isContinuous_quotient_mk unitIntervalEndptSetoid
    (ofTopologicalSpace unitInterval)).convergesNet
    (show (ofTopologicalSpace unitInterval).ConvergesNet xSeq 0 by
      rw [convergesNet_ofTopologicalSpace_iff, tendsto_subtype_rng, hc0]; exact htend0)
  have hqy : ((ofTopologicalSpace unitInterval).quotient unitIntervalEndptSetoid).ConvergesNet
      (q ∘ ySeq) (q 0) := by
    rw [h01]; exact (isContinuous_quotient_mk unitIntervalEndptSetoid
      (ofTopologicalSpace unitInterval)).convergesNet
      (show (ofTopologicalSpace unitInterval).ConvergesNet ySeq 1 by
        rw [convergesNet_ofTopologicalSpace_iff, tendsto_subtype_rng, hc1, ← sub_zero (1 : ℝ)]
        exact tendsto_const_nhds.sub htend0)
  let zSeq : ℕ → Quotient unitIntervalEndptSetoid := fun n ↦
    if n % 2 = 0 then q (xSeq n) else q (ySeq n)
  have hmix : IsNetMixing (q ∘ xSeq) (q ∘ ySeq) zSeq := fun n ↦ by
    dsimp only [zSeq, Function.comp_apply]; split_ifs <;> tauto
  obtain ⟨w, G, hG, hqw, hGw, hmapG⟩ :=
    (convergesFilter_quotient_iff unitIntervalEndptSetoid _ _ _).mp
      (isStable_iff.mp hstab hqx hqy hmix)
  let _ := hG; rw [convergesFilter_ofTopologicalSpace_iff] at hGw
  have hw01 : w = 0 ∨ w = 1 := by
    rcases @Quotient.exact _ unitIntervalEndptSetoid _ _ hqw with rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
      tauto
  rcases hw01 with rfl | rfl
  · let B₀ : Set (Quotient unitIntervalEndptSetoid) :=
      {c | ∀ v : unitInterval, q v = c → (v : ℝ) < 1 / 2 ∨ v = 1}
    have hpre : q ⁻¹' B₀ ∈ 𝓝 (0 : unitInterval) :=
      Filter.mem_of_superset ((isOpen_lt continuous_subtype_val continuous_const).mem_nhds
        (by rw [hc0]; norm_num : ((0 : unitInterval) : ℝ) < 1 / 2)) fun u hu v hv ↦ by
          rcases @Quotient.exact _ unitIntervalEndptSetoid _ _ hv with rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact Or.inl hu
          · rw [hc0]; exact Or.inl (by norm_num)
          · exact Or.inr rfl
    obtain ⟨N, hN⟩ := mem_inducedNetFilter_iff.mp (hmapG ▸ Filter.mem_map.mpr (hGw hpre))
    have hodd := hN (2 * N + 1) (by omega)
    rw [show zSeq (2 * N + 1) = q (ySeq (2 * N + 1)) by
      simp [zSeq, show (2 * N + 1) % 2 = 1 by omega]] at hodd
    have h3 : (1 : ℝ) / ((2 * N + 1 : ℕ) + 3) ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) (2 * N + 1)])
    have hlt1 : (ySeq (2 * N + 1) : ℝ) < 1 := by
      dsimp only [ySeq]; linarith [show (0 : ℝ) < 1 / ((2 * N + 1 : ℕ) + 3) by positivity]
    rcases hodd (ySeq (2 * N + 1)) rfl with hlt | heq
    · dsimp only [ySeq] at hlt; linarith
    · rw [heq, hc1] at hlt1; linarith
  · let B₁ : Set (Quotient unitIntervalEndptSetoid) :=
      {c | ∀ v : unitInterval, q v = c → (1 : ℝ) / 2 < (v : ℝ) ∨ v = 0}
    have hpre : q ⁻¹' B₁ ∈ 𝓝 (1 : unitInterval) :=
      Filter.mem_of_superset ((isOpen_lt continuous_const continuous_subtype_val).mem_nhds
        (by rw [hc1]; norm_num : (1 : ℝ) / 2 < ((1 : unitInterval) : ℝ))) fun u hu v hv ↦ by
          rcases @Quotient.exact _ unitIntervalEndptSetoid _ _ hv with rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact Or.inl hu
          · exact Or.inr rfl
          · rw [hc1]; exact Or.inl (by norm_num)
    obtain ⟨N, hN⟩ := mem_inducedNetFilter_iff.mp (hmapG ▸ Filter.mem_map.mpr (hGw hpre))
    have heven := hN (2 * N) (by omega)
    rw [show zSeq (2 * N) = q (xSeq (2 * N)) by simp [zSeq]] at heven
    have h3 : (1 : ℝ) / ((2 * N : ℕ) + 3) ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) (2 * N)])
    have hpos : (0 : ℝ) < (xSeq (2 * N) : ℝ) := by dsimp only [xSeq]; positivity
    rcases heven (xSeq (2 * N)) rfl with hgt | heq
    · dsimp only [xSeq] at hgt; linarith
    · rw [heq, hc0] at hpos; linarith
/-- The endpoint quotient of `[0, 1]` fails to be a limit preconvergence. -/
theorem not_isLimit_quotient_unitIntervalEndptSetoid :
    ¬ ((ofTopologicalSpace unitInterval).quotient unitIntervalEndptSetoid).IsLimit :=
  fun h ↦ not_isStable_quotient_unitIntervalEndptSetoid h.2
end Preconvergence
end InitialAndFinalStructures

end Papers.arxiv_2412_11011
