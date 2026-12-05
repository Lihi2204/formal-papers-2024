module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Santos Monteiro, "Algebraic
   Topology Without Open Sets: A Net Approach to Homotopy Theory in Limit Spaces",
   arXiv:2412.11011 (v1), https://arxiv.org/abs/2412.11011v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2412_11011.Defs

/-!
# Preconvergence Lattice, Initial/Final Structures, Modifications, and Categories

Complete lattice structure on preconvergences, initial and final preconvergences, inherence and
topological modification, limit modification, continuous convergence, adherence, closedness,
compactness, convergence systems, and bundled categories `PrConvCat` and `KentConvCat` for
Chapter 2 of `arXiv:2412.11011v1` (Rodrigo Santos Monteiro).

## Main declarations

- `Papers.arxiv_2412_11011.Preconvergence.instCompleteLattice`, `comap`, `induced`, `subspace`,
  `prod`, `pi`, `map`, `coinduced`, `quotient`, `coproduct`: fineness lattice and initial/final
  preconvergences.
- `Papers.arxiv_2412_11011.Preconvergence.inherence`, `IsOpen`, `topologicalModification`,
  `limitModification`, `continuousConvergence`, `adherence`, `IsClosed`, `IsCompact`,
  `isLocalConvergenceCover`, `isConvergenceCover`: modifications, function spaces, and compactness.
- `Papers.arxiv_2412_11011.CategoryTheory.PrConvCat`, `KentConvCat`: bundled categories of
  preconvergence and convergence spaces.

## Source correspondence

- Preprint: Rodrigo Santos Monteiro, `arXiv:2412.11011v1` (`TCC-Arxiv.tex`):
  `\label{symbol:preconvergenceOrder}`, `\label{symbol:adherence}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_11011

open _root_.Filter _root_.Set _root_.Topology Topology
open scoped Filter

section PreconvergenceConstructions

universe u v w

namespace Preconvergence

section CompleteLattice

/-- Complete lattice structure on `Preconvergence X` ordered by fineness: `L ≤ L'` (`L'` finer
than `L`) iff `L'.lim F hF ⊆ L.lim F hF` for all proper `F`, with `⊥ = chaotic X` and
`⊤ = empty X`. -/
instance instCompleteLattice (X : Type u) : CompleteLattice (Preconvergence X) where
  le L L' := ∀ (F : Filter X) (hF : F.NeBot), L'.lim F hF ⊆ L.lim F hF
  le_refl _ _ _ := Subset.rfl
  le_trans _ _ _ h₁ h₂ F hF := (h₂ F hF).trans (h₁ F hF)
  le_antisymm _ _ h₁ h₂ :=
    Preconvergence.ext (funext fun F ↦ funext fun hF ↦ (h₂ F hF).antisymm (h₁ F hF))
  sup L₁ L₂ := ⟨fun F hF ↦ L₁.lim F hF ∩ L₂.lim F hF⟩
  le_sup_left _ _ _ _ := inter_subset_left
  le_sup_right _ _ _ _ := inter_subset_right
  sup_le _ _ _ h₁ h₂ F hF := subset_inter (h₁ F hF) (h₂ F hF)
  inf L₁ L₂ := ⟨fun F hF ↦ L₁.lim F hF ∪ L₂.lim F hF⟩
  inf_le_left _ _ _ _ := subset_union_left
  inf_le_right _ _ _ _ := subset_union_right
  le_inf _ _ _ h₁ h₂ F hF := union_subset (h₁ F hF) (h₂ F hF)
  sSup 𝒮 := ⟨fun F hF ↦ ⋂ L ∈ 𝒮, L.lim F hF⟩
  isLUB_sSup _ :=
    ⟨fun _ hL _ _ ↦ biInter_subset_of_mem hL,
      fun _ hM F hF ↦ subset_iInter₂ fun _ hL ↦ hM hL F hF⟩
  sInf 𝒮 := ⟨fun F hF ↦ ⋃ L ∈ 𝒮, L.lim F hF⟩
  isGLB_sInf _ :=
    ⟨fun _ hL _ _ _ hx ↦ mem_biUnion hL hx,
      fun _ hM F hF ↦ iUnion₂_subset fun _ hL ↦ hM hL F hF⟩
  top := empty X
  le_top _ _ _ := empty_subset _
  bot := chaotic X
  bot_le _ _ _ := subset_univ _

variable {X : Type u}

theorem le_iff {L L' : Preconvergence X} :
    L ≤ L' ↔ ∀ (F : Filter X) (hF : F.NeBot), L'.lim F hF ⊆ L.lim F hF := Iff.rfl
theorem le_iff_convergesFilter {L L' : Preconvergence X} :
    L ≤ L' ↔ ∀ (F : Filter X) [F.NeBot] (x : X),
      L'.ConvergesFilter F x → L.ConvergesFilter F x := Iff.rfl
@[simp, grind =] theorem bot_eq_chaotic : (⊥ : Preconvergence X) = chaotic X := rfl
@[simp, grind =] theorem top_eq_empty : (⊤ : Preconvergence X) = empty X := rfl
theorem lim_sSup (𝒮 : Set (Preconvergence X)) (F : Filter X) (hF : F.NeBot) :
    (sSup 𝒮).lim F hF = ⋂ L ∈ 𝒮, L.lim F hF := rfl
theorem lim_sInf (𝒮 : Set (Preconvergence X)) (F : Filter X) (hF : F.NeBot) :
    (sInf 𝒮).lim F hF = ⋃ L ∈ 𝒮, L.lim F hF := rfl
theorem lim_sup (L₁ L₂ : Preconvergence X) (F : Filter X) (hF : F.NeBot) :
    (L₁ ⊔ L₂).lim F hF = L₁.lim F hF ∩ L₂.lim F hF := rfl
theorem lim_inf (L₁ L₂ : Preconvergence X) (F : Filter X) (hF : F.NeBot) :
    (L₁ ⊓ L₂).lim F hF = L₁.lim F hF ∪ L₂.lim F hF := rfl
@[simp, grind =] theorem convergesFilter_sSup_iff (𝒮 : Set (Preconvergence X))
    (F : Filter X) [F.NeBot] (x : X) :
    (sSup 𝒮).ConvergesFilter F x ↔ ∀ L ∈ 𝒮, L.ConvergesFilter F x := by
  simp only [convergesFilter_iff, lim_sSup, mem_iInter]
@[simp, grind =] theorem convergesFilter_sInf_iff (𝒮 : Set (Preconvergence X))
    (F : Filter X) [F.NeBot] (x : X) :
    (sInf 𝒮).ConvergesFilter F x ↔ ∃ L ∈ 𝒮, L.ConvergesFilter F x := by
  simp only [convergesFilter_iff, lim_sInf, mem_iUnion, exists_prop]
@[simp, grind =] theorem convergesFilter_iSup_iff {ι : Sort*} (L : ι → Preconvergence X)
    (F : Filter X) [F.NeBot] (x : X) :
    (⨆ i, L i).ConvergesFilter F x ↔ ∀ i, (L i).ConvergesFilter F x := by
  rw [iSup, convergesFilter_sSup_iff, forall_mem_range]
@[simp, grind =] theorem convergesFilter_iInf_iff {ι : Sort*} (L : ι → Preconvergence X)
    (F : Filter X) [F.NeBot] (x : X) :
    (⨅ i, L i).ConvergesFilter F x ↔ ∃ i, (L i).ConvergesFilter F x := by
  rw [iInf, convergesFilter_sInf_iff, exists_range_iff]
@[simp, grind =] theorem convergesFilter_sup_iff (L₁ L₂ : Preconvergence X)
    (F : Filter X) [F.NeBot] (x : X) :
    (L₁ ⊔ L₂).ConvergesFilter F x ↔ L₁.ConvergesFilter F x ∧ L₂.ConvergesFilter F x := Iff.rfl
@[simp, grind =] theorem convergesFilter_inf_iff (L₁ L₂ : Preconvergence X)
    (F : Filter X) [F.NeBot] (x : X) :
    (L₁ ⊓ L₂).ConvergesFilter F x ↔ L₁.ConvergesFilter F x ∨ L₂.ConvergesFilter F x := Iff.rfl

end CompleteLattice

section InitialAndFinal

variable {X : Type u} {Y : Type v} {ι : Type w}
variable {D : Type*} [Preorder D] [IsDirected D (· ≤ ·)] [Nonempty D]

/-- Pullback (single-map initial) preconvergence `f⁻¹L` on `X` along `f : X → Y`. -/
def comap (f : X → Y) (L : Preconvergence Y) : Preconvergence X where
  lim F hF := let _ : F.NeBot := hF; {x : X | L.ConvergesFilter (Filter.map f F) (f x)}
theorem comap_def (f : X → Y) (L : Preconvergence Y) :
    comap f L =
      { lim := fun F hF ↦
          let _ : F.NeBot := hF; {x : X | L.ConvergesFilter (Filter.map f F) (f x)} } := rfl
@[simp, grind =] theorem convergesFilter_comap_iff (f : X → Y) (L : Preconvergence Y)
    (F : Filter X) [F.NeBot] (x : X) :
    (comap f L).ConvergesFilter F x ↔ L.ConvergesFilter (Filter.map f F) (f x) := Iff.rfl
@[simp, grind =] theorem convergesNet_comap_iff (f : X → Y) (L : Preconvergence Y)
    (φ : D → X) (x : X) : (comap f L).ConvergesNet φ x ↔ L.ConvergesNet (f ∘ φ) (f x) := by
  rw [convergesNet_iff, convergesFilter_comap_iff, convergesNet_iff]
  exact L.convergesFilter_congr (inducedNetFilter_comp f φ).symm

/-- Initial preconvergence `⋁ᵢ fᵢ⁻¹Lᵢ` on `X` induced by a family `f : ∀ i, X → Y' i`. -/
def induced {Y' : ι → Type v} (f : ∀ i, X → Y' i) (L : ∀ i, Preconvergence (Y' i)) :
    Preconvergence X := ⨆ i, comap (f i) (L i)
theorem induced_def {Y' : ι → Type v} (f : ∀ i, X → Y' i) (L : ∀ i, Preconvergence (Y' i)) :
    induced f L = ⨆ i, comap (f i) (L i) := rfl
@[simp, grind =] theorem convergesFilter_induced_iff {Y' : ι → Type v} (f : ∀ i, X → Y' i)
    (L : ∀ i, Preconvergence (Y' i)) (F : Filter X) [F.NeBot] (x : X) :
    (induced f L).ConvergesFilter F x ↔
      ∀ i, (L i).ConvergesFilter (Filter.map (f i) F) (f i x) := by
  rw [induced, convergesFilter_iSup_iff]; rfl
@[simp, grind =] theorem convergesNet_induced_iff {Y' : ι → Type v} (f : ∀ i, X → Y' i)
    (L : ∀ i, Preconvergence (Y' i)) (φ : D → X) (x : X) :
    (induced f L).ConvergesNet φ x ↔ ∀ i, (L i).ConvergesNet (f i ∘ φ) (f i x) := by
  simp only [convergesNet_iff, convergesFilter_induced_iff]
  exact forall_congr' fun i ↦ (L i).convergesFilter_congr (inducedNetFilter_comp (f i) φ).symm

/-- Subspace preconvergence `L|_S` on `S : Set X`, induced by `Subtype.val : ↥S → X`. -/
def subspace (L : Preconvergence X) (S : Set X) : Preconvergence ↥S := comap Subtype.val L
theorem subspace_def (L : Preconvergence X) (S : Set X) : L.subspace S = comap Subtype.val L := rfl
@[simp, grind =] theorem convergesFilter_subspace_iff (L : Preconvergence X) (S : Set X)
    (F : Filter ↥S) [F.NeBot] (x : ↥S) :
    (L.subspace S).ConvergesFilter F x ↔ L.ConvergesFilter (Filter.map Subtype.val F) x.1 :=
  Iff.rfl
@[simp, grind =] theorem convergesNet_subspace_iff (L : Preconvergence X) (S : Set X)
    (φ : D → ↥S) (x : ↥S) :
    (L.subspace S).ConvergesNet φ x ↔ L.ConvergesNet (Subtype.val ∘ φ) x.1 :=
  convergesNet_comap_iff Subtype.val L φ x

/-- Binary product preconvergence on `X × Y`, induced by `Prod.fst` and `Prod.snd`. -/
def prod (L₁ : Preconvergence X) (L₂ : Preconvergence Y) : Preconvergence (X × Y) :=
  comap Prod.fst L₁ ⊔ comap Prod.snd L₂
theorem prod_def (L₁ : Preconvergence X) (L₂ : Preconvergence Y) :
    L₁.prod L₂ = comap Prod.fst L₁ ⊔ comap Prod.snd L₂ := rfl
@[simp, grind =] theorem convergesFilter_prod_iff (L₁ : Preconvergence X) (L₂ : Preconvergence Y)
    (F : Filter (X × Y)) [F.NeBot] (p : X × Y) :
    (L₁.prod L₂).ConvergesFilter F p ↔
      L₁.ConvergesFilter (Filter.map Prod.fst F) p.1 ∧
        L₂.ConvergesFilter (Filter.map Prod.snd F) p.2 := Iff.rfl
@[simp, grind =] theorem convergesNet_prod_iff (L₁ : Preconvergence X) (L₂ : Preconvergence Y)
    (φ : D → X × Y) (p : X × Y) :
    (L₁.prod L₂).ConvergesNet φ p ↔
      L₁.ConvergesNet (Prod.fst ∘ φ) p.1 ∧ L₂.ConvergesNet (Prod.snd ∘ φ) p.2 := by
  rw [convergesNet_iff, convergesFilter_prod_iff, ← convergesNet_comap_iff,
    ← convergesNet_comap_iff, convergesNet_iff, convergesNet_iff]; rfl

/-- Indexed product preconvergence on `∀ i, X' i`, induced by coordinate evaluation projections. -/
def pi {X' : ι → Type u} (L : ∀ i, Preconvergence (X' i)) : Preconvergence (∀ i, X' i) :=
  induced (fun i (g : ∀ j, X' j) ↦ g i) L
theorem pi_def {X' : ι → Type u} (L : ∀ i, Preconvergence (X' i)) :
    pi L = induced (fun i (g : ∀ j, X' j) ↦ g i) L := rfl
@[simp, grind =] theorem convergesFilter_pi_iff {X' : ι → Type u} (L : ∀ i, Preconvergence (X' i))
    (F : Filter (∀ i, X' i)) [F.NeBot] (x : ∀ i, X' i) :
    (pi L).ConvergesFilter F x ↔
      ∀ i, (L i).ConvergesFilter (Filter.map (fun g : ∀ j, X' j ↦ g i) F) (x i) :=
  convergesFilter_induced_iff (fun i (g : ∀ j, X' j) ↦ g i) L F x
@[simp, grind =] theorem convergesNet_pi_iff {X' : ι → Type u} (L : ∀ i, Preconvergence (X' i))
    (φ : D → ∀ i, X' i) (x : ∀ i, X' i) :
    (pi L).ConvergesNet φ x ↔ ∀ i, (L i).ConvergesNet (fun d ↦ φ d i) (x i) :=
  convergesNet_induced_iff (fun i (g : ∀ j, X' j) ↦ g i) L φ x

/-- Pushforward (single-map final) preconvergence `fL` on `Y` along `f : X → Y`. -/
def map (f : X → Y) (L : Preconvergence X) : Preconvergence Y where
  lim F _ := {y : Y | ∃ (x : X) (G : Filter X) (hG : G.NeBot),
    f x = y ∧ @ConvergesFilter X L G hG x ∧ Filter.map f G = F}
theorem map_def (f : X → Y) (L : Preconvergence X) :
    map f L =
      { lim := fun F _ ↦ {y : Y | ∃ (x : X) (G : Filter X) (hG : G.NeBot),
          f x = y ∧ @ConvergesFilter X L G hG x ∧ Filter.map f G = F} } := rfl
@[simp, grind =] theorem convergesFilter_map_iff (f : X → Y) (L : Preconvergence X)
    (F : Filter Y) [F.NeBot] (y : Y) :
    (map f L).ConvergesFilter F y ↔ ∃ (x : X) (G : Filter X) (hG : G.NeBot),
      f x = y ∧ @ConvergesFilter X L G hG x ∧ Filter.map f G = F := Iff.rfl

/-- Final preconvergence `⋀ᵢ fᵢLᵢ` on `Y` coinduced by `f : ∀ i, X' i → Y`. -/
def coinduced {X' : ι → Type u} (f : ∀ i, X' i → Y) (L : ∀ i, Preconvergence (X' i)) :
    Preconvergence Y := ⨅ i, map (f i) (L i)
theorem coinduced_def {X' : ι → Type u} (f : ∀ i, X' i → Y) (L : ∀ i, Preconvergence (X' i)) :
    coinduced f L = ⨅ i, map (f i) (L i) := rfl
@[simp, grind =] theorem convergesFilter_coinduced_iff {X' : ι → Type u}
    (f : ∀ i, X' i → Y) (L : ∀ i, Preconvergence (X' i)) (F : Filter Y) [F.NeBot] (y : Y) :
    (coinduced f L).ConvergesFilter F y ↔ ∃ (i : ι) (x : X' i) (G : Filter (X' i)) (hG : G.NeBot),
      f i x = y ∧ @ConvergesFilter (X' i) (L i) G hG x ∧ Filter.map (f i) G = F := by
  rw [coinduced, convergesFilter_iInf_iff]; rfl

/-- Quotient preconvergence on `Quotient s`, coinduced by `Quotient.mk s : X → Quotient s`. -/
def quotient (s : Setoid X) (L : Preconvergence X) : Preconvergence (Quotient s) :=
  map (Quotient.mk s) L
theorem quotient_def (s : Setoid X) (L : Preconvergence X) :
    L.quotient s = map (Quotient.mk s) L := rfl
@[simp, grind =] theorem convergesFilter_quotient_iff (s : Setoid X) (L : Preconvergence X)
    (F : Filter (Quotient s)) [F.NeBot] (q : Quotient s) :
    (L.quotient s).ConvergesFilter F q ↔ ∃ (x : X) (G : Filter X) (hG : G.NeBot),
      Quotient.mk s x = q ∧ @ConvergesFilter X L G hG x ∧ Filter.map (Quotient.mk s) G = F :=
  Iff.rfl

/-- Coproduct preconvergence on `Σ i, X' i`, coinduced by `Sigma.mk`. -/
def coproduct {X' : ι → Type u} (L : ∀ i, Preconvergence (X' i)) : Preconvergence (Σ i, X' i) :=
  coinduced Sigma.mk L
theorem coproduct_def {X' : ι → Type u} (L : ∀ i, Preconvergence (X' i)) :
    coproduct L = coinduced Sigma.mk L := rfl
@[simp, grind =] theorem convergesFilter_coproduct_iff {X' : ι → Type u}
    (L : ∀ i, Preconvergence (X' i)) (F : Filter (Σ i, X' i)) [F.NeBot] (p : Σ i, X' i) :
    (coproduct L).ConvergesFilter F p ↔ ∃ (i : ι) (x : X' i) (G : Filter (X' i)) (hG : G.NeBot),
      Sigma.mk i x = p ∧ @ConvergesFilter (X' i) (L i) G hG x ∧ Filter.map (Sigma.mk i) G = F :=
  convergesFilter_coinduced_iff Sigma.mk L F p

end InitialAndFinal

section ModificationsAndTopologicalNotions

variable {X : Type u}

/-- The `L`-inherence `inh_L(S)` of `S : Set X`. -/
def inherence (L : Preconvergence X) (S : Set X) : Set X :=
  {x : X | ∀ (F : Filter X) [F.NeBot], L.ConvergesFilter F x → S ∈ F}
theorem inherence_def (L : Preconvergence X) (S : Set X) :
    L.inherence S = {x : X | ∀ (F : Filter X) [F.NeBot], L.ConvergesFilter F x → S ∈ F} := rfl
@[simp, grind =] theorem mem_inherence_iff (L : Preconvergence X) {S : Set X} {x : X} :
    x ∈ L.inherence S ↔ ∀ (F : Filter X) [F.NeBot], L.ConvergesFilter F x → S ∈ F := Iff.rfl

/-- A subset `S : Set X` is `L`-open (`S ∈ 𝒪(L)`) if `S ⊆ L.inherence S`. -/
def IsOpen (L : Preconvergence X) (S : Set X) : Prop := S ⊆ L.inherence S
theorem isOpen_def (L : Preconvergence X) (S : Set X) : L.IsOpen S = (S ⊆ L.inherence S) := rfl
@[grind =] theorem isOpen_iff (L : Preconvergence X) {S : Set X} :
    L.IsOpen S ↔ S ⊆ L.inherence S := Iff.rfl
theorem isOpen_iff_forall (L : Preconvergence X) {S : Set X} :
    L.IsOpen S ↔ ∀ x ∈ S, ∀ (F : Filter X) [F.NeBot], L.ConvergesFilter F x → S ∈ F := Iff.rfl

/-- The topological modification `𝒪(L)` of `L : Preconvergence X`. -/
@[instance_reducible]
def topologicalModification (L : Preconvergence X) : TopologicalSpace X where
  IsOpen := L.IsOpen
  isOpen_univ := fun _ _ _ _ _ ↦ Filter.univ_mem
  isOpen_inter := fun _ _ hs ht _ hx F _ hFx ↦ Filter.inter_mem (hs hx.1 F hFx) (ht hx.2 F hFx)
  isOpen_sUnion := fun _ hs _ ⟨t, hts, hxt⟩ F _ hFx ↦
    Filter.mem_of_superset (hs t hts hxt F hFx) (subset_sUnion_of_mem hts)
theorem topologicalModification_def (L : Preconvergence X) :
    L.topologicalModification =
      { IsOpen := L.IsOpen, isOpen_univ := fun _ _ _ _ _ ↦ Filter.univ_mem,
        isOpen_inter := fun _ _ hs ht _ hx F _ hFx ↦
          Filter.inter_mem (hs hx.1 F hFx) (ht hx.2 F hFx),
        isOpen_sUnion := fun _ hs _ ⟨t, hts, hxt⟩ F _ hFx ↦
          Filter.mem_of_superset (hs t hts hxt F hFx) (subset_sUnion_of_mem hts) } := rfl
@[simp, grind norm] theorem isOpen_topologicalModification_iff (L : Preconvergence X)
    (S : Set X) : @TopologicalSpace.IsOpen X L.topologicalModification S ↔ L.IsOpen S := Iff.rfl

/-- The limit modification `⊔(L)` of a preconvergence `L` on `X`. -/
def limitModification (L : Preconvergence X) : Preconvergence X where
  lim F _ := {x : X | ∃ s : Finset {G : Filter X // G.NeBot},
    s.Nonempty ∧ (∀ G ∈ s, L.ConvergesFilter G.1 x) ∧ F ≤ s.sup Subtype.val}
theorem limitModification_def (L : Preconvergence X) :
    L.limitModification =
      { lim := fun F _ ↦ {x : X | ∃ s : Finset {G : Filter X // G.NeBot},
          s.Nonempty ∧ (∀ G ∈ s, L.ConvergesFilter G.1 x) ∧ F ≤ s.sup Subtype.val} } := rfl
@[simp, grind =] theorem convergesFilter_limitModification_iff (L : Preconvergence X)
    (F : Filter X) [F.NeBot] (x : X) :
    L.limitModification.ConvergesFilter F x ↔ ∃ s : Finset {G : Filter X // G.NeBot},
      s.Nonempty ∧ (∀ G ∈ s, L.ConvergesFilter G.1 x) ∧ F ≤ s.sup Subtype.val := Iff.rfl

/-- Continuous convergence preconvergence `𝒞` on `ContinuousMap L L'`. -/
def continuousConvergence {Y : Type v} (L : Preconvergence X) (L' : Preconvergence Y) :
    Preconvergence (ContinuousMap L L') where
  lim F hF :=
    let _ : F.NeBot := hF
    {f : ContinuousMap L L' | ∀ (H : Filter X) [H.NeBot] (x : X), L.ConvergesFilter H x →
      L'.ConvergesFilter (Filter.map (fun p : ContinuousMap L L' × X ↦ p.1 p.2) (F ×ˢ H)) (f x)}
theorem continuousConvergence_def {Y : Type v} (L : Preconvergence X) (L' : Preconvergence Y) :
    continuousConvergence L L' =
      { lim := fun F hF ↦
          let _ : F.NeBot := hF
          {f : ContinuousMap L L' | ∀ (H : Filter X) [H.NeBot] (x : X), L.ConvergesFilter H x →
            L'.ConvergesFilter
              (Filter.map (fun p : ContinuousMap L L' × X ↦ p.1 p.2) (F ×ˢ H)) (f x)} } := rfl
@[simp, grind =] theorem convergesFilter_continuousConvergence_iff {Y : Type v}
    (L : Preconvergence X) (L' : Preconvergence Y)
    (F : Filter (ContinuousMap L L')) [F.NeBot] (f : ContinuousMap L L') :
    (continuousConvergence L L').ConvergesFilter F f ↔
      ∀ (H : Filter X) [H.NeBot] (x : X), L.ConvergesFilter H x →
        L'.ConvergesFilter
          (Filter.map (fun p : ContinuousMap L L' × X ↦ p.1 p.2) (F ×ˢ H)) (f x) := Iff.rfl

/-- The `L`-adherence `adh_L(S)` of `S : Set X`. -/
def adherence (L : Preconvergence X) (S : Set X) : Set X :=
  {x : X | ∃ (F : Filter X) (hF : F.NeBot), Filter.Meshes F S ∧ @ConvergesFilter X L F hF x}
theorem adherence_def (L : Preconvergence X) (S : Set X) :
    L.adherence S =
      {x : X | ∃ (F : Filter X) (hF : F.NeBot),
        Filter.Meshes F S ∧ @ConvergesFilter X L F hF x} := rfl
@[simp, grind =] theorem mem_adherence_iff (L : Preconvergence X) {S : Set X} {x : X} :
    x ∈ L.adherence S ↔
      ∃ (F : Filter X) (hF : F.NeBot), Filter.Meshes F S ∧ @ConvergesFilter X L F hF x := Iff.rfl

/-- A subset `S : Set X` is `L`-closed if `Sᶜ` is `L`-open. -/
def IsClosed (L : Preconvergence X) (S : Set X) : Prop := L.IsOpen Sᶜ
theorem isClosed_def (L : Preconvergence X) (S : Set X) : L.IsClosed S = L.IsOpen Sᶜ := rfl
@[grind =] theorem isClosed_iff (L : Preconvergence X) {S : Set X} :
    L.IsClosed S ↔ L.IsOpen Sᶜ := Iff.rfl

/-- A preconvergence `L` on `X : Type u` is compact if every bundled net `φ : Net X` admits a
convergent Aarnes--Andenaes subnet `ψ : Net X`. -/
def IsCompact (L : Preconvergence X) : Prop :=
  ∀ φ : Net X, ∃ (ψ : Net X) (x : X), IsAASubnet φ.toFun ψ.toFun ∧ L.ConvergesNet ψ.toFun x
theorem isCompact_def (L : Preconvergence X) :
    L.IsCompact = (∀ φ : Net X, ∃ (ψ : Net X) (x : X),
      IsAASubnet φ.toFun ψ.toFun ∧ L.ConvergesNet ψ.toFun x) := rfl
@[grind =] theorem isCompact_iff (L : Preconvergence X) :
    L.IsCompact ↔ ∀ φ : Net X, ∃ (ψ : Net X) (x : X),
      IsAASubnet φ.toFun ψ.toFun ∧ L.ConvergesNet ψ.toFun x := Iff.rfl

/-- `𝒞` is a local convergence cover for `L` at `x : X` if every proper filter `L`-converging to
`x` contains some `C ∈ 𝒞`. -/
def isLocalConvergenceCover (L : Preconvergence X) (𝒞 : Set (Set X)) (x : X) : Prop :=
  ∀ (F : Filter X) [F.NeBot], L.ConvergesFilter F x → ∃ C ∈ 𝒞, C ∈ F
theorem isLocalConvergenceCover_def (L : Preconvergence X) (𝒞 : Set (Set X)) (x : X) :
    L.isLocalConvergenceCover 𝒞 x =
      (∀ (F : Filter X) [F.NeBot], L.ConvergesFilter F x → ∃ C ∈ 𝒞, C ∈ F) := rfl
@[grind =] theorem isLocalConvergenceCover_iff (L : Preconvergence X) {𝒞 : Set (Set X)} {x : X} :
    L.isLocalConvergenceCover 𝒞 x ↔
      ∀ (F : Filter X) [F.NeBot], L.ConvergesFilter F x → ∃ C ∈ 𝒞, C ∈ F := Iff.rfl

/-- `𝒞` is a convergence cover for `L` on `X` if it is a local convergence cover at all `x : X`. -/
def isConvergenceCover (L : Preconvergence X) (𝒞 : Set (Set X)) : Prop :=
  ∀ x : X, L.isLocalConvergenceCover 𝒞 x
theorem isConvergenceCover_def (L : Preconvergence X) (𝒞 : Set (Set X)) :
    L.isConvergenceCover 𝒞 = ∀ x : X, L.isLocalConvergenceCover 𝒞 x := rfl
@[grind =] theorem isConvergenceCover_iff (L : Preconvergence X) {𝒞 : Set (Set X)} :
    L.isConvergenceCover 𝒞 ↔ ∀ x : X, L.isLocalConvergenceCover 𝒞 x := Iff.rfl

end ModificationsAndTopologicalNotions

end Preconvergence

end PreconvergenceConstructions

/-! ### Bundled Categories of Preconvergence and Convergence Spaces -/

section BundledPreconvergenceCategories

open CategoryTheory

namespace CategoryTheory
open _root_.CategoryTheory

universe u

/-- Bundled category `PrConvCat` (`PrConv`) of preconvergence spaces and continuous maps. -/
structure PrConvCat where
  /-- Underlying carrier type. -/
  carrier : Type u
  /-- Preconvergence structure on `carrier`. -/
  str : Preconvergence carrier

namespace PrConvCat

/-- Coercion of a bundled preconvergence space to its underlying carrier type. -/
instance : CoeSort PrConvCat.{u} (Type u) := ⟨PrConvCat.carrier⟩
/-- Construct an object of `CategoryTheory.PrConvCat` from `X` and `L : Preconvergence X`. -/
abbrev of (X : Type u) (L : Preconvergence X) : PrConvCat.{u} := ⟨X, L⟩
theorem of_def (X : Type u) (L : Preconvergence X) : PrConvCat.of X L = ⟨X, L⟩ := rfl
/-- Category structure on `CategoryTheory.PrConvCat` with `Preconvergence.ContinuousMap` homs. -/
instance category : Category.{u} PrConvCat.{u} where
  Hom X Y := Preconvergence.ContinuousMap X.str Y.str
  id X := Preconvergence.ContinuousMap.id X.str
  comp f g := g.comp f
/-- Morphisms in `CategoryTheory.PrConvCat` coerce to functions between carrier types. -/
instance (X Y : PrConvCat.{u}) : FunLike (X ⟶ Y) X Y :=
  inferInstanceAs (FunLike (Preconvergence.ContinuousMap X.str Y.str) X Y)
@[simp, defeq, grind =] theorem coe_id (X : PrConvCat.{u}) : ⇑(𝟙 X : X ⟶ X) = _root_.id := rfl
@[simp, defeq, grind =] theorem coe_comp {X Y Z : PrConvCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ⇑(f ≫ g) = ⇑g ∘ ⇑f := rfl
@[ext] theorem hom_ext {X Y : PrConvCat.{u}} {f g : X ⟶ Y} (h : ∀ x : X, f x = g x) : f = g :=
  DFunLike.ext f g h

end PrConvCat

/-- Bundled category `KentConvCat` (`Conv` in Monteiro's terminology) of centered, isotone
convergence spaces (`str.IsConvergence`) and continuous maps. -/
structure KentConvCat where
  /-- Underlying carrier type. -/
  carrier : Type u
  /-- Preconvergence structure on `carrier`. -/
  str : Preconvergence carrier
  /-- Witness that `str` is centered and isotone (`IsConvergence`). -/
  isConvergence : str.IsConvergence

namespace KentConvCat

/-- Coercion of an object of `CategoryTheory.KentConvCat` to its underlying carrier type. -/
instance : CoeSort KentConvCat.{u} (Type u) := ⟨KentConvCat.carrier⟩
/-- Construct an object of `CategoryTheory.KentConvCat` from `X`, `L`, and `hL`. -/
abbrev of (X : Type u) (L : Preconvergence X) (hL : L.IsConvergence) : KentConvCat.{u} :=
  ⟨X, L, hL⟩
theorem of_def (X : Type u) (L : Preconvergence X) (hL : L.IsConvergence) :
    KentConvCat.of X L hL = ⟨X, L, hL⟩ := rfl
/-- Category structure on `CategoryTheory.KentConvCat` with `Preconvergence.ContinuousMap` homs. -/
instance category : Category.{u} KentConvCat.{u} where
  Hom X Y := Preconvergence.ContinuousMap X.str Y.str
  id X := Preconvergence.ContinuousMap.id X.str
  comp f g := g.comp f
/-- Morphisms in `CategoryTheory.KentConvCat` coerce to functions between carrier types. -/
instance (X Y : KentConvCat.{u}) : FunLike (X ⟶ Y) X Y :=
  inferInstanceAs (FunLike (Preconvergence.ContinuousMap X.str Y.str) X Y)
@[simp, defeq, grind =] theorem coe_id (X : KentConvCat.{u}) : ⇑(𝟙 X : X ⟶ X) = _root_.id := rfl
@[simp, defeq, grind =] theorem coe_comp {X Y Z : KentConvCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ⇑(f ≫ g) = ⇑g ∘ ⇑f := rfl
@[ext] theorem hom_ext {X Y : KentConvCat.{u}} {f g : X ⟶ Y} (h : ∀ x : X, f x = g x) : f = g :=
  DFunLike.ext f g h

end KentConvCat

end CategoryTheory

end BundledPreconvergenceCategories


end Papers.arxiv_2412_11011
