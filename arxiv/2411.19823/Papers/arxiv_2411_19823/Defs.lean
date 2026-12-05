module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eion Mulrenin, Cosmin Pohoata, Dmitrii
   Zakharov, "Color avoidance for monotone paths", arXiv:2411.19823,
   https://arxiv.org/abs/2411.19823. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.TightPath
public import PaperLib.Combinatorics.Ramsey.HypergraphRamsey
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Hom.Basic

/-!
# Core Definitions for Color-Avoiding Monotone Paths

This module provides the foundational definitions and basic APIs for arXiv:2411.19823
(*Color Avoidance for Monotone Paths*, Eion Mulrenin, Cosmin Pohoata, and Dmitrii Zakharov):

1. **Tight monotone paths and Ramsey numbers (`MS`, `colorAvoidingRamsey`)**: `k`-uniform
   tight monotone paths of length `n` on `Fin N`, connected directly to
   `TauCeti.UniformHypergraph.tightPathEdge`, together with `MS k n r` ($MS_k(n; r)$) and
   `colorAvoidingRamsey k n r s` ($A_k(n; r, s)$), finiteness via
   `Finset.exists_isHypergraphRamsey`, threshold equivalences, and $A_k(n; r, 1) = MS_k(n; r)$.
2. **Longest `S`-colored tight monotone paths ending at a `(k - 1)`-tuple**: `HasPathEnd`,
   `longestPathEnd`, strict path-length increment along an `S`-colored `k`-edge, and boundedness
   under absence of `s`-color-avoiding length-`n` paths.
3. **Generalized `S`-increasing sequences (`IterPowerset`, `SLess`, `IsSIncreasing`,
   `sIncreasingMaxLen`)**: Definition `\ref{Sincreasing}` for iterated powersets
   $\mathcal{P}^{(k-2)}([n]^R)$, irreflexivity, injectivity, finiteness, and attainment of the
   extremal length $m_k(n; R, S)$.
4. **Color-avoiding clique Ramsey numbers (`HasColorAvoidingClique`,
   `colorAvoidingCliqueRamsey`)**: $R_k(n; r, s)$ for the concluding conjecture.

## Main declarations

- `Papers.arxiv_2411_19823.monotoneTightPathEdge`,
  `Papers.arxiv_2411_19823.HasColorAvoidingTightPath`,
  `Papers.arxiv_2411_19823.HasMonoTightPath`,
  `Papers.arxiv_2411_19823.IsMonotonePathRamsey`, `Papers.arxiv_2411_19823.MS`,
  `Papers.arxiv_2411_19823.IsColorAvoidingRamsey`,
  `Papers.arxiv_2411_19823.colorAvoidingRamsey`
- `Papers.arxiv_2411_19823.orderEmbInit`, `Papers.arxiv_2411_19823.orderEmbTail`,
  `Papers.arxiv_2411_19823.HasPathEnd`, `Papers.arxiv_2411_19823.longestPathEnd`,
  `Papers.arxiv_2411_19823.longestPathEnd_lt_of_extend`
- `Papers.arxiv_2411_19823.IterPowerset`, `Papers.arxiv_2411_19823.SLess`,
  `Papers.arxiv_2411_19823.IsSIncreasing`, `Papers.arxiv_2411_19823.sIncreasingMaxLen`
- `Papers.arxiv_2411_19823.HasColorAvoidingClique`,
  `Papers.arxiv_2411_19823.colorAvoidingCliqueRamsey`

## Source correspondence

- `pohoata_2025.tex`:
  - Lines 130–131: `monotoneTightPathEdge`, `HasMonoTightPath`, `IsMonotonePathRamsey`, `MS`.
  - Lines 174–176: `HasColorAvoidingTightPath`, `IsColorAvoidingRamsey`, `colorAvoidingRamsey`.
  - Lines 233–234, 284, 342, 419, 510: `HasPathEnd`, `longestPathEnd`.
  - `\label{Sincreasing}` (lines 463–478): `IterPowerset`, `SLess`, `IsSIncreasing`,
    `sIncreasingMaxLen`.
  - Lines 691–692: `HasColorAvoidingClique`, `colorAvoidingCliqueRamsey`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_19823

open Finset

/-! ### 1. Tight Monotone Paths and Color-Avoiding Ramsey Numbers -/

section TightMonotonePaths

/-- The `i`-th `k`-element hyperedge of the tight monotone path of length `n` determined by a
strictly increasing tuple `v : Fin (n + k - 1) ↪o Fin N`. -/
noncomputable def monotoneTightPathEdge (k n : ℕ) {N : ℕ}
    (v : Fin (n + k - 1) ↪o Fin N) (i : Fin n) : {e : Finset (Fin N) // e.card = k} :=
  ⟨Finset.univ.image fun j : Fin k ↦ v ⟨i.1 + j.1, by omega⟩, by
    rw [Finset.card_image_of_injective _ fun a b h ↦ by
      have hval := congrArg Fin.val (v.injective h)
      dsimp only at hval
      exact Fin.ext (by omega), Finset.card_univ, Fintype.card_fin]⟩

/-- Definitional unfolding of `monotoneTightPathEdge`. -/
theorem monotoneTightPathEdge_def (k n : ℕ) {N : ℕ}
    (v : Fin (n + k - 1) ↪o Fin N) (i : Fin n) :
    (monotoneTightPathEdge k n v i).1 =
      Finset.univ.image fun j : Fin k ↦ v ⟨i.1 + j.1, by omega⟩ := by
  rfl

/-- Membership characterization for `monotoneTightPathEdge`. -/
@[simp, grind =]
theorem mem_monotoneTightPathEdge_iff {k n N : ℕ} {v : Fin (n + k - 1) ↪o Fin N} {i : Fin n}
    {x : Fin N} :
    x ∈ (monotoneTightPathEdge k n v i).1 ↔ ∃ j : Fin k, v ⟨i.1 + j.1, by omega⟩ = x := by
  simp only [monotoneTightPathEdge_def, Finset.mem_image, Finset.mem_univ, true_and]

/-- Compatibility with `TauCeti.UniformHypergraph.tightPathEdge`: the underlying `Finset` of
`monotoneTightPathEdge k n v i` is the image of `tightPathEdge k (n + k - 1) i.1` under `v`. -/
theorem monotoneTightPathEdge_val_eq_map_tightPathEdge (k n : ℕ) {N : ℕ}
    (v : Fin (n + k - 1) ↪o Fin N) (i : Fin n) :
    (monotoneTightPathEdge k n v i).1 =
      (TauCeti.UniformHypergraph.tightPathEdge k (n + k - 1) i.1).map v.toEmbedding := by
  ext x
  simp only [mem_monotoneTightPathEdge_iff, Finset.mem_map,
    TauCeti.UniformHypergraph.mem_tightPathEdge_iff, RelEmbedding.coe_toEmbedding]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨⟨i.1 + j.1, by omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩, rfl⟩
  · rintro ⟨m, ⟨hm1, hm2⟩, rfl⟩
    exact ⟨⟨m.1 - i.1, by omega⟩, congrArg v (Fin.ext (by dsimp; omega))⟩

/-- A coloring `Δ` of `k`-subsets of `Fin N` contains an `s`-color-avoiding tight monotone path
of length `n` if some strictly increasing sequence of `n + k - 1` vertices uses at most `s` colors
across its `n` consecutive edges. -/
def HasColorAvoidingTightPath (k n s N : ℕ) {κ : Type*}
    (Δ : {e : Finset (Fin N) // e.card = k} → κ) : Prop :=
  ∃ (v : Fin (n + k - 1) ↪o Fin N) (C : Finset κ),
    C.card ≤ s ∧ ∀ i : Fin n, Δ (monotoneTightPathEdge k n v i) ∈ C

/-- Definitional unfolding of `HasColorAvoidingTightPath`. -/
theorem hasColorAvoidingTightPath_def (k n s N : ℕ) {κ : Type*}
    (Δ : {e : Finset (Fin N) // e.card = k} → κ) :
    HasColorAvoidingTightPath k n s N Δ =
      ∃ (v : Fin (n + k - 1) ↪o Fin N) (C : Finset κ),
        C.card ≤ s ∧ ∀ i : Fin n, Δ (monotoneTightPathEdge k n v i) ∈ C := by
  rfl

/-- Elementwise characterization of `HasColorAvoidingTightPath`. -/
@[simp, grind =]
theorem hasColorAvoidingTightPath_iff {k n s N : ℕ} {κ : Type*}
    {Δ : {e : Finset (Fin N) // e.card = k} → κ} :
    HasColorAvoidingTightPath k n s N Δ ↔
      ∃ (v : Fin (n + k - 1) ↪o Fin N) (C : Finset κ),
        C.card ≤ s ∧ ∀ i : Fin n, Δ (monotoneTightPathEdge k n v i) ∈ C := by
  exact Iff.rfl

/-- Characterization of `HasColorAvoidingTightPath` using the cardinality of the image of edge
colors under `Δ`. -/
theorem hasColorAvoidingTightPath_iff_card_image {k n s N : ℕ} {κ : Type*} [DecidableEq κ]
    {Δ : {e : Finset (Fin N) // e.card = k} → κ} :
    HasColorAvoidingTightPath k n s N Δ ↔
      ∃ v : Fin (n + k - 1) ↪o Fin N,
        (Finset.univ.image fun i : Fin n ↦ Δ (monotoneTightPathEdge k n v i)).card ≤ s := by
  rw [hasColorAvoidingTightPath_iff]
  refine ⟨fun ⟨v, C, hC, hv⟩ ↦ ⟨v, ?_⟩, fun ⟨v, hv⟩ ↦ ⟨v, _, hv, fun i ↦ ?_⟩⟩
  · refine (Finset.card_le_card ?_).trans hC
    intro c hc
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hc
    exact hv i
  · exact Finset.mem_image_of_mem _ (Finset.mem_univ i)

/-- A coloring `Δ` of `k`-subsets of `Fin N` contains a monochromatic tight monotone path of
length `n`. -/
def HasMonoTightPath (k n N : ℕ) {κ : Type*}
    (Δ : {e : Finset (Fin N) // e.card = k} → κ) : Prop :=
  ∃ (v : Fin (n + k - 1) ↪o Fin N) (c : κ),
    ∀ i : Fin n, Δ (monotoneTightPathEdge k n v i) = c

/-- Definitional unfolding of `HasMonoTightPath`. -/
theorem hasMonoTightPath_def (k n N : ℕ) {κ : Type*}
    (Δ : {e : Finset (Fin N) // e.card = k} → κ) :
    HasMonoTightPath k n N Δ =
      ∃ (v : Fin (n + k - 1) ↪o Fin N) (c : κ),
        ∀ i : Fin n, Δ (monotoneTightPathEdge k n v i) = c := by
  rfl

/-- Elementwise characterization of `HasMonoTightPath`. -/
@[simp, grind =]
theorem hasMonoTightPath_iff {k n N : ℕ} {κ : Type*}
    {Δ : {e : Finset (Fin N) // e.card = k} → κ} :
    HasMonoTightPath k n N Δ ↔
      ∃ (v : Fin (n + k - 1) ↪o Fin N) (c : κ),
        ∀ i : Fin n, Δ (monotoneTightPathEdge k n v i) = c := by
  exact Iff.rfl

/-- For `1 ≤ n`, using at most `1` color on a tight monotone path of length `n` is equivalent to
monochromaticity. -/
theorem hasColorAvoidingTightPath_one_iff_hasMonoTightPath {k n N : ℕ} {κ : Type*}
    {Δ : {e : Finset (Fin N) // e.card = k} → κ} (hn : 1 ≤ n) :
    HasColorAvoidingTightPath k n 1 N Δ ↔ HasMonoTightPath k n N Δ := by
  rw [hasColorAvoidingTightPath_iff, hasMonoTightPath_iff]
  refine ⟨fun ⟨v, C, hC, hv⟩ ↦ ?_, fun ⟨v, c, hv⟩ ↦ ?_⟩
  · have hne : C.Nonempty := ⟨Δ (monotoneTightPathEdge k n v ⟨0, hn⟩), hv ⟨0, hn⟩⟩
    obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp (le_antisymm hC (Finset.card_pos.mpr hne))
    exact ⟨v, c, fun i ↦ Finset.mem_singleton.mp (hv i)⟩
  · exact ⟨v, {c}, by simp, fun i ↦ Finset.mem_singleton.mpr (hv i)⟩

/-- `IsMonotonePathRamsey k n r N` holds when every `r`-coloring of `k`-subsets of `Fin N`
contains a monochromatic tight monotone path of length `n`. -/
def IsMonotonePathRamsey (k n r N : ℕ) : Prop :=
  ∀ Δ : {e : Finset (Fin N) // e.card = k} → Fin r, HasMonoTightPath k n N Δ

/-- Definitional unfolding of `IsMonotonePathRamsey`. -/
theorem isMonotonePathRamsey_def (k n r N : ℕ) :
    IsMonotonePathRamsey k n r N =
      (∀ Δ : {e : Finset (Fin N) // e.card = k} → Fin r, HasMonoTightPath k n N Δ) := by
  rfl

/-- Elementwise characterization of `IsMonotonePathRamsey`. -/
@[simp, grind =]
theorem isMonotonePathRamsey_iff {k n r N : ℕ} :
    IsMonotonePathRamsey k n r N ↔
      ∀ Δ : {e : Finset (Fin N) // e.card = k} → Fin r, HasMonoTightPath k n N Δ := by
  exact Iff.rfl

/-- The Moshkovitz–Shapira monotone-path Ramsey number $MS_k(n; r)$. -/
noncomputable def MS (k n r : ℕ) : ℕ :=
  sInf {N : ℕ | IsMonotonePathRamsey k n r N}

/-- Definitional unfolding of `MS`. -/
theorem MS_def (k n r : ℕ) : MS k n r = sInf {N : ℕ | IsMonotonePathRamsey k n r N} := by
  rfl

/-- `IsColorAvoidingRamsey k n r s N` holds when every `r`-coloring of `k`-subsets of `Fin N`
contains a tight monotone path of length `n` using at most `s` colors. -/
def IsColorAvoidingRamsey (k n r s N : ℕ) : Prop :=
  ∀ Δ : {e : Finset (Fin N) // e.card = k} → Fin r, HasColorAvoidingTightPath k n s N Δ

/-- Definitional unfolding of `IsColorAvoidingRamsey`. -/
theorem isColorAvoidingRamsey_def (k n r s N : ℕ) :
    IsColorAvoidingRamsey k n r s N =
      (∀ Δ : {e : Finset (Fin N) // e.card = k} → Fin r, HasColorAvoidingTightPath k n s N Δ) := by
  rfl

/-- Elementwise characterization of `IsColorAvoidingRamsey`. -/
@[simp, grind =]
theorem isColorAvoidingRamsey_iff {k n r s N : ℕ} :
    IsColorAvoidingRamsey k n r s N ↔
      ∀ Δ : {e : Finset (Fin N) // e.card = k} → Fin r, HasColorAvoidingTightPath k n s N Δ := by
  exact Iff.rfl

/-- The color-avoiding monotone-path Ramsey number $A_k(n; r, s)$. -/
noncomputable def colorAvoidingRamsey (k n r s : ℕ) : ℕ :=
  sInf {N : ℕ | IsColorAvoidingRamsey k n r s N}

/-- Definitional unfolding of `colorAvoidingRamsey`. -/
theorem colorAvoidingRamsey_def (k n r s : ℕ) :
    colorAvoidingRamsey k n r s = sInf {N : ℕ | IsColorAvoidingRamsey k n r s N} := by
  rfl

/-- Pullback of a `k`-edge coloring along an order embedding `Fin N ↪o Fin N'`. -/
def pullbackColoring {k N N' : ℕ} {κ : Type*} (f : Fin N ↪o Fin N')
    (Δ : {e : Finset (Fin N') // e.card = k} → κ) :
    {e : Finset (Fin N) // e.card = k} → κ :=
  fun e ↦ Δ ⟨e.1.map f.toEmbedding, (Finset.card_map f.toEmbedding).trans e.2⟩

/-- Evaluation of `pullbackColoring`. -/
@[simp, grind =]
theorem pullbackColoring_apply {k N N' : ℕ} {κ : Type*} (f : Fin N ↪o Fin N')
    (Δ : {e : Finset (Fin N') // e.card = k} → κ) (e : {e : Finset (Fin N) // e.card = k}) :
    pullbackColoring f Δ e =
      Δ ⟨e.1.map f.toEmbedding, (Finset.card_map f.toEmbedding).trans e.2⟩ := by
  rfl

private def castLEOrderEmb {N N' : ℕ} (h : N ≤ N') : Fin N ↪o Fin N' where
  toEmbedding := Fin.castLEEmb h
  map_rel_iff' := Iff.rfl

/-- Upward monotonicity of `HasMonoTightPath` along an order embedding `Fin N ↪o Fin N'`. -/
theorem HasMonoTightPath.of_orderEmb {k n N N' : ℕ} {κ : Type*}
    {Δ : {e : Finset (Fin N') // e.card = k} → κ} (f : Fin N ↪o Fin N')
    (h : HasMonoTightPath k n N (pullbackColoring f Δ)) : HasMonoTightPath k n N' Δ := by
  rw [hasMonoTightPath_iff] at h ⊢
  obtain ⟨v, c, hv⟩ := h
  refine ⟨v.trans f, c, fun i ↦ ?_⟩
  have hmap : (monotoneTightPathEdge k n (v.trans f) i).1 =
      (monotoneTightPathEdge k n v i).1.map f.toEmbedding := by
    ext x
    simp [Finset.mem_map]
  exact (congrArg Δ (Subtype.ext hmap)).trans (hv i)

/-- Upward monotonicity of `HasColorAvoidingTightPath` along an order embedding `Fin N ↪o Fin N'`.
-/
theorem HasColorAvoidingTightPath.of_orderEmb {k n s N N' : ℕ} {κ : Type*}
    {Δ : {e : Finset (Fin N') // e.card = k} → κ} (f : Fin N ↪o Fin N')
    (h : HasColorAvoidingTightPath k n s N (pullbackColoring f Δ)) :
    HasColorAvoidingTightPath k n s N' Δ := by
  rw [hasColorAvoidingTightPath_iff] at h ⊢
  obtain ⟨v, C, hC, hv⟩ := h
  refine ⟨v.trans f, C, hC, fun i ↦ ?_⟩
  have hmap : (monotoneTightPathEdge k n (v.trans f) i).1 =
      (monotoneTightPathEdge k n v i).1.map f.toEmbedding := by
    ext x
    simp [Finset.mem_map]
  have heq : Δ (monotoneTightPathEdge k n (v.trans f) i) =
      pullbackColoring f Δ (monotoneTightPathEdge k n v i) :=
    congrArg Δ (Subtype.ext hmap)
  rw [heq]
  exact hv i

/-- Upward monotonicity of `IsMonotonePathRamsey` in `N`. -/
theorem IsMonotonePathRamsey.mono_N {k n r N N' : ℕ} (hNN' : N ≤ N')
    (h : IsMonotonePathRamsey k n r N) : IsMonotonePathRamsey k n r N' :=
  fun Δ ↦ (h (pullbackColoring (castLEOrderEmb hNN') Δ)).of_orderEmb (castLEOrderEmb hNN')

/-- Upward monotonicity of `IsColorAvoidingRamsey` in `N`. -/
theorem IsColorAvoidingRamsey.mono_N {k n r s N N' : ℕ} (hNN' : N ≤ N')
    (h : IsColorAvoidingRamsey k n r s N) : IsColorAvoidingRamsey k n r s N' :=
  fun Δ ↦ (h (pullbackColoring (castLEOrderEmb hNN') Δ)).of_orderEmb (castLEOrderEmb hNN')

/-- Monotonicity of `HasColorAvoidingTightPath` in `s`. -/
theorem HasColorAvoidingTightPath.mono_s {k n s₁ s₂ N : ℕ} {κ : Type*}
    {Δ : {e : Finset (Fin N) // e.card = k} → κ} (hs : s₁ ≤ s₂)
    (h : HasColorAvoidingTightPath k n s₁ N Δ) : HasColorAvoidingTightPath k n s₂ N Δ := by
  rw [hasColorAvoidingTightPath_iff] at h ⊢
  obtain ⟨v, C, hC, hv⟩ := h
  exact ⟨v, C, hC.trans hs, hv⟩

/-- Monotonicity of `IsColorAvoidingRamsey` in `s`. -/
theorem IsColorAvoidingRamsey.mono_s {k n r s₁ s₂ N : ℕ} (hs : s₁ ≤ s₂)
    (h : IsColorAvoidingRamsey k n r s₁ N) : IsColorAvoidingRamsey k n r s₂ N :=
  fun Δ ↦ (h Δ).mono_s hs

/-- Existence of a Ramsey threshold for `IsMonotonePathRamsey` via
`Finset.exists_isHypergraphRamsey`. -/
theorem exists_isMonotonePathRamsey {k n r : ℕ} : ∃ N : ℕ, IsMonotonePathRamsey k n r N := by
  obtain ⟨N, hN⟩ := Finset.exists_isHypergraphRamsey k (fun _ : Fin r ↦ n + k - 1)
  refine ⟨N, fun Δ ↦ ?_⟩
  obtain ⟨c, S, hScard, hSmono⟩ := Finset.isHypergraphRamsey_iff.mp hN Δ
  let v : Fin (n + k - 1) ↪o Fin N := S.orderEmbOfFin hScard
  refine ⟨v, c, fun i ↦ Finset.isUniformMono_iff.mp hSmono _ _ fun x hx ↦ ?_⟩
  simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
  obtain ⟨j, rfl⟩ := hx
  exact Finset.orderEmbOfFin_mem S hScard _

/-- Existence of a Ramsey threshold for `IsColorAvoidingRamsey` whenever `1 ≤ s`. -/
theorem exists_isColorAvoidingRamsey {k n r s : ℕ} (hs : 1 ≤ s) :
    ∃ N : ℕ, IsColorAvoidingRamsey k n r s N := by
  obtain ⟨N, hN⟩ := exists_isMonotonePathRamsey (k := k) (n := n) (r := r)
  refine ⟨N, fun Δ ↦ ?_⟩
  obtain ⟨v, c, hv⟩ := hN Δ
  exact ⟨v, {c}, by simpa using hs, fun i ↦ by simp [hv i]⟩

/-- Every `IsMonotonePathRamsey k n r N` bounds `MS k n r ≤ N`. -/
theorem MS_le_of_isMonotonePathRamsey {k n r N : ℕ} (h : IsMonotonePathRamsey k n r N) :
    MS k n r ≤ N := by
  rw [MS_def]
  exact Nat.sInf_le h

/-- Attainment of `MS k n r`. -/
theorem isMonotonePathRamsey_MS (k n r : ℕ) : IsMonotonePathRamsey k n r (MS k n r) := by
  rw [MS_def]
  have hne : ({N : ℕ | IsMonotonePathRamsey k n r N}).Nonempty :=
    exists_isMonotonePathRamsey (k := k) (n := n) (r := r)
  exact Nat.sInf_mem hne

/-- Upper threshold characterization `MS k n r ≤ N ↔ IsMonotonePathRamsey k n r N`. -/
@[simp, grind =]
theorem MS_le_iff {k n r N : ℕ} : MS k n r ≤ N ↔ IsMonotonePathRamsey k n r N :=
  ⟨fun h ↦ (isMonotonePathRamsey_MS k n r).mono_N h, MS_le_of_isMonotonePathRamsey⟩

/-- Strict lower threshold characterization `N < MS k n r ↔ ¬ IsMonotonePathRamsey k n r N`. -/
theorem lt_MS_iff {k n r N : ℕ} : N < MS k n r ↔ ¬ IsMonotonePathRamsey k n r N := by
  rw [← not_le, MS_le_iff]

/-- Every `IsColorAvoidingRamsey k n r s N` bounds `colorAvoidingRamsey k n r s ≤ N`. -/
theorem colorAvoidingRamsey_le_of_isColorAvoidingRamsey {k n r s N : ℕ}
    (h : IsColorAvoidingRamsey k n r s N) : colorAvoidingRamsey k n r s ≤ N := by
  rw [colorAvoidingRamsey_def]
  exact Nat.sInf_le h

/-- Attainment of `colorAvoidingRamsey k n r s` whenever `1 ≤ s`. -/
theorem isColorAvoidingRamsey_colorAvoidingRamsey {k n r : ℕ} {s : ℕ} (hs : 1 ≤ s) :
    IsColorAvoidingRamsey k n r s (colorAvoidingRamsey k n r s) := by
  rw [colorAvoidingRamsey_def]
  have hne : ({N : ℕ | IsColorAvoidingRamsey k n r s N}).Nonempty :=
    exists_isColorAvoidingRamsey (k := k) (n := n) (r := r) hs
  exact Nat.sInf_mem hne

/-- Upper threshold characterization for `colorAvoidingRamsey` when `1 ≤ s`. -/
theorem colorAvoidingRamsey_le_iff {k n r s N : ℕ} (hs : 1 ≤ s) :
    colorAvoidingRamsey k n r s ≤ N ↔ IsColorAvoidingRamsey k n r s N :=
  ⟨fun h ↦ (isColorAvoidingRamsey_colorAvoidingRamsey hs).mono_N h,
    colorAvoidingRamsey_le_of_isColorAvoidingRamsey⟩

/-- Strict lower threshold characterization for `colorAvoidingRamsey` when `1 ≤ s`. -/
theorem lt_colorAvoidingRamsey_iff {k n r s N : ℕ} (hs : 1 ≤ s) :
    N < colorAvoidingRamsey k n r s ↔ ¬ IsColorAvoidingRamsey k n r s N := by
  rw [← not_le, colorAvoidingRamsey_le_iff hs]

/-- For `1 ≤ n`, `colorAvoidingRamsey k n r 1 = MS k n r`. -/
@[simp]
theorem colorAvoidingRamsey_one_eq_MS {k n r : ℕ} (hn : 1 ≤ n) :
    colorAvoidingRamsey k n r 1 = MS k n r := by
  refine le_antisymm ?_ ?_
  · rw [colorAvoidingRamsey_le_iff le_rfl]
    intro Δ
    rw [hasColorAvoidingTightPath_one_iff_hasMonoTightPath hn]
    exact isMonotonePathRamsey_MS k n r Δ
  · rw [MS_le_iff]
    intro Δ
    rw [← hasColorAvoidingTightPath_one_iff_hasMonoTightPath hn]
    exact isColorAvoidingRamsey_colorAvoidingRamsey le_rfl Δ

/-- Grouping colors into `(r + s - 1) / s` buckets of size at most `s` yields
`colorAvoidingRamsey k n r s ≤ MS k n ((r + s - 1) / s)`. -/
theorem colorAvoidingRamsey_le_MS_ceil {k n r s : ℕ} (hs : 1 ≤ s) :
    colorAvoidingRamsey k n r s ≤ MS k n ((r + s - 1) / s) := by
  rw [colorAvoidingRamsey_le_iff hs]
  intro Δ
  let q : ℕ := (r + s - 1) / s
  have hmul_ge : r ≤ s * q := by
    have hdm : (r + s - 1) % s + s * q = r + s - 1 := Nat.mod_add_div (r + s - 1) s
    have hlt : (r + s - 1) % s < s := Nat.mod_lt _ (by omega)
    omega
  have hdiv : ∀ c : Fin r, c.1 / s < q := fun c ↦
    Nat.div_lt_of_lt_mul (lt_of_lt_of_le c.2 hmul_ge)
  let Δ' : {e : Finset (Fin (MS k n q)) // e.card = k} → Fin q :=
    fun e ↦ ⟨(Δ e).1 / s, hdiv (Δ e)⟩
  obtain ⟨v, c₀, hv⟩ := isMonotonePathRamsey_MS k n q Δ'
  let C : Finset (Fin r) := Finset.univ.filter fun c : Fin r ↦ c.1 / s = c₀.1
  have hC_card : C.card ≤ s := by
    have hinj : ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁.1 % s = c₂.1 % s → c₁ = c₂ := fun c₁ h1 c₂ h2 hm ↦ by
      rw [Finset.mem_filter] at h1 h2
      exact Fin.ext (by
        rw [← Nat.div_add_mod c₁.1 s, ← Nat.div_add_mod c₂.1 s, h1.2, h2.2, hm])
    have hle := Finset.card_le_card_of_injOn (fun c : Fin r ↦ c.1 % s)
      (fun c _ ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt c.1 (by omega))))
      (fun c₁ h1 c₂ h2 hm ↦ hinj c₁ (Finset.mem_coe.mp h1) c₂ (Finset.mem_coe.mp h2) hm)
    exact hle.trans_eq (Finset.card_range s)
  refine ⟨v, C, hC_card, fun i ↦ ?_⟩
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  exact congrArg Fin.val (hv i)

end TightMonotonePaths

/-! ### 2. Longest `S`-Colored Tight Monotone Paths Ending at a `(k - 1)`-Tuple -/

section LongestPathEnd

/-- The prefix `(k - 1)`-tuple `w₀ < ... < w_{k-2}` extracted from `w : Fin k ↪o Fin N`. -/
def orderEmbInit {k N : ℕ} (w : Fin k ↪o Fin N) : Fin (k - 1) ↪o Fin N where
  toFun j := w ⟨j.1, by omega⟩
  inj' a b h := Fin.ext (by
    have hval := congrArg Fin.val (w.injective h)
    dsimp only at hval
    omega)
  map_rel_iff' {a b} := by
    change w ⟨a.1, by omega⟩ ≤ w ⟨b.1, by omega⟩ ↔ a ≤ b
    rw [w.le_iff_le]
    exact Iff.rfl

/-- Evaluation of `orderEmbInit`. -/
@[simp, grind =]
theorem orderEmbInit_apply {k N : ℕ} (w : Fin k ↪o Fin N) (j : Fin (k - 1)) :
    orderEmbInit w j = w ⟨j.1, by omega⟩ := by
  rfl

/-- The suffix `(k - 1)`-tuple `w₁ < ... < w_{k-1}` extracted from `w : Fin k ↪o Fin N`. -/
def orderEmbTail {k N : ℕ} (w : Fin k ↪o Fin N) : Fin (k - 1) ↪o Fin N where
  toFun j := w ⟨j.1 + 1, by omega⟩
  inj' a b h := Fin.ext (by
    have hval := congrArg Fin.val (w.injective h)
    dsimp only at hval
    omega)
  map_rel_iff' {a b} := by
    change w ⟨a.1 + 1, by omega⟩ ≤ w ⟨b.1 + 1, by omega⟩ ↔ a ≤ b
    rw [w.le_iff_le]
    change a.1 + 1 ≤ b.1 + 1 ↔ a.1 ≤ b.1
    omega

/-- Evaluation of `orderEmbTail`. -/
@[simp, grind =]
theorem orderEmbTail_apply {k N : ℕ} (w : Fin k ↪o Fin N) (j : Fin (k - 1)) :
    orderEmbTail w j = w ⟨j.1 + 1, by omega⟩ := by
  rfl

/-- There exists an `S`-colored tight monotone path of length `ℓ` whose final `k - 1` vertices
coincide with `t : Fin (k - 1) ↪o Fin N`. -/
def HasPathEnd {k N : ℕ} {κ : Type*} (ℓ : ℕ)
    (Δ : {e : Finset (Fin N) // e.card = k} → κ) (S : Finset κ)
    (t : Fin (k - 1) ↪o Fin N) : Prop :=
  ∃ v : Fin (ℓ + k - 1) ↪o Fin N,
    (∀ j : Fin (k - 1), v ⟨ℓ + j.1, by omega⟩ = t j) ∧
    ∀ i : Fin ℓ, Δ (monotoneTightPathEdge k ℓ v i) ∈ S

/-- Definitional unfolding of `HasPathEnd`. -/
theorem hasPathEnd_def {k N : ℕ} {κ : Type*} (ℓ : ℕ)
    (Δ : {e : Finset (Fin N) // e.card = k} → κ) (S : Finset κ)
    (t : Fin (k - 1) ↪o Fin N) :
    HasPathEnd ℓ Δ S t =
      ∃ v : Fin (ℓ + k - 1) ↪o Fin N,
        (∀ j : Fin (k - 1), v ⟨ℓ + j.1, by omega⟩ = t j) ∧
        ∀ i : Fin ℓ, Δ (monotoneTightPathEdge k ℓ v i) ∈ S := by
  rfl

/-- Elementwise characterization of `HasPathEnd`. -/
@[simp, grind =]
theorem hasPathEnd_iff {k N ℓ : ℕ} {κ : Type*}
    {Δ : {e : Finset (Fin N) // e.card = k} → κ} {S : Finset κ}
    {t : Fin (k - 1) ↪o Fin N} :
    HasPathEnd ℓ Δ S t ↔
      ∃ v : Fin (ℓ + k - 1) ↪o Fin N,
        (∀ j : Fin (k - 1), v ⟨ℓ + j.1, by omega⟩ = t j) ∧
        ∀ i : Fin ℓ, Δ (monotoneTightPathEdge k ℓ v i) ∈ S := by
  exact Iff.rfl

/-- Every `(k - 1)`-tuple vacuously supports an `S`-colored path of length `0`. -/
theorem hasPathEnd_zero {k N : ℕ} {κ : Type*}
    (Δ : {e : Finset (Fin N) // e.card = k} → κ) (S : Finset κ)
    (t : Fin (k - 1) ↪o Fin N) : HasPathEnd 0 Δ S t := by
  rw [hasPathEnd_iff]
  refine ⟨⟨⟨fun x ↦ t ⟨x.1, by omega⟩, fun a b h ↦ Fin.ext (by
    have := congrArg Fin.val (t.injective h)
    dsimp only at this
    omega)⟩, fun {a b} ↦ by
    change t ⟨a.1, by omega⟩ ≤ t ⟨b.1, by omega⟩ ↔ a ≤ b
    rw [t.le_iff_le]
    exact Iff.rfl⟩, fun j ↦ congrArg t (Fin.ext (by simp)), fun i ↦ Fin.elim0 i⟩

/-- Extending an `S`-colored path ending at `orderEmbInit w` by `w ⟨k - 1, _⟩` when the edge
`univ.image w` has color in `S` yields an `S`-colored path of length `ℓ + 1` ending at
`orderEmbTail w`. -/
theorem hasPathEnd_succ_of_extend {k N ℓ : ℕ} {κ : Type*} (hk : 2 ≤ k)
    {Δ : {e : Finset (Fin N) // e.card = k} → κ} {S : Finset κ}
    (w : Fin k ↪o Fin N)
    (hw : Δ ⟨Finset.univ.image w, by
      rw [Finset.card_image_of_injective _ w.injective, Finset.card_univ, Fintype.card_fin]⟩ ∈ S)
    (hℓ : HasPathEnd ℓ Δ S (orderEmbInit w)) :
    HasPathEnd (ℓ + 1) Δ S (orderEmbTail w) := by
  rw [hasPathEnd_iff] at hℓ ⊢
  obtain ⟨v, hv_end, hv_col⟩ := hℓ
  let v'fun : Fin (ℓ + 1 + k - 1) → Fin N := fun x ↦
    if hx : x.1 < ℓ + k - 1 then v ⟨x.1, hx⟩ else w ⟨k - 1, by omega⟩
  have hv'_strict : StrictMono v'fun := by
    intro a b hab
    dsimp only [v'fun]
    split_ifs with ha hb hb
    · exact v.strictMono hab
    · have hlt_last : (⟨a.1, ha⟩ : Fin (ℓ + k - 1)) ≤ ⟨ℓ + (k - 2), by omega⟩ :=
        show a.1 ≤ ℓ + (k - 2) by omega
      have h1 : v ⟨a.1, ha⟩ ≤ v ⟨ℓ + (k - 2), by omega⟩ := v.monotone hlt_last
      have h2 : v ⟨ℓ + (k - 2), by omega⟩ = w ⟨k - 2, by omega⟩ := by
        simpa [orderEmbInit_apply] using hv_end ⟨k - 2, by omega⟩
      have h3 : w ⟨k - 2, by omega⟩ < w ⟨k - 1, by omega⟩ :=
        w.strictMono (Fin.mk_lt_mk.mpr (by omega))
      exact lt_of_le_of_lt (h2 ▸ h1) h3
    · omega
    · omega
  let v' : Fin (ℓ + 1 + k - 1) ↪o Fin N := OrderEmbedding.ofStrictMono v'fun hv'_strict
  have hv'_apply : ∀ x : Fin (ℓ + 1 + k - 1), v' x = v'fun x := fun _ ↦ rfl
  refine ⟨v', fun j ↦ ?_, fun i ↦ ?_⟩
  · rw [hv'_apply]
    dsimp only [v'fun]
    by_cases hj : j.1 + 1 = k - 1
    · rw [dite_eq_right (by omega), orderEmbTail_apply]
      exact congrArg w (Fin.ext (by simp [hj]))
    · have hlt_end : ℓ + 1 + j.1 < ℓ + k - 1 := by omega
      rw [dite_eq_left hlt_end]
      have h1 := hv_end ⟨j.1 + 1, by omega⟩
      rw [orderEmbInit_apply] at h1
      rw [orderEmbTail_apply]
      calc v ⟨ℓ + 1 + j.1, hlt_end⟩ = v ⟨ℓ + (j.1 + 1), by omega⟩ :=
            congrArg v (Fin.ext (by dsimp; omega))
        _ = w ⟨j.1 + 1, by omega⟩ := h1
  · by_cases hi : i.1 = ℓ
    · have hEdge : (monotoneTightPathEdge k (ℓ + 1) v' i).1 = Finset.univ.image w := by
        ext x
        simp only [mem_monotoneTightPathEdge_iff, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, rfl⟩
          rw [hv'_apply]
          dsimp only [v'fun]
          by_cases hj : j.1 = k - 1
          · rw [dite_eq_right (by omega)]
            exact ⟨⟨k - 1, by omega⟩, rfl⟩
          · have hij : i.1 + j.1 < ℓ + k - 1 := by omega
            rw [dite_eq_left hij]
            have h1 := hv_end ⟨j.1, by omega⟩
            rw [orderEmbInit_apply] at h1
            refine ⟨j, ?_⟩
            calc w j = w ⟨j.1, by omega⟩ := rfl
              _ = v ⟨ℓ + j.1, by omega⟩ := h1.symm
              _ = v ⟨i.1 + j.1, hij⟩ := congrArg v (Fin.ext (by dsimp; omega))
        · rintro ⟨j, rfl⟩
          refine ⟨j, ?_⟩
          rw [hv'_apply]
          dsimp only [v'fun]
          by_cases hj : j.1 = k - 1
          · rw [dite_eq_right (by omega)]
            exact congrArg w (Fin.ext (by simp [hj]))
          · have hij : i.1 + j.1 < ℓ + k - 1 := by omega
            rw [dite_eq_left hij]
            have h1 := hv_end ⟨j.1, by omega⟩
            rw [orderEmbInit_apply] at h1
            calc v ⟨i.1 + j.1, hij⟩ = v ⟨ℓ + j.1, by omega⟩ :=
                congrArg v (Fin.ext (by dsimp; omega))
              _ = w ⟨j.1, by omega⟩ := h1
              _ = w j := rfl
      have hsub : monotoneTightPathEdge k (ℓ + 1) v' i =
          ⟨Finset.univ.image w, by
            rw [Finset.card_image_of_injective _ w.injective,
              Finset.card_univ, Fintype.card_fin]⟩ :=
        Subtype.ext hEdge
      rw [hsub]
      exact hw
    · have hlt : i.1 < ℓ := by omega
      have hEdge : (monotoneTightPathEdge k (ℓ + 1) v' i).1 =
          (monotoneTightPathEdge k ℓ v ⟨i.1, hlt⟩).1 := by
        ext x
        simp only [mem_monotoneTightPathEdge_iff]
        constructor
        · rintro ⟨j, rfl⟩
          refine ⟨j, ?_⟩
          rw [hv'_apply]
          dsimp only [v'fun]
          have hij : i.1 + j.1 < ℓ + k - 1 := by omega
          rw [dite_eq_left hij]
        · rintro ⟨j, rfl⟩
          refine ⟨j, ?_⟩
          rw [hv'_apply]
          dsimp only [v'fun]
          have hij : i.1 + j.1 < ℓ + k - 1 := by omega
          rw [dite_eq_left hij]
      have hsub : monotoneTightPathEdge k (ℓ + 1) v' i =
          monotoneTightPathEdge k ℓ v ⟨i.1, hlt⟩ :=
        Subtype.ext hEdge
      rw [hsub]
      exact hv_col ⟨i.1, hlt⟩

/-- Length of the longest `S`-colored tight monotone path of length strictly less than `n` ending
at `t : Fin (k - 1) ↪o Fin N`. -/
noncomputable def longestPathEnd (k n N : ℕ) {κ : Type*}
    (Δ : {e : Finset (Fin N) // e.card = k} → κ) (S : Finset κ)
    (t : Fin (k - 1) ↪o Fin N) : ℕ :=
  sSup {ℓ : ℕ | ℓ < n ∧ HasPathEnd ℓ Δ S t}

/-- Definitional unfolding of `longestPathEnd`. -/
theorem longestPathEnd_def (k n N : ℕ) {κ : Type*}
    (Δ : {e : Finset (Fin N) // e.card = k} → κ) (S : Finset κ)
    (t : Fin (k - 1) ↪o Fin N) :
    longestPathEnd k n N Δ S t = sSup {ℓ : ℕ | ℓ < n ∧ HasPathEnd ℓ Δ S t} := by
  rfl

/-- Strict upper bound `longestPathEnd k n N Δ S t < n` whenever `1 ≤ n`. -/
theorem longestPathEnd_lt {k n N : ℕ} {κ : Type*} (hn : 1 ≤ n)
    (Δ : {e : Finset (Fin N) // e.card = k} → κ) (S : Finset κ)
    (t : Fin (k - 1) ↪o Fin N) : longestPathEnd k n N Δ S t < n := by
  rw [longestPathEnd_def]
  have hne : {ℓ : ℕ | ℓ < n ∧ HasPathEnd ℓ Δ S t}.Nonempty :=
    ⟨0, hn, hasPathEnd_zero Δ S t⟩
  have hbdd : BddAbove {ℓ : ℕ | ℓ < n ∧ HasPathEnd ℓ Δ S t} := ⟨n, fun _ h ↦ h.1.le⟩
  exact (Nat.sSup_mem hne hbdd).1

/-- Whenever `Δ` avoids `s`-color-avoiding tight paths of length `n` and `S.card ≤ s`, extending
along an edge `w : Fin k ↪o Fin N` colored in `S` strictly increases `longestPathEnd`. -/
theorem longestPathEnd_lt_of_extend {k n s N : ℕ} {κ : Type*} (hk : 2 ≤ k) (hn : 1 ≤ n)
    {Δ : {e : Finset (Fin N) // e.card = k} → κ} {S : Finset κ} (hS : S.card ≤ s)
    (havoid : ¬ HasColorAvoidingTightPath k n s N Δ) (w : Fin k ↪o Fin N)
    (hw : Δ ⟨Finset.univ.image w, by
      rw [Finset.card_image_of_injective _ w.injective, Finset.card_univ, Fintype.card_fin]⟩ ∈ S) :
    longestPathEnd k n N Δ S (orderEmbInit w) <
      longestPathEnd k n N Δ S (orderEmbTail w) := by
  have hne : {ℓ : ℕ | ℓ < n ∧ HasPathEnd ℓ Δ S (orderEmbInit w)}.Nonempty :=
    ⟨0, hn, hasPathEnd_zero Δ S (orderEmbInit w)⟩
  have hbdd : BddAbove {ℓ : ℕ | ℓ < n ∧ HasPathEnd ℓ Δ S (orderEmbInit w)} :=
    ⟨n, fun _ h ↦ h.1.le⟩
  obtain ⟨hℓ_lt, hℓ_path⟩ := Nat.sSup_mem hne hbdd
  set ℓ : ℕ := sSup {ℓ : ℕ | ℓ < n ∧ HasPathEnd ℓ Δ S (orderEmbInit w)}
  have hℓ_eq : longestPathEnd k n N Δ S (orderEmbInit w) = ℓ := longestPathEnd_def _ _ _ _ _ _
  have hsucc_path : HasPathEnd (ℓ + 1) Δ S (orderEmbTail w) :=
    hasPathEnd_succ_of_extend hk w hw hℓ_path
  have hsucc_lt : ℓ + 1 < n := by
    by_contra hge
    have heq : ℓ + 1 = n := by omega
    rw [heq, hasPathEnd_iff] at hsucc_path
    obtain ⟨v, _, hv_col⟩ := hsucc_path
    exact havoid ⟨v, S, hS, hv_col⟩
  have hmem : ℓ + 1 ∈ {m : ℕ | m < n ∧ HasPathEnd m Δ S (orderEmbTail w)} :=
    ⟨hsucc_lt, hsucc_path⟩
  have hbdd₂ : BddAbove {m : ℕ | m < n ∧ HasPathEnd m Δ S (orderEmbTail w)} :=
    ⟨n, fun _ h ↦ h.1.le⟩
  rw [hℓ_eq, longestPathEnd_def]
  exact Nat.lt_of_succ_le (le_csSup hbdd₂ hmem)

end LongestPathEnd

/-! ### 3. Generalized `S`-Increasing Sequences -/

section SIncreasing

/-- The `d`-fold iterated powerset $\mathcal{P}^{(d)}(\alpha)$ represented cleanly via finite sets.
-/
@[expose, reducible]
def IterPowerset.{u} (α : Type u) : ℕ → Type u
  | 0 => α
  | d + 1 => Finset (IterPowerset α d)

instance instDecidableEqIterPowerset.{u} {α : Type u} [DecidableEq α] (d : ℕ) :
    DecidableEq (IterPowerset α d) := by
  induction d with
  | zero => exact ‹DecidableEq α›
  | succ d _ => exact Finset.decidableEq

instance instFintypeIterPowerset.{u} {α : Type u} [Fintype α] (d : ℕ) :
    Fintype (IterPowerset α d) := by
  induction d with
  | zero => exact ‹Fintype α›
  | succ d _ => exact Finset.fintype

/-- The `S`-less relation $<_S^{(d+2)}$ on $\mathcal{P}^{(d)}([n]^R)$ (Definition
`\ref{Sincreasing}`). At `d = 0`, `x <_S^{(2)} y` holds when `x l < y l` for at least `S`
coordinates `l : Fin R`; at `d + 1`, `ℱ <_S^{(d+3)} ℱ'` holds when some `F' ∈ ℱ'` dominates
every `F ∈ ℱ`. -/
def SLess (n R S : ℕ) : (d : ℕ) → IterPowerset (Fin R → Fin n) d →
    IterPowerset (Fin R → Fin n) d → Prop
  | 0, x, y => S ≤ (Finset.univ.filter fun l : Fin R ↦ x l < y l).card
  | d + 1, ℱ, ℱ' => ∃ F' ∈ ℱ', ∀ F ∈ ℱ, SLess n R S d F F'

/-- Definitional unfolding of `SLess` at depth `0` ($k = 2$). -/
@[simp, grind =]
theorem sLess_zero_iff {n R S : ℕ} {x y : Fin R → Fin n} :
    SLess n R S 0 x y ↔ S ≤ (Finset.univ.filter fun l : Fin R ↦ x l < y l).card := by
  exact Iff.rfl

/-- Definitional unfolding of `SLess` at successor depth `d + 1`. -/
@[simp, grind =]
theorem sLess_succ_iff {n R S d : ℕ} {ℱ ℱ' : Finset (IterPowerset (Fin R → Fin n) d)} :
    SLess n R S (d + 1) ℱ ℱ' ↔ ∃ F' ∈ ℱ', ∀ F ∈ ℱ, SLess n R S d F F' := by
  exact Iff.rfl

/-- For `1 ≤ S`, `SLess n R S d` is irreflexive at every depth `d`. -/
theorem sLess_irrefl {n R S : ℕ} (hS : 1 ≤ S) :
    ∀ (d : ℕ) (x : IterPowerset (Fin R → Fin n) d), ¬ SLess n R S d x x := by
  intro d
  induction d with
  | zero =>
    intro x h
    rw [sLess_zero_iff] at h
    have hempty : (Finset.univ.filter fun l : Fin R ↦ x l < x l) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun l _ ↦ lt_irrefl (x l)
    rw [hempty, Finset.card_empty] at h
    omega
  | succ d ih =>
    intro ℱ h
    obtain ⟨F', hF'mem, hF'⟩ := sLess_succ_iff.mp h
    exact ih F' (hF' F' hF'mem)

/-- A finite sequence `f : Fin m → IterPowerset (Fin R → Fin n) (k - 2)` belongs to
$M_k(n; R, S)$ (`IsSIncreasing k n R S m f`) if `f i <_S^{(k)} f j` for all `i < j`. -/
def IsSIncreasing (k n R S m : ℕ)
    (f : Fin m → IterPowerset (Fin R → Fin n) (k - 2)) : Prop :=
  ∀ i j : Fin m, i < j → SLess n R S (k - 2) (f i) (f j)

/-- Definitional unfolding of `IsSIncreasing`. -/
theorem isSIncreasing_def (k n R S m : ℕ)
    (f : Fin m → IterPowerset (Fin R → Fin n) (k - 2)) :
    IsSIncreasing k n R S m f =
      (∀ i j : Fin m, i < j → SLess n R S (k - 2) (f i) (f j)) := by
  rfl

/-- Elementwise characterization of `IsSIncreasing`. -/
@[simp, grind =]
theorem isSIncreasing_iff {k n R S m : ℕ}
    {f : Fin m → IterPowerset (Fin R → Fin n) (k - 2)} :
    IsSIncreasing k n R S m f ↔ ∀ i j : Fin m, i < j → SLess n R S (k - 2) (f i) (f j) := by
  exact Iff.rfl

/-- For `1 ≤ S`, every `S`-increasing sequence is injective. -/
theorem IsSIncreasing.injective {k n R S m : ℕ} (hS : 1 ≤ S)
    {f : Fin m → IterPowerset (Fin R → Fin n) (k - 2)} (hf : IsSIncreasing k n R S m f) :
    Function.Injective f := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact absurd (hij ▸ hf i j hlt) (sLess_irrefl hS (k - 2) (f j))
  · rfl
  · exact absurd (hij ▸ hf j i hgt) (sLess_irrefl hS (k - 2) (f i))

/-- Upper boundedness of sequence lengths in $M_k(n; R, S)$ for `1 ≤ S`. -/
theorem bddAbove_sIncreasingLength {k n R S : ℕ} (hS : 1 ≤ S) :
    BddAbove {m : ℕ | ∃ f : Fin m → IterPowerset (Fin R → Fin n) (k - 2),
      IsSIncreasing k n R S m f} := by
  refine ⟨Fintype.card (IterPowerset (Fin R → Fin n) (k - 2)), fun m ⟨f, hf⟩ ↦ ?_⟩
  simpa using Fintype.card_le_of_injective f (hf.injective hS)

/-- The maximum length $m_k(n; R, S)$ of a generalized `S`-increasing sequence in
$\mathcal{P}^{(k-2)}([n]^R)$. -/
noncomputable def sIncreasingMaxLen (k n R S : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ f : Fin m → IterPowerset (Fin R → Fin n) (k - 2), IsSIncreasing k n R S m f}

/-- Definitional unfolding of `sIncreasingMaxLen`. -/
theorem sIncreasingMaxLen_def (k n R S : ℕ) :
    sIncreasingMaxLen k n R S =
      sSup {m : ℕ | ∃ f : Fin m → IterPowerset (Fin R → Fin n) (k - 2),
        IsSIncreasing k n R S m f} := by
  rfl

/-- Existence of a maximum-length `S`-increasing sequence realizing `sIncreasingMaxLen k n R S`
for `1 ≤ S`. -/
theorem exists_isSIncreasing_eq_sIncreasingMaxLen (k n R S : ℕ) (hS : 1 ≤ S) :
    ∃ f : Fin (sIncreasingMaxLen k n R S) → IterPowerset (Fin R → Fin n) (k - 2),
      IsSIncreasing k n R S (sIncreasingMaxLen k n R S) f := by
  rw [sIncreasingMaxLen_def]
  have hne : ({m : ℕ | ∃ f : Fin m → IterPowerset (Fin R → Fin n) (k - 2),
      IsSIncreasing k n R S m f}).Nonempty :=
    ⟨0, ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩⟩
  exact Nat.sSup_mem hne (bddAbove_sIncreasingLength hS)

/-- Upper bound `m ≤ sIncreasingMaxLen k n R S` from an explicit `S`-increasing sequence. -/
theorem le_sIncreasingMaxLen {k n R S m : ℕ} (hS : 1 ≤ S)
    {f : Fin m → IterPowerset (Fin R → Fin n) (k - 2)} (hf : IsSIncreasing k n R S m f) :
    m ≤ sIncreasingMaxLen k n R S := by
  rw [sIncreasingMaxLen_def]
  exact le_csSup (bddAbove_sIncreasingLength hS) ⟨f, hf⟩

end SIncreasing

/-! ### 4. Color-Avoiding Clique Ramsey Numbers -/

section ColorAvoidingClique

/-- A coloring `Δ` of `k`-subsets of `Fin N` contains a `K_n^{(k)}` using at most `s` colors. -/
def HasColorAvoidingClique (k n s N : ℕ) {κ : Type*}
    (Δ : {e : Finset (Fin N) // e.card = k} → κ) : Prop :=
  ∃ (A : Finset (Fin N)) (C : Finset κ),
    A.card = n ∧ C.card ≤ s ∧ ∀ e : {e : Finset (Fin N) // e.card = k}, e.1 ⊆ A → Δ e ∈ C

/-- Definitional unfolding of `HasColorAvoidingClique`. -/
theorem hasColorAvoidingClique_def (k n s N : ℕ) {κ : Type*}
    (Δ : {e : Finset (Fin N) // e.card = k} → κ) :
    HasColorAvoidingClique k n s N Δ =
      ∃ (A : Finset (Fin N)) (C : Finset κ),
        A.card = n ∧ C.card ≤ s ∧ ∀ e : {e : Finset (Fin N) // e.card = k}, e.1 ⊆ A → Δ e ∈ C := by
  rfl

/-- Elementwise characterization of `HasColorAvoidingClique`. -/
@[simp, grind =]
theorem hasColorAvoidingClique_iff {k n s N : ℕ} {κ : Type*}
    {Δ : {e : Finset (Fin N) // e.card = k} → κ} :
    HasColorAvoidingClique k n s N Δ ↔
      ∃ (A : Finset (Fin N)) (C : Finset κ),
        A.card = n ∧ C.card ≤ s ∧ ∀ e : {e : Finset (Fin N) // e.card = k}, e.1 ⊆ A → Δ e ∈ C := by
  exact Iff.rfl

/-- The color-avoiding clique Ramsey number $R_k(n; r, s)$: the least `N` such that every
`r`-coloring of `k`-subsets of `Fin N` contains a `K_n^{(k)}` using at most `s` colors. -/
noncomputable def colorAvoidingCliqueRamsey (k n r s : ℕ) : ℕ :=
  sInf {N : ℕ | ∀ Δ : {e : Finset (Fin N) // e.card = k} → Fin r,
    HasColorAvoidingClique k n s N Δ}

/-- Definitional unfolding of `colorAvoidingCliqueRamsey`. -/
theorem colorAvoidingCliqueRamsey_def (k n r s : ℕ) :
    colorAvoidingCliqueRamsey k n r s =
      sInf {N : ℕ | ∀ Δ : {e : Finset (Fin N) // e.card = k} → Fin r,
        HasColorAvoidingClique k n s N Δ} := by
  rfl

end ColorAvoidingClique

end Papers.arxiv_2411_19823
