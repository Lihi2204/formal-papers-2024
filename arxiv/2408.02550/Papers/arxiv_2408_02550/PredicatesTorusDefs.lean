module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Makowski, "On the Complexity of the
   Conditional Independence Implication Problem With Bounded Cardinalities", arXiv:2408.02550
   (v1), https://arxiv.org/abs/2408.02550v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02550.PredicatesOtori

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Tiled Torus Predicate $\mathrm{Ttori}'$ Definitions (`Section 4.6`)

Definitions and invariance properties of tile-corner indexing `gTile`, the allowed face constraint
sets $\mathcal{D}_{11}, \mathcal{D}_{12}, \mathcal{D}_{21}$, the predicate body `predTtori'Body`,
and the full bounded predicate `predTtori'` from Section 4.6 of Michał Makowski's paper
*On the Complexity of the Conditional Independence Implication Problem With Bounded Cardinalities*
(`arXiv:2408.02550v1`).

## Main declarations

- **Tile indexing & face sets**: `gTile`, `gTile_def`, `gTile_mod`, `gTile_div`, `inD11`,
  `inD12`, `inD21`, `inD11Quad`, `inD12Quad`, `inD21Quad`, `inD11Quad_iff_inD11`,
  `inD12Quad_iff_inD12`, `inD21Quad_iff_inD21`.
- **Tiled torus predicate**: `predTtori'Body`, `predTtori'Body_def`, `predTtori'Body_comp_map`,
  `predTtori'Body_comp_inj`, `predTtori'`, `predTtori'_def`.

## Source correspondence

- `ci-conexptime.tex`, Section 4.6 (`\label{section:tiles}`,
  lines 1050--1070): $\mathcal{D}_{11}, \mathcal{D}_{12}, \mathcal{D}_{21}$,
  $I_{11}, I_{12}, I_{21}$, and $\mathrm{Ttori}'_{\mathcal{D}}$.

## Formalization Notes

- In Section 4.6 (line 1054), $\mathcal{D}_{21}$ is printed as
  `{(4u+2, 4u+1, 4v, 4v+3) : (u,v) ∈ H}` which pairs `{4u+1, 4u+2}` horizontally rather than
  vertically, making $\mathrm{Ttori}'$ unsatisfiable on systems with distinct horizontally adjacent
  tiles. The repaired vertical-seam set `{(4u+2, 4u+3, 4v, 4v+1) : (u,v) ∈ H}` is formalized in
  `inD21` and `inD21Quad` (see `README.md`, `## Formalization Notes`).
- Line 1058 writes `1..k-1` alongside `4t, 4t+1, 4t+2, 4t+3`; using 0-based indexing
  `Fin (4 * D.numTiles)` keeps all `4t + g` indices strictly within `Fin k`.
-/

public section

namespace Papers.arxiv_2408_02550

open scoped BigOperators ENNReal NNReal
open InformationTheory

section TtoriPredicate

/-- Label index `4 * t + g` for tile `t : Fin N` and corner group `g : Fin 4`
(`Section 4.5–4.6`). -/
def gTile {N : ℕ} (t : Fin N) (g : Fin 4) : Fin (4 * N) :=
  ⟨4 * t.1 + g.1, by omega⟩

/-- Definitional unfolding of `gTile`. -/
lemma gTile_def {N : ℕ} (t : Fin N) (g : Fin 4) :
    (gTile t g).1 = 4 * t.1 + g.1 := by
  unfold gTile; rfl

lemma gTile_mod {N : ℕ} (t : Fin N) (g : Fin 4) : (gTile t g).1 % 4 = g.1 := by
  rw [gTile_def]; omega

lemma gTile_div {N : ℕ} (t : Fin N) (g : Fin 4) : (gTile t g).1 / 4 = t.1 := by
  rw [gTile_def]; omega

/-- Set membership in $\mathcal{D}_{11}$ (`Section 4.6`, line 1052): four corners
`{4t, 4t+1, 4t+2, 4t+3}` of a single tile `t`. -/
def inD11 (D : TilingSystem) (S : Finset (Fin (4 * D.numTiles))) : Bool :=
  decide (∃ t : Fin D.numTiles, S = {gTile t 0, gTile t 1, gTile t 2, gTile t 3})

/-- Set membership in $\mathcal{D}_{12}$ (`Section 4.6`, line 1053): vertical seam
`{4v, 4v+3, 4u+2, 4u+1}` for `(u, v) ∈ V`. -/
def inD12 (D : TilingSystem) (S : Finset (Fin (4 * D.numTiles))) : Bool :=
  decide (∃ u v : Fin D.numTiles,
    D.vert u v = true ∧ S = {gTile v 0, gTile v 3, gTile u 2, gTile u 1})

/-- Repaired set membership in $\mathcal{D}_{21}$ (`Section 4.6`, line 1054 erratum):
horizontal seam `{4u+2, 4u+3, 4v, 4v+1}` for `(u, v) ∈ H`. -/
def inD21 (D : TilingSystem) (S : Finset (Fin (4 * D.numTiles))) : Bool :=
  decide (∃ u v : Fin D.numTiles,
    D.horiz u v = true ∧ S = {gTile u 2, gTile u 3, gTile v 0, gTile v 1})

/-- Group-indexed characterization of $\mathcal{D}_{11}$ for `gTile t₀ 0, ..., gTile t₃ 3`. -/
def inD11Quad (D : TilingSystem) (t₀ t₁ t₂ t₃ : Fin D.numTiles) : Bool :=
  decide (t₀ = t₁ ∧ t₁ = t₂ ∧ t₂ = t₃)

lemma inD11Quad_def (D : TilingSystem) (t₀ t₁ t₂ t₃ : Fin D.numTiles) :
    inD11Quad D t₀ t₁ t₂ t₃ = decide (t₀ = t₁ ∧ t₁ = t₂ ∧ t₂ = t₃) := by
  unfold inD11Quad; rfl

/-- Group-indexed characterization of $\mathcal{D}_{12}$ for `gTile t₀ 0, ..., gTile t₃ 3`. -/
def inD12Quad (D : TilingSystem) (t₀ t₁ t₂ t₃ : Fin D.numTiles) : Bool :=
  decide (t₁ = t₂ ∧ t₀ = t₃ ∧ D.vert t₁ t₀ = true)

lemma inD12Quad_def (D : TilingSystem) (t₀ t₁ t₂ t₃ : Fin D.numTiles) :
    inD12Quad D t₀ t₁ t₂ t₃ = decide (t₁ = t₂ ∧ t₀ = t₃ ∧ D.vert t₁ t₀ = true) := by
  unfold inD12Quad; rfl

/-- Group-indexed characterization of repaired $\mathcal{D}_{21}$ for
`gTile t₀ 0, ..., gTile t₃ 3`. -/
def inD21Quad (D : TilingSystem) (t₀ t₁ t₂ t₃ : Fin D.numTiles) : Bool :=
  decide (t₂ = t₃ ∧ t₀ = t₁ ∧ D.horiz t₂ t₀ = true)

lemma inD21Quad_def (D : TilingSystem) (t₀ t₁ t₂ t₃ : Fin D.numTiles) :
    inD21Quad D t₀ t₁ t₂ t₃ = decide (t₂ = t₃ ∧ t₀ = t₁ ∧ D.horiz t₂ t₀ = true) := by
  unfold inD21Quad; rfl

private lemma gTile_mem_quad_eq {N : ℕ} (t₀ t₁ t₂ t₃ x : Fin N) (g : Fin 4)
    (hx : gTile x g ∈ ({gTile t₀ 0, gTile t₁ 1, gTile t₂ 2, gTile t₃ 3} :
      Finset (Fin (4 * N)))) :
    x = match g with | 0 => t₀ | 1 => t₁ | 2 => t₂ | 3 => t₃ := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with heq | heq | heq | heq <;>
    · have hv := congrArg (fun a : Fin (4 * N) ↦ a.1) heq
      have hm4 := congrArg (· % 4) hv
      simp only [gTile_mod] at hm4
      have hd4 := congrArg (· / 4) hv
      simp only [gTile_div] at hd4
      fin_cases g <;> simp at hm4; exact Fin.ext hd4

lemma inD11Quad_iff_inD11 (D : TilingSystem) (t₀ t₁ t₂ t₃ : Fin D.numTiles) :
    inD11Quad D t₀ t₁ t₂ t₃ = true ↔
      inD11 D {gTile t₀ 0, gTile t₁ 1, gTile t₂ 2, gTile t₃ 3} = true := by
  unfold inD11Quad inD11
  rw [decide_eq_true_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨rfl, rfl, rfl⟩; exact ⟨t₀, rfl⟩
  · rintro ⟨t, hs⟩
    have e0 := gTile_mem_quad_eq t₀ t₁ t₂ t₃ t 0 (by rw [hs]; simp)
    have e1 := gTile_mem_quad_eq t₀ t₁ t₂ t₃ t 1 (by rw [hs]; simp)
    have e2 := gTile_mem_quad_eq t₀ t₁ t₂ t₃ t 2 (by rw [hs]; simp)
    have e3 := gTile_mem_quad_eq t₀ t₁ t₂ t₃ t 3 (by rw [hs]; simp)
    dsimp only at e0 e1 e2 e3
    exact ⟨e0.symm.trans e1, e1.symm.trans e2, e2.symm.trans e3⟩

lemma inD12Quad_iff_inD12 (D : TilingSystem) (t₀ t₁ t₂ t₃ : Fin D.numTiles) :
    inD12Quad D t₀ t₁ t₂ t₃ = true ↔
      inD12 D {gTile t₀ 0, gTile t₁ 1, gTile t₂ 2, gTile t₃ 3} = true := by
  unfold inD12Quad inD12
  rw [decide_eq_true_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨rfl, rfl, hv⟩
    exact ⟨t₁, t₀, hv, by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
  · rintro ⟨u, v, hv, hs⟩
    have e0 := gTile_mem_quad_eq t₀ t₁ t₂ t₃ v 0 (by rw [hs]; simp)
    have e3 := gTile_mem_quad_eq t₀ t₁ t₂ t₃ v 3 (by rw [hs]; simp)
    have e2 := gTile_mem_quad_eq t₀ t₁ t₂ t₃ u 2 (by rw [hs]; simp)
    have e1 := gTile_mem_quad_eq t₀ t₁ t₂ t₃ u 1 (by rw [hs]; simp)
    dsimp only at e0 e1 e2 e3
    refine ⟨e1.symm.trans e2, e0.symm.trans e3, ?_⟩
    rw [← e1, ← e0]; exact hv

lemma inD21Quad_iff_inD21 (D : TilingSystem) (t₀ t₁ t₂ t₃ : Fin D.numTiles) :
    inD21Quad D t₀ t₁ t₂ t₃ = true ↔
      inD21 D {gTile t₀ 0, gTile t₁ 1, gTile t₂ 2, gTile t₃ 3} = true := by
  unfold inD21Quad inD21
  rw [decide_eq_true_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨rfl, rfl, hh⟩
    exact ⟨t₂, t₀, hh, by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
  · rintro ⟨u, v, hh, hs⟩
    have e2 := gTile_mem_quad_eq t₀ t₁ t₂ t₃ u 2 (by rw [hs]; simp)
    have e3 := gTile_mem_quad_eq t₀ t₁ t₂ t₃ u 3 (by rw [hs]; simp)
    have e0 := gTile_mem_quad_eq t₀ t₁ t₂ t₃ v 0 (by rw [hs]; simp)
    have e1 := gTile_mem_quad_eq t₀ t₁ t₂ t₃ v 1 (by rw [hs]; simp)
    dsimp only at e0 e1 e2 e3
    refine ⟨e2.symm.trans e3, e0.symm.trans e1, ?_⟩
    rw [← e2, ← e0]; exact hh

/-- Unquantified body of $\mathrm{Ttori}'_{\mathcal{D}}$ (`Section 4.6`, lines 1061–1070),
joining $\mathrm{Otori}'$ with all face constraints `I₁₁, I₁₂, I₂₁`. -/
def predTtori'Body {Ω α₁ α₂ γ₁ γ₂ αZ β αW αV αVb αF : Type*} [Fintype Ω] [Fintype α₁]
    [Fintype α₂] [Fintype γ₁] [Fintype γ₂] [Fintype αZ] [Fintype β] [Fintype αW]
    [Fintype αV] [Fintype αVb] [Fintype αF] (D : TilingSystem) (p : PMF Ω) (B : Ω → β)
    (X₁ : Ω → α₁) (X₂ : Ω → α₂) (Y₁ : Ω → γ₁) (Y₂ : Ω → γ₂) (Z : Ω → αZ)
    (W : Ω → Fin (4 * D.numTiles + 1) → αW) (V : Ω → Fin (4 * D.numTiles + 1) → αV)
    (Vb : Ω → Fin (4 * D.numTiles + 1) → αVb) (F : Ω → αF) : Prop :=
  predOtori' p B X₁ X₂ Y₁ Y₂ Z W V Vb F ∧
  (∀ t₀ t₁ t₂ t₃ : Fin D.numTiles, !inD11Quad D t₀ t₁ t₂ t₃ = true →
    let S := compl4 (gTile t₀ 0) (gTile t₁ 1) (gTile t₂ 2) (gTile t₃ 3)
    predSatLeThreeQuarters p B ∅ S (fun ω ↦ (X₁ ω, Y₁ ω, Z ω)) V Vb F ∧
    predSatLeThreeQuarters p B S ∅ (fun ω ↦ (X₁ ω, Y₁ ω, Z ω)) V Vb F) ∧
  (∀ t₀ t₁ t₂ t₃ : Fin D.numTiles, !inD12Quad D t₀ t₁ t₂ t₃ = true →
    let S := compl4 (gTile t₀ 0) (gTile t₁ 1) (gTile t₂ 2) (gTile t₃ 3)
    predSatLeThreeQuarters p B ∅ S (fun ω ↦ (X₁ ω, Y₂ ω, Z ω)) V Vb F ∧
    predSatLeThreeQuarters p B S ∅ (fun ω ↦ (X₁ ω, Y₂ ω, Z ω)) V Vb F) ∧
  (∀ t₀ t₁ t₂ t₃ : Fin D.numTiles, !inD21Quad D t₀ t₁ t₂ t₃ = true →
    let S := compl4 (gTile t₀ 0) (gTile t₁ 1) (gTile t₂ 2) (gTile t₃ 3)
    predSatLeThreeQuarters p B ∅ S (fun ω ↦ (X₂ ω, Y₁ ω, Z ω)) V Vb F ∧
    predSatLeThreeQuarters p B S ∅ (fun ω ↦ (X₂ ω, Y₁ ω, Z ω)) V Vb F)

/-- Definitional unfolding of `predTtori'Body`. -/
lemma predTtori'Body_def {Ω α₁ α₂ γ₁ γ₂ αZ β αW αV αVb αF : Type*} [Fintype Ω] [Fintype α₁]
    [Fintype α₂] [Fintype γ₁] [Fintype γ₂] [Fintype αZ] [Fintype β] [Fintype αW]
    [Fintype αV] [Fintype αVb] [Fintype αF] (D : TilingSystem) (p : PMF Ω) (B : Ω → β)
    (X₁ : Ω → α₁) (X₂ : Ω → α₂) (Y₁ : Ω → γ₁) (Y₂ : Ω → γ₂) (Z : Ω → αZ)
    (W : Ω → Fin (4 * D.numTiles + 1) → αW) (V : Ω → Fin (4 * D.numTiles + 1) → αV)
    (Vb : Ω → Fin (4 * D.numTiles + 1) → αVb) (F : Ω → αF) :
    predTtori'Body D p B X₁ X₂ Y₁ Y₂ Z W V Vb F =
      (predOtori' p B X₁ X₂ Y₁ Y₂ Z W V Vb F ∧
      (∀ t₀ t₁ t₂ t₃ : Fin D.numTiles, !inD11Quad D t₀ t₁ t₂ t₃ = true →
        let S := compl4 (gTile t₀ 0) (gTile t₁ 1) (gTile t₂ 2) (gTile t₃ 3)
        predSatLeThreeQuarters p B ∅ S (fun ω ↦ (X₁ ω, Y₁ ω, Z ω)) V Vb F ∧
        predSatLeThreeQuarters p B S ∅ (fun ω ↦ (X₁ ω, Y₁ ω, Z ω)) V Vb F) ∧
      (∀ t₀ t₁ t₂ t₃ : Fin D.numTiles, !inD12Quad D t₀ t₁ t₂ t₃ = true →
        let S := compl4 (gTile t₀ 0) (gTile t₁ 1) (gTile t₂ 2) (gTile t₃ 3)
        predSatLeThreeQuarters p B ∅ S (fun ω ↦ (X₁ ω, Y₂ ω, Z ω)) V Vb F ∧
        predSatLeThreeQuarters p B S ∅ (fun ω ↦ (X₁ ω, Y₂ ω, Z ω)) V Vb F) ∧
      (∀ t₀ t₁ t₂ t₃ : Fin D.numTiles, !inD21Quad D t₀ t₁ t₂ t₃ = true →
        let S := compl4 (gTile t₀ 0) (gTile t₁ 1) (gTile t₂ 2) (gTile t₃ 3)
        predSatLeThreeQuarters p B ∅ S (fun ω ↦ (X₂ ω, Y₁ ω, Z ω)) V Vb F ∧
        predSatLeThreeQuarters p B S ∅ (fun ω ↦ (X₂ ω, Y₁ ω, Z ω)) V Vb F)) := by
  unfold predTtori'Body; rfl

/-- Full existential predicate $\mathrm{Ttori}'_{\mathcal{D}}$ bounded by `m × n`
(`Section 4.6`, line 1062). -/
def predTtori' (D : TilingSystem) (m n : ℕ) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (p : PMF Ω)
    (B X₁ X₂ Y₁ Y₂ Z F : Ω → Fin (Fintype.card Ω))
    (W V Vb : Ω → Fin (4 * D.numTiles + 1) → Fin (Fintype.card Ω)),
    supportCardRV p B = 2 ∧
    supportCardRV p X₁ ≤ m ∧ supportCardRV p X₂ ≤ m ∧
    supportCardRV p Y₁ ≤ n ∧ supportCardRV p Y₂ ≤ n ∧
    supportCardRV p Z ≤ 2 ∧
    (∀ i, supportCardRV p (fun ω ↦ W ω i) ≤ 2 ∧
      supportCardRV p (fun ω ↦ V ω i) ≤ 2 ∧
      supportCardRV p (fun ω ↦ Vb ω i) ≤ 2) ∧
    supportCardRV p F ≤ 2 ∧
    predTtori'Body D p B X₁ X₂ Y₁ Y₂ Z W V Vb F

/-- Definitional unfolding of `predTtori'`. -/
lemma predTtori'_def (D : TilingSystem) (m n : ℕ) :
    predTtori' D m n =
      (∃ (Ω : Type) (_ : Fintype Ω) (p : PMF Ω)
        (B X₁ X₂ Y₁ Y₂ Z F : Ω → Fin (Fintype.card Ω))
        (W V Vb : Ω → Fin (4 * D.numTiles + 1) → Fin (Fintype.card Ω)),
        supportCardRV p B = 2 ∧
        supportCardRV p X₁ ≤ m ∧ supportCardRV p X₂ ≤ m ∧
        supportCardRV p Y₁ ≤ n ∧ supportCardRV p Y₂ ≤ n ∧
        supportCardRV p Z ≤ 2 ∧
        (∀ i, supportCardRV p (fun ω ↦ W ω i) ≤ 2 ∧
          supportCardRV p (fun ω ↦ V ω i) ≤ 2 ∧
          supportCardRV p (fun ω ↦ Vb ω i) ≤ 2) ∧
        supportCardRV p F ≤ 2 ∧
        predTtori'Body D p B X₁ X₂ Y₁ Y₂ Z W V Vb F) := by
  unfold predTtori'; rfl


/-- Measure-preserving pullback invariance of `predTtori'Body`. -/
theorem predTtori'Body_comp_map {Ω Ω' α₁ α₂ γ₁ γ₂ αZ β αW αV αVb αF : Type*} [Fintype Ω]
    [Fintype Ω'] [Fintype α₁] [Fintype α₂] [Fintype γ₁] [Fintype γ₂] [Fintype αZ]
    [Fintype β] [Fintype αW] [Fintype αV] [Fintype αVb] [Fintype αF] {D : TilingSystem}
    {p : PMF Ω} {p' : PMF Ω'} {π : Ω' → Ω} (hπ : p'.map π = p)
    (hle : Fintype.card Ω ≤ Fintype.card Ω') {B : Ω → β}
    {X₁ : Ω → α₁} {X₂ : Ω → α₂} {Y₁ : Ω → γ₁} {Y₂ : Ω → γ₂} {Z : Ω → αZ}
    {W : Ω → Fin (4 * D.numTiles + 1) → αW} {V : Ω → Fin (4 * D.numTiles + 1) → αV}
    {Vb : Ω → Fin (4 * D.numTiles + 1) → αVb} {F : Ω → αF}
    (h : predTtori'Body D p B X₁ X₂ Y₁ Y₂ Z W V Vb F) :
    predTtori'Body D p' (B ∘ π) (X₁ ∘ π) (X₂ ∘ π) (Y₁ ∘ π) (Y₂ ∘ π) (Z ∘ π)
      (W ∘ π) (V ∘ π) (Vb ∘ π) (F ∘ π) := by
  rw [predTtori'Body_def] at h ⊢
  rcases h with ⟨hOt, h11, h12, h21⟩
  refine ⟨predOtori'_comp_map hπ hle hOt,
    fun t₀ t₁ t₂ t₃ ht ↦
      ⟨predSatBase_comp_map hπ hle (h11 t₀ t₁ t₂ t₃ ht).1,
       predSatBase_comp_map hπ hle (h11 t₀ t₁ t₂ t₃ ht).2⟩,
    fun t₀ t₁ t₂ t₃ ht ↦
      ⟨predSatBase_comp_map hπ hle (h12 t₀ t₁ t₂ t₃ ht).1,
       predSatBase_comp_map hπ hle (h12 t₀ t₁ t₂ t₃ ht).2⟩,
    fun t₀ t₁ t₂ t₃ ht ↦
      ⟨predSatBase_comp_map hπ hle (h21 t₀ t₁ t₂ t₃ ht).1,
       predSatBase_comp_map hπ hle (h21 t₀ t₁ t₂ t₃ ht).2⟩⟩

/-- Injective post-composition invariance of `predTtori'Body`. -/
theorem predTtori'Body_comp_inj {Ω α₁ α₁' α₂ α₂' γ₁ γ₁' γ₂ γ₂' αZ αZ' β β' αW αW' αV αV'
    αVb αVb' αF αF' : Type*} [Fintype Ω] [Fintype α₁] [Fintype α₁'] [Fintype α₂]
    [Fintype α₂'] [Fintype γ₁] [Fintype γ₁'] [Fintype γ₂] [Fintype γ₂'] [Fintype αZ]
    [Fintype αZ'] [Fintype β] [Fintype β'] [Fintype αW] [Fintype αW'] [Fintype αV]
    [Fintype αV'] [Fintype αVb] [Fintype αVb'] [Fintype αF] [Fintype αF'] {D : TilingSystem}
    {p : PMF Ω} {B : Ω → β} {X₁ : Ω → α₁} {X₂ : Ω → α₂} {Y₁ : Ω → γ₁} {Y₂ : Ω → γ₂}
    {Z : Ω → αZ} {W : Ω → Fin (4 * D.numTiles + 1) → αW}
    {V : Ω → Fin (4 * D.numTiles + 1) → αV} {Vb : Ω → Fin (4 * D.numTiles + 1) → αVb}
    {F : Ω → αF} (h : predTtori'Body D p B X₁ X₂ Y₁ Y₂ Z W V Vb F)
    {fB : β → β'} {fX₁ : α₁ → α₁'} {fX₂ : α₂ → α₂'} {fY₁ : γ₁ → γ₁'}
    {fY₂ : γ₂ → γ₂'} {fZ : αZ → αZ'} {fW : αW → αW'} {fV : αV → αV'}
    {fVb : αVb → αVb'} {fF : αF → αF'} (hfB : Function.Injective fB)
    (hfX₁ : Function.Injective fX₁) (hfX₂ : Function.Injective fX₂)
    (hfY₁ : Function.Injective fY₁) (hfY₂ : Function.Injective fY₂)
    (hfZ : Function.Injective fZ) (hfW : Function.Injective fW)
    (hfV : Function.Injective fV) (hfVb : Function.Injective fVb)
    (hfF : Function.Injective fF) :
    predTtori'Body D p (fB ∘ B) (fX₁ ∘ X₁) (fX₂ ∘ X₂) (fY₁ ∘ Y₁) (fY₂ ∘ Y₂) (fZ ∘ Z)
      (fun ω i ↦ fW (W ω i)) (fun ω i ↦ fV (V ω i)) (fun ω i ↦ fVb (Vb ω i)) (fF ∘ F) := by
  rw [predTtori'Body_def] at h ⊢
  rcases h with ⟨hOt, h11, h12, h21⟩
  have he11 := hfX₁.prodMap (hfY₁.prodMap hfZ)
  have he12 := hfX₁.prodMap (hfY₂.prodMap hfZ)
  have he21 := hfX₂.prodMap (hfY₁.prodMap hfZ)
  refine ⟨predOtori'_comp_inj hOt hfB hfX₁ hfX₂ hfY₁ hfY₂ hfZ hfW hfV hfVb hfF,
    fun t₀ t₁ t₂ t₃ ht ↦
      ⟨predSatBase_comp_inj (h11 t₀ t₁ t₂ t₃ ht).1 hfB he11 hfV hfVb hfF,
       predSatBase_comp_inj (h11 t₀ t₁ t₂ t₃ ht).2 hfB he11 hfV hfVb hfF⟩,
    fun t₀ t₁ t₂ t₃ ht ↦
      ⟨predSatBase_comp_inj (h12 t₀ t₁ t₂ t₃ ht).1 hfB he12 hfV hfVb hfF,
       predSatBase_comp_inj (h12 t₀ t₁ t₂ t₃ ht).2 hfB he12 hfV hfVb hfF⟩,
    fun t₀ t₁ t₂ t₃ ht ↦
      ⟨predSatBase_comp_inj (h21 t₀ t₁ t₂ t₃ ht).1 hfB he21 hfV hfVb hfF,
       predSatBase_comp_inj (h21 t₀ t₁ t₂ t₃ ht).2 hfB he21 hfV hfVb hfF⟩⟩

end TtoriPredicate

end Papers.arxiv_2408_02550
