module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tung Nguyen, Alex Scott, Paul Seymour,
   "Trees and near-linear stable sets", arXiv:2409.09397, https://arxiv.org/abs/2409.09397, DOI:
   https://doi.org/10.1007/s00493-025-00177-9. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.HereditaryGraph.GyarfasSumner
public import PaperLib.Combinatorics.HereditaryGraph.MulticolourSplit
public import Papers.arxiv_2409_09397.MulticolourStableSets

import PaperLib.Combinatorics.GirthRamseyTheory.ErdosGirthPower
import PaperLib.Combinatorics.HereditaryGraph.ChiBounded
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Prod

/-!
# Multicolour Complete Graphs: Near-Linear Cliques and Monochromatic Clique Covers

This module formalizes the remaining multicolour complete-graph theorems from Section 4 of
Nguyen–Scott–Seymour, *Trees and near-linear stable sets* (`arXiv:2409.09397`, `paper.tex`
lines 846–906):

- `\label{multimulti}` (`multimulti_iff`, `nearLinearMonochromaticCliqueProp_forward`,
  `nearLinearMonochromaticCliqueProp_backward`): for `t ≥ 1` and a finite family `ℋ` of
  `t`-edge-coloured complete graphs, every `ℋ`-free `t`-edge-coloured complete graph has a
  monochromatic clique of size `|V(G)|^{1 - o(1)}` if and only if for every two distinct colours
  `i ≠ j`, `ℋ` contains an `(i, j)`-bicoloured forest and an `(i, j)`-bicoloured complete
  multipartite graph.
- `\label{ChudSey}` and `\label{GSmulticolour}`:
  - `chudSey_forward`: the monochromatic clique-cover bound unconditionally implies the
    bicoloured forest-and-complete-multipartite condition for all `t ≥ 1`.
  - `chudSey_of_gyarfasSumner_le_two`: for `t ≤ 2` (`t = 1` unconditionally, `t = 2` being
    Chudnovsky–Seymour 2014), `\label{ChudSey}` holds under the `1`-colour Gyárfás–Sumner
    conjecture (`SimpleGraph.GyarfasSumnerConjecture`).
  - `chudSey_of_gyarfasSumnerMulticolourAt`, `chudSeyAt_iff_gyarfasSumnerMulticolourConjectureAt`,
    `chudSey_forall_iff_gyarfasSumnerMulticolourConjecture`: for every `t ≥ 1`, `\label{ChudSey}`
    for `t` colours holds if and only if the `(t - 1)`-colour Gyárfás–Sumner conjecture
    (`SimpleGraph.GyarfasSumnerMulticolourConjectureAt (t - 1)`) holds; hence across all `t ≥ 1`,
    `\label{ChudSey}` is equivalent to the full multicolour Gyárfás–Sumner conjecture
    (`SimpleGraph.GyarfasSumnerMulticolourConjecture`).

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2409.09397`), Section 4:
- `\label{GSmulticolour}` (lines 850–856): `SimpleGraph.GyarfasSumnerMulticolourConjecture` and
  its equivalence with `\label{ChudSey}` via
  `chudSey_forall_iff_gyarfasSumnerMulticolourConjecture`.
- `\label{ChudSey}` (lines 879–890): `chudSey_forward`, `chudSey_of_gyarfasSumner_le_two`,
  `chudSey_of_gyarfasSumnerMulticolourAt`, `chudSeyAt_iff_gyarfasSumnerMulticolourConjectureAt`.
- `\label{multimulti}` (lines 894–904): `multimulti_iff`,
  `nearLinearMonochromaticCliqueProp_forward`, `nearLinearMonochromaticCliqueProp_backward`.

## Formalization Notes

- `\label{ChudSey}` (`paper.tex:879–892`): the paper states that `\label{GSconj}` (the `1`-colour
  Gyárfás–Sumner conjecture) implies the equivalence for every `t ≥ 1`. This holds for `t ≤ 2`
  (`chudSey_of_gyarfasSumner_le_two`, with `t = 1` unconditional and `t = 2` due to
  Chudnovsky–Seymour 2014). For general `t ≥ 1` (in particular `t ≥ 3`), the `(2) → (1)` deduction
  via the multicolour `p`-split theorem bounds the chromatic numbers of `(t - 1)`-edge-coloured
  complementary graphs `(c.labelGraph r)ᶜ[P r]` (`chudSey_of_gyarfasSumnerMulticolourAt`), and
  conversely `chudSeyAt_iff_gyarfasSumnerMulticolourConjectureAt` and
  `chudSey_forall_iff_gyarfasSumnerMulticolourConjecture` establish unconditionally that
  `ChudSeyAt t ↔ SimpleGraph.GyarfasSumnerMulticolourConjectureAt (t - 1)`. In addition,
  `paper.tex:891–892` swaps the two bullet labels when writing "deriving the second bullet from
  the first" for deriving bullet `(1)` (the clique-cover bound) from bullet `(2)` (the bicoloured
  forest/multipartite condition). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2409_09397

open SimpleGraph

/-! ### 1. Bicoloured Complete-Graph Labelings and Equivalence API -/

section BicolouredComplete

/-- The canonical `(i, j)`-bicoloured complete-graph edge labeling associated with a simple graph
`H` on `W`: edges of `H` receive colour `i` and non-edges of `H` receive colour `j`. -/
noncomputable def bicolouredLabeling {W κ : Type*} (H : SimpleGraph W) (i j : κ) :
    (⊤ : SimpleGraph W).EdgeLabeling κ := by
  classical
  exact EdgeLabeling.mk (fun u v _ ↦ if H.Adj u v then i else j)
    (fun u v _ ↦ by simp only [H.adj_comm])

lemma bicolouredLabeling_def {W κ : Type*} (H : SimpleGraph W) (i j : κ) :
    bicolouredLabeling H i j =
      let _ := Classical.decRel H.Adj
      EdgeLabeling.mk (fun u v _ ↦ if H.Adj u v then i else j)
        (fun u v _ ↦ by simp only [H.adj_comm]) := by
  classical
  rfl

@[simp, grind =]
lemma get_bicolouredLabeling {W κ : Type*} (H : SimpleGraph W) [DecidableRel H.Adj] (i j : κ)
    (u v : W) (h : u ≠ v) :
    (bicolouredLabeling H i j).get u v h = if H.Adj u v then i else j := by
  rw [bicolouredLabeling_def]
  dsimp only
  rw [EdgeLabeling.get_mk]
  by_cases hadj : H.Adj u v <;> simp [hadj]

lemma labelGraph_bicolouredLabeling {W κ : Type*} (H : SimpleGraph W) {i j : κ} (hij : i ≠ j) :
    (bicolouredLabeling H i j).labelGraph i = H := by
  classical
  ext u v
  rw [TopEdgeLabeling.labelGraph_adj]
  constructor
  · rintro ⟨huv, hc⟩
    rw [get_bicolouredLabeling] at hc
    split_ifs at hc with hadj
    · exact hadj
    · exact absurd hc.symm hij
  · intro hadj
    refine ⟨H.ne_of_adj hadj, ?_⟩
    rw [get_bicolouredLabeling]
    simp [hadj]

/-- A complete-graph edge labeling `colH` is **`(i, j)`-bicoloured** if every edge receives
either colour `i` or colour `j`. -/
def IsBicolouredLabeling {W κ : Type*} (colH : (⊤ : SimpleGraph W).EdgeLabeling κ) (i j : κ) :
    Prop :=
  ∀ ⦃u v : W⦄ (h : u ≠ v), colH.get u v h = i ∨ colH.get u v h = j

lemma isBicolouredLabeling_def {W κ : Type*} (colH : (⊤ : SimpleGraph W).EdgeLabeling κ)
    (i j : κ) :
    IsBicolouredLabeling colH i j ↔
      ∀ ⦃u v : W⦄ (h : u ≠ v), colH.get u v h = i ∨ colH.get u v h = j := Iff.rfl

@[simp, grind =]
lemma isBicolouredLabeling_iff {W κ : Type*} (colH : (⊤ : SimpleGraph W).EdgeLabeling κ)
    (i j : κ) :
    IsBicolouredLabeling colH i j ↔
      ∀ ⦃u v : W⦄ (h : u ≠ v), colH.get u v h = i ∨ colH.get u v h = j := Iff.rfl

lemma isBicolouredLabeling_bicolouredLabeling {W κ : Type*} (H : SimpleGraph W) (i j : κ) :
    IsBicolouredLabeling (bicolouredLabeling H i j) i j := by
  classical
  intro u v h
  rw [get_bicolouredLabeling]
  split_ifs <;> simp

lemma IsBicolouredLabeling.isBicolouredEmbedding {W κ : Type*}
    {colH : (⊤ : SimpleGraph W).EdgeLabeling κ} {i j : κ} (hcol : IsBicolouredLabeling colH i j) :
    colH.IsBicolouredEmbedding (H := colH.labelGraph i) i j (Function.Embedding.refl W) := by
  intro u v huv
  refine ⟨fun hadj ↦ ((TopEdgeLabeling.labelGraph_adj u v).mp hadj).2, fun hnadj ↦ ?_⟩
  rcases hcol huv with hi | hj
  · exact (hnadj ((TopEdgeLabeling.labelGraph_adj u v).mpr ⟨huv, hi⟩)).elim
  · exact hj

lemma isBicolouredLabeling_and_labelGraph_iff_exists {W κ : Type*}
    (colH : (⊤ : SimpleGraph W).EdgeLabeling κ) {i j : κ} (hij : i ≠ j)
    (P : SimpleGraph W → Prop) :
    (IsBicolouredLabeling colH i j ∧ P (colH.labelGraph i)) ↔
      ∃ H : SimpleGraph W, P H ∧
        colH.IsBicolouredEmbedding (H := H) i j (Function.Embedding.refl W) := by
  constructor
  · rintro ⟨hbi, hP⟩
    exact ⟨colH.labelGraph i, hP, hbi.isBicolouredEmbedding⟩
  · rintro ⟨H, hP, hemb⟩
    have hEq : colH.labelGraph i = H := by
      ext u v
      rw [TopEdgeLabeling.labelGraph_adj]
      constructor
      · rintro ⟨huv, hc⟩
        by_contra hnadj
        exact hij (hc.symm.trans ((hemb huv).2 hnadj))
      · intro hadj
        exact ⟨H.ne_of_adj hadj, (hemb (H.ne_of_adj hadj)).1 hadj⟩
    refine ⟨fun u v huv ↦ ?_, hEq ▸ hP⟩
    by_cases hadj : H.Adj u v
    · exact Or.inl ((hemb huv).1 hadj)
    · exact Or.inr ((hemb huv).2 hadj)

theorem hasColouredIndCopy_iff_hasBicolouredIndCopy_of_isBicolouredLabeling {V W κ : Type*}
    {c : (⊤ : SimpleGraph V).EdgeLabeling κ} {colH : (⊤ : SimpleGraph W).EdgeLabeling κ}
    {i j : κ} (hbi : IsBicolouredLabeling colH i j) :
    HasColouredIndCopy c colH ↔ c.HasBicolouredIndCopy (colH.labelGraph i) i j := by
  rw [hasColouredIndCopy_iff, EdgeLabeling.hasBicolouredIndCopy_def]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f.toEmbedding, fun u v huv ↦ ⟨fun hadj ↦ ?_, fun hnadj ↦ ?_⟩⟩
    · have hget := hf (show (⊤ : SimpleGraph W).Adj u v from huv)
      exact hget.trans ((TopEdgeLabeling.labelGraph_adj u v).mp hadj).2
    · have hget := hf (show (⊤ : SimpleGraph W).Adj u v from huv)
      have hne : colH.get u v huv ≠ i := fun hi ↦
        hnadj ((TopEdgeLabeling.labelGraph_adj u v).mpr ⟨huv, hi⟩)
      exact hget.trans ((hbi huv).resolve_left hne)
  · rintro ⟨f, hf⟩
    let f' : (⊤ : SimpleGraph W) ↪g (⊤ : SimpleGraph V) :=
      ⟨f, fun {u v} ↦ by simp [f.injective.eq_iff]⟩
    refine ⟨f', fun u v huv ↦ ?_⟩
    change c.get (f u) (f v) (f.injective.ne huv) = colH.get u v huv
    by_cases hadj : (colH.labelGraph i).Adj u v
    · exact ((hf huv).1 hadj).trans ((TopEdgeLabeling.labelGraph_adj u v).mp hadj).2.symm
    · have hne : colH.get u v huv ≠ i := fun hi ↦
        hadj ((TopEdgeLabeling.labelGraph_adj u v).mpr ⟨huv, hi⟩)
      exact ((hf huv).2 hadj).trans ((hbi huv).resolve_left hne).symm

theorem hasColouredIndCopy_bicolouredLabeling_iff {V W κ : Type*}
    {c : (⊤ : SimpleGraph V).EdgeLabeling κ} {H : SimpleGraph W} {i j : κ} (hij : i ≠ j) :
    HasColouredIndCopy c (bicolouredLabeling H i j) ↔ c.HasBicolouredIndCopy H i j := by
  rw [hasColouredIndCopy_iff_hasBicolouredIndCopy_of_isBicolouredLabeling
    (isBicolouredLabeling_bicolouredLabeling H i j), labelGraph_bicolouredLabeling H hij]

lemma HasColouredIndCopy.isBicolouredLabeling_of_bicoloured {V W κ : Type*}
    {G : SimpleGraph V} {colH : (⊤ : SimpleGraph W).EdgeLabeling κ} {i j : κ}
    (h : HasColouredIndCopy (bicolouredLabeling G i j) colH) :
    IsBicolouredLabeling colH i j := by
  classical
  rw [hasColouredIndCopy_iff] at h
  obtain ⟨f, hf⟩ := h
  intro u v huv
  have heq := hf (show (⊤ : SimpleGraph W).Adj u v from huv)
  rw [← heq, get_bicolouredLabeling]
  split_ifs <;> simp

lemma HasColouredIndCopy.isIndContained_of_bicoloured {V W κ : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} {i j : κ} (hij : i ≠ j)
    (h : (bicolouredLabeling G i j).HasBicolouredIndCopy H i j) : H ⊴ G := by
  classical
  obtain ⟨f, hf⟩ := h
  refine ⟨⟨f, fun {u v} ↦ ?_⟩⟩
  by_cases huv : u = v
  · subst huv; simp
  · constructor
    · intro hG
      by_contra hH
      have h1 := (hf huv).2 hH
      rw [get_bicolouredLabeling] at h1
      simp only [hG, ↓reduceIte] at h1
      exact hij h1
    · intro hH
      have h1 := (hf huv).1 hH
      rw [get_bicolouredLabeling] at h1
      split_ifs at h1 with hG
      · exact hG
      · exact (hij h1.symm).elim

end BicolouredComplete

/-! ### 2. Properties for `\label{multimulti}` and `\label{ChudSey}` -/

section CompleteProperties

/-- Bullet (2) of `\label{ChudSey}` and `\label{multimulti}`: for every two distinct colours
`i ≠ j : Fin t`, the family `(W k, colH k)` contains an `(i, j)`-bicoloured forest and an
`(i, j)`-bicoloured complete multipartite graph. -/
def HasBicolouredForestAndMultipartite.{u} (t : ℕ) {m : ℕ} {W : Fin m → Type u}
    (colH : ∀ k, (⊤ : SimpleGraph (W k)).EdgeLabeling (Fin t)) : Prop :=
  ∀ i j : Fin t, i ≠ j →
    (∃ k : Fin m, IsBicolouredLabeling (colH k) i j ∧ ((colH k).labelGraph i).IsAcyclic) ∧
    (∃ k : Fin m, IsBicolouredLabeling (colH k) i j ∧
      ((colH k).labelGraph i).IsCompleteMultipartite)

lemma hasBicolouredForestAndMultipartite_def.{u} (t : ℕ) {m : ℕ} {W : Fin m → Type u}
    (colH : ∀ k, (⊤ : SimpleGraph (W k)).EdgeLabeling (Fin t)) :
    HasBicolouredForestAndMultipartite t colH ↔
      ∀ i j : Fin t, i ≠ j →
        (∃ k : Fin m, IsBicolouredLabeling (colH k) i j ∧ ((colH k).labelGraph i).IsAcyclic) ∧
        (∃ k : Fin m, IsBicolouredLabeling (colH k) i j ∧
          ((colH k).labelGraph i).IsCompleteMultipartite) := Iff.rfl

/-- Bullet (1) of `\label{multimulti}`: every `colH`-free `Fin t`-edge-coloured complete graph has
a monochromatic clique of size at least `|V(G)|^{1 - o(1)}`. -/
def NearLinearMonochromaticCliqueProp.{u, v} (t : ℕ) {m : ℕ} {W : Fin m → Type u}
    (colH : ∀ k, (⊤ : SimpleGraph (W k)).EdgeLabeling (Fin t)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ,
    ∀ {V : Type v} [Fintype V] (c : (⊤ : SimpleGraph V).EdgeLabeling (Fin t)),
      N₀ ≤ Fintype.card V → (∀ k : Fin m, IsColouredIndFree c (colH k)) →
      (Fintype.card V : ℝ) ^ (1 - ε) ≤ (c.maxMonochromaticCliqueNum : ℝ)

lemma nearLinearMonochromaticCliqueProp_def.{u, v} (t : ℕ) {m : ℕ} {W : Fin m → Type u}
    (colH : ∀ k, (⊤ : SimpleGraph (W k)).EdgeLabeling (Fin t)) :
    NearLinearMonochromaticCliqueProp.{u, v} t colH ↔
      ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ,
        ∀ {V : Type v} [Fintype V] (c : (⊤ : SimpleGraph V).EdgeLabeling (Fin t)),
          N₀ ≤ Fintype.card V → (∀ k : Fin m, IsColouredIndFree c (colH k)) →
          (Fintype.card V : ℝ) ^ (1 - ε) ≤ (c.maxMonochromaticCliqueNum : ℝ) := Iff.rfl

/-- Bullet (1) of `\label{ChudSey}`: there exists `c > 0` such that every `colH`-free
`Fin t`-edge-coloured complete graph admits a monochromatic clique cover of size at most `c`. -/
def CliqueCoverBoundedProp.{u, v} (t : ℕ) {m : ℕ} {W : Fin m → Type u}
    (colH : ∀ k, (⊤ : SimpleGraph (W k)).EdgeLabeling (Fin t)) : Prop :=
  ∃ c : ℕ, 0 < c ∧
    ∀ {V : Type v} [Finite V] (Gcol : (⊤ : SimpleGraph V).EdgeLabeling (Fin t)),
      (∀ k : Fin m, IsColouredIndFree Gcol (colH k)) → Gcol.HasMonochromaticCliqueCoverLE c

lemma cliqueCoverBoundedProp_def.{u, v} (t : ℕ) {m : ℕ} {W : Fin m → Type u}
    (colH : ∀ k, (⊤ : SimpleGraph (W k)).EdgeLabeling (Fin t)) :
    CliqueCoverBoundedProp.{u, v} t colH ↔
      ∃ c : ℕ, 0 < c ∧
        ∀ {V : Type v} [Finite V] (Gcol : (⊤ : SimpleGraph V).EdgeLabeling (Fin t)),
          (∀ k : Fin m, IsColouredIndFree Gcol (colH k)) → Gcol.HasMonochromaticCliqueCoverLE c :=
  Iff.rfl

/-- The full equivalence statement of `\label{ChudSey}` for a fixed colour count `t`. -/
def ChudSeyAt (t : ℕ) : Prop :=
  ∀ (m : ℕ) (W : Fin m → Type) [∀ k, Finite (W k)]
    (colH : ∀ k, (⊤ : SimpleGraph (W k)).EdgeLabeling (Fin t)),
    CliqueCoverBoundedProp.{0, 0} t colH ↔ HasBicolouredForestAndMultipartite t colH

lemma chudSeyAt_def (t : ℕ) :
    ChudSeyAt t ↔
      ∀ (m : ℕ) (W : Fin m → Type) [∀ k, Finite (W k)]
        (colH : ∀ k, (⊤ : SimpleGraph (W k)).EdgeLabeling (Fin t)),
        CliqueCoverBoundedProp.{0, 0} t colH ↔ HasBicolouredForestAndMultipartite t colH :=
  Iff.rfl

end CompleteProperties

/-! ### 3. Auxiliary Clique, Complete-Multipartite, and Transfer Helpers -/

section AuxHelpers

private lemma isColouredIndFree_pullback_iff_of_equiv {V₁ V₂ W κ : Type*}
    {c : (⊤ : SimpleGraph V₂).EdgeLabeling κ} {colH : (⊤ : SimpleGraph W).EdgeLabeling κ}
    (e : V₁ ≃ V₂) :
    IsColouredIndFree (TopEdgeLabeling.pullback c e.toEmbedding) colH ↔
      IsColouredIndFree c colH := by
  simp only [isColouredIndFree_iff, hasColouredIndCopy_iff]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨f, hf⟩
    let eG : (⊤ : SimpleGraph V₁) ↪g (⊤ : SimpleGraph V₂) :=
      ⟨e.toEmbedding, fun {_ _} ↦ by simp⟩
    exact ⟨eG.comp f, fun _ _ h ↦ hf h⟩
  · rintro ⟨f, hf⟩
    let eInv : (⊤ : SimpleGraph V₂) ↪g (⊤ : SimpleGraph V₁) :=
      ⟨e.symm.toEmbedding, fun {_ _} ↦ by simp⟩
    refine ⟨eInv.comp f, fun u v h ↦ ?_⟩
    have h1 : e (e.symm (f u)) = f u := e.apply_symm_apply (f u)
    have h2 : e (e.symm (f v)) = f v := e.apply_symm_apply (f v)
    change c.get (e (e.symm (f u))) (e (e.symm (f v))) _ = colH.get u v h
    have heq : c.get (e (e.symm (f u))) (e (e.symm (f v)))
        (e.injective.ne ((eInv.comp f).map_adj_iff.mpr h)) =
        c.get (f u) (f v) (f.map_adj_iff.mpr h) := by
      simp only [EdgeLabeling.get_eq, h1, h2]
    exact heq.trans (hf h)

private lemma maxMonochromaticCliqueNum_pullback_equiv {V₁ V₂ κ : Type*}
    (c : (⊤ : SimpleGraph V₂).EdgeLabeling κ) (e : V₁ ≃ V₂) :
    (TopEdgeLabeling.pullback c e.toEmbedding).maxMonochromaticCliqueNum =
      c.maxMonochromaticCliqueNum := by
  have hiso : ∀ a : κ,
      (TopEdgeLabeling.pullback c e.toEmbedding).labelGraph a ≃g c.labelGraph a := fun a ↦
    ⟨e, fun {u v} ↦ by
      simp only [TopEdgeLabeling.labelGraph_adj]
      exact ⟨fun ⟨h, hc⟩ ↦ ⟨fun heq ↦ h (congrArg e heq), hc⟩,
        fun ⟨h, hc⟩ ↦ ⟨e.injective.ne h, hc⟩⟩⟩
  simp only [EdgeLabeling.maxMonochromaticCliqueNum_def]
  congr 1; ext n; simp only [Set.mem_range]
  exact exists_congr fun a ↦ by rw [cliqueNum_congr (hiso a)]

private lemma hasMonochromaticCliqueCoverLE_pullback_equiv {V₁ V₂ κ : Type*}
    {c : (⊤ : SimpleGraph V₂).EdgeLabeling κ} (e : V₁ ≃ V₂) (n : ℕ) :
    (TopEdgeLabeling.pullback c e.toEmbedding).HasMonochromaticCliqueCoverLE n ↔
      c.HasMonochromaticCliqueCoverLE n := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.pullback e.toEmbedding⟩
  have h1 := h.pullback e.symm.toEmbedding
  have heq : TopEdgeLabeling.pullback (TopEdgeLabeling.pullback c e.toEmbedding)
      e.symm.toEmbedding = c := EdgeLabeling.ext_get fun u v h ↦ by
    change c.get (e (e.symm u)) (e (e.symm v)) _ = c.get u v h
    simp only [EdgeLabeling.get_eq, e.apply_symm_apply]
  rwa [heq] at h1

lemma nearLinearMonochromaticCliqueProp_iff_fin.{u, v} {t m : ℕ} {W : Fin m → Type u}
    (colH : ∀ k, (⊤ : SimpleGraph (W k)).EdgeLabeling (Fin t)) :
    NearLinearMonochromaticCliqueProp.{u, v} t colH ↔
      NearLinearMonochromaticCliqueProp.{u, 0} t colH := by
  constructor <;> intro h ε hε <;> obtain ⟨N₀, hN₀⟩ := h ε hε
  · refine ⟨N₀, fun {V} _ c hn hfree ↦ ?_⟩
    let e : ULift.{v} (Fin (Fintype.card V)) ≃ V :=
      Equiv.ulift.trans (Fintype.equivFin V).symm
    have hcard : Fintype.card (ULift.{v} (Fin (Fintype.card V))) = Fintype.card V := by simp
    have hres := hN₀ (TopEdgeLabeling.pullback c e.toEmbedding) (hcard.symm ▸ hn)
      (fun k ↦ (isColouredIndFree_pullback_iff_of_equiv e).mpr (hfree k))
    rwa [hcard, maxMonochromaticCliqueNum_pullback_equiv] at hres
  · refine ⟨N₀, fun {V} _ c hn hfree ↦ ?_⟩
    let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
    have hcard : Fintype.card (Fin (Fintype.card V)) = Fintype.card V := Fintype.card_fin _
    have hres := hN₀ (TopEdgeLabeling.pullback c e.toEmbedding) (hcard.symm ▸ hn)
      (fun k ↦ (isColouredIndFree_pullback_iff_of_equiv e).mpr (hfree k))
    rwa [hcard, maxMonochromaticCliqueNum_pullback_equiv] at hres

lemma cliqueCoverBoundedProp_iff_zero.{u, v} {t m : ℕ} {W : Fin m → Type u}
    (colH : ∀ k, (⊤ : SimpleGraph (W k)).EdgeLabeling (Fin t)) :
    CliqueCoverBoundedProp.{u, v} t colH ↔ CliqueCoverBoundedProp.{u, 0} t colH := by
  constructor <;> rintro ⟨c, hc, h⟩ <;> refine ⟨c, hc, fun {V} _ Gcol hfree ↦ ?_⟩
  · have : Fintype V := Fintype.ofFinite V
    let e : ULift.{v} (Fin (Fintype.card V)) ≃ V :=
      Equiv.ulift.trans (Fintype.equivFin V).symm
    exact (hasMonochromaticCliqueCoverLE_pullback_equiv e c).mp <|
      h (TopEdgeLabeling.pullback Gcol e.toEmbedding)
        (fun k ↦ (isColouredIndFree_pullback_iff_of_equiv e).mpr (hfree k))
  · have : Fintype V := Fintype.ofFinite V
    let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
    exact (hasMonochromaticCliqueCoverLE_pullback_equiv e c).mp <|
      h (TopEdgeLabeling.pullback Gcol e.toEmbedding)
        (fun k ↦ (isColouredIndFree_pullback_iff_of_equiv e).mpr (hfree k))

/-- There exists a colour `a : Fin t` and a monochromatic clique `S` of colour `a` realizing
`c.maxMonochromaticCliqueNum` whenever `1 ≤ t`. -/
theorem exists_isMonochromaticClique_card_eq_maxMonochromaticCliqueNum {V : Type*}
    {t : ℕ} (ht : 1 ≤ t) (c : (⊤ : SimpleGraph V).EdgeLabeling (Fin t)) :
    ∃ (a : Fin t) (S : Finset V),
      c.IsMonochromaticClique a (S : Set V) ∧ S.card = c.maxMonochromaticCliqueNum := by
  have : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  obtain ⟨a, ha⟩ := c.exists_cliqueNum_labelGraph_eq_maxMonochromaticCliqueNum
  obtain ⟨S, hS⟩ := (c.labelGraph a).exists_isNClique_cliqueNum
  exact ⟨a, S, hS.1, hS.2.trans ha⟩

private lemma isCompleteMultipartite_of_embedding_compl_disjCliques {W : Type*} {H : SimpleGraph W}
    {n l : ℕ} (f : H ↪g (disjCliques n l)ᶜ) : H.IsCompleteMultipartite := by
  refine ⟨fun x y z hxy hyz ↦ ?_⟩
  have hn : ∀ a b : W, ¬ H.Adj a b → (f a).1 = (f b).1 := fun a b hab ↦ by
    have hna : ¬ (disjCliques n l)ᶜ.Adj (f a) (f b) := fun h ↦ hab (f.map_adj_iff.mp h)
    rw [compl_adj, disjCliques_adj] at hna
    by_cases heq : f a = f b
    · exact congrArg Prod.fst heq
    · push Not at hna
      exact (hna heq).1
  have h1 : (f x).1 = (f z).1 := (hn x y hxy).trans (hn y z hyz)
  intro hxz
  have hadj : (disjCliques n l)ᶜ.Adj (f x) (f z) := f.map_adj_iff.mpr hxz
  rw [compl_adj, disjCliques_adj] at hadj
  exact hadj.2 ⟨h1, fun h2 ↦ hadj.1 (Prod.ext h1 h2)⟩

private lemma isCompleteMultipartite_compl_disjCliques (n l : ℕ) :
    (disjCliques n l)ᶜ.IsCompleteMultipartite :=
  isCompleteMultipartite_of_embedding_compl_disjCliques Embedding.refl

private lemma cliqueNum_compl_disjCliques_le (r : ℕ) :
    (disjCliques r r)ᶜ.cliqueNum ≤ r := by
  classical
  obtain ⟨S, hS⟩ := (disjCliques r r)ᶜ.exists_isNClique_cliqueNum
  have hinj : Function.Injective (fun x : S ↦ x.1.1) := fun x y h ↦ by
    by_contra hne
    have hadj := hS.1 x.2 y.2 (fun heq ↦ hne (Subtype.ext heq))
    rw [compl_adj, disjCliques_adj] at hadj
    by_cases h2 : x.1.2 = y.1.2
    · exact hadj.1 (Prod.ext h h2)
    · exact hadj.2 ⟨h, h2⟩
  have hle := Fintype.card_le_of_injective _ hinj
  simpa [hS.2] using hle

private lemma cliqueNum_disjCliques_le (r : ℕ) : (disjCliques r r).cliqueNum ≤ r := by
  classical
  obtain ⟨S, hS⟩ := (disjCliques r r).exists_isNClique_cliqueNum
  rcases S.eq_empty_or_nonempty with hEmpty | ⟨s₀, hs₀⟩
  · rw [← hS.2, hEmpty, Finset.card_empty]; exact Nat.zero_le r
  · have hinj : Function.Injective (fun x : S ↦ x.1.2) := fun x y h ↦ by
      by_contra hne
      have hadj := hS.1 x.2 y.2 (fun heq ↦ hne (Subtype.ext heq))
      have h1x : x.1.1 = s₀.1 := by
        by_cases hx : x.1 = s₀
        · exact congrArg Prod.fst hx
        · exact (hS.1 x.2 hs₀ hx).1
      have h1y : y.1.1 = s₀.1 := by
        by_cases hy : y.1 = s₀
        · exact congrArg Prod.fst hy
        · exact (hS.1 y.2 hs₀ hy).1
      exact hne (Subtype.ext (Prod.ext (h1x.trans h1y.symm) h))
    have hle := Fintype.card_le_of_injective _ hinj
    simpa [hS.2] using hle

private lemma isAcyclic_optionStarGraph (k : ℕ) : (optionStarGraph k).IsAcyclic := by
  rw [isAcyclic_iff_forall_adj_isBridge]
  have hbridge : ∀ i : Fin k, (optionStarGraph k).IsBridge s(none, some i) := fun i ↦ by
    rw [isBridge_iff, reachable_comm]
    rintro ⟨w⟩
    cases w with
    | cons hadj _ =>
      obtain ⟨hopt, hne⟩ := deleteEdges_adj.mp hadj
      rcases (optionStarGraph_adj k (some i) _).mp hopt with ⟨h1, _⟩ | ⟨_, rfl⟩
      · cases h1
      · exact hne Sym2.eq_swap
  intro u v huv
  rcases u with _ | i <;> rcases v with _ | j
  · exact absurd huv ((optionStarGraph k).loopless.irrefl none)
  · exact hbridge j
  · rw [Sym2.eq_swap]; exact hbridge i
  · exact absurd huv (not_optionStarGraph_adj_some_some k i j)

private lemma exists_adj_of_isTree_two_le {n : ℕ} (hn : 2 ≤ n) {T : SimpleGraph (Fin n)}
    (hT : T.IsTree) : ∃ u v : Fin n, T.Adj u v := by
  obtain ⟨w⟩ := hT.connected ⟨0, by omega⟩ ⟨1, by omega⟩
  cases w with
  | cons hadj _ => exact ⟨_, _, hadj⟩

end AuxHelpers

/-! ### 4. Proof of `\label{multimulti}` -/

section Multimulti

private lemma maxMonochromaticCliqueNum_bicolouredLabeling_le {V : Type*} [Finite V]
    {G : SimpleGraph V} {t : ℕ} {i j : Fin t} (hij : i ≠ j) (hGcl : G.CliqueFree 3) :
    ((bicolouredLabeling G i j).maxMonochromaticCliqueNum : ℝ) ≤ max 2 (G.indepNum : ℝ) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hGω : G.cliqueNum ≤ 2 := by
    by_contra hgt; push Not at hgt
    obtain ⟨S, hS⟩ := G.exists_isNClique_cliqueNum
    obtain ⟨K, hKS, hKcard⟩ := Finset.exists_subset_card_eq (show 3 ≤ S.card by rw [hS.2]; omega)
    exact hGcl K ⟨hS.1.subset hKS, hKcard⟩
  have hmax : (bicolouredLabeling G i j).maxMonochromaticCliqueNum ≤ max 2 G.indepNum := by
    rw [EdgeLabeling.maxMonochromaticCliqueNum_le_iff]
    intro a
    by_cases hai : a = i
    · subst hai; rw [labelGraph_bicolouredLabeling G hij]; exact hGω.trans (le_max_left 2 _)
    · by_cases haj : a = j
      · subst haj
        have hEq : (bicolouredLabeling G i a).labelGraph a = Gᶜ := by
          ext u v
          rw [TopEdgeLabeling.labelGraph_adj, compl_adj]
          constructor
          · rintro ⟨huv, hc⟩
            rw [get_bicolouredLabeling] at hc
            split_ifs at hc with hadj
            · exact absurd hc hij
            · exact ⟨huv, hadj⟩
          · rintro ⟨huv, hnadj⟩
            refine ⟨huv, ?_⟩
            rw [get_bicolouredLabeling]
            simp [hnadj]
        rw [hEq, cliqueNum_compl]; exact le_max_right 2 _
      · have hbot : (bicolouredLabeling G i j).labelGraph a = ⊥ := by
          rw [eq_bot_iff_forall_not_adj]
          intro u v hadj
          rw [TopEdgeLabeling.labelGraph_adj] at hadj
          rcases hadj with ⟨_, hc⟩
          rw [get_bicolouredLabeling] at hc
          split_ifs at hc with hG
          · exact hai hc.symm
          · exact haj hc.symm
        rw [hbot]
        rcases isEmpty_or_nonempty V with _ | _
        · rw [cliqueNum_of_isEmpty]; exact Nat.zero_le _
        · rw [cliqueNum_bot]; exact le_trans (by omega) (le_max_left 2 _)
  have hleR : ((bicolouredLabeling G i j).maxMonochromaticCliqueNum : ℝ) ≤
      ((max 2 G.indepNum : ℕ) : ℝ) := by exact_mod_cast hmax
  simpa only [Nat.cast_max, Nat.cast_ofNat] using hleR

/-- Forward direction `(1) → (2)` of `\label{multimulti}`: if every `colH`-free `t`-edge-coloured
complete graph contains a monochromatic clique of size `|V|^{1 - o(1)}`, then for every `i ≠ j`,
the family contains an `(i, j)`-bicoloured forest and an `(i, j)`-bicoloured complete multipartite
graph. -/
theorem nearLinearMonochromaticCliqueProp_forward.{u, v} {t m : ℕ} {W : Fin m → Type u}
    (colH : ∀ k, (⊤ : SimpleGraph (W k)).EdgeLabeling (Fin t))
    (hNL : NearLinearMonochromaticCliqueProp.{u, v} t colH) :
    HasBicolouredForestAndMultipartite t colH := by
  classical
  have hNL0 := (nearLinearMonochromaticCliqueProp_iff_fin.{u, v} colH).mp hNL
  intro i j hij
  constructor
  · by_contra hno; push Not at hno
    let J : Type := {k : Fin m // IsBicolouredLabeling (colH k) i j}
    have hnoJ : ∀ k : J, ¬ ((colH k.1).labelGraph i).IsAcyclic := fun k ↦ hno k.1 k.2
    obtain ⟨ε, hε, hex⟩ :=
      exists_forall_isInducedSubgraphFree_and_cliqueFree_and_indepNum_le_rpow
        (fun k : J ↦ (colH k.1).labelGraph i) hnoJ (k := 2) le_rfl
    let ε' : ℝ := min (ε / 2) (1 / 2)
    have hε' : 0 < ε' := lt_min (by linarith) (by norm_num)
    obtain ⟨N₀, hN₀⟩ := hNL0 ε' hε'
    obtain ⟨n, G, hn, hfreeJ, hcf, hind_le⟩ := hex (max N₀ 9)
    have hn9 : 9 ≤ n := (le_max_right N₀ 9).trans hn
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    let c : (⊤ : SimpleGraph (Fin n)).EdgeLabeling (Fin t) := bicolouredLabeling G i j
    have hc_free : ∀ k : Fin m, IsColouredIndFree c (colH k) := fun k ↦
      (isColouredIndFree_iff _ _).mpr fun hk ↦ by
        have hbi : IsBicolouredLabeling (colH k) i j :=
          HasColouredIndCopy.isBicolouredLabeling_of_bicoloured hk
        have hbc := (hasColouredIndCopy_iff_hasBicolouredIndCopy_of_isBicolouredLabeling hbi).mp hk
        exact hfreeJ ⟨k, hbi⟩ (HasColouredIndCopy.isIndContained_of_bicoloured hij hbc)
    have hlb := hN₀ c (by simpa using (le_max_left N₀ 9).trans hn) hc_free
    rw [Fintype.card_fin] at hlb
    have hub := maxMonochromaticCliqueNum_bicolouredLabeling_le hij hcf
    have h2_lt : (2 : ℝ) < (n : ℝ) ^ (1 - ε') := by
      have h9 : (2 : ℝ) < (9 : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]
        norm_num
      have hle1 : (9 : ℝ) ^ ((1 : ℝ) / 2) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hn9) (by norm_num)
      have hle2 : (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (n : ℝ) ^ (1 - ε') :=
        Real.rpow_le_rpow_of_exponent_le hn1.le (by linarith [min_le_right (ε / 2) (1 / 2 : ℝ)])
      linarith
    have hind_lt : (G.indepNum : ℝ) < (n : ℝ) ^ (1 - ε') :=
      hind_le.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hn1
        (by linarith [min_le_left (ε / 2) (1 / 2 : ℝ)]))
    linarith [max_lt h2_lt hind_lt]
  · by_contra hno; push Not at hno
    obtain ⟨N₀, hN₀⟩ := hNL0 (1 / 4) (by norm_num)
    let r : ℕ := max N₀ 2
    have hr2 : 2 ≤ r := le_max_right N₀ 2
    let G : SimpleGraph (Fin r × Fin r) := (disjCliques r r)ᶜ
    let c : (⊤ : SimpleGraph (Fin r × Fin r)).EdgeLabeling (Fin t) := bicolouredLabeling G i j
    have hc_free : ∀ k : Fin m, IsColouredIndFree c (colH k) := fun k ↦
      (isColouredIndFree_iff _ _).mpr fun hk ↦ by
        have hbi : IsBicolouredLabeling (colH k) i j :=
          HasColouredIndCopy.isBicolouredLabeling_of_bicoloured hk
        have hbc := (hasColouredIndCopy_iff_hasBicolouredIndCopy_of_isBicolouredLabeling hbi).mp hk
        obtain ⟨f⟩ := HasColouredIndCopy.isIndContained_of_bicoloured hij hbc
        exact hno k hbi (isCompleteMultipartite_of_embedding_compl_disjCliques f)
    have hcard : N₀ ≤ Fintype.card (Fin r × Fin r) := by
      rw [Fintype.card_prod, Fintype.card_fin]
      exact (le_max_left N₀ 2).trans (Nat.le_mul_self r)
    have hlb := hN₀ c hcard hc_free
    rw [Fintype.card_prod, Fintype.card_fin] at hlb
    have hmax_le : c.maxMonochromaticCliqueNum ≤ r := by
      rw [EdgeLabeling.maxMonochromaticCliqueNum_le_iff]
      intro a
      by_cases hai : a = i
      · subst hai; rw [labelGraph_bicolouredLabeling G hij]; exact cliqueNum_compl_disjCliques_le r
      · by_cases haj : a = j
        · subst haj
          have hEq : c.labelGraph a = disjCliques r r := by
            ext u v
            rw [TopEdgeLabeling.labelGraph_adj]
            constructor
            · rintro ⟨huv, hc⟩
              dsimp only [c] at hc
              rw [get_bicolouredLabeling] at hc
              split_ifs at hc with hadj
              · exact absurd hc hij
              · rw [compl_adj] at hadj; exact not_not.mp (not_and.mp hadj huv)
            · intro hadj
              refine ⟨(disjCliques r r).ne_of_adj hadj, ?_⟩
              dsimp only [c]
              rw [get_bicolouredLabeling]
              have hnadj : ¬ G.Adj u v := fun h ↦ ((compl_adj _ _ _).mp h).2 hadj
              simp [hnadj]
          rw [hEq]; exact cliqueNum_disjCliques_le r
        · have hbot : c.labelGraph a = ⊥ := by
            rw [eq_bot_iff_forall_not_adj]
            intro u v hadj
            rw [TopEdgeLabeling.labelGraph_adj] at hadj
            rcases hadj with ⟨_, hc⟩
            dsimp only [c] at hc
            rw [get_bicolouredLabeling] at hc
            split_ifs at hc with hG
            · exact hai hc.symm
            · exact haj hc.symm
          have : Nonempty (Fin r × Fin r) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
          rw [hbot, cliqueNum_bot]; omega
    have hmax_r : (c.maxMonochromaticCliqueNum : ℝ) ≤ (r : ℝ) := by exact_mod_cast hmax_le
    have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    have hr1 : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 1 < r)
    have hpow : ((r * r : ℕ) : ℝ) ^ (1 - (1 / 4 : ℝ)) = (r : ℝ) ^ (3 / 2 : ℝ) := by
      push_cast; rw [← sq, ← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le]; congr 1; norm_num
    have hlt : (r : ℝ) ^ (1 : ℝ) < (r : ℝ) ^ (3 / 2 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt hr1 (by norm_num)
    rw [Real.rpow_one] at hlt
    linarith [hlb.trans hmax_r]

/-- Helper extracting a multicolour `p`-split witness `(p, B)` and a single finite tree `T`
(on `≥ 2` vertices) containing every `(i, j)`-bicoloured forest in `colH`, such that every
`colH`-free `t`-edge-coloured complete graph avoids monochromatic induced copies of `T` on each
part `P r` in `(c.toComplLabelGraph r).induce (P r)`. -/
private lemma exists_split_and_common_tree.{u, v} {t m : ℕ} {W : Fin m → Type u}
    [∀ k, Finite (W k)] (colH : ∀ k, (⊤ : SimpleGraph (W k)).EdgeLabeling (Fin t))
    (hBFM : HasBicolouredForestAndMultipartite t colH) :
    ∃ (p B nT : ℕ) (T : SimpleGraph (Fin nT)), 1 ≤ p ∧ 2 ≤ nT ∧ T.IsTree ∧
      ∀ {V : Type v} [Finite V] (c : (⊤ : SimpleGraph V).EdgeLabeling (Fin t)),
        (∀ k : Fin m, IsColouredIndFree c (colH k)) →
        ∃ (V₀ : Set V) (P : Fin t → Set V),
          V₀ ∪ (⋃ r : Fin t, P r) = Set.univ ∧ Nat.card V₀ ≤ B ∧
          (∀ r : Fin t, ((c.labelGraph r)ᶜ.induce (P r)).CliqueFree p) ∧
          (∀ r : Fin t,
            ((c.toComplLabelGraph r).induce (P r)).IsMonochromaticIndFree T) := by
  classical
  let a : ℕ := max 1 (Finset.univ.sup fun k : Fin m ↦ Nat.card (W k))
  have ha : 1 ≤ a := le_max_left 1 _
  obtain ⟨p, B, hp1, hsplit⟩ :=
    exists_multicolour_split_of_bicoloured_disjCliques_free.{0, v} (κ := Fin t) ha
  let ι : Type := {q : Fin t × Fin t // q.1 ≠ q.2}
  let kForest : ι → Fin m := fun q ↦ (hBFM q.1.1 q.1.2 q.2).1.choose
  have hkForest_bi : ∀ q : ι, IsBicolouredLabeling (colH (kForest q)) q.1.1 q.1.2 :=
    fun q ↦ (hBFM q.1.1 q.1.2 q.2).1.choose_spec.1
  have hkForest_ac : ∀ q : ι, ((colH (kForest q)).labelGraph q.1.1).IsAcyclic :=
    fun q ↦ (hBFM q.1.1 q.1.2 q.2).1.choose_spec.2
  obtain ⟨nT, T, hnT, hT, hHT⟩ :=
    exists_isTree_forall_isIndContained_of_isAcyclic
      (fun q : ι ↦ (colH (kForest q)).labelGraph q.1.1) hkForest_ac
  refine ⟨p, B, nT, T, hp1, hnT, hT, fun {V} _ c hfree ↦ ?_⟩
  have hdisj_free : ∀ i j : Fin t, i ≠ j → c.IsBicolouredIndFree (disjCliques a a) i j := by
    intro i j hij
    obtain ⟨k₂, hbi, hcmp⟩ := (hBFM j i hij.symm).2
    have hfree_k₂ : c.IsBicolouredIndFree ((colH k₂).labelGraph j) j i := by
      rw [EdgeLabeling.isBicolouredIndFree_def,
        ← hasColouredIndCopy_iff_hasBicolouredIndCopy_of_isBicolouredLabeling hbi]
      exact (isColouredIndFree_iff _ _).mp (hfree k₂)
    have hfree_card := hfree_k₂.disjCliques_of_isCompleteMultipartite hcmp
    have hle_k₂ : Nat.card (W k₂) ≤ a :=
      (Finset.le_sup (f := fun k : Fin m ↦ Nat.card (W k)) (Finset.mem_univ k₂)).trans
        (le_max_right 1 _)
    exact hfree_card.mono_right (disjCliquesEmbeddingOfLe hle_k₂ hle_k₂).isIndContained
  obtain ⟨V₀, P, hU, hV₀, hPcf⟩ := hsplit c hdisj_free
  refine ⟨V₀, P, hU, hV₀, hPcf, fun r a_col ha_copy ↦ ?_⟩
  obtain ⟨u₀, v₀, hadj₀⟩ := exists_adj_of_isTree_two_le hnT hT
  have ha_ne_r : a_col ≠ r := by
    obtain ⟨f, hf⟩ := ha_copy
    have hadj_ind : ((c.labelGraph r)ᶜ.induce (P r)).Adj (f u₀) (f v₀) :=
      f.map_adj_iff.mpr hadj₀
    have hget := hf hadj₀
    rw [EdgeLabeling.get_induce] at hget
    have hadj_compl : (c.labelGraph r)ᶜ.Adj (f u₀).1 (f v₀).1 := hadj_ind
    have hget' : c.get (f u₀).1 (f v₀).1 hadj_compl.1 = a_col :=
      (EdgeLabeling.get_toComplLabelGraph c r (f u₀).1 (f v₀).1 hadj_compl).symm.trans hget
    rw [compl_adj, TopEdgeLabeling.labelGraph_adj] at hadj_compl
    intro heq
    exact hadj_compl.2 ⟨hadj_compl.1, hget'.trans heq⟩
  let q : ι := ⟨(a_col, r), ha_ne_r⟩
  have hcopy_compl : (c.toComplLabelGraph r).HasMonochromaticIndCopy
      ((colH (kForest q)).labelGraph a_col) a_col :=
    ha_copy.of_induce.mono_left (hHT q)
  have hcopy_bi : c.HasBicolouredIndCopy ((colH (kForest q)).labelGraph a_col) a_col r :=
    (EdgeLabeling.hasBicolouredIndCopy_iff_hasMonochromaticIndCopy_toComplLabelGraph c _
      ha_ne_r).mpr hcopy_compl
  exact (isColouredIndFree_iff _ _).mp (hfree (kForest q))
    ((hasColouredIndCopy_iff_hasBicolouredIndCopy_of_isBicolouredLabeling (hkForest_bi q)).mpr
      hcopy_bi)

/-- Backward direction `(2) → (1)` of `\label{multimulti}`: if for every two distinct colours
`i ≠ j`, `colH` contains an `(i, j)`-bicoloured forest and complete multipartite graph, then
every `colH`-free `Fin t`-edge-coloured complete graph has a monochromatic clique of size
`|V(G)|^{1 - o(1)}`. -/
theorem nearLinearMonochromaticCliqueProp_backward.{u, v} {t m : ℕ} (ht : 1 ≤ t)
    {W : Fin m → Type u} [∀ k, Finite (W k)]
    (colH : ∀ k, (⊤ : SimpleGraph (W k)).EdgeLabeling (Fin t))
    (hBFM : HasBicolouredForestAndMultipartite t colH) :
    NearLinearMonochromaticCliqueProp.{u, v} t colH := by
  classical
  obtain ⟨p, B, _, T, hp1, _, hT, hsplit⟩ := exists_split_and_common_tree.{u, v} colH hBFM
  intro ε hε
  by_cases hε1 : 1 ≤ ε
  · refine ⟨1, fun {V} _ c hV _ ↦ ?_⟩
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hV1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 1 ≤ Fintype.card V)
    have hrpow_le : (Fintype.card V : ℝ) ^ (1 - ε) ≤ 1 :=
      (Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)).trans_eq (Real.rpow_zero _)
    have h1_le_max : 1 ≤ c.maxMonochromaticCliqueNum := by
      have hcl : (c.labelGraph ⟨0, ht⟩).IsClique (({v₀} : Finset V) : Set V) := by simp
      have h1 : 1 ≤ (c.labelGraph ⟨0, ht⟩).cliqueNum := by simpa using hcl.card_le_cliqueNum
      exact h1.trans (c.cliqueNum_labelGraph_le_maxMonochromaticCliqueNum ⟨0, ht⟩)
    exact hrpow_le.trans (by exact_mod_cast h1_le_max)
  · push Not at hε1
    let k' : ℕ := max (p - 1) 1
    have hk'1 : 1 ≤ k' := le_max_right _ 1
    have hp_le_k' : p ≤ k' + 1 := by omega
    obtain ⟨N_sub, hN_sub⟩ := multicolour_indepNum_ge_one_sub_eps.{0, v} hT.isAcyclic hk'1 ht
      (ε := ε / 2) (by linarith)
    let N_pow : ℕ := Nat.ceil ((2 * (t : ℝ)) ^ (2 / ε))
    let N₀ : ℕ := max 1 (max (2 * B) (max (2 * t * N_sub) N_pow))
    refine ⟨N₀, fun {V} _ c hV hfree ↦ ?_⟩
    obtain ⟨V₀, P, hU, hV₀, hPcf, hPfree⟩ := hsplit c hfree
    let : Fintype V₀ := Fintype.ofFinite V₀
    let : ∀ r : Fin t, Fintype (P r) := fun r ↦ Fintype.ofFinite (P r)
    have hcard_sum : Fintype.card V ≤ Fintype.card V₀ + ∑ r : Fin t, Fintype.card (P r) := by
      let f0 : V₀ ↪ V := Function.Embedding.subtype _
      let fr : ∀ r : Fin t, P r ↪ V := fun r ↦ Function.Embedding.subtype _
      have hsub : (Finset.univ : Finset V) ⊆
          (Finset.univ : Finset V₀).map f0 ∪
            (Finset.univ : Finset (Fin t)).biUnion
              (fun r ↦ (Finset.univ : Finset (P r)).map (fr r)) := by
        intro v _
        rcases (hU.symm ▸ Set.mem_univ v : v ∈ V₀ ∪ ⋃ r : Fin t, P r) with hv0 | hvr
        · exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨⟨v, hv0⟩, Finset.mem_univ _, rfl⟩)
        · obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hvr
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r,
            Finset.mem_map.mpr ⟨⟨v, hr⟩, Finset.mem_univ _, rfl⟩⟩)
      calc Fintype.card V
          = (Finset.univ : Finset V).card := rfl
        _ ≤ ((Finset.univ : Finset V₀).map f0 ∪
            (Finset.univ : Finset (Fin t)).biUnion
              (fun r ↦ (Finset.univ : Finset (P r)).map (fr r))).card := Finset.card_le_card hsub
        _ ≤ ((Finset.univ : Finset V₀).map f0).card +
            ((Finset.univ : Finset (Fin t)).biUnion
              (fun r ↦ (Finset.univ : Finset (P r)).map (fr r))).card := Finset.card_union_le _ _
        _ ≤ Fintype.card V₀ + ∑ r : Fin t, Fintype.card (P r) := by
            refine Nat.add_le_add (by simp) (Finset.card_biUnion_le.trans ?_)
            exact Finset.sum_le_sum fun r _ ↦ by simp
    have hV₀_le : Fintype.card V₀ ≤ B := by rwa [← Nat.card_eq_fintype_card]
    have h2B_le : 2 * B ≤ Fintype.card V := (le_max_left _ _).trans ((le_max_right 1 _).trans hV)
    have h2tN_le : 2 * t * N_sub ≤ Fintype.card V :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right 1 _).trans hV))
    have hNpow_le : N_pow ≤ Fintype.card V :=
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right 1 _).trans hV))
    have hsum_ge : (Fintype.card V : ℝ) / 2 ≤ ∑ r : Fin t, (Fintype.card (P r) : ℝ) := by
      have h1 : (Fintype.card V : ℝ) ≤ (B : ℝ) + ∑ r : Fin t, (Fintype.card (P r) : ℝ) := by
        have h1nat : Fintype.card V ≤ B + ∑ r : Fin t, Fintype.card (P r) :=
          hcard_sum.trans (Nat.add_le_add_right hV₀_le _)
        exact_mod_cast h1nat
      have h2B_r : 2 * (B : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast h2B_le
      linarith
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
    have hex_r : ∃ r : Fin t, (Fintype.card V : ℝ) / (2 * (t : ℝ)) ≤ (Fintype.card (P r) : ℝ) := by
      by_contra hno; push Not at hno
      have hlt : ∑ r : Fin t, (Fintype.card (P r) : ℝ) <
          ∑ _r : Fin t, (Fintype.card V : ℝ) / (2 * (t : ℝ)) :=
        Finset.sum_lt_sum_of_nonempty ⟨⟨0, ht⟩, Finset.mem_univ _⟩ fun r _ ↦ hno r
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
      have heq : (t : ℝ) * ((Fintype.card V : ℝ) / (2 * (t : ℝ))) = (Fintype.card V : ℝ) / 2 := by
        field_simp [ht_pos.ne']
      linarith
    obtain ⟨r, hr_size⟩ := hex_r
    have hr_Nsub : N_sub ≤ Fintype.card (P r) := by
      have h1 : (N_sub : ℝ) ≤ (Fintype.card V : ℝ) / (2 * (t : ℝ)) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (t : ℝ))]
        have h2 : 2 * (t : ℝ) * (N_sub : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast h2tN_le
        linarith
      exact_mod_cast h1.trans hr_size
    have hind_r := hN_sub ((c.labelGraph r)ᶜ.induce (P r)) ((c.toComplLabelGraph r).induce (P r))
      hr_Nsub ((hPcf r).mono hp_le_k') (hPfree r)
    have hind_le_max :
        (((c.labelGraph r)ᶜ.induce (P r)).indepNum : ℝ) ≤ (c.maxMonochromaticCliqueNum : ℝ) := by
      have h1 : ((c.labelGraph r)ᶜ.induce (P r)).indepNum ≤ ((c.labelGraph r)ᶜ).indepNum :=
        Embedding.indepNum_le (Embedding.induce (P r))
      rw [indepNum_compl] at h1
      exact_mod_cast h1.trans (c.cliqueNum_labelGraph_le_maxMonochromaticCliqueNum r)
    have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one ((le_max_left 1 _).trans hV))
    have hpow_mono : ((Fintype.card V : ℝ) / (2 * (t : ℝ))) ^ (1 - ε / 2) ≤
        (Fintype.card (P r) : ℝ) ^ (1 - ε / 2) :=
      Real.rpow_le_rpow (by positivity) hr_size (by linarith)
    have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have h2t_ge1 : (1 : ℝ) ≤ 2 * (t : ℝ) := by linarith
    have h2t_le_pow : 2 * (t : ℝ) ≤ (Fintype.card V : ℝ) ^ (ε / 2) := by
      have h1 : (2 * (t : ℝ)) ^ (2 / ε) ≤ (Fintype.card V : ℝ) :=
        (Nat.le_ceil _).trans (by
          exact_mod_cast (show ⌈(2 * (t : ℝ)) ^ (2 / ε)⌉₊ ≤ Fintype.card V from hNpow_le))
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : 0 ≤ ε / 2)
      rwa [← Real.rpow_mul (by positivity),
        show (2 / ε) * (ε / 2) = 1 by field_simp [hε.ne'], Real.rpow_one] at h2
    have h2t_rpow_le : (2 * (t : ℝ)) ^ (1 - ε / 2) ≤ 2 * (t : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le h2t_ge1 (by linarith)).trans_eq (Real.rpow_one _)
    have hdiv_ge : (Fintype.card V : ℝ) ^ (1 - ε) ≤
        ((Fintype.card V : ℝ) / (2 * (t : ℝ))) ^ (1 - ε / 2) := by
      rw [Real.div_rpow hV_pos.le (by positivity),
        le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) _)]
      calc (Fintype.card V : ℝ) ^ (1 - ε) * (2 * (t : ℝ)) ^ (1 - ε / 2)
          ≤ (Fintype.card V : ℝ) ^ (1 - ε) * (2 * (t : ℝ)) :=
            mul_le_mul_of_nonneg_left h2t_rpow_le (Real.rpow_nonneg hV_pos.le _)
        _ ≤ (Fintype.card V : ℝ) ^ (1 - ε) * (Fintype.card V : ℝ) ^ (ε / 2) :=
            mul_le_mul_of_nonneg_left h2t_le_pow (Real.rpow_nonneg hV_pos.le _)
        _ = (Fintype.card V : ℝ) ^ (1 - ε / 2) := by
            rw [← Real.rpow_add hV_pos]; congr 1; ring
    exact hdiv_ge.trans (hpow_mono.trans (hind_r.trans hind_le_max))

/-- **Multicolour near-linear monochromatic cliques.**
For `t ≥ 1` and any finite family `(W k, colH k)` of finite `Fin t`-edge-coloured complete graphs,
every `colH`-free `Fin t`-edge-coloured complete graph has a monochromatic clique of size
`|V(G)|^{1 - o(1)}` if and only if for every two distinct colours `i ≠ j`, the family contains an
`(i, j)`-bicoloured forest and an `(i, j)`-bicoloured complete multipartite graph. -/
theorem multimulti_iff.{u, v} {t m : ℕ} (ht : 1 ≤ t) {W : Fin m → Type u} [∀ k, Finite (W k)]
    (colH : ∀ k, (⊤ : SimpleGraph (W k)).EdgeLabeling (Fin t)) :
    NearLinearMonochromaticCliqueProp.{u, v} t colH ↔
      HasBicolouredForestAndMultipartite t colH :=
  ⟨nearLinearMonochromaticCliqueProp_forward colH,
    nearLinearMonochromaticCliqueProp_backward ht colH⟩

end Multimulti

/-! ### 5. Proof of `\label{ChudSey}` and Equivalence with `\label{GSmulticolour}` -/

section ChudSeySection

/-- **Unconditional `(1) → (2)` direction of `\label{ChudSey}`.** If there exists `c > 0` such that
every `colH`-free `Fin t`-edge-coloured complete graph is covered by `c` monochromatic cliques, then
for every `i ≠ j`, the family contains an `(i, j)`-bicoloured forest and complete multipartite
graph. -/
theorem chudSey_forward.{u, v} {t m : ℕ} {W : Fin m → Type u}
    (colH : ∀ k, (⊤ : SimpleGraph (W k)).EdgeLabeling (Fin t))
    (hCC : CliqueCoverBoundedProp.{u, v} t colH) :
    HasBicolouredForestAndMultipartite t colH := by
  refine nearLinearMonochromaticCliqueProp_forward.{u, 0} colH ?_
  obtain ⟨c, hc_pos, hcov⟩ := (cliqueCoverBoundedProp_iff_zero.{u, v} colH).mp hCC
  intro ε hε
  let N₀ : ℕ := max 1 (Nat.ceil ((c : ℝ) ^ (1 / ε)))
  refine ⟨N₀, fun {V} _ c_lab hV hfree ↦ ?_⟩
  have hcov_c : c_lab.HasMonochromaticCliqueCoverLE c := hcov c_lab hfree
  have hcard_le : Fintype.card V ≤ c * c_lab.maxMonochromaticCliqueNum := by
    simpa [Nat.card_eq_fintype_card] using hcov_c.natCard_le_mul_maxMonochromaticCliqueNum
  have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one ((le_max_left 1 _).trans hV))
  have hc_le : (c : ℝ) ≤ (Fintype.card V : ℝ) ^ ε := by
    have h1 : (c : ℝ) ^ (1 / ε) ≤ (Fintype.card V : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 _).trans hV)
    have h2 := Real.rpow_le_rpow (by positivity) h1 hε.le
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hε.ne', Real.rpow_one] at h2
  have hc_pos_r : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc_pos
  have hcard_le_r : (Fintype.card V : ℝ) ≤ (c : ℝ) * (c_lab.maxMonochromaticCliqueNum : ℝ) := by
    exact_mod_cast hcard_le
  have hmul_le : (Fintype.card V : ℝ) ^ (1 - ε) * (c : ℝ) ≤
      (c : ℝ) * (c_lab.maxMonochromaticCliqueNum : ℝ) := calc
    (Fintype.card V : ℝ) ^ (1 - ε) * (c : ℝ)
        ≤ (Fintype.card V : ℝ) ^ (1 - ε) * (Fintype.card V : ℝ) ^ ε :=
          mul_le_mul_of_nonneg_left hc_le (Real.rpow_nonneg hV_pos.le _)
    _ = (Fintype.card V : ℝ) := by rw [← Real.rpow_add hV_pos, sub_add_cancel, Real.rpow_one]
    _ ≤ (c : ℝ) * (c_lab.maxMonochromaticCliqueNum : ℝ) := hcard_le_r
  nlinarith

/-- **Conditional `(2) → (1)` direction of `\label{ChudSey}` assuming
`GyarfasSumnerMulticolourConjectureAt (t - 1)`.** -/
theorem chudSey_backward_of_gyarfasSumnerMulticolourAt.{u, v} {t m : ℕ} (ht : 1 ≤ t)
    (hM : GyarfasSumnerMulticolourConjectureAt (t - 1)) {W : Fin m → Type u} [∀ k, Finite (W k)]
    (colH : ∀ k, (⊤ : SimpleGraph (W k)).EdgeLabeling (Fin t))
    (hBFM : HasBicolouredForestAndMultipartite t colH) :
    CliqueCoverBoundedProp.{u, v} t colH := by
  by_cases ht1 : t = 1
  · subst ht1
    refine ⟨1, Nat.zero_lt_one, fun {V} _ Gcol _ ↦ ?_⟩
    refine ⟨fun _ ↦ Set.univ, fun _ ↦ (0 : Fin 1), by simp [Set.iUnion_const], fun _ ↦ ?_⟩
    rw [EdgeLabeling.isMonochromaticClique_iff]
    intro u _ v _ huv
    exact Fin.eq_zero _
  · have ht2 : 2 ≤ t := by omega
    obtain ⟨p, B, _, T, hp1, _, hT, hsplit⟩ := exists_split_and_common_tree.{u, v} colH hBFM
    obtain ⟨c₁, hc₁, hchrom⟩ :=
      hM.exists_chromaticNumber_le_of_card_le.{0, v, 0} hT.isAcyclic (p - 1)
    refine ⟨B + t * c₁, Nat.add_pos_right B (Nat.mul_pos (by omega) hc₁), fun {V} _ Gcol hfree ↦ ?_⟩
    obtain ⟨V₀, P, hU, hV₀, hPcf, hPfree⟩ := hsplit Gcol hfree
    have : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
    have hcov := hasMonochromaticCliqueCoverLE_of_multicolour_split hU hV₀ (k := c₁)
      fun r ↦ by
        let κ : Type := {j : Fin t // j ≠ r}
        have hcard_κ : Nat.card κ ≤ t - 1 := by
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
          have hEq : (Finset.univ.filter fun j : Fin t ↦ j ≠ r) = Finset.univ.erase r := by
            ext j; simp
          rw [hEq, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]
        let col_r : ((Gcol.labelGraph r)ᶜ.induce (P r)).EdgeLabeling κ :=
          EdgeLabeling.mk
            (fun x y h ↦ ⟨((Gcol.toComplLabelGraph r).induce (P r)).get x y h, fun heq ↦ by
              have hadj : (Gcol.labelGraph r)ᶜ.Adj x.1 y.1 := h
              rw [compl_adj, TopEdgeLabeling.labelGraph_adj] at hadj
              exact hadj.2 ⟨hadj.1, heq⟩⟩)
            (fun x y h ↦ Subtype.ext
              (EdgeLabeling.get_comm (C := (Gcol.toComplLabelGraph r).induce (P r)) y x h).symm)
        have hcomp : col_r.compRight Subtype.val = (Gcol.toComplLabelGraph r).induce (P r) :=
          EdgeLabeling.ext_get fun _ _ _ ↦ rfl
        have hfree_r : col_r.IsMonochromaticIndFree T :=
          EdgeLabeling.IsMonochromaticIndFree.of_compRight (hcomp ▸ hPfree r)
        have hcf' : ((Gcol.labelGraph r)ᶜ.induce (P r)).CliqueFree ((p - 1) + 1) := by
          rw [Nat.sub_add_cancel hp1]; exact hPcf r
        exact chromaticNumber_le_iff_colorable.mp
          (hchrom (P r) ((Gcol.labelGraph r)ᶜ.induce (P r)) hcard_κ col_r hcf' hfree_r)
    simpa [Nat.card_eq_fintype_card] using hcov

/-- **Full equivalence of `\label{ChudSey}` for `t` colours assuming
`GyarfasSumnerMulticolourConjectureAt (t - 1)`.** -/
theorem chudSey_of_gyarfasSumnerMulticolourAt.{u, v} {t m : ℕ} (ht : 1 ≤ t)
    (hM : GyarfasSumnerMulticolourConjectureAt (t - 1)) {W : Fin m → Type u} [∀ k, Finite (W k)]
    (colH : ∀ k, (⊤ : SimpleGraph (W k)).EdgeLabeling (Fin t)) :
    CliqueCoverBoundedProp.{u, v} t colH ↔ HasBicolouredForestAndMultipartite t colH :=
  ⟨chudSey_forward colH, chudSey_backward_of_gyarfasSumnerMulticolourAt ht hM colH⟩

/-- **Chudnovsky–Seymour equivalence for `t ≤ 2` under `\label{GSconj}`.**
For `t = 1` (unconditionally) and `t = 2` (Chudnovsky–Seymour 2014), the `1`-colour
Gyárfás–Sumner conjecture implies the full equivalence of `\label{ChudSey}`. -/
theorem chudSey_of_gyarfasSumner_le_two.{u, v} {t m : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ 2)
    (hGS : GyarfasSumnerConjecture) {W : Fin m → Type u} [∀ k, Finite (W k)]
    (colH : ∀ k, (⊤ : SimpleGraph (W k)).EdgeLabeling (Fin t)) :
    CliqueCoverBoundedProp.{u, v} t colH ↔ HasBicolouredForestAndMultipartite t colH := by
  have hM : GyarfasSumnerMulticolourConjectureAt (t - 1) := by
    rcases (by omega : t = 1 ∨ t = 2) with rfl | rfl
    · simpa using gyarfasSumnerMulticolourConjectureAt_zero
    · simpa using gyarfasSumnerMulticolourConjectureAt_one_iff.mpr hGS
  exact chudSey_of_gyarfasSumnerMulticolourAt ht1 hM colH

/-- Assuming the full multicolour Gyárfás–Sumner conjecture, the
equivalence of `\label{ChudSey}` holds for all `t ≥ 1`. -/
theorem chudSey_of_gyarfasSumnerMulticolour.{u, v} {t m : ℕ} (ht : 1 ≤ t)
    (hM : GyarfasSumnerMulticolourConjecture) {W : Fin m → Type u} [∀ k, Finite (W k)]
    (colH : ∀ k, (⊤ : SimpleGraph (W k)).EdgeLabeling (Fin t)) :
    CliqueCoverBoundedProp.{u, v} t colH ↔ HasBicolouredForestAndMultipartite t colH :=
  chudSey_of_gyarfasSumnerMulticolourAt ht (hM.at (t - 1)) colH

private structure BicolouredPiece (t : ℕ) where
  V : Type
  fin : Finite V
  col : (⊤ : SimpleGraph V).EdgeLabeling (Fin t)

/-- **Reverse implication for `\label{ChudSey}`:** for every `t ≥ 1`, `ChudSeyAt t` implies the
`(t - 1)`-colour Gyárfás–Sumner conjecture `GyarfasSumnerMulticolourConjectureAt (t - 1)`. -/
theorem chudSeyAt_implies_gyarfasSumnerMulticolourConjectureAt {t : ℕ} (ht : 1 ≤ t)
    (hCS : ChudSeyAt t) : GyarfasSumnerMulticolourConjectureAt (t - 1) := by
  cases t with
  | zero => omega
  | succ s =>
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · exact gyarfasSumnerMulticolourConjectureAt_zero
    · intro W _ H hH k hk
      classical
      let c₀ : Fin (s + 1) := ⟨s, Nat.lt_succ_self s⟩
      let ι : Type := {p : Fin (s + 1) × Fin (s + 1) // p.1 ≠ p.2}
      let nι : ℕ := Fintype.card ι
      let eι : ι ≃ Fin nι := Fintype.equivFin ι
      let m : ℕ := nι + nι
      let specAt (idx : Fin m) : BicolouredPiece (s + 1) :=
        if hlt : idx.1 < nι then
          let q : ι := eι.symm ⟨idx.1, hlt⟩
          if q.1.2 = c₀ then ⟨W, ‹Finite W›, bicolouredLabeling H q.1.1 q.1.2⟩
          else ⟨Option (Fin (k + 1)), inferInstance,
            bicolouredLabeling (optionStarGraph (k + 1)) q.1.1 q.1.2⟩
        else
          let q : ι := eι.symm ⟨idx.1 - nι, by
            have := idx.isLt; dsimp only [m] at this; omega⟩
          ⟨Fin (k + 1) × Fin (k + 1), inferInstance,
            bicolouredLabeling (disjCliques (k + 1) (k + 1))ᶜ q.1.1 q.1.2⟩
      let Wfam : Fin m → Type := fun idx ↦ (specAt idx).V
      let : ∀ idx, Finite (Wfam idx) := fun idx ↦ (specAt idx).fin
      let colH : ∀ idx, (⊤ : SimpleGraph (Wfam idx)).EdgeLabeling (Fin (s + 1)) :=
        fun idx ↦ (specAt idx).col
      have hBFM : HasBicolouredForestAndMultipartite (s + 1) colH := by
        intro i j hij
        let q : ι := ⟨(i, j), hij⟩
        let p : Fin nι := eι q
        constructor
        · let idx : Fin m := ⟨p.1, Nat.lt_of_lt_of_le p.isLt (Nat.le_add_right _ _)⟩
          have hlt : idx.1 < nι := p.isLt
          have hq_eq : eι.symm ⟨idx.1, hlt⟩ = q := by
            have : (⟨idx.1, hlt⟩ : Fin nι) = p := Fin.ext rfl
            rw [this]; exact eι.symm_apply_apply q
          let P1 (pc : BicolouredPiece (s + 1)) : Prop :=
            IsBicolouredLabeling pc.col i j ∧ (pc.col.labelGraph i).IsAcyclic
          refine ⟨idx, ?_⟩
          change P1 (specAt idx)
          have hspec_eq : specAt idx =
              if j = c₀ then ⟨W, ‹Finite W›, bicolouredLabeling H i j⟩
              else ⟨Option (Fin (k + 1)), inferInstance,
                bicolouredLabeling (optionStarGraph (k + 1)) i j⟩ := by
            simp only [specAt, hlt, ↓reduceDIte, hq_eq, q]
          rw [hspec_eq]
          by_cases hjc₀ : j = c₀
          · simp only [hjc₀, ↓reduceIte, P1]
            exact ⟨isBicolouredLabeling_bicolouredLabeling H i c₀, by
              rw [labelGraph_bicolouredLabeling H (hjc₀ ▸ hij)]; exact hH⟩
          · simp only [hjc₀, ↓reduceIte, P1]
            exact ⟨isBicolouredLabeling_bicolouredLabeling _ i j, by
              rw [labelGraph_bicolouredLabeling _ hij]; exact isAcyclic_optionStarGraph (k + 1)⟩
        · let idx : Fin m := ⟨nι + p.1, by dsimp only [m]; omega⟩
          have hnlt : ¬ idx.1 < nι := by dsimp only [idx]; omega
          have hq_eq : eι.symm ⟨idx.1 - nι, by
              have := idx.isLt; dsimp only [m] at this; omega⟩ = q := by
            have : (⟨idx.1 - nι, by
                have := idx.isLt; dsimp only [m] at this; omega⟩ : Fin nι) = p :=
              Fin.ext (by dsimp only [idx]; omega)
            rw [this]; exact eι.symm_apply_apply q
          let P2 (pc : BicolouredPiece (s + 1)) : Prop :=
            IsBicolouredLabeling pc.col i j ∧ (pc.col.labelGraph i).IsCompleteMultipartite
          refine ⟨idx, ?_⟩
          change P2 (specAt idx)
          have hspec_eq : specAt idx =
              ⟨Fin (k + 1) × Fin (k + 1), inferInstance,
                bicolouredLabeling (disjCliques (k + 1) (k + 1))ᶜ i j⟩ := by
            simp only [specAt, hnlt, ↓reduceDIte, hq_eq, q]
          rw [hspec_eq]
          exact ⟨isBicolouredLabeling_bicolouredLabeling _ i j, by
            rw [labelGraph_bicolouredLabeling _ hij]
            exact isCompleteMultipartite_compl_disjCliques (k + 1) (k + 1)⟩
      obtain ⟨c_cov, _, hcov⟩ := (hCS m Wfam colH).mpr hBFM
      refine ⟨max 1 (c_cov * k), le_max_left 1 _, fun V _ G col hcf hfree ↦ ?_⟩
      let Gcol : (⊤ : SimpleGraph V).EdgeLabeling (Fin (s + 1)) :=
        EdgeLabeling.mk
          (fun u v _ ↦ if hadj : G.Adj u v then Fin.castSucc (col.get u v hadj) else c₀)
          (fun u v _ ↦ by
            by_cases hadj : G.Adj u v
            · have hadj' : G.Adj v u := hadj.symm
              simp only [hadj, hadj', ↓reduceDIte]
              exact congrArg Fin.castSucc (col.get_comm u v hadj')
            · have hadj' : ¬ G.Adj v u := fun h ↦ hadj h.symm
              simp only [hadj, hadj', ↓reduceDIte])
      have hGcol_get_adj : ∀ {u v : V} (hadj : G.Adj u v),
          Gcol.get u v (G.ne_of_adj hadj) = Fin.castSucc (col.get u v hadj) := fun hadj ↦ by
        simp only [Gcol, EdgeLabeling.get_mk, hadj, ↓reduceDIte]
      have hGcol_get_nadj : ∀ {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v),
          Gcol.get u v hne = c₀ := fun hne hnadj ↦ by
        simp only [Gcol, EdgeLabeling.get_mk, hnadj, ↓reduceDIte]
      have hGcol_adj_of_ne : ∀ {u v : V} (hne : u ≠ v),
          Gcol.get u v hne ≠ c₀ → G.Adj u v := fun hne hne_c₀ ↦ by
        by_contra hnadj; exact hne_c₀ (hGcol_get_nadj hne hnadj)
      have hGcol_free : ∀ idx : Fin m, IsColouredIndFree Gcol (colH idx) := fun idx ↦ by
        rw [isColouredIndFree_iff]
        let Pfree (pc : BicolouredPiece (s + 1)) : Prop := ¬ HasColouredIndCopy Gcol pc.col
        change Pfree (specAt idx)
        by_cases hlt : idx.1 < nι
        · set q := eι.symm ⟨idx.1, hlt⟩
          by_cases hqc₀ : q.1.2 = c₀
          · have hspec_eq : specAt idx =
                ⟨W, ‹Finite W›, bicolouredLabeling H q.1.1 q.1.2⟩ := by
              simp only [specAt, hlt, ↓reduceDIte, q, hqc₀, ↓reduceIte]
            rw [hspec_eq]
            intro hcopy
            have hne : q.1.1 ≠ c₀ := hqc₀ ▸ q.2
            have ha_lt : q.1.1.1 < s :=
              Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp q.1.1.isLt) (fun heq ↦ hne (Fin.ext heq))
            let a : Fin s := ⟨q.1.1.1, ha_lt⟩
            have ha_eq : Fin.castSucc a = q.1.1 := Fin.ext rfl
            obtain ⟨f, hf⟩ :=
              (hasColouredIndCopy_bicolouredLabeling_iff (c := Gcol) (H := H) q.2).mp hcopy
            refine hfree a ⟨⟨f, fun {u v} ↦ ?_⟩, fun u v hadj ↦ ?_⟩
            · by_cases huv : u = v
              · subst huv; simp
              · refine ⟨fun hG ↦ ?_, fun hH ↦ ?_⟩
                · by_contra hna
                  have h1 := (hf huv).2 hna
                  rw [hGcol_get_adj hG, hqc₀] at h1
                  exact absurd h1 (Fin.castSucc_ne_last (col.get (f u) (f v) hG))
                · exact hGcol_adj_of_ne (f.injective.ne huv)
                    ((hf huv).1 hH |>.symm ▸ hne)
            · have h1 := (hf (H.ne_of_adj hadj)).1 hadj
              have hG : G.Adj (f u) (f v) := hGcol_adj_of_ne (f.injective.ne (H.ne_of_adj hadj))
                (h1.symm ▸ hne)
              rw [hGcol_get_adj hG, ← ha_eq] at h1
              exact Fin.castSucc_inj.mp h1
          · have hspec_eq : specAt idx =
                ⟨Option (Fin (k + 1)), inferInstance,
                  bicolouredLabeling (optionStarGraph (k + 1)) q.1.1 q.1.2⟩ := by
              simp only [specAt, hlt, ↓reduceDIte, q, hqc₀, ↓reduceIte]
            rw [hspec_eq]
            intro hcopy
            obtain ⟨f, hf⟩ :=
              (hasColouredIndCopy_bicolouredLabeling_iff (c := Gcol) q.2).mp hcopy
            let S : Finset V := Finset.univ.image (fun p : Fin (k + 1) ↦ f (some p))
            have hS_inj : Function.Injective (fun p : Fin (k + 1) ↦ f (some p)) :=
              f.injective.comp (Option.some_injective _)
            refine hcf S ⟨fun x hx y hy hxy ↦ ?_, by
              rw [Finset.card_image_of_injective _ hS_inj, Finset.card_univ, Fintype.card_fin]⟩
            simp only [S, Finset.coe_image, Finset.coe_univ, Set.image_univ,
              Set.mem_range] at hx hy
            obtain ⟨p₁, rfl⟩ := hx; obtain ⟨p₂, rfl⟩ := hy
            have hp : p₁ ≠ p₂ := fun h ↦ hxy (congrArg (fun p ↦ f (some p)) h)
            have hna : ¬ (optionStarGraph (k + 1)).Adj (some p₁) (some p₂) :=
              not_optionStarGraph_adj_some_some (k + 1) p₁ p₂
            exact hGcol_adj_of_ne hxy
              (((hf (by simp [hp])).2 hna).symm ▸ hqc₀)
        · set q := eι.symm ⟨idx.1 - nι, by have := idx.isLt; dsimp only [m] at this; omega⟩
          have hspec_eq : specAt idx =
              ⟨Fin (k + 1) × Fin (k + 1), inferInstance,
                bicolouredLabeling (disjCliques (k + 1) (k + 1))ᶜ q.1.1 q.1.2⟩ := by
            simp only [specAt, hlt, ↓reduceDIte, q]
          rw [hspec_eq]
          intro hcopy
          obtain ⟨f, hf⟩ :=
            (hasColouredIndCopy_bicolouredLabeling_iff (c := Gcol) q.2).mp hcopy
          by_cases h1c₀ : q.1.1 = c₀
          · have h2c₀ : q.1.2 ≠ c₀ := fun h ↦ q.2 (h1c₀.trans h.symm)
            let S : Finset V := Finset.univ.image (fun p : Fin (k + 1) ↦ f (0, p))
            have hS_inj : Function.Injective (fun p : Fin (k + 1) ↦ f (0, p)) :=
              fun _ _ h ↦ (Prod.mk.inj (f.injective h)).2
            refine hcf S ⟨fun x hx y hy hxy ↦ ?_, by
              rw [Finset.card_image_of_injective _ hS_inj, Finset.card_univ, Fintype.card_fin]⟩
            simp only [S, Finset.coe_image, Finset.coe_univ, Set.image_univ,
              Set.mem_range] at hx hy
            obtain ⟨p₁, rfl⟩ := hx; obtain ⟨p₂, rfl⟩ := hy
            have hp : p₁ ≠ p₂ := fun h ↦ hxy (congrArg (fun p ↦ f (0, p)) h)
            have hna : ¬ (disjCliques (k + 1) (k + 1))ᶜ.Adj (0, p₁) (0, p₂) := by
              rw [compl_adj, disjCliques_adj]
              exact fun h ↦ h.2 ⟨rfl, hp⟩
            exact hGcol_adj_of_ne hxy
              (((hf (by simp [hp])).2 hna).symm ▸ h2c₀)
          · let S : Finset V := Finset.univ.image (fun p : Fin (k + 1) ↦ f (p, 0))
            have hS_inj : Function.Injective (fun p : Fin (k + 1) ↦ f (p, 0)) :=
              fun _ _ h ↦ (Prod.mk.inj (f.injective h)).1
            refine hcf S ⟨fun x hx y hy hxy ↦ ?_, by
              rw [Finset.card_image_of_injective _ hS_inj, Finset.card_univ, Fintype.card_fin]⟩
            simp only [S, Finset.coe_image, Finset.coe_univ, Set.image_univ,
              Set.mem_range] at hx hy
            obtain ⟨p₁, rfl⟩ := hx; obtain ⟨p₂, rfl⟩ := hy
            have hp : p₁ ≠ p₂ := fun h ↦ hxy (congrArg (fun p ↦ f (p, 0)) h)
            have hadj : (disjCliques (k + 1) (k + 1))ᶜ.Adj (p₁, 0) (p₂, 0) := by
              rw [compl_adj, disjCliques_adj]
              exact ⟨by simp [hp], fun h ↦ hp h.1⟩
            exact hGcol_adj_of_ne hxy
              (((hf (by simp [hp])).1 hadj).symm ▸ h1c₀)
      obtain ⟨P, colP, hU, hP⟩ := hcov Gcol hGcol_free
      have hP_col : ∀ r ∈ (Finset.univ : Finset (Fin c_cov)), (G.induce (P r)).Colorable k := by
        intro r _
        by_cases hrc₀ : colP r = c₀
        · have hbot : G.induce (P r) = ⊥ := by
            rw [eq_bot_iff_forall_not_adj]
            intro u v hadj
            have hget := (EdgeLabeling.isMonochromaticClique_iff Gcol _ _).mp (hP r) u.2 v.2
              (fun h ↦ (G.ne_of_adj hadj) h)
            rw [hGcol_get_adj (show G.Adj u.1 v.1 from hadj), hrc₀] at hget
            exact Fin.castSucc_ne_last (col.get u.1 v.1 hadj) hget
          rw [hbot]
          exact ⟨Coloring.mk (fun _ ↦ ⟨0, hk⟩) (fun h ↦ h.elim)⟩
        · have hcl : G.IsClique (P r) := by
            intro u hu v hv huv
            have hget := (EdgeLabeling.isMonochromaticClique_iff Gcol _ _).mp (hP r) hu hv huv
            exact hGcol_adj_of_ne huv (hget.symm ▸ hrc₀)
          have : Fintype (P r) := Fintype.ofFinite (P r)
          have hcard : Nat.card (P r) ≤ k := by
            by_contra hgt; push Not at hgt
            rw [Nat.card_eq_fintype_card] at hgt
            obtain ⟨S, -, hScard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hgt :
              k + 1 ≤ (Finset.univ : Finset (P r)).card)
            let Sv : Finset V := S.map (Function.Embedding.subtype _)
            refine hcf Sv ⟨fun a ha b hb hab ↦ ?_, by rw [Finset.card_map, hScard]⟩
            simp only [Sv, Finset.coe_map, Set.mem_image, Finset.mem_coe] at ha hb
            obtain ⟨a', _, rfl⟩ := ha; obtain ⟨b', _, rfl⟩ := hb
            exact hcl a'.2 b'.2 hab
          exact colorable_induce_of_natCard_le hcard
      have hcol_univ : (G.induce Set.univ).Colorable (c_cov * k) := by
        have hbi := colorable_induce_of_subset_biUnion (G := G) (s := Set.univ)
          (A := (Finset.univ : Finset (Fin c_cov))) (t := P) (c := fun _ ↦ k)
          (fun v _ ↦ by
            obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hU.symm.subset (Set.mem_univ v))
            exact Set.mem_biUnion (Finset.mem_univ i) hi)
          hP_col
        simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using hbi
      have hcol_G : G.Colorable (max 1 (c_cov * k)) :=
        (hcol_univ.of_hom G.induceUnivIso.symm.toHom).mono (le_max_right 1 _)
      exact hcol_G.chromaticNumber_le

/-- **Exact conjecture equivalence for `\label{ChudSey}`:** for every `t ≥ 1`, `ChudSeyAt t`
holds if and only if the `(t - 1)`-colour Gyárfás–Sumner conjecture
`GyarfasSumnerMulticolourConjectureAt (t - 1)` holds. -/
theorem chudSeyAt_iff_gyarfasSumnerMulticolourConjectureAt {t : ℕ} (ht : 1 ≤ t) :
    ChudSeyAt t ↔ GyarfasSumnerMulticolourConjectureAt (t - 1) :=
  ⟨chudSeyAt_implies_gyarfasSumnerMulticolourConjectureAt ht,
    fun hM _ _ _ colH ↦ chudSey_of_gyarfasSumnerMulticolourAt ht hM colH⟩

/-- **Global equivalence between `\label{ChudSey}` and `\label{GSmulticolour}`:** `\label{ChudSey}`
holds for every `t ≥ 1` if and only if the multicolour Gyárfás–Sumner conjecture
`SimpleGraph.GyarfasSumnerMulticolourConjecture` holds. -/
theorem chudSey_forall_iff_gyarfasSumnerMulticolourConjecture :
    (∀ t : ℕ, 1 ≤ t → ChudSeyAt t) ↔ GyarfasSumnerMulticolourConjecture := by
  rw [gyarfasSumnerMulticolourConjecture_def]
  constructor
  · intro h t ht
    simpa using (chudSeyAt_iff_gyarfasSumnerMulticolourConjectureAt (t := t + 1) (by omega)).mp
      (h (t + 1) (by omega))
  · intro hM t ht
    by_cases ht1 : t = 1
    · subst ht1
      exact (chudSeyAt_iff_gyarfasSumnerMulticolourConjectureAt le_rfl).mpr
        gyarfasSumnerMulticolourConjectureAt_zero
    · exact (chudSeyAt_iff_gyarfasSumnerMulticolourConjectureAt ht).mpr (hM (t - 1) (by omega))

end ChudSeySection

/-! ### 6. Concrete Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness: `bicolouredLabeling (pathGraph 3) (0 : Fin 2) 1` is `(0, 1)`-bicoloured
and its colour-`0` subgraph is `pathGraph 3`. -/
theorem isBicolouredLabeling_pathGraph_three :
    IsBicolouredLabeling (bicolouredLabeling (pathGraph 3) (0 : Fin 2) 1) 0 1 ∧
      (bicolouredLabeling (pathGraph 3) (0 : Fin 2) 1).labelGraph 0 = pathGraph 3 :=
  ⟨isBicolouredLabeling_bicolouredLabeling _ _ _,
    labelGraph_bicolouredLabeling _ (by decide)⟩

/-- Negative witness: a `Fin 3`-edge-labeling of `K_3` using all three colours `0, 1, 2` is not
`(0, 1)`-bicoloured. -/
theorem not_isBicolouredLabeling_fin_three_rainbow :
    ¬ IsBicolouredLabeling
        (EdgeLabeling.mk (G := (⊤ : SimpleGraph (Fin 3)))
          (fun u v _ ↦ ⟨(u.1 + v.1) % 3, Nat.mod_lt _ (by omega)⟩)
          (fun u v _ ↦ by simp [Nat.add_comm]))
        (0 : Fin 3) 1 := by
  intro h
  have h12 := h (u := (0 : Fin 3)) (v := 2) (by decide)
  rw [EdgeLabeling.get_mk] at h12
  rcases h12 with h0 | h1
  · exact absurd h0 (by decide)
  · exact absurd h1 (by decide)

/-- Unconditional `t = 1` witness of `\label{ChudSey}` (`ChudSeyAt 1`). -/
theorem chudSeyAt_one : ChudSeyAt 1 :=
  (chudSeyAt_iff_gyarfasSumnerMulticolourConjectureAt le_rfl).mpr
    gyarfasSumnerMulticolourConjectureAt_zero

/-- Concrete nontrivial family for `t = 2` (`pathGraph 4` and `cycleGraph 4 ≃ K_{2,2}` in both
`(0, 1)` and `(1, 0)` bicolourings) satisfying `HasBicolouredForestAndMultipartite 2`, together
with a concrete `(0, 1)` non-forest negative check on `cycleGraph 3`. -/
theorem hasBicolouredForestAndMultipartite_two_witness :
    HasBicolouredForestAndMultipartite 2
      (W := fun _ : Fin 4 ↦ Fin 4)
      (fun k : Fin 4 ↦
        match k with
        | 0 => bicolouredLabeling (pathGraph 4) (0 : Fin 2) 1
        | 1 => bicolouredLabeling (pathGraph 4) (1 : Fin 2) 0
        | 2 => bicolouredLabeling (cycleGraph 4) (0 : Fin 2) 1
        | 3 => bicolouredLabeling (cycleGraph 4) (1 : Fin 2) 0) := by
  have hcmp : (cycleGraph 4).IsCompleteMultipartite :=
    ⟨fun x y z hxy hyz ↦ by revert x y z hxy hyz; decide⟩
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · refine ⟨⟨0, isBicolouredLabeling_bicolouredLabeling _ _ _, ?_⟩,
      ⟨2, isBicolouredLabeling_bicolouredLabeling _ _ _, ?_⟩⟩
    · change ((bicolouredLabeling (pathGraph 4) 0 1).labelGraph 0).IsAcyclic
      rw [labelGraph_bicolouredLabeling _ (by decide)]
      exact (isTree_pathGraph.mpr (by decide)).isAcyclic
    · change ((bicolouredLabeling (cycleGraph 4) 0 1).labelGraph 0).IsCompleteMultipartite
      rw [labelGraph_bicolouredLabeling _ (by decide)]
      exact hcmp
  · refine ⟨⟨1, isBicolouredLabeling_bicolouredLabeling _ _ _, ?_⟩,
      ⟨3, isBicolouredLabeling_bicolouredLabeling _ _ _, ?_⟩⟩
    · change ((bicolouredLabeling (pathGraph 4) 1 0).labelGraph 1).IsAcyclic
      rw [labelGraph_bicolouredLabeling _ (by decide)]
      exact (isTree_pathGraph.mpr (by decide)).isAcyclic
    · change ((bicolouredLabeling (cycleGraph 4) 1 0).labelGraph 1).IsCompleteMultipartite
      rw [labelGraph_bicolouredLabeling _ (by decide)]
      exact hcmp
  · exact (hij rfl).elim

/-- Negative witness: `cycleGraph 3` is not acyclic when `(0, 1)`-bicoloured. -/
theorem not_isAcyclic_labelGraph_bicolouredLabeling_cycleGraph_three :
    ¬ ((bicolouredLabeling (cycleGraph 3) (0 : Fin 2) 1).labelGraph 0).IsAcyclic := by
  rw [labelGraph_bicolouredLabeling _ (by decide)]
  intro h
  have hbridge := isAcyclic_iff_forall_adj_isBridge.mp h (by decide : (cycleGraph 3).Adj 0 1)
  have hwalk : ((cycleGraph 3).deleteEdges {s(0, 1)}).Reachable 0 1 :=
    ⟨Walk.cons (show ((cycleGraph 3).deleteEdges {s(0, 1)}).Adj 0 2 by decide)
      (Walk.cons (show ((cycleGraph 3).deleteEdges {s(0, 1)}).Adj 2 1 by decide) Walk.nil)⟩
  exact (isBridge_iff.mp hbridge) hwalk

end Witnesses

end Papers.arxiv_2409_09397
