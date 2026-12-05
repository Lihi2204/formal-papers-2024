module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Popławski, "All iterated function
   systems are Lipschitz up to an equivalent metric", arXiv:2405.16977v1,
   https://arxiv.org/abs/2405.16977. Original paper copyright (c) 2024 Michał Popławski, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Papers.arxiv_2405_16977.Defs

/-!
# Equicontinuity of Compositions and Iterates of Function Families

This module formalizes Section 2 of Michał Popławski's preprint
*All iterated function systems are Lipschitz up to an equivalent metric* (`arXiv:2405.16977`).
We establish preservation of uniform equicontinuity under family composition and $n$-fold
iteration, preservation of pointwise equicontinuity under binary and finite unions, pointwise
equicontinuity of finite continuous families and IFS iterates, and automatic uniform
equicontinuity of iterates on compact metric spaces.

## Main declarations

* `Papers.arxiv_2405_16977.uniformEquicontinuous_familyComp`: composition of two uniformly
  equicontinuous families is uniformly equicontinuous.
* `Papers.arxiv_2405_16977.uniformEquicontinuous_familyPow`: all iterates $\mathcal{F}^n$ of a
  uniformly equicontinuous family are uniformly equicontinuous.
* `Papers.arxiv_2405_16977.equicontinuous_union`,
  `Papers.arxiv_2405_16977.equicontinuous_biUnion_Icc`: binary and finite unions of pointwise
  equicontinuity families are pointwise equicontinuous.
* `Papers.arxiv_2405_16977.equicontinuous_of_finite`,
  `Papers.arxiv_2405_16977.equicontinuous_familyPow_of_isIFS`: any finite family of continuous
  self-maps is pointwise equicontinuous, and every iterate $\mathcal{F}^n$ of an IFS is
  pointwise equicontinuous.
* `Papers.arxiv_2405_16977.uniformEquicontinuous_familyPow_of_compactSpace`: on a compact metric
  space, every iterate $\mathcal{F}^n$ of a pointwise equicontinuous family is uniformly
  equicontinuous.

## Source correspondence

* Section 2, Lemma 2.1 (`main.tex`, lines 168–170):
  `uniformEquicontinuous_familyComp`.
* Section 2, Corollary 2.2 (`main.tex`, lines 177–179):
  `uniformEquicontinuous_familyPow`.
* Section 2, Lemma 2.3 (`main.tex`, lines 188–190):
  `equicontinuous_union`, `equicontinuous_biUnion_Icc`.
* Section 2, Lemma 2.4 (`main.tex`, lines 191–193):
  `equicontinuous_of_finite`, `equicontinuous_familyPow_of_isIFS`.
* Section 2, Lemma 2.5 (`main.tex`, lines 195–197):
  `uniformEquicontinuous_familyPow_of_compactSpace`.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2405_16977

section EquicontinuityLemmas

variable {X : Type*} [MetricSpace X]

/-- If $\mathcal{F}, \mathcal{G} \subset C(X, X)$ are uniformly equicontinuous, then
$\mathcal{F} \circ \mathcal{G}$ is uniformly equicontinuous. -/
theorem uniformEquicontinuous_familyComp {ℱ 𝒢 : Set (X → X)}
    (hℱ : ℱ.UniformEquicontinuous) (h𝒢 : 𝒢.UniformEquicontinuous) :
    (familyComp ℱ 𝒢).UniformEquicontinuous := by
  rw [Set.UniformEquicontinuous, Metric.uniformEquicontinuous_iff] at hℱ h𝒢 ⊢
  intro ε hε
  rcases hℱ ε hε with ⟨δ, hδ, hδℱ⟩
  rcases h𝒢 δ hδ with ⟨η, hη, hη𝒢⟩
  refine ⟨η, hη, fun x y hxy h ↦ ?_⟩
  rcases mem_familyComp.mp h.2 with ⟨f, hf, g, hg, heq⟩
  rw [heq]
  exact hδℱ (g x) (g y) (hη𝒢 x y hxy ⟨g, hg⟩) ⟨f, hf⟩

/-- If $\mathcal{F} \subset C(X, X)$ is uniformly equicontinuous, then for every $n \in \mathbb{N}$
the iterate $\mathcal{F}^n$ is uniformly equicontinuous. -/
theorem uniformEquicontinuous_familyPow {ℱ : Set (X → X)}
    (hℱ : ℱ.UniformEquicontinuous) (n : ℕ) :
    (familyPow ℱ n).UniformEquicontinuous := by
  induction n with
  | zero =>
    rw [familyPow_zero, Set.UniformEquicontinuous, Metric.uniformEquicontinuous_iff]
    intro ε hε
    refine ⟨ε, hε, fun x y hxy h ↦ ?_⟩
    rw [mem_singleton_iff.mp h.2]
    exact hxy
  | succ n ih =>
    rw [familyPow_succ]
    exact uniformEquicontinuous_familyComp hℱ ih

/-- If $\mathcal{F}, \mathcal{G} \subset C(X, X)$ are pointwise equicontinuous, then
$\mathcal{F} \cup \mathcal{G}$ is pointwise equicontinuous. -/
theorem equicontinuous_union {ℱ 𝒢 : Set (X → X)}
    (hℱ : ℱ.Equicontinuous) (h𝒢 : 𝒢.Equicontinuous) :
    (ℱ ∪ 𝒢).Equicontinuous := by
  intro x
  have hℱx : EquicontinuousAt (Subtype.val : ℱ → X → X) x := hℱ x
  have h𝒢x : EquicontinuousAt (Subtype.val : 𝒢 → X → X) x := h𝒢 x
  rw [Metric.equicontinuousAt_iff] at hℱx h𝒢x ⊢
  intro ε hε
  rcases hℱx ε hε with ⟨δ₁, hδ₁, h1⟩
  rcases h𝒢x ε hε with ⟨δ₂, hδ₂, h2⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy h ↦ ?_⟩
  rcases h.2 with hf | hg
  · exact h1 y (lt_of_lt_of_le hy (min_le_left _ _)) ⟨h.1, hf⟩
  · exact h2 y (lt_of_lt_of_le hy (min_le_right _ _)) ⟨h.1, hg⟩

/-- Any finite union $\bigcup_{n=1}^N \mathcal{S}_n$ of pointwise equicontinuous families is
pointwise equicontinuous. -/
theorem equicontinuous_biUnion_Icc {S : ℕ → Set (X → X)}
    (hS : ∀ n : ℕ, (S n).Equicontinuous) (N : ℕ) :
    (⋃ n ∈ Finset.Icc 1 N, S n).Equicontinuous := by
  induction N with
  | zero =>
    intro x
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    refine ⟨1, zero_lt_one, fun _ _ h ↦ ?_⟩
    have hmem := h.2
    simp at hmem
  | succ N ih =>
    have hsplit : (⋃ n ∈ Finset.Icc 1 (N + 1), S n) =
        (⋃ n ∈ Finset.Icc 1 N, S n) ∪ S (N + 1) := by
      ext f
      simp only [mem_iUnion, Finset.mem_Icc, exists_prop, mem_union]
      constructor
      · rintro ⟨n, ⟨hn1, hn2⟩, hf⟩
        rcases Nat.of_le_succ hn2 with hle | rfl
        · exact Or.inl ⟨n, ⟨hn1, hle⟩, hf⟩
        · exact Or.inr hf
      · rintro (⟨n, ⟨hn1, hn2⟩, hf⟩ | hf)
        · exact ⟨n, ⟨hn1, Nat.le_succ_of_le hn2⟩, hf⟩
        · exact ⟨N + 1, ⟨by omega, le_rfl⟩, hf⟩
    rw [hsplit]
    exact equicontinuous_union ih (hS (N + 1))

/-- Any finite family $\mathcal{F} \subset C(X, X)$ of continuous self-maps is pointwise
equicontinuous. -/
theorem equicontinuous_of_finite {ℱ : Set (X → X)}
    (hfin : ℱ.Finite) (hcont : ∀ f ∈ ℱ, Continuous f) :
    ℱ.Equicontinuous := by
  have : Finite ℱ := hfin.to_subtype
  exact equicontinuous_finite.mpr (fun f ↦ hcont f.1 f.2)

/-- Composition of two finite families of continuous self-maps is a finite family of continuous
self-maps. -/
theorem isIFS_familyComp {ℱ 𝒢 : Set (X → X)} (hℱ : IsIFS ℱ) (h𝒢 : IsIFS 𝒢) :
    IsIFS (familyComp ℱ 𝒢) := by
  rw [isIFS_iff] at hℱ h𝒢 ⊢
  refine ⟨?_, ?_⟩
  · have himg : familyComp ℱ 𝒢 = (fun p : (X → X) × (X → X) ↦ p.1 ∘ p.2) '' (ℱ ×ˢ 𝒢) := by
      ext h
      simp only [mem_familyComp, mem_image, mem_prod, Prod.exists]
      exact ⟨fun ⟨f, hf, g, hg, heq⟩ ↦ ⟨f, g, ⟨hf, hg⟩, heq.symm⟩,
        fun ⟨f, g, ⟨hf, hg⟩, heq⟩ ↦ ⟨f, hf, g, hg, heq.symm⟩⟩
    rw [himg]
    exact (hℱ.1.prod h𝒢.1).image _
  · intro h hh
    rcases mem_familyComp.mp hh with ⟨f, hf, g, hg, rfl⟩
    exact (hℱ.2 f hf).comp (h𝒢.2 g hg)

/-- Every iterate $\mathcal{F}^n$ of an IFS $\mathcal{F}$ is again an IFS, and in particular is
pointwise equicontinuous. -/
theorem isIFS_familyPow {ℱ : Set (X → X)} (hℱ : IsIFS ℱ) (n : ℕ) :
    IsIFS (familyPow ℱ n) := by
  induction n with
  | zero =>
    rw [familyPow_zero, isIFS_iff]
    exact ⟨finite_singleton id, by simp [continuous_id]⟩
  | succ n ih =>
    rw [familyPow_succ]
    exact isIFS_familyComp hℱ ih

/-- For any IFS $\mathcal{F}$ and any $n \in \mathbb{N}$, the iterate $\mathcal{F}^n$ is
pointwise equicontinuous. -/
theorem equicontinuous_familyPow_of_isIFS {ℱ : Set (X → X)} (hℱ : IsIFS ℱ) (n : ℕ) :
    (familyPow ℱ n).Equicontinuous := by
  have hn := (isIFS_iff _).mp (isIFS_familyPow hℱ n)
  exact equicontinuous_of_finite hn.1 hn.2

/-- On a compact metric space $(X, d)$, every iterate $\mathcal{F}^n$ of a pointwise
equicontinuous family $\mathcal{F}$ is uniformly equicontinuous. -/
theorem uniformEquicontinuous_familyPow_of_compactSpace [CompactSpace X] {ℱ : Set (X → X)}
    (hℱ : ℱ.Equicontinuous) (n : ℕ) :
    (familyPow ℱ n).UniformEquicontinuous :=
  uniformEquicontinuous_familyPow (CompactSpace.uniformEquicontinuous_of_equicontinuous hℱ) n

end EquicontinuityLemmas

end Papers.arxiv_2405_16977
