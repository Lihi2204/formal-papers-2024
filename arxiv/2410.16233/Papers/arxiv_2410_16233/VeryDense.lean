module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domagoj Bradač, Micha Christoph, "Unique
   subgraphs are rare", arXiv:2410.16233, https://arxiv.org/abs/2410.16233, DOI:
   https://doi.org/10.1090/proc/17303. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Basic
public import PaperLib.Probability.Concentration.BoundedDifferences
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Sym.Card

/-!
# Unique Embeddings into Very Dense Host Graphs

This module formalizes the "Very Dense `H`" section of Bradač and Christoph's paper
*"Unique subgraphs are rare"* (`arXiv:2410.16233`), establishing that for any constant `C ≥ 0`
and any `n`-vertex host graph `H` with at least `n.choose 2 - C * n` edges, the probability that
a uniform random labelled graph `G ~ G(Fin n, 1/2)` admits a unique embedding into `H` tends to
`0` uniformly in `H` as `n → ∞`.

1. **Unique embeddings (`Papers.arxiv_2410_16233.HasUniqueEmbedding`)**:
   the canonical predicate `Nonempty (Unique (SimpleGraph.Copy G H))` (matching `G →* H`),
   equivalence with `H.labelledCopyCount G = 1` on finite vertex types, and complementation
   duality `Copy G H ≃ Copy Hᶜ Gᶜ` on a finite shared vertex type `V`, yielding
   `HasUniqueEmbedding G H ↔ HasUniqueEmbedding Hᶜ Gᶜ`.
2. **Azuma–McDiarmid lower-tail inequality (`Papers.arxiv_2410_16233.azuma_lower_tail`)**:
   direct consequence of
   `ProbabilityTheory.HasBoundedDifferences.measureReal_sub_integral_le_neg_le` for finitely many
   independent random variables `Z : ∀ i, Ω → Λ i` taking values in measurable spaces `Λ i`.
3. **`π`-switches (`Papers.arxiv_2410_16233.IsPiSwitch`)**:
   definition for a bijection `π : Equiv.Perm V`, symmetry, non-adjacency of switched vertices in
   `H₀`, and the switching-embedding construction showing that if `π` is an embedding of `H₀` into
   `G` and some pair `{u, v}` is a `π`-switch, then `H₀` does not have a unique embedding into `G`.
4. **Iterative neighborhood refinement
   (`Papers.arxiv_2410_16233.exists_indep_subset_common_or_small`)**:
   given `1 ≤ C`, sufficiently large `n`, and a sparse graph `H₀` on `Fin n` with at most `C * n`
   edges, constructs `1 ≤ D ≤ 6 ^ ⌊4C⌋` and an independent set `T` of bounded-degree vertices of
   size `|T| ≥ n / (log n) ^ D` such that every external vertex `v ∉ T` either dominates `T` or has
   fewer than `n / (log n) ^ (6 * D)` neighbors in `T`.
5. **Very dense host lemma
   (`Papers.arxiv_2410_16233.tendsto_binomialRandom_hasUniqueEmbedding_of_dense`)**:
   applying the lower-tail bounded-differences bound to the count of `π`-switches inside `T` gives
   failure probability `≤ exp (-n * log n)` per bijection `π`, and a union bound over all `n!`
   bijections yields uniform `o(1)` convergence in both explicit `(ε, N₀)` and `Filter.Tendsto`
   forms.

## Main declarations

- `Papers.arxiv_2410_16233.HasUniqueEmbedding`,
  `Papers.arxiv_2410_16233.hasUniqueEmbedding_def`,
  `Papers.arxiv_2410_16233.hasUniqueEmbedding_iff`,
  `Papers.arxiv_2410_16233.hasUniqueEmbedding_iff_labelledCopyCount_eq_one`,
  `Papers.arxiv_2410_16233.copyEquivComplCompl`,
  `Papers.arxiv_2410_16233.copyEquivComplCompl_apply`,
  `Papers.arxiv_2410_16233.copyEquivComplCompl_symm_apply`,
  `Papers.arxiv_2410_16233.hasUniqueEmbedding_compl_iff`:
  unique graph embeddings and complementation duality.
- `Papers.arxiv_2410_16233.azuma_lower_tail_pi`, `Papers.arxiv_2410_16233.azuma_lower_tail`:
  lower-tail bounded-differences concentration for independent random variables.
- `Papers.arxiv_2410_16233.IsPiSwitch`, `Papers.arxiv_2410_16233.isPiSwitch_def`,
  `Papers.arxiv_2410_16233.isPiSwitch_symm`, `Papers.arxiv_2410_16233.isPiSwitch_comm`,
  `Papers.arxiv_2410_16233.IsPiSwitch.not_adj_symm`,
  `Papers.arxiv_2410_16233.not_hasUniqueEmbedding_of_isPiSwitch`:
  `π`-switches and construction of a second distinct embedding.
- `Papers.arxiv_2410_16233.exists_indep_subset_common_or_small`:
  iterative neighborhood refinement in a sparse graph.
- `Papers.arxiv_2410_16233.exists_uniform_bound_binomialRandom_hasUniqueEmbedding_of_dense`,
  `Papers.arxiv_2410_16233.tendsto_binomialRandom_hasUniqueEmbedding_of_dense`:
  uniform `o(1)` bound on unique embeddings of `G(Fin n, 1/2)` into dense `n`-vertex host graphs.

## Source correspondence

`main.tex` (`arXiv:2410.16233`):
- Section 1 (`Notation, terminology and preliminaries`, lines 255–257):
  `Papers.arxiv_2410_16233.HasUniqueEmbedding`,
  `Papers.arxiv_2410_16233.hasUniqueEmbedding_iff`,
  `Papers.arxiv_2410_16233.hasUniqueEmbedding_iff_labelledCopyCount_eq_one`.
- `\label{thm: azumas}` (lines 341–350):
  `Papers.arxiv_2410_16233.azuma_lower_tail_pi`, `Papers.arxiv_2410_16233.azuma_lower_tail`.
- `\label{claim:set-T}` (lines 363–370):
  `Papers.arxiv_2410_16233.exists_indep_subset_common_or_small`.
- `\label{lem: linear is not it}` (lines 351–388):
  `Papers.arxiv_2410_16233.IsPiSwitch`,
  `Papers.arxiv_2410_16233.not_hasUniqueEmbedding_of_isPiSwitch`,
  `Papers.arxiv_2410_16233.exists_uniform_bound_binomialRandom_hasUniqueEmbedding_of_dense`,
  `Papers.arxiv_2410_16233.tendsto_binomialRandom_hasUniqueEmbedding_of_dense`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_16233

open Filter MeasureTheory Measure ProbabilityTheory SimpleGraph unitInterval
open scoped ENNReal Finset ProbabilityTheory Topology

/-! ### 1. Unique Embeddings and Complementation Duality -/

section UniqueEmbedding

/-- A graph `G` has a **unique embedding** into `H` if there is a unique injective graph
homomorphism `SimpleGraph.Copy G H`. -/
def HasUniqueEmbedding {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  Nonempty (Unique (Copy G H))

/-- Definitional unfolding of `HasUniqueEmbedding`. -/
theorem hasUniqueEmbedding_def {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    HasUniqueEmbedding G H ↔ Nonempty (Unique (Copy G H)) :=
  Iff.rfl

/-- `G` has a unique embedding into `H` if and only if there exists a copy `f : Copy G H` equal to
every copy `g : Copy G H`. -/
@[simp, grind =]
theorem hasUniqueEmbedding_iff {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    HasUniqueEmbedding G H ↔ ∃ f : Copy G H, ∀ g : Copy G H, g = f :=
  ⟨fun ⟨u⟩ ↦ ⟨u.default, u.uniq⟩, fun ⟨f, hf⟩ ↦ ⟨⟨⟨f⟩, hf⟩⟩⟩

/-- On finite vertex types, `HasUniqueEmbedding G H` holds if and only if the labelled copy count
`H.labelledCopyCount G` equals `1`. -/
theorem hasUniqueEmbedding_iff_labelledCopyCount_eq_one {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    HasUniqueEmbedding G H ↔ H.labelledCopyCount G = 1 := by
  classical
  have hcard : H.labelledCopyCount G = Fintype.card (Copy G H) := by
    simp only [labelledCopyCount]
  rw [hcard, hasUniqueEmbedding_def, Fintype.card_eq_one_iff]
  exact ⟨fun ⟨u⟩ ↦ ⟨u.default, u.uniq⟩, fun ⟨f, hf⟩ ↦ ⟨⟨⟨f⟩, hf⟩⟩⟩

/-- On a finite shared vertex type `V`, every injective map `V → V` is bijective, so sending a
copy `f : Copy G H` to its inverse bijection yields an equivalence `Copy G H ≃ Copy Hᶜ Gᶜ`. -/
noncomputable def copyEquivComplCompl {V : Type*} [Finite V] (G H : SimpleGraph V) :
    Copy G H ≃ Copy Hᶜ Gᶜ where
  toFun f :=
    let e : Equiv.Perm V := Equiv.ofBijective f f.injective.bijective_of_finite
    ⟨⟨e.symm, fun {x y} hxy ↦ by
      rw [compl_adj] at hxy ⊢
      refine ⟨fun h ↦ hxy.1 (e.symm.injective h), fun hadj ↦ hxy.2 ?_⟩
      have hmap : H.Adj (e (e.symm x)) (e (e.symm y)) := f.toHom.map_rel hadj
      rwa [e.apply_symm_apply, e.apply_symm_apply] at hmap⟩, e.symm.injective⟩
  invFun g :=
    let e : Equiv.Perm V := Equiv.ofBijective g g.injective.bijective_of_finite
    ⟨⟨e.symm, fun {x y} hxy ↦ by
      by_contra hnot
      have hne : e.symm x ≠ e.symm y := fun h ↦ G.ne_of_adj hxy (e.symm.injective h)
      have hG : Gᶜ.Adj (e (e.symm x)) (e (e.symm y)) := g.toHom.map_rel ⟨hne, hnot⟩
      rw [e.apply_symm_apply, e.apply_symm_apply, compl_adj] at hG
      exact hG.2 hxy⟩, e.symm.injective⟩
  left_inv f := by
    apply Copy.ext
    intro x
    let ef : Equiv.Perm V := Equiv.ofBijective f f.injective.bijective_of_finite
    let eg : Equiv.Perm V := Equiv.ofBijective ef.symm ef.symm.injective.bijective_of_finite
    change eg.symm x = f x
    apply ef.symm.injective
    have h1 : ef.symm (eg.symm x) = x := eg.apply_symm_apply x
    have h2 : ef.symm (f x) = x := ef.symm_apply_apply x
    exact h1.trans h2.symm
  right_inv g := by
    apply Copy.ext
    intro x
    let eg : Equiv.Perm V := Equiv.ofBijective g g.injective.bijective_of_finite
    let ef : Equiv.Perm V := Equiv.ofBijective eg.symm eg.symm.injective.bijective_of_finite
    change ef.symm x = g x
    apply eg.symm.injective
    have h1 : eg.symm (ef.symm x) = x := ef.apply_symm_apply x
    have h2 : eg.symm (g x) = x := eg.symm_apply_apply x
    exact h1.trans h2.symm

/-- Forward evaluation of `copyEquivComplCompl`: applies the inverse of the vertex bijection
underlying `f : Copy G H`. -/
@[simp]
theorem copyEquivComplCompl_apply {V : Type*} [Finite V] {G H : SimpleGraph V}
    (f : Copy G H) (x : V) :
    copyEquivComplCompl G H f x =
      (Equiv.ofBijective f f.injective.bijective_of_finite).symm x :=
  rfl

/-- Inverse evaluation of `copyEquivComplCompl`: applies the inverse of the vertex bijection
underlying `g : Copy Hᶜ Gᶜ`. -/
@[simp]
theorem copyEquivComplCompl_symm_apply {V : Type*} [Finite V] {G H : SimpleGraph V}
    (g : Copy Hᶜ Gᶜ) (x : V) :
    (copyEquivComplCompl G H).symm g x =
      (Equiv.ofBijective g g.injective.bijective_of_finite).symm x :=
  rfl

/-- On a finite shared vertex type `V`, `G` has a unique embedding into `H` if and only if `Hᶜ`
has a unique embedding into `Gᶜ`. -/
@[grind =]
theorem hasUniqueEmbedding_compl_iff {V : Type*} [Finite V] (G H : SimpleGraph V) :
    HasUniqueEmbedding Hᶜ Gᶜ ↔ HasUniqueEmbedding G H := by
  let e := copyEquivComplCompl G H
  rw [hasUniqueEmbedding_iff, hasUniqueEmbedding_iff]
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨e.symm g, fun f ↦ ?_⟩, fun ⟨f, hf⟩ ↦ ⟨e f, fun g ↦ ?_⟩⟩
  · exact e.injective ((hg (e f)).trans (e.apply_symm_apply g).symm)
  · exact e.symm.injective ((hf (e.symm g)).trans (e.symm_apply_apply f).symm)

end UniqueEmbedding

/-! ### 2. Azuma–McDiarmid Lower-Tail Inequality -/

section AzumaLowerTail

/-- **Product-space Azuma–McDiarmid lower-tail inequality**: for a measurable bounded-differences
function `f` on a finite product of probability spaces `(Λ i, μ i)` with coordinate bounds `b i`
and any `t ≥ 0`,
`(Measure.pi μ).real {x | f x ≤ (∫ y, f y ∂Measure.pi μ) - t} ≤ exp (-2 * t ^ 2 / ∑ i, b i ^ 2)`. -/
theorem azuma_lower_tail_pi {ι : Type*} [Fintype ι] {Λ : ι → Type*}
    [∀ i, MeasurableSpace (Λ i)] (μ : ∀ i, Measure (Λ i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, Λ i) → ℝ} (hf : Measurable f) {b : ι → ℝ} (hbd : HasBoundedDifferences f b)
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ).real {x | f x ≤ (∫ y, f y ∂Measure.pi μ) - t} ≤
      Real.exp (-2 * t ^ 2 / ∑ i, b i ^ 2) := by
  have hset : {x : ∀ i, Λ i | f x ≤ (∫ y, f y ∂Measure.pi μ) - t} =
      {x : ∀ i, Λ i | f x - (∫ y, f y ∂Measure.pi μ) ≤ -t} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  rw [hset]
  exact hbd.measureReal_sub_integral_le_neg_le μ hf ht

/-- **Azuma–McDiarmid lower-tail inequality for independent random variables**: given independent
measurable random variables `Z i : Ω → Λ i` (`i : ι`, finite) on a probability space `(Ω, P)` and
a measurable function `f : (∀ i, Λ i) → ℝ` with coordinatewise bounded differences `b : ι → ℝ`,
for every `t ≥ 0`,
`P.real {ω | f (fun i ↦ Z i ω) ≤ (∫ ω', f (fun i ↦ Z i ω') ∂P) - t} ≤`
`exp (-2 * t ^ 2 / ∑ i, b i ^ 2)`. -/
theorem azuma_lower_tail {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Λ : ι → Type*} [∀ i, MeasurableSpace (Λ i)]
    {Z : ∀ i, Ω → Λ i} (hZm : ∀ i, Measurable (Z i)) (hind : iIndepFun Z P)
    {f : (∀ i, Λ i) → ℝ} (hf : Measurable f) {b : ι → ℝ} (hbd : HasBoundedDifferences f b)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | f (fun i ↦ Z i ω) ≤ (∫ ω', f (fun i ↦ Z i ω') ∂P) - t} ≤
      Real.exp (-2 * t ^ 2 / ∑ i, b i ^ 2) := by
  let Φ : Ω → ∀ i, Λ i := fun ω i ↦ Z i ω
  have hΦm : Measurable Φ := Measurable.of_eval hZm
  have hlaw : P.map Φ = Measure.pi (fun i ↦ P.map (Z i)) :=
    (iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hZm i).aemeasurable)).mp hind
  have : ∀ i, IsProbabilityMeasure (P.map (Z i)) := fun i ↦
    (Measure.isProbabilityMeasure_map_iff (hZm i).aemeasurable).mpr inferInstance
  have hint : ∫ ω', f (Φ ω') ∂P = ∫ y, f y ∂Measure.pi (fun i ↦ P.map (Z i)) := by
    rw [← hlaw, integral_map hΦm.aemeasurable hf.aestronglyMeasurable]
  set E : Set (∀ i, Λ i) := {x | f x ≤ (∫ y, f y ∂Measure.pi (fun i ↦ P.map (Z i))) - t}
  have hEm : MeasurableSet E := measurableSet_le hf measurable_const
  have hpre : {ω | f (Φ ω) ≤ (∫ ω', f (Φ ω') ∂P) - t} = Φ ⁻¹' E := by
    ext ω
    simp [E, hint]
  have hprob : P.real (Φ ⁻¹' E) = (Measure.pi (fun i ↦ P.map (Z i))).real E := by
    rw [← hlaw, measureReal_def, measureReal_def, Measure.map_apply hΦm hEm]
  rw [hpre, hprob]
  exact azuma_lower_tail_pi (fun i ↦ P.map (Z i)) hf hbd ht

end AzumaLowerTail

/-! ### 3. `π`-Switches and Second-Embedding Construction -/

section PiSwitch

/-- Given graphs `H₀, G : SimpleGraph V` and a bijection `π : Equiv.Perm V`, a pair of distinct
vertices `u, v : V` forms a **`π`-switch** if every neighbor of `π⁻¹(u)` not adjacent to `π⁻¹(v)`
in `H₀` maps under `π` into `N_G(v)`, and symmetrically every neighbor of `π⁻¹(v)` not adjacent
to `π⁻¹(u)` in `H₀` maps under `π` into `N_G(u)`. -/
def IsPiSwitch {V : Type*} (H₀ G : SimpleGraph V) (π : Equiv.Perm V) (u v : V) : Prop :=
  u ≠ v ∧
    (∀ w : V, H₀.Adj (π.symm u) w → ¬ H₀.Adj (π.symm v) w → G.Adj v (π w)) ∧
    (∀ w : V, H₀.Adj (π.symm v) w → ¬ H₀.Adj (π.symm u) w → G.Adj u (π w))

/-- Definitional unfolding of `IsPiSwitch`. -/
theorem isPiSwitch_def {V : Type*} (H₀ G : SimpleGraph V) (π : Equiv.Perm V) (u v : V) :
    IsPiSwitch H₀ G π u v ↔
      u ≠ v ∧
        (∀ w : V, H₀.Adj (π.symm u) w → ¬ H₀.Adj (π.symm v) w → G.Adj v (π w)) ∧
        (∀ w : V, H₀.Adj (π.symm v) w → ¬ H₀.Adj (π.symm u) w → G.Adj u (π w)) := Iff.rfl

/-- `IsPiSwitch` is symmetric in `u` and `v`. -/
theorem isPiSwitch_symm {V : Type*} {H₀ G : SimpleGraph V} {π : Equiv.Perm V} {u v : V}
    (h : IsPiSwitch H₀ G π u v) : IsPiSwitch H₀ G π v u := ⟨h.1.symm, h.2.2, h.2.1⟩

/-- Symmetry equivalence for `IsPiSwitch`. -/
theorem isPiSwitch_comm {V : Type*} (H₀ G : SimpleGraph V) (π : Equiv.Perm V) (u v : V) :
    IsPiSwitch H₀ G π u v ↔ IsPiSwitch H₀ G π v u := ⟨isPiSwitch_symm, isPiSwitch_symm⟩

/-- If `{u, v}` is a `π`-switch, then `π⁻¹(u)` and `π⁻¹(v)` cannot be adjacent in `H₀` (since
looplessness of `G` forbids `G.Adj v v`). -/
theorem IsPiSwitch.not_adj_symm {V : Type*} {H₀ G : SimpleGraph V} {π : Equiv.Perm V} {u v : V}
    (h : IsPiSwitch H₀ G π u v) : ¬ H₀.Adj (π.symm u) (π.symm v) := by
  intro hadj
  have hloop : G.Adj v (π (π.symm v)) := h.2.1 (π.symm v) hadj (H₀.loopless.irrefl _)
  rw [π.apply_symm_apply] at hloop
  exact G.loopless.irrefl v hloop

/-- If `f : Copy H₀ G` is an embedding whose underlying bijection is `π : Equiv.Perm V` and
`{u, v}` is a `π`-switch, then swapping the roles of `u` and `v` produces a second distinct
embedding of `H₀` into `G`, so `¬ HasUniqueEmbedding H₀ G`. -/
theorem not_hasUniqueEmbedding_of_isPiSwitch {V : Type*} {H₀ G : SimpleGraph V}
    {π : Equiv.Perm V} (f : Copy H₀ G) (hf : ∀ x, f x = π x) {u v : V}
    (hsw : IsPiSwitch H₀ G π u v) : ¬ HasUniqueEmbedding H₀ G := by
  classical
  let τ : Equiv.Perm V := π.trans (Equiv.swap u v)
  have hτ_adj : ∀ {a b : V}, H₀.Adj a b → G.Adj (τ a) (τ b) := by
    intro a b hab
    have hnot_uv : ¬ H₀.Adj (π.symm u) (π.symm v) := hsw.not_adj_symm
    have hnot_vu : ¬ H₀.Adj (π.symm v) (π.symm u) := fun h ↦ hnot_uv h.symm
    have hG_orig : ∀ {x y : V}, H₀.Adj x y → G.Adj (π x) (π y) := fun h ↦ by
      rw [← hf, ← hf]
      exact f.toHom.map_rel h
    have hswap_side : ∀ {x y : V} (hx : π x = u ∨ π x = v) (hxy : H₀.Adj x y),
        G.Adj (τ x) (τ y) := by
      intro x y hx hxy
      rcases hx with hxu | hxv
      · have hx_eq : x = π.symm u := π.eq_symm_apply.mpr hxu
        subst hx_eq
        have hyu : π y ≠ u := fun h ↦ H₀.ne_of_adj hxy (π.injective (by simp [h]))
        have hyv : π y ≠ v := fun h ↦ hnot_uv ((π.eq_symm_apply.mpr h) ▸ hxy)
        rw [show τ (π.symm u) = v by simp [τ],
          show τ y = π y by simp [τ, Equiv.swap_apply_of_ne_of_ne hyu hyv]]
        by_cases hvy : H₀.Adj (π.symm v) y
        · simpa using hG_orig hvy
        · exact hsw.2.1 y hxy hvy
      · have hx_eq : x = π.symm v := π.eq_symm_apply.mpr hxv
        subst hx_eq
        have hyv : π y ≠ v := fun h ↦ H₀.ne_of_adj hxy (π.injective (by simp [h]))
        have hyu : π y ≠ u := fun h ↦ hnot_vu ((π.eq_symm_apply.mpr h) ▸ hxy)
        rw [show τ (π.symm v) = u by simp [τ],
          show τ y = π y by simp [τ, Equiv.swap_apply_of_ne_of_ne hyu hyv]]
        by_cases huy : H₀.Adj (π.symm u) y
        · simpa using hG_orig huy
        · exact hsw.2.2 y hxy huy
    by_cases ha : π a = u ∨ π a = v
    · exact hswap_side ha hab
    · by_cases hb : π b = u ∨ π b = v
      · exact (hswap_side hb hab.symm).symm
      · push Not at ha hb
        rw [show τ a = π a by simp [τ, Equiv.swap_apply_of_ne_of_ne ha.1 ha.2],
          show τ b = π b by simp [τ, Equiv.swap_apply_of_ne_of_ne hb.1 hb.2]]
        exact hG_orig hab
  let g : Copy H₀ G := ⟨⟨τ, hτ_adj⟩, τ.injective⟩
  have hne : g ≠ f := by
    intro hgf
    have hval := DFunLike.congr_fun hgf (π.symm u)
    have hgval : g (π.symm u) = v := by simp [g, τ]
    have hfval : f (π.symm u) = u := by rw [hf, π.apply_symm_apply]
    exact hsw.1 (hfval.symm.trans (hval.symm.trans hgval))
  rw [hasUniqueEmbedding_iff]
  rintro ⟨f₀, hf₀⟩
  exact hne ((hf₀ g).trans (hf₀ f).symm)

end PiSwitch

/-! ### 4. Iterative Neighborhood Refinement (Claim 2.5) -/

section Refinement

private lemma exists_maximal_indep_subset {V : Type*} (H₀ : SimpleGraph V)
    (B : Finset V) :
    ∃ B' : Finset V, B' ⊆ B ∧ H₀.IsIndepSet (B' : Set V) ∧
      ∀ v ∈ B, v ∈ B' ∨ ∃ u ∈ B', H₀.Adj u v := by
  classical
  let ℱ : Finset (Finset V) := B.powerset.filter (fun S ↦ H₀.IsIndepSet (S : Set V))
  have hℱ : ℱ.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset B),
      by simp [IsIndepSet]⟩⟩
  obtain ⟨B', hB'mem, hB'max⟩ := Finset.exists_max_image ℱ Finset.card hℱ
  have hB'sub : B' ⊆ B := Finset.mem_powerset.mp (Finset.mem_filter.mp hB'mem).1
  have hB'ind : H₀.IsIndepSet (B' : Set V) := (Finset.mem_filter.mp hB'mem).2
  refine ⟨B', hB'sub, hB'ind, fun v hv ↦ ?_⟩
  by_cases hvB' : v ∈ B'
  · exact Or.inl hvB'
  · right
    by_contra hno
    push Not at hno
    have hins_ind : H₀.IsIndepSet ((insert v B' : Finset V) : Set V) := by
      rw [Finset.coe_insert, isIndepSet_iff]
      intro x hx y hy hxy
      rcases Set.mem_insert_iff.mp hx with rfl | hx' <;>
        rcases Set.mem_insert_iff.mp hy with rfl | hy'
      · exact absurd rfl hxy
      · exact fun h ↦ hno y hy' h.symm
      · exact hno x hx'
      · exact hB'ind hx' hy' hxy
    have hins_mem : insert v B' ∈ ℱ :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hv hB'sub), hins_ind⟩
    have hle := hB'max (insert v B') hins_mem
    rw [Finset.card_insert_of_notMem hvB'] at hle
    omega

private lemma card_indep_subset_ge {n : ℕ} {C : ℝ} (hC : 1 ≤ C)
    (H₀ : SimpleGraph (Fin n)) (hH₀ : (H₀.edgeSet.ncard : ℝ) ≤ C * n) :
    ∃ B' : Finset (Fin n), H₀.IsIndepSet (B' : Set (Fin n)) ∧
      (∀ u ∈ B', ((H₀.neighborSet u).ncard : ℝ) < 4 * C) ∧
      (n : ℝ) / (2 * (4 * C + 1)) ≤ (#B' : ℝ) := by
  classical
  have hdeg_ncard : ∀ v : Fin n, (H₀.neighborSet v).ncard = H₀.degree v := fun v ↦ by
    rw [← card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, coe_neighborFinset]
  let A : Finset (Fin n) := Finset.univ.filter (fun v ↦ (4 * C : ℝ) ≤ H₀.degree v)
  let B : Finset (Fin n) := Finset.univ.filter (fun v ↦ (H₀.degree v : ℝ) < 4 * C)
  have hAB : #A + #B = n := by
    have hdisj : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_lt.mpr h1 h2
    have hunion : A ∪ B = Finset.univ := by
      ext v
      simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact le_or_gt (4 * C) (H₀.degree v)
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hedge : (#H₀.edgeFinset : ℝ) = (H₀.edgeSet.ncard : ℝ) := by
    congr 1
    rw [← Set.ncard_coe_finset, coe_edgeFinset]
  have hsum_deg : ∑ v : Fin n, (H₀.degree v : ℝ) ≤ 2 * C * n := by
    have hhsR : (∑ v : Fin n, (H₀.degree v : ℝ)) = 2 * (#H₀.edgeFinset : ℝ) := by
      exact_mod_cast H₀.sum_degrees_eq_twice_card_edges
    rw [hhsR, hedge]
    linarith
  have hA_bound : 4 * C * (#A : ℝ) ≤ 2 * C * n := by
    calc
      4 * C * (#A : ℝ) = ∑ _v ∈ A, (4 * C : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ A, (H₀.degree v : ℝ) :=
        Finset.sum_le_sum fun v hv ↦ (Finset.mem_filter.mp hv).2
      _ ≤ ∑ v : Fin n, (H₀.degree v : ℝ) :=
        Finset.sum_le_univ_sum_of_nonneg fun v ↦ Nat.cast_nonneg _
      _ ≤ 2 * C * n := hsum_deg
  have hB_ge : (n : ℝ) / 2 ≤ (#B : ℝ) := by
    have hA_le : (#A : ℝ) ≤ (n : ℝ) / 2 := by nlinarith
    have hAB_R : (#A : ℝ) + (#B : ℝ) = (n : ℝ) := by exact_mod_cast hAB
    linarith
  obtain ⟨B', hB'sub, hB'ind, hB'max⟩ := exists_maximal_indep_subset H₀ B
  have hB'deg : ∀ u ∈ B', (H₀.degree u : ℝ) < 4 * C := fun u hu ↦
    (Finset.mem_filter.mp (hB'sub hu)).2
  have hB_cover : B ⊆ B' ∪ B'.biUnion (fun u ↦ H₀.neighborFinset u) := by
    intro v hv
    rcases hB'max v hv with hvB' | ⟨u, huB', huv⟩
    · exact Finset.mem_union_left _ hvB'
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, huB',
        (mem_neighborFinset H₀ u v).mpr huv⟩)
  have hB_le : (#B : ℝ) ≤ (4 * C + 1) * (#B' : ℝ) := by
    have hcard_nat : #B ≤ #B' + ∑ u ∈ B', H₀.degree u := by
      calc
        #B ≤ #(B' ∪ B'.biUnion (fun u ↦ H₀.neighborFinset u)) := Finset.card_le_card hB_cover
        _ ≤ #B' + #(B'.biUnion (fun u ↦ H₀.neighborFinset u)) := Finset.card_union_le _ _
        _ ≤ #B' + ∑ u ∈ B', #(H₀.neighborFinset u) :=
          Nat.add_le_add_left Finset.card_biUnion_le _
        _ = #B' + ∑ u ∈ B', H₀.degree u := by simp_rw [card_neighborFinset_eq_degree]
    have hcard_R : (#B : ℝ) ≤ (#B' : ℝ) + ∑ u ∈ B', (H₀.degree u : ℝ) := by
      exact_mod_cast hcard_nat
    have hsum_B' : ∑ u ∈ B', (H₀.degree u : ℝ) ≤ (4 * C) * (#B' : ℝ) := by
      calc
        ∑ u ∈ B', (H₀.degree u : ℝ) ≤ ∑ _u ∈ B', (4 * C : ℝ) :=
          Finset.sum_le_sum fun u hu ↦ (hB'deg u hu).le
        _ = (4 * C) * (#B' : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    linarith
  refine ⟨B', hB'ind, fun u hu ↦ by simpa only [hdeg_ncard] using hB'deg u hu, ?_⟩
  rw [div_le_iff₀ (by linarith)]
  linarith

private lemma refinement_step_aux {n : ℕ} {C : ℝ}
    (hn : 3 ≤ n) (H₀ : SimpleGraph (Fin n))
    (B' : Finset (Fin n)) (hB'deg : ∀ u ∈ B', ((H₀.neighborSet u).ncard : ℝ) < 4 * C) :
    ∀ (k : ℕ) (T : Finset (Fin n)) (vs : Finset (Fin n)),
      #T = k →
      T ⊆ B' →
      #vs ≤ ⌊4 * C⌋₊ →
      (∀ v ∈ vs, ∀ x ∈ T, H₀.Adj v x) →
      (n : ℝ) / (Real.log n) ^ (6 ^ #vs) ≤ (#T : ℝ) →
      ∃ (ℓ : ℕ) (T' : Finset (Fin n)),
        ℓ ≤ ⌊4 * C⌋₊ ∧ T' ⊆ T ∧
        (n : ℝ) / (Real.log n) ^ (6 ^ ℓ) ≤ (#T' : ℝ) ∧
        ∀ v : Fin n, v ∉ T' →
          (∀ x ∈ T', H₀.Adj v x) ∨
            ((H₀.neighborSet v ∩ (T' : Set (Fin n))).ncard : ℝ) <
              (n : ℝ) / (Real.log n) ^ (6 * 6 ^ ℓ) := by
  classical
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro T vs hTcard hTsub hvs_le hvs_adj hTsize
    by_cases hex : ∃ v : Fin n, v ∉ T ∧
        ¬ (∀ x ∈ T, H₀.Adj v x) ∧
        (n : ℝ) / (Real.log n) ^ (6 * 6 ^ #vs) ≤
          ((H₀.neighborSet v ∩ (T : Set (Fin n))).ncard : ℝ)
    · obtain ⟨v, hvT, hvnotall, hvsize⟩ := hex
      let T₁ : Finset (Fin n) := H₀.neighborFinset v ∩ T
      have hT₁_ncard : (H₀.neighborSet v ∩ (T : Set (Fin n))).ncard = #T₁ := by
        rw [← Set.ncard_coe_finset, Finset.coe_inter, coe_neighborFinset]
      rw [hT₁_ncard] at hvsize
      have hT₁sub : T₁ ⊆ T := Finset.inter_subset_right
      have hT₁strict : T₁ ⊂ T := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨hT₁sub, fun heq ↦ hvnotall fun x hx ↦ ?_⟩
        rw [← heq] at hx
        exact (mem_neighborFinset H₀ v x).mp (Finset.mem_inter.mp hx).1
      have hT₁lt : #T₁ < k := hTcard ▸ Finset.card_lt_card hT₁strict
      have hv_not_vs : v ∉ vs := fun hvvs ↦ hvnotall (hvs_adj v hvvs)
      let vs₁ : Finset (Fin n) := insert v vs
      have hvs₁_card : #vs₁ = #vs + 1 := Finset.card_insert_of_notMem hv_not_vs
      have hvs₁_adj : ∀ w ∈ vs₁, ∀ x ∈ T₁, H₀.Adj w x := by
        intro w hw x hx
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact (mem_neighborFinset H₀ w x).mp (Finset.mem_inter.mp hx).1
        · exact hvs_adj w hw' x (hT₁sub hx)
      have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hT₁pos : (0 : ℝ) < (#T₁ : ℝ) := lt_of_lt_of_le (by positivity) hvsize
      obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by exact_mod_cast hT₁pos : 0 < #T₁)
      have hvs₁_sub_nbr : vs₁ ⊆ H₀.neighborFinset x₀ := fun w hw ↦
        (mem_neighborFinset H₀ x₀ w).mpr (hvs₁_adj w hw x₀ hx₀).symm
      have hvs₁_deg : (#vs₁ : ℝ) < 4 * C := by
        have h1 : #vs₁ ≤ (H₀.neighborSet x₀).ncard := by
          rw [← coe_neighborFinset, Set.ncard_coe_finset]
          exact Finset.card_le_card hvs₁_sub_nbr
        exact lt_of_le_of_lt (by exact_mod_cast h1) (hB'deg x₀ (hTsub (hT₁sub hx₀)))
      have hT₁size' : (n : ℝ) / (Real.log n) ^ (6 ^ #vs₁) ≤ (#T₁ : ℝ) := by
        simpa [hvs₁_card, pow_succ'] using hvsize
      obtain ⟨ℓ, T', hℓ, hT'sub, hT'size, hT'prop⟩ :=
        ih #T₁ hT₁lt T₁ vs₁ rfl (hT₁sub.trans hTsub) (Nat.le_floor hvs₁_deg.le) hvs₁_adj hT₁size'
      exact ⟨ℓ, T', hℓ, hT'sub.trans hT₁sub, hT'size, hT'prop⟩
    · refine ⟨#vs, T, hvs_le, Finset.Subset.rfl, hTsize, fun v hv ↦ ?_⟩
      by_cases hall : ∀ x ∈ T, H₀.Adj v x
      · exact Or.inl hall
      · right
        by_contra hge
        push Not at hge
        exact hex ⟨v, hv, hall, hge⟩

/-- **Iterative neighborhood refinement**: given `1 ≤ C`, an integer `n ≥ 3` with
`2 * (4 * C + 1) ≤ Real.log n`, and a graph `H₀ : SimpleGraph (Fin n)` with at most `C * n` edges,
there exist an integer `D` with `1 ≤ D` and `(D : ℝ) ≤ 6 ^ (4 * C)` (specifically `D = 6 ^ ℓ` for
`ℓ ≤ ⌊4 * C⌋₊`) and an independent subset `T : Finset (Fin n)` of vertices of degree `< 4 * C` in
`H₀` such that `n / (Real.log n) ^ D ≤ #T` and every vertex `v ∉ T` either is adjacent in `H₀` to
all of `T` or satisfies `(H₀.neighborSet v ∩ T).ncard < n / (Real.log n) ^ (6 * D)`. -/
theorem exists_indep_subset_common_or_small {n : ℕ} {C : ℝ} (hC : 1 ≤ C)
    (hn : 3 ≤ n) (hlog : 2 * (4 * C + 1) ≤ Real.log n)
    (H₀ : SimpleGraph (Fin n)) (hH₀ : (H₀.edgeSet.ncard : ℝ) ≤ C * n) :
    ∃ (D : ℕ) (T : Finset (Fin n)),
      1 ≤ D ∧ (D : ℝ) ≤ (6 : ℝ) ^ (4 * C) ∧
      H₀.IsIndepSet (T : Set (Fin n)) ∧
      (∀ u ∈ T, ((H₀.neighborSet u).ncard : ℝ) < 4 * C) ∧
      (n : ℝ) / (Real.log n) ^ D ≤ (#T : ℝ) ∧
      ∀ v : Fin n, v ∉ T →
        (∀ x ∈ T, H₀.Adj v x) ∨
          ((H₀.neighborSet v ∩ (T : Set (Fin n))).ncard : ℝ) <
            (n : ℝ) / (Real.log n) ^ (6 * D) := by
  classical
  obtain ⟨B', hB'ind, hB'deg, hB'card⟩ := card_indep_subset_ge hC H₀ hH₀
  have hB'log : (n : ℝ) / (Real.log n) ^ (6 ^ #(∅ : Finset (Fin n))) ≤ (#B' : ℝ) := by
    simp only [Finset.card_empty, pow_zero, pow_one]
    exact le_trans (div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by linarith) hlog) hB'card
  obtain ⟨ℓ, T, hℓ, hTsub, hTsize, hTprop⟩ :=
    refinement_step_aux hn H₀ B' hB'deg #B' B' ∅ rfl Finset.Subset.rfl
      (by simp) (by simp) hB'log
  refine ⟨6 ^ ℓ, T, Nat.one_le_pow ℓ 6 (by norm_num), ?_, ?_, fun u hu ↦ hB'deg u (hTsub hu),
    hTsize, hTprop⟩
  · have hℓR : (ℓ : ℝ) ≤ 4 * C :=
      (Nat.cast_le.mpr hℓ).trans (Nat.floor_le (by linarith))
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hℓR
  · exact hB'ind.mono (Finset.coe_subset.mpr hTsub)

end Refinement

/-! ### 5. Edge-Coordinate Product Representation of `G(V, p)` -/

section ProductBridge

private abbrev EdgeIdx (V : Type*) := {e : Sym2 V // ¬ e.IsDiag}

private def boolConfigToGraph {V : Type*} (x : EdgeIdx V → Bool) : SimpleGraph V :=
  fromEdgeSet {e : Sym2 V | ∃ h : ¬ e.IsDiag, x ⟨e, h⟩ = true}

private lemma boolConfigToGraph_adj {V : Type*} (x : EdgeIdx V → Bool) {u v : V} :
    (boolConfigToGraph x).Adj u v ↔
      ∃ h : ¬ s(u, v).IsDiag, x ⟨s(u, v), h⟩ = true := by
  simp only [boolConfigToGraph, fromEdgeSet_adj, Set.mem_ofPred_eq, Sym2.mk_isDiag_iff]
  exact ⟨fun ⟨⟨h, hx⟩, _⟩ ↦ ⟨h, hx⟩, fun ⟨h, hx⟩ ↦ ⟨⟨h, hx⟩, h⟩⟩

private lemma boolConfigToGraph_mem_edgeSet {V : Type*} (x : EdgeIdx V → Bool)
    (e : EdgeIdx V) : e.1 ∈ (boolConfigToGraph x).edgeSet ↔ x e = true := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with | _ u v =>
  simp only [mem_edgeSet, boolConfigToGraph_adj]
  exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨he, hx⟩⟩

private noncomputable def graphToBoolConfig {V : Type*} (G : SimpleGraph V) :
    EdgeIdx V → Bool :=
  fun e ↦ by
    classical
    exact decide (e.1 ∈ G.edgeSet)

private lemma graphToBoolConfig_boolConfigToGraph {V : Type*} (x : EdgeIdx V → Bool) :
    graphToBoolConfig (boolConfigToGraph x) = x := by
  classical
  funext e
  simp only [graphToBoolConfig, boolConfigToGraph_mem_edgeSet]
  cases h : x e <;> simp

private lemma boolConfigToGraph_graphToBoolConfig {V : Type*} (G : SimpleGraph V) :
    boolConfigToGraph (graphToBoolConfig G) = G := by
  classical
  ext u v
  rw [boolConfigToGraph_adj]
  simp only [graphToBoolConfig, decide_eq_true_eq, mem_edgeSet]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨G.ne_of_adj h, h⟩⟩

private lemma measurable_boolConfigToGraph {V : Type*} :
    Measurable (boolConfigToGraph (V := V)) := by
  refine measurable_iff_adj.mpr fun u v ↦ ?_
  by_cases huv : u = v
  · subst huv
    have : (fun ω : EdgeIdx V → Bool ↦ (boolConfigToGraph ω).Adj u u) = fun _ ↦ False := by
      ext ω
      simp
    rw [this]
    exact measurable_const
  · have hnd : ¬ s(u, v).IsDiag := by simpa using huv
    have heq : (fun ω : EdgeIdx V → Bool ↦ (boolConfigToGraph ω).Adj u v) =
        (fun b : Bool ↦ b = true) ∘ (fun ω : EdgeIdx V → Bool ↦ ω ⟨s(u, v), hnd⟩) := by
      ext ω
      simp [boolConfigToGraph_adj, hnd]
    rw [heq]
    exact (measurable_of_countable _).comp
      (measurable_pi_apply (⟨s(u, v), hnd⟩ : EdgeIdx V))

private lemma map_pi_bernoulli_eq_binomialRandom {V : Type*} [Fintype V] [DecidableEq V]
    (p : unitInterval) :
    (Measure.pi (fun _ : EdgeIdx V ↦ bernoulliMeasure true false p)).map
        (boolConfigToGraph (V := V)) = G(V, p) := by
  classical
  let μ : EdgeIdx V → Measure Bool := fun _ ↦ bernoulliMeasure true false p
  refine Measure.ext_of_singleton fun G ↦ ?_
  rw [Measure.map_apply measurable_boolConfigToGraph (measurableSet_singleton G)]
  have hpre : boolConfigToGraph ⁻¹' {G} = {graphToBoolConfig G} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h ↦ by rw [← h, graphToBoolConfig_boolConfigToGraph],
      fun h ↦ by rw [h, boolConfigToGraph_graphToBoolConfig]⟩
  rw [hpre, Measure.pi_singleton, binomialRandom_singleton, Nat.card_eq_fintype_card]
  let S : Finset (EdgeIdx V) := Finset.univ.filter (fun e ↦ e.1 ∈ G.edgeSet)
  have hprod : ∏ e : EdgeIdx V, μ e {graphToBoolConfig G e} =
      (∏ _e ∈ S, (toNNReal p : ℝ≥0∞)) * ∏ _e ∈ Sᶜ, (toNNReal (σ p) : ℝ≥0∞) := by
    rw [← Finset.prod_mul_prod_compl S (f := fun e ↦ μ e {graphToBoolConfig G e})]
    congr 1
    · refine Finset.prod_congr rfl fun e he ↦ ?_
      have htrue : graphToBoolConfig G e = true := by
        simp [graphToBoolConfig, (Finset.mem_filter.mp he).2]
      rw [htrue]
      exact bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by simp)
    · refine Finset.prod_congr rfl fun e he ↦ ?_
      have hnotmem : e.1 ∉ G.edgeSet := by simpa [S] using he
      have hfalse : graphToBoolConfig G e = false := by simp [graphToBoolConfig, hnotmem]
      rw [hfalse]
      exact bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton false) (by simp) rfl
  rw [hprod, Finset.prod_const, Finset.prod_const]
  have hScard : #S = G.edgeSet.ncard := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_congr (fun e _ ↦ e.1) (fun e he ↦ (Finset.mem_filter.mp he).2)
      (fun _ _ _ _ h ↦ Subtype.ext h) fun e he ↦
        ⟨⟨e, G.not_isDiag_of_mem_edgeSet he⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩
  have hScompl : #Sᶜ = (Fintype.card V).choose 2 - G.edgeSet.ncard := by
    rw [Finset.card_compl, Sym2.card_subtype_not_diag, hScard]
  rw [hScard, hScompl]

end ProductBridge

/-! ### 6. Switch Count, Bounded Differences, and Dense Host Lemma -/

section DenseHost

private noncomputable def halfUnit : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

private lemma halfUnit_symm : σ halfUnit = halfUnit := by
  ext
  simp [halfUnit, unitInterval.coe_symm_eq]
  norm_num

private lemma halfUnit_coe : (halfUnit : ℝ) = 1 / 2 := rfl

private lemma switchIndicator_prob_ge {n : ℕ} {C : ℝ}
    (H₀ : SimpleGraph (Fin n)) (π : Equiv.Perm (Fin n))
    {u v : Fin n} (huv : u ≠ v) (hnotadj : ¬ H₀.Adj u v)
    (hu : ((H₀.neighborSet u).ncard : ℝ) < 4 * C)
    (hv : ((H₀.neighborSet v).ncard : ℝ) < 4 * C) :
    (2 : ℝ) ^ (-8 * C) ≤
      (G(Fin n, halfUnit)).real {G : SimpleGraph (Fin n) | IsPiSwitch H₀ G π (π u) (π v)} := by
  classical
  have hdu : (H₀.degree u : ℝ) < 4 * C := by
    rwa [← card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, coe_neighborFinset]
  have hdv : (H₀.degree v : ℝ) < 4 * C := by
    rwa [← card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, coe_neighborFinset]
  let E₁ : Finset (Sym2 (Fin n)) :=
    (H₀.neighborFinset u \ H₀.neighborFinset v).image (fun w ↦ s(π v, π w))
  let E₂ : Finset (Sym2 (Fin n)) :=
    (H₀.neighborFinset v \ H₀.neighborFinset u).image (fun w ↦ s(π u, π w))
  let E : Finset (Sym2 (Fin n)) := E₁ ∪ E₂
  let K : SimpleGraph (Fin n) := fromEdgeSet (E : Set (Sym2 (Fin n)))
  have hE_nodiag : ∀ e ∈ E, ¬ e.IsDiag := by
    intro e he
    rcases Finset.mem_union.mp he with he₁ | he₂
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp he₁
      have hwu : H₀.Adj u w := (mem_neighborFinset H₀ u w).mp (Finset.mem_sdiff.mp hw).1
      have hvw : v ≠ w := fun h ↦ hnotadj (h ▸ hwu)
      simp [hvw]
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp he₂
      have hwv : H₀.Adj v w := (mem_neighborFinset H₀ v w).mp (Finset.mem_sdiff.mp hw).1
      have huw : u ≠ w := fun h ↦ hnotadj (h ▸ hwv).symm
      simp [huw]
  have hK_sub : {G : SimpleGraph (Fin n) | K ≤ G} ⊆
      {G : SimpleGraph (Fin n) | IsPiSwitch H₀ G π (π u) (π v)} := by
    intro G hKG
    refine ⟨π.injective.ne huv, ?_, ?_⟩
    · intro w h1 h2
      rw [π.symm_apply_apply] at h1 h2
      have hwmem : w ∈ H₀.neighborFinset u \ H₀.neighborFinset v :=
        Finset.mem_sdiff.mpr ⟨(mem_neighborFinset H₀ u w).mpr h1,
          fun h ↦ h2 ((mem_neighborFinset H₀ v w).mp h)⟩
      have hemem : s(π v, π w) ∈ E :=
        Finset.mem_union_left _ (Finset.mem_image.mpr ⟨w, hwmem, rfl⟩)
      have hne : π v ≠ π w := by simpa [Sym2.mk_isDiag_iff] using hE_nodiag _ hemem
      exact hKG (by simp [K, fromEdgeSet_adj, hemem, hne])
    · intro w h1 h2
      rw [π.symm_apply_apply] at h1 h2
      have hwmem : w ∈ H₀.neighborFinset v \ H₀.neighborFinset u :=
        Finset.mem_sdiff.mpr ⟨(mem_neighborFinset H₀ v w).mpr h1,
          fun h ↦ h2 ((mem_neighborFinset H₀ u w).mp h)⟩
      have hemem : s(π u, π w) ∈ E :=
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w, hwmem, rfl⟩)
      have hne : π u ≠ π w := by simpa [Sym2.mk_isDiag_iff] using hE_nodiag _ hemem
      exact hKG (by simp [K, fromEdgeSet_adj, hemem, hne])
  have hK_card : (K.edgeSet.ncard : ℝ) ≤ 8 * C := by
    have hE_disj : Disjoint (E : Set (Sym2 (Fin n))) Sym2.diagSet :=
      Set.disjoint_left.mpr fun e he ↦ hE_nodiag e he
    have hKedge : K.edgeSet.ncard = #E := by
      rw [edgeSet_fromEdgeSet, hE_disj.sdiff_eq_left, Set.ncard_coe_finset]
    have hEle : #E ≤ H₀.degree u + H₀.degree v := by
      calc
        #E ≤ #E₁ + #E₂ := Finset.card_union_le _ _
        _ ≤ #(H₀.neighborFinset u \ H₀.neighborFinset v) +
            #(H₀.neighborFinset v \ H₀.neighborFinset u) :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ ≤ #(H₀.neighborFinset u) + #(H₀.neighborFinset v) :=
          Nat.add_le_add (Finset.card_le_card Finset.sdiff_subset)
            (Finset.card_le_card Finset.sdiff_subset)
        _ = H₀.degree u + H₀.degree v := by simp_rw [card_neighborFinset_eq_degree]
    have hEleR : (#E : ℝ) ≤ (H₀.degree u : ℝ) + (H₀.degree v : ℝ) := by exact_mod_cast hEle
    rw [hKedge]
    linarith
  have hprob_K : (G(Fin n, halfUnit)).real {G : SimpleGraph (Fin n) | K ≤ G} =
      (1 / 2 : ℝ) ^ K.edgeSet.ncard := by
    rw [binomialRandom_real_le halfUnit (Set.toFinite _), halfUnit_coe]
  have hpow : (2 : ℝ) ^ (-8 * C) ≤ (1 / 2 : ℝ) ^ K.edgeSet.ncard := by
    have h12 : (1 / 2 : ℝ) ^ K.edgeSet.ncard = (2 : ℝ) ^ (-(K.edgeSet.ncard : ℝ)) := by
      rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
    rw [h12]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  exact (hpow.trans_eq hprob_K.symm).trans (measureReal_mono hK_sub)

private noncomputable def switchCount {n : ℕ} (H₀ : SimpleGraph (Fin n)) (π : Equiv.Perm (Fin n))
    (T : Finset (Fin n)) (G : SimpleGraph (Fin n)) : ℝ := by
  classical
  exact ∑ p ∈ T.offDiag, if IsPiSwitch H₀ G π (π p.1) (π p.2) then (1 : ℝ) else 0

private lemma switchCount_eq_zero_of_no_switch {n : ℕ} (H₀ : SimpleGraph (Fin n))
    (π : Equiv.Perm (Fin n)) (T : Finset (Fin n)) {G : SimpleGraph (Fin n)}
    (hno : ¬ ∃ u v : Fin n, IsPiSwitch H₀ G π u v) :
    switchCount H₀ π T G = 0 := by
  classical
  simp only [switchCount]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  exact ite_eq_right fun h ↦ absurd ⟨π p.1, π p.2, h⟩ hno

private lemma integral_switchCount_ge {n : ℕ} {C : ℝ}
    (H₀ : SimpleGraph (Fin n)) (π : Equiv.Perm (Fin n)) (T : Finset (Fin n))
    (hTind : H₀.IsIndepSet (T : Set (Fin n)))
    (hTdeg : ∀ u ∈ T, ((H₀.neighborSet u).ncard : ℝ) < 4 * C) :
    (2 : ℝ) ^ (-8 * C) * (#T.offDiag : ℝ) ≤
      ∫ G, switchCount H₀ π T G ∂G(Fin n, halfUnit) := by
  classical
  have hsum : ∫ G, switchCount H₀ π T G ∂G(Fin n, halfUnit) =
      ∑ p ∈ T.offDiag,
        ∫ G, (if IsPiSwitch H₀ G π (π p.1) (π p.2) then (1 : ℝ) else 0) ∂G(Fin n, halfUnit) := by
    simp only [switchCount]
    exact integral_finsetSum _ fun _ _ ↦ Integrable.of_finite
  rw [hsum]
  calc
    (2 : ℝ) ^ (-8 * C) * (#T.offDiag : ℝ) = ∑ _p ∈ T.offDiag, (2 : ℝ) ^ (-8 * C) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ p ∈ T.offDiag,
          ∫ G, (if IsPiSwitch H₀ G π (π p.1) (π p.2) then (1 : ℝ) else 0) ∂G(Fin n, halfUnit) := by
      refine Finset.sum_le_sum fun p hp ↦ ?_
      have hp1 : p.1 ∈ T := (Finset.mem_offDiag.mp hp).1
      have hp2 : p.2 ∈ T := (Finset.mem_offDiag.mp hp).2.1
      have hpne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
      have hnotadj : ¬ H₀.Adj p.1 p.2 := hTind hp1 hp2 hpne
      have hind_eq : (fun G : SimpleGraph (Fin n) ↦
            if IsPiSwitch H₀ G π (π p.1) (π p.2) then (1 : ℝ) else 0) =
          Set.indicator {G | IsPiSwitch H₀ G π (π p.1) (π p.2)} (fun _ ↦ (1 : ℝ)) := by
        ext G
        simp [Set.indicator]
      rw [hind_eq, integral_indicator_const _ (Set.toFinite _).measurableSet, smul_eq_mul, mul_one]
      exact switchIndicator_prob_ge H₀ π hpne hnotadj (hTdeg p.1 hp1) (hTdeg p.2 hp2)

private noncomputable def switchDiffBound {n : ℕ} (H₀ : SimpleGraph (Fin n))
    (π : Equiv.Perm (Fin n)) (T : Finset (Fin n)) (e : EdgeIdx (Fin n)) : ℝ := by
  classical
  exact if h : ∃ u ∈ T, ∃ w ∉ T, ¬ (∀ x ∈ T, H₀.Adj w x) ∧ e.1 = s(π u, π w) then
    2 * ((H₀.neighborSet (Classical.choose (Classical.choose_spec h).2) ∩ (T : Set (Fin n))).ncard :
      ℝ)
  else 0

private lemma switchDiffBound_eq_of_mem {n : ℕ} (H₀ : SimpleGraph (Fin n))
    (π : Equiv.Perm (Fin n)) (T : Finset (Fin n)) {u w : Fin n}
    (hu : u ∈ T) (hw : w ∉ T) (hnotall : ¬ (∀ x ∈ T, H₀.Adj w x))
    (hnd : ¬ s(π u, π w).IsDiag) :
    switchDiffBound H₀ π T ⟨s(π u, π w), hnd⟩ =
      2 * ((H₀.neighborSet w ∩ (T : Set (Fin n))).ncard : ℝ) := by
  classical
  have hex : ∃ u' ∈ T, ∃ w' ∉ T, ¬ (∀ x ∈ T, H₀.Adj w' x) ∧ s(π u, π w) = s(π u', π w') :=
    ⟨u, hu, w, hw, hnotall, rfl⟩
  simp only [switchDiffBound, dite_eq_left hex]
  have hwspec := Classical.choose_spec (Classical.choose_spec hex).2
  have hw_eq : Classical.choose (Classical.choose_spec hex).2 = w := by
    rcases Sym2.eq_iff.mp hwspec.2.2 with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact (π.injective h2).symm
    · exact absurd (π.injective h1 ▸ hu) hwspec.1
  rw [hw_eq]

private lemma switchDiffBound_nonneg {n : ℕ} (H₀ : SimpleGraph (Fin n))
    (π : Equiv.Perm (Fin n)) (T : Finset (Fin n)) (e : EdgeIdx (Fin n)) :
    0 ≤ switchDiffBound H₀ π T e := by
  classical
  simp only [switchDiffBound]
  split_ifs <;> positivity

private lemma abs_switchCount_sub_le_card_diff {n : ℕ} (H₀ : SimpleGraph (Fin n))
    (π : Equiv.Perm (Fin n)) (T : Finset (Fin n)) (G G' : SimpleGraph (Fin n))
    (D : Finset (Fin n × Fin n)) (hDsub : D ⊆ T.offDiag)
    (hDmem : ∀ p ∈ T.offDiag,
      (IsPiSwitch H₀ G π (π p.1) (π p.2) ↔ ¬ IsPiSwitch H₀ G' π (π p.1) (π p.2)) → p ∈ D) :
    |switchCount H₀ π T G - switchCount H₀ π T G'| ≤ (#D : ℝ) := by
  classical
  simp only [switchCount, ← Finset.sum_sub_distrib]
  calc
    |∑ p ∈ T.offDiag, ((if IsPiSwitch H₀ G π (π p.1) (π p.2) then (1 : ℝ) else 0) -
        (if IsPiSwitch H₀ G' π (π p.1) (π p.2) then (1 : ℝ) else 0))|
      ≤ ∑ p ∈ T.offDiag, |(if IsPiSwitch H₀ G π (π p.1) (π p.2) then (1 : ℝ) else 0) -
          (if IsPiSwitch H₀ G' π (π p.1) (π p.2) then (1 : ℝ) else 0)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ T.offDiag, (if p ∈ D then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        by_cases hpD : p ∈ D
        · rw [ite_eq_left hpD]
          split_ifs <;> norm_num
        · rw [ite_eq_right hpD]
          have heq : IsPiSwitch H₀ G π (π p.1) (π p.2) ↔ IsPiSwitch H₀ G' π (π p.1) (π p.2) := by
            by_cases h1 : IsPiSwitch H₀ G π (π p.1) (π p.2) <;>
              by_cases h2 : IsPiSwitch H₀ G' π (π p.1) (π p.2)
            · simp [h1, h2]
            · exact absurd (hDmem p hp (by simp [h1, h2])) hpD
            · exact absurd (hDmem p hp (by simp [h1, h2])) hpD
            · simp [h1, h2]
          simp [heq]
    _ = (#D : ℝ) := by
        rw [Finset.sum_boole]
        congr 1
        rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hDsub]

private lemma switchCount_hasBoundedDifferences {n : ℕ} (H₀ : SimpleGraph (Fin n))
    (π : Equiv.Perm (Fin n)) (T : Finset (Fin n)) (hTind : H₀.IsIndepSet (T : Set (Fin n))) :
    HasBoundedDifferences
      (fun x : EdgeIdx (Fin n) → Bool ↦ switchCount H₀ π T (boolConfigToGraph x))
      (switchDiffBound H₀ π T) := by
  classical
  rw [hasBoundedDifferences_iff]
  intro e x x' hxx'
  let G := boolConfigToGraph x
  let G' := boolConfigToGraph x'
  have hadj_eq : ∀ {a b : Fin n}, s(a, b) ≠ e.1 → (G.Adj a b ↔ G'.Adj a b) := by
    intro a b hne
    simp only [G, G', boolConfigToGraph_adj]
    refine ⟨fun ⟨hnd, hx⟩ ↦ ⟨hnd, ?_⟩, fun ⟨hnd, hx'⟩ ↦ ⟨hnd, ?_⟩⟩
    · rwa [← hxx' ⟨s(a, b), hnd⟩ (fun h ↦ hne (congrArg Subtype.val h))]
    · rwa [hxx' ⟨s(a, b), hnd⟩ (fun h ↦ hne (congrArg Subtype.val h))]
  rcases e with ⟨e₀, he₀⟩
  induction e₀ using Sym2.ind with | _ a b =>
  let p₁ : Fin n := π.symm a
  let p₂ : Fin n := π.symm b
  have he_eq : s(a, b) = s(π p₁, π p₂) := by simp [p₁, p₂]
  let D : Finset (Fin n × Fin n) :=
    T.offDiag.filter (fun p ↦
      IsPiSwitch H₀ G π (π p.1) (π p.2) ↔ ¬ IsPiSwitch H₀ G' π (π p.1) (π p.2))
  have hD_imp_mem : ∀ p ∈ D,
      (∃ w : Fin n, H₀.Adj p.1 w ∧ ¬ H₀.Adj p.2 w ∧ s(π p.2, π w) = s(π p₁, π p₂)) ∨
        (∃ w : Fin n, H₀.Adj p.2 w ∧ ¬ H₀.Adj p.1 w ∧ s(π p.1, π w) = s(π p₁, π p₂)) := by
    intro p hpD
    have hiff := (Finset.mem_filter.mp hpD).2
    rw [← he_eq]
    by_contra hno
    push Not at hno
    have heqv : IsPiSwitch H₀ G π (π p.1) (π p.2) ↔ IsPiSwitch H₀ G' π (π p.1) (π p.2) := by
      simp only [isPiSwitch_def, π.symm_apply_apply]
      refine and_congr_right fun _ ↦ and_congr ?_ ?_
      · exact forall_congr' fun w ↦ imp_congr_right fun h1 ↦ imp_congr_right fun h2 ↦
          hadj_eq (hno.1 w h1 h2)
      · exact forall_congr' fun w ↦ imp_congr_right fun h1 ↦ imp_congr_right fun h2 ↦
          hadj_eq (hno.2 w h1 h2)
    tauto
  have hcross : ∀ {u w : Fin n}, u ∈ T → w ∉ T → s(π u, π w) = s(π p₁, π p₂) →
      (#D : ℝ) ≤ switchDiffBound H₀ π T ⟨s(a, b), he₀⟩ := by
    intro u w hu hw hsym
    have hsym_ab : s(a, b) = s(π u, π w) := he_eq.trans hsym.symm
    by_cases hall : ∀ x ∈ T, H₀.Adj w x
    · have hDempty : D = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hpD ↦ by
        have hp1 : p.1 ∈ T := (Finset.mem_offDiag.mp (Finset.mem_filter.mp hpD).1).1
        have hp2 : p.2 ∈ T := (Finset.mem_offDiag.mp (Finset.mem_filter.mp hpD).1).2.1
        rcases hD_imp_mem p hpD with ⟨w', _, h2, h3⟩ | ⟨w', _, h2, h3⟩
        · rcases Sym2.eq_iff.mp (h3.trans hsym.symm) with ⟨_, hww'⟩ | ⟨hpu, _⟩
          · exact h2 ((π.injective hww') ▸ (hall p.2 hp2).symm)
          · exact hw (π.injective hpu ▸ hp2)
        · rcases Sym2.eq_iff.mp (h3.trans hsym.symm) with ⟨_, hww'⟩ | ⟨hpu, _⟩
          · exact h2 ((π.injective hww') ▸ (hall p.1 hp1).symm)
          · exact hw (π.injective hpu ▸ hp1)
      rw [hDempty, Finset.card_empty, Nat.cast_zero]
      exact switchDiffBound_nonneg H₀ π T _
    · have hDsub : D ⊆ ((H₀.neighborFinset w ∩ T).image (fun v ↦ (v, u))) ∪
          ((H₀.neighborFinset w ∩ T).image (fun v ↦ (u, v))) := fun p hpD ↦ by
        have hp1 : p.1 ∈ T := (Finset.mem_offDiag.mp (Finset.mem_filter.mp hpD).1).1
        have hp2 : p.2 ∈ T := (Finset.mem_offDiag.mp (Finset.mem_filter.mp hpD).1).2.1
        rcases hD_imp_mem p hpD with ⟨w', h1, _, h3⟩ | ⟨w', h1, _, h3⟩
        · rcases Sym2.eq_iff.mp (h3.trans hsym.symm) with ⟨hp2u, hww'⟩ | ⟨hp2w, _⟩
          · refine Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨p.1, Finset.mem_inter.mpr
                ⟨(mem_neighborFinset H₀ w p.1).mpr ((π.injective hww') ▸ h1).symm, hp1⟩,
                by ext <;> simp [π.injective hp2u]⟩)
          · exact absurd (π.injective hp2w ▸ hp2) hw
        · rcases Sym2.eq_iff.mp (h3.trans hsym.symm) with ⟨hp1u, hww'⟩ | ⟨hp1w, _⟩
          · refine Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨p.2, Finset.mem_inter.mpr
                ⟨(mem_neighborFinset H₀ w p.2).mpr ((π.injective hww') ▸ h1).symm, hp2⟩,
                by ext <;> simp [π.injective hp1u]⟩)
          · exact absurd (π.injective hp1w ▸ hp1) hw
      have hcard_le : #D ≤ 2 * #(H₀.neighborFinset w ∩ T) := by
        calc
          #D ≤ #((H₀.neighborFinset w ∩ T).image (fun v ↦ (v, u))) +
                #((H₀.neighborFinset w ∩ T).image (fun v ↦ (u, v))) :=
            (Finset.card_le_card hDsub).trans (Finset.card_union_le _ _)
          _ ≤ #(H₀.neighborFinset w ∩ T) + #(H₀.neighborFinset w ∩ T) :=
            Nat.add_le_add Finset.card_image_le Finset.card_image_le
          _ = 2 * #(H₀.neighborFinset w ∩ T) := by ring
      have hnd' : ¬ s(π u, π w).IsDiag := by rwa [← hsym_ab]
      rw [show (⟨s(a, b), he₀⟩ : EdgeIdx (Fin n)) = ⟨s(π u, π w), hnd'⟩ from Subtype.ext hsym_ab,
        switchDiffBound_eq_of_mem H₀ π T hu hw hall hnd',
        ← coe_neighborFinset, ← Finset.coe_inter, Set.ncard_coe_finset]
      exact_mod_cast hcard_le
  refine (abs_switchCount_sub_le_card_diff H₀ π T G G' D
    (Finset.filter_subset _ T.offDiag) fun p hp hiff ↦ Finset.mem_filter.mpr ⟨hp, hiff⟩).trans ?_
  by_cases hp1T : p₁ ∈ T
  · by_cases hp2T : p₂ ∈ T
    · have hDempty : D = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hpD ↦ by
        have hp1 : p.1 ∈ T := (Finset.mem_offDiag.mp (Finset.mem_filter.mp hpD).1).1
        have hp2 : p.2 ∈ T := (Finset.mem_offDiag.mp (Finset.mem_filter.mp hpD).1).2.1
        rcases hD_imp_mem p hpD with ⟨w', h1, _, h3⟩ | ⟨w', h1, _, h3⟩
        · have hw'notT : w' ∉ T := fun hw'T ↦ hTind hp1 hw'T (H₀.ne_of_adj h1) h1
          rcases Sym2.eq_iff.mp h3 with ⟨_, h⟩ | ⟨_, h⟩
          · exact hw'notT (π.injective h ▸ hp2T)
          · exact hw'notT (π.injective h ▸ hp1T)
        · have hw'notT : w' ∉ T := fun hw'T ↦ hTind hp2 hw'T (H₀.ne_of_adj h1) h1
          rcases Sym2.eq_iff.mp h3 with ⟨_, h⟩ | ⟨_, h⟩
          · exact hw'notT (π.injective h ▸ hp2T)
          · exact hw'notT (π.injective h ▸ hp1T)
      rw [hDempty, Finset.card_empty, Nat.cast_zero]
      exact switchDiffBound_nonneg H₀ π T _
    · exact hcross hp1T hp2T rfl
  · by_cases hp2T : p₂ ∈ T
    · exact hcross hp2T hp1T Sym2.eq_swap
    · have hDempty : D = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hpD ↦ by
        have hp1 : p.1 ∈ T := (Finset.mem_offDiag.mp (Finset.mem_filter.mp hpD).1).1
        have hp2 : p.2 ∈ T := (Finset.mem_offDiag.mp (Finset.mem_filter.mp hpD).1).2.1
        rcases hD_imp_mem p hpD with ⟨_, _, _, h3⟩ | ⟨_, _, _, h3⟩
        · rcases Sym2.eq_iff.mp h3 with ⟨h, _⟩ | ⟨h, _⟩
          · exact hp1T (π.injective h ▸ hp2)
          · exact hp2T (π.injective h ▸ hp2)
        · rcases Sym2.eq_iff.mp h3 with ⟨h, _⟩ | ⟨h, _⟩
          · exact hp1T (π.injective h ▸ hp1)
          · exact hp2T (π.injective h ▸ hp1)
      rw [hDempty, Finset.card_empty, Nat.cast_zero]
      exact switchDiffBound_nonneg H₀ π T _

private lemma sum_sq_switchDiffBound_le {n D : ℕ} {C : ℝ}
    (hn : 3 ≤ n) (H₀ : SimpleGraph (Fin n)) (hH₀ : (H₀.edgeSet.ncard : ℝ) ≤ C * n)
    (π : Equiv.Perm (Fin n)) (T : Finset (Fin n))
    (hTprop : ∀ v : Fin n, v ∉ T →
      (∀ x ∈ T, H₀.Adj v x) ∨
        ((H₀.neighborSet v ∩ (T : Set (Fin n))).ncard : ℝ) <
          (n : ℝ) / (Real.log n) ^ (6 * D)) :
    ∑ e : EdgeIdx (Fin n), switchDiffBound H₀ π T e ^ 2 ≤
      8 * C * (n : ℝ) ^ 3 / (Real.log n) ^ (6 * D) := by
  classical
  let R : Finset (Fin n) :=
    Finset.univ.filter (fun w ↦ w ∉ T ∧ ¬ (∀ x ∈ T, H₀.Adj w x))
  let S : Finset (EdgeIdx (Fin n)) :=
    Finset.univ.filter (fun e ↦
      ∃ u ∈ T, ∃ w ∉ T, ¬ (∀ x ∈ T, H₀.Adj w x) ∧ e.1 = s(π u, π w))
  have hzero : ∑ e : EdgeIdx (Fin n), switchDiffBound H₀ π T e ^ 2 =
      ∑ e ∈ S, switchDiffBound H₀ π T e ^ 2 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun e _ heS ↦ ?_
    have hnot : ¬ (∃ u ∈ T, ∃ w ∉ T, ¬ (∀ x ∈ T, H₀.Adj w x) ∧ e.1 = s(π u, π w)) := by
      simpa [S] using heS
    rw [show switchDiffBound H₀ π T e = 0 by simp only [switchDiffBound, dite_eq_right hnot]]
    norm_num
  let φ : {p : Fin n × Fin n // p ∈ T ×ˢ R} → EdgeIdx (Fin n) := fun p ↦
    ⟨s(π p.1.1, π p.1.2), by
      have hp1 : p.1.1 ∈ T := (Finset.mem_product.mp p.2).1
      have hp2 : p.1.2 ∉ T := (Finset.mem_filter.mp (Finset.mem_product.mp p.2).2).2.1
      have hne : p.1.1 ≠ p.1.2 := fun h ↦ hp2 (h ▸ hp1)
      simp [hne]⟩
  have hφ_inj : Function.Injective φ := by
    rintro ⟨⟨u₁, w₁⟩, h₁⟩ ⟨⟨u₂, w₂⟩, h₂⟩ heq
    have hu₁ : u₁ ∈ T := (Finset.mem_product.mp h₁).1
    have hw₂ : w₂ ∉ T := (Finset.mem_filter.mp (Finset.mem_product.mp h₂).2).2.1
    apply Subtype.ext
    rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext (π.injective h1) (π.injective h2)
    · have huw : u₁ = w₂ := π.injective h1
      exact absurd (huw ▸ hu₁) hw₂
  have hS_eq : S = (T ×ˢ R).attach.image φ := by
    ext e
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, Subtype.exists]
    constructor
    · rintro ⟨u, hu, w, hw, hnotall, heq⟩
      have hmem : (u, w) ∈ T ×ˢ R :=
        Finset.mem_product.mpr ⟨hu, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw, hnotall⟩⟩
      exact ⟨(u, w), hmem, Subtype.ext heq.symm⟩
    · rintro ⟨⟨u, w⟩, hmem, rfl⟩
      have hu : u ∈ T := (Finset.mem_product.mp hmem).1
      have hwR := (Finset.mem_filter.mp (Finset.mem_product.mp hmem).2).2
      exact ⟨u, hu, w, hwR.1, hwR.2, rfl⟩
  have hsum_eq : ∑ e ∈ S, switchDiffBound H₀ π T e ^ 2 =
      ∑ p ∈ T ×ˢ R, (2 * ((H₀.neighborSet p.2 ∩ (T : Set (Fin n))).ncard : ℝ)) ^ 2 := by
    rw [hS_eq, Finset.sum_image (fun a _ b _ h ↦ hφ_inj h)]
    have hinner : ∑ p ∈ (T ×ˢ R).attach, switchDiffBound H₀ π T (φ p) ^ 2 =
        ∑ p ∈ (T ×ˢ R).attach,
          (2 * ((H₀.neighborSet p.1.2 ∩ (T : Set (Fin n))).ncard : ℝ)) ^ 2 := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hu : p.1.1 ∈ T := (Finset.mem_product.mp p.2).1
      have hwR := (Finset.mem_filter.mp (Finset.mem_product.mp p.2).2).2
      have hnd : ¬ s(π p.1.1, π p.1.2).IsDiag := (φ p).2
      change switchDiffBound H₀ π T ⟨s(π p.1.1, π p.1.2), hnd⟩ ^ 2 = _
      rw [switchDiffBound_eq_of_mem H₀ π T hu hwR.1 hwR.2 hnd]
    rw [hinner, Finset.sum_attach (T ×ˢ R)
      (fun p ↦ (2 * ((H₀.neighborSet p.2 ∩ (T : Set (Fin n))).ncard : ℝ)) ^ 2)]
  have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hR_sum_deg : ∑ w ∈ R, ((H₀.neighborSet w ∩ (T : Set (Fin n))).ncard : ℝ) ≤ 2 * C * n := by
    have hhsR : (∑ w : Fin n, (H₀.degree w : ℝ)) = 2 * (#H₀.edgeFinset : ℝ) := by
      exact_mod_cast H₀.sum_degrees_eq_twice_card_edges
    have hedge : (#H₀.edgeFinset : ℝ) = (H₀.edgeSet.ncard : ℝ) := by
      congr 1
      rw [← Set.ncard_coe_finset, coe_edgeFinset]
    calc
      ∑ w ∈ R, ((H₀.neighborSet w ∩ (T : Set (Fin n))).ncard : ℝ)
        ≤ ∑ w ∈ R, (H₀.degree w : ℝ) := by
          refine Finset.sum_le_sum fun w _ ↦ ?_
          have hsub : (H₀.neighborSet w ∩ (T : Set (Fin n))).ncard ≤ H₀.degree w := by
            rw [← card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, coe_neighborFinset]
            exact Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)
          exact_mod_cast hsub
      _ ≤ ∑ w : Fin n, (H₀.degree w : ℝ) :=
          Finset.sum_le_univ_sum_of_nonneg fun w ↦ Nat.cast_nonneg _
      _ = 2 * (H₀.edgeSet.ncard : ℝ) := by rw [hhsR, hedge]
      _ ≤ 2 * C * n := by linarith
  have hR_sum_sq : ∑ w ∈ R, ((H₀.neighborSet w ∩ (T : Set (Fin n))).ncard : ℝ) ^ 2 ≤
      2 * C * (n : ℝ) ^ 2 / (Real.log n) ^ (6 * D) := by
    calc
      ∑ w ∈ R, ((H₀.neighborSet w ∩ (T : Set (Fin n))).ncard : ℝ) ^ 2
        ≤ ∑ w ∈ R, ((n : ℝ) / (Real.log n) ^ (6 * D)) *
            ((H₀.neighborSet w ∩ (T : Set (Fin n))).ncard : ℝ) := by
          refine Finset.sum_le_sum fun w hw ↦ ?_
          have hwR := (Finset.mem_filter.mp hw).2
          have hlt := (hTprop w hwR.1).resolve_left hwR.2
          rw [sq]
          exact mul_le_mul_of_nonneg_right hlt.le (Nat.cast_nonneg _)
      _ = ((n : ℝ) / (Real.log n) ^ (6 * D)) *
            ∑ w ∈ R, ((H₀.neighborSet w ∩ (T : Set (Fin n))).ncard : ℝ) := by
          rw [Finset.mul_sum]
      _ ≤ ((n : ℝ) / (Real.log n) ^ (6 * D)) * (2 * C * n) :=
          mul_le_mul_of_nonneg_left hR_sum_deg (by positivity)
      _ = 2 * C * (n : ℝ) ^ 2 / (Real.log n) ^ (6 * D) := by ring
  have hT_le_n : (#T : ℝ) ≤ (n : ℝ) := by
    have : #T ≤ Fintype.card (Fin n) := Finset.card_le_univ T
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  rw [hzero, hsum_eq, Finset.sum_product]
  calc
    ∑ _u ∈ T, ∑ w ∈ R, (2 * ((H₀.neighborSet w ∩ (T : Set (Fin n))).ncard : ℝ)) ^ 2
      = (#T : ℝ) * (4 * ∑ w ∈ R, ((H₀.neighborSet w ∩ (T : Set (Fin n))).ncard : ℝ) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        ring
    _ ≤ (n : ℝ) * (4 * (2 * C * (n : ℝ) ^ 2 / (Real.log n) ^ (6 * D))) := by
        refine mul_le_mul hT_le_n
          (mul_le_mul_of_nonneg_left hR_sum_sq (by norm_num))
          (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
          (Nat.cast_nonneg n)
    _ = 8 * C * (n : ℝ) ^ 3 / (Real.log n) ^ (6 * D) := by ring

private lemma prob_no_piSwitch_le_exp {n : ℕ} {C : ℝ} (hC : 1 ≤ C)
    (hn : 3 ≤ n) (hlog1 : 2 * (4 * C + 1) ≤ Real.log n)
    (hT2 : 2 * (Real.log n) ^ (⌊(6 : ℝ) ^ (4 * C)⌋₊) ≤ (n : ℝ))
    (hlog_big : C * (2 : ℝ) ^ (16 * C + 4) ≤ Real.log n)
    (H₀ : SimpleGraph (Fin n)) (hH₀ : (H₀.edgeSet.ncard : ℝ) ≤ C * n)
    (π : Equiv.Perm (Fin n)) :
    (G(Fin n, halfUnit)).real {G : SimpleGraph (Fin n) | ¬ ∃ u v : Fin n, IsPiSwitch H₀ G π u v} ≤
      Real.exp (-(n : ℝ) * Real.log n) := by
  classical
  obtain ⟨D, T, hD1, hDle, hTind, hTdeg, hTsize, hTprop⟩ :=
    exists_indep_subset_common_or_small hC hn hlog1 H₀ hH₀
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hT_ge2 : (2 : ℝ) ≤ (#T : ℝ) := by
    have hpow_le : (Real.log (n : ℝ)) ^ D ≤ (Real.log (n : ℝ)) ^ (⌊(6 : ℝ) ^ (4 * C)⌋₊) :=
      pow_le_pow_right₀ hlog_ge1 (Nat.le_floor hDle)
    have h1 : (2 : ℝ) ≤ (n : ℝ) / (Real.log (n : ℝ)) ^ D := by
      rw [le_div_iff₀ (pow_pos hlog_pos D)]
      exact (mul_le_mul_of_nonneg_left hpow_le (by norm_num)).trans hT2
    exact h1.trans hTsize
  have hoff_ge : (n : ℝ) ^ 2 / (2 * (Real.log n) ^ (2 * D)) ≤ (#T.offDiag : ℝ) := by
    have hcard_off : (#T.offDiag : ℝ) = (#T : ℝ) * (#T : ℝ) - (#T : ℝ) := by
      rw [Finset.offDiag_card, Nat.cast_sub (Nat.le_mul_self #T), Nat.cast_mul]
    have hhalf : (#T : ℝ) ^ 2 / 2 ≤ (#T.offDiag : ℝ) := by rw [hcard_off]; nlinarith
    have hsq : ((n : ℝ) / (Real.log n) ^ D) ^ 2 ≤ (#T : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hTsize 2
    have hdiv : ((n : ℝ) / (Real.log n) ^ D) ^ 2 / 2 =
        (n : ℝ) ^ 2 / (2 * (Real.log n) ^ (2 * D)) := by
      rw [div_pow, ← pow_mul, mul_comm D 2, div_div, mul_comm ((Real.log n) ^ (2 * D)) 2]
    rw [← hdiv]
    exact (div_le_div_of_nonneg_right hsq (by norm_num)).trans hhalf
  set E : ℝ := ∫ G, switchCount H₀ π T G ∂G(Fin n, halfUnit)
  have hE_ge : (2 : ℝ) ^ (-8 * C) * ((n : ℝ) ^ 2 / (2 * (Real.log n) ^ (2 * D))) ≤ E :=
    (mul_le_mul_of_nonneg_left hoff_ge (by positivity)).trans
      (integral_switchCount_ge H₀ π T hTind hTdeg)
  have hE_pos : 0 < E := lt_of_lt_of_le (by positivity) hE_ge
  let μ : EdgeIdx (Fin n) → Measure Bool := fun _ ↦ bernoulliMeasure true false halfUnit
  let f : (EdgeIdx (Fin n) → Bool) → ℝ := fun x ↦ switchCount H₀ π T (boolConfigToGraph x)
  have hf_meas : Measurable f := measurable_of_finite f
  have hlaw : (Measure.pi μ).map (boolConfigToGraph (V := Fin n)) = G(Fin n, halfUnit) :=
    map_pi_bernoulli_eq_binomialRandom halfUnit
  have hEf : ∫ x, f x ∂Measure.pi μ = E := by
    rw [show E = ∫ G, switchCount H₀ π T G ∂G(Fin n, halfUnit) from rfl, ← hlaw,
      integral_map measurable_boolConfigToGraph.aemeasurable
        (measurable_of_finite _).aestronglyMeasurable]
  have hbd : HasBoundedDifferences f (switchDiffBound H₀ π T) :=
    switchCount_hasBoundedDifferences H₀ π T hTind
  have hsub_ev : {G : SimpleGraph (Fin n) | ¬ ∃ u v : Fin n, IsPiSwitch H₀ G π u v} ⊆
      {G : SimpleGraph (Fin n) | switchCount H₀ π T G ≤ 0} := fun G hG ↦ by
    rw [Set.mem_ofPred_eq, switchCount_eq_zero_of_no_switch H₀ π T hG]
  have hprob_le : (G(Fin n, halfUnit)).real
        {G : SimpleGraph (Fin n) | ¬ ∃ u v : Fin n, IsPiSwitch H₀ G π u v} ≤
      (Measure.pi μ).real {x | f x ≤ (∫ y, f y ∂Measure.pi μ) - E} := by
    calc
      (G(Fin n, halfUnit)).real
          {G : SimpleGraph (Fin n) | ¬ ∃ u v : Fin n, IsPiSwitch H₀ G π u v}
        ≤ (G(Fin n, halfUnit)).real {G : SimpleGraph (Fin n) | switchCount H₀ π T G ≤ 0} :=
          measureReal_mono hsub_ev
      _ = (Measure.pi μ).real {x | f x ≤ 0} := by
          rw [← hlaw, measureReal_def,
            Measure.map_apply measurable_boolConfigToGraph (Set.toFinite _).measurableSet,
            ← measureReal_def]
          rfl
      _ = (Measure.pi μ).real {x | f x ≤ (∫ y, f y ∂Measure.pi μ) - E} := by rw [hEf, sub_self]
  set Bsum : ℝ := ∑ e : EdgeIdx (Fin n), switchDiffBound H₀ π T e ^ 2
  have hBsum_nonneg : 0 ≤ Bsum := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases hBsum_nonneg.eq_or_lt with hBzero | hBpos
  · -- Zero-oscillation case: `f` is constant equal to `E > 0`, so `{f ≤ 0}` has probability `0`.
    have hzero_tail : (Measure.pi μ).real {x | E ≤ |f x - ∫ y, f y ∂Measure.pi μ|} = 0 :=
      hbd.measureReal_abs_sub_integral_ge_eq_zero μ hBzero.symm hE_pos
    have hsub_abs : {x | f x ≤ (∫ y, f y ∂Measure.pi μ) - E} ⊆
        {x | E ≤ |f x - ∫ y, f y ∂Measure.pi μ|} := by
      intro x hx
      simp only [Set.mem_ofPred_eq] at hx ⊢
      exact (by linarith : E ≤ -(f x - ∫ y, f y ∂Measure.pi μ)).trans (neg_le_abs _)
    have hzero : (Measure.pi μ).real {x | f x ≤ (∫ y, f y ∂Measure.pi μ) - E} = 0 :=
      le_antisymm ((measureReal_mono hsub_abs).trans_eq hzero_tail) measureReal_nonneg
    exact (hprob_le.trans_eq hzero).trans (Real.exp_nonneg _)
  · have hazuma : (Measure.pi μ).real {x | f x ≤ (∫ y, f y ∂Measure.pi μ) - E} ≤
        Real.exp (-2 * E ^ 2 / Bsum) :=
      azuma_lower_tail_pi μ hf_meas hbd hE_pos.le
    have hB_le : Bsum ≤ 8 * C * (n : ℝ) ^ 3 / (Real.log n) ^ (6 * D) :=
      sum_sq_switchDiffBound_le hn H₀ hH₀ π T hTprop
    have hExp_step : -(n : ℝ) * Real.log n ≥ -2 * E ^ 2 / Bsum := by
      have h2E_sq : (2 : ℝ) ^ (-(16 * C + 4)) * (n : ℝ) ^ 4 / (Real.log n) ^ (4 * D) ≤
          2 * E ^ 2 / 8 := by
        have hEsq : ((2 : ℝ) ^ (-8 * C) * ((n : ℝ) ^ 2 / (2 * (Real.log n) ^ (2 * D)))) ^ 2 ≤
            E ^ 2 := pow_le_pow_left₀ (by positivity) hE_ge 2
        have hpow_comb : ((2 : ℝ) ^ (-8 * C)) ^ 2 / 16 = (2 : ℝ) ^ (-(16 * C + 4)) := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (-8 * C)) 2, ← Real.rpow_mul (by norm_num)]
          have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
          rw [h16, ← Real.rpow_sub (by norm_num)]
          congr 1
          ring
        have hLHS :
            2 * ((2 : ℝ) ^ (-8 * C) * ((n : ℝ) ^ 2 / (2 * (Real.log n) ^ (2 * D)))) ^ 2 / 8 =
              (2 : ℝ) ^ (-(16 * C + 4)) * (n : ℝ) ^ 4 / (Real.log n) ^ (4 * D) := by
          rw [mul_pow, div_pow, mul_pow, ← pow_mul, ← pow_mul]
          have h22 : (2 : ℝ) ^ 2 = 4 := by norm_num
          have h4D : 2 * D * 2 = 4 * D := by ring
          have h24 : 2 * 2 = 4 := by norm_num
          rw [h22, h4D, h24]
          calc
            2 * (((2 : ℝ) ^ (-8 * C)) ^ 2 * ((n : ℝ) ^ 4 / (4 * (Real.log n) ^ (4 * D)))) / 8
              = (((2 : ℝ) ^ (-8 * C)) ^ 2 / 16) * (n : ℝ) ^ 4 / (Real.log n) ^ (4 * D) := by ring
            _ = (2 : ℝ) ^ (-(16 * C + 4)) * (n : ℝ) ^ 4 / (Real.log n) ^ (4 * D) := by
              rw [hpow_comb]
        rw [← hLHS]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hEsq (by norm_num : (0 : ℝ) ≤ 2)) (by norm_num)
      have hlog_2D : (Real.log n) ^ 2 ≤ (Real.log n) ^ (2 * D) :=
        pow_le_pow_right₀ hlog_ge1 (by omega)
      have hlog_pow_split : (Real.log n) ^ (6 * D) =
          (Real.log n) ^ (4 * D) * (Real.log n) ^ (2 * D) := by
        rw [← pow_add]
        congr 1
        omega
      have hratio : (n : ℝ) * Real.log n ≤ 2 * E ^ 2 / Bsum := by
        calc
          (n : ℝ) * Real.log n = (n : ℝ) * Real.log n * 1 := by ring
          _ ≤ (n : ℝ) * Real.log n * (Real.log n / (C * (2 : ℝ) ^ (16 * C + 4))) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [one_le_div (by positivity)]
              exact hlog_big
          _ = (2 : ℝ) ^ (-(16 * C + 4)) * (n : ℝ) * (Real.log n) ^ 2 / C := by
              rw [Real.rpow_neg (by norm_num)]
              field_simp
          _ ≤ (2 : ℝ) ^ (-(16 * C + 4)) * (n : ℝ) * (Real.log n) ^ (2 * D) / C :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_2D (by positivity))
                (by linarith)
          _ = ((2 : ℝ) ^ (-(16 * C + 4)) * (n : ℝ) ^ 4 / (Real.log n) ^ (4 * D)) /
                (C * (n : ℝ) ^ 3 / (Real.log n) ^ (6 * D)) := by
              rw [hlog_pow_split]
              field_simp [hn_pos.ne', (pow_pos hlog_pos (4 * D)).ne',
                (pow_pos hlog_pos (2 * D)).ne', (by linarith : C ≠ 0)]
          _ ≤ (2 * E ^ 2 / 8) / (C * (n : ℝ) ^ 3 / (Real.log n) ^ (6 * D)) :=
              div_le_div_of_nonneg_right h2E_sq (by positivity)
          _ = 2 * E ^ 2 / (8 * C * (n : ℝ) ^ 3 / (Real.log n) ^ (6 * D)) := by ring
          _ ≤ 2 * E ^ 2 / Bsum := div_le_div_of_nonneg_left (by positivity) hBpos hB_le
      have hneg : -2 * E ^ 2 / Bsum = -(2 * E ^ 2 / Bsum) := by ring
      rw [hneg]
      linarith
    exact (hprob_le.trans hazuma).trans (Real.exp_le_exp.mpr hExp_step)

private lemma factorial_mul_exp_neg_mul_log_le {n : ℕ} (hn : 1 ≤ n) :
    (n.factorial : ℝ) * Real.exp (-(n : ℝ) * Real.log n) ≤ (1 / 2 : ℝ) ^ (n / 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hexp : Real.exp (-(n : ℝ) * Real.log n) = ((n : ℝ) ^ n)⁻¹ := by
    rw [show -(n : ℝ) * Real.log n = -((n : ℝ) * Real.log n) by ring, Real.exp_neg,
      mul_comm (n : ℝ), Real.exp_mul, Real.exp_log hn_pos, Real.rpow_natCast]
  rw [hexp]
  have hfact_le : (n.factorial : ℝ) ≤ ((n : ℝ) / 2) ^ (n / 2) * (n : ℝ) ^ (n - n / 2) := by
    have hprod_fact : (n.factorial : ℝ) = ∏ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) := by
      have : n.factorial = ∏ k ∈ Finset.range n, (k + 1) := by
        rw [Finset.prod_range_add_one_eq_factorial]
      exact_mod_cast this
    rw [hprod_fact]
    let L : Finset ℕ := (Finset.range n).filter (fun k ↦ k < n / 2)
    let U : Finset ℕ := (Finset.range n).filter (fun k ↦ ¬ k < n / 2)
    have hsplit : ∏ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) =
        (∏ k ∈ L, ((k + 1 : ℕ) : ℝ)) * ∏ k ∈ U, ((k + 1 : ℕ) : ℝ) :=
      (Finset.prod_filter_mul_prod_filter_not (Finset.range n) (fun k ↦ k < n / 2) _).symm
    have hL_card : #L = n / 2 := by
      have hL_eq : L = Finset.range (n / 2) := by
        ext k
        simp only [L, Finset.mem_filter, Finset.mem_range]
        omega
      rw [hL_eq, Finset.card_range]
    have hU_card : #U = n - n / 2 := by
      have hdisj : Disjoint L U := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
      have hsum : #L + #U = n := by
        rw [← Finset.card_union_of_disjoint hdisj, Finset.filter_union_filter_not_eq,
          Finset.card_range]
      omega
    have hL_le : ∏ k ∈ L, ((k + 1 : ℕ) : ℝ) ≤ ((n : ℝ) / 2) ^ (n / 2) := by
      calc
        ∏ k ∈ L, ((k + 1 : ℕ) : ℝ) ≤ ∏ _k ∈ L, ((n : ℝ) / 2) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun k hk ↦ ?_
          have hklt : k < n / 2 := (Finset.mem_filter.mp hk).2
          have h2R : (2 : ℝ) * ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast (by omega : 2 * (k + 1) ≤ n)
          linarith
        _ = ((n : ℝ) / 2) ^ (n / 2) := by rw [Finset.prod_const, hL_card]
    have hU_le : ∏ k ∈ U, ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ (n - n / 2) := by
      calc
        ∏ k ∈ U, ((k + 1 : ℕ) : ℝ) ≤ ∏ _k ∈ U, (n : ℝ) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun k hk ↦ ?_
          have hklt : k < n := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
          exact_mod_cast (by omega : k + 1 ≤ n)
        _ = (n : ℝ) ^ (n - n / 2) := by rw [Finset.prod_const, hU_card]
    rw [hsplit]
    exact mul_le_mul hL_le hU_le (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity)
  have hmul : (((n : ℝ) / 2) ^ (n / 2) * (n : ℝ) ^ (n - n / 2)) * ((n : ℝ) ^ n)⁻¹ =
      (1 / 2 : ℝ) ^ (n / 2) := by
    rw [div_pow, mul_comm ((n : ℝ) ^ (n / 2) / (2 : ℝ) ^ (n / 2)), ← mul_div_assoc,
      ← pow_add, show n - n / 2 + n / 2 = n by omega, div_eq_mul_inv, mul_assoc,
      mul_comm ((2 : ℝ) ^ (n / 2))⁻¹, ← mul_assoc, mul_inv_cancel₀ (pow_pos hn_pos n).ne',
      one_mul, one_div, inv_pow]
  exact (mul_le_mul_of_nonneg_right hfact_le (by positivity)).trans_eq hmul

private lemma eventually_log_pow_le_linear (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, 2 * (Real.log (n : ℝ)) ^ k ≤ (n : ℝ) := by
  have h1 : Tendsto (fun x : ℝ ↦ (Real.log x) ^ k / x) atTop (𝓝 0) := by
    simpa only [one_mul, add_zero] using
      Real.tendsto_pow_log_div_mul_add_atTop 1 0 k (by norm_num)
  have hlt : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ k / (n : ℝ) < (1 / 2 : ℝ) :=
    (h1.comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds (by norm_num))
  filter_upwards [hlt, eventually_ge_atTop 1] with n hn h1n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [div_lt_iff₀ hn_pos] at hn
  linarith

private lemma prob_hasUniqueEmbedding_compl_eq {n : ℕ} (H : SimpleGraph (Fin n)) :
    (G(Fin n, halfUnit)).real {G : SimpleGraph (Fin n) | HasUniqueEmbedding G H} =
      (G(Fin n, halfUnit)).real {G : SimpleGraph (Fin n) | HasUniqueEmbedding Hᶜ G} := by
  have hmap : (G(Fin n, halfUnit)).map (Compl.compl : SimpleGraph (Fin n) → SimpleGraph (Fin n)) =
      G(Fin n, halfUnit) := by
    rw [map_compl_binomialRandom, halfUnit_symm]
  have hpre : Compl.compl ⁻¹' {G : SimpleGraph (Fin n) | HasUniqueEmbedding G H} =
      {G : SimpleGraph (Fin n) | HasUniqueEmbedding Hᶜ G} := by
    ext G
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    simpa [compl_compl] using (hasUniqueEmbedding_compl_iff Gᶜ H).symm
  conv_lhs => rw [← hmap]
  rw [measureReal_def,
    Measure.map_apply SimpleGraph.measurable_compl (Set.toFinite _).measurableSet, hpre,
    ← measureReal_def]

private lemma compl_edgeSet_ncard_le_of_dense {n : ℕ} {C : ℝ} (H : SimpleGraph (Fin n))
    (hH : (n.choose 2 : ℝ) - C * n ≤ (H.edgeSet.ncard : ℝ)) :
    (Hᶜ.edgeSet.ncard : ℝ) ≤ C * n := by
  classical
  have hdisj : Disjoint H.edgeFinset Hᶜ.edgeFinset := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    induction e using Sym2.ind with | _ u v =>
    rw [mem_edgeFinset, mem_edgeSet] at he1 he2
    exact he2.2 he1
  have hunion : H.edgeFinset ∪ Hᶜ.edgeFinset =
      (Finset.univ : Finset (Sym2 (Fin n))).filter (¬ ·.IsDiag) := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    simp only [Finset.mem_union, mem_edgeFinset, mem_edgeSet, compl_adj, Finset.mem_filter,
      Finset.mem_univ, true_and, Sym2.mk_isDiag_iff]
    constructor
    · rintro (h | ⟨hne, _⟩)
      · exact H.ne_of_adj h
      · exact hne
    · intro hne
      by_cases hadj : H.Adj u v
      · exact Or.inl hadj
      · exact Or.inr ⟨hne, hadj⟩
  have htot : #((Finset.univ : Finset (Sym2 (Fin n))).filter (¬ ·.IsDiag)) = n.choose 2 := by
    rw [← Fintype.card_of_subtype ((Finset.univ : Finset (Sym2 (Fin n))).filter (¬ ·.IsDiag))
      (p := fun x ↦ ¬ x.IsDiag) (fun x ↦ by simp), Sym2.card_subtype_not_diag, Fintype.card_fin]
  have hsumR : (#H.edgeFinset : ℝ) + (#Hᶜ.edgeFinset : ℝ) = (n.choose 2 : ℝ) := by
    exact_mod_cast (by rw [← Finset.card_union_of_disjoint hdisj, hunion, htot] :
      #H.edgeFinset + #Hᶜ.edgeFinset = n.choose 2)
  have h1 : (#H.edgeFinset : ℝ) = (H.edgeSet.ncard : ℝ) := by
    congr 1; rw [← Set.ncard_coe_finset, coe_edgeFinset]
  have h2 : (#Hᶜ.edgeFinset : ℝ) = (Hᶜ.edgeSet.ncard : ℝ) := by
    congr 1; rw [← Set.ncard_coe_finset, coe_edgeFinset]
  linarith

/-- **Very dense host graph lemma (uniform form)**: for every real constant `C` and every
`ε > 0`, there exists `N₀ : ℕ` such that for all `n ≥ N₀` and every host graph
`H : SimpleGraph (Fin n)` with `(n.choose 2 : ℝ) - C * n ≤ H.edgeSet.ncard`, the probability that
`G ~ G(Fin n, 1 / 2)` has a unique embedding into `H` is strictly less than `ε`. -/
theorem exists_uniform_bound_binomialRandom_hasUniqueEmbedding_of_dense (C : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ H : SimpleGraph (Fin n),
      (n.choose 2 : ℝ) - C * n ≤ (H.edgeSet.ncard : ℝ) →
        (G(Fin n, ⟨1 / 2, by norm_num, by norm_num⟩)).real
          {G : SimpleGraph (Fin n) | HasUniqueEmbedding G H} < ε := by
  classical
  let C₁ : ℝ := max C 1
  have hC₁ : 1 ≤ C₁ := le_max_right C 1
  have hCC₁ : C ≤ C₁ := le_max_left C 1
  have hev_log1 : ∀ᶠ n : ℕ in atTop, 2 * (4 * C₁ + 1) ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (2 * (4 * C₁ + 1)))
  have hev_log_big : ∀ᶠ n : ℕ in atTop, C₁ * (2 : ℝ) ^ (16 * C₁ + 4) ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (C₁ * (2 : ℝ) ^ (16 * C₁ + 4)))
  have hev_T2 : ∀ᶠ n : ℕ in atTop,
      2 * (Real.log (n : ℝ)) ^ (⌊(6 : ℝ) ^ (4 * C₁)⌋₊) ≤ (n : ℝ) :=
    eventually_log_pow_le_linear ⌊(6 : ℝ) ^ (4 * C₁)⌋₊
  have hev_half : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) ^ (n / 2) < ε := by
    have hpow : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hdiv : Tendsto (fun n : ℕ ↦ n / 2) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun n hn ↦ by omega⟩
    exact (hpow.comp hdiv).eventually (gt_mem_nhds hε)
  have hall : ∀ᶠ n : ℕ in atTop,
      3 ≤ n ∧ 2 * (4 * C₁ + 1) ≤ Real.log (n : ℝ) ∧
        2 * (Real.log (n : ℝ)) ^ (⌊(6 : ℝ) ^ (4 * C₁)⌋₊) ≤ (n : ℝ) ∧
        C₁ * (2 : ℝ) ^ (16 * C₁ + 4) ≤ Real.log (n : ℝ) ∧
        (1 / 2 : ℝ) ^ (n / 2) < ε :=
    (eventually_ge_atTop 3).and (hev_log1.and (hev_T2.and (hev_log_big.and hev_half)))
  rw [Filter.eventually_atTop] at hall
  obtain ⟨N₀, hN₀⟩ := hall
  refine ⟨N₀, fun n hn H hH ↦ ?_⟩
  obtain ⟨hn3, hlog1, hT2, hlog_big, hhalf⟩ := hN₀ n hn
  change (G(Fin n, halfUnit)).real {G : SimpleGraph (Fin n) | HasUniqueEmbedding G H} < ε
  rw [prob_hasUniqueEmbedding_compl_eq H]
  have hHcompl : (Hᶜ.edgeSet.ncard : ℝ) ≤ C₁ * n := by
    have h1 := compl_edgeSet_ncard_le_of_dense H hH
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hsub : {G : SimpleGraph (Fin n) | HasUniqueEmbedding Hᶜ G} ⊆
      ⋃ π : Equiv.Perm (Fin n),
        {G : SimpleGraph (Fin n) | ¬ ∃ u v : Fin n, IsPiSwitch Hᶜ G π u v} := by
    intro G hG
    have hGu : HasUniqueEmbedding Hᶜ G := hG
    obtain ⟨f, _⟩ := (hasUniqueEmbedding_iff Hᶜ G).mp hGu
    let π : Equiv.Perm (Fin n) := Equiv.ofBijective f f.injective.bijective_of_finite
    refine Set.mem_iUnion.mpr ⟨π, ?_⟩
    rintro ⟨u, v, hsw⟩
    exact not_hasUniqueEmbedding_of_isPiSwitch f (fun _ ↦ rfl) hsw hGu
  calc
    (G(Fin n, halfUnit)).real {G : SimpleGraph (Fin n) | HasUniqueEmbedding Hᶜ G}
      ≤ (G(Fin n, halfUnit)).real
          (⋃ π : Equiv.Perm (Fin n),
            {G : SimpleGraph (Fin n) | ¬ ∃ u v : Fin n, IsPiSwitch Hᶜ G π u v}) :=
        measureReal_mono hsub
    _ ≤ ∑ π : Equiv.Perm (Fin n),
          (G(Fin n, halfUnit)).real
            {G : SimpleGraph (Fin n) | ¬ ∃ u v : Fin n, IsPiSwitch Hᶜ G π u v} :=
        measureReal_iUnion_fintype_le _
    _ ≤ ∑ _π : Equiv.Perm (Fin n), Real.exp (-(n : ℝ) * Real.log n) :=
        Finset.sum_le_sum fun π _ ↦
          prob_no_piSwitch_le_exp hC₁ hn3 hlog1 hT2 hlog_big Hᶜ hHcompl π
    _ = (n.factorial : ℝ) * Real.exp (-(n : ℝ) * Real.log n) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_perm, Fintype.card_fin]
    _ ≤ (1 / 2 : ℝ) ^ (n / 2) := factorial_mul_exp_neg_mul_log_le (by omega)
    _ < ε := hhalf

/-- **Very dense host graph lemma (`Filter.Tendsto` form)**: for any real constant `C` and any
sequence of host graphs `H n : SimpleGraph (Fin n)` satisfying
`(n.choose 2 : ℝ) - C * n ≤ (H n).edgeSet.ncard` for all sufficiently large `n`, the probability
that `G ~ G(Fin n, 1 / 2)` has a unique embedding into `H n` tends to `0` as `n → ∞`. -/
theorem tendsto_binomialRandom_hasUniqueEmbedding_of_dense (C : ℝ)
    (H : ∀ n : ℕ, SimpleGraph (Fin n))
    (hH : ∀ᶠ n : ℕ in atTop, (n.choose 2 : ℝ) - C * n ≤ ((H n).edgeSet.ncard : ℝ)) :
    Tendsto
      (fun n : ℕ ↦
        (G(Fin n, ⟨1 / 2, by norm_num, by norm_num⟩)).real
          {G : SimpleGraph (Fin n) | HasUniqueEmbedding G (H n)})
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := exists_uniform_bound_binomialRandom_hasUniqueEmbedding_of_dense C hε
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hH
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact hN₁ n (le_trans (le_max_left _ _) hn) (H n) (hN₂ n (le_trans (le_max_right _ _) hn))

end DenseHost

end Papers.arxiv_2410_16233
