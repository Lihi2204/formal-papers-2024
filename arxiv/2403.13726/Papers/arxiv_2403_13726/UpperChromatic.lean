module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amanda Montejano, "Rainbow considerations
   around the Hales-Jewett theorem", arXiv:2403.13726, https://arxiv.org/abs/2403.13726.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Coloring
public import Papers.arxiv_2403_13726.ExponentialColoring

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card

/-!
# Upper Chromatic and Balanced Upper Chromatic Numbers of Hypergraphs (`arXiv:2403.13726`)

Formalizes the hypergraph anti-Ramsey framework in Section 3 of Amanda Montejano's
*Rainbow considerations around the Hales-Jewett theorem* (`arXiv:2403.13726v1`), including the
upper chromatic number `\overline{\chi}(H)`, the balanced upper chromatic number
`\overline{\chi}_b(H)`, the geometric-line cube hypergraph, and the `m`-dimensional combinatorial
subspace hypergraph, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2403_13726.geometricCubeHypergraph`,
  `Papers.arxiv_2403_13726.combinatorialSubspaceHypergraph`:
  canonical `Hypergraph` models for geometric lines in `C_t^n` and `m`-dimensional combinatorial
  subspaces in `C_t^n`.
- `Papers.arxiv_2403_13726.IsHypergraphRainbowFree`,
  `Papers.arxiv_2403_13726.IsKRainbowFreeColoring`,
  `Papers.arxiv_2403_13726.IsKRainbowFreeColorable`,
  `Papers.arxiv_2403_13726.upperChromaticNumber`,
  `Papers.arxiv_2403_13726.upperChromaticNumber_eq_upperChromatic_of_isUniform`,
  `Papers.arxiv_2403_13726.isLeast_upperChromaticNumber_add_one`:
  rainbow-free hypergraph colorings, `\overline{\chi}(H)`, agreement with `H.upperChromatic 1 (r-1)`
  on `r`-uniform hypergraphs, and the extremal characterization of `\overline{\chi}(H) + 1`.
- `Papers.arxiv_2403_13726.IsBalancedKColoring`,
  `Papers.arxiv_2403_13726.IsBalancedRainbowFreeColorable`,
  `Papers.arxiv_2403_13726.IsBalancedRainbowFreeColorable.dvd_order`,
  `Papers.arxiv_2403_13726.balancedUpperChromatic`,
  `Papers.arxiv_2403_13726.balancedUpperChromatic_le_upperChromaticNumber`,
  `Papers.arxiv_2403_13726.balancedUpperChromatic_le_upperChromatic`:
  balanced `k`-colorings, divisibility `k ∣ H.order`, `\overline{\chi}_b(H)`, and comparison bounds.
- `Papers.arxiv_2403_13726.pow_div_two_le_balancedUpperChromatic_geometricCube`,
  `Papers.arxiv_2403_13726.balancedUpperChromatic_geometricCube_le_pow_sub_one`,
  `Papers.arxiv_2403_13726.pow_div_two_le_balancedUpperChromatic_combinatorialSubspace`,
  `Papers.arxiv_2403_13726.not_exists_uniform_bound_balancedUpperChromatic`:
  exponential lower and upper bounds on `\overline{\chi}_b` for cube hypergraphs and negative
  resolution of Question 1.4.

## Source correspondence

- `main.tex` lines 128–132: Question `\ref{q:2}`.
- `main.tex` lines 256–275:
  upper chromatic number `\overline{\chi}(H)` (`main.tex:260`), balanced upper chromatic number
  `\overline{\chi}_b(H)` (`main.tex:261`), exponential lower bound `\overline{\chi}_b(C_t^n) ≥
  (t / 2) ^ n` (`main.tex:263`), Problem 1 (`main.tex:271-272`), and `m`-dimensional subspace
  hypergraphs in Problem 2 (`main.tex:274`).
-/

public section

namespace Papers.arxiv_2403_13726

open scoped Hypergraph

/-! ### 1. Cube and Subspace Hypergraphs -/

section CubeHypergraphs

/-- The hypergraph on `C_t^n = (Fin n → Fin t)` whose hyperedges are the geometric lines
`Combinatorics.geometricLines t n`. -/
noncomputable def geometricCubeHypergraph (t n : ℕ) : Hypergraph (Fin n → Fin t) where
  vertexSet := Set.univ
  edgeSet := {e : Set (Fin n → Fin t) | ∃ g ∈ Combinatorics.geometricLines t n, (g : Set _) = e}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- Definitional unfolding of `geometricCubeHypergraph`. -/
lemma geometricCubeHypergraph_def (t n : ℕ) :
    geometricCubeHypergraph t n =
      { vertexSet := Set.univ
        edgeSet :=
          {e : Set (Fin n → Fin t) | ∃ g ∈ Combinatorics.geometricLines t n, (g : Set _) = e}
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := by
  rw [geometricCubeHypergraph]

/-- The vertex set of `geometricCubeHypergraph t n` is `Set.univ`. -/
@[simp]
theorem geometricCubeHypergraph_vertexSet (t n : ℕ) :
    V(geometricCubeHypergraph t n) = Set.univ := by
  rw [geometricCubeHypergraph_def]

/-- The hyperedge set of `geometricCubeHypergraph t n`. -/
theorem geometricCubeHypergraph_edgeSet (t n : ℕ) :
    E(geometricCubeHypergraph t n) =
      {e : Set (Fin n → Fin t) | ∃ g ∈ Combinatorics.geometricLines t n, (g : Set _) = e} := by
  rw [geometricCubeHypergraph_def]

/-- A `Finset (Fin n → Fin t)` coerced to `Set` is a hyperedge of `geometricCubeHypergraph t n`
iff it belongs to `Combinatorics.geometricLines t n`. -/
@[simp, grind =]
theorem coe_mem_geometricCubeHypergraph_edgeSet {t n : ℕ} {g : Finset (Fin n → Fin t)} :
    (g : Set (Fin n → Fin t)) ∈ E(geometricCubeHypergraph t n) ↔
      g ∈ Combinatorics.geometricLines t n := by
  rw [geometricCubeHypergraph_edgeSet]
  exact ⟨fun ⟨g', hg', hEq⟩ ↦ Finset.coe_injective hEq ▸ hg', fun hg ↦ ⟨g, hg, rfl⟩⟩

/-- `geometricCubeHypergraph t n` is `t`-uniform. -/
theorem geometricCubeHypergraph_isUniform (t n : ℕ) :
    (geometricCubeHypergraph t n).IsUniform t := by
  rw [Hypergraph.isUniform_def, geometricCubeHypergraph_edgeSet]
  rintro _ ⟨g, hg, rfl⟩
  exact ⟨g.finite_toSet, by
    rw [Set.ncard_coe_finset]
    exact (Combinatorics.mem_geometricLines.mp hg).card_eq⟩

/-- The vertex set of `geometricCubeHypergraph t n` is finite. -/
theorem finite_vertexSet_geometricCubeHypergraph (t n : ℕ) :
    V(geometricCubeHypergraph t n).Finite := by
  rw [geometricCubeHypergraph_vertexSet]
  exact Set.toFinite _

/-- The order of `geometricCubeHypergraph t n` is `t ^ n`. -/
@[simp]
theorem order_geometricCubeHypergraph (t n : ℕ) :
    (geometricCubeHypergraph t n).order = t ^ n := by
  rw [Hypergraph.order_def, geometricCubeHypergraph_vertexSet, Set.ncard_univ, Nat.card_fun,
    Nat.card_fin, Nat.card_fin]

/-- The hypergraph on `C_t^n = (Fin n → Fin t)` whose hyperedges are the point sets of
`m`-dimensional combinatorial subspaces `Combinatorics.Subspace (Fin m) (Fin t) (Fin n)`. -/
def combinatorialSubspaceHypergraph (t n m : ℕ) : Hypergraph (Fin n → Fin t) where
  vertexSet := Set.univ
  edgeSet :=
    {e : Set (Fin n → Fin t) |
      ∃ S : Combinatorics.Subspace (Fin m) (Fin t) (Fin n), Set.range S = e}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- Definitional unfolding of `combinatorialSubspaceHypergraph`. -/
lemma combinatorialSubspaceHypergraph_def (t n m : ℕ) :
    combinatorialSubspaceHypergraph t n m =
      { vertexSet := Set.univ
        edgeSet :=
          {e : Set (Fin n → Fin t) |
            ∃ S : Combinatorics.Subspace (Fin m) (Fin t) (Fin n), Set.range S = e}
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := by
  rw [combinatorialSubspaceHypergraph]

/-- The vertex set of `combinatorialSubspaceHypergraph t n m` is `Set.univ`. -/
@[simp]
theorem combinatorialSubspaceHypergraph_vertexSet (t n m : ℕ) :
    V(combinatorialSubspaceHypergraph t n m) = Set.univ := by
  rw [combinatorialSubspaceHypergraph_def]

/-- The hyperedge set of `combinatorialSubspaceHypergraph t n m`. -/
theorem combinatorialSubspaceHypergraph_edgeSet (t n m : ℕ) :
    E(combinatorialSubspaceHypergraph t n m) =
      {e : Set (Fin n → Fin t) |
        ∃ S : Combinatorics.Subspace (Fin m) (Fin t) (Fin n), Set.range S = e} := by
  rw [combinatorialSubspaceHypergraph_def]

/-- The vertex set of `combinatorialSubspaceHypergraph t n m` is finite. -/
theorem finite_vertexSet_combinatorialSubspaceHypergraph (t n m : ℕ) :
    V(combinatorialSubspaceHypergraph t n m).Finite := by
  rw [combinatorialSubspaceHypergraph_vertexSet]
  exact Set.toFinite _

end CubeHypergraphs

/-! ### 2. Rainbow-Free Hypergraph Colorings and Upper Chromatic Number `\overline{\chi}(H)` -/

section UpperChromatic

/-- A vertex coloring `c : V → C` of a hypergraph `H` is *rainbow-free* if `c` is not injective
on any hyperedge `e ∈ E(H)`. -/
def IsHypergraphRainbowFree {V C : Type*} (H : Hypergraph V) (c : V → C) : Prop :=
  ∀ e ∈ E(H), ¬ Set.InjOn c e

/-- Definitional unfolding of `IsHypergraphRainbowFree`. -/
lemma isHypergraphRainbowFree_def {V C : Type*} (H : Hypergraph V) (c : V → C) :
    IsHypergraphRainbowFree H c ↔ ∀ e ∈ E(H), ¬ Set.InjOn c e :=
  Iff.rfl

/-- Logical characterization of `IsHypergraphRainbowFree`. -/
@[simp, grind =]
theorem isHypergraphRainbowFree_iff {V C : Type*} {H : Hypergraph V} {c : V → C} :
    IsHypergraphRainbowFree H c ↔ ∀ e ∈ E(H), ¬ Set.InjOn c e :=
  Iff.rfl

/-- Post-composing a rainbow-free coloring with any palette map `f : C → C'` remains
rainbow-free. -/
theorem IsHypergraphRainbowFree.comp {V C C' : Type*} {H : Hypergraph V} {c : V → C}
    (hc : IsHypergraphRainbowFree H c) (f : C → C') :
    IsHypergraphRainbowFree H (f ∘ c) := by
  intro e he hinj
  apply hc e he
  intro x hx y hy hxy
  exact hinj hx hy (congrArg f hxy)

/-- If `f ∘ c` is rainbow-free on `H` and `f` is injective on `c '' V(H)`, then `c` is
rainbow-free on `H`. -/
theorem IsHypergraphRainbowFree.of_comp_injOn {V C C' : Type*} {H : Hypergraph V} {c : V → C}
    {f : C → C'} (hfc : IsHypergraphRainbowFree H (f ∘ c)) (hf : Set.InjOn f (c '' V(H))) :
    IsHypergraphRainbowFree H c := by
  intro e he hinj
  apply hfc e he
  intro x hx y hy hxy
  have hxV := H.subset_vertexSet_of_mem_edgeSet he hx
  have hyV := H.subset_vertexSet_of_mem_edgeSet he hy
  exact hinj hx hy (hf (Set.mem_image_of_mem c hxV) (Set.mem_image_of_mem c hyV) hxy)

/-- On an `r`-uniform hypergraph with `1 ≤ r`, rainbow-free colorings are precisely
`(1, r - 1)`-constrained colorings in the Bujtás–Tuza hypergraph coloring framework. -/
theorem isHypergraphRainbowFree_iff_isConstrainedColoring_of_isUniform {V C : Type*}
    {H : Hypergraph V} {r : ℕ} (hu : H.IsUniform r) (hr : 1 ≤ r) (c : V → C) :
    IsHypergraphRainbowFree H c ↔ H.IsConstrainedColoring 1 (r - 1) c := by
  rw [isHypergraphRainbowFree_def, Hypergraph.isConstrainedColoring_def]
  refine forall₂_congr fun e he ↦ ?_
  have hef : e.Finite := hu.finite_of_mem he
  have hcf : (c '' e).Finite := hef.image c
  have hecard : e.ncard = r := hu.ncard_eq he
  have hle : (c '' e).ncard ≤ r := (Set.ncard_image_le hef).trans_eq hecard
  have hne : e.Nonempty := (Set.ncard_pos hef).mp (by omega)
  have hpos : 1 ≤ (c '' e).ncard := (Set.ncard_pos hcf).mpr (hne.image c)
  constructor
  · intro hninj
    refine ⟨hcf, hpos, ?_⟩
    have hne_r : (c '' e).ncard ≠ r := by
      intro heq
      rw [← hecard, Set.ncard_image_iff hef] at heq
      exact hninj heq
    omega
  · rintro ⟨-, -, hsub⟩ hinj
    rw [hinj.ncard_image, hecard] at hsub
    omega

/-- `IsRainbowFree t n f` coincides with
`IsHypergraphRainbowFree (geometricCubeHypergraph t n) f`. -/
theorem isRainbowFree_iff_isHypergraphRainbowFree {t n : ℕ} {C : Type*}
    (f : (Fin n → Fin t) → C) :
    IsRainbowFree t n f ↔ IsHypergraphRainbowFree (geometricCubeHypergraph t n) f := by
  rw [isRainbowFree_def, isHypergraphRainbowFree_def, geometricCubeHypergraph_edgeSet]
  constructor
  · rintro hf _ ⟨g, hg, rfl⟩ hinj
    exact hf g hg ((isRainbow_def f g).mpr hinj)
  · intro hf g hg hr
    exact hf (g : Set (Fin n → Fin t)) ⟨g, hg, rfl⟩ ((isRainbow_def f g).mp hr)

/-- For `1 ≤ t`, `IsRainbowFree t n f` is equivalent to `(1, t - 1)`-constrained coloring of
`geometricCubeHypergraph t n`. -/
theorem isRainbowFree_iff_isConstrainedColoring {t n : ℕ} (ht : 1 ≤ t) {C : Type*}
    (f : (Fin n → Fin t) → C) :
    IsRainbowFree t n f ↔ (geometricCubeHypergraph t n).IsConstrainedColoring 1 (t - 1) f := by
  rw [isRainbowFree_iff_isHypergraphRainbowFree]
  exact isHypergraphRainbowFree_iff_isConstrainedColoring_of_isUniform
    (geometricCubeHypergraph_isUniform t n) ht f

/-- A vertex coloring `c : V → C` is a *rainbow-free `k`-coloring* of `H` if it uses exactly `k`
colors on `V(H)` (`(c '' V(H)).encard = k`) and leaves no hyperedge rainbow. -/
def IsKRainbowFreeColoring {V C : Type*} (H : Hypergraph V) (k : ℕ) (c : V → C) : Prop :=
  IsHypergraphRainbowFree H c ∧ (c '' V(H)).encard = (k : ℕ∞)

/-- Definitional unfolding of `IsKRainbowFreeColoring`. -/
lemma isKRainbowFreeColoring_def {V C : Type*} (H : Hypergraph V) (k : ℕ) (c : V → C) :
    IsKRainbowFreeColoring H k c ↔
      IsHypergraphRainbowFree H c ∧ (c '' V(H)).encard = (k : ℕ∞) :=
  Iff.rfl

/-- A hypergraph `H` is *rainbow-free `k`-colorable* if it admits a rainbow-free `k`-coloring
`c : V → ℕ`. -/
def IsKRainbowFreeColorable {V : Type*} (H : Hypergraph V) (k : ℕ) : Prop :=
  ∃ c : V → ℕ, IsKRainbowFreeColoring H k c

/-- Definitional unfolding of `IsKRainbowFreeColorable`. -/
lemma isKRainbowFreeColorable_def {V : Type*} (H : Hypergraph V) (k : ℕ) :
    IsKRainbowFreeColorable H k ↔ ∃ c : V → ℕ, IsKRainbowFreeColoring H k c :=
  Iff.rfl

/-- Logical characterization of `IsKRainbowFreeColorable`. -/
@[simp, grind =]
theorem isKRainbowFreeColorable_iff {V : Type*} {H : Hypergraph V} {k : ℕ} :
    IsKRainbowFreeColorable H k ↔ ∃ c : V → ℕ, IsKRainbowFreeColoring H k c :=
  Iff.rfl

/-- When `V(H)` is finite, any feasible color count `k` for a rainbow-free coloring of `H` is at
most `H.order`. -/
theorem IsKRainbowFreeColorable.le_order {V : Type*} {H : Hypergraph V} (hV : V(H).Finite)
    {k : ℕ} (hk : IsKRainbowFreeColorable H k) :
    k ≤ H.order := by
  obtain ⟨c, -, henc⟩ := hk
  have hle : (k : ℕ∞) ≤ (H.order : ℕ∞) := by
    rw [← henc, Hypergraph.order_def, hV.cast_ncard_eq]
    exact Set.encard_image_le c V(H)
  exact Nat.cast_le.mp hle

/-- The *upper chromatic number* `\overline{\chi}(H)` of a hypergraph `H`: the largest integer `k`
for which there exists a `k`-coloring of `V(H)` without rainbow hyperedges. -/
noncomputable def upperChromaticNumber {V : Type*} (H : Hypergraph V) : ℕ :=
  sSup {k : ℕ | IsKRainbowFreeColorable H k}

/-- Definitional unfolding of `upperChromaticNumber`. -/
lemma upperChromaticNumber_def {V : Type*} (H : Hypergraph V) :
    upperChromaticNumber H = sSup {k : ℕ | IsKRainbowFreeColorable H k} := by
  rw [upperChromaticNumber]

/-- When `V(H)` is finite, `upperChromaticNumber H ≤ H.order`. -/
theorem upperChromaticNumber_le_order {V : Type*} {H : Hypergraph V} (hV : V(H).Finite) :
    upperChromaticNumber H ≤ H.order := by
  rw [upperChromaticNumber_def]
  rcases ({k : ℕ | IsKRainbowFreeColorable H k}).eq_empty_or_nonempty with hemp | hne
  · rw [hemp, csSup_empty]
    exact Nat.zero_le _
  · exact csSup_le hne fun _ hk ↦ hk.le_order hV

/-- When `V(H)` is finite, every `k` satisfying `IsKRainbowFreeColorable H k` is at most
`upperChromaticNumber H`. -/
theorem le_upperChromaticNumber {V : Type*} {H : Hypergraph V} (hV : V(H).Finite) {k : ℕ}
    (hk : IsKRainbowFreeColorable H k) :
    k ≤ upperChromaticNumber H := by
  rw [upperChromaticNumber_def]
  have hbdd : BddAbove {k : ℕ | IsKRainbowFreeColorable H k} :=
    ⟨H.order, fun _ hm ↦ hm.le_order hV⟩
  exact le_csSup hbdd hk

/-- On an `r`-uniform hypergraph (`1 ≤ r`), `upperChromaticNumber H` coincides with
`H.upperChromatic 1 (r - 1)`. -/
theorem upperChromaticNumber_eq_upperChromatic_of_isUniform {V : Type*} {H : Hypergraph V}
    {r : ℕ} (hu : H.IsUniform r) (hr : 1 ≤ r) :
    upperChromaticNumber H = H.upperChromatic 1 (r - 1) := by
  rw [upperChromaticNumber_def, Hypergraph.upperChromatic_def]
  congr 1
  ext k
  simp only [Set.mem_ofPred, isKRainbowFreeColorable_def, isKRainbowFreeColoring_def,
    Hypergraph.mem_colorSpectrum_iff, Hypergraph.isKConstrainedColorable_def,
    Hypergraph.isKConstrainedColoring_def]
  refine exists_congr fun c ↦ and_congr_left fun _ ↦
    isHypergraphRainbowFree_iff_isConstrainedColoring_of_isUniform hu hr c

/-- When `V(H)` is finite and `H` admits at least one rainbow-free coloring,
`upperChromaticNumber H + 1` is the least positive integer `m` such that every `k`-coloring of
`V(H)` with `k ≥ m` contains a rainbow hyperedge. -/
theorem isLeast_upperChromaticNumber_add_one {V : Type*} {H : Hypergraph V} (hV : V(H).Finite)
    (hne : {k : ℕ | IsKRainbowFreeColorable H k}.Nonempty) :
    IsLeast {m : ℕ | 1 ≤ m ∧ ∀ k ≥ m, ¬ IsKRainbowFreeColorable H k}
      (upperChromaticNumber H + 1) := by
  have hbdd : BddAbove {k : ℕ | IsKRainbowFreeColorable H k} :=
    ⟨H.order, fun _ hm ↦ hm.le_order hV⟩
  refine ⟨⟨Nat.succ_pos _, fun k hk hcol ↦ ?_⟩, fun m hm ↦ ?_⟩
  · have hle := le_upperChromaticNumber hV hcol
    omega
  · have hmem : upperChromaticNumber H ∈ {k : ℕ | IsKRainbowFreeColorable H k} := by
      rw [upperChromaticNumber_def]
      exact Nat.sSup_mem hne hbdd
    by_contra hlt
    exact hm.2 (upperChromaticNumber H) (by omega) hmem

end UpperChromatic

/-! ### 3. Balanced Colorings and Balanced Upper Chromatic Number `\overline{\chi}_b(H)` -/

section BalancedUpperChromatic

/-- A vertex coloring `c : V → C` of a hypergraph `H` is a *balanced `k`-coloring* if it uses
exactly `k` colors on `V(H)` (`(c '' V(H)).encard = k`) and all used color classes
`V(H) ∩ c ⁻¹' {y}` have equal cardinality. -/
def IsBalancedKColoring {V C : Type*} (H : Hypergraph V) (k : ℕ) (c : V → C) : Prop :=
  (c '' V(H)).encard = (k : ℕ∞) ∧
    ∀ y₁ ∈ c '' V(H), ∀ y₂ ∈ c '' V(H), (V(H) ∩ c ⁻¹' {y₁}).encard = (V(H) ∩ c ⁻¹' {y₂}).encard

/-- Definitional unfolding of `IsBalancedKColoring`. -/
lemma isBalancedKColoring_def {V C : Type*} (H : Hypergraph V) (k : ℕ) (c : V → C) :
    IsBalancedKColoring H k c ↔
      (c '' V(H)).encard = (k : ℕ∞) ∧
        ∀ y₁ ∈ c '' V(H), ∀ y₂ ∈ c '' V(H),
          (V(H) ∩ c ⁻¹' {y₁}).encard = (V(H) ∩ c ⁻¹' {y₂}).encard :=
  Iff.rfl

/-- Logical characterization of `IsBalancedKColoring`. -/
@[simp, grind =]
theorem isBalancedKColoring_iff {V C : Type*} {H : Hypergraph V} {k : ℕ} {c : V → C} :
    IsBalancedKColoring H k c ↔
      (c '' V(H)).encard = (k : ℕ∞) ∧
        ∀ y₁ ∈ c '' V(H), ∀ y₂ ∈ c '' V(H),
          (V(H) ∩ c ⁻¹' {y₁}).encard = (V(H) ∩ c ⁻¹' {y₂}).encard :=
  Iff.rfl

/-- Composing a balanced `k`-coloring `c` with a palette map `f` injective on `c '' V(H)` yields a
balanced `k`-coloring. -/
theorem IsBalancedKColoring.comp_of_injOn {V C C' : Type*} {H : Hypergraph V} {k : ℕ} {c : V → C}
    {f : C → C'} (hc : IsBalancedKColoring H k c) (hf : Set.InjOn f (c '' V(H))) :
    IsBalancedKColoring H k (f ∘ c) := by
  rw [isBalancedKColoring_iff] at hc ⊢
  refine ⟨by rw [Set.image_comp, hf.encard_image, hc.1], ?_⟩
  rw [Set.image_comp]
  rintro z₁ ⟨y₁, hy₁, rfl⟩ z₂ ⟨y₂, hy₂, rfl⟩
  have hpre : ∀ y ∈ c '' V(H), V(H) ∩ (f ∘ c) ⁻¹' {f y} = V(H) ∩ c ⁻¹' {y} := by
    intro y hy
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff]
    exact ⟨fun ⟨hx, hfx⟩ ↦ ⟨hx, hf (Set.mem_image_of_mem c hx) hy hfx⟩,
      fun ⟨hx, hcx⟩ ↦ ⟨hx, congrArg f hcx⟩⟩
  rw [hpre y₁ hy₁, hpre y₂ hy₂]
  exact hc.2 y₁ hy₁ y₂ hy₂

/-- On a nonempty finite type `V` with `V(H) = Set.univ`, any balanced coloring `c : V → C` into
a finite palette `C` is a balanced `(Fintype.card C)`-coloring of `H`. -/
theorem isBalancedKColoring_of_isBalancedColoring {V C : Type*} [Fintype V] [Nonempty V]
    [Fintype C] {H : Hypergraph V} (hV : V(H) = Set.univ) {c : V → C}
    (hc : IsBalancedColoring c) :
    IsBalancedKColoring H (Fintype.card C) c := by
  rw [isBalancedKColoring_iff, hV]
  have hsurj : Function.Surjective c := hc.surjective
  have himg : c '' (Set.univ : Set V) = Set.univ := Set.image_univ.trans hsurj.range_eq
  refine ⟨?_, ?_⟩
  · rw [himg, Set.encard_univ, ENat.card_eq_coe_fintype_card]
  · intro y₁ _ y₂ _
    have hpre : ∀ y : C, (Set.univ : Set V) ∩ c ⁻¹' {y} = (colorClass c y : Set V) := by
      intro y
      ext x
      simp [mem_colorClass]
    rw [hpre y₁, hpre y₂, Set.encard_coe_eq_coe_finsetCard, Set.encard_coe_eq_coe_finsetCard,
      (isBalancedColoring_iff.mp hc) y₁ y₂]

/-- On a finite nonempty vertex set `V(H)`, every balanced `k`-coloring satisfies `1 ≤ k` and
`k ∣ H.order`. -/
theorem IsBalancedKColoring.dvd_order {V C : Type*} {H : Hypergraph V} (hV : V(H).Finite)
    (hne : V(H).Nonempty) {k : ℕ} {c : V → C} (hc : IsBalancedKColoring H k c) :
    1 ≤ k ∧ k ∣ H.order := by
  classical
  obtain ⟨v₀, hv₀⟩ := hne
  have himg_fin : (c '' V(H)).Finite := hV.image c
  let U : Finset V := hV.toFinset
  let S : Finset C := himg_fin.toFinset
  have hScard : S.card = k := by
    have henc : (S.card : ℕ∞) = (k : ℕ∞) := by
      rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset,
        (isBalancedKColoring_iff.mp hc).1]
    exact Nat.cast_injective henc
  have hy₀ : c v₀ ∈ S := himg_fin.mem_toFinset.mpr (Set.mem_image_of_mem c hv₀)
  have hk1 : 1 ≤ k := by
    rw [← hScard]
    exact Finset.card_pos.mpr ⟨c v₀, hy₀⟩
  have hUcard : U.card = H.order := by
    rw [Hypergraph.order_def, ← hV.coe_toFinset, Set.ncard_coe_finset]
  have hmaps : ∀ x ∈ U, c x ∈ S := fun x hx ↦
    himg_fin.mem_toFinset.mpr (Set.mem_image_of_mem c (hV.mem_toFinset.mp hx))
  have hfiber_eq : ∀ y ∈ S,
      (U.filter (fun x ↦ c x = y)).card = (U.filter (fun x ↦ c x = c v₀)).card := by
    intro y hy
    have hy_mem : y ∈ c '' V(H) := himg_fin.mem_toFinset.mp hy
    have hv₀_mem : c v₀ ∈ c '' V(H) := Set.mem_image_of_mem c hv₀
    have henc := (isBalancedKColoring_iff.mp hc).2 y hy_mem (c v₀) hv₀_mem
    have hcoe : ∀ z : C,
        ((U.filter (fun x ↦ c x = z) : Finset V) : Set V) = V(H) ∩ c ⁻¹' {z} := by
      intro z
      ext x
      simp [U]
    rw [← hcoe y, ← hcoe (c v₀), Set.encard_coe_eq_coe_finsetCard,
      Set.encard_coe_eq_coe_finsetCard] at henc
    exact Nat.cast_injective henc
  have hsum : H.order = k * (U.filter (fun x ↦ c x = c v₀)).card := by
    rw [← hUcard, Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfiber_eq,
      Finset.sum_const, Nat.nsmul_eq_mul, hScard]
  exact ⟨hk1, ⟨(U.filter (fun x ↦ c x = c v₀)).card, hsum⟩⟩

/-- A hypergraph `H` admits a *balanced rainbow-free `k`-coloring* if there exists a balanced
`k`-coloring `c : V → ℕ` of `H` without rainbow hyperedges. -/
def IsBalancedRainbowFreeColorable {V : Type*} (H : Hypergraph V) (k : ℕ) : Prop :=
  ∃ c : V → ℕ, IsBalancedKColoring H k c ∧ IsHypergraphRainbowFree H c

/-- Definitional unfolding of `IsBalancedRainbowFreeColorable`. -/
lemma isBalancedRainbowFreeColorable_def {V : Type*} (H : Hypergraph V) (k : ℕ) :
    IsBalancedRainbowFreeColorable H k ↔
      ∃ c : V → ℕ, IsBalancedKColoring H k c ∧ IsHypergraphRainbowFree H c :=
  Iff.rfl

/-- Logical characterization of `IsBalancedRainbowFreeColorable`. -/
@[simp, grind =]
theorem isBalancedRainbowFreeColorable_iff {V : Type*} {H : Hypergraph V} {k : ℕ} :
    IsBalancedRainbowFreeColorable H k ↔
      ∃ c : V → ℕ, IsBalancedKColoring H k c ∧ IsHypergraphRainbowFree H c :=
  Iff.rfl

/-- Every balanced rainbow-free `k`-colorable hypergraph is rainbow-free `k`-colorable. -/
theorem IsBalancedRainbowFreeColorable.toKRainbowFreeColorable {V : Type*} {H : Hypergraph V}
    {k : ℕ} (hk : IsBalancedRainbowFreeColorable H k) :
    IsKRainbowFreeColorable H k := by
  obtain ⟨c, hbal, hrf⟩ := hk
  exact ⟨c, hrf, (isBalancedKColoring_iff.mp hbal).1⟩

/-- On a finite nonempty hypergraph `H`, any balanced rainbow-free color count `k` is positive and
divides `H.order`. -/
theorem IsBalancedRainbowFreeColorable.dvd_order {V : Type*} {H : Hypergraph V} (hV : V(H).Finite)
    (hne : V(H).Nonempty) {k : ℕ} (hk : IsBalancedRainbowFreeColorable H k) :
    1 ≤ k ∧ k ∣ H.order := by
  obtain ⟨c, hbal, -⟩ := hk
  exact hbal.dvd_order hV hne

/-- When `V(H)` is finite, any feasible color count `k` for a balanced rainbow-free coloring of
`H` is at most `H.order`. -/
theorem IsBalancedRainbowFreeColorable.le_order {V : Type*} {H : Hypergraph V} (hV : V(H).Finite)
    {k : ℕ} (hk : IsBalancedRainbowFreeColorable H k) :
    k ≤ H.order :=
  hk.toKRainbowFreeColorable.le_order hV

/-- The *balanced upper chromatic number* `\overline{\chi}_b(H)`: the largest integer `k` for
which there exists a balanced `k`-coloring of `V(H)` without rainbow hyperedges. -/
noncomputable def balancedUpperChromatic {V : Type*} (H : Hypergraph V) : ℕ :=
  sSup {k : ℕ | IsBalancedRainbowFreeColorable H k}

/-- Definitional unfolding of `balancedUpperChromatic`. -/
lemma balancedUpperChromatic_def {V : Type*} (H : Hypergraph V) :
    balancedUpperChromatic H = sSup {k : ℕ | IsBalancedRainbowFreeColorable H k} := by
  rw [balancedUpperChromatic]

/-- When `V(H)` is finite, `balancedUpperChromatic H ≤ H.order`. -/
theorem balancedUpperChromatic_le_order {V : Type*} {H : Hypergraph V} (hV : V(H).Finite) :
    balancedUpperChromatic H ≤ H.order := by
  rw [balancedUpperChromatic_def]
  rcases ({k : ℕ | IsBalancedRainbowFreeColorable H k}).eq_empty_or_nonempty with hemp | hne
  · rw [hemp, csSup_empty]
    exact Nat.zero_le _
  · exact csSup_le hne fun _ hk ↦ hk.le_order hV

/-- When `V(H)` is finite, every `k` satisfying `IsBalancedRainbowFreeColorable H k` is at most
`balancedUpperChromatic H`. -/
theorem le_balancedUpperChromatic {V : Type*} {H : Hypergraph V} (hV : V(H).Finite) {k : ℕ}
    (hk : IsBalancedRainbowFreeColorable H k) :
    k ≤ balancedUpperChromatic H := by
  rw [balancedUpperChromatic_def]
  have hbdd : BddAbove {k : ℕ | IsBalancedRainbowFreeColorable H k} :=
    ⟨H.order, fun _ hm ↦ hm.le_order hV⟩
  exact le_csSup hbdd hk

/-- When `V(H)` is finite and `H` admits at least one balanced rainbow-free coloring,
`balancedUpperChromatic H` is itself attained by a balanced rainbow-free coloring. -/
theorem balancedUpperChromatic_mem {V : Type*} {H : Hypergraph V} (hV : V(H).Finite)
    (hne : {k : ℕ | IsBalancedRainbowFreeColorable H k}.Nonempty) :
    IsBalancedRainbowFreeColorable H (balancedUpperChromatic H) := by
  rw [balancedUpperChromatic_def]
  exact Nat.sSup_mem hne ⟨H.order, fun _ hm ↦ hm.le_order hV⟩

/-- When `V(H)` is finite, `balancedUpperChromatic H ≤ upperChromaticNumber H`. -/
theorem balancedUpperChromatic_le_upperChromaticNumber {V : Type*} {H : Hypergraph V}
    (hV : V(H).Finite) :
    balancedUpperChromatic H ≤ upperChromaticNumber H := by
  rw [balancedUpperChromatic_def]
  rcases ({k : ℕ | IsBalancedRainbowFreeColorable H k}).eq_empty_or_nonempty with hemp | hne
  · rw [hemp, csSup_empty]
    exact Nat.zero_le _
  · exact csSup_le hne fun _ hk ↦ le_upperChromaticNumber hV hk.toKRainbowFreeColorable

/-- On an `r`-uniform hypergraph (`1 ≤ r`) with finite vertex set `V(H)`, the balanced upper
chromatic number is at most `H.upperChromatic 1 (r - 1)`. -/
theorem balancedUpperChromatic_le_upperChromatic {V : Type*} {H : Hypergraph V} {r : ℕ}
    (hV : V(H).Finite) (hu : H.IsUniform r) (hr : 1 ≤ r) :
    balancedUpperChromatic H ≤ H.upperChromatic 1 (r - 1) := by
  rw [← upperChromaticNumber_eq_upperChromatic_of_isUniform hu hr]
  exact balancedUpperChromatic_le_upperChromaticNumber hV

/-- For every even `t ≥ 4` and every `n : ℕ`,
`(t / 2) ^ n ≤ balancedUpperChromatic (geometricCubeHypergraph t n)`. -/
theorem pow_div_two_le_balancedUpperChromatic_geometricCube {t : ℕ} (ht : 4 ≤ t) (heven : Even t)
    (n : ℕ) :
    (t / 2) ^ n ≤ balancedUpperChromatic (geometricCubeHypergraph t n) := by
  let f := montejanoColoring t (by omega) heven n
  have hbal : IsBalancedColoring f := montejanoColoring_isBalanced (by omega) heven n
  have hrf : IsRainbowFree t n f := montejanoColoring_isRainbowFree ht heven n
  have hk : IsBalancedRainbowFreeColorable (geometricCubeHypergraph t n) ((t / 2) ^ n) := by
    refine ⟨Fin.val ∘ f, ?_, ?_⟩
    · have hfk : IsBalancedKColoring (geometricCubeHypergraph t n) ((t / 2) ^ n) f := by
        have hV : V(geometricCubeHypergraph t n) = Set.univ :=
          geometricCubeHypergraph_vertexSet t n
        have hneV : Nonempty (Fin n → Fin t) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
        simpa only [Fintype.card_fin] using
          isBalancedKColoring_of_isBalancedColoring hV hbal
      exact hfk.comp_of_injOn Fin.val_injective.injOn
    · have hhrf : IsHypergraphRainbowFree (geometricCubeHypergraph t n) f :=
        (isRainbowFree_iff_isHypergraphRainbowFree f).mp hrf
      exact hhrf.comp Fin.val
  exact le_balancedUpperChromatic (finite_vertexSet_geometricCubeHypergraph t n) hk

/-- For every even `t ≥ 4`, every `n : ℕ`, and every subspace dimension `m ≥ 1`,
`(t / 2) ^ n ≤ balancedUpperChromatic (combinatorialSubspaceHypergraph t n m)`. -/
theorem pow_div_two_le_balancedUpperChromatic_combinatorialSubspace {t : ℕ} (ht : 4 ≤ t)
    (heven : Even t) (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (t / 2) ^ n ≤ balancedUpperChromatic (combinatorialSubspaceHypergraph t n m) := by
  let f := montejanoColoring t (by omega) heven n
  have hbal : IsBalancedColoring f := montejanoColoring_isBalanced (by omega) heven n
  have hrf : IsRainbowFree t n f := montejanoColoring_isRainbowFree ht heven n
  have hk : IsBalancedRainbowFreeColorable
      (combinatorialSubspaceHypergraph t n m) ((t / 2) ^ n) := by
    refine ⟨Fin.val ∘ f, ?_, ?_⟩
    · have hfk : IsBalancedKColoring (combinatorialSubspaceHypergraph t n m) ((t / 2) ^ n) f := by
        have hV : V(combinatorialSubspaceHypergraph t n m) = Set.univ :=
          combinatorialSubspaceHypergraph_vertexSet t n m
        have hneV : Nonempty (Fin n → Fin t) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
        simpa only [Fintype.card_fin] using
          isBalancedKColoring_of_isBalancedColoring hV hbal
      exact hfk.comp_of_injOn Fin.val_injective.injOn
    · apply IsHypergraphRainbowFree.comp _ Fin.val
      rw [isHypergraphRainbowFree_def, combinatorialSubspaceHypergraph_edgeSet]
      rintro _ ⟨S, rfl⟩ hinj
      let l : Combinatorics.Line (Fin t) (Fin n) :=
        { idxFun := fun j ↦
            match S.idxFun j with
            | Sum.inl a => some a
            | Sum.inr _ => none
          proper := by
            obtain ⟨j₀, hj₀⟩ := S.proper ⟨0, hm⟩
            exact ⟨j₀, by simp [hj₀]⟩ }
      have hline_eq : ∀ a : Fin t, l a = S (fun _ ↦ a) := by
        intro a
        ext j
        simp only [Combinatorics.Line.coe_apply, Combinatorics.Subspace.coe_apply, l]
        rcases S.idxFun j with c | e <;> rfl
      have hmem : Finset.univ.image l ∈ combinatorialLines t n :=
        mem_combinatorialLines.mpr (isCombinatorialLine_iff.mpr ⟨l, rfl⟩)
      apply hrf.no_rainbow_combinatorialLine _ hmem
      rw [isRainbow_iff]
      intro x hx y hy hxy
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hy
      rw [hline_eq a, hline_eq b] at hxy ⊢
      exact hinj (Set.mem_range_self _) (Set.mem_range_self _) hxy
  exact le_balancedUpperChromatic (finite_vertexSet_combinatorialSubspaceHypergraph t n m) hk

/-- No function `f : ℕ → ℕ` can uniformly bound `\overline{\chi}_b(C_t^n)` for large `n` when
`t ≥ 4` is even. -/
theorem not_exists_uniform_bound_balancedUpperChromatic {t : ℕ} (ht : 4 ≤ t) (heven : Even t)
    (f : ℕ → ℕ) (N : ℕ) :
    ∃ n ≥ N, f t < balancedUpperChromatic (geometricCubeHypergraph t n) := by
  let n : ℕ := max N (f t)
  refine ⟨n, le_max_left _ _, ?_⟩
  have h1 : f t < 2 ^ n := lt_of_le_of_lt (le_max_right N (f t)) Nat.lt_two_pow_self
  have h2 : 2 ^ n ≤ (t / 2) ^ n := Nat.pow_le_pow_left (by omega) n
  have h3 : (t / 2) ^ n ≤ balancedUpperChromatic (geometricCubeHypergraph t n) :=
    pow_div_two_le_balancedUpperChromatic_geometricCube ht heven n
  omega

/-- Any vertex coloring `c` of an `r`-uniform hypergraph `H` that uses strictly fewer than `r`
colors on `V(H)` is automatically rainbow-free. -/
theorem IsHypergraphRainbowFree.of_encard_image_lt_of_isUniform {V C : Type*} {H : Hypergraph V}
    {r : ℕ} (hu : H.IsUniform r) {c : V → C} (hlt : (c '' V(H)).encard < (r : ℕ∞)) :
    IsHypergraphRainbowFree H c := by
  intro e he hinj
  have hsub : c '' e ⊆ c '' V(H) := Set.image_mono (H.subset_vertexSet_of_mem_edgeSet he)
  have he_fin : e.Finite := hu.finite_of_mem he
  have hr_eq : e.encard = (r : ℕ∞) := by
    rw [he_fin.cast_ncard_eq.symm, hu.ncard_eq he]
  have hle : (r : ℕ∞) ≤ (c '' V(H)).encard := by
    rw [← hr_eq, ← hinj.encard_image]
    exact Set.encard_le_encard hsub
  exact not_le_of_gt hlt hle

/-- Whenever `2 ≤ t` and `1 ≤ n`, no `t ^ n`-coloring of `geometricCubeHypergraph t n` is
rainbow-free, so `balancedUpperChromatic (geometricCubeHypergraph t n) ≤ t ^ n - 1`. -/
theorem balancedUpperChromatic_geometricCube_le_pow_sub_one {t n : ℕ} (ht : 2 ≤ t) (hn : 1 ≤ n) :
    balancedUpperChromatic (geometricCubeHypergraph t n) ≤ t ^ n - 1 := by
  have hle_ord : balancedUpperChromatic (geometricCubeHypergraph t n) ≤ t ^ n := by
    simpa only [order_geometricCubeHypergraph] using
      balancedUpperChromatic_le_order (finite_vertexSet_geometricCubeHypergraph t n)
  set K : ℕ := balancedUpperChromatic (geometricCubeHypergraph t n)
  have hpos : 1 ≤ t ^ n := Nat.one_le_pow n t (by omega)
  by_contra hgt
  have hKeq : K = t ^ n := by omega
  have hne : {k : ℕ | IsBalancedRainbowFreeColorable (geometricCubeHypergraph t n) k}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hK0 : K = 0 := by
      simp only [K, balancedUpperChromatic_def, hemp, csSup_empty, Nat.bot_eq_zero]
    omega
  have hmem := balancedUpperChromatic_mem (finite_vertexSet_geometricCubeHypergraph t n) hne
  change IsBalancedRainbowFreeColorable (geometricCubeHypergraph t n) K at hmem
  rw [hKeq] at hmem
  obtain ⟨c, hbal, hrf⟩ := hmem
  have hS : (((Finset.univ.image c : Finset ℕ) : Set ℕ)) =
      c '' V(geometricCubeHypergraph t n) := by
    rw [geometricCubeHypergraph_vertexSet, ← Finset.coe_univ, Finset.coe_image]
  have hcard : (Finset.univ.image c).card = (Finset.univ : Finset (Fin n → Fin t)).card := by
    have henc : (((Finset.univ.image c).card : ℕ) : ℕ∞) = ((t ^ n : ℕ) : ℕ∞) := by
      rw [← Set.encard_coe_eq_coe_finsetCard, hS, (isBalancedKColoring_iff.mp hbal).1]
    have hpow : (Finset.univ.image c).card = t ^ n := Nat.cast_injective henc
    rw [hpow, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hinj : Set.InjOn c ((Finset.univ : Finset (Fin n → Fin t)) : Set (Fin n → Fin t)) :=
    Finset.card_image_iff.mp hcard
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let l : Combinatorics.Line (Fin t) (Fin n) := Combinatorics.Line.diagonal (Fin t) (Fin n)
  have hmem_geom : Finset.univ.image l ∈ Combinatorics.geometricLines t n :=
    l.image_mem_geometricLines
  apply hrf _ (coe_mem_geometricCubeHypergraph_edgeSet.mpr hmem_geom)
  exact hinj.mono (by simp)

end BalancedUpperChromatic

end Papers.arxiv_2403_13726
