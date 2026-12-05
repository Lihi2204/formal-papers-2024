module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Su Gao, Ruijun Wang, Tianhao Wang,
   "Continuous Edge Chromatic Numbers of Abelian Group Actions", arXiv:2406.02825v1,
   https://arxiv.org/abs/2406.02825v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Descriptive.ContinuousColoring
public import PaperLib.SetTheory.Descriptive.TorusFactor

import Mathlib.Data.ZMod.Basic

/-!
# Strict Lower Bound on the Continuous Edge Chromatic Number of `F(2^(ℤ^n))`

This module formalizes Section 3 of `arXiv:2406.02825v1` (Gao, Wang, and Wang, 2024) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`): for every finite symmetric
generating set $S \subseteq \mathbb{Z}^n \setminus \{0\}$, the Schreier graph
`Descriptive.schreierGraph (A := Bool) (S : Set (Fin n → ℤ))` on the free part
$F(2^{\mathbb{Z}^n})$ admits no continuous perfect matching, and for $n \ge 1$ its continuous
chromatic index strictly exceeds its ordinary chromatic index $|S|$:
$$
  \chi'(F(S, 2^{\mathbb{Z}^n})) = |S| < |S| + 1 \le \chi'_c(F(S, 2^{\mathbb{Z}^n})).
$$

## Main declarations

- `Papers.arxiv_2406_02825.sft_torus_factor`: SFT torus-factor theorem over any finite discrete
  alphabet `A` (without an `[Inhabited A]` assumption).
- `Papers.arxiv_2406_02825.matchingForbiddenPattern`: two-position forbidden pattern supported on
  `{0, s₁}` encoding an inconsistent local matching direction on a finite symmetric set `S ⊆ ℤ^n`,
  with `matchingForbiddenPattern_def`, `matchingForbiddenPattern_support`, and
  `matchingForbiddenPattern_config`.
- `Papers.arxiv_2406_02825.matchingSFT`: subshift of finite type over `{s : Fin n → ℤ // s ∈ S}`
  whose configurations encode shift-invariant perfect matchings on `ℤ^n`, with `matchingSFT_def`,
  `matchingSFT_isOfFiniteType`, and `mem_matchingSFT_iff`.
- `Papers.arxiv_2406_02825.not_exists_isContinuousPerfectMatching_schreierGraph`: no finite
  symmetric loopless Schreier graph on $F(2^{\mathbb{Z}^n})$ admits a continuous perfect matching
  (establishing `\label{thm:ncpm}` in sharper generality without needing `closure S = ⊤`).
- `Papers.arxiv_2406_02825.chromaticNumber_lineGraph_schreierGraph_eq_card`: exact ordinary
  chromatic index $\chi'(F(S, 2^{\mathbb{Z}^n})) = |S|$.
- `Papers.arxiv_2406_02825.card_add_one_le_contEdgeChromaticNumber_schreierGraph`: for every
  nonempty finite symmetric $S \subseteq \mathbb{Z}^n \setminus \{0\}$,
  $|S| + 1 \le \chi'_c(F(S, 2^{\mathbb{Z}^n}))$.
- Strict separation $\chi'(F(S, 2^{\mathbb{Z}^n})) < \chi'_c(F(S, 2^{\mathbb{Z}^n}))$:
  `Papers.arxiv_2406_02825.chromaticNumber_lineGraph_lt_contEdgeChromaticNumber_schreierGraph`
  and
`Papers.arxiv_2406_02825.chromaticNumber_lineGraph_lt_contEdgeChromaticNumber_of_closure_eq_top`
- `Papers.arxiv_2406_02825.lowerBound_two_dim_witness`: joint non-vacuity witness on
  $\mathbb{Z}^2$ with the standard generating set $S = \{\pm \mathbf{e}_0, \pm \mathbf{e}_1\}$.

## Source correspondence

- Source file: `main.tex` (lines 217–308), `arXiv:2406.02825v1`.
- `\label{thm:weakneg}` (lines 272–276): `Papers.arxiv_2406_02825.sft_torus_factor`.
- `\label{thm:ncpm}` (lines 281–282): `Papers.arxiv_2406_02825.matchingForbiddenPattern`,
  `Papers.arxiv_2406_02825.matchingSFT`, `Papers.arxiv_2406_02825.matchingSFT_isOfFiniteType`,
  `Papers.arxiv_2406_02825.mem_matchingSFT_iff`,
  `Papers.arxiv_2406_02825.not_exists_isContinuousPerfectMatching_schreierGraph`.
- `\label{cor:lb}` (lines 302–307):
  `Papers.arxiv_2406_02825.chromaticNumber_lineGraph_schreierGraph_eq_card`,
  `Papers.arxiv_2406_02825.card_add_one_le_contEdgeChromaticNumber_schreierGraph`,
  `Papers.arxiv_2406_02825.chromaticNumber_lineGraph_lt_contEdgeChromaticNumber_schreierGraph`,
`Papers.arxiv_2406_02825.chromaticNumber_lineGraph_lt_contEdgeChromaticNumber_of_closure_eq_top`
- Non-vacuity witness: `Papers.arxiv_2406_02825.lowerBound_two_dim_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_02825

open Descriptive PaperLib.Descriptive PaperLib.SimpleGraph

section TorusFactor

/-- If a subshift of finite type `Y ⊆ A^(Fin n → ℤ)` over a finite discrete alphabet `A` receives
a continuous shift-equivariant map `θ : addFreePart Bool (Fin n → ℤ) → Y`, then for every
modulus vector `q : Fin n → ℕ` with `2 ≤ q i` for all `i`, there exists `K : ℕ` such that for
every `k ≥ K` there is a torus map `φ : ((i : Fin n) → ZMod (q i ^ k)) → A` respecting `Y`. -/
@[nolint unusedArguments]
theorem sft_torus_factor
    {A : Type*} [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    {n : ℕ} {Y : SymbolicDynamics.FullShift.Subshift A (Fin n → ℤ)}
    (hY : ∀ [Inhabited A], Y.IsOfFiniteType)
    (θ : addFreePart Bool (Fin n → ℤ) → Y) (hθ_cont : Continuous θ)
    (hθ_eqv : ∀ (g : Fin n → ℤ) (x : addFreePart Bool (Fin n → ℤ)),
      (θ (freeShift g x)).1 = SymbolicDynamics.FullShift.shift g (θ x).1) :
    ∀ q : Fin n → ℕ, (∀ i : Fin n, 2 ≤ q i) →
      ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
        ∃ φ : ((i : Fin n) → ZMod (q i ^ k)) → A, Y.RespectedByTorus φ := by
  rcases isEmpty_or_nonempty A with hA | hA
  · obtain ⟨x₀⟩ := (nontrivial_addFreePart_bool_intVec n).to_nonempty
    exact False.elim (hA.false ((θ x₀).1 0))
  · have : Inhabited A := ⟨@Classical.arbitrary A hA⟩
    exact exists_torus_map_respects_of_continuous_equivariant hY θ hθ_cont hθ_eqv

end TorusFactor

section MatchingSFT

/-- For a symmetric finite set `S : Finset (Fin n → ℤ)` and elements `s₁, s₂ ∈ S`, the
two-position pattern on `Fin n → ℤ` supported on `{0, s₁.1}` mapping `0 ↦ s₁` and
`s₁.1 ↦ -s₂` (when `s₁.1 ≠ 0`). -/
def matchingForbiddenPattern {n : ℕ} {S : Finset (Fin n → ℤ)} (hSymm : ∀ s ∈ S, -s ∈ S)
    [Inhabited {s : Fin n → ℤ // s ∈ S}] (s₁ s₂ : {s : Fin n → ℤ // s ∈ S}) :
    SymbolicDynamics.FullShift.Pattern {s : Fin n → ℤ // s ∈ S} (Fin n → ℤ) where
  config g :=
    if g = 0 then s₁
    else if g = s₁.1 then ⟨-s₂.1, hSymm s₂.1 s₂.2⟩
    else default
  support := {0, s₁.1}
  condition g hg := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hg
    simp [hg.1, hg.2]

/-- Definitional expansion of `Papers.arxiv_2406_02825.matchingForbiddenPattern`. -/
lemma matchingForbiddenPattern_def {n : ℕ} {S : Finset (Fin n → ℤ)} (hSymm : ∀ s ∈ S, -s ∈ S)
    [Inhabited {s : Fin n → ℤ // s ∈ S}] (s₁ s₂ : {s : Fin n → ℤ // s ∈ S}) :
    matchingForbiddenPattern hSymm s₁ s₂ =
      { config := fun g ↦
          if g = 0 then s₁
          else if g = s₁.1 then ⟨-s₂.1, hSymm s₂.1 s₂.2⟩
          else default
        support := {0, s₁.1}
        condition := fun g hg ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hg
          simp [hg.1, hg.2] } := by rfl

/-- The support of `Papers.arxiv_2406_02825.matchingForbiddenPattern hSymm s₁ s₂` is
`{0, s₁.1}`. -/
@[simp, grind =] lemma matchingForbiddenPattern_support {n : ℕ} {S : Finset (Fin n → ℤ)}
    (hSymm : ∀ s ∈ S, -s ∈ S) [Inhabited {s : Fin n → ℤ // s ∈ S}]
    (s₁ s₂ : {s : Fin n → ℤ // s ∈ S}) :
    (matchingForbiddenPattern hSymm s₁ s₂).support = ({0, s₁.1} : Finset (Fin n → ℤ)) := by rfl

/-- Coordinatewise evaluation of
`Papers.arxiv_2406_02825.matchingForbiddenPattern hSymm s₁ s₂`. -/
@[simp, grind =] lemma matchingForbiddenPattern_config {n : ℕ} {S : Finset (Fin n → ℤ)}
    (hSymm : ∀ s ∈ S, -s ∈ S) [Inhabited {s : Fin n → ℤ // s ∈ S}]
    (s₁ s₂ : {s : Fin n → ℤ // s ∈ S}) (g : Fin n → ℤ) :
    (matchingForbiddenPattern hSymm s₁ s₂).config g =
      if g = 0 then s₁
      else if g = s₁.1 then ⟨-s₂.1, hSymm s₂.1 s₂.2⟩
      else default := by rfl

/-- The subshift of finite type over `{s : Fin n → ℤ // s ∈ S}` obtained by forbidding all
inconsistent two-position matching patterns `matchingForbiddenPattern hSymm s₁ s₂` with
`s₁ ≠ s₂`. -/
def matchingSFT {n : ℕ} {S : Finset (Fin n → ℤ)} (hSymm : ∀ s ∈ S, -s ∈ S)
    [Inhabited {s : Fin n → ℤ // s ∈ S}] :
    SymbolicDynamics.FullShift.Subshift {s : Fin n → ℤ // s ∈ S} (Fin n → ℤ) :=
  SymbolicDynamics.FullShift.Subshift.ofForbidden
    {p | ∃ s₁ s₂ : {s : Fin n → ℤ // s ∈ S}, s₁ ≠ s₂ ∧
      p = matchingForbiddenPattern hSymm s₁ s₂}

/-- Definitional expansion of `Papers.arxiv_2406_02825.matchingSFT`. -/
lemma matchingSFT_def {n : ℕ} {S : Finset (Fin n → ℤ)} (hSymm : ∀ s ∈ S, -s ∈ S)
    [Inhabited {s : Fin n → ℤ // s ∈ S}] :
    matchingSFT hSymm =
      SymbolicDynamics.FullShift.Subshift.ofForbidden
        {p | ∃ s₁ s₂ : {s : Fin n → ℤ // s ∈ S}, s₁ ≠ s₂ ∧
          p = matchingForbiddenPattern hSymm s₁ s₂} := by rfl

/-- `Papers.arxiv_2406_02825.matchingSFT hSymm` is a subshift of finite type. -/
theorem matchingSFT_isOfFiniteType {n : ℕ} {S : Finset (Fin n → ℤ)} (hSymm : ∀ s ∈ S, -s ∈ S)
    [Inhabited {s : Fin n → ℤ // s ∈ S}] :
    (matchingSFT hSymm).IsOfFiniteType := by
  classical
  let A := {s : Fin n → ℤ // s ∈ S}
  let F : Finset (SymbolicDynamics.FullShift.Pattern A (Fin n → ℤ)) :=
    (Finset.univ : Finset A).offDiag.image (fun p ↦ matchingForbiddenPattern hSymm p.1 p.2)
  refine ⟨F, ?_⟩
  rw [matchingSFT_def]
  congr 1
  ext p
  simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_offDiag, Finset.mem_univ, true_and,
    Prod.exists, Set.mem_ofPred_eq, F]
  exact ⟨fun ⟨s₁, s₂, hne, hpeq⟩ ↦ ⟨s₁, s₂, hne, hpeq.symm⟩,
    fun ⟨s₁, s₂, hne, hpeq⟩ ↦ ⟨s₁, s₂, hne, hpeq.symm⟩⟩

/-- When `0 ∉ S`, a configuration `x : (Fin n → ℤ) → {s // s ∈ S}` belongs to
`Papers.arxiv_2406_02825.matchingSFT hSymm` iff it satisfies the local involution law
`x (g + (x g).1) = -(x g)` at every `g : Fin n → ℤ`. -/
@[simp, grind =] theorem mem_matchingSFT_iff {n : ℕ} {S : Finset (Fin n → ℤ)}
    (hSymm : ∀ s ∈ S, -s ∈ S) (h0 : (0 : Fin n → ℤ) ∉ S)
    [Inhabited {s : Fin n → ℤ // s ∈ S}]
    {x : (Fin n → ℤ) → {s : Fin n → ℤ // s ∈ S}} :
    x ∈ matchingSFT hSymm ↔
      ∀ g : Fin n → ℤ, x (g + (x g).1) = ⟨-(x g).1, hSymm (x g).1 (x g).2⟩ := by
  rw [matchingSFT_def, SymbolicDynamics.FullShift.Subshift.mem_ofForbidden_iff]
  constructor
  · intro hx g
    let s₁ := x g
    let t := x (g + s₁.1)
    let s₂ : {s : Fin n → ℤ // s ∈ S} := ⟨-t.1, hSymm t.1 t.2⟩
    have hs₁_ne : s₁.1 ≠ 0 := fun h ↦ h0 (h ▸ s₁.2)
    by_contra hne_val
    have hsne : s₁ ≠ s₂ := fun heq ↦ hne_val <| Subtype.ext <| by
      have h1 : s₁.1 = -t.1 := congrArg Subtype.val heq
      have h2 : t.1 = -s₁.1 := by rw [h1, neg_neg]
      exact h2
    refine hx (matchingForbiddenPattern hSymm s₁ s₂) ⟨s₁, s₂, hsne, rfl⟩ g ?_
    rw [SymbolicDynamics.FullShift.Pattern.occursInAt_iff, matchingForbiddenPattern_support]
    intro h hh
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl
    · simp [s₁]
    · simp only [matchingForbiddenPattern_config, hs₁_ne, ↓reduceIte]
      exact Subtype.ext (by simp [s₂, t])
  · intro hx p ⟨s₁, s₂, hsne, hpeq⟩ g hoc
    subst hpeq
    have hs₁_ne : s₁.1 ≠ 0 := fun h ↦ h0 (h ▸ s₁.2)
    rw [SymbolicDynamics.FullShift.Pattern.occursInAt_iff, matchingForbiddenPattern_support] at hoc
    have h_at0 : x g = s₁ := by simpa using hoc 0 (Finset.mem_insert_self 0 _)
    have h_ats₁ : x (g + s₁.1) = ⟨-s₂.1, hSymm s₂.1 s₂.2⟩ := by
      simpa [hs₁_ne] using hoc s₁.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self s₁.1))
    have h_inv := hx g
    rw [h_at0] at h_inv
    exact hsne (Subtype.ext (neg_injective (congrArg Subtype.val (h_inv.symm.trans h_ats₁))))

end MatchingSFT

section LowerBound

private lemma isOfFiniteType_change_inhabited {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] {n : ℕ} {Y : SymbolicDynamics.FullShift.Subshift A (Fin n → ℤ)}
    (inst₁ inst₂ : Inhabited A)
    (hY : @SymbolicDynamics.FullShift.Subshift.IsOfFiniteType A (Fin n → ℤ) _ _ inst₁ _ _ Y) :
    @SymbolicDynamics.FullShift.Subshift.IsOfFiniteType A (Fin n → ℤ) _ _ inst₂ _ _ Y := by
  classical
  rcases (@SymbolicDynamics.FullShift.Subshift.isOfFiniteType_iff A (Fin n → ℤ) _ _ inst₁ _ _ Y).mp
      hY with ⟨F, hYF⟩
  let redefault (p : @SymbolicDynamics.FullShift.Pattern A (Fin n → ℤ) inst₁) :
      @SymbolicDynamics.FullShift.Pattern A (Fin n → ℤ) inst₂ :=
    { config := fun g ↦
        if g ∈ @SymbolicDynamics.FullShift.Pattern.support _ _ inst₁ p then
          @SymbolicDynamics.FullShift.Pattern.config _ _ inst₁ p g
        else @default A inst₂
      support := @SymbolicDynamics.FullShift.Pattern.support _ _ inst₁ p
      condition := fun g hg ↦ ite_eq_right hg }
  have hoc_iff : ∀ (q : @SymbolicDynamics.FullShift.Pattern A (Fin n → ℤ) inst₁)
      (x : (Fin n → ℤ) → A) (g : Fin n → ℤ),
      @SymbolicDynamics.FullShift.Pattern.occursInAt A (Fin n → ℤ) inst₂ _ (redefault q) x g ↔
        @SymbolicDynamics.FullShift.Pattern.occursInAt A (Fin n → ℤ) inst₁ _ q x g := by
    intro q x g
    rw [@SymbolicDynamics.FullShift.Pattern.occursInAt_iff A (Fin n → ℤ) inst₂ _ _,
      @SymbolicDynamics.FullShift.Pattern.occursInAt_iff A (Fin n → ℤ) inst₁ _ _]
    change (∀ h ∈ @SymbolicDynamics.FullShift.Pattern.support _ _ inst₁ q, x (g + h) =
        if h ∈ @SymbolicDynamics.FullShift.Pattern.support _ _ inst₁ q then
          @SymbolicDynamics.FullShift.Pattern.config _ _ inst₁ q h
        else @default A inst₂) ↔ _
    exact forall₂_congr fun u hu ↦ by simp [hu]
  refine (@SymbolicDynamics.FullShift.Subshift.isOfFiniteType_iff A (Fin n → ℤ) _ _ inst₂ _ _ Y).mpr
    ⟨F.image redefault, ?_⟩
  rw [hYF]
  ext x
  simp only [@SymbolicDynamics.FullShift.Subshift.mem_ofForbidden_iff A (Fin n → ℤ) _ _ inst₂,
    @SymbolicDynamics.FullShift.Subshift.mem_ofForbidden_iff A (Fin n → ℤ) _ _ inst₁,
    Finset.mem_coe, Finset.mem_image]
  constructor
  · rintro h p ⟨q, hq, rfl⟩ g hoc
    exact h q hq g ((hoc_iff q x g).mp hoc)
  · intro h q hq g hoc
    exact h (redefault q) ⟨q, hq, rfl⟩ g ((hoc_iff q x g).mpr hoc)

/-- No finite symmetric loopless Schreier graph on the binary Bernoulli free part
`Descriptive.addFreePart Bool (Fin n → ℤ)` admits a continuous perfect matching. -/
theorem not_exists_isContinuousPerfectMatching_schreierGraph {n : ℕ}
    (S : Finset (Fin n → ℤ)) (hSymm : ∀ s ∈ S, -s ∈ S) (h0 : (0 : Fin n → ℤ) ∉ S) :
    ¬ ∃ μ, IsContinuousPerfectMatching (schreierGraph (A := Bool) (S : Set (Fin n → ℤ))) μ := by
  rintro ⟨μ, hμ⟩
  rcases S.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
  · obtain ⟨x₀⟩ := (nontrivial_addFreePart_bool_intVec n).to_nonempty
    rcases (schreierGraph_adj_iff.mp (hμ.adj x₀)).2 with ⟨s, hs, _⟩
    simp at hs
  · let A := {s : Fin n → ℤ // s ∈ S}
    have inst₀ : Inhabited A := ⟨⟨s₀, hs₀⟩⟩
    have hex : ∀ x : addFreePart Bool (Fin n → ℤ), ∃ s : A, freeShift s.1 x = μ x := fun x ↦ by
      rcases (schreierGraph_adj_iff.mp (hμ.adj x)).2 with ⟨s, hs, h1 | h2⟩
      · exact ⟨⟨s, hs⟩, h1⟩
      · exact ⟨⟨-s, hSymm s hs⟩, h2⟩
    let η : addFreePart Bool (Fin n → ℤ) → A := fun x ↦ (hex x).choose
    have hη_spec : ∀ x, freeShift (η x).1 x = μ x := fun x ↦ (hex x).choose_spec
    have hη_eq_iff : ∀ x (s : A), η x = s ↔ freeShift s.1 x = μ x := fun x s ↦
      ⟨fun h ↦ h ▸ hη_spec x,
        fun h ↦ Subtype.ext (freeShift_eq_iff_eq.mp ((hη_spec x).trans h.symm))⟩
    have hη_closed : ∀ s : A, IsClosed (η ⁻¹' {s}) := fun s ↦ by
      have heq : η ⁻¹' {s} = {x | freeShift s.1 x = μ x} := Set.ext (fun x ↦ hη_eq_iff x s)
      rw [heq]
      exact isClosed_eq (continuous_freeShift s.1) hμ.continuous
    have hη_cont : Continuous η := by
      rw [continuous_discrete_rng]
      intro s
      have hcompl : (η ⁻¹' {s})ᶜ = ⋃ t : {t : A // t ≠ s}, η ⁻¹' {t.1} := by
        ext x
        simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion]
        exact ⟨fun h ↦ ⟨⟨η x, h⟩, rfl⟩, fun ⟨t, ht⟩ ↦ ht ▸ t.2⟩
      rw [← isClosed_compl_iff, hcompl]
      exact isClosed_iUnion_of_finite fun t ↦ hη_closed t.1
    have hη_inv : ∀ x, η (freeShift (η x).1 x) = ⟨-(η x).1, hSymm (η x).1 (η x).2⟩ := fun x ↦ by
      rw [hη_eq_iff, freeShift_neg_add, hη_spec x, hμ.involutive x]
    let Y : SymbolicDynamics.FullShift.Subshift A (Fin n → ℤ) := @matchingSFT n S hSymm inst₀
    let θ : addFreePart Bool (Fin n → ℤ) → Y := fun x ↦
      ⟨fun g ↦ η (freeShift g x), (@mem_matchingSFT_iff n S hSymm h0 inst₀ _).mpr fun g ↦ by
        rw [add_comm g, freeShift_add]
        exact hη_inv (freeShift g x)⟩
    have hθ_cont : Continuous θ :=
      Continuous.subtype_mk (continuous_pi fun g ↦ hη_cont.comp (continuous_freeShift g)) _
    have hθ_eqv : ∀ (g : Fin n → ℤ) (x : addFreePart Bool (Fin n → ℤ)),
        (θ (freeShift g x)).1 = SymbolicDynamics.FullShift.shift g (θ x).1 := fun g x ↦ by
      ext h; simp only [θ, SymbolicDynamics.FullShift.shift_apply, ← freeShift_add, add_comm]
    have hY_sft : ∀ [inst : Inhabited A],
        @SymbolicDynamics.FullShift.Subshift.IsOfFiniteType A (Fin n → ℤ) _ _ inst _ _ Y :=
      fun {inst} ↦ isOfFiniteType_change_inhabited inst₀ inst
        (@matchingSFT_isOfFiniteType n S hSymm inst₀)
    obtain ⟨K, hK⟩ := sft_torus_factor hY_sft θ hθ_cont hθ_eqv (fun _ ↦ 3) (fun _ ↦ by decide)
    let k : ℕ := max K (S.sup intVecSupNorm + 1)
    obtain ⟨φ, hφ⟩ := hK k (le_max_left _ _)
    rw [SymbolicDynamics.FullShift.Subshift.respectedByTorus_iff,
      @mem_matchingSFT_iff n S hSymm h0 inst₀ _] at hφ
    let P : Fin n → ℕ := fun _ ↦ 3 ^ k
    let T := (i : Fin n) → ZMod (P i)
    have hP_pos : ∀ i : Fin n, 0 < P i := fun _ ↦ pow_pos (by decide : 0 < 3) k
    have : ∀ i : Fin n, NeZero (P i) := fun i ↦ ⟨(hP_pos i).ne'⟩
    let μT : T → T := fun z ↦ intTorusProj P (φ z).1 + z
    have hμT_ne : ∀ z : T, μT z ≠ z := fun z hz ↦ by
      have hdvd := (intTorusProj_eq_zero_iff P (φ z).1).mp
        (add_right_cancel (hz.trans (zero_add z).symm))
      have hne0 : (φ z).1 ≠ 0 := fun h ↦ h0 (h ▸ (φ z).2)
      obtain ⟨i, hi⟩ : ∃ i : Fin n, (φ z).1 i ≠ 0 := by
        by_contra hall; push Not at hall; exact hne0 (funext hall)
      have hle_abs : 3 ^ k ≤ ((φ z).1 i).natAbs :=
        Nat.le_of_dvd (Int.natAbs_pos.mpr hi) (Int.natCast_dvd.mp (hdvd i))
      have hle_sup : ((φ z).1 i).natAbs ≤ S.sup intVecSupNorm :=
        (natAbs_le_intVecSupNorm (φ z).1 i).trans (Finset.le_sup (f := intVecSupNorm) (φ z).2)
      have hlt_pow : k < 3 ^ k := Nat.lt_pow_self (by decide : 1 < 3)
      have hsup_lt : S.sup intVecSupNorm < k :=
        lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
      omega
    have hμT_inv : ∀ z : T, μT (μT z) = z := fun z ↦ by
      obtain ⟨g, rfl⟩ := intTorusProj_surjective P z
      have hstep : μT (intTorusProj P g) = intTorusProj P (g + (φ (intTorusProj P g)).1) := by
        dsimp [μT]; rw [map_add, add_comm]
      rw [hstep]
      have hφ_step := hφ g
      dsimp [μT]
      rw [hφ_step, map_neg, ← hstep]; dsimp [μT]; rw [neg_add_cancel_left]
    have heven : Even (Finset.univ : Finset T).card :=
      Combinatorics.Grid.even_card_of_involution (Finset.univ : Finset T) μT
        (fun _ _ ↦ Finset.mem_univ _) (fun z _ ↦ hμT_inv z) (fun z _ ↦ hμT_ne z)
    have hcard : (Finset.univ : Finset T).card = (3 ^ k) ^ n := by
      rw [Finset.card_univ, Fintype.card_pi]; simp [P, ZMod.card]
    have hodd : Odd ((3 ^ k) ^ n) := (Odd.pow (by decide : Odd 3)).pow
    rw [hcard] at heven
    exact (Nat.not_even_iff_odd.mpr hodd) heven


/-- The ordinary chromatic index of `Descriptive.schreierGraph (A := Bool) (S : Set (Fin n → ℤ))`
equals `S.card` for every finite symmetric loopless subset `S ⊆ ℤ^n \ {0}`. -/
theorem chromaticNumber_lineGraph_schreierGraph_eq_card {n : ℕ}
    (S : Finset (Fin n → ℤ)) (hSymm : ∀ s ∈ S, -s ∈ S) (h0 : (0 : Fin n → ℤ) ∉ S) :
    (schreierGraph (A := Bool) (S : Set (Fin n → ℤ))).lineGraph.chromaticNumber = S.card :=
  chromaticNumber_lineGraph_schreierGraph_bool S hSymm h0

/-- For any nonempty finite symmetric subset `S ⊆ ℤ^n \ {0}`, the continuous chromatic index of
`Descriptive.schreierGraph (A := Bool) (S : Set (Fin n → ℤ))` is at least `S.card + 1`. -/
theorem card_add_one_le_contEdgeChromaticNumber_schreierGraph {n : ℕ}
    (S : Finset (Fin n → ℤ)) (hSymm : ∀ s ∈ S, -s ∈ S) (h0 : (0 : Fin n → ℤ) ∉ S)
    (hSne : S.Nonempty) :
    ((S.card + 1 : ℕ) : ℕ∞) ≤
      contEdgeChromaticNumber (schreierGraph (A := Bool) (S : Set (Fin n → ℤ))) := by
  rw [le_contEdgeChromaticNumber_iff]
  intro k hk
  rw [Nat.cast_le]
  by_contra! hlt
  have hcol :
      ContinuousEdgeColorable (schreierGraph (A := Bool) (S : Set (Fin n → ℤ))) S.card :=
    hk.mono_le (Nat.le_of_lt_succ hlt)
  exact not_exists_isContinuousPerfectMatching_schreierGraph S hSymm h0
    (exists_isContinuousPerfectMatching_of_continuousEdgeColorable S hSymm h0 hSne hcol)

/-- For any nonempty finite symmetric subset `S ⊆ ℤ^n \ {0}`, the continuous chromatic index of
`Descriptive.schreierGraph (A := Bool) (S : Set (Fin n → ℤ))` strictly exceeds its ordinary
chromatic index. -/
theorem chromaticNumber_lineGraph_lt_contEdgeChromaticNumber_schreierGraph {n : ℕ}
    (S : Finset (Fin n → ℤ)) (hSymm : ∀ s ∈ S, -s ∈ S) (h0 : (0 : Fin n → ℤ) ∉ S)
    (hSne : S.Nonempty) :
    (schreierGraph (A := Bool) (S : Set (Fin n → ℤ))).lineGraph.chromaticNumber <
      contEdgeChromaticNumber (schreierGraph (A := Bool) (S : Set (Fin n → ℤ))) := by
  rw [chromaticNumber_lineGraph_schreierGraph_eq_card S hSymm h0]
  exact lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self S.card))
    (card_add_one_le_contEdgeChromaticNumber_schreierGraph S hSymm h0 hSne)

/-- For `n ≥ 1` and any finite symmetric generating set `S ⊆ ℤ^n \ {0}` of `ℤ^n`, the continuous
chromatic index of `Descriptive.schreierGraph (A := Bool) (S : Set (Fin n → ℤ))` strictly exceeds
its ordinary chromatic index. -/
theorem chromaticNumber_lineGraph_lt_contEdgeChromaticNumber_of_closure_eq_top {n : ℕ}
    (hn : 1 ≤ n) (S : Finset (Fin n → ℤ)) (hSymm : ∀ s ∈ S, -s ∈ S)
    (h0 : (0 : Fin n → ℤ) ∉ S) (hGen : AddSubgroup.closure (S : Set (Fin n → ℤ)) = ⊤) :
    (schreierGraph (A := Bool) (S : Set (Fin n → ℤ))).lineGraph.chromaticNumber <
      contEdgeChromaticNumber (schreierGraph (A := Bool) (S : Set (Fin n → ℤ))) := by
  have hSne : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    subst hempty
    rw [Finset.coe_empty, AddSubgroup.closure_empty] at hGen
    have he : Combinatorics.Grid.stdBasisVec n ⟨0, hn⟩ ∈ (⊥ : AddSubgroup (Fin n → ℤ)) := by
      rw [hGen]; exact AddSubgroup.mem_top _
    exact Combinatorics.Grid.stdBasisVec_ne_zero ⟨0, hn⟩ (AddSubgroup.mem_bot.mp he)
  exact chromaticNumber_lineGraph_lt_contEdgeChromaticNumber_schreierGraph S hSymm h0 hSne

end LowerBound

section Witnesses

/-- Non-vacuity witness: on `ℤ²` with the standard generating set `S = {±e₀, ±e₁}`, the standing
hypotheses `1 ≤ 2`, symmetry, `0 ∉ S`, and `AddSubgroup.closure (S : Set (Fin 2 → ℤ)) = ⊤` hold
jointly, yielding `S.card = 4`, no continuous perfect matching, ordinary chromatic index `4`,
continuous chromatic index at least `5`, and strict separation `χ' < χ'_c`. -/
theorem lowerBound_two_dim_witness :
    ∃ S : Finset (Fin 2 → ℤ),
      1 ≤ (2 : ℕ) ∧ (∀ s ∈ S, -s ∈ S) ∧ (0 : Fin 2 → ℤ) ∉ S ∧
      AddSubgroup.closure (S : Set (Fin 2 → ℤ)) = ⊤ ∧ S.card = 4 ∧
      (schreierGraph (A := Bool) (S : Set (Fin 2 → ℤ))).lineGraph.chromaticNumber = 4 ∧
      (5 : ℕ∞) ≤ contEdgeChromaticNumber (schreierGraph (A := Bool) (S : Set (Fin 2 → ℤ))) ∧
      (schreierGraph (A := Bool) (S : Set (Fin 2 → ℤ))).lineGraph.chromaticNumber <
        contEdgeChromaticNumber (schreierGraph (A := Bool) (S : Set (Fin 2 → ℤ))) ∧
      ¬ ∃ μ,
        IsContinuousPerfectMatching (schreierGraph (A := Bool) (S : Set (Fin 2 → ℤ))) μ := by
  let e₀ : Fin 2 → ℤ := Combinatorics.Grid.stdBasisVec 2 0
  let e₁ : Fin 2 → ℤ := Combinatorics.Grid.stdBasisVec 2 1
  let S : Finset (Fin 2 → ℤ) := {e₀, -e₀, e₁, -e₁}
  have he₀_0 : e₀ 0 = 1 := Combinatorics.Grid.stdBasisVec_self 0
  have he₀_1 : e₀ 1 = 0 := Combinatorics.Grid.stdBasisVec_ne (by decide : (1 : Fin 2) ≠ 0)
  have he₁_0 : e₁ 0 = 0 := Combinatorics.Grid.stdBasisVec_ne (by decide : (0 : Fin 2) ≠ 1)
  have he₁_1 : e₁ 1 = 1 := Combinatorics.Grid.stdBasisVec_self 1
  have hSymm : ∀ s ∈ S, -s ∈ S := fun s hs ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs ⊢
    rcases hs with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (neg_neg e₀)
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inr (Or.inl (neg_neg e₁)))
  have h0 : (0 : Fin 2 → ℤ) ∉ S := by
    simp [S, funext_iff, Fin.forall_fin_two, he₀_0, he₁_1]
  have hGen : AddSubgroup.closure (S : Set (Fin 2 → ℤ)) = ⊤ := by
    rw [eq_top_iff]
    intro g _
    have hg : g = g 0 • e₀ + g 1 • e₁ := by
      ext i; fin_cases i <;> simp [he₀_0, he₀_1, he₁_0, he₁_1]
    rw [hg]
    exact AddSubgroup.add_mem _
      (AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (by simp [S])) _)
      (AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (by simp [S])) _)
  have hcard : S.card = 4 := by
    have h1 : e₀ ∉ ({-e₀, e₁, -e₁} : Finset (Fin 2 → ℤ)) := by
      simp [funext_iff, Fin.forall_fin_two, he₀_0, he₁_0]
    have h2 : (-e₀) ∉ ({e₁, -e₁} : Finset (Fin 2 → ℤ)) := by
      simp [funext_iff, Fin.forall_fin_two, he₀_0, he₁_0]
    have h3 : e₁ ∉ ({-e₁} : Finset (Fin 2 → ℤ)) := by
      simp [funext_iff, Fin.forall_fin_two, he₁_1]
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_insert_of_notMem h3, Finset.card_singleton]
  have hSne : S.Nonempty := ⟨e₀, by simp [S]⟩
  have hchi :
      (schreierGraph (A := Bool) (S : Set (Fin 2 → ℤ))).lineGraph.chromaticNumber = 4 := by
    rw [chromaticNumber_lineGraph_schreierGraph_eq_card S hSymm h0, hcard]; rfl
  have hlb :
      (5 : ℕ∞) ≤ contEdgeChromaticNumber (schreierGraph (A := Bool) (S : Set (Fin 2 → ℤ))) := by
    have h5 := card_add_one_le_contEdgeChromaticNumber_schreierGraph S hSymm h0 hSne
    rwa [hcard] at h5
  exact ⟨S, by decide, hSymm, h0, hGen, hcard, hchi, hlb,
    chromaticNumber_lineGraph_lt_contEdgeChromaticNumber_of_closure_eq_top
      (by decide) S hSymm h0 hGen,
    not_exists_isContinuousPerfectMatching_schreierGraph S hSymm h0⟩

end Witnesses

end Papers.arxiv_2406_02825
