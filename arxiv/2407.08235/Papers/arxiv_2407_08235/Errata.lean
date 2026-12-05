module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumi Basu, Bedanta Bose, "Zero-Set
   Intersection Graph On C+(X)", arXiv:2407.08235, https://arxiv.org/abs/2407.08235. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_08235.PreliminariesAndCliques
public import Papers.arxiv_2407_08235.PrimeCliquesAndNeighbourhood

import Mathlib.Tactic.FinCases
import Mathlib.Topology.ContinuousMap.Units

/-!
# Counterexamples and Statement Repairs for *Zero-Set Intersection Graph On $C_+(X)$*
(`arXiv:2407.08235v1`)

This module records and verifies four compiled-source discrepancies in Soumi Basu and Bedanta Bose,
*Zero-Set Intersection Graph On $C_+(X)$* (`arXiv:2407.08235v1`,
`main.tex`), in Lean with standard axioms, using canonical spaces
$\mathbb{R}$, $\mathrm{Fin}\,3$, and $\mathrm{Fin}\,2$ satisfying all standing paper hypotheses
(Tychonoff `T35Space`, realcompact `TopologicalSpace.IsRealcompactSpace`, `Nonempty`, and
`Nontrivial`):

1. **Improper ideal in Theorem 3.3 (1) (`main.tex:184`)**: Section 2 (lines 106--108)
   defines ideals of a semiring without requiring properness, and Theorem 3.3 (1) asserts
   without a properness assumption that every ideal in $C_+(X)$ is a clique in $\mathcal{N}'(X)$.
   On $X = \mathbb{R}$, the improper ideal $\top$ contains the unit $1$, and even its nonunit
   vertex set is not a clique (`erratum_clique_obs_top_not_clique`). The repaired statement under
   `hI : I ≠ ⊤` is `isClique_nnrealIdealVertices` in `PreliminariesAndCliques.lean`.
2. **Unrestricted prime-clique restriction in Theorem 3.14 (`main.tex:300--306`)**: the claim
   that $P \cap C_+(X)$ is a prime clique of $\Gamma(C_+(X))$ for every prime clique $P$ of
   $\Gamma(C(X))$ fails when $P$ is not closed under squaring (or zero-set domination by
   nonnegative elements). On $X = \mathrm{Fin}\,3$, $P = \{(0, 0, 1), (0, -1, -1)\}$ is a prime
   clique in $\Gamma(C(\mathrm{Fin}\,3))$, whereas its preimage $\{(0, 0, 1)\}$ in
   $\Gamma(C_+(\mathrm{Fin}\,3))$ is not (`erratum_prime_clique_inter_not_prime_clique`). The
   repaired version under square-closedness is
   `isPrimeClique_preimage_nnrealToRealGraphEmb_of_sq_closed` in
   `PrimeCliquesAndNeighbourhood.lean`.
3. **Maximal vs. proper ideals in $O^+_{M'}$ and Theorem 3.16 (`main.tex:318--326`)**: lines
   318--322 define $\mathcal{A}$ to be the collection of *maximal* ideals of $C(X)$ contained in
   $M$, and define $O^+_{M'}$ via `literalOMPlus`. On $X = \mathrm{Fin}\,3$ with the non-ideal
   maximal clique $M'$ of pairs vanishing on $\{0, 1\}$, $\{1, 2\}$, or $\{0, 2\}$, no maximal
   ideal of $C(\mathrm{Fin}\,3, \mathbb{R})$ is contained in $M$, so `literalOMPlus M = ∅`, which
   is not a prime clique in $\Gamma(C_+(\mathrm{Fin}\,3))$
   (`erratum_literal_OMPlus_empty_not_prime_clique`). The repaired construction over all proper
   ideals is `nonnegPrimeCliqueOfMaximal` and `isPrimeClique_nonnegPrimeCliqueOfMaximal` in
   `PrimeCliquesAndNeighbourhood.lean`.
4. **Unconditional non-ideal claim for $O^+_{M'}$ (Example 3.17, `main.tex:334--338`)**:
   the example asserts without qualification that $O^+_{M'}$ is not an ideal of $C_+(X)$ for a
   maximal clique $M'$. On $X = \mathrm{Fin}\,2$ with $M' = \{u \mid u(0) = 0\}$, both
   `literalOMPlus M` and `nonnegPrimeCliqueOfMaximal M'` coincide with the maximal ideal
   `finTwoEvalZeroIdeal` (`erratum_OMPlus_is_ideal_fin_two`). An existential non-ideal witness on
   $\mathrm{Fin}\,3$ is exported as `repaired_exists_nonnegPrimeCliqueOfMaximal_not_ideal`.

## Main declarations

- `Papers.«arxiv-2407.08235».erratum_clique_obs_top_not_clique`
- `Papers.«arxiv-2407.08235».erratum_prime_clique_inter_not_prime_clique`
- `Papers.«arxiv-2407.08235».literalOMPlus`
- `Papers.«arxiv-2407.08235».literalOMPlus_def`
- `Papers.«arxiv-2407.08235».mem_literalOMPlus_iff`
- `Papers.«arxiv-2407.08235».literalOMPlus_subset_nonnegPrimeCliqueOfMaximal`
- `Papers.«arxiv-2407.08235».erratum_literal_OMPlus_empty_not_prime_clique`
- `Papers.«arxiv-2407.08235».finTwoEvalZeroIdeal`
- `Papers.«arxiv-2407.08235».finTwoEvalZeroIdeal_def`
- `Papers.«arxiv-2407.08235».mem_finTwoEvalZeroIdeal_iff`
- `Papers.«arxiv-2407.08235».finTwoEvalZeroIdeal_ne_top`
- `Papers.«arxiv-2407.08235».isMaximal_finTwoEvalZeroIdeal`
- `Papers.«arxiv-2407.08235».erratum_OMPlus_is_ideal_fin_two`
- `Papers.«arxiv-2407.08235».repaired_exists_nonnegPrimeCliqueOfMaximal_not_ideal`

## Source correspondence

- `main.tex`:
  - Theorem 3.3 (1), line 184 (cf. lines 106--108): `erratum_clique_obs_top_not_clique`
    (repaired by `isClique_nnrealIdealVertices`).
  - Theorem 3.14, lines 300--306:
    `erratum_prime_clique_inter_not_prime_clique` (repaired by
    `isPrimeClique_preimage_nnrealToRealGraphEmb_of_sq_closed`).
  - Definition of $O^+_{M'}$ and Theorem 3.16, lines 318--326: `literalOMPlus`,
    `erratum_literal_OMPlus_empty_not_prime_clique` (repaired by `nonnegPrimeCliqueOfMaximal`
    and `isPrimeClique_nonnegPrimeCliqueOfMaximal`).
  - Example 3.17, lines 334--338: `erratum_OMPlus_is_ideal_fin_two`,
    `repaired_exists_nonnegPrimeCliqueOfMaximal_not_ideal`.
-/

@[expose] public section

open Filter Set Topology
open scoped NNReal

namespace Papers.arxiv_2407_08235

/-! ### 1. Improper ideal counterexample on `ℝ` -/

section ErratumCliqueObs

/-- Counterexample on $\mathbb{R}$ showing that properness (`I ≠ ⊤`) cannot be omitted from the
ideal-clique theorem in `PreliminariesAndCliques.lean` (`isClique_nnrealIdealVertices`): for the
improper ideal `⊤ : Ideal C(ℝ, ℝ≥0)`, (a) `1 ∈ ⊤` is a unit, and (b) its nonunit vertex subset is
not a clique in $\Gamma(C_+(\mathbb{R}))$, explicitly witnessed by `f₀(x) = Real.toNNReal x` and
`g₀(x) = Real.toNNReal (1 - x)`. -/
theorem erratum_clique_obs_top_not_clique :
    T35Space ℝ ∧ TopologicalSpace.IsRealcompactSpace ℝ ∧ Nonempty ℝ ∧ Nontrivial ℝ ∧
      (1 : C(ℝ, ℝ≥0)) ∈ (⊤ : Ideal C(ℝ, ℝ≥0)) ∧ IsUnit (1 : C(ℝ, ℝ≥0)) ∧
      ¬ (ContinuousMap.nnrealZeroSetGraph ℝ).IsClique
        {u : {f : C(ℝ, ℝ≥0) // ¬ IsUnit f} | u.1 ∈ (⊤ : Ideal C(ℝ, ℝ≥0))} := by
  refine ⟨inferInstance, TopologicalSpace.isRealcompactSpace_real, inferInstance, inferInstance,
    Submodule.mem_top, isUnit_one, fun hclique ↦ ?_⟩
  let f₀ : C(ℝ, ℝ≥0) := ⟨Real.toNNReal, continuous_real_toNNReal⟩
  let g₀ : C(ℝ, ℝ≥0) :=
    ⟨fun x ↦ Real.toNNReal (1 - x),
      continuous_real_toNNReal.comp (continuous_const.sub continuous_id)⟩
  have hf₀_nu : ¬ IsUnit f₀ := by
    rw [isUnit_nnreal_iff_forall_ne_zero]
    push Not
    exact ⟨0, by simp [f₀]⟩
  have hg₀_nu : ¬ IsUnit g₀ := by
    rw [isUnit_nnreal_iff_forall_ne_zero]
    push Not
    exact ⟨1, by simp [g₀]⟩
  let u₀ : {f : C(ℝ, ℝ≥0) // ¬ IsUnit f} := ⟨f₀, hf₀_nu⟩
  let v₀ : {f : C(ℝ, ℝ≥0) // ¬ IsUnit f} := ⟨g₀, hg₀_nu⟩
  have huv : u₀ ≠ v₀ := fun heq ↦ by
    have hval := DFunLike.congr_fun (congrArg Subtype.val heq) (0 : ℝ)
    change f₀ 0 = g₀ 0 at hval
    simp [f₀, g₀] at hval
  have hadj := hclique (Submodule.mem_top : u₀.1 ∈ (⊤ : Ideal C(ℝ, ℝ≥0)))
    (Submodule.mem_top : v₀.1 ∈ (⊤ : Ideal C(ℝ, ℝ≥0))) huv
  obtain ⟨x, hfx, hgx⟩ := hadj.2
  have hx0 : x ≤ 0 := Real.toNNReal_eq_zero.mp hfx
  have hx1 : 1 - x ≤ 0 := Real.toNNReal_eq_zero.mp hgx
  linarith

end ErratumCliqueObs

/-! ### 2. Restriction of prime cliques on `Fin 3` -/

section ErratumPrimeCliqueRestriction

/-- Counterexample on $\mathrm{Fin}\,3$ showing that the intersection of a prime clique of
$\Gamma(C(X))$ with $C_+(X)$ need not be a prime clique of $\Gamma(C_+(X))$ without a closure
hypothesis such as square-closedness (see `isPrimeClique_preimage_nnrealToRealGraphEmb_of_sq_closed`
in `PrimeCliquesAndNeighbourhood.lean`): for $P = \{u_0, u_1\}$ with $u_0 = (0, 0, 1)$ and
$u_1 = (0, -1, -1)$, $P$ is a prime clique of $\Gamma(C(\mathrm{Fin}\,3))$, while its preimage
`ContinuousMap.nnrealToRealGraphEmb (Fin 3) ⁻¹' P` in $\Gamma(C_+(\mathrm{Fin}\,3))$ is not. -/
theorem erratum_prime_clique_inter_not_prime_clique :
    let f₀ : C(Fin 3, ℝ) := ⟨fun i ↦ if i = 2 then 1 else 0, continuous_of_discreteTopology⟩
    let f₁ : C(Fin 3, ℝ) := ⟨fun i ↦ if i = 0 then 0 else -1, continuous_of_discreteTopology⟩
    let P : Set {f : C(Fin 3, ℝ) // ¬ IsUnit f} := {u | u.1 = f₀ ∨ u.1 = f₁}
    T35Space (Fin 3) ∧ TopologicalSpace.IsRealcompactSpace (Fin 3) ∧
      Nonempty (Fin 3) ∧ Nontrivial (Fin 3) ∧
      (ContinuousMap.zeroSetGraph (Fin 3)).IsPrimeClique P ∧
      ¬ (ContinuousMap.nnrealZeroSetGraph (Fin 3)).IsPrimeClique
        (ContinuousMap.nnrealToRealGraphEmb (Fin 3) ⁻¹' P) := by
  intro f₀ f₁ P
  have hf₀_nu : ¬ IsUnit f₀ := by
    rw [ContinuousMap.isUnit_iff_forall_ne_zero]
    push Not
    exact ⟨0, by simp [f₀]⟩
  have hf₁_nu : ¬ IsUnit f₁ := by
    rw [ContinuousMap.isUnit_iff_forall_ne_zero]
    push Not
    exact ⟨0, by simp [f₁]⟩
  let u₁ : {f : C(Fin 3, ℝ) // ¬ IsUnit f} := ⟨f₁, hf₁_nu⟩
  have hu₁P : u₁ ∈ P := Or.inr rfl
  refine ⟨inferInstance, TopologicalSpace.IsRealcompactSpace.of_compactSpace,
    inferInstance, inferInstance, ?_, ?_⟩
  · refine ⟨fun u hu v hv huv ↦ ⟨huv, ⟨0, ?_, ?_⟩⟩, fun w₁ w₂ hw₁ hw₂ hw₁₂ haw₁ haw₂ ↦ ?_⟩
    · rcases hu with hu0 | hu1
      · change u.1 0 = 0; rw [hu0]; simp [f₀]
      · change u.1 0 = 0; rw [hu1]; simp [f₁]
    · rcases hv with hv0 | hv1
      · change v.1 0 = 0; rw [hv0]; simp [f₀]
      · change v.1 0 = 0; rw [hv1]; simp [f₁]
    · obtain ⟨i₁, hi₁w, hi₁u⟩ := (haw₁ u₁ hu₁P).2
      obtain ⟨i₂, hi₂w, hi₂u⟩ := (haw₂ u₁ hu₁P).2
      have hi₁0 : i₁ = 0 := by
        by_contra hne
        have hval : f₁ i₁ = 0 := hi₁u
        simp [f₁, hne] at hval
      have hi₂0 : i₂ = 0 := by
        by_contra hne
        have hval : f₁ i₂ = 0 := hi₂u
        simp [f₁, hne] at hval
      exact ⟨hw₁₂, ⟨0, hi₁0 ▸ hi₁w, hi₂0 ▸ hi₂w⟩⟩
  · intro hprime
    let g₀ : C(Fin 3, ℝ≥0) := ⟨fun i ↦ if i = 2 then 1 else 0, continuous_of_discreteTopology⟩
    let g₁ : C(Fin 3, ℝ≥0) := ⟨fun i ↦ if i = 1 then 0 else 1, continuous_of_discreteTopology⟩
    let g₂ : C(Fin 3, ℝ≥0) := ⟨fun i ↦ if i = 0 then 0 else 1, continuous_of_discreteTopology⟩
    have hg₀_nu : ¬ IsUnit g₀ := by
      rw [isUnit_nnreal_iff_forall_ne_zero]
      push Not
      exact ⟨0, by simp [g₀]⟩
    have hg₁_nu : ¬ IsUnit g₁ := by
      rw [isUnit_nnreal_iff_forall_ne_zero]
      push Not
      exact ⟨1, by simp [g₁]⟩
    have hg₂_nu : ¬ IsUnit g₂ := by
      rw [isUnit_nnreal_iff_forall_ne_zero]
      push Not
      exact ⟨0, by simp [g₂]⟩
    let v₀ : {f : C(Fin 3, ℝ≥0) // ¬ IsUnit f} := ⟨g₀, hg₀_nu⟩
    let v₁ : {f : C(Fin 3, ℝ≥0) // ¬ IsUnit f} := ⟨g₁, hg₁_nu⟩
    let v₂ : {f : C(Fin 3, ℝ≥0) // ¬ IsUnit f} := ⟨g₂, hg₂_nu⟩
    have hv₁_not : v₁ ∉ ContinuousMap.nnrealToRealGraphEmb (Fin 3) ⁻¹' P := by
      rintro (h0 | h1)
      · have h := DFunLike.congr_fun h0 0
        simp [v₁, g₁, f₀] at h
      · have h := DFunLike.congr_fun h1 0
        simp [v₁, g₁, f₁] at h
    have hv₂_not : v₂ ∉ ContinuousMap.nnrealToRealGraphEmb (Fin 3) ⁻¹' P := by
      rintro (h0 | h1)
      · have h := DFunLike.congr_fun h0 1
        simp [v₂, g₂, f₀] at h
      · have h := DFunLike.congr_fun h1 1
        simp [v₂, g₂, f₁] at h
        norm_num at h
    have hv₁₂ : v₁ ≠ v₂ := fun h ↦ by
      have hval := DFunLike.congr_fun (congrArg Subtype.val h) 0
      simp [v₁, v₂, g₁, g₂] at hval
    have hv₀_eq : ∀ w ∈ ContinuousMap.nnrealToRealGraphEmb (Fin 3) ⁻¹' P, w = v₀ := by
      intro w hw
      rcases hw with hw0 | hw1
      · refine Subtype.ext (ContinuousMap.ext fun i ↦ NNReal.coe_injective ?_)
        have hi := DFunLike.congr_fun hw0 i
        change (w.1 i : ℝ) = f₀ i at hi
        rw [hi]
        fin_cases i <;> simp [v₀, g₀, f₀]
      · have hval := DFunLike.congr_fun hw1 1
        change (w.1 1 : ℝ) = if (1 : Fin 3) = 0 then 0 else -1 at hval
        simp only [Fin.reduceEq, ↓reduceIte] at hval
        have hnonneg : (0 : ℝ) ≤ (w.1 1 : ℝ) := (w.1 1).2
        linarith
    have hadj₁ : ∀ w ∈ ContinuousMap.nnrealToRealGraphEmb (Fin 3) ⁻¹' P,
        (ContinuousMap.nnrealZeroSetGraph (Fin 3)).Adj v₁ w := by
      intro w hw
      rw [hv₀_eq w hw]
      refine ⟨fun h ↦ hv₁_not (by
        rw [h]
        exact Or.inl (by ext i; fin_cases i <;> simp [v₀, g₀, f₀])), ?_⟩
      exact ⟨1, by simp [v₁, g₁], by simp [v₀, g₀]⟩
    have hadj₂ : ∀ w ∈ ContinuousMap.nnrealToRealGraphEmb (Fin 3) ⁻¹' P,
        (ContinuousMap.nnrealZeroSetGraph (Fin 3)).Adj v₂ w := by
      intro w hw
      rw [hv₀_eq w hw]
      refine ⟨fun h ↦ hv₂_not (by
        rw [h]
        exact Or.inl (by ext i; fin_cases i <;> simp [v₀, g₀, f₀])), ?_⟩
      exact ⟨0, by simp [v₂, g₂], by simp [v₀, g₀]⟩
    obtain ⟨i, hi₁, hi₂⟩ := (hprime.2 hv₁_not hv₂_not hv₁₂ hadj₁ hadj₂).2
    fin_cases i
    · simp [v₁, g₁] at hi₁
    · simp [v₂, g₂] at hi₂
    · simp [v₁, g₁] at hi₁

end ErratumPrimeCliqueRestriction

/-! ### 3. Literal definition of $O^+_{M'}$ and the empty-clique counterexample on `Fin 3` -/

section ErratumLiteralOMPlus

variable {X : Type*} [TopologicalSpace X]

/-- Literal translation of the source construction of $O^+_{M'}$ ranging only over maximal ideals
$N$ of $C(X, \mathbb{R})$ contained in $M$, rather than over all proper ideals $N \neq \top$ (cf.
`nonnegPrimeCliqueOfMaximal` in `PrimeCliquesAndNeighbourhood.lean`). -/
def literalOMPlus (M : Set {f : C(X, ℝ) // ¬ IsUnit f}) :
    Set {f : C(X, ℝ≥0) // ¬ IsUnit f} :=
  {v | ∃ N : Ideal C(X, ℝ), N.IsMaximal ∧ (∀ u, u.1 ∈ N → u ∈ M) ∧
    ∀ p : StoneCech X, N ≤ ContinuousMap.stoneCechMaximalIdeal p →
      ContinuousMap.nnrealToRealHom v.1 ∈ ContinuousMap.stoneCechGermIdeal p}

/-- Definitional unfolding of `literalOMPlus`. -/
lemma literalOMPlus_def (M : Set {f : C(X, ℝ) // ¬ IsUnit f}) :
    literalOMPlus M =
      {v | ∃ N : Ideal C(X, ℝ), N.IsMaximal ∧ (∀ u, u.1 ∈ N → u ∈ M) ∧
        ∀ p : StoneCech X, N ≤ ContinuousMap.stoneCechMaximalIdeal p →
          ContinuousMap.nnrealToRealHom v.1 ∈ ContinuousMap.stoneCechGermIdeal p} :=
  rfl

/-- Membership characterization for `literalOMPlus`. -/
@[simp, grind =]
theorem mem_literalOMPlus_iff {M : Set {f : C(X, ℝ) // ¬ IsUnit f}}
    {v : {f : C(X, ℝ≥0) // ¬ IsUnit f}} :
    v ∈ literalOMPlus M ↔
      ∃ N : Ideal C(X, ℝ), N.IsMaximal ∧ (∀ u, u.1 ∈ N → u ∈ M) ∧
        ∀ p : StoneCech X, N ≤ ContinuousMap.stoneCechMaximalIdeal p →
          ContinuousMap.nnrealToRealHom v.1 ∈ ContinuousMap.stoneCechGermIdeal p :=
  Iff.rfl

/-- Since every maximal ideal is proper, `literalOMPlus (realLiftOfMaximalClique M')` is contained
in the repaired prime clique `nonnegPrimeCliqueOfMaximal M'`. -/
theorem literalOMPlus_subset_nonnegPrimeCliqueOfMaximal
    (M' : Set {f : C(X, ℝ≥0) // ¬ IsUnit f}) :
    literalOMPlus (realLiftOfMaximalClique M') ⊆ nonnegPrimeCliqueOfMaximal M' := by
  intro v hv
  rw [mem_literalOMPlus_iff] at hv
  rw [mem_nonnegPrimeCliqueOfMaximal_iff]
  obtain ⟨N, hN, hNM, hgerm⟩ := hv
  exact ⟨N, hN.ne_top, hNM, hgerm⟩

private lemma stoneCechUnit_surjective_of_compactSpace {Y : Type*} [TopologicalSpace Y]
    [CompactSpace Y] : Function.Surjective (stoneCechUnit (α := Y)) := by
  have hrange : Set.range (stoneCechUnit (α := Y)) = Set.univ := by
    rw [← Set.image_univ, ← (isCompact_univ.image continuous_stoneCechUnit).isClosed.closure_eq,
      Set.image_univ, denseRange_stoneCechUnit.closure_range]
  intro p
  have hp : p ∈ Set.range (stoneCechUnit (α := Y)) := by rw [hrange]; exact Set.mem_univ p
  exact hp

private lemma maximal_isClique_fin_three_pairs :
    Maximal (ContinuousMap.nnrealZeroSetGraph (Fin 3)).IsClique
      {u : {f : C(Fin 3, ℝ≥0) // ¬ IsUnit f} |
        (u.1 0 = 0 ∧ u.1 1 = 0) ∨ (u.1 1 = 0 ∧ u.1 2 = 0) ∨ (u.1 0 = 0 ∧ u.1 2 = 0)} := by
  let M' : Set {f : C(Fin 3, ℝ≥0) // ¬ IsUnit f} :=
    {u | (u.1 0 = 0 ∧ u.1 1 = 0) ∨ (u.1 1 = 0 ∧ u.1 2 = 0) ∨ (u.1 0 = 0 ∧ u.1 2 = 0)}
  have hM'_clique : (ContinuousMap.nnrealZeroSetGraph (Fin 3)).IsClique M' := by
    intro u hu v hv huv
    refine ⟨huv, ?_⟩
    rcases hu with ⟨hu0, hu1⟩ | ⟨hu1, hu2⟩ | ⟨hu0, hu2⟩ <;>
      rcases hv with ⟨hv0, hv1⟩ | ⟨hv1, hv2⟩ | ⟨hv0, hv2⟩
    · exact ⟨0, hu0, hv0⟩
    · exact ⟨1, hu1, hv1⟩
    · exact ⟨0, hu0, hv0⟩
    · exact ⟨1, hu1, hv1⟩
    · exact ⟨1, hu1, hv1⟩
    · exact ⟨2, hu2, hv2⟩
    · exact ⟨0, hu0, hv0⟩
    · exact ⟨2, hu2, hv2⟩
    · exact ⟨0, hu0, hv0⟩
  let e01 : C(Fin 3, ℝ≥0) := ⟨fun i ↦ if i = 2 then 1 else 0, continuous_of_discreteTopology⟩
  let e12 : C(Fin 3, ℝ≥0) := ⟨fun i ↦ if i = 0 then 1 else 0, continuous_of_discreteTopology⟩
  let e02 : C(Fin 3, ℝ≥0) := ⟨fun i ↦ if i = 1 then 1 else 0, continuous_of_discreteTopology⟩
  have he01_nu : ¬ IsUnit e01 := by
    rw [isUnit_nnreal_iff_forall_ne_zero]; push Not; exact ⟨0, by simp [e01]⟩
  have he12_nu : ¬ IsUnit e12 := by
    rw [isUnit_nnreal_iff_forall_ne_zero]; push Not; exact ⟨1, by simp [e12]⟩
  have he02_nu : ¬ IsUnit e02 := by
    rw [isUnit_nnreal_iff_forall_ne_zero]; push Not; exact ⟨0, by simp [e02]⟩
  let v01 : {f : C(Fin 3, ℝ≥0) // ¬ IsUnit f} := ⟨e01, he01_nu⟩
  let v12 : {f : C(Fin 3, ℝ≥0) // ¬ IsUnit f} := ⟨e12, he12_nu⟩
  let v02 : {f : C(Fin 3, ℝ≥0) // ¬ IsUnit f} := ⟨e02, he02_nu⟩
  have hv01_M' : v01 ∈ M' := Or.inl ⟨by simp [v01, e01], by simp [v01, e01]⟩
  have hv12_M' : v12 ∈ M' := Or.inr (Or.inl ⟨by simp [v12, e12], by simp [v12, e12]⟩)
  have hv02_M' : v02 ∈ M' := Or.inr (Or.inr ⟨by simp [v02, e02], by simp [v02, e02]⟩)
  refine ⟨hM'_clique, fun T hT hsub u huT ↦ ?_⟩
  by_contra huM'
  have hnot_pair : ∀ a b : Fin 3, a ≠ b → ¬ (u.1 a = 0 ∧ u.1 b = 0) := by
    intro a b hab ⟨ha, hb⟩
    fin_cases a <;> fin_cases b <;> (try exact absurd rfl hab)
    · exact huM' (Or.inl ⟨ha, hb⟩)
    · exact huM' (Or.inr (Or.inr ⟨ha, hb⟩))
    · exact huM' (Or.inl ⟨hb, ha⟩)
    · exact huM' (Or.inr (Or.inl ⟨ha, hb⟩))
    · exact huM' (Or.inr (Or.inr ⟨hb, ha⟩))
    · exact huM' (Or.inr (Or.inl ⟨hb, ha⟩))
  obtain ⟨x₀, hx₀⟩ := (not_isUnit_nnreal_iff_nnrealZeroSet_nonempty u.1).mp u.2
  have hdisj : ∀ (w : {f : C(Fin 3, ℝ≥0) // ¬ IsUnit f}) (a b : Fin 3),
      a ≠ b → (∀ i : Fin 3, w.1 i = 0 ↔ i = a ∨ i = b) →
      w ∈ M' → u.1 a ≠ 0 → u.1 b ≠ 0 → False := by
    intro w a b hab hw hwM' ha_ne hb_ne
    have hne : u ≠ w := fun heq ↦ huM' (heq ▸ hwM')
    obtain ⟨x, hux, hwx⟩ := (hT huT (hsub hwM') hne).2
    rcases (hw x).mp hwx with rfl | rfl
    · exact ha_ne hux
    · exact hb_ne hux
  fin_cases x₀
  · have h1 : u.1 1 ≠ 0 := fun h1 ↦ hnot_pair 0 1 (by decide) ⟨hx₀, h1⟩
    have h2 : u.1 2 ≠ 0 := fun h2 ↦ hnot_pair 0 2 (by decide) ⟨hx₀, h2⟩
    exact hdisj v12 1 2 (by decide)
      (fun i ↦ by fin_cases i <;> simp [v12, e12]) hv12_M' h1 h2
  · have h0 : u.1 0 ≠ 0 := fun h0 ↦ hnot_pair 0 1 (by decide) ⟨h0, hx₀⟩
    have h2 : u.1 2 ≠ 0 := fun h2 ↦ hnot_pair 1 2 (by decide) ⟨hx₀, h2⟩
    exact hdisj v02 0 2 (by decide)
      (fun i ↦ by fin_cases i <;> simp [v02, e02]) hv02_M' h0 h2
  · have h0 : u.1 0 ≠ 0 := fun h0 ↦ hnot_pair 0 2 (by decide) ⟨h0, hx₀⟩
    have h1 : u.1 1 ≠ 0 := fun h1 ↦ hnot_pair 1 2 (by decide) ⟨h1, hx₀⟩
    exact hdisj v01 0 1 (by decide)
      (fun i ↦ by fin_cases i <;> simp [v01, e01]) hv01_M' h0 h1

/-- Counterexample on $\mathrm{Fin}\,3$ showing that the literal definition `literalOMPlus M`
indexed over maximal ideals contained in $M$ need not yield a prime clique in $\Gamma(C_+(X))$
(in contrast with the repaired construction `nonnegPrimeCliqueOfMaximal` in
`PrimeCliquesAndNeighbourhood.lean`, proved to be a prime clique in
`isPrimeClique_nonnegPrimeCliqueOfMaximal`): for the maximal clique $M'$ of pairs vanishing on
$\{0, 1\}$, $\{1, 2\}$, or $\{0, 2\}$ and $M = \mathrm{realLiftOfMaximalClique}\,M'$, no maximal
ideal of $C(\mathrm{Fin}\,3, \mathbb{R})$ lies inside $M$, hence `literalOMPlus M = ∅`, and `∅`
is not a prime clique of $\Gamma(C_+(\mathrm{Fin}\,3))$. -/
theorem erratum_literal_OMPlus_empty_not_prime_clique :
    let M' : Set {f : C(Fin 3, ℝ≥0) // ¬ IsUnit f} :=
      {u | (u.1 0 = 0 ∧ u.1 1 = 0) ∨ (u.1 1 = 0 ∧ u.1 2 = 0) ∨ (u.1 0 = 0 ∧ u.1 2 = 0)}
    let M : Set {f : C(Fin 3, ℝ) // ¬ IsUnit f} := realLiftOfMaximalClique M'
    T35Space (Fin 3) ∧ TopologicalSpace.IsRealcompactSpace (Fin 3) ∧
      Nonempty (Fin 3) ∧ Nontrivial (Fin 3) ∧
      Maximal (ContinuousMap.nnrealZeroSetGraph (Fin 3)).IsClique M' ∧
      Maximal (ContinuousMap.zeroSetGraph (Fin 3)).IsClique M ∧
      ContinuousMap.nnrealToRealGraphEmb (Fin 3) ⁻¹' M = M' ∧
      (∀ N : Ideal C(Fin 3, ℝ), N.IsMaximal → ¬ (∀ u, u.1 ∈ N → u ∈ M)) ∧
      literalOMPlus M = ∅ ∧
      ¬ (ContinuousMap.nnrealZeroSetGraph (Fin 3)).IsPrimeClique (literalOMPlus M) := by
  intro M' M
  have hM' : Maximal (ContinuousMap.nnrealZeroSetGraph (Fin 3)).IsClique M' :=
    maximal_isClique_fin_three_pairs
  have hM : Maximal (ContinuousMap.zeroSetGraph (Fin 3)).IsClique M :=
    maximal_isClique_realLiftOfMaximalClique hM'
  have hpre : ContinuousMap.nnrealToRealGraphEmb (Fin 3) ⁻¹' M = M' :=
    preimage_realLiftOfMaximalClique hM'
  have hno_max : ∀ N : Ideal C(Fin 3, ℝ), N.IsMaximal → ¬ (∀ u, u.1 ∈ N → u ∈ M) := by
    intro N hN hNM
    obtain ⟨p, rfl, _⟩ := ContinuousMap.existsUnique_eq_stoneCechMaximalIdeal hN
    obtain ⟨i, rfl⟩ := stoneCechUnit_surjective_of_compactSpace (Y := Fin 3) p
    let ind : C(Fin 3, ℝ) := ⟨fun j ↦ if j = i then 0 else 1, continuous_of_discreteTopology⟩
    have hind_nu : ¬ IsUnit ind := by
      rw [ContinuousMap.isUnit_iff_forall_ne_zero]
      push Not
      exact ⟨i, by simp [ind]⟩
    have hind_mem : ind ∈ ContinuousMap.stoneCechMaximalIdeal (stoneCechUnit i) := by
      rw [ContinuousMap.mem_stoneCechMaximalIdeal_iff]
      exact subset_closure ⟨i, by simp [ind], rfl⟩
    have hind_M' : nnrealSqRealVertex ⟨ind, hind_nu⟩ ∈ M' := hNM ⟨ind, hind_nu⟩ hind_mem
    have hzero : ∀ j : Fin 3, (nnrealSqRealVertex ⟨ind, hind_nu⟩).1 j = 0 → j = i := by
      intro j hj
      have hj_real : ((nnrealSqRealVertex ⟨ind, hind_nu⟩).1 j : ℝ) = 0 :=
        congrArg NNReal.toReal hj
      rw [nnrealSqRealVertex_apply] at hj_real
      have hind_j : ind j = 0 := sq_eq_zero_iff.mp hj_real
      change (if j = i then (0 : ℝ) else 1) = 0 at hind_j
      split_ifs at hind_j with hji
      · exact hji
      · exact False.elim (one_ne_zero hind_j)
    rcases hind_M' with ⟨h0, h1⟩ | ⟨h1, h2⟩ | ⟨h0, h2⟩
    · exact absurd ((hzero 0 h0).trans (hzero 1 h1).symm) (by decide)
    · exact absurd ((hzero 1 h1).trans (hzero 2 h2).symm) (by decide)
    · exact absurd ((hzero 0 h0).trans (hzero 2 h2).symm) (by decide)
  have hempty : literalOMPlus M = ∅ := by
    ext v
    simp only [mem_literalOMPlus_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨N, hN, hNM, _⟩
    exact hno_max N hN hNM
  refine ⟨inferInstance, TopologicalSpace.IsRealcompactSpace.of_compactSpace,
    inferInstance, inferInstance, hM', hM, hpre, hno_max, hempty, fun hprime ↦ ?_⟩
  rw [hempty] at hprime
  let f₀ : C(Fin 3, ℝ≥0) := ⟨fun i ↦ if i = 0 then 0 else 1, continuous_of_discreteTopology⟩
  let g₀ : C(Fin 3, ℝ≥0) := ⟨fun i ↦ if i = 1 then 0 else 1, continuous_of_discreteTopology⟩
  have hf₀_nu : ¬ IsUnit f₀ := by
    rw [isUnit_nnreal_iff_forall_ne_zero]; push Not; exact ⟨0, by simp [f₀]⟩
  have hg₀_nu : ¬ IsUnit g₀ := by
    rw [isUnit_nnreal_iff_forall_ne_zero]; push Not; exact ⟨1, by simp [g₀]⟩
  let u₀ : {f : C(Fin 3, ℝ≥0) // ¬ IsUnit f} := ⟨f₀, hf₀_nu⟩
  let v₀ : {f : C(Fin 3, ℝ≥0) // ¬ IsUnit f} := ⟨g₀, hg₀_nu⟩
  have huv : u₀ ≠ v₀ := fun heq ↦ by
    have hval := DFunLike.congr_fun (congrArg Subtype.val heq) 0
    simp [u₀, v₀, f₀, g₀] at hval
  have hadj := hprime.2 (Set.notMem_empty u₀) (Set.notMem_empty v₀) huv
    (fun _ hw ↦ absurd hw (Set.notMem_empty _)) (fun _ hw ↦ absurd hw (Set.notMem_empty _))
  obtain ⟨i, hi₁, hi₂⟩ := hadj.2
  fin_cases i
  · simp [v₀, g₀] at hi₂
  · simp [u₀, f₀] at hi₁
  · simp [u₀, f₀] at hi₁

end ErratumLiteralOMPlus

/-! ### 4. Maximal-ideal counterexample for $O^+_{M'}$ on `Fin 2` -/

section ErratumOMPlusIsIdeal

/-- The ideal $\{f \in C(\mathrm{Fin}\,2, \mathbb{R}_{\ge 0}) \mid f(0) = 0\}$ of nonnegative
functions on $\mathrm{Fin}\,2$ vanishing at $0$. -/
def finTwoEvalZeroIdeal : Ideal C(Fin 2, ℝ≥0) where
  carrier := {f : C(Fin 2, ℝ≥0) | f 0 = 0}
  zero_mem' := rfl
  add_mem' {f g} hf hg := by change f 0 + g 0 = 0; rw [hf, hg, add_zero]
  smul_mem' r {f} hf := by change r 0 * f 0 = 0; rw [hf, mul_zero]

/-- Definitional unfolding of `finTwoEvalZeroIdeal`. -/
lemma finTwoEvalZeroIdeal_def :
    (finTwoEvalZeroIdeal : Set C(Fin 2, ℝ≥0)) = {f : C(Fin 2, ℝ≥0) | f 0 = 0} :=
  rfl

/-- Membership characterization for `finTwoEvalZeroIdeal`. -/
@[simp, grind =]
theorem mem_finTwoEvalZeroIdeal_iff {f : C(Fin 2, ℝ≥0)} :
    f ∈ finTwoEvalZeroIdeal ↔ f 0 = 0 :=
  Iff.rfl

/-- `finTwoEvalZeroIdeal` is a proper ideal of $C(\mathrm{Fin}\,2, \mathbb{R}_{\ge 0})$. -/
theorem finTwoEvalZeroIdeal_ne_top : finTwoEvalZeroIdeal ≠ ⊤ := fun htop ↦ by
  have h1 : (1 : C(Fin 2, ℝ≥0)) ∈ finTwoEvalZeroIdeal := htop ▸ Submodule.mem_top
  exact one_ne_zero (mem_finTwoEvalZeroIdeal_iff.mp h1)

/-- `finTwoEvalZeroIdeal` is a maximal ideal of $C(\mathrm{Fin}\,2, \mathbb{R}_{\ge 0})$. -/
theorem isMaximal_finTwoEvalZeroIdeal : finTwoEvalZeroIdeal.IsMaximal := by
  refine Ideal.isMaximal_iff.mpr ⟨fun h1 ↦ one_ne_zero h1, fun J g hIJ hg_not hgJ ↦ ?_⟩
  let e₀ : C(Fin 2, ℝ≥0) := ⟨fun i ↦ if i = 0 then 0 else 1, continuous_of_discreteTopology⟩
  have he₀J : e₀ ∈ J := hIJ (by simp [e₀])
  have hsumJ : e₀ + g ∈ J := J.add_mem he₀J hgJ
  have hunit : IsUnit (e₀ + g) := (isUnit_nnreal_iff_forall_ne_zero _).mpr fun i ↦ by
    fin_cases i
    · change e₀ 0 + g 0 ≠ 0
      simpa [e₀] using hg_not
    · intro h0
      have hval : 1 + g 1 = 0 := h0
      exact one_ne_zero (add_eq_zero.mp hval).1
  exact Ideal.eq_top_of_isUnit_mem J hsumJ hunit |> (· ▸ Submodule.mem_top)

/-- Counterexample on $\mathrm{Fin}\,2$ showing that $O^+_{M'}$ need not fail to be an ideal of
$C_+(X)$: for the maximal clique $M' = \{u \mid u(0) = 0\}$ in $\Gamma(C_+(\mathrm{Fin}\,2))$ and
$M = \mathrm{realLiftOfMaximalClique}\,M'$, both the literal construction `literalOMPlus M` and
the repaired construction `nonnegPrimeCliqueOfMaximal M'` coincide with the vertex set of the
maximal ideal `finTwoEvalZeroIdeal`. -/
theorem erratum_OMPlus_is_ideal_fin_two :
    let M' : Set {f : C(Fin 2, ℝ≥0) // ¬ IsUnit f} := {u | u.1 0 = 0}
    let M : Set {f : C(Fin 2, ℝ) // ¬ IsUnit f} := realLiftOfMaximalClique M'
    T35Space (Fin 2) ∧ TopologicalSpace.IsRealcompactSpace (Fin 2) ∧
      Nonempty (Fin 2) ∧ Nontrivial (Fin 2) ∧
      Maximal (ContinuousMap.nnrealZeroSetGraph (Fin 2)).IsClique M' ∧
      Maximal (ContinuousMap.zeroSetGraph (Fin 2)).IsClique M ∧
      finTwoEvalZeroIdeal.IsMaximal ∧
      literalOMPlus M = nnrealIdealVertices finTwoEvalZeroIdeal finTwoEvalZeroIdeal_ne_top ∧
      nonnegPrimeCliqueOfMaximal M' =
        nnrealIdealVertices finTwoEvalZeroIdeal finTwoEvalZeroIdeal_ne_top := by
  intro M' M
  have hM'_eq : M' = nnrealIdealVertices finTwoEvalZeroIdeal finTwoEvalZeroIdeal_ne_top := rfl
  have hM' : Maximal (ContinuousMap.nnrealZeroSetGraph (Fin 2)).IsClique M' := by
    rw [hM'_eq]
    exact maximal_isClique_nnrealIdealVertices_of_isMaximal isMaximal_finTwoEvalZeroIdeal
  have hM : Maximal (ContinuousMap.zeroSetGraph (Fin 2)).IsClique M :=
    maximal_isClique_realLiftOfMaximalClique hM'
  have hopen_zero : IsOpen ({stoneCechUnit (0 : Fin 2)} : Set (StoneCech (Fin 2))) := by
    have hcompl : ({stoneCechUnit (0 : Fin 2)}ᶜ : Set (StoneCech (Fin 2))) =
        {stoneCechUnit (1 : Fin 2)} := by
      ext q
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      obtain ⟨i, rfl⟩ := stoneCechUnit_surjective_of_compactSpace (Y := Fin 2) q
      fin_cases i
      · simpa using isEmbedding_stoneCechUnit.injective.ne (by decide : (0 : Fin 2) ≠ 1)
      · simpa using isEmbedding_stoneCechUnit.injective.ne (by decide : (1 : Fin 2) ≠ 0)
    rw [← isClosed_compl_iff, hcompl]
    exact isClosed_singleton
  have hsub1 : nnrealIdealVertices finTwoEvalZeroIdeal finTwoEvalZeroIdeal_ne_top ⊆
      literalOMPlus M := by
    intro v hv
    rw [mem_nnrealIdealVertices_iff, mem_finTwoEvalZeroIdeal_iff] at hv
    rw [mem_literalOMPlus_iff]
    refine ⟨ContinuousMap.stoneCechMaximalIdeal (stoneCechUnit (0 : Fin 2)),
      ContinuousMap.isMaximal_stoneCechMaximalIdeal _, fun u hu ↦ ?_, fun p hp ↦ ?_⟩
    · rw [ContinuousMap.mem_stoneCechMaximalIdeal_iff] at hu
      have hclosed : IsClosed (stoneCechUnit '' u.1.zeroSet) :=
        ((Set.toFinite u.1.zeroSet).isCompact.image continuous_stoneCechUnit).isClosed
      rw [hclosed.closure_eq] at hu
      obtain ⟨i, hi, heq⟩ := hu
      have hi0 : i = 0 := isEmbedding_stoneCechUnit.injective heq
      have hu0 : u.1 0 = 0 := hi0 ▸ hi
      rw [mem_realLiftOfMaximalClique_iff]
      change (nnrealSqRealVertex u).1 0 = 0
      apply NNReal.coe_injective
      rw [nnrealSqRealVertex_apply, hu0, NNReal.coe_zero]
      ring
    · have hNeq : ContinuousMap.stoneCechMaximalIdeal (stoneCechUnit (0 : Fin 2)) =
          ContinuousMap.stoneCechMaximalIdeal p :=
        (ContinuousMap.isMaximal_stoneCechMaximalIdeal _).eq_of_le
          (ContinuousMap.isMaximal_stoneCechMaximalIdeal p).ne_top hp
      have hp0 : stoneCechUnit (0 : Fin 2) = p :=
        (ContinuousMap.existsUnique_eq_stoneCechMaximalIdeal
          (ContinuousMap.isMaximal_stoneCechMaximalIdeal (stoneCechUnit (0 : Fin 2)))).unique
          rfl hNeq
      subst hp0
      rw [ContinuousMap.mem_stoneCechGermIdeal_iff]
      refine mem_interior.mpr ⟨{stoneCechUnit (0 : Fin 2)}, fun q hq ↦ ?_, hopen_zero, rfl⟩
      rw [Set.mem_singleton_iff.mp hq]
      refine subset_closure ⟨0, ?_, rfl⟩
      rw [ContinuousMap.mem_zeroSet_iff, ContinuousMap.nnrealToRealHom_apply, hv, NNReal.coe_zero]
  have hsub2 : literalOMPlus M ⊆ nonnegPrimeCliqueOfMaximal M' :=
    literalOMPlus_subset_nonnegPrimeCliqueOfMaximal M'
  have hsub3 : nonnegPrimeCliqueOfMaximal M' ⊆
      nnrealIdealVertices finTwoEvalZeroIdeal finTwoEvalZeroIdeal_ne_top :=
    (nonnegPrimeCliqueOfMaximal_subset hM').trans hM'_eq.subset
  exact ⟨inferInstance, TopologicalSpace.IsRealcompactSpace.of_compactSpace,
    inferInstance, inferInstance, hM', hM, isMaximal_finTwoEvalZeroIdeal,
    Set.Subset.antisymm (hsub2.trans hsub3) hsub1,
    Set.Subset.antisymm hsub3 (hsub1.trans hsub2)⟩

/-- Repaired existential form of the non-ideal prime clique example: there exists a nontrivial
realcompact Tychonoff space $X$ (namely $\mathrm{Fin}\,3$) and a maximal clique $M'$ in
$\Gamma(C_+(X))$ such that `nonnegPrimeCliqueOfMaximal M'` is a prime clique that does not
coincide with the nonunit vertex set of any ideal of $C(X, \mathbb{R}_{\ge 0})$, proved via
`exists_maximal_isClique_nonnegPrimeCliqueOfMaximal_not_ideal_fin_three`. -/
theorem repaired_exists_nonnegPrimeCliqueOfMaximal_not_ideal :
    ∃ (X : Type) (_ : TopologicalSpace X) (M' : Set {f : C(X, ℝ≥0) // ¬ IsUnit f}),
      T35Space X ∧ TopologicalSpace.IsRealcompactSpace X ∧ Nontrivial X ∧
        Maximal (ContinuousMap.nnrealZeroSetGraph X).IsClique M' ∧
        (ContinuousMap.nnrealZeroSetGraph X).IsPrimeClique (nonnegPrimeCliqueOfMaximal M') ∧
        ¬ ∃ I : Ideal C(X, ℝ≥0), {u | u.1 ∈ I} = nonnegPrimeCliqueOfMaximal M' := by
  obtain ⟨M', hM'_max, hM'_prime, hM'_not_ideal⟩ :=
    exists_maximal_isClique_nonnegPrimeCliqueOfMaximal_not_ideal_fin_three
  exact ⟨Fin 3, inferInstance, M', inferInstance,
    TopologicalSpace.IsRealcompactSpace.of_compactSpace, inferInstance,
    hM'_max, hM'_prime, hM'_not_ideal⟩

end ErratumOMPlusIsIdeal

end Papers.arxiv_2407_08235
