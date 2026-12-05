module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Reiher, "Obligatory hypergraphs",
   arXiv:2403.11223, https://arxiv.org/abs/2403.11223v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_11223.Defs
public import Papers.arxiv_2403_11223.DeltaSystemsAndChain
public import Papers.arxiv_2403_11223.ErdosHajnal

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Obligatoriness of Complete Bipartite and Even-Cycle Expansions (Theorem 1.2)

This module completes Section 2 of Christian Reiher's *"Obligatory hypergraphs"*
(`arXiv:2403.11223v1`), proving Theorem 1.2 and its corollaries on finite bipartite and even-cycle
expansions:

1. **Rainbow subgrid extraction** (`exists_rainbow_subgrid`): in any `q × q` matrix `β` whose rows
   and columns have fiber multiplicities strictly below `t`, once `q` is sufficiently large in `n`
   and `t` (`q = max (n * (4 * n * t) ^ n) (2 * n * t + n)`), there exist `n`-element subsets
   `X_⋆, Y_⋆ ⊆ Fin q` on whose product `X_⋆ ×ˢ Y_⋆` the map `β` is injective. Selecting this `q`
   in the inductive invocation of $K^{(k-1)}_{q,q}$ handles both cross-collisions with previously
   selected external vertices and intra-row/intra-column collisions uniformly.
2. **Main Theorem 1.2** (`completeBipartiteExpansion_isObligatory`): for all `k ≥ 2` and `n ≥ 1`,
   the `k`-uniform expansion $K^{(k)}_{n,n}$ is `k`-obligatory, proved by strong induction on `k`
   from the Erdős–Hajnal base case `k = 2` (`ErdosHajnal.lean`) via a cardinal-minimal
   counterexample, delta-system root removal (`Claim 2.1`), a continuous elementary submodel chain
   (`Claim 2.2`), disjoint-layer coloring gluing, and sunflower/rainbow-subgrid extraction.
3. **Bipartite and even-cycle expansion corollaries**
   (`isBipartite_graphExpansion_isObligatory`, `even_cycleExpansion_isObligatory`): for every
   `k ≥ 2`, every finite bipartite graph expansion $F^{(k)}$ — and in particular every even-cycle
   expansion $C^{(k)}_\ell$ (`ℓ ≥ 4` even) — is `k`-obligatory.

## Main declarations

- `Papers.arxiv_2403_11223.completeBipartiteExpansion_isObligatory`
- `Papers.arxiv_2403_11223.isBipartite_graphExpansion_isObligatory`
- `Papers.arxiv_2403_11223.even_cycleExpansion_isObligatory`

## Source correspondence

- `main.tex` L452–455, L486–683 (`Theorem thm:12`):
  `completeBipartiteExpansion_isObligatory`.
- `main.tex` L457–458: `isBipartite_graphExpansion_isObligatory`,
  `even_cycleExpansion_isObligatory`.

## Formalization Notes

None.
-/

public section

open Cardinal Order Ordinal Set SimpleGraph
open scoped Hypergraph

namespace Papers.arxiv_2403_11223

/-! ### 1. Subhypergraph Transport, Layer Colorings, and Rainbow Subgrids -/

section Helpers

universe u

/-- Pushing a copy of `F` inside a subhypergraph of `H₁` along an isomorphism `φ : H₁.Iso H₂` yields
a subhypergraph of `H₂` isomorphic to `F`. -/
private lemma exists_subhypergraph_iso_of_iso {W V₁ V₂ : Type*}
    {F : Hypergraph W} {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂} (φ : H₁.Iso H₂)
    (hex : ∃ H₁' : Hypergraph V₁, H₁'.IsSubhypergraph H₁ ∧ Nonempty (F.Iso H₁')) :
    ∃ H₂' : Hypergraph V₂, H₂'.IsSubhypergraph H₂ ∧ Nonempty (F.Iso H₂') := by
  obtain ⟨H₁', hsub₁, ⟨ψ⟩⟩ := hex
  obtain ⟨hVsub, hEsub⟩ := Hypergraph.isSubhypergraph_iff.mp hsub₁
  let g : V(F) → V₂ := fun u ↦ (φ.toEquiv ⟨(ψ.toEquiv u).1, hVsub (ψ.toEquiv u).2⟩).1
  have hg_inj : Function.Injective g := fun u₁ u₂ hEq ↦ by
    have h1 := φ.toEquiv.injective (Subtype.ext hEq)
    exact ψ.toEquiv.injective (Subtype.ext (Subtype.mk.inj h1))
  let imgSet (e : Set W) : Set V₂ := g '' (Subtype.val ⁻¹' e)
  have himg_eq : ∀ e ⊆ V(F),
      imgSet e = Hypergraph.mapSet φ.toEquiv (Hypergraph.mapSet ψ.toEquiv e) := by
    intro e _
    ext z
    simp only [imgSet, g, Hypergraph.mem_mapSet_iff, Set.mem_image, Set.mem_preimage]
    refine ⟨fun ⟨u, hue, hzu⟩ ↦ ⟨⟨(ψ.toEquiv u).1, hVsub (ψ.toEquiv u).2⟩, ⟨u, hue, rfl⟩, hzu⟩, ?_⟩
    rintro ⟨y, ⟨u, hue, hyu⟩, rfl⟩
    have hy_eq : (⟨(ψ.toEquiv u).1, hVsub (ψ.toEquiv u).2⟩ : V(H₁)) = y := Subtype.ext hyu
    exact ⟨u, hue, congrArg (fun q ↦ (φ.toEquiv q).1) hy_eq⟩
  let H₂' : Hypergraph V₂ :=
    { vertexSet := Set.range g
      edgeSet := imgSet '' E(F)
      subset_vertexSet_of_mem_edgeSet' := by rintro _ ⟨_, -, rfl⟩ _ ⟨u, -, rfl⟩; exact ⟨u, rfl⟩ }
  have hsub₂ : H₂'.IsSubhypergraph H₂ := Hypergraph.isSubhypergraph_iff.mpr
    ⟨by rintro _ ⟨u, rfl⟩; exact (φ.toEquiv ⟨(ψ.toEquiv u).1, hVsub (ψ.toEquiv u).2⟩).2,
     by rintro _ ⟨e, he, rfl⟩
        rw [himg_eq e (F.subset_vertexSet_of_mem_edgeSet he), ← φ.map_edgeSet]
        exact Set.mem_image_of_mem _ (hEsub (ψ.map_edgeSet ▸ Set.mem_image_of_mem _ he))⟩
  let toEquiv : V(F) ≃ V(H₂') := Equiv.ofInjective g hg_inj
  have hcoe : ∀ u : V(F), (toEquiv u : V₂) = g u :=
    fun u ↦ congrArg Subtype.val (Equiv.ofInjective_apply g hg_inj u)
  have hmap_eq : ∀ e : Set W, Hypergraph.mapSet toEquiv e = imgSet e := by
    intro e; ext z; simp only [Hypergraph.mapSet_def, imgSet, Set.mem_image, Set.mem_preimage]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨u, hu, hcoe u⟩
    · rintro ⟨u, hu, rfl⟩; exact ⟨toEquiv u, ⟨u, hu, rfl⟩, (hcoe u).symm⟩
  refine ⟨H₂', hsub₂, ⟨⟨toEquiv, ?_⟩⟩⟩
  ext s
  simp [H₂', hmap_eq]

/-- Existence of a cardinal-minimal `k`-uniform counterexample `H` with `V(H) = Set.univ` when
`completeBipartiteExpansion n k` is assumed not `k`-obligatory (`2 ≤ k`). -/
private lemma exists_minimal_counterexample {k n : ℕ} (hk : 2 ≤ k)
    (hnot : ¬ IsObligatory.{u} k (completeBipartiteExpansion n k)) :
    ∃ (κ : Cardinal.{u}) (V : Type u) (H : Hypergraph V),
      (ℵ₀ : Cardinal.{u}) < κ ∧ V(H) = Set.univ ∧ #V = κ ∧ H.IsUniform k ∧
      Cardinal.aleph 1 ≤ cardinalChromaticNumber H ∧
      (¬ ∃ H' : Hypergraph V,
        H'.IsSubhypergraph H ∧ Nonempty ((completeBipartiteExpansion n k).Iso H')) ∧
      ∀ (S : Set V) (E₀ : Set (Set V)),
        #S < κ → E₀ ⊆ E(H) → (∀ e ∈ E₀, e ⊆ S) →
        ∃ f : V → ℕ, ∀ e ∈ E₀, ∃ u ∈ e, ∃ v ∈ e, f u ≠ f v := by
  let F₀ := completeBipartiteExpansion n k
  let P : Cardinal.{u} → Prop := fun κ ↦
    ∃ (V : Type u) (H : Hypergraph V),
      V(H) = Set.univ ∧ #V = κ ∧ H.IsUniform k ∧
      Cardinal.aleph 1 ≤ cardinalChromaticNumber H ∧
      ¬ ∃ H' : Hypergraph V, H'.IsSubhypergraph H ∧ Nonempty (F₀.Iso H')
  have hne : (Set.ofPred P).Nonempty := by
    rw [isObligatory_def] at hnot
    simp only [not_forall] at hnot
    obtain ⟨V₀, H₀, hu₀, hχ₀, hfree₀⟩ := hnot
    let φ₀ := H₀.transportToUnivIso (Equiv.refl V(H₀))
    refine ⟨#V(H₀), V(H₀), H₀.transportToUniv (Equiv.refl V(H₀)), rfl, rfl,
      φ₀.isUniform hu₀, ?_, fun hex ↦ hfree₀ (exists_subhypergraph_iso_of_iso φ₀.symm hex)⟩
    rwa [← cardinalChromaticNumber_congr φ₀]
  let κ : Cardinal.{u} := sInf (Set.ofPred P)
  obtain ⟨V, H, hVH, hVcard, hu, hχ, hfree⟩ : P κ := csInf_mem hne
  have h2H : HasTwoLeEdges H := hasTwoLeEdges_of_isUniform hu hk
  have hκ_gt : (ℵ₀ : Cardinal.{u}) < κ := by
    have hle : cardinalChromaticNumber H ≤ κ := by
      calc
        cardinalChromaticNumber H ≤ #V(H) := h2H.cardinalChromaticNumber_le_mk
        _ = #V := by rw [hVH, Cardinal.mk_univ]
        _ = κ := hVcard
    exact (Cardinal.aleph_one_le_iff.mp hχ).trans_le hle
  refine ⟨κ, V, H, hκ_gt, hVH, hVcard, hu, hχ, hfree, fun S E₀ hS_lt hE₀_sub hE₀_S ↦ ?_⟩
  let H_S : Hypergraph V := ⟨S, E₀, hE₀_S⟩
  have hH_S_unif : H_S.IsUniform k := fun e he ↦ hu e (hE₀_sub he)
  have h2S : HasTwoLeEdges H_S := hasTwoLeEdges_of_isUniform hH_S_unif hk
  have hsub_S : H_S.IsSubhypergraph H :=
    Hypergraph.isSubhypergraph_iff.mpr ⟨hVH ▸ Set.subset_univ S, hE₀_sub⟩
  let φ_S := H_S.transportToUnivIso (Equiv.refl V(H_S))
  let H_S' : Hypergraph S := H_S.transportToUniv (Equiv.refl V(H_S))
  have hnot_P : ¬ P #S := fun hPS ↦
    not_lt_of_ge (csInf_le (OrderBot.bddBelow (Set.ofPred P)) hPS) hS_lt
  have hχ_lt : cardinalChromaticNumber H_S' < Cardinal.aleph 1 := by
    by_contra! hge
    refine hnot_P ⟨S, H_S', rfl, rfl, φ_S.isUniform hH_S_unif, hge, fun hex ↦ ?_⟩
    obtain ⟨H_sub, hH_sub, hiso⟩ := exists_subhypergraph_iso_of_iso φ_S.symm hex
    exact hfree ⟨H_sub, hH_sub.trans hsub_S, hiso⟩
  have hcol_S : CardinalColorable H_S (ℵ₀ : Cardinal.{u}) := by
    apply h2S.cardinalChromaticNumber_le_iff.mp
    rw [cardinalChromaticNumber_congr φ_S]
    exact Cardinal.lt_aleph_one_iff.mp hχ_lt
  exact cardinalColorable_aleph0_iff_isProperColoring.mp hcol_S

/-- Gluing proper `ℕ`-colorings across pairwise disjoint vertex subsets `(I i)_{i < θ}` yields
countable cardinal chromatic number for `H.spanningSub (⋃ i < θ, E_fam i)`. -/
private lemma countable_spanningSub_of_disjoint_layers {V : Type u} {H : Hypergraph V}
    (h2H : HasTwoLeEdges H) {θ : Ordinal.{u}} {I : Ordinal.{u} → Set V}
    (hDisj : ∀ i j, i ≠ j → Disjoint (I i) (I j))
    (E_fam : Ordinal.{u} → Set (Set V))
    (hcol : ∀ i < θ, ∃ f : V → ℕ,
      ∀ e ∈ E_fam i, ∃ u ∈ e ∩ I i, ∃ v ∈ e ∩ I i, f u ≠ f v) :
    cardinalChromaticNumber (H.spanningSub (⋃ i < θ, E_fam i)) ≤ (ℵ₀ : Cardinal.{u}) := by
  classical
  have hcol' : ∀ i : Ordinal.{u}, ∃ f : V → ℕ,
      i < θ → ∀ e ∈ E_fam i, ∃ u ∈ e ∩ I i, ∃ v ∈ e ∩ I i, f u ≠ f v := fun i ↦
    if hi : i < θ then let ⟨f, hf⟩ := hcol i hi; ⟨f, fun _ ↦ hf⟩
    else ⟨fun _ ↦ 0, fun hlt ↦ (hi hlt).elim⟩
  choose c hc using hcol'
  let g : V → ℕ := fun x ↦ if hx : ∃ i < θ, x ∈ I i then c hx.choose x else 0
  have hg_eq : ∀ {i : Ordinal.{u}} (hi : i < θ) {x : V}, x ∈ I i → g x = c i x := by
    intro i hi x hxI
    have hx : ∃ j < θ, x ∈ I j := ⟨i, hi, hxI⟩
    have hij : hx.choose = i := by
      by_contra hne
      exact Set.disjoint_left.mp (hDisj hx.choose i hne) hx.choose_spec.2 hxI
    simp only [g, hx, ↓reduceDIte, hij]
  have h2sub : HasTwoLeEdges (H.spanningSub (⋃ i < θ, E_fam i)) :=
    h2H.of_isSubhypergraph (Hypergraph.isSubhypergraph_spanningSub H _)
  refine h2sub.cardinalChromaticNumber_le_iff.mpr
    (cardinalColorable_aleph0_iff_isProperColoring.mpr ⟨g, fun e he ↦ ?_⟩)
  obtain ⟨he_un, -⟩ := Hypergraph.mem_spanningSub_edgeSet_iff.mp he
  obtain ⟨i, hi, hei⟩ := Set.mem_iUnion₂.mp he_un
  obtain ⟨u, ⟨hue, huI⟩, v, ⟨hve, hvI⟩, hne⟩ := hc i hi e hei
  exact ⟨u, hue, v, hve, by rwa [hg_eq hi huI, hg_eq hi hvI]⟩

/-- **Rainbow subgrid lemma**: if `β : Fin q × Fin q → V` has every row fiber and every column fiber
of cardinality strictly less than `t` (`1 ≤ n`, `1 ≤ t`), and `q` satisfies
`n * (4 * n * t) ^ n ≤ q` and `2 * n * t + n ≤ q`, then there exist `n`-element subsets
`X_star, Y_star : Finset (Fin q)` such that `β` is injective on `(X_star : Set _) ×ˢ Y_star`. -/
private lemma exists_rainbow_subgrid {V : Type*} [DecidableEq V] {n t q : ℕ}
    (hn : 1 ≤ n) (ht : 1 ≤ t) (hq_grid : n * (4 * n * t) ^ n ≤ q) (hq_rem : 2 * n * t + n ≤ q)
    (β : Fin q × Fin q → V)
    (hrow : ∀ x : Fin q, ∀ v : V, (Finset.univ.filter fun y : Fin q ↦ β (x, y) = v).card < t)
    (hcol : ∀ y : Fin q, ∀ v : V, (Finset.univ.filter fun x : Fin q ↦ β (x, y) = v).card < t) :
    ∃ X_star Y_star : Finset (Fin q),
      X_star.card = n ∧ Y_star.card = n ∧
      Set.InjOn β ((X_star : Set (Fin q)) ×ˢ (Y_star : Set (Fin q))) := by
  classical
  suffices hstep : ∀ s : ℕ, s ≤ n →
      ∃ X_s Y_s : Finset (Fin q),
        Y_s.card = s ∧ X_s.card = n * (4 * n * t) ^ (n - s) ∧
        Set.InjOn β ((X_s : Set (Fin q)) ×ˢ (Y_s : Set (Fin q))) by
    obtain ⟨X_star, Y_star, hY, hX, hinj⟩ := hstep n le_rfl
    exact ⟨X_star, Y_star, by simpa using hX, hY, hinj⟩
  intro s
  induction s with
  | zero =>
    intro _
    have hq_le : n * (4 * n * t) ^ (n - 0) ≤ (Finset.univ : Finset (Fin q)).card := by
      simpa [Fintype.card_fin] using hq_grid
    obtain ⟨X_0, -, hX_0⟩ := Finset.exists_subset_card_eq hq_le
    exact ⟨X_0, ∅, Finset.card_empty, hX_0, by simp⟩
  | succ s ih =>
    intro hs
    have hs_le : s ≤ n := Nat.le_of_succ_le hs
    obtain ⟨X_s, Y_s, hYs, hXs, hinj_s⟩ := ih hs_le
    let R : Finset (Fin q) := Finset.univ \ Y_s
    have hR_card : R.card = q - s := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ Y_s), Finset.card_univ, Fintype.card_fin,
        hYs]
    have hR_ne : R.Nonempty := Finset.card_pos.mp (by omega)
    let clean (x y : Fin q) : Prop := ∀ y' ∈ Y_s, β (x, y) ≠ β (x, y')
    have hclean_card : ∀ x ∈ X_s, R.card ≤ 2 * (R.filter (clean x)).card := by
      intro x _
      let bad : Finset (Fin q) := R.filter fun y ↦ ¬ clean x y
      have hbad_sub :
          bad ⊆ Y_s.biUnion fun y' ↦ Finset.univ.filter fun y ↦ β (x, y) = β (x, y') := by
        intro y hy
        obtain ⟨-, hnc⟩ := Finset.mem_filter.mp hy
        simp only [clean, not_forall, Classical.not_not] at hnc
        obtain ⟨y', hy', hEq⟩ := hnc
        exact Finset.mem_biUnion.mpr ⟨y', hy', Finset.mem_filter.mpr ⟨Finset.mem_univ y, hEq⟩⟩
      have hbad_le : bad.card ≤ n * t :=
        (Finset.card_le_card hbad_sub).trans <| Finset.card_biUnion_le.trans <|
          (Finset.sum_le_sum fun y' _ ↦ (hrow x (β (x, y'))).le).trans <| by
            rw [Finset.sum_const, hYs, smul_eq_mul]
            exact Nat.mul_le_mul_right t hs_le
      have hcov : R ⊆ R.filter (clean x) ∪ bad := fun y hy ↦ by
        by_cases h : clean x y
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hy, h⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy, h⟩)
      have hpart : R.card ≤ (R.filter (clean x)).card + bad.card :=
        (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
      have hR_ge : 2 * (n * t) ≤ R.card := by
        have : 2 * (n * t) + n ≤ q := by simpa [Nat.mul_assoc] using hq_rem
        omega
      omega
    have hsum_eq :
        (∑ x ∈ X_s, (R.filter (clean x)).card) =
          ∑ y ∈ R, (X_s.filter (fun x ↦ clean x y)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    have hsum_le :
        ∑ _ ∈ R, X_s.card ≤ ∑ y ∈ R, 2 * (X_s.filter (fun x ↦ clean x y)).card := by
      calc
        ∑ _ ∈ R, X_s.card = ∑ _ ∈ X_s, R.card := by simp [Nat.mul_comm]
        _ ≤ ∑ x ∈ X_s, 2 * (R.filter (clean x)).card :=
          Finset.sum_le_sum fun x hx ↦ hclean_card x hx
        _ = 2 * ∑ x ∈ X_s, (R.filter (clean x)).card := (Finset.mul_sum _ _ _).symm
        _ = 2 * ∑ y ∈ R, (X_s.filter (fun x ↦ clean x y)).card := by rw [hsum_eq]
        _ = ∑ y ∈ R, 2 * (X_s.filter (fun x ↦ clean x y)).card := Finset.mul_sum _ _ _
    have hex_y : ∃ y ∈ R, X_s.card ≤ 2 * (X_s.filter (fun x ↦ clean x y)).card := by
      by_contra! hlt
      exact absurd hsum_le (not_le_of_gt (Finset.sum_lt_sum_of_nonempty hR_ne hlt))
    obtain ⟨y_new, hy_new_R, hy_new_card⟩ := hex_y
    have hy_new_not : y_new ∉ Y_s := (Finset.mem_sdiff.mp hy_new_R).2
    let X'_s : Finset (Fin q) := X_s.filter fun x ↦ clean x y_new
    let M_next : ℕ := n * (4 * n * t) ^ (n - (s + 1))
    have hXs_split : X_s.card = 2 * ((2 * n * t) * M_next) := by
      have hexp : n - s = (n - (s + 1)) + 1 := by omega
      rw [hXs, hexp, pow_succ]
      dsimp [M_next]
      ring
    have hX'_ge : (2 * n * t) * M_next ≤ X'_s.card := by
      change X_s.card ≤ 2 * X'_s.card at hy_new_card
      omega
    have hgreedy : ∀ m : ℕ, m ≤ M_next →
        ∃ Z : Finset (Fin q),
          Z ⊆ X'_s ∧ Z.card = m ∧
          Set.InjOn β ((Z : Set (Fin q)) ×ˢ (insert y_new Y_s : Finset (Fin q))) := by
      intro m
      induction m with
      | zero =>
        intro _
        exact ⟨∅, Finset.empty_subset _, Finset.card_empty, by simp⟩
      | succ m ihm =>
        intro hm
        have hm_lt : m < M_next := Nat.lt_of_succ_le hm
        obtain ⟨Z, hZ_sub, hZ_card, hinj_Z⟩ := ihm hm_lt.le
        let F₁ : Finset (Fin q) :=
          Z.biUnion fun z ↦ Finset.univ.filter fun x ↦ β (x, y_new) = β (z, y_new)
        let F₂ : Finset (Fin q) :=
          (Z ×ˢ Y_s).biUnion fun p ↦ Finset.univ.filter fun x ↦ β (x, y_new) = β p
        let F₃ : Finset (Fin q) :=
          (Z ×ˢ Y_s).biUnion fun p ↦ Finset.univ.filter fun x ↦ β (x, p.2) = β (p.1, y_new)
        let Forbidden : Finset (Fin q) := F₁ ∪ F₂ ∪ F₃
        have hZ_sub_F₁ : Z ⊆ F₁ := fun z hz ↦
          Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_filter.mpr ⟨Finset.mem_univ z, rfl⟩⟩
        have hF₁_le : F₁.card ≤ m * t :=
          Finset.card_biUnion_le.trans <|
            (Finset.sum_le_sum fun z _ ↦ (hcol y_new (β (z, y_new))).le).trans (by simp [hZ_card])
        have hF₂_le : F₂.card ≤ (m * s) * t :=
          Finset.card_biUnion_le.trans <|
            (Finset.sum_le_sum fun p _ ↦ (hcol y_new (β p)).le).trans
              (by simp [Finset.card_product, hZ_card, hYs])
        have hF₃_le : F₃.card ≤ (m * s) * t :=
          Finset.card_biUnion_le.trans <|
            (Finset.sum_le_sum fun p _ ↦ (hcol p.2 (β (p.1, y_new))).le).trans
              (by simp [Finset.card_product, hZ_card, hYs])
        have hForb_lt : Forbidden.card < X'_s.card := by
          have hunion_le : Forbidden.card ≤ F₁.card + F₂.card + F₃.card :=
            (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
          have hsum_forb : F₁.card + F₂.card + F₃.card ≤ m * (2 * s + 1) * t := by
            calc
              F₁.card + F₂.card + F₃.card ≤ m * t + (m * s) * t + (m * s) * t :=
                Nat.add_le_add (Nat.add_le_add hF₁_le hF₂_le) hF₃_le
              _ = m * (2 * s + 1) * t := by ring
          have hmul_le : m * (2 * s + 1) * t ≤ m * (2 * n * t) := by
            have h2s : 2 * s + 1 ≤ 2 * n := by omega
            calc
              m * (2 * s + 1) * t = m * ((2 * s + 1) * t) := by ring
              _ ≤ m * ((2 * n) * t) := Nat.mul_le_mul_left m (Nat.mul_le_mul_right t h2s)
              _ = m * (2 * n * t) := by ring
          have hlt_next : m * (2 * n * t) < (2 * n * t) * M_next := by
            rw [Nat.mul_comm (2 * n * t) M_next]
            exact Nat.mul_lt_mul_of_pos_right hm_lt (by positivity)
          exact (hunion_le.trans (hsum_forb.trans hmul_le)).trans_lt (hlt_next.trans_le hX'_ge)
        have hex_x : (X'_s \ Forbidden).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp
          exact not_le_of_gt hForb_lt
            (Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp))
        obtain ⟨x_new, hx_mem⟩ := hex_x
        obtain ⟨hx_X', hx_not_forb⟩ := Finset.mem_sdiff.mp hx_mem
        obtain ⟨hx_Xs, hx_clean⟩ := Finset.mem_filter.mp hx_X'
        have hx_not_F₁ : x_new ∉ F₁ := fun h ↦
          hx_not_forb (Finset.mem_union_left _ (Finset.mem_union_left _ h))
        have hx_not_F₂ : x_new ∉ F₂ := fun h ↦
          hx_not_forb (Finset.mem_union_left _ (Finset.mem_union_right _ h))
        have hx_not_F₃ : x_new ∉ F₃ := fun h ↦
          hx_not_forb (Finset.mem_union_right _ h)
        have hx_not_Z : x_new ∉ Z := fun h ↦ hx_not_F₁ (hZ_sub_F₁ h)
        have hcross : ∀ {b₁ z b₂},
            b₁ ∈ (insert y_new Y_s : Finset (Fin q)) → z ∈ Z →
            b₂ ∈ (insert y_new Y_s : Finset (Fin q)) → β (x_new, b₁) ≠ β (z, b₂) := by
          intro b₁ z b₂ hb₁ hz hb₂ hEq
          rcases Finset.mem_insert.mp hb₁ with rfl | hb₁_Y <;>
            rcases Finset.mem_insert.mp hb₂ with rfl | hb₂_Y
          · exact hx_not_F₁ (Finset.mem_biUnion.mpr
              ⟨z, hz, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq⟩⟩)
          · exact hx_not_F₂ (Finset.mem_biUnion.mpr
              ⟨(z, b₂), Finset.mem_product.mpr ⟨hz, hb₂_Y⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq⟩⟩)
          · exact hx_not_F₃ (Finset.mem_biUnion.mpr
              ⟨(z, b₁), Finset.mem_product.mpr ⟨hz, hb₁_Y⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq⟩⟩)
          · have hz_Xs : z ∈ X_s := (Finset.mem_filter.mp (hZ_sub hz)).1
            have hp_eq : (x_new, b₁) = (z, b₂) := hinj_s ⟨hx_Xs, hb₁_Y⟩ ⟨hz_Xs, hb₂_Y⟩ hEq
            have hxz : x_new = z := congrArg Prod.fst hp_eq
            exact hx_not_Z (hxz ▸ hz)
        refine ⟨insert x_new Z, Finset.insert_subset hx_X' hZ_sub,
          by rw [Finset.card_insert_of_notMem hx_not_Z, hZ_card], ?_⟩
        rintro ⟨a₁, b₁⟩ ⟨ha₁, hb₁⟩ ⟨a₂, b₂⟩ ⟨ha₂, hb₂⟩ hEq
        change a₁ ∈ insert x_new Z at ha₁; change b₁ ∈ insert y_new Y_s at hb₁
        change a₂ ∈ insert x_new Z at ha₂; change b₂ ∈ insert y_new Y_s at hb₂
        rcases Finset.mem_insert.mp ha₁ with rfl | ha₁_Z <;>
          rcases Finset.mem_insert.mp ha₂ with rfl | ha₂_Z
        · rcases Finset.mem_insert.mp hb₁ with rfl | hb₁_Y <;>
            rcases Finset.mem_insert.mp hb₂ with rfl | hb₂_Y
          · rfl
          · exact (hx_clean b₂ hb₂_Y hEq).elim
          · exact (hx_clean b₁ hb₁_Y hEq.symm).elim
          · exact hinj_s ⟨hx_Xs, hb₁_Y⟩ ⟨hx_Xs, hb₂_Y⟩ hEq
        · exact (hcross hb₁ ha₂_Z hb₂ hEq).elim
        · exact (hcross hb₂ ha₁_Z hb₁ hEq.symm).elim
        · exact hinj_Z ⟨ha₁_Z, hb₁⟩ ⟨ha₂_Z, hb₂⟩ hEq
    obtain ⟨X_next, -, hX_next_card, hinj_next⟩ := hgreedy M_next le_rfl
    exact ⟨X_next, insert y_new Y_s,
      by rw [Finset.card_insert_of_notMem hy_new_not, hYs], hX_next_card, hinj_next⟩

end Helpers

/-! ### 2. Star Delta-System Bound and Copy Construction for $K^{(k)}_{n,n}$ -/

section MainProofHelpers

universe u
variable {V : Type u}

/-- If a `q`-star of hyperedges `e_c = insert (β_c c) (f_c c)` (`c : Fin q`) inside `E(H)` has core
`f_c c ⊆ I_i` with pairwise intersections `{u₀}` (`u₀ ∈ I_i`) and external vertices `β_c c ∉ I_i`,
and none of `e_c` lies in `allRootContainingEdges H t k` (`3 ≤ k`, `2 ≤ t`), then every value of
`β_c` has multiplicity strictly below `t`. -/
private lemma fiber_card_lt_of_star [DecidableEq V] {k t q : ℕ} (hk : 3 ≤ k) (ht : 2 ≤ t)
    {H : Hypergraph V} {I_i : Set V} {u₀ : V} (hu₀ : u₀ ∈ I_i)
    {w_map : Fin q → V} (huw : ∀ c, w_map c ≠ u₀)
    {f_c : Fin q → Set V} (hf_I : ∀ c, f_c c ⊆ I_i)
    (hf_sub : ∀ c, ({u₀, w_map c} : Set V) ⊆ f_c c)
    (hf_inter : ∀ c₁ c₂, c₁ ≠ c₂ → f_c c₁ ∩ f_c c₂ = {u₀})
    {e_c : Fin q → Set V} (he_mem : ∀ c, e_c c ∈ E(H))
    (he_not : ∀ c, e_c c ∉ allRootContainingEdges H t k)
    {β_c : Fin q → V} (hβ_not_I : ∀ c, β_c c ∉ I_i)
    (he_eq : ∀ c, e_c c = insert (β_c c) (f_c c)) (v : V) :
    (Finset.univ.filter fun c : Fin q ↦ β_c c = v).card < t := by
  by_contra! hge
  obtain ⟨T_set, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hge
  obtain ⟨c₀, hc₀⟩ : T_set.Nonempty := Finset.card_pos.mp (by omega)
  have hβ_eq : ∀ c ∈ T_set, β_c c = v := fun c hc ↦ (Finset.mem_filter.mp (hT_sub hc)).2
  have hv_not_I : v ∉ I_i := hβ_eq c₀ hc₀ ▸ hβ_not_I c₀
  have he_c_v : ∀ c ∈ T_set, e_c c = insert v (f_c c) := fun c hc ↦ by
    rw [he_eq c, hβ_eq c hc]
  have hinj_e : Set.InjOn e_c (T_set : Set (Fin q)) := by
    intro c₁ hc₁ c₂ hc₂ hEq
    by_contra hne
    have hw₁_e₂ : w_map c₁ ∈ e_c c₂ :=
      hEq ▸ (he_c_v c₁ hc₁ ▸ Set.mem_insert_of_mem v (hf_sub c₁ (Or.inr rfl)))
    rw [he_c_v c₂ hc₂] at hw₁_e₂
    rcases Set.mem_insert_iff.mp hw₁_e₂ with hw_v | hw_f₂
    · exact hv_not_I (hw_v ▸ hf_I c₁ (hf_sub c₁ (Or.inr rfl)))
    · have hw_inter : w_map c₁ ∈ ({u₀} : Set V) :=
        hf_inter c₁ c₂ hne ▸ ⟨hf_sub c₁ (Or.inr rfl), hw_f₂⟩
      exact huw c₁ (Set.mem_singleton_iff.mp hw_inter)
  let D : Set (Set V) := e_c '' (T_set : Set (Fin q))
  let d : Set V := {u₀, v}
  have hD_sub : D ⊆ E(H) := by rintro _ ⟨c, -, rfl⟩; exact he_mem c
  have hD_fin : D.Finite := T_set.finite_toSet.image e_c
  have hD_card : D.ncard = t := by
    rw [hinj_e.ncard_image, Set.ncard_coe_finset, hT_card]
  have hD_pair : ∀ s₁ ∈ D, ∀ s₂ ∈ D, s₁ ≠ s₂ → s₁ ∩ s₂ = d := by
    rintro _ ⟨c₁, hc₁, rfl⟩ _ ⟨c₂, hc₂, rfl⟩ hne
    have hc_ne : c₁ ≠ c₂ := fun h ↦ hne (congrArg e_c h)
    rw [he_c_v c₁ hc₁, he_c_v c₂ hc₂]
    ext z
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, d, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨h₁ | hz₁, h₂ | hz₂⟩
      · exact Or.inr h₁
      · exact (hv_not_I (hf_I c₂ (h₁ ▸ hz₂))).elim
      · exact (hv_not_I (hf_I c₁ (h₂ ▸ hz₁))).elim
      · exact Or.inl (Set.mem_singleton_iff.mp (hf_inter c₁ c₂ hc_ne ▸ ⟨hz₁, hz₂⟩))
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (hf_sub c₁ (Or.inl rfl)), Or.inr (hf_sub c₂ (Or.inl rfl))⟩
      · exact ⟨Or.inl rfl, Or.inl rfl⟩
  obtain ⟨s₁, hs₁, s₂, hs₂, hs_ne⟩ := (Set.one_lt_ncard hD_fin).mp (by omega : 1 < D.ncard)
  have hD_inter : (⋂ s ∈ D, s) = d := by
    apply Set.Subset.antisymm
    · intro z hz
      rw [← hD_pair s₁ hs₁ s₂ hs₂ hs_ne]
      exact ⟨Set.mem_iInter₂.mp hz s₁ hs₁, Set.mem_iInter₂.mp hz s₂ hs₂⟩
    · intro z hz
      rw [Set.mem_iInter₂]
      intro s hs
      by_cases h : s = s₁
      · subst h; exact ((hD_pair s hs s₂ hs₂ hs_ne).symm ▸ hz).1
      · exact ((hD_pair s hs s₁ hs₁ h).symm ▸ hz).1
  have hDelta : IsDeltaSystem E(H) t D d := ⟨hD_sub, hD_fin, hD_card, hD_inter, hD_pair⟩
  have hd_sub_c₀ : d ⊆ e_c c₀ := hDelta.subset_of_mem ⟨c₀, hc₀, rfl⟩
  have hd_root : d ∈ E(rootHypergraph H t 2) :=
    ⟨hd_sub_c₀.trans (H.subset_vertexSet_of_mem_edgeSet (he_mem c₀)),
      Set.toFinite d, Set.ncard_pair (fun h ↦ hv_not_I (h ▸ hu₀)), D, hDelta⟩
  exact he_not c₀ (mem_allRootContainingEdges_iff.mpr
    ⟨2, Finset.mem_Ico.mpr ⟨le_rfl, hk⟩, he_mem c₀, d, hd_root, hd_sub_c₀⟩)

/-- Canonical bijection between `Fin n × Fin n` and the edge set of
`completeBipartiteGraph (Fin n) (Fin n)`. -/
private noncomputable def bipartitePairEdgeEquiv (n : ℕ) :
    Fin n × Fin n ≃ (completeBipartiteGraph (Fin n) (Fin n)).edgeSet :=
  Equiv.ofBijective
    (fun p : Fin n × Fin n ↦
      ⟨s(Sum.inl p.1, Sum.inr p.2), by simp [SimpleGraph.edgeSet_completeBipartiteGraph]⟩)
    ⟨fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hEq ↦ by
      rcases Sym2.eq_iff.mp (Subtype.mk.inj hEq) with ⟨ha, hb⟩ | ⟨ha, -⟩
      · exact Prod.ext (Sum.inl.inj ha) (Sum.inr.inj hb)
      · exact (Sum.inl_ne_inr ha).elim,
     fun ⟨e, he⟩ ↦ by
      rw [SimpleGraph.edgeSet_completeBipartiteGraph] at he
      obtain ⟨p, rfl⟩ := he
      exact ⟨p, rfl⟩⟩

private lemma bipartitePairEdgeEquiv_fst {n : ℕ} (p : Fin n × Fin n) :
    (bipartitePairEdgeEquiv n p).1 = s(Sum.inl p.1, Sum.inr p.2) := rfl

/-- Constructing a subhypergraph of a `k`-uniform hypergraph `H` isomorphic to
`completeBipartiteExpansion n k` (`1 ≤ n`) from an injective core map `core : Fin n ⊕ Fin n → V`
and `n × n` hyperedges `E_map : Fin n × Fin n → Set V` in `E(H)` whose pairwise intersections equal
the corresponding core pairs. -/
private lemma exists_completeBipartiteExpansion_of_grid {k n : ℕ} (hn : 1 ≤ n)
    {H : Hypergraph V} (hu : H.IsUniform k)
    (core : Fin n ⊕ Fin n → V) (hcore_inj : Function.Injective core)
    (hcore_memV : ∀ w, core w ∈ V(H))
    (E_map : Fin n × Fin n → Set V) (hE_mem : ∀ p, E_map p ∈ E(H))
    (hpair_sub : ∀ p : Fin n × Fin n,
      ({core (Sum.inl p.1), core (Sum.inr p.2)} : Set V) ⊆ E_map p)
    (hinter : ∀ p₁ p₂ : Fin n × Fin n, p₁ ≠ p₂ →
      E_map p₁ ∩ E_map p₂ =
        ({core (Sum.inl p₁.1), core (Sum.inr p₁.2)} : Set V) ∩
        {core (Sum.inl p₂.1), core (Sum.inr p₂.2)}) :
    ∃ H'' : Hypergraph V,
      H''.IsSubhypergraph H ∧ Nonempty ((completeBipartiteExpansion n k).Iso H'') := by
  classical
  let G := completeBipartiteGraph (Fin n) (Fin n)
  let eqv := bipartitePairEdgeEquiv n
  let cSet (p : Fin n × Fin n) : Set V := {core (Sum.inl p.1), core (Sum.inr p.2)}
  have hcSet_eq_img : ∀ p : Fin n × Fin n,
      cSet p = core '' ((eqv p).1 : Set (Fin n ⊕ Fin n)) := by
    intro p
    ext z
    simp [cSet, eqv, bipartitePairEdgeEquiv_fst]
  have hcore_in_E : ∀ (p : Fin n × Fin n) (w : Fin n ⊕ Fin n),
      core w ∈ E_map p ↔ core w ∈ cSet p := by
    intro p w
    refine ⟨fun hwe ↦ ?_, fun hwc ↦ hpair_sub p hwc⟩
    by_contra hwnot
    let z₀ : Fin n := ⟨0, hn⟩
    let q : Fin n × Fin n := Sum.elim (fun r ↦ (r, z₀)) (fun s ↦ (z₀, s)) w
    have hw_cq : core w ∈ cSet q := by cases w <;> [exact Or.inl rfl; exact Or.inr rfl]
    have hpq : p ≠ q := fun hEq ↦ hwnot (hEq ▸ hw_cq)
    have hw_in : core w ∈ E_map p ∩ E_map q := ⟨hwe, hpair_sub q hw_cq⟩
    rw [hinter p q hpq] at hw_in
    exact hwnot hw_in.1
  let priv (p : Fin n × Fin n) : Set V := E_map p \ cSet p
  have hpriv_card : ∀ p, (priv p).Finite ∧ (priv p).ncard = k - 2 := fun p ↦ by
    have he_fin := (hu _ (hE_mem p)).1
    have hne : core (Sum.inl p.1) ≠ core (Sum.inr p.2) := fun h ↦ Sum.inl_ne_inr (hcore_inj h)
    refine ⟨he_fin.sdiff, ?_⟩
    rw [Set.ncard_sdiff' (hpair_sub p) he_fin, (hu _ (hE_mem p)).2, Set.ncard_pair hne]
  have hpriv_equiv : ∀ p, Nonempty (Fin (k - 2) ≃ priv p) := fun p ↦ by
    have _ : Finite (priv p) := (hpriv_card p).1.to_subtype
    exact ⟨(Finite.equivFinOfCardEq ((Nat.card_coe_set_eq _).trans (hpriv_card p).2)).symm⟩
  let privEquiv : ∀ p, Fin (k - 2) ≃ priv p := fun p ↦ Classical.choice (hpriv_equiv p)
  let emb : (Fin n ⊕ Fin n) ⊕ G.edgeSet × Fin (k - 2) → V :=
    Sum.elim core (fun x ↦ (privEquiv (eqv.symm x.1) x.2).1)
  have hemb_inj : Function.Injective emb := by
    rintro (w₁ | ⟨e₁, r₁⟩) (w₂ | ⟨e₂, r₂⟩) hEq
    · exact congrArg Sum.inl (hcore_inj hEq)
    · dsimp [emb] at hEq
      have hm : core w₁ ∈ priv (eqv.symm e₂) := hEq ▸ (privEquiv (eqv.symm e₂) r₂).2
      exact (hm.2 ((hcore_in_E (eqv.symm e₂) w₁).mp hm.1)).elim
    · dsimp [emb] at hEq
      have hm : core w₂ ∈ priv (eqv.symm e₁) := hEq.symm ▸ (privEquiv (eqv.symm e₁) r₁).2
      exact (hm.2 ((hcore_in_E (eqv.symm e₁) w₂).mp hm.1)).elim
    · dsimp [emb] at hEq
      let p₁ := eqv.symm e₁; let p₂ := eqv.symm e₂
      have hm₁ := (privEquiv p₁ r₁).2
      have hm₂ : (privEquiv p₁ r₁).1 ∈ priv p₂ := hEq ▸ (privEquiv p₂ r₂).2
      have hp_eq : p₁ = p₂ := by
        by_contra hne
        have hin : (privEquiv p₁ r₁).1 ∈ E_map p₁ ∩ E_map p₂ := ⟨hm₁.1, hm₂.1⟩
        rw [hinter p₁ p₂ hne] at hin
        exact hm₁.2 hin.1
      cases eqv.symm.injective hp_eq
      cases (privEquiv p₁).injective (Subtype.ext hEq)
      rfl
  have hemb_edge : ∀ e : G.edgeSet, emb '' graphExpansionEdge G k e = E_map (eqv.symm e) := by
    intro e
    let p := eqv.symm e
    have he_p : e = eqv p := (eqv.apply_symm_apply e).symm
    ext z
    simp only [graphExpansionEdge_def, Set.image_union, Set.mem_union]
    have hleft : emb '' (Sum.inl '' (e.1 : Set (Fin n ⊕ Fin n))) = cSet p := by
      rw [he_p, ← Set.image_comp, hcSet_eq_img p]; rfl
    have hright : emb '' (Set.range fun r : Fin (k - 2) ↦
        (Sum.inr (e, r) : (Fin n ⊕ Fin n) ⊕ G.edgeSet × Fin (k - 2))) = priv p := by
      ext y
      simp only [Set.mem_image, Set.mem_range, emb]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨r, rfl⟩, rfl⟩; exact (privEquiv p r).2
      · intro hy; exact ⟨Sum.inr (e, (privEquiv p).symm ⟨y, hy⟩), ⟨_, rfl⟩, by simp [p]⟩
    rw [hleft, hright]
    change z ∈ cSet p ∨ z ∈ E_map p \ cSet p ↔ z ∈ E_map p
    exact ⟨fun h ↦ h.elim (fun hzc ↦ hpair_sub p hzc) And.left,
      fun hze ↦ by by_cases hzc : z ∈ cSet p <;> [exact Or.inl hzc; exact Or.inr ⟨hze, hzc⟩]⟩
  let H'' : Hypergraph V :=
    { vertexSet := Set.range emb
      edgeSet := Set.range E_map
      subset_vertexSet_of_mem_edgeSet' := by
        rintro _ ⟨p, rfl⟩ z hz
        obtain ⟨u, -, rfl⟩ : z ∈ emb '' graphExpansionEdge G k (eqv p) := by
          simpa [hemb_edge (eqv p)] using hz
        exact ⟨u, rfl⟩ }
  have hsub : H''.IsSubhypergraph H := Hypergraph.isSubhypergraph_iff.mpr
    ⟨by rintro _ ⟨w | ⟨e, r⟩, rfl⟩
        · exact hcore_memV w
        · exact H.mem_vertexSet_of_mem_edgeSet (hE_mem (eqv.symm e))
            (privEquiv (eqv.symm e) r).2.1,
     by rintro _ ⟨p, rfl⟩; exact hE_mem p⟩
  let toEquiv : V(completeBipartiteExpansion n k) ≃ V(H'') :=
    (Equiv.Set.univ _).trans (Equiv.ofInjective emb hemb_inj)
  have hcoe : ∀ u, (toEquiv ⟨u, Set.mem_univ u⟩ : V) = emb u :=
    fun u ↦ congrArg Subtype.val (Equiv.ofInjective_apply emb hemb_inj u)
  have hmap : ∀ e : G.edgeSet,
      (Subtype.val '' (toEquiv '' (Subtype.val ⁻¹' graphExpansionEdge G k e :
        Set V(completeBipartiteExpansion n k)))) = emb '' graphExpansionEdge G k e := by
    intro e; ext z; simp only [Set.mem_image, Set.mem_preimage]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨⟨u, _⟩, hu, rfl⟩, rfl⟩; exact ⟨u, hu, hcoe u⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨toEquiv ⟨u, Set.mem_univ u⟩, ⟨⟨u, Set.mem_univ u⟩, hu, rfl⟩, (hcoe u).symm⟩
  refine ⟨H'', hsub, ⟨⟨toEquiv, ?_⟩⟩⟩
  ext s
  simp only [Hypergraph.mapSet_def, Set.mem_image, mem_graphExpansion_edgeSet_iff, H'',
    Set.mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨e, rfl⟩, rfl⟩
    exact ⟨eqv.symm e, ((hmap e).trans (hemb_edge e)).symm⟩
  · rintro ⟨p, rfl⟩
    exact ⟨graphExpansionEdge G k (eqv p), ⟨eqv p, rfl⟩,
      (hmap (eqv p)).trans (by simpa using hemb_edge (eqv p))⟩

/-- Final contradiction step of Theorem 1.2 (`main.tex:603-683`): if a single layer trace
`HF = (I_i, F_i)` (`F_i = {e ∩ I_i | e ∈ E_i^{⋆⋆}}`) has uncountable cardinal chromatic number and
`completeBipartiteExpansion m (k - 1)` is `(k - 1)`-obligatory for all `m ≥ 1`, then `H` contains a
copy of `completeBipartiteExpansion n k`. -/
private lemma exists_copy_of_uncountable_layer_trace {k n t : ℕ} (hk3 : 3 ≤ k) (hn : 1 ≤ n)
    (ht2 : 2 ≤ t) {H : Hypergraph V} (hVH : V(H) = Set.univ) (hu : H.IsUniform k)
    (hobl_prev : ∀ m : ℕ, 1 ≤ m → IsObligatory.{u} (k - 1) (completeBipartiteExpansion m (k - 1)))
    {I_i : Set V} {E_sstar_i : Set (Set V)}
    (hE_sstar : ∀ e ∈ E_sstar_i,
      e ∈ E(H) ∧ e ∉ allRootContainingEdges H t k ∧ (e ∩ I_i).ncard = k - 1)
    {HF_i : Hypergraph V} (hHF_V : V(HF_i) = I_i)
    (hHF_E : E(HF_i) = (fun e ↦ e ∩ I_i) '' E_sstar_i)
    (hHF_unif : HF_i.IsUniform (k - 1))
    (hχ_HFi : Cardinal.aleph 1 ≤ cardinalChromaticNumber HF_i) :
    ∃ H'' : Hypergraph V,
      H''.IsSubhypergraph H ∧ Nonempty ((completeBipartiteExpansion n k).Iso H'') := by
  classical
  let q : ℕ := max (n * (4 * n * t) ^ n) (2 * n * t + n)
  have hq1 : 1 ≤ q := (by omega : 1 ≤ 2 * n * t + n).trans (le_max_right _ _)
  obtain ⟨H_sub, hH_sub, ⟨φ⟩⟩ := hobl_prev q hq1 V HF_i hHF_unif hχ_HFi
  let G_q := completeBipartiteGraph (Fin q) (Fin q)
  let eqv_q := bipartitePairEdgeEquiv q
  let core_q : Fin q ⊕ Fin q → V := fun w ↦ (φ.toEquiv ⟨Sum.inl w, Set.mem_univ _⟩).1
  have hcore_q_inj : Function.Injective core_q := fun w₁ w₂ hEq ↦
    Sum.inl.inj (Subtype.mk.inj (φ.toEquiv.injective (Subtype.ext hEq)))
  have hcore_q_I : ∀ w, core_q w ∈ I_i := fun w ↦
    hHF_V ▸ hH_sub.1 (φ.toEquiv ⟨Sum.inl w, Set.mem_univ _⟩).2
  let x_map : Fin q → V := fun a ↦ core_q (Sum.inl a)
  let y_map : Fin q → V := fun b ↦ core_q (Sum.inr b)
  have hx_inj : Function.Injective x_map := fun _ _ h ↦ Sum.inl.inj (hcore_q_inj h)
  have hy_inj : Function.Injective y_map := fun _ _ h ↦ Sum.inr.inj (hcore_q_inj h)
  have hxy_ne : ∀ a b, x_map a ≠ y_map b := fun _ _ h ↦ Sum.inl_ne_inr (hcore_q_inj h)
  have hmap_inl_q : ∀ S : Set (Fin q ⊕ Fin q),
      Hypergraph.mapSet φ.toEquiv (Sum.inl '' S) = core_q '' S := by
    intro S; ext z; simp only [Hypergraph.mem_mapSet_iff, Set.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨w | _, _⟩, ⟨_, hw', hEq⟩, rfl⟩
      · cases Sum.inl.inj hEq; exact ⟨w, hw', rfl⟩
      · exact (Sum.inl_ne_inr hEq).elim
    · rintro ⟨w, hw, rfl⟩
      exact ⟨⟨Sum.inl w, Set.mem_univ _⟩, ⟨w, hw, rfl⟩, rfl⟩
  let f_xy : Fin q × Fin q → Set V := fun p ↦
    Hypergraph.mapSet φ.toEquiv (graphExpansionEdge G_q (k - 1) (eqv_q p))
  have hf_mem : ∀ p, f_xy p ∈ (fun e ↦ e ∩ I_i) '' E_sstar_i := fun p ↦
    hHF_E ▸ hH_sub.2 (φ.map_edgeSet ▸ Set.mem_image_of_mem _
      (mem_graphExpansion_edgeSet_iff.mpr ⟨eqv_q p, rfl⟩))
  have hf_I : ∀ p, f_xy p ⊆ I_i := by
    intro p; obtain ⟨_, -, hEq⟩ := hf_mem p; exact hEq ▸ Set.inter_subset_right
  have heqv_q_img : ∀ p : Fin q × Fin q,
      core_q '' ((eqv_q p).1 : Set (Fin q ⊕ Fin q)) = {x_map p.1, y_map p.2} := by
    intro p; ext z; simp [eqv_q, bipartitePairEdgeEquiv_fst, x_map, y_map]
  have hf_sub : ∀ p, ({x_map p.1, y_map p.2} : Set V) ⊆ f_xy p := by
    intro p z hz
    rw [← heqv_q_img p, ← hmap_inl_q] at hz
    obtain ⟨u, hu_mem, rfl⟩ := (Hypergraph.mem_mapSet_iff φ.toEquiv).mp hz
    exact (Hypergraph.val_mem_mapSet_iff φ.toEquiv u).mpr
      (graphExpansion_edge_subset G_q (k - 1) (eqv_q p) hu_mem)
  have hmap_inter : ∀ s₁ s₂,
      Hypergraph.mapSet φ.toEquiv (s₁ ∩ s₂) =
        Hypergraph.mapSet φ.toEquiv s₁ ∩ Hypergraph.mapSet φ.toEquiv s₂ := by
    intro s₁ s₂; ext z; simp only [Hypergraph.mem_mapSet_iff, Set.mem_inter_iff]
    refine ⟨fun ⟨u, ⟨h₁, h₂⟩, hzu⟩ ↦ ⟨⟨u, h₁, hzu⟩, ⟨u, h₂, hzu⟩⟩, ?_⟩
    rintro ⟨⟨u₁, h₁, hzu₁⟩, ⟨u₂, h₂, hzu₂⟩⟩
    have : u₁ = u₂ := φ.toEquiv.injective (Subtype.ext (hzu₁.trans hzu₂.symm))
    exact ⟨u₁, ⟨h₁, this ▸ h₂⟩, hzu₁⟩
  have hf_inter : ∀ p₁ p₂ : Fin q × Fin q, p₁ ≠ p₂ →
      f_xy p₁ ∩ f_xy p₂ = ({x_map p₁.1, y_map p₁.2} : Set V) ∩ {x_map p₂.1, y_map p₂.2} := by
    intro p₁ p₂ hne
    have he_ne : eqv_q p₁ ≠ eqv_q p₂ := fun h ↦ hne (eqv_q.injective h)
    calc
      f_xy p₁ ∩ f_xy p₂ = Hypergraph.mapSet φ.toEquiv
          (graphExpansionEdge G_q (k - 1) (eqv_q p₁) ∩
            graphExpansionEdge G_q (k - 1) (eqv_q p₂)) := (hmap_inter _ _).symm
      _ = Hypergraph.mapSet φ.toEquiv
          (Sum.inl '' (((eqv_q p₁).1 : Set _) ∩ ((eqv_q p₂).1 : Set _))) := by
        simpa using congrArg (Hypergraph.mapSet φ.toEquiv)
          (graphExpansion_edge_inter (F := G_q) (k := k - 1) he_ne)
      _ = core_q '' (((eqv_q p₁).1 : Set _) ∩ ((eqv_q p₂).1 : Set _)) := hmap_inl_q _
      _ = (core_q '' ((eqv_q p₁).1 : Set _)) ∩ (core_q '' ((eqv_q p₂).1 : Set _)) :=
        Set.image_inter hcore_q_inj
      _ = ({x_map p₁.1, y_map p₁.2} : Set V) ∩ {x_map p₂.1, y_map p₂.2} := by
        rw [heqv_q_img, heqv_q_img]
  choose e_xy he_xy_sstar he_xy_inter using hf_mem
  have he_xy_E : ∀ p, e_xy p ∈ E(H) := fun p ↦ (hE_sstar _ (he_xy_sstar p)).1
  have he_xy_not_E' : ∀ p, e_xy p ∉ allRootContainingEdges H t k :=
    fun p ↦ (hE_sstar _ (he_xy_sstar p)).2.1
  have hex_beta : ∀ p : Fin q × Fin q, ∃ b : V, e_xy p \ f_xy p = {b} := fun p ↦ by
    apply Set.ncard_eq_one.mp
    have he_fin : (e_xy p).Finite := hu.finite_of_mem (he_xy_E p)
    have hsub_p : f_xy p ⊆ e_xy p := he_xy_inter p ▸ Set.inter_subset_left
    have hf_card : (f_xy p).ncard = k - 1 :=
      he_xy_inter p ▸ (hE_sstar _ (he_xy_sstar p)).2.2
    rw [Set.ncard_sdiff' hsub_p he_fin, hu.ncard_eq (he_xy_E p), hf_card]
    omega
  choose β_xy hβ_xy using hex_beta
  have hβ_not_I : ∀ p, β_xy p ∉ I_i := fun p hβI ↦ by
    have hmem : β_xy p ∈ e_xy p \ f_xy p := (hβ_xy p).symm ▸ Set.mem_singleton _
    exact hmem.2 (he_xy_inter p ▸ ⟨hmem.1, hβI⟩)
  have he_xy_eq : ∀ p, e_xy p = insert (β_xy p) (f_xy p) := fun p ↦ by
    have hsub_p : f_xy p ⊆ e_xy p := he_xy_inter p ▸ Set.inter_subset_left
    have hβ_in : β_xy p ∈ e_xy p := ((hβ_xy p).symm ▸ Set.mem_singleton _).1
    ext z; simp only [Set.mem_insert_iff]
    refine ⟨fun hze ↦ ?_, fun h ↦ h.elim (fun hEq ↦ hEq ▸ hβ_in) fun hzf ↦ hsub_p hzf⟩
    by_cases hzf : z ∈ f_xy p
    · exact Or.inr hzf
    · exact Or.inl (Set.mem_singleton_iff.mp (hβ_xy p ▸ ⟨hze, hzf⟩))
  have hrow_lt : ∀ a : Fin q, ∀ v : V,
      (Finset.univ.filter fun b : Fin q ↦ β_xy (a, b) = v).card < t := fun a v ↦ by
    refine fiber_card_lt_of_star hk3 ht2 (hcore_q_I (Sum.inl a))
      (fun b ↦ (hxy_ne a b).symm) (fun b ↦ hf_I (a, b)) (fun b ↦ hf_sub (a, b))
      (fun b₁ b₂ hne ↦ ?_) (fun b ↦ he_xy_E (a, b)) (fun b ↦ he_xy_not_E' (a, b))
      (fun b ↦ hβ_not_I (a, b)) (fun b ↦ he_xy_eq (a, b)) v
    rw [hf_inter (a, b₁) (a, b₂) (fun h ↦ hne (Prod.ext_iff.mp h).2)]
    ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, fun hEq ↦ ⟨Or.inl hEq, Or.inl hEq⟩⟩
    rintro ⟨rfl | rfl, h₂ | h₂⟩
    · rfl
    · exact (hxy_ne a b₂ h₂).elim
    · exact (hxy_ne a b₁ h₂.symm).elim
    · exact (hne (hy_inj h₂)).elim
  have hcol_lt : ∀ b : Fin q, ∀ v : V,
      (Finset.univ.filter fun a : Fin q ↦ β_xy (a, b) = v).card < t := fun b v ↦ by
    refine fiber_card_lt_of_star hk3 ht2 (hcore_q_I (Sum.inr b))
      (fun a ↦ hxy_ne a b) (fun a ↦ hf_I (a, b))
      (fun a ↦ by rw [Set.pair_comm]; exact hf_sub (a, b))
      (fun a₁ a₂ hne ↦ ?_) (fun a ↦ he_xy_E (a, b)) (fun a ↦ he_xy_not_E' (a, b))
      (fun a ↦ hβ_not_I (a, b)) (fun a ↦ he_xy_eq (a, b)) v
    rw [hf_inter (a₁, b) (a₂, b) (fun h ↦ hne (Prod.ext_iff.mp h).1)]
    ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, fun hEq ↦ ⟨Or.inr hEq, Or.inr hEq⟩⟩
    rintro ⟨rfl | rfl, h₂ | h₂⟩
    · exact (hne (hx_inj h₂)).elim
    · exact (hxy_ne a₁ b h₂).elim
    · exact (hxy_ne a₂ b h₂.symm).elim
    · rfl
  obtain ⟨X_star, Y_star, hX_card, hY_card, hinj_β⟩ :=
    exists_rainbow_subgrid hn (by omega : 1 ≤ t) (le_max_left _ _) (le_max_right _ _)
      β_xy hrow_lt hcol_lt
  let embX : Fin n ≃ X_star := (Finset.equivFinOfCardEq hX_card).symm
  let embY : Fin n ≃ Y_star := (Finset.equivFinOfCardEq hY_card).symm
  let core_n : Fin n ⊕ Fin n → V :=
    Sum.elim (fun r ↦ x_map (embX r).1) (fun s ↦ y_map (embY s).1)
  have hcore_n_inj : Function.Injective core_n := by
    rintro (r₁ | s₁) (r₂ | s₂) hEq
    · exact congrArg Sum.inl (embX.injective (Subtype.ext (hx_inj hEq)))
    · exact (hxy_ne (embX r₁).1 (embY s₂).1 hEq).elim
    · exact (hxy_ne (embX r₂).1 (embY s₁).1 hEq.symm).elim
    · exact congrArg Sum.inr (embY.injective (Subtype.ext (hy_inj hEq)))
  let gridPt (p : Fin n × Fin n) : Fin q × Fin q := ((embX p.1).1, (embY p.2).1)
  let E_map : Fin n × Fin n → Set V := fun p ↦ e_xy (gridPt p)
  refine exists_completeBipartiteExpansion_of_grid hn hu core_n hcore_n_inj
    (fun _ ↦ hVH ▸ Set.mem_univ _) E_map (fun p ↦ he_xy_E (gridPt p))
    (fun p ↦ (hf_sub (gridPt p)).trans (he_xy_inter (gridPt p) ▸ Set.inter_subset_left))
    (fun p₁ p₂ hne ↦ ?_)
  have hgp_ne : gridPt p₁ ≠ gridPt p₂ := fun hEq ↦ by
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.mp hEq
    exact hne (Prod.ext (embX.injective (Subtype.ext h₁)) (embY.injective (Subtype.ext h₂)))
  have hβ_ne : β_xy (gridPt p₁) ≠ β_xy (gridPt p₂) := fun hEq ↦
    hgp_ne (hinj_β ⟨(embX p₁.1).2, (embY p₁.2).2⟩ ⟨(embX p₂.1).2, (embY p₂.2).2⟩ hEq)
  have hinter_eq : E_map p₁ ∩ E_map p₂ = f_xy (gridPt p₁) ∩ f_xy (gridPt p₂) := by
    dsimp [E_map]
    rw [he_xy_eq (gridPt p₁), he_xy_eq (gridPt p₂)]
    ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff]
    refine ⟨?_, fun ⟨h₁, h₂⟩ ↦ ⟨Or.inr h₁, Or.inr h₂⟩⟩
    rintro ⟨rfl | hz₁, hEq₂ | hz₂⟩
    · exact (hβ_ne hEq₂).elim
    · exact (hβ_not_I (gridPt p₁) (hf_I (gridPt p₂) hz₂)).elim
    · exact (hβ_not_I (gridPt p₂) (hEq₂ ▸ hf_I (gridPt p₁) hz₁)).elim
    · exact ⟨hz₁, hz₂⟩
  exact hinter_eq.trans (hf_inter (gridPt p₁) (gridPt p₂) hgp_ne)

end MainProofHelpers

/-! ### 3. Main Theorem 1.2 and Bipartite / Even-Cycle Expansion Corollaries -/

section MainResults

universe u

/-- **Theorem 1.2** (`main.tex:452-455, 486-683`): for all integers `k ≥ 2` and `n ≥ 1`, the
`k`-uniform complete bipartite expansion `completeBipartiteExpansion n k` ($K^{(k)}_{n,n}$) is
`k`-obligatory. -/
theorem completeBipartiteExpansion_isObligatory (k n : ℕ) (hk : 2 ≤ k) (hn : 1 ≤ n) :
    IsObligatory.{u} k (completeBipartiteExpansion n k) := by
  revert n
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro n hn
    rcases eq_or_lt_of_le hk with rfl | hk3
    · exact completeBipartite_two_isObligatory n hn
    · change 3 ≤ k at hk3
      by_contra hnot
      obtain ⟨κ, V, H, hκ, hVH, hVcard, hu, hχ, hfree, hmin⟩ :=
        exists_minimal_counterexample hk hnot
      have h2H : HasTwoLeEdges H := hasTwoLeEdges_of_isUniform hu hk
      let t : ℕ := k * n ^ 2 + 1
      have ht2 : 2 ≤ t := by
        have : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n hn
        dsimp [t]; nlinarith
      let E' : Set (Set V) := allRootContainingEdges H t k
      have hE'_le : cardinalChromaticNumber (H.spanningSub E') ≤ (ℵ₀ : Cardinal.{u}) :=
        (claim_2_1_upper_edges_countable hn hk
          (fun ℓ hℓ hℓk ↦ ih ℓ hℓk hℓ n hn) hu hfree).2
      let E'' : Set (Set V) := E(H) \ E'
      have hE''_sub : E'' ⊆ E(H) := Set.sdiff_subset
      have hχ_E'' : Cardinal.aleph 1 ≤ cardinalChromaticNumber (H.spanningSub E'') :=
        zykov_diff_uncountable h2H hχ (allRootContainingEdges_subset_edgeSet H t k) hE'_le
      let _ : (hypergraphLang k).Structure V := hypergraphStructure k H
      let θ : Ordinal.{u} := κ.ord.cof.ord
      have hθ_lim : Order.IsSuccLimit θ :=
        Cardinal.isSuccLimit_ord
          (Cardinal.isRegular_cof (Cardinal.isSuccLimit_ord hκ.le)).aleph0_le
      obtain ⟨M, hM0, hElem, hMono, hCard, hLim, hUniv⟩ :=
        exists_continuous_elementary_chain k H hκ hVcard
      let I : Ordinal.{u} → Set V := fun i ↦ M (i + 1) \ M i
      have hI_disj : ∀ i j, i ≠ j → Disjoint (I i) (I j) :=
        fun _ _ hij ↦ disjoint_layer_of_monotone hMono hij
      have hI_card : ∀ i < θ, #(I i) < κ := fun i hi ↦
        (Cardinal.mk_subtype_mono Set.sdiff_subset).trans_lt
          (hCard (i + 1) (hθ_lim.add_one_lt hi))
      let E_star : Ordinal.{u} → Set (Set V) := fun i ↦ {e ∈ E'' | e ⊆ I i}
      let E_sstar : Ordinal.{u} → Set (Set V) := fun i ↦ {e ∈ E'' | (e ∩ I i).ncard = k - 1}
      let U_star : Set (Set V) := ⋃ i < θ, E_star i
      let U_sstar : Set (Set V) := ⋃ i < θ, E_sstar i
      have hU_star_sub : U_star ⊆ E'' := Set.iUnion₂_subset fun _ _ _ he ↦ he.1
      have hcol_star : cardinalChromaticNumber (H.spanningSub U_star) ≤ (ℵ₀ : Cardinal.{u}) := by
        refine countable_spanningSub_of_disjoint_layers h2H hI_disj E_star fun i hi ↦ ?_
        obtain ⟨f, hf⟩ := hmin (I i) (E_star i) (hI_card i hi)
          (fun _ he ↦ hE''_sub he.1) (fun _ he ↦ he.2)
        refine ⟨f, fun e he ↦ ?_⟩
        obtain ⟨u, hue, v, hve, hne⟩ := hf e he
        exact ⟨u, ⟨hue, he.2 hue⟩, v, ⟨hve, he.2 hve⟩, hne⟩
      let H'' : Hypergraph V := H.spanningSub E''
      have h2H'' : HasTwoLeEdges H'' :=
        h2H.of_isSubhypergraph (Hypergraph.isSubhypergraph_spanningSub H E'')
      have hH''_edge : E(H'') = E'' := Hypergraph.spanningSub_eq_of_subset hE''_sub
      have hH''_span : H''.spanningSub U_star = H.spanningSub U_star := by
        ext x
        · rfl
        · simp only [H'', Hypergraph.spanningSub_edgeSet]
          exact ⟨fun ⟨hx, _, hxH⟩ ↦ ⟨hx, hxH⟩, fun ⟨hx, hxH⟩ ↦ ⟨hx, hU_star_sub hx, hxH⟩⟩
      have hχ_diff :
          Cardinal.aleph 1 ≤ cardinalChromaticNumber (H''.spanningSub (E(H'') \ U_star)) :=
        zykov_diff_uncountable h2H'' hχ_E'' (hH''_edge ▸ hU_star_sub) (hH''_span ▸ hcol_star)
      have hdiff_sub_sstar : E(H'') \ U_star ⊆ U_sstar := by
        intro e ⟨he_H'', he_not_star⟩
        rw [hH''_edge] at he_H''
        obtain ⟨i, hi_lt, hcard_ge⟩ :=
          claim_2_2_large_layer_intersection hk ht2 hu hM0 hElem hMono hLim hUniv
            he_H''.1 he_H''.2
        change k - 1 ≤ (e ∩ I i).ncard at hcard_ge
        have he_fin : e.Finite := hu.finite_of_mem he_H''.1
        have he_card : e.ncard = k := hu.ncard_eq he_H''.1
        have hcard_le : (e ∩ I i).ncard ≤ k :=
          he_card ▸ Set.ncard_le_ncard Set.inter_subset_left he_fin
        rcases eq_or_lt_of_le hcard_le with hEq_k | hlt_k
        · have he_eq : e ∩ I i = e :=
            Set.eq_of_subset_of_ncard_le Set.inter_subset_left (he_card ▸ hEq_k.ge) he_fin
          exact (he_not_star (Set.mem_iUnion₂.mpr
            ⟨i, hi_lt, he_H'', fun x hx ↦ (he_eq ▸ hx).2⟩)).elim
        · exact Set.mem_iUnion₂.mpr ⟨i, hi_lt, he_H'', by omega⟩
      have hsub_sstar :
          (H''.spanningSub (E(H'') \ U_star)).IsSubhypergraph (H.spanningSub U_sstar) :=
        Hypergraph.isSubhypergraph_iff.mpr ⟨le_rfl, fun _ he ↦
          let ⟨he_d, he_H''⟩ := Hypergraph.mem_spanningSub_edgeSet_iff.mp he
          ⟨hdiff_sub_sstar he_d, (Hypergraph.mem_spanningSub_edgeSet_iff.mp he_H'').2⟩⟩
      have h2_sstar : HasTwoLeEdges (H.spanningSub U_sstar) :=
        h2H.of_isSubhypergraph (Hypergraph.isSubhypergraph_spanningSub H U_sstar)
      have hχ_sstar : Cardinal.aleph 1 ≤ cardinalChromaticNumber (H.spanningSub U_sstar) :=
        hχ_diff.trans (cardinalChromaticNumber_le_of_isSubhypergraph hsub_sstar h2_sstar)
      let HF : Ordinal.{u} → Hypergraph V := fun i ↦
        ⟨I i, (fun e ↦ e ∩ I i) '' E_sstar i, by rintro _ ⟨_, -, rfl⟩ _ hx; exact hx.2⟩
      have hHF_unif : ∀ i, (HF i).IsUniform (k - 1) := by
        rintro i _ ⟨e, he, rfl⟩
        exact ⟨(hu.finite_of_mem he.1.1).subset Set.inter_subset_left, he.2⟩
      have hex_i : ∃ i < θ, Cardinal.aleph 1 ≤ cardinalChromaticNumber (HF i) := by
        by_contra! hall_lt
        have hcol_sstar :
            cardinalChromaticNumber (H.spanningSub U_sstar) ≤ (ℵ₀ : Cardinal.{u}) := by
          refine countable_spanningSub_of_disjoint_layers h2H hI_disj E_sstar fun i hi ↦ ?_
          have h2HF : HasTwoLeEdges (HF i) :=
            hasTwoLeEdges_of_isUniform (hHF_unif i) (by omega)
          obtain ⟨f, hf⟩ := cardinalColorable_aleph0_iff_isProperColoring.mp
            (h2HF.cardinalChromaticNumber_le_iff.mp (Cardinal.lt_aleph_one_iff.mp (hall_lt i hi)))
          exact ⟨f, fun e he ↦ hf (e ∩ I i) ⟨e, he, rfl⟩⟩
        exact not_lt_of_ge hcol_sstar (Cardinal.aleph_one_le_iff.mp hχ_sstar)
      obtain ⟨i, -, hχ_HFi⟩ := hex_i
      exact hfree (exists_copy_of_uncountable_layer_trace (I_i := I i) (E_sstar_i := E_sstar i)
        hk3 hn ht2 hVH hu
        (fun m hm ↦ ih (k - 1) (by omega) (by omega) m hm)
        (fun _ he ↦ ⟨he.1.1, he.1.2, he.2⟩) rfl rfl (hHF_unif i) hχ_HFi)

/-- For every `k ≥ 2` and every finite bipartite simple graph `F`, the `k`-uniform expansion
`graphExpansion F k` ($F^{(k)}$) is `k`-obligatory. -/
theorem isBipartite_graphExpansion_isObligatory {W : Type*} [Finite W]
    (k : ℕ) (hk : 2 ≤ k) {F : SimpleGraph W} (hbip : F.IsBipartite) :
    IsObligatory.{u} k (graphExpansion F k) := by
  obtain ⟨c⟩ := hbip
  let eW : W ≃ Fin (Nat.card W) := Finite.equivFinOfCardEq rfl
  let m : ℕ := max 1 (Nat.card W)
  let embFin : W ↪ Fin m :=
    eW.toEmbedding.trans (Fin.castLEOrderEmb (le_max_right 1 _)).toEmbedding
  let f : W → Fin m ⊕ Fin m := fun w ↦
    if (c w : Fin 2).1 = 0 then Sum.inl (embFin w) else Sum.inr (embFin w)
  have hf_inj : Function.Injective f := by
    intro u v hEq; dsimp only [f] at hEq
    by_cases hu : (c u : Fin 2).1 = 0 <;> by_cases hv : (c v : Fin 2).1 = 0 <;>
      simp only [hu, hv, ↓reduceIte] at hEq
    · exact embFin.injective (Sum.inl.inj hEq)
    · exact (Sum.inl_ne_inr hEq).elim
    · exact (Sum.inr_ne_inl hEq).elim
    · exact embFin.injective (Sum.inr.inj hEq)
  let copy : SimpleGraph.Copy F (completeBipartiteGraph (Fin m) (Fin m)) :=
    { toHom := ⟨f, fun {u v} hadj ↦ by
        have hval_ne : (c u : Fin 2).1 ≠ (c v : Fin 2).1 := fun h ↦ c.valid hadj (Fin.ext h)
        have := (c u).2; have := (c v).2
        dsimp only [f]
        by_cases hu0 : (c u : Fin 2).1 = 0
        · have hv1 : (c v : Fin 2).1 ≠ 0 := fun hv0 ↦ hval_ne (hu0.trans hv0.symm)
          simp [hu0, hv1]
        · have hv0 : (c v : Fin 2).1 = 0 := by omega
          simp [hu0, hv0]⟩
      injective' := hf_inj }
  exact IsObligatory.of_simpleGraph_copy copy k
    (completeBipartiteExpansion_isObligatory k m hk (le_max_left 1 _))

/-- **Even-cycle expansion corollary** (`main.tex:457-458`): for all `k ≥ 2` and every even integer
`ℓ ≥ 4`, the `k`-uniform expanded `ℓ`-cycle `cycleExpansion ℓ k` ($C^{(k)}_\ell$) is
`k`-obligatory. -/
theorem even_cycleExpansion_isObligatory (k ℓ : ℕ) (hk : 2 ≤ k) (hℓ : 4 ≤ ℓ)
    (heven : Even ℓ) : IsObligatory.{u} k (cycleExpansion ℓ k) := by
  refine isBipartite_graphExpansion_isObligatory k hk ?_
  obtain ⟨r, rfl⟩ := heven
  let s : Set (Fin (r + r)) := {u | u.1 % 2 = 0}
  let t : Set (Fin (r + r)) := {u | u.1 % 2 = 1}
  have hstep : ∀ {a b : Fin (r + r)}, (a - b).1 = 1 → a.1 % 2 ≠ b.1 % 2 := by
    intro a b hsub
    simp only [Fin.sub_def] at hsub
    have ha : a.1 < r + r := a.2
    have hb : b.1 < r + r := b.2
    by_cases hle : b.1 ≤ a.1
    · have hmod : (r + r - b.1 + a.1) % (r + r) = a.1 - b.1 := by
        have h1 : r + r - b.1 + a.1 = (r + r) + (a.1 - b.1) := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hmod] at hsub
      omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hsub
      omega
  refine SimpleGraph.IsBipartiteWith.isBipartite (s := s) (t := t) ⟨?_, ?_⟩
  · rw [Set.disjoint_left]
    intro u hus hut
    change u.1 % 2 = 0 at hus; change u.1 % 2 = 1 at hut
    omega
  · intro u v hadj
    rw [SimpleGraph.cycleGraph_adj'] at hadj
    have hpar : u.1 % 2 ≠ v.1 % 2 :=
      hadj.elim (fun h ↦ hstep h) (fun h ↦ (hstep h).symm)
    change (u.1 % 2 = 0 ∧ v.1 % 2 = 1) ∨ (u.1 % 2 = 1 ∧ v.1 % 2 = 0)
    omega

end MainResults

end Papers.arxiv_2403_11223
