module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Friedrich Wagner, Daniel J. Egger, Frauke
   Liers, "Optimized Noise Suppression for Quantum Circuits", arXiv:2401.06423v2,
   https://arxiv.org/abs/2401.06423v2, DOI: https://doi.org/10.1287/ijoc.2024.0551. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2401_06423.Defs

import PaperLib.Analysis.Convex.KreinMilman
import Mathlib.Data.Fintype.Prod
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Compactness.Compact

/-!
# Complete Linear Description of the Bipartite Boolean Quadric Polytope

Formalization of Lemma 2 (`lem:BQPMCXYZ`) from Friedrich Wagner, Daniel J. Egger, and Frauke
Liers, *Optimized Noise Suppression for Quantum Circuits* (`arXiv:2401.06423v2`):

1. **Single-choice validity on the linear relaxation** (`bqpLinearRelaxation_sum_z`,
   `bqpLinearRelaxation_sum_y`): double-counting edges across the bipartition `X ⊕ Y` shows that
   `∑_{e ∈ E} z_e = 1` and `∑_{j ∈ Y} y_j = 1` hold on `bqpLinearRelaxation G`.
2. **Outer relaxation inclusion** (`bqpBinarySet_subset_bqpLinearRelaxation`,
   `convex_bqpLinearRelaxation`, `bqpPolytope_subset_bqpLinearRelaxation`): every binary point in
   `bqpBinarySet G` satisfies the degree-marginal equations, and `bqpLinearRelaxation G` is
   convex, so `bqpPolytope G ⊆ bqpLinearRelaxation G`.
3. **Compactness and extreme-point integrality** (`isCompact_bqpLinearRelaxation`,
   `extremePoints_bqpLinearRelaxation_subset_binary`): `bqpLinearRelaxation G` is a closed
   bounded polytope, and any fractional point admits a nonzero symmetric perturbation
   `p ± ε • a ∈ bqpLinearRelaxation G`, so every extreme point lies in `bqpBinarySet G`.
4. **Polyhedral equality** (`bqpLinearRelaxation_eq_bqpPolytope`): applying the
   Minkowski–Carathéodory theorem (`Convex.convexHull_extremePoints`) yields
   `bqpLinearRelaxation G = bqpPolytope G`.
5. **Counterexample witness** (`errata_raw_bqp_not_subset_linearRelaxation`): explicit 3-vertex
   bipartite graph showing that omitting the single-choice constraints `SatisfiesChoiceX` and
   `SatisfiesChoiceY` from `bqpBinarySetRaw G` violates
   `bqpBinarySetRaw G ⊆ bqpLinearRelaxation G`.

## Source correspondence

- `content_v2.tex` (Section 3.1, Eqs. (6)–(11) and Lemma 2): `bqpLinearRelaxation_sum_z`,
  `bqpLinearRelaxation_sum_y`, `bqpBinarySet_subset_bqpLinearRelaxation`,
  `convex_bqpLinearRelaxation`, `bqpPolytope_subset_bqpLinearRelaxation`,
  `isCompact_bqpLinearRelaxation`, `extremePoints_bqpLinearRelaxation_subset_binary`,
  `bqpLinearRelaxation_eq_bqpPolytope`, and `errata_raw_bqp_not_subset_linearRelaxation`
  (see `README.md` for details on retaining Eqs. (7)–(8) in `bqpBinarySet`).
-/

public section

namespace Papers.arxiv_2401_06423

open scoped BigOperators

section EdgeDoubleCounting

variable {X Y : Type*}

private lemma dite_adj_val {G : SimpleGraph (X ⊕ Y)} [DecidableRel G.Adj]
    {i : X} {j : Y} (hadj : G.Adj (Sum.inl i) (Sum.inr j)) (z : G.edgeSet → ℝ) :
    (if h : G.Adj (Sum.inl i) (Sum.inr j) then z ⟨s(Sum.inl i, Sum.inr j), h⟩ else 0) =
      z ⟨s(Sum.inl i, Sum.inr j), hadj⟩ := by
  split_ifs
  rfl

private lemma edge_eq_iff {G : SimpleGraph (X ⊕ Y)} {i₁ i₂ : X} {j₁ j₂ : Y}
    {h₁ : G.Adj (Sum.inl i₁) (Sum.inr j₁)} {h₂ : G.Adj (Sum.inl i₂) (Sum.inr j₂)} :
    (⟨s(Sum.inl i₁, Sum.inr j₁), h₁⟩ : G.edgeSet) = ⟨s(Sum.inl i₂, Sum.inr j₂), h₂⟩ ↔
      i₁ = i₂ ∧ j₁ = j₂ := by
  rw [Subtype.ext_iff, Sym2.eq_iff]
  simp

private def edgeToBipartitePairs (G : SimpleGraph (X ⊕ Y)) :
    (i : X) × {j : Y // G.Adj (Sum.inl i) (Sum.inr j)} → G.edgeSet :=
  fun ⟨i, j, h⟩ => ⟨s(Sum.inl i, Sum.inr j), h⟩

private lemma edgeToBipartitePairs_injective (G : SimpleGraph (X ⊕ Y)) :
    Function.Injective (edgeToBipartitePairs G) := by
  rintro ⟨i₁, ⟨j₁, h₁⟩⟩ ⟨i₂, ⟨j₂, h₂⟩⟩ heq
  have hs : s(Sum.inl i₁, Sum.inr j₁) = s(Sum.inl i₂, Sum.inr j₂) := congrArg Subtype.val heq
  rw [Sym2.eq_iff] at hs
  rcases hs with ⟨hi, hj⟩ | ⟨hi, _⟩
  · cases hi
    cases hj
    rfl
  · cases hi

private lemma edgeToBipartitePairs_surjective (G : SimpleGraph (X ⊕ Y))
    (hbip : IsBipartiteSplit G) :
    Function.Surjective (edgeToBipartitePairs G) := by
  rw [isBipartiteSplit_iff] at hbip
  rintro ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : G.Adj u v := he
    have hsplit := hbip u v hadj
    cases u with
    | inl i =>
      cases v with
      | inl i' => simp at hsplit
      | inr j => exact ⟨⟨i, ⟨j, hadj⟩⟩, rfl⟩
    | inr j =>
      cases v with
      | inl i =>
        refine ⟨⟨i, ⟨j, hadj.symm⟩⟩, Subtype.ext ?_⟩
        exact Sym2.eq_swap
      | inr j' => simp at hsplit

private noncomputable def edgeSigmaXEquiv (G : SimpleGraph (X ⊕ Y)) (hbip : IsBipartiteSplit G) :
    ((i : X) × {j : Y // G.Adj (Sum.inl i) (Sum.inr j)}) ≃ G.edgeSet :=
  Equiv.ofBijective (edgeToBipartitePairs G)
    ⟨edgeToBipartitePairs_injective G, edgeToBipartitePairs_surjective G hbip⟩

private noncomputable def edgeSigmaYEquiv (G : SimpleGraph (X ⊕ Y)) (hbip : IsBipartiteSplit G) :
    ((j : Y) × {i : X // G.Adj (Sum.inl i) (Sum.inr j)}) ≃ G.edgeSet :=
  (Equiv.ofBijective
    (fun a : (j : Y) × {i : X // G.Adj (Sum.inl i) (Sum.inr j)} =>
      (⟨a.2.1, ⟨a.1, a.2.2⟩⟩ : (i : X) × {j : Y // G.Adj (Sum.inl i) (Sum.inr j)}))
    ⟨fun ⟨j₁, ⟨i₁, h₁⟩⟩ ⟨j₂, ⟨i₂, h₂⟩⟩ h => by
        cases h
        rfl,
      fun ⟨i, ⟨j, h⟩⟩ => ⟨⟨j, ⟨i, h⟩⟩, rfl⟩⟩).trans (edgeSigmaXEquiv G hbip)

private lemma sum_edge_eq_sum_x_neighbors [Fintype X] [Fintype Y]
    (G : SimpleGraph (X ⊕ Y)) [DecidableRel G.Adj] [Fintype G.edgeSet]
    (hbip : IsBipartiteSplit G) (z : G.edgeSet → ℝ) :
    ∑ e : G.edgeSet, z e =
      ∑ i : X, ∑ j ∈ Finset.univ.filter (fun j : Y => G.Adj (Sum.inl i) (Sum.inr j)),
        (if h : G.Adj (Sum.inl i) (Sum.inr j) then z ⟨s(Sum.inl i, Sum.inr j), h⟩ else 0) := by
  rw [← Equiv.sum_comp (edgeSigmaXEquiv G hbip), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  let S := Finset.univ.filter (fun j : Y => G.Adj (Sum.inl i) (Sum.inr j))
  rw [← Finset.sum_coe_sort S
    (fun j => if h : G.Adj (Sum.inl i) (Sum.inr j) then z ⟨s(Sum.inl i, Sum.inr j), h⟩ else 0)]
  refine Fintype.sum_equiv
    (Equiv.subtypeEquivRight fun j => by simp [S]) _ _ fun j => ?_
  dsimp [edgeSigmaXEquiv, edgeToBipartitePairs]
  exact (dite_adj_val j.2 z).symm

private lemma sum_edge_eq_sum_y_neighbors [Fintype X] [Fintype Y]
    (G : SimpleGraph (X ⊕ Y)) [DecidableRel G.Adj] [Fintype G.edgeSet]
    (hbip : IsBipartiteSplit G) (z : G.edgeSet → ℝ) :
    ∑ e : G.edgeSet, z e =
      ∑ j : Y, ∑ i ∈ Finset.univ.filter (fun i : X => G.Adj (Sum.inl i) (Sum.inr j)),
        (if h : G.Adj (Sum.inl i) (Sum.inr j) then z ⟨s(Sum.inl i, Sum.inr j), h⟩ else 0) := by
  rw [← Equiv.sum_comp (edgeSigmaYEquiv G hbip), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  let S := Finset.univ.filter (fun i : X => G.Adj (Sum.inl i) (Sum.inr j))
  rw [← Finset.sum_coe_sort S
    (fun i => if h : G.Adj (Sum.inl i) (Sum.inr j) then z ⟨s(Sum.inl i, Sum.inr j), h⟩ else 0)]
  refine Fintype.sum_equiv
    (Equiv.subtypeEquivRight fun i => by simp [S]) _ _ fun i => ?_
  dsimp [edgeSigmaYEquiv, edgeSigmaXEquiv, edgeToBipartitePairs]
  exact (dite_adj_val i.2 z).symm

/-- For a bipartite graph `G` on `X ⊕ Y`, every point in `bqpLinearRelaxation G` satisfies
`∑_{e ∈ E} z_e = 1`. -/
theorem bqpLinearRelaxation_sum_z [Fintype X] [Fintype Y]
    (G : SimpleGraph (X ⊕ Y)) [DecidableRel G.Adj] [Fintype G.edgeSet]
    (hbip : IsBipartiteSplit G) {p : BQPPoint G} (hp : p ∈ bqpLinearRelaxation G) :
    SatisfiesChoiceZ p := by
  rw [mem_bqpLinearRelaxation_iff] at hp
  rw [satisfiesChoiceZ_iff, sum_edge_eq_sum_x_neighbors G hbip p.2.2]
  simp_rw [hp.2.2.2.2.1]
  have hcx := hp.2.2.2.1
  rwa [satisfiesChoiceX_iff] at hcx

/-- For a bipartite graph `G` on `X ⊕ Y`, every point in `bqpLinearRelaxation G` satisfies
`∑_{j ∈ Y} y_j = 1`. -/
theorem bqpLinearRelaxation_sum_y [Fintype X] [Fintype Y]
    (G : SimpleGraph (X ⊕ Y)) [DecidableRel G.Adj]
    (hbip : IsBipartiteSplit G) {p : BQPPoint G} (hp : p ∈ bqpLinearRelaxation G) :
    SatisfiesChoiceY p := by
  let _ : Fintype G.edgeSet := Fintype.ofEquiv _ (edgeSigmaXEquiv G hbip)
  have hcz : SatisfiesChoiceZ p := bqpLinearRelaxation_sum_z G hbip hp
  rw [satisfiesChoiceZ_iff] at hcz
  rw [mem_bqpLinearRelaxation_iff] at hp
  rw [satisfiesChoiceY_iff]
  simp_rw [← hp.2.2.2.2.2]
  rwa [← sum_edge_eq_sum_y_neighbors G hbip p.2.2]

end EdgeDoubleCounting

section RelaxationInclusion

variable {X Y : Type*}

private lemma eq_zero_of_sum_eq_one_of_eq_one {ι : Type*} [Fintype ι]
    {f : ι → ℝ} (hf_nn : ∀ i, 0 ≤ f i) (hsum : ∑ i, f i = 1)
    {i₀ i : ι} (hi₀ : f i₀ = 1) (hne : i ≠ i₀) :
    f i = 0 := by
  classical
  have herase : ∑ k ∈ Finset.univ.erase i₀, f k = 0 := by
    have hsplit := Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₀)
    linarith
  have hle : f i ≤ ∑ k ∈ Finset.univ.erase i₀, f k :=
    Finset.single_le_sum (fun k _ => hf_nn k) (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩)
  linarith [hf_nn i]

/-- Every feasible binary point in `bqpBinarySet G` lies in the linear relaxation polytope
`bqpLinearRelaxation G` when `G` is bipartite on `X ⊕ Y`. -/
theorem bqpBinarySet_subset_bqpLinearRelaxation [Fintype X] [Fintype Y]
    (G : SimpleGraph (X ⊕ Y)) [DecidableRel G.Adj] [Fintype G.edgeSet]
    (hbip : IsBipartiteSplit G) :
    bqpBinarySet G ⊆ bqpLinearRelaxation G := by
  classical
  intro p hp
  rw [mem_bqpBinarySet_iff, isBinaryBQP_iff, satisfiesQuadZ_iff,
    satisfiesChoiceX_iff, satisfiesChoiceY_iff, satisfiesChoiceZ_iff] at hp
  rcases hp with ⟨⟨hx_bin, hy_bin, hz_bin⟩, hquad, hcx, hcy, hcz⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx_bin hy_bin hz_bin
  rw [mem_bqpLinearRelaxation_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rcases hx_bin i with h | h <;> simp [h]
  · intro j
    rcases hy_bin j with h | h <;> simp [h]
  · intro e
    rcases hz_bin e with h | h <;> simp [h]
  · rw [satisfiesChoiceX_iff]
    exact hcx
  · intro i
    have hsum_i :
        ∑ j ∈ Finset.univ.filter (fun j : Y => G.Adj (Sum.inl i) (Sum.inr j)),
          (if h : G.Adj (Sum.inl i) (Sum.inr j) then
            p.2.2 ⟨s(Sum.inl i, Sum.inr j), h⟩ else 0) =
          p.1 i * ∑ j ∈ Finset.univ.filter (fun j : Y => G.Adj (Sum.inl i) (Sum.inr j)),
            p.2.1 j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hadj : G.Adj (Sum.inl i) (Sum.inr j) := (Finset.mem_filter.mp hj).2
      rw [dite_adj_val hadj, hquad i j hadj]
    rw [hsum_i]
    rcases hx_bin i with hxi | hxi
    · rw [hxi, zero_mul]
    · have hx_nn : ∀ i', 0 ≤ p.1 i' := fun i' => by
        rcases hx_bin i' with h | h <;> simp [h]
      have htot :
          ∑ i' : X, p.1 i' *
            ∑ j ∈ Finset.univ.filter (fun j : Y => G.Adj (Sum.inl i') (Sum.inr j)),
              p.2.1 j = 1 := by
        rw [← hcz, sum_edge_eq_sum_x_neighbors G hbip p.2.2]
        refine Finset.sum_congr rfl fun i' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hadj : G.Adj (Sum.inl i') (Sum.inr j) := (Finset.mem_filter.mp hj).2
        rw [dite_adj_val hadj, hquad i' j hadj]
      have hsingle :
          ∑ i' : X, p.1 i' *
            ∑ j ∈ Finset.univ.filter (fun j : Y => G.Adj (Sum.inl i') (Sum.inr j)), p.2.1 j =
          p.1 i * ∑ j ∈ Finset.univ.filter (fun j : Y => G.Adj (Sum.inl i) (Sum.inr j)),
            p.2.1 j := by
        refine Finset.sum_eq_single i (fun i' _ hne => ?_) (fun h => absurd (Finset.mem_univ i) h)
        rw [eq_zero_of_sum_eq_one_of_eq_one hx_nn hcx hxi hne, zero_mul]
      rw [← hsingle, htot, hxi]
  · intro j
    have hsum_j :
        ∑ i ∈ Finset.univ.filter (fun i : X => G.Adj (Sum.inl i) (Sum.inr j)),
          (if h : G.Adj (Sum.inl i) (Sum.inr j) then
            p.2.2 ⟨s(Sum.inl i, Sum.inr j), h⟩ else 0) =
          (∑ i ∈ Finset.univ.filter (fun i : X => G.Adj (Sum.inl i) (Sum.inr j)), p.1 i) *
            p.2.1 j := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hadj : G.Adj (Sum.inl i) (Sum.inr j) := (Finset.mem_filter.mp hi).2
      rw [dite_adj_val hadj, hquad i j hadj]
    rw [hsum_j]
    rcases hy_bin j with hyj | hyj
    · rw [hyj, mul_zero]
    · have hy_nn : ∀ j', 0 ≤ p.2.1 j' := fun j' => by
        rcases hy_bin j' with h | h <;> simp [h]
      have htot :
          ∑ j' : Y,
            (∑ i ∈ Finset.univ.filter (fun i : X => G.Adj (Sum.inl i) (Sum.inr j')), p.1 i) *
              p.2.1 j' = 1 := by
        rw [← hcz, sum_edge_eq_sum_y_neighbors G hbip p.2.2]
        refine Finset.sum_congr rfl fun j' _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hadj : G.Adj (Sum.inl i) (Sum.inr j') := (Finset.mem_filter.mp hi).2
        rw [dite_adj_val hadj, hquad i j' hadj]
      have hsingle :
          ∑ j' : Y,
            (∑ i ∈ Finset.univ.filter (fun i : X => G.Adj (Sum.inl i) (Sum.inr j')), p.1 i) *
              p.2.1 j' =
          (∑ i ∈ Finset.univ.filter (fun i : X => G.Adj (Sum.inl i) (Sum.inr j)), p.1 i) *
            p.2.1 j := by
        refine Finset.sum_eq_single j (fun j' _ hne => ?_) (fun h => absurd (Finset.mem_univ j) h)
        rw [eq_zero_of_sum_eq_one_of_eq_one hy_nn hcy hyj hne, mul_zero]
      rw [← hsingle, htot, hyj]

/-- The linear relaxation set `bqpLinearRelaxation G` is convex. -/
theorem convex_bqpLinearRelaxation [Fintype X] [Fintype Y]
    (G : SimpleGraph (X ⊕ Y)) [DecidableRel G.Adj] :
    Convex ℝ (bqpLinearRelaxation G) := by
  intro p hp q hq a b ha hb hab
  rw [mem_bqpLinearRelaxation_iff] at hp hq ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    simp only [Prod.smul_fst, Prod.fst_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Set.mem_Icc]
    exact ⟨add_nonneg (mul_nonneg ha (hp.1 i).1) (mul_nonneg hb (hq.1 i).1),
      by nlinarith [(hp.1 i).2, (hq.1 i).2]⟩
  · intro j
    simp only [Prod.smul_snd, Prod.smul_fst, Prod.snd_add, Prod.fst_add, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Set.mem_Icc]
    exact ⟨add_nonneg (mul_nonneg ha (hp.2.1 j).1) (mul_nonneg hb (hq.2.1 j).1),
      by nlinarith [(hp.2.1 j).2, (hq.2.1 j).2]⟩
  · intro e
    simp only [Prod.smul_snd, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Set.mem_Icc]
    exact ⟨add_nonneg (mul_nonneg ha (hp.2.2.1 e).1) (mul_nonneg hb (hq.2.2.1 e).1),
      by nlinarith [(hp.2.2.1 e).2, (hq.2.2.1 e).2]⟩
  · rw [satisfiesChoiceX_iff]
    have hpx := hp.2.2.2.1
    have hqx := hq.2.2.2.1
    rw [satisfiesChoiceX_iff] at hpx hqx
    simp only [Prod.smul_fst, Prod.fst_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, hpx, hqx, mul_one, hab]
  · intro i
    have hpi := hp.2.2.2.2.1 i
    have hqi := hq.2.2.2.2.1 i
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    have hrewrite :
        ∑ j ∈ Finset.univ.filter (fun j : Y => G.Adj (Sum.inl i) (Sum.inr j)),
          (if h : G.Adj (Sum.inl i) (Sum.inr j) then
            a * p.2.2 ⟨s(Sum.inl i, Sum.inr j), h⟩ + b * q.2.2 ⟨s(Sum.inl i, Sum.inr j), h⟩
          else 0) =
        a * ∑ j ∈ Finset.univ.filter (fun j : Y => G.Adj (Sum.inl i) (Sum.inr j)),
              (if h : G.Adj (Sum.inl i) (Sum.inr j) then
                p.2.2 ⟨s(Sum.inl i, Sum.inr j), h⟩ else 0) +
        b * ∑ j ∈ Finset.univ.filter (fun j : Y => G.Adj (Sum.inl i) (Sum.inr j)),
              (if h : G.Adj (Sum.inl i) (Sum.inr j) then
                q.2.2 ⟨s(Sum.inl i, Sum.inr j), h⟩ else 0) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    rw [hrewrite, hpi, hqi]
  · intro j
    have hpj := hp.2.2.2.2.2 j
    have hqj := hq.2.2.2.2.2 j
    simp only [Prod.smul_snd, Prod.smul_fst, Prod.snd_add, Prod.fst_add, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    have hrewrite :
        ∑ i ∈ Finset.univ.filter (fun i : X => G.Adj (Sum.inl i) (Sum.inr j)),
          (if h : G.Adj (Sum.inl i) (Sum.inr j) then
            a * p.2.2 ⟨s(Sum.inl i, Sum.inr j), h⟩ + b * q.2.2 ⟨s(Sum.inl i, Sum.inr j), h⟩
          else 0) =
        a * ∑ i ∈ Finset.univ.filter (fun i : X => G.Adj (Sum.inl i) (Sum.inr j)),
              (if h : G.Adj (Sum.inl i) (Sum.inr j) then
                p.2.2 ⟨s(Sum.inl i, Sum.inr j), h⟩ else 0) +
        b * ∑ i ∈ Finset.univ.filter (fun i : X => G.Adj (Sum.inl i) (Sum.inr j)),
              (if h : G.Adj (Sum.inl i) (Sum.inr j) then
                q.2.2 ⟨s(Sum.inl i, Sum.inr j), h⟩ else 0) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    rw [hrewrite, hpj, hqj]

/-- For a bipartite graph `G` on `X ⊕ Y`, the Boolean quadric polytope `bqpPolytope G` is
contained in the linear relaxation `bqpLinearRelaxation G`. -/
theorem bqpPolytope_subset_bqpLinearRelaxation [Fintype X] [Fintype Y]
    (G : SimpleGraph (X ⊕ Y)) [DecidableRel G.Adj] [Fintype G.edgeSet]
    (hbip : IsBipartiteSplit G) :
    bqpPolytope G ⊆ bqpLinearRelaxation G := by
  rw [bqpPolytope_def]
  exact convexHull_min (bqpBinarySet_subset_bqpLinearRelaxation G hbip)
    (convex_bqpLinearRelaxation G)

end RelaxationInclusion

section ExtremePointsAndEquality

variable {X Y : Type*}

/-- For finite `X` and `Y`, the linear relaxation polytope `bqpLinearRelaxation G` is compact. -/
theorem isCompact_bqpLinearRelaxation [Fintype X] [Fintype Y]
    (G : SimpleGraph (X ⊕ Y)) [DecidableRel G.Adj] :
    IsCompact (bqpLinearRelaxation G) := by
  classical
  let box : Set (BQPPoint G) :=
    (Set.univ.pi fun _ : X => Set.Icc (0 : ℝ) 1) ×ˢ
      ((Set.univ.pi fun _ : Y => Set.Icc (0 : ℝ) 1) ×ˢ
        (Set.univ.pi fun _ : G.edgeSet => Set.Icc (0 : ℝ) 1))
  have hbox : IsCompact box :=
    (isCompact_univ_pi fun _ => isCompact_Icc).prod
      ((isCompact_univ_pi fun _ => isCompact_Icc).prod
        (isCompact_univ_pi fun _ => isCompact_Icc))
  have hclosed : IsClosed
      ({p : BQPPoint G | ∑ i : X, p.1 i = 1} ∩
        (⋂ i : X, {p : BQPPoint G |
          ∑ j ∈ Finset.univ.filter (fun j : Y => G.Adj (Sum.inl i) (Sum.inr j)),
            (if h : G.Adj (Sum.inl i) (Sum.inr j) then
              p.2.2 ⟨s(Sum.inl i, Sum.inr j), h⟩ else 0) = p.1 i}) ∩
        (⋂ j : Y, {p : BQPPoint G |
          ∑ i ∈ Finset.univ.filter (fun i : X => G.Adj (Sum.inl i) (Sum.inr j)),
            (if h : G.Adj (Sum.inl i) (Sum.inr j) then
              p.2.2 ⟨s(Sum.inl i, Sum.inr j), h⟩ else 0) = p.2.1 j})) := by
    refine ((isClosed_eq ?_ continuous_const).inter
      (isClosed_iInter fun i => isClosed_eq ?_ ?_)).inter
      (isClosed_iInter fun j => isClosed_eq ?_ ?_)
    · fun_prop
    · refine Finset.induction_on
        (Finset.univ.filter (fun j : Y => G.Adj (Sum.inl i) (Sum.inr j)))
        (by simp only [Finset.sum_empty]; exact continuous_const) fun j s hjs ih => ?_
      simp only [Finset.sum_insert hjs]
      by_cases h : G.Adj (Sum.inl i) (Sum.inr j) <;> simp only [h, ↓reduceDIte] <;> fun_prop
    · fun_prop
    · refine Finset.induction_on
        (Finset.univ.filter (fun i : X => G.Adj (Sum.inl i) (Sum.inr j)))
        (by simp only [Finset.sum_empty]; exact continuous_const) fun i s his ih => ?_
      simp only [Finset.sum_insert his]
      by_cases h : G.Adj (Sum.inl i) (Sum.inr j) <;> simp only [h, ↓reduceDIte] <;> fun_prop
    · fun_prop
  have heq : bqpLinearRelaxation G = box ∩
      ({p : BQPPoint G | ∑ i : X, p.1 i = 1} ∩
        (⋂ i : X, {p : BQPPoint G |
          ∑ j ∈ Finset.univ.filter (fun j : Y => G.Adj (Sum.inl i) (Sum.inr j)),
            (if h : G.Adj (Sum.inl i) (Sum.inr j) then
              p.2.2 ⟨s(Sum.inl i, Sum.inr j), h⟩ else 0) = p.1 i}) ∩
        (⋂ j : Y, {p : BQPPoint G |
          ∑ i ∈ Finset.univ.filter (fun i : X => G.Adj (Sum.inl i) (Sum.inr j)),
            (if h : G.Adj (Sum.inl i) (Sum.inr j) then
              p.2.2 ⟨s(Sum.inl i, Sum.inr j), h⟩ else 0) = p.2.1 j})) := by
    ext p
    simp only [box, mem_bqpLinearRelaxation_iff, satisfiesChoiceX_iff, Set.mem_inter_iff,
      Set.mem_prod, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_iInter, Set.mem_ofPred_eq]
    tauto
  rw [heq]
  exact hbox.inter_right hclosed

private lemma edge_le_x_and_y [Fintype X] [Fintype Y]
    (G : SimpleGraph (X ⊕ Y)) [DecidableRel G.Adj] {p : BQPPoint G}
    (hp : p ∈ bqpLinearRelaxation G) {i : X} {j : Y} (hadj : G.Adj (Sum.inl i) (Sum.inr j)) :
    p.2.2 ⟨s(Sum.inl i, Sum.inr j), hadj⟩ ≤ p.1 i ∧
      p.2.2 ⟨s(Sum.inl i, Sum.inr j), hadj⟩ ≤ p.2.1 j := by
  rw [mem_bqpLinearRelaxation_iff] at hp
  refine ⟨?_, ?_⟩
  · have hmem : j ∈ Finset.univ.filter (fun j' : Y => G.Adj (Sum.inl i) (Sum.inr j')) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hadj⟩
    have hle := Finset.single_le_sum
      (f := fun j' : Y =>
        if h : G.Adj (Sum.inl i) (Sum.inr j') then p.2.2 ⟨s(Sum.inl i, Sum.inr j'), h⟩ else 0)
      (fun j' _ => by split_ifs with h <;> [exact (hp.2.2.1 _).1; exact le_rfl]) hmem
    rw [dite_adj_val hadj, hp.2.2.2.2.1 i] at hle
    exact hle
  · have hmem : i ∈ Finset.univ.filter (fun i' : X => G.Adj (Sum.inl i') (Sum.inr j)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hadj⟩
    have hle := Finset.single_le_sum
      (f := fun i' : X =>
        if h : G.Adj (Sum.inl i') (Sum.inr j) then p.2.2 ⟨s(Sum.inl i', Sum.inr j), h⟩ else 0)
      (fun i' _ => by split_ifs with h <;> [exact (hp.2.2.1 _).1; exact le_rfl]) hmem
    rw [dite_adj_val hadj, hp.2.2.2.2.2 j] at hle
    exact hle

private lemma isBinaryBQP_of_xy_binary [Fintype X] [Fintype Y]
    (G : SimpleGraph (X ⊕ Y)) [DecidableRel G.Adj] (hbip : IsBipartiteSplit G)
    {p : BQPPoint G} (hp : p ∈ bqpLinearRelaxation G)
    (hx : ∀ i, p.1 i ∈ ({0, 1} : Set ℝ)) (hy : ∀ j, p.2.1 j ∈ ({0, 1} : Set ℝ)) :
    IsBinaryBQP p := by
  have hcy : SatisfiesChoiceY p := bqpLinearRelaxation_sum_y G hbip hp
  rw [satisfiesChoiceY_iff] at hcy
  have hp_mem := hp
  rw [mem_bqpLinearRelaxation_iff] at hp
  have hx' := hx
  have hy' := hy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx' hy'
  rw [isBinaryBQP_iff]
  refine ⟨hx, hy, fun e => ?_⟩
  obtain ⟨⟨i, ⟨j, hadj⟩⟩, rfl⟩ := edgeToBipartitePairs_surjective G hbip e
  dsimp [edgeToBipartitePairs]
  have hz_nn : 0 ≤ p.2.2 ⟨s(Sum.inl i, Sum.inr j), hadj⟩ := (hp.2.2.1 _).1
  obtain ⟨hz_le_x, hz_le_y⟩ := edge_le_x_and_y G hp_mem hadj
  rcases hx' i with hxi | hxi
  · left
    linarith
  · rcases hy' j with hyj | hyj
    · left
      linarith
    · right
      have hy_nn : ∀ j', 0 ≤ p.2.1 j' := fun j' => (hp.2.1 j').1
      have hsingle :
          ∑ j' ∈ Finset.univ.filter (fun j' : Y => G.Adj (Sum.inl i) (Sum.inr j')),
            (if h : G.Adj (Sum.inl i) (Sum.inr j') then
              p.2.2 ⟨s(Sum.inl i, Sum.inr j'), h⟩ else 0) =
          p.2.2 ⟨s(Sum.inl i, Sum.inr j), hadj⟩ := by
        rw [Finset.sum_eq_single
          (s := Finset.univ.filter (fun j' : Y => G.Adj (Sum.inl i) (Sum.inr j'))) j]
        · exact dite_adj_val hadj p.2.2
        · intro j' hj' hne
          have hadj' : G.Adj (Sum.inl i) (Sum.inr j') := (Finset.mem_filter.mp hj').2
          rw [dite_adj_val hadj']
          have hyj'0 : p.2.1 j' = 0 := eq_zero_of_sum_eq_one_of_eq_one hy_nn hcy hyj hne
          linarith [(hp.2.2.1 ⟨s(Sum.inl i, Sum.inr j'), hadj'⟩).1,
            (edge_le_x_and_y G hp_mem hadj').2]
        · intro hnotmem
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hadj⟩) hnotmem
      have hsum_i := hp.2.2.2.2.1 i
      rw [hsingle] at hsum_i
      exact hsum_i.trans hxi

private lemma mem_bqpBinarySet_of_isBinaryBQP [Fintype X] [Fintype Y]
    (G : SimpleGraph (X ⊕ Y)) [DecidableRel G.Adj] [Fintype G.edgeSet]
    (hbip : IsBipartiteSplit G) {p : BQPPoint G} (hp : p ∈ bqpLinearRelaxation G)
    (hbin : IsBinaryBQP p) :
    p ∈ bqpBinarySet G := by
  have hcy : SatisfiesChoiceY p := bqpLinearRelaxation_sum_y G hbip hp
  have hcz : SatisfiesChoiceZ p := bqpLinearRelaxation_sum_z G hbip hp
  have hp_mem := hp
  have hbin_mem := hbin
  rw [mem_bqpLinearRelaxation_iff] at hp
  rw [isBinaryBQP_iff] at hbin
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hbin
  rw [mem_bqpBinarySet_iff]
  refine ⟨hbin_mem, ?_, hp.2.2.2.1, hcy, hcz⟩
  rw [satisfiesQuadZ_iff]
  intro i j hadj
  obtain ⟨hz_le_x, hz_le_y⟩ := edge_le_x_and_y G hp_mem hadj
  have hz_nn : 0 ≤ p.2.2 ⟨s(Sum.inl i, Sum.inr j), hadj⟩ := (hp.2.2.1 _).1
  rcases hbin.1 i with hxi | hxi
  · have hz0 : p.2.2 ⟨s(Sum.inl i, Sum.inr j), hadj⟩ = 0 := by linarith
    rw [hxi, hz0, zero_mul]
  · rcases hbin.2.1 j with hyj | hyj
    · have hz0 : p.2.2 ⟨s(Sum.inl i, Sum.inr j), hadj⟩ = 0 := by linarith
      rw [hyj, hz0, mul_zero]
    · rw [satisfiesChoiceY_iff] at hcy
      have hy_nn : ∀ j', 0 ≤ p.2.1 j' := fun j' => (hp.2.1 j').1
      have hsingle :
          ∑ j' ∈ Finset.univ.filter (fun j' : Y => G.Adj (Sum.inl i) (Sum.inr j')),
            (if h : G.Adj (Sum.inl i) (Sum.inr j') then
              p.2.2 ⟨s(Sum.inl i, Sum.inr j'), h⟩ else 0) =
          p.2.2 ⟨s(Sum.inl i, Sum.inr j), hadj⟩ := by
        rw [Finset.sum_eq_single
          (s := Finset.univ.filter (fun j' : Y => G.Adj (Sum.inl i) (Sum.inr j'))) j]
        · exact dite_adj_val hadj p.2.2
        · intro j' hj' hne
          have hadj' : G.Adj (Sum.inl i) (Sum.inr j') := (Finset.mem_filter.mp hj').2
          rw [dite_adj_val hadj']
          have hyj'0 : p.2.1 j' = 0 := eq_zero_of_sum_eq_one_of_eq_one hy_nn hcy hyj hne
          linarith [(hp.2.2.1 ⟨s(Sum.inl i, Sum.inr j'), hadj'⟩).1,
            (edge_le_x_and_y G hp_mem hadj').2]
        · intro hnotmem
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hadj⟩) hnotmem
      have hsum_i := hp.2.2.2.2.1 i
      rw [hsingle] at hsum_i
      have hz1 : p.2.2 ⟨s(Sum.inl i, Sum.inr j), hadj⟩ = 1 := hsum_i.trans hxi
      rw [hxi, hyj, hz1, mul_one]

private lemma not_mem_extremePoints_of_symm_perturb {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} {p a : E} {ε : ℝ} (hp_ext : p ∈ S.extremePoints ℝ) (ha : a ≠ 0) (hε : 0 < ε)
    (hplus : p + ε • a ∈ S) (hminus : p - ε • a ∈ S) :
    False := by
  have hseg : p ∈ openSegment ℝ (p + ε • a) (p - ε • a) := by
    refine ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num, by norm_num, ?_⟩
    module
  have heq : p + ε • a = p := hp_ext.2 hplus hminus hseg
  have hsmul : ε • a = 0 := by
    have := congrArg (fun x => x - p) heq
    simpa using this
  rcases smul_eq_zero.mp hsmul with hε0 | ha0
  · linarith
  · exact ha ha0

private lemma exists_other_Ioo_of_sum_eq_one {ι : Type*} [Fintype ι]
    {f : ι → ℝ} (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1) (hsum : ∑ i, f i = 1)
    {i₀ : ι} (hi₀ : f i₀ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ k ≠ i₀, f k ∈ Set.Ioo (0 : ℝ) 1 := by
  classical
  have herase : ∑ k ∈ Finset.univ.erase i₀, f k = 1 - f i₀ := by
    have hsplit := Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₀)
    linarith
  have hex : ∃ k ∈ Finset.univ.erase i₀, 0 < f k := by
    by_contra hall
    push Not at hall
    have hle0 : ∑ k ∈ Finset.univ.erase i₀, f k ≤ 0 := Finset.sum_nonpos hall
    linarith [hi₀.2]
  obtain ⟨k, hk_mem, hk_pos⟩ := hex
  have hk_ne : k ≠ i₀ := (Finset.mem_erase.mp hk_mem).1
  have hk_le : f k ≤ ∑ k' ∈ Finset.univ.erase i₀, f k' :=
    Finset.single_le_sum (fun k' _ => (hf k').1) hk_mem
  exact ⟨k, hk_ne, hk_pos, by linarith [hi₀.1]⟩

private lemma exists_adj_edge_Ioo_of_x_Ioo [Fintype X] [Fintype Y]
    (G : SimpleGraph (X ⊕ Y)) [DecidableRel G.Adj] {p : BQPPoint G}
    (hp : p ∈ bqpLinearRelaxation G) {i : X} (hxi : p.1 i ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (j : Y) (hadj : G.Adj (Sum.inl i) (Sum.inr j)),
      p.2.2 ⟨s(Sum.inl i, Sum.inr j), hadj⟩ ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [mem_bqpLinearRelaxation_iff] at hp
  let S := Finset.univ.filter (fun j : Y => G.Adj (Sum.inl i) (Sum.inr j))
  let g : Y → ℝ := fun j =>
    if h : G.Adj (Sum.inl i) (Sum.inr j) then p.2.2 ⟨s(Sum.inl i, Sum.inr j), h⟩ else 0
  have hsum : ∑ j ∈ S, g j = p.1 i := hp.2.2.2.2.1 i
  have hex : ∃ j ∈ S, 0 < g j := by
    by_contra hall
    push Not at hall
    have hle0 : ∑ j ∈ S, g j ≤ 0 := Finset.sum_nonpos hall
    linarith [hxi.1]
  obtain ⟨j, hj_mem, hj_pos⟩ := hex
  have hadj : G.Adj (Sum.inl i) (Sum.inr j) := (Finset.mem_filter.mp hj_mem).2
  have hgj : g j = p.2.2 ⟨s(Sum.inl i, Sum.inr j), hadj⟩ := dite_adj_val hadj p.2.2
  rw [hgj] at hj_pos
  have hle : p.2.2 ⟨s(Sum.inl i, Sum.inr j), hadj⟩ ≤ p.1 i := by
    have hle' := Finset.single_le_sum
      (f := g) (fun j' _ => by dsimp [g]; split_ifs with h <;> [exact (hp.2.2.1 _).1; exact le_rfl])
      hj_mem
    rwa [hgj, hsum] at hle'
  exact ⟨j, hadj, hj_pos, lt_of_le_of_lt hle hxi.2⟩

private lemma not_mem_extremePoints_of_fractional_x [Fintype X] [Fintype Y]
    (G : SimpleGraph (X ⊕ Y)) [DecidableRel G.Adj] (hbip : IsBipartiteSplit G)
    {p : BQPPoint G} (hp_ext : p ∈ (bqpLinearRelaxation G).extremePoints ℝ)
    {i : X} (hxi : p.1 i ∈ Set.Ioo (0 : ℝ) 1) :
    False := by
  classical
  have hp : p ∈ bqpLinearRelaxation G := hp_ext.1
  have hcy : SatisfiesChoiceY p := bqpLinearRelaxation_sum_y G hbip hp
  rw [satisfiesChoiceY_iff] at hcy
  have hp_raw := hp
  rw [mem_bqpLinearRelaxation_iff] at hp_raw
  have hcx : ∑ i' : X, p.1 i' = 1 := by
    have := hp_raw.2.2.2.1
    rwa [satisfiesChoiceX_iff] at this
  obtain ⟨k, hki, hxk⟩ := exists_other_Ioo_of_sum_eq_one hp_raw.1 hcx hxi
  obtain ⟨j, hadj_ij, hzij⟩ := exists_adj_edge_Ioo_of_x_Ioo G hp hxi
  obtain ⟨l, hadj_kl, hzkl⟩ := exists_adj_edge_Ioo_of_x_Ioo G hp hxk
  have hyj_pos : 0 < p.2.1 j := lt_of_lt_of_le hzij.1 (edge_le_x_and_y G hp hadj_ij).2
  have hyl_pos : 0 < p.2.1 l := lt_of_lt_of_le hzkl.1 (edge_le_x_and_y G hp hadj_kl).2
  by_cases hjl : j = l
  · subst hjl
    let e₁ : G.edgeSet := ⟨s(Sum.inl i, Sum.inr j), hadj_ij⟩
    let e₂ : G.edgeSet := ⟨s(Sum.inl k, Sum.inr j), hadj_kl⟩
    have he₁₂ : e₁ ≠ e₂ := fun heq => hki ((edge_eq_iff.mp heq).1.symm)
    let a : BQPPoint G :=
      (fun i' => if i' = i then 1 else if i' = k then -1 else 0,
       fun _ => 0,
       fun e => if e = e₁ then 1 else if e = e₂ then -1 else 0)
    have ha_ne : a ≠ 0 := by
      intro ha0
      have : a.1 i = (0 : BQPPoint G).1 i := congrFun (congrArg Prod.fst ha0) i
      simp [a] at this
    let ε : ℝ :=
      min (min (min (p.1 i) (1 - p.1 i)) (min (p.1 k) (1 - p.1 k)))
        (min (min (p.2.2 e₁) (1 - p.2.2 e₁)) (min (p.2.2 e₂) (1 - p.2.2 e₂))) / 2
    have hε_pos : 0 < ε := by
      dsimp [ε]
      have := sub_pos.mpr hxi.2; have := sub_pos.mpr hxk.2
      have := sub_pos.mpr hzij.2; have := sub_pos.mpr hzkl.2
      have := hxi.1; have := hxk.1; have := hzij.1; have := hzkl.1
      positivity
    have h2ε :
        2 * ε ≤ min (min (min (p.1 i) (1 - p.1 i)) (min (p.1 k) (1 - p.1 k)))
          (min (min (p.2.2 e₁) (1 - p.2.2 e₁)) (min (p.2.2 e₂) (1 - p.2.2 e₂))) := by
      dsimp [ε]; linarith
    simp only [le_min_iff] at h2ε
    rcases h2ε with ⟨⟨⟨hε_xi, hε_xi1⟩, ⟨hε_xk, hε_xk1⟩⟩, ⟨⟨hε_e1, hε_e11⟩, ⟨hε_e2, hε_e21⟩⟩⟩
    have ha_sum_x : ∑ i' : X, a.1 i' = 0 := by
      have hsplit : ∀ i' : X,
          a.1 i' = (if i' = i then 1 else 0) + (if i' = k then -1 else 0) := by
        intro i'
        dsimp [a]
        split_ifs with h1 h2
        · exact absurd (h2.symm.trans h1) hki
        · ring
        · ring
        · ring
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp
    have ha_eqx : ∀ i' : X,
        ∑ j' ∈ Finset.univ.filter (fun j' : Y => G.Adj (Sum.inl i') (Sum.inr j')),
          (if h : G.Adj (Sum.inl i') (Sum.inr j') then
            a.2.2 ⟨s(Sum.inl i', Sum.inr j'), h⟩ else 0) = a.1 i' := by
      intro i'
      have hterm : ∀ j' : Y,
          (if h : G.Adj (Sum.inl i') (Sum.inr j') then
            a.2.2 ⟨s(Sum.inl i', Sum.inr j'), h⟩ else 0) =
          if j' = j then a.1 i' else 0 := by
        intro j'
        by_cases hj' : j' = j
        · by_cases h1 : i' = i
          · by_cases h2 : i' = k
            · exact absurd (h1.symm.trans h2) hki.symm
            · simp [a, e₁, hj', h1, hadj_ij]
          · by_cases h2 : i' = k
            · dsimp [a, e₁, e₂]
              simp only [hj', h2, ↓reduceIte]
              split_ifs with heq
              · exact absurd (congrArg Subtype.val heq) (by simp [hki])
              · rfl
            · dsimp [a, e₁, e₂]
              simp only [hj', h1, h2, ↓reduceIte]
              split_ifs with hadj heq1 heq2
              · exact absurd (congrArg Subtype.val heq1) (by simp [h1])
              · exact absurd (congrArg Subtype.val heq2) (by simp [h2])
              · rfl
              · rfl
        · dsimp [a, e₁, e₂]
          simp only [edge_eq_iff, hj', and_false, ↓reduceIte]
          split_ifs <;> rfl
      simp_rw [hterm]
      rw [Finset.sum_ite_eq']
      by_cases hi'i : i' = i
      · simp [hi'i, hadj_ij]
      · by_cases hi'k : i' = k
        · simp [hi'k, hadj_kl]
        · dsimp [a]
          simp [hi'i, hi'k]
    have ha_eqy : ∀ j' : Y,
        ∑ i' ∈ Finset.univ.filter (fun i' : X => G.Adj (Sum.inl i') (Sum.inr j')),
          (if h : G.Adj (Sum.inl i') (Sum.inr j') then
            a.2.2 ⟨s(Sum.inl i', Sum.inr j'), h⟩ else 0) = a.2.1 j' := by
      intro j'
      dsimp [a]
      by_cases hj' : j' = j
      · have hterm : ∀ i' : X,
            (if h : G.Adj (Sum.inl i') (Sum.inr j') then
              (if (⟨s(Sum.inl i', Sum.inr j'), h⟩ : G.edgeSet) = e₁ then (1 : ℝ)
               else if ⟨s(Sum.inl i', Sum.inr j'), h⟩ = e₂ then -1 else 0)
            else 0) =
            (if i' = i then 1 else 0) + (if i' = k then -1 else 0) := by
          intro i'
          dsimp [e₁, e₂]
          simp only [edge_eq_iff]
          by_cases h1 : i' = i
          · simp [h1, hj', hki.symm, hadj_ij]
          · by_cases h2 : i' = k
            · simp [h2, hj', hki, hadj_kl]
            · simp [h1, h2]
        simp_rw [hterm]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
        simp [hj', hadj_ij, hadj_kl]
      · refine Finset.sum_eq_zero fun i' _ => ?_
        dsimp [e₁, e₂]
        simp only [edge_eq_iff, hj', and_false, ↓reduceIte]
        split_ifs <;> rfl
    have hperturb : ∀ s : ℝ, |s| = ε → p + s • a ∈ bqpLinearRelaxation G := by
      intro s hs_abs
      have hs_le : s ≤ ε := le_trans (le_abs_self s) (le_of_eq hs_abs)
      have hns_le : -s ≤ ε := le_trans (neg_le_abs s) (le_of_eq hs_abs)
      rw [mem_bqpLinearRelaxation_iff]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i'
        simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Set.mem_Icc]
        by_cases hi'i : i' = i
        · have hv : p.1 i' + s * a.1 i' = p.1 i + s := by simp [a, hi'i]
          rw [hv]; constructor <;> linarith
        · by_cases hi'k : i' = k
          · have hv : p.1 i' + s * a.1 i' = p.1 k - s := by simp [a, hi'k, hki]; ring
            rw [hv]; constructor <;> linarith
          · have hv : p.1 i' + s * a.1 i' = p.1 i' := by simp [a, hi'i, hi'k]
            rw [hv]; exact hp_raw.1 i'
      · intro j'
        simpa [a] using hp_raw.2.1 j'
      · intro e
        simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Set.mem_Icc]
        by_cases hee₁ : e = e₁
        · have hv : p.2.2 e + s * a.2.2 e = p.2.2 e₁ + s := by simp [a, hee₁]
          rw [hv]; constructor <;> linarith
        · by_cases hee₂ : e = e₂
          · have hv : p.2.2 e + s * a.2.2 e = p.2.2 e₂ - s := by simp [a, hee₂, he₁₂.symm]; ring
            rw [hv]; constructor <;> linarith
          · have hv : p.2.2 e + s * a.2.2 e = p.2.2 e := by simp [a, hee₁, hee₂]
            rw [hv]; exact hp_raw.2.2.1 e
      · rw [satisfiesChoiceX_iff]
        simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_add_distrib, ← Finset.mul_sum, hcx, ha_sum_x, mul_zero, add_zero]
      · intro i'
        simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]
        have hdist :
            ∑ j' ∈ Finset.univ.filter (fun j' : Y => G.Adj (Sum.inl i') (Sum.inr j')),
              (if h : G.Adj (Sum.inl i') (Sum.inr j') then
                p.2.2 ⟨s(Sum.inl i', Sum.inr j'), h⟩ +
                  s * a.2.2 ⟨s(Sum.inl i', Sum.inr j'), h⟩ else 0) =
            (∑ j' ∈ Finset.univ.filter (fun j' : Y => G.Adj (Sum.inl i') (Sum.inr j')),
              (if h : G.Adj (Sum.inl i') (Sum.inr j') then
                p.2.2 ⟨s(Sum.inl i', Sum.inr j'), h⟩ else 0)) +
            s * ∑ j' ∈ Finset.univ.filter (fun j' : Y => G.Adj (Sum.inl i') (Sum.inr j')),
              (if h : G.Adj (Sum.inl i') (Sum.inr j') then
                a.2.2 ⟨s(Sum.inl i', Sum.inr j'), h⟩ else 0) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j' _ => ?_
          split_ifs <;> ring
        rw [hdist, hp_raw.2.2.2.2.1 i', ha_eqx i']
      · intro j'
        simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]
        have hdist :
            ∑ i' ∈ Finset.univ.filter (fun i' : X => G.Adj (Sum.inl i') (Sum.inr j')),
              (if h : G.Adj (Sum.inl i') (Sum.inr j') then
                p.2.2 ⟨s(Sum.inl i', Sum.inr j'), h⟩ +
                  s * a.2.2 ⟨s(Sum.inl i', Sum.inr j'), h⟩ else 0) =
            (∑ i' ∈ Finset.univ.filter (fun i' : X => G.Adj (Sum.inl i') (Sum.inr j')),
              (if h : G.Adj (Sum.inl i') (Sum.inr j') then
                p.2.2 ⟨s(Sum.inl i', Sum.inr j'), h⟩ else 0)) +
            s * ∑ i' ∈ Finset.univ.filter (fun i' : X => G.Adj (Sum.inl i') (Sum.inr j')),
              (if h : G.Adj (Sum.inl i') (Sum.inr j') then
                a.2.2 ⟨s(Sum.inl i', Sum.inr j'), h⟩ else 0) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i' _ => ?_
          split_ifs <;> ring
        rw [hdist, hp_raw.2.2.2.2.2 j', ha_eqy j']
    have hplus : p + ε • a ∈ bqpLinearRelaxation G := hperturb ε (abs_of_pos hε_pos)
    have hminus : p - ε • a ∈ bqpLinearRelaxation G := by
      rw [sub_eq_add_neg, ← neg_smul]
      exact hperturb (-ε) (by rw [abs_neg, abs_of_pos hε_pos])
    exact not_mem_extremePoints_of_symm_perturb hp_ext ha_ne hε_pos hplus hminus
  · have hyj_lt1 : p.2.1 j < 1 := by
      have hsum2 : p.2.1 j + p.2.1 l ≤ ∑ j' : Y, p.2.1 j' :=
        Finset.add_le_sum (fun j' _ => (hp_raw.2.1 j').1)
          (Finset.mem_univ j) (Finset.mem_univ l) hjl
      linarith
    have hyl_lt1 : p.2.1 l < 1 := by
      have hsum2 : p.2.1 j + p.2.1 l ≤ ∑ j' : Y, p.2.1 j' :=
        Finset.add_le_sum (fun j' _ => (hp_raw.2.1 j').1)
          (Finset.mem_univ j) (Finset.mem_univ l) hjl
      linarith
    let e₁ : G.edgeSet := ⟨s(Sum.inl i, Sum.inr j), hadj_ij⟩
    let e₂ : G.edgeSet := ⟨s(Sum.inl k, Sum.inr l), hadj_kl⟩
    have he₁₂ : e₁ ≠ e₂ := fun heq => hki ((edge_eq_iff.mp heq).1.symm)
    let a : BQPPoint G :=
      (fun i' => if i' = i then 1 else if i' = k then -1 else 0,
       fun j' => if j' = j then 1 else if j' = l then -1 else 0,
       fun e => if e = e₁ then 1 else if e = e₂ then -1 else 0)
    have ha_ne : a ≠ 0 := by
      intro ha0
      have : a.1 i = (0 : BQPPoint G).1 i := congrFun (congrArg Prod.fst ha0) i
      simp [a] at this
    let ε : ℝ :=
      min (min (min (p.1 i) (1 - p.1 i)) (min (p.1 k) (1 - p.1 k)))
        (min (min (min (p.2.1 j) (1 - p.2.1 j)) (min (p.2.1 l) (1 - p.2.1 l)))
          (min (min (p.2.2 e₁) (1 - p.2.2 e₁)) (min (p.2.2 e₂) (1 - p.2.2 e₂)))) / 2
    have hε_pos : 0 < ε := by
      dsimp [ε]
      have := sub_pos.mpr hxi.2; have := sub_pos.mpr hxk.2
      have := sub_pos.mpr hyj_lt1; have := sub_pos.mpr hyl_lt1
      have := sub_pos.mpr hzij.2; have := sub_pos.mpr hzkl.2
      have := hxi.1; have := hxk.1; have := hyj_pos
      have := hyl_pos; have := hzij.1; have := hzkl.1
      positivity
    have h2ε :
        2 * ε ≤ min (min (min (p.1 i) (1 - p.1 i)) (min (p.1 k) (1 - p.1 k)))
          (min (min (min (p.2.1 j) (1 - p.2.1 j)) (min (p.2.1 l) (1 - p.2.1 l)))
            (min (min (p.2.2 e₁) (1 - p.2.2 e₁)) (min (p.2.2 e₂) (1 - p.2.2 e₂)))) := by
      dsimp [ε]; linarith
    simp only [le_min_iff] at h2ε
    rcases h2ε with ⟨⟨⟨hε_xi, hε_xi1⟩, ⟨hε_xk, hε_xk1⟩⟩,
      ⟨⟨⟨hε_yj, hε_yj1⟩, ⟨hε_yl, hε_yl1⟩⟩, ⟨⟨hε_e1, hε_e11⟩, ⟨hε_e2, hε_e21⟩⟩⟩⟩
    have ha_sum_x : ∑ i' : X, a.1 i' = 0 := by
      have hsplit : ∀ i' : X,
          a.1 i' = (if i' = i then 1 else 0) + (if i' = k then -1 else 0) := by
        intro i'
        dsimp [a]
        split_ifs with h1 h2
        · exact absurd (h2.symm.trans h1) hki
        · ring
        · ring
        · ring
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp
    have ha_eqx : ∀ i' : X,
        ∑ j' ∈ Finset.univ.filter (fun j' : Y => G.Adj (Sum.inl i') (Sum.inr j')),
          (if h : G.Adj (Sum.inl i') (Sum.inr j') then
            a.2.2 ⟨s(Sum.inl i', Sum.inr j'), h⟩ else 0) = a.1 i' := by
      intro i'
      by_cases hi'i : i' = i
      · have hterm : ∀ j' : Y,
            (if h : G.Adj (Sum.inl i') (Sum.inr j') then
              a.2.2 ⟨s(Sum.inl i', Sum.inr j'), h⟩ else 0) =
            if j' = j then 1 else 0 := by
          intro j'
          dsimp [a, e₁, e₂]
          simp only [edge_eq_iff]
          by_cases hj'j : j' = j
          · simp [hi'i, hj'j, hadj_ij]
          · simp [hi'i, hj'j, hki.symm]
        simp_rw [hterm]
        rw [Finset.sum_ite_eq']
        simp [a, hi'i, hadj_ij]
      · by_cases hi'k : i' = k
        · have hterm : ∀ j' : Y,
              (if h : G.Adj (Sum.inl i') (Sum.inr j') then
                a.2.2 ⟨s(Sum.inl i', Sum.inr j'), h⟩ else 0) =
              if j' = l then -1 else 0 := by
            intro j'
            dsimp [a, e₁, e₂]
            simp only [edge_eq_iff]
            by_cases hj'l : j' = l
            · simp [hi'k, hj'l, hki, hadj_kl]
            · simp [hi'k, hj'l, hki]
          simp_rw [hterm]
          rw [Finset.sum_ite_eq']
          simp [a, hi'k, hki, hadj_kl]
        · have hzero :
              ∑ j' ∈ Finset.univ.filter (fun j' : Y => G.Adj (Sum.inl i') (Sum.inr j')),
                (if h : G.Adj (Sum.inl i') (Sum.inr j') then
                  a.2.2 ⟨s(Sum.inl i', Sum.inr j'), h⟩ else 0) = 0 := by
            refine Finset.sum_eq_zero fun j' _ => ?_
            dsimp [a, e₁, e₂]
            simp only [edge_eq_iff]
            simp [hi'i, hi'k]
          rw [hzero]
          dsimp [a]
          simp [hi'i, hi'k]
    have ha_eqy : ∀ j' : Y,
        ∑ i' ∈ Finset.univ.filter (fun i' : X => G.Adj (Sum.inl i') (Sum.inr j')),
          (if h : G.Adj (Sum.inl i') (Sum.inr j') then
            a.2.2 ⟨s(Sum.inl i', Sum.inr j'), h⟩ else 0) = a.2.1 j' := by
      intro j'
      by_cases hj'j : j' = j
      · have hterm : ∀ i' : X,
            (if h : G.Adj (Sum.inl i') (Sum.inr j') then
              a.2.2 ⟨s(Sum.inl i', Sum.inr j'), h⟩ else 0) =
            if i' = i then 1 else 0 := by
          intro i'
          dsimp [a, e₁, e₂]
          simp only [edge_eq_iff]
          by_cases hi'i : i' = i
          · simp [hi'i, hj'j, hadj_ij]
          · simp [hi'i, hj'j, hjl]
        simp_rw [hterm]
        rw [Finset.sum_ite_eq']
        simp [a, hj'j, hadj_ij]
      · by_cases hj'l : j' = l
        · have hterm : ∀ i' : X,
              (if h : G.Adj (Sum.inl i') (Sum.inr j') then
                a.2.2 ⟨s(Sum.inl i', Sum.inr j'), h⟩ else 0) =
              if i' = k then -1 else 0 := by
            intro i'
            dsimp [a, e₁, e₂]
            simp only [edge_eq_iff]
            by_cases hi'k : i' = k
            · simp [hi'k, hj'l, Ne.symm hjl, hadj_kl]
            · simp [hi'k, hj'l, Ne.symm hjl]
          simp_rw [hterm]
          rw [Finset.sum_ite_eq']
          simp [a, hj'l, Ne.symm hjl, hadj_kl]
        · have hzero :
              ∑ i' ∈ Finset.univ.filter (fun i' : X => G.Adj (Sum.inl i') (Sum.inr j')),
                (if h : G.Adj (Sum.inl i') (Sum.inr j') then
                  a.2.2 ⟨s(Sum.inl i', Sum.inr j'), h⟩ else 0) = 0 := by
            refine Finset.sum_eq_zero fun i' _ => ?_
            dsimp [a, e₁, e₂]
            simp only [edge_eq_iff]
            simp [hj'j, hj'l]
          rw [hzero]
          dsimp [a]
          simp [hj'j, hj'l]
    have hperturb : ∀ s : ℝ, |s| = ε → p + s • a ∈ bqpLinearRelaxation G := by
      intro s hs_abs
      have hs_le : s ≤ ε := le_trans (le_abs_self s) (le_of_eq hs_abs)
      have hns_le : -s ≤ ε := le_trans (neg_le_abs s) (le_of_eq hs_abs)
      rw [mem_bqpLinearRelaxation_iff]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i'
        simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Set.mem_Icc]
        by_cases hi'i : i' = i
        · have hv : p.1 i' + s * a.1 i' = p.1 i + s := by simp [a, hi'i]
          rw [hv]; constructor <;> linarith
        · by_cases hi'k : i' = k
          · have hv : p.1 i' + s * a.1 i' = p.1 k - s := by simp [a, hi'k, hki]; ring
            rw [hv]; constructor <;> linarith
          · have hv : p.1 i' + s * a.1 i' = p.1 i' := by simp [a, hi'i, hi'k]
            rw [hv]; exact hp_raw.1 i'
      · intro j'
        simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, Set.mem_Icc]
        by_cases hj'j : j' = j
        · have hv : p.2.1 j' + s * a.2.1 j' = p.2.1 j + s := by simp [a, hj'j]
          rw [hv]; constructor <;> linarith
        · by_cases hj'l : j' = l
          · have hv : p.2.1 j' + s * a.2.1 j' = p.2.1 l - s := by simp [a, hj'l, Ne.symm hjl]; ring
            rw [hv]; constructor <;> linarith
          · have hv : p.2.1 j' + s * a.2.1 j' = p.2.1 j' := by simp [a, hj'j, hj'l]
            rw [hv]; exact hp_raw.2.1 j'
      · intro e
        simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Set.mem_Icc]
        by_cases hee₁ : e = e₁
        · have hv : p.2.2 e + s * a.2.2 e = p.2.2 e₁ + s := by simp [a, hee₁]
          rw [hv]; constructor <;> linarith
        · by_cases hee₂ : e = e₂
          · have hv : p.2.2 e + s * a.2.2 e = p.2.2 e₂ - s := by simp [a, hee₂, he₁₂.symm]; ring
            rw [hv]; constructor <;> linarith
          · have hv : p.2.2 e + s * a.2.2 e = p.2.2 e := by simp [a, hee₁, hee₂]
            rw [hv]; exact hp_raw.2.2.1 e
      · rw [satisfiesChoiceX_iff]
        simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_add_distrib, ← Finset.mul_sum, hcx, ha_sum_x, mul_zero, add_zero]
      · intro i'
        simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]
        have hdist :
            ∑ j' ∈ Finset.univ.filter (fun j' : Y => G.Adj (Sum.inl i') (Sum.inr j')),
              (if h : G.Adj (Sum.inl i') (Sum.inr j') then
                p.2.2 ⟨s(Sum.inl i', Sum.inr j'), h⟩ +
                  s * a.2.2 ⟨s(Sum.inl i', Sum.inr j'), h⟩ else 0) =
            (∑ j' ∈ Finset.univ.filter (fun j' : Y => G.Adj (Sum.inl i') (Sum.inr j')),
              (if h : G.Adj (Sum.inl i') (Sum.inr j') then
                p.2.2 ⟨s(Sum.inl i', Sum.inr j'), h⟩ else 0)) +
            s * ∑ j' ∈ Finset.univ.filter (fun j' : Y => G.Adj (Sum.inl i') (Sum.inr j')),
              (if h : G.Adj (Sum.inl i') (Sum.inr j') then
                a.2.2 ⟨s(Sum.inl i', Sum.inr j'), h⟩ else 0) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j' _ => ?_
          split_ifs <;> ring
        rw [hdist, hp_raw.2.2.2.2.1 i', ha_eqx i']
      · intro j'
        simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]
        have hdist :
            ∑ i' ∈ Finset.univ.filter (fun i' : X => G.Adj (Sum.inl i') (Sum.inr j')),
              (if h : G.Adj (Sum.inl i') (Sum.inr j') then
                p.2.2 ⟨s(Sum.inl i', Sum.inr j'), h⟩ +
                  s * a.2.2 ⟨s(Sum.inl i', Sum.inr j'), h⟩ else 0) =
            (∑ i' ∈ Finset.univ.filter (fun i' : X => G.Adj (Sum.inl i') (Sum.inr j')),
              (if h : G.Adj (Sum.inl i') (Sum.inr j') then
                p.2.2 ⟨s(Sum.inl i', Sum.inr j'), h⟩ else 0)) +
            s * ∑ i' ∈ Finset.univ.filter (fun i' : X => G.Adj (Sum.inl i') (Sum.inr j')),
              (if h : G.Adj (Sum.inl i') (Sum.inr j') then
                a.2.2 ⟨s(Sum.inl i', Sum.inr j'), h⟩ else 0) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i' _ => ?_
          split_ifs <;> ring
        rw [hdist, hp_raw.2.2.2.2.2 j', ha_eqy j']
    have hplus : p + ε • a ∈ bqpLinearRelaxation G := hperturb ε (abs_of_pos hε_pos)
    have hminus : p - ε • a ∈ bqpLinearRelaxation G := by
      rw [sub_eq_add_neg, ← neg_smul]
      exact hperturb (-ε) (by rw [abs_neg, abs_of_pos hε_pos])
    exact not_mem_extremePoints_of_symm_perturb hp_ext ha_ne hε_pos hplus hminus

private def swapEdgeEquiv (G : SimpleGraph (X ⊕ Y)) :
    (G.comap Sum.swap).edgeSet ≃ G.edgeSet where
  toFun e := ⟨e.1.map Sum.swap, by
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v => exact he⟩
  invFun e := ⟨e.1.map Sum.swap, by
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      change G.Adj u.swap.swap v.swap.swap
      simpa using he⟩
  left_inv e := by
    ext
    simp [Sym2.map_map]
  right_inv e := by
    ext
    simp [Sym2.map_map]

private def swapBQPPoint (G : SimpleGraph (X ⊕ Y)) :
    BQPPoint G ≃ₗ[ℝ] BQPPoint (G.comap Sum.swap) where
  toFun p := (p.2.1, p.1, fun e => p.2.2 (swapEdgeEquiv G e))
  invFun q := (q.2.1, q.1, fun e => q.2.2 ((swapEdgeEquiv G).symm e))
  left_inv p := by
    rcases p with ⟨x, y, z⟩
    ext <;> simp
  right_inv q := by
    rcases q with ⟨y, x, z⟩
    ext <;> simp
  map_add' p q := by
    ext <;> rfl
  map_smul' c p := by
    ext <;> rfl

private lemma isBipartiteSplit_comap_swap {G : SimpleGraph (X ⊕ Y)} (hbip : IsBipartiteSplit G) :
    IsBipartiteSplit (G.comap Sum.swap) := by
  rw [isBipartiteSplit_iff] at hbip ⊢
  intro u v hadj
  have h := hbip u.swap v.swap hadj
  cases u <;> cases v <;> simp at h ⊢

private lemma swapBQPPoint_fst (G : SimpleGraph (X ⊕ Y)) (p : BQPPoint G) :
    (swapBQPPoint G p).1 = p.2.1 := rfl

private lemma swapBQPPoint_snd_fst (G : SimpleGraph (X ⊕ Y)) (p : BQPPoint G) :
    (swapBQPPoint G p).2.1 = p.1 := rfl

private lemma swapBQPPoint_snd_snd (G : SimpleGraph (X ⊕ Y)) (p : BQPPoint G)
    (e : (G.comap Sum.swap).edgeSet) :
    (swapBQPPoint G p).2.2 e = p.2.2 (swapEdgeEquiv G e) := rfl

private lemma swapBQPPoint_mem_bqpLinearRelaxation_iff [Fintype X] [Fintype Y]
    (G : SimpleGraph (X ⊕ Y)) [DecidableRel G.Adj] (hbip : IsBipartiteSplit G)
    (p : BQPPoint G) :
    swapBQPPoint G p ∈ bqpLinearRelaxation (G.comap Sum.swap) ↔ p ∈ bqpLinearRelaxation G := by
  constructor
  · intro hq
    have hq_raw := hq
    rw [mem_bqpLinearRelaxation_iff] at hq_raw
    rw [mem_bqpLinearRelaxation_iff]
    refine ⟨hq_raw.2.1, hq_raw.1, fun e => ?_, ?_, ?_, ?_⟩
    · simpa [swapBQPPoint_snd_snd] using hq_raw.2.2.1 ((swapEdgeEquiv G).symm e)
    · have hcy := bqpLinearRelaxation_sum_y (G.comap Sum.swap)
        (isBipartiteSplit_comap_swap hbip) hq
      rw [satisfiesChoiceY_iff] at hcy
      rw [satisfiesChoiceX_iff]
      exact hcy
    · intro i
      have h := hq_raw.2.2.2.2.2 i
      simp only [swapBQPPoint_snd_fst, swapBQPPoint_snd_snd, swapEdgeEquiv, Equiv.coe_fn_mk] at h
      rw [← h]
      refine Finset.sum_congr ?_ fun j _ => ?_
      · ext j
        simp [G.adj_comm]
      · by_cases h1 : G.Adj (Sum.inl i) (Sum.inr j)
        · have h2 : G.Adj (Sum.inr j) (Sum.inl i) := (G.adj_comm _ _).1 h1
          simp only [SimpleGraph.comap_adj, Sum.swap_inl, Sum.swap_inr, h1, h2, ↓reduceDIte]
          exact congrArg p.2.2 (Subtype.ext (by simp [Sym2.eq_swap]))
        · have h2 : ¬G.Adj (Sum.inr j) (Sum.inl i) := fun hadj => h1 ((G.adj_comm _ _).1 hadj)
          simp only [SimpleGraph.comap_adj, Sum.swap_inl, Sum.swap_inr, h1, h2, ↓reduceDIte]
    · intro j
      have h := hq_raw.2.2.2.2.1 j
      simp only [swapBQPPoint_fst, swapBQPPoint_snd_snd, swapEdgeEquiv, Equiv.coe_fn_mk] at h
      rw [← h]
      refine Finset.sum_congr ?_ fun i _ => ?_
      · ext i
        simp [G.adj_comm]
      · by_cases h1 : G.Adj (Sum.inl i) (Sum.inr j)
        · have h2 : G.Adj (Sum.inr j) (Sum.inl i) := (G.adj_comm _ _).1 h1
          simp only [SimpleGraph.comap_adj, Sum.swap_inl, Sum.swap_inr, h1, h2, ↓reduceDIte]
          exact congrArg p.2.2 (Subtype.ext (by simp [Sym2.eq_swap]))
        · have h2 : ¬G.Adj (Sum.inr j) (Sum.inl i) := fun hadj => h1 ((G.adj_comm _ _).1 hadj)
          simp only [SimpleGraph.comap_adj, Sum.swap_inl, Sum.swap_inr, h1, h2, ↓reduceDIte]
  · intro hp
    have hp_raw := hp
    rw [mem_bqpLinearRelaxation_iff] at hp_raw
    rw [mem_bqpLinearRelaxation_iff]
    refine ⟨hp_raw.2.1, hp_raw.1, fun e => hp_raw.2.2.1 (swapEdgeEquiv G e), ?_, ?_, ?_⟩
    · have hcy := bqpLinearRelaxation_sum_y G hbip hp
      rw [satisfiesChoiceY_iff] at hcy
      rw [satisfiesChoiceX_iff]
      exact hcy
    · intro j
      have h := hp_raw.2.2.2.2.2 j
      simp only [swapBQPPoint_fst, swapBQPPoint_snd_snd, swapEdgeEquiv, Equiv.coe_fn_mk]
      rw [← h]
      refine Finset.sum_congr ?_ fun i _ => ?_
      · ext i
        simp [G.adj_comm]
      · by_cases h1 : G.Adj (Sum.inr j) (Sum.inl i)
        · have h2 : G.Adj (Sum.inl i) (Sum.inr j) := (G.adj_comm _ _).1 h1
          simp only [SimpleGraph.comap_adj, Sum.swap_inl, Sum.swap_inr, h1, h2, ↓reduceDIte]
          exact congrArg p.2.2 (Subtype.ext (by simp [Sym2.eq_swap]))
        · have h2 : ¬G.Adj (Sum.inl i) (Sum.inr j) := fun hadj => h1 ((G.adj_comm _ _).1 hadj)
          simp only [SimpleGraph.comap_adj, Sum.swap_inl, Sum.swap_inr, h1, h2, ↓reduceDIte]
    · intro i
      have h := hp_raw.2.2.2.2.1 i
      simp only [swapBQPPoint_snd_fst, swapBQPPoint_snd_snd, swapEdgeEquiv, Equiv.coe_fn_mk]
      rw [← h]
      refine Finset.sum_congr ?_ fun j _ => ?_
      · ext j
        simp [G.adj_comm]
      · by_cases h1 : G.Adj (Sum.inr j) (Sum.inl i)
        · have h2 : G.Adj (Sum.inl i) (Sum.inr j) := (G.adj_comm _ _).1 h1
          simp only [SimpleGraph.comap_adj, Sum.swap_inl, Sum.swap_inr, h1, h2, ↓reduceDIte]
          exact congrArg p.2.2 (Subtype.ext (by simp [Sym2.eq_swap]))
        · have h2 : ¬G.Adj (Sum.inl i) (Sum.inr j) := fun hadj => h1 ((G.adj_comm _ _).1 hadj)
          simp only [SimpleGraph.comap_adj, Sum.swap_inl, Sum.swap_inr, h1, h2, ↓reduceDIte]

private lemma not_mem_extremePoints_of_fractional_y [Fintype X] [Fintype Y]
    (G : SimpleGraph (X ⊕ Y)) [DecidableRel G.Adj] (hbip : IsBipartiteSplit G)
    {p : BQPPoint G} (hp_ext : p ∈ (bqpLinearRelaxation G).extremePoints ℝ)
    {j : Y} (hyj : p.2.1 j ∈ Set.Ioo (0 : ℝ) 1) :
    False := by
  let G' : SimpleGraph (Y ⊕ X) := G.comap Sum.swap
  have hq_ext : swapBQPPoint G p ∈ (bqpLinearRelaxation G').extremePoints ℝ := by
    rw [mem_extremePoints] at hp_ext ⊢
    refine ⟨(swapBQPPoint_mem_bqpLinearRelaxation_iff G hbip p).mpr hp_ext.1, ?_⟩
    intro u hu v hv hseg
    have hu' : (swapBQPPoint G).symm u ∈ bqpLinearRelaxation G := by
      rw [← swapBQPPoint_mem_bqpLinearRelaxation_iff G hbip]
      simpa using hu
    have hv' : (swapBQPPoint G).symm v ∈ bqpLinearRelaxation G := by
      rw [← swapBQPPoint_mem_bqpLinearRelaxation_iff G hbip]
      simpa using hv
    have hseg' : p ∈ openSegment ℝ ((swapBQPPoint G).symm u) ((swapBQPPoint G).symm v) := by
      rcases hseg with ⟨a, b, ha, hb, hab, heq⟩
      refine ⟨a, b, ha, hb, hab, ?_⟩
      have hmap := congrArg (swapBQPPoint G).symm heq
      simpa [map_add, map_smul] using hmap
    have heq' := hp_ext.2 _ hu' _ hv' hseg'
    have hmap1 := congrArg (swapBQPPoint G) heq'.1
    have hmap2 := congrArg (swapBQPPoint G) heq'.2
    exact ⟨by simpa using hmap1, by simpa using hmap2⟩
  exact not_mem_extremePoints_of_fractional_x G' (isBipartiteSplit_comap_swap hbip) hq_ext hyj

/-- Every extreme point of the linear relaxation `bqpLinearRelaxation G` belongs to the binary
feasible set `bqpBinarySet G`. -/
theorem extremePoints_bqpLinearRelaxation_subset_binary [Fintype X] [Fintype Y]
    (G : SimpleGraph (X ⊕ Y)) [DecidableRel G.Adj] [Fintype G.edgeSet]
    (hbip : IsBipartiteSplit G) :
    (bqpLinearRelaxation G).extremePoints ℝ ⊆ bqpBinarySet G := by
  intro p hp_ext
  have hp : p ∈ bqpLinearRelaxation G := hp_ext.1
  have hp_raw := hp
  rw [mem_bqpLinearRelaxation_iff] at hp_raw
  by_cases hx_bin : ∀ i, p.1 i ∈ ({0, 1} : Set ℝ)
  · by_cases hy_bin : ∀ j, p.2.1 j ∈ ({0, 1} : Set ℝ)
    · exact mem_bqpBinarySet_of_isBinaryBQP G hbip hp
        (isBinaryBQP_of_xy_binary G hbip hp hx_bin hy_bin)
    · push Not at hy_bin
      obtain ⟨j, hyj⟩ := hy_bin
      have hyj_Ioo : p.2.1 j ∈ Set.Ioo (0 : ℝ) 1 := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hyj
        exact ⟨lt_of_le_of_ne (hp_raw.2.1 j).1 (Ne.symm hyj.1),
          lt_of_le_of_ne (hp_raw.2.1 j).2 hyj.2⟩
      exact False.elim (not_mem_extremePoints_of_fractional_y G hbip hp_ext hyj_Ioo)
  · push Not at hx_bin
    obtain ⟨i, hxi⟩ := hx_bin
    have hxi_Ioo : p.1 i ∈ Set.Ioo (0 : ℝ) 1 := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hxi
      exact ⟨lt_of_le_of_ne (hp_raw.1 i).1 (Ne.symm hxi.1),
        lt_of_le_of_ne (hp_raw.1 i).2 hxi.2⟩
    exact False.elim (not_mem_extremePoints_of_fractional_x G hbip hp_ext hxi_Ioo)

/-- **Lemma 2 (`lem:BQPMCXYZ`)**: For any finite bipartite graph `G = (X ⊕ Y, E)`, the linear
relaxation `bqpLinearRelaxation G` coincides with the Boolean quadric polytope `bqpPolytope G`. -/
theorem bqpLinearRelaxation_eq_bqpPolytope [Fintype X] [Fintype Y]
    (G : SimpleGraph (X ⊕ Y)) [DecidableRel G.Adj] [Fintype G.edgeSet]
    (hbip : IsBipartiteSplit G) :
    bqpLinearRelaxation G = bqpPolytope G := by
  refine subset_antisymm ?_ (bqpPolytope_subset_bqpLinearRelaxation G hbip)
  calc
    bqpLinearRelaxation G
        = convexHull ℝ ((bqpLinearRelaxation G).extremePoints ℝ) :=
      ((convex_bqpLinearRelaxation G).convexHull_extremePoints
        (isCompact_bqpLinearRelaxation G)).symm
    _ ⊆ convexHull ℝ (bqpBinarySet G) :=
      convexHull_mono (extremePoints_bqpLinearRelaxation_subset_binary G hbip)
    _ = bqpPolytope G := by
      rw [bqpPolytope_def]

end ExtremePointsAndEquality

section ErrataCounterexample

private abbrev errataBipartiteAdj (u v : Fin 2 ⊕ Fin 1) : Prop :=
  (u = Sum.inl 0 ∧ v = Sum.inr 0) ∨ (u = Sum.inr 0 ∧ v = Sum.inl 0)

private def errataBipartiteGraph : SimpleGraph (Fin 2 ⊕ Fin 1) where
  Adj := errataBipartiteAdj
  symm := ⟨fun _ _ h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> cases h⟩

private instance instDecidableRelErrataBipartiteGraph :
    DecidableRel errataBipartiteGraph.Adj :=
  fun u v => inferInstanceAs (Decidable (errataBipartiteAdj u v))

private def errataPoint : BQPPoint errataBipartiteGraph :=
  (fun _ => 1, fun _ => 1, fun _ => 1)

/-- Counterexample witness (Section 3.1, Eqs. (6)–(9)): omitting the single-choice
constraints `SatisfiesChoiceX` and `SatisfiesChoiceY` from `bqpBinarySetRaw G` allows
`(x, y, z) = ((1, 1), (1), (1))` on the 3-vertex bipartite graph with single edge
`{Sum.inl 0, Sum.inr 0}`, which belongs to `bqpBinarySetRaw G` yet violates `∑ x_i = 1` and
therefore lies outside `bqpLinearRelaxation G`. -/
theorem errata_raw_bqp_not_subset_linearRelaxation :
    ∃ (G : SimpleGraph (Fin 2 ⊕ Fin 1)) (_ : DecidableRel G.Adj) (_ : Fintype G.edgeSet),
      IsBipartiteSplit G ∧ ∃ p ∈ bqpBinarySetRaw G, p ∉ bqpLinearRelaxation G := by
  classical
  refine ⟨errataBipartiteGraph, instDecidableRelErrataBipartiteGraph, inferInstance, ?_,
    errataPoint, ?_, ?_⟩
  · rw [isBipartiteSplit_iff]
    intro u v hadj
    rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · rw [mem_bqpBinarySetRaw_iff, isBinaryBQP_iff, satisfiesQuadZ_iff, satisfiesChoiceZ_iff]
    refine ⟨⟨fun _ => Or.inr rfl, fun _ => Or.inr rfl, fun _ => Or.inr rfl⟩,
      fun _ _ _ => by simp [errataPoint], ?_⟩
    have huniv : (Finset.univ : Finset errataBipartiteGraph.edgeSet) =
        {⟨s(Sum.inl 0, Sum.inr 0), Or.inl ⟨rfl, rfl⟩⟩} := by
      ext ⟨e, he⟩
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      apply Subtype.ext
      revert he
      induction e using Sym2.ind with
      | _ u v =>
        intro he
        change (u = Sum.inl 0 ∧ v = Sum.inr 0) ∨ (u = Sum.inr 0 ∧ v = Sum.inl 0) at he
        rcases he with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · simp [hu, hv]
        · simp [hu, hv, Sym2.eq_swap]
    rw [huniv]
    simp [errataPoint]
  · intro hp
    rw [mem_bqpLinearRelaxation_iff, satisfiesChoiceX_iff] at hp
    have hsum := hp.2.2.2.1
    simp [errataPoint] at hsum

end ErrataCounterexample

end Papers.arxiv_2401_06423
