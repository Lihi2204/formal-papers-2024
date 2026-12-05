module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabel McGuigan, Katherine Pan, "Bipartite
   and Euclidean Gallai-Ramsey Theory", arXiv:2410.07634 (v1), https://arxiv.org/abs/2410.07634v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_07634.Defs

/-!
# Small Bipartite Gallai–Ramsey Bounds for $K_{1, n}$ and $K_{2, t}$

Formalizes Section 2.2 of `arXiv:2410.07634v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`): the Eroh–Oellermann star Gallai–Ramsey theorem
(both unoriented and oriented versions), the pairwise monochromatic-degree bound on pairs of
distinct left vertices in $(K_{2, t}, K_{2, t})$-free colorings of $K_{n_1, n_2}$, the resulting
at-most-one-bad-left-vertex corollary, and the sharp linear-in-$r$ Gallai–Ramsey bound for
$K_{2, t}$ ($t \ge 2$).

## Main declarations

- `Papers.arxiv_2410_07634.oriented_star_gallaiRamsey`,
  `Papers.arxiv_2410_07634.star_gallaiRamsey`: oriented and unoriented star Gallai–Ramsey
  theorems for $K_{1, n}$ with $n \ge (p - 1)(q - 1) + 1$.
- `Papers.arxiv_2410_07634.pair_vertex_monochromatic_degree_bound_int`,
  `Papers.arxiv_2410_07634.pair_vertex_monochromatic_degree_bound`,
  `Papers.arxiv_2410_07634.pair_vertex_monochromatic_degree_bound_of_not_copy`:
  monochromatic-degree lower bound on at least one of any two distinct left vertices $u_i, u_j$ in
  a coloring of $K_{n_1, n_2}$ avoiding rainbow and monochromatic $K_{2, t}$.
- `Papers.arxiv_2410_07634.at_most_one_bad_left_vertex_int`,
  `Papers.arxiv_2410_07634.at_most_one_bad_left_vertex`,
  `Papers.arxiv_2410_07634.at_most_one_bad_left_vertex_of_not_copy`: at most one left vertex
  fails to achieve the monochromatic-degree threshold.
- `Papers.arxiv_2410_07634.oriented_k2t_gallaiRamsey`,
  `Papers.arxiv_2410_07634.k2t_gallaiRamsey`: linear-in-$r$ Gallai–Ramsey theorem for
  $K_{2, t}$ ($t \ge 2$) on $K_{n_1(r, t), n_2(r, t)}$.

## Source correspondence

- `\label{thm:star}` (`introduction.tex:53-55`,
  `graphnumbers.tex:79-83`):
  `Papers.arxiv_2410_07634.oriented_star_gallaiRamsey`,
  `Papers.arxiv_2410_07634.star_gallaiRamsey`.
- `\label{lem:adj_colors_2}` (`graphnumbers.tex:87-121`):
  `Papers.arxiv_2410_07634.pair_vertex_monochromatic_degree_bound_int`,
  `Papers.arxiv_2410_07634.pair_vertex_monochromatic_degree_bound`,
  `Papers.arxiv_2410_07634.pair_vertex_monochromatic_degree_bound_of_not_copy`.
- `\label{cor:adj_edges}` (`graphnumbers.tex:123-129`):
  `Papers.arxiv_2410_07634.at_most_one_bad_left_vertex_int`,
  `Papers.arxiv_2410_07634.at_most_one_bad_left_vertex`,
  `Papers.arxiv_2410_07634.at_most_one_bad_left_vertex_of_not_copy`.
- `\label{thm:K_2t}` (`introduction.tex:57-62`,
  `graphnumbers.tex:133-150`):
  `Papers.arxiv_2410_07634.oriented_k2t_gallaiRamsey`,
  `Papers.arxiv_2410_07634.k2t_gallaiRamsey`.

## Formalization Notes

- In `\label{lem:adj_colors_2}` (`graphnumbers.tex:87-89`), the statement quantifies over
  `1 ≤ i, j ≤ n₁` without explicitly requiring `i ≠ j`; when `i = j` the bound fails (for
  example at `n₁ = 1, n₂ = 1000, r = 100, t = 2`), and the proof uses `2 ≤ t`, `1 ≤ r`, and
  `i ≠ j` (which is all `\label{cor:adj_edges}` requires).
-/

public section

namespace Papers.arxiv_2410_07634

open Finset

/-! ### 1. Star Gallai–Ramsey Theorem -/

section StarGallaiRamsey

/-- Oriented Eroh–Oellermann star Gallai–Ramsey theorem: for any color type `κ` and any
`p, q, n : ℕ` with `(p - 1) * (q - 1) + 1 ≤ n`, every `κ`-edge-labeling of
`completeBipartiteGraph (Fin 1) (Fin n)` admits either an oriented rainbow `K_{1, p}` or an
oriented monochromatic `K_{1, q}`. -/
theorem oriented_star_gallaiRamsey {κ : Type*} (p q n : ℕ)
    (hn : (p - 1) * (q - 1) + 1 ≤ n) :
    IsOrientedBipartiteGallaiRamsey 1 n κ 1 p 1 q := by
  rw [isOrientedBipartiteGallaiRamsey_iff]
  intro C
  by_cases hp : p = 0
  · subst hp
    refine Or.inl (hasOrientedRainbowBipartite_iff.mpr
      ⟨{0}, ∅, by simp, by simp, fun _ v₁ _ _ _ hv₁ _ _ _ ↦
        False.elim (Finset.notMem_empty v₁ hv₁)⟩)
  by_cases hq : q = 0
  · subst hq
    have hn1 : 0 < n := by omega
    let c₀ : κ := C.get (.inl 0) (.inr ⟨0, hn1⟩)
      (SimpleGraph.completeBipartiteGraph_adj_inl_inr 0 ⟨0, hn1⟩)
    refine Or.inr (hasOrientedMonoBipartite_iff.mpr
      ⟨c₀, {0}, ∅, by simp, by simp, fun _ _ v hv ↦
        False.elim (Finset.notMem_empty v hv)⟩)
  have hp1 : 1 ≤ p := Nat.pos_of_ne_zero hp
  have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq
  rcases SimpleGraph.isGallaiRamsey_completeBipartiteGraph_fin_one_of_le
      (κ := κ) hn C with hrain | hmono
  · rw [SimpleGraph.EdgeLabeling.hasRainbowCopy_completeBipartiteGraph_fin_iff
      le_rfl hp1] at hrain
    rcases hrain with ⟨S, T, hS, hT, h⟩ | ⟨S, T, hS, hT, h⟩
    · exact Or.inl (hasOrientedRainbowBipartite_iff.mpr ⟨S, T, hS, hT, h⟩)
    · have hS_le : #S ≤ 1 := by simpa using S.card_le_univ
      exact Or.inl (hasOrientedRainbowBipartite_iff.mpr ⟨S, T, by omega, by omega, h⟩)
  · rw [SimpleGraph.EdgeLabeling.hasMonoCopy_completeBipartiteGraph_fin_iff
      le_rfl hq1] at hmono
    rcases hmono with ⟨c, ⟨S, T, hS, hT, h⟩ | ⟨S, T, hS, hT, h⟩⟩
    · exact Or.inr (hasOrientedMonoBipartite_iff.mpr ⟨c, S, T, hS, hT, h⟩)
    · have hS_le : #S ≤ 1 := by simpa using S.card_le_univ
      exact Or.inr (hasOrientedMonoBipartite_iff.mpr ⟨c, S, T, by omega, by omega, h⟩)

/-- Unoriented Eroh–Oellermann star Gallai–Ramsey theorem: every `Fin r`-coloring of
`completeBipartiteGraph (Fin 1) (Fin ((p - 1) * (q - 1) + 1))` contains a rainbow copy of
`completeBipartiteGraph (Fin 1) (Fin p)` or a monochromatic copy of
`completeBipartiteGraph (Fin 1) (Fin q)`. -/
theorem star_gallaiRamsey (r p q : ℕ) :
    (completeBipartiteGraph (Fin 1) (Fin ((p - 1) * (q - 1) + 1))).IsGallaiRamsey (Fin r)
      (completeBipartiteGraph (Fin 1) (Fin p))
      (completeBipartiteGraph (Fin 1) (Fin q)) :=
  SimpleGraph.isGallaiRamsey_completeBipartiteGraph_fin_one (Fin r) p q

end StarGallaiRamsey

/-! ### 2. Pairwise Monochromatic Degree Bound and Bad-Vertex Bound -/

section PairDegreeBound

private def colAt {n₁ n₂ r : ℕ}
    (C : (completeBipartiteGraph (Fin n₁) (Fin n₂)).EdgeLabeling (Fin r))
    (u : Fin n₁) (k : Fin n₂) : Fin r :=
  C.get (.inl u) (.inr k) (SimpleGraph.completeBipartiteGraph_adj_inl_inr u k)

private def monoPaths {n₁ n₂ r : ℕ}
    (C : (completeBipartiteGraph (Fin n₁) (Fin n₂)).EdgeLabeling (Fin r))
    (i j : Fin n₁) : Finset (Fin n₂) :=
  Finset.univ.filter fun k : Fin n₂ ↦ colAt C i k = colAt C j k

private def rainPaths {n₁ n₂ r : ℕ}
    (C : (completeBipartiteGraph (Fin n₁) (Fin n₂)).EdgeLabeling (Fin r))
    (i j : Fin n₁) : Finset (Fin n₂) :=
  Finset.univ.filter fun k : Fin n₂ ↦ colAt C i k ≠ colAt C j k

private def pairColors {n₁ n₂ r : ℕ}
    (C : (completeBipartiteGraph (Fin n₁) (Fin n₂)).EdgeLabeling (Fin r))
    (i j : Fin n₁) (k : Fin n₂) : Finset (Fin r) :=
  {colAt C i k, colAt C j k}

private lemma card_monoPaths_add_card_rainPaths {n₁ n₂ r : ℕ}
    (C : (completeBipartiteGraph (Fin n₁) (Fin n₂)).EdgeLabeling (Fin r))
    (i j : Fin n₁) :
    #(monoPaths C i j) + #(rainPaths C i j) = n₂ := by
  have hunion : monoPaths C i j ∪ rainPaths C i j = Finset.univ := by
    ext k
    simp only [monoPaths, rainPaths, mem_union, mem_filter, mem_univ, true_and]
    by_cases h : colAt C i k = colAt C j k <;> simp [h]
  have hdisj : Disjoint (monoPaths C i j) (rainPaths C i j) := by
    simp [monoPaths, rainPaths, disjoint_left]
  rw [← card_union_of_disjoint hdisj, hunion, card_univ, Fintype.card_fin]

private lemma card_monoPaths_le {n₁ n₂ r t : ℕ}
    {C : (completeBipartiteGraph (Fin n₁) (Fin n₂)).EdgeLabeling (Fin r)}
    (hno_mono : ¬ HasOrientedMonoBipartite C 2 t)
    {i j : Fin n₁} (hij : i ≠ j) :
    #(monoPaths C i j) ≤ (t - 1) * r := by
  let M : Fin r → Finset (Fin n₂) := fun c ↦
    (monoPaths C i j).filter fun k ↦ colAt C i k = c
  have hM_le (c : Fin r) : #(M c) ≤ t - 1 := by
    by_contra! hgt
    obtain ⟨T, hT_sub, hT_card⟩ := exists_subset_card_eq (show t ≤ #(M c) by omega)
    apply hno_mono
    refine hasOrientedMonoBipartite_iff.mpr ⟨c, {i, j}, T, card_pair hij, hT_card, ?_⟩
    intro u hu v hv
    have hvM := mem_filter.mp (hT_sub hv)
    have hveq : colAt C i v = colAt C j v := (mem_filter.mp hvM.1).2
    rcases mem_insert.mp hu with rfl | hu'
    · exact hvM.2
    · rw [mem_singleton.mp hu']
      exact hveq.symm.trans hvM.2
  have hcov : monoPaths C i j ⊆ (Finset.univ : Finset (Fin r)).biUnion M := fun k hk ↦
    mem_biUnion.mpr ⟨colAt C i k, mem_univ _, mem_filter.mpr ⟨hk, rfl⟩⟩
  calc
    #(monoPaths C i j)
        ≤ #((Finset.univ : Finset (Fin r)).biUnion M) := card_le_card hcov
    _ ≤ ∑ c : Fin r, #(M c) := card_biUnion_le
    _ ≤ ∑ _c : Fin r, (t - 1) := sum_le_sum fun c _ ↦ hM_le c
    _ = (t - 1) * r := by
        simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

private lemma exists_maximal_disjoint_rainbow_paths {n₁ n₂ r t : ℕ}
    {C : (completeBipartiteGraph (Fin n₁) (Fin n₂)).EdgeLabeling (Fin r)}
    (hno_rain : ¬ HasOrientedRainbowBipartite C 2 t)
    {i j : Fin n₁} (hij : i ≠ j) :
    ∃ P : Finset (Fin n₂),
      P ⊆ rainPaths C i j ∧ #P ≤ t - 1 ∧
      #(P.biUnion (pairColors C i j)) = 2 * #P ∧
      ∀ k ∈ rainPaths C i j \ P,
        colAt C i k ∈ P.biUnion (pairColors C i j) ∨
        colAt C j k ∈ P.biUnion (pairColors C i j) := by
  let validPred : Finset (Fin n₂) → Prop := fun Q ↦
    ∀ k₁ ∈ Q, ∀ k₂ ∈ Q, k₁ ≠ k₂ →
      Disjoint (pairColors C i j k₁) (pairColors C i j k₂)
  let validFam := (rainPaths C i j).powerset.filter validPred
  have hempty : ∅ ∈ validFam := by
    simp only [validFam, mem_filter, mem_powerset, empty_subset, true_and]
    exact fun _ hk₁ ↦ False.elim (notMem_empty _ hk₁)
  obtain ⟨P, hP_mem, hP_max⟩ := exists_max_image validFam Finset.card ⟨∅, hempty⟩
  have hP_sub : P ⊆ rainPaths C i j := mem_powerset.mp (mem_filter.mp hP_mem).1
  have hP_disj : validPred P := (mem_filter.mp hP_mem).2
  have hP_card : #P ≤ t - 1 := by
    by_contra! hgt
    obtain ⟨T, hT_sub, hT_card⟩ := exists_subset_card_eq (show t ≤ #P by omega)
    apply hno_rain
    refine hasOrientedRainbowBipartite_iff.mpr
      ⟨{i, j}, T, card_pair hij, hT_card, ?_⟩
    intro u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂ hne
    have hmem (u : Fin n₁) (hu : u ∈ ({i, j} : Finset (Fin n₁))) (v : Fin n₂) :
        colAt C u v ∈ pairColors C i j v := by
      rcases mem_insert.mp hu with rfl | hu'
      · exact mem_insert_self _ _
      · rw [mem_singleton.mp hu']; exact mem_insert_of_mem (mem_singleton_self _)
    by_cases hv : v₁ = v₂
    · subst hv
      have hu_ne : u₁ ≠ u₂ := fun hEq ↦ hne (Prod.ext hEq rfl)
      have hrain := (mem_filter.mp (hP_sub (hT_sub hv₁))).2
      rcases mem_insert.mp hu₁ with rfl | hu₁' <;>
        rcases mem_insert.mp hu₂ with rfl | hu₂'
      · exact False.elim (hu_ne rfl)
      · rw [mem_singleton.mp hu₂']; exact hrain
      · rw [mem_singleton.mp hu₁']; exact hrain.symm
      · exact False.elim (hu_ne ((mem_singleton.mp hu₁').trans
          (mem_singleton.mp hu₂').symm))
    · intro heq
      have heq' : colAt C u₁ v₁ = colAt C u₂ v₂ := heq
      exact disjoint_left.mp (hP_disj v₁ (hT_sub hv₁) v₂ (hT_sub hv₂) hv)
        (hmem u₁ hu₁ v₁) (heq' ▸ hmem u₂ hu₂ v₂)
  have hP_colors : #(P.biUnion (pairColors C i j)) = 2 * #P := by
    have hpw : (P : Set (Fin n₂)).PairwiseDisjoint (pairColors C i j) :=
      fun k₁ hk₁ k₂ hk₂ hne ↦ hP_disj k₁ hk₁ k₂ hk₂ hne
    rw [card_biUnion hpw]
    calc
      ∑ k ∈ P, #(pairColors C i j k)
          = ∑ _k ∈ P, 2 := sum_congr rfl fun k hk ↦
              card_pair (mem_filter.mp (hP_sub hk)).2
      _ = 2 * #P := by simp only [sum_const, smul_eq_mul, mul_comm]
  refine ⟨P, hP_sub, hP_card, hP_colors, fun k hk ↦ ?_⟩
  rw [mem_sdiff] at hk
  by_contra hnone
  rw [not_or] at hnone
  have hdisj_k : Disjoint (pairColors C i j k) (P.biUnion (pairColors C i j)) := by
    rw [disjoint_left]
    intro c hc
    rcases mem_insert.mp hc with rfl | hc'
    · exact hnone.1
    · rw [mem_singleton.mp hc']; exact hnone.2
  have hins_mem : insert k P ∈ validFam := by
    rw [mem_filter, mem_powerset]
    refine ⟨insert_subset_iff.mpr ⟨hk.1, hP_sub⟩, fun k₁ hk₁ k₂ hk₂ hne ↦ ?_⟩
    rcases mem_insert.mp hk₁ with rfl | hk₁' <;>
      rcases mem_insert.mp hk₂ with rfl | hk₂'
    · exact False.elim (hne rfl)
    · exact disjoint_of_subset_right
        (subset_biUnion_of_mem (pairColors C i j) hk₂') hdisj_k
    · exact (disjoint_of_subset_right
        (subset_biUnion_of_mem (pairColors C i j) hk₁') hdisj_k).symm
    · exact hP_disj k₁ hk₁' k₂ hk₂' hne
  have hcard_le := hP_max (insert k P) hins_mem
  rw [card_insert_of_notMem hk.2] at hcard_le
  omega

/-- Integer-cleared version of the pairwise monochromatic-degree bound: in a `Fin r`-coloring of
`completeBipartiteGraph (Fin n₁) (Fin n₂)` with `2 ≤ t`, `1 ≤ r`, and no oriented rainbow or
monochromatic `K_{2, t}`, for any distinct `i ≠ j` in `Fin n₁` there exists a color `c : Fin r`
satisfying `4 * (t - 1) * deg_c(i) ≥ n₂ - (t - 1) * (r + 1)` or the same at `j`. -/
theorem pair_vertex_monochromatic_degree_bound_int {n₁ n₂ r t : ℕ} (ht : 2 ≤ t) (hr : 1 ≤ r)
    {C : (completeBipartiteGraph (Fin n₁) (Fin n₂)).EdgeLabeling (Fin r)}
    (hno_rain : ¬ HasOrientedRainbowBipartite C 2 t)
    (hno_mono : ¬ HasOrientedMonoBipartite C 2 t)
    {i j : Fin n₁} (hij : i ≠ j) :
    ∃ c : Fin r,
      (n₂ : ℤ) - ((t : ℤ) - 1) * ((r : ℤ) + 1) ≤
        4 * ((t : ℤ) - 1) *
          (#(Finset.univ.filter fun k : Fin n₂ ↦
            C.get (.inl i) (.inr k)
              (SimpleGraph.completeBipartiteGraph_adj_inl_inr i k) = c) : ℤ) ∨
      (n₂ : ℤ) - ((t : ℤ) - 1) * ((r : ℤ) + 1) ≤
        4 * ((t : ℤ) - 1) *
          (#(Finset.univ.filter fun k : Fin n₂ ↦
            C.get (.inl j) (.inr k)
              (SimpleGraph.completeBipartiteGraph_adj_inl_inr j k) = c) : ℤ) := by
  have hmono_le := card_monoPaths_le hno_mono hij
  have hpart := card_monoPaths_add_card_rainPaths C i j
  obtain ⟨P, hP_sub, hP_card, hP_colors, hP_max⟩ :=
    exists_maximal_disjoint_rainbow_paths hno_rain hij
  let degL : Fin r → Finset (Fin n₂) := fun c ↦
    Finset.univ.filter fun k : Fin n₂ ↦ colAt C i k = c
  let degR : Fin r → Finset (Fin n₂) := fun c ↦
    Finset.univ.filter fun k : Fin n₂ ↦ colAt C j k = c
  let rhs : ℤ := (n₂ : ℤ) - ((t : ℤ) - 1) * ((r : ℤ) + 1)
  change ∃ c : Fin r,
    rhs ≤ 4 * ((t : ℤ) - 1) * (#(degL c) : ℤ) ∨
    rhs ≤ 4 * ((t : ℤ) - 1) * (#(degR c) : ℤ)
  by_contra! hbad
  have hpos_rhs : 0 < rhs := by
    have h0 := (hbad ⟨0, hr⟩).1
    have ht1 : (0 : ℤ) ≤ (t : ℤ) - 1 := by omega
    have hnonneg : 0 ≤ 4 * ((t : ℤ) - 1) * (#(degL ⟨0, hr⟩) : ℤ) := by positivity
    omega
  have hrhs_le_rem : rhs ≤ (#(rainPaths C i j \ P) : ℤ) := by
    have hcard_sdiff := card_sdiff_add_card_eq_card hP_sub
    have hn2_le : n₂ ≤ (t - 1) * (r + 1) + #(rainPaths C i j \ P) := by
      calc
        n₂ = #(monoPaths C i j) + (#(rainPaths C i j \ P) + #P) := by omega
        _ ≤ (t - 1) * r + (#(rainPaths C i j \ P) + (t - 1)) := by omega
        _ = (t - 1) * (r + 1) + #(rainPaths C i j \ P) := by ring
    have hn2_z : (n₂ : ℤ) ≤ ((t - 1) * (r + 1) + #(rainPaths C i j \ P) : ℕ) := by
      exact_mod_cast hn2_le
    push_cast [show 1 ≤ t by omega] at hn2_z
    dsimp only [rhs]; linarith
  let CP : Finset (Fin r) := P.biUnion (pairColors C i j)
  by_cases hP0 : #P = 0
  · have hP_empty : P = ∅ := card_eq_zero.mp hP0
    have hrem_empty : rainPaths C i j \ P = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro k hk
      rcases hP_max k hk with hc | hc <;> simp [hP_empty] at hc
    rw [hrem_empty, card_empty] at hrhs_le_rem
    omega
  · have hP_pos : 1 ≤ #P := Nat.pos_of_ne_zero hP0
    have hCP_ne : CP.Nonempty := card_pos.mp <| by
      change 0 < #(P.biUnion (pairColors C i j)); rw [hP_colors]; omega
    have hcov : rainPaths C i j \ P ⊆ CP.biUnion degL ∪ CP.biUnion degR := by
      intro k hk
      rw [mem_union, mem_biUnion, mem_biUnion]
      rcases hP_max k hk with hc | hc
      · exact Or.inl ⟨colAt C i k, hc, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
      · exact Or.inr ⟨colAt C j k, hc, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    have hrem_le : #(rainPaths C i j \ P) ≤ ∑ c ∈ CP, (#(degL c) + #(degR c)) := by
      calc
        #(rainPaths C i j \ P)
            ≤ #(CP.biUnion degL ∪ CP.biUnion degR) := card_le_card hcov
        _ ≤ #(CP.biUnion degL) + #(CP.biUnion degR) := card_union_le _ _
        _ ≤ (∑ c ∈ CP, #(degL c)) + (∑ c ∈ CP, #(degR c)) :=
            Nat.add_le_add card_biUnion_le card_biUnion_le
        _ = ∑ c ∈ CP, (#(degL c) + #(degR c)) := by rw [← sum_add_distrib]
    have hrem_le_z : 4 * ((t : ℤ) - 1) * rhs ≤
        ∑ c ∈ CP,
          (4 * ((t : ℤ) - 1) * (#(degL c) : ℤ) +
            4 * ((t : ℤ) - 1) * (#(degR c) : ℤ)) := by
      have hcast : (#(rainPaths C i j \ P) : ℤ) ≤
          ∑ c ∈ CP, ((#(degL c) : ℤ) + (#(degR c) : ℤ)) := by exact_mod_cast hrem_le
      have ht_pos : (0 : ℤ) < 4 * ((t : ℤ) - 1) := by omega
      calc
        4 * ((t : ℤ) - 1) * rhs
            ≤ 4 * ((t : ℤ) - 1) * (#(rainPaths C i j \ P) : ℤ) :=
              mul_le_mul_of_nonneg_left hrhs_le_rem ht_pos.le
        _ ≤ 4 * ((t : ℤ) - 1) * ∑ c ∈ CP, ((#(degL c) : ℤ) + (#(degR c) : ℤ)) :=
              mul_le_mul_of_nonneg_left hcast ht_pos.le
        _ = ∑ c ∈ CP, (4 * ((t : ℤ) - 1) * (#(degL c) : ℤ) +
              4 * ((t : ℤ) - 1) * (#(degR c) : ℤ)) := by
            rw [mul_sum]; refine sum_congr rfl fun c _ ↦ by ring
    have hsum_lt :
        ∑ c ∈ CP,
          (4 * ((t : ℤ) - 1) * (#(degL c) : ℤ) +
            4 * ((t : ℤ) - 1) * (#(degR c) : ℤ)) <
          ∑ _c ∈ CP, (2 * rhs) := by
      refine sum_lt_sum_of_nonempty hCP_ne fun c _ ↦ ?_
      have hc1 := (hbad c).1
      have hc2 := (hbad c).2
      omega
    have hsum_const : ∑ _c ∈ CP, (2 * rhs) = 4 * (#P : ℤ) * rhs := by
      rw [sum_const, nsmul_eq_mul, show (#CP : ℤ) = 2 * (#P : ℤ) by exact_mod_cast hP_colors]
      ring
    have hP_z : (#P : ℤ) ≤ (t : ℤ) - 1 := by
      zify [show 1 ≤ t by omega] at hP_card; exact hP_card
    have hbound : 4 * (#P : ℤ) * rhs ≤ 4 * ((t : ℤ) - 1) * rhs := by nlinarith
    omega

private lemma real_div_le_of_int_mul_le {n₂ r t k : ℕ} (ht : 2 ≤ t)
    (h : (n₂ : ℤ) - ((t : ℤ) - 1) * ((r : ℤ) + 1) ≤ 4 * ((t : ℤ) - 1) * (k : ℤ)) :
    ((n₂ : ℝ) - ((t : ℝ) - 1) * ((r : ℝ) + 1)) / (4 * ((t : ℝ) - 1)) ≤ (k : ℝ) := by
  have hden : (0 : ℝ) < 4 * ((t : ℝ) - 1) := by
    have ht_r : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    linarith
  rw [div_le_iff₀ hden]
  have hcast : ((n₂ : ℤ) - ((t : ℤ) - 1) * ((r : ℤ) + 1) : ℝ) ≤
      ((4 * ((t : ℤ) - 1) * (k : ℤ) : ℤ) : ℝ) := by exact_mod_cast h
  push_cast at hcast
  linarith

/-- Pairwise monochromatic-degree bound in `ℝ`: for `2 ≤ t`, `1 ≤ r`, any `Fin r`-coloring of
`completeBipartiteGraph (Fin n₁) (Fin n₂)` with no oriented rainbow or monochromatic `K_{2, t}`,
and any distinct `i ≠ j` in `Fin n₁`, at least one of `i` or `j` has at least
`(n₂ - (t - 1)(r + 1)) / (4(t - 1))` incident edges of some common color `c`. -/
theorem pair_vertex_monochromatic_degree_bound {n₁ n₂ r t : ℕ} (ht : 2 ≤ t) (hr : 1 ≤ r)
    {C : (completeBipartiteGraph (Fin n₁) (Fin n₂)).EdgeLabeling (Fin r)}
    (hno_rain : ¬ HasOrientedRainbowBipartite C 2 t)
    (hno_mono : ¬ HasOrientedMonoBipartite C 2 t)
    {i j : Fin n₁} (hij : i ≠ j) :
    ∃ c : Fin r,
      ((n₂ : ℝ) - ((t : ℝ) - 1) * ((r : ℝ) + 1)) / (4 * ((t : ℝ) - 1)) ≤
        (#(Finset.univ.filter fun k : Fin n₂ ↦
          C.get (.inl i) (.inr k)
            (SimpleGraph.completeBipartiteGraph_adj_inl_inr i k) = c) : ℝ) ∨
      ((n₂ : ℝ) - ((t : ℝ) - 1) * ((r : ℝ) + 1)) / (4 * ((t : ℝ) - 1)) ≤
        (#(Finset.univ.filter fun k : Fin n₂ ↦
          C.get (.inl j) (.inr k)
            (SimpleGraph.completeBipartiteGraph_adj_inl_inr j k) = c) : ℝ) := by
  obtain ⟨c, hci | hcj⟩ :=
    pair_vertex_monochromatic_degree_bound_int ht hr hno_rain hno_mono hij
  exacts [⟨c, Or.inl (real_div_le_of_int_mul_le ht hci)⟩,
    ⟨c, Or.inr (real_div_le_of_int_mul_le ht hcj)⟩]

/-- Unoriented version of `pair_vertex_monochromatic_degree_bound`. -/
theorem pair_vertex_monochromatic_degree_bound_of_not_copy {n₁ n₂ r t : ℕ}
    (ht : 2 ≤ t) (hr : 1 ≤ r)
    {C : (completeBipartiteGraph (Fin n₁) (Fin n₂)).EdgeLabeling (Fin r)}
    (hno_rain : ¬ C.HasRainbowCopy (completeBipartiteGraph (Fin 2) (Fin t)))
    (hno_mono : ¬ C.HasMonoCopy (completeBipartiteGraph (Fin 2) (Fin t)))
    {i j : Fin n₁} (hij : i ≠ j) :
    ∃ c : Fin r,
      ((n₂ : ℝ) - ((t : ℝ) - 1) * ((r : ℝ) + 1)) / (4 * ((t : ℝ) - 1)) ≤
        (#(Finset.univ.filter fun k : Fin n₂ ↦
          C.get (.inl i) (.inr k)
            (SimpleGraph.completeBipartiteGraph_adj_inl_inr i k) = c) : ℝ) ∨
      ((n₂ : ℝ) - ((t : ℝ) - 1) * ((r : ℝ) + 1)) / (4 * ((t : ℝ) - 1)) ≤
        (#(Finset.univ.filter fun k : Fin n₂ ↦
          C.get (.inl j) (.inr k)
            (SimpleGraph.completeBipartiteGraph_adj_inl_inr j k) = c) : ℝ) :=
  pair_vertex_monochromatic_degree_bound ht hr
    (fun h ↦ hno_rain h.hasRainbowCopy) (fun h ↦ hno_mono h.hasMonoCopy) hij

/-- Integer-cleared version of the at-most-one-bad-left-vertex corollary. -/
theorem at_most_one_bad_left_vertex_int {n₁ n₂ r t : ℕ} (ht : 2 ≤ t) (hr : 1 ≤ r)
    {C : (completeBipartiteGraph (Fin n₁) (Fin n₂)).EdgeLabeling (Fin r)}
    (hno_rain : ¬ HasOrientedRainbowBipartite C 2 t)
    (hno_mono : ¬ HasOrientedMonoBipartite C 2 t) :
    #{i : Fin n₁ | ¬ ∃ c : Fin r,
      (n₂ : ℤ) - ((t : ℤ) - 1) * ((r : ℤ) + 1) ≤
        4 * ((t : ℤ) - 1) *
          (#(Finset.univ.filter fun k : Fin n₂ ↦
            C.get (.inl i) (.inr k)
              (SimpleGraph.completeBipartiteGraph_adj_inl_inr i k) = c) : ℤ)} ≤ 1 := by
  rw [card_le_one]
  intro i hi j hj
  by_contra hij
  simp only [mem_filter, mem_univ, true_and] at hi hj
  obtain ⟨c, hci | hcj⟩ :=
    pair_vertex_monochromatic_degree_bound_int ht hr hno_rain hno_mono hij
  · exact hi ⟨c, hci⟩
  · exact hj ⟨c, hcj⟩

/-- At most one left vertex in a `(K_{2, t}, K_{2, t})`-free `Fin r`-coloring of
`completeBipartiteGraph (Fin n₁) (Fin n₂)` fails to have at least
`(n₂ - (t - 1)(r + 1)) / (4(t - 1))` incident edges of some common color. -/
theorem at_most_one_bad_left_vertex {n₁ n₂ r t : ℕ} (ht : 2 ≤ t) (hr : 1 ≤ r)
    {C : (completeBipartiteGraph (Fin n₁) (Fin n₂)).EdgeLabeling (Fin r)}
    (hno_rain : ¬ HasOrientedRainbowBipartite C 2 t)
    (hno_mono : ¬ HasOrientedMonoBipartite C 2 t) :
    #(@Finset.filter (Fin n₁) (fun i : Fin n₁ ↦ ¬ ∃ c : Fin r,
      ((n₂ : ℝ) - ((t : ℝ) - 1) * ((r : ℝ) + 1)) / (4 * ((t : ℝ) - 1)) ≤
        (#(Finset.univ.filter fun k : Fin n₂ ↦
          C.get (.inl i) (.inr k)
            (SimpleGraph.completeBipartiteGraph_adj_inl_inr i k) = c) : ℝ))
      (Classical.decPred _) Finset.univ) ≤ 1 := by
  rw [card_le_one]
  intro i hi j hj
  by_contra hij
  simp only [mem_filter, mem_univ, true_and] at hi hj
  obtain ⟨c, hci | hcj⟩ :=
    pair_vertex_monochromatic_degree_bound ht hr hno_rain hno_mono hij
  · exact hi ⟨c, hci⟩
  · exact hj ⟨c, hcj⟩

/-- Unoriented version of `at_most_one_bad_left_vertex`. -/
theorem at_most_one_bad_left_vertex_of_not_copy {n₁ n₂ r t : ℕ}
    (ht : 2 ≤ t) (hr : 1 ≤ r)
    {C : (completeBipartiteGraph (Fin n₁) (Fin n₂)).EdgeLabeling (Fin r)}
    (hno_rain : ¬ C.HasRainbowCopy (completeBipartiteGraph (Fin 2) (Fin t)))
    (hno_mono : ¬ C.HasMonoCopy (completeBipartiteGraph (Fin 2) (Fin t))) :
    #(@Finset.filter (Fin n₁) (fun i : Fin n₁ ↦ ¬ ∃ c : Fin r,
      ((n₂ : ℝ) - ((t : ℝ) - 1) * ((r : ℝ) + 1)) / (4 * ((t : ℝ) - 1)) ≤
        (#(Finset.univ.filter fun k : Fin n₂ ↦
          C.get (.inl i) (.inr k)
            (SimpleGraph.completeBipartiteGraph_adj_inl_inr i k) = c) : ℝ))
      (Classical.decPred _) Finset.univ) ≤ 1 :=
  at_most_one_bad_left_vertex ht hr
    (fun h ↦ hno_rain h.hasRainbowCopy) (fun h ↦ hno_mono h.hasMonoCopy)

end PairDegreeBound

/-! ### 3. Linear Gallai–Ramsey Bound for $K_{2, t}$ -/

section K2tGallaiRamsey

private lemma two_mul_sum_card_le_two_mul_card_biUnion_add_offDiag
    {α β : Type*} [DecidableEq β]
    (S : Finset α) (A : α → Finset β) :
    2 * ∑ i ∈ S, #(A i) ≤
      2 * #(S.biUnion A) + ∑ p ∈ S.offDiag, #(A p.1 ∩ A p.2) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [sum_insert has, biUnion_insert, offDiag_insert has]
    have hcard_union := card_union_add_card_inter (A a) (s.biUnion A)
    have hinter_le : #(A a ∩ s.biUnion A) ≤ ∑ b ∈ s, #(A a ∩ A b) := by
      have heq : A a ∩ s.biUnion A = s.biUnion (fun b ↦ A a ∩ A b) := by
        ext x
        simp only [mem_inter, mem_biUnion]
        exact ⟨fun ⟨hx, b, hb, hxb⟩ ↦ ⟨b, hb, hx, hxb⟩,
          fun ⟨b, hb, hx, hxb⟩ ↦ ⟨hx, b, hb, hxb⟩⟩
      rw [heq]
      exact card_biUnion_le
    have hdisj1 : Disjoint (s.offDiag ∪ {a} ×ˢ s) (s ×ˢ {a}) := by
      simp only [disjoint_left, mem_union, mem_offDiag, mem_product, mem_singleton]
      rintro p (⟨_, hv, _⟩ | ⟨ha, _⟩) ⟨hu, hb⟩
      · exact has (hb ▸ hv)
      · exact has (ha ▸ hu)
    have hdisj2 : Disjoint s.offDiag ({a} ×ˢ s) := by
      simp only [disjoint_left, mem_offDiag, mem_product, mem_singleton]
      rintro p ⟨hu, _, _⟩ ⟨ha, _⟩
      exact has (ha ▸ hu)
    have hoff_sum :
        ∑ p ∈ (s.offDiag ∪ {a} ×ˢ s ∪ s ×ˢ {a}), #(A p.1 ∩ A p.2) =
          ∑ p ∈ s.offDiag, #(A p.1 ∩ A p.2) + 2 * ∑ b ∈ s, #(A a ∩ A b) := by
      rw [sum_union hdisj1, sum_union hdisj2, sum_product, sum_product]
      simp only [sum_singleton]
      have hcomm : ∑ x ∈ s, #(A x ∩ A a) = ∑ b ∈ s, #(A a ∩ A b) :=
        sum_congr rfl fun b _ ↦ by rw [inter_comm]
      rw [hcomm]
      omega
    rw [hoff_sum]
    omega

private lemma card_offDiag_eq_two_mul_choose {α : Type*} (S : Finset α) {m : ℕ}
    (hS : #S = 2 * m) :
    #S.offDiag = 2 * (#S).choose 2 := by
  rw [offDiag_card, Nat.choose_two_right, hS]
  have heven : 2 ∣ 2 * m * (2 * m - 1) := dvd_mul_of_dvd_left (dvd_mul_right 2 m) _
  rw [Nat.mul_div_cancel' heven]
  cases m with
  | zero => simp
  | succ k => rw [← Nat.mul_sub_one (2 * (k + 1)) (2 * (k + 1))]

private lemma exists_good_color_subset {n₁ n₂ r t : ℕ} (ht : 2 ≤ t) (hr : 1 ≤ r)
    {C : (completeBipartiteGraph (Fin n₁) (Fin n₂)).EdgeLabeling (Fin r)}
    (hn₁ : n₁ = k2tLeftSize r t)
    (hno_rain : ¬ HasOrientedRainbowBipartite C 2 t)
    (hno_mono : ¬ HasOrientedMonoBipartite C 2 t) :
    ∃ (c : Fin r) (S : Finset (Fin n₁)),
      #S = 6 * (t - 1) ∧
      ∀ i ∈ S,
        (n₂ : ℤ) - ((t : ℤ) - 1) * ((r : ℤ) + 1) ≤
          4 * ((t : ℤ) - 1) *
            (#(Finset.univ.filter fun k : Fin n₂ ↦ colAt C i k = c) : ℤ) := by
  let isGood : Fin n₁ → Fin r → Prop := fun i c ↦
    (n₂ : ℤ) - ((t : ℤ) - 1) * ((r : ℤ) + 1) ≤
      4 * ((t : ℤ) - 1) *
        (#(Finset.univ.filter fun k : Fin n₂ ↦ colAt C i k = c) : ℤ)
  let bad := Finset.univ.filter fun i : Fin n₁ ↦ ¬ ∃ c : Fin r, isGood i c
  let good := Finset.univ.filter fun i : Fin n₁ ↦ ∃ c : Fin r, isGood i c
  have hbad_le : #bad ≤ 1 := at_most_one_bad_left_vertex_int ht hr hno_rain hno_mono
  have hsum_part : #bad + #good = n₁ := by
    have hunion : bad ∪ good = Finset.univ := by
      ext i; simp only [bad, good, mem_union, mem_filter, mem_univ, true_and]
      by_cases h : ∃ c : Fin r, isGood i c <;> simp [h]
    have hdisj : Disjoint bad good := by simp [bad, good, disjoint_left]
    rw [← card_union_of_disjoint hdisj, hunion, card_univ, Fintype.card_fin]
  have hgood_ge : (6 * (t - 1) - 1) * r + 1 ≤ #good := by
    have hn1_eq : n₁ = (6 * (t - 1) - 1) * r + 2 := hn₁.trans (k2tLeftSize_def r t)
    omega
  let colorOf : Fin n₁ → Fin r := fun i ↦
    if h : ∃ c : Fin r, isGood i c then Classical.choose h else ⟨0, hr⟩
  have hcolor_spec {i : Fin n₁} (hi : i ∈ good) : isGood i (colorOf i) := by
    have hex : ∃ c : Fin r, isGood i c := (mem_filter.mp hi).2
    dsimp only [colorOf]; split_ifs; exact Classical.choose_spec ‹_›
  have hfiber_sum : ∑ c : Fin r, #(good.filter fun i ↦ colorOf i = c) = #good := by
    have hunion : good = (Finset.univ : Finset (Fin r)).biUnion
        (fun c ↦ good.filter fun i ↦ colorOf i = c) := by
      ext i; simp only [mem_biUnion, mem_univ, mem_filter, true_and]
      exact ⟨fun hi ↦ ⟨colorOf i, hi, rfl⟩, fun ⟨_, hi, _⟩ ↦ hi⟩
    have hpw : ((Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint
        (fun c ↦ good.filter fun i ↦ colorOf i = c) := by
      intro c₁ _ c₂ _ hne
      simp only [Function.onFun, disjoint_left]
      intro i hi₁ hi₂; exact hne ((mem_filter.mp hi₁).2.symm.trans (mem_filter.mp hi₂).2)
    conv_rhs => rw [hunion]
    exact (card_biUnion hpw).symm
  have hsum_lt : ∑ _c : Fin r, (6 * (t - 1) - 1) <
      ∑ c : Fin r, #(good.filter fun i ↦ colorOf i = c) := by
    rw [hfiber_sum, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]; omega
  obtain ⟨c, -, hc_lt⟩ := exists_lt_of_sum_lt hsum_lt
  obtain ⟨S, hS_sub, hS_card⟩ :=
    exists_subset_card_eq (show 6 * (t - 1) ≤ #(good.filter fun i ↦ colorOf i = c) by omega)
  refine ⟨c, S, hS_card, fun i hi ↦ ?_⟩
  have hi_filt := mem_filter.mp (hS_sub hi)
  have hgood_i := hcolor_spec hi_filt.1
  rwa [hi_filt.2] at hgood_i

/-- Oriented linear-in-`r` Gallai–Ramsey theorem for `K_{2, t}` (`t ≥ 2`, `r ≥ 1`): every
`Fin r`-edge-labeling of `completeBipartiteGraph (Fin (k2tLeftSize r t)) (Fin (k2tRightSize r t))`
contains an oriented rainbow `K_{2, t}` or an oriented monochromatic `K_{2, t}`. -/
theorem oriented_k2t_gallaiRamsey {r t : ℕ} (hr : 1 ≤ r) (ht : 2 ≤ t) :
    IsOrientedBipartiteGallaiRamsey (k2tLeftSize r t) (k2tRightSize r t) (Fin r) 2 t 2 t := by
  rw [isOrientedBipartiteGallaiRamsey_iff]
  intro C
  by_contra hnot
  rw [not_or] at hnot
  obtain ⟨hno_rain, hno_mono⟩ := hnot
  obtain ⟨c, S, hS_card, hS_deg⟩ :=
    exists_good_color_subset ht hr rfl hno_rain hno_mono
  let A : Fin (k2tLeftSize r t) → Finset (Fin (k2tRightSize r t)) := fun i ↦
    Finset.univ.filter fun k : Fin (k2tRightSize r t) ↦ colAt C i k = c
  have hinter_le {i j : Fin (k2tLeftSize r t)} (hij : i ≠ j) : #(A i ∩ A j) ≤ t - 1 := by
    by_contra! hgt
    obtain ⟨T, hT_sub, hT_card⟩ := exists_subset_card_eq (show t ≤ #(A i ∩ A j) by omega)
    apply hno_mono
    refine hasOrientedMonoBipartite_iff.mpr ⟨c, {i, j}, T, card_pair hij, hT_card, ?_⟩
    intro u hu v hv
    have hv_inter := mem_inter.mp (hT_sub hv)
    rcases mem_insert.mp hu with rfl | hu'
    · exact (mem_filter.mp hv_inter.1).2
    · rw [mem_singleton.mp hu']; exact (mem_filter.mp hv_inter.2).2
  have hbonf := two_mul_sum_card_le_two_mul_card_biUnion_add_offDiag S A
  have hbiUnion_le : #(S.biUnion A) ≤ k2tRightSize r t := by
    simpa only [Fintype.card_fin] using (S.biUnion A).card_le_univ
  have hoff_card : #S.offDiag = 2 * (6 * (t - 1)).choose 2 := by
    have hoff := card_offDiag_eq_two_mul_choose S (by omega : #S = 2 * (3 * (t - 1)))
    rwa [hS_card] at hoff
  have hoff_sum_le : ∑ p ∈ S.offDiag, #(A p.1 ∩ A p.2) ≤
      2 * (6 * (t - 1)).choose 2 * (t - 1) := by
    calc
      ∑ p ∈ S.offDiag, #(A p.1 ∩ A p.2)
          ≤ ∑ _p ∈ S.offDiag, (t - 1) :=
            sum_le_sum fun p hp ↦ hinter_le (mem_offDiag.mp hp).2.2
      _ = #S.offDiag * (t - 1) := by simp only [sum_const, smul_eq_mul]
      _ = 2 * (6 * (t - 1)).choose 2 * (t - 1) := by rw [hoff_card]
  have hbonf_z : 2 * ∑ i ∈ S, (#(A i) : ℤ) ≤
      2 * (k2tRightSize r t : ℤ) +
        2 * ((6 * (t - 1)).choose 2 : ℤ) * ((t : ℤ) - 1) := by
    have hnat : 2 * ∑ i ∈ S, #(A i) ≤
        2 * k2tRightSize r t + 2 * (6 * (t - 1)).choose 2 * (t - 1) := by omega
    have hcast : (2 * ∑ i ∈ S, #(A i) : ℤ) ≤
        ((2 * k2tRightSize r t + 2 * (6 * (t - 1)).choose 2 * (t - 1) : ℕ) : ℤ) := by
      exact_mod_cast hnat
    push_cast [show 1 ≤ t by omega] at hcast
    exact hcast
  have hlhs_z : 6 * ((t : ℤ) - 1) *
      ((k2tRightSize r t : ℤ) - ((t : ℤ) - 1) * ((r : ℤ) + 1)) ≤
      4 * ((t : ℤ) - 1) * ∑ i ∈ S, (#(A i) : ℤ) := by
    have hS_z : (#S : ℤ) = 6 * ((t : ℤ) - 1) := by
      have hS' : (#S : ℤ) = ((6 * (t - 1) : ℕ) : ℤ) := by exact_mod_cast hS_card
      push_cast [show 1 ≤ t by omega] at hS'; exact hS'
    calc
      6 * ((t : ℤ) - 1) * ((k2tRightSize r t : ℤ) - ((t : ℤ) - 1) * ((r : ℤ) + 1))
          = ∑ _i ∈ S, ((k2tRightSize r t : ℤ) - ((t : ℤ) - 1) * ((r : ℤ) + 1)) := by
            rw [sum_const, nsmul_eq_mul, hS_z]
      _ ≤ ∑ i ∈ S, 4 * ((t : ℤ) - 1) * (#(A i) : ℤ) := sum_le_sum fun i hi ↦ hS_deg i hi
      _ = 4 * ((t : ℤ) - 1) * ∑ i ∈ S, (#(A i) : ℤ) := by rw [← mul_sum]
  have hrhs_z : 4 * ((t : ℤ) - 1) * ∑ i ∈ S, (#(A i) : ℤ) ≤
      2 * ((t : ℤ) - 1) * (2 * (k2tRightSize r t : ℤ) +
        2 * ((6 * (t - 1)).choose 2 : ℤ) * ((t : ℤ) - 1)) := by
    calc
      4 * ((t : ℤ) - 1) * ∑ i ∈ S, (#(A i) : ℤ)
          = 2 * ((t : ℤ) - 1) * (2 * ∑ i ∈ S, (#(A i) : ℤ)) := by ring
      _ ≤ 2 * ((t : ℤ) - 1) * (2 * (k2tRightSize r t : ℤ) +
            2 * ((6 * (t - 1)).choose 2 : ℤ) * ((t : ℤ) - 1)) :=
          mul_le_mul_of_nonneg_left hbonf_z (by omega)
  have hn2_z : (k2tRightSize r t : ℤ) =
      2 * ((t : ℤ) - 1) * ((6 * (t - 1)).choose 2 : ℤ) +
        3 * ((t : ℤ) - 1) * ((r : ℤ) + 1) + 1 := by
    have hcast : (k2tRightSize r t : ℤ) =
        ((2 * (t - 1) * (6 * (t - 1)).choose 2 + 3 * (t - 1) * (r + 1) + 1 : ℕ) : ℤ) := by
      exact_mod_cast k2tRightSize_def r t
    push_cast [show 1 ≤ t by omega] at hcast
    exact hcast
  have hcomb := hlhs_z.trans hrhs_z
  rw [hn2_z] at hcomb
  have hid :
      6 * ((t : ℤ) - 1) *
        (2 * ((t : ℤ) - 1) * ((6 * (t - 1)).choose 2 : ℤ) +
          3 * ((t : ℤ) - 1) * ((r : ℤ) + 1) + 1 - ((t : ℤ) - 1) * ((r : ℤ) + 1)) -
        2 * ((t : ℤ) - 1) *
          (2 * (2 * ((t : ℤ) - 1) * ((6 * (t - 1)).choose 2 : ℤ) +
            3 * ((t : ℤ) - 1) * ((r : ℤ) + 1) + 1) +
            2 * ((6 * (t - 1)).choose 2 : ℤ) * ((t : ℤ) - 1)) =
      2 * ((t : ℤ) - 1) := by ring
  have ht_z : (2 : ℤ) ≤ (t : ℤ) := by exact_mod_cast ht
  linarith

/-- Unoriented linear-in-`r` Gallai–Ramsey theorem for `K_{2, t}` (`t ≥ 2`, `r ≥ 1`): every
`Fin r`-coloring of `completeBipartiteGraph (Fin (k2tLeftSize r t)) (Fin (k2tRightSize r t))`
contains either a rainbow copy or a monochromatic copy of
`completeBipartiteGraph (Fin 2) (Fin t)`. -/
theorem k2t_gallaiRamsey {r t : ℕ} (hr : 1 ≤ r) (ht : 2 ≤ t) :
    (completeBipartiteGraph (Fin (k2tLeftSize r t)) (Fin (k2tRightSize r t))).IsGallaiRamsey
      (Fin r) (completeBipartiteGraph (Fin 2) (Fin t))
      (completeBipartiteGraph (Fin 2) (Fin t)) :=
  (oriented_k2t_gallaiRamsey hr ht).isGallaiRamsey

end K2tGallaiRamsey

end Papers.arxiv_2410_07634
