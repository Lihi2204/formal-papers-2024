module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lele Liu, Yi-Zheng Fan, Yi Wang, Wenyan
   Wang, "On the Spread of Graph-Related Matrices", arXiv:2412.14789,
   https://arxiv.org/abs/2412.14789. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_14789.Preliminaries

/-!
# Vertex Set Partitions and Eigenvector Asymptotics for Extremal Connected Graphs

This module formalizes the vertex set partitions $S, L, B, C, T$ and the eigenvector and degree
estimates for connected maximizers of
$\lambda_1^{(\alpha)}(G) - \beta \cdot \lambda_n^{(\gamma)}(G)$ under standard Lean axioms,
covering Section 3.2 (lines 388–548) of Lele Liu, Yi-Zheng Fan, Yi Wang, and Wenyan Wang,
*On the Spread of Graph-Related Matrices* (`arXiv:2412.14789`):

1. **Vertex set partitions**:
   - `smallZFinset` ($S := \{v \in V : |z_v| < \varepsilon / \sqrt{n}\}$),
   - `largeZFinset` ($L := V \setminus S = \{v \in V : \varepsilon / \sqrt{n} \le |z_v|\}$),
   - `posLargeZFinset` ($B := \{v \in L : z_v > 0\}$) and `negLargeZFinset`
     ($C := \{v \in L : z_v < 0\}$), together with disjointness and $L = B \cup C$ for
     $\varepsilon > 0$,
   - `smallXFinset` ($T := \{v \in V : x_v < 1 / (2 \sqrt{n})\}$).
2. **Sublinear size of $L$ and existence of a small-degree vertex**:
   explicit $O(\sqrt{n})$ cardinality bound `card_largeZFinset_le_mul_sqrt` and asymptotic form
   `forall_pos_exists_card_largeZFinset_lt` ($|L| = o(n)$), neighbor-sum bound
   `abs_sum_neighborFinset_le_sqrt_largeZFinset_add`, and existence of at least one vertex of
   degree $o(n)$ (`exists_vertex_degree_lt`).
3. **Perron and minimal eigenvector entry bounds**:
   explicit and big-$O$ upper bounds $x_v < 1 / \sqrt{n} + O(n^{-3/2})$
   (`eigenvector_max_entry_lt`, `exists_const_eigenvector_max_entry_lt`), $O(1)$ bound on $|T|$
   (`card_smallXFinset_le_div`, `exists_card_smallXFinset_le`), $\Theta(n^{-1/2})$ bounds on $x_v$
   for vertices of linear degree (`eigenvector_max_bounds_of_degree_ge`,
   `exists_bounds_eigenvector_max_of_degree_ge`), and $o(n^{-1/2})$ bounds on $|z_v|$ for vertices
   of linear degree (`abs_eigenvector_min_lt_of_degree_ge`,
   `forall_pos_exists_abs_eigenvector_min_lt_of_degree_ge`).

## Main declarations

- **Vertex set partitions (`Papers.arxiv_2412_14789`)**:
  `smallZFinset`, `smallZFinset_def`, `mem_smallZFinset_iff`,
  `largeZFinset`, `largeZFinset_def`, `mem_largeZFinset_iff`,
  `disjoint_smallZFinset_largeZFinset`, `smallZFinset_union_largeZFinset`,
  `card_smallZFinset_add_card_largeZFinset`,
  `posLargeZFinset`, `posLargeZFinset_def`, `mem_posLargeZFinset_iff`, `le_of_mem_posLargeZFinset`,
  `negLargeZFinset`, `negLargeZFinset_def`, `mem_negLargeZFinset_iff`,
  `le_neg_of_mem_negLargeZFinset`, `disjoint_posLargeZFinset_negLargeZFinset`,
  `largeZFinset_eq_union`, `card_largeZFinset_eq_add`,
  `smallXFinset`, `smallXFinset_def`, `mem_smallXFinset_iff`, `le_of_not_mem_smallXFinset`.
- **Size of $L$ and small-degree vertex existence (`Papers.arxiv_2412_14789`)**:
  `card_largeZFinset_le_mul_sqrt`, `forall_pos_exists_card_largeZFinset_lt`,
  `abs_sum_neighborFinset_le_sqrt_largeZFinset_add`, `exists_vertex_degree_lt`.
- **Eigenvector estimates and size of $T$ (`Papers.arxiv_2412_14789`)**:
  `eigenvector_max_entry_lt`, `exists_const_eigenvector_max_entry_lt`,
  `card_smallXFinset_le_div`, `exists_card_smallXFinset_le`,
  `eigenvector_max_bounds_of_degree_ge`, `exists_bounds_eigenvector_max_of_degree_ge`,
  `abs_eigenvector_min_lt_of_degree_ge`,
  `forall_pos_exists_abs_eigenvector_min_lt_of_degree_ge`.

## Source correspondence

Corresponds to `On_the_spread_of_graph-related_matrices.tex`
(`arXiv:2412.14789`, Section 3.2, lines 388–548):
- Vertex sets $S, T, L, B, C$ (lines 390–399): `smallZFinset`, `largeZFinset`, `posLargeZFinset`,
  `negLargeZFinset`, `smallXFinset`, `largeZFinset_eq_union`, `card_largeZFinset_eq_add`.
- `\label{lem:size-L}`: `card_largeZFinset_le_mul_sqrt`, `forall_pos_exists_card_largeZFinset_lt`.
- `\label{lem:at-least-one-vertex-o(n)-for-Aalpha}`: `exists_vertex_degree_lt`.
- `\label{lem:x-bound-for-Aalpha}`: `eigenvector_max_entry_lt`,
  `exists_const_eigenvector_max_entry_lt`.
- `\label{lem:T-size-for-Aalpha}`: `card_smallXFinset_le_div`, `exists_card_smallXFinset_le`.
- `\label{lem:x-v-precise-value-for-Aalpha}`: `eigenvector_max_bounds_of_degree_ge`,
  `exists_bounds_eigenvector_max_of_degree_ge`.
- `\label{lem:z-v-precise-value-for-Aalpha}`: `abs_eigenvector_min_lt_of_degree_ge`,
  `forall_pos_exists_abs_eigenvector_min_lt_of_degree_ge`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2412_14789

/-! ### 1. Vertex Set Partitions ($S, L, B, C, T$) -/

section VertexPartitionsNoDecEq

variable {V : Type*} [Fintype V]

/-- The small-$z$ vertex subset $S := \{v \in V : |z_v| < \varepsilon / \sqrt{|V|}\}$. -/
noncomputable def smallZFinset (z : V → ℝ) (ε : ℝ) : Finset V :=
  Finset.univ.filter fun v ↦ |z v| < ε / Real.sqrt (Fintype.card V)

/-- Definitional expansion of `smallZFinset`. -/
theorem smallZFinset_def (z : V → ℝ) (ε : ℝ) :
    smallZFinset z ε = Finset.univ.filter fun v ↦ |z v| < ε / Real.sqrt (Fintype.card V) :=
  rfl

/-- Membership characterization for `smallZFinset`. -/
@[simp, grind =]
theorem mem_smallZFinset_iff {z : V → ℝ} {ε : ℝ} {v : V} :
    v ∈ smallZFinset z ε ↔ |z v| < ε / Real.sqrt (Fintype.card V) := by
  simp [smallZFinset]

/-- The small-$x$ vertex subset $T := \{v \in V : x_v < 1 / (2 \sqrt{|V|})\}$. -/
noncomputable def smallXFinset (x : V → ℝ) : Finset V :=
  Finset.univ.filter fun v ↦ x v < 1 / (2 * Real.sqrt (Fintype.card V))

/-- Definitional expansion of `smallXFinset`. -/
theorem smallXFinset_def (x : V → ℝ) :
    smallXFinset x = Finset.univ.filter fun v ↦ x v < 1 / (2 * Real.sqrt (Fintype.card V)) :=
  rfl

/-- Membership characterization for `smallXFinset`. -/
@[simp, grind =]
theorem mem_smallXFinset_iff {x : V → ℝ} {v : V} :
    v ∈ smallXFinset x ↔ x v < 1 / (2 * Real.sqrt (Fintype.card V)) := by
  simp [smallXFinset]

/-- Every vertex outside `smallXFinset x` satisfies `1 / (2 √|V|) ≤ x v`. -/
theorem le_of_not_mem_smallXFinset {x : V → ℝ} {v : V} (hv : v ∉ smallXFinset x) :
    1 / (2 * Real.sqrt (Fintype.card V)) ≤ x v :=
  not_lt.mp (hv ∘ mem_smallXFinset_iff.mpr)

end VertexPartitionsNoDecEq

section VertexPartitions

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The large-$z$ vertex subset
$L := V \setminus S = \{v \in V : \varepsilon / \sqrt{|V|} \le |z_v|\}$. -/
noncomputable def largeZFinset (z : V → ℝ) (ε : ℝ) : Finset V :=
  Finset.univ \ smallZFinset z ε

/-- Definitional expansion of `largeZFinset`. -/
theorem largeZFinset_def (z : V → ℝ) (ε : ℝ) :
    largeZFinset z ε = Finset.univ \ smallZFinset z ε :=
  rfl

/-- Membership characterization for `largeZFinset`. -/
@[simp, grind =]
theorem mem_largeZFinset_iff {z : V → ℝ} {ε : ℝ} {v : V} :
    v ∈ largeZFinset z ε ↔ ε / Real.sqrt (Fintype.card V) ≤ |z v| := by
  simp [largeZFinset]

/-- `smallZFinset z ε` and `largeZFinset z ε` are disjoint. -/
theorem disjoint_smallZFinset_largeZFinset (z : V → ℝ) (ε : ℝ) :
    Disjoint (smallZFinset z ε) (largeZFinset z ε) :=
  Finset.disjoint_sdiff

/-- `smallZFinset z ε` and `largeZFinset z ε` partition `Finset.univ`. -/
theorem smallZFinset_union_largeZFinset (z : V → ℝ) (ε : ℝ) :
    smallZFinset z ε ∪ largeZFinset z ε = Finset.univ :=
  Finset.union_sdiff_of_subset (Finset.subset_univ _)

/-- Cardinality identity `#S + #L = |V|`. -/
theorem card_smallZFinset_add_card_largeZFinset (z : V → ℝ) (ε : ℝ) :
    (smallZFinset z ε).card + (largeZFinset z ε).card = Fintype.card V := by
  rw [← Finset.card_union_of_disjoint (disjoint_smallZFinset_largeZFinset z ε),
    smallZFinset_union_largeZFinset, Finset.card_univ]

/-- The positive large-$z$ vertex subset $B := \{v \in L : 0 < z_v\}$. -/
noncomputable def posLargeZFinset (z : V → ℝ) (ε : ℝ) : Finset V :=
  (largeZFinset z ε).filter fun v ↦ 0 < z v

/-- Definitional expansion of `posLargeZFinset`. -/
theorem posLargeZFinset_def (z : V → ℝ) (ε : ℝ) :
    posLargeZFinset z ε = (largeZFinset z ε).filter fun v ↦ 0 < z v :=
  rfl

/-- Membership characterization for `posLargeZFinset`. -/
@[simp, grind =]
theorem mem_posLargeZFinset_iff {z : V → ℝ} {ε : ℝ} {v : V} :
    v ∈ posLargeZFinset z ε ↔ ε / Real.sqrt (Fintype.card V) ≤ |z v| ∧ 0 < z v := by
  simp [posLargeZFinset]

/-- Every vertex in `posLargeZFinset z ε` satisfies `ε / √|V| ≤ z v`. -/
theorem le_of_mem_posLargeZFinset {z : V → ℝ} {ε : ℝ} {v : V}
    (hv : v ∈ posLargeZFinset z ε) :
    ε / Real.sqrt (Fintype.card V) ≤ z v := by
  obtain ⟨h1, h2⟩ := mem_posLargeZFinset_iff.mp hv
  rwa [abs_of_pos h2] at h1

/-- The negative large-$z$ vertex subset $C := \{v \in L : z_v < 0\}$. -/
noncomputable def negLargeZFinset (z : V → ℝ) (ε : ℝ) : Finset V :=
  (largeZFinset z ε).filter fun v ↦ z v < 0

/-- Definitional expansion of `negLargeZFinset`. -/
theorem negLargeZFinset_def (z : V → ℝ) (ε : ℝ) :
    negLargeZFinset z ε = (largeZFinset z ε).filter fun v ↦ z v < 0 :=
  rfl

/-- Membership characterization for `negLargeZFinset`. -/
@[simp, grind =]
theorem mem_negLargeZFinset_iff {z : V → ℝ} {ε : ℝ} {v : V} :
    v ∈ negLargeZFinset z ε ↔ ε / Real.sqrt (Fintype.card V) ≤ |z v| ∧ z v < 0 := by
  simp [negLargeZFinset]

/-- Every vertex in `negLargeZFinset z ε` satisfies `ε / √|V| ≤ -z v`. -/
theorem le_neg_of_mem_negLargeZFinset {z : V → ℝ} {ε : ℝ} {v : V}
    (hv : v ∈ negLargeZFinset z ε) :
    ε / Real.sqrt (Fintype.card V) ≤ -z v := by
  obtain ⟨h1, h2⟩ := mem_negLargeZFinset_iff.mp hv
  rwa [abs_of_neg h2] at h1

/-- `posLargeZFinset z ε` and `negLargeZFinset z ε` are disjoint. -/
theorem disjoint_posLargeZFinset_negLargeZFinset (z : V → ℝ) (ε : ℝ) :
    Disjoint (posLargeZFinset z ε) (negLargeZFinset z ε) := by
  rw [Finset.disjoint_left]
  intro v hvB hvC
  linarith [(mem_posLargeZFinset_iff.mp hvB).2, (mem_negLargeZFinset_iff.mp hvC).2]

/-- For `0 < ε`, `largeZFinset z ε` decomposes as the union of `posLargeZFinset z ε` and
`negLargeZFinset z ε`. -/
theorem largeZFinset_eq_union (z : V → ℝ) {ε : ℝ} (hε : 0 < ε) :
    largeZFinset z ε = posLargeZFinset z ε ∪ negLargeZFinset z ε := by
  ext v
  have : Nonempty V := ⟨v⟩
  have hpos_card : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hpos_thr : 0 < ε / Real.sqrt (Fintype.card V) :=
    div_pos hε (Real.sqrt_pos.mpr hpos_card)
  simp only [Finset.mem_union, mem_largeZFinset_iff, mem_posLargeZFinset_iff,
    mem_negLargeZFinset_iff]
  refine ⟨fun hv ↦ ?_, fun h ↦ h.elim And.left And.left⟩
  have hzv_ne : z v ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hv
    linarith
  rcases lt_or_gt_of_ne hzv_ne with hneg | hpos
  · exact Or.inr ⟨hv, hneg⟩
  · exact Or.inl ⟨hv, hpos⟩

/-- For `0 < ε`, `#L = #B + #C`. -/
theorem card_largeZFinset_eq_add (z : V → ℝ) {ε : ℝ} (hε : 0 < ε) :
    (largeZFinset z ε).card = (posLargeZFinset z ε).card + (negLargeZFinset z ε).card := by
  rw [largeZFinset_eq_union z hε,
    Finset.card_union_of_disjoint (disjoint_posLargeZFinset_negLargeZFinset z ε)]

end VertexPartitions

/-! ### 2. Sublinear Size of $L$ and Existence of a Small-Degree Vertex -/

section SizeOfLAndSmallDegree

private lemma sq_sum_le_card_mul_sum_sq {V : Type*} (s : Finset V) (f : V → ℝ) :
    (∑ u ∈ s, f u) ^ 2 ≤ (s.card : ℝ) * ∑ u ∈ s, f u ^ 2 := by
  by_cases hs : s.card = 0
  · rw [Finset.card_eq_zero.mp hs]
    simp
  · have hpos : (0 : ℝ) < s.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)
    let m : ℝ := (∑ u ∈ s, f u) / (s.card : ℝ)
    have hm : m * (s.card : ℝ) = ∑ u ∈ s, f u := div_mul_cancel₀ _ hpos.ne'
    have hnn : 0 ≤ ∑ u ∈ s, (f u - m) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hexp :
        (s.card : ℝ) * (∑ u ∈ s, (f u - m) ^ 2) =
          (s.card : ℝ) * (∑ u ∈ s, f u ^ 2) - (∑ u ∈ s, f u) ^ 2 := by
      have hsum :
          (∑ u ∈ s, (f u - m) ^ 2) =
            (∑ u ∈ s, f u ^ 2) - 2 * m * (∑ u ∈ s, f u) + (s.card : ℝ) * m ^ 2 := by
        calc (∑ u ∈ s, (f u - m) ^ 2)
            = ∑ u ∈ s, (f u ^ 2 - 2 * m * f u + m ^ 2) :=
                Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = (∑ u ∈ s, (f u ^ 2 - 2 * m * f u)) + ∑ _u ∈ s, m ^ 2 := Finset.sum_add_distrib
          _ = (∑ u ∈ s, f u ^ 2) - (∑ u ∈ s, 2 * m * f u) + (s.card : ℝ) * m ^ 2 := by
                rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
          _ = (∑ u ∈ s, f u ^ 2) - 2 * m * (∑ u ∈ s, f u) + (s.card : ℝ) * m ^ 2 := by
                rw [← Finset.mul_sum]
      rw [hsum]
      calc (s.card : ℝ) * ((∑ u ∈ s, f u ^ 2) - 2 * m * (∑ u ∈ s, f u) + (s.card : ℝ) * m ^ 2)
          = (s.card : ℝ) * (∑ u ∈ s, f u ^ 2) -
              2 * (m * (s.card : ℝ)) * (∑ u ∈ s, f u) + (m * (s.card : ℝ)) ^ 2 := by ring
        _ = (s.card : ℝ) * (∑ u ∈ s, f u ^ 2) - (∑ u ∈ s, f u) ^ 2 := by
              rw [hm]; ring
    linarith [mul_nonneg hpos.le hnn]

private lemma sum_abs_le_sqrt_card_of_dotProduct_eq_one {V : Type*} [Fintype V] (s : Finset V)
    {z : V → ℝ} (hz1 : z ⬝ᵥ z = 1) :
    ∑ u ∈ s, |z u| ≤ Real.sqrt (s.card : ℝ) := by
  have hcs := sq_sum_le_card_mul_sum_sq s (fun u ↦ |z u|)
  have hsub : ∑ u ∈ s, |z u| ^ 2 ≤ 1 := by
    calc ∑ u ∈ s, |z u| ^ 2
        = ∑ u ∈ s, z u * z u := Finset.sum_congr rfl fun u _ ↦ by rw [sq_abs, sq]
      _ ≤ ∑ u : V, z u * z u :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
              fun u _ _ ↦ mul_self_nonneg (z u)
      _ = 1 := hz1
  have hsq : (∑ u ∈ s, |z u|) ^ 2 ≤ (s.card : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg s.card)
    linarith
  exact Real.le_sqrt_of_sq_le hsq

private lemma sum_ite_ne_eq_card_mul_sub_one {V : Type*} [DecidableEq V] (U : Finset V) :
    (∑ u ∈ U, ∑ v ∈ U, if u ≠ v then (1 : ℝ) else 0) = (U.card : ℝ) * ((U.card : ℝ) - 1) := by
  have hinner : ∀ u ∈ U, (∑ v ∈ U, if u ≠ v then (1 : ℝ) else 0) = (U.card : ℝ) - 1 := by
    intro u hu
    have hcard_pos : 1 ≤ U.card := Finset.card_pos.mpr ⟨u, hu⟩
    have herase :
        (∑ v ∈ U, if u ≠ v then (1 : ℝ) else 0) = ∑ _v ∈ U.erase u, (1 : ℝ) := by
      rw [← Finset.sum_filter]
      congr 1
      ext v
      simp [Finset.mem_erase, ne_comm, and_comm]
    rw [herase, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem hu,
      Nat.cast_sub hcard_pos, Nat.cast_one]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]

private lemma card_mul_sub_one_sub_lt_sum_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {α β γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hγ0 : 1 / 2 ≤ γ) (hγ1 : γ < 1) (hβγ0 : 0 < β * γ) (hβγ1 : β * γ ≤ 1)
    (hmax : IsConnectedMaximizer G α β γ) (U : Finset V) :
    (U.card : ℝ) * ((U.card : ℝ) - 1) -
        (3 - α + 2 * β) / (1 - α) * (Fintype.card V : ℝ) <
      ∑ u ∈ U, ∑ v ∈ U, if G.Adj u v then (1 : ℝ) else 0 := by
  have : Nonempty V := hmax.1.nonempty
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hsplit : ∀ u v : V,
      (if u ≠ v then (1 : ℝ) else 0) =
        (if G.Adj u v then 1 else 0) + (if u ≠ v ∧ ¬ G.Adj u v then 1 else 0) := fun u v ↦ by
    by_cases hadj : G.Adj u v
    · simp [hadj, G.ne_of_adj hadj]
    · by_cases hne : u = v <;> simp [hadj, hne]
  have hU_eq :
      (U.card : ℝ) * ((U.card : ℝ) - 1) =
        (∑ u ∈ U, ∑ v ∈ U, if G.Adj u v then (1 : ℝ) else 0) +
          ∑ u ∈ U, ∑ v ∈ U, if u ≠ v ∧ ¬ G.Adj u v then (1 : ℝ) else 0 := by
    rw [← sum_ite_ne_eq_card_mul_sub_one U]
    simp_rw [hsplit, Finset.sum_add_distrib]
  have huniv_adj :
      (∑ u : V, ∑ v : V, if G.Adj u v then (1 : ℝ) else 0) = 2 * (G.edgeFinset.card : ℝ) := by
    have hdeg : ∀ u : V, (∑ v : V, if G.Adj u v then (1 : ℝ) else 0) = (G.degree u : ℝ) :=
      fun u ↦ (G.degree_eq_sum_if_adj u).symm
    rw [Finset.sum_congr rfl fun u _ ↦ hdeg u]
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have huniv_eq :
      (Fintype.card V : ℝ) ^ 2 - (Fintype.card V : ℝ) =
        2 * (G.edgeFinset.card : ℝ) +
          ∑ u : V, ∑ v : V, if u ≠ v ∧ ¬ G.Adj u v then (1 : ℝ) else 0 := by
    have h1 := sum_ite_ne_eq_card_mul_sub_one (Finset.univ : Finset V)
    rw [Finset.card_univ] at h1
    simp_rw [hsplit, Finset.sum_add_distrib] at h1
    rw [huniv_adj] at h1
    linarith
  have hnonedge_le :
      (∑ u ∈ U, ∑ v ∈ U, if u ≠ v ∧ ¬ G.Adj u v then (1 : ℝ) else 0) ≤
        ∑ u : V, ∑ v : V, if u ≠ v ∧ ¬ G.Adj u v then (1 : ℝ) else 0 := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U) fun u _ _ ↦
      Finset.sum_nonneg fun v _ ↦ by positivity).trans ?_
    refine Finset.sum_le_sum fun u _ ↦ ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U) fun v _ _ ↦ by positivity
  have hedge := two_mul_card_edgeFinset_gt hα0 hα1 hγ0 hγ1 hβγ0 hβγ1 hmax
  linarith

private lemma card_subset_le_sqrt_mul_add_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {α β γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hγ0 : 1 / 2 ≤ γ) (hγ1 : γ < 1) (hβγ0 : 0 < β * γ) (hβγ1 : β * γ ≤ 1)
    (hmax : IsConnectedMaximizer G α β γ) {z : V → ℝ} (hz1 : z ⬝ᵥ z = 1)
    (hz_eig : G.convexAdjMatrix γ *ᵥ z = minAlphaEig G γ • z) {ε : ℝ} (hε : 0 < ε)
    (U : Finset V)
    (hU_sq : ∀ u ∈ U, ∀ v ∈ U, 4 * ε ^ 2 / (Fintype.card V : ℝ) ≤ (z u + z v) ^ 2) :
    (U.card : ℝ) ≤
      Real.sqrt ((3 - α + 2 * β) / (1 - α) + 1 / (β * (1 - γ) * ε ^ 2) + 1) *
        Real.sqrt (Fintype.card V) + 1 := by
  have : Nonempty V := hmax.1.nonempty
  let n : ℝ := (Fintype.card V : ℝ)
  have hn_ge_one : 1 ≤ n := Nat.one_le_cast.mpr Fintype.card_pos
  have hn_pos : 0 < n := by linarith
  have hγ_pos : 0 < γ := by linarith
  have hβ_pos : 0 < β := pos_of_mul_pos_left hβγ0 hγ_pos.le
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ1
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1
  have hquad :
      (1 - γ) * ((∑ u : V, ∑ v : V, if G.Adj u v then (z u + z v) ^ 2 else 0) / 2) ≤
        minAlphaEig G γ := by
    have heq : z ⬝ᵥ (G.convexAdjMatrix γ *ᵥ z) = minAlphaEig G γ := by
      rw [hz_eig, dotProduct_smul, smul_eq_mul, hz1, mul_one]
    rw [G.convexAdjMatrix_eq_add_signlessLapMatrix γ, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, SimpleGraph.dotProduct_mulVec_degMatrix, G.dotProduct_signlessLapMatrix_mulVec]
      at heq
    have hdeg_nn : 0 ≤ (2 * γ - 1) * ∑ u : V, (G.degree u : ℝ) * z u * z u := by
      refine mul_nonneg (by linarith) (Finset.sum_nonneg fun u _ ↦ ?_)
      rw [mul_assoc]
      exact mul_nonneg (Nat.cast_nonneg _) (mul_self_nonneg _)
    linarith
  have hsub_sum :
      (4 * ε ^ 2 / n) * (∑ u ∈ U, ∑ v ∈ U, if G.Adj u v then (1 : ℝ) else 0) ≤
        ∑ u : V, ∑ v : V, if G.Adj u v then (z u + z v) ^ 2 else 0 := by
    calc (4 * ε ^ 2 / n) * (∑ u ∈ U, ∑ v ∈ U, if G.Adj u v then (1 : ℝ) else 0)
        = ∑ u ∈ U, ∑ v ∈ U, if G.Adj u v then 4 * ε ^ 2 / n else 0 := by
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
            split_ifs <;> ring
      _ ≤ ∑ u ∈ U, ∑ v ∈ U, if G.Adj u v then (z u + z v) ^ 2 else 0 := by
            refine Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun v hv ↦ ?_
            split_ifs
            · exact hU_sq u hu v hv
            · exact le_rfl
      _ ≤ ∑ u : V, ∑ v : V, if G.Adj u v then (z u + z v) ^ 2 else 0 := by
            refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U) fun u _ _ ↦
              Finset.sum_nonneg fun v _ ↦ by split_ifs <;> positivity).trans ?_
            refine Finset.sum_le_sum fun u _ ↦ ?_
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U) fun v _ _ ↦ by
              split_ifs <;> positivity
  have hmin_lt := (maxAlphaEig_gt_and_minAlphaEig_bounds hα0 hα1 hγ0 hγ1 hβγ0 hβγ1 hmax).2.2
  have hadj_gt := card_mul_sub_one_sub_lt_sum_adj hα0 hα1 hγ0 hγ1 hβγ0 hβγ1 hmax U
  let Kα : ℝ := (3 - α + 2 * β) / (1 - α)
  have hKα_pos : 0 < Kα := div_pos (by linarith) h1α_pos
  have hcoef_pos : 0 < 2 * (1 - γ) * ε ^ 2 / n := by positivity
  have hineq1 :
      (2 * (1 - γ) * ε ^ 2 / n) * ((U.card : ℝ) * ((U.card : ℝ) - 1) - Kα * n) < 2 / β := by
    have h1 :
        (2 * (1 - γ) * ε ^ 2 / n) * ((U.card : ℝ) * ((U.card : ℝ) - 1) - Kα * n) <
          (2 * (1 - γ) * ε ^ 2 / n) * (∑ u ∈ U, ∑ v ∈ U, if G.Adj u v then (1 : ℝ) else 0) :=
      mul_lt_mul_of_pos_left hadj_gt hcoef_pos
    have h2 :
        (2 * (1 - γ) * ε ^ 2 / n) * (∑ u ∈ U, ∑ v ∈ U, if G.Adj u v then (1 : ℝ) else 0) ≤
          (1 - γ) * ((∑ u : V, ∑ v : V, if G.Adj u v then (z u + z v) ^ 2 else 0) / 2) := by
      have hm := mul_le_mul_of_nonneg_left hsub_sum (show 0 ≤ (1 - γ) / 2 by positivity)
      linarith [
        show ((1 - γ) / 2) * ((4 * ε ^ 2 / n) *
            ∑ u ∈ U, ∑ v ∈ U, if G.Adj u v then (1 : ℝ) else 0) =
          (2 * (1 - γ) * ε ^ 2 / n) *
            ∑ u ∈ U, ∑ v ∈ U, if G.Adj u v then (1 : ℝ) else 0 by ring,
        show ((1 - γ) / 2) * (∑ u : V, ∑ v : V, if G.Adj u v then (z u + z v) ^ 2 else 0) =
          (1 - γ) * ((∑ u : V, ∑ v : V, if G.Adj u v then (z u + z v) ^ 2 else 0) / 2) by ring]
    linarith
  let M : ℝ := Kα + 1 / (β * (1 - γ) * ε ^ 2)
  have hM_pos : 0 < M := by positivity
  have hineq2 : (U.card : ℝ) * ((U.card : ℝ) - 1) < M * n := by
    have hinv_pos : 0 < n / (2 * (1 - γ) * ε ^ 2) := by positivity
    have hm := mul_lt_mul_of_pos_right hineq1 hinv_pos
    have hlhs :
        (2 * (1 - γ) * ε ^ 2 / n) * ((U.card : ℝ) * ((U.card : ℝ) - 1) - Kα * n) *
            (n / (2 * (1 - γ) * ε ^ 2)) =
          (U.card : ℝ) * ((U.card : ℝ) - 1) - Kα * n := by
      field_simp
    have hrhs : (2 / β) * (n / (2 * (1 - γ) * ε ^ 2)) = 1 / (β * (1 - γ) * ε ^ 2) * n := by
      field_simp
    rw [hlhs, hrhs] at hm
    dsimp only [M]
    linarith
  have hsq_le : ((U.card : ℝ) - 1) ^ 2 ≤ (M + 1) * n := by
    have hu_nn : (0 : ℝ) ≤ U.card := Nat.cast_nonneg _
    nlinarith
  have hsqrt_le : (U.card : ℝ) - 1 ≤ Real.sqrt (M + 1) * Real.sqrt n := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.le_sqrt_of_sq_le hsq_le
  linarith

/-- Quantitative $O(\sqrt{n})$ upper bound on the large-$z$ subset `largeZFinset z ε` for any
connected maximizer `G` and unit eigenvector `z` of `minAlphaEig G γ`. -/
theorem card_largeZFinset_le_mul_sqrt {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {α β γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hγ0 : 1 / 2 ≤ γ) (hγ1 : γ < 1) (hβγ0 : 0 < β * γ) (hβγ1 : β * γ ≤ 1)
    (hmax : IsConnectedMaximizer G α β γ) {z : V → ℝ} (hz1 : z ⬝ᵥ z = 1)
    (hz_eig : G.convexAdjMatrix γ *ᵥ z = minAlphaEig G γ • z) {ε : ℝ} (hε : 0 < ε) :
    ((largeZFinset z ε).card : ℝ) ≤
      (2 * Real.sqrt ((3 - α + 2 * β) / (1 - α) + 1 / (β * (1 - γ) * ε ^ 2) + 1) + 2) *
        Real.sqrt (Fintype.card V) := by
  have : Nonempty V := hmax.1.nonempty
  have hn_ge_one : (1 : ℝ) ≤ Fintype.card V := Nat.one_le_cast.mpr Fintype.card_pos
  have hn_pos : (0 : ℝ) < Fintype.card V := by linarith
  have hsqrt_ge_one : 1 ≤ Real.sqrt (Fintype.card V) := by
    simpa using Real.sqrt_le_sqrt hn_ge_one
  have hsq_thr : (2 * (ε / Real.sqrt (Fintype.card V))) ^ 2 =
      4 * ε ^ 2 / (Fintype.card V : ℝ) := by
    rw [mul_pow, div_pow, Real.sq_sqrt hn_pos.le]
    ring
  have hB := card_subset_le_sqrt_mul_add_one hα0 hα1 hγ0 hγ1 hβγ0 hβγ1 hmax hz1 hz_eig hε
    (posLargeZFinset z ε) fun u hu v hv ↦ by
      have hu' := le_of_mem_posLargeZFinset hu
      have hv' := le_of_mem_posLargeZFinset hv
      have hthr_nn : 0 ≤ ε / Real.sqrt (Fintype.card V) := by positivity
      rw [← hsq_thr]
      nlinarith
  have hC := card_subset_le_sqrt_mul_add_one hα0 hα1 hγ0 hγ1 hβγ0 hβγ1 hmax hz1 hz_eig hε
    (negLargeZFinset z ε) fun u hu v hv ↦ by
      have hu' := le_neg_of_mem_negLargeZFinset hu
      have hv' := le_neg_of_mem_negLargeZFinset hv
      have hthr_nn : 0 ≤ ε / Real.sqrt (Fintype.card V) := by positivity
      rw [← hsq_thr]
      nlinarith
  have hadd :
      ((largeZFinset z ε).card : ℝ) =
        ((posLargeZFinset z ε).card : ℝ) + ((negLargeZFinset z ε).card : ℝ) := by
    exact_mod_cast card_largeZFinset_eq_add z hε
  linarith

/-- Sublinear size of the large-$z$ subset $L$: for fixed parameters in the extremal spread regime
and every $\varepsilon > 0$ and $\delta > 0$, $|L| < \delta n$ for all sufficiently large $n$. -/
theorem forall_pos_exists_card_largeZFinset_lt {α β γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hγ0 : 1 / 2 ≤ γ) (hγ1 : γ < 1) (hβγ0 : 0 < β * γ) (hβγ1 : β * γ ≤ 1)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
      ∀ (G : SimpleGraph V) [DecidableRel G.Adj], IsConnectedMaximizer G α β γ →
        ∀ z : V → ℝ, z ⬝ᵥ z = 1 → G.convexAdjMatrix γ *ᵥ z = minAlphaEig G γ • z →
          ((largeZFinset z ε).card : ℝ) < δ * (Fintype.card V : ℝ) := by
  let C_L : ℝ :=
    2 * Real.sqrt ((3 - α + 2 * β) / (1 - α) + 1 / (β * (1 - γ) * ε ^ 2) + 1) + 2
  have hC_pos : 0 < C_L := by
    dsimp only [C_L]
    linarith [Real.sqrt_nonneg ((3 - α + 2 * β) / (1 - α) + 1 / (β * (1 - γ) * ε ^ 2) + 1)]
  refine ⟨Nat.floor ((C_L / δ) ^ 2) + 1, fun {V} _ _ hN G _ hmax z hz1 hz_eig ↦ ?_⟩
  have hlt_n : (C_L / δ) ^ 2 < (Fintype.card V : ℝ) :=
    (Nat.lt_floor_add_one ((C_L / δ) ^ 2)).trans_le (by exact_mod_cast hN)
  have hn_pos : (0 : ℝ) < Fintype.card V := lt_of_le_of_lt (sq_nonneg _) hlt_n
  have hsqrt_lt : C_L / δ < Real.sqrt (Fintype.card V) := by
    have h1 := Real.sqrt_lt_sqrt (sq_nonneg _) hlt_n
    rwa [Real.sqrt_sq (div_pos hC_pos hδ).le] at h1
  have hmul_lt : C_L * Real.sqrt (Fintype.card V) < δ * (Fintype.card V : ℝ) := by
    have h1 : C_L < δ * Real.sqrt (Fintype.card V) := by
      linarith [(div_lt_iff₀ hδ).mp hsqrt_lt]
    have h2 := mul_lt_mul_of_pos_right h1 (Real.sqrt_pos.mpr hn_pos)
    rwa [mul_assoc, Real.mul_self_sqrt hn_pos.le] at h2
  exact (card_largeZFinset_le_mul_sqrt hα0 hα1 hγ0 hγ1 hβγ0 hβγ1 hmax hz1 hz_eig hε).trans_lt
    hmul_lt

/-- Cauchy–Schwarz and partition bound on the neighbor sum of a unit vector `z`:
`|(∑ u ∈ N(v), z u)| ≤ √(#L) + ε √|V|`. -/
theorem abs_sum_neighborFinset_le_sqrt_largeZFinset_add {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {z : V → ℝ} (hz1 : z ⬝ᵥ z = 1) {ε : ℝ}
    (hε : 0 ≤ ε) (v : V) :
    |∑ u ∈ G.neighborFinset v, z u| ≤
      Real.sqrt ((largeZFinset z ε).card : ℝ) + ε * Real.sqrt (Fintype.card V) := by
  let L := largeZFinset z ε
  let Nv := G.neighborFinset v
  have habs : |∑ u ∈ Nv, z u| ≤ ∑ u ∈ Nv, |z u| := Finset.abs_sum_le_sum_abs _ _
  have hpart : (∑ u ∈ Nv \ L, |z u|) + (∑ u ∈ Nv ∩ L, |z u|) = ∑ u ∈ Nv, |z u| := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter Nv L), Finset.sdiff_union_inter]
  have hL_part : ∑ u ∈ Nv ∩ L, |z u| ≤ Real.sqrt (L.card : ℝ) := by
    refine (sum_abs_le_sqrt_card_of_dotProduct_eq_one (Nv ∩ L) hz1).trans ?_
    exact Real.sqrt_le_sqrt (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right))
  have hS_part : ∑ u ∈ Nv \ L, |z u| ≤ ε * Real.sqrt (Fintype.card V) := by
    by_cases hn0 : Fintype.card V = 0
    · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hn0
      rw [Finset.eq_empty_of_isEmpty (Nv \ L), hn0]
      simp
    · have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      have hsqrt_pos : 0 < Real.sqrt (Fintype.card V) := Real.sqrt_pos.mpr hn_pos
      have hterm : ∀ u ∈ Nv \ L, |z u| ≤ ε / Real.sqrt (Fintype.card V) := fun u hu ↦ by
        have hnotL : u ∉ largeZFinset z ε := (Finset.mem_sdiff.mp hu).2
        rw [mem_largeZFinset_iff, not_le] at hnotL
        exact hnotL.le
      calc ∑ u ∈ Nv \ L, |z u|
          ≤ ∑ _u ∈ Nv \ L, ε / Real.sqrt (Fintype.card V) := Finset.sum_le_sum hterm
        _ = ((Nv \ L).card : ℝ) * (ε / Real.sqrt (Fintype.card V)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Fintype.card V : ℝ) * (ε / Real.sqrt (Fintype.card V)) :=
              mul_le_mul_of_nonneg_right
                (Nat.cast_le.mpr (Finset.card_le_univ _)) (div_nonneg hε hsqrt_pos.le)
        _ = ε * Real.sqrt (Fintype.card V) := by
              field_simp
              rw [Real.sq_sqrt hn_pos.le, mul_comm]
  linarith

private noncomputable def zBoundThreshold (α β γ c η : ℝ) : ℝ :=
  let ε : ℝ := γ * c * η / (4 * (1 - γ))
  let C_L : ℝ :=
    2 * Real.sqrt ((3 - α + 2 * β) / (1 - α) + 1 / (β * (1 - γ) * ε ^ 2) + 1) + 2
  max (4 / (β * γ * c)) ((C_L / ε ^ 2) ^ 2)

private lemma abs_eigenvector_min_lt_of_degree_ge_aux {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {α β γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hγ0 : 1 / 2 ≤ γ) (hγ1 : γ < 1) (hβγ0 : 0 < β * γ) (hβγ1 : β * γ ≤ 1)
    (hmax : IsConnectedMaximizer G α β γ) {c η : ℝ} (hc : 0 < c) (hη : 0 < η)
    (hn : zBoundThreshold α β γ c η < (Fintype.card V : ℝ))
    {z : V → ℝ} (hz1 : z ⬝ᵥ z = 1) (hz_eig : G.convexAdjMatrix γ *ᵥ z = minAlphaEig G γ • z)
    {v : V} (hdeg : c * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ)) :
    |z v| < η / Real.sqrt (Fintype.card V) := by
  by_contra hge
  push Not at hge
  have : Nonempty V := hmax.1.nonempty
  let n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hγ_pos : 0 < γ := by linarith
  have hβ_pos : 0 < β := pos_of_mul_pos_left hβγ0 hγ_pos.le
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ1
  let ε : ℝ := γ * c * η / (4 * (1 - γ))
  have hε_pos : 0 < ε := by positivity
  let C_L : ℝ :=
    2 * Real.sqrt ((3 - α + 2 * β) / (1 - α) + 1 / (β * (1 - γ) * ε ^ 2) + 1) + 2
  have hC_pos : 0 < C_L := by
    dsimp only [C_L]
    linarith [Real.sqrt_nonneg ((3 - α + 2 * β) / (1 - α) + 1 / (β * (1 - γ) * ε ^ 2) + 1)]
  have hn1 : 4 / (β * γ * c) < n := (le_max_left _ _).trans_lt hn
  have hn2 : (C_L / ε ^ 2) ^ 2 < n := (le_max_right _ _).trans_lt hn
  have hmin_lt := (maxAlphaEig_gt_and_minAlphaEig_bounds hα0 hα1 hγ0 hγ1 hβγ0 hβγ1 hmax).2.2
  have h2β_lt : 2 / β < (γ * c / 2) * n := by
    have hm := (div_lt_iff₀ (show 0 < β * γ * c by positivity)).mp hn1
    rw [div_lt_iff₀ hβ_pos]
    linarith
  have hdiff_gt : (γ * c / 2) * n < γ * (G.degree v : ℝ) - minAlphaEig G γ := by
    have hγd : γ * (c * n) ≤ γ * (G.degree v : ℝ) := mul_le_mul_of_nonneg_left hdeg hγ_pos.le
    linarith
  have hrow := convexAdjMatrix_eigenvector_eq hz_eig v
  have hrow_abs :
      (1 - γ) * |∑ u ∈ G.neighborFinset v, z u| =
        |γ * (G.degree v : ℝ) - minAlphaEig G γ| * |z v| := by
    have hsub : (1 - γ) * (∑ u ∈ G.neighborFinset v, z u) =
        -(γ * (G.degree v : ℝ) - minAlphaEig G γ) * z v := by linarith
    have hab := congrArg abs hsub
    rwa [abs_mul, abs_of_pos h1γ_pos, abs_mul, abs_neg] at hab
  have hzv_pos : 0 < η / Real.sqrt n := by positivity
  have hlhs_gt : 2 * ε * Real.sqrt n < |∑ u ∈ G.neighborFinset v, z u| := by
    have hprod :
        ((γ * c / 2) * n) * (η / Real.sqrt n) <
          |γ * (G.degree v : ℝ) - minAlphaEig G γ| * |z v| := by
      have hpos_lhs : 0 < (γ * c / 2) * n := by positivity
      rw [abs_of_pos (lt_trans hpos_lhs hdiff_gt)]
      nlinarith
    rw [← hrow_abs] at hprod
    have hsimp : ((γ * c / 2) * n) * (η / Real.sqrt n) = (1 - γ) * (2 * ε * Real.sqrt n) := by
      dsimp only [ε]
      field_simp
      rw [Real.sq_sqrt hn_pos.le]
      ring
    rw [hsimp] at hprod
    exact lt_of_mul_lt_mul_left hprod h1γ_pos.le
  have hL_le := card_largeZFinset_le_mul_sqrt hα0 hα1 hγ0 hγ1 hβγ0 hβγ1 hmax hz1 hz_eig hε_pos
  have hL_lt_sq : ((largeZFinset z ε).card : ℝ) < (ε * Real.sqrt n) ^ 2 := by
    have hsqrt_lt : C_L / ε ^ 2 < Real.sqrt n := by
      have h1 := Real.sqrt_lt_sqrt (sq_nonneg _) hn2
      rwa [Real.sqrt_sq (by positivity)] at h1
    have h1 : C_L < ε ^ 2 * Real.sqrt n := by
      linarith [(div_lt_iff₀ (show 0 < ε ^ 2 by positivity)).mp hsqrt_lt]
    have h2 := mul_lt_mul_of_pos_right h1 hsqrt_pos
    have hrhs : ε ^ 2 * Real.sqrt n * Real.sqrt n = (ε * Real.sqrt n) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hn_pos.le, mul_assoc, Real.mul_self_sqrt hn_pos.le]
    rw [hrhs] at h2
    exact hL_le.trans_lt h2
  have hsqrtL_le : Real.sqrt ((largeZFinset z ε).card : ℝ) ≤ ε * Real.sqrt n := by
    have h1 := Real.sqrt_le_sqrt hL_lt_sq.le
    rwa [Real.sqrt_sq (by positivity)] at h1
  have hnbr_le := abs_sum_neighborFinset_le_sqrt_largeZFinset_add G hz1 hε_pos.le v
  dsimp only [n] at hlhs_gt hsqrtL_le
  linarith

/-- Every connected maximizer `G` contains at least one vertex of degree $o(n)$: for any $c > 0$,
there exists $N_0$ such that for all $|V| \ge N_0$, some vertex $v \in V$ satisfies $d(v) < c n$. -/
theorem exists_vertex_degree_lt {α β γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hγ0 : 1 / 2 ≤ γ) (hγ1 : γ < 1) (hβγ0 : 0 < β * γ) (hβγ1 : β * γ ≤ 1)
    {c : ℝ} (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
      ∀ (G : SimpleGraph V) [DecidableRel G.Adj], IsConnectedMaximizer G α β γ →
        ∃ v : V, (G.degree v : ℝ) < c * (Fintype.card V : ℝ) := by
  refine ⟨Nat.floor (zBoundThreshold α β γ c 1) + 1, fun {V} _ _ hN G _ hmax ↦ ?_⟩
  by_contra hall
  push Not at hall
  have : Nonempty V := hmax.1.nonempty
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hn_gt : zBoundThreshold α β γ c 1 < (Fintype.card V : ℝ) :=
    (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hN)
  obtain ⟨z, hz1, hz_eig⟩ := (G.isSymm_convexAdjMatrix γ).exists_unit_eigenvector_minEigenvalue
  rw [← minAlphaEig_def] at hz_eig
  have hlt_sq : ∀ v : V, z v * z v < 1 / (Fintype.card V : ℝ) := fun v ↦ by
    have habs := abs_eigenvector_min_lt_of_degree_ge_aux hα0 hα1 hγ0 hγ1 hβγ0 hβγ1 hmax hc
      one_pos hn_gt hz1 hz_eig (hall v)
    have hmul := mul_self_lt_mul_self (abs_nonneg (z v)) habs
    rwa [abs_mul_abs_self, div_mul_div_comm, one_mul, Real.mul_self_sqrt hn_pos.le] at hmul
  have hsum_lt : ∑ v : V, z v * z v < ∑ _v : V, 1 / (Fintype.card V : ℝ) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun v _ ↦ hlt_sq v
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div_cancel hn_pos.ne'] at hsum_lt
  exact absurd hz1 hsum_lt.ne

end SizeOfLAndSmallDegree

/-! ### 3. Perron and Minimal Eigenvector Entry Bounds and Size of $T$ -/

section EigenvectorBounds

/-- Quantitative upper bound $x_v < \frac{1}{\sqrt{n}} + \frac{8 / (1 - \alpha)}{n \sqrt{n}}$ for
every nonnegative unit eigenvector `x` of `maxAlphaEig G α` when $n > 8 / (1 - \alpha)$. -/
theorem eigenvector_max_entry_lt {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {α β γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hγ0 : 1 / 2 ≤ γ) (hγ1 : γ < 1) (hβγ0 : 0 < β * γ) (hβγ1 : β * γ ≤ 1)
    (hmax : IsConnectedMaximizer G α β γ) (hn : 8 / (1 - α) < (Fintype.card V : ℝ))
    {x : V → ℝ} (hx_nn : ∀ u, 0 ≤ x u) (hx1 : x ⬝ᵥ x = 1)
    (hx_eig : G.convexAdjMatrix α *ᵥ x = maxAlphaEig G α • x) (v : V) :
    x v < 1 / Real.sqrt (Fintype.card V) +
      (8 / (1 - α)) / ((Fintype.card V : ℝ) * Real.sqrt (Fintype.card V)) := by
  have : Nonempty V := ⟨v⟩
  let n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1
  have h1αn_gt : 8 < (1 - α) * n := by
    have hm := (div_lt_iff₀ h1α_pos).mp hn
    linarith
  have hden_gt : (1 - α) * n / 2 < (1 - α) * n - 4 := by linarith
  have hden_pos : 0 < (1 - α) * n - 4 := by linarith
  have hd_lt : (G.degree v : ℝ) < n := Nat.cast_lt.mpr (G.degree_lt_card_verts v)
  have hd_le_sub : (G.degree v : ℝ) ≤ n - 1 := by
    have hle : G.degree v ≤ Fintype.card V - 1 := Nat.le_sub_one_of_lt (G.degree_lt_card_verts v)
    have hc : (G.degree v : ℝ) ≤ ((Fintype.card V - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hle
    rwa [Nat.cast_sub Fintype.card_pos, Nat.cast_one] at hc
  have hsum_le : ∑ u ∈ G.neighborFinset v, x u < Real.sqrt n := by
    have heq_abs : ∑ u ∈ G.neighborFinset v, x u = ∑ u ∈ G.neighborFinset v, |x u| :=
      Finset.sum_congr rfl fun u _ ↦ (abs_of_nonneg (hx_nn u)).symm
    rw [heq_abs]
    refine (sum_abs_le_sqrt_card_of_dotProduct_eq_one (G.neighborFinset v) hx1).trans_lt ?_
    rw [G.card_neighborFinset_eq_degree]
    exact Real.sqrt_lt_sqrt (Nat.cast_nonneg _) hd_lt
  have hmax_gt := (maxAlphaEig_gt_and_minAlphaEig_bounds hα0 hα1 hγ0 hγ1 hβγ0 hβγ1 hmax).1
  have hcoef_gt : (1 - α) * n - 4 < maxAlphaEig G α - α * (G.degree v : ℝ) := by
    have hαd : α * (G.degree v : ℝ) ≤ α * (n - 1) := mul_le_mul_of_nonneg_left hd_le_sub hα0
    dsimp only [n] at hαd ⊢
    linarith
  have hrow := convexAdjMatrix_eigenvector_eq hx_eig v
  have hmul_lt : ((1 - α) * n - 4) * x v < (1 - α) * Real.sqrt n := by
    have h1 : ((1 - α) * n - 4) * x v ≤ (maxAlphaEig G α - α * (G.degree v : ℝ)) * x v :=
      mul_le_mul_of_nonneg_right hcoef_gt.le (hx_nn v)
    have h2 : (maxAlphaEig G α - α * (G.degree v : ℝ)) * x v =
        (1 - α) * ∑ u ∈ G.neighborFinset v, x u := by linarith
    have h3 : (1 - α) * ∑ u ∈ G.neighborFinset v, x u < (1 - α) * Real.sqrt n :=
      mul_lt_mul_of_pos_left hsum_le h1α_pos
    linarith
  have hxv_lt : x v < (1 - α) * Real.sqrt n / ((1 - α) * n - 4) :=
    (lt_div_iff₀ hden_pos).mpr (by linarith)
  have hfrac_lt :
      (1 - α) * Real.sqrt n / ((1 - α) * n - 4) <
        1 / Real.sqrt n + (8 / (1 - α)) / (n * Real.sqrt n) := by
    have hdiff :
        (1 - α) * Real.sqrt n / ((1 - α) * n - 4) - 1 / Real.sqrt n =
          4 / (Real.sqrt n * ((1 - α) * n - 4)) := by
      field_simp
      rw [Real.sq_sqrt hn_pos.le]
      ring
    have h4_lt :
        4 / (Real.sqrt n * ((1 - α) * n - 4)) <
          4 / (Real.sqrt n * ((1 - α) * n / 2)) :=
      div_lt_div_of_pos_left (by norm_num) (by positivity)
        (mul_lt_mul_of_pos_left hden_gt hsqrt_pos)
    have hrhs_eq :
        4 / (Real.sqrt n * ((1 - α) * n / 2)) = (8 / (1 - α)) / (n * Real.sqrt n) := by
      field_simp
      ring
    linarith
  exact hxv_lt.trans hfrac_lt

/-- Asymptotic big-$O$ entrywise upper bound $x_v < \frac{1}{\sqrt{n}} + O(n^{-3/2})$ for every
nonnegative unit eigenvector `x` of `maxAlphaEig G α` on a connected maximizer `G`. -/
theorem exists_const_eigenvector_max_entry_lt {α β γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hγ0 : 1 / 2 ≤ γ) (hγ1 : γ < 1) (hβγ0 : 0 < β * γ) (hβγ1 : β * γ ≤ 1) :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
      ∀ (G : SimpleGraph V) [DecidableRel G.Adj], IsConnectedMaximizer G α β γ →
        ∀ x : V → ℝ, (∀ u, 0 ≤ x u) → x ⬝ᵥ x = 1 →
          G.convexAdjMatrix α *ᵥ x = maxAlphaEig G α • x →
            ∀ v : V, x v < 1 / Real.sqrt (Fintype.card V) +
              C / ((Fintype.card V : ℝ) * Real.sqrt (Fintype.card V)) := by
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1
  refine ⟨8 / (1 - α), by positivity, Nat.floor (8 / (1 - α)) + 1,
    fun {V} _ _ hN G _ hmax x hx_nn hx1 hx_eig v ↦ ?_⟩
  have hn : 8 / (1 - α) < (Fintype.card V : ℝ) :=
    (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hN)
  exact eigenvector_max_entry_lt hα0 hα1 hγ0 hγ1 hβγ0 hβγ1 hmax hn hx_nn hx1 hx_eig v

/-- Explicit uniform $O(1)$ upper bound `#T ≤ 32 / (1 - α)` on `smallXFinset x` for every
connected maximizer `G` and nonnegative unit eigenvector `x` of `maxAlphaEig G α`. -/
theorem card_smallXFinset_le_div {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {α β γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hγ0 : 1 / 2 ≤ γ) (hγ1 : γ < 1) (hβγ0 : 0 < β * γ) (hβγ1 : β * γ ≤ 1)
    (hmax : IsConnectedMaximizer G α β γ) {x : V → ℝ} (hx_nn : ∀ u, 0 ≤ x u)
    (hx1 : x ⬝ᵥ x = 1) (hx_eig : G.convexAdjMatrix α *ᵥ x = maxAlphaEig G α • x) :
    ((smallXFinset x).card : ℝ) ≤ 32 / (1 - α) := by
  have : Nonempty V := hmax.1.nonempty
  let n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1
  let C : ℝ := 8 / (1 - α)
  have hC_pos : 0 < C := by positivity
  by_cases hn : C < n
  · let T := smallXFinset x
    have hsplit : 1 = (∑ u ∈ T, x u ^ 2) + ∑ u ∈ Finset.univ \ T, x u ^ 2 := by
      have h1 :
          (∑ u ∈ Finset.univ \ T, x u ^ 2) + (∑ u ∈ T, x u ^ 2) = ∑ u : V, x u ^ 2 :=
        Finset.sum_sdiff (s₁ := T) (s₂ := Finset.univ) (Finset.subset_univ T)
          (f := fun u ↦ x u ^ 2)
      have h2 : ∑ u : V, x u ^ 2 = 1 := by
        rw [← hx1, dotProduct]
        exact Finset.sum_congr rfl fun _ _ ↦ sq _
      linarith
    have hT_sum : ∑ u ∈ T, x u ^ 2 ≤ (T.card : ℝ) / (4 * n) := by
      have hterm : ∀ u ∈ T, x u ^ 2 ≤ 1 / (4 * n) := fun u hu ↦ by
        have hlt := mem_smallXFinset_iff.mp hu
        have hsq : x u ^ 2 ≤ (1 / (2 * Real.sqrt n)) ^ 2 := by
          nlinarith [hx_nn u]
        have hrhs : (1 / (2 * Real.sqrt n)) ^ 2 = 1 / (4 * n) := by
          rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hn_pos.le]
          ring
        linarith
      calc ∑ u ∈ T, x u ^ 2
          ≤ ∑ _u ∈ T, 1 / (4 * n) := Finset.sum_le_sum hterm
        _ = (T.card : ℝ) / (4 * n) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hcompl_card : ((Finset.univ \ T).card : ℝ) = n - (T.card : ℝ) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ,
        Nat.cast_sub (Finset.card_le_univ T)]
    have hcompl_sum :
        ∑ u ∈ Finset.univ \ T, x u ^ 2 ≤ 1 - (T.card : ℝ) / n + 3 * C / n := by
      have hCn_lt : C / n < 1 := (div_lt_one hn_pos).mpr hn
      have hCn_pos : 0 < C / n := div_pos hC_pos hn_pos
      have hterm : ∀ u ∈ Finset.univ \ T, x u ^ 2 ≤ 1 / n + 3 * C / n ^ 2 := fun u _ ↦ by
        have hxu_lt := eigenvector_max_entry_lt hα0 hα1 hγ0 hγ1 hβγ0 hβγ1 hmax hn hx_nn hx1
          hx_eig u
        have hrew :
            1 / Real.sqrt n + C / (n * Real.sqrt n) = (1 + C / n) / Real.sqrt n := by
          field_simp
        dsimp only [C, n] at hrew
        rw [hrew] at hxu_lt
        have hsq1 : x u ^ 2 ≤ ((1 + C / n) / Real.sqrt n) ^ 2 := by
          have hpos_r : 0 < (1 + C / n) / Real.sqrt n := by positivity
          nlinarith [hx_nn u]
        have hsq2 : ((1 + C / n) / Real.sqrt n) ^ 2 = (1 + C / n) ^ 2 / n := by
          rw [div_pow, Real.sq_sqrt hn_pos.le]
        have hsq3 : (1 + C / n) ^ 2 < 1 + 3 * (C / n) := by nlinarith
        have hsq4 : (1 + C / n) ^ 2 / n ≤ 1 / n + 3 * C / n ^ 2 := by
          have hdiv := div_le_div_of_nonneg_right hsq3.le hn_pos.le
          have hr : (1 + 3 * (C / n)) / n = 1 / n + 3 * C / n ^ 2 := by field_simp
          rwa [hr] at hdiv
        linarith
      calc ∑ u ∈ Finset.univ \ T, x u ^ 2
          ≤ ∑ _u ∈ Finset.univ \ T, (1 / n + 3 * C / n ^ 2) := Finset.sum_le_sum hterm
        _ = (n - (T.card : ℝ)) * (1 / n + 3 * C / n ^ 2) := by
              rw [Finset.sum_const, nsmul_eq_mul, hcompl_card]
        _ ≤ (n - (T.card : ℝ)) * (1 / n) + n * (3 * C / n ^ 2) := by
              have hT_nn : (0 : ℝ) ≤ T.card := Nat.cast_nonneg _
              have h3_pos : 0 ≤ 3 * C / n ^ 2 := by positivity
              nlinarith
        _ = 1 - (T.card : ℝ) / n + 3 * C / n := by field_simp
    have hcomb : 1 ≤ (T.card : ℝ) / (4 * n) + (1 - (T.card : ℝ) / n + 3 * C / n) := by linarith
    have hmul : 4 * n ≤ 4 * n - 3 * (T.card : ℝ) + 12 * C := by
      have hm := mul_le_mul_of_nonneg_left hcomb (show 0 ≤ 4 * n by positivity)
      have hr :
          4 * n * ((T.card : ℝ) / (4 * n) + (1 - (T.card : ℝ) / n + 3 * C / n)) =
            4 * n - 3 * (T.card : ℝ) + 12 * C := by
        field_simp
        ring
      linarith
    have h4C : 4 * C = 32 / (1 - α) := by
      dsimp only [C]
      ring
    linarith
  · push Not at hn
    have hcard_le : ((smallXFinset x).card : ℝ) ≤ n :=
      Nat.cast_le.mpr (Finset.card_le_univ _)
    have hC_lt : C ≤ 32 / (1 - α) := by
      dsimp only [C]
      exact div_le_div_of_nonneg_right (by norm_num) h1α_pos.le
    linarith

/-- Uniform $O(1)$ bound on `#(smallXFinset x)`: there exist $K, N_0 \in \mathbb{N}$ such that
$|T| \le K$ for every connected maximizer of order at least $N_0$ and every nonnegative unit
eigenvector `x` of `maxAlphaEig G α`. -/
theorem exists_card_smallXFinset_le {α β γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hγ0 : 1 / 2 ≤ γ) (hγ1 : γ < 1) (hβγ0 : 0 < β * γ) (hβγ1 : β * γ ≤ 1) :
    ∃ K : ℕ, ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
      ∀ (G : SimpleGraph V) [DecidableRel G.Adj], IsConnectedMaximizer G α β γ →
        ∀ x : V → ℝ, (∀ u, 0 ≤ x u) → x ⬝ᵥ x = 1 →
          G.convexAdjMatrix α *ᵥ x = maxAlphaEig G α • x →
            (smallXFinset x).card ≤ K := by
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1
  refine ⟨Nat.floor (32 / (1 - α)), 0, fun {V} _ _ _ G _ hmax x hx_nn hx1 hx_eig ↦ ?_⟩
  exact Nat.le_floor (card_smallXFinset_le_div hα0 hα1 hγ0 hγ1 hβγ0 hβγ1 hmax hx_nn hx1 hx_eig)

/-- Quantitative $\Theta(n^{-1/2})$ two-sided bounds on `x v` at any vertex `v` of degree at least
`c * n` on a connected maximizer `G`. -/
theorem eigenvector_max_bounds_of_degree_ge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {α β γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hγ0 : 1 / 2 ≤ γ) (hγ1 : γ < 1) (hβγ0 : 0 < β * γ) (hβγ1 : β * γ ≤ 1)
    (hmax : IsConnectedMaximizer G α β γ) {c : ℝ} (hc : 0 < c)
    (hn : max (8 / (1 - α)) (64 / ((1 - α) * c)) < (Fintype.card V : ℝ))
    {x : V → ℝ} (hx_nn : ∀ u, 0 ≤ x u) (hx1 : x ⬝ᵥ x = 1)
    (hx_eig : G.convexAdjMatrix α *ᵥ x = maxAlphaEig G α • x) {v : V}
    (hdeg : c * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ)) :
    ((1 - α) * c / 4) / Real.sqrt (Fintype.card V) ≤ x v ∧
      x v ≤ 2 / Real.sqrt (Fintype.card V) := by
  have : Nonempty V := ⟨v⟩
  let n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1
  have hn1 : 8 / (1 - α) < n := (le_max_left _ _).trans_lt hn
  have hn2 : 64 / ((1 - α) * c) < n := (le_max_right _ _).trans_lt hn
  refine ⟨?_, ?_⟩
  · let T := smallXFinset x
    let Nv := G.neighborFinset v
    have hcard_sdiff : (G.degree v : ℝ) - (T.card : ℝ) ≤ ((Nv \ T).card : ℝ) := by
      have hnat : G.degree v ≤ (Nv \ T).card + T.card := by
        rw [← G.card_neighborFinset_eq_degree]
        have h1 : Nv.card = (Nv ∩ T).card + (Nv \ T).card :=
          (Finset.card_inter_add_card_sdiff Nv T).symm
        have h2 : (Nv ∩ T).card ≤ T.card := Finset.card_le_card Finset.inter_subset_right
        dsimp only [Nv] at h1 h2 ⊢
        omega
      have hreal : (G.degree v : ℝ) ≤ ((Nv \ T).card : ℝ) + (T.card : ℝ) := by
        exact_mod_cast hnat
      linarith
    have hT_le := card_smallXFinset_le_div hα0 hα1 hγ0 hγ1 hβγ0 hβγ1 hmax hx_nn hx1 hx_eig
    have h32_le : 32 / (1 - α) ≤ (c / 2) * n := by
      have hm := (div_lt_iff₀ (show 0 < (1 - α) * c by positivity)).mp hn2
      rw [div_le_iff₀ h1α_pos]
      linarith
    have hsdiff_ge : (c / 2) * n ≤ ((Nv \ T).card : ℝ) := by
      dsimp only [T, n] at hcard_sdiff h32_le ⊢
      linarith
    have hsum_ge : ((c / 2) * n) / (2 * Real.sqrt n) ≤ ∑ u ∈ Nv, x u := by
      calc ((c / 2) * n) / (2 * Real.sqrt n)
          = ((c / 2) * n) * (1 / (2 * Real.sqrt n)) := by ring
        _ ≤ ((Nv \ T).card : ℝ) * (1 / (2 * Real.sqrt n)) :=
              mul_le_mul_of_nonneg_right hsdiff_ge (by positivity)
        _ = ∑ _u ∈ Nv \ T, 1 / (2 * Real.sqrt n) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ u ∈ Nv \ T, x u :=
              Finset.sum_le_sum fun u hu ↦ le_of_not_mem_smallXFinset (Finset.mem_sdiff.mp hu).2
        _ ≤ ∑ u ∈ Nv, x u :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun u _ _ ↦ hx_nn u
    have hmax_lt_n : maxAlphaEig G α < n := by
      refine (maxAlphaEig_le_maxDegree G hα0 hα1.le).trans_lt ?_
      exact Nat.cast_lt.mpr G.maxDegree_lt_card_verts
    have hrow := convexAdjMatrix_eigenvector_eq hx_eig v
    have hlhs_le : (maxAlphaEig G α - α * (G.degree v : ℝ)) * x v ≤ n * x v := by
      refine mul_le_mul_of_nonneg_right ?_ (hx_nn v)
      have hαd_nn : 0 ≤ α * (G.degree v : ℝ) := mul_nonneg hα0 (Nat.cast_nonneg _)
      linarith
    have hrhs_le : (1 - α) * (((c / 2) * n) / (2 * Real.sqrt n)) ≤ x v * n := by
      have h1 := mul_le_mul_of_nonneg_left hsum_ge h1α_pos.le
      dsimp only [Nv] at h1
      linarith
    have hdiv :
        ((1 - α) * c / 4) / Real.sqrt n * n =
          (1 - α) * (((c / 2) * n) / (2 * Real.sqrt n)) := by
      field_simp
      ring
    rw [← hdiv] at hrhs_le
    exact le_of_mul_le_mul_right hrhs_le hn_pos
  · have hlt := eigenvector_max_entry_lt hα0 hα1 hγ0 hγ1 hβγ0 hβγ1 hmax hn1 hx_nn hx1 hx_eig v
    have hterm_lt :
        (8 / (1 - α)) / (n * Real.sqrt n) < 1 / Real.sqrt n := by
      have hdiv_lt : (8 / (1 - α)) / n < 1 := (div_lt_one hn_pos).mpr hn1
      have hrew : (8 / (1 - α)) / (n * Real.sqrt n) = ((8 / (1 - α)) / n) / Real.sqrt n := by
        field_simp
      rw [hrew]
      exact div_lt_div_of_pos_right hdiv_lt hsqrt_pos
    have h2 : 1 / Real.sqrt n + 1 / Real.sqrt n = 2 / Real.sqrt n := by ring
    dsimp only [n] at hterm_lt h2
    linarith

/-- For any $c > 0$, there exist $c_1, c_2 > 0$ and $N_0 \in \mathbb{N}$ such that every vertex $v$
with $d(v) \ge c n$ on a connected maximizer of order $n \ge N_0$ satisfies
$c_1 / \sqrt{n} \le x_v \le c_2 / \sqrt{n}$. -/
theorem exists_bounds_eigenvector_max_of_degree_ge {α β γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hγ0 : 1 / 2 ≤ γ) (hγ1 : γ < 1) (hβγ0 : 0 < β * γ) (hβγ1 : β * γ ≤ 1)
    {c : ℝ} (hc : 0 < c) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∃ N₀ : ℕ,
      ∀ {V : Type*} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
        ∀ (G : SimpleGraph V) [DecidableRel G.Adj], IsConnectedMaximizer G α β γ →
          ∀ x : V → ℝ, (∀ u, 0 ≤ x u) → x ⬝ᵥ x = 1 →
            G.convexAdjMatrix α *ᵥ x = maxAlphaEig G α • x →
              ∀ v : V, c * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ) →
                c₁ / Real.sqrt (Fintype.card V) ≤ x v ∧
                  x v ≤ c₂ / Real.sqrt (Fintype.card V) := by
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1
  refine ⟨(1 - α) * c / 4, by positivity, 2, by positivity,
    Nat.floor (max (8 / (1 - α)) (64 / ((1 - α) * c))) + 1,
    fun {V} _ _ hN G _ hmax x hx_nn hx1 hx_eig v hdeg ↦ ?_⟩
  have hn : max (8 / (1 - α)) (64 / ((1 - α) * c)) < (Fintype.card V : ℝ) :=
    (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hN)
  exact eigenvector_max_bounds_of_degree_ge hα0 hα1 hγ0 hγ1 hβγ0 hβγ1 hmax hc hn hx_nn hx1 hx_eig
    hdeg

/-- Quantitative finite-$n$ form of $|z_v| = o(n^{-1/2})$ for vertices of degree at least $c n$ on
a connected maximizer `G`. -/
theorem abs_eigenvector_min_lt_of_degree_ge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {α β γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hγ0 : 1 / 2 ≤ γ) (hγ1 : γ < 1) (hβγ0 : 0 < β * γ) (hβγ1 : β * γ ≤ 1)
    (hmax : IsConnectedMaximizer G α β γ) {c η : ℝ} (hc : 0 < c) (hη : 0 < η)
    (hn :
      max (4 / (β * γ * c))
        (((2 * Real.sqrt ((3 - α + 2 * β) / (1 - α) +
            1 / (β * (1 - γ) * (γ * c * η / (4 * (1 - γ))) ^ 2) + 1) + 2) /
          (γ * c * η / (4 * (1 - γ))) ^ 2) ^ 2) < (Fintype.card V : ℝ))
    {z : V → ℝ} (hz1 : z ⬝ᵥ z = 1) (hz_eig : G.convexAdjMatrix γ *ᵥ z = minAlphaEig G γ • z)
    {v : V} (hdeg : c * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ)) :
    |z v| < η / Real.sqrt (Fintype.card V) :=
  abs_eigenvector_min_lt_of_degree_ge_aux hα0 hα1 hγ0 hγ1 hβγ0 hβγ1 hmax hc hη hn hz1 hz_eig hdeg

/-- For every $c > 0$ and $\eta > 0$, there exists $N_0 \in \mathbb{N}$ such that every vertex $v$
with $d(v) \ge c n$ on a connected maximizer of order $n \ge N_0$ satisfies
$|z_v| < \eta / \sqrt{n}$ for every unit eigenvector `z` of `minAlphaEig G γ`. -/
theorem forall_pos_exists_abs_eigenvector_min_lt_of_degree_ge {α β γ : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) (hγ0 : 1 / 2 ≤ γ) (hγ1 : γ < 1) (hβγ0 : 0 < β * γ) (hβγ1 : β * γ ≤ 1)
    {c η : ℝ} (hc : 0 < c) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
      ∀ (G : SimpleGraph V) [DecidableRel G.Adj], IsConnectedMaximizer G α β γ →
        ∀ z : V → ℝ, z ⬝ᵥ z = 1 → G.convexAdjMatrix γ *ᵥ z = minAlphaEig G γ • z →
          ∀ v : V, c * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ) →
            |z v| < η / Real.sqrt (Fintype.card V) := by
  refine ⟨Nat.floor (zBoundThreshold α β γ c η) + 1,
    fun {V} _ _ hN G _ hmax z hz1 hz_eig v hdeg ↦ ?_⟩
  have hn : zBoundThreshold α β γ c η < (Fintype.card V : ℝ) :=
    (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hN)
  exact abs_eigenvector_min_lt_of_degree_ge_aux hα0 hα1 hγ0 hγ1 hβγ0 hβγ1 hmax hc hη hn hz1
    hz_eig hdeg

end EigenvectorBounds

end Papers.arxiv_2412_14789
