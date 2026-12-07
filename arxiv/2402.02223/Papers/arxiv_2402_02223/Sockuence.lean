module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Dudek, Jarosław Grytczuk, Andrzej
   Ruciński, "Largest bipartite sub-matchings of a random ordered matching or a problem with
   socks", arXiv:2402.02223v1, https://arxiv.org/abs/2402.02223. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_02223.Defs

/-!
# Sockuences, Sock Numbers, Bipartite Sub-Matchings, and Pairwise Edge Patterns

Prefix crossing sets `crossingEdges`, sockuence `sockuence`, average sockuence `avgSockuence`,
sock number `sockNumber`, bipartite sub-matchings, pairwise edge pattern trichotomy (alignment,
nesting, crossing), alignment-freeness equivalence, and equality of `sockNumber` with the maximum
bipartite sub-matching size for Andrzej Dudek, Jarosław Grytczuk, and Andrzej Ruciński,
*Largest bipartite sub-matchings of a random ordered matching or a problem with socks*
(`arXiv:2402.02223v2`, `main.tex`).

## Main declarations

- `Papers.arxiv_2402_02223.OrderedMatching.prefixFinset`,
  `Papers.arxiv_2402_02223.OrderedMatching.crossingEdges`,
  `Papers.arxiv_2402_02223.OrderedMatching.sockuence`,
  `Papers.arxiv_2402_02223.OrderedMatching.avgSockuence`,
  `Papers.arxiv_2402_02223.OrderedMatching.sockNumber`: crossing edge set `M_k`, sockuence
  `x_k(M)`, average sockuence `\bar X^{(r)}(M)`, and sock number `y(M) = max_k x_k(M)`.
- `Papers.arxiv_2402_02223.OrderedMatching.IsBipartiteSubmatching`,
  `Papers.arxiv_2402_02223.OrderedMatching.IsAlignment`,
  `Papers.arxiv_2402_02223.OrderedMatching.IsNesting`,
  `Papers.arxiv_2402_02223.OrderedMatching.IsCrossing`,
  `Papers.arxiv_2402_02223.OrderedMatching.pattern_trichotomy`,
  `Papers.arxiv_2402_02223.OrderedMatching.isBipartiteSubmatching_iff_no_alignment`,
  `Papers.arxiv_2402_02223.OrderedMatching.sockNumber_eq_max_bipartiteSubmatching`: bipartite
  sub-matchings for `r = 2`, alignment-freeness equivalence, and duality with `sockNumber`.

## Source correspondence

- `main.tex`:
  - Section 1 (`lines 323–362`): `x_k(M)`, `M_k`, `\bar X^{(r)}`, `y(M)`, bipartite
    sub-matchings, patterns `AABB`/`ABBA`/`ABAB`, and equality `y(M) = max |S|`.
  - Section 2 (`line 503`): deterministic upper bound `x_k^{(r)} ≤ min { k, (rn - k)(r - 1) }`.
  - Section 3 (`line 555`): characterization `y(M) = n ↔ M` is bipartite.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_02223

open Finset

namespace OrderedMatching

/-! ### 1. Prefix Finsets, Crossing Edges, Sockuences, and Sock Numbers -/

section Sockuence

/-- The initial prefix `{i : Fin N | (i : ℕ) < k}` of cardinality `min k N`. -/
@[expose] def prefixFinset (N k : ℕ) : Finset (Fin N) :=
  Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < k)

lemma prefixFinset_def (N k : ℕ) :
    prefixFinset N k = Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < k) := rfl

@[simp, grind =]
lemma mem_prefixFinset {N k : ℕ} {i : Fin N} : i ∈ prefixFinset N k ↔ (i : ℕ) < k := by
  simp [prefixFinset_def]

@[simp]
lemma prefixFinset_zero (N : ℕ) : prefixFinset N 0 = ∅ := by
  ext i; simp

lemma prefixFinset_eq_univ_of_le {N k : ℕ} (hk : N ≤ k) : prefixFinset N k = Finset.univ := by
  ext i; simp [Nat.lt_of_lt_of_le i.isLt hk]

lemma card_prefixFinset (N k : ℕ) : #(prefixFinset N k) = min k N := by
  have hbij : #(prefixFinset N k) = Fintype.card (Fin (min k N)) := by
    refine Finset.card_bij
      (fun i hi ↦ (⟨i.1, lt_min (mem_prefixFinset.mp hi) i.isLt⟩ : Fin (min k N)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun j _ ↦ ⟨⟨j.1, lt_of_lt_of_le j.isLt (min_le_right _ _)⟩,
        mem_prefixFinset.mpr (lt_of_lt_of_le j.isLt (min_le_left _ _)), rfl⟩)
  rw [hbij, Fintype.card_fin]

/-- The set `M_k` of edges of `M` intersecting both `[k]` and `[r * n] \ [k]`. -/
@[expose] def crossingEdges {r n : ℕ} (M : OrderedMatching r n) (k : ℕ) :
    Finset (Finset (Fin (r * n))) :=
  M.parts.filter fun e ↦
    (e ∩ prefixFinset (r * n) k).Nonempty ∧ (e \ prefixFinset (r * n) k).Nonempty

lemma crossingEdges_def {r n : ℕ} (M : OrderedMatching r n) (k : ℕ) :
    M.crossingEdges k = M.parts.filter fun e ↦
      (e ∩ prefixFinset (r * n) k).Nonempty ∧ (e \ prefixFinset (r * n) k).Nonempty := rfl

@[simp, grind =]
lemma mem_crossingEdges_iff {r n : ℕ} {M : OrderedMatching r n} {k : ℕ}
    {e : Finset (Fin (r * n))} :
    e ∈ M.crossingEdges k ↔
      e ∈ M.parts ∧ (e ∩ prefixFinset (r * n) k).Nonempty ∧
        (e \ prefixFinset (r * n) k).Nonempty :=
  Finset.mem_filter

theorem mem_crossingEdges_iff_card_inter {r n : ℕ} {M : OrderedMatching r n} {k : ℕ}
    {e : Finset (Fin (r * n))} :
    e ∈ M.crossingEdges k ↔
      e ∈ M.parts ∧ 0 < #(e ∩ prefixFinset (r * n) k) ∧
        #(e ∩ prefixFinset (r * n) k) < r := by
  rw [mem_crossingEdges_iff]
  refine and_congr_right fun he ↦ ?_
  have hcard : #e = r := M.card_part e he
  have hsplit : #(e ∩ prefixFinset (r * n) k) + #(e \ prefixFinset (r * n) k) = r := by
    rw [Finset.card_inter_add_card_sdiff, hcard]
  rw [← Finset.card_pos, ← Finset.card_pos]
  omega

/-- The **`k`-th entry `x_k(M)` of the sockuence** of `M`: the number of socks on the floor
after `k` socks have been drawn, namely `∑ e ∈ M.crossingEdges k, #(e ∩ [k])`. -/
@[expose] def sockuence {r n : ℕ} (M : OrderedMatching r n) (k : ℕ) : ℕ :=
  ∑ e ∈ M.crossingEdges k, #(e ∩ prefixFinset (r * n) k)

lemma sockuence_def {r n : ℕ} (M : OrderedMatching r n) (k : ℕ) :
    M.sockuence k = ∑ e ∈ M.crossingEdges k, #(e ∩ prefixFinset (r * n) k) := rfl

@[simp]
theorem sockuence_zero {r n : ℕ} (M : OrderedMatching r n) : M.sockuence 0 = 0 := by
  simp [sockuence_def, crossingEdges_def]

/-- The sockuence vanishes for prefixes of length `k ≥ r * n`. -/
theorem sockuence_eq_zero_of_le {r n k : ℕ} (M : OrderedMatching r n) (hk : r * n ≤ k) :
    M.sockuence k = 0 := by
  have hemp : M.crossingEdges k = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    rcases mem_crossingEdges_iff.mp he with ⟨_, _, ⟨x, hx⟩⟩
    rw [prefixFinset_eq_univ_of_le hk] at hx; simp at hx
  simp [sockuence_def, hemp]

/-- Exact complement formula: `x_k(M) = min k (r * n) - r * #{e ∈ M.parts | e ⊆ [k]}`. -/
theorem sockuence_eq_sub_mul_card_subset {r n : ℕ} (M : OrderedMatching r n) (k : ℕ) :
    M.sockuence k = min k (r * n) - r * #(M.parts.filter (· ⊆ prefixFinset (r * n) k)) := by
  have hsum_all : ∑ e ∈ M.parts, #(e ∩ prefixFinset (r * n) k) = min k (r * n) := by
    have hdisj : (M.parts : Set (Finset (Fin (r * n)))).PairwiseDisjoint
        (fun e ↦ e ∩ prefixFinset (r * n) k) := fun e₁ he₁ e₂ he₂ hne ↦
      (M.toFinpartition.disjoint he₁ he₂ hne).mono Finset.inter_subset_left
        Finset.inter_subset_left
    rw [← Finset.card_biUnion hdisj]
    have hbi : M.parts.biUnion (fun e ↦ e ∩ prefixFinset (r * n) k) = prefixFinset (r * n) k := by
      ext x; simp only [Finset.mem_biUnion, Finset.mem_inter]
      refine ⟨fun ⟨_, _, _, hx⟩ ↦ hx, fun hx ↦ ?_⟩
      obtain ⟨e, he, hxe⟩ := M.toFinpartition.exists_mem (Finset.mem_univ x)
      exact ⟨e, he, hxe, hx⟩
    rw [hbi, card_prefixFinset]
  have hsplit := Finset.sum_filter_add_sum_filter_not M.parts (fun e ↦ e ⊆ prefixFinset (r * n) k)
    (fun e ↦ #(e ∩ prefixFinset (r * n) k))
  have hsub : ∑ e ∈ M.parts.filter (· ⊆ prefixFinset (r * n) k),
      #(e ∩ prefixFinset (r * n) k) =
      r * #(M.parts.filter (· ⊆ prefixFinset (r * n) k)) := by
    rw [Finset.sum_congr rfl fun e he ↦ ?_, Finset.sum_const, smul_eq_mul, mul_comm]
    rcases Finset.mem_filter.mp he with ⟨heM, heSub⟩
    rw [Finset.inter_eq_left.mpr heSub, M.card_part e heM]
  have hrest : ∑ e ∈ M.parts.filter (fun e ↦ ¬ e ⊆ prefixFinset (r * n) k),
      #(e ∩ prefixFinset (r * n) k) = M.sockuence k := by
    rw [sockuence_def]
    have hsub2 : M.crossingEdges k ⊆ M.parts.filter (fun e ↦ ¬ e ⊆ prefixFinset (r * n) k) := by
      intro e he
      rcases mem_crossingEdges_iff.mp he with ⟨heM, _, ⟨x, hx⟩⟩
      rcases Finset.mem_sdiff.mp hx with ⟨hxe, hxk⟩
      exact Finset.mem_filter.mpr ⟨heM, fun hsub ↦ hxk (hsub hxe)⟩
    symm
    refine Finset.sum_subset hsub2 fun e he hnot ↦ ?_
    rcases Finset.mem_filter.mp he with ⟨heM, hnotsub⟩
    by_cases hne : (e ∩ prefixFinset (r * n) k).Nonempty
    · exfalso; apply hnot; rw [mem_crossingEdges_iff]; refine ⟨heM, hne, ?_⟩
      obtain ⟨x, hx⟩ := Finset.not_subset.mp hnotsub; exact ⟨x, Finset.mem_sdiff.mpr hx⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
  omega

/-- Deterministic upper bound `x_k(M) ≤ min k ((r * n - k) * (r - 1))`. -/
theorem sockuence_le_min {r n : ℕ} (M : OrderedMatching r n) (hr : 1 ≤ r) (k : ℕ) :
    M.sockuence k ≤ min k ((r * n - k) * (r - 1)) := by
  refine le_min ?_ ?_
  · rw [sockuence_eq_sub_mul_card_subset]; exact (Nat.sub_le _ _).trans (min_le_left _ _)
  · by_cases hk : r * n ≤ k
    · rw [M.sockuence_eq_zero_of_le hk]; exact Nat.zero_le _
    · have hle : M.sockuence k ≤ #(M.crossingEdges k) * (r - 1) := by
        calc M.sockuence k
            = ∑ e ∈ M.crossingEdges k, #(e ∩ prefixFinset (r * n) k) := rfl
          _ ≤ ∑ _e ∈ M.crossingEdges k, (r - 1) := Finset.sum_le_sum fun e he ↦ by
              have hc := (mem_crossingEdges_iff_card_inter.mp he).2.2; omega
          _ = #(M.crossingEdges k) * (r - 1) := by rw [Finset.sum_const, smul_eq_mul]
      have hcard_cross : #(M.crossingEdges k) ≤ r * n - k := by
        have hdisj : (M.crossingEdges k : Set (Finset (Fin (r * n)))).PairwiseDisjoint
            (fun e ↦ e \ prefixFinset (r * n) k) := fun e₁ he₁ e₂ he₂ hne ↦
          (M.toFinpartition.disjoint (mem_crossingEdges_iff.mp he₁).1
            (mem_crossingEdges_iff.mp he₂).1 hne).mono Finset.sdiff_subset Finset.sdiff_subset
        have hone : #(M.crossingEdges k) ≤
            #((M.crossingEdges k).biUnion (fun e ↦ e \ prefixFinset (r * n) k)) := by
          rw [Finset.card_biUnion hdisj]
          calc #(M.crossingEdges k) = ∑ _e ∈ M.crossingEdges k, 1 := by simp
            _ ≤ ∑ e ∈ M.crossingEdges k, #(e \ prefixFinset (r * n) k) :=
                Finset.sum_le_sum fun e he ↦
                  Finset.card_pos.mpr (mem_crossingEdges_iff.mp he).2.2
        have hsub : (M.crossingEdges k).biUnion (fun e ↦ e \ prefixFinset (r * n) k) ⊆
            Finset.univ \ prefixFinset (r * n) k := by
          intro x hx; rcases Finset.mem_biUnion.mp hx with ⟨e, _, hxe⟩
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hxe).2⟩
        have hcompl : #(Finset.univ \ prefixFinset (r * n) k) = r * n - k := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin, card_prefixFinset, min_eq_left (by omega)]
        exact hone.trans ((Finset.card_le_card hsub).trans_eq hcompl)
      exact hle.trans (Nat.mul_le_mul_right _ hcard_cross)

/-- For `r = 2`, `x_k(M)` equals the number `#(M.crossingEdges k)` of crossing edges. -/
theorem sockuence_two_eq_card_crossingEdges {n : ℕ} (M : OrderedMatching 2 n) (k : ℕ) :
    M.sockuence k = #(M.crossingEdges k) := by
  have h1 : ∀ e ∈ M.crossingEdges k, #(e ∩ prefixFinset (2 * n) k) = 1 := fun e he ↦ by
    have hc := mem_crossingEdges_iff_card_inter.mp he; omega
  rw [sockuence_def, Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]

/-- The average sockuence `X̄^{(r)}(M) = (1 / (r * n)) ∑_{k=1}^{rn} x_k(M)`. -/
@[expose] noncomputable def avgSockuence {r n : ℕ} (M : OrderedMatching r n) : ℝ :=
  (∑ k ∈ Finset.Icc 1 (r * n), (M.sockuence k : ℝ)) / ((r * n : ℕ) : ℝ)

lemma avgSockuence_def {r n : ℕ} (M : OrderedMatching r n) :
    M.avgSockuence = (∑ k ∈ Finset.Icc 1 (r * n), (M.sockuence k : ℝ)) / ((r * n : ℕ) : ℝ) :=
  rfl

/-- The **sock number `y(M)`**: the maximum value of the sockuence `(x_k(M))_{k=1}^{rn}`. -/
@[expose] def sockNumber {r n : ℕ} (M : OrderedMatching r n) : ℕ :=
  (Finset.Icc 1 (r * n)).sup M.sockuence

lemma sockNumber_def {r n : ℕ} (M : OrderedMatching r n) :
    M.sockNumber = (Finset.Icc 1 (r * n)).sup M.sockuence := rfl

/-- Every sockuence entry is at most the sock number `M.sockNumber`. -/
theorem sockuence_le_sockNumber {r n : ℕ} (M : OrderedMatching r n) (k : ℕ) :
    M.sockuence k ≤ M.sockNumber := by
  by_cases hk1 : 1 ≤ k
  · by_cases hk2 : k ≤ r * n
    · exact Finset.le_sup (Finset.mem_Icc.mpr ⟨hk1, hk2⟩)
    · rw [M.sockuence_eq_zero_of_le (by omega)]; exact Nat.zero_le _
  · have hk0 : k = 0 := by omega
    subst hk0; simp

/-- When `1 ≤ r * n`, the sock number is attained at some `k ∈ Icc 1 (r * n)`. -/
theorem exists_sockuence_eq_sockNumber {r n : ℕ} (M : OrderedMatching r n) (hrn : 1 ≤ r * n) :
    ∃ k ∈ Finset.Icc 1 (r * n), M.sockuence k = M.sockNumber := by
  obtain ⟨k, hk, hkeq⟩ :=
    Finset.exists_mem_eq_sup _ ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hrn⟩⟩ M.sockuence
  exact ⟨k, hk, hkeq.symm⟩

/-- Upper bound `y(M) ≤ (r - 1) * n` for `1 ≤ r`. -/
theorem sockNumber_le_mul {r n : ℕ} (M : OrderedMatching r n) (hr : 1 ≤ r) :
    M.sockNumber ≤ (r - 1) * n := by
  refine Finset.sup_le fun k _ ↦ ?_
  calc M.sockuence k = ∑ e ∈ M.crossingEdges k, #(e ∩ prefixFinset (r * n) k) := rfl
    _ ≤ ∑ _e ∈ M.crossingEdges k, (r - 1) := Finset.sum_le_sum fun e he ↦ by
        have := (mem_crossingEdges_iff_card_inter.mp he).2.2; omega
    _ = #(M.crossingEdges k) * (r - 1) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ #M.parts * (r - 1) :=
        Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.filter_subset _ _))
    _ = (r - 1) * n := by rw [M.card_parts hr, mul_comm]

/-- Lower bound `1 ≤ y(M)` whenever `2 ≤ r` and `1 ≤ n`. -/
theorem one_le_sockNumber {r n : ℕ} (M : OrderedMatching r n) (hr : 2 ≤ r) (hn : 1 ≤ n) :
    1 ≤ M.sockNumber := by
  have h1 : 1 ≤ r * n := by nlinarith
  have hsub : M.parts.filter (· ⊆ prefixFinset (r * n) 1) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he; rcases Finset.mem_filter.mp he with ⟨heM, heSub⟩
    have hc := Finset.card_le_card heSub
    rw [M.card_part e heM, card_prefixFinset, min_eq_left h1] at hc; omega
  have hx1 : M.sockuence 1 = 1 := by
    rw [sockuence_eq_sub_mul_card_subset, min_eq_left h1, hsub, Finset.card_empty, mul_zero,
      Nat.sub_zero]
  exact hx1 ▸ M.sockuence_le_sockNumber 1

end Sockuence

/-! ### 2. Bipartite Sub-Matchings and Pairwise Edge Patterns (`r = 2`) -/

section BipartiteAndPatterns

variable {n : ℕ}

/-- A sub-matching `S ⊆ M.parts` is **bipartite** if every left endpoint of an edge in `S`
strictly precedes every right endpoint of an edge in `S`. -/
@[expose] def IsBipartiteSubmatching (M : OrderedMatching 2 n)
    (S : Finset (Finset (Fin (2 * n)))) : Prop :=
  S ⊆ M.parts ∧
    ∀ e₁ ∈ S, ∀ e₂ ∈ S, ∀ a ∈ e₁, ∀ b ∈ e₂, a < M.partner a → M.partner b < b → a < b

lemma isBipartiteSubmatching_def (M : OrderedMatching 2 n) (S : Finset (Finset (Fin (2 * n)))) :
    M.IsBipartiteSubmatching S = (S ⊆ M.parts ∧
      ∀ e₁ ∈ S, ∀ e₂ ∈ S, ∀ a ∈ e₁, ∀ b ∈ e₂, a < M.partner a → M.partner b < b → a < b) :=
  rfl

instance instDecidablePredIsBipartiteSubmatching (M : OrderedMatching 2 n) :
    DecidablePred M.IsBipartiteSubmatching := fun S ↦
  inferInstanceAs (Decidable (S ⊆ M.parts ∧
    ∀ e₁ ∈ S, ∀ e₂ ∈ S, ∀ a ∈ e₁, ∀ b ∈ e₂, a < M.partner a → M.partner b < b → a < b))

/-- Two edges `e₁, e₂` of an ordered `2`-matching form an **alignment** (`AABB`) if all vertices
of one strictly precede all vertices of the other. -/
@[expose] def IsAlignment (e₁ e₂ : Finset (Fin (2 * n))) : Prop :=
  (∀ x ∈ e₁, ∀ y ∈ e₂, x < y) ∨ (∀ x ∈ e₂, ∀ y ∈ e₁, x < y)

lemma isAlignment_iff (e₁ e₂ : Finset (Fin (2 * n))) :
    IsAlignment e₁ e₂ ↔ (∀ x ∈ e₁, ∀ y ∈ e₂, x < y) ∨ (∀ x ∈ e₂, ∀ y ∈ e₁, x < y) :=
  Iff.rfl

/-- Two edges `e₁, e₂` form a **nesting** (`ABBA`) if the span of one strictly contains the other.
-/
@[expose] def IsNesting (e₁ e₂ : Finset (Fin (2 * n))) : Prop :=
  ∃ h₁ : e₁.Nonempty, ∃ h₂ : e₂.Nonempty,
    (e₁.min' h₁ < e₂.min' h₂ ∧ e₂.max' h₂ < e₁.max' h₁) ∨
      (e₂.min' h₂ < e₁.min' h₁ ∧ e₁.max' h₁ < e₂.max' h₂)

lemma isNesting_iff (e₁ e₂ : Finset (Fin (2 * n))) :
    IsNesting e₁ e₂ ↔ ∃ h₁ : e₁.Nonempty, ∃ h₂ : e₂.Nonempty,
      (e₁.min' h₁ < e₂.min' h₂ ∧ e₂.max' h₂ < e₁.max' h₁) ∨
        (e₂.min' h₂ < e₁.min' h₁ ∧ e₁.max' h₁ < e₂.max' h₂) :=
  Iff.rfl

/-- Two edges `e₁, e₂` form a **crossing** (`ABAB`) if their endpoints alternate strictly. -/
@[expose] def IsCrossing (e₁ e₂ : Finset (Fin (2 * n))) : Prop :=
  ∃ h₁ : e₁.Nonempty, ∃ h₂ : e₂.Nonempty,
    (e₁.min' h₁ < e₂.min' h₂ ∧ e₂.min' h₂ < e₁.max' h₁ ∧ e₁.max' h₁ < e₂.max' h₂) ∨
      (e₂.min' h₂ < e₁.min' h₁ ∧ e₁.min' h₁ < e₂.max' h₂ ∧ e₂.max' h₂ < e₁.max' h₁)

lemma isCrossing_iff (e₁ e₂ : Finset (Fin (2 * n))) :
    IsCrossing e₁ e₂ ↔ ∃ h₁ : e₁.Nonempty, ∃ h₂ : e₂.Nonempty,
      (e₁.min' h₁ < e₂.min' h₂ ∧ e₂.min' h₂ < e₁.max' h₁ ∧ e₁.max' h₁ < e₂.max' h₂) ∨
        (e₂.min' h₂ < e₁.min' h₁ ∧ e₁.min' h₁ < e₂.max' h₂ ∧ e₂.max' h₂ < e₁.max' h₁) :=
  Iff.rfl

private lemma min_pair_of_lt {N : ℕ} {a b : Fin N} (hab : a ≤ b)
    (h : ({a, b} : Finset (Fin N)).Nonempty) : ({a, b} : Finset (Fin N)).min' h = a := by
  rw [Finset.min'_eq_iff]
  refine ⟨by simp, fun y hy ↦ ?_⟩
  rcases Finset.mem_insert.mp hy with rfl | hy'
  · exact le_rfl
  · rw [Finset.mem_singleton.mp hy']; exact hab

private lemma max_pair_of_lt {N : ℕ} {a b : Fin N} (hab : a ≤ b)
    (h : ({a, b} : Finset (Fin N)).Nonempty) : ({a, b} : Finset (Fin N)).max' h = b := by
  rw [Finset.max'_eq_iff]
  refine ⟨by simp, fun y hy ↦ ?_⟩
  rcases Finset.mem_insert.mp hy with rfl | hy'
  · exact hab
  · rw [Finset.mem_singleton.mp hy']

lemma min_max_pair_of_partner {M : OrderedMatching 2 n} {e : Finset (Fin (2 * n))}
    (he : e ∈ M.parts) :
    ∃ a b : Fin (2 * n), a < b ∧ e = {a, b} ∧ M.partner a = b ∧ M.partner b = a ∧
      (∀ h : e.Nonempty, e.min' h = a ∧ e.max' h = b) := by
  obtain ⟨x, hx⟩ := M.mem_parts_two_iff.mp he
  rcases lt_or_gt_of_ne (M.partner_ne x).symm with hlt | hgt
  · refine ⟨x, M.partner x, hlt, hx, rfl, M.partner_partner x, fun h ↦ ?_⟩
    subst hx
    exact ⟨min_pair_of_lt hlt.le h, max_pair_of_lt hlt.le h⟩
  · refine ⟨M.partner x, x, hgt, ?_, M.partner_partner x, rfl, fun h ↦ ?_⟩
    · rw [hx, Finset.pair_comm]
    · have hp : e = {M.partner x, x} := by rw [hx, Finset.pair_comm]
      subst hp
      exact ⟨min_pair_of_lt hgt.le h, max_pair_of_lt hgt.le h⟩

/-- Any two distinct edges of an ordered `2`-matching form an alignment, a nesting, or a
crossing (mutually exclusively). -/
theorem pattern_trichotomy {M : OrderedMatching 2 n} {e₁ e₂ : Finset (Fin (2 * n))}
    (he₁ : e₁ ∈ M.parts) (he₂ : e₂ ∈ M.parts) (hne : e₁ ≠ e₂) :
    (IsAlignment e₁ e₂ ∨ IsNesting e₁ e₂ ∨ IsCrossing e₁ e₂) ∧
      ¬ (IsAlignment e₁ e₂ ∧ IsNesting e₁ e₂) ∧
      ¬ (IsAlignment e₁ e₂ ∧ IsCrossing e₁ e₂) ∧
      ¬ (IsNesting e₁ e₂ ∧ IsCrossing e₁ e₂) := by
  obtain ⟨a₁, b₁, hab₁, rfl, _, _, hmm₁⟩ := min_max_pair_of_partner he₁
  obtain ⟨a₂, b₂, hab₂, rfl, _, _, hmm₂⟩ := min_max_pair_of_partner he₂
  have hdisj := M.toFinpartition.disjoint he₁ he₂ hne
  dsimp only [Function.onFun, id] at hdisj
  have ha₁₂ : a₁ ≠ a₂ := fun h ↦ by
    subst h
    exact Finset.disjoint_left.mp hdisj (Finset.mem_insert_self a₁ _) (by simp)
  have ha₁b₂ : a₁ ≠ b₂ := fun h ↦ by
    subst h
    exact Finset.disjoint_left.mp hdisj (Finset.mem_insert_self a₁ _) (by simp)
  have hb₁a₂ : b₁ ≠ a₂ := fun h ↦ by
    subst h
    exact Finset.disjoint_left.mp hdisj
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self b₁)) (by simp)
  have hb₁₂ : b₁ ≠ b₂ := fun h ↦ by
    subst h
    exact Finset.disjoint_left.mp hdisj
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self b₁)) (by simp)
  have hne1 : ({a₁, b₁} : Finset (Fin (2 * n))).Nonempty := ⟨a₁, by simp⟩
  have hne2 : ({a₂, b₂} : Finset (Fin (2 * n))).Nonempty := ⟨a₂, by simp⟩
  rcases hmm₁ hne1 with ⟨hmin1, hmax1⟩
  rcases hmm₂ hne2 with ⟨hmin2, hmax2⟩
  have hA : IsAlignment ({a₁, b₁} : Finset (Fin (2 * n))) {a₂, b₂} ↔ b₁ < a₂ ∨ b₂ < a₁ := by
    simp only [isAlignment_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | h)
      · exact Or.inl (h b₁ (Or.inr rfl) a₂ (Or.inl rfl))
      · exact Or.inr (h b₂ (Or.inr rfl) a₁ (Or.inl rfl))
    · rintro (h | h)
      · left; rintro x (rfl | rfl) y (rfl | rfl) <;> omega
      · right; rintro x (rfl | rfl) y (rfl | rfl) <;> omega
  have hN : IsNesting ({a₁, b₁} : Finset (Fin (2 * n))) {a₂, b₂} ↔
      (a₁ < a₂ ∧ b₂ < b₁) ∨ (a₂ < a₁ ∧ b₁ < b₂) := by
    simp only [isNesting_iff]
    refine ⟨fun ⟨h₁, h₂, hc⟩ ↦ ?_, fun hc ↦ ⟨hne1, hne2, ?_⟩⟩
    · rw [(hmm₁ h₁).1, (hmm₁ h₁).2, (hmm₂ h₂).1, (hmm₂ h₂).2] at hc
      exact hc
    · rwa [hmin1, hmax1, hmin2, hmax2]
  have hC : IsCrossing ({a₁, b₁} : Finset (Fin (2 * n))) {a₂, b₂} ↔
      (a₁ < a₂ ∧ a₂ < b₁ ∧ b₁ < b₂) ∨ (a₂ < a₁ ∧ a₁ < b₂ ∧ b₂ < b₁) := by
    simp only [isCrossing_iff]
    refine ⟨fun ⟨h₁, h₂, hc⟩ ↦ ?_, fun hc ↦ ⟨hne1, hne2, ?_⟩⟩
    · rw [(hmm₁ h₁).1, (hmm₁ h₁).2, (hmm₂ h₂).1, (hmm₂ h₂).2] at hc
      exact hc
    · rwa [hmin1, hmax1, hmin2, hmax2]
  rw [hA, hN, hC]
  simp only [Fin.lt_def] at hab₁ hab₂ ha₁₂ ha₁b₂ hb₁a₂ hb₁₂ ⊢
  omega

private lemma left_end_eq_of_partner {M : OrderedMatching 2 n} {a b x : Fin (2 * n)}
    (hab : a < b) (hpb : M.partner b = a) (hx : x ∈ ({a, b} : Finset (Fin (2 * n))))
    (hpx : x < M.partner x) : x = a := by
  rcases Finset.mem_insert.mp hx with rfl | hx'
  · rfl
  · rw [Finset.mem_singleton.mp hx', hpb] at hpx; exact absurd hpx (not_lt.mpr hab.le)

private lemma right_end_eq_of_partner {M : OrderedMatching 2 n} {a b x : Fin (2 * n)}
    (hab : a < b) (hpa : M.partner a = b) (hx : x ∈ ({a, b} : Finset (Fin (2 * n))))
    (hpx : M.partner x < x) : x = b := by
  rcases Finset.mem_insert.mp hx with rfl | hx'
  · rw [hpa] at hpx; exact absurd hpx (not_lt.mpr hab.le)
  · exact Finset.mem_singleton.mp hx'

private lemma crossingEdges_two_bounds {M : OrderedMatching 2 n} {k : ℕ} {a b : Fin (2 * n)}
    (hab : a < b) (he : ({a, b} : Finset (Fin (2 * n))) ∈ M.crossingEdges k) :
    (a : ℕ) < k ∧ k ≤ (b : ℕ) := by
  rcases mem_crossingEdges_iff.mp he with ⟨_, ⟨x, hx⟩, ⟨y, hy⟩⟩
  rcases Finset.mem_inter.mp hx with ⟨hxe, hxp⟩
  rcases Finset.mem_sdiff.mp hy with ⟨hye, hyp⟩
  rw [mem_prefixFinset] at hxp hyp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hxe hye
  have hlt := Fin.lt_def.mp hab
  omega

/-- A sub-matching `S ⊆ M.parts` is bipartite if and only if no two edges in `S` form an
alignment `AABB`. -/
theorem isBipartiteSubmatching_iff_no_alignment (M : OrderedMatching 2 n)
    {S : Finset (Finset (Fin (2 * n)))} (hS : S ⊆ M.parts) :
    M.IsBipartiteSubmatching S ↔ ∀ e₁ ∈ S, ∀ e₂ ∈ S, ¬ IsAlignment e₁ e₂ := by
  constructor
  · intro hB e₁ he₁ e₂ he₂ hal
    obtain ⟨a₁, b₁, hab₁, he1, hpa₁, hpb₁, _⟩ := min_max_pair_of_partner (hS he₁)
    obtain ⟨a₂, b₂, hab₂, he2, hpa₂, hpb₂, _⟩ := min_max_pair_of_partner (hS he₂)
    subst he1 he2
    have hlt1 : a₂ < b₁ :=
      hB.2 _ he₂ _ he₁ a₂ (by simp) b₁ (by simp) (by simpa [hpa₂]) (by simpa [hpb₁])
    have hlt2 : a₁ < b₂ :=
      hB.2 _ he₁ _ he₂ a₁ (by simp) b₂ (by simp) (by simpa [hpa₁]) (by simpa [hpb₂])
    rcases hal with h | h
    · exact absurd (h b₁ (by simp) a₂ (by simp)) (not_lt.mpr hlt1.le)
    · exact absurd (h b₂ (by simp) a₁ (by simp)) (not_lt.mpr hlt2.le)
  · intro hno
    refine ⟨hS, fun e₁ he₁ e₂ he₂ a ha b hb hpa hpb ↦ ?_⟩
    obtain ⟨a₁, b₁, hab₁, he1, _, hpb₁, _⟩ := min_max_pair_of_partner (hS he₁)
    obtain ⟨a₂, b₂, hab₂, he2, hpa₂, _, _⟩ := min_max_pair_of_partner (hS he₂)
    subst he1 he2
    rw [left_end_eq_of_partner hab₁ hpb₁ ha hpa, right_end_eq_of_partner hab₂ hpa₂ hb hpb]
    by_contra hle
    have hle' : b₂ ≤ a₁ := not_lt.mp hle
    have hne : b₂ ≠ a₁ := fun h ↦ by
      have hmem : b₂ ∈ ({a₁, b₁} : Finset (Fin (2 * n))) := by simp [h]
      rcases eq_or_ne ({a₁, b₁} : Finset (Fin (2 * n))) {a₂, b₂} with heq | hne'
      · have hb₁_mem : b₁ ∈ ({a₂, b₂} : Finset (Fin (2 * n))) := by rw [← heq]; simp
        have ha₁_mem : a₁ ∈ ({a₂, b₂} : Finset (Fin (2 * n))) := by rw [← heq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb₁_mem ha₁_mem
        simp only [Fin.lt_def, Fin.ext_iff] at hab₁ hab₂ h hb₁_mem ha₁_mem
        omega
      · exact Finset.disjoint_left.mp (M.toFinpartition.disjoint (hS he₁) (hS he₂) hne')
          hmem (by simp)
    have hlt : b₂ < a₁ := lt_of_le_of_ne hle' hne
    apply hno {a₁, b₁} he₁ {a₂, b₂} he₂
    right
    rintro x hx y hy
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact hab₂.trans hlt
      · rw [Finset.mem_singleton.mp hy']; exact hab₂.trans (hlt.trans hab₁)
    · rw [Finset.mem_singleton.mp hx']
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact hlt
      · rw [Finset.mem_singleton.mp hy']; exact hlt.trans hab₁

/-- The **sock number** `y(M)` equals the maximum cardinality of a bipartite sub-matching of `M`.
-/
theorem sockNumber_eq_max_bipartiteSubmatching (M : OrderedMatching 2 n) :
    M.sockNumber = (M.parts.powerset.filter M.IsBipartiteSubmatching).sup Finset.card := by
  apply le_antisymm
  · refine Finset.sup_le fun k _ ↦ ?_
    have hbip : M.IsBipartiteSubmatching (M.crossingEdges k) := by
      refine ⟨Finset.filter_subset _ _, fun e₁ he₁ e₂ he₂ a ha b hb hpa hpb ↦ ?_⟩
      obtain ⟨a₁, b₁, hab₁, h1eq, _, hpb₁, _⟩ :=
        min_max_pair_of_partner (Finset.filter_subset _ _ he₁)
      obtain ⟨a₂, b₂, hab₂, h2eq, hpa₂, _, _⟩ :=
        min_max_pair_of_partner (Finset.filter_subset _ _ he₂)
      rw [h1eq] at he₁ ha; rw [h2eq] at he₂ hb
      rw [left_end_eq_of_partner hab₁ hpb₁ ha hpa, right_end_eq_of_partner hab₂ hpa₂ hb hpb]
      exact Fin.lt_def.mpr (lt_of_lt_of_le (crossingEdges_two_bounds hab₁ he₁).1
        (crossingEdges_two_bounds hab₂ he₂).2)
    rw [M.sockuence_two_eq_card_crossingEdges k]
    exact Finset.le_sup (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), hbip⟩)
  · refine Finset.sup_le fun S hS ↦ ?_
    rcases Finset.mem_filter.mp hS with ⟨_, hbip⟩
    by_cases hSne : S.Nonempty
    · let L : Finset (Fin (2 * n)) := S.biUnion fun e ↦ e.filter (fun a ↦ a < M.partner a)
      have hLne : L.Nonempty := by
        obtain ⟨e, heS⟩ := hSne
        obtain ⟨a, b, hab, rfl, hpa, _, _⟩ := min_max_pair_of_partner (hbip.1 heS)
        exact ⟨a, Finset.mem_biUnion.mpr ⟨{a, b}, heS,
          Finset.mem_filter.mpr ⟨by simp, by simpa [hpa] using hab⟩⟩⟩
      let k : ℕ := (L.max' hLne : ℕ) + 1
      have hk_mem : ∀ e ∈ S, e ∈ M.crossingEdges k := by
        intro e heS
        obtain ⟨a, b, hab, rfl, hpa, hpb, _⟩ := min_max_pair_of_partner (hbip.1 heS)
        have haL : a ∈ L := Finset.mem_biUnion.mpr ⟨{a, b}, heS,
          Finset.mem_filter.mpr ⟨by simp, by simpa [hpa] using hab⟩⟩
        have ha_lt : (a : ℕ) < k := Nat.lt_succ_of_le (Fin.le_def.mp (L.le_max' a haL))
        have hk_le_b : k ≤ (b : ℕ) := by
          rcases Finset.mem_biUnion.mp (L.max'_mem hLne) with ⟨e₁, he₁S, hm⟩
          rcases Finset.mem_filter.mp hm with ⟨hm_e₁, hm_pa⟩
          have hlt := hbip.2 e₁ he₁S {a, b} heS _ hm_e₁ b (by simp) hm_pa (by simpa [hpb] using hab)
          exact Nat.succ_le_of_lt (Fin.lt_def.mp hlt)
        rw [mem_crossingEdges_iff]
        exact ⟨hbip.1 heS,
          ⟨a, Finset.mem_inter.mpr ⟨by simp, mem_prefixFinset.mpr ha_lt⟩⟩,
          ⟨b, Finset.mem_sdiff.mpr
            ⟨by simp, fun h ↦ absurd (mem_prefixFinset.mp h) (not_lt.mpr hk_le_b)⟩⟩⟩
      calc #S ≤ #(M.crossingEdges k) := Finset.card_le_card (fun e he ↦ hk_mem e he)
        _ = M.sockuence k := (M.sockuence_two_eq_card_crossingEdges k).symm
        _ ≤ M.sockNumber := M.sockuence_le_sockNumber k
    · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.card_empty]
      exact Nat.zero_le _

/-- An ordered `2`-matching has `y(M) = n` if and only if `M` itself is a bipartite matching. -/
theorem sockNumber_eq_self_iff_isBipartiteSubmatching (M : OrderedMatching 2 n) :
    M.sockNumber = n ↔ M.IsBipartiteSubmatching M.parts := by
  constructor
  · intro hy
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨Subset.rfl, fun _ _ _ _ a _ _ _ _ _ ↦ Fin.elim0 a⟩
    obtain ⟨k, _, hsk⟩ := M.exists_sockuence_eq_sockNumber (by omega)
    rw [hy] at hsk
    have hmin := M.sockuence_le_min (by omega) k
    rw [hsk] at hmin
    have hkn : k = n := by omega
    rw [hkn] at hsk
    have hcard : #(M.crossingEdges n) = n := by
      rw [← M.sockuence_two_eq_card_crossingEdges n, hsk]
    have hsub : M.crossingEdges n = M.parts :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
        (by rw [hcard, M.card_parts (by omega)])
    refine ⟨Subset.rfl, fun e₁ he₁ e₂ he₂ a ha b hb hpa hpb ↦ ?_⟩
    rw [← hsub] at he₁ he₂
    obtain ⟨a₁, b₁, hab₁, h1eq, _, hpb₁, _⟩ := min_max_pair_of_partner (hsub ▸ he₁)
    obtain ⟨a₂, b₂, hab₂, h2eq, hpa₂, _, _⟩ := min_max_pair_of_partner (hsub ▸ he₂)
    rw [h1eq] at he₁ ha; rw [h2eq] at he₂ hb
    rw [left_end_eq_of_partner hab₁ hpb₁ ha hpa, right_end_eq_of_partner hab₂ hpa₂ hb hpb]
    exact Fin.lt_def.mpr (lt_of_lt_of_le (crossingEdges_two_bounds hab₁ he₁).1
      (crossingEdges_two_bounds hab₂ he₂).2)
  · intro hbip
    have hle := M.sockNumber_le_mul (by omega)
    have hge : n ≤ M.sockNumber := by
      rw [M.sockNumber_eq_max_bipartiteSubmatching]
      calc n = #M.parts := (M.card_parts (by omega)).symm
        _ ≤ (M.parts.powerset.filter M.IsBipartiteSubmatching).sup Finset.card :=
          Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Subset.rfl, hbip⟩)
    omega

end BipartiteAndPatterns

end OrderedMatching

end Papers.arxiv_2402_02223
