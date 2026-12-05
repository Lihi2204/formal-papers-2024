module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Chen, Stefanie Gerke, Gregory Gutin,
   Hui Lei, Heis Parker-Cox, Yacong Zhou, "On the $k$-anti-traceability Conjecture",
   arXiv:2403.19312, https://arxiv.org/abs/2403.19312v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.AntiTraceable
public import PaperLib.Combinatorics.Digraph.DirectedRegularity

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Directed Regularity Pairs, Szemerédi's Lemma, and Long Anti-Directed Paths

Formalizes Section 3 of Bin Chen, Stefanie Gerke, Gregory Gutin, Hui Lei, Heis Parker-Cox, and
Yacong Zhou, *On the $k$-anti-traceability Conjecture* (`arXiv:2403.19312v1`):

- Directed `ε`-regular pairs (`IsPaperDirRegular`) and `ε`-regular partitions
  (`IsPaperDirRegularPartition`), together with bridges to `Digraph.IsDirUniform`.
- Directed Szemerédi regularity lemma for `0 < ε` (`exists_dirRegularPartition`) and witnesses
  for the `ε = 0` and upper-triangular partition discrepancies.
- Degree-counting bounds (`card_filter_in_lt_of_isPaperDirRegular` and
  `card_filter_out_lt_of_isPaperDirRegular`).
- Long anti-directed paths spanning at least `(1 - ε / (d - ε) - 3 * ε) * (#X + #Y)` vertices
  (`exists_antiDirectedPath_in_dirRegularPair` and edge-count strengthening
  `exists_antiDirectedPath_in_dirRegularPair_of_one_le`).

All proofs rely strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2403_19312.IsPaperDirRegular`
- `Papers.arxiv_2403_19312.IsPaperDirRegularPartition`
- `Papers.arxiv_2403_19312.exists_dirRegularPartition`
- `Papers.arxiv_2403_19312.exists_prime_not_dirRegularPartition_zero`
- `Papers.arxiv_2403_19312.exists_upperTriangular_regular_no_dense_pair`
- `Papers.arxiv_2403_19312.card_filter_in_lt_of_isPaperDirRegular`
- `Papers.arxiv_2403_19312.card_filter_out_lt_of_isPaperDirRegular`
- `Papers.arxiv_2403_19312.exists_antiDirectedPath_in_dirRegularPair`
- `Papers.arxiv_2403_19312.exists_antiDirectedPath_in_dirRegularPair_of_one_le`

## Source correspondence

- `main.tex:307–309`: `IsPaperDirRegular`, `IsPaperDirRegular.disjoint`,
  `IsPaperDirRegular.mono`, `isPaperDirRegular_reverse`, `IsDirUniform.isPaperDirRegular`,
  `IsPaperDirRegular.isDirUniform_of_lt`, `IsPaperDirRegular.isDirUniform_two_mul`.
- `main.tex:313–321`: `IsPaperDirRegularPartition`,
  `IsPaperDirRegularPartition.card_bad_filter_le`, `IsPaperDirRegularPartition.card_eq`,
  `exists_upperTriangular_regular_no_dense_pair`.
- `main.tex:325–326` (`Theorem thm:szem`): `exists_dirRegularPartition`,
  `exists_prime_not_dirRegularPartition_zero`.
- `main.tex:330–331` (`Lemma lem:degree`): `card_filter_in_lt_of_isPaperDirRegular`,
  `card_filter_out_lt_of_isPaperDirRegular`.
- `main.tex:335–344` (`Lemma lem:long_path_in_regular_pairs`):
  `exists_antiDirectedPath_in_dirRegularPair`,
  `exists_antiDirectedPath_in_dirRegularPair_of_one_le`.

## Formalization Notes

- `main.tex:325–326` (`Theorem thm:szem`): requires `ε ≥ 0`; fails at `ε = 0` for prime orders
  `p > max M 2` (`exists_prime_not_dirRegularPartition_zero`), repaired with `0 < ε` in
  `exists_dirRegularPartition`.
- `main.tex:319`: counts irregular pairs only over `1 ≤ i < j ≤ k`; witnessed asymmetric on
  `Fin 4` (`exists_upperTriangular_regular_no_dense_pair`) and repaired over all distinct ordered
  pairs `parts.offDiag` in `IsPaperDirRegularPartition`.
- `main.tex:336` vs. `main.tex:340, 343`: edge-count bound `P.length - 1` uses `1 ≤ ε * n`
  (`exists_antiDirectedPath_in_dirRegularPair_of_one_le`), whereas vertex count `P.length` holds
  unconditionally (`exists_antiDirectedPath_in_dirRegularPair`).
-/

public section

namespace Papers.arxiv_2403_19312

open Finset Digraph

/-! ### Section 1: Directed Regularity Pairs and Partitions -/

section RegularDefinitions

variable {V : Type*}

/-- An ordered pair `(X, Y)` of disjoint vertex subsets in `D` is `ε`-regular
if `|d(X, Y) - d(A, B)| ≤ ε` for all `A ⊆ X`, `B ⊆ Y` with `|A| ≥ ε |X|` and `|B| ≥ ε |Y|`. -/
def IsPaperDirRegular (D : Digraph V) (ε : ℝ) (X Y : Finset V) : Prop :=
  Disjoint X Y ∧ ∀ ⦃A B : Finset V⦄, A ⊆ X → B ⊆ Y →
    ε * (#X : ℝ) ≤ (#A : ℝ) → ε * (#Y : ℝ) ≤ (#B : ℝ) →
    |D.dirPairDensity X Y - D.dirPairDensity A B| ≤ ε

/-- Definitional unfolding of `IsPaperDirRegular`. -/
lemma isPaperDirRegular_def (D : Digraph V) (ε : ℝ) (X Y : Finset V) :
    IsPaperDirRegular D ε X Y =
      (Disjoint X Y ∧ ∀ ⦃A B : Finset V⦄, A ⊆ X → B ⊆ Y →
        ε * (#X : ℝ) ≤ (#A : ℝ) → ε * (#Y : ℝ) ≤ (#B : ℝ) →
        |D.dirPairDensity X Y - D.dirPairDensity A B| ≤ ε) := by rfl

/-- Characterization of `IsPaperDirRegular`. -/
@[simp, grind =] theorem isPaperDirRegular_iff {D : Digraph V} {ε : ℝ} {X Y : Finset V} :
    IsPaperDirRegular D ε X Y ↔
      Disjoint X Y ∧ ∀ ⦃A B : Finset V⦄, A ⊆ X → B ⊆ Y →
        ε * (#X : ℝ) ≤ (#A : ℝ) → ε * (#Y : ℝ) ≤ (#B : ℝ) →
        |D.dirPairDensity X Y - D.dirPairDensity A B| ≤ ε := by rfl

/-- Disjointness of parts in a paper `ε`-regular pair. -/
theorem IsPaperDirRegular.disjoint {D : Digraph V} {ε : ℝ} {X Y : Finset V}
    (h : IsPaperDirRegular D ε X Y) : Disjoint X Y := (isPaperDirRegular_iff.mp h).1

/-- Monotonicity of `IsPaperDirRegular` in `ε`. -/
theorem IsPaperDirRegular.mono {D : Digraph V} {ε₁ ε₂ : ℝ} {X Y : Finset V}
    (h : IsPaperDirRegular D ε₁ X Y) (hε : ε₁ ≤ ε₂) : IsPaperDirRegular D ε₂ X Y := by
  rw [isPaperDirRegular_iff] at h ⊢
  exact ⟨h.1, fun A B hA hB ha hb ↦ (h.2 hA hB
    ((mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _)).trans ha)
    ((mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _)).trans hb)).trans hε⟩

/-- Reversing all arcs swaps the two parts of a paper `ε`-regular pair. -/
theorem isPaperDirRegular_reverse (D : Digraph V) (ε : ℝ) (X Y : Finset V) :
    IsPaperDirRegular D.reverse ε X Y ↔ IsPaperDirRegular D ε Y X := by
  rw [isPaperDirRegular_iff, isPaperDirRegular_iff, disjoint_comm]
  refine and_congr_right fun _ ↦ ⟨fun h A B hA hB ha hb ↦ ?_, fun h A B hA hB ha hb ↦ ?_⟩ <;>
    simpa [dirPairDensity_reverse] using h hB hA hb ha

/-- Directed `ε`-uniformity on disjoint sets implies `IsPaperDirRegular ε`. -/
theorem IsDirUniform.isPaperDirRegular {D : Digraph V} {ε : ℝ} {X Y : Finset V}
    (hU : D.IsDirUniform ε X Y) (hdisj : Disjoint X Y) : IsPaperDirRegular D ε X Y := by
  refine isPaperDirRegular_iff.mpr ⟨hdisj, fun A B hA hB ha hb ↦ ?_⟩
  rw [abs_sub_comm]; exact (hU hA hB (by linarith) (by linarith)).le

/-- `IsPaperDirRegular ε` implies strict directed `ε'`-uniformity for any `ε < ε'`. -/
theorem IsPaperDirRegular.isDirUniform_of_lt {D : Digraph V} {ε ε' : ℝ} {X Y : Finset V}
    (hR : IsPaperDirRegular D ε X Y) (hlt : ε < ε') : D.IsDirUniform ε' X Y := by
  intro A hA B hB ha hb
  have ha' : ε * (#X : ℝ) ≤ (#A : ℝ) := by
    rw [mul_comm]; exact (mul_le_mul_of_nonneg_left hlt.le (Nat.cast_nonneg _)).trans ha
  have hb' : ε * (#Y : ℝ) ≤ (#B : ℝ) := by
    rw [mul_comm]; exact (mul_le_mul_of_nonneg_left hlt.le (Nat.cast_nonneg _)).trans hb
  rw [abs_sub_comm]; exact ((isPaperDirRegular_iff.mp hR).2 hA hB ha' hb').trans_lt hlt

/-- For `0 < ε`, `IsPaperDirRegular ε` implies `Digraph.IsDirUniform (2 * ε)`. -/
theorem IsPaperDirRegular.isDirUniform_two_mul {D : Digraph V} {ε : ℝ} {X Y : Finset V}
    (hε : 0 < ε) (hR : IsPaperDirRegular D ε X Y) : D.IsDirUniform (2 * ε) X Y :=
  hR.isDirUniform_of_lt (by linarith)

/-- A partition `(V₀, parts)` of `V` into equal-size nonempty clusters of cardinality `m` is an
`ε`-regular partition of `D` if `|V₀| ≤ ε |V|` and at most `ε |parts|^2` distinct ordered pairs
`(U, W) ∈ parts.offDiag` fail to be `ε`-regular. -/
def IsPaperDirRegularPartition [Fintype V] [DecidableEq V]
    (D : Digraph V) (ε : ℝ) (V₀ : Finset V) (parts : Finset (Finset V)) (m : ℕ) : Prop :=
  (∀ U ∈ parts, Disjoint V₀ U) ∧ (parts : Set (Finset V)).PairwiseDisjoint id ∧
    V₀ ∪ parts.biUnion id = univ ∧ ∅ ∉ parts ∧ (#V₀ : ℝ) ≤ ε * (Fintype.card V : ℝ) ∧
    (∀ U ∈ parts, #U = m) ∧
    ({p : Finset V × Finset V | p ∈ parts.offDiag ∧ ¬ IsPaperDirRegular D ε p.1 p.2}.ncard : ℝ) ≤
      ε * (#parts : ℝ) ^ 2

/-- Definitional unfolding of `IsPaperDirRegularPartition`. -/
lemma isPaperDirRegularPartition_def [Fintype V] [DecidableEq V]
    (D : Digraph V) (ε : ℝ) (V₀ : Finset V) (parts : Finset (Finset V)) (m : ℕ) :
    IsPaperDirRegularPartition D ε V₀ parts m =
      ((∀ U ∈ parts, Disjoint V₀ U) ∧ (parts : Set (Finset V)).PairwiseDisjoint id ∧
        V₀ ∪ parts.biUnion id = univ ∧ ∅ ∉ parts ∧ (#V₀ : ℝ) ≤ ε * (Fintype.card V : ℝ) ∧
        (∀ U ∈ parts, #U = m) ∧
        ({p : Finset V × Finset V |
            p ∈ parts.offDiag ∧ ¬ IsPaperDirRegular D ε p.1 p.2}.ncard : ℝ) ≤
          ε * (#parts : ℝ) ^ 2) := by rfl

/-- Characterization of `IsPaperDirRegularPartition`. -/
@[simp, grind =] theorem isPaperDirRegularPartition_iff [Fintype V] [DecidableEq V]
    {D : Digraph V} {ε : ℝ} {V₀ : Finset V} {parts : Finset (Finset V)} {m : ℕ} :
    IsPaperDirRegularPartition D ε V₀ parts m ↔
      (∀ U ∈ parts, Disjoint V₀ U) ∧ (parts : Set (Finset V)).PairwiseDisjoint id ∧
        V₀ ∪ parts.biUnion id = univ ∧ ∅ ∉ parts ∧ (#V₀ : ℝ) ≤ ε * (Fintype.card V : ℝ) ∧
        (∀ U ∈ parts, #U = m) ∧
        ({p : Finset V × Finset V |
            p ∈ parts.offDiag ∧ ¬ IsPaperDirRegular D ε p.1 p.2}.ncard : ℝ) ≤
          ε * (#parts : ℝ) ^ 2 := by rfl

/-- Finset-filter form of the bad-pair bound for `IsPaperDirRegularPartition`. -/
theorem IsPaperDirRegularPartition.card_bad_filter_le [Fintype V] [DecidableEq V]
    {D : Digraph V} {ε : ℝ} {V₀ : Finset V} {parts : Finset (Finset V)} {m : ℕ}
    (hP : IsPaperDirRegularPartition D ε V₀ parts m)
    [DecidablePred fun p : Finset V × Finset V ↦ ¬ IsPaperDirRegular D ε p.1 p.2] :
    (#(parts.offDiag.filter fun p ↦ ¬ IsPaperDirRegular D ε p.1 p.2) : ℝ) ≤
      ε * (#parts : ℝ) ^ 2 := by
  have h := (isPaperDirRegularPartition_iff.mp hP).2.2.2.2.2.2
  have hset : ((parts.offDiag.filter fun p ↦ ¬ IsPaperDirRegular D ε p.1 p.2 :
      Finset (Finset V × Finset V)) : Set (Finset V × Finset V)) =
      {p | p ∈ parts.offDiag ∧ ¬ IsPaperDirRegular D ε p.1 p.2} := by ext p; simp
  rwa [← Set.ncard_coe_finset, hset]

/-- Total vertex count decomposition of a regular partition. -/
theorem IsPaperDirRegularPartition.card_eq [Fintype V] [DecidableEq V]
    {D : Digraph V} {ε : ℝ} {V₀ : Finset V} {parts : Finset (Finset V)} {m : ℕ}
    (hP : IsPaperDirRegularPartition D ε V₀ parts m) :
    Fintype.card V = #V₀ + #parts * m := by
  rcases isPaperDirRegularPartition_iff.mp hP with ⟨hdisj, hpair, huniv, _, _, hcard, _⟩
  have hdisj_bi : Disjoint V₀ (parts.biUnion id) := disjoint_left.mpr fun v hv hbi ↦
    let ⟨U, hU, hvU⟩ := mem_biUnion.mp hbi; disjoint_left.mp (hdisj U hU) hv hvU
  have hbi : #(parts.biUnion id) = #parts * m := by
    rw [card_biUnion (fun U hU W hW hne ↦ hpair hU hW hne)]; simp only [id_eq]
    rw [sum_congr rfl fun U hU ↦ hcard U hU, sum_const, smul_eq_mul]
  rw [← card_univ, ← huniv, card_union_of_disjoint hdisj_bi, hbi]

private lemma dirPairDensity_le_one (D : Digraph V) (A B : Finset V) :
    D.dirPairDensity A B ≤ 1 := by
  classical
  rw [dirPairDensity_def]
  by_cases h0 : (#A : ℝ) * (#B : ℝ) = 0
  · simp [h0]
  · rw [div_le_one (lt_of_le_of_ne (by positivity) (Ne.symm h0)), arcCountBetween_eq_card_filter]
    exact_mod_cast (card_filter_le _ _).trans_eq (card_product A B)

end RegularDefinitions

/-! ### Section 2: Directed Szemerédi Regularity Lemma and Errata Witnesses -/

section SzemerediRegularity

private lemma stepBound_iterate_mono {i j : ℕ} (hij : i ≤ j) (k : ℕ) :
    SzemerediRegularity.stepBound^[i] k ≤ SzemerediRegularity.stepBound^[j] k := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih =>
    rw [Function.iterate_succ_apply']; exact ih.trans (SzemerediRegularity.le_stepBound _)

/-- **Szemerédi's regularity lemma for digraphs**: for every `ε > 0` and `m : ℕ`, there exists
`M ≥ m` such that every finite digraph `D` of order at least `M` admits an `ε`-regular partition
`(V₀, parts)` with `m ≤ #parts ≤ M`. -/
theorem exists_dirRegularPartition.{u} {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    ∃ M : ℕ, m ≤ M ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (D : Digraph V),
        M ≤ Fintype.card V →
        ∃ (V₀ : Finset V) (parts : Finset (Finset V)) (s : ℕ),
          IsPaperDirRegularPartition D ε V₀ parts s ∧ m ≤ #parts ∧ #parts ≤ M := by
  let ε₀ : ℝ := min (ε / 2) (1 / 2)
  have hε₀_pos : 0 < ε₀ := lt_min (by positivity) (by norm_num)
  have hε₀_half : ε₀ ≤ 1 / 2 := min_le_right _ _
  have h2ε₀_le : 2 * ε₀ ≤ ε := by linarith [min_le_left (ε / 2) (1 / 2)]
  let t₀ : ℕ := max m (max 7 (max ⌈4 / (ε₀ / 4)⌉₊ ⌈200 / (ε₀ / 4) ^ 5⌉₊))
  let k_it : ℕ := ⌊12 / (ε₀ / 4) ^ 5⌋₊
  let T_max : ℕ := SzemerediRegularity.stepBound^[k_it + 1] t₀
  let N_reg : ℕ := SzemerediRegularity.stepBound^[k_it] t₀ *
    16 ^ SzemerediRegularity.stepBound^[k_it] t₀
  let M : ℕ := max T_max (max N_reg ⌈(T_max : ℝ) / ε⌉₊)
  refine ⟨M, ((le_max_left _ _).trans (stepBound_iterate_mono (Nat.zero_le _) t₀)).trans
    (le_max_left _ _), fun {V} _ _ D hV ↦ ?_⟩
  obtain ⟨P, hPeq, ht₀_le, hP_ub, bad, _, hbad_mem, hbad_card⟩ :=
    D.directed_szemeredi_regularity_uniform hε₀_pos (hε₀_half.trans (by norm_num))
      (by simp only [t₀]; omega)
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr (by simp only [t₀]; omega)))
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr (by simp only [t₀]; omega)))
      (((le_max_left _ _).trans (le_max_right _ _)).trans hV)
  set n := Fintype.card V; set t := #P.parts; set s := n / t
  have ht_pos : 0 < t := by omega
  have hs_pos : 1 ≤ s := Nat.div_pos (hP_ub.trans ((le_max_left _ _).trans hV)) ht_pos
  have hPcard : ∀ W ∈ P.parts, s ≤ #W ∧ #W ≤ s + 1 := fun W hW ↦
    ⟨by simpa [card_univ] using hPeq.average_le_card_part hW,
     by simpa [card_univ] using hPeq.card_part_le_average_add_one hW⟩
  let f : Finset V → Finset V := fun W ↦
    if hW : W ∈ P.parts then (exists_subset_card_eq (hPcard W hW).1).choose else ∅
  have hf : ∀ W ∈ P.parts, f W ⊆ W ∧ #(f W) = s := fun W hW ↦ by
    simp only [f, hW, ↓reduceDIte]; exact (exists_subset_card_eq (hPcard W hW).1).choose_spec
  have hf_inj : Set.InjOn f P.parts := fun W₁ hW₁ W₂ hW₂ heq ↦ by_contra fun hne ↦ by
    have hd := (P.disjoint hW₁ hW₂ hne).mono (hf W₁ hW₁).1 (hf W₂ hW₂).1
    rw [heq, disjoint_self, Finset.bot_eq_empty] at hd
    have hc := (hf W₂ hW₂).2; rw [hd, card_empty] at hc; omega
  let parts := P.parts.image f; let V₀ := univ \ parts.biUnion id
  have hparts_card : #parts = t := card_image_of_injOn hf_inj
  have hparts_empty : ∅ ∉ parts := fun hmem ↦ by
    obtain ⟨W, hW, heq⟩ := mem_image.mp hmem; have := (hf W hW).2; rw [heq, card_empty] at this
    omega
  have hparts_disj : (parts : Set (Finset V)).PairwiseDisjoint id := fun U₁ hU₁ U₂ hU₂ hne ↦ by
    obtain ⟨W₁, hW₁, rfl⟩ := mem_image.mp hU₁; obtain ⟨W₂, hW₂, rfl⟩ := mem_image.mp hU₂
    exact (P.disjoint hW₁ hW₂ (fun h ↦ hne (congrArg f h))).mono (hf W₁ hW₁).1 (hf W₂ hW₂).1
  have hV₀_disj : ∀ U ∈ parts, Disjoint V₀ U := fun U hU ↦
    disjoint_left.mpr fun v hvV₀ hvU ↦ (mem_sdiff.mp hvV₀).2 (mem_biUnion.mpr ⟨U, hU, hvU⟩)
  have hV₀_union : V₀ ∪ parts.biUnion id = univ := by
    ext v; simp only [V₀, mem_union, mem_sdiff, mem_univ, true_and, iff_true]; exact em' _
  have hparts_size : ∀ U ∈ parts, #U = s := fun U hU ↦
    let ⟨W, hW, h⟩ := mem_image.mp hU; h ▸ (hf W hW).2
  have hV₀_card : (#V₀ : ℝ) ≤ ε * (n : ℝ) := by
    have hdisj_bi : Disjoint V₀ (parts.biUnion id) := disjoint_left.mpr fun v hv hbi ↦
      let ⟨U, hU, hvU⟩ := mem_biUnion.mp hbi; disjoint_left.mp (hV₀_disj U hU) hv hvU
    have hbi : #(parts.biUnion id) = t * s := by
      rw [card_biUnion (fun U hU W hW hne ↦ hparts_disj hU hW hne)]; simp only [id_eq]
      rw [sum_congr rfl fun U hU ↦ hparts_size U hU, sum_const, smul_eq_mul, hparts_card]
    have hmod : #V₀ = n % t := by
      have h1 : #V₀ + t * s = n := by
        rw [← hbi, ← card_union_of_disjoint hdisj_bi, hV₀_union, card_univ]
      have h2 := Nat.div_add_mod n t; change t * s + n % t = n at h2; omega
    have hlt_T : (#V₀ : ℝ) ≤ (T_max : ℝ) := by
      exact_mod_cast (hmod ▸ (Nat.mod_lt n ht_pos).le).trans hP_ub
    exact hlt_T.trans (((div_le_iff₀ hε).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr
      (((le_max_right _ _).trans (le_max_right _ _)).trans hV)))).trans_eq (mul_comm _ _))
  have hbad_parts : ({p : Finset V × Finset V |
      p ∈ parts.offDiag ∧ ¬ IsPaperDirRegular D ε p.1 p.2}.ncard : ℝ) ≤
      ε * (#parts : ℝ) ^ 2 := by
    classical
    have hsub : (parts.offDiag.filter fun p ↦ ¬ IsPaperDirRegular D ε p.1 p.2) ⊆
        bad.image (fun p : Finset V × Finset V ↦ (f p.1, f p.2)) := by
      rintro ⟨U₁, U₂⟩ hq
      rcases mem_filter.mp hq with ⟨hq_off, hq_nreg⟩
      rcases mem_offDiag.mp hq_off with ⟨hq1, hq2, hq_ne⟩
      obtain ⟨W₁, hW₁, rfl⟩ := mem_image.mp hq1; obtain ⟨W₂, hW₂, rfl⟩ := mem_image.mp hq2
      refine mem_image.mpr ⟨(W₁, W₂), hbad_mem W₁ hW₁ W₂ hW₂ (.inr fun hU ↦ ?_), rfl⟩
      have hhalf : ∀ W ∈ P.parts, (1 / 2 : ℝ) * (#W : ℝ) ≤ (#(f W) : ℝ) := fun W hW ↦ by
        have : (#W : ℝ) ≤ (s : ℝ) + 1 := by exact_mod_cast (hPcard W hW).2
        have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_pos
        rw [(hf W hW).2]; linarith
      have hsl := (hU.slice hε₀_pos hε₀_half (hf W₁ hW₁).1 (hf W₂ hW₂).1
        (hhalf W₁ hW₁) (hhalf W₂ hW₂)).1
      rw [show ε₀ / (1 / 2 : ℝ) = 2 * ε₀ by ring, max_self] at hsl
      exact hq_nreg ((IsDirUniform.isPaperDirRegular hsl ((P.disjoint hW₁ hW₂
        (fun h ↦ hq_ne (congrArg f h))).mono (hf W₁ hW₁).1 (hf W₂ hW₂).1)).mono h2ε₀_le)
    rw [show {p : Finset V × Finset V | p ∈ parts.offDiag ∧ ¬ IsPaperDirRegular D ε p.1 p.2} =
        ((parts.offDiag.filter fun p ↦ ¬ IsPaperDirRegular D ε p.1 p.2 :
          Finset (Finset V × Finset V)) : Set (Finset V × Finset V)) by ext p; simp,
      Set.ncard_coe_finset]
    calc (#(parts.offDiag.filter fun p ↦ ¬ IsPaperDirRegular D ε p.1 p.2) : ℝ)
        ≤ (#bad : ℝ) := Nat.cast_le.mpr ((card_le_card hsub).trans card_image_le)
      _ ≤ ε₀ * (t : ℝ) ^ 2 := hbad_card
      _ ≤ ε * (#parts : ℝ) ^ 2 := by
          rw [hparts_card]; exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  exact ⟨V₀, parts, s, isPaperDirRegularPartition_iff.mpr ⟨hV₀_disj, hparts_disj, hV₀_union,
    hparts_empty, hV₀_card, hparts_size, hbad_parts⟩,
    hparts_card ▸ (le_max_left _ _).trans ht₀_le, hparts_card ▸ hP_ub.trans (le_max_left _ _)⟩

/-- **Zero-regularity obstruction at `ε = 0`**: for any `M : ℕ`, choosing a prime `p > max M 2`
yields an oriented graph on `Fin p` admitting no `0`-regular partition with `2 ≤ #parts ≤ M`. -/
theorem exists_prime_not_dirRegularPartition_zero (M : ℕ) :
    ∃ (p : ℕ) (D : Digraph (Fin p)),
      Nat.Prime p ∧ M < p ∧ D.IsOriented ∧
        ∀ (V₀ : Finset (Fin p)) (parts : Finset (Finset (Fin p))) (s : ℕ),
          IsPaperDirRegularPartition D 0 V₀ parts s → ¬ (2 ≤ #parts ∧ #parts ≤ M) := by
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max M 2 + 1)
  refine ⟨p, ⊥, hp_prime, by omega, isOriented_bot, fun V₀ parts s hP ⟨hk2, hkM⟩ ↦ ?_⟩
  have hV₀_zero : V₀ = ∅ := by simpa using (isPaperDirRegularPartition_iff.mp hP).2.2.2.2.1
  have hcard := hP.card_eq
  rw [Fintype.card_fin, hV₀_zero, card_empty, zero_add] at hcard
  rcases (Nat.dvd_prime hp_prime).mp ⟨s, hcard⟩ with h1 | hp <;> omega

/-- Explicit `4`-vertex oriented graph on `Fin 4` with partition `V₁ = {0, 1}`, `V₂ = {2, 3}`
in which `(V₁, V₂)` is `(1/8)`-regular with density `0`, whereas `(V₂, V₁)` has density `1/2`
yet is not `(1/8)`-regular, so `(∅, {V₁, V₂}, 2)` is not a `(1/8)`-regular partition. -/
theorem exists_upperTriangular_regular_no_dense_pair :
    ∃ (D : Digraph (Fin 4)) (V₁ V₂ : Finset (Fin 4)),
      D.IsOriented ∧ Disjoint V₁ V₂ ∧ V₁ ∪ V₂ = univ ∧ #V₁ = 2 ∧ #V₂ = 2 ∧
        IsPaperDirRegular D (1 / 8) V₁ V₂ ∧ D.dirPairDensity V₁ V₂ = 0 ∧
        ¬ IsPaperDirRegular D (1 / 8) V₂ V₁ ∧
        ¬ IsPaperDirRegularPartition D (1 / 8) ∅ {V₁, V₂} 2 := by
  let D : Digraph (Fin 4) := { Adj := fun u v ↦ u = 2 ∧ (v = 0 ∨ v = 1) }
  let V₁ : Finset (Fin 4) := {0, 1}; let V₂ : Finset (Fin 4) := {2, 3}
  have hO : D.IsOriented := by intro u v _ _; fin_cases u <;> fin_cases v <;> simp_all [D]
  have hV₁ : #V₁ = 2 := by decide
  have hV₂ : #V₂ = 2 := by decide
  have hzero : ∀ A B : Finset (Fin 4), A ⊆ V₁ → B ⊆ V₂ → D.dirPairDensity A B = 0 := by
    intro A B hA hB
    have hcnt : D.arcCountBetween A B = 0 := by
      rw [arcCountBetween_eq_card_filter, card_eq_zero, filter_eq_empty_iff]
      rintro ⟨u, v⟩ hp
      have := hA (mem_product.mp hp).1; have := hB (mem_product.mp hp).2
      fin_cases u <;> fin_cases v <;> simp_all [D, V₁, V₂]
    simp [dirPairDensity_def, hcnt]
  have hreg12 : IsPaperDirRegular D (1 / 8) V₁ V₂ := isPaperDirRegular_iff.mpr
    ⟨by decide, fun A B hA hB _ _ ↦ by
      rw [hzero V₁ V₂ Subset.rfl Subset.rfl, hzero A B hA hB, sub_self, abs_zero]; norm_num⟩
  have hnreg21 : ¬ IsPaperDirRegular D (1 / 8) V₂ V₁ := fun hreg ↦ by
    have hbad := (isPaperDirRegular_iff.mp hreg).2 (A := {2}) (B := V₁)
      (by decide) Subset.rfl (by rw [hV₂]; norm_num) (by rw [hV₁]; norm_num)
    have h1 : D.arcCountBetween V₂ V₁ = 2 := by rw [arcCountBetween_eq_card_filter]; decide
    have h2 : D.arcCountBetween {2} V₁ = 2 := by rw [arcCountBetween_eq_card_filter]; decide
    have hd1 : D.dirPairDensity V₂ V₁ = 1 / 2 := by
      rw [dirPairDensity_def, h1, hV₂, hV₁]; norm_num
    have hd2 : D.dirPairDensity {2} V₁ = 1 := by
      rw [dirPairDensity_def, h2, card_singleton, hV₁]; norm_num
    rw [hd1, hd2] at hbad; norm_num at hbad
  have hnpart : ¬ IsPaperDirRegularPartition D (1 / 8) ∅ {V₁, V₂} 2 := fun hp ↦ by
    classical
    have hle := hp.card_bad_filter_le
    have h1 : 1 ≤ #(({V₁, V₂} : Finset (Finset (Fin 4))).offDiag.filter
        fun p ↦ ¬ IsPaperDirRegular D (1 / 8) p.1 p.2) := card_pos.mpr
      ⟨(V₂, V₁), mem_filter.mpr ⟨mem_offDiag.mpr ⟨by simp, by simp, by decide⟩, hnreg21⟩⟩
    have h1r : (1 : ℝ) ≤ (#(({V₁, V₂} : Finset (Finset (Fin 4))).offDiag.filter
        fun p ↦ ¬ IsPaperDirRegular D (1 / 8) p.1 p.2) : ℝ) := by exact_mod_cast h1
    have h2 : (#({V₁, V₂} : Finset (Finset (Fin 4))) : ℝ) = 2 := by
      rw [card_pair (by decide)]; norm_num
    rw [h2] at hle; linarith
  exact ⟨D, V₁, V₂, hO, by decide, by decide, hV₁, hV₂, hreg12,
    hzero V₁ V₂ Subset.rfl Subset.rfl, hnreg21, hnpart⟩

end SzemerediRegularity

/-! ### Section 3: Degree Counting Bounds in Paper Regular Pairs -/

section DegreeCounting

/-- **In-degree regularity lemma**: in an `ε`-regular pair `(X, Y)` of density at least `d`,
fewer than `ε |Y|` vertices `v ∈ Y` have fewer than `(d - ε) |X'|` in-neighbors in a subset
`X' ⊆ X` of size `|X'| ≥ ε |X|` (for `ε > 0`, `0 < #X'`, and `0 < #Y`). -/
theorem card_filter_in_lt_of_isPaperDirRegular {V : Type*} (D : Digraph V) [DecidableRel D.Adj]
    {ε d : ℝ} {X Y X' : Finset V} (hε : 0 < ε) (hR : IsPaperDirRegular D ε X Y)
    (hd : d ≤ D.dirPairDensity X Y) (hX' : X' ⊆ X) (hX'card : ε * (#X : ℝ) ≤ (#X' : ℝ))
    (hX'pos : 0 < #X') (hYpos : 0 < #Y) :
    (#(Y.filter fun v ↦ (#(X'.filter fun u ↦ D.Adj u v) : ℝ) < (d - ε) * (#X' : ℝ)) : ℝ) <
      ε * (#Y : ℝ) := by
  set Bad := Y.filter fun v ↦ (#(X'.filter fun u ↦ D.Adj u v) : ℝ) < (d - ε) * (#X' : ℝ)
  by_contra hnot; push Not at hnot
  have hBad_pos : 0 < #Bad := by
    exact_mod_cast lt_of_lt_of_le (mul_pos hε (Nat.cast_pos.mpr hYpos)) hnot
  have harc_lt : (D.arcCountBetween X' Bad : ℝ) < (#Bad : ℝ) * ((d - ε) * (#X' : ℝ)) := by
    rw [D.arcCountBetween_eq_sum_inNeighbor]
    have hnc : ∀ v : V, (D.inNeighborSet v ∩ (X' : Set V)).ncard = #{u ∈ X' | D.Adj u v} :=
      fun v ↦ by rw [← Set.ncard_coe_finset]; congr 1; ext u; simp [and_comm]
    simp_rw [hnc, Nat.cast_sum]
    calc ∑ v ∈ Bad, (#(X'.filter fun u ↦ D.Adj u v) : ℝ)
        < ∑ _v ∈ Bad, ((d - ε) * (#X' : ℝ)) :=
          sum_lt_sum_of_nonempty (Finset.card_pos.mp hBad_pos) fun v hv ↦ (mem_filter.mp hv).2
      _ = (#Bad : ℝ) * ((d - ε) * (#X' : ℝ)) := by rw [sum_const, nsmul_eq_mul]
  have hdens_lt : D.dirPairDensity X' Bad < d - ε := by
    rw [dirPairDensity_def, div_lt_iff₀ (mul_pos (Nat.cast_pos.mpr hX'pos)
      (Nat.cast_pos.mpr hBad_pos))]
    linarith
  have hreg := (isPaperDirRegular_iff.mp hR).2 hX' (filter_subset _ Y) hX'card hnot
  linarith [(abs_le.mp hreg).2]

/-- **Out-degree regularity lemma**: in an `ε`-regular pair `(X, Y)` of density at least `d`,
fewer than `ε |X|` vertices `u ∈ X` have fewer than `(d - ε) |Y'|` out-neighbors in a subset
`Y' ⊆ Y` of size `|Y'| ≥ ε |Y|` (for `ε > 0`, `0 < #Y'`, and `0 < #X`). -/
theorem card_filter_out_lt_of_isPaperDirRegular {V : Type*} (D : Digraph V) [DecidableRel D.Adj]
    {ε d : ℝ} {X Y Y' : Finset V} (hε : 0 < ε) (hR : IsPaperDirRegular D ε X Y)
    (hd : d ≤ D.dirPairDensity X Y) (hY' : Y' ⊆ Y) (hY'card : ε * (#Y : ℝ) ≤ (#Y' : ℝ))
    (hY'pos : 0 < #Y') (hXpos : 0 < #X) :
    (#(X.filter fun u ↦ (#(Y'.filter fun v ↦ D.Adj u v) : ℝ) < (d - ε) * (#Y' : ℝ)) : ℝ) <
      ε * (#X : ℝ) := by
  let _instRev : DecidableRel D.reverse.Adj := fun u v ↦ inferInstanceAs (Decidable (D.Adj v u))
  exact card_filter_in_lt_of_isPaperDirRegular D.reverse hε
    ((isPaperDirRegular_reverse D ε Y X).mpr hR) (by simpa [dirPairDensity_reverse] using hd)
    hY' hY'card hY'pos hXpos

end DegreeCounting

/-! ### Section 4: Long Anti-Directed Paths in Regular Pairs -/

section LongPathInRegularPairs

private def zipAlt {V : Type*} (x y : V) : List V → List V → List V
  | u :: us, v :: vs => x :: v :: zipAlt u y us vs
  | _, _ => [x, y]

private lemma zipAlt_ne_nil {V : Type*} (x y : V) (us vs : List V) : zipAlt x y us vs ≠ [] := by
  cases us <;> cases vs <;> simp [zipAlt]

private lemma zipAlt_head {V : Type*} (x y : V) (us vs : List V) :
    (zipAlt x y us vs).head (zipAlt_ne_nil x y us vs) = x := by
  cases us <;> cases vs <;> simp [zipAlt]

private lemma zipAlt_spec {V : Type*} (D : Digraph V) {X Y : Finset V}
    (hXY : ∀ u ∈ X, ∀ v ∈ Y, D.Adj u v) (x y : V) (us vs : List V)
    (hlen : us.length = vs.length) (hndu : (x :: us).Nodup) (hndv : (y :: vs).Nodup)
    (hX : ∀ u ∈ x :: us, u ∈ X) (hY : ∀ v ∈ y :: vs, v ∈ Y) (hdisj : Disjoint X Y) :
    let P := zipAlt x y us vs
    P.getLast (zipAlt_ne_nil x y us vs) = y ∧ P.length = 2 * us.length + 2 ∧
      (∀ z ∈ P, z ∈ x :: us ∨ z ∈ y :: vs) ∧ P.Nodup ∧ D.IsAlternatingDirs true P := by
  induction us generalizing x vs with
  | nil =>
    cases vs with
    | nil =>
      have hxy : x ≠ y := fun h ↦ disjoint_left.mp hdisj (hX x (by simp)) (h ▸ hY y (by simp))
      refine ⟨rfl, rfl, fun z hz ↦ ?_, by simp [zipAlt, hxy],
        ⟨hXY x (hX x (by simp)) y (hY y (by simp)), trivial⟩⟩
      rcases (by simpa [zipAlt] using hz : z = x ∨ z = y) with rfl | rfl <;> simp
    | cons _ _ => simp at hlen
  | cons u us' ih =>
    cases vs with
    | nil => simp at hlen
    | cons v vs' =>
      have hX' : ∀ a ∈ u :: us', a ∈ X := fun a ha ↦ hX a (List.mem_cons_of_mem _ ha)
      have hY' : ∀ b ∈ y :: vs', b ∈ Y := fun b hb ↦ (List.mem_cons.mp hb).elim
        (fun h ↦ h ▸ hY y (by simp)) (fun hb' ↦ hY b (by simp [hb']))
      obtain ⟨hlast_tl, hlen_tl, hmem_tl, hnd_tl, halt_tl⟩ :=
        ih u vs' (by simpa using hlen) (List.nodup_cons.mp hndu).2 (List.nodup_cons.mpr
          ⟨fun hy ↦ (List.nodup_cons.mp hndv).1 (List.mem_cons_of_mem _ hy),
            (List.nodup_cons.mp (List.nodup_cons.mp hndv).2).2⟩) hX' hY'
      have hx_tl : x ∉ zipAlt u y us' vs' := fun hx ↦ (hmem_tl x hx).elim
        (List.nodup_cons.mp hndu).1 fun h ↦ disjoint_left.mp hdisj (hX x (by simp)) (hY' x h)
      have hv_tl : v ∉ zipAlt u y us' vs' := fun hv ↦ (hmem_tl v hv).elim
        (fun h ↦ disjoint_left.mp hdisj (hX' v h) (hY v (by simp))) fun hvv ↦
        (List.mem_cons.mp hvv).elim (fun hvy ↦ (List.nodup_cons.mp hndv).1 (hvy ▸ by simp))
          (List.nodup_cons.mp (List.nodup_cons.mp hndv).2).1
      have hxv : x ≠ v := fun h ↦ disjoint_left.mp hdisj (hX x (by simp)) (h ▸ hY v (by simp))
      have halt : D.IsAlternatingDirs true (zipAlt x y (u :: us') (v :: vs')) := by
        cases hzip : zipAlt u y us' vs' with
        | nil => exact (zipAlt_ne_nil u y us' vs' hzip).elim
        | cons w rest =>
          have hwu : w = u := by simpa [hzip] using zipAlt_head u y us' vs'
          dsimp only [zipAlt]; rw [hzip, hwu]
          exact ⟨hXY x (hX x (by simp)) v (hY v (by simp)),
            hXY u (hX u (by simp)) v (hY v (by simp)), by simpa [hzip, hwu] using halt_tl⟩
      refine ⟨?_, by simp only [zipAlt, List.length_cons, hlen_tl]; ring, fun z hz ↦ ?_,
        ?_, halt⟩
      · dsimp only [zipAlt]
        rw [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_cons (zipAlt_ne_nil _ _ _ _)]
        exact hlast_tl
      · rcases (by simpa [zipAlt] using hz :
            z = x ∨ z = v ∨ z ∈ zipAlt u y us' vs') with rfl | rfl | hz'
        · exact .inl List.mem_cons_self
        · exact .inr (by simp)
        · exact (hmem_tl z hz').elim (fun hu ↦ .inl (List.mem_cons_of_mem _ hu))
            (fun hv ↦ (List.mem_cons.mp hv).elim (fun h ↦ .inr (h ▸ by simp))
              (fun hv' ↦ .inr (by simp [hv'])))
      · simp only [zipAlt, List.nodup_cons]; exact ⟨by simp [hxv, hx_tl], hv_tl, hnd_tl⟩

private lemma isAlternatingDirs_append_tail {V : Type*} (D : Digraph V) {P ys : List V} {k : ℕ}
    (hlen : P.length = 2 * k + 1) (hne : P ≠ [])
    (hP : D.IsAlternatingDirs true P) (hys : D.IsAlternatingDirs true (P.getLast hne :: ys)) :
    D.IsAlternatingDirs true (P ++ ys) := by
  cases k with
  | zero => rcases P with _ | ⟨a, _ | _⟩ <;> simp at hlen; simpa using hys
  | succ k' =>
    have hne' : P.dropLast ≠ [] :=
      List.ne_nil_of_length_pos (by rw [List.length_dropLast, hlen]; omega)
    have hsplit : P.dropLast ++ [P.getLast hne] = P := List.dropLast_append_getLast hne
    have happ := (hsplit.symm ▸ hP).append hne' hys (by simp [List.length_dropLast, hlen])
    rwa [← List.singleton_append, ← List.append_assoc, hsplit] at happ

private lemma mem_sdiff_of_card_lt {V : Type*} {A B : Finset V} (hlt : #B < #A) :
    ∃ v ∈ A, v ∉ B := by
  classical
  by_contra h; push Not at h; exact (not_le.mpr hlt) (card_le_card h)

private lemma card_filter_sdiff_ge {V : Type*} [DecidableEq V] (A S : Finset V) (p : V → Prop)
    [DecidablePred p] :
    (#(A.filter p) : ℝ) - (#S : ℝ) ≤ (#((A \ S).filter p) : ℝ) := by
  have hsub : A.filter p ⊆ (A \ S).filter p ∪ S := fun v hv ↦ by
    rcases mem_filter.mp hv with ⟨hvA, hp⟩
    by_cases hvS : v ∈ S <;> simp [mem_union, mem_filter, mem_sdiff, hvA, hp, hvS]
  have hcard : (#(A.filter p) : ℝ) ≤ (#((A \ S).filter p) : ℝ) + (#S : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  linarith

private lemma pick_in_good {V : Type*} (D : Digraph V) [DecidableRel D.Adj]
    {ε d : ℝ} {X Y A B : Finset V} {n : ℕ}
    (hε : 0 < ε) (hd1 : d ≤ 1) (h2 : 2 * ε ≤ d) (hXn : #X = n) (hYn : #Y = n)
    (hR : IsPaperDirRegular D ε X Y) (hd : d ≤ D.dirPairDensity X Y)
    (hA : A ⊆ X) (hB : B ⊆ Y)
    (hA_gt : ε * (n : ℝ) / (d - ε) < (#A : ℝ)) (hB_gt : ε * (n : ℝ) < (#B : ℝ)) :
    ∃ v ∈ B, ε * (n : ℝ) < (#(A.filter fun u ↦ D.Adj u v) : ℝ) := by
  have hd_pos : 0 < d - ε := by linarith
  have hA_pos : 0 < #A := by exact_mod_cast (div_nonneg (by positivity) hd_pos.le).trans_lt hA_gt
  have hY_pos : 0 < #Y := lt_of_lt_of_le
    (by exact_mod_cast (by positivity : (0 : ℝ) ≤ ε * n).trans_lt hB_gt) (card_le_card hB)
  have hA_en : ε * (#X : ℝ) ≤ (#A : ℝ) := by
    rw [hXn]; exact ((le_div_iff₀ hd_pos).mpr
      (mul_le_of_le_one_right (by positivity) (by linarith))).trans hA_gt.le
  have hBad := card_filter_in_lt_of_isPaperDirRegular D hε hR hd hA hA_en hA_pos hY_pos
  rw [hYn] at hBad
  obtain ⟨v, hvB, hv_nb⟩ := mem_sdiff_of_card_lt (by exact_mod_cast hBad.trans hB_gt)
  refine ⟨v, hvB, ?_⟩
  have hdm : ε * (n : ℝ) < (#A : ℝ) * (d - ε) := (div_lt_iff₀ hd_pos).mp hA_gt
  have hge : (d - ε) * (#A : ℝ) ≤ (#(A.filter fun u ↦ D.Adj u v) : ℝ) :=
    by_contra fun hlt ↦ hv_nb (mem_filter.mpr ⟨hB hvB, lt_of_not_ge hlt⟩)
  linarith

private lemma pick_out_good {V : Type*} (D : Digraph V) [DecidableRel D.Adj]
    {ε d : ℝ} {X Y A B : Finset V} {n : ℕ}
    (hε : 0 < ε) (hd1 : d ≤ 1) (h2 : 2 * ε ≤ d) (hXn : #X = n) (hYn : #Y = n)
    (hR : IsPaperDirRegular D ε X Y) (hd : d ≤ D.dirPairDensity X Y)
    (hA : A ⊆ X) (hB : B ⊆ Y)
    (hB_gt : ε * (n : ℝ) / (d - ε) < (#B : ℝ)) (hA_gt : ε * (n : ℝ) < (#A : ℝ)) :
    ∃ u ∈ A, ε * (n : ℝ) < (#(B.filter fun v ↦ D.Adj u v) : ℝ) := by
  let _inst : DecidableRel D.reverse.Adj := fun u v ↦ inferInstanceAs (Decidable (D.Adj v u))
  exact pick_in_good D.reverse hε hd1 h2 hYn hXn ((isPaperDirRegular_reverse D ε Y X).mpr hR)
    (by simpa [dirPairDensity_reverse] using hd) hB hA hB_gt hA_gt

private lemma greedy_altPath_loop {V : Type*} [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj]
    {ε d : ℝ} {X Y X' Y' X_star : Finset V} {n : ℕ} {x y : V}
    (hε : 0 < ε) (hd5 : 5 * ε ≤ d) (hXn : #X = n) (hYn : #Y = n)
    (hR : IsPaperDirRegular D ε X Y) (hd : d ≤ D.dirPairDensity X Y) :
    ∀ (m k : ℕ) (P : List V) (Xbar Ybar : Finset V) (x_cur : V) (hne : P ≠ []),
      #(X \ Xbar) = m → Xbar ⊆ X → Ybar ⊆ Y → X' ⊆ Xbar → X_star ⊆ Xbar → Y' ⊆ Ybar →
      y ∈ Ybar → #Ybar + 1 ≤ #Xbar → #Xbar ≤ #X' + #X_star + 1 + k →
      P.Nodup → P.head hne = x → P.getLast hne = x_cur → x_cur ∈ X →
      P.length = 2 * k + 1 → D.IsAlternatingDirs true P →
      (∀ v ∈ P, v ∈ (X \ X') ∪ (Y \ Y')) → (∀ v ∈ P, v ∈ Xbar ∪ Ybar) →
      (∀ v ∈ P, v ∉ X_star) → y ∉ P →
      ε * (n : ℝ) < (#((Y \ Ybar).filter fun v ↦ D.Adj x_cur v) : ℝ) →
      ∃ (k' : ℕ) (P' : List V) (Xbar' Ybar' : Finset V) (x' : V) (hne' : P' ≠ []),
        Xbar' ⊆ X ∧ Ybar' ⊆ Y ∧ X_star ⊆ Xbar' ∧ Y' ⊆ Ybar' ∧ y ∈ Ybar' ∧
        #Xbar' ≤ #X' + #X_star + 1 + k' ∧ P'.Nodup ∧ P'.head hne' = x ∧ P'.getLast hne' = x' ∧
        x' ∈ X ∧ P'.length = 2 * k' + 1 ∧ D.IsAlternatingDirs true P' ∧
        (∀ v ∈ P', v ∈ (X \ X') ∪ (Y \ Y')) ∧ (∀ v ∈ P', v ∈ Xbar' ∪ Ybar') ∧
        (∀ v ∈ P', v ∉ X_star) ∧ y ∉ P' ∧
        ε * (n : ℝ) < (#((Y \ Ybar').filter fun v ↦ D.Adj x' v) : ℝ) ∧
        (#(X \ Xbar') : ℝ) ≤ ε * (n : ℝ) / (d - ε) := by
  intro m; induction m using Nat.strongRecOn with
  | ind m ih =>
    intro k P Xbar Ybar x_cur hne hm hXbar hYbar hX'b hXs hY'b hyb hYX hXk
      hnd hhead hlast hxcur hlen halt hmemP hmemB hnotXs hny hdeg
    by_cases hstop : (#(X \ Xbar) : ℝ) ≤ ε * (n : ℝ) / (d - ε)
    · exact ⟨k, P, Xbar, Ybar, x_cur, hne, hXbar, hYbar, hXs, hY'b, hyb, hXk, hnd, hhead,
        hlast, hxcur, hlen, halt, hmemP, hmemB, hnotXs, hny, hdeg, hstop⟩
    have hd1 : d ≤ 1 := hd.trans (dirPairDensity_le_one D X Y)
    have hXrem_gt : ε * (n : ℝ) / (d - ε) < (#(X \ Xbar) : ℝ) := lt_of_not_ge hstop
    have hXrem_pos : 0 < #(X \ Xbar) := by
      exact_mod_cast (div_nonneg (by positivity) (by linarith : (0 : ℝ) < d - ε).le).trans_lt
        hXrem_gt
    obtain ⟨y₁, hy₁_mem, hy₁_deg⟩ := pick_in_good D hε hd1 (by linarith) hXn hYn hR hd
      sdiff_subset ((filter_subset _ _).trans sdiff_subset) hXrem_gt hdeg
    obtain ⟨⟨hy₁_Y, hy₁_notYbar⟩, hxy₁⟩ := by simpa [mem_filter, mem_sdiff] using hy₁_mem
    let Ybar' := insert y₁ Ybar
    have hYbar' : Ybar' ⊆ Y := insert_subset_iff.mpr ⟨hy₁_Y, hYbar⟩
    have hYbar'_card : #Ybar' = #Ybar + 1 := card_insert_of_notMem hy₁_notYbar
    have hYrem'_ge : #(X \ Xbar) ≤ #(Y \ Ybar') := by
      rw [card_sdiff_of_subset hXbar, card_sdiff_of_subset hYbar', hXn, hYn, hYbar'_card]; omega
    obtain ⟨x₁, hx₁_mem, hx₁_deg⟩ := pick_out_good D hε hd1 (by linarith) hXn hYn hR hd
      ((filter_subset _ _).trans sdiff_subset) sdiff_subset
      (hXrem_gt.trans_le (Nat.cast_le.mpr hYrem'_ge)) hy₁_deg
    obtain ⟨⟨hx₁_X, hx₁_notXbar⟩, hx₁y₁⟩ := by simpa [mem_filter, mem_sdiff] using hx₁_mem
    let Xbar' := insert x₁ Xbar; let P' := P ++ [y₁, x₁]
    have hXbar' : Xbar' ⊆ X := insert_subset_iff.mpr ⟨hx₁_X, hXbar⟩
    have hXbar'_card : #Xbar' = #Xbar + 1 := card_insert_of_notMem hx₁_notXbar
    have hXrem'_card : #(X \ Xbar') = m - 1 := by
      rw [← hm, card_sdiff_of_subset hXbar, card_sdiff_of_subset hXbar', hXbar'_card]
      have : #Xbar + 1 ≤ #X := hXbar'_card ▸ card_le_card hXbar'; omega
    have hne' : P' ≠ [] := by simp [P']
    have hy₁_notP : y₁ ∉ P := fun hP ↦ (mem_union.mp (hmemB y₁ hP)).elim
      (fun hb ↦ disjoint_left.mp hR.disjoint (hXbar hb) hy₁_Y) hy₁_notYbar
    have hx₁_notP : x₁ ∉ P := fun hP ↦ (mem_union.mp (hmemB x₁ hP)).elim hx₁_notXbar
      (fun hb ↦ disjoint_left.mp hR.disjoint hx₁_X (hYbar hb))
    have hnd' : P'.Nodup := List.nodup_append.mpr ⟨hnd, List.nodup_cons.mpr ⟨fun h ↦
      disjoint_left.mp hR.disjoint hx₁_X ((List.mem_singleton.mp h) ▸ hy₁_Y),
      List.nodup_singleton _⟩, fun a ha b hb heq ↦ by
        rcases (by simpa using hb : b = y₁ ∨ b = x₁) with rfl | rfl <;>
          [exact hy₁_notP (heq ▸ ha); exact hx₁_notP (heq ▸ ha)]⟩
    refine ih (m - 1) (by rw [← hm]; omega) (k + 1) P' Xbar' Ybar' x₁ hne' hXrem'_card
      hXbar' hYbar' (hX'b.trans (subset_insert _ _)) (hXs.trans (subset_insert _ _))
      (hY'b.trans (subset_insert _ _)) (mem_insert_of_mem hyb) (by omega) (by omega)
      hnd' (by simpa [P', List.head_append_of_ne_nil hne] using hhead)
      (by simp [P', List.getLast_append_of_ne_nil]) hx₁_X (by simp [P', hlen]; omega)
      (isAlternatingDirs_append_tail D hlen hne halt (hlast ▸ ⟨hxy₁, hx₁y₁, trivial⟩))
      (fun v hv ↦ (List.mem_append.mp hv).elim (hmemP v) fun hv2 ↦ by
        rcases (by simpa using hv2 : v = y₁ ∨ v = x₁) with rfl | rfl
        · exact mem_union_right _ (mem_sdiff.mpr ⟨hy₁_Y, fun h ↦ hy₁_notYbar (hY'b h)⟩)
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hx₁_X, fun h ↦ hx₁_notXbar (hX'b h)⟩))
      (fun v hv ↦ (List.mem_append.mp hv).elim (fun h ↦ by
        rcases mem_union.mp (hmemB v h) with h1 | h1 <;> simp [Xbar', Ybar', h1])
        (fun hv2 ↦ by rcases (by simpa using hv2 : v = y₁ ∨ v = x₁) with rfl | rfl <;>
          simp [Xbar', Ybar']))
      (fun v hv hvXs ↦ (List.mem_append.mp hv).elim (fun hP ↦ hnotXs v hP hvXs) fun hv2 ↦ by
        rcases (by simpa using hv2 : v = y₁ ∨ v = x₁) with rfl | rfl
        · exact disjoint_left.mp hR.disjoint (hXbar (hXs hvXs)) hy₁_Y
        · exact hx₁_notXbar (hXs hvXs))
      (fun hyP' ↦ (List.mem_append.mp hyP').elim hny fun hy2 ↦ by
        rcases (by simpa using hy2 : y = y₁ ∨ y = x₁) with rfl | rfl
        · exact hy₁_notYbar hyb
        · exact disjoint_left.mp hR.disjoint hx₁_X (hYbar hyb)) hx₁_deg

/-- **Long anti-directed path in a regular pair (edge-count bound)**: for `ε > 0`, `5 * ε ≤ d`, an
`ε`-regular pair `(X, Y)` of equal size `n` and density at least `d`, bad sets `X' ⊆ X` and
`Y' ⊆ Y` of size `< ε * n`, endpoints `x ∈ X \ X'`, `y ∈ Y \ Y'` of respective out- and
in-degree at least `(d - ε) * n`, and `1 ≤ ε * n`, there exists an even-length anti-directed path
`P` in `(X \ X') ∪ (Y \ Y')` starting at `x` with `x → p₁`, ending at `y`, and satisfying
`(1 - ε / (d - ε) - 3 * ε) * (#X + #Y) ≤ P.length - 1`. -/
theorem exists_antiDirectedPath_in_dirRegularPair_of_one_le {V : Type*} [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj]
    {ε d : ℝ} {X Y X' Y' : Finset V} {n : ℕ}
    (hε : 0 < ε) (hd5 : 5 * ε ≤ d) (hXn : #X = n) (hYn : #Y = n)
    (hR : IsPaperDirRegular D ε X Y) (hd : d ≤ D.dirPairDensity X Y)
    (hX' : X' ⊆ X) (hY' : Y' ⊆ Y)
    (hX'card : (#X' : ℝ) < ε * (n : ℝ)) (hY'card : (#Y' : ℝ) < ε * (n : ℝ))
    {x y : V} (hx : x ∈ X \ X') (hy : y ∈ Y \ Y')
    (hxdeg : (d - ε) * (n : ℝ) ≤ (#(Y.filter fun v ↦ D.Adj x v) : ℝ))
    (hydeg : (d - ε) * (n : ℝ) ≤ (#(X.filter fun u ↦ D.Adj u y) : ℝ))
    (hlarge : 1 ≤ ε * (n : ℝ)) :
    ∃ P : List V,
      D.IsAntiDirectedPath P ∧ D.IsAlternatingDirs true P ∧ Even P.length ∧
        (∀ v ∈ P, v ∈ (X \ X') ∪ (Y \ Y')) ∧
        (∀ hne : P ≠ [], P.head hne = x) ∧ (∀ hne : P ≠ [], P.getLast hne = y) ∧
        (1 - ε / (d - ε) - 3 * ε) * ((#X : ℝ) + (#Y : ℝ)) ≤ ((P.length - 1 : ℕ) : ℝ) := by
  have hxX : x ∈ X := (mem_sdiff.mp hx).1; have hxX' : x ∉ X' := (mem_sdiff.mp hx).2
  have hyY : y ∈ Y := (mem_sdiff.mp hy).1; have hyY' : y ∉ Y' := (mem_sdiff.mp hy).2
  have h4n : 4 * ε * (n : ℝ) ≤ (d - ε) * (n : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  let r : ℕ := ⌈ε * (n : ℝ)⌉₊
  have hr_ge : ε * (n : ℝ) ≤ (r : ℝ) := Nat.le_ceil _
  have hr_lt : (r : ℝ) < ε * (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  let N_y := (X \ insert x X').filter fun u ↦ D.Adj u y
  have hNy_ge : r ≤ #N_y := by
    have := card_filter_sdiff_ge X (insert x X') (fun u ↦ D.Adj u y)
    have : (#(insert x X') : ℝ) = (#X' : ℝ) + 1 := by exact_mod_cast card_insert_of_notMem hxX'
    exact Nat.le_of_lt_succ (by exact_mod_cast (by linarith : (r : ℝ) < (#N_y : ℝ) + 1))
  obtain ⟨X_star, hXs_sub, hXs_card⟩ := exists_subset_card_eq hNy_ge
  have hx_not_Xs : x ∉ X_star := fun h ↦
    (mem_sdiff.mp (mem_filter.mp (hXs_sub h)).1).2 (mem_insert_self _ _)
  let Xbar₀ := insert x (X' ∪ X_star); let Ybar₀ := insert y Y'
  have hYX₀ : #Ybar₀ + 1 ≤ #Xbar₀ := by
    have hc := card_le_card (insert_subset_insert x (subset_union_right (s₁ := X') (s₂ := X_star)))
    rw [card_insert_of_notMem hx_not_Xs, hXs_card] at hc
    change r + 1 ≤ #Xbar₀ at hc
    have : #Y' < r := by exact_mod_cast hY'card.trans_le hr_ge
    rw [card_insert_of_notMem hyY']; omega
  have hXk₀ : #Xbar₀ ≤ #X' + #X_star + 1 + 0 := by
    have := card_insert_le x (X' ∪ X_star); have := card_union_le X' X_star
    dsimp only [Xbar₀]; omega
  have hx_deg₀ : ε * (n : ℝ) < (#((Y \ Ybar₀).filter fun v ↦ D.Adj x v) : ℝ) := by
    have := card_filter_sdiff_ge Y Ybar₀ (fun v ↦ D.Adj x v)
    have : (#Ybar₀ : ℝ) = (#Y' : ℝ) + 1 := by exact_mod_cast card_insert_of_notMem hyY'
    linarith
  obtain ⟨k', P', Xbar', Ybar', x', hne', hXbar'_sub, _, _, hY'_sub, hy'_mem,
      hXk', hnd', hhead', hlast', _, hlen', halt', hmemP', hmemB', hnotXs', hny',
      hx'_deg, hstop⟩ :=
    greedy_altPath_loop D hε hd5 hXn hYn hR hd #(X \ Xbar₀) 0 [x] Xbar₀ Ybar₀ x (by simp) rfl
      (insert_subset_iff.mpr ⟨hxX, union_subset hX' fun u hu ↦
        (mem_sdiff.mp (mem_filter.mp (hXs_sub hu)).1).1⟩)
      (insert_subset_iff.mpr ⟨hyY, hY'⟩) (subset_union_left.trans (subset_insert _ _))
      (subset_union_right.trans (subset_insert _ _)) (Subset.rfl.trans (subset_insert _ _))
      (mem_insert_self _ _) hYX₀ hXk₀ (by simp) rfl rfl hxX rfl trivial
      (fun v hv ↦ (List.mem_singleton.mp hv) ▸ mem_union_left _ hx)
      (fun v hv ↦ (List.mem_singleton.mp hv) ▸ mem_union_left _ (mem_insert_self _ _))
      (fun v hv ↦ (List.mem_singleton.mp hv) ▸ hx_not_Xs)
      (fun hyx ↦ disjoint_left.mp hR.disjoint hxX ((by simpa using hyx : y = x) ▸ hyY)) hx_deg₀
  set S_end := (Y \ Ybar').filter fun v ↦ D.Adj x' v
  have hreg_end := (isPaperDirRegular_iff.mp hR).2
    (fun u hu ↦ (mem_sdiff.mp (mem_filter.mp (hXs_sub hu)).1).1)
    ((filter_subset _ _).trans sdiff_subset) (by rw [hXn, hXs_card]; exact hr_ge)
    (hYn.symm ▸ hx'_deg.le)
  have harc_end : 0 < D.arcCountBetween X_star S_end := by
    have hdens_pos : 0 < D.dirPairDensity X_star S_end := by linarith [(abs_le.mp hreg_end).2]
    by_contra h0; simp [dirPairDensity_def, Nat.eq_zero_of_not_pos h0] at hdens_pos
  rw [arcCountBetween_eq_card_filter, card_pos] at harc_end
  obtain ⟨⟨x'', y_star⟩, hpair⟩ := harc_end
  obtain ⟨⟨hx''_Xs, hy_star_S⟩, hx''y_star⟩ := by simpa [mem_filter, mem_product] using hpair
  obtain ⟨⟨hy_star_Y, hy_star_notYb⟩, hx'y_star⟩ := by
    simpa [S_end, mem_filter, mem_sdiff] using hy_star_S
  have hx''_mem := hXs_sub hx''_Xs
  have hx''_X : x'' ∈ X := (mem_sdiff.mp (mem_filter.mp hx''_mem).1).1
  have hy_star_notP : y_star ∉ P' := fun h ↦ (mem_union.mp (hmemB' y_star h)).elim
    (fun hb ↦ disjoint_left.mp hR.disjoint (hXbar'_sub hb) hy_star_Y) hy_star_notYb
  let P := P' ++ [y_star, x'', y]
  have hne : P ≠ [] := by simp [P]
  have hnd : P.Nodup := List.nodup_append.mpr ⟨hnd', List.nodup_cons.mpr ⟨fun h ↦ by
    rcases (by simpa using h : y_star = x'' ∨ y_star = y) with he | he
    · exact disjoint_left.mp hR.disjoint hx''_X (he ▸ hy_star_Y)
    · exact hy_star_notYb (he ▸ hy'_mem),
    List.nodup_cons.mpr ⟨fun h ↦ disjoint_left.mp hR.disjoint hx''_X
      ((List.mem_singleton.mp h) ▸ hyY), List.nodup_singleton _⟩⟩, fun a ha b hb heq ↦ by
      rcases (by simpa using hb : b = y_star ∨ b = x'' ∨ b = y) with h | h | h
      · exact hy_star_notP ((heq.trans h) ▸ ha)
      · exact hnotXs' x'' ((heq.trans h) ▸ ha) hx''_Xs
      · exact hny' ((heq.trans h) ▸ ha)⟩
  have halt : D.IsAlternatingDirs true P := isAlternatingDirs_append_tail D hlen' hne' halt'
    (hlast' ▸ ⟨hx'y_star, hx''y_star, (mem_filter.mp hx''_mem).2, trivial⟩)
  have hlenP : P.length = 2 * k' + 4 := by simp [P, hlen']
  have hlen_lb :
      (1 - ε / (d - ε) - 3 * ε) * ((#X : ℝ) + (#Y : ℝ)) ≤ ((P.length - 1 : ℕ) : ℝ) := by
    have h1 : (#(X \ Xbar') : ℝ) = (n : ℝ) - (#Xbar' : ℝ) := by
      rw [card_sdiff_of_subset hXbar'_sub, hXn]
      exact Nat.cast_sub (hXn ▸ card_le_card hXbar'_sub)
    have h2 : (#Xbar' : ℝ) ≤ (#X' : ℝ) + (r : ℝ) + 1 + (k' : ℝ) := by
      exact_mod_cast hXs_card ▸ hXk'
    have h3 : ((P.length - 1 : ℕ) : ℝ) = 2 * (k' : ℝ) + 3 := by
      rw [Nat.cast_sub (by omega : 1 ≤ P.length), hlenP]; push_cast; ring
    have h4 : (1 - ε / (d - ε) - 3 * ε) * ((#X : ℝ) + (#Y : ℝ)) =
        2 * (n : ℝ) - 2 * (ε * (n : ℝ) / (d - ε)) - 6 * (ε * (n : ℝ)) := by rw [hXn, hYn]; ring
    rw [h3, h4]; linarith
  exact ⟨P, ⟨hne, hnd, true, halt⟩, halt, ⟨k' + 2, by omega⟩, fun v hv ↦
      (List.mem_append.mp hv).elim (hmemP' v) fun hv3 ↦ by
        rcases (by simpa using hv3 : v = y_star ∨ v = x'' ∨ v = y) with rfl | rfl | rfl
        · exact mem_union_right _ (mem_sdiff.mpr ⟨hy_star_Y, fun h ↦ hy_star_notYb (hY'_sub h)⟩)
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hx''_X, fun h ↦
            (mem_sdiff.mp (mem_filter.mp hx''_mem).1).2 (mem_insert_of_mem h)⟩)
        · exact mem_union_right _ hy,
    fun _ ↦ by simpa [P, List.head_append_of_ne_nil hne'] using hhead',
    fun _ ↦ by simp [P, List.getLast_append_of_ne_nil], hlen_lb⟩

/-- **Long anti-directed path in a regular pair**: for `ε > 0`, `5 * ε ≤ d`, an `ε`-regular pair
`(X, Y)` of equal size `n` and density at least `d`, bad sets `X' ⊆ X` and `Y' ⊆ Y` of size
`< ε * n`, and endpoints `x ∈ X \ X'`, `y ∈ Y \ Y'` of respective out- and in-degree at least
`(d - ε) * n`, there exists an even-length anti-directed path `P` in `(X \ X') ∪ (Y \ Y')`
starting at `x` with `x → p₁`, ending at `y`, and satisfying
`(1 - ε / (d - ε) - 3 * ε) * (#X + #Y) ≤ P.length`. -/
theorem exists_antiDirectedPath_in_dirRegularPair {V : Type*} [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj]
    {ε d : ℝ} {X Y X' Y' : Finset V} {n : ℕ}
    (hε : 0 < ε) (hd5 : 5 * ε ≤ d) (hXn : #X = n) (hYn : #Y = n)
    (hR : IsPaperDirRegular D ε X Y) (hd : d ≤ D.dirPairDensity X Y)
    (hX' : X' ⊆ X) (hY' : Y' ⊆ Y)
    (hX'card : (#X' : ℝ) < ε * (n : ℝ)) (hY'card : (#Y' : ℝ) < ε * (n : ℝ))
    {x y : V} (hx : x ∈ X \ X') (hy : y ∈ Y \ Y')
    (hxdeg : (d - ε) * (n : ℝ) ≤ (#(Y.filter fun v ↦ D.Adj x v) : ℝ))
    (hydeg : (d - ε) * (n : ℝ) ≤ (#(X.filter fun u ↦ D.Adj u y) : ℝ)) :
    ∃ P : List V,
      D.IsAntiDirectedPath P ∧ D.IsAlternatingDirs true P ∧ Even P.length ∧
        (∀ v ∈ P, v ∈ (X \ X') ∪ (Y \ Y')) ∧
        (∀ hne : P ≠ [], P.head hne = x) ∧ (∀ hne : P ≠ [], P.getLast hne = y) ∧
        (1 - ε / (d - ε) - 3 * ε) * ((#X : ℝ) + (#Y : ℝ)) ≤ (P.length : ℝ) := by
  by_cases hsmall : ε * (n : ℝ) < 1
  · have hX'_0 : X' = ∅ :=
      card_eq_zero.mp (Nat.lt_one_iff.mp (by exact_mod_cast hX'card.trans hsmall))
    have hY'_0 : Y' = ∅ :=
      card_eq_zero.mp (Nat.lt_one_iff.mp (by exact_mod_cast hY'card.trans hsmall))
    have hxX : x ∈ X := (mem_sdiff.mp hx).1; have hyY : y ∈ Y := (mem_sdiff.mp hy).1
    have hadj : ∀ u ∈ X, ∀ v ∈ Y, D.Adj u v := fun u hu v hv ↦ by
      have hreg := (isPaperDirRegular_iff.mp hR).2 (singleton_subset_iff.mpr hu)
        (singleton_subset_iff.mpr hv) (by rw [hXn, card_singleton]; exact_mod_cast hsmall.le)
        (by rw [hYn, card_singleton]; exact_mod_cast hsmall.le)
      have hdens : 0 < D.dirPairDensity {u} {v} := by linarith [(abs_le.mp hreg).2]
      have harc : 0 < D.arcCountBetween {u} {v} := by
        by_contra h0; simp [dirPairDensity_def, Nat.eq_zero_of_not_pos h0] at hdens
      rw [arcCountBetween_eq_card_filter, card_pos] at harc
      obtain ⟨p, hp⟩ := harc; rcases mem_filter.mp hp with ⟨hp_prod, hp_adj⟩
      rcases mem_product.mp hp_prod with ⟨hp1, hp2⟩
      rw [mem_singleton] at hp1 hp2; rwa [← hp1, ← hp2]
    let us := (X.erase x).toList; let vs := (Y.erase y).toList
    have hX_mem : ∀ u ∈ x :: us, u ∈ X := fun u hu ↦
      (List.mem_cons.mp hu).elim (fun h ↦ h ▸ hxX) (fun h ↦ erase_subset _ _ (mem_toList.mp h))
    have hY_mem : ∀ v ∈ y :: vs, v ∈ Y := fun v hv ↦
      (List.mem_cons.mp hv).elim (fun h ↦ h ▸ hyY) (fun h ↦ erase_subset _ _ (mem_toList.mp h))
    obtain ⟨hlast, hlenP_us, hmemP, hnd, halt⟩ := zipAlt_spec D hadj x y us vs
      (by rw [length_toList, length_toList, card_erase_of_mem hxX,
        card_erase_of_mem hyY, hXn, hYn])
      (List.nodup_cons.mpr ⟨fun h ↦ (mem_erase.mp (mem_toList.mp h)).1 rfl, nodup_toList _⟩)
      (List.nodup_cons.mpr ⟨fun h ↦ (mem_erase.mp (mem_toList.mp h)).1 rfl, nodup_toList _⟩)
      hX_mem hY_mem hR.disjoint
    have hlenP : (zipAlt x y us vs).length = 2 * n := by
      have : 1 ≤ n := by rw [← hXn]; exact card_pos.mpr ⟨x, hxX⟩
      rw [hlenP_us, length_toList, card_erase_of_mem hxX, hXn]; omega
    have hcoef : 1 - ε / (d - ε) - 3 * ε ≤ 1 := by
      have : 0 ≤ ε / (d - ε) := div_nonneg hε.le (by linarith); linarith
    refine ⟨zipAlt x y us vs, ⟨zipAlt_ne_nil x y us vs, hnd, true, halt⟩, halt,
      ⟨n, by rw [hlenP]; omega⟩, fun z hz ↦ (hmemP z hz).elim
        (fun hzX ↦ mem_union_left _ (mem_sdiff.mpr ⟨hX_mem z hzX, by simp [hX'_0]⟩))
        (fun hzY ↦ mem_union_right _ (mem_sdiff.mpr ⟨hY_mem z hzY, by simp [hY'_0]⟩)),
      fun _ ↦ zipAlt_head x y us vs, fun _ ↦ hlast, ?_⟩
    rw [hlenP, hXn, hYn]
    exact (mul_le_mul_of_nonneg_right hcoef (by positivity)).trans_eq (by push_cast; ring)
  · obtain ⟨P, hP, halt, hev, hmem, hhead, hlast, hlen⟩ :=
      exists_antiDirectedPath_in_dirRegularPair_of_one_le D hε hd5 hXn hYn hR hd hX' hY'
        hX'card hY'card hx hy hxdeg hydeg (not_lt.mp hsmall)
    exact ⟨P, hP, halt, hev, hmem, hhead, hlast,
      hlen.trans (Nat.cast_le.mpr (Nat.sub_le P.length 1))⟩

end LongPathInRegularPairs

end Papers.arxiv_2403_19312
