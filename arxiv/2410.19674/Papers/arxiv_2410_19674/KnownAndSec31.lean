module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maurice Genevieva Almeida, Tarkeshwar
   Singh, "Some Results on Local Distance Antimagic Chromatic Number of Graphs",
   arXiv:2410.19674, https://arxiv.org/abs/2410.19674. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.SimpleGraph.NeighborhoodBalanced.Families
public import PaperLib.Combinatorics.Ramsey.FriendshipGraph
public import PaperLib.Combinatorics.SimpleGraph.LocalDistanceAntimagic
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import PaperLib.Combinatorics.WeightedSpectrum.Graphs

import PaperLib.Combinatorics.StructuralDecomposition.Cograph

/-!
# Known Results and Section 3.1 (`arXiv:2410.19674`)

Formalization of the cited known results from Section 2 (`\label{nalliahleaf}`, complete graph)
and the
two solutions to Handa's existence problem in Section 3.1 of Almeida and Singh,
*"Some Results on Local Distance Antimagic Chromatic Number of Graphs"* (`arXiv:2410.19674`,
`work1.tex` lines 62–64, 100–121, 128–140).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2410_19674

open SimpleGraph PaperLib.SimpleGraph

/-! ### Section 2: Known Results -/

/-- The support-vertex cardinality of any simple graph equals the cardinality of the set of
open neighborhoods `T.neighborSet l` of its leaves `l`. -/
theorem ncard_image_neighborSet_leaf_eq_ncard_supportVertex {V : Type*} (T : SimpleGraph V) :
    {s : V | T.IsSupportVertex s}.ncard =
      (Set.image (fun l : {l : V // T.IsLeaf l} ↦ T.neighborSet l.1) Set.univ).ncard := by
  have himg : Set.image (fun l : {l : V // T.IsLeaf l} ↦ T.neighborSet l.1) Set.univ =
      Set.image (fun s : V ↦ ({s} : Set V)) {s : V | T.IsSupportVertex s} := by
    ext S
    simp only [Set.mem_image, Set.mem_univ, true_and, Subtype.exists, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨l, hl, rfl⟩
      obtain ⟨s, hs⟩ := isLeaf_iff_exists_neighborSet_eq_singleton.mp hl
      have hsl : T.Adj s l := by
        have hls : s ∈ T.neighborSet l := by rw [hs]; rfl
        exact hls.symm
      refine ⟨s, isSupportVertex_iff.mpr ⟨l, hsl, hl⟩, hs.symm⟩
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨l, hsl, hl⟩ := isSupportVertex_iff.mp hs
      refine ⟨l, hl, ?_⟩
      ext w
      simp only [mem_neighborSet, Set.mem_singleton_iff]
      exact ⟨fun hlw ↦ hl.eq_of_adj hlw hsl.symm, fun hw ↦ hw ▸ hsl.symm⟩
  rw [himg]
  exact (Set.ncard_image_of_injective _ fun _ _ h ↦ Set.singleton_eq_singleton_iff.mp h).symm

/-- **Priyadharshini et al. tree lower bound** (`work1.tex:62-64`):
every finite tree `T` on at least `3` vertices satisfies
`t + 1 ≤ T.localDistanceAntimagicChromaticNumber`, where `t` is the number of support
vertices (equivalently, distinct leaf neighborhoods). -/
theorem nalliahleaf {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    (hcard : 3 ≤ Nat.card V) :
    ({s : V | T.IsSupportVertex s}.ncard + 1 : ℕ∞) ≤
      T.localDistanceAntimagicChromaticNumber := by
  simpa using hT.ncard_supportVertex_add_one_le_localDistanceAntimagicChromaticNumber hcard

/-- **Complete multipartite graphs** (`work1.tex:100-104`): every
complete multipartite graph `completeMultipartiteGraphFin p` with nonempty parts is local
distance antimagic and has `localDistanceAntimagicChromaticNumber` equal to `r`. -/
theorem multipartite {r : ℕ} (p : Fin r → ℕ) (hp : ∀ i, 1 ≤ p i) :
    (completeMultipartiteGraphFin p).IsLocalDistanceAntimagic ∧
      (completeMultipartiteGraphFin p).localDistanceAntimagicChromaticNumber = r := by
  have hchi :
      (completeMultipartiteGraphFin p).localDistanceAntimagicChromaticNumber = r :=
    localDistanceAntimagicChromaticNumber_completeMultipartiteGraphFin p hp
  refine ⟨(localDistanceAntimagicChromaticNumber_lt_top_iff _).mp ?_, hchi⟩
  rw [hchi]
  exact ENat.natCast_lt_top r

/-- **Complete graphs** (`work1.tex:108-110`; GENERALIZES: `work1.tex` states `n ≥ 2`, whereas
the identity holds unconditionally for all `n : ℕ`): the complete graph `⊤` on `Fin n` is local
distance antimagic with `localDistanceAntimagicChromaticNumber = n`. -/
theorem complete {n : ℕ} :
    (⊤ : SimpleGraph (Fin n)).IsLocalDistanceAntimagic ∧
      (⊤ : SimpleGraph (Fin n)).localDistanceAntimagicChromaticNumber = n := by
  refine ⟨isLocalDistanceAntimagic_top, ?_⟩
  simpa using localDistanceAntimagicChromaticNumber_top (V := Fin n)

/-- **Friendship graphs** (`work1.tex:115-117`; GENERALIZES: `work1.tex`
states `n ≥ 2`, whereas the identity holds unconditionally for all `n : ℕ`): the friendship graph
`friendshipGraph n` is local distance antimagic with
`localDistanceAntimagicChromaticNumber = 2 * n + 1`. -/
theorem friendship {n : ℕ} :
    (friendshipGraph n).IsLocalDistanceAntimagic ∧
      (friendshipGraph n).localDistanceAntimagicChromaticNumber = 2 * n + 1 := by
  have hchi : (friendshipGraph n).localDistanceAntimagicChromaticNumber = 2 * n + 1 := by
    simpa [Nat.cast_add, Nat.cast_mul] using
      localDistanceAntimagicChromaticNumber_friendshipGraph n
  refine ⟨(localDistanceAntimagicChromaticNumber_lt_top_iff _).mp ?_, hchi⟩
  rw [hchi]
  exact_mod_cast ENat.natCast_lt_top (2 * n + 1)

/-- **Bistar graphs** (`work1.tex:119-121`): for `m, n ≥ 2`, the bistar
graph `bistar m n` is local distance antimagic with
`localDistanceAntimagicChromaticNumber = 4`. -/
theorem bistar_thm {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (bistar m n).IsLocalDistanceAntimagic ∧
      (bistar m n).localDistanceAntimagicChromaticNumber = 4 := by
  have hchi : (bistar m n).localDistanceAntimagicChromaticNumber = 4 :=
    localDistanceAntimagicChromaticNumber_bistar (by omega) (by omega)
  refine ⟨(localDistanceAntimagicChromaticNumber_lt_top_iff _).mp ?_, hchi⟩
  rw [hchi]
  exact ENat.natCast_lt_top 4

/-! ### Section 3.1: Realizing Any Prescribed `χ_{ld}` in `[2, n]` -/

private lemma bijOn_Icc_of_injective_aux {V : Type*} [Fintype V] {f : V → ℕ}
    (hbnd : ∀ v : V, 1 ≤ f v ∧ f v ≤ Fintype.card V) (hinj : Function.Injective f) :
    Set.BijOn f Set.univ (Set.Icc 1 (Fintype.card V)) := by
  refine ⟨fun v _ ↦ hbnd v, hinj.injOn, fun c hc ↦ ?_⟩
  have himg : Finset.univ.image f = Finset.Icc 1 (Fintype.card V) := by
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
    · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_Icc.mpr (hbnd v)
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Nat.card_Icc]
      omega
  have hmem : c ∈ Finset.univ.image f := himg ▸ Finset.mem_Icc.mpr hc
  obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hmem
  exact ⟨v, Set.mem_univ v, hv⟩

/-- **First solution to Handa's problem** (`work1.tex:134-138`): for `2 ≤ p ≤ n`, the join
`K_{p-1} + \overline{K_{n-p+1}}` has order `n` and `localDistanceAntimagicChromaticNumber = p`.
-/
theorem sec31_solution1 {n p : ℕ} (hp : 2 ≤ p) (hpn : p ≤ n) :
    Fintype.card (Fin (p - 1) ⊕ Fin (n - p + 1)) = n ∧
      ((⊤ : SimpleGraph (Fin (p - 1))).join
        (⊥ : SimpleGraph (Fin (n - p + 1)))).localDistanceAntimagicChromaticNumber = p := by
  have hcard : Fintype.card (Fin (p - 1) ⊕ Fin (n - p + 1)) = n := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  refine ⟨hcard, le_antisymm ?_ ?_⟩
  · let G := (⊤ : SimpleGraph (Fin (p - 1))).join (⊥ : SimpleGraph (Fin (n - p + 1)))
    let f : Fin (p - 1) ⊕ Fin (n - p + 1) → ℕ := fun
      | .inl i => i.val + 1
      | .inr j => p + j.val
    have hbnd : ∀ v, 1 ≤ f v ∧ f v ≤ Fintype.card (Fin (p - 1) ⊕ Fin (n - p + 1)) := fun v ↦ by
      rw [hcard]
      rcases v with i | j
      · have hi := i.isLt
        dsimp [f]
        omega
      · have hj := j.isLt
        dsimp [f]
        omega
    have hinj : Function.Injective f := by
      rintro (i₁ | j₁) (i₂ | j₂) heq
      · exact congrArg Sum.inl (Fin.ext (by dsimp [f] at heq; omega))
      · have hi := i₁.isLt
        dsimp [f] at heq
        omega
      · have hi := i₂.isLt
        dsimp [f] at heq
        omega
      · exact congrArg Sum.inr (Fin.ext (by dsimp [f] at heq; omega))
    let sK : ℕ := ∑ i : Fin (p - 1), f (.inl i)
    let sO : ℕ := ∑ j : Fin (n - p + 1), f (.inr j)
    have hw_inr : ∀ j : Fin (n - p + 1), G.neighborSum f (.inr j) = sK := fun j ↦ by
      rw [neighborSum_join_inr, neighborSum_bot, zero_add]
    have hw_inl : ∀ i : Fin (p - 1), G.neighborSum f (.inl i) + f (.inl i) = sK + sO := fun i ↦ by
      rw [neighborSum_join_inl, add_right_comm]
      change ((⊤ : SimpleGraph (Fin (p - 1))).neighborSum (f ∘ Sum.inl) i +
        (f ∘ Sum.inl) i) + ∑ w, f (.inr w) = sK + sO
      rw [neighborSum_top_add_self]
      rfl
    have hsO_ge : p ≤ sO := by
      let j₀ : Fin (n - p + 1) := ⟨0, by omega⟩
      have hle : f (.inr j₀) ≤ sO :=
        Finset.single_le_sum (f := fun j : Fin (n - p + 1) ↦ f (.inr j))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀)
      dsimp [f, j₀] at hle
      omega
    have hlt_inl : ∀ (i : Fin (p - 1)) (j : Fin (n - p + 1)),
        G.neighborSum f (.inr j) < G.neighborSum f (.inl i) := fun i j ↦ by
      rw [hw_inr j]
      have hi_le : f (.inl i) < p := by
        have := i.isLt
        dsimp [f]
        omega
      have hw := hw_inl i
      omega
    have hproper : G.IsProperNeighborSum f := by
      rintro (i₁ | j₁) (i₂ | j₂) hadj heq
      · have hne : i₁ ≠ i₂ := join_adj_inl.mp hadj
        have h1 := hw_inl i₁
        have h2 := hw_inl i₂
        have hfeq : f (.inl i₁) = f (.inl i₂) := by omega
        exact hne (Sum.inl.inj (hinj hfeq))
      · exact (hlt_inl i₁ j₂).ne' heq
      · exact (hlt_inl i₂ j₁).ne heq
      · exact absurd (join_adj_inr.mp hadj) (by simp)
    have hf : G.IsLocalDistanceAntimagicLabeling f :=
      isLocalDistanceAntimagicLabeling_iff.mpr ⟨bijOn_Icc_of_injective_aux hbnd hinj, hproper⟩
    have hw_sub : G.localDistanceWeightSet f ⊆
        insert sK (Set.range fun i : Fin (p - 1) ↦ G.neighborSum f (.inl i)) := by
      intro c hc
      obtain ⟨v, rfl⟩ := mem_localDistanceWeightSet_iff.mp hc
      rcases v with i | j
      · exact Set.mem_insert_of_mem _ ⟨i, rfl⟩
      · rw [hw_inr j]; exact Set.mem_insert _ _
    have hnc_range :
        (Set.range fun i : Fin (p - 1) ↦ G.neighborSum f (.inl i)).ncard ≤ p - 1 := by
      rw [← Set.image_univ]
      exact (Set.ncard_image_le (Set.toFinite _)).trans
        (by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin])
    have hnc : (G.localDistanceWeightSet f).ncard ≤ p := by
      have hle := Set.ncard_le_ncard hw_sub
        (Set.Finite.insert _ (Set.finite_range _))
      have hins := Set.ncard_insert_le sK
        (Set.range fun i : Fin (p - 1) ↦ G.neighborSum f (.inl i))
      omega
    exact (localDistanceAntimagicChromaticNumber_le_of_labeling hf).trans
      (Nat.cast_le.mpr hnc)
  · have hne : Nonempty (Fin (n - p + 1)) := ⟨⟨0, by omega⟩⟩
    have hbot : (⊥ : SimpleGraph (Fin (n - p + 1))).chromaticNumber = 1 :=
      chromaticNumber_bot
    calc (p : ℕ∞)
        = (((p - 1 : ℕ) + 1 : ℕ) : ℕ∞) := by
          congr 1; omega
      _ = (p - 1 : ℕ∞) + 1 := by push_cast; rfl
      _ = (⊤ : SimpleGraph (Fin (p - 1))).chromaticNumber +
            (⊥ : SimpleGraph (Fin (n - p + 1))).chromaticNumber := by
          rw [chromaticNumber_top, hbot]
          simp
      _ = ((⊤ : SimpleGraph (Fin (p - 1))).join
            (⊥ : SimpleGraph (Fin (n - p + 1)))).chromaticNumber :=
          (chromaticNumber_join _ _).symm
      _ ≤ ((⊤ : SimpleGraph (Fin (p - 1))).join
            (⊥ : SimpleGraph (Fin (n - p + 1)))).localDistanceAntimagicChromaticNumber :=
          chromaticNumber_le_localDistanceAntimagicChromaticNumber _

/-- **Second solution to Handa's problem (`∑ x < n` case)** (`work1.tex:139`; GENERALIZES:
`work1.tex` specifies `p < n`, whereas `hx` and `hsum` already force `p ≤ n` and handle
`p = n` at `x = 1`): for `2 ≤ p` and any positive part sizes `x : Fin (p - 1) → ℕ` summing
to `< n`, the complete `p`-partite graph
`completeMultipartiteGraphFin (Fin.snoc x (n - ∑ i, x i))` has order `n` and
`localDistanceAntimagicChromaticNumber = p`. -/
theorem sec31_solution2_lt {n p : ℕ} (hp : 2 ≤ p)
    (x : Fin (p - 1) → ℕ) (hx : ∀ i, 1 ≤ x i) (hsum : ∑ i, x i < n) :
    Fintype.card (Σ i : Fin ((p - 1) + 1),
        Fin ((Fin.snoc x (n - ∑ i, x i) : Fin ((p - 1) + 1) → ℕ) i)) = n ∧
      (completeMultipartiteGraphFin
        (Fin.snoc x (n - ∑ i, x i) :
          Fin ((p - 1) + 1) → ℕ)).localDistanceAntimagicChromaticNumber = p := by
  have hcard :
      Fintype.card (Σ i : Fin ((p - 1) + 1),
          Fin ((Fin.snoc x (n - ∑ i, x i) : Fin ((p - 1) + 1) → ℕ) i)) = n := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    omega
  have hpos : ∀ i : Fin ((p - 1) + 1),
      1 ≤ (Fin.snoc x (n - ∑ i, x i) : Fin ((p - 1) + 1) → ℕ) i := by
    refine Fin.lastCases ?_ fun i ↦ ?_
    · simp only [Fin.snoc_last]
      omega
    · simp only [Fin.snoc_castSucc]
      exact hx i
  have hchi := (multipartite (Fin.snoc x (n - ∑ i, x i)) hpos).2
  refine ⟨hcard, ?_⟩
  rw [hchi]
  congr 1
  omega

/-- **Second solution to Handa's problem (`p = n` case)** (`work1.tex:139`; GENERALIZES:
holds for all `n : ℕ`): the complete graph `K_n` has order `n` and
`localDistanceAntimagicChromaticNumber = n`. -/
theorem sec31_solution2_eq {n : ℕ} :
    Fintype.card (Fin n) = n ∧
      (⊤ : SimpleGraph (Fin n)).localDistanceAntimagicChromaticNumber = n :=
  ⟨Fintype.card_fin n, complete.2⟩

/-- **Second solution to Handa's problem** (`work1.tex:139`; GENERALIZES: drops redundant
top-level `p ≤ n` since both branches are guarded by `p < n` and `p = n`): combined statement
for both `2 ≤ p < n` (via `sec31_solution2_lt`) and `p = n` (via `sec31_solution2_eq`). -/
theorem sec31_solution2 {n p : ℕ} (hp : 2 ≤ p) :
    (p < n → ∀ (x : Fin (p - 1) → ℕ), (∀ i, 1 ≤ x i) → ∑ i, x i < n →
      Fintype.card (Σ i : Fin ((p - 1) + 1),
          Fin ((Fin.snoc x (n - ∑ i, x i) : Fin ((p - 1) + 1) → ℕ) i)) = n ∧
        (completeMultipartiteGraphFin
          (Fin.snoc x (n - ∑ i, x i) :
            Fin ((p - 1) + 1) → ℕ)).localDistanceAntimagicChromaticNumber = p) ∧
    (p = n → Fintype.card (Fin n) = n ∧
      (⊤ : SimpleGraph (Fin n)).localDistanceAntimagicChromaticNumber = p) :=
  ⟨fun _ x hx hsum ↦ sec31_solution2_lt hp x hx hsum,
   fun heq ↦ heq ▸ sec31_solution2_eq⟩

/-- **Handa's problem** (`work1.tex:128-130`): for all integers `2 ≤ p ≤ n`, there exists a
finite simple graph `G` on `n` vertices with `localDistanceAntimagicChromaticNumber = p`. -/
theorem sec31_problem :
    ∀ {n p : ℕ}, 2 ≤ p → p ≤ n →
      ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
        Fintype.card V = n ∧ G.localDistanceAntimagicChromaticNumber = p := by
  intro n p hp hpn
  exact ⟨Fin (p - 1) ⊕ Fin (n - p + 1), inferInstance,
    (⊤ : SimpleGraph (Fin (p - 1))).join (⊥ : SimpleGraph (Fin (n - p + 1))),
    sec31_solution1 hp hpn⟩

end Papers.arxiv_2410_19674
