module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrzej Dudek, Jarosław Grytczuk, Andrzej Ruciński, "Largest bipartite sub-matchings of a random
ordered matching or a problem with socks", arXiv:2402.02223v1, https://arxiv.org/abs/2402.02223.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2402_02223.Sockuence

/-!
# Patterns, Sub-Matchings, Extremal Functions, and `2`-Pattern Classification

Formalization of order-preserving pattern containment, the Turán-type extremal function
`ex_{\mathcal F}(M)`, the clique function `z_{\mathcal P}(M)`, enumeration of `r`-patterns,
and the `r = 2` classification `y(M) = z_{ABAB, ABBA}(M) = ex_{AABB}(M)` from Section 4 of
Andrzej Dudek, Jarosław Grytczuk, and Andrzej Ruciński, *Largest bipartite sub-matchings of a
random ordered matching or a problem with socks* (`arXiv:2402.02223v1`,
`main.tex`).

## Main declarations

- `Papers.arxiv_2402_02223.OrderedMatching.standardizeSubmatching`,
  `Papers.arxiv_2402_02223.OrderedMatching.ContainsMatching`,
  `Papers.arxiv_2402_02223.OrderedMatching.IsFamilyFree`,
  `Papers.arxiv_2402_02223.OrderedMatching.exFamily`,
  `Papers.arxiv_2402_02223.OrderedMatching.IsPClique`,
  `Papers.arxiv_2402_02223.OrderedMatching.zClique`: order-preserving standardization of
  sub-matchings, pattern containment, Turán-type extremal function `ex_{\mathcal F}(M)`, and
  clique function `z_{\mathcal P}(M)`.
- `Papers.arxiv_2402_02223.OrderedMatching.card_rPattern`,
  `Papers.arxiv_2402_02223.OrderedMatching.two_mul_card_rPattern`,
  `Papers.arxiv_2402_02223.OrderedMatching.mkTwoPartPattern`,
  `Papers.arxiv_2402_02223.OrderedMatching.rPatternEquivZeroMem`: exact enumeration
  `\frac{1}{2}\binom{2r}{r}` of `r`-patterns (`OrderedMatching r 2`) for `1 \le r` and two-part
  pattern equivalence.
- `Papers.arxiv_2402_02223.OrderedMatching.patternAABB`,
  `Papers.arxiv_2402_02223.OrderedMatching.patternABBA`,
  `Papers.arxiv_2402_02223.OrderedMatching.patternABAB`,
  `Papers.arxiv_2402_02223.OrderedMatching.zClique_two_patterns_eq_sockNumber`,
  `Papers.arxiv_2402_02223.OrderedMatching.exFamily_patternAABB_eq_sockNumber`: classification
  of `2`-patterns as alignments, nestings, and crossings, and the exact identities
  `y(M) = z_{ABAB, ABBA}(M) = ex_{AABB}(M)`.

## Source correspondence

- `main.tex`:
  - Section 4 (`lines 589–608`): order-preserving pattern containment, `ex_{\mathcal F}(M)`,
    `z_{\mathcal P}(M)`, `r`-pattern enumeration `\frac{1}{2}\binom{2r}{r}`, and the `r = 2`
    identities `y(M) = z_{ABAB, ABBA}(M) = ex_{AABB}(M)`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_02223

open Finset
open scoped Nat

namespace OrderedMatching

/-! ### 1. Order-Preserving Standardization, `ex_ℱ(M)`, `z_𝒫(M)`, and `r`-Patterns -/

section Standardization

/-- Total number of vertices covered by a sub-matching `S ⊆ M.parts` with `#S = m`. -/
theorem card_biUnion_submatching {r n m : ℕ} (M : OrderedMatching r n)
    (S : Finset (Finset (Fin (r * n)))) (hS : S ⊆ M.parts) (hm : #S = m) :
    #(S.biUnion id) = r * m := by
  have hdisj : (S : Set (Finset (Fin (r * n)))).PairwiseDisjoint id :=
    fun e₁ he₁ e₂ he₂ hne ↦ M.toFinpartition.disjoint (hS he₁) (hS he₂) hne
  rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl (fun e he ↦ M.card_part (id e) (hS he)),
    Finset.sum_const, smul_eq_mul, hm, mul_comm]

/-- Canonical order embedding from `Fin (r * m)` onto the vertex set `S.biUnion id` of a
sub-matching `S ⊆ M.parts` with `#S = m`. -/
@[expose] def submatchingOrderEmb {r n m : ℕ} (M : OrderedMatching r n)
    (S : Finset (Finset (Fin (r * n)))) (hS : S ⊆ M.parts) (hm : #S = m) :
    Fin (r * m) ↪o Fin (r * n) :=
  (S.biUnion id).orderEmbOfFin (card_biUnion_submatching M S hS hm)

private lemma submatchingOrderEmb_mem {r n m : ℕ} (M : OrderedMatching r n)
    {S : Finset (Finset (Fin (r * n)))} (hS : S ⊆ M.parts) (hm : #S = m) (i : Fin (r * m)) :
    M.submatchingOrderEmb S hS hm i ∈ S.biUnion id :=
  Finset.orderEmbOfFin_mem (S.biUnion id) (card_biUnion_submatching M S hS hm) i

/-- Preimage of an edge `e` under `M.submatchingOrderEmb S hS hm`. -/
@[expose] def pullBackPart {r n m : ℕ} (M : OrderedMatching r n)
    (S : Finset (Finset (Fin (r * n)))) (hS : S ⊆ M.parts) (hm : #S = m)
    (e : Finset (Fin (r * n))) : Finset (Fin (r * m)) :=
  Finset.univ.filter fun i ↦ M.submatchingOrderEmb S hS hm i ∈ e

private lemma map_pullBackPart_eq {r n m : ℕ} (M : OrderedMatching r n)
    {S : Finset (Finset (Fin (r * n)))} (hS : S ⊆ M.parts) (hm : #S = m)
    {e : Finset (Fin (r * n))} (he : e ∈ S) :
    (pullBackPart M S hS hm e).map (M.submatchingOrderEmb S hS hm).toEmbedding = e := by
  let hcard := card_biUnion_submatching M S hS hm
  let iso := (S.biUnion id).orderIsoOfFin hcard
  ext x
  simp only [Finset.mem_map, pullBackPart, Finset.mem_filter, Finset.mem_univ, true_and,
    RelEmbedding.coe_toEmbedding]
  refine ⟨fun ⟨_, hi, h⟩ ↦ h ▸ hi, fun hxe ↦
    ⟨iso.symm ⟨x, Finset.mem_biUnion.mpr ⟨e, he, hxe⟩⟩, ?_, ?_⟩⟩ <;>
    [change (S.biUnion id).orderEmbOfFin hcard (iso.symm _) ∈ e;
      change (S.biUnion id).orderEmbOfFin hcard (iso.symm _) = x] <;>
    rw [← Finset.coe_orderIsoOfFin_apply] <;> simp [iso, hxe]

/-- The canonical order-preserving standardization of a sub-matching `S ⊆ M.parts` of cardinality
`m` as an ordered `r`-matching of size `m`. -/
@[expose] def standardizeSubmatching {r n m : ℕ} (M : OrderedMatching r n)
    (S : Finset (Finset (Fin (r * n)))) (hS : S ⊆ M.parts) (hm : #S = m) :
    OrderedMatching r m where
  toFinpartition :=
    { parts := S.image (pullBackPart M S hS hm)
      supIndep := by
        rw [Finset.supIndep_iff_pairwiseDisjoint]; rintro b₁ hb₁ b₂ hb₂ hne
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hb₁) with ⟨e₁, he₁, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hb₂) with ⟨e₂, he₂, rfl⟩
        dsimp only [Function.onFun, id]; rw [Finset.disjoint_left]; intro i hi₁ hi₂
        simp only [pullBackPart, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
        exact Finset.disjoint_left.mp (M.toFinpartition.disjoint (hS he₁) (hS he₂)
          (fun h ↦ hne (congrArg (pullBackPart M S hS hm) h))) hi₁ hi₂
      sup_parts := by
        ext i; simp only [Finset.mem_sup, id_eq, Finset.mem_image, Finset.mem_univ, iff_true]
        obtain ⟨e, heS, hie⟩ := Finset.mem_biUnion.mp (submatchingOrderEmb_mem M hS hm i)
        exact ⟨pullBackPart M S hS hm e, ⟨e, heS, rfl⟩, by simpa [pullBackPart] using hie⟩
      bot_notMem := by
        simp only [Finset.mem_image, Finset.bot_eq_empty, not_exists, not_and]
        intro e heS hbot
        have hmap := map_pullBackPart_eq M hS hm heS
        rw [hbot, Finset.map_empty] at hmap
        exact M.toFinpartition.bot_notMem (by change ∅ ∈ M.parts; rw [hmap]; exact hS heS) }
  card_part b hb := by
    rcases Finset.mem_image.mp hb with ⟨e, heS, rfl⟩
    rw [← Finset.card_map (M.submatchingOrderEmb S hS hm).toEmbedding,
      map_pullBackPart_eq M hS hm heS]
    exact M.card_part e (hS heS)

lemma mem_parts_standardizeSubmatching_iff {r n m : ℕ} {M : OrderedMatching r n}
    {S : Finset (Finset (Fin (r * n)))} {hS : S ⊆ M.parts} {hm : #S = m}
    {e' : Finset (Fin (r * m))} :
    e' ∈ (M.standardizeSubmatching S hS hm).parts ↔
      ∃ e ∈ S, e'.map (M.submatchingOrderEmb S hS hm).toEmbedding = e := by
  rw [parts_def]; change e' ∈ S.image (pullBackPart M S hS hm) ↔ _
  refine ⟨fun h ↦ let ⟨e, heS, heq⟩ := Finset.mem_image.mp h
      ⟨e, heS, heq ▸ map_pullBackPart_eq M hS hm heS⟩,
    fun ⟨e, heS, hmap⟩ ↦ Finset.mem_image.mpr ⟨e, heS,
      (Finset.map_inj (f := (M.submatchingOrderEmb S hS hm).toEmbedding)).mp
        (by rw [map_pullBackPart_eq M hS hm heS, hmap])⟩⟩

theorem standardizeSubmatching_eq_iff {r n m : ℕ} {M : OrderedMatching r n}
    {S : Finset (Finset (Fin (r * n)))} {hS : S ⊆ M.parts} {hm : #S = m}
    {F : OrderedMatching r m} :
    M.standardizeSubmatching S hS hm = F ↔
      ∀ e' ∈ F.parts, e'.map (M.submatchingOrderEmb S hS hm).toEmbedding ∈ S := by
  refine ⟨?_, fun hmap ↦ toFinpartition_injective (Finpartition.ext (Finset.ext fun e' ↦ ?_))⟩
  · rintro rfl e' he'
    exact (mem_parts_standardizeSubmatching_iff.mp he').choose_spec.2 ▸
      (mem_parts_standardizeSubmatching_iff.mp he').choose_spec.1
  · change e' ∈ (M.standardizeSubmatching S hS hm).parts ↔ e' ∈ F.parts
    refine ⟨fun he' ↦ ?_,
      fun he' ↦ mem_parts_standardizeSubmatching_iff.mpr ⟨_, hmap e' he', rfl⟩⟩
    obtain ⟨i, hi⟩ :=
      (M.standardizeSubmatching S hS hm).toFinpartition.nonempty_of_mem_parts he'
    obtain ⟨f', hf'F, hif'⟩ := F.toFinpartition.exists_mem (Finset.mem_univ i)
    rwa [(M.standardizeSubmatching S hS hm).toFinpartition.eq_of_mem_parts he'
      (mem_parts_standardizeSubmatching_iff.mpr ⟨_, hmap f' hf'F, rfl⟩) hi hif']

private lemma standardizeSubmatching_trans {r n m k : ℕ} (M : OrderedMatching r n)
    {S : Finset (Finset (Fin (r * n)))} (hS : S ⊆ M.parts) (hm : #S = m)
    {T : Finset (Finset (Fin (r * n)))} (hT : T ⊆ S) (hk : #T = k) :
    let T' : Finset (Finset (Fin (r * m))) := T.image (pullBackPart M S hS hm)
    ∃ (hT' : T' ⊆ (M.standardizeSubmatching S hS hm).parts) (hk' : #T' = k),
      (M.standardizeSubmatching S hS hm).standardizeSubmatching T' hT' hk' =
        M.standardizeSubmatching T (hT.trans hS) hk := by
  intro T'; let M' := M.standardizeSubmatching S hS hm
  have hT' : T' ⊆ M'.parts := fun e' he' ↦ by
    rcases Finset.mem_image.mp he' with ⟨e, heT, rfl⟩
    exact mem_parts_standardizeSubmatching_iff.mpr
      ⟨e, hT heT, map_pullBackPart_eq M hS hm (hT heT)⟩
  have hk' : #T' = k := by
    rw [Finset.card_image_of_injOn, hk]; exact fun e₁ he₁ e₂ he₂ heq ↦ by
      rw [← map_pullBackPart_eq M hS hm (hT he₁), ← map_pullBackPart_eq M hS hm (hT he₂), heq]
  refine ⟨hT', hk', ?_⟩
  let emb1 := M.submatchingOrderEmb S hS hm; let emb2 := M'.submatchingOrderEmb T' hT' hk'
  have hemb : emb2.trans emb1 = M.submatchingOrderEmb T (hT.trans hS) hk := by
    refine Finset.orderEmbOfFin_unique' (card_biUnion_submatching M T (hT.trans hS) hk) fun j ↦ ?_
    rcases Finset.mem_biUnion.mp (submatchingOrderEmb_mem M' hT' hk' j) with ⟨e', he'T', hj'⟩
    rcases Finset.mem_image.mp he'T' with ⟨e, heT, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨e, heT, map_pullBackPart_eq M hS hm (hT heT) ▸
      Finset.mem_map.mpr ⟨emb2 j, hj', rfl⟩⟩
  symm; rw [standardizeSubmatching_eq_iff]; intro e'' he''
  obtain ⟨e', he'T', hmap2⟩ := mem_parts_standardizeSubmatching_iff.mp he''
  rcases Finset.mem_image.mp he'T' with ⟨e, heT, rfl⟩
  have hcoe : (emb2.trans emb1).toEmbedding = emb2.toEmbedding.trans emb1.toEmbedding := rfl
  rwa [show e''.map (M.submatchingOrderEmb T (hT.trans hS) hk).toEmbedding = e from by
    rw [← hemb, hcoe, ← Finset.map_map, hmap2, map_pullBackPart_eq M hS hm (hT heT)]]

private lemma standardizeSubmatching_pull_up {r n m k : ℕ} (M : OrderedMatching r n)
    {S : Finset (Finset (Fin (r * n)))} (hS : S ⊆ M.parts) (hm : #S = m)
    {T' : Finset (Finset (Fin (r * m)))}
    (hT' : T' ⊆ (M.standardizeSubmatching S hS hm).parts) (hk' : #T' = k) :
    ∃ (T : Finset (Finset (Fin (r * n)))) (hT : T ⊆ S) (hk : #T = k),
      (M.standardizeSubmatching S hS hm).standardizeSubmatching T' hT' hk' =
        M.standardizeSubmatching T (hT.trans hS) hk := by
  let emb1 := M.submatchingOrderEmb S hS hm
  let T : Finset (Finset (Fin (r * n))) := T'.image (fun e' ↦ e'.map emb1.toEmbedding)
  have hT : T ⊆ S := fun e he ↦ by
    rcases Finset.mem_image.mp he with ⟨e', he'T', rfl⟩
    obtain ⟨_, _, hmap⟩ := mem_parts_standardizeSubmatching_iff.mp (hT' he'T'); rwa [hmap]
  have hk : #T = k := by
    rw [Finset.card_image_of_injOn, hk']; exact fun _ _ _ _ heq ↦ Finset.map_inj.mp heq
  obtain ⟨hT'', hk'', heq⟩ := standardizeSubmatching_trans M hS hm hT hk
  have hpull : ∀ e'' ∈ T', pullBackPart M S hS hm (e''.map emb1.toEmbedding) = e'' := by
    intro e'' he''; obtain ⟨e, heS, hmap⟩ := mem_parts_standardizeSubmatching_iff.mp (hT' he'')
    exact (Finset.map_inj (f := emb1.toEmbedding)).mp
      (by rw [hmap, map_pullBackPart_eq M hS hm heS])
  have hTeq : T.image (pullBackPart M S hS hm) = T' := Finset.ext fun e' ↦ by
    simp only [T, Finset.mem_image]
    exact ⟨fun ⟨_, ⟨e'', he'', rfl⟩, heq⟩ ↦ by rw [← heq, hpull e'' he'']; exact he'',
      fun he' ↦ ⟨_, ⟨e', he', rfl⟩, hpull e' he'⟩⟩
  refine ⟨T, hT, hk, ?_⟩; revert hT'' hk'' heq; rw [hTeq]; exact fun _ _ heq ↦ heq

/-- An ordered `r`-matching `M` **contains** `F : OrderedMatching r m` if some sub-matching
`S ⊆ M.parts` of cardinality `m` standardizes to `F`. -/
@[expose] def ContainsMatching {r n m : ℕ} (M : OrderedMatching r n)
    (F : OrderedMatching r m) : Prop :=
  ∃ (S : Finset (Finset (Fin (r * n)))) (hS : S ⊆ M.parts) (hm : #S = m),
    M.standardizeSubmatching S hS hm = F

lemma containsMatching_def {r n m : ℕ} (M : OrderedMatching r n) (F : OrderedMatching r m) :
    M.ContainsMatching F = ∃ (S : Finset (Finset (Fin (r * n)))) (hS : S ⊆ M.parts)
      (hm : #S = m), M.standardizeSubmatching S hS hm = F := rfl

lemma containsMatching_standardizeSubmatching_iff {r n m k : ℕ} (M : OrderedMatching r n)
    {S : Finset (Finset (Fin (r * n)))} (hS : S ⊆ M.parts) (hm : #S = m)
    (F : OrderedMatching r k) :
    (M.standardizeSubmatching S hS hm).ContainsMatching F ↔
      ∃ (T : Finset (Finset (Fin (r * n)))) (hT : T ⊆ S) (hk : #T = k),
        M.standardizeSubmatching T (hT.trans hS) hk = F :=
  ⟨fun ⟨_, hT', hk', hF⟩ ↦
      let ⟨T, hT, hk, heq⟩ := standardizeSubmatching_pull_up M hS hm hT' hk'
      ⟨T, hT, hk, heq.symm.trans hF⟩,
   fun ⟨T, hT, hk, hF⟩ ↦
      let ⟨hT', hk', heq⟩ := standardizeSubmatching_trans M hS hm (T := T) hT hk
      ⟨_, hT', hk', heq.trans hF⟩⟩

/-- An ordered `r`-matching `M` is **`Fs`-free** if it contains no `F ∈ Fs`. -/
@[expose] def IsFamilyFree {r n : ℕ} (M : OrderedMatching r n)
    (Fs : Set (Σ m, OrderedMatching r m)) : Prop := ∀ F ∈ Fs, ¬ M.ContainsMatching F.2

lemma isFamilyFree_def {r n : ℕ} (M : OrderedMatching r n)
    (Fs : Set (Σ m, OrderedMatching r m)) :
    M.IsFamilyFree Fs = (∀ F ∈ Fs, ¬ M.ContainsMatching F.2) := rfl

/-- The maximum number of edges `ex_{Fs}(M)` in an `Fs`-free sub-matching of `M`. -/
noncomputable def exFamily {r n : ℕ} (Fs : Set (Σ m, OrderedMatching r m))
    (M : OrderedMatching r n) : ℕ :=
  (@Finset.filter _ (fun S ↦
      ∃ hS : S ⊆ M.parts, (M.standardizeSubmatching S hS rfl).IsFamilyFree Fs)
    (Classical.decPred _) M.parts.powerset).sup Finset.card

lemma exFamily_eq_sup {r n : ℕ} (Fs : Set (Σ m, OrderedMatching r m)) (M : OrderedMatching r n)
    [DecidablePred (fun S : Finset (Finset (Fin (r * n))) ↦
      ∃ hS : S ⊆ M.parts, (M.standardizeSubmatching S hS rfl).IsFamilyFree Fs)] :
    exFamily Fs M = (M.parts.powerset.filter fun S ↦
        ∃ hS : S ⊆ M.parts, (M.standardizeSubmatching S hS rfl).IsFamilyFree Fs).sup
          Finset.card := by
  change (@Finset.filter _ _ (Classical.decPred _) _).sup Finset.card = _
  congr 1; ext S; simp only [Finset.mem_filter]

/-- Every `Fs`-free sub-matching `S ⊆ M.parts` has cardinality at most `exFamily Fs M`. -/
theorem le_exFamily_of_isFamilyFree {r n : ℕ} {Fs : Set (Σ m, OrderedMatching r m)}
    {M : OrderedMatching r n} {S : Finset (Finset (Fin (r * n)))} (hS : S ⊆ M.parts)
    (hfree : (M.standardizeSubmatching S hS rfl).IsFamilyFree Fs) : #S ≤ exFamily Fs M := by
  classical
  rw [exFamily_eq_sup]
  exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS, hS, hfree⟩)

/-- Upper-bound characterization of `exFamily Fs M`. -/
theorem exFamily_le_iff {r n : ℕ} {Fs : Set (Σ m, OrderedMatching r m)}
    {M : OrderedMatching r n} {k : ℕ} :
    exFamily Fs M ≤ k ↔ ∀ (S : Finset (Finset (Fin (r * n)))) (hS : S ⊆ M.parts),
      (M.standardizeSubmatching S hS rfl).IsFamilyFree Fs → #S ≤ k := by
  classical
  rw [exFamily_eq_sup]; refine ⟨fun h S hS hf ↦ (Finset.le_sup (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr hS, hS, hf⟩)).trans h, fun h ↦ Finset.sup_le fun S hSm ↦
    let ⟨_, hS, hf⟩ := Finset.mem_filter.mp hSm; h S hS hf⟩

/-- The `r`-pattern formed by two distinct edges `e₁, e₂ ∈ M.parts`. -/
@[expose] def patternOfPair {r n : ℕ} (M : OrderedMatching r n) {e₁ e₂ : Finset (Fin (r * n))}
    (he₁ : e₁ ∈ M.parts) (he₂ : e₂ ∈ M.parts) (hne : e₁ ≠ e₂) : OrderedMatching r 2 :=
  M.standardizeSubmatching {e₁, e₂}
    (Finset.insert_subset_iff.mpr ⟨he₁, Finset.singleton_subset_iff.mpr he₂⟩)
    (Finset.card_pair hne)

lemma patternOfPair_comm {r n : ℕ} (M : OrderedMatching r n) {e₁ e₂ : Finset (Fin (r * n))}
    (he₁ : e₁ ∈ M.parts) (he₂ : e₂ ∈ M.parts) (hne : e₁ ≠ e₂) :
    M.patternOfPair he₁ he₂ hne = M.patternOfPair he₂ he₁ hne.symm := by
  simp only [patternOfPair]; congr 1; exact Finset.pair_comm e₁ e₂

/-- A sub-matching `S ⊆ M.parts` is a **`Ps`-clique** if every pair of distinct edges in `S`
standardizes to an `r`-pattern in `Ps`. -/
@[expose] def IsPClique {r n : ℕ} (M : OrderedMatching r n) (Ps : Set (OrderedMatching r 2))
    (S : Finset (Finset (Fin (r * n)))) : Prop :=
  S ⊆ M.parts ∧ ∀ e₁ ∈ S, ∀ e₂ ∈ S, ∀ (hne : e₁ ≠ e₂), ∀ (h12 : {e₁, e₂} ⊆ M.parts),
    M.standardizeSubmatching {e₁, e₂} h12 (Finset.card_pair hne) ∈ Ps

lemma isPClique_iff_patternOfPair {r n : ℕ} {M : OrderedMatching r n}
    {Ps : Set (OrderedMatching r 2)} {S : Finset (Finset (Fin (r * n)))} :
    M.IsPClique Ps S ↔ ∃ hS : S ⊆ M.parts,
      ∀ e₁ (he₁ : e₁ ∈ S) e₂ (he₂ : e₂ ∈ S) (hne : e₁ ≠ e₂),
        M.patternOfPair (hS he₁) (hS he₂) hne ∈ Ps :=
  ⟨fun ⟨hS, hP⟩ ↦ ⟨hS, fun _ he₁ _ he₂ hne ↦ hP _ he₁ _ he₂ hne _⟩,
   fun ⟨hS, hP⟩ ↦ ⟨hS, fun _ he₁ _ he₂ hne _ ↦ hP _ he₁ _ he₂ hne⟩⟩

/-- The maximum number of edges `z_{Ps}(M)` in a `Ps`-clique contained in `M`. -/
noncomputable def zClique {r n : ℕ} (Ps : Set (OrderedMatching r 2))
    (M : OrderedMatching r n) : ℕ :=
  (@Finset.filter _ (M.IsPClique Ps) (Classical.decPred _) M.parts.powerset).sup Finset.card

lemma zClique_eq_sup {r n : ℕ} (Ps : Set (OrderedMatching r 2)) (M : OrderedMatching r n)
    [DecidablePred (M.IsPClique Ps)] :
    zClique Ps M = (M.parts.powerset.filter (M.IsPClique Ps)).sup Finset.card := by
  change (@Finset.filter _ _ (Classical.decPred _) _).sup Finset.card = _
  congr 1; ext S; simp only [Finset.mem_filter]

/-- Every `Ps`-clique `S` of `M` has cardinality at most `zClique Ps M`. -/
theorem le_zClique_of_isPClique {r n : ℕ} {Ps : Set (OrderedMatching r 2)}
    {M : OrderedMatching r n} {S : Finset (Finset (Fin (r * n)))} (hS : M.IsPClique Ps S) :
    #S ≤ zClique Ps M := by
  classical
  rw [zClique_eq_sup]
  exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS.1, hS⟩)

/-- Upper-bound characterization of `zClique Ps M`. -/
theorem zClique_le_iff {r n : ℕ} {Ps : Set (OrderedMatching r 2)}
    {M : OrderedMatching r n} {k : ℕ} :
    zClique Ps M ≤ k ↔ ∀ S, M.IsPClique Ps S → #S ≤ k := by
  classical
  rw [zClique_eq_sup]; exact ⟨fun h S hS ↦ (Finset.le_sup (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr hS.1, hS⟩)).trans h,
    fun h ↦ Finset.sup_le fun S hS ↦ h S (Finset.mem_filter.mp hS).2⟩

/-- The cardinality of `r`-patterns satisfies `2 * |OrderedMatching r 2| = \binom{2r}{r}` for
`1 ≤ r`. -/
theorem two_mul_card_rPattern {r : ℕ} (hr : 1 ≤ r) :
    2 * Fintype.card (OrderedMatching r 2) = (2 * r).choose r := by
  have hchoose : (2 * r).choose r * (r ! * r !) = (2 * r)! := by
    simpa [two_mul, mul_assoc] using Nat.choose_mul_factorial_mul_factorial (by omega : r ≤ 2 * r)
  have hmul : (2 * Fintype.card (OrderedMatching r 2)) * (r ! * r !) =
      Fintype.card (OrderedMatching r 2) * (2 ! * (r !) ^ 2) := by
    simp [Nat.factorial_two, sq]; ring
  exact Nat.eq_of_mul_eq_mul_right (mul_pos (Nat.factorial_pos r) (Nat.factorial_pos r))
    (hmul.trans <| (card_orderedMatching_mul hr 2).trans <| (by rw [mul_comm, ← hchoose]))

/-- Exact enumeration of `r`-patterns:
`|OrderedMatching r 2| = \binom{2r}{r} / 2` for `1 ≤ r`. -/
theorem card_rPattern {r : ℕ} (hr : 1 ≤ r) :
    Fintype.card (OrderedMatching r 2) = (2 * r).choose r / 2 := by
  rw [← two_mul_card_rPattern hr, Nat.mul_div_right _ (by omega)]

end Standardization

/-! ### 2. Two-Part Patterns and Classification for `r = 2` -/

section TwoPatterns

/-- Constructs an `r`-pattern (`1 ≤ r`) from a single `r`-element subset `A` and its
complement `Aᶜ`. -/
@[expose] def mkTwoPartPattern (r : ℕ) (hr : 1 ≤ r) (A : Finset (Fin (r * 2)))
    (hA : #A = r) : OrderedMatching r 2 where
  toFinpartition :=
    { parts := {A, Aᶜ}
      supIndep := by
        rw [Finset.supIndep_iff_pairwiseDisjoint]; intro b₁ hb₁ b₂ hb₂ hne
        dsimp only [Function.onFun, id]
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hb₁ hb₂
        rcases hb₁ with rfl | rfl <;> rcases hb₂ with rfl | rfl <;>
          first | exact absurd rfl hne | exact disjoint_compl_right | exact disjoint_compl_left
      sup_parts := by rw [Finset.sup_insert, Finset.sup_singleton]; exact Finset.union_compl A
      bot_notMem := by
        simp only [Finset.bot_eq_empty, Finset.mem_insert, Finset.mem_singleton]; rintro (h | h)
        · have hc := congrArg Finset.card h; rw [Finset.card_empty] at hc; omega
        · have hc := congrArg Finset.card h
          rw [Finset.card_empty, Finset.card_compl, Fintype.card_fin, hA] at hc; omega }
  card_part b hb := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb; rcases hb with rfl | rfl
    · exact hA
    · rw [Finset.card_compl, Fintype.card_fin, hA]; omega

lemma parts_mkTwoPartPattern (r : ℕ) (hr : 1 ≤ r) (A : Finset (Fin (r * 2))) (hA : #A = r) :
    (mkTwoPartPattern r hr A hA).parts = {A, Aᶜ} := by rw [parts_def]; rfl

/-- Canonical bijection between `r`-patterns (`1 ≤ r`) and `r`-element subsets of `Fin (r * 2)`
containing `0`. -/
@[expose] def rPatternEquivZeroMem {r : ℕ} (hr : 1 ≤ r) :
    OrderedMatching r 2 ≃
      {A : Finset (Fin (r * 2)) // #A = r ∧ (⟨0, by omega⟩ : Fin (r * 2)) ∈ A} where
  toFun P := ⟨P.toFinpartition.part ⟨0, by omega⟩,
    P.card_part _ (P.toFinpartition.part_mem.mpr (Finset.mem_univ _)),
    P.toFinpartition.mem_part (Finset.mem_univ _)⟩
  invFun A := mkTwoPartPattern r hr A.1 A.2.1
  left_inv P := by
    apply toFinpartition_injective; apply Finpartition.ext
    change ({P.toFinpartition.part ⟨0, by omega⟩,
        (P.toFinpartition.part ⟨0, by omega⟩)ᶜ} : Finset (Finset (Fin (r * 2)))) = P.parts
    set A := P.toFinpartition.part ⟨0, by omega⟩
    have hA : A ∈ P.parts := P.toFinpartition.part_mem.mpr (Finset.mem_univ _)
    obtain ⟨B, hB⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hA, P.card_parts hr])
    have hparts : P.parts = {A, B} := by rw [← Finset.insert_erase hA, hB]
    have hAB : A ≠ B := fun heq ↦ by
      have hmem : B ∈ P.parts.erase A := by rw [hB]; simp
      rw [heq] at hmem; exact Finset.notMem_erase B P.parts hmem
    have hBmem : B ∈ P.parts := by rw [hparts]; simp
    have hdisj : Disjoint A B := P.toFinpartition.disjoint hA hBmem hAB
    have hsup : A ∪ B = Finset.univ := by
      have h := P.toFinpartition.sup_parts; change P.parts.sup id = Finset.univ at h
      rwa [hparts, Finset.sup_insert, Finset.sup_singleton] at h
    have hBc : B = Aᶜ := Finset.ext fun x ↦ by
      simp only [Finset.mem_compl]
      exact ⟨fun hxB hxA ↦ Finset.disjoint_left.mp hdisj hxA hxB,
        fun hxA ↦ (Finset.mem_union.mp (hsup ▸ Finset.mem_univ x)).resolve_left hxA⟩
    rw [hparts, hBc]
  right_inv A := by
    ext1; dsimp only
    have hA : A.1 ∈ (mkTwoPartPattern r hr A.1 A.2.1).parts := by
      rw [parts_mkTwoPartPattern]; simp
    exact (mkTwoPartPattern r hr A.1 A.2.1).toFinpartition.part_eq_of_mem hA A.2.2

/-- Applying `rPatternEquivZeroMem hr` to `mkTwoPartPattern r hr A hA` recovers `A` whenever
`0 ∈ A`. -/
lemma rPatternEquivZeroMem_mkTwoPartPattern {r : ℕ} (hr : 1 ≤ r)
    {A : Finset (Fin (r * 2))} (hA : #A = r) (h0 : (⟨0, by omega⟩ : Fin (r * 2)) ∈ A) :
    (rPatternEquivZeroMem hr (mkTwoPartPattern r hr A hA)).1 = A :=
  congrArg Subtype.val ((rPatternEquivZeroMem hr).apply_symm_apply ⟨A, hA, h0⟩)

/-- Distinct `r`-element subsets containing `0` yield distinct `r`-patterns under
`mkTwoPartPattern`. -/
lemma mkTwoPartPattern_ne {r : ℕ} (hr : 1 ≤ r) {A₁ A₂ : Finset (Fin (r * 2))}
    {hA₁ : #A₁ = r} {hA₂ : #A₂ = r}
    (h0₁ : (⟨0, by omega⟩ : Fin (r * 2)) ∈ A₁) (h0₂ : (⟨0, by omega⟩ : Fin (r * 2)) ∈ A₂)
    (hne : A₁ ≠ A₂) : mkTwoPartPattern r hr A₁ hA₁ ≠ mkTwoPartPattern r hr A₂ hA₂ := fun h ↦ by
  apply hne; have := congrArg (fun P ↦ (rPatternEquivZeroMem hr P).1) h
  rwa [rPatternEquivZeroMem_mkTwoPartPattern hr hA₁ h0₁,
    rPatternEquivZeroMem_mkTwoPartPattern hr hA₂ h0₂] at this

/-- The alignment `2`-pattern `AABB`: `{{0, 1}, {2, 3}}`. -/
@[expose] def patternAABB : OrderedMatching 2 2 :=
  mkTwoPartPattern 2 (by omega) {0, 1} (by decide)

/-- The nesting `2`-pattern `ABBA`: `{{0, 3}, {1, 2}}`. -/
@[expose] def patternABBA : OrderedMatching 2 2 :=
  mkTwoPartPattern 2 (by omega) {0, 3} (by decide)

/-- The crossing `2`-pattern `ABAB`: `{{0, 2}, {1, 3}}`. -/
@[expose] def patternABAB : OrderedMatching 2 2 :=
  mkTwoPartPattern 2 (by omega) {0, 2} (by decide)

/-- The three `2`-patterns `AABB`, `ABBA`, `ABAB` are pairwise distinct. -/
theorem patternAABB_ne_patternABBA : patternAABB ≠ patternABBA :=
  mkTwoPartPattern_ne (by omega) (by decide) (by decide) (by decide)

/-- `patternAABB` and `patternABAB` are distinct. -/
theorem patternAABB_ne_patternABAB : patternAABB ≠ patternABAB :=
  mkTwoPartPattern_ne (by omega) (by decide) (by decide) (by decide)

/-- `patternABBA` and `patternABAB` are distinct. -/
theorem patternABBA_ne_patternABAB : patternABBA ≠ patternABAB :=
  mkTwoPartPattern_ne (by omega) (by decide) (by decide) (by decide)

/-- Every `2`-pattern is `patternAABB`, `patternABBA`, or `patternABAB`. -/
theorem eq_patternAABB_or_patternABBA_or_patternABAB (P : OrderedMatching 2 2) :
    P = patternAABB ∨ P = patternABBA ∨ P = patternABAB := by
  let e := rPatternEquivZeroMem (r := 2) (by omega); let A := (e P).1
  have h0A : (0 : Fin 4) ∈ A := (e P).2.2
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem h0A, (e P).2.1])
  have hAx : A = {0, x} := by rw [← Finset.insert_erase h0A, hx]
  have hne0 : x ≠ 0 := (Finset.mem_erase.mp (hx ▸ Finset.mem_singleton_self x)).1
  have hmk : ∀ {B : Finset (Fin 4)} (hB : #B = 2), (0 : Fin 4) ∈ B → A = B →
      P = mkTwoPartPattern 2 (by omega) B hB := fun hB h0B hAB ↦ e.injective (Subtype.ext
    (hAB.trans (rPatternEquivZeroMem_mkTwoPartPattern (r := 2) (by omega) hB h0B).symm))
  fin_cases x <;> first
    | exact absurd rfl hne0
    | exact Or.inl (hmk (by decide) (by decide) hAx)
    | exact Or.inr (Or.inr (hmk (by decide) (by decide) hAx))
    | exact Or.inr (Or.inl (hmk (by decide) (by decide) hAx))

private lemma two_edge_endpoints {n : ℕ} {M : OrderedMatching 2 n} {e : Finset (Fin (2 * n))}
    (he : e ∈ M.parts) : ∃ a b : Fin (2 * n), a < b ∧ e = {a, b} := by
  obtain ⟨x, hx⟩ := M.mem_parts_two_iff.mp he
  rcases lt_or_gt_of_ne (M.partner_ne x).symm with hlt | hgt
  · exact ⟨x, M.partner x, hlt, hx⟩
  · exact ⟨M.partner x, x, hgt, by rw [hx, Finset.pair_comm]⟩

private lemma patternOfPair_eq_of_tuple {n : ℕ} {M : OrderedMatching 2 n}
    {e₁ e₂ : Finset (Fin (2 * n))} (he₁ : e₁ ∈ M.parts) (he₂ : e₂ ∈ M.parts) (hne : e₁ ≠ e₂)
    (f : Fin 4 → Fin (2 * n)) (hf_mono : StrictMono f)
    (hf_mem : ∀ i : Fin 4, f i ∈ ({e₁, e₂} : Finset (Finset (Fin (2 * n)))).biUnion id)
    {A B : Finset (Fin 4)} (hA : #A = 2) (hAc : Aᶜ = B)
    (hmap1 : A.map ⟨f, hf_mono.injective⟩ = e₁) (hmap2 : B.map ⟨f, hf_mono.injective⟩ = e₂) :
    M.patternOfPair he₁ he₂ hne = mkTwoPartPattern 2 (by omega) A hA := by
  have h12 : ({e₁, e₂} : Finset (Finset (Fin (2 * n)))) ⊆ M.parts :=
    Finset.insert_subset_iff.mpr ⟨he₁, Finset.singleton_subset_iff.mpr he₂⟩
  have hf_eq := Finset.orderEmbOfFin_unique
    (card_biUnion_submatching M {e₁, e₂} h12 (Finset.card_pair hne)) hf_mem hf_mono
  rw [patternOfPair, standardizeSubmatching_eq_iff]; intro e' he'
  rw [parts_mkTwoPartPattern] at he'
  have hemb_eq : (M.submatchingOrderEmb {e₁, e₂} h12 (Finset.card_pair hne)).toEmbedding =
      ⟨f, hf_mono.injective⟩ := by ext1 i; exact congrFun hf_eq.symm i
  rw [hemb_eq]; rcases Finset.mem_insert.mp he' with rfl | he''
  · rw [hmap1]; simp
  · rw [Finset.mem_singleton.mp he'', hAc, hmap2]; simp

private lemma strictMono_fin4 {α : Type*} [Preorder α] {x₀ x₁ x₂ x₃ : α}
    (h01 : x₀ < x₁) (h12 : x₁ < x₂) (h23 : x₂ < x₃) : StrictMono ![x₀, x₁, x₂, x₃] := by
  intro i j hij; fin_cases i <;> fin_cases j <;> first
    | exact absurd hij (by decide) | exact h01 | exact h12 | exact h23
    | exact h01.trans h12 | exact h12.trans h23 | exact h01.trans (h12.trans h23)

private lemma patternOfPair_two_of_ordered {n : ℕ} {M : OrderedMatching 2 n}
    {e₁ e₂ : Finset (Fin (2 * n))} (he₁ : e₁ ∈ M.parts) (he₂ : e₂ ∈ M.parts) (hne : e₁ ≠ e₂)
    {a₁ b₁ a₂ b₂ : Fin (2 * n)} (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂)
    (he1 : e₁ = {a₁, b₁}) (he2 : e₂ = {a₂, b₂}) (ha12 : a₁ < a₂) :
    (b₁ < a₂ → M.patternOfPair he₁ he₂ hne = patternAABB) ∧
    (b₂ < b₁ → M.patternOfPair he₁ he₂ hne = patternABBA) ∧
    (a₂ < b₁ ∧ b₁ < b₂ → M.patternOfPair he₁ he₂ hne = patternABAB) := by
  have hmem : ∀ x ∈ ({a₁, b₁, a₂, b₂} : Finset (Fin (2 * n))),
      x ∈ ({e₁, e₂} : Finset (Finset (Fin (2 * n)))).biUnion id := fun x hx ↦ by
    simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨e₁, Or.inl rfl, by rw [he1]; simp⟩
    · exact ⟨e₁, Or.inl rfl, by rw [he1]; simp⟩
    · exact ⟨e₂, Or.inr rfl, by rw [he2]; simp⟩
    · exact ⟨e₂, Or.inr rfl, by rw [he2]; simp⟩
  refine ⟨fun hba ↦ ?_, fun hbb ↦ ?_, fun hcr ↦ ?_⟩
  · let f := ![a₁, b₁, a₂, b₂]; rw [patternAABB]
    exact patternOfPair_eq_of_tuple he₁ he₂ hne f (strictMono_fin4 hab₁ hba hab₂)
      (fun i ↦ hmem (f i) (by fin_cases i <;> simp [f])) (by decide)
      (by decide : ({0, 1} : Finset (Fin 4))ᶜ = {2, 3}) (by ext x; simp [f, he1])
      (by ext x; simp [f, he2])
  · let f := ![a₁, a₂, b₂, b₁]; rw [patternABBA]
    exact patternOfPair_eq_of_tuple he₁ he₂ hne f (strictMono_fin4 ha12 hab₂ hbb)
      (fun i ↦ hmem (f i) (by fin_cases i <;> simp [f])) (by decide)
      (by decide : ({0, 3} : Finset (Fin 4))ᶜ = {1, 2})
      (by ext x; simp [f, he1, Finset.pair_comm]) (by ext x; simp [f, he2])
  · let f := ![a₁, a₂, b₁, b₂]; rw [patternABAB]
    exact patternOfPair_eq_of_tuple he₁ he₂ hne f (strictMono_fin4 ha12 hcr.1 hcr.2)
      (fun i ↦ hmem (f i) (by fin_cases i <;> simp [f])) (by decide)
      (by decide : ({0, 2} : Finset (Fin 4))ᶜ = {1, 3}) (by ext x; simp [f, he1])
      (by ext x; simp [f, he2])

private lemma min_max_pair {n : ℕ} {a b : Fin (2 * n)} (hab : a < b)
    (h : ({a, b} : Finset (Fin (2 * n))).Nonempty) :
    ({a, b} : Finset (Fin (2 * n))).min' h = a ∧ ({a, b} : Finset (Fin (2 * n))).max' h = b := by
  refine ⟨?_, ?_⟩
  · rw [Finset.min'_eq_iff]; refine ⟨by simp, fun y hy ↦ ?_⟩
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact le_rfl
    · rw [Finset.mem_singleton.mp hy']; exact hab.le
  · rw [Finset.max'_eq_iff]; refine ⟨by simp, fun y hy ↦ ?_⟩
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact hab.le
    · rw [Finset.mem_singleton.mp hy']

private lemma patternOfPair_of_isAlignment {n : ℕ} {M : OrderedMatching 2 n}
    {e₁ e₂ : Finset (Fin (2 * n))} (he₁ : e₁ ∈ M.parts) (he₂ : e₂ ∈ M.parts) (hne : e₁ ≠ e₂)
    (hal : IsAlignment e₁ e₂) : M.patternOfPair he₁ he₂ hne = patternAABB := by
  obtain ⟨a₁, b₁, hab₁, he1⟩ := two_edge_endpoints he₁
  obtain ⟨a₂, b₂, hab₂, he2⟩ := two_edge_endpoints he₂
  rw [isAlignment_iff] at hal; rcases hal with h | h
  · have hb₁a₂ : b₁ < a₂ := h b₁ (by rw [he1]; simp) a₂ (by rw [he2]; simp)
    exact (patternOfPair_two_of_ordered he₁ he₂ hne hab₁ hab₂ he1 he2 (hab₁.trans hb₁a₂)).1 hb₁a₂
  · have hb₂a₁ : b₂ < a₁ := h b₂ (by rw [he2]; simp) a₁ (by rw [he1]; simp)
    rw [patternOfPair_comm]
    exact (patternOfPair_two_of_ordered he₂ he₁ hne.symm hab₂ hab₁ he2 he1
      (hab₂.trans hb₂a₁)).1 hb₂a₁

private lemma patternOfPair_of_isNesting {n : ℕ} {M : OrderedMatching 2 n}
    {e₁ e₂ : Finset (Fin (2 * n))} (he₁ : e₁ ∈ M.parts) (he₂ : e₂ ∈ M.parts) (hne : e₁ ≠ e₂)
    (hnest : IsNesting e₁ e₂) : M.patternOfPair he₁ he₂ hne = patternABBA := by
  obtain ⟨a₁, b₁, hab₁, he1⟩ := two_edge_endpoints he₁
  obtain ⟨a₂, b₂, hab₂, he2⟩ := two_edge_endpoints he₂
  rw [isNesting_iff] at hnest; rcases hnest with ⟨h₁, h₂, h | h⟩ <;> subst he1 he2 <;>
    rw [(min_max_pair hab₁ h₁).1, (min_max_pair hab₁ h₁).2,
      (min_max_pair hab₂ h₂).1, (min_max_pair hab₂ h₂).2] at h
  · exact (patternOfPair_two_of_ordered he₁ he₂ hne hab₁ hab₂ rfl rfl h.1).2.1 h.2
  · rw [patternOfPair_comm]
    exact (patternOfPair_two_of_ordered he₂ he₁ hne.symm hab₂ hab₁ rfl rfl h.1).2.1 h.2

private lemma patternOfPair_of_isCrossing {n : ℕ} {M : OrderedMatching 2 n}
    {e₁ e₂ : Finset (Fin (2 * n))} (he₁ : e₁ ∈ M.parts) (he₂ : e₂ ∈ M.parts) (hne : e₁ ≠ e₂)
    (hcr : IsCrossing e₁ e₂) : M.patternOfPair he₁ he₂ hne = patternABAB := by
  obtain ⟨a₁, b₁, hab₁, he1⟩ := two_edge_endpoints he₁
  obtain ⟨a₂, b₂, hab₂, he2⟩ := two_edge_endpoints he₂
  rw [isCrossing_iff] at hcr; rcases hcr with ⟨h₁, h₂, h | h⟩ <;> subst he1 he2 <;>
    rw [(min_max_pair hab₁ h₁).1, (min_max_pair hab₁ h₁).2,
      (min_max_pair hab₂ h₂).1, (min_max_pair hab₂ h₂).2] at h
  · exact (patternOfPair_two_of_ordered he₁ he₂ hne hab₁ hab₂ rfl rfl h.1).2.2 ⟨h.2.1, h.2.2⟩
  · rw [patternOfPair_comm]
    exact (patternOfPair_two_of_ordered he₂ he₁ hne.symm hab₂ hab₁ rfl rfl h.1).2.2 ⟨h.2.1, h.2.2⟩

private lemma patternOfPair_trich {n : ℕ} {M : OrderedMatching 2 n}
    {e₁ e₂ : Finset (Fin (2 * n))} (he₁ : e₁ ∈ M.parts) (he₂ : e₂ ∈ M.parts) (hne : e₁ ≠ e₂) :
    (M.patternOfPair he₁ he₂ hne = patternAABB ↔ IsAlignment e₁ e₂) ∧
      (M.patternOfPair he₁ he₂ hne = patternABBA ↔ IsNesting e₁ e₂) ∧
      (M.patternOfPair he₁ he₂ hne = patternABAB ↔ IsCrossing e₁ e₂) := by
  have ha := patternOfPair_of_isAlignment he₁ he₂ hne
  have hn := patternOfPair_of_isNesting he₁ he₂ hne
  have hc := patternOfPair_of_isCrossing he₁ he₂ hne
  refine ⟨⟨fun hp ↦ ?_, ha⟩, ⟨fun hp ↦ ?_, hn⟩, ⟨fun hp ↦ ?_, hc⟩⟩ <;>
    rcases (pattern_trichotomy he₁ he₂ hne).1 with h | h | h <;> first
      | exact h
      | exact absurd (hp.symm.trans (ha h)) patternAABB_ne_patternABBA.symm
      | exact absurd (hp.symm.trans (ha h)) patternAABB_ne_patternABAB.symm
      | exact absurd (hp.symm.trans (hn h)) patternAABB_ne_patternABBA
      | exact absurd (hp.symm.trans (hn h)) patternABBA_ne_patternABAB.symm
      | exact absurd (hp.symm.trans (hc h)) patternAABB_ne_patternABAB
      | exact absurd (hp.symm.trans (hc h)) patternABBA_ne_patternABAB

/-- Two distinct edges of an ordered `2`-matching form `patternAABB` iff they form an alignment.
-/
theorem patternOfPair_eq_patternAABB_iff {n : ℕ} {M : OrderedMatching 2 n}
    {e₁ e₂ : Finset (Fin (2 * n))} (he₁ : e₁ ∈ M.parts) (he₂ : e₂ ∈ M.parts) (hne : e₁ ≠ e₂) :
    M.patternOfPair he₁ he₂ hne = patternAABB ↔ IsAlignment e₁ e₂ :=
  (patternOfPair_trich he₁ he₂ hne).1

/-- Two distinct edges of an ordered `2`-matching form `patternABBA` iff they form a nesting. -/
theorem patternOfPair_eq_patternABBA_iff {n : ℕ} {M : OrderedMatching 2 n}
    {e₁ e₂ : Finset (Fin (2 * n))} (he₁ : e₁ ∈ M.parts) (he₂ : e₂ ∈ M.parts) (hne : e₁ ≠ e₂) :
    M.patternOfPair he₁ he₂ hne = patternABBA ↔ IsNesting e₁ e₂ :=
  (patternOfPair_trich he₁ he₂ hne).2.1

/-- Two distinct edges of an ordered `2`-matching form `patternABAB` iff they form a crossing. -/
theorem patternOfPair_eq_patternABAB_iff {n : ℕ} {M : OrderedMatching 2 n}
    {e₁ e₂ : Finset (Fin (2 * n))} (he₁ : e₁ ∈ M.parts) (he₂ : e₂ ∈ M.parts) (hne : e₁ ≠ e₂) :
    M.patternOfPair he₁ he₂ hne = patternABAB ↔ IsCrossing e₁ e₂ :=
  (patternOfPair_trich he₁ he₂ hne).2.2

private lemma not_isAlignment_self {n : ℕ} {M : OrderedMatching 2 n}
    {e : Finset (Fin (2 * n))} (he : e ∈ M.parts) : ¬ IsAlignment e e := by
  obtain ⟨x, hx⟩ := M.toFinpartition.nonempty_of_mem_parts he
  rw [isAlignment_iff]; rintro (h | h) <;> exact lt_irrefl x (h x hx x hx)

/-- A sub-matching `S` of `M : OrderedMatching 2 n` is a `{ABAB, ABBA}`-clique if and only if
it is a bipartite sub-matching. -/
theorem isPClique_two_patterns_iff_isBipartiteSubmatching {n : ℕ} (M : OrderedMatching 2 n)
    (S : Finset (Finset (Fin (2 * n)))) :
    M.IsPClique {patternABAB, patternABBA} S ↔ M.IsBipartiteSubmatching S := by
  rw [isPClique_iff_patternOfPair]
  refine ⟨fun ⟨hS, hP⟩ ↦ (isBipartiteSubmatching_iff_no_alignment M hS).mpr
      fun e₁ he₁ e₂ he₂ ↦ ?_, fun hB ↦ ?_⟩
  · by_cases hne : e₁ = e₂
    · subst hne; exact not_isAlignment_self (hS he₁)
    · rw [← patternOfPair_eq_patternAABB_iff (hS he₁) (hS he₂) hne]
      rcases hP e₁ he₁ e₂ he₂ hne with h | h <;> rw [h]
      · exact patternAABB_ne_patternABAB.symm
      · exact patternAABB_ne_patternABBA.symm
  · have hS : S ⊆ M.parts := (isBipartiteSubmatching_def M S ▸ hB).1
    refine ⟨hS, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
    have hneA : M.patternOfPair (hS he₁) (hS he₂) hne ≠ patternAABB :=
      (patternOfPair_eq_patternAABB_iff (hS he₁) (hS he₂) hne).not.mpr
        ((isBipartiteSubmatching_iff_no_alignment M hS).mp hB e₁ he₁ e₂ he₂)
    rcases eq_patternAABB_or_patternABBA_or_patternABAB (M.patternOfPair (hS he₁) (hS he₂) hne)
      with h | h | h <;> first | exact absurd h hneA | exact Or.inr h | exact Or.inl h

/-- For `r = 2`, the `{ABAB, ABBA}`-clique number equals the sock number:
`z_{ABAB, ABBA}(M) = y(M)`. -/
theorem zClique_two_patterns_eq_sockNumber {n : ℕ} (M : OrderedMatching 2 n) :
    zClique {patternABAB, patternABBA} M = M.sockNumber := by
  classical
  rw [zClique_eq_sup, sockNumber_eq_max_bipartiteSubmatching]
  congr 1; ext S; simp only [Finset.mem_filter, isPClique_two_patterns_iff_isBipartiteSubmatching]

/-- For `r = 2`, the `{AABB}`-free extremal number equals the sock number:
`ex_{AABB}(M) = y(M)`. -/
theorem exFamily_patternAABB_eq_sockNumber {n : ℕ} (M : OrderedMatching 2 n) :
    exFamily {⟨2, patternAABB⟩} M = M.sockNumber := by
  classical
  rw [exFamily_eq_sup, sockNumber_eq_max_bipartiteSubmatching]
  congr 1; ext S; simp only [Finset.mem_filter, Finset.mem_powerset, and_congr_right_iff]
  refine fun hS ↦ ⟨fun ⟨hS', hf⟩ ↦ (isBipartiteSubmatching_iff_no_alignment M hS').mpr
      fun e₁ he₁ e₂ he₂ ↦ ?_, fun hB ↦ ⟨hS, fun ⟨m, F⟩ hF hcon ↦ ?_⟩⟩
  · by_cases hne : e₁ = e₂
    · subst hne; exact not_isAlignment_self (hS' he₁)
    · rw [← patternOfPair_eq_patternAABB_iff (hS' he₁) (hS' he₂) hne]; intro hp
      apply hf ⟨2, patternAABB⟩ (Set.mem_singleton _)
      rw [containsMatching_standardizeSubmatching_iff]
      exact ⟨{e₁, e₂}, Finset.insert_subset_iff.mpr
        ⟨he₁, Finset.singleton_subset_iff.mpr he₂⟩, Finset.card_pair hne, hp⟩
  · rcases Set.mem_singleton_iff.mp hF with ⟨rfl, rfl⟩
    obtain ⟨T, hT, hT2, hp⟩ := (containsMatching_standardizeSubmatching_iff ..).mp hcon
    obtain ⟨e₁, e₂, hne, rfl⟩ := Finset.card_eq_two.mp hT2
    exact (isBipartiteSubmatching_iff_no_alignment M hS).mp hB e₁ (hT (by simp)) e₂ (hT (by simp))
      ((patternOfPair_eq_patternAABB_iff (hS (hT (by simp))) (hS (hT (by simp))) hne).mp hp)

end TwoPatterns

end OrderedMatching

end Papers.arxiv_2402_02223
