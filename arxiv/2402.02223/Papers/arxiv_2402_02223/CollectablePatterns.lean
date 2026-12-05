module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrzej Dudek, Jarosław Grytczuk, Andrzej Ruciński, "Largest bipartite sub-matchings of a random
ordered matching or a problem with socks", arXiv:2402.02223v1, https://arxiv.org/abs/2402.02223.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2402_02223.Patterns

/-!
# Collectable Patterns and `r`-Partite Patterns `\mathcal{Q}^{(r)}`

Formalization of collectable `r`-patterns, uniform boundedness `z_P(M) = O(1)` for
non-collectable patterns, uniqueness of `P_0 = AABABB` as the sole non-collectable `3`-pattern,
and the `r`-partite pattern family `\mathcal{Q}^{(r)}` from Section 4 of Andrzej Dudek, Jarosław
Grytczuk, and Andrzej Ruciński, *Largest bipartite sub-matchings of a random ordered matching or a
problem with socks* (`arXiv:2402.02223v1`, `main.tex`).

## Main declarations

- `Papers.arxiv_2402_02223.OrderedMatching.IsCollectable`,
  `Papers.arxiv_2402_02223.OrderedMatching.zClique_bounded_of_not_isCollectable`: collectable
  `r`-patterns and uniform boundedness `z_P(M) = O(1)` for non-collectable patterns.
- `Papers.arxiv_2402_02223.OrderedMatching.patternAABABB`,
  `Papers.arxiv_2402_02223.OrderedMatching.card_le_two_of_isPClique_patternAABABB`,
  `Papers.arxiv_2402_02223.OrderedMatching.zClique_patternAABABB_le_two`,
  `Papers.arxiv_2402_02223.OrderedMatching.not_isCollectable_patternAABABB`,
  `Papers.arxiv_2402_02223.OrderedMatching.not_isCollectable_three_iff`,
  `Papers.arxiv_2402_02223.OrderedMatching.isCollectable_three_iff`: proof that
  `P_0 = AABABB` admits no `{P_0}`-cliques of size `> 2` (`z_{AABABB}(M) ≤ 2`) and is the unique
  non-collectable `3`-pattern.
- `Papers.arxiv_2402_02223.OrderedMatching.IsRPartitePattern`,
  `Papers.arxiv_2402_02223.OrderedMatching.rPartitePatterns`,
  `Papers.arxiv_2402_02223.OrderedMatching.card_rPartitePatterns`,
  `Papers.arxiv_2402_02223.OrderedMatching.patternABABAB`,
  `Papers.arxiv_2402_02223.OrderedMatching.patternABBAAB`,
  `Papers.arxiv_2402_02223.OrderedMatching.patternABABBA`,
  `Papers.arxiv_2402_02223.OrderedMatching.patternABBABA`,
  `Papers.arxiv_2402_02223.OrderedMatching.rPartitePatterns_three`,
  `Papers.arxiv_2402_02223.OrderedMatching.isCollectable_of_mem_rPartitePatterns`: `r`-partite
  patterns `\mathcal{Q}^{(r)}`, their exact count `2^{r - 1}`, explicit enumeration for `r = 3`,
  and collectability of every `P ∈ \mathcal{Q}^{(r)}`.

## Source correspondence

- `main.tex`:
  - Section 4 (`lines 610–622`): collectable patterns, uniform boundedness `z_P(M) = O(1)` for
    non-collectable patterns, uniqueness of `P_0 = AABABB` among non-collectable `3`-patterns,
    and `r`-partite patterns `\mathcal{Q}^{(r)}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_02223

open Finset

namespace OrderedMatching

section CollectableAndRPartite

/-- An `r`-pattern `P` is **collectable** if for every `k : ℕ` there exists an ordered
`r`-matching containing a `{P}`-clique of size `k`. -/
@[expose] def IsCollectable {r : ℕ} (P : OrderedMatching r 2) : Prop :=
  ∀ k : ℕ, ∃ n, ∃ M : OrderedMatching r n, ∃ S, #S = k ∧ M.IsPClique {P} S

lemma isCollectable_def {r : ℕ} (P : OrderedMatching r 2) :
    IsCollectable P =
      (∀ k : ℕ, ∃ n, ∃ M : OrderedMatching r n, ∃ S, #S = k ∧ M.IsPClique {P} S) :=
  rfl

lemma isCollectable_iff {r : ℕ} (P : OrderedMatching r 2) :
    IsCollectable P ↔
      ∀ k : ℕ, ∃ n, ∃ M : OrderedMatching r n, ∃ S, #S = k ∧ M.IsPClique {P} S :=
  Iff.rfl

/-- For every non-collectable `r`-pattern `P`, the clique number `z_P(M)` is uniformly bounded
over all ordered `r`-matchings `M`. -/
theorem zClique_bounded_of_not_isCollectable {r : ℕ} {P : OrderedMatching r 2}
    (hP : ¬ IsCollectable P) :
    ∃ K : ℕ, ∀ (n : ℕ) (M : OrderedMatching r n), M.zClique {P} ≤ K := by
  rw [isCollectable_iff] at hP
  push Not at hP
  obtain ⟨k, hk⟩ := hP
  refine ⟨k, fun n M ↦ zClique_le_iff.mpr fun S hS ↦ ?_⟩
  by_contra! hgt
  obtain ⟨T, hTS, hTk⟩ := Finset.exists_subset_card_eq hgt.le
  have hT : M.IsPClique {P} T :=
    ⟨hTS.trans hS.1, fun e₁ he₁ e₂ he₂ hne h12 ↦ hS.2 e₁ (hTS he₁) e₂ (hTS he₂) hne h12⟩
  exact hk n M T hTk hT

/-- The non-collectable `3`-pattern `P_0 = AABABB` (`{{0, 1, 3}, {2, 4, 5}}`). -/
@[expose] def patternAABABB : OrderedMatching 3 2 :=
  mkTwoPartPattern 3 (by omega) {0, 1, 3} (by decide)

private lemma strictMono_fin3 {α : Type*} [Preorder α] {x₀ x₁ x₂ : α}
    (h01 : x₀ < x₁) (h12 : x₁ < x₂) : StrictMono ![x₀, x₁, x₂] := by
  intro i j hij; fin_cases i <;> fin_cases j <;> first
    | exact absurd hij (by decide) | exact h01 | exact h12 | exact h01.trans h12

private lemma patternAABABB_pair_bounds {n : ℕ} {M : OrderedMatching 3 n}
    {e₁ e₂ : Finset (Fin (3 * n))} (he₁ : e₁ ∈ M.parts) (he₂ : e₂ ∈ M.parts) (hne : e₁ ≠ e₂)
    (hp : M.patternOfPair he₁ he₂ hne = patternAABABB)
    (hlt : e₁.orderEmbOfFin (M.card_part e₁ he₁) 0 <
      e₂.orderEmbOfFin (M.card_part e₂ he₂) 0) :
    e₁.orderEmbOfFin (M.card_part e₁ he₁) 2 < e₂.orderEmbOfFin (M.card_part e₂ he₂) 1 ∧
      e₁.orderEmbOfFin (M.card_part e₁ he₁) 1 < e₂.orderEmbOfFin (M.card_part e₂ he₂) 0 ∧
      e₂.orderEmbOfFin (M.card_part e₂ he₂) 0 < e₁.orderEmbOfFin (M.card_part e₁ he₁) 2 := by
  let f₁ := e₁.orderEmbOfFin (M.card_part e₁ he₁)
  let f₂ := e₂.orderEmbOfFin (M.card_part e₂ he₂)
  let h12 : ({e₁, e₂} : Finset (Finset (Fin (3 * n)))) ⊆ M.parts :=
    Finset.insert_subset_iff.mpr ⟨he₁, Finset.singleton_subset_iff.mpr he₂⟩
  let emb := M.submatchingOrderEmb {e₁, e₂} h12 (Finset.card_pair hne)
  have hmemA : ({0, 1, 3} : Finset (Fin 6)) ∈ patternAABABB.parts := by
    rw [patternAABABB, parts_mkTwoPartPattern]; simp
  have hmemB : ({2, 4, 5} : Finset (Fin 6)) ∈ patternAABABB.parts := by
    rw [patternAABABB, parts_mkTwoPartPattern,
      ← (by decide : ({0, 1, 3} : Finset (Fin 6))ᶜ = {2, 4, 5})]; simp
  have hp' := standardizeSubmatching_eq_iff.mp hp
  have hA_in := hp' _ hmemA; have hB_in := hp' _ hmemB
  have hAB_ne : ({0, 1, 3} : Finset (Fin 6)).map emb.toEmbedding ≠
      ({2, 4, 5} : Finset (Fin 6)).map emb.toEmbedding :=
    fun h ↦ absurd (Finset.map_inj.mp h) (by decide)
  have hA_eq : ({0, 1, 3} : Finset (Fin 6)).map emb.toEmbedding = e₁ := by
    rcases Finset.mem_insert.mp hA_in with h1 | h2
    · exact h1
    · exfalso; have h2' := Finset.mem_singleton.mp h2
      have hB_eq : ({2, 4, 5} : Finset (Fin 6)).map emb.toEmbedding = e₁ :=
        (Finset.mem_insert.mp hB_in).resolve_right
          (fun hb ↦ hAB_ne (h2'.trans (Finset.mem_singleton.mp hb).symm))
      obtain ⟨i, hi⟩ : emb 0 ∈ Set.range f₂ := by
        rw [Finset.range_orderEmbOfFin, ← h2']; exact Finset.mem_map.mpr ⟨0, by decide, rfl⟩
      have hf1 : f₁ 0 ∈ e₁ := Finset.orderEmbOfFin_mem _ _ 0
      rw [← hB_eq, Finset.mem_map] at hf1; obtain ⟨j, hj, hjf⟩ := hf1
      have h0j : (0 : Fin 6) < j := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl <;> decide
      exact absurd (hlt.trans_le (hi ▸ f₂.monotone (Fin.zero_le i)))
        (not_lt.mpr (hjf ▸ emb.strictMono h0j).le)
  have hB_eq : ({2, 4, 5} : Finset (Fin 6)).map emb.toEmbedding = e₂ :=
    Finset.mem_singleton.mp ((Finset.mem_insert.mp hB_in).resolve_left
      (fun hb ↦ hAB_ne (hA_eq.trans hb.symm)))
  have hg1_eq : ![emb 0, emb 1, emb 3] = f₁ :=
    Finset.orderEmbOfFin_unique (M.card_part e₁ he₁)
      (fun i ↦ by
        rw [← hA_eq, Finset.mem_map]
        fin_cases i <;> [exact ⟨0, by decide, rfl⟩; exact ⟨1, by decide, rfl⟩;
          exact ⟨3, by decide, rfl⟩])
      (strictMono_fin3 (emb.strictMono (by decide)) (emb.strictMono (by decide)))
  have hg2_eq : ![emb 2, emb 4, emb 5] = f₂ :=
    Finset.orderEmbOfFin_unique (M.card_part e₂ he₂)
      (fun i ↦ by
        rw [← hB_eq, Finset.mem_map]
        fin_cases i <;> [exact ⟨2, by decide, rfl⟩; exact ⟨4, by decide, rfl⟩;
          exact ⟨5, by decide, rfl⟩])
      (strictMono_fin3 (emb.strictMono (by decide)) (emb.strictMono (by decide)))
  refine ⟨?_, ?_, ?_⟩ <;> [change f₁ 2 < f₂ 1; change f₁ 1 < f₂ 0; change f₂ 0 < f₁ 2] <;>
    rw [← hg1_eq, ← hg2_eq] <;> exact emb.strictMono (by decide)

private def minVert3 {n : ℕ} (M : OrderedMatching 3 n) (e : Finset (Fin (3 * n))) : ℕ :=
  if he : e ∈ M.parts then (e.orderEmbOfFin (M.card_part e he) 0 : ℕ) else 0

private lemma minVert3_eq {n : ℕ} {M : OrderedMatching 3 n} {e : Finset (Fin (3 * n))}
    (he : e ∈ M.parts) :
    minVert3 M e = (e.orderEmbOfFin (M.card_part e he) 0 : ℕ) := dite_eq_left he

private lemma minVert3_ne {n : ℕ} {M : OrderedMatching 3 n} {x y : Finset (Fin (3 * n))}
    (hx : x ∈ M.parts) (hy : y ∈ M.parts) (hxy : x ≠ y) :
    minVert3 M x ≠ minVert3 M y := fun heq ↦ by
  have hval : (x.orderEmbOfFin (M.card_part x hx) 0 : ℕ) =
      (y.orderEmbOfFin (M.card_part y hy) 0 : ℕ) := by rwa [← minVert3_eq hx, ← minVert3_eq hy]
  exact Finset.disjoint_left.mp (M.toFinpartition.disjoint hx hy hxy)
    (Finset.orderEmbOfFin_mem x (M.card_part x hx) 0)
    (Fin.ext hval ▸ Finset.orderEmbOfFin_mem y (M.card_part y hy) 0)

private lemma patternAABABB_no_ordered_triple {n : ℕ} {M : OrderedMatching 3 n}
    {e₁ e₂ e₃ : Finset (Fin (3 * n))} (he₁ : e₁ ∈ M.parts) (he₂ : e₂ ∈ M.parts)
    (he₃ : e₃ ∈ M.parts) (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃)
    (hp12 : M.patternOfPair he₁ he₂ h12 = patternAABABB)
    (hp13 : M.patternOfPair he₁ he₃ h13 = patternAABABB)
    (hp23 : M.patternOfPair he₂ he₃ h23 = patternAABABB)
    (hlt12 : minVert3 M e₁ < minVert3 M e₂) (hlt23 : minVert3 M e₂ < minVert3 M e₃) : False := by
  rw [minVert3_eq he₁, minVert3_eq he₂] at hlt12; rw [minVert3_eq he₂, minVert3_eq he₃] at hlt23
  exact lt_irrefl _ ((patternAABABB_pair_bounds he₁ he₂ h12 hp12 (Fin.lt_def.mpr hlt12)).1.trans
    ((patternAABABB_pair_bounds he₂ he₃ h23 hp23 (Fin.lt_def.mpr hlt23)).2.1.trans
      (patternAABABB_pair_bounds he₁ he₃ h13 hp13 (Fin.lt_def.mpr (hlt12.trans hlt23))).2.2))

/-- Every `{AABABB}`-clique in an ordered `3`-matching has cardinality at most `2`. -/
theorem card_le_two_of_isPClique_patternAABABB {n : ℕ} {M : OrderedMatching 3 n}
    {S : Finset (Finset (Fin (3 * n)))} (hS : M.IsPClique {patternAABABB} S) : #S ≤ 2 := by
  by_contra hlt
  obtain ⟨e₁, e₂, e₃, he₁, he₂, he₃, h12, h13, h23⟩ :=
    Finset.two_lt_card_iff.mp (Nat.lt_of_not_le hlt)
  rw [isPClique_iff_patternOfPair] at hS; obtain ⟨hSM, hP⟩ := hS
  have hP' : ∀ {x y : Finset (Fin (3 * n))} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y),
      M.patternOfPair (hSM hx) (hSM hy) hxy = patternAABABB :=
    fun hx hy hxy ↦ Set.mem_singleton_iff.mp (hP _ hx _ hy hxy)
  have hno : ∀ {x y z : Finset (Fin (3 * n))} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
      (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z), minVert3 M x < minVert3 M y →
      minVert3 M y < minVert3 M z → False := fun hx hy hz hxy hxz hyz ↦
    patternAABABB_no_ordered_triple (hSM hx) (hSM hy) (hSM hz) hxy hxz hyz
      (hP' hx hy hxy) (hP' hx hz hxz) (hP' hy hz hyz)
  rcases lt_or_gt_of_ne (minVert3_ne (hSM he₁) (hSM he₂) h12) with h12' | h21' <;>
    rcases lt_or_gt_of_ne (minVert3_ne (hSM he₂) (hSM he₃) h23) with h23' | h32'
  · exact hno he₁ he₂ he₃ h12 h13 h23 h12' h23'
  · rcases lt_or_gt_of_ne (minVert3_ne (hSM he₁) (hSM he₃) h13) with h13' | h31' <;>
      [exact hno he₁ he₃ he₂ h13 h12 h23.symm h13' h32';
       exact hno he₃ he₁ he₂ h13.symm h23.symm h12 h31' h12']
  · rcases lt_or_gt_of_ne (minVert3_ne (hSM he₁) (hSM he₃) h13) with h13' | h31' <;>
      [exact hno he₂ he₁ he₃ h12.symm h23 h13 h21' h13';
       exact hno he₂ he₃ he₁ h23 h12.symm h13.symm h23' h31']
  · exact hno he₃ he₂ he₁ h23.symm h13.symm h12.symm h32' h21'

/-- Every ordered `3`-matching satisfies `z_{AABABB}(M) ≤ 2`. -/
theorem zClique_patternAABABB_le_two {n : ℕ} (M : OrderedMatching 3 n) :
    M.zClique {patternAABABB} ≤ 2 :=
  zClique_le_iff.mpr fun _ hS ↦ card_le_two_of_isPClique_patternAABABB hS

/-- The `3`-pattern `AABABB` is not collectable. -/
theorem not_isCollectable_patternAABABB : ¬ IsCollectable patternAABABB := fun h ↦ by
  obtain ⟨_, _, _, hc, hcl⟩ := h 3
  exact absurd (hc ▸ card_le_two_of_isPClique_patternAABABB hcl) (by omega)

/-- An `r`-pattern `P : OrderedMatching r 2` is **`r`-partite** if every consecutive `2`-block
`{2 * i, 2 * i + 1}` (`i : Fin r`) meets both parts of `P`. -/
@[expose] def IsRPartitePattern {r : ℕ} (P : OrderedMatching r 2) : Prop :=
  ∀ i : Fin r, ∀ e ∈ P.parts,
    (⟨2 * i.1, by omega⟩ : Fin (r * 2)) ∈ e ∨ (⟨2 * i.1 + 1, by omega⟩ : Fin (r * 2)) ∈ e

lemma isRPartitePattern_def {r : ℕ} (P : OrderedMatching r 2) :
    IsRPartitePattern P = (∀ i : Fin r, ∀ e ∈ P.parts,
      (⟨2 * i.1, by omega⟩ : Fin (r * 2)) ∈ e ∨
        (⟨2 * i.1 + 1, by omega⟩ : Fin (r * 2)) ∈ e) :=
  rfl

/-- Decidability of `IsRPartitePattern`. -/
instance instDecidablePredIsRPartitePattern {r : ℕ} : DecidablePred (@IsRPartitePattern r) :=
  fun P ↦ inferInstanceAs (Decidable (∀ i : Fin r, ∀ e ∈ P.parts,
    (⟨2 * i.1, by omega⟩ : Fin (r * 2)) ∈ e ∨ (⟨2 * i.1 + 1, by omega⟩ : Fin (r * 2)) ∈ e))

/-- The finite set `\mathcal{Q}^{(r)}` of all `r`-partite `r`-patterns. -/
@[expose] def rPartitePatterns (r : ℕ) : Finset (OrderedMatching r 2) :=
  Finset.univ.filter IsRPartitePattern

@[simp, grind =]
lemma mem_rPartitePatterns_iff {r : ℕ} {P : OrderedMatching r 2} :
    P ∈ rPartitePatterns r ↔ IsRPartitePattern P := by
  simp [rPartitePatterns]

private lemma mul_add_lt_mul {r k : ℕ} (i : Fin r) {t : ℕ} (ht : t < k) :
    k * i.1 + t < r * k := by
  have hi : i.1 + 1 ≤ r := i.isLt; nlinarith

private lemma mul_add_eq_mul_add_iff (k : ℕ) {i₁ i₂ t₁ t₂ : ℕ} (ht₁ : t₁ < k) (ht₂ : t₂ < k)
    (heq : k * i₁ + t₁ = k * i₂ + t₂) : i₁ = i₂ ∧ t₁ = t₂ := by
  have hi : i₁ = i₂ := by by_contra hne; rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
  exact ⟨hi, by subst hi; omega⟩

private def partiteElem {r : ℕ} (g : Fin r → Bool) (i : Fin r) : Fin (r * 2) :=
  ⟨2 * i.1 + if g i then 0 else 1, by
    have hi : i.1 < r := i.isLt; have h01 : (if g i then 0 else 1) < 2 := by split_ifs <;> omega
    omega⟩

private def partiteSubset {r : ℕ} (g : Fin r → Bool) : Finset (Fin (r * 2)) :=
  Finset.univ.image (partiteElem g)

private lemma card_partiteSubset {r : ℕ} (g : Fin r → Bool) : #(partiteSubset g) = r := by
  rw [partiteSubset, Finset.card_image_of_injective _ (fun i₁ i₂ h ↦ ?_), Finset.card_fin]
  have h1 : (if g i₁ then 0 else 1) < 2 := by split_ifs <;> omega
  have h2 : (if g i₂ then 0 else 1) < 2 := by split_ifs <;> omega
  exact Fin.ext (mul_add_eq_mul_add_iff 2 h1 h2 (congrArg Fin.val h)).1

private lemma compl_partiteSubset {r : ℕ} (g : Fin r → Bool) :
    (partiteSubset g)ᶜ = partiteSubset (fun i ↦ !(g i)) := by
  symm; refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    rw [Finset.mem_compl, partiteSubset, Finset.mem_image]; rintro ⟨j, _, hj⟩
    have h1 : (if g j then 0 else 1) < 2 := by split_ifs <;> omega
    have h2 : (if !(g i) then 0 else 1) < 2 := by split_ifs <;> omega
    obtain ⟨hji, hb⟩ := mul_add_eq_mul_add_iff 2 h1 h2 (congrArg Fin.val hj)
    have heq : j = i := Fin.ext hji; subst heq; cases hgi : g j <;> simp [hgi] at hb
  · rw [card_partiteSubset, Finset.card_compl, Fintype.card_fin, card_partiteSubset]; omega

private lemma mem_partiteSubset_bit {r : ℕ} {g : Fin r → Bool} (i : Fin r) (b : ℕ) (hb : b < 2) :
    (⟨2 * i.1 + b, by have := i.isLt; omega⟩ : Fin (r * 2)) ∈ partiteSubset g ↔
      g i = decide (b = 0) := by
  simp only [partiteSubset, partiteElem, Finset.mem_image, Finset.mem_univ, true_and, Fin.ext_iff]
  refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun hi ↦ ⟨i, ?_⟩⟩
  · have h1 : (if g j then 0 else 1) < 2 := by split_ifs <;> omega
    obtain ⟨hij, hrem⟩ := mul_add_eq_mul_add_iff 2 h1 hb hj
    have hji : j = i := Fin.ext hij; subst hji; cases hgj : g j <;> simp [hgj] at hrem ⊢ <;> omega
  · cases hgi : g i <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
      [simp [hgi] at hi; simp [hgi] at hi] <;> omega

private lemma isRPartitePattern_mkTwoPartPattern {r : ℕ} (hr : 1 ≤ r) (g : Fin r → Bool) :
    IsRPartitePattern (mkTwoPartPattern r hr (partiteSubset g) (card_partiteSubset g)) := by
  intro i e he; have := i.isLt; rw [parts_mkTwoPartPattern] at he
  rcases Finset.mem_insert.mp he with rfl | he'
  · cases hgi : g i
    · exact Or.inr ((mem_partiteSubset_bit i 1 (by omega)).mpr (by simp [hgi]))
    · exact Or.inl ((mem_partiteSubset_bit i 0 (by omega)).mpr (by simp [hgi]))
  · rw [Finset.mem_singleton.mp he']; simp only [Finset.mem_compl]
    have h0 := mem_partiteSubset_bit (g := g) i 0 (by omega)
    have h1 := mem_partiteSubset_bit (g := g) i 1 (by omega); cases hgi : g i <;> simp_all

private lemma partitePart_eq_partiteSubset {r : ℕ} (hr : 1 ≤ r)
    {P : OrderedMatching r 2} (hP : IsRPartitePattern P) :
    let A := P.toFinpartition.part ⟨0, by omega⟩
    let g : Fin r → Bool := fun i ↦ decide ((⟨2 * i.1, by omega⟩ : Fin (r * 2)) ∈ A)
    A = partiteSubset g ∧ g ⟨0, hr⟩ = true := by
  intro A g; have hA_mem : A ∈ P.parts := P.toFinpartition.part_mem.mpr (Finset.mem_univ _)
  have hP_eq : mkTwoPartPattern r hr A (P.card_part _ hA_mem) = P :=
    (rPatternEquivZeroMem hr).left_inv P
  have hAc_mem : Aᶜ ∈ P.parts := by rw [← hP_eq, parts_mkTwoPartPattern]; simp
  have hxor : ∀ i : Fin r,
      ((⟨2 * i.1 + 1, by omega⟩ : Fin (r * 2)) ∈ A ↔
        ¬ (⟨2 * i.1, by omega⟩ : Fin (r * 2)) ∈ A) := fun i ↦ by
    have h1 := hP i A hA_mem; have h2 := hP i Aᶜ hAc_mem
    simp only [Finset.mem_compl] at h2; tauto
  refine ⟨?_, decide_eq_true (P.toFinpartition.mem_part (Finset.mem_univ _))⟩
  ext x; let i : Fin r := ⟨x.1 / 2, by omega⟩; have := i.isLt
  rcases Nat.mod_two_eq_zero_or_one x.1 with hmod | hmod
  · rw [show x = ⟨2 * i.1 + 0, by omega⟩ from Fin.ext (by simp [i]; omega),
      mem_partiteSubset_bit i 0 (by omega)]; simp [g]
  · rw [show x = ⟨2 * i.1 + 1, by omega⟩ from Fin.ext (by simp [i]; omega),
      mem_partiteSubset_bit i 1 (by omega), hxor i]; simp [g]

private def rPartitePatternsEquivFun {r : ℕ} (hr : 1 ≤ r) :
    rPartitePatterns r ≃ (Fin (r - 1) → Bool) where
  toFun P := fun j ↦
    decide ((⟨2 * (j.1 + 1), by omega⟩ : Fin (r * 2)) ∈ P.1.toFinpartition.part ⟨0, by omega⟩)
  invFun f :=
    let g : Fin r → Bool := fun i ↦ if h : i.1 = 0 then true else f ⟨i.1 - 1, by omega⟩
    ⟨mkTwoPartPattern r hr (partiteSubset g) (card_partiteSubset g),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, isRPartitePattern_mkTwoPartPattern hr g⟩⟩
  left_inv P := by
    ext1; dsimp only
    obtain ⟨hAeq, hg0⟩ := partitePart_eq_partiteSubset hr (Finset.mem_filter.mp P.2).2
    let A := P.1.toFinpartition.part ⟨0, by omega⟩
    let g : Fin r → Bool := fun i ↦ decide ((⟨2 * i.1, by omega⟩ : Fin (r * 2)) ∈ A)
    let g' : Fin r → Bool := fun i ↦ if h : i.1 = 0 then true else
      decide ((⟨2 * ((⟨i.1 - 1, by omega⟩ : Fin (r - 1)).1 + 1), by omega⟩ : Fin (r * 2)) ∈ A)
    have hgg' : g' = g := by
      ext i; by_cases hi : i.1 = 0
      · rw [show i = ⟨0, hr⟩ from Fin.ext hi]; dsimp only [g', hi, ↓reduceDIte]; exact hg0.symm
      · dsimp only [g', g]
        rw [dite_eq_right hi, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
        have heq : 2 * (i.1 - 1 + 1) = 2 * i.1 := by omega
        simp_rw [heq]
    have h1 : mkTwoPartPattern r hr (partiteSubset g') (card_partiteSubset g') =
        mkTwoPartPattern r hr A (P.1.card_part _
          (P.1.toFinpartition.part_mem.mpr (Finset.mem_univ _))) := by congr 1; rw [hgg', ← hAeq]
    exact h1.trans ((rPatternEquivZeroMem hr).left_inv P.1)
  right_inv f := by
    ext j; dsimp only
    let g : Fin r → Bool := fun i ↦ if h : i.1 = 0 then true else f ⟨i.1 - 1, by omega⟩
    have h0 : (⟨0, by omega⟩ : Fin (r * 2)) ∈ partiteSubset g :=
      (mem_partiteSubset_bit ⟨0, hr⟩ 0 (by omega)).mpr (by simp [g])
    have hmem : partiteSubset g ∈ (mkTwoPartPattern r hr (partiteSubset g)
        (card_partiteSubset g)).parts := by rw [parts_mkTwoPartPattern]; simp
    rw [(mkTwoPartPattern r hr (partiteSubset g)
        (card_partiteSubset g)).toFinpartition.part_eq_of_mem hmem h0]
    have hj : (⟨2 * (j.1 + 1), by omega⟩ : Fin (r * 2)) =
        ⟨2 * (⟨j.1 + 1, by omega⟩ : Fin r).1 + 0, by omega⟩ := rfl
    rw [hj, Bool.eq_iff_iff, decide_eq_true_eq, mem_partiteSubset_bit _ 0 (by omega)]; simp [g]

/-- For `1 ≤ r`, there are exactly `2 ^ (r - 1)` `r`-partite `r`-patterns. -/
theorem card_rPartitePatterns {r : ℕ} (hr : 1 ≤ r) : #(rPartitePatterns r) = 2 ^ (r - 1) := by
  rw [← Fintype.card_coe, Fintype.card_congr (rPartitePatternsEquivFun hr),
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- The `3`-partite `3`-pattern `ABABAB` (`{{0, 2, 4}, {1, 3, 5}}`). -/
@[expose] def patternABABAB : OrderedMatching 3 2 :=
  mkTwoPartPattern 3 (by omega) {0, 2, 4} (by decide)

/-- The `3`-partite `3`-pattern `ABBAAB` (`{{0, 3, 4}, {1, 2, 5}}`). -/
@[expose] def patternABBAAB : OrderedMatching 3 2 :=
  mkTwoPartPattern 3 (by omega) {0, 3, 4} (by decide)

/-- The `3`-partite `3`-pattern `ABABBA` (`{{0, 2, 5}, {1, 3, 4}}`). -/
@[expose] def patternABABBA : OrderedMatching 3 2 :=
  mkTwoPartPattern 3 (by omega) {0, 2, 5} (by decide)

/-- The `3`-partite `3`-pattern `ABBABA` (`{{0, 3, 5}, {1, 2, 4}}`). -/
@[expose] def patternABBABA : OrderedMatching 3 2 :=
  mkTwoPartPattern 3 (by omega) {0, 3, 5} (by decide)

/-- Explicit characterization of `\mathcal{Q}^{(3)}`:
`rPartitePatterns 3 = {ABABAB, ABBAAB, ABABBA, ABBABA}`. -/
theorem rPartitePatterns_three :
    rPartitePatterns 3 = {patternABABAB, patternABBAAB, patternABABBA, patternABBABA} := by
  have hmem_mk : ∀ (A : Finset (Fin 6)) (hA : #A = 3),
      (∀ i : Fin 3,
        (⟨2 * i.1, by omega⟩ : Fin 6) ∈ A ∨ (⟨2 * i.1 + 1, by omega⟩ : Fin 6) ∈ A) →
      (∀ i : Fin 3,
        (⟨2 * i.1, by omega⟩ : Fin 6) ∉ A ∨ (⟨2 * i.1 + 1, by omega⟩ : Fin 6) ∉ A) →
      mkTwoPartPattern 3 (by omega) A hA ∈ rPartitePatterns 3 := fun A hA h1 h2 ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i part hp ↦ by
      rw [parts_mkTwoPartPattern] at hp
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · exact h1 i
      · rw [Finset.mem_singleton.mp hp']; simpa [Finset.mem_compl] using h2 i⟩
  have hsub : {patternABABAB, patternABBAAB, patternABABBA, patternABBABA} ⊆
      rPartitePatterns 3 := fun P hP ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hP
    rcases hP with rfl | rfl | rfl | rfl <;> apply hmem_mk <;> decide
  have hcard : #{patternABABAB, patternABBAAB, patternABABBA, patternABBABA} = 4 := by
    have h12 : patternABABAB ≠ patternABBAAB :=
      mkTwoPartPattern_ne (by omega) (by decide) (by decide) (by decide)
    have h13 : patternABABAB ≠ patternABABBA :=
      mkTwoPartPattern_ne (by omega) (by decide) (by decide) (by decide)
    have h14 : patternABABAB ≠ patternABBABA :=
      mkTwoPartPattern_ne (by omega) (by decide) (by decide) (by decide)
    have h23 : patternABBAAB ≠ patternABABBA :=
      mkTwoPartPattern_ne (by omega) (by decide) (by decide) (by decide)
    have h24 : patternABBAAB ≠ patternABBABA :=
      mkTwoPartPattern_ne (by omega) (by decide) (by decide) (by decide)
    have h34 : patternABABBA ≠ patternABBABA :=
      mkTwoPartPattern_ne (by omega) (by decide) (by decide) (by decide)
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton] <;>
      simp [h12, h13, h14, h23, h24, h34]
  exact (Finset.eq_of_subset_of_card_le hsub
    (by rw [card_rPartitePatterns (by omega), hcard]; norm_num)).symm

private def cliqueElem {r k : ℕ} (g : Fin r → Bool) (u : Fin k) (i : Fin r) : Fin (r * k) :=
  ⟨k * i.1 + if g i then u.1 else k - 1 - u.1,
    mul_add_lt_mul i (by have := u.isLt; split_ifs <;> omega)⟩

private def cliqueEdge {r k : ℕ} (g : Fin r → Bool) (u : Fin k) : Finset (Fin (r * k)) :=
  Finset.univ.image (cliqueElem g u)

private def rPartiteClique {r k : ℕ} (hr : 1 ≤ r) (g : Fin r → Bool) : OrderedMatching r k where
  toFinpartition :=
    { parts := Finset.univ.image (cliqueEdge g)
      supIndep := by
        rw [Finset.supIndep_iff_pairwiseDisjoint]; rintro b₁ hb₁ b₂ hb₂ hne
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hb₁) with ⟨u, _, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hb₂) with ⟨v, _, rfl⟩
        dsimp only [Function.onFun, id]; rw [Finset.disjoint_left]; intro x hxu hxv
        rcases Finset.mem_image.mp hxu with ⟨i₁, _, rfl⟩
        rcases Finset.mem_image.mp hxv with ⟨i₂, _, hxv'⟩
        have h1 : (if g i₁ then u.1 else k - 1 - u.1) < k := by
          have := u.isLt; split_ifs <;> omega
        have h2 : (if g i₂ then v.1 else k - 1 - v.1) < k := by
          have := v.isLt; split_ifs <;> omega
        obtain ⟨hi, ht⟩ := mul_add_eq_mul_add_iff k h2 h1 (congrArg Fin.val hxv')
        have hieq : i₁ = i₂ := Fin.ext hi.symm; subst hieq
        apply (fun h ↦ hne (congrArg (cliqueEdge g) h))
        cases hgi : g i₁ <;> simp only [hgi, Bool.false_eq_true, ↓reduceIte] at ht <;>
          exact Fin.ext (by have := u.isLt; have := v.isLt; omega)
      sup_parts := by
        ext x; simp only [Finset.mem_sup, id_eq, Finset.mem_image, Finset.mem_univ,
          true_and, iff_true]
        have hk : 0 < k := by
          by_contra h0; have h0' : k = 0 := by omega
          have hx0 := x.isLt; subst h0'; simp at hx0
        let i : Fin r := ⟨x.1 / k, Nat.div_lt_of_lt_mul ((Nat.mul_comm r k) ▸ x.isLt)⟩
        let u : Fin k := ⟨if g i then x.1 % k else k - 1 - x.1 % k,
          by have := Nat.mod_lt x.1 hk; split_ifs <;> omega⟩
        refine ⟨cliqueEdge g u, ⟨u, rfl⟩, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, Fin.ext ?_⟩⟩
        have hmod := Nat.div_add_mod x.1 k; have := Nat.mod_lt x.1 hk
        cases hgi : g i <;> simp [cliqueElem, u, i, hgi] <;> omega
      bot_notMem := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.bot_eq_empty, not_exists]
        intro u hu; have hx : cliqueElem g u ⟨0, hr⟩ ∈ cliqueEdge g u :=
          Finset.mem_image.mpr ⟨⟨0, hr⟩, Finset.mem_univ _, rfl⟩
        rw [hu] at hx; exact Finset.notMem_empty _ hx }
  card_part b hb := by
    rcases Finset.mem_image.mp hb with ⟨u, _, rfl⟩
    rw [cliqueEdge, Finset.card_image_of_injective _ (fun i₁ i₂ h ↦ ?_), Finset.card_fin]
    have h1 : (if g i₁ then u.1 else k - 1 - u.1) < k := by
      have := u.isLt; split_ifs <;> omega
    have h2 : (if g i₂ then u.1 else k - 1 - u.1) < k := by
      have := u.isLt; split_ifs <;> omega
    exact Fin.ext (mul_add_eq_mul_add_iff k h1 h2 (congrArg Fin.val h)).1

private def rPartitePairMap {r k : ℕ} (g : Fin r → Bool) (a b : Fin k)
    (x : Fin (r * 2)) : Fin (r * k) :=
  let i : Fin r := ⟨x.1 / 2, by omega⟩
  ⟨k * i.1 + if x.1 % 2 = 0 then (if g i then a.1 else k - 1 - b.1)
      else (if g i then b.1 else k - 1 - a.1),
    mul_add_lt_mul i (by have := a.isLt; have := b.isLt; split_ifs <;> omega)⟩

private lemma rPartitePairMap_bit {r k : ℕ} (g : Fin r → Bool) (a b : Fin k) (i : Fin r) :
    rPartitePairMap g a b ⟨2 * i.1, by omega⟩ =
        ⟨k * i.1 + (if g i then a.1 else k - 1 - b.1),
          mul_add_lt_mul i (by have := a.isLt; have := b.isLt; split_ifs <;> omega)⟩ ∧
      rPartitePairMap g a b ⟨2 * i.1 + 1, by omega⟩ =
        ⟨k * i.1 + (if g i then b.1 else k - 1 - a.1),
          mul_add_lt_mul i (by have := a.isLt; have := b.isLt; split_ifs <;> omega)⟩ := by
  have hi := i.isLt; have hd0 : (2 * i.1) / 2 = i.1 := by omega
  have hd1 : (2 * i.1 + 1) / 2 = i.1 := by omega
  refine ⟨Fin.ext ?_, Fin.ext ?_⟩ <;> dsimp only [rPartitePairMap]
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : (2 * i.1) % 2 = 0) h),
      show (⟨(2 * i.1) / 2, by omega⟩ : Fin r) = i from Fin.ext hd0, hd0]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega : (2 * i.1 + 1) % 2 ≠ 0)),
      show (⟨(2 * i.1 + 1) / 2, by omega⟩ : Fin r) = i from Fin.ext hd1, hd1]

private lemma rPartitePairMap_strictMono {r k : ℕ} (g : Fin r → Bool) {a b : Fin k}
    (hab : a < b) : StrictMono (rPartitePairMap g a b) := by
  intro x y hxy; have hxy' := Fin.lt_def.mp hxy
  rcases show x.1 / 2 < y.1 / 2 ∨ (x.1 / 2 = y.1 / 2 ∧ x.1 % 2 = 0 ∧ y.1 % 2 = 1) by omega
    with hdiv | ⟨hdiv, hr1, hr2⟩
  · have := a.isLt; have := b.isLt
    have hox : (if x.1 % 2 = 0 then (if g ⟨x.1 / 2, by omega⟩ then a.1 else k - 1 - b.1)
        else (if g ⟨x.1 / 2, by omega⟩ then b.1 else k - 1 - a.1)) < k := by
      split_ifs <;> omega
    have hx1 : (rPartitePairMap g a b x).1 < k * (x.1 / 2 + 1) := by
      dsimp [rPartitePairMap]; nlinarith
    exact Fin.lt_def.mpr (lt_of_lt_of_le hx1 ((Nat.mul_le_mul_left k hdiv).trans
      (Nat.le_add_right _ _)))
  · apply Fin.lt_def.mpr; dsimp only [rPartitePairMap]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hr1 h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega : y.1 % 2 ≠ 0)),
      show (⟨x.1 / 2, by omega⟩ : Fin r) = ⟨y.1 / 2, by omega⟩ from Fin.ext hdiv, hdiv]
    have := Fin.lt_def.mp hab; have := b.isLt; have := a.isLt
    cases g ⟨y.1 / 2, by omega⟩ <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega

private lemma rPartitePairMap_elems {r k : ℕ} (g : Fin r → Bool) (a b : Fin k) (i : Fin r) :
    rPartitePairMap g a b (partiteElem g i) = cliqueElem g a i ∧
      rPartitePairMap g a b (partiteElem (fun j ↦ !(g j)) i) = cliqueElem g b i := by
  cases hgi : g i <;> refine ⟨?_, ?_⟩
  · simp only [partiteElem, hgi, Bool.false_eq_true, ↓reduceIte]
    rw [(rPartitePairMap_bit g a b i).2]; exact Fin.ext (by simp [cliqueElem, hgi])
  · simp only [partiteElem, hgi, Bool.not_false, ↓reduceIte, add_zero]
    rw [(rPartitePairMap_bit g a b i).1]; exact Fin.ext (by simp [cliqueElem, hgi])
  · simp only [partiteElem, hgi, ↓reduceIte, add_zero]
    rw [(rPartitePairMap_bit g a b i).1]; exact Fin.ext (by simp [cliqueElem, hgi])
  · simp only [partiteElem, hgi, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [(rPartitePairMap_bit g a b i).2]; exact Fin.ext (by simp [cliqueElem, hgi])

/-- Every `r`-partite `r`-pattern (`1 ≤ r`) is collectable. -/
theorem isCollectable_of_mem_rPartitePatterns {r : ℕ} (hr : 1 ≤ r)
    {P : OrderedMatching r 2} (hP : P ∈ rPartitePatterns r) : IsCollectable P := by
  intro k; rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨0, baseMatching r 0, ∅, Finset.card_empty, Finset.empty_subset _, ?_⟩
    intro _ hmem; exact absurd hmem (Finset.notMem_empty _)
  · obtain ⟨hAeq, _⟩ := partitePart_eq_partiteSubset hr (Finset.mem_filter.mp hP).2
    let A := P.toFinpartition.part ⟨0, by omega⟩
    let g : Fin r → Bool := fun i ↦ decide ((⟨2 * i.1, by omega⟩ : Fin (r * 2)) ∈ A)
    let M := rPartiteClique hr g (k := k)
    refine ⟨k, M, M.parts, M.card_parts hr, Subset.rfl, ?_⟩
    intro e₁ he₁ e₂ he₂ hne h12
    have hparts_M : M.parts = Finset.univ.image (cliqueEdge g) := by rw [parts_def]; rfl
    rw [hparts_M, Finset.mem_image] at he₁ he₂
    rcases he₁ with ⟨u, _, rfl⟩; rcases he₂ with ⟨v, _, rfl⟩
    have hpair : ∀ {a b : Fin k}, a < b → ∀ (hneab : cliqueEdge g a ≠ cliqueEdge g b)
        (hsub : {cliqueEdge g a, cliqueEdge g b} ⊆ M.parts),
        M.standardizeSubmatching {cliqueEdge g a, cliqueEdge g b} hsub
          (Finset.card_pair hneab) = P := fun {a b} hab hneab hsub ↦ by
      let f := rPartitePairMap g a b; have hf_mono := rPartitePairMap_strictMono g hab
      have hmapA : (partiteSubset g).map ⟨f, hf_mono.injective⟩ = cliqueEdge g a := by
        rw [partiteSubset, cliqueEdge, Finset.map_eq_image, Finset.image_image]
        exact Finset.image_congr fun i _ ↦ (rPartitePairMap_elems g a b i).1
      have hmapAc : (partiteSubset (fun i ↦ !(g i))).map ⟨f, hf_mono.injective⟩ =
          cliqueEdge g b := by
        rw [partiteSubset, cliqueEdge, Finset.map_eq_image, Finset.image_image]
        exact Finset.image_congr fun i _ ↦ (rPartitePairMap_elems g a b i).2
      have hf_mem : ∀ x : Fin (r * 2),
          f x ∈ ({cliqueEdge g a, cliqueEdge g b} : Finset (Finset (Fin (r * k)))).biUnion id :=
        fun x ↦ if hx : x ∈ partiteSubset g then Finset.mem_biUnion.mpr ⟨cliqueEdge g a, by simp,
          hmapA ▸ Finset.mem_map.mpr ⟨x, hx, rfl⟩⟩ else Finset.mem_biUnion.mpr ⟨cliqueEdge g b,
            by simp, hmapAc ▸ Finset.mem_map.mpr
              ⟨x, compl_partiteSubset g ▸ Finset.mem_compl.mpr hx, rfl⟩⟩
      have hf_eq := Finset.orderEmbOfFin_unique
        (card_biUnion_submatching M {cliqueEdge g a, cliqueEdge g b} hsub
          (Finset.card_pair hneab))
        hf_mem hf_mono
      have hPeq : mkTwoPartPattern r hr (partiteSubset g) (card_partiteSubset g) = P :=
        (by congr 1; exact hAeq.symm : mkTwoPartPattern r hr (partiteSubset g) _ =
          mkTwoPartPattern r hr A (P.card_part _
            (P.toFinpartition.part_mem.mpr (Finset.mem_univ _)))).trans
          ((rPatternEquivZeroMem hr).left_inv P)
      rw [← hPeq, standardizeSubmatching_eq_iff]; intro e' he'
      rw [parts_mkTwoPartPattern] at he'
      have hemb_eq : (M.submatchingOrderEmb {cliqueEdge g a, cliqueEdge g b} hsub
          (Finset.card_pair hneab)).toEmbedding = ⟨f, hf_mono.injective⟩ := by
        ext1 i; exact congrFun hf_eq.symm i
      rw [hemb_eq]; rcases Finset.mem_insert.mp he' with rfl | he'' <;>
        [rw [hmapA]; rw [Finset.mem_singleton.mp he'', compl_partiteSubset, hmapAc]] <;> simp
    rcases lt_or_gt_of_ne (fun h ↦ hne (congrArg (cliqueEdge g) h)) with hab | hba
    · exact hpair hab hne h12
    · exact (by congr 1; exact Finset.pair_comm _ _ : M.standardizeSubmatching
          {cliqueEdge g u, cliqueEdge g v} h12 (Finset.card_pair hne) = M.standardizeSubmatching
          {cliqueEdge g v, cliqueEdge g u} (by rw [Finset.pair_comm]; exact h12)
          (Finset.card_pair hne.symm)).trans (hpair hba hne.symm _)

private lemma strictMono_fin6 {α : Type*} [Preorder α] {x₀ x₁ x₂ x₃ x₄ x₅ : α}
    (h01 : x₀ < x₁) (h12 : x₁ < x₂) (h23 : x₂ < x₃) (h34 : x₃ < x₄) (h45 : x₄ < x₅) :
    StrictMono ![x₀, x₁, x₂, x₃, x₄, x₅] := by
  rw [Fin.strictMono_iff_lt_succ]; intro i
  fin_cases i <;> [exact h01; exact h12; exact h23; exact h34; exact h45]

private lemma strictMono_fin6_nat {n : ℕ} {x₀ x₁ x₂ x₃ x₄ x₅ : Fin n}
    (h : x₀.1 < x₁.1 ∧ x₁.1 < x₂.1 ∧ x₂.1 < x₃.1 ∧ x₃.1 < x₄.1 ∧ x₄.1 < x₅.1) :
    StrictMono ![x₀, x₁, x₂, x₃, x₄, x₅] :=
  strictMono_fin6 (Fin.lt_def.mpr h.1) (Fin.lt_def.mpr h.2.1) (Fin.lt_def.mpr h.2.2.1)
    (Fin.lt_def.mpr h.2.2.2.1) (Fin.lt_def.mpr h.2.2.2.2)

private lemma uncurry_vec3_injective {k : ℕ} (c₀ c₁ c₂ : Fin k → Fin (3 * k))
    (h : ∀ u₁ u₂ : Fin k,
      ((c₀ u₁).1 = (c₀ u₂).1 → u₁.1 = u₂.1) ∧ ((c₁ u₁).1 = (c₁ u₂).1 → u₁.1 = u₂.1) ∧
      ((c₂ u₁).1 = (c₂ u₂).1 → u₁.1 = u₂.1) ∧ (c₀ u₁).1 ≠ (c₁ u₂).1 ∧
      (c₀ u₁).1 ≠ (c₂ u₂).1 ∧ (c₁ u₁).1 ≠ (c₂ u₂).1) :
    Function.Injective (Function.uncurry fun u : Fin k ↦ ![c₀ u, c₁ u, c₂ u]) := by
  rintro ⟨u₁, j₁⟩ ⟨u₂, j₂⟩ heq
  have hval : (![c₀ u₁, c₁ u₁, c₂ u₁] j₁).1 = (![c₀ u₂, c₁ u₂, c₂ u₂] j₂).1 :=
    congrArg Fin.val heq
  have h12 := h u₁ u₂; have h21 := h u₂ u₁
  fin_cases j₁ <;> fin_cases j₂
  · exact Prod.ext (Fin.ext (h12.1 hval)) rfl
  · exact absurd hval h12.2.2.2.1
  · exact absurd hval h12.2.2.2.2.1
  · exact absurd hval.symm h21.2.2.2.1
  · exact Prod.ext (Fin.ext (h12.2.1 hval)) rfl
  · exact absurd hval h12.2.2.2.2.2
  · exact absurd hval.symm h21.2.2.2.2.1
  · exact absurd hval.symm h21.2.2.2.2.2
  · exact Prod.ext (Fin.ext (h12.2.2.1 hval)) rfl

private def threeEdge {k : ℕ} (v : Fin k → Fin 3 → Fin (3 * k)) (u : Fin k) :
    Finset (Fin (3 * k)) :=
  {v u 0, v u 1, v u 2}

private lemma mem_threeEdge_iff {k : ℕ} {v : Fin k → Fin 3 → Fin (3 * k)} {u : Fin k}
    {x : Fin (3 * k)} : x ∈ threeEdge v u ↔ ∃ j : Fin 3, v u j = x := by
  simp only [threeEdge, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨?_, fun ⟨j, hj⟩ ↦ ?_⟩
  · rintro (rfl | rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩]
  · subst hj; fin_cases j <;>
      [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]

private lemma card_threeEdge {k : ℕ} {v : Fin k → Fin 3 → Fin (3 * k)}
    (hinj : Function.Injective (Function.uncurry v)) (u : Fin k) :
    #(threeEdge v u) = 3 := by
  have hne : ∀ {i j : Fin 3}, i ≠ j → v u i ≠ v u j := fun hij h ↦
    hij (Prod.ext_iff.mp (@hinj (u, _) (u, _) h)).2
  have h01 : v u 0 ≠ v u 1 := hne (by decide)
  have h02 : v u 0 ≠ v u 2 := hne (by decide)
  have h12 : v u 1 ≠ v u 2 := hne (by decide)
  rw [threeEdge, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton] <;> simp [h01, h02, h12]

private def threeBlockClique {k : ℕ} (v : Fin k → Fin 3 → Fin (3 * k))
    (hinj : Function.Injective (Function.uncurry v)) : OrderedMatching 3 k where
  toFinpartition :=
    { parts := Finset.univ.image (threeEdge v)
      supIndep := by
        rw [Finset.supIndep_iff_pairwiseDisjoint]; rintro b₁ hb₁ b₂ hb₂ hne
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hb₁) with ⟨u₁, _, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hb₂) with ⟨u₂, _, rfl⟩
        dsimp only [Function.onFun, id]; rw [Finset.disjoint_left]; intro x hx₁ hx₂
        obtain ⟨j₁, rfl⟩ := mem_threeEdge_iff.mp hx₁
        obtain ⟨j₂, hj⟩ := mem_threeEdge_iff.mp hx₂
        exact hne (congrArg (threeEdge v)
          (Prod.ext_iff.mp (@hinj (u₂, j₂) (u₁, j₁) hj)).1.symm)
      sup_parts := by
        have hsurj : Function.Surjective (Function.uncurry v) :=
          ((Fintype.bijective_iff_injective_and_card _).mpr
            ⟨hinj, by simp [Fintype.card_prod, mul_comm]⟩).2
        ext x; simp only [Finset.mem_sup, id_eq, Finset.mem_image, Finset.mem_univ,
          true_and, iff_true]
        obtain ⟨⟨u, j⟩, rfl⟩ := hsurj x
        exact ⟨threeEdge v u, ⟨u, rfl⟩, mem_threeEdge_iff.mpr ⟨j, rfl⟩⟩
      bot_notMem := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.bot_eq_empty, not_exists]
        intro u hu
        have hc := card_threeEdge hinj u
        rw [hu, Finset.card_empty] at hc; omega }
  card_part b hb := by
    rcases Finset.mem_image.mp hb with ⟨u, _, rfl⟩
    exact card_threeEdge hinj u

private lemma isCollectable_mkTwoPartPattern_three {A B : Finset (Fin 6)} (hA : #A = 3)
    (hAc : Aᶜ = B) (c₀ c₁ c₂ : ∀ {k : ℕ}, Fin k → Fin (3 * k))
    (hc : ∀ {k : ℕ} (u₁ u₂ : Fin k),
      ((c₀ u₁).1 = (c₀ u₂).1 → u₁.1 = u₂.1) ∧ ((c₁ u₁).1 = (c₁ u₂).1 → u₁.1 = u₂.1) ∧
      ((c₂ u₁).1 = (c₂ u₂).1 → u₁.1 = u₂.1) ∧ (c₀ u₁).1 ≠ (c₁ u₂).1 ∧
      (c₀ u₁).1 ≠ (c₂ u₂).1 ∧ (c₁ u₁).1 ≠ (c₂ u₂).1)
    (f : ∀ {k : ℕ}, Fin k → Fin k → Fin 6 → Fin (3 * k))
    (hf_mono : ∀ {k : ℕ} {a b : Fin k}, a < b → StrictMono (f a b))
    (hf_A : ∀ {k : ℕ} (a b : Fin k), A.image (f a b) = {c₀ a, c₁ a, c₂ a})
    (hf_B : ∀ {k : ℕ} (a b : Fin k), B.image (f a b) = {c₀ b, c₁ b, c₂ b}) :
    IsCollectable (mkTwoPartPattern 3 (by omega) A hA) := by
  intro k
  let v : Fin k → Fin 3 → Fin (3 * k) := fun u ↦ ![c₀ u, c₁ u, c₂ u]
  let M := threeBlockClique v (uncurry_vec3_injective c₀ c₁ c₂ hc)
  refine ⟨k, M, M.parts, M.card_parts (by omega), Subset.rfl, ?_⟩
  intro e₁ he₁ e₂ he₂ hne h12
  have hparts : M.parts = Finset.univ.image (threeEdge v) := by rw [parts_def]; rfl
  rw [hparts, Finset.mem_image] at he₁ he₂
  rcases he₁ with ⟨u, _, rfl⟩; rcases he₂ with ⟨w, _, rfl⟩
  have hpair : ∀ {a b : Fin k}, a < b → ∀ (hneab : threeEdge v a ≠ threeEdge v b)
      (hsub : {threeEdge v a, threeEdge v b} ⊆ M.parts),
      M.standardizeSubmatching {threeEdge v a, threeEdge v b} hsub
        (Finset.card_pair hneab) = mkTwoPartPattern 3 (by omega) A hA :=
    fun {a b} hab hneab hsub ↦ by
      have hfm := hf_mono hab
      have hmapA : A.map ⟨f a b, hfm.injective⟩ = threeEdge v a := by
        rw [Finset.map_eq_image]; exact hf_A a b
      have hmapB : B.map ⟨f a b, hfm.injective⟩ = threeEdge v b := by
        rw [Finset.map_eq_image]; exact hf_B a b
      have hf_mem : ∀ x : Fin 6,
          f a b x ∈ ({threeEdge v a, threeEdge v b} :
            Finset (Finset (Fin (3 * k)))).biUnion id :=
        fun x ↦ if hx : x ∈ A then
          Finset.mem_biUnion.mpr ⟨threeEdge v a, by simp, by
            change f a b x ∈ threeEdge v a
            rw [show threeEdge v a = {c₀ a, c₁ a, c₂ a} from rfl, ← hf_A a b]
            exact Finset.mem_image_of_mem _ hx⟩
        else
          Finset.mem_biUnion.mpr ⟨threeEdge v b, by simp, by
            change f a b x ∈ threeEdge v b
            rw [show threeEdge v b = {c₀ b, c₁ b, c₂ b} from rfl, ← hf_B a b]
            exact Finset.mem_image_of_mem _ (hAc ▸ Finset.mem_compl.mpr hx)⟩
      have hf_eq := Finset.orderEmbOfFin_unique
        (card_biUnion_submatching M {threeEdge v a, threeEdge v b} hsub
          (Finset.card_pair hneab))
        hf_mem hfm
      rw [standardizeSubmatching_eq_iff]; intro e' he'
      rw [parts_mkTwoPartPattern] at he'
      have hemb_eq : (M.submatchingOrderEmb {threeEdge v a, threeEdge v b} hsub
          (Finset.card_pair hneab)).toEmbedding = ⟨f a b, hfm.injective⟩ := by
        ext1 i; exact congrFun hf_eq.symm i
      rw [hemb_eq]; rcases Finset.mem_insert.mp he' with rfl | he''
      · rw [hmapA]; simp
      · rw [Finset.mem_singleton.mp he'', hAc, hmapB]; simp
  rcases lt_or_gt_of_ne (fun h ↦ hne (congrArg (threeEdge v) h)) with hab | hba
  · exact hpair hab hne h12
  · exact (by congr 1; exact Finset.pair_comm _ _ : M.standardizeSubmatching
        {threeEdge v u, threeEdge v w} h12 (Finset.card_pair hne) = M.standardizeSubmatching
        {threeEdge v w, threeEdge v u} (by rw [Finset.pair_comm]; exact h12)
        (Finset.card_pair hne.symm)).trans (hpair hba hne.symm _)

private lemma isCollectable_patternAAABBB :
    IsCollectable (mkTwoPartPattern 3 (by omega) {0, 1, 2} (by decide)) :=
  let c₀ : ∀ {k : ℕ}, Fin k → Fin (3 * k) := fun u ↦ ⟨3 * u.1, by have := u.isLt; omega⟩
  let c₁ : ∀ {k : ℕ}, Fin k → Fin (3 * k) := fun u ↦ ⟨3 * u.1 + 1, by have := u.isLt; omega⟩
  let c₂ : ∀ {k : ℕ}, Fin k → Fin (3 * k) := fun u ↦ ⟨3 * u.1 + 2, by have := u.isLt; omega⟩
  isCollectable_mkTwoPartPattern_three (B := {3, 4, 5}) (by decide) (by decide) c₀ c₁ c₂
    (fun u₁ u₂ ↦ by have := u₁.isLt; have := u₂.isLt; dsimp [c₀, c₁, c₂]; omega)
    (fun a b ↦ ![c₀ a, c₁ a, c₂ a, c₀ b, c₁ b, c₂ b])
    (fun {k a b} hab ↦ strictMono_fin6_nat (by
      have := a.isLt; have := b.isLt; have := Fin.lt_def.mp hab; dsimp [c₀, c₁, c₂]; omega))
    (fun _ _ ↦ by simp only [Finset.image_insert, Finset.image_singleton]; rfl)
    (fun _ _ ↦ by simp only [Finset.image_insert, Finset.image_singleton]; rfl)

private lemma isCollectable_patternAABBAB :
    IsCollectable (mkTwoPartPattern 3 (by omega) {0, 1, 4} (by decide)) :=
  let c₀ : ∀ {k : ℕ}, Fin k → Fin (3 * k) := fun u ↦ ⟨2 * u.1, by have := u.isLt; omega⟩
  let c₁ : ∀ {k : ℕ}, Fin k → Fin (3 * k) := fun u ↦ ⟨2 * u.1 + 1, by have := u.isLt; omega⟩
  let c₂ : ∀ {k : ℕ}, Fin k → Fin (3 * k) := fun {k} u ↦ ⟨2 * k + u.1, by have := u.isLt; omega⟩
  isCollectable_mkTwoPartPattern_three (B := {2, 3, 5}) (by decide) (by decide) c₀ c₁ c₂
    (fun u₁ u₂ ↦ by have := u₁.isLt; have := u₂.isLt; dsimp [c₀, c₁, c₂]; omega)
    (fun a b ↦ ![c₀ a, c₁ a, c₀ b, c₁ b, c₂ a, c₂ b])
    (fun {k a b} hab ↦ strictMono_fin6_nat (by
      have := a.isLt; have := b.isLt; have := Fin.lt_def.mp hab; dsimp [c₀, c₁, c₂]; omega))
    (fun _ _ ↦ by simp only [Finset.image_insert, Finset.image_singleton]; rfl)
    (fun _ _ ↦ by simp only [Finset.image_insert, Finset.image_singleton]; rfl)

private lemma isCollectable_patternAABBBA :
    IsCollectable (mkTwoPartPattern 3 (by omega) {0, 1, 5} (by decide)) :=
  let c₀ : ∀ {k : ℕ}, Fin k → Fin (3 * k) := fun u ↦ ⟨2 * u.1, by have := u.isLt; omega⟩
  let c₁ : ∀ {k : ℕ}, Fin k → Fin (3 * k) := fun u ↦ ⟨2 * u.1 + 1, by have := u.isLt; omega⟩
  let c₂ : ∀ {k : ℕ}, Fin k → Fin (3 * k) := fun {k} u ↦
    ⟨3 * k - 1 - u.1, by have := u.isLt; omega⟩
  isCollectable_mkTwoPartPattern_three (B := {2, 3, 4}) (by decide) (by decide) c₀ c₁ c₂
    (fun u₁ u₂ ↦ by have := u₁.isLt; have := u₂.isLt; dsimp [c₀, c₁, c₂]; omega)
    (fun a b ↦ ![c₀ a, c₁ a, c₀ b, c₁ b, c₂ b, c₂ a])
    (fun {k a b} hab ↦ strictMono_fin6_nat (by
      have := a.isLt; have := b.isLt; have := Fin.lt_def.mp hab; dsimp [c₀, c₁, c₂]; omega))
    (fun _ _ ↦ by simp only [Finset.image_insert, Finset.image_singleton]; rfl)
    (fun _ _ ↦ by simp only [Finset.image_insert, Finset.image_singleton]; rfl)

private lemma isCollectable_patternABAABB :
    IsCollectable (mkTwoPartPattern 3 (by omega) {0, 2, 3} (by decide)) :=
  let c₀ : ∀ {k : ℕ}, Fin k → Fin (3 * k) := fun u ↦ ⟨u.1, by have := u.isLt; omega⟩
  let c₁ : ∀ {k : ℕ}, Fin k → Fin (3 * k) := fun {k} u ↦ ⟨k + 2 * u.1, by have := u.isLt; omega⟩
  let c₂ : ∀ {k : ℕ}, Fin k → Fin (3 * k) := fun {k} u ↦
    ⟨k + 2 * u.1 + 1, by have := u.isLt; omega⟩
  isCollectable_mkTwoPartPattern_three (B := {1, 4, 5}) (by decide) (by decide) c₀ c₁ c₂
    (fun u₁ u₂ ↦ by have := u₁.isLt; have := u₂.isLt; dsimp [c₀, c₁, c₂]; omega)
    (fun a b ↦ ![c₀ a, c₀ b, c₁ a, c₂ a, c₁ b, c₂ b])
    (fun {k a b} hab ↦ strictMono_fin6_nat (by
      have := a.isLt; have := b.isLt; have := Fin.lt_def.mp hab; dsimp [c₀, c₁, c₂]; omega))
    (fun _ _ ↦ by simp only [Finset.image_insert, Finset.image_singleton]; rfl)
    (fun _ _ ↦ by simp only [Finset.image_insert, Finset.image_singleton]; rfl)

private lemma isCollectable_patternABBBAA :
    IsCollectable (mkTwoPartPattern 3 (by omega) {0, 4, 5} (by decide)) :=
  let c₀ : ∀ {k : ℕ}, Fin k → Fin (3 * k) := fun u ↦ ⟨u.1, by have := u.isLt; omega⟩
  let c₁ : ∀ {k : ℕ}, Fin k → Fin (3 * k) := fun {k} u ↦
    ⟨3 * k - 2 - 2 * u.1, by have := u.isLt; omega⟩
  let c₂ : ∀ {k : ℕ}, Fin k → Fin (3 * k) := fun {k} u ↦
    ⟨3 * k - 1 - 2 * u.1, by have := u.isLt; omega⟩
  isCollectable_mkTwoPartPattern_three (B := {1, 2, 3}) (by decide) (by decide) c₀ c₁ c₂
    (fun u₁ u₂ ↦ by have := u₁.isLt; have := u₂.isLt; dsimp [c₀, c₁, c₂]; omega)
    (fun a b ↦ ![c₀ a, c₀ b, c₁ b, c₂ b, c₁ a, c₂ a])
    (fun {k a b} hab ↦ strictMono_fin6_nat (by
      have := a.isLt; have := b.isLt; have := Fin.lt_def.mp hab; dsimp [c₀, c₁, c₂]; omega))
    (fun _ _ ↦ by simp only [Finset.image_insert, Finset.image_singleton]; rfl)
    (fun _ _ ↦ by simp only [Finset.image_insert, Finset.image_singleton]; rfl)

private lemma pair_insert_zero_cases :
    ∀ x y : Fin 6, x ≠ 0 → y ≠ 0 → x ≠ y →
      ({0, x, y} : Finset (Fin 6)) = {0, 1, 2} ∨ ({0, x, y} : Finset (Fin 6)) = {0, 1, 3} ∨
      ({0, x, y} : Finset (Fin 6)) = {0, 1, 4} ∨ ({0, x, y} : Finset (Fin 6)) = {0, 1, 5} ∨
      ({0, x, y} : Finset (Fin 6)) = {0, 2, 3} ∨ ({0, x, y} : Finset (Fin 6)) = {0, 2, 4} ∨
      ({0, x, y} : Finset (Fin 6)) = {0, 2, 5} ∨ ({0, x, y} : Finset (Fin 6)) = {0, 3, 4} ∨
      ({0, x, y} : Finset (Fin 6)) = {0, 3, 5} ∨ ({0, x, y} : Finset (Fin 6)) = {0, 4, 5} := by
  decide

private lemma eq_of_card_three_zero_mem {A : Finset (Fin 6)} (hA : #A = 3)
    (h0 : (0 : Fin 6) ∈ A) :
    A = {0, 1, 2} ∨ A = {0, 1, 3} ∨ A = {0, 1, 4} ∨ A = {0, 1, 5} ∨ A = {0, 2, 3} ∨
    A = {0, 2, 4} ∨ A = {0, 2, 5} ∨ A = {0, 3, 4} ∨ A = {0, 3, 5} ∨ A = {0, 4, 5} := by
  obtain ⟨x, y, hxy, heq⟩ := Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem h0, hA])
  have hx0 : x ≠ 0 := (Finset.mem_erase.mp (heq ▸ Finset.mem_insert_self x {y})).1
  have hy0 : y ≠ 0 :=
    (Finset.mem_erase.mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))).1
  rw [← Finset.insert_erase h0, heq]
  exact pair_insert_zero_cases x y hx0 hy0 hxy

private lemma isCollectable_of_ne_patternAABABB {P : OrderedMatching 3 2}
    (hne : P ≠ patternAABABB) : IsCollectable P := by
  let e := rPatternEquivZeroMem (r := 3) (by omega)
  have hmk : ∀ {B : Finset (Fin 6)} (hB : #B = 3), (0 : Fin 6) ∈ B → (e P).1 = B →
      P = mkTwoPartPattern 3 (by omega) B hB := fun hB h0B hAB ↦
    e.injective (Subtype.ext
      (hAB.trans (rPatternEquivZeroMem_mkTwoPartPattern (r := 3) (by omega) hB h0B).symm))
  have hpart : ∀ {Q : OrderedMatching 3 2},
      Q ∈ ({patternABABAB, patternABBAAB, patternABABBA, patternABBABA} :
        Finset (OrderedMatching 3 2)) → IsCollectable Q :=
    fun hQ ↦ isCollectable_of_mem_rPartitePatterns (by omega) (rPartitePatterns_three.symm ▸ hQ)
  rcases eq_of_card_three_zero_mem (e P).2.1 (e P).2.2 with
    hA | hA | hA | hA | hA | hA | hA | hA | hA | hA
  · exact hmk (by decide) (by decide) hA ▸ isCollectable_patternAAABBB
  · exact absurd (hmk (by decide) (by decide) hA) hne
  · exact hmk (by decide) (by decide) hA ▸ isCollectable_patternAABBAB
  · exact hmk (by decide) (by decide) hA ▸ isCollectable_patternAABBBA
  · exact hmk (by decide) (by decide) hA ▸ isCollectable_patternABAABB
  · exact hmk (by decide) (by decide) hA ▸ hpart (Finset.mem_insert_self _ _)
  · exact hmk (by decide) (by decide) hA ▸ hpart (by simp [patternABABBA])
  · exact hmk (by decide) (by decide) hA ▸ hpart (by simp [patternABBAAB])
  · exact hmk (by decide) (by decide) hA ▸ hpart (by simp [patternABBABA])
  · exact hmk (by decide) (by decide) hA ▸ isCollectable_patternABBBAA

/-- Among all `3`-patterns (`OrderedMatching 3 2`), `patternAABABB` (`AABABB`) is the unique
non-collectable pattern. -/
theorem not_isCollectable_three_iff (P : OrderedMatching 3 2) :
    ¬ IsCollectable P ↔ P = patternAABABB :=
  ⟨fun hnot ↦ by by_contra hne; exact hnot (isCollectable_of_ne_patternAABABB hne),
   fun h ↦ h ▸ not_isCollectable_patternAABABB⟩

/-- A `3`-pattern (`OrderedMatching 3 2`) is collectable if and only if it is distinct from
`patternAABABB` (`AABABB`). -/
theorem isCollectable_three_iff (P : OrderedMatching 3 2) :
    IsCollectable P ↔ P ≠ patternAABABB :=
  ⟨fun h heq ↦ not_isCollectable_patternAABABB (heq ▸ h), isCollectable_of_ne_patternAABABB⟩

end CollectableAndRPartite

end OrderedMatching

end Papers.arxiv_2402_02223
