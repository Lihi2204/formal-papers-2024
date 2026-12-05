module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruonan Li, Ruhui Lu, Xueli Su, Shenggui
   Zhang, "The absence of monochromatic triangle implies various properly colored spanning
   trees", arXiv:2403.09082 (v3), https://arxiv.org/abs/2403.09082, DOI:
   https://doi.org/10.1016/j.disc.2026.115131. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09082.SpiderCases
public import Papers.arxiv_2403_09082.DirectedSpider

/-!
# Proof of Theorem 2, Section 5 Example, and Non-Vacuity Witnesses

Formalization of Section 4 (Part 2b: Case 2 and Theorem 2) and Section 5 (transitive tournament
coloring example) of Ruonan Li, Ruhui Lu, Xueli Su, and Shenggui Zhang, *"The absence of
monochromatic triangle implies various properly colored spanning trees"* (`arXiv:2403.09082v3`,
*Discrete Mathematics*, DOI `10.1016/j.disc.2026.115131`), together with joint-hypothesis
non-vacuity witnesses for the main theorems and structures.

## Main declarations

- `thm_k_spider_case2`: Case 2 of Theorem 2 (at most `g(S_k, C_3)` vertex-disjoint nice bowties,
  splitting into Subcases 2a, 2b, and 2c via `claim_color_once`, `claim_degenerate`,
  `thm_d_spider`, `directedTreeStar_to_niceOctopus`, and `claim_octopus`).
- `thm_k_spider`: for `k ≥ 3` and
  `n ≥ 6k · g(S_k, C_3) + 2k³ + 2k² + 8k`, every mono-$C_3$-free edge-colored `K_n` contains a
  properly colored spanning `k`-spider with any given non-increasing positive leg lengths summing
  to `n - 1`.
- `transitiveTournamentColoring`, `transitiveTournamentColoring_get`,
  `transitiveTournamentColoring_isMonoTriangleFree`, and
  `transitiveTournamentColoring_hasProperlyColoredCopy_tree` (Section 5 example): coloring each
  edge `{i, j}` of `K_n` by `min i j` is mono-$C_3$-free and contains a properly colored copy of
  every `n`-vertex tree.
- Joint-hypothesis non-vacuity witnesses: `witness_niceShortBowtie`, `witness_niceLongBowtie`,
  `witness_isNiceOctopus`, `witness_thm_subdivision_of_tree`, `witness_thm_d_spider`, and
  `witness_thm_k_spider`.

## Source correspondence

- `main-submit.tex` (`arXiv:2403.09082v3`): lines 100–103, lines 423–457 (Proof of Theorem 2,
  Case 2), and line 461 (Section 5
  transitive tournament coloring example).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_09082

open SimpleGraph Finset

section CaseTwoHelpers

variable {V W K : Type*}

private theorem top_get_congr' {C : TopEdgeLabeling V K} {a a' b b' : V}
    (ha : a = a') (hb : b = b') (h1 : a ≠ b) (h2 : a' ≠ b') :
    C.get a b h1 = C.get a' b' h2 := by
  subst ha; subst hb; rfl

private theorem top_get_symm' (C : TopEdgeLabeling V K) {u v : V} (h : u ≠ v) :
    C.get u v h = C.get v u h.symm :=
  EdgeLabeling.get_comm v u h

private theorem centerEdge_map_embedding {C : TopEdgeLabeling V K} (f : W ↪ V) {u v w : W}
    (h : IsCenterEdge (C.pullback f) u v w) : IsCenterEdge C (f u) (f v) (f w) := by
  rcases isCenterEdge_iff.mp h with ⟨huv, huw, hvw, h1, h2⟩
  exact isCenterEdge_iff.mpr ⟨f.injective.ne huv, f.injective.ne huw, f.injective.ne hvw, h1, h2⟩

private theorem isNiceBowtieAt_map_embedding {C : TopEdgeLabeling V K} (f : W ↪ V)
    {S : Finset W} {c : W} (h : IsNiceBowtieAt (C.pullback f) S c) :
    IsNiceBowtieAt C (S.map f) (f c) := by
  rcases isNiceBowtieAt_iff.mp h with ⟨hcS, hcase⟩
  refine isNiceBowtieAt_iff.mpr ⟨Finset.mem_map.mpr ⟨c, hcS, rfl⟩, ?_⟩
  rcases hcase with ⟨u₁, u₂, u₃, u₄, hmem, hshort⟩ | ⟨v₁, v₂, v₄, v₅, v₆, hmem, hlong⟩
  · left
    rcases niceShortBowtie_iff.mp hshort with
      ⟨hnd, hce1, hce2, h01, h02, h03, h04, c13, c14, c23, c24⟩
    refine ⟨f u₁, f u₂, f u₃, f u₄, fun z ↦ ?_, niceShortBowtie_iff.mpr
      ⟨by simpa using hnd.map f.injective, centerEdge_map_embedding f hce1,
       centerEdge_map_embedding f hce2, f.injective.ne h01, f.injective.ne h02,
       f.injective.ne h03, f.injective.ne h04, c13, c14, c23, c24⟩⟩
    constructor
    · intro hz
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz
      rcases (hmem w).mp hw with rfl | rfl | rfl | rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl | rfl | rfl) <;>
        exact Finset.mem_map.mpr ⟨_, (hmem _).mpr (by simp), rfl⟩
  · right
    rcases niceLongBowtie_iff.mp hlong with ⟨hnd, hsh4, hsh3⟩
    refine ⟨f v₁, f v₂, f v₄, f v₅, f v₆, fun z ↦ ?_, niceLongBowtie_iff.mpr
      ⟨by simpa using hnd.map f.injective, by simpa using hsh4.map_embedding f,
       by simpa using hsh3.map_embedding f⟩⟩
    constructor
    · intro hz
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz
      rcases (hmem w).mp hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;>
        exact Finset.mem_map.mpr ⟨_, (hmem _).mpr (by simp), rfl⟩

private lemma monoColorDegree_eq_filter_card [Fintype V] (C : TopEdgeLabeling V K)
    (v : V) (c : K) [DecidablePred (fun u : V ↦ ∃ h : v ≠ u, C.get v u h = c)] :
    monoColorDegree C v c =
      (Finset.univ.filter fun u : V ↦ ∃ h : v ≠ u, C.get v u h = c).card := by
  rw [monoColorDegree_def, ← Set.ncard_coe_finset]
  congr 1; ext u; simp

private lemma ne_color_of_maxMonoDegree_le_one [Finite V] {C : TopEdgeLabeling V K} {v : V}
    (hv : maxMonoDegree C v ≤ 1) {w₁ w₂ : V} (h1 : v ≠ w₁) (h2 : v ≠ w₂) (h12 : w₁ ≠ w₂) :
    C.get v w₁ h1 ≠ C.get v w₂ h2 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  intro heq
  let c := C.get v w₁ h1
  let S : Finset V := Finset.univ.filter fun u : V ↦ ∃ h : v ≠ u, C.get v u h = c
  have hsub : ({w₁, w₂} : Finset V) ⊆ S := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, rfl⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, heq.symm⟩
  have h2le : 2 ≤ monoColorDegree C v c := by
    rw [monoColorDegree_eq_filter_card C v c]
    exact (Finset.card_pair h12) ▸ Finset.card_le_card hsub
  have hle := monoColorDegree_le_maxMonoDegree C v c
  omega

private lemma centerEdge_of_eq_colors {C : TopEdgeLabeling V K} (hC : IsMonoTriangleFree C)
    {u x y : V} (hux : u ≠ x) (huy : u ≠ y) (hxy : x ≠ y)
    (heq : C.get u x hux = C.get u y huy) : IsCenterEdge C x y u := by
  have hne : C.get x y hxy ≠ C.get u x hux := fun h ↦
    hC.ne_third hux hxy huy.symm (h.symm) (heq.trans (top_get_symm' C huy))
  refine isCenterEdge_iff.mpr ⟨hxy, hux.symm, huy.symm, ?_, ?_⟩
  · intro h; exact hne (h.trans (top_get_symm' C hux.symm))
  · intro h; exact hne ((h.trans (top_get_symm' C huy.symm)).trans heq.symm)

private lemma exists_disjoint_finsets_of_sum_le {m : ℕ} (R : Finset V) (r : Fin m → ℕ)
    (hsum : ∑ i : Fin m, r i ≤ R.card) :
    ∃ X : Fin m → Finset V, (∀ i, X i ⊆ R) ∧ (∀ i, (X i).card = r i) ∧
      ∀ i j, i ≠ j → Disjoint (X i) (X j) := by
  classical
  let off : Fin m → ℕ := fun i ↦ ∑ j ∈ Finset.univ.filter (· < i), r j
  have hoff_add : ∀ i, off i + r i ≤ ∑ j : Fin m, r j := fun i ↦ by
    have hmem : i ∉ Finset.univ.filter (· < i) := by simp
    have h1 := Finset.sum_le_sum_of_subset (f := r)
      (Finset.subset_univ (insert i (Finset.univ.filter (· < i))))
    rw [Finset.sum_insert hmem] at h1; dsimp only [off]; omega
  have hoff_lt : ∀ {i j : Fin m}, i < j → off i + r i ≤ off j := fun {i j} hij ↦ by
    have hmem : i ∉ Finset.univ.filter (· < i) := by simp
    have hsub : insert i (Finset.univ.filter (· < i)) ⊆ Finset.univ.filter (· < j) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hx.elim (fun h ↦ h ▸ hij) fun h ↦ lt_trans h hij
    have h1 := Finset.sum_le_sum_of_subset (f := r) hsub
    rw [Finset.sum_insert hmem] at h1; dsimp only [off]; omega
  let L := R.toList
  have hLlen : ∑ j : Fin m, r j ≤ L.length := by rw [Finset.length_toList]; exact hsum
  have hLnd : L.Nodup := Finset.nodup_toList R
  let sl : Fin m → List V := fun i ↦ (L.drop (off i)).take (r i)
  have hsl_len : ∀ i, (sl i).length = r i := fun i ↦ by
    have := hoff_add i; simp only [sl, List.length_take, List.length_drop]; omega
  refine ⟨fun i ↦ (sl i).toFinset, fun i z hz ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · exact Finset.mem_toList.mp
      (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_toFinset.mp hz)))
  · rw [List.toFinset_card_of_nodup ((hLnd.sublist (List.drop_sublist _ L)).sublist
      (List.take_sublist _ _)), hsl_len i]
  · rw [Finset.disjoint_left]
    intro z hzi hzj
    obtain ⟨t₁, ht₁, hz₁⟩ := List.getElem_of_mem (List.mem_toFinset.mp hzi)
    obtain ⟨t₂, ht₂, hz₂⟩ := List.getElem_of_mem (List.mem_toFinset.mp hzj)
    have hl₁ := hsl_len i; have hl₂ := hsl_len j
    have hg₁ : (sl i)[t₁]'ht₁ = L[off i + t₁]'(by have := hoff_add i; omega) := by
      simp only [sl, List.getElem_take, List.getElem_drop]
    have hg₂ : (sl j)[t₂]'ht₂ = L[off j + t₂]'(by have := hoff_add j; omega) := by
      simp only [sl, List.getElem_take, List.getElem_drop]
    rw [hg₁] at hz₁; rw [hg₂] at hz₂
    have hlt₁ : off i + t₁ < L.length := by have := hoff_add i; omega
    have hlt₂ : off j + t₂ < L.length := by have := hoff_add j; omega
    have heq : (⟨off i + t₁, hlt₁⟩ : Fin L.length) = ⟨off j + t₂, hlt₂⟩ :=
      (List.nodup_iff_injective_getElem.mp hLnd) (hz₁.trans hz₂.symm)
    have heq' : off i + t₁ = off j + t₂ := congrArg Fin.val heq
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have := hoff_lt hlt; omega
    · have := hoff_lt hgt; omega

private lemma octopus_of_finset_partition {k : ℕ} {C : TopEdgeLabeling V K}
    (hC : IsMonoTriangleFree C) {u x y : V} (hce : IsCenterEdge C x y u)
    {ℓ' : Fin (k - 1) → ℕ} {R : Finset V} (huR : u ∉ R) (hxR : x ∉ R) (hyR : y ∉ R)
    (hR_card : ∑ i : Fin (k - 1), ℓ' i ≤ R.card)
    (hcol_R : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → ∀ (h₁ : u ≠ a) (h₂ : u ≠ b),
      C.get u a h₁ ≠ C.get u b h₂)
    (hcol_xy : ∀ a ∈ R, ∀ (ha : u ≠ a) (hx : u ≠ x) (hy : u ≠ y),
      C.get u a ha ≠ C.get u x hx ∧ C.get u a ha ≠ C.get u y hy) :
    ∃ legs : Fin (k - 1) → List V, IsNiceOctopus C u x y legs ℓ' := by
  classical
  obtain ⟨X, hXsub, hXcard, hXdisj⟩ := exists_disjoint_finsets_of_sum_le R ℓ' hR_card
  have hleg_ex : ∀ i : Fin (k - 1), ∃ P : List V, IsPCPathList C P ∧ P.head? = some u ∧
      P.length = ℓ' i + 1 ∧ ∀ z, z ∈ P ↔ z = u ∨ z ∈ X i := by
    intro i
    obtain ⟨P, hP, hhead, hlen, hmem⟩ :=
      lem_star_on_finset hC (S := insert u (X i)) (Finset.mem_insert_self u (X i))
    have huXi : u ∉ X i := fun h ↦ huR (hXsub i h)
    refine ⟨P, hP, hhead, by rw [hlen, Finset.card_insert_of_notMem huXi, hXcard i],
      fun z ↦ (hmem z).trans Finset.mem_insert⟩
  choose legs hpc hhead hlen hmem using hleg_ex
  have hcons : ∀ i, legs i = u :: (legs i).tail := fun i ↦ by
    cases h : legs i with
    | nil => have hh := hhead i; rw [h] at hh; simp at hh
    | cons a as =>
      have ha : a = u := Option.some.inj (by simpa [h] using hhead i)
      subst ha; rfl
  have hdce := hce.distinct
  refine ⟨legs, isNiceOctopus_def .. ▸ ⟨hce, hlen, hhead, ?_, ?_, ?_, ?_⟩⟩
  · intro i
    refine niceShovel_iff.mpr ⟨by rw [← hcons i]; exact hpc i,
      fun h ↦ ((hmem i x).mp (hcons i ▸ h)).elim hdce.2.1 (fun hx ↦ hxR (hXsub i hx)),
      fun h ↦ ((hmem i y).mp (hcons i ▸ h)).elim hdce.2.2 (fun hy ↦ hyR (hXsub i hy)),
      hce, fun w₂ rest' hrest hw₂ hux huy ↦ ?_⟩
    have hw₂_mem : w₂ ∈ legs i := by rw [hcons i, hrest]; simp
    have hw₂R : w₂ ∈ R := hXsub i (((hmem i w₂).mp hw₂_mem).resolve_left hw₂.ne.symm)
    exact hcol_xy w₂ hw₂R hw₂ hux huy
  · intro i
    exact ⟨fun h ↦ ((hmem i x).mp h).elim hdce.2.1 (fun hx ↦ hxR (hXsub i hx)),
      fun h ↦ ((hmem i y).mp h).elim hdce.2.2 (fun hy ↦ hyR (hXsub i hy))⟩
  · intro i j hij z hzi hzj
    by_contra hzu
    exact (Finset.disjoint_left.mp (hXdisj i j hij))
      (((hmem i z).mp hzi).resolve_left hzu) (((hmem j z).mp hzj).resolve_left hzu)
  · intro i j hi hj hij h₁ h₂
    have hm1 : (legs i)[1]'(by omega) ∈ X i :=
      ((hmem i _).mp (List.getElem_mem _)).resolve_left h₁.ne.symm
    have hm2 : (legs j)[1]'(by omega) ∈ X j :=
      ((hmem j _).mp (List.getElem_mem _)).resolve_left h₂.ne.symm
    have hne : (legs i)[1]'(by omega) ≠ (legs j)[1]'(by omega) := fun heq ↦
      (Finset.disjoint_left.mp (hXdisj i j hij)) hm1 (heq ▸ hm2)
    exact hcol_R _ (hXsub i hm1) _ (hXsub j hm2) hne h₁ h₂

end CaseTwoHelpers

section TheoremTwo

variable {V K : Type*}

/-- **Theorem 2, Case 2** (`main-submit.tex:423-457`): if a maximal collection of pairwise
vertex-disjoint nice bowties in a mono-$C_3$-free edge-colored `K_n` has size
`s ≤ g(S_k, C_3)`, with `k ≥ 3` and `n ≥ 6k · g(S_k, C_3) + 2k³ + 2k² + 8k`, then `K_n` contains
a properly colored spanning `k`-spider with non-increasing positive leg lengths `ℓ` summing to
`n - 1`. -/
theorem thm_k_spider_case2 [Fintype V] {k n : ℕ} (hk : 3 ≤ k)
    (hn_card : Fintype.card V = n)
    (hn : 6 * k * constraintRamseyStarTriangle k + 2 * k ^ 3 + 2 * k ^ 2 + 8 * k ≤ n)
    {ℓ : Fin k → ℕ} (hℓ_pos : ∀ i, 1 ≤ ℓ i)
    (hℓ_mono : ∀ i j : Fin k, i ≤ j → ℓ j ≤ ℓ i)
    (hℓ_sum : (∑ i : Fin k, ℓ i) + 1 = n)
    {C : TopEdgeLabeling V K} (hC : IsMonoTriangleFree C)
    {s : ℕ} (hs : s ≤ constraintRamseyStarTriangle k)
    (B : Fin s → Finset V) (c : Fin s → V)
    (hB : ∀ i, IsNiceBowtieAt C (B i) (c i))
    (hmax : ∀ (S : Finset V) (v : V), (∀ i, Disjoint S (B i)) → ¬ IsNiceBowtieAt C S v) :
    HasProperlyColoredCopy C (SpiderGraph ℓ) := by
  classical
  let g := constraintRamseyStarTriangle k
  let ℓ' : Fin (k - 1) → ℕ := fun i ↦ ℓ ⟨i.1 + 1, by omega⟩
  let S_ℓ : ℕ := ∑ i : Fin (k - 1), ℓ' i
  have hsum_split : ∑ i : Fin k, ℓ i = ℓ ⟨0, by omega⟩ + S_ℓ := by
    let e : Fin k ≃ Fin ((k - 1) + 1) := finCongr (by omega)
    rw [← Equiv.sum_comp e.symm, Fin.sum_univ_succ]
    congr 1
  have hℓ0_ge : 6 * g + 2 * k ^ 2 + 2 * k + 8 ≤ ℓ ⟨0, by omega⟩ := by
    have hsum_le : ∑ i : Fin k, ℓ i ≤ k * ℓ ⟨0, by omega⟩ := by
      calc ∑ i : Fin k, ℓ i
          ≤ ∑ _i : Fin k, ℓ ⟨0, by omega⟩ :=
            Finset.sum_le_sum fun i _ ↦ hℓ_mono ⟨0, by omega⟩ i (Fin.mk_le_mk.mpr (Nat.zero_le i.1))
        _ = k * ℓ ⟨0, by omega⟩ := by simp [Finset.sum_const]
    have hmul : k * (6 * g + 2 * k ^ 2 + 2 * k + 7) < k * ℓ ⟨0, by omega⟩ := by nlinarith
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hsum_card : (∑ i : Fin k, ℓ i) + 1 = Fintype.card V := hℓ_sum.trans hn_card.symm
  let H : Finset V := Finset.univ \ (Finset.univ.biUnion B)
  have hbiU_le : (Finset.univ.biUnion B).card ≤ 6 * g := by
    calc (Finset.univ.biUnion B).card
        ≤ ∑ i : Fin s, (B i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin s, 6 := Finset.sum_le_sum fun i _ ↦ (hB i).card_le_six
      _ = s * 6 := by simp [Finset.sum_const]
      _ ≤ 6 * g := by omega
  have hH_card : S_ℓ + 2 * k ^ 2 + 2 * k + 9 ≤ H.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hn_card]
    omega
  have hno_sub : ∀ (A : Finset V), A ⊆ H →
      ∀ (S : Finset A) (v : A), ¬ IsNiceBowtieAt
        (C.pullback (Function.Embedding.subtype (· ∈ A))) S v := by
    intro A hAH S v hv
    have hdisjA : ∀ i, Disjoint (S.map (Function.Embedding.subtype (· ∈ A))) (B i) := fun i ↦ by
      rw [Finset.disjoint_left]
      intro z hzS hzB
      obtain ⟨w, -, rfl⟩ := Finset.mem_map.mp hzS
      exact (Finset.mem_sdiff.mp (hAH w.2)).2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hzB⟩)
    exact hmax _ v.1 hdisjA (isNiceBowtieAt_map_embedding _ hv)
  let embH : H ↪ V := Function.Embedding.subtype (· ∈ H)
  let CH : TopEdgeLabeling H K := C.pullback embH
  have hCH : IsMonoTriangleFree CH :=
    hC.pullback ⟨⟨embH, fun h ↦ embH.injective.ne h⟩, embH.injective⟩
  have hno_H : ∀ (S : Finset H) (v : H), ¬ IsNiceBowtieAt CH S v := hno_sub H Finset.Subset.rfl
  let V₁ : Finset H := Finset.univ.filter fun v : H ↦ maxMonoDegree CH v ≤ 1
  let V₂ : Finset H := Finset.univ.filter fun v : H ↦ 2 ≤ maxMonoDegree CH v
  by_cases hV₁_ge3 : 3 ≤ V₁.card
  · -- Subcase 2a: `|V₁| ≥ 3`
    obtain ⟨v₁, hv₁, v₂, hv₂, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < V₁.card)
    have hrem : (V₁ \ {v₁, v₂}).Nonempty := by
      rw [← Finset.card_pos]
      have h1 := Finset.le_card_sdiff ({v₁, v₂} : Finset H) V₁
      have h2 : ({v₁, v₂} : Finset H).card ≤ 2 := Finset.card_le_two
      omega
    obtain ⟨v₃, hv₃⟩ := hrem
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hv₃
    push Not at hv₃
    have hm1 : maxMonoDegree CH v₁ ≤ 1 := (Finset.mem_filter.mp hv₁).2
    have hm2 : maxMonoDegree CH v₂ ≤ 1 := (Finset.mem_filter.mp hv₂).2
    have hm3 : maxMonoDegree CH v₃ ≤ 1 := (Finset.mem_filter.mp hv₃.1).2
    have h13 : v₁ ≠ v₃ := Ne.symm hv₃.2.1
    have h23 : v₂ ≠ v₃ := Ne.symm hv₃.2.2
    have hce : IsCenterEdge C v₂.1 v₃.1 v₁.1 := by
      refine isCenterEdge_iff.mpr
        ⟨Subtype.coe_ne_coe.mpr h23, Subtype.coe_ne_coe.mpr h12.symm,
         Subtype.coe_ne_coe.mpr h13.symm, ?_, ?_⟩
      · exact ne_color_of_maxMonoDegree_le_one hm2 h23 h12.symm h13.symm
      · intro heq
        exact ne_color_of_maxMonoDegree_le_one hm3 h23.symm h13.symm h12.symm
          ((top_get_symm' CH h23.symm).trans heq)
    let R : Finset V := H \ {v₁.1, v₂.1, v₃.1}
    have hR_card : S_ℓ ≤ R.card := by
      have h1 := Finset.le_card_sdiff ({v₁.1, v₂.1, v₃.1} : Finset V) H
      have h2 : ({v₁.1, v₂.1, v₃.1} : Finset V).card ≤ 3 := by
        have := Finset.card_insert_le v₁.1 {v₂.1, v₃.1}
        have : ({v₂.1, v₃.1} : Finset V).card ≤ 2 := Finset.card_le_two
        omega
      dsimp only [R]
      omega
    obtain ⟨legs, hO⟩ := octopus_of_finset_partition (k := k) hC hce
      (by simp [R]) (by simp [R]) (by simp [R]) hR_card
      (fun a ha b hb hab h1 h2 ↦
        ne_color_of_maxMonoDegree_le_one hm1
          (fun h ↦ h1 (congrArg Subtype.val h))
          (fun h ↦ h2 (congrArg Subtype.val h))
          (fun h ↦ hab (congrArg Subtype.val h))
          (w₁ := ⟨a, (Finset.mem_sdiff.mp ha).1⟩) (w₂ := ⟨b, (Finset.mem_sdiff.mp hb).1⟩))
      (fun a ha h1 h2 h3 ↦
        ⟨ne_color_of_maxMonoDegree_le_one hm1
            (fun h ↦ h1 (congrArg Subtype.val h)) h12
            (fun h ↦ (Finset.mem_sdiff.mp ha).2
              (by have ha2 : a = v₂.1 := congrArg Subtype.val h; simp [ha2]))
            (w₁ := ⟨a, (Finset.mem_sdiff.mp ha).1⟩) (w₂ := v₂),
         ne_color_of_maxMonoDegree_le_one hm1
            (fun h ↦ h1 (congrArg Subtype.val h)) h13
            (fun h ↦ (Finset.mem_sdiff.mp ha).2
              (by have ha3 : a = v₃.1 := congrArg Subtype.val h; simp [ha3]))
            (w₁ := ⟨a, (Finset.mem_sdiff.mp ha).1⟩) (w₂ := v₃)⟩)
    exact claim_octopus (by omega) hℓ_pos hsum_card hC hO
  · by_cases hsmall : ∃ x ∈ V₂, maxMonoDegree CH x ≤ 2 * k ^ 2 + 2 * k + 7
    · -- Subcase 2b: some `x ∈ V₂` has `2 ≤ maxMonoDegree CH x ≤ 2k² + 2k + 7`
      obtain ⟨x, hxV₂, hx_le⟩ := hsmall
      have hx_ge2 : 2 ≤ maxMonoDegree CH x := (Finset.mem_filter.mp hxV₂).2
      obtain ⟨α, -, hα_eq⟩ := exists_monoColorDegree_eq_maxMonoDegree CH
        (incidentColorSet_nonempty_of_maxMonoDegree_pos CH (v := x) (by omega))
      let Uα : Finset H := Finset.univ.filter fun w : H ↦ ∃ h : x ≠ w, CH.get x w h = α
      have hUα_card : Uα.card = maxMonoDegree CH x := by
        rw [← monoColorDegree_eq_filter_card CH x α, hα_eq]
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < Uα.card)
      obtain ⟨hxa, hca⟩ := (Finset.mem_filter.mp ha).2
      obtain ⟨hxb, hcb⟩ := (Finset.mem_filter.mp hb).2
      have hce : IsCenterEdge C a.1 b.1 x.1 :=
        centerEdge_of_eq_colors hC (Subtype.coe_ne_coe.mpr hxa) (Subtype.coe_ne_coe.mpr hxb)
          (Subtype.coe_ne_coe.mpr hab) (hca.trans hcb.symm)
      let R : Finset V := (H \ Uα.map embH).erase x.1
      have hR_card : S_ℓ ≤ R.card := by
        have h1 := Finset.le_card_sdiff (Uα.map embH) H
        have h2 : (Uα.map embH).card = Uα.card := Finset.card_map embH
        have h3 : (H \ Uα.map embH).card - 1 ≤ R.card := by
          dsimp only [R]
          by_cases hx_in : x.1 ∈ H \ Uα.map embH
          · rw [Finset.card_erase_of_mem hx_in]
          · rw [Finset.erase_eq_of_notMem hx_in]; omega
        omega
      have ha_not_R : a.1 ∉ R := fun h ↦
        (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase h)).2 (Finset.mem_map.mpr ⟨a, ha, rfl⟩)
      have hb_not_R : b.1 ∉ R := fun h ↦
        (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase h)).2 (Finset.mem_map.mpr ⟨b, hb, rfl⟩)
      have hne_α : ∀ w ∈ R, ∀ (hw : x.1 ≠ w), C.get x.1 w hw ≠ α := fun w hw hxw heq ↦ by
        have hwH : w ∈ H := (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hw)).1
        have hw_in : (⟨w, hwH⟩ : H) ∈ Uα :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ hxw (congrArg Subtype.val h), heq⟩
        exact (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hw)).2
          (Finset.mem_map.mpr ⟨⟨w, hwH⟩, hw_in, rfl⟩)
      obtain ⟨legs, hO⟩ := octopus_of_finset_partition (k := k) hC hce
        (Finset.notMem_erase x.1 _) ha_not_R hb_not_R hR_card
        (fun w₁ hw₁ w₂ hw₂ h12 hx1 hx2 heq ↦ by
          have hw₁H : w₁ ∈ H := (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hw₁)).1
          have hw₂H : w₂ ∈ H := (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hw₂)).1
          let β := C.get x.1 w₁ hx1
          have hβ_deg : 2 ≤ monoColorDegree CH x β := by
            rw [monoColorDegree_eq_filter_card CH x β]
            have hsub : ({⟨w₁, hw₁H⟩, ⟨w₂, hw₂H⟩} : Finset H) ⊆
                Finset.univ.filter fun u : H ↦ ∃ h : x ≠ u, CH.get x u h = β := by
              intro u hu
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl
              · exact Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, fun h ↦ hx1 (congrArg Subtype.val h), rfl⟩
              · exact Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, fun h ↦ hx2 (congrArg Subtype.val h), heq.symm⟩
            have hneH : (⟨w₁, hw₁H⟩ : H) ≠ ⟨w₂, hw₂H⟩ := fun h ↦ h12 (congrArg Subtype.val h)
            exact (Finset.card_pair hneH) ▸ Finset.card_le_card hsub
          have hβα : β = α := claim_color_once hCH hno_H x hβ_deg (by omega)
          exact hne_α w₁ hw₁ hx1 hβα)
        (fun w hw hxw _ _ ↦ ⟨fun h ↦ hne_α w hw hxw (h.trans hca),
          fun h ↦ hne_α w hw hxw (h.trans hcb)⟩)
      exact claim_octopus (by omega) hℓ_pos hsum_card hC hO
    · -- Subcase 2c: `|V₁| ≤ 2` and every `x ∈ V₂` has `maxMonoDegree CH x ≥ 2k² + 2k + 8`
      push Not at hsmall
      have hV₁_le2 : V₁.card ≤ 2 := by omega
      let H₁ : Finset V := H \ V₁.map embH
      have hH₁_sub : H₁ ⊆ H := Finset.sdiff_subset
      have hH₁_card : S_ℓ + 2 * k ^ 2 + 2 * k + 6 ≤ H₁.card := by
        have h1 := Finset.le_card_sdiff (V₁.map embH) H
        have h2 : (V₁.map embH).card = V₁.card := Finset.card_map embH
        dsimp only [H₁]; omega
      let emb1 : H₁ ↪ V := Function.Embedding.subtype (· ∈ H₁)
      let CH1 : TopEdgeLabeling H₁ K := C.pullback emb1
      have hCH1 : IsMonoTriangleFree CH1 :=
        hC.pullback ⟨⟨emb1, fun h ↦ emb1.injective.ne h⟩, emb1.injective⟩
      have hno_H1 : ∀ (S : Finset H₁) (v : H₁), ¬ IsNiceBowtieAt CH1 S v := hno_sub H₁ hH₁_sub
      have hex_f : ∀ u : H₁, ∃ c : K, 2 * k ^ 2 + 2 * k + 6 ≤ monoColorDegree CH1 u c := by
        intro u
        let uH : H := ⟨u.1, hH₁_sub u.2⟩
        have huH_notV₁ : uH ∉ V₁ := fun h ↦
          (Finset.mem_sdiff.mp u.2).2 (Finset.mem_map.mpr ⟨uH, h, rfl⟩)
        have huH_V₂ : uH ∈ V₂ := by
          simp only [V₁, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at huH_notV₁
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        have hdegH : 2 * k ^ 2 + 2 * k + 8 ≤ maxMonoDegree CH uH := hsmall uH huH_V₂
        obtain ⟨cu, -, hcu_eq⟩ := exists_monoColorDegree_eq_maxMonoDegree CH
          (incidentColorSet_nonempty_of_maxMonoDegree_pos CH (v := uH) (by omega))
        refine ⟨cu, ?_⟩
        let SH : Finset H := Finset.univ.filter fun w : H ↦ ∃ h : uH ≠ w, CH.get uH w h = cu
        let SH1 : Finset H₁ := Finset.univ.filter fun w : H₁ ↦ ∃ h : u ≠ w, CH1.get u w h = cu
        have hSH_card : SH.card = maxMonoDegree CH uH := by
          rw [← monoColorDegree_eq_filter_card CH uH cu, hcu_eq]
        have hSH1_card : SH1.card = monoColorDegree CH1 u cu :=
          (monoColorDegree_eq_filter_card CH1 u cu).symm
        let incl : H₁ ↪ H := ⟨fun w ↦ ⟨w.1, hH₁_sub w.2⟩,
          fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : H → V) h)⟩
        have hsub : SH \ V₁ ⊆ SH1.map incl := by
          intro w hw
          obtain ⟨hwSH, hw_notV₁⟩ := Finset.mem_sdiff.mp hw
          obtain ⟨huw, hcol⟩ := (Finset.mem_filter.mp hwSH).2
          have hwH₁ : w.1 ∈ H₁ := Finset.mem_sdiff.mpr ⟨w.2, fun hm ↦ by
            obtain ⟨z, hzV₁, hzw⟩ := Finset.mem_map.mp hm
            exact hw_notV₁ (Subtype.ext hzw ▸ hzV₁)⟩
          exact Finset.mem_map.mpr ⟨⟨w.1, hwH₁⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, fun h ↦ huw (Subtype.ext (congrArg (Subtype.val : H₁ → V) h)),
              hcol⟩, rfl⟩
        have h1 := Finset.le_card_sdiff V₁ SH
        have h2 := Finset.card_le_card hsub
        rw [Finset.card_map] at h2
        omega
      choose f hf_deg using hex_f
      have hf_ge4 : ∀ u : H₁, 4 ≤ monoColorDegree CH1 u (f u) := fun u ↦ by
        have := hf_deg u; nlinarith
      have hdeg_edge : ∀ {u v : H₁} (huv : u ≠ v),
          CH1.get u v huv = f u ∨ CH1.get u v huv = f v := fun {u v} huv ↦
        claim_degenerate hCH1 hno_H1 f hf_ge4 huv
      have hpart_le2 : ∀ x y z : H₁, f x = f y → f y = f z → x = y ∨ x = z ∨ y = z := by
        intro x y z hxy hyz
        by_contra h
        push Not at h
        obtain ⟨hn1, hn2, hn3⟩ := h
        have h1 : CH1.get x y hn1 = f x := (hdeg_edge hn1).elim id (·.trans hxy.symm)
        have h2 : CH1.get y z hn3 = f x :=
          (hdeg_edge hn3).elim (·.trans hxy.symm) (·.trans (hyz.symm.trans hxy.symm))
        have h3 : CH1.get z x hn2.symm = f x :=
          (hdeg_edge hn2.symm).elim (·.trans (hyz.symm.trans hxy.symm)) id
        exact hCH1.ne_third hn1 hn3 hn2.symm (h1.trans h2.symm) (h1.trans h3.symm)
      let D : Digraph H₁ :=
        { Adj := fun u v ↦ ∃ h : u.1 ≠ v.1, C.get u.1 v.1 h = f u ∧ f u ≠ f v }
      let part : H₁ → {c : K // ∃ u : H₁, f u = c} := fun u ↦ ⟨f u, u, rfl⟩
      have hD : IsMonoC3FreeTournament D part := by
        refine isMonoC3FreeTournament_iff.mpr ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
        · rintro u v ⟨h1, hc1, hne1⟩ ⟨h2, hc2, _⟩
          exact hne1 (hc1.symm.trans ((top_get_symm' C h1).trans hc2))
        · intro u v
          constructor
          · rintro (⟨_, _, hne⟩ | ⟨_, _, hne⟩)
            · exact fun h ↦ hne (congrArg Subtype.val h)
            · exact fun h ↦ hne (congrArg Subtype.val h).symm
          · intro hne
            have hfn : f u ≠ f v := fun h ↦ hne (Subtype.ext h)
            have huv : u ≠ v := fun h ↦ hfn (congrArg f h)
            rcases hdeg_edge huv with hc | hc
            · exact .inl ⟨Subtype.coe_ne_coe.mpr huv, hc, hfn⟩
            · exact .inr ⟨Subtype.coe_ne_coe.mpr huv.symm,
                (top_get_symm' C (Subtype.coe_ne_coe.mpr huv.symm)).trans hc, hfn.symm⟩
        · rintro ⟨c, u, rfl⟩; exact ⟨u, rfl⟩
        · have h3 : 3 ≤ Fintype.card H₁ := by rw [Fintype.card_coe]; nlinarith
          obtain ⟨x, y, hxy⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card H₁)
          have hrem : (Finset.univ \ ({x, y} : Finset H₁)).Nonempty := by
            rw [← Finset.card_pos]
            have h1 := Finset.le_card_sdiff ({x, y} : Finset H₁) Finset.univ
            have h2 : ({x, y} : Finset H₁).card ≤ 2 := Finset.card_le_two
            rw [Finset.card_univ] at h1; omega
          obtain ⟨z, hz⟩ := hrem
          rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hz
          push Not at hz
          by_cases h1 : f x = f y
          · by_cases h2 : f y = f z
            · rcases hpart_le2 x y z h1 h2 with h | h | h
              exacts [(hxy h).elim, (hz.2.1 h.symm).elim, (hz.2.2 h.symm).elim]
            · exact ⟨⟨part y, part z, fun h ↦ h2 (congrArg Subtype.val h)⟩⟩
          · exact ⟨⟨part x, part y, fun h ↦ h1 (congrArg Subtype.val h)⟩⟩
        · intro x y z hxy hyz
          exact hpart_le2 x y z (congrArg Subtype.val hxy) (congrArg Subtype.val hyz)
        · intro x y hxy hpart_eq
          rw [Set.disjoint_left]
          intro z hxz hyz
          obtain ⟨hxz_ne, hxz_col, hfxz⟩ := hxz
          obtain ⟨hyz_ne, hyz_col, _⟩ := hyz
          have hfxy : f x = f y := congrArg Subtype.val hpart_eq
          have hxy_col : CH1.get x y hxy = f x :=
            (hdeg_edge hxy).elim id (·.trans hfxy.symm)
          have hxz_H1 : x ≠ z := fun h ↦ hxz_ne (congrArg Subtype.val h)
          have hyz_H1 : y ≠ z := fun h ↦ hyz_ne (congrArg Subtype.val h)
          exact hCH1.ne_third hxy hyz_H1 hxz_H1.symm
            (hxy_col.trans (hyz_col.trans hfxy.symm).symm)
            (hxy_col.trans ((top_get_symm' CH1 hxz_H1.symm).trans hxz_col).symm)
      have hout : ∀ u : H₁, 2 ≤ D.outDegree u := by
        intro u
        let Su : Finset H₁ := Finset.univ.filter fun v : H₁ ↦ ∃ h : u ≠ v, CH1.get u v h = f u
        have hSu_card : 2 * k ^ 2 + 2 * k + 6 ≤ Su.card := by
          rw [← monoColorDegree_eq_filter_card CH1 u (f u)]; exact hf_deg u
        let M : Finset H₁ := Su.filter fun v : H₁ ↦ f v = f u
        have hM_le1 : M.card ≤ 1 := by
          refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
          have hfa : f a = f u := (Finset.mem_filter.mp ha).2
          have hfb : f b = f u := (Finset.mem_filter.mp hb).2
          have hua : u ≠ a := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2.choose
          have hub : u ≠ b := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2.choose
          rcases hpart_le2 u a b hfa.symm (hfa.trans hfb.symm) with h | h | h
          exacts [(hua h).elim, (hub h).elim, h]
        have hsub : (Su \ M : Finset H₁) ⊆ Finset.univ.filter (D.Adj u) := by
          intro v hv
          obtain ⟨hvSu, hvM⟩ := Finset.mem_sdiff.mp hv
          obtain ⟨huv, hcol⟩ := (Finset.mem_filter.mp hvSu).2
          have hfv : f u ≠ f v := fun h ↦ hvM (Finset.mem_filter.mpr ⟨hvSu, h.symm⟩)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.coe_ne_coe.mpr huv, hcol, hfv⟩
        have hdeg_eq : D.outDegree u = (Finset.univ.filter (D.Adj u)).card := by
          rw [Digraph.outDegree_def, ← Set.ncard_coe_finset]; congr 1; ext v; simp
        have h1 := Finset.le_card_sdiff M Su
        have h2 := Finset.card_le_card hsub
        rw [hdeg_eq]; omega
      obtain ⟨u, x, y, P, hT⟩ := thm_d_spider (k := k) (by omega) ℓ'
        (fun i ↦ hℓ_pos ⟨i.1 + 1, by omega⟩)
        (fun i j hij ↦ hℓ_mono _ _ (Fin.mk_le_mk.mpr (Nat.add_le_add_right hij 1)))
        hD (by rw [Fintype.card_coe]; exact hH₁_card) hout
      exact claim_octopus (by omega) hℓ_pos hsum_card hC
        (directedTreeStar_to_niceOctopus hC f D part (fun _ ↦ rfl) (fun _ _ h ↦ h) hD hT)

/-- **Theorem 2** (`\label{Thm:k-spider}`, `main-submit.tex:100-103`): given `k ≥ 3` and a
mono-$C_3$-free edge-colored `K_n` with `n ≥ 6k · g(S_k, C_3) + 2k³ + 2k² + 8k`, for every `k`
positive integers `ℓ₁ ≥ ℓ₂ ≥ ⋯ ≥ ℓ_k ≥ 1` with `∑ ℓ_i + 1 = n`, `K_n` contains a properly
colored spanning `k`-spider with leg lengths `ℓ₁, …, ℓ_k`. -/
theorem thm_k_spider [Fintype V] {k n : ℕ} (hk : 3 ≤ k)
    (hn_card : Fintype.card V = n)
    (hn : 6 * k * constraintRamseyStarTriangle k + 2 * k ^ 3 + 2 * k ^ 2 + 8 * k ≤ n)
    (ℓ : Fin k → ℕ) (hℓ_pos : ∀ i, 1 ≤ ℓ i)
    (hℓ_mono : ∀ i j : Fin k, i ≤ j → ℓ j ≤ ℓ i)
    (hℓ_sum : (∑ i : Fin k, ℓ i) + 1 = n)
    {C : TopEdgeLabeling V K} (hC : IsMonoTriangleFree C) :
    HasProperlyColoredCopy C (SpiderGraph ℓ) := by
  obtain ⟨s, B, c, hB, hdisj, hmax⟩ := exists_maximal_disjoint_bowties C
  by_cases hs : constraintRamseyStarTriangle k + 1 ≤ s
  · exact thm_k_spider_case1 hℓ_pos (hℓ_sum.trans hn_card.symm) hC hs B c hB hdisj
  · exact thm_k_spider_case2 hk hn_card hn hℓ_pos hℓ_mono hℓ_sum hC (by omega) B c hB hmax

end TheoremTwo

section TransitiveTournamentExample

/-- **Section 5 example** (`main-submit.tex:461`): the edge coloring of `K_n` obtained from the
transitive tournament on `Fin n` by coloring each edge `{i, j}` with `min i j` (its tail in the
tournament `i → j` for `i < j`). -/
def transitiveTournamentColoring (n : ℕ) : TopEdgeLabeling (Fin n) (Fin n) :=
  fun e ↦ Sym2.lift ⟨min, min_comm⟩ e.1

lemma transitiveTournamentColoring_def (n : ℕ) :
    transitiveTournamentColoring n = fun e ↦ Sym2.lift ⟨min, min_comm⟩ e.1 := by
  rfl

@[simp]
theorem transitiveTournamentColoring_get {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (transitiveTournamentColoring n).get i j hij = min i j := by
  rw [EdgeLabeling.get_eq, transitiveTournamentColoring_def]; rfl

/-- The transitive tournament coloring on `Fin n` is mono-$C_3$-free (`main-submit.tex:461`). -/
theorem transitiveTournamentColoring_isMonoTriangleFree (n : ℕ) :
    IsMonoTriangleFree (transitiveTournamentColoring n) := by
  rw [isMonoTriangleFree_top_iff]
  intro u v w huv hvw hwu h1 h2
  simp only [transitiveTournamentColoring_get] at h1 h2
  rcases min_choice u v with hu | hv
  · rw [hu] at h1
    rcases min_choice v w with hmv | hmw
    · exact huv (h1.trans hmv)
    · exact hwu.symm (h1.trans hmw)
  · rw [hv] at h1
    have h2' : v = min w u := h1.trans h2
    rcases min_choice w u with hmw | hmu
    · exact hvw (h2'.trans hmw)
    · exact huv.symm (h2'.trans hmu)

/-- Every `n`-vertex tree has a properly colored copy in `transitiveTournamentColoring n`
(`main-submit.tex:461`): ordering vertices by decreasing distance from a root embeds every
child-to-parent arc into the transitive tournament, giving a rainbow (hence properly colored)
copy. -/
theorem transitiveTournamentColoring_hasProperlyColoredCopy_tree {W : Type*} [Fintype W] {n : ℕ}
    (T : SimpleGraph W) (hT : T.IsTree) (hcard : Fintype.card W = n) :
    HasProperlyColoredCopy (transitiveTournamentColoring n) T := by
  classical
  obtain ⟨r⟩ := hT.connected.nonempty
  let up : ∀ v : W, T.Walk r v := fun v ↦ (hT.existsUnique_path r v).choose
  have hup_path : ∀ v : W, (up v).IsPath := fun v ↦ (hT.existsUnique_path r v).choose_spec.1
  have hup_uniq : ∀ {v : W} (q : T.Walk r v), q.IsPath → q = up v := fun {v} q hq ↦
    (hT.existsUnique_path r v).choose_spec.2 q hq
  let depth : W → ℕ := fun v ↦ (up v).length
  have hedge_dir : ∀ {u v : W} (huv : T.Adj u v),
      (depth v = depth u + 1 ∧ (up v).penultimate = u) ∨
      (depth u = depth v + 1 ∧ (up u).penultimate = v) := by
    intro u v huv
    by_cases hv : v ∈ (up u).support
    · right
      let pref := (up u).takeUntil v hv
      have hpref_eq : pref = up v := hup_uniq pref ((hup_path u).takeUntil hv)
      have hu_not : u ∉ (up v).support := by
        intro hu_mem
        rw [← hpref_eq] at hu_mem
        have hnd := (hup_path u).support_nodup
        have hspec := (up u).take_spec hv
        rw [← hspec, Walk.support_append] at hnd
        have hu_end : u ∈ ((up u).dropUntil v hv).support.tail := by
          have hmem_drop : u ∈ ((up u).dropUntil v hv).support := Walk.end_mem_support _
          cases hq : ((up u).dropUntil v hv).support with
          | nil => rw [hq] at hmem_drop; simp at hmem_drop
          | cons a as =>
            have ha : a = v := by
              have hh : ((up u).dropUntil v hv).support.head? = some v := by
                cases ((up u).dropUntil v hv) <;> simp
              rw [hq] at hh; exact Option.some.inj hh
            rw [hq, List.mem_cons] at hmem_drop
            exact hmem_drop.elim (fun h ↦ absurd (h.trans ha) huv.ne) (by simpa [hq] using ·)
        exact (List.nodup_append.mp hnd).2.2 u hu_mem u hu_end rfl
      have hc_path : ((up v).concat huv.symm).IsPath := (hup_path v).concat hu_not huv.symm
      have hu_eq : up u = (up v).concat huv.symm := (hup_uniq _ hc_path).symm
      refine ⟨by dsimp only [depth]; rw [hu_eq, Walk.length_concat], ?_⟩
      rw [hu_eq]
      exact Walk.penultimate_concat (up v) huv.symm
    · left
      have hc_path : ((up u).concat huv).IsPath := (hup_path u).concat hv huv
      have hv_eq : up v = (up u).concat huv := (hup_uniq _ hc_path).symm
      refine ⟨by dsimp only [depth]; rw [hv_eq, Walk.length_concat], ?_⟩
      rw [hv_eq]
      exact Walk.penultimate_concat (up u) huv
  let M : ℕ := Finset.univ.sup depth
  let e₀ : W ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let key : W → ℕ ×ₗ Fin n := fun v ↦ toLex (M - depth v, e₀ v)
  have hkey_inj : Function.Injective key := fun a b hab ↦
    e₀.injective (congrArg Prod.snd (ofLex.congr_arg hab))
  let Kset : Finset (ℕ ×ₗ Fin n) := Finset.univ.image key
  have hKcard : Kset.card = n := by
    rw [Finset.card_image_of_injective _ hkey_inj, Finset.card_univ, hcard]
  let emb : Fin n ↪o (ℕ ×ₗ Fin n) := Kset.orderEmbOfFin hKcard
  have hemb_mem : ∀ w : W, ∃ i : Fin n, emb i = key w := fun w ↦ by
    have hm : key w ∈ (Kset : Set _) := Finset.mem_image_of_mem key (Finset.mem_univ w)
    rw [← Finset.range_orderEmbOfFin Kset hKcard] at hm
    exact Set.mem_range.mp hm
  let σ : W → Fin n := fun w ↦ (hemb_mem w).choose
  have hσ_spec : ∀ w : W, emb (σ w) = key w := fun w ↦ (hemb_mem w).choose_spec
  have hσ_inj : Function.Injective σ := fun a b hab ↦
    hkey_inj ((hσ_spec a).symm.trans ((congrArg emb hab).trans (hσ_spec b)))
  have hσ_lt : ∀ {a b : W}, depth b < depth a → σ a < σ b := fun {a b} hlt ↦ by
    have haM : depth a ≤ M := Finset.le_sup (Finset.mem_univ a)
    have hkey_lt : key a < key b := Prod.Lex.left _ _ (by omega : M - depth a < M - depth b)
    rw [← hσ_spec a, ← hσ_spec b] at hkey_lt
    exact emb.lt_iff_lt.mp hkey_lt
  let f : Copy T (⊤ : SimpleGraph (Fin n)) :=
    { toHom := ⟨σ, fun hadj ↦ hσ_inj.ne hadj.ne⟩, injective' := hσ_inj }
  refine hasProperlyColoredCopy_iff.mpr ⟨f, copyIsProperlyColored_iff.mpr ?_⟩
  rw [isProperEdgeColoring_iff_forall_adj]
  intro v w₁ w₂ h1 h2 hcol
  change (transitiveTournamentColoring n).get (σ v) (σ w₁) (hσ_inj.ne h1.ne) =
    (transitiveTournamentColoring n).get (σ v) (σ w₂) (hσ_inj.ne h2.ne) at hcol
  rw [transitiveTournamentColoring_get, transitiveTournamentColoring_get] at hcol
  rcases hedge_dir h1 with ⟨hd1, _⟩ | ⟨hd1, hp1⟩ <;>
    rcases hedge_dir h2 with ⟨hd2, _⟩ | ⟨hd2, hp2⟩
  · have hlt1 : σ w₁ < σ v := hσ_lt (by omega)
    have hlt2 : σ w₂ < σ v := hσ_lt (by omega)
    rw [min_eq_right hlt1.le, min_eq_right hlt2.le] at hcol
    exact hσ_inj hcol
  · have hlt1 : σ w₁ < σ v := hσ_lt (by omega)
    have hlt2 : σ v < σ w₂ := hσ_lt (by omega)
    rw [min_eq_right hlt1.le, min_eq_left hlt2.le] at hcol
    exact (hlt1.ne hcol).elim
  · have hlt1 : σ v < σ w₁ := hσ_lt (by omega)
    have hlt2 : σ w₂ < σ v := hσ_lt (by omega)
    rw [min_eq_left hlt1.le, min_eq_right hlt2.le] at hcol
    exact (hlt2.ne hcol.symm).elim
  · exact hp1.symm.trans hp2

end TransitiveTournamentExample

section NonVacuityWitnesses

private def shortBowtieFun (a b : Fin 5) : Fin 5 :=
  if (a = 0 ∧ (b = 1 ∨ b = 2)) ∨ (b = 0 ∧ (a = 1 ∨ a = 2)) then 0
  else if (a = 0 ∧ (b = 3 ∨ b = 4)) ∨ (b = 0 ∧ (a = 3 ∨ a = 4)) then 1
  else if (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) then 2
  else if (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3) then 3
  else 4

private lemma shortBowtieFun_symm (a b : Fin 5) : shortBowtieFun a b = shortBowtieFun b a := by
  revert a b; decide

private def shortBowtieColoring : TopEdgeLabeling (Fin 5) (Fin 5) :=
  fun e ↦ Sym2.lift ⟨shortBowtieFun, shortBowtieFun_symm⟩ e.1

/-- Non-vacuity witness for `NiceShortBowtie` and `IsNiceBowtieAt` in a mono-$C_3$-free `K₅`. -/
theorem witness_niceShortBowtie :
    ∃ C : TopEdgeLabeling (Fin 5) (Fin 5),
      IsMonoTriangleFree C ∧ IsNiceBowtieAt C Finset.univ 0 := by
  refine ⟨shortBowtieColoring, ?_, ?_⟩
  · rw [isMonoTriangleFree_top_iff]
    intro u v w huv hvw hwu h1 h2
    have hdec : ∀ a b c : Fin 5, a ≠ b → b ≠ c → c ≠ a →
        shortBowtieFun a b = shortBowtieFun b c → shortBowtieFun b c ≠ shortBowtieFun c a := by
      decide
    exact hdec u v w huv hvw hwu h1 h2
  · refine isNiceBowtieAt_iff.mpr ⟨Finset.mem_univ 0,
      .inl ⟨1, 2, 3, 4, fun z ↦ by fin_cases z <;> simp, ?_⟩⟩
    refine niceShortBowtie_iff.mpr ⟨by decide,
      isCenterEdge_iff.mpr ⟨by decide, by decide, by decide, by decide, by decide⟩,
      isCenterEdge_iff.mpr ⟨by decide, by decide, by decide, by decide, by decide⟩,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private def longBowtieFun (a b : Fin 6) : Fin 6 :=
  if (a = 2 ∧ (b = 0 ∨ b = 1)) ∨ (b = 2 ∧ (a = 0 ∨ a = 1)) then 0
  else if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) then 1
  else if (a = 3 ∧ (b = 4 ∨ b = 5)) ∨ (b = 3 ∧ (a = 4 ∨ a = 5)) then 2
  else if (a = 4 ∧ b = 5) ∨ (a = 5 ∧ b = 4) then 3
  else if (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) then 4
  else 5

private lemma longBowtieFun_symm (a b : Fin 6) : longBowtieFun a b = longBowtieFun b a := by
  revert a b; decide

private def longBowtieColoring : TopEdgeLabeling (Fin 6) (Fin 6) :=
  fun e ↦ Sym2.lift ⟨longBowtieFun, longBowtieFun_symm⟩ e.1

private lemma longBowtieColoring_get {a b : Fin 6} (h : a ≠ b) :
    longBowtieColoring.get a b h = longBowtieFun a b := rfl

/-- Non-vacuity witness for `NiceLongBowtie` and `IsNiceBowtieAt` in a mono-$C_3$-free `K₆`. -/
theorem witness_niceLongBowtie :
    ∃ C : TopEdgeLabeling (Fin 6) (Fin 6),
      IsMonoTriangleFree C ∧ IsNiceBowtieAt C Finset.univ 2 := by
  refine ⟨longBowtieColoring, ?_, ?_⟩
  · rw [isMonoTriangleFree_top_iff]
    intro u v w huv hvw hwu h1 h2
    have hdec : ∀ a b c : Fin 6, a ≠ b → b ≠ c → c ≠ a →
        longBowtieFun a b = longBowtieFun b c → longBowtieFun b c ≠ longBowtieFun c a := by
      decide
    exact hdec u v w huv hvw hwu h1 h2
  · refine isNiceBowtieAt_iff.mpr ⟨Finset.mem_univ 2,
      .inr ⟨0, 1, 3, 4, 5, fun z ↦ by fin_cases z <;> simp, ?_⟩⟩
    refine niceLongBowtie_iff.mpr ⟨by decide, ?_, ?_⟩
    · refine niceShovel_iff.mpr ⟨isPCPathList_pair longBowtieColoring (by decide),
        by decide, by decide,
        isCenterEdge_iff.mpr ⟨by decide, by decide, by decide, by decide, by decide⟩,
        fun w₂ rest' hrest _ _ _ ↦ ?_⟩
      simp only [List.cons.injEq] at hrest; obtain ⟨rfl, rfl⟩ := hrest
      simp only [longBowtieColoring_get]; exact ⟨by decide, by decide⟩
    · refine niceShovel_iff.mpr ⟨isPCPathList_pair longBowtieColoring (by decide),
        by decide, by decide,
        isCenterEdge_iff.mpr ⟨by decide, by decide, by decide, by decide, by decide⟩,
        fun w₂ rest' hrest _ _ _ ↦ ?_⟩
      simp only [List.cons.injEq] at hrest; obtain ⟨rfl, rfl⟩ := hrest
      simp only [longBowtieColoring_get]; exact ⟨by decide, by decide⟩

/-- Non-vacuity witness for `IsNiceOctopus` in a mono-$C_3$-free `K₅`. -/
theorem witness_isNiceOctopus :
    ∃ (C : TopEdgeLabeling (Fin 5) (Fin 5)) (u x y : Fin 5) (legs : Fin 2 → List (Fin 5)),
      IsMonoTriangleFree C ∧ IsNiceOctopus (k := 3) C u x y legs ![1, 1] := by
  refine ⟨transitiveTournamentColoring 5, 2, 3, 4, ![[2, 0], [2, 1]],
    transitiveTournamentColoring_isMonoTriangleFree 5, ?_⟩
  rw [isNiceOctopus_def]
  have hce : IsCenterEdge (transitiveTournamentColoring 5) 3 4 2 :=
    isCenterEdge_iff.mpr ⟨by decide, by decide, by decide,
      by simp [transitiveTournamentColoring_get],
      by simp [transitiveTournamentColoring_get]⟩
  refine ⟨hce, fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · refine niceShovel_iff.mpr ⟨isPCPathList_pair _ (by decide), by decide, by decide, hce,
        fun w₂ rest' hrest _ _ _ ↦ ?_⟩
      obtain ⟨rfl, rfl⟩ := hrest
      simp [transitiveTournamentColoring_get]
    · refine niceShovel_iff.mpr ⟨isPCPathList_pair _ (by decide), by decide, by decide, hce,
        fun w₂ rest' hrest _ _ _ ↦ ?_⟩
      obtain ⟨rfl, rfl⟩ := hrest
      simp [transitiveTournamentColoring_get]
  · intro i; fin_cases i <;> decide
  · intro i j hij z hzi hzj
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · change z ∈ ([2, 0] : List (Fin 5)) at hzi
      change z ∈ ([2, 1] : List (Fin 5)) at hzj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hzi hzj
      rcases hzi with rfl | rfl <;> rcases hzj with h | h <;>
        first | rfl | exact absurd h (by decide)
    · change z ∈ ([2, 1] : List (Fin 5)) at hzi
      change z ∈ ([2, 0] : List (Fin 5)) at hzj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hzi hzj
      rcases hzi with rfl | rfl <;> rcases hzj with h | h <;>
        first | rfl | exact absurd h (by decide)
    · exact (hij rfl).elim
  · intro i j hi hj hij h₁ h₂
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · simp [transitiveTournamentColoring_get]
    · simp [transitiveTournamentColoring_get]
    · exact (hij rfl).elim

/-- Joint-hypothesis non-vacuity witness for `thm_subdivision_of_tree` (`k = 1`, `T₀ = pathGraph 2`,
`n = 6`, `transitiveTournamentColoring 6`). -/
theorem witness_thm_subdivision_of_tree :
    1 ≤ 1 ∧ (pathGraph 2).IsTree ∧ (pathGraph 2).edgeSet.ncard = 1 ∧
      (1 + 2).factorial ≤ Fintype.card (Fin 6) ∧
      IsMonoTriangleFree (transitiveTournamentColoring 6) := by
  have htree : (pathGraph 2).IsTree := SimpleGraph.isTree_pathGraph.mpr (by decide)
  have hedge : (pathGraph 2).edgeSet.ncard = 1 := by
    have h := htree.ncard_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h; omega
  exact ⟨le_rfl, htree, hedge, by decide, transitiveTournamentColoring_isMonoTriangleFree 6⟩

private def circulant19 : Digraph (Fin 19) where
  Adj i j := 1 ≤ (j.val + 19 - i.val) % 19 ∧ (j.val + 19 - i.val) % 19 ≤ 9

private instance : DecidableRel circulant19.Adj := fun i j ↦ by
  dsimp only [circulant19]; infer_instance

/-- Joint-hypothesis non-vacuity witness for `thm_d_spider` (`k = 2`, `ℓ = fun _ ↦ 1`, regular
circulant tournament on `Fin 19` with `part = id`). -/
theorem witness_thm_d_spider :
    ∃ (D : Digraph (Fin 19)) (part : Fin 19 → Fin 19),
      2 ≤ 2 ∧ (∀ i : Fin 1, 1 ≤ (fun _ : Fin 1 ↦ 1) i) ∧
      (∀ i j : Fin 1, i ≤ j → (fun _ : Fin 1 ↦ 1) j ≤ (fun _ : Fin 1 ↦ 1) i) ∧
      IsMonoC3FreeTournament D part ∧
      (∑ i : Fin 1, (fun _ : Fin 1 ↦ 1) i) + 2 * 2 ^ 2 + 2 * 2 + 6 ≤ Fintype.card (Fin 19) ∧
      ∀ v : Fin 19, 2 ≤ D.outDegree v := by
  refine ⟨circulant19, id, le_rfl, fun _ ↦ le_rfl, fun _ _ _ ↦ le_rfl, ?_, by decide, ?_⟩
  · refine isMonoC3FreeTournament_iff.mpr ⟨⟨?_, ?_, Function.surjective_id, inferInstance⟩,
      fun x y z h1 _ ↦ .inl h1, fun x y hne h ↦ (hne h).elim⟩
    · intro u v; revert u v; decide
    · intro u v; revert u v; decide
  · intro v
    have hcard : 2 ≤ (Finset.univ.filter (circulant19.Adj v)).card := by revert v; decide
    have heq : (Finset.univ.filter (circulant19.Adj v) : Set (Fin 19)) =
        circulant19.outNeighborSet v := by
      ext u; simp
    rw [Digraph.outDegree_def, ← heq, Set.ncard_coe_finset]
    exact hcard

/-- Joint-hypothesis non-vacuity witness for `thm_k_spider` (`k = 3`, threshold `n`,
`ℓ = ![n - 3, 1, 1]`, `transitiveTournamentColoring n`). -/
theorem witness_thm_k_spider :
    let n := 6 * 3 * constraintRamseyStarTriangle 3 + 2 * 3 ^ 3 + 2 * 3 ^ 2 + 8 * 3
    let ℓ : Fin 3 → ℕ := ![n - 3, 1, 1]
    3 ≤ 3 ∧ Fintype.card (Fin n) = n ∧
      6 * 3 * constraintRamseyStarTriangle 3 + 2 * 3 ^ 3 + 2 * 3 ^ 2 + 8 * 3 ≤ n ∧
      (∀ i, 1 ≤ ℓ i) ∧ (∀ i j : Fin 3, i ≤ j → ℓ j ≤ ℓ i) ∧
      (∑ i : Fin 3, ℓ i) + 1 = n ∧
      IsMonoTriangleFree (transitiveTournamentColoring n) := by
  dsimp only
  set n := 6 * 3 * constraintRamseyStarTriangle 3 + 2 * 3 ^ 3 + 2 * 3 ^ 2 + 8 * 3
  have hn_ge : 96 ≤ n := by omega
  refine ⟨le_rfl, Fintype.card_fin n, le_rfl, ?_, ?_, ?_,
    transitiveTournamentColoring_isMonoTriangleFree n⟩
  · intro i; fin_cases i; · simp; omega
    · simp
    · simp
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all <;> omega
  · simp [Fin.sum_univ_three]; omega

end NonVacuityWitnesses

end Papers.arxiv_2403_09082
