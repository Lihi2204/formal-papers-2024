module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Sivakumaran, K. Sankar, S. Prabhu,
   "Distance Antimagic Labeling of Zero-Divisor Graphs", arXiv:2407.08211,
   https://arxiv.org/abs/2407.08211v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_08211.Defs

/-!
# Distance Antimagic Labelings of Cartesian Products of Zero-Divisor Graphs

This module formalizes in Lean 4 under standard Lean axioms the Cartesian product distance antimagic
labeling theorems from Section 2 of V. Sivakumaran, K. Sankar, and S. Prabhu, *"Distance
Antimagic Labeling of Zero-Divisor Graphs"* (`arXiv:2407.08211`), together with a self-contained
proof that `P₂ □ Kₙ` admits a distance antimagic labeling for all `n ≥ 3`.

## Main declarations

* `Papers.arxiv_2407_08211.isADDistanceAntimagic_zmod_nine_join_zmod_four_boxProd_zmod_nine`:
  `(Γ(ℤ₉) + Γ(ℤ₄)) □ Γ(ℤ₉)` is `(8, 1)`-distance antimagic.
* `Papers.arxiv_2407_08211.admitsDAML_disjointUnion_zmod_nine_join_zmod_four_boxProd_zmod_nine`:
  `(m · Γ(ℤ₉) + Γ(ℤ₄)) □ Γ(ℤ₉)` admits a distance antimagic labeling for all `m ≥ 1`.
* `Papers.arxiv_2407_08211.admitsDAML_zeroDivisorGraph_zmod_six_boxProd_two_mul`:
  `Γ(ℤ₆) □ Γ(ℤ_{2m})` admits a distance antimagic labeling for every odd prime `m`.
* `Papers.arxiv_2407_08211.admitsDAML_pathGraph_two_boxProd_completeGraph`:
  `P₂ □ Kₙ` admits a distance antimagic labeling for all `n ≥ 3`.
* `Papers.arxiv_2407_08211.admitsDAML_zeroDivisorGraph_zmod_nine_boxProd_prime_sq`:
  `Γ(ℤ₉) □ Γ(ℤ_{m²})` admits a distance antimagic labeling for every prime `m > 3`.
* `Papers.arxiv_2407_08211.admitsDAML_zeroDivisorGraph_zmod_six_boxProd_prime_sq`:
  `Γ(ℤ₆) □ Γ(ℤ_{m²})` admits a distance antimagic labeling for every prime `m ≥ 3`.

## Source correspondence

* Section 2 (`dalzdg3.tex`, lines 264–330): `(8, 1)`-distance antimagic labeling for `m = 1`
  (`isADDistanceAntimagic_zmod_nine_join_zmod_four_boxProd_zmod_nine`) and general `m ≥ 1`
  distance antimagic labeling
  (`admitsDAML_disjointUnion_zmod_nine_join_zmod_four_boxProd_zmod_nine`).
* Section 2 (`dalzdg3.tex`, lines 332–394): `Γ(ℤ₆) □ Γ(ℤ_{2m})` for prime `m ≠ 2`
  (`admitsDAML_zeroDivisorGraph_zmod_six_boxProd_two_mul`).
* Section 2 (`dalzdg3.tex`, lines 396–409): direct formalization of `P₂ □ Kₙ` for `n ≥ 3`
  (`admitsDAML_pathGraph_two_boxProd_completeGraph`) and `Γ(ℤ₉) □ Γ(ℤ_{m²})` for prime `m > 3`
  (`admitsDAML_zeroDivisorGraph_zmod_nine_boxProd_prime_sq`).
* Section 2 (`dalzdg3.tex`, lines 411–456): `Γ(ℤ₆) □ Γ(ℤ_{m²})` for prime `m ≥ 3`
  (`admitsDAML_zeroDivisorGraph_zmod_six_boxProd_prime_sq`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_08211

/-! ### 1. Private Weight-Decomposition and Labeling Helpers -/

private lemma fin_two_eq (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

private lemma fin_three_eq (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp

private lemma admitsDAML_of_injective_bound {V : Type*} [Fintype V] (G : SimpleGraph V)
    {f : V → ℕ} (h1 : ∀ v, 1 ≤ f v) (hle : ∀ v, f v ≤ Fintype.card V)
    (hinj : Function.Injective f) (hw : Function.Injective (distanceWeight G f)) :
    AdmitsDAML G := by
  rw [admitsDAML_iff]
  refine ⟨f, isDistanceAntimagicLabeling_iff.mpr ⟨Finite.of_fintype V, ?_, hw⟩⟩
  rw [Nat.card_eq_fintype_card]
  have himg : Finset.univ.image f = Finset.Icc 1 (Fintype.card V) := by
    refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) ?_
    · rcases Finset.mem_image.mp hy with ⟨v, _, rfl⟩
      exact Finset.mem_Icc.mpr ⟨h1 v, hle v⟩
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Nat.card_Icc]
      omega
  refine ⟨fun v _ ↦ ⟨h1 v, hle v⟩, hinj.injOn, fun y hy ↦ ?_⟩
  have hy' : y ∈ Finset.univ.image f := himg ▸ Finset.mem_Icc.mpr hy
  rcases Finset.mem_image.mp hy' with ⟨v, _, rfl⟩
  exact ⟨v, Set.mem_univ v, rfl⟩

private lemma distanceWeight_boxProd {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) (f : V × W → ℕ) (a : V) (b : W) :
    distanceWeight (G □ H) f (a, b) =
      distanceWeight G (fun u ↦ f (u, b)) a + distanceWeight H (fun w ↦ f (a, w)) b := by
  rw [distanceWeight_def, SimpleGraph.neighborSet_boxProd]
  have hdisj : Disjoint (G.neighborSet a ×ˢ ({b} : Set W))
      (({a} : Set V) ×ˢ H.neighborSet b) := by
    refine Set.disjoint_left.mpr fun ⟨u, w⟩ ⟨hu, _⟩ ⟨ha, _⟩ ↦ ?_
    rw [Set.mem_singleton_iff] at ha
    subst ha
    exact G.loopless.irrefl u hu
  rw [finsum_mem_union hdisj (Set.toFinite _) (Set.toFinite _)]
  have hbij1 : Set.BijOn (fun u : V ↦ (u, b)) (G.neighborSet a)
      (G.neighborSet a ×ˢ ({b} : Set W)) := by
    refine ⟨fun u hu ↦ ⟨hu, Set.mem_singleton b⟩,
      fun u₁ _ u₂ _ h ↦ (Prod.ext_iff.mp h).1, ?_⟩
    rintro ⟨u, w⟩ ⟨hu, hw⟩
    rw [Set.mem_singleton_iff] at hw
    subst hw
    exact ⟨u, hu, rfl⟩
  have hbij2 : Set.BijOn (fun w : W ↦ (a, w)) (H.neighborSet b)
      (({a} : Set V) ×ˢ H.neighborSet b) := by
    refine ⟨fun w hw ↦ ⟨Set.mem_singleton a, hw⟩,
      fun w₁ _ w₂ _ h ↦ (Prod.ext_iff.mp h).2, ?_⟩
    rintro ⟨u, w⟩ ⟨hu, hw⟩
    rw [Set.mem_singleton_iff] at hu
    subst hu
    exact ⟨w, hw, rfl⟩
  rw [← finsum_mem_eq_of_bijOn (fun u : V ↦ (u, b)) hbij1 (fun _ _ ↦ rfl),
    ← finsum_mem_eq_of_bijOn (fun w : W ↦ (a, w)) hbij2 (fun _ _ ↦ rfl),
    distanceWeight_def, distanceWeight_def]

private lemma distanceWeight_join_inl {V W : Type*} [Finite V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (f : V ⊕ W → ℕ) (u : V) :
    distanceWeight (G.join H) f (Sum.inl u) =
      distanceWeight G (f ∘ Sum.inl) u + ∑ w : W, f (Sum.inr w) := by
  rw [distanceWeight_def, neighborSet_join_inl]
  have hdisj : Disjoint ((Sum.inl : V → V ⊕ W) '' G.neighborSet u)
      (Set.range (Sum.inr : W → V ⊕ W)) := by
    refine Set.disjoint_left.mpr ?_
    rintro x ⟨_, _, rfl⟩ ⟨_, h⟩
    cases h
  rw [finsum_mem_union hdisj (Set.toFinite _) (Set.toFinite _)]
  have hbij1 : Set.BijOn (Sum.inl : V → V ⊕ W) (G.neighborSet u)
      ((Sum.inl : V → V ⊕ W) '' G.neighborSet u) :=
    ⟨fun v hv ↦ ⟨v, hv, rfl⟩, Sum.inl_injective.injOn, by
      rintro x ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩⟩
  have hbij2 : Set.BijOn (Sum.inr : W → V ⊕ W) (Set.univ : Set W)
      (Set.range (Sum.inr : W → V ⊕ W)) := by
    refine ⟨fun w _ ↦ ⟨w, rfl⟩, Sum.inr_injective.injOn, ?_⟩
    rintro _ ⟨w, rfl⟩
    exact ⟨w, Set.mem_univ w, rfl⟩
  rw [← finsum_mem_eq_of_bijOn (Sum.inl : V → V ⊕ W) hbij1 (fun _ _ ↦ rfl),
    ← distanceWeight_def,
    ← finsum_mem_eq_of_bijOn (Sum.inr : W → V ⊕ W) hbij2 (fun _ _ ↦ rfl),
    finsum_mem_univ, finsum_eq_sum_of_fintype]
  rfl

private lemma distanceWeight_join_inr {V W : Type*} [Fintype V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) (f : V ⊕ W → ℕ) (w : W) :
    distanceWeight (G.join H) f (Sum.inr w) =
      (∑ u : V, f (Sum.inl u)) + distanceWeight H (f ∘ Sum.inr) w := by
  rw [distanceWeight_def, neighborSet_join_inr]
  have hdisj : Disjoint (Set.range (Sum.inl : V → V ⊕ W))
      ((Sum.inr : W → V ⊕ W) '' H.neighborSet w) := by
    refine Set.disjoint_left.mpr ?_
    rintro x ⟨_, rfl⟩ ⟨_, _, h⟩
    cases h
  rw [finsum_mem_union hdisj (Set.toFinite _) (Set.toFinite _)]
  have hbij1 : Set.BijOn (Sum.inl : V → V ⊕ W) (Set.univ : Set V)
      (Set.range (Sum.inl : V → V ⊕ W)) := by
    refine ⟨fun u _ ↦ ⟨u, rfl⟩, Sum.inl_injective.injOn, ?_⟩
    rintro _ ⟨u, rfl⟩
    exact ⟨u, Set.mem_univ u, rfl⟩
  have hbij2 : Set.BijOn (Sum.inr : W → V ⊕ W) (H.neighborSet w)
      ((Sum.inr : W → V ⊕ W) '' H.neighborSet w) :=
    ⟨fun y hy ↦ ⟨y, hy, rfl⟩, Sum.inr_injective.injOn, by
      rintro x ⟨y, hy, rfl⟩; exact ⟨y, hy, rfl⟩⟩
  rw [← finsum_mem_eq_of_bijOn (Sum.inl : V → V ⊕ W) hbij1 (fun _ _ ↦ rfl),
    finsum_mem_univ, finsum_eq_sum_of_fintype,
    ← finsum_mem_eq_of_bijOn (Sum.inr : W → V ⊕ W) hbij2 (fun _ _ ↦ rfl),
    ← distanceWeight_def]
  rfl

private lemma distanceWeight_disjointUnion {ι : Type*} {W : ι → Type*}
    (G : ∀ i, SimpleGraph (W i)) (f : (Σ i, W i) → ℕ) (i : ι) (u : W i) :
    distanceWeight (SimpleGraph.disjointUnion G) f ⟨i, u⟩ =
      distanceWeight (G i) (fun v ↦ f ⟨i, v⟩) u := by
  rw [distanceWeight_def, neighborSet_disjointUnion_mk, distanceWeight_def]
  refine (finsum_mem_eq_of_bijOn (Sigma.mk i) ?_ (fun _ _ ↦ rfl)).symm
  refine ⟨fun v hv ↦ ⟨v, hv, rfl⟩, sigma_mk_injective.injOn, ?_⟩
  rintro x ⟨v, hv, rfl⟩
  exact ⟨v, hv, rfl⟩

private lemma distanceWeight_completeGraph_add {V : Type*} [Fintype V]
    (f : V → ℕ) (v : V) :
    distanceWeight (SimpleGraph.completeGraph V) f v + f v = ∑ u : V, f u := by
  classical
  rw [distanceWeight_eq_sum_neighborFinset]
  have hN : (SimpleGraph.completeGraph V).neighborFinset v = Finset.univ.erase v := by
    ext u
    simp [and_comm]
  rw [hN]
  exact Finset.sum_erase_add Finset.univ f (Finset.mem_univ v)

private lemma distanceWeight_completeGraph_fin_two (f : Fin 2 → ℕ) (i : Fin 2) :
    distanceWeight (SimpleGraph.completeGraph (Fin 2)) f i =
      if i.val = 0 then f 1 else f 0 := by
  have h := distanceWeight_completeGraph_add f i
  rw [Fin.sum_univ_two] at h
  rcases fin_two_eq i with rfl | rfl <;> simp at h ⊢ <;> omega

private lemma distanceWeight_completeBipartiteGraph_inl {A B : Type*} [Fintype B]
    (f : A ⊕ B → ℕ) (a : A) :
    distanceWeight (completeBipartiteGraph A B) f (Sum.inl a) = ∑ b : B, f (Sum.inr b) := by
  rw [distanceWeight_def, neighborSet_completeBipartiteGraph_inl]
  have hbij : Set.BijOn (Sum.inr : B → A ⊕ B) (Set.univ : Set B)
      (Set.range (Sum.inr : B → A ⊕ B)) := by
    refine ⟨fun b _ ↦ ⟨b, rfl⟩, Sum.inr_injective.injOn, ?_⟩
    rintro _ ⟨b, rfl⟩
    exact ⟨b, Set.mem_univ b, rfl⟩
  rw [← finsum_mem_eq_of_bijOn (Sum.inr : B → A ⊕ B) hbij (fun _ _ ↦ rfl),
    finsum_mem_univ, finsum_eq_sum_of_fintype]

private lemma distanceWeight_completeBipartiteGraph_inr {A B : Type*} [Fintype A]
    (f : A ⊕ B → ℕ) (b : B) :
    distanceWeight (completeBipartiteGraph A B) f (Sum.inr b) = ∑ a : A, f (Sum.inl a) := by
  rw [distanceWeight_def, neighborSet_completeBipartiteGraph_inr]
  have hbij : Set.BijOn (Sum.inl : A → A ⊕ B) (Set.univ : Set A)
      (Set.range (Sum.inl : A → A ⊕ B)) := by
    refine ⟨fun a _ ↦ ⟨a, rfl⟩, Sum.inl_injective.injOn, ?_⟩
    rintro _ ⟨a, rfl⟩
    exact ⟨a, Set.mem_univ a, rfl⟩
  rw [← finsum_mem_eq_of_bijOn (Sum.inl : A → A ⊕ B) hbij (fun _ _ ↦ rfl),
    finsum_mem_univ, finsum_eq_sum_of_fintype]

private lemma distanceWeight_pathGraph_two (f : Fin 2 → ℕ) (i : Fin 2) :
    distanceWeight (SimpleGraph.pathGraph 2) f i = if i.val = 0 then f 1 else f 0 := by
  rw [SimpleGraph.pathGraph_two_eq_top]
  exact distanceWeight_completeGraph_fin_two f i

private lemma distanceWeight_pathGraph_three (f : Fin 3 → ℕ) (i : Fin 3) :
    distanceWeight (SimpleGraph.pathGraph 3) f i =
      if i.val = 0 then f 1 else if i.val = 1 then f 0 + f 2 else f 1 := by
  rw [distanceWeight_eq_sum_neighborFinset]
  rcases fin_three_eq i with rfl | rfl | rfl
  · have h : (SimpleGraph.pathGraph 3).neighborFinset 0 = {1} := by
      ext x; fin_cases x <;> simp [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj]
    rw [h, Finset.sum_singleton]; rfl
  · have h : (SimpleGraph.pathGraph 3).neighborFinset 1 = {0, 2} := by
      ext x; fin_cases x <;> simp [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj]
    rw [h, Finset.sum_pair (by decide)]; rfl
  · have h : (SimpleGraph.pathGraph 3).neighborFinset 2 = {1} := by
      ext x; fin_cases x <;> simp [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj]
    rw [h, Finset.sum_singleton]; rfl

private lemma two_mul_sum_fin_val : ∀ n : ℕ, 2 * ∑ k : Fin n, k.val = n * (n - 1)
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    rw [Fin.sum_univ_castSucc, Fin.val_last]
    have ih := two_mul_sum_fin_val (n + 1)
    simp only [Fin.val_castSucc] at *
    have hsub1 : n + 1 - 1 = n := rfl
    have hsub2 : n + 2 - 1 = n + 1 := rfl
    rw [hsub1] at ih
    rw [hsub2]
    linarith [show (n + 1) * n + 2 * (n + 1) = (n + 2) * (n + 1) by ring]

/-! ### 2. Theorem 2.8: `(m · Γ(ℤ₉) + Γ(ℤ₄)) □ Γ(ℤ₉)` -/

private def labelTwoEightOne (p : (Fin 2 ⊕ Fin 1) × Fin 2) : ℕ :=
  match p.1 with
  | Sum.inl b =>
    if p.2.val = 0 then (if b.val = 0 then 1 else 2)
    else (if b.val = 0 then 4 else 3)
  | Sum.inr _ => if p.2.val = 0 then 6 else 5

private def equivTwoEightOne : (Fin 2 ⊕ Fin 1) × Fin 2 ≃ Fin 6 where
  toFun p := ⟨labelTwoEightOne p - 1, by
    rcases p with ⟨b | u, a⟩
    · rcases fin_two_eq b with rfl | rfl <;> rcases fin_two_eq a with rfl | rfl <;> decide
    · fin_cases u; rcases fin_two_eq a with rfl | rfl <;> decide⟩
  invFun k :=
    match k with
    | 0 => (Sum.inl 0, 0)
    | 1 => (Sum.inl 1, 0)
    | 2 => (Sum.inl 1, 1)
    | 3 => (Sum.inl 0, 1)
    | 4 => (Sum.inr 0, 1)
    | 5 => (Sum.inr 0, 0)
  left_inv p := by
    rcases p with ⟨b | u, a⟩
    · rcases fin_two_eq b with rfl | rfl <;> rcases fin_two_eq a with rfl | rfl <;> rfl
    · fin_cases u; rcases fin_two_eq a with rfl | rfl <;> rfl
  right_inv k := by fin_cases k <;> rfl

private lemma labelTwoEightOne_eq (p : (Fin 2 ⊕ Fin 1) × Fin 2) :
    (equivTwoEightOne p).val + 1 = labelTwoEightOne p := by
  rcases p with ⟨b | u, a⟩
  · rcases fin_two_eq b with rfl | rfl <;> rcases fin_two_eq a with rfl | rfl <;> rfl
  · fin_cases u; rcases fin_two_eq a with rfl | rfl <;> rfl

private lemma distanceWeight_twoEightOne (p : (Fin 2 ⊕ Fin 1) × Fin 2) :
    distanceWeight
      (((SimpleGraph.completeGraph (Fin 2)).join (⊥ : SimpleGraph (Fin 1))) □
        (SimpleGraph.completeGraph (Fin 2)))
      labelTwoEightOne p =
      match p.1 with
      | Sum.inl b =>
        if p.2.val = 0 then (if b.val = 0 then 12 else 10)
        else (if b.val = 0 then 9 else 11)
      | Sum.inr _ => if p.2.val = 0 then 8 else 13 := by
  rw [distanceWeight_boxProd]
  rcases p with ⟨b | u, a⟩
  · rw [distanceWeight_join_inl, distanceWeight_completeGraph_fin_two,
      distanceWeight_completeGraph_fin_two, Fintype.sum_unique]
    rcases fin_two_eq b with rfl | rfl <;> rcases fin_two_eq a with rfl | rfl <;> decide
  · rw [distanceWeight_join_inr, distanceWeight_bot, add_zero, Fin.sum_univ_two,
      distanceWeight_completeGraph_fin_two]
    fin_cases u; rcases fin_two_eq a with rfl | rfl <;> decide

/-- The graph `(Γ(ℤ₉) + Γ(ℤ₄)) □ Γ(ℤ₉)` is `(8, 1)`-distance antimagic. -/
theorem isADDistanceAntimagic_zmod_nine_join_zmod_four_boxProd_zmod_nine :
    IsADDistanceAntimagic
      (((SimpleGraph.zeroDivisorGraph (ZMod 9)).join
        (SimpleGraph.zeroDivisorGraph (ZMod 4))) □
        (SimpleGraph.zeroDivisorGraph (ZMod 9))) 8 1 := by
  let φ := isoBoxProdCongr
    (SimpleGraph.Iso.joinCongr zeroDivisorGraphZModNineIso zeroDivisorGraphZModFourIso)
    zeroDivisorGraphZModNineIso
  refine (isADDistanceAntimagic_congr φ 8 1).mpr ?_
  let H₀ := ((SimpleGraph.completeGraph (Fin 2)).join (⊥ : SimpleGraph (Fin 1))) □
    (SimpleGraph.completeGraph (Fin 2))
  change IsADDistanceAntimagic H₀ 8 1
  have hcongr : ∀ p, distanceWeight H₀ (fun v ↦ (equivTwoEightOne v).val + 1) p =
      distanceWeight H₀ labelTwoEightOne p :=
    fun p ↦ distanceWeight_congr_on fun v _ ↦ labelTwoEightOne_eq v
  refine isADDistanceAntimagic_of_equiv_fin H₀ equivTwoEightOne ?_ ?_
  · intro u v huv
    rw [hcongr u, hcongr v, distanceWeight_twoEightOne u, distanceWeight_twoEightOne v] at huv
    rcases u with ⟨b₁ | u₁, a₁⟩ <;> rcases v with ⟨b₂ | u₂, a₂⟩
    · rcases fin_two_eq b₁ with rfl | rfl <;> rcases fin_two_eq a₁ with rfl | rfl <;>
        rcases fin_two_eq b₂ with rfl | rfl <;> rcases fin_two_eq a₂ with rfl | rfl <;>
        simp_all
    · rcases fin_two_eq b₁ with rfl | rfl <;> rcases fin_two_eq a₁ with rfl | rfl <;>
        (fin_cases u₂; rcases fin_two_eq a₂ with rfl | rfl <;> simp_all)
    · fin_cases u₁; rcases fin_two_eq a₁ with rfl | rfl <;>
        rcases fin_two_eq b₂ with rfl | rfl <;> rcases fin_two_eq a₂ with rfl | rfl <;>
        simp_all
    · fin_cases u₁; fin_cases u₂
      rcases fin_two_eq a₁ with rfl | rfl <;> rcases fin_two_eq a₂ with rfl | rfl <;> simp_all
  · ext w
    simp only [Set.mem_range, Set.mem_image, Set.mem_Iio, mul_one]
    constructor
    · rintro ⟨p, rfl⟩
      rw [hcongr p, distanceWeight_twoEightOne p]
      rcases p with ⟨b | u, a⟩
      · rcases fin_two_eq b with rfl | rfl <;> rcases fin_two_eq a with rfl | rfl
        · exact ⟨4, by omega, by decide⟩
        · exact ⟨1, by omega, by decide⟩
        · exact ⟨2, by omega, by decide⟩
        · exact ⟨3, by omega, by decide⟩
      · fin_cases u; rcases fin_two_eq a with rfl | rfl
        · exact ⟨0, by omega, by decide⟩
        · exact ⟨5, by omega, by decide⟩
    · rintro ⟨i, hi, rfl⟩
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
        rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨(Sum.inr 0, 0), by rw [hcongr, distanceWeight_twoEightOne]; decide⟩
      · exact ⟨(Sum.inl 0, 1), by rw [hcongr, distanceWeight_twoEightOne]; decide⟩
      · exact ⟨(Sum.inl 1, 0), by rw [hcongr, distanceWeight_twoEightOne]; decide⟩
      · exact ⟨(Sum.inl 1, 1), by rw [hcongr, distanceWeight_twoEightOne]; decide⟩
      · exact ⟨(Sum.inl 0, 0), by rw [hcongr, distanceWeight_twoEightOne]; decide⟩
      · exact ⟨(Sum.inr 0, 1), by rw [hcongr, distanceWeight_twoEightOne]; decide⟩

private def labelTwoEight (m : ℕ) (p : ((Σ _ : Fin m, Fin 2) ⊕ Fin 1) × Fin 2) : ℕ :=
  match p.1 with
  | Sum.inl ⟨j, b⟩ =>
    if p.2.val = 0 then (if b.val = 0 then j.val + 1 else 4 * m - j.val)
    else (if b.val = 0 then 2 * m - j.val else 2 * m + 1 + j.val)
  | Sum.inr _ => if p.2.val = 0 then 4 * m + 1 else 4 * m + 2

private lemma distanceWeight_twoEight (m : ℕ)
    (p : ((Σ _ : Fin m, Fin 2) ⊕ Fin 1) × Fin 2) :
    distanceWeight
      (((SimpleGraph.disjointUnion fun _ : Fin m ↦ SimpleGraph.completeGraph (Fin 2)).join
        (⊥ : SimpleGraph (Fin 1))) □ (SimpleGraph.completeGraph (Fin 2)))
      (labelTwoEight m) p =
      match p.1 with
      | Sum.inl ⟨j, b⟩ =>
        if p.2.val = 0 then
          (if b.val = 0 then 10 * m + 1 - 2 * j.val else 6 * m + 3 + 2 * j.val)
        else (if b.val = 0 then 6 * m + 4 + 2 * j.val else 10 * m + 2 - 2 * j.val)
      | Sum.inr _ =>
        if p.2.val = 0 then 4 * m ^ 2 + 5 * m + 2 else 4 * m ^ 2 + 5 * m + 1 := by
  rw [distanceWeight_boxProd]
  rcases p with ⟨⟨j, b⟩ | u, a⟩
  · rw [distanceWeight_join_inl, distanceWeight_disjointUnion,
      distanceWeight_completeGraph_fin_two, distanceWeight_completeGraph_fin_two,
      Fintype.sum_unique]
    have hj : j.val < m := j.isLt
    rcases fin_two_eq b with rfl | rfl <;> rcases fin_two_eq a with rfl | rfl <;>
      simp [labelTwoEight] <;> omega
  · rw [distanceWeight_join_inr, distanceWeight_bot, add_zero, Fintype.sum_sigma,
      distanceWeight_completeGraph_fin_two]
    have hsum0 : ∑ j : Fin m, (labelTwoEight m (Sum.inl ⟨j, 0⟩, 0) +
        labelTwoEight m (Sum.inl ⟨j, 1⟩, 0)) = 4 * m ^ 2 + m := by
      have hconst : ∀ j : Fin m, labelTwoEight m (Sum.inl ⟨j, 0⟩, 0) +
          labelTwoEight m (Sum.inl ⟨j, 1⟩, 0) = 4 * m + 1 := fun j ↦ by
        have hj : j.val < m := j.isLt
        simp [labelTwoEight]; omega
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      ring
    have hsum1 : ∑ j : Fin m, (labelTwoEight m (Sum.inl ⟨j, 0⟩, 1) +
        labelTwoEight m (Sum.inl ⟨j, 1⟩, 1)) = 4 * m ^ 2 + m := by
      have hconst : ∀ j : Fin m, labelTwoEight m (Sum.inl ⟨j, 0⟩, 1) +
          labelTwoEight m (Sum.inl ⟨j, 1⟩, 1) = 4 * m + 1 := fun j ↦ by
        have hj : j.val < m := j.isLt
        simp [labelTwoEight]; omega
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      ring
    have hinr0 : labelTwoEight m (Sum.inr u, 0) = 4 * m + 1 := by simp [labelTwoEight]
    have hinr1 : labelTwoEight m (Sum.inr u, 1) = 4 * m + 2 := by simp [labelTwoEight]
    rcases fin_two_eq a with rfl | rfl
    · simp only [Fin.val_zero, ↓reduceIte]
      simp_rw [Fin.sum_univ_two]
      rw [hsum0, hinr1]
      ring
    · simp only [Fin.val_one, Nat.one_ne_zero, ↓reduceIte]
      simp_rw [Fin.sum_univ_two]
      rw [hsum1, hinr0]
      ring

/-- For every `m ≥ 1`, `(m · Γ(ℤ₉) + Γ(ℤ₄)) □ Γ(ℤ₉)` admits a distance antimagic labeling. -/
theorem admitsDAML_disjointUnion_zmod_nine_join_zmod_four_boxProd_zmod_nine
    {m : ℕ} (hm : 1 ≤ m) :
    AdmitsDAML
      (((SimpleGraph.disjointUnion fun _ : Fin m ↦
          SimpleGraph.zeroDivisorGraph (ZMod 9)).join
        (SimpleGraph.zeroDivisorGraph (ZMod 4))) □
        (SimpleGraph.zeroDivisorGraph (ZMod 9))) := by
  rcases eq_or_lt_of_le hm with rfl | hm1
  · let φ := isoBoxProdCongr
      (SimpleGraph.Iso.joinCongr
        (disjointUnionUniqueIso (ι := Fin 1) (SimpleGraph.zeroDivisorGraph (ZMod 9)))
        (SimpleGraph.Iso.refl (G := SimpleGraph.zeroDivisorGraph (ZMod 4))))
      (SimpleGraph.Iso.refl (G := SimpleGraph.zeroDivisorGraph (ZMod 9)))
    exact (admitsDAML_congr φ).mpr
      isADDistanceAntimagic_zmod_nine_join_zmod_four_boxProd_zmod_nine.admitsDAML
  · have hm2 : 2 ≤ m := hm1
    let φ := isoBoxProdCongr
      (SimpleGraph.Iso.joinCongr
        (isoDisjointUnionCongr fun _ : Fin m ↦ zeroDivisorGraphZModNineIso)
        zeroDivisorGraphZModFourIso)
      zeroDivisorGraphZModNineIso
    refine (admitsDAML_congr φ).mpr ?_
    refine admitsDAML_of_injective_bound _ (f := labelTwoEight m) ?_ ?_ ?_ ?_
    · rintro ⟨⟨j, b⟩ | u, a⟩
      · rcases fin_two_eq b with rfl | rfl <;> rcases fin_two_eq a with rfl | rfl <;>
          simp [labelTwoEight] <;> omega
      · rcases fin_two_eq a with rfl | rfl <;> simp [labelTwoEight]
    · have hcard : Fintype.card (((Σ _ : Fin m, Fin 2) ⊕ Fin 1) × Fin 2) = 4 * m + 2 := by
        simp; ring
      rw [hcard]
      rintro ⟨⟨j, b⟩ | u, a⟩
      · have hj : j.val < m := j.isLt
        rcases fin_two_eq b with rfl | rfl <;> rcases fin_two_eq a with rfl | rfl <;>
          simp [labelTwoEight] <;> omega
      · rcases fin_two_eq a with rfl | rfl <;> simp [labelTwoEight]
    · rintro ⟨⟨j₁, b₁⟩ | u₁, a₁⟩ ⟨⟨j₂, b₂⟩ | u₂, a₂⟩ h
      · have hj₁ : j₁.val < m := j₁.isLt
        have hj₂ : j₂.val < m := j₂.isLt
        rcases fin_two_eq b₁ with rfl | rfl <;> rcases fin_two_eq a₁ with rfl | rfl <;>
          rcases fin_two_eq b₂ with rfl | rfl <;> rcases fin_two_eq a₂ with rfl | rfl <;>
          simp [labelTwoEight] at h <;>
          first | omega | (have hj : j₁ = j₂ := Fin.ext (by omega); subst hj; rfl)
      · have hj₁ : j₁.val < m := j₁.isLt
        rcases fin_two_eq b₁ with rfl | rfl <;> rcases fin_two_eq a₁ with rfl | rfl <;>
          rcases fin_two_eq a₂ with rfl | rfl <;> simp [labelTwoEight] at h <;> omega
      · have hj₂ : j₂.val < m := j₂.isLt
        rcases fin_two_eq a₁ with rfl | rfl <;> rcases fin_two_eq b₂ with rfl | rfl <;>
          rcases fin_two_eq a₂ with rfl | rfl <;> simp [labelTwoEight] at h <;> omega
      · fin_cases u₁; fin_cases u₂
        rcases fin_two_eq a₁ with rfl | rfl <;> rcases fin_two_eq a₂ with rfl | rfl <;>
          simp [labelTwoEight] at h <;> rfl
    · have hsq : 8 * m ≤ 4 * m ^ 2 := by nlinarith
      rintro ⟨⟨j₁, b₁⟩ | u₁, a₁⟩ ⟨⟨j₂, b₂⟩ | u₂, a₂⟩ h
      · rw [distanceWeight_twoEight, distanceWeight_twoEight] at h
        have hj₁ : j₁.val < m := j₁.isLt
        have hj₂ : j₂.val < m := j₂.isLt
        rcases fin_two_eq b₁ with rfl | rfl <;> rcases fin_two_eq a₁ with rfl | rfl <;>
          rcases fin_two_eq b₂ with rfl | rfl <;> rcases fin_two_eq a₂ with rfl | rfl <;>
          simp at h <;>
          first | omega | (have hj : j₁ = j₂ := Fin.ext (by omega); subst hj; rfl)
      · rw [distanceWeight_twoEight, distanceWeight_twoEight] at h
        have hj₁ : j₁.val < m := j₁.isLt
        rcases fin_two_eq b₁ with rfl | rfl <;> rcases fin_two_eq a₁ with rfl | rfl <;>
          rcases fin_two_eq a₂ with rfl | rfl <;> simp at h <;> omega
      · rw [distanceWeight_twoEight, distanceWeight_twoEight] at h
        have hj₂ : j₂.val < m := j₂.isLt
        rcases fin_two_eq a₁ with rfl | rfl <;> rcases fin_two_eq b₂ with rfl | rfl <;>
          rcases fin_two_eq a₂ with rfl | rfl <;> simp at h <;> omega
      · rw [distanceWeight_twoEight, distanceWeight_twoEight] at h
        fin_cases u₁; fin_cases u₂
        rcases fin_two_eq a₁ with rfl | rfl <;> rcases fin_two_eq a₂ with rfl | rfl <;>
          simp at h <;> rfl

/-! ### 3. Theorem 2.9: `Γ(ℤ₆) □ Γ(ℤ_{2m})` for Odd Prime `m` -/

private def labelTwoNineThree (p : Fin 3 × Fin 3) : ℕ :=
  if p.1.val = 0 then (if p.2.val = 0 then 7 else if p.2.val = 1 then 1 else 4)
  else if p.1.val = 1 then (if p.2.val = 0 then 2 else if p.2.val = 1 then 8 else 5)
  else (if p.2.val = 0 then 9 else if p.2.val = 1 then 3 else 6)

private lemma distanceWeight_twoNineThree (p : Fin 3 × Fin 3) :
    distanceWeight (SimpleGraph.pathGraph 3 □ SimpleGraph.pathGraph 3) labelTwoNineThree p =
      if p.1.val = 0 then (if p.2.val = 0 then 3 else if p.2.val = 1 then 19 else 6)
      else if p.1.val = 1 then (if p.2.val = 0 then 24 else if p.2.val = 1 then 11 else 18)
      else (if p.2.val = 0 then 5 else if p.2.val = 1 then 23 else 8) := by
  rcases p with ⟨i, j⟩
  rw [distanceWeight_boxProd, distanceWeight_pathGraph_three, distanceWeight_pathGraph_three]
  rcases fin_three_eq i with rfl | rfl | rfl <;>
    rcases fin_three_eq j with rfl | rfl | rfl <;> decide

private def labelTwoNine (m : ℕ) (p : Fin 3 × (Fin (m - 1) ⊕ Fin 1)) : ℕ :=
  match p.2 with
  | Sum.inl k =>
    if p.1.val = 0 then m - k.val
    else if p.1.val = 1 then 2 * m + 1 + k.val
    else 2 * m - k.val
  | Sum.inr _ =>
    if p.1.val = 0 then 1
    else if p.1.val = 1 then 3 * m
    else m + 1

private lemma two_mul_distanceWeight_twoNine_inl {m : ℕ} (hm : 5 ≤ m) (i : Fin 3)
    (k : Fin (m - 1)) :
    (i = 0 → 2 * distanceWeight
      (SimpleGraph.pathGraph 3 □ completeBipartiteGraph (Fin (m - 1)) (Fin 1))
      (labelTwoNine m) (i, Sum.inl k) = 4 * m + 4 + 2 * k.val) ∧
    (i = 1 → 2 * distanceWeight
      (SimpleGraph.pathGraph 3 □ completeBipartiteGraph (Fin (m - 1)) (Fin 1))
      (labelTwoNine m) (i, Sum.inl k) + 4 * k.val = 12 * m) ∧
    (i = 2 → 2 * distanceWeight
      (SimpleGraph.pathGraph 3 □ completeBipartiteGraph (Fin (m - 1)) (Fin 1))
      (labelTwoNine m) (i, Sum.inl k) = 6 * m + 4 + 2 * k.val) := by
  rw [distanceWeight_boxProd, distanceWeight_pathGraph_three,
    distanceWeight_completeBipartiteGraph_inl, Fintype.sum_unique]
  have hk : k.val + 1 < m := by have := k.isLt; omega
  rcases fin_three_eq i with rfl | rfl | rfl <;>
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    simp [labelTwoNine] at h ⊢ <;> omega

private lemma two_mul_distanceWeight_twoNine_inr {m : ℕ} (hm : 5 ≤ m) (i : Fin 3) (u : Fin 1) :
    (i = 0 → 2 * distanceWeight
      (SimpleGraph.pathGraph 3 □ completeBipartiteGraph (Fin (m - 1)) (Fin 1))
      (labelTwoNine m) (i, Sum.inr u) + 2 = m ^ 2 + 7 * m) ∧
    (i = 1 → 2 * distanceWeight
      (SimpleGraph.pathGraph 3 □ completeBipartiteGraph (Fin (m - 1)) (Fin 1))
      (labelTwoNine m) (i, Sum.inr u) + 3 * m = 5 * m ^ 2 + 4) ∧
    (i = 2 → 2 * distanceWeight
      (SimpleGraph.pathGraph 3 □ completeBipartiteGraph (Fin (m - 1)) (Fin 1))
      (labelTwoNine m) (i, Sum.inr u) + 2 = 3 * m ^ 2 + 5 * m) := by
  rw [distanceWeight_boxProd, distanceWeight_pathGraph_three,
    distanceWeight_completeBipartiteGraph_inr]
  have hs := two_mul_sum_fin_val (m - 1)
  have hsub1 : m - 1 - 1 + 1 = m - 1 := by omega
  have hsub2 : m - 1 + 1 = m := by omega
  have h0 : 2 * ∑ k : Fin (m - 1), (m - k.val) + 2 = m ^ 2 + m := by
    have hadd : ∑ k : Fin (m - 1), (m - k.val) + ∑ k : Fin (m - 1), k.val = (m - 1) * m := by
      rw [← Finset.sum_add_distrib]
      have hcon : ∀ k : Fin (m - 1), m - k.val + k.val = m := fun k ↦ by
        have := k.isLt; omega
      simp_rw [hcon, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    nlinarith [hsub1, hsub2]
  have h1 : 2 * ∑ k : Fin (m - 1), (2 * m + 1 + k.val) + 5 * m = 5 * m ^ 2 := by
    have hsplit : ∑ k : Fin (m - 1), (2 * m + 1 + k.val) =
        (m - 1) * (2 * m + 1) + ∑ k : Fin (m - 1), k.val := by
      simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
      ring
    rw [hsplit]
    nlinarith [hsub1, hsub2]
  have h2 : 2 * ∑ k : Fin (m - 1), (2 * m - k.val) + m + 2 = 3 * m ^ 2 := by
    have hadd : ∑ k : Fin (m - 1), (2 * m - k.val) + ∑ k : Fin (m - 1), k.val =
        (m - 1) * (2 * m) := by
      rw [← Finset.sum_add_distrib]
      have hcon : ∀ k : Fin (m - 1), 2 * m - k.val + k.val = 2 * m := fun k ↦ by
        have := k.isLt; omega
      simp_rw [hcon, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    nlinarith [hsub1, hsub2]
  rcases fin_three_eq i with rfl | rfl | rfl <;>
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    simp [labelTwoNine] at h ⊢ <;> linarith

private lemma twoNine_inl_ne_inr {m : ℕ} (hm : 5 ≤ m) (i₁ : Fin 3) (k₁ : Fin (m - 1))
    (i₂ : Fin 3) :
    distanceWeight
      (SimpleGraph.pathGraph 3 □ completeBipartiteGraph (Fin (m - 1)) (Fin 1))
      (labelTwoNine m) (i₁, Sum.inl k₁) ≠
    distanceWeight
      (SimpleGraph.pathGraph 3 □ completeBipartiteGraph (Fin (m - 1)) (Fin 1))
      (labelTwoNine m) (i₂, Sum.inr 0) := by
  intro hw
  have h2 := congrArg (2 * ·) hw
  obtain ⟨h10, h11, h12⟩ := two_mul_distanceWeight_twoNine_inl hm i₁ k₁
  obtain ⟨h20, h21, h22⟩ := two_mul_distanceWeight_twoNine_inr hm i₂ 0
  have hk₁ : k₁.val + 1 < m := by have := k₁.isLt; omega
  rcases fin_three_eq i₁ with rfl | rfl | rfl <;> rcases fin_three_eq i₂ with rfl | rfl | rfl
  · have := h10 rfl; have := h20 rfl; nlinarith
  · have := h10 rfl; have := h21 rfl; nlinarith
  · have := h10 rfl; have := h22 rfl; nlinarith
  · have := h11 rfl; have := h20 rfl
    rcases eq_or_lt_of_le hm with rfl | hm6
    · omega
    · nlinarith
  · have := h11 rfl; have := h21 rfl; nlinarith
  · have := h11 rfl; have := h22 rfl; nlinarith
  · have := h12 rfl; have := h20 rfl; nlinarith
  · have := h12 rfl; have := h21 rfl; nlinarith
  · have := h12 rfl; have := h22 rfl; nlinarith

/-- For every odd prime `m`, `Γ(ℤ₆) □ Γ(ℤ_{2m})` admits a distance antimagic labeling. -/
theorem admitsDAML_zeroDivisorGraph_zmod_six_boxProd_two_mul
    {m : ℕ} (hm : m.Prime) (hm2 : m ≠ 2) :
    AdmitsDAML
      ((SimpleGraph.zeroDivisorGraph (ZMod 6)) □
        (SimpleGraph.zeroDivisorGraph (ZMod (2 * m)))) := by
  have hm3 : 3 ≤ m := by
    have := hm.two_le
    omega
  rcases eq_or_lt_of_le hm3 with rfl | hmgt
  · let φ := isoBoxProdCongr zeroDivisorGraphZModSixIso zeroDivisorGraphZModSixIso
    refine (admitsDAML_congr φ).mpr ?_
    refine admitsDAML_of_injective_bound _ (f := labelTwoNineThree) ?_ ?_ ?_ ?_
    · rintro ⟨i, j⟩
      rcases fin_three_eq i with rfl | rfl | rfl <;>
        rcases fin_three_eq j with rfl | rfl | rfl <;> decide
    · rintro ⟨i, j⟩
      have hcard : Fintype.card (Fin 3 × Fin 3) = 9 := by decide
      rw [hcard]
      rcases fin_three_eq i with rfl | rfl | rfl <;>
        rcases fin_three_eq j with rfl | rfl | rfl <;> decide
    · rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
      rcases fin_three_eq i₁ with rfl | rfl | rfl <;>
        rcases fin_three_eq j₁ with rfl | rfl | rfl <;>
        rcases fin_three_eq i₂ with rfl | rfl | rfl <;>
        rcases fin_three_eq j₂ with rfl | rfl | rfl <;> simp_all [labelTwoNineThree]
    · rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
      rw [distanceWeight_twoNineThree, distanceWeight_twoNineThree] at h
      rcases fin_three_eq i₁ with rfl | rfl | rfl <;>
        rcases fin_three_eq j₁ with rfl | rfl | rfl <;>
        rcases fin_three_eq i₂ with rfl | rfl | rfl <;>
        rcases fin_three_eq j₂ with rfl | rfl | rfl <;> simp_all
  · have hm4 : m ≠ 4 := fun h4 ↦ by subst h4; exact (by decide : ¬ Nat.Prime 4) hm
    have hm5 : 5 ≤ m := by omega
    let φ := isoBoxProdCongr zeroDivisorGraphZModSixIso
      (SimpleGraph.zeroDivisorGraphSemiprimeIso Nat.prime_two hm hm2.symm)
    refine (admitsDAML_congr φ).mpr ?_
    change AdmitsDAML (SimpleGraph.pathGraph 3 □ completeBipartiteGraph (Fin (m - 1)) (Fin 1))
    refine admitsDAML_of_injective_bound _ (f := labelTwoNine m) ?_ ?_ ?_ ?_
    · rintro ⟨i, k | u⟩
      · have hk : k.val + 1 < m := by have := k.isLt; omega
        rcases fin_three_eq i with rfl | rfl | rfl <;> simp [labelTwoNine] <;> omega
      · rcases fin_three_eq i with rfl | rfl | rfl <;> simp [labelTwoNine]; omega
    · have hcard : Fintype.card (Fin 3 × (Fin (m - 1) ⊕ Fin 1)) = 3 * m := by
        simp; omega
      rw [hcard]
      rintro ⟨i, k | u⟩
      · have hk : k.val + 1 < m := by have := k.isLt; omega
        rcases fin_three_eq i with rfl | rfl | rfl <;> simp [labelTwoNine] <;> omega
      · rcases fin_three_eq i with rfl | rfl | rfl <;> simp [labelTwoNine] <;> omega
    · rintro ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ h
      rcases x₁ with k₁ | u₁ <;> rcases x₂ with k₂ | u₂
      · have hk₁ : k₁.val + 1 < m := by have := k₁.isLt; omega
        have hk₂ : k₂.val + 1 < m := by have := k₂.isLt; omega
        rcases fin_three_eq i₁ with rfl | rfl | rfl <;>
          rcases fin_three_eq i₂ with rfl | rfl | rfl <;>
          simp [labelTwoNine] at h <;>
          first | omega | (have hk : k₁ = k₂ := Fin.ext (by omega); subst hk; rfl)
      · have hk₁ : k₁.val + 1 < m := by have := k₁.isLt; omega
        rcases fin_three_eq i₁ with rfl | rfl | rfl <;>
          rcases fin_three_eq i₂ with rfl | rfl | rfl <;>
          simp [labelTwoNine] at h <;> omega
      · have hk₂ : k₂.val + 1 < m := by have := k₂.isLt; omega
        rcases fin_three_eq i₁ with rfl | rfl | rfl <;>
          rcases fin_three_eq i₂ with rfl | rfl | rfl <;>
          simp [labelTwoNine] at h <;> omega
      · obtain rfl := Fin.eq_zero u₁; obtain rfl := Fin.eq_zero u₂
        rcases fin_three_eq i₁ with rfl | rfl | rfl <;>
          rcases fin_three_eq i₂ with rfl | rfl | rfl <;>
          simp [labelTwoNine] at h <;> first | rfl | omega
    · rintro ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ hw
      have h2 := congrArg (2 * ·) hw
      rcases x₁ with k₁ | u₁ <;> rcases x₂ with k₂ | u₂
      · obtain ⟨h10, h11, h12⟩ := two_mul_distanceWeight_twoNine_inl hm5 i₁ k₁
        obtain ⟨h20, h21, h22⟩ := two_mul_distanceWeight_twoNine_inl hm5 i₂ k₂
        have hk₁ : k₁.val + 1 < m := by have := k₁.isLt; omega
        have hk₂ : k₂.val + 1 < m := by have := k₂.isLt; omega
        rcases fin_three_eq i₁ with rfl | rfl | rfl <;>
          rcases fin_three_eq i₂ with rfl | rfl | rfl
        · have := h10 rfl; have := h20 rfl
          have hk : k₁ = k₂ := Fin.ext (by omega); subst hk; rfl
        · have := h10 rfl; have := h21 rfl; omega
        · have := h10 rfl; have := h22 rfl; omega
        · have := h11 rfl; have := h20 rfl; omega
        · have := h11 rfl; have := h21 rfl
          have hk : k₁ = k₂ := Fin.ext (by omega); subst hk; rfl
        · have := h11 rfl; have := h22 rfl; omega
        · have := h12 rfl; have := h20 rfl; omega
        · have := h12 rfl; have := h21 rfl; omega
        · have := h12 rfl; have := h22 rfl
          have hk : k₁ = k₂ := Fin.ext (by omega); subst hk; rfl
      · obtain rfl := Fin.eq_zero u₂
        exact absurd hw (twoNine_inl_ne_inr hm5 i₁ k₁ i₂)
      · obtain rfl := Fin.eq_zero u₁
        exact absurd hw.symm (twoNine_inl_ne_inr hm5 i₂ k₂ i₁)
      · obtain rfl := Fin.eq_zero u₁; obtain rfl := Fin.eq_zero u₂
        obtain ⟨h10, h11, h12⟩ := two_mul_distanceWeight_twoNine_inr hm5 i₁ 0
        obtain ⟨h20, h21, h22⟩ := two_mul_distanceWeight_twoNine_inr hm5 i₂ 0
        rcases fin_three_eq i₁ with rfl | rfl | rfl <;>
          rcases fin_three_eq i₂ with rfl | rfl | rfl
        · rfl
        · have := h10 rfl; have := h21 rfl; nlinarith
        · have := h10 rfl; have := h22 rfl; nlinarith
        · have := h11 rfl; have := h20 rfl; nlinarith
        · rfl
        · have := h11 rfl; have := h22 rfl; nlinarith
        · have := h12 rfl; have := h20 rfl; nlinarith
        · have := h12 rfl; have := h21 rfl; nlinarith
        · rfl

/-! ### 4. Distance Antimagic Labeling of `P₂ □ Kₙ` (`n ≥ 3`) and `Γ(ℤ₉) □ Γ(ℤ_{m²})` -/

private def labelPathTwoComplete (n : ℕ) (p : Fin 2 × Fin n) : ℕ :=
  if p.1.val = 0 then p.2.val + 1 else 2 * n - p.2.val

private lemma two_mul_distanceWeight_pathTwoComplete {n : ℕ} (hn : 3 ≤ n)
    (i : Fin 2) (k : Fin n) :
    (i = 0 → 2 * distanceWeight
      ((SimpleGraph.pathGraph 2) □ (SimpleGraph.completeGraph (Fin n)))
      (labelPathTwoComplete n) (i, k) + 2 + 4 * k.val = n ^ 2 + 5 * n) ∧
    (i = 1 → 2 * distanceWeight
      ((SimpleGraph.pathGraph 2) □ (SimpleGraph.completeGraph (Fin n)))
      (labelPathTwoComplete n) (i, k) + 3 * n = 3 * n ^ 2 + 2 + 4 * k.val) := by
  rw [distanceWeight_boxProd, distanceWeight_pathGraph_two]
  have hk : k.val < n := k.isLt
  have hadd := distanceWeight_completeGraph_add (fun j ↦ labelPathTwoComplete n (i, j)) k
  have hs := two_mul_sum_fin_val n
  have hsub1 : n - 1 + 1 = n := by omega
  have h0 : 2 * ∑ j : Fin n, (j.val + 1) = n ^ 2 + n := by
    have hsplit : ∑ j : Fin n, (j.val + 1) = (∑ j : Fin n, j.val) + n := by
      simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one]
    rw [hsplit]
    nlinarith [hsub1]
  have h1 : 2 * ∑ j : Fin n, (2 * n - j.val) = 3 * n ^ 2 + n := by
    have haddj : ∑ j : Fin n, (2 * n - j.val) + ∑ j : Fin n, j.val = 2 * n ^ 2 := by
      rw [← Finset.sum_add_distrib]
      have hcon : ∀ j : Fin n, 2 * n - j.val + j.val = 2 * n := fun j ↦ by
        have := j.isLt; omega
      simp_rw [hcon, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      ring
    nlinarith [hsub1]
  rcases fin_two_eq i with rfl | rfl <;> refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    simp [labelPathTwoComplete] at h hadd ⊢ <;> omega

/-- For all `n ≥ 3`, the Cartesian product `P₂ □ Kₙ` admits a distance antimagic labeling. -/
theorem admitsDAML_pathGraph_two_boxProd_completeGraph {n : ℕ} (hn : 3 ≤ n) :
    AdmitsDAML ((SimpleGraph.pathGraph 2) □ (SimpleGraph.completeGraph (Fin n))) := by
  refine admitsDAML_of_injective_bound _ (f := labelPathTwoComplete n) ?_ ?_ ?_ ?_
  · rintro ⟨i, k⟩
    have hk : k.val < n := k.isLt
    rcases fin_two_eq i with rfl | rfl <;> simp [labelPathTwoComplete]; omega
  · rintro ⟨i, k⟩
    have hcard : Fintype.card (Fin 2 × Fin n) = 2 * n := by simp
    rw [hcard]
    have hk : k.val < n := k.isLt
    rcases fin_two_eq i with rfl | rfl <;> simp [labelPathTwoComplete]; omega
  · rintro ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ h
    have hk₁ : k₁.val < n := k₁.isLt
    have hk₂ : k₂.val < n := k₂.isLt
    rcases fin_two_eq i₁ with rfl | rfl <;> rcases fin_two_eq i₂ with rfl | rfl <;>
      simp [labelPathTwoComplete] at h <;>
      first | omega | (have hk : k₁ = k₂ := Fin.ext (by omega); subst hk; rfl)
  · rintro ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ hw
    have h2 := congrArg (2 * ·) hw
    obtain ⟨h10, h11⟩ := two_mul_distanceWeight_pathTwoComplete hn i₁ k₁
    obtain ⟨h20, h21⟩ := two_mul_distanceWeight_pathTwoComplete hn i₂ k₂
    have hk₁ : k₁.val < n := k₁.isLt
    have hk₂ : k₂.val < n := k₂.isLt
    rcases fin_two_eq i₁ with rfl | rfl <;> rcases fin_two_eq i₂ with rfl | rfl
    · have := h10 rfl; have := h20 rfl
      have hk : k₁ = k₂ := Fin.ext (by omega); subst hk; rfl
    · have := h10 rfl; have := h21 rfl
      rcases eq_or_lt_of_le hn with rfl | hn4
      · omega
      · nlinarith
    · have := h11 rfl; have := h20 rfl
      rcases eq_or_lt_of_le hn with rfl | hn4
      · omega
      · nlinarith
    · have := h11 rfl; have := h21 rfl
      have hk : k₁ = k₂ := Fin.ext (by omega); subst hk; rfl

/-- For every prime `m > 3`, `Γ(ℤ₉) □ Γ(ℤ_{m²})` admits a distance antimagic labeling. -/
theorem admitsDAML_zeroDivisorGraph_zmod_nine_boxProd_prime_sq
    {m : ℕ} (hm : m.Prime) (hm3 : 3 < m) :
    AdmitsDAML
      ((SimpleGraph.zeroDivisorGraph (ZMod 9)) □
        (SimpleGraph.zeroDivisorGraph (ZMod (m ^ 2)))) := by
  let φ := isoBoxProdCongr zeroDivisorGraphZModNineIsoPath (zeroDivisorGraphZModPrimeSqIso hm)
  exact (admitsDAML_congr φ).mpr (admitsDAML_pathGraph_two_boxProd_completeGraph (by omega))

/-! ### 5. Distance Antimagic Labeling of `Γ(ℤ₆) □ Γ(ℤ_{m²})` for Prime `m ≥ 3` -/

private def labelTwoElevenThree (p : Fin 3 × Fin 2) : ℕ :=
  if p.1.val = 0 then (if p.2.val = 0 then 1 else 3)
  else if p.1.val = 1 then (if p.2.val = 0 then 6 else 4)
  else (if p.2.val = 0 then 2 else 5)

private lemma distanceWeight_twoElevenThree (p : Fin 3 × Fin 2) :
    distanceWeight
      ((SimpleGraph.pathGraph 3) □ (SimpleGraph.completeGraph (Fin 2)))
      labelTwoElevenThree p =
      if p.1.val = 0 then (if p.2.val = 0 then 9 else 5)
      else if p.1.val = 1 then (if p.2.val = 0 then 7 else 14)
      else (if p.2.val = 0 then 11 else 6) := by
  rcases p with ⟨i, j⟩
  rw [distanceWeight_boxProd, distanceWeight_pathGraph_three, distanceWeight_completeGraph_fin_two]
  rcases fin_three_eq i with rfl | rfl | rfl <;> rcases fin_two_eq j with rfl | rfl <;> decide

private def labelTwoEleven (m : ℕ) (p : Fin 3 × Fin (m - 1)) : ℕ :=
  if p.1.val = 0 then p.2.val + 1
  else if p.1.val = 1 then 3 * m - 3 - p.2.val
  else m + p.2.val

private lemma two_mul_distanceWeight_twoEleven {m : ℕ} (hm : 5 ≤ m) (i : Fin 3)
    (k : Fin (m - 1)) :
    (i = 0 → 2 * distanceWeight
      ((SimpleGraph.pathGraph 3) □ (SimpleGraph.completeGraph (Fin (m - 1))))
      (labelTwoEleven m) (i, k) + 8 + 4 * k.val = m ^ 2 + 5 * m) ∧
    (i = 1 → 2 * distanceWeight
      ((SimpleGraph.pathGraph 3) □ (SimpleGraph.completeGraph (Fin (m - 1))))
      (labelTwoEleven m) (i, k) + 13 * m = 5 * m ^ 2 + 12 + 6 * k.val) ∧
    (i = 2 → 2 * distanceWeight
      ((SimpleGraph.pathGraph 3) □ (SimpleGraph.completeGraph (Fin (m - 1))))
      (labelTwoEleven m) (i, k) + m + 4 + 4 * k.val = 3 * m ^ 2) := by
  rw [distanceWeight_boxProd, distanceWeight_pathGraph_three]
  have hk : k.val + 1 < m := by have := k.isLt; omega
  have hadd := distanceWeight_completeGraph_add (fun j ↦ labelTwoEleven m (i, j)) k
  have hs := two_mul_sum_fin_val (m - 1)
  have hsub1 : m - 1 - 1 + 1 = m - 1 := by omega
  have hsub2 : m - 1 + 1 = m := by omega
  have hsub3 : 3 * m - 3 + 3 = 3 * m := by omega
  have h0 : 2 * ∑ j : Fin (m - 1), (j.val + 1) + m = m ^ 2 := by
    have hsplit : ∑ j : Fin (m - 1), (j.val + 1) = (∑ j : Fin (m - 1), j.val) + (m - 1) := by
      simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one]
    rw [hsplit]
    nlinarith [hsub1, hsub2]
  have h1 : 2 * ∑ j : Fin (m - 1), (3 * m - 3 - j.val) + 9 * m = 5 * m ^ 2 + 4 := by
    have haddj : ∑ j : Fin (m - 1), (3 * m - 3 - j.val) + ∑ j : Fin (m - 1), j.val =
        (m - 1) * (3 * m - 3) := by
      rw [← Finset.sum_add_distrib]
      have hcon : ∀ j : Fin (m - 1), 3 * m - 3 - j.val + j.val = 3 * m - 3 := fun j ↦ by
        have := j.isLt; omega
      simp_rw [hcon, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    nlinarith [hsub1, hsub2, hsub3]
  have h2 : 2 * ∑ j : Fin (m - 1), (m + j.val) + 5 * m = 3 * m ^ 2 + 2 := by
    have hsplit : ∑ j : Fin (m - 1), (m + j.val) =
        (m - 1) * m + ∑ j : Fin (m - 1), j.val := by
      simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
    rw [hsplit]
    nlinarith [hsub1, hsub2]
  rcases fin_three_eq i with rfl | rfl | rfl <;>
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    simp [labelTwoEleven] at h hadd ⊢ <;> omega

/-- For every prime `m ≥ 3`, `Γ(ℤ₆) □ Γ(ℤ_{m²})` admits a distance antimagic labeling. -/
theorem admitsDAML_zeroDivisorGraph_zmod_six_boxProd_prime_sq
    {m : ℕ} (hm : m.Prime) (hm3 : 3 ≤ m) :
    AdmitsDAML
      ((SimpleGraph.zeroDivisorGraph (ZMod 6)) □
        (SimpleGraph.zeroDivisorGraph (ZMod (m ^ 2)))) := by
  let φ := isoBoxProdCongr zeroDivisorGraphZModSixIso (zeroDivisorGraphZModPrimeSqIso hm)
  refine (admitsDAML_congr φ).mpr ?_
  rcases eq_or_lt_of_le hm3 with rfl | hmgt
  · refine admitsDAML_of_injective_bound _ (f := labelTwoElevenThree) ?_ ?_ ?_ ?_
    · rintro ⟨i, k⟩
      rcases fin_three_eq i with rfl | rfl | rfl <;> rcases fin_two_eq k with rfl | rfl <;> decide
    · rintro ⟨i, k⟩
      have hcard : Fintype.card (Fin 3 × Fin 2) = 6 := by decide
      rw [hcard]
      rcases fin_three_eq i with rfl | rfl | rfl <;> rcases fin_two_eq k with rfl | rfl <;> decide
    · rintro ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ h
      rcases fin_three_eq i₁ with rfl | rfl | rfl <;>
        rcases fin_two_eq k₁ with rfl | rfl <;>
        rcases fin_three_eq i₂ with rfl | rfl | rfl <;>
        rcases fin_two_eq k₂ with rfl | rfl <;> simp_all [labelTwoElevenThree]
    · rintro ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ hw
      rw [distanceWeight_twoElevenThree, distanceWeight_twoElevenThree] at hw
      rcases fin_three_eq i₁ with rfl | rfl | rfl <;>
        rcases fin_two_eq k₁ with rfl | rfl <;>
        rcases fin_three_eq i₂ with rfl | rfl | rfl <;>
        rcases fin_two_eq k₂ with rfl | rfl <;> simp_all
  · have hm4 : m ≠ 4 := fun h4 ↦ by subst h4; exact (by decide : ¬ Nat.Prime 4) hm
    have hm5 : 5 ≤ m := by omega
    refine admitsDAML_of_injective_bound _ (f := labelTwoEleven m) ?_ ?_ ?_ ?_
    · rintro ⟨i, k⟩
      have hk : k.val + 1 < m := by have := k.isLt; omega
      rcases fin_three_eq i with rfl | rfl | rfl <;> simp [labelTwoEleven] <;> omega
    · have hcard : Fintype.card (Fin 3 × Fin (m - 1)) = 3 * m - 3 := by
        simp; omega
      rw [hcard]
      rintro ⟨i, k⟩
      have hk : k.val + 1 < m := by have := k.isLt; omega
      rcases fin_three_eq i with rfl | rfl | rfl <;> simp [labelTwoEleven] <;> omega
    · rintro ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ h
      have hk₁ : k₁.val + 1 < m := by have := k₁.isLt; omega
      have hk₂ : k₂.val + 1 < m := by have := k₂.isLt; omega
      rcases fin_three_eq i₁ with rfl | rfl | rfl <;>
        rcases fin_three_eq i₂ with rfl | rfl | rfl <;>
        simp [labelTwoEleven] at h <;>
        first | omega | (have hk : k₁ = k₂ := Fin.ext (by omega); subst hk; rfl)
    · rintro ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ hw
      have h2 := congrArg (2 * ·) hw
      obtain ⟨h10, h11, h12⟩ := two_mul_distanceWeight_twoEleven hm5 i₁ k₁
      obtain ⟨h20, h21, h22⟩ := two_mul_distanceWeight_twoEleven hm5 i₂ k₂
      have hk₁ : k₁.val + 1 < m := by have := k₁.isLt; omega
      have hk₂ : k₂.val + 1 < m := by have := k₂.isLt; omega
      rcases fin_three_eq i₁ with rfl | rfl | rfl <;>
        rcases fin_three_eq i₂ with rfl | rfl | rfl
      · have := h10 rfl; have := h20 rfl
        have hk : k₁ = k₂ := Fin.ext (by omega); subst hk; rfl
      · have := h10 rfl; have := h21 rfl; nlinarith
      · have := h10 rfl; have := h22 rfl; nlinarith
      · have := h11 rfl; have := h20 rfl; nlinarith
      · have := h11 rfl; have := h21 rfl
        have hk : k₁ = k₂ := Fin.ext (by omega); subst hk; rfl
      · have := h11 rfl; have := h22 rfl; nlinarith
      · have := h12 rfl; have := h20 rfl; nlinarith
      · have := h12 rfl; have := h21 rfl; nlinarith
      · have := h12 rfl; have := h22 rfl
        have hk : k₁ = k₂ := Fin.ext (by omega); subst hk; rfl

end Papers.arxiv_2407_08211
