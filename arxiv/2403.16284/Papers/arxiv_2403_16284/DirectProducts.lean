module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sophie Huczynska, Sophie Hume, "New results
   on non-disjoint and classical strong external difference families", arXiv:2403.16284v1,
   https://arxiv.org/abs/2403.16284v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_16284.Basic

/-!
# Section 5: Direct Product Constructions, Counterexamples, and Abelian Repairs

This file formalizes Section 5 (`main.tex:805-852`) of Huczynska and Hume (`arXiv:2403.16284`)
together with finite counterexamples and sharp repairs for the non-disjoint GSEDF and
MGSEDF direct-product claims (`main.tex:846-848`):

- `thm_mul_direct_prod_psedf` / `thm_direct_prod_psedf` (`main.tex:810-819`): direct product of
  non-disjoint PSEDFs.
- `example_klein_four_direct_prod` and `example_klein_four_zmod2_pow4` (`main.tex:821-838`): the
  Klein four-group `(4, 3, 2, 1)`-PSEDF and its `(16, 3, 4, 1)`-PSEDF square in `K₄ × K₄ ≃+ ℤ₂⁴`.
- `cor_mul_direct_prod_gpsedf` / `cor_direct_prod_gpsedf` (`main.tex:844`),
  `cor_mul_direct_prod_mgpsedf` / `cor_direct_prod_mgpsedf` (`main.tex:845`), and
  `cor_mul_direct_prod_pi_psedf` / `cor_mul_direct_prod_pi_gpsedf` (`main.tex:851`): binary and
  finite `κ`-fold direct products of non-disjoint PSEDFs, GPSEDFs, and MGPSEDFs, with entrywise
  product `λ`-matrices.
- **Disproofs and sharp repairs for direct-product GSEDFs/MGSEDFs (`main.tex:846-848`)**:
  - `cor_direct_prod_gsedf_param_false_on_k4` and `cor_direct_prod_mgsedf_param_false_on_k4`: on
    `K₄ × K₄` (`m = 3`), the product has `ν_i = 2 ≠ 4 = λ_i μ_i`.
  - `cor_direct_prod_gsedf_nonabelian_counterexample` and
    `cor_direct_prod_mgsedf_nonabelian_counterexample`: on `S₃ × S₃`, the direct product fails to
    be a non-disjoint GSEDF/MGSEDF for any `ν` (even with 4 pairwise distinct multisets in `S₃`).
  - `cor_mul_direct_prod_gsedf_two_set`, `cor_mul_direct_prod_mgsedf_two_set`,
    `cor_direct_prod_gsedf_commGroup`, `cor_direct_prod_gsedf_addCommGroup`,
    `cor_direct_prod_mgsedf_commGroup`, and `cor_direct_prod_mgsedf_addCommGroup`: sharp repairs
    holding for all groups when `m = 2` and for arbitrary finite abelian groups via the character
    collapse theorems of `PaperLib.Combinatorics.DifferenceSet.MultisetExternal`.
-/

namespace Papers.arxiv_2403_16284

open Finset

section PrivateHelpers

@[to_additive]
private lemma multiset_mulDiffCount_product_single_single
    {G_a G_b : Type*} [Group G_a] [DecidableEq G_a] [Group G_b] [DecidableEq G_b]
    (a₁ a₂ : G_a) (b₁ b₂ : G_b) (g : G_a × G_b) :
    Multiset.mulDiffCount ({(a₁, b₁)} : Multiset (G_a × G_b)) {(a₂, b₂)} g =
      Multiset.mulDiffCount ({a₁} : Multiset G_a) {a₂} g.1 *
        Multiset.mulDiffCount ({b₁} : Multiset G_b) {b₂} g.2 := by
  simp only [Multiset.mulDiffCount_singleton, Prod.ext_iff, Prod.fst_mul, Prod.snd_mul,
    Prod.fst_inv, Prod.snd_inv]
  by_cases ha : a₁ * a₂⁻¹ = g.1
  · by_cases hb : b₁ * b₂⁻¹ = g.2
    · simp [ha, hb]
    · simp [ha, hb]
  · simp [ha]

@[to_additive]
private lemma multiset_mulDiffCount_product_single_right
    {G_a G_b : Type*} [Group G_a] [DecidableEq G_a] [Group G_b] [DecidableEq G_b]
    (a₁ a₂ : G_a) (b₁ : G_b) (B₂ : Multiset G_b) (g : G_a × G_b) :
    Multiset.mulDiffCount ({(a₁, b₁)} : Multiset (G_a × G_b))
        (({a₂} : Multiset G_a) ×ˢ B₂) g =
      Multiset.mulDiffCount ({a₁} : Multiset G_a) {a₂} g.1 *
        Multiset.mulDiffCount ({b₁} : Multiset G_b) B₂ g.2 := by
  induction B₂ using Multiset.induction_on with
  | empty => simp
  | @cons b₂ B₂ ih =>
    rw [← Multiset.singleton_add, Multiset.product_add, Multiset.mulDiffCount_add_right,
      Multiset.mulDiffCount_add_right, Multiset.product_singleton,
      multiset_mulDiffCount_product_single_single, ih, Nat.mul_add]

@[to_additive]
private lemma multiset_mulDiffCount_product_single_left
    {G_a G_b : Type*} [Group G_a] [DecidableEq G_a] [Group G_b] [DecidableEq G_b]
    (a₁ : G_a) (b₁ : G_b) (A₂ : Multiset G_a) (B₂ : Multiset G_b) (g : G_a × G_b) :
    Multiset.mulDiffCount ({(a₁, b₁)} : Multiset (G_a × G_b)) (A₂ ×ˢ B₂) g =
      Multiset.mulDiffCount ({a₁} : Multiset G_a) A₂ g.1 *
        Multiset.mulDiffCount ({b₁} : Multiset G_b) B₂ g.2 := by
  induction A₂ using Multiset.induction_on with
  | empty => simp
  | @cons a₂ A₂ ih =>
    rw [← Multiset.singleton_add, Multiset.add_product, Multiset.mulDiffCount_add_right,
      Multiset.mulDiffCount_add_right, multiset_mulDiffCount_product_single_right, ih, Nat.add_mul]

@[to_additive]
private lemma multiset_mulDiffCount_product_single_fst
    {G_a G_b : Type*} [Group G_a] [DecidableEq G_a] [Group G_b] [DecidableEq G_b]
    (a₁ : G_a) (B₁ : Multiset G_b) (A₂ : Multiset G_a) (B₂ : Multiset G_b) (g : G_a × G_b) :
    Multiset.mulDiffCount (({a₁} : Multiset G_a) ×ˢ B₁) (A₂ ×ˢ B₂) g =
      Multiset.mulDiffCount ({a₁} : Multiset G_a) A₂ g.1 *
        Multiset.mulDiffCount B₁ B₂ g.2 := by
  induction B₁ using Multiset.induction_on with
  | empty => simp
  | @cons b₁ B₁ ih =>
    rw [← Multiset.singleton_add, Multiset.product_add, Multiset.mulDiffCount_add_left,
      Multiset.mulDiffCount_add_left, Multiset.product_singleton,
      multiset_mulDiffCount_product_single_left, ih, Nat.mul_add]

@[to_additive]
private lemma multiset_mulDiffCount_product
    {G_a G_b : Type*} [Group G_a] [DecidableEq G_a] [Group G_b] [DecidableEq G_b]
    (A₁ A₂ : Multiset G_a) (B₁ B₂ : Multiset G_b) (g : G_a × G_b) :
    Multiset.mulDiffCount (A₁ ×ˢ B₁) (A₂ ×ˢ B₂) g =
      Multiset.mulDiffCount A₁ A₂ g.1 * Multiset.mulDiffCount B₁ B₂ g.2 := by
  induction A₁ using Multiset.induction_on with
  | empty => simp
  | @cons a₁ A₁ ih =>
    rw [← Multiset.singleton_add, Multiset.add_product, Multiset.mulDiffCount_add_left,
      Multiset.mulDiffCount_add_left, multiset_mulDiffCount_product_single_fst, ih, Nat.add_mul]

@[to_additive]
private lemma finset_mulDiffCount_product
    {G_a G_b : Type*} [Group G_a] [DecidableEq G_a] [Group G_b] [DecidableEq G_b]
    (A₁ A₂ : Finset G_a) (B₁ B₂ : Finset G_b) (g : G_a × G_b) :
    Finset.mulDiffCount (A₁ ×ˢ B₁) (A₂ ×ˢ B₂) g =
      Finset.mulDiffCount A₁ A₂ g.1 * Finset.mulDiffCount B₁ B₂ g.2 := by
  simp only [Finset.mulDiffCount_eq_multiset_mulDiffCount, Finset.product_val,
    multiset_mulDiffCount_product]

@[to_additive]
private lemma finset_mulDiffCount_piFinset
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {G : κ → Type*} [∀ r, Group (G r)] [∀ r, DecidableEq (G r)]
    (A B : ∀ r : κ, Finset (G r)) (g : ∀ r : κ, G r) :
    Finset.mulDiffCount (Fintype.piFinset A) (Fintype.piFinset B) g =
      ∏ r : κ, Finset.mulDiffCount (A r) (B r) (g r) := by
  simp only [Finset.mulDiffCount_def]
  rw [← Fintype.card_piFinset]
  refine Finset.card_bij (fun p _ r ↦ (p.1 r, p.2 r)) ?_ ?_ ?_
  · rintro ⟨p₁, p₂⟩ hp
    rw [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
      Fintype.mem_piFinset] at hp
    rw [Fintype.mem_piFinset]
    intro r
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hp.1.1 r, hp.1.2 r⟩, congrFun hp.2 r⟩
  · rintro ⟨p₁, p₂⟩ _ ⟨q₁, q₂⟩ _ h
    ext r
    · exact congrArg Prod.fst (congrFun h r)
    · exact congrArg Prod.snd (congrFun h r)
  · intro f hf
    rw [Fintype.mem_piFinset] at hf
    refine ⟨(fun r ↦ (f r).1, fun r ↦ (f r).2), ?_, rfl⟩
    rw [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset]
    refine ⟨⟨fun r ↦ (Finset.mem_product.mp (Finset.mem_filter.mp (hf r)).1).1,
      fun r ↦ (Finset.mem_product.mp (Finset.mem_filter.mp (hf r)).1).2⟩, ?_⟩
    ext r
    exact (Finset.mem_filter.mp (hf r)).2

private lemma mul_div_mul_of_dvd {n_a n_b p_a p_b : ℕ}
    (hna : 0 < n_a) (hnb : 0 < n_b) (hda : n_a ∣ p_a) (hdb : n_b ∣ p_b) :
    (p_a * p_b) / (n_a * n_b) = (p_a / n_a) * (p_b / n_b) := by
  rcases hda with ⟨q_a, rfl⟩
  rcases hdb with ⟨q_b, rfl⟩
  have hmul : (n_a * q_a) * (n_b * q_b) = (n_a * n_b) * (q_a * q_b) := by ring
  rw [hmul, Nat.mul_div_right _ (Nat.mul_pos hna hnb),
    Nat.mul_div_right _ hna, Nat.mul_div_right _ hnb]

@[to_additive]
private lemma finset_mulDiffCount_univ_left
    {G : Type*} [Group G] [Fintype G] [DecidableEq G] (B : Finset G) (g : G) :
    Finset.mulDiffCount (Finset.univ : Finset G) B g = #B := by
  rw [Finset.mulDiffCount_eq_card_filter_div]
  have hbij : ((Finset.univ : Finset G) ×ˢ B).filter (fun p ↦ p.1 / p.2 = g) =
      B.map ⟨fun b ↦ (g * b, b), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_map, Prod.ext_iff]
    constructor
    · rintro ⟨hb, hab⟩
      exact ⟨b, hb, (div_eq_iff_eq_mul.mp hab).symm, rfl⟩
    · rintro ⟨b', hb', rfl, rfl⟩
      exact ⟨hb', mul_div_cancel_right g b'⟩
  rw [hbij, Finset.card_map]

@[to_additive]
private lemma multiset_mulDiffCount_univ_left
    {G : Type*} [Group G] [Fintype G] [DecidableEq G] (B : Multiset G) (g : G) :
    Multiset.mulDiffCount (Finset.univ : Finset G).val B g = B.card := by
  induction B using Multiset.induction_on with
  | empty => simp
  | @cons b B ih =>
    have hsing : Multiset.mulDiffCount (Finset.univ : Finset G).val ({b} : Multiset G) g = 1 := by
      rw [← Finset.singleton_val, ← Finset.mulDiffCount_eq_multiset_mulDiffCount,
        finset_mulDiffCount_univ_left, Finset.card_singleton]
    rw [← Multiset.singleton_add, Multiset.mulDiffCount_add_right, hsing, ih, Multiset.card_add,
      Multiset.card_singleton]

@[to_additive]
private lemma multiset_mulDiffCount_univ_right
    {G : Type*} [Group G] [Fintype G] [DecidableEq G] (A : Multiset G) (g : G) :
    Multiset.mulDiffCount A (Finset.univ : Finset G).val g = A.card := by
  rw [← inv_inv g, Multiset.mulDiffCount_inv_comm, multiset_mulDiffCount_univ_left]

private abbrev s3Swap : Equiv.Perm (Fin 3) :=
  Equiv.swap 0 1

private abbrev s3Cycle : Equiv.Perm (Fin 3) :=
  Equiv.swap 0 1 * Equiv.swap 1 2

private lemma s3_perm_ne {σ τ : Equiv.Perm (Fin 3)} (h : ∃ x : Fin 3, σ x ≠ τ x) : σ ≠ τ := by
  rcases h with ⟨x, hx⟩
  exact fun heq ↦ hx (Equiv.congr_fun heq x)

private lemma s3Swap_ne_one : s3Swap ≠ 1 :=
  s3_perm_ne (by decide)

private lemma s3Cycle_ne_one : s3Cycle ≠ 1 :=
  s3_perm_ne (by decide)

private lemma s3Cycle_ne_s3Swap : s3Cycle ≠ s3Swap :=
  s3_perm_ne (by decide)

private lemma s3Swap_mul_self : s3Swap * s3Swap = 1 := by
  ext i
  fin_cases i <;> decide

private lemma s3Swap_inv : s3Swap⁻¹ = s3Swap :=
  inv_eq_of_mul_eq_one_right s3Swap_mul_self

private lemma s3_ite_ext (σ τ : Equiv.Perm (Fin 3)) :
    (if σ = τ then (1 : ℕ) else 0) = if ∀ x : Fin 3, σ x = τ x then 1 else 0 := by
  by_cases h : ∀ x : Fin 3, σ x = τ x
  · have h' : σ = τ := Equiv.ext h
    simp [h']
  · have h' : σ ≠ τ := fun heq ↦ h (Equiv.ext_iff.mp heq)
    simp [h, h']

private lemma s3_ite_or (g : Equiv.Perm (Fin 3)) :
    (if g = 1 ∨ g = s3Swap then (0 : ℕ) else 1) =
      if (∀ x : Fin 3, g x = (1 : Equiv.Perm (Fin 3)) x) ∨
          (∀ x : Fin 3, g x = s3Swap x) then 0 else 1 := by
  by_cases h : (∀ x : Fin 3, g x = (1 : Equiv.Perm (Fin 3)) x) ∨
      (∀ x : Fin 3, g x = s3Swap x)
  · have h' : g = 1 ∨ g = s3Swap :=
      h.elim (fun h1 ↦ Or.inl (Equiv.ext h1)) (fun h2 ↦ Or.inr (Equiv.ext h2))
    rcases h' with rfl | rfl <;> simp
  · have h' : ¬ (g = 1 ∨ g = s3Swap) := by
      rintro (rfl | rfl) <;> exact h (by simp)
    simp only [Equiv.Perm.coe_one, id_eq] at h
    simp [h, h']

private lemma s3_cases (g : Equiv.Perm (Fin 3)) :
    g = 1 ∨ g = s3Swap ∨ g = s3Cycle⁻¹ ∨ g = s3Cycle⁻¹ * s3Swap ∨
      g = s3Swap * s3Cycle⁻¹ ∨ g = s3Cycle := by
  have hext : ∀ σ : Equiv.Perm (Fin 3), g = σ ↔ g 0 = σ 0 ∧ g 1 = σ 1 ∧ g 2 = σ 2 := by
    intro σ
    refine ⟨fun h ↦ by subst h; exact ⟨rfl, rfl, rfl⟩, fun ⟨h0, h1, h2⟩ ↦ ?_⟩
    exact Equiv.ext fun i ↦ by fin_cases i <;> assumption
  simp only [hext]
  have h01 : g 0 ≠ g 1 := g.injective.ne (by decide)
  have h02 : g 0 ≠ g 2 := g.injective.ne (by decide)
  have h12 : g 1 ≠ g 2 := g.injective.ne (by decide)
  revert h01 h02 h12
  generalize g 0 = x₀; generalize g 1 = x₁; generalize g 2 = x₂
  decide +revert

private lemma s3_H_val :
    ({(1 : Equiv.Perm (Fin 3)), s3Swap} : Finset (Equiv.Perm (Fin 3))).val =
      ({(1 : Equiv.Perm (Fin 3))} : Multiset (Equiv.Perm (Fin 3))) + {s3Swap} := by
  rw [Finset.insert_val_of_notMem (by simp [s3Swap_ne_one.symm]), Finset.singleton_val,
    Multiset.singleton_add]

private lemma s3_Ht_val :
    (({(1 : Equiv.Perm (Fin 3)), s3Swap} : Finset (Equiv.Perm (Fin 3))).image
        (· * s3Cycle)).val =
      ({s3Cycle} : Multiset (Equiv.Perm (Fin 3))) + {s3Swap * s3Cycle} := by
  have himg : ({(1 : Equiv.Perm (Fin 3)), s3Swap} : Finset (Equiv.Perm (Fin 3))).image
      (· * s3Cycle) = {s3Cycle, s3Swap * s3Cycle} := by
    ext x; simp
  have hne : s3Cycle ∉ ({s3Swap * s3Cycle} : Finset (Equiv.Perm (Fin 3))) := by
    simp only [Finset.mem_singleton]
    exact s3_perm_ne (by decide)
  rw [himg, Finset.insert_val_of_notMem hne, Finset.singleton_val, Multiset.singleton_add]

private lemma s3_mulDiffCount_H_H (g : Equiv.Perm (Fin 3)) :
    Finset.mulDiffCount ({1, s3Swap} : Finset (Equiv.Perm (Fin 3))) {1, s3Swap} g =
      if g = 1 ∨ g = s3Swap then 2 else 0 := by
  rw [Finset.mulDiffCount_eq_multiset_mulDiffCount, s3_H_val]
  simp only [Multiset.mulDiffCount_add_left, Multiset.mulDiffCount_add_right,
    Multiset.mulDiffCount_singleton, inv_one, mul_one, one_mul, s3Swap_inv, s3Swap_mul_self]
  rcases eq_or_ne g 1 with rfl | hg1
  · simp [s3Swap_ne_one.symm]
  · rcases eq_or_ne g s3Swap with rfl | hgs
    · simp [hg1, hg1.symm]
    · simp [hg1, hg1.symm, hgs, hgs.symm]

private lemma s3_mulDiffCount_H_Ht (g : Equiv.Perm (Fin 3)) :
    Finset.mulDiffCount ({1, s3Swap} : Finset (Equiv.Perm (Fin 3)))
        (({1, s3Swap} : Finset (Equiv.Perm (Fin 3))).image (· * s3Cycle)) g =
      if g = 1 ∨ g = s3Swap then 0 else 1 := by
  rw [Finset.mulDiffCount_eq_multiset_mulDiffCount, s3_H_val, s3_Ht_val]
  simp only [Multiset.mulDiffCount_add_left, Multiset.mulDiffCount_add_right,
    Multiset.mulDiffCount_singleton, s3_ite_ext, s3_ite_or]
  rcases s3_cases g with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma s3_mulDiffCount_Ht_H (g : Equiv.Perm (Fin 3)) :
    Finset.mulDiffCount (({1, s3Swap} : Finset (Equiv.Perm (Fin 3))).image (· * s3Cycle))
        ({1, s3Swap} : Finset (Equiv.Perm (Fin 3))) g =
      if g = 1 ∨ g = s3Swap then 0 else 1 := by
  rw [← inv_inv g, Finset.mulDiffCount_inv_comm, s3_mulDiffCount_H_Ht]
  rcases eq_or_ne g 1 with rfl | hg1
  · simp
  · rcases eq_or_ne g s3Swap with rfl | hgs
    · simp
    · have h1 : g⁻¹ ≠ 1 := by simp [hg1]
      have h2 : g⁻¹ ≠ s3Swap := fun h ↦ hgs (by rw [← inv_inv g, h, s3Swap_inv])
      simp [hg1, hgs, h1, h2]

private lemma s3_mulDiffCount_Ht_Ht (g : Equiv.Perm (Fin 3)) :
    Finset.mulDiffCount (({1, s3Swap} : Finset (Equiv.Perm (Fin 3))).image (· * s3Cycle))
        (({1, s3Swap} : Finset (Equiv.Perm (Fin 3))).image (· * s3Cycle)) g =
      if g = 1 ∨ g = s3Swap then 2 else 0 := by
  rw [Finset.mulDiffCount_image_mul_right, s3_mulDiffCount_H_H]

private lemma finFour_eq (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> simp

private lemma s3_erase0 : ((Finset.univ : Finset (Fin 4)).erase 0) = {1, 2, 3} := by decide
private lemma s3_erase1 : ((Finset.univ : Finset (Fin 4)).erase 1) = {0, 2, 3} := by decide
private lemma s3_erase2 : ((Finset.univ : Finset (Fin 4)).erase 2) = {0, 1, 3} := by decide
private lemma s3_erase3 : ((Finset.univ : Finset (Fin 4)).erase 3) = {0, 1, 2} := by decide

private lemma multiset_mulDiffCount_add_univ_nsmul
    {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (A B : Multiset G) (a b : ℕ) (g : G) :
    Multiset.mulDiffCount (A + a • (Finset.univ : Finset G).val)
        (B + b • (Finset.univ : Finset G).val) g =
      Multiset.mulDiffCount A B g + a * B.card + b * A.card +
        a * b * Fintype.card G := by
  rw [Multiset.mulDiffCount_add_left, Multiset.mulDiffCount_add_right,
    Multiset.mulDiffCount_add_right, Multiset.mulDiffCount_nsmul_left,
    Multiset.mulDiffCount_nsmul_right, Multiset.mulDiffCount_nsmul_left,
    Multiset.mulDiffCount_nsmul_right, multiset_mulDiffCount_univ_left,
    multiset_mulDiffCount_univ_right, multiset_mulDiffCount_univ_left, Finset.card_val,
    Finset.card_univ]
  ring

private lemma sum_erase_mul_div_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n_a n_b : ℕ} (hna : 0 < n_a) (hnb : 0 < n_b) {k_a k_b : ι → ℕ}
    (hda : ∀ ⦃i j : ι⦄, i ≠ j → n_a ∣ k_a i * k_a j)
    (hdb : ∀ ⦃i j : ι⦄, i ≠ j → n_b ∣ k_b i * k_b j) :
    (fun i : ι ↦ ∑ j ∈ (Finset.univ : Finset ι).erase i,
      ((k_a i * k_b i) * (k_a j * k_b j)) / (n_a * n_b)) =
      fun i : ι ↦ ∑ j ∈ (Finset.univ : Finset ι).erase i,
        ((k_a i * k_a j) / n_a) * ((k_b i * k_b j) / n_b) := by
  ext i
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
  have hrearr : (k_a i * k_b i) * (k_a j * k_b j) = (k_a i * k_a j) * (k_b i * k_b j) := by
    ring
  rw [hrearr]
  exact mul_div_mul_of_dvd hna hnb (hda hij) (hdb hij)

end PrivateHelpers

public section

/-! ### Direct Products of Non-Disjoint PSEDFs, GPSEDFs, and MGPSEDFs -/

/-- Theorem (`main.tex:810-819`, multiplicative): the direct product of a non-disjoint
`(n_a, m, k_a, lam_a)`-PSEDF in `G_a` and a non-disjoint `(n_b, m, k_b, lam_b)`-PSEDF in `G_b`
is a non-disjoint `(n_a * n_b, m, k_a * k_b, lam_a * lam_b)`-PSEDF in `G_a × G_b`. -/
@[to_additive thm_direct_prod_psedf
/-- Theorem (`main.tex:810-819`): the direct product of an additive non-disjoint
`(n_a, m, k_a, lam_a)`-PSEDF in `G_a` and an additive non-disjoint `(n_b, m, k_b, lam_b)`-PSEDF in
`G_b` is a non-disjoint `(n_a * n_b, m, k_a * k_b, lam_a * lam_b)`-PSEDF in `G_a × G_b`. -/]
theorem thm_mul_direct_prod_psedf
    {G_a G_b : Type*} [Group G_a] [Fintype G_a] [DecidableEq G_a]
    [Group G_b] [Fintype G_b] [DecidableEq G_b] {ι : Type*} [Fintype ι]
    {n_a n_b m k_a k_b lam_a lam_b : ℕ} {A : ι → Finset G_a} {B : ι → Finset G_b}
    (hA : IsMulNonDisjointPSEDF n_a m k_a lam_a A)
    (hB : IsMulNonDisjointPSEDF n_b m k_b lam_b B) :
    IsMulNonDisjointPSEDF (n_a * n_b) m (k_a * k_b) (lam_a * lam_b) (fun i ↦ A i ×ˢ B i) := by
  rw [isMulNonDisjointPSEDF_iff] at hA hB ⊢
  refine ⟨?_, hA.2.1, fun i ↦ ?_, fun i j hij g ↦ ?_⟩
  · rw [Fintype.card_prod, hA.1, hB.1]
  · rw [Finset.card_product, hA.2.2.1 i, hB.2.2.1 i]
  · rw [finset_mulDiffCount_product, hA.2.2.2 hij g.1, hB.2.2.2 hij g.2]

/-- Example (`main.tex:821-838`): in the Klein four-group `K₄ := ZMod 2 × ZMod 2`, the three
2-element subgroups form a non-disjoint `(4, 3, 2, 1)`-PSEDF, and their squares form a
non-disjoint `(16, 3, 4, 1)`-PSEDF in `K₄ × K₄`. -/
theorem example_klein_four_direct_prod :
    let A : Fin 3 → Finset (ZMod 2 × ZMod 2) :=
      ![{(0, 0), (1, 0)}, {(0, 0), (0, 1)}, {(0, 0), (1, 1)}]
    IsNonDisjointPSEDF 4 3 2 1 A ∧
      IsNonDisjointPSEDF 16 3 4 1 (fun i ↦ A i ×ˢ A i) := by
  intro A
  have hA : IsNonDisjointPSEDF 4 3 2 1 A := by
    rw [isNonDisjointPSEDF_iff, Fintype.card_prod, ZMod.card 2, Fintype.card_fin]
    refine ⟨rfl, rfl, fun i ↦ by fin_cases i <;> decide, fun i j hij g ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (fin_cases g <;> decide)
  exact ⟨hA, thm_direct_prod_psedf hA hA⟩

/-- Isomorphic transport of `example_klein_four_direct_prod` to `(ZMod 2)⁴` (`Fin 4 → ZMod 2`),
matching `K₄ × K₄ ≃+ ℤ₂⁴` (`main.tex:822`). -/
theorem example_klein_four_zmod2_pow4 :
    let A : Fin 3 → Finset (ZMod 2 × ZMod 2) :=
      ![{(0, 0), (1, 0)}, {(0, 0), (0, 1)}, {(0, 0), (1, 1)}]
    let e : (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2) ≃+ (Fin 4 → ZMod 2) :=
      { toFun := fun p ↦ ![p.1.1, p.1.2, p.2.1, p.2.2]
        invFun := fun f ↦ ((f 0, f 1), (f 2, f 3))
        left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
        right_inv := fun f ↦ by ext i; fin_cases i <;> rfl
        map_add' := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ by ext i; fin_cases i <;> rfl }
    IsNonDisjointPSEDF 16 3 4 1 (fun i ↦ (A i ×ˢ A i).map e.toEmbedding) := by
  intro A e
  exact (AddEquiv.isNonDisjointPSEDF_map_iff e).mpr example_klein_four_direct_prod.2

/-- Corollary (`main.tex:844`, part (i), multiplicative): the direct product of non-disjoint
GPSEDFs is a non-disjoint GPSEDF whose `λ`-matrix is the entrywise product of the factor
`λ`-matrices. -/
@[to_additive cor_direct_prod_gpsedf
/-- Corollary (`main.tex:844`, part (i)): the direct product of additive non-disjoint GPSEDFs is
an additive non-disjoint GPSEDF whose `λ`-matrix is the entrywise product of the factor
`λ`-matrices. -/]
theorem cor_mul_direct_prod_gpsedf
    {G_a G_b : Type*} [Group G_a] [Fintype G_a] [DecidableEq G_a]
    [Group G_b] [Fintype G_b] [DecidableEq G_b] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n_a n_b m : ℕ} {k_a k_b : ι → ℕ} {A : ι → Finset G_a} {B : ι → Finset G_b}
    (hA : IsMulNonDisjointGPSEDF n_a m k_a A)
    (hB : IsMulNonDisjointGPSEDF n_b m k_b B) :
    IsMulNonDisjointGPSEDF (n_a * n_b) m (fun i ↦ k_a i * k_b i) (fun i ↦ A i ×ˢ B i) ∧
      Finset.gpsedfLambdaMatrix (n_a * n_b) (fun i ↦ k_a i * k_b i) =
        Matrix.of fun i j ↦
          Finset.gpsedfLambdaMatrix n_a k_a i j * Finset.gpsedfLambdaMatrix n_b k_b i j := by
  have hA' := isMulNonDisjointGPSEDF_iff.mp hA
  have hB' := isMulNonDisjointGPSEDF_iff.mp hB
  have hna : 0 < n_a := hA'.1 ▸ Fintype.card_pos
  have hnb : 0 < n_b := hB'.1 ▸ Fintype.card_pos
  have hmul_div : ∀ ⦃i j : ι⦄, i ≠ j →
      ((k_a i * k_b i) * (k_a j * k_b j)) / (n_a * n_b) =
        ((k_a i * k_a j) / n_a) * ((k_b i * k_b j) / n_b) := by
    intro i j hij
    have hrearr : (k_a i * k_b i) * (k_a j * k_b j) = (k_a i * k_a j) * (k_b i * k_b j) := by
      ring
    rw [hrearr]
    exact mul_div_mul_of_dvd hna hnb (hA.dvd_mul hij) (hB.dvd_mul hij)
  refine ⟨?_, ?_⟩
  · rw [isMulNonDisjointGPSEDF_iff]
    refine ⟨?_, hA'.2.1, fun i ↦ ?_, fun i j hij g ↦ ?_⟩
    · rw [Fintype.card_prod, hA'.1, hB'.1]
    · rw [Finset.card_product, hA'.2.2.1 i, hB'.2.2.1 i]
    · rw [finset_mulDiffCount_product, hA'.2.2.2 hij g.1, hB'.2.2.2 hij g.2, hmul_div hij]
  · ext i j
    simp only [Finset.gpsedfLambdaMatrix_apply, Matrix.of_apply]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, hmul_div hij]

/-- Corollary (`main.tex:845`, part (ii), multiplicative): the direct product of non-disjoint
MGPSEDFs is a non-disjoint MGPSEDF whose `λ`-matrix is the entrywise product of the factor
`λ`-matrices. -/
@[to_additive cor_direct_prod_mgpsedf
/-- Corollary (`main.tex:845`, part (ii)): the direct product of additive non-disjoint MGPSEDFs is
an additive non-disjoint MGPSEDF whose `λ`-matrix is the entrywise product of the factor
`λ`-matrices. -/]
theorem cor_mul_direct_prod_mgpsedf
    {G_a G_b : Type*} [Group G_a] [Fintype G_a] [DecidableEq G_a]
    [Group G_b] [Fintype G_b] [DecidableEq G_b] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n_a n_b m : ℕ} {k_a k_b : ι → ℕ} {A : ι → Multiset G_a} {B : ι → Multiset G_b}
    (hA : Multiset.IsMulNonDisjointMGPSEDF n_a m k_a A)
    (hB : Multiset.IsMulNonDisjointMGPSEDF n_b m k_b B) :
    Multiset.IsMulNonDisjointMGPSEDF (n_a * n_b) m (fun i ↦ k_a i * k_b i)
        (fun i ↦ A i ×ˢ B i) ∧
      Multiset.mgpsedfLambdaMatrix (n_a * n_b) (fun i ↦ k_a i * k_b i) =
        Matrix.of fun i j ↦
          Multiset.mgpsedfLambdaMatrix n_a k_a i j *
            Multiset.mgpsedfLambdaMatrix n_b k_b i j := by
  have hA' := Multiset.isMulNonDisjointMGPSEDF_iff.mp hA
  have hB' := Multiset.isMulNonDisjointMGPSEDF_iff.mp hB
  have hna : 0 < n_a := hA'.1 ▸ Fintype.card_pos
  have hnb : 0 < n_b := hB'.1 ▸ Fintype.card_pos
  have hmul_div : ∀ ⦃i j : ι⦄, i ≠ j →
      ((k_a i * k_b i) * (k_a j * k_b j)) / (n_a * n_b) =
        ((k_a i * k_a j) / n_a) * ((k_b i * k_b j) / n_b) := by
    intro i j hij
    have hrearr : (k_a i * k_b i) * (k_a j * k_b j) = (k_a i * k_a j) * (k_b i * k_b j) := by
      ring
    rw [hrearr]
    exact mul_div_mul_of_dvd hna hnb (hA.dvd_mul hij) (hB.dvd_mul hij)
  refine ⟨?_, ?_⟩
  · rw [Multiset.isMulNonDisjointMGPSEDF_iff]
    refine ⟨?_, hA'.2.1, fun i ↦ ?_, fun i j hij g ↦ ?_⟩
    · rw [Fintype.card_prod, hA'.1, hB'.1]
    · rw [Multiset.card_product, hA'.2.2.1 i, hB'.2.2.1 i]
    · rw [multiset_mulDiffCount_product, hA'.2.2.2 hij g.1, hB'.2.2.2 hij g.2, hmul_div hij]
  · ext i j
    simp only [Multiset.mgpsedfLambdaMatrix_apply, Matrix.of_apply]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, hmul_div hij]

/-- Recursive `κ`-fold direct product for non-disjoint PSEDFs (`main.tex:851`, multiplicative). -/
@[to_additive cor_direct_prod_pi_psedf
/-- Recursive `κ`-fold direct product for additive non-disjoint PSEDFs (`main.tex:851`). -/]
theorem cor_mul_direct_prod_pi_psedf
    {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {G : κ → Type*} [∀ r, Group (G r)] [∀ r, Fintype (G r)] [∀ r, DecidableEq (G r)]
    {ι : Type*} [Fintype ι] {n : κ → ℕ} {m : ℕ} {k lam : κ → ℕ}
    {A : ∀ r : κ, ι → Finset (G r)}
    (hA : ∀ r : κ, IsMulNonDisjointPSEDF (n r) m (k r) (lam r) (A r)) :
    IsMulNonDisjointPSEDF (∏ r : κ, n r) m (∏ r : κ, k r) (∏ r : κ, lam r)
      (fun i ↦ Fintype.piFinset fun r ↦ A r i) := by
  obtain ⟨r₀⟩ := ‹Nonempty κ›
  have hA' : ∀ r : κ, Fintype.card (G r) = n r ∧ Fintype.card ι = m ∧ (∀ i : ι, #(A r i) = k r) ∧
      ∀ ⦃i j : ι⦄, i ≠ j → ∀ g : G r, Finset.mulDiffCount (A r i) (A r j) g = lam r :=
    fun r ↦ isMulNonDisjointPSEDF_iff.mp (hA r)
  rw [isMulNonDisjointPSEDF_iff]
  refine ⟨?_, (hA' r₀).2.1, fun i ↦ ?_, fun i j hij g ↦ ?_⟩
  · rw [Fintype.card_pi]
    exact Finset.prod_congr rfl fun r _ ↦ (hA' r).1
  · rw [Fintype.card_piFinset]
    exact Finset.prod_congr rfl fun r _ ↦ (hA' r).2.2.1 i
  · rw [finset_mulDiffCount_piFinset]
    exact Finset.prod_congr rfl fun r _ ↦ (hA' r).2.2.2 hij (g r)

/-- Recursive `κ`-fold direct product for non-disjoint GPSEDFs (`main.tex:851`, multiplicative). -/
@[to_additive cor_direct_prod_pi_gpsedf
/-- Recursive `κ`-fold direct product for additive non-disjoint GPSEDFs (`main.tex:851`). -/]
theorem cor_mul_direct_prod_pi_gpsedf
    {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {G : κ → Type*} [∀ r, Group (G r)] [∀ r, Fintype (G r)] [∀ r, DecidableEq (G r)]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : κ → ℕ} {m : ℕ} {k : κ → ι → ℕ} {A : ∀ r : κ, ι → Finset (G r)}
    (hA : ∀ r : κ, IsMulNonDisjointGPSEDF (n r) m (k r) (A r)) :
    IsMulNonDisjointGPSEDF (∏ r : κ, n r) m (fun i ↦ ∏ r : κ, k r i)
        (fun i ↦ Fintype.piFinset fun r ↦ A r i) ∧
      Finset.gpsedfLambdaMatrix (∏ r : κ, n r) (fun i ↦ ∏ r : κ, k r i) =
        Matrix.of fun i j ↦ ∏ r : κ, Finset.gpsedfLambdaMatrix (n r) (k r) i j := by
  obtain ⟨r₀⟩ := ‹Nonempty κ›
  have hA' : ∀ r : κ, Fintype.card (G r) = n r ∧ Fintype.card ι = m ∧
      (∀ i : ι, #(A r i) = k r i) ∧
      ∀ ⦃i j : ι⦄, i ≠ j → ∀ g : G r,
        Finset.mulDiffCount (A r i) (A r j) g = (k r i * k r j) / n r :=
    fun r ↦ isMulNonDisjointGPSEDF_iff.mp (hA r)
  have hmul_div : ∀ ⦃i j : ι⦄, i ≠ j →
      ((∏ r : κ, k r i) * (∏ r : κ, k r j)) / (∏ r : κ, n r) =
        ∏ r : κ, (k r i * k r j) / n r := by
    intro i j hij
    have hpos : ∀ r : κ, 0 < n r := fun r ↦ (hA' r).1 ▸ Fintype.card_pos
    have hq : ∀ r : κ, n r * ((k r i * k r j) / n r) = k r i * k r j :=
      fun r ↦ Nat.mul_div_cancel' ((hA r).dvd_mul hij)
    have hprod : (∏ r : κ, n r) * (∏ r : κ, (k r i * k r j) / n r) =
        (∏ r : κ, k r i) * (∏ r : κ, k r j) := by
      calc (∏ r : κ, n r) * (∏ r : κ, (k r i * k r j) / n r)
          = ∏ r : κ, n r * ((k r i * k r j) / n r) := Finset.prod_mul_distrib.symm
        _ = ∏ r : κ, k r i * k r j := Finset.prod_congr rfl fun r _ ↦ hq r
        _ = (∏ r : κ, k r i) * (∏ r : κ, k r j) := Finset.prod_mul_distrib
    rw [← hprod, Nat.mul_div_right _ (Finset.prod_pos fun r _ ↦ hpos r)]
  refine ⟨?_, ?_⟩
  · rw [isMulNonDisjointGPSEDF_iff]
    refine ⟨?_, (hA' r₀).2.1, fun i ↦ ?_, fun i j hij g ↦ ?_⟩
    · rw [Fintype.card_pi]
      exact Finset.prod_congr rfl fun r _ ↦ (hA' r).1
    · rw [Fintype.card_piFinset]
      exact Finset.prod_congr rfl fun r _ ↦ (hA' r).2.2.1 i
    · rw [finset_mulDiffCount_piFinset, hmul_div hij]
      exact Finset.prod_congr rfl fun r _ ↦ (hA' r).2.2.2 hij (g r)
  · ext i j
    simp only [Finset.gpsedfLambdaMatrix_apply, Matrix.of_apply]
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ r₀) rfl
    · simp only [hij, ↓reduceIte]
      rw [hmul_div hij]

/-! ### Disproofs and Sharp Repairs for GSEDF and MGSEDF Direct Products (`main.tex:846-848`) -/

/-- Counterexample to Corollary part (iii) (`main.tex:846`) on `K₄ = ZMod 2 × ZMod 2`
(`m = 3`): the three 2-element subgroups form a non-disjoint `(4, 3; 2, 2, 2; 2, 2, 2)`-GSEDF, yet
their product square is a non-disjoint `(16, 3; 4, 4, 4; 2, 2, 2)`-GSEDF and NOT a non-disjoint
`(16, 3; 4, 4, 4; 4, 4, 4)`-GSEDF (`ν_i = 2 ≠ 4 = λ_i μ_i`). -/
theorem cor_direct_prod_gsedf_param_false_on_k4 :
    let A : Fin 3 → Finset (ZMod 2 × ZMod 2) :=
      ![{(0, 0), (1, 0)}, {(0, 0), (0, 1)}, {(0, 0), (1, 1)}]
    IsNonDisjointGSEDF 4 3 ![2, 2, 2] ![2, 2, 2] A ∧
      IsNonDisjointGSEDF 16 3 ![4, 4, 4] ![2, 2, 2] (fun i ↦ A i ×ˢ A i) ∧
      ¬ IsNonDisjointGSEDF 16 3 ![4, 4, 4] ![4, 4, 4] (fun i ↦ A i ×ˢ A i) := by
  intro A
  obtain ⟨hA, hL⟩ := example_klein_four_direct_prod
  have hAg : IsNonDisjointGSEDF 4 3 ![2, 2, 2] ![2, 2, 2] A := by
    have h := hA.isNonDisjointGPSEDF.isNonDisjointGSEDF
    have hk : (fun _ : Fin 3 ↦ 2) = ![2, 2, 2] := by
      ext i; fin_cases i <;> rfl
    have hlam : (fun i : Fin 3 ↦
        ∑ j ∈ (Finset.univ : Finset (Fin 3)).erase i, ((fun _ : Fin 3 ↦ 2) i * 2) / 4) =
        ![2, 2, 2] := by
      ext i; fin_cases i <;> decide
    rwa [hk, hlam] at h
  have hLg : IsNonDisjointGSEDF 16 3 ![4, 4, 4] ![2, 2, 2] (fun i ↦ A i ×ˢ A i) := by
    have h := hL.isNonDisjointGPSEDF.isNonDisjointGSEDF
    have hk : (fun _ : Fin 3 ↦ 4) = ![4, 4, 4] := by
      ext i; fin_cases i <;> rfl
    have hlam : (fun i : Fin 3 ↦
        ∑ j ∈ (Finset.univ : Finset (Fin 3)).erase i, ((fun _ : Fin 3 ↦ 4) i * 4) / 16) =
        ![2, 2, 2] := by
      ext i; fin_cases i <;> decide
    rwa [hk, hlam] at h
  refine ⟨hAg, hLg, fun h4 ↦ ?_⟩
  have c2 := (isNonDisjointGSEDF_iff.mp hLg).2.2.2 0 (0, 0)
  have c4 := (isNonDisjointGSEDF_iff.mp h4).2.2.2 0 (0, 0)
  rw [c2] at c4
  norm_num at c4

/-- Multiset counterexample to Corollary parts (iii)–(iv) (`main.tex:846-847`) on `K₄`: lifting
the `K₄` example to multisets gives a non-disjoint `(4, 3; 2, 2, 2; 2, 2, 2)`-MGSEDF whose
product square has `ν_i = 2 ≠ 4 = λ_i μ_i`. -/
theorem cor_direct_prod_mgsedf_param_false_on_k4 :
    let A : Fin 3 → Finset (ZMod 2 × ZMod 2) :=
      ![{(0, 0), (1, 0)}, {(0, 0), (0, 1)}, {(0, 0), (1, 1)}]
    let M : Fin 3 → Multiset (ZMod 2 × ZMod 2) := fun i ↦ (A i).val
    Multiset.IsNonDisjointMGSEDF 4 3 ![2, 2, 2] ![2, 2, 2] M ∧
      Multiset.IsNonDisjointMGSEDF 16 3 ![4, 4, 4] ![2, 2, 2] (fun i ↦ M i ×ˢ M i) ∧
      ¬ Multiset.IsNonDisjointMGSEDF 16 3 ![4, 4, 4] ![4, 4, 4] (fun i ↦ M i ×ˢ M i) := by
  intro A M
  obtain ⟨hA, hL, _⟩ := cor_direct_prod_gsedf_param_false_on_k4
  have hAm := hA.isNonDisjointMGSEDF
  have hLm := hL.isNonDisjointMGSEDF
  have hprod : (fun i : Fin 3 ↦ ((A i ×ˢ A i).val)) = fun i ↦ M i ×ˢ M i := by
    ext i x; simp [M, Finset.product_val]
  rw [hprod] at hLm
  refine ⟨hAm, hLm, fun h4 ↦ ?_⟩
  have c2 := (Multiset.isNonDisjointMGSEDF_iff.mp hLm).2.2.2 0 (0, 0)
  have c4 := (Multiset.isNonDisjointMGSEDF_iff.mp h4).2.2.2 0 (0, 0)
  rw [c2] at c4
  norm_num at c4

/-- Non-abelian uniformity counterexample to Corollary part (iii) (`main.tex:846`): in
`S₃ = Equiv.Perm (Fin 3)`, taking `H = {1, swap 0 1}` and `t = swap 0 1 * swap 1 2`, the family
`F = ![H, H, H * t, H * t]` is a non-disjoint `(6, 4; 2, 2, 2, 2; 2, 2, 2, 2)`-GSEDF, yet
`fun i ↦ F i ×ˢ F i` is not a non-disjoint GSEDF in `S₃ × S₃` for any parameter vector `ν` (for
`i = 0`, the external difference multiplicity is `4` at `(1, 1)` and `0` at `(1, t)`). -/
theorem cor_direct_prod_gsedf_nonabelian_counterexample :
    let s : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let t : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    let H : Finset (Equiv.Perm (Fin 3)) := {1, s}
    let F : Fin 4 → Finset (Equiv.Perm (Fin 3)) :=
      ![H, H, H.image (· * t), H.image (· * t)]
    IsMulNonDisjointGSEDF 6 4 ![2, 2, 2, 2] ![2, 2, 2, 2] F ∧
      ¬ ∃ ν : Fin 4 → ℕ,
        IsMulNonDisjointGSEDF 36 4 ![4, 4, 4, 4] ν (fun i ↦ F i ×ˢ F i) := by
  intro s t H F
  have hS3 : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Fintype.card_perm, Fintype.card_fin]; decide
  have hH_card : #H = 2 := Finset.card_pair s3Swap_ne_one.symm
  have hHt_card : #(H.image (· * t)) = 2 := by
    rw [Finset.card_image_of_injective _ (mul_left_injective t), hH_card]
  have hF_gsedf : IsMulNonDisjointGSEDF 6 4 ![2, 2, 2, 2] ![2, 2, 2, 2] F := by
    rw [isMulNonDisjointGSEDF_iff, hS3, Fintype.card_fin]
    refine ⟨rfl, rfl, fun i ↦ by fin_cases i <;> [exact hH_card; exact hH_card; exact hHt_card;
      exact hHt_card], fun i g ↦ ?_⟩
    rcases finFour_eq i with rfl | rfl | rfl | rfl
    · rw [s3_erase0]
      simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
        Finset.mem_singleton, Fin.isValue, Fin.reduceEq, or_self, not_false_eq_true, F,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      dsimp only [H, s, t]
      rw [s3_mulDiffCount_H_H, s3_mulDiffCount_H_Ht]
      split_ifs <;> omega
    · rw [s3_erase1]
      simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
        Finset.mem_singleton, Fin.isValue, Fin.reduceEq, or_self, not_false_eq_true, F,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      dsimp only [H, s, t]
      rw [s3_mulDiffCount_H_H, s3_mulDiffCount_H_Ht]
      split_ifs <;> omega
    · rw [s3_erase2]
      simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
        Finset.mem_singleton, Fin.isValue, Fin.reduceEq, or_self, not_false_eq_true, F,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      dsimp only [H, s, t]
      rw [s3_mulDiffCount_Ht_H, s3_mulDiffCount_Ht_Ht]
      split_ifs <;> omega
    · rw [s3_erase3]
      simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
        Finset.mem_singleton, Fin.isValue, Fin.reduceEq, or_self, not_false_eq_true, F,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      dsimp only [H, s, t]
      rw [s3_mulDiffCount_Ht_H, s3_mulDiffCount_Ht_Ht]
      split_ifs <;> omega
  refine ⟨hF_gsedf, ?_⟩
  rintro ⟨ν, hν⟩
  have h11 := (isMulNonDisjointGSEDF_iff.mp hν).2.2.2 0 (1, 1)
  have h1t := (isMulNonDisjointGSEDF_iff.mp hν).2.2.2 0 (1, t)
  rw [s3_erase0] at h11 h1t
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
    Fin.isValue, Fin.reduceEq, or_self, not_false_eq_true, Matrix.cons_val_zero,
    finset_mulDiffCount_product, F, Matrix.cons_val_one, Matrix.cons_val] at h11 h1t
  dsimp only [H, s, t] at h11 h1t
  have ht_not : ¬ (s3Cycle = (1 : Equiv.Perm (Fin 3)) ∨ s3Cycle = s3Swap) := by
    rintro (h | h)
    · exact s3Cycle_ne_one h
    · exact s3Cycle_ne_s3Swap h
  simp only [s3_mulDiffCount_H_H, s3_mulDiffCount_H_Ht] at h11 h1t
  simp only [true_or, ↓reduceIte, ht_not] at h11 h1t
  omega

/-- Non-abelian uniformity counterexample to Corollary part (iv) (`main.tex:847`) with 4 pairwise
distinct multisets: on `S₃ = Equiv.Perm (Fin 3)`, the four pairwise distinct multisets of sizes
`2, 8, 14, 20` form a non-disjoint `(6, 4; 2, 8, 14, 20; 14, 48, 70, 80)`-MGSEDF, yet their
product squares fail to be a non-disjoint MGSEDF in `S₃ × S₃` for any `ν` (at `i = 0`, the count
is `68` at `(1, 1)` and `70` at `(1, t)`). -/
theorem cor_direct_prod_mgsedf_nonabelian_counterexample :
    let s : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let t : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    let H : Finset (Equiv.Perm (Fin 3)) := {1, s}
    let G_univ : Multiset (Equiv.Perm (Fin 3)) :=
      (Finset.univ : Finset (Equiv.Perm (Fin 3))).val
    let M : Fin 4 → Multiset (Equiv.Perm (Fin 3)) :=
      ![H.val, H.val + G_univ, (H.image (· * t)).val + 2 • G_univ,
        (H.image (· * t)).val + 3 • G_univ]
    Pairwise (fun i j ↦ M i ≠ M j) ∧
      Multiset.IsMulNonDisjointMGSEDF 6 4 ![2, 8, 14, 20] ![14, 48, 70, 80] M ∧
      ¬ ∃ ν : Fin 4 → ℕ,
        Multiset.IsMulNonDisjointMGSEDF 36 4 ![4, 64, 196, 400] ν (fun i ↦ M i ×ˢ M i) := by
  intro s t H G_univ M
  have hS3 : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Fintype.card_perm, Fintype.card_fin]; decide
  have hG_card : G_univ.card = 6 := by rw [Finset.card_val, Finset.card_univ, hS3]
  have hH_card : H.val.card = 2 := by
    rw [Finset.card_val]
    exact Finset.card_pair s3Swap_ne_one.symm
  have hHt_card : (H.image (· * t)).val.card = 2 := by
    rw [Finset.card_val, Finset.card_image_of_injective _ (mul_left_injective t), ← Finset.card_val]
    exact hH_card
  have hM_card : ∀ i : Fin 4, (M i).card = ![2, 8, 14, 20] i := by
    intro i
    rcases finFour_eq i with rfl | rfl | rfl | rfl
    · change H.val.card = 2
      exact hH_card
    · change (H.val + G_univ).card = 8
      rw [Multiset.card_add, hH_card, hG_card]
    · change ((H.image (· * t)).val + 2 • G_univ).card = 14
      rw [Multiset.card_add, Multiset.card_nsmul, hHt_card, hG_card]
    · change ((H.image (· * t)).val + 3 • G_univ).card = 20
      rw [Multiset.card_add, Multiset.card_nsmul, hHt_card, hG_card]
  have hM_pw : Pairwise (fun i j ↦ M i ≠ M j) := by
    intro i j hij h
    have hc := congrArg Multiset.card h
    rw [hM_card i, hM_card j] at hc
    fin_cases i <;> fin_cases j <;> simp_all
  have dHH : ∀ g, Multiset.mulDiffCount H.val H.val g =
      if g = 1 ∨ g = s then 2 else 0 := by
    intro g
    dsimp only [H, s]
    rw [← Finset.mulDiffCount_eq_multiset_mulDiffCount, s3_mulDiffCount_H_H]
  have dHHt : ∀ g, Multiset.mulDiffCount H.val (H.image (· * t)).val g =
      if g = 1 ∨ g = s then 0 else 1 := by
    intro g
    dsimp only [H, s, t]
    rw [← Finset.mulDiffCount_eq_multiset_mulDiffCount, s3_mulDiffCount_H_Ht]
  have dHtH : ∀ g, Multiset.mulDiffCount (H.image (· * t)).val H.val g =
      if g = 1 ∨ g = s then 0 else 1 := by
    intro g
    dsimp only [H, s, t]
    rw [← Finset.mulDiffCount_eq_multiset_mulDiffCount, s3_mulDiffCount_Ht_H]
  have dHtHt : ∀ g, Multiset.mulDiffCount (H.image (· * t)).val (H.image (· * t)).val g =
      if g = 1 ∨ g = s then 2 else 0 := by
    intro g
    dsimp only [H, s, t]
    rw [← Finset.mulDiffCount_eq_multiset_mulDiffCount, s3_mulDiffCount_Ht_Ht]
  have hadd : ∀ (A B : Multiset (Equiv.Perm (Fin 3))) (a b : ℕ) (g : Equiv.Perm (Fin 3)),
      Multiset.mulDiffCount (A + a • G_univ) (B + b • G_univ) g =
        Multiset.mulDiffCount A B g + a * B.card + b * A.card + a * b * 6 := by
    intro A B a b g
    have h := multiset_mulDiffCount_add_univ_nsmul A B a b g
    rwa [hS3] at h
  have hM_mg : Multiset.IsMulNonDisjointMGSEDF 6 4 ![2, 8, 14, 20] ![14, 48, 70, 80] M := by
    rw [Multiset.isMulNonDisjointMGSEDF_iff, hS3, Fintype.card_fin]
    refine ⟨rfl, rfl, hM_card, fun i g ↦ ?_⟩
    rcases finFour_eq i with rfl | rfl | rfl | rfl
    · rw [s3_erase0]
      simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
        Fin.isValue, Fin.reduceEq, or_self, not_false_eq_true, M, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      have h01 := hadd H.val H.val 0 1 g
      have h02 := hadd H.val (H.image (· * t)).val 0 2 g
      have h03 := hadd H.val (H.image (· * t)).val 0 3 g
      simp only [zero_nsmul, add_zero, one_nsmul] at h01 h02 h03
      rw [h01, h02, h03, dHH, dHHt, hH_card, hHt_card]
      split_ifs <;> omega
    · rw [s3_erase1]
      simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
        Fin.isValue, Fin.reduceEq, or_self, not_false_eq_true, M, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      have h10 := hadd H.val H.val 1 0 g
      have h12 := hadd H.val (H.image (· * t)).val 1 2 g
      have h13 := hadd H.val (H.image (· * t)).val 1 3 g
      simp only [zero_nsmul, add_zero, one_nsmul] at h10 h12 h13
      rw [h10, h12, h13, dHH, dHHt, hH_card, hHt_card]
      split_ifs <;> omega
    · rw [s3_erase2]
      simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
        Fin.isValue, Fin.reduceEq, or_self, not_false_eq_true, M, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      have h20 := hadd (H.image (· * t)).val H.val 2 0 g
      have h21 := hadd (H.image (· * t)).val H.val 2 1 g
      have h23 := hadd (H.image (· * t)).val (H.image (· * t)).val 2 3 g
      simp only [zero_nsmul, add_zero, one_nsmul] at h20 h21 h23
      rw [h20, h21, h23, dHtH, dHtHt, hH_card, hHt_card]
      split_ifs <;> omega
    · rw [s3_erase3]
      simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
        Fin.isValue, Fin.reduceEq, or_self, not_false_eq_true, M, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      have h30 := hadd (H.image (· * t)).val H.val 3 0 g
      have h31 := hadd (H.image (· * t)).val H.val 3 1 g
      have h32 := hadd (H.image (· * t)).val (H.image (· * t)).val 3 2 g
      simp only [zero_nsmul, add_zero, one_nsmul] at h30 h31 h32
      rw [h30, h31, h32, dHtH, dHtHt, hH_card, hHt_card]
      split_ifs <;> omega
  refine ⟨hM_pw, hM_mg, ?_⟩
  rintro ⟨ν, hν⟩
  have h11 := (Multiset.isMulNonDisjointMGSEDF_iff.mp hν).2.2.2 0 (1, 1)
  have h1t := (Multiset.isMulNonDisjointMGSEDF_iff.mp hν).2.2.2 0 (1, t)
  rw [s3_erase0] at h11 h1t
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
    Fin.isValue, Fin.reduceEq, or_self, not_false_eq_true, Matrix.cons_val_zero,
    multiset_mulDiffCount_product, M, Matrix.cons_val_one, Matrix.cons_val] at h11 h1t
  have h01_1 := hadd H.val H.val 0 1 1
  have h01_t := hadd H.val H.val 0 1 t
  have h02_1 := hadd H.val (H.image (· * t)).val 0 2 1
  have h02_t := hadd H.val (H.image (· * t)).val 0 2 t
  have h03_1 := hadd H.val (H.image (· * t)).val 0 3 1
  have h03_t := hadd H.val (H.image (· * t)).val 0 3 t
  simp only [zero_nsmul, add_zero, one_nsmul] at h01_1 h01_t h02_1 h02_t h03_1 h03_t
  have ht_not : ¬ (t = (1 : Equiv.Perm (Fin 3)) ∨ t = s) := by
    rintro (h | h)
    · exact s3Cycle_ne_one h
    · exact s3Cycle_ne_s3Swap h
  rw [dHH, hH_card] at h01_1 h01_t
  rw [dHHt, hH_card, hHt_card] at h02_1 h02_t h03_1 h03_t
  simp only [true_or, ↓reduceIte, ht_not] at h01_1 h01_t h02_1 h02_t h03_1 h03_t
  rw [h01_1, h02_1, h03_1] at h11
  rw [h01_1, h01_t, h02_1, h02_t, h03_1, h03_t] at h1t
  omega

/-- Sharp repair of Corollary part (iii) for `m = 2` (arbitrary, possibly non-abelian finite
groups): for `m = 2`, the direct product of non-disjoint GSEDFs is a non-disjoint GSEDF with
`ν i = lam_a i * lam_b i`. -/
@[to_additive cor_direct_prod_gsedf_two_set
/-- Sharp repair of Corollary part (iii) for `m = 2` (arbitrary, possibly non-abelian additive
finite groups): for `m = 2`, the direct product of additive non-disjoint GSEDFs is an additive
non-disjoint GSEDF with `ν i = lam_a i * lam_b i`. -/]
theorem cor_mul_direct_prod_gsedf_two_set
    {G_a G_b : Type*} [Group G_a] [Fintype G_a] [DecidableEq G_a]
    [Group G_b] [Fintype G_b] [DecidableEq G_b] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n_a n_b : ℕ} {k_a k_b lam_a lam_b : ι → ℕ} {A : ι → Finset G_a} {B : ι → Finset G_b}
    (hA : IsMulNonDisjointGSEDF n_a 2 k_a lam_a A)
    (hB : IsMulNonDisjointGSEDF n_b 2 k_b lam_b B) :
    IsMulNonDisjointGSEDF (n_a * n_b) 2 (fun i ↦ k_a i * k_b i)
      (fun i ↦ lam_a i * lam_b i) (fun i ↦ A i ×ˢ B i) := by
  rw [isMulNonDisjointGSEDF_iff] at hA hB ⊢
  refine ⟨?_, hA.2.1, fun i ↦ ?_, fun i g ↦ ?_⟩
  · rw [Fintype.card_prod, hA.1, hB.1]
  · rw [Finset.card_product, hA.2.2.1 i, hB.2.2.1 i]
  · have hcard : ((Finset.univ : Finset ι).erase i).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, hA.2.1]
    rcases Finset.card_eq_one.mp hcard with ⟨j, hj⟩
    have hsumA := hA.2.2.2 i g.1
    have hsumB := hB.2.2.2 i g.2
    rw [hj, Finset.sum_singleton] at hsumA hsumB ⊢
    rw [finset_mulDiffCount_product, hsumA, hsumB]

/-- Sharp repair of Corollary part (iv) for `m = 2` (arbitrary, possibly non-abelian finite
groups): for `m = 2`, the direct product of non-disjoint MGSEDFs is a non-disjoint MGSEDF with
`ν i = lam_a i * lam_b i`. -/
@[to_additive cor_direct_prod_mgsedf_two_set
/-- Sharp repair of Corollary part (iv) for `m = 2` (arbitrary, possibly non-abelian additive
finite groups): for `m = 2`, the direct product of additive non-disjoint MGSEDFs is an additive
non-disjoint MGSEDF with `ν i = lam_a i * lam_b i`. -/]
theorem cor_mul_direct_prod_mgsedf_two_set
    {G_a G_b : Type*} [Group G_a] [Fintype G_a] [DecidableEq G_a]
    [Group G_b] [Fintype G_b] [DecidableEq G_b] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n_a n_b : ℕ} {k_a k_b lam_a lam_b : ι → ℕ} {A : ι → Multiset G_a} {B : ι → Multiset G_b}
    (hA : Multiset.IsMulNonDisjointMGSEDF n_a 2 k_a lam_a A)
    (hB : Multiset.IsMulNonDisjointMGSEDF n_b 2 k_b lam_b B) :
    Multiset.IsMulNonDisjointMGSEDF (n_a * n_b) 2 (fun i ↦ k_a i * k_b i)
      (fun i ↦ lam_a i * lam_b i) (fun i ↦ A i ×ˢ B i) := by
  rw [Multiset.isMulNonDisjointMGSEDF_iff] at hA hB ⊢
  refine ⟨?_, hA.2.1, fun i ↦ ?_, fun i g ↦ ?_⟩
  · rw [Fintype.card_prod, hA.1, hB.1]
  · rw [Multiset.card_product, hA.2.2.1 i, hB.2.2.1 i]
  · have hcard : ((Finset.univ : Finset ι).erase i).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, hA.2.1]
    rcases Finset.card_eq_one.mp hcard with ⟨j, hj⟩
    have hsumA := hA.2.2.2 i g.1
    have hsumB := hB.2.2.2 i g.2
    rw [hj, Finset.sum_singleton] at hsumA hsumB ⊢
    rw [multiset_mulDiffCount_product, hsumA, hsumB]

/-- Sharp abelian repair of Corollary part (iii) (`main.tex:846`, multiplicative): in finite
abelian multiplicative groups, every non-disjoint GSEDF collapses to a non-disjoint GPSEDF, so the
direct product is both a non-disjoint GPSEDF and a non-disjoint GSEDF with repaired parameter
`ν i = ∑ j ∈ univ.erase i, ((k_a i * k_a j) / n_a) * ((k_b i * k_b j) / n_b)`. -/
theorem cor_direct_prod_gsedf_commGroup
    {G_a G_b : Type*} [CommGroup G_a] [Fintype G_a] [DecidableEq G_a]
    [CommGroup G_b] [Fintype G_b] [DecidableEq G_b] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n_a n_b m : ℕ} {k_a k_b lam_a lam_b : ι → ℕ} {A : ι → Finset G_a} {B : ι → Finset G_b}
    (hA : IsMulNonDisjointGSEDF n_a m k_a lam_a A)
    (hB : IsMulNonDisjointGSEDF n_b m k_b lam_b B) :
    IsMulNonDisjointGPSEDF (n_a * n_b) m (fun i ↦ k_a i * k_b i) (fun i ↦ A i ×ˢ B i) ∧
      IsMulNonDisjointGSEDF (n_a * n_b) m (fun i ↦ k_a i * k_b i)
        (fun i ↦ ∑ j ∈ (Finset.univ : Finset ι).erase i,
          ((k_a i * k_a j) / n_a) * ((k_b i * k_b j) / n_b))
        (fun i ↦ A i ×ˢ B i) := by
  have hAgp := hA.isMulNonDisjointGPSEDF_of_commGroup
  have hBgp := hB.isMulNonDisjointGPSEDF_of_commGroup
  have hAgp' := isMulNonDisjointGPSEDF_iff.mp hAgp
  have hBgp' := isMulNonDisjointGPSEDF_iff.mp hBgp
  have hgp := (cor_mul_direct_prod_gpsedf hAgp hBgp).1
  have hna : 0 < n_a := hAgp'.1 ▸ Fintype.card_pos
  have hnb : 0 < n_b := hBgp'.1 ▸ Fintype.card_pos
  refine ⟨hgp, ?_⟩
  have hgs := hgp.isMulNonDisjointGSEDF
  have hlam := sum_erase_mul_div_mul hna hnb
    (fun _ _ hij ↦ hAgp.dvd_mul hij) (fun _ _ hij ↦ hBgp.dvd_mul hij)
  rwa [hlam] at hgs

/-- Sharp abelian repair of Corollary part (iii) (`main.tex:846`, additive): in finite additive
abelian groups, every non-disjoint GSEDF collapses to a non-disjoint GPSEDF, so the direct product
is both a non-disjoint GPSEDF and a non-disjoint GSEDF with repaired parameter
`ν i = ∑ j ∈ univ.erase i, ((k_a i * k_a j) / n_a) * ((k_b i * k_b j) / n_b)`. -/
theorem cor_direct_prod_gsedf_addCommGroup
    {G_a G_b : Type*} [AddCommGroup G_a] [Fintype G_a] [DecidableEq G_a]
    [AddCommGroup G_b] [Fintype G_b] [DecidableEq G_b] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n_a n_b m : ℕ} {k_a k_b lam_a lam_b : ι → ℕ} {A : ι → Finset G_a} {B : ι → Finset G_b}
    (hA : IsNonDisjointGSEDF n_a m k_a lam_a A)
    (hB : IsNonDisjointGSEDF n_b m k_b lam_b B) :
    IsNonDisjointGPSEDF (n_a * n_b) m (fun i ↦ k_a i * k_b i) (fun i ↦ A i ×ˢ B i) ∧
      IsNonDisjointGSEDF (n_a * n_b) m (fun i ↦ k_a i * k_b i)
        (fun i ↦ ∑ j ∈ (Finset.univ : Finset ι).erase i,
          ((k_a i * k_a j) / n_a) * ((k_b i * k_b j) / n_b))
        (fun i ↦ A i ×ˢ B i) := by
  have hAgp := hA.isNonDisjointGPSEDF_of_addCommGroup
  have hBgp := hB.isNonDisjointGPSEDF_of_addCommGroup
  have hAgp' := isNonDisjointGPSEDF_iff.mp hAgp
  have hBgp' := isNonDisjointGPSEDF_iff.mp hBgp
  have hgp := (cor_direct_prod_gpsedf hAgp hBgp).1
  have hna : 0 < n_a := hAgp'.1 ▸ Fintype.card_pos
  have hnb : 0 < n_b := hBgp'.1 ▸ Fintype.card_pos
  refine ⟨hgp, ?_⟩
  have hgs := hgp.isNonDisjointGSEDF
  have hlam := sum_erase_mul_div_mul hna hnb
    (fun _ _ hij ↦ hAgp.dvd_add hij) (fun _ _ hij ↦ hBgp.dvd_add hij)
  rwa [hlam] at hgs

/-- Sharp abelian repair of Corollary part (iv) (`main.tex:847`, multiplicative): in finite
abelian multiplicative groups, every non-disjoint MGSEDF collapses to a non-disjoint MGPSEDF, so
the direct product is both a non-disjoint MGPSEDF and a non-disjoint MGSEDF with repaired parameter
`ν i = ∑ j ∈ univ.erase i, ((k_a i * k_a j) / n_a) * ((k_b i * k_b j) / n_b)`. -/
theorem cor_direct_prod_mgsedf_commGroup
    {G_a G_b : Type*} [CommGroup G_a] [Fintype G_a] [DecidableEq G_a]
    [CommGroup G_b] [Fintype G_b] [DecidableEq G_b] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n_a n_b m : ℕ} {k_a k_b lam_a lam_b : ι → ℕ} {A : ι → Multiset G_a} {B : ι → Multiset G_b}
    (hA : Multiset.IsMulNonDisjointMGSEDF n_a m k_a lam_a A)
    (hB : Multiset.IsMulNonDisjointMGSEDF n_b m k_b lam_b B) :
    Multiset.IsMulNonDisjointMGPSEDF (n_a * n_b) m (fun i ↦ k_a i * k_b i)
        (fun i ↦ A i ×ˢ B i) ∧
      Multiset.IsMulNonDisjointMGSEDF (n_a * n_b) m (fun i ↦ k_a i * k_b i)
        (fun i ↦ ∑ j ∈ (Finset.univ : Finset ι).erase i,
          ((k_a i * k_a j) / n_a) * ((k_b i * k_b j) / n_b))
        (fun i ↦ A i ×ˢ B i) := by
  have hAgp := hA.isMulNonDisjointMGPSEDF_of_commGroup
  have hBgp := hB.isMulNonDisjointMGPSEDF_of_commGroup
  have hAgp' := Multiset.isMulNonDisjointMGPSEDF_iff.mp hAgp
  have hBgp' := Multiset.isMulNonDisjointMGPSEDF_iff.mp hBgp
  have hgp := (cor_mul_direct_prod_mgpsedf hAgp hBgp).1
  have hna : 0 < n_a := hAgp'.1 ▸ Fintype.card_pos
  have hnb : 0 < n_b := hBgp'.1 ▸ Fintype.card_pos
  refine ⟨hgp, ?_⟩
  have hgs := hgp.isMulNonDisjointMGSEDF
  have hlam := sum_erase_mul_div_mul hna hnb
    (fun _ _ hij ↦ hAgp.dvd_mul hij) (fun _ _ hij ↦ hBgp.dvd_mul hij)
  rwa [hlam] at hgs

/-- Sharp abelian repair of Corollary part (iv) (`main.tex:847`, additive): in finite additive
abelian groups, every non-disjoint MGSEDF collapses to a non-disjoint MGPSEDF, so the direct
product is both a non-disjoint MGPSEDF and a non-disjoint MGSEDF with repaired parameter
`ν i = ∑ j ∈ univ.erase i, ((k_a i * k_a j) / n_a) * ((k_b i * k_b j) / n_b)`. -/
theorem cor_direct_prod_mgsedf_addCommGroup
    {G_a G_b : Type*} [AddCommGroup G_a] [Fintype G_a] [DecidableEq G_a]
    [AddCommGroup G_b] [Fintype G_b] [DecidableEq G_b] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n_a n_b m : ℕ} {k_a k_b lam_a lam_b : ι → ℕ} {A : ι → Multiset G_a} {B : ι → Multiset G_b}
    (hA : Multiset.IsNonDisjointMGSEDF n_a m k_a lam_a A)
    (hB : Multiset.IsNonDisjointMGSEDF n_b m k_b lam_b B) :
    Multiset.IsNonDisjointMGPSEDF (n_a * n_b) m (fun i ↦ k_a i * k_b i)
        (fun i ↦ A i ×ˢ B i) ∧
      Multiset.IsNonDisjointMGSEDF (n_a * n_b) m (fun i ↦ k_a i * k_b i)
        (fun i ↦ ∑ j ∈ (Finset.univ : Finset ι).erase i,
          ((k_a i * k_a j) / n_a) * ((k_b i * k_b j) / n_b))
        (fun i ↦ A i ×ˢ B i) := by
  have hAgp := hA.isNonDisjointMGPSEDF_of_addCommGroup
  have hBgp := hB.isNonDisjointMGPSEDF_of_addCommGroup
  have hAgp' := Multiset.isNonDisjointMGPSEDF_iff.mp hAgp
  have hBgp' := Multiset.isNonDisjointMGPSEDF_iff.mp hBgp
  have hgp := (cor_direct_prod_mgpsedf hAgp hBgp).1
  have hna : 0 < n_a := hAgp'.1 ▸ Fintype.card_pos
  have hnb : 0 < n_b := hBgp'.1 ▸ Fintype.card_pos
  refine ⟨hgp, ?_⟩
  have hgs := hgp.isNonDisjointMGSEDF
  have hlam := sum_erase_mul_div_mul hna hnb
    (fun _ _ hij ↦ hAgp.dvd_mul hij) (fun _ _ hij ↦ hBgp.dvd_mul hij)
  rwa [hlam] at hgs

end

end Papers.arxiv_2403_16284
