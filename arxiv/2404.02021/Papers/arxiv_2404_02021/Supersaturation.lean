module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Conlon, Jacob Fox, Benjamin Gunby,
   Xiaoyu He, Dhruv Mubayi, Andrew Suk, Jacques Verstraëte, "On Off-Diagonal Hypergraph Ramsey
   Numbers", arXiv:2404.02021, https://arxiv.org/abs/2404.02021, DOI:
   https://doi.org/10.1093/imrn/rnaf122. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02021.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Supersaturation Upper Bounds and Pair-Construction Ramsey Bounds

This module formalizes the supersaturation upper bounds and pair-construction Ramsey bounds from
Conlon, Fox, Gunby, He, Mubayi, Suk, and Verstraëte, *On Off-Diagonal Hypergraph Ramsey Numbers*
(`arXiv:2404.02021`), using only standard Lean axioms:

- `ramsey3_Knnn_le_K1nn_pow`: $r(H, K_{n,n,n}^{(3)}) \le r(H, K_{1,n,n}^{(3)})^{3n}$.
- `ramsey3_insertEdge_K1nn_le` and `ramsey3_insertEdge_K1nn_poly`: adding an edge introducing a
  new shadow pair preserves polynomial growth of $r(H, K_{1,n,n}^{(3)})$.
- `ramsey3_Knnn_le_exp_n_log_n_of_isShadowIncreasing`: shadow-increasing $3$-graphs satisfy
  $r(H, K_{n,n,n}^{(3)}) \le 2^{O_H(n \log n)}$, with applications to link cycles ($n \ge 3$) and
  tight cycles ($n = 3$ and $n \ge 5$, plus an explicit refutation at $n = 4$ where
  $C_4^{(3)} = K_4^{(3)}$ is not shadow-increasing).
- `pairRamseyNumber_Knnn_le`, `pairRamseyNumber_Knnn_le_of_two_le`,
  `pairRamseyNumber_one_Knnn_one`, `ramsey3_Knnn_diag_ge`, and
  `pairRamseyNumber_Knnn_subpoly`: upper bound $r^p(K_{n,n,n}^{(3)}) \le 2^{O(n \log(2p))}$,
  diagonal lower bound $r(K_{n,n,n}^{(3)}, K_{n,n,n}^{(3)}) \ge 2^{\Omega(n^2)}$, and the
  subpolynomial consequence for $p = 2^{o(n)}$.
-/

namespace Papers.arxiv_2404_02021

open TauCeti.UniformHypergraph Finset

/-- Insert a single $3$-element edge into a $3$-uniform hypergraph. -/
public abbrev insertEdge {V : Type*} [DecidableEq V] (H : TauCeti.UniformHypergraph 3 V)
    (e : Finset V) (he : #e = 3) : TauCeti.UniformHypergraph 3 V :=
  TauCeti.UniformHypergraph.insertEdge H e he

public section

/-! ### Auxiliary tripartite, double-counting, and Ramsey-subset lemmas -/

private lemma card_tripartite_verts (a b c : ℕ) :
    Fintype.card (Σ i : Fin 3, Fin (![a, b, c] i)) = a + b + c := by
  simp [Fintype.card_sigma, Fin.sum_univ_three]

private lemma card_supersets_powersetCard {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) {A : ℕ} (hSA : #S ≤ A) :
    #((univ.powersetCard A).filter fun U ↦ S ⊆ U) =
      (Fintype.card α - #S).choose (A - #S) := by
  rw [← card_univ, ← card_sdiff_of_subset (subset_univ S), ← card_powersetCard (A - #S)]
  refine Finset.card_bij (fun U _ ↦ U \ S) ?_ ?_ ?_
  · intro U hU
    rw [mem_filter, mem_powersetCard] at hU
    rw [mem_powersetCard]
    exact ⟨sdiff_subset_sdiff (subset_univ U) Subset.rfl,
      by rw [card_sdiff_of_subset hU.2, hU.1.2]⟩
  · intro U₁ h₁ U₂ h₂ heq
    rw [mem_filter] at h₁ h₂
    rw [← sdiff_union_of_subset h₁.2, heq, sdiff_union_of_subset h₂.2]
  · intro T hT
    rw [mem_powersetCard] at hT
    have hdisj : Disjoint T S :=
      disjoint_left.mpr fun x hxT hxS ↦ (mem_sdiff.mp (hT.1 hxT)).2 hxS
    refine ⟨T ∪ S, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, subset_union_right⟩,
      union_sdiff_cancel_right hdisj⟩
    rw [card_union_of_disjoint hdisj, hT.2]
    omega

private lemma choose_le_mul_choose_of_cover {α β : Type*} [Fintype α]
    {𝒯 : Finset β} (verts : β → Finset α) {k A : ℕ}
    (hk : ∀ t ∈ 𝒯, #(verts t) = k) (hkA : k ≤ A) (hAN : A ≤ Fintype.card α)
    (hcov : ∀ U ∈ (univ : Finset α).powersetCard A, ∃ t ∈ 𝒯, verts t ⊆ U) :
    (Fintype.card α).choose k ≤ #𝒯 * A.choose k := by
  classical
  let 𝒰 : Finset (Finset α) := univ.powersetCard A
  have h1 : (Fintype.card α).choose A ≤ ∑ U ∈ 𝒰, #(𝒯.filter fun t ↦ verts t ⊆ U) := by
    have hU : #𝒰 = (Fintype.card α).choose A := by rw [card_powersetCard, card_univ]
    calc (Fintype.card α).choose A = ∑ _U ∈ 𝒰, 1 := by rw [sum_const, smul_eq_mul, mul_one, hU]
      _ ≤ ∑ U ∈ 𝒰, #(𝒯.filter fun t ↦ verts t ⊆ U) := sum_le_sum fun U hU ↦ by
          rcases hcov U hU with ⟨t, ht, hsub⟩
          exact card_pos.mpr ⟨t, mem_filter.mpr ⟨ht, hsub⟩⟩
  have h2 : ∑ U ∈ 𝒰, #(𝒯.filter fun t ↦ verts t ⊆ U) =
      #𝒯 * (Fintype.card α - k).choose (A - k) := by
    simp_rw [card_filter]
    rw [sum_comm]
    have hin : ∀ t ∈ 𝒯, (∑ U ∈ 𝒰, if verts t ⊆ U then 1 else 0) =
        (Fintype.card α - k).choose (A - k) := fun t ht ↦ by
      rw [← card_filter]
      have hc := card_supersets_powersetCard (verts t) (A := A) (by rw [hk t ht]; exact hkA)
      rwa [hk t ht] at hc
    rw [sum_congr rfl hin, sum_const, smul_eq_mul]
  have hpos : 0 < (Fintype.card α - k).choose (A - k) := Nat.choose_pos (by omega)
  have hmul : (Fintype.card α).choose A * A.choose k ≤
      #𝒯 * (Fintype.card α - k).choose (A - k) * A.choose k :=
    Nat.mul_le_mul_right _ (h1.trans_eq h2)
  rw [Nat.choose_mul hkA] at hmul
  exact Nat.le_of_mul_le_mul_right (by linarith) hpos

private lemma exists_fiber_card_ge {α β : Type*} [DecidableEq β]
    {s : Finset α} {t : Finset β} (f : α → β) (hf : ∀ a ∈ s, f a ∈ t)
    {k : ℕ} (ht : t.Nonempty) (hcard : #t * k ≤ #s) :
    ∃ b ∈ t, k ≤ #(s.filter fun a ↦ f a = b) := by
  by_contra h
  push Not at h
  have hlt := sum_lt_sum_of_nonempty ht fun b hb ↦ h b hb
  rw [← card_eq_sum_card_fiberwise hf, sum_const, smul_eq_mul] at hlt
  omega

private lemma exists_fiber_card_gt {α β : Type*} [DecidableEq β]
    {s : Finset α} {t : Finset β} (f : α → β) (hf : ∀ a ∈ s, f a ∈ t)
    {k : ℕ} (hcard : #t * k < #s) :
    ∃ b ∈ t, k + 1 ≤ #(s.filter fun a ↦ f a = b) := by
  by_contra h
  push Not at h
  have hle : ∑ b ∈ t, #(s.filter fun a ↦ f a = b) ≤ ∑ _b ∈ t, k :=
    sum_le_sum fun b hb ↦ by have := h b hb; omega
  rw [← card_eq_sum_card_fiberwise hf, sum_const, smul_eq_mul] at hle
  omega

private lemma exists_frequent_color {α κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (s : Finset α) (φ : α → κ) :
    ∃ c : κ, #s ≤ Fintype.card κ * #(s.filter fun a ↦ φ a = c) := by
  by_contra h
  push Not at h
  have hlt := sum_lt_sum_of_nonempty (univ_nonempty (α := κ)) fun c _ ↦ h c
  rw [← mul_sum, ← card_eq_sum_card_fiberwise (fun _ _ ↦ mem_univ _), sum_const, smul_eq_mul,
    card_univ] at hlt
  omega

private lemma embeds_tripartite_of_sets {V : Type*} [DecidableEq V]
    {H : TauCeti.UniformHypergraph 3 V} {a b c : ℕ} {A B D : Finset V}
    (hA : #A = a) (hB : #B = b) (hD : #D = c)
    (hAB : Disjoint A B) (hAD : Disjoint A D) (hBD : Disjoint B D)
    (hedges : ∀ x ∈ A, ∀ y ∈ B, ∀ z ∈ D, ({x, y, z} : Finset V) ∈ H.edges) :
    (completeMultipartite ![a, b, c]).Embeds H := by
  rw [embeds_completeMultipartite_iff]
  let eA : Fin a ≃ A := (Fintype.equivFinOfCardEq (by simp [hA])).symm
  let eB : Fin b ≃ B := (Fintype.equivFinOfCardEq (by simp [hB])).symm
  let eD : Fin c ≃ D := (Fintype.equivFinOfCardEq (by simp [hD])).symm
  let f : (Σ i : Fin 3, Fin (![a, b, c] i)) → V := fun ⟨i, x⟩ ↦
    match i with | 0 => (eA x).1 | 1 => (eB x).1 | 2 => (eD x).1
  refine ⟨f, ?_, fun g ↦ ?_⟩
  · rintro ⟨i, x⟩ ⟨j, y⟩ hxy
    fin_cases i <;> fin_cases j <;>
      simp only [f, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hxy ⊢
    · exact Sigma.ext rfl (heq_of_eq (eA.injective (Subtype.ext hxy)))
    · exact absurd (hxy ▸ (eB y).2) (Finset.disjoint_left.mp hAB (eA x).2)
    · exact absurd (hxy ▸ (eD y).2) (Finset.disjoint_left.mp hAD (eA x).2)
    · exact absurd (hxy.symm ▸ (eB x).2) (Finset.disjoint_left.mp hAB (eA y).2)
    · exact Sigma.ext rfl (heq_of_eq (eB.injective (Subtype.ext hxy)))
    · exact absurd (hxy ▸ (eD y).2) (Finset.disjoint_left.mp hBD (eB x).2)
    · exact absurd (hxy.symm ▸ (eD x).2) (Finset.disjoint_left.mp hAD (eA y).2)
    · exact absurd (hxy.symm ▸ (eD x).2) (Finset.disjoint_left.mp hBD (eB y).2)
    · exact Sigma.ext rfl (heq_of_eq (eD.injective (Subtype.ext hxy)))
  · have himg : (univ.image fun i : Fin 3 ↦ f ⟨i, g i⟩) =
        {(eA (g 0)).1, (eB (g 1)).1, (eD (g 2)).1} := by
      ext v
      simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
      exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [f, ← hi],
        fun h ↦ h.elim (fun h ↦ ⟨0, h.symm⟩) (fun h ↦ h.elim (fun h ↦ ⟨1, h.symm⟩)
          (fun h ↦ ⟨2, h.symm⟩))⟩
    rw [himg]
    exact hedges _ (eA (g 0)).2 _ (eB (g 1)).2 _ (eD (g 2)).2

private lemma exists_sets_of_isEmbed_tripartite {V : Type*} [DecidableEq V]
    {H : TauCeti.UniformHypergraph 3 V} {a b c : ℕ}
    {f : (Σ i : Fin 3, Fin (![a, b, c] i)) → V}
    (hf : (completeMultipartite ![a, b, c]).IsEmbed H f) :
    ∃ A B D : Finset V, #A = a ∧ #B = b ∧ #D = c ∧
      Disjoint A B ∧ Disjoint A D ∧ Disjoint B D ∧ A ∪ (B ∪ D) = univ.image f ∧
      ∀ x ∈ A, ∀ y ∈ B, ∀ z ∈ D, ({x, y, z} : Finset V) ∈ H.edges := by
  rw [isEmbed_iff, isHom_iff] at hf
  rcases hf with ⟨hfinj, hfed⟩
  let part : (i : Fin 3) → Finset V := fun i ↦ univ.image fun x : Fin (![a, b, c] i) ↦ f ⟨i, x⟩
  have hcard : ∀ i : Fin 3, #(part i) = ![a, b, c] i := fun i ↦ by
    rw [card_image_of_injective _ (fun x y h ↦ eq_of_heq (Sigma.ext_iff.mp (hfinj h)).2),
      card_fin]
  have hdisj : ∀ i j : Fin 3, i ≠ j → Disjoint (part i) (part j) := fun i j hij ↦
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      rcases mem_image.mp h1 with ⟨x, _, rfl⟩
      rcases mem_image.mp h2 with ⟨y, _, hy⟩
      exact hij (congrArg Sigma.fst (hfinj hy)).symm
  refine ⟨part 0, part 1, part 2, hcard 0, hcard 1, hcard 2,
    hdisj 0 1 (by decide), hdisj 0 2 (by decide), hdisj 1 2 (by decide),
    ?_, fun x hx y hy z hz ↦ ?_⟩
  · ext u
    simp only [part, mem_union, mem_image, mem_univ, true_and]
    constructor
    · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩)
      · exact ⟨⟨0, t⟩, rfl⟩
      · exact ⟨⟨1, t⟩, rfl⟩
      · exact ⟨⟨2, t⟩, rfl⟩
    · rintro ⟨⟨i, t⟩, rfl⟩
      fin_cases i
      · exact Or.inl ⟨t, rfl⟩
      · exact Or.inr (Or.inl ⟨t, rfl⟩)
      · exact Or.inr (Or.inr ⟨t, rfl⟩)
  · rcases mem_image.mp hx with ⟨xa, _, rfl⟩
    rcases mem_image.mp hy with ⟨xb, _, rfl⟩
    rcases mem_image.mp hz with ⟨xc, _, rfl⟩
    let g : (i : Fin 3) → Fin (![a, b, c] i) := fun i ↦
      match i with | 0 => xa | 1 => xb | 2 => xc
    have hemem : (univ.image fun i : Fin 3 ↦ (⟨i, g i⟩ : Σ i : Fin 3, Fin (![a, b, c] i))) ∈
        (completeMultipartite ![a, b, c]).edges :=
      (mem_completeMultipartite_edges_iff _).mpr ⟨g, rfl⟩
    have hmem := hfed _ hemem
    rw [Finset.image_image] at hmem
    convert hmem using 1
    ext u
    simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton, Function.comp_apply]
    exact ⟨fun h ↦ h.elim (fun h ↦ ⟨0, h.symm⟩) (fun h ↦ h.elim (fun h ↦ ⟨1, h.symm⟩)
      (fun h ↦ ⟨2, h.symm⟩)), fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [g, ← hi]⟩

private lemma lift_embed_of_subset {W : Type*} [Fintype W] {H : TauCeti.UniformHypergraph 3 W}
    {A N : ℕ} {U : Finset (Fin N)} (e : Fin A ≃ U) {c : Finset (Fin N) → Bool} {b : Bool}
    (hE : H.Embeds ((Kn3 A).colorClass (fun S ↦ c (S.image fun x ↦ (e x).1)) b)) :
    ∃ f : W → Fin N, H.IsEmbed ((Kn3 N).colorClass c b) f ∧ univ.image f ⊆ U := by
  let ι : Fin A → Fin N := fun x ↦ (e x).1
  have hι : Function.Injective ι := fun x y hxy ↦ e.injective (Subtype.ext hxy)
  rcases embeds_iff.mp hE with ⟨f, hf⟩
  rw [isEmbed_iff, isHom_iff] at hf
  refine ⟨ι ∘ f, isEmbed_iff.mpr ⟨hι.comp hf.1, isHom_iff.mpr fun S hS ↦ ?_⟩, fun x hx ↦ ?_⟩
  · have hSf := hf.2 S hS
    rw [mem_edges_colorClass_iff, mem_edges_complete] at hSf ⊢
    rw [← Finset.image_image]
    exact ⟨by rw [card_image_of_injective _ hι, hSf.1], hSf.2⟩
  · rcases mem_image.mp hx with ⟨w, _, rfl⟩; exact (e (f w)).2

private lemma ramsey_subset_dichotomy {W₀ W₁ : Type*} [Fintype W₀] [Fintype W₁]
    {H₀ : TauCeti.UniformHypergraph 3 W₀} {H₁ : TauCeti.UniformHypergraph 3 W₁}
    {N : ℕ} (c : Finset (Fin N) → Bool) {U : Finset (Fin N)} (hU : #U = ramsey3 H₀ H₁) :
    (∃ f : W₀ → Fin N, H₀.IsEmbed ((Kn3 N).colorClass c false) f ∧ univ.image f ⊆ U) ∨
    (∃ g : W₁ → Fin N, H₁.IsEmbed ((Kn3 N).colorClass c true) g ∧ univ.image g ⊆ U) := by
  let e : Fin (ramsey3 H₀ H₁) ≃ U := (Fintype.equivFinOfCardEq (by simp [hU])).symm
  exact (isEdgeRamsey₂_iff.mp (isEdgeRamsey₂_complete_edgeRamseyNumber₂ H₀ H₁)
    (fun S ↦ c (S.image fun x ↦ (e x).1))).imp (lift_embed_of_subset e) (lift_embed_of_subset e)

/-! ### Supersaturation for $K_{n,n,n}^{(3)}$ vs. $K_{1,n,n}^{(3)}$ -/

private lemma ramsey3_le_of_lt_K1nn_verts {V : Type*} [Finite V]
    (H : TauCeti.UniformHypergraph 3 V) (n : ℕ) (hA : ramsey3 H (K1nn n) < 2 * n + 1) :
    ramsey3 H (Knnn n) ≤ ramsey3 H (K1nn n) := by
  classical
  rcases isEdgeRamsey₂_iff.mp (isEdgeRamsey₂_complete_edgeRamseyNumber₂ H (K1nn n))
      (fun _ ↦ true) with hH | hK
  · rcases embeds_iff.mp hH with ⟨f, hf⟩
    rw [isEmbed_iff, isHom_iff] at hf
    have hempty : H.edges = ∅ := eq_empty_iff_forall_notMem.mpr fun e he ↦
      Bool.noConfusion (mem_edges_colorClass_iff.mp (hf.2 e he)).2
    rw [edgeRamseyNumber₂_le_iff, isEdgeRamsey₂_iff]
    exact fun _ ↦ Or.inl <| embeds_iff.mpr ⟨f, isEmbed_iff.mpr
      ⟨hf.1, isHom_iff.mpr fun e he ↦ by simp [hempty] at he⟩⟩
  · exfalso
    rcases embeds_iff.mp hK with ⟨g, hg⟩
    have hcard := Fintype.card_le_of_injective g (isEmbed_iff.mp hg).1
    rw [card_tripartite_verts, Fintype.card_fin] at hcard
    change 1 + n + n ≤ ramsey3 H (K1nn n) at hcard; omega

/-- Supersaturation reduction from $K_{n,n,n}^{(3)}$ to $K_{1,n,n}^{(3)}$: for every $3$-uniform
hypergraph $H$ and $n \in \mathbb{N}$, $r(H, K_{n,n,n}^{(3)}) \le r(H, K_{1,n,n}^{(3)})^{3n}$. -/
theorem ramsey3_Knnn_le_K1nn_pow {V : Type*} [Finite V]
    (H : TauCeti.UniformHypergraph 3 V) (n : ℕ) :
    ramsey3 H (Knnn n) ≤ (ramsey3 H (K1nn n)) ^ (3 * n) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  set A := ramsey3 H (K1nn n)
  by_cases hn0 : n = 0
  · subst hn0
    have h0 : ramsey3 H (Knnn 0) ≤ 0 := edgeRamseyNumber₂_le_iff.mpr <| isEdgeRamsey₂_iff.mpr
      fun _ ↦ Or.inr (embeds_tripartite_of_sets (A := ∅) (B := ∅) (D := ∅)
        rfl rfl rfl (by simp) (by simp) (by simp) (by simp))
    omega
  by_cases hn1 : n = 1
  · subst hn1
    have h1 : ramsey3 H (Knnn 1) ≤ A := edgeRamseyNumber₂_le_iff.mpr <| isEdgeRamsey₂_iff.mpr
      fun c ↦ by
        rcases isEdgeRamsey₂_iff.mp (isEdgeRamsey₂_complete_edgeRamseyNumber₂ H (K1nn 1)) c with
          hH | hK
        · exact Or.inl hH
        · rcases embeds_iff.mp hK with ⟨g, hg⟩
          rcases exists_sets_of_isEmbed_tripartite hg with
            ⟨A₀, B, D, hA₀, hB, hD, hAB, hAD, hBD, _, hed⟩
          exact Or.inr (embeds_tripartite_of_sets hA₀ hB hD hAB hAD hBD hed)
    exact h1.trans (Nat.le_self_pow (by omega) A)
  have hn2 : 2 ≤ n := by omega
  by_cases hAlt : A < 2 * n + 1
  · exact (ramsey3_le_of_lt_K1nn_verts H n hAlt).trans (Nat.le_self_pow (by omega) A)
  have hAge : 2 * n + 1 ≤ A := by omega
  set N := A ^ (3 * n)
  have hAN : A ≤ N := Nat.le_self_pow (by omega) A
  rw [edgeRamseyNumber₂_le_iff, isEdgeRamsey₂_iff]
  intro c
  by_cases hH : H.Embeds ((Kn3 N).colorClass c false)
  · exact Or.inl hH
  right
  let P : Finset (Finset (Fin N)) := univ.powersetCard n
  let pairs := (P ×ˢ P).filter fun p ↦ Disjoint p.1 p.2
  let 𝒯 := (univ ×ˢ pairs).filter fun t ↦
    t.1 ∉ t.2.1 ∧ t.1 ∉ t.2.2 ∧ ∀ b ∈ t.2.1, ∀ d ∈ t.2.2, c {t.1, b, d} = true
  have hT_choose : N.choose (2 * n + 1) ≤ #𝒯 * A.choose (2 * n + 1) := by
    simpa [Fintype.card_fin] using choose_le_mul_choose_of_cover (𝒯 := 𝒯)
      (fun t ↦ insert t.1 (t.2.1 ∪ t.2.2)) (k := 2 * n + 1) (A := A)
      (fun t ht ↦ by
        simp only [𝒯, pairs, P, mem_filter, mem_product, mem_univ, true_and, mem_powersetCard,
          subset_univ] at ht
        rw [card_insert_of_notMem (by simp [ht.2.1, ht.2.2.1]), card_union_of_disjoint ht.1.2,
          ht.1.1.1, ht.1.1.2]; omega)
      hAge (by simpa [Fintype.card_fin] using hAN)
      (fun U hU ↦ by
        rw [mem_powersetCard] at hU
        rcases ramsey_subset_dichotomy (H₀ := H) (H₁ := K1nn n) c hU.2 with
          ⟨f, hf, _⟩ | ⟨g, hg, hgU⟩
        · exact absurd hf.embeds hH
        · rcases exists_sets_of_isEmbed_tripartite hg with
            ⟨A₀, B, D, hA₀, hB, hD, hAB, hAD, hBD, himg, hed⟩
          rcases card_eq_one.mp hA₀ with ⟨v, rfl⟩
          refine ⟨(v, (B, D)), ?_, by simpa [singleton_union] using himg.trans_subset hgU⟩
          simp only [𝒯, pairs, P, mem_filter, mem_product, mem_univ, true_and, mem_powersetCard,
            subset_univ]
          exact ⟨⟨⟨hB, hD⟩, hBD⟩, Finset.disjoint_left.mp hAB (mem_singleton_self v),
            Finset.disjoint_left.mp hAD (mem_singleton_self v), fun b hb d hd ↦
              (mem_edges_colorClass_iff.mp (hed v (mem_singleton_self v) b hb d hd)).2⟩)
  have hpairs_card : #pairs = N.choose (2 * n) * (2 * n).choose n := by
    have hbi : pairs = P.biUnion fun B ↦ ((univ \ B).powersetCard n).image fun D ↦ (B, D) := by
      ext ⟨B, D⟩
      simp only [pairs, P, mem_filter, mem_product, mem_powersetCard, subset_univ, true_and,
        mem_biUnion, mem_image, Prod.mk.injEq]
      exact ⟨fun ⟨⟨hB, hD⟩, hBD⟩ ↦ ⟨B, hB, D,
          ⟨fun x hx ↦ mem_sdiff.mpr ⟨mem_univ _, Finset.disjoint_right.mp hBD hx⟩, hD⟩, rfl, rfl⟩,
        fun ⟨_, hB', _, ⟨hsub, hD'⟩, h1, h2⟩ ↦ h1 ▸ h2 ▸
          ⟨⟨hB', hD'⟩, Finset.disjoint_right.mpr fun x hx ↦ (mem_sdiff.mp (hsub hx)).2⟩⟩
    rw [hbi, card_biUnion (fun B₁ _ B₂ _ hne ↦ Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      rcases mem_image.mp h1 with ⟨_, _, rfl⟩; rcases mem_image.mp h2 with ⟨_, _, h⟩
      exact hne (Prod.mk.inj h).1.symm)]
    have hin : ∀ B ∈ P, #(((univ \ B).powersetCard n).image fun D ↦ (B, D)) = (N - n).choose n :=
      fun B hB ↦ by
        rw [mem_powersetCard] at hB
        rw [card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), card_powersetCard,
          card_sdiff_of_subset (subset_univ B), card_univ, Fintype.card_fin, hB.2]
    rw [sum_congr rfl hin, sum_const, smul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin]
    have hcm := Nat.choose_mul (n := N) (k := 2 * n) (s := n) (by omega)
    rw [show 2 * n - n = n by omega] at hcm; linarith
  have hpigeon : #pairs * (n - 1) < #𝒯 := by
    by_contra hTle; push Not at hTle
    have hstep1 : N.choose (2 * n) * (N - 2 * n) ≤
        (2 * n + 1) * (n - 1) * N.choose (2 * n) * (2 * n).choose n * A.choose (2 * n + 1) := by
      calc N.choose (2 * n) * (N - 2 * n) = N.choose (2 * n + 1) * (2 * n + 1) :=
            (Nat.choose_succ_right_eq N (2 * n)).symm
        _ ≤ (#pairs * (n - 1)) * A.choose (2 * n + 1) * (2 * n + 1) :=
            Nat.mul_le_mul_right _ (hT_choose.trans (Nat.mul_le_mul_right _ hTle))
        _ = _ := by rw [hpairs_card]; ring
    have hstep2 : N - 2 * n ≤ (2 * n + 1) * (n - 1) * (2 * n).choose n * A.choose (2 * n + 1) :=
      Nat.le_of_mul_le_mul_right (by linarith) (Nat.choose_pos (show 2 * n ≤ N by omega))
    have hfac_id : n.factorial * n.factorial * ((2 * n + 1) * (2 * n).choose n) =
        (2 * n + 1).factorial := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
      rw [show 2 * n - n = n by omega] at h1; rw [Nat.factorial_succ]; nlinarith
    have hstep3 : n.factorial * n.factorial * (N - 2 * n) ≤ (n - 1) * A ^ (2 * n + 1) :=
      calc n.factorial * n.factorial * (N - 2 * n)
          ≤ (n - 1) * (n.factorial * n.factorial * ((2 * n + 1) * (2 * n).choose n) *
              A.choose (2 * n + 1)) := by
            have := Nat.mul_le_mul_left (n.factorial * n.factorial) hstep2; linarith
        _ = (n - 1) * A.descFactorial (2 * n + 1) := by
            rw [hfac_id, Nat.descFactorial_eq_factorial_mul_choose]
        _ ≤ (n - 1) * A ^ (2 * n + 1) := Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)
    have hN_big : A ^ (2 * n + 1) < N - 2 * n := by
      have h2n : 2 * n < A ^ (2 * n + 1) :=
        lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) A)
      have h5 : 5 * A ^ (2 * n + 1) ≤ N :=
        (Nat.mul_le_mul_right _ (by omega : 5 ≤ A)).trans
          ((by rw [mul_comm, ← pow_succ] : A * A ^ (2 * n + 1) = A ^ (2 * n + 2)).le.trans
            (Nat.pow_le_pow_right (by omega) (by omega)))
      omega
    have hfac_ge : n - 1 ≤ n.factorial * n.factorial := (Nat.sub_le n 1).trans
      ((Nat.self_le_factorial n).trans (Nat.le_mul_of_pos_right _ (Nat.factorial_pos n)))
    have hstrict := (Nat.mul_le_mul_right (A ^ (2 * n + 1)) hfac_ge).trans_lt
      (Nat.mul_lt_mul_of_pos_left hN_big (Nat.mul_pos (Nat.factorial_pos n) (Nat.factorial_pos n)))
    omega
  obtain ⟨⟨B, D⟩, hBDmem, hfiber⟩ := exists_fiber_card_gt Prod.snd
    (fun t ht ↦ (mem_product.mp (mem_filter.mp ht).1).2) hpigeon
  let Vset : Finset (Fin N) := (𝒯.filter fun t ↦ t.2 = (B, D)).image Prod.fst
  have hVcard : n ≤ #Vset := by
    rw [card_image_of_injOn fun t₁ h₁ t₂ h₂ hfst ↦
      Prod.ext hfst ((mem_filter.mp h₁).2.trans (mem_filter.mp h₂).2.symm)]
    rwa [show n - 1 + 1 = n by omega] at hfiber
  obtain ⟨Aset, hAsub, hAcard⟩ := exists_subset_card_eq hVcard
  have hA_prop : ∀ a ∈ Aset, a ∉ B ∧ a ∉ D ∧ ∀ b ∈ B, ∀ d ∈ D, c {a, b, d} = true := fun a ha ↦ by
    rcases mem_image.mp (hAsub ha) with ⟨t, ht, rfl⟩
    have htT := (mem_filter.mp (mem_filter.mp ht).1).2; rwa [(mem_filter.mp ht).2] at htT
  simp only [pairs, P, mem_filter, mem_product, mem_powersetCard, subset_univ, true_and] at hBDmem
  refine embeds_tripartite_of_sets hAcard hBDmem.1.1 hBDmem.1.2
    (Finset.disjoint_left.mpr fun v hvA hvB ↦ (hA_prop v hvA).1 hvB)
    (Finset.disjoint_left.mpr fun v hvA hvD ↦ (hA_prop v hvA).2.1 hvD)
    hBDmem.2 fun a ha b hb d hd ↦ ?_
  have hp := hA_prop a ha
  have hab : a ≠ b := fun h ↦ hp.1 (h ▸ hb)
  have had : a ≠ d := fun h ↦ hp.2.1 (h ▸ hd)
  have hbd : b ≠ d := fun h ↦ Finset.disjoint_left.mp hBDmem.2 hb (h ▸ hd)
  rw [mem_edges_colorClass_iff, mem_edges_complete]
  exact ⟨by simp [card_insert_of_notMem, hab, had, hbd], hp.2.2 b hb d hd⟩

/-! ### Shadow-increasing edge insertion -/

private lemma descFactorial_mul_pow_le {N A v : ℕ} (hvA : v ≤ A) (hAN : A ≤ N) :
    N ^ v * A.descFactorial v ≤ N.descFactorial v * A ^ v := by
  rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range]
  have h1 : N ^ v * ∏ i ∈ range v, (A - i) = ∏ i ∈ range v, (N * (A - i)) := by
    rw [prod_mul_distrib, prod_const, card_range]
  have h2 : (∏ i ∈ range v, (N - i)) * A ^ v = ∏ i ∈ range v, ((N - i) * A) := by
    rw [prod_mul_distrib, prod_const, card_range]
  rw [h1, h2]
  refine Finset.prod_le_prod fun i hi ↦ ?_
  rw [mem_range] at hi
  have hL : N * (A - i) + N * i = N * A := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
  have hR : (N - i) * A + i * A = N * A := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have hmul : i * A ≤ N * i := by rw [mul_comm N i]; exact Nat.mul_le_mul_left i hAN
  omega

private lemma le_ramsey3_of_nonempty {V : Type*} [Fintype V]
    {H : TauCeti.UniformHypergraph 3 V} (hH : H.edges.Nonempty) {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card V ≤ ramsey3 H (K1nn n) ∧ 2 * n + 1 ≤ ramsey3 H (K1nn n) := by
  classical
  have hR := isEdgeRamsey₂_iff.mp (isEdgeRamsey₂_complete_edgeRamseyNumber₂ H (K1nn n))
  constructor
  · rcases hR (fun _ ↦ false) with hE | hK
    · rcases embeds_iff.mp hE with ⟨f, hf⟩
      simpa using Fintype.card_le_of_injective f (isEmbed_iff.mp hf).1
    · exfalso
      rcases embeds_iff.mp hK with ⟨g, hg⟩
      let pt : (i : Fin 3) → Fin (![1, n, n] i) := fun i ↦
        match i with | 0 => ⟨0, by simp⟩ | 1 => ⟨0, hn⟩ | 2 => ⟨0, hn⟩
      let e₀ : Finset (Σ i : Fin 3, Fin (![1, n, n] i)) := univ.image fun i : Fin 3 ↦ ⟨i, pt i⟩
      have he₀ : e₀ ∈ (K1nn n).edges := (mem_completeMultipartite_edges_iff _).mpr ⟨pt, rfl⟩
      exact Bool.noConfusion
        (mem_edges_colorClass_iff.mp ((isHom_iff.mp (isEmbed_iff.mp hg).2) e₀ he₀)).2
  · rcases hR (fun _ ↦ true) with hE | hK
    · exfalso
      rcases embeds_iff.mp hE with ⟨f, hf⟩
      rcases hH with ⟨e, he⟩
      exact Bool.noConfusion
        (mem_edges_colorClass_iff.mp ((isHom_iff.mp (isEmbed_iff.mp hf).2) e he)).2
    · rcases embeds_iff.mp hK with ⟨g, hg⟩
      have hc := Fintype.card_le_of_injective g (isEmbed_iff.mp hg).1
      rw [card_tripartite_verts, Fintype.card_fin] at hc
      change 1 + n + n ≤ ramsey3 H (K1nn n) at hc
      omega

/-- Quantitative shadow-insertion bound: if $H$ has at least one edge, $n \ge 1$, and
$\{x, y\} \notin \partial H$ for distinct $x, y, z \in V$, then
$r(H \cup \{xyz\}, K_{1,n,n}^{(3)}) \le r(H, K_{1,n,n}^{(3)})^{2|V|}$. -/
theorem ramsey3_insertEdge_K1nn_le {V : Type*} [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph 3 V) (hH : H.edges.Nonempty)
    {n : ℕ} (hn : 1 ≤ n) {x y z : V} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hshadow : ({x, y} : Finset V) ∉ H.shadow) :
    ramsey3 (insertEdge H {x, y, z} (by simp [card_insert_of_notMem, hxy, hyz, hxz]))
      (K1nn n) ≤ (ramsey3 H (K1nn n)) ^ (2 * Fintype.card V) := by
  classical
  set v := Fintype.card V; set A := ramsey3 H (K1nn n); set N := A ^ (2 * v)
  have hxyz_card : #({x, y, z} : Finset V) = 3 := by simp [card_insert_of_notMem, hxy, hyz, hxz]
  have hv3 : 3 ≤ v := by
    have := card_le_card (subset_univ ({x, y, z} : Finset V)); rwa [hxyz_card, card_univ] at this
  obtain ⟨hvA, hnA⟩ := le_ramsey3_of_nonempty hH hn
  have hApos : 1 ≤ A := by omega
  have hAN : A ≤ N := Nat.le_self_pow (by omega) A
  rw [edgeRamseyNumber₂_le_iff, isEdgeRamsey₂_iff]
  intro c
  by_cases hK : (K1nn n).Embeds ((Kn3 N).colorClass c true)
  · exact Or.inr hK
  left
  let 𝒯 : Finset (V → Fin N) := univ.filter fun f ↦ H.IsEmbed ((Kn3 N).colorClass c false) f
  have hT_choose : N.choose v ≤ #𝒯 * A.choose v := by
    simpa [Fintype.card_fin] using choose_le_mul_choose_of_cover (𝒯 := 𝒯)
      (fun f ↦ univ.image f) (k := v) (A := A)
      (fun f hf ↦ by
        rw [card_image_of_injective _ (isEmbed_iff.mp (mem_filter.mp hf).2).1, card_univ])
      hvA (by simpa [Fintype.card_fin] using hAN)
      (fun U hU ↦ by
        rw [mem_powersetCard] at hU
        rcases ramsey_subset_dichotomy (H₀ := H) (H₁ := K1nn n) c hU.2 with
          ⟨f, hf, hfU⟩ | ⟨g, hg, _⟩
        · exact ⟨f, mem_filter.mpr ⟨mem_univ _, hf⟩, hfU⟩
        · exact absurd hg.embeds hK)
  have hT_pow : N ^ v ≤ #𝒯 * A ^ v := by
    have hdesc : N.descFactorial v ≤ #𝒯 * A.descFactorial v := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
      have := Nat.mul_le_mul_left v.factorial hT_choose; linarith
    have hmul2 : N.descFactorial v * A ^ v ≤ (#𝒯 * A ^ v) * A.descFactorial v := by
      have := Nat.mul_le_mul_right (A ^ v) hdesc; linarith
    exact Nat.le_of_mul_le_mul_right ((descFactorial_mul_pow_le hvA hAN).trans hmul2)
      (by rw [Nat.descFactorial_eq_factorial_mul_choose]
          exact Nat.mul_pos (Nat.factorial_pos v) (Nat.choose_pos hvA))
  have hT_ge : N ^ (v - 2) * A ^ (3 * v) ≤ #𝒯 := by
    have hexp : 2 * v * v = 2 * v * (v - 2) + 3 * v + v := by
      have : 2 * v * (v - 2) + 4 * v = 2 * v * v := by zify [show 2 ≤ v by omega]; ring
      omega
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.pow_pos (n := v) hApos)
    calc N ^ (v - 2) * A ^ (3 * v) * A ^ v = A ^ (2 * v * (v - 2) + 3 * v + v) := by
          rw [← pow_mul, ← pow_add, ← pow_add]
      _ = N ^ v := by rw [← hexp, pow_mul]
      _ ≤ #𝒯 * A ^ v := hT_pow
  let Rest := {w : V // w ≠ x ∧ w ≠ y}
  have hRest_card : Fintype.card Rest = v - 2 := by
    rw [Fintype.card_subtype, show (univ.filter fun w : V ↦ w ≠ x ∧ w ≠ y) = univ \ {x, y} by
      ext; simp, card_sdiff_of_subset (subset_univ _), card_univ, card_pair hxy]
  let res : (V → Fin N) → (Rest → Fin N) := fun f w ↦ f w.1
  have hcod_card : #(univ : Finset (Rest → Fin N)) = N ^ (v - 2) := by
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, hRest_card]
  obtain ⟨g₀, _, hFcard⟩ := exists_fiber_card_ge res (fun _ _ ↦ mem_univ _)
    (by rw [← card_pos, hcod_card]; exact Nat.pow_pos (by omega)) (by rw [hcod_card]; exact hT_ge)
  let F := 𝒯.filter fun f ↦ res f = g₀
  let S := F.image fun f ↦ f x; let T := F.image fun f ↦ f y
  have hF_le_ST : #F ≤ #S * #T := by
    rw [← card_product]
    refine Finset.card_le_card_of_injOn (fun f ↦ (f x, f y))
      (fun f hf ↦ mem_product.mpr ⟨mem_image_of_mem _ hf, mem_image_of_mem _ hf⟩)
      fun f₁ h₁ f₂ h₂ heq ↦ funext fun w ↦ by
        by_cases hwx : w = x
        · exact hwx ▸ (Prod.mk.inj heq).1
        · by_cases hwy : w = y
          · exact hwy ▸ (Prod.mk.inj heq).2
          · exact congr_fun ((mem_filter.mp h₁).2.trans (mem_filter.mp h₂).2.symm) ⟨w, hwx, hwy⟩
  have hS_ge : A ^ v ≤ #S := Nat.le_of_mul_le_mul_right (by
    have hTle : #T ≤ A ^ (2 * v) := (card_le_univ T).trans (by rw [Fintype.card_fin])
    calc A ^ v * A ^ (2 * v) = A ^ (3 * v) := by rw [← pow_add]; congr 1; omega
      _ ≤ #S * #T := hFcard.trans hF_le_ST
      _ ≤ #S * A ^ (2 * v) := Nat.mul_le_mul_left _ hTle) (Nat.pow_pos hApos)
  have hT_ge' : A ^ v ≤ #T := Nat.le_of_mul_le_mul_left (by
    have hSle : #S ≤ A ^ (2 * v) := (card_le_univ S).trans (by rw [Fintype.card_fin])
    calc A ^ (2 * v) * A ^ v = A ^ (3 * v) := by rw [← pow_add]; congr 1; omega
      _ ≤ #S * #T := hFcard.trans hF_le_ST
      _ ≤ A ^ (2 * v) * #T := Nat.mul_le_mul_right _ hSle) (Nat.pow_pos hApos)
  have h2n_le : 2 * n ≤ A ^ v := le_trans (by omega) (Nat.le_self_pow (by omega) A)
  obtain ⟨S₁, hS₁sub, hS₁card⟩ := exists_subset_card_eq (show n ≤ #S by omega)
  have hTsdiff : n ≤ #(T \ S₁) := by
    have := card_sdiff_add_card_inter T S₁
    have := card_le_card (inter_subset_right (s₁ := T) (s₂ := S₁)); omega
  obtain ⟨T₁, hT₁sub, hT₁card⟩ := exists_subset_card_eq hTsdiff
  have hT₁T : T₁ ⊆ T := hT₁sub.trans sdiff_subset
  have hS₁T₁ : Disjoint S₁ T₁ := Finset.disjoint_right.mpr fun w hw ↦ (mem_sdiff.mp (hT₁sub hw)).2
  let z₀ : Fin N := g₀ ⟨z, hxz.symm, hyz.symm⟩
  have hz₀S : z₀ ∉ S := fun hz ↦ by
    rcases mem_image.mp hz with ⟨f, hf, hfx⟩; have hfT := mem_filter.mp hf
    exact hxz ((isEmbed_iff.mp (mem_filter.mp hfT.1).2).1
      (hfx.trans (congr_fun hfT.2 ⟨z, hxz.symm, hyz.symm⟩).symm))
  have hz₀T : z₀ ∉ T := fun hz ↦ by
    rcases mem_image.mp hz with ⟨f, hf, hfy⟩; have hfT := mem_filter.mp hf
    exact hyz ((isEmbed_iff.mp (mem_filter.mp hfT.1).2).1
      (hfy.trans (congr_fun hfT.2 ⟨z, hxz.symm, hyz.symm⟩).symm))
  obtain ⟨s, hs₁, t, ht₁, hred⟩ : ∃ s ∈ S₁, ∃ t ∈ T₁, c {z₀, s, t} = false := by
    by_contra hall; push Not at hall; apply hK
    refine embeds_tripartite_of_sets (A := {z₀}) (by simp) hS₁card hT₁card
      (disjoint_singleton_left.mpr fun h ↦ hz₀S (hS₁sub h))
      (disjoint_singleton_left.mpr fun h ↦ hz₀T (hT₁T h)) hS₁T₁ fun a ha s hs t ht ↦ ?_
    rw [mem_singleton.mp ha]
    have h1 : z₀ ≠ s := fun h ↦ hz₀S (h ▸ hS₁sub hs)
    have h2 : z₀ ≠ t := fun h ↦ hz₀T (h ▸ hT₁T ht)
    have h3 : s ≠ t := fun h ↦ Finset.disjoint_left.mp hS₁T₁ hs (h ▸ ht)
    rw [mem_edges_colorClass_iff, mem_edges_complete]
    refine ⟨by simp [card_insert_of_notMem, h1, h2, h3], ?_⟩
    cases hcol : c {z₀, s, t}
    · exact absurd hcol (hall s hs t ht)
    · rfl
  rcases mem_image.mp (hS₁sub hs₁) with ⟨f₁, hf₁, hf₁x⟩
  rcases mem_image.mp (hT₁T ht₁) with ⟨f₂, hf₂, hf₂y⟩
  have hf₁T := mem_filter.mp hf₁; have hf₂T := mem_filter.mp hf₂
  have hf₁emb := isEmbed_iff.mp (mem_filter.mp hf₁T.1).2
  have hf₂emb := isEmbed_iff.mp (mem_filter.mp hf₂T.1).2
  have hst : s ≠ t := fun h ↦ Finset.disjoint_left.mp hS₁T₁ hs₁ (h ▸ ht₁)
  let f : V → Fin N := fun w ↦ if w = x then s else if w = y then t else f₁ w
  have hf_eq1 : ∀ w, w ≠ y → f w = f₁ w := fun w hwy ↦ by
    simp only [f, hwy, ↓reduceIte]; split_ifs with hwx; exacts [hwx ▸ hf₁x.symm, rfl]
  have hf_eq2 : ∀ w, w ≠ x → f w = f₂ w := fun w hwx ↦ by
    simp only [f, hwx, ↓reduceIte]; split_ifs with hwy
    exacts [hwy ▸ hf₂y.symm, congr_fun (hf₁T.2.trans hf₂T.2.symm) ⟨w, hwx, hwy⟩]
  refine embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨fun u₁ u₂ hu ↦ ?_, isHom_iff.mpr fun e he ↦ ?_⟩⟩
  · by_cases h1x : u₁ = x
    · by_cases h2x : u₂ = x
      · exact h1x.trans h2x.symm
      · by_cases h2y : u₂ = y
        · simp only [f, h1x, h2y, hxy.symm, ↓reduceIte] at hu; exact absurd hu hst
        · rw [hf_eq1 u₁ (h1x ▸ hxy), hf_eq1 u₂ h2y] at hu; exact hf₁emb.1 hu
    · by_cases h1y : u₁ = y
      · by_cases h2x : u₂ = x
        · simp only [f, h1y, h2x, hxy.symm, ↓reduceIte] at hu; exact absurd hu.symm hst
        · rw [hf_eq2 u₁ h1x, hf_eq2 u₂ h2x] at hu; exact hf₂emb.1 hu
      · by_cases h2x : u₂ = x
        · rw [hf_eq1 u₁ h1y, hf_eq1 u₂ (h2x ▸ hxy)] at hu; exact hf₁emb.1 hu
        · rw [hf_eq2 u₁ h1x, hf_eq2 u₂ h2x] at hu; exact hf₂emb.1 hu
  · rw [insertEdge, mem_insertEdge_edges_iff] at he
    rcases he with rfl | heH
    · have hfz : f z = z₀ :=
        (hf_eq1 z hyz.symm).trans (congr_fun hf₁T.2 ⟨z, hxz.symm, hyz.symm⟩)
      have himg : ({x, y, z} : Finset V).image f = {z₀, s, t} := by
        ext u; simp only [mem_image, mem_insert, mem_singleton]
        refine ⟨fun ⟨w, hw, hwu⟩ ↦ ?_, fun hu ↦ ?_⟩
        · rcases hw with rfl | rfl | rfl <;> simp [← hwu, f, hxy.symm, hfz]
        · rcases hu with rfl | rfl | rfl
          exacts [⟨z, Or.inr (Or.inr rfl), hfz⟩, ⟨x, Or.inl rfl, by simp [f]⟩,
            ⟨y, Or.inr (Or.inl rfl), by simp [f, hxy.symm]⟩]
      rw [himg, mem_edges_colorClass_iff, mem_edges_complete]
      have hz₀s : z₀ ≠ s := fun h ↦ hz₀S (h ▸ hS₁sub hs₁)
      have hz₀t : z₀ ≠ t := fun h ↦ hz₀T (h ▸ hT₁T ht₁)
      exact ⟨by simp [card_insert_of_notMem, hz₀s, hz₀t, hst], hred⟩
    · by_cases hy : y ∈ e
      · have hx : x ∉ e := fun hxe ↦ hshadow <| (mem_shadow_iff (by omega)).mpr
          ⟨card_pair hxy, e, heH, fun u hu ↦ by
            simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption⟩
        rw [image_congr fun w hw ↦ hf_eq2 w fun h ↦ hx (h ▸ hw)]
        exact (isHom_iff.mp hf₂emb.2) e heH
      · rw [image_congr fun w hw ↦ hf_eq1 w fun h ↦ hy (h ▸ hw)]
        exact (isHom_iff.mp hf₁emb.2) e heH

private lemma ramsey3_singleEdge_K1nn_le {V : Type*} [Fintype V] [DecidableEq V]
    {e : Finset V} (he : #e = 3) (n : ℕ) :
    ramsey3 (insertEdge (TauCeti.UniformHypergraph.empty 3 V) e he) (K1nn n) ≤
      Fintype.card V + (2 * n + 1) := by
  classical
  set N := Fintype.card V + (2 * n + 1)
  rw [edgeRamseyNumber₂_le_iff, isEdgeRamsey₂_iff]
  intro c
  by_cases hred : ∃ e₀ : Finset (Fin N), #e₀ = 3 ∧ c e₀ = false
  · left; rcases hred with ⟨e₀, he₀, hc₀⟩
    have hcompl : #(univ \ e) ≤ #(univ \ e₀) := by
      rw [card_sdiff_of_subset (subset_univ e), card_sdiff_of_subset (subset_univ e₀),
        card_univ, card_univ, Fintype.card_fin, he, he₀]; omega
    obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq hcompl
    let φ₁ : ↥e ≃ ↥e₀ :=
      (Fintype.equivFinOfCardEq (show Fintype.card ↥e = 3 by rw [Fintype.card_coe, he])).trans
        (Fintype.equivFinOfCardEq (show Fintype.card ↥e₀ = 3 by rw [Fintype.card_coe, he₀])).symm
    let φ₂ : ↥(univ \ e) ≃ ↥T :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe (univ \ e))).trans
        (Fintype.equivFinOfCardEq (show Fintype.card ↥T = #(univ \ e) by
          rw [Fintype.card_coe, hTcard])).symm
    let f : V → Fin N := fun w ↦
      if hw : w ∈ e then (φ₁ ⟨w, hw⟩).1 else (φ₂ ⟨w, mem_sdiff.mpr ⟨mem_univ _, hw⟩⟩).1
    have hdisj : Disjoint e₀ T := Finset.disjoint_right.mpr fun u hu ↦ (mem_sdiff.mp (hTsub hu)).2
    refine embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨fun u₁ u₂ hu ↦ ?_, isHom_iff.mpr fun f' hf' ↦ ?_⟩⟩
    · by_cases h1 : u₁ ∈ e <;> by_cases h2 : u₂ ∈ e <;> simp only [f, h1, h2, ↓reduceDIte] at hu
      · exact congrArg Subtype.val (φ₁.injective (Subtype.ext hu))
      · exact absurd (hu ▸ (φ₂ ⟨u₂, mem_sdiff.mpr ⟨mem_univ _, h2⟩⟩).2)
          (Finset.disjoint_left.mp hdisj (φ₁ ⟨u₁, h1⟩).2)
      · exact absurd (hu.symm ▸ (φ₂ ⟨u₁, mem_sdiff.mpr ⟨mem_univ _, h1⟩⟩).2)
          (Finset.disjoint_left.mp hdisj (φ₁ ⟨u₂, h2⟩).2)
      · exact congrArg Subtype.val (φ₂.injective (Subtype.ext hu))
    · rw [insertEdge, mem_insertEdge_edges_iff, edges_empty] at hf'
      rcases hf' with rfl | hf'
      · have himg : f'.image f = e₀ := by
          ext u; simp only [mem_image]
          refine ⟨fun ⟨w, hw, hw'⟩ ↦ ?_, fun hu ↦ ⟨(φ₁.symm ⟨u, hu⟩).1, (φ₁.symm ⟨u, hu⟩).2,
            by simp [f, (φ₁.symm ⟨u, hu⟩).2]⟩⟩
          simp only [f, hw, ↓reduceDIte] at hw'; exact hw' ▸ (φ₁ ⟨w, hw⟩).2
        rw [himg, mem_edges_colorClass_iff, mem_edges_complete]; exact ⟨he₀, hc₀⟩
      · exact absurd hf' (notMem_empty _)
  · right; push Not at hred
    let eqv := Fintype.equivFin (Σ i : Fin 3, Fin (![1, n, n] i))
    let ι : (Σ i : Fin 3, Fin (![1, n, n] i)) → Fin N := fun x ↦
      ⟨(eqv x).1, by have h1 := (eqv x).2; have h2 := card_tripartite_verts 1 n n; omega⟩
    have hι : Function.Injective ι := fun a b h ↦
      eqv.injective (Fin.ext (congrArg (Fin.val (n := N)) h))
    refine embeds_iff.mpr ⟨ι, isEmbed_iff.mpr ⟨hι, isHom_iff.mpr fun e' he' ↦ ?_⟩⟩
    rw [mem_edges_colorClass_iff, mem_edges_complete]
    have hc : #(e'.image ι) = 3 := by rw [card_image_of_injective _ hι, (K1nn n).edge_card e' he']
    exact ⟨hc, by cases hcol : c (e'.image ι) <;> [exact absurd hcol (hred _ hc); rfl]⟩

/-- Polynomial preservation under shadow-increasing edge insertion: if
$r(H, K_{1,n,n}^{(3)}) = n^{O(1)}$ and at least one pair among $xy, yz, zx$ lies outside
$\partial H$, then $r(H \cup \{xyz\}, K_{1,n,n}^{(3)}) = n^{O(1)}$. -/
theorem ramsey3_insertEdge_K1nn_poly {V : Type*} [Finite V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph 3 V)
    (hpoly : ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (ramsey3 H (K1nn n) : ℝ) ≤ (n : ℝ) ^ C)
    {x y z : V} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hshadow : ({x, y} : Finset V) ∉ H.shadow ∨
      ({y, z} : Finset V) ∉ H.shadow ∨ ({z, x} : Finset V) ∉ H.shadow) :
    ∃ C' : ℝ, 0 < C' ∧ ∃ n₀' : ℕ, ∀ n ≥ n₀',
      (ramsey3 (insertEdge H {x, y, z} (by simp [card_insert_of_notMem, hxy, hyz, hxz]))
        (K1nn n) : ℝ) ≤ (n : ℝ) ^ C' := by
  let _ : Fintype V := Fintype.ofFinite V
  have hxyz_card : #({x, y, z} : Finset V) = 3 := by simp [card_insert_of_notMem, hxy, hyz, hxz]
  by_cases hempty : H.edges = ∅
  · have hHeq : H = TauCeti.UniformHypergraph.empty 3 V := by ext e; simp [hempty, edges_empty]
    subst hHeq
    refine ⟨2, by norm_num, Fintype.card V + 4, fun n hn ↦ ?_⟩
    have hcast : (ramsey3 (insertEdge (TauCeti.UniformHypergraph.empty 3 V) {x, y, z} hxyz_card)
        (K1nn n) : ℝ) ≤ (Fintype.card V : ℝ) + 2 * (n : ℝ) + 1 := by
      exact_mod_cast ramsey3_singleEdge_K1nn_le hxyz_card n
    have hnn : (Fintype.card V : ℝ) + 4 ≤ (n : ℝ) := by exact_mod_cast hn
    have h2 : (Fintype.card V : ℝ) + 2 * (n : ℝ) + 1 ≤ (n : ℝ) ^ (2 : ℕ) := by nlinarith
    simpa [Real.rpow_natCast] using hcast.trans h2
  · have hHne : H.edges.Nonempty := nonempty_iff_ne_empty.mpr hempty
    have hle_pow : ∀ n ≥ 1,
        ramsey3 (insertEdge H {x, y, z} hxyz_card) (K1nn n) ≤
          (ramsey3 H (K1nn n)) ^ (2 * Fintype.card V) := fun n hn ↦ by
      rcases hshadow with hs | hs | hs
      · exact ramsey3_insertEdge_K1nn_le H hHne hn hxy hyz hxz hs
      · have hset : ({x, y, z} : Finset V) = {y, z, x} := by ext w; simp; tauto
        convert ramsey3_insertEdge_K1nn_le H hHne hn hyz hxz.symm hxy.symm hs using 2
        ext e; simp [insertEdge, hset]
      · have hset : ({x, y, z} : Finset V) = {z, x, y} := by ext w; simp; tauto
        convert ramsey3_insertEdge_K1nn_le H hHne hn hxz.symm hxy hyz.symm hs using 2
        ext e; simp [insertEdge, hset]
    rcases hpoly with ⟨C, hC, n₀, hn₀⟩
    have hv3 : 3 ≤ Fintype.card V := by
      have := card_le_card (subset_univ ({x, y, z} : Finset V))
      rwa [hxyz_card, card_univ] at this
    refine ⟨C * (2 * Fintype.card V : ℕ), by positivity, max n₀ 1, fun n hn ↦ ?_⟩
    have h1 : (ramsey3 (insertEdge H {x, y, z} hxyz_card) (K1nn n) : ℝ) ≤
        ((ramsey3 H (K1nn n) : ℝ)) ^ (2 * Fintype.card V) := by
      exact_mod_cast hle_pow n (le_trans (le_max_right _ _) hn)
    have h3 : ((ramsey3 H (K1nn n) : ℝ)) ^ (2 * Fintype.card V) ≤
        ((n : ℝ) ^ C) ^ (2 * Fintype.card V) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (hn₀ n (le_trans (le_max_left _ _) hn)) _
    have h4 : ((n : ℝ) ^ C) ^ (2 * Fintype.card V) =
        (n : ℝ) ^ (C * (2 * Fintype.card V : ℕ)) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ C), ← Real.rpow_mul (Nat.cast_nonneg n)]
    exact (h1.trans h3).trans_eq h4

/-! ### Shadow-increasing $3$-graphs and $2^{O_H(n \log n)}$ supersaturation -/

/-- A $3$-uniform hypergraph is *shadow-increasing* if it can be built from the empty $3$-graph by
iteratively inserting edges that strictly increase the size of the shadow at each step. -/
inductive IsShadowIncreasing {V : Type*} [DecidableEq V] :
    TauCeti.UniformHypergraph 3 V → Prop
  | empty : IsShadowIncreasing (TauCeti.UniformHypergraph.empty 3 V)
  | insertEdge {H : TauCeti.UniformHypergraph 3 V} (e : Finset V) (he : #e = 3)
      (hH : IsShadowIncreasing H) (hinc : #H.shadow < #(insertEdge H e he).shadow) :
      IsShadowIncreasing (insertEdge H e he)

private lemma ramsey3_K1nn_poly_of_isShadowIncreasing {V : Type*} [Finite V] [DecidableEq V]
    {H : TauCeti.UniformHypergraph 3 V} (hH : IsShadowIncreasing H) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (ramsey3 H (K1nn n) : ℝ) ≤ (n : ℝ) ^ C := by
  let _ : Fintype V := Fintype.ofFinite V
  induction hH with
  | empty =>
    refine ⟨1, by norm_num, max (Fintype.card V) 1, fun n hn ↦ ?_⟩
    have hle : ramsey3 (TauCeti.UniformHypergraph.empty 3 V) (K1nn n) ≤ Fintype.card V :=
      edgeRamseyNumber₂_le_iff.mpr <| isEdgeRamsey₂_iff.mpr fun _ ↦ Or.inl <| embeds_iff.mpr
        ⟨Fintype.equivFin V, isEmbed_iff.mpr
          ⟨(Fintype.equivFin V).injective, isHom_iff.mpr fun e he ↦ by simp [edges_empty] at he⟩⟩
    have h1 : (ramsey3 (TauCeti.UniformHypergraph.empty 3 V) (K1nn n) : ℝ) ≤ Fintype.card V := by
      exact_mod_cast hle
    have h2 : (Fintype.card V : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast le_trans (le_max_left _ _) hn
    simpa using h1.trans h2
  | @insertEdge H e he _ hinc ih =>
    have hnot_sub : ¬ (insertEdge H e he).shadow ⊆ H.shadow := fun hsub ↦
      not_le_of_gt hinc (card_le_card hsub)
    rcases Finset.not_subset.mp hnot_sub with ⟨p, hp_in, hp_not⟩
    rcases mem_shadow_iff_exists_erase.mp hp_in with ⟨f, hf, z, hz, rfl⟩
    rw [insertEdge, mem_insertEdge_edges_iff] at hf
    have hfe : f = e := hf.elim id fun hfH ↦
      absurd (TauCeti.UniformHypergraph.erase_mem_shadow hfH hz) hp_not
    subst hfe
    have hcard_er : #(Finset.erase f z) = 2 := by rw [card_erase_of_mem hz, he]
    rcases card_eq_two.mp hcard_er with ⟨x, y, hxy, her⟩
    have hzx : z ≠ x := fun h ↦ (mem_erase.mp (by rw [her]; simp [h])).1 rfl
    have hzy : z ≠ y := fun h ↦ (mem_erase.mp (by rw [her]; simp [h])).1 rfl
    have hf_eq : f = {x, y, z} := by
      have := insert_erase hz
      rw [her] at this
      ext w; rw [← this]; simp only [mem_insert, mem_singleton]; tauto
    rcases ramsey3_insertEdge_K1nn_poly H ih hxy hzy.symm hzx.symm (Or.inl (by rwa [← her])) with
      ⟨C', hC', n₀', hn₀'⟩
    refine ⟨C', hC', n₀', fun n hn ↦ ?_⟩
    convert hn₀' n hn using 3
    ext e'; simp [insertEdge, hf_eq]

/-- Shadow-increasing $3$-graphs satisfy $r(H, K_{n,n,n}^{(3)}) \le 2^{O_H(n \log n)}$. -/
theorem ramsey3_Knnn_le_exp_n_log_n_of_isShadowIncreasing {V : Type*} [Finite V] [DecidableEq V]
    {H : TauCeti.UniformHypergraph 3 V} (hH : IsShadowIncreasing H) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (ramsey3 H (Knnn n) : ℝ) ≤ (2 : ℝ) ^ (C * (n : ℝ) * Real.log (n : ℝ)) := by
  rcases ramsey3_K1nn_poly_of_isShadowIncreasing hH with ⟨C, hC, n₀, hn₀⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨3 * C / Real.log 2, by positivity, max n₀ 2, fun n hn ↦ ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h1 : (ramsey3 H (Knnn n) : ℝ) ≤ ((ramsey3 H (K1nn n) : ℝ)) ^ (3 * n) := by
    exact_mod_cast ramsey3_Knnn_le_K1nn_pow H n
  have h2 : ((ramsey3 H (K1nn n) : ℝ)) ^ (3 * n) ≤ ((n : ℝ) ^ C) ^ (3 * n) :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (hn₀ n (le_trans (le_max_left _ _) hn)) _
  have h3 : ((n : ℝ) ^ C) ^ (3 * n) =
      (2 : ℝ) ^ ((3 * C / Real.log 2) * (n : ℝ) * Real.log (n : ℝ)) := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ C), ← Real.rpow_mul hn_pos.le,
      Real.rpow_def_of_pos hn_pos, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1; push_cast; field_simp [hlog2.ne']
  exact (h1.trans h2).trans_eq h3

private lemma isShadowIncreasing_of_edgeSeq {V : Type*} [DecidableEq V]
    {m : ℕ} (edgeOf : ℕ → Finset V) (hcard : ∀ k < m, #(edgeOf k) = 3)
    (hnew : ∀ k < m, ∃ p : Finset V, #p = 2 ∧ p ⊆ edgeOf k ∧ ∀ j < k, ¬ p ⊆ edgeOf j)
    {H : TauCeti.UniformHypergraph 3 V} (hH : H.edges = (range m).image edgeOf) :
    IsShadowIncreasing H := by
  have hpref : ∀ t (ht : t ≤ m),
      IsShadowIncreasing
        { edges := (range t).image edgeOf
          edge_card := fun e he ↦ by
            rcases mem_image.mp he with ⟨k, hk, rfl⟩
            exact hcard k (lt_of_lt_of_le (mem_range.mp hk) ht) } := by
    intro t ht
    induction t with
    | zero =>
      have h0 : ({ edges := (range 0).image edgeOf
                   edge_card := fun e he ↦ by simp at he } : TauCeti.UniformHypergraph 3 V) =
          TauCeti.UniformHypergraph.empty 3 V := by ext e; simp [edges_empty]
      rw [h0]
      exact IsShadowIncreasing.empty
    | succ t ih =>
      let prev : TauCeti.UniformHypergraph 3 V :=
        { edges := (range t).image edgeOf
          edge_card := fun e he ↦ by
            rcases mem_image.mp he with ⟨k, hk, rfl⟩
            exact hcard k (by rw [mem_range] at hk; omega) }
      have hstep : ({ edges := (range (t + 1)).image edgeOf
                      edge_card := fun e he ↦ by
                        rcases mem_image.mp he with ⟨k, hk, rfl⟩
                        exact hcard k (lt_of_lt_of_le (mem_range.mp hk) ht) } :
            TauCeti.UniformHypergraph 3 V) =
          insertEdge prev (edgeOf t) (hcard t (by omega)) := by
        ext e; simp [prev, insertEdge, range_add_one]
      rw [hstep]
      refine IsShadowIncreasing.insertEdge (edgeOf t) (hcard t (by omega)) (ih (by omega))
        (card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨TauCeti.UniformHypergraph.shadow_mono (edges_subset_insertEdge _ _ _), fun heq ↦ ?_⟩))
      rcases hnew t (by omega) with ⟨p, hp2, hpsub, hpnew⟩
      have hp_in : p ∈ (insertEdge prev (edgeOf t) (hcard t (by omega))).shadow :=
        (mem_shadow_iff (by omega)).mpr ⟨hp2, edgeOf t, by simp [insertEdge], hpsub⟩
      rw [← heq, mem_shadow_iff (by omega)] at hp_in
      rcases hp_in with ⟨_, e, he, hpe⟩
      rcases mem_image.mp he with ⟨j, hj, rfl⟩
      exact hpnew j (mem_range.mp hj) hpe
  have hHeq : H = { edges := (range m).image edgeOf
                    edge_card := fun e he ↦ by
                      rcases mem_image.mp he with ⟨k, hk, rfl⟩
                      exact hcard k (mem_range.mp hk) } := by ext e; simp [hH]
  rw [hHeq]
  exact hpref m le_rfl

/-- Every link of an $n$-cycle ($n \ge 3$) is shadow-increasing. -/
theorem isShadowIncreasing_linkCycle (n : ℕ) (hn : 3 ≤ n) :
    IsShadowIncreasing (linkCycle n) := by
  let edgeOf : ℕ → Finset (Option (Fin n)) := fun k ↦
    {none, some ⟨k % n, Nat.mod_lt _ (by omega)⟩, some ⟨(k + 1) % n, Nat.mod_lt _ (by omega)⟩}
  have hmod : ∀ x : ℕ, x < 2 * n → x % n = if x < n then x else x - n := fun x hx ↦ by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  refine isShadowIncreasing_of_edgeSeq (m := n) edgeOf (fun k hk ↦ ?_) (fun k hk ↦ ?_) ?_
  · have hne : (⟨k % n, Nat.mod_lt _ (by omega)⟩ : Fin n) ≠
        ⟨(k + 1) % n, Nat.mod_lt _ (by omega)⟩ := fun h ↦ by
      have hval : k % n = (k + 1) % n := congrArg Fin.val h
      rw [Nat.mod_eq_of_lt hk, hmod (k + 1) (by omega)] at hval
      split_ifs at hval <;> omega
    simp [edgeOf, card_insert_of_notMem, hne]
  · refine ⟨{some ⟨k % n, Nat.mod_lt _ (by omega)⟩, some ⟨(k + 1) % n, Nat.mod_lt _ (by omega)⟩},
      ?_, fun w hw ↦ by simp only [edgeOf, mem_insert, mem_singleton] at hw ⊢; tauto,
      fun j hjk hsub ↦ ?_⟩
    · have hne : (⟨k % n, Nat.mod_lt _ (by omega)⟩ : Fin n) ≠
          ⟨(k + 1) % n, Nat.mod_lt _ (by omega)⟩ := fun h ↦ by
        have hval : k % n = (k + 1) % n := congrArg Fin.val h
        rw [Nat.mod_eq_of_lt hk, hmod (k + 1) (by omega)] at hval
        split_ifs at hval <;> omega
      simp [card_insert_of_notMem, hne]
    · have h1 : some (⟨k % n, Nat.mod_lt _ (by omega)⟩ : Fin n) ∈ edgeOf j := hsub (by simp)
      have h2 : some (⟨(k + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) ∈ edgeOf j := hsub (by simp)
      simp only [edgeOf, mem_insert, mem_singleton, reduceCtorEq, Option.some.injEq, Fin.mk.injEq,
        false_or] at h1 h2
      rw [Nat.mod_eq_of_lt (show j < n by omega)] at h1 h2
      rw [Nat.mod_eq_of_lt (show j + 1 < n by omega)] at h1 h2
      rw [Nat.mod_eq_of_lt hk] at h1
      rw [hmod (k + 1) (by omega)] at h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> split_ifs at h2 <;> omega
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    ext e
    rw [linkCycle_def, mem_edges_linkHypergraph]
    simp only [mem_image, mem_range]
    constructor
    · rintro ⟨u, v, huv, rfl⟩
      rw [SimpleGraph.cycleGraph_adj] at huv
      have hstep : ∀ a b : Fin (m + 2), a - b = 1 → a.1 = (b.1 + 1) % (m + 2) := fun a b hab ↦ by
        have h1 : a = b + 1 := by rw [← hab]; abel
        rw [h1, Fin.val_add,
          show (1 : Fin (m + 2)).1 = 1 by simp [Nat.mod_eq_of_lt (show 1 < m + 2 by omega)]]
      rcases huv with huv | huv
      · refine ⟨v.1, v.2, ?_⟩
        have hf1 : (⟨v.1 % (m + 2), Nat.mod_lt _ (by omega)⟩ : Fin (m + 2)) = v :=
          Fin.ext (Nat.mod_eq_of_lt v.2)
        have hf2 : (⟨(v.1 + 1) % (m + 2), Nat.mod_lt _ (by omega)⟩ : Fin (m + 2)) = u :=
          Fin.ext (hstep u v huv).symm
        simp only [edgeOf, hf1, hf2]; ext w; simp; tauto
      · refine ⟨u.1, u.2, ?_⟩
        have hf1 : (⟨u.1 % (m + 2), Nat.mod_lt _ (by omega)⟩ : Fin (m + 2)) = u :=
          Fin.ext (Nat.mod_eq_of_lt u.2)
        have hf2 : (⟨(u.1 + 1) % (m + 2), Nat.mod_lt _ (by omega)⟩ : Fin (m + 2)) = v :=
          Fin.ext (hstep v u huv).symm
        simp only [edgeOf, hf1, hf2]
    · rintro ⟨k, hk, rfl⟩
      refine ⟨⟨k % (m + 2), Nat.mod_lt _ (by omega)⟩,
        ⟨(k + 1) % (m + 2), Nat.mod_lt _ (by omega)⟩, ?_, rfl⟩
      rw [SimpleGraph.cycleGraph_adj]
      right; ext
      simp only [Fin.val_sub, Nat.mod_eq_of_lt hk]
      rw [hmod (k + 1) (by omega)]
      split_ifs with hlt
      · rw [show m + 2 - k + (k + 1) = (m + 2) + 1 by omega, Nat.add_mod_left]
        simp [Nat.mod_eq_of_lt (show 1 < m + 2 by omega)]
      · rw [show k = m + 1 by omega]; simp [Nat.mod_eq_of_lt (show 1 < m + 2 by omega)]

/-- Every tight $3$-cycle $C_n^{(3)}$ with $n = 3$ or $n \ge 5$ is shadow-increasing. -/
theorem isShadowIncreasing_tightCycle (n : ℕ) (hn : n = 3 ∨ 5 ≤ n) :
    IsShadowIncreasing (TauCeti.UniformHypergraph.tightCycle 3 n (by omega)) := by
  rcases hn with rfl | hn5
  · refine isShadowIncreasing_of_edgeSeq (m := 1) (fun _ ↦ (univ : Finset (Fin 3)))
      (fun _ _ ↦ by decide)
      (fun k hk ↦ ⟨{0, 1}, by decide, subset_univ _, fun j hj ↦ by omega⟩) ?_
    ext e
    rw [mem_tightCycle_edges_iff]
    simp [cyclicArcFinset_self]
  · have hn3 : 3 ≤ n := by omega
    let edgeOf : ℕ → Finset (Fin n) := fun k ↦ cyclicArcFinset n 3 ⟨k % n, Nat.mod_lt _ (by omega)⟩
    have hmod : ∀ x : ℕ, x < 2 * n → x % n = if x < n then x else x - n := fun x hx ↦ by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    refine isShadowIncreasing_of_edgeSeq (m := n) edgeOf (fun _ _ ↦ card_cyclicArcFinset hn3 _)
      (fun k hk ↦ ?_) ?_
    · let a : Fin n := ⟨k, hk⟩
      let b : Fin n := ⟨(k + 2) % n, Nat.mod_lt _ (by omega)⟩
      have hab : a ≠ b := fun h ↦ by
        have hval : k = (k + 2) % n := congrArg Fin.val h
        rw [hmod (k + 2) (by omega)] at hval
        split_ifs at hval <;> omega
      refine ⟨{a, b}, card_pair hab, fun x hx ↦ ?_, fun j hjk hsub ↦ ?_⟩
      · simp only [mem_insert, mem_singleton] at hx
        rw [mem_cyclicArcFinset_iff]
        rcases hx with rfl | rfl
        · exact ⟨0, by omega, by simp [a, Nat.mod_eq_of_lt hk]⟩
        · exact ⟨2, by omega, by simp [b, Nat.mod_eq_of_lt hk]⟩
      · rcases mem_cyclicArcFinset_iff.mp (hsub (by simp : a ∈ ({a, b} : Finset (Fin n)))) with
          ⟨j₁, hj₁, hja⟩
        rcases mem_cyclicArcFinset_iff.mp (hsub (by simp : b ∈ ({a, b} : Finset (Fin n)))) with
          ⟨j₂, hj₂, hjb⟩
        simp only [Nat.mod_eq_of_lt (show j < n by omega), a, b] at hja hjb
        rw [hmod (j + j₁) (by omega)] at hja
        rw [hmod (j + j₂) (by omega), hmod (k + 2) (by omega)] at hjb
        split_ifs at hja hjb <;> omega
    · ext e
      rw [mem_tightCycle_edges_iff]
      simp only [mem_image, mem_range, edgeOf]
      refine ⟨fun ⟨i, hi⟩ ↦ ⟨i.1, i.2, ?_⟩,
        fun ⟨k, _, h⟩ ↦ ⟨⟨k % n, Nat.mod_lt _ (by omega)⟩, h.symm⟩⟩
      have hfin : (⟨i.1 % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = i := Fin.ext (Nat.mod_eq_of_lt i.2)
      rw [hfin, hi]

/-- Counterexample at $n = 4$: $C_4^{(3)} = K_4^{(3)}$ is not shadow-increasing, because any
$3$-edge subhypergraph on $4$ vertices already contains all $6$ shadow pairs. -/
theorem not_isShadowIncreasing_tightCycle_four :
    ¬ IsShadowIncreasing (TauCeti.UniformHypergraph.tightCycle 3 4 (by decide)) := by
  suffices h : ∀ G : TauCeti.UniformHypergraph 3 (Fin 4),
      G = TauCeti.UniformHypergraph.tightCycle 3 4 (by decide) → ¬ IsShadowIncreasing G from
    h _ rfl
  intro G hG hinc
  cases hinc with
  | empty =>
    have := congrArg (fun H ↦ #H.edges) hG
    simp [edges_empty, card_edges_tightCycle (r := 3) (m := 4) (by omega) (by omega)] at this
  | @insertEdge H e he _ hlt =>
    have hcard_eq : #(insertEdge H e he).edges = 4 := by
      rw [hG]; exact card_edges_tightCycle (r := 3) (m := 4) (by omega) (by omega)
    have hnotmem : e ∉ H.edges := fun hmem ↦ by
      have : insertEdge H e he = H := by ext f; simp [insertEdge, insert_eq_of_mem hmem]
      rw [this] at hlt; exact lt_irrefl _ hlt
    have hHcard : #H.edges = 3 := by
      rw [insertEdge, card_edges_insertEdge_of_notMem he hnotmem] at hcard_eq; omega
    have he_mem : e ∈ (univ : Finset (Fin 4)).powersetCard 3 :=
      mem_powersetCard.mpr ⟨subset_univ _, he⟩
    have hHeq : H.edges = ((univ : Finset (Fin 4)).powersetCard 3).erase e :=
      eq_of_subset_of_card_le
        (fun f hf ↦ mem_erase.mpr ⟨fun hfe ↦ hnotmem (hfe ▸ hf), H.edges_subset_powersetCard hf⟩)
        (by rw [card_erase_of_mem he_mem, hHcard]; decide)
    have h6 : #H.shadow = 6 := by
      rw [shadow_def, hHeq]
      have hall : ∀ f ∈ (univ : Finset (Fin 4)).powersetCard 3,
          #(Finset.shadow (((univ : Finset (Fin 4)).powersetCard 3).erase f)) = 6 := by decide
      exact hall e he_mem
    have hle6 : #(insertEdge H e he).shadow ≤ 6 :=
      (card_shadow_le (insertEdge H e he)).trans (by decide)
    omega

/-! ### Pair-construction Ramsey upper bound and diagonal lower bound -/

private lemma bipartite_sum_choose_le {α β : Type*}
    (A : Finset α) (B : Finset β) (R : α → β → Prop) [DecidableRel R] {r s : ℕ}
    (hfree : ∀ A' ⊆ A, ∀ B' ⊆ B, #A' = r → #B' = s → ¬ ∀ a ∈ A', ∀ b ∈ B', R a b) :
    ∑ b ∈ B, (#(A.filter fun a ↦ R a b)).choose r ≤ (s - 1) * (#A).choose r := by
  classical
  let 𝒜 : Finset (Finset α) := A.powersetCard r
  have h1 : ∑ b ∈ B, (#(A.filter fun a ↦ R a b)).choose r =
      ∑ b ∈ B, #(𝒜.filter fun U ↦ ∀ a ∈ U, R a b) := sum_congr rfl fun b _ ↦ by
    rw [← card_powersetCard]; congr 1; ext U
    simp only [𝒜, mem_powersetCard, mem_filter]
    exact ⟨fun ⟨hU, hc⟩ ↦ ⟨⟨fun a ha ↦ (mem_filter.mp (hU ha)).1, hc⟩,
        fun a ha ↦ (mem_filter.mp (hU ha)).2⟩,
      fun ⟨⟨hU, hc⟩, hR⟩ ↦ ⟨fun a ha ↦ mem_filter.mpr ⟨hU ha, hR a ha⟩, hc⟩⟩
  rw [h1]; simp_rw [card_filter]; rw [sum_comm]; simp_rw [← card_filter]
  calc ∑ U ∈ 𝒜, #(B.filter fun b ↦ ∀ a ∈ U, R a b)
      ≤ ∑ _U ∈ 𝒜, (s - 1) := sum_le_sum fun U hU ↦ by
        by_contra hgt; push Not at hgt
        obtain ⟨B', hB'sub, hB'card⟩ :=
          exists_subset_card_eq (show s ≤ #(B.filter fun b ↦ ∀ a ∈ U, R a b) by omega)
        rw [mem_powersetCard] at hU
        exact hfree U hU.1 B' (hB'sub.trans (filter_subset _ _)) hU.2 hB'card
          fun a ha b hb ↦ (mem_filter.mp (hB'sub hb)).2 a ha
    _ = (s - 1) * (#A).choose r := by rw [sum_const, smul_eq_mul, card_powersetCard, mul_comm]

private lemma bipartite_kst_exists {α β : Type*}
    (A : Finset α) (B : Finset β) (R : α → β → Prop) [DecidableRel R]
    {r s p : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hp : 1 ≤ p)
    (hE : #A * #B ≤ p * ∑ b ∈ B, #(A.filter fun a ↦ R a b))
    (hA_ge : 2 * r * p ≤ #A) (hB_ge : s * (2 * p) ^ r ≤ #B) :
    ∃ A' ⊆ A, ∃ B' ⊆ B, #A' = r ∧ #B' = s ∧ ∀ a ∈ A', ∀ b ∈ B', R a b := by
  classical
  by_contra hfree; push Not at hfree
  have hsum := bipartite_sum_choose_le A B R fun A' hA B' hB hAr hBs hall ↦ by
    rcases hfree A' hA B' hB hAr hBs with ⟨a, ha, b, hb, h⟩; exact h (hall a ha b hb)
  set E := ∑ b ∈ B, #(A.filter fun a ↦ R a b)
  have hBpos : 0 < #B := lt_of_lt_of_le (Nat.mul_pos (by omega) (Nat.pow_pos (by omega))) hB_ge
  have hBposR : (0 : ℝ) < (#B : ℝ) := by exact_mod_cast hBpos
  have hAposR : (0 : ℝ) < (#A : ℝ) := by
    have : 0 < #A := lt_of_lt_of_le (by positivity) hA_ge; exact_mod_cast this
  let d : β → ℕ := fun b ↦ #(A.filter fun a ↦ R a b)
  let z : β → ℝ := fun b ↦ max ((d b : ℝ) - (r : ℝ)) 0
  have hrpow : (#B : ℝ) ^ (r - 1) * (#B : ℝ) = (#B : ℝ) ^ r := by
    cases r with | zero => omega | succ r' => simp [pow_succ]
  have hjensen : (∑ b ∈ B, z b) ^ r ≤ (#B : ℝ) ^ (r - 1) * ∑ b ∈ B, (z b) ^ r := by
    have hmean := Real.pow_arith_mean_le_arith_mean_pow B (fun _ ↦ (1 : ℝ) / (#B : ℝ)) z
      (fun _ _ ↦ by positivity) (by rw [sum_const, nsmul_eq_mul]; field_simp [hBposR.ne'])
      (fun _ _ ↦ le_max_right _ _) r
    rw [← mul_sum, ← mul_sum, mul_pow, one_div, inv_pow, ← one_div] at hmean
    have hmul := mul_le_mul_of_nonneg_left hmean (pow_nonneg hBposR.le r)
    rw [← mul_assoc, mul_one_div_cancel (pow_pos hBposR r).ne', one_mul] at hmul
    exact hmul.trans_eq (by rw [← hrpow]; field_simp [hBposR.ne'])
  have hz_le : ∀ b ∈ B, (z b) ^ r ≤ (r.factorial : ℝ) * ((d b).choose r : ℝ) := fun b _ ↦ by
    by_cases hdb : d b ≤ r
    · have hle : (d b : ℝ) ≤ (r : ℝ) := by exact_mod_cast hdb
      rw [show z b = 0 from max_eq_right (by linarith), zero_pow (by omega)]; positivity
    · have hlt : r < d b := by omega
      have hle : (r : ℝ) ≤ (d b : ℝ) := by exact_mod_cast hlt.le
      rw [show z b = (d b : ℝ) - (r : ℝ) from max_eq_left (by linarith)]
      have hnat : (d b - r) ^ r ≤ r.factorial * (d b).choose r := by
        rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
        calc (d b - r) ^ r = ∏ _i ∈ range r, (d b - r) := by rw [prod_const, card_range]
          _ ≤ ∏ i ∈ range r, (d b - i) := Finset.prod_le_prod fun i hi ↦ by
              rw [mem_range] at hi; omega
      have hc : (((d b - r : ℕ) : ℝ)) ^ r ≤ (r.factorial : ℝ) * ((d b).choose r : ℝ) := by
        exact_mod_cast hnat
      rwa [Nat.cast_sub hlt.le] at hc
  have hE_half : (#A : ℝ) * (#B : ℝ) / (2 * (p : ℝ)) ≤ ∑ b ∈ B, z b := by
    have hER : (#A : ℝ) * (#B : ℝ) ≤ (p : ℝ) * (E : ℝ) := by exact_mod_cast hE
    have hAR : 2 * (r : ℝ) * (p : ℝ) ≤ (#A : ℝ) := by exact_mod_cast hA_ge
    have h1 : (#A : ℝ) * (#B : ℝ) / (2 * (p : ℝ)) ≤ (E : ℝ) - (r : ℝ) * (#B : ℝ) := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have hEsum : (E : ℝ) = ∑ b ∈ B, (d b : ℝ) := by exact_mod_cast rfl
    refine h1.trans <| by
      rw [hEsum, ← mul_comm (#B : ℝ), ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
      exact sum_le_sum fun _ _ ↦ le_max_left _ _
  have hrhs : ∑ b ∈ B, (z b) ^ r ≤ ((s - 1 : ℕ) : ℝ) * (#A : ℝ) ^ r := by
    have h1 : ∑ b ∈ B, (z b) ^ r ≤ (r.factorial : ℝ) * ∑ b ∈ B, ((d b).choose r : ℝ) := by
      rw [mul_sum]; exact sum_le_sum hz_le
    have h2 : ∑ b ∈ B, ((d b).choose r : ℝ) ≤ ((s - 1 : ℕ) : ℝ) * ((#A).choose r : ℝ) := by
      exact_mod_cast hsum
    have h3 : (r.factorial : ℝ) * ((#A).choose r : ℝ) ≤ (#A : ℝ) ^ r := by
      exact_mod_cast (show r.factorial * (#A).choose r ≤ (#A) ^ r by
        rw [← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow _ _)
    have h4 : ∑ b ∈ B, (z b) ^ r ≤
        ((s - 1 : ℕ) : ℝ) * ((r.factorial : ℝ) * ((#A).choose r : ℝ)) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) r.factorial]
    exact h4.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))
  have hcomb : ((#A : ℝ) * (#B : ℝ) / (2 * (p : ℝ))) ^ r ≤
      (#B : ℝ) ^ (r - 1) * (((s - 1 : ℕ) : ℝ) * (#A : ℝ) ^ r) :=
    (pow_le_pow_left₀ (by positivity) hE_half r).trans
      (hjensen.trans (mul_le_mul_of_nonneg_left hrhs (pow_nonneg hBposR.le _)))
  have hlt : (#B : ℝ) ^ (r - 1) * (((s - 1 : ℕ) : ℝ) * (#A : ℝ) ^ r) <
      ((#A : ℝ) * (#B : ℝ) / (2 * (p : ℝ))) ^ r := by
    have hs1 : ((s - 1 : ℕ) : ℝ) < (s : ℝ) := by exact_mod_cast Nat.sub_lt hs zero_lt_one
    have hBR : (s : ℝ) * (2 * (p : ℝ)) ^ r ≤ (#B : ℝ) := by exact_mod_cast hB_ge
    have hlt1 : ((s - 1 : ℕ) : ℝ) < (#B : ℝ) / (2 * (p : ℝ)) ^ r :=
      lt_of_lt_of_le hs1 ((le_div_iff₀ (by positivity)).mpr hBR)
    calc (#B : ℝ) ^ (r - 1) * (((s - 1 : ℕ) : ℝ) * (#A : ℝ) ^ r)
        = ((s - 1 : ℕ) : ℝ) * ((#B : ℝ) ^ (r - 1) * (#A : ℝ) ^ r) := by ring
      _ < ((#B : ℝ) / (2 * (p : ℝ)) ^ r) * ((#B : ℝ) ^ (r - 1) * (#A : ℝ) ^ r) :=
          mul_lt_mul_of_pos_right hlt1 (by positivity)
      _ = (#A : ℝ) ^ r * ((#B : ℝ) ^ (r - 1) * (#B : ℝ)) / (2 * (p : ℝ)) ^ r := by ring
      _ = ((#A : ℝ) * (#B : ℝ) / (2 * (p : ℝ))) ^ r := by rw [hrpow, div_pow, mul_pow, mul_pow]
  linarith

private lemma orderEmbOfFin_triple {α : Type*} [LinearOrder α] {a b c : α}
    (hab : a < b) (hbc : b < c) (he : #({a, b, c} : Finset α) = 3) :
    ({a, b, c} : Finset α).orderEmbOfFin he 0 = a ∧
    ({a, b, c} : Finset α).orderEmbOfFin he 1 = b ∧
    ({a, b, c} : Finset α).orderEmbOfFin he 2 = c := by
  set q := ({a, b, c} : Finset α).orderEmbOfFin he
  have h01 : q 0 < q 1 := q.strictMono (by decide); have h12 : q 1 < q 2 := q.strictMono (by decide)
  have hm0 : q 0 ∈ ({a, b, c} : Finset α) := orderEmbOfFin_mem _ he 0
  have hm1 : q 1 ∈ ({a, b, c} : Finset α) := orderEmbOfFin_mem _ he 1
  have hm2 : q 2 ∈ ({a, b, c} : Finset α) := orderEmbOfFin_mem _ he 2
  simp only [mem_insert, mem_singleton] at hm0 hm1 hm2
  have hac : a < c := hab.trans hbc
  rcases hm0 with h0 | h0 | h0 <;> rcases hm1 with h1 | h1 | h1 <;> rcases hm2 with h2 | h2 | h2
  all_goals rw [h0, h1] at h01; rw [h1, h2] at h12
  all_goals first
    | exact ⟨h0, h1, h2⟩
    | exact absurd h01 (lt_irrefl _) | exact absurd h12 (lt_irrefl _)
    | exact absurd h01 (lt_asymm hab) | exact absurd h01 (lt_asymm hbc)
    | exact absurd h01 (lt_asymm hac) | exact absurd h12 (lt_asymm hab)
    | exact absurd h12 (lt_asymm hbc) | exact absurd h12 (lt_asymm hac)

private lemma isPairRamsey_Knnn_explicit (n p : ℕ) (hn : 1 ≤ n) (hp : 1 ≤ p) :
    IsPairRamsey (3 * (n * (4 * p ^ 3) ^ n)) p (Knnn n) (Knnn n) := by
  set M := n * (4 * p ^ 3) ^ n; set N := 3 * M
  have hMpos : 1 ≤ M := Nat.mul_pos hn (Nat.pow_pos (by positivity))
  have _ : Nonempty (Fin p) := ⟨⟨0, by omega⟩⟩
  rw [isPairRamsey_iff]; intro f g
  let I : Finset (Fin N) :=
    (range M).attach.image fun x ↦ ⟨x.1, by have := mem_range.mp x.2; omega⟩
  let J : Finset (Fin N) :=
    (range M).attach.image fun x ↦ ⟨M + x.1, by have := mem_range.mp x.2; omega⟩
  let K : Finset (Fin N) :=
    (range M).attach.image fun x ↦ ⟨2 * M + x.1, by have := mem_range.mp x.2; omega⟩
  have hIcard : #I = M := by
    rw [card_image_of_injective _ (fun _ _ h ↦ Subtype.ext (Fin.mk.inj h)), card_attach, card_range]
  have hJcard : #J = M := by
    rw [card_image_of_injective _ (fun _ _ h ↦ Subtype.ext (by have := Fin.mk.inj h; omega)),
      card_attach, card_range]
  have hKcard : #K = M := by
    rw [card_image_of_injective _ (fun _ _ h ↦ Subtype.ext (by have := Fin.mk.inj h; omega)),
      card_attach, card_range]
  have hIJ : ∀ i ∈ I, ∀ j ∈ J, i < j := fun i hi j hj ↦ by
    rcases mem_image.mp hi with ⟨x, _, rfl⟩; rcases mem_image.mp hj with ⟨y, _, rfl⟩
    have hx := mem_range.mp x.2; exact Fin.mk_lt_mk.mpr (by omega)
  have hJK : ∀ j ∈ J, ∀ k ∈ K, j < k := fun j hj k hk ↦ by
    rcases mem_image.mp hj with ⟨x, _, rfl⟩; rcases mem_image.mp hk with ⟨y, _, rfl⟩
    have hx := mem_range.mp x.2; exact Fin.mk_lt_mk.mpr (by omega)
  rcases exists_frequent_color (I ×ˢ (J ×ˢ K)) (fun t ↦ (f {t.1, t.2.1}, f {t.1, t.2.2})) with
    ⟨⟨c₁, c₂⟩, hc12⟩
  let R₁ : Fin N → Fin N × Fin N → Prop := fun i jk ↦ f {i, jk.1} = c₁ ∧ f {i, jk.2} = c₂
  have hE1 : #I * #(J ×ˢ K) ≤ (p ^ 2) * ∑ jk ∈ J ×ˢ K, #(I.filter fun i ↦ R₁ i jk) := by
    have hfib : #((I ×ˢ (J ×ˢ K)).filter fun t ↦ (f {t.1, t.2.1}, f {t.1, t.2.2}) = (c₁, c₂)) =
        ∑ jk ∈ J ×ˢ K, #(I.filter fun i ↦ R₁ i jk) := by
      rw [card_filter, sum_product_right]
      exact sum_congr rfl fun jk _ ↦ by
        rw [card_filter]; exact sum_congr rfl fun i _ ↦ by simp [R₁, Prod.ext_iff]
    rw [← hfib, ← card_product]
    simpa [Fintype.card_prod, Fintype.card_fin, sq] using hc12
  have hI_ge : 2 * n * p ^ 2 ≤ #I := by
    rw [hIcard]
    have hp2 : 2 * p ^ 2 ≤ 4 * p ^ 3 := by
      have : p ^ 2 ≤ p ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hp
      omega
    exact (show 2 * n * p ^ 2 = n * (2 * p ^ 2) by ring).le.trans
      ((Nat.mul_le_mul_left n hp2).trans (Nat.mul_le_mul_left n (Nat.le_self_pow (by omega) _)))
  set s₁ := M * (n * (2 * p) ^ n)
  have hJK_ge : s₁ * (2 * p ^ 2) ^ n ≤ #(J ×ˢ K) := by
    rw [card_product, hJcard, hKcard]
    have heq : s₁ * (2 * p ^ 2) ^ n = M * M := by
      calc s₁ * (2 * p ^ 2) ^ n = M * (n * ((2 * p) ^ n * (2 * p ^ 2) ^ n)) := by ring
        _ = M * M := by rw [← mul_pow]; congr 3; ring
    exact heq.le
  obtain ⟨I', hI'sub, S, hSsub, hI'card, hScard, hR₁⟩ := bipartite_kst_exists I (J ×ˢ K) R₁ hn
    (Nat.mul_pos hMpos (Nat.mul_pos hn (Nat.pow_pos (by omega)))) (Nat.pow_pos hp) hE1 hI_ge hJK_ge
  let J' := S.image Prod.fst; let K' := S.image Prod.snd
  have hJ'sub : J' ⊆ J := fun j hj ↦ by
    rcases mem_image.mp hj with ⟨jk, hjk, rfl⟩; exact (mem_product.mp (hSsub hjk)).1
  have hK'sub : K' ⊆ K := fun k hk ↦ by
    rcases mem_image.mp hk with ⟨jk, hjk, rfl⟩; exact (mem_product.mp (hSsub hjk)).2
  have hS_le_JK : #S ≤ #J' * #K' := by
    rw [← card_product]
    exact card_le_card fun jk hjk ↦ mem_product.mpr ⟨mem_image_of_mem _ hjk, mem_image_of_mem _ hjk⟩
  have hJ'_ge : n * (2 * p) ^ n ≤ #J' := Nat.le_of_mul_le_mul_right (by
    have := (card_le_card hK'sub).trans_eq hKcard; nlinarith [hScard, hS_le_JK]) hMpos
  have hK'_ge : n * (2 * p) ^ n ≤ #K' := Nat.le_of_mul_le_mul_left (by
    have := (card_le_card hJ'sub).trans_eq hJcard; nlinarith [hScard, hS_le_JK]) hMpos
  rcases exists_frequent_color (J' ×ˢ K') (fun t ↦ f {t.1, t.2}) with ⟨c₃, hc₃⟩
  let R₂ : Fin N → Fin N → Prop := fun j k ↦ f {j, k} = c₃
  have hE2 : #J' * #K' ≤ p * ∑ k ∈ K', #(J'.filter fun j ↦ R₂ j k) := by
    have hfib : #((J' ×ˢ K').filter fun t ↦ f {t.1, t.2} = c₃) =
        ∑ k ∈ K', #(J'.filter fun j ↦ R₂ j k) := by
      rw [card_filter, sum_product_right]; exact sum_congr rfl fun k _ ↦ by rw [card_filter]
    rw [← hfib, ← card_product]; simpa [Fintype.card_fin] using hc₃
  have hJ'_2np : 2 * n * p ≤ #J' := (show 2 * n * p = n * (2 * p) by ring).le.trans
    ((Nat.mul_le_mul_left n (Nat.le_self_pow (by omega) _)).trans hJ'_ge)
  obtain ⟨J'', hJ''sub, K'', hK''sub, hJ''card, hK''card, hR₂⟩ :=
    bipartite_kst_exists J' K' R₂ hn hn hp hE2 hJ'_2np hK'_ge
  have hIJ'' : Disjoint I' J'' := Finset.disjoint_left.mpr fun x h1 h2 ↦
    (hIJ x (hI'sub h1) x (hJ'sub (hJ''sub h2))).ne rfl
  have hJK'' : Disjoint J'' K'' := Finset.disjoint_left.mpr fun x h1 h2 ↦
    (hJK x (hJ'sub (hJ''sub h1)) x (hK'sub (hK''sub h2))).ne rfl
  have hIK'' : Disjoint I' K'' := Finset.disjoint_left.mpr fun x h1 h2 ↦ by
    have hm : (⟨M, by omega⟩ : Fin N) ∈ J := by
      simp only [J, mem_image, mem_attach, true_and]; exact ⟨⟨0, mem_range.mpr hMpos⟩, by simp⟩
    exact ((hIJ x (hI'sub h1) _ hm).trans (hJK _ hm x (hK'sub (hK''sub h2)))).ne rfl
  have hcol : ∀ i ∈ I', ∀ j ∈ J'', ∀ k ∈ K'', ({i, j, k} : Finset (Fin N)) ∈
      ((Kn3 N).colorClass (pairColoring N p f g) (g c₁ c₃ c₂)).edges := fun i hi j hj k hk ↦ by
    have hij := hIJ i (hI'sub hi) j (hJ'sub (hJ''sub hj))
    have hjk := hJK j (hJ'sub (hJ''sub hj)) k (hK'sub (hK''sub hk))
    have hcard : #({i, j, k} : Finset (Fin N)) = 3 := by
      simp [card_insert_of_notMem, hij.ne, hjk.ne, (hij.trans hjk).ne]
    rw [mem_edges_colorClass_iff, mem_edges_complete]
    refine ⟨hcard, ?_⟩
    simp only [pairColoring_def, hcard, ↓reduceDIte]
    obtain ⟨hq0, hq1, hq2⟩ := orderEmbOfFin_triple hij hjk hcard
    rw [hq0, hq1, hq2]
    rcases mem_image.mp (hJ''sub hj) with ⟨jk₁, hjk₁, rfl⟩
    rcases mem_image.mp (hK''sub hk) with ⟨jk₂, hjk₂, rfl⟩
    rw [(hR₁ i hi jk₁ hjk₁).1, hR₂ jk₁.1 hj jk₂.2 hk, Finset.pair_comm, (hR₁ i hi jk₂ hjk₂).2]
  cases hb : g c₁ c₃ c₂
  · exact Or.inl (embeds_tripartite_of_sets hI'card hJ''card hK''card hIJ'' hIK'' hJK''
      fun i hi j hj k hk ↦ hb ▸ hcol i hi j hj k hk)
  · exact Or.inr (embeds_tripartite_of_sets hI'card hJ''card hK''card hIJ'' hIK'' hJK''
      fun i hi j hj k hk ↦ hb ▸ hcol i hi j hj k hk)

/-- Upper bound on the pair-construction Ramsey number of $K_{n,n,n}^{(3)}$: there exists $C > 0$
such that $r^p(K_{n,n,n}^{(3)}, K_{n,n,n}^{(3)}) \le 2^{C n \log(2p)}$ for all $n, p \ge 1$. -/
theorem pairRamseyNumber_Knnn_le :
    ∃ C : ℝ, 0 < C ∧ ∀ n p : ℕ, 1 ≤ n → 1 ≤ p →
      (pairRamseyNumber p (Knnn n) (Knnn n) : ℝ) ≤
        (2 : ℝ) ^ (C * (n : ℝ) * Real.log (2 * (p : ℝ))) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨5 / Real.log 2, by positivity, fun n p hn hp ↦ ?_⟩
  have h3n_le : 3 * n ≤ 4 ^ n := by
    induction n with
    | zero => omega
    | succ k ih =>
      rcases k with _ | m
      · norm_num
      · calc 3 * (m + 2) ≤ 4 * (3 * (m + 1)) := by omega
          _ ≤ 4 * 4 ^ (m + 1) := Nat.mul_le_mul_left 4 (ih (by omega))
          _ = 4 ^ (m + 2) := by rw [mul_comm, ← pow_succ]
  have hle_N : pairRamseyNumber p (Knnn n) (Knnn n) ≤ 3 * (n * (4 * p ^ 3) ^ n) := by
    rw [pairRamseyNumber_def]; exact Nat.sInf_le (isPairRamsey_Knnn_explicit n p hn hp)
  have hN_le_pow : 3 * (n * (4 * p ^ 3) ^ n) ≤ (2 * p) ^ (5 * n) := by
    have hp3 : p ^ 3 ≤ p ^ 5 := Nat.pow_le_pow_right hp (by omega)
    calc 3 * (n * (4 * p ^ 3) ^ n) = (3 * n) * (4 * p ^ 3) ^ n := by ring
      _ ≤ 4 ^ n * (4 * p ^ 3) ^ n := Nat.mul_le_mul_right _ h3n_le
      _ = (16 * p ^ 3) ^ n := by rw [← mul_pow]; congr 1; ring
      _ ≤ (32 * p ^ 5) ^ n := Nat.pow_le_pow_left (by omega) n
      _ = ((2 * p) ^ 5) ^ n := by congr 1; ring
      _ = (2 * p) ^ (5 * n) := (pow_mul (2 * p) 5 n).symm
  have h1 : (pairRamseyNumber p (Knnn n) (Knnn n) : ℝ) ≤ ((2 * (p : ℝ)) ^ (5 * n)) := by
    exact_mod_cast hle_N.trans hN_le_pow
  have h2 : (2 * (p : ℝ)) ^ (5 * n) =
      (2 : ℝ) ^ ((5 / Real.log 2) * (n : ℝ) * Real.log (2 * (p : ℝ))) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1; push_cast; field_simp [hlog2.ne']
  exact h1.trans_eq h2

/-- Upper bound on $r^p(K_{n,n,n}^{(3)}, K_{n,n,n}^{(3)})$ with $\log p$ for $p \ge 2$. -/
theorem pairRamseyNumber_Knnn_le_of_two_le :
    ∃ C : ℝ, 0 < C ∧ ∀ n p : ℕ, 1 ≤ n → 2 ≤ p →
      (pairRamseyNumber p (Knnn n) (Knnn n) : ℝ) ≤
        (2 : ℝ) ^ (C * (n : ℝ) * Real.log (p : ℝ)) := by
  rcases pairRamseyNumber_Knnn_le with ⟨C, hC, hle⟩
  refine ⟨2 * C, by positivity, fun n p hn hp ↦ ?_⟩
  have hlog_le : Real.log (2 * (p : ℝ)) ≤ 2 * Real.log (p : ℝ) := by
    have h2p : 2 * (p : ℝ) ≤ (p : ℝ) ^ (2 : ℕ) := by
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      nlinarith
    calc Real.log (2 * (p : ℝ)) ≤ Real.log ((p : ℝ) ^ (2 : ℕ)) :=
          Real.log_le_log (by positivity) h2p
      _ = 2 * Real.log (p : ℝ) := by rw [Real.log_pow]; norm_num
  exact (hle n p hn (by omega)).trans <| Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
    have hCn : 0 ≤ C * (n : ℝ) := by positivity
    nlinarith)

/-- Boundary value at $p = 1, n = 1$: $r^1(K_{1,1,1}^{(3)}, K_{1,1,1}^{(3)}) = 3$. -/
theorem pairRamseyNumber_one_Knnn_one :
    pairRamseyNumber 1 (Knnn 1) (Knnn 1) = 3 := by
  have h3 : IsPairRamsey 3 1 (Knnn 1) (Knnn 1) := isPairRamsey_iff.mpr fun f g ↦ by
    have hembed : ∀ b : Bool, pairColoring 3 1 f g Finset.univ = b →
        (Knnn 1).Embeds ((Kn3 3).colorClass (pairColoring 3 1 f g) b) := fun b hb ↦
      embeds_tripartite_of_sets (A := {0}) (B := {1}) (D := {2})
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        fun a ha b' hb' d hd ↦ by
          simp only [mem_singleton] at ha hb' hd; subst ha; subst hb'; subst hd
          have huniv : ({(0 : Fin 3), 1, 2} : Finset (Fin 3)) = Finset.univ := by decide
          rw [mem_edges_colorClass_iff, mem_edges_complete, huniv]; exact ⟨by decide, hb⟩
    cases hb : pairColoring 3 1 f g Finset.univ
    · exact Or.inl (hembed false hb)
    · exact Or.inr (hembed true hb)
  rw [pairRamseyNumber_def]
  refine le_antisymm (Nat.sInf_le h3) (le_csInf ⟨3, h3⟩ fun N hN ↦ ?_)
  rcases isPairRamsey_iff.mp hN (fun _ ↦ (0 : Fin 1)) (fun _ _ _ ↦ false) with h | h <;>
  · rcases embeds_iff.mp h with ⟨φ, hφ⟩
    have hc := Fintype.card_le_of_injective φ (isEmbed_iff.mp hφ).1
    rw [card_tripartite_verts, Fintype.card_fin] at hc; omega

/-- Diagonal lower bound $r(K_{n,n,n}^{(3)}, K_{n,n,n}^{(3)}) \ge 2^{\Omega(n^2)}$ by finite
counting of $2$-colorings of $K_N^{(3)}$. -/
theorem ramsey3_Knnn_diag_ge :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (2 : ℝ) ^ (c * (n : ℝ) ^ 2) ≤ (ramsey3 (Knnn n) (Knnn n) : ℝ) := by
  classical
  refine ⟨1 / 8, by norm_num, 3, fun n hn ↦ ?_⟩
  set N := 2 ^ (n ^ 2 / 4)
  have hnotR : ¬ (Kn3 N).IsEdgeRamsey₂ (Knnn n) (Knnn n) := by
    let E := (Kn3 N).edges
    let cols : Finset (E → Bool) := univ
    let P : Finset (Finset (Fin N)) := univ.powersetCard n
    let trips := (P ×ˢ (P ×ˢ P)).filter fun t ↦
      Disjoint t.1 t.2.1 ∧ Disjoint t.1 t.2.2 ∧ Disjoint t.2.1 t.2.2
    let edgeSetOf : Finset (Fin N) × Finset (Fin N) × Finset (Fin N) → Finset (Finset (Fin N)) :=
      fun t ↦ (t.1 ×ˢ (t.2.1 ×ˢ t.2.2)).image fun x ↦ ({x.1, x.2.1, x.2.2} : Finset (Fin N))
    have hedge_sub : ∀ t ∈ trips, edgeSetOf t ⊆ E := fun t ht e he ↦ by
      rcases mem_image.mp he with ⟨⟨a, b, d⟩, habd, rfl⟩
      simp only [mem_product] at habd; simp only [trips, mem_filter] at ht
      have hab : a ≠ b := fun h ↦ Finset.disjoint_left.mp ht.2.1 habd.1 (h ▸ habd.2.1)
      have had : a ≠ d := fun h ↦ Finset.disjoint_left.mp ht.2.2.1 habd.1 (h ▸ habd.2.2)
      have hbd : b ≠ d := fun h ↦ Finset.disjoint_left.mp ht.2.2.2 habd.2.1 (h ▸ habd.2.2)
      rw [mem_edges_complete]; simp [card_insert_of_notMem, hab, had, hbd]
    have hedge_card : ∀ t ∈ trips, #(edgeSetOf t) = n ^ 3 := fun t ht ↦ by
      simp only [trips, P, mem_filter, mem_product, mem_powersetCard, subset_univ, true_and] at ht
      rw [card_image_of_injOn]
      · rw [card_product, card_product, ht.1.1, ht.1.2.1, ht.1.2.2]; ring
      · intro x hx y hy hxy
        dsimp only at hxy; simp only [mem_coe, mem_product] at hx hy
        have hm1 : x.1 ∈ ({y.1, y.2.1, y.2.2} : Finset (Fin N)) := hxy ▸ by simp
        have hm2 : x.2.1 ∈ ({y.1, y.2.1, y.2.2} : Finset (Fin N)) := hxy ▸ by simp
        have hm3 : x.2.2 ∈ ({y.1, y.2.1, y.2.2} : Finset (Fin N)) := hxy ▸ by simp
        simp only [mem_insert, mem_singleton] at hm1 hm2 hm3
        refine Prod.ext
          (hm1.elim id fun h ↦ h.elim
            (fun h ↦ absurd (h ▸ hy.2.1) (Finset.disjoint_left.mp ht.2.1 hx.1))
            (fun h ↦ absurd (h ▸ hy.2.2) (Finset.disjoint_left.mp ht.2.2.1 hx.1)))
          (Prod.ext
            (hm2.elim (fun h ↦ absurd (h ▸ hy.1) (Finset.disjoint_right.mp ht.2.1 hx.2.1))
              fun h ↦ h.elim id
                (fun h ↦ absurd (h ▸ hy.2.2) (Finset.disjoint_left.mp ht.2.2.2 hx.2.1)))
            (hm3.elim (fun h ↦ absurd (h ▸ hy.1) (Finset.disjoint_right.mp ht.2.2.1 hx.2.2))
              fun h ↦ h.elim
                (fun h ↦ absurd (h ▸ hy.2.1) (Finset.disjoint_right.mp ht.2.2.2 hx.2.2)) id))
    let badFor : Bool × (Finset (Fin N) × Finset (Fin N) × Finset (Fin N)) → Finset (E → Bool) :=
      fun p ↦ cols.filter fun χ ↦ ∀ e : E, e.1 ∈ edgeSetOf p.2 → χ e = p.1
    have hbadFor_card : ∀ b : Bool, ∀ t ∈ trips, #(badFor (b, t)) = 2 ^ (#E - n ^ 3) :=
      fun b t ht ↦ by
        let T : Finset E := univ.filter fun e : E ↦ e.1 ∈ edgeSetOf t
        have hTcard : #T = n ^ 3 := by
          rw [← hedge_card t ht]
          exact Finset.card_bij (fun e _ ↦ e.1) (fun _ he ↦ (mem_filter.mp he).2)
            (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun e he ↦ ⟨⟨e, hedge_sub t ht he⟩, mem_filter.mpr ⟨mem_univ _, he⟩, rfl⟩)
        let R := {e : E // e ∉ T}
        have hRcard : Fintype.card R = #E - n ^ 3 := by
          rw [Fintype.card_subtype, show (univ.filter fun e : E ↦ e ∉ T) = univ \ T by ext; simp,
            card_sdiff_of_subset (subset_univ T), card_univ, Fintype.card_coe, hTcard]
        have hbij : #(badFor (b, t)) = #(univ : Finset (R → Bool)) :=
          Finset.card_bij (fun χ _ r ↦ χ r.1) (fun _ _ ↦ mem_univ _)
            (fun χ₁ h₁ χ₂ h₂ heq ↦ funext fun e ↦ if heT : e ∈ T then
              ((mem_filter.mp h₁).2 e (mem_filter.mp heT).2).trans
                ((mem_filter.mp h₂).2 e (mem_filter.mp heT).2).symm
              else congr_fun heq ⟨e, heT⟩)
            (fun ψ _ ↦ ⟨fun e ↦ if he : e ∈ T then b else ψ ⟨e, he⟩,
              mem_filter.mpr ⟨mem_univ _, fun e he ↦ by
                have heT : e ∈ T := mem_filter.mpr ⟨mem_univ _, he⟩; simp [heT]⟩,
              funext fun r ↦ by simp [r.2]⟩)
        rw [hbij, card_univ, Fintype.card_fun, Fintype.card_bool, hRcard]
    let bad := (univ ×ˢ trips).biUnion badFor
    have hbad_lt : #bad < #cols := by
      have hcols : #cols = 2 ^ #E := by
        rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
      by_cases hE_lt : #E < n ^ 3
      · have hte : trips = ∅ := eq_empty_iff_forall_notMem.mpr fun t ht ↦ by
          have := (card_le_card (hedge_sub t ht)).trans_lt hE_lt
          rw [hedge_card t ht] at this; omega
        simp [bad, hte, hcols]
      · have hP : #P ≤ N ^ n := by
          rw [card_powersetCard, card_univ, Fintype.card_fin]
          exact (Nat.le_mul_of_pos_left _ (Nat.factorial_pos n)).trans
            ((Nat.descFactorial_eq_factorial_mul_choose N n).symm.le.trans
              (Nat.descFactorial_le_pow N n))
        have htrips_le : #trips ≤ N ^ (3 * n) := (card_filter_le _ _).trans <| by
          rw [card_product, card_product]
          refine (Nat.mul_le_mul hP (Nat.mul_le_mul hP hP)).trans_eq ?_
          rw [← pow_add, ← pow_add]; congr 1; omega
        have hbad_le : #bad ≤ 2 * N ^ (3 * n) * 2 ^ (#E - n ^ 3) := card_biUnion_le.trans <| by
          rw [sum_product]
          have hin : ∀ b : Bool, ∑ t ∈ trips, #(badFor (b, t)) = #trips * 2 ^ (#E - n ^ 3) :=
            fun b ↦ by rw [sum_congr rfl fun t ht ↦ hbadFor_card b t ht, sum_const, smul_eq_mul]
          simp only [hin, sum_const, card_univ, Fintype.card_bool, smul_eq_mul]
          have := Nat.mul_le_mul_right (2 ^ (#E - n ^ 3)) (Nat.mul_le_mul_left 2 htrips_le)
          linarith
        have hexp : 1 + 3 * n * (n ^ 2 / 4) < n ^ 3 := by
          have hdiv : 4 * (n ^ 2 / 4) ≤ n ^ 2 := Nat.mul_div_le (n ^ 2) 4
          have h3 : 4 * (3 * n * (n ^ 2 / 4)) ≤ 3 * n ^ 3 := by nlinarith
          have hn3 : 4 < n ^ 3 := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_left hn 3)
          omega
        have hlt1 : 2 * N ^ (3 * n) < 2 ^ (n ^ 3) := by
          rw [show 2 * N ^ (3 * n) = 2 ^ (1 + 3 * n * (n ^ 2 / 4)) by
            rw [pow_add, pow_one, ← pow_mul, mul_comm (3 * n)]]
          exact Nat.pow_lt_pow_right (by omega) hexp
        refine hbad_le.trans_lt <|
          (Nat.mul_lt_mul_of_pos_right hlt1 (Nat.pow_pos (by omega))).trans_eq ?_
        rw [← pow_add, show n ^ 3 + (#E - n ^ 3) = #E by omega, hcols]
    obtain ⟨χ, _, hχ⟩ : ∃ χ ∈ cols, χ ∉ bad := by
      by_contra h; push Not at h; exact not_le_of_gt hbad_lt (card_le_card fun χ hχ ↦ h χ hχ)
    intro hR
    let c : Finset (Fin N) → Bool := fun e ↦ if he : e ∈ E then χ ⟨e, he⟩ else false
    have hbad_of : ∀ b : Bool, (Knnn n).Embeds ((Kn3 N).colorClass c b) → χ ∈ bad := fun b hb ↦ by
      rcases embeds_iff.mp hb with ⟨φ, hφ⟩
      rcases exists_sets_of_isEmbed_tripartite hφ with
        ⟨A, B, D, hA, hB, hD, hAB, hAD, hBD, _, hed⟩
      refine mem_biUnion.mpr ⟨(b, (A, B, D)), mem_product.mpr ⟨mem_univ _, ?_⟩,
        mem_filter.mpr ⟨mem_univ _, fun e he ↦ ?_⟩⟩
      · simp only [trips, P, mem_filter, mem_product, mem_powersetCard, subset_univ, true_and]
        exact ⟨⟨hA, hB, hD⟩, hAB, hAD, hBD⟩
      · rcases mem_image.mp he with ⟨⟨a, b', d⟩, habd, heq⟩; simp only [mem_product] at habd
        have hm := (mem_edges_colorClass_iff.mp (hed a habd.1 b' habd.2.1 d habd.2.2)).2
        rw [heq] at hm; simpa [c, e.2] using hm
    exact (isEdgeRamsey₂_iff.mp hR c).elim (fun h ↦ hχ (hbad_of false h))
      (fun h ↦ hχ (hbad_of true h))
  have hN_lt : N < ramsey3 (Knnn n) (Knnn n) := by
    by_contra hle; push Not at hle; exact hnotR (edgeRamseyNumber₂_le_iff.mp hle)
  have hexp_le : (1 / 8 : ℝ) * (n : ℝ) ^ 2 ≤ ((n ^ 2 / 4 : ℕ) : ℝ) := by
    have hnat : n ^ 2 ≤ 8 * (n ^ 2 / 4) := by
      have := Nat.div_add_mod (n ^ 2) 4; have : n ^ 2 % 4 ≤ 3 := by omega
      have : 9 ≤ n ^ 2 := by nlinarith
      omega
    have hR : (n : ℝ) ^ 2 ≤ 8 * ((n ^ 2 / 4 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  calc (2 : ℝ) ^ ((1 / 8 : ℝ) * (n : ℝ) ^ 2)
      ≤ (2 : ℝ) ^ ((n ^ 2 / 4 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
    _ = (N : ℝ) := by rw [Real.rpow_natCast]; norm_cast
    _ ≤ (ramsey3 (Knnn n) (Knnn n) : ℝ) := by exact_mod_cast hN_lt.le

/-- Subpolynomial consequence for complexity $p(n) = 2^{o(n)}$: for every $\varepsilon > 0$,
$r^{p(n)}(K_{n,n,n}^{(3)}, K_{n,n,n}^{(3)}) \le r(K_{n,n,n}^{(3)}, K_{n,n,n}^{(3)})^{\varepsilon}$
for all sufficiently large $n$. -/
theorem pairRamseyNumber_Knnn_subpoly (p : ℕ → ℕ) (hp : ∀ n, 1 ≤ p n)
    (hp_sub : ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, ∀ n ≥ N₀, (p n : ℝ) ≤ (2 : ℝ) ^ (δ * (n : ℝ))) :
    ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (pairRamseyNumber (p n) (Knnn n) (Knnn n) : ℝ) ≤
        (ramsey3 (Knnn n) (Knnn n) : ℝ) ^ ε := by
  intro ε hε
  rcases pairRamseyNumber_Knnn_le with ⟨C, hC, hup⟩
  rcases ramsey3_Knnn_diag_ge with ⟨c, hc, n₁, hlow⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases hp_sub (ε * c / (2 * C * Real.log 2)) (by positivity) with ⟨N₀, hN₀⟩
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 * C * Real.log 2 / (ε * c))
  refine ⟨max (max n₁ N₀) (max N₁ 1), fun n hn ↦ ?_⟩
  have hn₁ : n₁ ≤ n := by omega
  have hN₀' : N₀ ≤ n := by omega
  have hN₁' : N₁ ≤ n := by omega
  have hn_pos : 1 ≤ n := by omega
  have hp_pos : (0 : ℝ) < (p n : ℝ) := by exact_mod_cast hp n
  have hlog_p : Real.log (p n : ℝ) ≤ (ε * c / (2 * C)) * (n : ℝ) :=
    (Real.log_le_log hp_pos (hN₀ n hN₀')).trans_eq <| by
      rw [Real.log_rpow (by norm_num)]; field_simp [hlog2.ne', hC.ne']
  have hlog_2 : Real.log 2 ≤ (ε * c / (2 * C)) * (n : ℝ) := by
    have hmul : 2 * C * Real.log 2 < (n : ℝ) * (ε * c) :=
      (div_lt_iff₀ (by positivity)).mp (lt_of_lt_of_le hN₁ (by exact_mod_cast hN₁'))
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
  have hlog_2p : Real.log (2 * (p n : ℝ)) ≤ (ε * c / C) * (n : ℝ) := by
    rw [Real.log_mul (by norm_num) hp_pos.ne']
    have : (ε * c / (2 * C)) * (n : ℝ) + (ε * c / (2 * C)) * (n : ℝ) = (ε * c / C) * (n : ℝ) := by
      ring
    linarith
  have hexp : C * (n : ℝ) * Real.log (2 * (p n : ℝ)) ≤ ε * (c * (n : ℝ) ^ 2) :=
    (mul_le_mul_of_nonneg_left hlog_2p (by positivity)).trans_eq (by field_simp [hC.ne'])
  calc (pairRamseyNumber (p n) (Knnn n) (Knnn n) : ℝ)
      ≤ (2 : ℝ) ^ (C * (n : ℝ) * Real.log (2 * (p n : ℝ))) := hup n (p n) hn_pos (hp n)
    _ ≤ (2 : ℝ) ^ (ε * (c * (n : ℝ) ^ 2)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    _ = ((2 : ℝ) ^ (c * (n : ℝ) ^ 2)) ^ ε := by rw [← Real.rpow_mul (by norm_num), mul_comm]
    _ ≤ (ramsey3 (Knnn n) (Knnn n) : ℝ) ^ ε := Real.rpow_le_rpow (by positivity) (hlow n hn₁) hε.le

end

end Papers.arxiv_2404_02021
