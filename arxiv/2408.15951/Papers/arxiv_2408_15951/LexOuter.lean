module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pakanun Dokyeesun, Sandi Klavžar, Dorota
   Kuziak, Jing Tian, "General position problems in strong and lexicographic products of
   graphs", arXiv:2408.15951, https://arxiv.org/abs/2408.15951, DOI:
   https://doi.org/10.1007/s40314-025-03547-7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15951.Defs

import Papers.arxiv_2408_15951.LexStrongResolving

/-!
# Total and Outer General Position Numbers of Lexicographic Products

This module formalizes the total and outer general position formulas for lexicographic graph
products (`arXiv:2408.15951`, Section 5 intro & Section 5.1):

- **Simplicial vertices and `totalGeneralPositionNumber`** (`lem:simplicial-lex`, Corollary):
  exact characterization of `(G.lexProd H).simplicialVerts` and
  `(G.lexProd H).totalGeneralPositionNumber`.
- **Exact outer general position formulas** (`thm:gpo-lex-H*`, `thm:gpo-lex-H-complete`,
  `thm:gpo-lex-G-complete`, `thm:gpo-lex-SRS`): complete determination of
  `(G.lexProd H).outerGeneralPositionNumber` across true-twin-free bases, complete right factors,
  complete left factors, and general non-complete bases via `strongResolvingTFGraph`.
-/

public section

namespace Papers.arxiv_2408_15951

open SimpleGraph

/-! ### 1. Simplicial Vertices and Total General Position of Lexicographic Products -/

section SimplicialAndTotalGP

variable {V W : Type*}

/-- When `H` is complete, `(G.lexProd H).simplicialVerts = G.simplicialVerts ×ˢ Set.univ`. -/
theorem simplicialVerts_lexProd_of_top (G : SimpleGraph V) {H : SimpleGraph W} (hH : H = ⊤) :
    (G.lexProd H).simplicialVerts = G.simplicialVerts ×ˢ Set.univ := by
  subst hH
  ext ⟨x, y⟩
  simp only [mem_simplicialVerts_iff, isSimplicial_iff, isClique_iff, Set.Pairwise,
    mem_neighborSet, lexProd_adj, Set.mem_prod, Set.mem_univ, and_true]
  constructor
  · intro h a ha b hb hab
    have ha' : G.Adj x (a, y).1 ∨ x = (a, y).1 ∧ (⊤ : SimpleGraph W).Adj y (a, y).2 := Or.inl ha
    have hb' : G.Adj x (b, y).1 ∨ x = (b, y).1 ∧ (⊤ : SimpleGraph W).Adj y (b, y).2 := Or.inl hb
    rcases h ha' hb' (fun heq ↦ hab (congrArg Prod.fst heq)) with hadj | ⟨heq, _⟩
    · exact hadj
    · exact (hab heq).elim
  · rintro h ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ hne
    by_cases hx12 : x₁ = x₂
    · exact Or.inr ⟨hx12, fun hyeq ↦ hne (Prod.ext hx12 hyeq)⟩
    · refine Or.inl ?_
      rcases h₁ with hx₁ | ⟨rfl, _⟩ <;> rcases h₂ with hx₂ | ⟨hx₂, _⟩
      · exact h hx₁ hx₂ hx12
      · subst hx₂; exact hx₁.symm
      · exact hx₂
      · exact (hx12 hx₂).elim

/-- When `G` is connected on a nontrivial vertex type and `H` is non-complete, `G.lexProd H` has
no simplicial vertices. -/
theorem simplicialVerts_lexProd_of_ne_top [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    {H : SimpleGraph W} (hH : H ≠ ⊤) :
    (G.lexProd H).simplicialVerts = ∅ := by
  obtain ⟨y₁, y₂, hyne, hynadj⟩ := ne_top_iff_exists_not_adj.mp hH
  ext ⟨x, y⟩
  simp only [mem_simplicialVerts_iff, isSimplicial_iff, isClique_iff, Set.Pairwise,
    mem_neighborSet, Set.mem_empty_iff_false, iff_false, not_forall]
  obtain ⟨x', hxx'⟩ := exists_adj_iff_not_isIsolated.mpr (hG.preconnected.not_isIsolated x)
  exact ⟨(x', y₁), lexProd_adj.mpr (Or.inl hxx'), (x', y₂), lexProd_adj.mpr (Or.inl hxx'),
    fun heq ↦ hyne (congrArg Prod.snd heq), fun hadj ↦ hynadj (lexProd_adj_same_fst.mp hadj)⟩

/-- When `H` is complete, `(G.lexProd H).totalGeneralPositionNumber =
G.simplicialNumber * Nat.card W`. -/
theorem totalGeneralPositionNumber_lexProd_of_top (G : SimpleGraph V) {H : SimpleGraph W}
    (hH : H = ⊤) :
    (G.lexProd H).totalGeneralPositionNumber = G.simplicialNumber * Nat.card W := by
  rw [totalGeneralPositionNumber_eq_simplicialNumber, simplicialNumber_def,
    simplicialVerts_lexProd_of_top G hH, Set.ncard_prod, Set.ncard_univ, simplicialNumber_def]

/-- When `G` is connected on a nontrivial vertex type and `H` is non-complete,
`(G.lexProd H).totalGeneralPositionNumber = 0`. -/
theorem totalGeneralPositionNumber_lexProd_of_ne_top [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {H : SimpleGraph W} (hH : H ≠ ⊤) :
    (G.lexProd H).totalGeneralPositionNumber = 0 := by
  rw [totalGeneralPositionNumber_eq_simplicialNumber, simplicialNumber_def,
    simplicialVerts_lexProd_of_ne_top hG hH, Set.ncard_empty]

/-- Exact characterization of `(G.lexProd H).simplicialVerts` when `G` is connected on a
nontrivial vertex type. -/
theorem simplicialVerts_lexProd [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    (H : SimpleGraph W) [Decidable (H = ⊤)] :
    (G.lexProd H).simplicialVerts = if H = ⊤ then G.simplicialVerts ×ˢ Set.univ else ∅ := by
  split_ifs with hH
  · exact simplicialVerts_lexProd_of_top G hH
  · exact simplicialVerts_lexProd_of_ne_top hG hH

/-- Exact total general position number of `G.lexProd H` when `G` is connected on a nontrivial
vertex type. -/
theorem totalGeneralPositionNumber_lexProd [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    (H : SimpleGraph W) [Decidable (H = ⊤)] :
    (G.lexProd H).totalGeneralPositionNumber =
      if H = ⊤ then G.simplicialNumber * Nat.card W else 0 := by
  split_ifs with hH
  · exact totalGeneralPositionNumber_lexProd_of_top G hH
  · exact totalGeneralPositionNumber_lexProd_of_ne_top hG hH

end SimplicialAndTotalGP

/-! ### 4. Exact Outer General Position Numbers of Lexicographic Products -/

section OuterGPLexProd

variable {V W : Type*}
private lemma connected_lexProd_of_nonempty [Nontrivial V] [Nonempty W] {G : SimpleGraph V}
    (hG : G.Connected) (H : SimpleGraph W) : (G.lexProd H).Connected :=
  have _ : Nonempty V := hG.nonempty
  ⟨hG.preconnected.lexProd_of_nontrivial H⟩


private lemma not_isUniversal_of_two_lt_diam {H : SimpleGraph W} (hHdiam : 2 < H.diam)
    (w : W) : ¬ H.IsUniversal w := by
  intro hw
  have hed2 : H.ediam ≤ 2 := by
    refine ediam_le_of_edist_le fun x y ↦ ?_
    have hxw : H.edist x w ≤ 1 := by
      by_cases h : x = w
      · subst h; simp
      · exact (edist_eq_one_iff_adj.mpr (hw (Ne.symm h)).symm).le
    have hwy : H.edist w y ≤ 1 := by
      by_cases h : w = y
      · subst h; simp
      · exact (edist_eq_one_iff_adj.mpr (hw h)).le
    calc H.edist x y ≤ H.edist x w + H.edist w y := H.edist_triangle
      _ ≤ 1 + 1 := add_le_add hxw hwy
      _ = 2 := one_add_one_eq_two
  have hd2 : H.diam ≤ 2 := ENat.toNat_le_toNat hed2 (by decide)
  omega

private lemma max_mul_disjointUnion_eq_left {ι B : Type*} [Finite B] {F : SimpleGraph B}
    {k m : ℕ} (hk : 2 ≤ k) (hF : F.cliqueNum ≤ m) :
    max (k * m) (disjointUnion (fun _ : ι ↦ F)).cliqueNum = k * m := by
  refine max_eq_left ?_
  calc (disjointUnion (fun _ : ι ↦ F)).cliqueNum
      ≤ F.cliqueNum := cliqueNum_disjointUnion_le _ fun _ ↦ le_rfl
    _ ≤ m := hF
    _ = 1 * m := (one_mul m).symm
    _ ≤ k * m := Nat.mul_le_mul_right m (by omega)

private lemma cliqueNum_twoCompl_eq_outerGP_of_diam_eq_two [Finite W] {H : SimpleGraph W}
    (hHdiam : H.diam = 2) : (twoCompl H).cliqueNum = H.outerGeneralPositionNumber := by
  have hd0 : H.diam ≠ 0 := by rw [hHdiam]; decide
  have _ : Nontrivial W := nontrivial_of_diam_ne_zero hd0
  exact cliqueNum_twoCompl_eq_outerGeneralPositionNumber_of_diam_le_two
    (connected_iff_diam_ne_zero.mpr hd0) hHdiam.le

private lemma nontrivial_of_two_lt_diam {H : SimpleGraph W} (hHdiam : 2 < H.diam) :
    Nontrivial W :=
  nontrivial_of_diam_ne_zero (Nat.ne_of_gt (lt_trans (by decide : 0 < 2) hHdiam))

/-- Product identity for `(G.lexProd H).outerGeneralPositionNumber` when `G` is finite,
connected, nontrivial, and true-twin-free and `W` is finite and nonempty. -/
theorem outerGeneralPositionNumber_lexProd_eq_mul_cliqueNum_twoCompl [Finite V] [Finite W]
    [Nontrivial V] [Nonempty W] {G : SimpleGraph V} (hG : G.Connected)
    (htw : ∀ u v : V, ¬ G.IsTrueTwin u v) (H : SimpleGraph W) :
    (G.lexProd H).outerGeneralPositionNumber =
      G.outerGeneralPositionNumber * (twoCompl H).cliqueNum := by
  have hGH : (G.lexProd H).Connected := connected_lexProd_of_nonempty hG H
  rw [hGH.outerGeneralPositionNumber_eq_cliqueNum_strongResolvingGraph,
    ← cliqueNum_strongResolvingNonIsoGraph hGH, cliqueNum_eq_of_iso (propLexSROne hG htw H),
    cliqueNum_sum_eq_max, cliqueNum_lexProd, cliqueNum_strongResolvingNonIsoGraph hG,
    ← hG.outerGeneralPositionNumber_eq_cliqueNum_strongResolvingGraph]
  exact max_mul_disjointUnion_eq_left hG.two_le_outerGeneralPositionNumber
    (cliqueNum_deleteIsolated_le (twoCompl H))

/-- `G.lexProd H` outer general position number when `G` has no true twins and `H` is
non-complete without universal vertices. -/
theorem outerGeneralPositionNumber_lexProd_of_not_isTrueTwin_of_not_isUniversal
    [Finite V] [Finite W] [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    (htw : ∀ u v : V, ¬ G.IsTrueTwin u v) {H : SimpleGraph W} (hHne : H ≠ ⊤)
    (hHu : ∀ w : W, ¬ H.IsUniversal w) :
    (G.lexProd H).outerGeneralPositionNumber =
      G.outerGeneralPositionNumber *
        ((⊤ : SimpleGraph Unit).join H).outerGeneralPositionNumber := by
  obtain ⟨a, _, _, _⟩ := ne_top_iff_exists_not_adj.mp hHne
  have _ : Nonempty W := ⟨a⟩
  rw [outerGeneralPositionNumber_lexProd_eq_mul_cliqueNum_twoCompl hG htw H,
    cliqueNum_twoCompl_eq_outerGeneralPositionNumber_join H hHu]

/-- `G.lexProd H` outer general position number when `G` has no true twins and `H.diam = 2`. -/
theorem outerGeneralPositionNumber_lexProd_of_not_isTrueTwin_of_diam_eq_two
    [Finite V] [Finite W] [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    (htw : ∀ u v : V, ¬ G.IsTrueTwin u v) {H : SimpleGraph W} (hHdiam : H.diam = 2) :
    (G.lexProd H).outerGeneralPositionNumber =
      G.outerGeneralPositionNumber * H.outerGeneralPositionNumber := by
  have _ := nontrivial_of_diam_ne_zero (by rw [hHdiam]; decide : H.diam ≠ 0)
  rw [outerGeneralPositionNumber_lexProd_eq_mul_cliqueNum_twoCompl hG htw H,
    cliqueNum_twoCompl_eq_outerGP_of_diam_eq_two hHdiam]

/-- `G.lexProd H` outer general position number when both `G` and `H` have no true twins. -/
theorem outerGeneralPositionNumber_lexProd_of_not_isTrueTwin_right
    [Finite V] [Finite W] [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    (htw : ∀ u v : V, ¬ G.IsTrueTwin u v) {H : SimpleGraph W}
    (hHtw : ∀ u v : W, ¬ H.IsTrueTwin u v) :
    (G.lexProd H).outerGeneralPositionNumber = G.outerGeneralPositionNumber * H.indepNum := by
  rcases isEmpty_or_nonempty W with hW | hW
  · have hle := (G.lexProd H).outerGeneralPositionNumber_le_card
    rw [Nat.card_eq_zero.mpr (Or.inl (inferInstance : IsEmpty (V × W)))] at hle
    have h0 : (G.lexProd H).outerGeneralPositionNumber = 0 := by omega
    rw [h0, indepNum_of_isEmpty, mul_zero]
  · rw [outerGeneralPositionNumber_lexProd_eq_mul_cliqueNum_twoCompl hG htw H,
      cliqueNum_twoCompl_eq_indepNum hHtw]

/-- Combined outer general position formulas for `G.lexProd H` when `G` has no true twins and `H`
is non-complete. -/
theorem outerGeneralPositionNumber_lexProd_of_not_isTrueTwin [Finite V] [Finite W] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) (htw : ∀ u v : V, ¬ G.IsTrueTwin u v)
    {H : SimpleGraph W} (hHne : H ≠ ⊤) :
    ((∀ w : W, ¬ H.IsUniversal w) →
      (G.lexProd H).outerGeneralPositionNumber =
        G.outerGeneralPositionNumber *
          ((⊤ : SimpleGraph Unit).join H).outerGeneralPositionNumber) ∧
    (H.diam = 2 →
      (G.lexProd H).outerGeneralPositionNumber =
        G.outerGeneralPositionNumber * H.outerGeneralPositionNumber) ∧
    ((∀ u v : W, ¬ H.IsTrueTwin u v) →
      (G.lexProd H).outerGeneralPositionNumber =
        G.outerGeneralPositionNumber * H.indepNum) :=
  ⟨fun hHu ↦ outerGeneralPositionNumber_lexProd_of_not_isTrueTwin_of_not_isUniversal
      hG htw hHne hHu,
   fun hd ↦ outerGeneralPositionNumber_lexProd_of_not_isTrueTwin_of_diam_eq_two hG htw hd,
   fun hHtw ↦ outerGeneralPositionNumber_lexProd_of_not_isTrueTwin_right hG htw hHtw⟩

/-- Exact outer general position number of `G.lexProd (⊤ : SimpleGraph W)`. -/
theorem outerGeneralPositionNumber_lexProd_top [Finite V] [Finite W] [Nontrivial V] [Nontrivial W]
    {G : SimpleGraph V} (hG : G.Connected) :
    (G.lexProd (⊤ : SimpleGraph W)).outerGeneralPositionNumber =
      Nat.card W * G.outerGeneralPositionNumber := by
  have hGH : (G.lexProd (⊤ : SimpleGraph W)).Connected := connected_lexProd_of_nonempty hG ⊤
  rw [hGH.outerGeneralPositionNumber_eq_cliqueNum_strongResolvingGraph,
    ← cliqueNum_strongResolvingNonIsoGraph hGH, cliqueNum_eq_of_iso (propLexSRTwo hG),
    cliqueNum_sum_eq_max, cliqueNum_lexProd, cliqueNum_top,
    cliqueNum_strongResolvingNonIsoGraph hG,
    ← hG.outerGeneralPositionNumber_eq_cliqueNum_strongResolvingGraph,
    max_mul_disjointUnion_eq_left hG.two_le_outerGeneralPositionNumber (cliqueNum_top W).le,
    mul_comm]

/-- Outer general position number of `(⊤ : SimpleGraph V).lexProd H` when `H` is nonempty without
universal vertices. -/
theorem outerGeneralPositionNumber_top_lexProd_of_not_isUniversal [Finite V] [Finite W]
    [Nontrivial V] [Nonempty W] {H : SimpleGraph W} (hHu : ∀ w : W, ¬ H.IsUniversal w) :
    ((⊤ : SimpleGraph V).lexProd H).outerGeneralPositionNumber =
      ((⊤ : SimpleGraph Unit).join H).outerGeneralPositionNumber := by
  have hGH : ((⊤ : SimpleGraph V).lexProd H).Connected :=
    connected_lexProd_of_nonempty connected_top H
  obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
  rw [hGH.outerGeneralPositionNumber_eq_cliqueNum_strongResolvingGraph,
    ← cliqueNum_strongResolvingNonIsoGraph hGH, cliqueNum_eq_of_iso (propLexSRThree hHu),
    le_antisymm (cliqueNum_disjointUnion_le (fun _ : V ↦ twoCompl H) fun _ ↦ le_rfl)
      (cliqueNum_le_disjointUnion (fun _ : V ↦ twoCompl H) v₀),
    cliqueNum_twoCompl_eq_outerGeneralPositionNumber_join H hHu]

/-- Outer general position number of `(⊤ : SimpleGraph V).lexProd H` when `H` has no universal
vertex and `H.diam = 2`. -/
theorem outerGeneralPositionNumber_top_lexProd_of_diam_eq_two [Finite V] [Finite W] [Nontrivial V]
    {H : SimpleGraph W} (hHu : ∀ w : W, ¬ H.IsUniversal w) (hHdiam : H.diam = 2) :
    ((⊤ : SimpleGraph V).lexProd H).outerGeneralPositionNumber =
      H.outerGeneralPositionNumber := by
  have _ := nontrivial_of_diam_ne_zero (by rw [hHdiam]; decide : H.diam ≠ 0)
  rw [outerGeneralPositionNumber_top_lexProd_of_not_isUniversal (V := V) hHu,
    ← cliqueNum_twoCompl_eq_outerGeneralPositionNumber_join H hHu,
    cliqueNum_twoCompl_eq_outerGP_of_diam_eq_two hHdiam]

/-- Outer general position number of `(⊤ : SimpleGraph V).lexProd H` when `2 < H.diam`. -/
theorem outerGeneralPositionNumber_top_lexProd_of_two_lt_diam [Finite V] [Finite W] [Nontrivial V]
    {H : SimpleGraph W} (hHdiam : 2 < H.diam) :
    ((⊤ : SimpleGraph V).lexProd H).outerGeneralPositionNumber =
      ((⊤ : SimpleGraph Unit).join H).outerGeneralPositionNumber :=
  have _ := nontrivial_of_two_lt_diam hHdiam
  outerGeneralPositionNumber_top_lexProd_of_not_isUniversal
    (not_isUniversal_of_two_lt_diam hHdiam)

/-- Outer general position number of `(⊤ : SimpleGraph V).lexProd H` when `H` has no universal
vertex. -/
theorem outerGeneralPositionNumber_top_lexProd [Finite V] [Finite W] [Nontrivial V] [Nontrivial W]
    (H : SimpleGraph W) (hHu : ∀ w : W, ¬ H.IsUniversal w) :
    (H.diam = 2 →
      ((⊤ : SimpleGraph V).lexProd H).outerGeneralPositionNumber = H.outerGeneralPositionNumber) ∧
    (2 < H.diam →
      ((⊤ : SimpleGraph V).lexProd H).outerGeneralPositionNumber =
        ((⊤ : SimpleGraph Unit).join H).outerGeneralPositionNumber) :=
  ⟨fun hd ↦ outerGeneralPositionNumber_top_lexProd_of_diam_eq_two (V := V) hHu hd,
   fun _ ↦ outerGeneralPositionNumber_top_lexProd_of_not_isUniversal (V := V) hHu⟩

/-- General outer general position formula for `G.lexProd H` when `G` is connected and
non-complete and `H` is nonempty without universal vertices. -/
theorem outerGeneralPositionNumber_lexProd_srs_of_not_isUniversal [Finite V] [Finite W]
    {G : SimpleGraph V} (hG : G.Connected) (hGne : G ≠ ⊤) [Nonempty W]
    {H : SimpleGraph W} (hHu : ∀ w : W, ¬ H.IsUniversal w) :
    (G.lexProd H).outerGeneralPositionNumber =
      (strongResolvingTFGraph G).cliqueNum *
        ((⊤ : SimpleGraph Unit).join H).outerGeneralPositionNumber := by
  obtain ⟨a, b, hab, _⟩ := ne_top_iff_exists_not_adj.mp hGne
  have _ : Nontrivial V := ⟨⟨a, b, hab⟩⟩
  have hGH : (G.lexProd H).Connected := connected_lexProd_of_nonempty hG H
  rw [hGH.outerGeneralPositionNumber_eq_cliqueNum_strongResolvingGraph,
    ← cliqueNum_strongResolvingNonIsoGraph hGH, cliqueNum_eq_of_iso (propLexSRFour hG hHu),
    cliqueNum_sum_eq_max, cliqueNum_lexProd,
    max_mul_disjointUnion_eq_left (two_le_cliqueNum_strongResolvingTFGraph hG hGne) le_rfl,
    cliqueNum_twoCompl_eq_outerGeneralPositionNumber_join H hHu]

/-- Outer general position number of `G.lexProd H` via `strongResolvingTFGraph` when `H.diam = 2`.
-/
theorem outerGeneralPositionNumber_lexProd_srs_of_diam_eq_two [Finite V] [Finite W]
    {G : SimpleGraph V} (hG : G.Connected) (hGne : G ≠ ⊤) {H : SimpleGraph W}
    (hHu : ∀ w : W, ¬ H.IsUniversal w) (hHdiam : H.diam = 2) :
    (G.lexProd H).outerGeneralPositionNumber =
      (strongResolvingTFGraph G).cliqueNum * H.outerGeneralPositionNumber := by
  have _ := nontrivial_of_diam_ne_zero (by rw [hHdiam]; decide : H.diam ≠ 0)
  rw [outerGeneralPositionNumber_lexProd_srs_of_not_isUniversal hG hGne hHu,
    ← cliqueNum_twoCompl_eq_outerGeneralPositionNumber_join H hHu,
    cliqueNum_twoCompl_eq_outerGP_of_diam_eq_two hHdiam]

/-- Outer general position number of `G.lexProd H` via `strongResolvingTFGraph` when `2 < H.diam`.
-/
theorem outerGeneralPositionNumber_lexProd_srs_of_two_lt_diam [Finite V] [Finite W]
    {G : SimpleGraph V} (hG : G.Connected) (hGne : G ≠ ⊤) {H : SimpleGraph W}
    (hHdiam : 2 < H.diam) :
    (G.lexProd H).outerGeneralPositionNumber =
      (strongResolvingTFGraph G).cliqueNum *
        ((⊤ : SimpleGraph Unit).join H).outerGeneralPositionNumber :=
  have _ := nontrivial_of_two_lt_diam hHdiam
  outerGeneralPositionNumber_lexProd_srs_of_not_isUniversal hG hGne
    (not_isUniversal_of_two_lt_diam hHdiam)

/-- Combined outer general position formulas for `G.lexProd H` when `G` is connected and
non-complete and `H` is nontrivial without universal vertices. -/
theorem outerGeneralPositionNumber_lexProd_srs [Finite V] [Finite W] {G : SimpleGraph V}
    (hG : G.Connected) (hGne : G ≠ ⊤) [Nontrivial W] {H : SimpleGraph W}
    (hHu : ∀ w : W, ¬ H.IsUniversal w) :
    (H.diam = 2 →
      (G.lexProd H).outerGeneralPositionNumber =
        (strongResolvingTFGraph G).cliqueNum * H.outerGeneralPositionNumber) ∧
    (2 < H.diam →
      (G.lexProd H).outerGeneralPositionNumber =
        (strongResolvingTFGraph G).cliqueNum *
          ((⊤ : SimpleGraph Unit).join H).outerGeneralPositionNumber) :=
  ⟨fun hd ↦ outerGeneralPositionNumber_lexProd_srs_of_diam_eq_two hG hGne hHu hd,
   fun _ ↦ outerGeneralPositionNumber_lexProd_srs_of_not_isUniversal hG hGne hHu⟩

end OuterGPLexProd

end Papers.arxiv_2408_15951
