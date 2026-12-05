module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauricio Chacón-Tirado, César Piceno,
   "Connectivity degrees of complements of closed sets in continua", arXiv:2403.15595,
   https://arxiv.org/abs/2403.15595v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_15595.Defs

/-!
# Connectivity Degree Implications and Homeomorphism Invariance

Establishes monotonicity and the full implication lattice between the connectivity degrees
$n$-$Q1$ through $n$-$Q7$ and $n$-$Qo$, degree-$1$ characterizations, and homeomorphism
invariance.

## Main declarations

- **Implication diagram**: `IsDegQ*.mono`, `IsDegQ6.succ`, `IsDegQ1.isDegQ2`, `IsDegQ2.isDegQ3`,
  `IsDegQ3.isDegQ4`, `IsDegQ1.isDegQo`, `IsDegQo.isDegQ4`, `IsDegQ4.isDegQ3_succ`,
  `IsDegQ4.isDegQ5`, `IsDegQ5.isDegQ6`, `IsDegQ6.isDegQ7`, `IsDegQ7.one_le`,
  `isDegQ7_one_iff_connectedSpace`, `isDegQ2_one_iff_isContinuumwiseConnected`.
- **Homeomorphism invariance**: `isDegQ1_congr`–`isDegQ7_congr`, `isDegQo_congr`.

## Source correspondence

- `arXiv:2403.15595v1`: `\label{relaciones}`, and foundational
  implications between connectivity degrees.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_15595

open Set Function TopologicalSpace

/-! ### Monotonicity, Implication Diagram, and Congruences -/

section Implications
variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {m n : ℕ}

private lemma isContinuum_singleton (y : Y) : IsContinuum ({y} : Set Y) :=
  ⟨singleton_nonempty y, isCompact_singleton, isConnected_singleton⟩

private lemma isContinuum_union {K L : Set Y} (hK : IsContinuum K) (hL : IsContinuum L)
    (hKL : (K ∩ L).Nonempty) : IsContinuum (K ∪ L) :=
  ⟨hK.nonempty.mono subset_union_left, hK.isCompact.union hL.isCompact,
    hK.nonempty.mono subset_union_left, hK.isPreconnected.union' hKL hL.isPreconnected⟩

private lemma enatCard_connectedComponents_union_singleton_le (D : Set Y) (x : Y) :
    ENat.card (ConnectedComponents ↥(D ∪ {x})) ≤ ENat.card (ConnectedComponents D) + 1 := by
  let f : Option (ConnectedComponents D) → ConnectedComponents ↥(D ∪ {x}) :=
    Option.elim' (ConnectedComponents.mk ⟨x, Or.inr rfl⟩)
      (continuous_inclusion subset_union_left).connectedComponentsMap
  have hf_surj : Surjective f := fun c ↦ by
    obtain ⟨⟨y, hy⟩, rfl⟩ := ConnectedComponents.surjective_coe c
    rcases hy with hyD | rfl
    · exact ⟨some (ConnectedComponents.mk ⟨y, hyD⟩), rfl⟩
    · exact ⟨none, rfl⟩
  calc ENat.card (ConnectedComponents ↥(D ∪ {x}))
      ≤ ENat.card (Option (ConnectedComponents D)) :=
        ENat.card_le_card_of_injective (Function.injective_surjInv hf_surj)
    _ = ENat.card (ConnectedComponents D) + 1 := by
        rw [ENat.card_congr (Equiv.optionEquivSumPUnit.{0} _), ENat.card_sum,
          ENat.card_eq_coe_fintype_card (α := PUnit.{1}), Fintype.card_punit, Nat.cast_one]

/-- Monotonicity of `IsDegQ1` in $n$. -/
theorem IsDegQ1.mono (hmn : m ≤ n) (h : IsDegQ1 Y m) : IsDegQ1 Y n :=
  let ⟨B, h1, h2, h3, h4⟩ := isDegQ1_iff.mp h; isDegQ1_iff.mpr ⟨B, h1, h2, h3.trans hmn, h4⟩

/-- Monotonicity of `IsDegQ2` in $n$. -/
theorem IsDegQ2.mono (hmn : m ≤ n) (h : IsDegQ2 Y m) : IsDegQ2 Y n :=
  let ⟨B, h1, h2, h3, h4⟩ := isDegQ2_iff.mp h; isDegQ2_iff.mpr ⟨B, h1, h2, h3.trans hmn, h4⟩

/-- Monotonicity of `IsDegQ3` in $n$. -/
theorem IsDegQ3.mono (hmn : m ≤ n) (h : IsDegQ3 Y m) : IsDegQ3 Y n :=
  let ⟨hne, hQ3⟩ := isDegQ3_iff.mp h
  isDegQ3_iff.mpr ⟨hne, fun x ↦ let ⟨B, h1, h2, h3, hx, h4⟩ := hQ3 x
    ⟨B, h1, h2, h3.trans hmn, hx, h4⟩⟩

/-- Monotonicity of `IsDegQo` in $n$. -/
theorem IsDegQo.mono (hmn : m ≤ n) (h : IsDegQo Y m) : IsDegQo Y n :=
  let ⟨B, h1, h2, h3, h4⟩ := isDegQo_iff.mp h; isDegQo_iff.mpr ⟨B, h1, h2, h3.trans hmn, h4⟩

/-- Monotonicity of `IsDegQ4` in $n$. -/
theorem IsDegQ4.mono (hmn : m ≤ n) (h : IsDegQ4 Y m) : IsDegQ4 Y n :=
  let ⟨B, h1, h2, h3, h4⟩ := isDegQ4_iff.mp h; isDegQ4_iff.mpr ⟨B, h1, h2, h3.trans hmn, h4⟩

/-- Monotonicity of `IsDegQ5` in $n$. -/
theorem IsDegQ5.mono (hmn : m ≤ n) (h : IsDegQ5 Y m) : IsDegQ5 Y n :=
  let ⟨hne, hQ5⟩ := isDegQ5_iff.mp h
  isDegQ5_iff.mpr ⟨hne, fun 𝒰 hfin hU ↦ let ⟨D, h1, h2, h3, h4⟩ := hQ5 𝒰 hfin hU
    ⟨D, h1, h2, h3.trans (Nat.cast_le.mpr hmn), h4⟩⟩

/-- Stepping `IsDegQ6` from degree $m$ to $m + 1$. -/
theorem IsDegQ6.succ (h : IsDegQ6 Y m) : IsDegQ6 Y (m + 1) := by
  obtain ⟨hne, hQ6⟩ := isDegQ6_iff.mp h
  refine isDegQ6_iff.mpr ⟨hne, fun U hU ↦ ?_⟩
  obtain ⟨D, h1, h2, h3, h4⟩ := hQ6 (fun i : Fin (m + 1) ↦ U i.castSucc) fun i ↦ hU i.castSucc
  obtain ⟨x, hx⟩ := (hU (Fin.last (m + 1))).2
  refine ⟨D ∪ {x}, h1.mono subset_union_left, h2.union isCompact_singleton, ?_, fun i ↦
    Fin.lastCases ⟨x, Or.inr rfl, hx⟩
      (fun j ↦ (h4 j).mono (inter_subset_inter_left _ subset_union_left)) i⟩
  calc ENat.card (ConnectedComponents ↥(D ∪ {x}))
      ≤ ENat.card (ConnectedComponents D) + 1 := enatCard_connectedComponents_union_singleton_le D x
    _ ≤ (m : ℕ∞) + 1 := add_le_add h3 le_rfl
    _ = ((m + 1 : ℕ) : ℕ∞) := by push_cast; rfl

/-- Monotonicity of `IsDegQ6` in $n$. -/
theorem IsDegQ6.mono (hmn : m ≤ n) (h : IsDegQ6 Y m) : IsDegQ6 Y n := by
  induction hmn with | refl => exact h | step _ ih => exact ih.succ

/-- Monotonicity of `IsDegQ7` in $n$. -/
theorem IsDegQ7.mono (hmn : m ≤ n) (h : IsDegQ7 Y m) : IsDegQ7 Y n :=
  let ⟨hne, hQ7⟩ := isDegQ7_iff.mp h; isDegQ7_iff.mpr ⟨hne, hQ7.trans (Nat.cast_le.mpr hmn)⟩

/-- Every $n$-$Q1$ space is $n$-$Q2$. -/
theorem IsDegQ1.isDegQ2 (h : IsDegQ1 Y n) : IsDegQ2 Y n :=
  let ⟨B, h1, h2, h3, hB⟩ := isDegQ1_iff.mp h
  isDegQ2_iff.mpr ⟨B, h1, h2, h3, fun x ↦
    let ⟨D, hD, hx, hBD⟩ := hB x; ⟨D, hD, interior_subset hx, hBD⟩⟩

/-- Every $n$-$Q2$ space is $n$-$Q3$. -/
theorem IsDegQ2.isDegQ3 (h : IsDegQ2 Y n) : IsDegQ3 Y n := by
  obtain ⟨B, ⟨b₁, -⟩, hB_fin, hB_card, hB⟩ := isDegQ2_iff.mp h
  refine isDegQ3_iff.mpr ⟨⟨b₁⟩, fun x ↦ ?_⟩
  obtain ⟨Dx, hDx, hxDx, b₀, hb₀B, hb₀Dx⟩ := hB x
  refine ⟨insert x (B \ {b₀}), ⟨x, mem_insert x _⟩, hB_fin.sdiff.insert x,
    (Set.ncard_insert_le x (B \ {b₀})).trans
      ((Set.ncard_sdiff_singleton_add_one hb₀B hB_fin).le.trans hB_card),
    mem_insert x _, fun U _ ⟨u, huU⟩ ↦ ?_⟩
  obtain ⟨Du, hDu, huDu, b, hbB, hbDu⟩ := hB u
  by_cases hbb₀ : b = b₀
  · exact ⟨Dx ∪ Du, isContinuum_union hDx hDu ⟨b₀, hb₀Dx, hbb₀ ▸ hbDu⟩,
      ⟨x, mem_insert x _, Or.inl hxDx⟩, ⟨u, Or.inr huDu, huU⟩⟩
  · exact ⟨Du, hDu, ⟨b, Or.inr ⟨hbB, hbb₀⟩, hbDu⟩, ⟨u, huDu, huU⟩⟩

/-- Every $n$-$Q3$ space is $n$-$Q4$. -/
theorem IsDegQ3.isDegQ4 (h : IsDegQ3 Y n) : IsDegQ4 Y n := by
  obtain ⟨⟨x₀⟩, hQ3⟩ := isDegQ3_iff.mp h
  obtain ⟨B, h1, h2, h3, -, hB⟩ := hQ3 x₀
  exact isDegQ4_iff.mpr ⟨B, h1, h2, h3, hB⟩

/-- Every $n$-$Q1$ space is $n$-$Qo$. -/
theorem IsDegQ1.isDegQo (h : IsDegQ1 Y n) : IsDegQo Y n := by
  obtain ⟨B, h1, h2, h3, hB⟩ := isDegQ1_iff.mp h
  refine isDegQo_iff.mpr ⟨B, h1, h2, h3, fun U _ ⟨u, huU⟩ ↦ ?_⟩
  obtain ⟨Du, hDu, hu_int, b, hbB, hbDu⟩ := hB u
  obtain ⟨Db, hDb, hb_int, -⟩ := hB b
  exact ⟨Du ∪ Db, isContinuum_union hDu hDb ⟨b, hbDu, interior_subset hb_int⟩,
    ⟨b, hbB, interior_mono subset_union_right hb_int⟩,
    ⟨u, interior_mono subset_union_left hu_int, huU⟩⟩

/-- Every $n$-$Qo$ space is $n$-$Q4$. -/
theorem IsDegQo.isDegQ4 (h : IsDegQo Y n) : IsDegQ4 Y n :=
  let ⟨B, h1, h2, h3, hB⟩ := isDegQo_iff.mp h
  isDegQ4_iff.mpr ⟨B, h1, h2, h3, fun U hUo hUne ↦ let ⟨D, hD, hBD, hDU⟩ := hB U hUo hUne
    ⟨D, hD, hBD.mono (inter_subset_inter_right B interior_subset),
      hDU.mono (inter_subset_inter_left U interior_subset)⟩⟩

/-- Every $n$-$Q4$ space is $(n + 1)$-$Q3$. -/
theorem IsDegQ4.isDegQ3_succ (h : IsDegQ4 Y n) : IsDegQ3 Y (n + 1) := by
  obtain ⟨B, ⟨b₁, -⟩, hB_fin, hB_card, hB⟩ := isDegQ4_iff.mp h
  refine isDegQ3_iff.mpr ⟨⟨b₁⟩, fun x ↦ ⟨insert x B, ⟨x, mem_insert x B⟩, hB_fin.insert x,
    (Set.ncard_insert_le x B).trans (Nat.add_le_add_right hB_card 1), mem_insert x B,
    fun U hUo hUne ↦ let ⟨D, hD, hBD, hDU⟩ := hB U hUo hUne
      ⟨D, hD, hBD.mono (inter_subset_inter_left D (subset_insert x B)), hDU⟩⟩⟩

/-- Every $n$-$Q4$ space is $n$-$Q5$. -/
theorem IsDegQ4.isDegQ5 (h : IsDegQ4 Y n) : IsDegQ5 Y n := by
  obtain ⟨B, ⟨b₀, hb₀B⟩, hB_fin, hB_card, hB⟩ := isDegQ4_iff.mp h
  refine isDegQ5_iff.mpr ⟨⟨b₀⟩, fun 𝒰 h𝒰_fin h𝒰_open ↦ ?_⟩
  rcases eq_empty_or_nonempty 𝒰 with rfl | ⟨U₀, hU₀⟩
  · refine ⟨{b₀}, singleton_nonempty b₀, isCompact_singleton, ?_, fun _ h ↦ h.elim⟩
    rw [enatCard_connectedComponents_eq_one_iff_isConnected.mpr isConnected_singleton]
    exact Nat.cast_le.mpr
      (le_trans (Nat.succ_le_of_lt ((Set.ncard_pos hB_fin).mpr ⟨b₀, hb₀B⟩)) hB_card)
  · choose D hD_cont hDB hDU using fun U : 𝒰 ↦ hB U.1 (h𝒰_open U.1 U.2).1 (h𝒰_open U.1 U.2).2
    have : Finite 𝒰 := h𝒰_fin.to_subtype
    refine ⟨⋃ U : 𝒰, D U, (hD_cont ⟨U₀, hU₀⟩).nonempty.mono (subset_iUnion D ⟨U₀, hU₀⟩),
      isCompact_iUnion fun U ↦ (hD_cont U).isCompact, ?_, fun U hU ↦
        (hDU ⟨U, hU⟩).mono (inter_subset_inter_left U (subset_iUnion D ⟨U, hU⟩))⟩
    rw [show (⋃ U : 𝒰, D U) = ⋃ U ∈ (univ : Set 𝒰), D U by simp]
    exact enatCard_connectedComponents_biUnion_le hB_fin hB_card fun U _ ↦
      ⟨(hD_cont U).isConnected, (hDB U).mono (by rw [inter_comm])⟩

/-- Every $n$-$Q5$ space is $n$-$Q6$. -/
theorem IsDegQ5.isDegQ6 (h : IsDegQ5 Y n) : IsDegQ6 Y n :=
  let ⟨hne, hfin⟩ := isDegQ5_iff_fin.mp h; isDegQ6_iff.mpr ⟨hne, fun U hU ↦ hfin U hU⟩

/-- Every $n$-$Q6$ space has at most $n$ connected components ($n$-$Q7$). -/
theorem IsDegQ6.isDegQ7 (h : IsDegQ6 Y n) : IsDegQ7 Y n := by
  obtain ⟨hne, hQ6⟩ := isDegQ6_iff.mp h
  refine isDegQ7_iff.mpr ⟨hne, by_contra fun hgt ↦ ?_⟩
  obtain ⟨U, hUo, hUne, hUd, hUu⟩ :=
    exists_pairwiseDisjoint_isOpen_of_lt_enatCard_connectedComponents (not_le.mp hgt)
  obtain ⟨D, -, -, hD_card, hD_hit⟩ := hQ6 U fun i ↦ ⟨hUo i, hUne i⟩
  have hle := le_enatCard_connectedComponents_of_pairwiseDisjoint_isOpen
    (U := fun i : Fin (n + 1) ↦ (Subtype.val : D → Y) ⁻¹' U i)
    (fun i ↦ (hUo i).preimage continuous_subtype_val)
    (fun i ↦ let ⟨x, hxD, hxU⟩ := hD_hit i; ⟨⟨x, hxD⟩, hxU⟩)
    (fun i j hij ↦ (hUd hij).preimage Subtype.val)
    (by rw [← preimage_iUnion, hUu, preimage_univ])
  exact Nat.not_succ_le_self n (Nat.cast_le.mp (by
    simpa [ENat.card_eq_coe_fintype_card] using hle.trans hD_card))

/-- Every $n$-$Q7$ space requires $1 \le n$. -/
theorem IsDegQ7.one_le (h : IsDegQ7 Y n) : 1 ≤ n := by
  obtain ⟨hne, hcard⟩ := isDegQ7_iff.mp h
  have hcc : Nonempty (ConnectedComponents Y) := ConnectedComponents.nonempty_iff_nonempty.mpr hne
  exact_mod_cast ((ENat.one_le_card_iff_nonempty _).mpr hcc).trans hcard

/-- A topological space is $1$-$Q7$ if and only if it is connected. -/
theorem isDegQ7_one_iff_connectedSpace : IsDegQ7 Y 1 ↔ ConnectedSpace Y := by
  rw [isDegQ7_iff, Nat.cast_one, ENat.card_le_one_iff_subsingleton]
  refine ⟨fun ⟨hne, _⟩ ↦ ?_, fun hY ↦ ⟨hY.toNonempty, inferInstance⟩⟩
  have hpre : PreconnectedSpace Y := preconnectedSpace_iff_connectedComponent.mpr fun x ↦
    eq_univ_iff_forall.mpr fun y ↦ ConnectedComponents.coe_eq_coe'.mp (Subsingleton.elim _ _)
  exact ConnectedSpace.mk (toPreconnectedSpace := hpre) (toNonempty := hne)

/-- A space $Y$ is $1$-$Q2$ if and only if it is nonempty and continuumwise connected. -/
theorem isDegQ2_one_iff_isContinuumwiseConnected :
    IsDegQ2 Y 1 ↔ Nonempty Y ∧ IsContinuumwiseConnected Y := by
  rw [isDegQ2_iff, isContinuumwiseConnected_iff]
  refine ⟨fun ⟨B, h1, h2, h3, hB⟩ ↦ ?_, fun ⟨⟨b⟩, hcw⟩ ↦ ⟨{b}, singleton_nonempty b,
    finite_singleton b, (ncard_singleton b).le, fun x ↦
      let ⟨K, hK, hx, hb⟩ := hcw x b; ⟨K, hK, hx, ⟨b, rfl, hb⟩⟩⟩⟩
  obtain ⟨b, rfl⟩ := Set.ncard_eq_one.mp (le_antisymm h3 ((Set.ncard_pos h2).mpr h1))
  refine ⟨⟨b⟩, fun x y ↦ ?_⟩
  obtain ⟨Dx, hDx, hx, _, hb₁, hb₁Dx⟩ := hB x
  obtain ⟨Dy, hDy, hy, _, hb₂, hb₂Dy⟩ := hB y
  rw [mem_singleton_iff] at hb₁ hb₂
  exact ⟨Dx ∪ Dy, isContinuum_union hDx hDy ⟨b, hb₁ ▸ hb₁Dx, hb₂ ▸ hb₂Dy⟩, Or.inl hx, Or.inr hy⟩

/-- Every $n$-$Q1$ space is nonempty. -/
lemma IsDegQ1.nonempty (h : IsDegQ1 Y n) : Nonempty Y :=
  let ⟨_, ⟨b, _⟩, _⟩ := isDegQ1_iff.mp h; ⟨b⟩
/-- Every $n$-$Q2$ space is nonempty. -/
lemma IsDegQ2.nonempty (h : IsDegQ2 Y n) : Nonempty Y :=
  let ⟨_, ⟨b, _⟩, _⟩ := isDegQ2_iff.mp h; ⟨b⟩
/-- Every $n$-$Q3$ space is nonempty. -/
lemma IsDegQ3.nonempty (h : IsDegQ3 Y n) : Nonempty Y := (isDegQ3_iff.mp h).1
/-- Every $n$-$Qo$ space is nonempty. -/
lemma IsDegQo.nonempty (h : IsDegQo Y n) : Nonempty Y :=
  let ⟨_, ⟨b, _⟩, _⟩ := isDegQo_iff.mp h; ⟨b⟩
/-- Every $n$-$Q4$ space is nonempty. -/
lemma IsDegQ4.nonempty (h : IsDegQ4 Y n) : Nonempty Y :=
  let ⟨_, ⟨b, _⟩, _⟩ := isDegQ4_iff.mp h; ⟨b⟩
/-- Every $n$-$Q5$ space is nonempty. -/
lemma IsDegQ5.nonempty (h : IsDegQ5 Y n) : Nonempty Y := (isDegQ5_iff.mp h).1
/-- Every $n$-$Q6$ space is nonempty. -/
lemma IsDegQ6.nonempty (h : IsDegQ6 Y n) : Nonempty Y := (isDegQ6_iff.mp h).1
/-- Every $n$-$Q7$ space is nonempty. -/
lemma IsDegQ7.nonempty (h : IsDegQ7 Y n) : Nonempty Y := (isDegQ7_iff.mp h).1

private lemma homeo_img_inter (f : Y ≃ₜ Z) {A B : Set Y} (h : (A ∩ B).Nonempty) :
    ((f '' A) ∩ (f '' B)).Nonempty := let ⟨x, ha, hb⟩ := h; ⟨f x, ⟨x, ha, rfl⟩, ⟨x, hb, rfl⟩⟩

private lemma homeo_pre_open (f : Y ≃ₜ Z) {U : Set Z} (hUo : IsOpen U) (hUne : U.Nonempty) :
    IsOpen (f ⁻¹' U) ∧ (f ⁻¹' U).Nonempty :=
  ⟨hUo.preimage f.continuous, let ⟨u, hu⟩ := hUne; ⟨f.symm u, by simpa using hu⟩⟩

private lemma homeo_img_inter_pre (f : Y ≃ₜ Z) {D : Set Y} {U : Set Z}
    (h : (D ∩ f ⁻¹' U).Nonempty) : ((f '' D) ∩ U).Nonempty :=
  let ⟨x, hxD, hxU⟩ := h; ⟨f x, ⟨x, hxD, rfl⟩, hxU⟩

private lemma isDegQ1_of_homeomorph (f : Y ≃ₜ Z) (h : IsDegQ1 Y n) : IsDegQ1 Z n :=
  let ⟨S, h1, h2, h3, hS⟩ := isDegQ1_iff.mp h
  isDegQ1_iff.mpr ⟨f '' S, h1.image f, h2.image f, (Set.ncard_image_le h2).trans h3, fun b ↦
    let ⟨D, hD, hb, hSD⟩ := hS (f.symm b)
    ⟨f '' D, hD.image f.continuous.continuousOn,
      f.image_interior D ▸ ⟨f.symm b, hb, f.apply_symm_apply b⟩, homeo_img_inter f hSD⟩⟩

/-- Homeomorphisms preserve and reflect `IsDegQ1`. -/
theorem isDegQ1_congr (e : Y ≃ₜ Z) : IsDegQ1 Y n ↔ IsDegQ1 Z n :=
  ⟨isDegQ1_of_homeomorph e, isDegQ1_of_homeomorph e.symm⟩

private lemma isDegQ2_of_homeomorph (f : Y ≃ₜ Z) (h : IsDegQ2 Y n) : IsDegQ2 Z n :=
  let ⟨S, h1, h2, h3, hS⟩ := isDegQ2_iff.mp h
  isDegQ2_iff.mpr ⟨f '' S, h1.image f, h2.image f, (Set.ncard_image_le h2).trans h3, fun b ↦
    let ⟨D, hD, hb, hSD⟩ := hS (f.symm b)
    ⟨f '' D, hD.image f.continuous.continuousOn,
      ⟨f.symm b, hb, f.apply_symm_apply b⟩, homeo_img_inter f hSD⟩⟩

/-- Homeomorphisms preserve and reflect `IsDegQ2`. -/
theorem isDegQ2_congr (e : Y ≃ₜ Z) : IsDegQ2 Y n ↔ IsDegQ2 Z n :=
  ⟨isDegQ2_of_homeomorph e, isDegQ2_of_homeomorph e.symm⟩

private lemma isDegQ3_of_homeomorph (f : Y ≃ₜ Z) (h : IsDegQ3 Y n) : IsDegQ3 Z n :=
  let ⟨hne, hQ3⟩ := isDegQ3_iff.mp h
  isDegQ3_iff.mpr ⟨Nonempty.map f hne, fun b ↦
    let ⟨S, h1, h2, h3, hbS, hS⟩ := hQ3 (f.symm b)
    ⟨f '' S, h1.image f, h2.image f, (Set.ncard_image_le h2).trans h3,
      ⟨f.symm b, hbS, f.apply_symm_apply b⟩, fun U hUo hUne ↦
        let ⟨hPo, hPne⟩ := homeo_pre_open f hUo hUne
        let ⟨D, hD, hSD, hDU⟩ := hS (f ⁻¹' U) hPo hPne
        ⟨f '' D, hD.image f.continuous.continuousOn, homeo_img_inter f hSD,
          homeo_img_inter_pre f hDU⟩⟩⟩

/-- Homeomorphisms preserve and reflect `IsDegQ3`. -/
theorem isDegQ3_congr (e : Y ≃ₜ Z) : IsDegQ3 Y n ↔ IsDegQ3 Z n :=
  ⟨isDegQ3_of_homeomorph e, isDegQ3_of_homeomorph e.symm⟩

private lemma isDegQo_of_homeomorph (f : Y ≃ₜ Z) (h : IsDegQo Y n) : IsDegQo Z n :=
  let ⟨S, h1, h2, h3, hS⟩ := isDegQo_iff.mp h
  isDegQo_iff.mpr ⟨f '' S, h1.image f, h2.image f, (Set.ncard_image_le h2).trans h3,
    fun U hUo hUne ↦
      let ⟨hPo, hPne⟩ := homeo_pre_open f hUo hUne
      let ⟨D, hD, hSD, hDU⟩ := hS (f ⁻¹' U) hPo hPne
      ⟨f '' D, hD.image f.continuous.continuousOn,
        f.image_interior D ▸ homeo_img_inter f hSD, f.image_interior D ▸ homeo_img_inter_pre f hDU⟩⟩

/-- Homeomorphisms preserve and reflect `IsDegQo`. -/
theorem isDegQo_congr (e : Y ≃ₜ Z) : IsDegQo Y n ↔ IsDegQo Z n :=
  ⟨isDegQo_of_homeomorph e, isDegQo_of_homeomorph e.symm⟩

private lemma isDegQ4_of_homeomorph (f : Y ≃ₜ Z) (h : IsDegQ4 Y n) : IsDegQ4 Z n :=
  let ⟨S, h1, h2, h3, hS⟩ := isDegQ4_iff.mp h
  isDegQ4_iff.mpr ⟨f '' S, h1.image f, h2.image f, (Set.ncard_image_le h2).trans h3,
    fun U hUo hUne ↦
      let ⟨hPo, hPne⟩ := homeo_pre_open f hUo hUne
      let ⟨D, hD, hSD, hDU⟩ := hS (f ⁻¹' U) hPo hPne
      ⟨f '' D, hD.image f.continuous.continuousOn, homeo_img_inter f hSD,
        homeo_img_inter_pre f hDU⟩⟩

/-- Homeomorphisms preserve and reflect `IsDegQ4`. -/
theorem isDegQ4_congr (e : Y ≃ₜ Z) : IsDegQ4 Y n ↔ IsDegQ4 Z n :=
  ⟨isDegQ4_of_homeomorph e, isDegQ4_of_homeomorph e.symm⟩

private lemma isDegQ5_of_homeomorph (f : Y ≃ₜ Z) (h : IsDegQ5 Y n) : IsDegQ5 Z n :=
  let ⟨hne, hQ5⟩ := isDegQ5_iff.mp h
  isDegQ5_iff.mpr ⟨Nonempty.map f hne, fun 𝒰 h𝒰_fin h𝒰 ↦
    let ⟨D, h1, h2, h3, h4⟩ := hQ5 ((fun U ↦ f ⁻¹' U) '' 𝒰) (h𝒰_fin.image _)
      (by rintro _ ⟨U, hU, rfl⟩; exact homeo_pre_open f (h𝒰 U hU).1 (h𝒰 U hU).2)
    ⟨f '' D, h1.image f, h2.image f.continuous,
      (enatCard_connectedComponents_image_le f.continuous.continuousOn).trans h3,
      fun U hU ↦ homeo_img_inter_pre f (h4 (f ⁻¹' U) ⟨U, hU, rfl⟩)⟩⟩

/-- Homeomorphisms preserve and reflect `IsDegQ5`. -/
theorem isDegQ5_congr (e : Y ≃ₜ Z) : IsDegQ5 Y n ↔ IsDegQ5 Z n :=
  ⟨isDegQ5_of_homeomorph e, isDegQ5_of_homeomorph e.symm⟩

private lemma isDegQ6_of_homeomorph (f : Y ≃ₜ Z) (h : IsDegQ6 Y n) : IsDegQ6 Z n :=
  let ⟨hne, hQ6⟩ := isDegQ6_iff.mp h
  isDegQ6_iff.mpr ⟨Nonempty.map f hne, fun U hU ↦
    let ⟨D, h1, h2, h3, h4⟩ := hQ6 (fun i ↦ f ⁻¹' U i) fun i ↦ homeo_pre_open f (hU i).1 (hU i).2
    ⟨f '' D, h1.image f, h2.image f.continuous,
      (enatCard_connectedComponents_image_le f.continuous.continuousOn).trans h3,
      fun i ↦ homeo_img_inter_pre f (h4 i)⟩⟩

/-- Homeomorphisms preserve and reflect `IsDegQ6`. -/
theorem isDegQ6_congr (e : Y ≃ₜ Z) : IsDegQ6 Y n ↔ IsDegQ6 Z n :=
  ⟨isDegQ6_of_homeomorph e, isDegQ6_of_homeomorph e.symm⟩

private lemma isDegQ7_of_homeomorph (f : Y ≃ₜ Z) (h : IsDegQ7 Y n) : IsDegQ7 Z n := by
  obtain ⟨hne, hQ7⟩ := isDegQ7_iff.mp h
  have hbij : Bijective f.continuous.connectedComponentsMap := ⟨fun c₁ c₂ hEq ↦ by
    obtain ⟨a₁, rfl⟩ := ConnectedComponents.surjective_coe c₁
    obtain ⟨a₂, rfl⟩ := ConnectedComponents.surjective_coe c₂
    change ConnectedComponents.mk (f a₁) = ConnectedComponents.mk (f a₂) at hEq
    rw [ConnectedComponents.coe_eq_coe'] at hEq ⊢
    simpa using f.symm.continuous.mapsTo_connectedComponent (f a₂) hEq,
    fun c ↦ let ⟨b, hb⟩ := ConnectedComponents.surjective_coe c
      ⟨ConnectedComponents.mk (f.symm b), hb ▸ by
        change ConnectedComponents.mk (f (f.symm b)) = _; rw [f.apply_symm_apply]⟩⟩
  exact isDegQ7_iff.mpr
    ⟨Nonempty.map f hne, (ENat.card_congr (Equiv.ofBijective _ hbij)).symm ▸ hQ7⟩

/-- Homeomorphisms preserve and reflect `IsDegQ7`. -/
theorem isDegQ7_congr (e : Y ≃ₜ Z) : IsDegQ7 Y n ↔ IsDegQ7 Z n :=
  ⟨isDegQ7_of_homeomorph e, isDegQ7_of_homeomorph e.symm⟩
end Implications

end Papers.arxiv_2403_15595
