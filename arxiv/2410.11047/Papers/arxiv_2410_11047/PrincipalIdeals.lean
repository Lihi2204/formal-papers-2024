module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Turaev, "Principal ideals in a
   plactic monoid always intersect", arXiv:2410.11047, https://arxiv.org/abs/2410.11047.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_11047.EqualContent
public import Papers.arxiv_2410_11047.Reversibility


/-!
# Intersections of Principal Ideals and Reversibility of Plactic Monoids

This module formalizes Section 4 (main results) and the concrete French-tableau examples of
Section 1 of Daniel Turaev, *"Principal ideals in a plactic monoid always intersect"*
(`arXiv:2410.11047`):

1. Concrete French-convention semistandard tableau examples from Section 1 (`tableau_example1`,
   `tableau_example2`), including the explicit row reading `34231122` and column reading
   `32143122` in `0`-indexed `Fin 4`.
2. Section 4, Proposition 4.1 `\label{mainprop}` (`placticFin_principalIdeals_intersect`): in
   every finite-rank plactic monoid `FreeMonoid.Plactic (Fin n)`, any two principal ideals
   (left-left, right-right, right-left, or left-right) intersect, and hence
   `FreeMonoid.Plactic (Fin n)` is both right reversible (`placticFin_isRightReversible`) and
   left reversible (`placticFin_isLeftReversible`).
3. Section 4 Corollary (`placticNat_isLeftReversible`, `placticNat_isRightReversible`,
   `placticNat_principalIdeals_intersect`, `placticNatUnion_isLeftReversible`,
   `placticNatUnion_isRightReversible`): the infinite-rank plactic monoid `FreeMonoid.Plactic ℕ`
   (and its union-presentation model `PresentedMonoid FreeMonoid.Plactic.KnuthUnionRel`) is both
   left and right reversible.

## Main declarations

* `Papers.arxiv_2410_11047.tableau_example1`, `Papers.arxiv_2410_11047.tableau_example2`:
  Section 1 French-convention tableau examples and row/column readings.
* `Papers.arxiv_2410_11047.placticFin_principalLeftIdeal_inter_nonempty`,
  `Papers.arxiv_2410_11047.placticFin_principalRightIdeal_inter_nonempty`,
  `Papers.arxiv_2410_11047.placticFin_principalRight_left_inter_nonempty`,
  `Papers.arxiv_2410_11047.placticFin_principalIdeals_intersect`,
  `Papers.arxiv_2410_11047.placticFin_isRightReversible`,
  `Papers.arxiv_2410_11047.placticFin_isLeftReversible`: Section 4, Proposition 4.1
  `\label{mainprop}` and reversibility of finite-rank plactic monoids.
* `Papers.arxiv_2410_11047.placticNat_principalRightIdeal_inter_nonempty`,
  `Papers.arxiv_2410_11047.placticNat_principalLeftIdeal_inter_nonempty`,
  `Papers.arxiv_2410_11047.placticNat_principalIdeals_intersect`,
  `Papers.arxiv_2410_11047.placticNat_isLeftReversible`,
  `Papers.arxiv_2410_11047.placticNat_isRightReversible`,
  `Papers.arxiv_2410_11047.placticNatUnion_isLeftReversible`,
  `Papers.arxiv_2410_11047.placticNatUnion_isRightReversible`: Section 4 Corollary on the
  infinite-rank plactic monoid.

## Source correspondence

* `main.tex`:
  * Section 1, lines 127--130 (first tableau example): `tableau_example1`.
  * Section 1, lines 140--144 (second tableau example, row and column readings):
    `tableau_example2`.
  * Section 4, lines 246--256 (Proposition 4.1 `\label{mainprop}` and finite-rank reversibility):
    `placticFin_principalLeftIdeal_inter_nonempty`,
    `placticFin_principalRightIdeal_inter_nonempty`,
    `placticFin_principalRight_left_inter_nonempty`,
    `placticFin_principalIdeals_intersect`,
    `placticFin_isRightReversible`,
    `placticFin_isLeftReversible`.
  * Section 4, lines 259--264 (Corollary on $P_\mathbb{N}$):
    `placticNat_principalRightIdeal_inter_nonempty`,
    `placticNat_principalLeftIdeal_inter_nonempty`,
    `placticNat_principalIdeals_intersect`,
    `placticNat_isLeftReversible`,
    `placticNat_isRightReversible`,
    `placticNatUnion_isLeftReversible`,
    `placticNatUnion_isRightReversible`.

## Formalization Notes

None.
-/

public section

open List TauCeti FreeMonoid

namespace Papers.arxiv_2410_11047

section TableauExamples

private lemma isRowAbove_of_concrete {α : Type*} [LinearOrder α]
    {r₁ r₂ : List α} (hlen : r₂.length ≤ r₁.length)
    (hlt : ∀ (c : Fin r₂.length), r₁[c.val]'(lt_of_lt_of_le c.isLt hlen) < r₂[c.val]'c.isLt) :
    r₁.IsRowAbove r₂ :=
  ⟨hlen, fun c _ hc₂ => hlt ⟨c, hc₂⟩⟩

/-- In `0`-indexed `Fin 5` (corresponding to `1,2,3,4,5` in `1`-indexed notation), the
bottom-to-top French rows `1 2 3`, `2 4`, `4 5` (stored longest-row-first as
`[[0, 1, 2], [1, 3], [3, 4]]` in `List.IsTableauRows`) form a valid semistandard tableau. -/
theorem tableau_example1 :
    ([[0, 1, 2], [1, 3], [3, 4]] : List (List (Fin 5))).IsTableauRows := by
  refine ⟨by decide, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide
  · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨isRowAbove_of_concrete (by decide) (by decide),
      isRowAbove_of_concrete (by decide) (by decide)⟩

/-- In `0`-indexed `Fin 4` (corresponding to `1,2,3,4`), the tableau `t` with bottom-to-top
French rows `1 1 2 2`, `2 3`, `3 4` (`[[0, 0, 1, 1], [1, 2], [2, 3]]`) is valid, has row reading
`34231122` (`[2, 3, 1, 2, 0, 0, 1, 1]`) and column reading `32143122`
(`[2, 1, 0, 3, 2, 0, 1, 1]`), and both readings represent the same element of `Plactic (Fin 4)`. -/
theorem tableau_example2 :
    let t : List (List (Fin 4)) := [[0, 0, 1, 1], [1, 2], [2, 3]]
    t.IsTableauRows ∧
      t.rowReading = [2, 3, 1, 2, 0, 0, 1, 1] ∧
      t.colReading = [2, 1, 0, 3, 2, 0, 1, 1] ∧
      Plactic.mk (FreeMonoid.ofList t.rowReading) =
        Plactic.mk (FreeMonoid.ofList t.colReading) := by
  intro t
  have ht : t.IsTableauRows := by
    refine ⟨by decide, ?_, ?_⟩
    · intro r hr
      simp only [t, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> decide
    · simp only [t, List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact ⟨isRowAbove_of_concrete (by decide) (by decide),
        isRowAbove_of_concrete (by decide) (by decide)⟩
  refine ⟨ht, by decide, by decide, ?_⟩
  apply Plactic.tableauEquiv.injective
  apply Subtype.ext
  change (Plactic.tableauEquiv (Plactic.mk (FreeMonoid.ofList t.rowReading))).1 =
    (Plactic.tableauEquiv (Plactic.mk (FreeMonoid.ofList t.colReading))).1
  rw [Plactic.tableauEquiv_apply, Plactic.tableauEquiv_apply,
    Plactic.tableauOf_mk_rowReading ⟨t, ht⟩, Plactic.tableauOf_mk_colReading ⟨t, ht⟩]

end TableauExamples

section FiniteRankPrincipalIdeals

/-- In `Plactic (Fin n)`, any two principal left ideals intersect: since
`Plactic.content (v * u) = Plactic.content (u * v)`, there exists `X` with
`(X * v) * u = (X * u) * v`. -/
theorem placticFin_principalLeftIdeal_inter_nonempty (n : ℕ) (u v : Plactic (Fin n)) :
    (principalLeftIdeal (Plactic (Fin n)) u ∩
      principalLeftIdeal (Plactic (Fin n)) v).Nonempty := by
  have hcontent : Plactic.content (v * u) = Plactic.content (u * v) := by
    rw [Plactic.content_mul, Plactic.content_mul, add_comm]
  obtain ⟨X, hX⟩ := exists_mul_left_eq_of_content_eq hcontent
  refine ⟨(X * v) * u, ?_⟩
  rw [Set.mem_inter_iff, mem_principalLeftIdeal, mem_principalLeftIdeal]
  refine ⟨⟨X * v, rfl⟩, ⟨X * u, ?_⟩⟩
  calc
    (X * u) * v = X * (u * v) := mul_assoc X u v
    _ = X * (v * u) := hX.symm
    _ = (X * v) * u := (mul_assoc X v u).symm

/-- Every finite-rank plactic monoid `Plactic (Fin n)` is right reversible. -/
theorem placticFin_isRightReversible (n : ℕ) :
    IsRightReversible (Plactic (Fin n)) :=
  isRightReversible_of_principal (placticFin_principalLeftIdeal_inter_nonempty n)

/-- Every finite-rank plactic monoid `Plactic (Fin n)` is left reversible. -/
theorem placticFin_isLeftReversible (n : ℕ) :
    IsLeftReversible (Plactic (Fin n)) :=
  (placticFin_isLeftReversible_iff_isRightReversible n).mpr (placticFin_isRightReversible n)

/-- In `Plactic (Fin n)`, any two principal right ideals intersect. -/
theorem placticFin_principalRightIdeal_inter_nonempty (n : ℕ) (u v : Plactic (Fin n)) :
    (principalRightIdeal (Plactic (Fin n)) u ∩
      principalRightIdeal (Plactic (Fin n)) v).Nonempty :=
  isLeftReversible_iff_principal.mp (placticFin_isLeftReversible n) u v

/-- In any monoid `M`, a principal right ideal `u M` and a principal left ideal `M v` intersect at
`u * v`. -/
theorem principalRight_left_inter_nonempty {M : Type*} [Monoid M] (u v : M) :
    (principalRightIdeal M u ∩ principalLeftIdeal M v).Nonempty := by
  refine ⟨u * v, ?_⟩
  rw [Set.mem_inter_iff, mem_principalRightIdeal, mem_principalLeftIdeal]
  exact ⟨⟨v, rfl⟩, ⟨u, rfl⟩⟩

/-- In `Plactic (Fin n)`, every principal right ideal intersects every principal left ideal. -/
theorem placticFin_principalRight_left_inter_nonempty (n : ℕ) (u v : Plactic (Fin n)) :
    (principalRightIdeal (Plactic (Fin n)) u ∩
      principalLeftIdeal (Plactic (Fin n)) v).Nonempty :=
  principalRight_left_inter_nonempty u v

/-- In a plactic monoid `Plactic (Fin n)` of any finite rank `n`, any two principal ideals always
intersect (whether left-left, right-right, right-left, or left-right). -/
theorem placticFin_principalIdeals_intersect (n : ℕ) (u v : Plactic (Fin n)) :
    (principalLeftIdeal (Plactic (Fin n)) u ∩
        principalLeftIdeal (Plactic (Fin n)) v).Nonempty ∧
      (principalRightIdeal (Plactic (Fin n)) u ∩
        principalRightIdeal (Plactic (Fin n)) v).Nonempty ∧
      (principalRightIdeal (Plactic (Fin n)) u ∩
        principalLeftIdeal (Plactic (Fin n)) v).Nonempty ∧
      (principalLeftIdeal (Plactic (Fin n)) u ∩
        principalRightIdeal (Plactic (Fin n)) v).Nonempty := by
  refine ⟨placticFin_principalLeftIdeal_inter_nonempty n u v,
    placticFin_principalRightIdeal_inter_nonempty n u v,
    placticFin_principalRight_left_inter_nonempty n u v, ?_⟩
  rw [Set.inter_comm]
  exact placticFin_principalRight_left_inter_nonempty n v u

end FiniteRankPrincipalIdeals

section InfiniteRankCorollary

/-- In the infinite-rank plactic monoid `Plactic ℕ`, any two principal right ideals intersect. -/
theorem placticNat_principalRightIdeal_inter_nonempty (u v : Plactic ℕ) :
    (principalRightIdeal (Plactic ℕ) u ∩ principalRightIdeal (Plactic ℕ) v).Nonempty := by
  obtain ⟨n, u₀, v₀, rfl, rfl⟩ := Plactic.exists_finRank_lift₂ u v
  obtain ⟨z, hz⟩ := placticFin_principalRightIdeal_inter_nonempty n u₀ v₀
  rw [Set.mem_inter_iff, mem_principalRightIdeal, mem_principalRightIdeal] at hz
  obtain ⟨⟨X₀, hX⟩, ⟨Y₀, hY⟩⟩ := hz
  refine ⟨Plactic.finNatEmbed n z, ?_⟩
  rw [Set.mem_inter_iff, mem_principalRightIdeal, mem_principalRightIdeal]
  refine ⟨⟨Plactic.finNatEmbed n X₀, ?_⟩, ⟨Plactic.finNatEmbed n Y₀, ?_⟩⟩
  · rw [← map_mul, hX]
  · rw [← map_mul, hY]

/-- In the infinite-rank plactic monoid `Plactic ℕ`, any two principal left ideals intersect. -/
theorem placticNat_principalLeftIdeal_inter_nonempty (u v : Plactic ℕ) :
    (principalLeftIdeal (Plactic ℕ) u ∩ principalLeftIdeal (Plactic ℕ) v).Nonempty := by
  obtain ⟨n, u₀, v₀, rfl, rfl⟩ := Plactic.exists_finRank_lift₂ u v
  obtain ⟨z, hz⟩ := placticFin_principalLeftIdeal_inter_nonempty n u₀ v₀
  rw [Set.mem_inter_iff, mem_principalLeftIdeal, mem_principalLeftIdeal] at hz
  obtain ⟨⟨X₀, hX⟩, ⟨Y₀, hY⟩⟩ := hz
  refine ⟨Plactic.finNatEmbed n z, ?_⟩
  rw [Set.mem_inter_iff, mem_principalLeftIdeal, mem_principalLeftIdeal]
  refine ⟨⟨Plactic.finNatEmbed n X₀, ?_⟩, ⟨Plactic.finNatEmbed n Y₀, ?_⟩⟩
  · rw [← map_mul, hX]
  · rw [← map_mul, hY]

/-- In `Plactic ℕ`, any two principal ideals (left-left, right-right, right-left, or left-right)
always intersect. -/
theorem placticNat_principalIdeals_intersect (u v : Plactic ℕ) :
    (principalLeftIdeal (Plactic ℕ) u ∩ principalLeftIdeal (Plactic ℕ) v).Nonempty ∧
      (principalRightIdeal (Plactic ℕ) u ∩ principalRightIdeal (Plactic ℕ) v).Nonempty ∧
      (principalRightIdeal (Plactic ℕ) u ∩ principalLeftIdeal (Plactic ℕ) v).Nonempty ∧
      (principalLeftIdeal (Plactic ℕ) u ∩ principalRightIdeal (Plactic ℕ) v).Nonempty := by
  refine ⟨placticNat_principalLeftIdeal_inter_nonempty u v,
    placticNat_principalRightIdeal_inter_nonempty u v,
    principalRight_left_inter_nonempty u v, ?_⟩
  rw [Set.inter_comm]
  exact principalRight_left_inter_nonempty v u

/-- The infinite-rank plactic monoid `Plactic ℕ` is left reversible. -/
theorem placticNat_isLeftReversible : IsLeftReversible (Plactic ℕ) :=
  isLeftReversible_of_principal placticNat_principalRightIdeal_inter_nonempty

/-- The infinite-rank plactic monoid `Plactic ℕ` is right reversible. -/
theorem placticNat_isRightReversible : IsRightReversible (Plactic ℕ) :=
  isRightReversible_of_principal placticNat_principalLeftIdeal_inter_nonempty

/-- Transfer of left reversibility along `Plactic.natUnionPresentationEquiv`: the union
presentation `⟨ℕ | ⋃_{n ∈ ℕ} K_n⟩` is left reversible. -/
theorem placticNatUnion_isLeftReversible :
    IsLeftReversible (PresentedMonoid Plactic.KnuthUnionRel) := by
  rw [isLeftReversible_iff_wordEq]
  intro u v
  let e := Plactic.natUnionPresentationEquiv
  obtain ⟨X, Y, hEq⟩ :=
    isLeftReversible_iff_wordEq.mp placticNat_isLeftReversible (e.symm u) (e.symm v)
  refine ⟨e X, e Y, ?_⟩
  apply e.symm.injective
  simp only [map_mul, MulEquiv.symm_apply_apply]
  exact hEq

/-- Transfer of right reversibility along `Plactic.natUnionPresentationEquiv`: the union
presentation `⟨ℕ | ⋃_{n ∈ ℕ} K_n⟩` is right reversible. -/
theorem placticNatUnion_isRightReversible :
    IsRightReversible (PresentedMonoid Plactic.KnuthUnionRel) := by
  rw [isRightReversible_iff_wordEq]
  intro u v
  let e := Plactic.natUnionPresentationEquiv
  obtain ⟨X, Y, hEq⟩ :=
    isRightReversible_iff_wordEq.mp placticNat_isRightReversible (e.symm u) (e.symm v)
  refine ⟨e X, e Y, ?_⟩
  apply e.symm.injective
  simp only [map_mul, MulEquiv.symm_apply_apply]
  exact hEq

end InfiniteRankCorollary

section NonVacuityWitness

/-- Explicit non-vacuity witness on non-commuting elements `u = 21` (`[1, 0]`) and `v = 31`
(`[2, 0]`) in `Plactic (Fin 3)`: `u ≠ v`, `u * v ≠ v * u`, and both the principal left ideals
and principal right ideals of `u` and `v` have nonempty intersection. -/
theorem placticFin3_nontrivial_principalIdeal_intersection :
    let u : Plactic (Fin 3) := Plactic.mk (FreeMonoid.ofList [1, 0])
    let v : Plactic (Fin 3) := Plactic.mk (FreeMonoid.ofList [2, 0])
    u ≠ v ∧ u * v ≠ v * u ∧
      (principalLeftIdeal (Plactic (Fin 3)) u ∩
        principalLeftIdeal (Plactic (Fin 3)) v).Nonempty ∧
      (principalRightIdeal (Plactic (Fin 3)) u ∩
        principalRightIdeal (Plactic (Fin 3)) v).Nonempty := by
  intro u v
  refine ⟨?_, ?_, placticFin_principalLeftIdeal_inter_nonempty 3 u v,
    placticFin_principalRightIdeal_inter_nonempty 3 u v⟩
  · intro h
    let t₁ : List (List (Fin 3)) := [[0], [1]]
    let t₂ : List (List (Fin 3)) := [[0], [2]]
    have ht₁ : t₁.IsTableauRows := by
      refine ⟨by decide, ?_, ?_⟩
      · intro r hr
        simp only [t₁, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> decide
      · simp only [t₁, List.isChain_cons_cons, List.isChain_singleton, and_true]
        exact isRowAbove_of_concrete (by decide) (by decide)
    have ht₂ : t₂.IsTableauRows := by
      refine ⟨by decide, ?_, ?_⟩
      · intro r hr
        simp only [t₂, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> decide
      · simp only [t₂, List.isChain_cons_cons, List.isChain_singleton, and_true]
        exact isRowAbove_of_concrete (by decide) (by decide)
    have h1 : t₁.colReading = [1, 0] := by decide
    have h2 : t₂.colReading = [2, 0] := by decide
    have hu : u = Plactic.mk (FreeMonoid.ofList t₁.colReading) := by simp [u, h1]
    have hv : v = Plactic.mk (FreeMonoid.ofList t₂.colReading) := by simp [v, h2]
    rw [hu, hv] at h
    have ht := congrArg (fun z => (Plactic.tableauOf z).1) h
    rw [Plactic.tableauOf_mk_colReading ⟨t₁, ht₁⟩,
      Plactic.tableauOf_mk_colReading ⟨t₂, ht₂⟩] at ht
    simp only [t₁, t₂] at ht
    cases ht
  · intro h
    let t₃ : List (List (Fin 3)) := [[0, 0], [1, 2]]
    let t₄ : List (List (Fin 3)) := [[0, 0], [1], [2]]
    have ht₃ : t₃.IsTableauRows := by
      refine ⟨by decide, ?_, ?_⟩
      · intro r hr
        simp only [t₃, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> decide
      · simp only [t₃, List.isChain_cons_cons, List.isChain_singleton, and_true]
        exact isRowAbove_of_concrete (by decide) (by decide)
    have ht₄ : t₄.IsTableauRows := by
      refine ⟨by decide, ?_, ?_⟩
      · intro r hr
        simp only [t₄, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;> decide
      · simp only [t₄, List.isChain_cons_cons, List.isChain_singleton, and_true]
        exact ⟨isRowAbove_of_concrete (by decide) (by decide),
          isRowAbove_of_concrete (by decide) (by decide)⟩
    have h3 : t₃.colReading = [1, 0, 2, 0] := by decide
    have h4 : t₄.colReading = [2, 1, 0, 0] := by decide
    have huv : u * v = Plactic.mk (FreeMonoid.ofList t₃.colReading) := by
      rw [h3, ← map_mul Plactic.mk]
      rfl
    have hknuth : Plactic.mk (FreeMonoid.ofList ([2, 0, 1, 0] : List (Fin 3))) =
        Plactic.mk (FreeMonoid.ofList ([2, 1, 0, 0] : List (Fin 3))) := by
      have hrel := Plactic.mk_eq_mk_of_rel
        (KnuthRel.xzy (x := (0 : Fin 3)) (y := 0) (z := 1) le_rfl (by decide))
      have h1 : Plactic.mk (FreeMonoid.ofList ([2, 0, 1, 0] : List (Fin 3))) =
          Plactic.mk (FreeMonoid.of (2 : Fin 3)) *
            Plactic.mk (FreeMonoid.of 0 * FreeMonoid.of 1 * FreeMonoid.of 0) := by
        rw [← map_mul Plactic.mk]
        rfl
      have h2 : Plactic.mk (FreeMonoid.ofList ([2, 1, 0, 0] : List (Fin 3))) =
          Plactic.mk (FreeMonoid.of (2 : Fin 3)) *
            Plactic.mk (FreeMonoid.of 1 * FreeMonoid.of 0 * FreeMonoid.of 0) := by
        rw [← map_mul Plactic.mk]
        rfl
      rw [h1, h2, hrel]
    have hvu : v * u = Plactic.mk (FreeMonoid.ofList t₄.colReading) := by
      have hv_mul : v * u = Plactic.mk (FreeMonoid.ofList ([2, 0, 1, 0] : List (Fin 3))) := by
        rw [← map_mul Plactic.mk]
        rfl
      rw [hv_mul, hknuth, h4]
    rw [huv, hvu] at h
    have ht := congrArg (fun z => (Plactic.tableauOf z).1) h
    rw [Plactic.tableauOf_mk_colReading ⟨t₃, ht₃⟩,
      Plactic.tableauOf_mk_colReading ⟨t₄, ht₄⟩] at ht
    simp only [t₃, t₄] at ht
    cases ht

end NonVacuityWitness

end Papers.arxiv_2410_11047
