module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mike Krebs, Maya Sankar,
"Abelian groups without 3-chromatic Cayley graphs",
arXiv:2410.11028, https://arxiv.org/abs/2410.11028.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Papers.arxiv_2410_11028.ChromaticObstructions
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Connected 3-Chromatic Abelian Cayley Graphs

This module formalizes Sections 5.1 and 5.2 of Mike Krebs and Maya Sankar,
*"Abelian groups without 3-chromatic Cayley graphs"* (`arXiv:2410.11028`):

* **Box products and Cayley graphs**: colorability and chromatic number of Cartesian box products
  `X □ Y`, together with the identification of Cayley graphs on `G₁ × G₂` with box products
  `addCayley S₁ □ addCayley S₂`.
* **2-power cyclic construction (`fig:Z16`)**: explicit `3`-chromatic connected Cayley graph
  `addCayley {1, -1, 2^(k-1)}` on `ZMod (2^k)` for every `k ≥ 3`.
* **Connected `3`-chromatic classification (`thm:connected-Cayley`)**: a finitely generated abelian
  group `G` admits a connected `3`-chromatic Cayley graph (in both additive and multiplicative
  forms, with or without looplessness) if and only if `exp(G) ∉ {1, 2, 4}`.
* **`2`-chromatic classification and exponent-`2` commutativity**: an abelian group `G` admits a
  `2`-chromatic Cayley graph if and only if `G` contains an element of infinite or finite even
  order; moreover, any group of exponent in `{1, 2}` is abelian.

## Main declarations

* `Papers.arxiv_2410_11028.chromaticNumber_boxProd`:
  `(X □ Y).chromaticNumber = max X.chromaticNumber Y.chromaticNumber`.
* `Papers.arxiv_2410_11028.chromaticNumber_addCayley_zmodTwoPowSet`:
  `3`-chromaticity of `Cay(ℤ/2^kℤ, {±1, 2^(k-1)})` for `k ≥ 3`.
* `Papers.arxiv_2410_11028.exists_connected_three_chromatic_addCayley_iff_exponent_not_mem`:
  connected `3`-chromatic classification for finitely generated additive abelian groups.
* `Papers.arxiv_2410_11028.exists_connected_three_chromatic_mulCayley_iff_exponent_not_mem`:
  multiplicative counterpart for finitely generated commutative groups.
* `Papers.arxiv_2410_11028.exists_two_chromatic_addCayley_iff`:
  characterization of abelian groups admitting a `2`-chromatic Cayley graph.
* `Papers.arxiv_2410_11028.exists_two_chromatic_mulCayley_iff`:
  multiplicative counterpart of `exists_two_chromatic_addCayley_iff`.
* `Papers.arxiv_2410_11028.mul_comm_of_exponent_mem_one_two`:
  commutativity of any group with exponent in `{1, 2}`.

## Source correspondence

* `thm:connected-Cayley` (`revision-to-main.tex:405`):
  `exists_loopless_connected_three_chromatic_addCayley_iff_exponent_not_mem`,
  `exists_connected_three_chromatic_addCayley_iff_exponent_not_mem`,
  `exists_loopless_connected_three_chromatic_mulCayley_iff_exponent_not_mem`,
  `exists_connected_three_chromatic_mulCayley_iff_exponent_not_mem`.
* `fig:Z16` (`revision-to-main.tex:415`):
  `zmodTwoPowSet`, `connected_addCayley_zmodTwoPowSet`,
  `chromaticNumber_addCayley_zmodTwoPowSet`.
* Section 5.2 remarks (`revision-to-main.tex:472`):
  `exists_two_chromatic_addCayley_iff`, `exists_two_chromatic_mulCayley_iff`,
  `mul_comm_of_exponent_mem_one_two`.

## Formalization notes

None.
-/

public section

noncomputable section

open Set SimpleGraph
open scoped DirectSum

universe u v

namespace Papers.arxiv_2410_11028

open scoped Pointwise

/-! ### Box products and Cayley graphs -/

private theorem enat_eq_of_forall_le_nat {a b : ℕ∞}
    (h : ∀ n : ℕ, a ≤ (n : ℕ) ↔ b ≤ (n : ℕ)) : a = b := by
  apply le_antisymm
  · by_cases hb : b = ⊤
    · rw [hb]
      exact le_top
    · have hbn : (b.toNat : ℕ∞) = b := ENat.natCast_toNat hb
      rw [← hbn]
      exact (h b.toNat).mpr (by rw [hbn])
  · by_cases ha : a = ⊤
    · rw [ha]
      exact le_top
    · have han : (a.toNat : ℕ∞) = a := ENat.natCast_toNat ha
      rw [← han]
      exact (h a.toNat).mp (by rw [han])

private def finModAddNat (k a b : ℕ) : ℕ :=
  if a + b < k then a + b else a + b - k

private def finModAdd {k : ℕ} (a b : Fin k) : Fin k :=
  ⟨finModAddNat k a.1 b.1, by
    have := a.2; have := b.2
    dsimp only [finModAddNat]
    split_ifs <;> omega⟩

private theorem finModAdd_cancel_right {k : ℕ} {a₁ a₂ : Fin k} (b : Fin k)
    (heq : finModAdd a₁ b = finModAdd a₂ b) : a₁ = a₂ := by
  have hval : finModAddNat k a₁.1 b.1 = finModAddNat k a₂.1 b.1 := congr_arg Fin.val heq
  dsimp only [finModAddNat] at hval
  have ha₁ := a₁.2; have ha₂ := a₂.2; have hb := b.2
  apply Fin.ext
  split_ifs at hval <;> omega

private theorem finModAdd_cancel_left {k : ℕ} (a : Fin k) {b₁ b₂ : Fin k}
    (heq : finModAdd a b₁ = finModAdd a b₂) : b₁ = b₂ := by
  have hval : finModAddNat k a.1 b₁.1 = finModAddNat k a.1 b₂.1 := congr_arg Fin.val heq
  dsimp only [finModAddNat] at hval
  have ha := a.2; have hb₁ := b₁.2; have hb₂ := b₂.2
  apply Fin.ext
  split_ifs at hval <;> omega

/-- For nonempty vertex types `V` and `W`, the box product `X □ Y` is `k`-colorable if and only if
both `X` and `Y` are `k`-colorable. -/
theorem colorable_boxProd_iff {V : Type u} {W : Type v} [Nonempty V] [Nonempty W]
    (X : SimpleGraph V) (Y : SimpleGraph W) (k : ℕ) :
    (X □ Y).Colorable k ↔ X.Colorable k ∧ Y.Colorable k := by
  constructor
  · rintro ⟨c⟩
    obtain ⟨v₀⟩ := ‹Nonempty V›
    obtain ⟨w₀⟩ := ‹Nonempty W›
    exact ⟨⟨c.comp (X.boxProdLeft Y w₀).toHom⟩, ⟨c.comp (X.boxProdRight Y v₀).toHom⟩⟩
  · rintro ⟨⟨cX⟩, ⟨cY⟩⟩
    refine ⟨Coloring.mk (fun p ↦ finModAdd (cX p.1) (cY p.2)) fun {p q} hadj heq ↦ ?_⟩
    rw [boxProd_adj] at hadj
    rcases hadj with ⟨hX, hpq₂⟩ | ⟨hY, hpq₁⟩
    · rw [hpq₂] at heq
      exact cX.valid hX (finModAdd_cancel_right (cY q.2) heq)
    · rw [hpq₁] at heq
      exact cY.valid hY (finModAdd_cancel_left (cX q.1) heq)

/-- For nonempty graphs `X` and `Y`, the chromatic number of `X □ Y` equals the maximum of the
chromatic numbers of `X` and `Y`. -/
theorem chromaticNumber_boxProd {V : Type u} {W : Type v} [Nonempty V] [Nonempty W]
    (X : SimpleGraph V) (Y : SimpleGraph W) :
    (X □ Y).chromaticNumber = max X.chromaticNumber Y.chromaticNumber := by
  refine enat_eq_of_forall_le_nat fun n ↦ ?_
  rw [chromaticNumber_le_iff_colorable, colorable_boxProd_iff, max_le_iff,
    chromaticNumber_le_iff_colorable, chromaticNumber_le_iff_colorable]

/-- An additive Cayley graph on `G₁ × G₂` with connection set `(S₁ × {0}) ∪ ({0} × S₂)` is equal to
the box product `addCayley S₁ □ addCayley S₂`. -/
theorem addCayley_prod_union_eq_boxProd {G₁ : Type u} {G₂ : Type v} [AddGroup G₁] [AddGroup G₂]
    (S₁ : Set G₁) (S₂ : Set G₂) :
    addCayley ((fun x ↦ (x, (0 : G₂))) '' S₁ ∪ (fun y ↦ ((0 : G₁), y)) '' S₂) =
      addCayley S₁ □ addCayley S₂ := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [addCayley_adj, boxProd_adj, ne_eq, Prod.mk.injEq, mem_union, mem_image]
  constructor
  · rintro ⟨hne, (⟨s, hs, hs_eq⟩ | ⟨t, ht, ht_eq⟩) | (⟨s, hs, hs_eq⟩ | ⟨t, ht, ht_eq⟩)⟩
    · injection hs_eq with ha hb
      have hb_eq : b₁ = b₂ := neg_add_eq_zero.mp hb.symm
      exact Or.inl ⟨⟨fun ha_eq ↦ hne ⟨ha_eq, hb_eq⟩, Or.inl (ha ▸ hs)⟩, hb_eq⟩
    · injection ht_eq with ha hb
      have ha_eq : a₁ = a₂ := neg_add_eq_zero.mp ha.symm
      exact Or.inr ⟨⟨fun hb_eq ↦ hne ⟨ha_eq, hb_eq⟩, Or.inl (hb ▸ ht)⟩, ha_eq⟩
    · injection hs_eq with ha hb
      have hb_eq : b₂ = b₁ := neg_add_eq_zero.mp hb.symm
      exact Or.inl ⟨⟨fun ha_eq ↦ hne ⟨ha_eq, hb_eq.symm⟩, Or.inr (ha ▸ hs)⟩, hb_eq.symm⟩
    · injection ht_eq with ha hb
      have ha_eq : a₂ = a₁ := neg_add_eq_zero.mp ha.symm
      exact Or.inr ⟨⟨fun hb_eq ↦ hne ⟨ha_eq.symm, hb_eq⟩, Or.inr (hb ▸ ht)⟩, ha_eq.symm⟩
  · rintro (⟨⟨ha_ne, haS | haS⟩, rfl⟩ | ⟨⟨hb_ne, hbS | hbS⟩, rfl⟩)
    · exact ⟨fun h ↦ ha_ne h.1, Or.inl (Or.inl ⟨-a₁ + a₂, haS, by simp⟩)⟩
    · exact ⟨fun h ↦ ha_ne h.1, Or.inr (Or.inl ⟨-a₂ + a₁, haS, by simp⟩)⟩
    · exact ⟨fun h ↦ hb_ne h.2, Or.inl (Or.inr ⟨-b₁ + b₂, hbS, by simp⟩)⟩
    · exact ⟨fun h ↦ hb_ne h.2, Or.inr (Or.inr ⟨-b₂ + b₁, hbS, by simp⟩)⟩

/-- An additive group isomorphism `e : G₁ ≃+ G₂` induces a graph isomorphism
`addCayley S ≃g addCayley (e '' S)`. -/
def addCayleyIsoOfAddEquiv {G₁ : Type u} {G₂ : Type v} [AddGroup G₁] [AddGroup G₂]
    (e : G₁ ≃+ G₂) (S : Set G₁) :
    addCayley S ≃g addCayley (e '' S) where
  toEquiv := e.toEquiv
  map_rel_iff' {u v} := by
    rw [addCayley_adj, addCayley_adj]
    simp [← map_neg, ← map_add]

private theorem connected_of_iso {V : Type u} {W : Type v} {X : SimpleGraph V} {Y : SimpleGraph W}
    (e : X ≃g Y) (hX : X.Connected) : Y.Connected := by
  have : Nonempty V := hX.nonempty
  have : Nonempty W := ⟨e (Classical.arbitrary V)⟩
  refine ⟨fun u v ↦ ?_⟩
  obtain ⟨p⟩ := hX (e.symm u) (e.symm v)
  exact ⟨(p.map e.toHom).copy (e.apply_symm_apply u) (e.apply_symm_apply v)⟩

private theorem chromaticNumber_eq_of_iso' {V : Type u} {W : Type v}
    {X : SimpleGraph V} {Y : SimpleGraph W} (e : X ≃g Y) :
    X.chromaticNumber = Y.chromaticNumber := by
  refine enat_eq_of_forall_le_nat fun n ↦ ?_
  rw [chromaticNumber_le_iff_colorable, chromaticNumber_le_iff_colorable]
  exact ⟨fun ⟨c⟩ ↦ ⟨c.comp e.symm.toHom⟩, fun ⟨c⟩ ↦ ⟨c.comp e.toHom⟩⟩

private theorem chromaticNumber_eq_three_of_colorable_not_two {V : Type u} {X : SimpleGraph V}
    (hc3 : X.Colorable 3) (hnc2 : ¬ X.Colorable 2) : X.chromaticNumber = 3 := by
  apply le_antisymm
  · exact chromaticNumber_le_iff_colorable.mpr hc3
  · by_contra hlt
    have hle2 : X.chromaticNumber ≤ (2 : ℕ) := Order.le_of_lt_add_one (not_le.mp hlt)
    exact hnc2 (chromaticNumber_le_iff_colorable.mp hle2)

private theorem chromaticNumber_eq_two_of_colorable_not_one {V : Type u} {X : SimpleGraph V}
    (hc2 : X.Colorable 2) (hnc1 : ¬ X.Colorable 1) : X.chromaticNumber = 2 := by
  apply le_antisymm
  · exact chromaticNumber_le_iff_colorable.mpr hc2
  · by_contra hlt
    have hle1 : X.chromaticNumber ≤ (1 : ℕ) := Order.le_of_lt_add_one (not_le.mp hlt)
    exact hnc1 (chromaticNumber_le_iff_colorable.mp hle1)

private theorem connected_addCayley_zmod_of_one_mem {m : ℕ} (hm : 2 ≤ m)
    {S : Set (ZMod m)} (h1 : (1 : ZMod m) ∈ S) :
    (addCayley S).Connected := by
  have hfact : Fact (1 < m) := ⟨by omega⟩
  have hne0 : (1 : ZMod m) ≠ 0 := one_ne_zero
  have hreach0 : ∀ k : ℕ, (addCayley S).Reachable 0 (k : ZMod m) := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.cast_zero]
      exact Reachable.refl 0
    | succ k ih =>
      refine ih.trans (Adj.reachable ?_)
      rw [addCayley_adj]
      refine ⟨fun heq ↦ ?_, Or.inl ?_⟩
      · have hsub : ((k + 1 : ℕ) : ZMod m) - (k : ZMod m) = 0 := sub_eq_zero.mpr heq.symm
        push_cast at hsub
        rw [add_sub_cancel_left] at hsub
        exact hne0 hsub
      · push_cast
        have hsub : -(k : ZMod m) + ((k : ZMod m) + 1) = 1 := by ring
        rw [hsub]
        exact h1
  have : Nonempty (ZMod m) := ⟨0⟩
  refine ⟨fun u v ↦ ?_⟩
  have hu : ((ZMod.val u : ℕ) : ZMod m) = u := ZMod.natCast_zmod_val u
  have hv : ((ZMod.val v : ℕ) : ZMod m) = v := ZMod.natCast_zmod_val v
  exact (hu ▸ hreach0 u.val).symm.trans (hv ▸ hreach0 v.val)

private theorem two_coloring_zmod_step {m : ℕ} (hm : 2 ≤ m) {S : Set (ZMod m)}
    (h1 : (1 : ZMod m) ∈ S) (c : (addCayley S).Coloring (Fin 2)) (j : ℕ) :
    (c (j : ZMod m)).1 = ((c 0).1 + j) % 2 := by
  have hfact : Fact (1 < m) := ⟨by omega⟩
  induction j with
  | zero =>
    have hlt := (c 0).2
    simp only [Nat.cast_zero, add_zero]
    omega
  | succ j ih =>
    have hadj : (addCayley S).Adj (j : ZMod m) ((j + 1 : ℕ) : ZMod m) := by
      rw [addCayley_adj]
      refine ⟨fun heq ↦ ?_, Or.inl ?_⟩
      · have hsub : ((j + 1 : ℕ) : ZMod m) - (j : ZMod m) = 0 := sub_eq_zero.mpr heq.symm
        push_cast at hsub
        rw [add_sub_cancel_left] at hsub
        exact one_ne_zero hsub
      · push_cast
        have hsub : -(j : ZMod m) + ((j : ZMod m) + 1) = 1 := by ring
        rw [hsub]
        exact h1
    have hne : (c ((j + 1 : ℕ) : ZMod m)).1 ≠ (c (j : ZMod m)).1 :=
      fun heq ↦ c.valid hadj (Fin.ext heq.symm)
    have hlt1 := (c ((j + 1 : ℕ) : ZMod m)).2
    have hlt0 := (c (j : ZMod m)).2
    omega

/-! ### Figure 2: Connected 3-Chromatic Cayley Graph on `ZMod (2 ^ k)` (`k ≥ 3`) -/

/-- Connection set `{1, -1, 2^(k-1)}` on `ZMod (2 ^ k)`. -/
def zmodTwoPowSet (k : ℕ) : Set (ZMod (2 ^ k)) :=
  {1, -1, ((2 ^ (k - 1) : ℕ) : ZMod (2 ^ k))}

theorem zmodTwoPowSet_symm {k : ℕ} (hk : 1 ≤ k) :
    zmodTwoPowSet k = -zmodTwoPowSet k := by
  have hpow : 2 ^ (k - 1) + 2 ^ (k - 1) = 2 ^ k := by
    have hk' : k = (k - 1) + 1 := by omega
    conv_rhs => rw [hk', pow_succ]
    ring
  have hneg_half : -(((2 ^ (k - 1) : ℕ) : ZMod (2 ^ k))) =
      ((2 ^ (k - 1) : ℕ) : ZMod (2 ^ k)) := by
    apply neg_eq_iff_add_eq_zero.mpr
    rw [← Nat.cast_add, hpow, ZMod.natCast_self]
  ext x
  simp only [zmodTwoPowSet, mem_neg, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (neg_neg 1)
    · exact Or.inr (Or.inr hneg_half)
  · rintro (hx | hx | hx)
    · exact Or.inr (Or.inl (neg_eq_iff_eq_neg.mp hx))
    · exact Or.inl (by linear_combination -hx)
    · exact Or.inr (Or.inr (by rw [← neg_neg x, hx, hneg_half]))

theorem zero_not_mem_zmodTwoPowSet {k : ℕ} (hk : 2 ≤ k) :
    (0 : ZMod (2 ^ k)) ∉ zmodTwoPowSet k := by
  have hgt1 : 1 < 2 ^ k := by
    have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by positivity) hk
    omega
  have hfact : Fact (1 < 2 ^ k) := ⟨hgt1⟩
  have hlt_half : 2 ^ (k - 1) < 2 ^ k :=
    Nat.pow_lt_pow_right (by omega) (by omega)
  have hpos_half : 0 < 2 ^ (k - 1) := by positivity
  simp only [zmodTwoPowSet, mem_insert_iff, mem_singleton_iff, not_or]
  refine ⟨zero_ne_one, ?_, ?_⟩
  · intro h
    have : (1 : ZMod (2 ^ k)) = 0 := neg_eq_zero.mp h.symm
    exact one_ne_zero this
  · intro h
    have hval := congr_arg ZMod.val h.symm
    rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt hlt_half] at hval
    omega

theorem connected_addCayley_zmodTwoPowSet {k : ℕ} (hk : 2 ≤ k) :
    (addCayley (zmodTwoPowSet k)).Connected := by
  have h2 : 2 ≤ 2 ^ k := by
    have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by positivity) hk
    omega
  exact connected_addCayley_zmod_of_one_mem h2 (by simp [zmodTwoPowSet])

private def figTwoColorVal (Q i : ℕ) : Fin 3 :=
  if i = 0 then 2
  else if i ≤ Q then (if i % 2 = 1 then 0 else 1)
  else if i ≤ 2 * Q then (if i % 2 = 1 then 2 else 0)
  else (if i % 2 = 1 then 1 else 2)

private theorem figTwoColorVal_step_one {R i : ℕ} (hi : i < 8 * R) :
    figTwoColorVal (2 * R) i ≠
      figTwoColorVal (2 * R) (if i + 1 = 8 * R then 0 else i + 1) := by
  intro heq
  have hval := congr_arg Fin.val heq
  dsimp only [figTwoColorVal] at hval
  split_ifs at hval <;> omega

private theorem figTwoColorVal_step_half {R i : ℕ} (hi : i < 8 * R) :
    figTwoColorVal (2 * R) i ≠
      figTwoColorVal (2 * R) (if i < 4 * R then i + 4 * R else i - 4 * R) := by
  intro heq
  have hval := congr_arg Fin.val heq
  dsimp only [figTwoColorVal] at hval
  split_ifs at hval <;> omega

/-- For every `k ≥ 3`, the Cayley graph `addCayley (zmodTwoPowSet k)` on `ZMod (2 ^ k)` has
chromatic number `3`. -/
theorem chromaticNumber_addCayley_zmodTwoPowSet {k : ℕ} (hk : 3 ≤ k) :
    (addCayley (zmodTwoPowSet k)).chromaticNumber = 3 := by
  let R := 2 ^ (k - 3)
  have hR : 1 ≤ R := Nat.one_le_pow _ _ (by positivity)
  have h4R : 4 * R = 2 ^ (k - 1) := by
    calc
      4 * R = 2 ^ (k - 3) * 2 ^ 2 := by dsimp only [R]; ring
      _ = 2 ^ ((k - 3) + 2) := (pow_add 2 (k - 3) 2).symm
      _ = 2 ^ (k - 1) := by congr 1; omega
  have h8R : 8 * R = 2 ^ k := by
    calc
      8 * R = 2 ^ (k - 3) * 2 ^ 3 := by dsimp only [R]; ring
      _ = 2 ^ ((k - 3) + 3) := (pow_add 2 (k - 3) 3).symm
      _ = 2 ^ k := by congr 1; omega
  have hgt1 : 1 < 2 ^ k := by omega
  have hfact : Fact (1 < 2 ^ k) := ⟨hgt1⟩
  have hne0 : NeZero (2 ^ k) := ⟨by omega⟩
  apply chromaticNumber_eq_three_of_colorable_not_two
  · refine ⟨Coloring.mk (fun x ↦ figTwoColorVal (2 * R) x.val) fun {x y} hadj heq ↦ ?_⟩
    rw [addCayley_adj] at hadj
    have hmem : -x + y ∈ zmodTwoPowSet k := by
      rcases hadj.2 with h1 | h2
      · exact h1
      · have hm : -(-x + y) ∈ zmodTwoPowSet k := by convert h2 using 1; abel
        have hmn : -x + y ∈ -zmodTwoPowSet k := by simpa only [mem_neg] using hm
        rwa [← zmodTwoPowSet_symm (by omega)] at hmn
    simp only [zmodTwoPowSet, mem_insert_iff, mem_singleton_iff] at hmem
    have hstep1 : ∀ a : ZMod (2 ^ k), (a + 1).val =
        if a.val + 1 = 8 * R then 0 else a.val + 1 := by
      intro a
      have ha : a.val < 2 ^ k := a.val_lt
      rw [ZMod.val_add, ZMod.val_one]
      split_ifs with h
      · have htop : a.val + 1 = 2 ^ k := by omega
        rw [htop, Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by omega)
    rcases hmem with hd | hd | hd
    · have hy : y = x + 1 := by linear_combination hd
      rw [hy, hstep1 x] at heq
      exact figTwoColorVal_step_one (by have := x.val_lt; omega) heq
    · have hx : x = y + 1 := by linear_combination -hd
      rw [hx, hstep1 y] at heq
      exact figTwoColorVal_step_one (by have := y.val_lt; omega) heq.symm
    · have hy : y = x + ((2 ^ (k - 1) : ℕ) : ZMod (2 ^ k)) := by linear_combination hd
      have hval_half : (((2 ^ (k - 1) : ℕ) : ZMod (2 ^ k))).val = 4 * R := by
        rw [ZMod.val_natCast, ← h4R, Nat.mod_eq_of_lt (by omega)]
      have hy_val : y.val = if x.val < 4 * R then x.val + 4 * R else x.val - 4 * R := by
        have hx_lt : x.val < 8 * R := by have := x.val_lt; omega
        rw [hy, ZMod.val_add, hval_half]
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt (by omega)
        · have hsub : x.val + 4 * R = (x.val - 4 * R) + 2 ^ k := by omega
          rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hy_val] at heq
      exact figTwoColorVal_step_half (by have := x.val_lt; omega) heq
  · rintro ⟨c⟩
    have hstep := two_coloring_zmod_step (by omega) (by simp [zmodTwoPowSet]) c (2 ^ (k - 1))
    have hmod : ((c 0).1 + 2 ^ (k - 1)) % 2 = (c 0).1 := by
      rw [← h4R]
      have hlt := (c 0).2
      omega
    rw [hmod] at hstep
    have heq : c ((2 ^ (k - 1) : ℕ) : ZMod (2 ^ k)) = c 0 := Fin.ext hstep
    have hadj : (addCayley (zmodTwoPowSet k)).Adj 0 ((2 ^ (k - 1) : ℕ) : ZMod (2 ^ k)) := by
      rw [addCayley_adj]
      refine ⟨fun h ↦ ?_, Or.inl ?_⟩
      · exact zero_not_mem_zmodTwoPowSet (by omega)
          (h ▸ (by simp [zmodTwoPowSet] : ((2 ^ (k - 1) : ℕ) : ZMod (2 ^ k)) ∈ zmodTwoPowSet k))
      · simp [zmodTwoPowSet]
    exact c.valid hadj heq.symm

/-! ### Coordinate Factors and Finite Product Assembly for Theorem 5.1 -/

private def intOneTwoSet : Set ℤ := {1, -1, 2, -2}

private theorem intOneTwoSet_props :
    intOneTwoSet = -intOneTwoSet ∧ (0 : ℤ) ∉ intOneTwoSet ∧
      (addCayley intOneTwoSet).Connected ∧ (addCayley intOneTwoSet).chromaticNumber = 3 := by
  have hsymm : intOneTwoSet = -intOneTwoSet := by
    ext z
    simp only [intOneTwoSet, mem_neg, mem_insert_iff, mem_singleton_iff, neg_eq_iff_eq_neg, neg_neg]
    tauto
  have h0 : (0 : ℤ) ∉ intOneTwoSet := by
    simp [intOneTwoSet]
  have hconn : (addCayley intOneTwoSet).Connected := by
    have hpos : ∀ k : ℕ, (addCayley intOneTwoSet).Reachable 0 (k : ℤ) := by
      intro k
      induction k with
      | zero =>
        simp only [Nat.cast_zero]
        exact Reachable.refl 0
      | succ k ih =>
        refine ih.trans (Adj.reachable ?_)
        rw [addCayley_adj]
        exact ⟨by omega, Or.inl (by simp [intOneTwoSet])⟩
    have hneg : ∀ k : ℕ, (addCayley intOneTwoSet).Reachable 0 (-(k : ℤ)) := by
      intro k
      induction k with
      | zero =>
        simp only [Nat.cast_zero, neg_zero]
        exact Reachable.refl 0
      | succ k ih =>
        refine ih.trans (Adj.reachable ?_)
        rw [addCayley_adj]
        refine ⟨by omega, Or.inl ?_⟩
        have hsub : -(-(k : ℤ)) + -((k + 1 : ℕ) : ℤ) = -1 := by push_cast; omega
        rw [hsub]
        simp [intOneTwoSet]
    have hreach0 : ∀ z : ℤ, (addCayley intOneTwoSet).Reachable 0 z := by
      intro z
      by_cases hz : 0 ≤ z
      · have heq : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz
        exact heq ▸ hpos z.toNat
      · have heq : -((-z).toNat : ℤ) = z := by
          rw [Int.toNat_of_nonneg (by omega), neg_neg]
        exact heq ▸ hneg (-z).toNat
    exact ⟨fun u v ↦ (hreach0 u).symm.trans (hreach0 v)⟩
  have hchi : (addCayley intOneTwoSet).chromaticNumber = 3 := by
    apply chromaticNumber_eq_three_of_colorable_not_two
    · refine ⟨Coloring.mk (fun z ↦ ⟨(z % 3).toNat, by omega⟩) fun {x y} hadj heq ↦ ?_⟩
      have hval := congr_arg Fin.val heq
      dsimp only at hval
      rw [addCayley_adj] at hadj
      simp only [intOneTwoSet, mem_insert_iff, mem_singleton_iff] at hadj
      rcases hadj.2 with (h | h | h | h) | (h | h | h | h) <;> omega
    · rintro ⟨c⟩
      have h01 : (addCayley intOneTwoSet).Adj 0 1 := by
        rw [addCayley_adj]; exact ⟨by omega, Or.inl (by simp [intOneTwoSet])⟩
      have h12 : (addCayley intOneTwoSet).Adj 1 2 := by
        rw [addCayley_adj]; exact ⟨by omega, Or.inl (by simp [intOneTwoSet])⟩
      have h02 : (addCayley intOneTwoSet).Adj 0 2 := by
        rw [addCayley_adj]; exact ⟨by omega, Or.inl (by simp [intOneTwoSet])⟩
      have hne01 : (c 0).1 ≠ (c 1).1 := fun h ↦ c.valid h01 (Fin.ext h)
      have hne12 : (c 1).1 ≠ (c 2).1 := fun h ↦ c.valid h12 (Fin.ext h)
      have hne02 : (c 0).1 ≠ (c 2).1 := fun h ↦ c.valid h02 (Fin.ext h)
      have := (c 0).2; have := (c 1).2; have := (c 2).2
      omega
  exact ⟨hsymm, h0, hconn, hchi⟩

private theorem chromaticNumber_odd_cycle_zmod {m : ℕ} (hm3 : 3 ≤ m) (hodd : Odd m) :
    let S : Set (ZMod m) := {1, -1}
    S = -S ∧ (0 : ZMod m) ∉ S ∧ (addCayley S).Connected ∧ (addCayley S).chromaticNumber = 3 := by
  intro S
  have hfact : Fact (1 < m) := ⟨by omega⟩
  have hne0 : NeZero m := ⟨by omega⟩
  have hsymm : S = -S := by
    ext x
    simp only [S, mem_neg, mem_insert_iff, mem_singleton_iff, neg_eq_iff_eq_neg, neg_neg]
    tauto
  have h0 : (0 : ZMod m) ∉ S := by
    simp only [S, mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨zero_ne_one, fun h ↦ one_ne_zero (neg_eq_zero.mp h.symm)⟩
  have hconn : (addCayley S).Connected :=
    connected_addCayley_zmod_of_one_mem (by omega) (by simp [S])
  have hchi : (addCayley S).chromaticNumber = 3 := by
    apply chromaticNumber_eq_three_of_colorable_not_two
    · refine ⟨Coloring.mk
        (fun x ↦ ⟨if x.val = m - 1 then 2 else x.val % 2, by split_ifs <;> omega⟩)
        fun {x y} hadj heq ↦ ?_⟩
      have hstep : ∀ a : ZMod m,
          (if a.val = m - 1 then (2 : ℕ) else a.val % 2) ≠
            (if (a + 1).val = m - 1 then 2 else (a + 1).val % 2) := by
        intro a
        have ha : a.val < m := a.val_lt
        have ha1 : (a + 1).val = if a.val + 1 = m then 0 else a.val + 1 := by
          rw [ZMod.val_add, ZMod.val_one]
          split_ifs with h
          · rw [h, Nat.mod_self]
          · exact Nat.mod_eq_of_lt (by omega)
        rw [ha1]
        obtain ⟨t, rfl⟩ := hodd
        split_ifs <;> omega
      have hval' : (if x.val = m - 1 then (2 : ℕ) else x.val % 2) =
          (if y.val = m - 1 then 2 else y.val % 2) := congr_arg Fin.val heq
      rw [addCayley_adj] at hadj
      simp only [S, mem_insert_iff, mem_singleton_iff] at hadj
      rcases hadj.2 with (h | h) | (h | h)
      · have hy : y = x + 1 := by linear_combination h
        rw [hy] at hval'
        exact hstep x hval'
      · have hx : x = y + 1 := by linear_combination -h
        rw [hx] at hval'
        exact hstep y hval'.symm
      · have hx : x = y + 1 := by linear_combination h
        rw [hx] at hval'
        exact hstep y hval'.symm
      · have hy : y = x + 1 := by linear_combination -h
        rw [hy] at hval'
        exact hstep x hval'
    · rintro ⟨c⟩
      have hstep := two_coloring_zmod_step (by omega) (by simp [S]) c m
      rw [ZMod.natCast_self] at hstep
      obtain ⟨t, rfl⟩ := hodd
      have hlt := (c 0).2
      omega
  exact ⟨hsymm, h0, hconn, hchi⟩

private theorem exists_primePow_zmod_cayley (p e : ℕ) (hp : Nat.Prime p) :
    ∃ S : Set (ZMod (p ^ e)), S = -S ∧ (0 : ZMod (p ^ e)) ∉ S ∧
      (addCayley S).Connected ∧ 1 ≤ (addCayley S).chromaticNumber ∧
      (addCayley S).chromaticNumber ≤ 3 ∧
      (p ^ e ∉ ({1, 2, 4} : Set ℕ) → (addCayley S).chromaticNumber = 3) := by
  by_cases he0 : e = 0
  · subst he0
    refine ⟨∅, Set.ext fun _ ↦ ⟨False.elim, fun h ↦ (mem_neg.mp h).elim⟩,
      Set.notMem_empty 0, ?_, ?_, ?_, fun hnot ↦ absurd (by simp [pow_zero]) hnot⟩
    · have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
      exact ⟨fun u v ↦ Subsingleton.elim u v ▸ Reachable.refl u⟩
    · by_contra hlt
      have hle0 : (addCayley (∅ : Set (ZMod (p ^ 0)))).chromaticNumber ≤ (0 : ℕ) :=
        Order.le_of_lt_add_one (not_le.mp hlt)
      obtain ⟨c⟩ := chromaticNumber_le_iff_colorable.mp hle0
      exact (c 0).elim0
    · exact chromaticNumber_le_iff_colorable.mpr
        ⟨Coloring.mk (fun _ ↦ 0) fun hadj _ ↦ by
          rcases (addCayley_adj _ _ _).mp hadj with ⟨_, h | h⟩ <;> exact h⟩
  · by_cases hp2 : p = 2
    · subst hp2
      by_cases he1 : e = 1
      · subst he1
        rw [pow_one]
        let S : Set (ZMod 2) := {1}
        have hsymm : S = -S := by
          ext x
          simp only [S, mem_neg, mem_singleton_iff]
          revert x; decide
        have h0 : (0 : ZMod 2) ∉ S := by decide
        have hconn : (addCayley S).Connected :=
          connected_addCayley_zmod_of_one_mem (by decide) (by simp [S])
        have hchi : (addCayley S).chromaticNumber = 2 := by
          apply chromaticNumber_eq_two_of_colorable_not_one
          · refine ⟨Coloring.mk (fun x ↦ ⟨x.val, x.val_lt⟩) fun {x y} hadj heq ↦ ?_⟩
            revert x y hadj heq; decide
          · rintro ⟨c⟩
            have hadj : (addCayley S).Adj 0 1 := by
              rw [addCayley_adj]; exact ⟨by decide, Or.inl (by simp [S])⟩
            exact c.valid hadj (Subsingleton.elim _ _)
        refine ⟨S, hsymm, h0, hconn, ?_, ?_, fun hnot ↦ absurd (by simp) hnot⟩
        · rw [hchi]; norm_num
        · rw [hchi]; norm_num
      · by_cases he2 : e = 2
        · subst he2
          change ∃ S : Set (ZMod 4), _
          let S : Set (ZMod 4) := {1, -1}
          have hsymm : S = -S := by
            ext x
            simp only [S, mem_neg, mem_insert_iff, mem_singleton_iff, neg_eq_iff_eq_neg, neg_neg]
            tauto
          have h0 : (0 : ZMod 4) ∉ S := by decide
          have hconn : (addCayley S).Connected :=
            connected_addCayley_zmod_of_one_mem (by decide) (by simp [S])
          have hchi : (addCayley S).chromaticNumber = 2 := by
            apply chromaticNumber_eq_two_of_colorable_not_one
            · refine ⟨Coloring.mk (fun x ↦ ⟨x.val % 2, by omega⟩) fun {x y} hadj heq ↦ ?_⟩
              revert x y hadj heq; decide
            · rintro ⟨c⟩
              have hadj : (addCayley S).Adj 0 1 := by
                rw [addCayley_adj]; exact ⟨by decide, Or.inl (by simp [S])⟩
              exact c.valid hadj (Subsingleton.elim _ _)
          refine ⟨S, hsymm, h0, hconn, ?_, ?_, fun hnot ↦ absurd (by simp) hnot⟩
          · rw [hchi]; norm_num
          · rw [hchi]; norm_num
        · have he3 : 3 ≤ e := by omega
          have hchi := chromaticNumber_addCayley_zmodTwoPowSet he3
          refine ⟨zmodTwoPowSet e, zmodTwoPowSet_symm (by omega),
            zero_not_mem_zmodTwoPowSet (by omega),
            connected_addCayley_zmodTwoPowSet (by omega), ?_, ?_, fun _ ↦ hchi⟩
          · rw [hchi]; norm_num
          · rw [hchi]
    · have hp3 : 3 ≤ p := by
        have := hp.two_le
        omega
      have hodd_p : Odd p := hp.odd_of_ne_two hp2
      have hodd_pe : Odd (p ^ e) := hodd_p.pow
      have hpe3 : 3 ≤ p ^ e := by
        calc
          3 ≤ p ^ 1 := by simpa using hp3
          _ ≤ p ^ e := Nat.pow_le_pow_right (by positivity) (by omega)
      obtain ⟨hsymm, h0, hconn, hchi⟩ := chromaticNumber_odd_cycle_zmod hpe3 hodd_pe
      refine ⟨{1, -1}, hsymm, h0, hconn, ?_, ?_, fun _ ↦ hchi⟩
      · rw [hchi]; norm_num
      · rw [hchi]

private def piFinSuccAddEquiv {m : ℕ} (B : Fin (m + 1) → Type*) [∀ i, AddCommGroup (B i)] :
    ((i : Fin (m + 1)) → B i) ≃+ B 0 × ((j : Fin m) → B j.succ) where
  toFun f := (f 0, fun j ↦ f j.succ)
  invFun q := Fin.cons q.1 q.2
  left_inv f := by
    funext i
    exact Fin.cases rfl (fun _ ↦ rfl) i
  right_inv q := by
    ext <;> rfl
  map_add' _ _ := rfl

private theorem prod_union_props {G₁ : Type u} {G₂ : Type v} [AddGroup G₁] [AddGroup G₂]
    {S₁ : Set G₁} {S₂ : Set G₂} (hsymm₁ : S₁ = -S₁) (h0₁ : (0 : G₁) ∉ S₁)
    (hsymm₂ : S₂ = -S₂) (h0₂ : (0 : G₂) ∉ S₂) :
    let U : Set (G₁ × G₂) := (fun x ↦ (x, (0 : G₂))) '' S₁ ∪ (fun y ↦ ((0 : G₁), y)) '' S₂
    U = -U ∧ (0 : G₁ × G₂) ∉ U := by
  intro U
  refine ⟨?_, ?_⟩
  · ext ⟨x, y⟩
    simp only [U, mem_neg, mem_union, mem_image, Prod.neg_mk, Prod.mk.injEq]
    constructor
    · rintro (⟨s, hs, rfl, rfl⟩ | ⟨t, ht, rfl, rfl⟩)
      · refine Or.inl ⟨-s, ?_, rfl, neg_zero.symm⟩
        rw [hsymm₁]; exact neg_mem_neg.mpr hs
      · refine Or.inr ⟨-t, ?_, neg_zero.symm, rfl⟩
        rw [hsymm₂]; exact neg_mem_neg.mpr ht
    · rintro (⟨s, hs, hsx, hy0⟩ | ⟨t, ht, hx0, hty⟩)
      · refine Or.inl ⟨-s, ?_, by rw [hsx, neg_neg], (neg_eq_zero.mp hy0.symm).symm⟩
        rw [hsymm₁]; exact neg_mem_neg.mpr hs
      · refine Or.inr ⟨-t, ?_, (neg_eq_zero.mp hx0.symm).symm, by rw [hty, neg_neg]⟩
        rw [hsymm₂]; exact neg_mem_neg.mpr ht
  · simp only [U, mem_union, mem_image, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, not_or]
    exact ⟨fun ⟨s, hs, hs0, _⟩ ↦ h0₁ (hs0 ▸ hs), fun ⟨t, ht, _, ht0⟩ ↦ h0₂ (ht0 ▸ ht)⟩

private theorem image_addEquiv_props {G₁ : Type u} {G₂ : Type v} [AddGroup G₁] [AddGroup G₂]
    (e : G₁ ≃+ G₂) {S : Set G₁} (hsymm : S = -S) (h0 : (0 : G₁) ∉ S) :
    e '' S = -(e '' S) ∧ (0 : G₂) ∉ e '' S := by
  refine ⟨?_, ?_⟩
  · ext y
    simp only [mem_neg, mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨-x, ?_, by simp⟩
      rw [hsymm]; exact neg_mem_neg.mpr hx
    · rintro ⟨x, hx, heq⟩
      refine ⟨-x, ?_, ?_⟩
      · rw [hsymm]; exact neg_mem_neg.mpr hx
      · rw [map_neg, heq, neg_neg]
  · rintro ⟨x, hx, hx0⟩
    exact h0 ((map_eq_zero_iff e e.injective).mp hx0 ▸ hx)

private theorem exists_pi_connected_addCayley :
    ∀ (m : ℕ) (B : Fin m → Type) [∀ i, AddCommGroup (B i)] (S : ∀ i, Set (B i)),
      (∀ i, S i = -S i ∧ (0 : B i) ∉ S i ∧ (addCayley (S i)).Connected ∧
        1 ≤ (addCayley (S i)).chromaticNumber ∧ (addCayley (S i)).chromaticNumber ≤ 3) →
      ∃ T : Set ((i : Fin m) → B i),
        T = -T ∧ (0 : (i : Fin m) → B i) ∉ T ∧ (addCayley T).Connected ∧
        1 ≤ (addCayley T).chromaticNumber ∧ (addCayley T).chromaticNumber ≤ 3 ∧
        (∀ i : Fin m, (addCayley (S i)).chromaticNumber = 3 →
          (addCayley T).chromaticNumber = 3)
  | 0, B, _, _, _ => by
    refine ⟨∅, by ext; simp, Set.notMem_empty 0, ?_, ?_, ?_, fun i ↦ i.elim0⟩
    · have hsub : Subsingleton ((i : Fin 0) → B i) :=
        ⟨fun f g ↦ funext fun i ↦ i.elim0⟩
      exact ⟨fun u v ↦ Subsingleton.elim u v ▸ Reachable.refl u⟩
    · by_contra hlt
      have hle0 : (addCayley (∅ : Set ((i : Fin 0) → B i))).chromaticNumber ≤ (0 : ℕ) :=
        Order.le_of_lt_add_one (not_le.mp hlt)
      obtain ⟨c⟩ := chromaticNumber_le_iff_colorable.mp hle0
      exact (c 0).elim0
    · exact chromaticNumber_le_iff_colorable.mpr
        ⟨Coloring.mk (fun _ ↦ 0) fun hadj _ ↦ by rw [addCayley_adj] at hadj; simp at hadj⟩
  | m + 1, B, _, S, hS => by
    obtain ⟨T', hT'_symm, hT'_0, hT'_conn, hT'_ge1, hT'_le3, hT'_eq3⟩ :=
      exists_pi_connected_addCayley m (fun j ↦ B j.succ) (fun j ↦ S j.succ) (fun j ↦ hS j.succ)
    obtain ⟨hS0_symm, hS0_0, hS0_conn, hS0_ge1, hS0_le3⟩ := hS 0
    let U : Set (B 0 × ((j : Fin m) → B j.succ)) :=
      (fun x ↦ (x, 0)) '' S 0 ∪ (fun y ↦ (0, y)) '' T'
    obtain ⟨hU_symm, hU_0⟩ := prod_union_props hS0_symm hS0_0 hT'_symm hT'_0
    have hU_eq : addCayley U = addCayley (S 0) □ addCayley T' :=
      addCayley_prod_union_eq_boxProd (S 0) T'
    have hU_conn : (addCayley U).Connected := by
      rw [hU_eq]
      exact hS0_conn.boxProd hT'_conn
    have hU_chi : (addCayley U).chromaticNumber =
        max (addCayley (S 0)).chromaticNumber (addCayley T').chromaticNumber := by
      rw [hU_eq]
      exact chromaticNumber_boxProd (addCayley (S 0)) (addCayley T')
    let e := (piFinSuccAddEquiv B).symm
    let T := e '' U
    obtain ⟨hT_symm, hT_0⟩ := image_addEquiv_props e hU_symm hU_0
    have hiso := addCayleyIsoOfAddEquiv e U
    have hT_conn : (addCayley T).Connected := connected_of_iso hiso hU_conn
    have hT_chi : (addCayley T).chromaticNumber = (addCayley U).chromaticNumber :=
      (chromaticNumber_eq_of_iso' hiso).symm
    refine ⟨T, hT_symm, hT_0, hT_conn, ?_, ?_, ?_⟩
    · rw [hT_chi, hU_chi]
      exact le_trans hS0_ge1 (le_max_left _ _)
    · rw [hT_chi, hU_chi]
      exact max_le hS0_le3 hT'_le3
    · intro i hi
      rw [hT_chi, hU_chi]
      refine Fin.cases ?_ ?_ i hi
      · intro h0
        rw [h0]
        exact max_eq_left hT'_le3
      · intro j hj
        rw [hT'_eq3 j hj]
        exact max_eq_right hS0_le3

/-- **Connected `3`-chromatic classification for finitely generated abelian groups** (additive
loopless form): for a finitely generated additive abelian group `G`, there exists a symmetric
loopless subset `S ⊆ G` such that `addCayley S` is connected and `3`-chromatic if and only if
`AddMonoid.exponent G ∉ {1, 2, 4}`. -/
theorem exists_loopless_connected_three_chromatic_addCayley_iff_exponent_not_mem
    {G : Type u} [AddCommGroup G] [AddGroup.FG G] :
    (∃ S : Set G, S = -S ∧ (0 : G) ∉ S ∧ (addCayley S).Connected ∧
      (addCayley S).chromaticNumber = 3) ↔
      AddMonoid.exponent G ∉ ({1, 2, 4} : Set ℕ) := by
  refine ⟨fun ⟨_, hsymm, _, _, hchi⟩ hexp ↦
    chromaticNumber_addCayley_ne_three_of_exponent_mem hexp hsymm hchi, fun hexp ↦ ?_⟩
  classical
  obtain ⟨n, ι, fι, p, hp, e, ⟨eG⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod G
  let r := Fintype.card ι
  let eqFin : ι ≃ Fin r := Fintype.equivFin ι
  let p' : Fin r → ℕ := fun j ↦ p (eqFin.symm j)
  let e' : Fin r → ℕ := fun j ↦ e (eqFin.symm j)
  have hp' : ∀ j, Nat.Prime (p' j) := fun j ↦ hp (eqFin.symm j)
  let eFree : (Fin n →₀ ℤ) ≃+ (Fin n → ℤ) :=
    { toEquiv := Finsupp.equivFunOnFinite
      map_add' := fun _ _ ↦ by ext; simp }
  let eTors1 : (⨁ i : ι, ZMod (p i ^ e i)) ≃+ ((i : ι) → ZMod (p i ^ e i)) :=
    DirectSum.addEquivProd _
  let eTors2 : ((i : ι) → ZMod (p i ^ e i)) ≃+ ((j : Fin r) → ZMod (p' j ^ e' j)) :=
    { toEquiv := Equiv.piCongrLeft' (fun i ↦ ZMod (p i ^ e i)) eqFin
      map_add' := fun _ _ ↦ rfl }
  let eTotal : G ≃+ (Fin n → ℤ) × ((j : Fin r) → ZMod (p' j ^ e' j)) :=
    eG.trans (eFree.prodCongr (eTors1.trans eTors2))
  have hnot_all_dvd4 : 0 < n ∨ ∃ j : Fin r, p' j ^ e' j ∉ ({1, 2, 4} : Set ℕ) := by
    by_contra hall
    push Not at hall
    obtain ⟨hn0, hj_mem⟩ := hall
    have hn_eq0 : n = 0 := by omega
    have hdvdG : AddMonoid.exponent G ∣ 4 := by
      rw [AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero]
      intro g
      apply eTotal.injective
      rw [map_nsmul, map_zero]
      ext i
      · subst hn_eq0
        exact i.elim0
      · have hdvd_j : p' i ^ e' i ∣ 4 := exponent_mem_one_two_four_iff_dvd_four.mp (hj_mem i)
        obtain ⟨k, hk⟩ := hdvd_j
        change (4 : ℕ) • (eTotal g).2 i = 0
        rw [nsmul_eq_mul, hk, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_mul]
    exact hexp (exponent_mem_one_two_four_iff_dvd_four.mpr hdvdG)
  obtain ⟨int_symm, int_0, int_conn, int_chi⟩ := intOneTwoSet_props
  obtain ⟨TF, hTF_symm, hTF_0, hTF_conn, hTF_ge1, hTF_le3, hTF_eq3⟩ :=
    exists_pi_connected_addCayley n (fun _ ↦ ℤ) (fun _ ↦ intOneTwoSet) fun _ ↦
      ⟨int_symm, int_0, int_conn, by rw [int_chi]; norm_num, by rw [int_chi]⟩
  let STors : ∀ j : Fin r, Set (ZMod (p' j ^ e' j)) :=
    fun j ↦ (exists_primePow_zmod_cayley (p' j) (e' j) (hp' j)).choose
  have hSTors := fun j : Fin r ↦
    (exists_primePow_zmod_cayley (p' j) (e' j) (hp' j)).choose_spec
  obtain ⟨TT, hTT_symm, hTT_0, hTT_conn, hTT_ge1, hTT_le3, hTT_eq3⟩ :=
    exists_pi_connected_addCayley r (fun j ↦ ZMod (p' j ^ e' j)) STors fun j ↦
      ⟨(hSTors j).1, (hSTors j).2.1, (hSTors j).2.2.1,
        (hSTors j).2.2.2.1, (hSTors j).2.2.2.2.1⟩
  let U : Set ((Fin n → ℤ) × ((j : Fin r) → ZMod (p' j ^ e' j))) :=
    (fun x ↦ (x, 0)) '' TF ∪ (fun y ↦ (0, y)) '' TT
  obtain ⟨hU_symm, hU_0⟩ := prod_union_props hTF_symm hTF_0 hTT_symm hTT_0
  have hU_eq : addCayley U = addCayley TF □ addCayley TT :=
    addCayley_prod_union_eq_boxProd TF TT
  have hU_conn : (addCayley U).Connected := by
    rw [hU_eq]
    exact hTF_conn.boxProd hTT_conn
  have hU_chi : (addCayley U).chromaticNumber = 3 := by
    rw [hU_eq, chromaticNumber_boxProd]
    rcases hnot_all_dvd4 with hn_pos | ⟨j₀, hj₀⟩
    · rw [hTF_eq3 ⟨0, hn_pos⟩ int_chi]
      exact max_eq_left hTT_le3
    · rw [hTT_eq3 j₀ ((hSTors j₀).2.2.2.2.2 hj₀)]
      exact max_eq_right hTF_le3
  let S : Set G := eTotal.symm '' U
  obtain ⟨hS_symm, hS_0⟩ := image_addEquiv_props eTotal.symm hU_symm hU_0
  have hiso := addCayleyIsoOfAddEquiv eTotal.symm U
  exact ⟨S, hS_symm, hS_0, connected_of_iso hiso hU_conn,
    (chromaticNumber_eq_of_iso' hiso).symm.trans hU_chi⟩

/-- **Connected `3`-chromatic classification for finitely generated abelian groups** (additive
form): for a finitely generated additive abelian group `G`, there exists a symmetric subset `S ⊆ G`
such that `addCayley S` is connected and `3`-chromatic if and only if
`AddMonoid.exponent G ∉ {1, 2, 4}`. -/
theorem exists_connected_three_chromatic_addCayley_iff_exponent_not_mem
    {G : Type u} [AddCommGroup G] [AddGroup.FG G] :
    (∃ S : Set G, S = -S ∧ (addCayley S).Connected ∧ (addCayley S).chromaticNumber = 3) ↔
      AddMonoid.exponent G ∉ ({1, 2, 4} : Set ℕ) := by
  refine ⟨fun ⟨_, hsymm, _, hchi⟩ hexp ↦
    chromaticNumber_addCayley_ne_three_of_exponent_mem hexp hsymm hchi, fun hexp ↦ ?_⟩
  obtain ⟨S, hsymm, _, hconn, hchi⟩ :=
    exists_loopless_connected_three_chromatic_addCayley_iff_exponent_not_mem.mpr hexp
  exact ⟨S, hsymm, hconn, hchi⟩

/-- Multiplicative loopless counterpart of
`exists_loopless_connected_three_chromatic_addCayley_iff_exponent_not_mem` for finitely generated
commutative groups. -/
theorem exists_loopless_connected_three_chromatic_mulCayley_iff_exponent_not_mem
    {G : Type u} [CommGroup G] [Group.FG G] :
    (∃ S : Set G, S⁻¹ = S ∧ (1 : G) ∉ S ∧ (mulCayley S).Connected ∧
      (mulCayley S).chromaticNumber = 3) ↔
      Monoid.exponent G ∉ ({1, 2, 4} : Set ℕ) := by
  refine ⟨fun ⟨S, hsymm, h1, _, hchi⟩ ↦
    exists_loopless_three_chromatic_mulCayley_iff_exponent_not_mem.mp ⟨S, hsymm, h1, hchi⟩,
    fun hexp ↦ ?_⟩
  have hexp_add : AddMonoid.exponent (Additive G) ∉ ({1, 2, 4} : Set ℕ) := by
    rwa [AddMonoid.exponent_additive]
  obtain ⟨Sa, hsymm_a, h0_a, hconn_a, hchi_a⟩ :=
    exists_loopless_connected_three_chromatic_addCayley_iff_exponent_not_mem
      (G := Additive G).mpr hexp_add
  let S : Set G := Additive.toMul '' Sa
  have hsymm : S⁻¹ = S := by
    ext g
    simp only [S, mem_inv, mem_image]
    constructor
    · rintro ⟨x, hx, heq⟩
      refine ⟨-x, ?_, ?_⟩
      · rw [hsymm_a]; exact neg_mem_neg.mpr hx
      · rw [toMul_neg, heq, inv_inv]
    · rintro ⟨x, hx, rfl⟩
      refine ⟨-x, ?_, by simp⟩
      rw [hsymm_a]; exact neg_mem_neg.mpr hx
  have h1 : (1 : G) ∉ S := by
    rintro ⟨x, hx, hx1⟩
    have hx0 : x = 0 := Additive.toMul.injective (hx1.trans toMul_zero.symm)
    exact h0_a (hx0 ▸ hx)
  have hiso := addCayleyAdditiveIsoMulCayley Sa
  exact ⟨S, hsymm, h1, connected_of_iso hiso hconn_a,
    (chromaticNumber_eq_of_iso' hiso).symm.trans hchi_a⟩

/-- Multiplicative counterpart of
`exists_connected_three_chromatic_addCayley_iff_exponent_not_mem` for finitely generated
commutative groups. -/
theorem exists_connected_three_chromatic_mulCayley_iff_exponent_not_mem
    {G : Type u} [CommGroup G] [Group.FG G] :
    (∃ S : Set G, S⁻¹ = S ∧ (mulCayley S).Connected ∧ (mulCayley S).chromaticNumber = 3) ↔
      Monoid.exponent G ∉ ({1, 2, 4} : Set ℕ) := by
  refine ⟨fun ⟨S, hsymm, _, hchi⟩ ↦
    exists_three_chromatic_mulCayley_iff_exponent_not_mem.mp ⟨S, hsymm, hchi⟩,
    fun hexp ↦ ?_⟩
  obtain ⟨S, hsymm, _, hconn, hchi⟩ :=
    exists_loopless_connected_three_chromatic_mulCayley_iff_exponent_not_mem.mpr hexp
  exact ⟨S, hsymm, hconn, hchi⟩

/-! ### Section 5.2: `2`-Chromatic Classification and Groups of Exponent `1` or `2` -/

/-- **Classification of abelian groups admitting a `2`-chromatic Cayley graph**: for an additive
abelian group `G`, there exists a symmetric subset `S ⊆ G` with `(addCayley S).chromaticNumber = 2`
if and only if `G` contains an element of infinite order or of finite even order. -/
theorem exists_two_chromatic_addCayley_iff {G : Type u} [AddCommGroup G] :
    (∃ S : Set G, S = -S ∧ (addCayley S).chromaticNumber = 2) ↔
      ∃ y : G, ¬ IsOfFinAddOrder y ∨ (IsOfFinAddOrder y ∧ Even (addOrderOf y)) := by
  constructor
  · rintro ⟨S, hsymm, hchi⟩
    by_contra hall
    push Not at hall
    have hnot1 : ¬ (addCayley S).Colorable 1 := by
      intro hc1
      have hle1 : (addCayley S).chromaticNumber ≤ (1 : ℕ) :=
        chromaticNumber_le_iff_colorable.mpr hc1
      rw [hchi] at hle1
      norm_num at hle1
    have hex_edge : ∃ u v : G, (addCayley S).Adj u v := by
      by_contra hno
      push Not at hno
      exact hnot1 ⟨Coloring.mk (fun _ ↦ 0) fun hadj _ ↦ (hno _ _ hadj).elim⟩
    obtain ⟨u, v, hadj⟩ := hex_edge
    rw [addCayley_adj] at hadj
    let y : G := -u + v
    have hy_ne0 : y ≠ 0 := fun h0 ↦ hadj.1 (neg_add_eq_zero.mp h0)
    have hy_mem : y ∈ S := by
      rcases hadj.2 with h1 | h2
      · exact h1
      · have hm : -y ∈ S := by
          have heq_y : -y = -v + u := by dsimp only [y]; abel
          rwa [heq_y]
        have hmn : y ∈ -S := by simpa only [mem_neg] using hm
        rwa [← hsymm] at hmn
    have hy_fin : IsOfFinAddOrder y := (hall y).1
    have hy_odd : Odd (addOrderOf y) := (hall y).2 hy_fin
    have hc2 : (addCayley S).Colorable 2 :=
      chromaticNumber_le_iff_colorable.mp (by rw [hchi]; rfl)
    obtain ⟨c⟩ := hc2
    have hstep : ∀ j : ℕ, (c (j • y)).1 = ((c 0).1 + j) % 2 := by
      intro j
      induction j with
      | zero =>
        simp only [zero_nsmul, add_zero]
        have := (c 0).2
        omega
      | succ j ih =>
        have hadj_j : (addCayley S).Adj (j • y) ((j + 1) • y) := by
          rw [addCayley_adj]
          refine ⟨fun heq ↦ ?_, Or.inl ?_⟩
          · rw [add_nsmul, one_nsmul] at heq
            exact hy_ne0 (add_left_cancel (heq.symm.trans (add_zero (j • y)).symm))
          · rw [add_nsmul, one_nsmul]
            have hsub : -(j • y) + (j • y + y) = y := by abel
            rw [hsub]
            exact hy_mem
        have hne : (c ((j + 1) • y)).1 ≠ (c (j • y)).1 :=
          fun h ↦ c.valid hadj_j (Fin.ext h.symm)
        have := (c ((j + 1) • y)).2
        have := (c (j • y)).2
        omega
    have hm := hstep (addOrderOf y)
    rw [addOrderOf_nsmul_eq_zero] at hm
    obtain ⟨t, ht⟩ := hy_odd
    have := (c 0).2
    omega
  · rintro ⟨y, hy⟩
    let S : Set G := {y, -y}
    have hsymm : S = -S := by
      ext g
      simp only [S, mem_neg, mem_insert_iff, mem_singleton_iff, neg_eq_iff_eq_neg, neg_neg]
      tauto
    have hy_ne0 : y ≠ 0 := by
      rintro rfl
      rcases hy with hinf | ⟨_, hev⟩
      · exact hinf IsOfFinAddOrder.zero
      · rw [addOrderOf_zero] at hev
        obtain ⟨t, ht⟩ := hev
        omega
    refine ⟨S, hsymm, chromaticNumber_eq_two_of_colorable_not_one ?_ ?_⟩
    · change (addCayley S).IsBipartite
      rw [isBipartite_iff_forall_walk_even_length]
      intro v₀ p
      have hwalk : ∀ {a b : G} (q : (addCayley S).Walk a b),
          ∃ z : ℤ, b - a = z • y ∧ (q.length : ℤ) % 2 = z % 2 := by
        intro a b q
        induction q with
        | nil => exact ⟨0, by simp, rfl⟩
        | @cons a w b hadj q' ih =>
          obtain ⟨z', hz', hpar'⟩ := ih
          rw [addCayley_adj] at hadj
          have hmem : w - a ∈ S := by
            rcases hadj.2 with h1 | h2
            · rwa [sub_eq_add_neg, add_comm]
            · have hm : -(w - a) ∈ S := by convert h2 using 1; abel
              have hmn : w - a ∈ -S := by simpa only [mem_neg] using hm
              rwa [← hsymm] at hmn
          simp only [S, mem_insert_iff, mem_singleton_iff] at hmem
          rcases hmem with hw | hw
          · refine ⟨1 + z', ?_, ?_⟩
            · calc
                b - a = (w - a) + (b - w) := by abel
                _ = (1 + z') • y := by rw [hw, hz', add_zsmul, one_zsmul]
            · rw [Walk.length_cons, Nat.cast_add, Nat.cast_one]; omega
          · refine ⟨-1 + z', ?_, ?_⟩
            · calc
                b - a = (w - a) + (b - w) := by abel
                _ = (-1 + z') • y := by rw [hw, hz', add_zsmul, neg_one_zsmul]
            · rw [Walk.length_cons, Nat.cast_add, Nat.cast_one]; omega
      obtain ⟨z, hz0, hpar⟩ := hwalk p
      rw [sub_self] at hz0
      have hz_nat : z.natAbs • y = 0 := by
        by_cases hzn : 0 ≤ z
        · have heq : (z.natAbs : ℤ) = z := Int.natAbs_of_nonneg hzn
          rw [← natCast_zsmul, heq, ← hz0]
        · have heq : (z.natAbs : ℤ) = -z := Int.ofNat_natAbs_of_nonpos (by omega)
          rw [← natCast_zsmul, heq, neg_zsmul, ← hz0, neg_zero]
      have hz_even_mod : z % 2 = 0 := by
        rcases hy with hinf | ⟨_, hev⟩
        · by_cases hza : z.natAbs = 0
          · have : z = 0 := Int.natAbs_eq_zero.mp hza
            omega
          · exact absurd
              (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨z.natAbs, Nat.pos_of_ne_zero hza, hz_nat⟩)
              hinf
        · have hdvd : addOrderOf y ∣ z.natAbs := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hz_nat
          obtain ⟨k, hk⟩ := hdvd
          obtain ⟨t, ht⟩ := hev
          have hna_ev : z.natAbs = 2 * (t * k) := by rw [hk, ht]; ring
          omega
      rw [hz_even_mod] at hpar
      exact Nat.even_iff.mpr (by omega)
    · rintro ⟨c⟩
      have hadj : (addCayley S).Adj 0 y := by
        rw [addCayley_adj]
        exact ⟨hy_ne0.symm, Or.inl (by simp [S])⟩
      exact c.valid hadj (Subsingleton.elim _ _)

/-- Multiplicative counterpart of `exists_two_chromatic_addCayley_iff` for commutative groups. -/
theorem exists_two_chromatic_mulCayley_iff {G : Type u} [CommGroup G] :
    (∃ S : Set G, S⁻¹ = S ∧ (mulCayley S).chromaticNumber = 2) ↔
      ∃ y : G, ¬ IsOfFinOrder y ∨ (IsOfFinOrder y ∧ Even (orderOf y)) := by
  constructor
  · rintro ⟨S, hsymm, hchi⟩
    let Sa : Set (Additive G) := Additive.ofMul '' S
    have hsymm_a : Sa = -Sa := by
      ext x
      simp only [Sa, mem_neg, mem_image]
      constructor
      · rintro ⟨g, hg, rfl⟩
        refine ⟨g⁻¹, ?_, by simp⟩
        rw [← hsymm]; exact inv_mem_inv.mpr hg
      · rintro ⟨g, hg, heq⟩
        refine ⟨g⁻¹, ?_, ?_⟩
        · rw [← hsymm]; exact inv_mem_inv.mpr hg
        · rw [ofMul_inv, heq, neg_neg]
    have himg : Additive.toMul '' Sa = S := by ext g; simp [Sa]
    have hchi_a : (addCayley Sa).chromaticNumber = 2 := by
      rw [chromaticNumber_eq_of_iso' (addCayleyAdditiveIsoMulCayley Sa), himg, hchi]
    obtain ⟨y, hy⟩ := exists_two_chromatic_addCayley_iff.mp ⟨Sa, hsymm_a, hchi_a⟩
    refine ⟨Additive.toMul y, ?_⟩
    rw [← ofMul_toMul y, isOfFinAddOrder_ofMul_iff, addOrderOf_ofMul_eq_orderOf] at hy
    exact hy
  · rintro ⟨y, hy⟩
    have hy_add : ¬ IsOfFinAddOrder (Additive.ofMul y) ∨
        (IsOfFinAddOrder (Additive.ofMul y) ∧ Even (addOrderOf (Additive.ofMul y))) := by
      rwa [isOfFinAddOrder_ofMul_iff, addOrderOf_ofMul_eq_orderOf]
    obtain ⟨Sa, hsymm_a, hchi_a⟩ :=
      exists_two_chromatic_addCayley_iff.mpr ⟨Additive.ofMul y, hy_add⟩
    let S : Set G := Additive.toMul '' Sa
    have hsymm : S⁻¹ = S := by
      ext g
      simp only [S, mem_inv, mem_image]
      constructor
      · rintro ⟨x, hx, heq⟩
        refine ⟨-x, ?_, ?_⟩
        · rw [hsymm_a]; exact neg_mem_neg.mpr hx
        · rw [toMul_neg, heq, inv_inv]
      · rintro ⟨x, hx, rfl⟩
        refine ⟨-x, ?_, by simp⟩
        rw [hsymm_a]; exact neg_mem_neg.mpr hx
    exact ⟨S, hsymm,
      (chromaticNumber_eq_of_iso' (addCayleyAdditiveIsoMulCayley Sa)).symm.trans hchi_a⟩

/-- Every group whose exponent belongs to `{1, 2}` is abelian. -/
theorem mul_comm_of_exponent_mem_one_two {G : Type u} [Group G]
    (hexp : Monoid.exponent G ∈ ({1, 2} : Set ℕ)) (a b : G) :
    a * b = b * a := by
  have hdvd : Monoid.exponent G ∣ 2 := by
    simp only [mem_insert_iff, mem_singleton_iff] at hexp
    rcases hexp with h1 | h2
    · rw [h1]; exact one_dvd 2
    · rw [h2]
  have hsq : ∀ g : G, g ^ 2 = 1 := Monoid.exponent_dvd_iff_forall_pow_eq_one.mp hdvd
  have hinv : ∀ g : G, g⁻¹ = g := fun g ↦
    inv_eq_of_mul_eq_one_right (by simpa [sq] using hsq g)
  calc
    a * b = (a * b)⁻¹ := (hinv (a * b)).symm
    _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
    _ = b * a := by rw [hinv b, hinv a]

end Papers.arxiv_2410_11028
