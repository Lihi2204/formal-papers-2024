module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Karam, "Three Applications of
   Coverings to Difference Patterns", arXiv:2408.06812, https://arxiv.org/abs/2408.06812, DOI:
   https://doi.org/10.1137/24m1720111. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.PolynomialDifference
public import PaperLib.Combinatorics.Ramsey.PowerDifference
public import Papers.arxiv_2408_06812.Defs

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2408_06812.Covering

/-!
# Equivalences of the Polynomial Difference Conjecture and Clique Difference Deduction

Formalizes Theorem 1.11 (all five equivalences of the polynomial difference conjecture), the
repaired deduction of the clique difference conjecture from the square difference conjecture, and
the non-universality remark on pure power families from Thomas Karam's
*Three Applications of Coverings to Difference Patterns* (`arXiv:2408.06812`), using standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2408_06812.polynomialDifferenceConjectureAt_mono`
* `Papers.arxiv_2408_06812.polynomialDifferenceConjecture_iff_equalDegree`
* `Papers.arxiv_2408_06812.equalDegreePolyDiffStmt_iff_powerDifference`
* `Papers.arxiv_2408_06812.powerDifferenceConjecture_iff_relative`
* `Papers.arxiv_2408_06812.powerDifferenceConjectureAt_implies_symmetric`
* `Papers.arxiv_2408_06812.powerDifferenceConjecture_iff_symmetric`
* `Papers.arxiv_2408_06812.polynomialDifferenceConjecture_iff_multiHypergraph`
* `Papers.arxiv_2408_06812.statements_equivalent_to_polynomial_difference_conjecture`
* `Papers.arxiv_2408_06812.squareDifferenceConjecture_implies_cliqueDifferenceConjecture`
* `Papers.arxiv_2408_06812.no_powerDifferencePair_in_pure_powers`
-/

public section

namespace Papers.arxiv_2408_06812

open Combinatorics

/-! ### Reusable cylinder lift and elementary helper lemmas -/

section Helpers

private def pullbackFinset {α β : Type*} [Fintype α] [DecidableEq β] (e : α ↪ β)
    (A : Finset β) : Finset α :=
  Finset.univ.filter fun a ↦ e a ∈ A

private lemma mem_pullbackFinset {α β : Type*} [Fintype α] [DecidableEq β] (e : α ↪ β)
    (A : Finset β) (a : α) : a ∈ pullbackFinset e A ↔ e a ∈ A := by
  simp [pullbackFinset]

private lemma pullbackFinset_mono {α β : Type*} [Fintype α] [DecidableEq β] (e : α ↪ β)
    {A B : Finset β} (h : A ⊆ B) : pullbackFinset e A ⊆ pullbackFinset e B :=
  fun _ ha ↦ (mem_pullbackFinset e B _).mpr (h ((mem_pullbackFinset e A _).mp ha))

private lemma pullbackFinset_sdiff {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (e : α ↪ β) (A B : Finset β) :
    pullbackFinset e (B \ A) = pullbackFinset e B \ pullbackFinset e A := by
  ext a; simp [mem_pullbackFinset]

private lemma density_pullback_cylinder {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ↪ β) (𝒜' : Finset (Finset α)) (δ : ℝ)
    (hcard : δ * (Fintype.card (Finset α) : ℝ) ≤ (𝒜'.card : ℝ)) :
    δ * (Fintype.card (Finset β) : ℝ) ≤
      ((Finset.univ.filter fun A : Finset β ↦ pullbackFinset e A ∈ 𝒜').card : ℝ) := by
  let Rest := {b : β // b ∉ Finset.univ.map e}
  let Ψ : Finset β ≃ Finset α × Finset Rest :=
    { toFun := fun A ↦ (pullbackFinset e A, Finset.univ.filter fun b : Rest ↦ b.1 ∈ A)
      invFun := fun p ↦ p.1.map e ∪ p.2.map (Function.Embedding.subtype _)
      left_inv := fun A ↦ by
        ext b
        simp only [Finset.mem_union, Finset.mem_map, mem_pullbackFinset,
          Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.coe_subtype]
        refine ⟨fun h ↦ h.elim (fun ⟨_, ha, hEq⟩ ↦ hEq ▸ ha) (fun ⟨_, hb, hEq⟩ ↦ hEq ▸ hb),
          fun hb ↦ ?_⟩
        by_cases hm : b ∈ Finset.univ.map e
        · rcases Finset.mem_map.mp hm with ⟨a, _, rfl⟩; exact Or.inl ⟨a, hb, rfl⟩
        · exact Or.inr ⟨⟨b, hm⟩, hb, rfl⟩
      right_inv := fun ⟨A₁, A₂⟩ ↦ by
        ext a
        · simp only [mem_pullbackFinset, Finset.mem_union, Finset.mem_map,
            Function.Embedding.coe_subtype]
          refine ⟨fun h ↦ h.elim (fun ⟨a', ha', hEq⟩ ↦ e.injective hEq ▸ ha') ?_,
            fun ha ↦ Or.inl ⟨a, ha, rfl⟩⟩
          rintro ⟨⟨b, hb⟩, _, hEq⟩
          dsimp only at hEq
          exact absurd (hEq ▸ Finset.mem_map_of_mem e (Finset.mem_univ a)) hb
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_map, Function.Embedding.coe_subtype]
          refine ⟨fun h ↦ h.elim ?_ (fun ⟨b', hb', hEq⟩ ↦ Subtype.ext hEq ▸ hb'),
            fun ha ↦ Or.inr ⟨a, ha, rfl⟩⟩
          rintro ⟨a', _, hEq⟩
          exact absurd (hEq ▸ Finset.mem_map_of_mem e (Finset.mem_univ a')) a.2 }
  have hcardB : Fintype.card (Finset β) = Fintype.card (Finset α) * Fintype.card (Finset Rest) := by
    rw [Fintype.card_congr Ψ, Fintype.card_prod]
  have hcyl : (Finset.univ.filter fun A : Finset β ↦ pullbackFinset e A ∈ 𝒜') =
      (𝒜' ×ˢ (Finset.univ : Finset (Finset Rest))).map Ψ.symm.toEmbedding := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.toEmbedding_apply, Finset.mem_product, and_true]
    refine ⟨fun hA ↦ ⟨Ψ A, hA, Ψ.symm_apply_apply A⟩, fun ⟨p, hp, hEq⟩ ↦ ?_⟩
    rw [← hEq]
    have hfst : pullbackFinset e (Ψ.symm p) = p.1 := congrArg Prod.fst (Ψ.apply_symm_apply p)
    exact hfst.symm ▸ hp
  rw [hcardB, hcyl, Finset.card_map, Finset.card_product, Finset.card_univ]
  push_cast
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg _)

private lemma union_sdiff_union_of_disjoint {α : Type*} [DecidableEq α] {U X Y : Finset α}
    (hUX : Disjoint U X) : (U ∪ X) \ (U ∪ Y) = X \ Y := by
  ext a
  simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
  exact ⟨fun ⟨h1, hU, hY⟩ ↦ ⟨h1.resolve_left hU, hY⟩,
    fun ⟨hX, hY⟩ ↦ ⟨Or.inr hX, Finset.disjoint_right.mp hUX hX, hY⟩⟩

private lemma windowImage_mono {s : ℕ} {d : Fin s → ℕ} {m n : ℕ} (e : Fin m ↪ Fin n)
    {F G : Finset (MultiDegTuple s d m)} (h : F ⊆ G) :
    windowImage e F ⊆ windowImage e G := by
  rw [windowImage_def, windowImage_def]
  exact Finset.map_subset_map.mpr h

private def multiDegOneEquiv (d n : ℕ) : MultiDegTuple 1 (fun _ ↦ d) n ≃ (Fin d → Fin n) where
  toFun p := p.2
  invFun u := ⟨0, u⟩
  left_inv p := by rcases p with ⟨i, u⟩; rw [Fin.eq_zero i]
  right_inv _ := rfl

private lemma powersetCard_map {α β : Type*} [DecidableEq β] (e : α ↪ β) (T : Finset α) (k : ℕ) :
    (T.map e).powersetCard k = (T.powersetCard k).image (Finset.map e) := by
  classical
  ext f
  simp only [Finset.mem_powersetCard, Finset.mem_image]
  constructor
  · rintro ⟨hfsub, hfcard⟩
    let g : Finset α := T.filter fun x ↦ e x ∈ f
    have hgmap : g.map e = f := by
      ext y
      simp only [g, Finset.mem_map, Finset.mem_filter]
      exact ⟨fun ⟨_, ⟨_, hx⟩, hEq⟩ ↦ hEq ▸ hx, fun hy ↦ by
        rcases Finset.mem_map.mp (hfsub hy) with ⟨x, hxT, rfl⟩; exact ⟨x, ⟨hxT, hy⟩, rfl⟩⟩
    exact ⟨g, ⟨Finset.filter_subset _ _, by rw [← Finset.card_map e, hgmap, hfcard]⟩, hgmap⟩
  · rintro ⟨g, ⟨hgsub, hgcard⟩, rfl⟩
    exact ⟨Finset.map_subset_map.mpr hgsub, by rw [Finset.card_map, hgcard]⟩

private lemma orderIsoOfFin_val_congr {n a b : ℕ} {e : Finset (Fin n)}
    (ha : e.card = a) (hb : e.card = b) {i : Fin a} {j : Fin b} (hij : i.1 = j.1) :
    (e.orderIsoOfFin ha i).1 = (e.orderIsoOfFin hb j).1 := by
  cases ha.symm.trans hb
  congr 2
  exact Fin.ext hij

end Helpers

/-! ### Theorem 1.11(i)–(iv): Monotonicity, Equal-Degree, Power, Relative, and Symmetric -/

section EquivPartOne

/-- Degree monotonicity for `PolynomialDifferenceConjectureAt`: if `d' i ≤ d i` for all `i`,
then `PolynomialDifferenceConjectureAt s d` implies `PolynomialDifferenceConjectureAt s d'`. -/
theorem polynomialDifferenceConjectureAt_mono {s : ℕ} {d d' : Fin s → ℕ}
    (hs : 1 ≤ s) (hd' : ∀ i, 1 ≤ d' i) (hle : ∀ i, d' i ≤ d i)
    (h : PolynomialDifferenceConjectureAt s d) :
    PolynomialDifferenceConjectureAt s d' := by
  rw [polynomialDifferenceConjectureAt_iff] at h ⊢
  intro δ hδ
  obtain ⟨N, hN⟩ := h δ hδ
  refine ⟨N, fun n hn 𝒜' hcard ↦ ?_⟩
  let liftEmb : MultiDegTuple s d' n ↪ MultiDegTuple s d n :=
    { toFun := fun p ↦ ⟨p.1, fun k : Fin (d p.1) ↦
        if hk : k.1 < d p.1 - d' p.1 then p.2 ⟨0, hd' p.1⟩
        else p.2 ⟨k.1 - (d p.1 - d' p.1), by have := k.2; have := hle p.1; omega⟩⟩
      inj' := fun ⟨i, u⟩ ⟨j, v⟩ hEq ↦ by
        simp only [Sigma.mk.inj_iff] at hEq
        rcases hEq with ⟨rfl, huv⟩
        have huv' := eq_of_heq huv
        congr 1; funext k
        have hlt : k.1 + (d i - d' i) < d i := by have := k.2; have := hle i; omega
        have hval := congrFun huv' ⟨k.1 + (d i - d' i), hlt⟩
        have hnot : ¬ (k.1 + (d i - d' i) < d i - d' i) := by omega
        have hsub : k.1 + (d i - d' i) - (d i - d' i) = k.1 := by omega
        simp only [hnot, ↓reduceDIte] at hval
        simpa [hsub] using hval }
  have hmem_pow : ∀ (S : Finset (Fin n)) (p : MultiDegTuple s d' n),
      liftEmb p ∈ multiDegPower S ↔ p ∈ multiDegPower S := fun S ⟨i, u⟩ ↦ by
    rw [mem_multiDegPower, mem_multiDegPower]
    refine ⟨fun hu k ↦ ?_, fun hu k ↦ ?_⟩
    · have hklt : k.1 < d' i := k.2
      have hlt : k.1 + (d i - d' i) < d i := by have := hle i; omega
      have hnot : ¬ (k.1 + (d i - d' i) < d i - d' i) := by omega
      have hsub : k.1 + (d i - d' i) - (d i - d' i) = k.1 := by omega
      have hk := hu ⟨k.1 + (d i - d' i), hlt⟩
      change (if hk' : k.1 + (d i - d' i) < d i - d' i then u ⟨0, hd' i⟩
        else u ⟨k.1 + (d i - d' i) - (d i - d' i), _⟩) ∈ S at hk
      simp only [hnot, ↓reduceDIte] at hk
      simpa [hsub] using hk
    · change (if hk' : k.1 < d i - d' i then u ⟨0, hd' i⟩
        else u ⟨k.1 - (d i - d' i), _⟩) ∈ S
      split_ifs <;> exact hu _
  let 𝒜 : Finset (Finset (MultiDegTuple s d n)) :=
    Finset.univ.filter fun A ↦ pullbackFinset liftEmb A ∈ 𝒜'
  obtain ⟨A, hA, B, hB, hne, hsub, S, hdiff⟩ :=
    hN n hn 𝒜 (density_pullback_cylinder liftEmb 𝒜' δ hcard)
  have hdiff' : pullbackFinset liftEmb B \ pullbackFinset liftEmb A = multiDegPower S := by
    rw [← pullbackFinset_sdiff, hdiff]; ext p; rw [mem_pullbackFinset, hmem_pow]
  have hSne : S.Nonempty :=
    nonempty_of_ne_of_subset_of_sdiff_eq_multiDegPower hs (fun i ↦ le_trans (hd' i) (hle i))
      hne hsub hdiff
  have hne' : pullbackFinset liftEmb A ≠ pullbackFinset liftEmb B := fun hEq ↦ by
    have hemp : (multiDegPower (d := d') S).Nonempty := (multiDegPower_nonempty_iff hs hd').mpr hSne
    rw [← hdiff', hEq, Finset.sdiff_self] at hemp
    exact Finset.not_nonempty_empty hemp
  exact ⟨pullbackFinset liftEmb A, (Finset.mem_filter.mp hA).2, pullbackFinset liftEmb B,
    (Finset.mem_filter.mp hB).2, hne', pullbackFinset_mono liftEmb hsub, S, hdiff'⟩

/-- Theorem 1.11(i): `PolynomialDifferenceConjecture` is equivalent to `EqualDegreePolyDiffStmt`. -/
theorem polynomialDifferenceConjecture_iff_equalDegree :
    PolynomialDifferenceConjecture ↔ EqualDegreePolyDiffStmt := by
  rw [polynomialDifferenceConjecture_iff, equalDegreePolyDiffStmt_iff]
  refine ⟨fun h s d hs hd ↦ h s hs (fun _ ↦ d) (fun _ ↦ hd), fun h s hs d hd ↦ ?_⟩
  let D : ℕ := Finset.univ.sup d
  have hle : ∀ i : Fin s, d i ≤ D := fun i ↦ Finset.le_sup (Finset.mem_univ i)
  exact polynomialDifferenceConjectureAt_mono hs hd hle
    (h s D hs (le_trans (hd ⟨0, hs⟩) (hle ⟨0, hs⟩)))

/-- Theorem 1.11(ii): `EqualDegreePolyDiffStmt` is equivalent to `PowerDifferenceConjecture`. -/
theorem equalDegreePolyDiffStmt_iff_powerDifference :
    EqualDegreePolyDiffStmt ↔ PowerDifferenceConjecture := by
  refine ⟨fun h ↦ polynomialDifferenceConjecture_implies_powerDifferenceConjecture
    (polynomialDifferenceConjecture_iff_equalDegree.mpr h), fun h ↦ ?_⟩
  rw [equalDegreePolyDiffStmt_iff]
  intro s d hs hd
  rw [polynomialDifferenceConjectureAt_iff]
  intro δ hδ
  obtain ⟨m₀, hm₀⟩ := h d hd (δ / 2) (half_pos hδ)
  let m : ℕ := max 1 m₀
  let diagEmbed : Finset (Fin d → Fin m) → Finset (MultiDegTuple s (fun _ ↦ d) m) :=
    fun A₀ ↦ Finset.univ.filter fun p ↦ p.2 ∈ A₀
  have hdiag_inj : Function.Injective diagEmbed := fun A₀ B₀ hEq ↦ by
    ext u
    have hmem : (⟨⟨0, hs⟩, u⟩ : MultiDegTuple s (fun _ ↦ d) m) ∈ diagEmbed A₀ ↔
        (⟨⟨0, hs⟩, u⟩ : MultiDegTuple s (fun _ ↦ d) m) ∈ diagEmbed B₀ := by rw [hEq]
    simpa [diagEmbed] using hmem
  let 𝒜m : Finset (Finset (MultiDegTuple s (fun _ ↦ d) m)) := Finset.univ.image diagEmbed
  have h𝒜m_ne : 𝒜m.Nonempty := ⟨diagEmbed ∅, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have h𝒜m_card : 𝒜m.card = Fintype.card (Finset (Fin d → Fin m)) := by
    rw [Finset.card_image_of_injective _ hdiag_inj, Finset.card_univ]
  obtain ⟨N, hN⟩ := first_two_results (s := s) (d := fun _ ↦ d) (m := m)
    hs (fun _ ↦ hd) (le_max_left 1 m₀) (half_pos hδ) (half_lt_self hδ)
  refine ⟨N, fun n hn 𝒜 h𝒜 ↦ ?_⟩
  obtain ⟨l, hl, U, hU, hdens⟩ := hN n hn 𝒜m h𝒜m_ne 𝒜 h𝒜
  have hU' : Disjoint U (multiDegPower (Finset.univ.map (intervalEmb l hl))) := by
    simpa [intervalFinset_def] using hU
  let ψ : Finset (Fin d → Fin m) → Finset (MultiDegTuple s (fun _ ↦ d) n) :=
    fun A₀ ↦ U ∪ windowImage (intervalEmb l hl) (diagEmbed A₀)
  have hψ_inj : Function.Injective ψ := fun A₀ B₀ hEq ↦ by
    have hres := congrArg (windowRestrict (intervalEmb l hl)) hEq
    rw [windowRestrict_union_windowImage (intervalEmb l hl) hU',
      windowRestrict_union_windowImage (intervalEmb l hl) hU'] at hres
    exact hdiag_inj hres
  let 𝒜₀ : Finset (Finset (Fin d → Fin m)) := Finset.univ.filter fun A₀ ↦ ψ A₀ ∈ 𝒜
  have hinter_eq : 𝒜 ∩ coveringCollection (intervalEmb l hl) 𝒜m U = 𝒜₀.image ψ := by
    rw [coveringCollection_eq_image (intervalEmb l hl) 𝒜m hU']
    ext A
    simp only [Finset.mem_inter, Finset.mem_image, 𝒜m, 𝒜₀, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨hA, _, ⟨A₀, rfl⟩, rfl⟩; exact ⟨A₀, hA, rfl⟩
    · rintro ⟨A₀, hA₀, rfl⟩; exact ⟨hA₀, diagEmbed A₀, ⟨A₀, rfl⟩, rfl⟩
  have h𝒜₀_dens : (δ / 2) * (Fintype.card (Finset (Fin d → Fin m)) : ℝ) ≤ (𝒜₀.card : ℝ) := by
    rw [card_coveringCollection (intervalEmb l hl) 𝒜m hU', h𝒜m_card, hinter_eq,
      Finset.card_image_of_injective _ hψ_inj] at hdens
    linarith
  obtain ⟨A₀, hA₀, B₀, hB₀, hne₀, hsub₀, S, hdiff₀⟩ := hm₀ m (le_max_right 1 m₀) 𝒜₀ h𝒜₀_dens
  refine ⟨ψ A₀, (Finset.mem_filter.mp hA₀).2, ψ B₀, (Finset.mem_filter.mp hB₀).2,
    fun hEq ↦ hne₀ (hψ_inj hEq), ?_, S.map (intervalEmb l hl), ?_⟩
  · refine Finset.union_subset_union_right (windowImage_mono _ fun p hp ↦ ?_)
    simp only [diagEmbed, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hsub₀ hp
  · have hdisjB : Disjoint U (windowImage (intervalEmb l hl) (diagEmbed B₀)) :=
      Disjoint.mono_right (windowImage_subset_multiDegPower (intervalEmb l hl) _) hU'
    rw [union_sdiff_union_of_disjoint hdisjB, ← windowImage_multiDegPower]
    ext q
    simp only [Finset.mem_sdiff, mem_windowImage]
    constructor
    · rintro ⟨⟨p, hpB, rfl⟩, hnotA⟩
      have hpDiff : p.2 ∈ B₀ \ A₀ := Finset.mem_sdiff.mpr
        ⟨(Finset.mem_filter.mp hpB).2, fun h2 ↦
          hnotA ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, rfl⟩⟩
      rw [hdiff₀, Fintype.mem_piFinset] at hpDiff
      exact ⟨p, mem_multiDegPower.mpr hpDiff, rfl⟩
    · rintro ⟨p, hpS, rfl⟩
      have hpDiff : p.2 ∈ B₀ \ A₀ :=
        hdiff₀.symm ▸ Fintype.mem_piFinset.mpr (mem_multiDegPower.mp hpS)
      rcases Finset.mem_sdiff.mp hpDiff with ⟨hpB, hpA⟩
      refine ⟨⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpB⟩, rfl⟩, ?_⟩
      rintro ⟨p', hp'A, hEq⟩
      exact hpA ((reindTuple (intervalEmb l hl)).injective hEq ▸ (Finset.mem_filter.mp hp'A).2)

/-- Theorem 1.11(iii): `PowerDifferenceConjecture` is equivalent to `RelativePowerDiffStmt`. -/
theorem powerDifferenceConjecture_iff_relative :
    PowerDifferenceConjecture ↔ RelativePowerDiffStmt := by
  rw [powerDifferenceConjecture_iff, relativePowerDiffStmt_iff]
  constructor
  · intro h d hd
    refine ⟨fun _ ↦ Finset.univ, fun δ hδ ↦ ?_⟩
    obtain ⟨N, hN⟩ := h d hd δ hδ
    exact ⟨N, fun m hm 𝒜 _ hcard ↦ hN m hm 𝒜 (by rwa [Finset.card_univ] at hcard)⟩
  · intro h d hd δ hδ
    obtain ⟨𝒜seq, h𝒜seq⟩ := h d hd
    obtain ⟨M, hM⟩ := h𝒜seq (δ / 2) (half_pos hδ)
    let m : ℕ := max 1 M
    have hseq_ne : (𝒜seq m).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      obtain ⟨A, hA, _⟩ :=
        hM m (le_max_right 1 M) ∅ (Finset.empty_subset _) (by simp [hemp])
      exact Finset.notMem_empty A hA
    let eSetm : Finset (Fin d → Fin m) ≃ Finset (MultiDegTuple 1 (fun _ ↦ d) m) :=
      Equiv.finsetCongr (multiDegOneEquiv d m).symm
    let 𝒜m : Finset (Finset (MultiDegTuple 1 (fun _ ↦ d) m)) := (𝒜seq m).map eSetm.toEmbedding
    obtain ⟨N, hN⟩ := first_two_results (s := 1) (d := fun _ ↦ d) (m := m)
      le_rfl (fun _ ↦ hd) (le_max_left 1 M) (half_pos hδ) (half_lt_self hδ)
    refine ⟨N, fun n hn 𝒜 h𝒜 ↦ ?_⟩
    let eSetn : Finset (Fin d → Fin n) ≃ Finset (MultiDegTuple 1 (fun _ ↦ d) n) :=
      Equiv.finsetCongr (multiDegOneEquiv d n).symm
    let 𝒜₁ : Finset (Finset (MultiDegTuple 1 (fun _ ↦ d) n)) := 𝒜.map eSetn.toEmbedding
    have h𝒜₁_dens :
        δ * (Fintype.card (Finset (MultiDegTuple 1 (fun _ ↦ d) n)) : ℝ) ≤ (𝒜₁.card : ℝ) := by
      simpa [𝒜₁, Fintype.card_congr eSetn] using h𝒜
    obtain ⟨l, hl, U, hU, hdens⟩ := hN n hn 𝒜m hseq_ne.map 𝒜₁ h𝒜₁_dens
    have hU' : Disjoint U (multiDegPower (Finset.univ.map (intervalEmb l hl))) := by
      simpa [intervalFinset_def] using hU
    let ψ : Finset (Fin d → Fin m) → Finset (MultiDegTuple 1 (fun _ ↦ d) n) :=
      fun A₀ ↦ U ∪ windowImage (intervalEmb l hl) (eSetm A₀)
    have hψ_inj : Function.Injective ψ := fun A₀ B₀ hEq ↦ by
      have hres := congrArg (windowRestrict (intervalEmb l hl)) hEq
      rw [windowRestrict_union_windowImage (intervalEmb l hl) hU',
        windowRestrict_union_windowImage (intervalEmb l hl) hU'] at hres
      exact eSetm.injective hres
    let 𝒜₀ : Finset (Finset (Fin d → Fin m)) := (𝒜seq m).filter fun A₀ ↦ ψ A₀ ∈ 𝒜₁
    have hinter_eq : 𝒜₁ ∩ coveringCollection (intervalEmb l hl) 𝒜m U = 𝒜₀.image ψ := by
      rw [coveringCollection_eq_image (intervalEmb l hl) 𝒜m hU']
      ext A
      simp only [Finset.mem_inter, Finset.mem_image, 𝒜m, Finset.mem_map, Equiv.toEmbedding_apply,
        𝒜₀, Finset.mem_filter]
      constructor
      · rintro ⟨hA, _, ⟨A₀, hA₀, rfl⟩, rfl⟩; exact ⟨A₀, ⟨hA₀, hA⟩, rfl⟩
      · rintro ⟨A₀, ⟨hA₀, hA⟩, rfl⟩; exact ⟨hA, eSetm A₀, ⟨A₀, hA₀, rfl⟩, rfl⟩
    have h𝒜₀_dens : (δ / 2) * ((𝒜seq m).card : ℝ) ≤ (𝒜₀.card : ℝ) := by
      rw [card_coveringCollection (intervalEmb l hl) 𝒜m hU', Finset.card_map, hinter_eq,
        Finset.card_image_of_injective _ hψ_inj] at hdens
      linarith
    obtain ⟨A₀, hA₀, B₀, hB₀, hne₀, hsub₀, S, hdiff₀⟩ :=
      hM m (le_max_right 1 M) 𝒜₀ (Finset.filter_subset _ _) h𝒜₀_dens
    let A : Finset (Fin d → Fin n) := eSetn.symm (ψ A₀)
    let B : Finset (Fin d → Fin n) := eSetn.symm (ψ B₀)
    have hA : A ∈ 𝒜 := by
      rcases Finset.mem_map.mp (Finset.mem_filter.mp hA₀).2 with ⟨X, hX, hEq⟩
      simpa [A, ← hEq] using hX
    have hB : B ∈ 𝒜 := by
      rcases Finset.mem_map.mp (Finset.mem_filter.mp hB₀).2 with ⟨X, hX, hEq⟩
      simpa [B, ← hEq] using hX
    have hψ_sub : ψ A₀ ⊆ ψ B₀ := Finset.union_subset_union_right <|
      windowImage_mono _ fun p hp ↦ by
        simp only [eSetm, Equiv.finsetCongr_apply, Finset.mem_map] at hp ⊢
        rcases hp with ⟨u, hu, rfl⟩; exact ⟨u, hsub₀ hu, rfl⟩
    have hdisjB : Disjoint U (windowImage (intervalEmb l hl) (eSetm B₀)) :=
      Disjoint.mono_right (windowImage_subset_multiDegPower (intervalEmb l hl) _) hU'
    have hψ_diff : ψ B₀ \ ψ A₀ = multiDegPower (d := fun _ ↦ d) (S.map (intervalEmb l hl)) := by
      rw [union_sdiff_union_of_disjoint hdisjB, ← windowImage_multiDegPower]
      ext q
      simp only [Finset.mem_sdiff, mem_windowImage]
      constructor
      · rintro ⟨⟨⟨i, u⟩, hpB, rfl⟩, hnotA⟩
        obtain rfl : i = 0 := Fin.eq_zero i
        have huB : u ∈ B₀ := by simpa [eSetm, multiDegOneEquiv] using hpB
        have huA : u ∉ A₀ := fun huA ↦
          hnotA ⟨⟨0, u⟩, by simpa [eSetm, multiDegOneEquiv] using huA, rfl⟩
        have huS : u ∈ Fintype.piFinset (fun _ : Fin d ↦ S) :=
          hdiff₀ ▸ Finset.mem_sdiff.mpr ⟨huB, huA⟩
        exact ⟨⟨0, u⟩, mem_multiDegPower.mpr (Fintype.mem_piFinset.mp huS), rfl⟩
      · rintro ⟨⟨i, u⟩, hpS, rfl⟩
        obtain rfl : i = 0 := Fin.eq_zero i
        have huDiff : u ∈ B₀ \ A₀ :=
          hdiff₀.symm ▸ Fintype.mem_piFinset.mpr (mem_multiDegPower.mp hpS)
        rcases Finset.mem_sdiff.mp huDiff with ⟨huB, huA⟩
        refine ⟨⟨⟨0, u⟩, by simpa [eSetm, multiDegOneEquiv] using huB, rfl⟩, ?_⟩
        rintro ⟨p', hp'A, hEq⟩
        obtain rfl : p' = ⟨0, u⟩ := (reindTuple (intervalEmb l hl)).injective hEq
        exact huA (by simpa [eSetm, multiDegOneEquiv] using hp'A)
    have hmem_symm : ∀ (F : Finset (MultiDegTuple 1 (fun _ ↦ d) n)) (u : Fin d → Fin n),
        u ∈ eSetn.symm F ↔ (⟨0, u⟩ : MultiDegTuple 1 (fun _ ↦ d) n) ∈ F := fun F u ↦ by
      simp [eSetn, Equiv.finsetCongr_symm, Equiv.finsetCongr_apply, Finset.mem_map_equiv,
        multiDegOneEquiv]
    refine ⟨A, hA, B, hB, fun hEq ↦ hne₀ (hψ_inj (eSetn.symm.injective hEq)), ?_,
      S.map (intervalEmb l hl), ?_⟩
    · intro u hu
      exact (hmem_symm (ψ B₀) u).mpr (hψ_sub ((hmem_symm (ψ A₀) u).mp hu))
    · ext u
      simp only [A, B, Finset.mem_sdiff, hmem_symm, Fintype.mem_piFinset]
      have hmem : (⟨0, u⟩ : MultiDegTuple 1 (fun _ ↦ d) n) ∈ ψ B₀ \ ψ A₀ ↔
          (⟨0, u⟩ : MultiDegTuple 1 (fun _ ↦ d) n) ∈
            multiDegPower (d := fun _ ↦ d) (S.map (intervalEmb l hl)) := by rw [hψ_diff]
      simpa [Finset.mem_sdiff, mem_multiDegPower] using hmem

/-! #### Monotone sorting, symmetric tuple sets, and Theorem 1.11(iv) -/

private def sortTuple {d n : ℕ} (x : Fin d → Fin n) : {y : Fin d → Fin n // Monotone y} :=
  ⟨x ∘ Tuple.sort x, Tuple.monotone_sort x⟩

private lemma sortTuple_of_monotone {d n : ℕ} {x : Fin d → Fin n} (hx : Monotone x) :
    (sortTuple x).1 = x := by
  simp [sortTuple, Tuple.sort_eq_refl_iff_monotone.mpr hx]

private lemma sortTuple_comp_perm {d n : ℕ} (x : Fin d → Fin n) (σ : Equiv.Perm (Fin d)) :
    sortTuple (x ∘ σ) = sortTuple x := by
  apply Subtype.ext
  have h1 : Monotone (x ∘ ((Tuple.sort (x ∘ σ)).trans σ)) := by
    simpa [Function.comp_assoc] using Tuple.monotone_sort (x ∘ σ)
  simpa [sortTuple, Function.comp_assoc] using Tuple.unique_monotone h1 (Tuple.monotone_sort x)

private def liftRetract {α β : Type*} [Fintype β] [DecidableEq α] (ret : β → α)
    (B : Finset α) : Finset β :=
  Finset.univ.filter fun b ↦ ret b ∈ B

private lemma mem_liftRetract {α β : Type*} [Fintype β] [DecidableEq α] (ret : β → α)
    (B : Finset α) (b : β) : b ∈ liftRetract ret B ↔ ret b ∈ B := by
  simp [liftRetract]

private lemma pullback_liftRetract {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (emb : α ↪ β) (ret : β → α) (hret : ∀ a, ret (emb a) = a) (B : Finset α) :
    pullbackFinset emb (liftRetract ret B) = B := by
  ext a; simp [mem_pullbackFinset, mem_liftRetract, hret]

private lemma liftRetract_injective {α β : Type*} [Fintype β] [DecidableEq α]
    (emb : α ↪ β) (ret : β → α) (hret : ∀ a, ret (emb a) = a) :
    Function.Injective (liftRetract ret) := fun B₁ B₂ hEq ↦ by
  ext a
  have := congrArg (fun S : Finset β ↦ emb a ∈ S) hEq
  simpa [mem_liftRetract, hret] using this

private lemma symmetricSubsets_eq_image (d n : ℕ) :
    symmetricSubsets d n = Finset.univ.image (liftRetract (sortTuple (d := d) (n := n))) := by
  ext A
  simp only [mem_symmetricSubsets, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hA
    refine ⟨pullbackFinset (Function.Embedding.subtype Monotone) A, ?_⟩
    ext x
    simp only [mem_liftRetract, mem_pullbackFinset, Function.Embedding.coe_subtype]
    exact ((isSymmetricTupleSet_iff A).mp hA (Tuple.sort x) x).symm
  · rintro ⟨B, rfl⟩
    rw [isSymmetricTupleSet_iff]
    intro σ x
    simp only [mem_liftRetract, sortTuple_comp_perm]

private lemma card_symmetricSubsets (d n : ℕ) :
    (symmetricSubsets d n).card = Fintype.card (Finset {y : Fin d → Fin n // Monotone y}) := by
  rw [symmetricSubsets_eq_image,
    Finset.card_image_of_injective _ (liftRetract_injective (Function.Embedding.subtype Monotone)
      sortTuple fun ⟨_, hy⟩ ↦ Subtype.ext (sortTuple_of_monotone hy)),
    Finset.card_univ]

private lemma liftRetract_pullback_of_sym {d n : ℕ} {A : Finset (Fin d → Fin n)}
    (hA : IsSymmetricTupleSet A) :
    liftRetract sortTuple (pullbackFinset (Function.Embedding.subtype Monotone) A) = A := by
  ext x
  simp only [mem_liftRetract, mem_pullbackFinset, Function.Embedding.coe_subtype]
  exact ((isSymmetricTupleSet_iff A).mp hA (Tuple.sort x) x).symm

private lemma isSymmetric_piFinset {d n : ℕ} (S : Finset (Fin n)) :
    IsSymmetricTupleSet (Fintype.piFinset (fun _ : Fin d ↦ S)) := by
  rw [isSymmetricTupleSet_iff]
  intro σ x
  simp only [Fintype.mem_piFinset, Function.comp_apply]
  exact ⟨fun h k ↦ h (σ k), fun h k ↦ by simpa using h (σ.symm k)⟩

/-- Fixed-degree implication from `PowerDifferenceConjectureAt d` to the symmetric power-difference
statement (Theorem 1.11(iv), forward direction). -/
theorem powerDifferenceConjectureAt_implies_symmetric {d : ℕ} (hd : 1 ≤ d)
    (h : PowerDifferenceConjectureAt d) :
    ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ 𝒜 : Finset (Finset (Fin d → Fin n)),
        𝒜 ⊆ symmetricSubsets d n → δ * ((symmetricSubsets d n).card : ℝ) ≤ (𝒜.card : ℝ) →
        ∃ A ∈ 𝒜, ∃ B ∈ 𝒜, A ≠ B ∧ A ⊆ B ∧
          ∃ S : Finset (Fin n), B \ A = Fintype.piFinset (fun _ : Fin d ↦ S) := by
  intro δ hδ
  obtain ⟨N, hN⟩ := h δ hδ
  refine ⟨N, fun n hn 𝒜 h𝒜_sub hcard ↦ ?_⟩
  let emb := Function.Embedding.subtype (Monotone : (Fin d → Fin n) → Prop)
  let 𝒜m : Finset (Finset {y : Fin d → Fin n // Monotone y}) := 𝒜.image (pullbackFinset emb)
  have h𝒜m_card : 𝒜m.card = 𝒜.card := by
    refine Finset.card_image_of_injOn fun A₁ hA₁ A₂ hA₂ hEq ↦ ?_
    rw [← liftRetract_pullback_of_sym (mem_symmetricSubsets.mp (h𝒜_sub hA₁)),
      ← liftRetract_pullback_of_sym (mem_symmetricSubsets.mp (h𝒜_sub hA₂)), hEq]
  have h𝒜m_dens :
      δ * (Fintype.card (Finset {y : Fin d → Fin n // Monotone y}) : ℝ) ≤ (𝒜m.card : ℝ) := by
    rwa [← card_symmetricSubsets, h𝒜m_card]
  let 𝒜' : Finset (Finset (Fin d → Fin n)) := Finset.univ.filter fun A' ↦ pullbackFinset emb A' ∈ 𝒜m
  obtain ⟨A₀, hA₀, B₀, hB₀, hne₀, hsub₀, S, hdiff₀⟩ :=
    hN n hn 𝒜' (density_pullback_cylinder emb 𝒜m δ h𝒜m_dens)
  let A : Finset (Fin d → Fin n) := liftRetract sortTuple (pullbackFinset emb A₀)
  let B : Finset (Fin d → Fin n) := liftRetract sortTuple (pullbackFinset emb B₀)
  have hA : A ∈ 𝒜 := by
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hA₀).2 with ⟨A₁, hA₁, hEq⟩
    have hAeq : A = A₁ := by
      rw [show A = liftRetract sortTuple (pullbackFinset emb A₁) from by simp [A, hEq]]
      exact liftRetract_pullback_of_sym (mem_symmetricSubsets.mp (h𝒜_sub hA₁))
    rwa [hAeq]
  have hB : B ∈ 𝒜 := by
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hB₀).2 with ⟨B₁, hB₁, hEq⟩
    have hBeq : B = B₁ := by
      rw [show B = liftRetract sortTuple (pullbackFinset emb B₁) from by simp [B, hEq]]
      exact liftRetract_pullback_of_sym (mem_symmetricSubsets.mp (h𝒜_sub hB₁))
    rwa [hBeq]
  have hsub : A ⊆ B := fun x hx ↦
    (mem_liftRetract _ _ x).mpr (pullbackFinset_mono emb hsub₀ ((mem_liftRetract _ _ x).mp hx))
  have hdiff : B \ A = Fintype.piFinset (fun _ : Fin d ↦ S) := by
    calc B \ A = liftRetract sortTuple (pullbackFinset emb (B₀ \ A₀)) := by
          ext x; simp [A, B, mem_liftRetract, pullbackFinset_sdiff]
      _ = liftRetract sortTuple (pullbackFinset emb (Fintype.piFinset (fun _ : Fin d ↦ S))) := by
          rw [hdiff₀]
      _ = Fintype.piFinset (fun _ : Fin d ↦ S) :=
          liftRetract_pullback_of_sym (isSymmetric_piFinset S)
  have hSne : S.Nonempty := nonempty_of_ne_of_subset_of_sdiff_eq_piFinset hd hne₀ hsub₀ hdiff₀
  exact ⟨A, hA, B, hB,
    ((ne_and_subset_and_sdiff_eq_piFinset_iff hd).mpr ⟨hsub, hSne, hdiff⟩).1, hsub, S, hdiff⟩

/-- Theorem 1.11(iv): `PowerDifferenceConjecture` is equivalent to `SymmetricPowerDiffStmt`. -/
theorem powerDifferenceConjecture_iff_symmetric :
    PowerDifferenceConjecture ↔ SymmetricPowerDiffStmt := by
  refine ⟨fun h ↦ symmetricPowerDiffStmt_iff.mpr fun d hd ↦
    powerDifferenceConjectureAt_implies_symmetric hd (h d hd), fun h ↦ ?_⟩
  rw [symmetricPowerDiffStmt_iff] at h
  exact powerDifferenceConjecture_iff_relative.mpr
    (relativePowerDiffStmt_iff.mpr fun d hd ↦ ⟨symmetricSubsets d, h d hd⟩)

end EquivPartOne

/-! ### Theorem 1.11(v): Multi-Degree Uniform Hypergraph Clique Difference Equivalence -/

section MultiHypergraphEquiv

private def IsCompSym {s : ℕ} {d : Fin s → ℕ} {n : ℕ} (A : Finset (MultiDegTuple s d n)) : Prop :=
  ∀ (i : Fin s) (σ : Equiv.Perm (Fin (d i))) (u : Fin (d i) → Fin n),
    (⟨i, u⟩ : MultiDegTuple s d n) ∈ A ↔ (⟨i, u ∘ σ⟩ : MultiDegTuple s d n) ∈ A

private def sortMultiDeg {s : ℕ} {d : Fin s → ℕ} {n : ℕ} (p : MultiDegTuple s d n) :
    {q : MultiDegTuple s d n // Monotone q.2} :=
  ⟨⟨p.1, p.2 ∘ Tuple.sort p.2⟩, Tuple.monotone_sort p.2⟩

private lemma sortMultiDeg_of_monotone {s : ℕ} {d : Fin s → ℕ} {n : ℕ}
    {p : MultiDegTuple s d n} (hp : Monotone p.2) : (sortMultiDeg p).1 = p := by
  rcases p with ⟨i, u⟩
  simp [sortMultiDeg, Tuple.sort_eq_refl_iff_monotone.mpr hp]

private lemma sortMultiDeg_comp_perm {s : ℕ} {d : Fin s → ℕ} {n : ℕ}
    (i : Fin s) (u : Fin (d i) → Fin n) (σ : Equiv.Perm (Fin (d i))) :
    sortMultiDeg (d := d) ⟨i, u ∘ σ⟩ = sortMultiDeg (d := d) ⟨i, u⟩ := by
  apply Subtype.ext
  have hEq := congrArg Subtype.val (sortTuple_comp_perm u σ)
  simp only [sortMultiDeg, sortTuple] at hEq ⊢
  rw [hEq]

private def compSymSubsets (s : ℕ) (d : Fin s → ℕ) (n : ℕ) :
    Finset (Finset (MultiDegTuple s d n)) :=
  Finset.univ.image (liftRetract (sortMultiDeg (s := s) (d := d) (n := n)))

private lemma mem_compSymSubsets {s : ℕ} {d : Fin s → ℕ} {n : ℕ}
    {A : Finset (MultiDegTuple s d n)} :
    A ∈ compSymSubsets s d n ↔ IsCompSym A := by
  simp only [compSymSubsets, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨B, rfl⟩ i σ u
    simp only [mem_liftRetract, sortMultiDeg_comp_perm]
  · intro hA
    refine ⟨pullbackFinset
      (Function.Embedding.subtype fun q : MultiDegTuple s d n ↦ Monotone q.2) A, ?_⟩
    ext ⟨i, u⟩
    simp only [mem_liftRetract, mem_pullbackFinset, Function.Embedding.coe_subtype]
    exact (hA i (Tuple.sort u) u).symm

private lemma card_compSymSubsets (s : ℕ) (d : Fin s → ℕ) (n : ℕ) :
    (compSymSubsets s d n).card =
      Fintype.card (Finset {q : MultiDegTuple s d n // Monotone q.2}) := by
  rw [compSymSubsets,
    Finset.card_image_of_injective _ (liftRetract_injective
      (Function.Embedding.subtype fun q : MultiDegTuple s d n ↦ Monotone q.2)
      sortMultiDeg fun ⟨_, hq⟩ ↦ Subtype.ext (sortMultiDeg_of_monotone hq)),
    Finset.card_univ]

private lemma liftRetract_pullback_of_compSym {s : ℕ} {d : Fin s → ℕ} {n : ℕ}
    {A : Finset (MultiDegTuple s d n)} (hA : IsCompSym A) :
    liftRetract sortMultiDeg
      (pullbackFinset (Function.Embedding.subtype fun q : MultiDegTuple s d n ↦ Monotone q.2) A) =
      A := by
  ext ⟨i, u⟩
  simp only [mem_liftRetract, mem_pullbackFinset, Function.Embedding.coe_subtype]
  exact (hA i (Tuple.sort u) u).symm

private lemma isCompSym_multiDegPower {s : ℕ} {d : Fin s → ℕ} {n : ℕ} (S : Finset (Fin n)) :
    IsCompSym (multiDegPower (s := s) (d := d) S) := fun _ σ _ ↦ by
  simp only [mem_multiDegPower, Function.comp_apply]
  exact ⟨fun h k ↦ h (σ k), fun h k ↦ by simpa using h (σ.symm k)⟩

private lemma polyDiffAt_implies_compSym {s : ℕ} {d : Fin s → ℕ}
    (hs : 1 ≤ s) (hd : ∀ i, 1 ≤ d i) (h : PolynomialDifferenceConjectureAt s d) :
    ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ 𝒜 : Finset (Finset (MultiDegTuple s d n)),
        𝒜 ⊆ compSymSubsets s d n → δ * ((compSymSubsets s d n).card : ℝ) ≤ (𝒜.card : ℝ) →
        ∃ A ∈ 𝒜, ∃ B ∈ 𝒜, A ≠ B ∧ A ⊆ B ∧
          ∃ S : Finset (Fin n), B \ A = multiDegPower S := by
  rw [polynomialDifferenceConjectureAt_iff] at h
  intro δ hδ
  obtain ⟨N, hN⟩ := h δ hδ
  refine ⟨N, fun n hn 𝒜 h𝒜_sub hcard ↦ ?_⟩
  let emb := Function.Embedding.subtype (fun q : MultiDegTuple s d n ↦ Monotone q.2)
  let 𝒜m := 𝒜.image (pullbackFinset emb)
  have h𝒜m_card : 𝒜m.card = 𝒜.card := by
    refine Finset.card_image_of_injOn fun A₁ hA₁ A₂ hA₂ hEq ↦ ?_
    rw [← liftRetract_pullback_of_compSym (mem_compSymSubsets.mp (h𝒜_sub hA₁)),
      ← liftRetract_pullback_of_compSym (mem_compSymSubsets.mp (h𝒜_sub hA₂)), hEq]
  have h𝒜m_dens :
      δ * (Fintype.card (Finset {q : MultiDegTuple s d n // Monotone q.2}) : ℝ) ≤
        (𝒜m.card : ℝ) := by
    rwa [← card_compSymSubsets, h𝒜m_card]
  let 𝒜' : Finset (Finset (MultiDegTuple s d n)) :=
    Finset.univ.filter fun A' ↦ pullbackFinset emb A' ∈ 𝒜m
  obtain ⟨A₀, hA₀, B₀, hB₀, hne₀, hsub₀, S, hdiff₀⟩ :=
    hN n hn 𝒜' (density_pullback_cylinder emb 𝒜m δ h𝒜m_dens)
  let A := liftRetract sortMultiDeg (pullbackFinset emb A₀)
  let B := liftRetract sortMultiDeg (pullbackFinset emb B₀)
  have hA : A ∈ 𝒜 := by
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hA₀).2 with ⟨A₁, hA₁, hEq⟩
    have hAeq : A = A₁ := by
      rw [show A = liftRetract sortMultiDeg (pullbackFinset emb A₁) from by simp [A, hEq]]
      exact liftRetract_pullback_of_compSym (mem_compSymSubsets.mp (h𝒜_sub hA₁))
    rwa [hAeq]
  have hB : B ∈ 𝒜 := by
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hB₀).2 with ⟨B₁, hB₁, hEq⟩
    have hBeq : B = B₁ := by
      rw [show B = liftRetract sortMultiDeg (pullbackFinset emb B₁) from by simp [B, hEq]]
      exact liftRetract_pullback_of_compSym (mem_compSymSubsets.mp (h𝒜_sub hB₁))
    rwa [hBeq]
  have hsub : A ⊆ B := fun p hp ↦
    (mem_liftRetract _ _ p).mpr (pullbackFinset_mono emb hsub₀ ((mem_liftRetract _ _ p).mp hp))
  have hdiff : B \ A = multiDegPower S := by
    calc B \ A = liftRetract sortMultiDeg (pullbackFinset emb (B₀ \ A₀)) := by
          ext p; simp [A, B, mem_liftRetract, pullbackFinset_sdiff]
      _ = liftRetract sortMultiDeg (pullbackFinset emb (multiDegPower S)) := by rw [hdiff₀]
      _ = multiDegPower S := liftRetract_pullback_of_compSym (isCompSym_multiDegPower S)
  have hSne : S.Nonempty :=
    nonempty_of_ne_of_subset_of_sdiff_eq_multiDegPower hs hd hne₀ hsub₀ hdiff₀
  have hne : A ≠ B := fun hEq ↦ by
    have hemp : (multiDegPower (d := d) S).Nonempty := (multiDegPower_nonempty_iff hs hd).mpr hSne
    rw [← hdiff, hEq, Finset.sdiff_self] at hemp
    exact Finset.not_nonempty_empty hemp
  exact ⟨A, hA, B, hB, hne, hsub, S, hdiff⟩

/-! #### Block blow-up from componentwise-symmetric tuple sets to multi-degree hypergraphs -/

private noncomputable def blowupHypergraph {s : ℕ} {d : Fin s → ℕ} {m D : ℕ}
    (A : Finset (MultiDegTuple s d m)) : MultiUniformHypergraph s d (m * D) :=
  fun i ↦
    { edges := by
        classical
        exact (Finset.univ.powersetCard (d i)).filter fun e ↦
          ∃ he : e.card = d i,
            (⟨i, fun k ↦ (finProdFinEquiv.symm (e.orderIsoOfFin he k).1).1⟩ :
              MultiDegTuple s d m) ∈ A
      edge_card := fun _ hf ↦ by
        classical
        exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hf).1).2 }

private lemma mem_blowupHypergraph_iff {s : ℕ} {d : Fin s → ℕ} {m D : ℕ}
    (A : Finset (MultiDegTuple s d m)) (i : Fin s) (e : Finset (Fin (m * D))) :
    e ∈ (blowupHypergraph (D := D) A i).edges ↔
      ∃ he : e.card = d i,
        (⟨i, fun k ↦ (finProdFinEquiv.symm (e.orderIsoOfFin he k).1).1⟩ :
          MultiDegTuple s d m) ∈ A := by
  classical
  simp only [blowupHypergraph, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
    true_and]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨he, h⟩ ↦ ⟨he, he, h⟩⟩

private lemma mem_blowupHypergraph_of_equiv {s : ℕ} {d : Fin s → ℕ} {m D : ℕ}
    {A : Finset (MultiDegTuple s d m)} (hA : IsCompSym A) (i : Fin s)
    (e : Finset (Fin (m * D))) (f : Fin (d i) ≃ e) :
    e ∈ (blowupHypergraph (D := D) A i).edges ↔
      (⟨i, fun k ↦ (finProdFinEquiv.symm (f k).1).1⟩ : MultiDegTuple s d m) ∈ A := by
  have he : e.card = d i := by
    rw [← Fintype.card_coe, ← Fintype.card_congr f, Fintype.card_fin]
  have hcomp : ∀ he' : e.card = d i,
      (fun k ↦ (finProdFinEquiv.symm (f k).1).1) =
        (fun k ↦ (finProdFinEquiv.symm (e.orderIsoOfFin he' k).1).1) ∘
          (f.trans (e.orderIsoOfFin he').toEquiv.symm) := fun he' ↦ by
    funext k
    change (finProdFinEquiv.symm (f k).1).1 =
      (finProdFinEquiv.symm ((e.orderIsoOfFin he') ((e.orderIsoOfFin he').symm (f k))).1).1
    rw [OrderIso.apply_symm_apply]
  rw [mem_blowupHypergraph_iff]
  exact ⟨fun ⟨he', hmem⟩ ↦ hcomp he' ▸ (hA i _ _).mp hmem,
    fun hmem ↦ ⟨he, (hA i _ _).mpr (hcomp he ▸ hmem)⟩⟩

private lemma blowupHypergraph_injOn {s : ℕ} {d : Fin s → ℕ} {m D : ℕ}
    (hD : ∀ i, d i ≤ D) :
    Set.InjOn (blowupHypergraph (s := s) (d := d) (m := m) (D := D))
      (compSymSubsets s d m : Set (Finset (MultiDegTuple s d m))) := by
  intro A hA B hB hEq
  have hAsym : IsCompSym A := mem_compSymSubsets.mp hA
  have hBsym : IsCompSym B := mem_compSymSubsets.mp hB
  ext ⟨i, u⟩
  have hlt : ∀ k : Fin (d i), (Finset.univ.filter fun j : Fin (d i) ↦ j < k ∧ u j = u k).card < D :=
    fun k ↦ lt_of_lt_of_le (by
      have hss : (Finset.univ.filter fun j : Fin (d i) ↦ j < k ∧ u j = u k) ⊂ Finset.univ := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.subset_univ _, fun hU ↦ ?_⟩
        have hk : k ∈ Finset.univ.filter fun j : Fin (d i) ↦ j < k ∧ u j = u k := by
          rw [hU]; exact Finset.mem_univ k
        exact lt_irrefl k (Finset.mem_filter.mp hk).2.1
      simpa using Finset.card_lt_card hss) (hD i)
  let g : Fin (d i) → Fin (m * D) := fun k ↦
    finProdFinEquiv (u k, ⟨(Finset.univ.filter fun j : Fin (d i) ↦ j < k ∧ u j = u k).card, hlt k⟩)
  have hg_inj : Function.Injective g := fun k₁ k₂ hgk ↦ by
    have hp := finProdFinEquiv.injective hgk
    have hu : u k₁ = u k₂ := congrArg Prod.fst hp
    have hc : (Finset.univ.filter fun j : Fin (d i) ↦ j < k₁ ∧ u j = u k₁).card =
        (Finset.univ.filter fun j : Fin (d i) ↦ j < k₂ ∧ u j = u k₂).card :=
      congrArg (fun p : Fin m × Fin D ↦ p.2.1) hp
    have hlt_imp : ∀ {a b : Fin (d i)}, a < b → u a = u b →
        (Finset.univ.filter fun j : Fin (d i) ↦ j < a ∧ u j = u a).card <
          (Finset.univ.filter fun j : Fin (d i) ↦ j < b ∧ u j = u b).card :=
      fun {a b} hab huab ↦ by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun j hj ↦ ?_, fun hU ↦ ?_⟩)
      · rcases Finset.mem_filter.mp hj with ⟨_, hja, huj⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans hja hab, huj.trans huab⟩
      · have ha : a ∈ Finset.univ.filter fun j : Fin (d i) ↦ j < a ∧ u j = u a := by
          rw [hU]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, huab⟩
        exact lt_irrefl a (Finset.mem_filter.mp ha).2.1
    rcases lt_trichotomy k₁ k₂ with h12 | rfl | h21
    · exact absurd hc (ne_of_lt (hlt_imp h12 hu))
    · rfl
    · exact absurd hc.symm (ne_of_lt (hlt_imp h21 hu.symm))
  let e : Finset (Fin (m * D)) := Finset.univ.image g
  let f : Fin (d i) ≃ e :=
    Equiv.ofBijective (fun k ↦ ⟨g k, Finset.mem_image_of_mem g (Finset.mem_univ k)⟩)
      ⟨fun _ _ h ↦ hg_inj (congrArg Subtype.val h),
       fun ⟨_, hv⟩ ↦ by rcases Finset.mem_image.mp hv with ⟨k, _, rfl⟩; exact ⟨k, rfl⟩⟩
  have hf_fst : (fun k ↦ (finProdFinEquiv.symm (f k).1).1) = u := by
    funext k
    change (finProdFinEquiv.symm (g k)).1 = u k
    dsimp only [g]
    rw [Equiv.symm_apply_apply]
  have hmemA := mem_blowupHypergraph_of_equiv hAsym i e f
  have hmemB := mem_blowupHypergraph_of_equiv hBsym i e f
  rw [hf_fst] at hmemA hmemB
  rw [← hmemA, ← hmemB, hEq]

private lemma blowupHypergraph_sub {s : ℕ} {d : Fin s → ℕ} {m D : ℕ}
    {A B : Finset (MultiDegTuple s d m)} (hsub : A ⊆ B) :
    IsMultiHypergraphSub (blowupHypergraph (D := D) A) (blowupHypergraph (D := D) B) := by
  rw [isMultiHypergraphSub_iff]
  intro i e he
  rw [mem_blowupHypergraph_iff] at he ⊢
  exact ⟨he.1, hsub he.2⟩

private lemma blowupHypergraph_cliqueDiff {s : ℕ} {d : Fin s → ℕ} {m D : ℕ}
    {A B : Finset (MultiDegTuple s d m)} {S : Finset (Fin m)}
    (hdiff : B \ A = multiDegPower S) :
    IsMultiCliqueDiff (blowupHypergraph (D := D) A) (blowupHypergraph (D := D) B)
      ((S ×ˢ (Finset.univ : Finset (Fin D))).map finProdFinEquiv.toEmbedding) := by
  rw [isMultiCliqueDiff_iff]
  let T : Finset (Fin (m * D)) :=
    (S ×ˢ (Finset.univ : Finset (Fin D))).map finProdFinEquiv.toEmbedding
  have hmemT : ∀ v : Fin (m * D), v ∈ T ↔ (finProdFinEquiv.symm v).1 ∈ S := fun v ↦ by
    simp only [T, Finset.mem_map, Finset.mem_product, Finset.mem_univ, and_true,
      Equiv.toEmbedding_apply]
    exact ⟨fun ⟨⟨a, _⟩, ha, hEq⟩ ↦ hEq ▸ by simpa using ha,
      fun hv ↦ ⟨finProdFinEquiv.symm v, hv, finProdFinEquiv.apply_symm_apply v⟩⟩
  intro i
  ext e
  simp only [Finset.mem_sdiff, mem_blowupHypergraph_iff, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨he, hB⟩, hnotA⟩
    have hpow : (⟨i, fun k ↦ (finProdFinEquiv.symm (e.orderIsoOfFin he k).1).1⟩ :
        MultiDegTuple s d m) ∈ multiDegPower S :=
      hdiff ▸ Finset.mem_sdiff.mpr ⟨hB, fun hA ↦ hnotA ⟨he, hA⟩⟩
    refine ⟨fun v hv ↦ (hmemT v).mpr ?_, he⟩
    let k := (e.orderIsoOfFin he).symm ⟨v, hv⟩
    have hk := mem_multiDegPower.mp hpow k
    dsimp only at hk
    have hval : (e.orderIsoOfFin he k).1 = v :=
      congrArg Subtype.val ((e.orderIsoOfFin he).apply_symm_apply ⟨v, hv⟩)
    rwa [hval] at hk
  · rintro ⟨hsub, he⟩
    have hBA : (⟨i, fun k ↦ (finProdFinEquiv.symm (e.orderIsoOfFin he k).1).1⟩ :
        MultiDegTuple s d m) ∈ B \ A :=
      hdiff.symm ▸ mem_multiDegPower.mpr fun k ↦ (hmemT _).mp (hsub (e.orderIsoOfFin he k).2)
    rcases Finset.mem_sdiff.mp hBA with ⟨hB, hA⟩
    exact ⟨⟨he, hB⟩, fun ⟨_, hA'⟩ ↦ hA hA'⟩

/-! #### Bijection between monotone tuples and interval-partition hyperedges -/

private lemma rank_surjective {d : ℕ} (hd : 1 ≤ d) (T : Finset (Fin (d - 1))) :
    ∀ m : ℕ, m ≤ T.card →
      ∃ k : Fin d, (T.filter fun j : Fin (d - 1) ↦ j.1 < k.1).card = m := by
  have hstep : ∀ (t : ℕ) (ht : t < d), ∀ m : ℕ,
      m ≤ (T.filter fun j : Fin (d - 1) ↦ j.1 < t).card →
      ∃ k : Fin d, (T.filter fun j : Fin (d - 1) ↦ j.1 < k.1).card = m := by
    intro t
    induction t with
    | zero =>
      intro ht m hm
      have h0 : (T.filter fun j : Fin (d - 1) ↦ j.1 < 0).card = 0 := by simp
      rw [h0] at hm
      exact ⟨⟨0, ht⟩, by simp [Nat.le_zero.mp hm]⟩
    | succ t ih =>
      intro ht m hm
      let j₀ : Fin (d - 1) := ⟨t, by omega⟩
      have hnotmem : j₀ ∉ T.filter fun j : Fin (d - 1) ↦ j.1 < t := by simp [j₀]
      have hfilt : (T.filter fun j : Fin (d - 1) ↦ j.1 < t + 1) =
          if j₀ ∈ T then insert j₀ (T.filter fun j : Fin (d - 1) ↦ j.1 < t)
          else T.filter fun j : Fin (d - 1) ↦ j.1 < t := by
        ext j
        split_ifs with hj₀
        · simp only [Finset.mem_filter, Finset.mem_insert]
          refine ⟨fun ⟨hjT, hlt⟩ ↦ ?_, fun h ↦ h.elim
            (fun hEq ↦ ⟨hEq ▸ hj₀, by rw [hEq]; exact Nat.lt_succ_self t⟩)
            (fun ⟨hjT, hlt⟩ ↦ ⟨hjT, Nat.lt_succ_of_lt hlt⟩)⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq'
          · exact Or.inr ⟨hjT, hlt'⟩
          · exact Or.inl (show j = j₀ from Fin.ext heq')
        · simp only [Finset.mem_filter]
          refine ⟨fun ⟨hjT, hlt⟩ ↦ ⟨hjT, ?_⟩, fun ⟨hjT, hlt⟩ ↦ ⟨hjT, Nat.lt_succ_of_lt hlt⟩⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq'
          · exact hlt'
          · exact absurd ((show j = j₀ from Fin.ext heq') ▸ hjT) hj₀
      split_ifs at hfilt with hj₀
      · rw [hfilt, Finset.card_insert_of_notMem hnotmem] at hm
        rcases Nat.le_succ_iff_eq_or_le.mp hm with rfl | hle
        · exact ⟨⟨t + 1, ht⟩, by rw [hfilt, Finset.card_insert_of_notMem hnotmem]⟩
        · exact ih (by omega) m hle
      · rw [hfilt] at hm; exact ih (by omega) m hm
  intro m hm
  have htop : (T.filter fun j : Fin (d - 1) ↦ j.1 < d - 1) = T := by
    ext j; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro _; exact j.2
  exact hstep (d - 1) (by omega) m (by rwa [htop])

private lemma rank_lt_iff_apply_lt {d n : ℕ} {x : Fin d → Fin n} (hx : Monotone x)
    (k₁ k₂ : Fin d) :
    ((Finset.univ.filter fun j : Fin (d - 1) ↦
        x ⟨j.1, by omega⟩ < x ⟨j.1 + 1, by omega⟩).filter fun j ↦ j.1 < k₁.1).card <
      ((Finset.univ.filter fun j : Fin (d - 1) ↦
        x ⟨j.1, by omega⟩ < x ⟨j.1 + 1, by omega⟩).filter fun j ↦ j.1 < k₂.1).card ↔
    x k₁ < x k₂ := by
  let T := Finset.univ.filter fun j : Fin (d - 1) ↦ x ⟨j.1, by omega⟩ < x ⟨j.1 + 1, by omega⟩
  change (T.filter fun j ↦ j.1 < k₁.1).card < (T.filter fun j ↦ j.1 < k₂.1).card ↔ x k₁ < x k₂
  constructor
  · intro hlt
    have hk : k₁.1 < k₂.1 := by
      by_contra hge
      exact not_le_of_gt hlt (Finset.card_le_card fun j hj ↦ Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hj).1, lt_of_lt_of_le (Finset.mem_filter.mp hj).2 (by omega)⟩)
    rcases Finset.sdiff_nonempty.mpr (fun hsub ↦ not_le_of_gt hlt (Finset.card_le_card hsub)) with
      ⟨j, hj⟩
    rcases Finset.mem_sdiff.mp hj with ⟨hj2, hj1⟩
    rcases Finset.mem_filter.mp hj2 with ⟨hjT, hjlt2⟩
    have hjge1 : k₁.1 ≤ j.1 := by
      by_contra hlt1; exact hj1 (Finset.mem_filter.mpr ⟨hjT, by omega⟩)
    exact lt_of_le_of_lt (hx (Fin.mk_le_mk.mpr hjge1))
      (lt_of_lt_of_le (Finset.mem_filter.mp hjT).2 (hx (Fin.mk_le_mk.mpr (by omega))))
  · intro hlt
    have hk : k₁.1 < k₂.1 := by
      by_contra hge; exact not_le_of_gt hlt (hx (Fin.mk_le_mk.mpr (by omega)))
    have hex : ∃ (j : ℕ) (hj : j < d - 1), k₁.1 ≤ j ∧ j < k₂.1 ∧
        x ⟨j, by omega⟩ < x ⟨j + 1, by omega⟩ := by
      by_contra hno
      push Not at hno
      have heq : ∀ m : ℕ, k₁.1 ≤ m → ∀ hm : m ≤ k₂.1, x ⟨m, by omega⟩ = x k₁ := by
        intro m
        induction m with
        | zero =>
          intro h1 _
          exact congrArg x (Fin.ext (Nat.eq_zero_of_le_zero h1).symm)
        | succ m ih =>
          intro h1 hm
          by_cases heq0 : k₁.1 = m + 1
          · exact congrArg x (Fin.ext heq0.symm)
          · have hstep := hno m (by omega) (by omega) (by omega)
            have hle := hx (show (⟨m, by omega⟩ : Fin d) ≤ ⟨m + 1, by omega⟩ from
              Fin.mk_le_mk.mpr (Nat.le_succ m))
            exact (le_antisymm hstep hle).trans (ih (by omega) (by omega))
      exact ne_of_lt hlt (heq k₂.1 (le_of_lt hk) le_rfl).symm
    rcases hex with ⟨j, hjlt, hj1, hj2, hxj⟩
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨fun j' hj' ↦ Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hj').1, lt_trans (Finset.mem_filter.mp hj').2 hk⟩, fun hEq ↦ ?_⟩)
    have hjmem : (⟨j, hjlt⟩ : Fin (d - 1)) ∈ T.filter fun j' ↦ j'.1 < k₂.1 :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxj⟩, hj2⟩
    rw [← hEq] at hjmem
    exact not_lt_of_ge hj1 (Finset.mem_filter.mp hjmem).2

private noncomputable def partEquiv (d : ℕ) : Finset (Fin (d - 1)) ≃ Fin (2 ^ (d - 1)) :=
  Fintype.equivFinOfCardEq (by simp [Fintype.card_finset, Fintype.card_fin])

private noncomputable def monoTupleEquivHyperEdge {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    {x : Fin d → Fin n // Monotone x} ≃
      Σ i : Fin (2 ^ (d - 1)),
        {e : Finset (Fin n) // e.card = ((partEquiv d).symm i).card + 1} := by
  classical
  let eT := partEquiv d
  let jumps : (Fin d → Fin n) → Finset (Fin (d - 1)) :=
    fun x ↦ Finset.univ.filter fun j : Fin (d - 1) ↦ x ⟨j.1, by omega⟩ < x ⟨j.1 + 1, by omega⟩
  let rankT : Finset (Fin (d - 1)) → Fin d → ℕ :=
    fun T k ↦ (T.filter fun j : Fin (d - 1) ↦ j.1 < k.1).card
  have hcard_img : ∀ (x : Fin d → Fin n), Monotone x →
      (Finset.univ.image x).card = (jumps x).card + 1 := fun x hx ↦ by
    have heq_iff : ∀ k₁ k₂ : Fin d, x k₁ = x k₂ ↔ rankT (jumps x) k₁ = rankT (jumps x) k₂ := by
      intro k₁ k₂
      have h12 := rank_lt_iff_apply_lt hx k₁ k₂
      have h21 := rank_lt_iff_apply_lt hx k₂ k₁
      exact ⟨fun h ↦ le_antisymm (not_lt.mp fun hc ↦ ne_of_lt (h21.mp hc) h.symm)
          (not_lt.mp fun hc ↦ ne_of_lt (h12.mp hc) h),
        fun h ↦ le_antisymm (not_lt.mp fun hc ↦ ne_of_lt (h21.mpr hc) h.symm)
          (not_lt.mp fun hc ↦ ne_of_lt (h12.mpr hc) h)⟩
    have hsurj : Finset.univ.image (rankT (jumps x)) = Finset.range ((jumps x).card + 1) := by
      ext m
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range, Nat.lt_succ_iff]
      exact ⟨fun ⟨_, hk⟩ ↦ hk ▸ Finset.card_filter_le _ _, rank_surjective hd (jumps x) m⟩
    have hcard_r : (Finset.univ.image x).card = (Finset.univ.image (rankT (jumps x))).card := by
      let f : Finset.univ.image x → Finset.univ.image (rankT (jumps x)) :=
        fun ⟨_, hy⟩ ↦ ⟨rankT (jumps x) (Finset.mem_image.mp hy).choose,
          Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      have hf_bij : Function.Bijective f := by
        refine ⟨fun ⟨_, hy₁⟩ ⟨_, hy₂⟩ hEq ↦ Subtype.ext ?_, fun ⟨_, hm⟩ ↦ ?_⟩
        · dsimp only
          rw [← (Finset.mem_image.mp hy₁).choose_spec.2, ← (Finset.mem_image.mp hy₂).choose_spec.2]
          exact (heq_iff _ _).mpr (congrArg Subtype.val hEq)
        · rcases Finset.mem_image.mp hm with ⟨k, _, rfl⟩
          refine ⟨⟨x k, Finset.mem_image_of_mem x (Finset.mem_univ k)⟩, Subtype.ext ?_⟩
          exact (heq_iff _ _).mp
            (Finset.mem_image.mp (Finset.mem_image_of_mem x (Finset.mem_univ k))).choose_spec.2
      rw [← Fintype.card_coe, ← Fintype.card_coe]
      exact Fintype.card_of_bijective hf_bij
    rw [hcard_r, hsurj, Finset.card_range]
  let toF : {x : Fin d → Fin n // Monotone x} →
      Σ i : Fin (2 ^ (d - 1)), {e : Finset (Fin n) // e.card = (eT.symm i).card + 1} :=
    fun ⟨x, hx⟩ ↦
      ⟨eT (jumps x), ⟨Finset.univ.image x, by rw [eT.symm_apply_apply]; exact hcard_img x hx⟩⟩
  let invF : (Σ i : Fin (2 ^ (d - 1)), {e : Finset (Fin n) // e.card = (eT.symm i).card + 1}) →
      {x : Fin d → Fin n // Monotone x} :=
    fun ⟨i, ⟨e, he⟩⟩ ↦
      ⟨fun k ↦ (e.orderIsoOfFin he ⟨rankT (eT.symm i) k,
        Nat.lt_succ_of_le (Finset.card_filter_le _ _)⟩).1,
       fun k₁ k₂ hk ↦ (e.orderIsoOfFin he).monotone (Fin.mk_le_mk.mpr (Finset.card_le_card
         fun j hj ↦ Finset.mem_filter.mpr
           ⟨(Finset.mem_filter.mp hj).1, lt_of_lt_of_le (Finset.mem_filter.mp hj).2 hk⟩))⟩
  refine ⟨toF, invF, fun ⟨x, hx⟩ ↦ ?_, fun ⟨i, ⟨e, he⟩⟩ ↦ ?_⟩
  · apply Subtype.ext; ext k
    let T := jumps x
    let e := Finset.univ.image x
    have he : e.card = (eT.symm (eT T)).card + 1 := by
      rw [eT.symm_apply_apply]; exact hcard_img x hx
    have he' : e.card = T.card + 1 := hcard_img x hx
    have hsurj := rank_surjective hd T
    let ψfun : Fin (T.card + 1) → e := fun m ↦
      ⟨x (hsurj m.1 (Nat.lt_succ_iff.mp m.2)).choose,
        Finset.mem_image_of_mem x (Finset.mem_univ _)⟩
    have hψ_strict : StrictMono ψfun := fun m₁ m₂ hm ↦ by
      change x _ < x _
      rw [← rank_lt_iff_apply_lt hx]
      rw [(hsurj m₁.1 (Nat.lt_succ_iff.mp m₁.2)).choose_spec,
        (hsurj m₂.1 (Nat.lt_succ_iff.mp m₂.2)).choose_spec]
      exact hm
    have hψ_surj : Function.Surjective ψfun := fun ⟨_, hy⟩ ↦ by
      rcases Finset.mem_image.mp hy with ⟨k₀, _, rfl⟩
      let m : Fin (T.card + 1) := ⟨rankT T k₀, Nat.lt_succ_of_le (Finset.card_filter_le _ _)⟩
      refine ⟨m, Subtype.ext ?_⟩
      have hm := (hsurj m.1 (Nat.lt_succ_iff.mp m.2)).choose_spec
      have hlt1 := rank_lt_iff_apply_lt hx (hsurj m.1 (Nat.lt_succ_iff.mp m.2)).choose k₀
      have hlt2 := rank_lt_iff_apply_lt hx k₀ (hsurj m.1 (Nat.lt_succ_iff.mp m.2)).choose
      exact le_antisymm (not_lt.mp fun hc ↦ ne_of_lt (hlt2.mpr hc) hm.symm)
        (not_lt.mp fun hc ↦ ne_of_lt (hlt1.mpr hc) hm)
    have hiso : hψ_strict.orderIsoOfSurjective ψfun hψ_surj = e.orderIsoOfFin he' :=
      Subsingleton.elim _ _
    have hidx : (invF (toF ⟨x, hx⟩)).1 k =
        (e.orderIsoOfFin he' ⟨rankT T k, Nat.lt_succ_of_le (Finset.card_filter_le _ _)⟩).1 :=
      orderIsoOfFin_val_congr he he' (by simp [rankT, T, eT.symm_apply_apply])
    rw [hidx, ← hiso]
    let m : Fin (T.card + 1) := ⟨rankT T k, Nat.lt_succ_of_le (Finset.card_filter_le _ _)⟩
    have hψm : ((hψ_strict.orderIsoOfSurjective ψfun hψ_surj) m).1 = (ψfun m).1 := rfl
    rw [show ((hψ_strict.orderIsoOfSurjective ψfun hψ_surj)
      ⟨rankT T k, Nat.lt_succ_of_le (Finset.card_filter_le _ _)⟩).1 = (ψfun m).1 from hψm]
    have hm := (hsurj m.1 (Nat.lt_succ_iff.mp m.2)).choose_spec
    have hlt1 := rank_lt_iff_apply_lt hx (hsurj m.1 (Nat.lt_succ_iff.mp m.2)).choose k
    have hlt2 := rank_lt_iff_apply_lt hx k (hsurj m.1 (Nat.lt_succ_iff.mp m.2)).choose
    exact le_antisymm (not_lt.mp fun hc ↦ ne_of_lt (hlt2.mpr hc) hm.symm)
      (not_lt.mp fun hc ↦ ne_of_lt (hlt1.mpr hc) hm)
  · let T := eT.symm i
    let x := (invF ⟨i, ⟨e, he⟩⟩).1
    have hjumps : jumps x = T := by
      ext j
      simp only [jumps, Finset.mem_filter, Finset.mem_univ, true_and, x, invF]
      have hord : (e.orderIsoOfFin he ⟨rankT T ⟨j.1, by omega⟩,
            Nat.lt_succ_of_le (Finset.card_filter_le _ _)⟩).1 <
          (e.orderIsoOfFin he ⟨rankT T ⟨j.1 + 1, by omega⟩,
            Nat.lt_succ_of_le (Finset.card_filter_le _ _)⟩).1 ↔
          rankT T ⟨j.1, by omega⟩ < rankT T ⟨j.1 + 1, by omega⟩ := by
        rw [Subtype.coe_lt_coe, OrderIso.lt_iff_lt, Fin.mk_lt_mk]
      rw [hord]
      constructor
      · intro hlt
        by_contra hjT
        have hEq : (T.filter fun j' : Fin (d - 1) ↦ j'.1 < j.1 + 1) =
            (T.filter fun j' : Fin (d - 1) ↦ j'.1 < j.1) := by
          ext j'
          simp only [Finset.mem_filter]
          refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, Nat.lt_succ_of_lt h2⟩⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with hlt' | heq'
          · exact hlt'
          · exact absurd ((show j' = j from Fin.ext heq') ▸ h1) hjT
        dsimp only [rankT] at hlt
        rw [hEq] at hlt
        exact lt_irrefl _ hlt
      · intro hjT
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨fun j' hj' ↦ Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hj').1, Nat.lt_succ_of_lt (Finset.mem_filter.mp hj').2⟩,
           fun hEq ↦ ?_⟩)
        have hjmem : j ∈ T.filter fun j' : Fin (d - 1) ↦ j'.1 < j.1 :=
          hEq ▸ Finset.mem_filter.mpr ⟨hjT, Nat.lt_succ_self j.1⟩
        exact lt_irrefl j.1 (Finset.mem_filter.mp hjmem).2
    have himg : Finset.univ.image x = e := by
      ext v
      simp only [Finset.mem_image, Finset.mem_univ, true_and, x, invF]
      refine ⟨fun ⟨_, hEq⟩ ↦ hEq ▸ (e.orderIsoOfFin he _).2, fun hv ↦ ?_⟩
      let m := (e.orderIsoOfFin he).symm ⟨v, hv⟩
      rcases rank_surjective hd T m.1 (Nat.lt_succ_iff.mp m.2) with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have hmEq : (⟨rankT T k, Nat.lt_succ_of_le (Finset.card_filter_le _ _)⟩ :
          Fin (T.card + 1)) = m := Fin.ext hk
      rw [hmEq]
      exact congrArg Subtype.val ((e.orderIsoOfFin he).apply_symm_apply ⟨v, hv⟩)
    have hi : eT (jumps x) = i := by rw [hjumps]; exact eT.apply_symm_apply i
    refine Sigma.ext hi ?_
    exact (Subtype.heq_iff_coe_eq (fun _ ↦ by
      change _ = (eT.symm (eT (jumps x))).card + 1 ↔ _ = (eT.symm i).card + 1
      rw [hi])).mpr himg

/-- Theorem 1.11(v): `PolynomialDifferenceConjecture` is equivalent to
`MultiHypergraphCliqueDiffStmt`. -/
theorem polynomialDifferenceConjecture_iff_multiHypergraph :
    PolynomialDifferenceConjecture ↔ MultiHypergraphCliqueDiffStmt := by
  classical
  constructor
  · intro hPoly
    rw [polynomialDifferenceConjecture_iff] at hPoly
    rw [multiHypergraphCliqueDiffStmt_iff]
    intro s hs d hd δ hδ
    let D : ℕ := Finset.univ.sup d
    have hD_ge : ∀ i : Fin s, d i ≤ D := fun i ↦ Finset.le_sup (Finset.mem_univ i)
    have hD_pos : 1 ≤ D := le_trans (hd ⟨0, hs⟩) (hD_ge ⟨0, hs⟩)
    obtain ⟨m₀, hm₀⟩ := polyDiffAt_implies_compSym hs hd (hPoly s hs d hd) (δ / 2) (half_pos hδ)
    let m : ℕ := max 1 m₀
    let 𝒢m : Finset (MultiUniformHypergraph s d (m * D)) :=
      (compSymSubsets s d m).image (blowupHypergraph (D := D))
    have h𝒢m_ne : 𝒢m.Nonempty := ⟨blowupHypergraph (D := D) ∅,
      Finset.mem_image_of_mem _ (mem_compSymSubsets.mpr fun _ _ _ ↦ by simp)⟩
    have h𝒢m_card : 𝒢m.card = (compSymSubsets s d m).card :=
      Finset.card_image_of_injOn (blowupHypergraph_injOn hD_ge)
    obtain ⟨N, hN⟩ := covering_multiHypergraph (s := s) (d := d) (m := m * D)
      hs hd (Nat.mul_pos (le_max_left 1 m₀) hD_pos) (half_pos hδ) (half_lt_self hδ)
    refine ⟨N, fun n hn 𝒢 h𝒢 ↦ ?_⟩
    obtain ⟨l, hl, U, 𝒢', hU, h𝒢'_sub, h𝒢'_dens, hExt⟩ := hN n hn 𝒢m h𝒢m_ne 𝒢 h𝒢
    let 𝒜 : Finset (Finset (MultiDegTuple s d m)) :=
      (compSymSubsets s d m).filter fun A ↦ blowupHypergraph (D := D) A ∈ 𝒢'
    have h𝒜_img : 𝒜.image (blowupHypergraph (D := D)) = 𝒢' := by
      ext H
      simp only [𝒜, Finset.mem_image, Finset.mem_filter]
      exact ⟨fun ⟨_, ⟨_, hH⟩, hEq⟩ ↦ hEq ▸ hH, fun hH ↦ by
        rcases Finset.mem_image.mp (h𝒢'_sub hH) with ⟨A, hA, rfl⟩; exact ⟨A, ⟨hA, hH⟩, rfl⟩⟩
    have h𝒜_card : 𝒜.card = 𝒢'.card := by
      rw [← h𝒜_img, Finset.card_image_of_injOn
        ((blowupHypergraph_injOn hD_ge).mono (Finset.filter_subset _ _))]
    have h𝒜_dens : (δ / 2) * ((compSymSubsets s d m).card : ℝ) ≤ (𝒜.card : ℝ) := by
      rw [h𝒜_card, ← h𝒢m_card]; linarith
    obtain ⟨A, hA, B, hB, hne, hsub, S, hdiff⟩ :=
      hm₀ m (le_max_right 1 m₀) 𝒜 (Finset.filter_subset _ _) h𝒜_dens
    let H₀ := blowupHypergraph (D := D) A
    let G₀ := blowupHypergraph (D := D) B
    let H := multiHypergraphExtend (intervalEmb l hl) U H₀
    let G := multiHypergraphExtend (intervalEmb l hl) U G₀
    have hsub₀ := (isMultiHypergraphSub_iff H₀ G₀).mp (blowupHypergraph_sub hsub)
    have hsubHG : IsMultiHypergraphSub H G := isMultiHypergraphSub_iff H G |>.mpr fun i f hf ↦ by
      rw [multiHypergraphExtend_edges, Finset.mem_union] at hf ⊢
      rcases hf with hfU | hfH
      · exact Or.inl hfU
      · rcases Finset.mem_image.mp hfH with ⟨g, hg, rfl⟩
        exact Or.inr (Finset.mem_image_of_mem _ (hsub₀ i hg))
    have hdisjU : ∀ (i : Fin s) (K : MultiUniformHypergraph s d (m * D)),
        Disjoint (U i).edges ((K i).edges.image (Finset.map (intervalEmb l hl))) := fun i K ↦ by
      rw [Finset.disjoint_left]
      intro f hfU hfK
      rcases Finset.mem_image.mp hfK with ⟨_, _, rfl⟩
      exact hU i _ hfU (by
        rw [intervalFinset_def]; exact Finset.map_subset_map.mpr (Finset.subset_univ _))
    have hne₀ : H₀ ≠ G₀ := fun hEq ↦
      hne (blowupHypergraph_injOn hD_ge (Finset.mem_filter.mp hA).1 (Finset.mem_filter.mp hB).1 hEq)
    have hneHG : H ≠ G := fun hEq ↦ hne₀ <| funext fun i ↦ TauCeti.UniformHypergraph.ext <| by
      have hi : (H i).edges = (G i).edges :=
        congrArg (fun K : MultiUniformHypergraph s d n ↦ (K i).edges) hEq
      have hsdiff : (H i).edges \ (U i).edges = (G i).edges \ (U i).edges := by rw [hi]
      simp only [H, G, multiHypergraphExtend_edges,
        Finset.union_sdiff_cancel_left (hdisjU i _)] at hsdiff
      ext g
      have hmem : g.map (intervalEmb l hl) ∈ (H₀ i).edges.image (Finset.map (intervalEmb l hl)) ↔
          g.map (intervalEmb l hl) ∈ (G₀ i).edges.image (Finset.map (intervalEmb l hl)) := by
        rw [hsdiff]
      simpa [Finset.mem_image, (Finset.map_injective (intervalEmb l hl)).eq_iff] using hmem
    let T : Finset (Fin (m * D)) :=
      (S ×ˢ (Finset.univ : Finset (Fin D))).map finProdFinEquiv.toEmbedding
    have hdiff₀ := (isMultiCliqueDiff_iff H₀ G₀ T).mp (blowupHypergraph_cliqueDiff hdiff)
    refine ⟨H, hExt H₀ (Finset.mem_filter.mp hA).2, G, hExt G₀ (Finset.mem_filter.mp hB).2,
      hneHG, hsubHG, T.map (intervalEmb l hl), (isMultiCliqueDiff_iff _ _ _).mpr fun i ↦ ?_⟩
    rw [multiHypergraphExtend_edges, multiHypergraphExtend_edges,
      union_sdiff_union_of_disjoint (hdisjU i G₀), powersetCard_map, ← hdiff₀ i]
    ext f
    simp only [Finset.mem_sdiff, Finset.mem_image]
    exact ⟨fun ⟨⟨g, hgG, hEq⟩, hnotH⟩ ↦ ⟨g, ⟨hgG, fun hgH ↦ hnotH ⟨g, hgH, hEq⟩⟩, hEq⟩,
      fun ⟨g, ⟨hgG, hgH⟩, hEq⟩ ↦ ⟨⟨g, hgG, hEq⟩, fun ⟨g', hg'H, hEq'⟩ ↦
        hgH (Finset.map_injective (intervalEmb l hl) (hEq'.trans hEq.symm) ▸ hg'H)⟩⟩
  · intro hMulti
    rw [multiHypergraphCliqueDiffStmt_iff] at hMulti
    refine polynomialDifferenceConjecture_iff_equalDegree.mpr
      (equalDegreePolyDiffStmt_iff_powerDifference.mpr
        (powerDifferenceConjecture_iff_symmetric.mpr (symmetricPowerDiffStmt_iff.mpr ?_)))
    intro d hd δ hδ
    let s : ℕ := 2 ^ (d - 1)
    let degFn : Fin s → ℕ := fun i ↦ ((partEquiv d).symm i).card + 1
    obtain ⟨N, hN⟩ := hMulti s Nat.one_le_two_pow degFn
      (fun _ ↦ Nat.succ_le_succ (Nat.zero_le _)) δ hδ
    refine ⟨N, fun n hn 𝒜 h𝒜_sub hcard ↦ ?_⟩
    let eqvEdge := monoTupleEquivHyperEdge hd n
    let toHyp : Finset (Fin d → Fin n) → MultiUniformHypergraph s degFn n :=
      fun A i ↦
        { edges := (Finset.univ.filter fun e : {f : Finset (Fin n) // f.card = degFn i} ↦
            (eqvEdge.symm ⟨i, e⟩).1 ∈ A).image Subtype.val
          edge_card := fun _ hf ↦ by rcases Finset.mem_image.mp hf with ⟨e, _, rfl⟩; exact e.2 }
    have hmem_toHyp : ∀ (A : Finset (Fin d → Fin n)) (i : Fin s)
        (e : {f : Finset (Fin n) // f.card = degFn i}),
        e.1 ∈ (toHyp A i).edges ↔ (eqvEdge.symm ⟨i, e⟩).1 ∈ A := fun A i e ↦ by
      simp only [toHyp, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, he', hEq⟩ ↦ Subtype.ext hEq ▸ he', fun h ↦ ⟨e, h, rfl⟩⟩
    have htoHyp_inj : Set.InjOn toHyp (symmetricSubsets d n : Set (Finset (Fin d → Fin n))) := by
      intro A₁ hA₁ A₂ hA₂ hEq
      rw [← liftRetract_pullback_of_sym (mem_symmetricSubsets.mp hA₁),
        ← liftRetract_pullback_of_sym (mem_symmetricSubsets.mp hA₂)]
      congr 1; ext x
      simp only [mem_pullbackFinset, Function.Embedding.coe_subtype]
      let p := eqvEdge x
      have hx : eqvEdge.symm p = x := eqvEdge.symm_apply_apply x
      have h1 := hmem_toHyp A₁ p.1 p.2
      have h2 := hmem_toHyp A₂ p.1 p.2
      rw [hx] at h1 h2
      rw [← h1, ← h2, hEq]
    have hcard_sym : ((symmetricSubsets d n).card : ℝ) =
        ∏ i : Fin s, (2 : ℝ) ^ (n.choose (degFn i)) := by
      rw [card_symmetricSubsets, Fintype.card_finset, Fintype.card_congr eqvEdge,
        Fintype.card_sigma]
      have hsub : ∀ i : Fin s,
          Fintype.card {f : Finset (Fin n) // f.card = ((partEquiv d).symm i).card + 1} =
            n.choose (degFn i) := fun i ↦ by
        have hc := Finset.card_powersetCard (degFn i) (Finset.univ : Finset (Fin n))
        rw [Finset.card_univ, Fintype.card_fin] at hc
        rw [← hc]
        refine (Fintype.card_of_bijective
          (f := fun x : {f : Finset (Fin n) // f.card = ((partEquiv d).symm i).card + 1} ↦
            (⟨x.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, x.2⟩⟩ :
              (Finset.univ.powersetCard (degFn i))))
          ⟨fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by injection h with h'; exact Subtype.ext h',
           fun ⟨f, hf⟩ ↦ ⟨⟨f, (Finset.mem_powersetCard.mp hf).2⟩, rfl⟩⟩).trans ?_
        exact Fintype.card_coe _
      simp_rw [hsub]
      rw [Nat.cast_pow, Nat.cast_ofNat, Finset.prod_pow_eq_pow_sum]
    let 𝒢 : Finset (MultiUniformHypergraph s degFn n) := 𝒜.image toHyp
    have h𝒢_dens : δ * (∏ i : Fin s, (2 : ℝ) ^ (n.choose (degFn i))) ≤ (𝒢.card : ℝ) := by
      rw [← hcard_sym, Finset.card_image_of_injOn (htoHyp_inj.mono h𝒜_sub)]; exact hcard
    obtain ⟨H, hH, G, hG, hneHG, hsubHG, S, hdiffHG⟩ := hN n hn 𝒢 h𝒢_dens
    rcases Finset.mem_image.mp hH with ⟨A, hA, rfl⟩
    rcases Finset.mem_image.mp hG with ⟨B, hB, rfl⟩
    rw [isMultiHypergraphSub_iff] at hsubHG
    rw [isMultiCliqueDiff_iff] at hdiffHG
    have hAsym : IsSymmetricTupleSet A := mem_symmetricSubsets.mp (h𝒜_sub hA)
    have hBsym : IsSymmetricTupleSet B := mem_symmetricSubsets.mp (h𝒜_sub hB)
    have hval_subset : ∀ x : {y : Fin d → Fin n // Monotone y},
        (eqvEdge x).2.1 ⊆ S ↔ ∀ k : Fin d, x.1 k ∈ S := fun ⟨x, _⟩ ↦ by
      change Finset.univ.image x ⊆ S ↔ ∀ k : Fin d, x k ∈ S
      simp [Finset.subset_iff]
    have hsubAB : A ⊆ B := by
      rw [← liftRetract_pullback_of_sym hAsym, ← liftRetract_pullback_of_sym hBsym]
      intro x hx
      simp only [mem_liftRetract, mem_pullbackFinset, Function.Embedding.coe_subtype] at hx ⊢
      let p := eqvEdge (sortTuple x)
      have hp : eqvEdge.symm p = sortTuple x := eqvEdge.symm_apply_apply _
      exact hp ▸ (hmem_toHyp B p.1 p.2).mp (hsubHG p.1 ((hmem_toHyp A p.1 p.2).mpr (hp.symm ▸ hx)))
    have hdiffAB : B \ A = Fintype.piFinset (fun _ : Fin d ↦ S) := by
      rw [← liftRetract_pullback_of_sym hAsym, ← liftRetract_pullback_of_sym hBsym,
        ← liftRetract_pullback_of_sym (isSymmetric_piFinset (d := d) S)]
      ext x
      simp only [Finset.mem_sdiff, mem_liftRetract, mem_pullbackFinset,
        Function.Embedding.coe_subtype, Fintype.mem_piFinset]
      let p := eqvEdge (sortTuple x)
      have hp : eqvEdge.symm p = sortTuple x := eqvEdge.symm_apply_apply _
      have hmA := hmem_toHyp A p.1 p.2
      have hmB := hmem_toHyp B p.1 p.2
      rw [hp] at hmA hmB
      rw [← hmA, ← hmB, ← Finset.mem_sdiff, hdiffHG p.1, Finset.mem_powersetCard]
      have hpcard : p.2.1.card = degFn p.1 := p.2.2
      simp only [hpcard, and_true]
      exact hval_subset (sortTuple x)
    exact ⟨A, hA, B, hB, fun hEq ↦ hneHG (congrArg toHyp hEq), hsubAB, S, hdiffAB⟩

/-- Theorem 1.11 (`statements equivalent to the polynomial difference conjecture`):
combined equivalence of `PolynomialDifferenceConjecture` with items (i)–(v). -/
theorem statements_equivalent_to_polynomial_difference_conjecture :
    (PolynomialDifferenceConjecture ↔ EqualDegreePolyDiffStmt) ∧
    (PolynomialDifferenceConjecture ↔ PowerDifferenceConjecture) ∧
    (PolynomialDifferenceConjecture ↔ RelativePowerDiffStmt) ∧
    (PolynomialDifferenceConjecture ↔ SymmetricPowerDiffStmt) ∧
    (PolynomialDifferenceConjecture ↔ MultiHypergraphCliqueDiffStmt) := by
  have h1 := polynomialDifferenceConjecture_iff_equalDegree
  have h2 := h1.trans equalDegreePolyDiffStmt_iff_powerDifference
  exact ⟨h1, h2, h2.trans powerDifferenceConjecture_iff_relative,
    h2.trans powerDifferenceConjecture_iff_symmetric,
    polynomialDifferenceConjecture_iff_multiHypergraph⟩

end MultiHypergraphEquiv

/-! ### Conjecture 1.7 → Conjecture 1.8 and Non-Universality Remark -/

section CliqueAndNonUniversality

private def blowupGraph {m : ℕ} (A : Finset (Fin 2 → Fin m)) : SimpleGraph (Fin (m * 2)) where
  Adj u v := u ≠ v ∧
    ![(finProdFinEquiv.symm u).1, (finProdFinEquiv.symm v).1] ∈ A ∧
    ![(finProdFinEquiv.symm v).1, (finProdFinEquiv.symm u).1] ∈ A
  symm := ⟨fun _ _ ⟨hne, h1, h2⟩ ↦ ⟨hne.symm, h2, h1⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private lemma blowupGraph_adj_of_sym {m : ℕ} {A : Finset (Fin 2 → Fin m)}
    (hA : IsSymmetricTupleSet A) (u v : Fin (m * 2)) :
    (blowupGraph A).Adj u v ↔
      u ≠ v ∧ ![(finProdFinEquiv.symm u).1, (finProdFinEquiv.symm v).1] ∈ A := by
  have hswap : ![(finProdFinEquiv.symm v).1, (finProdFinEquiv.symm u).1] =
      ![(finProdFinEquiv.symm u).1, (finProdFinEquiv.symm v).1] ∘ Equiv.swap 0 1 := by
    ext k; fin_cases k <;> rfl
  change (u ≠ v ∧ _ ∧ _) ↔ _
  rw [hswap]
  exact ⟨fun ⟨hne, h1, _⟩ ↦ ⟨hne, h1⟩,
    fun ⟨hne, h1⟩ ↦ ⟨hne, h1, ((isSymmetricTupleSet_iff A).mp hA (Equiv.swap 0 1) _).mp h1⟩⟩

private lemma blowupGraph_injOn (m : ℕ) :
    Set.InjOn (blowupGraph (m := m))
      (symmetricSubsets 2 m : Set (Finset (Fin 2 → Fin m))) := by
  intro A hA B hB hEq
  ext w
  have hw : w = ![w 0, w 1] := by ext k; fin_cases k <;> rfl
  let u : Fin (m * 2) := finProdFinEquiv (w 0, 0)
  let v : Fin (m * 2) := finProdFinEquiv (w 1, 1)
  have huv : u ≠ v := fun h ↦
    (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.snd (finProdFinEquiv.injective h))
  have hadj : (blowupGraph A).Adj u v ↔ (blowupGraph B).Adj u v := by rw [hEq]
  rw [blowupGraph_adj_of_sym (mem_symmetricSubsets.mp hA),
    blowupGraph_adj_of_sym (mem_symmetricSubsets.mp hB)] at hadj
  simpa [u, v, huv, ← hw] using hadj

/-- Deduction of Conjecture 1.8 (`CliqueDifferenceConjecture`) from Conjecture 1.7
(`SquareDifferenceConjecture`), proved via `powerDifferenceConjectureAt_implies_symmetric`,
2-blow-up simple graphs, and `covering_simpleGraph`. -/
theorem squareDifferenceConjecture_implies_cliqueDifferenceConjecture :
    SquareDifferenceConjecture → CliqueDifferenceConjecture := by
  classical
  intro hSq
  rw [squareDifferenceConjecture_iff] at hSq
  rw [cliqueDifferenceConjecture_iff]
  intro δ hδ
  obtain ⟨m₀, hm₀⟩ :=
    powerDifferenceConjectureAt_implies_symmetric (d := 2) (by omega) hSq (δ / 2) (half_pos hδ)
  let m : ℕ := max 1 m₀
  let 𝒢m : Finset (SimpleGraph (Fin (m * 2))) := (symmetricSubsets 2 m).image blowupGraph
  have h𝒢m_ne : 𝒢m.Nonempty := ⟨blowupGraph ∅,
    Finset.mem_image_of_mem _ (mem_symmetricSubsets.mpr (by simp [isSymmetricTupleSet_iff]))⟩
  have h𝒢m_card : 𝒢m.card = (symmetricSubsets 2 m).card :=
    Finset.card_image_of_injOn (blowupGraph_injOn m)
  obtain ⟨N, hN⟩ := covering_simpleGraph (m := m * 2) (by omega) (half_pos hδ) (half_lt_self hδ)
  refine ⟨N, fun n hn 𝒢 h𝒢 ↦ ?_⟩
  obtain ⟨l, hl, U, 𝒢', hU, h𝒢'_sub, h𝒢'_dens, hExt⟩ := hN n hn 𝒢m h𝒢m_ne 𝒢 h𝒢
  let 𝒜 : Finset (Finset (Fin 2 → Fin m)) :=
    (symmetricSubsets 2 m).filter fun A ↦ blowupGraph A ∈ 𝒢'
  have h𝒜_img : 𝒜.image blowupGraph = 𝒢' := by
    ext H
    simp only [𝒜, Finset.mem_image, Finset.mem_filter]
    exact ⟨fun ⟨_, ⟨_, hH⟩, hEq⟩ ↦ hEq ▸ hH, fun hH ↦ by
      rcases Finset.mem_image.mp (h𝒢'_sub hH) with ⟨A, hA, rfl⟩; exact ⟨A, ⟨hA, hH⟩, rfl⟩⟩
  have h𝒜_card : 𝒜.card = 𝒢'.card := by
    rw [← h𝒜_img, Finset.card_image_of_injOn
      ((blowupGraph_injOn m).mono (Finset.filter_subset _ _))]
  have h𝒜_dens : (δ / 2) * ((symmetricSubsets 2 m).card : ℝ) ≤ (𝒜.card : ℝ) := by
    rw [h𝒜_card, ← h𝒢m_card]; linarith
  obtain ⟨A, hA, B, hB, hne, hsub, S, hdiff⟩ :=
    hm₀ m (le_max_right 1 m₀) 𝒜 (Finset.filter_subset _ _) h𝒜_dens
  have hAsym : IsSymmetricTupleSet A := mem_symmetricSubsets.mp (Finset.mem_filter.mp hA).1
  have hBsym : IsSymmetricTupleSet B := mem_symmetricSubsets.mp (Finset.mem_filter.mp hB).1
  let H₀ := blowupGraph A
  let G₀ := blowupGraph B
  let H := simpleGraphExtend (intervalEmb l hl) U H₀
  let G := simpleGraphExtend (intervalEmb l hl) U G₀
  have hsub₀ : H₀ ≤ G₀ := fun u v huv ↦ by
    rw [blowupGraph_adj_of_sym hAsym] at huv
    rw [blowupGraph_adj_of_sym hBsym]
    exact ⟨huv.1, hsub huv.2⟩
  have hsubHG : H ≤ G := fun x y hxy ↦ by
    rw [simpleGraphExtend_adj] at hxy ⊢
    exact hxy.elim Or.inl fun ⟨a, b, ha, hb, hab⟩ ↦ Or.inr ⟨a, b, ha, hb, hsub₀ hab⟩
  let T : Finset (Fin (m * 2)) :=
    (S ×ˢ (Finset.univ : Finset (Fin 2))).map finProdFinEquiv.toEmbedding
  have hmemT : ∀ a : Fin (m * 2), a ∈ T ↔ (finProdFinEquiv.symm a).1 ∈ S := fun a ↦ by
    simp only [T, Finset.mem_map, Finset.mem_product, Finset.mem_univ, and_true,
      Equiv.toEmbedding_apply]
    exact ⟨fun ⟨⟨_, _⟩, hx, hEq⟩ ↦ hEq ▸ by simpa using hx,
      fun ha ↦ ⟨finProdFinEquiv.symm a, ha, finProdFinEquiv.apply_symm_apply a⟩⟩
  have hdiff₀ : ∀ a b : Fin (m * 2),
      (G₀.Adj a b ∧ ¬ H₀.Adj a b) ↔ (a ≠ b ∧ a ∈ T ∧ b ∈ T) := fun a b ↦ by
    rw [blowupGraph_adj_of_sym hBsym, blowupGraph_adj_of_sym hAsym, hmemT, hmemT]
    constructor
    · rintro ⟨⟨hab, hBmem⟩, hnotA⟩
      have hpi : ![(finProdFinEquiv.symm a).1, (finProdFinEquiv.symm b).1] ∈
          Fintype.piFinset (fun _ : Fin 2 ↦ S) :=
        hdiff ▸ Finset.mem_sdiff.mpr ⟨hBmem, fun hAm ↦ hnotA ⟨hab, hAm⟩⟩
      rw [Fintype.mem_piFinset] at hpi
      exact ⟨hab, hpi 0, hpi 1⟩
    · rintro ⟨hab, haS, hbS⟩
      have hpi : ![(finProdFinEquiv.symm a).1, (finProdFinEquiv.symm b).1] ∈ B \ A := by
        rw [hdiff, Fintype.mem_piFinset]; intro k; fin_cases k <;> assumption
      rcases Finset.mem_sdiff.mp hpi with ⟨hBm, hAm⟩
      exact ⟨⟨hab, hBm⟩, fun ⟨_, hA'⟩ ↦ hAm hA'⟩
  have hdiffHG : ∀ x y : Fin n,
      (G.Adj x y ∧ ¬ H.Adj x y) ↔
        (x ≠ y ∧ x ∈ T.map (intervalEmb l hl) ∧ y ∈ T.map (intervalEmb l hl)) := fun x y ↦ by
    simp only [H, G, simpleGraphExtend_adj, not_or, Finset.mem_map]
    constructor
    · rintro ⟨hGxy, hnotU, hnotH⟩
      rcases hGxy.resolve_left hnotU with ⟨a, b, rfl, rfl, hGab⟩
      rcases (hdiff₀ a b).mp ⟨hGab, fun hHab ↦ hnotH ⟨a, b, rfl, rfl, hHab⟩⟩ with ⟨hab, haT, hbT⟩
      exact ⟨fun hEq ↦ hab ((intervalEmb l hl).injective hEq), ⟨a, haT, rfl⟩, ⟨b, hbT, rfl⟩⟩
    · rintro ⟨hxy, ⟨a, haT, rfl⟩, ⟨b, hbT, rfl⟩⟩
      rcases (hdiff₀ a b).mpr ⟨fun hEq ↦ hxy (congrArg _ hEq), haT, hbT⟩ with ⟨hGab, hnotHab⟩
      have hnotU : ¬ U.Adj (intervalEmb l hl a) (intervalEmb l hl b) := fun hUab ↦
        hU _ _ hUab ⟨by rw [intervalFinset_def]; exact Finset.mem_map_of_mem _ (Finset.mem_univ a),
          by rw [intervalFinset_def]; exact Finset.mem_map_of_mem _ (Finset.mem_univ b)⟩
      refine ⟨Or.inr ⟨a, b, rfl, rfl, hGab⟩, hnotU, ?_⟩
      rintro ⟨a', b', ha', hb', hHa'b'⟩
      rw [(intervalEmb l hl).injective ha', (intervalEmb l hl).injective hb'] at hHa'b'
      exact hnotHab hHa'b'
  have hneHG : H ≠ G := by
    rcases nonempty_of_ne_of_subset_of_sdiff_eq_piFinset (by omega) hne hsub hdiff with ⟨x₀, hx₀⟩
    let a : Fin (m * 2) := finProdFinEquiv (x₀, 0)
    let b : Fin (m * 2) := finProdFinEquiv (x₀, 1)
    have hab : a ≠ b := fun h ↦
      (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.snd (finProdFinEquiv.injective h))
    have hpair := (hdiffHG (intervalEmb l hl a) (intervalEmb l hl b)).mpr
      ⟨fun h ↦ hab ((intervalEmb l hl).injective h),
       Finset.mem_map_of_mem _ ((hmemT a).mpr (by simpa [a] using hx₀)),
       Finset.mem_map_of_mem _ ((hmemT b).mpr (by simpa [b] using hx₀))⟩
    intro hEq
    rw [hEq] at hpair
    exact hpair.2 hpair.1
  exact ⟨H, hExt H₀ (Finset.mem_filter.mp hA).2, G, hExt G₀ (Finset.mem_filter.mp hB).2,
    (isCliqueDifferencePair_iff H G).mpr ⟨hneHG, hsubHG, T.map (intervalEmb l hl), hdiffHG⟩⟩

/-- Non-universality remark for Theorem 1.11(iii): for every `d ≥ 2` and `m : ℕ`, the family
`𝒜m = {S^d : S ⊆ [m], S ≠ ∅}` contains no power-difference pair. -/
theorem no_powerDifferencePair_in_pure_powers {d m : ℕ} (hd : 2 ≤ d) :
    let 𝒜m : Finset (Finset (Fin d → Fin m)) :=
      (Finset.univ.filter Finset.Nonempty).image fun S : Finset (Fin m) ↦
        Fintype.piFinset (fun _ : Fin d ↦ S)
    ∀ A ∈ 𝒜m, ∀ B ∈ 𝒜m, A ≠ B → A ⊆ B →
      ¬ ∃ S : Finset (Fin m), B \ A = Fintype.piFinset (fun _ : Fin d ↦ S) := by
  intro 𝒜m A hA B hB hne hsub ⟨S, hdiff⟩
  rcases Finset.mem_image.mp hA with ⟨X, hX, rfl⟩
  rcases Finset.mem_image.mp hB with ⟨Y, hY, rfl⟩
  have hXY : X ⊆ Y := fun x hx ↦
    Fintype.mem_piFinset.mp (hsub (Fintype.mem_piFinset.mpr fun _ ↦ hx)) ⟨0, by omega⟩
  have hnotYX : ¬ Y ⊆ X := fun hYX ↦ hne (by rw [Finset.Subset.antisymm hXY hYX])
  rcases Finset.not_subset.mp hnotYX with ⟨y, hyY, hyX⟩
  rcases (Finset.mem_filter.mp hX).2 with ⟨x, hxX⟩
  let u : Fin d → Fin m := fun k ↦ if k.1 = 0 then x else y
  have huY : u ∈ Fintype.piFinset (fun _ : Fin d ↦ Y) :=
    Fintype.mem_piFinset.mpr fun k ↦ by dsimp [u]; split_ifs; exacts [hXY hxX, hyY]
  have huX : u ∉ Fintype.piFinset (fun _ : Fin d ↦ X) := fun hu ↦
    hyX (by simpa [u] using Fintype.mem_piFinset.mp hu ⟨1, hd⟩)
  have hxS : x ∈ S := by
    have h0 := Fintype.mem_piFinset.mp (hdiff ▸ Finset.mem_sdiff.mpr ⟨huY, huX⟩) ⟨0, by omega⟩
    simpa [u] using h0
  have hconstDiff : (fun _ : Fin d ↦ x) ∈
      Fintype.piFinset (fun _ : Fin d ↦ Y) \ Fintype.piFinset (fun _ : Fin d ↦ X) :=
    hdiff.symm ▸ Fintype.mem_piFinset.mpr fun _ ↦ hxS
  exact (Finset.mem_sdiff.mp hconstDiff).2 (Fintype.mem_piFinset.mpr fun _ ↦ hxX)

end CliqueAndNonUniversality

end Papers.arxiv_2408_06812
