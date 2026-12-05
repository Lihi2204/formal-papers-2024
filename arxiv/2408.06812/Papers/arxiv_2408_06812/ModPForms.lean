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

public import Mathlib.Data.Nat.Prime.Defs
public import Papers.arxiv_2408_06812.ModPDefs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2408_06812.Covering
import Papers.arxiv_2408_06812.Equivalences
import Papers.arxiv_2408_06812.ModPPrep

/-!
# Mod-`p` Quasirandomness Reduction and Density Increment

Formalizes Proposition 3.4 (`three_properties`), Proposition 3.5 (`density_increment`), and
Theorem 1.12 (`powerDifferenceConjecture_iff_quasirandomModPStmt` and
`no_remarkable_mod_p_forms_reduction`) from Section 1.2 and Section 3.3 of Thomas Karam's
*Three Applications of Coverings to Difference Patterns* (`arXiv:2408.06812`). All results are
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_06812.card_blockCollection_containing_eq`
* `Papers.arxiv_2408_06812.three_properties`
* `Papers.arxiv_2408_06812.density_increment`
* `Papers.arxiv_2408_06812.blockEmbed_sdiff_piFinset`
* `Papers.arxiv_2408_06812.powerDifferenceConjecture_iff_quasirandomModPStmt`
* `Papers.arxiv_2408_06812.no_remarkable_mod_p_forms_reduction`
-/

public section

namespace Papers.arxiv_2408_06812

open Combinatorics

/-! ### Section 1: Exterior-set equivalences and block-collection counting -/

section ExteriorHelpers

/-- Equivalence between subsets of `α` disjoint from `S` and subsets of `{u : α // u ∉ S}`. -/
private def disjointSubtypeEquivFinset {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) :
    {U : Finset α // Disjoint U S} ≃ Finset {u : α // u ∉ S} where
  toFun U := Finset.univ.filter fun x ↦ x.1 ∈ U.1
  invFun B := ⟨B.map (Function.Embedding.subtype _), by
    rw [Finset.disjoint_left]
    intro u hu
    rcases Finset.mem_map.mp hu with ⟨x, _, rfl⟩
    exact x.2⟩
  left_inv U := Subtype.ext <| by
    ext u
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hu
      exact ⟨⟨u, Finset.disjoint_left.mp U.2 hu⟩, hu, rfl⟩
  right_inv B := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨y, hy, hEq⟩
      exact Subtype.ext hEq ▸ hy
    · intro hx
      exact ⟨x, hx, rfl⟩

/-- Decomposition of `Finset α` into subsets disjoint from `S` and subsets inside `S`. -/
private def splitDisjointEquiv {α : Type*} [DecidableEq α] (S : Finset α) :
    Finset α ≃ {U : Finset α // Disjoint U S} × Finset {u : α // u ∈ S} where
  toFun A := (⟨A \ S, Finset.sdiff_disjoint⟩, Finset.univ.filter fun x ↦ x.1 ∈ A)
  invFun p := p.1.1 ∪ p.2.map (Function.Embedding.subtype _)
  left_inv A := by
    ext u
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_map, Finset.mem_filter,
      Finset.mem_univ, true_and, Function.Embedding.coe_subtype]
    constructor
    · rintro (⟨huA, _⟩ | ⟨x, hx, rfl⟩) <;> assumption
    · intro huA
      by_cases huS : u ∈ S
      · exact Or.inr ⟨⟨u, huS⟩, huA, rfl⟩
      · exact Or.inl ⟨huA, huS⟩
  right_inv := fun ⟨⟨U, hU⟩, B⟩ ↦ Prod.ext
    (Subtype.ext <| by
      ext u
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_map,
        Function.Embedding.coe_subtype]
      constructor
      · rintro ⟨huU | ⟨x, _, rfl⟩, huS⟩
        · exact huU
        · exact absurd x.2 huS
      · intro huU
        exact ⟨Or.inl huU, Finset.disjoint_left.mp hU huU⟩)
    (by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map,
        Function.Embedding.coe_subtype]
      constructor
      · rintro (hxU | ⟨y, hy, hEq⟩)
        · exact absurd x.2 (Finset.disjoint_left.mp hU hxU)
        · exact Subtype.ext hEq ▸ hy
      · intro hx
        exact Or.inr ⟨x, hx, rfl⟩)

private lemma card_disjointSubtype {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) :
    Fintype.card {U : Finset α // Disjoint U S} = 2 ^ (Fintype.card α - S.card) := by
  rw [Fintype.card_congr (disjointSubtypeEquivFinset S), Fintype.card_finset,
    Fintype.card_subtype_compl]
  congr 2
  exact Fintype.card_coe S

private lemma uniformProb_sigma_eq_avg {t : ℕ} {α : Fin t → Type*}
    [∀ i, Fintype (α i)] {K : ℕ} (ht : 0 < t) (hK : 0 < K)
    (hcard : ∀ i, Fintype.card (α i) = K) (P : (Σ i, α i) → Prop) [DecidablePred P] :
    uniformProb P =
      (∑ i : Fin t, uniformProb (fun x : α i ↦ P ⟨i, x⟩)) / (t : ℝ) := by
  have hcardSig : (Fintype.card (Σ i, α i) : ℝ) = (t : ℝ) * (K : ℝ) := by
    have hNat : Fintype.card (Σ i, α i) = t * K := by
      rw [Fintype.card_sigma]
      simp [hcard]
    exact_mod_cast hNat
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK)
  have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ht)
  rw [uniformProb_def, uniformAvg_def, hcardSig]
  simp only [uniformProb_def, uniformAvg_def, hcard]
  rw [Fintype.sum_sigma, ← Finset.sum_div, div_div, mul_comm (K : ℝ)]

private lemma abs_uniformProb_sigma_sub_le {t : ℕ} {α : Fin t → Type*}
    [∀ i, Fintype (α i)] {K : ℕ} (ht : 0 < t) (hK : 0 < K)
    (hcard : ∀ i, Fintype.card (α i) = K) (P : (Σ i, α i) → Prop) [DecidablePred P] (c B : ℝ)
    (hbound : ∀ i : Fin t, |uniformProb (fun x : α i ↦ P ⟨i, x⟩) - c| ≤ B) :
    |uniformProb P - c| ≤ B := by
  rw [uniformProb_sigma_eq_avg ht hK hcard P]
  have htPos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hsub : (∑ i : Fin t, uniformProb (fun x : α i ↦ P ⟨i, x⟩)) / (t : ℝ) - c =
      (∑ i : Fin t, (uniformProb (fun x : α i ↦ P ⟨i, x⟩) - c)) / (t : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, sub_div, mul_div_cancel_left₀ c htPos.ne']
  rw [hsub, abs_div, abs_of_pos htPos, div_le_iff₀ htPos]
  calc |∑ i : Fin t, (uniformProb (fun x : α i ↦ P ⟨i, x⟩) - c)|
      ≤ ∑ i : Fin t, |uniformProb (fun x : α i ↦ P ⟨i, x⟩) - c| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin t, B := Finset.sum_le_sum fun i _ ↦ hbound i
    _ = B * (t : ℝ) := by simp [mul_comm]

private lemma uniformProb_tensorFormEval_disjoint_eq_of_zero {p d n : ℕ}
    (a : Fin n → ZMod p) (S : Finset (Fin d → Fin n))
    (hzero : ∀ u ∈ S, tensorFormCoeff a u = 0) (y : ZMod p) :
    uniformProb (fun U : {U : Finset (Fin d → Fin n) // Disjoint U S} ↦
      tensorFormEval a U.1 = y) =
      uniformProb (fun A : Finset (Fin d → Fin n) ↦ tensorFormEval a A = y) := by
  let eqv := splitDisjointEquiv S
  let R := Finset {u : Fin d → Fin n // u ∈ S}
  have heval : ∀ A : Finset (Fin d → Fin n),
      tensorFormEval a A = tensorFormEval a (eqv A).1.1 := by
    intro A
    have hsplit : A = (A \ S) ∪ (A ∩ S) := (Finset.sdiff_union_inter A S).symm
    have hdisj : Disjoint (A \ S) (A ∩ S) :=
      Finset.disjoint_of_subset_right Finset.inter_subset_right Finset.sdiff_disjoint
    have h0 : tensorFormEval a (A ∩ S) = 0 := by
      rw [tensorFormEval_def]
      exact Finset.sum_eq_zero fun u hu ↦ hzero u (Finset.mem_inter.mp hu).2
    calc tensorFormEval a A
        = tensorFormEval a ((A \ S) ∪ (A ∩ S)) := by rw [← hsplit]
      _ = tensorFormEval a (A \ S) + tensorFormEval a (A ∩ S) :=
          tensorFormEval_union_disjoint a hdisj
      _ = tensorFormEval a (eqv A).1.1 := by rw [h0, add_zero]; rfl
  have hsum : ∑ A : Finset (Fin d → Fin n), (if tensorFormEval a A = y then (1 : ℝ) else 0) =
      (∑ U : {U : Finset (Fin d → Fin n) // Disjoint U S},
        if tensorFormEval a U.1 = y then (1 : ℝ) else 0) * (Fintype.card R : ℝ) := by
    rw [Fintype.sum_equiv eqv
      (fun A ↦ if tensorFormEval a A = y then (1 : ℝ) else 0)
      (fun q ↦ if tensorFormEval a q.1.1 = y then (1 : ℝ) else 0)
      (fun A ↦ by rw [heval A])]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ U : {U : Finset (Fin d → Fin n) // Disjoint U S},
        (∑ _B : R, if tensorFormEval a U.1 = y then (1 : ℝ) else 0) =
          (if tensorFormEval a U.1 = y then (1 : ℝ) else 0) * (Fintype.card R : ℝ) := fun U ↦ by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    rw [Finset.sum_congr rfl fun U _ ↦ hinner U, ← Finset.sum_mul]
  have hcard : (Fintype.card (Finset (Fin d → Fin n)) : ℝ) =
      (Fintype.card {U : Finset (Fin d → Fin n) // Disjoint U S} : ℝ) * (Fintype.card R : ℝ) := by
    exact_mod_cast (Fintype.card_congr eqv).trans (Fintype.card_prod _ _)
  rw [uniformProb_def, uniformProb_def, uniformAvg_def, uniformAvg_def, hsum, hcard]
  exact (mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)).symm

private lemma uniformProb_tensorFormEval_disjoint_eq_finset {p d n : ℕ}
    (a : Fin n → ZMod p) (S : Finset (Fin d → Fin n)) (y : ZMod p) :
    uniformProb (fun U : {U : Finset (Fin d → Fin n) // Disjoint U S} ↦
      tensorFormEval a U.1 = y) =
      uniformProb (fun B : Finset {u : Fin d → Fin n // u ∉ S} ↦
        ∑ x ∈ B, tensorFormCoeff a x.1 = y) := by
  let eqv := disjointSubtypeEquivFinset S
  have heval : ∀ B : Finset {u : Fin d → Fin n // u ∉ S},
      tensorFormEval a (eqv.symm B).1 = ∑ x ∈ B, tensorFormCoeff a x.1 := by
    intro B
    rw [tensorFormEval_def]
    change ∑ u ∈ B.map (Function.Embedding.subtype _), tensorFormCoeff a u = _
    rw [Finset.sum_map]
    rfl
  rw [uniformProb_def, uniformProb_def, uniformAvg_def, uniformAvg_def,
    Fintype.card_congr eqv]
  congr 1
  exact (Fintype.sum_equiv eqv.symm
    (fun B ↦ if ∑ x ∈ B, tensorFormCoeff a x.1 = y then (1 : ℝ) else 0)
    (fun U ↦ if tensorFormEval a U.1 = y then (1 : ℝ) else 0)
    (fun B ↦ by rw [heval B])).symm

/-- For each `A ⊆ [n]^d`, the number of block collections `𝒞(X_i, U)` containing `A` equals the
number of indices `i : Fin t` for which `A` is constant on the product blocks of `X_i`. -/
lemma card_blockCollection_containing_eq {d n m t : ℕ}
    (X : Fin t → Fin m → Finset (Fin n)) (A : Finset (Fin d → Fin n)) :
    ((Finset.univ : Finset (Σ i : Fin t,
      {U : Finset (Fin d → Fin n) //
        Disjoint U (Fintype.piFinset (fun _ : Fin d ↦ blockUnion (X i)))})).filter
      fun q ↦ A ∈ blockCollection (X q.1) q.2.1).card =
      (Finset.univ.filter fun i : Fin t ↦ IsConstOnBlocks (X i) A).card := by
  refine Finset.card_bij (fun q _ ↦ q.1) ?_ ?_ ?_
  · intro q hq
    have hmem : A ∈ blockCollection (X q.1) q.2.1 := (Finset.mem_filter.mp hq).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((mem_blockCollection _ _ _).mp hmem).1⟩
  · intro q₁ hq₁ q₂ hq₂ hEq
    have h1 := ((mem_blockCollection _ _ _).mp (Finset.mem_filter.mp hq₁).2).2
    have h2 := ((mem_blockCollection _ _ _).mp (Finset.mem_filter.mp hq₂).2).2
    rcases q₁ with ⟨i₁, ⟨U₁, hU₁⟩⟩
    rcases q₂ with ⟨i₂, ⟨U₂, hU₂⟩⟩
    dsimp at hEq h1 h2
    subst hEq
    have hUeq : U₁ = U₂ := h1.symm.trans h2
    subst hUeq
    rfl
  · intro i hi
    have hconst : IsConstOnBlocks (X i) A := (Finset.mem_filter.mp hi).2
    let U : {U : Finset (Fin d → Fin n) //
      Disjoint U (Fintype.piFinset (fun _ : Fin d ↦ blockUnion (X i)))} :=
      ⟨A \ Fintype.piFinset (fun _ : Fin d ↦ blockUnion (X i)), Finset.sdiff_disjoint⟩
    refine ⟨⟨i, U⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    exact (mem_blockCollection _ _ _).mpr ⟨hconst, rfl⟩

end ExteriorHelpers

/-! ### Section 2: Proposition 3.4 (`three_properties`) -/

section Proposition34

/-- Variance bound for `N(A) = #{i : IsConstOnBlocks (X i) A}` over `t` pairwise disjoint
block-families of uniform block size `σ ≤ p`. -/
private lemma variance_bound_isConstOnBlocks {d n m t σ p : ℕ} {ε : ℝ}
    (hd : 1 ≤ d) (hσ : σ ≤ p) (hε : 0 < ε)
    (X : Fin t → Fin m → Finset (Fin n))
    (hdisj : Pairwise fun u v : Fin t × Fin m ↦ Disjoint (X u.1 u.2) (X v.1 v.2))
    (hcard : ∀ i j, (X i j).card = σ)
    (ht : ε⁻¹ * (2 : ℝ) ^ ((p * m) ^ d) ≤ (t : ℝ)) :
    uniformVar (fun A : Finset (Fin d → Fin n) ↦
      ∑ i : Fin t, if IsConstOnBlocks (X i) A then (1 : ℝ) else 0) ≤
      ε * (uniformAvg (fun A : Finset (Fin d → Fin n) ↦
        ∑ i : Fin t, if IsConstOnBlocks (X i) A then (1 : ℝ) else 0)) ^ 2 := by
  let eBlock : (i : Fin t) → (j : Fin m) → Fin σ ≃ X i j :=
    fun i j ↦ ((X i j).equivFinOfCardEq (hcard i j)).symm
  let coordEmb : Fin t → (Fin m × Fin σ ↪ Fin n) := fun i ↦
    ⟨fun q ↦ (eBlock i q.1 q.2).1, by
      rintro ⟨j₁, r₁⟩ ⟨j₂, r₂⟩ hEq
      dsimp only at hEq
      have hj : j₁ = j₂ := by
        by_contra hne
        have hd' : Disjoint (X i j₁) (X i j₂) :=
          hdisj (show (i, j₁) ≠ (i, j₂) by intro h; exact hne (congrArg Prod.snd h))
        exact Finset.disjoint_left.mp hd' (eBlock i j₁ r₁).2 (hEq ▸ (eBlock i j₂ r₂).2)
      subst hj
      have hr : r₁ = r₂ := (eBlock i j₁).injective (Subtype.ext hEq)
      subst hr
      rfl⟩
  let tupleEmb : Fin t → ((Fin d → Fin m × Fin σ) ↪ (Fin d → Fin n)) := fun i ↦
    ⟨fun w k ↦ coordEmb i (w k), fun w₁ w₂ hEq ↦
      funext fun k ↦ (coordEmb i).injective (congrFun hEq k)⟩
  have htupleDisj : Pairwise fun i₁ i₂ ↦
      Disjoint (Finset.univ.map (tupleEmb i₁)) (Finset.univ.map (tupleEmb i₂)) := by
    intro i₁ i₂ hne
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    rcases Finset.mem_map.mp hu₁ with ⟨w₁, _, rfl⟩
    rcases Finset.mem_map.mp hu₂ with ⟨w₂, _, hEq⟩
    let k0 : Fin d := ⟨0, hd⟩
    have hkEq : (eBlock i₂ (w₂ k0).1 (w₂ k0).2).1 = (eBlock i₁ (w₁ k0).1 (w₁ k0).2).1 :=
      congrFun hEq k0
    have hd' : Disjoint (X i₁ (w₁ k0).1) (X i₂ (w₂ k0).1) :=
      hdisj (show (i₁, (w₁ k0).1) ≠ (i₂, (w₂ k0).1) by intro h; exact hne (congrArg Prod.fst h))
    exact Finset.disjoint_left.mp hd' (eBlock i₁ (w₁ k0).1 (w₁ k0).2).2
      (hkEq ▸ (eBlock i₂ (w₂ k0).1 (w₂ k0).2).2)
  let P : Finset (Fin d → Fin m × Fin σ) → Prop := fun B ↦
    ∀ (j : Fin d → Fin m) (r₁ r₂ : Fin d → Fin σ),
      (fun k ↦ (j k, r₁ k)) ∈ B ↔ (fun k ↦ (j k, r₂ k)) ∈ B
  have hPiff : ∀ (i : Fin t) (A : Finset (Fin d → Fin n)),
      IsConstOnBlocks (X i) A ↔ P (windowRestrictGen (tupleEmb i) A) := by
    intro i A
    rw [isConstOnBlocks_def]
    constructor
    · intro hconst j r₁ r₂
      rw [mem_windowRestrictGen, mem_windowRestrictGen]
      exact hconst j _ _ (fun k ↦ (eBlock i (j k) (r₁ k)).2) (fun k ↦ (eBlock i (j k) (r₂ k)).2)
    · intro hP j u v hu hv
      let r₁ : Fin d → Fin σ := fun k ↦ (eBlock i (j k)).symm ⟨u k, hu k⟩
      let r₂ : Fin d → Fin σ := fun k ↦ (eBlock i (j k)).symm ⟨v k, hv k⟩
      have huEq : tupleEmb i (fun k ↦ (j k, r₁ k)) = u := funext fun k ↦ by
        change (eBlock i (j k) ((eBlock i (j k)).symm ⟨u k, hu k⟩)).1 = u k
        simp
      have hvEq : tupleEmb i (fun k ↦ (j k, r₂ k)) = v := funext fun k ↦ by
        change (eBlock i (j k) ((eBlock i (j k)).symm ⟨v k, hv k⟩)).1 = v k
        simp
      have hiff := hP j r₁ r₂
      rw [mem_windowRestrictGen, mem_windowRestrictGen, huEq, hvEq] at hiff
      exact hiff
  have hfunEq : (fun A : Finset (Fin d → Fin n) ↦
      ∑ i : Fin t, if IsConstOnBlocks (X i) A then (1 : ℝ) else 0) =
      windowCountGen tupleEmb P := by
    ext A
    rw [windowCountGen_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [hPiff i A]
  rw [hfunEq]
  have hPempty : P ∅ := fun _ _ _ ↦ by simp
  have hcardFilt : 1 ≤ (Finset.univ.filter P).card :=
    Finset.card_pos.mpr ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPempty⟩⟩
  have hcardDom : Fintype.card (Finset (Fin d → Fin m × Fin σ)) ≤ 2 ^ ((p * m) ^ d) := by
    rw [Fintype.card_finset, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_fin]
    have hmul : m * σ ≤ p * m := by
      rw [mul_comm m σ]
      exact Nat.mul_le_mul_right m hσ
    exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_left hmul d)
  have hpGe : ((2 : ℝ) ^ ((p * m) ^ d))⁻¹ ≤ uniformProb P := by
    rw [uniformProb_eq_card_div, inv_le_iff_one_le_mul₀ (by positivity)]
    have h1 : (1 : ℝ) ≤ ((Finset.univ.filter P).card : ℝ) := by exact_mod_cast hcardFilt
    have h2 : (Fintype.card (Finset (Fin d → Fin m × Fin σ)) : ℝ) ≤ (2 : ℝ) ^ ((p * m) ^ d) := by
      exact_mod_cast hcardDom
    have hpos : (0 : ℝ) < (Fintype.card (Finset (Fin d → Fin m × Fin σ)) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    rw [div_mul_eq_mul_div, one_le_div hpos]
    calc (Fintype.card (Finset (Fin d → Fin m × Fin σ)) : ℝ)
        ≤ (2 : ℝ) ^ ((p * m) ^ d) := h2
      _ = 1 * (2 : ℝ) ^ ((p * m) ^ d) := (one_mul _).symm
      _ ≤ ((Finset.univ.filter P).card : ℝ) * (2 : ℝ) ^ ((p * m) ^ d) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
  have hpPos : 0 < uniformProb P := lt_of_lt_of_le (by positivity) hpGe
  have hinvLe : (uniformProb P)⁻¹ ≤ (2 : ℝ) ^ ((p * m) ^ d) := by
    calc (uniformProb P)⁻¹ ≤ (((2 : ℝ) ^ ((p * m) ^ d))⁻¹)⁻¹ :=
          inv_anti₀ (by positivity) hpGe
      _ = (2 : ℝ) ^ ((p * m) ^ d) := inv_inv _
  have ht' : ε⁻¹ * (uniformProb P)⁻¹ ≤ (t : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left hinvLe (inv_nonneg.mpr hε.le)) ht
  exact variance_bound_disjoint_windows tupleEmb htupleDisj P hpPos hε ht'

private lemma card_blockUnion_eq {n m σ : ℕ} {X : Fin m → Finset (Fin n)}
    (hdisj : Pairwise fun j₁ j₂ ↦ Disjoint (X j₁) (X j₂)) (hcard : ∀ j, (X j).card = σ) :
    (blockUnion X).card = m * σ := by
  rw [blockUnion_def, Finset.card_biUnion fun j₁ _ j₂ _ hne ↦ hdisj hne]
  simp [hcard]

/-- Proposition 3.4 (`main.tex:455-469`): for any prime `p`, `d, m ≥ 1`, and `ε, η > 0`, for all
sufficiently large `n` and every mod-`p` linear form `a : Fin n → ZMod p`, there exists a family
of `t ≥ n / (p * m) - 2` pairwise disjoint `m`-tuples of equal-sized zero-sum blocks `X i j`
(`1 ≤ σ ≤ p`) simultaneously satisfying the constancy, distribution-approximation, and
variance-bound properties. -/
theorem three_properties {d m p : ℕ} {ε η : ℝ}
    (hd : 1 ≤ d) (hm : 1 ≤ m) (hε : 0 < ε) (hη : 0 < η) (hp : Nat.Prime p) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ a : Fin n → ZMod p,
        ∃ (t σ : ℕ) (X : Fin t → Fin m → Finset (Fin n)),
          1 ≤ t ∧
          (n : ℝ) / ((p : ℝ) * (m : ℝ)) - 2 ≤ (t : ℝ) ∧
          1 ≤ σ ∧ σ ≤ p ∧
          (Pairwise fun u v : Fin t × Fin m ↦ Disjoint (X u.1 u.2) (X v.1 v.2)) ∧
          (∀ i j, (X i j).card = σ) ∧
          (∀ i j, linearFormEval a (X i j) = 0) ∧
          (∀ (i : Fin t) (U : Finset (Fin d → Fin n)),
            Disjoint U (Fintype.piFinset (fun _ : Fin d ↦ blockUnion (X i))) →
            ∀ A ∈ blockCollection (X i) U, tensorFormEval a A = tensorFormEval a U) ∧
          (∀ y : ZMod p,
            |uniformProb (fun q : Σ i : Fin t,
                {U : Finset (Fin d → Fin n) //
                  Disjoint U (Fintype.piFinset (fun _ : Fin d ↦ blockUnion (X i)))} ↦
                tensorFormEval a q.2.1 = y) -
              uniformProb (fun A : Finset (Fin d → Fin n) ↦ tensorFormEval a A = y)| ≤ η) ∧
          uniformVar (fun A : Finset (Fin d → Fin n) ↦
            ∑ i : Fin t, if IsConstOnBlocks (X i) A then (1 : ℝ) else 0) ≤
            ε * (uniformAvg (fun A : Finset (Fin d → Fin n) ↦
              ∑ i : Fin t, if IsConstOnBlocks (X i) A then (1 : ℝ) else 0)) ^ 2 := by
  have hp2 : 2 ≤ p := hp.two_le
  have hpPos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨K_var, hK_var⟩ := exists_nat_ge (ε⁻¹ * (2 : ℝ) ^ ((p * m) ^ d))
  set q : ℝ := 1 - ((p : ℝ) ^ 2)⁻¹
  have hqNonneg : 0 ≤ q := by
    simp only [q]
    have h1 : ((p : ℝ) ^ 2)⁻¹ ≤ 1 := by
      rw [inv_le_one₀ (by positivity)]
      have hp2R : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
      nlinarith
    linarith
  have hqLt : q < 1 := by
    simp only [q]
    have : (0 : ℝ) < ((p : ℝ) ^ 2)⁻¹ := by positivity
    linarith
  obtain ⟨K_unif, hK_unif⟩ := exists_pow_lt_of_lt_one (div_pos hη (by positivity : (0 : ℝ) < 2 * p))
    hqLt
  have hK_unif_bound : (p : ℝ) * q ^ K_unif ≤ η / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hK_unif.le hpPos.le
    have heq : (p : ℝ) * (η / (2 * (p : ℝ))) = η / 2 := by field_simp [hpPos.ne']
    linarith
  refine ⟨max (p * m * (K_var + 3)) (2 * (K_unif + p * m + 1)), fun n hn a ↦ ?_⟩
  have hnVar : p * m * (K_var + 3) ≤ n := le_trans (le_max_left _ _) hn
  have hnUnif : 2 * (K_unif + p * m + 1) ≤ n := le_trans (le_max_right _ _) hn
  have hpmPos : (0 : ℝ) < (p : ℝ) * (m : ℝ) := by positivity
  have hnDiv : (K_var : ℝ) + 3 ≤ (n : ℝ) / ((p : ℝ) * (m : ℝ)) := by
    rw [le_div_iff₀ hpmPos]
    have hcast : ((p : ℝ) * (m : ℝ)) * ((K_var : ℝ) + 3) ≤ (n : ℝ) := by
      exact_mod_cast hnVar
    linarith
  by_cases hsupp : (linearFormSupport a).card ≤ n / 2
  · -- Case 1: small support `|Z(φ)| ≤ n / 2`, take singleton blocks in `Z(φ)ᶜ` (`σ = 1`)
    let Zc : Finset (Fin n) := Finset.univ \ linearFormSupport a
    have hZc_card : n - n / 2 ≤ Zc.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      omega
    let t : ℕ := Zc.card / m
    have htLower : (n : ℝ) / ((p : ℝ) * (m : ℝ)) - 2 ≤ (t : ℝ) := by
      have hZc_le : Zc.card ≤ m * t + (m - 1) := by
        have hdm : m * t + Zc.card % m = Zc.card := Nat.div_add_mod Zc.card m
        have hmod : Zc.card % m ≤ m - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt _ (by omega))
        omega
      have hn_le_2Zc : n ≤ 2 * Zc.card := by omega
      have hn_le_pm : n ≤ p * m * (t + 2) := by
        have h0 : 2 * Zc.card ≤ 2 * m * t + 2 * (m - 1) := by
          have : 2 * (m * t + (m - 1)) = 2 * m * t + 2 * (m - 1) := by ring
          omega
        have h1 : 2 * m * t ≤ p * m * t :=
          Nat.mul_le_mul_right t (Nat.mul_le_mul_right m hp2)
        have h2 : 2 * (m - 1) ≤ 2 * (p * m) := by
          have : m - 1 ≤ p * m := le_trans (Nat.sub_le m 1) (Nat.le_mul_of_pos_left m hp.pos)
          omega
        have h3 : p * m * (t + 2) = p * m * t + 2 * (p * m) := by ring
        omega
      have hnR : (n : ℝ) ≤ ((p : ℝ) * (m : ℝ)) * ((t : ℝ) + 2) := by exact_mod_cast hn_le_pm
      have hdiv : (n : ℝ) / ((p : ℝ) * (m : ℝ)) ≤ (t : ℝ) + 2 :=
        (div_le_iff₀ hpmPos).mpr (by linarith)
      linarith
    have ht1 : 1 ≤ t := by
      have h1 : (1 : ℝ) ≤ (t : ℝ) := by
        have hK0 : (0 : ℝ) ≤ (K_var : ℝ) := Nat.cast_nonneg _
        linarith
      exact_mod_cast h1
    have htVar : ε⁻¹ * (2 : ℝ) ^ ((p * m) ^ d) ≤ (t : ℝ) := by linarith
    have htm_le : t * m ≤ Zc.card := Nat.div_mul_le_self Zc.card m
    rcases Finset.exists_subset_card_eq htm_le with ⟨S, hSsub, hScard⟩
    let eS : Fin (t * m) ≃ S := (S.equivFinOfCardEq hScard).symm
    let X : Fin t → Fin m → Finset (Fin n) := fun i j ↦ {(eS (finProdFinEquiv (i, j))).1}
    have hXdisj : Pairwise fun u v : Fin t × Fin m ↦ Disjoint (X u.1 u.2) (X v.1 v.2) := by
      intro u v huv
      rw [Finset.disjoint_singleton]
      intro hEq
      exact huv (finProdFinEquiv.injective (eS.injective (Subtype.ext hEq)))
    have hXcard : ∀ i j, (X i j).card = 1 := fun _ _ ↦ Finset.card_singleton _
    have hXaZero : ∀ i j z, z ∈ X i j → a z = 0 := by
      intro i j z hz
      rw [Finset.mem_singleton] at hz
      subst hz
      have hmemZc : (eS (finProdFinEquiv (i, j))).1 ∈ Zc := hSsub (eS _).2
      have hnotSupp : (eS (finProdFinEquiv (i, j))).1 ∉ linearFormSupport a :=
        (Finset.mem_sdiff.mp hmemZc).2
      by_contra hne
      exact hnotSupp ((mem_linearFormSupport a _).mpr hne)
    have hXzero : ∀ i j, linearFormEval a (X i j) = 0 := fun i j ↦ by
      rw [linearFormEval_def, Finset.sum_singleton]
      exact hXaZero i j _ (Finset.mem_singleton_self _)
    refine ⟨t, 1, X, ht1, htLower, le_refl 1, hp.one_le, hXdisj, hXcard, hXzero, ?_, ?_, ?_⟩
    · intro i U hU A hA
      have hdisj_i : Pairwise fun j₁ j₂ ↦ Disjoint (X i j₁) (X i j₂) := fun j₁ j₂ hne ↦
        hXdisj (show (i, j₁) ≠ (i, j₂) by intro h; exact hne (congrArg Prod.snd h))
      have hne_i : ∀ j, (X i j).Nonempty := fun j ↦ Finset.singleton_nonempty _
      rw [blockCollection_eq_image hdisj_i hne_i hU, Finset.mem_image] at hA
      rcases hA with ⟨B, _, rfl⟩
      exact tensorFormEval_blockEmbed hd a hdisj_i (hXzero i) hU B
    · intro y
      have hcardFiber : ∀ i : Fin t,
          Fintype.card {U : Finset (Fin d → Fin n) //
            Disjoint U (Fintype.piFinset (fun _ : Fin d ↦ blockUnion (X i)))} =
            2 ^ (n ^ d - m ^ d) := by
        intro i
        have hdisj_i : Pairwise fun j₁ j₂ ↦ Disjoint (X i j₁) (X i j₂) := fun j₁ j₂ hne ↦
          hXdisj (show (i, j₁) ≠ (i, j₂) by intro h; exact hne (congrArg Prod.snd h))
        rw [card_disjointSubtype, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
          Fintype.card_piFinset_const, card_blockUnion_eq hdisj_i (hXcard i), mul_one]
      have hprobEq : ∀ i : Fin t,
          uniformProb (fun U : {U : Finset (Fin d → Fin n) //
              Disjoint U (Fintype.piFinset (fun _ : Fin d ↦ blockUnion (X i)))} ↦
            tensorFormEval a U.1 = y) =
            uniformProb (fun A : Finset (Fin d → Fin n) ↦ tensorFormEval a A = y) := by
        intro i
        refine uniformProb_tensorFormEval_disjoint_eq_of_zero a _ (fun u hu ↦ ?_) y
        rw [Fintype.mem_piFinset] at hu
        rcases (mem_blockUnion (X i) (u ⟨0, hd⟩)).mp (hu ⟨0, hd⟩) with ⟨j, hj⟩
        rw [tensorFormCoeff_def]
        exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hd⟩) (hXaZero i j _ hj)
      have h0 := abs_uniformProb_sigma_sub_le (Nat.pos_of_ne_zero (by omega))
        (by positivity : 0 < 2 ^ (n ^ d - m ^ d)) hcardFiber
        (fun q ↦ tensorFormEval a q.2.1 = y)
        (uniformProb (fun A : Finset (Fin d → Fin n) ↦ tensorFormEval a A = y)) 0
        (fun i ↦ by rw [hprobEq i, sub_self, abs_zero])
      exact le_trans h0 hη.le
    · exact variance_bound_isConstOnBlocks hd hp.one_le hε X hXdisj hXcard htVar
  · -- Case 2: large support `n / 2 < |Z(φ)|`, apply EGZ block grid (`σ = p`)
    push Not at hsupp
    rcases exists_block_grid_egz hp hm a with ⟨t, X, htLower, hXdisj, hXcard, hXzero⟩
    have ht1 : 1 ≤ t := by
      have h1 : (1 : ℝ) ≤ (t : ℝ) := by
        have hK0 : (0 : ℝ) ≤ (K_var : ℝ) := Nat.cast_nonneg _
        linarith
      exact_mod_cast h1
    have htVar : ε⁻¹ * (2 : ℝ) ^ ((p * m) ^ d) ≤ (t : ℝ) := by linarith
    refine ⟨t, p, X, ht1, htLower, hp.one_le, le_refl p, hXdisj, hXcard, hXzero, ?_, ?_, ?_⟩
    · intro i U hU A hA
      have hdisj_i : Pairwise fun j₁ j₂ ↦ Disjoint (X i j₁) (X i j₂) := fun j₁ j₂ hne ↦
        hXdisj (show (i, j₁) ≠ (i, j₂) by intro h; exact hne (congrArg Prod.snd h))
      have hne_i : ∀ j, (X i j).Nonempty := fun j ↦
        Finset.card_pos.mp (by rw [hXcard i j]; exact hp.pos)
      rw [blockCollection_eq_image hdisj_i hne_i hU, Finset.mem_image] at hA
      rcases hA with ⟨B, _, rfl⟩
      exact tensorFormEval_blockEmbed hd a hdisj_i (hXzero i) hU B
    · intro y
      have hcardFiber : ∀ i : Fin t,
          Fintype.card {U : Finset (Fin d → Fin n) //
            Disjoint U (Fintype.piFinset (fun _ : Fin d ↦ blockUnion (X i)))} =
            2 ^ (n ^ d - (m * p) ^ d) := by
        intro i
        have hdisj_i : Pairwise fun j₁ j₂ ↦ Disjoint (X i j₁) (X i j₂) := fun j₁ j₂ hne ↦
          hXdisj (show (i, j₁) ≠ (i, j₂) by intro h; exact hne (congrArg Prod.snd h))
        rw [card_disjointSubtype, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
          Fintype.card_piFinset_const, card_blockUnion_eq hdisj_i (hXcard i)]
      have hfiberBound : ∀ i : Fin t,
          |uniformProb (fun U : {U : Finset (Fin d → Fin n) //
              Disjoint U (Fintype.piFinset (fun _ : Fin d ↦ blockUnion (X i)))} ↦
            tensorFormEval a U.1 = y) - (1 : ℝ) / (p : ℝ)| ≤ η / 2 := by
        intro i
        let Ti := Fintype.piFinset (fun _ : Fin d ↦ blockUnion (X i))
        rw [uniformProb_tensorFormEval_disjoint_eq_finset a Ti y]
        have hf := linearForm_approx_uniform_fintype hp
          (fun x : {u : Fin d → Fin n // u ∉ Ti} ↦ tensorFormCoeff a x.1) y
        let Si := linearFormSupport a \ blockUnion (X i)
        have hdisj_i : Pairwise fun j₁ j₂ ↦ Disjoint (X i j₁) (X i j₂) := fun j₁ j₂ hne ↦
          hXdisj (show (i, j₁) ≠ (i, j₂) by intro h; exact hne (congrArg Prod.snd h))
        have hSi_card : K_unif ≤ Si.card := by
          have hbu : (blockUnion (X i)).card = m * p := card_blockUnion_eq hdisj_i (hXcard i)
          have hsdiff : (linearFormSupport a).card - (blockUnion (X i)).card ≤ Si.card :=
            Finset.le_card_sdiff (blockUnion (X i)) (linearFormSupport a)
          have hmp : m * p = p * m := mul_comm m p
          omega
        have hsuppGe : Si.card ≤ (Finset.univ.filter fun x : {u : Fin d → Fin n // u ∉ Ti} ↦
            tensorFormCoeff a x.1 ≠ 0).card := by
          rw [← Finset.card_attach (s := Si)]
          refine Finset.card_le_card_of_injOn
            (fun z : {z : Fin n // z ∈ Si} ↦
              ⟨fun _ : Fin d ↦ z.1, fun hmem ↦
                (Finset.mem_sdiff.mp z.2).2 (Fintype.mem_piFinset.mp hmem ⟨0, hd⟩)⟩) ?_ ?_
          · intro z _
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [tensorFormCoeff_def, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            exact pow_ne_zero d ((mem_linearFormSupport a z.1).mp (Finset.mem_sdiff.mp z.2).1)
          · intro z₁ _ z₂ _ hEq
            exact Subtype.ext (congrFun (congrArg Subtype.val hEq) ⟨0, hd⟩)
        exact le_trans hf (le_trans
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one hqNonneg hqLt.le (le_trans hSi_card hsuppGe)) hpPos.le)
          hK_unif_bound)
      have havgBound := abs_uniformProb_sigma_sub_le (Nat.pos_of_ne_zero (by omega))
        (by positivity : 0 < 2 ^ (n ^ d - (m * p) ^ d)) hcardFiber
        (fun q ↦ tensorFormEval a q.2.1 = y) ((1 : ℝ) / (p : ℝ)) (η / 2) hfiberBound
      have hglobalBound :
          |uniformProb (fun A : Finset (Fin d → Fin n) ↦ tensorFormEval a A = y) -
            (1 : ℝ) / (p : ℝ)| ≤ η / 2 := by
        have hf := linearForm_approx_uniform_fintype hp (tensorFormCoeff a (d := d)) y
        have hK_le : K_unif ≤ (linearFormSupport a).card := by omega
        have hsuppGe : (linearFormSupport a).card ≤
            (Finset.univ.filter fun u : Fin d → Fin n ↦ tensorFormCoeff a u ≠ 0).card := by
          refine Finset.card_le_card_of_injOn (fun z ↦ (fun _ : Fin d ↦ z)) ?_ ?_
          · intro z hz
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [tensorFormCoeff_def, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            exact pow_ne_zero d ((mem_linearFormSupport a z).mp hz)
          · intro z₁ _ z₂ _ hEq
            exact congrFun hEq ⟨0, hd⟩
        have hEqProb : uniformProb (fun A : Finset (Fin d → Fin n) ↦ tensorFormEval a A = y) =
            uniformProb (fun A : Finset (Fin d → Fin n) ↦
              ∑ u ∈ A, tensorFormCoeff a u = y) := by
          simp only [tensorFormEval_def]
        rw [hEqProb]
        exact le_trans hf (le_trans
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one hqNonneg hqLt.le (le_trans hK_le hsuppGe)) hpPos.le)
          hK_unif_bound)
      calc |uniformProb (fun q : Σ i : Fin t,
              {U : Finset (Fin d → Fin n) //
                Disjoint U (Fintype.piFinset (fun _ : Fin d ↦ blockUnion (X i)))} ↦
              tensorFormEval a q.2.1 = y) -
            uniformProb (fun A : Finset (Fin d → Fin n) ↦ tensorFormEval a A = y)|
          = |(uniformProb (fun q : Σ i : Fin t,
                {U : Finset (Fin d → Fin n) //
                  Disjoint U (Fintype.piFinset (fun _ : Fin d ↦ blockUnion (X i)))} ↦
                tensorFormEval a q.2.1 = y) - (1 : ℝ) / (p : ℝ)) -
              (uniformProb (fun A : Finset (Fin d → Fin n) ↦ tensorFormEval a A = y) -
                (1 : ℝ) / (p : ℝ))| := by ring_nf
        _ ≤ |uniformProb (fun q : Σ i : Fin t,
                {U : Finset (Fin d → Fin n) //
                  Disjoint U (Fintype.piFinset (fun _ : Fin d ↦ blockUnion (X i)))} ↦
                tensorFormEval a q.2.1 = y) - (1 : ℝ) / (p : ℝ)| +
              |uniformProb (fun A : Finset (Fin d → Fin n) ↦ tensorFormEval a A = y) -
                (1 : ℝ) / (p : ℝ)| := abs_sub _ _
        _ ≤ η / 2 + η / 2 := add_le_add havgBound hglobalBound
        _ = η := by ring
    · exact variance_bound_isConstOnBlocks hd (le_refl p) hε X hXdisj hXcard htVar

end Proposition34

/-! ### Section 3: Proposition 3.5 (`density_increment`) -/

section Proposition35

private lemma sum_subsetProb_eq_one {α β : Type*} [Fintype β] [DecidableEq β]
    {𝒜 : Finset α} (h𝒜 : 𝒜.Nonempty) (f : α → β) :
    ∑ y : β, subsetProb 𝒜 (fun A ↦ f A = y) = 1 := by
  simp only [subsetProb_def, ← Finset.sum_div]
  have hsum : ∑ y : β, ((𝒜.filter fun A ↦ f A = y).card : ℝ) = (𝒜.card : ℝ) := by
    have hNat : ∑ y : β, (𝒜.filter fun A ↦ f A = y).card = 𝒜.card := by
      rw [← Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
    exact_mod_cast hNat
  rw [hsum, div_self (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr h𝒜))]

private lemma sum_uniformProb_eq_one {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [DecidableEq β] (f : α → β) :
    ∑ y : β, uniformProb (fun A : α ↦ f A = y) = 1 := by
  simp only [uniformProb_eq_card_div, ← Finset.sum_div]
  have hsum : ∑ y : β, ((Finset.univ.filter fun A : α ↦ f A = y).card : ℝ) =
      (Fintype.card α : ℝ) := by
    have hNat : ∑ y : β, (Finset.univ.filter fun A : α ↦ f A = y).card = Fintype.card α := by
      rw [← Finset.card_univ (α := α),
        ← Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ)
          (fun _ _ ↦ Finset.mem_univ _)]
    exact_mod_cast hNat
  rw [hsum, div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

private lemma exists_biased_value {p : ℕ} [NeZero p] (hp : Nat.Prime p) {η : ℝ} (hη0 : 0 < η)
    (pA pU : ZMod p → ℝ)
    (hpA_nonneg : ∀ y, 0 ≤ pA y) (hpA_le1 : ∀ y, pA y ≤ 1)
    (hpA_sum : ∑ y : ZMod p, pA y = 1) (hpU_sum : ∑ y : ZMod p, pU y = 1)
    (y₀ : ZMod p) (hbias : η ≤ |pA y₀ - pU y₀|) :
    ∃ y₁ : ZMod p, (1 + η) * pU y₁ + η ^ 2 / (p : ℝ) ≤ pA y₁ := by
  have hpPos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp1R : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
  rcases le_abs.mp hbias with hpos | hneg
  · refine ⟨y₀, ?_⟩
    have h1sub : η ≤ 1 - pU y₀ := by linarith only [hpos, hpA_le1 y₀]
    have hdiv : η ^ 2 / (p : ℝ) ≤ η ^ 2 := div_le_self (sq_nonneg η) hp1R
    nlinarith only [hpos, h1sub, hdiv, hη0]
  · let T : Finset (ZMod p) := Finset.univ.erase y₀
    have hTcard : T.card = p - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ y₀), Finset.card_univ, ZMod.card]
    have hp2 : 2 ≤ p := hp.two_le
    have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
    have hTcardLe : (T.card : ℝ) ≤ (p : ℝ) := by
      rw [hTcard]
      exact_mod_cast Nat.sub_le p 1
    have hpU0 : η ≤ pU y₀ := by linarith only [hneg, hpA_nonneg y₀]
    have hsumA : ∑ y ∈ T, pA y = 1 - pA y₀ := by
      have h := Finset.add_sum_erase Finset.univ pA (Finset.mem_univ y₀)
      linarith only [h, hpA_sum]
    have hsumU : ∑ y ∈ T, pU y = 1 - pU y₀ := by
      have h := Finset.add_sum_erase Finset.univ pU (Finset.mem_univ y₀)
      linarith only [h, hpU_sum]
    have hsumDiff : η ^ 2 ≤ ∑ y ∈ T, (pA y - (1 + η) * pU y) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsumA, hsumU]
      nlinarith only [hneg, hpU0, hη0]
    by_contra hnone
    push Not at hnone
    have hlt : ∑ y ∈ T, (pA y - (1 + η) * pU y) < ∑ _y ∈ T, η ^ 2 / (p : ℝ) :=
      Finset.sum_lt_sum_of_nonempty hTne fun y _ ↦ by linarith only [hnone y]
    have hsum4 : ∑ _y ∈ T, η ^ 2 / (p : ℝ) = (T.card : ℝ) * (η ^ 2 / (p : ℝ)) := by simp
    have hle : (T.card : ℝ) * (η ^ 2 / (p : ℝ)) ≤ η ^ 2 := by
      calc (T.card : ℝ) * (η ^ 2 / (p : ℝ))
          ≤ (p : ℝ) * (η ^ 2 / (p : ℝ)) :=
            mul_le_mul_of_nonneg_right hTcardLe (div_nonneg (sq_nonneg η) hpPos.le)
        _ = η ^ 2 := mul_div_cancel₀ _ hpPos.ne'
    linarith only [hsumDiff, hlt, hsum4, hle]

/-- Proposition 3.5 (`main.tex:487-496`): if a family `𝒜 ⊆ 𝒫([n]^d)` of density at least `δ` is
not `η`-quasirandom with respect to a mod-`p` tensor linear form `Φ`, then `𝒜` has density at
least `δ * (1 + η / 3)` on some zero-sum product-block collection `𝒞(X, U)`. -/
theorem density_increment {d m p : ℕ} {δ η : ℝ}
    (hd : 1 ≤ d) (hm : 1 ≤ m) (hδ : 0 < δ) (hη0 : 0 < η) (hη1 : η ≤ 1) (hp : Nat.Prime p) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ 𝒜 : Finset (Finset (Fin d → Fin n)),
        δ * (Fintype.card (Finset (Fin d → Fin n)) : ℝ) ≤ (𝒜.card : ℝ) →
        ∀ (a : Fin n → ZMod p) (y : ZMod p),
          η ≤ |subsetProb 𝒜 (fun A ↦ tensorFormEval a A = y) -
                uniformProb (fun A : Finset (Fin d → Fin n) ↦ tensorFormEval a A = y)| →
          ∃ (X : Fin m → Finset (Fin n)) (U : Finset (Fin d → Fin n)),
            (Pairwise fun j₁ j₂ ↦ Disjoint (X j₁) (X j₂)) ∧
            (∀ j, (X j).Nonempty) ∧
            (∀ j, linearFormEval a (X j) = 0) ∧
            Disjoint U (Fintype.piFinset (fun _ : Fin d ↦ blockUnion X)) ∧
            δ * (1 + η / 3) * ((blockCollection X U).card : ℝ) ≤
              ((𝒜 ∩ blockCollection X U).card : ℝ) := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp2 : 2 ≤ p := hp.two_le
  have hpPos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  set α : ℝ := η ^ 2 / (4 * (p : ℝ))
  have hα : 0 < α := by positivity
  set ε₁ : ℝ := min (δ * α / 2) (α / 2)
  have hε₁ : 0 < ε₁ := lt_min (by positivity) (by positivity)
  have hε₁_le1 : ε₁ ≤ δ * α / 2 := min_le_left _ _
  have hε₁_le2 : ε₁ ≤ α / 2 := min_le_right _ _
  have hα_lt1 : α < 1 := by
    have hp2R : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    have hηsq : η ^ 2 ≤ 1 := by nlinarith only [hη0, hη1]
    simp only [α]
    rw [div_lt_one (by positivity)]
    linarith only [hp2R, hηsq]
  have hε₁_lt1 : ε₁ < 1 := by linarith only [hε₁_le2, hα_lt1, hα]
  obtain ⟨N, hN⟩ := three_properties (d := d) (m := m) (p := p) hd hm (pow_pos hε₁ 3) hα hp
  refine ⟨N, fun n hn 𝒜 h𝒜 a y₀ hbias ↦ ?_⟩
  let Ω := Finset (Fin d → Fin n)
  have hΩpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  set δ' : ℝ := (𝒜.card : ℝ) / (Fintype.card Ω : ℝ)
  have hδ_le : δ ≤ δ' := (le_div_iff₀ hΩpos).mpr h𝒜
  have hδ'Pos : 0 < δ' := lt_of_lt_of_le hδ hδ_le
  have h𝒜ne : 𝒜.Nonempty := by
    have hpos : (0 : ℝ) < (𝒜.card : ℝ) := lt_of_lt_of_le (mul_pos hδ hΩpos) h𝒜
    exact Finset.card_pos.mp (by exact_mod_cast hpos)
  let pA : ZMod p → ℝ := fun y ↦ subsetProb 𝒜 (fun A ↦ tensorFormEval a A = y)
  let pU : ZMod p → ℝ := fun y ↦ uniformProb (fun A : Ω ↦ tensorFormEval a A = y)
  have h4α : 4 * α = η ^ 2 / (p : ℝ) := by simp only [α]; field_simp [hpPos.ne']
  obtain ⟨y₁, hy₁_raw⟩ := exists_biased_value hp hη0 pA pU
    (fun _ ↦ subsetProb_nonneg _ _) (fun _ ↦ subsetProb_le_one _ _)
    (sum_subsetProb_eq_one h𝒜ne (tensorFormEval a))
    (sum_uniformProb_eq_one (tensorFormEval a)) y₀ hbias
  have hy₁ : (1 + η) * pU y₁ + 4 * α ≤ pA y₁ := by linarith only [hy₁_raw, h4α]
  rcases hN n hn a with
    ⟨t, σ, X, ht1, _, hσ1, _, hXdisj, hXcard, hXzero, hProp1, hProp2, hProp3⟩
  have hXdisj_i : ∀ i : Fin t, Pairwise fun j₁ j₂ ↦ Disjoint (X i j₁) (X i j₂) := fun i j₁ j₂ hne ↦
    hXdisj (show (i, j₁) ≠ (i, j₂) by intro h; exact hne (congrArg Prod.snd h))
  have hXne_i : ∀ (i : Fin t) (j : Fin m), (X i j).Nonempty := fun i j ↦
    Finset.card_pos.mp (by rw [hXcard i j]; omega)
  let N_fn : Ω → ℝ := fun A ↦ ∑ i : Fin t, if IsConstOnBlocks (X i) A then (1 : ℝ) else 0
  let μ : ℝ := uniformAvg N_fn
  let Q := Σ i : Fin t,
    {U : Finset (Fin d → Fin n) //
      Disjoint U (Fintype.piFinset (fun _ : Fin d ↦ blockUnion (X i)))}
  have hQne : Nonempty Q := ⟨⟨⟨0, by omega⟩, ⟨∅, Finset.disjoint_empty_left _⟩⟩⟩
  have hQpos : (0 : ℝ) < (Fintype.card Q : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hdc : ∀ S : Finset Ω,
      ∑ A ∈ S, N_fn A = ∑ q : Q, ((S ∩ blockCollection (X q.1) q.2.1).card : ℝ) := by
    intro S
    have hpt : ∀ A : Ω,
        N_fn A = ∑ q : Q, if A ∈ blockCollection (X q.1) q.2.1 then (1 : ℝ) else 0 := by
      intro A
      simp only [N_fn, Finset.sum_boole]
      exact_mod_cast (card_blockCollection_containing_eq X A).symm
    calc ∑ A ∈ S, N_fn A
        = ∑ A ∈ S, ∑ q : Q, (if A ∈ blockCollection (X q.1) q.2.1 then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun A _ ↦ hpt A
      _ = ∑ q : Q, ∑ A ∈ S, (if A ∈ blockCollection (X q.1) q.2.1 then (1 : ℝ) else 0) :=
          Finset.sum_comm
      _ = ∑ q : Q, ((S ∩ blockCollection (X q.1) q.2.1).card : ℝ) :=
          Finset.sum_congr rfl fun q _ ↦ by
            rw [Finset.sum_boole, Finset.filter_mem_eq_inter]
  have hdc_all : ∑ A : Ω, N_fn A = (Fintype.card Q : ℝ) * ((2 ^ (m ^ d) : ℕ) : ℝ) := by
    have h := hdc Finset.univ
    simp only [Finset.univ_inter] at h
    rw [h]
    have hcard_q : ∀ q : Q, (blockCollection (X q.1) q.2.1).card = 2 ^ (m ^ d) := fun q ↦
      card_blockCollection (hXdisj_i q.1) (hXne_i q.1) q.2.2
    simp [hcard_q]
  have h2powPos : (0 : ℝ) < ((2 ^ (m ^ d) : ℕ) : ℝ) := by positivity
  have hμ_pos : 0 < μ := by
    simp only [μ, uniformAvg_def, hdc_all]
    positivity
  have hcheb : uniformProb (fun A : Ω ↦ ε₁ * μ ≤ |N_fn A - μ|) ≤ ε₁ := by
    calc uniformProb (fun A : Ω ↦ ε₁ * μ ≤ |N_fn A - μ|)
        ≤ uniformVar N_fn / (ε₁ * μ) ^ 2 := chebyshev_uniformProb_le N_fn (mul_pos hε₁ hμ_pos)
      _ ≤ (ε₁ ^ 3 * μ ^ 2) / (ε₁ * μ) ^ 2 := div_le_div_of_nonneg_right hProp3 (sq_nonneg _)
      _ = ε₁ := by field_simp [hε₁.ne', hμ_pos.ne']
  let Good : Ω → Prop := fun A ↦ (1 - ε₁) * μ ≤ N_fn A
  have hbad : uniformProb (fun A : Ω ↦ ¬ Good A) ≤ ε₁ := by
    refine le_trans ?_ hcheb
    rw [uniformProb_def, uniformProb_def]
    refine uniformAvg_mono fun A ↦ ?_
    by_cases hG : Good A
    · simp only [hG, not_true_eq_false, ↓reduceIte]; split_ifs <;> norm_num
    · have hlt : N_fn A < (1 - ε₁) * μ := lt_of_not_ge hG
      have habs : ε₁ * μ ≤ |N_fn A - μ| := by
        rw [abs_of_neg (by nlinarith only [hlt, hε₁, hμ_pos])]
        nlinarith only [hlt]
      simp [hG, habs]
  let 𝒜₁ : Finset Ω := 𝒜.filter fun A ↦ tensorFormEval a A = y₁
  have h𝒜₁_card : (𝒜₁.card : ℝ) = δ' * pA y₁ * (Fintype.card Ω : ℝ) := by
    have h𝒜pos : (𝒜.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr h𝒜ne)
    simp only [δ', pA, subsetProb_def, 𝒜₁]
    field_simp [hΩpos.ne', h𝒜pos]
    congr 2
  have hgood_card : (δ' * pA y₁ - ε₁) * (Fintype.card Ω : ℝ) ≤ ((𝒜₁.filter Good).card : ℝ) := by
    have hcard_eq : (𝒜₁.filter Good).card + (𝒜₁.filter fun A ↦ ¬ Good A).card = 𝒜₁.card := by
      rw [← Finset.card_union_of_disjoint
        (Finset.disjoint_filter.mpr fun _ _ hp' hnp' ↦ hnp' hp')]
      congr 1; ext A; by_cases hA : Good A <;> simp [hA]
    have hsplit : 𝒜₁.card ≤ (𝒜₁.filter Good).card +
        (Finset.univ.filter fun A : Ω ↦ ¬ Good A).card := by
      rw [← hcard_eq]
      exact Nat.add_le_add_left (Finset.card_le_card fun A hA ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ A, (Finset.mem_filter.mp hA).2⟩) _
    have hsplit_R : (𝒜₁.card : ℝ) ≤ ((𝒜₁.filter Good).card : ℝ) +
        ((Finset.univ.filter fun A : Ω ↦ ¬ Good A).card : ℝ) := by exact_mod_cast hsplit
    have hbad_card : ((Finset.univ.filter fun A : Ω ↦ ¬ Good A).card : ℝ) ≤
        ε₁ * (Fintype.card Ω : ℝ) := by
      rwa [uniformProb_eq_card_div, div_le_iff₀ hΩpos] at hbad
    linarith only [h𝒜₁_card, hsplit_R, hbad_card]
  have hcoeff_ineq : δ' * (pA y₁ - α) ≤ (δ' * pA y₁ - ε₁) * (1 - ε₁) := by
    have hpA_le1 : pA y₁ ≤ 1 := subsetProb_le_one _ _
    have h1 : δ' * pA y₁ ≤ δ' := by nlinarith only [hpA_le1, hδ'Pos]
    have h2 : ε₁ * (δ' * pA y₁) ≤ δ' * (α / 2) := by nlinarith only [h1, hε₁_le2, hε₁, hδ'Pos]
    have h3 : ε₁ ≤ δ' * (α / 2) := by nlinarith only [hε₁_le1, hδ_le, hα]
    nlinarith only [h2, h3, hε₁]
  have hsum_lower :
      δ' * (pA y₁ - α) * ((Fintype.card Q : ℝ) * ((2 ^ (m ^ d) : ℕ) : ℝ)) ≤
        ∑ A ∈ 𝒜₁, N_fn A := by
    have hμ_sum : (Fintype.card Ω : ℝ) * μ =
        (Fintype.card Q : ℝ) * ((2 ^ (m ^ d) : ℕ) : ℝ) := by
      rw [← hdc_all, show μ = uniformAvg N_fn from rfl, uniformAvg_def]
      field_simp [hΩpos.ne']
    calc δ' * (pA y₁ - α) * ((Fintype.card Q : ℝ) * ((2 ^ (m ^ d) : ℕ) : ℝ))
        ≤ (δ' * pA y₁ - ε₁) * (1 - ε₁) * ((Fintype.card Q : ℝ) * ((2 ^ (m ^ d) : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hcoeff_ineq (by positivity)
      _ = (δ' * pA y₁ - ε₁) * (Fintype.card Ω : ℝ) * ((1 - ε₁) * μ) := by rw [← hμ_sum]; ring
      _ ≤ ((𝒜₁.filter Good).card : ℝ) * ((1 - ε₁) * μ) :=
          mul_le_mul_of_nonneg_right hgood_card (mul_nonneg (by linarith only [hε₁_lt1]) hμ_pos.le)
      _ = ∑ _A ∈ 𝒜₁.filter Good, ((1 - ε₁) * μ) := by simp
      _ ≤ ∑ A ∈ 𝒜₁.filter Good, N_fn A :=
          Finset.sum_le_sum fun A hA ↦ (Finset.mem_filter.mp hA).2
      _ ≤ ∑ A ∈ 𝒜₁, N_fn A :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun A _ _ ↦
            Finset.sum_nonneg fun i _ ↦ by split_ifs <;> norm_num
  let S₁ : Finset Q := Finset.univ.filter fun q : Q ↦ tensorFormEval a q.2.1 = y₁
  have hsum_S1 : ∑ A ∈ 𝒜₁, N_fn A =
      ∑ q ∈ S₁, ((𝒜 ∩ blockCollection (X q.1) q.2.1).card : ℝ) := by
    rw [hdc 𝒜₁]
    have hzero_out : ∀ q ∈ (Finset.univ : Finset Q), q ∉ S₁ →
        ((𝒜₁ ∩ blockCollection (X q.1) q.2.1).card : ℝ) = 0 := by
      intro q _ hqNot
      have hne : tensorFormEval a q.2.1 ≠ y₁ := by simpa [S₁] using hqNot
      have hempty : 𝒜₁ ∩ blockCollection (X q.1) q.2.1 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro A hA
        rcases Finset.mem_inter.mp hA with ⟨hA1, hAbc⟩
        have hAy : tensorFormEval a A = y₁ := (Finset.mem_filter.mp hA1).2
        have hAU : tensorFormEval a A = tensorFormEval a q.2.1 := hProp1 q.1 q.2.1 q.2.2 A hAbc
        exact hne (hAU.symm.trans hAy)
      simp [hempty]
    rw [← Finset.sum_subset (Finset.subset_univ S₁) hzero_out]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hqy : tensorFormEval a q.2.1 = y₁ := (Finset.mem_filter.mp hq).2
    congr 2
    ext A
    simp only [Finset.mem_inter, 𝒜₁, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hA, _⟩, hAbc⟩
      exact ⟨hA, hAbc⟩
    · rintro ⟨hA, hAbc⟩
      exact ⟨⟨hA, (hProp1 q.1 q.2.1 q.2.2 A hAbc).trans hqy⟩, hAbc⟩
  have hpU_nonneg : 0 ≤ pU y₁ := uniformProb_nonneg _
  have hnum_ge : (1 + η) * (pU y₁ + α) ≤ pA y₁ - α := by nlinarith only [hy₁, hη1, hα]
  have hnum_pos : 0 < pA y₁ - α := by nlinarith only [hy₁, hη0, hpU_nonneg, hα]
  have hS1_ne : S₁.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h0 : ∑ q ∈ S₁, ((𝒜 ∩ blockCollection (X q.1) q.2.1).card : ℝ) = 0 := by simp [hempty]
    have hpos : 0 < δ' * (pA y₁ - α) * ((Fintype.card Q : ℝ) * ((2 ^ (m ^ d) : ℕ) : ℝ)) := by
      positivity
    linarith only [hsum_lower, hsum_S1, h0, hpos]
  have hS1_card : (S₁.card : ℝ) ≤ (pU y₁ + α) * (Fintype.card Q : ℝ) := by
    have h2 := hProp2 y₁
    have hle : uniformProb (fun q : Q ↦ tensorFormEval a q.2.1 = y₁) ≤ pU y₁ + α :=
      by linarith only [(abs_le.mp h2).2]
    have hprobEq : uniformProb (fun q : Q ↦ tensorFormEval a q.2.1 = y₁) =
        (S₁.card : ℝ) / (Fintype.card Q : ℝ) := by
      rw [uniformProb_eq_card_div]
    rw [hprobEq, div_le_iff₀ hQpos] at hle
    exact hle
  have hpigeon :
      ∑ q ∈ S₁, δ' * (1 + η) * ((blockCollection (X q.1) q.2.1).card : ℝ) ≤
        ∑ q ∈ S₁, ((𝒜 ∩ blockCollection (X q.1) q.2.1).card : ℝ) := by
    have hlhs : ∑ q ∈ S₁, δ' * (1 + η) * ((blockCollection (X q.1) q.2.1).card : ℝ) =
        δ' * (1 + η) * ((S₁.card : ℝ) * ((2 ^ (m ^ d) : ℕ) : ℝ)) := by
      have hcard_q : ∀ q : Q, (blockCollection (X q.1) q.2.1).card = 2 ^ (m ^ d) := fun q ↦
        card_blockCollection (hXdisj_i q.1) (hXne_i q.1) q.2.2
      simp only [hcard_q, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hlhs, ← hsum_S1]
    calc δ' * (1 + η) * ((S₁.card : ℝ) * ((2 ^ (m ^ d) : ℕ) : ℝ))
        ≤ δ' * (1 + η) * (((pU y₁ + α) * (Fintype.card Q : ℝ)) * ((2 ^ (m ^ d) : ℕ) : ℝ)) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hS1_card h2powPos.le) (by positivity)
      _ = δ' * ((1 + η) * (pU y₁ + α)) * ((Fintype.card Q : ℝ) * ((2 ^ (m ^ d) : ℕ) : ℝ)) := by
          ring
      _ ≤ δ' * (pA y₁ - α) * ((Fintype.card Q : ℝ) * ((2 ^ (m ^ d) : ℕ) : ℝ)) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hnum_ge hδ'Pos.le) (by positivity)
      _ ≤ ∑ A ∈ 𝒜₁, N_fn A := hsum_lower
  have hexQ : ∃ q ∈ S₁,
      δ' * (1 + η) * ((blockCollection (X q.1) q.2.1).card : ℝ) ≤
        ((𝒜 ∩ blockCollection (X q.1) q.2.1).card : ℝ) := by
    by_contra hnone
    push Not at hnone
    have hlt := Finset.sum_lt_sum_of_nonempty hS1_ne hnone
    linarith only [hpigeon, hlt]
  rcases hexQ with ⟨q, _, hqDens⟩
  refine ⟨X q.1, q.2.1, hXdisj_i q.1, hXne_i q.1, hXzero q.1, q.2.2, ?_⟩
  have hstep : δ * (1 + η / 3) ≤ δ' * (1 + η) := by nlinarith only [hδ_le, hδ, hη0]
  exact le_trans (mul_le_mul_of_nonneg_right hstep (Nat.cast_nonneg _)) hqDens

end Proposition35

/-! ### Section 4: Theorem 1.12 (`powerDifferenceConjecture_iff_quasirandomModPStmt`) -/

section Theorem112

/-- Block-inflation `blockEmbed X U` preserves inclusions and maps power differences `S^d` to
power differences `(⋃_{j ∈ S} X_j)^d`. -/
lemma blockEmbed_sdiff_piFinset {d n m : ℕ} {X : Fin m → Finset (Fin n)}
    (hdisj : Pairwise fun j₁ j₂ ↦ Disjoint (X j₁) (X j₂))
    {U : Finset (Fin d → Fin n)}
    (hU : Disjoint U (Fintype.piFinset (fun _ : Fin d ↦ blockUnion X)))
    {A B : Finset (Fin d → Fin m)} (hAB : A ⊆ B) {S : Finset (Fin m)}
    (hdiff : B \ A = Fintype.piFinset (fun _ : Fin d ↦ S)) :
    blockEmbed X U A ⊆ blockEmbed X U B ∧
    blockEmbed X U B \ blockEmbed X U A =
      Fintype.piFinset (fun _ : Fin d ↦ S.biUnion X) := by
  constructor
  · intro u hu
    rw [mem_blockEmbed] at hu ⊢
    rcases hu with huU | ⟨j, hjA, huj⟩
    · exact Or.inl huU
    · exact Or.inr ⟨j, hAB hjA, huj⟩
  · ext u
    simp only [Finset.mem_sdiff, mem_blockEmbed, Fintype.mem_piFinset, Finset.mem_biUnion]
    constructor
    · rintro ⟨huU | ⟨j, hjB, huj⟩, huNotA⟩
      · exact absurd (Or.inl huU) huNotA
      · have hjNotA : j ∉ A := fun hjA ↦ huNotA (Or.inr ⟨j, hjA, huj⟩)
        have hjDiff : j ∈ B \ A := Finset.mem_sdiff.mpr ⟨hjB, hjNotA⟩
        rw [hdiff, Fintype.mem_piFinset] at hjDiff
        exact fun k ↦ ⟨j k, hjDiff k, huj k⟩
    · intro hu
      choose j hjS huj using hu
      have hjDiff : j ∈ B \ A := by
        rw [hdiff, Fintype.mem_piFinset]
        exact hjS
      rcases Finset.mem_sdiff.mp hjDiff with ⟨hjB, hjNotA⟩
      refine ⟨Or.inr ⟨j, hjB, huj⟩, ?_⟩
      rintro (huU | ⟨j', hj'A, huj'⟩)
      · exact Finset.disjoint_left.mp hU huU
          (Fintype.mem_piFinset.mpr fun k ↦ (mem_blockUnion X (u k)).mpr ⟨j k, huj k⟩)
      · have hjEq : j' = j := funext fun k ↦ by
          by_contra hne
          exact Finset.disjoint_left.mp (hdisj hne) (huj' k) (huj k)
        exact hjNotA (hjEq ▸ hj'A)

/-- Theorem 1.12 (power-difference form, `main.tex:271-274, 498-510`): for any prime `p` and
`η > 0`, the power difference conjecture is equivalent to its restriction `(S_{p, η})` to
`η`-quasirandom families with respect to mod-`p` tensor linear forms. -/
theorem powerDifferenceConjecture_iff_quasirandomModPStmt {p : ℕ} (hp : Nat.Prime p)
    {η : ℝ} (hη : 0 < η) :
    PowerDifferenceConjecture ↔ QuasirandomModPStmt p η := by
  rw [powerDifferenceConjecture_iff, quasirandomModPStmt_iff]
  constructor
  · intro hPDC d hd δ hδ _
    obtain ⟨N, hN⟩ := (powerDifferenceConjectureAt_iff d).mp (hPDC d hd) δ hδ
    exact ⟨N, fun n hn 𝒜 h𝒜 _ ↦ hN n hn 𝒜 h𝒜⟩
  · intro hQR d hd
    rw [powerDifferenceConjectureAt_iff]
    set η₀ : ℝ := min η 1
    have hη₀_pos : 0 < η₀ := lt_min hη zero_lt_one
    have hη₀_le1 : η₀ ≤ 1 := min_le_right _ _
    have hη₀_le : η₀ ≤ η := min_le_left _ _
    have hind : ∀ k : ℕ, ∀ δ : ℝ, 0 < δ → 1 < δ * (1 + η₀ / 3) ^ k →
        ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          ∀ 𝒜 : Finset (Finset (Fin d → Fin n)),
            δ * (Fintype.card (Finset (Fin d → Fin n)) : ℝ) ≤ (𝒜.card : ℝ) →
            ∃ A ∈ 𝒜, ∃ B ∈ 𝒜, A ≠ B ∧ A ⊆ B ∧
              ∃ S : Finset (Fin n), B \ A = Fintype.piFinset (fun _ : Fin d ↦ S) := by
      intro k
      induction k with
      | zero =>
        intro δ _ hgt
        simp only [pow_zero, mul_one] at hgt
        refine ⟨0, fun n _ 𝒜 h𝒜 ↦ ?_⟩
        exfalso
        have hle : (𝒜.card : ℝ) ≤ (Fintype.card (Finset (Fin d → Fin n)) : ℝ) := by
          exact_mod_cast Finset.card_le_univ 𝒜
        have hpos : (0 : ℝ) < (Fintype.card (Finset (Fin d → Fin n)) : ℝ) :=
          Nat.cast_pos.mpr Fintype.card_pos
        nlinarith
      | succ k ih =>
        intro δ hδ hgt
        by_cases hδ1 : δ ≤ 1
        · let δ' : ℝ := δ * (1 + η₀ / 3)
          have hδ'Pos : 0 < δ' := mul_pos hδ (by linarith)
          have hgt' : 1 < δ' * (1 + η₀ / 3) ^ k := by
            have heq : δ' * (1 + η₀ / 3) ^ k = δ * (1 + η₀ / 3) ^ (k + 1) := by
              simp only [δ', pow_succ']
              ring
            linarith
          obtain ⟨N_ih, hN_ih⟩ := ih δ' hδ'Pos hgt'
          let m : ℕ := max 1 N_ih
          have hm1 : 1 ≤ m := le_max_left _ _
          have hm_ih : N_ih ≤ m := le_max_right _ _
          obtain ⟨N_qr, hN_qr⟩ := hQR d hd δ hδ hδ1
          obtain ⟨N_inc, hN_inc⟩ := density_increment (d := d) (m := m) (p := p)
            hd hm1 hδ hη₀_pos hη₀_le1 hp
          refine ⟨max N_qr N_inc, fun n hn 𝒜 h𝒜 ↦ ?_⟩
          have hn_qr : N_qr ≤ n := le_trans (le_max_left _ _) hn
          have hn_inc : N_inc ≤ n := le_trans (le_max_right _ _) hn
          by_cases hq : ∀ (a : Fin n → ZMod p) (y : ZMod p),
              |subsetProb 𝒜 (fun A ↦ tensorFormEval a A = y) -
                uniformProb (fun A : Finset (Fin d → Fin n) ↦ tensorFormEval a A = y)| ≤ η₀
          · exact hN_qr n hn_qr 𝒜 h𝒜 fun a y ↦ le_trans (hq a y) hη₀_le
          · push Not at hq
            rcases hq with ⟨a, y, hlt⟩
            obtain ⟨X, U, hXdisj, hXne, _, hU, hdens⟩ :=
              hN_inc n hn_inc 𝒜 h𝒜 a y hlt.le
            let ℬ : Finset (Finset (Fin d → Fin m)) :=
              Finset.univ.filter fun B ↦ blockEmbed X U B ∈ 𝒜
            have hcardEq : ℬ.card = (𝒜 ∩ blockCollection X U).card := by
              have hImg : ℬ.image (blockEmbed X U) = 𝒜 ∩ blockCollection X U := by
                ext C
                simp only [Finset.mem_image, Finset.mem_inter, ℬ, Finset.mem_filter,
                  Finset.mem_univ, true_and, blockCollection_eq_image hXdisj hXne hU]
                constructor
                · rintro ⟨B, hBA, rfl⟩
                  exact ⟨hBA, B, rfl⟩
                · rintro ⟨hCA, B, rfl⟩
                  exact ⟨B, hCA, rfl⟩
              rw [← hImg, Finset.card_image_of_injective _ (blockEmbed_injective hXdisj hXne hU)]
            have hcardBC : (blockCollection X U).card =
                Fintype.card (Finset (Fin d → Fin m)) := by
              rw [card_blockCollection hXdisj hXne hU, Fintype.card_finset, Fintype.card_fun,
                Fintype.card_fin, Fintype.card_fin]
            have hℬdens : δ' * (Fintype.card (Finset (Fin d → Fin m)) : ℝ) ≤ (ℬ.card : ℝ) := by
              rw [hcardEq, ← hcardBC]
              exact hdens
            rcases hN_ih m hm_ih ℬ hℬdens with ⟨A, hAℬ, B, hBℬ, hne, hAB, S, hdiff⟩
            have hA𝒜 : blockEmbed X U A ∈ 𝒜 := (Finset.mem_filter.mp hAℬ).2
            have hB𝒜 : blockEmbed X U B ∈ 𝒜 := (Finset.mem_filter.mp hBℬ).2
            have hne' : blockEmbed X U A ≠ blockEmbed X U B :=
              fun hEq ↦ hne (blockEmbed_injective hXdisj hXne hU hEq)
            rcases blockEmbed_sdiff_piFinset hXdisj hU hAB hdiff with ⟨hAB', hdiff'⟩
            exact ⟨blockEmbed X U A, hA𝒜, blockEmbed X U B, hB𝒜, hne', hAB', S.biUnion X, hdiff'⟩
        · push Not at hδ1
          refine ⟨0, fun n _ 𝒜 h𝒜 ↦ ?_⟩
          exfalso
          have hle : (𝒜.card : ℝ) ≤ (Fintype.card (Finset (Fin d → Fin n)) : ℝ) := by
            exact_mod_cast Finset.card_le_univ 𝒜
          have hpos : (0 : ℝ) < (Fintype.card (Finset (Fin d → Fin n)) : ℝ) :=
            Nat.cast_pos.mpr Fintype.card_pos
          nlinarith
    intro δ hδ
    have hb_gt : (1 : ℝ) < 1 + η₀ / 3 := by linarith
    have hb_pos : (0 : ℝ) < 1 + η₀ / 3 := by linarith
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hδ (inv_lt_one_of_one_lt₀ hb_gt)
    have hgt : 1 < δ * (1 + η₀ / 3) ^ k := by
      have hpowPos : (0 : ℝ) < (1 + η₀ / 3) ^ k := pow_pos hb_pos k
      have hmul := mul_lt_mul_of_pos_right hk hpowPos
      rwa [inv_pow, inv_mul_cancel₀ hpowPos.ne'] at hmul
    exact hind k δ hδ hgt

/-- Theorem 1.12 (`no remarkable mod p forms reduction`, `main.tex:269-274, 504-506`): for any
prime `p` and `η > 0`, `PolynomialDifferenceConjecture` is equivalent to the mod-`p`
quasirandomness statement `(S_{p, η})`. -/
theorem no_remarkable_mod_p_forms_reduction {p : ℕ} (hp : Nat.Prime p) {η : ℝ} (hη : 0 < η) :
    PolynomialDifferenceConjecture ↔ QuasirandomModPStmt p η :=
  statements_equivalent_to_polynomial_difference_conjecture.2.1.trans
    (powerDifferenceConjecture_iff_quasirandomModPStmt hp hη)

end Theorem112

end Papers.arxiv_2408_06812
