module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. L. Semenov, S. F. Soprunov, "On a
   lattice of relational spaces (reducts) for the order of integers", arXiv:2411.18181,
   https://arxiv.org/abs/2411.18181. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_18181.BlockPlacement
public import Papers.arxiv_2411_18181.SystemicGroups
public import Papers.arxiv_2411_18181.RationalLattice

import all Papers.arxiv_2411_18181.StrictOrderDefs
import all Papers.arxiv_2411_18181.SystemicDefs

/-!
# Main Theorem (`m-sen`): Sublattice `[A_{1,1}, <]` on `(ℤ, <)` and Hasse Diagram

Completes the classification of the definability sublattice between 1-codirection $A_{1,1}$ and
strict order `<` on `(ℤ, <)` from Semenov and Soprunov (*On a lattice of relational spaces
(reducts) for the order of integers*, `arXiv:2411.18181`).

## Main declarations

- `ofRel_codir1_le_succ`, `ofRel_succ_le_cycleRel`, `ofRel_neigh_le_sepRel`,
  `ofRel_codir1_le_sepRel`: direct first-order definability inclusions on linear orders without
  endpoints, specialized to `intSpace*` and `qzSpace*`.
- `mem_autC_qz_iff`, `mem_autB_qz_iff`, `mem_autS_qz_iff`, `initSubgroup_autS_qz`,
  `initSubgroup_autB_qz`, `initSubgroup_autC_qz`, `initSubgroup_autOrder_qz`,
  `initSubgroup_autSuccQZ`, `initSubgroup_autCodir1QZ`: explicit characterizations of the
  automorphism groups on `ℚ ×ₗ ℤ` and their initiated subgroups on `ℚ`.
- `qz_sublattice_classification`: 5-case classification of definability spaces in
  `[qzSpaceCodir1, qzSpaceOrder]`.
- `mainTheorem_m_sen`: transfer along `intToQZ` classifying `[intSpaceCodir1, intSpaceOrder]`.
- `intSpaceCodir1_lt_intSpaceS` .. `intSpaceC_lt_intSpaceOrder`,
  `not_intSpaceB_le_intSpaceC` .. `not_intSpaceSucc_le_intSpaceS`, `diagramEdge`,
  `diagramEdge_imp_lt`, `intSpace_le_iff_reflTransGen_diagramEdge`, `intSpaceE_mem_sublattice`,
  `main_theorem_nonvacuity`: all 7 strict edges, all 6 non-inclusions, full transitive-closure
  characterization of `lattice2-1.png`, and non-vacuity witness.

## Source correspondence

- `main.tex:120-126, 199-227`: Diagram (`lattice2-1.png`), direct formula inclusions, and Main
  Theorem (`m-sen`).
- `main.tex:455-559`: 5-case analysis of closed automorphism groups on `ℚ ×ₗ ℤ`.

## Formalization Notes

- None in this module (uses the repaired forms of Lemma 1 (`sys`) and Lemma 4 (`ss`) from
  `SystemicGroups.lean` and `BlockPlacement.lean`).
-/

public section

namespace Papers.arxiv_2411_18181

open FirstOrder FirstOrder.Language Set

/-! ### 1. Direct Formula-Level Definability-Space Inclusions -/

section FormulaInclusions

attribute [local instance] strictOrderStructure

private lemma realize_relFormula {M : Type*} [Language.strictOrder.Structure M]
    (𝒟 : DefinabilitySpace Language.strictOrder M) {m n : ℕ}
    (rS : (familyLanguage 𝒟.carrier).Relations m) (f : Fin m → Fin n) (x : Fin n → M) :
    @Formula.Realize (familyLanguage 𝒟.carrier) M (familyStructure 𝒟.carrier) (Fin n)
      (Relations.formula rS (fun i ↦ Term.var (f i))) x ↔ (fun i ↦ x (f i)) ∈ rS.1 := by
  let _ := familyStructure 𝒟.carrier
  rw [Formula.realize_rel]; simp only [Term.realize_var, familyStructure_relMap]

private lemma realize_relBoundedFormula {M : Type*} [Language.strictOrder.Structure M]
    (𝒟 : DefinabilitySpace Language.strictOrder M) {m n k : ℕ}
    (rS : (familyLanguage 𝒟.carrier).Relations m) (f : Fin m → Fin n ⊕ Fin k)
    (v : Fin n → M) (xs : Fin k → M) :
    @BoundedFormula.Realize (familyLanguage 𝒟.carrier) M (familyStructure 𝒟.carrier)
      (Fin n) k (Relations.boundedFormula rS (fun i ↦ Term.var (f i))) v xs ↔
      (fun i ↦ Sum.elim v xs (f i)) ∈ rS.1 := by
  let _ := familyStructure 𝒟.carrier
  rw [BoundedFormula.realize_rel]; simp only [Term.realize_var, familyStructure_relMap]

private lemma ofRel_le_of_formula {α : Type*} [LinearOrder α] {m n : ℕ}
    {R : Set (Fin m → α)} {S : Set (Fin n → α)}
    (hR : (∅ : Set α).Definable Language.strictOrder R)
    (hS : (∅ : Set α).Definable Language.strictOrder S)
    (φ : (familyLanguage (DefinabilitySpace.ofRel S hS).carrier).Formula (Fin m))
    (hφ : ∀ x : Fin m → α, x ∈ R ↔
      @Formula.Realize (familyLanguage (DefinabilitySpace.ofRel S hS).carrier) α
        (familyStructure (DefinabilitySpace.ofRel S hS).carrier) _ φ x) :
    DefinabilitySpace.ofRel R hR ≤ DefinabilitySpace.ofRel S hS := by
  rw [DefinabilitySpace.ofRel_le_iff]
  apply (DefinabilitySpace.ofRel S hS).mem_of_definable
  let _ := familyStructure (DefinabilitySpace.ofRel S hS).carrier
  rw [@Set.empty_definable_iff α _ _ _ _]
  exact ⟨φ, Set.ext fun x ↦ by simp only [Set.mem_ofPred_eq]; exact hφ x⟩

private lemma realize_neighFormula {α : Type*} [LT α] (x : Fin 2 → α) :
    @Formula.Realize Language.strictOrder α (strictOrderStructure α) _ neighFormula x ↔
      (x 0 < x 1 ∧ ¬ ∃ y : α, x 0 < y ∧ y < x 1) ∨
        (x 1 < x 0 ∧ ¬ ∃ y : α, x 1 < y ∧ y < x 0) := by
  change @Formula.Realize Language.strictOrder α (strictOrderStructure α) _
    (succFormula ⊔ succFormula.relabel ![1, 0]) x ↔ _
  simp only [Formula.Realize, BoundedFormula.realize_sup]
  have h0 : (@BoundedFormula.Realize Language.strictOrder α (strictOrderStructure α) _ 0
      succFormula x default) ↔ x 0 < x 1 ∧ ¬ ∃ y : α, x 0 < y ∧ y < x 1 :=
    realize_succFormula x
  have h1 : (@BoundedFormula.Realize Language.strictOrder α (strictOrderStructure α) _ 0
      (succFormula.relabel ![1, 0]) x default) ↔
      x 1 < x 0 ∧ ¬ ∃ y : α, x 1 < y ∧ y < x 0 := by
    change (@Formula.Realize Language.strictOrder α (strictOrderStructure α) _
      (succFormula.relabel ![1, 0]) x) ↔ _
    rw [Formula.realize_relabel, realize_succFormula]; rfl
  rw [h0, h1]

private lemma realize_codir1Formula {α : Type*} [LT α] (x : Fin 4 → α) :
    @Formula.Realize Language.strictOrder α (strictOrderStructure α) _ codir1Formula x ↔
      ((x 0 < x 1 ∧ ¬ ∃ y : α, x 0 < y ∧ y < x 1) ∧
        (x 2 < x 3 ∧ ¬ ∃ y : α, x 2 < y ∧ y < x 3)) ∨
      ((x 1 < x 0 ∧ ¬ ∃ y : α, x 1 < y ∧ y < x 0) ∧
        (x 3 < x 2 ∧ ¬ ∃ y : α, x 3 < y ∧ y < x 2)) := by
  change @Formula.Realize Language.strictOrder α (strictOrderStructure α) _
    ((succFormula.relabel ![0, 1] ⊓ succFormula.relabel ![2, 3]) ⊔
      (succFormula.relabel ![1, 0] ⊓ succFormula.relabel ![3, 2])) x ↔ _
  simp only [Formula.Realize, BoundedFormula.realize_sup, BoundedFormula.realize_inf]
  have hr : ∀ f : Fin 2 → Fin 4,
      (@BoundedFormula.Realize Language.strictOrder α (strictOrderStructure α) _ 0
        (succFormula.relabel f) x default) ↔
      x (f 0) < x (f 1) ∧ ¬ ∃ y : α, x (f 0) < y ∧ y < x (f 1) := fun f ↦ by
    change (@Formula.Realize Language.strictOrder α (strictOrderStructure α) _
      (succFormula.relabel f) x) ↔ _
    rw [Formula.realize_relabel, realize_succFormula]; rfl
  rw [hr (![0, 1]), hr (![2, 3]), hr (![1, 0]), hr (![3, 2])]; rfl

/-- Any `Language.strictOrder` formula defines its realization set over `∅`. -/
theorem definable_ofPred_strictOrder {α : Type*} [LinearOrder α] {k : ℕ}
    (φ : Language.strictOrder.Formula (Fin k)) :
    (∅ : Set α).Definable Language.strictOrder (Set.ofPred φ.Realize) :=
  (@Set.empty_definable_iff α Language.strictOrder (strictOrderStructure α) _ _).mpr ⟨φ, rfl⟩

/-- On any linear order, 1-codirection $A_{1,1}$ lies in the successor definability space `+1`. -/
theorem ofRel_codir1_le_succ {α : Type*} [LinearOrder α] :
    DefinabilitySpace.ofRel (Set.ofPred (codir1Formula.Realize : (Fin 4 → α) → Prop))
        (definable_ofPred_strictOrder codir1Formula) ≤
      DefinabilitySpace.ofRel (Set.ofPred (succFormula.Realize : (Fin 2 → α) → Prop))
        (definable_ofPred_strictOrder succFormula) := by
  let S := Set.ofPred (succFormula.Realize : (Fin 2 → α) → Prop)
  let 𝒟 := DefinabilitySpace.ofRel S (definable_ofPred_strictOrder succFormula)
  let _ := familyStructure 𝒟.carrier
  let rSucc : (familyLanguage 𝒟.carrier).Relations 2 :=
    ⟨S, DefinabilitySpace.mem_ofRel_self _ _⟩
  let sf (i j : Fin 4) : (familyLanguage 𝒟.carrier).Formula (Fin 4) :=
    Relations.formula rSucc (fun t ↦ Term.var (![i, j] t))
  have hsf (i j : Fin 4) (x : Fin 4 → α) :
      BoundedFormula.Realize (sf i j) x default ↔
        x i < x j ∧ ¬ ∃ y : α, x i < y ∧ y < x j := by
    change (sf i j).Realize x ↔ _
    rw [realize_relFormula 𝒟 rSucc ![i, j] x]
    change succFormula.Realize (fun t ↦ x (![i, j] t)) ↔ _
    rw [realize_succFormula]; rfl
  refine ofRel_le_of_formula _ _ ((sf 0 1 ⊓ sf 2 3) ⊔ (sf 1 0 ⊓ sf 3 2)) fun x ↦ ?_
  change codir1Formula.Realize x ↔ _
  rw [realize_codir1Formula]
  simp only [Formula.Realize, BoundedFormula.realize_sup, BoundedFormula.realize_inf]
  rw [hsf 0 1 x, hsf 2 3 x, hsf 1 0 x, hsf 3 2 x]

/-- On any linear order without maximum, successor `+1` lies in the cyclic-order space `C`
(`main.tex:122`). -/
theorem ofRel_succ_le_cycleRel {α : Type*} [LinearOrder α] [NoMaxOrder α] :
    DefinabilitySpace.ofRel (Set.ofPred (succFormula.Realize : (Fin 2 → α) → Prop))
        (definable_ofPred_strictOrder succFormula) ≤
      DefinabilitySpace.ofRel (cycleRelSet α) (definable_cycleRelSet α) := by
  let 𝒟 := DefinabilitySpace.ofRel (cycleRelSet α) (definable_cycleRelSet α)
  let _ := familyStructure 𝒟.carrier
  let rC : (familyLanguage 𝒟.carrier).Relations 3 :=
    ⟨cycleRelSet α, DefinabilitySpace.mem_ofRel_self _ _⟩
  let cF : (familyLanguage 𝒟.carrier).BoundedFormula (Fin 2) 1 :=
    Relations.boundedFormula rC (fun t ↦ Term.var (![Sum.inl 0, Sum.inr 0, Sum.inl 1] t))
  let φ : (familyLanguage 𝒟.carrier).Formula (Fin 2) :=
    ∼(Term.var (Sum.inl 0) =' Term.var (Sum.inl 1)) ⊓ (∼cF).all
  refine ofRel_le_of_formula _ _ φ fun x ↦ ?_
  change succFormula.Realize x ↔ _; rw [realize_succFormula]
  simp only [φ, Formula.Realize, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    BoundedFormula.realize_bdEqual, BoundedFormula.realize_all, Term.realize_var, Sum.elim_inl]
  have hc : ∀ z : α, cF.Realize x (Fin.snoc default z) ↔ cycleRel (x 0) z (x 1) := fun z ↦ by
    have hsn : Fin.snoc (default : Fin 0 → α) z = ![z] := by ext i; fin_cases i; rfl
    rw [hsn, realize_relBoundedFormula 𝒟 rC ![Sum.inl 0, Sum.inr 0, Sum.inl 1] x ![z],
      mem_cycleRelSet_iff]; rfl
  constructor
  · rintro ⟨hlt, hno⟩
    refine ⟨hlt.ne, fun z hcz ↦ ?_⟩
    rw [hc z, cycleRel_iff] at hcz
    rcases hcz with ⟨h1, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hno ⟨z, h1, h2⟩
    · exact hlt.asymm h2
    · exact hlt.asymm h1
  · rintro ⟨hne, hall⟩
    have hlt : x 0 < x 1 := by
      rcases lt_or_gt_of_ne hne with h | h
      · exact h
      · obtain ⟨z, hz⟩ := exists_gt (x 0)
        exact absurd ((hc z).mpr (cycleRel_iff.mpr (Or.inr (Or.inr ⟨h, hz⟩)))) (hall z)
    exact ⟨hlt, fun ⟨z, h1, h2⟩ ↦ hall z ((hc z).mpr (cycleRel_iff.mpr (Or.inl ⟨h1, h2⟩)))⟩

/-- On any linear order without maximum, neighborhood lies in the separation space `S`. -/
theorem ofRel_neigh_le_sepRel {α : Type*} [LinearOrder α] [NoMaxOrder α] :
    DefinabilitySpace.ofRel (Set.ofPred (neighFormula.Realize : (Fin 2 → α) → Prop))
        (definable_ofPred_strictOrder neighFormula) ≤
      DefinabilitySpace.ofRel (sepRelSet α) (definable_sepRelSet α) := by
  let 𝒟 := DefinabilitySpace.ofRel (sepRelSet α) (definable_sepRelSet α)
  let _ := familyStructure 𝒟.carrier
  let rS : (familyLanguage 𝒟.carrier).Relations 4 :=
    ⟨sepRelSet α, DefinabilitySpace.mem_ofRel_self _ _⟩
  let sF : (familyLanguage 𝒟.carrier).BoundedFormula (Fin 2) 2 :=
    Relations.boundedFormula rS
      (fun t ↦ Term.var (![Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1] t))
  let φ : (familyLanguage 𝒟.carrier).Formula (Fin 2) :=
    ∼(Term.var (Sum.inl 0) =' Term.var (Sum.inl 1)) ⊓ (∼sF).all.all
  refine ofRel_le_of_formula _ _ φ fun x ↦ ?_
  change neighFormula.Realize x ↔ _; rw [realize_neighFormula]
  simp only [φ, Formula.Realize, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    BoundedFormula.realize_bdEqual, BoundedFormula.realize_all, Term.realize_var, Sum.elim_inl]
  have hs : ∀ u v : α, sF.Realize x (Fin.snoc (Fin.snoc default u) v) ↔
      sepRel (x 0) u (x 1) v := fun u v ↦ by
    have hsn : Fin.snoc (Fin.snoc (default : Fin 0 → α) u) v = ![u, v] := by
      ext i; fin_cases i <;> rfl
    rw [hsn, realize_relBoundedFormula 𝒟 rS
        ![Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1] x ![u, v], mem_sepRelSet_iff]; rfl
  constructor
  · rintro (⟨hlt, hno⟩ | ⟨hlt, hno⟩)
    · refine ⟨hlt.ne, fun u v hsuv ↦ ?_⟩
      rw [hs u v, sepRel_iff] at hsuv
      rcases hsuv.1 with h | h <;> rw [betweenRel_iff] at h <;>
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hno ⟨u, h1, h2⟩
      · exact hlt.asymm (h1.trans h2)
      · exact hno ⟨v, h1, h2⟩
      · exact hlt.asymm (h1.trans h2)
    · refine ⟨hlt.ne', fun u v hsuv ↦ ?_⟩
      rw [hs u v, sepRel_iff] at hsuv
      rcases hsuv.1 with h | h <;> rw [betweenRel_iff] at h <;>
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hlt.asymm (h1.trans h2)
      · exact hno ⟨u, h1, h2⟩
      · exact hlt.asymm (h1.trans h2)
      · exact hno ⟨v, h1, h2⟩
  · rintro ⟨hne, hall⟩
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · refine Or.inl ⟨hlt, fun ⟨u, hu1, hu2⟩ ↦ ?_⟩
      obtain ⟨v, hv⟩ := exists_gt (x 1)
      exact hall u v ((hs u v).mpr (sepRel_iff.mpr
        ⟨Or.inl (betweenRel_iff.mpr (Or.inl ⟨hu1, hu2⟩)),
         Or.inr (betweenRel_iff.mpr (Or.inl ⟨hu2, hv⟩))⟩))
    · refine Or.inr ⟨hlt, fun ⟨u, hu1, hu2⟩ ↦ ?_⟩
      obtain ⟨v, hv⟩ := exists_gt (x 0)
      exact hall u v ((hs u v).mpr (sepRel_iff.mpr
        ⟨Or.inl (betweenRel_iff.mpr (Or.inr ⟨hu1, hu2⟩)),
         Or.inl (betweenRel_iff.mpr (Or.inl ⟨hu2, hv⟩))⟩))

private lemma codir1_iff_neigh_and_sep {α : Type*} [LinearOrder α] (a b c d : α) :
    ((a < b ∧ ¬ ∃ y, a < y ∧ y < b) ∧ (c < d ∧ ¬ ∃ y, c < y ∧ y < d)) ∨
      ((b < a ∧ ¬ ∃ y, b < y ∧ y < a) ∧ (d < c ∧ ¬ ∃ y, d < y ∧ y < c)) ↔
      ((a < b ∧ ¬ ∃ y, a < y ∧ y < b) ∨ (b < a ∧ ¬ ∃ y, b < y ∧ y < a)) ∧
      ((c < d ∧ ¬ ∃ y, c < y ∧ y < d) ∨ (d < c ∧ ¬ ∃ y, d < y ∧ y < c)) ∧
      ((a = c ∧ b = d) ∨ (b = c ∧ a ≠ d) ∨ (a = d ∧ b ≠ c) ∨ sepRel a b c d) := by
  have hflip : ∀ u v w t : α,
      ((u = w ∧ v = t) ∨ (v = w ∧ u ≠ t) ∨ (u = t ∧ v ≠ w) ∨ sepRel u v w t) ↔
        ((v = t ∧ u = w) ∨ (u = t ∧ v ≠ w) ∨ (v = w ∧ u ≠ t) ∨ sepRel v u t w) := by
    intro u v w t
    have hs : sepRel u v w t ↔ sepRel v u t w := by simp only [sepRel_iff, and_comm]
    rw [hs]; tauto
  have hco : ∀ u v w t : α,
      (u < v ∧ ¬ ∃ y, u < y ∧ y < v) → (w < t ∧ ¬ ∃ y, w < y ∧ y < t) →
      (u = w ∧ v = t) ∨ (v = w ∧ u ≠ t) ∨ (u = t ∧ v ≠ w) ∨ sepRel u v w t := by
    intro u v w t ⟨huv, hnuv⟩ ⟨hwt, hnwt⟩
    by_cases huw : u = w
    · subst huw
      have hvt : v = t := by
        rcases lt_trichotomy v t with h | h | h
        · exact absurd ⟨v, huv, h⟩ hnwt
        · exact h
        · exact absurd ⟨t, hwt, h⟩ hnuv
      exact Or.inl ⟨rfl, hvt⟩
    · by_cases hvw : v = w
      · exact Or.inr (Or.inl ⟨hvw, (huv.trans (hvw ▸ hwt)).ne⟩)
      · by_cases hut : u = t
        · exact Or.inr (Or.inr (Or.inl ⟨hut, (hwt.trans (hut ▸ huv)).ne'⟩))
        · refine Or.inr (Or.inr (Or.inr ?_))
          rcases lt_or_gt_of_ne huw with h1 | h1
          · have h2 : v < w := lt_of_le_of_ne (not_lt.mp fun h ↦ hnuv ⟨w, h1, h⟩) hvw
            exact sepRel_iff.mpr ⟨Or.inl (betweenRel_iff.mpr (Or.inl ⟨huv, h2⟩)),
              Or.inr (betweenRel_iff.mpr (Or.inl ⟨h2, hwt⟩))⟩
          · have h2 : t < u := lt_of_le_of_ne (not_lt.mp fun h ↦ hnwt ⟨u, h1, h⟩) (Ne.symm hut)
            exact sepRel_iff.mpr ⟨Or.inr (betweenRel_iff.mpr (Or.inr ⟨hwt, h2⟩)),
              Or.inl (betweenRel_iff.mpr (Or.inr ⟨h2, huv⟩))⟩
  have hanti : ∀ u v w t : α,
      (u < v ∧ ¬ ∃ y, u < y ∧ y < v) → (t < w ∧ ¬ ∃ y, t < y ∧ y < w) →
      ¬ ((u = w ∧ v = t) ∨ (v = w ∧ u ≠ t) ∨ (u = t ∧ v ≠ w) ∨ sepRel u v w t) := by
    intro u v w t ⟨huv, hnuv⟩ ⟨htw, hntw⟩ h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, hut⟩ | ⟨rfl, hvw⟩ | hsep
    · exact huv.asymm htw
    · rcases lt_or_gt_of_ne hut with h | h
      · exact hnuv ⟨t, h, htw⟩
      · exact hntw ⟨u, h, huv⟩
    · rcases lt_or_gt_of_ne hvw with h | h
      · exact hntw ⟨v, huv, h⟩
      · exact hnuv ⟨w, htw, h⟩
    · rcases sepRel_iff.mp hsep with ⟨hb1, hb2⟩
      have hut : u ≠ t := fun h ↦ by
        subst h; rcases hb1 with h1 | h1 <;> rw [betweenRel_iff] at h1 <;>
          rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact hntw ⟨v, ha, hb⟩
        · exact htw.asymm (ha.trans hb)
        · exact lt_irrefl _ ha
        · exact lt_irrefl _ hb
      rcases lt_or_gt_of_ne hut with h1 | h1
      · have hvt : v ≤ t := not_lt.mp fun h ↦ hnuv ⟨t, h1, h⟩
        rcases eq_or_lt_of_le hvt with rfl | hvt'
        · rcases hb2 with h | h <;> rw [betweenRel_iff] at h <;>
            rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> exact lt_irrefl _ (ha.trans hb)
        · rcases hb2 with h | h <;> rw [betweenRel_iff] at h <;>
            rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact huv.asymm ha
          · exact (huv.trans hvt').asymm ha
          · exact htw.asymm hb
          · exact hvt'.asymm (htw.trans hb)
      · have hwu : w ≤ u := not_lt.mp fun h ↦ hntw ⟨u, h1, h⟩
        rcases eq_or_lt_of_le hwu with rfl | hwu'
        · rcases hb1 with h | h <;> rw [betweenRel_iff] at h <;>
            rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> exact lt_irrefl _ (ha.trans hb)
        · rcases hb1 with h | h <;> rw [betweenRel_iff] at h <;>
            rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact hwu'.asymm (ha.trans hb)
          · exact huv.asymm hb
          · exact hwu'.asymm (ha.trans hb)
          · exact htw.asymm ha
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨Or.inl h1, Or.inl h2, hco a b c d h1 h2⟩
    · exact ⟨Or.inr h1, Or.inr h2, (hflip a b c d).mpr (hco b a d c h1 h2)⟩
  · rintro ⟨h1 | h1, h2 | h2, hcond⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact False.elim (hanti a b c d h1 h2 hcond)
    · exact False.elim (hanti b a d c h1 h2 ((hflip a b c d).mp hcond))
    · exact Or.inr ⟨h1, h2⟩

/-- On any linear order without maximum, 1-codirection $A_{1,1}$ lies in the separation
definability space `S`. -/
theorem ofRel_codir1_le_sepRel {α : Type*} [LinearOrder α] [NoMaxOrder α] :
    DefinabilitySpace.ofRel (Set.ofPred (codir1Formula.Realize : (Fin 4 → α) → Prop))
        (definable_ofPred_strictOrder codir1Formula) ≤
      DefinabilitySpace.ofRel (sepRelSet α) (definable_sepRelSet α) := by
  let 𝒟 := DefinabilitySpace.ofRel (sepRelSet α) (definable_sepRelSet α)
  let _ := familyStructure 𝒟.carrier
  let NSet := Set.ofPred (neighFormula.Realize : (Fin 2 → α) → Prop)
  have hN_mem : NSet ∈ 𝒟.carrier 2 := DefinabilitySpace.ofRel_le_iff.mp ofRel_neigh_le_sepRel
  let rN : (familyLanguage 𝒟.carrier).Relations 2 := ⟨NSet, hN_mem⟩
  let rS : (familyLanguage 𝒟.carrier).Relations 4 :=
    ⟨sepRelSet α, DefinabilitySpace.mem_ofRel_self _ _⟩
  let nf (i j : Fin 4) : (familyLanguage 𝒟.carrier).Formula (Fin 4) :=
    Relations.formula rN (fun t ↦ Term.var (![i, j] t))
  let sf : (familyLanguage 𝒟.carrier).Formula (Fin 4) :=
    Relations.formula rS (fun t ↦ Term.var (id t))
  let eqf (i j : Fin 4) : (familyLanguage 𝒟.carrier).Formula (Fin 4) :=
    Term.var (Sum.inl i) =' Term.var (Sum.inl j)
  let φ : (familyLanguage 𝒟.carrier).Formula (Fin 4) :=
    nf 0 1 ⊓ nf 2 3 ⊓
      ((eqf 0 2 ⊓ eqf 1 3) ⊔ (eqf 1 2 ⊓ ∼(eqf 0 3)) ⊔ (eqf 0 3 ⊓ ∼(eqf 1 2)) ⊔ sf)
  have hnf (i j : Fin 4) (x : Fin 4 → α) :
      BoundedFormula.Realize (nf i j) x default ↔
        (x i < x j ∧ ¬ ∃ y : α, x i < y ∧ y < x j) ∨
          (x j < x i ∧ ¬ ∃ y : α, x j < y ∧ y < x i) := by
    change (nf i j).Realize x ↔ _
    rw [realize_relFormula 𝒟 rN ![i, j] x]
    change neighFormula.Realize (fun t ↦ x (![i, j] t)) ↔ _
    rw [realize_neighFormula]; rfl
  have hsf (x : Fin 4 → α) :
      BoundedFormula.Realize sf x default ↔ sepRel (x 0) (x 1) (x 2) (x 3) := by
    change sf.Realize x ↔ _
    rw [realize_relFormula 𝒟 rS id x, mem_sepRelSet_iff]; rfl
  refine ofRel_le_of_formula _ _ φ fun x ↦ ?_
  change codir1Formula.Realize x ↔ _; rw [realize_codir1Formula]
  simp only [φ, eqf, Formula.Realize, BoundedFormula.realize_inf, BoundedFormula.realize_sup,
    BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inl]
  rw [hnf 0 1 x, hnf 2 3 x, hsf x]
  simpa only [and_assoc, or_assoc] using codir1_iff_neigh_and_sep (x 0) (x 1) (x 2) (x 3)

private lemma qz_noMaxOrder : NoMaxOrder (ℚ ×ₗ ℤ) :=
  ⟨fun x ↦ ⟨qzMk (qzFst x) (qzSnd x + 1),
    qz_lt_iff.mpr (Or.inr ⟨(qzFst_qzMk _ _).symm, by rw [qzSnd_qzMk]; omega⟩)⟩⟩

private lemma ofRel_congr_eq {α : Type*} [LinearOrder α] {k : ℕ} {R S : Set (Fin k → α)}
    (hR : (∅ : Set α).Definable Language.strictOrder R)
    (hS : (∅ : Set α).Definable Language.strictOrder S) (hEq : R = S) :
    DefinabilitySpace.ofRel R hR = DefinabilitySpace.ofRel S hS := by subst hEq; rfl

private lemma intSpaceCodir1_eq_ofPred :
    intSpaceCodir1 = DefinabilitySpace.ofRel
      (Set.ofPred (codir1Formula.Realize : (Fin 4 → ℤ) → Prop))
      (definable_ofPred_strictOrder codir1Formula) :=
  ofRel_congr_eq _ _ (Set.ext codir1IntSet_iff_codir1Formula)

private lemma intSpaceSucc_eq_ofPred :
    intSpaceSucc = DefinabilitySpace.ofRel
      (Set.ofPred (succFormula.Realize : (Fin 2 → ℤ) → Prop))
      (definable_ofPred_strictOrder succFormula) :=
  ofRel_congr_eq _ _ (Set.ext succIntSet_iff_succFormula)

private lemma qzSpaceCodir1_eq_ofPred :
    qzSpaceCodir1 = DefinabilitySpace.ofRel
      (Set.ofPred (codir1Formula.Realize : (Fin 4 → ℚ ×ₗ ℤ) → Prop))
      (definable_ofPred_strictOrder codir1Formula) :=
  ofRel_congr_eq _ _ (Set.ext codir1QZSet_iff_codir1Formula)

private lemma qzSpaceSucc_eq_ofPred :
    qzSpaceSucc = DefinabilitySpace.ofRel
      (Set.ofPred (succFormula.Realize : (Fin 2 → ℚ ×ₗ ℤ) → Prop))
      (definable_ofPred_strictOrder succFormula) :=
  ofRel_congr_eq _ _ (Set.ext succQZSet_iff_succFormula)

/-- On `(ℤ, <)`, `intSpaceCodir1 ≤ intSpaceSucc`. -/
theorem intSpaceCodir1_le_intSpaceSucc : intSpaceCodir1 ≤ intSpaceSucc := by
  rw [intSpaceCodir1_eq_ofPred, intSpaceSucc_eq_ofPred]; exact ofRel_codir1_le_succ

/-- On `(ℤ, <)`, `intSpaceCodir1 ≤ intSpaceS`. -/
theorem intSpaceCodir1_le_intSpaceS : intSpaceCodir1 ≤ intSpaceS := by
  rw [intSpaceCodir1_eq_ofPred]; exact ofRel_codir1_le_sepRel

/-- On `(ℤ, <)`, `intSpaceSucc ≤ intSpaceC`. -/
theorem intSpaceSucc_le_intSpaceC : intSpaceSucc ≤ intSpaceC := by
  rw [intSpaceSucc_eq_ofPred]; exact ofRel_succ_le_cycleRel

/-- On `(ℚ ×ₗ ℤ, <)`, `qzSpaceCodir1 ≤ qzSpaceSucc`. -/
theorem qzSpaceCodir1_le_qzSpaceSucc : qzSpaceCodir1 ≤ qzSpaceSucc := by
  rw [qzSpaceCodir1_eq_ofPred, qzSpaceSucc_eq_ofPred]; exact ofRel_codir1_le_succ

/-- On `(ℚ ×ₗ ℤ, <)`, `qzSpaceCodir1 ≤ qzSpaceS`. -/
theorem qzSpaceCodir1_le_qzSpaceS : qzSpaceCodir1 ≤ qzSpaceS := by
  have _ := qz_noMaxOrder
  rw [qzSpaceCodir1_eq_ofPred]; exact ofRel_codir1_le_sepRel

/-- On `(ℚ ×ₗ ℤ, <)`, `qzSpaceSucc ≤ qzSpaceC`. -/
theorem qzSpaceSucc_le_qzSpaceC : qzSpaceSucc ≤ qzSpaceC := by
  have _ := qz_noMaxOrder
  rw [qzSpaceSucc_eq_ofPred]; exact ofRel_succ_le_cycleRel

end FormulaInclusions

/-! ### 2. Explicit Automorphism Groups on `ℚ ×ₗ ℤ` and Initiated Subgroups -/

section QZAutomorphismGroups

attribute [local instance] strictOrderStructure

private lemma verticalMap_qzMk_zero_lt_iff {g : Equiv.Perm (ℚ ×ₗ ℤ)} (hg : IsVerticalMap g)
    (a b : ℚ) : g (qzMk a 0) < g (qzMk b 0) ↔ initFun g a < initFun g b := by
  rw [qz_lt_iff, hg.qzFst_apply a 0, hg.qzFst_apply b 0]
  constructor
  · rintro (hlt | ⟨heq, hsz⟩)
    · exact hlt
    · have hab : a = b := (initPerm hg).injective heq
      subst hab; exact absurd hsz (lt_irrefl _)
  · exact Or.inl

private lemma autC_of_fwd_linear {α : Type*} [LinearOrder α] {f : Equiv.Perm α}
    (hfwd : ∀ a b c : α, cycleRel a b c → cycleRel (f a) (f b) (f c)) :
    f ∈ autC α := by
  rw [mem_autC_iff]; intro a b c; refine ⟨fun hfc ↦ ?_, hfwd a b c⟩
  have hne : a ≠ b ∧ b ≠ c ∧ c ≠ a := by
    rcases cycleRel_iff.mp hfc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨fun h ↦ h1.ne (congrArg f h), fun h ↦ h2.ne (congrArg f h),
        fun h ↦ (h1.trans h2).ne' (congrArg f h)⟩
    · exact ⟨fun h ↦ (h1.trans h2).ne' (congrArg f h), fun h ↦ h1.ne (congrArg f h),
        fun h ↦ h2.ne (congrArg f h)⟩
    · exact ⟨fun h ↦ h2.ne (congrArg f h), fun h ↦ (h1.trans h2).ne' (congrArg f h),
        fun h ↦ h1.ne (congrArg f h)⟩
  have hor : cycleRel a b c ∨ cycleRel a c b := by
    rcases lt_or_gt_of_ne hne.1 with h1 | h1 <;> rcases lt_or_gt_of_ne hne.2.1 with h2 | h2 <;>
      rcases lt_or_gt_of_ne hne.2.2 with h3 | h3
    · exact False.elim ((h1.trans h2).asymm h3)
    · exact Or.inl (cycleRel_iff.mpr (Or.inl ⟨h1, h2⟩))
    · exact Or.inl (cycleRel_iff.mpr (Or.inr (Or.inr ⟨h3, h1⟩)))
    · exact Or.inr (cycleRel_iff.mpr (Or.inl ⟨h3, h2⟩))
    · exact Or.inl (cycleRel_iff.mpr (Or.inr (Or.inl ⟨h2, h3⟩)))
    · exact Or.inr (cycleRel_iff.mpr (Or.inr (Or.inr ⟨h1, h3⟩)))
    · exact Or.inr (cycleRel_iff.mpr (Or.inr (Or.inl ⟨h2, h1⟩)))
    · exact False.elim ((h3.trans h2).asymm h1)
  rcases hor with h | h
  · exact h
  · exfalso
    have h' := hfwd a c b h
    rcases cycleRel_iff.mp hfc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases cycleRel_iff.mp h' with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩
    all_goals first | exact h1.asymm h4 | exact h1.asymm h3 | exact h2.asymm h4

private lemma exists_four_in_same_half {I₁ I₂ : Set ℚ} (hcut : IsRatCut I₁ I₂) :
    ∃ α β γ δ : ℚ, α < β ∧ β < γ ∧ γ < δ ∧
      ((α ∈ I₁ ∧ β ∈ I₁ ∧ γ ∈ I₁ ∧ δ ∈ I₁) ∨ (α ∈ I₂ ∧ β ∈ I₂ ∧ γ ∈ I₂ ∧ δ ∈ I₂)) := by
  obtain ⟨huniv, hord⟩ := isRatCut_iff.mp hcut
  have hcov : ∀ q : ℚ, q ∈ I₁ ∨ q ∈ I₂ := fun q ↦ by
    have : q ∈ I₁ ∪ I₂ := huniv.symm ▸ Set.mem_univ q; exact this
  by_cases h0 : (0 : ℚ) ∈ I₁
  · have hle : ∀ q : ℚ, q ≤ 0 → q ∈ I₁ := fun q hq ↦
      (hcov q).resolve_right fun h2 ↦ (hord 0 h0 q h2).not_ge hq
    exact ⟨-3, -2, -1, 0, by norm_num, by norm_num, by norm_num,
      Or.inl ⟨hle (-3) (by norm_num), hle (-2) (by norm_num), hle (-1) (by norm_num), h0⟩⟩
  · have h0₂ : (0 : ℚ) ∈ I₂ := (hcov 0).resolve_left h0
    have hge : ∀ q : ℚ, 0 ≤ q → q ∈ I₂ := fun q hq ↦
      (hcov q).resolve_left fun h1 ↦ (hord q h1 0 h0₂).not_ge hq
    exact ⟨0, 1, 2, 3, by norm_num, by norm_num, by norm_num,
      Or.inr ⟨h0₂, hge 1 (by norm_num), hge 2 (by norm_num), hge 3 (by norm_num)⟩⟩

private lemma exists_four_preserving_of_mem_autC {π : Equiv.Perm ℚ} (hπ : π ∈ autC ℚ) :
    ∃ α β γ δ : ℚ, α < β ∧ β < γ ∧ γ < δ ∧ π α < π β ∧ π β < π γ ∧ π γ < π δ := by
  obtain ⟨I₁, I₂, hcut, hm₁, hm₂, _⟩ := mem_autC_rat_iff.mp hπ
  obtain ⟨α, β, γ, δ, h1, h2, h3, hhalf⟩ := exists_four_in_same_half hcut
  rcases hhalf with ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩
  · exact ⟨α, β, γ, δ, h1, h2, h3, hm₁ ha hb h1, hm₁ hb hc h2, hm₁ hc hd h3⟩
  · exact ⟨α, β, γ, δ, h1, h2, h3, hm₂ ha hb h1, hm₂ hb hc h2, hm₂ hc hd h3⟩

private lemma exists_four_reversing_of_mem_autS_not_autC {π : Equiv.Perm ℚ}
    (hS : π ∈ autS ℚ) (hnC : π ∉ autC ℚ) :
    ∃ α β γ δ : ℚ, α < β ∧ β < γ ∧ γ < δ ∧ π δ < π γ ∧ π γ < π β ∧ π β < π α := by
  have hnegC : Equiv.neg ℚ * π ∈ autC ℚ := (mem_autS_rat_iff_autC_or_neg.mp hS).resolve_left hnC
  obtain ⟨α, β, γ, δ, h1, h2, h3, hp1, hp2, hp3⟩ := exists_four_preserving_of_mem_autC hnegC
  exact ⟨α, β, γ, δ, h1, h2, h3,
    neg_lt_neg_iff.mp hp3, neg_lt_neg_iff.mp hp2, neg_lt_neg_iff.mp hp1⟩

/-- Explicit characterization of `autC (ℚ ×ₗ ℤ)` (`main.tex:538-549`): the positive permutations
whose initiated rational action preserves cyclic order `C`. -/
theorem mem_autC_qz_iff {g : Equiv.Perm (ℚ ×ₗ ℤ)} :
    g ∈ autC (ℚ ×ₗ ℤ) ↔ IsPositive g ∧ ∃ π ∈ autC ℚ, initFun g = ⇑π := by
  constructor
  · intro hg
    have hsucc : g ∈ autSuccQZ := by
      have hle := DefinabilitySpace.autGroupSpace_anti qzSpaceSucc_le_qzSpaceC
      rw [autGroupSpace_qzSpaceSucc, autGroupSpace_qzSpaceC] at hle; exact hle hg
    have hp : IsPositive g := mem_positiveSubgroup_iff.mp (lemma1_sys_4 ▸ hsucc)
    refine ⟨hp, initPerm hp.1.isVerticalMap, ?_, by ext a; simp⟩
    rw [mem_autC_iff]; intro a b c
    have hlt := verticalMap_qzMk_zero_lt_iff hp.1.isVerticalMap
    have h0 : cycleRel (qzMk a 0) (qzMk b 0) (qzMk c 0) ↔ cycleRel a b c := by
      simp only [cycleRel_iff, qzMk_lt_iff, lt_self_iff_false, and_false, or_false]
    have hg0 : cycleRel (g (qzMk a 0)) (g (qzMk b 0)) (g (qzMk c 0)) ↔
        cycleRel (initPerm hp.1.isVerticalMap a) (initPerm hp.1.isVerticalMap b)
          (initPerm hp.1.isVerticalMap c) := by
      simp only [cycleRel_iff, hlt, initPerm_apply]
    exact hg0.symm.trans (((mem_autC_iff.mp hg) _ _ _).trans h0)
  · rintro ⟨hp, π, hπ, hinit⟩
    obtain ⟨I₁, I₂, hcut, hm₁, hm₂, hrev⟩ := mem_autC_rat_iff.mp hπ
    obtain ⟨huniv, hord⟩ := isRatCut_iff.mp hcut
    have hcov : ∀ x : ℚ ×ₗ ℤ, qzFst x ∈ I₁ ∨ qzFst x ∈ I₂ := fun x ↦ by
      have : qzFst x ∈ I₁ ∪ I₂ := huniv.symm ▸ Set.mem_univ (qzFst x); exact this
    have hfst : ∀ x : ℚ ×ₗ ℤ, qzFst (g x) = π (qzFst x) := fun x ↦ by
      rw [← qzMk_eta x, hp.1.isVerticalMap.qzFst_apply, hinit, qzFst_qzMk]
    have hmono : ∀ {I : Set ℚ}, StrictMonoOn π I →
        ∀ {x y : ℚ ×ₗ ℤ}, qzFst x ∈ I → qzFst y ∈ I → x < y → g x < g y := by
      intro I hI x y hx hy hxy
      rw [qz_lt_iff] at hxy
      rcases hxy with hq | ⟨hq, hz⟩
      · exact qz_lt_iff.mpr (Or.inl (by rw [hfst x, hfst y]; exact hI hx hy hq))
      · rw [← qzMk_eta x, ← qzMk_eta y, hq]; exact hp.2 _ _ _ hz
    have hcross : ∀ {x y : ℚ ×ₗ ℤ}, qzFst x ∈ I₁ → qzFst y ∈ I₂ → g y < g x :=
      fun {x y} hx hy ↦ qz_lt_iff.mpr (Or.inl (by rw [hfst y, hfst x]; exact hrev _ hx _ hy))
    have hstep : ∀ x y z : ℚ ×ₗ ℤ, x < y → y < z → cycleRel (g x) (g y) (g z) := by
      intro x y z hxy hyz
      rcases hcov x with hx | hx <;> rcases hcov y with hy | hy <;> rcases hcov z with hz | hz
      · exact cycleRel_iff.mpr (Or.inl ⟨hmono hm₁ hx hy hxy, hmono hm₁ hy hz hyz⟩)
      · exact cycleRel_iff.mpr (Or.inr (Or.inr ⟨hcross hx hz, hmono hm₁ hx hy hxy⟩))
      · exact False.elim (hyz.asymm (qz_lt_iff.mpr (Or.inl (hord _ hz _ hy))))
      · exact cycleRel_iff.mpr (Or.inr (Or.inl ⟨hmono hm₂ hy hz hyz, hcross hx hz⟩))
      · exact False.elim (hxy.asymm (qz_lt_iff.mpr (Or.inl (hord _ hy _ hx))))
      · exact False.elim (hxy.asymm (qz_lt_iff.mpr (Or.inl (hord _ hy _ hx))))
      · exact False.elim ((hxy.trans hyz).asymm (qz_lt_iff.mpr (Or.inl (hord _ hz _ hx))))
      · exact cycleRel_iff.mpr (Or.inl ⟨hmono hm₂ hx hy hxy, hmono hm₂ hy hz hyz⟩)
    refine autC_of_fwd_linear fun x y z hc ↦ ?_
    rcases cycleRel_iff.mp hc with ⟨hxy, hyz⟩ | ⟨hyz, hzx⟩ | ⟨hzx, hxy⟩
    · exact hstep x y z hxy hyz
    · exact cycleRel_rot.mpr (hstep y z x hyz hzx)
    · exact cycleRel_rot.mp (hstep z x y hzx hxy)

/-- Explicit characterization of `autB (ℚ ×ₗ ℤ)` (`main.tex:526-536`): permutations in
`autCodir1QZ` that are either positive with increasing initiated map or negative with decreasing
initiated map. -/
theorem mem_autB_qz_iff {g : Equiv.Perm (ℚ ×ₗ ℤ)} :
    g ∈ autB (ℚ ×ₗ ℤ) ↔
      g ∈ autCodir1QZ ∧
        ((IsPositive g ∧ StrictMono (initFun g)) ∨ (IsNegative g ∧ StrictAnti (initFun g))) := by
  constructor
  · intro hg
    have hcodir : g ∈ autCodir1QZ := by
      have hle := DefinabilitySpace.autGroupSpace_anti
        (qzSpaceCodir1_le_qzSpaceS.trans qzSpaceS_le_qzSpaceB)
      rw [autGroupSpace_qzSpaceCodir1, autGroupSpace_qzSpaceB] at hle; exact hle hg
    have hpon := mem_posOrNegSubgroup_iff.mp (lemma1_sys_3 ▸ hcodir)
    have hsys : IsSystemic g := hpon.elim (fun h ↦ h.1) (fun h ↦ h.1)
    let π := initPerm hsys.isVerticalMap
    have hπB : π ∈ autB ℚ := by
      rw [mem_autB_iff]; intro a b c
      have hlt := verticalMap_qzMk_zero_lt_iff hsys.isVerticalMap
      have h0 : betweenRel (qzMk a 0) (qzMk b 0) (qzMk c 0) ↔ betweenRel a b c := by
        simp only [betweenRel_iff, qzMk_lt_iff, lt_self_iff_false, and_false, or_false]
      have hg0 : betweenRel (g (qzMk a 0)) (g (qzMk b 0)) (g (qzMk c 0)) ↔
          betweenRel (π a) (π b) (π c) := by
        simp only [betweenRel_iff, hlt, π, initPerm_apply]
      exact hg0.symm.trans (((mem_autB_iff.mp hg) _ _ _).trans h0)
    have hbtw01 : betweenRel (g (qzMk 0 0)) (g (qzMk 0 1)) (g (qzMk 1 0)) :=
      (mem_autB_iff.mp hg _ _ _).mpr (betweenRel_iff.mpr (Or.inl
        ⟨qzMk_lt_iff.mpr (Or.inr ⟨rfl, zero_lt_one⟩), qzMk_lt_iff.mpr (Or.inl zero_lt_one)⟩))
    have hfst : ∀ a z, qzFst (g (qzMk a z)) = initFun g a := hsys.isVerticalMap.qzFst_apply
    refine ⟨hcodir, ?_⟩
    rcases hpon with hp | hn <;> rcases mem_autB_rat_iff.mp hπB with hsm | hsa
    · exact Or.inl ⟨hp, hsm⟩
    · exfalso
      have h1 : g (qzMk 0 0) < g (qzMk 0 1) := hp.2 0 0 1 zero_lt_one
      have h2 : g (qzMk 1 0) < g (qzMk 0 0) :=
        qz_lt_iff.mpr (Or.inl (by rw [hfst 1 0, hfst 0 0]; exact hsa zero_lt_one))
      rcases betweenRel_iff.mp hbtw01 with ⟨_, h⟩ | ⟨_, h⟩
      · exact h2.asymm (h1.trans h)
      · exact h1.asymm h
    · exfalso
      have h1 : g (qzMk 0 1) < g (qzMk 0 0) := hn.2 0 0 1 zero_lt_one
      have h2 : g (qzMk 0 0) < g (qzMk 1 0) :=
        qz_lt_iff.mpr (Or.inl (by rw [hfst 0 0, hfst 1 0]; exact hsm zero_lt_one))
      rcases betweenRel_iff.mp hbtw01 with ⟨h, _⟩ | ⟨h, _⟩
      · exact h1.asymm h
      · exact h2.asymm (h.trans h1)
    · exact Or.inr ⟨hn, hsa⟩
  · rintro ⟨_, ⟨hp, hsm⟩ | ⟨hn, hsa⟩⟩
    · have hord : StrictMono g :=
        mem_autOrder_iff.mp (lemma1_sys_5 ▸ mem_shiftSubgroup_iff.mpr ⟨hp, hsm⟩)
      rw [mem_autB_iff]; intro a b c; simp only [betweenRel_iff, hord.lt_iff_lt]
    · have hanti : StrictAnti g := fun x y hxy ↦ by
        rw [qz_lt_iff] at hxy
        rcases hxy with hq | ⟨hq, hz⟩
        · rw [qz_lt_iff, ← qzMk_eta x, ← qzMk_eta y, hn.1.isVerticalMap.qzFst_apply,
            hn.1.isVerticalMap.qzFst_apply, qzMk_eta, qzMk_eta]
          exact Or.inl (hsa hq)
        · rw [← qzMk_eta x, ← qzMk_eta y, hq]; exact hn.2 _ _ _ hz
      rw [mem_autB_iff]; intro a b c; simp only [betweenRel_iff, hanti.lt_iff_gt]; tauto

/-- Explicit characterization of `autS (ℚ ×ₗ ℤ)` (`main.tex:496-524`): permutations in
`autCodir1QZ` that are either positive initiating an element of `autC ℚ`, or negative initiating
an element of `autS ℚ \ autC ℚ`. -/
theorem mem_autS_qz_iff {g : Equiv.Perm (ℚ ×ₗ ℤ)} :
    g ∈ autS (ℚ ×ₗ ℤ) ↔
      g ∈ autCodir1QZ ∧
        ((IsPositive g ∧ ∃ π ∈ autC ℚ, initFun g = ⇑π) ∨
          (IsNegative g ∧ ∃ π ∈ autS ℚ, π ∉ autC ℚ ∧ initFun g = ⇑π)) := by
  have hC_le_S : autC (ℚ ×ₗ ℤ) ≤ autS (ℚ ×ₗ ℤ) := by
    have hle := DefinabilitySpace.autGroupSpace_anti qzSpaceS_le_qzSpaceC
    rwa [autGroupSpace_qzSpaceS, autGroupSpace_qzSpaceC] at hle
  have hB_le_S : autB (ℚ ×ₗ ℤ) ≤ autS (ℚ ×ₗ ℤ) := by
    have hle := DefinabilitySpace.autGroupSpace_anti qzSpaceS_le_qzSpaceB
    rwa [autGroupSpace_qzSpaceS, autGroupSpace_qzSpaceB] at hle
  constructor
  · intro hg
    have hcodir : g ∈ autCodir1QZ := by
      have hle := DefinabilitySpace.autGroupSpace_anti qzSpaceCodir1_le_qzSpaceS
      rw [autGroupSpace_qzSpaceCodir1, autGroupSpace_qzSpaceS] at hle; exact hle hg
    have hpon := mem_posOrNegSubgroup_iff.mp (lemma1_sys_3 ▸ hcodir)
    have hsys : IsSystemic g := hpon.elim (fun h ↦ h.1) (fun h ↦ h.1)
    let π := initPerm hsys.isVerticalMap
    have hπS : π ∈ autS ℚ := by
      rw [mem_autS_iff]; intro a b c d
      have hlt := verticalMap_qzMk_zero_lt_iff hsys.isVerticalMap
      have h0 : sepRel (qzMk a 0) (qzMk b 0) (qzMk c 0) (qzMk d 0) ↔ sepRel a b c d := by
        simp only [sepRel_iff, betweenRel_iff, qzMk_lt_iff, lt_self_iff_false, and_false,
          or_false]
      have hg0 : sepRel (g (qzMk a 0)) (g (qzMk b 0)) (g (qzMk c 0)) (g (qzMk d 0)) ↔
          sepRel (π a) (π b) (π c) (π d) := by
        simp only [sepRel_iff, betweenRel_iff, hlt, π, initPerm_apply]
      exact hg0.symm.trans (((mem_autS_iff.mp hg) _ _ _ _).trans h0)
    have hfst : ∀ a z, qzFst (g (qzMk a z)) = π a := fun a z ↦ hsys.isVerticalMap.qzFst_apply a z
    have hsep_in : ∀ {α β γ : ℚ}, α < β → β < γ →
        sepRel (qzMk α 0) (qzMk α 1) (qzMk β 0) (qzMk γ 0) := fun hαβ hβγ ↦
      sepRel_iff.mpr ⟨Or.inl (betweenRel_iff.mpr (Or.inl
          ⟨qzMk_lt_iff.mpr (Or.inr ⟨rfl, zero_lt_one⟩), qzMk_lt_iff.mpr (Or.inl hαβ)⟩)),
        Or.inr (betweenRel_iff.mpr (Or.inl
          ⟨qzMk_lt_iff.mpr (Or.inl hαβ), qzMk_lt_iff.mpr (Or.inl hβγ)⟩))⟩
    refine ⟨hcodir, ?_⟩
    rcases hpon with hp | hn
    · by_cases hπC : π ∈ autC ℚ
      · exact Or.inl ⟨hp, π, hπC, by ext a; simp [π]⟩
      · exfalso
        obtain ⟨α, β, γ, _, hαβ, hβγ, _, _, hγβ, hβα⟩ :=
          exists_four_reversing_of_mem_autS_not_autC hπS hπC
        have hgs := (mem_autS_iff.mp hg _ _ _ _).mpr (hsep_in hαβ hβγ)
        have h1 : g (qzMk α 0) < g (qzMk α 1) := hp.2 α 0 1 zero_lt_one
        have h2 : g (qzMk β 0) < g (qzMk α 0) :=
          qz_lt_iff.mpr (Or.inl (by rw [hfst β 0, hfst α 0]; exact hβα))
        have h3 : g (qzMk γ 0) < g (qzMk β 0) :=
          qz_lt_iff.mpr (Or.inl (by rw [hfst γ 0, hfst β 0]; exact hγβ))
        rcases (sepRel_iff.mp hgs).1 with hb | hb <;> rw [betweenRel_iff] at hb <;>
          rcases hb with ⟨ha, hc⟩ | ⟨ha, hc⟩
        · exact h2.asymm (h1.trans hc)
        · exact h1.asymm hc
        · exact (h3.trans h2).asymm ha
        · exact h3.asymm ha
    · by_cases hπC : π ∈ autC ℚ
      · exfalso
        obtain ⟨α, β, γ, _, hαβ, hβγ, _, hαβ', hβγ', _⟩ :=
          exists_four_preserving_of_mem_autC hπC
        have hgs := (mem_autS_iff.mp hg _ _ _ _).mpr (hsep_in hαβ hβγ)
        have h1 : g (qzMk α 1) < g (qzMk α 0) := hn.2 α 0 1 zero_lt_one
        have h2 : g (qzMk α 0) < g (qzMk β 0) :=
          qz_lt_iff.mpr (Or.inl (by rw [hfst α 0, hfst β 0]; exact hαβ'))
        have h3 : g (qzMk β 0) < g (qzMk γ 0) :=
          qz_lt_iff.mpr (Or.inl (by rw [hfst β 0, hfst γ 0]; exact hβγ'))
        rcases (sepRel_iff.mp hgs).1 with hb | hb <;> rw [betweenRel_iff] at hb <;>
          rcases hb with ⟨ha, hc⟩ | ⟨ha, hc⟩
        · exact h1.asymm ha
        · exact h2.asymm (ha.trans hc)
        · exact h3.asymm hc
        · exact (h2.trans h3).asymm hc
      · exact Or.inr ⟨hn, π, hπS, hπC, by ext a; simp [π]⟩
  · rintro ⟨_, ⟨hp, π, hπ, hinit⟩ | ⟨hn, π, hπS, hπnC, hinit⟩⟩
    · exact hC_le_S (mem_autC_qz_iff.mpr ⟨hp, π, hπ, hinit⟩)
    · let r := liftPerm negRatPerm (fun _ ↦ false)
      have hrNeg : IsNegative r := liftPerm_false_isNegative negRatPerm
      have hrS : r ∈ autS (ℚ ×ₗ ℤ) := hB_le_S (mem_autB_qz_iff.mpr
        ⟨lemma1_sys_3 ▸ mem_posOrNegSubgroup_iff.mpr (Or.inr hrNeg),
         Or.inr ⟨hrNeg, fun a b hab ↦ by
           rw [initFun_liftPerm, initFun_liftPerm, negRatPerm_apply, negRatPerm_apply]
           exact neg_lt_neg hab⟩⟩)
      have hrg_pos : IsPositive (r * g) := by
        refine ⟨systemicSubgroup.mul_mem hrNeg.1 hn.1, fun a z₁ z₂ hz ↦ ?_⟩
        change r (g (qzMk a z₁)) < r (g (qzMk a z₂))
        have hg_lt := hn.2 a z₁ z₂ hz
        have hf1 := hn.1.isVerticalMap.qzFst_apply a z₁
        have hf2 := hn.1.isVerticalMap.qzFst_apply a z₂
        rw [qz_lt_iff, hf2, hf1] at hg_lt
        have hzs := hg_lt.elim (fun h ↦ absurd h (lt_irrefl _)) (fun h ↦ h.2)
        have hq1 : g (qzMk a z₁) = qzMk (initFun g a) (qzSnd (g (qzMk a z₁))) := by
          rw [← hf1, qzMk_eta]
        have hq2 : g (qzMk a z₂) = qzMk (initFun g a) (qzSnd (g (qzMk a z₂))) := by
          rw [← hf2, qzMk_eta]
        rw [hq1, hq2]; exact hrNeg.2 _ _ _ hzs
      have hrg_init : initFun (r * g) = ⇑(Equiv.neg ℚ * π) := by
        ext a
        rw [hrNeg.1.isVerticalMap.initFun_mul hn.1.isVerticalMap a, initFun_liftPerm, hinit,
          negRatPerm_apply]
        rfl
      have hnegC : Equiv.neg ℚ * π ∈ autC ℚ :=
        (mem_autS_rat_iff_autC_or_neg.mp hπS).resolve_left hπnC
      have hrgS : r * g ∈ autS (ℚ ×ₗ ℤ) :=
        hC_le_S (mem_autC_qz_iff.mpr ⟨hrg_pos, Equiv.neg ℚ * π, hnegC, hrg_init⟩)
      have heq : g = r⁻¹ * (r * g) := by simp
      rw [heq]; exact (autS (ℚ ×ₗ ℤ)).mul_mem ((autS (ℚ ×ₗ ℤ)).inv_mem hrS) hrgS

/-- The subgroup of `Equiv.Perm ℚ` initiated by `autS (ℚ ×ₗ ℤ)` is `autS ℚ`. -/
theorem initSubgroup_autS_qz : initSubgroup (autS (ℚ ×ₗ ℤ)) = autS ℚ := by
  refine le_antisymm ?_ ?_
  · intro π hπ; obtain ⟨g, hgS, rfl⟩ := mem_initSubgroup_iff.mp hπ
    rcases (mem_autS_qz_iff.mp hgS).2 with ⟨_, τ, hτ, hinit⟩ | ⟨_, τ, hτ, _, hinit⟩
    · exact (show initHom g = τ by ext a; rw [initHom_apply, hinit]) ▸ autC_rat_le_autS hτ
    · exact (show initHom g = τ by ext a; rw [initHom_apply, hinit]) ▸ hτ
  · intro π hπ
    by_cases hπC : π ∈ autC ℚ
    · exact mem_initSubgroup_iff.mpr
        ⟨⟨liftPerm π (fun _ ↦ true), liftPerm_mem_systemicSubgroup π _⟩,
          mem_autS_qz_iff.mpr ⟨lemma1_sys_3 ▸ mem_posOrNegSubgroup_iff.mpr
            (Or.inl (liftPerm_true_isPositive π)),
            Or.inl ⟨liftPerm_true_isPositive π, π, hπC, funext (initFun_liftPerm π _)⟩⟩,
          initHom_liftPerm π _⟩
    · exact mem_initSubgroup_iff.mpr
        ⟨⟨liftPerm π (fun _ ↦ false), liftPerm_mem_systemicSubgroup π _⟩,
          mem_autS_qz_iff.mpr ⟨lemma1_sys_3 ▸ mem_posOrNegSubgroup_iff.mpr
            (Or.inr (liftPerm_false_isNegative π)),
            Or.inr ⟨liftPerm_false_isNegative π, π, hπ, hπC, funext (initFun_liftPerm π _)⟩⟩,
          initHom_liftPerm π _⟩

/-- The subgroup of `Equiv.Perm ℚ` initiated by `autB (ℚ ×ₗ ℤ)` is `autB ℚ`. -/
theorem initSubgroup_autB_qz : initSubgroup (autB (ℚ ×ₗ ℤ)) = autB ℚ := by
  refine le_antisymm ?_ ?_
  · intro π hπ; obtain ⟨g, hgB, rfl⟩ := mem_initSubgroup_iff.mp hπ
    rcases (mem_autB_qz_iff.mp hgB).2 with ⟨_, hsm⟩ | ⟨_, hsa⟩
    · exact mem_autB_rat_iff.mpr (Or.inl fun a b hab ↦ by simpa [initHom_apply] using hsm hab)
    · exact mem_autB_rat_iff.mpr (Or.inr fun a b hab ↦ by simpa [initHom_apply] using hsa hab)
  · intro π hπ
    rcases mem_autB_rat_iff.mp hπ with hsm | hsa
    · exact mem_initSubgroup_iff.mpr
        ⟨⟨liftPerm π (fun _ ↦ true), liftPerm_mem_systemicSubgroup π _⟩,
          mem_autB_qz_iff.mpr ⟨lemma1_sys_3 ▸ mem_posOrNegSubgroup_iff.mpr
            (Or.inl (liftPerm_true_isPositive π)),
            Or.inl ⟨liftPerm_true_isPositive π, fun a b hab ↦ by
              simpa [initFun_liftPerm] using hsm hab⟩⟩,
          initHom_liftPerm π _⟩
    · exact mem_initSubgroup_iff.mpr
        ⟨⟨liftPerm π (fun _ ↦ false), liftPerm_mem_systemicSubgroup π _⟩,
          mem_autB_qz_iff.mpr ⟨lemma1_sys_3 ▸ mem_posOrNegSubgroup_iff.mpr
            (Or.inr (liftPerm_false_isNegative π)),
            Or.inr ⟨liftPerm_false_isNegative π, fun a b hab ↦ by
              simpa [initFun_liftPerm] using hsa hab⟩⟩,
          initHom_liftPerm π _⟩

/-- The subgroup of `Equiv.Perm ℚ` initiated by `autC (ℚ ×ₗ ℤ)` is `autC ℚ`. -/
theorem initSubgroup_autC_qz : initSubgroup (autC (ℚ ×ₗ ℤ)) = autC ℚ := by
  refine le_antisymm ?_ ?_
  · intro π hπ; obtain ⟨g, hgC, rfl⟩ := mem_initSubgroup_iff.mp hπ
    obtain ⟨_, τ, hτ, hinit⟩ := mem_autC_qz_iff.mp hgC
    exact (show initHom g = τ by ext a; rw [initHom_apply, hinit]) ▸ hτ
  · intro π hπ
    exact mem_initSubgroup_iff.mpr
      ⟨⟨liftPerm π (fun _ ↦ true), liftPerm_mem_systemicSubgroup π _⟩,
        mem_autC_qz_iff.mpr ⟨liftPerm_true_isPositive π, π, hπ, funext (initFun_liftPerm π _)⟩,
        initHom_liftPerm π _⟩

/-- The subgroup of `Equiv.Perm ℚ` initiated by `autOrder (ℚ ×ₗ ℤ)` is `autOrder ℚ`. -/
theorem initSubgroup_autOrder_qz : initSubgroup (autOrder (ℚ ×ₗ ℤ)) = autOrder ℚ := by
  refine le_antisymm ?_ (autOrder_rat_le_initSubgroup (lemma1_sys_5 ▸ le_rfl))
  intro π hπ; obtain ⟨g, hgO, rfl⟩ := mem_initSubgroup_iff.mp hπ
  have hs := mem_shiftSubgroup_iff.mp (lemma1_sys_5 ▸ hgO)
  exact mem_autOrder_iff.mpr fun a b hab ↦ by simpa [initHom_apply] using hs.2 hab

/-- The subgroup of `Equiv.Perm ℚ` initiated by `autSuccQZ` is `⊤`. -/
theorem initSubgroup_autSuccQZ : initSubgroup autSuccQZ = ⊤ :=
  initSubgroup_eq_top_of_positiveSubgroup_le (lemma1_sys_4 ▸ le_rfl)

/-- The subgroup of `Equiv.Perm ℚ` initiated by `autCodir1QZ` is `⊤`. -/
theorem initSubgroup_autCodir1QZ : initSubgroup autCodir1QZ = ⊤ :=
  initSubgroup_eq_top_of_positiveSubgroup_le
    (positiveSubgroup_le_posOrNegSubgroup.trans (lemma1_sys_3 ▸ le_rfl))

end QZAutomorphismGroups

/-! ### 3. 5-Case Classification on `[qzSpaceCodir1, qzSpaceOrder]` -/

section QZClassification

attribute [local instance] strictOrderStructure

private lemma qzSpace_eq_of_autGroupSpace_eq
    {𝒟₁ 𝒟₂ : DefinabilitySpace Language.strictOrder (ℚ ×ₗ ℤ)}
    (h : DefinabilitySpace.autGroupSpace 𝒟₁ = DefinabilitySpace.autGroupSpace 𝒟₂) :
    𝒟₁ = 𝒟₂ := by
  have _ : Countable (ℚ ×ₗ ℤ) := Countable.of_equiv (ℚ × ℤ) toLex
  exact le_antisymm
    (autGroupSpace_le_imp_le qz_isLambdaSaturated_aleph0 h.ge)
    (autGroupSpace_le_imp_le qz_isLambdaSaturated_aleph0 h.le)

private lemma pos_and_neg_sets_of_initSubgroup_le_autS
    (𝒟 : DefinabilitySpace Language.strictOrder (ℚ ×ₗ ℤ))
    (hlo : qzSpaceCodir1 ≤ 𝒟) (hhi : 𝒟 ≤ qzSpaceOrder)
    (hS : initSubgroup (DefinabilitySpace.autGroupSpace 𝒟) ≤ autS ℚ) :
    { π : Equiv.Perm ℚ | ∃ g ∈ DefinabilitySpace.autGroupSpace 𝒟,
        IsPositive g ∧ initFun g = ⇑π } =
      (initSubgroup (DefinabilitySpace.autGroupSpace 𝒟) : Set (Equiv.Perm ℚ)) ∩
        (autC ℚ : Set (Equiv.Perm ℚ)) ∧
    { π : Equiv.Perm ℚ | ∃ g ∈ DefinabilitySpace.autGroupSpace 𝒟,
        IsNegative g ∧ initFun g = ⇑π } =
      (initSubgroup (DefinabilitySpace.autGroupSpace 𝒟) : Set (Equiv.Perm ℚ)) \
        (autC ℚ : Set (Equiv.Perm ℚ)) := by
  set H := DefinabilitySpace.autGroupSpace 𝒟
  have hH_codir : H ≤ autCodir1QZ := by
    have h := DefinabilitySpace.autGroupSpace_anti hlo; rwa [autGroupSpace_qzSpaceCodir1] at h
  have hnot_top : initSubgroup H ≠ ⊤ := fun htop ↦ autS_rat_ssubset_top.not_ge (htop ▸ hS)
  have hpos_sub : ∀ π : Equiv.Perm ℚ,
      (∃ g ∈ H, IsPositive g ∧ initFun g = ⇑π) → π ∈ autC ℚ := by
    rintro π ⟨g, hgH, hp, hinit⟩
    have hπH : π ∈ initSubgroup H :=
      mem_initSubgroup_iff.mpr ⟨⟨g, hp.1⟩, hgH, by ext a; exact congrFun hinit a⟩
    by_contra hnC
    obtain ⟨α, β, γ, δ, h1, h2, h3, hr1, hr2, hr3⟩ :=
      exists_four_reversing_of_mem_autS_not_autC (hS hπH) hnC
    have hpos_le := lemma4_ss_i 𝒟 hhi ⟨g, hgH, hp, α, β, γ, δ, h1, h2, h3,
      by rw [hinit]; exact hr1, by rw [hinit]; exact hr2, by rw [hinit]; exact hr3⟩
    exact hnot_top (initSubgroup_eq_top_of_positiveSubgroup_le hpos_le)
  have hneg_sub : ∀ π : Equiv.Perm ℚ,
      (∃ g ∈ H, IsNegative g ∧ initFun g = ⇑π) → π ∉ autC ℚ := by
    rintro π ⟨g, hgH, hn, hinit⟩ hπC
    obtain ⟨α, β, γ, δ, h1, h2, h3, hp1, hp2, hp3⟩ := exists_four_preserving_of_mem_autC hπC
    have hpon_le := lemma4_ss_ii 𝒟 hhi ⟨g, hgH, hn, α, β, γ, δ, h1, h2, h3,
      by rw [hinit]; exact hp1, by rw [hinit]; exact hp2, by rw [hinit]; exact hp3⟩
    exact hnot_top (initSubgroup_eq_top_of_positiveSubgroup_le
      (positiveSubgroup_le_posOrNegSubgroup.trans hpon_le))
  have hunion := coe_initSubgroup_eq_pos_union_neg hH_codir
  constructor
  · ext π; simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_ofPred_eq]
    constructor
    · intro h
      have hmem : π ∈ (initSubgroup H : Set (Equiv.Perm ℚ)) := hunion.symm ▸ Or.inl h
      exact ⟨hmem, hpos_sub π h⟩
    · rintro ⟨hmem, hC⟩
      have hmem' : π ∈ (initSubgroup H : Set (Equiv.Perm ℚ)) := hmem
      rw [hunion] at hmem'
      exact hmem'.resolve_right fun hn ↦ hneg_sub π hn hC
  · ext π; simp only [Set.mem_sdiff, SetLike.mem_coe, Set.mem_ofPred_eq]
    constructor
    · intro h
      have hmem : π ∈ (initSubgroup H : Set (Equiv.Perm ℚ)) := hunion.symm ▸ Or.inr h
      exact ⟨hmem, hneg_sub π h⟩
    · rintro ⟨hmem, hnC⟩
      have hmem' : π ∈ (initSubgroup H : Set (Equiv.Perm ℚ)) := hmem
      rw [hunion] at hmem'
      exact hmem'.resolve_left fun hp ↦ hnC (hpos_sub π hp)

private lemma qzSpace_eq_of_initSubgroup_eq_le_autS
    {𝒟₁ 𝒟₂ : DefinabilitySpace Language.strictOrder (ℚ ×ₗ ℤ)}
    (hlo₁ : qzSpaceCodir1 ≤ 𝒟₁) (hhi₁ : 𝒟₁ ≤ qzSpaceOrder)
    (hlo₂ : qzSpaceCodir1 ≤ 𝒟₂) (hhi₂ : 𝒟₂ ≤ qzSpaceOrder)
    (hS : initSubgroup (DefinabilitySpace.autGroupSpace 𝒟₁) ≤ autS ℚ)
    (hEq : initSubgroup (DefinabilitySpace.autGroupSpace 𝒟₁) =
      initSubgroup (DefinabilitySpace.autGroupSpace 𝒟₂)) :
    𝒟₁ = 𝒟₂ := by
  have h1 := pos_and_neg_sets_of_initSubgroup_le_autS 𝒟₁ hlo₁ hhi₁ hS
  have h2 := pos_and_neg_sets_of_initSubgroup_le_autS 𝒟₂ hlo₂ hhi₂ (hEq ▸ hS)
  have hcodir₁ : DefinabilitySpace.autGroupSpace 𝒟₁ ≤ autCodir1QZ := by
    have h := DefinabilitySpace.autGroupSpace_anti hlo₁; rwa [autGroupSpace_qzSpaceCodir1] at h
  have hcodir₂ : DefinabilitySpace.autGroupSpace 𝒟₂ ≤ autCodir1QZ := by
    have h := DefinabilitySpace.autGroupSpace_anti hlo₂; rwa [autGroupSpace_qzSpaceCodir1] at h
  have hv₁ : verticalShiftSubgroup ≤ DefinabilitySpace.autGroupSpace 𝒟₁ :=
    verticalShiftSubgroup_le_shiftSubgroup.trans (shiftSubgroup_le_autGroupSpace 𝒟₁ hhi₁)
  have hv₂ : verticalShiftSubgroup ≤ DefinabilitySpace.autGroupSpace 𝒟₂ :=
    verticalShiftSubgroup_le_shiftSubgroup.trans (shiftSubgroup_le_autGroupSpace 𝒟₂ hhi₂)
  exact qzSpace_eq_of_autGroupSpace_eq
    (lemma2_triv hcodir₁ hcodir₂ hv₁ hv₂ (by rw [h1.1, h2.1, hEq]) (by rw [h1.2, h2.2, hEq]))

/-- 5-case classification on `(ℚ ×ₗ ℤ, <)` (`main.tex:455-559`): every definability space `𝒟`
between `qzSpaceCodir1` and `qzSpaceOrder` is one of the 6 diagram spaces. -/
theorem qz_sublattice_classification (𝒟 : DefinabilitySpace Language.strictOrder (ℚ ×ₗ ℤ))
    (hlo : qzSpaceCodir1 ≤ 𝒟) (hhi : 𝒟 ≤ qzSpaceOrder) :
    𝒟 = qzSpaceCodir1 ∨ 𝒟 = qzSpaceSucc ∨ 𝒟 = qzSpaceS ∨
      𝒟 = qzSpaceB ∨ 𝒟 = qzSpaceC ∨ 𝒟 = qzSpaceOrder := by
  set H := DefinabilitySpace.autGroupSpace 𝒟
  have hshift : shiftSubgroup ≤ H := shiftSubgroup_le_autGroupSpace 𝒟 hhi
  have hcodir : H ≤ autCodir1QZ := by
    have h := DefinabilitySpace.autGroupSpace_anti hlo; rwa [autGroupSpace_qzSpaceCodir1] at h
  have hsys : H ≤ systemicSubgroup :=
    hcodir.trans (lemma1_sys_3 ▸ posOrNegSubgroup_le_systemicSubgroup)
  obtain ⟨hinit_cl, hinit_ord⟩ :=
    lemma1_sys_1_repaired.1 H hshift hsys (DefinabilitySpace.isPointwiseClosed_autGroupSpace 𝒟)
  rcases proposition2_q_sen (initSubgroup H) hinit_cl hinit_ord with htop | hS | hB | hC | hOrd
  · by_cases hneg : ∃ g ∈ H, IsNegative g
    · refine Or.inl (qzSpace_eq_of_autGroupSpace_eq ?_); rw [autGroupSpace_qzSpaceCodir1]
      let π₀ : Equiv.Perm ℚ := Equiv.swap 4 7 * Equiv.swap 5 6
      obtain ⟨g, hgH, hg_init⟩ := mem_initSubgroup_iff.mp (htop ▸ Subgroup.mem_top π₀)
      have hval : ∀ q : ℚ, initFun g.1 q = π₀ q := fun q ↦ by rw [← initHom_apply, hg_init]
      have hpres : ∀ a : ℚ, a ∈ ({0, 1, 2, 3} : Set ℚ) → initFun g.1 a = a := fun a ha ↦ by
        rw [hval a]
        rcases ha with rfl | rfl | rfl | rfl <;>
          simp only [π₀, Equiv.Perm.mul_apply, Equiv.swap_apply_def] <;> norm_num
      have hrev4 : initFun g.1 4 = 7 ∧ initFun g.1 5 = 6 ∧
          initFun g.1 6 = 5 ∧ initFun g.1 7 = 4 := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          (rw [hval]; simp only [π₀, Equiv.Perm.mul_apply, Equiv.swap_apply_def]; norm_num)
      rcases mem_posOrNegSubgroup_iff.mp (lemma1_sys_3 ▸ hcodir hgH) with hp | hn
      · have hpos_le : positiveSubgroup ≤ H := lemma4_ss_i 𝒟 hhi
          ⟨g.1, hgH, hp, 4, 5, 6, 7, by norm_num, by norm_num, by norm_num,
            by rw [hrev4.2.2.2, hrev4.2.2.1]; norm_num,
            by rw [hrev4.2.2.1, hrev4.2.1]; norm_num,
            by rw [hrev4.2.1, hrev4.1]; norm_num⟩
        exact proposition3_gr_sen hcodir (lemma1_sys_4 ▸ hpos_le) hneg
      · have hpon_le : posOrNegSubgroup ≤ H := lemma4_ss_ii 𝒟 hhi
          ⟨g.1, hgH, hn, 0, 1, 2, 3, by norm_num, by norm_num, by norm_num,
            by rw [hpres 0 (by simp), hpres 1 (by simp)]; norm_num,
            by rw [hpres 1 (by simp), hpres 2 (by simp)]; norm_num,
            by rw [hpres 2 (by simp), hpres 3 (by simp)]; norm_num⟩
        exact le_antisymm hcodir (lemma1_sys_3 ▸ hpon_le)
    · push Not at hneg
      refine Or.inr (Or.inl (qzSpace_eq_of_autGroupSpace_eq ?_)); rw [autGroupSpace_qzSpaceSucc]
      have hH_le : H ≤ autSuccQZ := fun g hg ↦ by
        rcases mem_posOrNegSubgroup_iff.mp (lemma1_sys_3 ▸ hcodir hg) with hp | hn
        · exact lemma1_sys_4 ▸ mem_positiveSubgroup_iff.mpr hp
        · exact absurd hn (hneg g hg)
      have hsucc_le : autSuccQZ ≤ autCodir1QZ :=
        lemma1_sys_4 ▸ lemma1_sys_3 ▸ positiveSubgroup_le_posOrNegSubgroup
      have hvH : verticalShiftSubgroup ≤ H := verticalShiftSubgroup_le_shiftSubgroup.trans hshift
      have hvS : verticalShiftSubgroup ≤ autSuccQZ :=
        verticalShiftSubgroup_le_shiftSubgroup.trans
          (shiftSubgroup_le_positiveSubgroup.trans (lemma1_sys_4 ▸ le_rfl))
      have hpos_eq :
          { π : Equiv.Perm ℚ | ∃ g ∈ H, IsPositive g ∧ initFun g = ⇑π } =
            { π : Equiv.Perm ℚ | ∃ g ∈ autSuccQZ, IsPositive g ∧ initFun g = ⇑π } := by
        ext π; simp only [Set.mem_ofPred_eq]
        refine ⟨fun ⟨g, hg, hp, hi⟩ ↦ ⟨g, hH_le hg, hp, hi⟩, fun _ ↦ ?_⟩
        obtain ⟨g, hgH, rfl⟩ := mem_initSubgroup_iff.mp (htop ▸ Subgroup.mem_top π)
        exact ⟨g.1, hgH, mem_positiveSubgroup_iff.mp (lemma1_sys_4 ▸ hH_le hgH),
          by ext a; simp [initHom_apply]⟩
      have hneg_eq :
          { π : Equiv.Perm ℚ | ∃ g ∈ H, IsNegative g ∧ initFun g = ⇑π } =
            { π : Equiv.Perm ℚ | ∃ g ∈ autSuccQZ, IsNegative g ∧ initFun g = ⇑π } := by
        ext π; simp only [Set.mem_ofPred_eq]
        exact ⟨fun ⟨g, hg, hn, _⟩ ↦ absurd hn (hneg g hg),
          fun ⟨g, hg, hn, _⟩ ↦ absurd ⟨mem_positiveSubgroup_iff.mp (lemma1_sys_4 ▸ hg), hn⟩
            isPositive_not_isNegative⟩
      exact lemma2_triv hcodir hsucc_le hvH hvS hpos_eq hneg_eq
  · exact Or.inr (Or.inr (Or.inl (qzSpace_eq_of_initSubgroup_eq_le_autS
      hlo hhi qzSpaceCodir1_le_qzSpaceS (qzSpaceS_le_qzSpaceB.trans qzSpaceB_le_qzSpaceOrder)
      (hS ▸ le_rfl) (by rw [autGroupSpace_qzSpaceS, initSubgroup_autS_qz]; exact hS))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (qzSpace_eq_of_initSubgroup_eq_le_autS
      hlo hhi (qzSpaceCodir1_le_qzSpaceS.trans qzSpaceS_le_qzSpaceB) qzSpaceB_le_qzSpaceOrder
      (hB ▸ autB_rat_le_autS) (by rw [autGroupSpace_qzSpaceB, initSubgroup_autB_qz]; exact hB)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (qzSpace_eq_of_initSubgroup_eq_le_autS
      hlo hhi (qzSpaceCodir1_le_qzSpaceS.trans qzSpaceS_le_qzSpaceC) qzSpaceC_le_qzSpaceOrder
      (hC ▸ autC_rat_le_autS)
      (by rw [autGroupSpace_qzSpaceC, initSubgroup_autC_qz]; exact hC))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (qzSpace_eq_of_initSubgroup_eq_le_autS
      hlo hhi
      (qzSpaceCodir1_le_qzSpaceS.trans (qzSpaceS_le_qzSpaceB.trans qzSpaceB_le_qzSpaceOrder))
      le_rfl (hOrd ▸ autOrder_rat_le_autB.trans autB_rat_le_autS)
      (by rw [autGroupSpace_qzSpaceOrder, initSubgroup_autOrder_qz]; exact hOrd))))))

end QZClassification

/-! ### 4. Main Theorem (`m-sen`), All 7 Strict Edges, Incomparabilities, and Non-Vacuity -/

section MainTheoremAndDiagram

attribute [local instance] strictOrderStructure

/-- Main Theorem (`m-sen`, `main.tex:213-218`): a definability space `𝒟` of `(ℤ, <)` lies between
1-codirection `intSpaceCodir1` and strict order `intSpaceOrder` if and only if `𝒟` is one of the
6 vertices of the Diagram (`lattice2-1.png`). -/
theorem mainTheorem_m_sen (𝒟 : DefinabilitySpace Language.strictOrder ℤ) :
    (intSpaceCodir1 ≤ 𝒟 ∧ 𝒟 ≤ intSpaceOrder) ↔
      𝒟 = intSpaceCodir1 ∨ 𝒟 = intSpaceSucc ∨ 𝒟 = intSpaceS ∨
        𝒟 = intSpaceB ∨ 𝒟 = intSpaceC ∨ 𝒟 = intSpaceOrder := by
  constructor
  · rintro ⟨hlo, hhi⟩
    have hlo' : qzSpaceCodir1 ≤ transferSpace intToQZ 𝒟 := by
      rw [← transferSpace_intSpaceCodir1 intToQZ]; exact transferSpace_mono intToQZ hlo
    have hhi' : transferSpace intToQZ 𝒟 ≤ qzSpaceOrder := by
      rw [← transferSpace_intSpaceOrder intToQZ]; exact transferSpace_mono intToQZ hhi
    have hinj := (transferSpaceOrderIso intToQZ).injective
    rcases qz_sublattice_classification (transferSpace intToQZ 𝒟) hlo' hhi' with
      h | h | h | h | h | h
    · exact Or.inl (hinj (by simpa using h))
    · exact Or.inr (Or.inl (hinj (by simpa using h)))
    · exact Or.inr (Or.inr (Or.inl (hinj (by simpa using h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (hinj (by simpa using h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hinj (by simpa using h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hinj (by simpa using h))))))
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨le_rfl, intSpaceCodir1_le_intSpaceS.trans
        (intSpaceS_le_intSpaceB.trans intSpaceB_le_intSpaceOrder)⟩
    · exact ⟨intSpaceCodir1_le_intSpaceSucc,
        intSpaceSucc_le_intSpaceC.trans intSpaceC_le_intSpaceOrder⟩
    · exact ⟨intSpaceCodir1_le_intSpaceS, intSpaceS_le_intSpaceB.trans intSpaceB_le_intSpaceOrder⟩
    · exact ⟨intSpaceCodir1_le_intSpaceS.trans intSpaceS_le_intSpaceB, intSpaceB_le_intSpaceOrder⟩
    · exact ⟨intSpaceCodir1_le_intSpaceS.trans intSpaceS_le_intSpaceC, intSpaceC_le_intSpaceOrder⟩
    · exact ⟨intSpaceCodir1_le_intSpaceS.trans
        (intSpaceS_le_intSpaceB.trans intSpaceB_le_intSpaceOrder), le_rfl⟩

private lemma not_intSpace_le_of_witness {𝒟₁ 𝒟₂ : DefinabilitySpace Language.strictOrder ℤ}
    {g : Equiv.Perm (ℚ ×ₗ ℤ)}
    (hg₂ : g ∈ DefinabilitySpace.autGroupSpace (transferSpace intToQZ 𝒟₂))
    (hg₁ : g ∉ DefinabilitySpace.autGroupSpace (transferSpace intToQZ 𝒟₁)) :
    ¬ (𝒟₁ ≤ 𝒟₂) := fun h ↦
  hg₁ (DefinabilitySpace.autGroupSpace_anti (transferSpace_mono intToQZ h) hg₂)

private def swapLiftQZ : Equiv.Perm (ℚ ×ₗ ℤ) :=
  liftPerm (Equiv.swap (0 : ℚ) 1) (fun _ ↦ true)

private def negLiftQZ : Equiv.Perm (ℚ ×ₗ ℤ) :=
  liftPerm negRatPerm (fun _ ↦ false)

private noncomputable def cycLiftQZ : Equiv.Perm (ℚ ×ₗ ℤ) :=
  liftPerm cycCutPerm (fun _ ↦ true)

private lemma swapLiftQZ_mem_autSucc : swapLiftQZ ∈ autSuccQZ :=
  lemma1_sys_4 ▸ mem_positiveSubgroup_iff.mpr (liftPerm_true_isPositive _)

private lemma swapLiftQZ_mem_autCodir1 : swapLiftQZ ∈ autCodir1QZ :=
  lemma1_sys_3 ▸ positiveSubgroup_le_posOrNegSubgroup
    (mem_positiveSubgroup_iff.mpr (liftPerm_true_isPositive _))

private lemma swapLiftQZ_notMem_autS : swapLiftQZ ∉ autS (ℚ ×ₗ ℤ) := fun h ↦ by
  have hinit : Equiv.swap (0 : ℚ) 1 ∈ initSubgroup (autS (ℚ ×ₗ ℤ)) :=
    mem_initSubgroup_iff.mpr
      ⟨⟨swapLiftQZ, liftPerm_mem_systemicSubgroup _ _⟩, h, initHom_liftPerm _ _⟩
  rw [initSubgroup_autS_qz] at hinit; exact swap01_notMem_autS hinit

private lemma swapLiftQZ_notMem_autB : swapLiftQZ ∉ autB (ℚ ×ₗ ℤ) := fun h ↦ by
  have hle := DefinabilitySpace.autGroupSpace_anti qzSpaceS_le_qzSpaceB
  rw [autGroupSpace_qzSpaceS, autGroupSpace_qzSpaceB] at hle
  exact swapLiftQZ_notMem_autS (hle h)

private lemma swapLiftQZ_notMem_autC : swapLiftQZ ∉ autC (ℚ ×ₗ ℤ) := fun h ↦ by
  have hle := DefinabilitySpace.autGroupSpace_anti qzSpaceS_le_qzSpaceC
  rw [autGroupSpace_qzSpaceS, autGroupSpace_qzSpaceC] at hle
  exact swapLiftQZ_notMem_autS (hle h)

private lemma negLiftQZ_mem_autB : negLiftQZ ∈ autB (ℚ ×ₗ ℤ) :=
  mem_autB_qz_iff.mpr ⟨lemma1_sys_3 ▸ mem_posOrNegSubgroup_iff.mpr
      (Or.inr (liftPerm_false_isNegative _)),
    Or.inr ⟨liftPerm_false_isNegative _, fun a b hab ↦ by
      dsimp only [negLiftQZ]
      rw [initFun_liftPerm, initFun_liftPerm, negRatPerm_apply, negRatPerm_apply]
      exact neg_lt_neg hab⟩⟩

private lemma negLiftQZ_mem_autS : negLiftQZ ∈ autS (ℚ ×ₗ ℤ) := by
  have hle := DefinabilitySpace.autGroupSpace_anti qzSpaceS_le_qzSpaceB
  rw [autGroupSpace_qzSpaceS, autGroupSpace_qzSpaceB] at hle; exact hle negLiftQZ_mem_autB

private lemma negLiftQZ_mem_autCodir1 : negLiftQZ ∈ autCodir1QZ :=
  lemma1_sys_3 ▸ mem_posOrNegSubgroup_iff.mpr (Or.inr (liftPerm_false_isNegative _))

private lemma negLiftQZ_notMem_autSucc : negLiftQZ ∉ autSuccQZ := fun h ↦
  isPositive_not_isNegative
    ⟨mem_positiveSubgroup_iff.mp (lemma1_sys_4 ▸ h), liftPerm_false_isNegative _⟩

private lemma negLiftQZ_notMem_autC : negLiftQZ ∉ autC (ℚ ×ₗ ℤ) := fun h ↦
  isPositive_not_isNegative ⟨(mem_autC_qz_iff.mp h).1, liftPerm_false_isNegative _⟩

private lemma negLiftQZ_notMem_autOrder : negLiftQZ ∉ autOrder (ℚ ×ₗ ℤ) := fun h ↦
  isPositive_not_isNegative
    ⟨(mem_shiftSubgroup_iff.mp (lemma1_sys_5 ▸ h)).1, liftPerm_false_isNegative _⟩

private lemma cycLiftQZ_mem_autC : cycLiftQZ ∈ autC (ℚ ×ₗ ℤ) :=
  mem_autC_qz_iff.mpr ⟨liftPerm_true_isPositive _, cycCutPerm, cycCutPerm_mem_autC,
    funext (initFun_liftPerm _ _)⟩

private lemma cycLiftQZ_mem_autS : cycLiftQZ ∈ autS (ℚ ×ₗ ℤ) := by
  have hle := DefinabilitySpace.autGroupSpace_anti qzSpaceS_le_qzSpaceC
  rw [autGroupSpace_qzSpaceS, autGroupSpace_qzSpaceC] at hle; exact hle cycLiftQZ_mem_autC

private lemma cycLiftQZ_notMem_autB : cycLiftQZ ∉ autB (ℚ ×ₗ ℤ) := fun h ↦ by
  have hinit : cycCutPerm ∈ initSubgroup (autB (ℚ ×ₗ ℤ)) :=
    mem_initSubgroup_iff.mpr
      ⟨⟨cycLiftQZ, liftPerm_mem_systemicSubgroup _ _⟩, h, initHom_liftPerm _ _⟩
  rw [initSubgroup_autB_qz] at hinit; exact cycCutPerm_notMem_autB hinit

private lemma cycLiftQZ_notMem_autOrder : cycLiftQZ ∉ autOrder (ℚ ×ₗ ℤ) := fun h ↦ by
  have hle := DefinabilitySpace.autGroupSpace_anti qzSpaceB_le_qzSpaceOrder
  rw [autGroupSpace_qzSpaceB, autGroupSpace_qzSpaceOrder] at hle
  exact cycLiftQZ_notMem_autB (hle h)

/-- Strict edge 1 of `lattice2-1.png`: `intSpaceCodir1 < intSpaceS`. -/
theorem intSpaceCodir1_lt_intSpaceS : intSpaceCodir1 < intSpaceS :=
  lt_of_le_not_ge intSpaceCodir1_le_intSpaceS
    (not_intSpace_le_of_witness (g := swapLiftQZ)
      (by simpa using swapLiftQZ_mem_autCodir1) (by simpa using swapLiftQZ_notMem_autS))

/-- Strict edge 2 of `lattice2-1.png`: `intSpaceCodir1 < intSpaceSucc`. -/
theorem intSpaceCodir1_lt_intSpaceSucc : intSpaceCodir1 < intSpaceSucc :=
  lt_of_le_not_ge intSpaceCodir1_le_intSpaceSucc
    (not_intSpace_le_of_witness (g := negLiftQZ)
      (by simpa using negLiftQZ_mem_autCodir1) (by simpa using negLiftQZ_notMem_autSucc))

/-- Strict edge 3 of `lattice2-1.png`: `intSpaceS < intSpaceB`. -/
theorem intSpaceS_lt_intSpaceB : intSpaceS < intSpaceB :=
  lt_of_le_not_ge intSpaceS_le_intSpaceB
    (not_intSpace_le_of_witness (g := cycLiftQZ)
      (by simpa using cycLiftQZ_mem_autS) (by simpa using cycLiftQZ_notMem_autB))

/-- Strict edge 4 of `lattice2-1.png`: `intSpaceS < intSpaceC`. -/
theorem intSpaceS_lt_intSpaceC : intSpaceS < intSpaceC :=
  lt_of_le_not_ge intSpaceS_le_intSpaceC
    (not_intSpace_le_of_witness (g := negLiftQZ)
      (by simpa using negLiftQZ_mem_autS) (by simpa using negLiftQZ_notMem_autC))

/-- Strict edge 5 of `lattice2-1.png`: `intSpaceSucc < intSpaceC`. -/
theorem intSpaceSucc_lt_intSpaceC : intSpaceSucc < intSpaceC :=
  lt_of_le_not_ge intSpaceSucc_le_intSpaceC
    (not_intSpace_le_of_witness (g := swapLiftQZ)
      (by simpa using swapLiftQZ_mem_autSucc) (by simpa using swapLiftQZ_notMem_autC))

/-- Strict edge 6 of `lattice2-1.png`: `intSpaceB < intSpaceOrder`. -/
theorem intSpaceB_lt_intSpaceOrder : intSpaceB < intSpaceOrder :=
  lt_of_le_not_ge intSpaceB_le_intSpaceOrder
    (not_intSpace_le_of_witness (g := negLiftQZ)
      (by simpa using negLiftQZ_mem_autB) (by simpa using negLiftQZ_notMem_autOrder))

/-- Strict edge 7 of `lattice2-1.png`: `intSpaceC < intSpaceOrder`. -/
theorem intSpaceC_lt_intSpaceOrder : intSpaceC < intSpaceOrder :=
  lt_of_le_not_ge intSpaceC_le_intSpaceOrder
    (not_intSpace_le_of_witness (g := cycLiftQZ)
      (by simpa using cycLiftQZ_mem_autC) (by simpa using cycLiftQZ_notMem_autOrder))

/-- Incomparability in `lattice2-1.png`: `¬ (intSpaceB ≤ intSpaceC)`. -/
theorem not_intSpaceB_le_intSpaceC : ¬ (intSpaceB ≤ intSpaceC) :=
  not_intSpace_le_of_witness (g := cycLiftQZ)
    (by simpa using cycLiftQZ_mem_autC) (by simpa using cycLiftQZ_notMem_autB)

/-- Incomparability in `lattice2-1.png`: `¬ (intSpaceC ≤ intSpaceB)`. -/
theorem not_intSpaceC_le_intSpaceB : ¬ (intSpaceC ≤ intSpaceB) :=
  not_intSpace_le_of_witness (g := negLiftQZ)
    (by simpa using negLiftQZ_mem_autB) (by simpa using negLiftQZ_notMem_autC)

/-- Incomparability in `lattice2-1.png`: `¬ (intSpaceB ≤ intSpaceSucc)`. -/
theorem not_intSpaceB_le_intSpaceSucc : ¬ (intSpaceB ≤ intSpaceSucc) :=
  not_intSpace_le_of_witness (g := swapLiftQZ)
    (by simpa using swapLiftQZ_mem_autSucc) (by simpa using swapLiftQZ_notMem_autB)

/-- Incomparability in `lattice2-1.png`: `¬ (intSpaceSucc ≤ intSpaceB)`. -/
theorem not_intSpaceSucc_le_intSpaceB : ¬ (intSpaceSucc ≤ intSpaceB) :=
  not_intSpace_le_of_witness (g := negLiftQZ)
    (by simpa using negLiftQZ_mem_autB) (by simpa using negLiftQZ_notMem_autSucc)

/-- Incomparability in `lattice2-1.png`: `¬ (intSpaceS ≤ intSpaceSucc)`. -/
theorem not_intSpaceS_le_intSpaceSucc : ¬ (intSpaceS ≤ intSpaceSucc) :=
  not_intSpace_le_of_witness (g := swapLiftQZ)
    (by simpa using swapLiftQZ_mem_autSucc) (by simpa using swapLiftQZ_notMem_autS)

/-- Incomparability in `lattice2-1.png`: `¬ (intSpaceSucc ≤ intSpaceS)`. -/
theorem not_intSpaceSucc_le_intSpaceS : ¬ (intSpaceSucc ≤ intSpaceS) :=
  not_intSpace_le_of_witness (g := negLiftQZ)
    (by simpa using negLiftQZ_mem_autS) (by simpa using negLiftQZ_notMem_autSucc)

/-- The 7 directed covering edges of the Hasse diagram (`lattice2-1.png`, `main.tex:199-218`). -/
def diagramEdge (𝒟₁ 𝒟₂ : DefinabilitySpace Language.strictOrder ℤ) : Prop :=
  (𝒟₁ = intSpaceCodir1 ∧ 𝒟₂ = intSpaceS) ∨
  (𝒟₁ = intSpaceCodir1 ∧ 𝒟₂ = intSpaceSucc) ∨
  (𝒟₁ = intSpaceS ∧ 𝒟₂ = intSpaceB) ∨
  (𝒟₁ = intSpaceS ∧ 𝒟₂ = intSpaceC) ∨
  (𝒟₁ = intSpaceSucc ∧ 𝒟₂ = intSpaceC) ∨
  (𝒟₁ = intSpaceB ∧ 𝒟₂ = intSpaceOrder) ∨
  (𝒟₁ = intSpaceC ∧ 𝒟₂ = intSpaceOrder)

/-- Unfolding characterization of `diagramEdge`. -/
@[simp] theorem diagramEdge_iff {𝒟₁ 𝒟₂ : DefinabilitySpace Language.strictOrder ℤ} :
    diagramEdge 𝒟₁ 𝒟₂ ↔
      (𝒟₁ = intSpaceCodir1 ∧ 𝒟₂ = intSpaceS) ∨
      (𝒟₁ = intSpaceCodir1 ∧ 𝒟₂ = intSpaceSucc) ∨
      (𝒟₁ = intSpaceS ∧ 𝒟₂ = intSpaceB) ∨
      (𝒟₁ = intSpaceS ∧ 𝒟₂ = intSpaceC) ∨
      (𝒟₁ = intSpaceSucc ∧ 𝒟₂ = intSpaceC) ∨
      (𝒟₁ = intSpaceB ∧ 𝒟₂ = intSpaceOrder) ∨
      (𝒟₁ = intSpaceC ∧ 𝒟₂ = intSpaceOrder) := Iff.rfl

/-- Every edge of the Diagram (`lattice2-1.png`) is a strict inclusion of definability spaces. -/
theorem diagramEdge_imp_lt {𝒟₁ 𝒟₂ : DefinabilitySpace Language.strictOrder ℤ}
    (h : diagramEdge 𝒟₁ 𝒟₂) : 𝒟₁ < 𝒟₂ := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact intSpaceCodir1_lt_intSpaceS
  · exact intSpaceCodir1_lt_intSpaceSucc
  · exact intSpaceS_lt_intSpaceB
  · exact intSpaceS_lt_intSpaceC
  · exact intSpaceSucc_lt_intSpaceC
  · exact intSpaceB_lt_intSpaceOrder
  · exact intSpaceC_lt_intSpaceOrder

/-- Complete order characterization of `lattice2-1.png` (`main.tex:213-218`): for any two spaces
in `[intSpaceCodir1, intSpaceOrder]`, inclusion coincides with reachability in the reflexive-
transitive closure of the 7 covering edges `diagramEdge`. -/
theorem intSpace_le_iff_reflTransGen_diagramEdge
    {𝒟₁ 𝒟₂ : DefinabilitySpace Language.strictOrder ℤ}
    (h₁ : intSpaceCodir1 ≤ 𝒟₁ ∧ 𝒟₁ ≤ intSpaceOrder)
    (h₂ : intSpaceCodir1 ≤ 𝒟₂ ∧ 𝒟₂ ≤ intSpaceOrder) :
    𝒟₁ ≤ 𝒟₂ ↔ Relation.ReflTransGen diagramEdge 𝒟₁ 𝒟₂ := by
  constructor
  · intro hle
    have e1 : Relation.ReflTransGen diagramEdge intSpaceCodir1 intSpaceS :=
      .single (Or.inl ⟨rfl, rfl⟩)
    have e2 : Relation.ReflTransGen diagramEdge intSpaceCodir1 intSpaceSucc :=
      .single (Or.inr (Or.inl ⟨rfl, rfl⟩))
    have e3 : Relation.ReflTransGen diagramEdge intSpaceS intSpaceB :=
      .single (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    have e4 : Relation.ReflTransGen diagramEdge intSpaceS intSpaceC :=
      .single (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    have e5 : Relation.ReflTransGen diagramEdge intSpaceSucc intSpaceC :=
      .single (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
    have e6 : Relation.ReflTransGen diagramEdge intSpaceB intSpaceOrder :=
      .single (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
    have e7 : Relation.ReflTransGen diagramEdge intSpaceC intSpaceOrder :=
      .single (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))))
    rcases (mainTheorem_m_sen 𝒟₁).mp h₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases (mainTheorem_m_sen 𝒟₂).mp h₂ with rfl | rfl | rfl | rfl | rfl | rfl
    · exact .refl
    · exact e2
    · exact e1
    · exact e1.trans e3
    · exact e1.trans e4
    · exact (e1.trans e3).trans e6
    · exact False.elim (intSpaceCodir1_lt_intSpaceSucc.not_ge hle)
    · exact .refl
    · exact False.elim (not_intSpaceSucc_le_intSpaceS hle)
    · exact False.elim (not_intSpaceSucc_le_intSpaceB hle)
    · exact e5
    · exact e5.trans e7
    · exact False.elim (intSpaceCodir1_lt_intSpaceS.not_ge hle)
    · exact False.elim (not_intSpaceS_le_intSpaceSucc hle)
    · exact .refl
    · exact e3
    · exact e4
    · exact e3.trans e6
    · exact False.elim ((intSpaceCodir1_lt_intSpaceS.trans intSpaceS_lt_intSpaceB).not_ge hle)
    · exact False.elim (not_intSpaceB_le_intSpaceSucc hle)
    · exact False.elim (intSpaceS_lt_intSpaceB.not_ge hle)
    · exact .refl
    · exact False.elim (not_intSpaceB_le_intSpaceC hle)
    · exact e6
    · exact False.elim ((intSpaceCodir1_lt_intSpaceS.trans intSpaceS_lt_intSpaceC).not_ge hle)
    · exact False.elim (intSpaceSucc_lt_intSpaceC.not_ge hle)
    · exact False.elim (intSpaceS_lt_intSpaceC.not_ge hle)
    · exact False.elim (not_intSpaceC_le_intSpaceB hle)
    · exact .refl
    · exact e7
    · exact False.elim ((intSpaceCodir1_lt_intSpaceS.trans
        (intSpaceS_lt_intSpaceB.trans intSpaceB_lt_intSpaceOrder)).not_ge hle)
    · exact False.elim ((intSpaceSucc_lt_intSpaceC.trans intSpaceC_lt_intSpaceOrder).not_ge hle)
    · exact False.elim ((intSpaceS_lt_intSpaceB.trans intSpaceB_lt_intSpaceOrder).not_ge hle)
    · exact False.elim (intSpaceB_lt_intSpaceOrder.not_ge hle)
    · exact False.elim (intSpaceC_lt_intSpaceOrder.not_ge hle)
    · exact .refl
  · intro hrt; clear h₁ h₂
    induction hrt with
    | refl => exact le_rfl
    | tail _ hstep ih => exact ih.trans (diagramEdge_imp_lt hstep).le

/-- Corollary (`main.tex:120`): the equipollence space `intSpaceE` coincides with `intSpaceB` and
therefore lies in `[intSpaceCodir1, intSpaceOrder]`. -/
theorem intSpaceE_mem_sublattice :
    intSpaceE = intSpaceB ∧ intSpaceCodir1 ≤ intSpaceE ∧ intSpaceE ≤ intSpaceOrder := by
  refine ⟨intSpaceE_eq_intSpaceB, ?_, ?_⟩
  · rw [intSpaceE_eq_intSpaceB]; exact intSpaceCodir1_le_intSpaceS.trans intSpaceS_le_intSpaceB
  · rw [intSpaceE_eq_intSpaceB]; exact intSpaceB_le_intSpaceOrder

/-- Non-vacuity witness for `mainTheorem_m_sen`: the 6 spaces of `lattice2-1.png` are pairwise
distinct and all inhabit the interval `[intSpaceCodir1, intSpaceOrder]`. -/
theorem main_theorem_nonvacuity :
    ([intSpaceCodir1, intSpaceSucc, intSpaceS, intSpaceB, intSpaceC, intSpaceOrder] :
        List (DefinabilitySpace Language.strictOrder ℤ)).Nodup ∧
      ∀ 𝒟 ∈ ([intSpaceCodir1, intSpaceSucc, intSpaceS, intSpaceB, intSpaceC, intSpaceOrder] :
        List (DefinabilitySpace Language.strictOrder ℤ)),
        intSpaceCodir1 ≤ 𝒟 ∧ 𝒟 ≤ intSpaceOrder := by
  refine ⟨?_, fun 𝒟 h𝒟 ↦ (mainTheorem_m_sen 𝒟).mpr (by simpa [List.mem_cons] using h𝒟)⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true]
  exact ⟨⟨intSpaceCodir1_lt_intSpaceSucc.ne, intSpaceCodir1_lt_intSpaceS.ne,
      (intSpaceCodir1_lt_intSpaceS.trans intSpaceS_lt_intSpaceB).ne,
      (intSpaceCodir1_lt_intSpaceS.trans intSpaceS_lt_intSpaceC).ne,
      (intSpaceCodir1_lt_intSpaceS.trans
        (intSpaceS_lt_intSpaceB.trans intSpaceB_lt_intSpaceOrder)).ne⟩,
    ⟨fun h ↦ not_intSpaceSucc_le_intSpaceS h.le,
      fun h ↦ not_intSpaceSucc_le_intSpaceB h.le,
      intSpaceSucc_lt_intSpaceC.ne,
      (intSpaceSucc_lt_intSpaceC.trans intSpaceC_lt_intSpaceOrder).ne⟩,
    ⟨intSpaceS_lt_intSpaceB.ne, intSpaceS_lt_intSpaceC.ne,
      (intSpaceS_lt_intSpaceB.trans intSpaceB_lt_intSpaceOrder).ne⟩,
    ⟨fun h ↦ not_intSpaceB_le_intSpaceC h.le, intSpaceB_lt_intSpaceOrder.ne⟩,
    intSpaceC_lt_intSpaceOrder.ne⟩

end MainTheoremAndDiagram

end Papers.arxiv_2411_18181
