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

public import PaperLib.ModelTheory.Saturation.Basic
public import PaperLib.ModelTheory.Semantics.Lindenbaum.StoneDuality
public import Papers.arxiv_2411_18181.StrictOrderDefs

import Mathlib.Topology.Connected.Separation
import all Papers.arxiv_2411_18181.StrictOrderDefs

/-!
# Definability Spaces, Order-Relation Reductions, and Proposition 1 (`sen`)

Establishes the Huntington-relation inclusions `S ≤ B`, `S ≤ C`, `B ≤ <`, `C ≤ <` and the
equivalence `E ≡ B` on linear orders without endpoints (`ℚ`, `ℤ`, `ℚ ×ₗ ℤ`), develops the
transfer isomorphism `transferSpaceOrderIso` of definability spaces along elementary embeddings
(specializing `intSpace*` to `qzSpace*`), proves $\aleph_0$-saturation inheritance for
`familyStructure`, and establishes Proposition 1 (`sen`): the anti-isomorphism between
`DefinabilitySpace L M` and the automorphism groups on a countable $\aleph_0$-saturated
elementary extension `M*`.

## Main declarations

- `ratSpaceE`, `ofRel_sepRel_le_betweenRel`, `ofRel_sepRel_le_cycleRel`,
  `ofRel_betweenRel_le_ltRel`, `ofRel_cycleRel_le_ltRel`,
  `ofRel_betweenRel_le_equipollenceRel`, `ofRel_equipollenceRel_le_betweenRel`,
  `ofRel_equipollenceRel_eq_betweenRel`, `ratSpaceE_eq_ratSpaceB`, `intSpaceE_eq_intSpaceB`,
  `qzSpaceE_eq_qzSpaceB`: Huntington inclusions and `E ≡ B` on `ℚ`, `ℤ`, `ℚ ×ₗ ℤ`.
- `transferSpace`, `pullbackSpace`, `transferSpaceOrderIso`, `transferSpace_ofFormula`,
  `transferSpace_intSpaceCodir1` .. `transferSpace_intSpaceE`: elementary transfer.
- `isLambdaSaturated_familyStructure`, `exists_typeOf_eq_of_isLambdaSaturated`,
  `autGroupSpace_le_imp_le`, `DefinabilitySpace.le_iff_autGroupSpace_le`,
  `autGroupSpace_transfer_le_iff`, `autGroupSpace_transfer_eq_iff`, `proposition1_sen`:
  Proposition 1 (`sen`) via compactness and Stone duality.

## Source correspondence

- `main.tex:95, 101, 120`: inclusions `S ≤ B`, `S ≤ C`, `B ≤ <`, `C ≤ <`, and `E ≡ B`.
- `main.tex:135, 141-143, 152-155`: transfer and Proposition 1 (`sen`).
-/

public section

namespace Papers.arxiv_2411_18181

open FirstOrder FirstOrder.Language Set

universe u v w w'

/-! ### 1. Huntington Inclusions and `E ≡ B` -/

section OrderSpaceRelations

attribute [local instance] strictOrderStructure

private lemma realize_relFormula {L : FirstOrder.Language.{u, v}} {M : Type*} [L.Structure M]
    (𝒟 : DefinabilitySpace L M) {m n : ℕ} (rS : (familyLanguage 𝒟.carrier).Relations m)
    (f : Fin m → Fin n) (x : Fin n → M) :
    @Formula.Realize (familyLanguage 𝒟.carrier) M (familyStructure 𝒟.carrier) (Fin n)
      (Relations.formula rS (fun i ↦ Term.var (f i))) x ↔
      (fun i ↦ x (f i)) ∈ rS.1 := by
  let _ := familyStructure 𝒟.carrier
  rw [Formula.realize_rel]
  simp only [Term.realize_var, familyStructure_relMap]

private lemma realize_relBoundedFormula {L : FirstOrder.Language.{u, v}} {M : Type*}
    [L.Structure M] (𝒟 : DefinabilitySpace L M) {m n k : ℕ}
    (rS : (familyLanguage 𝒟.carrier).Relations m) (f : Fin m → Fin n ⊕ Fin k)
    (v : Fin n → M) (xs : Fin k → M) :
    @BoundedFormula.Realize (familyLanguage 𝒟.carrier) M (familyStructure 𝒟.carrier)
      (Fin n) k (Relations.boundedFormula rS (fun i ↦ Term.var (f i))) v xs ↔
      (fun i ↦ Sum.elim v xs (f i)) ∈ rS.1 := by
  let _ := familyStructure 𝒟.carrier
  rw [BoundedFormula.realize_rel]
  simp only [Term.realize_var, familyStructure_relMap]

private lemma ofRel_le_of_formula {α : Type*} [LinearOrder α] {m n : ℕ}
    {R : Set (Fin m → α)} {S : Set (Fin n → α)}
    (hR : @Set.Definable α ∅ Language.strictOrder (strictOrderStructure α) (Fin m) R)
    (hS : @Set.Definable α ∅ Language.strictOrder (strictOrderStructure α) (Fin n) S)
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

/-- Equipollence definability space `E` on `(ℚ, <)`. -/
noncomputable def ratSpaceE :
    @DefinabilitySpace Language.strictOrder ℚ (strictOrderStructure ℚ) :=
  @DefinabilitySpace.ofRel Language.strictOrder ℚ (strictOrderStructure ℚ) 4
    (equipollenceRelSet ℚ) (definable_equipollenceRelSet ℚ)

/-- Definitional expansion of `ratSpaceE`. -/
lemma ratSpaceE_def : ratSpaceE =
    DefinabilitySpace.ofRel (equipollenceRelSet ℚ) (definable_equipollenceRelSet ℚ) := by
  rw [ratSpaceE]

/-- Separation `S` lies in the betweenness definability space `B` on any linear order. -/
theorem ofRel_sepRel_le_betweenRel {α : Type*} [LinearOrder α] :
    DefinabilitySpace.ofRel (sepRelSet α) (definable_sepRelSet α) ≤
      DefinabilitySpace.ofRel (betweenRelSet α) (definable_betweenRelSet α) := by
  let 𝒟 := DefinabilitySpace.ofRel (betweenRelSet α) (definable_betweenRelSet α)
  let _ := familyStructure 𝒟.carrier
  let rB : (familyLanguage 𝒟.carrier).Relations 3 :=
    ⟨betweenRelSet α, DefinabilitySpace.mem_ofRel_self _ _⟩
  let b (i j k : Fin 4) : (familyLanguage 𝒟.carrier).Formula (Fin 4) :=
    Relations.formula rB (fun t ↦ Term.var (![i, j, k] t))
  have hb (i j k : Fin 4) (x : Fin 4 → α) :
      BoundedFormula.Realize (b i j k) x default ↔ betweenRel (x i) (x j) (x k) := by
    change (b i j k).Realize x ↔ _
    rw [realize_relFormula 𝒟 rB ![i, j, k] x, mem_betweenRelSet_iff]; rfl
  refine ofRel_le_of_formula _ _ ((b 0 1 2 ⊔ b 0 3 2) ⊓ (b 1 0 3 ⊔ b 1 2 3)) fun x ↦ ?_
  simp only [mem_sepRelSet_iff, sepRel_iff, Formula.Realize, BoundedFormula.realize_inf,
    BoundedFormula.realize_sup]
  rw [hb 0 1 2 x, hb 0 3 2 x, hb 1 0 3 x, hb 1 2 3 x]

/-- Separation `S` lies in the cyclic-order definability space `C` on any linear order. -/
theorem ofRel_sepRel_le_cycleRel {α : Type*} [LinearOrder α] :
    DefinabilitySpace.ofRel (sepRelSet α) (definable_sepRelSet α) ≤
      DefinabilitySpace.ofRel (cycleRelSet α) (definable_cycleRelSet α) := by
  let 𝒟 := DefinabilitySpace.ofRel (cycleRelSet α) (definable_cycleRelSet α)
  let _ := familyStructure 𝒟.carrier
  let rC : (familyLanguage 𝒟.carrier).Relations 3 :=
    ⟨cycleRelSet α, DefinabilitySpace.mem_ofRel_self _ _⟩
  let c (i j k : Fin 4) : (familyLanguage 𝒟.carrier).Formula (Fin 4) :=
    Relations.formula rC (fun t ↦ Term.var (![i, j, k] t))
  have hc (i j k : Fin 4) (x : Fin 4 → α) :
      BoundedFormula.Realize (c i j k) x default ↔ cycleRel (x i) (x j) (x k) := by
    change (c i j k).Realize x ↔ _
    rw [realize_relFormula 𝒟 rC ![i, j, k] x, mem_cycleRelSet_iff]; rfl
  refine ofRel_le_of_formula _ _ ((c 0 1 2 ⊓ c 0 2 3) ⊔ (c 0 3 2 ⊓ c 0 2 1)) fun x ↦ ?_
  simp only [mem_sepRelSet_iff, sepRel_iff_cycleRel, Formula.Realize,
    BoundedFormula.realize_sup, BoundedFormula.realize_inf]
  rw [hc 0 1 2 x, hc 0 2 3 x, hc 0 3 2 x, hc 0 2 1 x]

/-- Betweenness `B` lies in the strict-order definability space `<` on any linear order. -/
theorem ofRel_betweenRel_le_ltRel {α : Type*} [LinearOrder α] :
    DefinabilitySpace.ofRel (betweenRelSet α) (definable_betweenRelSet α) ≤
      DefinabilitySpace.ofRel (ltRelSet α) (definable_ltRelSet α) := by
  let 𝒟 := DefinabilitySpace.ofRel (ltRelSet α) (definable_ltRelSet α)
  let _ := familyStructure 𝒟.carrier
  let rLt : (familyLanguage 𝒟.carrier).Relations 2 :=
    ⟨ltRelSet α, DefinabilitySpace.mem_ofRel_self _ _⟩
  let ltF (i j : Fin 3) : (familyLanguage 𝒟.carrier).Formula (Fin 3) :=
    Relations.formula rLt (fun t ↦ Term.var (![i, j] t))
  have hltF (i j : Fin 3) (x : Fin 3 → α) :
      BoundedFormula.Realize (ltF i j) x default ↔ x i < x j := by
    change (ltF i j).Realize x ↔ _
    rw [realize_relFormula 𝒟 rLt ![i, j] x, mem_ltRelSet_iff]; rfl
  refine ofRel_le_of_formula _ _ ((ltF 0 1 ⊓ ltF 1 2) ⊔ (ltF 2 1 ⊓ ltF 1 0)) fun x ↦ ?_
  simp only [mem_betweenRelSet_iff, betweenRel_iff, Formula.Realize,
    BoundedFormula.realize_sup, BoundedFormula.realize_inf]
  rw [hltF 0 1 x, hltF 1 2 x, hltF 2 1 x, hltF 1 0 x]

/-- Cyclic order `C` lies in the strict-order definability space `<` on any linear order. -/
theorem ofRel_cycleRel_le_ltRel {α : Type*} [LinearOrder α] :
    DefinabilitySpace.ofRel (cycleRelSet α) (definable_cycleRelSet α) ≤
      DefinabilitySpace.ofRel (ltRelSet α) (definable_ltRelSet α) := by
  let 𝒟 := DefinabilitySpace.ofRel (ltRelSet α) (definable_ltRelSet α)
  let _ := familyStructure 𝒟.carrier
  let rLt : (familyLanguage 𝒟.carrier).Relations 2 :=
    ⟨ltRelSet α, DefinabilitySpace.mem_ofRel_self _ _⟩
  let ltF (i j : Fin 3) : (familyLanguage 𝒟.carrier).Formula (Fin 3) :=
    Relations.formula rLt (fun t ↦ Term.var (![i, j] t))
  have hltF (i j : Fin 3) (x : Fin 3 → α) :
      BoundedFormula.Realize (ltF i j) x default ↔ x i < x j := by
    change (ltF i j).Realize x ↔ _
    rw [realize_relFormula 𝒟 rLt ![i, j] x, mem_ltRelSet_iff]; rfl
  refine ofRel_le_of_formula _ _
    ((ltF 0 1 ⊓ ltF 1 2) ⊔ (ltF 1 2 ⊓ ltF 2 0) ⊔ (ltF 2 0 ⊓ ltF 0 1)) fun x ↦ ?_
  simp only [mem_cycleRelSet_iff, cycleRel_iff, Formula.Realize,
    BoundedFormula.realize_sup, BoundedFormula.realize_inf]
  rw [hltF 0 1 x, hltF 1 2 x, hltF 2 0 x, or_assoc]

/-- Betweenness `B` lies in the equipollence definability space `E` on any linear order. -/
theorem ofRel_betweenRel_le_equipollenceRel {α : Type*} [LinearOrder α] :
    DefinabilitySpace.ofRel (betweenRelSet α) (definable_betweenRelSet α) ≤
      DefinabilitySpace.ofRel (equipollenceRelSet α) (definable_equipollenceRelSet α) := by
  let 𝒟 := DefinabilitySpace.ofRel (equipollenceRelSet α) (definable_equipollenceRelSet α)
  let rE : (familyLanguage 𝒟.carrier).Relations 4 :=
    ⟨equipollenceRelSet α, DefinabilitySpace.mem_ofRel_self _ _⟩
  refine ofRel_le_of_formula _ _ (Relations.formula rE (fun t ↦ Term.var (![0, 1, 1, 2] t)))
    fun x ↦ ?_
  rw [mem_betweenRelSet_iff, realize_relFormula 𝒟 rE ![0, 1, 1, 2] x, mem_equipollenceRelSet_iff]
  change betweenRel (x 0) (x 1) (x 2) ↔ equipollenceRel (x 0) (x 1) (x 1) (x 2)
  simp only [betweenRel_iff, equipollenceRel_iff]; tauto

/-- Equipollence `E` lies in the betweenness definability space `B` on any linear order without
endpoints (`[NoMinOrder α] [NoMaxOrder α]`). -/
theorem ofRel_equipollenceRel_le_betweenRel {α : Type*} [LinearOrder α] [NoMinOrder α]
    [NoMaxOrder α] :
    DefinabilitySpace.ofRel (equipollenceRelSet α) (definable_equipollenceRelSet α) ≤
      DefinabilitySpace.ofRel (betweenRelSet α) (definable_betweenRelSet α) := by
  rw [DefinabilitySpace.ofRel_le_iff]
  let 𝒟 := DefinabilitySpace.ofRel (betweenRelSet α) (definable_betweenRelSet α)
  apply 𝒟.mem_of_definable
  let _ := familyStructure 𝒟.carrier
  rw [@Set.empty_definable_iff α (familyLanguage 𝒟.carrier) (familyStructure 𝒟.carrier) _ _]
  let rB : (familyLanguage 𝒟.carrier).Relations 3 :=
    ⟨betweenRelSet α, DefinabilitySpace.mem_ofRel_self _ _⟩
  let b (u₀ u₁ u₂ : Fin 4 ⊕ Fin 1) : (familyLanguage 𝒟.carrier).BoundedFormula (Fin 4) 1 :=
    Relations.boundedFormula rB (fun t ↦ Term.var (![u₀, u₁, u₂] t))
  have hb (u₀ u₁ u₂ : Fin 4 ⊕ Fin 1) (v : Fin 4 → α) (x : α) :
      (b u₀ u₁ u₂).Realize v ![x] ↔
        betweenRel (Sum.elim v ![x] u₀) (Sum.elim v ![x] u₁) (Sum.elim v ![x] u₂) := by
    rw [realize_relBoundedFormula 𝒟 rB ![u₀, u₁, u₂] v (![x])]
    change (fun i ↦ Sum.elim v ![x] (![u₀, u₁, u₂] i)) ∈ betweenRelSet α ↔ _
    rw [mem_betweenRelSet_iff]; rfl
  let pairs : List (Fin 4 × Fin 4) := List.finRange 4 ×ˢ List.finRange 4
  let guard : (familyLanguage 𝒟.carrier).BoundedFormula (Fin 4) 1 :=
    (pairs.map fun p ↦ ∼(b (Sum.inl p.1) (Sum.inr 0) (Sum.inl p.2))).foldr (· ⊓ ·) ⊤
  let φ : (familyLanguage 𝒟.carrier).Formula (Fin 4) :=
    (guard ⊓ b (Sum.inl 0) (Sum.inl 1) (Sum.inr 0) ⊓
      b (Sum.inl 2) (Sum.inl 3) (Sum.inr 0)).ex
  refine ⟨φ, Set.ext fun v ↦ ?_⟩
  simp only [mem_ofPred_eq, mem_equipollenceRelSet_iff, equipollenceRel_iff, φ, Formula.Realize,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf, guard,
    BoundedFormula.realize_foldr_inf, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, BoundedFormula.realize_not]
  have hsn : ∀ x : α, Fin.snoc default x = ![x] := fun x ↦ by ext i; fin_cases i; rfl
  constructor
  · rintro (⟨h01, h23⟩ | ⟨h10, h32⟩)
    · obtain ⟨x, hx⟩ := exists_gt (max (max (v 0) (v 1)) (max (v 2) (v 3)))
      have hvx : ∀ i : Fin 4, v i < x :=
        fun i ↦ lt_of_le_of_lt (by fin_cases i <;> simp [le_max_iff]) hx
      refine ⟨x, ⟨⟨fun p _ ↦ ?_, by
        rw [hsn x, hb]; exact betweenRel_iff.mpr (Or.inl ⟨h01, hvx 1⟩)⟩,
        by rw [hsn x, hb]; exact betweenRel_iff.mpr (Or.inl ⟨h23, hvx 3⟩)⟩⟩
      rw [hsn x, hb]
      simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_fin_one, betweenRel_iff]
      rintro (⟨_, h⟩ | ⟨_, h⟩)
      · exact (hvx p.2).asymm h
      · exact (hvx p.1).asymm h
    · obtain ⟨x, hx⟩ := exists_lt (min (min (v 0) (v 1)) (min (v 2) (v 3)))
      have hxv : ∀ i : Fin 4, x < v i :=
        fun i ↦ lt_of_lt_of_le hx (by fin_cases i <;> simp [min_le_iff])
      refine ⟨x, ⟨⟨fun p _ ↦ ?_, by
        rw [hsn x, hb]; exact betweenRel_iff.mpr (Or.inr ⟨hxv 1, h10⟩)⟩,
        by rw [hsn x, hb]; exact betweenRel_iff.mpr (Or.inr ⟨hxv 3, h32⟩)⟩⟩
      rw [hsn x, hb]
      simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_fin_one, betweenRel_iff]
      rintro (⟨h, _⟩ | ⟨h, _⟩)
      · exact (hxv p.1).asymm h
      · exact (hxv p.2).asymm h
  · rintro ⟨x, ⟨hguard, h01⟩, h23⟩
    rw [hsn x, hb] at h01 h23
    simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_fin_one, betweenRel_iff] at h01 h23
    have hnb (i j : Fin 4) : ¬ betweenRel (v i) x (v j) := by
      have hp : (i, j) ∈ pairs :=
        List.mem_product.mpr ⟨List.mem_finRange i, List.mem_finRange j⟩
      have h := hguard (i, j) hp; rwa [hsn x, hb] at h
    rcases h01 with ⟨ha1, hb1⟩ | ⟨hb1, ha1⟩ <;> rcases h23 with ⟨hc2, hd2⟩ | ⟨hd2, hc2⟩
    · exact Or.inl ⟨ha1, hc2⟩
    · exact False.elim (hnb 0 2 (betweenRel_iff.mpr (Or.inl ⟨ha1.trans hb1, hd2.trans hc2⟩)))
    · exact False.elim (hnb 2 0 (betweenRel_iff.mpr (Or.inl ⟨hc2.trans hd2, hb1.trans ha1⟩)))
    · exact Or.inr ⟨ha1, hc2⟩

/-- Equipollence `E` and betweenness `B` generate the exact same definability space on any
linear order without endpoints (`[NoMinOrder α] [NoMaxOrder α]`). -/
theorem ofRel_equipollenceRel_eq_betweenRel {α : Type*} [LinearOrder α] [NoMinOrder α]
    [NoMaxOrder α] :
    DefinabilitySpace.ofRel (equipollenceRelSet α) (definable_equipollenceRelSet α) =
      DefinabilitySpace.ofRel (betweenRelSet α) (definable_betweenRelSet α) :=
  le_antisymm ofRel_equipollenceRel_le_betweenRel ofRel_betweenRel_le_equipollenceRel

/-- On `(ℚ, <)`, equipollence `E` and betweenness `B` generate the same definability space. -/
theorem ratSpaceE_eq_ratSpaceB : ratSpaceE = ratSpaceB := by
  rw [ratSpaceE_def]; exact ofRel_equipollenceRel_eq_betweenRel

/-- On `(ℤ, <)`, equipollence `E` and betweenness `B` generate the same definability space. -/
theorem intSpaceE_eq_intSpaceB : intSpaceE = intSpaceB := ofRel_equipollenceRel_eq_betweenRel

/-- On `(ℚ ×ₗ ℤ, <)`, equipollence `E` and betweenness `B` generate the same space. -/
theorem qzSpaceE_eq_qzSpaceB : qzSpaceE = qzSpaceB := by
  have hmin : NoMinOrder (ℚ ×ₗ ℤ) := ⟨fun x ↦ ⟨qzMk (qzFst x) (qzSnd x - 1), by
    rw [qz_lt_iff, qzFst_qzMk, qzSnd_qzMk]; exact Or.inr ⟨rfl, by omega⟩⟩⟩
  have hmax : NoMaxOrder (ℚ ×ₗ ℤ) := ⟨fun x ↦ ⟨qzMk (qzFst x) (qzSnd x + 1), by
    rw [qz_lt_iff, qzFst_qzMk, qzSnd_qzMk]; exact Or.inr ⟨rfl, by omega⟩⟩⟩
  exact ofRel_equipollenceRel_eq_betweenRel

/-- On `(ℚ, <)`, `ratSpaceS ≤ ratSpaceB`. -/
theorem ratSpaceS_le_ratSpaceB : ratSpaceS ≤ ratSpaceB := ofRel_sepRel_le_betweenRel

/-- On `(ℚ, <)`, `ratSpaceS ≤ ratSpaceC`. -/
theorem ratSpaceS_le_ratSpaceC : ratSpaceS ≤ ratSpaceC := ofRel_sepRel_le_cycleRel

/-- On `(ℚ, <)`, `ratSpaceB ≤ ratSpaceOrder`. -/
theorem ratSpaceB_le_ratSpaceOrder : ratSpaceB ≤ ratSpaceOrder := ofRel_betweenRel_le_ltRel

/-- On `(ℚ, <)`, `ratSpaceC ≤ ratSpaceOrder`. -/
theorem ratSpaceC_le_ratSpaceOrder : ratSpaceC ≤ ratSpaceOrder := ofRel_cycleRel_le_ltRel

/-- On `(ℤ, <)`, `intSpaceS ≤ intSpaceB`. -/
theorem intSpaceS_le_intSpaceB : intSpaceS ≤ intSpaceB := ofRel_sepRel_le_betweenRel

/-- On `(ℤ, <)`, `intSpaceS ≤ intSpaceC`. -/
theorem intSpaceS_le_intSpaceC : intSpaceS ≤ intSpaceC := ofRel_sepRel_le_cycleRel

/-- On `(ℤ, <)`, `intSpaceB ≤ intSpaceOrder`. -/
theorem intSpaceB_le_intSpaceOrder : intSpaceB ≤ intSpaceOrder := ofRel_betweenRel_le_ltRel

/-- On `(ℤ, <)`, `intSpaceC ≤ intSpaceOrder`. -/
theorem intSpaceC_le_intSpaceOrder : intSpaceC ≤ intSpaceOrder := ofRel_cycleRel_le_ltRel

/-- On `(ℚ ×ₗ ℤ, <)`, `qzSpaceS ≤ qzSpaceB`. -/
theorem qzSpaceS_le_qzSpaceB : qzSpaceS ≤ qzSpaceB := ofRel_sepRel_le_betweenRel

/-- On `(ℚ ×ₗ ℤ, <)`, `qzSpaceS ≤ qzSpaceC`. -/
theorem qzSpaceS_le_qzSpaceC : qzSpaceS ≤ qzSpaceC := ofRel_sepRel_le_cycleRel

/-- On `(ℚ ×ₗ ℤ, <)`, `qzSpaceB ≤ qzSpaceOrder`. -/
theorem qzSpaceB_le_qzSpaceOrder : qzSpaceB ≤ qzSpaceOrder := ofRel_betweenRel_le_ltRel

/-- On `(ℚ ×ₗ ℤ, <)`, `qzSpaceC ≤ qzSpaceOrder`. -/
theorem qzSpaceC_le_qzSpaceOrder : qzSpaceC ≤ qzSpaceOrder := ofRel_cycleRel_le_ltRel

end OrderSpaceRelations

/-! ### 2. Transfer of Definability Spaces Along Elementary Embeddings -/

section TransferSpaces

private def transferFamily {L : FirstOrder.Language.{u, v}} (M N : Type*)
    [L.Structure M] [L.Structure N] (𝒟 : DefinabilitySpace L M) :
    ∀ n : ℕ, Set (Set (Fin n → N)) :=
  fun n ↦ { S | ∃ φ : L.Formula (Fin n),
    S = Set.ofPred φ.Realize ∧ Set.ofPred (φ.Realize : (Fin n → M) → Prop) ∈ 𝒟.carrier n }

private lemma transferFamily_definable {L : FirstOrder.Language.{u, v}} (M N : Type*)
    [L.Structure M] [L.Structure N] (𝒟 : DefinabilitySpace L M) :
    ∀ {n : ℕ} {S : Set (Fin n → N)}, S ∈ transferFamily M N 𝒟 n → (∅ : Set N).Definable L S := by
  rintro n S ⟨φ, rfl, _⟩
  exact (@Set.empty_definable_iff N L _ (Fin n) _).mpr ⟨φ, rfl⟩

private def substFamilyTerm {L : FirstOrder.Language.{u, v}} {P : Type*}
    {ℬ : ∀ n : ℕ, Set (Set (Fin n → P))} {γ : Type*} :
    (familyLanguage ℬ).Term γ → L.Term γ
  | .var x => .var x
  | .func f _ => Empty.elim f

private noncomputable def substFamilyBd {L : FirstOrder.Language.{u, v}} {P : Type*}
    (ℬ : ∀ n : ℕ, Set (Set (Fin n → P)))
    (wit : ∀ {n : ℕ} (R : Set (Fin n → P)), R ∈ ℬ n → L.Formula (Fin n)) {α : Type*} :
    ∀ {k : ℕ}, (familyLanguage ℬ).BoundedFormula α k → L.BoundedFormula α k
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (substFamilyTerm t₁) (substFamilyTerm t₂)
  | k, .rel R ts =>
      ((((wit R.1 R.2).subst fun i ↦ substFamilyTerm (ts i)).relabel id).castLE
        (Nat.add_zero k).le)
  | _, .imp φ ψ => (substFamilyBd ℬ wit φ).imp (substFamilyBd ℬ wit ψ)
  | _, .all φ => (substFamilyBd ℬ wit φ).all

private lemma realize_substFamilyBd {L : FirstOrder.Language.{u, v}} {P Q : Type*}
    [L.Structure Q] (ℬ : ∀ n : ℕ, Set (Set (Fin n → P)))
    (ℬQ : ∀ n : ℕ, Set (Set (Fin n → Q)))
    (wit : ∀ {n : ℕ} (R : Set (Fin n → P)), R ∈ ℬ n → L.Formula (Fin n))
    (onRel : ⦃n : ℕ⦄ → (familyLanguage ℬ).Relations n → (familyLanguage ℬQ).Relations n)
    (hwit : ∀ {n : ℕ} (R : (familyLanguage ℬ).Relations n) (x : Fin n → Q),
      (wit R.1 R.2).Realize x ↔ x ∈ (onRel R).1)
    {α : Type*} : ∀ {k : ℕ} (φ : (familyLanguage ℬ).BoundedFormula α k)
      (v : α → Q) (xs : Fin k → Q),
      (substFamilyBd ℬ wit φ).Realize v xs ↔
        @BoundedFormula.Realize (familyLanguage ℬQ) Q (familyStructure ℬQ) α k
          (({ onFunction := fun {_} f ↦ Empty.elim f, onRelation := onRel } :
            familyLanguage ℬ →ᴸ familyLanguage ℬQ).onBoundedFormula φ) v xs
  | _, .falsum, _, _ => Iff.rfl
  | _, .equal t₁ t₂, v, xs => by
      simp only [substFamilyBd, LHom.onBoundedFormula, BoundedFormula.realize_bdEqual]
      cases t₁ <;> cases t₂ <;> first | exact Empty.elim ‹_› | rfl
  | k, .rel R ts, v, xs => by
      simp only [substFamilyBd, LHom.onBoundedFormula,
        BoundedFormula.realize_castLE_of_eq (Nat.add_zero k), BoundedFormula.realize_relabel,
        BoundedFormula.realize_subst, BoundedFormula.realize_rel, familyStructure_relMap]
      have hts : ∀ i : Fin _,
          @Term.realize L Q _ _
            (Sum.elim v ((xs ∘ Fin.cast (Nat.add_zero k)) ∘ Fin.castAdd 0) ∘ id)
            (@substFamilyTerm L P ℬ _ (ts i)) =
          @Term.realize (familyLanguage ℬQ) Q (familyStructure ℬQ) _ (Sum.elim v xs)
            (({ onFunction := fun {_} f ↦ Empty.elim f, onRelation := onRel } :
              familyLanguage ℬ →ᴸ familyLanguage ℬQ).onTerm (ts i)) := fun i ↦ by
        cases hti : ts i with
        | var j => rcases j with j | j <;> rfl
        | func f _ => exact Empty.elim f
      rw [← hwit R _]
      exact iff_of_eq (congrArg₂ (BoundedFormula.Realize (wit R.1 R.2))
        (funext hts) (Subsingleton.elim _ _))
  | _, .imp φ ψ, v, xs => by
      simp only [substFamilyBd, LHom.onBoundedFormula, BoundedFormula.realize_imp]
      exact imp_congr (realize_substFamilyBd ℬ ℬQ wit onRel hwit φ v xs)
        (realize_substFamilyBd ℬ ℬQ wit onRel hwit ψ v xs)
  | _, .all φ, v, xs => by
      simp only [substFamilyBd, LHom.onBoundedFormula, BoundedFormula.realize_all]
      exact forall_congr' fun a ↦
        realize_substFamilyBd ℬ ℬQ wit onRel hwit φ v (Fin.snoc xs a)

private lemma mem_generatedSpace_transferFamily_iff {L : FirstOrder.Language.{u, v}}
    {M N : Type*} [L.Structure M] [L.Structure N] (𝒟 : DefinabilitySpace L M)
    {n : ℕ} {S : Set (Fin n → N)} :
    S ∈ (DefinabilitySpace.generatedSpace (transferFamily M N 𝒟)
        (transferFamily_definable M N 𝒟)).carrier n ↔
      S ∈ transferFamily M N 𝒟 n := by
  constructor
  · intro hS
    classical
    rw [DefinabilitySpace.mem_generatedSpace_iff] at hS
    let _ := familyStructure (transferFamily M N 𝒟)
    rw [@Set.empty_definable_iff N (familyLanguage (transferFamily M N 𝒟))
      (familyStructure (transferFamily M N 𝒟)) _ _] at hS
    obtain ⟨θ, rfl⟩ := hS
    have hw : ∀ {m : ℕ} (T : Set (Fin m → N)), T ∈ transferFamily M N 𝒟 m →
        ∃ φ : L.Formula (Fin m), T = Set.ofPred φ.Realize ∧
          Set.ofPred (φ.Realize : (Fin m → M) → Prop) ∈ 𝒟.carrier m := fun _ h ↦ h
    let wit : ∀ {m : ℕ} (T : Set (Fin m → N)), T ∈ transferFamily M N 𝒟 m → L.Formula (Fin m) :=
      fun T hT ↦ (hw T hT).choose
    refine ⟨substFamilyBd (transferFamily M N 𝒟) wit θ, ?_, ?_⟩
    · ext x
      have hwR : ∀ {m : ℕ} (R : (familyLanguage (transferFamily M N 𝒟)).Relations m)
          (y : Fin m → N), (wit R.1 R.2).Realize y ↔ y ∈ R.1 := fun R y ↦ by
        have h2 : R.1 = Set.ofPred (wit R.1 R.2).Realize := (hw R.1 R.2).choose_spec.1
        exact ⟨fun h ↦ h2 ▸ Set.mem_ofPred_eq.mpr h, fun h ↦ Set.mem_ofPred_eq.mp (h2 ▸ h)⟩
      have hN := realize_substFamilyBd (transferFamily M N 𝒟) (transferFamily M N 𝒟) wit
        (fun {_} R ↦ R) hwR θ x ![]
      have hlhom : ({ onFunction := fun {_} f ↦ Empty.elim f, onRelation := fun {_} R ↦ R } :
            familyLanguage (transferFamily M N 𝒟) →ᴸ
              familyLanguage (transferFamily M N 𝒟)) =
          LHom.id (familyLanguage (transferFamily M N 𝒟)) := by
        ext <;> first | exact Empty.elim ‹_› | rfl
      rw [hlhom, LHom.id_onBoundedFormula] at hN; rw [Set.mem_ofPred_eq]; exact hN.symm
    · let onRel : ⦃m : ℕ⦄ → (familyLanguage (transferFamily M N 𝒟)).Relations m →
          (familyLanguage 𝒟.carrier).Relations m := fun {_} R ↦
        ⟨Set.ofPred ((wit R.1 R.2).Realize : (Fin _ → M) → Prop), (hw R.1 R.2).choose_spec.2⟩
      let ϕ : familyLanguage (transferFamily M N 𝒟) →ᴸ familyLanguage 𝒟.carrier :=
        { onFunction := fun {_} f ↦ Empty.elim f, onRelation := onRel }
      apply 𝒟.mem_of_definable; let _ := familyStructure 𝒟.carrier
      rw [@Set.empty_definable_iff M (familyLanguage 𝒟.carrier) (familyStructure 𝒟.carrier) _ _]
      refine ⟨ϕ.onFormula θ, Set.ext fun x ↦ ?_⟩
      simp only [Set.mem_ofPred_eq]
      exact realize_substFamilyBd (transferFamily M N 𝒟) 𝒟.carrier wit onRel
        (fun _ _ ↦ Iff.rfl) θ x ![]
  · exact DefinabilitySpace.subset_generatedSpace (transferFamily_definable M N 𝒟)

private lemma sat_iff_ofPred_eq {L : FirstOrder.Language.{u, v}} (P : Type*) [L.Structure P]
    {n : ℕ} (φ ψ : L.Formula (Fin n)) :
    P ⊨ (Formula.relabel (Sum.inr : Fin n → Empty ⊕ Fin n) (φ.iff ψ)).iAlls (Fin n) ↔
      Set.ofPred (φ.Realize : (Fin n → P) → Prop) =
        Set.ofPred (ψ.Realize : (Fin n → P) → Prop) := by
  simp only [Sentence.Realize, Formula.realize_iAlls, Formula.realize_relabel, Set.ext_iff,
    Set.mem_ofPred_eq]
  refine forall_congr' fun x ↦ ?_
  have hcomp : Sum.elim (default : Empty → P) x ∘ Sum.inr = x := by ext i; rfl
  rw [hcomp]; exact BoundedFormula.realize_iff

private lemma elementarilyEquivalent_ofPred_eq_iff {L : FirstOrder.Language.{u, v}} {M N : Type*}
    [L.Structure M] [L.Structure N] (heq : M ≅[L] N) {n : ℕ} (φ ψ : L.Formula (Fin n)) :
    Set.ofPred (φ.Realize : (Fin n → M) → Prop) =
        Set.ofPred (ψ.Realize : (Fin n → M) → Prop) ↔
      Set.ofPred (φ.Realize : (Fin n → N) → Prop) =
        Set.ofPred (ψ.Realize : (Fin n → N) → Prop) :=
  (sat_iff_ofPred_eq M φ ψ).symm.trans ((elementarilyEquivalent_iff.mp heq _).trans
    (sat_iff_ofPred_eq N φ ψ))

/-- Transfer a definability space `𝒟` on `M` along an elementary embedding `e : M ↪ₑ[L] N`. -/
noncomputable def transferSpace {L : FirstOrder.Language.{u, v}} {M N : Type*}
    [L.Structure M] [L.Structure N] (_e : M ↪ₑ[L] N) (𝒟 : DefinabilitySpace L M) :
    DefinabilitySpace L N :=
  DefinabilitySpace.generatedSpace (transferFamily M N 𝒟) (transferFamily_definable M N 𝒟)

/-- Membership in `transferSpace e 𝒟` at arity `n`. -/
theorem mem_transferSpace_iff {L : FirstOrder.Language.{u, v}} {M N : Type*}
    [L.Structure M] [L.Structure N] (e : M ↪ₑ[L] N) (𝒟 : DefinabilitySpace L M)
    {n : ℕ} {S : Set (Fin n → N)} :
    S ∈ (transferSpace e 𝒟).carrier n ↔ ∃ φ : L.Formula (Fin n),
      S = Set.ofPred φ.Realize ∧ Set.ofPred (φ.Realize : (Fin n → M) → Prop) ∈ 𝒟.carrier n :=
  mem_generatedSpace_transferFamily_iff 𝒟

/-- A formula-defined set belongs to `transferSpace e 𝒟` iff its `M`-realization is in `𝒟`. -/
theorem ofPred_mem_transferSpace_iff {L : FirstOrder.Language.{u, v}} {M N : Type*}
    [L.Structure M] [L.Structure N] (e : M ↪ₑ[L] N) (𝒟 : DefinabilitySpace L M)
    {n : ℕ} (φ : L.Formula (Fin n)) :
    Set.ofPred (φ.Realize : (Fin n → N) → Prop) ∈ (transferSpace e 𝒟).carrier n ↔
      Set.ofPred (φ.Realize : (Fin n → M) → Prop) ∈ 𝒟.carrier n := by
  rw [mem_transferSpace_iff]
  exact ⟨fun ⟨ψ, hEq, hψ⟩ ↦
      (elementarilyEquivalent_ofPred_eq_iff e.elementarilyEquivalent φ ψ).mpr hEq ▸ hψ,
    fun hφ ↦ ⟨φ, rfl, hφ⟩⟩

/-- `transferSpace e` is monotone on `DefinabilitySpace L M`. -/
theorem transferSpace_mono {L : FirstOrder.Language.{u, v}} {M N : Type*}
    [L.Structure M] [L.Structure N] (e : M ↪ₑ[L] N) : Monotone (transferSpace e) := by
  intro 𝒟₁ 𝒟₂ h𝒟 n S hS
  rw [mem_transferSpace_iff] at hS ⊢
  rcases hS with ⟨φ, rfl, hφ⟩
  exact ⟨φ, rfl, DefinabilitySpace.le_iff.mp h𝒟 n hφ⟩

/-- Inverse transfer of a definability space `ℰ` on `N` back to `M` along `e : M ↪ₑ[L] N`. -/
noncomputable def pullbackSpace {L : FirstOrder.Language.{u, v}} {M N : Type*}
    [L.Structure M] [L.Structure N] (_e : M ↪ₑ[L] N) (ℰ : DefinabilitySpace L N) :
    DefinabilitySpace L M :=
  DefinabilitySpace.generatedSpace (transferFamily N M ℰ) (transferFamily_definable N M ℰ)

/-- Membership in `pullbackSpace e ℰ` at arity `n`. -/
theorem mem_pullbackSpace_iff {L : FirstOrder.Language.{u, v}} {M N : Type*}
    [L.Structure M] [L.Structure N] (e : M ↪ₑ[L] N) (ℰ : DefinabilitySpace L N)
    {n : ℕ} {R : Set (Fin n → M)} :
    R ∈ (pullbackSpace e ℰ).carrier n ↔ ∃ φ : L.Formula (Fin n),
      R = Set.ofPred φ.Realize ∧ Set.ofPred (φ.Realize : (Fin n → N) → Prop) ∈ ℰ.carrier n :=
  mem_generatedSpace_transferFamily_iff ℰ

/-- `pullbackSpace e` is a left inverse to `transferSpace e`. -/
@[simp] theorem pullbackSpace_transferSpace {L : FirstOrder.Language.{u, v}} {M N : Type*}
    [L.Structure M] [L.Structure N] (e : M ↪ₑ[L] N) (𝒟 : DefinabilitySpace L M) :
    pullbackSpace e (transferSpace e 𝒟) = 𝒟 := by
  ext n R; rw [mem_pullbackSpace_iff]
  refine ⟨fun ⟨φ, hEq, hφ⟩ ↦ hEq ▸ (ofPred_mem_transferSpace_iff e 𝒟 φ).mp hφ, fun hR ↦ ?_⟩
  obtain ⟨φ, hφ⟩ := (@Set.empty_definable_iff M L _ (Fin n) _).mp (𝒟.definable_of_mem hR)
  exact ⟨φ, hφ, (ofPred_mem_transferSpace_iff e 𝒟 φ).mpr (hφ ▸ hR)⟩

/-- `pullbackSpace e` is a right inverse to `transferSpace e`. -/
@[simp] theorem transferSpace_pullbackSpace {L : FirstOrder.Language.{u, v}} {M N : Type*}
    [L.Structure M] [L.Structure N] (e : M ↪ₑ[L] N) (ℰ : DefinabilitySpace L N) :
    transferSpace e (pullbackSpace e ℰ) = ℰ := by
  ext n S; rw [mem_transferSpace_iff]
  constructor
  · rintro ⟨φ, rfl, hφ⟩
    rw [mem_pullbackSpace_iff] at hφ
    rcases hφ with ⟨ψ, hEq, hψ⟩
    rwa [(elementarilyEquivalent_ofPred_eq_iff e.elementarilyEquivalent φ ψ).mp hEq]
  · intro hS
    obtain ⟨φ, hφ⟩ := (@Set.empty_definable_iff N L _ (Fin n) _).mp (ℰ.definable_of_mem hS)
    exact ⟨φ, hφ, (mem_pullbackSpace_iff e ℰ).mpr ⟨φ, rfl, hφ ▸ hS⟩⟩

/-- `e : M ↪ₑ[L] N` induces `DefinabilitySpace L M ≃o DefinabilitySpace L N`. -/
noncomputable def transferSpaceOrderIso {L : FirstOrder.Language.{u, v}} {M N : Type*}
    [L.Structure M] [L.Structure N] (e : M ↪ₑ[L] N) :
    DefinabilitySpace L M ≃o DefinabilitySpace L N where
  toFun := transferSpace e
  invFun := pullbackSpace e
  left_inv := pullbackSpace_transferSpace e
  right_inv := transferSpace_pullbackSpace e
  map_rel_iff' {𝒟₁ 𝒟₂} := by
    refine ⟨fun h n R hR ↦ ?_, fun h ↦ transferSpace_mono e h⟩
    rw [← pullbackSpace_transferSpace e 𝒟₁, mem_pullbackSpace_iff] at hR
    rcases hR with ⟨φ, rfl, hφ⟩
    exact (ofPred_mem_transferSpace_iff e 𝒟₂ φ).mp (DefinabilitySpace.le_iff.mp h n hφ)

/-- Forward evaluation of `transferSpaceOrderIso`. -/
@[simp] theorem transferSpaceOrderIso_apply {L : FirstOrder.Language.{u, v}} {M N : Type*}
    [L.Structure M] [L.Structure N] (e : M ↪ₑ[L] N) (𝒟 : DefinabilitySpace L M) :
    transferSpaceOrderIso e 𝒟 = transferSpace e 𝒟 := by
  rw [transferSpaceOrderIso]; rfl

/-- Inverse evaluation of `transferSpaceOrderIso`. -/
@[simp] theorem transferSpaceOrderIso_symm_apply {L : FirstOrder.Language.{u, v}} {M N : Type*}
    [L.Structure M] [L.Structure N] (e : M ↪ₑ[L] N) (ℰ : DefinabilitySpace L N) :
    (transferSpaceOrderIso e).symm ℰ = pullbackSpace e ℰ := by
  rw [transferSpaceOrderIso]; rfl

/-- Transferring a single-formula space along `e` yields the same formula's space on `N`. -/
theorem transferSpace_ofFormula {L : FirstOrder.Language.{u, v}} {M N : Type*}
    [L.Structure M] [L.Structure N] (e : M ↪ₑ[L] N) {k : ℕ} (φ : L.Formula (Fin k))
    (hM : (∅ : Set M).Definable L {x : Fin k → M | φ.Realize x})
    (hN : (∅ : Set N).Definable L {x : Fin k → N | φ.Realize x}) :
    transferSpace e (DefinabilitySpace.ofRel {x : Fin k → M | φ.Realize x} hM) =
      DefinabilitySpace.ofRel {x : Fin k → N | φ.Realize x} hN := by
  refine le_antisymm ?_ ?_
  · rw [← transferSpaceOrderIso_apply e, ← (transferSpaceOrderIso e).le_symm_apply,
      transferSpaceOrderIso_symm_apply, DefinabilitySpace.ofRel_le_iff, mem_pullbackSpace_iff]
    exact ⟨φ, rfl, DefinabilitySpace.mem_ofRel_self _ hN⟩
  · rw [DefinabilitySpace.ofRel_le_iff]
    exact (ofPred_mem_transferSpace_iff e _ φ).mpr (DefinabilitySpace.mem_ofRel_self _ hM)

private lemma transferSpace_ofRel_of_formula {L : FirstOrder.Language.{u, v}} {M N : Type*}
    [L.Structure M] [L.Structure N] (e : M ↪ₑ[L] N) {k : ℕ} (φ : L.Formula (Fin k))
    {R : Set (Fin k → M)} {S : Set (Fin k → N)}
    (hR : (∅ : Set M).Definable L R) (hS : (∅ : Set N).Definable L S)
    (hRM : R = {x : Fin k → M | φ.Realize x}) (hSN : S = {x : Fin k → N | φ.Realize x}) :
    transferSpace e (DefinabilitySpace.ofRel R hR) = DefinabilitySpace.ofRel S hS := by
  subst hRM; subst hSN
  exact transferSpace_ofFormula e φ hR hS

section StrictOrderTransfer

attribute [local instance] strictOrderStructure

/-- Transferring `intSpaceCodir1` along `e` gives `qzSpaceCodir1`. -/
@[simp] theorem transferSpace_intSpaceCodir1 (e : ℤ ↪ₑ[Language.strictOrder] (ℚ ×ₗ ℤ)) :
    transferSpace e intSpaceCodir1 = qzSpaceCodir1 :=
  transferSpace_ofRel_of_formula e codir1Formula _ _
    (Set.ext codir1IntSet_iff_codir1Formula) (Set.ext codir1QZSet_iff_codir1Formula)

/-- Transferring `intSpaceSucc` along `e` gives `qzSpaceSucc`. -/
@[simp] theorem transferSpace_intSpaceSucc (e : ℤ ↪ₑ[Language.strictOrder] (ℚ ×ₗ ℤ)) :
    transferSpace e intSpaceSucc = qzSpaceSucc :=
  transferSpace_ofRel_of_formula e succFormula _ _
    (Set.ext succIntSet_iff_succFormula) (Set.ext succQZSet_iff_succFormula)

/-- Transferring `intSpaceS` along `e : ℤ ↪ₑ[Language.strictOrder] (ℚ ×ₗ ℤ)` gives `qzSpaceS`. -/
@[simp] theorem transferSpace_intSpaceS (e : ℤ ↪ₑ[Language.strictOrder] (ℚ ×ₗ ℤ)) :
    transferSpace e intSpaceS = qzSpaceS :=
  transferSpace_ofRel_of_formula e sepFormula _ _
    (Set.ext fun x ↦ by simp [mem_sepRelSet_iff]) (Set.ext fun x ↦ by simp [mem_sepRelSet_iff])

/-- Transferring `intSpaceB` along `e : ℤ ↪ₑ[Language.strictOrder] (ℚ ×ₗ ℤ)` gives `qzSpaceB`. -/
@[simp] theorem transferSpace_intSpaceB (e : ℤ ↪ₑ[Language.strictOrder] (ℚ ×ₗ ℤ)) :
    transferSpace e intSpaceB = qzSpaceB :=
  transferSpace_ofRel_of_formula e betweenFormula _ _
    (Set.ext fun x ↦ by simp [mem_betweenRelSet_iff])
    (Set.ext fun x ↦ by simp [mem_betweenRelSet_iff])

/-- Transferring `intSpaceC` along `e : ℤ ↪ₑ[Language.strictOrder] (ℚ ×ₗ ℤ)` gives `qzSpaceC`. -/
@[simp] theorem transferSpace_intSpaceC (e : ℤ ↪ₑ[Language.strictOrder] (ℚ ×ₗ ℤ)) :
    transferSpace e intSpaceC = qzSpaceC :=
  transferSpace_ofRel_of_formula e cycleFormula _ _
    (Set.ext fun x ↦ by simp [mem_cycleRelSet_iff])
    (Set.ext fun x ↦ by simp [mem_cycleRelSet_iff])

/-- Transferring `intSpaceOrder` along `e` gives `qzSpaceOrder`. -/
@[simp] theorem transferSpace_intSpaceOrder (e : ℤ ↪ₑ[Language.strictOrder] (ℚ ×ₗ ℤ)) :
    transferSpace e intSpaceOrder = qzSpaceOrder :=
  transferSpace_ofRel_of_formula e ltFormula _ _
    (Set.ext fun x ↦ by simp [mem_ltRelSet_iff]) (Set.ext fun x ↦ by simp [mem_ltRelSet_iff])

/-- Transferring `intSpaceNeigh` along `e` gives `qzSpaceNeigh`. -/
@[simp] theorem transferSpace_intSpaceNeigh (e : ℤ ↪ₑ[Language.strictOrder] (ℚ ×ₗ ℤ)) :
    transferSpace e intSpaceNeigh = qzSpaceNeigh :=
  transferSpace_ofRel_of_formula e neighFormula _ _
    (Set.ext neighIntSet_iff_neighFormula) (Set.ext neighQZSet_iff_neighFormula)

/-- Transferring `intSpaceE` along `e : ℤ ↪ₑ[Language.strictOrder] (ℚ ×ₗ ℤ)` gives `qzSpaceE`. -/
@[simp] theorem transferSpace_intSpaceE (e : ℤ ↪ₑ[Language.strictOrder] (ℚ ×ₗ ℤ)) :
    transferSpace e intSpaceE = qzSpaceE :=
  transferSpace_ofRel_of_formula e equipollenceFormula _ _
    (Set.ext fun x ↦ by simp [mem_equipollenceRelSet_iff])
    (Set.ext fun x ↦ by simp [mem_equipollenceRelSet_iff])

end StrictOrderTransfer

end TransferSpaces

/-! ### 3. Saturation Inheritance and Proposition 1 (`sen`) -/

section Proposition1Sen

open Cardinal

/-- Any `familyStructure 𝒟.carrier` inherits $\aleph_0$-saturation from `(M', L)`. -/
theorem isLambdaSaturated_familyStructure {L : FirstOrder.Language.{u, v}} {M' : Type w}
    [L.Structure M'] (hsat : L.IsLambdaSaturated M' ℵ₀) (𝒟 : DefinabilitySpace L M') :
    @FirstOrder.Language.IsLambdaSaturated (familyLanguage 𝒟.carrier) M'
      (familyStructure 𝒟.carrier) ℵ₀ := by
  classical
  let _ := familyStructure 𝒟.carrier
  rw [isLambdaSaturated_iff_forall_directed_one_type]
  intro I hI a p h_top h_inf h_sat
  have hw : ∀ {n : ℕ} (R : Set (Fin n → M')), R ∈ 𝒟.carrier n →
      ∃ ψ : L.Formula (Fin n), ∀ x : Fin n → M', ψ.Realize x ↔ x ∈ R := fun {n} R hR ↦ by
    obtain ⟨ψ, hψ⟩ := (@Set.empty_definable_iff M' L _ (Fin n) _).mp (𝒟.definable_of_mem hR)
    exact ⟨ψ, fun x ↦ by rw [hψ, Set.mem_ofPred_eq]⟩
  let wit : ∀ {n : ℕ} (R : Set (Fin n → M')), R ∈ 𝒟.carrier n → L.Formula (Fin n) :=
    fun R hR ↦ (hw R hR).choose
  have hwit : ∀ {n : ℕ} (R : Set (Fin n → M')) (hR : R ∈ 𝒟.carrier n) (x : Fin n → M'),
      (wit R hR).Realize x ↔ x ∈ R := fun R hR x ↦ (hw R hR).choose_spec x
  let p' : Set (L.Formula (I ⊕ Unit)) := { ψ | ∃ φ ∈ p, ∀ v : I ⊕ Unit → M', ψ.Realize v ↔
    @Formula.Realize (familyLanguage 𝒟.carrier) M' (familyStructure 𝒟.carrier) _ φ v }
  obtain ⟨c, hc⟩ := hsat.exists_realize_of_directed_one_type hI a p' ⟨⊤, h_top, fun _ ↦ by simp⟩
    (by rintro ψ₁ ⟨φ₁, hφ₁, h1⟩ ψ₂ ⟨φ₂, hφ₂, h2⟩
        exact ⟨φ₁ ⊓ φ₂, h_inf φ₁ hφ₁ φ₂ hφ₂,
          fun v ↦ by simp only [Formula.realize_inf, h1 v, h2 v]⟩)
    (by rintro ψ ⟨φ, hφ, h⟩; obtain ⟨x, hx⟩ := h_sat φ hφ; exact ⟨x, (h _).mpr hx⟩)
  exact ⟨c, fun φ hφ ↦ (realize_substBoundedFormula 𝒟.carrier wit hwit φ _ ![]).mp
    (hc _ ⟨φ, hφ, fun v ↦ realize_substBoundedFormula 𝒟.carrier wit hwit φ v ![]⟩)⟩

private lemma elementarilyEquivalentOnTuples_comp {L : FirstOrder.Language.{u, v}}
    {M N : Type*} [L.Structure M] [L.Structure N] {I J : Type*} {a : I → M} {b : I → N}
    (hab : L.ElementarilyEquivalentOnTuples a b) (g : J → I) :
    L.ElementarilyEquivalentOnTuples (a ∘ g) (b ∘ g) := fun φ ↦ by
  simpa [Formula.realize_relabel] using hab (φ.relabel g)

/-- Every complete `Fin n`-type over `L'.completeTheory M'` is realized in saturated `M'`. -/
theorem exists_typeOf_eq_of_isLambdaSaturated {L' : FirstOrder.Language.{u, v}} {M' : Type w}
    [L'.Structure M'] [Nonempty M'] (hsat : L'.IsLambdaSaturated M' ℵ₀)
    (n : ℕ) (p : (L'.completeTheory M').CompleteType (Fin n)) :
    ∃ a : Fin n → M', (L'.completeTheory M').typeOf a = p := by
  obtain ⟨N, b, rfl⟩ := Theory.exists_modelType_is_realized_in (L'.completeTheory M') p
  have hex : ∀ k : ℕ, ∀ b' : Fin k → N, ∃ a : Fin k → M',
      L'.ElementarilyEquivalentOnTuples a b' := fun k ↦ by
    induction k with
    | zero => exact fun _ ↦ ⟨finZeroElim, by
        rw [elementarilyEquivalentOnTuples_of_isEmpty_iff, elementarilyEquivalent_iff]
        exact fun φ ↦ (realize_iff_of_model_completeTheory M' N φ).symm⟩
    | succ k ih =>
      intro b'
      obtain ⟨a₀, ha₀⟩ := ih (b' ∘ Fin.castSucc)
      obtain ⟨c, hc⟩ := hsat.exists_elementarilyEquivalentOnTuples_extend (κ := Unit)
        (Cardinal.lt_aleph0_of_finite (ULift.{w} (Fin k)))
        (a₀ ∘ Equiv.ulift) ((b' ∘ Fin.castSucc) ∘ Equiv.ulift)
        (elementarilyEquivalentOnTuples_comp ha₀ (Equiv.ulift : ULift.{w} (Fin k) → Fin k))
        (b' (Fin.last k))
      let σ : Fin (k + 1) → ULift.{w} (Fin k) ⊕ Unit :=
        Fin.snoc (Sum.inl ∘ Equiv.ulift.symm) (Sum.inr ())
      have h1 : Sum.elim (a₀ ∘ Equiv.ulift) (fun _ : Unit ↦ c) ∘ σ = Fin.snoc a₀ c := by
        ext i; induction i using Fin.lastCases <;> simp [σ]
      have h2 : Sum.elim ((b' ∘ Fin.castSucc) ∘ Equiv.ulift)
          (fun _ : Unit ↦ b' (Fin.last k)) ∘ σ = b' := by
        ext i; induction i using Fin.lastCases <;> simp [σ]
      refine ⟨Fin.snoc a₀ c, ?_⟩
      rw [← h1, ← h2]; exact elementarilyEquivalentOnTuples_comp hc σ
  obtain ⟨a, ha⟩ := hex n b
  refine ⟨a, SetLike.ext fun σ ↦ ?_⟩
  rw [Theory.CompleteType.mem_typeOf, Theory.CompleteType.mem_typeOf]
  exact ha (Formula.equivSentence.symm σ)

/-- For countable $\aleph_0$-saturated `M'`, automorphism inclusion reverses space inclusion. -/
theorem autGroupSpace_le_imp_le {L : FirstOrder.Language.{u, v}} {M' : Type w}
    [L.Structure M'] [Countable M'] [Nonempty M'] (hsat : L.IsLambdaSaturated M' ℵ₀)
    {𝒟₁ 𝒟₂ : DefinabilitySpace L M'}
    (hAut : DefinabilitySpace.autGroupSpace 𝒟₂ ≤ DefinabilitySpace.autGroupSpace 𝒟₁) :
    𝒟₁ ≤ 𝒟₂ := by
  classical
  intro n R hR
  let 𝒟 := 𝒟₁ ⊔ 𝒟₂
  let L₁₂ := familyLanguage 𝒟.carrier; let L₂ := familyLanguage 𝒟₂.carrier
  let _ : L₁₂.Structure M' := familyStructure 𝒟.carrier
  let _ : L₂.Structure M' := familyStructure 𝒟₂.carrier
  let T : L₁₂.Theory := L₁₂.completeTheory M'; let T₂ : L₂.Theory := L₂.completeTheory M'
  let ι₂ : L₂ →ᴸ L₁₂ :=
    { onFunction := fun {_} f ↦ Empty.elim f
      onRelation := fun {_} S ↦ ⟨S.1, (le_sup_right : 𝒟₂ ≤ 𝒟) _ S.2⟩ }
  have _ : ι₂.IsExpansionOn M' := ⟨fun f _ ↦ Empty.elim f, fun _ _ ↦ rfl⟩
  let ι₂c : L₂[[Fin n]] →ᴸ L₁₂[[Fin n]] := ι₂.addConstants (Fin n)
  let π : T.CompleteType (Fin n) → T₂.CompleteType (Fin n) := fun p ↦
    { toTheory := { σ : L₂[[Fin n]].Sentence | ι₂c.onSentence σ ∈ p }
      subset' := fun σ ⟨τ, hτ, hEq⟩ ↦ by
        subst hEq
        have hcomp : ι₂c.onSentence ((L₂.lhomWithConstants (Fin n)).onSentence τ) =
            (L₁₂.lhomWithConstants (Fin n)).onSentence (ι₂.onSentence τ) := by
          dsimp only [LHom.onSentence, LHom.onFormula]
          rw [← Function.comp_apply (f := ι₂c.onBoundedFormula), ← LHom.comp_onBoundedFormula,
            ← Function.comp_apply (f := (L₁₂.lhomWithConstants (Fin n)).onBoundedFormula),
            ← LHom.comp_onBoundedFormula]
          exact congrArg (fun f : L₂ →ᴸ L₁₂[[Fin n]] ↦ f.onBoundedFormula τ)
            (LHom.sumMap_comp_inl ι₂ (LHom.id _))
        rw [Set.mem_ofPred_eq, hcomp]
        exact p.subset ⟨ι₂.onSentence τ, mem_completeTheory.mpr
          ((LHom.realize_onSentence M' ι₂ τ).mpr (mem_completeTheory.mp hτ)), rfl⟩
      isMaximal' := ⟨by
        obtain ⟨Q⟩ := p.isMaximal.1
        let _ : L₂[[Fin n]].Structure Q := ι₂c.reduct Q
        have hQ : Q ⊨ { σ : L₂[[Fin n]].Sentence | ι₂c.onSentence σ ∈ p } :=
          ⟨fun σ hσ ↦
            (LHom.realize_onSentence Q ι₂c σ).mp (Theory.realize_sentence_of_mem _ hσ)⟩
        exact Theory.Model.isSatisfiable Q,
        fun σ ↦ p.isMaximal.mem_or_not_mem (ι₂c.onSentence σ)⟩ }
  have hπ_cont : Continuous π := by
    rw [continuous_generateFrom_iff]; rintro _ ⟨σ, rfl⟩
    exact CompleteType.isOpen_typesWith (ι₂c.onSentence σ)
  have hπ_typeOf : ∀ x : Fin n → M', π (T.typeOf x) = T₂.typeOf x := fun x ↦ by
    refine SetLike.ext fun σ ↦ ?_
    change ι₂c.onSentence σ ∈ T.typeOf x ↔ σ ∈ T₂.typeOf x
    let _ : (constantsOn (Fin n)).Structure M' := constantsOn.structure x
    have _ : ι₂c.IsExpansionOn M' := LHom.sumMap_isExpansionOn _ _ _
    rw [Theory.CompleteType.mem_typeOf, Theory.CompleteType.mem_typeOf,
      Formula.realize_equivSentence_symm, Formula.realize_equivSentence_symm]
    exact LHom.realize_onSentence M' ι₂c σ
  have hsat₁₂ : L₁₂.IsLambdaSaturated M' ℵ₀ := isLambdaSaturated_familyStructure hsat 𝒟
  have hsat₂ : L₂.IsLambdaSaturated M' ℵ₀ := isLambdaSaturated_familyStructure hsat 𝒟₂
  have hπ_surj : Function.Surjective π := fun q ↦ by
    obtain ⟨a, ha⟩ := exists_typeOf_eq_of_isLambdaSaturated hsat₂ n q
    exact ⟨T.typeOf a, by rw [hπ_typeOf a, ha]⟩
  let rR : L₁₂.Relations n := ⟨R, (le_sup_left : 𝒟₁ ≤ 𝒟) n hR⟩
  let φ_R : L₁₂.Formula (Fin n) := rR.formula Term.var
  have hφ_R : ∀ x : Fin n → M', φ_R.Realize x ↔ x ∈ R := fun x ↦ by
    simp only [φ_R, Formula.realize_rel, Term.realize_var, familyStructure_relMap]; rfl
  let K₁ : Set (T.CompleteType (Fin n)) := T.typesWith (Formula.equivSentence φ_R)
  let K₀ : Set (T.CompleteType (Fin n)) := T.typesWith (∼(Formula.equivSentence φ_R))
  have hdisj : Disjoint (π '' K₁) (π '' K₀) := by
    rw [Set.disjoint_left]; rintro q ⟨p₁, hp₁, rfl⟩ ⟨p₀, hp₀, hp_eq⟩
    obtain ⟨a₁, ha₁⟩ := exists_typeOf_eq_of_isLambdaSaturated hsat₁₂ n p₁
    obtain ⟨a₀, ha₀⟩ := exists_typeOf_eq_of_isLambdaSaturated hsat₁₂ n p₀
    have ha₁_R : a₁ ∈ R :=
      (hφ_R a₁).mp ((Theory.CompleteType.formula_mem_typeOf (T := T)).mp (ha₁ ▸ hp₁))
    have ha₀_R : a₀ ∉ R := by
      rw [← hφ_R, ← Theory.CompleteType.formula_mem_typeOf (T := T), ha₀,
        ← Theory.CompleteType.not_mem_iff]
      exact hp₀
    have htp : L₂.ElementarilyEquivalentOnTuples a₁ a₀ := by
      rw [elementarilyEquivalentOnTuples_iff]; intro ψ
      have hT₂ : T₂.typeOf a₁ = T₂.typeOf a₀ := by
        rw [← hπ_typeOf a₁, ← hπ_typeOf a₀, ha₁, ha₀, hp_eq]
      rw [← Theory.CompleteType.formula_mem_typeOf (T := T₂),
        ← Theory.CompleteType.formula_mem_typeOf (T := T₂), hT₂]
    obtain ⟨σ, hσ⟩ := isStronglyElementarilyHomogeneous_iff.mp
      hsat₂.isStronglyElementarilyHomogeneous_aleph0
      (Cardinal.lt_aleph0_of_finite (ULift.{w} (Fin n)))
      (a₁ ∘ Equiv.ulift) (a₀ ∘ Equiv.ulift) (elementarilyEquivalentOnTuples_comp htp Equiv.ulift)
    have hσ₂ : σ.toEquiv ∈ DefinabilitySpace.autGroupSpace 𝒟₂ := by
      rw [DefinabilitySpace.mem_autGroupSpace_iff]
      exact fun m S hS ↦ preservesRel_iff.mpr fun x ↦ σ.map_rel' (⟨S, hS⟩ : L₂.Relations m) x
    have hpres := preservesRel_iff.mp
      (DefinabilitySpace.mem_autGroupSpace_iff.mp (hAut hσ₂) n R hR) a₁
    have hcomp : σ.toEquiv ∘ a₁ = a₀ := funext fun i ↦ congr_fun hσ ⟨i⟩
    rw [hcomp] at hpres; exact ha₀_R (hpres.mpr ha₁_R)
  have hclopen : IsClopen (π '' K₁) := by
    refine ⟨((CompleteType.isClosed_typesWith _).isCompact.image hπ_cont).isClosed, ?_⟩
    have huniv : π '' K₁ ∪ π '' K₀ = Set.univ := by
      dsimp only [K₁, K₀]
      rw [← Set.image_union, Theory.CompleteType.typesWith_not (Formula.equivSentence φ_R),
        Set.union_compl_self, Set.image_univ, hπ_surj.range_eq]
    have hcompl : (π '' K₁)ᶜ = π '' K₀ := Set.ext fun q ↦
      ⟨fun hq ↦ (huniv ▸ Set.mem_univ q).resolve_left hq,
        fun hq h1 ↦ Set.disjoint_left.mp hdisj h1 hq⟩
    rw [← isClosed_compl_iff, hcompl]
    exact ((CompleteType.isClosed_typesWith _).isCompact.image hπ_cont).isClosed
  obtain ⟨ψ, hψ⟩ := Theory.CompleteType.isClopen_iff_exists_formula.mp hclopen
  apply 𝒟₂.mem_of_definable
  rw [@Set.empty_definable_iff M' L₂ (familyStructure 𝒟₂.carrier) (Fin n) _]
  refine ⟨ψ, Set.ext fun x ↦ ?_⟩; rw [Set.mem_ofPred_eq]
  constructor
  · intro hx
    have hxK₂ : T₂.typeOf x ∈ T₂.typesWith (Formula.equivSentence ψ) := by
      rw [← hψ, ← hπ_typeOf x]
      exact ⟨T.typeOf x, (Theory.CompleteType.formula_mem_typeOf (T := T)).mpr ((hφ_R x).mpr hx),
        rfl⟩
    exact (Theory.CompleteType.formula_mem_typeOf (T := T₂)).mp hxK₂
  · intro hx
    have hxK₂ : T₂.typeOf x ∈ π '' K₁ :=
      hψ ▸ (Theory.CompleteType.formula_mem_typeOf (T := T₂)).mpr hx
    by_contra hxR
    have hxK₀ : T.typeOf x ∈ K₀ := by
      change ∼(Formula.equivSentence φ_R) ∈ T.typeOf x
      rw [Theory.CompleteType.not_mem_iff, Theory.CompleteType.formula_mem_typeOf]
      exact fun h ↦ hxR ((hφ_R x).mp h)
    exact Set.disjoint_left.mp hdisj hxK₂ ⟨T.typeOf x, hxK₀, hπ_typeOf x⟩

/-- On a countable $\aleph_0$-saturated structure `M'`, `𝒟₁ ≤ 𝒟₂` iff
`autGroupSpace 𝒟₂ ≤ autGroupSpace 𝒟₁`. -/
theorem DefinabilitySpace.le_iff_autGroupSpace_le {L : FirstOrder.Language.{u, v}} {M' : Type w}
    [L.Structure M'] [Countable M'] [Nonempty M'] (hsat : L.IsLambdaSaturated M' ℵ₀)
    {𝒟₁ 𝒟₂ : DefinabilitySpace L M'} :
    𝒟₁ ≤ 𝒟₂ ↔ DefinabilitySpace.autGroupSpace 𝒟₂ ≤ DefinabilitySpace.autGroupSpace 𝒟₁ :=
  ⟨fun h ↦ DefinabilitySpace.autGroupSpace_anti h, fun h ↦ autGroupSpace_le_imp_le hsat h⟩

/-- Transferred automorphism-group inclusion reverses definability-space inclusion. -/
theorem autGroupSpace_transfer_le_iff {L : FirstOrder.Language.{u, v}} {M M' : Type*}
    [L.Structure M] [L.Structure M'] [Countable M'] [Nonempty M']
    (e : M ↪ₑ[L] M') (hsat : L.IsLambdaSaturated M' ℵ₀) {𝒟₁ 𝒟₂ : DefinabilitySpace L M} :
    DefinabilitySpace.autGroupSpace (transferSpace e 𝒟₂) ≤
        DefinabilitySpace.autGroupSpace (transferSpace e 𝒟₁) ↔ 𝒟₁ ≤ 𝒟₂ := by
  rw [← DefinabilitySpace.le_iff_autGroupSpace_le hsat, ← transferSpaceOrderIso_apply e,
    ← transferSpaceOrderIso_apply e, (transferSpaceOrderIso e).le_iff_le]

/-- Equality of transferred automorphism groups is equivalent to space equality. -/
theorem autGroupSpace_transfer_eq_iff {L : FirstOrder.Language.{u, v}} {M M' : Type*}
    [L.Structure M] [L.Structure M'] [Countable M'] [Nonempty M']
    (e : M ↪ₑ[L] M') (hsat : L.IsLambdaSaturated M' ℵ₀) {𝒟₁ 𝒟₂ : DefinabilitySpace L M} :
    DefinabilitySpace.autGroupSpace (transferSpace e 𝒟₁) =
        DefinabilitySpace.autGroupSpace (transferSpace e 𝒟₂) ↔ 𝒟₁ = 𝒟₂ := by
  simp only [le_antisymm_iff, autGroupSpace_transfer_le_iff e hsat, and_comm]

/-- Proposition 1 (`sen`): `e : M ↪ₑ[L] M'` into countable $\aleph_0$-saturated `M'` induces
an order isomorphism to the dual poset of transferred automorphism groups. -/
noncomputable def proposition1_sen {L : FirstOrder.Language.{u, v}} {M M' : Type*}
    [L.Structure M] [L.Structure M'] [Countable M'] [Nonempty M']
    (e : M ↪ₑ[L] M') (hsat : L.IsLambdaSaturated M' ℵ₀) :
    DefinabilitySpace L M ≃o
      (Set.range (fun 𝒟 : DefinabilitySpace L M ↦
        DefinabilitySpace.autGroupSpace (transferSpace e 𝒟)))ᵒᵈ :=
  OrderIso.ofSurjective
    (OrderEmbedding.ofMapLEIff
      (fun 𝒟 ↦ OrderDual.toDual ⟨DefinabilitySpace.autGroupSpace (transferSpace e 𝒟), 𝒟, rfl⟩)
      fun {_ _} ↦ OrderDual.toDual_le_toDual.trans (autGroupSpace_transfer_le_iff e hsat))
    fun x ↦ let ⟨𝒟, h𝒟⟩ := (OrderDual.ofDual x).2
      ⟨𝒟, OrderDual.ofDual.injective (Subtype.ext h𝒟)⟩

/-- Evaluation of `proposition1_sen`. -/
@[simp] theorem proposition1_sen_apply {L : FirstOrder.Language.{u, v}} {M M' : Type*}
    [L.Structure M] [L.Structure M'] [Countable M'] [Nonempty M']
    (e : M ↪ₑ[L] M') (hsat : L.IsLambdaSaturated M' ℵ₀) (𝒟 : DefinabilitySpace L M) :
    proposition1_sen e hsat 𝒟 =
      OrderDual.toDual ⟨DefinabilitySpace.autGroupSpace (transferSpace e 𝒟), 𝒟, rfl⟩ := by
  rw [proposition1_sen]; rfl

end Proposition1Sen

end Papers.arxiv_2411_18181
