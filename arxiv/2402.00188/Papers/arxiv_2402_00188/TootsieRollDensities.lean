module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lee M Gunderson, Gecia Bravo-Hermsdorff,
   Peter Orbanz, "The Graph Pencil Method: Mapping Subgraph Densities to Stochastic Block
   Models", arXiv:2402.00188 (v1), https://arxiv.org/abs/2402.00188v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Papers.arxiv_2402_00188.Defs
public import Papers.arxiv_2402_00188.BirootedAlgebra

/-!
# Closed-Form Tootsie-Roll, Bistar, and Triangle SBM Densities

Formalizes closed-form birooted and unrooted SBM homomorphism densities for `tootsieRollGraph`,
`bistarPattern`, and triangles `K₃` from Section 4.1, Section 4.3, and Tables 2–3 of
`arXiv:2402.00188v1`:

- `birootedDensity_tootsieRollGraph` & `sbmHomDensity_tootsieRollGraph`: closed-form densities for
  `(ℓ, c, r)` tootsie-roll graphs with optional central edge.
- `sbmHomDensity_bistarPattern` & `sbmHomDensity_bistarPattern_comm`: bistar density formulas
  and symmetry.
- `table_doublyLabelled_bistar_two_one`: Table 2 identity for `(2, 1)`-bistar.
- `sbmHomDensity_triangle_eq_twoHop`: Table 3 identity `sbmHomDensity K₃ = π ⬝ᵥ ((Λ ⊙ B) *ᵥ π)`.

## Source correspondence

- `060themethodSubgraphToSBM.tex:583-619`: bistar densities.
- `060themethodSubgraphToSBM.tex:772-797`: two-hop & triangle identity.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2402_00188

open SimpleGraph
open scoped Matrix

section TootsieRoll

/-- Closed-form birooted homomorphism density of the `(ℓ, c, r)` tootsie-roll graph (with
optional central edge `hasEdge`) rooted at `(Sum.inl false, Sum.inl true)`:
`(if hasEdge then B i j else 1) * (blockDegree π B i) ^ ℓ * (sbmTwoHopMatrix π B i j) ^ c *
  (blockDegree π B j) ^ r`. -/
@[simp]
theorem birootedDensity_tootsieRollGraph {K : ℕ} (π : Fin K → ℝ)
    (B : Matrix (Fin K) (Fin K) ℝ) (hB : B.IsSymm) (hasEdge : Bool) (ℓ c r : ℕ)
    (i j : Fin K) :
    birootedDensity π B hB (tootsieRollGraph hasEdge ℓ c r) (Sum.inl false) (Sum.inl true) i j =
      (if hasEdge then B i j else 1) * (blockDegree π B i) ^ ℓ *
        (sbmTwoHopMatrix π B i j) ^ c * (blockDegree π B j) ^ r := by
  classical
  rw [birootedDensity_apply]
  let V := Bool ⊕ Fin ℓ ⊕ Fin c ⊕ Fin r
  let embL : Fin ℓ ↪ Sym2 V :=
    ⟨fun a ↦ s(Sum.inl false, Sum.inr (Sum.inl a)), fun _ _ h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨_, h₂⟩ | ⟨h₁, _⟩
      · injection h₂ with h'; injection h'
      · injection h₁⟩
  let embCL : Fin c ↪ Sym2 V :=
    ⟨fun w ↦ s(Sum.inl false, Sum.inr (Sum.inr (Sum.inl w))), fun _ _ h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨_, h₂⟩ | ⟨h₁, _⟩
      · injection h₂ with h'; injection h' with h''; injection h''
      · injection h₁⟩
  let embCR : Fin c ↪ Sym2 V :=
    ⟨fun w ↦ s(Sum.inl true, Sum.inr (Sum.inr (Sum.inl w))), fun _ _ h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨_, h₂⟩ | ⟨h₁, _⟩
      · injection h₂ with h'; injection h' with h''; injection h''
      · injection h₁⟩
  let embR : Fin r ↪ Sym2 V :=
    ⟨fun b ↦ s(Sum.inl true, Sum.inr (Sum.inr (Sum.inr b))), fun _ _ h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨_, h₂⟩ | ⟨h₁, _⟩
      · injection h₂ with h'; injection h' with h''; injection h''
      · injection h₁⟩
  let centerSet : Finset (Sym2 V) :=
    if hasEdge = true then {s(Sum.inl false, Sum.inl true)} else ∅
  have hEdges : (tootsieRollGraph hasEdge ℓ c r).edgeFinset =
      centerSet ∪ (Finset.univ.map embL ∪ (Finset.univ.map embCL ∪
        (Finset.univ.map embCR ∪ Finset.univ.map embR))) := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, tootsieRollGraph_adj_iff]
      have hc : (hasEdge = true ∧
          ((x = Sum.inl false ∧ y = Sum.inl true) ∨ (x = Sum.inl true ∧ y = Sum.inl false))) ↔
          s(x, y) ∈ centerSet := by
        cases hasEdge <;> simp [centerSet]
      have hl : (∃ a, (x = Sum.inl false ∧ y = Sum.inr (Sum.inl a)) ∨
          (x = Sum.inr (Sum.inl a) ∧ y = Sum.inl false)) ↔ s(x, y) ∈ Finset.univ.map embL := by
        simp only [Finset.mem_map, Finset.mem_univ, true_and]
        refine exists_congr fun a ↦ ?_
        change _ ↔ s(Sum.inl false, Sum.inr (Sum.inl a)) = s(x, y)
        rw [Sym2.eq_iff]
        constructor <;> rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
      have hcw : (∃ w, (x = Sum.inl false ∧ y = Sum.inr (Sum.inr (Sum.inl w))) ∨
          (x = Sum.inr (Sum.inr (Sum.inl w)) ∧ y = Sum.inl false) ∨
          (x = Sum.inl true ∧ y = Sum.inr (Sum.inr (Sum.inl w))) ∨
          (x = Sum.inr (Sum.inr (Sum.inl w)) ∧ y = Sum.inl true)) ↔
          s(x, y) ∈ Finset.univ.map embCL ∨ s(x, y) ∈ Finset.univ.map embCR := by
        simp only [Finset.mem_map, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨w, h | h | h | h⟩
          · left; refine ⟨w, ?_⟩
            change s(_, _) = s(x, y); rw [Sym2.eq_iff]; exact Or.inl ⟨h.1.symm, h.2.symm⟩
          · left; refine ⟨w, ?_⟩
            change s(_, _) = s(x, y); rw [Sym2.eq_iff]; exact Or.inr ⟨h.2.symm, h.1.symm⟩
          · right; refine ⟨w, ?_⟩
            change s(_, _) = s(x, y); rw [Sym2.eq_iff]; exact Or.inl ⟨h.1.symm, h.2.symm⟩
          · right; refine ⟨w, ?_⟩
            change s(_, _) = s(x, y); rw [Sym2.eq_iff]; exact Or.inr ⟨h.2.symm, h.1.symm⟩
        · rintro (⟨w, hw⟩ | ⟨w, hw⟩)
          · change s(Sum.inl false, Sum.inr (Sum.inr (Sum.inl w))) = s(x, y) at hw
            rw [Sym2.eq_iff] at hw
            exact ⟨w, hw.elim (fun h ↦ Or.inl ⟨h.1.symm, h.2.symm⟩)
              (fun h ↦ Or.inr (Or.inl ⟨h.2.symm, h.1.symm⟩))⟩
          · change s(Sum.inl true, Sum.inr (Sum.inr (Sum.inl w))) = s(x, y) at hw
            rw [Sym2.eq_iff] at hw
            exact ⟨w, hw.elim (fun h ↦ Or.inr (Or.inr (Or.inl ⟨h.1.symm, h.2.symm⟩)))
              (fun h ↦ Or.inr (Or.inr (Or.inr ⟨h.2.symm, h.1.symm⟩)))⟩
      have hr : (∃ b, (x = Sum.inl true ∧ y = Sum.inr (Sum.inr (Sum.inr b))) ∨
          (x = Sum.inr (Sum.inr (Sum.inr b)) ∧ y = Sum.inl true)) ↔
          s(x, y) ∈ Finset.univ.map embR := by
        simp only [Finset.mem_map, Finset.mem_univ, true_and]
        refine exists_congr fun b ↦ ?_
        change _ ↔ s(Sum.inl true, Sum.inr (Sum.inr (Sum.inr b))) = s(x, y)
        rw [Sym2.eq_iff]
        constructor <;> rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
      rw [hc, hl, hcw, hr]
      simp only [Finset.mem_union, or_assoc]
  let tag : V → Fin 5
    | Sum.inl false => 0
    | Sum.inl true => 1
    | Sum.inr (Sum.inl _) => 2
    | Sum.inr (Sum.inr (Sum.inl _)) => 3
    | Sum.inr (Sum.inr (Sum.inr _)) => 4
  have htag {u₁ v₁ u₂ v₂ : V} (h : s(u₁, v₁) = s(u₂, v₂)) :
      (tag u₁ = tag u₂ ∧ tag v₁ = tag v₂) ∨ (tag u₁ = tag v₂ ∧ tag v₁ = tag u₂) :=
    Sym2.eq_iff.mp (congrArg (Sym2.map tag) h)
  have hdisjC : Disjoint centerSet (Finset.univ.map embL ∪ (Finset.univ.map embCL ∪
      (Finset.univ.map embCR ∪ Finset.univ.map embR))) := by
    rw [Finset.disjoint_left]
    intro e he
    cases hasEdge
    · simp [centerSet] at he
    · simp only [centerSet, ↓reduceIte, Finset.mem_singleton] at he
      subst he
      simp only [Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and, not_or, not_exists]
      refine ⟨fun _ h ↦ ?_, fun _ h ↦ ?_, fun _ h ↦ ?_, fun _ h ↦ ?_⟩ <;>
        (change s(_, _) = s(_, _) at h
         rcases htag h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> dsimp [tag] at h₁ h₂ <;> omega)
  have hdisjL : Disjoint (Finset.univ.map embL)
      (Finset.univ.map embCL ∪ (Finset.univ.map embCR ∪ Finset.univ.map embR)) := by
    rw [Finset.disjoint_left]
    intro e he
    rcases Finset.mem_map.mp he with ⟨a, _, rfl⟩
    simp only [Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and, not_or, not_exists]
    refine ⟨fun _ h ↦ ?_, fun _ h ↦ ?_, fun _ h ↦ ?_⟩ <;>
      (change s(_, _) = s(_, _) at h
       rcases htag h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> dsimp [tag] at h₁ h₂ <;> omega)
  have hdisjCL : Disjoint (Finset.univ.map embCL)
      (Finset.univ.map embCR ∪ Finset.univ.map embR) := by
    rw [Finset.disjoint_left]
    intro e he
    rcases Finset.mem_map.mp he with ⟨w, _, rfl⟩
    simp only [Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and, not_or, not_exists]
    refine ⟨fun _ h ↦ ?_, fun _ h ↦ ?_⟩ <;>
      (change s(_, _) = s(_, _) at h
       rcases htag h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> dsimp [tag] at h₁ h₂ <;> omega)
  have hdisjCR : Disjoint (Finset.univ.map embCR) (Finset.univ.map embR) := by
    rw [Finset.disjoint_left]
    intro e he
    rcases Finset.mem_map.mp he with ⟨w, _, rfl⟩
    simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists]
    intro _ h
    change s(_, _) = s(_, _) at h
    rcases htag h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> dsimp [tag] at h₁ h₂ <;> omega
  have herase : ((Finset.univ : Finset V).erase (Sum.inl false)).erase (Sum.inl true) =
      Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext x; rcases x with (b | y) <;> [cases b <;> simp; simp]
  let eAssign : {φ : V → Fin K // φ (Sum.inl false) = i ∧ φ (Sum.inl true) = j} ≃
      (Fin ℓ → Fin K) × (Fin c → Fin K) × (Fin r → Fin K) :=
    { toFun := fun φ ↦
        (fun a ↦ φ.1 (Sum.inr (Sum.inl a)),
         fun w ↦ φ.1 (Sum.inr (Sum.inr (Sum.inl w))),
         fun b ↦ φ.1 (Sum.inr (Sum.inr (Sum.inr b))))
      invFun := fun p ↦ ⟨fun z ↦ match z with
          | Sum.inl false => i
          | Sum.inl true => j
          | Sum.inr (Sum.inl a) => p.1 a
          | Sum.inr (Sum.inr (Sum.inl w)) => p.2.1 w
          | Sum.inr (Sum.inr (Sum.inr b)) => p.2.2 b, ⟨rfl, rfl⟩⟩
      left_inv := fun φ ↦ Subtype.ext (funext fun z ↦ by
        rcases z with (b | x | x | x)
        · cases b <;> [exact φ.2.1.symm; exact φ.2.2.symm]
        · rfl
        · rfl
        · rfl)
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  rw [Finset.sum_subtype _ (p := fun φ : V → Fin K ↦
    φ (Sum.inl false) = i ∧ φ (Sum.inl true) = j) (fun _ ↦ by simp)]
  rw [Fintype.sum_equiv eAssign _ (fun p ↦
    (if hasEdge then B i j else 1) *
      ((∏ a : Fin ℓ, π (p.1 a) * B (p.1 a) i) *
        ((∏ w : Fin c, B i (p.2.1 w) * π (p.2.1 w) * B (p.2.1 w) j) *
          ∏ b : Fin r, π (p.2.2 b) * B (p.2.2 b) j)))]
  · have hL : (∑ p₁ : Fin ℓ → Fin K, ∏ a : Fin ℓ, π (p₁ a) * B (p₁ a) i) =
        (blockDegree π B i) ^ ℓ := by
      rw [← Fintype.prod_sum (fun (_ : Fin ℓ) (k : Fin K) ↦ π k * B k i)]
      simp_rw [← blockDegree_apply π B i]
      simp
    have hC : (∑ p₂ : Fin c → Fin K, ∏ w : Fin c, B i (p₂ w) * π (p₂ w) * B (p₂ w) j) =
        (sbmTwoHopMatrix π B i j) ^ c := by
      rw [← Fintype.prod_sum (fun (_ : Fin c) (k : Fin K) ↦ B i k * π k * B k j)]
      simp_rw [← sbmTwoHopMatrix_apply π B i j]
      simp
    have hR : (∑ p₃ : Fin r → Fin K, ∏ b : Fin r, π (p₃ b) * B (p₃ b) j) =
        (blockDegree π B j) ^ r := by
      rw [← Fintype.prod_sum (fun (_ : Fin r) (k : Fin K) ↦ π k * B k j)]
      simp_rw [← blockDegree_apply π B j]
      simp
    have hFac : (∑ p₁ : Fin ℓ → Fin K, ∑ p₂ : Fin c → Fin K, ∑ p₃ : Fin r → Fin K,
        (if hasEdge then B i j else 1) *
          ((∏ a : Fin ℓ, π (p₁ a) * B (p₁ a) i) *
            ((∏ w : Fin c, B i (p₂ w) * π (p₂ w) * B (p₂ w) j) *
              ∏ b : Fin r, π (p₃ b) * B (p₃ b) j))) =
        (if hasEdge then B i j else 1) *
          ((∑ p₁ : Fin ℓ → Fin K, ∏ a : Fin ℓ, π (p₁ a) * B (p₁ a) i) *
            ((∑ p₂ : Fin c → Fin K, ∏ w : Fin c, B i (p₂ w) * π (p₂ w) * B (p₂ w) j) *
              ∑ p₃ : Fin r → Fin K, ∏ b : Fin r, π (p₃ b) * B (p₃ b) j)) := by
      symm
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [hFac, hL, hC, hR]
    ring
  · intro φ
    have hV : (∏ x ∈ ((Finset.univ : Finset V).erase (Sum.inl false)).erase (Sum.inl true),
        π (φ.1 x)) =
        (∏ a : Fin ℓ, π ((eAssign φ).1 a)) *
          ((∏ w : Fin c, π ((eAssign φ).2.1 w)) *
            ∏ b : Fin r, π ((eAssign φ).2.2 b)) := by
      rw [herase, Finset.prod_map]
      change (∏ x : Fin ℓ ⊕ Fin c ⊕ Fin r, π (φ.1 (Sum.inr x))) = _
      rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
      rfl
    have hE : (∏ e ∈ (tootsieRollGraph hasEdge ℓ c r).edgeFinset, sym2EdgeWeight B hB φ.1 e) =
        (if hasEdge then B i j else 1) *
          ((∏ a : Fin ℓ, B ((eAssign φ).1 a) i) *
            ((∏ w : Fin c, B i ((eAssign φ).2.1 w) * B ((eAssign φ).2.1 w) j) *
              ∏ b : Fin r, B ((eAssign φ).2.2 b) j)) := by
      rw [hEdges, Finset.prod_union hdisjC, Finset.prod_union hdisjL,
        Finset.prod_union hdisjCL, Finset.prod_union hdisjCR,
        Finset.prod_map, Finset.prod_map, Finset.prod_map, Finset.prod_map]
      have hCenter : (∏ e ∈ centerSet, sym2EdgeWeight B hB φ.1 e) =
          if hasEdge then B i j else 1 := by
        cases hasEdge
        · simp [centerSet]
        · simp [centerSet, φ.2.1, φ.2.2]
      change (∏ e ∈ centerSet, sym2EdgeWeight B hB φ.1 e) *
          ((∏ a : Fin ℓ, sym2EdgeWeight B hB φ.1 s(Sum.inl false, Sum.inr (Sum.inl a))) *
            ((∏ w : Fin c, sym2EdgeWeight B hB φ.1
                s(Sum.inl false, Sum.inr (Sum.inr (Sum.inl w)))) *
              ((∏ w : Fin c, sym2EdgeWeight B hB φ.1
                  s(Sum.inl true, Sum.inr (Sum.inr (Sum.inl w)))) *
                (∏ b : Fin r, sym2EdgeWeight B hB φ.1
                  s(Sum.inl true, Sum.inr (Sum.inr (Sum.inr b))))))) =
        (if hasEdge then B i j else 1) *
          ((∏ a : Fin ℓ, B (φ.1 (Sum.inr (Sum.inl a))) i) *
            ((∏ w : Fin c, B i (φ.1 (Sum.inr (Sum.inr (Sum.inl w)))) *
                B (φ.1 (Sum.inr (Sum.inr (Sum.inl w)))) j) *
              ∏ b : Fin r, B (φ.1 (Sum.inr (Sum.inr (Sum.inr b)))) j))
      rw [hCenter]
      simp only [sym2EdgeWeight_mk, φ.2.1, φ.2.2]
      have hL' : (∏ a : Fin ℓ, B i (φ.1 (Sum.inr (Sum.inl a)))) =
          ∏ a : Fin ℓ, B (φ.1 (Sum.inr (Sum.inl a))) i :=
        Finset.prod_congr rfl fun a _ ↦ hB.apply (φ.1 (Sum.inr (Sum.inl a))) i
      have hC' : (∏ w : Fin c, B i (φ.1 (Sum.inr (Sum.inr (Sum.inl w))))) *
            (∏ w : Fin c, B j (φ.1 (Sum.inr (Sum.inr (Sum.inl w))))) =
          ∏ w : Fin c, B i (φ.1 (Sum.inr (Sum.inr (Sum.inl w)))) *
            B (φ.1 (Sum.inr (Sum.inr (Sum.inl w)))) j := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun w _ ↦ ?_
        rw [hB.apply (φ.1 (Sum.inr (Sum.inr (Sum.inl w)))) j]
      have hR' : (∏ b : Fin r, B j (φ.1 (Sum.inr (Sum.inr (Sum.inr b))))) =
          ∏ b : Fin r, B (φ.1 (Sum.inr (Sum.inr (Sum.inr b)))) j :=
        Finset.prod_congr rfl fun b _ ↦ hB.apply (φ.1 (Sum.inr (Sum.inr (Sum.inr b)))) j
      rw [hL', hR', ← mul_assoc _ _ (∏ b : Fin r, _), hC']
    rw [hV, hE]
    calc (∏ a : Fin ℓ, π ((eAssign φ).1 a)) *
            ((∏ w : Fin c, π ((eAssign φ).2.1 w)) *
              ∏ b : Fin r, π ((eAssign φ).2.2 b)) *
          ((if hasEdge then B i j else 1) *
            ((∏ a : Fin ℓ, B ((eAssign φ).1 a) i) *
              ((∏ w : Fin c, B i ((eAssign φ).2.1 w) * B ((eAssign φ).2.1 w) j) *
                ∏ b : Fin r, B ((eAssign φ).2.2 b) j)))
        = (if hasEdge then B i j else 1) *
            (((∏ a : Fin ℓ, π ((eAssign φ).1 a)) * ∏ a : Fin ℓ, B ((eAssign φ).1 a) i) *
              (((∏ w : Fin c, B i ((eAssign φ).2.1 w) * B ((eAssign φ).2.1 w) j) *
                  ∏ w : Fin c, π ((eAssign φ).2.1 w)) *
                ((∏ b : Fin r, π ((eAssign φ).2.2 b)) *
                  ∏ b : Fin r, B ((eAssign φ).2.2 b) j))) := by ring
      _ = _ := by
          simp only [← Finset.prod_mul_distrib]
          refine congrArg ((if hasEdge then B i j else 1) * ·) ?_
          congr 2
          refine Finset.prod_congr rfl fun w _ ↦ ?_
          ring

/-- Closed-form unrooted homomorphism density of `tootsieRollGraph hasEdge ℓ c r`. -/
@[simp]
theorem sbmHomDensity_tootsieRollGraph {K : ℕ} (π : Fin K → ℝ)
    (B : Matrix (Fin K) (Fin K) ℝ) (hB : B.IsSymm) (hasEdge : Bool) (ℓ c r : ℕ) :
    sbmHomDensity π B hB (tootsieRollGraph hasEdge ℓ c r) =
      ∑ i : Fin K, ∑ j : Fin K, π i * ((if hasEdge then B i j else 1) *
        (blockDegree π B i) ^ ℓ * (sbmTwoHopMatrix π B i j) ^ c *
        (blockDegree π B j) ^ r) * π j := by
  have hne : (Sum.inl false : Bool ⊕ Fin ℓ ⊕ Fin c ⊕ Fin r) ≠ Sum.inl true := by simp
  rw [← unroot_birootedDensity π B hB (tootsieRollGraph hasEdge ℓ c r) hne]
  simp_rw [birootedDensity_tootsieRollGraph]

/-- Closed-form homomorphism density of the bistar graph `bistarPattern a b` (Table 2). -/
@[simp]
theorem sbmHomDensity_bistarPattern {K : ℕ} (π : Fin K → ℝ)
    (B : Matrix (Fin K) (Fin K) ℝ) (hB : B.IsSymm) (a b : ℕ) :
    sbmHomDensity π B hB (bistarPattern a b) =
      ∑ i : Fin K, ∑ j : Fin K,
        π i * (B i j * (blockDegree π B i) ^ a * (blockDegree π B j) ^ b) * π j := by
  let eIso : (bistarPattern a b) ≃g (tootsieRollGraph true a 0 b) :=
    ⟨Equiv.refl _, fun {x y} ↦ (bistarPattern_adj a b x y).symm⟩
  rw [sbmHomDensity_eq_of_iso π B hB eIso, sbmHomDensity_tootsieRollGraph]
  simp

/-- Symmetry of bistar densities: `sbmHomDensity π B hB (bistarPattern a b)` is unchanged on
swapping `a` and `b`. -/
theorem sbmHomDensity_bistarPattern_comm {K : ℕ} (π : Fin K → ℝ)
    (B : Matrix (Fin K) (Fin K) ℝ) (hB : B.IsSymm) (a b : ℕ) :
    sbmHomDensity π B hB (bistarPattern a b) = sbmHomDensity π B hB (bistarPattern b a) := by
  simp_rw [sbmHomDensity_bistarPattern]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hB.apply j i]
  ring

/-- Table 2 correspondence for `(2, 1)`-bistar:
`π ⬝ᵥ ((L ^ 2 ⊙ B ⊙ R) *ᵥ π) = sbmHomDensity π B hB (bistarPattern 2 1)`. -/
theorem table_doublyLabelled_bistar_two_one {K : ℕ} (π : Fin K → ℝ)
    (B : Matrix (Fin K) (Fin K) ℝ) (hB : B.IsSymm) :
    π ⬝ᵥ (((Matrix.of fun i j ↦ (leftDegreeMatrix π B i j) ^ 2) ⊙ B ⊙
        rightDegreeMatrix π B) *ᵥ π) =
      sbmHomDensity π B hB (bistarPattern 2 1) := by
  rw [sbmHomDensity_bistarPattern]
  simp only [dotProduct, Matrix.mulVec, Matrix.hadamard_apply, Matrix.of_apply,
    leftDegreeMatrix_apply, rightDegreeMatrix_apply, pow_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Table 3 correspondence: the homomorphism density of the triangle `K₃ = ⊤ : SimpleGraph (Fin 3)`
equals `π ⬝ᵥ ((sbmTwoHopMatrix π B ⊙ B) *ᵥ π)`. -/
theorem sbmHomDensity_triangle_eq_twoHop {K : ℕ} (π : Fin K → ℝ)
    (B : Matrix (Fin K) (Fin K) ℝ) (hB : B.IsSymm) :
    sbmHomDensity π B hB (⊤ : SimpleGraph (Fin 3)) =
      π ⬝ᵥ ((sbmTwoHopMatrix π B ⊙ B) *ᵥ π) := by
  let e : (tootsieRollGraph true 0 1 0) ≃g (⊤ : SimpleGraph (Fin 3)) :=
    { toFun := fun z ↦ match z with
        | Sum.inl false => 0
        | Sum.inl true => 1
        | Sum.inr (Sum.inr (Sum.inl _)) => 2
        | Sum.inr (Sum.inl i) => Fin.elim0 i
        | Sum.inr (Sum.inr (Sum.inr j)) => Fin.elim0 j
      invFun := fun i ↦ match i with
        | 0 => Sum.inl false
        | 1 => Sum.inl true
        | 2 => Sum.inr (Sum.inr (Sum.inl 0))
      left_inv := fun z ↦ by
        rcases z with (b | x | x | x)
        · cases b <;> rfl
        · exact Fin.elim0 x
        · fin_cases x; rfl
        · exact Fin.elim0 x
      right_inv := fun i ↦ by fin_cases i <;> rfl
      map_rel_iff' := by
        intro x y
        rcases x with (b₁ | x₁ | x₁ | x₁) <;> rcases y with (b₂ | y₂ | y₂ | y₂) <;>
          first
          | exact Fin.elim0 x₁
          | exact Fin.elim0 y₂
          | (cases b₁ <;> cases b₂ <;> simp)
          | (cases b₁ <;> simp [Fin.ext_iff])
          | (cases b₂ <;> simp [Fin.ext_iff])
          | (fin_cases x₁; fin_cases y₂; simp) }
  rw [← sbmHomDensity_eq_of_iso π B hB e, sbmHomDensity_tootsieRollGraph]
  simp only [↓reduceIte, pow_zero, mul_one, pow_one, dotProduct, Matrix.mulVec,
    Matrix.hadamard_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

end TootsieRoll

end Papers.arxiv_2402_00188
