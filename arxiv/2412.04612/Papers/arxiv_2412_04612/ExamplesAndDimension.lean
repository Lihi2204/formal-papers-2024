module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dali Zangurashvili, "The criteria for the
   uniqueness of a weight homomorphism of a baric algebra", arXiv:2412.04612,
   https://arxiv.org/abs/2412.04612v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssociative.BaricAlgebra
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.StdBasis

import Papers.arxiv_2412_04612.EtheringtonCriteria
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Examples and Low-Dimensional Baric Algebras

This module formalizes Examples 2.7 and 2.12 and Remark 2.13 from Section 2 of Dali
Zangurashvili, *"The criteria for the uniqueness of a weight homomorphism of a baric algebra"*
(`arXiv:2412.04612`), providing:
1. A `3`-dimensional real baric algebra `HolgateCounterexampleBase × ℝ` having a unique weight
   homomorphism whose kernel is not nil (showing that Holgate's sufficient condition is not
   necessary);
2. A `3`-dimensional non-commutative baric algebra `TwoWeightExampleAlgebra K` having precisely
   two weight homomorphisms over any field `K` of characteristic `≠ 2`;
3. The proof that every `2`-dimensional non-commutative baric algebra has a unique weight
   homomorphism.

## Main declarations

* `Papers.arxiv_2412_04612.HolgateCounterexampleBase`,
  `Papers.arxiv_2412_04612.example_2_7_base_etherington_empty`,
  `Papers.arxiv_2412_04612.holgateProdBasis`,
  `Papers.arxiv_2412_04612.example_2_7_prod_unique_etherington`,
  `Papers.arxiv_2412_04612.example_2_7_prod_unique_weightHom`,
  `Papers.arxiv_2412_04612.example_2_7_snd_unique_weightHom`,
  `Papers.arxiv_2412_04612.example_2_7_ker_not_nil`,
  `Papers.arxiv_2412_04612.example_2_7_concrete_witness`: Example 2.7.
* `Papers.arxiv_2412_04612.TwoWeightExampleAlgebra`,
  `Papers.arxiv_2412_04612.example_2_12_not_comm`,
  `Papers.arxiv_2412_04612.example_2_12_etheringtonSolutions_eq`,
  `Papers.arxiv_2412_04612.example_2_12_two_weightHoms`: Example 2.12.
* `Papers.arxiv_2412_04612.remark_2_13_two_dim_noncomm_unique_weightHom`: Remark 2.13.

## Source correspondence

* `main.tex` (`arXiv:2412.04612`), Section 2:
  - Example 2.7 (lines 147–164) -> `HolgateCounterexampleBase`,
    `example_2_7_base_etherington_empty`, `holgateProdBasis`,
    `example_2_7_prod_unique_etherington`, `example_2_7_prod_unique_weightHom`,
    `example_2_7_snd_unique_weightHom`, `example_2_7_ker_not_nil`, `example_2_7_concrete_witness`
  - Example 2.12 (lines 210–218) -> `TwoWeightExampleAlgebra`, `example_2_12_not_comm`,
    `example_2_12_etheringtonSolutions_eq`, `example_2_12_two_weightHoms`
  - Remark 2.13 (lines 220–228) -> `remark_2_13_two_dim_noncomm_unique_weightHom`

## Formalization Notes

None in Section 2.
-/

public section

namespace Papers.arxiv_2412_04612

section Example2_7

/-- The `2`-dimensional real algebra carrier for Example 2.7, with structure parameters
`γ121, γ122, γ211, γ212 : ℝ`. -/
@[ext]
structure HolgateCounterexampleBase (_γ121 _γ122 _γ211 _γ212 : ℝ) where
  /-- Coordinate vector in `Fin 2 → ℝ`. -/
  toFun : Fin 2 → ℝ

namespace HolgateCounterexampleBase

variable (γ121 γ122 γ211 γ212 : ℝ)

instance : Zero (HolgateCounterexampleBase γ121 γ122 γ211 γ212) := ⟨⟨0⟩⟩
instance : Add (HolgateCounterexampleBase γ121 γ122 γ211 γ212) := ⟨fun u v => ⟨u.toFun + v.toFun⟩⟩
instance : Neg (HolgateCounterexampleBase γ121 γ122 γ211 γ212) := ⟨fun u => ⟨-u.toFun⟩⟩
instance : Sub (HolgateCounterexampleBase γ121 γ122 γ211 γ212) := ⟨fun u v => ⟨u.toFun - v.toFun⟩⟩
instance : SMul ℕ (HolgateCounterexampleBase γ121 γ122 γ211 γ212) := ⟨fun n u => ⟨n • u.toFun⟩⟩
instance : SMul ℤ (HolgateCounterexampleBase γ121 γ122 γ211 γ212) := ⟨fun n u => ⟨n • u.toFun⟩⟩
instance : SMul ℝ (HolgateCounterexampleBase γ121 γ122 γ211 γ212) := ⟨fun r u => ⟨r • u.toFun⟩⟩

@[simp]
private lemma zero_toFun : (0 : HolgateCounterexampleBase γ121 γ122 γ211 γ212).toFun = 0 := rfl

@[simp]
private lemma add_toFun (u v : HolgateCounterexampleBase γ121 γ122 γ211 γ212) :
    (u + v).toFun = u.toFun + v.toFun := rfl

@[simp]
private lemma smul_toFun (r : ℝ) (u : HolgateCounterexampleBase γ121 γ122 γ211 γ212) :
    (r • u).toFun = r • u.toFun := rfl

instance : AddCommGroup (HolgateCounterexampleBase γ121 γ122 γ211 γ212) where
  add_assoc u v w := by ext i; exact add_assoc _ _ _
  zero_add u := by ext i; exact zero_add _
  add_zero u := by ext i; exact add_zero _
  nsmul := (· • ·)
  nsmul_zero u := by ext i; exact zero_nsmul _
  nsmul_succ n u := by ext i; exact succ_nsmul _ _
  zsmul := (· • ·)
  zsmul_zero' u := by ext i; exact zero_zsmul _
  zsmul_succ' n u := by ext i; exact SubNegMonoid.zsmul_succ' n (u.toFun i)
  zsmul_neg' n u := by ext i; exact SubNegMonoid.zsmul_neg' n (u.toFun i)
  neg_add_cancel u := by ext i; exact neg_add_cancel _
  add_comm u v := by ext i; exact add_comm _ _

instance : Module ℝ (HolgateCounterexampleBase γ121 γ122 γ211 γ212) where
  one_smul u := by ext i; exact one_smul ℝ (u.toFun i)
  mul_smul r s u := by ext i; exact mul_smul r s (u.toFun i)
  smul_zero r := by ext i; exact smul_zero r
  smul_add r u v := by ext i; exact smul_add r (u.toFun i) (v.toFun i)
  add_smul r s u := by ext i; exact add_smul r s (u.toFun i)
  zero_smul u := by ext i; exact zero_smul ℝ (u.toFun i)

/-- Coordinate multiplication formula on `HolgateCounterexampleBase`. -/
def mulAux (u v : HolgateCounterexampleBase γ121 γ122 γ211 γ212) :
    HolgateCounterexampleBase γ121 γ122 γ211 γ212 :=
  ⟨![u.toFun 0 * v.toFun 0 + γ121 * u.toFun 0 * v.toFun 1 + γ211 * u.toFun 1 * v.toFun 0,
    γ122 * u.toFun 0 * v.toFun 1 + γ212 * u.toFun 1 * v.toFun 0 + u.toFun 1 * v.toFun 1]⟩

instance : NonUnitalNonAssocRing (HolgateCounterexampleBase γ121 γ122 γ211 γ212) where
  mul := mulAux γ121 γ122 γ211 γ212
  left_distrib u v w := by
    ext i
    change (mulAux γ121 γ122 γ211 γ212 u (v + w)).toFun i =
      (mulAux γ121 γ122 γ211 γ212 u v).toFun i + (mulAux γ121 γ122 γ211 γ212 u w).toFun i
    dsimp only [mulAux, add_toFun, Pi.add_apply]
    fin_cases i <;> simp <;> ring
  right_distrib u v w := by
    ext i
    change (mulAux γ121 γ122 γ211 γ212 (u + v) w).toFun i =
      (mulAux γ121 γ122 γ211 γ212 u w).toFun i + (mulAux γ121 γ122 γ211 γ212 v w).toFun i
    dsimp only [mulAux, add_toFun, Pi.add_apply]
    fin_cases i <;> simp <;> ring
  zero_mul u := by
    ext i
    change (mulAux γ121 γ122 γ211 γ212 0 u).toFun i = 0
    dsimp only [mulAux, zero_toFun, Pi.zero_apply]
    fin_cases i <;> simp
  mul_zero u := by
    ext i
    change (mulAux γ121 γ122 γ211 γ212 u 0).toFun i = 0
    dsimp only [mulAux, zero_toFun, Pi.zero_apply]
    fin_cases i <;> simp

@[simp]
private lemma mul_toFun (u v : HolgateCounterexampleBase γ121 γ122 γ211 γ212) :
    (u * v).toFun =
      ![u.toFun 0 * v.toFun 0 + γ121 * u.toFun 0 * v.toFun 1 + γ211 * u.toFun 1 * v.toFun 0,
        γ122 * u.toFun 0 * v.toFun 1 + γ212 * u.toFun 1 * v.toFun 0 + u.toFun 1 * v.toFun 1] :=
  rfl

instance : SMulCommClass ℝ (HolgateCounterexampleBase γ121 γ122 γ211 γ212)
    (HolgateCounterexampleBase γ121 γ122 γ211 γ212) where
  smul_comm r u v := by
    ext i
    fin_cases i <;> simp <;> ring

instance : IsScalarTower ℝ (HolgateCounterexampleBase γ121 γ122 γ211 γ212)
    (HolgateCounterexampleBase γ121 γ122 γ211 γ212) where
  smul_assoc r u v := by
    ext i
    fin_cases i <;> simp <;> ring

/-- Coordinate linear equivalence `HolgateCounterexampleBase ≃ₗ[ℝ] (Fin 2 → ℝ)`. -/
def coordEquiv :
    HolgateCounterexampleBase γ121 γ122 γ211 γ212 ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun := toFun
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Standard basis `e₁, e₂` of `HolgateCounterexampleBase`. -/
noncomputable def basis :
    Module.Basis (Fin 2) ℝ (HolgateCounterexampleBase γ121 γ122 γ211 γ212) :=
  Module.Basis.ofEquivFun (coordEquiv γ121 γ122 γ211 γ212)

@[simp]
private lemma basis_apply (i : Fin 2) :
    basis γ121 γ122 γ211 γ212 i = ⟨Pi.single i 1⟩ := by
  ext j
  simp [basis, coordEquiv]

@[simp]
private lemma basis_repr_apply (u : HolgateCounterexampleBase γ121 γ122 γ211 γ212) (i : Fin 2) :
    (basis γ121 γ122 γ211 γ212).repr u i = u.toFun i := by
  simp [basis, coordEquiv]

lemma structureConstants_00 :
    (basis γ121 γ122 γ211 γ212).structureConstants 0 0 = ![1, 0] := by
  ext k
  fin_cases k <;> simp

lemma structureConstants_11 :
    (basis γ121 γ122 γ211 γ212).structureConstants 1 1 = ![0, 1] := by
  ext k
  fin_cases k <;> simp

lemma structureConstants_01 :
    (basis γ121 γ122 γ211 γ212).structureConstants 0 1 = ![γ121, γ122] := by
  ext k
  fin_cases k <;> simp

lemma structureConstants_10 :
    (basis γ121 γ122 γ211 γ212).structureConstants 1 0 = ![γ211, γ212] := by
  ext k
  fin_cases k <;> simp

end HolgateCounterexampleBase

/-- **Example 2.7 (Step 1)**: Under the inequalities `γ121 ≠ γ211`, `γ122 ≠ γ212`, and
`γ121 + γ122 ≠ γ211 + γ212`, the Etherington system of `HolgateCounterexampleBase` has only the
zero solution (`etheringtonSolutions = ∅`). -/
theorem example_2_7_base_etherington_empty {γ121 γ122 γ211 γ212 : ℝ}
    (h1 : γ121 ≠ γ211) (h2 : γ122 ≠ γ212) (hsum : γ121 + γ122 ≠ γ211 + γ212) :
    (HolgateCounterexampleBase.basis γ121 γ122 γ211 γ212).etheringtonSolutions = ∅ := by
  ext x
  simp only [Module.Basis.mem_etheringtonSolutions, Set.mem_empty_iff_false, iff_false, not_and]
  intro hx hsol
  have h00 := hsol 0 0
  have h11 := hsol 1 1
  have h01 := hsol 0 1
  have h10 := hsol 1 0
  simp only [Fin.sum_univ_two, HolgateCounterexampleBase.structureConstants_00,
    HolgateCounterexampleBase.structureConstants_11,
    HolgateCounterexampleBase.structureConstants_01,
    HolgateCounterexampleBase.structureConstants_10,
    Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, add_zero, zero_add]
    at h00 h11 h01 h10
  have hx0_cases : x 0 = 0 ∨ x 0 = 1 := by
    have hfac : x 0 * (x 0 - 1) = 0 := by linear_combination h00
    rcases mul_eq_zero.mp hfac with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  have hx1_cases : x 1 = 0 ∨ x 1 = 1 := by
    have hfac : x 1 * (x 1 - 1) = 0 := by linear_combination h11
    rcases mul_eq_zero.mp hfac with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  rcases hx0_cases with hx0 | hx0 <;> rcases hx1_cases with hx1 | hx1
  · apply hx
    ext i
    fin_cases i <;> simp [hx0, hx1]
  · simp only [hx0, hx1, zero_mul, mul_zero, zero_add] at h01 h10
    exact h2 (by linear_combination h10 - h01)
  · simp only [hx0, hx1, zero_mul, mul_zero, add_zero] at h01 h10
    exact h1 (by linear_combination h10 - h01)
  · simp only [hx0, hx1, one_mul] at h01 h10
    exact hsum (by linear_combination h10 - h01)

/-- Coordinate linear equivalence `(HolgateCounterexampleBase × ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)`. -/
def prodCoordEquiv (γ121 γ122 γ211 γ212 : ℝ) :
    (HolgateCounterexampleBase γ121 γ122 γ211 γ212 × ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun u := ![u.1.toFun 0, u.1.toFun 1, u.2]
  invFun x := (⟨![x 0, x 1]⟩, x 2)
  left_inv u := by
    ext i
    · fin_cases i <;> rfl
    · rfl
  right_inv x := by
    ext i
    fin_cases i <;> rfl
  map_add' u v := by
    ext i
    fin_cases i <;> rfl
  map_smul' r u := by
    ext i
    fin_cases i <;> rfl

/-- The canonical basis `(e₁, 0), (e₂, 0), (0, 1)` of `HolgateCounterexampleBase × ℝ`. -/
noncomputable def holgateProdBasis (γ121 γ122 γ211 γ212 : ℝ) :
    Module.Basis (Fin 3) ℝ (HolgateCounterexampleBase γ121 γ122 γ211 γ212 × ℝ) :=
  Module.Basis.ofEquivFun (prodCoordEquiv γ121 γ122 γ211 γ212)

@[simp]
private lemma holgateProdBasis_zero (γ121 γ122 γ211 γ212 : ℝ) :
    holgateProdBasis γ121 γ122 γ211 γ212 0 =
      (HolgateCounterexampleBase.basis γ121 γ122 γ211 γ212 0, 0) := by
  ext i
  · fin_cases i <;> simp [holgateProdBasis, prodCoordEquiv]
  · simp [holgateProdBasis, prodCoordEquiv]

@[simp]
private lemma holgateProdBasis_one (γ121 γ122 γ211 γ212 : ℝ) :
    holgateProdBasis γ121 γ122 γ211 γ212 1 =
      (HolgateCounterexampleBase.basis γ121 γ122 γ211 γ212 1, 0) := by
  ext i
  · fin_cases i <;> simp [holgateProdBasis, prodCoordEquiv]
  · simp [holgateProdBasis, prodCoordEquiv]

@[simp]
private lemma holgateProdBasis_two (γ121 γ122 γ211 γ212 : ℝ) :
    holgateProdBasis γ121 γ122 γ211 γ212 2 = (0, 1) := by
  ext i
  · fin_cases i <;> simp [holgateProdBasis, prodCoordEquiv]
  · simp [holgateProdBasis, prodCoordEquiv]

@[simp]
private lemma holgateProdBasis_repr_zero (γ121 γ122 γ211 γ212 : ℝ)
    (u : HolgateCounterexampleBase γ121 γ122 γ211 γ212 × ℝ) :
    (holgateProdBasis γ121 γ122 γ211 γ212).repr u 0 = u.1.toFun 0 := by
  simp [holgateProdBasis, prodCoordEquiv]

@[simp]
private lemma holgateProdBasis_repr_one (γ121 γ122 γ211 γ212 : ℝ)
    (u : HolgateCounterexampleBase γ121 γ122 γ211 γ212 × ℝ) :
    (holgateProdBasis γ121 γ122 γ211 γ212).repr u 1 = u.1.toFun 1 := by
  simp [holgateProdBasis, prodCoordEquiv]

@[simp]
private lemma holgateProdBasis_repr_two (γ121 γ122 γ211 γ212 : ℝ)
    (u : HolgateCounterexampleBase γ121 γ122 γ211 γ212 × ℝ) :
    (holgateProdBasis γ121 γ122 γ211 γ212).repr u 2 = u.2 := by
  simp [holgateProdBasis, prodCoordEquiv]

/-- **Example 2.7 (Step 2)**: On `HolgateCounterexampleBase × ℝ` with basis
`(e₁, 0), (e₂, 0), (0, 1)`, the Etherington system has unique nontrivial solution `(0, 0, 1)`. -/
theorem example_2_7_prod_unique_etherington {γ121 γ122 γ211 γ212 : ℝ}
    (h1 : γ121 ≠ γ211) (h2 : γ122 ≠ γ212) (hsum : γ121 + γ122 ≠ γ211 + γ212) :
    ∃! x : Fin 3 → ℝ, x ∈ (holgateProdBasis γ121 γ122 γ211 γ212).etheringtonSolutions := by
  have hsc_left : ∀ i j : Fin 2, ∀ k : Fin 2,
      (holgateProdBasis γ121 γ122 γ211 γ212).structureConstants i.castSucc j.castSucc k.castSucc =
        (HolgateCounterexampleBase.basis γ121 γ122 γ211 γ212).structureConstants i j k := by
    intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp
  have hsc_left2 : ∀ i j : Fin 2,
      (holgateProdBasis γ121 γ122 γ211 γ212).structureConstants i.castSucc j.castSucc 2 = 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp
  have hsc_22 :
      (holgateProdBasis γ121 γ122 γ211 γ212).structureConstants 2 2 = ![0, 0, 1] := by
    ext k
    fin_cases k <;> simp
  refine ⟨![0, 0, 1], ?_, ?_⟩ <;> dsimp only
  · rw [Module.Basis.mem_etheringtonSolutions]
    refine ⟨?_, ?_⟩
    · intro h0
      have h2 := congrFun h0 2
      simp at h2
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three]
  · intro x hx
    rw [Module.Basis.mem_etheringtonSolutions] at hx
    have hx_sub : ∀ i j : Fin 2, x i.castSucc * x j.castSucc =
        ∑ k : Fin 2,
          (HolgateCounterexampleBase.basis γ121 γ122 γ211 γ212).structureConstants i j k *
            x k.castSucc := by
      intro i j
      have hij := hx.2 i.castSucc j.castSucc
      rw [Fin.sum_univ_three] at hij
      simp only [Fin.sum_univ_two, Fin.castSucc_zero, Fin.castSucc_one, hsc_left2,
        zero_mul, add_zero] at hij ⊢
      fin_cases i <;> fin_cases j <;> simpa using hij
    have hx01_zero : (fun i : Fin 2 => x i.castSucc) = 0 := by
      by_contra hne
      have hmem : (fun i : Fin 2 => x i.castSucc) ∈
          (HolgateCounterexampleBase.basis γ121 γ122 γ211 γ212).etheringtonSolutions :=
        Module.Basis.mem_etheringtonSolutions.mpr ⟨hne, hx_sub⟩
      rw [example_2_7_base_etherington_empty h1 h2 hsum] at hmem
      exact hmem
    have hx0 : x 0 = 0 := congrFun hx01_zero 0
    have hx1 : x 1 = 0 := congrFun hx01_zero 1
    have hx2_sq := hx.2 2 2
    simp only [Fin.sum_univ_three, hsc_22, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_mul] at hx2_sq
    have h22_2 : (![0, 0, 1] : Fin 3 → ℝ) 2 = 1 := rfl
    rw [h22_2] at hx2_sq
    have hx2_ne : x 2 ≠ 0 := by
      intro h20
      apply hx.1
      ext i
      fin_cases i <;> simp [hx0, hx1, h20]
    have hx2 : x 2 = 1 := by
      have hfac : x 2 * (x 2 - 1) = 0 := by linear_combination hx2_sq
      rcases mul_eq_zero.mp hfac with h | h
      · exact absurd h hx2_ne
      · exact sub_eq_zero.mp h
    ext i
    fin_cases i <;> simp [hx0, hx1, hx2]

/-- **Example 2.7 (Step 3)**: The second projection `π₂ : A × ℝ →ₙₐ[ℝ] ℝ` is the unique weight
homomorphism of `HolgateCounterexampleBase × ℝ`. -/
theorem example_2_7_prod_unique_weightHom {γ121 γ122 γ211 γ212 : ℝ}
    (h1 : γ121 ≠ γ211) (h2 : γ122 ≠ γ212) (hsum : γ121 + γ122 ≠ γ211 + γ212) :
    ∃! ω : (HolgateCounterexampleBase γ121 γ122 γ211 γ212 × ℝ) →ₙₐ[ℝ] ℝ, ω ≠ 0 :=
  (theorem_2_6 (holgateProdBasis γ121 γ122 γ211 γ212)).mpr
    (example_2_7_prod_unique_etherington h1 h2 hsum)

/-- **Example 2.7 (Identification of `π₂`)**: The second projection `π₂ : A × ℝ →ₙₐ[ℝ] ℝ` is a
weight homomorphism and equals the unique weight homomorphism of
`HolgateCounterexampleBase × ℝ`. -/
theorem example_2_7_snd_unique_weightHom {γ121 γ122 γ211 γ212 : ℝ}
    (h1 : γ121 ≠ γ211) (h2 : γ122 ≠ γ212) (hsum : γ121 + γ122 ≠ γ211 + γ212) :
    let π₂ : (HolgateCounterexampleBase γ121 γ122 γ211 γ212 × ℝ) →ₙₐ[ℝ] ℝ :=
      NonUnitalAlgHom.snd ℝ (HolgateCounterexampleBase γ121 γ122 γ211 γ212) ℝ
    π₂ ≠ 0 ∧ ∀ ω : (HolgateCounterexampleBase γ121 γ122 γ211 γ212 × ℝ) →ₙₐ[ℝ] ℝ,
      ω ≠ 0 → ω = π₂ := by
  intro π₂
  have hπ₂ : π₂ ≠ 0 := by
    intro h0
    have h10 := congrArg (fun f => f (0, (1 : ℝ))) h0
    simp [π₂] at h10
  obtain ⟨ω₀, _, huniq⟩ := example_2_7_prod_unique_weightHom h1 h2 hsum
  exact ⟨hπ₂, fun ω hω => (huniq ω hω).trans (huniq π₂ hπ₂).symm⟩

/-- **Example 2.7 (Step 4)**: For the unique weight homomorphism `π₂ : A × ℝ →ₙₐ[ℝ] ℝ`, the element
`(e₁, 0)` lies in the kernel of `π₂` yet satisfies `(e₁, 0) * (e₁, 0) = (e₁, 0) ≠ 0`, so the
kernel is not nil. -/
theorem example_2_7_ker_not_nil (γ121 γ122 γ211 γ212 : ℝ) :
    let e₁0 : HolgateCounterexampleBase γ121 γ122 γ211 γ212 × ℝ :=
      (HolgateCounterexampleBase.basis γ121 γ122 γ211 γ212 0, 0)
    NonUnitalAlgHom.snd ℝ (HolgateCounterexampleBase γ121 γ122 γ211 γ212) ℝ e₁0 = 0 ∧
      e₁0 * e₁0 = e₁0 ∧ e₁0 ≠ 0 := by
  refine ⟨rfl, ?_, ?_⟩
  · ext i
    · fin_cases i <;> simp
    · simp
  · intro h0
    have hfst := congrFun (congrArg (fun u => u.1.toFun) h0) 0
    simp at hfst

/-- Concrete non-vacuous specialization of Example 2.7
(`γ121 = 2, γ122 = 0, γ211 = 0, γ212 = 1`). -/
theorem example_2_7_concrete_witness :
    (∃! ω : (HolgateCounterexampleBase 2 0 0 1 × ℝ) →ₙₐ[ℝ] ℝ, ω ≠ 0) ∧
      ∃ a : HolgateCounterexampleBase 2 0 0 1 × ℝ,
        NonUnitalAlgHom.snd ℝ (HolgateCounterexampleBase 2 0 0 1) ℝ a = 0 ∧
          a * a = a ∧ a ≠ 0 :=
  ⟨example_2_7_prod_unique_weightHom (by norm_num) (by norm_num) (by norm_num),
    ⟨(HolgateCounterexampleBase.basis 2 0 0 1 0, 0), example_2_7_ker_not_nil 2 0 0 1⟩⟩

end Example2_7

section Example2_12

/-- The `3`-dimensional non-commutative baric algebra `TwoWeightExampleAlgebra K` of Example
2.12. -/
@[ext]
structure TwoWeightExampleAlgebra (K : Type*) where
  /-- Coordinate vector in `Fin 3 → K`. -/
  toFun : Fin 3 → K

namespace TwoWeightExampleAlgebra

variable (K : Type*) [Field K]

instance : Zero (TwoWeightExampleAlgebra K) := ⟨⟨0⟩⟩
instance : Add (TwoWeightExampleAlgebra K) := ⟨fun u v => ⟨u.toFun + v.toFun⟩⟩
instance : Neg (TwoWeightExampleAlgebra K) := ⟨fun u => ⟨-u.toFun⟩⟩
instance : Sub (TwoWeightExampleAlgebra K) := ⟨fun u v => ⟨u.toFun - v.toFun⟩⟩
instance : SMul ℕ (TwoWeightExampleAlgebra K) := ⟨fun n u => ⟨n • u.toFun⟩⟩
instance : SMul ℤ (TwoWeightExampleAlgebra K) := ⟨fun n u => ⟨n • u.toFun⟩⟩
instance : SMul K (TwoWeightExampleAlgebra K) := ⟨fun r u => ⟨r • u.toFun⟩⟩

@[simp]
private lemma zero_toFun : (0 : TwoWeightExampleAlgebra K).toFun = 0 := rfl

@[simp]
private lemma add_toFun (u v : TwoWeightExampleAlgebra K) :
    (u + v).toFun = u.toFun + v.toFun := rfl

@[simp]
private lemma smul_toFun (r : K) (u : TwoWeightExampleAlgebra K) :
    (r • u).toFun = r • u.toFun := rfl

instance : AddCommGroup (TwoWeightExampleAlgebra K) where
  add_assoc u v w := by ext i; exact add_assoc _ _ _
  zero_add u := by ext i; exact zero_add _
  add_zero u := by ext i; exact add_zero _
  nsmul := (· • ·)
  nsmul_zero u := by ext i; exact zero_nsmul _
  nsmul_succ n u := by ext i; exact succ_nsmul _ _
  zsmul := (· • ·)
  zsmul_zero' u := by ext i; exact zero_zsmul _
  zsmul_succ' n u := by ext i; exact SubNegMonoid.zsmul_succ' n (u.toFun i)
  zsmul_neg' n u := by ext i; exact SubNegMonoid.zsmul_neg' n (u.toFun i)
  sub_eq_add_neg u v := by ext i; exact sub_eq_add_neg _ _
  neg_add_cancel u := by ext i; exact neg_add_cancel _
  add_comm u v := by ext i; exact add_comm _ _

instance : Module K (TwoWeightExampleAlgebra K) where
  one_smul u := by ext i; exact one_smul K (u.toFun i)
  mul_smul r s u := by ext i; exact mul_smul r s (u.toFun i)
  smul_zero r := by ext i; exact smul_zero r
  smul_add r u v := by ext i; exact smul_add r (u.toFun i) (v.toFun i)
  add_smul r s u := by ext i; exact add_smul r s (u.toFun i)
  zero_smul u := by ext i; exact zero_smul K (u.toFun i)

/-- Coordinate multiplication formula on `TwoWeightExampleAlgebra K`. -/
def mulAux (u v : TwoWeightExampleAlgebra K) : TwoWeightExampleAlgebra K :=
  ⟨![u.toFun 0 * v.toFun 1,
    u.toFun 0 * v.toFun 0 + u.toFun 1 * v.toFun 1 + u.toFun 2 * v.toFun 2 +
      u.toFun 0 * v.toFun 2 + u.toFun 2 * v.toFun 0,
    u.toFun 1 * v.toFun 0 + u.toFun 1 * v.toFun 2 + u.toFun 2 * v.toFun 1]⟩

instance : NonUnitalNonAssocRing (TwoWeightExampleAlgebra K) where
  mul := mulAux K
  left_distrib u v w := by
    ext i
    change (mulAux K u (v + w)).toFun i =
      (mulAux K u v).toFun i + (mulAux K u w).toFun i
    dsimp only [mulAux, add_toFun, Pi.add_apply]
    fin_cases i <;> simp <;> ring
  right_distrib u v w := by
    ext i
    change (mulAux K (u + v) w).toFun i =
      (mulAux K u w).toFun i + (mulAux K v w).toFun i
    dsimp only [mulAux, add_toFun, Pi.add_apply]
    fin_cases i <;> simp <;> ring
  zero_mul u := by
    ext i
    change (mulAux K 0 u).toFun i = 0
    dsimp only [mulAux, zero_toFun, Pi.zero_apply]
    fin_cases i <;> simp
  mul_zero u := by
    ext i
    change (mulAux K u 0).toFun i = 0
    dsimp only [mulAux, zero_toFun, Pi.zero_apply]
    fin_cases i <;> simp

@[simp]
private lemma mul_toFun (u v : TwoWeightExampleAlgebra K) :
    (u * v).toFun =
      ![u.toFun 0 * v.toFun 1,
        u.toFun 0 * v.toFun 0 + u.toFun 1 * v.toFun 1 + u.toFun 2 * v.toFun 2 +
          u.toFun 0 * v.toFun 2 + u.toFun 2 * v.toFun 0,
        u.toFun 1 * v.toFun 0 + u.toFun 1 * v.toFun 2 + u.toFun 2 * v.toFun 1] :=
  rfl

instance : SMulCommClass K (TwoWeightExampleAlgebra K) (TwoWeightExampleAlgebra K) where
  smul_comm r u v := by
    ext i
    fin_cases i <;> simp <;> ring

instance : IsScalarTower K (TwoWeightExampleAlgebra K) (TwoWeightExampleAlgebra K) where
  smul_assoc r u v := by
    ext i
    fin_cases i <;> simp <;> ring

/-- Coordinate linear equivalence `TwoWeightExampleAlgebra K ≃ₗ[K] (Fin 3 → K)`. -/
def coordEquiv : TwoWeightExampleAlgebra K ≃ₗ[K] (Fin 3 → K) where
  toFun := toFun
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Standard basis `e₁, e₂, e₃` of `TwoWeightExampleAlgebra K`. -/
noncomputable def basis : Module.Basis (Fin 3) K (TwoWeightExampleAlgebra K) :=
  Module.Basis.ofEquivFun (coordEquiv K)

@[simp]
private lemma basis_apply (i : Fin 3) : basis K i = ⟨Pi.single i 1⟩ := by
  ext j
  simp [basis, coordEquiv]

@[simp]
private lemma basis_repr_apply (u : TwoWeightExampleAlgebra K) (i : Fin 3) :
    (basis K).repr u i = u.toFun i := by
  simp [basis, coordEquiv]

end TwoWeightExampleAlgebra

/-- **Example 2.12 (Non-commutativity)**: `TwoWeightExampleAlgebra K` is not commutative
(`e₁ * e₂ = e₁ ≠ e₃ = e₂ * e₁`). -/
theorem example_2_12_not_comm (K : Type*) [Field K] :
    ∃ a b : TwoWeightExampleAlgebra K, a * b ≠ b * a := by
  let b := TwoWeightExampleAlgebra.basis K
  refine ⟨b 0, b 1, fun hcomm => ?_⟩
  have h0 := congrFun (congrArg TwoWeightExampleAlgebra.toFun hcomm) 0
  simp [b] at h0

/-- **Example 2.12 (Nontrivial Etherington solutions)**: Over any field `K`, the nontrivial
solutions of Etherington's system for `TwoWeightExampleAlgebra K` are precisely `(1, 1, 1)` and
`(-1, 1, -1)`. -/
theorem example_2_12_etheringtonSolutions_eq (K : Type*) [Field K] :
    (TwoWeightExampleAlgebra.basis K).etheringtonSolutions = {![1, 1, 1], ![-1, 1, -1]} := by
  ext x
  simp only [Module.Basis.mem_etheringtonSolutions, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx, hsol⟩
    have h00 := hsol 0 0
    have h11 := hsol 1 1
    have h22 := hsol 2 2
    have h01 := hsol 0 1
    have h10 := hsol 1 0
    have h02 := hsol 0 2
    have h20 := hsol 2 0
    have h12 := hsol 1 2
    have h21 := hsol 2 1
    simp only [Fin.sum_univ_three, Module.Basis.structureConstants_apply,
      TwoWeightExampleAlgebra.basis_apply, TwoWeightExampleAlgebra.basis_repr_apply,
      TwoWeightExampleAlgebra.mul_toFun, Pi.single_apply] at h00 h11 h22 h01 h10 h02 h20 h12 h21
    norm_num at h00 h11 h22 h01 h10 h02 h20 h12 h21
    have hx1_cases : x 1 = 0 ∨ x 1 = 1 := by
      have hfac : x 1 * (x 1 - 1) = 0 := by linear_combination h11
      rcases mul_eq_zero.mp hfac with h | h
      · exact Or.inl h
      · exact Or.inr (sub_eq_zero.mp h)
    rcases hx1_cases with hx1 | hx1
    · exfalso
      rw [hx1] at h00 h22
      have hx0 : x 0 = 0 := mul_self_eq_zero.mp h00
      have hx2 : x 2 = 0 := mul_self_eq_zero.mp h22
      apply hx
      ext i
      fin_cases i <;> simp [hx0, hx1, hx2]
    · rw [hx1, one_mul] at h10
      rw [hx1] at h00
      have hx0_cases : x 0 = 1 ∨ x 0 = -1 := by
        have hfac : (x 0 - 1) * (x 0 + 1) = 0 := by linear_combination h00
        rcases mul_eq_zero.mp hfac with h | h
        · exact Or.inl (sub_eq_zero.mp h)
        · exact Or.inr (eq_neg_of_add_eq_zero_left h)
      rcases hx0_cases with hx0 | hx0
      · left
        ext i
        fin_cases i <;> simp [hx0, hx1, ← h10]
      · right
        ext i
        fin_cases i <;> simp [hx0, hx1, ← h10]
  · rintro (rfl | rfl)
    · refine ⟨?_, ?_⟩
      · intro h0
        exact one_ne_zero (congrFun h0 0)
      · intro i j
        fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three]
    · refine ⟨?_, ?_⟩
      · intro h0
        exact one_ne_zero (congrFun h0 1)
      · intro i j
        fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three]

/-- **Example 2.12 (Two weight homomorphisms)**: Over any field `K` of characteristic `≠ 2`,
`TwoWeightExampleAlgebra K` is a non-commutative baric algebra with precisely two distinct
weight homomorphisms. -/
theorem example_2_12_two_weightHoms (K : Type*) [Field K] [NeZero (2 : K)] :
    ∃ ω₁ ω₂ : TwoWeightExampleAlgebra K →ₙₐ[K] K,
      ω₁ ≠ 0 ∧ ω₂ ≠ 0 ∧ ω₁ ≠ ω₂ ∧
        ∀ ω : TwoWeightExampleAlgebra K →ₙₐ[K] K, ω ≠ 0 → ω = ω₁ ∨ ω = ω₂ := by
  let b := TwoWeightExampleAlgebra.basis K
  let φ := proposition_2_1 b
  have hmem₁ : (![1, 1, 1] : Fin 3 → K) ∈ b.etheringtonSolutions := by
    rw [example_2_12_etheringtonSolutions_eq]
    simp
  have hmem₂ : (![-1, 1, -1] : Fin 3 → K) ∈ b.etheringtonSolutions := by
    rw [example_2_12_etheringtonSolutions_eq]
    simp
  let s₁ : b.etheringtonSolutions := ⟨![1, 1, 1], hmem₁⟩
  let s₂ : b.etheringtonSolutions := ⟨![-1, 1, -1], hmem₂⟩
  let ω₁ := φ.symm s₁
  let ω₂ := φ.symm s₂
  refine ⟨ω₁.1, ω₂.1, (NonAssocRing.mem_weightHomSet K _).mp ω₁.property,
    (NonAssocRing.mem_weightHomSet K _).mp ω₂.property, ?_, ?_⟩
  · intro heq
    have hsub : ω₁ = ω₂ := Subtype.ext heq
    have hsol := φ.symm.injective hsub
    have h0 := congrFun (congrArg Subtype.val hsol) 0
    simp only [s₁, s₂, Matrix.cons_val_zero] at h0
    have h2 : (2 : K) = 0 := by linear_combination h0
    exact NeZero.ne (2 : K) h2
  · intro ω hω
    let w : NonAssocRing.weightHomSet K (TwoWeightExampleAlgebra K) :=
      ⟨ω, (NonAssocRing.mem_weightHomSet K _).mpr hω⟩
    let f : Fin 3 → K := (φ w).1
    have hsol : f ∈ b.etheringtonSolutions := (φ w).2
    rw [example_2_12_etheringtonSolutions_eq] at hsol
    rcases hsol with h1 | h2
    · left
      have hsub : φ w = s₁ := Subtype.ext h1
      have hw : w = φ.symm s₁ := (Equiv.eq_symm_apply φ).mpr hsub
      exact congrArg Subtype.val hw
    · right
      have hsub : φ w = s₂ := Subtype.ext h2
      have hw : w = φ.symm s₂ := (Equiv.eq_symm_apply φ).mpr hsub
      exact congrArg Subtype.val hw

end Example2_12

section Remark2_13

variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [SMulCommClass K A A] [IsScalarTower K A A]

private lemma two_dim_comm_of_basis_comm (b : Module.Basis (Fin 2) K A)
    (hbasis : b 0 * b 1 = b 1 * b 0) (x y : A) : x * y = y * x := by
  have hx : x = b.repr x 0 • b 0 + b.repr x 1 • b 1 := by
    conv_lhs => rw [← b.sum_repr x]
    rw [Fin.sum_univ_two]
  have hy : y = b.repr y 0 • b 0 + b.repr y 1 • b 1 := by
    conv_lhs => rw [← b.sum_repr y]
    rw [Fin.sum_univ_two]
  rw [hx, hy]
  simp only [add_mul, mul_add, smul_mul_smul_comm]
  rw [hbasis]
  have h01 : (b.repr x 0 * b.repr y 1) • (b 1 * b 0) + (b.repr x 1 * b.repr y 0) • (b 1 * b 0) =
      (b.repr y 0 * b.repr x 1) • (b 1 * b 0) + (b.repr y 1 * b.repr x 0) • (b 1 * b 0) := by
    rw [← add_smul, ← add_smul]
    congr 1
    ring
  calc
    ((b.repr x 0 * b.repr y 0) • (b 0 * b 0) + (b.repr x 1 * b.repr y 0) • (b 1 * b 0)) +
        ((b.repr x 0 * b.repr y 1) • (b 1 * b 0) + (b.repr x 1 * b.repr y 1) • (b 1 * b 1))
        = (b.repr y 0 * b.repr x 0) • (b 0 * b 0) +
            ((b.repr x 0 * b.repr y 1) • (b 1 * b 0) + (b.repr x 1 * b.repr y 0) • (b 1 * b 0)) +
            (b.repr y 1 * b.repr x 1) • (b 1 * b 1) := by
          rw [mul_comm (b.repr x 0) (b.repr y 0), mul_comm (b.repr x 1) (b.repr y 1)]
          abel
    _ = (b.repr y 0 * b.repr x 0) • (b 0 * b 0) +
          ((b.repr y 0 * b.repr x 1) • (b 1 * b 0) + (b.repr y 1 * b.repr x 0) • (b 1 * b 0)) +
          (b.repr y 1 * b.repr x 1) • (b 1 * b 1) := by
          rw [h01]
    _ = ((b.repr y 0 * b.repr x 0) • (b 0 * b 0) + (b.repr y 1 * b.repr x 0) • (b 1 * b 0)) +
          ((b.repr y 0 * b.repr x 1) • (b 1 * b 0) + (b.repr y 1 * b.repr x 1) • (b 1 * b 1)) := by
          abel

private lemma two_dim_noncomm_unique_solution (b : Module.Basis (Fin 2) K A)
    (hnoncomm : ¬ ∀ x y : A, x * y = y * x) :
    ∀ x y : Fin 2 → K, x ∈ b.etheringtonSolutions → y ∈ b.etheringtonSolutions → x = y := by
  have hb_ne : b 0 * b 1 ≠ b 1 * b 0 := fun h => hnoncomm (two_dim_comm_of_basis_comm b h)
  have hsc_ne : b.structureConstants 0 1 0 ≠ b.structureConstants 1 0 0 ∨
      b.structureConstants 0 1 1 ≠ b.structureConstants 1 0 1 := by
    by_contra h
    push Not at h
    apply hb_ne
    rw [b.mul_eq_sum_structureConstants 0 1, b.mul_eq_sum_structureConstants 1 0,
      Fin.sum_univ_two, Fin.sum_univ_two, h.1, h.2]
  have hlin : ∀ z : Fin 2 → K, z ∈ b.etheringtonSolutions →
      (b.structureConstants 0 1 0 - b.structureConstants 1 0 0) * z 0 +
        (b.structureConstants 0 1 1 - b.structureConstants 1 0 1) * z 1 = 0 := by
    intro z hz
    have hz_sol := Module.Basis.mem_etheringtonSolutions.mp hz
    have h01 := hz_sol.2 0 1
    have h10 := hz_sol.2 1 0
    rw [Fin.sum_univ_two] at h01 h10
    have hcomm : z 0 * z 1 = z 1 * z 0 := mul_comm (z 0) (z 1)
    linear_combination hcomm - (h01 - h10)
  rcases hsc_ne with h0 | h1
  · have hd : b.structureConstants 0 1 0 - b.structureConstants 1 0 0 ≠ 0 := sub_ne_zero.mpr h0
    let c : K := -(b.structureConstants 0 1 1 - b.structureConstants 1 0 1) /
      (b.structureConstants 0 1 0 - b.structureConstants 1 0 0)
    have hrel : ∀ z : Fin 2 → K, z ∈ b.etheringtonSolutions → z 0 = c * z 1 := by
      intro z hz
      have hl := hlin z hz
      dsimp only [c]
      field_simp [hd]
      linear_combination hl
    have hval1 : ∀ z : Fin 2 → K, z ∈ b.etheringtonSolutions →
        z 1 = b.structureConstants 1 1 0 * c + b.structureConstants 1 1 1 := by
      intro z hz
      have hz_sol := Module.Basis.mem_etheringtonSolutions.mp hz
      have hz1_ne : z 1 ≠ 0 := by
        intro h10
        apply hz_sol.1
        ext i
        fin_cases i
        · simp [hrel z hz, h10]
        · exact h10
      have h11 := hz_sol.2 1 1
      rw [Fin.sum_univ_two, hrel z hz] at h11
      have hfac :
          z 1 * (z 1 - (b.structureConstants 1 1 0 * c + b.structureConstants 1 1 1)) = 0 := by
        linear_combination h11
      rcases mul_eq_zero.mp hfac with h | h
      · exact absurd h hz1_ne
      · exact sub_eq_zero.mp h
    intro x y hx hy
    ext i
    fin_cases i
    · simp [hrel x hx, hrel y hy, hval1 x hx, hval1 y hy]
    · simp [hval1 x hx, hval1 y hy]
  · have hd : b.structureConstants 0 1 1 - b.structureConstants 1 0 1 ≠ 0 := sub_ne_zero.mpr h1
    let c : K := -(b.structureConstants 0 1 0 - b.structureConstants 1 0 0) /
      (b.structureConstants 0 1 1 - b.structureConstants 1 0 1)
    have hrel : ∀ z : Fin 2 → K, z ∈ b.etheringtonSolutions → z 1 = c * z 0 := by
      intro z hz
      have hl := hlin z hz
      dsimp only [c]
      field_simp [hd]
      linear_combination hl
    have hval0 : ∀ z : Fin 2 → K, z ∈ b.etheringtonSolutions →
        z 0 = b.structureConstants 0 0 0 + b.structureConstants 0 0 1 * c := by
      intro z hz
      have hz_sol := Module.Basis.mem_etheringtonSolutions.mp hz
      have hz0_ne : z 0 ≠ 0 := by
        intro h00
        apply hz_sol.1
        ext i
        fin_cases i
        · exact h00
        · simp [hrel z hz, h00]
      have h00 := hz_sol.2 0 0
      rw [Fin.sum_univ_two, hrel z hz] at h00
      have hfac :
          z 0 * (z 0 - (b.structureConstants 0 0 0 + b.structureConstants 0 0 1 * c)) = 0 := by
        linear_combination h00
      rcases mul_eq_zero.mp hfac with h | h
      · exact absurd h hz0_ne
      · exact sub_eq_zero.mp h
    intro x y hx hy
    ext i
    fin_cases i
    · simp [hval0 x hx, hval0 y hy]
    · simp [hrel x hx, hrel y hy, hval0 x hx, hval0 y hy]

/-- **Remark 2.13**: Every `2`-dimensional non-commutative baric algebra over a field `K` has a
unique weight homomorphism. -/
theorem remark_2_13_two_dim_noncomm_unique_weightHom (b : Module.Basis (Fin 2) K A)
    (hbaric : NonAssocRing.IsBaric K A) (hnoncomm : ¬ ∀ x y : A, x * y = y * x) :
    ∃! ω : A →ₙₐ[K] K, ω ≠ 0 := by
  rw [theorem_2_6 b]
  obtain ⟨x₀, hx₀⟩ := (proposition_2_2 b).mp hbaric
  exact ⟨x₀, hx₀, fun x hx => two_dim_noncomm_unique_solution b hnoncomm x x₀ hx hx₀⟩

end Remark2_13

end Papers.arxiv_2412_04612
