module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Calderini, Roberto Civino, Riccardo
   Invernizzi, "Optimal s-boxes against alternative operations and linear propagation",
   arXiv:2403.20059 (v1), https://arxiv.org/abs/2403.20059, DOI:
   https://doi.org/10.1016/j.disc.2025.114870. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_20059.OptimalSBoxes
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Alternative Affine Invariance, $H_\circ$-Cosets, and Absence of $\delta^\circ_f \in \{2, 14\}$

This module formalizes the second part of Section 3 (`sec3_sbox.tex`) of Calderini, Civino, and
Invernizzi (*Optimal s-boxes against alternative operations and linear propagation*,
`arXiv:2403.20059v1`):

1. **Affine invariance wrt `∘` (`prop:diff_inv_ho` & Erratum 3)**: `altAffineMap`,
   `altDDTEntry_comp_altAffineEquiv`, `altDifferentialUniformity_comp_altAffineEquiv`, and
   `exists_altDDTEntry_comp_altAffineEquiv_ne_paper_rhs`.
2. **Coset invariance under $H_\circ$**: `altLinearEquivOfMemAltAutGroup`,
   `altDDTEntry_coset_altAutGroup`, and `altDifferentialUniformity_coset_altAutGroup`.
3. **Linear isomorphism remark & absence of $\delta^\circ_f \in \{2, 14\}$ on $\mathbb{F}_2^4$**:
   `conjByAltLinearEquiv`, `altDifferentialUniformity_conjByAltLinearEquiv`,
   `not_isAPN_of_bijective_bitVec4`, and
   `altDifferentialUniformity_ne_two_and_ne_fourteen_bitVec4`.

All results are proved under standard Lean axioms.
-/

public section

open scoped Affine

namespace Papers.arxiv_2403_20059

section ZMod2Helpers

private lemma zmod2_add_self {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  have h1 : (1 : ZMod 2) + 1 = 0 := by decide
  calc x + x = (1 : ZMod 2) • x + (1 : ZMod 2) • x := by simp
    _ = ((1 : ZMod 2) + 1) • x := (add_smul 1 1 x).symm
    _ = 0 := by rw [h1, zero_smul]

private lemma zmod2_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · left; rfl
  · right; rfl

private def withAltOpEquiv {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {T : Subgroup (V ≃ᵃ[ZMod 2] V)} (hT : IsRegularElemAbelianTwoSubgroup T) :
    WithAltOp hT ≃ V where
  toFun := WithAltOp.val
  invFun := WithAltOp.ofVal
  left_inv := WithAltOp.ofVal_val hT
  right_inv := WithAltOp.val_ofVal hT

end ZMod2Helpers

/-! ### Affine Invariance wrt `∘` (`prop:diff_inv_ho`) & Erratum 3 -/

section AltAffineInvariance

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
variable {T : Subgroup (V ≃ᵃ[ZMod 2] V)}

/-- View an affine equivalence `g : WithAltOp hT ≃ᵃ[ZMod 2] WithAltOp hT` wrt `∘` as a map
`V → V`. -/
def altAffineMap {hT : IsRegularElemAbelianTwoSubgroup T}
    (g : WithAltOp hT ≃ᵃ[ZMod 2] WithAltOp hT) (x : V) : V :=
  (g (WithAltOp.ofVal x)).val

theorem altAffineMap_def {hT : IsRegularElemAbelianTwoSubgroup T}
    (g : WithAltOp hT ≃ᵃ[ZMod 2] WithAltOp hT) :
    altAffineMap g = fun x ↦ (g (WithAltOp.ofVal x)).val := by ext x; rw [altAffineMap]

@[simp]
theorem altAffineMap_apply {hT : IsRegularElemAbelianTwoSubgroup T}
    (g : WithAltOp hT ≃ᵃ[ZMod 2] WithAltOp hT) (x : V) :
    altAffineMap g x = (g (WithAltOp.ofVal x)).val := by rw [altAffineMap_def]

/-- Proposition `prop:diff_inv_ho` (corrected): under postfix composition `x ↦ g₂ (f (g₁ x))`
with `g₁, g₂ ∈ AGL(V, ∘)`, `δ^∘_{g₁ f g₂}(a, b) = δ^∘_f(g₁^{lin}(a), (g₂^{lin})^{-1}(b))`. -/
theorem altDDTEntry_comp_altAffineEquiv (hT : IsRegularElemAbelianTwoSubgroup T)
    (g₁ g₂ : WithAltOp hT ≃ᵃ[ZMod 2] WithAltOp hT) (f : V → V) (a b : V) :
    altDDTEntry hT (altAffineMap g₂ ∘ f ∘ altAffineMap g₁) a b =
      altDDTEntry hT f (g₁.linear (WithAltOp.ofVal a)).val
        (g₂.linear.symm (WithAltOp.ofVal b)).val := by
  have hlift : liftAlt hT (altAffineMap g₂ ∘ f ∘ altAffineMap g₁) = ⇑g₂ ∘ liftAlt hT f ∘ ⇑g₁ := by
    ext x; simp [altAffineMap_apply, liftAlt_apply]
  rw [altDDTEntry_def, hlift, BooleanFunction.ddtEntry_comp_affineEquiv]; simp [altDDTEntry_def]

/-- Proposition `prop:diff_inv_ho`: `∘`-differential uniformity is invariant under composition
with `∘`-affine equivalences `g₁, g₂ ∈ AGL(V, ∘)`. -/
@[simp]
theorem altDifferentialUniformity_comp_altAffineEquiv (hT : IsRegularElemAbelianTwoSubgroup T)
    (g₁ g₂ : WithAltOp hT ≃ᵃ[ZMod 2] WithAltOp hT) (f : V → V) :
    altDifferentialUniformity hT (altAffineMap g₂ ∘ f ∘ altAffineMap g₁) =
      altDifferentialUniformity hT f := by
  have hlift : liftAlt hT (altAffineMap g₂ ∘ f ∘ altAffineMap g₁) = ⇑g₂ ∘ liftAlt hT f ∘ ⇑g₁ := by
    ext x; simp [altAffineMap_apply, liftAlt_apply]
  rw [altDifferentialUniformity_def, hlift, BooleanFunction.differentialUniformity_comp_affineEquiv,
    ← altDifferentialUniformity_def]

/-- Erratum 3 counterexample on `BitVec4`: the paper's unlinearized swapped formula
`δ^∘_{g₁ f g₂}(a, b) = δ^∘_f(g₂(a), g₁⁻¹(b))` fails even for `f = id` and translations
`g₁, g₂ ∈ AGL(BitVec4, ∘)`. -/
theorem exists_altDDTEntry_comp_altAffineEquiv_ne_paper_rhs :
    let hT := isRegularElemAbelianTwoSubgroup_xorTranslationSubgroup (V := BitVec4)
    ∃ (f : BitVec4 → BitVec4) (g₁ g₂ : WithAltOp hT ≃ᵃ[ZMod 2] WithAltOp hT) (a b : BitVec4),
      Function.Bijective f ∧
      altDDTEntry hT (altAffineMap g₂ ∘ f ∘ altAffineMap g₁) a b ≠
        altDDTEntry hT f (altAffineMap g₂ a) (altAffineMap g₁.symm b) := by
  intro hT
  have hfin : Fintype (WithAltOp hT) := Fintype.ofEquiv BitVec4 (withAltOpEquiv hT).symm
  let c : BitVec4 := fun _ ↦ 1
  have hc : c ≠ 0 := fun h0 ↦ by have h := congrFun h0 0; simp [c] at h
  let g₁ : WithAltOp hT ≃ᵃ[ZMod 2] WithAltOp hT :=
    AffineEquiv.vaddConst (ZMod 2) (WithAltOp.ofVal c)
  refine ⟨id, g₁, 1, 0, 0, Function.bijective_id, ?_⟩
  have hlhs : altDDTEntry hT (altAffineMap (1 : WithAltOp hT ≃ᵃ[ZMod 2] WithAltOp hT) ∘ id ∘
      altAffineMap g₁) 0 0 = 16 := by
    rw [altDDTEntry_comp_altAffineEquiv, altDDTEntry_def]
    have hlift_id : liftAlt hT (id : BitVec4 → BitVec4) = id := by ext x; simp [liftAlt_apply]
    have hlin0 : (g₁.linear (WithAltOp.ofVal 0)).val = 0 := by simp [g₁]
    have hlin1 : (((1 : WithAltOp hT ≃ᵃ[ZMod 2] WithAltOp hT).linear.symm)
        (WithAltOp.ofVal 0)).val = 0 := rfl
    rw [hlin0, hlin1, hlift_id, BooleanFunction.ddtEntry_id_self,
      @Nat.card_eq_fintype_card _ hfin, Fintype.card_congr (withAltOpEquiv hT)]
    decide
  have hrhs_g2 : altAffineMap (1 : WithAltOp hT ≃ᵃ[ZMod 2] WithAltOp hT) 0 = 0 := rfl
  have hrhs_g1 : altAffineMap g₁.symm 0 = c := by simp [altAffineMap_apply, g₁]
  have hrhs : altDDTEntry hT id (altAffineMap (1 : WithAltOp hT ≃ᵃ[ZMod 2] WithAltOp hT) 0)
      (altAffineMap g₁.symm 0) = 0 := by
    rw [hrhs_g2, hrhs_g1, altDDTEntry_def]
    have hlift_id : liftAlt hT (id : BitVec4 → BitVec4) = id := by ext x; simp [liftAlt_apply]
    rw [hlift_id]
    exact BooleanFunction.ddtEntry_id_of_ne (fun h0 ↦ hc (congrArg WithAltOp.val h0))
  omega

end AltAffineInvariance

/-! ### Coset Invariance under $H_\circ$ (`sec3_sbox.tex` L68–78) -/

section AltAutCoset

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
variable {T : Subgroup (V ≃ᵃ[ZMod 2] V)}

/-- Every automorphism `h ∈ H_∘` induces a `(ZMod 2)`-linear automorphism of `WithAltOp hT`. -/
def altLinearEquivOfMemAltAutGroup (hT : IsRegularElemAbelianTwoSubgroup T)
    {h : V ≃ₗ[ZMod 2] V} (hh : h ∈ altAutGroup hT) :
    WithAltOp hT ≃ₗ[ZMod 2] WithAltOp hT where
  toFun x := WithAltOp.ofVal (h x.val)
  invFun y := WithAltOp.ofVal (h.symm y.val)
  left_inv x := WithAltOp.ext hT (h.symm_apply_apply x.val)
  right_inv y := WithAltOp.ext hT (h.apply_symm_apply y.val)
  map_add' x y := WithAltOp.ext hT ((mem_altAutGroup_iff hT).mp hh x.val y.val)
  map_smul' c x := by
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · simp only [zero_smul, map_zero]; exact WithAltOp.ext hT (by simp)
    · simp only [one_smul, RingHom.id_apply]

@[simp]
theorem altLinearEquivOfMemAltAutGroup_apply (hT : IsRegularElemAbelianTwoSubgroup T)
    {h : V ≃ₗ[ZMod 2] V} (hh : h ∈ altAutGroup hT) (x : WithAltOp hT) :
    altLinearEquivOfMemAltAutGroup hT hh x = WithAltOp.ofVal (h x.val) := by
  rw [altLinearEquivOfMemAltAutGroup]; rfl

@[simp]
theorem altLinearEquivOfMemAltAutGroup_symm_apply (hT : IsRegularElemAbelianTwoSubgroup T)
    {h : V ≃ₗ[ZMod 2] V} (hh : h ∈ altAutGroup hT) (y : WithAltOp hT) :
    (altLinearEquivOfMemAltAutGroup hT hh).symm y = WithAltOp.ofVal (h.symm y.val) := by
  rw [altLinearEquivOfMemAltAutGroup]; rfl

/-- Exact DDT coset formula under `H_∘` (`sec3_sbox.tex` L68–78). -/
theorem altDDTEntry_coset_altAutGroup (hT : IsRegularElemAbelianTwoSubgroup T)
    (g₁ g₂ h₁ h₂ : V ≃ₗ[ZMod 2] V) (hh₁ : h₁ ∈ altAutGroup hT) (hh₂ : h₂ ∈ altAutGroup hT)
    (f : V → V) (a b : V) :
    altDDTEntry hT ((h₂ * g₂) ∘ f ∘ (g₁ * h₁)) a b =
      altDDTEntry hT (g₂ ∘ f ∘ g₁) (h₁ a) (h₂.symm b) := by
  let e₁ := (altLinearEquivOfMemAltAutGroup hT hh₁).toAffineEquiv
  let e₂ := (altLinearEquivOfMemAltAutGroup hT hh₂).toAffineEquiv
  have hcomp : ((h₂ * g₂) ∘ f ∘ (g₁ * h₁) : V → V) =
      altAffineMap e₂ ∘ (g₂ ∘ f ∘ g₁) ∘ altAffineMap e₁ := by ext x; rfl
  rw [hcomp, altDDTEntry_comp_altAffineEquiv]; rfl

/-- Coset invariance of `∘`-differential uniformity under `H_∘` (`sec3_sbox.tex` L68–78). -/
theorem altDifferentialUniformity_coset_altAutGroup (hT : IsRegularElemAbelianTwoSubgroup T)
    (g₁ g₂ h₁ h₂ : V ≃ₗ[ZMod 2] V) (hh₁ : h₁ ∈ altAutGroup hT) (hh₂ : h₂ ∈ altAutGroup hT)
    (f : V → V) :
    altDifferentialUniformity hT ((h₂ * g₂) ∘ f ∘ (g₁ * h₁)) =
      altDifferentialUniformity hT (g₂ ∘ f ∘ g₁) := by
  let e₁ := (altLinearEquivOfMemAltAutGroup hT hh₁).toAffineEquiv
  let e₂ := (altLinearEquivOfMemAltAutGroup hT hh₂).toAffineEquiv
  have hcomp : ((h₂ * g₂) ∘ f ∘ (g₁ * h₁) : V → V) =
      altAffineMap e₂ ∘ (g₂ ∘ f ∘ g₁) ∘ altAffineMap e₁ := by ext x; rfl
  rw [hcomp, altDifferentialUniformity_comp_altAffineEquiv]

end AltAutCoset

/-! ### Linear Isomorphism Remark and Absence of $\delta^\circ_f \in \{2, 14\}$ -/

section IsomorphismRemark

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
variable {T : Subgroup (V ≃ᵃ[ZMod 2] V)}

/-- Conjugate `f : V → V` by a linear isomorphism `φ : WithAltOp hT ≃ₗ[ZMod 2] V` between
`(V, ∘)` and `(V, +)`. -/
noncomputable def conjByAltLinearEquiv {hT : IsRegularElemAbelianTwoSubgroup T}
    (φ : WithAltOp hT ≃ₗ[ZMod 2] V) (f : V → V) (x : V) : V :=
  (φ.symm (f (φ (WithAltOp.ofVal x)))).val

theorem conjByAltLinearEquiv_def {hT : IsRegularElemAbelianTwoSubgroup T}
    (φ : WithAltOp hT ≃ₗ[ZMod 2] V) (f : V → V) :
    conjByAltLinearEquiv φ f = fun x ↦ (φ.symm (f (φ (WithAltOp.ofVal x)))).val := by
  ext x; rw [conjByAltLinearEquiv]

@[simp]
theorem conjByAltLinearEquiv_apply {hT : IsRegularElemAbelianTwoSubgroup T}
    (φ : WithAltOp hT ≃ₗ[ZMod 2] V) (f : V → V) (x : V) :
    conjByAltLinearEquiv φ f x = (φ.symm (f (φ (WithAltOp.ofVal x)))).val := by
  rw [conjByAltLinearEquiv_def]

/-- Isomorphism Remark (`sec3_sbox.tex` L115–119): for any linear isomorphism
`φ : (V, ∘) ≃ₗ[ZMod 2] (V, +)` and `f : V → V`, `δ^∘_{φ⁻¹ ∘ f ∘ φ} = δ_f`. -/
theorem altDifferentialUniformity_conjByAltLinearEquiv
    (hT : IsRegularElemAbelianTwoSubgroup T) (φ : WithAltOp hT ≃ₗ[ZMod 2] V) (f : V → V) :
    altDifferentialUniformity hT (conjByAltLinearEquiv φ f) =
      BooleanFunction.differentialUniformity f := by
  have hlift : liftAlt hT (conjByAltLinearEquiv φ f) = ⇑φ.toAddEquiv.symm ∘ f ∘ ⇑φ.toAddEquiv := by
    ext x; simp [liftAlt_apply, conjByAltLinearEquiv_apply]
  rw [altDifferentialUniformity_def, hlift,
    BooleanFunction.differentialUniformity_addEquiv_conj_self]

private def bv4Dot (u x : BitVec4) : ZMod 2 := ∑ i : Fin 4, u i * x i
private lemma bv4Dot_comm (u x : BitVec4) : bv4Dot u x = bv4Dot x u :=
  Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
private lemma bv4Dot_add_right (u x y : BitVec4) : bv4Dot u (x + y) = bv4Dot u x + bv4Dot u y := by
  simp only [bv4Dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]
private lemma bv4Dot_zero_right (u : BitVec4) : bv4Dot u 0 = 0 := by simp [bv4Dot]
private lemma bv4Dot_zero_left (x : BitVec4) : bv4Dot 0 x = 0 := by simp [bv4Dot]

private lemma card_bv4Dot_eq_zero {u : BitVec4} (hu : u ≠ 0) :
    (Finset.univ.filter fun x : BitVec4 ↦ bv4Dot u x = 0).card = 8 := by revert u hu; decide

private lemma sum_sgn_bv4Dot (v : BitVec4) :
    (∑ l : BitVec4, (if bv4Dot l v = 0 then (1 : ℤ) else -1)) = if v = 0 then 16 else 0 := by
  revert v; decide

private lemma exists_bv4Dot_eq_one_pair {a₁ a₂ : BitVec4} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) :
    ∃ u : BitVec4, u ≠ 0 ∧ bv4Dot u a₁ = 1 ∧ bv4Dot u a₂ = 1 := by revert a₁ a₂ ha₁ ha₂; decide

private lemma exists_bv4Dot_witness_four {a₁ a₂ a₃ a₄ : BitVec4}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0) (ha₄ : a₄ ≠ 0) :
    ∃ u : BitVec4, u ≠ 0 ∧
      (let s := (if bv4Dot u a₁ = 0 then (1 : ℤ) else -1) +
                (if bv4Dot u a₂ = 0 then (1 : ℤ) else -1) +
                (if bv4Dot u a₃ = 0 then (1 : ℤ) else -1) -
                (if bv4Dot u a₄ = 0 then (1 : ℤ) else -1)
       s = -2 ∨ s = -4) := by
  let S : BitVec4 → ℤ := fun u ↦
    (if bv4Dot u a₁ = 0 then (1 : ℤ) else -1) + (if bv4Dot u a₂ = 0 then (1 : ℤ) else -1) +
      (if bv4Dot u a₃ = 0 then (1 : ℤ) else -1) - (if bv4Dot u a₄ = 0 then (1 : ℤ) else -1)
  have hsum0 : ∑ u : BitVec4, S u = 0 := by
    simp only [S, Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_sgn_bv4Dot,
      ha₁, ha₂, ha₃, ha₄, ↓reduceIte]; norm_num
  have hS0 : S 0 = 2 := by simp [S, bv4Dot_zero_left]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : BitVec4)), hS0] at hsum0
  obtain ⟨u, hu_mem, hu_neg⟩ : ∃ u ∈ Finset.univ.erase 0, S u < 0 := by
    by_contra hall; push Not at hall
    have hnonneg : 0 ≤ ∑ u ∈ Finset.univ.erase 0, S u := Finset.sum_nonneg hall; omega
  refine ⟨u, (Finset.mem_erase.mp hu_mem).1, ?_⟩; dsimp only [S] at hu_neg ⊢
  rcases zmod2_eq_zero_or_one (bv4Dot u a₁) with h1 | h1 <;>
    rcases zmod2_eq_zero_or_one (bv4Dot u a₂) with h2 | h2 <;>
    rcases zmod2_eq_zero_or_one (bv4Dot u a₃) with h3 | h3 <;>
    rcases zmod2_eq_zero_or_one (bv4Dot u a₄) with h4 | h4 <;>
    simp only [h1, h2, h3, h4, ↓reduceIte, one_ne_zero] at hu_neg ⊢ <;> omega

private def bv4Sgn (c : ZMod 2) : ℤ := if c = 0 then 1 else -1

private lemma bv4Sgn_add (c₁ c₂ : ZMod 2) : bv4Sgn (c₁ + c₂) = bv4Sgn c₁ * bv4Sgn c₂ := by
  rcases zmod2_eq_zero_or_one c₁ with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one c₂ with rfl | rfl <;> decide

private lemma sum_bv4Sgn_mul (p q : BitVec4 → ZMod 2) :
    (∑ x : BitVec4, bv4Sgn (p x) * bv4Sgn (q x)) =
      16 - 2 * ((Finset.univ.filter fun x : BitVec4 ↦ p x = 1).card : ℤ) -
        2 * ((Finset.univ.filter fun x : BitVec4 ↦ q x = 1).card : ℤ) +
        4 * (((Finset.univ.filter fun x : BitVec4 ↦ p x = 1) ∩
          (Finset.univ.filter fun x : BitVec4 ↦ q x = 1)).card : ℤ) := by
  let A := Finset.univ.filter fun x : BitVec4 ↦ p x = 1
  let B := Finset.univ.filter fun x : BitVec4 ↦ q x = 1
  have ht : ∀ x : BitVec4, bv4Sgn (p x) * bv4Sgn (q x) =
      1 - 2 * (if x ∈ A then (1 : ℤ) else 0) - 2 * (if x ∈ B then (1 : ℤ) else 0) +
        4 * (if x ∈ A ∩ B then (1 : ℤ) else 0) := fun x ↦ by
    simp only [A, B, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases zmod2_eq_zero_or_one (p x) with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one (q x) with h2 | h2 <;>
      simp only [bv4Sgn, h1, h2, ↓reduceIte, one_ne_zero] <;> norm_num
  simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hU : ((Finset.univ : Finset BitVec4).card : ℤ) = 16 := by decide
  dsimp only [A, B]; omega

private lemma card_bv4_apply_eq_one {g : BitVec4 → BitVec4} (hg : Function.Bijective g)
    {l : BitVec4} (hl : l ≠ 0) :
    (Finset.univ.filter fun x : BitVec4 ↦ bv4Dot l (g x) = 1).card = 8 := by
  let eG : BitVec4 ≃ BitVec4 := Equiv.ofBijective g hg
  have hcard1 : (Finset.univ.filter fun y : BitVec4 ↦ bv4Dot l y = 1).card = 8 := by
    have hunion01 : (Finset.univ : Finset BitVec4) =
        (Finset.univ.filter fun y : BitVec4 ↦ bv4Dot l y = 0) ∪
        (Finset.univ.filter fun y : BitVec4 ↦ bv4Dot l y = 1) := by
      ext y; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      exact zmod2_eq_zero_or_one (bv4Dot l y)
    have hdisj01 : Disjoint (Finset.univ.filter fun y : BitVec4 ↦ bv4Dot l y = 0)
        (Finset.univ.filter fun y : BitVec4 ↦ bv4Dot l y = 1) :=
      Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ by rw [h0] at h1; revert h1; decide
    have hsum01 := congrArg Finset.card hunion01
    rw [Finset.card_union_of_disjoint hdisj01, card_bv4Dot_eq_zero hl] at hsum01
    have hU16 : (Finset.univ : Finset BitVec4).card = 16 := by decide
    omega
  have hbij : (Finset.univ.filter fun x : BitVec4 ↦ bv4Dot l (g x) = 1) ≃
      { y : BitVec4 // bv4Dot l y = 1 } :=
    { toFun := fun x ↦ ⟨eG x.1, (Finset.mem_filter.mp x.2).2⟩
      invFun := fun y ↦ ⟨eG.symm y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        change bv4Dot l (eG (eG.symm y.1)) = 1; rw [eG.apply_symm_apply]; exact y.2⟩⟩
      left_inv := fun x ↦ Subtype.ext (eG.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (eG.apply_symm_apply y.1) }
  rw [← Fintype.card_coe, Fintype.card_congr hbij, Fintype.card_subtype]; exact hcard1

private def bv4WalshDiff (f : BitVec4 → BitVec4) (l a : BitVec4) : ℤ :=
  ∑ x : BitVec4, bv4Sgn (bv4Dot l (f x)) * bv4Sgn (bv4Dot l (f (x + a)))

private lemma bv4WalshDiff_zero_right (f : BitVec4 → BitVec4) (l : BitVec4) :
    bv4WalshDiff f l 0 = 16 := by
  have hsq : ∀ x : BitVec4, bv4Sgn (bv4Dot l (f x)) * bv4Sgn (bv4Dot l (f x)) = 1 := fun x ↦ by
    rcases zmod2_eq_zero_or_one (bv4Dot l (f x)) with h | h <;> simp [bv4Sgn, h]
  simp only [bv4WalshDiff, add_zero, hsq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  decide

private lemma bv4WalshDiff_zero_left (f : BitVec4 → BitVec4) (a : BitVec4) :
    bv4WalshDiff f 0 a = 16 := by
  simp only [bv4WalshDiff, bv4Dot_zero_left, bv4Sgn, ↓reduceIte, mul_one, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]; decide

private lemma bv4WalshDiff_div_eight {f : BitVec4 → BitVec4} (hf : Function.Bijective f)
    {l a : BitVec4} (hl : l ≠ 0) (ha : a ≠ 0) :
    ∃ k : ℤ, bv4WalshDiff f l a = 8 * k := by
  let S11 := (Finset.univ.filter fun x : BitVec4 ↦ bv4Dot l (f x) = 1) ∩
    (Finset.univ.filter fun x : BitVec4 ↦ bv4Dot l (f (x + a)) = 1)
  have hinv : ∀ x, (x + a) + a = x := fun x ↦ by rw [add_assoc, zmod2_add_self, add_zero]
  have hmemS11 : ∀ {x}, x ∈ S11 → x + a ∈ S11 := fun hx ↦ by
    simp only [S11, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    refine ⟨hx.2, ?_⟩; rw [hinv]; exact hx.1
  let P := S11.filter fun x ↦ (bitVec4EquivFin16 x).val < (bitVec4EquivFin16 (x + a)).val
  have hunion : S11 = P ∪ P.image (fun x ↦ x + a) := by
    ext x; simp only [P, Finset.mem_union, Finset.mem_filter, Finset.mem_image]
    refine ⟨fun hx ↦ ?_, ?_⟩
    · have hne : x + a ≠ x := fun hxa ↦ ha (by simpa using hxa)
      rcases lt_or_gt_of_ne (fun hv ↦ hne (bitVec4EquivFin16.injective (Fin.ext hv)).symm)
        with hlt | hgt
      · exact Or.inl ⟨hx, hlt⟩
      · exact Or.inr ⟨x + a, ⟨hmemS11 hx, by rwa [hinv]⟩, hinv x⟩
    · rintro (⟨hx, _⟩ | ⟨y, ⟨hy, _⟩, rfl⟩)
      · exact hx
      · exact hmemS11 hy
  have hdisj : Disjoint P (P.image (fun x ↦ x + a)) := by
    rw [Finset.disjoint_left]; rintro x hx1 hx2; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx2
    have h1 := (Finset.mem_filter.mp hx1).2; have h2 := (Finset.mem_filter.mp hy).2
    rw [hinv] at h1; omega
  have hS11_even : S11.card = 2 * P.card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injOn (fun _ _ _ _ h ↦ add_right_cancel h), two_mul]
  have hA_card := card_bv4_apply_eq_one hf hl
  have hB_card := card_bv4_apply_eq_one (hf.comp (Equiv.addRight a).bijective) hl
  refine ⟨(P.card : ℤ) - 2, ?_⟩
  rw [bv4WalshDiff, sum_bv4Sgn_mul]
  have hA' : ((Finset.univ.filter fun x : BitVec4 ↦ bv4Dot l (f x) = 1).card : ℤ) = 8 := by
    exact_mod_cast hA_card
  have hB' : ((Finset.univ.filter fun x : BitVec4 ↦ bv4Dot l (f (x + a)) = 1).card : ℤ) = 8 := by
    exact_mod_cast hB_card
  have hS11' : (S11.card : ℤ) = 2 * (P.card : ℤ) := by exact_mod_cast hS11_even
  dsimp only [S11] at hS11'; omega

private lemma sum_bv4WalshDiff_sq_of_isAPN {f : BitVec4 → BitVec4}
    (hapn : BooleanFunction.IsAPN f) {a : BitVec4} (ha : a ≠ 0) :
    ∑ l ∈ Finset.univ.erase 0, bv4WalshDiff f l a ^ 2 = 256 := by
  have hddt_cases : ∀ b : BitVec4,
      BooleanFunction.ddtEntry f a b = 0 ∨ BooleanFunction.ddtEntry f a b = 2 := fun b ↦ by
    have hle := BooleanFunction.isAPN_iff_forall_ddtEntry_le_two.mp hapn a ha b
    obtain ⟨m, hm⟩ := BooleanFunction.even_ddtEntry_zmod2 f ha b; omega
  have htot : ∑ l : BitVec4, bv4WalshDiff f l a ^ 2 =
      16 * ∑ b : BitVec4, (BooleanFunction.ddtEntry f a b : ℤ) ^ 2 := by
    dsimp [bv4WalshDiff]; simp_rw [sq, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    have hxy_sum : ∀ x : BitVec4,
        (∑ l : BitVec4, ∑ y : BitVec4,
          (bv4Sgn (bv4Dot l (f x)) * bv4Sgn (bv4Dot l (f (x + a)))) *
            (bv4Sgn (bv4Dot l (f y)) * bv4Sgn (bv4Dot l (f (y + a))))) =
        16 * (BooleanFunction.ddtEntry f a (f x + f (x + a)) : ℤ) := by
      intro x; rw [Finset.sum_comm]
      have hterm : ∀ y : BitVec4,
          (∑ l : BitVec4,
            (bv4Sgn (bv4Dot l (f x)) * bv4Sgn (bv4Dot l (f (x + a)))) *
              (bv4Sgn (bv4Dot l (f y)) * bv4Sgn (bv4Dot l (f (y + a))))) =
          if f y + f (y + a) = f x + f (x + a) then (16 : ℤ) else 0 := by
        intro y
        have hprod : ∀ l : BitVec4,
            (bv4Sgn (bv4Dot l (f x)) * bv4Sgn (bv4Dot l (f (x + a)))) *
              (bv4Sgn (bv4Dot l (f y)) * bv4Sgn (bv4Dot l (f (y + a)))) =
            bv4Sgn (bv4Dot l ((f y + f (y + a)) + (f x + f (x + a)))) := fun l ↦ by
          simp only [bv4Dot_add_right, bv4Sgn_add]; ring
        simp_rw [hprod]
        have hiff : (f y + f (y + a)) + (f x + f (x + a)) = 0 ↔
            f y + f (y + a) = f x + f (x + a) := by
          refine ⟨fun h0 ↦ ?_, fun heq ↦ by rw [heq]; exact zmod2_add_self _⟩
          calc f y + f (y + a) = ((f y + f (y + a)) + (f x + f (x + a))) +
                (f x + f (x + a)) := by rw [add_assoc, zmod2_add_self, add_zero]
            _ = f x + f (x + a) := by rw [h0, zero_add]
        simp only [bv4Sgn]; rw [sum_sgn_bv4Dot]
        by_cases heq : f y + f (y + a) = f x + f (x + a)
        · rw [hiff.mpr heq, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
            ite_eq_left_iff.mpr (fun h ↦ absurd heq h)]
        · have hne0 : (f y + f (y + a)) + (f x + f (x + a)) ≠ 0 := fun h0 ↦ heq (hiff.mp h0)
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne0),
            ite_eq_right_iff.mpr (fun h ↦ absurd h heq)]
      simp only [hterm, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_zero, add_zero,
        mul_comm _ (16 : ℤ)]
      rw [← BooleanFunction.ddtEntry_eq_card_filter_add_zmod2]
    simp_rw [hxy_sum, ← Finset.mul_sum]; congr 1
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun x : BitVec4 ↦ f x + f (x + a)) (fun _ _ ↦ Finset.mem_univ _)
      (fun x ↦ (BooleanFunction.ddtEntry f a (f x + f (x + a)) : ℤ))]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hconst :
        (∑ x ∈ Finset.univ.filter (fun x : BitVec4 ↦ f x + f (x + a) = b),
          (BooleanFunction.ddtEntry f a (f x + f (x + a)) : ℤ)) =
        ∑ _ ∈ Finset.univ.filter (fun x : BitVec4 ↦ f x + f (x + a) = b),
          (BooleanFunction.ddtEntry f a b : ℤ) :=
      Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, ← BooleanFunction.ddtEntry_eq_card_filter_add_zmod2]
  have hddt_sq_sum : ∑ b : BitVec4, (BooleanFunction.ddtEntry f a b : ℤ) ^ 2 = 32 := by
    have h1 : ∀ b : BitVec4,
        (BooleanFunction.ddtEntry f a b : ℤ) ^ 2 = 2 * (BooleanFunction.ddtEntry f a b : ℤ) :=
      fun b ↦ by rcases hddt_cases b with h | h <;> simp [h]
    simp_rw [h1, ← Finset.mul_sum, ← Nat.cast_sum, BooleanFunction.sum_ddtEntry]
    have hcard16 : ((Fintype.card BitVec4 : ℕ) : ℤ) = 16 := by decide
    rw [hcard16]; norm_num
  rw [hddt_sq_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : BitVec4)),
    bv4WalshDiff_zero_left] at htot; omega

private lemma sq_ge_one_of_ne_zero {z : ℤ} (hz : z ≠ 0) : 1 ≤ z ^ 2 := by
  rcases (by omega : z ≤ -1 ∨ 1 ≤ z) with h | h <;> nlinarith

private lemma abs_le_one_of_sq_le_three (z : ℤ) (hz : z ^ 2 ≤ 3) : -1 ≤ z ∧ z ≤ 1 :=
  ⟨by nlinarith [sq_nonneg (z + 2)], by nlinarith [sq_nonneg (z - 2)]⟩

private lemma eq_one_or_neg_one_of_sq_eq_one (z : ℤ) (hz : z ^ 2 = 1) : z = 1 ∨ z = -1 := by
  obtain ⟨_, _⟩ := abs_le_one_of_sq_le_three z (by omega); interval_cases z <;> simp_all

private lemma two_mul_sq_ne_four_and_six (z : ℤ) : 2 * z ^ 2 ≠ 4 ∧ 2 * z ^ 2 ≠ 6 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    · obtain ⟨_, _⟩ := abs_le_one_of_sq_le_three z (by omega); interval_cases z <;> omega

private lemma four_nonzero_sum_neg_two_sq_le_four {k₁ k₂ k₃ k₄ : ℤ}
    (h1 : k₁ ≠ 0) (h2 : k₂ ≠ 0) (h3 : k₃ ≠ 0) (h4 : k₄ ≠ 0)
    (hsum : k₁ + k₂ + k₃ + k₄ = -2) (hsq : k₁ ^ 2 + k₂ ^ 2 + k₃ ^ 2 + k₄ ^ 2 ≤ 4) :
    (k₁ = -1 ∧ k₂ = -1 ∧ k₃ = -1 ∧ k₄ = 1) ∨ (k₁ = -1 ∧ k₂ = -1 ∧ k₃ = 1 ∧ k₄ = -1) ∨
    (k₁ = -1 ∧ k₂ = 1 ∧ k₃ = -1 ∧ k₄ = -1) ∨ (k₁ = 1 ∧ k₂ = -1 ∧ k₃ = -1 ∧ k₄ = -1) := by
  have p1 := sq_ge_one_of_ne_zero h1; have p2 := sq_ge_one_of_ne_zero h2
  have p3 := sq_ge_one_of_ne_zero h3; have p4 := sq_ge_one_of_ne_zero h4
  rcases eq_one_or_neg_one_of_sq_eq_one k₁ (by omega) with rfl | rfl <;>
    rcases eq_one_or_neg_one_of_sq_eq_one k₂ (by omega) with rfl | rfl <;>
    rcases eq_one_or_neg_one_of_sq_eq_one k₃ (by omega) with rfl | rfl <;>
    rcases eq_one_or_neg_one_of_sq_eq_one k₄ (by omega) with rfl | rfl <;> omega

/-- Nyberg's theorem on $\mathbb{F}_2^4$: no bijection `f : BitVec4 → BitVec4` is APN
(`BooleanFunction.differentialUniformity f ≠ 2`). -/
theorem not_isAPN_of_bijective_bitVec4 {f : BitVec4 → BitVec4}
    (hf : Function.Bijective f) : ¬ BooleanFunction.IsAPN f := by
  intro hapn
  let eF : BitVec4 ≃ BitVec4 := Equiv.ofBijective f hf
  let k : BitVec4 → BitVec4 → ℤ := fun l a ↦ bv4WalshDiff f l a / 8
  have hc_eq_k : ∀ l a : BitVec4, l ≠ 0 → a ≠ 0 → bv4WalshDiff f l a = 8 * k l a :=
    fun l a hl ha ↦ by
      obtain ⟨m, hm⟩ := bv4WalshDiff_div_eight hf hl ha; dsimp [k]; rw [hm]; omega
  have herase : ((Finset.univ.erase (0 : BitVec4)).card : ℤ) = 15 := by decide
  have h16 : ((Fintype.card BitVec4 : ℕ) : ℤ) = 16 := by decide
  have hsum_k_sq : ∑ l ∈ Finset.univ.erase 0, ∑ a ∈ Finset.univ.erase 0, k l a ^ 2 = 60 := by
    rw [Finset.sum_comm]
    have h64 : 64 * ∑ a ∈ Finset.univ.erase 0, ∑ l ∈ Finset.univ.erase 0, k l a ^ 2 = 64 * 60 := by
      rw [Finset.mul_sum]
      have ha_term : ∀ a ∈ Finset.univ.erase 0,
          64 * ∑ l ∈ Finset.univ.erase 0, k l a ^ 2 = 256 := fun a ha ↦ by
        have ha0 := (Finset.mem_erase.mp ha).1; rw [Finset.mul_sum]
        rw [Finset.sum_congr rfl fun l hl ↦ show 64 * k l a ^ 2 = bv4WalshDiff f l a ^ 2 by
          rw [hc_eq_k l a (Finset.mem_erase.mp hl).1 ha0]; ring,
          sum_bv4WalshDiff_sq_of_isAPN hapn ha0]
      rw [Finset.sum_congr rfl ha_term, Finset.sum_const, nsmul_eq_mul, herase]; norm_num
    omega
  obtain ⟨l₀, hl₀_mem, hl₀_le⟩ :
      ∃ l₀ ∈ Finset.univ.erase 0, (∑ a ∈ Finset.univ.erase 0, k l₀ a ^ 2) ≤ 4 := by
    by_contra hall; push Not at hall
    have hgt : 60 < ∑ l ∈ Finset.univ.erase 0, ∑ a ∈ Finset.univ.erase 0, k l a ^ 2 := by
      calc 60 = ∑ _ ∈ Finset.univ.erase (0 : BitVec4), (4 : ℤ) := by
            rw [Finset.sum_const, nsmul_eq_mul, herase]; norm_num
        _ < ∑ l ∈ Finset.univ.erase 0, ∑ a ∈ Finset.univ.erase 0, k l a ^ 2 :=
          Finset.sum_lt_sum_of_nonempty ⟨fun _ ↦ 1, by decide⟩ hall
    omega
  have hl₀ : l₀ ≠ 0 := (Finset.mem_erase.mp hl₀_mem).1
  have hsum_k0 : ∑ a ∈ Finset.univ.erase 0, k l₀ a = -2 := by
    have hsum_c : ∑ a ∈ Finset.univ.erase 0, bv4WalshDiff f l₀ a = -16 := by
      dsimp [bv4WalshDiff]; rw [Finset.sum_comm]
      have hx_term : ∀ x : BitVec4,
          (∑ a ∈ Finset.univ.erase 0,
            bv4Sgn (bv4Dot l₀ (f x)) * bv4Sgn (bv4Dot l₀ (f (x + a)))) = -1 := fun x ↦ by
        have htot : (∑ a : BitVec4,
            bv4Sgn (bv4Dot l₀ (f x)) * bv4Sgn (bv4Dot l₀ (f (x + a)))) = 0 := by
          rw [← Finset.mul_sum]
          have hbij : (∑ a : BitVec4, bv4Sgn (bv4Dot l₀ (f (x + a)))) =
              ∑ y : BitVec4, bv4Sgn (bv4Dot l₀ y) :=
            Finset.sum_bij (fun a _ ↦ f (x + a)) (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ h ↦ by simpa using hf.1 h)
              (fun y _ ↦ ⟨x + eF.symm y, Finset.mem_univ _, by
                rw [← add_assoc, zmod2_add_self, zero_add]; exact eF.apply_symm_apply y⟩)
              (fun _ _ ↦ rfl)
          rw [hbij]; simp only [bv4Sgn]; simp_rw [bv4Dot_comm l₀]
          rw [sum_sgn_bv4Dot, ite_eq_right_iff.mpr (fun h ↦ absurd h hl₀), mul_zero]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : BitVec4))] at htot
        have h0 : bv4Sgn (bv4Dot l₀ (f x)) * bv4Sgn (bv4Dot l₀ (f (x + 0))) = 1 := by
          rcases zmod2_eq_zero_or_one (bv4Dot l₀ (f x)) with h | h <;> simp [bv4Sgn, h]
        omega
      simp_rw [hx_term, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h16]; norm_num
    have h8 : ∑ a ∈ Finset.univ.erase 0, bv4WalshDiff f l₀ a =
        8 * ∑ a ∈ Finset.univ.erase 0, k l₀ a := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a ha ↦ hc_eq_k l₀ a hl₀ (Finset.mem_erase.mp ha).1
    omega
  let W : BitVec4 → ℤ := fun u ↦ ∑ x : BitVec4, bv4Sgn (bv4Dot l₀ (f x)) * bv4Sgn (bv4Dot u x)
  have hW_div4 : ∀ u : BitVec4, u ≠ 0 → ∃ z : ℤ, W u = 4 * z := fun u hu ↦ by
    have hflip : ∀ c₁ c₂ : ZMod 2, bv4Sgn c₁ * bv4Sgn c₂ = bv4Sgn (c₁ + 1) * bv4Sgn (c₂ + 1) := by
      intro c₁ c₂; rcases zmod2_eq_zero_or_one c₁ with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one c₂ with rfl | rfl <;> decide
    have hA_card : (Finset.univ.filter fun x : BitVec4 ↦ bv4Dot l₀ (f x) + 1 = 1).card = 8 := by
      have heq : (Finset.univ.filter fun x : BitVec4 ↦ bv4Dot l₀ (f x) + 1 = 1) =
          Finset.univ.filter fun x : BitVec4 ↦ bv4Dot l₀ (f x) = 0 := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases zmod2_eq_zero_or_one (bv4Dot l₀ (f x)) with h | h <;> simp [h]
      have hbij : (Finset.univ.filter fun x : BitVec4 ↦ bv4Dot l₀ (f x) = 0) ≃
          { y : BitVec4 // bv4Dot l₀ y = 0 } :=
        { toFun := fun x ↦ ⟨eF x.1, (Finset.mem_filter.mp x.2).2⟩
          invFun := fun y ↦ ⟨eF.symm y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            change bv4Dot l₀ (eF (eF.symm y.1)) = 0; rw [eF.apply_symm_apply]; exact y.2⟩⟩
          left_inv := fun x ↦ Subtype.ext (eF.symm_apply_apply x.1)
          right_inv := fun y ↦ Subtype.ext (eF.apply_symm_apply y.1) }
      rw [heq, ← Fintype.card_coe, Fintype.card_congr hbij, Fintype.card_subtype]
      exact card_bv4Dot_eq_zero hl₀
    have hB_card : (Finset.univ.filter fun x : BitVec4 ↦ bv4Dot u x + 1 = 1).card = 8 := by
      have heq : (Finset.univ.filter fun x : BitVec4 ↦ bv4Dot u x + 1 = 1) =
          Finset.univ.filter fun x : BitVec4 ↦ bv4Dot u x = 0 := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases zmod2_eq_zero_or_one (bv4Dot u x) with h | h <;> simp [h]
      rw [heq]; exact card_bv4Dot_eq_zero hu
    refine ⟨(((Finset.univ.filter fun x : BitVec4 ↦ bv4Dot l₀ (f x) + 1 = 1) ∩
      (Finset.univ.filter fun x : BitVec4 ↦ bv4Dot u x + 1 = 1)).card : ℤ) - 4, ?_⟩
    dsimp [W]; rw [Finset.sum_congr rfl fun x _ ↦ hflip _ _, sum_bv4Sgn_mul]
    have hA' : ((Finset.univ.filter fun x : BitVec4 ↦ bv4Dot l₀ (f x) + 1 = 1).card : ℤ) = 8 := by
      exact_mod_cast hA_card
    have hB' : ((Finset.univ.filter fun x : BitVec4 ↦ bv4Dot u x + 1 = 1).card : ℤ) = 8 := by
      exact_mod_cast hB_card
    omega
  have hsq_eq_u : ∀ u : BitVec4, u ≠ 0 →
      ∃ z : ℤ, 2 * z ^ 2 = 2 + ∑ a ∈ Finset.univ.erase 0, bv4Sgn (bv4Dot u a) * k l₀ a := by
    intro u hu; obtain ⟨z, hz⟩ := hW_div4 u hu; refine ⟨z, ?_⟩
    have hsq : W u ^ 2 = ∑ a : BitVec4, bv4Sgn (bv4Dot u a) * bv4WalshDiff f l₀ a := by
      dsimp [W, bv4WalshDiff]; rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
      have hreindex : ∀ x : BitVec4,
          (∑ y : BitVec4, (bv4Sgn (bv4Dot l₀ (f x)) * bv4Sgn (bv4Dot u x)) *
            (bv4Sgn (bv4Dot l₀ (f y)) * bv4Sgn (bv4Dot u y))) =
          ∑ a : BitVec4, bv4Sgn (bv4Dot u a) *
            (bv4Sgn (bv4Dot l₀ (f x)) * bv4Sgn (bv4Dot l₀ (f (x + a)))) := fun x ↦ by
        refine Finset.sum_bij (fun y _ ↦ x + y) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ add_left_cancel h)
          (fun a _ ↦ ⟨x + a, Finset.mem_univ _, by rw [← add_assoc, zmod2_add_self, zero_add]⟩)
          (fun y _ ↦ ?_)
        have hxy : x + (x + y) = y := by rw [← add_assoc, zmod2_add_self, zero_add]
        rw [hxy, bv4Dot_add_right, bv4Sgn_add]; ring
      rw [Finset.sum_congr rfl fun x _ ↦ hreindex x, Finset.sum_comm]
    have h0 : bv4Sgn (bv4Dot u 0) = 1 := by simp [bv4Sgn, bv4Dot_zero_right]
    rw [hz, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : BitVec4)),
      h0, one_mul, bv4WalshDiff_zero_right] at hsq
    have hsum_rewrite :
        (∑ a ∈ Finset.univ.erase 0, bv4Sgn (bv4Dot u a) * bv4WalshDiff f l₀ a) =
          8 * ∑ a ∈ Finset.univ.erase 0, bv4Sgn (bv4Dot u a) * k l₀ a := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [hc_eq_k l₀ a hl₀ (Finset.mem_erase.mp ha).1]; ring
    rw [hsum_rewrite] at hsq
    have h4z : (4 * z) ^ 2 = 16 * z ^ 2 := by ring
    rw [h4z] at hsq; omega
  let S := (Finset.univ.erase (0 : BitVec4)).filter fun a ↦ k l₀ a ≠ 0
  have hS_sum : ∑ a ∈ S, k l₀ a = -2 := by
    rw [← hsum_k0,
      ← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase 0) (fun a ↦ k l₀ a ≠ 0)]
    have h0 : ∑ a ∈ (Finset.univ.erase 0).filter (fun a ↦ ¬ k l₀ a ≠ 0), k l₀ a = 0 :=
      Finset.sum_eq_zero fun a ha ↦ by simpa using (Finset.mem_filter.mp ha).2
    rw [h0, add_zero]
  have hS_sq : ∑ a ∈ S, k l₀ a ^ 2 ≤ 4 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ ↦ sq_nonneg _)).trans hl₀_le
  have hS_card_le : S.card ≤ 4 := by
    have h1 : (S.card : ℤ) ≤ ∑ a ∈ S, k l₀ a ^ 2 := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      exact Finset.sum_le_sum fun a ha ↦ by
        simpa using sq_ge_one_of_ne_zero (Finset.mem_filter.mp ha).2
    omega
  have hS_restrict : ∀ u : BitVec4,
      ∑ a ∈ Finset.univ.erase 0, bv4Sgn (bv4Dot u a) * k l₀ a =
        ∑ a ∈ S, bv4Sgn (bv4Dot u a) * k l₀ a := fun u ↦ by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase 0) (fun a ↦ k l₀ a ≠ 0)]
    have h0 : ∑ a ∈ (Finset.univ.erase 0).filter (fun a ↦ ¬ k l₀ a ≠ 0),
        bv4Sgn (bv4Dot u a) * k l₀ a = 0 :=
      Finset.sum_eq_zero fun a ha ↦ by
        have hk0 : k l₀ a = 0 := by simpa using (Finset.mem_filter.mp ha).2
        simp [hk0]
    rw [h0, add_zero]
  have hS_ne : S.card ≠ 0 := fun h0 ↦ by
    rw [Finset.card_eq_zero.mp h0, Finset.sum_empty] at hS_sum; omega
  by_cases hcard1 : S.card = 1
  · obtain ⟨a₁, ha₁⟩ := Finset.card_eq_one.mp hcard1
    have ha₁0 : a₁ ≠ 0 :=
      (Finset.mem_erase.mp (Finset.mem_filter.mp (by rw [ha₁]; simp : a₁ ∈ S)).1).1
    rw [ha₁, Finset.sum_singleton] at hS_sum
    obtain ⟨u, hu, hua₁, _⟩ := exists_bv4Dot_eq_one_pair ha₁0 ha₁0
    obtain ⟨z, hz⟩ := hsq_eq_u u hu
    rw [hS_restrict, ha₁, Finset.sum_singleton, hS_sum, hua₁] at hz
    simp only [bv4Sgn, one_ne_zero, ↓reduceIte] at hz
    exact (two_mul_sq_ne_four_and_six z).1 (by omega)
  · have hkl_unit : ∀ a ∈ S, k l₀ a = 1 ∨ k l₀ a = -1 := by
      intro a ha
      obtain ⟨b, hb, hba⟩ := Finset.exists_mem_ne (show 1 < S.card by omega) a
      have hsub : ({a, b} : Finset BitVec4) ⊆ S := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hle : ∑ x ∈ ({a, b} : Finset BitVec4), k l₀ x ^ 2 ≤ ∑ x ∈ S, k l₀ x ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ sq_nonneg _)
      rw [Finset.sum_pair hba.symm] at hle
      have pb := sq_ge_one_of_ne_zero (Finset.mem_filter.mp hb).2
      have hsq_le : k l₀ a ^ 2 + k l₀ b ^ 2 ≤ 4 := hle.trans hS_sq
      obtain ⟨_, _⟩ := abs_le_one_of_sq_le_three (k l₀ a) (by omega)
      have ha_ne0 : k l₀ a ≠ 0 := (Finset.mem_filter.mp ha).2
      omega
    have hS_even : Even S.card := by
      have h2 : ∀ a ∈ S, Even (k l₀ a + 1) := fun a ha ↦ by
        rcases hkl_unit a ha with h | h <;> rw [h]
        · exact ⟨1, rfl⟩
        · exact ⟨0, rfl⟩
      obtain ⟨m, hm⟩ := Finset.even_sum (s := S) (f := fun a ↦ k l₀ a + 1) h2
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hS_sum] at hm
      exact ⟨(m + 1).toNat, by omega⟩
    rcases (by rcases hS_even with ⟨r, hr⟩; omega : S.card = 2 ∨ S.card = 4) with heq2 | heq4
    · obtain ⟨a₁, a₂, hne12, ha12⟩ := Finset.card_eq_two.mp heq2
      have ha₁S : a₁ ∈ S := by rw [ha12]; simp
      have ha₂S : a₂ ∈ S := by rw [ha12]; simp
      have ha₁0 : a₁ ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp ha₁S).1).1
      have ha₂0 : a₂ ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp ha₂S).1).1
      rw [ha12, Finset.sum_pair hne12] at hS_sum
      have hk12 : k l₀ a₁ = -1 ∧ k l₀ a₂ = -1 := by
        rcases hkl_unit a₁ ha₁S with h1 | h1 <;>
          rcases hkl_unit a₂ ha₂S with h2 | h2 <;> omega
      obtain ⟨u, hu, hua₁, hua₂⟩ := exists_bv4Dot_eq_one_pair ha₁0 ha₂0
      obtain ⟨z, hz⟩ := hsq_eq_u u hu
      rw [hS_restrict, ha12, Finset.sum_pair hne12, hk12.1, hk12.2, hua₁, hua₂] at hz
      simp only [bv4Sgn, one_ne_zero, ↓reduceIte] at hz
      exact (two_mul_sq_ne_four_and_six z).1 (by omega)
    · obtain ⟨a₁, s₃, ha₁_not, hs₃_ins, hs₃_card⟩ := Finset.card_eq_succ.mp heq4
      obtain ⟨a₂, a₃, a₄, h23, h24, h34, hs₃_eq⟩ := Finset.card_eq_three.mp hs₃_card
      have hS_ins : S = insert a₁ {a₂, a₃, a₄} := by rw [← hs₃_ins, hs₃_eq]
      rw [hs₃_eq] at ha₁_not
      rw [hS_ins, Finset.sum_insert ha₁_not, Finset.sum_insert (by simp [h23, h24]),
        Finset.sum_pair h34] at hS_sum hS_sq
      have hmemS : ∀ x ∈ ({a₁, a₂, a₃, a₄} : Finset BitVec4), x ≠ 0 ∧ k l₀ x ≠ 0 := by
        intro x hx; have hxS : x ∈ S := by rw [hS_ins]; simpa using hx
        exact ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp hxS).1).1, (Finset.mem_filter.mp hxS).2⟩
      obtain ⟨ha10, hne1⟩ := hmemS a₁ (by simp)
      obtain ⟨ha20, hne2⟩ := hmemS a₂ (by simp)
      obtain ⟨ha30, hne3⟩ := hmemS a₃ (by simp)
      obtain ⟨ha40, hne4⟩ := hmemS a₄ (by simp)
      have hex_pos : ∃ b₁ b₂ b₃ b₄ : BitVec4,
          b₁ ≠ 0 ∧ b₂ ≠ 0 ∧ b₃ ≠ 0 ∧ b₄ ≠ 0 ∧
          k l₀ b₁ = -1 ∧ k l₀ b₂ = -1 ∧ k l₀ b₃ = -1 ∧ k l₀ b₄ = 1 ∧
          (insert a₁ {a₂, a₃, a₄} : Finset BitVec4) = insert b₁ {b₂, b₃, b₄} := by
        rcases four_nonzero_sum_neg_two_sq_le_four hne1 hne2 hne3 hne4 (by linarith) (by linarith)
          with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
        · exact ⟨a₁, a₂, a₃, a₄, ha10, ha20, ha30, ha40, h1, h2, h3, h4, rfl⟩
        · exact ⟨a₁, a₂, a₄, a₃, ha10, ha20, ha40, ha30, h1, h2, h4, h3,
            by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; grind⟩
        · exact ⟨a₁, a₃, a₄, a₂, ha10, ha30, ha40, ha20, h1, h3, h4, h2,
            by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; grind⟩
        · exact ⟨a₂, a₃, a₄, a₁, ha20, ha30, ha40, ha10, h2, h3, h4, h1,
            by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; grind⟩
      obtain ⟨b₁, b₂, b₃, b₄, hb10, hb20, hb30, hb40, hk1, hk2, hk3, hk4, hset_eq⟩ := hex_pos
      have hcard_b : (insert b₁ {b₂, b₃, b₄} : Finset BitVec4).card = 4 := by
        rw [← hset_eq, ← hS_ins, heq4]
      have hb1_not : b₁ ∉ ({b₂, b₃, b₄} : Finset BitVec4) := by
        intro hmem; have := Finset.card_insert_of_mem hmem; rw [hcard_b] at this
        have hle : ({b₂, b₃, b₄} : Finset BitVec4).card ≤ 3 :=
          (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_insert_le _ _))
        omega
      have hb2_not : b₂ ∉ ({b₃, b₄} : Finset BitVec4) := by
        intro hmem
        rw [Finset.card_insert_of_notMem hb1_not, Finset.card_insert_of_mem hmem] at hcard_b
        have hle : ({b₃, b₄} : Finset BitVec4).card ≤ 2 := Finset.card_insert_le _ _
        omega
      have hb34 : b₃ ≠ b₄ := by
        intro h34'; rw [Finset.card_insert_of_notMem hb1_not, Finset.card_insert_of_notMem hb2_not,
          h34', Finset.pair_eq_singleton, Finset.card_singleton] at hcard_b; omega
      obtain ⟨u, hu, hsw⟩ := exists_bv4Dot_witness_four hb10 hb20 hb30 hb40
      obtain ⟨z, hz⟩ := hsq_eq_u u hu
      rw [hS_restrict, hS_ins, hset_eq, Finset.sum_insert hb1_not, Finset.sum_insert hb2_not,
        Finset.sum_pair hb34, hk1, hk2, hk3, hk4] at hz
      simp only [bv4Sgn] at hz; dsimp only at hsw
      rcases hsw with hm2 | hm4
      · exact (two_mul_sq_ne_four_and_six z).1 (by omega)
      · exact (two_mul_sq_ne_four_and_six z).2 (by omega)

/-- Absence of $\delta^\circ_f \in \{2, 14\}$ on $\mathbb{F}_2^4$ (`sec3_sbox.tex` Remark L115–119):
for every regular elementary abelian $2$-subgroup `T ≤ AGL(BitVec4, +)` and every bijection
`f : BitVec4 → BitVec4`, `δ^∘_f ≠ 2` and `δ^∘_f ≠ 14`. -/
theorem altDifferentialUniformity_ne_two_and_ne_fourteen_bitVec4
    {T : Subgroup (BitVec4 ≃ᵃ[ZMod 2] BitVec4)} (hT : IsRegularElemAbelianTwoSubgroup T)
    {f : BitVec4 → BitVec4} (hf : Function.Bijective f) :
    altDifferentialUniformity hT f ≠ 2 ∧ altDifferentialUniformity hT f ≠ 14 := by
  have hfin_alt : Fintype (WithAltOp hT) := Fintype.ofEquiv BitVec4 (withAltOpEquiv hT).symm
  have hcard_alt : Fintype.card (WithAltOp hT) = 16 := by
    rw [Fintype.card_congr (withAltOpEquiv hT)]; decide
  have hdim_alt : Module.finrank (ZMod 2) (WithAltOp hT) = 4 := by
    have hcard_pow := @Module.card_eq_pow_finrank (ZMod 2) (WithAltOp hT) _ _ _ _ hfin_alt
    rw [hcard_alt, ZMod.card] at hcard_pow
    exact Nat.pow_right_injective (by decide) (show 2 ^ _ = 2 ^ 4 by omega)
  let φ : WithAltOp hT ≃ₗ[ZMod 2] BitVec4 :=
    (Module.finBasisOfFinrankEq (ZMod 2) (WithAltOp hT) hdim_alt).equivFun
  let f' : BitVec4 → BitVec4 := fun x ↦ φ (WithAltOp.ofVal (f (φ.symm x).val))
  have hf'_bij : Function.Bijective f' :=
    φ.bijective.comp ((withAltOpEquiv hT).symm.bijective.comp
      (hf.comp ((withAltOpEquiv hT).bijective.comp φ.symm.bijective)))
  have hconj_eq : conjByAltLinearEquiv φ f' = f := by ext x; simp [conjByAltLinearEquiv_apply, f']
  rw [← hconj_eq, altDifferentialUniformity_conjByAltLinearEquiv]
  refine ⟨fun h2 ↦ not_isAPN_of_bijective_bitVec4 hf'_bij
    (BooleanFunction.isAPN_iff.mpr (by omega)), ?_⟩
  have hcard16 : Nat.card BitVec4 = 16 := by rw [Nat.card_eq_fintype_card]; decide
  have hne := BooleanFunction.differentialUniformity_ne_card_sub_two_of_bijective hf'_bij (by omega)
  omega

end IsomorphismRemark

end Papers.arxiv_2403_20059
