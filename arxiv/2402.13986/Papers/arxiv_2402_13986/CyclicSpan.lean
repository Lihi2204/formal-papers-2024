module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramon Códamo, Plamen Koshlukov, "WEAK
   $G$-IDENTITIES FOR THE PAIR $(M_2( \mathbb{C}),sl_2( \mathbb{C}))$", arXiv:2402.13986,
   https://arxiv.org/abs/2402.13986, DOI: https://doi.org/10.1007/s10468-024-10309-2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.PolynomialIdentity.GroupAction.Basic
public import PaperLib.Algebra.PolynomialIdentity.GroupAction.Duality
public import Papers.arxiv_2402_13986.Preliminaries

import Mathlib.Tactic.NoncommRing

/-!
# Cyclic Group Idempotents, $\mathbb{Z}_2$ Basis, and Soundness on $\mathfrak{sl}_2(\mathbb{C})$

This module formalizes the first part of Section 2 ("The cyclic groups") of Códamo and Koshlukov
(`arXiv:2402.13986`) for the associative-Lie pair $(M_2(\mathbb{C}), \mathfrak{sl}_2(\mathbb{C}))$:

1. **Cyclic group $\mathbb{Z}_2$ (`z2Pi0`, `z2Pi1`, `z2CyclicBasis`,
   `sl2WeakGTIdeal_z2_eq_span`)**: basis of weak $\mathbb{Z}_2$-identities for any faithful
   action $\varphi : \mathbb{Z}_2 \to \mathrm{PGL}_2(\mathbb{C})$ derived directly from
   action–grading duality (`\label{Dualidade2_fraca}`,
   `Algebra.weakGTIdeal_eq_weakGTIdealSpan_of_graded`), Berele's $\mathbb{Z}_2$-example
   (`\label{exemploBerele}`), and `sl2WeakZ2GradedIdeal_eq_span_complex` (`\label{Prop}`).
2. **Minimal idempotents and cyclic relations for $n \ge 3$ (`cyclicIdem`,
   `cyclicProj`, `cyclicBasis`, `groupAlgebraRep_cyclicIdem_sl2`,
   `cyclicBasis_subset_weakGTIdeal`)**: action of $e_i \in \mathbb{C}\mathbb{Z}_n$ on
   $\mathfrak{sl}_2(\mathbb{C})$ and soundness of the five cyclic relation families
   (`\label{Lema6}`).

## Main declarations

- `z2Pi0`, `z2Pi1`, `z2CyclicBasis`, `sl2WeakGTIdeal_z2_eq_span`.
- `cyclicIdem`, `cyclicProj`, `cyclicBasis`, `cyclicSignIdx`,
  `single_mul_cyclicIdem`, `groupActionHom_cyclicProj`,
  `groupAlgebraRep_cyclicIdem_sl2`, `liftG_cyclicProj_eq`,
  `cyclicBasis_subset_weakGTIdeal`.

## Source correspondence

- Section 2 (`main.tex`, lines 138–191, `arXiv:2402.13986`):
  Proposition 7 (`sl2WeakGTIdeal_z2_eq_span`, $\mathbb{Z}_2$ basis) and Lemma 8
  (`cyclicBasis_subset_weakGTIdeal`).
-/

@[expose] public section

open scoped MatrixGroups

namespace Papers.arxiv_2402_13986

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. The Cyclic Group $\mathbb{Z}_2$ (Proposition 6) -/

section Z2Cyclic

attribute [local instance] Algebra.hasEnoughRootsOfUnity_complex

/-- The symmetric $\mathbb{Z}_2$-projection $\pi_0(x_k) = x_k^e + x_k^g$ in
`FreeAlgebra ℂ (ℕ × Multiplicative (ZMod 2))`. -/
def z2Pi0 (k : ℕ) : FreeAlgebra ℂ (ℕ × Multiplicative (ZMod 2)) :=
  FreeAlgebra.ι ℂ (k, (1 : Multiplicative (ZMod 2))) +
    FreeAlgebra.ι ℂ (k, Multiplicative.ofAdd (1 : ZMod 2))

/-- Definitional expansion of `z2Pi0`. -/
theorem z2Pi0_def (k : ℕ) :
    z2Pi0 k = FreeAlgebra.ι ℂ (k, (1 : Multiplicative (ZMod 2))) +
      FreeAlgebra.ι ℂ (k, Multiplicative.ofAdd (1 : ZMod 2)) := rfl

/-- The skew $\mathbb{Z}_2$-projection $\pi_1(x_k) = x_k^e - x_k^g$ in
`FreeAlgebra ℂ (ℕ × Multiplicative (ZMod 2))`. -/
def z2Pi1 (k : ℕ) : FreeAlgebra ℂ (ℕ × Multiplicative (ZMod 2)) :=
  FreeAlgebra.ι ℂ (k, (1 : Multiplicative (ZMod 2))) -
    FreeAlgebra.ι ℂ (k, Multiplicative.ofAdd (1 : ZMod 2))

/-- Definitional expansion of `z2Pi1`. -/
theorem z2Pi1_def (k : ℕ) :
    z2Pi1 k = FreeAlgebra.ι ℂ (k, (1 : Multiplicative (ZMod 2))) -
      FreeAlgebra.ι ℂ (k, Multiplicative.ofAdd (1 : ZMod 2)) := rfl

/-- The three-element basis of weak $\mathbb{Z}_2$-identities for
$(M_2(\mathbb{C}), \mathfrak{sl}_2(\mathbb{C}))$:
$[\pi_0(x_0), \pi_0(x_1)]$, $\pi_1(x_0)\pi_1(x_1)\pi_1(x_2) - \pi_1(x_2)\pi_1(x_1)\pi_1(x_0)$, and
$\pi_0(x_0)\pi_1(x_1) + \pi_1(x_1)\pi_0(x_0)$. -/
def z2CyclicBasis : Set (FreeAlgebra ℂ (ℕ × Multiplicative (ZMod 2))) :=
  {z2Pi0 0 * z2Pi0 1 - z2Pi0 1 * z2Pi0 0,
   z2Pi1 0 * z2Pi1 1 * z2Pi1 2 - z2Pi1 2 * z2Pi1 1 * z2Pi1 0,
   z2Pi0 0 * z2Pi1 1 + z2Pi1 1 * z2Pi0 0}

/-- Definitional characterization of `z2CyclicBasis`. -/
theorem z2CyclicBasis_def :
    z2CyclicBasis =
      {z2Pi0 0 * z2Pi0 1 - z2Pi0 1 * z2Pi0 0,
       z2Pi1 0 * z2Pi1 1 * z2Pi1 2 - z2Pi1 2 * z2Pi1 1 * z2Pi1 0,
       z2Pi0 0 * z2Pi1 1 + z2Pi1 1 * z2Pi0 0} := rfl

private theorem ofAdd_one_ne_one_z2 :
    Multiplicative.ofAdd (1 : ZMod 2) ≠ (1 : Multiplicative (ZMod 2)) := by
  intro h
  have := congrArg Multiplicative.toAdd h
  revert this; decide

private theorem z2_group_cases (g : Multiplicative (ZMod 2)) :
    g = 1 ∨ g = Multiplicative.ofAdd (1 : ZMod 2) := by
  have h : g.toAdd = 0 ∨ g.toAdd = 1 := by
    generalize g.toAdd = z
    fin_cases z
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases h with h | h
  · left; rw [← ofAdd_toAdd g, h, ofAdd_zero]
  · right; rw [← ofAdd_toAdd g, h]

private theorem ofAdd_one_mul_ofAdd_one_z2 :
    Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
  rw [← ofAdd_add]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [h11, ofAdd_zero]

private theorem isPrimitiveRoot_neg_one_two : IsPrimitiveRoot (-1 : ℂ) 2 := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨by norm_num, fun l hl ↦ ?_⟩
  by_contra hndvd
  have hodd : Odd l := Nat.not_even_iff_odd.mp (fun he ↦ hndvd (even_iff_two_dvd.mp he))
  rw [hodd.neg_one_pow] at hl
  exact absurd hl (by norm_num)

private theorem pglConjHom_comp_cyclicPGLAction_neg_one_eq_z2BereleAction :
    pglConjHom.comp (cyclicPGLAction 2 (-1) isPrimitiveRoot_neg_one_two) = z2BereleAction := by
  refine MonoidHom.ext fun g ↦ ?_
  rcases z2_group_cases g with rfl | rfl
  · simp
  · apply AlgEquiv.ext; intro M
    rw [MonoidHom.comp_apply, cyclicPGLAction_ofAdd_one, pglConjHom_mk_apply,
      z2BereleAction_ofAdd_one, gl2ConjAut_apply, bereleDiagMatrix_def]

private lemma z2_complex_char_cases (χ : Multiplicative (ZMod 2) →* ℂˣ) :
    χ = 1 ∨ χ = z2SignCharComplex := by
  let g₁ : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have hsq : (χ g₁ : ℂ) ^ 2 = 1 := by
    rw [sq, ← Units.val_mul, ← map_mul, show g₁ * g₁ = 1 from ofAdd_one_mul_ofAdd_one_z2,
      map_one, Units.val_one]
  rcases sq_eq_one_iff.mp hsq with h1 | hm1
  · exact Or.inl <| MonoidHom.ext fun g ↦
      (z2_group_cases g).elim (fun h ↦ h ▸ χ.map_one) (fun h ↦ h ▸ Units.ext h1)
  · exact Or.inr <| MonoidHom.ext fun g ↦
      (z2_group_cases g).elim (fun h ↦ h ▸ χ.map_one)
        (fun h ↦ h ▸ Units.ext (hm1.trans coe_z2SignCharComplex_ofAdd_one.symm))

private lemma z2SignCharComplex_ne_one : z2SignCharComplex ≠ 1 := fun h ↦ by
  have hv := congrArg (fun χ : Multiplicative (ZMod 2) →* ℂˣ ↦
    (χ (Multiplicative.ofAdd (1 : ZMod 2)) : ℂ)) h
  rw [coe_z2SignCharComplex_ofAdd_one] at hv
  norm_num at hv

private lemma z2SignCharComplex_mul_self : z2SignCharComplex * z2SignCharComplex = 1 := by
  refine MonoidHom.ext fun g ↦ ?_
  rcases z2_group_cases g with rfl | rfl
  · simp
  · apply Units.ext
    simp [coe_z2SignCharComplex_ofAdd_one]

private noncomputable def z2CharEquiv :
    Multiplicative (ZMod 2) ≃* (Multiplicative (ZMod 2) →* ℂˣ) where
  toFun g := if g = 1 then 1 else z2SignCharComplex
  invFun χ := by classical exact if χ = 1 then 1 else Multiplicative.ofAdd (1 : ZMod 2)
  left_inv g := by
    classical
    rcases z2_group_cases g with rfl | rfl
    · simp
    · simp [z2SignCharComplex_ne_one]
  right_inv χ := by
    classical
    rcases z2_complex_char_cases χ with rfl | rfl
    · simp
    · simp [z2SignCharComplex_ne_one]
  map_mul' g₁ g₂ := by
    rcases z2_group_cases g₁ with rfl | rfl <;> rcases z2_group_cases g₂ with rfl | rfl <;>
      simp [ofAdd_one_mul_ofAdd_one_z2, z2SignCharComplex_mul_self]

private lemma z2CharEquiv_one : z2CharEquiv 1 = 1 := map_one z2CharEquiv

private lemma z2CharEquiv_ofAdd_one :
    z2CharEquiv (Multiplicative.ofAdd (1 : ZMod 2)) = z2SignCharComplex := by
  simp [z2CharEquiv]

private theorem charGrading_z2BereleAction_z2CharEquiv
    (d : Additive (Multiplicative (ZMod 2))) :
    Algebra.charGrading ℂ z2BereleAction (Additive.ofMul (z2CharEquiv d.toMul)) =
      natZ2Grading ℂ d := by
  rcases eq_zero_or_eq_z2Odd d with rfl | rfl
  · simpa [z2CharEquiv_one, ofMul_one] using charGrading_z2BereleAction_zero
  · rw [show (z2Odd : Additive (Multiplicative (ZMod 2))).toMul =
          Multiplicative.ofAdd (1 : ZMod 2) from rfl, z2CharEquiv_ofAdd_one]
    exact charGrading_z2BereleAction_sign

private noncomputable def z2RenEquiv :
    FreeAlgebra ℂ (ℕ × Multiplicative (ZMod 2)) ≃ₐ[ℂ]
      FreeAlgebra ℂ (ℕ × (Multiplicative (ZMod 2) →* ℂˣ)) :=
  AlgEquiv.ofAlgHom
    (FreeAlgebra.lift ℂ fun p : ℕ × Multiplicative (ZMod 2) ↦
      FreeAlgebra.ι ℂ (p.1, z2CharEquiv p.2))
    (FreeAlgebra.lift ℂ fun q : ℕ × (Multiplicative (ZMod 2) →* ℂˣ) ↦
      FreeAlgebra.ι ℂ (q.1, z2CharEquiv.symm q.2))
    (by apply FreeAlgebra.hom_ext; funext ⟨k, χ⟩; simp)
    (by apply FreeAlgebra.hom_ext; funext ⟨k, g⟩; simp)

@[simp]
private lemma z2RenEquiv_evenVar (k : ℕ) :
    z2RenEquiv (evenVar ℂ k) = FreeAlgebra.ι ℂ (k, (1 : Multiplicative (ZMod 2) →* ℂˣ)) := by
  simp [z2RenEquiv, evenVar_def, z2CharEquiv_one]

@[simp]
private lemma z2RenEquiv_oddVar (k : ℕ) :
    z2RenEquiv (oddVar ℂ k) = FreeAlgebra.ι ℂ (k, z2SignCharComplex) := by
  simp [z2RenEquiv, oddVar_def, z2CharEquiv_ofAdd_one]

private noncomputable def charSubGrading (d : Additive (Multiplicative (ZMod 2))) :
    Submodule ℂ (FreeAlgebra ℂ (ℕ × (Multiplicative (ZMod 2) →* ℂˣ))) :=
  FreeAlgebra.gradedGrading ℂ ℕ (Multiplicative (ZMod 2) →* ℂˣ)
    (Additive.ofMul (z2CharEquiv d.toMul))

private instance instSetLikeGradedMonoidCharSubGrading :
    SetLike.GradedMonoid charSubGrading where
  one_mem := by
    change (1 : FreeAlgebra ℂ _) ∈ FreeAlgebra.gradedGrading ℂ ℕ _ _
    rw [toMul_zero, map_one, ofMul_one]; exact SetLike.one_mem_graded _
  mul_mem i j a b ha hb := by
    change a * b ∈ FreeAlgebra.gradedGrading ℂ ℕ _ _
    rw [toMul_add, map_mul, ofMul_mul]
    exact SetLike.GradedMul.mul_mem ha hb

private noncomputable def natSubGrading (d : Additive (Multiplicative (ZMod 2) →* ℂˣ)) :
    Submodule ℂ (FreeAlgebra ℂ (ℕ × Multiplicative (ZMod 2))) :=
  FreeAlgebra.gradedGrading ℂ ℕ (Multiplicative (ZMod 2))
    (Additive.ofMul (z2CharEquiv.symm d.toMul))

private instance instSetLikeGradedMonoidNatSubGrading :
    SetLike.GradedMonoid natSubGrading where
  one_mem := by
    change (1 : FreeAlgebra ℂ _) ∈ FreeAlgebra.gradedGrading ℂ ℕ _ _
    rw [toMul_zero, map_one, ofMul_one]; exact SetLike.one_mem_graded _
  mul_mem i j a b ha hb := by
    change a * b ∈ FreeAlgebra.gradedGrading ℂ ℕ _ _
    rw [toMul_add, map_mul, ofMul_mul]
    exact SetLike.GradedMul.mul_mem ha hb

private theorem z2RenEquiv_mem_gradedGrading {d : Additive (Multiplicative (ZMod 2))}
    {f : FreeAlgebra ℂ (ℕ × Multiplicative (ZMod 2))}
    (hf : f ∈ FreeAlgebra.gradedGrading ℂ ℕ (Multiplicative (ZMod 2)) d) :
    z2RenEquiv f ∈ FreeAlgebra.gradedGrading ℂ ℕ (Multiplicative (ZMod 2) →* ℂˣ)
      (Additive.ofMul (z2CharEquiv d.toMul)) :=
  GradedAlgebra.lift_mem_of_mem_gradedGrading (𝒜 := charSubGrading)
    (fun x g ↦ FreeAlgebra.ι_mem_gradedGrading x (z2CharEquiv g)) hf

private theorem z2RenEquiv_symm_mem_gradedGrading
    {d : Additive (Multiplicative (ZMod 2) →* ℂˣ)}
    {u : FreeAlgebra ℂ (ℕ × (Multiplicative (ZMod 2) →* ℂˣ))}
    (hu : u ∈ FreeAlgebra.gradedGrading ℂ ℕ (Multiplicative (ZMod 2) →* ℂˣ) d) :
    z2RenEquiv.symm u ∈ FreeAlgebra.gradedGrading ℂ ℕ (Multiplicative (ZMod 2))
      (Additive.ofMul (z2CharEquiv.symm d.toMul)) :=
  GradedAlgebra.lift_mem_of_mem_gradedGrading (𝒜 := natSubGrading)
    (fun x χ ↦ FreeAlgebra.ι_mem_gradedGrading x (z2CharEquiv.symm χ)) hu

private theorem algHom_map_mem_freeLie {X G Y H : Type*}
    (ψ : FreeAlgebra ℂ (X × G) →ₐ[ℂ] FreeAlgebra ℂ (Y × H))
    (hgen : ∀ p : X × G, ψ (FreeAlgebra.ι ℂ p) ∈ FreeAlgebra.freeLieGSubalgebra ℂ Y H)
    {u : FreeAlgebra ℂ (X × G)} (hu : u ∈ FreeAlgebra.freeLieGSubalgebra ℂ X G) :
    ψ u ∈ FreeAlgebra.freeLieGSubalgebra ℂ Y H := by
  rw [FreeAlgebra.freeLieGSubalgebra_def] at hu ⊢
  induction hu using LieSubalgebra.lieSpan_induction with
  | mem _ hz =>
    rcases hz with ⟨p, rfl⟩
    have hp := hgen p
    rwa [FreeAlgebra.freeLieGSubalgebra_def] at hp
  | zero => rw [map_zero]; exact LieSubalgebra.zero_mem _
  | add _ _ _ _ ha hb => rw [map_add]; exact LieSubalgebra.add_mem _ ha hb
  | smul r _ _ ha => rw [map_smul]; exact LieSubalgebra.smul_mem _ r ha
  | lie a b _ _ ha hb =>
    change ψ (a * b - b * a) ∈ _
    rw [map_sub, map_mul, map_mul]
    exact LieSubalgebra.lie_mem _ ha hb

private theorem isWeakGradedPairEnd_conj_z2RenEquiv
    {θ : FreeAlgebra ℂ (ℕ × Multiplicative (ZMod 2)) →ₐ[ℂ]
      FreeAlgebra ℂ (ℕ × Multiplicative (ZMod 2))}
    (hθ : FreeAlgebra.IsWeakGradedPairEnd θ) :
    FreeAlgebra.IsWeakGradedPairEnd
      (z2RenEquiv.toAlgHom.comp (θ.comp z2RenEquiv.symm.toAlgHom)) := by
  refine ⟨fun d u hu ↦ ?_, fun q ↦ ?_⟩
  · have hsymm := z2RenEquiv_symm_mem_gradedGrading hu
    have hθsymm := hθ.1 _ _ hsymm
    have hren := z2RenEquiv_mem_gradedGrading hθsymm
    simpa [toMul_ofMul, MulEquiv.apply_symm_apply, ofMul_toMul] using hren
  · refine algHom_map_mem_freeLie z2RenEquiv.toAlgHom (fun p ↦ by
      simp [z2RenEquiv]) ?_
    refine hθ.map_mem_freeLieGSubalgebra ?_
    exact algHom_map_mem_freeLie z2RenEquiv.symm.toAlgHom (fun r ↦ by
      simp [z2RenEquiv])
      (FreeAlgebra.ι_mem_freeLieGSubalgebra q)

private theorem isWeakGradedPairEnd_conj_z2RenEquiv_symm
    {θ' : FreeAlgebra ℂ (ℕ × (Multiplicative (ZMod 2) →* ℂˣ)) →ₐ[ℂ]
      FreeAlgebra ℂ (ℕ × (Multiplicative (ZMod 2) →* ℂˣ))}
    (hθ' : FreeAlgebra.IsWeakGradedPairEnd θ') :
    FreeAlgebra.IsWeakGradedPairEnd
      (z2RenEquiv.symm.toAlgHom.comp (θ'.comp z2RenEquiv.toAlgHom)) := by
  refine ⟨fun d f hf ↦ ?_, fun p ↦ ?_⟩
  · have hren := z2RenEquiv_mem_gradedGrading hf
    have hθren := hθ'.1 _ _ hren
    have hsymm := z2RenEquiv_symm_mem_gradedGrading hθren
    simpa [toMul_ofMul, MulEquiv.symm_apply_apply, ofMul_toMul] using hsymm
  · refine algHom_map_mem_freeLie z2RenEquiv.symm.toAlgHom (fun q ↦ by
      simp [z2RenEquiv]) ?_
    refine hθ'.map_mem_freeLieGSubalgebra ?_
    exact algHom_map_mem_freeLie z2RenEquiv.toAlgHom (fun r ↦ by
      simp [z2RenEquiv])
      (FreeAlgebra.ι_mem_freeLieGSubalgebra p)

private theorem mem_weakGradedTIdeal_z2RenEquiv_iff
    (f : FreeAlgebra ℂ (ℕ × Multiplicative (ZMod 2))) :
    f ∈ GradedAlgebra.weakGradedTIdeal ℂ ℕ (natZ2Grading ℂ)
        (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) ↔
      z2RenEquiv f ∈ GradedAlgebra.weakGradedTIdeal ℂ ℕ
        (Algebra.charGrading ℂ z2BereleAction) (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) := by
  simp only [GradedAlgebra.mem_weakGradedTIdeal_iff, GradedAlgebra.satisfiesWeakGradedPoly_def]
  constructor
  · intro hf v hv hsl
    let v' : ℕ × Multiplicative (ZMod 2) → Matrix (Fin 2) (Fin 2) ℂ :=
      fun p ↦ v (p.1, z2CharEquiv p.2)
    have hv' : GradedAlgebra.IsGradedValuation (natZ2Grading ℂ) v' := fun k g ↦ by
      rw [← charGrading_z2BereleAction_z2CharEquiv (Additive.ofMul g), toMul_ofMul]
      exact hv k (z2CharEquiv g)
    have hcomp : (FreeAlgebra.lift ℂ v).comp z2RenEquiv.toAlgHom = FreeAlgebra.lift ℂ v' := by
      apply FreeAlgebra.hom_ext; funext ⟨k, g⟩; simp [z2RenEquiv, v']
    change ((FreeAlgebra.lift ℂ v).comp z2RenEquiv.toAlgHom) f = 0
    rw [hcomp]; exact hf v' hv' fun p ↦ hsl (p.1, z2CharEquiv p.2)
  · intro hf v' hv' hsl'
    let v : ℕ × (Multiplicative (ZMod 2) →* ℂˣ) → Matrix (Fin 2) (Fin 2) ℂ :=
      fun q ↦ v' (q.1, z2CharEquiv.symm q.2)
    have hv : GradedAlgebra.IsGradedValuation (Algebra.charGrading ℂ z2BereleAction) v :=
      fun k χ ↦ by
        have hch := charGrading_z2BereleAction_z2CharEquiv (Additive.ofMul (z2CharEquiv.symm χ))
        rw [toMul_ofMul, MulEquiv.apply_symm_apply] at hch
        rw [hch]; exact hv' k (z2CharEquiv.symm χ)
    have hcomp : FreeAlgebra.lift ℂ v' = (FreeAlgebra.lift ℂ v).comp z2RenEquiv.toAlgHom := by
      apply FreeAlgebra.hom_ext; funext ⟨k, g⟩; simp [z2RenEquiv, v]
    rw [hcomp, AlgHom.comp_apply]
    exact hf v hv fun q ↦ hsl' (q.1, z2CharEquiv.symm q.2)

private theorem z2RenEquiv_mem_weakGradedTIdealSpan_iff
    {S : Set (FreeAlgebra ℂ (ℕ × Multiplicative (ZMod 2)))}
    (f : FreeAlgebra ℂ (ℕ × Multiplicative (ZMod 2))) :
    f ∈ FreeAlgebra.weakGradedTIdealSpan ℂ S ↔
      z2RenEquiv f ∈ FreeAlgebra.weakGradedTIdealSpan ℂ (z2RenEquiv '' S) := by
  constructor
  · intro hf
    rw [FreeAlgebra.weakGradedTIdealSpan_def] at hf
    induction hf using TwoSidedIdeal.span_induction with
    | mem _ hz =>
      rcases hz with ⟨b, hb, θ, hθ, rfl⟩
      have heq : z2RenEquiv (θ b) =
          (z2RenEquiv.toAlgHom.comp (θ.comp z2RenEquiv.symm.toAlgHom)) (z2RenEquiv b) := by simp
      rw [heq]
      exact FreeAlgebra.apply_mem_weakGradedTIdealSpan (Set.mem_image_of_mem z2RenEquiv hb)
        (isWeakGradedPairEnd_conj_z2RenEquiv hθ)
    | zero => simp
    | add _ _ _ _ hx hy => rw [map_add]; exact (FreeAlgebra.weakGradedTIdealSpan ℂ _).add_mem hx hy
    | neg _ _ hx => rw [map_neg]; exact (FreeAlgebra.weakGradedTIdealSpan ℂ _).neg_mem hx
    | left_absorb _ _ _ hx =>
      rw [map_mul]; exact (FreeAlgebra.weakGradedTIdealSpan ℂ _).mul_mem_left _ _ hx
    | right_absorb _ _ _ hx =>
      rw [map_mul]; exact (FreeAlgebra.weakGradedTIdealSpan ℂ _).mul_mem_right _ _ hx
  · intro hf
    rw [FreeAlgebra.weakGradedTIdealSpan_def] at hf
    have hback : ∀ u ∈ FreeAlgebra.weakGradedTIdealSpan ℂ (z2RenEquiv '' S),
        z2RenEquiv.symm u ∈ FreeAlgebra.weakGradedTIdealSpan ℂ S := by
      intro u hu
      rw [FreeAlgebra.weakGradedTIdealSpan_def] at hu
      induction hu using TwoSidedIdeal.span_induction with
      | mem _ hz =>
        rcases hz with ⟨_, ⟨b, hb, rfl⟩, θ', hθ', rfl⟩
        have heq : z2RenEquiv.symm (θ' (z2RenEquiv b)) =
            (z2RenEquiv.symm.toAlgHom.comp (θ'.comp z2RenEquiv.toAlgHom)) b := by simp
        rw [heq]
        exact FreeAlgebra.apply_mem_weakGradedTIdealSpan hb
          (isWeakGradedPairEnd_conj_z2RenEquiv_symm hθ')
      | zero => simp
      | add _ _ _ _ hx hy =>
        rw [map_add]; exact (FreeAlgebra.weakGradedTIdealSpan ℂ _).add_mem hx hy
      | neg _ _ hx => rw [map_neg]; exact (FreeAlgebra.weakGradedTIdealSpan ℂ _).neg_mem hx
      | left_absorb _ _ _ hx =>
        rw [map_mul]; exact (FreeAlgebra.weakGradedTIdealSpan ℂ _).mul_mem_left _ _ hx
      | right_absorb _ _ _ hx =>
        rw [map_mul]; exact (FreeAlgebra.weakGradedTIdealSpan ℂ _).mul_mem_right _ _ hx
    simpa using hback (z2RenEquiv f) hf

private lemma freeGAlgEquivGraded_z2Pi0 [DecidableEq (Multiplicative (ZMod 2) →* ℂˣ)] (k : ℕ) :
    FreeAlgebra.freeGAlgEquivGraded ℂ ℕ (Multiplicative (ZMod 2)) (z2Pi0 k) =
      (2 : ℂ) • z2RenEquiv (evenVar ℂ k) := by
  have hu : (Finset.univ : Finset (Multiplicative (ZMod 2) →* ℂˣ)) = {1, z2SignCharComplex} := by
    ext χ; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact z2_complex_char_cases χ
  rw [z2Pi0_def, map_add, FreeAlgebra.freeGAlgEquivGraded_ι, FreeAlgebra.freeGAlgEquivGraded_ι,
    hu, Finset.sum_pair z2SignCharComplex_ne_one.symm,
    Finset.sum_pair z2SignCharComplex_ne_one.symm]
  simp only [MonoidHom.one_apply, Units.val_one, one_smul, coe_z2SignCharComplex_one,
    coe_z2SignCharComplex_ofAdd_one, z2RenEquiv_evenVar, neg_smul]
  rw [two_smul]; abel

private lemma freeGAlgEquivGraded_z2Pi1 [DecidableEq (Multiplicative (ZMod 2) →* ℂˣ)] (k : ℕ) :
    FreeAlgebra.freeGAlgEquivGraded ℂ ℕ (Multiplicative (ZMod 2)) (z2Pi1 k) =
      (2 : ℂ) • z2RenEquiv (oddVar ℂ k) := by
  have hu : (Finset.univ : Finset (Multiplicative (ZMod 2) →* ℂˣ)) = {1, z2SignCharComplex} := by
    ext χ; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact z2_complex_char_cases χ
  rw [z2Pi1_def, map_sub, FreeAlgebra.freeGAlgEquivGraded_ι, FreeAlgebra.freeGAlgEquivGraded_ι,
    hu, Finset.sum_pair z2SignCharComplex_ne_one.symm,
    Finset.sum_pair z2SignCharComplex_ne_one.symm]
  simp only [MonoidHom.one_apply, Units.val_one, one_smul, coe_z2SignCharComplex_one,
    coe_z2SignCharComplex_ofAdd_one, z2RenEquiv_oddVar, neg_smul]
  rw [two_smul]; abel

private lemma smul_mem_twoSidedIdeal {R α : Type*} [CommRing R]
    (I : TwoSidedIdeal (FreeAlgebra R α)) (c : R) {x : FreeAlgebra R α} (hx : x ∈ I) :
    c • x ∈ I := by
  rw [Algebra.smul_def]; exact I.mul_mem_left _ _ hx

/-- **Weak $\mathbb{Z}_2$-identities of $(M_2(\mathbb{C}), \mathfrak{sl}_2(\mathbb{C}))$**: for
every faithful projective action
$\varphi : \mathrm{Multiplicative}(\mathrm{ZMod}\ 2) \to \mathrm{PGL}_2(\mathbb{C})$, the three
identities in `z2CyclicBasis` form a basis of the weak $\mathbb{Z}_2$-polynomial identities
of $(M_2(\mathbb{C}), \mathfrak{sl}_2(\mathbb{C}))$. -/
theorem sl2WeakGTIdeal_z2_eq_span
    {φ : Multiplicative (ZMod 2) →* PGL(2, ℂ)} (hφ : Function.Injective φ) :
    Algebra.weakGTIdeal ℂ ℕ (pglConjHom.comp φ) (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) =
      FreeAlgebra.weakGTIdealSpan ℂ z2CyclicBasis := by
  classical
  obtain ⟨B, ω, hω, hB⟩ := exists_conj_eq_cyclicPGLAction (le_refl 2) hφ
  have hω_eq : ω = -1 := by
    have hfac : (ω - 1) * (ω + 1) = 0 := by linear_combination hω.pow_eq_one
    exact (mul_eq_zero.mp hfac).elim (fun h1 ↦ absurd (sub_eq_zero.mp h1) (hω.ne_one (by omega)))
      eq_neg_of_add_eq_zero_left
  subst hω_eq
  rw [weakGTIdeal_pglConjHom_eq_of_conj B hB]
  have hφ_eq : cyclicPGLAction 2 (-1) hω = cyclicPGLAction 2 (-1) isPrimitiveRoot_neg_one_two := rfl
  rw [hφ_eq, pglConjHom_comp_cyclicPGLAction_neg_one_eq_z2BereleAction]
  refine Algebra.weakGTIdeal_eq_weakGTIdealSpan_of_graded
    (fun g A hA ↦ by
      rw [← pglConjHom_comp_cyclicPGLAction_neg_one_eq_z2BereleAction]
      exact isGInvariantLieSubalgebra_sl2_pglConjHom _ g A hA) ?_
  have hprop :
      GradedAlgebra.weakGradedTIdeal ℂ ℕ (Algebra.charGrading ℂ z2BereleAction)
          (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) =
        FreeAlgebra.weakGradedTIdealSpan ℂ (z2RenEquiv '' sl2Z2GradedBasis ℂ) := by
    ext u
    have heq : u = z2RenEquiv (z2RenEquiv.symm u) := (z2RenEquiv.apply_symm_apply u).symm
    conv_lhs => rw [heq, ← mem_weakGradedTIdeal_z2RenEquiv_iff]
    conv_rhs => rw [heq, ← z2RenEquiv_mem_weakGradedTIdealSpan_iff]
    rw [sl2WeakZ2GradedIdeal_eq_span_complex]
  rw [hprop]
  refine le_antisymm ?_ ?_
  · rw [FreeAlgebra.weakGradedTIdealSpan_le_iff
      (FreeAlgebra.isWeakGradedTIdeal_weakGradedTIdealSpan _)]
    rintro _ ⟨b, hb, rfl⟩
    let θ₀ : FreeAlgebra ℂ (ℕ × (Multiplicative (ZMod 2) →* ℂˣ)) →ₐ[ℂ]
        FreeAlgebra ℂ (ℕ × (Multiplicative (ZMod 2) →* ℂˣ)) :=
      FreeAlgebra.lift ℂ fun q ↦ FreeAlgebra.ι ℂ (0, q.2)
    have hθ₀ : FreeAlgebra.IsWeakGradedPairEnd θ₀ :=
      FreeAlgebra.isWeakGradedPairEnd_lift (fun x χ ↦ FreeAlgebra.ι_mem_gradedGrading 0 χ)
        fun q ↦ FreeAlgebra.ι_mem_freeLieGSubalgebra (0, q.2)
    rcases hb with rfl | rfl | rfl
    · have hrel :
          z2RenEquiv (evenVar ℂ 0 * evenVar ℂ 1 - evenVar ℂ 1 * evenVar ℂ 0) =
            (4 : ℂ)⁻¹ • FreeAlgebra.freeGAlgEquivGraded ℂ ℕ (Multiplicative (ZMod 2))
              (z2Pi0 0 * z2Pi0 1 - z2Pi0 1 * z2Pi0 0) := by
        simp only [map_sub, map_mul, freeGAlgEquivGraded_z2Pi0, smul_mul_assoc, mul_smul_comm,
          smul_smul, ← smul_sub]
        norm_num
      rw [hrel]
      exact smul_mem_twoSidedIdeal _ _
        (FreeAlgebra.subset_weakGradedTIdealSpan
          (Set.mem_image_of_mem _ (Set.mem_insert _ _)))
    · have hrel :
          z2RenEquiv (oddVar ℂ 0 * oddVar ℂ 1 * oddVar ℂ 2 - oddVar ℂ 2 * oddVar ℂ 1 * oddVar ℂ 0) =
            (8 : ℂ)⁻¹ • FreeAlgebra.freeGAlgEquivGraded ℂ ℕ (Multiplicative (ZMod 2))
              (z2Pi1 0 * z2Pi1 1 * z2Pi1 2 - z2Pi1 2 * z2Pi1 1 * z2Pi1 0) := by
        simp only [map_sub, map_mul, freeGAlgEquivGraded_z2Pi1, smul_mul_assoc, mul_smul_comm,
          smul_smul, ← smul_sub]
        norm_num
      rw [hrel]
      exact smul_mem_twoSidedIdeal _ _
        (FreeAlgebra.subset_weakGradedTIdealSpan
          (Set.mem_image_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
    · have hrel :
          z2RenEquiv (evenVar ℂ 0 * oddVar ℂ 0 + oddVar ℂ 0 * evenVar ℂ 0) =
            (4 : ℂ)⁻¹ • θ₀ (FreeAlgebra.freeGAlgEquivGraded ℂ ℕ (Multiplicative (ZMod 2))
              (z2Pi0 0 * z2Pi1 1 + z2Pi1 1 * z2Pi0 0)) := by
        simp only [map_add, map_mul, freeGAlgEquivGraded_z2Pi0, freeGAlgEquivGraded_z2Pi1,
          map_smul, z2RenEquiv_evenVar, z2RenEquiv_oddVar, θ₀, FreeAlgebra.lift_ι_apply,
          smul_mul_assoc, mul_smul_comm, smul_smul, ← smul_add]
        norm_num
      rw [hrel]
      exact smul_mem_twoSidedIdeal _ _
        (FreeAlgebra.apply_mem_weakGradedTIdealSpan
          (Set.mem_image_of_mem _
            (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))) hθ₀)
  · rw [FreeAlgebra.weakGradedTIdealSpan_le_iff
      (FreeAlgebra.isWeakGradedTIdeal_weakGradedTIdealSpan _)]
    rintro _ ⟨b, hb, rfl⟩
    let θ₁ : FreeAlgebra ℂ (ℕ × (Multiplicative (ZMod 2) →* ℂˣ)) →ₐ[ℂ]
        FreeAlgebra ℂ (ℕ × (Multiplicative (ZMod 2) →* ℂˣ)) :=
      FreeAlgebra.lift ℂ fun q ↦ if q.2 = 1 then FreeAlgebra.ι ℂ (0, q.2)
        else FreeAlgebra.ι ℂ (1, q.2)
    have hθ₁ : FreeAlgebra.IsWeakGradedPairEnd θ₁ :=
      FreeAlgebra.isWeakGradedPairEnd_lift
        (fun x χ ↦ by split_ifs <;> exact FreeAlgebra.ι_mem_gradedGrading _ χ)
        fun q ↦ by split_ifs <;> exact FreeAlgebra.ι_mem_freeLieGSubalgebra _
    rcases hb with rfl | rfl | rfl
    · have hrel :
          FreeAlgebra.freeGAlgEquivGraded ℂ ℕ (Multiplicative (ZMod 2))
              (z2Pi0 0 * z2Pi0 1 - z2Pi0 1 * z2Pi0 0) =
            (4 : ℂ) • z2RenEquiv (evenVar ℂ 0 * evenVar ℂ 1 - evenVar ℂ 1 * evenVar ℂ 0) := by
        simp only [map_sub, map_mul, freeGAlgEquivGraded_z2Pi0, smul_mul_assoc, mul_smul_comm,
          smul_smul, ← smul_sub]
        norm_num
      rw [hrel]
      exact smul_mem_twoSidedIdeal _ _
        (FreeAlgebra.subset_weakGradedTIdealSpan
          (Set.mem_image_of_mem _ (Set.mem_insert _ _)))
    · have hrel :
          FreeAlgebra.freeGAlgEquivGraded ℂ ℕ (Multiplicative (ZMod 2))
              (z2Pi1 0 * z2Pi1 1 * z2Pi1 2 - z2Pi1 2 * z2Pi1 1 * z2Pi1 0) =
            (8 : ℂ) • z2RenEquiv
              (oddVar ℂ 0 * oddVar ℂ 1 * oddVar ℂ 2 - oddVar ℂ 2 * oddVar ℂ 1 * oddVar ℂ 0) := by
        simp only [map_sub, map_mul, freeGAlgEquivGraded_z2Pi1, smul_mul_assoc, mul_smul_comm,
          smul_smul, ← smul_sub]
        norm_num
      rw [hrel]
      exact smul_mem_twoSidedIdeal _ _
        (FreeAlgebra.subset_weakGradedTIdealSpan
          (Set.mem_image_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
    · have hrel :
          FreeAlgebra.freeGAlgEquivGraded ℂ ℕ (Multiplicative (ZMod 2))
              (z2Pi0 0 * z2Pi1 1 + z2Pi1 1 * z2Pi0 0) =
            (4 : ℂ) • θ₁ (z2RenEquiv (evenVar ℂ 0 * oddVar ℂ 0 + oddVar ℂ 0 * evenVar ℂ 0)) := by
        simp only [map_add, map_mul, freeGAlgEquivGraded_z2Pi0, freeGAlgEquivGraded_z2Pi1,
          z2RenEquiv_evenVar, z2RenEquiv_oddVar, θ₁, FreeAlgebra.lift_ι_apply, ↓reduceIte,
          z2SignCharComplex_ne_one, smul_mul_assoc, mul_smul_comm, smul_smul, ← smul_add]
        norm_num
      rw [hrel]
      exact smul_mem_twoSidedIdeal _ _
        (FreeAlgebra.apply_mem_weakGradedTIdealSpan
          (Set.mem_image_of_mem _
            (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))) hθ₁)

end Z2Cyclic

/-! ### 2. Minimal Idempotents and Cyclic Relations for $n \ge 3$ (Lemma 6) -/

section CyclicIdemDefs

variable (n : ℕ) [NeZero n] (ω : ℂ)

/-- The minimal group-algebra idempotent
$e_i = \frac{1}{n} \sum_{j \in \mathbb{Z}_n} \omega^{-ij} g^j \in
\mathbb{C}[\mathrm{Multiplicative}(\mathrm{ZMod}\ n)]$. -/
noncomputable def cyclicIdem (i : ZMod n) : MonoidAlgebra ℂ (Multiplicative (ZMod n)) :=
  ((n : ℂ)⁻¹) • ∑ j : ZMod n,
    (ω⁻¹) ^ (i * j).val • MonoidAlgebra.single (Multiplicative.ofAdd j) (1 : ℂ)

/-- Definitional characterization of `cyclicIdem`. -/
theorem cyclicIdem_def (i : ZMod n) :
    cyclicIdem n ω i =
      ((n : ℂ)⁻¹) • ∑ j : ZMod n,
        (ω⁻¹) ^ (i * j).val • MonoidAlgebra.single (Multiplicative.ofAdd j) (1 : ℂ) := rfl

/-- The group-algebra projection polynomial $e_i(x_k)$ in
`FreeAlgebra ℂ (ℕ × Multiplicative (ZMod n))`. -/
noncomputable def cyclicProj (i : ZMod n) (k : ℕ) :
    FreeAlgebra ℂ (ℕ × Multiplicative (ZMod n)) :=
  Algebra.groupAlgebraRep (FreeAlgebra.groupActionHom ℂ ℕ (Multiplicative (ZMod n)))
    (cyclicIdem n ω i) (FreeAlgebra.ι ℂ (k, 1))

/-- Definitional characterization of `cyclicProj`. -/
theorem cyclicProj_def (i : ZMod n) (k : ℕ) :
    cyclicProj n ω i k =
      Algebra.groupAlgebraRep (FreeAlgebra.groupActionHom ℂ ℕ (Multiplicative (ZMod n)))
        (cyclicIdem n ω i) (FreeAlgebra.ι ℂ (k, 1)) := rfl

/-- The finite basis of weak $\mathbb{Z}_n$-identities ($n \ge 3$) for
$(M_2(\mathbb{C}), \mathfrak{sl}_2(\mathbb{C}))$ from Lemma 6 (`\label{Lema6}`), instantiated for
both signs $\alpha \in \{1, -1\}$. -/
noncomputable def cyclicBasis : Set (FreeAlgebra ℂ (ℕ × Multiplicative (ZMod n))) :=
  {cyclicProj n ω 0 0 + cyclicProj n ω 1 0 + cyclicProj n ω (-1) 0 - FreeAlgebra.ι ℂ (0, 1),
   cyclicProj n ω 1 0 * cyclicProj n ω 1 1,
   cyclicProj n ω (-1) 0 * cyclicProj n ω (-1) 1,
   cyclicProj n ω 0 0 * cyclicProj n ω 0 1 - cyclicProj n ω 0 1 * cyclicProj n ω 0 0,
   cyclicProj n ω 1 0 * cyclicProj n ω (-1) 1 * cyclicProj n ω 1 2 -
     cyclicProj n ω 1 2 * cyclicProj n ω (-1) 1 * cyclicProj n ω 1 0,
   cyclicProj n ω (-1) 0 * cyclicProj n ω 1 1 * cyclicProj n ω (-1) 2 -
     cyclicProj n ω (-1) 2 * cyclicProj n ω 1 1 * cyclicProj n ω (-1) 0,
   cyclicProj n ω 0 0 * cyclicProj n ω 1 1 + cyclicProj n ω 1 1 * cyclicProj n ω 0 0,
   cyclicProj n ω 0 0 * cyclicProj n ω (-1) 1 + cyclicProj n ω (-1) 1 * cyclicProj n ω 0 0}

/-- Definitional characterization of `cyclicBasis`. -/
theorem cyclicBasis_def :
    cyclicBasis n ω =
      {cyclicProj n ω 0 0 + cyclicProj n ω 1 0 + cyclicProj n ω (-1) 0 - FreeAlgebra.ι ℂ (0, 1),
       cyclicProj n ω 1 0 * cyclicProj n ω 1 1,
       cyclicProj n ω (-1) 0 * cyclicProj n ω (-1) 1,
       cyclicProj n ω 0 0 * cyclicProj n ω 0 1 - cyclicProj n ω 0 1 * cyclicProj n ω 0 0,
       cyclicProj n ω 1 0 * cyclicProj n ω (-1) 1 * cyclicProj n ω 1 2 -
         cyclicProj n ω 1 2 * cyclicProj n ω (-1) 1 * cyclicProj n ω 1 0,
       cyclicProj n ω (-1) 0 * cyclicProj n ω 1 1 * cyclicProj n ω (-1) 2 -
         cyclicProj n ω (-1) 2 * cyclicProj n ω 1 1 * cyclicProj n ω (-1) 0,
       cyclicProj n ω 0 0 * cyclicProj n ω 1 1 + cyclicProj n ω 1 1 * cyclicProj n ω 0 0,
       cyclicProj n ω 0 0 * cyclicProj n ω (-1) 1 + cyclicProj n ω (-1) 1 * cyclicProj n ω 0 0} :=
  rfl

end CyclicIdemDefs

section CyclicSignIdx

/-- Sign index mapping `true ↦ 1` and `false ↦ -1` in `ZMod n` for $\alpha = \pm 1$. -/
def cyclicSignIdx (n : ℕ) : Bool → ZMod n
  | true => 1
  | false => -1

/-- Definitional expansion of `cyclicSignIdx`. -/
theorem cyclicSignIdx_def (n : ℕ) (b : Bool) :
    cyclicSignIdx n b = match b with | true => 1 | false => -1 := by
  cases b <;> rfl

@[simp, grind =] theorem cyclicSignIdx_true (n : ℕ) : cyclicSignIdx n true = 1 := rfl
@[simp, grind =] theorem cyclicSignIdx_false (n : ℕ) : cyclicSignIdx n false = -1 := rfl

@[simp, grind =]
theorem cyclicSignIdx_not (n : ℕ) (b : Bool) : cyclicSignIdx n (!b) = -cyclicSignIdx n b := by
  cases b <;> simp

private theorem pow_mod_eq_pow {n : ℕ} {ζ : ℂ} (hζ : ζ ^ n = 1) (m : ℕ) :
    ζ ^ (m % n) = ζ ^ m := by
  conv_rhs => rw [← Nat.div_add_mod m n, pow_add, pow_mul, hζ, one_pow, one_mul]

private theorem pow_zmod_val_mul {n : ℕ} {ζ : ℂ} (hζ : ζ ^ n = 1) (x y : ZMod n) :
    ζ ^ (x * y).val = (ζ ^ x.val) ^ y.val := by
  rw [ZMod.val_mul, pow_mod_eq_pow hζ, pow_mul]

private theorem zmod_zero_one_neg_one_distinct {n : ℕ} (hn : 3 ≤ n) :
    (1 : ZMod n) ≠ 0 ∧ (-1 : ZMod n) ≠ 0 ∧ (1 : ZMod n) ≠ -1 := by
  have h10 : (1 : ZMod n) ≠ 0 := by
    have : Fact (1 < n) := ⟨by omega⟩
    exact one_ne_zero
  refine ⟨h10, neg_ne_zero.mpr h10, fun h1m1 ↦ ?_⟩
  have h20 : ((2 : ℕ) : ZMod n) = 0 := by
    have hadd : (1 : ZMod n) + 1 = (-1 : ZMod n) + 1 := congrArg (· + (1 : ZMod n)) h1m1
    rw [neg_add_cancel] at hadd
    rw [Nat.cast_two, show (2 : ZMod n) = (1 : ZMod n) + 1 by norm_num]
    exact hadd
  exact absurd (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff 2 n).mp h20)) (by omega)

end CyclicSignIdx

section CyclicIdemLemmas

variable {n : ℕ} [NeZero n] {ω : ℂ}

@[simp]
theorem cyclicProj_mem_freeLieGSubalgebra (i : ZMod n) (k : ℕ) :
    cyclicProj n ω i k ∈ FreeAlgebra.freeLieGSubalgebra ℂ ℕ (Multiplicative (ZMod n)) :=
  FreeAlgebra.groupAlgebraRep_ι_mem_freeLieGSubalgebra _ _

private theorem pow_zmod_val_add {ζ : ℂ} (hζ : ζ ^ n = 1) (x y : ZMod n) :
    ζ ^ (x + y).val = ζ ^ x.val * ζ ^ y.val := by
  rw [ZMod.val_add, pow_mod_eq_pow hζ, pow_add]

private theorem mul_geom_sum_range (ζ : ℂ) (m : ℕ) :
    (ζ - 1) * ∑ k ∈ Finset.range m, ζ ^ k = ζ ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

private theorem sum_zmod_val_eq_sum_range (f : ℕ → ℂ) :
    (∑ j : ZMod n, f j.val) = ∑ k ∈ Finset.range n, f k :=
  Finset.sum_bij (fun (j : ZMod n) _ ↦ j.val)
    (fun j _ ↦ Finset.mem_range.mpr j.val_lt)
    (fun _ _ _ _ h ↦ ZMod.val_injective n h)
    (fun k hk ↦ ⟨(k : ZMod n), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)⟩)
    (fun _ _ ↦ rfl)

private theorem inv_pow_zmod_sum_eq (hω : IsPrimitiveRoot ω n) (m : ZMod n) :
    ((n : ℂ)⁻¹) * (∑ j : ZMod n, (ω⁻¹) ^ (m * j).val) = if m = 0 then 1 else 0 := by
  have hinv_n : (ω⁻¹) ^ n = 1 := by rw [inv_pow, hω.pow_eq_one, inv_one]
  have hrew : (∑ j : ZMod n, (ω⁻¹) ^ (m * j).val) =
      ∑ k ∈ Finset.range n, ((ω⁻¹) ^ m.val) ^ k := by
    calc (∑ j : ZMod n, (ω⁻¹) ^ (m * j).val)
        = ∑ j : ZMod n, ((ω⁻¹) ^ m.val) ^ j.val :=
          Finset.sum_congr rfl fun j _ ↦ pow_zmod_val_mul hinv_n m j
      _ = ∑ k ∈ Finset.range n, ((ω⁻¹) ^ m.val) ^ k :=
          sum_zmod_val_eq_sum_range _
  rw [hrew]
  by_cases hm : m = 0
  · subst hm
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr NeZero.out
    simp [inv_mul_cancel₀ hn0]
  · simp only [hm, ↓reduceIte]
    let ζ : ℂ := (ω⁻¹) ^ m.val
    have hζn : ζ ^ n = 1 := by dsimp [ζ]; rw [← pow_mul, mul_comm, pow_mul, hinv_n, one_pow]
    have hζ1 : ζ ≠ 1 := by
      intro h1
      dsimp [ζ] at h1
      rw [inv_pow, inv_eq_one, hω.pow_eq_one_iff_dvd] at h1
      have hval0 : m.val = 0 := Nat.eq_zero_of_dvd_of_lt h1 m.val_lt
      exact hm ((ZMod.val_eq_zero m).mp hval0)
    have hmul0 : (ζ - 1) * ∑ k ∈ Finset.range n, ζ ^ k = 0 := by
      rw [mul_geom_sum_range, hζn, sub_self]
    have hsum0 : ∑ k ∈ Finset.range n, ζ ^ k = 0 :=
      (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hζ1)
    change ((n : ℂ)⁻¹) * ∑ k ∈ Finset.range n, ζ ^ k = 0
    rw [hsum0, mul_zero]

/-- Multiplying `cyclicIdem n ω i` by `g^k` scales it by the character value $\omega^{ik}$. -/
theorem single_mul_cyclicIdem (hω : IsPrimitiveRoot ω n) (k i : ZMod n) :
    MonoidAlgebra.single (Multiplicative.ofAdd k) (1 : ℂ) * cyclicIdem n ω i =
      (ω ^ (i * k).val) • cyclicIdem n ω i := by
  have hω0 : ω ≠ 0 := hω.ne_zero NeZero.out
  have hinv_n : (ω⁻¹) ^ n = 1 := by rw [inv_pow, hω.pow_eq_one, inv_one]
  rw [cyclicIdem_def, mul_smul_comm, smul_comm ((ω ^ (i * k).val))]
  refine congrArg (fun s : MonoidAlgebra ℂ (Multiplicative (ZMod n)) ↦ ((n : ℂ)⁻¹) • s) ?_
  rw [Finset.mul_sum, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.addLeft (k : ZMod n)) _ _ fun j ↦ ?_
  change MonoidAlgebra.single (Multiplicative.ofAdd k) 1 *
      ((ω⁻¹) ^ (i * j).val • MonoidAlgebra.single (Multiplicative.ofAdd j) 1) =
    ω ^ (i * k).val •
      ((ω⁻¹) ^ (i * (k + j)).val • MonoidAlgebra.single (Multiplicative.ofAdd (k + j)) 1)
  simp only [mul_smul_comm, MonoidAlgebra.single_mul_single, one_mul, ← ofAdd_add, smul_smul]
  refine congrArg (fun c : ℂ ↦ c • MonoidAlgebra.single (Multiplicative.ofAdd (k + j)) (1 : ℂ)) ?_
  have hpow := pow_zmod_val_add hinv_n (i * k) (i * j)
  have hring : i * k + i * j = i * (k + j) := by ring
  rw [hring] at hpow
  calc (ω⁻¹) ^ (i * j).val
      = (ω ^ (i * k).val * (ω⁻¹) ^ (i * k).val) * (ω⁻¹) ^ (i * j).val := by
          rw [← mul_pow, mul_inv_cancel₀ hω0, one_pow, one_mul]
    _ = ω ^ (i * k).val * ((ω⁻¹) ^ (i * k).val * (ω⁻¹) ^ (i * j).val) := by ring
    _ = ω ^ (i * k).val * (ω⁻¹) ^ (i * (k + j)).val := by rw [← hpow]

/-- Action of `groupActionHom` on `cyclicProj n ω i m`: `g^k` scales `e_i(x_m)` by
$\omega^{ik}$. -/
theorem groupActionHom_cyclicProj (hω : IsPrimitiveRoot ω n) (k i : ZMod n) (m : ℕ) :
    FreeAlgebra.groupActionHom ℂ ℕ (Multiplicative (ZMod n)) (Multiplicative.ofAdd k)
        (cyclicProj n ω i m) =
      (ω ^ (i * k).val) • cyclicProj n ω i m := by
  have h1 : FreeAlgebra.groupActionHom ℂ ℕ (Multiplicative (ZMod n)) (Multiplicative.ofAdd k)
      (cyclicProj n ω i m) =
      Algebra.groupAlgebraRep (FreeAlgebra.groupActionHom ℂ ℕ (Multiplicative (ZMod n)))
        (MonoidAlgebra.single (Multiplicative.ofAdd k) (1 : ℂ) * cyclicIdem n ω i)
        (FreeAlgebra.ι ℂ (m, 1)) := by
    rw [Algebra.groupAlgebraRep_mul_apply, Algebra.groupAlgebraRep_single_one, cyclicProj_def]
  rw [h1, single_mul_cyclicIdem hω, map_smul, LinearMap.smul_apply, cyclicProj_def]

private theorem pglConjHom_cyclicPGLAction_ofAdd_nat (hω : IsPrimitiveRoot ω n)
    (m : ℕ) (a b c : ℂ) :
    pglConjHom (cyclicPGLAction n ω hω (Multiplicative.ofAdd (m : ZMod n)))
        (Matrix.of ![![a, b], ![c, -a]]) =
      Matrix.of ![![a, (ω⁻¹) ^ m * b], ![ω ^ m * c, -a]] := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : Multiplicative.ofAdd (((m + 1 : ℕ) : ZMod n)) =
        Multiplicative.ofAdd (1 : ZMod n) * Multiplicative.ofAdd (m : ZMod n) := by
      rw [← ofAdd_add, Nat.cast_add, Nat.cast_one, add_comm]
    rw [hsplit, map_mul, map_mul, AlgEquiv.mul_apply, ih, pglConjHom_cyclicPGLAction_ofAdd_one]
    ext r s; fin_cases r <;> fin_cases s <;> simp [pow_succ', mul_assoc]

/-- Explicit conjugation formula for any element $j \in \mathbb{Z}_n$ on
$\mathfrak{sl}_2(\mathbb{C})$. -/
theorem pglConjHom_cyclicPGLAction_ofAdd (hω : IsPrimitiveRoot ω n) (j : ZMod n) (a b c : ℂ) :
    pglConjHom (cyclicPGLAction n ω hω (Multiplicative.ofAdd j))
        (Matrix.of ![![a, b], ![c, -a]]) =
      Matrix.of ![![a, (ω⁻¹) ^ j.val * b], ![ω ^ j.val * c, -a]] := by
  conv_lhs => rw [← ZMod.natCast_zmod_val j]
  exact pglConjHom_cyclicPGLAction_ofAdd_nat hω j.val a b c

/-- Exact matrix formula for the action of $e_i$ (`cyclicIdem n ω i`) on
$\mathfrak{sl}_2(\mathbb{C})$ (`main.tex`, lines 160–177): $e_0$, $e_1$, $e_{-1}$ extract the
diagonal, $(1,0)$, and $(0,1)$ components respectively, and $e_i$ vanishes when
$i \notin \{0, 1, -1\}$. -/
theorem groupAlgebraRep_cyclicIdem_sl2 (hω : IsPrimitiveRoot ω n) (i : ZMod n) (a b c : ℂ) :
    Algebra.groupAlgebraRep (pglConjHom.comp (cyclicPGLAction n ω hω)) (cyclicIdem n ω i)
        (Matrix.of ![![a, b], ![c, -a]]) =
      Matrix.of ![![if i = 0 then a else 0, if i = -1 then b else 0],
        ![if i = 1 then c else 0, if i = 0 then -a else 0]] := by
  have hω0 : ω ≠ 0 := hω.ne_zero NeZero.out
  have hinv_n : (ω⁻¹) ^ n = 1 := by rw [inv_pow, hω.pow_eq_one, inv_one]
  rw [cyclicIdem_def, map_smul, LinearMap.smul_apply, map_sum, LinearMap.sum_apply]
  have hterm : ∀ j : ZMod n,
      Algebra.groupAlgebraRep (pglConjHom.comp (cyclicPGLAction n ω hω))
        ((ω⁻¹) ^ (i * j).val • MonoidAlgebra.single (Multiplicative.ofAdd j) (1 : ℂ))
        (Matrix.of ![![a, b], ![c, -a]]) =
      Matrix.of
        ![![(ω⁻¹) ^ (i * j).val * a, (ω⁻¹) ^ ((i + 1) * j).val * b],
          ![(ω⁻¹) ^ ((i - 1) * j).val * c, -((ω⁻¹) ^ (i * j).val * a)]] := by
    intro j
    rw [map_smul, LinearMap.smul_apply, Algebra.groupAlgebraRep_single_one, MonoidHom.comp_apply,
      pglConjHom_cyclicPGLAction_ofAdd]
    have hb_coeff : (ω⁻¹) ^ (i * j).val * (ω⁻¹) ^ j.val = (ω⁻¹) ^ ((i + 1) * j).val := by
      have h1 := pow_zmod_val_add hinv_n (i * j) j
      have hring : i * j + j = (i + 1) * j := by ring
      rw [hring] at h1; exact h1.symm
    have hc_coeff : (ω⁻¹) ^ (i * j).val * ω ^ j.val = (ω⁻¹) ^ ((i - 1) * j).val := by
      have h1 := pow_zmod_val_add hinv_n ((i - 1) * j) j
      have hring : (i - 1) * j + j = i * j := by ring
      rw [hring] at h1
      calc (ω⁻¹) ^ (i * j).val * ω ^ j.val
          = ((ω⁻¹) ^ ((i - 1) * j).val * (ω⁻¹) ^ j.val) * ω ^ j.val := by rw [h1]
        _ = (ω⁻¹) ^ ((i - 1) * j).val * ((ω⁻¹ * ω) ^ j.val) := by rw [mul_assoc, mul_pow]
        _ = (ω⁻¹) ^ ((i - 1) * j).val := by rw [inv_mul_cancel₀ hω0, one_pow, mul_one]
    ext r s
    fin_cases r <;> fin_cases s
    · change (ω⁻¹) ^ (i * j).val * a = (ω⁻¹) ^ (i * j).val * a; rfl
    · change (ω⁻¹) ^ (i * j).val * ((ω⁻¹) ^ j.val * b) = (ω⁻¹) ^ ((i + 1) * j).val * b
      rw [← mul_assoc, hb_coeff]
    · change (ω⁻¹) ^ (i * j).val * (ω ^ j.val * c) = (ω⁻¹) ^ ((i - 1) * j).val * c
      rw [← mul_assoc, hc_coeff]
    · change (ω⁻¹) ^ (i * j).val * (-a) = -((ω⁻¹) ^ (i * j).val * a)
      rw [mul_neg]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
  have hs0 := inv_pow_zmod_sum_eq hω i
  have hs_p1 := inv_pow_zmod_sum_eq hω (i + 1)
  have hs_m1 := inv_pow_zmod_sum_eq hω (i - 1)
  have hp1_iff : i + 1 = 0 ↔ i = -1 := add_eq_zero_iff_eq_neg
  have hm1_iff : i - 1 = 0 ↔ i = 1 := sub_eq_zero
  ext r s
  fin_cases r <;> fin_cases s <;> simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  · change ((n : ℂ)⁻¹) * (∑ j : ZMod n, (ω⁻¹) ^ (i * j).val * a) = if i = 0 then a else 0
    rw [← Finset.sum_mul, ← mul_assoc, hs0]; split_ifs <;> ring
  · change ((n : ℂ)⁻¹) * (∑ j : ZMod n, (ω⁻¹) ^ ((i + 1) * j).val * b) = if i = -1 then b else 0
    rw [← Finset.sum_mul, ← mul_assoc, hs_p1]; simp only [hp1_iff]; split_ifs <;> ring
  · change ((n : ℂ)⁻¹) * (∑ j : ZMod n, (ω⁻¹) ^ ((i - 1) * j).val * c) = if i = 1 then c else 0
    rw [← Finset.sum_mul, ← mul_assoc, hs_m1]; simp only [hm1_iff]; split_ifs <;> ring
  · change ((n : ℂ)⁻¹) * (∑ j : ZMod n, -((ω⁻¹) ^ (i * j).val * a)) = if i = 0 then -a else 0
    rw [Finset.sum_neg_distrib, mul_neg, ← Finset.sum_mul, ← mul_assoc, hs0]; split_ifs <;> ring

/-- Evaluation of `cyclicProj n ω i k` under any $\mathfrak{sl}_2(\mathbb{C})$-valued substitution
`v : ℕ → Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem liftG_cyclicProj_eq (hω : IsPrimitiveRoot ω n)
    {v : ℕ → Matrix (Fin 2) (Fin 2) ℂ}
    (hv : ∀ k, v k ∈ LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) (i : ZMod n) (k : ℕ) :
    FreeAlgebra.liftG ℂ (pglConjHom.comp (cyclicPGLAction n ω hω)) v (cyclicProj n ω i k) =
      Matrix.of ![![if i = 0 then v k 0 0 else 0, if i = -1 then v k 0 1 else 0],
        ![if i = 1 then v k 1 0 else 0, if i = 0 then -v k 0 0 else 0]] := by
  have htr : v k 1 1 = -v k 0 0 := eq_neg_of_add_eq_zero_right (mem_sl2_iff.mp (hv k))
  have hmat : v k = Matrix.of ![![v k 0 0, v k 0 1], ![v k 1 0, -v k 0 0]] := by
    ext r s; fin_cases r <;> fin_cases s <;> simp [htr]
  rw [cyclicProj_def, FreeAlgebra.liftG_groupAlgebraRep, FreeAlgebra.liftG_ι, map_one,
    AlgEquiv.one_apply]
  conv_lhs => rw [hmat]
  exact groupAlgebraRep_cyclicIdem_sl2 hω i _ _ _

/-- **Soundness of the cyclic basis** (`\label{Lema6}`): for $n \ge 3$ and any primitive $n$-th
root of unity $\omega \in \mathbb{C}$, every polynomial in `cyclicBasis n ω` is a weak
$G$-identity of $(M_2(\mathbb{C}), \mathfrak{sl}_2(\mathbb{C}))$ under `cyclicPGLAction n ω hω`. -/
theorem cyclicBasis_subset_weakGTIdeal (hn : 3 ≤ n) (hω : IsPrimitiveRoot ω n) :
    cyclicBasis n ω ⊆
      (Algebra.weakGTIdeal ℂ ℕ (pglConjHom.comp (cyclicPGLAction n ω hω))
        (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) :
        Set (FreeAlgebra ℂ (ℕ × Multiplicative (ZMod n)))) := by
  obtain ⟨h10, hm10, h1m1⟩ := zmod_zero_one_neg_one_distinct (n := n) hn
  intro f hf
  rw [SetLike.mem_coe, Algebra.mem_weakGTIdeal_iff, Algebra.satisfiesWeakGPoly_def]
  intro v hv
  have hz : ∀ k, FreeAlgebra.liftG ℂ (pglConjHom.comp (cyclicPGLAction n ω hω)) v
      (cyclicProj n ω 0 k) = Matrix.of ![![v k 0 0, 0], ![0, -v k 0 0]] := fun k ↦ by
    simpa [h10.symm, hm10.symm] using liftG_cyclicProj_eq hω hv 0 k
  have hp : ∀ k, FreeAlgebra.liftG ℂ (pglConjHom.comp (cyclicPGLAction n ω hω)) v
      (cyclicProj n ω 1 k) = Matrix.of ![![0, 0], ![v k 1 0, 0]] := fun k ↦ by
    simpa [h10, h1m1] using liftG_cyclicProj_eq hω hv 1 k
  have hm : ∀ k, FreeAlgebra.liftG ℂ (pglConjHom.comp (cyclicPGLAction n ω hω)) v
      (cyclicProj n ω (-1) k) = Matrix.of ![![0, v k 0 1], ![0, 0]] := fun k ↦ by
    simpa [hm10, h1m1.symm] using liftG_cyclicProj_eq hω hv (-1) k
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have htr : v 0 1 1 = -v 0 0 0 := eq_neg_of_add_eq_zero_right (mem_sl2_iff.mp (hv 0))
    simp only [map_sub, map_add, hz, hp, hm, FreeAlgebra.liftG_ι, map_one, AlgEquiv.one_apply]
    ext r s; fin_cases r <;> fin_cases s <;> simp [htr]
  · simp only [map_mul, hp]; ext r s; fin_cases r <;> fin_cases s <;> simp
  · simp only [map_mul, hm]; ext r s; fin_cases r <;> fin_cases s <;> simp
  · simp only [map_sub, map_mul, hz]; ext r s; fin_cases r <;> fin_cases s <;> simp <;> ring
  · simp only [map_sub, map_mul, hp, hm]; ext r s; fin_cases r <;> fin_cases s <;> simp; ring
  · simp only [map_sub, map_mul, hp, hm]; ext r s; fin_cases r <;> fin_cases s <;> simp; ring
  · simp only [map_add, map_mul, hz, hp]; ext r s; fin_cases r <;> fin_cases s <;> simp; ring
  · simp only [map_add, map_mul, hz, hm]; ext r s; fin_cases r <;> fin_cases s <;> simp; ring

end CyclicIdemLemmas


end Papers.arxiv_2402_13986
