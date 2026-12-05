module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubhanshi Gupta, "On the restriction of
   some irreducible mod $p$ representations", arXiv:2405.20007,
   https://arxiv.org/abs/2405.20007. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Quotient.Basic
public import Papers.arxiv_2405_20007.SymmetricIrreducibility
public import TauCeti.RingTheory.SimpleModule.Socle

import Mathlib.Algebra.CharP.Two
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Projection
import Mathlib.RepresentationTheory.Subrepresentation
import PaperLib.RingTheory.Artinian.Semiartinian.Basic
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Subrepresentation

/-!
# Complete Structure of $V_1 \otimes V_1$ for $p = 2, q = 4$

Formalizes Section 3.1 (complete structure for $p = 2, q = 4$) of Shubhanshi Gupta,
*"On the restriction of some irreducible mod $p$ representations"* (`arXiv:2405.20007`):
`charTwoV₁TensorV₁`, `charTwoPolyV`, `piSymDetRepOneOneEquivCharTwo`, `charTwoW` ($\mathds{1} \oplus
\mathrm{std}$, Lemma 3.8), non-splitting `not_exists_retraction_charTwo`, socle
`socle_charTwo_eq`, and Loewy filtration `loewyNat_charTwo` (Proposition 3.9).
-/

public section

namespace Papers.arxiv_2405_20007

open Matrix
open scoped MonoidAlgebra TensorProduct

section RepresentationsAndPolynomialModel
/-- The $G_2 = \mathrm{GL}_2(\mathbb{F}_2)$-representation $V_1 \otimes V_1$ over `k`. -/
noncomputable def charTwoV₁TensorV₁ (k : Type) [CommRing k] [Algebra (ZMod 2) k] :
    Representation k (GL (Fin 2) (ZMod 2)) (Sym[k]^1 (Fin 2 → k) ⊗[k] Sym[k]^1 (Fin 2 → k)) :=
  Representation.tprod ((symDetRep k 1 0).comp (resGLHom 2 k))
    ((symDetRep k 1 0).comp (resGLHom 2 k))

/-- Polynomial realization of $V_1 \otimes V_1$ as a $G_2$-representation. -/
noncomputable def charTwoPolyV (k : Type) [CommRing k] [Algebra (ZMod 2) k] :
    Representation k (GL (Fin 2) (ZMod 2)) (↥(MvPolynomial.homogeneousSubmodule (Fin 2) k 1)
      ⊗[k] ↥(MvPolynomial.homogeneousSubmodule (Fin 2) k 1)) :=
  Representation.tprod ((polySymDetRep k 1 0).comp (resGLHom 2 k))
    ((polySymDetRep k 1 0).comp (resGLHom 2 k))

@[simp]
theorem charTwoPolyV_apply_tmul (k : Type) [CommRing k] [Algebra (ZMod 2) k]
    (g : GL (Fin 2) (ZMod 2)) (u v : ↥(MvPolynomial.homogeneousSubmodule (Fin 2) k 1)) :
    charTwoPolyV k g (u ⊗ₜ[k] v) = (polySymDetRep k 1 0 (resGLHom 2 k g) u) ⊗ₜ[k]
      (polySymDetRep k 1 0 (resGLHom 2 k g) v) := by
  rw [charTwoPolyV, Representation.tprod_apply, TensorProduct.map_tmul]; rfl

/-- Equivariant isomorphism between `charTwoV₁TensorV₁ k` and `charTwoPolyV k`. -/
noncomputable def charTwoV₁TensorV₁EquivPoly (k : Type) [CommRing k] [Algebra (ZMod 2) k] :
    (charTwoV₁TensorV₁ k).Equiv (charTwoPolyV k) :=
  Representation.Equiv.tprod ((symDetEquivPoly k 1 0).res (resGLHom 2 k))
    ((symDetEquivPoly k 1 0).res (resGLHom 2 k))

/-- Identification of $V_{(1,1)}|_{G_2}$ over $\mathbb{F}_q$ with `charTwoV₁TensorV₁ k`. -/
noncomputable def piSymDetRepOneOneEquivCharTwo (Fq k : Type) [Field Fq] [CharP Fq 2]
    [Algebra (ZMod 2) Fq] [Field k] [Algebra (ZMod 2) k] [Algebra Fq k]
    [IsScalarTower (ZMod 2) Fq k] :
    Representation.Equiv ((piSymDetRep Fq k 2 ![1, 1] 0).comp (resGLHom 2 Fq))
      (charTwoV₁TensorV₁ k) := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have heq : Representation.charTwist ((detPowChar k 0).comp (resGLHom 2 k))
      (Representation.tprod ((TauCeti.symPowerRep k 2 1).comp (resGLHom 2 k))
        ((TauCeti.symPowerRep k 2 1).comp (resGLHom 2 k))) = charTwoV₁TensorV₁ k := by
    rw [detPowChar_zero, MonoidHom.one_comp, Representation.charTwist_one,
      ← symDetRep_zero k 1, charTwoV₁TensorV₁]
  exact heq ▸ resPiSymDetRepFinTwoEquiv Fq k 2 1 1 0

/-- Standard basis vector $X \in \mathrm{Homog}_1(k[X, Y])$. -/
noncomputable abbrev charTwoX (k : Type*) [CommRing k] :
    ↥(MvPolynomial.homogeneousSubmodule (Fin 2) k 1) := polyMonomial k 1 0

/-- Standard basis vector $Y \in \mathrm{Homog}_1(k[X, Y])$. -/
noncomputable abbrev charTwoY (k : Type*) [CommRing k] :
    ↥(MvPolynomial.homogeneousSubmodule (Fin 2) k 1) := polyMonomial k 1 1

/-- Trivial generator $X \otimes Y - Y \otimes X \in V_1 \otimes V_1$. -/
noncomputable def charTwoETriv (k : Type*) [CommRing k] :
    ↥(MvPolynomial.homogeneousSubmodule (Fin 2) k 1) ⊗[k]
      ↥(MvPolynomial.homogeneousSubmodule (Fin 2) k 1) :=
  charTwoX k ⊗ₜ[k] charTwoY k - charTwoY k ⊗ₜ[k] charTwoX k

/-- First standard generator $X \otimes X + (X \otimes Y - Y \otimes X) \in V_1 \otimes V_1$. -/
noncomputable def charTwoEStd₀ (k : Type*) [CommRing k] :
    ↥(MvPolynomial.homogeneousSubmodule (Fin 2) k 1) ⊗[k]
      ↥(MvPolynomial.homogeneousSubmodule (Fin 2) k 1) :=
  charTwoX k ⊗ₜ[k] charTwoX k + charTwoETriv k

/-- Second standard generator $Y \otimes Y + (X \otimes Y - Y \otimes X) \in V_1 \otimes V_1$. -/
noncomputable def charTwoEStd₁ (k : Type*) [CommRing k] :
    ↥(MvPolynomial.homogeneousSubmodule (Fin 2) k 1) ⊗[k]
      ↥(MvPolynomial.homogeneousSubmodule (Fin 2) k 1) :=
  charTwoY k ⊗ₜ[k] charTwoY k + charTwoETriv k

/-- Linear independence of $\{e_{\mathrm{triv}}, e_{\mathrm{std},0}, e_{\mathrm{std},1},
X \otimes Y\}$. -/
theorem charTwo_poly_four_linearIndependent (k : Type) [Field k] :
    LinearIndependent k ![charTwoETriv k, charTwoEStd₀ k, charTwoEStd₁ k,
      charTwoX k ⊗ₜ[k] charTwoY k] := by
  let b1 := polyMonomialBasis k 1
  have hb0 : b1 0 = charTwoX k := polyMonomialBasis_apply k 1 0
  have hb1 : b1 1 = charTwoY k := polyMonomialBasis_apply k 1 1
  have heval (i j p₀ p₁ : Fin 2) : (b1.tensorProduct b1).repr (b1 i ⊗ₜ[k] b1 j) (p₀, p₁) =
      if i = p₀ ∧ j = p₁ then 1 else 0 := by
    rw [← Module.Basis.tensorProduct_apply, Module.Basis.repr_self, Finsupp.single_apply]
    simp only [Prod.mk.injEq]
  rw [Fintype.linearIndependent_iff]; intro c hc
  have h (p₀ p₁ : Fin 2) := congrArg (fun x ↦ (b1.tensorProduct b1).repr x (p₀, p₁)) hc
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    charTwoEStd₀, charTwoEStd₁, charTwoETriv, ← hb0, ← hb1, map_add, map_sub, map_smul, map_zero,
    Finsupp.coe_add, Finsupp.coe_sub, Finsupp.coe_smul, Finsupp.zero_apply, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, heval] at h
  have h00 := h 0 0; have h11 := h 1 1; have h10 := h 1 0; have h01 := h 0 1
  simp only [Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte, mul_one,
    mul_zero, add_zero, zero_add, sub_zero, zero_sub] at h00 h11 h10 h01
  rw [h00, h11] at h10 h01; simp only [neg_zero, add_zero, mul_neg, mul_one, neg_eq_zero] at h10
  rw [h10] at h01; simp only [zero_add] at h01; intro i; fin_cases i <;> assumption

/-- Linear independence of $\{e_{\mathrm{triv}}, e_{\mathrm{std},0}, e_{\mathrm{std},1}\}$. -/
theorem charTwo_poly_three_linearIndependent (k : Type) [Field k] :
    LinearIndependent k ![charTwoETriv k, charTwoEStd₀ k, charTwoEStd₁ k] := by
  convert (charTwo_poly_four_linearIndependent k).comp Fin.castSucc (Fin.castSucc_injective 3)
  ext i; fin_cases i <;> rfl

private lemma charTwo_poly_std_linearIndependent (k : Type) [Field k] :
    LinearIndependent k ![charTwoEStd₀ k, charTwoEStd₁ k] := by
  convert (charTwo_poly_three_linearIndependent k).comp Fin.succ (Fin.succ_injective _)
  ext i; fin_cases i <;> rfl
end RepresentationsAndPolynomialModel

section GL2F2IdentitiesAndAction
private def swapGLZMod2 : GL (Fin 2) (ZMod 2) :=
  let M : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun i j ↦ if i = j then 0 else 1
  have hM : M * M = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_two]
  ⟨M, M, hM, hM⟩

private lemma gl2ZMod2_det_eq_one (g : GL (Fin 2) (ZMod 2)) :
    (g : Matrix (Fin 2) (Fin 2) (ZMod 2)).det = 1 := by
  rw [← Matrix.GeneralLinearGroup.val_det_apply, Subsingleton.elim g.det 1, Units.val_one]

/-- Column identity in $\mathrm{GL}_2(\mathbb{F}_2)$: $ac + 1 = a + c$ and $bd + 1 = b + d$. -/
theorem gl2ZMod2_col_identities (g : GL (Fin 2) (ZMod 2)) :
    let M : Matrix (Fin 2) (Fin 2) (ZMod 2) := g
    M 0 0 * M 1 0 + 1 = M 0 0 + M 1 0 ∧ M 0 1 * M 1 1 + 1 = M 0 1 + M 1 1 := by
  intro M; have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    rw [← Matrix.det_fin_two M]; exact gl2ZMod2_det_eq_one g
  have hcol : ∀ x y : ZMod 2, ¬ (x = 0 ∧ y = 0) → x * y + 1 = x + y := by decide
  exact ⟨hcol _ _ fun ⟨h0, h1⟩ ↦ by simp [h0, h1] at hdet,
    hcol _ _ fun ⟨h0, h1⟩ ↦ by simp [h0, h1] at hdet⟩

private lemma algebraMap_zmod2_sq (k : Type) [CommRing k] [Algebra (ZMod 2) k] (x : ZMod 2) :
    algebraMap (ZMod 2) k x * algebraMap (ZMod 2) k x = algebraMap (ZMod 2) k x := by
  rw [← map_mul]; rcases (by decide : ∀ y : ZMod 2, y = 0 ∨ y = 1) x with rfl | rfl <;> simp

private lemma polySymDetRep_charTwo_monomial (k : Type) [CommRing k] [Algebra (ZMod 2) k]
    (g : GL (Fin 2) (ZMod 2)) (j : Fin 2) :
    polySymDetRep k 1 0 (resGLHom 2 k g) (polyMonomial k 1 j) =
      algebraMap (ZMod 2) k ((g : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 j) • charTwoX k +
        algebraMap (ZMod 2) k ((g : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 j) • charTwoY k := by
  apply Subtype.ext
  rw [coe_polySymDetRep_apply, detPowChar_zero, MonoidHom.one_apply, Units.val_one, one_smul]
  fin_cases j <;> simp [coe_polyMonomial, polyActionAlgHom_X, Fin.sum_univ_two, resGLHom_apply,
    Matrix.GeneralLinearGroup.map_apply]

/-- The element $X \otimes Y - Y \otimes X$ is fixed by all $g \in \mathrm{GL}_2(\mathbb{F}_2)$. -/
theorem charTwoPolyV_apply_eTriv (k : Type) [CommRing k] [Algebra (ZMod 2) k]
    (g : GL (Fin 2) (ZMod 2)) : charTwoPolyV k g (charTwoETriv k) = charTwoETriv k := by
  let M : Matrix (Fin 2) (Fin 2) (ZMod 2) := g; let f := algebraMap (ZMod 2) k
  have hdet : f (M 0 0) * f (M 1 1) - f (M 0 1) * f (M 1 0) = 1 := by
    have hz := gl2ZMod2_det_eq_one g; rw [Matrix.det_fin_two] at hz
    simpa only [map_sub, map_mul, map_one] using congrArg f hz
  rw [charTwoETriv, map_sub, charTwoPolyV_apply_tmul, charTwoPolyV_apply_tmul,
    polySymDetRep_charTwo_monomial, polySymDetRep_charTwo_monomial]
  calc (f (M 0 0) • charTwoX k + f (M 1 0) • charTwoY k) ⊗ₜ[k]
          (f (M 0 1) • charTwoX k + f (M 1 1) • charTwoY k) -
        (f (M 0 1) • charTwoX k + f (M 1 1) • charTwoY k) ⊗ₜ[k]
          (f (M 0 0) • charTwoX k + f (M 1 0) • charTwoY k)
      = (f (M 0 0) * f (M 1 1) - f (M 0 1) * f (M 1 0)) • charTwoETriv k := by
        simp only [charTwoETriv, TensorProduct.add_tmul, TensorProduct.tmul_add,
          TensorProduct.smul_tmul_smul, sub_smul, smul_sub, mul_comm (f (M 0 1)) (f (M 0 0)),
          mul_comm (f (M 1 1)) (f (M 1 0)), mul_comm (f (M 1 0)) (f (M 0 1)),
          mul_comm (f (M 1 1)) (f (M 0 0))]; abel
    _ = charTwoETriv k := by rw [hdet, one_smul]

private lemma charTwoPolyV_diag_plus_eTriv (k : Type) [Field k] [CharP k 2] [Algebra (ZMod 2) k]
    {u₀ v₀ : ZMod 2} (huv : u₀ * v₀ + 1 = u₀ + v₀) :
    let u := algebraMap (ZMod 2) k u₀; let v := algebraMap (ZMod 2) k v₀
    (u • charTwoX k + v • charTwoY k) ⊗ₜ[k] (u • charTwoX k + v • charTwoY k) + charTwoETriv k =
      u • charTwoEStd₀ k + v • charTwoEStd₁ k := by
  intro u v; have hu2 : u * u = u := algebraMap_zmod2_sq k u₀
  have hv2 : v * v = v := algebraMap_zmod2_sq k v₀
  have huvk : u * v + 1 = u + v := by
    simpa only [map_add, map_mul, map_one] using congrArg (algebraMap (ZMod 2) k) huv
  have hxy : charTwoX k ⊗ₜ[k] charTwoY k + charTwoY k ⊗ₜ[k] charTwoX k = charTwoETriv k := by
    rw [charTwoETriv, sub_eq_add_neg, ← neg_one_smul k, CharTwo.neg_eq (1 : k), one_smul]
  have h1 : (u • charTwoX k + v • charTwoY k) ⊗ₜ[k] (u • charTwoX k + v • charTwoY k) +
      charTwoETriv k = u • (charTwoX k ⊗ₜ[k] charTwoX k) + v • (charTwoY k ⊗ₜ[k] charTwoY k) +
        ((u * v) • charTwoETriv k + (1 : k) • charTwoETriv k) := by
    simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.smul_tmul_smul, hu2,
      hv2, mul_comm v u]; rw [← hxy, smul_add, one_smul]; abel
  rw [h1, ← add_smul, huvk, add_smul]; simp only [charTwoEStd₀, charTwoEStd₁, smul_add]; abel

/-- Action of $g \in \mathrm{GL}_2(\mathbb{F}_2)$ on $e_{\mathrm{std}, 0}$ and
$e_{\mathrm{std}, 1}$. -/
theorem charTwoPolyV_apply_eStd₀ (k : Type) [Field k] [CharP k 2] [Algebra (ZMod 2) k]
    (g : GL (Fin 2) (ZMod 2)) : charTwoPolyV k g (charTwoEStd₀ k) =
      algebraMap (ZMod 2) k ((g : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 0) • charTwoEStd₀ k +
        algebraMap (ZMod 2) k ((g : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 0) • charTwoEStd₁ k := by
  rw [charTwoEStd₀, map_add, charTwoPolyV_apply_tmul, polySymDetRep_charTwo_monomial,
    charTwoPolyV_apply_eTriv]; exact charTwoPolyV_diag_plus_eTriv k (gl2ZMod2_col_identities g).1

theorem charTwoPolyV_apply_eStd₁ (k : Type) [Field k] [CharP k 2] [Algebra (ZMod 2) k]
    (g : GL (Fin 2) (ZMod 2)) : charTwoPolyV k g (charTwoEStd₁ k) =
      algebraMap (ZMod 2) k ((g : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 1) • charTwoEStd₀ k +
        algebraMap (ZMod 2) k ((g : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 1) • charTwoEStd₁ k := by
  rw [charTwoEStd₁, map_add, charTwoPolyV_apply_tmul, polySymDetRep_charTwo_monomial,
    charTwoPolyV_apply_eTriv]; exact charTwoPolyV_diag_plus_eTriv k (gl2ZMod2_col_identities g).2
end GL2F2IdentitiesAndAction

section SubrepresentationsLemma
private def pullbackSubrep {R G V W : Type*} [CommRing R] [Monoid G] [AddCommGroup V]
    [Module R V] [AddCommGroup W] [Module R W] {ρ : Representation R G V}
    {σ : Representation R G W} (e : ρ.Equiv σ) (S : Subrepresentation σ) :
    Subrepresentation ρ where
  toSubmodule := S.toSubmodule.comap e.toLinearMap
  apply_mem_toSubmodule g v hv := by
    have hi : e (ρ g v) = σ g (e v) :=
      Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g v
    change e (ρ g v) ∈ S.toSubmodule; rw [hi]; exact S.apply_mem_toSubmodule g hv

private noncomputable def pullbackSubrepEquiv {R G V W : Type*} [CommRing R] [Monoid G]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] {ρ : Representation R G V}
    {σ : Representation R G W} (e : ρ.Equiv σ) (S : Subrepresentation σ) :
    (pullbackSubrep e S).toRepresentation.Equiv S.toRepresentation :=
  Representation.Equiv.mk
    { toFun := fun v ↦ ⟨e v.1, v.2⟩
      invFun := fun w ↦ ⟨e.symm w.1, by
        change e (e.symm w.1) ∈ S.toSubmodule; rw [e.apply_symm_apply]; exact w.2⟩
      left_inv := fun v ↦ Subtype.ext (e.symm_apply_apply v.1)
      right_inv := fun w ↦ Subtype.ext (e.apply_symm_apply w.1)
      map_add' := fun u v ↦ Subtype.ext (map_add e u.1 v.1)
      map_smul' := fun r v ↦ Subtype.ext (map_smul e r v.1) }
    fun g ↦ LinearMap.ext fun v ↦ Subtype.ext <|
      Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g v.1

private lemma pullbackSubrep_sup {R G V W : Type*} [CommRing R] [Monoid G] [AddCommGroup V]
    [Module R V] [AddCommGroup W] [Module R W] {ρ : Representation R G V}
    {σ : Representation R G W} (e : ρ.Equiv σ) (S₁ S₂ : Subrepresentation σ) :
    pullbackSubrep e (S₁ ⊔ S₂) = pullbackSubrep e S₁ ⊔ pullbackSubrep e S₂ := by
  apply Subrepresentation.toSubmodule_injective; ext x
  simp only [pullbackSubrep, Subrepresentation.toSubmodule_sup, Submodule.mem_comap,
    Submodule.mem_sup, Representation.Equiv.coe_toLinearMap]
  exact ⟨fun ⟨a, ha, b, hb, hab⟩ ↦ ⟨e.symm a, by rwa [e.apply_symm_apply], e.symm b,
      by rwa [e.apply_symm_apply], e.injective <| by
        change e (e.symm a + e.symm b) = e x
        rw [map_add, e.apply_symm_apply, e.apply_symm_apply, hab]⟩,
    fun ⟨a, ha, b, hb, hx⟩ ↦ ⟨e a, ha, e b, hb, by rw [← map_add, hx]⟩⟩

/-- The $1$-dimensional trivial subrepresentation $\mathds{1}$ inside `charTwoPolyV k`. -/
noncomputable def charTwoPolyTrivSubrep (k : Type) [CommRing k] [Algebra (ZMod 2) k] :
    Subrepresentation (charTwoPolyV k) where
  toSubmodule := Submodule.span k {charTwoETriv k}
  apply_mem_toSubmodule g v hv := by
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [map_smul, charTwoPolyV_apply_eTriv]
    exact Submodule.smul_mem _ r (Submodule.subset_span rfl)

/-- Equivalence between `charTwoPolyTrivSubrep k` and `Representation.trivial k G₂ k`. -/
noncomputable def charTwoPolyTrivSubrepEquivTrivial (k : Type) [Field k] [Algebra (ZMod 2) k] :
    (charTwoPolyTrivSubrep k).toRepresentation.Equiv
      (Representation.trivial k (GL (Fin 2) (ZMod 2)) k) :=
  (Representation.Equiv.mk (LinearEquiv.toSpanNonzeroSingleton k _ (charTwoETriv k)
    (by simpa only [Matrix.cons_val_zero]
      using (charTwo_poly_three_linearIndependent k).ne_zero 0))
    fun g ↦ LinearMap.ext fun r ↦ Subtype.ext <| by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Representation.trivial_apply]
      change r • charTwoETriv k = charTwoPolyV k g (r • charTwoETriv k)
      rw [map_smul, charTwoPolyV_apply_eTriv]).symm

/-- Equivalence between `charTwoPolyTrivSubrep k` and `(symDetRep k 0 0).comp (resGLHom 2 k)`. -/
noncomputable def charTwoPolyTrivSubrepEquiv (k : Type) [Field k] [Algebra (ZMod 2) k] :
    Representation.Equiv (charTwoPolyTrivSubrep k).toRepresentation
      ((symDetRep k 0 0).comp (resGLHom 2 k)) := by
  let b0 := polyMonomialBasis k 0
  let f : k ≃ₗ[k] ↥(MvPolynomial.homogeneousSubmodule (Fin 2) k 0) :=
    { toFun := (· • b0 0), invFun := (b0.repr · 0)
      left_inv := fun r ↦ by dsimp only; rw [map_smul, b0.repr_self, Finsupp.smul_single,
        smul_eq_mul, mul_one, Finsupp.single_eq_same]
      right_inv := fun P ↦ by conv_rhs => rw [← b0.sum_repr P, Fin.sum_univ_one]; rfl
      map_add' := fun _ _ ↦ add_smul _ _ _, map_smul' := fun _ _ ↦ (smul_smul _ _ _).symm }
  let e : Representation.Equiv (Representation.trivial k (GL (Fin 2) (ZMod 2)) k)
      ((polySymDetRep k 0 0).comp (resGLHom 2 k)) :=
    Representation.Equiv.mk f fun g ↦ LinearMap.ext fun r ↦ Subtype.ext <| by
      simp only [LinearMap.comp_apply, Representation.trivial_apply, LinearEquiv.coe_coe,
        MonoidHom.comp_apply, coe_polySymDetRep_apply, detPowChar_zero, MonoidHom.one_apply,
        Units.val_one, one_smul]
      rw [show (f r : MvPolynomial (Fin 2) k) = algebraMap k _ r by
        simp [f, b0, polyMonomialBasis_apply, coe_polyMonomial, Algebra.smul_def], AlgHom.commutes]
  exact (charTwoPolyTrivSubrepEquivTrivial k).trans
    (e.trans ((symDetEquivPoly k 0 0).res (resGLHom 2 k)).symm)

/-- The $1$-dimensional trivial subrepresentation $\mathds{1}$ inside `charTwoV₁TensorV₁ k`. -/
noncomputable def charTwoTrivSubrep (k : Type) [CommRing k] [Algebra (ZMod 2) k] :
    Subrepresentation (charTwoV₁TensorV₁ k) :=
  pullbackSubrep (charTwoV₁TensorV₁EquivPoly k) (charTwoPolyTrivSubrep k)

section CharTwoSubreps
variable (k : Type) [Field k] [CharP k 2] [Algebra (ZMod 2) k]

/-- The $2$-dimensional standard subrepresentation $\mathrm{std}$ inside `charTwoPolyV k`. -/
noncomputable def charTwoPolyStdSubrep : Subrepresentation (charTwoPolyV k) where
  toSubmodule := Submodule.span k {charTwoEStd₀ k, charTwoEStd₁ k}
  apply_mem_toSubmodule g v hv := by
    have hadd (a b : k) : a • charTwoEStd₀ k + b • charTwoEStd₁ k ∈
        Submodule.span k {charTwoEStd₀ k, charTwoEStd₁ k} :=
      Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
    refine Submodule.span_induction (fun x hx ↦ ?_) (by simp)
      (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
      (fun r _ _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ r hx) hv
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · rw [charTwoPolyV_apply_eStd₀]; exact hadd _ _
    · rw [Set.mem_singleton_iff.mp hx, charTwoPolyV_apply_eStd₁]; exact hadd _ _

/-- The $3$-dimensional subrepresentation $W_{\mathrm{poly}} = \mathds{1} \sqcup \mathrm{std}$. -/
noncomputable def charTwoPolyW : Subrepresentation (charTwoPolyV k) :=
  charTwoPolyTrivSubrep k ⊔ charTwoPolyStdSubrep k

/-- Equivalence between `charTwoPolyStdSubrep k` and `(symDetRep k 1 0).comp (resGLHom 2 k)`. -/
noncomputable def charTwoPolyStdSubrepEquiv :
    Representation.Equiv (charTwoPolyStdSubrep k).toRepresentation
      ((symDetRep k 1 0).comp (resGLHom 2 k)) := by
  let b1 := polyMonomialBasis k 1
  let v : Fin 2 → (charTwoPolyStdSubrep k).toSubmodule :=
    ![⟨charTwoEStd₀ k, Submodule.subset_span (Set.mem_insert _ _)⟩,
      ⟨charTwoEStd₁ k, Submodule.subset_span (Set.mem_insert_of_mem _ rfl)⟩]
  let φ := b1.constr k v
  have hφ0 : (φ (b1 0)).1 = charTwoEStd₀ k := by simp [φ, v]
  have hφ1 : (φ (b1 1)).1 = charTwoEStd₁ k := by simp [φ, v]
  have hbij : Function.Bijective φ := by
    refine ⟨(injective_iff_map_eq_zero _).mpr fun P hP ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
    · have hv0 : ∑ i : Fin 2, b1.repr P i • ![charTwoEStd₀ k, charTwoEStd₁ k] i = 0 := by
        have h := congrArg Subtype.val hP
        simp only [φ, Module.Basis.constr_apply_fintype, Module.Basis.equivFun_apply,
          Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero] at h
        exact (Finset.sum_congr rfl fun i _ ↦ by fin_cases i <;> rfl).trans h
      have hc := Fintype.linearIndependent_iff.mp (charTwo_poly_std_linearIndependent k) _ hv0
      rw [← b1.sum_repr P]; exact Finset.sum_eq_zero fun i _ ↦ by
        change b1.repr P i • b1 i = 0; rw [hc i, zero_smul]
    · obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hw
      exact ⟨a • b1 0 + b • b1 1, Subtype.ext <| by simp [hφ0, hφ1]⟩
  let ePoly : Representation.Equiv ((polySymDetRep k 1 0).comp (resGLHom 2 k))
      (charTwoPolyStdSubrep k).toRepresentation :=
    Representation.Equiv.mk (LinearEquiv.ofBijective φ hbij) fun g ↦ b1.ext fun j ↦
      Subtype.ext <| by
        have hb0 : charTwoX k = b1 0 := (polyMonomialBasis_apply k 1 0).symm
        have hb1 : charTwoY k = b1 1 := (polyMonomialBasis_apply k 1 1).symm
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.ofBijective_apply,
          MonoidHom.comp_apply]
        change (φ (polySymDetRep k 1 0 (resGLHom 2 k g) (b1 j))).1 = charTwoPolyV k g (φ (b1 j)).1
        rw [polyMonomialBasis_apply, polySymDetRep_charTwo_monomial, hb0, hb1, map_add, map_smul,
          map_smul, Submodule.coe_add, SetLike.val_smul, SetLike.val_smul, hφ0, hφ1,
          ← polyMonomialBasis_apply]
        rcases (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) j with rfl | rfl
        · rw [hφ0, charTwoPolyV_apply_eStd₀]
        · rw [hφ1, charTwoPolyV_apply_eStd₁]
  exact ePoly.symm.trans ((symDetEquivPoly k 1 0).res (resGLHom 2 k)).symm

/-- Disjointness of `charTwoPolyTrivSubrep k` and `charTwoPolyStdSubrep k`. -/
theorem disjoint_charTwoPolyTriv_std :
    Disjoint (charTwoPolyTrivSubrep k).toSubmodule (charTwoPolyStdSubrep k).toSubmodule := by
  rw [Submodule.disjoint_def]; intro x hxT hxS
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hxT
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hxS
  have hsum : ∑ i : Fin 3, ![r, -a, -b] i • ![charTwoETriv k, charTwoEStd₀ k, charTwoEStd₁ k] i =
      0 := by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      neg_smul]; rw [← sub_eq_zero.mpr hab.symm]; abel
  have hr : r = 0 := (Fintype.linearIndependent_iff.mp (charTwo_poly_three_linearIndependent k))
    ![r, -a, -b] hsum 0
  rw [hr, zero_smul]

/-- Dimension of `charTwoPolyW k` is `3`. -/
theorem finrank_charTwoPolyW : Module.finrank k (charTwoPolyW k).toSubmodule = 3 := by
  have hspan : (charTwoPolyW k).toSubmodule =
      Submodule.span k (Set.range ![charTwoETriv k, charTwoEStd₀ k, charTwoEStd₁ k]) := by
    rw [charTwoPolyW, Subrepresentation.toSubmodule_sup]; change Submodule.span k {charTwoETriv k}
      ⊔ Submodule.span k {charTwoEStd₀ k, charTwoEStd₁ k} = _
    rw [← Submodule.span_union]; congr 1; ext z
    refine ⟨fun hz ↦ ?_, fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [← hi]⟩
    rcases hz with rfl | rfl | rfl; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  rw [hspan, finrank_span_eq_card (charTwo_poly_three_linearIndependent k), Fintype.card_fin]

/-- Standard subrepresentation $\mathrm{std}$ inside `charTwoV₁TensorV₁ k`. -/
noncomputable def charTwoStdSubrep : Subrepresentation (charTwoV₁TensorV₁ k) :=
  pullbackSubrep (charTwoV₁TensorV₁EquivPoly k) (charTwoPolyStdSubrep k)

/-- The $3$-dimensional socle subrepresentation $W = \mathds{1} \sqcup \mathrm{std}$ inside
`charTwoV₁TensorV₁ k`. -/
noncomputable def charTwoW : Subrepresentation (charTwoV₁TensorV₁ k) :=
  charTwoTrivSubrep k ⊔ charTwoStdSubrep k

private lemma charTwoW_eq_pullback :
    charTwoW k = pullbackSubrep (charTwoV₁TensorV₁EquivPoly k) (charTwoPolyW k) := by
  rw [charTwoW, charTwoTrivSubrep, charTwoStdSubrep, charTwoPolyW, pullbackSubrep_sup]

/-- Disjointness of `charTwoTrivSubrep k` and `charTwoStdSubrep k`. -/
theorem disjoint_charTwoTrivSubrep_charTwoStdSubrep :
    Disjoint (charTwoTrivSubrep k).toSubmodule (charTwoStdSubrep k).toSubmodule := by
  rw [Submodule.disjoint_def]; intro x hx₁ hx₂
  exact (charTwoV₁TensorV₁EquivPoly k).injective (map_zero (charTwoV₁TensorV₁EquivPoly k) ▸
    (Submodule.disjoint_def.mp (disjoint_charTwoPolyTriv_std k)) _ hx₁ hx₂)

/-- Dimension of `charTwoW k` is `3`. -/
theorem finrank_charTwoW : Module.finrank k (charTwoW k).toSubmodule = 3 := by
  rw [charTwoW_eq_pullback, (pullbackSubrepEquiv (charTwoV₁TensorV₁EquivPoly k)
    (charTwoPolyW k)).toLinearEquiv.finrank_eq, finrank_charTwoPolyW k]

/-- Direct-sum identification of `charTwoW k` with $\mathds{1} \oplus \mathrm{std}$. -/
theorem subrepSum_equiv_trivialProdStd_charTwo :
    Nonempty (Representation.Equiv (charTwoW k).toRepresentation
      (Representation.prod ((symDetRep k 0 0).comp (resGLHom 2 k))
        ((symDetRep k 1 0).comp (resGLHom 2 k)))) := by
  let φ : (charTwoPolyTrivSubrep k).toSubmodule × (charTwoPolyStdSubrep k).toSubmodule →ₗ[k]
      (charTwoPolyW k).toSubmodule :=
    { toFun := fun p ↦ ⟨p.1.1 + p.2.1, Submodule.add_mem _ (Submodule.mem_sup_left p.1.2)
        (Submodule.mem_sup_right p.2.2)⟩
      map_add' := fun _ _ ↦ Subtype.ext (add_add_add_comm _ _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (smul_add _ _ _).symm }
  have hbij : Function.Bijective φ := by
    refine ⟨fun p q hp ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
    · have hdiff : p.1.1 - q.1.1 = q.2.1 - p.2.1 := sub_eq_sub_iff_add_eq_add.mpr
        (by rw [add_comm q.2.1 q.1.1]; exact congrArg Subtype.val hp)
      have h0 : p.1.1 - q.1.1 = 0 := (Submodule.disjoint_def.mp
        (disjoint_charTwoPolyTriv_std k)) _ (Submodule.sub_mem _ p.1.2 q.1.2)
        (by rw [hdiff]; exact Submodule.sub_mem _ q.2.2 p.2.2)
      exact Prod.ext (Subtype.ext (sub_eq_zero.mp h0))
        (Subtype.ext (sub_eq_zero.mp (hdiff.symm.trans h0)).symm)
    · obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hw
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), Subtype.ext hab⟩
  let eSum : (Representation.prod (charTwoPolyTrivSubrep k).toRepresentation
      (charTwoPolyStdSubrep k).toRepresentation).Equiv (charTwoPolyW k).toRepresentation :=
    Representation.Equiv.mk (LinearEquiv.ofBijective φ hbij) fun g ↦ LinearMap.ext fun p ↦
      Subtype.ext <| by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.ofBijective_apply,
          Representation.prod_apply_apply]; exact (map_add (charTwoPolyV k g) p.1.1 p.2.1).symm
  let eProd : (Representation.prod (charTwoPolyTrivSubrep k).toRepresentation
      (charTwoPolyStdSubrep k).toRepresentation).Equiv
      (Representation.prod ((symDetRep k 0 0).comp (resGLHom 2 k))
        ((symDetRep k 1 0).comp (resGLHom 2 k))) :=
    Representation.Equiv.mk ((charTwoPolyTrivSubrepEquiv k).toLinearEquiv.prodCongr
      (charTwoPolyStdSubrepEquiv k).toLinearEquiv) fun g ↦ LinearMap.ext fun ⟨u, v⟩ ↦ Prod.ext
        (Representation.IntertwiningMap.isIntertwining _ _
          (charTwoPolyTrivSubrepEquiv k).toIntertwiningMap g u)
        (Representation.IntertwiningMap.isIntertwining _ _
          (charTwoPolyStdSubrepEquiv k).toIntertwiningMap g v)
  exact ⟨charTwoW_eq_pullback k ▸ (((pullbackSubrepEquiv (charTwoV₁TensorV₁EquivPoly k)
    (charTwoPolyW k)).trans eSum.symm).trans eProd)⟩

/-- **Lemma (Section 3.1, Gupta).** There exists a $3$-dimensional subrepresentation $W$ of
$V_1 \otimes V_1$ isomorphic to $\mathds{1} \oplus \mathrm{std}$ as $G_2$-representations. -/
theorem exists_subrepresentation_prod_trivial_std_charTwo :
    ∃ W : Subrepresentation (charTwoV₁TensorV₁ k), Module.finrank k W.toSubmodule = 3 ∧
      Nonempty (Representation.Equiv W.toRepresentation
        (Representation.prod ((symDetRep k 0 0).comp (resGLHom 2 k))
          ((symDetRep k 1 0).comp (resGLHom 2 k)))) :=
  ⟨charTwoW k, finrank_charTwoW k, subrepSum_equiv_trivialProdStd_charTwo k⟩
end CharTwoSubreps
end SubrepresentationsLemma

section NonSplittingAndSocleFiltration
private lemma not_exists_retraction_of_equiv {k G V W : Type*} [CommRing k] [Monoid G]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] {ρ : Representation k G V}
    {σ : Representation k G W} (e : ρ.Equiv σ) (S : Subrepresentation σ)
    (hno : ¬ ∃ r : σ.IntertwiningMap S.toRepresentation,
      r.toLinearMap ∘ₗ S.toSubmodule.subtype = LinearMap.id) :
    ¬ ∃ r : ρ.IntertwiningMap (pullbackSubrep e S).toRepresentation,
      r.toLinearMap ∘ₗ (pullbackSubrep e S).toSubmodule.subtype = LinearMap.id := by
  rintro ⟨r, hr⟩; let eS := pullbackSubrepEquiv e S
  let r' : σ.IntertwiningMap S.toRepresentation :=
    { toLinearMap := eS.toLinearMap ∘ₗ r.toLinearMap ∘ₗ e.symm.toLinearMap
      isIntertwining' g := LinearMap.ext fun w ↦ by
        simp only [LinearMap.comp_apply, Representation.IntertwiningMap.coe_toLinearMap]
        rw [Representation.IntertwiningMap.isIntertwining _ _ e.symm.toIntertwiningMap g w,
          r.isIntertwining,
          Representation.IntertwiningMap.isIntertwining _ _ eS.toIntertwiningMap g] }
  refine hno ⟨r', LinearMap.ext fun w ↦ Subtype.ext ?_⟩
  have h1 := congrArg (fun x : (pullbackSubrep e S).toSubmodule ↦ e x.1)
    (LinearMap.congr_fun hr ⟨e.symm w.1, by
      change e (e.symm w.1) ∈ S.toSubmodule; rw [e.apply_symm_apply]; exact w.2⟩)
  change e (r (e.symm w.1)).1 = e (e.symm w.1) at h1
  change e (r (e.symm w.1)).1 = w.1; rwa [e.apply_symm_apply] at h1

private lemma isSimpleModule_asSubmodule_of_equiv_irreducible {k G V W : Type*}
    [Field k] [Monoid G] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {ρ : Representation k G V} {σ : Representation k G W}
    (S : Subrepresentation ρ) (e : S.toRepresentation.Equiv σ) (hσ : σ.IsIrreducible) :
    IsSimpleModule k[G] S.asSubmodule :=
  let _ : IsSimpleModule k[G] σ.asModule :=
    (Representation.irreducible_iff_isSimpleModule_asModule σ).mp hσ
  IsSimpleModule.congr
    (S.asModuleEquivAsSubmodule.symm.trans (TauCeti.Representation.asModuleLinearEquivOfEquiv e))

private lemma finrank_charTwoV₁TensorV₁_asModule (k : Type) [Field k] [Algebra (ZMod 2) k] :
    Module.finrank k (charTwoV₁TensorV₁ k).asModule = 4 := by
  rw [(charTwoV₁TensorV₁ k).asModuleEquiv.finrank_eq, Module.finrank_tensorProduct,
    finrank_symPowerFinTwo k 1]

/-- One step of the ascending socle (Loewy) filtration: the preimage in `M` of the socle of
`M ⧸ N`. -/
@[expose]
noncomputable def loewyStep {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (N : Submodule R M) : Submodule R M :=
  (TauCeti.socle R (M ⧸ N)).comap N.mkQ

theorem loewyStep_def {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (N : Submodule R M) :
    loewyStep N = (TauCeti.socle R (M ⧸ N)).comap N.mkQ :=
  rfl

/-- The ascending socle (Loewy) filtration indexed by `ℕ`, with `loewyNat R M 0 = ⊥` and
`loewyNat R M (n + 1) = (TauCeti.socle R (M ⧸ loewyNat R M n)).comap (loewyNat R M n).mkQ`. -/
@[expose]
noncomputable def loewyNat (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] :
    ℕ → Submodule R M
  | 0 => ⊥
  | n + 1 => loewyStep (loewyNat R M n)

@[simp]
theorem loewyNat_zero (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] :
    loewyNat R M 0 = ⊥ :=
  rfl

theorem loewyNat_succ (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] (n : ℕ) :
    loewyNat R M (n + 1) = loewyStep (loewyNat R M n) :=
  rfl

theorem loewyNat_one (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] :
    loewyNat R M 1 = TauCeti.socle R M := by
  have hbij : Function.Bijective (⊥ : Submodule R M).mkQ :=
    ⟨LinearMap.ker_eq_bot.mp (Submodule.ker_mkQ ⊥), Submodule.mkQ_surjective ⊥⟩
  let e : M ≃ₗ[R] (M ⧸ (⊥ : Submodule R M)) := LinearEquiv.ofBijective _ hbij
  have he : e.toLinearMap = (⊥ : Submodule R M).mkQ := LinearMap.ext fun _ ↦ rfl
  rw [loewyNat_succ, loewyNat_zero, loewyStep_def, ← he, ← TauCeti.socle_map_equiv e,
    Submodule.comap_map_eq_of_injective e.injective]

theorem comap_loewyNat_of_linearEquiv {R M₁ M₂ : Type*} [Ring R]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (e : M₁ ≃ₗ[R] M₂) (n : ℕ) :
    (loewyNat R M₂ n).comap e.toLinearMap = loewyNat R M₁ n := by
  induction n with
  | zero =>
    ext x
    simp only [loewyNat_zero, Submodule.mem_comap, Submodule.mem_bot, LinearEquiv.coe_toLinearMap]
    exact ⟨fun hx ↦ e.injective (hx.trans (map_zero e).symm), fun hx ↦ hx ▸ map_zero e⟩
  | succ n ih =>
    let N₁ := loewyNat R M₁ n
    let N₂ := loewyNat R M₂ n
    have h1 : N₁ ≤ N₂.comap e.toLinearMap := ih.ge
    have h2 : N₂ ≤ N₁.comap e.symm.toLinearMap := by
      intro y hy
      change e.symm y ∈ loewyNat R M₁ n
      rw [← ih, Submodule.mem_comap]
      change e (e.symm y) ∈ N₂
      rwa [e.apply_symm_apply]
    let f₁ : (M₁ ⧸ N₁) →ₗ[R] (M₂ ⧸ N₂) := N₁.mapQ N₂ e.toLinearMap h1
    let f₂ : (M₂ ⧸ N₂) →ₗ[R] (M₁ ⧸ N₁) := N₂.mapQ N₁ e.symm.toLinearMap h2
    have hmap₁ (x : M₁) : f₁ (N₁.mkQ x) = N₂.mkQ (e x) := rfl
    have hmap₂ (y : M₂) : f₂ (N₂.mkQ y) = N₁.mkQ (e.symm y) := rfl
    let eQ : (M₁ ⧸ N₁) ≃ₗ[R] (M₂ ⧸ N₂) :=
      { f₁ with
        invFun := f₂
        left_inv := fun q ↦ by
          obtain ⟨x, rfl⟩ := N₁.mkQ_surjective q
          change f₂ (f₁ (N₁.mkQ x)) = N₁.mkQ x
          rw [hmap₁, hmap₂, e.symm_apply_apply]
        right_inv := fun q ↦ by
          obtain ⟨y, rfl⟩ := N₂.mkQ_surjective q
          change f₁ (f₂ (N₂.mkQ y)) = N₂.mkQ y
          rw [hmap₂, hmap₁, e.apply_symm_apply] }
    have hcomp : ((TauCeti.socle R (M₂ ⧸ N₂)).comap N₂.mkQ).comap e.toLinearMap =
        ((TauCeti.socle R (M₂ ⧸ N₂)).comap eQ.toLinearMap).comap N₁.mkQ := by
      ext x
      change N₂.mkQ (e x) ∈ TauCeti.socle R (M₂ ⧸ N₂) ↔
        eQ (N₁.mkQ x) ∈ TauCeti.socle R (M₂ ⧸ N₂)
      exact Iff.rfl
    change ((TauCeti.socle R (M₂ ⧸ N₂)).comap N₂.mkQ).comap e.toLinearMap =
      (TauCeti.socle R (M₁ ⧸ N₁)).comap N₁.mkQ
    rw [hcomp, ← TauCeti.socle_map_equiv eQ, Submodule.comap_map_eq_of_injective eQ.injective]

/-- The `0`-th Loewy term of $V_1 \otimes V_1$ over $k[G_2]$ is $\perp$. -/
theorem loewyNat_charTwo_zero (k : Type) [Field k] [Algebra (ZMod 2) k] :
    loewyNat k[GL (Fin 2) (ZMod 2)] (charTwoV₁TensorV₁ k).asModule 0 = ⊥ :=
  loewyNat_zero _ _

variable (k : Type) [Field k] [CharP k 2] [Algebra (ZMod 2) k]

/-- Non-splitting of $0 \to W_{\mathrm{poly}} \to V_{\mathrm{poly}} \to V_{\mathrm{poly}}/W
\to 0$ over $G_2$. -/
theorem not_exists_retraction_charTwoPoly :
    ¬ ∃ r : (charTwoPolyV k).IntertwiningMap (charTwoPolyW k).toRepresentation,
      r.toLinearMap ∘ₗ (charTwoPolyW k).toSubmodule.subtype = LinearMap.id := by
  rintro ⟨r, hr⟩
  have hrTriv : (r (charTwoETriv k)).1 = charTwoETriv k := congrArg Subtype.val
    (LinearMap.congr_fun hr ⟨charTwoETriv k, Submodule.mem_sup_left (Submodule.subset_span rfl)⟩)
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp ((r (charTwoX k ⊗ₜ[k] charTwoY k)).2)
  obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hu
  obtain ⟨β, γ, rfl⟩ := Submodule.mem_span_pair.mp hv
  have hxy : (r (charTwoX k ⊗ₜ[k] charTwoY k)).1 =
      α • charTwoETriv k + β • charTwoEStd₀ k + γ • charTwoEStd₁ k := by rw [← huv]; abel
  have hs (i j : Fin 2) : (swapGLZMod2 : Matrix (Fin 2) (Fin 2) (ZMod 2)) i j =
      if i = j then 0 else 1 := rfl
  have hswapXY : charTwoPolyV k swapGLZMod2 (charTwoX k ⊗ₜ[k] charTwoY k) =
      charTwoY k ⊗ₜ[k] charTwoX k := by
    rw [charTwoPolyV_apply_tmul, polySymDetRep_charTwo_monomial, polySymDetRep_charTwo_monomial,
      hs, hs, hs, hs]; simp
  have hyx : (r (charTwoY k ⊗ₜ[k] charTwoX k)).1 =
      α • charTwoETriv k + β • charTwoEStd₁ k + γ • charTwoEStd₀ k := by
    rw [← hswapXY, Representation.IntertwiningMap.isIntertwining _ _ r swapGLZMod2
      (charTwoX k ⊗ₜ[k] charTwoY k)]
    change charTwoPolyV k swapGLZMod2 (r (charTwoX k ⊗ₜ[k] charTwoY k)).1 = _
    rw [hxy, map_add, map_add, map_smul, map_smul, map_smul, charTwoPolyV_apply_eTriv,
      charTwoPolyV_apply_eStd₀, charTwoPolyV_apply_eStd₁, hs, hs, hs, hs]; simp
  have hdiff : charTwoETriv k = (β - γ) • charTwoEStd₀ k + (γ - β) • charTwoEStd₁ k := by
    calc charTwoETriv k = (r (charTwoETriv k)).1 := hrTriv.symm
      _ = (r (charTwoX k ⊗ₜ[k] charTwoY k)).1 - (r (charTwoY k ⊗ₜ[k] charTwoX k)).1 := by
        rw [charTwoETriv, map_sub, Submodule.coe_sub]
      _ = _ := by rw [hxy, hyx]; simp only [sub_smul]; abel
  have hsum : ∑ i : Fin 3, ![(-1 : k), β - γ, γ - β] i •
      ![charTwoETriv k, charTwoEStd₀ k, charTwoEStd₁ k] i = 0 := by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      neg_one_smul]; rw [hdiff]; abel
  exact neg_ne_zero.mpr one_ne_zero
    ((Fintype.linearIndependent_iff.mp (charTwo_poly_three_linearIndependent k))
      ![(-1 : k), β - γ, γ - β] hsum 0)

/-- Non-splitting of $0 \to W \to V_1 \otimes V_1 \to (V_1 \otimes V_1)/W \to 0$ over $G_2$. -/
theorem not_exists_retraction_charTwo :
    ¬ ∃ r : (charTwoV₁TensorV₁ k).IntertwiningMap (charTwoW k).toRepresentation,
      r.toLinearMap ∘ₗ (charTwoW k).toSubmodule.subtype = LinearMap.id := by
  rw [charTwoW_eq_pullback]; exact not_exists_retraction_of_equiv (charTwoV₁TensorV₁EquivPoly k)
    (charTwoPolyW k) (not_exists_retraction_charTwoPoly k)

private lemma finrank_charTwoW_asSubmodule :
    Module.finrank k ↥((charTwoW k).asSubmodule.restrictScalars k) = 3 := by
  let eWk : ((charTwoW k).asSubmodule.restrictScalars k) ≃ₗ[k] (charTwoW k).toSubmodule :=
    { toFun := fun x ↦ ⟨(charTwoV₁TensorV₁ k).asModuleEquiv x.1, x.2⟩
      invFun := fun x ↦ ⟨(charTwoV₁TensorV₁ k).asModuleEquiv.symm x.1, x.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  rw [eWk.finrank_eq, finrank_charTwoW k]

/-- **Proposition (Section 3.1, Gupta).** $\mathrm{soc}(V_1 \otimes V_1) = \mathds{1} \oplus
\mathrm{std}$ over $k[G_2]$. -/
theorem socle_charTwo_eq :
    TauCeti.socle k[GL (Fin 2) (ZMod 2)] (charTwoV₁TensorV₁ k).asModule =
      (charTwoW k).asSubmodule := by
  let G₂ := GL (Fin 2) (ZMod 2); let V := (charTwoV₁TensorV₁ k).asModule
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hSimpT := isSimpleModule_asSubmodule_of_equiv_irreducible (charTwoTrivSubrep k)
    ((pullbackSubrepEquiv (charTwoV₁TensorV₁EquivPoly k) (charTwoPolyTrivSubrep k)).trans
      (charTwoPolyTrivSubrepEquiv k)) (isIrreducible_symDetRep_resGL 2 k (by decide : 0 < 2) 0)
  have hSimpS := isSimpleModule_asSubmodule_of_equiv_irreducible (charTwoStdSubrep k)
    ((pullbackSubrepEquiv (charTwoV₁TensorV₁EquivPoly k) (charTwoPolyStdSubrep k)).trans
      (charTwoPolyStdSubrepEquiv k)) (isIrreducible_symDetRep_resGL 2 k (by decide : 1 < 2) 0)
  have hWle : (charTwoW k).asSubmodule ≤ TauCeti.socle k[G₂] V := by
    have hsup : (charTwoW k).asSubmodule =
        (charTwoTrivSubrep k).asSubmodule ⊔ (charTwoStdSubrep k).asSubmodule := by
      rw [charTwoW]; exact Subrepresentation.subrepresentationSubmoduleOrderIso.map_sup _ _
    rw [hsup]; exact sup_le (TauCeti.le_socle hSimpT) (TauCeti.le_socle hSimpS)
  refine le_antisymm ?_ hWle; by_contra hnot
  let S_k : Submodule k V := (TauCeti.socle k[G₂] V).restrictScalars k
  have hfinS_gt : 3 < Module.finrank k S_k := finrank_charTwoW_asSubmodule k ▸
    Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hWle (fun h ↦ hnot h.ge))
  have hfinS_le : Module.finrank k S_k ≤ 4 :=
    finrank_charTwoV₁TensorV₁_asModule k ▸ Submodule.finrank_le S_k
  have hSk_eq : Module.finrank k S_k = Module.finrank k V := by
    rw [finrank_charTwoV₁TensorV₁_asModule]; omega
  have hS_top : TauCeti.socle k[G₂] V = ⊤ := Submodule.restrictScalars_injective k k[G₂] V
    (by simpa only [Submodule.restrictScalars_top] using Submodule.eq_top_of_finrank_eq hSk_eq)
  have _ : IsSemisimpleModule k[G₂] V := (TauCeti.socle_eq_top_iff).mp hS_top
  obtain ⟨Q, hQ⟩ := exists_isCompl (charTwoW k).asSubmodule
  let p : V →ₗ[k[G₂]] (charTwoW k).toRepresentation.asModule :=
    (charTwoW k).asModuleEquivAsSubmodule.symm.toLinearMap ∘ₗ
      ((charTwoW k).asSubmodule.projectionOnto Q hQ)
  let r := (Representation.IntertwiningMap.equivLinearMapAsModule
    (charTwoV₁TensorV₁ k) (charTwoW k).toRepresentation).symm p
  refine not_exists_retraction_charTwo k ⟨r, LinearMap.ext fun ⟨x, hx⟩ ↦ Subtype.ext ?_⟩
  have hx' : (charTwoV₁TensorV₁ k).asModuleEquiv.symm x ∈ (charTwoW k).asSubmodule := hx
  change ((r x : (charTwoW k).toSubmodule) : _) = x
  rw [Representation.IntertwiningMap.equivLinearMapAsModule_symm_apply]
  dsimp only [p, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [← Subrepresentation.coe_asModuleEquivAsSubmodule_apply, LinearEquiv.apply_symm_apply,
    Submodule.projectionOnto_apply_of_mem_left hQ hx']; rfl

/-- Loewy filtration terms `1`, `2`, and combined statement for $V_1 \otimes V_1$. -/
theorem loewyNat_charTwo_one :
    loewyNat k[GL (Fin 2) (ZMod 2)] (charTwoV₁TensorV₁ k).asModule 1 =
      (charTwoW k).asSubmodule := by rw [loewyNat_one, socle_charTwo_eq k]

theorem loewyNat_charTwo_two :
    loewyNat k[GL (Fin 2) (ZMod 2)] (charTwoV₁TensorV₁ k).asModule 2 = ⊤ := by
  let G₂ := GL (Fin 2) (ZMod 2); let V := (charTwoV₁TensorV₁ k).asModule
  let W_mod := (charTwoW k).asSubmodule; let W_k : Submodule k V := W_mod.restrictScalars k
  let eQuot : (V ⧸ W_k) ≃ₗ[k] (V ⧸ W_mod) :=
    { AddEquiv.refl _ with map_smul' := fun _ x ↦ Quotient.inductionOn x fun _ ↦ rfl }
  have hfinQ : Module.finrank k (V ⧸ W_mod) = 1 := by
    have hsum := Submodule.finrank_quotient_add_finrank W_k
    rw [finrank_charTwoW_asSubmodule k, finrank_charTwoV₁TensorV₁_asModule k] at hsum
    rw [← eQuot.finrank_eq]; omega
  have hSimpQ : IsSimpleModule k[G₂] (V ⧸ W_mod) := by
    have _ : Nontrivial (V ⧸ W_mod) := (isSimpleModule_iff_finrank_eq_one.mpr hfinQ).nontrivial
    have _ : IsSimpleModule k (V ⧸ W_mod) := isSimpleModule_iff_finrank_eq_one.mpr hfinQ
    rw [isSimpleModule_iff]; refine ⟨fun K ↦ ?_⟩
    rcases eq_bot_or_eq_top (K.restrictScalars k) with h | h
    · exact Or.inl (Submodule.restrictScalars_injective k k[G₂] (V ⧸ W_mod) h)
    · exact Or.inr (Submodule.restrictScalars_injective k k[G₂] (V ⧸ W_mod) h)
  rw [loewyNat_succ, loewyNat_charTwo_one k, loewyStep_def,
    TauCeti.socle_eq_top, Submodule.comap_top]

theorem loewyNat_charTwo :
    loewyNat k[GL (Fin 2) (ZMod 2)] (charTwoV₁TensorV₁ k).asModule 0 = ⊥ ∧
      loewyNat k[GL (Fin 2) (ZMod 2)] (charTwoV₁TensorV₁ k).asModule 1 =
        (charTwoW k).asSubmodule ∧
      loewyNat k[GL (Fin 2) (ZMod 2)] (charTwoV₁TensorV₁ k).asModule 2 = ⊤ :=
  ⟨loewyNat_charTwo_zero k, loewyNat_charTwo_one k, loewyNat_charTwo_two k⟩
end NonSplittingAndSocleFiltration

section PiSymDetRepTransport
variable (Fq k : Type) [Field Fq] [CharP Fq 2] [Algebra (ZMod 2) Fq]
  [Field k] [CharP k 2] [Algebra (ZMod 2) k] [Algebra Fq k] [IsScalarTower (ZMod 2) Fq k]

/-- The $3$-dimensional socle subrepresentation inside $V_{(1,1)}|_{G_2}$. -/
noncomputable def charTwoWFq :
    Subrepresentation ((piSymDetRep Fq k 2 ![1, 1] 0).comp (resGLHom 2 Fq)) :=
  pullbackSubrep (piSymDetRepOneOneEquivCharTwo Fq k) (charTwoW k)

/-- Dimension `3` and $\mathds{1} \oplus \mathrm{std}$ equivalence for `charTwoWFq Fq k`. -/
theorem charTwoWFq_finrank_and_equiv_prod :
    Module.finrank k (charTwoWFq Fq k).toSubmodule = 3 ∧
      Nonempty (Representation.Equiv (charTwoWFq Fq k).toRepresentation
        (Representation.prod ((symDetRep k 0 0).comp (resGLHom 2 k))
          ((symDetRep k 1 0).comp (resGLHom 2 k)))) := by
  let eW := pullbackSubrepEquiv (piSymDetRepOneOneEquivCharTwo Fq k) (charTwoW k)
  obtain ⟨e⟩ := subrepSum_equiv_trivialProdStd_charTwo k
  exact ⟨by rw [charTwoWFq, eW.toLinearEquiv.finrank_eq, finrank_charTwoW k], ⟨eW.trans e⟩⟩

/-- Non-splitting of the socle extension for $V_{(1,1)}|_{G_2}$. -/
theorem not_exists_retraction_piSymDetRep_charTwo :
    ¬ ∃ r : Representation.IntertwiningMap ((piSymDetRep Fq k 2 ![1, 1] 0).comp (resGLHom 2 Fq))
        (charTwoWFq Fq k).toRepresentation,
      r.toLinearMap ∘ₗ (charTwoWFq Fq k).toSubmodule.subtype = LinearMap.id := by
  rw [charTwoWFq]; exact not_exists_retraction_of_equiv (piSymDetRepOneOneEquivCharTwo Fq k)
    (charTwoW k) (not_exists_retraction_charTwo k)

/-- Socle of $V_{(1,1)}|_{G_2}$ over $k[G_2]$. -/
theorem socle_piSymDetRep_charTwo_eq :
    TauCeti.socle k[GL (Fin 2) (ZMod 2)]
        (Representation.asModule ((piSymDetRep Fq k 2 ![1, 1] 0).comp (resGLHom 2 Fq))) =
      (charTwoWFq Fq k).asSubmodule := by
  let eMod := TauCeti.Representation.asModuleLinearEquivOfEquiv
    (piSymDetRepOneOneEquivCharTwo Fq k)
  have hcomap : (charTwoWFq Fq k).asSubmodule =
      (charTwoW k).asSubmodule.comap eMod.toLinearMap := by
    ext x; change Representation.asModuleEquiv
        ((piSymDetRep Fq k 2 ![1, 1] 0).comp (resGLHom 2 Fq)) x ∈ (charTwoWFq Fq k).toSubmodule ↔
      (charTwoV₁TensorV₁ k).asModuleEquiv (eMod x) ∈ (charTwoW k).toSubmodule
    rw [TauCeti.Representation.asModuleLinearEquivOfEquiv_apply, LinearEquiv.apply_symm_apply,
      charTwoWFq]; rfl
  rw [hcomap, ← socle_charTwo_eq k, ← TauCeti.socle_map_equiv eMod,
    Submodule.comap_map_eq_of_injective eMod.injective]

/-- Loewy / socle filtration of $V_{(1,1)}|_{G_2}$ over $k[G_2]$. -/
theorem loewyNat_piSymDetRep_charTwo :
    loewyNat k[GL (Fin 2) (ZMod 2)]
        (Representation.asModule ((piSymDetRep Fq k 2 ![1, 1] 0).comp (resGLHom 2 Fq))) 0 = ⊥ ∧
      loewyNat k[GL (Fin 2) (ZMod 2)]
        (Representation.asModule ((piSymDetRep Fq k 2 ![1, 1] 0).comp (resGLHom 2 Fq))) 1 =
          (charTwoWFq Fq k).asSubmodule ∧
      loewyNat k[GL (Fin 2) (ZMod 2)]
        (Representation.asModule ((piSymDetRep Fq k 2 ![1, 1] 0).comp (resGLHom 2 Fq))) 2 = ⊤ := by
  let eMod := TauCeti.Representation.asModuleLinearEquivOfEquiv
    (piSymDetRepOneOneEquivCharTwo Fq k)
  refine ⟨loewyNat_zero _ _, by rw [loewyNat_one, socle_piSymDetRep_charTwo_eq], ?_⟩
  rw [← comap_loewyNat_of_linearEquiv eMod 2, loewyNat_charTwo_two k, Submodule.comap_top]
end PiSymDetRepTransport

end Papers.arxiv_2405_20007

end
