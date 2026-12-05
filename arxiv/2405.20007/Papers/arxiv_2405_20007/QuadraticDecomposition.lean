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

public import Papers.arxiv_2405_20007.QuadraticSemisimplification

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.RepresentationTheory.Intertwining

/-!
# Explicit Clebsch–Gordan Decomposition on Quadratic Extensions

This module formalizes the remainder of Section 3 (`\label{S3}`) of Shubhanshi Gupta, *"On the
restriction of some irreducible mod $p$ representations"* (`arXiv:2405.20007`):

* `\label{L2}` (L300–L309) — `polyMulIntertwining`, `polyDerivIntertwining`,
  `equiv_tprod_symDetRep_one`, `equiv_res_tprod_symDetRep_one`
* `\label{R1}` (L311–L313) — `tprod_symDetRep_comm`
* `\label{R2}` (L315–L317) — `symDetRepZeroEquivTrivial`, `tprod_symDetRep_zero_right`,
  `tprod_symDetRep_zero_left`
* `\label{T2}` (L319–L340) — `equiv_tprod_symDetRep_resGL`, `equiv_tprod_symDetRep_resGL_symm`,
  `equiv_resPiSymDetRepFinTwo`
* `\label{R3}` (L342–L344) — `equiv_resPiSymDetRepFinTwo_twist`,
  `equiv_resPiSymDetRepFinTwo_twist_symm`
* Corollary (L346–L355) — `equiv_resSL_tprod_symDetRep`, `equiv_resSL_piSymDetRepFinTwo`
-/

public section

namespace Papers.arxiv_2405_20007

open Matrix
open scoped MonoidAlgebra TensorProduct DirectSum

section RepresentationHelpers

private noncomputable def resSymDetRepEquivOfEq {H : Type*} [Monoid H] (k : Type) [CommRing k]
    (φ : H →* GL (Fin 2) k) {r₁ r₂ : ℕ} {m₁ m₂ : ℤ} (hr : r₁ = r₂) (hm : m₁ = m₂) :
    Representation.Equiv ((symDetRep k r₁ m₁).comp φ) ((symDetRep k r₂ m₂).comp φ) := by
  subst hr; subst hm; exact Representation.Equiv.refl _

private noncomputable def tprodCompEquiv {k G H V W : Type*} [CommSemiring k] [Monoid G]
    [Monoid H] [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]
    (ρ : Representation k G V) (σ : Representation k G W) (φ : H →* G) :
    (Representation.tprod (ρ.comp φ) (σ.comp φ)).Equiv ((ρ.tprod σ).comp φ) :=
  Representation.Equiv.mk (LinearEquiv.refl k _) fun _ ↦ TensorProduct.ext' fun _ _ ↦ rfl

private noncomputable def prodCongrEquiv {k G V₁ V₂ W₁ W₂ : Type*} [CommSemiring k] [Monoid G]
    [AddCommMonoid V₁] [Module k V₁] [AddCommMonoid V₂] [Module k V₂]
    [AddCommMonoid W₁] [Module k W₁] [AddCommMonoid W₂] [Module k W₂]
    {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂}
    {σ₁ : Representation k G W₁} {σ₂ : Representation k G W₂}
    (e₁ : ρ₁.Equiv σ₁) (e₂ : ρ₂.Equiv σ₂) : (ρ₁.prod ρ₂).Equiv (σ₁.prod σ₂) :=
  Representation.Equiv.mk (e₁.toLinearEquiv.prodCongr e₂.toLinearEquiv) fun g ↦
    LinearMap.ext fun p ↦ Prod.ext
      (Representation.IntertwiningMap.isIntertwining ρ₁ σ₁ e₁.toIntertwiningMap g p.1)
      (Representation.IntertwiningMap.isIntertwining ρ₂ σ₂ e₂.toIntertwiningMap g p.2)

private noncomputable def tprodDistribProdRightEquiv {k G V₁ V₂ V₃ : Type*} [CommSemiring k]
    [Monoid G] [AddCommMonoid V₁] [Module k V₁] [AddCommMonoid V₂] [Module k V₂]
    [AddCommMonoid V₃] [Module k V₃]
    (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂) (ρ₃ : Representation k G V₃) :
    (ρ₁.tprod (ρ₂.prod ρ₃)).Equiv ((ρ₁.tprod ρ₂).prod (ρ₁.tprod ρ₃)) :=
  Representation.Equiv.mk (TensorProduct.prodRight k k V₁ V₂ V₃) fun _ ↦
    TensorProduct.ext' fun _ _ ↦ rfl

private noncomputable def tprodDistribProdLeftEquiv {k G V₁ V₂ V₃ : Type*} [CommSemiring k]
    [Monoid G] [AddCommMonoid V₁] [Module k V₁] [AddCommMonoid V₂] [Module k V₂]
    [AddCommMonoid V₃] [Module k V₃]
    (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂) (ρ₃ : Representation k G V₃) :
    ((ρ₁.prod ρ₂).tprod ρ₃).Equiv ((ρ₁.tprod ρ₃).prod (ρ₂.tprod ρ₃)) :=
  Representation.Equiv.mk (TensorProduct.prodLeft k k V₁ V₂ V₃) fun _ ↦
    TensorProduct.ext' fun _ _ ↦ rfl

private noncomputable def directSumReindexEquiv {k G ι κ : Type*} [CommSemiring k] [Monoid G]
    {V : ι → Type*} {W : κ → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)]
    [∀ j, AddCommMonoid (W j)] [∀ j, Module k (W j)]
    (ρ : ∀ i, Representation k G (V i)) (σ : ∀ j, Representation k G (W j))
    (e : ι ≃ κ) (h : ∀ i, (ρ i).Equiv (σ (e i))) :
    (Representation.directSum ρ).Equiv (Representation.directSum σ) :=
  (Representation.Equiv.mk (DirectSum.lequivCongrLeft k e) fun g ↦
    LinearMap.ext fun x ↦ DirectSum.ext fun j ↦ by simp [DirectSum.lequivCongrLeft_apply]).trans
    (Representation.directSumCongrEquiv fun j ↦
      (h (e.symm j)).trans (by rw [e.apply_symm_apply]; exact Representation.Equiv.refl _))

private noncomputable def directSumFinOneEquiv {k G : Type*} [CommSemiring k] [Monoid G]
    {V : Fin 1 → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)]
    (ρ : ∀ i : Fin 1, Representation k G (V i)) : (Representation.directSum ρ).Equiv (ρ 0) :=
  let eFun : (∀ i : Fin 1, V i) ≃ₗ[k] V 0 :=
    { toFun := fun f ↦ f 0, invFun := fun v i ↦ Fin.eq_zero i ▸ v
      left_inv := fun f ↦ funext fun i ↦ by obtain rfl := Fin.eq_zero i; rfl
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  Representation.Equiv.mk ((DirectSum.linearEquivFunOnFintype k (Fin 1) V).trans eFun)
    fun g ↦ LinearMap.ext fun x ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
        Representation.directSum_apply, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        DirectSum.linearEquivFunOnFintype_apply, DirectSum.lmap_apply, eFun]

private noncomputable def directSumFinSuccEquivProd {k G : Type*} [CommSemiring k] [Monoid G]
    {n : ℕ} {V : Fin (n + 1) → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)]
    (ρ : ∀ i : Fin (n + 1), Representation k G (V i)) :
    (Representation.directSum ρ).Equiv
      ((ρ 0).prod (Representation.directSum fun i : Fin n ↦ ρ i.succ)) :=
  let fTail := DirectSum.linearEquivFunOnFintype k (Fin n) (fun i ↦ V i.succ)
  let ePi : (∀ i : Fin (n + 1), V i) ≃ₗ[k] V 0 × (∀ i : Fin n, V i.succ) :=
    { toFun := fun f ↦ (f 0, fun i ↦ f i.succ), invFun := fun p i ↦ Fin.cases p.1 p.2 i
      left_inv := fun f ↦ funext fun i ↦ by cases i using Fin.cases <;> rfl
      right_inv := fun _ ↦ Prod.ext rfl rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let eDS := (DirectSum.linearEquivFunOnFintype k (Fin (n + 1)) V).trans
    (ePi.trans (LinearEquiv.prodCongr (LinearEquiv.refl k (V 0)) fTail.symm))
  Representation.Equiv.mk eDS fun g ↦ LinearMap.ext fun x ↦ Prod.ext
    (by simp [eDS, ePi, Representation.directSum_apply])
    (DirectSum.ext fun i ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
        Representation.directSum_apply, Representation.prod_apply_apply,
        LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply, LinearEquiv.coe_mk,
        LinearMap.coe_mk, AddHom.coe_mk, DirectSum.linearEquivFunOnFintype_apply,
        DirectSum.lmap_apply, eDS, ePi]
      rw [← DirectSum.linearEquivFunOnFintype_apply k (Fin n) _ (fTail.symm _),
        LinearEquiv.apply_symm_apply,
        ← DirectSum.linearEquivFunOnFintype_apply k (Fin n) _ (fTail.symm _),
        LinearEquiv.apply_symm_apply])

/-- Equivalence between a `Fin 2`-indexed direct sum of representations and the binary product of
its two summands. -/
noncomputable def directSumFinTwoEquivProd {k G : Type*} [CommSemiring k] [Monoid G]
    {V : Fin 2 → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)]
    (ρ : ∀ i : Fin 2, Representation k G (V i)) :
    (Representation.directSum ρ).Equiv ((ρ 0).prod (ρ 1)) :=
  (directSumFinSuccEquivProd ρ).trans
    (prodCongrEquiv (Representation.Equiv.refl _) (directSumFinOneEquiv fun i ↦ ρ i.succ))

/-- Distributing a linear character twist across a direct sum of representations. -/
noncomputable def charTwistDirectSumEquiv {k G ι : Type*} [CommSemiring k] [Monoid G]
    {V : ι → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)]
    (χ : G →* kˣ) (ρ : ∀ i, Representation k G (V i)) :
    (Representation.charTwist χ (Representation.directSum ρ)).Equiv
      (Representation.directSum fun i ↦ Representation.charTwist χ (ρ i)) :=
  Representation.Equiv.mk (LinearEquiv.refl k _) fun g ↦ LinearMap.ext fun x ↦
    DirectSum.ext fun i ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.refl_apply,
        Representation.charTwist_apply_apply, Representation.directSum_apply,
        DirectSum.smul_apply, DirectSum.lmap_apply]

private noncomputable def charTwistSymDetRepCompEquiv {H : Type*} [Monoid H] (k : Type)
    [CommRing k] (φ : H →* GL (Fin 2) k) (r : ℕ) (m₁ m₂ : ℤ) :
    Representation.Equiv
      (Representation.charTwist ((detPowChar k m₁).comp φ) ((symDetRep k r m₂).comp φ))
      ((symDetRep k r (m₁ + m₂)).comp φ) :=
  (MonoidHom.ext fun _ ↦ LinearMap.ext fun _ ↦ by
    simp only [MonoidHom.comp_apply, Representation.charTwist_apply_apply, detPowChar_apply,
      smul_smul, ← Units.val_mul, ← _root_.zpow_add] :
    Representation.charTwist ((detPowChar k m₁).comp φ) ((symDetRep k r m₂).comp φ) =
      (symDetRep k r (m₁ + m₂)).comp φ) ▸ Representation.Equiv.refl _

end RepresentationHelpers

section LemmaL2

/-- Equivariant multiplication map $P_1 : \mathrm{Homog}_{r_1} \otimes \mathrm{Homog}_{r_2} \to
\mathrm{Homog}_{r_1 + r_2}$ sending $f_1 \otimes f_2 \mapsto f_1 f_2$. -/
noncomputable def polyMulIntertwining (k : Type*) [CommRing k] (r₁ r₂ : ℕ) :
    (Representation.tprod (polySymDetRep k r₁ 0) (polySymDetRep k r₂ 0)).IntertwiningMap
      (polySymDetRep k (r₁ + r₂) 0) where
  toLinearMap := TensorProduct.lift
    { toFun := fun f₁ ↦
        { toFun := fun f₂ ↦ ⟨f₁.1 * f₂.1, (MvPolynomial.mem_homogeneousSubmodule (r₁ + r₂) _).mpr
            (((MvPolynomial.mem_homogeneousSubmodule r₁ f₁.1).mp f₁.2).mul
              ((MvPolynomial.mem_homogeneousSubmodule r₂ f₂.1).mp f₂.2))⟩
          map_add' := fun _ _ ↦ Subtype.ext (mul_add _ _ _)
          map_smul' := fun c _ ↦ Subtype.ext (Algebra.mul_smul_comm c _ _) }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ Subtype.ext (add_mul _ _ _)
      map_smul' := fun c _ ↦ LinearMap.ext fun _ ↦ Subtype.ext (Algebra.smul_mul_assoc c _ _) }
  isIntertwining' g := TensorProduct.ext' fun f₁ f₂ ↦ Subtype.ext <| by
    change ((polySymDetRep k r₁ 0 g f₁ : MvPolynomial (Fin 2) k) *
        (polySymDetRep k r₂ 0 g f₂ : MvPolynomial (Fin 2) k)) =
      (polySymDetRep k (r₁ + r₂) 0 g ⟨f₁.1 * f₂.1, _⟩ : MvPolynomial (Fin 2) k)
    simp only [coe_polySymDetRep_apply, detPowChar_zero, MonoidHom.one_apply,
      Units.val_one, one_smul, map_mul]

private theorem polyMulIntertwining_one_surjective (k : Type*) [CommRing k] (r : ℕ) :
    Function.Surjective (polyMulIntertwining k r 1) := by
  intro Q
  have hmem (j : Fin (r + 2)) :
      polyMonomial k (r + 1) j ∈ LinearMap.range (polyMulIntertwining k r 1).toLinearMap := by
    by_cases hj : j.1 = r + 1
    · refine ⟨polyMonomial k r ⟨r, Nat.lt_succ_self r⟩ ⊗ₜ[k] polyMonomial k 1 1, Subtype.ext ?_⟩
      change (polyMonomial k r ⟨r, Nat.lt_succ_self r⟩).1 * (polyMonomial k 1 1).1 = _
      simp only [coe_polyMonomial, hj, Nat.sub_self, pow_zero, one_mul, Fin.val_one, pow_one,
        ← pow_succ]
    · refine ⟨polyMonomial k r ⟨j.1, by omega⟩ ⊗ₜ[k] polyMonomial k 1 0, Subtype.ext ?_⟩
      change (polyMonomial k r ⟨j.1, by omega⟩).1 * (polyMonomial k 1 0).1 = _
      simp only [coe_polyMonomial, Fin.val_zero, Nat.sub_zero, pow_one, pow_zero, mul_one]
      rw [show r + 1 - j.1 = (r - j.1) + 1 by omega, pow_succ]; ring
  rw [← (polyMonomialBasis k (r + 1)).sum_repr Q]
  simp_rw [polyMonomialBasis_apply]
  exact Submodule.sum_mem (LinearMap.range (polyMulIntertwining k r 1).toLinearMap) fun j _ ↦
    Submodule.smul_mem _ _ (hmem j)

/-- Equivariant partial-derivative contraction
$P_2 : \mathrm{Homog}_r \otimes \mathrm{Homog}_1 \to \mathrm{Homog}_{r-1}(1)$ sending
$f \otimes X \mapsto \partial_Y f$ and $f \otimes Y \mapsto -\partial_X f$. -/
noncomputable def polyDerivIntertwining (k : Type*) [CommRing k] (r : ℕ) :
    (Representation.tprod (polySymDetRep k r 0) (polySymDetRep k 1 0)).IntertwiningMap
      (polySymDetRep k (r - 1) 1) where
  toLinearMap := TensorProduct.lift
    { toFun := fun f ↦
        { toFun := fun v ↦
            ⟨(polyMonomialBasis k 1).repr v 0 • MvPolynomial.pderiv 1 f.1 -
                (polyMonomialBasis k 1).repr v 1 • MvPolynomial.pderiv 0 f.1,
              Submodule.sub_mem _
                (Submodule.smul_mem _ _ ((MvPolynomial.mem_homogeneousSubmodule (r - 1) _).mpr
                  ((MvPolynomial.mem_homogeneousSubmodule r f.1).mp f.2).pderiv))
                (Submodule.smul_mem _ _ ((MvPolynomial.mem_homogeneousSubmodule (r - 1) _).mpr
                  ((MvPolynomial.mem_homogeneousSubmodule r f.1).mp f.2).pderiv))⟩
          map_add' := fun _ _ ↦ Subtype.ext <| by
            simp only [map_add, Finsupp.add_apply, add_smul, Submodule.coe_add]; abel
          map_smul' := fun _ _ ↦ Subtype.ext <| by
            simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, smul_sub, smul_smul,
              SetLike.val_smul]; rfl }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ Subtype.ext <| by
        simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_add,
          map_add, smul_add]; abel
      map_smul' := fun c _ ↦ LinearMap.ext fun _ ↦ Subtype.ext <| by
        simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, SetLike.val_smul,
          Derivation.map_smul, RingHom.id_apply, smul_sub]; rw [smul_comm c, smul_comm c] }
  isIntertwining' g := TensorProduct.ext' fun f v ↦ Subtype.ext <| by
    let M : Matrix (Fin 2) (Fin 2) k := g
    let b1 := polyMonomialBasis k 1
    have halg : polyActionAlgHom k g = MvPolynomial.aeval
        (fun i : Fin 2 ↦ ∑ j : Fin 2, M j i • MvPolynomial.X j) :=
      MvPolynomial.algHom_ext fun i ↦ by rw [polyActionAlgHom_X, MvPolynomial.aeval_X]
    have hpderiv (j : Fin 2) (P : MvPolynomial (Fin 2) k) :
        MvPolynomial.pderiv j (polyActionAlgHom k g P) =
          M j 0 • polyActionAlgHom k g (MvPolynomial.pderiv 0 P) +
            M j 1 • polyActionAlgHom k g (MvPolynomial.pderiv 1 P) := by
      rw [halg, MvPolynomial.pderiv_aeval, Fin.sum_univ_two]
      have hterm (i : Fin 2) : MvPolynomial.pderiv j (∑ l : Fin 2, M l i • MvPolynomial.X l) =
          algebraMap k (MvPolynomial (Fin 2) k) (M j i) := by
        rw [Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp [Algebra.smul_def]
      rw [hterm 0, hterm 1]; simp only [Algebra.smul_def]; ring
    have hact_b (i : Fin 2) : polySymDetRep k 1 0 g (b1 i) = M 0 i • b1 0 + M 1 i • b1 1 := by
      apply Subtype.ext
      simp only [b1, coe_polySymDetRep_apply, detPowChar_zero, MonoidHom.one_apply, Units.val_one,
        one_smul, polyMonomialBasis_apply, Submodule.coe_add, SetLike.val_smul, coe_polyMonomial]
      fin_cases i <;> simp [M, Fin.sum_univ_two]
    have hrepr (j : Fin 2) : b1.repr (polySymDetRep k 1 0 g v) j =
        M j 0 * b1.repr v 0 + M j 1 * b1.repr v 1 := by
      have hv : v = b1.repr v 0 • b1 0 + b1.repr v 1 • b1 1 := by
        conv_lhs => rw [← b1.sum_repr v, Fin.sum_univ_two]
      conv_lhs => rw [hv, map_add, map_smul, map_smul, hact_b 0, hact_b 1]
      fin_cases j <;> simp [b1.repr_self] <;> ring
    have hdet : ((detPowChar k 1 g : kˣ) : k) = M 0 0 * M 1 1 - M 0 1 * M 1 0 := by
      rw [detPowChar_apply, zpow_one, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
    simp only [LinearMap.comp_apply, Representation.tprod_apply, TensorProduct.map_tmul,
      TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk, coe_polySymDetRep_apply,
      detPowChar_zero, MonoidHom.one_apply, Units.val_one, one_smul]
    change b1.repr (polySymDetRep k 1 0 g v) 0 • MvPolynomial.pderiv 1 (polyActionAlgHom k g f.1) -
        b1.repr (polySymDetRep k 1 0 g v) 1 • MvPolynomial.pderiv 0 (polyActionAlgHom k g f.1) =
      ((detPowChar k 1 g : kˣ) : k) • polyActionAlgHom k g
        (b1.repr v 0 • MvPolynomial.pderiv 1 f.1 - b1.repr v 1 • MvPolynomial.pderiv 0 f.1)
    rw [hpderiv 1, hpderiv 0, hrepr 0, hrepr 1, hdet, map_sub, map_smul, map_smul]
    simp only [Algebra.smul_def, map_mul, map_sub, map_add]; ring

private theorem polyDerivIntertwining_surjective (p : ℕ) (k : Type*) [Field k]
    [CharP k p] {r : ℕ} (hr₁ : 1 ≤ r) (hr₂ : r < p) :
    Function.Surjective (polyDerivIntertwining k r) := by
  intro Q
  have hmem (i : Fin ((r - 1) + 1)) :
      polyMonomial k (r - 1) i ∈ LinearMap.range (polyDerivIntertwining k r).toLinearMap := by
    have hlt : i.1 + 1 < r + 1 := by omega
    have hne : ((i.1 + 1 : ℕ) : k) ≠ 0 := fun hz ↦ by
      have := Nat.le_of_dvd (Nat.succ_pos _) ((CharP.cast_eq_zero_iff k p (i.1 + 1)).mp hz)
      omega
    refine ⟨(((i.1 + 1 : ℕ) : k)⁻¹ • polyMonomial k r ⟨i.1 + 1, hlt⟩) ⊗ₜ[k]
        polyMonomial k 1 0, Subtype.ext ?_⟩
    change (polyMonomialBasis k 1).repr (polyMonomial k 1 0) 0 • MvPolynomial.pderiv 1
          ((((i.1 + 1 : ℕ) : k)⁻¹ • polyMonomial k r ⟨i.1 + 1, hlt⟩ :
            ↥(MvPolynomial.homogeneousSubmodule (Fin 2) k r)) : MvPolynomial (Fin 2) k) -
        (polyMonomialBasis k 1).repr (polyMonomial k 1 0) 1 • MvPolynomial.pderiv 0 _ = _
    simp only [← polyMonomialBasis_apply k 1 0, Module.Basis.repr_self, Finsupp.single_eq_same,
      one_smul, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), zero_smul, sub_zero]
    have hderiv : MvPolynomial.pderiv 1 (polyMonomial k r ⟨i.1 + 1, hlt⟩ : MvPolynomial (Fin 2) k) =
        ((i.1 + 1 : ℕ) : k) • (polyMonomial k (r - 1) i : MvPolynomial (Fin 2) k) := by
      simp only [coe_polyMonomial, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow,
        MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), MvPolynomial.pderiv_X_self,
        mul_zero, zero_mul, zero_add, Nat.add_sub_cancel, mul_one, Algebra.smul_def, map_natCast]
      rw [show r - (i.1 + 1) = r - 1 - i.1 by omega]; ring
    rw [SetLike.val_smul, Derivation.map_smul, hderiv, smul_smul, inv_mul_cancel₀ hne, one_smul]
  rw [← (polyMonomialBasis k (r - 1)).sum_repr Q]
  simp_rw [polyMonomialBasis_apply]
  exact Submodule.sum_mem (LinearMap.range (polyDerivIntertwining k r).toLinearMap) fun i _ ↦
    Submodule.smul_mem _ _ (hmem i)

private theorem surjective_comp_res_equiv {k G H V₁ V₂ W₁ W₂ : Type*} [CommSemiring k]
    [Monoid G] [Monoid H] [AddCommMonoid V₁] [Module k V₁] [AddCommMonoid V₂] [Module k V₂]
    [AddCommMonoid W₁] [Module k W₁] [AddCommMonoid W₂] [Module k W₂]
    {ρ₁ : Representation k H V₁} {ρ₂ : Representation k G V₂}
    {σ₁ : Representation k G W₁} {σ₂ : Representation k H W₂}
    (φ : H →* G) (e₁ : ρ₁.Equiv (ρ₂.comp φ)) (f : ρ₂.IntertwiningMap σ₁)
    (hf : Function.Surjective f) (e₂ : Representation.Equiv (σ₁.comp φ) σ₂) :
    Function.Surjective (e₂.toIntertwiningMap.comp ((f.res φ).comp e₁.toIntertwiningMap)) := by
  intro z; obtain ⟨x, hx⟩ := hf (e₂.symm z)
  refine ⟨e₁.symm x, ?_⟩
  change e₂ ((f.res φ) (e₁.toIntertwiningMap (e₁.symm x))) = z
  rw [Representation.Equiv.coe_toIntertwiningMap, e₁.apply_symm_apply,
    Representation.IntertwiningMap.coe_res, hx, e₂.apply_symm_apply]

private theorem equiv_prod_of_ss_surj {k G V W₁ W₂ : Type*} [Field k] [Monoid G]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W₁] [Module k W₁] [FiniteDimensional k W₁]
    [AddCommGroup W₂] [Module k W₂] [FiniteDimensional k W₂]
    {ρ : Representation k G V} {σ₁ : Representation k G W₁} {σ₂ : Representation k G W₂}
    (h₁ : σ₁.IsIrreducible) (h₂ : σ₂.IsIrreducible) (hne : IsEmpty (σ₁.Equiv σ₂))
    (hss :
      let _ : ∀ i, AddCommMonoid (SemisimplificationFactor (V := V) ρ i) := fun _ ↦ inferInstance
      let _ : ∀ i, Module k (SemisimplificationFactor (V := V) ρ i) := fun _ ↦ inferInstance
      Nonempty ((semisimplification (V := V) ρ).Equiv (σ₁.prod σ₂)))
    (f₁ : ρ.IntertwiningMap σ₁) (hf₁ : Function.Surjective f₁)
    (f₂ : ρ.IntertwiningMap σ₂) (hf₂ : Function.Surjective f₂) :
    Nonempty (ρ.Equiv (σ₁.prod σ₂)) := by
  dsimp only at hss; exact ⟨equivProdOfSurjectiveOfSemisimplification h₁ h₂ hne hss f₁ hf₁ f₂ hf₂⟩

/-- **Lemma `\label{L2}` (Gupta, Section 3), binary-product form.**
For $1 \le r < p - 1$, $V_r \otimes V_1 \cong V_{r+1} \times V_{r-1}(1)$ as
$G_p$-representations. -/
theorem equiv_tprod_symDetRep_one (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    [IsAlgClosed k] [CharP k p] [Algebra (ZMod p) k] {r : ℕ} (hr₁ : 1 ≤ r)
    (hr₂ : r < p - 1) :
    Nonempty (Representation.Equiv
      (Representation.tprod ((symDetRep k r 0).comp (resGLHom p k))
        ((symDetRep k 1 0).comp (resGLHom p k)))
      (Representation.prod ((symDetRep k (r + 1) 0).comp (resGLHom p k))
        ((symDetRep k (r - 1) 1).comp (resGLHom p k)))) := by
  let V := Sym[k]^r (Fin 2 → k) ⊗[k] Sym[k]^1 (Fin 2 → k)
  let ρ : Representation k (GL (Fin 2) (ZMod p)) V :=
    Representation.tprod ((symDetRep k r 0).comp (resGLHom p k))
      ((symDetRep k 1 0).comp (resGLHom p k))
  let σ₁ : Representation k (GL (Fin 2) (ZMod p)) (Sym[k]^(r + 1) (Fin 2 → k)) :=
    (symDetRep k (r + 1) 0).comp (resGLHom p k)
  let σ₂ : Representation k (GL (Fin 2) (ZMod p)) (Sym[k]^(r - 1) (Fin 2 → k)) :=
    (symDetRep k (r - 1) 1).comp (resGLHom p k)
  have hne : IsEmpty (σ₁.Equiv σ₂) := ⟨fun e ↦ by
    have hfin := e.toLinearEquiv.finrank_eq
    rw [finrank_symPowerFinTwo, finrank_symPowerFinTwo] at hfin; omega⟩
  have hss :
      let _ : ∀ i, AddCommMonoid (SemisimplificationFactor (V := V) ρ i) := fun _ ↦ inferInstance
      let _ : ∀ i, Module k (SemisimplificationFactor (V := V) ρ i) := fun _ ↦ inferInstance
      Nonempty ((semisimplification (V := V) ρ).Equiv (σ₁.prod σ₂)) := by
    intro _ _
    obtain ⟨eSS⟩ := semisimplification_tprod_symDetRep_equiv p k (r₁ := r) (r₂ := 1) (by omega)
    let ρ₁ : ∀ i : Fin (min r 1 + 1),
        Representation k (GL (Fin 2) (ZMod p)) (Sym[k]^(r + 1 - 2 * i.1) (Fin 2 → k)) :=
      fun i ↦ (symDetRep k (r + 1 - 2 * i.1) (i.1 : ℤ)).comp (resGLHom p k)
    let ρ₂ : ∀ i : Fin 2,
        Representation k (GL (Fin 2) (ZMod p)) (Sym[k]^(r + 1 - 2 * i.1) (Fin 2 → k)) :=
      fun i ↦ (symDetRep k (r + 1 - 2 * i.1) (i.1 : ℤ)).comp (resGLHom p k)
    let eDS : (Representation.directSum ρ₁).Equiv (Representation.directSum ρ₂) :=
      directSumReindexEquiv ρ₁ ρ₂ (finCongr (by omega : min r 1 + 1 = 2))
        fun _ ↦ resSymDetRepEquivOfEq k (resGLHom p k) rfl rfl
    let eProd : (Representation.directSum ρ₂).Equiv (σ₁.prod σ₂) :=
      (directSumFinTwoEquivProd ρ₂).trans (prodCongrEquiv
        (resSymDetRepEquivOfEq k (resGLHom p k) rfl rfl)
        (resSymDetRepEquivOfEq k (resGLHom p k) (by omega) rfl))
    exact ⟨eSS.trans (eDS.trans eProd)⟩
  let eTprod := (((symDetEquivPoly k r 0).res (resGLHom p k)).tprod
    ((symDetEquivPoly k 1 0).res (resGLHom p k))).trans
    (tprodCompEquiv (polySymDetRep k r 0) (polySymDetRep k 1 0) (resGLHom p k))
  let e₁ := ((symDetEquivPoly k (r + 1) 0).res (resGLHom p k)).symm
  let e₂ := ((symDetEquivPoly k (r - 1) 1).res (resGLHom p k)).symm
  exact equiv_prod_of_ss_surj (isIrreducible_symDetRep_resGL p k (by omega) 0)
    (isIrreducible_symDetRep_resGL p k (by omega) 1) hne hss
    (e₁.toIntertwiningMap.comp
      (((polyMulIntertwining k r 1).res (resGLHom p k)).comp eTprod.toIntertwiningMap))
    (surjective_comp_res_equiv (resGLHom p k) eTprod (polyMulIntertwining k r 1)
      (polyMulIntertwining_one_surjective k r) e₁)
    (e₂.toIntertwiningMap.comp
      (((polyDerivIntertwining k r).res (resGLHom p k)).comp eTprod.toIntertwiningMap))
    (surjective_comp_res_equiv (resGLHom p k) eTprod (polyDerivIntertwining k r)
      (polyDerivIntertwining_surjective p k hr₁ (by omega)) e₂)

/-- **Lemma `\label{L2}` (Gupta, Section 3), direct-sum form.**
For $1 \le r < p - 1$, $V_r \otimes V_1 \cong \bigoplus_{i=0}^1 V_{r+1-2i}(i)$ as
$G_p$-representations. -/
theorem equiv_res_tprod_symDetRep_one (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    [IsAlgClosed k] [CharP k p] [Algebra (ZMod p) k] {r : ℕ} (hr₁ : 1 ≤ r)
    (hr₂ : r < p - 1) :
    Nonempty (Representation.Equiv
      (Representation.tprod ((symDetRep k r 0).comp (resGLHom p k))
        ((symDetRep k 1 0).comp (resGLHom p k)))
      (Representation.directSum fun i : Fin 2 ↦
        (symDetRep k (r + 1 - 2 * i.1) (i.1 : ℤ)).comp (resGLHom p k))) := by
  obtain ⟨e⟩ := equiv_tprod_symDetRep_one p k hr₁ hr₂
  let ρ₂ : ∀ i : Fin 2,
      Representation k (GL (Fin 2) (ZMod p)) (Sym[k]^(r + 1 - 2 * i.1) (Fin 2 → k)) :=
    fun i ↦ (symDetRep k (r + 1 - 2 * i.1) (i.1 : ℤ)).comp (resGLHom p k)
  exact ⟨e.trans ((prodCongrEquiv (resSymDetRepEquivOfEq k (resGLHom p k) rfl rfl)
    (resSymDetRepEquivOfEq k (resGLHom p k) (by omega) rfl)).trans
    (directSumFinTwoEquivProd ρ₂).symm)⟩

end LemmaL2

section RemarksR1R2

/-- **Remark `\label{R1}` (Gupta, Section 3).**
Commutativity of tensor products of determinant-twisted symmetric-power representations
$V_{r_1}(m_1) \otimes V_{r_2}(m_2) \cong V_{r_2}(m_2) \otimes V_{r_1}(m_1)$ along any
homomorphism $\varphi : H \to \mathrm{GL}_2(k)$. -/
theorem tprod_symDetRep_comm {H : Type*} [Monoid H] (k : Type) [Field k]
    (φ : H →* GL (Fin 2) k) (r₁ r₂ : ℕ) (m₁ m₂ : ℤ) :
    Nonempty (Representation.Equiv
      (Representation.tprod ((symDetRep k r₁ m₁).comp φ) ((symDetRep k r₂ m₂).comp φ))
      (Representation.tprod ((symDetRep k r₂ m₂).comp φ) ((symDetRep k r₁ m₁).comp φ))) :=
  ⟨Representation.TensorProduct.comm _ _⟩

/-- Identification of $V_0 = \mathrm{Sym}^0(k^2)$ with the trivial $1$-dimensional
$\mathrm{GL}_2(k)$-representation. -/
noncomputable def symDetRepZeroEquivTrivial (k : Type) [Field k] :
    (symDetRep k 0 0).Equiv (Representation.trivial k (GL (Fin 2) k) k) := by
  let b0 := polyMonomialBasis k 0
  let f : ↥(MvPolynomial.homogeneousSubmodule (Fin 2) k 0) ≃ₗ[k] k :=
    { toFun := fun P ↦ b0.repr P 0, invFun := fun c ↦ c • b0 0
      left_inv := fun P ↦ by conv_rhs => rw [← b0.sum_repr P, Fin.sum_univ_one]
      right_inv := fun c ↦ by
        dsimp only; rw [map_smul, b0.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
          Finsupp.single_eq_same]
      map_add' := fun _ _ ↦ by simp only [map_add, Finsupp.coe_add, Pi.add_apply]
      map_smul' := fun _ _ ↦ by simp }
  refine (symDetEquivPoly k 0 0).trans (Representation.Equiv.mk f fun g ↦ LinearMap.ext fun P ↦ ?_)
  have hP : (P : MvPolynomial (Fin 2) k) = algebraMap k _ (b0.repr P 0) := by
    conv_lhs => rw [← b0.sum_repr P, Fin.sum_univ_one]
    simp [b0, polyMonomialBasis_apply, coe_polyMonomial, Algebra.smul_def]
  have hfix : polySymDetRep k 0 0 g P = P := Subtype.ext <| by
    rw [coe_polySymDetRep_apply, detPowChar_zero, MonoidHom.one_apply, Units.val_one,
      one_smul, hP, AlgHom.commutes]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Representation.trivial_apply, hfix]

/-- **Remark `\label{R2}` (Gupta, Section 3), right unit.**
$V_r \otimes V_0 \cong V_r$ as $\mathrm{GL}_2(k)$-representations over any field $k$. -/
theorem tprod_symDetRep_zero_right (k : Type) [Field k] (r : ℕ) :
    Nonempty (Representation.Equiv ((symDetRep k r 0).tprod (symDetRep k 0 0))
      (symDetRep k r 0)) :=
  ⟨(Representation.Equiv.tprod (Representation.Equiv.refl _)
      (symDetRepZeroEquivTrivial k)).trans (Representation.TensorProduct.rid k _)⟩

/-- **Remark `\label{R2}` (Gupta, Section 3), left unit.**
$V_0 \otimes V_r \cong V_r$ as $\mathrm{GL}_2(k)$-representations over any field $k$. -/
theorem tprod_symDetRep_zero_left (k : Type) [Field k] (r : ℕ) :
    Nonempty (Representation.Equiv ((symDetRep k 0 0).tprod (symDetRep k r 0))
      (symDetRep k r 0)) :=
  ⟨(Representation.Equiv.tprod (symDetRepZeroEquivTrivial k)
      (Representation.Equiv.refl _)).trans (Representation.TensorProduct.lid k _)⟩

end RemarksR1R2

section TheoremT2

/-- **Theorem `\label{T2}` (Gupta, Section 3), symmetric-power tensor form.**
For $0 \le r_2 \le r_1 < p - r_2$,
$V_{r_1} \otimes V_{r_2} \cong \bigoplus_{i=0}^{r_2} V_{r_1 + r_2 - 2i}(i)$ as
$G_p$-representations. -/
theorem equiv_tprod_symDetRep_resGL (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    [IsAlgClosed k] [CharP k p] [Algebra (ZMod p) k] {r₁ r₂ : ℕ}
    (hle : r₂ ≤ r₁) (hr : r₁ + r₂ < p) :
    Nonempty (Representation.Equiv
      (Representation.tprod ((symDetRep k r₁ 0).comp (resGLHom p k))
        ((symDetRep k r₂ 0).comp (resGLHom p k)))
      (Representation.directSum fun i : Fin (r₂ + 1) ↦
        (symDetRep k (r₁ + r₂ - 2 * i.1) (i.1 : ℤ)).comp (resGLHom p k))) := by
  let φ := resGLHom p k
  let V : ∀ (r : ℕ) (m : ℤ), Representation k (GL (Fin 2) (ZMod p)) (Sym[k]^r (Fin 2 → k)) :=
    fun r m ↦ (symDetRep k r m).comp φ
  induction r₂ using Nat.strong_induction_on generalizing r₁ with
  | ind r₂ ih =>
    match r₂ with
    | 0 =>
      obtain ⟨e₀⟩ := tprod_symDetRep_zero_right k r₁
      let ρ₁ : ∀ i : Fin 1, Representation k _ (Sym[k]^(r₁ + 0 - 2 * i.1) (Fin 2 → k)) :=
        fun i ↦ V (r₁ + 0 - 2 * i.1) (i.1 : ℤ)
      exact ⟨(tprodCompEquiv _ _ φ).trans ((e₀.res φ).trans
        ((resSymDetRepEquivOfEq k φ (by simp) (by simp)).trans (directSumFinOneEquiv ρ₁).symm))⟩
    | 1 => exact equiv_res_tprod_symDetRep_one p k hle (by omega)
    | r₂ + 2 =>
      let m := r₂ + 1
      obtain ⟨eL_m⟩ := equiv_tprod_symDetRep_one p k (by omega : 1 ≤ m) (by omega : m < p - 1)
      obtain ⟨e_comm⟩ := tprod_symDetRep_comm k φ 1 m 0 0
      let e_right : ((V 1 0).tprod (V m 0)).Equiv ((V (m + 1) 0).prod (V r₂ 1)) :=
        e_comm.trans (eL_m.trans (prodCongrEquiv (resSymDetRepEquivOfEq k φ rfl rfl)
          (resSymDetRepEquivOfEq k φ (by omega) rfl)))
      obtain ⟨e_left⟩ := equiv_tprod_symDetRep_one p k (by omega : 1 ≤ r₁) (by omega : r₁ < p - 1)
      let e_lhs : ((V r₁ 0).tprod ((V 1 0).tprod (V m 0))).Equiv
          (((V r₁ 0).tprod (V (m + 1) 0)).prod ((V r₁ 0).tprod (V r₂ 1))) :=
        ((Representation.Equiv.refl _).tprod e_right).trans
          (tprodDistribProdRightEquiv (V r₁ 0) (V (m + 1) 0) (V r₂ 1))
      let e_rhs : (((V r₁ 0).tprod (V 1 0)).tprod (V m 0)).Equiv
          (((V (r₁ + 1) 0).tprod (V m 0)).prod ((V (r₁ - 1) 1).tprod (V m 0))) :=
        (e_left.tprod (Representation.Equiv.refl _)).trans
          (tprodDistribProdLeftEquiv (V (r₁ + 1) 0) (V (r₁ - 1) 1) (V m 0))
      let e_mid : (((V r₁ 0).tprod (V (m + 1) 0)).prod ((V r₁ 0).tprod (V r₂ 1))).Equiv
          (((V (r₁ + 1) 0).tprod (V m 0)).prod ((V (r₁ - 1) 1).tprod (V m 0))) :=
        e_lhs.symm.trans ((Representation.TensorProduct.assoc _ _ _).symm.trans e_rhs)
      obtain ⟨e_ihA⟩ := ih r₂ (by omega) (r₁ := r₁) (by omega) (by omega)
      obtain ⟨e_ihB⟩ := ih m (by omega) (r₁ := r₁ + 1) (by omega) (by omega)
      obtain ⟨e_ihC⟩ := ih m (by omega) (r₁ := r₁ - 1) (by omega) (by omega)
      let Tail := Representation.directSum fun i : Fin (r₂ + 1) ↦
        V (r₁ + r₂ - 2 * i.1) ((i.1 + 1 : ℕ) : ℤ)
      let e_A : ((V r₁ 0).tprod (V r₂ 1)).Equiv Tail :=
        ((Representation.Equiv.refl _).tprod (charTwistSymDetRepCompEquiv k φ r₂ 1 0).symm).trans
          ((charTwistTprodRightEquiv ((detPowChar k 1).comp φ) (V r₁ 0) (V r₂ 0)).trans
            ((equivCharTwistOfEquiv _ e_ihA).trans ((charTwistDirectSumEquiv _ _).trans
              (Representation.directSumCongrEquiv fun i ↦
                (charTwistSymDetRepCompEquiv k φ _ 1 i.1).trans
                  (resSymDetRepEquivOfEq k φ rfl (by omega))))))
      let ρB : ∀ i : Fin (m + 1), Representation k _ (Sym[k]^(r₁ + 1 + m - 2 * i.1) (Fin 2 → k)) :=
        fun i ↦ V (r₁ + 1 + m - 2 * i.1) (i.1 : ℤ)
      let e_B : ((V (r₁ + 1) 0).tprod (V m 0)).Equiv ((V (r₁ + (m + 1)) 0).prod Tail) :=
        e_ihB.trans ((directSumFinSuccEquivProd ρB).trans (prodCongrEquiv
          (resSymDetRepEquivOfEq k φ (by simp; omega) (by simp))
          (Representation.directSumCongrEquiv fun _ ↦
            resSymDetRepEquivOfEq k φ (by simp only [Fin.val_succ]; omega) (by simp))))
      let ρTarget : ∀ j : Fin (m + 2),
          Representation k _ (Sym[k]^(r₁ + (m + 1) - 2 * j.1) (Fin 2 → k)) :=
        fun j ↦ V (r₁ + (m + 1) - 2 * j.1) (j.1 : ℤ)
      let Target := Representation.directSum ρTarget
      let e_C : ((V (r₁ - 1) 1).tprod (V m 0)).Equiv
          (Representation.directSum fun i : Fin (m + 1) ↦ ρTarget i.succ) :=
        ((charTwistSymDetRepCompEquiv k φ (r₁ - 1) 1 0).symm.tprod
            (Representation.Equiv.refl _)).trans
          ((charTwistTprodLeftEquiv ((detPowChar k 1).comp φ) (V (r₁ - 1) 0) (V m 0)).trans
            ((equivCharTwistOfEquiv _ e_ihC).trans ((charTwistDirectSumEquiv _ _).trans
              (Representation.directSumCongrEquiv fun i ↦
                (charTwistSymDetRepCompEquiv k φ _ 1 i.1).trans
                  (resSymDetRepEquivOfEq k φ (by simp only [Fin.val_succ]; omega)
                    (by simp only [Fin.val_succ]; omega))))))
      let e_perm : (((V (r₁ + (m + 1)) 0).prod Tail).prod
            (Representation.directSum fun i : Fin (m + 1) ↦ ρTarget i.succ)).Equiv
          (((V (r₁ + (m + 1)) 0).prod
            (Representation.directSum fun i : Fin (m + 1) ↦ ρTarget i.succ)).prod Tail) :=
        Representation.Equiv.mk
          { toFun := fun p ↦ ((p.1.1, p.2), p.1.2), invFun := fun p ↦ ((p.1.1, p.2), p.1.2)
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
            map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
          fun _ ↦ LinearMap.ext fun _ ↦ rfl
      let e_BC : (((V (r₁ + 1) 0).tprod (V m 0)).prod ((V (r₁ - 1) 1).tprod (V m 0))).Equiv
          (Target.prod Tail) :=
        (prodCongrEquiv e_B e_C).trans (e_perm.trans (prodCongrEquiv
          ((prodCongrEquiv (resSymDetRepEquivOfEq k φ rfl rfl) (Representation.Equiv.refl _)).trans
            (directSumFinSuccEquivProd ρTarget).symm)
          (Representation.Equiv.refl _)))
      have _ : FiniteDimensional k (⨁ i : Fin (r₂ + 1), Sym[k]^(r₁ + r₂ - 2 * i.1) (Fin 2 → k)) :=
        Module.Finite.equiv (DirectSum.linearEquivFunOnFintype k (Fin (r₂ + 1)) _).symm
      have _ : FiniteDimensional k
          (⨁ j : Fin (m + 2), Sym[k]^(r₁ + (m + 1) - 2 * j.1) (Fin 2 → k)) :=
        Module.Finite.equiv (DirectSum.linearEquivFunOnFintype k (Fin (m + 2)) _).symm
      exact nonempty_equiv_of_prod_equiv_prod_right
        ⟨(prodCongrEquiv (Representation.Equiv.refl _) e_A.symm).trans (e_mid.trans e_BC)⟩

/-- **Theorem `\label{T2}` (Gupta, Section 3), symmetric form without order assumption.**
For any $r_1 + r_2 < p$,
$V_{r_1} \otimes V_{r_2} \cong \bigoplus_{i=0}^{\min(r_1, r_2)} V_{r_1 + r_2 - 2i}(i)$ as
$G_p$-representations. -/
theorem equiv_tprod_symDetRep_resGL_symm (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    [IsAlgClosed k] [CharP k p] [Algebra (ZMod p) k] {r₁ r₂ : ℕ} (hr : r₁ + r₂ < p) :
    Nonempty (Representation.Equiv
      (Representation.tprod ((symDetRep k r₁ 0).comp (resGLHom p k))
        ((symDetRep k r₂ 0).comp (resGLHom p k)))
      (Representation.directSum fun i : Fin (min r₁ r₂ + 1) ↦
        (symDetRep k (r₁ + r₂ - 2 * i.1) (i.1 : ℤ)).comp (resGLHom p k))) := by
  let φ := resGLHom p k
  let ρ₂ : ∀ i : Fin (min r₁ r₂ + 1),
      Representation k (GL (Fin 2) (ZMod p)) (Sym[k]^(r₁ + r₂ - 2 * i.1) (Fin 2 → k)) :=
    fun i ↦ (symDetRep k (r₁ + r₂ - 2 * i.1) (i.1 : ℤ)).comp φ
  rcases le_total r₂ r₁ with hle | hle
  · obtain ⟨e⟩ := equiv_tprod_symDetRep_resGL p k hle hr
    let ρ₁ : ∀ i : Fin (r₂ + 1),
        Representation k (GL (Fin 2) (ZMod p)) (Sym[k]^(r₁ + r₂ - 2 * i.1) (Fin 2 → k)) :=
      fun i ↦ (symDetRep k (r₁ + r₂ - 2 * i.1) (i.1 : ℤ)).comp φ
    exact ⟨e.trans (directSumReindexEquiv ρ₁ ρ₂ (finCongr (by rw [min_eq_right hle])) fun _ ↦
      resSymDetRepEquivOfEq k φ (by simp) (by simp))⟩
  · obtain ⟨ec⟩ := tprod_symDetRep_comm k φ r₁ r₂ 0 0
    obtain ⟨e⟩ := equiv_tprod_symDetRep_resGL p k hle (by omega)
    let ρ₁ : ∀ i : Fin (r₁ + 1),
        Representation k (GL (Fin 2) (ZMod p)) (Sym[k]^(r₂ + r₁ - 2 * i.1) (Fin 2 → k)) :=
      fun i ↦ (symDetRep k (r₂ + r₁ - 2 * i.1) (i.1 : ℤ)).comp φ
    exact ⟨ec.trans (e.trans (directSumReindexEquiv ρ₁ ρ₂ (finCongr (by rw [min_eq_left hle]))
      fun _ ↦ resSymDetRepEquivOfEq k φ (by simp [Nat.add_comm]) (by simp)))⟩

/-- **Theorem `\label{T2}` (Gupta, Section 3), restricted $G_q$-representation form.**
For $0 \le r_2 \le r_1 < p - r_2$,
$V_{(r_1, r_2)}|_{G_p} \cong \bigoplus_{i=0}^{r_2} V_{r_1 + r_2 - 2i}(i)$ as
$G_p$-representations. -/
theorem equiv_resPiSymDetRepFinTwo (Fq k : Type) (p : ℕ) [Fact p.Prime]
    [Field Fq] [CharP Fq p] [Algebra (ZMod p) Fq]
    [Field k] [IsAlgClosed k] [CharP k p] [Algebra (ZMod p) k] [Algebra Fq k]
    [IsScalarTower (ZMod p) Fq k] {r₁ r₂ : ℕ} (hle : r₂ ≤ r₁) (hr : r₁ + r₂ < p) :
    Nonempty (Representation.Equiv
      ((piSymDetRep Fq k p ![r₁, r₂] 0).comp (resGLHom p Fq))
      (Representation.directSum fun i : Fin (r₂ + 1) ↦
        (symDetRep k (r₁ + r₂ - 2 * i.1) (i.1 : ℤ)).comp (resGLHom p k))) := by
  have hzero :
      Representation.charTwist ((detPowChar k 0).comp (resGLHom p k))
        (Representation.tprod ((TauCeti.symPowerRep k 2 r₁).comp (resGLHom p k))
          ((TauCeti.symPowerRep k 2 r₂).comp (resGLHom p k))) =
      Representation.tprod ((symDetRep k r₁ 0).comp (resGLHom p k))
        ((symDetRep k r₂ 0).comp (resGLHom p k)) := by
    rw [detPowChar_zero, MonoidHom.one_comp, Representation.charTwist_one,
      symDetRep_zero, symDetRep_zero]
  obtain ⟨e⟩ := equiv_tprod_symDetRep_resGL p k hle hr
  exact ⟨(hzero ▸ resPiSymDetRepFinTwoEquiv Fq k p r₁ r₂ 0).trans e⟩

end TheoremT2

section RemarkR3AndSL2Corollary

private theorem equiv_resPiSymDetRepFinTwo_twist_of (Fq k : Type) (p : ℕ) [Fact p.Prime]
    [Field Fq] [CharP Fq p] [Algebra (ZMod p) Fq]
    [Field k] [Algebra (ZMod p) k] [Algebra Fq k]
    [IsScalarTower (ZMod p) Fq k] (r₁ r₂ n : ℕ) (m : ℤ)
    (he : Nonempty (Representation.Equiv
      (Representation.tprod ((symDetRep k r₁ 0).comp (resGLHom p k))
        ((symDetRep k r₂ 0).comp (resGLHom p k)))
      (Representation.directSum fun i : Fin n ↦
        (symDetRep k (r₁ + r₂ - 2 * i.1) (i.1 : ℤ)).comp (resGLHom p k)))) :
    Nonempty (Representation.Equiv
      ((piSymDetRep Fq k p ![r₁, r₂] m).comp (resGLHom p Fq))
      (Representation.directSum fun i : Fin n ↦
        (symDetRep k (r₁ + r₂ - 2 * i.1) ((i.1 : ℤ) + m)).comp (resGLHom p k))) := by
  have hsym :
      Representation.charTwist ((detPowChar k m).comp (resGLHom p k))
        (Representation.tprod ((TauCeti.symPowerRep k 2 r₁).comp (resGLHom p k))
          ((TauCeti.symPowerRep k 2 r₂).comp (resGLHom p k))) =
      Representation.charTwist ((detPowChar k m).comp (resGLHom p k))
        (Representation.tprod ((symDetRep k r₁ 0).comp (resGLHom p k))
          ((symDetRep k r₂ 0).comp (resGLHom p k))) := by
    rw [symDetRep_zero, symDetRep_zero]
  obtain ⟨e⟩ := he
  exact ⟨(hsym ▸ resPiSymDetRepFinTwoEquiv Fq k p r₁ r₂ m).trans
    ((equivCharTwistOfEquiv _ e).trans ((charTwistDirectSumEquiv _ _).trans
      (Representation.directSumCongrEquiv fun i ↦
        (charTwistSymDetRepCompEquiv k (resGLHom p k) _ m i.1).trans
          (resSymDetRepEquivOfEq k (resGLHom p k) rfl (add_comm m (i.1 : ℤ))))))⟩

/-- **Remark `\label{R3}` (Gupta, Section 3), ordered form.**
For $0 \le r_2 \le r_1 < p - r_2$ and any twist exponent $m \in \mathbb{Z}$,
$V_{(r_1, r_2)}(m)|_{G_p} \cong \bigoplus_{i=0}^{r_2} V_{r_1 + r_2 - 2i}(i + m)$. -/
theorem equiv_resPiSymDetRepFinTwo_twist (Fq k : Type) (p : ℕ) [Fact p.Prime]
    [Field Fq] [CharP Fq p] [Algebra (ZMod p) Fq]
    [Field k] [IsAlgClosed k] [CharP k p] [Algebra (ZMod p) k] [Algebra Fq k]
    [IsScalarTower (ZMod p) Fq k] {r₁ r₂ : ℕ} (hle : r₂ ≤ r₁) (hr : r₁ + r₂ < p) (m : ℤ) :
    Nonempty (Representation.Equiv
      ((piSymDetRep Fq k p ![r₁, r₂] m).comp (resGLHom p Fq))
      (Representation.directSum fun i : Fin (r₂ + 1) ↦
        (symDetRep k (r₁ + r₂ - 2 * i.1) ((i.1 : ℤ) + m)).comp (resGLHom p k))) :=
  equiv_resPiSymDetRepFinTwo_twist_of Fq k p r₁ r₂ (r₂ + 1) m
    (equiv_tprod_symDetRep_resGL p k hle hr)

/-- **Remark `\label{R3}` (Gupta, Section 3), symmetric form.**
For $r_1 + r_2 < p$ and any twist exponent $m \in \mathbb{Z}$,
$V_{(r_1, r_2)}(m)|_{G_p} \cong \bigoplus_{i=0}^{\min(r_1, r_2)} V_{r_1 + r_2 - 2i}(i + m)$. -/
theorem equiv_resPiSymDetRepFinTwo_twist_symm (Fq k : Type) (p : ℕ) [Fact p.Prime]
    [Field Fq] [CharP Fq p] [Algebra (ZMod p) Fq]
    [Field k] [IsAlgClosed k] [CharP k p] [Algebra (ZMod p) k] [Algebra Fq k]
    [IsScalarTower (ZMod p) Fq k] {r₁ r₂ : ℕ} (hr : r₁ + r₂ < p) (m : ℤ) :
    Nonempty (Representation.Equiv
      ((piSymDetRep Fq k p ![r₁, r₂] m).comp (resGLHom p Fq))
      (Representation.directSum fun i : Fin (min r₁ r₂ + 1) ↦
        (symDetRep k (r₁ + r₂ - 2 * i.1) ((i.1 : ℤ) + m)).comp (resGLHom p k))) :=
  equiv_resPiSymDetRepFinTwo_twist_of Fq k p r₁ r₂ (min r₁ r₂ + 1) m
    (equiv_tprod_symDetRep_resGL_symm p k hr)

private theorem resGLHom_comp_toGL (p : ℕ) (S : Type*) [CommRing S] [Algebra (ZMod p) S] :
    (resGLHom p S).comp (Matrix.SpecialLinearGroup.toGL (R := ZMod p)) =
      Matrix.SpecialLinearGroup.mapGL S (R := ZMod p) := by
  ext g i j
  simp [resGLHom_apply, Matrix.GeneralLinearGroup.map_apply,
    Matrix.SpecialLinearGroup.mapGL_coe_matrix]

private theorem equiv_resSL_of_resGL (p : ℕ) (S k : Type) [CommRing S] [Algebra (ZMod p) S]
    [CommRing k] [Algebra (ZMod p) k] {V : Type} [AddCommGroup V] [Module k V]
    (ρ : Representation k (GL (Fin 2) S) V) (r₁ r₂ : ℕ)
    (he : Nonempty (Representation.Equiv (ρ.comp (resGLHom p S))
      (Representation.directSum fun i : Fin (r₂ + 1) ↦
        (symDetRep k (r₁ + r₂ - 2 * i.1) (i.1 : ℤ)).comp (resGLHom p k)))) :
    Nonempty (Representation.Equiv (ρ.comp (Matrix.SpecialLinearGroup.mapGL S (R := ZMod p)))
      (Representation.directSum fun i : Fin (r₂ + 1) ↦
        (symDetRep k (r₁ + r₂ - 2 * i.1) 0).comp
          (Matrix.SpecialLinearGroup.mapGL k (R := ZMod p)))) := by
  obtain ⟨e⟩ := he
  have hlhs : (ρ.comp (resGLHom p S)).comp (Matrix.SpecialLinearGroup.toGL (R := ZMod p)) =
      ρ.comp (Matrix.SpecialLinearGroup.mapGL S (R := ZMod p)) := by
    rw [MonoidHom.comp_assoc, resGLHom_comp_toGL]
  have hrhs : (Representation.directSum fun i : Fin (r₂ + 1) ↦
        (symDetRep k (r₁ + r₂ - 2 * i.1) (i.1 : ℤ)).comp (resGLHom p k)).comp
        (Matrix.SpecialLinearGroup.toGL (R := ZMod p)) =
      Representation.directSum fun i : Fin (r₂ + 1) ↦
        (symDetRep k (r₁ + r₂ - 2 * i.1) 0).comp
          (Matrix.SpecialLinearGroup.mapGL k (R := ZMod p)) := by
    refine MonoidHom.ext fun g ↦ LinearMap.ext fun x ↦ DirectSum.ext fun i ↦ ?_
    simp only [MonoidHom.comp_apply, Representation.directSum_apply, DirectSum.lmap_apply]
    have hcomp : ((symDetRep k (r₁ + r₂ - 2 * i.1) (i.1 : ℤ)).comp (resGLHom p k)).comp
          (Matrix.SpecialLinearGroup.toGL (R := ZMod p)) =
        (symDetRep k (r₁ + r₂ - 2 * i.1) 0).comp
          (Matrix.SpecialLinearGroup.mapGL k (R := ZMod p)) := by
      rw [MonoidHom.comp_assoc, resGLHom_comp_toGL, symDetRep_zero]
      refine MonoidHom.ext fun h ↦ LinearMap.ext fun v ↦ ?_
      simp only [MonoidHom.comp_apply, Representation.charTwist_apply_apply, detPowChar_apply,
        Matrix.SpecialLinearGroup.det_mapGL, _root_.one_zpow, Units.val_one, one_smul]
    exact DFunLike.congr_fun (DFunLike.congr_fun hcomp g) (x i)
  exact ⟨hlhs ▸ hrhs ▸ e.res (Matrix.SpecialLinearGroup.toGL (R := ZMod p))⟩

/-- **Corollary (Gupta, Section 3, L346), tensor-product $\mathrm{SL}_2$-form.**
For $0 \le r_2 \le r_1 < p - r_2$, restricting $V_{r_1} \otimes V_{r_2}$ to
$\mathrm{SL}_2(\mathbb{F}_p)$ decomposes as
$\bigoplus_{i=0}^{r_2} V_{r_1 + r_2 - 2i}$. -/
theorem equiv_resSL_tprod_symDetRep (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    [IsAlgClosed k] [CharP k p] [Algebra (ZMod p) k] {r₁ r₂ : ℕ}
    (hle : r₂ ≤ r₁) (hr : r₁ + r₂ < p) :
    Nonempty (Representation.Equiv
      (((symDetRep k r₁ 0).tprod (symDetRep k r₂ 0)).comp
        (Matrix.SpecialLinearGroup.mapGL k (R := ZMod p)))
      (Representation.directSum fun i : Fin (r₂ + 1) ↦
        (symDetRep k (r₁ + r₂ - 2 * i.1) 0).comp
          (Matrix.SpecialLinearGroup.mapGL k (R := ZMod p)))) := by
  obtain ⟨e⟩ := equiv_tprod_symDetRep_resGL p k hle hr
  exact equiv_resSL_of_resGL p k k ((symDetRep k r₁ 0).tprod (symDetRep k r₂ 0)) r₁ r₂
    ⟨(tprodCompEquiv (symDetRep k r₁ 0) (symDetRep k r₂ 0) (resGLHom p k)).trans e⟩

/-- **Corollary (Gupta, Section 3, L346), $\mathrm{SL}_2(\mathbb{F}_q) \to
\mathrm{SL}_2(\mathbb{F}_p)$ form.**
For $0 \le r_2 \le r_1 < p - r_2$, restricting $V_{(r_1, r_2)}$ from
$\mathrm{SL}_2(\mathbb{F}_q)$ to $\mathrm{SL}_2(\mathbb{F}_p)$ yields
$\bigoplus_{i=0}^{r_2} V_{r_1 + r_2 - 2i}$. -/
theorem equiv_resSL_piSymDetRepFinTwo (Fq k : Type) (p : ℕ) [Fact p.Prime]
    [Field Fq] [CharP Fq p] [Algebra (ZMod p) Fq]
    [Field k] [IsAlgClosed k] [CharP k p] [Algebra (ZMod p) k] [Algebra Fq k]
    [IsScalarTower (ZMod p) Fq k] {r₁ r₂ : ℕ} (hle : r₂ ≤ r₁) (hr : r₁ + r₂ < p) :
    Nonempty (Representation.Equiv
      ((piSymDetRep Fq k p ![r₁, r₂] 0).comp
        (Matrix.SpecialLinearGroup.mapGL Fq (R := ZMod p)))
      (Representation.directSum fun i : Fin (r₂ + 1) ↦
        (symDetRep k (r₁ + r₂ - 2 * i.1) 0).comp
          (Matrix.SpecialLinearGroup.mapGL k (R := ZMod p)))) :=
  equiv_resSL_of_resGL p Fq k (piSymDetRep Fq k p ![r₁, r₂] 0) r₁ r₂
    (equiv_resPiSymDetRepFinTwo Fq k p hle hr)

end RemarkR3AndSL2Corollary

end Papers.arxiv_2405_20007

end
