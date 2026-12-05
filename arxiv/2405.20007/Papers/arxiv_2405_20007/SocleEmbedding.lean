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

public import Papers.arxiv_2405_20007.ModularGelfandDistinction
public import TauCeti.RingTheory.SimpleModule.Socle

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RepresentationTheory.Subrepresentation
import TauCeti.LinearAlgebra.SymmetricPower.Basic
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RepresentationTheory.Subrepresentation

/-!
# Socle Embedding of $\det^{r+k}$ into $V_{(r, r)}(k)$ (Section 3.2)

This module constructs the canonical determinant-covariant element
$\omega^r = (X \otimes Y - Y \otimes X)^r \in V_r \otimes V_r$ and proves that $\det^{r+m}$
embeds as a $1$-dimensional simple subrepresentation in the socle of $V_{(r, r)}(m)|_{G_p}$
(Section 3.2 of Shubhanshi Gupta, *"On the restriction of some irreducible mod $p$
representations"*, `arXiv:2405.20007`):

* `omegaDetVec`, `omegaDetPowHomog`, `omegaDetPowHomog_ne_zero`: explicit homogeneous tensor
  $(X \otimes Y - Y \otimes X)^r = \sum_{i=0}^r (-1)^i \binom{r}{i} X^{r-i} Y^i \otimes X^i Y^{r-i}$
  and proof of nonvanishing for every field and every $r \ge 0$.
* `exists_det_subrepresentation_tprod_symDetRep`: $\det^{r+m}$ embeds into
  $V_r \otimes V_r(m)$ as a $1$-dimensional simple $\mathrm{GL}_2(k)$-subrepresentation.
* `det_subrep_le_socle_piSymDetRepFinTwo`: over $G_p$, $\det^{r+m}$ lies inside
  `TauCeti.socle k[GL (Fin 2) (ZMod p)] (V_{(r,r)}(m)|_{G_p}).asModule`.
-/

public section

namespace Papers.arxiv_2405_20007

open Matrix
open scoped MonoidAlgebra TensorProduct

section SocleEmbedding

private noncomputable def polyX (k : Type*) [CommRing k] : MvPolynomial (Fin 2) k :=
  MvPolynomial.X 0

private noncomputable def polyY (k : Type*) [CommRing k] : MvPolynomial (Fin 2) k :=
  MvPolynomial.X 1

/-- The determinant-covariant vector $\omega = X \otimes Y - Y \otimes X$ in
$k[X, Y] \otimes_k k[X, Y]$. -/
noncomputable def omegaDetVec (k : Type*) [CommRing k] :
    MvPolynomial (Fin 2) k ⊗[k] MvPolynomial (Fin 2) k :=
  polyX k ⊗ₜ[k] polyY k - polyY k ⊗ₜ[k] polyX k

private noncomputable def polyTensorAction (k : Type*) [CommRing k] (g : GL (Fin 2) k) :
    MvPolynomial (Fin 2) k ⊗[k] MvPolynomial (Fin 2) k →ₐ[k]
      MvPolynomial (Fin 2) k ⊗[k] MvPolynomial (Fin 2) k :=
  Algebra.TensorProduct.map (polyActionAlgHom k g) (polyActionAlgHom k g)

private theorem polyTensorAction_omegaDetVec (k : Type*) [CommRing k] (g : GL (Fin 2) k) :
    polyTensorAction k g (omegaDetVec k) =
      ((Matrix.GeneralLinearGroup.det g : kˣ) : k) • omegaDetVec k := by
  let a : k := (g : Matrix (Fin 2) (Fin 2) k) 0 0
  let b : k := (g : Matrix (Fin 2) (Fin 2) k) 0 1
  let c : k := (g : Matrix (Fin 2) (Fin 2) k) 1 0
  let d : k := (g : Matrix (Fin 2) (Fin 2) k) 1 1
  have hX : polyActionAlgHom k g (polyX k) = a • polyX k + c • polyY k := by
    simp [polyX, polyY, polyActionAlgHom_X, Fin.sum_univ_two, a, c]
  have hY : polyActionAlgHom k g (polyY k) = b • polyX k + d • polyY k := by
    simp [polyX, polyY, polyActionAlgHom_X, Fin.sum_univ_two, b, d]
  have hdet : ((Matrix.GeneralLinearGroup.det g : kˣ) : k) = a * d - b * c := by
    simp [Matrix.GeneralLinearGroup.det, Matrix.det_fin_two, a, b, c, d]
  simp only [polyTensorAction, omegaDetVec, map_sub, Algebra.TensorProduct.map_tmul, hX, hY, hdet,
    TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.smul_tmul',
    TensorProduct.tmul_smul, smul_sub, sub_smul, smul_add, smul_smul]
  rw [mul_comm b a, mul_comm d c, mul_comm d a, mul_comm c b]
  abel

private theorem polyTensorAction_omegaDetVec_pow (k : Type*) [CommRing k] (g : GL (Fin 2) k)
    (r : ℕ) :
    polyTensorAction k g (omegaDetVec k ^ r) =
      (((Matrix.GeneralLinearGroup.det g : kˣ) : k) ^ r) • omegaDetVec k ^ r := by
  rw [map_pow, polyTensorAction_omegaDetVec, smul_pow]

/-- Expansion of $(X \otimes Y - Y \otimes X)^r$ inside
$\mathrm{Homog}_r(k[X, Y]) \otimes_k \mathrm{Homog}_r(k[X, Y])$. -/
@[expose]
noncomputable def omegaDetPowHomog (k : Type*) [CommRing k] (r : ℕ) :
    ↥(MvPolynomial.homogeneousSubmodule (Fin 2) k r) ⊗[k]
      ↥(MvPolynomial.homogeneousSubmodule (Fin 2) k r) :=
  ∑ i : Fin (r + 1), ((-1 : k) ^ i.1 * (r.choose i.1 : k)) •
    (polyMonomial k r i ⊗ₜ[k] polyMonomial k r ⟨r - i.1, by omega⟩)

theorem omegaDetPowHomog_def (k : Type*) [CommRing k] (r : ℕ) :
    omegaDetPowHomog k r =
      ∑ i : Fin (r + 1), ((-1 : k) ^ i.1 * (r.choose i.1 : k)) •
        (polyMonomial k r i ⊗ₜ[k] polyMonomial k r ⟨r - i.1, by omega⟩) :=
  rfl

private theorem tmul_pow_eq {A B R : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (a : A) (b : B) (n : ℕ) :
    (a ⊗ₜ[R] b) ^ n = (a ^ n) ⊗ₜ[R] (b ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, pow_zero]
    rfl
  | succ k ih => rw [pow_succ, ih, Algebra.TensorProduct.tmul_mul_tmul, pow_succ, pow_succ]

private theorem map_omegaDetPowHomog (k : Type*) [CommRing k] (r : ℕ) :
    TensorProduct.map (MvPolynomial.homogeneousSubmodule (Fin 2) k r).subtype
        (MvPolynomial.homogeneousSubmodule (Fin 2) k r).subtype (omegaDetPowHomog k r) =
      omegaDetVec k ^ r := by
  rw [omegaDetVec, sub_eq_add_neg, add_comm, add_pow, Finset.sum_range, omegaDetPowHomog, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, TensorProduct.map_tmul]
  have h1 : (-(polyY k ⊗ₜ[k] polyX k)) ^ i.1 =
      ((-1 : k) ^ i.1) • ((polyY k ^ i.1) ⊗ₜ[k] (polyX k ^ i.1)) := by
    rw [neg_eq_neg_one_mul, mul_pow, tmul_pow_eq]
    have hcast : (-1 : MvPolynomial (Fin 2) k ⊗[k] MvPolynomial (Fin 2) k) ^ i.1 =
        algebraMap k _ ((-1 : k) ^ i.1) := by
      simp only [map_pow, map_neg, map_one]
    rw [hcast, Algebra.smul_def]
  have h2 : (polyX k ⊗ₜ[k] polyY k) ^ (r - i.1) =
      (polyX k ^ (r - i.1)) ⊗ₜ[k] (polyY k ^ (r - i.1)) :=
    tmul_pow_eq _ _ _
  have hmono1 : ((MvPolynomial.homogeneousSubmodule (Fin 2) k r).subtype (polyMonomial k r i)) =
      polyX k ^ (r - i.1) * polyY k ^ i.1 := by
    simp [polyX, polyY, coe_polyMonomial]
  have hmono2 : ((MvPolynomial.homogeneousSubmodule (Fin 2) k r).subtype
        (polyMonomial k r ⟨r - i.1, by omega⟩)) =
      polyX k ^ i.1 * polyY k ^ (r - i.1) := by
    have hsub : r - (r - i.1) = i.1 := by omega
    simp [polyX, polyY, coe_polyMonomial, hsub]
  rw [hmono1, hmono2, h1, h2]
  have hcastC : ((r.choose i.1 : ℕ) : MvPolynomial (Fin 2) k ⊗[k] MvPolynomial (Fin 2) k) =
      algebraMap k _ (r.choose i.1 : k) := by
    simp only [map_natCast]
  rw [hcastC, mul_comm _ (algebraMap k _ (r.choose i.1 : k)), ← Algebra.smul_def,
    Algebra.smul_mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, smul_smul]
  congr 1
  · ring
  · congr 1
    exact mul_comm _ _

private theorem subtype_tprod_injective (k : Type*) [Field k] (r : ℕ) :
    Function.Injective
      (TensorProduct.map (MvPolynomial.homogeneousSubmodule (Fin 2) k r).subtype
        (MvPolynomial.homogeneousSubmodule (Fin 2) k r).subtype) := by
  let ι := (MvPolynomial.homogeneousSubmodule (Fin 2) k r).subtype
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective ι (Submodule.ker_subtype _)
  refine Function.HasLeftInverse.injective ⟨TensorProduct.map π π, fun z ↦ ?_⟩
  change (TensorProduct.map π π ∘ₗ TensorProduct.map ι ι) z = z
  rw [← TensorProduct.map_comp, hπ, TensorProduct.map_id, LinearMap.id_apply]

private theorem tprod_polySymDetRep_omegaDetPowHomog (k : Type*) [Field k] (r : ℕ) (m : ℤ)
    (g : GL (Fin 2) k) :
    Representation.tprod (polySymDetRep k r 0) (polySymDetRep k r m) g (omegaDetPowHomog k r) =
      (((detPowChar k (r + m) g : kˣ) : k)) • omegaDetPowHomog k r := by
  have hmap : ∀ x : ↥(MvPolynomial.homogeneousSubmodule (Fin 2) k r) ⊗[k]
        ↥(MvPolynomial.homogeneousSubmodule (Fin 2) k r),
      TensorProduct.map (MvPolynomial.homogeneousSubmodule (Fin 2) k r).subtype
          (MvPolynomial.homogeneousSubmodule (Fin 2) k r).subtype
        (Representation.tprod (polySymDetRep k r 0) (polySymDetRep k r m) g x) =
      ((detPowChar k m g : kˣ) : k) •
        polyTensorAction k g
          (TensorProduct.map (MvPolynomial.homogeneousSubmodule (Fin 2) k r).subtype
            (MvPolynomial.homogeneousSubmodule (Fin 2) k r).subtype x) := by
    intro x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy, smul_add]
    | tmul u v =>
      simp only [Representation.tprod_apply, TensorProduct.map_tmul, Submodule.coe_subtype,
        coe_polySymDetRep_apply, detPowChar_zero, MonoidHom.one_apply, Units.val_one, one_smul,
        polyTensorAction, Algebra.TensorProduct.map_tmul, TensorProduct.tmul_smul]
  apply subtype_tprod_injective k r
  rw [map_smul, hmap, map_omegaDetPowHomog, polyTensorAction_omegaDetVec_pow, smul_smul]
  congr 1
  simp only [detPowChar_apply, _root_.zpow_add, Units.val_mul, Units.val_zpow_eq_zpow_val]
  rw [← zpow_natCast ((Matrix.GeneralLinearGroup.det g : kˣ) : k) r, mul_comm]

private theorem finsupp_sum_apply {α M ι : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction with
  | empty => simp [Finsupp.zero_apply]
  | insert i s hi ih => simp [hi, ih, Finsupp.add_apply]

theorem omegaDetPowHomog_ne_zero (k : Type*) [Field k] (r : ℕ) :
    omegaDetPowHomog k r ≠ 0 := by
  intro hz
  let b := polyMonomialBasis k r
  have hcoord := congr_arg (fun x ↦ (b.tensorProduct b).repr x (0, ⟨r, Nat.lt_succ_self r⟩)) hz
  rw [map_zero, Finsupp.zero_apply] at hcoord
  rw [omegaDetPowHomog, map_sum, finsupp_sum_apply Finset.univ] at hcoord
  have hterm : ∀ i : Fin (r + 1),
      (b.tensorProduct b).repr
          (((-1 : k) ^ i.1 * (r.choose i.1 : k)) •
            (polyMonomial k r i ⊗ₜ[k] polyMonomial k r ⟨r - i.1, by omega⟩))
          (0, ⟨r, Nat.lt_succ_self r⟩) =
        if i = 0 then (1 : k) else 0 := by
    intro i
    rw [map_smul, Finsupp.smul_apply, ← polyMonomialBasis_apply, ← polyMonomialBasis_apply,
      ← Module.Basis.tensorProduct_apply, Module.Basis.repr_self, Finsupp.single_apply]
    by_cases hi : i = 0
    · subst hi
      simp
    · have hne : (i, (⟨r - i.1, by omega⟩ : Fin (r + 1))) ≠ (0, ⟨r, Nat.lt_succ_self r⟩) := by
        intro heq
        exact hi (Prod.ext_iff.mp heq).1
      rw [ite_eq_right hne, ite_eq_right hi, smul_zero]
  simp_rw [hterm] at hcoord
  rw [Finset.sum_ite_eq'] at hcoord
  simp only [Finset.mem_univ, ↓reduceIte] at hcoord
  exact one_ne_zero hcoord

/-- Embedding of $\det^{r+k}$ into $V_r \otimes V_r(k)$ as a $\mathrm{GL}_2(k)$-subrepresentation
(hence also into the socle of $V_r \otimes V_r(k)$ over $G_p$). -/
theorem exists_det_subrepresentation_tprod_symDetRep (k : Type) [Field k] (r : ℕ) (m : ℤ) :
    ∃ S : Subrepresentation
        (Representation.tprod (symDetRep k r 0) (symDetRep k r m)),
      IsSimpleModule k[GL (Fin 2) k] S.toRepresentation.asModule ∧
        Nonempty
          (S.toRepresentation.Equiv (Representation.ofLinearCharacter (detPowChar k (r + m)))) := by
  let e : (Representation.tprod (symDetRep k r 0) (symDetRep k r m)).Equiv
      (Representation.tprod (polySymDetRep k r 0) (polySymDetRep k r m)) :=
    Representation.Equiv.tprod (symDetEquivPoly k r 0) (symDetEquivPoly k r m)
  let v₀ : Sym[k]^r (Fin 2 → k) ⊗[k] Sym[k]^r (Fin 2 → k) := e.symm (omegaDetPowHomog k r)
  have hv₀_ne : v₀ ≠ 0 := fun h ↦ omegaDetPowHomog_ne_zero k r (by
    simpa [v₀] using congr_arg e h)
  have hv₀_act : ∀ g : GL (Fin 2) k,
      Representation.tprod (symDetRep k r 0) (symDetRep k r m) g v₀ =
        ((detPowChar k (r + m) g : kˣ) : k) • v₀ := by
    intro g
    apply e.injective
    have heq := Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g v₀
    have hev : e v₀ = omegaDetPowHomog k r := e.apply_symm_apply _
    change e (Representation.tprod (symDetRep k r 0) (symDetRep k r m) g v₀) =
      Representation.tprod (polySymDetRep k r 0) (polySymDetRep k r m) g (e v₀) at heq
    change e (Representation.tprod (symDetRep k r 0) (symDetRep k r m) g v₀) =
      e (((detPowChar k (r + m) g : kˣ) : k) • v₀)
    rw [heq, hev, tprod_polySymDetRep_omegaDetPowHomog, ← hev, ← map_smul]
  let S : Subrepresentation (Representation.tprod (symDetRep k r 0) (symDetRep k r m)) :=
    { toSubmodule := k ∙ v₀
      apply_mem_toSubmodule := fun g x hx ↦ by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
        rw [map_smul, hv₀_act g, smul_smul]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v₀) }
  have hfin : Module.finrank k S.toSubmodule = 1 :=
    finrank_span_singleton hv₀_ne
  have hIrr : S.toRepresentation.IsIrreducible :=
    Representation.isIrreducible_of_finrank_eq_one S.toRepresentation hfin
  have hSimp : IsSimpleModule k[GL (Fin 2) k] S.toRepresentation.asModule :=
    (Representation.irreducible_iff_isSimpleModule_asModule _).mp hIrr
  have hEq : Nonempty
      (S.toRepresentation.Equiv (Representation.ofLinearCharacter (detPowChar k (r + m)))) := by
    rw [Representation.IsIrreducible.nonempty_equiv_ofLinearCharacter_iff hIrr]
    intro g
    ext ⟨x, hx⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx
    change ((S.toRepresentation g ⟨x, hx⟩ : S.toSubmodule) :
        Sym[k]^r (Fin 2 → k) ⊗[k] Sym[k]^r (Fin 2 → k)) =
      (((detPowChar k (r + m) g : kˣ) : k) • (⟨x, hx⟩ : S.toSubmodule) :
        Sym[k]^r (Fin 2 → k) ⊗[k] Sym[k]^r (Fin 2 → k))
    change (Representation.tprod (symDetRep k r 0) (symDetRep k r m) g x) =
      ((detPowChar k (r + m) g : kˣ) : k) • x
    rw [← hc, map_smul, hv₀_act g, smul_smul, mul_comm, ← smul_smul]
  exact ⟨S, hSimp, hEq⟩

/-- Over $G_p$, $V_{(r, r)}(m)|_{G_p}$ contains a $1$-dimensional simple subrepresentation
isomorphic to $\det^{r+m}$ inside its socle `TauCeti.socle`. -/
theorem det_subrep_le_socle_piSymDetRepFinTwo (Fq k : Type) (p : ℕ) [Fact p.Prime]
    [Field Fq] [CharP Fq p] [Algebra (ZMod p) Fq]
    [Field k] [Algebra (ZMod p) k] [Algebra Fq k] [IsScalarTower (ZMod p) Fq k]
    (r : ℕ) (m : ℤ) :
    let ρ : Representation k (GL (Fin 2) (ZMod p))
        (⨂[k] i : Fin 2, Sym[k]^(![r, r] i) (Fin 2 → k)) :=
      (piSymDetRep Fq k p ![r, r] m).comp (resGLHom p Fq)
    ∃ M : Submodule k[GL (Fin 2) (ZMod p)] ρ.asModule,
      M ≤ TauCeti.socle k[GL (Fin 2) (ZMod p)] ρ.asModule ∧
        IsSimpleModule k[GL (Fin 2) (ZMod p)] M ∧
          ∃ S : Subrepresentation ρ,
            M = S.asSubmodule ∧
              Nonempty (S.toRepresentation.Equiv (Representation.ofLinearCharacter
                ((detPowChar k (r + m)).comp (resGLHom p k)))) := by
  intro ρ
  let eRes := resPiSymDetRepFinTwoEquiv Fq k p r r m
  let eTwist := charTwistTprodRightEquiv ((detPowChar k m).comp (resGLHom p k))
    ((TauCeti.symPowerRep k 2 r).comp (resGLHom p k))
    ((TauCeti.symPowerRep k 2 r).comp (resGLHom p k))
  let eGL : ρ.Equiv
      ((Representation.tprod (symDetRep k r 0) (symDetRep k r m)).comp (resGLHom p k)) :=
    eRes.trans <| eTwist.symm.trans <|
      Representation.Equiv.mk (LinearEquiv.refl k _) fun g ↦ TensorProduct.ext' fun u v ↦ by
        simp [Representation.tprod_apply, symDetRep_zero]
  obtain ⟨S0, _, ⟨hS0_eq⟩⟩ := exists_det_subrepresentation_tprod_symDetRep k r m
  let S : Subrepresentation ρ :=
    { toSubmodule := S0.toSubmodule.map eGL.symm.toLinearMap
      apply_mem_toSubmodule := fun g _ ⟨x, hx, hx_eq⟩ ↦
        ⟨Representation.tprod (symDetRep k r 0) (symDetRep k r m) (resGLHom p k g) x,
          S0.apply_mem_toSubmodule (resGLHom p k g) hx,
          by
            rw [← hx_eq]
            exact Representation.IntertwiningMap.isIntertwining _ ρ
              eGL.symm.toIntertwiningMap g x⟩ }
  let hlin : S0.toSubmodule ≃ₗ[k] S.toSubmodule :=
    S0.toSubmodule.equivMapOfInjective eGL.symm.toLinearMap eGL.symm.injective
  have hS0_fin : Module.finrank k S0.toSubmodule = 1 := by
    rw [hS0_eq.toLinearEquiv.finrank_eq, Module.finrank_self]
  have hS_irr : S.toRepresentation.IsIrreducible :=
    Representation.isIrreducible_of_finrank_eq_one S.toRepresentation
      ((hlin.finrank_eq.symm).trans hS0_fin)
  have hSimp_sub : IsSimpleModule k[GL (Fin 2) (ZMod p)] S.asSubmodule := by
    have hSimp_mod : IsSimpleModule k[GL (Fin 2) (ZMod p)] S.toRepresentation.asModule :=
      (Representation.irreducible_iff_isSimpleModule_asModule _).mp hS_irr
    let eMod : S.toRepresentation.asModule ≃ₗ[k[GL (Fin 2) (ZMod p)]] S.asSubmodule :=
      { toFun := fun v ↦ S.asModuleEquivAsSubmodule v
        invFun := fun v ↦ S.asModuleEquivAsSubmodule.symm v
        left_inv := fun v ↦ S.asModuleEquivAsSubmodule.symm_apply_apply v
        right_inv := fun v ↦ S.asModuleEquivAsSubmodule.apply_symm_apply v
        map_add' := fun u v ↦ S.asModuleEquivAsSubmodule.map_add u v
        map_smul' := fun r v ↦ S.asModuleEquivAsSubmodule.map_smul r v }
    exact (LinearEquiv.isSimpleModule_iff eMod).mp hSimp_mod
  have hS0_act : ∀ (g : GL (Fin 2) (ZMod p)) (v : S0.toSubmodule),
      (S0.toRepresentation (resGLHom p k g) v :
          Sym[k]^r (Fin 2 → k) ⊗[k] Sym[k]^r (Fin 2 → k)) =
        ((Representation.tprod (symDetRep k r 0) (symDetRep k r m)) (resGLHom p k g)) v.1 :=
    fun _ _ ↦ rfl
  have hS_act : ∀ (g : GL (Fin 2) (ZMod p)) (w : S.toSubmodule),
      (S.toRepresentation g w : ⨂[k] i : Fin 2, Sym[k]^(![r, r] i) (Fin 2 → k)) =
        ρ g w.1 :=
    fun _ _ ↦ rfl
  have hlin_coe : ∀ v : S0.toSubmodule,
      (hlin v : ⨂[k] i : Fin 2, Sym[k]^(![r, r] i) (Fin 2 → k)) =
        eGL.symm.toLinearMap v.1 :=
    Submodule.coe_equivMapOfInjective_apply eGL.symm.toLinearMap eGL.symm.injective
      S0.toSubmodule
  let eS : Representation.Equiv (S0.toRepresentation.comp (resGLHom p k)) S.toRepresentation :=
    Representation.Equiv.mk hlin fun g ↦ LinearMap.ext fun ⟨x, hx⟩ ↦ Subtype.ext <| by
      have heq := LinearMap.congr_fun (eGL.symm.toIntertwiningMap.isIntertwining' g) x
      change (hlin (S0.toRepresentation (resGLHom p k g) ⟨x, hx⟩) :
            ⨂[k] i : Fin 2, Sym[k]^(![r, r] i) (Fin 2 → k)) =
        (S.toRepresentation g (hlin ⟨x, hx⟩) :
          ⨂[k] i : Fin 2, Sym[k]^(![r, r] i) (Fin 2 → k))
      rw [hlin_coe, hS0_act g ⟨x, hx⟩, hS_act g, hlin_coe]
      exact heq
  have hEq : Nonempty (S.toRepresentation.Equiv
      (Representation.ofLinearCharacter ((detPowChar k (r + m)).comp (resGLHom p k)))) := by
    refine ⟨eS.symm.trans ?_⟩
    rw [← Representation.ofLinearCharacter_comp]
    exact hS0_eq.res (resGLHom p k)
  exact ⟨S.asSubmodule, TauCeti.le_socle hSimp_sub, hSimp_sub, S, rfl, hEq⟩

end SocleEmbedding

end Papers.arxiv_2405_20007

end
