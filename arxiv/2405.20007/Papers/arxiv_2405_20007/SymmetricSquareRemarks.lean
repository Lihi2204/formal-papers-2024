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

public import PaperLib.RepresentationTheory.Tensor.BinarySquare
public import Papers.arxiv_2405_20007.SocleEmbedding
public import TauCeti.RepresentationTheory.Tensor.Square

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Papers.arxiv_2405_20007.SquareTrace
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NormalForm
import TauCeti.LinearAlgebra.SymmetricPower.Algebra
import TauCeti.LinearAlgebra.TensorSquare
import TauCeti.RepresentationTheory.ClassicalGroups.Diagonal
import TauCeti.RepresentationTheory.ClassicalGroups.ExteriorPower
import TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.Basic
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RepresentationTheory.Tensor.Power

/-!
# Symmetric/Exterior Square Remarks and Open Conjecture (Section 5)

This module formalizes the proved remarks and open conjecture predicate from Section 5
(Conclusion, lines 535–537) of Shubhanshi Gupta, *"On the restriction of some irreducible mod $p$
representations"* (`arXiv:2405.20007`):

* `symDetSquareConjecture`, `symDetSquareConjecture_def`: canonical `Prop` predicate stating the
  Section 5 open conjecture $\mathrm{Sym}^2(V_r) \otimes \det \cong \mathrm{Alt}^2(V_{r+1})$ for
  $0 \le r < p - 1$ (without proving or axiomatizing it).
* `tprod_self_equiv_symSquare_prod_altSquare`: for $p \ne 2$ (more generally, any field $k$ with
  $(2 : k) \ne 0$), $V_r \otimes V_r \cong \mathrm{Sym}^2(V_r) \oplus \mathrm{Alt}^2(V_r)$ as
  $\mathrm{GL}_2(k)$-representations (and upon restriction to $G_p$).
* `omegaDetPow_mem_symmetricTensors_of_even`, `omegaDetPow_mem_antisymmetricTensors_of_odd`,
  `detSubrep_le_symSquare_of_even`, `detSubrep_le_altSquare_of_odd`: parity membership showing that
  the $1$-dimensional subrepresentation $\det^r \le V_r \otimes V_r$ constructed in Section 3.2
  lies inside $\mathrm{Sym}^2(V_r)$ when $r$ is even and inside $\mathrm{Alt}^2(V_r)$ when $r$ is
  odd.
* `finrank_symSquare_charTwist_det_eq_altSquare`: both $\mathrm{Sym}^2(V_r) \otimes \det$ and
  $\mathrm{Alt}^2(V_{r+1})$ have dimension $\frac{(r+1)(r+2)}{2}$.
* `char_symSquare_charTwist_det_eq_altSquare`, `char_res_symSquare_charTwist_det_eq_altSquare`:
  equality of their ordinary characters over $\mathrm{GL}_2(k)$ (and $G_p$) in arbitrary
  characteristic.
-/

public section

namespace Papers.arxiv_2405_20007

open Matrix
open scoped MonoidAlgebra TensorProduct

section OpenConjecture

/-- **Section 5 Conjecture (Gupta, L535–536).**
For a prime $p$ and $0 \le r < p - 1$, over every algebraically closed field $k$ of characteristic
$p$, $\mathrm{Sym}^2(V_r) \otimes \det \cong \mathrm{Alt}^2(V_{r+1})$ as $G_p$-representations.
Stated strictly as a `Prop` predicate without proof or axiom. -/
def symDetSquareConjecture (p : ℕ) [Fact p.Prime] (r : ℕ) (_hr : r + 1 < p) : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k p] [Algebra (ZMod p) k],
    Nonempty (Representation.Equiv
      ((Representation.charTwist (detPowChar k 1)
        ((symDetRep k r 0).symmetricPower 2)).comp (resGLHom p k))
      (((symDetRep k (r + 1) 0).exteriorPower 2).comp (resGLHom p k)))

@[simp]
theorem symDetSquareConjecture_def (p : ℕ) [Fact p.Prime] (r : ℕ) (hr : r + 1 < p) :
    symDetSquareConjecture p r hr ↔
      ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k p] [Algebra (ZMod p) k],
        Nonempty (Representation.Equiv
          ((Representation.charTwist (detPowChar k 1)
            ((symDetRep k r 0).symmetricPower 2)).comp (resGLHom p k))
          (((symDetRep k (r + 1) 0).exteriorPower 2).comp (resGLHom p k))) :=
  Iff.rfl

end OpenConjecture

section TensorSquareSplitting

/-- **Section 5 splitting (Gupta, L535).**
Whenever $(2 : k) \neq 0$, $V_r \otimes V_r \cong \mathrm{Sym}^2(V_r) \oplus \mathrm{Alt}^2(V_r)$ as
$\mathrm{GL}_2(k)$-representations (and by restriction over $G_p$). -/
theorem tprod_self_equiv_symSquare_prod_altSquare (k : Type) [Field k] (h2 : (2 : k) ≠ 0)
    (r : ℕ) :
    let _ : Invertible (2 : k) := invertibleOfNonzero h2
    Nonempty (Representation.Equiv
      ((symDetRep k r 0).tprod (symDetRep k r 0))
      (((symDetRep k r 0).symmetricPower 2).prod ((symDetRep k r 0).exteriorPower 2))) := by
  intro _
  exact ⟨Representation.tprodSelfEquivSymmetricExterior (symDetRep k r 0)⟩

/-- Restriction to $G_p$ of the splitting
$V_r \otimes V_r \cong \mathrm{Sym}^2(V_r) \oplus \mathrm{Alt}^2(V_r)$ away from $p = 2$. -/
theorem res_tprod_self_equiv_symSquare_prod_altSquare (p : ℕ) (k : Type) [Field k]
    [Algebra (ZMod p) k] (h2 : (2 : k) ≠ 0) (r : ℕ) :
    let _ : Invertible (2 : k) := invertibleOfNonzero h2
    Nonempty (Representation.Equiv
      (Representation.tprod ((symDetRep k r 0).comp (resGLHom p k))
        ((symDetRep k r 0).comp (resGLHom p k)))
      (Representation.prod (((symDetRep k r 0).symmetricPower 2).comp (resGLHom p k))
        (((symDetRep k r 0).exteriorPower 2).comp (resGLHom p k)))) := by
  intro _
  let ρ : Representation k (GL (Fin 2) (ZMod p)) (Sym[k]^r (Fin 2 → k)) :=
    (symDetRep k r 0).comp (resGLHom p k)
  let e1 : (ρ.tprod ρ).Equiv ((ρ.symmetricPower 2).prod (ρ.exteriorPower 2)) :=
    Representation.tprodSelfEquivSymmetricExterior ρ
  let eSym : (ρ.symmetricPower 2).Equiv
      (((symDetRep k r 0).symmetricPower 2).comp (resGLHom p k)) :=
    Representation.Equiv.mk (LinearEquiv.refl k _) fun g ↦ LinearMap.ext fun x ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.refl_apply,
        MonoidHom.comp_apply, Representation.symmetricPower_apply]
      rfl
  let eAlt : (ρ.exteriorPower 2).Equiv
      (((symDetRep k r 0).exteriorPower 2).comp (resGLHom p k)) :=
    Representation.Equiv.mk (LinearEquiv.refl k _) fun g ↦ LinearMap.ext fun x ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.refl_apply,
        MonoidHom.comp_apply, Representation.exteriorPower_apply]
      rfl
  let e2 : (Representation.prod (ρ.symmetricPower 2) (ρ.exteriorPower 2)).Equiv
      (Representation.prod (((symDetRep k r 0).symmetricPower 2).comp (resGLHom p k))
        (((symDetRep k r 0).exteriorPower 2).comp (resGLHom p k))) :=
    Representation.Equiv.mk (eSym.toLinearEquiv.prodCongr eAlt.toLinearEquiv) fun g ↦
      LinearMap.ext fun p ↦ Prod.ext
        (Representation.IntertwiningMap.isIntertwining _ _ eSym.toIntertwiningMap g p.1)
        (Representation.IntertwiningMap.isIntertwining _ _ eAlt.toIntertwiningMap g p.2)
  exact ⟨e1.trans e2⟩

end TensorSquareSplitting

section ParitySubrepresentation

/-- Linear isomorphism identifying $\mathrm{Homog}_r(k[X, Y])^{\otimes 2}$ with
$\mathrm{Sym}^r(k^2)^{\otimes 2}$. -/
@[expose]
noncomputable def polyToSymTprodEquiv (k : Type) [Field k] (r : ℕ) :
    (↥(MvPolynomial.homogeneousSubmodule (Fin 2) k r) ⊗[k]
        ↥(MvPolynomial.homogeneousSubmodule (Fin 2) k r)) ≃ₗ[k]
      (Sym[k]^r (Fin 2 → k) ⊗[k] Sym[k]^r (Fin 2 → k)) :=
  TensorProduct.congr (symPowerEquivHomogPoly k r).symm (symPowerEquivHomogPoly k r).symm

private theorem polyToSymTprodEquiv_comm (k : Type) [Field k] (r : ℕ)
    (z : ↥(MvPolynomial.homogeneousSubmodule (Fin 2) k r) ⊗[k]
      ↥(MvPolynomial.homogeneousSubmodule (Fin 2) k r)) :
    TensorProduct.comm k (Sym[k]^r (Fin 2 → k)) (Sym[k]^r (Fin 2 → k))
        (polyToSymTprodEquiv k r z) =
      polyToSymTprodEquiv k r
        (TensorProduct.comm k ↥(MvPolynomial.homogeneousSubmodule (Fin 2) k r)
          ↥(MvPolynomial.homogeneousSubmodule (Fin 2) k r) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul _ _ => rfl
  | add _ _ hx hy => simp only [map_add, hx, hy]

private theorem omegaDetPowHomog_comm (k : Type) [Field k] (r : ℕ) :
    TensorProduct.comm k ↥(MvPolynomial.homogeneousSubmodule (Fin 2) k r)
        ↥(MvPolynomial.homogeneousSubmodule (Fin 2) k r) (omegaDetPowHomog k r) =
      ((-1 : k) ^ r) • omegaDetPowHomog k r := by
  rw [omegaDetPowHomog_def, map_sum]
  have hterm : ∀ i : Fin (r + 1),
      TensorProduct.comm k ↥(MvPolynomial.homogeneousSubmodule (Fin 2) k r)
          ↥(MvPolynomial.homogeneousSubmodule (Fin 2) k r)
          (((-1 : k) ^ i.1 * (r.choose i.1 : k)) •
            (polyMonomial k r i ⊗ₜ[k] polyMonomial k r ⟨r - i.1, by omega⟩)) =
        ((-1 : k) ^ r) •
          (((-1 : k) ^ (r - i.1) * (r.choose (r - i.1) : k)) •
            (polyMonomial k r ⟨r - i.1, by omega⟩ ⊗ₜ[k]
              polyMonomial k r ⟨r - (r - i.1), by omega⟩)) := by
    intro i
    have hi_le : i.1 ≤ r := Nat.le_of_lt_succ i.2
    have hsub : (⟨r - (r - i.1), by omega⟩ : Fin (r + 1)) = i := Fin.ext <| by dsimp; omega
    rw [map_smul, TensorProduct.comm_tmul, smul_smul, hsub, Nat.choose_symm hi_le]
    congr 1
    calc (-1 : k) ^ i.1 * (r.choose i.1 : k)
        = (-1 : k) ^ (r + (r - i.1)) * (r.choose i.1 : k) := by
          congr 1
          have hpar : (-1 : k) ^ (r + (r - i.1)) = (-1 : k) ^ (2 * (r - i.1) + i.1) := by
            congr 1; omega
          rw [hpar, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
      _ = (-1 : k) ^ r * ((-1 : k) ^ (r - i.1) * (r.choose i.1 : k)) := by
          rw [pow_add]; ring
  simp_rw [hterm, ← Finset.smul_sum]
  congr 1
  let e : Equiv.Perm (Fin (r + 1)) :=
    { toFun := fun i ↦ ⟨r - i.1, by omega⟩
      invFun := fun i ↦ ⟨r - i.1, by omega⟩
      left_inv := fun i ↦ Fin.ext <| by dsimp; omega
      right_inv := fun i ↦ Fin.ext <| by dsimp; omega }
  exact Fintype.sum_bijective e e.bijective _ _ fun _ ↦ rfl

/-- **Section 5 parity remark (Gupta, L535), symmetric case.**
When $r$ is even, the $\det^r$-spanning vector $(X \otimes Y - Y \otimes X)^r \in V_r \otimes V_r$
lies in `TauCeti.symmetricTensors k (Sym[k]^r (Fin 2 → k))`. -/
theorem omegaDetPow_mem_symmetricTensors_of_even (k : Type) [Field k] {r : ℕ} (hr : Even r) :
    polyToSymTprodEquiv k r (omegaDetPowHomog k r) ∈
      TauCeti.symmetricTensors k (Sym[k]^r (Fin 2 → k)) := by
  rw [TauCeti.mem_symmetricTensors, polyToSymTprodEquiv_comm, omegaDetPowHomog_comm,
    hr.neg_one_pow, one_smul]

/-- **Section 5 parity remark (Gupta, L535), antisymmetric case.**
When $r$ is odd, the $\det^r$-spanning vector $(X \otimes Y - Y \otimes X)^r \in V_r \otimes V_r$
lies in `TauCeti.antisymmetricTensors k (Sym[k]^r (Fin 2 → k))`. -/
theorem omegaDetPow_mem_antisymmetricTensors_of_odd (k : Type) [Field k] {r : ℕ} (hr : Odd r) :
    polyToSymTprodEquiv k r (omegaDetPowHomog k r) ∈
      TauCeti.antisymmetricTensors k (Sym[k]^r (Fin 2 → k)) := by
  rw [TauCeti.mem_antisymmetricTensors, polyToSymTprodEquiv_comm, omegaDetPowHomog_comm,
    hr.neg_one_pow, neg_one_smul, map_neg]

private theorem symPowerEquivHomogPoly_intertwining (k : Type) [Field k] (r : ℕ)
    (g : GL (Fin 2) k) (x : Sym[k]^r(Fin 2 → k)) :
    symPowerEquivHomogPoly k r (symDetRep k r 0 g x) =
      polySymDetRep k r 0 g (symPowerEquivHomogPoly k r x) := by
  have hlin : (symPowerEquivHomogPoly k r : _ →ₗ[k] _).comp (symDetRep k r 0 g) =
      (polySymDetRep k r 0 g).comp (symPowerEquivHomogPoly k r : _ →ₗ[k] _) := by
    apply SymmetricPower.ext
    intro v
    apply Subtype.ext
    change (symPowerEquivHomogPoly k r (symDetRep k r 0 g (⨂ₛ[k] i, v i)) :
        MvPolynomial (Fin 2) k) =
      (polySymDetRep k r 0 g (symPowerEquivHomogPoly k r (⨂ₛ[k] i, v i)) :
        MvPolynomial (Fin 2) k)
    rw [symDetRep_zero, coe_polySymDetRep_apply, detPowChar_zero, MonoidHom.one_apply,
      Units.val_one, one_smul]
    change (symPowerEquivHomogPoly k r
        ((TauCeti.stdRep k 2).symmetricPower r g (⨂ₛ[k] i, v i)) : MvPolynomial (Fin 2) k) =
      polyActionAlgHom k g
        (symPowerEquivHomogPoly k r (⨂ₛ[k] i, v i) : MvPolynomial (Fin 2) k)
    rw [Representation.symmetricPower_apply_tprod]
    simp only [TauCeti.stdRep_apply_apply]
    rw [coe_symPowerEquivHomogPoly_tprod, coe_symPowerEquivHomogPoly_tprod, map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [map_sum, map_smul, polyActionAlgHom_X, Matrix.mulVec, dotProduct, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, mul_comm (v i l)]
  exact LinearMap.congr_fun hlin x

private theorem polyToSymTprodEquiv_omega_act (k : Type) [Field k] (r : ℕ)
    (g : GL (Fin 2) k) :
    ((symDetRep k r 0).tprod (symDetRep k r 0)) g
        (polyToSymTprodEquiv k r (omegaDetPowHomog k r)) =
      ((detPowChar k r g : kˣ) : k) • polyToSymTprodEquiv k r (omegaDetPowHomog k r) := by
  have hint_symm (P : ↥(MvPolynomial.homogeneousSubmodule (Fin 2) k r)) :
      symDetRep k r 0 g ((symPowerEquivHomogPoly k r).symm P) =
        (symPowerEquivHomogPoly k r).symm (polySymDetRep k r 0 g P) :=
    (symPowerEquivHomogPoly k r).injective <| by
      rw [LinearEquiv.apply_symm_apply, symPowerEquivHomogPoly_intertwining,
        LinearEquiv.apply_symm_apply]
  have hact_tprod (z : ↥(MvPolynomial.homogeneousSubmodule (Fin 2) k r) ⊗[k]
      ↥(MvPolynomial.homogeneousSubmodule (Fin 2) k r)) :
      ((symDetRep k r 0).tprod (symDetRep k r 0)) g (polyToSymTprodEquiv k r z) =
        polyToSymTprodEquiv k r (((polySymDetRep k r 0).tprod (polySymDetRep k r 0)) g z) := by
    induction z using TensorProduct.inductionOn with
    | add _ _ hx hy => simp only [map_add, hx, hy]
    | tmul _ _ =>
      simp only [polyToSymTprodEquiv, Representation.tprod_apply, TensorProduct.congr_tmul,
        TensorProduct.map_tmul, hint_symm]
  have hpoly : ((polySymDetRep k r 0).tprod (polySymDetRep k r 0)) g (omegaDetPowHomog k r) =
      ((detPowChar k r g : kˣ) : k) • omegaDetPowHomog k r := by
    let ι := (MvPolynomial.homogeneousSubmodule (Fin 2) k r).subtype
    obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective ι (Submodule.ker_subtype _)
    have hinj : Function.Injective (TensorProduct.map ι ι) :=
      Function.HasLeftInverse.injective ⟨TensorProduct.map π π, fun z ↦ by
        change (TensorProduct.map π π ∘ₗ TensorProduct.map ι ι) z = z
        rw [← TensorProduct.map_comp, hπ, TensorProduct.map_id, LinearMap.id_apply]⟩
    apply hinj
    let pX : MvPolynomial (Fin 2) k := MvPolynomial.X 0
    let pY : MvPolynomial (Fin 2) k := MvPolynomial.X 1
    let ω₀ : MvPolynomial (Fin 2) k ⊗[k] MvPolynomial (Fin 2) k := pX ⊗ₜ[k] pY - pY ⊗ₜ[k] pX
    let act := Algebra.TensorProduct.map (polyActionAlgHom k g) (polyActionAlgHom k g)
    have hact_map (z : ↥(MvPolynomial.homogeneousSubmodule (Fin 2) k r) ⊗[k]
        ↥(MvPolynomial.homogeneousSubmodule (Fin 2) k r)) :
        TensorProduct.map ι ι (((polySymDetRep k r 0).tprod (polySymDetRep k r 0)) g z) =
          act (TensorProduct.map ι ι z) := by
      induction z using TensorProduct.inductionOn with
      | add _ _ hx hy => simp only [map_add, hx, hy]
      | tmul _ _ =>
        simp only [Representation.tprod_apply, TensorProduct.map_tmul, ι, Submodule.coe_subtype,
          coe_polySymDetRep_apply, detPowChar_zero, MonoidHom.one_apply, Units.val_one, one_smul,
          act, Algebra.TensorProduct.map_tmul]
    have htmul_pow (u v : MvPolynomial (Fin 2) k) (n : ℕ) :
        (u ⊗ₜ[k] v) ^ n = (u ^ n) ⊗ₜ[k] (v ^ n) := by
      induction n with
      | zero => rw [pow_zero, pow_zero, pow_zero]; rfl
      | succ _ ih => rw [pow_succ, ih, Algebra.TensorProduct.tmul_mul_tmul, pow_succ, pow_succ]
    have hmap_omega : TensorProduct.map ι ι (omegaDetPowHomog k r) = ω₀ ^ r := by
      rw [show ω₀ = pX ⊗ₜ[k] pY - pY ⊗ₜ[k] pX from rfl, sub_eq_add_neg, add_comm, add_pow,
        Finset.sum_range, omegaDetPowHomog_def, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, TensorProduct.map_tmul]
      have h1 : (-(pY ⊗ₜ[k] pX)) ^ i.1 =
          ((-1 : k) ^ i.1) • ((pY ^ i.1) ⊗ₜ[k] (pX ^ i.1)) := by
        rw [neg_eq_neg_one_mul, mul_pow, htmul_pow]
        have hcast : (-1 : MvPolynomial (Fin 2) k ⊗[k] MvPolynomial (Fin 2) k) ^ i.1 =
            algebraMap k _ ((-1 : k) ^ i.1) := by simp only [map_pow, map_neg, map_one]
        rw [hcast, Algebra.smul_def]
      have hm1 : (ι (polyMonomial k r i)) = pX ^ (r - i.1) * pY ^ i.1 := by
        simp [ι, pX, pY, coe_polyMonomial]
      have hm2 : (ι (polyMonomial k r ⟨r - i.1, by omega⟩)) = pX ^ i.1 * pY ^ (r - i.1) := by
        have hsub : r - (r - i.1) = i.1 := by omega
        simp [ι, pX, pY, coe_polyMonomial, hsub]
      rw [hm1, hm2, h1, htmul_pow]
      have hcastC : ((r.choose i.1 : ℕ) : MvPolynomial (Fin 2) k ⊗[k] MvPolynomial (Fin 2) k) =
          algebraMap k _ (r.choose i.1 : k) := by simp only [map_natCast]
      rw [hcastC, mul_comm _ (algebraMap k _ (r.choose i.1 : k)), ← Algebra.smul_def,
        Algebra.smul_mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, smul_smul]
      congr 1
      · ring
      · congr 1; exact mul_comm _ _
    have hact_ω₀ : act ω₀ = ((Matrix.GeneralLinearGroup.det g : kˣ) : k) • ω₀ := by
      let a : k := (g : Matrix (Fin 2) (Fin 2) k) 0 0
      let b : k := (g : Matrix (Fin 2) (Fin 2) k) 0 1
      let c : k := (g : Matrix (Fin 2) (Fin 2) k) 1 0
      let d : k := (g : Matrix (Fin 2) (Fin 2) k) 1 1
      have hX : polyActionAlgHom k g pX = a • pX + c • pY := by
        simp [pX, pY, polyActionAlgHom_X, Fin.sum_univ_two, a, c]
      have hY : polyActionAlgHom k g pY = b • pX + d • pY := by
        simp [pX, pY, polyActionAlgHom_X, Fin.sum_univ_two, b, d]
      have hdet : ((Matrix.GeneralLinearGroup.det g : kˣ) : k) = a * d - b * c := by
        simp [Matrix.GeneralLinearGroup.det, Matrix.det_fin_two, a, b, c, d]
      simp only [act, ω₀, map_sub, Algebra.TensorProduct.map_tmul, hX, hY, hdet,
        TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.smul_tmul',
        TensorProduct.tmul_smul, smul_sub, sub_smul, smul_add, smul_smul]
      rw [mul_comm b a, mul_comm d c, mul_comm d a, mul_comm c b]
      abel
    rw [hact_map, map_smul, hmap_omega, map_pow, hact_ω₀, smul_pow]
    congr 1
    simp only [detPowChar_apply, zpow_natCast, Units.val_pow_eq_pow_val]
  rw [hact_tprod, hpoly, map_smul]

/-- The $1$-dimensional determinant subrepresentation $\det^r$ generated by
$(X \otimes Y - Y \otimes X)^r$ inside $V_r \otimes V_r$ is contained in
$\mathrm{Sym}^2(V_r)$ when $r$ is even. -/
theorem detSubrep_le_symSquare_of_even (k : Type) [Field k] {r : ℕ} (hr : Even r) :
    let ω := polyToSymTprodEquiv k r (omegaDetPowHomog k r)
    ω ≠ 0 ∧ ∃ S : Subrepresentation ((symDetRep k r 0).tprod (symDetRep k r 0)),
      S.toSubmodule = k ∙ ω ∧
        S ≤ Representation.symmetricTensorsSubrep (symDetRep k r 0) := by
  intro ω
  have hmem : ω ∈ (Representation.symmetricTensorsSubrep (symDetRep k r 0)).toSubmodule := by
    rw [Subrepresentation.mem_toSubmodule, Representation.mem_symmetricTensorsSubrep_iff]
    have hs := omegaDetPow_mem_symmetricTensors_of_even k hr
    rwa [TauCeti.mem_symmetricTensors] at hs
  have hω : ω ≠ 0 := fun h ↦ omegaDetPowHomog_ne_zero k r
    ((polyToSymTprodEquiv k r).injective (by simpa [ω] using h))
  let S : Subrepresentation ((symDetRep k r 0).tprod (symDetRep k r 0)) :=
    { toSubmodule := k ∙ ω
      apply_mem_toSubmodule := fun g _ hx ↦ by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
        rw [map_smul, polyToSymTprodEquiv_omega_act k r g, smul_smul]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self ω) }
  refine ⟨hω, S, rfl, fun x hx ↦ ?_⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (show x ∈ k ∙ ω from hx)
  exact (Representation.symmetricTensorsSubrep (symDetRep k r 0)).toSubmodule.smul_mem c hmem

/-- The $1$-dimensional determinant subrepresentation $\det^r$ generated by
$(X \otimes Y - Y \otimes X)^r$ inside $V_r \otimes V_r$ is contained in
$\mathrm{Alt}^2(V_r)$ when $r$ is odd. -/
theorem detSubrep_le_altSquare_of_odd (k : Type) [Field k] {r : ℕ} (hr : Odd r) :
    let ω := polyToSymTprodEquiv k r (omegaDetPowHomog k r)
    ω ≠ 0 ∧ ∃ S : Subrepresentation ((symDetRep k r 0).tprod (symDetRep k r 0)),
      S.toSubmodule = k ∙ ω ∧
        S ≤ Representation.antisymmetricTensorsSubrep (symDetRep k r 0) := by
  intro ω
  have hmem : ω ∈ (Representation.antisymmetricTensorsSubrep (symDetRep k r 0)).toSubmodule := by
    rw [Subrepresentation.mem_toSubmodule, Representation.mem_antisymmetricTensorsSubrep_iff]
    have ha := omegaDetPow_mem_antisymmetricTensors_of_odd k hr
    rwa [TauCeti.mem_antisymmetricTensors] at ha
  have hω : ω ≠ 0 := fun h ↦ omegaDetPowHomog_ne_zero k r
    ((polyToSymTprodEquiv k r).injective (by simpa [ω] using h))
  let S : Subrepresentation ((symDetRep k r 0).tprod (symDetRep k r 0)) :=
    { toSubmodule := k ∙ ω
      apply_mem_toSubmodule := fun g _ hx ↦ by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
        rw [map_smul, polyToSymTprodEquiv_omega_act k r g, smul_smul]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self ω) }
  refine ⟨hω, S, rfl, fun x hx ↦ ?_⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (show x ∈ k ∙ ω from hx)
  exact (Representation.antisymmetricTensorsSubrep (symDetRep k r 0)).toSubmodule.smul_mem c hmem

end ParitySubrepresentation

section DimensionsAndCharacters

/-- **Section 5 dimension equality (Gupta, L537).**
Both $\mathrm{Sym}^2(V_r) \otimes \det$ and $\mathrm{Alt}^2(V_{r+1})$ have dimension
$\frac{(r+1)(r+2)}{2}$. -/
theorem finrank_symSquare_charTwist_det_eq_altSquare (k : Type) [Field k] (r : ℕ) :
    Module.finrank k (Sym[k]^2 (Sym[k]^r (Fin 2 → k))) = (r + 1) * (r + 2) / 2 ∧
      Module.finrank k (⋀[k]^2 (Sym[k]^(r + 1) (Fin 2 → k))) = (r + 1) * (r + 2) / 2 := by
  rw [SymmetricPower.finrank_eq, exteriorPower.finrank_eq, finrank_symPowerFinTwo,
    finrank_symPowerFinTwo, Nat.multichoose_eq, show r + 1 + 2 - 1 = r + 2 by omega,
    show r + 1 + 1 = r + 2 by omega, Nat.choose_two_right, show r + 2 - 1 = r + 1 by omega]
  exact ⟨Nat.mul_comm (r + 2) (r + 1) ▸ rfl, Nat.mul_comm (r + 2) (r + 1) ▸ rfl⟩

private theorem polySymDetRep_upperTriangular_basis_action (k : Type) [Field k] (r : ℕ)
    (g : GL (Fin 2) k) (hg : (g : Matrix (Fin 2) (Fin 2) k) 1 0 = 0) (j : Fin (r + 1)) :
    ∃ c : Fin (r + 1) → k,
      polySymDetRep k r 0 g (polyMonomialBasis k r j) =
        (((g : Matrix (Fin 2) (Fin 2) k) 0 0) ^ (r - j.1) *
            ((g : Matrix (Fin 2) (Fin 2) k) 1 1) ^ j.1) • polyMonomialBasis k r j +
          ∑ i ∈ Finset.univ.filter (· < j), c i • polyMonomialBasis k r i := by
  classical
  let a := (g : Matrix (Fin 2) (Fin 2) k) 0 0
  let b := (g : Matrix (Fin 2) (Fin 2) k) 0 1
  let d := (g : Matrix (Fin 2) (Fin 2) k) 1 1
  let c : Fin (r + 1) → k := fun i ↦
    a ^ (r - j.1) * (j.1.choose i.1 : k) * b ^ (j.1 - i.1) * d ^ i.1
  refine ⟨c, ?_⟩
  apply Subtype.ext
  rw [polyMonomialBasis_apply, coe_polySymDetRep_apply, detPowChar_zero, MonoidHom.one_apply,
    Units.val_one, one_smul, coe_polyMonomial, map_mul, map_pow, map_pow]
  simp only [polyActionAlgHom_X, Fin.sum_univ_two, hg, zero_smul, add_zero]
  change (a • MvPolynomial.X 0) ^ (r - j.1) *
      (b • MvPolynomial.X 0 + d • MvPolynomial.X 1) ^ j.1 = _
  rw [smul_pow, add_comm (b • MvPolynomial.X 0), add_pow, Finset.mul_sum, Finset.sum_range_succ]
  conv_lhs => arg 1; rw [← Fin.sum_univ_eq_sum_range]
  simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one,
    smul_pow, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, coe_polyMonomial, smul_smul,
    Submodule.coe_add, SetLike.val_smul, Submodule.coe_sum, polyMonomialBasis_apply]
  rw [add_comm]
  congr 1
  · simp only [Algebra.smul_def, map_mul, map_pow]; ring
  · refine Finset.sum_bij (fun i _ ↦ ⟨i.1, by omega⟩)
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr i.2⟩)
      (fun i₁ _ i₂ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun i hi ↦ ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      fun i _ ↦ ?_
    have hi_le : i.1 < j.1 := i.2
    have hpow0 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ (r - j.1) *
        ((MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ (j.1 - i.1) *
          (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ i.1) =
        (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ (r - i.1) *
          (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ i.1 := by
      rw [← mul_assoc, ← pow_add]; congr 2; omega
    dsimp only [c]
    simp only [Algebra.smul_def, map_mul, map_pow, map_natCast]
    rw [← hpow0]
    ring

/-- **Section 5 character equality over $\mathrm{GL}_2(k)$ (Gupta, L537).**
Whenever $k$ is algebraically closed, the ordinary characters of
$\mathrm{Sym}^2(V_r) \otimes \det$ and $\mathrm{Alt}^2(V_{r+1})$ agree on every
$g \in \mathrm{GL}_2(k)$ in every characteristic (including $\mathrm{char}(k) = 2$). -/
theorem char_symSquare_charTwist_det_eq_altSquare (k : Type) [Field k] [IsAlgClosed k]
    (r : ℕ) :
    (Representation.charTwist (detPowChar k 1)
        ((symDetRep k r 0).symmetricPower 2)).character =
      ((symDetRep k (r + 1) 0).exteriorPower 2).character := by
  ext g
  have hchar_tri (h : GL (Fin 2) k) (hh : (h : Matrix (Fin 2) (Fin 2) k) 1 0 = 0) :
      (Representation.charTwist (detPowChar k 1)
          ((symDetRep k r 0).symmetricPower 2)).character h =
        ((symDetRep k (r + 1) 0).exteriorPower 2).character h := by
    let a := (h : Matrix (Fin 2) (Fin 2) k) 0 0
    let d := (h : Matrix (Fin 2) (Fin 2) k) 1 1
    let b1 : Module.Basis (Fin (r + 1)) k (Sym[k]^r (Fin 2 → k)) :=
      (polyMonomialBasis k r).map (symPowerEquivHomogPoly k r).symm
    let b2 : Module.Basis (Fin (r + 2)) k (Sym[k]^(r + 1) (Fin 2 → k)) :=
      (polyMonomialBasis k (r + 1)).map (symPowerEquivHomogPoly k (r + 1)).symm
    have hact_b (m : ℕ) (j : Fin (m + 1)) : ∃ c : Fin (m + 1) → k,
        symDetRep k m 0 h ((polyMonomialBasis k m).map (symPowerEquivHomogPoly k m).symm j) =
          (a ^ (m - j.1) * d ^ j.1) •
            ((polyMonomialBasis k m).map (symPowerEquivHomogPoly k m).symm j) +
            ∑ i ∈ Finset.univ.filter (· < j),
              c i • ((polyMonomialBasis k m).map (symPowerEquivHomogPoly k m).symm i) := by
      obtain ⟨c, hc⟩ := polySymDetRep_upperTriangular_basis_action k m h hh j
      refine ⟨c, (symPowerEquivHomogPoly k m).injective ?_⟩
      simp only [Module.Basis.map_apply]
      rw [symPowerEquivHomogPoly_intertwining, LinearEquiv.apply_symm_apply, hc,
        map_add, map_smul, map_sum, LinearEquiv.apply_symm_apply]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, LinearEquiv.apply_symm_apply]
    have htr_sym := trace_symSquare_upperTriangular b1 (symDetRep k r 0 h)
      (fun j ↦ a ^ (r - j.1) * d ^ j.1) (hact_b r)
    have htr_alt := trace_altSquare_upperTriangular b2 (symDetRep k (r + 1) 0 h)
      (fun j ↦ a ^ (r + 1 - j.1) * d ^ j.1) (hact_b (r + 1))
    rw [Representation.char_charTwist, Representation.character,
      Representation.symmetricPower_apply, htr_sym, Representation.character,
      Representation.exteriorPower_apply, htr_alt]
    have hdet : ((detPowChar k 1 h : kˣ) : k) = a * d := by
      simp [detPowChar_apply, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two,
        hh, a, d]
    rw [hdet, Finset.mul_sum]
    let e : {p : Fin (r + 1) × Fin (r + 1) // p.1 ≤ p.2} ≃
        {p : Fin (r + 2) × Fin (r + 2) // p.1 < p.2} :=
      { toFun := fun p ↦ ⟨(p.1.1.castSucc, p.1.2.succ), Nat.lt_succ_of_le p.2⟩
        invFun := fun p ↦
          ⟨(⟨p.1.1.1, lt_of_lt_of_le p.2 (Nat.le_of_lt_succ p.1.2.2)⟩,
            ⟨p.1.2.1 - 1, lt_of_lt_of_le
              (Nat.pred_lt_of_lt (lt_of_le_of_lt (Nat.zero_le _) p.2))
              (Nat.le_of_lt_succ p.1.2.2)⟩),
            Nat.le_pred_of_lt p.2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext rfl))
        right_inv := fun ⟨⟨_, _⟩, hij⟩ ↦
          Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext (Nat.sub_add_cancel
            (lt_of_le_of_lt (Nat.zero_le _) hij)))) }
    refine Fintype.sum_equiv e _ _ fun ⟨⟨i, j⟩, hij⟩ ↦ ?_
    dsimp only [e]
    have hij_le : i.1 ≤ r := Nat.le_of_lt_succ i.2
    have hjj_le : j.1 ≤ r := Nat.le_of_lt_succ j.2
    have hpow_a : a * (a ^ (r - i.1) * a ^ (r - j.1)) =
        a ^ (r + 1 - i.1) * a ^ (r + 1 - (j.1 + 1)) := by
      rw [← mul_assoc, ← pow_succ', show r - i.1 + 1 = r + 1 - i.1 by omega,
        ← pow_add, ← pow_add]
      congr 1; omega
    have hpow_d : d * (d ^ i.1 * d ^ j.1) = d ^ i.1 * d ^ (j.1 + 1) := by
      rw [← mul_assoc, mul_comm d (d ^ i.1), mul_assoc, ← pow_succ']
    calc (a * d) * (a ^ (r - i.1) * d ^ i.1 * (a ^ (r - j.1) * d ^ j.1))
        = (a * (a ^ (r - i.1) * a ^ (r - j.1))) * (d * (d ^ i.1 * d ^ j.1)) := by ring
      _ = (a ^ (r + 1 - i.1) * a ^ (r + 1 - (j.1 + 1))) * (d ^ i.1 * d ^ (j.1 + 1)) := by
          rw [hpow_a, hpow_d]
      _ = a ^ (r + 1 - i.1) * d ^ i.1 * (a ^ (r + 1 - (j.1 + 1)) * d ^ (j.1 + 1)) := by ring
  let M : Matrix (Fin 2) (Fin 2) k := g
  by_cases hg : M ∈ Set.range (Matrix.scalar (Fin 2))
  · have hmem : g ∈ MonoidHom.range (Matrix.GeneralLinearGroup.scalar (Fin 2) (R := k)) := by
      rw [← Matrix.GeneralLinearGroup.center_eq_range_scalar]
      exact Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mpr hg
    obtain ⟨a, ha⟩ := MonoidHom.mem_range.mp hmem
    exact hchar_tri g (by rw [← ha]; simp)
  · have hsplits : M.charpoly.Splits := IsAlgClosed.splits M.charpoly
    have hmonic : M.charpoly.Monic := Matrix.charpoly_monic M
    have hdeg : M.charpoly.natDegree = 2 := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hcard : M.charpoly.roots.card = 2 := by
      rw [IsAlgClosed.card_roots_eq_natDegree, hdeg]
    obtain ⟨α, β, hroots⟩ := Multiset.card_eq_two.mp hcard
    have htrace : M.trace = α + β := by
      rw [Matrix.trace_eq_neg_charpoly_nextCoeff,
        hsplits.nextCoeff_eq_neg_sum_roots_of_monic hmonic, hroots]
      simp
    have hdet : M.det = α * β := by
      rw [Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin,
        hsplits.coeff_zero_eq_prod_roots_of_monic hmonic, hdeg, hroots]
      simp
    have hdet0 : M.det ≠ 0 := by
      rw [← Matrix.GeneralLinearGroup.val_det_apply]
      exact (Matrix.GeneralLinearGroup.det g).ne_zero
    let uα : kˣ := Units.mk0 α fun h ↦ hdet0 (by rw [hdet, h, zero_mul])
    let uβ : kˣ := Units.mk0 β fun h ↦ hdet0 (by rw [hdet, h, mul_zero])
    by_cases hu : uα = uβ
    · have heq : α = β := congrArg Units.val hu
      have htr : M.trace = 2 * (uα : k) := by rw [htrace, ← heq, two_mul]; rfl
      have hdt : M.det = (uα : k) * (uα : k) := by rw [hdet, ← heq]; rfl
      obtain ⟨c, hc⟩ := isConj_iff.mp (TauCeti.isConj_jordanGL_one_of_trace_of_det hg htr hdt)
      rw [← Representation.char_conj _ g c, ← Representation.char_conj _ g c, hc]
      exact hchar_tri (TauCeti.jordanGL uα 1) (by rw [TauCeti.coe_jordanGL]; simp)
    · obtain ⟨c, hc⟩ := isConj_iff.mp (TauCeti.isConj_diagGL_of_trace_of_det hu htrace hdet)
      rw [← Representation.char_conj _ g c, ← Representation.char_conj _ g c, hc]
      exact hchar_tri (TauCeti.diagGL ![uα, uβ]) (by simp [TauCeti.diagGL_apply])

/-- Restriction of `char_symSquare_charTwist_det_eq_altSquare` to
$G_p = \mathrm{GL}_2(\mathbb{F}_p)$ in arbitrary characteristic. -/
theorem char_res_symSquare_charTwist_det_eq_altSquare (p : ℕ) (k : Type) [Field k]
    [IsAlgClosed k] [Algebra (ZMod p) k] (r : ℕ) :
    Representation.character ((Representation.charTwist (detPowChar k 1)
        ((symDetRep k r 0).symmetricPower 2)).comp (resGLHom p k)) =
      Representation.character
        (((symDetRep k (r + 1) 0).exteriorPower 2).comp (resGLHom p k)) := by
  funext g
  exact congrFun (char_symSquare_charTwist_det_eq_altSquare k r) (resGLHom p k g)

end DimensionsAndCharacters

end Papers.arxiv_2405_20007

end
