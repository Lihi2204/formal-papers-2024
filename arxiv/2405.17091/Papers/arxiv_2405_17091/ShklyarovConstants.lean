module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Rarovskii, "Non-invertible
   quasihomogeneous singularities and their Landau-Ginzburg orbifolds", arXiv:2405.17091,
   https://arxiv.org/abs/2405.17091v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Singularity.QuasihomogeneousNonDegeneracy
public import PaperLib.AlgebraicGeometry.SingularityTheory.MilnorAlgebra
public import Papers.arxiv_2405_17091.DifferenceClifford

import PaperLib.AlgebraicGeometry.SingularityTheory.WeightedJacobian
import TauCeti.LinearAlgebra.ExteriorAlgebra.AlgebraMapInv
import TauCeti.RingTheory.MvPolynomial.Rescale

/-!
# Shklyarov's Orbifold Structure Constants

This module formalizes Shklyarov's orbifold Jacobian structure constants $\sigma_{g,h}$ and their
exact evaluation for a $\mathbb{Z}/2\mathbb{Z}$ involution flipping two coordinates from Section 8
of Anton Rarovskii, *Non-invertible quasihomogeneous singularities and their Landau-Ginzburg
orbifolds* (`arXiv:2405.17091v2`, updated 2025-07-18), under standard Lean axioms.

## Main declarations

- `fixedSet`, `nonFixedSet`, `mem_fixedSet_iff`, `mem_nonFixedSet_iff`, `FixedVar`, `embedFixed`,
  `fixedRestrict`, `fixedLocusRestrictAlgHom`, `fixedLocusRestrict_embedFixed`: fixed and
  non-fixed coordinate index sets, coordinate inclusion, and fixed-locus restriction identities
  built on `MvPolynomial.fixedLocusRestrict`.
- `z2Weights`, `z2Weights_mul_self`, `nonFixedSet_z2Weights`, `nonFixedSet_one`: diagonal weights
  of the $\mathbb{Z}/2\mathbb{Z}$ involution flipping $i_0 < i_1$ and its non-fixed coordinate set.
- `milnorFixedOneEquiv`, `floorMap`, `milnorFixedOneEquiv_floorMap`: canonical $k$-algebra
  isomorphism $\mathrm{Jac}(f^{g^2}) \simeq_k \mathrm{Jac}(f)$ when $g^2 = 1$ and compatibility
  with the restriction quotient map $\lfloor - \rfloor_{gh}$.
- `shklyarovH`, `shklyarovHTwist`, `shklyarovSigma`: Shklyarov's Hessian tensor $H_f(x, g(x), x)$,
  twisted Hessian tensor $H_{f,g}(x)$, and orbifold cup-product structure constants $\sigma_{g,h}$.
- `shklyarovHTwist_z2_eq_zero`, `shklyarovSigma_z2_self`: vanishing of $H_{f,g}$ and exact
  evaluation $\sigma_{g,g} = -[A_{i_0,i_0} A_{i_1,i_1}]$ in `MilnorAlgebra f` when no monomial of
  $f$ involves both $X_{i_0}$ and $X_{i_1}$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_17091

open MvPolynomial
open scoped TensorProduct DirectSum

/-! ### Fixed-locus coordinate sets, inclusions, and $\mathbb{Z}/2\mathbb{Z}$ diagonal weights -/

section FixedCoordinatesAndZ2Weights

variable {k : Type*} [Field k] {n : ℕ}

/-- Fixed coordinate indices $I_g = \{i \mid g_i = 1\}$ of a diagonal symmetry $g$. -/
noncomputable def fixedSet (g : Fin n → k) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun i ↦ g i = 1

/-- Definitional expansion of `fixedSet`. -/
theorem fixedSet_def (g : Fin n → k) [DecidablePred fun i ↦ g i = 1] :
    fixedSet g = Finset.univ.filter fun i ↦ g i = 1 := by
  unfold fixedSet; ext i; simp

/-- Membership in `fixedSet g` holds if and only if $g_i = 1$. -/
@[simp, grind =]
theorem mem_fixedSet_iff {g : Fin n → k} {i : Fin n} :
    i ∈ fixedSet g ↔ g i = 1 := by
  classical simp [fixedSet]

/-- Non-fixed coordinate indices $I_g^c = \{i \mid g_i \ne 1\}$ of a diagonal symmetry $g$. -/
noncomputable def nonFixedSet (g : Fin n → k) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun i ↦ g i ≠ 1

/-- Definitional expansion of `nonFixedSet`. -/
theorem nonFixedSet_def (g : Fin n → k) [DecidablePred fun i ↦ g i ≠ 1] :
    nonFixedSet g = Finset.univ.filter fun i ↦ g i ≠ 1 := by
  unfold nonFixedSet; ext i; simp

/-- Membership in `nonFixedSet g` holds if and only if $g_i \ne 1$. -/
@[simp, grind =]
theorem mem_nonFixedSet_iff {g : Fin n → k} {i : Fin n} :
    i ∈ nonFixedSet g ↔ g i ≠ 1 := by
  classical simp [nonFixedSet]

/-- Coordinate subtype `{i : Fin n // g i = 1}` indexing the fixed subspace $\mathrm{Fix}(g)$. -/
abbrev FixedVar (g : Fin n → k) : Type := {i : Fin n // g i = 1}

/-- Inclusion $k$-algebra homomorphism $k[\mathrm{Fix}(g)] \hookrightarrow k[x_0, \dots, x_{n-1}]$.
-/
noncomputable def embedFixed (g : Fin n → k) :
    MvPolynomial (FixedVar g) k →ₐ[k] MvPolynomial (Fin n) k :=
  rename Subtype.val

/-- Definitional expansion of `embedFixed`. -/
theorem embedFixed_def (g : Fin n → k) : embedFixed g = rename Subtype.val := by rfl

/-- Evaluation of `embedFixed` on a fixed-locus coordinate generator $X_j$. -/
@[simp, grind =]
theorem embedFixed_X (g : Fin n → k) (j : FixedVar g) :
    embedFixed g (X j) = X j.1 :=
  rename_X Subtype.val j

/-- Restricted polynomial $f^g = f|_{\mathrm{Fix}(g)} \in k[\mathrm{Fix}(g)]$, reusing
`MvPolynomial.fixedLocusRestrict`. -/
noncomputable abbrev fixedRestrict (g : Fin n → k) (f : MvPolynomial (Fin n) k) :
    MvPolynomial (FixedVar g) k :=
  MvPolynomial.fixedLocusRestrict g f

/-- Definitional expansion of `fixedRestrict`. -/
theorem fixedRestrict_def (g : Fin n → k) (f : MvPolynomial (Fin n) k) :
    fixedRestrict g f = MvPolynomial.fixedLocusRestrict g f := by rfl

/-- Bundled $k$-algebra homomorphism $p \mapsto p|_{\mathrm{Fix}(g)}$ induced by
`MvPolynomial.fixedLocusRestrict`. -/
noncomputable def fixedLocusRestrictAlgHom (g : Fin n → k) :
    MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (FixedVar g) k where
  toFun := MvPolynomial.fixedLocusRestrict g
  map_one' := fixedLocusRestrict_one g
  map_mul' := fixedLocusRestrict_mul g
  map_zero' := fixedLocusRestrict_zero g
  map_add' := fixedLocusRestrict_add g
  commutes' c := by rw [algebraMap_eq, algebraMap_eq, fixedLocusRestrict_C]

/-- Pointwise evaluation of `fixedLocusRestrictAlgHom` equals `MvPolynomial.fixedLocusRestrict`. -/
@[simp, grind =]
theorem fixedLocusRestrictAlgHom_apply (g : Fin n → k) (p : MvPolynomial (Fin n) k) :
    fixedLocusRestrictAlgHom g p = MvPolynomial.fixedLocusRestrict g p := by rfl

/-- Restricting an embedded fixed-locus polynomial recovers the original polynomial:
$(r \circ \iota)|_{\mathrm{Fix}(g)} = r$. -/
@[simp]
theorem fixedLocusRestrict_embedFixed (g : Fin n → k) (r : MvPolynomial (FixedVar g) k) :
    MvPolynomial.fixedLocusRestrict g (embedFixed g r) = r := by
  change (fixedLocusRestrictAlgHom g).comp (embedFixed g) r = r
  suffices h : (fixedLocusRestrictAlgHom g).comp (embedFixed g) = AlgHom.id k _ by
    rw [h, AlgHom.id_apply]
  exact algHom_ext fun j ↦ by simp [embedFixed_X, fixedLocusRestrict_X_of_eq_one j.2]

/-- Diagonal weights of the $\mathbb{Z}/2\mathbb{Z}$ involution flipping coordinates $i_0$ and
$i_1$, sending $i_0, i_1 \mapsto -1$ and all other coordinates to $1$. -/
def z2Weights (i₀ i₁ : Fin n) : Fin n → k :=
  fun j ↦ if j = i₀ ∨ j = i₁ then -1 else 1

/-- Definitional expansion of `z2Weights`. -/
theorem z2Weights_def (i₀ i₁ : Fin n) :
    z2Weights (k := k) i₀ i₁ = fun j ↦ if j = i₀ ∨ j = i₁ then -1 else 1 := by rfl

/-- Pointwise evaluation of `z2Weights`. -/
@[simp, grind =]
theorem z2Weights_apply (i₀ i₁ j : Fin n) :
    z2Weights (k := k) i₀ i₁ j = if j = i₀ ∨ j = i₁ then -1 else 1 := by rfl

/-- Pointwise square of `z2Weights` is the identity weight vector $1$. -/
@[simp]
theorem z2Weights_mul_self (i₀ i₁ : Fin n) :
    z2Weights (k := k) i₀ i₁ * z2Weights (k := k) i₀ i₁ = 1 := by
  ext j; simp only [Pi.mul_apply, Pi.one_apply, z2Weights_apply]; split_ifs <;> ring

/-- For $i_0 < i_1$ in characteristic zero, the non-fixed coordinate set of `z2Weights i₀ i₁` is
the pair $\{i_0, i_1\}$. -/
theorem nonFixedSet_z2Weights [CharZero k] {i₀ i₁ : Fin n} (_hi : i₀ < i₁) :
    nonFixedSet (z2Weights (k := k) i₀ i₁) = {i₀, i₁} := by
  ext j
  simp only [mem_nonFixedSet_iff, z2Weights_apply, Finset.mem_insert, Finset.mem_singleton]
  have hneg : (-1 : k) ≠ 1 := fun h ↦
    two_ne_zero (α := k) (by linear_combination -h)
  split_ifs with h <;> simp [h, hneg]

/-- The identity symmetry $1 : \mathrm{Fin}\,n \to k$ has empty non-fixed coordinate set. -/
@[simp]
theorem nonFixedSet_one : nonFixedSet (1 : Fin n → k) = ∅ := by ext j; simp

end FixedCoordinatesAndZ2Weights

/-! ### Shklyarov's Hessian tensors and structure constants $\sigma_{g,h}$ -/

section ShklyarovConstants

variable {k : Type*} [Field k] {n : ℕ}

/-- Canonical $k$-algebra isomorphism $\mathrm{Jac}(f^{g^2}) \simeq_k \mathrm{Jac}(f)$ when
$g^2 = 1$. -/
noncomputable def milnorFixedOneEquiv {g : Fin n → k} (hgg : g * g = 1)
    (f : MvPolynomial (Fin n) k) :
    MilnorAlgebra (fixedRestrict (g * g) f) ≃ₐ[k] MilnorAlgebra f := by
  let e : FixedVar (g * g) ≃ Fin n :=
    ⟨Subtype.val, fun i ↦ ⟨i, congr_fun hgg i⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hren : rename e (fixedRestrict (g * g) f) = f := by
    change (rename e).comp (fixedLocusRestrictAlgHom (g * g)) f = f
    have hcomp : (rename e).comp (fixedLocusRestrictAlgHom (g * g)) =
        AlgHom.id k (MvPolynomial (Fin n) k) :=
      algHom_ext fun i ↦ by
        simp [fixedLocusRestrictAlgHom_apply, fixedLocusRestrict_X_of_eq_one (congr_fun hgg i), e]
    rw [hcomp, AlgHom.id_apply]
  have hren_symm : rename e.symm f = fixedRestrict (g * g) f := by
    conv_lhs => rw [← hren]
    rw [rename_rename, Equiv.symm_comp_self, rename_id, AlgHom.id_apply]
  let fwd : MilnorAlgebra (fixedRestrict (g * g) f) →ₐ[k] MilnorAlgebra f :=
    RingTheory.liftMilnor (MvPolynomial.pderiv (R := k)) _
      ((mkMilnor f).comp (rename e)) fun j ↦ by
        rw [AlgHom.comp_apply, ← pderiv_rename e.injective, hren]
        exact RingTheory.mkMilnor_derivation _ f (e j)
  let bwd : MilnorAlgebra f →ₐ[k] MilnorAlgebra (fixedRestrict (g * g) f) :=
    RingTheory.liftMilnor (MvPolynomial.pderiv (R := k)) f
      ((mkMilnor (fixedRestrict (g * g) f)).comp (rename e.symm)) fun i ↦ by
        rw [AlgHom.comp_apply, ← pderiv_rename e.symm.injective, hren_symm]
        exact RingTheory.mkMilnor_derivation _ (fixedRestrict (g * g) f) (e.symm i)
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · refine RingTheory.milnorAlgebra_algHom_ext (algHom_ext fun i ↦ ?_)
    change fwd (bwd (mkMilnor f (X i))) = mkMilnor f (X i)
    rw [RingTheory.liftMilnor_mkMilnor, AlgHom.comp_apply, rename_X,
      RingTheory.liftMilnor_mkMilnor, AlgHom.comp_apply, rename_X, e.apply_symm_apply]
  · refine RingTheory.milnorAlgebra_algHom_ext (algHom_ext fun j ↦ ?_)
    change bwd (fwd (mkMilnor _ (X j))) = mkMilnor _ (X j)
    rw [RingTheory.liftMilnor_mkMilnor, AlgHom.comp_apply, rename_X,
      RingTheory.liftMilnor_mkMilnor, AlgHom.comp_apply, rename_X, e.symm_apply_apply]

/-- Shklyarov's Hessian tensor
$H_f(\mathbf{x}, g(\mathbf{x}), \mathbf{x}) \in k[\mathbf{x}] \otimes_k
(\Lambda(k^n) \mathbin{{}^g\otimes_k} \Lambda(k^n))$. -/
noncomputable def shklyarovH (g : Fin n → k) (f : MvPolynomial (Fin n) k) :
    MvPolynomial (Fin n) k ⊗[k] ExteriorSuperTensor k n :=
  ∑ i : Fin n, ∑ j ∈ Finset.Iic i,
    shklyarovHessianCoeff g f j i ⊗ₜ[k]
      (ExteriorAlgebra.ι k (Pi.basisFun k (Fin n) i) ᵍ⊗ₜ[k]
        ExteriorAlgebra.ι k (Pi.basisFun k (Fin n) j))

/-- Definitional expansion of `shklyarovH`. -/
theorem shklyarovH_def (g : Fin n → k) (f : MvPolynomial (Fin n) k) :
    shklyarovH g f =
      ∑ i : Fin n, ∑ j ∈ Finset.Iic i,
        shklyarovHessianCoeff g f j i ⊗ₜ[k]
          (ExteriorAlgebra.ι k (Pi.basisFun k (Fin n) i) ᵍ⊗ₜ[k]
            ExteriorAlgebra.ι k (Pi.basisFun k (Fin n) j)) := by rfl

/-- Shklyarov's twisted Hessian tensor
$H_{f,g}(\mathbf{x}) \in k[\mathbf{x}] \otimes_k \Lambda(k^n)$. -/
noncomputable def shklyarovHTwist (g : Fin n → k) (f : MvPolynomial (Fin n) k) :
    MvPolynomial (Fin n) k ⊗[k] ExteriorAlgebra k (Fin n → k) := by
  classical
  exact ∑ i ∈ nonFixedSet g, ∑ j ∈ (nonFixedSet g).filter (· < i),
    ((1 - g j)⁻¹ • aeval (Sum.elim X (fun m ↦ if g m = 1 then X m else 0))
      (diffDeriv j (aeval (Sum.elim X (fun m ↦ C (g m) * X m)) (diffDeriv i f)))) ⊗ₜ[k]
      (ExteriorAlgebra.ι k (Pi.basisFun k (Fin n) j) *
        ExteriorAlgebra.ι k (Pi.basisFun k (Fin n) i))

/-- Definitional expansion of `shklyarovHTwist`. -/
theorem shklyarovHTwist_def (g : Fin n → k) [DecidablePred fun m ↦ g m = 1]
    (f : MvPolynomial (Fin n) k) :
    shklyarovHTwist g f =
      ∑ i ∈ nonFixedSet g, ∑ j ∈ (nonFixedSet g).filter (· < i),
        ((1 - g j)⁻¹ • aeval (Sum.elim X (fun m ↦ if g m = 1 then X m else 0))
          (diffDeriv j (aeval (Sum.elim X (fun m ↦ C (g m) * X m)) (diffDeriv i f)))) ⊗ₜ[k]
          (ExteriorAlgebra.ι k (Pi.basisFun k (Fin n) j) *
            ExteriorAlgebra.ι k (Pi.basisFun k (Fin n) i)) := by
  unfold shklyarovHTwist
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 3
  refine algHom_ext fun v ↦ ?_
  cases v with
  | inl m => simp
  | inr m => simp only [aeval_X, Sum.elim_inr]; split_ifs <;> rfl

/-- Restriction quotient map $\lfloor - \rfloor_{gh} : k[\mathbf{x}] \to \mathrm{Jac}(f^{gh})$. -/
noncomputable def floorMap (gh : Fin n → k) (f : MvPolynomial (Fin n) k) :
    MvPolynomial (Fin n) k →ₐ[k] MilnorAlgebra (fixedRestrict gh f) :=
  (mkMilnor (fixedRestrict gh f)).comp (fixedLocusRestrictAlgHom gh)

/-- Definitional expansion of `floorMap`. -/
theorem floorMap_def (gh : Fin n → k) (f : MvPolynomial (Fin n) k) :
    floorMap gh f = (mkMilnor (fixedRestrict gh f)).comp (fixedLocusRestrictAlgHom gh) := by rfl

/-- Pointwise evaluation of `floorMap`. -/
@[simp, grind =]
theorem floorMap_apply (gh : Fin n → k) (f p : MvPolynomial (Fin n) k) :
    floorMap gh f p = mkMilnor (fixedRestrict gh f) (MvPolynomial.fixedLocusRestrict gh p) := by
  rfl

/-- Under `milnorFixedOneEquiv`, `mkMilnor _ (fixedLocusRestrict (g * g) p)` for $g^2 = 1$
identifies with `mkMilnor f p`. -/
@[simp]
theorem milnorFixedOneEquiv_mkMilnor_fixedLocusRestrict {g : Fin n → k} (hgg : g * g = 1)
    (f p : MvPolynomial (Fin n) k) :
    milnorFixedOneEquiv hgg f
      (mkMilnor (fixedRestrict (g * g) f) (MvPolynomial.fixedLocusRestrict (g * g) p)) =
      mkMilnor f p := by
  let e : FixedVar (g * g) ≃ Fin n :=
    ⟨Subtype.val, fun i ↦ ⟨i, congr_fun hgg i⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hcomp : (rename e).comp (fixedLocusRestrictAlgHom (g * g)) =
      AlgHom.id k (MvPolynomial (Fin n) k) :=
    algHom_ext fun i ↦ by
      simp [fixedLocusRestrictAlgHom_apply, fixedLocusRestrict_X_of_eq_one (congr_fun hgg i), e]
  change RingTheory.liftMilnor (MvPolynomial.pderiv (R := k)) _ _ _
    (mkMilnor _ (fixedLocusRestrictAlgHom (g * g) p)) = mkMilnor f p
  rw [RingTheory.liftMilnor_mkMilnor, AlgHom.comp_apply]
  exact congrArg (mkMilnor f) (AlgHom.congr_fun hcomp p)

/-- Under `milnorFixedOneEquiv`, the restriction quotient map $\lfloor p \rfloor_{g^2}$ for
$g^2 = 1$ identifies with `mkMilnor f p`. -/
theorem milnorFixedOneEquiv_floorMap {g : Fin n → k} (hgg : g * g = 1)
    (f p : MvPolynomial (Fin n) k) :
    milnorFixedOneEquiv hgg f (floorMap (g * g) f p) = mkMilnor f p :=
  milnorFixedOneEquiv_mkMilnor_fixedLocusRestrict hgg f p

/-- Shklyarov's orbifold cup-product structure constant $\sigma_{g,h} \in \mathrm{Jac}(f^{gh})$.
-/
noncomputable def shklyarovSigma (g h : Fin n → k) (f : MvPolynomial (Fin n) k) :
    MilnorAlgebra (fixedRestrict (g * h) f) :=
  if hle : (nonFixedSet (g * h)).card ≤ (nonFixedSet g).card + (nonFixedSet h).card ∧
      2 ∣ ((nonFixedSet g).card + (nonFixedSet h).card - (nonFixedSet (g * h)).card) then
    let _ := hle
    let d := ((nonFixedSet g).card + (nonFixedSet h).card - (nonFixedSet (g * h)).card) / 2
    let Htot : MilnorAlgebra (fixedRestrict (g * h) f) ⊗[k] ExteriorSuperTensor k n :=
      Algebra.TensorProduct.map (floorMap (g * h) f) (AlgHom.id k _) (shklyarovH g f) +
      Algebra.TensorProduct.map (floorMap (g * h) f) (GradedTensorProduct.includeLeft _ _)
        (shklyarovHTwist g f) +
      Algebra.TensorProduct.map (floorMap (g * h) f) (GradedTensorProduct.includeRight _ _)
        (Algebra.TensorProduct.map (rescale g) (AlgHom.id k _) (shklyarovHTwist h f))
    let q : ExteriorAlgebra k (Fin n → k) ⊗[k] ExteriorAlgebra k (Fin n → k) :=
      exteriorSet k (nonFixedSet g) ⊗ₜ[k] exteriorSet k (nonFixedSet h)
    let uq : MilnorAlgebra (fixedRestrict (g * h) f) ⊗[k] ExteriorAlgebra k (Fin n → k) :=
      TensorProduct.map LinearMap.id ((shklyarovUpsilon k n).flip q) (Htot ^ d)
    (d.factorial : k)⁻¹ •
      ((TensorProduct.rid k _).toLinearMap
        ((((Pi.basisFun k (Fin n)).ExteriorAlgebra.coord (nonFixedSet (g * h))).lTensor _) uq))
  else 0

/-- Vanishing of Shklyarov's twisted Hessian tensor $H_{f,g}$ for the $\mathbb{Z}/2\mathbb{Z}$
involution $g$ flipping $i_0 < i_1$ when no monomial of $f$ contains both $X_{i_0}$ and $X_{i_1}$.
-/
theorem shklyarovHTwist_z2_eq_zero [CharZero k] {i₀ i₁ : Fin n} (hi : i₀ < i₁)
    {f : MvPolynomial (Fin n) k} (hf_disj : ∀ d ∈ f.support, d i₀ = 0 ∨ d i₁ = 0) :
    shklyarovHTwist (z2Weights (k := k) i₀ i₁) f = 0 := by
  classical
  let g := z2Weights (k := k) i₀ i₁
  have hnf : nonFixedSet g = {i₀, i₁} := nonFixedSet_z2Weights hi
  have hfilt0 : (nonFixedSet g).filter (· < i₀) = ∅ := by
    rw [hnf]; ext m
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
      iff_false, not_and]
    rintro (rfl | rfl) <;> [exact lt_irrefl _; exact hi.not_gt]
  have hfilt1 : (nonFixedSet g).filter (· < i₁) = {i₀} := by
    rw [hnf]; ext m
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hm, hlt⟩ ↦ ?_, fun hm ↦ by subst hm; exact ⟨Or.inl rfl, hi⟩⟩
    rcases hm with rfl | rfl <;> [rfl; exact absurd hlt (lt_irrefl _)]
  have hterm0 : diffDeriv i₀ (aeval (Sum.elim X (fun m ↦ C (g m) * X m)) (diffDeriv i₁ f)) =
      0 := by
    conv_lhs => rw [f.as_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    rcases hf_disj d hd with hd0 | hd1
    · let p := aeval (Sum.elim X (fun m ↦ C (g m) * X m))
        (diffDeriv i₁ (monomial d (f.coeff d)))
      have hp_eval : evalZeroOn ({i₀} : Set (Fin n)) p = p := by
        have hcomp : (evalZeroOn ({i₀} : Set (Fin n))).comp
            (aeval (Sum.elim X (fun m ↦ C (g m) * X m))) =
            aeval (Sum.elim (fun m ↦ if m = i₀ then 0 else X m)
              (fun m ↦ if m = i₀ then 0 else C (g m) * X m)) := by
          refine algHom_ext fun v ↦ ?_
          cases v with
          | inl m =>
            by_cases hm : m = i₀
            · subst hm; simp [evalZeroOn_X_of_mem]
            · simp [hm, evalZeroOn_X_of_notMem]
          | inr m =>
            by_cases hm : m = i₀
            · subst hm; simp [evalZeroOn_X_of_mem]
            · simp [hm, evalZeroOn_X_of_notMem]
        change (evalZeroOn ({i₀} : Set (Fin n))).comp (aeval (Sum.elim X (fun m ↦ C (g m) * X m)))
          (diffDeriv i₁ (monomial d (f.coeff d))) = p
        rw [hcomp]
        simp only [p, diffDeriv_monomial, map_mul, map_prod, map_sum, map_pow, aeval_X, aeval_C,
          algebraMap_eq, Sum.elim_inl, Sum.elim_inr]
        refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg (C (f.coeff d) * ·) ?_) ?_) ?_
        · refine Finset.prod_congr rfl fun j _ ↦ ?_
          by_cases hj : j = i₀
          · subst hj; simp [hd0]
          · simp [hj]
        · refine Finset.sum_congr rfl fun m _ ↦ ?_
          simp [hi.ne']
        · refine Finset.prod_congr rfl fun j hj ↦ ?_
          simp [(lt_trans hi (Finset.mem_Ioi.mp hj)).ne']
      have hp_zero : ∀ e ∈ p.support, e i₀ = 0 := by
        intro e he; by_contra he0
        have hcoeff : (evalZeroOn ({i₀} : Set (Fin n)) p).coeff e = 0 := by
          rw [p.as_sum, map_sum, coeff_sum]
          refine Finset.sum_eq_zero fun e' _ ↦ ?_
          by_cases he'0 : e' i₀ = 0
          · have hmem : ∀ j ∈ ({i₀} : Set (Fin n)), e' j = 0 := fun j hj ↦ by
              rw [Set.mem_singleton_iff.mp hj]; exact he'0
            rw [evalZeroOn_monomial_of_forall_notMem _ hmem, coeff_monomial]
            exact ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ he'0) he0
          · rw [evalZeroOn_monomial_of_exists_mem _ ⟨i₀, Set.mem_singleton i₀, he'0⟩]; simp
        rw [hp_eval] at hcoeff
        exact (mem_support_iff.mp he) hcoeff
      exact diffDeriv_eq_zero_of_forall_zero i₀ hp_zero
    · have hdd : diffDeriv i₁ (monomial d (f.coeff d)) = 0 := by
        rw [diffDeriv_monomial, hd1, Finset.range_zero, Finset.sum_empty, mul_zero, zero_mul]
      simp [hdd]
  rw [shklyarovHTwist_def, hnf, Finset.sum_pair hi.ne, ← hnf, hfilt0, hfilt1, Finset.sum_empty,
    Finset.sum_singleton, zero_add, hterm0, map_zero, smul_zero, TensorProduct.zero_tmul]

/-- Exact evaluation of $\sigma_{g,g}$ in `MilnorAlgebra f` for the $\mathbb{Z}/2\mathbb{Z}$
involution $g$ flipping $i_0 < i_1$ on any polynomial $f$ with no monomial containing both
$X_{i_0}$ and $X_{i_1}$. -/
theorem shklyarovSigma_z2_self [CharZero k] {i₀ i₁ : Fin n} (hi : i₀ < i₁)
    {f : MvPolynomial (Fin n) k} (hf_disj : ∀ d ∈ f.support, d i₀ = 0 ∨ d i₁ = 0) :
    milnorFixedOneEquiv (z2Weights_mul_self (k := k) i₀ i₁) f
        (shklyarovSigma (z2Weights (k := k) i₀ i₁) (z2Weights (k := k) i₀ i₁) f) =
      - mkMilnor f (shklyarovHessianCoeff (z2Weights (k := k) i₀ i₁) f i₀ i₀ *
        shklyarovHessianCoeff (z2Weights (k := k) i₀ i₁) f i₁ i₁) := by
  classical
  let g := z2Weights (k := k) i₀ i₁
  have hgg : g * g = 1 := z2Weights_mul_self i₀ i₁
  have hnf_g : nonFixedSet g = {i₀, i₁} := nonFixedSet_z2Weights hi
  have hnf_gg : nonFixedSet (g * g) = ∅ := by rw [hgg]; exact nonFixedSet_one
  have hcard_g : (nonFixedSet g).card = 2 := by rw [hnf_g, Finset.card_pair hi.ne]
  have hcard_gg : (nonFixedSet (g * g)).card = 0 := by rw [hnf_gg, Finset.card_empty]
  have hcond : (nonFixedSet (g * g)).card ≤ (nonFixedSet g).card + (nonFixedSet g).card ∧
      2 ∣ ((nonFixedSet g).card + (nonFixedSet g).card - (nonFixedSet (g * g)).card) := by
    rw [hcard_g, hcard_gg]; decide
  have hdeg : ((nonFixedSet g).card + (nonFixedSet g).card - (nonFixedSet (g * g)).card) / 2 =
      2 := by rw [hcard_g, hcard_gg]
  have htw : shklyarovHTwist g f = 0 := shklyarovHTwist_z2_eq_zero hi hf_disj
  let A (j i : Fin n) := floorMap (g * g) f (shklyarovHessianCoeff g f j i)
  let θ (m : Fin n) : ExteriorAlgebra k (Fin n → k) :=
    ExteriorAlgebra.ι k (Pi.basisFun k (Fin n) m)
  have hθ_mem (m : Fin n) : θ m ∈ ⋀[k]^1 (Fin n → k) := by
    rw [ExteriorAlgebra.exteriorPower, pow_one]; exact LinearMap.mem_range_self _ _
  have hθ2_mem (a b : Fin n) : θ a * θ b ∈ ⋀[k]^2 (Fin n → k) := by
    simpa only [one_add_one_eq_two] using SetLike.mul_mem_graded (hθ_mem a) (hθ_mem b)
  let q := exteriorSet k (nonFixedSet g) ⊗ₜ[k] exteriorSet k (nonFixedSet g)
  have hq_mem : exteriorSet k (nonFixedSet g) ∈ ⋀[k]^2 (Fin n → k) := by
    simpa [hcard_g] using exteriorSet_mem_exteriorPower k (nonFixedSet g)
  let Φ : (MilnorAlgebra (fixedRestrict (g * g) f) ⊗[k] ExteriorSuperTensor k n) →ₗ[k]
      MilnorAlgebra (fixedRestrict (g * g) f) :=
    (TensorProduct.rid k _).toLinearMap.comp
      ((((Pi.basisFun k (Fin n)).ExteriorAlgebra.coord (nonFixedSet (g * g))).lTensor _).comp
        (TensorProduct.map LinearMap.id ((shklyarovUpsilon k n).flip q)))
  have hH_eq : Algebra.TensorProduct.map (floorMap (g * g) f) (AlgHom.id k _) (shklyarovH g f) +
      Algebra.TensorProduct.map (floorMap (g * g) f) (GradedTensorProduct.includeLeft _ _)
        (shklyarovHTwist g f) +
      Algebra.TensorProduct.map (floorMap (g * g) f) (GradedTensorProduct.includeRight _ _)
        (Algebra.TensorProduct.map (rescale g) (AlgHom.id k _) (shklyarovHTwist g f)) =
      ∑ i : Fin n, ∑ j ∈ Finset.Iic i, A j i ⊗ₜ[k] (θ i ᵍ⊗ₜ[k] θ j) := by
    rw [htw, map_zero, map_zero, map_zero, add_zero, add_zero, shklyarovH, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_sum]; rfl
  have hPhi_term (i₁' j₁ i₂' j₂ : Fin n) (hj1 : j₁ ≤ i₁') (hj2 : j₂ ≤ i₂') :
      Φ ((A j₁ i₁' ⊗ₜ[k] (θ i₁' ᵍ⊗ₜ[k] θ j₁)) * (A j₂ i₂' ⊗ₜ[k] (θ i₂' ᵍ⊗ₜ[k] θ j₂))) =
        if (i₁' = i₀ ∧ i₂' = i₁ ∧ j₁ = i₀ ∧ j₂ = i₁) ∨
            (i₁' = i₁ ∧ i₂' = i₀ ∧ j₁ = i₁ ∧ j₂ = i₀) then
          -(A j₁ i₁' * A j₂ i₂') else 0 := by
    have hmul_super : ((θ i₁' ᵍ⊗ₜ[k] θ j₁ : ExteriorSuperTensor k n) * (θ i₂' ᵍ⊗ₜ[k] θ j₂)) =
        -((θ i₁' * θ i₂') ᵍ⊗ₜ[k] (θ j₁ * θ j₂)) := by
      rw [GradedTensorProduct.tmul_coe_mul_coe_tmul
        (fun d : ℕ ↦ ⋀[k]^d (Fin n → k)) (fun d : ℕ ↦ ⋀[k]^d (Fin n → k))
        (θ i₁') ⟨θ j₁, hθ_mem j₁⟩ ⟨θ i₂', hθ_mem i₂'⟩ (θ j₂),
        mul_one, uzpow_one, Units.neg_smul, one_smul]
    rw [Algebra.TensorProduct.tmul_mul_tmul, hmul_super, TensorProduct.tmul_neg]
    simp only [Φ, LinearMap.comp_apply, map_neg, TensorProduct.map_tmul, LinearMap.id_apply,
      LinearMap.flip_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap,
      TensorProduct.rid_tmul]
    rw [shklyarovUpsilon_tmul_of_mem k hq_mem (hθ2_mem j₁ j₂), hnf_g, hnf_gg,
      thetaAction_pair_exteriorSet_pair k hi, thetaAction_pair_exteriorSet_pair k hi,
      show (-1 : k) ^ (2 * 2) = 1 by norm_num, one_smul, Module.Basis.coord_apply,
      Module.Basis.exteriorAlgebra_repr_empty]
    by_cases hA1 : i₁' = i₀ ∧ i₂' = i₁
    · rcases hA1 with ⟨ha1, ha2⟩
      have hj1' : j₁ ≠ i₁ := fun h ↦ not_le_of_gt hi (ha1 ▸ h ▸ hj1)
      by_cases hB1 : j₁ = i₀ ∧ j₂ = i₁
      · rcases hB1 with ⟨hb1, hb2⟩; simp [ha1, ha2, hb1, hb2, hi.ne]
      · have hne_b : ¬(j₁ = i₁ ∧ j₂ = i₀) := fun h ↦ hj1' h.1
        rw [ha1, ha2]
        simp only [hi.ne, false_and, ↓reduceIte, hB1, hne_b, neg_one_mul, neg_zero, map_zero,
          zero_smul, true_and, false_or]
    · by_cases hA2 : i₁' = i₁ ∧ i₂' = i₀
      · rcases hA2 with ⟨ha1, ha2⟩
        have hj2' : j₂ ≠ i₁ := fun h ↦ not_le_of_gt hi (ha2 ▸ h ▸ hj2)
        by_cases hB2 : j₁ = i₁ ∧ j₂ = i₀
        · rcases hB2 with ⟨hb1, hb2⟩; simp [ha1, ha2, hb1, hb2, hi.ne']
        · have hne_b : ¬(j₁ = i₀ ∧ j₂ = i₁) := fun h ↦ hj2' h.2
          rw [ha1, ha2]
          simp only [hi.ne', false_and, ↓reduceIte, hB2, hne_b, one_mul, map_zero, zero_smul,
            neg_zero, true_and, false_or]
      · have hnone : ¬((i₁' = i₀ ∧ i₂' = i₁ ∧ j₁ = i₀ ∧ j₂ = i₁) ∨
            (i₁' = i₁ ∧ i₂' = i₀ ∧ j₁ = i₁ ∧ j₂ = i₀)) := by
          rintro (h | h) <;> [exact hA1 ⟨h.1, h.2.1⟩; exact hA2 ⟨h.1, h.2.1⟩]
        simp [hA1, hA2, hnone]
  have hPhi_sq : Φ ((∑ i : Fin n, ∑ j ∈ Finset.Iic i, A j i ⊗ₜ[k] (θ i ᵍ⊗ₜ[k] θ j)) ^ 2) =
      -((2 : k) • (A i₀ i₀ * A i₁ i₁)) := by
    rw [sq]
    simp_rw [Finset.sum_mul, Finset.mul_sum, map_sum]
    have hsum1 : ∀ i₁' : Fin n, ∀ j₁ ∈ Finset.Iic i₁',
        ∑ i₂' : Fin n, ∑ j₂ ∈ Finset.Iic i₂',
          Φ ((A j₁ i₁' ⊗ₜ[k] (θ i₁' ᵍ⊗ₜ[k] θ j₁)) * (A j₂ i₂' ⊗ₜ[k] (θ i₂' ᵍ⊗ₜ[k] θ j₂))) =
        (if i₁' = i₀ ∧ j₁ = i₀ then -(A i₀ i₀ * A i₁ i₁) else 0) +
          (if i₁' = i₁ ∧ j₁ = i₁ then -(A i₁ i₁ * A i₀ i₀) else 0) := by
      intro i₁' j₁ hj1
      have hj1_le : j₁ ≤ i₁' := Finset.mem_Iic.mp hj1
      have hterm2 : ∀ i₂' : Fin n, ∀ j₂ ∈ Finset.Iic i₂',
          Φ ((A j₁ i₁' ⊗ₜ[k] (θ i₁' ᵍ⊗ₜ[k] θ j₁)) * (A j₂ i₂' ⊗ₜ[k] (θ i₂' ᵍ⊗ₜ[k] θ j₂))) =
          (if i₁' = i₀ ∧ j₁ = i₀ ∧ i₂' = i₁ ∧ j₂ = i₁ then -(A i₀ i₀ * A i₁ i₁) else 0) +
            (if i₁' = i₁ ∧ j₁ = i₁ ∧ i₂' = i₀ ∧ j₂ = i₀ then -(A i₁ i₁ * A i₀ i₀) else 0) := by
        intro i₂' j₂ hj2
        rw [hPhi_term i₁' j₁ i₂' j₂ hj1_le (Finset.mem_Iic.mp hj2)]
        by_cases h1 : i₁' = i₀ ∧ i₂' = i₁ ∧ j₁ = i₀ ∧ j₂ = i₁
        · rcases h1 with ⟨ha1, ha2, hb1, hb2⟩; simp [ha1, ha2, hb1, hb2, hi.ne]
        · by_cases h2 : i₁' = i₁ ∧ i₂' = i₀ ∧ j₁ = i₁ ∧ j₂ = i₀
          · rcases h2 with ⟨ha1, ha2, hb1, hb2⟩; simp [ha1, ha2, hb1, hb2, hi.ne']
          · have h1' : ¬(i₁' = i₀ ∧ j₁ = i₀ ∧ i₂' = i₁ ∧ j₂ = i₁) := fun h ↦
              h1 ⟨h.1, h.2.2.1, h.2.1, h.2.2.2⟩
            have h2' : ¬(i₁' = i₁ ∧ j₁ = i₁ ∧ i₂' = i₀ ∧ j₂ = i₀) := fun h ↦
              h2 ⟨h.1, h.2.2.1, h.2.1, h.2.2.2⟩
            simp [h1, h2, h1', h2']
      rw [Finset.sum_congr rfl fun i₂' _ ↦ Finset.sum_congr rfl (hterm2 i₂')]
      simp only [Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single i₁ (fun i₂' _ hne ↦ Finset.sum_eq_zero fun j₂ _ ↦ by simp [hne])
            (fun h ↦ absurd (Finset.mem_univ i₁) h),
          Finset.sum_eq_single i₁ (fun j₂ _ hne ↦ by simp [hne])
            (fun h ↦ absurd (Finset.mem_Iic.mpr le_rfl) h)]
        by_cases h0 : i₁' = i₀ ∧ j₁ = i₀ <;> simp [h0]
      · rw [Finset.sum_eq_single i₀ (fun i₂' _ hne ↦ Finset.sum_eq_zero fun j₂ _ ↦ by simp [hne])
            (fun h ↦ absurd (Finset.mem_univ i₀) h),
          Finset.sum_eq_single i₀ (fun j₂ _ hne ↦ by simp [hne])
            (fun h ↦ absurd (Finset.mem_Iic.mpr le_rfl) h)]
        by_cases h1 : i₁' = i₁ ∧ j₁ = i₁ <;> simp [h1]
    rw [Finset.sum_congr rfl fun i₁' _ ↦ Finset.sum_congr rfl (hsum1 i₁')]
    simp only [Finset.sum_add_distrib]
    have hs1 : ∑ i₁' : Fin n, ∑ j₁ ∈ Finset.Iic i₁',
        (if i₁' = i₀ ∧ j₁ = i₀ then -(A i₀ i₀ * A i₁ i₁) else 0) = -(A i₀ i₀ * A i₁ i₁) := by
      rw [Finset.sum_eq_single i₀ (fun i₁' _ hne ↦ Finset.sum_eq_zero fun j₁ _ ↦ by simp [hne])
          (fun h ↦ absurd (Finset.mem_univ i₀) h),
        Finset.sum_eq_single i₀ (fun j₁ _ hne ↦ by simp [hne])
          (fun h ↦ absurd (Finset.mem_Iic.mpr le_rfl) h)]
      simp
    have hs2 : ∑ i₁' : Fin n, ∑ j₁ ∈ Finset.Iic i₁',
        (if i₁' = i₁ ∧ j₁ = i₁ then -(A i₁ i₁ * A i₀ i₀) else 0) = -(A i₁ i₁ * A i₀ i₀) := by
      rw [Finset.sum_eq_single i₁ (fun i₁' _ hne ↦ Finset.sum_eq_zero fun j₁ _ ↦ by simp [hne])
          (fun h ↦ absurd (Finset.mem_univ i₁) h),
        Finset.sum_eq_single i₁ (fun j₁ _ hne ↦ by simp [hne])
          (fun h ↦ absurd (Finset.mem_Iic.mpr le_rfl) h)]
      simp
    rw [hs1, hs2, mul_comm (A i₁ i₁) (A i₀ i₀), ← neg_add, ← two_smul k]
  have hsig : shklyarovSigma g g f = -(A i₀ i₀ * A i₁ i₁) := by
    rw [shklyarovSigma, dite_eq_left_iff.mpr (fun h ↦ absurd hcond h)]
    dsimp only
    rw [hdeg]
    change (((2 : ℕ).factorial : k)⁻¹) •
        Φ ((Algebra.TensorProduct.map (floorMap (g * g) f) (AlgHom.id k _) (shklyarovH g f) +
          Algebra.TensorProduct.map (floorMap (g * g) f) (GradedTensorProduct.includeLeft _ _)
            (shklyarovHTwist g f) +
          Algebra.TensorProduct.map (floorMap (g * g) f) (GradedTensorProduct.includeRight _ _)
            (Algebra.TensorProduct.map (rescale g) (AlgHom.id k _) (shklyarovHTwist g f))) ^
          2) = _
    rw [hH_eq, hPhi_sq, Nat.factorial_two, Nat.cast_two, smul_neg, smul_smul,
      inv_mul_cancel₀ two_ne_zero, one_smul]
  rw [hsig, map_neg, map_mul, milnorFixedOneEquiv_floorMap, milnorFixedOneEquiv_floorMap, map_mul]

end ShklyarovConstants

end Papers.arxiv_2405_17091
