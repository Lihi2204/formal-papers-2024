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

public import PaperLib.RepresentationTheory.Tensor.Power
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.Basic
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.RepresentationTheory.Tensor.Pi.Basic

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
import TauCeti.LinearAlgebra.SymmetricPower.Algebra
import TauCeti.RepresentationTheory.ClassicalGroups.Diagonal
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic

/-!
# Symmetric-Power Representations of $\mathrm{GL}_2(\mathbb{F}_q)$ and Frobenius Restriction

This module formalizes the representation definitions, homogeneous polynomial realization, and
restriction-to-$G_p$ equivalences from Section 2.2 ("Restriction of irreducible representations of
$G_q$ to $G_p$") of Shubhanshi Gupta, *"On the restriction of some irreducible mod $p$
representations"* (`arXiv:2405.20007`):

* `detPowChar`, `symDetRep`: the $1$-dimensional determinant power character $\det^k$ and the
  twisted symmetric-power representations $V_r(k) = \mathrm{Sym}^r(V_1) \otimes \det^k$ on
  canonical `TauCeti.symPowerRep` carriers.
* `polySymDetRep`, `symDetEquivPoly`, `polyMonomialBasis`: the explicit homogeneous-polynomial
  realization $\mathrm{Homog}_r(k[X, Y]) \otimes \det^k$ with left action
  $\begin{pmatrix} a & b \\ c & d \end{pmatrix} \cdot P(X, Y) = P(aX + cY, bX + dY)$ and
  standard basis $\{X^{r-j} Y^j\}_{0 \le j \le r}$.
* `piSymDetRep`, `resPiSymDetRep_eq`, `resPiSymDetRepFinTwoEquiv`,
  `resPiSymDetRepFinThreeEquiv`: the Frobenius-twisted tensor-product representations
  $V_{\vec{r}}(k) = \bigotimes_{i=1}^n \mathrm{Sym}^{r_i}(\overline{\mathbb{F}}_p^2)
  \otimes \det^k$
  of $G_q = \mathrm{GL}_2(\mathbb{F}_q)$ and their restriction to
  $G_p = \mathrm{GL}_2(\mathbb{F}_p)$.
-/

public section

namespace Papers.arxiv_2405_20007

open Matrix
open scoped MonoidAlgebra TensorProduct

section DeterminantAndSymmetricReps

/-- The determinant power linear character $g \mapsto (\det g)^m$ of $\mathrm{GL}_2(R)$. -/
def detPowChar (R : Type*) [CommRing R] (m : ℤ) : GL (Fin 2) R →* Rˣ where
  toFun g := (Matrix.GeneralLinearGroup.det g) ^ m
  map_one' := by simp only [map_one, _root_.one_zpow]
  map_mul' g h := by simp only [map_mul, mul_zpow]

@[simp]
theorem detPowChar_apply {R : Type*} [CommRing R] (m : ℤ) (g : GL (Fin 2) R) :
    detPowChar R m g = (Matrix.GeneralLinearGroup.det g) ^ m := by rfl

@[simp]
theorem detPowChar_zero (R : Type*) [CommRing R] : detPowChar R 0 = 1 := by
  ext g; simp only [detPowChar_apply, zpow_zero, MonoidHom.one_apply, Units.val_one]

@[simp]
theorem detPowChar_add {R : Type*} [CommRing R] (m₁ m₂ : ℤ) :
    detPowChar R (m₁ + m₂) = detPowChar R m₁ * detPowChar R m₂ := by
  ext g
  simp only [detPowChar_apply, _root_.zpow_add, MonoidHom.mul_apply, Units.val_mul]

@[simp]
theorem detPowChar_comp_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m : ℤ) :
    (detPowChar S m).comp (Matrix.GeneralLinearGroup.map f) =
      (Units.map (f : R →* S)).comp (detPowChar R m) := by
  ext g
  simp only [MonoidHom.coe_comp, Function.comp_apply, detPowChar_apply,
    Matrix.GeneralLinearGroup.map_det, ← map_zpow, Units.coe_map, MonoidHom.coe_ofClass]

@[simp]
theorem detPowChar_comp_mapGL {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (m : ℤ) :
    (detPowChar S m).comp (Matrix.SpecialLinearGroup.mapGL S (R := R)) = 1 := by
  ext g
  simp only [MonoidHom.coe_comp, Function.comp_apply, detPowChar_apply,
    Matrix.SpecialLinearGroup.det_mapGL, _root_.one_zpow, MonoidHom.one_apply, Units.val_one]

@[simp]
theorem detPowChar_comp_toGL {R : Type*} [CommRing R] (m : ℤ) :
    (detPowChar R m).comp (Matrix.SpecialLinearGroup.toGL (R := R)) = 1 := by
  ext g
  simp only [MonoidHom.coe_comp, Function.comp_apply, detPowChar_apply,
    Matrix.SpecialLinearGroup.coeToGL_det, Units.val_one, _root_.one_zpow, MonoidHom.one_apply]

/-- The twisted symmetric-power representation
$V_r(m) = \mathrm{Sym}^r(k^2) \otimes \det^m$ of $\mathrm{GL}_2(k)$. -/
noncomputable abbrev symDetRep (k : Type) [CommRing k] (r : ℕ) (m : ℤ) :
    Representation k (GL (Fin 2) k) (Sym[k]^r (Fin 2 → k)) :=
  Representation.charTwist (detPowChar k m) (TauCeti.symPowerRep k 2 r)

theorem symDetRep_zero (k : Type) [CommRing k] (r : ℕ) :
    symDetRep k r 0 = TauCeti.symPowerRep k 2 r := by
  rw [symDetRep, detPowChar_zero, Representation.charTwist_one]

theorem finrank_symPowerFinTwo (k : Type) [Field k] (r : ℕ) :
    Module.finrank k (Sym[k]^r (Fin 2 → k)) = r + 1 := by
  rw [SymmetricPower.finrank_eq, Module.finrank_fin_fun, Nat.multichoose_two]

theorem char_symDetRep_diagGL (k : Type) [Field k] (r : ℕ) (m : ℤ) (a d : kˣ) :
    (symDetRep k r m).character (TauCeti.diagGL ![a, d]) =
      ((a * d : kˣ) ^ m : kˣ) * ∑ i : Fin (r + 1), (a : k) ^ (r - i.1) * (d : k) ^ i.1 := by
  rw [symDetRep, Representation.char_charTwist, detPowChar_apply, TauCeti.det_diagGL]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    TauCeti.char_symPowerRep_diagonal, TauCeti.eval_hsymm_fin_two]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_equiv (Fin.revPerm) (fun _ ↦ by simp) fun i _ ↦ ?_
  simp only [Fin.revPerm_apply, Fin.val_rev]
  have h1 : r - (r + 1 - (i.1 + 1)) = i.1 := by omega
  have h2 : r + 1 - (i.1 + 1) = r - i.1 := by omega
  rw [h1, h2]

/-- Transport of `Representation.Equiv` through `Representation.charTwist`. -/
def equivCharTwistOfEquiv {R G V W : Type*} [CommSemiring R] [Monoid G]
    [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
    {ρ : Representation R G V} {σ : Representation R G W} (χ : G →* Rˣ) (e : ρ.Equiv σ) :
    (Representation.charTwist χ ρ).Equiv (Representation.charTwist χ σ) :=
  Representation.Equiv.mk e.toLinearEquiv fun g ↦ by
    ext v
    simp only [LinearMap.comp_apply, Representation.charTwist_apply_apply, map_smul]
    have hi := Representation.IntertwiningMap.isIntertwining ρ σ e.toIntertwiningMap g v
    exact congrArg ((χ g : R) • ·) hi

/-- Transport of `Representation.Equiv` through restriction along a monoid hom. -/
def equivComp {R G H V W : Type*} [CommSemiring R] [Monoid G] [Monoid H]
    [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
    {ρ : Representation R G V} {σ : Representation R G W} (e : ρ.Equiv σ) (f : H →* G) :
    Representation.Equiv (ρ.comp f) (σ.comp f) :=
  e.res f

end DeterminantAndSymmetricReps

section PolynomialModel

/-- Matrix substitution of variables $X \mapsto g_{00} X + g_{10} Y$,
$Y \mapsto g_{01} X + g_{11} Y$ for $g \in \mathrm{GL}_2(k)$. -/
noncomputable def polySubst (k : Type*) [CommRing k] (g : GL (Fin 2) k) :
    Fin 2 → MvPolynomial (Fin 2) k :=
  fun i ↦ ∑ j : Fin 2, (g : Matrix (Fin 2) (Fin 2) k) j i • MvPolynomial.X j

@[simp]
theorem polySubst_apply (k : Type*) [CommRing k] (g : GL (Fin 2) k) (i : Fin 2) :
    polySubst k g i = ∑ j : Fin 2, (g : Matrix (Fin 2) (Fin 2) k) j i • MvPolynomial.X j := by
  rfl

theorem polySubst_isHomogeneous (k : Type*) [CommRing k] (g : GL (Fin 2) k) (i : Fin 2) :
    (polySubst k g i).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ ↦ by
    rw [Algebra.smul_def]
    exact MvPolynomial.IsHomogeneous.C_mul (MvPolynomial.isHomogeneous_X k j) _

/-- Algebra action of $\mathrm{GL}_2(k)$ on $k[X, Y]$ via $(g \cdot P)(X, Y) = P(aX+cY, bX+dY)$. -/
noncomputable def polyActionAlgHom (k : Type*) [CommRing k] (g : GL (Fin 2) k) :
    MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k :=
  MvPolynomial.aeval (polySubst k g)

@[simp]
theorem polyActionAlgHom_X (k : Type*) [CommRing k] (g : GL (Fin 2) k) (i : Fin 2) :
    polyActionAlgHom k g (MvPolynomial.X i) =
      ∑ j : Fin 2, (g : Matrix (Fin 2) (Fin 2) k) j i • MvPolynomial.X j := by
  simp only [polyActionAlgHom, MvPolynomial.aeval_X, polySubst_apply]

theorem polyActionAlgHom_one (k : Type*) [CommRing k] :
    polyActionAlgHom k 1 = AlgHom.id k (MvPolynomial (Fin 2) k) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [polyActionAlgHom, MvPolynomial.aeval_X, polySubst, Units.val_one,
    Matrix.one_apply, AlgHom.coe_id, id_eq]
  fin_cases i <;> simp

theorem polyActionAlgHom_mul (k : Type*) [CommRing k] (g h : GL (Fin 2) k) :
    polyActionAlgHom k (g * h) = (polyActionAlgHom k g).comp (polyActionAlgHom k h) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [polyActionAlgHom, AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X,
    polySubst, Units.val_mul, Matrix.mul_apply, map_sum, map_smul, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_smul, mul_comm ((h : Matrix (Fin 2) (Fin 2) k) l i)]

theorem polyActionAlgHom_isHomogeneous (k : Type*) [CommRing k] (g : GL (Fin 2) k)
    {r : ℕ} {P : MvPolynomial (Fin 2) k} (hP : P.IsHomogeneous r) :
    (polyActionAlgHom k g P).IsHomogeneous r := by
  simpa only [polyActionAlgHom, one_mul] using
    MvPolynomial.IsHomogeneous.aeval hP (polySubst k g) (polySubst_isHomogeneous k g)

/-- Homogeneous polynomial realization of $V_r(m)$ on
`MvPolynomial.homogeneousSubmodule (Fin 2) k r` with action
$(g \cdot P)(X, Y) = (\det g)^m P(aX + cY, bX + dY)$. -/
noncomputable def polySymDetRep (k : Type*) [CommRing k] (r : ℕ) (m : ℤ) :
    Representation k (GL (Fin 2) k) ↥(MvPolynomial.homogeneousSubmodule (Fin 2) k r) :=
  Representation.charTwist (detPowChar k m)
    { toFun := fun g ↦
        { toFun := fun P ↦ ⟨polyActionAlgHom k g P.1,
            (MvPolynomial.mem_homogeneousSubmodule r _).mpr
              (polyActionAlgHom_isHomogeneous k g
                ((MvPolynomial.mem_homogeneousSubmodule r P.1).mp P.2))⟩
          map_add' := fun P Q ↦ Subtype.ext (map_add _ P.1 Q.1)
          map_smul' := fun c P ↦ Subtype.ext (map_smul _ c P.1) }
      map_one' := by
        ext P
        simp [polyActionAlgHom_one]
      map_mul' := fun g h ↦ by
        ext P
        simp [polyActionAlgHom_mul] }

@[simp]
theorem coe_polySymDetRep_apply (k : Type*) [CommRing k] (r : ℕ) (m : ℤ)
    (g : GL (Fin 2) k) (P : ↥(MvPolynomial.homogeneousSubmodule (Fin 2) k r)) :
    (polySymDetRep k r m g P : MvPolynomial (Fin 2) k) =
      ((detPowChar k m g : kˣ) : k) • polyActionAlgHom k g P.1 := by
  rw [polySymDetRep, Representation.charTwist_apply_apply]
  rfl

/-- The standard linear isomorphism from `Sym[k]^r (Fin 2 → k)` to homogeneous degree-`r`
polynomials in two variables `X = X 0`, `Y = X 1`. -/
noncomputable def symPowerEquivHomogPoly (k : Type) [CommRing k] (r : ℕ) :
    Sym[k]^r (Fin 2 → k) ≃ₗ[k] ↥(MvPolynomial.homogeneousSubmodule (Fin 2) k r) :=
  (TauCeti.SymmetricPower.equivHomogeneous r).trans
    (TauCeti.SymmetricAlgebra.homogeneousSubmoduleEquivMvPolynomial k (Fin 2 → k)
      (Pi.basisFun k (Fin 2)) r)

theorem coe_symPowerEquivHomogPoly_tprod (k : Type) [CommRing k] (r : ℕ)
    (v : Fin r → (Fin 2 → k)) :
    (symPowerEquivHomogPoly k r (⨂ₛ[k] i, v i) : MvPolynomial (Fin 2) k) =
      ∏ i : Fin r, ∑ j : Fin 2, v i j • MvPolynomial.X j := by
  rw [symPowerEquivHomogPoly, LinearEquiv.trans_apply,
    TauCeti.SymmetricPower.equivHomogeneous_tprod,
    TauCeti.SymmetricAlgebra.coe_homogeneousSubmoduleEquivMvPolynomial_apply, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [SymmetricAlgebra.equivMvPolynomial_ι]
  have hv : v i = ∑ j : Fin 2, v i j • Pi.basisFun k (Fin 2) j := by
    ext l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.basisFun_apply]
    fin_cases l <;> simp [Fin.sum_univ_two]
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, Module.Basis.constr_basis]

/-- Equivariant isomorphism between `symDetRep k r m` and `polySymDetRep k r m`. -/
noncomputable def symDetEquivPoly (k : Type) [CommRing k] (r : ℕ) (m : ℤ) :
    (symDetRep k r m).Equiv (polySymDetRep k r m) :=
  equivCharTwistOfEquiv (detPowChar k m) <|
    Representation.Equiv.mk (symPowerEquivHomogPoly k r) fun g ↦ by
      apply SymmetricPower.ext
      intro v
      apply Subtype.ext
      change (symPowerEquivHomogPoly k r
          ((TauCeti.stdRep k 2).symmetricPower r g (⨂ₛ[k] i, v i)) : MvPolynomial (Fin 2) k) =
        polyActionAlgHom k g
          (symPowerEquivHomogPoly k r (⨂ₛ[k] i, v i) : MvPolynomial (Fin 2) k)
      rw [Representation.symmetricPower_apply_tprod]
      simp only [TauCeti.stdRep_apply_apply]
      rw [coe_symPowerEquivHomogPoly_tprod, coe_symPowerEquivHomogPoly_tprod, map_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp only [map_sum, map_smul, polyActionAlgHom, MvPolynomial.aeval_X, polySubst,
        Matrix.mulVec, dotProduct, Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_smul, mul_comm (v i l)]

/-- Degree-`r` monomial element $X^{r - j} Y^j$ in
`MvPolynomial.homogeneousSubmodule (Fin 2) k r`. -/
noncomputable def polyMonomial (k : Type*) [CommRing k] (r : ℕ) (j : Fin (r + 1)) :
    ↥(MvPolynomial.homogeneousSubmodule (Fin 2) k r) :=
  ⟨MvPolynomial.X 0 ^ (r - j.1) * MvPolynomial.X 1 ^ j.1, by
    rw [MvPolynomial.mem_homogeneousSubmodule]
    have h := (MvPolynomial.isHomogeneous_X_pow (R := k) (0 : Fin 2) (r - j.1)).mul
      (MvPolynomial.isHomogeneous_X_pow (R := k) (1 : Fin 2) j.1)
    rwa [Nat.sub_add_cancel (Nat.le_of_lt_succ j.2)] at h⟩

@[simp]
theorem coe_polyMonomial (k : Type*) [CommRing k] (r : ℕ) (j : Fin (r + 1)) :
    (polyMonomial k r j : MvPolynomial (Fin 2) k) =
      MvPolynomial.X 0 ^ (r - j.1) * MvPolynomial.X 1 ^ j.1 := by rfl

private theorem polyMonomial_linearIndependent (k : Type*) [CommRing k] (r : ℕ) :
    LinearIndependent k (polyMonomial k r) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have hcoeff := congr_arg
    (fun P : ↥(MvPolynomial.homogeneousSubmodule (Fin 2) k r) ↦
      (P : MvPolynomial (Fin 2) k).coeff
        (Finsupp.single 0 (r - j.1) + Finsupp.single 1 j.1)) hc
  simp only [Submodule.coe_sum, SetLike.val_smul, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_smul, smul_eq_mul, ZeroMemClass.coe_zero,
    AddMonoidAlgebra.coeff_zero] at hcoeff
  have hmono : ∀ i : Fin (r + 1),
      (polyMonomial k r i : MvPolynomial (Fin 2) k) =
        MvPolynomial.monomial (Finsupp.single 0 (r - i.1) + Finsupp.single 1 i.1) (1 : k) := by
    intro i
    rw [coe_polyMonomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul]
  rw [Finset.sum_eq_single j] at hcoeff
  · rw [hmono j, MvPolynomial.coeff_monomial] at hcoeff
    split_ifs at hcoeff with hjj
    · rw [mul_one] at hcoeff; exact hcoeff
    · exact (hjj rfl).elim
  · intro i _ hij
    have hne : Finsupp.single (0 : Fin 2) (r - i.1) + Finsupp.single (1 : Fin 2) i.1 ≠
        Finsupp.single (0 : Fin 2) (r - j.1) + Finsupp.single (1 : Fin 2) j.1 := by
      intro heq
      have h1 := congr_fun (congr_arg DFunLike.coe heq) 1
      have h01 : ((0 : Fin 2) = 1) = False := by decide
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, h01,
        ↓reduceIte, zero_add] at h1
      exact hij (Fin.ext h1)
    rw [hmono i, MvPolynomial.coeff_monomial]
    split_ifs with heq
    · exact (hne heq).elim
    · exact mul_zero _
  · intro hmem
    exact (hmem (Finset.mem_univ j)).elim

private theorem polyMonomial_span (k : Type*) [CommRing k] (r : ℕ) :
    Submodule.span k (Set.range (polyMonomial k r)) = ⊤ := by
  classical
  rw [eq_top_iff]
  rintro ⟨P, hP⟩ _
  rw [MvPolynomial.mem_homogeneousSubmodule] at hP
  have hPsum : (⟨P, (MvPolynomial.mem_homogeneousSubmodule r P).mpr hP⟩ :
      ↥(MvPolynomial.homogeneousSubmodule (Fin 2) k r)) =
      ∑ d ∈ P.support,
        if hd : d.degree = r
        then (P.coeff d) • polyMonomial k r ⟨d 1, by
          rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hd; omega⟩
        else 0 := by
    apply Subtype.ext
    dsimp only
    conv_lhs => rw [P.as_sum]
    rw [Submodule.coe_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hdeg : d.degree = r := by
      by_contra hne
      exact (MvPolynomial.mem_support_iff.mp hd) (hP.coeff_eq_zero hne)
    rw [dite_eq_left hdeg]
    simp only [SetLike.val_smul, coe_polyMonomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    congr 2
    refine Finsupp.ext fun i ↦ ?_
    have h01 : ((0 : Fin 2) = 1) = False := by decide
    have h10 : ((1 : Fin 2) = 0) = False := by decide
    fin_cases i
    · dsimp
      simp only [Finsupp.single_apply, h10, ↓reduceIte, add_zero]
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hdeg
      omega
    · dsimp
      simp only [Finsupp.single_apply, h01, ↓reduceIte, zero_add]
  rw [hPsum]
  refine Submodule.sum_mem _ fun d _ ↦ ?_
  split_ifs
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  · exact Submodule.zero_mem _

/-- Standard monomial basis $\{X^{r-j} Y^j\}_{0 \le j \le r}$ of homogeneous degree-$r$
polynomials in two variables. -/
noncomputable def polyMonomialBasis (k : Type*) [CommRing k] (r : ℕ) :
    Module.Basis (Fin (r + 1)) k ↥(MvPolynomial.homogeneousSubmodule (Fin 2) k r) :=
  Module.Basis.mk (polyMonomial_linearIndependent k r) (polyMonomial_span k r).ge

@[simp]
theorem polyMonomialBasis_apply (k : Type*) [CommRing k] (r : ℕ) (j : Fin (r + 1)) :
    polyMonomialBasis k r j = polyMonomial k r j := by
  simp only [polyMonomialBasis, Module.Basis.coe_mk]

theorem finrank_homogeneousSubmodule_finTwo (k : Type*) [Field k] (r : ℕ) :
    Module.finrank k ↥(MvPolynomial.homogeneousSubmodule (Fin 2) k r) = r + 1 := by
  rw [Module.finrank_eq_card_basis (polyMonomialBasis k r), Fintype.card_fin]

theorem char_polySymDetRep_upperTriangular (k : Type*) [Field k] (r : ℕ) (m : ℤ)
    (g : GL (Fin 2) k) (hg : (g : Matrix (Fin 2) (Fin 2) k) 1 0 = 0) :
    (polySymDetRep k r m).character g =
      ((detPowChar k m g : kˣ) : k) * ∑ j : Fin (r + 1),
        (g : Matrix (Fin 2) (Fin 2) k) 0 0 ^ (r - j.1) *
          (g : Matrix (Fin 2) (Fin 2) k) 1 1 ^ j.1 := by
  classical
  let a := (g : Matrix (Fin 2) (Fin 2) k) 0 0
  let b := (g : Matrix (Fin 2) (Fin 2) k) 0 1
  let d := (g : Matrix (Fin 2) (Fin 2) k) 1 1
  rw [Representation.character, LinearMap.trace_eq_matrix_trace k (polyMonomialBasis k r)]
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [LinearMap.toMatrix_apply, polyMonomialBasis_apply]
  have hact : (polyActionAlgHom k g (polyMonomial k r j : MvPolynomial (Fin 2) k)) =
      (a ^ (r - j.1) * d ^ j.1) • (polyMonomial k r j : MvPolynomial (Fin 2) k) +
        ∑ i : Fin j.1, (a ^ (r - j.1) * (j.1.choose i.1 : k) * b ^ (j.1 - i.1) * d ^ i.1) •
          (polyMonomial k r ⟨i.1, by omega⟩ : MvPolynomial (Fin 2) k) := by
    rw [coe_polyMonomial, map_mul, map_pow, map_pow]
    simp only [polyActionAlgHom, MvPolynomial.aeval_X, polySubst, Fin.sum_univ_two, hg,
      zero_smul, add_zero]
    change (a • MvPolynomial.X 0) ^ (r - j.1) *
        (b • MvPolynomial.X 0 + d • MvPolynomial.X 1) ^ j.1 = _
    rw [smul_pow, add_comm (b • MvPolynomial.X 0), add_pow, Finset.mul_sum, Finset.sum_range_succ]
    conv_lhs => arg 1; rw [← Fin.sum_univ_eq_sum_range]
    simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one,
      smul_pow, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, coe_polyMonomial, smul_smul]
    rw [add_comm]
    congr 1
    · simp only [Algebra.smul_def, map_mul, map_pow]
      ring
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi_le : i.1 ≤ j.1 := Nat.le_of_lt i.2
      have hpow0 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ (r - j.1) *
          ((MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ (j.1 - i.1) *
            (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ i.1) =
          (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ (r - i.1) *
            (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ i.1 := by
        rw [← mul_assoc, ← pow_add]
        congr 2
        omega
      simp only [Algebra.smul_def, map_mul, map_pow, map_natCast]
      have hreorder : (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ (r - j.1) *
          (MvPolynomial.X 1 ^ i.1 * MvPolynomial.X 0 ^ (j.1 - i.1) *
            (j.1.choose i.1 : MvPolynomial (Fin 2) k)) =
          (j.1.choose i.1 : MvPolynomial (Fin 2) k) *
            (MvPolynomial.X 0 ^ (r - i.1) * MvPolynomial.X 1 ^ i.1) := by
        calc (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ (r - j.1) *
              (MvPolynomial.X 1 ^ i.1 * MvPolynomial.X 0 ^ (j.1 - i.1) *
                (j.1.choose i.1 : MvPolynomial (Fin 2) k))
            = (j.1.choose i.1 : MvPolynomial (Fin 2) k) *
                (MvPolynomial.X 0 ^ (r - j.1) *
                  (MvPolynomial.X 0 ^ (j.1 - i.1) * MvPolynomial.X 1 ^ i.1)) := by ring
          _ = _ := by rw [hpow0]
      have hreorder' : (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ (r - j.1) *
          (MvPolynomial.X 1 ^ i.1 * MvPolynomial.X 0 ^ (j.1 - i.1) *
            (j.1.choose i.1 : MvPolynomial (Fin 2) k)) =
          (algebraMap k (MvPolynomial (Fin 2) k)) (j.1.choose i.1 : k) *
            (MvPolynomial.X 0 ^ (r - i.1) * MvPolynomial.X 1 ^ i.1) := by
        simpa only [map_natCast] using hreorder
      rw [hreorder', map_natCast]
      ring
  have hsub : polySymDetRep k r m g (polyMonomial k r j) =
      (((detPowChar k m g : kˣ) : k) * (a ^ (r - j.1) * d ^ j.1)) • polyMonomial k r j +
        ∑ i : Fin j.1,
          (((detPowChar k m g : kˣ) : k) *
            (a ^ (r - j.1) * (j.1.choose i.1 : k) * b ^ (j.1 - i.1) * d ^ i.1)) •
          polyMonomial k r ⟨i.1, by omega⟩ := by
    apply Subtype.ext
    rw [coe_polySymDetRep_apply, hact, smul_add, Finset.smul_sum, Submodule.coe_add,
      Submodule.coe_sum]
    simp only [SetLike.val_smul, smul_smul]
  rw [hsub, map_add, map_sum]
  simp only [map_smul, ← polyMonomialBasis_apply, Module.Basis.repr_self,
    Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Finset.sum_apply',
    Pi.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  have hzero : ∑ i : Fin j.1,
      ((detPowChar k m g : kˣ) : k) *
        (a ^ (r - j.1) * (j.1.choose i.1 : k) * b ^ (j.1 - i.1) * d ^ i.1) *
        (Finsupp.single (⟨i.1, by omega⟩ : Fin (r + 1)) (1 : k) j) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : (⟨i.1, by omega⟩ : Fin (r + 1)) ≠ j := by
      intro h
      have := congr_arg Fin.val h
      simp at this
      omega
    rw [Finsupp.single_eq_of_ne hne.symm, mul_zero]
  rw [hzero, add_zero]

end PolynomialModel

section FrobeniusAndRestriction

/-- Embedding $\mathrm{GL}_2(\mathbb{F}_p) \hookrightarrow \mathrm{GL}_2(k)$ for an
$\mathbb{F}_p$-algebra `k`. -/
def resGLHom (p : ℕ) (k : Type*) [CommRing k] [Algebra (ZMod p) k] :
    GL (Fin 2) (ZMod p) →* GL (Fin 2) k :=
  Matrix.GeneralLinearGroup.map (algebraMap (ZMod p) k)

@[simp]
theorem resGLHom_apply (p : ℕ) (k : Type*) [CommRing k] [Algebra (ZMod p) k]
    (g : GL (Fin 2) (ZMod p)) :
    resGLHom p k g = Matrix.GeneralLinearGroup.map (algebraMap (ZMod p) k) g := by
  rfl

/-- Embedding $\mathrm{GL}_2(\mathbb{F}_q) \to \mathrm{GL}_2(k)$ twisted by the $i$-th Frobenius
automorphism $x \mapsto x^{p^i}$. -/
def frobGLHom (Fq k : Type*) (p : ℕ) [CommRing Fq] [ExpChar Fq p] [CommRing k] [Algebra Fq k]
    (i : ℕ) : GL (Fin 2) Fq →* GL (Fin 2) k :=
  Matrix.GeneralLinearGroup.map ((algebraMap Fq k).comp (iterateFrobenius Fq p i))

@[simp]
theorem frobGLHom_apply (Fq k : Type*) (p : ℕ) [CommRing Fq] [ExpChar Fq p] [CommRing k]
    [Algebra Fq k] (i : ℕ) (g : GL (Fin 2) Fq) :
    frobGLHom Fq k p i g =
      Matrix.GeneralLinearGroup.map ((algebraMap Fq k).comp (iterateFrobenius Fq p i)) g := by
  rfl

private theorem zmod_pow_pow_eq_self (p : ℕ) [Fact p.Prime] (i : ℕ) (x : ZMod p) :
    x ^ (p ^ i) = x := by
  induction i with
  | zero => simp only [pow_zero, pow_one]
  | succ n ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]

theorem frobGLHom_comp_resGLHom (Fq k : Type*) (p : ℕ) [Fact p.Prime]
    [Field Fq] [CharP Fq p] [Algebra (ZMod p) Fq]
    [CommRing k] [Algebra (ZMod p) k] [Algebra Fq k] [IsScalarTower (ZMod p) Fq k] (i : ℕ) :
    (frobGLHom Fq k p i).comp (resGLHom p Fq) = resGLHom p k := by
  ext g r s
  simp only [MonoidHom.coe_comp, Function.comp_apply, frobGLHom, resGLHom,
    Matrix.GeneralLinearGroup.map_apply, RingHom.coe_comp, iterateFrobenius_def,
    ← IsScalarTower.algebraMap_apply (ZMod p) Fq k, ← map_pow, zmod_pow_pow_eq_self]

/-- The irreducible (for $0 \le r_i < p$) mod-$p$ representation
$V_{\vec{r}}(m) = \bigotimes_{i=0}^{n-1} \mathrm{Sym}^{r_i}(k^2)^{[p^i]} \otimes \det^m$
of $G_q = \mathrm{GL}_2(\mathbb{F}_q)$ over $k$. -/
noncomputable def piSymDetRep (Fq k : Type) (p : ℕ) [CommRing Fq] [ExpChar Fq p]
    [CommRing k] [Algebra Fq k] {n : ℕ} (r : Fin n → ℕ) (m : ℤ) :
    Representation k (GL (Fin 2) Fq) (⨂[k] i : Fin n, Sym[k]^(r i) (Fin 2 → k)) :=
  Representation.charTwist
    ((detPowChar k m).comp (Matrix.GeneralLinearGroup.map (algebraMap Fq k)))
    (Representation.piTensorProduct fun i : Fin n ↦
      (TauCeti.symPowerRep k 2 (r i)).comp (frobGLHom Fq k p i.1))

/-- Restriction of $V_{\vec{r}}(m)$ from $G_q = \mathrm{GL}_2(\mathbb{F}_q)$ to
$G_p = \mathrm{GL}_2(\mathbb{F}_p)$ removes all Frobenius twists, giving the tensor product of
symmetric powers of $G_p$ twisted by $\det^m$. -/
theorem resPiSymDetRep_eq (Fq k : Type) (p : ℕ) [Fact p.Prime]
    [Field Fq] [CharP Fq p] [Algebra (ZMod p) Fq]
    [CommRing k] [Algebra (ZMod p) k] [Algebra Fq k] [IsScalarTower (ZMod p) Fq k]
    {n : ℕ} (r : Fin n → ℕ) (m : ℤ) :
    (piSymDetRep Fq k p r m).comp (resGLHom p Fq) =
      Representation.charTwist ((detPowChar k m).comp (resGLHom p k))
        (Representation.piTensorProduct fun i : Fin n ↦
          (TauCeti.symPowerRep k 2 (r i)).comp (resGLHom p k)) := by
  ext g v
  dsimp only [MonoidHom.comp_apply, LinearMap.compMultilinearMap_apply]
  rw [piSymDetRep, Representation.charTwist_apply_apply, Representation.charTwist_apply_apply]
  have hdet : Matrix.GeneralLinearGroup.map (algebraMap Fq k)
      (Matrix.GeneralLinearGroup.map (algebraMap (ZMod p) Fq) g) =
      Matrix.GeneralLinearGroup.map (algebraMap (ZMod p) k) g := by
    ext i j
    simp only [Matrix.GeneralLinearGroup.map_apply,
      ← IsScalarTower.algebraMap_apply (ZMod p) Fq k]
  simp only [resGLHom, MonoidHom.comp_apply] at hdet ⊢
  rw [hdet]
  congr 1
  simp only [Representation.piTensorProduct_apply_tprod, MonoidHom.comp_apply]
  congr 1
  ext i
  have hf : (frobGLHom Fq k p i.1) (resGLHom p Fq g) = resGLHom p k g :=
    congr_arg (fun φ : GL (Fin 2) (ZMod p) →* GL (Fin 2) k ↦ φ g)
      (frobGLHom_comp_resGLHom Fq k p i.1)
  exact congr_arg (fun g' ↦ TauCeti.symPowerRep k 2 (r i) g' (v i)) hf

/-- Equivalence identifying $V_{(r_1, r_2)}(m)|_{G_p}$ with
$(V_{r_1} \otimes V_{r_2})(m)|_{G_p}$. -/
noncomputable def resPiSymDetRepFinTwoEquiv (Fq k : Type) (p : ℕ) [Fact p.Prime]
    [Field Fq] [CharP Fq p] [Algebra (ZMod p) Fq]
    [CommRing k] [Algebra (ZMod p) k] [Algebra Fq k] [IsScalarTower (ZMod p) Fq k]
    (r₁ r₂ : ℕ) (m : ℤ) :
    Representation.Equiv ((piSymDetRep Fq k p ![r₁, r₂] m).comp (resGLHom p Fq))
      (Representation.charTwist ((detPowChar k m).comp (resGLHom p k))
        (Representation.tprod ((TauCeti.symPowerRep k 2 r₁).comp (resGLHom p k))
          ((TauCeti.symPowerRep k 2 r₂).comp (resGLHom p k)))) := by
  rw [resPiSymDetRep_eq]
  exact equivCharTwistOfEquiv _ (Representation.piTensorProductFinTwoEquiv _)

/-- Equivalence identifying $V_{(r_1, r_2, r_3)}(m)|_{G_p}$ with
$((V_{r_1} \otimes (V_{r_2} \otimes V_{r_3})))(m)|_{G_p}$. -/
noncomputable def resPiSymDetRepFinThreeEquiv (Fq k : Type) (p : ℕ) [Fact p.Prime]
    [Field Fq] [CharP Fq p] [Algebra (ZMod p) Fq]
    [CommRing k] [Algebra (ZMod p) k] [Algebra Fq k] [IsScalarTower (ZMod p) Fq k]
    (r₁ r₂ r₃ : ℕ) (m : ℤ) :
    Representation.Equiv ((piSymDetRep Fq k p ![r₁, r₂, r₃] m).comp (resGLHom p Fq))
      (Representation.charTwist ((detPowChar k m).comp (resGLHom p k))
        (Representation.tprod ((TauCeti.symPowerRep k 2 r₁).comp (resGLHom p k))
          (Representation.tprod ((TauCeti.symPowerRep k 2 r₂).comp (resGLHom p k))
            ((TauCeti.symPowerRep k 2 r₃).comp (resGLHom p k))))) := by
  rw [resPiSymDetRep_eq]
  refine equivCharTwistOfEquiv _ ?_
  have h1 := (Representation.piTensorProductFinConsEquiv
    (fun i : Fin 3 ↦ (TauCeti.symPowerRep k 2 (![r₁, r₂, r₃] i)).comp (resGLHom p k))).symm
  have h2 := Representation.Equiv.tprod
    (Representation.Equiv.refl ((TauCeti.symPowerRep k 2 r₁).comp (resGLHom p k)))
    (Representation.piTensorProductFinTwoEquiv
      (fun i : Fin 2 ↦ (TauCeti.symPowerRep k 2 (![r₁, r₂, r₃] i.succ)).comp (resGLHom p k)))
  exact h1.trans h2

/-- Distributing a left character twist out of a tensor product. -/
noncomputable def charTwistTprodLeftEquiv {R G V W : Type*} [CommRing R] [Monoid G]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (χ : G →* Rˣ) (ρ : Representation R G V) (σ : Representation R G W) :
    ((Representation.charTwist χ ρ).tprod σ).Equiv
      (Representation.charTwist χ (ρ.tprod σ)) :=
  Representation.Equiv.mk (LinearEquiv.refl R (V ⊗[R] W)) fun g ↦
    TensorProduct.ext' fun v w ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.refl_apply,
        Representation.tprod_apply, TensorProduct.map_tmul,
        Representation.charTwist_apply_apply, TensorProduct.smul_tmul']

/-- Distributing a right character twist out of a tensor product. -/
noncomputable def charTwistTprodRightEquiv {R G V W : Type*} [CommRing R] [Monoid G]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (χ : G →* Rˣ) (ρ : Representation R G V) (σ : Representation R G W) :
    (ρ.tprod (Representation.charTwist χ σ)).Equiv
      (Representation.charTwist χ (ρ.tprod σ)) :=
  Representation.Equiv.mk (LinearEquiv.refl R (V ⊗[R] W)) fun g ↦
    TensorProduct.ext' fun v w ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.refl_apply,
        Representation.tprod_apply, TensorProduct.map_tmul,
        Representation.charTwist_apply_apply, TensorProduct.tmul_smul, TensorProduct.smul_tmul']

end FrobeniusAndRestriction

end Papers.arxiv_2405_20007

end
