module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kieran Calvert, Karmen Grizelj, Andrey
   Krutov, Pavle Pandžić, "Clifford algebras and Littlewood-Richardson coefficients",
   arXiv:2411.11663 (v1), https://arxiv.org/abs/2411.11663v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.UniversalEnveloping
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.RingTheory.Coalgebra.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.Algebra.Lie.GeneralLinear.Borel
public import TauCeti.Algebra.Lie.GeneralLinear.DiagonalCartan
public import TauCeti.Algebra.Lie.UniversalEnveloping.Abelian
public import TauCeti.Algebra.Lie.UniversalEnveloping.Bialgebra
public import TauCeti.Algebra.Lie.UniversalEnveloping.Functoriality
public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.AssociatedGraded
public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Basic
public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Symmetrization.Basic
public import TauCeti.LinearAlgebra.SymmetricPower.Algebra
public import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.Algebra.Lie.GeneralLinear.HighestWeight
import TauCeti.Algebra.Lie.UniversalEnveloping.Module
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Basis
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Decomposition
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Subalgebra

/-!
# Triangular Cartan Projection and Harish-Chandra Linear Map for $\mathfrak{gl}_m(\mathbb{C})$

This module constructs, in Lean with standard axioms, the triangular PBW decomposition, Cartan
projection, shifted Harish-Chandra homomorphism `glHCMap`, strict polynomial degree-filtration
bounds, and highest-weight evaluation for $\mathfrak{gl}_m(\mathbb{C})$. It serves as the internal
foundation imported by `Papers/arxiv_2411_11663/HarishChandraGl.lean` and
`Papers/arxiv_2411_11663/HarishChandra.lean`.

## Main declarations

* `Papers.arxiv_2411_11663.glHalfSum`: the half-sum $\rho_m$ of positive roots of
  $\mathfrak{gl}_m$, with coordinates $\frac{m - 1}{2} - i$.
* `Papers.arxiv_2411_11663.glHCMap` and `Papers.arxiv_2411_11663.glDiagRestr`: the shifted
  Harish-Chandra map $Z(U(\mathfrak{gl}_m(\mathbb{C}))) \to \mathbb{C}[x_1,\dots,x_m]$ and its
  diagonal restriction $S(\mathfrak{gl}_m(\mathbb{C})) \to \mathbb{C}[x_1,\dots,x_m]$.

## Source correspondence

* Background Harish-Chandra identification $U(\mathfrak{k})^{\mathfrak{k}} \cong
  \mathbb{C}[\mathfrak{t}^*]^{W_{\mathfrak{k}}}$ and infinitesimal character evaluation in
  Section 1 (Theorem 1.4) and Section 2 (`(2.1)` / `\eqref{evrho}`) of
  `arXiv:2411.11663v1`.
-/

public section

open scoped TensorProduct Matrix Finset

namespace Papers.arxiv_2411_11663

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Half-sum of positive roots of $\mathfrak{gl}_m$ -/

/-- The half-sum of the positive roots of $\mathfrak{gl}_m$ over a field $K$, given in standard
diagonal coordinates by $i \mapsto \frac{m - 1}{2} - i$. -/
def glHalfSum (K : Type*) [Field K] (m : ℕ) : Fin m → K :=
  fun i ↦ ((m : K) - 1) / 2 - (i : K)

theorem glHalfSum_def (K : Type*) [Field K] (m : ℕ) :
    glHalfSum K m = fun i : Fin m ↦ ((m : K) - 1) / 2 - (i : K) := (rfl)

@[simp, grind =]
theorem glHalfSum_apply (K : Type*) [Field K] (m : ℕ) (i : Fin m) :
    glHalfSum K m i = ((m : K) - 1) / 2 - (i : K) := (rfl)

/-! ### Polynomial total-degree filtration and affine shifts -/

section PolyShift

/-- Submodule of multivariate polynomials of total degree strictly less than $d$. -/
@[expose] noncomputable def restrictTotalDegreePrev (σ R : Type*) [CommSemiring R] :
    ℕ → Submodule R (MvPolynomial σ R)
  | 0 => ⊥
  | d + 1 => MvPolynomial.restrictTotalDegree σ R d

@[simp]
theorem restrictTotalDegreePrev_zero (σ R : Type*) [CommSemiring R] :
    restrictTotalDegreePrev σ R 0 = ⊥ := rfl

@[simp]
theorem restrictTotalDegreePrev_succ (σ R : Type*) [CommSemiring R] (d : ℕ) :
    restrictTotalDegreePrev σ R (d + 1) = MvPolynomial.restrictTotalDegree σ R d := rfl

theorem disjoint_homogeneous_restrictTotalDegreePrev (σ R : Type*) [CommSemiring R]
    (d : ℕ) :
    Disjoint (MvPolynomial.homogeneousSubmodule σ R d) (restrictTotalDegreePrev σ R d) := by
  rw [Submodule.disjoint_def]
  intro p hph hp
  cases d with
  | zero => simpa using hp
  | succ d =>
    rw [restrictTotalDegreePrev_succ, MvPolynomial.mem_restrictTotalDegree] at hp
    rw [MvPolynomial.mem_homogeneousSubmodule] at hph
    ext s; change p.coeff s = 0; by_contra hs
    have h1 := hph hs
    simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at h1
    have h2 := (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hs)).trans hp
    omega

/-- The $R$-algebra automorphism of $R[X_\sigma]$ sending $X_i \mapsto X_i + c_i$. -/
noncomputable def shiftMvPoly {σ R : Type*} [CommRing R] (c : σ → R) :
    MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval fun i ↦ MvPolynomial.X i + MvPolynomial.C (c i))
    (MvPolynomial.aeval fun i ↦ MvPolynomial.X i - MvPolynomial.C (c i))
    (MvPolynomial.algHom_ext fun i ↦ by simp) (MvPolynomial.algHom_ext fun i ↦ by simp)

@[simp]
theorem shiftMvPoly_X {σ R : Type*} [CommRing R] (c : σ → R) (i : σ) :
    shiftMvPoly c (MvPolynomial.X i) = MvPolynomial.X i + MvPolynomial.C (c i) := by
  simp [shiftMvPoly]

theorem aeval_shiftMvPoly {σ R : Type*} [CommRing R] (x c : σ → R)
    (p : MvPolynomial σ R) :
    MvPolynomial.aeval x (shiftMvPoly c p) = MvPolynomial.aeval (x + c) p :=
  DFunLike.congr_fun
    (MvPolynomial.algHom_ext (f := (MvPolynomial.aeval x).comp (shiftMvPoly c).toAlgHom)
      (g := MvPolynomial.aeval (x + c)) fun i ↦ by simp) p

private theorem X_mem_restrictTotalDegree_one {σ R : Type*} [CommSemiring R] (i : σ) :
    (MvPolynomial.X i : MvPolynomial σ R) ∈ MvPolynomial.restrictTotalDegree σ R 1 := by
  rw [MvPolynomial.X]; exact MvPolynomial.monomial_mem_restrictTotalDegree (by simp) 1

private theorem C_mem_restrictTotalDegree {σ R : Type*} [CommSemiring R] (r : R) (d : ℕ) :
    (MvPolynomial.C r : MvPolynomial σ R) ∈ MvPolynomial.restrictTotalDegree σ R d := by
  rw [MvPolynomial.C_apply]; exact MvPolynomial.monomial_mem_restrictTotalDegree (Nat.zero_le d) r

theorem shiftMvPoly_mem_restrictTotalDegree {σ R : Type*} [CommRing R] (c : σ → R)
    {d : ℕ} {p : MvPolynomial σ R} (hp : p ∈ MvPolynomial.restrictTotalDegree σ R d) :
    shiftMvPoly c p ∈ MvPolynomial.restrictTotalDegree σ R d :=
  MvPolynomial.aeval_mem_restrictTotalDegree
    (fun i ↦ (MvPolynomial.mem_restrictTotalDegree σ 1 _).mp <|
      add_mem (X_mem_restrictTotalDegree_one i) (C_mem_restrictTotalDegree (c i) 1)) hp

theorem mul_X_mem_restrictTotalDegree {σ R : Type*} [CommSemiring R] (i : σ)
    {d : ℕ} {p : MvPolynomial σ R} (hp : p ∈ MvPolynomial.restrictTotalDegree σ R d) :
    MvPolynomial.X i * p ∈ MvPolynomial.restrictTotalDegree σ R (d + 1) := by
  have hX := (MvPolynomial.mem_restrictTotalDegree σ 1 _).mp
    (X_mem_restrictTotalDegree_one (R := R) i)
  rw [MvPolynomial.mem_restrictTotalDegree] at hp ⊢
  exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)

theorem shiftMvPoly_sub_self_mem_restrictTotalDegreePrev {σ R : Type*} [CommRing R]
    (c : σ → R) :
    ∀ {d : ℕ} {p : MvPolynomial σ R},
      p ∈ MvPolynomial.restrictTotalDegree σ R d →
        shiftMvPoly c p - p ∈ restrictTotalDegreePrev σ R d
  | 0, p, hp => by
    rw [MvPolynomial.restrictTotalDegree_eq_span] at hp
    refine Submodule.span_induction (fun x hx ↦ ?_) (by simp)
      (fun x y _ _ hx hy ↦ by rw [map_add, add_sub_add_comm]; exact add_mem hx hy)
      (fun a x _ hx ↦ by rw [map_smul, ← smul_sub]; exact Submodule.smul_mem _ a hx) hp
    obtain ⟨s, hs, rfl⟩ := hx; rw [Set.mem_ofPred_eq] at hs
    have hs0 : s = 0 := by ext j; rw [Finsupp.zero_apply]; have := Finsupp.le_degree j s; omega
    subst hs0; simp
  | d + 1, p, hp => by
    rw [MvPolynomial.restrictTotalDegree_eq_span] at hp
    refine Submodule.span_induction (fun x hx ↦ ?_) (by simp)
      (fun x y _ _ hx hy ↦ by rw [map_add, add_sub_add_comm]; exact add_mem hx hy)
      (fun a x _ hx ↦ by rw [map_smul, ← smul_sub]; exact Submodule.smul_mem _ a hx) hp
    obtain ⟨s, hs, rfl⟩ := hx; rw [Set.mem_ofPred_eq] at hs; dsimp only
    rcases eq_or_ne s 0 with rfl | hs0
    · simp
    · obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hs0
      have hsi : 1 ≤ s i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
      set s' := s - Finsupp.single i 1
      have hs_eq : s = Finsupp.single i 1 + s' := by
        ext j; by_cases hij : j = i
        · subst hij; simp [s']; omega
        · simp [s', hij]
      have hs'_deg : s'.degree ≤ d := by
        have hdeg : s.degree = 1 + s'.degree := by rw [hs_eq, map_add, Finsupp.degree_single]
        omega
      have hmon : (MvPolynomial.monomial s 1 : MvPolynomial σ R) =
          MvPolynomial.X i * MvPolynomial.monomial s' 1 := by
        rw [hs_eq, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
      have hm' : MvPolynomial.monomial s' (1 : R) ∈ MvPolynomial.restrictTotalDegree σ R d :=
        MvPolynomial.monomial_mem_restrictTotalDegree hs'_deg 1
      have ih := shiftMvPoly_sub_self_mem_restrictTotalDegreePrev c hm'
      rw [restrictTotalDegreePrev_succ, hmon, map_mul, shiftMvPoly_X]
      have hsplit :
          (MvPolynomial.X i + MvPolynomial.C (c i)) * shiftMvPoly c (MvPolynomial.monomial s' 1) -
              MvPolynomial.X i * MvPolynomial.monomial s' 1 =
            MvPolynomial.X i *
                (shiftMvPoly c (MvPolynomial.monomial s' 1) - MvPolynomial.monomial s' 1) +
              c i • shiftMvPoly c (MvPolynomial.monomial s' 1) := by
        rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]; ring
      rw [hsplit]
      refine add_mem ?_ (Submodule.smul_mem _ (c i) (shiftMvPoly_mem_restrictTotalDegree c hm'))
      cases d with
      | zero => rw [restrictTotalDegreePrev_zero, Submodule.mem_bot] at ih; simp [ih]
      | succ k => exact mul_X_mem_restrictTotalDegree i ih

end PolyShift

/-! ### Triangular PBW decomposition and Cartan projection for $\mathfrak{gl}_m(\mathbb{C})$ -/

section GlTriangular

/-- The general linear Lie algebra $\mathfrak{gl}_m(\mathbb{C})$. -/
abbrev Gl (m : ℕ) := Matrix (Fin m) (Fin m) ℂ
/-- The universal enveloping algebra $U(\mathfrak{gl}_m(\mathbb{C}))$. -/
abbrev UGl (m : ℕ) := UniversalEnvelopingAlgebra ℂ (Gl m)
/-- The strictly lower-triangular nilpotent subalgebra $\mathfrak{n}^- \subset \mathfrak{gl}_m$. -/
abbrev NLow (m : ℕ) := TauCeti.strictLowerTriangular ℂ (Fin m)
/-- The diagonal Cartan subalgebra $\mathfrak{h} \subset \mathfrak{gl}_m(\mathbb{C})$. -/
abbrev HCartan (m : ℕ) := TauCeti.diagonalCartan ℂ (Fin m)
/-- The strictly upper-triangular nilpotent subalgebra $\mathfrak{n}^+ \subset \mathfrak{gl}_m$. -/
abbrev NUp (m : ℕ) := TauCeti.strictUpperTriangular ℂ (Fin m)
private abbrev BBorel (m : ℕ) := TauCeti.upperTriangular ℂ (Fin m)

/-- Inclusion homomorphism $U(\mathfrak{n}^-) \to U(\mathfrak{gl}_m(\mathbb{C}))$. -/
noncomputable abbrev mapLow (m : ℕ) :=
  TauCeti.UniversalEnvelopingAlgebra.map ℂ (NLow m).incl
/-- Inclusion homomorphism $U(\mathfrak{h}) \to U(\mathfrak{gl}_m(\mathbb{C}))$. -/
noncomputable abbrev mapCartan (m : ℕ) :=
  TauCeti.UniversalEnvelopingAlgebra.map ℂ (HCartan m).incl
/-- Inclusion homomorphism $U(\mathfrak{n}^+) \to U(\mathfrak{gl}_m(\mathbb{C}))$. -/
noncomputable abbrev mapUp (m : ℕ) :=
  TauCeti.UniversalEnvelopingAlgebra.map ℂ (NUp m).incl

private theorem isCompl_diagonalCartan_strictUpper_ofLe (m : ℕ) :
    IsCompl (((HCartan m).ofLe TauCeti.diagonalCartan_le_upperTriangular) : Submodule ℂ (BBorel m))
      (((NUp m).ofLe TauCeti.strictUpperTriangular_le_upperTriangular) : Submodule ℂ (BBorel m)) :=
  by
  rw [(BBorel m : Submodule ℂ (Gl m)).mapIic.isCompl_iff, Set.Iic.isCompl_iff]
  simp only [Submodule.coe_mapIic_apply, LieSubalgebra.coe_ofLe,
    Submodule.map_subtype_range_inclusion]
  exact ⟨TauCeti.disjoint_diagonalCartan_strictUpperTriangular,
    TauCeti.upperTriangular_toSubmodule_eq_sup.symm⟩

private theorem isCompl_strictLower_upper (m : ℕ) :
    IsCompl (NLow m : Submodule ℂ (Gl m)) (BBorel m : Submodule ℂ (Gl m)) := by
  refine ⟨Submodule.disjoint_def.mpr fun A hl hu ↦ ?_, codisjoint_iff.mpr <| eq_top_iff.mpr ?_⟩
  · ext i j; rcases lt_or_ge j i with hij | hij
    · exact TauCeti.mem_upperTriangular_iff.mp hu i j hij
    · exact TauCeti.mem_strictLowerTriangular_iff.mp hl i j hij
  · intro A _
    obtain ⟨x, hx, y, hy, rfl⟩ := TauCeti.exists_mem_strictLowerTriangular_add_mem_upperTriangular A
    exact Submodule.add_mem_sup hx hy

private noncomputable def glBorelMulEquiv (m : ℕ) :
    UniversalEnvelopingAlgebra ℂ (HCartan m) ⊗[ℂ]
      UniversalEnvelopingAlgebra ℂ (NUp m) ≃ₗ[ℂ] UniversalEnvelopingAlgebra ℂ (BBorel m) :=
  (TensorProduct.congr
    (TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℂ
      (LieSubalgebra.equivOfLe TauCeti.diagonalCartan_le_upperTriangular)).toLinearEquiv
    (TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℂ
      (LieSubalgebra.equivOfLe TauCeti.strictUpperTriangular_le_upperTriangular)).toLinearEquiv
    ).trans (LieSubalgebra.mulEquiv _ _ (isCompl_diagonalCartan_strictUpper_ofLe m))

private theorem glBorelMulEquiv_tmul (m : ℕ) (h : UniversalEnvelopingAlgebra ℂ (HCartan m))
    (e : UniversalEnvelopingAlgebra ℂ (NUp m)) :
    glBorelMulEquiv m (h ⊗ₜ e) =
      TauCeti.UniversalEnvelopingAlgebra.map ℂ
          (LieSubalgebra.inclusion TauCeti.diagonalCartan_le_upperTriangular) h *
        TauCeti.UniversalEnvelopingAlgebra.map ℂ
          (LieSubalgebra.inclusion TauCeti.strictUpperTriangular_le_upperTriangular) e := by
  have hc (A : LieSubalgebra ℂ (Gl m)) (hA : A ≤ BBorel m) :
      (TauCeti.UniversalEnvelopingAlgebra.map ℂ (A.ofLe hA).incl).comp
          (TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℂ (LieSubalgebra.equivOfLe hA)).toAlgHom =
        TauCeti.UniversalEnvelopingAlgebra.map ℂ (LieSubalgebra.inclusion hA) := by
    rw [TauCeti.UniversalEnvelopingAlgebra.mapEquiv_toAlgHom,
      ← TauCeti.UniversalEnvelopingAlgebra.map_comp]; congr 1
  simp only [glBorelMulEquiv, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    LieSubalgebra.mulEquiv_tmul, AlgEquiv.toLinearEquiv_apply]
  exact congrArg₂ (· * ·) (AlgHom.congr_fun (hc _ _) h) (AlgHom.congr_fun (hc _ _) e)

private noncomputable def glTriangularMulEquiv (m : ℕ) :
    UniversalEnvelopingAlgebra ℂ (NLow m) ⊗[ℂ]
      (UniversalEnvelopingAlgebra ℂ (HCartan m) ⊗[ℂ]
        UniversalEnvelopingAlgebra ℂ (NUp m)) ≃ₗ[ℂ] UGl m :=
  (TensorProduct.congr (LinearEquiv.refl ℂ _) (glBorelMulEquiv m)).trans
    (LieSubalgebra.mulEquiv _ _ (isCompl_strictLower_upper m))

@[simp]
private theorem glTriangularMulEquiv_tmul (m : ℕ) (f : UniversalEnvelopingAlgebra ℂ (NLow m))
    (h : UniversalEnvelopingAlgebra ℂ (HCartan m)) (e : UniversalEnvelopingAlgebra ℂ (NUp m)) :
    glTriangularMulEquiv m (f ⊗ₜ (h ⊗ₜ e)) = mapLow m f * mapCartan m h * mapUp m e := by
  simp only [glTriangularMulEquiv, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    LinearEquiv.refl_apply, glBorelMulEquiv_tmul, LieSubalgebra.mulEquiv_tmul, map_mul,
    ← AlgHom.comp_apply, TauCeti.UniversalEnvelopingAlgebra.map_incl_comp_map_inclusion, mul_assoc]

@[simp]
private theorem glTriangularMulEquiv_symm_mul_mul (m : ℕ)
    (f : UniversalEnvelopingAlgebra ℂ (NLow m)) (h : UniversalEnvelopingAlgebra ℂ (HCartan m))
    (e : UniversalEnvelopingAlgebra ℂ (NUp m)) :
    (glTriangularMulEquiv m).symm (mapLow m f * mapCartan m h * mapUp m e) = f ⊗ₜ (h ⊗ₜ e) := by
  rw [← glTriangularMulEquiv_tmul, LinearEquiv.symm_apply_apply]

private theorem linearMap_ext_glTriangular {m : ℕ} {V : Type*} [AddCommMonoid V] [Module ℂ V]
    {g g' : UGl m →ₗ[ℂ] V}
    (hg : ∀ (f : UniversalEnvelopingAlgebra ℂ (NLow m))
        (h : UniversalEnvelopingAlgebra ℂ (HCartan m))
        (e : UniversalEnvelopingAlgebra ℂ (NUp m)),
      g (mapLow m f * mapCartan m h * mapUp m e) =
        g' (mapLow m f * mapCartan m h * mapUp m e)) : g = g' := by
  have hcomp : g ∘ₗ (glTriangularMulEquiv m).toLinearMap =
      g' ∘ₗ (glTriangularMulEquiv m).toLinearMap :=
    TensorProduct.ext_threefold' fun f h e ↦ by
      simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, glTriangularMulEquiv_tmul] using
        hg f h e
  refine LinearMap.ext fun u ↦ ?_
  obtain ⟨t, rfl⟩ := (glTriangularMulEquiv m).surjective u
  exact LinearMap.congr_fun hcomp t

private noncomputable def glLowerCartanProj (m : ℕ) :
    UGl m →ₗ[ℂ] UniversalEnvelopingAlgebra ℂ (NLow m) ⊗[ℂ]
      UniversalEnvelopingAlgebra ℂ (HCartan m) :=
  TensorProduct.map LinearMap.id
      ((TensorProduct.rid ℂ _).toLinearMap ∘ₗ (Coalgebra.counit (R := ℂ)).lTensor _) ∘ₗ
    (glTriangularMulEquiv m).symm.toLinearMap

@[simp]
private theorem glLowerCartanProj_mul_mul (m : ℕ) (f : UniversalEnvelopingAlgebra ℂ (NLow m))
    (h : UniversalEnvelopingAlgebra ℂ (HCartan m)) (e : UniversalEnvelopingAlgebra ℂ (NUp m)) :
    glLowerCartanProj m (mapLow m f * mapCartan m h * mapUp m e) =
      Coalgebra.counit (R := ℂ) e • (f ⊗ₜ h) := by
  simp [glLowerCartanProj, TensorProduct.tmul_smul]

/-- Triangular PBW projection $U(\mathfrak{gl}_m(\mathbb{C})) \to U(\mathfrak{h})$
extracting the $U(\mathfrak{h})$ component modulo
$\mathfrak{n}^- U(\mathfrak{gl}_m) + U(\mathfrak{gl}_m) \mathfrak{n}^+$. -/
noncomputable def glCartanProj (m : ℕ) :
    UGl m →ₗ[ℂ] UniversalEnvelopingAlgebra ℂ (HCartan m) :=
  (TensorProduct.lid ℂ _).toLinearMap ∘ₗ
    (Coalgebra.counit (R := ℂ)).rTensor _ ∘ₗ glLowerCartanProj m

@[simp]
private theorem glCartanProj_mul_mul (m : ℕ) (f : UniversalEnvelopingAlgebra ℂ (NLow m))
    (h : UniversalEnvelopingAlgebra ℂ (HCartan m)) (e : UniversalEnvelopingAlgebra ℂ (NUp m)) :
    glCartanProj m (mapLow m f * mapCartan m h * mapUp m e) =
      (Coalgebra.counit (R := ℂ) f * Coalgebra.counit (R := ℂ) e) • h := by
  simp [glCartanProj, mul_smul, smul_comm (Coalgebra.counit (R := ℂ) f)]

@[simp]
theorem glCartanProj_map_incl (m : ℕ) (h : UniversalEnvelopingAlgebra ℂ (HCartan m)) :
    glCartanProj m (mapCartan m h) = h := by simpa using glCartanProj_mul_mul m 1 h 1

@[simp]
theorem glCartanProj_algebraMap (m : ℕ) (r : ℂ) :
    glCartanProj m (algebraMap ℂ (UGl m) r) = algebraMap ℂ _ r := by
  rw [← AlgHom.commutes (mapCartan m) r, glCartanProj_map_incl]

@[simp]
theorem glCartanProj_one (m : ℕ) : glCartanProj m 1 = 1 := by
  simpa using glCartanProj_algebraMap m 1

private theorem glLowerCartanProj_mul_ι_of_mem_strictUpper {m : ℕ} {x : Gl m}
    (hx : x ∈ NUp m) (u : UGl m) :
    glLowerCartanProj m (u * UniversalEnvelopingAlgebra.ι ℂ x) = 0 := by
  have hι : UniversalEnvelopingAlgebra.ι ℂ x = mapUp m (UniversalEnvelopingAlgebra.ι ℂ ⟨x, hx⟩) :=
    by rw [TauCeti.UniversalEnvelopingAlgebra.map_ι, LieSubalgebra.coe_incl]
  have key : glLowerCartanProj m ∘ₗ LinearMap.mulRight ℂ (UniversalEnvelopingAlgebra.ι ℂ x) = 0 :=
    linearMap_ext_glTriangular fun f h e ↦ by
      rw [LinearMap.comp_apply, LinearMap.mulRight_apply, mul_assoc, hι, ← map_mul,
        glLowerCartanProj_mul_mul]; simp
  simpa using LinearMap.congr_fun key u

theorem glCartanProj_mul_ι_of_mem_strictUpper {m : ℕ} {x : Gl m}
    (hx : x ∈ NUp m) (u : UGl m) :
    glCartanProj m (u * UniversalEnvelopingAlgebra.ι ℂ x) = 0 := by
  rw [glCartanProj, LinearMap.comp_apply, LinearMap.comp_apply,
    glLowerCartanProj_mul_ι_of_mem_strictUpper hx u, map_zero, map_zero]

theorem glCartanProj_ι_mul_of_mem_strictLower {m : ℕ} {x : Gl m}
    (hx : x ∈ NLow m) (u : UGl m) :
    glCartanProj m (UniversalEnvelopingAlgebra.ι ℂ x * u) = 0 := by
  have hι : UniversalEnvelopingAlgebra.ι ℂ x = mapLow m (UniversalEnvelopingAlgebra.ι ℂ ⟨x, hx⟩) :=
    by rw [TauCeti.UniversalEnvelopingAlgebra.map_ι, LieSubalgebra.coe_incl]
  have key : glCartanProj m ∘ₗ LinearMap.mulLeft ℂ (UniversalEnvelopingAlgebra.ι ℂ x) = 0 :=
    linearMap_ext_glTriangular fun f h e ↦ by
      rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, ← mul_assoc, ← mul_assoc, hι, ← map_mul,
        glCartanProj_mul_mul]; simp
  simpa using LinearMap.congr_fun key u

private theorem exists_counit_eq_zero_ι_mul_strictLower {m : ℕ} (h : HCartan m)
    (f : UniversalEnvelopingAlgebra ℂ (NLow m)) :
    ∃ g : UniversalEnvelopingAlgebra ℂ (NLow m), Coalgebra.counit (R := ℂ) g = 0 ∧
      UniversalEnvelopingAlgebra.ι ℂ (h : Gl m) * mapLow m f =
        mapLow m f * UniversalEnvelopingAlgebra.ι ℂ (h : Gl m) + mapLow m g := by
  induction f using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
  | ι y =>
    have hy : ⁅(h : Gl m), (y : Gl m)⁆ ∈ NLow m :=
      TauCeti.mem_strictLowerTriangular_iff.mpr fun i j hij ↦ by
        rw [TauCeti.lie_apply_of_mem_diagonalCartan h.2,
          TauCeti.mem_strictLowerTriangular_iff.mp y.2 i j hij, mul_zero]
    refine ⟨UniversalEnvelopingAlgebra.ι ℂ ⟨_, hy⟩,
      TauCeti.UniversalEnvelopingAlgebra.counit_ι ℂ _ _, ?_⟩
    simp only [TauCeti.UniversalEnvelopingAlgebra.map_ι, LieSubalgebra.coe_incl]
    rw [LieHom.map_lie, Ring.lie_def]; abel
  | algebraMap r => exact ⟨0, map_zero _, by simp [Algebra.commutes]⟩
  | add f f' hf hf' =>
    obtain ⟨g, hg, hfg⟩ := hf; obtain ⟨g', hg', hfg'⟩ := hf'
    exact ⟨g + g', by simp [hg, hg'], by simp only [map_add, mul_add, add_mul, hfg, hfg']; abel⟩
  | mul f f' hf hf' =>
    obtain ⟨g, hg, hfg⟩ := hf; obtain ⟨g', hg', hfg'⟩ := hf'
    refine ⟨g * f' + f * g', by simp [hg, hg'], ?_⟩
    rw [map_mul, ← mul_assoc, hfg, add_mul, mul_assoc, hfg']
    simp only [map_add, map_mul]; noncomm_ring

theorem glCartanProj_ι_coe_mul {m : ℕ} (h : HCartan m) (u : UGl m) :
    glCartanProj m (UniversalEnvelopingAlgebra.ι ℂ (h : Gl m) * u) =
      UniversalEnvelopingAlgebra.ι ℂ h * glCartanProj m u := by
  have hι : UniversalEnvelopingAlgebra.ι ℂ (h : Gl m) =
      mapCartan m (UniversalEnvelopingAlgebra.ι ℂ h) := by
    rw [TauCeti.UniversalEnvelopingAlgebra.map_ι, LieSubalgebra.coe_incl]
  have key : glCartanProj m ∘ₗ LinearMap.mulLeft ℂ (UniversalEnvelopingAlgebra.ι ℂ (h : Gl m)) =
      LinearMap.mulLeft ℂ (UniversalEnvelopingAlgebra.ι ℂ h) ∘ₗ glCartanProj m :=
    linearMap_ext_glTriangular fun f k e ↦ by
      obtain ⟨g, hg, hfg⟩ := exists_counit_eq_zero_ι_mul_strictLower h f
      have hmul : UniversalEnvelopingAlgebra.ι ℂ (h : Gl m) *
            (mapLow m f * mapCartan m k * mapUp m e) =
          mapLow m f * mapCartan m (UniversalEnvelopingAlgebra.ι ℂ h * k) * mapUp m e +
            mapLow m g * mapCartan m k * mapUp m e := by
        rw [← mul_assoc, ← mul_assoc, hfg, add_mul, add_mul,
          mul_assoc _ (UniversalEnvelopingAlgebra.ι ℂ _), hι, ← map_mul]
      rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, hmul, map_add, glCartanProj_mul_mul,
        glCartanProj_mul_mul]; simp [hg]
  simpa using LinearMap.congr_fun key u

/-! ### Congruence of central elements modulo $U(\mathfrak{gl}_m)\mathfrak{n}^+$ -/

private noncomputable def strictUpperLeftIdeal (m : ℕ) : Submodule ℂ (UGl m) :=
  Submodule.span ℂ {w : UGl m | ∃ (u : UGl m) (x : Gl m),
    x ∈ NUp m ∧ u * UniversalEnvelopingAlgebra.ι ℂ x = w}

private theorem mul_ι_mem_strictUpperLeftIdeal {m : ℕ} (u : UGl m) {x : Gl m} (hx : x ∈ NUp m) :
    u * UniversalEnvelopingAlgebra.ι ℂ x ∈ strictUpperLeftIdeal m :=
  Submodule.subset_span ⟨u, x, hx, rfl⟩

private theorem mul_mem_strictUpperLeftIdeal_left {m : ℕ} (v : UGl m) {w : UGl m}
    (hw : w ∈ strictUpperLeftIdeal m) : v * w ∈ strictUpperLeftIdeal m := by
  refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
    (fun a b _ _ ha hb ↦ by rw [mul_add]; exact add_mem ha hb)
    (fun c a _ ha ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha) hw
  obtain ⟨u, x, hx, rfl⟩ := hy; rw [← mul_assoc]; exact mul_ι_mem_strictUpperLeftIdeal (v * u) hx

private theorem mul_ι_cartan_mem_strictUpperLeftIdeal {m : ℕ} {w : UGl m}
    (hw : w ∈ strictUpperLeftIdeal m) (h : HCartan m) :
    w * UniversalEnvelopingAlgebra.ι ℂ (h : Gl m) ∈ strictUpperLeftIdeal m := by
  refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
    (fun a b _ _ ha hb ↦ by rw [add_mul]; exact add_mem ha hb)
    (fun c a _ ha ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha) hw
  obtain ⟨u, x, hx, rfl⟩ := hy
  have hxh : ⁅x, (h : Gl m)⁆ ∈ NUp m :=
    TauCeti.lie_mem_strictUpperTriangular (TauCeti.strictUpperTriangular_le_upperTriangular hx)
      (TauCeti.diagonalCartan_le_upperTriangular h.2)
  have hcomm : UniversalEnvelopingAlgebra.ι ℂ x * UniversalEnvelopingAlgebra.ι ℂ (h : Gl m) =
      UniversalEnvelopingAlgebra.ι ℂ (h : Gl m) * UniversalEnvelopingAlgebra.ι ℂ x +
        UniversalEnvelopingAlgebra.ι ℂ ⁅x, (h : Gl m)⁆ := by rw [LieHom.map_lie, Ring.lie_def]; abel
  rw [mul_assoc, hcomm, mul_add, ← mul_assoc]
  exact add_mem (mul_ι_mem_strictUpperLeftIdeal _ hx) (mul_ι_mem_strictUpperLeftIdeal u hxh)

private theorem mul_map_cartan_mem_strictUpperLeftIdeal {m : ℕ}
    (k : UniversalEnvelopingAlgebra ℂ (HCartan m)) :
    ∀ {w : UGl m}, w ∈ strictUpperLeftIdeal m → w * mapCartan m k ∈ strictUpperLeftIdeal m := by
  induction k using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
  | ι h =>
    intro w hw; rw [TauCeti.UniversalEnvelopingAlgebra.map_ι, LieSubalgebra.coe_incl]
    exact mul_ι_cartan_mem_strictUpperLeftIdeal hw h
  | algebraMap r =>
    intro w hw; rw [AlgHom.commutes, ← Algebra.commutes r w, ← Algebra.smul_def]
    exact Submodule.smul_mem _ r hw
  | add k₁ k₂ h₁ h₂ => intro w hw; rw [map_add, mul_add]; exact add_mem (h₁ hw) (h₂ hw)
  | mul k₁ k₂ h₁ h₂ => intro w hw; rw [map_mul, ← mul_assoc]; exact h₂ (h₁ hw)

private theorem glLowerCartanProj_eq_zero_of_mem_strictUpperLeftIdeal {m : ℕ} {w : UGl m}
    (hw : w ∈ strictUpperLeftIdeal m) : glLowerCartanProj m w = 0 := by
  refine Submodule.span_induction (fun y hy ↦ ?_) (map_zero _)
    (fun a b _ _ ha hb ↦ by simp [ha, hb]) (fun c a _ ha ↦ by simp [ha]) hw
  obtain ⟨u, x, hx, rfl⟩ := hy; exact glLowerCartanProj_mul_ι_of_mem_strictUpper hx u

private theorem glCartanProj_eq_zero_of_mem_strictUpperLeftIdeal {m : ℕ} {w : UGl m}
    (hw : w ∈ strictUpperLeftIdeal m) : glCartanProj m w = 0 := by
  rw [glCartanProj, LinearMap.comp_apply, LinearMap.comp_apply,
    glLowerCartanProj_eq_zero_of_mem_strictUpperLeftIdeal hw, map_zero, map_zero]

private theorem map_strictUpper_sub_counit_mem_strictUpperLeftIdeal {m : ℕ}
    (e : UniversalEnvelopingAlgebra ℂ (NUp m)) :
    mapUp m e - algebraMap ℂ (UGl m) (Coalgebra.counit e) ∈ strictUpperLeftIdeal m := by
  induction e using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
  | ι x =>
    rw [TauCeti.UniversalEnvelopingAlgebra.counit_ι, map_zero, sub_zero,
      TauCeti.UniversalEnvelopingAlgebra.map_ι, LieSubalgebra.coe_incl,
      ← one_mul (UniversalEnvelopingAlgebra.ι ℂ (x : Gl m))]
    exact mul_ι_mem_strictUpperLeftIdeal 1 x.2
  | algebraMap r =>
    rw [← Bialgebra.counitAlgHom_apply, AlgHom.commutes, AlgHom.commutes,
      Algebra.algebraMap_self, RingHom.id_apply, sub_self]; exact zero_mem _
  | add e₁ e₂ h₁ h₂ => rw [map_add, map_add, map_add, add_sub_add_comm]; exact add_mem h₁ h₂
  | mul e₁ e₂ h₁ h₂ =>
    rw [map_mul, ← Bialgebra.counitAlgHom_apply, map_mul, Bialgebra.counitAlgHom_apply,
      Bialgebra.counitAlgHom_apply, map_mul]
    have hsplit :
        mapUp m e₁ * mapUp m e₂ -
          algebraMap ℂ (UGl m) (Coalgebra.counit e₁) *
            algebraMap ℂ (UGl m) (Coalgebra.counit e₂) =
        mapUp m e₁ * (mapUp m e₂ - algebraMap ℂ (UGl m) (Coalgebra.counit e₂)) +
          Coalgebra.counit (R := ℂ) e₂ •
            (mapUp m e₁ - algebraMap ℂ (UGl m) (Coalgebra.counit e₁)) := by
      rw [mul_sub, smul_sub, Algebra.smul_def, Algebra.smul_def,
        Algebra.commutes (Coalgebra.counit e₂) (mapUp m e₁),
        Algebra.commutes (Coalgebra.counit e₂)]; abel
    rw [hsplit]
    exact add_mem (mul_mem_strictUpperLeftIdeal_left _ h₂) (Submodule.smul_mem _ _ h₁)

private theorem sub_mulMap_glLowerCartanProj_mem_strictUpperLeftIdeal {m : ℕ} (u : UGl m) :
    u - LieSubalgebra.mulMap (NLow m) (HCartan m) (glLowerCartanProj m u) ∈
      strictUpperLeftIdeal m := by
  let φ : UGl m →ₗ[ℂ] UGl m :=
    LinearMap.id - LieSubalgebra.mulMap (NLow m) (HCartan m) ∘ₗ glLowerCartanProj m
  have hker : (strictUpperLeftIdeal m).mkQ ∘ₗ φ = 0 :=
    linearMap_ext_glTriangular fun f h e ↦ by
      rw [LinearMap.comp_apply, LinearMap.zero_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      simp only [φ, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
        glLowerCartanProj_mul_mul, map_smul, LieSubalgebra.mulMap_tmul]
      have hrewrite :
          mapLow m f * mapCartan m h * mapUp m e -
              Coalgebra.counit (R := ℂ) e • (mapLow m f * mapCartan m h) =
            (mapLow m f * mapCartan m h) *
              (mapUp m e - algebraMap ℂ (UGl m) (Coalgebra.counit e)) := by
        rw [mul_sub, Algebra.smul_def, Algebra.commutes]
      rw [hrewrite]
      exact mul_mem_strictUpperLeftIdeal_left _
        (map_strictUpper_sub_counit_mem_strictUpperLeftIdeal e)
  have hu := LinearMap.congr_fun hker u
  rwa [LinearMap.comp_apply, LinearMap.zero_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero] at hu

private abbrev LowerIdx (m : ℕ) := {pq : Fin m ×ₗ Fin m // (ofLex pq).2 < (ofLex pq).1}

private def strictLowerEquivFun (m : ℕ) : NLow m ≃ₗ[ℂ] (LowerIdx m → ℂ) where
  toFun A pq := (A : Gl m) (ofLex pq.1).1 (ofLex pq.1).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun g := ⟨Matrix.of fun i j ↦ if h : j < i then g ⟨toLex (i, j), h⟩ else 0,
    TauCeti.mem_strictLowerTriangular_iff.mpr fun _ _ hij ↦ dite_eq_right (not_lt.mpr hij)⟩
  left_inv A := Subtype.ext <| Matrix.ext fun i j ↦ by
    by_cases hij : j < i
    · simp [hij]
    · simp [hij, TauCeti.mem_strictLowerTriangular_iff.mp A.2 i j (not_lt.mp hij)]
  right_inv g := funext fun pq ↦ by
    rcases pq with ⟨pq, hpq⟩
    simpa using dite_eq_left hpq

private noncomputable def strictLowerBasis (m : ℕ) : Module.Basis (LowerIdx m) ℂ (NLow m) :=
  Module.Basis.ofEquivFun (strictLowerEquivFun m)

private theorem strictLowerBasis_apply (m : ℕ) (pq : LowerIdx m) :
    (strictLowerBasis m pq : Gl m) = Matrix.single (ofLex pq.1).1 (ofLex pq.1).2 1 := by
  rw [strictLowerBasis, Module.Basis.coe_ofEquivFun]
  ext i j
  change (if h : j < i then Pi.single (M := fun _ : LowerIdx m ↦ ℂ) pq (1 : ℂ) ⟨toLex (i, j), h⟩
      else 0) =
    Matrix.single (ofLex pq.1).1 (ofLex pq.1).2 (1 : ℂ) i j
  rw [Matrix.single_apply]
  by_cases hji : j < i
  · rw [dite_eq_left hji]
    change Pi.single (M := fun _ : LowerIdx m ↦ ℂ) pq (1 : ℂ) ⟨toLex (i, j), hji⟩ = _
    rw [Pi.single_apply]
    rcases pq with ⟨pq, hpq⟩
    by_cases h : (ofLex pq).1 = i ∧ (ofLex pq).2 = j
    · rcases h with ⟨h1, h2⟩
      have heq : (⟨toLex (i, j), hji⟩ : LowerIdx m) = ⟨pq, hpq⟩ := by
        apply Subtype.ext; apply ofLex.injective; exact Prod.ext h1.symm h2.symm
      rw [ite_eq_left heq, ite_eq_left ⟨h1, h2⟩]
    · have hne : (⟨toLex (i, j), hji⟩ : LowerIdx m) ≠ ⟨pq, hpq⟩ := by
        intro heq; apply h
        have hp : ofLex (toLex (i, j)) = ofLex pq := congrArg (ofLex ∘ Subtype.val) heq
        exact ⟨congrArg Prod.fst hp.symm, congrArg Prod.snd hp.symm⟩
      rw [ite_eq_right hne, ite_eq_right h]
  · rw [dite_eq_right hji]
    have h2 : ¬((ofLex pq.1).1 = i ∧ (ofLex pq.1).2 = j) := by
      rintro ⟨h1, h2⟩; exact hji (h1 ▸ h2 ▸ pq.2)
    rw [ite_eq_right h2]

private def lowerHeightMatrix (m : ℕ) : Gl m := Matrix.diagonal fun i : Fin m ↦ (i : ℂ)

private def lowerWordWeight {m : ℕ} (l : List (LowerIdx m)) : ℕ :=
  (l.map fun pq ↦ ((ofLex pq.1).1 : ℕ) - ((ofLex pq.1).2 : ℕ)).sum

private theorem lie_lowerHeightMatrix_pbwMonomial {m : ℕ} (l : List (LowerIdx m)) :
    UniversalEnvelopingAlgebra.ι ℂ (lowerHeightMatrix m) *
        mapLow m (TauCeti.UniversalEnvelopingAlgebra.pbwMonomial ℂ _ (strictLowerBasis m) l) -
      mapLow m (TauCeti.UniversalEnvelopingAlgebra.pbwMonomial ℂ _ (strictLowerBasis m) l) *
        UniversalEnvelopingAlgebra.ι ℂ (lowerHeightMatrix m) =
      (lowerWordWeight l : ℂ) •
        mapLow m (TauCeti.UniversalEnvelopingAlgebra.pbwMonomial ℂ _ (strictLowerBasis m) l) := by
  induction l with
  | nil => simp [TauCeti.UniversalEnvelopingAlgebra.pbwMonomial_def, lowerWordWeight]
  | cons pq l ih =>
    have hsingle :
        UniversalEnvelopingAlgebra.ι ℂ (lowerHeightMatrix m) *
            UniversalEnvelopingAlgebra.ι ℂ (strictLowerBasis m pq : Gl m) -
          UniversalEnvelopingAlgebra.ι ℂ (strictLowerBasis m pq : Gl m) *
            UniversalEnvelopingAlgebra.ι ℂ (lowerHeightMatrix m) =
          ((((ofLex pq.1).1 : ℕ) - ((ofLex pq.1).2 : ℕ) : ℕ) : ℂ) •
            UniversalEnvelopingAlgebra.ι ℂ (strictLowerBasis m pq : Gl m) := by
      rw [← Ring.lie_def, ← LieHom.map_lie, strictLowerBasis_apply, lowerHeightMatrix,
        TauCeti.lie_single_of_mem_diagonalCartan (TauCeti.diagonal_mem_diagonalCartan _),
        Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, map_smul, Nat.cast_sub pq.2.le]
    set X := UniversalEnvelopingAlgebra.ι ℂ (lowerHeightMatrix m)
    set Y := UniversalEnvelopingAlgebra.ι ℂ (strictLowerBasis m pq : Gl m)
    set Z := mapLow m (TauCeti.UniversalEnvelopingAlgebra.pbwMonomial ℂ _ (strictLowerBasis m) l)
    have hcons :
        mapLow m (TauCeti.UniversalEnvelopingAlgebra.pbwMonomial ℂ _
            (strictLowerBasis m) (pq :: l)) = Y * Z := by
      rw [TauCeti.UniversalEnvelopingAlgebra.pbwMonomial_def, List.map_cons, List.map_cons,
        List.prod_cons, map_mul, TauCeti.UniversalEnvelopingAlgebra.map_ι,
        LieSubalgebra.coe_incl, ← TauCeti.UniversalEnvelopingAlgebra.pbwMonomial_def]
    have hleib : X * (Y * Z) - (Y * Z) * X = (X * Y - Y * X) * Z + Y * (X * Z - Z * X) := by
      noncomm_ring
    rw [hcons, hleib, hsingle, ih, smul_mul_assoc, mul_smul_comm, ← add_smul]
    simp [lowerWordWeight, Nat.cast_add]

private theorem lie_lowerHeightMatrix_mem_strictUpperLeftIdeal {m : ℕ} {w : UGl m}
    (hw : w ∈ strictUpperLeftIdeal m) :
    UniversalEnvelopingAlgebra.ι ℂ (lowerHeightMatrix m) * w -
        w * UniversalEnvelopingAlgebra.ι ℂ (lowerHeightMatrix m) ∈ strictUpperLeftIdeal m :=
  sub_mem (mul_mem_strictUpperLeftIdeal_left _ hw)
    (mul_ι_cartan_mem_strictUpperLeftIdeal hw ⟨_, TauCeti.diagonal_mem_diagonalCartan _⟩)

private theorem sub_map_glCartanProj_mem_strictUpperLeftIdeal {m : ℕ} {z : UGl m}
    (hz : z ∈ Subalgebra.center ℂ (UGl m)) :
    z - mapCartan m (glCartanProj m z) ∈ strictUpperLeftIdeal m := by
  classical
  set bL := (strictLowerBasis m).pbwBasis
  set bH := Module.Basis.ofVectorSpace ℂ (UniversalEnvelopingAlgebra ℂ (HCartan m))
  set bT := bL.tensorProduct bH
  set t := glLowerCartanProj m z
  have ht_eq : t = ∑ p ∈ (bT.repr t).support, (bT.repr t p) • (bL p.1 ⊗ₜ[ℂ] bH p.2) := by
    have h := (bT.linearCombination_repr t).symm
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at h
    exact h.trans (Finset.sum_congr rfl fun p _ ↦ by rw [Module.Basis.tensorProduct_apply])
  have hα_zero : ∀ p ∈ (bT.repr t).support, p.1 = 0 := by
    have hbr := lie_lowerHeightMatrix_mem_strictUpperLeftIdeal
      (sub_mulMap_glLowerCartanProj_mem_strictUpperLeftIdeal z)
    have hz_comm : UniversalEnvelopingAlgebra.ι ℂ (lowerHeightMatrix m) * z =
        z * UniversalEnvelopingAlgebra.ι ℂ (lowerHeightMatrix m) :=
      (Subalgebra.mem_center_iff.mp hz) _
    have hbr_eq :
        UniversalEnvelopingAlgebra.ι ℂ (lowerHeightMatrix m) *
            (z - LieSubalgebra.mulMap (NLow m) (HCartan m) t) -
          (z - LieSubalgebra.mulMap (NLow m) (HCartan m) t) *
            UniversalEnvelopingAlgebra.ι ℂ (lowerHeightMatrix m) =
        -(UniversalEnvelopingAlgebra.ι ℂ (lowerHeightMatrix m) *
            LieSubalgebra.mulMap (NLow m) (HCartan m) t -
          LieSubalgebra.mulMap (NLow m) (HCartan m) t *
            UniversalEnvelopingAlgebra.ι ℂ (lowerHeightMatrix m)) := by
      rw [mul_sub, sub_mul, hz_comm]; abel
    rw [hbr_eq, neg_mem_iff] at hbr
    have hcart_comm (k : UniversalEnvelopingAlgebra ℂ (HCartan m)) :
        mapCartan m k * UniversalEnvelopingAlgebra.ι ℂ (lowerHeightMatrix m) =
          UniversalEnvelopingAlgebra.ι ℂ (lowerHeightMatrix m) * mapCartan m k := by
      let h₀ : HCartan m := ⟨lowerHeightMatrix m, TauCeti.diagonal_mem_diagonalCartan _⟩
      have hι : UniversalEnvelopingAlgebra.ι ℂ (lowerHeightMatrix m) =
          mapCartan m (UniversalEnvelopingAlgebra.ι ℂ h₀) := by
        rw [TauCeti.UniversalEnvelopingAlgebra.map_ι, LieSubalgebra.coe_incl]
      rw [hι, ← map_mul, ← map_mul, mul_comm]
    have hterm (α : LowerIdx m →₀ ℕ) (k : UniversalEnvelopingAlgebra ℂ (HCartan m)) :
        UniversalEnvelopingAlgebra.ι ℂ (lowerHeightMatrix m) * (mapLow m (bL α) * mapCartan m k) -
          (mapLow m (bL α) * mapCartan m k) *
            UniversalEnvelopingAlgebra.ι ℂ (lowerHeightMatrix m) =
        (lowerWordWeight (α.toMultiset.sort (· ≤ ·)) : ℂ) •
          (mapLow m (bL α) * mapCartan m k) := by
      rw [mul_assoc _ _ (UniversalEnvelopingAlgebra.ι ℂ _), hcart_comm, ← mul_assoc,
        ← mul_assoc, ← sub_mul]
      have hl := lie_lowerHeightMatrix_pbwMonomial (α.toMultiset.sort (· ≤ ·))
      rw [← Module.Basis.pbwBasis_apply (strictLowerBasis m) α] at hl
      change (_ - _) * _ = _; rw [hl, smul_mul_assoc]
    have hproj0 := glLowerCartanProj_eq_zero_of_mem_strictUpperLeftIdeal hbr
    rw [ht_eq, map_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib] at hproj0
    simp only [map_smul, LieSubalgebra.mulMap_tmul, smul_mul_assoc, mul_smul_comm,
      ← smul_sub, hterm, smul_smul] at hproj0
    have hproj_term (α : LowerIdx m →₀ ℕ) (k : UniversalEnvelopingAlgebra ℂ (HCartan m)) :
        glLowerCartanProj m (mapLow m (bL α) * mapCartan m k) = bL α ⊗ₜ k := by
      simpa using glLowerCartanProj_mul_mul m (bL α) k 1
    rw [map_sum] at hproj0; simp only [map_smul, hproj_term] at hproj0
    intro p hp; by_contra hp0
    obtain ⟨pq, hpq⟩ := Finsupp.support_nonempty_iff.mpr hp0
    have hmem_sort : pq ∈ p.1.toMultiset.sort (· ≤ ·) := by
      rw [Multiset.mem_sort, Finsupp.mem_toMultiset]; exact hpq
    have hwt_pos : 0 < lowerWordWeight (p.1.toMultiset.sort (· ≤ ·)) := by
      have hpq_pos : 0 < ((ofLex pq.1).1 : ℕ) - ((ofLex pq.1).2 : ℕ) := Nat.sub_pos_of_lt pq.2
      unfold lowerWordWeight
      have hle : ((ofLex pq.1).1 : ℕ) - ((ofLex pq.1).2 : ℕ) ≤
          ((p.1.toMultiset.sort (· ≤ ·)).map fun q ↦
            ((ofLex q.1).1 : ℕ) - ((ofLex q.1).2 : ℕ)).sum :=
        List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ (List.mem_map_of_mem hmem_sort)
      omega
    have hcoord := congrArg (fun v ↦ (Finsupp.lapply p : ((LowerIdx m →₀ ℕ) × _ →₀ ℂ) →ₗ[ℂ] ℂ)
        (bT.repr v)) hproj0
    simp only [map_sum, map_smul, Finsupp.lapply_apply, smul_eq_mul, map_zero] at hcoord
    have hbt_apply (q : (LowerIdx m →₀ ℕ) × _) :
        bT.repr (bL q.1 ⊗ₜ bH q.2) p = if q = p then 1 else 0 := by
      rw [← Module.Basis.tensorProduct_apply bL bH q.1 q.2, Module.Basis.repr_self,
        Finsupp.single_apply]
    simp_rw [hbt_apply] at hcoord
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', hp, ↓reduceIte] at hcoord
    rcases mul_eq_zero.mp hcoord with hc | hc
    · exact (Finsupp.mem_support_iff.mp hp) hc
    · exact (Nat.cast_ne_zero.mpr hwt_pos.ne') hc
  have hmul_eq : LieSubalgebra.mulMap (NLow m) (HCartan m) t = mapCartan m (glCartanProj m z) := by
    rw [glCartanProj, LinearMap.comp_apply, LinearMap.comp_apply]
    change LieSubalgebra.mulMap (NLow m) (HCartan m) t =
      mapCartan m ((TensorProduct.lid ℂ _).toLinearMap ((Coalgebra.counit (R := ℂ)).rTensor _ t))
    conv_lhs => rw [ht_eq, map_sum]
    conv_rhs => rw [ht_eq, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_; rw [hα_zero p hp]; simp [bL]
  rw [← hmul_eq]; exact sub_mulMap_glLowerCartanProj_mem_strictUpperLeftIdeal z

private theorem glCartanProj_mul_of_mem_center {m : ℕ} {z₁ z₂ : UGl m}
    (hz₁ : z₁ ∈ Subalgebra.center ℂ (UGl m)) (hz₂ : z₂ ∈ Subalgebra.center ℂ (UGl m)) :
    glCartanProj m (z₁ * z₂) = glCartanProj m z₁ * glCartanProj m z₂ := by
  set h₁ := glCartanProj m z₁; set h₂ := glCartanProj m z₂
  have hv₁ := sub_map_glCartanProj_mem_strictUpperLeftIdeal hz₁
  have hv₂ := sub_map_glCartanProj_mem_strictUpperLeftIdeal hz₂
  have hsplit : z₁ * z₂ = z₁ * (z₂ - mapCartan m h₂) + (z₁ - mapCartan m h₁) * mapCartan m h₂ +
      mapCartan m (h₁ * h₂) := by rw [map_mul]; noncomm_ring
  rw [hsplit, map_add, map_add,
    glCartanProj_eq_zero_of_mem_strictUpperLeftIdeal (mul_mem_strictUpperLeftIdeal_left z₁ hv₂),
    glCartanProj_eq_zero_of_mem_strictUpperLeftIdeal
      (mul_map_cartan_mem_strictUpperLeftIdeal h₂ hv₁),
    glCartanProj_map_incl, zero_add, zero_add]

/-- The canonical $\mathbb{C}$-algebra isomorphism
$\mathbb{C}[x_1,\dots,x_m] \simeq_{\mathbb{C}} U(\mathfrak{h})$ sending $X_i$ to $E_{ii}$. -/
noncomputable def glCartanPolyEquiv (m : ℕ) :
    MvPolynomial (Fin m) ℂ ≃ₐ[ℂ] UniversalEnvelopingAlgebra ℂ (HCartan m) :=
  TauCeti.UniversalEnvelopingAlgebra.mvPolynomialEquiv ℂ (HCartan m)
    (TauCeti.diagonalCartanBasis ℂ (Fin m))

theorem glCartanPolyEquiv_symm_ι_diagonalCartanBasis (m : ℕ) (i : Fin m) :
    (glCartanPolyEquiv m).symm
        (UniversalEnvelopingAlgebra.ι ℂ (TauCeti.diagonalCartanBasis ℂ (Fin m) i)) =
      MvPolynomial.X i := by
  simp [glCartanPolyEquiv]

/-- The linear Cartan projection $U(\mathfrak{gl}_m(\mathbb{C})) \to \mathbb{C}[x_1,\dots,x_m]$
obtained by composing `glCartanProj` with `(glCartanPolyEquiv m).symm`. -/
noncomputable def glCartanPolyLinear (m : ℕ) : UGl m →ₗ[ℂ] MvPolynomial (Fin m) ℂ :=
  (glCartanPolyEquiv m).symm.toLinearEquiv.toLinearMap ∘ₗ glCartanProj m

@[simp]
theorem glCartanPolyLinear_apply (m : ℕ) (u : UGl m) :
    glCartanPolyLinear m u = (glCartanPolyEquiv m).symm (glCartanProj m u) := by
  simp [glCartanPolyLinear]

/-- The unshifted Harish-Chandra algebra homomorphism
$Z(U(\mathfrak{gl}_m(\mathbb{C}))) \to \mathbb{C}[x_1,\dots,x_m]$. -/
noncomputable def glCartanPolyAlgHom (m : ℕ) :
    Subalgebra.center ℂ (UGl m) →ₐ[ℂ] MvPolynomial (Fin m) ℂ where
  toFun z := (glCartanPolyEquiv m).symm (glCartanProj m z.1)
  map_one' := by simp
  map_mul' z₁ z₂ := by rw [Subalgebra.coe_mul, glCartanProj_mul_of_mem_center z₁.2 z₂.2, map_mul]
  map_zero' := by simp
  map_add' z₁ z₂ := by simp
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Subalgebra.coe_smul, Subalgebra.coe_one, map_smul,
      glCartanProj_one, map_smul, map_one, Algebra.algebraMap_eq_smul_one]

theorem glCartanPolyAlgHom_apply (m : ℕ) (z : Subalgebra.center ℂ (UGl m)) :
    glCartanPolyAlgHom m z = glCartanPolyLinear m z.1 := by
  rw [glCartanPolyLinear_apply]; rfl

private theorem representation_eq_zero_of_mem_strictUpperLeftIdeal {m : ℕ}
    {M : Type*} [AddCommGroup M] [Module ℂ M] [LieRingModule (Gl m) M] [LieModule ℂ (Gl m) M]
    {v : M} (hupper : ∀ i j : Fin m, i < j → ⁅Matrix.single i j (1 : ℂ), v⁆ = 0)
    {w : UGl m} (hw : w ∈ strictUpperLeftIdeal m) :
    TauCeti.UniversalEnvelopingAlgebra.representation ℂ (Gl m) M w v = 0 := by
  refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
    (fun a b _ _ ha hb ↦ by rw [map_add, LinearMap.add_apply, ha, hb, add_zero])
    (fun c a _ ha ↦ by simp [ha]) hw
  obtain ⟨u, x, hx, rfl⟩ := hy
  have hxv : ⁅x, v⁆ = 0 := by
    rw [Matrix.matrix_eq_sum_single x, sum_lie]
    refine Finset.sum_eq_zero fun i _ ↦ ?_; rw [sum_lie]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rcases lt_or_ge i j with hij | hij
    · have hs : Matrix.single i j (x i j) = x i j • Matrix.single i j (1 : ℂ) := by
        rw [Matrix.smul_single, smul_eq_mul, mul_one]
      rw [hs, smul_lie, hupper i j hij, smul_zero]
    · rw [TauCeti.mem_strictUpperTriangular_iff.mp hx i j hij, Matrix.single_zero, zero_lie]
  rw [map_mul, mul_apply_eq_comp,
    TauCeti.UniversalEnvelopingAlgebra.representation_ι_apply, hxv, map_zero]

private theorem representation_map_glCartanPolyEquiv_apply {m : ℕ}
    {M : Type*} [AddCommGroup M] [Module ℂ M] [LieRingModule (Gl m) M] [LieModule ℂ (Gl m) M]
    {μ : Fin m → ℂ} {v : M}
    (hdiag : ∀ i : Fin m, ⁅Matrix.single i i (1 : ℂ), v⁆ = μ i • v)
    (p : MvPolynomial (Fin m) ℂ) :
    TauCeti.UniversalEnvelopingAlgebra.representation ℂ (Gl m) M
        (mapCartan m (glCartanPolyEquiv m p)) v = MvPolynomial.aeval μ p • v := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [MvPolynomial.C_eq_algebraMap, (glCartanPolyEquiv m).commutes, (mapCartan m).commutes,
      AlgHom.commutes, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self,
      AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
  | add p q hp hq =>
    rw [map_add, map_add, map_add, LinearMap.add_apply, hp, hq, map_add, add_smul]
  | mul_X p i hp =>
    have hX : glCartanPolyEquiv m (MvPolynomial.X i) =
        UniversalEnvelopingAlgebra.ι ℂ (TauCeti.diagonalCartanBasis ℂ (Fin m) i) :=
      TauCeti.UniversalEnvelopingAlgebra.mvPolynomialEquiv_X _ _ _ i
    rw [mul_comm p (MvPolynomial.X i), map_mul, map_mul, map_mul, mul_apply_eq_comp,
      hX, TauCeti.UniversalEnvelopingAlgebra.map_ι, LieSubalgebra.coe_incl,
      TauCeti.diagonalCartanBasis_apply, hp, map_smul,
      TauCeti.UniversalEnvelopingAlgebra.representation_ι_apply, hdiag i,
      map_mul, MvPolynomial.aeval_X, smul_smul, mul_comm]

theorem representation_center_apply_glCartanPolyAlgHom {m : ℕ}
    {M : Type*} [AddCommGroup M] [Module ℂ M] [LieRingModule (Gl m) M] [LieModule ℂ (Gl m) M]
    {μ : Fin m → ℂ} {v : M}
    (hdiag : ∀ i : Fin m, ⁅Matrix.single i i (1 : ℂ), v⁆ = μ i • v)
    (hupper : ∀ i j : Fin m, i < j → ⁅Matrix.single i j (1 : ℂ), v⁆ = 0)
    (z : Subalgebra.center ℂ (UGl m)) :
    TauCeti.UniversalEnvelopingAlgebra.representation ℂ (Gl m) M z.1 v =
      MvPolynomial.aeval μ (glCartanPolyAlgHom m z) • v := by
  have h0 := representation_eq_zero_of_mem_strictUpperLeftIdeal hupper
    (sub_map_glCartanProj_mem_strictUpperLeftIdeal z.2)
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at h0; rw [h0]
  have heq : glCartanProj m z.1 = glCartanPolyEquiv m (glCartanPolyAlgHom m z) :=
    ((glCartanPolyEquiv m).apply_symm_apply _).symm
  rw [heq, representation_map_glCartanPolyEquiv_apply hdiag]

/-! ### PBW filtration and leading term of the shifted Harish-Chandra map -/

/-- The diagonal projection $\mathfrak{gl}_m(\mathbb{C}) \to \mathbb{C}[x_1,\dots,x_m]$ sending a
matrix $A$ to $\sum_i A_{ii} X_i$. -/
@[expose] noncomputable def glDiagPoly (m : ℕ) : Gl m →ₗ[ℂ] MvPolynomial (Fin m) ℂ where
  toFun A := ∑ i : Fin m, A i i • MvPolynomial.X i
  map_add' A B := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c A := by simp [Finset.smul_sum, smul_smul]

@[simp]
theorem glDiagPoly_apply (m : ℕ) (A : Gl m) :
    glDiagPoly m A = ∑ i : Fin m, A i i • MvPolynomial.X i := rfl

/-- The diagonal restriction algebra homomorphism
$S(\mathfrak{gl}_m(\mathbb{C})) \to \mathbb{C}[x_1,\dots,x_m]$ extending `glDiagPoly`. -/
noncomputable def glDiagRestr (m : ℕ) :
    SymmetricAlgebra ℂ (Gl m) →ₐ[ℂ] MvPolynomial (Fin m) ℂ :=
  SymmetricAlgebra.lift (glDiagPoly m)

@[simp]
theorem glDiagRestr_ι (m : ℕ) (A : Gl m) :
    glDiagRestr m (SymmetricAlgebra.ι ℂ (Gl m) A) = glDiagPoly m A :=
  SymmetricAlgebra.lift_ι_apply _ A

private theorem glCartanPolyEquiv_symm_ι_diagonal {m : ℕ} (d : Fin m → ℂ) :
    (glCartanPolyEquiv m).symm
        (UniversalEnvelopingAlgebra.ι ℂ
          (⟨Matrix.diagonal d, TauCeti.diagonal_mem_diagonalCartan d⟩ : HCartan m)) =
      ∑ i : Fin m, d i • MvPolynomial.X i := by
  let h : HCartan m := ⟨Matrix.diagonal d, TauCeti.diagonal_mem_diagonalCartan d⟩
  change (glCartanPolyEquiv m).symm (UniversalEnvelopingAlgebra.ι ℂ h) = _
  conv_lhs => rw [← TauCeti.sum_smul_diagonalCartanBasis h]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, map_smul, glCartanPolyEquiv,
    TauCeti.UniversalEnvelopingAlgebra.mvPolynomialEquiv_symm_ι]
  simp [h]

theorem exists_glCartanPolyLinear_ι_mul_eq {m : ℕ} (A : Gl m) (w : UGl m) :
    ∃ e ∈ NUp m,
      glCartanPolyLinear m (UniversalEnvelopingAlgebra.ι ℂ A * w) =
        glDiagPoly m A * glCartanPolyLinear m w +
          glCartanPolyLinear m
            (UniversalEnvelopingAlgebra.ι ℂ e * w - w * UniversalEnvelopingAlgebra.ι ℂ e) := by
  let f : Gl m := Matrix.of fun i j ↦ if j < i then A i j else 0
  let hd : Gl m := Matrix.diagonal A.diag
  let e : Gl m := A - f - hd
  have hf : f ∈ NLow m := TauCeti.mem_strictLowerTriangular_iff.mpr fun i j hij ↦ by
    simp [f, not_lt.mpr hij]
  have hhd : hd ∈ HCartan m := TauCeti.diagonal_mem_diagonalCartan _
  have he : e ∈ NUp m := TauCeti.mem_strictUpperTriangular_iff.mpr fun i j hij ↦ by
    rcases hij.lt_or_eq with h | rfl
    · simp [e, f, hd, h, Matrix.diagonal_apply_ne' _ h.ne]
    · simp [e, f, hd]
  have hA : A = f + hd + e := by simp [e]
  refine ⟨e, he, ?_⟩
  conv_lhs => rw [hA]
  simp only [map_add, add_mul, glCartanPolyLinear_apply,
    glCartanProj_ι_mul_of_mem_strictLower hf, map_zero, zero_add]
  rw [glCartanProj_ι_coe_mul ⟨hd, hhd⟩ w, map_mul,
    glCartanPolyEquiv_symm_ι_diagonal A.diag, map_sub (glCartanProj m),
    glCartanProj_mul_ι_of_mem_strictUpper he w, sub_zero]; rfl

theorem glCartanPolyLinear_mem_restrictTotalDegree {m d : ℕ} {u : UGl m}
    (hu : u ∈ TauCeti.UniversalEnvelopingAlgebra.pbwFiltration ℂ (Gl m) d) :
    glCartanPolyLinear m u ∈ MvPolynomial.restrictTotalDegree (Fin m) ℂ d := by
  induction d generalizing u with
  | zero =>
    rw [TauCeti.UniversalEnvelopingAlgebra.pbwFiltration_zero] at hu
    obtain ⟨r, rfl⟩ := Submodule.mem_one.mp hu
    rw [glCartanPolyLinear_apply, glCartanProj_algebraMap, AlgEquiv.commutes,
      MvPolynomial.algebraMap_eq]
    exact C_mem_restrictTotalDegree r 0
  | succ d ih =>
    refine (TauCeti.UniversalEnvelopingAlgebra.pbwFiltration_le_iff ℂ (Gl m)
      (p := (MvPolynomial.restrictTotalDegree (Fin m) ℂ (d + 1)).comap
        (glCartanPolyLinear m))).2 (fun l hl ↦ ?_) hu
    rcases l with _ | ⟨A, l⟩
    · simp only [List.map_nil, List.prod_nil, Submodule.mem_comap, glCartanPolyLinear_apply,
        glCartanProj_one, map_one]
      simpa using C_mem_restrictTotalDegree (1 : ℂ) (d + 1)
    · have hw := TauCeti.UniversalEnvelopingAlgebra.prod_map_ι_mem_pbwFiltration ℂ (Gl m)
        (k := d) (l := l) (by simpa using hl)
      obtain ⟨e, -, heq⟩ := exists_glCartanPolyLinear_ι_mul_eq A (l.map _).prod
      rw [Submodule.mem_comap, List.map_cons, List.prod_cons, heq]
      refine add_mem ?_ (MvPolynomial.restrictTotalDegree_mono (Fin m) ℂ d.le_succ (ih ?_))
      · rw [glDiagPoly]; simp only [LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul]
        refine Submodule.sum_mem _ fun i _ ↦ ?_; rw [smul_mul_assoc]
        exact Submodule.smul_mem _ (A i i) (mul_X_mem_restrictTotalDegree i (ih hw))
      · have hbr := TauCeti.UniversalEnvelopingAlgebra.mul_sub_mul_mem_pbwFiltrationPrevious
          ℂ (Gl m) (TauCeti.UniversalEnvelopingAlgebra.ι_mem_pbwFiltration_one ℂ (Gl m) e) hw
        rwa [Nat.add_comm 1 d, TauCeti.UniversalEnvelopingAlgebra.pbwFiltrationPrevious_succ]
          at hbr

private theorem glCartanPolyLinear_mem_restrictTotalDegreePrev {m d : ℕ} {u : UGl m}
    (hu : u ∈ TauCeti.UniversalEnvelopingAlgebra.pbwFiltrationPrevious ℂ (Gl m) d) :
    glCartanPolyLinear m u ∈ restrictTotalDegreePrev (Fin m) ℂ d := by
  cases d with
  | zero =>
    rw [TauCeti.UniversalEnvelopingAlgebra.pbwFiltrationPrevious_zero, Submodule.mem_bot] at hu
    simp [hu]
  | succ d =>
    rw [TauCeti.UniversalEnvelopingAlgebra.pbwFiltrationPrevious_succ] at hu
    exact glCartanPolyLinear_mem_restrictTotalDegree hu

private theorem glCartanPolyLinear_prod_map_ι_sub_mem {m : ℕ} (l : List (Gl m)) :
    glCartanPolyLinear m (l.map (UniversalEnvelopingAlgebra.ι ℂ)).prod -
        (l.map (glDiagPoly m)).prod ∈ restrictTotalDegreePrev (Fin m) ℂ l.length := by
  induction l with
  | nil => simp
  | cons A l ih =>
    obtain ⟨e, -, heq⟩ := exists_glCartanPolyLinear_ι_mul_eq A (l.map _).prod
    have hw := TauCeti.UniversalEnvelopingAlgebra.prod_map_ι_mem_pbwFiltration ℂ (Gl m)
      (l := l) le_rfl
    simp only [List.map_cons, List.prod_cons, List.length_cons, restrictTotalDegreePrev_succ]
    rw [heq, add_sub_right_comm, ← mul_sub]
    refine add_mem ?_ ?_
    · cases l with
      | nil =>
        rw [List.length_nil, restrictTotalDegreePrev_zero, Submodule.mem_bot] at ih
        rw [ih, mul_zero]; exact zero_mem _
      | cons B l' =>
        rw [List.length_cons, restrictTotalDegreePrev_succ] at ih
        rw [glDiagPoly]; simp only [LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul]
        refine Submodule.sum_mem _ fun i _ ↦ ?_; rw [smul_mul_assoc]
        exact Submodule.smul_mem _ (A i i) (mul_X_mem_restrictTotalDegree i ih)
    · refine glCartanPolyLinear_mem_restrictTotalDegree ?_
      have hbr := TauCeti.UniversalEnvelopingAlgebra.mul_sub_mul_mem_pbwFiltrationPrevious
        ℂ (Gl m) (TauCeti.UniversalEnvelopingAlgebra.ι_mem_pbwFiltration_one ℂ (Gl m) e) hw
      rwa [Nat.add_comm 1 l.length,
        TauCeti.UniversalEnvelopingAlgebra.pbwFiltrationPrevious_succ] at hbr

private theorem glCartanPolyLinear_pbwHomogeneousSymmetrization_sub_mem {m d : ℕ}
    (hd : IsUnit (d.factorial : ℂ))
    (p : TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Gl m) d) :
    glCartanPolyLinear m
        (TauCeti.UniversalEnvelopingAlgebra.pbwHomogeneousSymmetrization ℂ (Gl m) d hd p) -
      glDiagRestr m p.1 ∈ restrictTotalDegreePrev (Fin m) ℂ d := by
  obtain ⟨t, rfl⟩ := (TauCeti.SymmetricPower.equivHomogeneous (R := ℂ) (M := Gl m) d).surjective p
  rw [TauCeti.UniversalEnvelopingAlgebra.pbwHomogeneousSymmetrization_equivHomogeneous,
    TauCeti.SymmetricPower.coe_equivHomogeneous_apply]
  refine LinearMap.apply_mem_of_forall_symmetricPower_tprod
    (glCartanPolyLinear m ∘ₗ TauCeti.UniversalEnvelopingAlgebra.pbwSymmetrization ℂ (Gl m) d hd -
      (glDiagRestr m).toLinearMap ∘ₗ TauCeti.SymmetricPower.toSymmetricAlgebra ℂ (Gl m) d)
    _ (fun w ↦ ?_) t
  have hres :
      glDiagRestr m (TauCeti.SymmetricPower.toSymmetricAlgebra ℂ (Gl m) d (⨂ₛ[ℂ] i, w i)) =
        (List.ofFn fun i ↦ glDiagPoly m (w i)).prod := by simp [List.prod_ofFn]
  have hsym :
      glCartanPolyLinear m
          (TauCeti.UniversalEnvelopingAlgebra.pbwSymmetrization ℂ (Gl m) d hd (⨂ₛ[ℂ] i, w i)) -
        glCartanPolyLinear m (List.ofFn fun i ↦ UniversalEnvelopingAlgebra.ι ℂ (w i)).prod ∈
      restrictTotalDegreePrev (Fin m) ℂ d := by
    rw [← map_sub]
    exact glCartanPolyLinear_mem_restrictTotalDegreePrev
      (TauCeti.UniversalEnvelopingAlgebra.pbwSymmetrization_tprod_sub_mem_pbwFiltrationPrevious
        ℂ (Gl m) d hd w)
  have hword := glCartanPolyLinear_prod_map_ι_sub_mem (List.ofFn w)
  rw [List.map_ofFn, List.map_ofFn, List.length_ofFn] at hword
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, hres]
  simpa only [sub_add_sub_cancel, Function.comp_def] using add_mem hsym hword

/-- The shifted linear Cartan projection
$U(\mathfrak{gl}_m(\mathbb{C})) \to \mathbb{C}[x_1,\dots,x_m]$, shifted by $-\rho_m$. -/
noncomputable def glHCLinear (m : ℕ) : UGl m →ₗ[ℂ] MvPolynomial (Fin m) ℂ :=
  (shiftMvPoly (-glHalfSum ℂ m)).toLinearEquiv.toLinearMap ∘ₗ glCartanPolyLinear m

/-- The shifted Harish-Chandra homomorphism
$Z(U(\mathfrak{gl}_m(\mathbb{C}))) \to \mathbb{C}[x_1,\dots,x_m]$. -/
noncomputable def glHCMap (m : ℕ) :
    Subalgebra.center ℂ (UGl m) →ₐ[ℂ] MvPolynomial (Fin m) ℂ :=
  (shiftMvPoly (-glHalfSum ℂ m)).toAlgHom.comp (glCartanPolyAlgHom m)

theorem glHCMap_apply (m : ℕ) (z : Subalgebra.center ℂ (UGl m)) :
    glHCMap m z = shiftMvPoly (-glHalfSum ℂ m) (glCartanPolyAlgHom m z) := by
  simp [glHCMap]

theorem glHCMap_eq_glHCLinear (m : ℕ) (z : Subalgebra.center ℂ (UGl m)) :
    glHCMap m z = glHCLinear m z.1 := by
  rw [glHCMap_apply, glCartanPolyAlgHom_apply]; simp [glHCLinear]

theorem glHCLinear_mem_restrictTotalDegree {m d : ℕ} {u : UGl m}
    (hu : u ∈ TauCeti.UniversalEnvelopingAlgebra.pbwFiltration ℂ (Gl m) d) :
    glHCLinear m u ∈ MvPolynomial.restrictTotalDegree (Fin m) ℂ d :=
  shiftMvPoly_mem_restrictTotalDegree _ (glCartanPolyLinear_mem_restrictTotalDegree hu)

theorem glHCLinear_mem_restrictTotalDegreePrev {m d : ℕ} {u : UGl m}
    (hu : u ∈ TauCeti.UniversalEnvelopingAlgebra.pbwFiltrationPrevious ℂ (Gl m) d) :
    glHCLinear m u ∈ restrictTotalDegreePrev (Fin m) ℂ d := by
  cases d with
  | zero =>
    rw [TauCeti.UniversalEnvelopingAlgebra.pbwFiltrationPrevious_zero, Submodule.mem_bot] at hu
    simp [hu]
  | succ d =>
    rw [TauCeti.UniversalEnvelopingAlgebra.pbwFiltrationPrevious_succ] at hu
    exact glHCLinear_mem_restrictTotalDegree hu

theorem glHCMap_pbwHomogeneousSymmetrization_sub_mem {m d : ℕ}
    (hd : IsUnit (d.factorial : ℂ))
    (p : TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Gl m) d)
    {z : Subalgebra.center ℂ (UGl m)}
    (hz : z.1 = TauCeti.UniversalEnvelopingAlgebra.pbwHomogeneousSymmetrization ℂ (Gl m) d hd p) :
    glHCMap m z - glDiagRestr m p.1 ∈ restrictTotalDegreePrev (Fin m) ℂ d := by
  have hz_filt : z.1 ∈ TauCeti.UniversalEnvelopingAlgebra.pbwFiltration ℂ (Gl m) d := by
    rw [hz]
    exact TauCeti.UniversalEnvelopingAlgebra.pbwHomogeneousSymmetrization_mem_pbwFiltration
      ℂ (Gl m) d hd p
  have hshift := shiftMvPoly_sub_self_mem_restrictTotalDegreePrev (-glHalfSum ℂ m)
    (glCartanPolyLinear_mem_restrictTotalDegree hz_filt)
  have hlead := glCartanPolyLinear_pbwHomogeneousSymmetrization_sub_mem hd p
  rw [← hz] at hlead; rw [glHCMap_apply, glCartanPolyAlgHom_apply]
  simpa only [sub_add_sub_cancel] using add_mem hshift hlead

theorem glDiagRestr_mem_homogeneousSubmodule {m d : ℕ} {p : SymmetricAlgebra ℂ (Gl m)}
    (hp : p ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Gl m) d) :
    glDiagRestr m p ∈ MvPolynomial.homogeneousSubmodule (Fin m) ℂ d := by
  rw [MvPolynomial.mem_homogeneousSubmodule]
  obtain ⟨t, ht⟩ := (TauCeti.SymmetricPower.equivHomogeneous (R := ℂ) (M := Gl m) d).surjective
    ⟨p, hp⟩
  have hp_eq : p = TauCeti.SymmetricPower.toSymmetricAlgebra ℂ (Gl m) d t := by
    have h1 := congrArg Subtype.val ht.symm
    simpa [TauCeti.SymmetricPower.coe_equivHomogeneous_apply] using h1
  rw [hp_eq]
  refine LinearMap.apply_mem_of_forall_symmetricPower_tprod
    ((glDiagRestr m).toLinearMap ∘ₗ TauCeti.SymmetricPower.toSymmetricAlgebra ℂ (Gl m) d)
    (MvPolynomial.homogeneousSubmodule (Fin m) ℂ d) (fun w ↦ ?_) t
  rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    TauCeti.SymmetricPower.toSymmetricAlgebra_tprod, map_prod]
  simp_rw [glDiagRestr_ι]
  rw [MvPolynomial.mem_homogeneousSubmodule]
  have h1 : ∀ i : Fin d, (glDiagPoly m (w i)).IsHomogeneous 1 := fun i ↦ by
    rw [glDiagPoly]
    refine MvPolynomial.IsHomogeneous.sum Finset.univ (fun j ↦ w i j j • MvPolynomial.X j) 1
      fun j _ ↦ ?_
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
    exact MvPolynomial.IsHomogeneous.C_mul (MvPolynomial.isHomogeneous_X ℂ j) (w i j j)
  have hp_hom := MvPolynomial.IsHomogeneous.prod Finset.univ (fun i ↦ glDiagPoly m (w i))
    (fun _ ↦ 1) (fun i _ ↦ h1 i)
  simpa using hp_hom

end GlTriangular

end Papers.arxiv_2411_11663
