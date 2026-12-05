module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaikishan, Sneh Lata, Dinesh Singh, "A
   several variables Kowalski-S\lodkowski theorem for topological spaces", arXiv:2410.04131,
   https://arxiv.org/abs/2410.04131. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskSpace.Basic
public import Papers.arxiv_2410_04131.HardyOuterTools
public import Papers.arxiv_2410_04131.PolynomialKS
import PaperLib.Analysis.Complex.DiskSpace.RadialDensity
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Projection
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Topological Kowalski–Słodkowski Theorem, Maximal Domains, and Continuity (`arXiv:2410.04131`)

This module formalizes the topological-space extension of the several-variables Kowalski–Słodkowski
theorem and its accompanying remarks and counterexample from Jaikishan, Sneh Lata, and Dinesh Singh,
*"A several variables Kowalski-Słodkowski theorem for topological spaces"* (`arXiv:2410.04131`),
entirely under standard Lean axioms:

1. **Theorem 3.2 (`\label{2.3}`, `KS-several-variables-3.tex`, lines 372–398)**:
   For a unital complex Banach algebra $\mathcal{A}$ (without assuming $\|e\| = 1$), a bounded
   domain $D \subseteq \mathbb{C}^n$ that is arbitrary when $n = 1$ or a Cartesian product or
   open/closed Euclidean ball when $n \ge 2$, and a topological space $\mathcal{X}$ of
   $\mathcal{A}$-valued functions on $D$ with continuous point evaluations and a dense polynomial
   set $\mathcal{P}_n^{\mathcal{A}}$, every non-zero continuous map $\Lambda : \mathcal{X} \to
   \mathbb{C}$ with $\Lambda(0) = 0$ such that $(\Lambda(p) - \Lambda(q))e - (p - q)$ always has a
   zero in $D$ is of the form $\Lambda(f) = \phi(f(w))$ for some $w \in D$ and multiplicative
   linear functional $\phi : \mathcal{A} \to \mathbb{C}$ (`topological_ks_of_embedding`,
   `topological_ks_thm`, together with domain specializations `topological_ks_dim_one`,
   `topological_ks_pi`, `topological_ks_euclidean_openBall`, `topological_ks_euclidean_closedBall`).
2. **Remark 3.3 (`KS-several-variables-3.tex`, lines 400–404)**:
   In the one-variable scalar disk case ($n = 1$, $D = \mathbb{D}$, $\mathcal{A} = \mathbb{C}$),
   having a zero in $\mathbb{D}$ is equivalent to not being an outer polynomial, proved across
   $H^\infty(\mathbb{D})$, `Complex.DiskHardySpace p`, and `PolydiscHardy p 1`
   (`hasZeroIn_unitPolydisc_one_iff`, `not_hasZeroIn_unitPolydisc_one_of_isOuterDiskHardy`,
   `hasZeroIn_unitPolydisc_one_iff_not_isOuterElement`,
   `hasZeroIn_unitPolydisc_one_iff_not_isOuterDiskHardy`,
   `hasZeroIn_unitPolydisc_one_iff_not_isOuterPolydiscHardyOne`).
3. **Remark 3.5 (`KS-several-variables-3.tex`, lines 409–415)**:
   Maximal-domain variant of Theorem 3.2 for arbitrary bounded domains $D \subseteq \mathbb{C}^n$,
   in both the vector-valued and scalar-valued cases (`topological_ks_maximal_domain`,
   `topological_ks_maximal_domain_scalar`).
4. **Example 3.7 (`\label{cont-nec}`, `KS-several-variables-3.tex`, lines 445–457)**:
   Necessity of the continuity hypothesis in Theorem 3.2 on the Hardy space $H^2(\mathbb{D})$
   (`Complex.DiskHardySpace 2`).
   - *Source discrepancy (Case 1)*: Line 454 of `KS-several-variables-3.tex` defines
     $F(p + g) = p(w) + \delta$ ($\delta \ne 0$) unconditionally for all $f = p + g$, which gives
     $F(0) = \delta \ne 0$ and therefore violates the $\Lambda(0) = 0$ hypothesis of Theorem 3.2
     (`example_3_7_literal_fails_map_zero`, `example_3_7_literal_counterexample_nonvacuous`).
   - *Sharp repair*: Setting $F(p + g) = p(w)$ when $g = 0$ and $F(p + g) = p(w) + \delta$ when
     $g \ne 0$ satisfies $F(0) = 0$, non-vanishing, and the polynomial zero-existence hypothesis,
     while failing additivity and hence continuity by Theorem 3.2
     (`example37RepairedMap_properties`, `example_3_7_continuity_necessary`).
-/

public section

open Filter Function Metric Set Topology

namespace Papers.arxiv_2410_04131

/-! ### 1. Automatic Continuity of Characters and Theorem 3.2 -/

/-- Every unital complex algebra homomorphism on a unital complex Banach algebra is automatically
continuous, without requiring the identity to have norm `1`. -/
theorem continuous_algHom_complex {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] (φ : A →ₐ[ℂ] ℂ) :
    Continuous φ := by
  have hadd : NormedAlgebra.IsAdditiveSpectral (fun a : A ↦ φ a) := by
    rw [NormedAlgebra.isAdditiveSpectral_iff]
    refine ⟨map_zero φ, fun x y ↦ spectrum.mem_iff.mpr fun hu ↦ ?_⟩
    have hu' : IsUnit (φ (algebraMap ℂ A (φ x - φ y) - (x - y))) := hu.map φ
    simp only [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
      sub_self] at hu'
    exact not_isUnit_zero hu'
  exact hadd.continuous

private lemma exists_poly_ne_zero_of_dense {n : ℕ} {A : Type*} [Ring A]
    {X : Type*} [TopologicalSpace X] {polyX : AMvPoly n A → X}
    (hdense : Dense (Set.range polyX)) {Λ : X → ℂ} (hcont : Continuous Λ)
    (hne : ∃ f : X, Λ f ≠ 0) :
    ∃ p : AMvPoly n A, Λ (polyX p) ≠ 0 := by
  by_contra hzero
  push Not at hzero
  obtain ⟨f, hf⟩ := hne
  have heq : Λ = fun _ : X ↦ (0 : ℂ) :=
    hcont.ext_on hdense continuous_const (by rintro _ ⟨p, rfl⟩; exact hzero p)
  exact hf (congrFun heq f)

/-- Sharp spectral form of **Theorem 3.2** in general embedding form: replacing
literal vanishing `HasZeroIn` by point non-invertibility `HasNonUnitIn` yields a non-vacuous
theorem for arbitrary complex unital Banach algebras `A` (including `dim_ℂ A ≥ 2`). -/
theorem topological_ks_spectral_of_embedding {n : ℕ} {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] {D : Set (Fin n → ℂ)} (hD : Bornology.IsBounded D)
    (hD_dom : n = 1 ∨
      (∃ Ds : Fin n → Set ℂ, D = Set.univ.pi Ds) ∨
      (∃ (b : Fin n → ℂ) (r : ℝ),
        (0 < r ∧ D = {z : Fin n → ℂ | euclideanNormCn (z - b) < r}) ∨
        (0 ≤ r ∧ D = {z : Fin n → ℂ | euclideanNormCn (z - b) ≤ r})))
    {X : Type*} [TopologicalSpace X] (evalX : X → D → A) (polyX : AMvPoly n A → X)
    (heval_poly : ∀ (p : AMvPoly n A) (z : D), evalX (polyX p) z = evalAMvPoly z.1 p)
    (heval_cont : ∀ z : D, Continuous (fun f : X ↦ evalX f z))
    (hdense : Dense (Set.range polyX))
    (Λ : X → ℂ) (hcont : Continuous Λ) (hne : ∃ f : X, Λ f ≠ 0) (h0 : Λ (polyX 0) = 0)
    (hnonunit : ∀ p q : AMvPoly n A,
      HasNonUnitIn D (algebraMap ℂ (AMvPoly n A) (Λ (polyX p) - Λ (polyX q)) - (p - q))) :
    ∃ (w : Fin n → ℂ) (hw : w ∈ D) (φ : A →ₐ[ℂ] ℂ),
      ∀ f : X, Λ f = φ (evalX f ⟨w, hw⟩) := by
  have hne_poly : ∃ p : AMvPoly n A, Λ (polyX p) ≠ 0 :=
    exists_poly_ne_zero_of_dense hdense hcont hne
  obtain ⟨w, _, φ, hrepr, hmem⟩ :=
    polynomial_ks_spectral_thm hD (fun p ↦ Λ (polyX p)) hne_poly h0 hnonunit
  have hw : w ∈ D := hmem hD_dom
  refine ⟨w, hw, φ, ?_⟩
  have hcont_rhs : Continuous (fun f : X ↦ φ (evalX f ⟨w, hw⟩)) :=
    (continuous_algHom_complex φ).comp (heval_cont ⟨w, hw⟩)
  have heq : Λ = fun f : X ↦ φ (evalX f ⟨w, hw⟩) :=
    hcont.ext_on hdense hcont_rhs (by
      rintro _ ⟨p, rfl⟩
      dsimp only
      rw [heval_poly p ⟨w, hw⟩]
      exact hrepr p)
  exact congrFun heq

/-- Cartesian-product specialization of `topological_ks_spectral_of_embedding`. -/
theorem topological_ks_spectral_pi {n : ℕ} {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] {Ds : Fin n → Set ℂ} (hDs : ∀ i : Fin n, Bornology.IsBounded (Ds i))
    {X : Type*} [TopologicalSpace X] (evalX : X → (Set.univ.pi Ds) → A) (polyX : AMvPoly n A → X)
    (heval_poly : ∀ (p : AMvPoly n A) (z : Set.univ.pi Ds), evalX (polyX p) z = evalAMvPoly z.1 p)
    (heval_cont : ∀ z : Set.univ.pi Ds, Continuous (fun f : X ↦ evalX f z))
    (hdense : Dense (Set.range polyX))
    (Λ : X → ℂ) (hcont : Continuous Λ) (hne : ∃ f : X, Λ f ≠ 0) (h0 : Λ (polyX 0) = 0)
    (hnonunit : ∀ p q : AMvPoly n A,
      HasNonUnitIn (Set.univ.pi Ds)
        (algebraMap ℂ (AMvPoly n A) (Λ (polyX p) - Λ (polyX q)) - (p - q))) :
    ∃ (w : Fin n → ℂ) (hw : w ∈ Set.univ.pi Ds) (φ : A →ₐ[ℂ] ℂ),
      ∀ f : X, Λ f = φ (evalX f ⟨w, hw⟩) :=
  topological_ks_spectral_of_embedding (isBounded_pi_of_isBounded hDs)
    (Or.inr (Or.inl ⟨Ds, rfl⟩)) evalX polyX heval_poly heval_cont hdense Λ hcont hne h0 hnonunit

/-- Topological-space Kowalski–Słodkowski theorem in general embedding form: for a bounded domain
`D ⊆ ℂⁿ` (arbitrary for `n = 1`, or a Cartesian product or open/closed Euclidean ball in general),
any non-zero continuous functional `Λ : X → ℂ` vanishing at `polyX 0` whose polynomial differences
have zeros in `D` is given by `Λ f = φ (evalX f ⟨w, hw⟩)` for some `w ∈ D` and character
`φ : A →ₐ[ℂ] ℂ`. -/
theorem topological_ks_of_embedding {n : ℕ} {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] {D : Set (Fin n → ℂ)} (hD : Bornology.IsBounded D)
    (hD_dom : n = 1 ∨
      (∃ Ds : Fin n → Set ℂ, D = Set.univ.pi Ds) ∨
      (∃ (b : Fin n → ℂ) (r : ℝ),
        (0 < r ∧ D = {z : Fin n → ℂ | euclideanNormCn (z - b) < r}) ∨
        (0 ≤ r ∧ D = {z : Fin n → ℂ | euclideanNormCn (z - b) ≤ r})))
    {X : Type*} [TopologicalSpace X] (evalX : X → D → A) (polyX : AMvPoly n A → X)
    (heval_poly : ∀ (p : AMvPoly n A) (z : D), evalX (polyX p) z = evalAMvPoly z.1 p)
    (heval_cont : ∀ z : D, Continuous (fun f : X ↦ evalX f z))
    (hdense : Dense (Set.range polyX))
    (Λ : X → ℂ) (hcont : Continuous Λ) (hne : ∃ f : X, Λ f ≠ 0) (h0 : Λ (polyX 0) = 0)
    (hzero : ∀ p q : AMvPoly n A,
      HasZeroIn D (algebraMap ℂ (AMvPoly n A) (Λ (polyX p) - Λ (polyX q)) - (p - q))) :
    ∃ (w : Fin n → ℂ) (hw : w ∈ D) (φ : A →ₐ[ℂ] ℂ),
      ∀ f : X, Λ f = φ (evalX f ⟨w, hw⟩) := by
  have : Nontrivial A :=
    nontrivial_of_ks_hypotheses (exists_poly_ne_zero_of_dense hdense hcont hne) h0
  exact topological_ks_spectral_of_embedding hD hD_dom evalX polyX heval_poly heval_cont hdense
    Λ hcont hne h0 fun p q ↦ (hzero p q).hasNonUnitIn

/-- Topological-space Kowalski–Słodkowski theorem for a subset `X ⊆ (D → A)` equipped with a
topology having continuous point evaluations and containing `polyOnSubalgebra D A` as a dense
subset. -/
theorem topological_ks_thm {n : ℕ} {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] {D : Set (Fin n → ℂ)} (hD : Bornology.IsBounded D)
    (hD_dom : n = 1 ∨
      (∃ Ds : Fin n → Set ℂ, D = Set.univ.pi Ds) ∨
      (∃ (b : Fin n → ℂ) (r : ℝ),
        (0 < r ∧ D = {z : Fin n → ℂ | euclideanNormCn (z - b) < r}) ∨
        (0 ≤ r ∧ D = {z : Fin n → ℂ | euclideanNormCn (z - b) ≤ r})))
    {X : Set (D → A)} [TopologicalSpace X]
    (hpoly_sub : (polyOnSubalgebra D A : Set (D → A)) ⊆ X)
    (heval_cont : ∀ z : D, Continuous (fun f : X ↦ f.1 z))
    (hdense : Dense {f : X | f.1 ∈ polyOnSubalgebra D A})
    (Λ : X → ℂ) (hcont : Continuous Λ) (hne : ∃ f : X, Λ f ≠ 0)
    (h0 : Λ ⟨0, hpoly_sub (zero_mem _)⟩ = 0)
    (hzero : ∀ p q : AMvPoly n A,
      HasZeroIn D
        (algebraMap ℂ (AMvPoly n A)
          (Λ ⟨evalAMvPolyOnAlgHom D p,
                hpoly_sub (mem_polyOnSubalgebra_iff.mpr
                  ⟨p, fun z ↦ evalAMvPolyOnAlgHom_apply D p z⟩)⟩ -
            Λ ⟨evalAMvPolyOnAlgHom D q,
                hpoly_sub (mem_polyOnSubalgebra_iff.mpr
                  ⟨q, fun z ↦ evalAMvPolyOnAlgHom_apply D q z⟩)⟩) - (p - q))) :
    ∃ (w : Fin n → ℂ) (hw : w ∈ D) (φ : A →ₐ[ℂ] ℂ),
      ∀ f : X, Λ f = φ (f.1 ⟨w, hw⟩) := by
  let polyX : AMvPoly n A → X := fun p ↦
    ⟨evalAMvPolyOnAlgHom D p,
      hpoly_sub (mem_polyOnSubalgebra_iff.mpr ⟨p, fun z ↦ evalAMvPolyOnAlgHom_apply D p z⟩)⟩
  have hrange : Set.range polyX = {f : X | f.1 ∈ polyOnSubalgebra D A} := by
    ext f
    simp only [Set.mem_range, Set.mem_ofPred_eq, mem_polyOnSubalgebra_iff, polyX]
    constructor
    · rintro ⟨p, hp⟩
      exact ⟨p, fun z ↦ by rw [← hp]; exact evalAMvPolyOnAlgHom_apply D p z⟩
    · rintro ⟨p, hp⟩
      refine ⟨p, Subtype.ext (funext fun z ↦ ?_)⟩
      exact (evalAMvPolyOnAlgHom_apply D p z).trans (hp z).symm
  have hdense_range : Dense (Set.range polyX) := hrange.symm ▸ hdense
  have h0_poly : Λ (polyX 0) = 0 := by
    have hEq : polyX 0 = ⟨0, hpoly_sub (zero_mem _)⟩ := Subtype.ext (map_zero _)
    rw [hEq, h0]
  exact topological_ks_of_embedding hD hD_dom (fun f z ↦ f.1 z) polyX
    (fun p z ↦ evalAMvPolyOnAlgHom_apply D p z) heval_cont hdense_range Λ hcont hne h0_poly hzero

/-- One-variable specialization of the topological-space Kowalski–Słodkowski theorem. -/
theorem topological_ks_dim_one {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] {D : Set (Fin 1 → ℂ)} (hD : Bornology.IsBounded D)
    {X : Type*} [TopologicalSpace X] (evalX : X → D → A) (polyX : AMvPoly 1 A → X)
    (heval_poly : ∀ (p : AMvPoly 1 A) (z : D), evalX (polyX p) z = evalAMvPoly z.1 p)
    (heval_cont : ∀ z : D, Continuous (fun f : X ↦ evalX f z))
    (hdense : Dense (Set.range polyX))
    (Λ : X → ℂ) (hcont : Continuous Λ) (hne : ∃ f : X, Λ f ≠ 0) (h0 : Λ (polyX 0) = 0)
    (hzero : ∀ p q : AMvPoly 1 A,
      HasZeroIn D (algebraMap ℂ (AMvPoly 1 A) (Λ (polyX p) - Λ (polyX q)) - (p - q))) :
    ∃ (w : Fin 1 → ℂ) (hw : w ∈ D) (φ : A →ₐ[ℂ] ℂ),
      ∀ f : X, Λ f = φ (evalX f ⟨w, hw⟩) :=
  topological_ks_of_embedding hD (Or.inl rfl) evalX polyX heval_poly heval_cont hdense
    Λ hcont hne h0 hzero

/-- Cartesian-product specialization of the topological-space Kowalski–Słodkowski theorem. -/
theorem topological_ks_pi {n : ℕ} {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] {Ds : Fin n → Set ℂ} (hDs : ∀ i : Fin n, Bornology.IsBounded (Ds i))
    {X : Type*} [TopologicalSpace X] (evalX : X → (Set.univ.pi Ds) → A) (polyX : AMvPoly n A → X)
    (heval_poly : ∀ (p : AMvPoly n A) (z : Set.univ.pi Ds), evalX (polyX p) z = evalAMvPoly z.1 p)
    (heval_cont : ∀ z : Set.univ.pi Ds, Continuous (fun f : X ↦ evalX f z))
    (hdense : Dense (Set.range polyX))
    (Λ : X → ℂ) (hcont : Continuous Λ) (hne : ∃ f : X, Λ f ≠ 0) (h0 : Λ (polyX 0) = 0)
    (hzero : ∀ p q : AMvPoly n A,
      HasZeroIn (Set.univ.pi Ds)
        (algebraMap ℂ (AMvPoly n A) (Λ (polyX p) - Λ (polyX q)) - (p - q))) :
    ∃ (w : Fin n → ℂ) (hw : w ∈ Set.univ.pi Ds) (φ : A →ₐ[ℂ] ℂ),
      ∀ f : X, Λ f = φ (evalX f ⟨w, hw⟩) :=
  topological_ks_of_embedding (isBounded_pi_of_isBounded hDs) (Or.inr (Or.inl ⟨Ds, rfl⟩))
    evalX polyX heval_poly heval_cont hdense Λ hcont hne h0 hzero

/-- Open Euclidean ball specialization of the topological-space Kowalski–Słodkowski theorem. -/
theorem topological_ks_euclidean_openBall {n : ℕ} {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] (b : Fin n → ℂ) {r : ℝ} (hr : 0 < r)
    {X : Type*} [TopologicalSpace X]
    (evalX : X → {z : Fin n → ℂ | euclideanNormCn (z - b) < r} → A)
    (polyX : AMvPoly n A → X)
    (heval_poly : ∀ (p : AMvPoly n A) (z : {z : Fin n → ℂ | euclideanNormCn (z - b) < r}),
      evalX (polyX p) z = evalAMvPoly z.1 p)
    (heval_cont : ∀ z : {z : Fin n → ℂ | euclideanNormCn (z - b) < r},
      Continuous (fun f : X ↦ evalX f z))
    (hdense : Dense (Set.range polyX))
    (Λ : X → ℂ) (hcont : Continuous Λ) (hne : ∃ f : X, Λ f ≠ 0) (h0 : Λ (polyX 0) = 0)
    (hzero : ∀ p q : AMvPoly n A,
      HasZeroIn {z : Fin n → ℂ | euclideanNormCn (z - b) < r}
        (algebraMap ℂ (AMvPoly n A) (Λ (polyX p) - Λ (polyX q)) - (p - q))) :
    ∃ (w : Fin n → ℂ) (hw : w ∈ {z : Fin n → ℂ | euclideanNormCn (z - b) < r}) (φ : A →ₐ[ℂ] ℂ),
      ∀ f : X, Λ f = φ (evalX f ⟨w, hw⟩) :=
  topological_ks_of_embedding (isBounded_euclideanOpenBall b r)
    (Or.inr (Or.inr ⟨b, r, Or.inl ⟨hr, rfl⟩⟩))
    evalX polyX heval_poly heval_cont hdense Λ hcont hne h0 hzero

/-- Closed Euclidean ball specialization of the topological-space Kowalski–Słodkowski theorem. -/
theorem topological_ks_euclidean_closedBall {n : ℕ} {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] (b : Fin n → ℂ) {r : ℝ} (hr : 0 ≤ r)
    {X : Type*} [TopologicalSpace X]
    (evalX : X → {z : Fin n → ℂ | euclideanNormCn (z - b) ≤ r} → A)
    (polyX : AMvPoly n A → X)
    (heval_poly : ∀ (p : AMvPoly n A) (z : {z : Fin n → ℂ | euclideanNormCn (z - b) ≤ r}),
      evalX (polyX p) z = evalAMvPoly z.1 p)
    (heval_cont : ∀ z : {z : Fin n → ℂ | euclideanNormCn (z - b) ≤ r},
      Continuous (fun f : X ↦ evalX f z))
    (hdense : Dense (Set.range polyX))
    (Λ : X → ℂ) (hcont : Continuous Λ) (hne : ∃ f : X, Λ f ≠ 0) (h0 : Λ (polyX 0) = 0)
    (hzero : ∀ p q : AMvPoly n A,
      HasZeroIn {z : Fin n → ℂ | euclideanNormCn (z - b) ≤ r}
        (algebraMap ℂ (AMvPoly n A) (Λ (polyX p) - Λ (polyX q)) - (p - q))) :
    ∃ (w : Fin n → ℂ) (hw : w ∈ {z : Fin n → ℂ | euclideanNormCn (z - b) ≤ r}) (φ : A →ₐ[ℂ] ℂ),
      ∀ f : X, Λ f = φ (evalX f ⟨w, hw⟩) :=
  topological_ks_of_embedding (isBounded_euclideanClosedBall b r)
    (Or.inr (Or.inr ⟨b, r, Or.inr ⟨hr, rfl⟩⟩))
    evalX polyX heval_poly heval_cont hdense Λ hcont hne h0 hzero

/-! ### 2. Remark 3.3: Polynomial Zeros in the Unit Disk vs. Outer Functions -/

/-- A one-variable polynomial has a zero in the unit polydisc `unitPolydisc 1` iff it vanishes at
some point of the open unit disk `Metric.ball (0 : ℂ) 1`. -/
theorem hasZeroIn_unitPolydisc_one_iff {A : Type*} [Ring A] [Algebra ℂ A] (P : AMvPoly 1 A) :
    HasZeroIn (unitPolydisc 1) P ↔
      ∃ z ∈ Metric.ball (0 : ℂ) 1, evalAMvPoly (fun _ : Fin 1 ↦ z) P = 0 := by
  rw [hasZeroIn_iff]
  constructor
  · rintro ⟨w, hw, hP⟩
    refine ⟨w 0, mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hw 0), ?_⟩
    have hweq : (fun _ : Fin 1 ↦ w 0) = w := funext fun i ↦ by fin_cases i; rfl
    rwa [hweq]
  · rintro ⟨z, hz, hP⟩
    refine ⟨fun _ ↦ z, mem_unitPolydisc_iff.mpr fun _ ↦ mem_ball_zero_iff.mp hz, hP⟩

/-- A one-variable complex polynomial represented by an outer function in `Complex.DiskHardySpace p`
cannot have a zero in the unit disk. -/
theorem not_hasZeroIn_unitPolydisc_one_of_isOuterDiskHardy {p : ℝ}
    {f : Complex.DiskHardySpace p} {P : AMvPoly 1 ℂ}
    (hfP : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = evalAMvPoly (fun _ : Fin 1 ↦ z) P)
    (houter : IsOuterDiskHardy f) :
    ¬ HasZeroIn (unitPolydisc 1) P := by
  rw [hasZeroIn_unitPolydisc_one_iff]
  rintro ⟨z, hz, hPz⟩
  exact houter.apply_ne_zero hz ((hfP z hz).trans hPz)

private lemma isOuterElement_mul {a b : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)}
    (ha : Complex.IsOuterElement a) (hb : Complex.IsOuterElement b) :
    Complex.IsOuterElement (a * b) := by
  rw [Complex.isOuterElement_iff] at ha hb ⊢
  rcases ha with ⟨ha_ne, ha_rad, ha_bd_ne, ha_int, ha_jensen⟩
  rcases hb with ⟨hb_ne, hb_rad, hb_bd_ne, hb_int, hb_jensen⟩
  have hbd_eq : ∀ᵐ t : UnitAddCircle ∂MeasureTheory.volume,
      Complex.radialBoundaryValue (a * b) t =
        Complex.radialBoundaryValue a t * Complex.radialBoundaryValue b t := by
    filter_upwards [ha_rad, hb_rad] with t ⟨_, hLa⟩ ⟨_, hLb⟩
    rw [(hLa.mul hLb).radialBoundaryValue_eq, hLa.radialBoundaryValue_eq,
      hLb.radialBoundaryValue_eq]
  have hlog_ae : (fun t : UnitAddCircle ↦ Real.log ‖Complex.radialBoundaryValue (a * b) t‖)
      =ᵐ[MeasureTheory.volume]
      fun t : UnitAddCircle ↦
        Real.log ‖Complex.radialBoundaryValue a t‖ +
          Real.log ‖Complex.radialBoundaryValue b t‖ := by
    filter_upwards [hbd_eq, ha_bd_ne, hb_bd_ne] with t ht han hbn
    rw [ht, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr han) (norm_ne_zero_iff.mpr hbn)]
  refine ⟨fun z ↦ mul_ne_zero (ha_ne z) (hb_ne z),
    by filter_upwards [ha_rad, hb_rad] with t ⟨La, hLa⟩ ⟨Lb, hLb⟩; exact ⟨La * Lb, hLa.mul hLb⟩,
    by filter_upwards [hbd_eq, ha_bd_ne, hb_bd_ne] with t ht han hbn
       rw [ht]; exact mul_ne_zero han hbn,
    (ha_int.add hb_int).congr hlog_ae.symm, ?_⟩
  rw [MeasureTheory.integral_congr_ae hlog_ae, MeasureTheory.integral_add ha_int hb_int,
    ← ha_jensen, ← hb_jensen]
  change Real.log ‖a.1 ⟨0, mem_ball_self zero_lt_one⟩ * b.1 ⟨0, mem_ball_self zero_lt_one⟩‖ = _
  rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr (ha_ne _)) (norm_ne_zero_iff.mpr (hb_ne _))]

private lemma isOuterElement_coord_sub_of_one_le_norm {r : ℂ} (hr : 1 ≤ ‖r‖) :
    Complex.IsOuterElement
      (hInftyCoord - algebraMap ℂ (Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) r) := by
  rcases hr.eq_or_lt with h1 | hlt
  · exact isOuterElement_coord_sub_of_norm_eq_one h1.symm
  · refine Complex.isOuterElement_of_isUnit ?_
    refine (Complex.isUnit_hInftyBanachAlg_iff_exists_pos_lower_bound _).mpr
      ⟨‖r‖ - 1, sub_pos.mpr hlt, fun z ↦ ?_⟩
    have hval :
        (hInftyCoord - algebraMap ℂ (Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) r).1 z =
          z.1 - r := by
      simp [Algebra.algebraMap_eq_smul_one]
    rw [hval]
    have hz1 : ‖z.1‖ < 1 := mem_ball_zero_iff.mp z.2
    have htri : ‖r‖ ≤ ‖z.1 - r‖ + ‖z.1‖ := by
      calc ‖r‖ = ‖z.1 - (z.1 - r)‖ := by congr 1; ring
        _ ≤ ‖z.1‖ + ‖z.1 - r‖ := norm_sub_le _ _
        _ = ‖z.1 - r‖ + ‖z.1‖ := add_comm _ _
    linarith

private lemma exists_isOuterElement_of_poly_ne_zero (q : Polynomial ℂ)
    (hq : ∀ z ∈ Metric.ball (0 : ℂ) 1, q.eval z ≠ 0) :
    ∃ a : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1),
      Complex.IsOuterElement a ∧ ∀ z : Metric.ball (0 : ℂ) 1, a.1 z = q.eval z.1 := by
  suffices h : ∀ n : ℕ, ∀ q : Polynomial ℂ, q.natDegree = n →
      (∀ z ∈ Metric.ball (0 : ℂ) 1, q.eval z ≠ 0) →
      ∃ a : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1),
        Complex.IsOuterElement a ∧ ∀ z : Metric.ball (0 : ℂ) 1, a.1 z = q.eval z.1 from
    h q.natDegree q rfl hq
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro q hdeg hq
    by_cases hn0 : n = 0
    · have hqC : q = Polynomial.C (q.coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero (hdeg.trans hn0)
      have hc0 : q.coeff 0 ≠ 0 := by
        have h0 := hq 0 (mem_ball_self zero_lt_one)
        rwa [hqC, Polynomial.eval_C] at h0
      refine ⟨algebraMap ℂ (Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) (q.coeff 0),
        isOuterElement_const_of_ne_zero hc0, fun z ↦ ?_⟩
      rw [hqC, Polynomial.eval_C]
      simp [Algebra.algebraMap_eq_smul_one]
    · have hq_ne : q ≠ 0 := fun h0 ↦
        hq 0 (mem_ball_self zero_lt_one) (by rw [h0, Polynomial.eval_zero])
      have hdeg_ne : q.degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree hq_ne, hdeg]
        exact_mod_cast hn0
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root q hdeg_ne
      obtain ⟨q₁, hq_eq⟩ := Polynomial.dvd_iff_isRoot.mpr hr
      have hq₁_ne : q₁ ≠ 0 := fun h0 ↦
        hq_ne (by rw [hq_eq, h0, mul_zero])
      have hr1 : 1 ≤ ‖r‖ := by
        by_contra hlt
        push Not at hlt
        exact hq r (mem_ball_zero_iff.mpr hlt) hr
      have hq₁_nz : ∀ z ∈ Metric.ball (0 : ℂ) 1, q₁.eval z ≠ 0 := fun z hz h0 ↦
        hq z hz (by rw [hq_eq, Polynomial.eval_mul, h0, mul_zero])
      have hdeg_lt : q₁.natDegree < n := by
        have hmul_deg :
            q.natDegree = (Polynomial.X - Polynomial.C r).natDegree + q₁.natDegree := by
          rw [hq_eq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hq₁_ne]
        rw [Polynomial.natDegree_X_sub_C] at hmul_deg
        omega
      obtain ⟨a₁, ha₁_outer, ha₁_eq⟩ := ih q₁.natDegree hdeg_lt q₁ rfl hq₁_nz
      let v : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1) :=
        hInftyCoord - algebraMap ℂ (Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) r
      refine ⟨v * a₁, isOuterElement_mul (isOuterElement_coord_sub_of_one_le_norm hr1) ha₁_outer,
        fun z ↦ ?_⟩
      have hvz : v.1 z = z.1 - r := by simp [v, Algebra.algebraMap_eq_smul_one]
      have hmulz : (v * a₁).1 z = v.1 z * a₁.1 z := rfl
      rw [hmulz, hvz, ha₁_eq z, hq_eq, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C]

private noncomputable def amvPolyOneToPoly (P : AMvPoly 1 ℂ) : Polynomial ℂ :=
  P.coeff.sum fun α c ↦ Polynomial.C c * Polynomial.X ^ (α 0)

private lemma eval_amvPolyOneToPoly (P : AMvPoly 1 ℂ) (z : ℂ) :
    (amvPolyOneToPoly P).eval z = evalAMvPoly (fun _ : Fin 1 ↦ z) P := by
  rw [amvPolyOneToPoly, evalAMvPoly_def, Finsupp.sum, Finsupp.sum]
  change (Polynomial.evalRingHom z) _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, multiPow_def, Fin.prod_univ_one, smul_eq_mul]
  exact mul_comm _ _

private lemma exists_isOuterElement_of_not_hasZeroIn {P : AMvPoly 1 ℂ}
    (hnozero : ¬ HasZeroIn (unitPolydisc 1) P) :
    ∃ a : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1),
      Complex.IsOuterElement a ∧
        ∀ z : Metric.ball (0 : ℂ) 1, a.1 z = evalAMvPoly (fun _ : Fin 1 ↦ z.1) P := by
  have hq_nz : ∀ z ∈ Metric.ball (0 : ℂ) 1, (amvPolyOneToPoly P).eval z ≠ 0 := by
    intro z hz h0
    apply hnozero
    rw [hasZeroIn_unitPolydisc_one_iff]
    exact ⟨z, hz, (eval_amvPolyOneToPoly P z).symm.trans h0⟩
  obtain ⟨a, ha_outer, ha_eq⟩ :=
    exists_isOuterElement_of_poly_ne_zero (amvPolyOneToPoly P) hq_nz
  exact ⟨a, ha_outer, fun z ↦ (ha_eq z).trans (eval_amvPolyOneToPoly P z.1)⟩

private lemma isOuterDiskHardy_of_eq_isOuterElement {p : ℝ} {f : Complex.DiskHardySpace p}
    {a : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)} (ha : Complex.IsOuterElement a)
    (hfa : ∀ z : Metric.ball (0 : ℂ) 1, f z.1 = a.1 z) :
    IsOuterDiskHardy f := by
  rw [Complex.isOuterElement_iff] at ha
  rcases ha with ⟨ha_ne, ha_rad, ha_bd_ne, ha_int, ha_jensen⟩
  have hvol : (MeasureTheory.volume : MeasureTheory.Measure UnitAddCircle) =
      PolydiscHardyCore.unitCircleMeasure := by
    rw [PolydiscHardyCore.unitCircleMeasure_def]
    simp [AddCircle.volume_eq_smul_haarAddCircle]
  have htoCircle : ∀ θ : AddCircle (1 : ℝ),
      (AddCircle.toCircle θ : ℂ) = PolydiscHardyCore.circleChar θ := fun θ ↦ by
    induction θ using QuotientAddGroup.induction_on with
    | H x =>
      rw [PolydiscHardyCore.circleChar_coe_real, AddCircle.toCircle_apply_mk, div_one,
        Circle.coe_exp]
      congr 1; push_cast; ring
  have hrad_ae : Complex.DiskHardySpace.radialLimit f =ᵐ[PolydiscHardyCore.unitCircleMeasure]
      Complex.radialBoundaryValue a := by
    rw [← hvol]
    filter_upwards [ha_rad] with θ ⟨_, hL⟩
    have htend : Tendsto
        (fun r : ℝ ↦ Complex.bcfZeroExtend a.1 ((r : ℂ) * PolydiscHardyCore.circleChar θ))
        (𝓝[<] (1 : ℝ)) (𝓝 (Complex.radialBoundaryValue a θ)) := by
      rw [hL.radialBoundaryValue_eq]
      simpa only [htoCircle] using Complex.hasRadialBoundaryLimitAt_iff.mp hL
    refine Complex.DiskHardySpace.radialLimit_eq_of_tendsto (htend.congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
    have hz : (r : ℂ) * PolydiscHardyCore.circleChar θ ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, PolydiscHardyCore.norm_circleChar, mul_one,
        Complex.norm_of_nonneg hr0.le]
      exact hr1
    rw [Complex.bcfZeroExtend_of_mem a.1 hz, hfa ⟨_, hz⟩]
  rw [isOuterDiskHardy_iff]
  refine ⟨fun z hz ↦ by rw [hfa ⟨z, hz⟩]; exact ha_ne ⟨z, hz⟩, ?_, ?_, ?_⟩
  · rw [← hvol] at hrad_ae ⊢
    filter_upwards [hrad_ae, ha_bd_ne] with θ hθ hne
    rwa [hθ]
  · rw [← hvol] at hrad_ae ⊢
    exact ha_int.congr (hrad_ae.mono fun θ hθ ↦ by dsimp only; rw [hθ])
  · rw [hfa ⟨0, mem_ball_self zero_lt_one⟩, ← hvol]
    rw [← hvol] at hrad_ae
    exact ha_jensen.trans <| MeasureTheory.integral_congr_ae <| hrad_ae.mono fun θ hθ ↦ by
      change Real.log ‖Complex.radialBoundaryValue a θ‖ =
        Real.log ‖Complex.DiskHardySpace.radialLimit f θ‖
      rw [hθ]

/-- A one-variable complex polynomial represented by
`a : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)` has a zero in the open unit disk iff `a` is
not an outer element of $H^\infty(\mathbb{D})$. -/
theorem hasZeroIn_unitPolydisc_one_iff_not_isOuterElement
    {a : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)} {P : AMvPoly 1 ℂ}
    (haP : ∀ z : Metric.ball (0 : ℂ) 1, a.1 z = evalAMvPoly (fun _ : Fin 1 ↦ z.1) P) :
    HasZeroIn (unitPolydisc 1) P ↔ ¬ Complex.IsOuterElement a := by
  constructor
  · intro hzero houter
    rw [hasZeroIn_unitPolydisc_one_iff] at hzero
    obtain ⟨z, hz, hPz⟩ := hzero
    exact houter.apply_ne_zero ⟨z, hz⟩ ((haP ⟨z, hz⟩).trans hPz)
  · intro hnot
    by_contra hnozero
    obtain ⟨a', ha'_outer, ha'_eq⟩ := exists_isOuterElement_of_not_hasZeroIn hnozero
    have ha_eq : a = a' := Subtype.ext <| BoundedContinuousFunction.ext fun z ↦
      (haP z).trans (ha'_eq z).symm
    exact hnot (ha_eq ▸ ha'_outer)

/-- A one-variable complex polynomial represented by `f : Complex.DiskHardySpace p` has a zero in
the open unit disk iff `f` is not an outer function in $H^p(\mathbb{D})$. -/
theorem hasZeroIn_unitPolydisc_one_iff_not_isOuterDiskHardy {p : ℝ}
    {f : Complex.DiskHardySpace p} {P : AMvPoly 1 ℂ}
    (hfP : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = evalAMvPoly (fun _ : Fin 1 ↦ z) P) :
    HasZeroIn (unitPolydisc 1) P ↔ ¬ IsOuterDiskHardy f := by
  constructor
  · intro hzero houter
    exact not_hasZeroIn_unitPolydisc_one_of_isOuterDiskHardy hfP houter hzero
  · intro hnot
    by_contra hnozero
    obtain ⟨a, ha_outer, ha_eq⟩ := exists_isOuterElement_of_not_hasZeroIn hnozero
    exact hnot (isOuterDiskHardy_of_eq_isOuterElement ha_outer fun z ↦
      (hfP z.1 z.2).trans (ha_eq z).symm)

/-- A one-variable complex polynomial represented by `f : PolydiscHardy p 1` has a zero in
`unitPolydisc 1` iff `f` is not an outer function in `PolydiscHardy p 1`. -/
theorem hasZeroIn_unitPolydisc_one_iff_not_isOuterPolydiscHardyOne {p : ℝ}
    {f : PolydiscHardy p 1} {P : AMvPoly 1 ℂ}
    (hfP : ∀ z ∈ unitPolydisc 1, f z = evalAMvPoly z P) :
    HasZeroIn (unitPolydisc 1) P ↔ ¬ IsOuterPolydiscHardyOne f := by
  rw [isOuterPolydiscHardyOne_iff]
  refine hasZeroIn_unitPolydisc_one_iff_not_isOuterDiskHardy fun z hz ↦ ?_
  rw [Complex.DiskHardySpace.ofPolydisc_apply]
  exact hfP (fun _ ↦ z) (mem_unitPolydisc_iff.mpr fun _ ↦ mem_ball_zero_iff.mp hz)

/-! ### 3. Remark 3.5: Maximal-Domain Variant of Theorem 3.2 -/

/-- Sharp spectral form of Remark 3.5 (maximal-domain variant of Theorem 3.2): replacing
`HasZeroIn` by `HasNonUnitIn` yields a non-vacuous maximal-domain theorem for arbitrary complex
unital Banach algebras `A` (including `dim_ℂ A ≥ 2`). -/
theorem topological_ks_spectral_maximal_domain {n : ℕ} {A : Type*} [NormedRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] {D : Set (Fin n → ℂ)} (hD : Bornology.IsBounded D)
    {X : Type*} [TopologicalSpace X] (evalX : X → D → A) (polyX : AMvPoly n A → X)
    (heval_poly : ∀ (p : AMvPoly n A) (z : D), evalX (polyX p) z = evalAMvPoly z.1 p)
    (heval_cont : ∀ z : D, Continuous (fun f : X ↦ evalX f z))
    (hdense : Dense (Set.range polyX))
    (hmax : ∀ (w : Fin n → ℂ) (φ : A →ₐ[ℂ] ℂ),
      (∃ Ψ : X → ℂ, Continuous Ψ ∧ ∀ p : AMvPoly n A, Ψ (polyX p) = φ (evalAMvPoly w p)) →
        w ∈ D)
    (Λ : X → ℂ) (hcont : Continuous Λ) (hne : ∃ f : X, Λ f ≠ 0) (h0 : Λ (polyX 0) = 0)
    (hnonunit : ∀ p q : AMvPoly n A,
      HasNonUnitIn D (algebraMap ℂ (AMvPoly n A) (Λ (polyX p) - Λ (polyX q)) - (p - q))) :
    ∃ (w : Fin n → ℂ) (hw : w ∈ D) (φ : A →ₐ[ℂ] ℂ),
      ∀ f : X, Λ f = φ (evalX f ⟨w, hw⟩) := by
  have hne_poly : ∃ p : AMvPoly n A, Λ (polyX p) ≠ 0 :=
    exists_poly_ne_zero_of_dense hdense hcont hne
  obtain ⟨w, _, φ, hrepr⟩ :=
    polynomial_ks_spectral_hull hD (fun p ↦ Λ (polyX p)) hne_poly h0 hnonunit
  have hw : w ∈ D := hmax w φ ⟨Λ, hcont, hrepr⟩
  refine ⟨w, hw, φ, ?_⟩
  have hcont_rhs : Continuous (fun f : X ↦ φ (evalX f ⟨w, hw⟩)) :=
    (continuous_algHom_complex φ).comp (heval_cont ⟨w, hw⟩)
  have heq : Λ = fun f : X ↦ φ (evalX f ⟨w, hw⟩) :=
    hcont.ext_on hdense hcont_rhs (by
      rintro _ ⟨p, rfl⟩
      dsimp only
      rw [heval_poly p ⟨w, hw⟩]
      exact hrepr p)
  exact congrFun heq

/-- Maximal-domain variant of the topological Kowalski–Słodkowski theorem: for any bounded subset
`D ⊆ ℂⁿ` without Cartesian-product or Euclidean-ball restrictions, if `D` is maximal in the sense
that every `(w, φ)` for which `p ↦ φ (evalAMvPoly w p)` extends continuously to `X` satisfies
`w ∈ D`, then `Λ f = φ (evalX f ⟨w, hw⟩)` for some `w ∈ D` and `φ : A →ₐ[ℂ] ℂ`. -/
theorem topological_ks_maximal_domain {n : ℕ} {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] {D : Set (Fin n → ℂ)} (hD : Bornology.IsBounded D)
    {X : Type*} [TopologicalSpace X] (evalX : X → D → A) (polyX : AMvPoly n A → X)
    (heval_poly : ∀ (p : AMvPoly n A) (z : D), evalX (polyX p) z = evalAMvPoly z.1 p)
    (heval_cont : ∀ z : D, Continuous (fun f : X ↦ evalX f z))
    (hdense : Dense (Set.range polyX))
    (hmax : ∀ (w : Fin n → ℂ) (φ : A →ₐ[ℂ] ℂ),
      (∃ Ψ : X → ℂ, Continuous Ψ ∧ ∀ p : AMvPoly n A, Ψ (polyX p) = φ (evalAMvPoly w p)) →
        w ∈ D)
    (Λ : X → ℂ) (hcont : Continuous Λ) (hne : ∃ f : X, Λ f ≠ 0) (h0 : Λ (polyX 0) = 0)
    (hzero : ∀ p q : AMvPoly n A,
      HasZeroIn D (algebraMap ℂ (AMvPoly n A) (Λ (polyX p) - Λ (polyX q)) - (p - q))) :
    ∃ (w : Fin n → ℂ) (hw : w ∈ D) (φ : A →ₐ[ℂ] ℂ),
      ∀ f : X, Λ f = φ (evalX f ⟨w, hw⟩) := by
  have : Nontrivial A :=
    nontrivial_of_ks_hypotheses (exists_poly_ne_zero_of_dense hdense hcont hne) h0
  exact topological_ks_spectral_maximal_domain hD evalX polyX heval_poly heval_cont hdense hmax
    Λ hcont hne h0 fun p q ↦ (hzero p q).hasNonUnitIn

/-- Scalar-valued maximal-domain variant: when `A = ℂ`, the character is the identity and `Λ` is a
point evaluation at some `w ∈ D`. -/
theorem topological_ks_maximal_domain_scalar {n : ℕ} {D : Set (Fin n → ℂ)}
    (hD : Bornology.IsBounded D)
    {X : Type*} [TopologicalSpace X] (evalX : X → D → ℂ) (polyX : AMvPoly n ℂ → X)
    (heval_poly : ∀ (p : AMvPoly n ℂ) (z : D), evalX (polyX p) z = evalAMvPoly z.1 p)
    (heval_cont : ∀ z : D, Continuous (fun f : X ↦ evalX f z))
    (hdense : Dense (Set.range polyX))
    (hmax : ∀ w : Fin n → ℂ,
      (∃ Ψ : X → ℂ, Continuous Ψ ∧ ∀ p : AMvPoly n ℂ, Ψ (polyX p) = evalAMvPoly w p) → w ∈ D)
    (Λ : X → ℂ) (hcont : Continuous Λ) (hne : ∃ f : X, Λ f ≠ 0) (h0 : Λ (polyX 0) = 0)
    (hzero : ∀ p q : AMvPoly n ℂ,
      HasZeroIn D (algebraMap ℂ (AMvPoly n ℂ) (Λ (polyX p) - Λ (polyX q)) - (p - q))) :
    ∃ (w : Fin n → ℂ) (hw : w ∈ D), ∀ f : X, Λ f = evalX f ⟨w, hw⟩ := by
  have hphi_id : ∀ (φ : ℂ →ₐ[ℂ] ℂ) (c : ℂ), φ c = c := fun φ c ↦ by
    simpa using φ.commutes c
  have hmax' : ∀ (w : Fin n → ℂ) (φ : ℂ →ₐ[ℂ] ℂ),
      (∃ Ψ : X → ℂ, Continuous Ψ ∧ ∀ p : AMvPoly n ℂ, Ψ (polyX p) = φ (evalAMvPoly w p)) →
        w ∈ D := by
    intro w φ ⟨Ψ, hΨ_cont, hΨ_eq⟩
    refine hmax w ⟨Ψ, hΨ_cont, fun p ↦ ?_⟩
    rw [hΨ_eq p, hphi_id]
  obtain ⟨w, hw, φ, hrepr⟩ :=
    topological_ks_maximal_domain hD evalX polyX heval_poly heval_cont hdense hmax'
      Λ hcont hne h0 hzero
  refine ⟨w, hw, fun f ↦ ?_⟩
  rw [hrepr f, hphi_id]

/-! ### 4. Example 3.7: Necessity of Continuity on $H^2(\mathbb{D})$ -/

/-- The polynomial submodule `span ℂ {z^k : k ∈ ℕ}` inside `Complex.DiskHardySpace 2`. -/
noncomputable def hardyTwoPolySubmodule : Submodule ℂ (Complex.DiskHardySpace 2) :=
  Submodule.span ℂ (Set.range (Complex.DiskHardySpace.monomial 2))

theorem hardyTwoPolySubmodule_def :
    hardyTwoPolySubmodule = Submodule.span ℂ (Set.range (Complex.DiskHardySpace.monomial 2)) := by
  rfl

/-- The monomials `{z^k : k ∈ ℕ}` are `ℂ`-linearly independent in `Complex.DiskHardySpace 2`. -/
theorem linearIndependent_monomial_diskHardySpace_two :
    LinearIndependent ℂ (Complex.DiskHardySpace.monomial 2) := by
  rw [linearIndependent_iff']
  intro s c hsum k hk
  have h0 : Complex.DiskHardySpace.taylorCoeffCLM 2 k
      (∑ m ∈ s, c m • Complex.DiskHardySpace.monomial 2 m) = 0 := by
    rw [hsum, map_zero]
  simp only [map_sum, map_smul, Complex.DiskHardySpace.taylorCoeffCLM_monomial, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, hk, ↓reduceIte] at h0
  exact h0

/-- Embedding of one-variable complex polynomials `AMvPoly 1 ℂ` into `Complex.DiskHardySpace 2`. -/
noncomputable def polyToDiskHardyTwo : AMvPoly 1 ℂ →ₗ[ℂ] Complex.DiskHardySpace 2 where
  toFun p := p.coeff.sum (fun α c ↦ c • Complex.DiskHardySpace.monomial 2 (α 0))
  map_add' p q := by
    rw [AddMonoidAlgebra.coeff_add]
    exact Finsupp.sum_add_index' (fun α ↦ zero_smul ℂ (Complex.DiskHardySpace.monomial 2 (α 0)))
      (fun _ _ _ ↦ add_smul _ _ _)
  map_smul' r p := by
    rw [AddMonoidAlgebra.coeff_smul, RingHom.id_apply]
    simp only [Finsupp.sum, Finset.smul_sum]
    have hsub :
        (∑ α ∈ (r • p.coeff).support, r • (p.coeff α • Complex.DiskHardySpace.monomial 2 (α 0))) =
          ∑ α ∈ p.coeff.support, r • (p.coeff α • Complex.DiskHardySpace.monomial 2 (α 0)) := by
      refine Finset.sum_subset (Finsupp.support_smul (b := r) (g := p.coeff)) fun α _ hα ↦ ?_
      rw [Finsupp.notMem_support_iff, Finsupp.smul_apply, smul_eq_mul] at hα
      rw [← mul_smul, hα, zero_smul]
    rw [← hsub]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finsupp.smul_apply, smul_eq_mul, mul_smul]

theorem polyToDiskHardyTwo_def (p : AMvPoly 1 ℂ) :
    polyToDiskHardyTwo p =
      p.coeff.sum (fun α c ↦ c • Complex.DiskHardySpace.monomial 2 (α 0)) := by
  rfl

@[simp]
theorem polyToDiskHardyTwo_single (α : Fin 1 →₀ ℕ) (c : ℂ) :
    polyToDiskHardyTwo (AddMonoidAlgebra.single α c : AMvPoly 1 ℂ) =
      c • Complex.DiskHardySpace.monomial 2 (α 0) := by
  rw [polyToDiskHardyTwo_def, AddMonoidAlgebra.coeff_single]
  exact Finsupp.sum_single_index (zero_smul ℂ _)

/-- Evaluation of `polyToDiskHardyTwo p` at `z ∈ Metric.ball (0 : ℂ) 1` agrees with
`evalAMvPoly (fun _ ↦ z) p`. -/
theorem polyToDiskHardyTwo_apply_of_mem (p : AMvPoly 1 ℂ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    polyToDiskHardyTwo p z = evalAMvPoly (fun _ : Fin 1 ↦ z) p := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g ihf ihg =>
    rw [map_add, map_add, Complex.DiskHardySpace.add_apply, ihf, ihg]
  | single α c =>
    rw [polyToDiskHardyTwo_single, Complex.DiskHardySpace.smul_apply,
      Complex.DiskHardySpace.monomial_apply_of_mem _ hz, evalAMvPoly_single, multiPow_def,
      Fin.prod_univ_one, smul_eq_mul, mul_comm]

/-- The image of `polyToDiskHardyTwo` equals the polynomial submodule `hardyTwoPolySubmodule`. -/
theorem range_polyToDiskHardyTwo :
    Set.range polyToDiskHardyTwo = (hardyTwoPolySubmodule : Set (Complex.DiskHardySpace 2)) := by
  ext f
  simp only [Set.mem_range, SetLike.mem_coe, hardyTwoPolySubmodule_def]
  constructor
  · rintro ⟨p, rfl⟩
    induction p using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add p q ihp ihq =>
      rw [map_add]
      exact Submodule.add_mem _ ihp ihq
    | single α c =>
      rw [polyToDiskHardyTwo_single]
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨α 0, rfl⟩)
  · intro hf
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hf
    obtain ⟨c, rfl⟩ := hf
    refine ⟨c.sum (fun k a ↦ AddMonoidAlgebra.single (Finsupp.single 0 k) a), ?_⟩
    simp only [Finsupp.sum, map_sum, polyToDiskHardyTwo_single, Finsupp.single_eq_same]

/-- The image of `polyToDiskHardyTwo` is dense in `Complex.DiskHardySpace 2`. -/
theorem dense_range_polyToDiskHardyTwo :
    Dense (Set.range polyToDiskHardyTwo) := by
  rw [range_polyToDiskHardyTwo, hardyTwoPolySubmodule_def]
  exact Complex.DiskHardySpace.dense_span_monomial 2

/-- The Hardy space `Complex.DiskHardySpace 2` contains non-polynomial elements (e.g., the
geometric power series `∑' n, (2 : ℂ)⁻¹ ^ n • monomial 2 n`), so `hardyTwoPolySubmodule ≠ ⊤`. -/
theorem exists_notMem_hardyTwoPolySubmodule :
    ∃ f : Complex.DiskHardySpace 2, f ∉ hardyTwoPolySubmodule := by
  have hsum_norm : Summable (fun n : ℕ ↦
      ‖((2 : ℂ)⁻¹ ^ n) • Complex.DiskHardySpace.monomial 2 n‖) := by
    have hnorm : (fun n : ℕ ↦ ‖((2 : ℂ)⁻¹ ^ n) • Complex.DiskHardySpace.monomial 2 n‖) =
        fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ n := by
      ext n
      rw [norm_smul, Complex.DiskHardySpace.norm_monomial, mul_one, norm_pow, norm_inv]
      norm_num
    rw [hnorm]
    exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsum : Summable (fun n : ℕ ↦
      ((2 : ℂ)⁻¹ ^ n) • Complex.DiskHardySpace.monomial 2 n) :=
    hsum_norm.of_norm
  let f : Complex.DiskHardySpace 2 :=
    ∑' n : ℕ, ((2 : ℂ)⁻¹ ^ n) • Complex.DiskHardySpace.monomial 2 n
  refine ⟨f, fun hf ↦ ?_⟩
  rw [hardyTwoPolySubmodule_def, Finsupp.mem_span_range_iff_exists_finsupp] at hf
  obtain ⟨c, hc⟩ := hf
  let k : ℕ := c.support.sup id + 1
  have hk_not : k ∉ c.support := fun hk ↦ by
    have hle : k ≤ c.support.sup id := Finset.le_sup (f := id) hk
    omega
  have htaylor_zero : Complex.DiskHardySpace.taylorCoeffCLM 2 k f = 0 := by
    rw [← hc]
    simp only [Finsupp.sum, map_sum, map_smul, Complex.DiskHardySpace.taylorCoeffCLM_monomial,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, hk_not, ↓reduceIte]
  have htaylor_pos : Complex.DiskHardySpace.taylorCoeffCLM 2 k f = (2 : ℂ)⁻¹ ^ k := by
    have hmap := (Complex.DiskHardySpace.taylorCoeffCLM 2 k).map_tsum hsum
    change Complex.DiskHardySpace.taylorCoeffCLM 2 k f = _ at hmap
    rw [hmap]
    have hterm : (fun n : ℕ ↦ Complex.DiskHardySpace.taylorCoeffCLM 2 k
        (((2 : ℂ)⁻¹ ^ n) • Complex.DiskHardySpace.monomial 2 n)) =
        fun n : ℕ ↦ if n = k then (2 : ℂ)⁻¹ ^ k else 0 := by
      ext n
      rw [map_smul, Complex.DiskHardySpace.taylorCoeffCLM_monomial, smul_eq_mul]
      split_ifs with hkn hnk hnk
      · subst hkn; rw [mul_one]
      · exact absurd hkn.symm hnk
      · exact absurd hnk.symm hkn
      · rw [mul_zero]
    rw [hterm, tsum_ite_eq]
  have hne : ((2 : ℂ)⁻¹ ^ k) ≠ 0 := pow_ne_zero k (inv_ne_zero (by norm_num))
  exact hne (htaylor_pos.symm.trans htaylor_zero)

/-- Every algebraic complement of `hardyTwoPolySubmodule` in `Complex.DiskHardySpace 2` is
non-trivial. -/
theorem ne_bot_of_isCompl_hardyTwoPolySubmodule
    {Q : Submodule ℂ (Complex.DiskHardySpace 2)} (hcompl : IsCompl hardyTwoPolySubmodule Q) :
    Q ≠ ⊥ := by
  intro hQ
  obtain ⟨f, hf⟩ := exists_notMem_hardyTwoPolySubmodule
  have htop : hardyTwoPolySubmodule = ⊤ := by
    have hsup := hcompl.sup_eq_top
    rwa [hQ, sup_bot_eq] at hsup
  exact hf (htop.symm ▸ Submodule.mem_top)

/-- Linear projection onto `hardyTwoPolySubmodule` along an algebraic complement `Q`. -/
noncomputable def hardyTwoPolyProj (Q : Submodule ℂ (Complex.DiskHardySpace 2))
    (hcompl : IsCompl hardyTwoPolySubmodule Q) :
    Complex.DiskHardySpace 2 →ₗ[ℂ] hardyTwoPolySubmodule :=
  LinearMap.linearProjOfIsCompl Q hardyTwoPolySubmodule.subtype Subtype.val_injective
    (by rwa [Submodule.range_subtype])

/-- Linear projection onto an algebraic complement `Q` along `hardyTwoPolySubmodule`. -/
noncomputable def hardyTwoComplProj (Q : Submodule ℂ (Complex.DiskHardySpace 2))
    (hcompl : IsCompl hardyTwoPolySubmodule Q) :
    Complex.DiskHardySpace 2 →ₗ[ℂ] Q :=
  LinearMap.linearProjOfIsCompl hardyTwoPolySubmodule Q.subtype Subtype.val_injective
    (by rw [Submodule.range_subtype]; exact hcompl.symm)

theorem hardyTwoPolyProj_def (Q : Submodule ℂ (Complex.DiskHardySpace 2))
    (hcompl : IsCompl hardyTwoPolySubmodule Q) :
    hardyTwoPolyProj Q hcompl =
      LinearMap.linearProjOfIsCompl Q hardyTwoPolySubmodule.subtype Subtype.val_injective
        (by rwa [Submodule.range_subtype]) := by
  rfl

theorem hardyTwoComplProj_def (Q : Submodule ℂ (Complex.DiskHardySpace 2))
    (hcompl : IsCompl hardyTwoPolySubmodule Q) :
    hardyTwoComplProj Q hcompl =
      LinearMap.linearProjOfIsCompl hardyTwoPolySubmodule Q.subtype Subtype.val_injective
        (by rw [Submodule.range_subtype]; exact hcompl.symm) := by
  rfl

@[simp]
theorem hardyTwoPolyProj_apply_mem (Q : Submodule ℂ (Complex.DiskHardySpace 2))
    (hcompl : IsCompl hardyTwoPolySubmodule Q) {p : Complex.DiskHardySpace 2}
    (hp : p ∈ hardyTwoPolySubmodule) :
    (hardyTwoPolyProj Q hcompl p : Complex.DiskHardySpace 2) = p := by
  have h := LinearMap.linearProjOfIsCompl_apply_left
    (q := Q) (i := hardyTwoPolySubmodule.subtype) (hi := Subtype.val_injective)
    (h := by rwa [Submodule.range_subtype]) ⟨p, hp⟩
  exact congrArg Subtype.val h

@[simp]
theorem hardyTwoPolyProj_apply_compl (Q : Submodule ℂ (Complex.DiskHardySpace 2))
    (hcompl : IsCompl hardyTwoPolySubmodule Q) {g : Complex.DiskHardySpace 2} (hg : g ∈ Q) :
    hardyTwoPolyProj Q hcompl g = 0 :=
  LinearMap.linearProjOfIsCompl_apply_right' (q := Q) (i := hardyTwoPolySubmodule.subtype)
    (hi := Subtype.val_injective) (h := by rwa [Submodule.range_subtype]) g hg

@[simp]
theorem hardyTwoComplProj_apply_mem (Q : Submodule ℂ (Complex.DiskHardySpace 2))
    (hcompl : IsCompl hardyTwoPolySubmodule Q) {p : Complex.DiskHardySpace 2}
    (hp : p ∈ hardyTwoPolySubmodule) :
    hardyTwoComplProj Q hcompl p = 0 :=
  LinearMap.linearProjOfIsCompl_apply_right' (q := hardyTwoPolySubmodule) (i := Q.subtype)
    (hi := Subtype.val_injective) (h := by rw [Submodule.range_subtype]; exact hcompl.symm) p hp

@[simp]
theorem hardyTwoComplProj_apply_compl (Q : Submodule ℂ (Complex.DiskHardySpace 2))
    (hcompl : IsCompl hardyTwoPolySubmodule Q) {g : Complex.DiskHardySpace 2} (hg : g ∈ Q) :
    (hardyTwoComplProj Q hcompl g : Complex.DiskHardySpace 2) = g := by
  have h := LinearMap.linearProjOfIsCompl_apply_left
    (q := hardyTwoPolySubmodule) (i := Q.subtype) (hi := Subtype.val_injective)
    (h := by rw [Submodule.range_subtype]; exact hcompl.symm) ⟨g, hg⟩
  exact congrArg Subtype.val h

/-- Direct-sum decomposition `f = p + g` induced by `hardyTwoPolyProj` and `hardyTwoComplProj`. -/
theorem hardyTwoPolyProj_add_complProj (Q : Submodule ℂ (Complex.DiskHardySpace 2))
    (hcompl : IsCompl hardyTwoPolySubmodule Q) (f : Complex.DiskHardySpace 2) :
    (hardyTwoPolyProj Q hcompl f : Complex.DiskHardySpace 2) +
      (hardyTwoComplProj Q hcompl f : Complex.DiskHardySpace 2) = f := by
  have hf : f ∈ hardyTwoPolySubmodule ⊔ Q := by
    rw [hcompl.sup_eq_top]
    exact Submodule.mem_top
  rw [Submodule.mem_sup] at hf
  obtain ⟨p, hp, g, hg, rfl⟩ := hf
  simp [map_add, hardyTwoPolyProj_apply_mem Q hcompl hp,
    hardyTwoPolyProj_apply_compl Q hcompl hg, hardyTwoComplProj_apply_mem Q hcompl hp,
    hardyTwoComplProj_apply_compl Q hcompl hg]

/-- The literal formula `F(p + g) = p(w) + δ` written in the source paper for the continuity
counterexample on `Complex.DiskHardySpace 2`. -/
noncomputable def example37LiteralMap (Q : Submodule ℂ (Complex.DiskHardySpace 2))
    (hcompl : IsCompl hardyTwoPolySubmodule Q) (w δ : ℂ) (f : Complex.DiskHardySpace 2) : ℂ :=
  (hardyTwoPolyProj Q hcompl f : Complex.DiskHardySpace 2) w + δ

theorem example37LiteralMap_def (Q : Submodule ℂ (Complex.DiskHardySpace 2))
    (hcompl : IsCompl hardyTwoPolySubmodule Q) (w δ : ℂ) :
    example37LiteralMap Q hcompl w δ =
      fun f ↦ (hardyTwoPolyProj Q hcompl f : Complex.DiskHardySpace 2) w + δ := by
  rfl

@[simp]
theorem example37LiteralMap_apply (Q : Submodule ℂ (Complex.DiskHardySpace 2))
    (hcompl : IsCompl hardyTwoPolySubmodule Q) (w δ : ℂ) (f : Complex.DiskHardySpace 2) :
    example37LiteralMap Q hcompl w δ f =
      (hardyTwoPolyProj Q hcompl f : Complex.DiskHardySpace 2) w + δ := by
  rfl

/-- Counterexample to the literal formula `F(p + g) = p(w) + δ`: for any complement `Q`, any
`w ∈ Metric.ball (0 : ℂ) 1`, and any `δ ≠ 0`, `F 0 = δ ≠ 0`, violating the `Λ 0 = 0` hypothesis of
the topological Kowalski–Słodkowski theorem. -/
theorem example_3_7_literal_fails_map_zero (Q : Submodule ℂ (Complex.DiskHardySpace 2))
    (hcompl : IsCompl hardyTwoPolySubmodule Q) {w δ : ℂ} (_hw : w ∈ Metric.ball (0 : ℂ) 1)
    (hδ : δ ≠ 0) :
    example37LiteralMap Q hcompl w δ 0 = δ ∧ example37LiteralMap Q hcompl w δ 0 ≠ 0 := by
  have hval : example37LiteralMap Q hcompl w δ 0 = δ := by
    simp [example37LiteralMap_apply]
  exact ⟨hval, hval.symm ▸ hδ⟩

/-- Non-vacuity witness showing that the hypotheses of `example_3_7_literal_fails_map_zero` are
jointly inhabited on `Complex.DiskHardySpace 2` (with `w = 0` and `δ = 1`). -/
theorem example_3_7_literal_counterexample_nonvacuous :
    ∃ (Q : Submodule ℂ (Complex.DiskHardySpace 2)) (hcompl : IsCompl hardyTwoPolySubmodule Q)
      (w δ : ℂ), w ∈ Metric.ball (0 : ℂ) 1 ∧ δ ≠ 0 ∧
        example37LiteralMap Q hcompl w δ 0 ≠ 0 := by
  obtain ⟨Q, hcompl⟩ := Submodule.exists_isCompl hardyTwoPolySubmodule
  refine ⟨Q, hcompl, 0, 1, mem_ball_self zero_lt_one, one_ne_zero, ?_⟩
  exact (example_3_7_literal_fails_map_zero Q hcompl (mem_ball_self zero_lt_one) one_ne_zero).2

/-- Sharp repair of the continuity counterexample on `Complex.DiskHardySpace 2`: for `f = p + g`
with `p ∈ hardyTwoPolySubmodule` and `g ∈ Q`, define `F(p + g) = p(w)` if `g = 0` and
`F(p + g) = p(w) + δ` if `g ≠ 0`. -/
noncomputable def example37RepairedMap (Q : Submodule ℂ (Complex.DiskHardySpace 2))
    (hcompl : IsCompl hardyTwoPolySubmodule Q) (w δ : ℂ) (f : Complex.DiskHardySpace 2) : ℂ :=
  @ite ℂ (hardyTwoComplProj Q hcompl f = 0) (Classical.propDecidable _)
    ((hardyTwoPolyProj Q hcompl f : Complex.DiskHardySpace 2) w)
    ((hardyTwoPolyProj Q hcompl f : Complex.DiskHardySpace 2) w + δ)

theorem example37RepairedMap_def (Q : Submodule ℂ (Complex.DiskHardySpace 2))
    (hcompl : IsCompl hardyTwoPolySubmodule Q) (w δ : ℂ) :
    example37RepairedMap Q hcompl w δ =
      fun f ↦
        @ite ℂ (hardyTwoComplProj Q hcompl f = 0) (Classical.propDecidable _)
          ((hardyTwoPolyProj Q hcompl f : Complex.DiskHardySpace 2) w)
          ((hardyTwoPolyProj Q hcompl f : Complex.DiskHardySpace 2) w + δ) := by
  rfl

@[simp]
theorem example37RepairedMap_apply (Q : Submodule ℂ (Complex.DiskHardySpace 2))
    (hcompl : IsCompl hardyTwoPolySubmodule Q) (w δ : ℂ) (f : Complex.DiskHardySpace 2) :
    example37RepairedMap Q hcompl w δ f =
      @ite ℂ (hardyTwoComplProj Q hcompl f = 0) (Classical.propDecidable _)
        ((hardyTwoPolyProj Q hcompl f : Complex.DiskHardySpace 2) w)
        ((hardyTwoPolyProj Q hcompl f : Complex.DiskHardySpace 2) w + δ) := by
  rfl

/-- On any polynomial `p ∈ hardyTwoPolySubmodule`, the repaired map agrees with evaluation at
`w`. -/
theorem example37RepairedMap_of_mem (Q : Submodule ℂ (Complex.DiskHardySpace 2))
    (hcompl : IsCompl hardyTwoPolySubmodule Q) (w δ : ℂ) {p : Complex.DiskHardySpace 2}
    (hp : p ∈ hardyTwoPolySubmodule) :
    example37RepairedMap Q hcompl w δ p = p w := by
  simp [example37RepairedMap_apply, hardyTwoComplProj_apply_mem Q hcompl hp,
    hardyTwoPolyProj_apply_mem Q hcompl hp]

/-- On any non-zero element `g ∈ Q` of the complement, the repaired map takes the value `δ`. -/
theorem example37RepairedMap_of_compl_ne_zero (Q : Submodule ℂ (Complex.DiskHardySpace 2))
    (hcompl : IsCompl hardyTwoPolySubmodule Q) (w δ : ℂ) {g : Complex.DiskHardySpace 2}
    (hg : g ∈ Q) (hg0 : g ≠ 0) :
    example37RepairedMap Q hcompl w δ g = δ := by
  have hproj_ne : hardyTwoComplProj Q hcompl g ≠ 0 := by
    intro h0
    have hval : (hardyTwoComplProj Q hcompl g : Complex.DiskHardySpace 2) = 0 :=
      congrArg Subtype.val h0
    rw [hardyTwoComplProj_apply_compl Q hcompl hg] at hval
    exact hg0 hval
  simp [example37RepairedMap_apply, hproj_ne, hardyTwoPolyProj_apply_compl Q hcompl hg]

/-- Complete verification of the repaired continuity counterexample on `Complex.DiskHardySpace 2`:
for any complement `Q`, `w ∈ Metric.ball (0 : ℂ) 1`, and `δ ≠ 0`,
`F := example37RepairedMap Q hcompl w δ` vanishes at `0`, is non-zero, satisfies the polynomial
zero-existence hypothesis on the unit disk, is not additive (hence not linear), and is therefore
not continuous by the topological-space Kowalski–Słodkowski theorem. -/
theorem example37RepairedMap_properties (Q : Submodule ℂ (Complex.DiskHardySpace 2))
    (hcompl : IsCompl hardyTwoPolySubmodule Q) {w δ : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1)
    (hδ : δ ≠ 0) :
    let F := example37RepairedMap Q hcompl w δ
    F 0 = 0 ∧
      (∃ f : Complex.DiskHardySpace 2, F f ≠ 0) ∧
      (∀ p q : AMvPoly 1 ℂ,
        HasZeroIn (unitPolydisc 1)
          (algebraMap ℂ (AMvPoly 1 ℂ)
            (F (polyToDiskHardyTwo p) - F (polyToDiskHardyTwo q)) - (p - q))) ∧
      (¬ ∀ f g : Complex.DiskHardySpace 2, F (f + g) = F f + F g) ∧
      ¬ Continuous F := by
  dsimp only
  have hF0 : example37RepairedMap Q hcompl w δ 0 = 0 := by
    rw [example37RepairedMap_of_mem Q hcompl w δ (zero_mem _)]
    simp
  have hFne : ∃ f : Complex.DiskHardySpace 2, example37RepairedMap Q hcompl w δ f ≠ 0 := by
    refine ⟨Complex.DiskHardySpace.monomial 2 0, ?_⟩
    rw [example37RepairedMap_of_mem Q hcompl w δ (Submodule.subset_span ⟨0, rfl⟩),
      Complex.DiskHardySpace.monomial_apply_of_mem 0 hw, pow_zero]
    exact one_ne_zero
  have hFpoly : ∀ p : AMvPoly 1 ℂ,
      example37RepairedMap Q hcompl w δ (polyToDiskHardyTwo p) =
        evalAMvPoly (fun _ : Fin 1 ↦ w) p := by
    intro p
    have hp_mem : polyToDiskHardyTwo p ∈ hardyTwoPolySubmodule := by
      have : polyToDiskHardyTwo p ∈ Set.range polyToDiskHardyTwo := ⟨p, rfl⟩
      rwa [range_polyToDiskHardyTwo] at this
    rw [example37RepairedMap_of_mem Q hcompl w δ hp_mem, polyToDiskHardyTwo_apply_of_mem p hw]
  have hFzero : ∀ p q : AMvPoly 1 ℂ,
      HasZeroIn (unitPolydisc 1)
        (algebraMap ℂ (AMvPoly 1 ℂ)
          (example37RepairedMap Q hcompl w δ (polyToDiskHardyTwo p) -
            example37RepairedMap Q hcompl w δ (polyToDiskHardyTwo q)) - (p - q)) := by
    intro p q
    rw [hasZeroIn_unitPolydisc_one_iff]
    refine ⟨w, hw, ?_⟩
    rw [hFpoly p, hFpoly q]
    simp [map_sub]
  have hnot_add : ¬ ∀ f g : Complex.DiskHardySpace 2,
      example37RepairedMap Q hcompl w δ (f + g) =
        example37RepairedMap Q hcompl w δ f + example37RepairedMap Q hcompl w δ g := by
    intro hadd
    have hQne : Q ≠ ⊥ := ne_bot_of_isCompl_hardyTwoPolySubmodule hcompl
    obtain ⟨g, hgQ, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hQne
    have hFg : example37RepairedMap Q hcompl w δ g = δ :=
      example37RepairedMap_of_compl_ne_zero Q hcompl w δ hgQ hg0
    have hFng : example37RepairedMap Q hcompl w δ (-g) = δ :=
      example37RepairedMap_of_compl_ne_zero Q hcompl w δ (Q.neg_mem hgQ) (neg_ne_zero.mpr hg0)
    have hsum := hadd g (-g)
    rw [add_neg_cancel, hF0, hFg, hFng] at hsum
    have h2 : (2 : ℂ) * δ = 0 := by linear_combination -hsum
    exact hδ ((mul_eq_zero.mp h2).resolve_left (by norm_num))
  have hnot_cont : ¬ Continuous (example37RepairedMap Q hcompl w δ) := by
    intro hcont
    have hD_bdd : Bornology.IsBounded (unitPolydisc 1) := by
      have hsub : unitPolydisc 1 ⊆ Metric.closedBall (0 : Fin 1 → ℂ) 1 := by
        intro z hz
        rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
        intro i
        exact (mem_unitPolydisc_iff.mp hz i).le
      exact (Metric.isBounded_closedBall).subset hsub
    have heval_poly : ∀ (p : AMvPoly 1 ℂ) (z : unitPolydisc 1),
        polyToDiskHardyTwo p (z.1 0) = evalAMvPoly z.1 p := by
      intro p z
      have hz0 : z.1 0 ∈ Metric.ball (0 : ℂ) 1 :=
        mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp z.2 0)
      rw [polyToDiskHardyTwo_apply_of_mem p hz0]
      have hzeq : (fun _ : Fin 1 ↦ z.1 0) = z.1 := funext fun i ↦ by fin_cases i; rfl
      rw [hzeq]
    have heval_cont : ∀ z : unitPolydisc 1,
        Continuous (fun f : Complex.DiskHardySpace 2 ↦ f (z.1 0)) := by
      intro z
      have hz0 : z.1 0 ∈ Metric.ball (0 : ℂ) 1 :=
        mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp z.2 0)
      exact (Complex.DiskHardySpace.evalCLM 2 (z.1 0) hz0).continuous
    have h0_poly : example37RepairedMap Q hcompl w δ (polyToDiskHardyTwo 0) = 0 := by
      rw [map_zero]
      exact hF0
    obtain ⟨ζ, hζ, φ, hrepr⟩ := topological_ks_dim_one hD_bdd
      (fun f (z : unitPolydisc 1) ↦ f (z.1 0)) polyToDiskHardyTwo
      heval_poly heval_cont dense_range_polyToDiskHardyTwo
      (example37RepairedMap Q hcompl w δ) hcont hFne h0_poly hFzero
    apply hnot_add
    intro f g
    rw [hrepr (f + g), hrepr f, hrepr g, Complex.DiskHardySpace.add_apply, map_add]
  exact ⟨hF0, hFne, hFzero, hnot_add, hnot_cont⟩

/-- Existence of a discontinuous functional on `Complex.DiskHardySpace 2` satisfying all
non-continuity hypotheses of the topological Kowalski–Słodkowski theorem. -/
theorem example_3_7_continuity_necessary {w δ : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1)
    (hδ : δ ≠ 0) :
    ∃ F : Complex.DiskHardySpace 2 → ℂ,
      F 0 = 0 ∧
        (∃ f : Complex.DiskHardySpace 2, F f ≠ 0) ∧
        (∀ p q : AMvPoly 1 ℂ,
          HasZeroIn (unitPolydisc 1)
            (algebraMap ℂ (AMvPoly 1 ℂ)
              (F (polyToDiskHardyTwo p) - F (polyToDiskHardyTwo q)) - (p - q))) ∧
        (¬ ∀ f g : Complex.DiskHardySpace 2, F (f + g) = F f + F g) ∧
        ¬ Continuous F := by
  obtain ⟨Q, hcompl⟩ := Submodule.exists_isCompl hardyTwoPolySubmodule
  exact ⟨example37RepairedMap Q hcompl w δ,
    example37RepairedMap_properties Q hcompl hw hδ⟩

end Papers.arxiv_2410_04131
