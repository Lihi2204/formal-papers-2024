module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quy Thuong Lê, Hoang Long Nguyen, "The
   Igusa local zeta function of certain Thom-Sebastiani type functions", arXiv:2412.08354v1,
   https://arxiv.org/abs/2412.08354. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Convex.Cone.Pointed
public import Papers.arxiv_2412_08354.Defs

import PaperLib.Optimization.IntegerProgramming.Basic
import PaperLib.Optimization.IntegerProgramming.IntegerHull.ConeDuality
import PaperLib.Optimization.IntegerProgramming.IntegerHull.MinkowskiWeyl
import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Newton Polyhedron Geometry, Denef--Hoornaert Lemma 1, and Newton Non-Criticality

Polyhedral geometry of the Newton polyhedron `Γ_f` and Newton non-criticality API for
Quy Thuong Lê and Hoang Long Nguyen, *The Igusa local zeta function of certain Thom-Sebastiani
type functions* (`arXiv:2412.08354`, Sections 3.1 and 4.2):

1. Minkowski sum `Γ_f = newtonPolytope f + (ℝ⁺)^ι`, support-invariance lemmas, support function
   `m_f(a)` and `supportMinNat`, first meet locus `F_f(a)`, proper faces, and `monomialScale`
   identities on face polynomials.
2. Rational H-representation via Minkowski--Weyl, finiteness and uniqueness of primitive facet
   normals `𝒟_f`, Denef--Hoornaert Lemma 1 (`Δ_{f,τ} = strictPosCone`,
   `Δ̄_{f,τ} = PointedCone.hull`, `dim Δ_{f,τ} + dim τ = n`), finiteness of proper faces, and the
   disjoint partition of `(ℝ⁺)^ι`.
3. `IsNewtonNonCritical` API: nonvanishing, nonempty index type, `f(0) = 0`, invariance under
   nonzero scalar multiplication and `monomialScale`, and absence of critical points on units.

All results are proved under standard Lean axioms.

## Source correspondence

* `main.tex` (`arXiv:2412.08354`):
  - Section 3.1 (L314--347, L361--367): Newton polyhedron, primitive facet normals,
    Denef--Hoornaert Lemma 1, face-cone partition, and Newton non-criticality.
  - Section 4.2 (L671): `facetNormalSet` (`𝒟_f`) and unique primitive facet normals.
-/

public section

open Function Set ValuativeRel
open scoped Matrix Pointwise NNReal

namespace Papers.arxiv_2412_08354

/-! ### Part 1: Basic Newton Polyhedron, Support Function, and Face Polynomial API -/

section BasicNewtonPolyhedron

variable {ι R S : Type*}

/-- The nonnegative orthant `(ℝ⁺)^ι` is convex. -/
theorem convex_nonnegOrthant (ι : Type*) : Convex ℝ (nonnegOrthant ι) := by
  intro x hx y hy a b ha hb _
  rw [mem_nonnegOrthant_iff] at hx hy ⊢
  exact fun i ↦ add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

/-- The Newton polyhedron of the zero polynomial is empty. -/
@[simp]
theorem newtonPolyhedron_zero [CommSemiring R] :
    newtonPolyhedron (0 : MvPolynomial ι R) = ∅ := by simp [newtonPolyhedron_def]

/-- `Γ_f = newtonPolytope f + (ℝ⁺)^ι`. -/
theorem newtonPolyhedron_eq_newtonPolytope_add_nonnegOrthant [CommSemiring R]
    (f : MvPolynomial ι R) :
    newtonPolyhedron f = f.newtonPolytope + nonnegOrthant ι := by
  have hunion :
      (⋃ ω ∈ f.support, (fun y ↦ MvPolynomial.exponentCast ω + y) '' nonnegOrthant ι) =
        f.exponentSupport + nonnegOrthant ι := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_add, MvPolynomial.mem_exponentSupport_iff,
      exists_prop]
    exact ⟨fun ⟨ω, hω, y, hy, h⟩ ↦ ⟨_, ⟨ω, hω, rfl⟩, y, hy, h⟩,
      fun ⟨_, ⟨ω, hω, rfl⟩, y, hy, h⟩ ↦ ⟨ω, hω, y, hy, h⟩⟩
  rw [newtonPolyhedron_def, hunion, convexHull_add, MvPolynomial.newtonPolytope_def,
    (convex_nonnegOrthant ι).convexHull_eq]

/-- The Newton polyhedron `Γ_f` is convex. -/
theorem convex_newtonPolyhedron [CommSemiring R] (f : MvPolynomial ι R) :
    Convex ℝ (newtonPolyhedron f) := by rw [newtonPolyhedron_def]; exact convex_convexHull ℝ _

/-- Every point of `Γ_f` lies in `(ℝ⁺)^ι`. -/
theorem newtonPolyhedron_subset_nonnegOrthant [CommSemiring R] (f : MvPolynomial ι R) :
    newtonPolyhedron f ⊆ nonnegOrthant ι := by
  rw [newtonPolyhedron_eq_newtonPolytope_add_nonnegOrthant]
  rintro x ⟨p, hp, y, hy, rfl⟩
  rw [mem_nonnegOrthant_iff] at hy ⊢
  exact fun i ↦ add_nonneg (MvPolynomial.nonneg_of_mem_newtonPolytope hp i) (hy i)

/-- `Γ_f` is upward-closed under addition by `(ℝ⁺)^ι`. -/
theorem add_nonneg_mem_newtonPolyhedron [CommSemiring R] {f : MvPolynomial ι R}
    {x y : ι → ℝ} (hx : x ∈ newtonPolyhedron f) (hy : y ∈ nonnegOrthant ι) :
    x + y ∈ newtonPolyhedron f := by
  rw [newtonPolyhedron_eq_newtonPolytope_add_nonnegOrthant] at hx ⊢
  rcases hx with ⟨p, hp, z, hz, rfl⟩
  rw [mem_nonnegOrthant_iff] at hz hy
  exact ⟨p, hp, z + y, mem_nonnegOrthant_iff.mpr fun i ↦ add_nonneg (hz i) (hy i),
    (add_assoc p z y).symm⟩

/-- Every exponent vector in `f.support` embeds into `Γ_f`. -/
theorem exponentCast_mem_newtonPolyhedron [CommSemiring R] {f : MvPolynomial ι R}
    {ω : ι →₀ ℕ} (hω : ω ∈ f.support) : MvPolynomial.exponentCast ω ∈ newtonPolyhedron f := by
  rw [newtonPolyhedron_eq_newtonPolytope_add_nonnegOrthant]
  exact ⟨_, MvPolynomial.exponentCast_mem_newtonPolytope hω,
    0, mem_nonnegOrthant_iff.mpr fun _ ↦ le_rfl, add_zero _⟩

/-- `Γ_f` is nonempty if and only if `f ≠ 0`. -/
theorem newtonPolyhedron_nonempty_iff [CommSemiring R] {f : MvPolynomial ι R} :
    (newtonPolyhedron f).Nonempty ↔ f ≠ 0 := by
  rw [newtonPolyhedron_eq_newtonPolytope_add_nonnegOrthant]
  refine ⟨fun ⟨_, p, hp, _, _, _⟩ ↦ MvPolynomial.newtonPolytope_nonempty_iff.mp ⟨p, hp⟩,
    fun hf ↦ ?_⟩
  obtain ⟨p, hp⟩ := MvPolynomial.newtonPolytope_nonempty_iff.mpr hf
  exact ⟨p, p, hp, 0, mem_nonnegOrthant_iff.mpr fun _ ↦ le_rfl, add_zero _⟩

/-! #### Support-Invariance Lemmas -/

/-- `newtonPolyhedron` depends only on `f.support`. -/
theorem newtonPolyhedron_eq_of_support_eq [CommSemiring R] [CommSemiring S]
    {f : MvPolynomial ι R} {g : MvPolynomial ι S} (h : f.support = g.support) :
    newtonPolyhedron f = newtonPolyhedron g := by simp only [newtonPolyhedron_def, h]

/-- `supportMin` depends only on `f.support`. -/
theorem supportMin_eq_of_support_eq [Fintype ι] [CommSemiring R] [CommSemiring S]
    {f : MvPolynomial ι R} {g : MvPolynomial ι S} (h : f.support = g.support) (a : ι → ℝ) :
    supportMin f a = supportMin g a := by
  simp only [supportMin_def, newtonPolyhedron_eq_of_support_eq h]

/-- `supportMinNat` depends only on `f.support`. -/
theorem supportMinNat_eq_of_support_eq [Fintype ι] [CommSemiring R] [CommSemiring S]
    {f : MvPolynomial ι R} {g : MvPolynomial ι S} (h : f.support = g.support) (a : ι → ℕ) :
    supportMinNat f a = supportMinNat g a := by simp only [supportMinNat_def, h]

/-- `firstMeetLocus` depends only on `f.support`. -/
theorem firstMeetLocus_eq_of_support_eq [Fintype ι] [CommSemiring R] [CommSemiring S]
    {f : MvPolynomial ι R} {g : MvPolynomial ι S} (h : f.support = g.support) (a : ι → ℝ) :
    firstMeetLocus f a = firstMeetLocus g a := by
  simp only [firstMeetLocus_def, newtonPolyhedron_eq_of_support_eq h,
    supportMin_eq_of_support_eq h]

/-- `IsProperFace` depends only on `f.support`. -/
theorem isProperFace_iff_of_support_eq [Fintype ι] [CommSemiring R] [CommSemiring S]
    {f : MvPolynomial ι R} {g : MvPolynomial ι S} (h : f.support = g.support) (τ : Set (ι → ℝ)) :
    IsProperFace f τ ↔ IsProperFace g τ := by
  simp only [isProperFace_def, newtonPolyhedron_eq_of_support_eq h]

/-- `IsFace` depends only on `f.support`. -/
theorem isFace_iff_of_support_eq [Fintype ι] [CommSemiring R] [CommSemiring S]
    {f : MvPolynomial ι R} {g : MvPolynomial ι S} (h : f.support = g.support) (τ : Set (ι → ℝ)) :
    IsFace f τ ↔ IsFace g τ := by
  simp only [isFace_def, isProperFace_iff_of_support_eq h, newtonPolyhedron_eq_of_support_eq h]

/-- `IsFacet` depends only on `f.support`. -/
theorem isFacet_iff_of_support_eq [Fintype ι] [CommSemiring R] [CommSemiring S]
    {f : MvPolynomial ι R} {g : MvPolynomial ι S} (h : f.support = g.support) (γ : Set (ι → ℝ)) :
    IsFacet f γ ↔ IsFacet g γ := by simp only [isFacet_def, isProperFace_iff_of_support_eq h]

/-- `faceCone` depends only on `f.support`. -/
theorem faceCone_eq_of_support_eq [Fintype ι] [CommSemiring R] [CommSemiring S]
    {f : MvPolynomial ι R} {g : MvPolynomial ι S} (h : f.support = g.support) (τ : Set (ι → ℝ)) :
    faceCone f τ = faceCone g τ := by simp only [faceCone_def, firstMeetLocus_eq_of_support_eq h]

/-- `closedFaceCone` depends only on `f.support`. -/
theorem closedFaceCone_eq_of_support_eq [Fintype ι] [CommSemiring R] [CommSemiring S]
    {f : MvPolynomial ι R} {g : MvPolynomial ι S} (h : f.support = g.support) (τ : Set (ι → ℝ)) :
    closedFaceCone f τ = closedFaceCone g τ := by
  simp only [closedFaceCone_def, firstMeetLocus_eq_of_support_eq h]

/-- `facetNormalSet` depends only on `f.support`. -/
theorem facetNormalSet_eq_of_support_eq [Fintype ι] [CommSemiring R] [CommSemiring S]
    {f : MvPolynomial ι R} {g : MvPolynomial ι S} (h : f.support = g.support) :
    facetNormalSet f = facetNormalSet g := by
  ext a
  simp only [mem_facetNormalSet_iff, firstMeetLocus_eq_of_support_eq h,
    isFacet_iff_of_support_eq h]

/-! #### Support Function, First Meet Locus, and Face Polynomials -/

private lemma single_mem_nonnegOrthant [DecidableEq ι] (i : ι) {t : ℝ} (ht : 0 ≤ t) :
    t • Pi.single i (1 : ℝ) ∈ nonnegOrthant ι :=
  mem_nonnegOrthant_iff.mpr fun j ↦ by by_cases h : j = i <;> simp [h, ht]

private lemma nonneg_of_dotProduct_bdd_below [Fintype ι] [CommSemiring R] {f : MvPolynomial ι R}
    (hf : f ≠ 0) {a : ι → ℝ} {c : ℝ} (hle : ∀ x ∈ newtonPolyhedron f, c ≤ dotProduct a x) :
    a ∈ nonnegOrthant ι := by
  classical
  rw [mem_nonnegOrthant_iff]
  intro i; by_contra hi; push Not at hi
  obtain ⟨x₀, hx₀⟩ := newtonPolyhedron_nonempty_iff.mpr hf
  set t : ℝ := max 0 ((c - dotProduct a x₀ - 1) / a i)
  have ht0 : 0 ≤ t := le_max_left _ _
  have hbound := hle _ (add_nonneg_mem_newtonPolyhedron hx₀ (single_mem_nonnegOrthant i ht0))
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_single, mul_one, mul_comm] at hbound
  have hmul := mul_le_mul_of_nonpos_right (le_max_right 0 ((c - dotProduct a x₀ - 1) / a i)) hi.le
  rw [div_mul_cancel₀ _ hi.ne] at hmul
  linarith

private lemma inf'_le_dotProduct_of_mem [Fintype ι] [CommSemiring R] {f : MvPolynomial ι R}
    (hf : f.support.Nonempty) {a x : ι → ℝ} (ha : a ∈ nonnegOrthant ι)
    (hx : x ∈ newtonPolyhedron f) :
    f.support.inf' hf (fun ω ↦ dotProduct a (MvPolynomial.exponentCast ω)) ≤ dotProduct a x := by
  set m := f.support.inf' hf (fun ω ↦ dotProduct a (MvPolynomial.exponentCast ω))
  rw [newtonPolyhedron_eq_newtonPolytope_add_nonnegOrthant] at hx
  rcases hx with ⟨p, hp, y, hy, rfl⟩
  rw [mem_nonnegOrthant_iff] at ha hy
  have hdot_y : 0 ≤ dotProduct a y := Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha i) (hy i)
  have hconv : Convex ℝ {z : ι → ℝ | m ≤ dotProduct a z} := fun u hu v hv s t hs ht hst ↦ by
    change m ≤ dotProduct a (s • u + t • v)
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hm : m = s * m + t * m := by rw [← add_mul, hst, one_mul]
    linarith [mul_le_mul_of_nonneg_left hu hs, mul_le_mul_of_nonneg_left hv ht]
  have hsub : f.exponentSupport ⊆ {z : ι → ℝ | m ≤ dotProduct a z} := fun _ ⟨ω, hω, h⟩ ↦
    h ▸ Finset.inf'_le (fun ω ↦ dotProduct a (MvPolynomial.exponentCast ω)) hω
  have hp' : m ≤ dotProduct a p :=
    convexHull_min hsub hconv (by rwa [← MvPolynomial.newtonPolytope_def])
  change m ≤ dotProduct a (p + y); rw [dotProduct_add]; linarith

/-- For `a ∈ (ℝ⁺)^ι` and `f ≠ 0`, `m_f(a)` equals the finite minimum of `a · ω` over `supp(f)`. -/
theorem supportMin_eq_inf' [Fintype ι] [CommSemiring R] {f : MvPolynomial ι R}
    (hf : f.support.Nonempty) {a : ι → ℝ} (ha : a ∈ nonnegOrthant ι) :
    supportMin f a = f.support.inf' hf (fun ω ↦ dotProduct a (MvPolynomial.exponentCast ω)) := by
  rw [supportMin_def]
  refine IsLeast.csInf_eq ⟨?_, fun _ ⟨x, hx, h⟩ ↦ h ▸ inf'_le_dotProduct_of_mem hf ha hx⟩
  obtain ⟨ω, hω, hωm⟩ :=
    Finset.exists_mem_eq_inf' hf (fun ω ↦ dotProduct a (MvPolynomial.exponentCast ω))
  exact ⟨MvPolynomial.exponentCast ω, exponentCast_mem_newtonPolyhedron hω, hωm.symm⟩

/-- For `f ≠ 0` and `a : ι → ℕ`, `m_f(a) = (supportMinNat f a : ℝ)`. -/
theorem supportMin_nat_eq [Fintype ι] [CommSemiring R] {f : MvPolynomial ι R}
    (hf : f ≠ 0) (a : ι → ℕ) :
    supportMin f (fun i ↦ (a i : ℝ)) = (supportMinNat f a : ℝ) := by
  have hne := MvPolynomial.support_nonempty.mpr hf
  rw [supportMin_eq_inf' hne (mem_nonnegOrthant_iff.mpr fun _ ↦ Nat.cast_nonneg _),
    supportMinNat_def, dite_eq_left hne]
  have hcast : ∀ ω : ι →₀ ℕ, dotProduct (fun i ↦ (a i : ℝ)) (MvPolynomial.exponentCast ω) =
      ((∑ i : ι, a i * ω i : ℕ) : ℝ) := fun ω ↦ by
    simp only [dotProduct, MvPolynomial.exponentCast_apply, Nat.cast_sum, Nat.cast_mul]
  refine le_antisymm ?_ (Finset.le_inf' hne _ fun ω hω ↦ ?_)
  · obtain ⟨ω, hω, hωm⟩ := Finset.exists_mem_eq_inf' hne (fun ω ↦ ∑ i : ι, a i * ω i)
    rw [hωm, ← hcast]; exact Finset.inf'_le _ hω
  · rw [hcast]; exact Nat.cast_le.mpr (Finset.inf'_le (fun ω ↦ ∑ i : ι, a i * ω i) hω)

/-- `supportMinNat f a ≤ ∑ i, a i * ω i` for `ω ∈ f.support`. -/
theorem supportMinNat_le_sum [Fintype ι] [CommSemiring R] {f : MvPolynomial ι R}
    (a : ι → ℕ) {ω : ι →₀ ℕ} (hω : ω ∈ f.support) :
    supportMinNat f a ≤ ∑ i : ι, a i * ω i := by
  rw [supportMinNat_def, dite_eq_left ⟨ω, hω⟩]
  exact Finset.inf'_le (fun ω ↦ ∑ i : ι, a i * ω i) hω

/-- For `a ∈ (ℝ⁺)^ι` and `x ∈ Γ_f`, `m_f(a) ≤ a · x`. -/
theorem supportMin_le_dotProduct [Fintype ι] [CommSemiring R] {f : MvPolynomial ι R}
    {a x : ι → ℝ} (ha : a ∈ nonnegOrthant ι) (hx : x ∈ newtonPolyhedron f) :
    supportMin f a ≤ dotProduct a x := by
  have hne := MvPolynomial.support_nonempty.mpr (newtonPolyhedron_nonempty_iff.mp ⟨x, hx⟩)
  rw [supportMin_eq_inf' hne ha]; exact inf'_le_dotProduct_of_mem hne ha hx

/-- For `f ≠ 0` and `a ∈ (ℝ⁺)^ι`, `F_f(a)` is nonempty. -/
theorem firstMeetLocus_nonempty_of_nonneg [Fintype ι] [CommSemiring R] {f : MvPolynomial ι R}
    (hf : f ≠ 0) {a : ι → ℝ} (ha : a ∈ nonnegOrthant ι) : (firstMeetLocus f a).Nonempty := by
  have hne := MvPolynomial.support_nonempty.mpr hf
  obtain ⟨ω, hω, hωm⟩ :=
    Finset.exists_mem_eq_inf' hne (fun ω ↦ dotProduct a (MvPolynomial.exponentCast ω))
  exact ⟨MvPolynomial.exponentCast ω, mem_firstMeetLocus_iff.mpr
    ⟨exponentCast_mem_newtonPolyhedron hω, by rw [supportMin_eq_inf' hne ha, hωm]⟩⟩

/-- Every first meet locus `F_f(a)` is convex. -/
theorem convex_firstMeetLocus [Fintype ι] [CommSemiring R]
    (f : MvPolynomial ι R) (a : ι → ℝ) : Convex ℝ (firstMeetLocus f a) := by
  intro x hx y hy s t hs ht hst
  rw [mem_firstMeetLocus_iff] at hx hy ⊢
  refine ⟨convex_newtonPolyhedron f hx.1 hy.1 hs ht hst, ?_⟩
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hx.2, hy.2,
    ← add_mul, hst, one_mul]

/-- `F_f(0) = Γ_f` for `f ≠ 0`. -/
theorem firstMeetLocus_zero [Fintype ι] [CommSemiring R] {f : MvPolynomial ι R} (hf : f ≠ 0) :
    firstMeetLocus f 0 = newtonPolyhedron f := by
  have h0 : (0 : ι → ℝ) ∈ nonnegOrthant ι := mem_nonnegOrthant_iff.mpr fun _ ↦ le_rfl
  have hmin : supportMin f 0 = 0 := by
    rw [supportMin_eq_inf' (MvPolynomial.support_nonempty.mpr hf) h0]; simp [Finset.inf'_const]
  ext x; simp only [mem_firstMeetLocus_iff, zero_dotProduct, hmin, and_true]

/-- Positive scaling of the weight vector preserves `F_f(a)`. -/
theorem firstMeetLocus_smul [Fintype ι] [CommSemiring R] (f : MvPolynomial ι R)
    {t : ℝ} (ht : 0 < t) (a : ι → ℝ) : firstMeetLocus f (t • a) = firstMeetLocus f a := by
  have hmin : supportMin f (t • a) = t * supportMin f a := by
    rw [supportMin_def, supportMin_def]
    have himg : (fun x ↦ dotProduct (t • a) x) '' newtonPolyhedron f =
        t • ((fun x ↦ dotProduct a x) '' newtonPolyhedron f) := by
      ext r; simp only [Set.mem_image, Set.mem_smul_set, smul_eq_mul, smul_dotProduct]
      exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨_, ⟨x, hx, rfl⟩, h⟩, fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ ⟨x, hx, h⟩⟩
    rw [himg, Real.sInf_smul_of_nonneg ht.le, smul_eq_mul]
  ext x
  simp only [mem_firstMeetLocus_iff, smul_dotProduct, smul_eq_mul, hmin,
    mul_eq_mul_left_iff, ht.ne', or_false]

/-- If `F_f(a) ∩ F_f(b)` is nonempty for `a, b ∈ (ℝ⁺)^ι`, then `m_f(a + b) = m_f(a) + m_f(b)`. -/
theorem supportMin_add_eq_of_inter_nonempty [Fintype ι] [CommSemiring R]
    {f : MvPolynomial ι R} {a b : ι → ℝ} (ha : a ∈ nonnegOrthant ι) (hb : b ∈ nonnegOrthant ι)
    (hne : (firstMeetLocus f a ∩ firstMeetLocus f b).Nonempty) :
    supportMin f (a + b) = supportMin f a + supportMin f b := by
  rcases hne with ⟨x₀, hx₀a, hx₀b⟩; rw [mem_firstMeetLocus_iff] at hx₀a hx₀b
  have hab : a + b ∈ nonnegOrthant ι := mem_nonnegOrthant_iff.mpr fun i ↦
    add_nonneg (mem_nonnegOrthant_iff.mp ha i) (mem_nonnegOrthant_iff.mp hb i)
  refine le_antisymm
    ((supportMin_le_dotProduct hab hx₀a.1).trans_eq (by rw [add_dotProduct, hx₀a.2, hx₀b.2])) ?_
  obtain ⟨y, hy⟩ := firstMeetLocus_nonempty_of_nonneg
    (newtonPolyhedron_nonempty_iff.mp ⟨x₀, hx₀a.1⟩) hab
  rw [mem_firstMeetLocus_iff] at hy; rw [← hy.2, add_dotProduct]
  exact add_le_add (supportMin_le_dotProduct ha hy.1) (supportMin_le_dotProduct hb hy.1)

/-- If `F_f(a) ∩ F_f(b)` is nonempty for `a, b ∈ (ℝ⁺)^ι`, then `F_f(a + b) = F_f(a) ∩ F_f(b)`. -/
theorem firstMeetLocus_add_eq_inter [Fintype ι] [CommSemiring R]
    {f : MvPolynomial ι R} {a b : ι → ℝ} (ha : a ∈ nonnegOrthant ι) (hb : b ∈ nonnegOrthant ι)
    (hne : (firstMeetLocus f a ∩ firstMeetLocus f b).Nonempty) :
    firstMeetLocus f (a + b) = firstMeetLocus f a ∩ firstMeetLocus f b := by
  have hmin := supportMin_add_eq_of_inter_nonempty ha hb hne
  ext x; simp only [mem_firstMeetLocus_iff, Set.mem_inter_iff, add_dotProduct, hmin]
  constructor
  · rintro ⟨hx, h⟩
    have h1 := supportMin_le_dotProduct ha hx; have h2 := supportMin_le_dotProduct hb hx
    exact ⟨⟨hx, by linarith⟩, ⟨hx, by linarith⟩⟩
  · rintro ⟨⟨hx, h1⟩, ⟨_, h2⟩⟩; exact ⟨hx, by linarith⟩

/-- For `f ≠ 0`, `τ` is a proper face of `Γ_f` iff `τ = F_f(a)` for some nonzero `a ∈ (ℝ⁺)^ι`. -/
theorem isProperFace_iff_exists_firstMeetLocus [Fintype ι] [CommSemiring R]
    {f : MvPolynomial ι R} (hf : f ≠ 0) {τ : Set (ι → ℝ)} :
    IsProperFace f τ ↔ ∃ a ∈ nonnegOrthant ι, a ≠ 0 ∧ τ = firstMeetLocus f a := by
  rw [isProperFace_def]
  refine ⟨fun ⟨⟨x₁, hx₁⟩, a, c, ha0, hle, hτ⟩ ↦ ?_,
    fun ⟨a, ha, ha0, h⟩ ↦ h ▸ ⟨firstMeetLocus_nonempty_of_nonneg hf ha, a, supportMin f a, ha0,
      fun _ hx ↦ supportMin_le_dotProduct ha hx, firstMeetLocus_def f a⟩⟩
  have ha := nonneg_of_dotProduct_bdd_below hf hle; rw [hτ] at hx₁
  have hc : supportMin f a = c := le_antisymm (hx₁.2 ▸ supportMin_le_dotProduct ha hx₁.1)
    (by obtain ⟨y, hy⟩ := firstMeetLocus_nonempty_of_nonneg hf ha
        rw [mem_firstMeetLocus_iff] at hy; exact hy.2 ▸ hle y hy.1)
  exact ⟨a, ha, ha0, by rw [hτ, firstMeetLocus_def, hc]⟩

/-- The face polynomial for `Γ_f` is `f`. -/
theorem facePoly_newtonPolyhedron [CommSemiring R] (f : MvPolynomial ι R) :
    facePoly f (newtonPolyhedron f) = f := by
  ext ω; rw [coeff_facePoly]
  by_cases hω : ω ∈ f.support
  · simp [exponentCast_mem_newtonPolyhedron hω]
  · simp [MvPolynomial.notMem_support_iff.mp hω]

/-- Restricting a face polynomial to a subset of `F_f(a)` recovers `facePoly f τ`. -/
theorem facePoly_eq_of_subset_firstMeetLocus [Fintype ι] [CommSemiring R]
    (f : MvPolynomial ι R) {a : ι → ℝ} {τ : Set (ι → ℝ)} (hτ : τ ⊆ firstMeetLocus f a) :
    facePoly (facePoly f (firstMeetLocus f a)) τ = facePoly f τ := by
  classical
  ext ω; rw [coeff_facePoly, coeff_facePoly, coeff_facePoly]
  by_cases hω : MvPolynomial.exponentCast ω ∈ τ <;> simp [hω, fun h ↦ hτ h]

private lemma dotProduct_natCast_exponentCast [Fintype ι] (a : ι → ℕ) (ω : ι →₀ ℕ) :
    dotProduct (fun i ↦ (a i : ℝ)) (MvPolynomial.exponentCast ω) =
      ((∑ i : ι, a i * ω i : ℕ) : ℝ) := by
  simp only [dotProduct, MvPolynomial.exponentCast_apply, Nat.cast_sum, Nat.cast_mul]

/-- Scaling the variables of `f_τ` by `(π^{a_i})` multiplies `f_τ` by `π^{m_f(a)}` for
`a ∈ Δ̄_{f,τ}`. -/
theorem monomialScale_facePoly_eq_C_mul [Fintype ι] [CommRing R]
    (π : R) {f : MvPolynomial ι R} (hf : f ≠ 0) {τ : Set (ι → ℝ)} {a : ι → ℕ}
    (ha : (fun i ↦ (a i : ℝ)) ∈ closedFaceCone f τ) :
    monomialScale π a (facePoly f τ) =
      MvPolynomial.C (π ^ supportMinNat f a) * facePoly f τ := by
  classical
  ext ω; rw [coeff_monomialScale, MvPolynomial.coeff_C_mul, coeff_facePoly]
  by_cases hω : MvPolynomial.exponentCast ω ∈ τ
  · simp only [hω, ↓reduceIte]
    have hmem := mem_firstMeetLocus_iff.mp ((mem_closedFaceCone_iff.mp ha).2 hω)
    have hdot : ((∑ i : ι, a i * ω i : ℕ) : ℝ) = (supportMinNat f a : ℝ) := by
      rw [← dotProduct_natCast_exponentCast, hmem.2, supportMin_nat_eq hf a]
    rw [Nat.cast_inj.mp hdot]
  · simp [hω]

/-- Diagonal monomial scaling `f(π^{∑ k_i a_i} x)` factors out `π^{∑ k_i m_f(a_i)}` times
`f_τ + π^M h` whenever `τ = ⋂_i F_f(a_i)` and `k_i ≥ M` for all `i`. -/
theorem monomialScale_eq_facePoly_add_pow [Fintype ι] [CommRing R]
    (π : R) {f : MvPolynomial ι R} (hf : f ≠ 0) {u : ℕ}
    (a : Fin u → ι → ℕ) {τ : Set (ι → ℝ)}
    (hτ : τ = ⋂ i : Fin u, firstMeetLocus f (fun r ↦ (a i r : ℝ)))
    {M : ℕ} {k : Fin u → ℕ} (hk : ∀ i, M ≤ k i) :
    ∃ h : MvPolynomial ι R,
      monomialScale π (fun r ↦ ∑ i, k i * a i r) f =
        MvPolynomial.C (π ^ (∑ i, k i * supportMinNat f (a i))) *
          (facePoly f τ + MvPolynomial.C (π ^ M) * h) := by
  classical
  set e₀ : ℕ := ∑ i : Fin u, k i * supportMinNat f (a i)
  let cfun : (ι →₀ ℕ) → R := fun ω ↦
    π ^ ((∑ r : ι, (∑ i : Fin u, k i * a i r) * ω r) - (e₀ + M)) * f.coeff ω
  refine ⟨∑ ω ∈ f.support.filter (fun ω ↦ MvPolynomial.exponentCast ω ∉ τ),
    MvPolynomial.monomial ω (cfun ω), ?_⟩
  ext ω
  rw [coeff_monomialScale, MvPolynomial.coeff_C_mul, AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply, coeff_facePoly, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  have hswap : ∑ r : ι, (∑ i : Fin u, k i * a i r) * ω r =
      ∑ i : Fin u, k i * ∑ r : ι, a i r * ω r := by
    trans ∑ r : ι, ∑ i : Fin u, k i * (a i r * ω r)
    · exact Finset.sum_congr rfl fun r _ ↦ by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
    · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
  have hsum0 : ∀ (h : ω ∉ f.support.filter (fun b ↦ MvPolynomial.exponentCast b ∉ τ)),
      ∑ b ∈ f.support.filter (fun b ↦ MvPolynomial.exponentCast b ∉ τ),
        (if b = ω then cfun b else 0) = 0 := fun h ↦
    Finset.sum_eq_zero fun b hb ↦ by simp [show b ≠ ω from fun heq ↦ h (heq ▸ hb)]
  by_cases hωsupp : ω ∈ f.support
  · by_cases hωτ : MvPolynomial.exponentCast ω ∈ τ
    · have hexp : ∑ r : ι, (∑ i : Fin u, k i * a i r) * ω r = e₀ := by
        rw [hswap]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hmem := mem_firstMeetLocus_iff.mp (Set.mem_iInter.mp (hτ ▸ hωτ) i)
        have hdot : ((∑ r : ι, a i r * ω r : ℕ) : ℝ) = (supportMinNat f (a i) : ℝ) := by
          rw [← dotProduct_natCast_exponentCast, hmem.2, supportMin_nat_eq hf (a i)]
        rw [Nat.cast_inj.mp hdot]
      rw [hsum0 (fun h ↦ (Finset.mem_filter.mp h).2 hωτ)]; simp [hωτ, hexp]
    · have hsing : ∑ b ∈ f.support.filter (fun b ↦ MvPolynomial.exponentCast b ∉ τ),
          (if b = ω then cfun b else 0) = cfun ω := by
        rw [Finset.sum_eq_single ω]
        · simp
        · intro _ _ hb; simp [hb]
        · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hωsupp, hωτ⟩) hnot
      have hge : e₀ + M ≤ ∑ r : ι, (∑ i : Fin u, k i * a i r) * ω r := by
        rw [hτ, Set.mem_iInter] at hωτ; push Not at hωτ; obtain ⟨i₀, hi₀⟩ := hωτ
        have hstrict : supportMinNat f (a i₀) + 1 ≤ ∑ r : ι, a i₀ r * ω r := by
          have hle := supportMinNat_le_sum (a i₀) hωsupp
          have hne_eq : ∑ r : ι, a i₀ r * ω r ≠ supportMinNat f (a i₀) := fun heq ↦ hi₀ <|
            mem_firstMeetLocus_iff.mpr ⟨exponentCast_mem_newtonPolyhedron hωsupp,
              by rw [supportMin_nat_eq hf (a i₀), dotProduct_natCast_exponentCast, heq]⟩
          omega
        rw [hswap]
        calc e₀ + M ≤ e₀ + k i₀ := Nat.add_le_add_left (hk i₀) _
          _ = ∑ i : Fin u, (k i * supportMinNat f (a i) + if i = i₀ then k i₀ else 0) := by
              rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i₀]; simp [e₀]
          _ ≤ ∑ i : Fin u, k i * ∑ r : ι, a i r * ω r := Finset.sum_le_sum fun i _ ↦ by
              by_cases hi : i = i₀
              · subst hi; simp only [↓reduceIte]
                have := Nat.mul_le_mul_left (k i) hstrict; linarith
              · simp only [hi, ↓reduceIte, add_zero]
                exact Nat.mul_le_mul_left _ (supportMinNat_le_sum (a i) hωsupp)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hωτ), hsing, zero_add]
      dsimp only [cfun]; rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, Nat.add_sub_of_le hge]
  · rw [hsum0 (fun h ↦ hωsupp (Finset.mem_filter.mp h).1)]
    simp [MvPolynomial.notMem_support_iff.mp hωsupp]

end BasicNewtonPolyhedron

/-! ### Part 2: Rational H-Representation, Facets, and Denef--Hoornaert Lemma 1 -/

section RationalHRepAndDenefHoornaert

variable {ι R : Type*}

private def natVecToReal (a : ι → ℕ) : ι → ℝ := fun i ↦ (a i : ℝ)

private def dotLin [Fintype ι] (a : ι → ℝ) : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun v := dotProduct a v
  map_add' u v := dotProduct_add a u v
  map_smul' r v := by simp [dotProduct_smul]

private def IsIrredHRep [Fintype ι] [CommSemiring R]
    (f : MvPolynomial ι R) (F : Finset (ι → ℕ)) : Prop :=
  (∀ a ∈ F, IsPrimitiveNatVec a) ∧
  newtonPolyhedron f =
    {x : ι → ℝ | ∀ a ∈ F, supportMin f (natVecToReal a) ≤ dotProduct (natVecToReal a) x} ∧
  ∀ a ∈ F, ∃ x : ι → ℝ,
    (∀ b ∈ F, b ≠ a → supportMin f (natVecToReal b) ≤ dotProduct (natVecToReal b) x) ∧
    dotProduct (natVecToReal a) x < supportMin f (natVecToReal a)

private lemma natVecToReal_mem_nonnegOrthant (a : ι → ℕ) : natVecToReal a ∈ nonnegOrthant ι :=
  mem_nonnegOrthant_iff.mpr fun _ ↦ Nat.cast_nonneg _

private lemma natVecToReal_ne_zero_of_primitive [Fintype ι] {a : ι → ℕ}
    (ha : IsPrimitiveNatVec a) : natVecToReal a ≠ 0 := fun h0 ↦ by
  rw [isPrimitiveNatVec_def] at ha
  have : Finset.univ.gcd a = 0 :=
    Finset.gcd_eq_zero_iff.mpr fun i _ ↦ Nat.cast_eq_zero.mp (congr_fun h0 i)
  omega

private lemma exists_pos_coord_of_nonneg_ne_zero {w : ι → ℝ} (hw : w ∈ nonnegOrthant ι)
    (hne : w ≠ 0) : ∃ i : ι, 0 < w i := by
  by_contra hall; push Not at hall
  exact hne (funext fun i ↦ le_antisymm (hall i) (mem_nonnegOrthant_iff.mp hw i))

private lemma exists_pos_eps_add_smul {α : Type*} (S : Finset α) {g : α → ℝ}
    (hg : ∀ b ∈ S, 0 < g b) (h : α → ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ b ∈ S, 0 ≤ g b + ε * h b := by
  classical
  let T : Finset ℝ := insert 1 (S.image fun b ↦ g b / (|h b| + 1))
  have hTne : T.Nonempty := ⟨1, Finset.mem_insert_self 1 _⟩
  have hpos : 0 < T.min' hTne := by
    rw [Finset.lt_min'_iff]; intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact zero_lt_one
    · rcases Finset.mem_image.mp hr' with ⟨b, hb, rfl⟩; exact div_pos (hg b hb) (by positivity)
  refine ⟨T.min' hTne, hpos, fun b hb ↦ ?_⟩
  have hle : T.min' hTne ≤ g b / (|h b| + 1) :=
    Finset.min'_le T _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨b, hb, rfl⟩))
  have hprod := (le_div_iff₀ (by positivity : 0 < |h b| + 1)).mp hle
  nlinarith [neg_abs_le (h b)]

private lemma vectorSpan_firstMeetLocus_le_ker [Fintype ι] [CommSemiring R]
    (f : MvPolynomial ι R) (a : ι → ℝ) :
    vectorSpan ℝ (firstMeetLocus f a) ≤ LinearMap.ker (dotLin a) := by
  rw [vectorSpan_def, Submodule.span_le]
  rintro _ ⟨x, hx, y, hy, rfl⟩; rw [mem_firstMeetLocus_iff] at hx hy
  change dotProduct a (x - y) = 0; rw [dotProduct_sub, hx.2, hy.2, sub_self]

private lemma eq_of_isPrimitiveNatVec_smul [Fintype ι] {a b : ι → ℕ}
    (ha : IsPrimitiveNatVec a) (hb : IsPrimitiveNatVec b) {t : ℝ}
    (h : natVecToReal b = t • natVecToReal a) : b = a := by
  obtain ⟨i₀, hi₀R⟩ := exists_pos_coord_of_nonneg_ne_zero (natVecToReal_mem_nonnegOrthant a)
    (natVecToReal_ne_zero_of_primitive ha)
  rw [isPrimitiveNatVec_def] at ha hb
  have hi₀_eq : (b i₀ : ℝ) = t * (a i₀ : ℝ) := congr_fun h i₀
  have hcross : ∀ i : ι, b i * a i₀ = a i * b i₀ := fun i ↦ (Nat.cast_inj (R := ℝ)).mp <| by
    have hi : (b i : ℝ) = t * (a i : ℝ) := congr_fun h i
    rw [Nat.cast_mul, Nat.cast_mul, hi, hi₀_eq]; ring
  have hgcd : Finset.univ.gcd b * a i₀ = Finset.univ.gcd a * b i₀ := by
    have h1 : Finset.univ.gcd (fun i : ι ↦ b i * a i₀) = Finset.univ.gcd b * a i₀ := by
      simpa using (Finset.gcd_mul_right (s := (Finset.univ : Finset ι)) (f := b) (a := a i₀))
    have h2 : Finset.univ.gcd (fun i : ι ↦ a i * b i₀) = Finset.univ.gcd a * b i₀ := by
      simpa using (Finset.gcd_mul_right (s := (Finset.univ : Finset ι)) (f := a) (a := b i₀))
    rw [← h1, ← h2]; exact Finset.gcd_congr rfl fun i _ ↦ hcross i
  rw [ha, hb, one_mul, one_mul] at hgcd
  have ht1 : t = 1 := by
    have : (a i₀ : ℝ) = t * (a i₀ : ℝ) := by simpa [hgcd] using hi₀_eq
    linarith [(mul_eq_zero.mp (by linarith : (t - 1) * (a i₀ : ℝ) = 0)).resolve_right hi₀R.ne']
  exact funext fun i ↦ by simpa [natVecToReal, ht1] using congr_fun h i

private lemma exists_smul_of_dotProduct_ker_le [Fintype ι] {a w : ι → ℝ}
    (ha : a ≠ 0) (hker : ∀ v : ι → ℝ, dotProduct a v = 0 → dotProduct w v = 0) :
    ∃ t : ℝ, w = t • a := by
  classical
  have hne : ∃ i₀ : ι, a i₀ ≠ 0 := by by_contra h; push Not at h; exact ha (funext h)
  obtain ⟨i₀, hi₀⟩ := hne
  refine ⟨w i₀ / a i₀, funext fun j ↦ ?_⟩
  let v : ι → ℝ := a i₀ • Pi.single j 1 - a j • Pi.single i₀ 1
  have hv : dotProduct w v = 0 := hker v (by
    rw [show v = _ from rfl, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, dotProduct_single, dotProduct_single, mul_one, mul_one]; ring)
  rw [show v = _ from rfl, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, dotProduct_single, dotProduct_single, mul_one, mul_one] at hv
  simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hi₀]; linarith

private lemma nonnegOrthant_eq_pointedCone_hull [Fintype ι] [DecidableEq ι] :
    nonnegOrthant ι =
      (PointedCone.hull ℝ
        ((Finset.univ.image fun i : ι ↦ Pi.single i (1 : ℝ) : Finset (ι → ℝ)) :
          Set (ι → ℝ)) : Set (ι → ℝ)) := by
  ext x; constructor
  · intro hx; rw [mem_nonnegOrthant_iff] at hx
    have hsum : x = ∑ i : ι, (⟨x i, hx i⟩ : ℝ≥0) • Pi.single i (1 : ℝ) :=
      funext fun j ↦ by simp [Finset.sum_apply, Pi.single_apply]
    rw [hsum]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  · intro hx
    let K : PointedCone ℝ (ι → ℝ) :=
      { carrier := nonnegOrthant ι
        add_mem' := fun hu hv ↦ mem_nonnegOrthant_iff.mpr fun i ↦
          add_nonneg (mem_nonnegOrthant_iff.mp hu i) (mem_nonnegOrthant_iff.mp hv i)
        zero_mem' := mem_nonnegOrthant_iff.mpr fun _ ↦ le_rfl
        smul_mem' := fun c _ hu ↦ mem_nonnegOrthant_iff.mpr fun i ↦
          mul_nonneg c.2 (mem_nonnegOrthant_iff.mp hu i) }
    have hle : PointedCone.hull ℝ
        ((Finset.univ.image fun i : ι ↦ Pi.single i (1 : ℝ) : Finset (ι → ℝ)) :
          Set (ι → ℝ)) ≤ K := Submodule.span_le.mpr fun _ hy ↦ by
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨i, _, rfl⟩
      change Pi.single i (1 : ℝ) ∈ nonnegOrthant ι
      simpa only [one_smul] using single_mem_nonnegOrthant i zero_le_one
    exact hle hx

private lemma isRationalPolyhedron_newtonPolyhedron [Finite ι] [CommSemiring R]
    (f : MvPolynomial ι R) :
    TauCeti.IsRationalPolyhedron (Pi.isIntegralLatticeInt ι) (newtonPolyhedron f) := by
  classical
  have := Fintype.ofFinite ι
  let V : Finset (ι → ℝ) := f.support.image MvPolynomial.exponentCast
  let Rset : Finset (ι → ℝ) := Finset.univ.image fun i : ι ↦ Pi.single i (1 : ℝ)
  have hV : (V : Set (ι → ℝ)) ⊆ ratPoints ι := fun _ hx ↦ by
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨ω, _, rfl⟩
    exact mem_ratPoints_iff.mpr fun i ↦ ⟨(ω i : ℚ), by simp [MvPolynomial.exponentCast_apply]⟩
  have hR : (Rset : Set (ι → ℝ)) ⊆ ratPoints ι := fun _ hx ↦ by
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨i, _, rfl⟩
    exact mem_ratPoints_iff.mpr fun j ↦ by
      by_cases h : j = i <;> [exact ⟨1, by simp [h]⟩; exact ⟨0, by simp [h]⟩]
  have hVeq : (V : Set (ι → ℝ)) = f.exponentSupport := by
    ext x; simp [V, MvPolynomial.mem_exponentSupport_iff]
  rw [newtonPolyhedron_eq_newtonPolytope_add_nonnegOrthant, MvPolynomial.newtonPolytope_def,
    ← hVeq, nonnegOrthant_eq_pointedCone_hull]
  exact isRationalPolyhedron_convexHull_add_cone hV hR

private lemma exists_primitive_HRep [Fintype ι] [CommSemiring R] {f : MvPolynomial ι R}
    (hf : f ≠ 0) :
    ∃ G : Finset (ι → ℕ), (∀ a ∈ G, IsPrimitiveNatVec a) ∧ newtonPolyhedron f =
      {x : ι → ℝ | ∀ a ∈ G, supportMin f (natVecToReal a) ≤ dotProduct (natVecToReal a) x} := by
  classical
  obtain ⟨k, A, b, hP⟩ :=
    isRationalPolyhedron_iff_exists_int_matrix.mp (isRationalPolyhedron_newtonPolyhedron f)
  have hmem : ∀ x : ι → ℝ, x ∈ newtonPolyhedron f ↔
      ∀ j : Fin k, ((-b j : ℤ) : ℝ) ≤ dotProduct (fun i ↦ ((-A j i : ℤ) : ℝ)) x := fun x ↦ by
    rw [hP, Matrix.mem_halfspacePolyhedron_iff, Pi.le_def]
    refine forall_congr' fun j ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Int.cast_neg, neg_mul,
      Finset.sum_neg_distrib, neg_le_neg_iff]
  have hnonneg : ∀ (j : Fin k) (i : ι), 0 ≤ -A j i := fun j i ↦ by
    exact_mod_cast mem_nonnegOrthant_iff.mp
      (nonneg_of_dotProduct_bdd_below hf fun x hx ↦ (hmem x).mp hx j) i
  let a₀ : Fin k → ι → ℕ := fun j i ↦ (-A j i).toNat
  have ha₀_cast : ∀ (j : Fin k) (i : ι), (a₀ j i : ℝ) = ((-A j i : ℤ) : ℝ) := fun j i ↦ by
    exact_mod_cast Int.toNat_of_nonneg (hnonneg j i)
  let d : Fin k → ℕ := fun j ↦ Finset.univ.gcd (a₀ j)
  let a : Fin k → ι → ℕ := fun j i ↦ a₀ j i / d j
  have ha_prim : ∀ j : Fin k, d j ≠ 0 → IsPrimitiveNatVec (a j) := fun j hd ↦ by
    rw [isPrimitiveNatVec_def]
    have h1 : Finset.univ.gcd (fun i : ι ↦ a j i * d j) = Finset.univ.gcd (a j) * d j := by
      simpa using (Finset.gcd_mul_right (s := (Finset.univ : Finset ι)) (f := a j) (a := d j))
    have hgcd : Finset.univ.gcd (a j) * d j = d j :=
      h1.symm.trans (Finset.gcd_congr rfl fun i _ ↦
        Nat.div_mul_cancel (Finset.gcd_dvd (Finset.mem_univ i)))
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hd) (by simpa using hgcd)
  let G : Finset (ι → ℕ) := (Finset.univ.filter fun j : Fin k ↦ d j ≠ 0).image a
  refine ⟨G, fun _ hu ↦ by rcases Finset.mem_image.mp hu with ⟨j, hj, rfl⟩
                           exact ha_prim j (Finset.mem_filter.mp hj).2, ?_⟩
  ext x; simp only [Set.mem_ofPred_eq]
  refine ⟨fun hx u _ ↦ supportMin_le_dotProduct (natVecToReal_mem_nonnegOrthant u) hx, fun hx ↦ ?_⟩
  rw [hmem]; intro j
  have hdot_eq : ∀ y, dotProduct (fun i ↦ ((-A j i : ℤ) : ℝ)) y =
      dotProduct (natVecToReal (a₀ j)) y := fun y ↦ by
    simp only [dotProduct, natVecToReal, ha₀_cast]
  rw [hdot_eq x]
  by_cases hd : d j = 0
  · obtain ⟨x₀, hx₀⟩ := newtonPolyhedron_nonempty_iff.mpr hf
    have h0 : ∀ y, dotProduct (natVecToReal (a₀ j)) y = 0 := fun y ↦ by
      simp [dotProduct, natVecToReal, fun i ↦ Finset.gcd_eq_zero_iff.mp hd i (Finset.mem_univ i)]
    have hx0j := (hmem x₀).mp hx₀ j; rw [hdot_eq x₀, h0 x₀] at hx0j; rwa [h0 x]
  · have hscale : ∀ y : ι → ℝ,
        dotProduct (natVecToReal (a₀ j)) y = (d j : ℝ) * dotProduct (natVecToReal (a j)) y := by
      intro y; rw [dotProduct, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hR : (a₀ j i : ℝ) = (d j : ℝ) * (a j i : ℝ) := by
        exact_mod_cast (by rw [mul_comm]; exact (Nat.div_mul_cancel
          (Finset.gcd_dvd (Finset.mem_univ i))).symm : a₀ j i = d j * a j i)
      simp only [natVecToReal, hR, mul_assoc]
    obtain ⟨y, hy⟩ := firstMeetLocus_nonempty_of_nonneg hf (natVecToReal_mem_nonnegOrthant (a j))
    rw [mem_firstMeetLocus_iff] at hy
    have hyj := (hmem y).mp hy.1 j; rw [hdot_eq y, hscale y, hy.2] at hyj; rw [hscale x]
    exact hyj.trans (mul_le_mul_of_nonneg_left
      (hx (a j) (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hd⟩, rfl⟩))
      (Nat.cast_nonneg _))

private lemma exists_irredHRep [Fintype ι] [CommSemiring R] {f : MvPolynomial ι R} (hf : f ≠ 0) :
    ∃ F : Finset (ι → ℕ), IsIrredHRep f F := by
  classical
  suffices h : ∀ n : ℕ, ∀ G : Finset (ι → ℕ), G.card ≤ n → (∀ a ∈ G, IsPrimitiveNatVec a) →
      newtonPolyhedron f =
        {x : ι → ℝ | ∀ a ∈ G, supportMin f (natVecToReal a) ≤ dotProduct (natVecToReal a) x} →
      ∃ F : Finset (ι → ℕ), IsIrredHRep f F by
    obtain ⟨G, hp, hE⟩ := exists_primitive_HRep hf; exact h G.card G le_rfl hp hE
  intro n; induction n with
  | zero =>
    intro G hc hp hE
    have hG0 : G = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hc)
    subst hG0; exact ⟨∅, hp, hE, fun _ ha ↦ absurd ha (Finset.notMem_empty _)⟩
  | succ n ih =>
    intro G hc hp hE
    by_cases hi : ∀ a ∈ G, ∃ x : ι → ℝ,
        (∀ b ∈ G, b ≠ a → supportMin f (natVecToReal b) ≤ dotProduct (natVecToReal b) x) ∧
        dotProduct (natVecToReal a) x < supportMin f (natVecToReal a)
    · exact ⟨G, hp, hE, hi⟩
    · push Not at hi; obtain ⟨a, haG, ha_red⟩ := hi
      refine ih (G.erase a) (by have := Finset.card_erase_lt_of_mem haG; omega)
        (fun b hb ↦ hp b (Finset.mem_of_mem_erase hb)) ?_
      rw [hE]; ext x; simp only [Set.mem_ofPred_eq, Finset.mem_erase]
      exact ⟨fun hx b hb ↦ hx b hb.2, fun hx b hb ↦
        if hba : b = a then hba ▸ ha_red x fun c hc hca ↦ hx c ⟨hca, hc⟩ else hx b ⟨hba, hb⟩⟩

private lemma farkas_of_HRep [Fintype ι] [CommSemiring R] {f : MvPolynomial ι R} (hf : f ≠ 0)
    {F : Finset (ι → ℕ)} (hF : IsIrredHRep f F) {w : ι → ℝ} (hw : w ∈ nonnegOrthant ι) :
    ∃ u : F → ℝ, (∀ b, 0 ≤ u b) ∧ w = ∑ b : F, u b • natVecToReal b.1 ∧
      supportMin f w = ∑ b : F, u b * supportMin f (natVecToReal b.1) ∧
      ∀ b : F, 0 < u b → firstMeetLocus f w ⊆ firstMeetLocus f (natVecToReal b.1) := by
  let A : Matrix F ι ℝ := Matrix.of fun b i ↦ -(b.1 i : ℝ)
  let bvec : F → ℝ := fun b ↦ -supportMin f (natVecToReal b.1)
  have hsys : ∀ x : ι → ℝ, A *ᵥ x ≤ bvec ↔ x ∈ newtonPolyhedron f := fun x ↦ by
    rw [hF.2.1, Pi.le_def]
    simp only [Set.mem_ofPred_eq, A, bvec, Matrix.mulVec, dotProduct, Matrix.of_apply,
      neg_mul, Finset.sum_neg_distrib, neg_le_neg_iff, natVecToReal]
    exact ⟨fun h a ha ↦ h ⟨a, ha⟩, fun h b ↦ h b.1 b.2⟩
  obtain ⟨x₀, hx₀⟩ := newtonPolyhedron_nonempty_iff.mpr hf
  obtain ⟨u, hu0, hu_eq, hu_le⟩ := (Matrix.farkas_affine ⟨x₀, (hsys x₀).mpr hx₀⟩ (-w)
    (-supportMin f w)).mp fun x hx ↦ by
      rw [neg_dotProduct, neg_le_neg_iff]; exact supportMin_le_dotProduct hw ((hsys x).mp hx)
  have hw_eq : w = ∑ b : F, u b • natVecToReal b.1 := funext fun i ↦ by
    have hi := congr_fun hu_eq i
    simp only [A, Matrix.mulVec, Matrix.transpose_apply, Matrix.of_apply, dotProduct,
      neg_mul, Finset.sum_neg_distrib, Pi.neg_apply, neg_inj] at hi
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, natVecToReal]
    rw [← hi]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hsum_ge : supportMin f w ≤ ∑ b : F, u b * supportMin f (natVecToReal b.1) := by
    simpa only [bvec, dotProduct, mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff] using hu_le
  obtain ⟨y, hy⟩ := firstMeetLocus_nonempty_of_nonneg hf hw; rw [mem_firstMeetLocus_iff] at hy
  have hsum_le : ∑ b : F, u b * supportMin f (natVecToReal b.1) ≤ supportMin f w := by
    rw [← hy.2, hw_eq, sum_dotProduct]
    exact Finset.sum_le_sum fun b _ ↦ by
      rw [smul_dotProduct, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left
        (supportMin_le_dotProduct (natVecToReal_mem_nonnegOrthant b.1) hy.1) (hu0 b)
  have hsum_eq := le_antisymm hsum_ge hsum_le
  refine ⟨u, fun b ↦ hu0 b, hw_eq, hsum_eq, fun b hub x hx ↦ ?_⟩
  rw [mem_firstMeetLocus_iff] at hx ⊢; refine ⟨hx.1, ?_⟩
  have hzero : ∑ c : F, u c * (dotProduct (natVecToReal c.1) x -
      supportMin f (natVecToReal c.1)) = 0 := by
    have h1 : ∑ c : F, u c * dotProduct (natVecToReal c.1) x = supportMin f w := by
      rw [← hx.2, hw_eq, sum_dotProduct]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_dotProduct, smul_eq_mul]
    simp only [mul_sub, Finset.sum_sub_distrib, h1, hsum_eq, sub_self]
  have hnn : ∀ c ∈ (Finset.univ : Finset F),
      0 ≤ u c * (dotProduct (natVecToReal c.1) x - supportMin f (natVecToReal c.1)) := fun c _ ↦
    mul_nonneg (hu0 c) (sub_nonneg.mpr
      (supportMin_le_dotProduct (natVecToReal_mem_nonnegOrthant c.1) hx.1))
  linarith [(mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hnn).mp hzero b
    (Finset.mem_univ b))).resolve_left hub.ne']

private lemma exists_pos_of_sum_smul_ne_zero {F : Finset (ι → ℕ)} {u : F → ℝ} {w : ι → ℝ}
    (hu0 : ∀ b, 0 ≤ u b) (hw_eq : w = ∑ b : F, u b • natVecToReal b.1) (hw0 : w ≠ 0) :
    ∃ c : F, 0 < u c := by
  by_contra hall; push Not at hall
  exact hw0 (by rw [hw_eq]; simp [fun c ↦ le_antisymm (hall c) (hu0 c)])

private lemma exists_strict_facet_point [Fintype ι] [CommSemiring R] {f : MvPolynomial ι R}
    (hf : f ≠ 0) {F : Finset (ι → ℕ)} (hF : IsIrredHRep f F) {a : ι → ℕ} (ha : a ∈ F) :
    ∃ p : ι → ℝ, dotProduct (natVecToReal a) p = supportMin f (natVecToReal a) ∧
      ∀ b ∈ F, b ≠ a → supportMin f (natVecToReal b) < dotProduct (natVecToReal b) p := by
  obtain ⟨x₀, hx₀⟩ := newtonPolyhedron_nonempty_iff.mpr hf
  let xint : ι → ℝ := x₀ + fun _ ↦ (1 : ℝ)
  have hint_pos : ∀ b ∈ F, supportMin f (natVecToReal b) < dotProduct (natVecToReal b) xint := by
    intro b hb
    have hdot : dotProduct (natVecToReal b) xint =
        dotProduct (natVecToReal b) x₀ + ∑ i : ι, (b i : ℝ) := by
      rw [show xint = x₀ + fun _ ↦ (1 : ℝ) from rfl, dotProduct_add]
      simp [dotProduct, natVecToReal]
    obtain ⟨i₀, hi₀⟩ := exists_pos_coord_of_nonneg_ne_zero (natVecToReal_mem_nonnegOrthant b)
      (natVecToReal_ne_zero_of_primitive (hF.1 b hb))
    have hsum := Finset.sum_pos' (fun _ _ ↦ Nat.cast_nonneg (α := ℝ) _)
      ⟨i₀, Finset.mem_univ i₀, hi₀⟩
    linarith [supportMin_le_dotProduct (natVecToReal_mem_nonnegOrthant b) hx₀]
  obtain ⟨xa, hxa_ge, hxa_lt⟩ := hF.2.2 a ha
  have hden : 0 < dotProduct (natVecToReal a) xint - dotProduct (natVecToReal a) xa := by
    linarith [hint_pos a ha]
  set t : ℝ := (supportMin f (natVecToReal a) - dotProduct (natVecToReal a) xa) /
    (dotProduct (natVecToReal a) xint - dotProduct (natVecToReal a) xa)
  have ht_pos : 0 < t := div_pos (by linarith) hden
  have ht_lt1 : t < 1 := (div_lt_one hden).mpr (by linarith [hint_pos a ha])
  refine ⟨(1 - t) • xa + t • xint, ?_, fun b hb hba ↦ ?_⟩
  · rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have := div_mul_cancel₀
      (supportMin f (natVecToReal a) - dotProduct (natVecToReal a) xa) hden.ne'
    linarith
  · rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left (hxa_ge b hb hba) (by linarith : 0 ≤ 1 - t),
      mul_lt_mul_of_pos_left (hint_pos b hb) ht_pos]

private lemma facet_and_vectorSpan_of_mem_HRep [Fintype ι] [CommSemiring R]
    {f : MvPolynomial ι R} (hf : f ≠ 0) {F : Finset (ι → ℕ)} (hF : IsIrredHRep f F)
    {a : ι → ℕ} (ha : a ∈ F) :
    IsFacet f (firstMeetLocus f (natVecToReal a)) ∧
      vectorSpan ℝ (firstMeetLocus f (natVecToReal a)) =
        LinearMap.ker (dotLin (natVecToReal a)) := by
  classical
  have hspan : vectorSpan ℝ (firstMeetLocus f (natVecToReal a)) =
      LinearMap.ker (dotLin (natVecToReal a)) := by
    apply le_antisymm (vectorSpan_firstMeetLocus_le_ker f (natVecToReal a))
    intro v hv; have hav : dotProduct (natVecToReal a) v = 0 := hv
    obtain ⟨p, hpa, hpb⟩ := exists_strict_facet_point hf hF ha
    have hp_mem : p ∈ firstMeetLocus f (natVecToReal a) := by
      rw [mem_firstMeetLocus_iff, hF.2.1]
      exact ⟨fun b hb ↦ if hba : b = a then hba ▸ hpa.ge else (hpb b hb hba).le, hpa⟩
    obtain ⟨ε, hε_pos, hε⟩ := exists_pos_eps_add_smul (F.erase a)
      (fun b hb ↦ sub_pos.mpr (hpb b (Finset.mem_erase.mp hb).2 (Finset.mem_erase.mp hb).1))
      (fun b ↦ dotProduct (natVecToReal b) v)
    have hpv_mem : p + ε • v ∈ firstMeetLocus f (natVecToReal a) := by
      rw [mem_firstMeetLocus_iff, hF.2.1]
      refine ⟨fun b hb ↦ ?_, by rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hpa, hav]; ring⟩
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
      by_cases hba : b = a
      · subst hba; rw [hpa, hav, mul_zero, add_zero]
      · linarith [hε b (Finset.mem_erase.mpr ⟨hba, hb⟩)]
    have hεv : ε • v ∈ vectorSpan ℝ (firstMeetLocus f (natVecToReal a)) := by
      simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hpv_mem hp_mem
    simpa [inv_smul_smul₀ hε_pos.ne'] using Submodule.smul_mem _ ε⁻¹ hεv
  have hsurj : LinearMap.range (dotLin (natVecToReal a)) = ⊤ :=
    Submodule.eq_top_iff'.mpr fun r ↦ by
      obtain ⟨i₀, hi₀⟩ := exists_pos_coord_of_nonneg_ne_zero (natVecToReal_mem_nonnegOrthant a)
        (natVecToReal_ne_zero_of_primitive (hF.1 a ha))
      refine ⟨(r / (a i₀ : ℝ)) • Pi.single i₀ 1, ?_⟩
      change dotProduct (natVecToReal a) ((r / (a i₀ : ℝ)) • Pi.single i₀ 1) = r
      rw [dotProduct_smul, smul_eq_mul, dotProduct_single, mul_one, natVecToReal]
      exact div_mul_cancel₀ r hi₀.ne'
  have hrk := LinearMap.finrank_range_add_finrank_ker (dotLin (natVecToReal a))
  rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card, ← hspan,
    add_comm] at hrk
  exact ⟨(isFacet_def _ _).mpr ⟨(isProperFace_iff_exists_firstMeetLocus hf).mpr
    ⟨natVecToReal a, natVecToReal_mem_nonnegOrthant a,
      natVecToReal_ne_zero_of_primitive (hF.1 a ha), rfl⟩, hrk⟩, hspan⟩

private lemma exists_HRep_smul_of_isFacet [Fintype ι] [CommSemiring R]
    {f : MvPolynomial ι R} (hf : f ≠ 0) {F : Finset (ι → ℕ)} (hF : IsIrredHRep f F)
    {w : ι → ℝ} (hw_nn : w ∈ nonnegOrthant ι) (hw_ne0 : w ≠ 0)
    (hfac : IsFacet f (firstMeetLocus f w)) :
    ∃ c ∈ F, ∃ t : ℝ, 0 < t ∧ w = t • natVecToReal c := by
  obtain ⟨u, hu0, hw_eq, _, hu_sub⟩ := farkas_of_HRep hf hF hw_nn
  obtain ⟨c, huc⟩ := exists_pos_of_sum_smul_ne_zero hu0 hw_eq hw_ne0
  obtain ⟨hc_facet, hc_span⟩ := facet_and_vectorSpan_of_mem_HRep hf hF c.2
  rw [isFacet_def] at hfac hc_facet
  have hspan_eq := Submodule.eq_of_le_of_finrank_eq (vectorSpan_mono ℝ (hu_sub c huc)) (by omega)
  have hker_le : ∀ v : ι → ℝ, dotProduct (natVecToReal c.1) v = 0 → dotProduct w v = 0 :=
    fun v hv ↦ vectorSpan_firstMeetLocus_le_ker f w (hspan_eq.symm ▸ hc_span.symm ▸ hv)
  obtain ⟨t, ht_eq⟩ :=
    exists_smul_of_dotProduct_ker_le (natVecToReal_ne_zero_of_primitive (hF.1 c.1 c.2)) hker_le
  obtain ⟨i, hi⟩ := exists_pos_coord_of_nonneg_ne_zero hw_nn hw_ne0
  have ht_pos : 0 < t := by
    have hci : w i = t * (c.1 i : ℝ) := congr_fun ht_eq i
    nlinarith [Nat.cast_nonneg (α := ℝ) (c.1 i)]
  exact ⟨c.1, c.2, t, ht_pos, ht_eq⟩

private lemma facetNormalSet_eq_HRep [Fintype ι] [CommSemiring R] {f : MvPolynomial ι R}
    (hf : f ≠ 0) {F : Finset (ι → ℕ)} (hF : IsIrredHRep f F) :
    facetNormalSet f = (F : Set (ι → ℕ)) := by
  ext b; rw [mem_facetNormalSet_iff, Finset.mem_coe]
  refine ⟨fun ⟨hb_prim, hb_fac⟩ ↦ ?_, fun hbF ↦
    ⟨hF.1 b hbF, (facet_and_vectorSpan_of_mem_HRep hf hF hbF).1⟩⟩
  obtain ⟨c, hcF, _, _, ht_eq⟩ := exists_HRep_smul_of_isFacet hf hF
    (natVecToReal_mem_nonnegOrthant b) (natVecToReal_ne_zero_of_primitive hb_prim) hb_fac
  rwa [eq_of_isPrimitiveNatVec_smul (hF.1 c hcF) hb_prim ht_eq]

/-- The set `𝒟_f` of primitive facet normals of `Γ_f` is finite. -/
theorem facetNormalSet_finite [Fintype ι] [CommSemiring R] (f : MvPolynomial ι R) :
    (facetNormalSet f).Finite := by
  by_cases hf : f = 0
  · subst hf
    suffices facetNormalSet (0 : MvPolynomial ι R) = ∅ by rw [this]; exact Set.finite_empty
    ext a; simp only [mem_facetNormalSet_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ hfac
    rcases ((isProperFace_def _ _).mp ((isFacet_def _ _).mp hfac).1).1 with ⟨x, hx⟩
    rw [mem_firstMeetLocus_iff, newtonPolyhedron_zero] at hx; exact hx.1
  · obtain ⟨F, hF⟩ := exists_irredHRep hf
    rw [facetNormalSet_eq_HRep hf hF]; exact F.finite_toSet

/-- For every facet `γ` of `Γ_f`, there exists a unique primitive vector `a ∈ 𝒟_f` with
`F_f(a) = γ`. -/
theorem existsUnique_primitive_normal_of_isFacet [Fintype ι] [CommSemiring R]
    {f : MvPolynomial ι R} (hf : f ≠ 0) {γ : Set (ι → ℝ)} (hγ : IsFacet f γ) :
    ∃! a : ι → ℕ, a ∈ facetNormalSet f ∧ firstMeetLocus f (fun i ↦ (a i : ℝ)) = γ := by
  obtain ⟨F, hF⟩ := exists_irredHRep hf
  have hDF := facetNormalSet_eq_HRep hf hF
  obtain ⟨w, hw_nn, hw_ne0, hγ_eq⟩ :=
    (isProperFace_iff_exists_firstMeetLocus hf).mp ((isFacet_def _ _).mp hγ).1
  obtain ⟨c, hcF, t, ht_pos, ht_eq⟩ :=
    exists_HRep_smul_of_isFacet hf hF hw_nn hw_ne0 (hγ_eq ▸ hγ)
  have hγ_c : firstMeetLocus f (natVecToReal c) = γ := by
    rw [hγ_eq, ht_eq, firstMeetLocus_smul f ht_pos]
  refine ⟨c, ⟨hDF.symm ▸ hcF, hγ_c⟩, fun a ⟨haD, ha_eq⟩ ↦ ?_⟩
  rw [hDF] at haD; by_contra hne
  obtain ⟨p, hpa, hpb⟩ := exists_strict_facet_point hf hF haD
  have hp_mem : p ∈ firstMeetLocus f (natVecToReal a) := by
    rw [mem_firstMeetLocus_iff, hF.2.1]
    exact ⟨fun b hb ↦ if hba : b = a then hba ▸ hpa.ge else (hpb b hb hba).le, hpa⟩
  have hp_c : p ∈ firstMeetLocus f (natVecToReal c) := by rw [hγ_c, ← ha_eq]; exact hp_mem
  linarith [(mem_firstMeetLocus_iff.mp hp_c).2, hpb c hcF (Ne.symm hne)]

/-- Every proper face `τ` of `Γ_f` is contained in at least one facet. -/
theorem exists_facetNormal_containing_properFace [Fintype ι] [CommSemiring R]
    {f : MvPolynomial ι R} (hf : f ≠ 0) {τ : Set (ι → ℝ)} (hτ : IsProperFace f τ) :
    ({a ∈ facetNormalSet f | τ ⊆ firstMeetLocus f (fun i ↦ (a i : ℝ))}).Nonempty := by
  obtain ⟨F, hF⟩ := exists_irredHRep hf
  obtain ⟨w, hw_nn, hw_ne0, rfl⟩ := (isProperFace_iff_exists_firstMeetLocus hf).mp hτ
  obtain ⟨u, hu0, hw_eq, _, hu_sub⟩ := farkas_of_HRep hf hF hw_nn
  obtain ⟨c, huc⟩ := exists_pos_of_sum_smul_ne_zero hu0 hw_eq hw_ne0
  exact ⟨c.1, (facetNormalSet_eq_HRep hf hF).symm ▸ c.2, hu_sub c huc⟩

/-- Every proper face `τ` of `Γ_f` equals the intersection of the facets containing `τ`. -/
theorem isProperFace_eq_inter_facets [Fintype ι] [CommSemiring R]
    {f : MvPolynomial ι R} (hf : f ≠ 0) {τ : Set (ι → ℝ)} (hτ : IsProperFace f τ) :
    τ = ⋂ a ∈ {a ∈ facetNormalSet f | τ ⊆ firstMeetLocus f (fun i ↦ (a i : ℝ))},
      firstMeetLocus f (fun i ↦ (a i : ℝ)) := by
  obtain ⟨F, hF⟩ := exists_irredHRep hf; have hDF := facetNormalSet_eq_HRep hf hF
  obtain ⟨w, hw_nn, hw_ne0, rfl⟩ := (isProperFace_iff_exists_firstMeetLocus hf).mp hτ
  obtain ⟨u, hu0, hw_eq, hsum_eq, hu_sub⟩ := farkas_of_HRep hf hF hw_nn
  obtain ⟨c₀, hc₀⟩ := exists_pos_of_sum_smul_ne_zero hu0 hw_eq hw_ne0
  refine Set.Subset.antisymm (fun x hx ↦ Set.mem_iInter₂.mpr fun _ ha ↦ ha.2 hx) fun x hx ↦ ?_
  have hxΓ := (mem_firstMeetLocus_iff.mp (Set.mem_iInter₂.mp hx c₀.1
    ⟨hDF.symm ▸ c₀.2, hu_sub c₀ hc₀⟩)).1
  refine mem_firstMeetLocus_iff.mpr ⟨hxΓ, ?_⟩
  rw [hsum_eq, hw_eq, sum_dotProduct]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [smul_dotProduct, smul_eq_mul]
  by_cases hub : 0 < u b
  · have hb := (mem_firstMeetLocus_iff.mp (Set.mem_iInter₂.mp hx b.1
      ⟨hDF.symm ▸ b.2, hu_sub b hub⟩)).2
    exact congrArg (u b * ·) hb
  · simp [le_antisymm (not_lt.mp hub) (hu0 b)]

/-- **Denef--Hoornaert Lemma 1 (closed face cone).** `Δ̄_{f,τ} = PointedCone.hull ℝ {a_k}`. -/
theorem closedFaceCone_eq_hull [Fintype ι] [CommSemiring R]
    {f : MvPolynomial ι R} (hf : f ≠ 0) {τ : Set (ι → ℝ)} (hτ : IsProperFace f τ)
    {e : ℕ} (a : Fin e → ι → ℕ)
    (ha : Set.range a = {u ∈ facetNormalSet f | τ ⊆ firstMeetLocus f (fun i ↦ (u i : ℝ))}) :
    closedFaceCone f τ =
      (PointedCone.hull ℝ (Set.range (fun k i ↦ (a k i : ℝ))) : Set (ι → ℝ)) := by
  obtain ⟨F, hF⟩ := exists_irredHRep hf; have hDF := facetNormalSet_eq_HRep hf hF
  have hτne : τ.Nonempty := ((isProperFace_def f τ).mp hτ).1
  have hτΓ : τ ⊆ newtonPolyhedron f := by
    obtain ⟨v, _, _, rfl⟩ := (isProperFace_iff_exists_firstMeetLocus hf).mp hτ
    exact fun _ hx ↦ (mem_firstMeetLocus_iff.mp hx).1
  ext w; constructor
  · intro hw; rw [mem_closedFaceCone_iff] at hw
    obtain ⟨u, hu0, hw_eq, _, hu_sub⟩ := farkas_of_HRep hf hF hw.1
    rw [hw_eq]; refine Submodule.sum_mem _ fun b _ ↦ ?_
    by_cases hub : 0 < u b
    · have ⟨k, hk⟩ : b.1 ∈ Set.range a := ha ▸ ⟨hDF.symm ▸ b.2, hw.2.trans (hu_sub b hub)⟩
      have hsmul : u b • natVecToReal b.1 = (⟨u b, hu0 b⟩ : ℝ≥0) • (fun i ↦ (a k i : ℝ)) := by
        rw [hk]; rfl
      exact hsmul ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    · simp [le_antisymm (not_lt.mp hub) (hu0 b)]
  · intro hw
    let K : PointedCone ℝ (ι → ℝ) :=
      { carrier := closedFaceCone f τ
        add_mem' := fun hx hy ↦ by
          rw [mem_closedFaceCone_iff] at hx hy ⊢; rcases hτne with ⟨p, hp⟩
          refine ⟨mem_nonnegOrthant_iff.mpr fun i ↦
            add_nonneg (mem_nonnegOrthant_iff.mp hx.1 i) (mem_nonnegOrthant_iff.mp hy.1 i), ?_⟩
          rw [firstMeetLocus_add_eq_inter hx.1 hy.1 ⟨p, hx.2 hp, hy.2 hp⟩]
          exact Set.subset_inter hx.2 hy.2
        zero_mem' := mem_closedFaceCone_iff.mpr
          ⟨mem_nonnegOrthant_iff.mpr fun _ ↦ le_rfl, (firstMeetLocus_zero hf).symm ▸ hτΓ⟩
        smul_mem' := fun c _ hx ↦ by
          rw [mem_closedFaceCone_iff] at hx ⊢
          refine ⟨mem_nonnegOrthant_iff.mpr fun i ↦
            mul_nonneg c.2 (mem_nonnegOrthant_iff.mp hx.1 i), ?_⟩
          by_cases hc : c = 0
          · subst hc; simp only [zero_smul]; rw [firstMeetLocus_zero hf]; exact hτΓ
          · have hpos : (0 : ℝ) < (c : ℝ) := lt_of_le_of_ne c.2 (fun h ↦ hc (Subtype.ext h.symm))
            change τ ⊆ firstMeetLocus f ((c : ℝ) • _); rw [firstMeetLocus_smul f hpos]; exact hx.2 }
    have hle : PointedCone.hull ℝ (Set.range (fun k i ↦ (a k i : ℝ))) ≤ K :=
      Submodule.span_le.mpr fun _ ⟨k, hk⟩ ↦ hk ▸ mem_closedFaceCone_iff.mpr
        ⟨natVecToReal_mem_nonnegOrthant (a k), (ha ▸ Set.mem_range_self k).2⟩
    exact hle hw

/-- **Denef--Hoornaert Lemma 1 (open face cone).** `Δ_{f,τ} = strictPosCone {a_k}`. -/
theorem faceCone_eq_strictPosCone [Fintype ι] [CommSemiring R]
    {f : MvPolynomial ι R} (hf : f ≠ 0) {τ : Set (ι → ℝ)} (hτ : IsProperFace f τ)
    {e : ℕ} (a : Fin e → ι → ℕ)
    (ha : Set.range a = {u ∈ facetNormalSet f | τ ⊆ firstMeetLocus f (fun i ↦ (u i : ℝ))}) :
    faceCone f τ = strictPosCone (fun k i ↦ (a k i : ℝ)) := by
  classical
  have hτne : τ.Nonempty := ((isProperFace_def f τ).mp hτ).1
  have hτ_inter : τ = ⋂ k : Fin e, firstMeetLocus f (fun i ↦ (a k i : ℝ)) := by
    rw [isProperFace_eq_inter_facets hf hτ, ← ha]
    ext x; simp only [Set.mem_iInter, Set.mem_range]
    exact ⟨fun h k ↦ h (a k) ⟨k, rfl⟩, fun h _ ⟨k, hk⟩ ↦ hk ▸ h k⟩
  have hsub_dir : ∀ c : Fin e → ℝ, (∀ k, 0 < c k) →
      (∑ k : Fin e, c k • (fun i ↦ (a k i : ℝ))) ∈ faceCone f τ := by
    intro c hc
    set w : ι → ℝ := ∑ k : Fin e, c k • (fun i ↦ (a k i : ℝ))
    have hw_nn : w ∈ nonnegOrthant ι := mem_nonnegOrthant_iff.mpr fun i ↦ by
      simp only [w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hc k).le (Nat.cast_nonneg _)
    rcases hτne with ⟨x₀, hx₀⟩
    have hx₀k : ∀ k, x₀ ∈ firstMeetLocus f (fun i ↦ (a k i : ℝ)) := fun k ↦
      Set.mem_iInter.mp (hτ_inter ▸ hx₀) k
    obtain ⟨_, hu⟩ := exists_facetNormal_containing_properFace hf hτ
    obtain ⟨k₀, _⟩ := ha.symm ▸ hu
    have hmin_w : supportMin f w = ∑ k : Fin e, c k * supportMin f (fun i ↦ (a k i : ℝ)) := by
      refine le_antisymm
        ((supportMin_le_dotProduct hw_nn (mem_firstMeetLocus_iff.mp (hx₀k k₀)).1).trans_eq <| by
          rw [sum_dotProduct]
          exact Finset.sum_congr rfl fun k _ ↦ by
            rw [smul_dotProduct, smul_eq_mul, (mem_firstMeetLocus_iff.mp (hx₀k k)).2]) ?_
      obtain ⟨y, hy⟩ := firstMeetLocus_nonempty_of_nonneg hf hw_nn
      rw [mem_firstMeetLocus_iff] at hy
      rw [← hy.2, sum_dotProduct]
      exact Finset.sum_le_sum fun k _ ↦ by
        rw [smul_dotProduct, smul_eq_mul]
        exact mul_le_mul_of_nonneg_left
          (supportMin_le_dotProduct (natVecToReal_mem_nonnegOrthant (a k)) hy.1) (hc k).le
    refine mem_faceCone_iff.mpr ⟨hw_nn, ?_⟩
    rw [hτ_inter]; ext x; simp only [mem_firstMeetLocus_iff, Set.mem_iInter]
    refine ⟨fun ⟨hxΓ, hxeq⟩ k ↦ ⟨hxΓ, ?_⟩, fun hxk ↦ ⟨(hxk k₀).1, by
        rw [sum_dotProduct, hmin_w]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_dotProduct, smul_eq_mul, (hxk k).2]⟩⟩
    have hzero : ∑ j : Fin e, c j *
        (dotProduct (fun i ↦ (a j i : ℝ)) x - supportMin f (fun i ↦ (a j i : ℝ))) = 0 := by
      have h1 : ∑ j : Fin e, c j * dotProduct (fun i ↦ (a j i : ℝ)) x = supportMin f w := by
        rw [← hxeq, sum_dotProduct]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_dotProduct, smul_eq_mul]
      simp only [mul_sub, Finset.sum_sub_distrib, h1, hmin_w, sub_self]
    have hnn : ∀ j ∈ (Finset.univ : Finset (Fin e)),
        0 ≤ c j * (dotProduct (fun i ↦ (a j i : ℝ)) x -
          supportMin f (fun i ↦ (a j i : ℝ))) := fun j _ ↦
      mul_nonneg (hc j).le (sub_nonneg.mpr
        (supportMin_le_dotProduct (natVecToReal_mem_nonnegOrthant (a j)) hxΓ))
    linarith [(mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hnn).mp hzero k
      (Finset.mem_univ k))).resolve_left (hc k).ne']
  ext w; constructor
  · intro hw; rw [mem_faceCone_iff] at hw
    set w₀ : ι → ℝ := ∑ k : Fin e, (1 : ℝ) • (fun i ↦ (a k i : ℝ))
    have hw₀ : w₀ ∈ faceCone f τ := hsub_dir (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
    rw [mem_faceCone_iff] at hw₀
    rcases hτne with ⟨x₀, hx₀⟩
    have hx₀w : x₀ ∈ firstMeetLocus f w := hw.2.symm ▸ hx₀
    have hx₀w₀ : x₀ ∈ firstMeetLocus f w₀ := hw₀.2.symm ▸ hx₀
    rw [mem_firstMeetLocus_iff] at hx₀w hx₀w₀
    have hcoord : ∀ i : ι, w i = 0 → w₀ i = 0 := fun i hwi ↦ by
      have hm : x₀ + Pi.single i (1 : ℝ) ∈ firstMeetLocus f w := mem_firstMeetLocus_iff.mpr
        ⟨add_nonneg_mem_newtonPolyhedron hx₀w.1
          (by simpa only [one_smul] using single_mem_nonnegOrthant i zero_le_one),
         by rw [dotProduct_add, dotProduct_single, mul_one, hwi, add_zero, hx₀w.2]⟩
      have hm₀ : x₀ + Pi.single i (1 : ℝ) ∈ firstMeetLocus f w₀ := hw₀.2.symm ▸ hw.2 ▸ hm
      rw [mem_firstMeetLocus_iff, dotProduct_add, dotProduct_single, mul_one, hx₀w₀.2] at hm₀
      linarith [hm₀.2]
    have hsupp : ∀ ω ∈ f.support, dotProduct w (MvPolynomial.exponentCast ω) = supportMin f w →
        dotProduct w₀ (MvPolynomial.exponentCast ω) = supportMin f w₀ := fun ω hω hωeq ↦ by
      have hm₀ : MvPolynomial.exponentCast ω ∈ firstMeetLocus f w₀ :=
        hw₀.2.symm ▸ hw.2 ▸ mem_firstMeetLocus_iff.mpr ⟨exponentCast_mem_newtonPolyhedron hω, hωeq⟩
      exact (mem_firstMeetLocus_iff.mp hm₀).2
    obtain ⟨ε₁, hε₁_pos, hε₁⟩ := exists_pos_eps_add_smul (Finset.univ.filter fun i : ι ↦ 0 < w₀ i)
      (fun i hi ↦ lt_of_le_of_ne (mem_nonnegOrthant_iff.mp hw.1 i) fun h0 ↦
        (Finset.mem_filter.mp hi).2.ne' (hcoord i h0.symm)) (fun i ↦ -w₀ i)
    obtain ⟨ε₂, hε₂_pos, hε₂⟩ := exists_pos_eps_add_smul
      (f.support.filter fun ω ↦ 0 < dotProduct w₀ (MvPolynomial.exponentCast ω) - supportMin f w₀)
      (fun ω hω ↦ by
        have hω' := Finset.mem_filter.mp hω
        have hle := supportMin_le_dotProduct hw.1 (exponentCast_mem_newtonPolyhedron hω'.1)
        exact sub_pos.mpr (lt_of_le_of_ne hle fun heq ↦
          (sub_eq_zero.mpr (hsupp ω hω'.1 heq.symm) ▸ hω'.2).false))
      (fun ω ↦ -(dotProduct w₀ (MvPolynomial.exponentCast ω) - supportMin f w₀))
    set ε : ℝ := min ε₁ ε₂
    have hε_pos : 0 < ε := lt_min hε₁_pos hε₂_pos
    let w' : ι → ℝ := w - ε • w₀
    have hw'_nn : w' ∈ nonnegOrthant ι := mem_nonnegOrthant_iff.mpr fun i ↦ by
      change 0 ≤ w i - ε * w₀ i
      by_cases hi : 0 < w₀ i
      · have h1 := hε₁ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
        nlinarith [min_le_left ε₁ ε₂]
      · rw [le_antisymm (not_lt.mp hi) (mem_nonnegOrthant_iff.mp hw₀.1 i), mul_zero, sub_zero]
        exact mem_nonnegOrthant_iff.mp hw.1 i
    have hw'_min : supportMin f w' = dotProduct w' x₀ := le_antisymm
      (supportMin_le_dotProduct hw'_nn hx₀w.1)
      (by rw [supportMin_eq_inf' (MvPolynomial.support_nonempty.mpr hf) hw'_nn, Finset.le_inf'_iff]
          intro ω hω
          have hdiff : dotProduct w' (MvPolynomial.exponentCast ω) - dotProduct w' x₀ =
              (dotProduct w (MvPolynomial.exponentCast ω) - supportMin f w) -
                ε * (dotProduct w₀ (MvPolynomial.exponentCast ω) - supportMin f w₀) := by
            simp only [w', sub_dotProduct, smul_dotProduct, smul_eq_mul, hx₀w.2, hx₀w₀.2]; ring
          by_cases hd : 0 < dotProduct w₀ (MvPolynomial.exponentCast ω) - supportMin f w₀
          · have h2 := hε₂ ω (Finset.mem_filter.mpr ⟨hω, hd⟩); nlinarith [min_le_right ε₁ ε₂]
          · have hle0 := sub_nonneg.mpr
              (supportMin_le_dotProduct hw₀.1 (exponentCast_mem_newtonPolyhedron hω))
            have h0 : dotProduct w₀ (MvPolynomial.exponentCast ω) - supportMin f w₀ = 0 :=
              le_antisymm (not_lt.mp hd) hle0
            rw [h0, mul_zero, sub_zero] at hdiff
            have hlew := supportMin_le_dotProduct hw.1 (exponentCast_mem_newtonPolyhedron hω)
            linarith)
    have hw'_closed : w' ∈ closedFaceCone f τ := mem_closedFaceCone_iff.mpr ⟨hw'_nn, fun y hy ↦ by
      have hyw : y ∈ firstMeetLocus f w := hw.2.symm ▸ hy
      have hyw₀ : y ∈ firstMeetLocus f w₀ := hw₀.2.symm ▸ hy
      rw [mem_firstMeetLocus_iff] at hyw hyw₀
      refine mem_firstMeetLocus_iff.mpr ⟨hyw.1, ?_⟩
      rw [hw'_min]
      simp only [w', sub_dotProduct, smul_dotProduct, smul_eq_mul, hyw.2, hyw₀.2, hx₀w.2, hx₀w₀.2]⟩
    rw [closedFaceCone_eq_hull hf hτ a ha] at hw'_closed
    obtain ⟨v, hv⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ≥0).mp hw'_closed
    refine mem_strictPosCone_iff.mpr ⟨fun k ↦ (v k : ℝ) + ε,
      fun k ↦ add_pos_of_nonneg_of_pos (v k).2 hε_pos, ?_⟩
    rw [show w = w' + ε • w₀ by simp [w'], ← hv]
    simp only [w₀, one_smul, Finset.smul_sum, ← Finset.sum_add_distrib, add_smul]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  · intro hw; rcases mem_strictPosCone_iff.mp hw with ⟨c, hc, rfl⟩; exact hsub_dir c hc

private lemma vectorSpan_strictPosCone {e : ℕ} (a : Fin e → ι → ℝ) :
    vectorSpan ℝ (strictPosCone a) = Submodule.span ℝ (Set.range a) := by
  classical
  apply le_antisymm
  · rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    rcases mem_strictPosCone_iff.mp hx with ⟨cx, _, rfl⟩
    rcases mem_strictPosCone_iff.mp hy with ⟨cy, _, rfl⟩
    exact Submodule.sub_mem _
      (Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
      (Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
  · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
    let x₀ : ι → ℝ := ∑ k : Fin e, (1 : ℝ) • a k
    let c : Fin e → ℝ := fun k ↦ if k = j then 2 else 1
    have hx₀ : x₀ ∈ strictPosCone a :=
      mem_strictPosCone_iff.mpr ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, rfl⟩
    have hx₁ : (∑ k : Fin e, c k • a k) ∈ strictPosCone a :=
      mem_strictPosCone_iff.mpr ⟨c, fun k ↦ by by_cases h : k = j <;> simp [c, h], rfl⟩
    have hdiff : (∑ k : Fin e, c k • a k) -ᵥ x₀ = a j := by
      rw [vsub_eq_sub]; simp only [x₀, ← Finset.sum_sub_distrib, ← sub_smul]
      rw [Finset.sum_eq_single j]
      · simp [c]; norm_num
      · intro k _ hkj; simp [c, hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    exact hdiff ▸ vsub_mem_vectorSpan ℝ hx₁ hx₀

/-- **Denef--Hoornaert Lemma 1 (dimension formula).** `dim Δ_{f,τ} + dim τ = n`. -/
theorem finrank_faceCone_add_finrank_face [Fintype ι] [CommSemiring R]
    {f : MvPolynomial ι R} (hf : f ≠ 0) {τ : Set (ι → ℝ)} (hτ : IsProperFace f τ) :
    Module.finrank ℝ (vectorSpan ℝ (faceCone f τ)) +
      Module.finrank ℝ (vectorSpan ℝ τ) = Fintype.card ι := by
  classical
  obtain ⟨F, hF⟩ := exists_irredHRep hf; have hDF := facetNormalSet_eq_HRep hf hF
  let Fτ : Finset (ι → ℕ) := F.filter fun b ↦ τ ⊆ firstMeetLocus f (natVecToReal b)
  let eqv := Fτ.equivFin; let e : ℕ := Fτ.card
  let a : Fin e → ι → ℕ := fun k ↦ (eqv.symm k).1
  have ha_range : Set.range a =
      {u ∈ facetNormalSet f | τ ⊆ firstMeetLocus f (fun i ↦ (u i : ℝ))} := by
    ext u; simp only [Set.mem_range, Set.mem_ofPred_eq, hDF]
    exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ (Finset.mem_filter.mp (eqv.symm k).2),
      fun ⟨huF, huτ⟩ ↦ ⟨eqv ⟨u, Finset.mem_filter.mpr ⟨huF, huτ⟩⟩, by simp [a]⟩⟩
  let M : Matrix (Fin e) ι ℝ := Matrix.of fun k i ↦ (a k i : ℝ)
  have hcone_span : vectorSpan ℝ (faceCone f τ) = LinearMap.range Mᵀ.mulVecLin := by
    rw [faceCone_eq_strictPosCone hf hτ a ha_range, vectorSpan_strictPosCone]
    refine le_antisymm (Submodule.span_le.mpr fun _ ⟨k, hk⟩ ↦ hk ▸
      ⟨Pi.single k (1 : ℝ), funext fun i ↦ by simp [M]⟩) (fun _ ⟨c, hc⟩ ↦ hc ▸ ?_)
    have heq : Mᵀ.mulVecLin c = ∑ k : Fin e, c k • (fun i ↦ (a k i : ℝ)) := funext fun i ↦ by
      simp only [M, Matrix.mulVecLin_apply, Matrix.mulVec, Matrix.transpose_apply, Matrix.of_apply,
        dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [heq]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have hτ_inter : τ = ⋂ k : Fin e, firstMeetLocus f (natVecToReal (a k)) := by
    rw [isProperFace_eq_inter_facets hf hτ, ← ha_range]
    ext x; simp only [Set.mem_iInter, Set.mem_range]
    exact ⟨fun h k ↦ h (a k) ⟨k, rfl⟩, fun h _ ⟨k, hk⟩ ↦ hk ▸ h k⟩
  have hτΓ : τ ⊆ newtonPolyhedron f := by
    obtain ⟨w, _, _, rfl⟩ := (isProperFace_iff_exists_firstMeetLocus hf).mp hτ
    exact fun _ hx ↦ (mem_firstMeetLocus_iff.mp hx).1
  have hface_span : vectorSpan ℝ τ = LinearMap.ker M.mulVecLin := by
    apply le_antisymm
    · rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨x, hx, y, hy, rfl⟩
      change M.mulVecLin (x - y) = 0; funext k
      have hxk := mem_firstMeetLocus_iff.mp (Set.mem_iInter.mp (hτ_inter ▸ hx) k)
      have hyk := mem_firstMeetLocus_iff.mp (Set.mem_iInter.mp (hτ_inter ▸ hy) k)
      change dotProduct (natVecToReal (a k)) (x - y) = 0
      rw [dotProduct_sub, hxk.2, hyk.2, sub_self]
    · intro v hv; rw [LinearMap.mem_ker] at hv
      have hav : ∀ k : Fin e, dotProduct (natVecToReal (a k)) v = 0 := fun k ↦ congr_fun hv k
      rcases ((isProperFace_def f τ).mp hτ).1 with ⟨x₀, hx₀⟩
      let Fout : Finset (ι → ℕ) := F \ Fτ
      have hex_out : ∀ b ∈ Fout, ∃ x ∈ τ,
          supportMin f (natVecToReal b) < dotProduct (natVecToReal b) x := fun b hb ↦ by
        have hb' := Finset.mem_sdiff.mp hb
        obtain ⟨xb, hxbτ, hxb_not⟩ := Set.not_subset.mp
          (fun hsub ↦ hb'.2 (Finset.mem_filter.mpr ⟨hb'.1, hsub⟩))
        have hle := supportMin_le_dotProduct (natVecToReal_mem_nonnegOrthant b) (hτΓ hxbτ)
        exact ⟨xb, hxbτ, lt_of_le_of_ne hle fun heq ↦
          hxb_not (mem_firstMeetLocus_iff.mpr ⟨hτΓ hxbτ, heq.symm⟩)⟩
      choose xb hxbτ hxb_lt using hex_out
      let m : ℕ := Fout.card + 1; have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      set p : ι → ℝ := (m : ℝ)⁻¹ • (x₀ + ∑ b : Fout, xb b.1 b.2)
      have hτ_conv : Convex ℝ τ := by
        obtain ⟨w, _, _, rfl⟩ := (isProperFace_iff_exists_firstMeetLocus hf).mp hτ
        exact convex_firstMeetLocus f w
      have hpτ : p ∈ τ := by
        let pts : Option Fout → ι → ℝ := fun o ↦ match o with | none => x₀ | some b => xb b.1 b.2
        have hp_eq : p = Finset.univ.centerMass (fun _ : Option Fout ↦ (1 : ℝ)) pts := by
          rw [Finset.centerMass]
          simp only [p, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, one_smul,
            Fintype.card_option, Fintype.card_coe, pts, Fintype.sum_option]; rfl
        rw [hp_eq]
        refine hτ_conv.centerMass_mem (fun _ _ ↦ zero_le_one)
          (by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]; positivity)
          fun o _ ↦ ?_
        cases o with | none => exact hx₀ | some b => exact hxbτ b.1 b.2
      have hp_strict : ∀ b ∈ Fout,
          supportMin f (natVecToReal b) < dotProduct (natVecToReal b) p := fun b hb ↦ by
        have hle_x₀ := supportMin_le_dotProduct (natVecToReal_mem_nonnegOrthant b) (hτΓ hx₀)
        have hsum_lt : (Fout.card : ℝ) * supportMin f (natVecToReal b) <
            ∑ c : Fout, dotProduct (natVecToReal b) (xb c.1 c.2) := by
          rw [show (Fout.card : ℝ) * supportMin f (natVecToReal b) =
            ∑ _c : Fout, supportMin f (natVecToReal b) by simp [Finset.sum_const]]
          exact Finset.sum_lt_sum (fun c _ ↦ supportMin_le_dotProduct
            (natVecToReal_mem_nonnegOrthant b) (hτΓ (hxbτ c.1 c.2)))
            ⟨⟨b, hb⟩, Finset.mem_univ _, hxb_lt b hb⟩
        have hdot_p : dotProduct (natVecToReal b) p = (m : ℝ)⁻¹ * (dotProduct (natVecToReal b) x₀ +
            ∑ c : Fout, dotProduct (natVecToReal b) (xb c.1 c.2)) := by
          simp only [p, dotProduct_smul, smul_eq_mul, dotProduct_add, dotProduct_sum]
        rw [hdot_p, lt_inv_mul_iff₀' hm_pos,
          show (m : ℝ) = 1 + (Fout.card : ℝ) by simp [m, add_comm], mul_add, mul_one]; linarith
      obtain ⟨ε, hε_pos, hε⟩ := exists_pos_eps_add_smul Fout
        (fun b hb ↦ sub_pos.mpr (hp_strict b hb)) (fun b ↦ dotProduct (natVecToReal b) v)
      have hdot_pv : ∀ u : ι → ℝ, dotProduct u (p + ε • v) = dotProduct u p + ε * dotProduct u v :=
        fun u ↦ by rw [dotProduct_add]; congr 1; rw [dotProduct_smul, smul_eq_mul]
      have hpv_Γ : p + ε • v ∈ newtonPolyhedron f := by
        rw [hF.2.1]; intro b hb; rw [hdot_pv]
        by_cases hbτ : b ∈ Fτ
        · have hbv : dotProduct (natVecToReal b) v = 0 :=
            (show a (eqv ⟨b, hbτ⟩) = b by simp [a]) ▸ hav (eqv ⟨b, hbτ⟩)
          have hbp := (mem_firstMeetLocus_iff.mp ((Finset.mem_filter.mp hbτ).2 hpτ)).2
          rw [hbp, hbv, mul_zero, add_zero]
        · linarith [hε b (Finset.mem_sdiff.mpr ⟨hb, hbτ⟩)]
      have hpv_τ : p + ε • v ∈ τ := hτ_inter ▸ Set.mem_iInter.mpr fun k ↦
        mem_firstMeetLocus_iff.mpr ⟨hpv_Γ, by
          have hpk := mem_firstMeetLocus_iff.mp (Set.mem_iInter.mp (hτ_inter ▸ hpτ) k)
          rw [hdot_pv, hpk.2, hav k, mul_zero, add_zero]⟩
      have hεv : ε • v ∈ vectorSpan ℝ τ := by
        simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hpv_τ hpτ
      simpa [inv_smul_smul₀ hε_pos.ne'] using Submodule.smul_mem _ ε⁻¹ hεv
  rw [hcone_span, hface_span]
  change Mᵀ.rank + Module.finrank ℝ (LinearMap.ker M.mulVecLin) = Fintype.card ι
  rw [Matrix.rank_transpose M, Matrix.rank, LinearMap.finrank_range_add_finrank_ker M.mulVecLin,
    Module.finrank_fintype_fun_eq_card]

/-- The Newton polyhedron `Γ_f` has only finitely many proper faces. -/
theorem finite_properFaces [Fintype ι] [CommSemiring R] (f : MvPolynomial ι R) :
    {τ : Set (ι → ℝ) | IsProperFace f τ}.Finite := by
  by_cases hf : f = 0
  · subst hf
    suffices {τ : Set (ι → ℝ) | IsProperFace (0 : MvPolynomial ι R) τ} = ∅ by
      rw [this]; exact Set.finite_empty
    ext τ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hτ; rcases (isProperFace_def _ _).mp hτ with ⟨⟨x, hx⟩, _, _, _, _, hτ_eq⟩
    rw [hτ_eq, newtonPolyhedron_zero] at hx; exact hx.1
  · classical
    let F : Finset (ι → ℕ) := (facetNormalSet_finite f).toFinset
    refine ((F.powerset.finite_toSet).image fun S : Finset (ι → ℕ) ↦
      ⋂ a ∈ (S : Set (ι → ℕ)), firstMeetLocus f (fun i ↦ (a i : ℝ))).subset fun τ hτ ↦ ?_
    let S : Finset (ι → ℕ) := F.filter fun a ↦ τ ⊆ firstMeetLocus f (fun i ↦ (a i : ℝ))
    refine ⟨S, Finset.mem_coe.mpr (Finset.mem_powerset.mpr (Finset.filter_subset _ _)), ?_⟩
    have hSeq : (S : Set (ι → ℕ)) =
        {a ∈ facetNormalSet f | τ ⊆ firstMeetLocus f (fun i ↦ (a i : ℝ))} := by
      ext a; simp [S, F, (facetNormalSet_finite f).mem_toFinset]
    dsimp only; rw [hSeq, ← isProperFace_eq_inter_facets hf hτ]

/-- For `f ≠ 0`, `0 ∉ Δ_{f,τ}` for every proper face `τ`. -/
theorem zero_notMem_faceCone_of_isProperFace [Fintype ι] [CommSemiring R]
    {f : MvPolynomial ι R} (hf : f ≠ 0) {τ : Set (ι → ℝ)} (hτ : IsProperFace f τ) :
    (0 : ι → ℝ) ∉ faceCone f τ := by
  classical
  intro h0; rw [mem_faceCone_iff, firstMeetLocus_zero hf] at h0
  obtain ⟨a, ha_nn, ha_ne0, hτ_eq⟩ := (isProperFace_iff_exists_firstMeetLocus hf).mp hτ
  obtain ⟨i, hi⟩ := exists_pos_coord_of_nonneg_ne_zero ha_nn ha_ne0
  obtain ⟨x₀, hx₀⟩ := newtonPolyhedron_nonempty_iff.mpr hf
  have hx_mem : x₀ + Pi.single i (1 : ℝ) ∈ firstMeetLocus f a :=
    hτ_eq ▸ h0.2 ▸ add_nonneg_mem_newtonPolyhedron hx₀
      (by simpa only [one_smul] using single_mem_nonnegOrthant i zero_le_one)
  rw [mem_firstMeetLocus_iff, dotProduct_add, dotProduct_single, mul_one] at hx_mem
  linarith [supportMin_le_dotProduct ha_nn hx₀, hx_mem.2]

/-- The face cones `Δ_{f,τ}` for distinct proper faces `τ` are pairwise disjoint. -/
theorem pairwise_disjoint_faceCone [Fintype ι] [CommSemiring R] (f : MvPolynomial ι R) :
    Pairwise (Disjoint on fun τ : {τ : Set (ι → ℝ) // IsProperFace f τ} ↦ faceCone f τ.1) := by
  intro τ₁ τ₂ hne; change Disjoint (faceCone f τ₁.1) (faceCone f τ₂.1)
  rw [Set.disjoint_left]; intro a ha₁ ha₂
  rw [mem_faceCone_iff] at ha₁ ha₂; exact hne (Subtype.ext (ha₁.2.symm.trans ha₂.2))

/-- For `f ≠ 0`, `(ℝ⁺)^ι` is the disjoint union of `{0}` and the face cones `Δ_{f,τ}`. -/
theorem nonnegOrthant_eq_zero_union_biUnion_faceCone [Fintype ι] [CommSemiring R]
    {f : MvPolynomial ι R} (hf : f ≠ 0) :
    nonnegOrthant ι =
      {(0 : ι → ℝ)} ∪ ⋃ τ ∈ {τ : Set (ι → ℝ) | IsProperFace f τ}, faceCone f τ := by
  ext a
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_ofPred_eq,
    mem_faceCone_iff]
  refine ⟨fun ha ↦ if ha0 : a = 0 then Or.inl ha0 else Or.inr
    ⟨firstMeetLocus f a, (isProperFace_iff_exists_firstMeetLocus hf).mpr ⟨a, ha, ha0, rfl⟩,
      ha, rfl⟩,
    fun h ↦ h.elim (fun h0 ↦ h0 ▸ mem_nonnegOrthant_iff.mpr fun _ ↦ le_rfl)
      (fun ⟨_, _, ha, _⟩ ↦ ha)⟩

end RationalHRepAndDenefHoornaert

/-! ### Part 3: `IsNewtonNonCritical` API -/

section NewtonNonCriticalAPI

variable {K ι : Type*} [Field K] [ValuativeRel K] [Fintype ι]

/-- Every Newton non-critical polynomial is nonzero. -/
theorem isNewtonNonCritical_ne_zero {f : MvPolynomial ι 𝒪[K]}
    (hf : IsNewtonNonCritical K f) : f ≠ 0 := by
  intro h0; subst h0
  apply (isNewtonNonCritical_def K 0).mp hf _ ((isFace_def _ _).mpr (Or.inr rfl)) (fun _ ↦ 1)
  rw [facePoly_newtonPolyhedron, map_zero, isCriticalPoint_def]; intro _; simp

/-- A Newton non-critical polynomial in variables `ι` requires `Nonempty ι`. -/
theorem nonempty_of_isNewtonNonCritical {f : MvPolynomial ι 𝒪[K]}
    (hf : IsNewtonNonCritical K f) : Nonempty ι := by
  by_contra h; rw [not_nonempty_iff] at h
  apply (isNewtonNonCritical_def K f).mp hf _ ((isFace_def _ _).mpr (Or.inr rfl))
    (fun i ↦ isEmptyElim i)
  rw [isCriticalPoint_def]; exact fun i ↦ isEmptyElim i

/-- Every Newton non-critical polynomial has vanishing constant term `f(0) = 0`. -/
theorem coeff_zero_eq_zero_of_isNewtonNonCritical {f : MvPolynomial ι 𝒪[K]}
    (hf : IsNewtonNonCritical K f) : f.coeff 0 = 0 := by
  by_contra hc
  have h0supp : (0 : ι →₀ ℕ) ∈ f.support := MvPolynomial.mem_support_iff.mpr hc
  obtain ⟨i₀⟩ := nonempty_of_isNewtonNonCritical hf
  have hΓ : newtonPolyhedron f = nonnegOrthant ι :=
    Set.Subset.antisymm (newtonPolyhedron_subset_nonnegOrthant f) fun x hx ↦ by
      have h0mem : (0 : ι → ℝ) ∈ newtonPolyhedron f := by
        simpa [MvPolynomial.exponentCast_zero] using exponentCast_mem_newtonPolyhedron h0supp
      simpa using add_nonneg_mem_newtonPolyhedron h0mem hx
  let a : ι → ℝ := fun _ ↦ 1
  have ha_nn : a ∈ nonnegOrthant ι := mem_nonnegOrthant_iff.mpr fun _ ↦ zero_le_one
  have ha_ne0 : a ≠ 0 := fun h0 ↦ one_ne_zero (congr_fun h0 i₀)
  have h0Γ : (0 : ι → ℝ) ∈ newtonPolyhedron f := hΓ.symm ▸ mem_nonnegOrthant_iff.mpr fun _ ↦ le_rfl
  have hmin : supportMin f a = 0 := by
    refine le_antisymm (by simpa using supportMin_le_dotProduct ha_nn h0Γ) ?_
    obtain ⟨y, hy⟩ := firstMeetLocus_nonempty_of_nonneg (isNewtonNonCritical_ne_zero hf) ha_nn
    rw [mem_firstMeetLocus_iff, hΓ, mem_nonnegOrthant_iff] at hy
    rw [← hy.2]; exact Finset.sum_nonneg fun i _ ↦ by simpa [a] using hy.1 i
  have hF0 : firstMeetLocus f a = {(0 : ι → ℝ)} := by
    ext x; rw [mem_firstMeetLocus_iff, hΓ, mem_nonnegOrthant_iff, hmin, Set.mem_singleton_iff]
    refine ⟨fun ⟨hx, hsum⟩ ↦ funext fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hx j).mp (by simpa [a, dotProduct] using hsum)
        i (Finset.mem_univ i),
      fun hx ↦ hx ▸ ⟨fun _ ↦ le_rfl, by simp [dotProduct]⟩⟩
  have hface0 : IsFace f {(0 : ι → ℝ)} := (isFace_def _ _).mpr <| Or.inl <|
    hF0 ▸ (isProperFace_iff_exists_firstMeetLocus (isNewtonNonCritical_ne_zero hf)).mpr
      ⟨a, ha_nn, ha_ne0, rfl⟩
  have hpoly0 : facePoly f {(0 : ι → ℝ)} = MvPolynomial.C (f.coeff 0) := by
    classical
    ext ω; rw [coeff_facePoly, MvPolynomial.coeff_C]
    have hiff : MvPolynomial.exponentCast ω = (0 : ι → ℝ) ↔ ω = 0 :=
      ⟨fun h ↦ Finsupp.ext fun i ↦ Nat.cast_eq_zero.mp (congr_fun h i),
       fun h ↦ h ▸ funext fun _ ↦ by simp⟩
    simp only [Set.mem_singleton_iff, hiff]
    by_cases hω : ω = 0
    · subst hω; simp
    · simp [hω, Ne.symm hω]
  apply (isNewtonNonCritical_def K f).mp hf {(0 : ι → ℝ)} hface0 (fun _ ↦ 1)
  rw [hpoly0, MvPolynomial.map_C, isCriticalPoint_def]; intro _; simp

/-- Multiplying a Newton non-critical polynomial by a nonzero constant in `𝒪[K]` preserves
Newton non-criticality. -/
theorem isNewtonNonCritical_C_mul {c : 𝒪[K]} (hc : c ≠ 0) {f : MvPolynomial ι 𝒪[K]}
    (hf : IsNewtonNonCritical K f) : IsNewtonNonCritical K (MvPolynomial.C c * f) := by
  have hsupp : (MvPolynomial.C c * f).support = f.support := by
    ext ω; simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul, ne_eq,
      mul_eq_zero, hc, false_or]
  have hfacePoly : ∀ τ, facePoly (MvPolynomial.C c * f) τ = MvPolynomial.C c * facePoly f τ := by
    classical
    intro τ; ext ω
    rw [coeff_facePoly, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, coeff_facePoly]
    split_ifs <;> simp
  rw [isNewtonNonCritical_def] at hf ⊢
  intro τ hτ x hcrit
  apply hf τ ((isFace_iff_of_support_eq hsupp τ).mp hτ) x
  rw [isCriticalPoint_def] at hcrit ⊢
  intro i; have hi := hcrit i
  rw [hfacePoly τ, map_mul, MvPolynomial.map_C, Derivation.leibniz, MvPolynomial.pderiv_C,
    smul_zero, add_zero, smul_eq_mul, map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self,
    RingHom.id_apply] at hi
  exact (mul_eq_zero.mp hi).resolve_left fun h0 ↦ hc (Subtype.ext h0)

private lemma pderiv_monomialScale {R : Type*} [CommRing R] {ι : Type*}
    (p : R) (a : ι → ℕ) (f : MvPolynomial ι R) (i : ι) :
    MvPolynomial.pderiv i (monomialScale p a f) =
      MvPolynomial.C (p ^ a i) * monomialScale p a (MvPolynomial.pderiv i f) := by
  induction f using MvPolynomial.induction_on with
  | C _ => simp
  | add _ _ h₁ h₂ => simp [h₁, h₂, mul_add]
  | mul_X _ j h₁ =>
    simp only [monomialScale_mul, monomialScale_X, Derivation.leibniz, MvPolynomial.pderiv_C,
      smul_eq_mul, h₁]
    by_cases hji : j = i
    · subst hji; simp; ring
    · simp [hji]; ring

private lemma aeval_monomialScale {R : Type*} [CommRing R] {ι : Type*}
    (p : R) (a : ι → ℕ) (f : MvPolynomial ι R) (x : ι → R) :
    MvPolynomial.aeval x (monomialScale p a f) =
      MvPolynomial.aeval (fun j ↦ p ^ a j * x j) f := by
  induction f using MvPolynomial.induction_on with
  | C _ => simp
  | add _ _ h₁ h₂ => simp only [monomialScale_add, map_add, h₁, h₂]
  | mul_X _ _ h₁ => simp only [monomialScale_mul, monomialScale_X, map_mul, h₁,
      MvPolynomial.aeval_C, MvPolynomial.aeval_X, Algebra.algebraMap_self, RingHom.id_apply]

private lemma map_monomialScale {R S : Type*} [CommRing R] [CommRing S] {ι : Type*}
    (φ : R →+* S) (p : R) (a : ι → ℕ) (f : MvPolynomial ι R) :
    (monomialScale p a f).map φ = monomialScale (φ p) a (f.map φ) := by
  induction f using MvPolynomial.induction_on with
  | C _ => simp
  | add _ _ h₁ h₂ => simp [h₁, h₂]
  | mul_X _ _ h₁ => simp [h₁]

/-- Diagonal monomial scaling by a nonzero `π ∈ 𝒪[K]` preserves Newton non-criticality. -/
theorem isNewtonNonCritical_monomialScale {π : 𝒪[K]} (hπ : π ≠ 0) (a : ι → ℕ)
    {f : MvPolynomial ι 𝒪[K]} (hf : IsNewtonNonCritical K f) :
    IsNewtonNonCritical K (monomialScale π a f) := by
  have hsupp : (monomialScale π a f).support = f.support := by
    ext ω; simp only [MvPolynomial.mem_support_iff, coeff_monomialScale, ne_eq, mul_eq_zero,
      pow_eq_zero_iff', hπ, false_and, false_or]
  have hfacePoly : ∀ τ, facePoly (monomialScale π a f) τ = monomialScale π a (facePoly f τ) := by
    classical
    intro τ; ext ω
    rw [coeff_facePoly, coeff_monomialScale, coeff_monomialScale, coeff_facePoly]
    split_ifs <;> simp
  have hπK : (algebraMap 𝒪[K] K π) ≠ 0 := fun h0 ↦ hπ (Subtype.ext h0)
  rw [isNewtonNonCritical_def] at hf ⊢
  intro τ hτ x hcrit
  let y : ι → Kˣ := fun j ↦ Units.mk0 ((algebraMap 𝒪[K] K π) ^ a j) (pow_ne_zero _ hπK) * x j
  apply hf τ ((isFace_iff_of_support_eq hsupp τ).mp hτ) y
  rw [isCriticalPoint_def] at hcrit ⊢
  intro i; have hi := hcrit i
  rw [hfacePoly τ, map_monomialScale, pderiv_monomialScale, map_mul, MvPolynomial.aeval_C,
    Algebra.algebraMap_self, RingHom.id_apply, aeval_monomialScale] at hi
  simpa [y] using (mul_eq_zero.mp hi).resolve_left (pow_ne_zero (a i) hπK)

/-- If `f` is Newton non-critical and `τ` is any face of `Γ_f`, then `f_τ` has no critical points
in `(𝒪[K]ˣ)^ι`. -/
theorem not_isCriticalPoint_facePoly_on_units {f : MvPolynomial ι 𝒪[K]}
    (hf : IsNewtonNonCritical K f) {τ : Set (ι → ℝ)} (hτ : IsFace f τ) {P : ι → 𝒪[K]}
    (hP : P ∈ preimageResidueInt K {Pbar : ι → 𝓀[K] | ∀ i, Pbar i ≠ 0}) :
    ¬ IsCriticalPoint (facePoly f τ) P := by
  intro hcrit; rw [mem_preimageResidueInt_iff] at hP
  have hPne : ∀ i : ι, (P i : K) ≠ 0 := fun i h0 ↦
    hP i (by simp [show P i = 0 from Subtype.ext h0])
  let x : ι → Kˣ := fun i ↦ Units.mk0 (P i : K) (hPne i)
  apply (isNewtonNonCritical_def K f).mp hf τ hτ x
  rw [isCriticalPoint_def] at hcrit ⊢
  intro i
  have hmap : MvPolynomial.aeval (fun j ↦ (x j : K))
      (MvPolynomial.pderiv i ((facePoly f τ).map (algebraMap 𝒪[K] K))) =
      algebraMap 𝒪[K] K (MvPolynomial.aeval P (MvPolynomial.pderiv i (facePoly f τ))) := by
    rw [MvPolynomial.pderiv_map, MvPolynomial.aeval_map_algebraMap]
    change MvPolynomial.eval₂ (algebraMap 𝒪[K] K) (fun j ↦ algebraMap 𝒪[K] K (P j))
      (MvPolynomial.pderiv i (facePoly f τ)) =
      algebraMap 𝒪[K] K (MvPolynomial.eval P (MvPolynomial.pderiv i (facePoly f τ)))
    exact (MvPolynomial.hom_eval₂ _ (RingHom.id 𝒪[K]) (algebraMap 𝒪[K] K) P).symm
  rw [hmap, hcrit i, map_zero]

/-- If `f` is Newton non-critical, then `f` has no critical points in `(𝒪[K]ˣ)^ι`. -/
theorem not_isCriticalPoint_on_units {f : MvPolynomial ι 𝒪[K]}
    (hf : IsNewtonNonCritical K f) {P : ι → 𝒪[K]}
    (hP : P ∈ preimageResidueInt K {Pbar : ι → 𝓀[K] | ∀ i, Pbar i ≠ 0}) :
    ¬ IsCriticalPoint f P := by
  simpa [facePoly_newtonPolyhedron] using
    not_isCriticalPoint_facePoly_on_units hf ((isFace_def _ _).mpr (Or.inr rfl)) hP

end NewtonNonCriticalAPI

end Papers.arxiv_2412_08354
