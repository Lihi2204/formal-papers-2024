module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cory D. Hauck, Qiwei Sheng, Yulong Xing,
   "New Asymptotic Preserving, Hybrid Discontinuous Galerkin Methods the Radiation Transport
   Equation with Isotropic Scattering and Diffusive Scaling", arXiv:2404.10159,
   https://arxiv.org/abs/2404.10159. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetGaussGreen
public import PaperLib.Analysis.NonlinearKineticDecoupling.VlasovGevrey
public import PaperLib.NumericalAnalysis.FiniteElement.BrokenPolynomial
public import PaperLib.NumericalAnalysis.FiniteElement.HyperrectangleSobolev.Approximation
public import PaperLib.NumericalAnalysis.FiniteElement.PolyhedronTrace
public import Papers.arxiv_2404_10159.SphericalHarmonics

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Periodic Polyhedral Meshes, Local Polynomial Spaces, and Torus Quotient

Formalizes the spatial domain $[0, 1]^3$ and 3-torus $\mathbb{T}^3$ quotient map, local total-degree
($\mathbb{P}_k$) and tensor-product ($\mathbb{Q}_k$) polynomial spaces, regular periodic polyhedral
partitions $\mathcal{T}^h$ with paired facets, facet Hausdorff measure change-of-variables, cellwise
Gauss--Green integration by parts, and facet vanishing from $L^2(\Gamma)$ integrals.

## Main declarations

- `unitCubeOpen`, `unitCubeClosed`, `PolyElementKind`, `localPolySpace`,
  `localPolySpace_le_polyFunSubmodule`, `partialDeriv_mem_localPolySpace`.
- `intShiftE3`, `toUnitAddTorus_add_intShiftE3`, `isQuotientMap_toUnitAddTorus`.
- `PeriodicPolyhedralPartition`, `setIntegral_facet_partner`, `setIntegral_cell_fderiv_apply`,
  `setIntegral_cell_mul_fderiv_apply`, `facet_eqOn_zero_of_setIntegral_sq_eq_zero`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal ContDiff RealInnerProductSpace Topology

namespace Papers.arxiv_2404_10159

local notation "T3" => UnitAddTorus (Fin 3)

/-! ### Section 1: Spatial Domains and Local Polynomial Spaces -/

section DomainsAndPolynomials

/-- Open unit cube $(0, 1)^3 \subset \mathbb{R}^3$. -/
def unitCubeOpen : Set E3 := (FiniteElement.openBox (0 : Fin 3 → ℝ) 1 : Set E3)

/-- Explicit definition of `unitCubeOpen`. -/
theorem unitCubeOpen_def :
    unitCubeOpen = (FiniteElement.openBox (0 : Fin 3 → ℝ) 1 : Set E3) := by rfl

/-- Pointwise membership in `unitCubeOpen`. -/
@[simp, grind =]
theorem mem_unitCubeOpen_iff {x : E3} :
    x ∈ unitCubeOpen ↔ ∀ i : Fin 3, 0 < x i ∧ x i < 1 := by
  rw [unitCubeOpen_def, SetLike.mem_coe, FiniteElement.mem_openBox_iff]
  simp

/-- `unitCubeOpen` coincides with the half-space presentation of `(0, 1)^3`. -/
theorem unitCubeOpen_eq_openPolyhedron :
    unitCubeOpen =
      TauCeti.openPolyhedron (TauCeti.unitCubeNormal 3) (TauCeti.unitCubeThreshold 3) := by
  rw [TauCeti.openPolyhedron_unitCube 3]
  ext x
  simp

/-- `unitCubeOpen` is open in `E3`. -/
theorem isOpen_unitCubeOpen : IsOpen unitCubeOpen := by
  rw [unitCubeOpen_def]
  exact (FiniteElement.openBox (0 : Fin 3 → ℝ) 1).isOpen

/-- `unitCubeOpen` is bounded in `E3`. -/
theorem isBounded_unitCubeOpen : IsBounded unitCubeOpen := by
  rw [unitCubeOpen_def]
  exact FiniteElement.isBounded_openBox 0 1

/-- `unitCubeOpen` has Lebesgue volume `1`. -/
theorem volume_unitCubeOpen : volume unitCubeOpen = 1 := by
  rw [unitCubeOpen_def, FiniteElement.volume_openBox]
  simp

/-- Closed unit cube $[0, 1]^3 \subset \mathbb{R}^3$. -/
def unitCubeClosed : Set E3 := {x : E3 | ∀ i, 0 ≤ x i ∧ x i ≤ 1}

/-- Explicit definition of `unitCubeClosed`. -/
theorem unitCubeClosed_def :
    unitCubeClosed = {x : E3 | ∀ i, 0 ≤ x i ∧ x i ≤ 1} := by rfl

/-- Pointwise membership in `unitCubeClosed`. -/
@[simp, grind =]
theorem mem_unitCubeClosed_iff {x : E3} :
    x ∈ unitCubeClosed ↔ ∀ i : Fin 3, 0 ≤ x i ∧ x i ≤ 1 := by
  rw [unitCubeClosed_def, Set.mem_ofPred_eq]

/-- `unitCubeClosed` coincides with `TauCeti.closedPolyhedron` of the unit cube. -/
theorem unitCubeClosed_eq_closedPolyhedron :
    unitCubeClosed =
      TauCeti.closedPolyhedron (TauCeti.unitCubeNormal 3) (TauCeti.unitCubeThreshold 3) := by
  rw [TauCeti.closedPolyhedron_unitCube 3]
  rfl

/-- `unitCubeClosed` is closed in `E3`. -/
theorem isClosed_unitCubeClosed : IsClosed unitCubeClosed := by
  rw [unitCubeClosed_eq_closedPolyhedron]
  exact TauCeti.isClosed_closedPolyhedron _ _

/-- Closure of `unitCubeOpen` equals `unitCubeClosed`. -/
theorem closure_unitCubeOpen_eq : closure unitCubeOpen = unitCubeClosed := by
  rw [unitCubeOpen_eq_openPolyhedron, unitCubeClosed_eq_closedPolyhedron]
  exact TauCeti.closure_openPolyhedron_eq_closedPolyhedron
    (TauCeti.nonempty_and_isBounded_openPolyhedron_unitCube 3).1

/-- `unitCubeClosed` is compact in `E3`. -/
theorem isCompact_unitCubeClosed : IsCompact unitCubeClosed := by
  rw [← closure_unitCubeOpen_eq]
  exact isBounded_unitCubeOpen.isCompact_closure

/-- `unitCubeOpen` is contained in `unitCubeClosed`. -/
theorem unitCubeOpen_subset_unitCubeClosed : unitCubeOpen ⊆ unitCubeClosed := fun _ hx ↦
  mem_unitCubeClosed_iff.mpr fun i ↦
    ⟨(mem_unitCubeOpen_iff.mp hx i).1.le, (mem_unitCubeOpen_iff.mp hx i).2.le⟩

/-- Element geometry type determining whether local polynomials are total-degree $\mathbb{P}_k$
(simplicial) or tensor-product $\mathbb{Q}_k$ (rectangular). -/
inductive PolyElementKind
  | simplicial
  | rectangular
  deriving DecidableEq

/-- Local polynomial space on `E3` of degree at most `k` ($\mathbb{P}_k$ or $\mathbb{Q}_k$). -/
def localPolySpace (kind : PolyElementKind) (k : ℕ) : Submodule ℝ (E3 → ℝ) :=
  match kind with
  | .simplicial => FiniteElement.totalDegreePolySubmodule 3 k
  | .rectangular => FiniteElement.coordPolySubmodule (fun _ ↦ k)

/-- Explicit definition of `localPolySpace .simplicial`. -/
theorem localPolySpace_simplicial (k : ℕ) :
    localPolySpace .simplicial k = FiniteElement.totalDegreePolySubmodule 3 k := by rfl

/-- Explicit definition of `localPolySpace .rectangular`. -/
theorem localPolySpace_rectangular (k : ℕ) :
    localPolySpace .rectangular k = FiniteElement.coordPolySubmodule (fun _ ↦ k) := by rfl

/-- Membership in `localPolySpace .simplicial`. -/
@[simp, grind =]
theorem mem_localPolySpace_simplicial_iff {k : ℕ} {p : E3 → ℝ} :
    p ∈ localPolySpace .simplicial k ↔ p ∈ FiniteElement.totalDegreePolySubmodule 3 k := by
  rw [localPolySpace_simplicial]

/-- Membership in `localPolySpace .rectangular`. -/
@[simp, grind =]
theorem mem_localPolySpace_rectangular_iff {k : ℕ} {p : E3 → ℝ} :
    p ∈ localPolySpace .rectangular k ↔ p ∈ FiniteElement.coordPolySubmodule (fun _ ↦ k) := by
  rw [localPolySpace_rectangular]

/-- Every total-degree polynomial of degree `≤ k` lies in $\mathbb{Q}_k$. -/
theorem localPolySpace_simplicial_le_rectangular (k : ℕ) :
    localPolySpace .simplicial k ≤ localPolySpace .rectangular k := by
  rw [localPolySpace_simplicial, localPolySpace_rectangular]
  exact FiniteElement.totalDegreePolySubmodule_le_coordPolySubmodule fun _ ↦ le_rfl

/-- Monotonicity of `localPolySpace` in the polynomial degree `k`. -/
theorem localPolySpace_mono {kind : PolyElementKind} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    localPolySpace kind k₁ ≤ localPolySpace kind k₂ := by
  cases kind
  · rw [localPolySpace_simplicial, localPolySpace_simplicial]
    exact FiniteElement.totalDegreePolySubmodule_mono hk
  · rw [localPolySpace_rectangular, localPolySpace_rectangular]
    nth_rw 1 [FiniteElement.coordPolySubmodule_def]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨α, hα, rfl⟩
    exact FiniteElement.monomialFun_mem_coordPolySubmodule fun i ↦ (hα i).trans hk

/-- Every `localPolySpace kind k` is finite-dimensional over `ℝ`. -/
instance finiteDimensional_localPolySpace (kind : PolyElementKind) (k : ℕ) :
    FiniteDimensional ℝ (localPolySpace kind k) := by
  cases kind
  · rw [localPolySpace_simplicial]
    exact FiniteElement.finiteDimensional_totalDegreePolySubmodule 3 k
  · rw [localPolySpace_rectangular]
    exact FiniteElement.finiteDimensional_coordPolySubmodule (fun _ ↦ k)

/-- Total-degree upper bound for `localPolySpace kind k`. -/
def polyDegreeBound (kind : PolyElementKind) (k : ℕ) : ℕ :=
  match kind with
  | .simplicial => k
  | .rectangular => 3 * k

lemma polyDegreeBound_simplicial (k : ℕ) : polyDegreeBound .simplicial k = k := by rfl

lemma polyDegreeBound_rectangular (k : ℕ) : polyDegreeBound .rectangular k = 3 * k := by rfl

/-- Every polynomial in `localPolySpace kind k` lies in the canonical `Module.polyFunSubmodule`
of total degree `polyDegreeBound kind k`. -/
theorem localPolySpace_le_polyFunSubmodule (kind : PolyElementKind) (k : ℕ) :
    localPolySpace kind k ≤ Module.polyFunSubmodule E3 (polyDegreeBound kind k) := by
  have hmono_mem : ∀ {d : ℕ} {α : Fin 3 → ℕ}, (∑ i : Fin 3, α i) ≤ d →
      FiniteElement.monomialFun α ∈ Module.polyFunSubmodule E3 d := by
    intro d α hα
    rw [Module.mem_polyFunSubmodule_euclidean_iff]
    let m : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm α
    refine ⟨MvPolynomial.monomial m (1 : ℝ), ?_, fun x ↦ ?_⟩
    · rw [MvPolynomial.mem_restrictTotalDegree]
      refine (MvPolynomial.totalDegree_monomial_le m 1).trans ?_
      simpa [m, Finsupp.sum_fintype] using hα
    · rw [FiniteElement.monomialFun_def, MvPolynomial.eval_monomial, one_mul,
        Finsupp.prod_fintype _ _ (fun _ ↦ by simp)]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [m]
  cases kind
  · rw [localPolySpace_simplicial, FiniteElement.totalDegreePolySubmodule_def,
      polyDegreeBound_simplicial]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨α, hα, rfl⟩
    exact hmono_mem hα
  · rw [localPolySpace_rectangular, FiniteElement.coordPolySubmodule_def,
      polyDegreeBound_rectangular]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨α, hα, rfl⟩
    have hsum : (∑ i : Fin 3, α i) ≤ 3 * k := by
      calc (∑ i : Fin 3, α i) ≤ ∑ _i : Fin 3, k := Finset.sum_le_sum fun i _ ↦ hα i
        _ = 3 * k := by simp
    exact hmono_mem hsum

/-- Every constant function belongs to `localPolySpace kind k`. -/
theorem const_mem_localPolySpace (kind : PolyElementKind) (k : ℕ) (c : ℝ) :
    (fun _ : E3 ↦ c) ∈ localPolySpace kind k := by
  have h1 : (fun _ : E3 ↦ c) = c • FiniteElement.monomialFun (0 : Fin 3 → ℕ) := by
    ext x; simp [FiniteElement.monomialFun_def]
  rw [h1]
  refine Submodule.smul_mem _ c ?_
  cases kind
  · rw [localPolySpace_simplicial]
    exact FiniteElement.monomialFun_mem_totalDegreePolySubmodule (by simp)
  · rw [localPolySpace_rectangular]
    exact FiniteElement.monomialFun_mem_coordPolySubmodule (fun _ ↦ Nat.zero_le k)

/-- Every polynomial in `localPolySpace kind k` is $C^\infty$ smooth on `E3`. -/
theorem contDiff_of_mem_localPolySpace {kind : PolyElementKind} {k : ℕ} {p : E3 → ℝ}
    (hp : p ∈ localPolySpace kind k) : ContDiff ℝ (⊤ : ℕ∞) p := by
  cases kind
  · rw [localPolySpace_simplicial] at hp
    exact FiniteElement.contDiff_of_mem_totalDegreePolySubmodule hp
  · rw [localPolySpace_rectangular] at hp
    exact FiniteElement.contDiff_of_mem_coordPolySubmodule hp

/-- Every polynomial in `localPolySpace kind k` is real-analytic on all of `E3`. -/
theorem analyticOnNhd_of_mem_localPolySpace {kind : PolyElementKind} {k : ℕ} {p : E3 → ℝ}
    (hp : p ∈ localPolySpace kind k) : AnalyticOnNhd ℝ p Set.univ :=
  FiniteElement.analyticOnNhd_of_mem_polyFunSubmodule
    (localPolySpace_le_polyFunSubmodule kind k hp)

/-- Identity theorem: a polynomial in `localPolySpace kind k` vanishing on a nonempty open set
vanishes identically on `E3`. -/
theorem eq_zero_of_eqOn_open_of_mem_localPolySpace {kind : PolyElementKind} {k : ℕ}
    {p : E3 → ℝ} (hp : p ∈ localPolySpace kind k) {U : Set E3} (hUo : IsOpen U)
    (hUne : U.Nonempty) (hpU : ∀ x ∈ U, p x = 0) : p = 0 :=
  FiniteElement.polyFunSubmodule_eq_zero_of_eqOn_zero (by rwa [hUo.interior_eq])
    (localPolySpace_le_polyFunSubmodule kind k hp) hpU

/-- Every polynomial of degree `k = 0` in `localPolySpace kind 0` is globally constant. -/
theorem exists_eq_const_of_mem_localPolySpace_zero {kind : PolyElementKind} {p : E3 → ℝ}
    (hp : p ∈ localPolySpace kind 0) : ∃ c : ℝ, p = fun _ ↦ c := by
  have hrect : p ∈ localPolySpace .rectangular 0 := by
    cases kind
    · exact localPolySpace_simplicial_le_rectangular 0 hp
    · exact hp
  rw [localPolySpace_rectangular, FiniteElement.coordPolySubmodule_def] at hrect
  refine Submodule.span_induction ?_ ⟨0, rfl⟩ ?_ ?_ hrect
  · rintro _ ⟨α, hα, rfl⟩
    have hα0 : α = 0 := funext fun i ↦ Nat.eq_zero_of_le_zero (hα i)
    refine ⟨1, ?_⟩
    ext x
    simp [FiniteElement.monomialFun_def, hα0]
  · rintro _ _ _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
    exact ⟨c₁ + c₂, rfl⟩
  · rintro c _ _ ⟨c₁, rfl⟩
    exact ⟨c * c₁, rfl⟩

private lemma fderiv_monomialFun_single (α : Fin 3 → ℕ) (i : Fin 3) (x : E3) :
    fderiv ℝ (FiniteElement.monomialFun α) x (EuclideanSpace.single i (1 : ℝ)) =
      if α i = 0 then 0 else
        (α i : ℝ) * FiniteElement.monomialFun (Function.update α i (α i - 1)) x := by
  let e : E3 := EuclideanSpace.single i (1 : ℝ)
  let C : ℝ := ∏ j ∈ Finset.univ.erase i, (x j) ^ (α j)
  let g : ℝ → ℝ := fun t ↦ C * (x i + t) ^ (α i)
  have hg_eq : (fun t : ℝ ↦ FiniteElement.monomialFun α (x + t • e)) = g := by
    ext t
    simp only [FiniteElement.monomialFun_def, g, C]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hrest : ∏ j ∈ Finset.univ.erase i, ((x + t • e) j) ^ (α j) =
        ∏ j ∈ Finset.univ.erase i, (x j) ^ (α j) :=
      Finset.prod_congr rfl fun j hj ↦ by
        have hji : j ≠ i := Finset.ne_of_mem_erase hj
        simp [e, EuclideanSpace.single, hji]
    have hself : (x + t • e) i = x i + t := by
      simp [e, EuclideanSpace.single]
    rw [hrest, hself, mul_comm]
  have hd_line : HasDerivAt (fun t : ℝ ↦ x + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
  have hd_f : HasFDerivAt (FiniteElement.monomialFun α)
      (fderiv ℝ (FiniteElement.monomialFun α) x) (x + (0 : ℝ) • e) := by
    simpa using ((FiniteElement.contDiff_monomialFun α).differentiable
      (by simp) x).hasFDerivAt
  have hd_comp := hd_f.comp_hasDerivAt (0 : ℝ) hd_line
  change HasDerivAt (fun t : ℝ ↦ FiniteElement.monomialFun α (x + t • e)) _ 0 at hd_comp
  rw [hg_eq] at hd_comp
  have hg_deriv : HasDerivAt g
      (if α i = 0 then 0 else
        (α i : ℝ) * FiniteElement.monomialFun (Function.update α i (α i - 1)) x) 0 := by
    by_cases h0 : α i = 0
    · simp only [h0, ↓reduceIte, pow_zero, mul_one, g]
      exact hasDerivAt_const 0 C
    · simp only [h0, ↓reduceIte]
      have hlin : HasDerivAt (fun t : ℝ ↦ x i + t) 1 0 := (hasDerivAt_id 0).const_add (x i)
      have hpow : HasDerivAt (fun t : ℝ ↦ (x i + t) ^ (α i))
          ((α i : ℝ) * (x i + 0) ^ (α i - 1) * 1) 0 := hlin.pow (α i)
      have hmul : HasDerivAt g (C * ((α i : ℝ) * (x i + 0) ^ (α i - 1) * 1)) 0 :=
        hpow.const_mul C
      convert hmul using 1
      simp only [add_zero, mul_one, FiniteElement.monomialFun_def]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
      have hrest : ∏ j ∈ Finset.univ.erase i, (x j) ^ (Function.update α i (α i - 1) j) = C :=
        Finset.prod_congr rfl fun j hj ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hrest]; ring
  exact hd_comp.unique hg_deriv

private lemma partialDeriv_monomialFun_eq (α : Fin 3 → ℕ) (i : Fin 3) :
    (fun x : E3 ↦ fderiv ℝ (FiniteElement.monomialFun α) x (EuclideanSpace.single i (1 : ℝ))) =
      if α i = 0 then (0 : E3 → ℝ)
      else (α i : ℝ) • FiniteElement.monomialFun (Function.update α i (α i - 1)) := by
  ext x; split_ifs with h0 <;> simp [fderiv_monomialFun_single, h0]

/-- Every partial derivative $\partial_i p$ of $p \in \mathrm{localPolySpace}\ \mathrm{kind}\ k$
lies in $\mathrm{localPolySpace}\ \mathrm{kind}\ k$ (and vanishes when $k = 0$). -/
theorem partialDeriv_mem_localPolySpace {kind : PolyElementKind} {k : ℕ} {p : E3 → ℝ}
    (hp : p ∈ localPolySpace kind k) (i : Fin 3) :
    (fun x : E3 ↦ fderiv ℝ p x (EuclideanSpace.single i (1 : ℝ))) ∈ localPolySpace kind k := by
  have hadd : ∀ {f g : E3 → ℝ}, ContDiff ℝ (⊤ : ℕ∞) f → ContDiff ℝ (⊤ : ℕ∞) g →
      (fun x : E3 ↦ fderiv ℝ (f + g) x (EuclideanSpace.single i (1 : ℝ))) =
        (fun x : E3 ↦ fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ))) +
          (fun x : E3 ↦ fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ))) := by
    intro f g hf hg; ext x
    rw [fderiv_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]; rfl
  have hsmul : ∀ (c : ℝ) {f : E3 → ℝ}, ContDiff ℝ (⊤ : ℕ∞) f →
      (fun x : E3 ↦ fderiv ℝ (c • f) x (EuclideanSpace.single i (1 : ℝ))) =
        c • (fun x : E3 ↦ fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ))) := by
    intro c f hf; ext x
    rw [fderiv_const_smul (hf.differentiable (by simp) x)]; rfl
  have hzero : (fun x : E3 ↦ fderiv ℝ (0 : E3 → ℝ) x (EuclideanSpace.single i (1 : ℝ))) = 0 := by
    ext x
    change fderiv ℝ (fun _ : E3 ↦ (0 : ℝ)) x (EuclideanSpace.single i (1 : ℝ)) = 0
    simp
  cases kind
  · rw [localPolySpace_simplicial, FiniteElement.totalDegreePolySubmodule_def] at hp
    refine Submodule.span_induction
      (p := fun q _ ↦ (fun x : E3 ↦
        fderiv ℝ q x (EuclideanSpace.single i (1 : ℝ))) ∈ localPolySpace .simplicial k)
      ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨α, hα, rfl⟩
      rw [partialDeriv_monomialFun_eq]
      split_ifs with h0
      · exact Submodule.zero_mem _
      · rw [localPolySpace_simplicial]
        refine Submodule.smul_mem _ _ (FiniteElement.monomialFun_mem_totalDegreePolySubmodule ?_)
        have hsum : (∑ j : Fin 3, Function.update α i (α i - 1) j) ≤ ∑ j : Fin 3, α j :=
          Finset.sum_le_sum fun j _ ↦ by
            by_cases hji : j = i
            · subst hji; simp
            · simp [Function.update_of_ne hji]
        exact hsum.trans hα
    · rw [hzero]; exact Submodule.zero_mem _
    · intro f g hf hg hf' hg'
      rw [← FiniteElement.totalDegreePolySubmodule_def] at hf hg
      rw [hadd (FiniteElement.contDiff_of_mem_totalDegreePolySubmodule hf)
        (FiniteElement.contDiff_of_mem_totalDegreePolySubmodule hg)]
      exact Submodule.add_mem _ hf' hg'
    · intro c f hf hf'
      rw [← FiniteElement.totalDegreePolySubmodule_def] at hf
      rw [hsmul c (FiniteElement.contDiff_of_mem_totalDegreePolySubmodule hf)]
      exact Submodule.smul_mem _ _ hf'
  · rw [localPolySpace_rectangular, FiniteElement.coordPolySubmodule_def] at hp
    refine Submodule.span_induction
      (p := fun q _ ↦ (fun x : E3 ↦
        fderiv ℝ q x (EuclideanSpace.single i (1 : ℝ))) ∈ localPolySpace .rectangular k)
      ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨α, hα, rfl⟩
      rw [partialDeriv_monomialFun_eq]
      split_ifs with h0
      · exact Submodule.zero_mem _
      · rw [localPolySpace_rectangular]
        refine Submodule.smul_mem _ _ (FiniteElement.monomialFun_mem_coordPolySubmodule fun j ↦ ?_)
        by_cases hji : j = i
        · subst hji; simpa using (Nat.sub_le (α j) 1).trans (hα j)
        · simpa [Function.update_of_ne hji] using hα j
    · rw [hzero]; exact Submodule.zero_mem _
    · intro f g hf hg hf' hg'
      rw [← FiniteElement.coordPolySubmodule_def] at hf hg
      rw [hadd (FiniteElement.contDiff_of_mem_coordPolySubmodule hf)
        (FiniteElement.contDiff_of_mem_coordPolySubmodule hg)]
      exact Submodule.add_mem _ hf' hg'
    · intro c f hf hf'
      rw [← FiniteElement.coordPolySubmodule_def] at hf
      rw [hsmul c (FiniteElement.contDiff_of_mem_coordPolySubmodule hf)]
      exact Submodule.smul_mem _ _ hf'

/-- Partial derivatives of degree-0 polynomials vanish identically. -/
theorem partialDeriv_eq_zero_of_mem_localPolySpace_zero {kind : PolyElementKind} {p : E3 → ℝ}
    (hp : p ∈ localPolySpace kind 0) (i : Fin 3) (x : E3) :
    fderiv ℝ p x (EuclideanSpace.single i (1 : ℝ)) = 0 := by
  obtain ⟨c, rfl⟩ := exists_eq_const_of_mem_localPolySpace_zero hp
  simp

end DomainsAndPolynomials

/-! ### Section 2: Torus Integer Shifts and Quotient Map -/

section TorusQuotient

/-- Embed an integer lattice vector $z \in \mathbb{Z}^3$ into `E3`. -/
def intShiftE3 (z : Fin 3 → ℤ) : E3 := WithLp.toLp 2 (fun i : Fin 3 ↦ (z i : ℝ))

/-- Explicit definition of `intShiftE3`. -/
theorem intShiftE3_def (z : Fin 3 → ℤ) :
    intShiftE3 z = WithLp.toLp 2 (fun i : Fin 3 ↦ (z i : ℝ)) := by rfl

/-- Coordinate application of `intShiftE3`. -/
@[simp, grind =]
theorem intShiftE3_apply (z : Fin 3 → ℤ) (i : Fin 3) : intShiftE3 z i = (z i : ℝ) := by
  rw [intShiftE3_def]

@[simp]
theorem intShiftE3_zero : intShiftE3 (0 : Fin 3 → ℤ) = 0 := by
  ext i; simp

@[simp]
theorem intShiftE3_add (z₁ z₂ : Fin 3 → ℤ) :
    intShiftE3 (z₁ + z₂) = intShiftE3 z₁ + intShiftE3 z₂ := by
  ext i; simp

@[simp]
theorem intShiftE3_neg (z : Fin 3 → ℤ) : intShiftE3 (-z) = -intShiftE3 z := by
  ext i; simp

@[simp]
theorem intShiftE3_sub (z₁ z₂ : Fin 3 → ℤ) :
    intShiftE3 (z₁ - z₂) = intShiftE3 z₁ - intShiftE3 z₂ := by
  ext i; simp

/-- Integer lattice shifts map to `0` under the unit torus projection `toUnitAddTorus`. -/
@[simp]
theorem toUnitAddTorus_intShiftE3 (z : Fin 3 → ℤ) :
    toUnitAddTorus (intShiftE3 z) = 0 := by
  ext i
  rw [MeasureTheory.toUnitAddTorus_apply, intShiftE3_apply, Pi.zero_apply,
    QuotientAddGroup.eq_zero_iff]
  exact ⟨z i, by simp⟩

/-- Integer lattice shifts act trivially on the unit torus projection `toUnitAddTorus`. -/
theorem toUnitAddTorus_add_intShiftE3 (x : E3) (z : Fin 3 → ℤ) :
    toUnitAddTorus (x + intShiftE3 z) = toUnitAddTorus x := by
  rw [MeasureTheory.toUnitAddTorus_add, toUnitAddTorus_intShiftE3, add_zero]

/-- `toUnitAddTorus : E3 → T3` is an open map. -/
theorem isOpenMap_toUnitAddTorus : IsOpenMap (toUnitAddTorus (d := 3)) := by
  intro U hU
  rw [isOpen_iff_forall_mem_open]
  rintro x ⟨y, hyU, rfl⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU y hyU
  let δ : ℝ := r / 3
  have hδ : 0 < δ := by positivity
  let V : Fin 3 → Set UnitAddCircle :=
    fun i ↦ ((QuotientAddGroup.mk : ℝ → UnitAddCircle) '' Metric.ball (y i) δ)
  have hV_open : ∀ i : Fin 3, IsOpen (V i) := fun i ↦
    QuotientAddGroup.isOpenMap_coe _ isOpen_ball
  refine ⟨Set.pi Set.univ V, ?_, isOpen_set_pi Set.finite_univ fun i _ ↦ hV_open i,
    fun i _ ↦ ⟨y i, mem_ball_self hδ, ?_⟩⟩
  · intro w hw
    choose z hz hzw using fun i : Fin 3 ↦ hw i (Set.mem_univ i)
    let z' : E3 := WithLp.toLp 2 z
    have hz'_ball : z' ∈ Metric.ball y r := by
      rw [Metric.mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hr.le,
        EuclideanSpace.norm_sq_eq]
      have hcomp (i : Fin 3) : ‖z' i - y i‖ ^ 2 < δ ^ 2 := by
        have hi : ‖z' i - y i‖ < δ := by simpa [z', dist_eq_norm] using hz i
        nlinarith [norm_nonneg (z' i - y i)]
      have hsum : ∑ i : Fin 3, ‖z' i - y i‖ ^ 2 < ∑ _i : Fin 3, δ ^ 2 :=
        Finset.sum_lt_sum (fun i _ ↦ (hcomp i).le) ⟨0, Finset.mem_univ 0, hcomp 0⟩
      refine hsum.trans_le ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, δ]
      nlinarith [hr]
    refine ⟨z', hball hz'_ball, ?_⟩
    ext i
    rw [MeasureTheory.toUnitAddTorus_apply]
    exact hzw i
  · rw [MeasureTheory.toUnitAddTorus_apply]

/-- `toUnitAddTorus : E3 → T3` is a topological quotient map. -/
theorem isQuotientMap_toUnitAddTorus : Topology.IsQuotientMap (toUnitAddTorus (d := 3)) := by
  refine isOpenMap_toUnitAddTorus.isQuotientMap ?_ ?_
  · rw [continuous_pi_iff]
    intro i
    simp_rw [MeasureTheory.toUnitAddTorus_apply]
    exact (AddCircle.continuous_mk' (1 : ℝ)).comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  · intro x
    choose r hr using fun i : Fin 3 ↦ QuotientAddGroup.mk_surjective (x i)
    exact ⟨WithLp.toLp 2 r, by ext i; rw [MeasureTheory.toUnitAddTorus_apply]; exact hr i⟩

/-- Continuity of a function on `T3` reduces to continuity of its periodic lift to `E3`. -/
theorem continuous_comp_toUnitAddTorus_iff {f : T3 → ℝ} :
    Continuous f ↔ Continuous (f ∘ toUnitAddTorus) :=
  isQuotientMap_toUnitAddTorus.continuous_iff

end TorusQuotient

/-! ### Section 3: Regular Periodic Polyhedral Partitions -/

/-- A periodic polyhedral partition $\mathcal{T}^h$ of $[0,1]^3 \cong \mathbb{T}^3$ into
disjoint bounded open convex polyhedra whose facets are paired periodically by integer shifts,
with both cell-adjacency connectivity and local vertex-star facet connectivity. -/
structure PeriodicPolyhedralPartition where
  /-- Index type of polyhedral cells $K \in \mathcal{T}^h$. -/
  Cell : Type
  /-- Finiteness of the cell index type. -/
  [cellFintype : Fintype Cell]
  /-- Decidable equality on cell indices. -/
  [cellDecEq : DecidableEq Cell]
  /-- Nonemptiness of the cell index type. -/
  cellNonempty : Nonempty Cell
  /-- Index type of bounding hyperplanes/facets of cell $K$. -/
  facetIdx : Cell → Type
  /-- Finiteness of the facet index type on each cell. -/
  [facetFintype : ∀ K, Fintype (facetIdx K)]
  /-- Decidable equality on facet indices. -/
  [facetDecEq : ∀ K, DecidableEq (facetIdx K)]
  /-- Unit outward normal $\mathbf{n}^K$ on facet $i$ of cell $K$. -/
  normal : ∀ K : Cell, facetIdx K → E3
  /-- Affine hyperplane threshold $c_i^K$ defining half-space $\langle x, n_i^K \rangle < c_i^K$. -/
  threshold : ∀ K : Cell, facetIdx K → ℝ
  normal_unit : ∀ K i, ‖normal K i‖ = 1
  normal_pairwise : ∀ K, Pairwise fun i j ↦ normal K i ≠ normal K j
  cellOpen_nonempty : ∀ K, (TauCeti.openPolyhedron (normal K) (threshold K)).Nonempty
  cellOpen_isBounded : ∀ K, Bornology.IsBounded (TauCeti.openPolyhedron (normal K) (threshold K))
  cellOpen_subset : ∀ K, TauCeti.openPolyhedron (normal K) (threshold K) ⊆ unitCubeOpen
  pairwise_disjoint : Pairwise fun K₁ K₂ ↦
    Disjoint (TauCeti.openPolyhedron (normal K₁) (threshold K₁))
      (TauCeti.openPolyhedron (normal K₂) (threshold K₂))
  cover_closed :
    unitCubeClosed = ⋃ K : Cell, TauCeti.closedPolyhedron (normal K) (threshold K)
  openFacet_nonempty :
    ∀ K i, (TauCeti.openPolyhedronFacet (normal K) (threshold K) i).Nonempty
  /-- Periodic partner facet $(K', i')$ paired with $(K, i)$. -/
  partner : ∀ K : Cell, facetIdx K → Σ K' : Cell, facetIdx K'
  /-- Integer shift $s \in \mathbb{Z}^3$ mapping `facet K i` onto `facet K' i'`. -/
  shift : ∀ K : Cell, facetIdx K → (Fin 3 → ℤ)
  partner_involutive : ∀ K i, partner (partner K i).1 (partner K i).2 = ⟨K, i⟩
  partner_ne : ∀ K i, partner K i ≠ ⟨K, i⟩
  shift_partner : ∀ K i, shift (partner K i).1 (partner K i).2 = -shift K i
  normal_partner : ∀ K i, normal (partner K i).1 (partner K i).2 = -normal K i
  facet_partner_mapsTo : ∀ K i,
    MapsTo (fun x ↦ x + intShiftE3 (shift K i))
      (TauCeti.polyhedronFacet (normal K) (threshold K) i)
      (TauCeti.polyhedronFacet (normal (partner K i).1) (threshold (partner K i).1)
        (partner K i).2)
  /-- Global cell adjacency graph is connected (used for $k_0 = 0$ constancy). -/
  cell_connected : ∀ K₁ K₂ : Cell,
    Relation.ReflTransGen (fun A B : Cell ↦ ∃ i : facetIdx A, (partner A i).1 = B) K₁ K₂
  /-- Local star of shifted closed cells containing $y \in \mathbb{R}^3$ is facet-connected
  (used to glue zero-jump piecewise polynomials to $C(\mathbb{T}^3)$). -/
  star_connected : ∀ (y : E3) {K₁ K₂ : Cell} {z₁ z₂ : Fin 3 → ℤ},
    y - intShiftE3 z₁ ∈ TauCeti.closedPolyhedron (normal K₁) (threshold K₁) →
    y - intShiftE3 z₂ ∈ TauCeti.closedPolyhedron (normal K₂) (threshold K₂) →
    Relation.ReflTransGen (fun a b : Cell × (Fin 3 → ℤ) ↦
      ∃ i : facetIdx a.1,
        y - intShiftE3 a.2 ∈ TauCeti.polyhedronFacet (normal a.1) (threshold a.1) i ∧
        b = ((partner a.1 i).1, a.2 - shift a.1 i)) (K₁, z₁) (K₂, z₂)

instance instCellFintype (T : PeriodicPolyhedralPartition) : Fintype T.Cell :=
  T.cellFintype
instance instCellDecEq (T : PeriodicPolyhedralPartition) : DecidableEq T.Cell :=
  T.cellDecEq
instance instCellNonempty (T : PeriodicPolyhedralPartition) : Nonempty T.Cell :=
  T.cellNonempty
instance instFacetFintype (T : PeriodicPolyhedralPartition) (K : T.Cell) :
    Fintype (T.facetIdx K) := T.facetFintype K
instance instFacetDecEq (T : PeriodicPolyhedralPartition) (K : T.Cell) :
    DecidableEq (T.facetIdx K) := T.facetDecEq K

namespace PeriodicPolyhedralPartition

variable (T : PeriodicPolyhedralPartition)

/-- Open polyhedral cell $K \subset (0, 1)^3$. -/
def cellOpen (K : T.Cell) : Set E3 :=
  TauCeti.openPolyhedron (T.normal K) (T.threshold K)

/-- Closed polyhedral cell $\overline{K} \subset [0, 1]^3$. -/
def cellClosed (K : T.Cell) : Set E3 :=
  TauCeti.closedPolyhedron (T.normal K) (T.threshold K)

/-- Closed facet $e \subset \partial K$. -/
def facet (K : T.Cell) (i : T.facetIdx K) : Set E3 :=
  TauCeti.polyhedronFacet (T.normal K) (T.threshold K) i

/-- Relative interior of facet $e$. -/
def openFacet (K : T.Cell) (i : T.facetIdx K) : Set E3 :=
  TauCeti.openPolyhedronFacet (T.normal K) (T.threshold K) i

/-- Cell diameter $h_K = \mathrm{diam}(K)$. -/
def cellDiam (K : T.Cell) : ℝ := Metric.diam (T.cellOpen K)

/-- Global mesh size $h = \max_{K \in \mathcal{T}^h} h_K$. -/
def meshSize : ℝ := Finset.univ.sup' Finset.univ_nonempty T.cellDiam

lemma cellOpen_def (K : T.Cell) :
    T.cellOpen K = TauCeti.openPolyhedron (T.normal K) (T.threshold K) := by rfl

lemma cellClosed_def (K : T.Cell) :
    T.cellClosed K = TauCeti.closedPolyhedron (T.normal K) (T.threshold K) := by rfl

lemma facet_def (K : T.Cell) (i : T.facetIdx K) :
    T.facet K i = TauCeti.polyhedronFacet (T.normal K) (T.threshold K) i := by rfl

lemma openFacet_def (K : T.Cell) (i : T.facetIdx K) :
    T.openFacet K i = TauCeti.openPolyhedronFacet (T.normal K) (T.threshold K) i := by rfl

lemma cellDiam_def (K : T.Cell) :
    T.cellDiam K = Metric.diam (T.cellOpen K) := by rfl

lemma meshSize_def :
    T.meshSize = Finset.univ.sup' Finset.univ_nonempty T.cellDiam := by rfl

theorem isOpen_cellOpen (K : T.Cell) : IsOpen (T.cellOpen K) :=
  TauCeti.isOpen_openPolyhedron _ _

theorem measurableSet_cellOpen (K : T.Cell) : MeasurableSet (T.cellOpen K) :=
  (T.isOpen_cellOpen K).measurableSet

theorem isClosed_cellClosed (K : T.Cell) : IsClosed (T.cellClosed K) :=
  TauCeti.isClosed_closedPolyhedron _ _

theorem closure_cellOpen_eq (K : T.Cell) : closure (T.cellOpen K) = T.cellClosed K :=
  TauCeti.closure_openPolyhedron_eq_closedPolyhedron (T.cellOpen_nonempty K)

theorem isBounded_cellClosed (K : T.Cell) : IsBounded (T.cellClosed K) := by
  rw [← T.closure_cellOpen_eq K]
  exact (T.cellOpen_isBounded K).closure

theorem isCompact_cellClosed (K : T.Cell) : IsCompact (T.cellClosed K) :=
  (T.isClosed_cellClosed K).closure_eq ▸ (T.isBounded_cellClosed K).isCompact_closure

theorem cellClosed_subset_unitCubeClosed (K : T.Cell) : T.cellClosed K ⊆ unitCubeClosed := by
  rw [T.cover_closed]
  exact subset_iUnion (fun K' ↦ TauCeti.closedPolyhedron (T.normal K') (T.threshold K')) K

theorem isClosed_facet (K : T.Cell) (i : T.facetIdx K) : IsClosed (T.facet K i) :=
  TauCeti.isClosed_polyhedronFacet _ _ _

theorem measurableSet_facet (K : T.Cell) (i : T.facetIdx K) : MeasurableSet (T.facet K i) :=
  TauCeti.measurableSet_polyhedronFacet _ _ _

theorem facet_eq_closed_inter (K : T.Cell) (i : T.facetIdx K) :
    T.facet K i = T.cellClosed K ∩ TauCeti.polyhedronHyperplane (T.normal K) (T.threshold K) i :=
  TauCeti.polyhedronFacet_eq_closedPolyhedron_inter (T.cellOpen_nonempty K) i

theorem facet_subset_cellClosed (K : T.Cell) (i : T.facetIdx K) :
    T.facet K i ⊆ T.cellClosed K := by
  rw [T.facet_eq_closed_inter K i]
  exact inter_subset_left

theorem facet_partner_image_eq (K : T.Cell) (i : T.facetIdx K) :
    (fun x ↦ x + intShiftE3 (T.shift K i)) '' T.facet K i =
      T.facet (T.partner K i).1 (T.partner K i).2 := by
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact T.facet_partner_mapsTo K i hx
  · intro y hy
    let p := T.partner K i
    have hback := T.facet_partner_mapsTo p.1 p.2 hy
    rw [T.partner_involutive K i] at hback
    refine ⟨y + intShiftE3 (T.shift p.1 p.2), hback, ?_⟩
    dsimp
    rw [T.shift_partner K i, intShiftE3_neg, neg_add_cancel_right]

/-- Periodic Hausdorff surface integral change of variables between paired facets. -/
theorem setIntegral_facet_partner (K : T.Cell) (i : T.facetIdx K) (g : E3 → ℝ) :
    ∫ x in T.facet K i, g (x + intShiftE3 (T.shift K i)) ∂μHE[2] =
      ∫ y in T.facet (T.partner K i).1 (T.partner K i).2, g y ∂μHE[2] := by
  let s : E3 := intShiftE3 (T.shift K i)
  let Φ : E3 ≃ᵢ E3 := IsometryEquiv.addRight s
  let Ψ : E3 ≃ᵐ E3 := Φ.toHomeomorph.toMeasurableEquiv
  have hmap : (μHE[2] : Measure E3).map Ψ = μHE[2] := by
    change (μHE[2] : Measure E3).map Φ = μHE[2]
    rw [Φ.isometry.map_euclideanHausdorffMeasure, Φ.surjective.range_eq, Measure.restrict_univ]
  have hpre : Ψ ⁻¹' T.facet (T.partner K i).1 (T.partner K i).2 = T.facet K i := by
    change Φ ⁻¹' T.facet (T.partner K i).1 (T.partner K i).2 = T.facet K i
    rw [← T.facet_partner_image_eq K i]
    exact Φ.preimage_image (T.facet K i)
  conv_rhs =>
    rw [← hmap, setIntegral_map_equiv Ψ g (T.facet (T.partner K i).1 (T.partner K i).2)]
  rw [hpre]
  rfl

/-- Cellwise Gauss--Green directional derivative formula on open polyhedral cell $K$. -/
theorem setIntegral_cell_fderiv_apply (K : T.Cell) {g : E3 → ℝ} (hg : ContDiff ℝ 1 g) (v : E3) :
    ∫ x in T.cellOpen K, fderiv ℝ g x v =
      ∑ i : T.facetIdx K, ⟪v, T.normal K i⟫ * ∫ x in T.facet K i, g x ∂μHE[2] := by
  simpa [cellOpen_def, facet_def, finrank_euclideanSpace_fin] using
    TauCeti.setIntegral_openPolyhedron_fderiv_apply (T.normal_unit K) (T.normal_pairwise K)
      (T.threshold K) (T.cellOpen_isBounded K) hg v

/-- Cellwise Gauss--Green integration by parts for products of $C^1$ scalar functions. -/
theorem setIntegral_cell_mul_fderiv_apply (K : T.Cell) {g h : E3 → ℝ}
    (hg : ContDiff ℝ 1 g) (hh : ContDiff ℝ 1 h) (v : E3) :
    (∫ x in T.cellOpen K, g x * fderiv ℝ h x v) +
      (∫ x in T.cellOpen K, fderiv ℝ g x v * h x) =
      ∑ i : T.facetIdx K, ⟪v, T.normal K i⟫ * ∫ x in T.facet K i, g x * h x ∂μHE[2] := by
  have hcd_gh : Continuous (fun x ↦ g x * fderiv ℝ h x v) :=
    hg.continuous.mul ((hh.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hcd_hg : Continuous (fun x ↦ fderiv ℝ g x v * h x) :=
    ((hg.continuous_fderiv (by simp)).clm_apply continuous_const).mul hh.continuous
  have hint_gh : IntegrableOn (fun x ↦ g x * fderiv ℝ h x v) (T.cellOpen K) volume :=
    (hcd_gh.continuousOn.integrableOn_compact (T.isCompact_cellClosed K)).mono_set
      (by rw [← T.closure_cellOpen_eq K]; exact subset_closure)
  have hint_hg : IntegrableOn (fun x ↦ fderiv ℝ g x v * h x) (T.cellOpen K) volume :=
    (hcd_hg.continuousOn.integrableOn_compact (T.isCompact_cellClosed K)).mono_set
      (by rw [← T.closure_cellOpen_eq K]; exact subset_closure)
  rw [← integral_add hint_gh hint_hg]
  have hprod : (fun x : E3 ↦ g x * fderiv ℝ h x v + fderiv ℝ g x v * h x) =
      fun x : E3 ↦ fderiv ℝ (g * h) x v := by
    ext x
    have hfd := ((hg.differentiable (by simp) x).hasFDerivAt.mul
      (hh.differentiable (by simp) x).hasFDerivAt).fderiv
    rw [hfd]
    simp; ring
  simp_rw [hprod]
  exact T.setIntegral_cell_fderiv_apply K (hg.mul hh) v

/-- A continuous function on `E3` whose squared $\mathcal{H}^2$-integral over `T.facet K i`
vanishes must vanish pointwise everywhere on `T.facet K i`. -/
theorem facet_eqOn_zero_of_setIntegral_sq_eq_zero (K : T.Cell) (i : T.facetIdx K)
    {g : E3 → ℝ} (hg : Continuous g)
    (hint : ∫ x in T.facet K i, g x ^ 2 ∂μHE[2] = 0) :
    ∀ x ∈ T.facet K i, g x = 0 := by
  let H : Set E3 := {x | ⟪x, T.normal K i⟫ = T.threshold K i}
  let V := (ℝ ∙ T.normal K i)ᗮ
  let Φ : V → E3 := fun y ↦ T.threshold K i • T.normal K i + (y : E3)
  have hΦ_cont : Continuous Φ := continuous_const.add continuous_subtype_val
  have hΦ_iso : Isometry Φ := Isometry.of_dist_eq fun a b ↦ by
    simp [Φ, dist_eq_norm]
  have hmap : (μHE[2] : Measure E3).restrict H = (volume : Measure V).map Φ := by
    simpa [H, Φ, V, finrank_euclideanSpace_fin] using
      TauCeti.euclideanHausdorffMeasure_restrict_setOf_inner_eq (T.normal_unit K i)
        (T.threshold K i)
  have hO_sub_facet : T.openFacet K i ⊆ T.facet K i := fun x hx ↦ ⟨hx.1, hx.2.1⟩
  have hO_sub_H : T.openFacet K i ⊆ H := fun x hx ↦ hx.2.1
  have hPre_open : IsOpen (Φ ⁻¹' T.openFacet K i) := by
    have heq : Φ ⁻¹' T.openFacet K i =
        ⋂ (j : T.facetIdx K) (_ : j ≠ i), {y : V | ⟪Φ y, T.normal K j⟫ < T.threshold K j} := by
      ext y
      have hiy : ⟪Φ y, T.normal K i⟫ = T.threshold K i := by
        have hy0 : ⟪(y : E3), T.normal K i⟫ = 0 :=
          Submodule.mem_orthogonal_singleton_iff_inner_left.1 y.2
        simp [Φ, inner_add_left, real_inner_smul_left, T.normal_unit K i, hy0]
      rw [Set.mem_preimage, openFacet_def,
        TauCeti.openPolyhedronFacet_eq_of_nonempty (T.cellOpen_nonempty K) i]
      simp [hiy]
    rw [heq]
    exact isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun _ ↦
      isOpen_lt (hΦ_cont.inner continuous_const) continuous_const
  have hfin_meas : (μHE[2] : Measure E3) (T.facet K i) < ⊤ := by
    simpa [facet_def, finrank_euclideanSpace_fin] using
      TauCeti.euclideanHausdorffMeasure_polyhedronFacet_lt_top (T.normal_unit K) (T.threshold K)
        (T.cellOpen_isBounded K) i
  obtain ⟨M, hM⟩ :=
    (T.isCompact_cellClosed K).exists_bound_of_continuousOn ((hg.pow 2).continuousOn)
  have hfat : IntegrableOn (fun x ↦ g x ^ 2) (T.facet K i) μHE[2] :=
    IntegrableOn.of_bound hfin_meas ((hg.pow 2).aestronglyMeasurable) M
      (ae_restrict_of_forall_mem (T.measurableSet_facet K i) fun x hx ↦ by
        simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (g x))] using
          hM x (T.facet_subset_cellClosed K i hx))
  have hO_zero : ∀ x ∈ T.openFacet K i, g x = 0 := by
    intro x hxO
    have hxH : x ∈ H := hO_sub_H hxO
    let y₀ : V := ⟨x - T.threshold K i • T.normal K i, by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, T.normal_unit K i, hxH]
      ring⟩
    have hΦy₀ : Φ y₀ = x := by simp [Φ, y₀]
    by_contra hxne
    have hc_pos : 0 < g (Φ y₀) ^ 2 / 2 := by
      have : 0 < g (Φ y₀) ^ 2 := sq_pos_of_ne_zero (by simpa [hΦy₀] using hxne)
      linarith
    have hy₀_mem : y₀ ∈ Φ ⁻¹' T.openFacet K i := by simpa [hΦy₀] using hxO
    obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hPre_open y₀ hy₀_mem
    have hcont_y : ContinuousAt (fun y : V ↦ g (Φ y) ^ 2) y₀ :=
      ((hg.pow 2).continuousAt).comp hΦ_cont.continuousAt
    obtain ⟨r₂, hr₂, hball₂⟩ := Metric.continuousAt_iff.mp hcont_y (g (Φ y₀) ^ 2 / 2) hc_pos
    let r := min r₁ r₂
    have hr : 0 < r := lt_min hr₁ hr₂
    let B : Set V := Metric.ball y₀ r
    have hsub_ball : B ⊆ Φ ⁻¹' T.openFacet K i :=
      (Metric.ball_subset_ball (min_le_left _ _)).trans hball₁
    have hFB_sub_O : Φ '' B ⊆ T.openFacet K i := by
      rintro _ ⟨y, hy, rfl⟩
      exact hsub_ball hy
    have hFB_sub_facet : Φ '' B ⊆ T.facet K i := hFB_sub_O.trans hO_sub_facet
    have hFB_sub_H : Φ '' B ⊆ H := hFB_sub_O.trans hO_sub_H
    have hFB_meas : MeasurableSet (Φ '' B) :=
      hΦ_iso.isClosedEmbedding.measurableEmbedding.measurableSet_image.mpr measurableSet_ball
    have hFB_int0 : ∫ z in Φ '' B, g z ^ 2 ∂μHE[2] ≤ 0 := by
      have hle := setIntegral_mono_set hfat (ae_of_all _ fun _ ↦ sq_nonneg _)
        hFB_sub_facet.eventuallySubset
      exact hle.trans_eq hint
    have hFB_eq : ∫ z in Φ '' B, g z ^ 2 ∂μHE[2] = ∫ y in B, g (Φ y) ^ 2 ∂volume := by
      have h1 : (μHE[2] : Measure E3).restrict (Φ '' B) =
          ((μHE[2] : Measure E3).restrict H).restrict (Φ '' B) := by
        rw [Measure.restrict_restrict hFB_meas, inter_eq_left.mpr hFB_sub_H]
      have h2 : ∫ z in Φ '' B, g z ^ 2 ∂μHE[2] =
          ∫ z in Φ '' B, g z ^ 2 ∂((volume : Measure V).map Φ) := by
        rw [← hmap]; simp [h1]
      rw [h2, hΦ_iso.isClosedEmbedding.measurableEmbedding.setIntegral_map,
        hΦ_iso.injective.preimage_image]
    have hB_int0 : ∫ y in B, g (Φ y) ^ 2 ∂volume ≤ 0 := hFB_eq ▸ hFB_int0
    have hB_intOn : IntegrableOn (fun y ↦ g (Φ y) ^ 2) B volume :=
      (((hg.pow 2).comp hΦ_cont).continuousOn.integrableOn_compact
        (isCompact_closedBall y₀ r)).mono_set Metric.ball_subset_closedBall
    have hbound : ∀ y ∈ B, g (Φ y₀) ^ 2 / 2 ≤ g (Φ y) ^ 2 := by
      intro y hy
      have hdist := hball₂ ((Metric.ball_subset_ball (min_le_right _ _)) hy)
      rw [Real.dist_eq, abs_sub_lt_iff] at hdist
      linarith
    have hconst_int : ∫ _y in B, g (Φ y₀) ^ 2 / 2 ∂volume ≤ ∫ y in B, g (Φ y) ^ 2 ∂volume :=
      setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
        hB_intOn measurableSet_ball hbound
    have hmeas_pos : 0 < (volume : Measure V).real B :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume y₀ hr).ne' measure_ball_lt_top.ne
    have hval : ∫ _y in B, g (Φ y₀) ^ 2 / 2 ∂volume =
        (volume : Measure V).real B * (g (Φ y₀) ^ 2 / 2) := by
      rw [setIntegral_const, smul_eq_mul]
    linarith [mul_pos hmeas_pos hc_pos]
  intro y hy
  obtain ⟨x₀, hx₀⟩ := T.openFacet_nonempty K i
  rw [TauCeti.openPolyhedronFacet_eq_of_nonempty (T.cellOpen_nonempty K) i] at hx₀
  rw [T.facet_eq_closed_inter K i] at hy
  let seq : ℕ → E3 := fun n ↦ ((n + 1 : ℝ)⁻¹) • x₀ + (1 - (n + 1 : ℝ)⁻¹) • y
  have hseq_mem (n : ℕ) : seq n ∈ T.openFacet K i := by
    rw [openFacet_def, TauCeti.openPolyhedronFacet_eq_of_nonempty (T.cellOpen_nonempty K) i]
    have ht_pos : 0 < ((n + 1 : ℝ)⁻¹) := by positivity
    have ht_le : ((n + 1 : ℝ)⁻¹) ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    refine ⟨?_, fun j hji ↦ ?_⟩
    · simp only [seq, inner_add_left, real_inner_smul_left]
      rw [hx₀.1, hy.2.out]; ring
    · simp only [seq, inner_add_left, real_inner_smul_left]
      have hx₀j : ⟪x₀, T.normal K j⟫ < T.threshold K j := hx₀.2 j hji
      have hyj : ⟪y, T.normal K j⟫ ≤ T.threshold K j := hy.1 j
      nlinarith
  have hseq_zero (n : ℕ) : g (seq n) = 0 := hO_zero (seq n) (hseq_mem n)
  have hseq_tendsto : Tendsto seq atTop (𝓝 y) := by
    have ht : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hlim : Tendsto seq atTop (𝓝 ((0 : ℝ) • x₀ + (1 - (0 : ℝ)) • y)) :=
      (ht.smul_const x₀).add ((tendsto_const_nhds.sub ht).smul_const y)
    simpa using hlim
  exact (tendsto_const_nhds_iff.mp ((hg.continuousAt.tendsto.comp hseq_tendsto).congr
    fun n ↦ hseq_zero n)).symm

end PeriodicPolyhedralPartition

end Papers.arxiv_2404_10159
