module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel R. Barrenechea, Tristan Pryer, Alex
   Trenam, "A nodally bound-preserving discontinuous Galerkin method for the drift-diffusion
   equation", arXiv:2410.05040v1, https://arxiv.org/abs/2410.05040v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_05040.DGAdvectionIBP
public import PaperLib.NumericalAnalysis.FiniteElement.PolynomialInverse

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Section 4: Discontinuous Galerkin Space `𝕍_p`, `L²` Projection, and Trace-Inverse Bound

Formalizes the finite-element space, `L²(Ω)` orthogonal projection, and discrete trace-inverse
inequality of Section 4 (`sec:dg-disc`) of Barrenechea, Pryer, and Trenam (`arXiv:2410.05040`):

* `dgSubmodule` and `DGSpace T p` (`𝕍_p`), finite-dimensionality, unique cell polynomial
  representatives `DGSpace.cellPoly`, smooth `BrokenH2` embedding `DGSpace.toBrokenH2`, and the
  `L²(Ω)`-orthogonal projection `dgL2Proj` (`Π_h`).
* `exists_dg_avgGrad_bound`: unconditional discrete trace-inverse bound for `{{∇w_h}}` on `𝕍_p`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2410_05040

/-! ### 1. Broken Polynomial Finite Element Space `𝕍_p` and `L²(Ω)` Projection -/

section DGSpaceDefs

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {Cell Face : Type*}

private lemma polyFunSubmodule_eq_zero_of_ae_eq {k : ℕ}
    {U : Opens (EuclideanSpace ℝ (Fin d))} (hU : (U : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq : q ∈ Module.polyFunSubmodule _ k)
    (hae : q =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))] 0) : q = 0 := by
  have hcont : Continuous q :=
    (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hq).1.continuous
  have hzero : ∀ x ∈ (U : Set (EuclideanSpace ℝ (Fin d))), q x = 0 := by
    intro x hx
    by_contra hne
    let V : Set (EuclideanSpace ℝ (Fin d)) :=
      (U : Set (EuclideanSpace ℝ (Fin d))) ∩ {y | q y ≠ 0}
    have hV_open : IsOpen V := U.isOpen.inter (isOpen_ne_fun hcont continuous_const)
    have hV_pos : 0 < volume V := hV_open.measure_pos volume ⟨x, hx, hne⟩
    have hV_null : volume V = 0 := by
      have h1 : volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))) {y | q y ≠ 0} = 0 := by
        simpa only [EventuallyEq, ae_iff, Pi.zero_apply] using hae
      rw [Measure.restrict_apply (isOpen_ne_fun hcont continuous_const).measurableSet,
        Set.inter_comm] at h1
      exact h1
    exact hV_pos.ne' hV_null
  have hint : (interior (U : Set (EuclideanSpace ℝ (Fin d)))).Nonempty := by
    rwa [U.isOpen.interior_eq]
  exact FiniteElement.polyFunSubmodule_eq_zero_of_eqOn_zero hint hq hzero

private lemma polyFunSubmodule_eq_of_ae_eq {k : ℕ}
    {U : Opens (EuclideanSpace ℝ (Fin d))} (hU : (U : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    {q₁ q₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq₁ : q₁ ∈ Module.polyFunSubmodule _ k) (hq₂ : q₂ ∈ Module.polyFunSubmodule _ k)
    (hae : q₁ =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))] q₂) : q₁ = q₂ := by
  refine sub_eq_zero.mp (polyFunSubmodule_eq_zero_of_ae_eq hU (Submodule.sub_mem _ hq₁ hq₂) ?_)
  exact hae.mono fun x hx ↦ sub_eq_zero.mpr hx

variable (T : PolyhedralMesh Ω Cell Face)

private lemma dg_zero_mem (p : ℕ) (K : Cell) :
    ∃ q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) p,
      TauCeti.W1p.value ((0 : BrokenH1 T) K) =ᵐ[volume.restrict (T.cellDomain K : Set _)] q :=
  ⟨0, Submodule.zero_mem _, by
    rw [Pi.zero_apply, ← TauCeti.W1p.valueL_apply, map_zero]
    exact Lp.coeFn_zero ℝ 2 (volume.restrict (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))))⟩

private lemma dg_add_mem {p : ℕ} {w₁ w₂ : BrokenH1 T}
    (hw₁ : ∀ K : Cell, ∃ q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) p,
      TauCeti.W1p.value (w₁ K) =ᵐ[volume.restrict (T.cellDomain K : Set _)] q)
    (hw₂ : ∀ K : Cell, ∃ q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) p,
      TauCeti.W1p.value (w₂ K) =ᵐ[volume.restrict (T.cellDomain K : Set _)] q)
    (K : Cell) :
    ∃ q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) p,
      TauCeti.W1p.value ((w₁ + w₂) K) =ᵐ[volume.restrict (T.cellDomain K : Set _)] q := by
  obtain ⟨q₁, hq₁, he₁⟩ := hw₁ K
  obtain ⟨q₂, hq₂, he₂⟩ := hw₂ K
  refine ⟨q₁ + q₂, Submodule.add_mem _ hq₁ hq₂, ?_⟩
  have hadd : TauCeti.W1p.value ((w₁ + w₂) K) =ᵐ[
      volume.restrict (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ TauCeti.W1p.value (w₁ K) x + TauCeti.W1p.value (w₂ K) x := by
    rw [Pi.add_apply, ← TauCeti.W1p.valueL_apply, map_add, TauCeti.W1p.valueL_apply,
      TauCeti.W1p.valueL_apply]
    exact Lp.coeFn_add (TauCeti.W1p.value (w₁ K)) (TauCeti.W1p.value (w₂ K))
  filter_upwards [hadd, he₁, he₂] with x hxa hx1 hx2
  rw [hxa, hx1, hx2, Pi.add_apply]

private lemma dg_smul_mem {p : ℕ} (c : ℝ) {w : BrokenH1 T}
    (hw : ∀ K : Cell, ∃ q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) p,
      TauCeti.W1p.value (w K) =ᵐ[volume.restrict (T.cellDomain K : Set _)] q)
    (K : Cell) :
    ∃ q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) p,
      TauCeti.W1p.value ((c • w) K) =ᵐ[volume.restrict (T.cellDomain K : Set _)] q := by
  obtain ⟨q, hq, he⟩ := hw K
  refine ⟨c • q, Submodule.smul_mem _ c hq, ?_⟩
  have hsm : TauCeti.W1p.value ((c • w) K) =ᵐ[
      volume.restrict (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ c * TauCeti.W1p.value (w K) x := by
    rw [Pi.smul_apply, ← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply]
    exact (Lp.coeFn_smul c (TauCeti.W1p.value (w K))).mono fun _ hx ↦ hx
  filter_upwards [hsm, he] with x hxs hx
  rw [hxs, hx, Pi.smul_apply, smul_eq_mul]

/-- Submodule of `BrokenH10 T` consisting of piecewise degree-`≤ p` polynomials (`𝕍_p`). -/
def dgSubmodule (p : ℕ) : Submodule ℝ (BrokenH10 T) where
  carrier := {w | ∀ K : Cell, ∃ q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) p,
    TauCeti.W1p.value (w.1 K) =ᵐ[volume.restrict (T.cellDomain K : Set _)] q}
  zero_mem' K := dg_zero_mem T p K
  add_mem' hw₁ hw₂ K := dg_add_mem T hw₁ hw₂ K
  smul_mem' c _ hw K := dg_smul_mem T c hw K

/-- The discontinuous Galerkin finite element space `𝕍_p ⊂ H¹₀(𝒯)` of degree `≤ p`. -/
structure DGSpace (p : ℕ) where
  /-- Underlying broken `H¹` function across mesh cells. -/
  toBrokenH1 : BrokenH1 T
  /-- Homogeneity condition encoding vanishing trace on `∂Ω`. -/
  zeroBoundary : HasZeroBoundaryTrace T toBrokenH1
  /-- Cellwise restriction agrees a.e. with a polynomial of total degree at most `p`. -/
  cellMemPoly : ∀ K : Cell, ∃ q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) p,
    TauCeti.W1p.value (toBrokenH1 K) =ᵐ[volume.restrict (T.cellDomain K : Set _)] q

theorem DGSpace.ext {p : ℕ} {u v : DGSpace T p} (h : u.toBrokenH1 = v.toBrokenH1) : u = v := by
  cases u; cases v; cases h; rfl

theorem mem_dgSubmodule_iff {p : ℕ} {w : BrokenH10 T} :
    w ∈ dgSubmodule T p ↔ ∀ K : Cell,
      ∃ q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) p,
        TauCeti.W1p.value (w.1 K) =ᵐ[volume.restrict (T.cellDomain K : Set _)] q :=
  Iff.rfl

/-- View an element of `DGSpace T p` inside `BrokenH10 T`. -/
def DGSpace.toBrokenH10 {p : ℕ} (w : DGSpace T p) : BrokenH10 T :=
  ⟨w.toBrokenH1, (mem_brokenH10Submodule_iff T).mpr w.zeroBoundary⟩

theorem DGSpace.toBrokenH10_coe {p : ℕ} (w : DGSpace T p) :
    (DGSpace.toBrokenH10 T w : BrokenH1 T) = w.toBrokenH1 := by rfl

instance DGSpace.instZero (p : ℕ) : Zero (DGSpace T p) where
  zero := ⟨0, hasZeroBoundaryTrace_zero T, by exact dg_zero_mem T p⟩

instance DGSpace.instAdd (p : ℕ) : Add (DGSpace T p) where
  add u v := ⟨u.toBrokenH1 + v.toBrokenH1,
    hasZeroBoundaryTrace_add T u.zeroBoundary v.zeroBoundary,
    by exact dg_add_mem T u.cellMemPoly v.cellMemPoly⟩

instance DGSpace.instNeg (p : ℕ) : Neg (DGSpace T p) where
  neg u := ⟨-u.toBrokenH1, by
    simpa only [neg_one_smul] using hasZeroBoundaryTrace_smul T (-1) u.zeroBoundary, by
    simpa only [neg_one_smul] using dg_smul_mem T (-1) u.cellMemPoly⟩

instance DGSpace.instSub (p : ℕ) : Sub (DGSpace T p) where
  sub u v := ⟨u.toBrokenH1 - v.toBrokenH1,
    hasZeroBoundaryTrace_sub T u.zeroBoundary v.zeroBoundary, by
    simpa only [sub_eq_add_neg, neg_one_smul] using
      dg_add_mem T u.cellMemPoly (dg_smul_mem T (-1) v.cellMemPoly)⟩

instance DGSpace.instSMul (p : ℕ) : SMul ℝ (DGSpace T p) where
  smul c u := ⟨c • u.toBrokenH1, hasZeroBoundaryTrace_smul T c u.zeroBoundary,
    by exact dg_smul_mem T c u.cellMemPoly⟩

instance DGSpace.instAddCommGroup (p : ℕ) : AddCommGroup (DGSpace T p) where
  add_assoc a b c := DGSpace.ext T (add_assoc a.1 b.1 c.1)
  zero_add a := DGSpace.ext T (zero_add a.1)
  add_zero a := DGSpace.ext T (add_zero a.1)
  nsmul n a := ⟨n • a.toBrokenH1, by
    simpa only [← Nat.cast_smul_eq_nsmul ℝ] using
      hasZeroBoundaryTrace_smul T (n : ℝ) a.zeroBoundary, by
    simpa only [← Nat.cast_smul_eq_nsmul ℝ] using
      dg_smul_mem T (n : ℝ) a.cellMemPoly⟩
  nsmul_zero a := DGSpace.ext T (zero_nsmul a.1)
  nsmul_succ n a := DGSpace.ext T (succ_nsmul a.1 n)
  zsmul z a := ⟨z • a.toBrokenH1, by
    simpa only [← Int.cast_smul_eq_zsmul ℝ] using
      hasZeroBoundaryTrace_smul T (z : ℝ) a.zeroBoundary, by
    simpa only [← Int.cast_smul_eq_zsmul ℝ] using
      dg_smul_mem T (z : ℝ) a.cellMemPoly⟩
  zsmul_zero' a := DGSpace.ext T (zero_zsmul a.1)
  zsmul_succ' n a := DGSpace.ext T (by
    change ((n.succ : ℤ) • a.1) = ((n : ℤ) • a.1) + a.1
    rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n a := DGSpace.ext T (by
    change (Int.negSucc n • a.1) = -(((n.succ : ℤ) • a.1))
    rw [Int.negSucc_eq, neg_zsmul, Nat.cast_succ])
  neg_add_cancel a := DGSpace.ext T (neg_add_cancel a.1)
  sub_eq_add_neg a b := DGSpace.ext T (sub_eq_add_neg a.1 b.1)
  add_comm a b := DGSpace.ext T (add_comm a.1 b.1)

instance DGSpace.instModule (p : ℕ) : Module ℝ (DGSpace T p) where
  one_smul a := DGSpace.ext T (one_smul ℝ a.1)
  mul_smul c₁ c₂ a := DGSpace.ext T (mul_smul c₁ c₂ a.1)
  smul_zero c := DGSpace.ext T (smul_zero c)
  smul_add c a b := DGSpace.ext T (smul_add c a.1 b.1)
  add_smul c₁ c₂ a := DGSpace.ext T (add_smul c₁ c₂ a.1)
  zero_smul a := DGSpace.ext T (zero_smul ℝ a.1)

@[simp] theorem DGSpace.toBrokenH1_zero {p : ℕ} :
    (0 : DGSpace T p).toBrokenH1 = 0 := by rfl
@[simp] theorem DGSpace.toBrokenH1_add {p : ℕ} (u v : DGSpace T p) :
    (u + v).toBrokenH1 = u.toBrokenH1 + v.toBrokenH1 := by rfl
@[simp] theorem DGSpace.toBrokenH1_neg {p : ℕ} (u : DGSpace T p) :
    (-u).toBrokenH1 = -u.toBrokenH1 := by rfl
@[simp] theorem DGSpace.toBrokenH1_sub {p : ℕ} (u v : DGSpace T p) :
    (u - v).toBrokenH1 = u.toBrokenH1 - v.toBrokenH1 := by rfl
@[simp] theorem DGSpace.toBrokenH1_smul {p : ℕ} (c : ℝ) (u : DGSpace T p) :
    (c • u).toBrokenH1 = c • u.toBrokenH1 := by rfl

/-- Unique polynomial representative `q_K ∈ ℙ^p(ℝ^d)` on cell `K` of `w ∈ DGSpace T p`. -/
def DGSpace.cellPoly (p : ℕ) :
    DGSpace T p →ₗ[ℝ] (K : Cell) → Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) p where
  toFun w K := ⟨(w.cellMemPoly K).choose, (w.cellMemPoly K).choose_spec.1⟩
  map_add' w₁ w₂ := funext fun K ↦ Subtype.ext <| by
    refine polyFunSubmodule_eq_of_ae_eq (T.coe_cellDomain_nonempty K)
      ((w₁ + w₂).cellMemPoly K).choose_spec.1
      (Submodule.add_mem _ (w₁.cellMemPoly K).choose_spec.1
        (w₂.cellMemPoly K).choose_spec.1) ?_
    have hadd : TauCeti.W1p.value ((w₁ + w₂).toBrokenH1 K) =ᵐ[
        volume.restrict (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ TauCeti.W1p.value (w₁.toBrokenH1 K) x +
          TauCeti.W1p.value (w₂.toBrokenH1 K) x := by
      rw [DGSpace.toBrokenH1_add, Pi.add_apply, ← TauCeti.W1p.valueL_apply, map_add,
        TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply]
      exact Lp.coeFn_add (TauCeti.W1p.value (w₁.toBrokenH1 K)) (TauCeti.W1p.value (w₂.toBrokenH1 K))
    filter_upwards [((w₁ + w₂).cellMemPoly K).choose_spec.2, hadd,
      (w₁.cellMemPoly K).choose_spec.2, (w₂.cellMemPoly K).choose_spec.2]
      with x hx0 hxa hx1 hx2
    change ((w₁ + w₂).cellMemPoly K).choose x =
      (⟨(w₁.cellMemPoly K).choose, (w₁.cellMemPoly K).choose_spec.1⟩ +
        ⟨(w₂.cellMemPoly K).choose, (w₂.cellMemPoly K).choose_spec.1⟩ :
          Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) p).1 x
    rw [← hx0, hxa, hx1, hx2, Submodule.coe_add, Pi.add_apply]
  map_smul' c w := funext fun K ↦ Subtype.ext <| by
    refine polyFunSubmodule_eq_of_ae_eq (T.coe_cellDomain_nonempty K)
      ((c • w).cellMemPoly K).choose_spec.1
      (Submodule.smul_mem _ c (w.cellMemPoly K).choose_spec.1) ?_
    have hsm : TauCeti.W1p.value ((c • w).toBrokenH1 K) =ᵐ[
        volume.restrict (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ c * TauCeti.W1p.value (w.toBrokenH1 K) x := by
      rw [DGSpace.toBrokenH1_smul, Pi.smul_apply, ← TauCeti.W1p.valueL_apply, map_smul,
        TauCeti.W1p.valueL_apply]
      exact (Lp.coeFn_smul c (TauCeti.W1p.value (w.toBrokenH1 K))).mono fun _ hx ↦ hx
    filter_upwards [((c • w).cellMemPoly K).choose_spec.2, hsm,
      (w.cellMemPoly K).choose_spec.2] with x hx0 hxs hx
    change ((c • w).cellMemPoly K).choose x = (c • (w.cellMemPoly K).choose) x
    rw [← hx0, hxs, hx, Pi.smul_apply, smul_eq_mul]

theorem DGSpace.value_ae_eq_cellPoly {p : ℕ} (w : DGSpace T p) (K : Cell) :
    TauCeti.W1p.value (w.toBrokenH1 K) =ᵐ[
      volume.restrict (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d)))]
      (DGSpace.cellPoly T p w K).1 :=
  (w.cellMemPoly K).choose_spec.2

theorem DGSpace.cellPoly_unique {p : ℕ} (w : DGSpace T p) (K : Cell)
    {q : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) p}
    (hq : TauCeti.W1p.value (w.toBrokenH1 K) =ᵐ[volume.restrict
      (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d)))] q.1) :
    DGSpace.cellPoly T p w K = q :=
  Subtype.ext <| polyFunSubmodule_eq_of_ae_eq (T.coe_cellDomain_nonempty K)
    (DGSpace.cellPoly T p w K).2 q.2 ((DGSpace.value_ae_eq_cellPoly T w K).symm.trans hq)

theorem DGSpace.cellPoly_injective (p : ℕ) : Function.Injective (DGSpace.cellPoly T p) := by
  intro w₁ w₂ h
  apply DGSpace.ext T
  funext K
  refine TauCeti.W1p.ext_value (Lp.ext ?_)
  have hk := congrArg (fun f : (K : Cell) → Module.polyFunSubmodule _ p ↦ (f K).1) h
  filter_upwards [DGSpace.value_ae_eq_cellPoly T w₁ K,
    DGSpace.value_ae_eq_cellPoly T w₂ K] with x h1 h2
  rw [h1, h2, hk]

instance DGSpace.instModuleFinite (p : ℕ) : Module.Finite ℝ (DGSpace T p) :=
  let _ := T.fintypeCell
  Module.Finite.of_injective (DGSpace.cellPoly T p) (DGSpace.cellPoly_injective T p)

private lemma poly_exists_wkp2 {p : ℕ} (K : Cell)
    (q : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) p) :
    ∃ u : TauCeti.Wkp volume (T.cellDomain K) 2 2,
      (TauCeti.Wkp.value 2 u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d)))] q.1 := by
  have hcd : ContDiffOn ℝ 2 q.1 Set.univ :=
    ((FiniteElement.analyticOnNhd_of_mem_polyFunSubmodule q.2).contDiff.of_le
      (by simp : (2 : WithTop ℕ∞) ≤ ω)).contDiffOn
  exact TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact 2 isOpen_univ hcd
    (T.cellDomain_bdd K).isCompact_closure subset_closure (Set.subset_univ _)

private def cellPolyToWkp2 {p : ℕ} (K : Cell) :
    Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) p →ₗ[ℝ]
      TauCeti.Wkp volume (T.cellDomain K) 2 2 where
  toFun q := (poly_exists_wkp2 T K q).choose
  map_add' q₁ q₂ := by
    refine TauCeti.Wkp.ext 2 (Lp.ext ?_)
    have hv : (TauCeti.Wkp.value 2 ((poly_exists_wkp2 T K q₁).choose +
        (poly_exists_wkp2 T K q₂).choose) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ TauCeti.Wkp.value 2 (poly_exists_wkp2 T K q₁).choose x +
          TauCeti.Wkp.value 2 (poly_exists_wkp2 T K q₂).choose x := by
      rw [TauCeti.Wkp.value_add]
      exact Lp.coeFn_add _ _
    filter_upwards [(poly_exists_wkp2 T K (q₁ + q₂)).choose_spec, hv,
      (poly_exists_wkp2 T K q₁).choose_spec, (poly_exists_wkp2 T K q₂).choose_spec]
      with x hx0 hxa hx1 hx2
    rw [hx0, hxa, hx1, hx2, Submodule.coe_add, Pi.add_apply]
  map_smul' c q := by
    refine TauCeti.Wkp.ext 2 (Lp.ext ?_)
    have hv : (TauCeti.Wkp.value 2 (c • (poly_exists_wkp2 T K q).choose) :
        EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ c • TauCeti.Wkp.value 2 (poly_exists_wkp2 T K q).choose x := by
      rw [TauCeti.Wkp.value_smul]
      exact Lp.coeFn_smul _ _
    filter_upwards [(poly_exists_wkp2 T K (c • q)).choose_spec, hv,
      (poly_exists_wkp2 T K q).choose_spec] with x hx0 hxs hx
    change (TauCeti.Wkp.value 2 (poly_exists_wkp2 T K (c • q)).choose) x =
      (TauCeti.Wkp.value 2 (c • (poly_exists_wkp2 T K q).choose)) x
    rw [hx0, hxs, hx, Submodule.coe_smul, Pi.smul_apply]

/-- Lift `DGSpace T p` linearly into `BrokenH2 T`, preserving `BrokenH1` restrictions. -/
def DGSpace.toBrokenH2 (p : ℕ) : DGSpace T p →ₗ[ℝ] BrokenH2 T where
  toFun w K := cellPolyToWkp2 T K (DGSpace.cellPoly T p w K)
  map_add' w₁ w₂ := funext fun K ↦ by
    change cellPolyToWkp2 T K (DGSpace.cellPoly T p (w₁ + w₂) K) =
      cellPolyToWkp2 T K (DGSpace.cellPoly T p w₁ K) +
      cellPolyToWkp2 T K (DGSpace.cellPoly T p w₂ K)
    rw [map_add, Pi.add_apply, map_add]
  map_smul' c w := funext fun K ↦ by
    change cellPolyToWkp2 T K (DGSpace.cellPoly T p (c • w) K) =
      c • cellPolyToWkp2 T K (DGSpace.cellPoly T p w K)
    rw [map_smul, Pi.smul_apply, map_smul]

@[simp] theorem DGSpace.toBrokenH1_toBrokenH2 {p : ℕ} (w : DGSpace T p) :
    BrokenH2.toBrokenH1 T (DGSpace.toBrokenH2 T p w) = w.toBrokenH1 := by
  funext K
  refine TauCeti.W1p.ext_value (Lp.ext ?_)
  change TauCeti.W1p.value (BrokenH2.toBrokenH1 T (DGSpace.toBrokenH2 T p w) K) =ᵐ[
    volume.restrict (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d)))]
    TauCeti.W1p.value (w.toBrokenH1 K)
  rw [BrokenH2.toBrokenH1_def, TauCeti.Wkp.value_lowerOrder_one]
  filter_upwards [(poly_exists_wkp2 T K (DGSpace.cellPoly T p w K)).choose_spec,
    DGSpace.value_ae_eq_cellPoly T w K] with x h1 h2
  exact h1.trans h2.symm

/-- Global `L²(Ω)` evaluation of `BrokenH1 T` as a linear map. -/
def BrokenH1.globalL2LM :
    BrokenH1 T →ₗ[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) where
  toFun := BrokenH1.globalL2 T
  map_add' := BrokenH1.globalL2_add T
  map_smul' := BrokenH1.globalL2_smul T

/-- Global `L²(Ω)` evaluation of `DGSpace T p` as a linear map. -/
def DGSpace.globalL2LM (p : ℕ) :
    DGSpace T p →ₗ[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) where
  toFun w := BrokenH1.globalL2 T w.toBrokenH1
  map_add' w₁ w₂ := by rw [DGSpace.toBrokenH1_add, BrokenH1.globalL2_add]
  map_smul' c w := by rw [DGSpace.toBrokenH1_smul, BrokenH1.globalL2_smul]; rfl

theorem DGSpace.globalL2LM_apply (p : ℕ) (w : DGSpace T p) :
    DGSpace.globalL2LM T p w = BrokenH1.globalL2 T w.toBrokenH1 := by rfl

theorem BrokenH1.globalL2_injective : Function.Injective (BrokenH1.globalL2 T) := by
  intro w₁ w₂ h
  funext K
  refine TauCeti.W1p.ext_value (Lp.ext ?_)
  filter_upwards [BrokenH1.globalL2_ae_eq_cell T w₁ K,
    BrokenH1.globalL2_ae_eq_cell T w₂ K] with x h1 h2
  rw [← h1, ← h2, h]

/-- `DGSpace T p` realized as a finite-dimensional closed subspace of `L²(Ω)`. -/
def dgL2Submodule (p : ℕ) :
    Submodule ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :=
  LinearMap.range (DGSpace.globalL2LM T p)

theorem mem_dgL2Submodule_iff (p : ℕ)
    {f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))} :
    f ∈ dgL2Submodule T p ↔ ∃ w : DGSpace T p, BrokenH1.globalL2 T w.toBrokenH1 = f := by rfl

/-- Linear isomorphism between `DGSpace T p` and its `L²(Ω)` subspace `dgL2Submodule T p`. -/
def DGSpace.l2Equiv (p : ℕ) : DGSpace T p ≃ₗ[ℝ] dgL2Submodule T p :=
  LinearEquiv.ofInjective (DGSpace.globalL2LM T p) fun _ _ h ↦
    DGSpace.ext T (BrokenH1.globalL2_injective T h)

@[simp] theorem DGSpace.l2Equiv_coe_apply (p : ℕ) (w : DGSpace T p) :
    (DGSpace.l2Equiv T p w : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) =
      BrokenH1.globalL2 T w.toBrokenH1 := by rfl

@[simp] theorem DGSpace.globalL2_l2Equiv_symm (p : ℕ) (f : dgL2Submodule T p) :
    BrokenH1.globalL2 T ((DGSpace.l2Equiv T p).symm f).toBrokenH1 = (f : _) :=
  congrArg Subtype.val ((DGSpace.l2Equiv T p).apply_symm_apply f)

private abbrev dgL2Equiv (p : ℕ) : DGSpace T p ≃ₗ[ℝ] dgL2Submodule T p :=
  DGSpace.l2Equiv T p

instance dgL2Submodule.instModuleFinite (p : ℕ) : Module.Finite ℝ (dgL2Submodule T p) :=
  Module.Finite.equiv (dgL2Equiv T p)

instance dgL2Submodule.instCompleteSpace (p : ℕ) : CompleteSpace (dgL2Submodule T p) :=
  (dgL2Submodule T p).isClosed_of_finiteDimensional.completeSpace_coe

/-- The `L²(Ω)`-orthogonal projection `Π_h : L²(Ω) →ₗ[ℝ] 𝕍_p`. -/
def dgL2Proj (p : ℕ) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →ₗ[ℝ] DGSpace T p :=
  ((dgL2Equiv T p).symm.toLinearMap).comp
    ((dgL2Submodule T p).orthogonalProjectionOnto.toLinearMap)

private lemma dgL2Proj_eq (p : ℕ)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    dgL2Proj T p f =
      (dgL2Equiv T p).symm ((dgL2Submodule T p).orthogonalProjectionOnto f) := rfl

theorem dgL2Proj_globalL2_eq_orthogonalProjection (p : ℕ)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    BrokenH1.globalL2 T (dgL2Proj T p f).toBrokenH1 =
      ((dgL2Submodule T p).orthogonalProjectionOnto f :
        Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) := by
  rw [dgL2Proj_eq]
  have heq := (dgL2Equiv T p).apply_symm_apply ((dgL2Submodule T p).orthogonalProjectionOnto f)
  exact congrArg Subtype.val heq

/-- Galerkin orthogonality of `dgL2Proj`: `⟨Π_h f, v_h⟩_Ω = ⟨f, v_h⟩_Ω` for all `v_h ∈ 𝕍_p`. -/
theorem dgL2Proj_inner_eq (p : ℕ)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) (v : DGSpace T p) :
    ⟪BrokenH1.globalL2 T (dgL2Proj T p f).toBrokenH1,
      BrokenH1.globalL2 T v.toBrokenH1⟫_ℝ =
      ⟪f, BrokenH1.globalL2 T v.toBrokenH1⟫_ℝ := by
  rw [dgL2Proj_globalL2_eq_orthogonalProjection]
  have hmem : BrokenH1.globalL2 T v.toBrokenH1 ∈ dgL2Submodule T p := ⟨v, rfl⟩
  have hsub := Submodule.sub_starProjection_mem_orthogonal (K := dgL2Submodule T p) f
  have horth : ⟪BrokenH1.globalL2 T v.toBrokenH1,
      f - ((dgL2Submodule T p).orthogonalProjectionOnto f :
        Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))⟫_ℝ = 0 :=
    Submodule.inner_right_of_mem_orthogonal hmem hsub
  rw [inner_sub_right, sub_eq_zero] at horth
  exact (real_inner_comm _ _).trans (horth.symm.trans (real_inner_comm _ _))

/-- `dgL2Proj` acts as the identity on `DGSpace T p`. -/
@[simp] theorem dgL2Proj_of_mem (p : ℕ) (v : DGSpace T p) :
    dgL2Proj T p (BrokenH1.globalL2 T v.toBrokenH1) = v := by
  apply (dgL2Equiv T p).injective
  apply Subtype.ext
  change BrokenH1.globalL2 T (dgL2Proj T p (BrokenH1.globalL2 T v.toBrokenH1)).toBrokenH1 =
    BrokenH1.globalL2 T v.toBrokenH1
  rw [dgL2Proj_globalL2_eq_orthogonalProjection]
  have hv : BrokenH1.globalL2 T v.toBrokenH1 ∈ dgL2Submodule T p := ⟨v, rfl⟩
  exact congrArg Subtype.val
    ((dgL2Submodule T p).orthogonalProjectionOnto_mem_subspace_eq_self ⟨_, hv⟩)

/-- `L²(Ω)` contraction `‖Π_h f‖_{L²(Ω)} ≤ ‖f‖_{L²(Ω)}`. -/
theorem norm_globalL2_dgL2Proj_le (p : ℕ)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ‖BrokenH1.globalL2 T (dgL2Proj T p f).toBrokenH1‖ ≤ ‖f‖ := by
  rw [dgL2Proj_globalL2_eq_orthogonalProjection]
  exact ((dgL2Submodule T p).orthogonalProjectionOnto.le_opNorm f).trans
    (mul_le_of_le_one_left (norm_nonneg f)
      (dgL2Submodule T p).orthogonalProjectionOnto_norm_le)

end DGSpaceDefs

/-! ### 2. Unconditional Discrete Trace-Inverse Inequality on `𝕍_p` -/

section DiscreteTraceInverse

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {Cell Face : Type*}

private noncomputable def dgGradVecLM (T : PolyhedralMesh Ω Cell Face) (p : ℕ) :
    DGSpace T p →ₗ[ℝ]
      PiLp 2 (fun K : Cell ↦ Lp (EuclideanSpace ℝ (Fin d)) 2
        (volume.restrict (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))))) where
  toFun w := WithLp.toLp 2 fun K ↦ BrokenH1.grad T w.toBrokenH1 K
  map_add' w₁ w₂ := by
    apply PiLp.ext
    intro K
    exact BrokenH1.grad_add T w₁.toBrokenH1 w₂.toBrokenH1 K
  map_smul' c w := by
    apply PiLp.ext
    intro K
    exact BrokenH1.grad_smul T c w.toBrokenH1 K

private noncomputable def dgTraceVecLM (T : PolyhedralMesh Ω Cell Face) (p : ℕ) :
    DGSpace T p →ₗ[ℝ]
      PiLp 2 (fun e : ↥T.mesh.interiorFaces ↦
        Lp (EuclideanSpace ℝ (Fin d)) 2 (T.facetMeasure e)) where
  toFun w := WithLp.toLp 2 fun e ↦
    Real.sqrt (T.facetMeshSize e) • avgGrad T (DGSpace.toBrokenH2 T p w) e
  map_add' w₁ w₂ := by
    apply PiLp.ext
    intro e
    change Real.sqrt (T.facetMeshSize e) •
        avgGrad T (DGSpace.toBrokenH2 T p (w₁ + w₂)) e =
      Real.sqrt (T.facetMeshSize e) • avgGrad T (DGSpace.toBrokenH2 T p w₁) e +
        Real.sqrt (T.facetMeshSize e) • avgGrad T (DGSpace.toBrokenH2 T p w₂) e
    rw [map_add, avgGrad_add, smul_add]
  map_smul' c w := by
    apply PiLp.ext
    intro e
    change Real.sqrt (T.facetMeshSize e) •
        avgGrad T (DGSpace.toBrokenH2 T p (c • w)) e =
      c • (Real.sqrt (T.facetMeshSize e) • avgGrad T (DGSpace.toBrokenH2 T p w) e)
    rw [map_smul, avgGrad_smul, smul_comm c]

private lemma partialW1p_eq_of_dgGradVec_eq (T : PolyhedralMesh Ω Cell Face) (p : ℕ)
    {w₁ w₂ : DGSpace T p} (h : dgGradVecLM T p w₁ = dgGradVecLM T p w₂)
    (K : Cell) (j : Fin d) :
    BrokenH2.partialW1p T (DGSpace.toBrokenH2 T p w₁) K j =
      BrokenH2.partialW1p T (DGSpace.toBrokenH2 T p w₂) K j := by
  refine TauCeti.W1p.ext_value (Lp.ext ?_)
  have hk : BrokenH1.grad T w₁.toBrokenH1 K = BrokenH1.grad T w₂.toBrokenH1 K :=
    congrArg (fun g : PiLp 2 _ ↦ g K) h
  filter_upwards [BrokenH2.value_partialW1p_ae T (DGSpace.toBrokenH2 T p w₁) K j,
    BrokenH2.value_partialW1p_ae T (DGSpace.toBrokenH2 T p w₂) K j] with x hx1 hx2
  rw [hx1, hx2, DGSpace.toBrokenH1_toBrokenH2, DGSpace.toBrokenH1_toBrokenH2, hk]

private lemma avgGrad_eq_of_dgGradVec_eq (T : PolyhedralMesh Ω Cell Face) (p : ℕ)
    {w₁ w₂ : DGSpace T p} (h : dgGradVecLM T p w₁ = dgGradVecLM T p w₂)
    (e : ↥T.mesh.interiorFaces) :
    avgGrad T (DGSpace.toBrokenH2 T p w₁) e = avgGrad T (DGSpace.toBrokenH2 T p w₂) e := by
  have hL : gradTraceLeft T (DGSpace.toBrokenH2 T p w₁) e =
      gradTraceLeft T (DGSpace.toBrokenH2 T p w₂) e := by
    apply Lp.ext
    have hcoord : ∀ j : Fin d, ∀ᵐ x ∂T.facetMeasure e,
        (gradTraceLeft T (DGSpace.toBrokenH2 T p w₁) e x) j =
          (gradTraceLeft T (DGSpace.toBrokenH2 T p w₂) e x) j := fun j ↦ by
      filter_upwards [gradTraceLeft_coord_ae T (DGSpace.toBrokenH2 T p w₁) e j,
        gradTraceLeft_coord_ae T (DGSpace.toBrokenH2 T p w₂) e j] with x hx1 hx2
      rw [hx1, hx2, partialW1p_eq_of_dgGradVec_eq T p h]
    filter_upwards [ae_all_iff.mpr hcoord] with x hx
    ext j; exact hx j
  have hR : gradTraceRight T (DGSpace.toBrokenH2 T p w₁) e =
      gradTraceRight T (DGSpace.toBrokenH2 T p w₂) e := by
    apply Lp.ext
    have hcoord : ∀ j : Fin d, ∀ᵐ x ∂T.facetMeasure e,
        (gradTraceRight T (DGSpace.toBrokenH2 T p w₁) e x) j =
          (gradTraceRight T (DGSpace.toBrokenH2 T p w₂) e x) j := fun j ↦ by
      filter_upwards [gradTraceRight_coord_ae T (DGSpace.toBrokenH2 T p w₁) e j,
        gradTraceRight_coord_ae T (DGSpace.toBrokenH2 T p w₂) e j] with x hx1 hx2
      rw [hx1, hx2, partialW1p_eq_of_dgGradVec_eq T p h]
    filter_upwards [ae_all_iff.mpr hcoord] with x hx
    ext j; exact hx j
  rw [avgGrad_def, avgGrad_def, hL, hR]

private lemma norm_smul_lp_sq {μ : Measure (EuclideanSpace ℝ (Fin d))} {r : ℝ} (hr : 0 ≤ r)
    (f : Lp (EuclideanSpace ℝ (Fin d)) 2 μ) :
    ‖Real.sqrt r • f‖ ^ 2 = r * ‖f‖ ^ 2 := by
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hr]

private noncomputable def avgGradFactorLM (T : PolyhedralMesh Ω Cell Face) (p : ℕ) :
    LinearMap.range (dgGradVecLM T p) →ₗ[ℝ]
      PiLp 2 (fun e : ↥T.mesh.interiorFaces ↦
        Lp (EuclideanSpace ℝ (Fin d)) 2 (T.facetMeasure e)) where
  toFun s := dgTraceVecLM T p s.2.choose
  map_add' s₁ s₂ := by
    change dgTraceVecLM T p (s₁ + s₂).2.choose =
      dgTraceVecLM T p s₁.2.choose + dgTraceVecLM T p s₂.2.choose
    rw [← (dgTraceVecLM T p).map_add]
    apply PiLp.ext
    intro e
    change Real.sqrt (T.facetMeshSize e) •
        avgGrad T (DGSpace.toBrokenH2 T p (s₁ + s₂).2.choose) e =
      Real.sqrt (T.facetMeshSize e) •
        avgGrad T (DGSpace.toBrokenH2 T p (s₁.2.choose + s₂.2.choose)) e
    refine congrArg (Real.sqrt (T.facetMeshSize e) • ·)
      (avgGrad_eq_of_dgGradVec_eq T p ?_ e)
    rw [(s₁ + s₂).2.choose_spec, map_add, s₁.2.choose_spec, s₂.2.choose_spec]
    rfl
  map_smul' c s := by
    change dgTraceVecLM T p (c • s).2.choose = c • dgTraceVecLM T p s.2.choose
    rw [← (dgTraceVecLM T p).map_smul]
    apply PiLp.ext
    intro e
    change Real.sqrt (T.facetMeshSize e) •
        avgGrad T (DGSpace.toBrokenH2 T p (c • s).2.choose) e =
      Real.sqrt (T.facetMeshSize e) •
        avgGrad T (DGSpace.toBrokenH2 T p (c • s.2.choose)) e
    refine congrArg (Real.sqrt (T.facetMeshSize e) • ·)
      (avgGrad_eq_of_dgGradVec_eq T p ?_ e)
    rw [(c • s).2.choose_spec, map_smul, s.2.choose_spec]
    rfl

/-- **Unconditional discrete trace-inverse inequality on `𝕍_p`**:
`∑_e h_e ‖{{∇w_h}}‖²_{L²(e)} ≤ C_inv ∑_K ‖∇w_h‖²_{L²(K)}` for all `w_h ∈ DGSpace T p`. -/
theorem exists_dg_avgGrad_bound (T : PolyhedralMesh Ω Cell Face) (p : ℕ) :
    ∃ C_inv ≥ 0, ∀ w : DGSpace T p,
      ∑ e : ↥T.mesh.interiorFaces,
          T.facetMeshSize e * ‖avgGrad T (DGSpace.toBrokenH2 T p w) e‖ ^ 2 ≤
        C_inv * brokenH1GradNormSq T w.toBrokenH1 := by
  let _ := T.fintypeCell
  have _ : Module.Finite ℝ (LinearMap.range (dgGradVecLM T p)) :=
    LinearMap.finiteDimensional_range (dgGradVecLM T p)
  let factorCLM := LinearMap.toContinuousLinearMap (avgGradFactorLM T p)
  refine ⟨‖factorCLM‖ ^ 2, sq_nonneg _, fun w ↦ ?_⟩
  let sw : LinearMap.range (dgGradVecLM T p) := ⟨dgGradVecLM T p w, ⟨w, rfl⟩⟩
  have htr : factorCLM sw = dgTraceVecLM T p w := by
    apply PiLp.ext
    intro e
    change Real.sqrt (T.facetMeshSize e) •
        avgGrad T (DGSpace.toBrokenH2 T p sw.2.choose) e =
      Real.sqrt (T.facetMeshSize e) •
        avgGrad T (DGSpace.toBrokenH2 T p w) e
    exact congrArg (Real.sqrt (T.facetMeshSize e) • ·)
      (avgGrad_eq_of_dgGradVec_eq T p sw.2.choose_spec e)
  have hnorm_sq : ‖factorCLM sw‖ ^ 2 ≤ (‖factorCLM‖ * ‖sw‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (factorCLM.le_opNorm sw) 2
  have hlhs : ‖factorCLM sw‖ ^ 2 = ∑ e : ↥T.mesh.interiorFaces,
      T.facetMeshSize e * ‖avgGrad T (DGSpace.toBrokenH2 T p w) e‖ ^ 2 := by
    rw [htr, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    exact norm_smul_lp_sq (T.facetMeshSize_pos e).le _
  have hrhs : ‖sw‖ ^ 2 = brokenH1GradNormSq T w.toBrokenH1 := by
    change ‖dgGradVecLM T p w‖ ^ 2 = _
    rw [PiLp.norm_sq_eq_of_L2, brokenH1GradNormSq_def]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    change ‖BrokenH1.grad T w.toBrokenH1 K‖ ^ 2 = _
    rw [BrokenH1.grad_def]
  rw [mul_pow, hlhs, hrhs] at hnorm_sq
  exact hnorm_sq

end DiscreteTraceInverse

end Papers.arxiv_2410_05040

end
