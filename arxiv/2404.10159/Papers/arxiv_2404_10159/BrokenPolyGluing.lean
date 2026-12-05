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

public import Papers.arxiv_2404_10159.BrokenPolySpace

import Mathlib.Topology.LocallyFinite

/-!
# Periodic Facet Pairing Identities and Continuous Polynomial Gluing

Formalizes the periodic facet-involution summation identities for broken polynomials in
`BrokenPoly T kind k` (matrix-bilinear average/jump pairings, symmetric Gauss--Green identities,
and continuous-test facet vanishing), together with the characterization and gluing of the
continuous periodic subspace $C_0 \cap V^{h,k}$ onto the 3-torus $\mathbb{T}^3$ and the $k_0 = 0$
constancy result.

## Main declarations

- `PeriodicPolyhedralPartition.partnerEquiv`, `PeriodicPolyhedralPartition.sum_facet_partner_eq`.
- `traceMinus_partner`, `tracePlus_partner`, `facetAvg_partner`, `facetJump_partner`.
- `sum_facet_antisymm_eq_zero`, `sum_facet_avg_mul_minus_eq`, `sum_facet_jump_mul_minus_eq`,
  `sum_cell_mul_partialDerivBroken_symm`, `sum_facet_continuous_vanishing`.
- `IsContinuousPeriodic`, `continuousPeriodicSubmodule`,
  `isContinuousPeriodic_iff_facetJump_eq_zero`,
  `isContinuousPeriodic_iff_setIntegral_facetJump_sq_eq_zero`,
  `exists_eq_const_of_isContinuousPeriodic_zero`,
  `evalContinuous`, `evalContinuous_toUnitAddTorus_eq_cellPoly`,
  `evalBroken_eq_evalContinuous_on_cellOpen`, `evalBroken_ae_eq_evalContinuous`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal ContDiff Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2404_10159

local notation "T3" => UnitAddTorus (Fin 3)

/-! ### Section 1: Facet Partner Involution and Bilinear Pairing Identities -/

section FacetPairing

namespace PeriodicPolyhedralPartition

/-- Involution on all mesh facets pairing each `(K, i)` with its periodic partner. -/
def partnerEquiv (T : PeriodicPolyhedralPartition) :
    (Σ K : T.Cell, T.facetIdx K) ≃ (Σ K : T.Cell, T.facetIdx K) where
  toFun p := T.partner p.1 p.2
  invFun p := T.partner p.1 p.2
  left_inv p := T.partner_involutive p.1 p.2
  right_inv p := T.partner_involutive p.1 p.2

/-- Application of `partnerEquiv` evaluates to `T.partner`. -/
@[simp]
theorem partnerEquiv_apply (T : PeriodicPolyhedralPartition) (p : Σ K : T.Cell, T.facetIdx K) :
    T.partnerEquiv p = T.partner p.1 p.2 := by rfl

/-- Inverse application of `partnerEquiv` also evaluates to `T.partner`. -/
@[simp]
theorem partnerEquiv_symm_apply (T : PeriodicPolyhedralPartition)
    (p : Σ K : T.Cell, T.facetIdx K) :
    T.partnerEquiv.symm p = T.partner p.1 p.2 := by rfl

/-- Reindexing a double facet integral sum by the periodic partner involution shifts the
integration point by `intShiftE3 (T.shift K i)`. -/
theorem sum_facet_partner_eq (T : PeriodicPolyhedralPartition)
    (F : ∀ K : T.Cell, T.facetIdx K → E3 → ℝ) :
    (∑ K : T.Cell, ∑ i : T.facetIdx K, ∫ x in T.facet K i, F K i x ∂μHE[2]) =
      ∑ K : T.Cell, ∑ i : T.facetIdx K,
        ∫ x in T.facet K i,
          F (T.partner K i).1 (T.partner K i).2 (x + intShiftE3 (T.shift K i)) ∂μHE[2] := by
  let g : (Σ K : T.Cell, T.facetIdx K) → ℝ :=
    fun p ↦ ∫ x in T.facet p.1 p.2, F p.1 p.2 x ∂μHE[2]
  change (∑ K : T.Cell, ∑ i : T.facetIdx K, g ⟨K, i⟩) = _
  rw [← Fintype.sum_sigma g, ← Equiv.sum_comp T.partnerEquiv g]
  simp only [partnerEquiv_apply]
  rw [Fintype.sum_sigma (fun p : Σ K : T.Cell, T.facetIdx K ↦ g (T.partner p.1 p.2))]
  refine Finset.sum_congr rfl fun K _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  exact (T.setIntegral_facet_partner K i
    (fun y ↦ F (T.partner K i).1 (T.partner K i).2 y)).symm

end PeriodicPolyhedralPartition

private lemma integrableOn_facet_of_continuous (T : PeriodicPolyhedralPartition) (K : T.Cell)
    (i : T.facetIdx K) {g : E3 → ℝ} (hg : Continuous g) :
    IntegrableOn g (T.facet K i) μHE[2] := by
  have hfin : (μHE[2] : Measure E3) (T.facet K i) < ⊤ := by
    simpa [PeriodicPolyhedralPartition.facet_def, finrank_euclideanSpace_fin] using
      TauCeti.euclideanHausdorffMeasure_polyhedronFacet_lt_top (T.normal_unit K) (T.threshold K)
        (T.cellOpen_isBounded K) i
  obtain ⟨M, hM⟩ := (T.isCompact_cellClosed K).exists_bound_of_continuousOn hg.continuousOn
  exact IntegrableOn.of_bound hfin hg.aestronglyMeasurable M
    (ae_restrict_of_forall_mem (T.measurableSet_facet K i) fun x hx ↦
      hM x (T.facet_subset_cellClosed K i hx))

private lemma integrableOn_cellOpen_of_continuous (T : PeriodicPolyhedralPartition) (K : T.Cell)
    {g : E3 → ℝ} (hg : Continuous g) :
    IntegrableOn g (T.cellOpen K) volume :=
  (hg.continuousOn.integrableOn_compact (T.isCompact_cellClosed K)).mono_set
    (T.closure_cellOpen_eq K ▸ subset_closure)

variable {T : PeriodicPolyhedralPartition} {kind : PolyElementKind} {k : ℕ}

/-- Inside trace on the periodic partner facet equals the outside trace on `(K, i)`. -/
@[simp]
theorem traceMinus_partner (v : BrokenPoly T kind k) (K : T.Cell) (i : T.facetIdx K)
    (x : E3) :
    traceMinus v (T.partner K i).1 (T.partner K i).2 (x + intShiftE3 (T.shift K i)) =
      tracePlus v K i x := by
  rw [traceMinus_def, tracePlus_def]

/-- Outside trace on the periodic partner facet equals the inside trace on `(K, i)`. -/
@[simp]
theorem tracePlus_partner (v : BrokenPoly T kind k) (K : T.Cell) (i : T.facetIdx K)
    (x : E3) :
    tracePlus v (T.partner K i).1 (T.partner K i).2 (x + intShiftE3 (T.shift K i)) =
      traceMinus v K i x := by
  rw [tracePlus_def, traceMinus_def, T.partner_involutive K i, T.shift_partner K i,
    intShiftE3_neg, add_neg_cancel_right]

/-- Facet average is invariant under passing to the periodic partner facet. -/
@[simp]
theorem facetAvg_partner (v : BrokenPoly T kind k) (K : T.Cell) (i : T.facetIdx K)
    (x : E3) :
    facetAvg v (T.partner K i).1 (T.partner K i).2 (x + intShiftE3 (T.shift K i)) =
      facetAvg v K i x := by
  rw [facetAvg_def, facetAvg_def, tracePlus_partner, traceMinus_partner]; ring

/-- Facet jump reverses sign under passing to the periodic partner facet. -/
@[simp]
theorem facetJump_partner (v : BrokenPoly T kind k) (K : T.Cell) (i : T.facetIdx K)
    (x : E3) :
    facetJump v (T.partner K i).1 (T.partner K i).2 (x + intShiftE3 (T.shift K i)) =
      -facetJump v K i x := by
  rw [facetJump_def, facetJump_def, tracePlus_partner, traceMinus_partner]; ring

/-- Sum of Hausdorff surface integrals over all facets vanishes for any continuous flux
antisymmetric under periodic facet pairing. -/
theorem sum_facet_antisymm_eq_zero {T : PeriodicPolyhedralPartition}
    (F : ∀ K : T.Cell, T.facetIdx K → E3 → ℝ)
    (hF_cont : ∀ K i, Continuous (F K i))
    (hF_anti : ∀ K i, ∀ x ∈ T.facet K i,
      F (T.partner K i).1 (T.partner K i).2 (x + intShiftE3 (T.shift K i)) = -F K i x) :
    ∑ K : T.Cell, ∑ i : T.facetIdx K, ∫ x in T.facet K i, F K i x ∂μHE[2] = 0 := by
  set S : ℝ := ∑ K : T.Cell, ∑ i : T.facetIdx K, ∫ x in T.facet K i, F K i x ∂μHE[2]
  have h2S : S + S = 0 := by
    conv_lhs => rhs; dsimp [S]; rw [T.sum_facet_partner_eq F]
    simp only [S, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun K _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
    have h1 := integrableOn_facet_of_continuous T K i (hF_cont K i)
    have h2 : IntegrableOn
        (fun x : E3 ↦ F (T.partner K i).1 (T.partner K i).2 (x + intShiftE3 (T.shift K i)))
        (T.facet K i) μHE[2] :=
      integrableOn_facet_of_continuous T K i
        ((hF_cont (T.partner K i).1 (T.partner K i).2).comp (continuous_id.add continuous_const))
    rw [← integral_add h1 h2, ← (integral_zero E3 ℝ : ∫ _ in T.facet K i, (0 : ℝ) ∂μHE[2] = 0)]
    refine setIntegral_congr_fun (T.measurableSet_facet K i) fun x hx ↦ ?_
    rw [hF_anti K i x hx, add_neg_cancel]
  linarith

private lemma dotProduct_mulVec_comm {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ}
    (hB : B.IsSymm) (p q : Fin m → ℝ) :
    p ⬝ᵥ B.mulVec q = q ⬝ᵥ B.mulVec p := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← hB.apply b a]; ring

private lemma continuous_dotProduct_mulVec {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    {p q : Fin m → E3 → ℝ} (hp : ∀ a, Continuous (p a)) (hq : ∀ a, Continuous (q a)) :
    Continuous fun x ↦ (fun a ↦ p a x) ⬝ᵥ M.mulVec (fun a ↦ q a x) := by
  simp only [dotProduct, Matrix.mulVec]
  exact continuous_finsetSum _ fun a _ ↦ (hp a).mul
    (continuous_finsetSum _ fun b _ ↦ continuous_const.mul (hq b))

/-- Symmetric-matrix average-minus facet pairing identity for an antisymmetric facet weight `c`. -/
theorem sum_facet_avg_mul_minus_eq {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ} (hB : B.IsSymm)
    (u : Fin m → BrokenPoly T kind k) (c : ∀ K : T.Cell, T.facetIdx K → ℝ)
    (hc : ∀ K i, c (T.partner K i).1 (T.partner K i).2 = -c K i) :
    ∑ K : T.Cell, ∑ i : T.facetIdx K, c K i *
        ∫ x in T.facet K i,
          (fun a ↦ facetAvg (u a) K i x) ⬝ᵥ B.mulVec (fun a ↦ traceMinus (u a) K i x) ∂μHE[2] =
      (1 / 2 : ℝ) * ∑ K : T.Cell, ∑ i : T.facetIdx K, c K i *
        ∫ x in T.facet K i,
          (fun a ↦ traceMinus (u a) K i x) ⬝ᵥ B.mulVec (fun a ↦ traceMinus (u a) K i x)
            ∂μHE[2] := by
  have hcross : ∑ K : T.Cell, ∑ i : T.facetIdx K, ∫ x in T.facet K i,
      c K i * ((fun a ↦ tracePlus (u a) K i x) ⬝ᵥ B.mulVec (fun a ↦ traceMinus (u a) K i x))
        ∂μHE[2] = 0 := by
    refine sum_facet_antisymm_eq_zero
      (fun K i x ↦ c K i *
        ((fun a ↦ tracePlus (u a) K i x) ⬝ᵥ B.mulVec (fun a ↦ traceMinus (u a) K i x)))
      (fun K i ↦ continuous_const.mul (continuous_dotProduct_mulVec B
        (fun a ↦ continuous_tracePlus (u a) K i) (fun a ↦ continuous_traceMinus (u a) K i)))
      fun K i x _ ↦ ?_
    simp only [tracePlus_partner, traceMinus_partner, hc K i]
    rw [dotProduct_mulVec_comm hB]; ring
  have hsplit (K : T.Cell) (i : T.facetIdx K) :
      ∫ x in T.facet K i,
        (fun a ↦ facetAvg (u a) K i x) ⬝ᵥ B.mulVec (fun a ↦ traceMinus (u a) K i x) ∂μHE[2] =
      (1 / 2 : ℝ) * ∫ x in T.facet K i,
        (fun a ↦ tracePlus (u a) K i x) ⬝ᵥ B.mulVec (fun a ↦ traceMinus (u a) K i x) ∂μHE[2] +
      (1 / 2 : ℝ) * ∫ x in T.facet K i,
        (fun a ↦ traceMinus (u a) K i x) ⬝ᵥ B.mulVec (fun a ↦ traceMinus (u a) K i x)
          ∂μHE[2] := by
    have hp := integrableOn_facet_of_continuous T K i (continuous_dotProduct_mulVec B
      (fun a ↦ continuous_tracePlus (u a) K i) (fun a ↦ continuous_traceMinus (u a) K i))
    have hm := integrableOn_facet_of_continuous T K i (continuous_dotProduct_mulVec B
      (fun a ↦ continuous_traceMinus (u a) K i) (fun a ↦ continuous_traceMinus (u a) K i))
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hp.const_mul _) (hm.const_mul _)]
    refine setIntegral_congr_fun (T.measurableSet_facet K i) fun x _ ↦ ?_
    simp only [facetAvg_def, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hsplit, mul_add, Finset.sum_add_distrib]
  have h1 : (∑ K : T.Cell, ∑ i : T.facetIdx K, c K i * ((1 / 2 : ℝ) * ∫ x in T.facet K i,
      (fun a ↦ tracePlus (u a) K i x) ⬝ᵥ B.mulVec (fun a ↦ traceMinus (u a) K i x) ∂μHE[2])) =
      (1 / 2 : ℝ) * ∑ K : T.Cell, ∑ i : T.facetIdx K, ∫ x in T.facet K i,
        c K i * ((fun a ↦ tracePlus (u a) K i x) ⬝ᵥ B.mulVec (fun a ↦ traceMinus (u a) K i x))
          ∂μHE[2] := by
    simp only [Finset.mul_sum, integral_const_mul]
    exact Finset.sum_congr rfl fun K _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 : (∑ K : T.Cell, ∑ i : T.facetIdx K, c K i * ((1 / 2 : ℝ) * ∫ x in T.facet K i,
      (fun a ↦ traceMinus (u a) K i x) ⬝ᵥ B.mulVec (fun a ↦ traceMinus (u a) K i x) ∂μHE[2])) =
      (1 / 2 : ℝ) * ∑ K : T.Cell, ∑ i : T.facetIdx K, c K i * ∫ x in T.facet K i,
        (fun a ↦ traceMinus (u a) K i x) ⬝ᵥ B.mulVec (fun a ↦ traceMinus (u a) K i x)
          ∂μHE[2] := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun K _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h1, hcross, mul_zero, zero_add, h2]

private lemma dotProduct_mulVec_sub {m : ℕ} (D : Matrix (Fin m) (Fin m) ℝ)
    (q r : Fin m → ℝ) :
    (q - r) ⬝ᵥ D.mulVec r + (-(q - r)) ⬝ᵥ D.mulVec q = -((q - r) ⬝ᵥ D.mulVec (q - r)) := by
  simp only [dotProduct, Matrix.mulVec, Pi.sub_apply, Pi.neg_apply, Finset.mul_sum,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-- Jump-minus facet pairing identity for any symmetric facet weight `d`. -/
theorem sum_facet_jump_mul_minus_eq {m : ℕ} (D : Matrix (Fin m) (Fin m) ℝ)
    (u : Fin m → BrokenPoly T kind k) (d : ∀ K : T.Cell, T.facetIdx K → ℝ)
    (hd : ∀ K i, d (T.partner K i).1 (T.partner K i).2 = d K i) :
    ∑ K : T.Cell, ∑ i : T.facetIdx K, d K i *
        ∫ x in T.facet K i,
          (fun a ↦ facetJump (u a) K i x) ⬝ᵥ D.mulVec (fun a ↦ traceMinus (u a) K i x) ∂μHE[2] =
      -(1 / 2 : ℝ) * ∑ K : T.Cell, ∑ i : T.facetIdx K, d K i *
        ∫ x in T.facet K i,
          (fun a ↦ facetJump (u a) K i x) ⬝ᵥ D.mulVec (fun a ↦ facetJump (u a) K i x)
            ∂μHE[2] := by
  let S : ℝ := ∑ K : T.Cell, ∑ i : T.facetIdx K, d K i *
    ∫ x in T.facet K i,
      (fun a ↦ facetJump (u a) K i x) ⬝ᵥ D.mulVec (fun a ↦ traceMinus (u a) K i x) ∂μHE[2]
  have hS_eq : S = ∑ K : T.Cell, ∑ i : T.facetIdx K, ∫ x in T.facet K i,
      d K i * ((fun a ↦ facetJump (u a) K i x) ⬝ᵥ D.mulVec (fun a ↦ traceMinus (u a) K i x))
        ∂μHE[2] := by simp only [S, integral_const_mul]
  have hS_p : S = ∑ K : T.Cell, ∑ i : T.facetIdx K, ∫ x in T.facet K i,
      d K i * (-(fun a ↦ facetJump (u a) K i x) ⬝ᵥ D.mulVec (fun a ↦ tracePlus (u a) K i x))
        ∂μHE[2] := by
    rw [hS_eq, T.sum_facet_partner_eq]
    refine Finset.sum_congr rfl fun K _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    refine setIntegral_congr_fun (T.measurableSet_facet K i) fun x _ ↦ ?_
    simp [hd K i, facetJump_partner, traceMinus_partner, dotProduct, Matrix.mulVec]
  have h2S : S + S = -(∑ K : T.Cell, ∑ i : T.facetIdx K, d K i * ∫ x in T.facet K i,
      (fun a ↦ facetJump (u a) K i x) ⬝ᵥ D.mulVec (fun a ↦ facetJump (u a) K i x) ∂μHE[2]) := by
    conv_lhs => lhs; rw [hS_eq]
    conv_lhs => rhs; rw [hS_p]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun K _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : IntegrableOn (fun x ↦ d K i * ((fun a ↦ facetJump (u a) K i x) ⬝ᵥ
        D.mulVec (fun a ↦ traceMinus (u a) K i x))) (T.facet K i) μHE[2] :=
      integrableOn_facet_of_continuous T K i (continuous_const.mul (continuous_dotProduct_mulVec D
        (fun a ↦ continuous_facetJump (u a) K i) (fun a ↦ continuous_traceMinus (u a) K i)))
    have h2 : IntegrableOn (fun x ↦ d K i * (-(fun a ↦ facetJump (u a) K i x) ⬝ᵥ
        D.mulVec (fun a ↦ tracePlus (u a) K i x))) (T.facet K i) μHE[2] :=
      integrableOn_facet_of_continuous T K i (continuous_const.mul (continuous_dotProduct_mulVec D
        (fun a ↦ (continuous_facetJump (u a) K i).neg) (fun a ↦ continuous_tracePlus (u a) K i)))
    rw [← integral_add h1 h2]
    conv_rhs => rw [← integral_const_mul, ← integral_neg]
    refine setIntegral_congr_fun (T.measurableSet_facet K i) fun x _ ↦ ?_
    rw [← mul_add, ← mul_neg]
    congr 1
    have hsub : (fun a ↦ facetJump (u a) K i x) =
        (fun a ↦ tracePlus (u a) K i x) - (fun a ↦ traceMinus (u a) K i x) :=
      funext fun a ↦ facetJump_def (u a) K i x
    rw [hsub]
    exact dotProduct_mulVec_sub D (fun a ↦ tracePlus (u a) K i x)
      (fun a ↦ traceMinus (u a) K i x)
  change S = _; linarith

private lemma integral_dotProduct_mulVec {m : ℕ} {μ : Measure E3} (M : Matrix (Fin m) (Fin m) ℝ)
    {p q : Fin m → E3 → ℝ} (hint : ∀ a b, Integrable (fun x ↦ p a x * (M a b * q b x)) μ) :
    ∫ x, (fun a ↦ p a x) ⬝ᵥ M.mulVec (fun a ↦ q a x) ∂μ =
      ∑ a : Fin m, ∑ b : Fin m, M a b * ∫ x, p a x * q b x ∂μ := by
  have hint_a (a : Fin m) : Integrable (fun x ↦ p a x * ∑ b : Fin m, M a b * q b x) μ := by
    simpa only [Finset.mul_sum] using integrable_finsetSum Finset.univ fun b _ ↦ hint a b
  simp only [dotProduct, Matrix.mulVec]
  rw [integral_finsetSum Finset.univ fun a _ ↦ hint_a a]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum Finset.univ fun b _ ↦ hint a b]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)

/-- Symmetric-matrix Gauss--Green volume-to-facet identity for `partialDerivBroken`. -/
theorem sum_cell_mul_partialDerivBroken_symm {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ}
    (hB : B.IsSymm) (u : Fin m → BrokenPoly T kind k) (j : Fin 3) :
    ∑ K : T.Cell, ∫ x in T.cellOpen K,
        (fun a ↦ ((u a).cellPoly K : E3 → ℝ) x) ⬝ᵥ
          B.mulVec (fun a ↦ ((partialDerivBroken j (u a)).cellPoly K : E3 → ℝ) x) =
      (1 / 2 : ℝ) * ∑ K : T.Cell, ∑ i : T.facetIdx K, (T.normal K i) j *
        ∫ x in T.facet K i,
          (fun a ↦ traceMinus (u a) K i x) ⬝ᵥ B.mulVec (fun a ↦ traceMinus (u a) K i x)
            ∂μHE[2] := by
  let ej : E3 := EuclideanSpace.single j (1 : ℝ)
  have hcell (K : T.Cell) :
      2 * ∫ x in T.cellOpen K, ((fun a ↦ ((u a).cellPoly K : E3 → ℝ) x) ⬝ᵥ
          B.mulVec (fun a ↦ ((partialDerivBroken j (u a)).cellPoly K : E3 → ℝ) x)) =
        ∑ i : T.facetIdx K, (T.normal K i) j * ∫ x in T.facet K i,
          (fun a ↦ traceMinus (u a) K i x) ⬝ᵥ B.mulVec (fun a ↦ traceMinus (u a) K i x)
            ∂μHE[2] := by
    let p : Fin m → E3 → ℝ := fun a x ↦ ((u a).cellPoly K : E3 → ℝ) x
    let dp : Fin m → E3 → ℝ := fun a x ↦ ((partialDerivBroken j (u a)).cellPoly K : E3 → ℝ) x
    have hp_cd (a : Fin m) : ContDiff ℝ 1 (p a) :=
      (contDiff_of_mem_localPolySpace ((u a).cellPoly K).2).of_le (by simp)
    have hdp_cont (a : Fin m) : Continuous (dp a) :=
      (contDiff_of_mem_localPolySpace ((partialDerivBroken j (u a)).cellPoly K).2).continuous
    have hL : ∫ x in T.cellOpen K, (fun a ↦ p a x) ⬝ᵥ B.mulVec (fun a ↦ dp a x) =
        ∑ a : Fin m, ∑ b : Fin m, B a b * ∫ x in T.cellOpen K, p a x * dp b x :=
      integral_dotProduct_mulVec B fun a b ↦ integrableOn_cellOpen_of_continuous T K
        ((hp_cd a).continuous.mul (continuous_const.mul (hdp_cont b)))
    have hL_sym : ∑ a : Fin m, ∑ b : Fin m, B a b * ∫ x in T.cellOpen K, dp a x * p b x =
        ∑ a : Fin m, ∑ b : Fin m, B a b * ∫ x in T.cellOpen K, p a x * dp b x := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← hB.apply b a]
      exact congrArg (B a b * ·)
        (setIntegral_congr_fun (T.measurableSet_cellOpen K) fun x _ ↦ mul_comm _ _)
    have hIBP (a b : Fin m) :
        (∫ x in T.cellOpen K, p a x * dp b x) + (∫ x in T.cellOpen K, dp a x * p b x) =
          ∑ i : T.facetIdx K, (T.normal K i) j * ∫ x in T.facet K i, p a x * p b x ∂μHE[2] := by
      have heq := T.setIntegral_cell_mul_fderiv_apply K (hp_cd a) (hp_cd b) ej
      have hinner (i : T.facetIdx K) : ⟪ej, T.normal K i⟫ = (T.normal K i) j := by
        simp [ej, EuclideanSpace.inner_single_left]
      simp_rw [hinner] at heq
      simpa [dp, p, cellPoly_partialDerivBroken_apply] using heq
    have hfacet (i : T.facetIdx K) :
        ∫ x in T.facet K i,
          (fun a ↦ traceMinus (u a) K i x) ⬝ᵥ B.mulVec (fun a ↦ traceMinus (u a) K i x)
            ∂μHE[2] =
          ∑ a : Fin m, ∑ b : Fin m, B a b * ∫ x in T.facet K i, p a x * p b x ∂μHE[2] := by
      simp only [traceMinus_def]
      exact integral_dotProduct_mulVec B fun a b ↦ integrableOn_facet_of_continuous T K i
        ((hp_cd a).continuous.mul (continuous_const.mul (hp_cd b).continuous))
    have hR : ∑ i : T.facetIdx K, (T.normal K i) j * ∫ x in T.facet K i,
          (fun a ↦ traceMinus (u a) K i x) ⬝ᵥ B.mulVec (fun a ↦ traceMinus (u a) K i x)
            ∂μHE[2] =
        ∑ a : Fin m, ∑ b : Fin m, B a b * ∑ i : T.facetIdx K, (T.normal K i) j *
          ∫ x in T.facet K i, p a x * p b x ∂μHE[2] := by
      simp_rw [hfacet, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    change 2 * ∫ x in T.cellOpen K, (fun a ↦ p a x) ⬝ᵥ B.mulVec (fun a ↦ dp a x) = _
    rw [hL, two_mul]
    conv_lhs => rhs; rw [← hL_sym]
    simp only [← Finset.sum_add_distrib, ← mul_add, hIBP]
    rw [hR]
  have hsum : 2 * ∑ K : T.Cell, ∫ x in T.cellOpen K, ((fun a ↦ ((u a).cellPoly K : E3 → ℝ) x) ⬝ᵥ
        B.mulVec (fun a ↦ ((partialDerivBroken j (u a)).cellPoly K : E3 → ℝ) x)) =
      ∑ K : T.Cell, ∑ i : T.facetIdx K, (T.normal K i) j * ∫ x in T.facet K i,
        (fun a ↦ traceMinus (u a) K i x) ⬝ᵥ B.mulVec (fun a ↦ traceMinus (u a) K i x)
          ∂μHE[2] := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun K _ ↦ hcell K
  linarith

/-- Surface integrals of an antisymmetric facet vector field against continuous broken
polynomials vanish identically. -/
theorem sum_facet_continuous_vanishing {m : ℕ} (u : Fin m → BrokenPoly T kind k)
    (hu : ∀ a K i, ∀ x ∈ T.facet K i, facetJump (u a) K i x = 0)
    (G : Fin m → ∀ K : T.Cell, T.facetIdx K → E3 → ℝ)
    (hG_cont : ∀ a K i, Continuous (G a K i))
    (hG_anti : ∀ a K i, ∀ x ∈ T.facet K i,
      G a (T.partner K i).1 (T.partner K i).2 (x + intShiftE3 (T.shift K i)) = -G a K i x) :
    ∑ K : T.Cell, ∑ i : T.facetIdx K,
      ∫ x in T.facet K i, (fun a ↦ G a K i x) ⬝ᵥ (fun a ↦ traceMinus (u a) K i x) ∂μHE[2] =
        0 := by
  refine sum_facet_antisymm_eq_zero
    (fun K i x ↦ (fun a ↦ G a K i x) ⬝ᵥ (fun a ↦ traceMinus (u a) K i x))
    (fun K i ↦ continuous_finsetSum _ fun a _ ↦
      (hG_cont a K i).mul (continuous_traceMinus (u a) K i))
    fun K i x hx ↦ ?_
  simp only [dotProduct, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hjump : tracePlus (u a) K i x = traceMinus (u a) K i x :=
    sub_eq_zero.mp (by simpa [facetJump_def] using hu a K i x hx)
  rw [hG_anti a K i x hx, traceMinus_partner, hjump, neg_mul]

end FacetPairing

/-! ### Section 2: Continuous Periodic Subspace `C₀ ∩ V^{h,k}` and Gluing -/

section ContinuousGluing

variable {T : PeriodicPolyhedralPartition} {kind : PolyElementKind} {k : ℕ}

/-- A broken polynomial `v : BrokenPoly T kind k` is continuous and periodic when its closed-cell
restrictions agree with a continuous function on the 3-torus `T3`. -/
def IsContinuousPeriodic (v : BrokenPoly T kind k) : Prop :=
  ∃ f : C(T3, ℝ), ∀ K : T.Cell, ∀ x ∈ T.cellClosed K,
    (v.cellPoly K : E3 → ℝ) x = f (toUnitAddTorus x)

/-- Explicit definitional characterization of `IsContinuousPeriodic`. -/
theorem isContinuousPeriodic_def (v : BrokenPoly T kind k) :
    IsContinuousPeriodic v ↔
      ∃ f : C(T3, ℝ), ∀ K : T.Cell, ∀ x ∈ T.cellClosed K,
        (v.cellPoly K : E3 → ℝ) x = f (toUnitAddTorus x) :=
  Iff.rfl

private theorem isContinuousPeriodic_zero : IsContinuousPeriodic (0 : BrokenPoly T kind k) :=
  ⟨0, fun _ _ _ ↦ by simp⟩

private theorem isContinuousPeriodic_add {u v : BrokenPoly T kind k}
    (hu : IsContinuousPeriodic u) (hv : IsContinuousPeriodic v) :
    IsContinuousPeriodic (u + v) := by
  obtain ⟨f, hf⟩ := hu; obtain ⟨g, hg⟩ := hv
  exact ⟨f + g, fun K x hx ↦ by simp [hf K x hx, hg K x hx]⟩

private theorem isContinuousPeriodic_smul (c : ℝ) {v : BrokenPoly T kind k}
    (hv : IsContinuousPeriodic v) : IsContinuousPeriodic (c • v) := by
  obtain ⟨f, hf⟩ := hv
  exact ⟨c • f, fun K x hx ↦ by simp [hf K x hx]⟩

/-- Subspace $C_0 \cap V^{h,k}$ of continuous periodic elements of `BrokenPoly T kind k`. -/
def continuousPeriodicSubmodule (T : PeriodicPolyhedralPartition)
    (kind : PolyElementKind) (k : ℕ) : Submodule ℝ (BrokenPoly T kind k) where
  carrier := {v | IsContinuousPeriodic v}
  zero_mem' := isContinuousPeriodic_zero
  add_mem' hu hv := isContinuousPeriodic_add hu hv
  smul_mem' c _ hv := isContinuousPeriodic_smul c hv

/-- Membership in `continuousPeriodicSubmodule T kind k` characterizes `IsContinuousPeriodic`. -/
@[simp]
theorem mem_continuousPeriodicSubmodule_iff {v : BrokenPoly T kind k} :
    v ∈ continuousPeriodicSubmodule T kind k ↔ IsContinuousPeriodic v :=
  Iff.rfl

private lemma exists_shifted_cellClosed (T : PeriodicPolyhedralPartition) (y : E3) :
    ∃ p : T.Cell × (Fin 3 → ℤ), y - intShiftE3 p.2 ∈ T.cellClosed p.1 := by
  let z : Fin 3 → ℤ := fun j ↦ ⌊y j⌋
  have hy_cube : y - intShiftE3 z ∈ unitCubeClosed := by
    rw [mem_unitCubeClosed_iff]; intro j
    simp only [PiLp.sub_apply, intShiftE3_apply, z]
    exact ⟨sub_nonneg.mpr (Int.floor_le (y j)), by linarith [Int.lt_floor_add_one (y j)]⟩
  rw [T.cover_cellClosed, Set.mem_iUnion] at hy_cube
  obtain ⟨K, hK⟩ := hy_cube; exact ⟨(K, z), hK⟩

private lemma glued_patch_eq_of_facetJump_eq_zero (v : BrokenPoly T kind k)
    (hjump : ∀ (K : T.Cell) (i : T.facetIdx K), ∀ x ∈ T.facet K i, facetJump v K i x = 0)
    (y : E3) {K₁ K₂ : T.Cell} {z₁ z₂ : Fin 3 → ℤ}
    (h₁ : y - intShiftE3 z₁ ∈ T.cellClosed K₁)
    (h₂ : y - intShiftE3 z₂ ∈ T.cellClosed K₂) :
    (v.cellPoly K₁ : E3 → ℝ) (y - intShiftE3 z₁) =
      (v.cellPoly K₂ : E3 → ℝ) (y - intShiftE3 z₂) := by
  rw [T.cellClosed_def] at h₁ h₂
  have hrel : ∀ p₁ p₂ : T.Cell × (Fin 3 → ℤ),
      Relation.ReflTransGen (fun a b : T.Cell × (Fin 3 → ℤ) ↦
        ∃ i : T.facetIdx a.1,
          y - intShiftE3 a.2 ∈ TauCeti.polyhedronFacet (T.normal a.1) (T.threshold a.1) i ∧
          b = ((T.partner a.1 i).1, a.2 - T.shift a.1 i)) p₁ p₂ →
      (v.cellPoly p₁.1 : E3 → ℝ) (y - intShiftE3 p₁.2) =
        (v.cellPoly p₂.1 : E3 → ℝ) (y - intShiftE3 p₂.2) := by
    intro p₁ p₂ hp
    induction hp using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | @head a b hstep _ hrec =>
      obtain ⟨i, hxi, hpair⟩ := hstep
      have hj := hjump a.1 i (y - intShiftE3 a.2) (by rw [T.facet_def]; exact hxi)
      rw [facetJump_def, sub_eq_zero, tracePlus_def, traceMinus_def] at hj
      have hshift_eq : y - intShiftE3 b.2 =
          (y - intShiftE3 a.2) + intShiftE3 (T.shift a.1 i) := by
        rw [congrArg Prod.snd hpair, intShiftE3_sub]; abel
      rw [← hrec, congrArg Prod.fst hpair, hshift_eq, hj]
  exact hrel (K₁, z₁) (K₂, z₂) (T.star_connected y h₁ h₂)

private lemma locallyFinite_shifted_cellClosed (T : PeriodicPolyhedralPartition) :
    LocallyFinite (fun p : T.Cell × (Fin 3 → ℤ) ↦
      {y : E3 | y - intShiftE3 p.2 ∈ T.cellClosed p.1}) := by
  intro y₀
  refine ⟨Metric.ball y₀ 1, Metric.ball_mem_nhds y₀ zero_lt_one, ?_⟩
  let box : Finset (Fin 3 → ℤ) :=
    Fintype.piFinset fun j : Fin 3 ↦ Finset.Icc (⌊y₀ j⌋ - 2) (⌊y₀ j⌋ + 2)
  have hsub : {p : T.Cell × (Fin 3 → ℤ) |
      ({y : E3 | y - intShiftE3 p.2 ∈ T.cellClosed p.1} ∩ Metric.ball y₀ 1).Nonempty} ⊆
      ↑((Finset.univ : Finset T.Cell) ×ˢ box) := by
    rintro ⟨K, z⟩ ⟨y, hyS, hyB⟩
    rw [Finset.mem_coe, Finset.mem_product]
    refine ⟨Finset.mem_univ K, Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_Icc.mpr ?_⟩
    have hyj := mem_unitCubeClosed_iff.mp (T.cellClosed_subset_unitCubeClosed K hyS) j
    simp only [PiLp.sub_apply, intShiftE3_apply] at hyj
    have hdist : |y j - y₀ j| < 1 := by
      have hle : ‖(y - y₀) j‖ ≤ ‖y - y₀‖ := PiLp.norm_apply_le (y - y₀) j
      have hball : ‖y - y₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hyB
      simpa [Real.norm_eq_abs] using hle.trans_lt hball
    rw [abs_sub_lt_iff] at hdist
    have hfl_le : (⌊y₀ j⌋ : ℝ) ≤ y₀ j := Int.floor_le (y₀ j)
    have hlt_fl : y₀ j < (⌊y₀ j⌋ : ℝ) + 1 := Int.lt_floor_add_one (y₀ j)
    have hlow : ((⌊y₀ j⌋ - 2 : ℤ) : ℝ) < (z j : ℝ) := by push_cast; linarith
    have hhigh : (z j : ℝ) < ((⌊y₀ j⌋ + 2 : ℤ) : ℝ) := by push_cast; linarith
    exact ⟨(Int.cast_lt.mp hlow).le, (Int.cast_lt.mp hhigh).le⟩
  exact ((Finset.univ : Finset T.Cell) ×ˢ box).finite_toSet.subset hsub

private lemma continuous_glued_of_facetJump_eq_zero (v : BrokenPoly T kind k)
    (hjump : ∀ (K : T.Cell) (i : T.facetIdx K), ∀ x ∈ T.facet K i, facetJump v K i x = 0) :
    ∃ f : C(T3, ℝ), ∀ K : T.Cell, ∀ x ∈ T.cellClosed K,
      (v.cellPoly K : E3 → ℝ) x = f (toUnitAddTorus x) := by
  let chooseP : E3 → T.Cell × (Fin 3 → ℤ) :=
    fun y ↦ Classical.choose (exists_shifted_cellClosed T y)
  have hchooseP (y : E3) : y - intShiftE3 (chooseP y).2 ∈ T.cellClosed (chooseP y).1 :=
    Classical.choose_spec (exists_shifted_cellClosed T y)
  let g : E3 → ℝ := fun y ↦ (v.cellPoly (chooseP y).1 : E3 → ℝ) (y - intShiftE3 (chooseP y).2)
  have hg_patch (y : E3) {K : T.Cell} {z : Fin 3 → ℤ} (hy : y - intShiftE3 z ∈ T.cellClosed K) :
      g y = (v.cellPoly K : E3 → ℝ) (y - intShiftE3 z) :=
    glued_patch_eq_of_facetJump_eq_zero v hjump y (hchooseP y) hy
  have hg_cont : Continuous g := by
    refine (locallyFinite_shifted_cellClosed T).continuous ?_ ?_ ?_
    · rw [Set.iUnion_eq_univ_iff]; exact fun y ↦ ⟨chooseP y, hchooseP y⟩
    · exact fun p ↦ (T.isClosed_cellClosed p.1).preimage (continuous_id.sub continuous_const)
    · intro p
      have hp : Continuous (fun y : E3 ↦ (v.cellPoly p.1 : E3 → ℝ) (y - intShiftE3 p.2)) :=
        (contDiff_of_mem_localPolySpace (v.cellPoly p.1).2).continuous.comp
          (continuous_id.sub continuous_const)
      exact hp.continuousOn.congr fun y hy ↦ hg_patch y hy
  have hg_per : ∀ y₁ y₂ : E3, toUnitAddTorus y₁ = toUnitAddTorus y₂ → g y₁ = g y₂ := by
    intro y₁ y₂ htor
    have hdiff : ∀ j : Fin 3, ∃ zj : ℤ, y₂ j - y₁ j = zj := by
      intro j
      have hj : ((y₂ j - y₁ j : ℝ) : UnitAddCircle) = 0 := by
        have hq := congrArg (fun t : T3 ↦ t j) htor
        simp only [MeasureTheory.toUnitAddTorus_apply] at hq
        simpa using (sub_eq_zero.mpr hq.symm)
      rw [QuotientAddGroup.eq_zero_iff] at hj
      rcases hj with ⟨zj, hzj⟩
      exact ⟨zj, by simpa [zsmul_eq_mul] using hzj.symm⟩
    choose z hz using hdiff
    have hy₂ : y₂ = y₁ + intShiftE3 z := by
      ext j; simp only [PiLp.add_apply, intShiftE3_apply]; linarith [hz j]
    have heq_arg : y₂ - intShiftE3 ((chooseP y₁).2 + z) = y₁ - intShiftE3 (chooseP y₁).2 := by
      rw [hy₂, intShiftE3_add]; abel
    have hmem₂ : y₂ - intShiftE3 ((chooseP y₁).2 + z) ∈ T.cellClosed (chooseP y₁).1 :=
      heq_arg ▸ hchooseP y₁
    exact (heq_arg ▸ hg_patch y₂ hmem₂).symm
  let q : C(E3, T3) := ⟨toUnitAddTorus (d := 3), isQuotientMap_toUnitAddTorus.continuous⟩
  let hq : Topology.IsQuotientMap q := isQuotientMap_toUnitAddTorus
  let G : C(E3, ℝ) := ⟨g, hg_cont⟩
  let f : C(T3, ℝ) := hq.lift G hg_per
  refine ⟨f, fun K x hx ↦ ?_⟩
  have hlift : f (toUnitAddTorus x) = g x :=
    DFunLike.congr_fun (hq.lift_comp G hg_per) x
  have hgx := hg_patch x (by simpa using hx : x - intShiftE3 (0 : Fin 3 → ℤ) ∈ T.cellClosed K)
  simp only [intShiftE3_zero, sub_zero] at hgx
  rw [hlift, hgx]

/-- A broken polynomial descends to a continuous periodic function on `T3` if and only if all
its facet jumps vanish pointwise on every mesh facet. -/
theorem isContinuousPeriodic_iff_facetJump_eq_zero (v : BrokenPoly T kind k) :
    IsContinuousPeriodic v ↔
      ∀ (K : T.Cell) (i : T.facetIdx K), ∀ x ∈ T.facet K i, facetJump v K i x = 0 := by
  constructor
  · rintro ⟨f, hf⟩ K i x hx
    have hxK : x ∈ T.cellClosed K := T.facet_subset_cellClosed K i hx
    have hxp : x + intShiftE3 (T.shift K i) ∈ T.cellClosed (T.partner K i).1 :=
      T.facet_subset_cellClosed _ _ (T.facet_partner_mapsTo' K i hx)
    rw [facetJump_def, tracePlus_def, traceMinus_def, hf _ _ hxp, hf K x hxK,
      toUnitAddTorus_add_intShiftE3, sub_self]
  · exact continuous_glued_of_facetJump_eq_zero v

/-- A broken polynomial is continuous and periodic if and only if the $L^2(\Gamma)$ facet jump
integral vanishes on every mesh facet. -/
theorem isContinuousPeriodic_iff_setIntegral_facetJump_sq_eq_zero (v : BrokenPoly T kind k) :
    IsContinuousPeriodic v ↔
      ∀ (K : T.Cell) (i : T.facetIdx K),
        ∫ x in T.facet K i, (facetJump v K i x) ^ 2 ∂μHE[2] = 0 := by
  rw [isContinuousPeriodic_iff_facetJump_eq_zero]
  constructor
  · intro hjump K i
    rw [← (integral_zero E3 ℝ : ∫ _ in T.facet K i, (0 : ℝ) ∂μHE[2] = 0)]
    exact setIntegral_congr_fun (T.measurableSet_facet K i) fun x hx ↦ by simp [hjump K i x hx]
  · intro hint K i
    exact T.facet_eqOn_zero_of_setIntegral_sq_eq_zero K i (continuous_facetJump v K i) (hint K i)

/-- Every continuous periodic piecewise constant ($k = 0$) polynomial is globally constant. -/
theorem exists_eq_const_of_isContinuousPeriodic_zero (v : BrokenPoly T kind 0)
    (hv : IsContinuousPeriodic v) :
    ∃ c : ℝ, ∀ (K : T.Cell) (x : E3), (v.cellPoly K : E3 → ℝ) x = c := by
  choose c hc using fun K : T.Cell ↦ exists_eq_const_of_mem_localPolySpace_zero (v.cellPoly K).2
  have hc_eval (K : T.Cell) (x : E3) : (v.cellPoly K : E3 → ℝ) x = c K := by rw [hc K]
  have hjump := (isContinuousPeriodic_iff_facetJump_eq_zero v).mp hv
  have hadj : ∀ {A B : T.Cell}, (∃ i : T.facetIdx A, (T.partner A i).1 = B) → c A = c B := by
    rintro A B ⟨i, hi⟩
    obtain ⟨x, hxO⟩ := T.openFacet_nonempty' A i
    rw [PeriodicPolyhedralPartition.openFacet_def,
      TauCeti.openPolyhedronFacet_eq_of_nonempty (T.cellOpen_nonempty A)] at hxO
    have hxF : x ∈ T.facet A i := by
      rw [T.facet_eq_closed_inter A i, Set.mem_inter_iff, T.mem_cellClosed_iff,
        TauCeti.mem_polyhedronHyperplane_iff]
      refine ⟨fun j ↦ ?_, hxO.1⟩
      by_cases hji : j = i
      · subst hji; exact hxO.1.le
      · exact (hxO.2 j hji).le
    have h0 := hjump A i x hxF
    rw [facetJump_def, sub_eq_zero, tracePlus_def, traceMinus_def, hi, hc_eval, hc_eval] at h0
    exact h0.symm
  obtain ⟨K₀⟩ := T.cellNonempty
  refine ⟨c K₀, fun K x ↦ ?_⟩
  rw [hc_eval K x]
  suffices h : c K₀ = c K from h.symm
  induction (T.cell_connected K₀ K) using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | @head A B hstep _ hrec => exact (hadj hstep).trans hrec

/-- Continuous periodic function on `T3` glued from `v ∈ continuousPeriodicSubmodule T kind k`. -/
def evalContinuous (v : continuousPeriodicSubmodule T kind k) : C(T3, ℝ) :=
  Classical.choose (mem_continuousPeriodicSubmodule_iff.mp v.2)

/-- On every closed cell `T.cellClosed K`, `evalContinuous v ∘ toUnitAddTorus` agrees pointwise
with `v.1.cellPoly K`. -/
theorem evalContinuous_toUnitAddTorus_eq_cellPoly (v : continuousPeriodicSubmodule T kind k)
    {K : T.Cell} {x : E3} (hx : x ∈ T.cellClosed K) :
    evalContinuous v (toUnitAddTorus x) = (v.1.cellPoly K : E3 → ℝ) x :=
  (Classical.choose_spec (mem_continuousPeriodicSubmodule_iff.mp v.2) K x hx).symm

/-- On each open cell `T.cellOpen K`, `evalBroken v.1` agrees pointwise with
`evalContinuous v ∘ toUnitAddTorus`. -/
theorem evalBroken_eq_evalContinuous_on_cellOpen (v : continuousPeriodicSubmodule T kind k)
    (K : T.Cell) {x : E3} (hx : x ∈ T.cellOpen K) :
    evalBroken v.1 x = evalContinuous v (toUnitAddTorus x) := by
  rw [evalBroken_eq_on_cellOpen v.1 K hx,
    evalContinuous_toUnitAddTorus_eq_cellPoly v (T.closure_cellOpen_eq K ▸ subset_closure hx)]

/-- On the open cube `(0, 1)^3`, `evalBroken v.1` agrees Lebesgue-a.e. with
`evalContinuous v ∘ toUnitAddTorus`. -/
theorem evalBroken_ae_eq_evalContinuous (v : continuousPeriodicSubmodule T kind k) :
    evalBroken v.1 =ᵐ[volume.restrict unitCubeOpen]
      fun x ↦ evalContinuous v (toUnitAddTorus x) := by
  have hnull : (volume.restrict unitCubeOpen) (unitCubeOpen \ ⋃ K : T.Cell, T.cellOpen K) = 0 := by
    rw [Measure.restrict_apply' isOpen_unitCubeOpen.measurableSet]
    exact measure_mono_null Set.inter_subset_left T.volume_unitCubeOpen_sdiff_iUnion_cellOpen
  have hae_not_diff : ∀ᵐ x ∂(volume.restrict unitCubeOpen),
      x ∉ unitCubeOpen \ ⋃ K : T.Cell, T.cellOpen K :=
    compl_mem_ae_iff.mpr (by simpa using hnull)
  filter_upwards [ae_restrict_mem isOpen_unitCubeOpen.measurableSet, hae_not_diff] with x hxU hxn
  have hmem : x ∈ ⋃ K : T.Cell, T.cellOpen K := by by_contra hnot; exact hxn ⟨hxU, hnot⟩
  obtain ⟨K, hxK⟩ := Set.mem_iUnion.mp hmem
  exact evalBroken_eq_evalContinuous_on_cellOpen v K hxK

private lemma exists_cellClosed_toUnitAddTorus_eq (T : PeriodicPolyhedralPartition) (y : T3) :
    ∃ K : T.Cell, ∃ x ∈ T.cellClosed K, toUnitAddTorus x = y := by
  obtain ⟨x₀, rfl⟩ := isQuotientMap_toUnitAddTorus.surjective y
  obtain ⟨⟨K, z⟩, hz⟩ := exists_shifted_cellClosed T x₀
  exact ⟨K, x₀ - intShiftE3 z, hz,
    by rw [sub_eq_add_neg, ← intShiftE3_neg, toUnitAddTorus_add_intShiftE3]⟩

/-- `evalContinuous` preserves zero. -/
theorem evalContinuous_zero :
    evalContinuous (0 : continuousPeriodicSubmodule T kind k) = 0 := by
  ext y
  obtain ⟨K, x, hx, rfl⟩ := exists_cellClosed_toUnitAddTorus_eq T y
  simp [evalContinuous_toUnitAddTorus_eq_cellPoly _ hx]

/-- `evalContinuous` preserves addition. -/
theorem evalContinuous_add (u v : continuousPeriodicSubmodule T kind k) :
    evalContinuous (u + v) = evalContinuous u + evalContinuous v := by
  ext y
  obtain ⟨K, x, hx, rfl⟩ := exists_cellClosed_toUnitAddTorus_eq T y
  simp [evalContinuous_toUnitAddTorus_eq_cellPoly _ hx]

/-- `evalContinuous` preserves scalar multiplication. -/
theorem evalContinuous_smul (c : ℝ) (v : continuousPeriodicSubmodule T kind k) :
    evalContinuous (c • v) = c • evalContinuous v := by
  ext y
  obtain ⟨K, x, hx, rfl⟩ := exists_cellClosed_toUnitAddTorus_eq T y
  simp [evalContinuous_toUnitAddTorus_eq_cellPoly _ hx]

/-- `evalContinuous` is injective on `continuousPeriodicSubmodule T kind k`. -/
theorem evalContinuous_injective :
    Function.Injective (evalContinuous (T := T) (kind := kind) (k := k)) := by
  intro u v huv
  ext K x
  have heq :
      ∀ y ∈ T.cellOpen K, (u.1.cellPoly K : E3 → ℝ) y - (v.1.cellPoly K : E3 → ℝ) y = 0 := by
    intro y hy
    have hyc : y ∈ T.cellClosed K := T.closure_cellOpen_eq K ▸ subset_closure hy
    have h1 := evalContinuous_toUnitAddTorus_eq_cellPoly u hyc
    have h2 := evalContinuous_toUnitAddTorus_eq_cellPoly v hyc
    rw [huv] at h1; linarith
  have hzero := eq_zero_of_eqOn_open_of_mem_localPolySpace
    (Submodule.sub_mem _ (u.1.cellPoly K).2 (v.1.cellPoly K).2)
    (T.isOpen_cellOpen K) (T.cellOpen_nonempty' K) heq
  exact sub_eq_zero.mp (congrFun hzero x)

end ContinuousGluing

end Papers.arxiv_2404_10159
