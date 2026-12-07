module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. L. Salcedo, "Reduction of unitary
   operators, quantum graphs and quantum channels", arXiv:2407.19536 (v2),
   https://arxiv.org/abs/2407.19536v2, DOI: https://doi.org/10.1088/1751-8121/ada2c8. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_19536.Defs
public import Papers.arxiv_2407_19536.UnitaryProperties
public import PaperLib.Analysis.MetricGraph.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Application to Quantum Graphs

This module formalizes Section 3 (`sec:3`, lines 1595-1723) of the paper: metric-graph degree
counting, the Berkolaiko-Kuchment vertex scattering matrix `(ik B + A)⁻¹ (ik B - A)` and its
invertibility and unitarity, the general quantum graph scattering operator obtained by reducing
vertex star scattering matrices along internal bounded edges, Helmholtz wavefunction continuity,
and the extension to disconnected graphs and compact components.

## Main declarations

* `Papers.arxiv_2407_19536.metricGraph_card_ray_add_two_mul_bEdge` — graph degree identity
  `L + 2 |E_i| = ∑ v, d_v`.
* `Papers.arxiv_2407_19536.fromCols_rank_eq_card_tfae` — equivalence between full row rank of
  `(A, B)`, trivial joint adjoint kernel, positive definiteness, and invertibility of `A Aᴴ + B Bᴴ`.
* `Papers.arxiv_2407_19536.isUnit_starScatteringDenom`,
  `Papers.arxiv_2407_19536.starScatteringMatrix_mem_unitaryGroup`,
  `Papers.arxiv_2407_19536.starScattering_bc_iff` — invertibility, unitarity, and boundary
  condition characterization of `(ik B + A)⁻¹ (ik B - A)`.
* `Papers.arxiv_2407_19536.graphScattering`,
  `Papers.arxiv_2407_19536.graphScattering_eq_iff_exists_helmholtz` — unitary quantum-graph
  scattering operator and Helmholtz edge/vertex wavefunction characterization.
* `Papers.arxiv_2407_19536.compactMetricGraph_finrank_ray_eq_zero`,
  `Papers.arxiv_2407_19536.disjointUnionMetricGraph`,
  `Papers.arxiv_2407_19536.graphScattering_disjointUnion` — compact components and orthogonal
  direct-sum scattering for disconnected quantum graphs.

## Source correspondence

* `paper.v2.tex` Section 3 (`sec:3`, lines 1595-1723): boundary condition `(3.2)` (`eq:2.2`,
  line 1659), degree identity (line 1683), general quantum-graph scattering (lines 1679-1697),
  star-graph scattering matrix (lines 1699-1716), and disconnected graphs / compact components
  (lines 1718-1722), `arXiv:2407.19536v2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_19536

open Matrix
open scoped ComplexOrder InnerProductSpace

/-- Scoped finite typeclass instance for incident half-edges of a finite metric graph. -/
noncomputable scoped instance instFintypeIncidHalfEdge {V BEdge Ray : Type*} [Finite BEdge]
    [Finite Ray] (G : MetricGraph V BEdge Ray) (v : V) : Fintype (G.IncidHalfEdge v) :=
  Fintype.ofFinite _

/-- Scoped decidable equality for incident half-edges of a metric graph. -/
noncomputable scoped instance instDecidableEqIncidHalfEdge {V BEdge Ray : Type*}
    (G : MetricGraph V BEdge Ray) (v : V) : DecidableEq (G.IncidHalfEdge v) :=
  Classical.decEq _

open scoped Papers.arxiv_2407_19536

section GraphDegreeIdentity

private lemma sum_filter_eq_card {α V : Type*} [Fintype α] [Fintype V] [DecidableEq V]
    (g : α → V) : ∑ v : V, (Finset.univ.filter fun a : α ↦ g a = v).card = Fintype.card α := by
  simpa [Fintype.card_subtype] using
    Finset.sum_card_fiberwise_eq_card_filter (s := Finset.univ) (t := Finset.univ) (g := g)

/-- Metric-graph degree identity `|Ray| + 2 |BEdge| = ∑ v, deg(v)`. -/
theorem metricGraph_card_ray_add_two_mul_bEdge {V BEdge Ray : Type*} [Fintype V]
    [Fintype BEdge] [Fintype Ray] (G : MetricGraph V BEdge Ray) :
    Fintype.card Ray + 2 * Fintype.card BEdge = ∑ v : V, G.vertexDegree v := by
  classical
  simp only [G.vertexDegree_eq_card_filter_add, Finset.sum_add_distrib,
    sum_filter_eq_card G.src, sum_filter_eq_card G.tgt, sum_filter_eq_card G.rayOrigin]
  omega

/-- Half-edge degree balance `2 (|Ray| + |BEdge|) = (∑ v, deg(v)) + |Ray|`. -/
theorem metricGraph_halfEdge_balance {V BEdge Ray : Type*} [Fintype V] [Fintype BEdge]
    [Fintype Ray] (G : MetricGraph V BEdge Ray) :
    2 * (Fintype.card Ray + Fintype.card BEdge) =
      (∑ v : V, G.vertexDegree v) + Fintype.card Ray := by
  have h := metricGraph_card_ray_add_two_mul_bEdge G; omega

end GraphDegreeIdentity

section StarGraphScattering

section RankEquivalences

variable {ι : Type*}

private theorem dotProduct_star_self_re (w : ι → ℂ) [Fintype ι] :
    (star w ⬝ᵥ w).re = ∑ i : ι, ‖w i‖ ^ 2 := by
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, RCLike.star_def,
    ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

private theorem dotProduct_star_self_im (w : ι → ℂ) [Fintype ι] : (star w ⬝ᵥ w).im = 0 := by
  simp only [dotProduct, Complex.im_sum, Pi.star_apply, RCLike.star_def,
    ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_im, Finset.sum_const_zero]

private theorem dotProduct_star_self_nonneg (w : ι → ℂ) [Fintype ι] : 0 ≤ star w ⬝ᵥ w :=
  Complex.nonneg_iff.mpr
    ⟨by rw [dotProduct_star_self_re]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _,
      (dotProduct_star_self_im w).symm⟩

private theorem dotProduct_star_self_eq_zero_iff (w : ι → ℂ) [Fintype ι] :
    star w ⬝ᵥ w = 0 ↔ w = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by simp [h]⟩
  have hre := congrArg Complex.re h
  rw [dotProduct_star_self_re, Complex.zero_re,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hre
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hre i (Finset.mem_univ i)))

private theorem conjTranspose_fromCols_mulVec_eq_zero_iff [Fintype ι] (A B : Matrix ι ι ℂ)
    (v : ι → ℂ) : (Matrix.fromCols A B)ᴴ *ᵥ v = 0 ↔ Aᴴ *ᵥ v = 0 ∧ Bᴴ *ᵥ v = 0 := by
  rw [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose]
  refine ⟨fun h ↦ ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩, fun ⟨hA, hB⟩ ↦ funext fun
    | .inl i => by simpa [mulVec, dotProduct] using congrFun hA i
    | .inr i => by simpa [mulVec, dotProduct] using congrFun hB i⟩
  · simpa [mulVec, dotProduct] using congrFun h (.inl i)
  · simpa [mulVec, dotProduct] using congrFun h (.inr i)

/-- Equivalences for the full row-rank condition `rank (A, B) = |ι|` of vertex boundary
conditions. -/
theorem fromCols_rank_eq_card_tfae [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ) : List.TFAE
    [ (Matrix.fromCols A B).rank = Fintype.card ι,
      ∀ v : ι → ℂ, Aᴴ *ᵥ v = 0 → Bᴴ *ᵥ v = 0 → v = 0,
      (A * Aᴴ + B * Bᴴ).PosDef,
      IsUnit (A * Aᴴ + B * Bᴴ) ] := by
  tfae_have 1 ↔ 2 := by
    rw [← Matrix.rank_conjTranspose_of_field (Matrix.fromCols A B),
      Matrix.rank_eq_card_iff_mulVec_injective]
    refine ⟨fun hinj v hA hB ↦ hinj ?_, fun hker u v huv ↦ sub_eq_zero.mp ?_⟩
    · rw [Matrix.mulVec_zero]; exact (conjTranspose_fromCols_mulVec_eq_zero_iff A B v).mpr ⟨hA, hB⟩
    · have h0 : (Matrix.fromCols A B)ᴴ *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
      obtain ⟨hA, hB⟩ := (conjTranspose_fromCols_mulVec_eq_zero_iff A B (u - v)).mp h0
      exact hker (u - v) hA hB
  tfae_have 2 → 3 := fun hker ↦ by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ((Matrix.isHermitian_mul_conjTranspose_self A).add
        (Matrix.isHermitian_mul_conjTranspose_self B)) fun v hv ↦ ?_
    have hdot (M : Matrix ι ι ℂ) : star v ⬝ᵥ (M * Mᴴ) *ᵥ v = star (Mᴴ *ᵥ v) ⬝ᵥ (Mᴴ *ᵥ v) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec,
        Matrix.conjTranspose_conjTranspose]
    rw [Matrix.add_mulVec, dotProduct_add, hdot A, hdot B]
    have hnnA := dotProduct_star_self_nonneg (Aᴴ *ᵥ v)
    have hnnB := dotProduct_star_self_nonneg (Bᴴ *ᵥ v)
    refine lt_of_le_of_ne' (add_nonneg hnnA hnnB) fun hsum ↦ ?_
    have hre := congrArg Complex.re hsum; rw [Complex.add_re, Complex.zero_re] at hre
    have hreA : 0 ≤ (star (Aᴴ *ᵥ v) ⬝ᵥ (Aᴴ *ᵥ v)).re := (Complex.nonneg_iff.mp hnnA).1
    have hreB : 0 ≤ (star (Bᴴ *ᵥ v) ⬝ᵥ (Bᴴ *ᵥ v)).re := (Complex.nonneg_iff.mp hnnB).1
    exact hv (hker v ((dotProduct_star_self_eq_zero_iff _).mp (Complex.ext (by simp; linarith)
        (dotProduct_star_self_im _))) ((dotProduct_star_self_eq_zero_iff _).mp
        (Complex.ext (by simp; linarith) (dotProduct_star_self_im _))))
  tfae_have 3 ↔ 4 := ((Matrix.posSemidef_self_mul_conjTranspose A).add
    (Matrix.posSemidef_self_mul_conjTranspose B)).posDef_iff_isUnit
  tfae_have 4 → 2 := fun hunit v hA hB ↦ Matrix.mulVec_injective_of_isUnit hunit <| by
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hA, hB,
      Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero, Matrix.mulVec_zero]
  tfae_finish

theorem fromCols_rank_eq_card_iff_ker_adj [Fintype ι] (A B : Matrix ι ι ℂ) :
    (Matrix.fromCols A B).rank = Fintype.card ι ↔
      ∀ v : ι → ℂ, Aᴴ *ᵥ v = 0 → Bᴴ *ᵥ v = 0 → v = 0 := by
  classical exact (fromCols_rank_eq_card_tfae A B).out 1 2

theorem fromCols_rank_eq_card_iff_posDef [Fintype ι] (A B : Matrix ι ι ℂ) :
    (Matrix.fromCols A B).rank = Fintype.card ι ↔ (A * Aᴴ + B * Bᴴ).PosDef := by
  classical exact (fromCols_rank_eq_card_tfae A B).out 1 3

theorem fromCols_rank_eq_card_iff_isUnit_add [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ) :
    (Matrix.fromCols A B).rank = Fintype.card ι ↔ IsUnit (A * Aᴴ + B * Bᴴ) :=
  (fromCols_rank_eq_card_tfae A B).out 1 4

end RankEquivalences

section StarScattering

variable {ι : Type*} [Fintype ι]

private lemma starScattering_linear_mul_conjTranspose {A B : Matrix ι ι ℂ}
    (hherm : (A * Bᴴ).IsHermitian) (k : ℝ) (s : ℂ) (hs : s = 1 ∨ s = -1) :
    ((Complex.I * (k : ℂ)) • B + s • A) * ((Complex.I * (k : ℂ)) • B + s • A)ᴴ =
      ((k ^ 2 : ℝ) : ℂ) • (B * Bᴴ) + A * Aᴴ := by
  have hBA : B * Aᴴ = A * Bᴴ := by
    simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using hherm.eq
  have hst : star (Complex.I * (k : ℂ)) = -(Complex.I * (k : ℂ)) := by simp [mul_comm]
  have hmul : (Complex.I * (k : ℂ)) * (-(Complex.I * (k : ℂ))) = ((k ^ 2 : ℝ) : ℂ) := by
    rw [show (Complex.I * (k : ℂ)) * (-(Complex.I * (k : ℂ))) =
        -((Complex.I * Complex.I) * ((k : ℂ) * (k : ℂ))) by ring]; simp [Complex.I_mul_I, sq]
  have hs1 : star s = s ∧ s * s = 1 := by rcases hs with rfl | rfl <;> simp
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, hst, hs1.1,
    Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, smul_smul, smul_smul, smul_smul, hmul, hs1.2, one_smul, hBA,
    show Complex.I * (k : ℂ) * s = s * (Complex.I * (k : ℂ)) by ring,
    show s * -(Complex.I * (k : ℂ)) = -(s * (Complex.I * (k : ℂ))) by ring, neg_smul, add_assoc]
  simp

private lemma starScatteringDenom_mul_conjTranspose {A B : Matrix ι ι ℂ}
    (hherm : (A * Bᴴ).IsHermitian) (k : ℝ) :
    ((Complex.I * (k : ℂ)) • B + A) * ((Complex.I * (k : ℂ)) • B + A)ᴴ =
      ((k ^ 2 : ℝ) : ℂ) • (B * Bᴴ) + A * Aᴴ := by
  simpa using starScattering_linear_mul_conjTranspose hherm k 1 (.inl rfl)

private lemma starScatteringNum_mul_conjTranspose {A B : Matrix ι ι ℂ}
    (hherm : (A * Bᴴ).IsHermitian) (k : ℝ) :
    ((Complex.I * (k : ℂ)) • B - A) * ((Complex.I * (k : ℂ)) • B - A)ᴴ =
      ((k ^ 2 : ℝ) : ℂ) • (B * Bᴴ) + A * Aᴴ := by
  simpa [sub_eq_add_neg, neg_smul] using
    starScattering_linear_mul_conjTranspose hherm k (-1) (.inr rfl)

private lemma starScatteringDenom_mul_conjTranspose_eq_num {A B : Matrix ι ι ℂ}
    (hherm : (A * Bᴴ).IsHermitian) (k : ℝ) :
    ((Complex.I * (k : ℂ)) • B + A) * ((Complex.I * (k : ℂ)) • B + A)ᴴ =
      ((Complex.I * (k : ℂ)) • B - A) * ((Complex.I * (k : ℂ)) • B - A)ᴴ :=
  (starScatteringDenom_mul_conjTranspose hherm k).trans
    (starScatteringNum_mul_conjTranspose hherm k).symm

variable [DecidableEq ι]

/-- Invertibility of `ik B + A` for `k > 0` under self-adjoint vertex boundary conditions. -/
theorem isUnit_starScatteringDenom {A B : Matrix ι ι ℂ}
    (hrank : (Matrix.fromCols A B).rank = Fintype.card ι) (hherm : (A * Bᴴ).IsHermitian)
    {k : ℝ} (hk : 0 < k) : IsUnit ((Complex.I * (k : ℂ)) • B + A) := by
  let M := (Complex.I * (k : ℂ)) • B + A
  have hMMH : M * Mᴴ = ((k : ℂ) • B) * ((k : ℂ) • B)ᴴ + A * Aᴴ := by
    rw [show M * Mᴴ = ((k ^ 2 : ℝ) : ℂ) • (B * Bᴴ) + A * Aᴴ from
        starScatteringDenom_mul_conjTranspose hherm k,
      Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; simp [sq]
  have hrank_scaled : (Matrix.fromCols A ((k : ℂ) • B)).rank = Fintype.card ι := by
    rw [fromCols_rank_eq_card_iff_ker_adj]; intro v hAv hBv
    rw [Matrix.conjTranspose_smul, Matrix.smul_mulVec] at hBv
    exact (fromCols_rank_eq_card_iff_ker_adj A B).mp hrank v hAv
      ((smul_eq_zero_iff_right (by simp [hk.ne'])).mp hBv)
  have hup := ((fromCols_rank_eq_card_iff_posDef A ((k : ℂ) • B)).mp hrank_scaled).isUnit
  rw [add_comm, ← hMMH, Matrix.isUnit_iff_isUnit_det] at hup
  rw [Matrix.isUnit_iff_isUnit_det]; rw [Matrix.det_mul] at hup; exact isUnit_of_mul_isUnit_left hup

/-- The star-graph scattering matrix `S = (ik B + A)⁻¹ (ik B - A)`. -/
noncomputable def starScatteringMatrix (A B : Matrix ι ι ℂ) (k : ℝ) : Matrix ι ι ℂ :=
  ((Complex.I * (k : ℂ)) • B + A)⁻¹ * ((Complex.I * (k : ℂ)) • B - A)

theorem starScatteringMatrix_def (A B : Matrix ι ι ℂ) (k : ℝ) :
    starScatteringMatrix A B k =
      ((Complex.I * (k : ℂ)) • B + A)⁻¹ * ((Complex.I * (k : ℂ)) • B - A) := by rfl

/-- Unitarity of the star-graph scattering matrix `(ik B + A)⁻¹ (ik B - A)`. -/
theorem starScatteringMatrix_mem_unitaryGroup {A B : Matrix ι ι ℂ}
    (hrank : (Matrix.fromCols A B).rank = Fintype.card ι) (hherm : (A * Bᴴ).IsHermitian)
    {k : ℝ} (hk : 0 < k) : starScatteringMatrix A B k ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, starScatteringMatrix_def]
  let M := (Complex.I * (k : ℂ)) • B + A; let N := (Complex.I * (k : ℂ)) • B - A
  have hM_det : IsUnit M.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_starScatteringDenom hrank hherm hk)
  have hMH_det : IsUnit Mᴴ.det := by rw [Matrix.det_conjTranspose]; exact hM_det.map (starRingEnd ℂ)
  calc (M⁻¹ * N) * (M⁻¹ * N)ᴴ = M⁻¹ * (N * Nᴴ) * Mᴴ⁻¹ := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv]; simp only [mul_assoc]
    _ = M⁻¹ * (M * Mᴴ) * Mᴴ⁻¹ := by rw [starScatteringDenom_mul_conjTranspose_eq_num hherm k]
    _ = (M⁻¹ * M) * (Mᴴ * Mᴴ⁻¹) := by simp only [mul_assoc]
    _ = 1 := by rw [Matrix.nonsing_inv_mul _ hM_det, Matrix.mul_nonsing_inv _ hMH_det, one_mul]

/-- Bundled unitary matrix `starScatteringMatrix A B k` in `Matrix.unitaryGroup ι ℂ`. -/
noncomputable def starScatteringUnitary {A B : Matrix ι ι ℂ}
    (hrank : (Matrix.fromCols A B).rank = Fintype.card ι) (hherm : (A * Bᴴ).IsHermitian)
    {k : ℝ} (hk : 0 < k) : Matrix.unitaryGroup ι ℂ :=
  ⟨starScatteringMatrix A B k, starScatteringMatrix_mem_unitaryGroup hrank hherm hk⟩

@[simp] theorem coe_starScatteringUnitary {A B : Matrix ι ι ℂ}
    (hrank : (Matrix.fromCols A B).rank = Fintype.card ι) (hherm : (A * Bᴴ).IsHermitian)
    {k : ℝ} (hk : 0 < k) :
    (starScatteringUnitary hrank hherm hk : Matrix ι ι ℂ) = starScatteringMatrix A B k := by rfl

/-- The star-graph scattering operator acting as a linear isometry equivalence on
`EuclideanSpace ℂ ι`. -/
noncomputable def starScatteringOp {A B : Matrix ι ι ℂ}
    (hrank : (Matrix.fromCols A B).rank = Fintype.card ι) (hherm : (A * Bᴴ).IsHermitian)
    {k : ℝ} (hk : 0 < k) : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
  Matrix.UnitaryGroup.toLinearIsometryEquiv (starScatteringUnitary hrank hherm hk)

theorem starScatteringOp_def {A B : Matrix ι ι ℂ}
    (hrank : (Matrix.fromCols A B).rank = Fintype.card ι) (hherm : (A * Bᴴ).IsHermitian)
    {k : ℝ} (hk : 0 < k) : starScatteringOp hrank hherm hk =
      Matrix.UnitaryGroup.toLinearIsometryEquiv (starScatteringUnitary hrank hherm hk) := by rfl

@[simp] theorem starScatteringOp_apply {A B : Matrix ι ι ℂ}
    (hrank : (Matrix.fromCols A B).rank = Fintype.card ι) (hherm : (A * Bᴴ).IsHermitian)
    {k : ℝ} (hk : 0 < k) (x : EuclideanSpace ℂ ι) :
    starScatteringOp hrank hherm hk x =
      WithLp.toLp 2 (starScatteringMatrix A B k *ᵥ x.ofLp) := by
  rw [starScatteringOp_def, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply,
    coe_starScatteringUnitary]

/-- Vertex boundary condition `A (a + b) + ik B (a - b) = 0` holds iff `a = S b`. -/
theorem starScattering_bc_iff {A B : Matrix ι ι ℂ}
    (hrank : (Matrix.fromCols A B).rank = Fintype.card ι) (hherm : (A * Bᴴ).IsHermitian)
    {k : ℝ} (hk : 0 < k) (a b : ι → ℂ) :
    A *ᵥ (a + b) + (Complex.I * (k : ℂ)) • (B *ᵥ (a - b)) = 0 ↔
      a = starScatteringMatrix A B k *ᵥ b := by
  let z := Complex.I * (k : ℂ); let M := z • B + A; let N := z • B - A
  have hM_det : IsUnit M.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_starScatteringDenom hrank hherm hk)
  have hcomb : A *ᵥ (a + b) + z • (B *ᵥ (a - b)) = M *ᵥ a - N *ᵥ b := by
    simp only [M, N, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.add_mulVec, Matrix.sub_mulVec,
      Matrix.smul_mulVec, smul_sub]; abel
  rw [hcomb, sub_eq_zero, starScatteringMatrix_def, ← Matrix.mulVec_mulVec]
  exact ⟨fun h ↦ by have h1 := congrArg (M⁻¹ *ᵥ ·) h; rwa [Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hM_det, Matrix.one_mulVec] at h1,
    fun h ↦ by rw [h, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM_det, Matrix.one_mulVec]⟩

/-- Euclidean-space version of `starScattering_bc_iff`. -/
theorem starScatteringOp_bc_iff {A B : Matrix ι ι ℂ}
    (hrank : (Matrix.fromCols A B).rank = Fintype.card ι) (hherm : (A * Bᴴ).IsHermitian)
    {k : ℝ} (hk : 0 < k) (a b : EuclideanSpace ℂ ι) :
    A *ᵥ (a.ofLp + b.ofLp) + (Complex.I * (k : ℂ)) • (B *ᵥ (a.ofLp - b.ofLp)) = 0 ↔
      a = starScatteringOp hrank hherm hk b := by
  rw [starScattering_bc_iff hrank hherm hk, starScatteringOp_apply]
  exact ⟨fun h ↦ PiLp.ext fun i ↦ congrFun h i,
    fun h ↦ funext fun i ↦ congrFun (congrArg WithLp.ofLp h) i⟩

/-- Reindexing vertex boundary condition matrices conjugates `starScatteringMatrix`. -/
theorem starScatteringMatrix_reindex {κ : Type*} [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    (A B : Matrix ι ι ℂ) (k : ℝ) :
    starScatteringMatrix (A.reindex e e) (B.reindex e e) k =
      (starScatteringMatrix A B k).reindex e e := by
  simp only [starScatteringMatrix_def]
  rw [show (Complex.I * (k : ℂ)) • B.reindex e e + A.reindex e e =
      ((Complex.I * (k : ℂ)) • B + A).reindex e e by ext i j; simp,
    show (Complex.I * (k : ℂ)) • B.reindex e e - A.reindex e e =
      ((Complex.I * (k : ℂ)) • B - A).reindex e e by ext i j; simp,
    Matrix.inv_reindex, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv]

end StarScattering

end StarGraphScattering

section GeneralGraphScattering

section HalfEdgeBasic

variable {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray)

/-- Canonical bijection splitting all oriented half-edges into external rays `Ray` and paired
bounded half-edges `BEdge × Bool` (`false` = outgoing from `src`, `true` = incoming to `tgt`). -/
def halfEdgeEquivSum : (Σ v : V, G.IncidHalfEdge v) ≃ Ray ⊕ (BEdge × Bool) where
  toFun
    | ⟨_, .ray r _⟩ => .inl r | ⟨_, .outEdge e _⟩ => .inr (e, false)
    | ⟨_, .inEdge e _⟩ => .inr (e, true)
  invFun
    | .inl r => ⟨G.rayOrigin r, .ray r rfl⟩ | .inr (e, false) => ⟨G.src e, .outEdge e rfl⟩
    | .inr (e, true) => ⟨G.tgt e, .inEdge e rfl⟩
  left_inv x := by
    rcases x with ⟨v, h⟩; cases h with
    | outEdge _ he => cases he; rfl | inEdge _ he => cases he; rfl | ray _ hr => cases hr; rfl
  right_inv s := by rcases s with _ | ⟨_, b⟩ <;> [rfl; cases b <;> rfl]

@[simp] theorem halfEdgeEquivSum_ray {v : V} (r : Ray) (hr : G.rayOrigin r = v) :
    halfEdgeEquivSum G ⟨v, .ray r hr⟩ = .inl r := by rfl

@[simp] theorem halfEdgeEquivSum_outEdge {v : V} (e : BEdge) (he : G.src e = v) :
    halfEdgeEquivSum G ⟨v, .outEdge e he⟩ = .inr (e, false) := by rfl

@[simp] theorem halfEdgeEquivSum_inEdge {v : V} (e : BEdge) (he : G.tgt e = v) :
    halfEdgeEquivSum G ⟨v, .inEdge e he⟩ = .inr (e, true) := by rfl

@[simp] theorem halfEdgeEquivSum_symm_inl (r : Ray) :
    (halfEdgeEquivSum G).symm (.inl r) = ⟨G.rayOrigin r, .ray r rfl⟩ := by rfl

@[simp] theorem halfEdgeEquivSum_symm_inr_false (e : BEdge) :
    (halfEdgeEquivSum G).symm (.inr (e, false)) = ⟨G.src e, .outEdge e rfl⟩ := by rfl

@[simp] theorem halfEdgeEquivSum_symm_inr_true (e : BEdge) :
    (halfEdgeEquivSum G).symm (.inr (e, true)) = ⟨G.tgt e, .inEdge e rfl⟩ := by rfl

/-- Total half-edge Hilbert space `L²(∑ v, IncidHalfEdge v)`. -/
abbrev HalfEdgeSpace : Type _ := EuclideanSpace ℂ (Σ v : V, G.IncidHalfEdge v)

/-- Internal-edge subspace `H₁ = F₁ ⊆ HalfEdgeSpace G`, consisting of vectors vanishing on all
unbounded rays. -/
def graphEdgeSubspace : Submodule ℂ (HalfEdgeSpace G) where
  carrier := {x : HalfEdgeSpace G | ∀ r : Ray, x ⟨G.rayOrigin r, .ray r rfl⟩ = 0}
  zero_mem' _ := rfl
  add_mem' hx hy r := by simp [hx r, hy r]
  smul_mem' c x hx r := by simp [hx r]

theorem mem_graphEdgeSubspace_iff (x : HalfEdgeSpace G) :
    x ∈ graphEdgeSubspace G ↔ ∀ r : Ray, x ⟨G.rayOrigin r, .ray r rfl⟩ = 0 := Iff.rfl

theorem mem_graphEdgeSubspace_iff_all (x : HalfEdgeSpace G) :
    x ∈ graphEdgeSubspace G ↔ ∀ (v : V) (r : Ray) (hr : G.rayOrigin r = v), x ⟨v, .ray r hr⟩ = 0 :=
  ⟨fun hx _ r hr ↦ by subst hr; exact hx r, fun hx r ↦ hx (G.rayOrigin r) r rfl⟩

end HalfEdgeBasic

section SubspacesAndScattering

variable {V BEdge Ray : Type*} [Fintype V] [Fintype BEdge] [Fintype Ray]

/-- Canonical linear isometry equivalence currying `HalfEdgeSpace G` into vertex fibers. -/
noncomputable def halfEdgeFiberCurry (G : MetricGraph V BEdge Ray) :
    HalfEdgeSpace G ≃ₗᵢ[ℂ] PiLp 2 (fun v : V ↦ EuclideanSpace ℂ (G.IncidHalfEdge v)) :=
  LinearIsometryEquiv.piLpCurry ℂ 2 (fun v : V ↦ fun _ : G.IncidHalfEdge v ↦ ℂ)

@[simp] theorem halfEdgeFiberCurry_apply (G : MetricGraph V BEdge Ray) (x : HalfEdgeSpace G)
    (v : V) (h : G.IncidHalfEdge v) : halfEdgeFiberCurry G x v h = x ⟨v, h⟩ := by rfl

@[simp] theorem halfEdgeFiberCurry_symm_apply (G : MetricGraph V BEdge Ray)
    (y : PiLp 2 (fun v : V ↦ EuclideanSpace ℂ (G.IncidHalfEdge v)))
    (p : Σ v : V, G.IncidHalfEdge v) : (halfEdgeFiberCurry G).symm y p = y p.1 p.2 := by rfl

/-- Total star-graph scattering operator acting vertex-wise across `HalfEdgeSpace G`. -/
noncomputable def starTotalScattering {G : MetricGraph V BEdge Ray}
    {A B : ∀ v : V, Matrix (G.IncidHalfEdge v) (G.IncidHalfEdge v) ℂ}
    (hrank : ∀ v, (Matrix.fromCols (A v) (B v)).rank = Fintype.card (G.IncidHalfEdge v))
    (hherm : ∀ v, (A v * (B v)ᴴ).IsHermitian) {k : ℝ} (hk : 0 < k) :
    HalfEdgeSpace G ≃ₗᵢ[ℂ] HalfEdgeSpace G :=
  (halfEdgeFiberCurry G).trans ((LinearIsometryEquiv.piLpCongrRight 2
    (fun v ↦ starScatteringOp (hrank v) (hherm v) hk)).trans (halfEdgeFiberCurry G).symm)

theorem starTotalScattering_def {G : MetricGraph V BEdge Ray}
    {A B : ∀ v : V, Matrix (G.IncidHalfEdge v) (G.IncidHalfEdge v) ℂ}
    (hrank : ∀ v, (Matrix.fromCols (A v) (B v)).rank = Fintype.card (G.IncidHalfEdge v))
    (hherm : ∀ v, (A v * (B v)ᴴ).IsHermitian) {k : ℝ} (hk : 0 < k) :
    starTotalScattering hrank hherm hk = (halfEdgeFiberCurry G).trans
      ((LinearIsometryEquiv.piLpCongrRight 2
        (fun v ↦ starScatteringOp (hrank v) (hherm v) hk)).trans (halfEdgeFiberCurry G).symm) := by
  rfl

@[simp] theorem starTotalScattering_apply {G : MetricGraph V BEdge Ray}
    {A B : ∀ v : V, Matrix (G.IncidHalfEdge v) (G.IncidHalfEdge v) ℂ}
    (hrank : ∀ v, (Matrix.fromCols (A v) (B v)).rank = Fintype.card (G.IncidHalfEdge v))
    (hherm : ∀ v, (A v * (B v)ᴴ).IsHermitian) {k : ℝ} (hk : 0 < k)
    (x : HalfEdgeSpace G) (v : V) (h : G.IncidHalfEdge v) :
    starTotalScattering hrank hherm hk x ⟨v, h⟩ =
      (starScatteringMatrix (A v) (B v) k *ᵥ fun h' ↦ x ⟨v, h'⟩) h := by
  rw [starTotalScattering_def, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    halfEdgeFiberCurry_symm_apply, LinearIsometryEquiv.piLpCongrRight_apply, WithLp.ofLp_toLp,
    starScatteringOp_apply]; rfl

omit [Fintype BEdge] [Fintype Ray] in
/-- Characterization of the orthogonal external-ray subspace `(graphEdgeSubspace G)ᗮ`. -/
theorem mem_graphEdgeSubspace_orthogonal_iff [Finite BEdge] [Finite Ray]
    (G : MetricGraph V BEdge Ray) (x : HalfEdgeSpace G) :
    x ∈ (graphEdgeSubspace G)ᗮ ↔
      ∀ (e : BEdge) (b : Bool), x ((halfEdgeEquivSum G).symm (.inr (e, b))) = 0 := by
  classical
  have : Fintype BEdge := Fintype.ofFinite _; have : Fintype Ray := Fintype.ofFinite _
  rw [Submodule.mem_orthogonal]; refine ⟨fun hx e b ↦ ?_, fun hx y hy ↦ ?_⟩
  · let y : HalfEdgeSpace G := EuclideanSpace.single ((halfEdgeEquivSum G).symm (.inr (e, b))) 1
    have hy : y ∈ graphEdgeSubspace G := fun r ↦ by
      simp only [y, EuclideanSpace.single, PiLp.single_apply]
      exact ite_eq_right_iff.mpr fun heq ↦ absurd (congrArg (halfEdgeEquivSum G) heq) (by simp)
    simpa [y, EuclideanSpace.inner_single_left] using hx y hy
  · rw [PiLp.inner_apply, ← Equiv.sum_comp (halfEdgeEquivSum G).symm, Fintype.sum_sum_type]
    simp only [RCLike.inner_apply, ← RCLike.star_def]
    rw [Finset.sum_eq_zero fun r _ ↦ by simp [hy r],
      Finset.sum_eq_zero fun ⟨e, b⟩ _ ↦ by simp [hx e b], add_zero]

section RayEdgeEquivs

variable (G : MetricGraph V BEdge Ray)

/-- Canonical linear isometry equivalence `EuclideanSpace ℂ Ray ≃ₗᵢ[ℂ] ↥(graphEdgeSubspace G)ᗮ`. -/
noncomputable def raySubspaceEquiv : EuclideanSpace ℂ Ray ≃ₗᵢ[ℂ] ↥(graphEdgeSubspace G)ᗮ where
  toFun u := ⟨WithLp.toLp 2 (Sum.elim u.ofLp (fun _ : BEdge × Bool ↦ 0) ∘ halfEdgeEquivSum G),
    (mem_graphEdgeSubspace_orthogonal_iff G _).mpr fun e b ↦ by simp⟩
  invFun x := WithLp.toLp 2 (fun r ↦ (x : HalfEdgeSpace G) ⟨G.rayOrigin r, .ray r rfl⟩)
  left_inv u := by ext r; simp
  right_inv x := by
    ext1; ext p; have hx := (mem_graphEdgeSubspace_orthogonal_iff G x.1).mp x.2
    rcases p with ⟨v, h⟩; cases h with
    | outEdge e he => cases he; simpa using (hx e false).symm
    | inEdge e he => cases he; simpa using (hx e true).symm
    | ray r hr => cases hr; simp
  map_add' _ _ := by ext1; ext p; rcases h : halfEdgeEquivSum G p with _ | ⟨_, _⟩ <;> simp [h]
  map_smul' _ _ := by ext1; ext p; rcases h : halfEdgeEquivSum G p with _ | ⟨_, _⟩ <;> simp [h]
  norm_map' u := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    change ‖WithLp.toLp 2 (Sum.elim u.ofLp (fun _ ↦ 0) ∘ halfEdgeEquivSum G)‖ ^ 2 = ‖u‖ ^ 2
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← Equiv.sum_comp (halfEdgeEquivSum G).symm, Fintype.sum_sum_type]; simp

@[simp] theorem coe_raySubspaceEquiv_ray (u : EuclideanSpace ℂ Ray) {v : V} (r : Ray)
    (hr : G.rayOrigin r = v) : (raySubspaceEquiv G u : HalfEdgeSpace G) ⟨v, .ray r hr⟩ = u r := by
  cases hr; rfl

@[simp] theorem coe_raySubspaceEquiv_outEdge (u : EuclideanSpace ℂ Ray) {v : V} (e : BEdge)
    (he : G.src e = v) : (raySubspaceEquiv G u : HalfEdgeSpace G) ⟨v, .outEdge e he⟩ = 0 := by rfl

@[simp] theorem coe_raySubspaceEquiv_inEdge (u : EuclideanSpace ℂ Ray) {v : V} (e : BEdge)
    (he : G.tgt e = v) : (raySubspaceEquiv G u : HalfEdgeSpace G) ⟨v, .inEdge e he⟩ = 0 := by rfl

@[simp] theorem raySubspaceEquiv_symm_apply (x : ↥(graphEdgeSubspace G)ᗮ) (r : Ray) :
    (raySubspaceEquiv G).symm x r = (x : HalfEdgeSpace G) ⟨G.rayOrigin r, .ray r rfl⟩ := by rfl

/-- Canonical linear isometry equivalence
`EuclideanSpace ℂ (BEdge × Bool) ≃ₗᵢ[ℂ] ↥(graphEdgeSubspace G)`. -/
noncomputable def edgeSubspaceEquiv :
    EuclideanSpace ℂ (BEdge × Bool) ≃ₗᵢ[ℂ] ↥(graphEdgeSubspace G) where
  toFun w := ⟨WithLp.toLp 2 (Sum.elim (fun _ : Ray ↦ 0) w.ofLp ∘ halfEdgeEquivSum G),
    fun r ↦ by simp⟩
  invFun y := WithLp.toLp 2 (fun p ↦ (y : HalfEdgeSpace G) ((halfEdgeEquivSum G).symm (.inr p)))
  left_inv w := by ext ⟨e, b⟩; simp
  right_inv y := by
    ext1; ext p; rcases p with ⟨v, h⟩; cases h with
    | outEdge e he => cases he; simp | inEdge e he => cases he; simp
    | ray r hr => cases hr; simpa using (y.2 r).symm
  map_add' _ _ := by ext1; ext p; rcases h : halfEdgeEquivSum G p with _ | ⟨_, _⟩ <;> simp [h]
  map_smul' _ _ := by ext1; ext p; rcases h : halfEdgeEquivSum G p with _ | ⟨_, _⟩ <;> simp [h]
  norm_map' w := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    change ‖WithLp.toLp 2 (Sum.elim (fun _ ↦ 0) w.ofLp ∘ halfEdgeEquivSum G)‖ ^ 2 = ‖w‖ ^ 2
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← Equiv.sum_comp (halfEdgeEquivSum G).symm, Fintype.sum_sum_type]; simp

@[simp] theorem coe_edgeSubspaceEquiv_ray (w : EuclideanSpace ℂ (BEdge × Bool)) {v : V} (r : Ray)
    (hr : G.rayOrigin r = v) :
    (edgeSubspaceEquiv G w : HalfEdgeSpace G) ⟨v, .ray r hr⟩ = 0 := by cases hr; rfl

@[simp] theorem coe_edgeSubspaceEquiv_outEdge (w : EuclideanSpace ℂ (BEdge × Bool)) {v : V}
    (e : BEdge) (he : G.src e = v) :
    (edgeSubspaceEquiv G w : HalfEdgeSpace G) ⟨v, .outEdge e he⟩ = w (e, false) := by cases he; rfl

@[simp] theorem coe_edgeSubspaceEquiv_inEdge (w : EuclideanSpace ℂ (BEdge × Bool)) {v : V}
    (e : BEdge) (he : G.tgt e = v) :
    (edgeSubspaceEquiv G w : HalfEdgeSpace G) ⟨v, .inEdge e he⟩ = w (e, true) := by cases he; rfl

@[simp] theorem edgeSubspaceEquiv_symm_apply (y : ↥(graphEdgeSubspace G)) (e : BEdge)
    (b : Bool) : (edgeSubspaceEquiv G).symm y (e, b) =
      (y : HalfEdgeSpace G) ((halfEdgeEquivSum G).symm (.inr (e, b))) := by rfl

/-- Phase-swap unitary on `EuclideanSpace ℂ (BEdge × Bool)` mapping `(e, b)` to
`exp(i k l_e)` times the opposite endpoint `(e, !b)`. -/
noncomputable def graphEdgeSwapPhase (k : ℝ) :
    EuclideanSpace ℂ (BEdge × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (BEdge × Bool) where
  toFun w := WithLp.toLp 2 fun p ↦
    Complex.exp (Complex.I * (k : ℂ) * (G.edgeLen p.1 : ℂ)) * w (p.1, !p.2)
  invFun w := WithLp.toLp 2 fun p ↦
    Complex.exp (-(Complex.I * (k : ℂ) * (G.edgeLen p.1 : ℂ))) * w (p.1, !p.2)
  left_inv w := by ext ⟨e, b⟩; simp [← mul_assoc, ← Complex.exp_add]
  right_inv w := by ext ⟨e, b⟩; simp [← mul_assoc, ← Complex.exp_add]
  map_add' _ _ := by ext ⟨e, b⟩; simp [mul_add]
  map_smul' _ _ := by ext ⟨e, b⟩; simp [mul_left_comm]
  norm_map' w := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    have hnorm (e : BEdge) : ‖Complex.exp (Complex.I * (k : ℂ) * (G.edgeLen e : ℂ))‖ = 1 := by
      rw [show Complex.I * (k : ℂ) * (G.edgeLen e : ℂ) =
          ((k * G.edgeLen e : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    let swap : Equiv.Perm Bool := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
    refine Fintype.sum_equiv (Equiv.prodCongrRight fun _ ↦ swap) _ _ fun ⟨e, b⟩ ↦ ?_
    change ‖Complex.exp (Complex.I * (k : ℂ) * (G.edgeLen e : ℂ)) * w (e, !b)‖ ^ 2 = ‖w (e, !b)‖ ^ 2
    rw [norm_mul, hnorm e, one_mul]

omit [Fintype V] [Fintype Ray] in
@[simp] theorem graphEdgeSwapPhase_apply (k : ℝ) (w : EuclideanSpace ℂ (BEdge × Bool)) (e : BEdge)
    (b : Bool) : graphEdgeSwapPhase G k w (e, b) =
      Complex.exp (Complex.I * (k : ℂ) * (G.edgeLen e : ℂ)) * w (e, !b) := by rfl

/-- Unitary edge connection `Ω : graphEdgeSubspace G ≃ₗᵢ[ℂ] graphEdgeSubspace G` encoding bounded
edge propagation phases `e^{i k l_e}`. -/
noncomputable def graphEdgeConnection (k : ℝ) :
    ↥(graphEdgeSubspace G) ≃ₗᵢ[ℂ] ↥(graphEdgeSubspace G) :=
  (edgeSubspaceEquiv G).symm.trans ((graphEdgeSwapPhase G k).trans (edgeSubspaceEquiv G))

theorem graphEdgeConnection_def (k : ℝ) : graphEdgeConnection G k =
    (edgeSubspaceEquiv G).symm.trans ((graphEdgeSwapPhase G k).trans (edgeSubspaceEquiv G)) := by
  rfl

@[simp] theorem coe_graphEdgeConnection_outEdge (k : ℝ) (y : ↥(graphEdgeSubspace G)) {v : V}
    (e : BEdge) (he : G.src e = v) :
    (graphEdgeConnection G k y : HalfEdgeSpace G) ⟨v, .outEdge e he⟩ =
      Complex.exp (Complex.I * (k : ℂ) * (G.edgeLen e : ℂ)) *
        (y : HalfEdgeSpace G) ⟨G.tgt e, .inEdge e rfl⟩ := by
  rw [graphEdgeConnection_def, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    coe_edgeSubspaceEquiv_outEdge, graphEdgeSwapPhase_apply, Bool.not_false,
    edgeSubspaceEquiv_symm_apply, halfEdgeEquivSum_symm_inr_true]

@[simp] theorem coe_graphEdgeConnection_inEdge (k : ℝ) (y : ↥(graphEdgeSubspace G)) {v : V}
    (e : BEdge) (he : G.tgt e = v) :
    (graphEdgeConnection G k y : HalfEdgeSpace G) ⟨v, .inEdge e he⟩ =
      Complex.exp (Complex.I * (k : ℂ) * (G.edgeLen e : ℂ)) *
        (y : HalfEdgeSpace G) ⟨G.src e, .outEdge e rfl⟩ := by
  rw [graphEdgeConnection_def, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    coe_edgeSubspaceEquiv_inEdge, graphEdgeSwapPhase_apply, Bool.not_true,
    edgeSubspaceEquiv_symm_apply, halfEdgeEquivSum_symm_inr_false]

end RayEdgeEquivs

/-- The unitary scattering operator `S(k) : EuclideanSpace ℂ Ray ≃ₗᵢ[ℂ] EuclideanSpace ℂ Ray` of a
quantum graph `(G, A, B)` at wave number `k > 0`. -/
noncomputable def graphScattering {G : MetricGraph V BEdge Ray}
    {A B : ∀ v : V, Matrix (G.IncidHalfEdge v) (G.IncidHalfEdge v) ℂ}
    (hrank : ∀ v, (Matrix.fromCols (A v) (B v)).rank = Fintype.card (G.IncidHalfEdge v))
    (hherm : ∀ v, (A v * (B v)ᴴ).IsHermitian) {k : ℝ} (hk : 0 < k) :
    EuclideanSpace ℂ Ray ≃ₗᵢ[ℂ] EuclideanSpace ℂ Ray :=
  (raySubspaceEquiv G).trans
    ((unitaryReduction (starTotalScattering hrank hherm hk) (graphEdgeConnection G k)).trans
      (raySubspaceEquiv G).symm)

theorem graphScattering_def {G : MetricGraph V BEdge Ray}
    {A B : ∀ v : V, Matrix (G.IncidHalfEdge v) (G.IncidHalfEdge v) ℂ}
    (hrank : ∀ v, (Matrix.fromCols (A v) (B v)).rank = Fintype.card (G.IncidHalfEdge v))
    (hherm : ∀ v, (A v * (B v)ᴴ).IsHermitian) {k : ℝ} (hk : 0 < k) :
    graphScattering hrank hherm hk =
      (raySubspaceEquiv G).trans
        ((unitaryReduction (starTotalScattering hrank hherm hk) (graphEdgeConnection G k)).trans
          (raySubspaceEquiv G).symm) := by rfl

/-- Unitarity of `graphScattering` as preservation of the inner product on `EuclideanSpace ℂ Ray`.
-/
theorem graphScattering_inner {G : MetricGraph V BEdge Ray}
    {A B : ∀ v : V, Matrix (G.IncidHalfEdge v) (G.IncidHalfEdge v) ℂ}
    (hrank : ∀ v, (Matrix.fromCols (A v) (B v)).rank = Fintype.card (G.IncidHalfEdge v))
    (hherm : ∀ v, (A v * (B v)ᴴ).IsHermitian) {k : ℝ} (hk : 0 < k)
    (u₁ u₂ : EuclideanSpace ℂ Ray) :
    ⟪graphScattering hrank hherm hk u₁, graphScattering hrank hherm hk u₂⟫_ℂ = ⟪u₁, u₂⟫_ℂ :=
  (graphScattering hrank hherm hk).inner_map_map u₁ u₂

section HelmholtzScattering

/-- Phase continuity of Helmholtz waves along an edge of length `l` at wave number `k > 0`:
`a_out e^{ikx} + b_out e^{-ikx} = a_in e^{ik(l-x)} + b_in e^{-ik(l-x)}` for all `x : ℝ` iff
`b_out = e^{ikl} a_in` and `b_in = e^{ikl} a_out`. -/
theorem helmholtzEdge_continuity_iff {k : ℝ} (hk : 0 < k) (l : ℝ)
    (a_out b_out a_in b_in : ℂ) :
    (∀ x : ℝ,
      a_out * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) +
        b_out * Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ))) =
      a_in * Complex.exp (Complex.I * (k : ℂ) * ((l - x : ℝ) : ℂ)) +
        b_in * Complex.exp (-(Complex.I * (k : ℂ) * ((l - x : ℝ) : ℂ)))) ↔
      b_out = Complex.exp (Complex.I * (k : ℂ) * (l : ℂ)) * a_in ∧
        b_in = Complex.exp (Complex.I * (k : ℂ) * (l : ℂ)) * a_out := by
  have hexp1 (x : ℝ) : Complex.exp (Complex.I * (k : ℂ) * ((l - x : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (k : ℂ) * (l : ℂ)) *
        Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ))) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hexp2 (x : ℝ) : Complex.exp (-(Complex.I * (k : ℂ) * ((l - x : ℝ) : ℂ))) =
      Complex.exp (-(Complex.I * (k : ℂ) * (l : ℂ))) *
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hcancel : Complex.exp (-(Complex.I * (k : ℂ) * (l : ℂ))) *
      Complex.exp (Complex.I * (k : ℂ) * (l : ℂ)) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  constructor
  · intro h
    let c₁ := a_out - Complex.exp (-(Complex.I * (k : ℂ) * (l : ℂ))) * b_in
    let c₂ := b_out - Complex.exp (Complex.I * (k : ℂ) * (l : ℂ)) * a_in
    have hc (x : ℝ) : c₁ * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) +
        c₂ * Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ))) = 0 := by
      have hx := h x; rw [hexp1 x, hexp2 x] at hx; dsimp [c₁, c₂]; linear_combination hx
    have h0 := hc 0
    simp only [Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one] at h0
    have hc₂ : c₂ = -c₁ := eq_neg_of_add_eq_zero_right h0
    have hpi := hc (Real.pi / (2 * k))
    have harg : Complex.I * (k : ℂ) * ((Real.pi / (2 * k) : ℝ) : ℂ) =
        (Real.pi / 2 : ℂ) * Complex.I := by
      push_cast; have hk0 : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'; field_simp [hk0]
    rw [harg, Complex.exp_pi_div_two_mul_I, Complex.exp_neg, Complex.exp_pi_div_two_mul_I,
      hc₂] at hpi
    have hc₁ : c₁ = 0 := (mul_eq_zero.mp (show (2 * Complex.I) * c₁ = 0 by
      calc (2 * Complex.I) * c₁ = c₁ * Complex.I + -c₁ * Complex.I⁻¹ := by rw [Complex.inv_I]; ring
        _ = 0 := hpi)).resolve_left (by simp)
    have h1 : a_out = Complex.exp (-(Complex.I * (k : ℂ) * (l : ℂ))) * b_in := sub_eq_zero.mp hc₁
    refine ⟨sub_eq_zero.mp (show c₂ = 0 by rw [hc₂, hc₁, neg_zero]), ?_⟩
    rw [h1, ← mul_assoc, mul_comm (Complex.exp (Complex.I * (k : ℂ) * (l : ℂ))), hcancel, one_mul]
  · rintro ⟨hbout, hbin⟩ x; rw [hexp1 x, hexp2 x, hbout, hbin]
    linear_combination (a_out * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) * hcancel.symm

/-- Derivative of the Helmholtz edge wavefunction `a e^{ikx} + b e^{-ikx}` with respect to `x`
at `x = 0` is `ik(a - b)`. -/
theorem helmholtzEdge_hasDerivAt_zero (k : ℝ) (a b : ℂ) :
    HasDerivAt (fun x : ℝ ↦
        a * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) +
          b * Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ))))
      (Complex.I * (k : ℂ) * (a - b)) 0 := by
  have h0 : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
  have h1 : HasDerivAt (fun x : ℝ ↦ Complex.I * (k : ℂ) * (x : ℂ)) (Complex.I * (k : ℂ)) 0 := by
    simpa [mul_assoc] using h0.const_mul (Complex.I * (k : ℂ))
  have h2 : HasDerivAt (fun x : ℝ ↦ -(Complex.I * (k : ℂ) * (x : ℂ))) (-(Complex.I * (k : ℂ))) 0 :=
    by simpa [neg_mul, mul_assoc] using h0.const_mul (-(Complex.I * (k : ℂ)))
  exact ((h1.cexp.const_mul a).add (h2.cexp.const_mul b)).congr_deriv (by simp; ring)

/-- Derivative of the Helmholtz edge wavefunction `a e^{ik(l-y)} + b e^{-ik(l-y)}` with respect
to `y` at `y = 0` is `ik(b e^{-ikl} - a e^{ikl})`. -/
theorem helmholtzEdge_hasDerivAt_rev_zero (k l : ℝ) (a b : ℂ) :
    HasDerivAt (fun y : ℝ ↦
        a * Complex.exp (Complex.I * (k : ℂ) * ((l - y : ℝ) : ℂ)) +
          b * Complex.exp (-(Complex.I * (k : ℂ) * ((l - y : ℝ) : ℂ))))
      (Complex.I * (k : ℂ) * (b * Complex.exp (-(Complex.I * (k : ℂ) * (l : ℂ))) -
        a * Complex.exp (Complex.I * (k : ℂ) * (l : ℂ)))) 0 := by
  have hsub : HasDerivAt (fun y : ℝ ↦ ((l - y : ℝ) : ℂ)) (-1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_sub l).ofReal_comp
  have h1 : HasDerivAt (fun y : ℝ ↦ Complex.I * (k : ℂ) * ((l - y : ℝ) : ℂ))
      (-(Complex.I * (k : ℂ))) 0 := by
    simpa [mul_assoc] using hsub.const_mul (Complex.I * (k : ℂ))
  have h2 : HasDerivAt (fun y : ℝ ↦ -(Complex.I * (k : ℂ) * ((l - y : ℝ) : ℂ)))
      (Complex.I * (k : ℂ)) 0 := by
    simpa [neg_mul, mul_assoc] using hsub.const_mul (-(Complex.I * (k : ℂ)))
  exact ((h1.cexp.const_mul a).add (h2.cexp.const_mul b)).congr_deriv (by simp; ring)

/-- Assemble a half-edge vector on `G` from external-ray amplitudes `cRay` and bounded-edge
amplitudes `cOut` (outgoing from `src`) and `cIn` (incoming to `tgt`). -/
noncomputable def halfEdgeVecOfAmps (G : MetricGraph V BEdge Ray)
    (cRay : Ray → ℂ) (cOut cIn : BEdge → ℂ) (p : Σ v : V, G.IncidHalfEdge v) : ℂ :=
  match p.2 with | .ray r _ => cRay r | .outEdge e _ => cOut e | .inEdge e _ => cIn e

omit [Fintype V] [Fintype BEdge] [Fintype Ray] in
@[simp] theorem halfEdgeVecOfAmps_ray (G : MetricGraph V BEdge Ray) (cRay : Ray → ℂ)
    (cOut cIn : BEdge → ℂ) {v : V} (r : Ray) (hr : G.rayOrigin r = v) :
    halfEdgeVecOfAmps G cRay cOut cIn ⟨v, .ray r hr⟩ = cRay r := by rfl

omit [Fintype V] [Fintype BEdge] [Fintype Ray] in
@[simp] theorem halfEdgeVecOfAmps_outEdge (G : MetricGraph V BEdge Ray) (cRay : Ray → ℂ)
    (cOut cIn : BEdge → ℂ) {v : V} (e : BEdge) (he : G.src e = v) :
    halfEdgeVecOfAmps G cRay cOut cIn ⟨v, .outEdge e he⟩ = cOut e := by rfl

omit [Fintype V] [Fintype BEdge] [Fintype Ray] in
@[simp] theorem halfEdgeVecOfAmps_inEdge (G : MetricGraph V BEdge Ray) (cRay : Ray → ℂ)
    (cOut cIn : BEdge → ℂ) {v : V} (e : BEdge) (he : G.tgt e = v) :
    halfEdgeVecOfAmps G cRay cOut cIn ⟨v, .inEdge e he⟩ = cIn e := by rfl

/-- Helmholtz wavefunction scattering characterization for a general quantum graph `(G, A, B)`
(L1679-1697, L1800-1803): `a_ray = graphScattering ... b_ray` holds if and only if there exist
internal bounded-edge outgoing/incoming coefficients `(a_out, b_out, a_in, b_in)` satisfying all
vertex boundary conditions `(3.2)` (`eq:2.2`) and edge Helmholtz continuity, even when compact
components create embedded eigenvalues. -/
theorem graphScattering_eq_iff_exists_helmholtz {G : MetricGraph V BEdge Ray}
    {A B : ∀ v : V, Matrix (G.IncidHalfEdge v) (G.IncidHalfEdge v) ℂ}
    (hrank : ∀ v, (Matrix.fromCols (A v) (B v)).rank = Fintype.card (G.IncidHalfEdge v))
    (hherm : ∀ v, (A v * (B v)ᴴ).IsHermitian) {k : ℝ} (hk : 0 < k)
    (b_ray a_ray : EuclideanSpace ℂ Ray) :
    graphScattering hrank hherm hk b_ray = a_ray ↔
      ∃ (a_out b_out a_in b_in : BEdge → ℂ),
        (∀ v : V,
          let a_v : G.IncidHalfEdge v → ℂ := fun h ↦ halfEdgeVecOfAmps G a_ray a_out a_in ⟨v, h⟩
          let b_v : G.IncidHalfEdge v → ℂ := fun h ↦ halfEdgeVecOfAmps G b_ray b_out b_in ⟨v, h⟩
          A v *ᵥ (a_v + b_v) + (Complex.I * (k : ℂ)) • (B v *ᵥ (a_v - b_v)) = 0) ∧
        (∀ (e : BEdge) (x : ℝ),
          a_out e * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) +
            b_out e * Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ))) =
          a_in e * Complex.exp (Complex.I * (k : ℂ) * ((G.edgeLen e - x : ℝ) : ℂ)) +
            b_in e * Complex.exp (-(Complex.I * (k : ℂ) * ((G.edgeLen e - x : ℝ) : ℂ)))) := by
  let ψ₀ := raySubspaceEquiv G b_ray; let φ₀ := raySubspaceEquiv G a_ray
  have hred : graphScattering hrank hherm hk b_ray = a_ray ↔
      unitaryReduction (starTotalScattering hrank hherm hk) (graphEdgeConnection G k) ψ₀ = φ₀ := by
    rw [graphScattering_def, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply]
    exact ⟨fun h ↦ by dsimp only [ψ₀, φ₀]; rw [← h, (raySubspaceEquiv G).apply_symm_apply],
      fun h ↦ by dsimp only [ψ₀, φ₀] at h; rw [h, (raySubspaceEquiv G).symm_apply_apply]⟩
  rw [hred, unitaryReduction_apply_eq_iff]; constructor
  · rintro ⟨ψ₁, φ₁, hsys⟩; obtain ⟨heq, hconn⟩ := (reductionSystem_def _ _ _ _ _ _).mp hsys
    let a_out (e : BEdge) : ℂ := (φ₁ : HalfEdgeSpace G) ⟨G.src e, .outEdge e rfl⟩
    let b_out (e : BEdge) : ℂ := (ψ₁ : HalfEdgeSpace G) ⟨G.src e, .outEdge e rfl⟩
    let a_in (e : BEdge) : ℂ := (φ₁ : HalfEdgeSpace G) ⟨G.tgt e, .inEdge e rfl⟩
    let b_in (e : BEdge) : ℂ := (ψ₁ : HalfEdgeSpace G) ⟨G.tgt e, .inEdge e rfl⟩
    refine ⟨a_out, b_out, a_in, b_in, fun v ↦ ?_, fun e ↦ ?_⟩
    · dsimp only; rw [starScattering_bc_iff (hrank v) (hherm v) hk]; ext h
      have htot := congrArg (fun z : HalfEdgeSpace G ↦ z ⟨v, h⟩) heq
      simp_rw [PiLp.add_apply, starTotalScattering_apply, PiLp.add_apply] at htot
      have hlhs : (φ₀ : HalfEdgeSpace G) ⟨v, h⟩ + (φ₁ : HalfEdgeSpace G) ⟨v, h⟩ =
          halfEdgeVecOfAmps G a_ray a_out a_in ⟨v, h⟩ := by cases h with
        | outEdge _ he => cases he; simp [φ₀, a_out] | inEdge _ he => cases he; simp [φ₀, a_in]
        | ray _ hr => cases hr; simp [φ₀, φ₁.2 _]
      have hrhs : (fun h' : G.IncidHalfEdge v ↦
          (ψ₀ : HalfEdgeSpace G) ⟨v, h'⟩ + (ψ₁ : HalfEdgeSpace G) ⟨v, h'⟩) =
          fun h' ↦ halfEdgeVecOfAmps G b_ray b_out b_in ⟨v, h'⟩ := funext fun h' ↦ by cases h' with
        | outEdge _ he => cases he; simp [ψ₀, b_out] | inEdge _ he => cases he; simp [ψ₀, b_in]
        | ray _ hr => cases hr; simp [ψ₀, ψ₁.2 _]
      rwa [← hlhs, ← hrhs]
    · refine (helmholtzEdge_continuity_iff hk _ _ _ _ _).mpr ⟨?_, ?_⟩
      · simpa [b_out, a_in] using
          congrArg (fun z : HalfEdgeSpace G ↦ z ⟨G.src e, .outEdge e rfl⟩) hconn
      · simpa [b_in, a_out] using
          congrArg (fun z : HalfEdgeSpace G ↦ z ⟨G.tgt e, .inEdge e rfl⟩) hconn
  · rintro ⟨a_out, b_out, a_in, b_in, hbc, hcont⟩
    let w_a : EuclideanSpace ℂ (BEdge × Bool) :=
      WithLp.toLp 2 fun p ↦ if p.2 then a_in p.1 else a_out p.1
    let w_b : EuclideanSpace ℂ (BEdge × Bool) :=
      WithLp.toLp 2 fun p ↦ if p.2 then b_in p.1 else b_out p.1
    let φ₁ := edgeSubspaceEquiv G w_a; let ψ₁ := edgeSubspaceEquiv G w_b
    refine ⟨ψ₁, φ₁, (reductionSystem_def _ _ _ _ _ _).mpr ⟨?_, ?_⟩⟩
    · ext ⟨v, h⟩
      have hv_h := congrFun ((starScattering_bc_iff (hrank v) (hherm v) hk _ _).mp (hbc v)) h
      rw [PiLp.add_apply, starTotalScattering_apply]
      have ha_eq : halfEdgeVecOfAmps G a_ray a_out a_in ⟨v, h⟩ =
          (φ₀ : HalfEdgeSpace G) ⟨v, h⟩ + (φ₁ : HalfEdgeSpace G) ⟨v, h⟩ := by cases h with
        | outEdge _ he => cases he; simp [φ₀, φ₁, w_a]
        | inEdge _ he => cases he; simp [φ₀, φ₁, w_a] | ray _ hr => cases hr; simp [φ₀, φ₁]
      have hb_eq : (fun h' : G.IncidHalfEdge v ↦ halfEdgeVecOfAmps G b_ray b_out b_in ⟨v, h'⟩) =
          fun h' ↦ ((ψ₀ : HalfEdgeSpace G) + (ψ₁ : HalfEdgeSpace G)) ⟨v, h'⟩ := funext fun h' ↦ by
        rw [PiLp.add_apply]; cases h' with
        | outEdge _ he => cases he; simp [ψ₀, ψ₁, w_b]
        | inEdge _ he => cases he; simp [ψ₀, ψ₁, w_b] | ray _ hr => cases hr; simp [ψ₀, ψ₁]
      rwa [← ha_eq, ← hb_eq]
    · ext ⟨v, h⟩; cases h with
      | outEdge e he => cases he; simpa [ψ₁, φ₁, w_a, w_b] using
          ((helmholtzEdge_continuity_iff hk _ _ _ _ _).mp (hcont e)).1
      | inEdge e he => cases he; simpa [ψ₁, φ₁, w_a, w_b] using
          ((helmholtzEdge_continuity_iff hk _ _ _ _ _).mp (hcont e)).2
      | ray r hr => cases hr; simp [ψ₁, (graphEdgeConnection G k φ₁).2 r]

end HelmholtzScattering

end SubspacesAndScattering

end GeneralGraphScattering

section ReindexAndSumHelpers

/-- Reindexing vertex boundary matrices along a bijection preserves full row rank of `(A, B)`. -/
theorem fromCols_reindex_rank_eq_card {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A B : Matrix ι ι ℂ} (hrank : (Matrix.fromCols A B).rank = Fintype.card ι) (e : ι ≃ κ) :
    (Matrix.fromCols (A.reindex e e) (B.reindex e e)).rank = Fintype.card κ := by
  classical
  rw [fromCols_rank_eq_card_iff_ker_adj]
  intro u hAu hBu
  have hAu' : Aᴴ *ᵥ (u ∘ e) = 0 := by
    ext i; simpa [Matrix.mulVec, dotProduct, ← Equiv.sum_comp e] using congrFun hAu (e i)
  have hBu' : Bᴴ *ᵥ (u ∘ e) = 0 := by
    ext i; simpa [Matrix.mulVec, dotProduct, ← Equiv.sum_comp e] using congrFun hBu (e i)
  have huv := (fromCols_rank_eq_card_iff_ker_adj A B).mp hrank _ hAu' hBu'
  ext j; simpa using congrFun huv (e.symm j)

/-- Reindexing vertex boundary matrices preserves Hermiticity of `A Bᴴ`. -/
theorem isHermitian_reindex_mul_conjTranspose {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A B : Matrix ι ι ℂ} (hherm : (A * Bᴴ).IsHermitian) (e : ι ≃ κ) :
    (A.reindex e e * (B.reindex e e)ᴴ).IsHermitian := by
  have hm : A.reindex e e * (B.reindex e e)ᴴ = (A * Bᴴ).reindex e e := by
    simp [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
  rw [hm]
  exact hherm.submatrix _

section SumSubspace

variable (α β : Type*)

/-- Subspace of `EuclideanSpace ℂ (α ⊕ β)` supported on the right summand `β`. -/
def sumRightSubspace : Submodule ℂ (EuclideanSpace ℂ (α ⊕ β)) where
  carrier := {x : EuclideanSpace ℂ (α ⊕ β) | ∀ a : α, x (.inl a) = 0}
  zero_mem' _ := rfl
  add_mem' hx hy a := by simp [hx a, hy a]
  smul_mem' c x hx a := by simp [hx a]

variable {α β}

theorem mem_sumRightSubspace_iff (x : EuclideanSpace ℂ (α ⊕ β)) :
    x ∈ sumRightSubspace α β ↔ ∀ a : α, x (.inl a) = 0 := Iff.rfl

variable [Fintype α] [Fintype β]

theorem mem_sumRightSubspace_orthogonal_iff (x : EuclideanSpace ℂ (α ⊕ β)) :
    x ∈ (sumRightSubspace α β)ᗮ ↔ ∀ b : β, x (.inr b) = 0 := by
  classical
  rw [Submodule.mem_orthogonal]; refine ⟨fun hx b ↦ ?_, fun hx y hy ↦ ?_⟩
  · simpa [EuclideanSpace.inner_single_left] using
      hx (EuclideanSpace.single (.inr b) 1) (fun a ↦ by simp)
  · rw [PiLp.inner_apply, Fintype.sum_sum_type]; simp only [RCLike.inner_apply, ← RCLike.star_def]
    rw [Finset.sum_eq_zero fun a _ ↦ by simp [hy a], Finset.sum_eq_zero fun b _ ↦ by simp [hx b],
      add_zero]

variable (α β)

/-- Canonical equivalence `EuclideanSpace ℂ α ≃ₗᵢ[ℂ] ↥(sumRightSubspace α β)ᗮ`. -/
noncomputable def sumLeftEquiv : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] ↥(sumRightSubspace α β)ᗮ where
  toFun u := ⟨WithLp.toLp 2 (Sum.elim u.ofLp (fun _ : β ↦ 0)),
    (mem_sumRightSubspace_orthogonal_iff _).mpr fun b ↦ by simp⟩
  invFun x := WithLp.toLp 2 (fun a ↦ (x : EuclideanSpace ℂ (α ⊕ β)) (.inl a))
  left_inv u := by ext a; simp
  right_inv x := by
    ext1; ext s; have hx := (mem_sumRightSubspace_orthogonal_iff x.1).mp x.2
    cases s with | inl a => simp | inr b => simp [hx b]
  map_add' _ _ := by ext1; ext s; cases s <;> simp
  map_smul' _ _ := by ext1; ext s; cases s <;> simp
  norm_map' u := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    change ‖WithLp.toLp 2 (Sum.elim u.ofLp (fun _ : β ↦ 0))‖ ^ 2 = ‖u‖ ^ 2
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]; simp

@[simp] theorem coe_sumLeftEquiv_inl (u : EuclideanSpace ℂ α) (a : α) :
    (sumLeftEquiv α β u : EuclideanSpace ℂ (α ⊕ β)) (.inl a) = u a := by rfl
@[simp] theorem coe_sumLeftEquiv_inr (u : EuclideanSpace ℂ α) (b : β) :
    (sumLeftEquiv α β u : EuclideanSpace ℂ (α ⊕ β)) (.inr b) = 0 := by rfl
@[simp] theorem sumLeftEquiv_symm_apply (x : ↥(sumRightSubspace α β)ᗮ) (a : α) :
    (sumLeftEquiv α β).symm x a = (x : EuclideanSpace ℂ (α ⊕ β)) (.inl a) := by rfl

/-- Canonical equivalence `EuclideanSpace ℂ β ≃ₗᵢ[ℂ] ↥(sumRightSubspace α β)`. -/
noncomputable def sumRightEquiv : EuclideanSpace ℂ β ≃ₗᵢ[ℂ] ↥(sumRightSubspace α β) where
  toFun v := ⟨WithLp.toLp 2 (Sum.elim (fun _ : α ↦ 0) v.ofLp), fun _ ↦ rfl⟩
  invFun y := WithLp.toLp 2 (fun b ↦ (y : EuclideanSpace ℂ (α ⊕ β)) (.inr b))
  left_inv v := by ext b; simp
  right_inv y := by ext1; ext s; cases s with | inl a => simp [y.2 a] | inr b => simp
  map_add' _ _ := by ext1; ext s; cases s <;> simp
  map_smul' _ _ := by ext1; ext s; cases s <;> simp
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    change ‖WithLp.toLp 2 (Sum.elim (fun _ : α ↦ 0) v.ofLp)‖ ^ 2 = ‖v‖ ^ 2
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]; simp

@[simp] theorem coe_sumRightEquiv_inl (v : EuclideanSpace ℂ β) (a : α) :
    (sumRightEquiv α β v : EuclideanSpace ℂ (α ⊕ β)) (.inl a) = 0 := by rfl
@[simp] theorem coe_sumRightEquiv_inr (v : EuclideanSpace ℂ β) (b : β) :
    (sumRightEquiv α β v : EuclideanSpace ℂ (α ⊕ β)) (.inr b) = v b := by rfl
@[simp] theorem sumRightEquiv_symm_apply (y : ↥(sumRightSubspace α β)) (b : β) :
    (sumRightEquiv α β).symm y b = (y : EuclideanSpace ℂ (α ⊕ β)) (.inr b) := by rfl

end SumSubspace

end ReindexAndSumHelpers

section DisconnectedAndCompact

/-- A compact metric graph (`IsEmpty Ray`) has a zero-dimensional external-ray scattering space
(`L = 0`, L1718-1722). -/
theorem compactMetricGraph_finrank_ray_eq_zero {Ray : Type*} [IsEmpty Ray] :
    Module.finrank ℂ (EuclideanSpace ℂ Ray) = 0 := by
  have : Fintype Ray := Fintype.ofFinite _; rw [finrank_euclideanSpace, Fintype.card_eq_zero]

section DisjointUnion

variable {V₁ BEdge₁ Ray₁ V₂ BEdge₂ Ray₂ : Type*}
  (G₁ : MetricGraph V₁ BEdge₁ Ray₁) (G₂ : MetricGraph V₂ BEdge₂ Ray₂)

/-- Disjoint union `G₁ ⊔ G₂` of two metric multigraphs (L1718-1722). -/
@[expose] def disjointUnionMetricGraph :
    MetricGraph (V₁ ⊕ V₂) (BEdge₁ ⊕ BEdge₂) (Ray₁ ⊕ Ray₂) where
  src := Sum.map G₁.src G₂.src
  tgt := Sum.map G₁.tgt G₂.tgt
  edgeLenPos := Sum.elim G₁.edgeLenPos G₂.edgeLenPos
  rayOrigin := Sum.map G₁.rayOrigin G₂.rayOrigin

@[simp] theorem disjointUnionMetricGraph_edgeLen_inl (e : BEdge₁) :
    (disjointUnionMetricGraph G₁ G₂).edgeLen (.inl e) = G₁.edgeLen e := by rfl

@[simp] theorem disjointUnionMetricGraph_edgeLen_inr (e : BEdge₂) :
    (disjointUnionMetricGraph G₁ G₂).edgeLen (.inr e) = G₂.edgeLen e := by rfl

/-- Bijection between incident half-edges at `v₁` in `G₁` and `.inl v₁` in `G₁ ⊔ G₂`. -/
def disjointUnionIncidHalfEdgeEquivLeft (v₁ : V₁) :
    G₁.IncidHalfEdge v₁ ≃ (disjointUnionMetricGraph G₁ G₂).IncidHalfEdge (.inl v₁) where
  toFun
    | .outEdge e he => .outEdge (.inl e) (congrArg Sum.inl he)
    | .inEdge e he => .inEdge (.inl e) (congrArg Sum.inl he)
    | .ray r hr => .ray (.inl r) (congrArg Sum.inl hr)
  invFun
    | .outEdge (.inl e) he => .outEdge e (Sum.inl.inj he) | .outEdge (.inr _) he => nomatch he
    | .inEdge (.inl e) he => .inEdge e (Sum.inl.inj he) | .inEdge (.inr _) he => nomatch he
    | .ray (.inl r) hr => .ray r (Sum.inl.inj hr) | .ray (.inr _) hr => nomatch hr
  left_inv h := by cases h <;> rfl
  right_inv
    | .outEdge (.inl _) _ | .inEdge (.inl _) _ | .ray (.inl _) _ => rfl
    | .outEdge (.inr _) he | .inEdge (.inr _) he => nomatch he
    | .ray (.inr _) hr => nomatch hr

@[simp] theorem disjointUnionIncidHalfEdgeEquivLeft_outEdge {v₁ : V₁} (e : BEdge₁)
    (he : G₁.src e = v₁) : disjointUnionIncidHalfEdgeEquivLeft G₁ G₂ v₁ (.outEdge e he) =
      .outEdge (.inl e) (congrArg Sum.inl he) := by rfl

@[simp] theorem disjointUnionIncidHalfEdgeEquivLeft_inEdge {v₁ : V₁} (e : BEdge₁)
    (he : G₁.tgt e = v₁) : disjointUnionIncidHalfEdgeEquivLeft G₁ G₂ v₁ (.inEdge e he) =
      .inEdge (.inl e) (congrArg Sum.inl he) := by rfl

@[simp] theorem disjointUnionIncidHalfEdgeEquivLeft_ray {v₁ : V₁} (r : Ray₁)
    (hr : G₁.rayOrigin r = v₁) : disjointUnionIncidHalfEdgeEquivLeft G₁ G₂ v₁ (.ray r hr) =
      .ray (.inl r) (congrArg Sum.inl hr) := by rfl

/-- Bijection between incident half-edges at `v₂` in `G₂` and `.inr v₂` in `G₁ ⊔ G₂`. -/
def disjointUnionIncidHalfEdgeEquivRight (v₂ : V₂) :
    G₂.IncidHalfEdge v₂ ≃ (disjointUnionMetricGraph G₁ G₂).IncidHalfEdge (.inr v₂) where
  toFun
    | .outEdge e he => .outEdge (.inr e) (congrArg Sum.inr he)
    | .inEdge e he => .inEdge (.inr e) (congrArg Sum.inr he)
    | .ray r hr => .ray (.inr r) (congrArg Sum.inr hr)
  invFun
    | .outEdge (.inl _) he => nomatch he | .outEdge (.inr e) he => .outEdge e (Sum.inr.inj he)
    | .inEdge (.inl _) he => nomatch he | .inEdge (.inr e) he => .inEdge e (Sum.inr.inj he)
    | .ray (.inl _) hr => nomatch hr | .ray (.inr r) hr => .ray r (Sum.inr.inj hr)
  left_inv h := by cases h <;> rfl
  right_inv
    | .outEdge (.inr _) _ | .inEdge (.inr _) _ | .ray (.inr _) _ => rfl
    | .outEdge (.inl _) he | .inEdge (.inl _) he => nomatch he
    | .ray (.inl _) hr => nomatch hr

@[simp] theorem disjointUnionIncidHalfEdgeEquivRight_outEdge {v₂ : V₂} (e : BEdge₂)
    (he : G₂.src e = v₂) : disjointUnionIncidHalfEdgeEquivRight G₁ G₂ v₂ (.outEdge e he) =
      .outEdge (.inr e) (congrArg Sum.inr he) := by rfl

@[simp] theorem disjointUnionIncidHalfEdgeEquivRight_inEdge {v₂ : V₂} (e : BEdge₂)
    (he : G₂.tgt e = v₂) : disjointUnionIncidHalfEdgeEquivRight G₁ G₂ v₂ (.inEdge e he) =
      .inEdge (.inr e) (congrArg Sum.inr he) := by rfl

@[simp] theorem disjointUnionIncidHalfEdgeEquivRight_ray {v₂ : V₂} (r : Ray₂)
    (hr : G₂.rayOrigin r = v₂) : disjointUnionIncidHalfEdgeEquivRight G₁ G₂ v₂ (.ray r hr) =
      .ray (.inr r) (congrArg Sum.inr hr) := by rfl

end DisjointUnion

private theorem halfEdgeVec_disjointUnion_left {V₁ B₁ R₁ V₂ B₂ R₂ : Type*}
    (G₁ : MetricGraph V₁ B₁ R₁) (G₂ : MetricGraph V₂ B₂ R₂)
    (cR : R₁ ⊕ R₂ → ℂ) (c₁o c₁i : B₁ → ℂ) (c₂o c₂i : B₂ → ℂ)
    {v₁ : V₁} (h : (disjointUnionMetricGraph G₁ G₂).IncidHalfEdge (.inl v₁)) :
    halfEdgeVecOfAmps (disjointUnionMetricGraph G₁ G₂) cR
        (Sum.elim c₁o c₂o) (Sum.elim c₁i c₂i) ⟨.inl v₁, h⟩ =
      halfEdgeVecOfAmps G₁ (fun r₁ ↦ cR (.inl r₁)) c₁o c₁i
        ⟨v₁, (disjointUnionIncidHalfEdgeEquivLeft G₁ G₂ v₁).symm h⟩ := by
  cases h with
  | outEdge e he => cases e with | inl _ => rfl | inr _ => cases he
  | inEdge e he => cases e with | inl _ => rfl | inr _ => cases he
  | ray r hr => cases r with | inl _ => rfl | inr _ => cases hr

private theorem halfEdgeVec_disjointUnion_right {V₁ B₁ R₁ V₂ B₂ R₂ : Type*}
    (G₁ : MetricGraph V₁ B₁ R₁) (G₂ : MetricGraph V₂ B₂ R₂)
    (cR : R₁ ⊕ R₂ → ℂ) (c₁o c₁i : B₁ → ℂ) (c₂o c₂i : B₂ → ℂ)
    {v₂ : V₂} (h : (disjointUnionMetricGraph G₁ G₂).IncidHalfEdge (.inr v₂)) :
    halfEdgeVecOfAmps (disjointUnionMetricGraph G₁ G₂) cR
        (Sum.elim c₁o c₂o) (Sum.elim c₁i c₂i) ⟨.inr v₂, h⟩ =
      halfEdgeVecOfAmps G₂ (fun r₂ ↦ cR (.inr r₂)) c₂o c₂i
        ⟨v₂, (disjointUnionIncidHalfEdgeEquivRight G₁ G₂ v₂).symm h⟩ := by
  cases h with
  | outEdge e he => cases e with | inl _ => cases he | inr _ => rfl
  | inEdge e he => cases e with | inl _ => cases he | inr _ => rfl
  | ray r hr => cases r with | inl _ => cases hr | inr _ => rfl

private theorem starScattering_bc_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : κ ≃ ι) {A B : Matrix ι ι ℂ} {k : ℝ} {a₁ b₁ : ι → ℂ} {a b : κ → ℂ}
    (ha : ∀ h, a h = a₁ (e h)) (hb : ∀ h, b h = b₁ (e h))
    (hbc : A *ᵥ (a₁ + b₁) + (Complex.I * (k : ℂ)) • (B *ᵥ (a₁ - b₁)) = 0) :
    A.reindex e.symm e.symm *ᵥ (a + b) +
      (Complex.I * (k : ℂ)) • (B.reindex e.symm e.symm *ᵥ (a - b)) = 0 := by
  ext h; have h0 := congrFun hbc (e h)
  simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_symm, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    ha, hb] at h0 ⊢
  rw [Equiv.sum_comp e (fun x ↦ A (e h) x * (a₁ x + b₁ x)),
    Equiv.sum_comp e (fun x ↦ B (e h) x * (a₁ x - b₁ x))]
  exact h0

/-- Scattering operator of a disjoint union `disjointUnionMetricGraph G₁ G₂` with block-diagonal
vertex boundary conditions coincides with `orthoBlockDiag` of the scattering operators of `G₁`
and `G₂` (L1718-1722). -/
theorem graphScattering_disjointUnion {V₁ BEdge₁ Ray₁ V₂ BEdge₂ Ray₂ : Type*}
    [Fintype V₁] [Fintype BEdge₁] [Fintype Ray₁] [Fintype V₂] [Fintype BEdge₂] [Fintype Ray₂]
    (G₁ : MetricGraph V₁ BEdge₁ Ray₁) (G₂ : MetricGraph V₂ BEdge₂ Ray₂)
    {A₁ B₁ : ∀ v₁ : V₁, Matrix (G₁.IncidHalfEdge v₁) (G₁.IncidHalfEdge v₁) ℂ}
    (hrank₁ : ∀ v₁, (Matrix.fromCols (A₁ v₁) (B₁ v₁)).rank = Fintype.card (G₁.IncidHalfEdge v₁))
    (hherm₁ : ∀ v₁, (A₁ v₁ * (B₁ v₁)ᴴ).IsHermitian)
    {A₂ B₂ : ∀ v₂ : V₂, Matrix (G₂.IncidHalfEdge v₂) (G₂.IncidHalfEdge v₂) ℂ}
    (hrank₂ : ∀ v₂, (Matrix.fromCols (A₂ v₂) (B₂ v₂)).rank = Fintype.card (G₂.IncidHalfEdge v₂))
    (hherm₂ : ∀ v₂, (A₂ v₂ * (B₂ v₂)ᴴ).IsHermitian) {k : ℝ} (hk : 0 < k) :
    let G := disjointUnionMetricGraph G₁ G₂
    let A : ∀ v : V₁ ⊕ V₂, Matrix (G.IncidHalfEdge v) (G.IncidHalfEdge v) ℂ := fun
      | .inl v₁ => (A₁ v₁).reindex (disjointUnionIncidHalfEdgeEquivLeft G₁ G₂ v₁)
          (disjointUnionIncidHalfEdgeEquivLeft G₁ G₂ v₁)
      | .inr v₂ => (A₂ v₂).reindex (disjointUnionIncidHalfEdgeEquivRight G₁ G₂ v₂)
          (disjointUnionIncidHalfEdgeEquivRight G₁ G₂ v₂)
    let B : ∀ v : V₁ ⊕ V₂, Matrix (G.IncidHalfEdge v) (G.IncidHalfEdge v) ℂ := fun
      | .inl v₁ => (B₁ v₁).reindex (disjointUnionIncidHalfEdgeEquivLeft G₁ G₂ v₁)
          (disjointUnionIncidHalfEdgeEquivLeft G₁ G₂ v₁)
      | .inr v₂ => (B₂ v₂).reindex (disjointUnionIncidHalfEdgeEquivRight G₁ G₂ v₂)
          (disjointUnionIncidHalfEdgeEquivRight G₁ G₂ v₂)
    have hrank : ∀ v, (Matrix.fromCols (A v) (B v)).rank = Fintype.card (G.IncidHalfEdge v) := fun
      | .inl v₁ => fromCols_reindex_rank_eq_card (hrank₁ v₁)
          (disjointUnionIncidHalfEdgeEquivLeft G₁ G₂ v₁)
      | .inr v₂ => fromCols_reindex_rank_eq_card (hrank₂ v₂)
          (disjointUnionIncidHalfEdgeEquivRight G₁ G₂ v₂)
    have hherm : ∀ v, (A v * (B v)ᴴ).IsHermitian := fun
      | .inl v₁ => isHermitian_reindex_mul_conjTranspose (hherm₁ v₁)
          (disjointUnionIncidHalfEdgeEquivLeft G₁ G₂ v₁)
      | .inr v₂ => isHermitian_reindex_mul_conjTranspose (hherm₂ v₂)
          (disjointUnionIncidHalfEdgeEquivRight G₁ G₂ v₂)
    graphScattering hrank hherm hk =
      orthoBlockDiag (sumRightSubspace Ray₁ Ray₂)
        ((sumLeftEquiv Ray₁ Ray₂).symm.trans
          ((graphScattering hrank₁ hherm₁ hk).trans (sumLeftEquiv Ray₁ Ray₂)))
        ((sumRightEquiv Ray₁ Ray₂).symm.trans
          ((graphScattering hrank₂ hherm₂ hk).trans (sumRightEquiv Ray₁ Ray₂))) := by
  intro G A B hrank hherm; ext1 b
  let b₁ : EuclideanSpace ℂ Ray₁ := WithLp.toLp 2 (fun r₁ ↦ b (.inl r₁))
  let b₂ : EuclideanSpace ℂ Ray₂ := WithLp.toLp 2 (fun r₂ ↦ b (.inr r₂))
  let a₁ := graphScattering hrank₁ hherm₁ hk b₁; let a₂ := graphScattering hrank₂ hherm₂ hk b₂
  set a : EuclideanSpace ℂ (Ray₁ ⊕ Ray₂) := (sumLeftEquiv Ray₁ Ray₂ a₁ : _) +
    (sumRightEquiv Ray₁ Ray₂ a₂ : _)
  have hb_split : b = (sumLeftEquiv Ray₁ Ray₂ b₁ : _) + (sumRightEquiv Ray₁ Ray₂ b₂ : _) := by
    ext s; cases s <;> simp [b₁, b₂]
  have hrhs : orthoBlockDiag (sumRightSubspace Ray₁ Ray₂)
      ((sumLeftEquiv Ray₁ Ray₂).symm.trans
        ((graphScattering hrank₁ hherm₁ hk).trans (sumLeftEquiv Ray₁ Ray₂)))
      ((sumRightEquiv Ray₁ Ray₂).symm.trans
        ((graphScattering hrank₂ hherm₂ hk).trans (sumRightEquiv Ray₁ Ray₂))) b = a := by
    conv_lhs => rw [hb_split]; rw [orthoBlockDiag_apply_add]; simp [a, a₁, a₂]
  rw [hrhs]
  obtain ⟨a₁_out, b₁_out, a₁_in, b₁_in, hbc₁, hcont₁⟩ :=
    (graphScattering_eq_iff_exists_helmholtz hrank₁ hherm₁ hk b₁ a₁).mp rfl
  obtain ⟨a₂_out, b₂_out, a₂_in, b₂_in, hbc₂, hcont₂⟩ :=
    (graphScattering_eq_iff_exists_helmholtz hrank₂ hherm₂ hk b₂ a₂).mp rfl
  refine (graphScattering_eq_iff_exists_helmholtz hrank hherm hk b a).mpr
    ⟨Sum.elim a₁_out a₂_out, Sum.elim b₁_out b₂_out, Sum.elim a₁_in a₂_in,
      Sum.elim b₁_in b₂_in, fun v ↦ ?_, fun e x ↦ ?_⟩
  · cases v with
    | inl v₁ =>
      have ha : (fun r₁ ↦ a (.inl r₁)) = a₁ := funext fun r₁ ↦ by simp [a]
      exact starScattering_bc_reindex (disjointUnionIncidHalfEdgeEquivLeft G₁ G₂ v₁).symm
        (fun h ↦ by simpa [ha] using
          halfEdgeVec_disjointUnion_left G₁ G₂ a a₁_out a₁_in a₂_out a₂_in h)
        (fun h ↦ halfEdgeVec_disjointUnion_left G₁ G₂ b b₁_out b₁_in b₂_out b₂_in h) (hbc₁ v₁)
    | inr v₂ =>
      have ha : (fun r₂ ↦ a (.inr r₂)) = a₂ := funext fun r₂ ↦ by simp [a]
      exact starScattering_bc_reindex (disjointUnionIncidHalfEdgeEquivRight G₁ G₂ v₂).symm
        (fun h ↦ by simpa [ha] using
          halfEdgeVec_disjointUnion_right G₁ G₂ a a₁_out a₁_in a₂_out a₂_in h)
        (fun h ↦ halfEdgeVec_disjointUnion_right G₁ G₂ b b₁_out b₁_in b₂_out b₂_in h) (hbc₂ v₂)
  · cases e with | inl e₁ => exact hcont₁ e₁ x | inr e₂ => exact hcont₂ e₂ x

end DisconnectedAndCompact

end Papers.arxiv_2407_19536
