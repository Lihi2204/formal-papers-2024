module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Palle E. T. Jorgensen, James Tian, "From
   Classical to Quantum: Polymorphisms in Non-Commutative Probability", arXiv:2407.11846 (v1),
   https://arxiv.org/abs/2407.11846. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorDilation.OperatorKernel
public import PaperLib.Analysis.OperatorIdeal.LindbladSemigroup.CompletelyPositive
public import PaperLib.Analysis.PositiveTrace

import Mathlib.Analysis.Convex.Basic
import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Compact
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt
import TauCeti.Analysis.OperatorIdeal.Family.DixmierTrace.Basic

/-!
# Operator-Valued Kernels and State-Expected Polymorphisms (`arXiv:2407.11846v1`)

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
Section 5.2 of Palle E. T. Jorgensen and James Tian, *"From Classical to Quantum: Polymorphisms in
Non-Commutative Probability"* (`arXiv:2407.11846v1`, `qpoly.tex`).

## Mathematical Overview

1. **State-expected scalar kernels and kernel polymorphisms**: for a trace-class operator
   `ρ : TraceClassEnd H` and an `ℒ(H)`-valued kernel `K : Matrix S S (H →L[ℂ] H)`, the
   sliced scalar kernel `stateExpectedKernel ρ K` has entries `(ρ ∘L K s t).operatorTrace`. When
   `K` is positive semidefinite and `ρ` is positive trace-class, `stateExpectedKernel ρ K` is a
   scalar positive semidefinite kernel.
2. **Universal two-state linkage vs. one-dimensional obstruction**: for any two scalar positive
   semidefinite kernels `c₁, c₂ : Matrix S S ℂ`, the orthogonal rank-one construction
   `K = c₁ ⊗ |a⟩⟨a| + c₂ ⊗ |b⟩⟨b|` on any Hilbert space with orthogonal unit vectors `a ⊥ b` (and
   in particular on `EuclideanSpace ℂ (Fin 2)`) satisfies `c₁ = Tr(ρ₁ K)` and `c₂ = Tr(ρ₂ K)` with
   pure density states `ρ₁ = |a⟩⟨a|` and `ρ₂ = |b⟩⟨b|`. By contrast, on `H = ℂ`, any two state
   slices of the same `K` satisfy `Tr(ρ₂) • c₁ = Tr(ρ₁) • c₂`, obstructing linkage of
   non-proportional positive semidefinite kernels.
3. **Representable scalar kernel sets `SVK(K)` and `SVK(ρ)`**: for fixed `K`, `svkOfKernel K` is
   convex (and nonempty when `Nontrivial H`), contained in `{c | c.PosSemidef}` when `K.PosSemidef`;
   for any fixed density state `ρ`, `svkOfState ρ = {c : Matrix S S ℂ | c.PosSemidef}`.
4. **Finite-rank compactness, spectral rank-one expansion, and scalarization RKHS**: compact
   operators are precisely operator-norm limits of finite-rank operators, every trace-class operator
   is compact, positive trace-class operators expand `stateExpectedKernel ρ K` as an eigenvalue
   series of `OperatorDilation.scalarizeKernel K` (and inner products in the scalarized RKHS via
   `OperatorDilation.scalarizeKernelUnitEquiv`), and `ℒ(H)`-valued positive semidefinite kernels
   correspond bijectively to bounded sesquilinear scalar positive semidefinite kernels on `S × H`.

## Main declarations

- `Papers.arxiv_2407_11846.stateExpectedKernel`,
  `Papers.arxiv_2407_11846.stateExpectedKernel_def`,
  `Papers.arxiv_2407_11846.stateExpectedKernel_apply`,
  `Papers.arxiv_2407_11846.stateExpectedKernel_traceClassRankOne`,
  `Papers.arxiv_2407_11846.posSemidef_stateExpectedKernel`,
  `Papers.arxiv_2407_11846.IsKernelPolymorphism`,
  `Papers.arxiv_2407_11846.IsNormalizedKernelPolymorphism`:
  state-expected scalar kernels, positivity preservation, and kernel polymorphism predicates.
- `Papers.arxiv_2407_11846.orthogonalRankOneKernel`,
  `Papers.arxiv_2407_11846.isNormalizedKernelPolymorphism_orthogonalRankOneKernel`,
  `Papers.arxiv_2407_11846.exists_kernelPolymorphism_of_posSemidef`,
  `Papers.arxiv_2407_11846.stateExpectedKernel_complex_proportional`,
  `Papers.arxiv_2407_11846.not_exists_kernelPolymorphism_complex_bool`:
  universal orthogonal rank-one linkage and one-dimensional proportionality obstruction.
- `Papers.arxiv_2407_11846.svkOfKernel`, `Papers.arxiv_2407_11846.convex_svkOfKernel`,
  `Papers.arxiv_2407_11846.svkOfKernel_nonempty`,
  `Papers.arxiv_2407_11846.svkOfKernel_subset_posSemidef`,
  `Papers.arxiv_2407_11846.svkOfState`, `Papers.arxiv_2407_11846.svkOfState_eq_posSemidef`,
  `Papers.arxiv_2407_11846.exists_common_kernel_linking_posSemidef`:
  geometry and exact characterization of `SVK(K)` and `SVK(ρ)`.
- `Papers.arxiv_2407_11846.isCompactOperator_iff_tendsto_finiteRange`,
  `Papers.arxiv_2407_11846.isCompactOperator_traceClassEnd`,
  `Papers.arxiv_2407_11846.exists_spectral_expansion_stateExpectedKernel`,
  `Papers.arxiv_2407_11846.posSemidef_scalarizeKernel_iff_op`,
  `Papers.arxiv_2407_11846.existsUnique_operatorKernel_of_scalarKernel`,
  `Papers.arxiv_2407_11846.scalarizeKernel_rkhs_unitaryEquiv`,
  `Papers.arxiv_2407_11846.exists_qubit_kernelPolymorphism_witness`:
  compact finite-rank approximation, spectral expansion via `scalarizeKernel`, RKHS unitary
  equivalence, and concrete qubit witness.

## Source correspondence

Corresponds to Section 5.2 (lines 659–723) of `qpoly.tex`
(`arXiv:2407.11846v1`):
- Lines 665–673: `stateExpectedKernel`, `posSemidef_stateExpectedKernel`, `IsKernelPolymorphism`,
  and `IsNormalizedKernelPolymorphism`.
- Lines 676–689 (Lemma 5.1 and proof): `orthogonalRankOneKernel`,
  `isNormalizedKernelPolymorphism_orthogonalRankOneKernel`,
  `exists_kernelPolymorphism_of_posSemidef`, `stateExpectedKernel_complex_proportional`, and
  `not_exists_kernelPolymorphism_complex_bool`.
- Lines 691–701 (`SVK(K)`, `SVK(ρ)`, and transitivity via `(K, ρ)`): `svkOfKernel`,
  `convex_svkOfKernel`, `svkOfState`, `svkOfState_eq_posSemidef`, and
  `exists_common_kernel_linking_posSemidef`.
- Lines 702–723 (Observations 5.2(1)–(2) and RKHS questions):
  `isCompactOperator_iff_tendsto_finiteRange`, `isCompactOperator_traceClassEnd`,
  `exists_spectral_expansion_stateExpectedKernel`, `posSemidef_scalarizeKernel_iff_op`,
  `existsUnique_operatorKernel_of_scalarKernel`, and `scalarizeKernel_rkhs_unitaryEquiv`.

## Formalization Notes

None.
-/

public section

open Filter Function Topology OperatorDilation PaperLib.OperatorIdeal
open scoped InnerProduct InnerProductSpace ENNReal NNReal ComplexOrder ComplexConjugate Matrix
open scoped PaperLib.OperatorIdeal

namespace Papers.arxiv_2407_11846

/-! ### Compact finite-rank approximation and trace-class spectral expansion -/

section CompactAndSpectral

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Bounded operators on a complex Hilbert space are compact if and only if they are operator-norm
limits of sequences of finite-rank operators. -/
theorem isCompactOperator_iff_tendsto_finiteRange (T : H →L[ℂ] H) :
    IsCompactOperator T ↔
      ∃ R : ℕ → H →L[ℂ] H,
        (∀ n, (R n : H →ₗ[ℂ] H).HasFiniteRange) ∧ Tendsto R atTop (𝓝 T) := by
  constructor
  · intro hT
    obtain ⟨R, hR, hRT⟩ :=
      ContinuousLinearMap.tendsto_singularValue_nhds_zero_iff.mp hT.tendsto_singularValue
    refine ⟨R, fun n ↦ ?_, hRT⟩
    have hfin : Module.Finite ℂ (LinearMap.range (R n : H →ₗ[ℂ] H)) :=
      Module.rank_lt_aleph0_iff.mp ((hR n).trans_lt Cardinal.natCast_lt_aleph0)
    exact Module.Finite.iff_fg.mp hfin
  · rintro ⟨R, hR, hRT⟩
    exact isCompactOperator_of_tendsto hRT (Filter.Eventually.of_forall fun n ↦
      (hR n).isCompactOperator)

/-- Every trace-class operator on a complex Hilbert space is compact. -/
theorem isCompactOperator_traceClassEnd (ρ : TraceClassEnd H) :
    IsCompactOperator ρ.toContinuousLinearMap := by
  have hmem := ρ.mem_finiteSubmodule
  rw [TauCeti.OperatorGauge.mem_finiteSubmodule,
    TauCeti.OperatorIdealFamily.operatorGauge_apply,
    TauCeti.OperatorIdealFamily.gauge_traceClass, lt_top_iff_ne_top] at hmem
  exact ρ.toContinuousLinearMap.isCompactOperator_of_nuclearENorm_ne_top hmem

/-- Every positive trace-class operator `ρ` admits a countable orthonormal eigenvector family `u`
with strictly positive summable eigenvalues `ev` such that `∑' r, (ev r : ℂ) • |u r⟩⟨u r| = ρ` in
the trace-norm topology of `TraceClassEnd H`. -/
theorem exists_traceClass_spectral_hasSum {ρ : TraceClassEnd H}
    (hρ : IsTraceClassPositive ρ) :
    ∃ (ι : Type u) (u : ι → H) (ev : ι → ℝ),
      Countable ι ∧
      Orthonormal ℂ u ∧
      (∀ r, 0 < ev r) ∧
      Summable ev ∧
      HasSum (fun r ↦ (ev r : ℂ) • traceClassRankOne (u r) (u r)) ρ := by
  have hnonneg : 0 ≤ ρ.toContinuousLinearMap := isTraceClassPositive_iff_nonneg.mp hρ
  obtain ⟨ι, u, ev, hcount, hu, hev_pos, _, _, _, hsum_op, _, _⟩ :=
    ContinuousLinearMap.exists_countable_orthonormal_hasSum_rankOne_of_isCompact_nonneg hnonneg
      (isCompactOperator_traceClassEnd ρ)
  have hsum_ev : Summable ev :=
    ContinuousLinearMap.summable_eigenvalues_of_hasSum_rankOne hu hsum_op ρ.mem_finiteSubmodule
  let f : ι → TraceClassEnd H := fun r ↦
    (ev r : ℂ) • traceClassRankOne (u r) (u r)
  have hnorm : (fun r ↦ ‖f r‖) = ev := by
    ext r
    dsimp only [f]
    rw [norm_smul, norm_traceClassRankOne, hu.1 r, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (hev_pos r).le, mul_one]
  have hf_sum : Summable f := Summable.of_norm (hnorm.symm ▸ hsum_ev)
  have heq : (∑' r, f r) = ρ := by
    apply TauCeti.OperatorGauge.Carrier.ext
    ext x
    let evL : (H →L[ℂ] H) →L[ℂ] H := ContinuousLinearMap.apply ℂ H x
    have h1 : HasSum (fun r ↦ (f r).toContinuousLinearMap x)
        ((∑' r, f r).toContinuousLinearMap x) := by
      simpa only [evL, ContinuousLinearMap.comp_apply,
        TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply,
        ContinuousLinearMap.apply_apply] using
        (evL.comp (TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL _)).hasSum hf_sum.hasSum
    have h2 : HasSum (fun r ↦ (f r).toContinuousLinearMap x) (ρ.toContinuousLinearMap x) := by
      refine (evL.hasSum hsum_op).congr_fun fun r ↦ ?_
      simp [evL, f]
    exact h1.unique h2
  exact ⟨ι, u, ev, hcount, hu, hev_pos, hsum_ev, heq ▸ hf_sum.hasSum⟩

end CompactAndSpectral

/-! ### State-expected scalar kernels and kernel polymorphisms -/

section StateExpectedKernel

universe u v

variable {S : Type u} {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Scalar kernel `c(s, t) = Tr(ρ K(s, t))` induced on `S × S` by slicing an `ℒ(H)`-valued kernel
`K` against a trace-class operator `ρ`. -/
noncomputable def stateExpectedKernel (ρ : TraceClassEnd H)
    (K : Matrix S S (H →L[ℂ] H)) : Matrix S S ℂ :=
  Matrix.of fun s t ↦ (ρ.toContinuousLinearMap ∘L K s t).operatorTrace

/-- Definitional characterization of `stateExpectedKernel`. -/
theorem stateExpectedKernel_def (ρ : TraceClassEnd H) (K : Matrix S S (H →L[ℂ] H)) :
    stateExpectedKernel ρ K =
      Matrix.of fun s t ↦ (ρ.toContinuousLinearMap ∘L K s t).operatorTrace := by
  rfl

/-- Entrywise formula for `stateExpectedKernel ρ K`. -/
@[simp]
theorem stateExpectedKernel_apply (ρ : TraceClassEnd H) (K : Matrix S S (H →L[ℂ] H))
    (s t : S) :
    stateExpectedKernel ρ K s t = (ρ.toContinuousLinearMap ∘L K s t).operatorTrace := by
  rfl

/-- Representation of `stateExpectedKernel ρ K s t` via the continuous linear trace functional
`TauCeti.traceClassTraceCLM` and right bimodule action `mulRightCLM`. -/
theorem stateExpectedKernel_apply_eq_traceClassTraceCLM (ρ : TraceClassEnd H)
    (K : Matrix S S (H →L[ℂ] H)) (s t : S) :
    stateExpectedKernel ρ K s t =
      TauCeti.traceClassTraceCLM ℂ H (mulRightCLM (K s t) ρ) := by
  rw [stateExpectedKernel_apply, TauCeti.traceClassTraceCLM_apply,
    toContinuousLinearMap_mulRightCLM]

/-- Slicing against the zero trace-class operator yields the zero scalar kernel. -/
@[simp]
theorem stateExpectedKernel_zero_left (K : Matrix S S (H →L[ℂ] H)) :
    stateExpectedKernel (0 : TraceClassEnd H) K = 0 := by
  ext s t
  rw [stateExpectedKernel_apply_eq_traceClassTraceCLM]
  simp

/-- Additivity of `stateExpectedKernel` in the trace-class state argument. -/
theorem stateExpectedKernel_add_left (ρ₁ ρ₂ : TraceClassEnd H)
    (K : Matrix S S (H →L[ℂ] H)) :
    stateExpectedKernel (ρ₁ + ρ₂) K = stateExpectedKernel ρ₁ K + stateExpectedKernel ρ₂ K := by
  ext s t
  rw [Matrix.add_apply, stateExpectedKernel_apply_eq_traceClassTraceCLM,
    stateExpectedKernel_apply_eq_traceClassTraceCLM,
    stateExpectedKernel_apply_eq_traceClassTraceCLM, map_add, map_add]

/-- Complex scalar homogeneity of `stateExpectedKernel` in the trace-class state argument. -/
theorem stateExpectedKernel_smul_left (c : ℂ) (ρ : TraceClassEnd H)
    (K : Matrix S S (H →L[ℂ] H)) :
    stateExpectedKernel (c • ρ) K = c • stateExpectedKernel ρ K := by
  ext s t
  rw [Matrix.smul_apply, stateExpectedKernel_apply_eq_traceClassTraceCLM,
    stateExpectedKernel_apply_eq_traceClassTraceCLM, map_smul, map_smul, smul_eq_mul]

/-- Real scalar homogeneity of `stateExpectedKernel` in the trace-class state argument. -/
theorem stateExpectedKernel_real_smul_left (a : ℝ) (ρ : TraceClassEnd H)
    (K : Matrix S S (H →L[ℂ] H)) :
    stateExpectedKernel (a • ρ) K = a • stateExpectedKernel ρ K := by
  ext s t
  change stateExpectedKernel ((a : ℂ) • ρ) K s t = (a : ℂ) * stateExpectedKernel ρ K s t
  rw [stateExpectedKernel_smul_left]
  rfl

/-- Slicing an operator-valued kernel `K` against a rank-one operator `|v⟩⟨u|` evaluates the matrix
element `⟪u, K s t v⟫_ℂ`. -/
theorem stateExpectedKernel_traceClassRankOne (v u : H) (K : Matrix S S (H →L[ℂ] H)) (s t : S) :
    stateExpectedKernel (traceClassRankOne v u) K s t = ⟪u, K s t v⟫_ℂ := by
  have hcomp : (traceClassRankOne v u).toContinuousLinearMap ∘L K s t =
      InnerProductSpace.rankOne ℂ v ((K s t).adjoint u) := by
    ext x
    simp [toContinuousLinearMap_traceClassRankOne, InnerProductSpace.rankOne_apply,
      ContinuousLinearMap.adjoint_inner_left]
  rw [stateExpectedKernel_apply, hcomp, ContinuousLinearMap.operatorTrace_rankOne,
    ContinuousLinearMap.adjoint_inner_left]

/-- Spectral rank-one expansion of `stateExpectedKernel ρ K` for any positive trace-class operator
`ρ`: there exists a countable orthonormal family `u` with positive summable eigenvalues `ev` such
that `stateExpectedKernel ρ K s t = ∑' r, (ev r : ℂ) * scalarizeKernel K (s, u r) (t, u r)`. -/
theorem exists_spectral_expansion_stateExpectedKernel {ρ : TraceClassEnd H}
    (hρ : IsTraceClassPositive ρ) (K : Matrix S S (H →L[ℂ] H)) :
    ∃ (ι : Type v) (u : ι → H) (ev : ι → ℝ),
      Countable ι ∧
      Orthonormal ℂ u ∧
      (∀ r, 0 < ev r) ∧
      Summable ev ∧
      HasSum (fun r ↦ (ev r : ℂ) • traceClassRankOne (u r) (u r)) ρ ∧
      ∀ s t : S,
        HasSum (fun r ↦ (ev r : ℂ) * scalarizeKernel K (s, u r) (t, u r))
          (stateExpectedKernel ρ K s t) ∧
        stateExpectedKernel ρ K s t =
          ∑' r, (ev r : ℂ) * scalarizeKernel K (s, u r) (t, u r) := by
  obtain ⟨ι, u, ev, hcount, hu, hev_pos, hsum_ev, hsum_ρ⟩ := exists_traceClass_spectral_hasSum hρ
  refine ⟨ι, u, ev, hcount, hu, hev_pos, hsum_ev, hsum_ρ, fun s t ↦ ?_⟩
  let L : TraceClassEnd H →L[ℂ] ℂ :=
    (TauCeti.traceClassTraceCLM ℂ H).comp (mulRightCLM (K s t))
  have hL : HasSum (fun r ↦ L ((ev r : ℂ) • traceClassRankOne (u r) (u r))) (L ρ) :=
    L.hasSum hsum_ρ
  have hterm : (fun r ↦ L ((ev r : ℂ) • traceClassRankOne (u r) (u r))) =
      fun r ↦ (ev r : ℂ) * scalarizeKernel K (s, u r) (t, u r) := by
    ext r
    simp only [L, ContinuousLinearMap.comp_apply, map_smul, smul_eq_mul,
      ← stateExpectedKernel_apply_eq_traceClassTraceCLM, stateExpectedKernel_traceClassRankOne,
      scalarizeKernel_apply]
  have hval : L ρ = stateExpectedKernel ρ K s t :=
    (stateExpectedKernel_apply_eq_traceClassTraceCLM ρ K s t).symm
  rw [hterm, hval] at hL
  exact ⟨hL, hL.tsum_eq.symm⟩

private lemma complex_nonneg_of_hasSum {ι : Type*} {f : ι → ℂ} {z : ℂ} (hsum : HasSum f z)
    (hf : ∀ i, (0 : ℂ) ≤ f i) : (0 : ℂ) ≤ z := by
  rw [Complex.nonneg_iff]
  have hre : HasSum (fun i ↦ (f i).re) z.re := Complex.reCLM.hasSum hsum
  have him : HasSum (fun i ↦ (f i).im) z.im := Complex.imCLM.hasSum hsum
  have him0 : (fun i ↦ (f i).im) = fun _ ↦ 0 :=
    funext fun i ↦ ((Complex.nonneg_iff.mp (hf i)).2).symm
  rw [him0] at him
  exact ⟨ge_of_tendsto' hre fun s ↦ Finset.sum_nonneg fun i _ ↦ (Complex.nonneg_iff.mp (hf i)).1,
    (him.unique hasSum_zero).symm⟩

/-- Slicing a positive semidefinite `ℒ(H)`-valued kernel `K` against a positive trace-class
operator `ρ` yields a scalar positive semidefinite kernel on `S × S`. -/
theorem posSemidef_stateExpectedKernel {ρ : TraceClassEnd H}
    {K : Matrix S S (H →L[ℂ] H)} (hρ : IsTraceClassPositive ρ) (hK : K.PosSemidef) :
    (stateExpectedKernel ρ K).PosSemidef := by
  obtain ⟨ι, u, ev, _, _, hev_pos, _, _, hspec⟩ :=
    exists_spectral_expansion_stateExpectedKernel hρ K
  have hscal : (scalarizeKernel K).PosSemidef := (posSemidef_scalarizeKernel_iff K).mpr hK
  have hsub : ∀ r : ι, ((scalarizeKernel K).submatrix (fun s : S ↦ (s, u r))
      (fun s : S ↦ (s, u r))).PosSemidef := fun r ↦ hscal.submatrix (fun s ↦ (s, u r))
  refine ⟨?_, fun f ↦ ?_⟩
  · ext s t
    rw [Matrix.conjTranspose_apply, stateExpectedKernel_apply_eq_traceClassTraceCLM,
      stateExpectedKernel_apply_eq_traceClassTraceCLM, ← starRingEnd_apply, starRingEnd_apply,
      ← traceClassTraceCLM_adjoint]
    have hadj : traceClassAdjointLIE (mulRightCLM (K t s) ρ) =
        mulLeftCLM (K s t) ρ := by
      apply TauCeti.OperatorGauge.Carrier.ext
      rw [toContinuousLinearMap_traceClassAdjointLIE,
        toContinuousLinearMap_mulRightCLM, toContinuousLinearMap_mulLeftCLM,
        ContinuousLinearMap.adjoint_comp, ← ContinuousLinearMap.star_eq_adjoint (K t s),
        hK.isHermitian.apply s t]
      have hρ_adj : ContinuousLinearMap.adjoint ρ.toContinuousLinearMap =
          ρ.toContinuousLinearMap := by
        rw [← toContinuousLinearMap_traceClassAdjointLIE, hρ.adjoint_eq]
      rw [hρ_adj]
    rw [hadj, traceClassTraceCLM_mulLeft_eq_mulRight]
  · simp only [Finsupp.sum]
    have hsum_quad : HasSum
        (fun r ↦ ∑ s ∈ f.support, ∑ t ∈ f.support,
          (ev r : ℂ) * (star (f s) * scalarizeKernel K (s, u r) (t, u r) * f t))
        (∑ s ∈ f.support, ∑ t ∈ f.support,
          star (f s) * stateExpectedKernel ρ K s t * f t) := by
      refine hasSum_sum fun s _ ↦ hasSum_sum fun t _ ↦ ?_
      have hst := ((hspec s t).1.mul_left (star (f s))).mul_right (f t)
      refine hst.congr_fun fun r ↦ ?_
      ring
    refine complex_nonneg_of_hasSum hsum_quad fun r ↦ ?_
    have hquad_r : (0 : ℂ) ≤ f.sum fun s a ↦ f.sum fun t b ↦
        star a * ((scalarizeKernel K).submatrix (fun x ↦ (x, u r))
          (fun x ↦ (x, u r))) s t * b := (hsub r).2 f
    have hev_c : (0 : ℂ) ≤ (ev r : ℂ) := Complex.nonneg_iff.mpr ⟨(hev_pos r).le, rfl⟩
    have hmul_eq : (∑ s ∈ f.support, ∑ t ∈ f.support,
        (ev r : ℂ) * (star (f s) * scalarizeKernel K (s, u r) (t, u r) * f t)) =
        (ev r : ℂ) * (f.sum fun s a ↦ f.sum fun t b ↦
          star a * ((scalarizeKernel K).submatrix (fun x ↦ (x, u r))
            (fun x ↦ (x, u r))) s t * b) := by
      simp only [Finsupp.sum, Matrix.submatrix_apply, Finset.mul_sum]
    rw [hmul_eq]
    exact mul_nonneg hev_c hquad_r

/-- An `ℒ(H)`-valued kernel `K` together with positive trace-class operators `ρ₁, ρ₂` forms a
**kernel polymorphism** between two scalar kernels `c₁, c₂ : Matrix S S ℂ` when `K` is positive
semidefinite and slicing `K` against `ρ₁` and `ρ₂` recovers `c₁` and `c₂`. -/
def IsKernelPolymorphism (K : Matrix S S (H →L[ℂ] H)) (ρ₁ ρ₂ : TraceClassEnd H)
    (c₁ c₂ : Matrix S S ℂ) : Prop :=
  K.PosSemidef ∧ IsTraceClassPositive ρ₁ ∧ IsTraceClassPositive ρ₂ ∧
    stateExpectedKernel ρ₁ K = c₁ ∧ stateExpectedKernel ρ₂ K = c₂

/-- Definitional characterization of `IsKernelPolymorphism`. -/
theorem isKernelPolymorphism_def (K : Matrix S S (H →L[ℂ] H)) (ρ₁ ρ₂ : TraceClassEnd H)
    (c₁ c₂ : Matrix S S ℂ) :
    IsKernelPolymorphism K ρ₁ ρ₂ c₁ c₂ =
      (K.PosSemidef ∧ IsTraceClassPositive ρ₁ ∧ IsTraceClassPositive ρ₂ ∧
        stateExpectedKernel ρ₁ K = c₁ ∧ stateExpectedKernel ρ₂ K = c₂) := by
  rfl

/-- Characterization of `IsKernelPolymorphism`. -/
@[simp]
theorem isKernelPolymorphism_iff (K : Matrix S S (H →L[ℂ] H)) (ρ₁ ρ₂ : TraceClassEnd H)
    (c₁ c₂ : Matrix S S ℂ) :
    IsKernelPolymorphism K ρ₁ ρ₂ c₁ c₂ ↔
      K.PosSemidef ∧ IsTraceClassPositive ρ₁ ∧ IsTraceClassPositive ρ₂ ∧
        stateExpectedKernel ρ₁ K = c₁ ∧ stateExpectedKernel ρ₂ K = c₂ := by
  rfl

/-- Normalized-state variant of `IsKernelPolymorphism` in which `ρ₁` and `ρ₂` are quantum density
states (`IsDensityState`). -/
def IsNormalizedKernelPolymorphism (K : Matrix S S (H →L[ℂ] H)) (ρ₁ ρ₂ : TraceClassEnd H)
    (c₁ c₂ : Matrix S S ℂ) : Prop :=
  K.PosSemidef ∧ IsDensityState ρ₁ ∧ IsDensityState ρ₂ ∧
    stateExpectedKernel ρ₁ K = c₁ ∧ stateExpectedKernel ρ₂ K = c₂

/-- Definitional characterization of `IsNormalizedKernelPolymorphism`. -/
theorem isNormalizedKernelPolymorphism_def (K : Matrix S S (H →L[ℂ] H))
    (ρ₁ ρ₂ : TraceClassEnd H) (c₁ c₂ : Matrix S S ℂ) :
    IsNormalizedKernelPolymorphism K ρ₁ ρ₂ c₁ c₂ =
      (K.PosSemidef ∧ IsDensityState ρ₁ ∧ IsDensityState ρ₂ ∧
        stateExpectedKernel ρ₁ K = c₁ ∧ stateExpectedKernel ρ₂ K = c₂) := by
  rfl

/-- Characterization of `IsNormalizedKernelPolymorphism`. -/
@[simp]
theorem isNormalizedKernelPolymorphism_iff (K : Matrix S S (H →L[ℂ] H))
    (ρ₁ ρ₂ : TraceClassEnd H) (c₁ c₂ : Matrix S S ℂ) :
    IsNormalizedKernelPolymorphism K ρ₁ ρ₂ c₁ c₂ ↔
      K.PosSemidef ∧ IsDensityState ρ₁ ∧ IsDensityState ρ₂ ∧
        stateExpectedKernel ρ₁ K = c₁ ∧ stateExpectedKernel ρ₂ K = c₂ := by
  rfl

/-- Every normalized kernel polymorphism is a kernel polymorphism, and both target scalar kernels
`c₁` and `c₂` of any kernel polymorphism are positive semidefinite. -/
theorem IsNormalizedKernelPolymorphism.toIsKernelPolymorphism {K : Matrix S S (H →L[ℂ] H)}
    {ρ₁ ρ₂ : TraceClassEnd H} {c₁ c₂ : Matrix S S ℂ}
    (h : IsNormalizedKernelPolymorphism K ρ₁ ρ₂ c₁ c₂) :
    IsKernelPolymorphism K ρ₁ ρ₂ c₁ c₂ := by
  rw [isNormalizedKernelPolymorphism_iff] at h
  rw [isKernelPolymorphism_iff]
  exact ⟨h.1, (isDensityState_iff.mp h.2.1).1, (isDensityState_iff.mp h.2.2.1).1,
    h.2.2.2.1, h.2.2.2.2⟩

/-- Both scalar marginals of a kernel polymorphism are positive semidefinite. -/
theorem IsKernelPolymorphism.posSemidef_marginals {K : Matrix S S (H →L[ℂ] H)}
    {ρ₁ ρ₂ : TraceClassEnd H} {c₁ c₂ : Matrix S S ℂ}
    (h : IsKernelPolymorphism K ρ₁ ρ₂ c₁ c₂) :
    c₁.PosSemidef ∧ c₂.PosSemidef := by
  rw [isKernelPolymorphism_iff] at h
  exact ⟨h.2.2.2.1 ▸ posSemidef_stateExpectedKernel h.2.1 h.1,
    h.2.2.2.2 ▸ posSemidef_stateExpectedKernel h.2.2.1 h.1⟩

end StateExpectedKernel

/-! ### Universal orthogonal rank-one linkage vs. 1D proportionality obstruction -/

section LinkageAndSharpness

universe u v

variable {S : Type u} {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Tensoring a scalar positive semidefinite kernel `c` with a positive operator `T : H →L[ℂ] H`
(`0 ≤ T`) produces an `ℒ(H)`-valued positive semidefinite kernel `(s, t) ↦ c s t • T`. -/
theorem posSemidef_smul_operator {c : Matrix S S ℂ} (hc : c.PosSemidef) {T : H →L[ℂ] H}
    (hT : 0 ≤ T) :
    (Matrix.of fun s t ↦ c s t • T).PosSemidef := by
  rw [OperatorDilation.posSemidef_iff_forall_fin]
  intro n s h
  obtain ⟨A, hA⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp (hc.submatrix s)
  have hentry : ∀ i j : Fin n, c (s i) (s j) = ∑ k : Fin n, star (A k i) * A k j := fun i j ↦ by
    have hij := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M i j) hA
    simpa [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply] using hij
  have hsum :
      (∑ i : Fin n, ∑ j : Fin n,
        ⟪h i, ((Matrix.of fun s t ↦ c s t • T) (s i) (s j)) (h j)⟫_ℂ) =
      ∑ k : Fin n, ⟪∑ i : Fin n, A k i • h i, T (∑ j : Fin n, A k j • h j)⟫_ℂ := by
    calc (∑ i : Fin n, ∑ j : Fin n,
          ⟪h i, ((Matrix.of fun s t ↦ c s t • T) (s i) (s j)) (h j)⟫_ℂ)
        = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            star (A k i) * A k j * ⟪h i, T (h j)⟫_ℂ := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [Matrix.of_apply, _root_.smul_apply, inner_smul_right, hentry i j,
            Finset.sum_mul]
      _ = ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n,
            star (A k i) * A k j * ⟪h i, T (h j)⟫_ℂ :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
            star (A k i) * A k j * ⟪h i, T (h j)⟫_ℂ := Finset.sum_comm
      _ = ∑ k : Fin n, ⟪∑ i : Fin n, A k i • h i, T (∑ j : Fin n, A k j • h j)⟫_ℂ := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [sum_inner]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [map_sum, map_smul, inner_sum, inner_smul_left, inner_smul_right,
            starRingEnd_apply]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
  rw [hsum]
  exact Finset.sum_nonneg fun k _ ↦
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hT).inner_nonneg_right _

omit [CompleteSpace H] in
/-- Explicit orthogonal rank-one operator kernel `K(s, t) = c₁(s, t) |a⟩⟨a| + c₂(s, t) |b⟩⟨b|`
linking two scalar kernels `c₁` and `c₂`. -/
noncomputable def orthogonalRankOneKernel (c₁ c₂ : Matrix S S ℂ) (a b : H) :
    Matrix S S (H →L[ℂ] H) :=
  Matrix.of fun s t ↦
    c₁ s t • InnerProductSpace.rankOne ℂ a a + c₂ s t • InnerProductSpace.rankOne ℂ b b

omit [CompleteSpace H] in
/-- Definitional characterization of `orthogonalRankOneKernel`. -/
theorem orthogonalRankOneKernel_def (c₁ c₂ : Matrix S S ℂ) (a b : H) :
    orthogonalRankOneKernel c₁ c₂ a b =
      Matrix.of fun s t ↦
        c₁ s t • InnerProductSpace.rankOne ℂ a a + c₂ s t • InnerProductSpace.rankOne ℂ b b := by
  rfl

omit [CompleteSpace H] in
/-- Entrywise formula for `orthogonalRankOneKernel`. -/
@[simp]
theorem orthogonalRankOneKernel_apply (c₁ c₂ : Matrix S S ℂ) (a b : H) (s t : S) :
    orthogonalRankOneKernel c₁ c₂ a b s t =
      c₁ s t • InnerProductSpace.rankOne ℂ a a + c₂ s t • InnerProductSpace.rankOne ℂ b b := by
  rfl

/-- For any two scalar positive semidefinite kernels `c₁, c₂ : Matrix S S ℂ` and any orthogonal
unit vectors `a, b : H` (`‖a‖ = 1`, `‖b‖ = 1`, `⟪a, b⟫_ℂ = 0`), `orthogonalRankOneKernel c₁ c₂ a b`
and the pure states `|a⟩⟨a|`, `|b⟩⟨b|` form a normalized kernel polymorphism between `c₁` and
`c₂`. -/
theorem isNormalizedKernelPolymorphism_orthogonalRankOneKernel {c₁ c₂ : Matrix S S ℂ}
    (hc₁ : c₁.PosSemidef) (hc₂ : c₂.PosSemidef) {a b : H} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : ⟪a, b⟫_ℂ = 0) :
    IsNormalizedKernelPolymorphism (orthogonalRankOneKernel c₁ c₂ a b)
      (traceClassRankOne a a) (traceClassRankOne b b) c₁ c₂ := by
  have hpos_rank (v : H) : (0 : H →L[ℂ] H) ≤ InnerProductSpace.rankOne ℂ v v := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive,
      ← toContinuousLinearMap_traceClassRankOne, ← isTraceClassPositive_iff]
    exact isTraceClassPositive_traceClassRankOne_self v
  have hK_eq : orthogonalRankOneKernel c₁ c₂ a b =
      (Matrix.of fun s t ↦ c₁ s t • InnerProductSpace.rankOne ℂ a a) +
        Matrix.of fun s t ↦ c₂ s t • InnerProductSpace.rankOne ℂ b b := by
    ext s t v
    simp [orthogonalRankOneKernel_apply]
  have hK_psd : (orthogonalRankOneKernel c₁ c₂ a b).PosSemidef := by
    rw [hK_eq]
    exact (posSemidef_smul_operator hc₁ (hpos_rank a)).add
      (posSemidef_smul_operator hc₂ (hpos_rank b))
  have hba : ⟪b, a⟫_ℂ = 0 := by rw [← inner_conj_symm, hab, map_zero]
  rw [isNormalizedKernelPolymorphism_iff]
  refine ⟨hK_psd, isDensityState_traceClassRankOne ha,
    isDensityState_traceClassRankOne hb, ?_, ?_⟩
  · ext s t
    rw [stateExpectedKernel_traceClassRankOne, orthogonalRankOneKernel_apply]
    simp [InnerProductSpace.rankOne_apply, hba, ha]
  · ext s t
    rw [stateExpectedKernel_traceClassRankOne, orthogonalRankOneKernel_apply]
    simp [InnerProductSpace.rankOne_apply, hab, hb]

end LinkageAndSharpness

/-- Universal linkage of scalar positive semidefinite kernels: for any `c₁, c₂ : Matrix S S ℂ`
that are positive semidefinite, there exist an `ℒ(EuclideanSpace ℂ (Fin 2))`-valued positive
semidefinite kernel `K` and positive trace-class (indeed normalized pure) operators `ρ₁, ρ₂` such
that `stateExpectedKernel ρ₁ K = c₁` and `stateExpectedKernel ρ₂ K = c₂`. -/
theorem exists_kernelPolymorphism_of_posSemidef {S : Type*} {c₁ c₂ : Matrix S S ℂ}
    (hc₁ : c₁.PosSemidef) (hc₂ : c₂.PosSemidef) :
    ∃ (K : Matrix S S (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
      (ρ₁ ρ₂ : TraceClassEnd (EuclideanSpace ℂ (Fin 2))),
      IsNormalizedKernelPolymorphism K ρ₁ ρ₂ c₁ c₂ ∧ IsKernelPolymorphism K ρ₁ ρ₂ c₁ c₂ := by
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)
  let a : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let b : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  have ha : ‖a‖ = 1 := horth.1 0
  have hb : ‖b‖ = 1 := horth.1 1
  have hab : ⟪a, b⟫_ℂ = 0 := horth.2 (by decide)
  have hnorm := isNormalizedKernelPolymorphism_orthogonalRankOneKernel hc₁ hc₂ ha hb hab
  exact ⟨orthogonalRankOneKernel c₁ c₂ a b, traceClassRankOne a a,
    traceClassRankOne b b, hnorm, hnorm.toIsKernelPolymorphism⟩

private lemma mulRightCLM_complex_eq_smul (A : ℂ →L[ℂ] ℂ) (ρ : TraceClassEnd ℂ) :
    mulRightCLM A ρ = (A 1) • ρ := by
  apply TauCeti.OperatorGauge.Carrier.ext
  ext
  simp only [toContinuousLinearMap_mulRightCLM, ContinuousLinearMap.comp_apply,
    TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul, _root_.smul_apply]
  simpa only [smul_eq_mul, mul_one] using ρ.toContinuousLinearMap.map_smul (A 1) (1 : ℂ)

/-- One-dimensional proportionality law: on the 1D Hilbert space `ℂ`, any two state slices
`c₁ = stateExpectedKernel ρ₁ K` and `c₂ = stateExpectedKernel ρ₂ K` of the same operator kernel `K`
satisfy `(Tr ρ₂) • c₁ = (Tr ρ₁) • c₂`. -/
theorem stateExpectedKernel_complex_proportional {S : Type*} (K : Matrix S S (ℂ →L[ℂ] ℂ))
    (ρ₁ ρ₂ : TraceClassEnd ℂ) :
    (TauCeti.traceClassTraceCLM ℂ ℂ ρ₂) • stateExpectedKernel ρ₁ K =
      (TauCeti.traceClassTraceCLM ℂ ℂ ρ₁) • stateExpectedKernel ρ₂ K := by
  ext s t
  simp only [Matrix.smul_apply, smul_eq_mul, stateExpectedKernel_apply_eq_traceClassTraceCLM,
    mulRightCLM_complex_eq_smul, map_smul]
  ring

/-- One-dimensional sharpness on `Bool`: there exist two positive semidefinite scalar kernels
`c₁, c₂ : Matrix Bool Bool ℂ` that admit NO kernel polymorphism `(K, ρ₁, ρ₂)` on the 1D Hilbert
space `ℂ`. -/
theorem not_exists_kernelPolymorphism_complex_bool :
    ∃ c₁ c₂ : Matrix Bool Bool ℂ,
      c₁.PosSemidef ∧ c₂.PosSemidef ∧
        ¬ ∃ (K : Matrix Bool Bool (ℂ →L[ℂ] ℂ)) (ρ₁ ρ₂ : TraceClassEnd ℂ),
          IsKernelPolymorphism K ρ₁ ρ₂ c₁ c₂ := by
  let c₁ : Matrix Bool Bool ℂ := Matrix.diagonal fun b ↦ if b then 1 else 0
  let c₂ : Matrix Bool Bool ℂ := Matrix.diagonal fun b ↦ if b then 0 else 1
  have hc₁ : c₁.PosSemidef := Matrix.PosSemidef.diagonal fun b ↦ by cases b <;> simp
  have hc₂ : c₂.PosSemidef := Matrix.PosSemidef.diagonal fun b ↦ by cases b <;> simp
  refine ⟨c₁, c₂, hc₁, hc₂, ?_⟩
  rintro ⟨K, ρ₁, ρ₂, hpoly⟩
  rw [isKernelPolymorphism_iff] at hpoly
  obtain ⟨_, _, _, heq₁, heq₂⟩ := hpoly
  have hprop := stateExpectedKernel_complex_proportional K ρ₁ ρ₂
  rw [heq₁, heq₂] at hprop
  have hff := congrArg (fun M : Matrix Bool Bool ℂ ↦ M false false) hprop
  simp only [c₁, c₂, Matrix.smul_apply, Matrix.diagonal_apply_eq, Bool.false_eq_true, ↓reduceIte,
    smul_eq_mul, mul_zero, mul_one] at hff
  have hρ₁_tr : TauCeti.traceClassTraceCLM ℂ ℂ ρ₁ = 0 := hff.symm
  have h1 : stateExpectedKernel ρ₁ K true true = 1 := by
    rw [heq₁]
    simp [c₁]
  have h0 : stateExpectedKernel ρ₁ K true true = 0 := by
    rw [stateExpectedKernel_apply_eq_traceClassTraceCLM, mulRightCLM_complex_eq_smul, map_smul,
      hρ₁_tr, smul_zero]
  exact one_ne_zero (h1.symm.trans h0)

/-! ### Representable scalar kernel sets `SVK(K)` and `SVK(ρ)` -/

section SVKSets

universe u v

variable {S : Type u} {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Set `SVK(K)` of scalar kernels representable as `stateExpectedKernel ρ K` for some quantum
density state `ρ : TraceClassEnd H`. -/
def svkOfKernel (K : Matrix S S (H →L[ℂ] H)) : Set (Matrix S S ℂ) :=
  {c | ∃ ρ : TraceClassEnd H, IsDensityState ρ ∧ c = stateExpectedKernel ρ K}

/-- Definitional characterization of `svkOfKernel`. -/
theorem svkOfKernel_def (K : Matrix S S (H →L[ℂ] H)) :
    svkOfKernel K =
      {c | ∃ ρ : TraceClassEnd H,
        IsDensityState ρ ∧ c = stateExpectedKernel ρ K} := by
  rfl

/-- Membership characterization for `svkOfKernel K`. -/
@[simp]
theorem mem_svkOfKernel_iff (K : Matrix S S (H →L[ℂ] H)) (c : Matrix S S ℂ) :
    c ∈ svkOfKernel K ↔
      ∃ ρ : TraceClassEnd H, IsDensityState ρ ∧ c = stateExpectedKernel ρ K := by
  rfl

/-- For every operator-valued kernel `K`, `svkOfKernel K` is a convex subset of `Matrix S S ℂ` over
`ℝ`. -/
theorem convex_svkOfKernel (K : Matrix S S (H →L[ℂ] H)) : Convex ℝ (svkOfKernel K) := by
  rintro c₁ ⟨ρ₁, hρ₁, rfl⟩ c₂ ⟨ρ₂, hρ₂, rfl⟩ a b ha hb hab
  rw [mem_svkOfKernel_iff]
  rw [isDensityState_iff] at hρ₁ hρ₂
  refine ⟨a • ρ₁ + b • ρ₂, ?_, ?_⟩
  · rw [isDensityState_iff]
    refine ⟨(hρ₁.1.smul_of_nonneg ha).add (hρ₂.1.smul_of_nonneg hb), ?_⟩
    change TauCeti.traceClassTraceCLM ℂ H ((a : ℂ) • ρ₁ + (b : ℂ) • ρ₂) = 1
    rw [map_add, map_smul, map_smul, hρ₁.2, hρ₂.2, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      ← Complex.ofReal_add, hab, Complex.ofReal_one]
  · rw [stateExpectedKernel_add_left, stateExpectedKernel_real_smul_left,
      stateExpectedKernel_real_smul_left]

/-- On any nontrivial complex Hilbert space `H`, `svkOfKernel K` is nonempty. -/
theorem svkOfKernel_nonempty [Nontrivial H] (K : Matrix S S (H →L[ℂ] H)) :
    (svkOfKernel K).Nonempty := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let u : H := ((‖v‖⁻¹ : ℝ) : ℂ) • v
  have hu : ‖u‖ = 1 := by
    simp [u, norm_smul, hv]
  exact ⟨stateExpectedKernel (traceClassRankOne u u) K,
    traceClassRankOne u u, isDensityState_traceClassRankOne hu, rfl⟩

/-- When `K` is positive semidefinite, every scalar kernel in `svkOfKernel K` is positive
semidefinite. -/
theorem svkOfKernel_subset_posSemidef {K : Matrix S S (H →L[ℂ] H)} (hK : K.PosSemidef) :
    svkOfKernel K ⊆ {c : Matrix S S ℂ | c.PosSemidef} := by
  rintro c ⟨ρ, hρ, rfl⟩
  exact posSemidef_stateExpectedKernel (isDensityState_iff.mp hρ).1 hK

/-- Set `SVK(ρ)` of scalar kernels representable as `stateExpectedKernel ρ K` for some positive
semidefinite `ℒ(H)`-valued kernel `K`. -/
def svkOfState (ρ : TraceClassEnd H) : Set (Matrix S S ℂ) :=
  {c | ∃ K : Matrix S S (H →L[ℂ] H), K.PosSemidef ∧ c = stateExpectedKernel ρ K}

/-- Definitional characterization of `svkOfState`. -/
theorem svkOfState_def (ρ : TraceClassEnd H) :
    svkOfState ρ =
      {c | ∃ K : Matrix S S (H →L[ℂ] H), K.PosSemidef ∧ c = stateExpectedKernel ρ K} := by
  rfl

/-- Membership characterization for `svkOfState ρ`. -/
@[simp]
theorem mem_svkOfState_iff (ρ : TraceClassEnd H) (c : Matrix S S ℂ) :
    c ∈ svkOfState ρ ↔
      ∃ K : Matrix S S (H →L[ℂ] H), K.PosSemidef ∧ c = stateExpectedKernel ρ K := by
  rfl

/-- Exact characterization of `SVK(ρ)`: for every quantum density state `ρ`, `svkOfState ρ` is
precisely the cone of all scalar positive semidefinite kernels on `S × S`. -/
theorem svkOfState_eq_posSemidef {ρ : TraceClassEnd H} (hρ : IsDensityState ρ) :
    svkOfState ρ = {c : Matrix S S ℂ | c.PosSemidef} := by
  obtain ⟨hρ_pos, hρ_tr⟩ := isDensityState_iff.mp hρ
  ext c
  rw [mem_svkOfState_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨K, hK, rfl⟩
    exact posSemidef_stateExpectedKernel hρ_pos hK
  · intro hc
    have hid_nonneg : (0 : H →L[ℂ] H) ≤ ContinuousLinearMap.id ℂ H :=
      ContinuousLinearMap.nonneg_iff_isPositive.mpr ContinuousLinearMap.isPositive_one
    refine ⟨Matrix.of fun s t ↦ c s t • ContinuousLinearMap.id ℂ H,
      posSemidef_smul_operator hc hid_nonneg, ?_⟩
    ext s t
    rw [stateExpectedKernel_apply_eq_traceClassTraceCLM, Matrix.of_apply]
    have hmul : mulRightCLM (c s t • ContinuousLinearMap.id ℂ H) ρ = c s t • ρ := by
      apply TauCeti.OperatorGauge.Carrier.ext
      ext x
      simp [toContinuousLinearMap_mulRightCLM]
    rw [hmul, map_smul, hρ_tr, smul_eq_mul, mul_one]

end SVKSets

/-- Transitivity with a shared operator kernel: on `EuclideanSpace ℂ (Fin 2)`, any two scalar
positive semidefinite kernels `c₁, c₂ : Matrix S S ℂ` belong to `svkOfKernel K` for the *same*
positive semidefinite operator-valued kernel `K`. -/
theorem exists_common_kernel_linking_posSemidef {S : Type*} {c₁ c₂ : Matrix S S ℂ}
    (hc₁ : c₁.PosSemidef) (hc₂ : c₂.PosSemidef) :
    ∃ K : Matrix S S (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      K.PosSemidef ∧ c₁ ∈ svkOfKernel K ∧ c₂ ∈ svkOfKernel K := by
  obtain ⟨K, ρ₁, ρ₂, hnorm, _⟩ := exists_kernelPolymorphism_of_posSemidef hc₁ hc₂
  rw [isNormalizedKernelPolymorphism_iff] at hnorm
  exact ⟨K, hnorm.1, ⟨ρ₁, hnorm.2.1, hnorm.2.2.2.1.symm⟩, ⟨ρ₂, hnorm.2.2.1, hnorm.2.2.2.2.symm⟩⟩

/-! ### Scalarization bijection, RKHS unitary equivalence, and concrete qubit witness -/

section ScalarizationAndWitness

universe u v

variable {S : Type u} {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Equivalence of positive semidefiniteness between an `ℒ(H)`-valued kernel `K` on `S × S` and
its scalarization `scalarizeKernel K` on `(S × H) × (S × H)`. -/
theorem posSemidef_scalarizeKernel_iff_op (K : Matrix S S (H →L[ℂ] H)) :
    (scalarizeKernel K).PosSemidef ↔ K.PosSemidef :=
  OperatorDilation.posSemidef_scalarizeKernel_iff K

/-- Bijective reconstruction of `ℒ(H)`-valued kernels `K` on `S × S` from bounded sesquilinear
scalar kernels `k` on `(S × H) × (S × H)`, preserving positive semidefiniteness. -/
theorem existsUnique_operatorKernel_of_scalarKernel (k : Matrix (S × H) (S × H) ℂ)
    (hadd_left : ∀ s t u₁ u₂ v, k (s, u₁ + u₂) (t, v) = k (s, u₁) (t, v) + k (s, u₂) (t, v))
    (hsmul_left : ∀ s t (c : ℂ) u v, k (s, c • u) (t, v) = star c * k (s, u) (t, v))
    (hadd_right : ∀ s t u v₁ v₂, k (s, u) (t, v₁ + v₂) = k (s, u) (t, v₁) + k (s, u) (t, v₂))
    (hsmul_right : ∀ s t (c : ℂ) u v, k (s, u) (t, c • v) = c * k (s, u) (t, v))
    (hbdd : ∀ s t, ∃ C : ℝ, ∀ u v, ‖k (s, u) (t, v)‖ ≤ C * ‖u‖ * ‖v‖) :
    ∃! K : Matrix S S (H →L[ℂ] H),
      scalarizeKernel K = k ∧ (K.PosSemidef ↔ k.PosSemidef) :=
  OperatorDilation.existsUnique_of_bounded_sesquilinear k hadd_left hsmul_left hadd_right
    hsmul_right hbdd

/-- Unitary equivalence between `KernelRKHS hK` of an operator-valued positive semidefinite kernel
`K` and the RKHS of its scalarized kernel on `S × H`, expressing `stateExpectedKernel ρ K` directly
through inner products in the scalarized RKHS. -/
theorem scalarizeKernel_rkhs_unitaryEquiv {K : Matrix S S (H →L[ℂ] H)} (hK : K.PosSemidef)
    {ρ : TraceClassEnd H} (hρ : IsTraceClassPositive ρ) :
    (∀ (s : S) (u : H),
      scalarizeKernelUnitEquiv hK (kernelFactor hK s u) =
        kernelFactor ((posSemidef_scalarizeOpKernel_iff K).mpr hK) (s, u) (1 : ℂ)) ∧
    ∃ (ι : Type v) (u : ι → H) (ev : ι → ℝ),
      Countable ι ∧ Orthonormal ℂ u ∧ (∀ r, 0 < ev r) ∧ Summable ev ∧
      ∀ s t : S,
        stateExpectedKernel ρ K s t =
          ∑' r, (ev r : ℂ) *
            ⟪scalarizeKernelUnitEquiv hK (kernelFactor hK s (u r)),
              scalarizeKernelUnitEquiv hK (kernelFactor hK t (u r))⟫_ℂ := by
  refine ⟨OperatorDilation.scalarizeKernelUnitEquiv_apply_kernelFactor hK, ?_⟩
  obtain ⟨ι, u, ev, hcount, hu, hev_pos, hsum_ev, _, hspec⟩ :=
    exists_spectral_expansion_stateExpectedKernel hρ K
  refine ⟨ι, u, ev, hcount, hu, hev_pos, hsum_ev, fun s t ↦ ?_⟩
  rw [(hspec s t).2]
  refine tsum_congr fun r ↦ congrArg ((ev r : ℂ) * ·) ?_
  rw [LinearIsometryEquiv.inner_map_map, ← ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.comp_apply, OperatorDilation.kernelFactor_adjoint_comp,
    scalarizeKernel_apply]

end ScalarizationAndWitness

/-- Concrete qubit witness on `Bool` and `EuclideanSpace ℂ (Fin 2)`: two distinct positive
semidefinite scalar kernels `c₁ ≠ c₂` on `Bool` cannot be linked on `ℂ`, yet admit an explicit
normalized kernel polymorphism `(K, ρ₁, ρ₂)` on `EuclideanSpace ℂ (Fin 2)`. -/
theorem exists_qubit_kernelPolymorphism_witness :
    ∃ (c₁ c₂ : Matrix Bool Bool ℂ)
      (K : Matrix Bool Bool (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
      (ρ₁ ρ₂ : TraceClassEnd (EuclideanSpace ℂ (Fin 2))),
      c₁ ≠ c₂ ∧
      IsNormalizedKernelPolymorphism K ρ₁ ρ₂ c₁ c₂ ∧
      ¬ ∃ (K₀ : Matrix Bool Bool (ℂ →L[ℂ] ℂ)) (σ₁ σ₂ : TraceClassEnd ℂ),
        IsKernelPolymorphism K₀ σ₁ σ₂ c₁ c₂ := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hno⟩ := not_exists_kernelPolymorphism_complex_bool
  obtain ⟨K, ρ₁, ρ₂, hnorm, _⟩ := exists_kernelPolymorphism_of_posSemidef hc₁ hc₂
  have hne : c₁ ≠ c₂ := fun heq ↦ by
    subst heq
    have h1 : ‖(1 : ℂ)‖ = 1 := norm_one
    have hρ : IsDensityState (traceClassRankOne (1 : ℂ) (1 : ℂ)) :=
      isDensityState_traceClassRankOne h1
    obtain ⟨hρ_pos, _⟩ := isDensityState_iff.mp hρ
    have hmem : c₁ ∈ svkOfState (traceClassRankOne (1 : ℂ) (1 : ℂ)) := by
      rw [svkOfState_eq_posSemidef hρ]
      exact hc₁
    obtain ⟨K', hK', hc₁_eq⟩ := hmem
    exact hno ⟨K', traceClassRankOne 1 1, traceClassRankOne 1 1,
      (isKernelPolymorphism_iff _ _ _ _ _).mpr ⟨hK', hρ_pos, hρ_pos, hc₁_eq.symm, hc₁_eq.symm⟩⟩
  exact ⟨c₁, c₂, K, ρ₁, ρ₂, hne, hnorm, hno⟩

end Papers.arxiv_2407_11846
