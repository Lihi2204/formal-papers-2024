module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Salzmann, "Quantitative Quantum Zeno
   and Strong Damping Limits in Strong Topology", arXiv:2409.06469 (v1),
   https://arxiv.org/abs/2409.06469v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06469.AttenuatorMixing

import Mathlib.Analysis.InnerProductSpace.l2Space
import Papers.arxiv_2409_06469.QuantumZeno
import Papers.arxiv_2409_06469.StrongDamping
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# Trace-Class Jordan Decomposition, Arazy Radon-Riesz Property, and Weak-to-Strong Limits

This module develops the real/imaginary-part and four-positive Jordan decomposition of trace-class
operators on a complete complex Hilbert space `H`, refutes the source paper's footnote definition
`\Im(x) = (x - x^*) / 2` (`General_Bino_Formel_and_Application.tex:733`), proves Arazy's
Radon-Riesz theorem (`[A81]`: norm convergence iff weak convergence plus trace-norm convergence)
under standard Lean axioms, and deduces weak-to-strong convergence corollaries for quantum channels
in the quantum Zeno and strong damping limits (`General_Bino_Formel_and_Application.tex:144-146`).

## Main declarations

- `Papers.arxiv_2409_06469.traceClassRealPart`,
  `Papers.arxiv_2409_06469.traceClassImagPart`,
  `Papers.arxiv_2409_06469.traceClassRealPart_add_I_smul_traceClassImagPart`: canonical
  self-adjoint real and imaginary parts of a trace-class operator.
- `Papers.arxiv_2409_06469.not_isSelfAdjoint_sub_adjoint_div_two`: counterexample to the
  footnote formula `\Im(x) = (x - x^*) / 2`.
- `Papers.arxiv_2409_06469.exists_pos_sub_pos_of_adjoint_eq` and
  `Papers.arxiv_2409_06469.exists_four_positive_decomp_traceClass`: spectral Jordan
  decomposition of self-adjoint trace-class operators and four-positive decomposition in
  `TraceClassEnd H`.
- `Papers.arxiv_2409_06469.tendsto_traceClass_iff_tendsto_norm_and_weak`: Arazy's Radon-Riesz
  property in `TraceClassEnd H`.
- `Papers.arxiv_2409_06469.IsWeaklyPowerConvergentTo`,
  `Papers.arxiv_2409_06469.IsWeaklyMixingTo`,
  `Papers.arxiv_2409_06469.isStronglyPowerConvergentTo_of_isWeaklyPowerConvergentTo_cptp`,
  `Papers.arxiv_2409_06469.tendsto_zenoProd_of_isWeaklyPowerConvergentTo_cptp`,
  `Papers.arxiv_2409_06469.isStronglyMixingTo_of_isWeaklyMixingTo_cptp`,
  `Papers.arxiv_2409_06469.tendsto_dampedEvolution_of_isWeaklyMixingTo_cptp`: weak-to-strong
  conversion for CPTP channels and semigroups.

## Source correspondence

- `General_Bino_Formel_and_Application.tex:144-146` (Remark citing `[A81]` and footnote):
  `tendsto_traceClass_iff_tendsto_norm_and_weak`, `IsWeaklyPowerConvergentTo`,
  `IsWeaklyMixingTo`, `isStronglyPowerConvergentTo_of_isWeaklyPowerConvergentTo_cptp`,
  `tendsto_zenoProd_of_isWeaklyPowerConvergentTo_cptp`,
  `isStronglyMixingTo_of_isWeaklyMixingTo_cptp`,
  `tendsto_dampedEvolution_of_isWeaklyMixingTo_cptp`.
- `General_Bino_Formel_and_Application.tex:733` (4-positive decomposition and footnote):
  `traceClassRealPart`, `traceClassImagPart`, `exists_pos_sub_pos_of_adjoint_eq`,
  `exists_four_positive_decomp_traceClass`, `not_isSelfAdjoint_sub_adjoint_div_two`.

## Formalization Notes

1. **`General_Bino_Formel_and_Application.tex:733` (footnote)**: The source prints
   `\Im(x) \coloneqq (x - x^*)/2`, omitting `-i` (or `/ (2i)`). At `x = i |0⟩⟨0|` on
   `ℓ²(ℕ, ℂ)`, `(x - x^*)/2 = x` is neither self-adjoint nor expressible as `p - q` with
   `p, q ≥ 0`, and `Re(x) + i ((x - x^*)/2) = -x ≠ x` (`not_isSelfAdjoint_sub_adjoint_div_two`).
-/

public section
noncomputable section

open ContinuousLinearMap Filter InnerProductSpace Set TauCeti.Semigroups Topology
open PaperLib.OperatorIdeal
open scoped ComplexOrder ENNReal InnerProductSpace NNReal lp

namespace Papers.arxiv_2409_06469

universe u

section TraceClassDecomp

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Section 1: Real and imaginary parts and footnote counterexample -/

/-- Canonical self-adjoint real part `Re(x) = (x + x^*) / 2` in `TraceClassEnd H`. -/
def traceClassRealPart (x : TraceClassEnd H) : TraceClassEnd H :=
  ((1 / 2 : ℝ) : ℂ) • (x + traceClassAdjointLIE x)

theorem traceClassRealPart_def (x : TraceClassEnd H) :
    traceClassRealPart x = ((1 / 2 : ℝ) : ℂ) • (x + traceClassAdjointLIE x) := by rfl

/-- Canonical self-adjoint imaginary part `Im(x) = (-i / 2) (x - x^*)` in `TraceClassEnd H`.
-/
def traceClassImagPart (x : TraceClassEnd H) : TraceClassEnd H :=
  (-Complex.I / 2 : ℂ) • (x - traceClassAdjointLIE x)

theorem traceClassImagPart_def (x : TraceClassEnd H) :
    traceClassImagPart x = (-Complex.I / 2 : ℂ) • (x - traceClassAdjointLIE x) := by rfl

/-- The real part `traceClassRealPart x` is invariant under `traceClassAdjointLIE`. -/
@[simp]
theorem traceClassAdjointLIE_traceClassRealPart (x : TraceClassEnd H) :
    traceClassAdjointLIE (traceClassRealPart x) = traceClassRealPart x := by
  rw [traceClassRealPart_def, traceClassAdjointLIE.map_smulₛₗ, map_add,
    traceClassAdjointLIE_apply_apply, Complex.conj_ofReal, add_comm]

/-- The imaginary part `traceClassImagPart x` is invariant under `traceClassAdjointLIE`. -/
@[simp]
theorem traceClassAdjointLIE_traceClassImagPart (x : TraceClassEnd H) :
    traceClassAdjointLIE (traceClassImagPart x) = traceClassImagPart x := by
  rw [traceClassImagPart_def, traceClassAdjointLIE.map_smulₛₗ, map_sub,
    traceClassAdjointLIE_apply_apply]
  have hconj : starRingEnd ℂ (-Complex.I / 2 : ℂ) = -(-Complex.I / 2 : ℂ) := by
    simp [Complex.conj_I, map_ofNat]; ring
  rw [hconj, neg_smul, ← smul_neg, neg_sub]

/-- Cartesian decomposition `x = Re(x) + i Im(x)` in `TraceClassEnd H`. -/
theorem traceClassRealPart_add_I_smul_traceClassImagPart (x : TraceClassEnd H) :
    traceClassRealPart x + Complex.I • traceClassImagPart x = x := by
  rw [traceClassRealPart_def, traceClassImagPart_def, smul_smul,
    show Complex.I * (-Complex.I / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by
      calc Complex.I * (-Complex.I / 2 : ℂ) = -(Complex.I * Complex.I) / 2 := by ring
        _ = -(-1) / 2 := by rw [Complex.I_mul_I]
        _ = ((1 / 2 : ℝ) : ℂ) := by norm_num,
    ← smul_add]
  have hsum : (x + traceClassAdjointLIE x) + (x - traceClassAdjointLIE x) =
      (2 : ℂ) • x := by
    rw [two_smul]; abel
  rw [hsum, smul_smul]
  norm_num

/-- Trace-norm bound `‖Re(x)‖ ≤ ‖x‖`. -/
theorem norm_traceClassRealPart_le (x : TraceClassEnd H) :
    ‖traceClassRealPart x‖ ≤ ‖x‖ := by
  rw [traceClassRealPart_def, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc (1 / 2 : ℝ) * ‖x + traceClassAdjointLIE x‖
      ≤ (1 / 2 : ℝ) * (‖x‖ + ‖traceClassAdjointLIE x‖) := by gcongr; exact norm_add_le _ _
    _ = ‖x‖ := by rw [traceClassAdjointLIE.norm_map]; ring

/-- Trace-norm bound `‖Im(x)‖ ≤ ‖x‖`. -/
theorem norm_traceClassImagPart_le (x : TraceClassEnd H) :
    ‖traceClassImagPart x‖ ≤ ‖x‖ := by
  rw [traceClassImagPart_def, norm_smul]
  have hnorm_c : ‖(-Complex.I / 2 : ℂ)‖ = 1 / 2 := by
    rw [norm_div, norm_neg, Complex.norm_I, Complex.norm_ofNat]
  rw [hnorm_c]
  calc (1 / 2 : ℝ) * ‖x - traceClassAdjointLIE x‖
      ≤ (1 / 2 : ℝ) * (‖x‖ + ‖traceClassAdjointLIE x‖) := by gcongr; exact norm_sub_le _ _
    _ = ‖x‖ := by rw [traceClassAdjointLIE.norm_map]; ring

/-- Counterexample refuting the footnote formula `\Im(x) = (x - x^*) / 2` in
`General_Bino_Formel_and_Application.tex:733`: at `x = i |0⟩⟨0|` on `ℓ²(ℕ, ℂ)`, `(x - x^*) / 2` is
not self-adjoint, cannot be written as `p - q` with `p, q ≥ 0`, and fails
`Re(x) + i ((x - x^*) / 2) = x`. -/
theorem not_isSelfAdjoint_sub_adjoint_div_two :
    let H₀ := lp (fun _ : ℕ ↦ ℂ) 2
    let b : HilbertBasis ℕ ℂ H₀ := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ H₀)
    let x : TraceClassEnd H₀ := Complex.I • vacuumState b
    let im_bad : TraceClassEnd H₀ :=
      ((1 / 2 : ℝ) : ℂ) • (x - traceClassAdjointLIE x)
    traceClassAdjointLIE im_bad ≠ im_bad ∧
      (¬ ∃ p q : TraceClassEnd H₀,
        IsTraceClassPositive p ∧ IsTraceClassPositive q ∧ im_bad = p - q) ∧
      traceClassRealPart x + Complex.I • im_bad ≠ x := by
  intro H₀ b x im_bad
  have hvac_adj : traceClassAdjointLIE (vacuumState b) = vacuumState b :=
    (isDensityState_iff.1 (isDensityState_vacuumState b)).1.adjoint_eq
  have hx_adj : traceClassAdjointLIE x = -x := by
    dsimp only [x]
    rw [traceClassAdjointLIE.map_smulₛₗ, Complex.conj_I, hvac_adj, neg_smul]
  have him_eq : im_bad = x := by
    dsimp only [im_bad]
    rw [hx_adj, sub_neg_eq_add, ← two_smul ℂ x, smul_smul]
    norm_num
  have hre_eq : traceClassRealPart x = 0 := by
    rw [traceClassRealPart_def, hx_adj, add_neg_cancel, smul_zero]
  have hx_ne_neg : x ≠ -x := by
    intro h
    have hx2 : (2 : ℂ) • x = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.1 h
    have hx0 : x = 0 := (smul_eq_zero.1 hx2).resolve_left (by norm_num)
    have hn : ‖x‖ = 1 := by simp [x, norm_smul]
    rw [hx0, norm_zero] at hn
    norm_num at hn
  refine ⟨?_, ?_, ?_⟩
  · rw [him_eq, hx_adj]; exact hx_ne_neg.symm
  · rintro ⟨p, q, hp, hq, hpq⟩
    have hsa : traceClassAdjointLIE im_bad = im_bad := by
      rw [hpq, map_sub, hp.adjoint_eq, hq.adjoint_eq]
    rw [him_eq, hx_adj] at hsa
    exact hx_ne_neg hsa.symm
  · rw [hre_eq, zero_add, him_eq]
    intro h2
    have htr := congrArg (TauCeti.traceClassTraceCLM ℂ H₀) h2
    have hx_tr : TauCeti.traceClassTraceCLM ℂ H₀ x = Complex.I := by
      dsimp only [x]
      rw [map_smul, traceClassTraceCLM_vacuumState, smul_eq_mul, mul_one]
    rw [map_smul, smul_eq_mul, hx_tr] at htr
    have him := congrArg Complex.im htr
    norm_num [Complex.I_mul_I] at him

/-! ### Section 2: Spectral Jordan decomposition and 4-positive decomposition -/

private lemma isTraceClassPositive_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {f : ι → TraceClassEnd H} {a : TraceClassEnd H}
    (hf : Tendsto f l (𝓝 a)) (hpos : ∀ᶠ i in l, IsTraceClassPositive (f i)) :
    IsTraceClassPositive a := by
  rw [isTraceClassPositive_iff, ContinuousLinearMap.isPositive_iff_complex]
  intro v
  let ev : TraceClassEnd H →L[ℂ] ℂ :=
    (innerSL ℂ v).comp ((ContinuousLinearMap.apply ℂ H v).comp
      (TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL _))
  have hin : Tendsto (fun i ↦ ⟪v, (f i).toContinuousLinearMap v⟫_ℂ) l
      (𝓝 ⟪v, a.toContinuousLinearMap v⟫_ℂ) := by
    simpa only [Function.comp_def, ev, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, innerSL_apply_apply,
      TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply] using
      (ev.continuous.tendsto a).comp hf
  have hin' : Tendsto (fun i ↦ ⟪(f i).toContinuousLinearMap v, v⟫_ℂ) l
      (𝓝 ⟪a.toContinuousLinearMap v, v⟫_ℂ) := by
    simpa only [Function.comp_def, Complex.conjCLE_apply, inner_conj_symm] using
      (Complex.conjCLE.continuous.tendsto _).comp hin
  have hre : Tendsto (fun i ↦ RCLike.re ⟪(f i).toContinuousLinearMap v, v⟫_ℂ) l
      (𝓝 (RCLike.re ⟪a.toContinuousLinearMap v, v⟫_ℂ)) :=
    Complex.continuous_re.continuousAt.tendsto.comp hin'
  have hcoe : Tendsto (fun i ↦ (RCLike.re ⟪(f i).toContinuousLinearMap v, v⟫_ℂ : ℂ)) l
      (𝓝 (RCLike.re ⟪a.toContinuousLinearMap v, v⟫_ℂ : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hre
  have heq : ∀ᶠ i in l, ⟪(f i).toContinuousLinearMap v, v⟫_ℂ =
      (RCLike.re ⟪(f i).toContinuousLinearMap v, v⟫_ℂ : ℂ) :=
    hpos.mono fun i hi ↦ ((ContinuousLinearMap.isPositive_iff_complex _).1
      (isTraceClassPositive_iff.1 hi) v).1.symm
  exact ⟨tendsto_nhds_unique hcoe (hin'.congr' heq),
    ge_of_tendsto hre (hpos.mono fun i hi ↦ ((ContinuousLinearMap.isPositive_iff_complex _).1
      (isTraceClassPositive_iff.1 hi) v).2)⟩

/-- Jordan decomposition of a self-adjoint trace-class operator: if `h* = h`, then `h = hPos - hNeg`
for positive trace-class operators `hPos, hNeg` satisfying `‖hPos‖ + ‖hNeg‖ = ‖h‖`. -/
theorem exists_pos_sub_pos_of_adjoint_eq {h : TraceClassEnd H}
    (hh : traceClassAdjointLIE h = h) :
    ∃ hPos hNeg : TraceClassEnd H,
      IsTraceClassPositive hPos ∧ IsTraceClassPositive hNeg ∧
        h = hPos - hNeg ∧ ‖hPos‖ + ‖hNeg‖ = ‖h‖ := by
  set T : H →L[ℂ] H := h.toContinuousLinearMap
  have hT_sa : ContinuousLinearMap.adjoint T = T := by
    rw [← toContinuousLinearMap_traceClassAdjointLIE, hh]
  have hT_sym : (T : H →ₗ[ℂ] H).IsSymmetric := fun x y ↦ by
    change ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_right, hT_sa]
  have hTc : IsCompactOperator T :=
    T.isCompactOperator_of_nuclearENorm_ne_top (by
      simpa [TauCeti.OperatorGauge.mem_finiteSubmodule,
        TauCeti.OperatorIdealFamily.operatorGauge_apply,
        TauCeti.OperatorIdealFamily.gauge_traceClass, lt_top_iff_ne_top] using
        h.mem_finiteSubmodule)
  obtain ⟨s, e, ν, he, hev⟩ := T.exists_hilbertBasis_forall_hasEigenvector hTc hT_sym
  have hTe (i : s) : T (e i) = ν i • e i := by simpa [he] using (hev i).apply_eq_smul
  let r : s → ℝ := fun i ↦ (ν i).re
  have hr_eq (i : s) : (r i : ℂ) = ν i := by
    have hinner1 : ⟪e i, T (e i)⟫_ℂ = ν i := by
      rw [hTe i, inner_smul_right, inner_self_eq_norm_sq_to_K, e.orthonormal.1 i]; simp
    have hinner2 : ⟪T (e i), e i⟫_ℂ = star (ν i) := by
      rw [hTe i, inner_smul_left, inner_self_eq_norm_sq_to_K, e.orthonormal.1 i]; simp
    have hstar : star (ν i) = ν i := hinner2.symm.trans ((hT_sym (e i) (e i)).trans hinner1)
    exact Complex.ext rfl (by
      have him := congrArg Complex.im hstar
      rw [Complex.star_def, Complex.conj_im] at him
      simp only [Complex.ofReal_im]
      linarith)
  have hnorm_b (i : s) : ‖T (e i)‖ = |r i| := by
    rw [hTe i, ← hr_eq i, norm_smul, Complex.norm_real, e.orthonormal.1 i, mul_one]; rfl
  have hpair : Pairwise fun i j : s ↦ ⟪T (e i), T (e j)⟫_ℂ = 0 := fun i j hij ↦ by
    change ⟪T (e i), T (e j)⟫_ℂ = 0
    rw [hTe i, hTe j, inner_smul_left, inner_smul_right, e.orthonormal.2 hij, mul_zero, mul_zero]
  have hnorm_sum : Summable fun i : s ↦ |r i| := by
    refine (T.summable_norm_inner_apply_of_mem_traceClass h.mem_finiteSubmodule e).congr fun i ↦ ?_
    rw [hTe i, ← hr_eq i, inner_smul_right, inner_self_eq_norm_sq_to_K, e.orthonormal.1 i]
    simp [Real.norm_eq_abs]
  have hnorm_eq : ‖h‖ = ∑' i : s, |r i| := by
    rw [TauCeti.OperatorGauge.Carrier.norm_def, TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass, ContinuousLinearMap.nuclearENorm_def,
      ENNReal.tsum_toReal_eq fun _ ↦ ENNReal.coe_ne_top]
    have hcoe : (fun n : ℕ ↦ (ENNReal.ofNNReal (T.singularValue n)).toReal) =
        fun n : ℕ ↦ TauCeti.decreasingRearrangement (fun i : s ↦ ‖T (e i)‖) n :=
      funext fun n ↦ by simp [e.singularValue_eq_decreasingRearrangement hpair n]
    rw [hcoe]
    simpa only [hnorm_b] using TauCeti.tsum_decreasingRearrangement (fun _ ↦ norm_nonneg _)
      (e.orthonormal.tendsto_norm_apply_cofinite hTc)
  let rp : s → ℝ := fun i ↦ max (r i) 0
  let rn : s → ℝ := fun i ↦ max (-r i) 0
  have hrp_sum : Summable rp :=
    hnorm_sum.of_nonneg_of_le (fun _ ↦ le_max_right _ _) fun i ↦
      max_le (le_abs_self _) (abs_nonneg _)
  have hrn_sum : Summable rn :=
    hnorm_sum.of_nonneg_of_le (fun _ ↦ le_max_right _ _) fun i ↦
      max_le (neg_le_abs _) (abs_nonneg _)
  let fp : s → TraceClassEnd H := fun i ↦ (rp i : ℂ) • traceClassRankOne (e i) (e i)
  let fn : s → TraceClassEnd H := fun i ↦ (rn i : ℂ) • traceClassRankOne (e i) (e i)
  have hfp_sum : Summable fp := Summable.of_norm <| by
    refine hrp_sum.congr fun i ↦ ?_
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (le_max_right _ _),
      norm_traceClassRankOne, e.orthonormal.1 i, mul_one, mul_one]
  have hfn_sum : Summable fn := Summable.of_norm <| by
    refine hrn_sum.congr fun i ↦ ?_
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (le_max_right _ _),
      norm_traceClassRankOne, e.orthonormal.1 i, mul_one, mul_one]
  let hPos : TraceClassEnd H := ∑' i : s, fp i
  let hNeg : TraceClassEnd H := ∑' i : s, fn i
  have hPos_pos : IsTraceClassPositive hPos := by
    refine isTraceClassPositive_of_tendsto hfp_sum.hasSum (Eventually.of_forall fun S ↦ ?_)
    clear hnorm_eq
    induction S using Finset.cons_induction with
    | empty => exact isTraceClassPositive_zero
    | cons a S ha ih =>
      rw [Finset.sum_cons]
      have hterm : IsTraceClassPositive (fp a) := by
        have h1 := (isTraceClassPositive_traceClassRankOne_self (e a)).smul_of_nonneg
          (le_max_right (r a) 0)
        simpa [fp, Complex.coe_smul] using h1
      exact hterm.add ih
  have hNeg_pos : IsTraceClassPositive hNeg := by
    refine isTraceClassPositive_of_tendsto hfn_sum.hasSum (Eventually.of_forall fun S ↦ ?_)
    clear hnorm_eq
    induction S using Finset.cons_induction with
    | empty => exact isTraceClassPositive_zero
    | cons a S ha ih =>
      rw [Finset.sum_cons]
      have hterm : IsTraceClassPositive (fn a) := by
        have h1 := (isTraceClassPositive_traceClassRankOne_self (e a)).smul_of_nonneg
          (le_max_right (-r a) 0)
        simpa [fn, Complex.coe_smul] using h1
      exact hterm.add ih
  have hh_eq : h = hPos - hNeg := by
    apply TauCeti.OperatorGauge.Carrier.ext; ext y
    have hdiff_hasSum : HasSum (fun i : s ↦ (ν i : ℂ) • (⟪e i, y⟫_ℂ • e i)) (T y) := by
      simpa only [e.repr_apply_apply] using T.hasSum_smul_repr_of_apply_eq_smul e ν hTe y
    have hfp_fn : HasSum (fun i : s ↦ fp i - fn i) (hPos - hNeg) :=
      hfp_sum.hasSum.sub hfn_sum.hasSum
    let evy : TraceClassEnd H →L[ℂ] H :=
      (ContinuousLinearMap.apply ℂ H y).comp
        (TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL _)
    have hsub_y : HasSum (fun i : s ↦ (ν i : ℂ) • (⟪e i, y⟫_ℂ • e i)) (evy (hPos - hNeg)) := by
      refine (evy.hasSum hfp_fn).congr_fun fun i ↦ ?_
      have hrsub : ((rp i : ℂ) - (rn i : ℂ)) = ν i := by
        rw [← hr_eq i]; exact_mod_cast (show max (r i) 0 - max (-r i) 0 = r i by
          rcases le_total (r i) 0 with hri | hri <;> simp [hri])
      simp only [evy, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
        TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply,
        TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_sub,
        TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
        toContinuousLinearMap_traceClassRankOne, fp, fn, sub_apply, smul_apply,
        rankOne_apply]
      rw [← sub_smul, hrsub, smul_comm]
    dsimp only [evy] at hsub_y
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply] at hsub_y
    exact hdiff_hasSum.unique hsub_y
  have htr_p : ‖hPos‖ = ∑' i : s, rp i := by
    rw [hPos_pos.norm_eq_re_traceClassTraceCLM,
      ← ((TauCeti.traceClassTraceCLM ℂ H).hasSum hfp_sum.hasSum).tsum_eq]
    have hre : (∑' i : s, TauCeti.traceClassTraceCLM ℂ H (fp i)) =
        ∑' i : s, (rp i : ℂ) := tsum_congr fun i ↦ by
      simp [fp, inner_self_eq_norm_sq_to_K, e.orthonormal.1 i]
    rw [hre, ← Complex.ofReal_tsum, Complex.ofReal_re]
  have htr_n : ‖hNeg‖ = ∑' i : s, rn i := by
    rw [hNeg_pos.norm_eq_re_traceClassTraceCLM,
      ← ((TauCeti.traceClassTraceCLM ℂ H).hasSum hfn_sum.hasSum).tsum_eq]
    have hre : (∑' i : s, TauCeti.traceClassTraceCLM ℂ H (fn i)) =
        ∑' i : s, (rn i : ℂ) := tsum_congr fun i ↦ by
      simp [fn, inner_self_eq_norm_sq_to_K, e.orthonormal.1 i]
    rw [hre, ← Complex.ofReal_tsum, Complex.ofReal_re]
  have hnorm_sum_eq : ‖hPos‖ + ‖hNeg‖ = ‖h‖ := by
    rw [htr_p, htr_n, hnorm_eq, ← hrp_sum.tsum_add hrn_sum]
    refine tsum_congr fun i ↦ ?_
    rcases le_total (r i) 0 with hri | hri <;> simp [rp, rn, abs_of_nonneg, abs_of_nonpos, hri]
  exact ⟨hPos, hNeg, hPos_pos, hNeg_pos, hh_eq, hnorm_sum_eq⟩

/-- Every trace-class operator `x : TraceClassEnd H` admits a four-positive decomposition
`x = x₁ - x₂ + i (x₃ - x₄)` with `‖x₁‖ + ‖x₂‖ + ‖x₃‖ + ‖x₄‖ ≤ 2 ‖x‖`. -/
theorem exists_four_positive_decomp_traceClass (x : TraceClassEnd H) :
    ∃ x₁ x₂ x₃ x₄ : TraceClassEnd H,
      IsTraceClassPositive x₁ ∧ IsTraceClassPositive x₂ ∧
        IsTraceClassPositive x₃ ∧ IsTraceClassPositive x₄ ∧
        x = x₁ - x₂ + Complex.I • (x₃ - x₄) ∧ ‖x₁‖ + ‖x₂‖ + ‖x₃‖ + ‖x₄‖ ≤ 2 * ‖x‖ := by
  obtain ⟨x₁, x₂, h₁, h₂, hre, hnre⟩ :=
    exists_pos_sub_pos_of_adjoint_eq (traceClassAdjointLIE_traceClassRealPart x)
  obtain ⟨x₃, x₄, h₃, h₄, him, hnim⟩ :=
    exists_pos_sub_pos_of_adjoint_eq (traceClassAdjointLIE_traceClassImagPart x)
  refine ⟨x₁, x₂, x₃, x₄, h₁, h₂, h₃, h₄, ?_, ?_⟩
  · rw [← hre, ← him, traceClassRealPart_add_I_smul_traceClassImagPart]
  · have h1 : ‖x₁‖ + ‖x₂‖ ≤ ‖x‖ := hnre.le.trans (norm_traceClassRealPart_le x)
    have h2 : ‖x₃‖ + ‖x₄‖ ≤ ‖x‖ := hnim.le.trans (norm_traceClassImagPart_le x)
    linarith

/-! ### Section 3: Arazy's Radon-Riesz property in trace norm -/

omit [CompleteSpace H] in
private lemma norm_sq_sum_rankOne_apply_of_orthonormal {ι : Type*} (u : ι → H)
    (hu : Orthonormal ℂ u) (S : Finset ι) (c : ι → ℂ) :
    ‖∑ i ∈ S, c i • u i‖ ^ 2 = ∑ i ∈ S, ‖c i‖ ^ 2 := by
  classical
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a S ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, ← ih]
    have horth : ⟪c a • u a, ∑ i ∈ S, c i • u i⟫_ℂ = 0 := by
      rw [inner_sum]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [inner_smul_left, inner_smul_right, hu.2 (fun heq ↦ by subst heq; exact ha hi),
        mul_zero, mul_zero]
    have hinner : ⟪c a • u a + ∑ i ∈ S, c i • u i, c a • u a + ∑ i ∈ S, c i • u i⟫_ℂ =
        ⟪c a • u a, c a • u a⟫_ℂ + ⟪∑ i ∈ S, c i • u i, ∑ i ∈ S, c i • u i⟫_ℂ := by
      have horth' : ⟪∑ i ∈ S, c i • u i, c a • u a⟫_ℂ = 0 := by
        rw [← inner_conj_symm, horth, map_zero]
      rw [inner_add_left, inner_add_right, inner_add_right, horth, horth']; ring
    have hre := congrArg Complex.re hinner
    have hself (v : H) : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := by
      simpa using (norm_sq_eq_re_inner (𝕜 := ℂ) v).symm
    rw [hself, Complex.add_re, hself, hself, norm_smul, hu.1 a, mul_one] at hre
    exact hre

omit [CompleteSpace H] in
private lemma bessel_sum_norm_sq_le {ι : Type*} (u : ι → H) (hu : Orthonormal ℂ u) (S : Finset ι)
    (v : H) : ∑ i ∈ S, ‖⟪u i, v⟫_ℂ‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  let p : H := ∑ i ∈ S, ⟪u i, v⟫_ℂ • u i
  let r : H := v - p
  have hp_sq : ‖p‖ ^ 2 = ∑ i ∈ S, ‖⟪u i, v⟫_ℂ‖ ^ 2 :=
    norm_sq_sum_rankOne_apply_of_orthonormal u hu S fun i ↦ ⟪u i, v⟫_ℂ
  have horth : ⟪p, r⟫_ℂ = 0 := by
    rw [inner_sub_right, sub_eq_zero]
    have hpv : ⟪p, v⟫_ℂ = ((∑ i ∈ S, ‖⟪u i, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      simp only [p, sum_inner, inner_smul_left]
      push_cast
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_comm, Complex.mul_conj']
    have hpp : ⟪p, p⟫_ℂ = ((∑ i ∈ S, ‖⟪u i, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      apply Complex.ext
      · have hself : (⟪p, p⟫_ℂ).re = ‖p‖ ^ 2 := by
          simpa using (norm_sq_eq_re_inner (𝕜 := ℂ) p).symm
        rw [hself, Complex.ofReal_re, hp_sq]
      · have him : (⟪p, p⟫_ℂ).im = 0 := inner_self_im (𝕜 := ℂ) p; rw [him, Complex.ofReal_im]
    exact hpv.trans hpp.symm
  have horth' : ⟪r, p⟫_ℂ = 0 := by rw [← inner_conj_symm, horth, map_zero]
  have hinner : ⟪v, v⟫_ℂ = ⟪p, p⟫_ℂ + ⟪r, r⟫_ℂ := by
    calc ⟪v, v⟫_ℂ = ⟪p + r, p + r⟫_ℂ := by rw [add_sub_cancel]
      _ = ⟪p, p⟫_ℂ + ⟪p, r⟫_ℂ + (⟪r, p⟫_ℂ + ⟪r, r⟫_ℂ) := by
          rw [inner_add_left, inner_add_right, inner_add_right]
      _ = ⟪p, p⟫_ℂ + ⟪r, r⟫_ℂ := by rw [horth, horth']; ring
  have hre := congrArg Complex.re hinner
  have hself (w : H) : (⟪w, w⟫_ℂ).re = ‖w‖ ^ 2 := by
    simpa using (norm_sq_eq_re_inner (𝕜 := ℂ) w).symm
  rw [hself, Complex.add_re, hself, hself, hp_sq] at hre
  linarith [sq_nonneg ‖r‖]

omit [CompleteSpace H] in
private lemma norm_sum_rankOne_two_le_one {ι : Type*} (u w : ι → H) (hu : Orthonormal ℂ u)
    (hw : Orthonormal ℂ w) (S : Finset ι) :
    ‖∑ i ∈ S, rankOne ℂ (u i) (w i)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul]
  have hsq : ‖(∑ i ∈ S, rankOne ℂ (u i) (w i)) v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [sum_apply]
    simp only [rankOne_apply]
    rw [norm_sq_sum_rankOne_apply_of_orthonormal u hu S]
    exact bessel_sum_norm_sq_le w hw S v
  nlinarith [norm_nonneg ((∑ i ∈ S, rankOne ℂ (u i) (w i)) v), norm_nonneg v]

omit [CompleteSpace H] in
private lemma norm_one_sub_sum_rankOne_le_one {ι : Type*} (u : ι → H) (hu : Orthonormal ℂ u)
    (S : Finset ι) :
    ‖(1 : H →L[ℂ] H) - ∑ i ∈ S, rankOne ℂ (u i) (u i)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul]
  let p : H := ∑ i ∈ S, ⟪u i, v⟫_ℂ • u i
  let r : H := v - p
  have hp_sq : ‖p‖ ^ 2 = ∑ i ∈ S, ‖⟪u i, v⟫_ℂ‖ ^ 2 :=
    norm_sq_sum_rankOne_apply_of_orthonormal u hu S fun i ↦ ⟪u i, v⟫_ℂ
  have hr_eq : ((1 : H →L[ℂ] H) - ∑ i ∈ S, rankOne ℂ (u i) (u i)) v = r := by
    simp [r, p, rankOne_apply]
  have horth : ⟪p, r⟫_ℂ = 0 := by
    rw [inner_sub_right, sub_eq_zero]
    have hpv : ⟪p, v⟫_ℂ = ((∑ i ∈ S, ‖⟪u i, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      simp only [p, sum_inner, inner_smul_left]
      push_cast
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_comm, Complex.mul_conj']
    have hpp : ⟪p, p⟫_ℂ = ((∑ i ∈ S, ‖⟪u i, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      apply Complex.ext
      · have hself : (⟪p, p⟫_ℂ).re = ‖p‖ ^ 2 := by
          simpa using (norm_sq_eq_re_inner (𝕜 := ℂ) p).symm
        rw [hself, Complex.ofReal_re, hp_sq]
      · have him : (⟪p, p⟫_ℂ).im = 0 := inner_self_im (𝕜 := ℂ) p; rw [him, Complex.ofReal_im]
    exact hpv.trans hpp.symm
  have horth' : ⟪r, p⟫_ℂ = 0 := by rw [← inner_conj_symm, horth, map_zero]
  have hinner : ⟪v, v⟫_ℂ = ⟪p, p⟫_ℂ + ⟪r, r⟫_ℂ := by
    calc ⟪v, v⟫_ℂ = ⟪p + r, p + r⟫_ℂ := by rw [add_sub_cancel]
      _ = ⟪p, p⟫_ℂ + ⟪p, r⟫_ℂ + (⟪r, p⟫_ℂ + ⟪r, r⟫_ℂ) := by
          rw [inner_add_left, inner_add_right, inner_add_right]
      _ = ⟪p, p⟫_ℂ + ⟪r, r⟫_ℂ := by rw [horth, horth']; ring
  have hre := congrArg Complex.re hinner
  have hself (w : H) : (⟪w, w⟫_ℂ).re = ‖w‖ ^ 2 := by
    simpa using (norm_sq_eq_re_inner (𝕜 := ℂ) w).symm
  rw [hself, Complex.add_re, hself, hself] at hre
  rw [hr_eq]
  nlinarith [sq_nonneg ‖p‖, norm_nonneg r, norm_nonneg v]

omit [CompleteSpace H] in
private lemma sum_rankOne_idem {ι : Type*} (u : ι → H) (hu : Orthonormal ℂ u) (S : Finset ι) :
    (∑ i ∈ S, rankOne ℂ (u i) (u i)) ∘L (∑ j ∈ S, rankOne ℂ (u j) (u j)) =
      ∑ i ∈ S, rankOne ℂ (u i) (u i) := by
  classical
  ext v
  simp only [ContinuousLinearMap.comp_apply, sum_apply, rankOne_apply, inner_sum, inner_smul_right]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [hu.2 hji.symm, mul_zero])
      (fun hni ↦ (hni hi).elim), inner_self_eq_norm_sq_to_K, hu.1 i]
  simp

omit [CompleteSpace H] in
private lemma inner_sum_rankOne_comp_one_sub {ι : Type*} (u : ι → H) (hu : Orthonormal ℂ u)
    (S : Finset ι) (x y : H) :
    ⟪(∑ i ∈ S, rankOne ℂ (u i) (u i)) x,
      ((1 : H →L[ℂ] H) - ∑ i ∈ S, rankOne ℂ (u i) (u i)) y⟫_ℂ = 0 := by
  let P : H →L[ℂ] H := ∑ i ∈ S, rankOne ℂ (u i) (u i)
  have hP_sym : (P : H →ₗ[ℂ] H).IsSymmetric := fun a b ↦ by
    change ⟪P a, b⟫_ℂ = ⟪a, P b⟫_ℂ
    simp only [P, sum_apply, rankOne_apply, sum_inner, inner_sum, inner_smul_left,
      inner_smul_right]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← inner_conj_symm (u i) a, ← inner_conj_symm (u i) b]
    simp only [← RCLike.star_def, star_star, mul_comm]
  have heq : ⟪P x, P y⟫_ℂ = ⟪(P ∘L P) x, y⟫_ℂ := (hP_sym (P x) y).symm
  calc ⟪P x, y - P y⟫_ℂ = ⟪P x, y⟫_ℂ - ⟪P x, P y⟫_ℂ := inner_sub_right _ _ _
    _ = ⟪P x, y⟫_ℂ - ⟪(P ∘L P) x, y⟫_ℂ := by rw [heq]
    _ = 0 := by rw [sum_rankOne_idem u hu S, sub_self]

private lemma exists_contraction_trace_ge (z : TraceClassEnd H) {η : ℝ} (hη : 0 < η) :
    ∃ W : H →L[ℂ] H, ‖W‖ ≤ 1 ∧
      ‖z‖ - η ≤ (TauCeti.traceClassTraceCLM ℂ H (mulLeftCLM W z)).re := by
  obtain ⟨κ, e', f', σ', he', hf', hσ₀, _, _, hhas⟩ := exists_schmidt_traceClass z
  rw [HasSum, SummationFilter.unconditional_filter] at hhas
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.1
    ((Metric.tendsto_nhds.1 hhas) (η / 2) (by positivity))
  let zT : TraceClassEnd H := ∑ i ∈ T, (σ' i : ℂ) • traceClassRankOne (f' i) (e' i)
  have hdist : ‖z - zT‖ < η / 2 := by
    simpa only [zT, dist_comm, dist_eq_norm] using hT T le_rfl
  let W : H →L[ℂ] H := ∑ i ∈ T, rankOne ℂ (e' i) (f' i)
  have hW_norm : ‖W‖ ≤ 1 := norm_sum_rankOne_two_le_one e' f' he' hf' T
  have hzT_tr : TauCeti.traceClassTraceCLM ℂ H (mulLeftCLM W zT) =
      ∑ i ∈ T, (σ' i : ℂ) := by
    simp only [zT, map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hmul : mulLeftCLM W (traceClassRankOne (f' i) (e' i)) =
        traceClassRankOne (e' i) (e' i) := by
      apply TauCeti.OperatorGauge.Carrier.ext; ext v
      simp only [toContinuousLinearMap_mulLeftCLM,
        toContinuousLinearMap_traceClassRankOne, ContinuousLinearMap.comp_apply,
        W, sum_apply, rankOne_apply, inner_smul_right]
      rw [Finset.sum_eq_single i (fun k _ hki ↦ by
        rw [hf'.2 hki, mul_zero, zero_smul]) (fun hni ↦ (hni hi).elim),
        inner_self_eq_norm_sq_to_K, hf'.1 i]
      simp
    rw [hmul, traceClassTraceCLM_traceClassRankOne, inner_self_eq_norm_sq_to_K, he'.1 i]
    simp
  have hzT_norm : ‖zT‖ ≤ ∑ i ∈ T, σ' i := by
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hσ₀ i),
      norm_traceClassRankOne, hf'.1 i, he'.1 i, mul_one, mul_one]
  have herr : |(TauCeti.traceClassTraceCLM ℂ H (mulLeftCLM W (z - zT))).re| ≤
      ‖z - zT‖ := by
    calc |(TauCeti.traceClassTraceCLM ℂ H (mulLeftCLM W (z - zT))).re|
        ≤ ‖TauCeti.traceClassTraceCLM ℂ H (mulLeftCLM W (z - zT))‖ :=
          Complex.abs_re_le_norm _
      _ ≤ ‖mulLeftCLM W (z - zT)‖ := TauCeti.norm_traceClassTraceCLM_apply_le _
      _ ≤ ‖mulLeftCLM W‖ * ‖z - zT‖ := (mulLeftCLM W).le_opNorm _
      _ ≤ 1 * ‖z - zT‖ := mul_le_mul_of_nonneg_right
          ((norm_mulLeftCLM_le W).trans hW_norm) (norm_nonneg _)
      _ = ‖z - zT‖ := one_mul _
  have herr_re : -(‖z - zT‖) ≤
      (TauCeti.traceClassTraceCLM ℂ H (mulLeftCLM W (z - zT))).re :=
    (neg_le_neg herr).trans (neg_abs_le _)
  have hsum_re : (TauCeti.traceClassTraceCLM ℂ H (mulLeftCLM W z)).re =
      (∑ i ∈ T, σ' i) + (TauCeti.traceClassTraceCLM ℂ H (mulLeftCLM W (z - zT))).re := by
    have hsplit : z = zT + (z - zT) := (add_sub_cancel zT z).symm
    conv_lhs => rw [hsplit, map_add, map_add, hzT_tr, Complex.add_re, ← Complex.ofReal_sum,
      Complex.ofReal_re]
  refine ⟨W, hW_norm, ?_⟩
  have htri : ‖z‖ ≤ ‖zT‖ + ‖z - zT‖ := by
    simpa only [add_sub_cancel] using norm_add_le zT (z - zT)
  linarith

private lemma trace_corner_diag_le {ι : Type*} (e f : ι → H) (he : Orthonormal ℂ e)
    (hf : Orthonormal ℂ f) (S : Finset ι) (x : TraceClassEnd H) :
    let P : H →L[ℂ] H := ∑ i ∈ S, rankOne ℂ (f i) (f i)
    let Q : H →L[ℂ] H := ∑ i ∈ S, rankOne ℂ (e i) (e i)
    let W₀ : H →L[ℂ] H := ∑ i ∈ S, rankOne ℂ (e i) (f i)
    ‖sandwichCLM (1 - P) (1 - Q) x‖ ≤
      ‖x‖ - (TauCeti.traceClassTraceCLM ℂ H (mulLeftCLM W₀ x)).re := by
  intro P Q W₀
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  obtain ⟨W₁, hW₁, htr₁⟩ := exists_contraction_trace_ge (sandwichCLM (1 - P) (1 - Q) x) hη
  let U : H →L[ℂ] H := W₀ + (1 - Q) ∘L W₁ ∘L (1 - P)
  have hW₀P : W₀ ∘L P = W₀ := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, W₀, P, sum_apply, rankOne_apply, inner_sum,
      inner_smul_right]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [hf.2 hji.symm, mul_zero])
        (fun hni ↦ (hni hi).elim), inner_self_eq_norm_sq_to_K, hf.1 i]
    simp
  have hQW₀ : Q ∘L W₀ = W₀ := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, Q, W₀, sum_apply, rankOne_apply, inner_sum,
      inner_smul_right]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [he.2 hji.symm, mul_zero])
        (fun hni ↦ (hni hi).elim), inner_self_eq_norm_sq_to_K, he.1 i]
    simp
  have hW₀_norm : ‖W₀‖ ≤ 1 := norm_sum_rankOne_two_le_one e f he hf S
  have hP_norm : ‖P‖ ≤ 1 := norm_sum_rankOne_two_le_one f f hf hf S
  have h1P_norm : ‖1 - P‖ ≤ 1 := norm_one_sub_sum_rankOne_le_one f hf S
  have h1Q_norm : ‖1 - Q‖ ≤ 1 := norm_one_sub_sum_rankOne_le_one e he S
  have hU_norm : ‖U‖ ≤ 1 := by
    refine U.opNorm_le_bound zero_le_one fun v ↦ ?_
    rw [one_mul]
    let u₁ : H := W₀ (P v)
    let u₂ : H := (1 - Q) (W₁ ((1 - P) v))
    have hUv : U v = u₁ + u₂ := by
      have hw : W₀ (P v) = W₀ v := by
        simpa only [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun hW₀P v
      simp [U, u₁, u₂, hw]; abel
    have hu₁ : u₁ = Q (W₀ (P v)) := by
      simpa only [ContinuousLinearMap.comp_apply] using (DFunLike.congr_fun hQW₀ (P v)).symm
    have horth₁₂ : ⟪u₁, u₂⟫_ℂ = 0 := by
      rw [hu₁]
      exact inner_sum_rankOne_comp_one_sub e he S (W₀ (P v)) (W₁ ((1 - P) v))
    have horth₂₁ : ⟪u₂, u₁⟫_ℂ = 0 := by rw [← inner_conj_symm, horth₁₂, map_zero]
    have hU_sq : ‖U v‖ ^ 2 = ‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 := by
      have h1 : ⟪U v, U v⟫_ℂ = ⟪u₁, u₁⟫_ℂ + ⟪u₂, u₂⟫_ℂ := by
        rw [hUv, inner_add_left, inner_add_right, inner_add_right, horth₁₂, horth₂₁]; ring
      have hre := congrArg Complex.re h1
      have hself (w : H) : (⟪w, w⟫_ℂ).re = ‖w‖ ^ 2 := by
        simpa using (norm_sq_eq_re_inner (𝕜 := ℂ) w).symm
      simpa only [hself, Complex.add_re] using hre
    have hv_sq : ‖v‖ ^ 2 = ‖P v‖ ^ 2 + ‖(1 - P) v‖ ^ 2 := by
      have horth_pv : ⟪P v, (1 - P) v⟫_ℂ = 0 := inner_sum_rankOne_comp_one_sub f hf S v v
      have horth_vp : ⟪(1 - P) v, P v⟫_ℂ = 0 := by rw [← inner_conj_symm, horth_pv, map_zero]
      have h1 : ⟪v, v⟫_ℂ = ⟪P v, P v⟫_ℂ + ⟪(1 - P) v, (1 - P) v⟫_ℂ := by
        calc ⟪v, v⟫_ℂ = ⟪P v + (1 - P) v, P v + (1 - P) v⟫_ℂ := by simp
          _ = ⟪P v, P v⟫_ℂ + ⟪(1 - P) v, (1 - P) v⟫_ℂ := by
              rw [inner_add_left, inner_add_right, inner_add_right, horth_pv, horth_vp]; ring
      have hre := congrArg Complex.re h1
      have hself (w : H) : (⟪w, w⟫_ℂ).re = ‖w‖ ^ 2 := by
        simpa using (norm_sq_eq_re_inner (𝕜 := ℂ) w).symm
      simpa only [hself, Complex.add_re] using hre
    have hu₁_le : ‖u₁‖ ≤ ‖P v‖ := (W₀.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _)
      hW₀_norm)
    have hu₂_le : ‖u₂‖ ≤ ‖(1 - P) v‖ :=
      ((1 - Q).le_opNorm _).trans (le_trans (mul_le_of_le_one_left (norm_nonneg _) h1Q_norm)
        ((W₁.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hW₁)))
    have hsq_le : ‖U v‖ ^ 2 ≤ ‖v‖ ^ 2 := by nlinarith [norm_nonneg u₁, norm_nonneg u₂]
    nlinarith [norm_nonneg (U v), norm_nonneg v]
  have htr_eq : TauCeti.traceClassTraceCLM ℂ H (mulLeftCLM U x) =
      TauCeti.traceClassTraceCLM ℂ H (mulLeftCLM W₀ x) +
        TauCeti.traceClassTraceCLM ℂ H
          (mulLeftCLM W₁ (sandwichCLM (1 - P) (1 - Q) x)) := by
    have hadd : mulLeftCLM U x =
        mulLeftCLM W₀ x + mulLeftCLM ((1 - Q) ∘L W₁ ∘L (1 - P)) x := by
      apply TauCeti.OperatorGauge.Carrier.ext; ext v; simp [U]
    have hcyc : TauCeti.traceClassTraceCLM ℂ H (mulLeftCLM ((1 - Q) ∘L W₁ ∘L (1 - P)) x) =
        TauCeti.traceClassTraceCLM ℂ H
          (mulLeftCLM W₁ (sandwichCLM (1 - P) (1 - Q) x)) := by
      have hsan : mulLeftCLM W₁ (sandwichCLM (1 - P) (1 - Q) x) =
          sandwichCLM (W₁ ∘L (1 - P)) (1 - Q) x := by
        apply TauCeti.OperatorGauge.Carrier.ext; ext v; simp [ContinuousLinearMap.comp_assoc]
      rw [hsan, traceClassTraceCLM_sandwichCLM]
    rw [hadd, map_add, hcyc]
  have hU_tr_le : (TauCeti.traceClassTraceCLM ℂ H (mulLeftCLM U x)).re ≤ ‖x‖ :=
    (Complex.re_le_norm _).trans ((TauCeti.norm_traceClassTraceCLM_apply_le _).trans
      (((mulLeftCLM U).le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x)
        ((norm_mulLeftCLM_le U).trans hU_norm))))
  rw [htr_eq, Complex.add_re] at hU_tr_le
  linarith

private lemma trace_sq_plus_corner_off_sq_le {ι : Type*} (e f : ι → H) (he : Orthonormal ℂ e)
    (hf : Orthonormal ℂ f) (S : Finset ι) (x : TraceClassEnd H) :
    let P : H →L[ℂ] H := ∑ i ∈ S, rankOne ℂ (f i) (f i)
    let Q : H →L[ℂ] H := ∑ i ∈ S, rankOne ℂ (e i) (e i)
    let W₀ : H →L[ℂ] H := ∑ i ∈ S, rankOne ℂ (e i) (f i)
    ((TauCeti.traceClassTraceCLM ℂ H (mulLeftCLM W₀ x)).re) ^ 2 +
      ‖sandwichCLM P (1 - Q) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  intro P Q W₀
  set a : ℝ := (TauCeti.traceClassTraceCLM ℂ H (mulLeftCLM W₀ x)).re
  set bnorm : ℝ := ‖sandwichCLM P (1 - Q) x‖
  suffices h : ∀ η : ℝ, 0 < η → η ≤ bnorm → a ^ 2 + (bnorm - η) ^ 2 ≤ ‖x‖ ^ 2 by
    by_cases hb0 : bnorm = 0
    · have hsq0 : a ^ 2 + bnorm ^ 2 = a ^ 2 := by rw [hb0]; ring
      rw [hsq0]
      have ha_le : |a| ≤ ‖x‖ := by
        calc |a| ≤ ‖TauCeti.traceClassTraceCLM ℂ H (mulLeftCLM W₀ x)‖ :=
              Complex.abs_re_le_norm _
          _ ≤ ‖mulLeftCLM W₀ x‖ := TauCeti.norm_traceClassTraceCLM_apply_le _
          _ ≤ ‖W₀‖ * ‖x‖ := ((mulLeftCLM W₀).le_opNorm x).trans
              (mul_le_mul_of_nonneg_right (norm_mulLeftCLM_le W₀) (norm_nonneg x))
          _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right (norm_sum_rankOne_two_le_one e f he hf S)
              (norm_nonneg x)
          _ = ‖x‖ := one_mul _
      rw [← sq_abs a]
      exact pow_le_pow_left₀ (abs_nonneg a) ha_le 2
    · have hb_pos : 0 < bnorm := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hb0)
      have hlim : Filter.Tendsto (fun η : ℝ ↦ a ^ 2 + (bnorm - η) ^ 2) (𝓝[>] 0)
          (𝓝 (a ^ 2 + bnorm ^ 2)) := by
        have hc : Continuous fun η : ℝ ↦ a ^ 2 + (bnorm - η) ^ 2 := by fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      refine le_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsGT hb_pos] with η ⟨hη0, hηb⟩
      exact h η hη0 hηb.le
  intro η hη hηb
  obtain ⟨V, hV, htrV⟩ := exists_contraction_trace_ge (sandwichCLM P (1 - Q) x) hη
  let b : ℝ :=
    (TauCeti.traceClassTraceCLM ℂ H (mulLeftCLM V (sandwichCLM P (1 - Q) x))).re
  have hb_ge : bnorm - η ≤ b := htrV
  have hb_nn : 0 ≤ b := le_trans (sub_nonneg.2 hηb) hb_ge
  let R : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
  have hR_sq : R ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (a ^ 2 + b ^ 2)) with hR0 | hR_pos
  · have ha0 : a = 0 := by nlinarith [hR_sq, hR0]
    have hb0 : b = 0 := by nlinarith [hR_sq, hR0]
    have hbn_sub : bnorm - η = 0 := by linarith
    simp [ha0, hbn_sub]
  · let c : ℝ := a / R
    let s : ℝ := b / R
    have hcs : c ^ 2 + s ^ 2 = 1 := by
      dsimp only [c, s]
      rw [div_pow, div_pow, ← add_div, ← hR_sq, div_self (pow_ne_zero 2 hR_pos.ne')]
    let U : H →L[ℂ] H := (c : ℂ) • W₀ + (s : ℂ) • ((1 - Q) ∘L V ∘L P)
    have hW₀P : W₀ ∘L P = W₀ := by
      ext v
      simp only [ContinuousLinearMap.comp_apply, W₀, P, sum_apply, rankOne_apply, inner_sum,
        inner_smul_right]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [hf.2 hji.symm, mul_zero])
          (fun hni ↦ (hni hi).elim), inner_self_eq_norm_sq_to_K, hf.1 i]
      simp
    have hQW₀ : Q ∘L W₀ = W₀ := by
      ext v
      simp only [ContinuousLinearMap.comp_apply, Q, W₀, sum_apply, rankOne_apply, inner_sum,
        inner_smul_right]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [he.2 hji.symm, mul_zero])
          (fun hni ↦ (hni hi).elim), inner_self_eq_norm_sq_to_K, he.1 i]
      simp
    have hW₀_norm : ‖W₀‖ ≤ 1 := norm_sum_rankOne_two_le_one e f he hf S
    have hP_norm : ‖P‖ ≤ 1 := norm_sum_rankOne_two_le_one f f hf hf S
    have h1Q_norm : ‖1 - Q‖ ≤ 1 := norm_one_sub_sum_rankOne_le_one e he S
    have hU_norm : ‖U‖ ≤ 1 := by
      refine U.opNorm_le_bound zero_le_one fun v ↦ ?_
      rw [one_mul]
      let u₁ : H := (c : ℂ) • W₀ (P v)
      let u₂ : H := (s : ℂ) • (1 - Q) (V (P v))
      have hUv : U v = u₁ + u₂ := by
        have hw : W₀ (P v) = W₀ v := by
          simpa only [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun hW₀P v
        simp [U, u₁, u₂, hw]
      have hu₁ : u₁ = Q ((c : ℂ) • W₀ (P v)) := by
        have hq : Q (W₀ (P v)) = W₀ (P v) := by
          simpa only [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun hQW₀ (P v)
        rw [map_smul, hq]
      have horth₁₂ : ⟪u₁, u₂⟫_ℂ = 0 := by
        rw [hu₁]
        change ⟪Q ((c : ℂ) • W₀ (P v)), (s : ℂ) • ((1 - Q) (V (P v)))⟫_ℂ = 0
        rw [inner_smul_right, inner_sum_rankOne_comp_one_sub e he S, mul_zero]
      have horth₂₁ : ⟪u₂, u₁⟫_ℂ = 0 := by rw [← inner_conj_symm, horth₁₂, map_zero]
      have hU_sq : ‖U v‖ ^ 2 = ‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 := by
        have h1 : ⟪U v, U v⟫_ℂ = ⟪u₁, u₁⟫_ℂ + ⟪u₂, u₂⟫_ℂ := by
          rw [hUv, inner_add_left, inner_add_right, inner_add_right, horth₁₂, horth₂₁]; ring
        have hre := congrArg Complex.re h1
        have hself (w : H) : (⟪w, w⟫_ℂ).re = ‖w‖ ^ 2 := by
          simpa using (norm_sq_eq_re_inner (𝕜 := ℂ) w).symm
        simpa only [hself, Complex.add_re] using hre
      have hu₁_le : ‖u₁‖ ≤ |c| * ‖P v‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left ((W₀.le_opNorm _).trans
          (mul_le_of_le_one_left (norm_nonneg _) hW₀_norm)) (abs_nonneg c)
      have hu₂_le : ‖u₂‖ ≤ |s| * ‖P v‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg s)
        exact ((1 - Q).le_opNorm _).trans (le_trans (mul_le_of_le_one_left (norm_nonneg _) h1Q_norm)
          ((V.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hV)))
      have hPv_le : ‖P v‖ ≤ ‖v‖ := (P.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg v)
        hP_norm)
      have hsq_le : ‖U v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
        calc ‖U v‖ ^ 2 = ‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 := hU_sq
          _ ≤ (|c| * ‖P v‖) ^ 2 + (|s| * ‖P v‖) ^ 2 :=
              add_le_add (pow_le_pow_left₀ (norm_nonneg _) hu₁_le 2)
                (pow_le_pow_left₀ (norm_nonneg _) hu₂_le 2)
          _ = (c ^ 2 + s ^ 2) * ‖P v‖ ^ 2 := by rw [mul_pow, mul_pow, sq_abs, sq_abs]; ring
          _ = ‖P v‖ ^ 2 := by rw [hcs, one_mul]
          _ ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hPv_le 2
      nlinarith [norm_nonneg (U v), norm_nonneg v]
    have htr_eq : (TauCeti.traceClassTraceCLM ℂ H (mulLeftCLM U x)).re = c * a + s * b := by
      have hsplit : mulLeftCLM U x =
          (c : ℂ) • mulLeftCLM W₀ x +
            (s : ℂ) • mulLeftCLM ((1 - Q) ∘L V ∘L P) x := by
        apply TauCeti.OperatorGauge.Carrier.ext; ext v; simp [U]
      have hcyc : TauCeti.traceClassTraceCLM ℂ H (mulLeftCLM ((1 - Q) ∘L V ∘L P) x) =
          TauCeti.traceClassTraceCLM ℂ H
            (mulLeftCLM V (sandwichCLM P (1 - Q) x)) := by
        have hsan : mulLeftCLM V (sandwichCLM P (1 - Q) x) =
            sandwichCLM (V ∘L P) (1 - Q) x := by
          apply TauCeti.OperatorGauge.Carrier.ext; ext v; simp [ContinuousLinearMap.comp_assoc]
        rw [hsan, traceClassTraceCLM_sandwichCLM]
      rw [hsplit, map_add, map_smul, map_smul, hcyc, Complex.add_re, smul_eq_mul, smul_eq_mul,
        Complex.mul_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      simp [a, b]
    have hR_le : R ≤ ‖x‖ := by
      have h1 : R = c * a + s * b := by
        dsimp only [c, s]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← sq, ← sq, ← hR_sq, sq,
          mul_div_cancel_right₀ R hR_pos.ne']
      have h2 := (Complex.re_le_norm _).trans ((TauCeti.norm_traceClassTraceCLM_apply_le _).trans
        (((mulLeftCLM U).le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x)
          ((norm_mulLeftCLM_le U).trans hU_norm))))
      linarith
    have hR_sq_le : a ^ 2 + b ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [← hR_sq]; exact pow_le_pow_left₀ hR_pos.le hR_le 2
    nlinarith [mul_nonneg (sub_nonneg.2 hηb) (sub_nonneg.2 hb_ge),
      show 0 ≤ b ^ 2 - (bnorm - η) ^ 2 by nlinarith]

private lemma toContinuousLinearMap_sum {ι : Type*} (s : Finset ι)
    (f : ι → TraceClassEnd H) :
    (∑ i ∈ s, f i).toContinuousLinearMap = ∑ i ∈ s, (f i).toContinuousLinearMap := by
  let L : TraceClassEnd H →L[ℂ] (H →L[ℂ] H) :=
    TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL _
  have hL (z : TraceClassEnd H) : z.toContinuousLinearMap = L z :=
    (TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply z).symm
  simp only [hL, map_sum]

private lemma sandwichCLM_rankOne_sum_eq {ι : Type*} (u w : ι → H) (S : Finset ι)
    (z : TraceClassEnd H) :
    let P : H →L[ℂ] H := ∑ i ∈ S, rankOne ℂ (w i) (w i)
    let Q : H →L[ℂ] H := ∑ j ∈ S, rankOne ℂ (u j) (u j)
    sandwichCLM P Q z =
      ∑ i ∈ S, ∑ j ∈ S,
        TauCeti.traceClassTraceCLM ℂ H (mulLeftCLM (rankOne ℂ (u j) (w i)) z) •
          traceClassRankOne (w i) (u j) := by
  intro P Q
  apply TauCeti.OperatorGauge.Carrier.ext; ext v
  have htr (i j : ι) :
      TauCeti.traceClassTraceCLM ℂ H (mulLeftCLM (rankOne ℂ (u j) (w i)) z) =
        ⟪w i, z.toContinuousLinearMap (u j)⟫_ℂ := by
    rw [traceClassTraceCLM_mulLeft_eq_mulRight, TauCeti.traceClassTraceCLM_apply,
      toContinuousLinearMap_mulRightCLM]
    have hcomp : z.toContinuousLinearMap ∘L rankOne ℂ (u j) (w i) =
        rankOne ℂ (z.toContinuousLinearMap (u j)) (w i) := by
      ext y; simp [rankOne_apply]
    rw [hcomp, ContinuousLinearMap.operatorTrace_rankOne]
  have hrhs_v :
      (∑ i ∈ S, ∑ j ∈ S,
        TauCeti.traceClassTraceCLM ℂ H (mulLeftCLM (rankOne ℂ (u j) (w i)) z) •
          traceClassRankOne (w i) (u j)).toContinuousLinearMap v =
        ∑ i ∈ S, ∑ j ∈ S,
          (⟪w i, z.toContinuousLinearMap (u j)⟫_ℂ * ⟪u j, v⟫_ℂ) • w i := by
    rw [toContinuousLinearMap_sum]
    simp only [sum_apply, toContinuousLinearMap_sum,
      TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul, smul_apply, htr,
      toContinuousLinearMap_traceClassRankOne, rankOne_apply, smul_smul]
  rw [hrhs_v, toContinuousLinearMap_sandwichCLM, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]
  have hQv : Q v = ∑ j ∈ S, ⟪u j, v⟫_ℂ • u j := by simp only [Q, sum_apply, rankOne_apply]
  rw [hQv, map_sum]
  simp only [map_smul, map_sum]
  simp only [P, sum_apply, rankOne_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm]

/-- **Arazy's Radon-Riesz property in trace norm** (`[A81]`): for any filter `l` on an index type
`ι`, a net `x : ι → TraceClassEnd H` converges in trace norm to `y` if and only if
`‖x n‖ → ‖y‖` and `Tr(B (x n)) → Tr(B y)` for every `B : H →L[ℂ] H`. -/
theorem tendsto_traceClass_iff_tendsto_norm_and_weak {ι : Type*} {l : Filter ι}
    {x : ι → TraceClassEnd H} {y : TraceClassEnd H} :
    Tendsto x l (𝓝 y) ↔
      Tendsto (fun n ↦ ‖x n‖) l (𝓝 ‖y‖) ∧
      ∀ B : H →L[ℂ] H,
        Tendsto (fun n ↦ TauCeti.traceClassTraceCLM ℂ H (mulLeftCLM B (x n))) l
          (𝓝 (TauCeti.traceClassTraceCLM ℂ H (mulLeftCLM B y))) := by
  constructor
  · intro hxy
    refine ⟨(continuous_norm.tendsto y).comp hxy, fun B ↦ ?_⟩
    exact (((TauCeti.traceClassTraceCLM ℂ H).comp (mulLeftCLM B)).continuous.tendsto
      y).comp hxy
  · rintro ⟨hnorm, hweak⟩
    rw [Metric.tendsto_nhds]; intro ε hε
    by_cases hy0 : y = 0
    · subst hy0; rw [norm_zero] at hnorm
      refine (Metric.tendsto_nhds.1 hnorm ε hε).mono fun n hn ↦ ?_
      rw [Real.dist_eq, sub_zero, abs_norm] at hn
      simpa only [dist_zero_right] using hn
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy0
    let δ : ℝ := min (ε / 40) (min (‖y‖ / 4) (ε ^ 2 / (800 * ‖y‖)))
    have hδ_pos : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
    have hδ_eps : δ ≤ ε / 40 := min_le_left _ _
    have hδ_y : δ ≤ ‖y‖ / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hδ_sq : δ ≤ ε ^ 2 / (800 * ‖y‖) := le_trans (min_le_right _ _) (min_le_right _ _)
    obtain ⟨κ, e, f, σ, he, hf, hσ₀, _, _, hhas⟩ := exists_schmidt_traceClass y
    rw [HasSum, SummationFilter.unconditional_filter] at hhas
    obtain ⟨S, hS⟩ := Filter.eventually_atTop.1 ((Metric.tendsto_nhds.1 hhas) δ hδ_pos)
    let yS : TraceClassEnd H :=
      ∑ i ∈ S, (σ i : ℂ) • traceClassRankOne (f i) (e i)
    have hyS_dist : ‖y - yS‖ < δ := by
      simpa only [yS, dist_comm, dist_eq_norm] using hS S le_rfl
    let P : H →L[ℂ] H := ∑ i ∈ S, rankOne ℂ (f i) (f i)
    let Q : H →L[ℂ] H := ∑ i ∈ S, rankOne ℂ (e i) (e i)
    let W₀ : H →L[ℂ] H := ∑ i ∈ S, rankOne ℂ (e i) (f i)
    have hP_norm : ‖P‖ ≤ 1 := norm_sum_rankOne_two_le_one f f hf hf S
    have hQ_norm : ‖Q‖ ≤ 1 := norm_sum_rankOne_two_le_one e e he he S
    have h1P_norm : ‖1 - P‖ ≤ 1 := norm_one_sub_sum_rankOne_le_one f hf S
    have h1Q_norm : ‖1 - Q‖ ≤ 1 := norm_one_sub_sum_rankOne_le_one e he S
    have hW₀_norm : ‖W₀‖ ≤ 1 := norm_sum_rankOne_two_le_one e f he hf S
    have hyS_v (w : H) :
        yS.toContinuousLinearMap w = ∑ j ∈ S, (σ j : ℂ) • (⟪e j, w⟫_ℂ • f j) := by
      simp only [yS, toContinuousLinearMap_sum, sum_apply,
        TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul, smul_apply,
        toContinuousLinearMap_traceClassRankOne, rankOne_apply]
    have hP_f {j : κ} (hj : j ∈ S) : P (f j) = f j := by
      simp only [P, sum_apply, rankOne_apply]
      rw [Finset.sum_eq_single j (fun i _ hij ↦ by rw [hf.2 hij, zero_smul])
          (fun hnj ↦ (hnj hj).elim), inner_self_eq_norm_sq_to_K, hf.1 j]
      simp
    have hyS_P : P ∘L yS.toContinuousLinearMap = yS.toContinuousLinearMap := by
      ext v
      rw [ContinuousLinearMap.comp_apply, hyS_v, map_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [map_smul, map_smul, hP_f hj]
    have he_Q {j : κ} (hj : j ∈ S) (v : H) : ⟪e j, Q v⟫_ℂ = ⟪e j, v⟫_ℂ := by
      simp only [Q, sum_apply, rankOne_apply, inner_sum, inner_smul_right]
      rw [Finset.sum_eq_single j (fun i _ hij ↦ by rw [he.2 hij.symm, mul_zero])
          (fun hni ↦ (hni hj).elim), inner_self_eq_norm_sq_to_K, he.1 j]
      simp
    have hyS_Q : yS.toContinuousLinearMap ∘L Q = yS.toContinuousLinearMap := by
      ext v
      rw [ContinuousLinearMap.comp_apply, hyS_v, hyS_v]
      exact Finset.sum_congr rfl fun j hj ↦ by rw [he_Q hj v]
    have hyS_PQ' : sandwichCLM P (1 - Q) yS = 0 := by
      apply TauCeti.OperatorGauge.Carrier.ext; ext v
      rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_zero, zero_apply,
        toContinuousLinearMap_sandwichCLM, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, sub_apply, one_apply_eq_self, map_sub]
      have hqv : yS.toContinuousLinearMap (Q v) = yS.toContinuousLinearMap v :=
        congrArg (fun T : H →L[ℂ] H ↦ T v) hyS_Q
      rw [hqv, sub_self, map_zero]
    have hyS_P'Q : sandwichCLM (1 - P) Q yS = 0 := by
      apply TauCeti.OperatorGauge.Carrier.ext; ext v
      rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_zero, zero_apply,
        toContinuousLinearMap_sandwichCLM, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, sub_apply, one_apply_eq_self]
      have hqv : yS.toContinuousLinearMap (Q v) = yS.toContinuousLinearMap v :=
        congrArg (fun T : H →L[ℂ] H ↦ T v) hyS_Q
      have hpv : P (yS.toContinuousLinearMap v) = yS.toContinuousLinearMap v :=
        congrArg (fun T : H →L[ℂ] H ↦ T v) hyS_P
      rw [hqv, hpv, sub_self]
    have hyS_P'Q' : sandwichCLM (1 - P) (1 - Q) yS = 0 := by
      apply TauCeti.OperatorGauge.Carrier.ext; ext v
      rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_zero, zero_apply,
        toContinuousLinearMap_sandwichCLM, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply]
      simp only [sub_apply, one_apply_eq_self, map_sub]
      have hqv : yS.toContinuousLinearMap (Q v) = yS.toContinuousLinearMap v :=
        congrArg (fun T : H →L[ℂ] H ↦ T v) hyS_Q
      rw [hqv]; simp
    have hyS_tr :
        (TauCeti.traceClassTraceCLM ℂ H (mulLeftCLM W₀ yS)).re = ∑ i ∈ S, σ i := by
      have hc : TauCeti.traceClassTraceCLM ℂ H (mulLeftCLM W₀ yS) = ∑ i ∈ S, (σ i : ℂ) := by
        simp only [yS, map_sum, map_smul, smul_eq_mul]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hmul : mulLeftCLM W₀ (traceClassRankOne (f i) (e i)) =
            traceClassRankOne (e i) (e i) := by
          apply TauCeti.OperatorGauge.Carrier.ext; ext v
          simp only [toContinuousLinearMap_mulLeftCLM,
            toContinuousLinearMap_traceClassRankOne, ContinuousLinearMap.comp_apply,
            W₀, sum_apply, rankOne_apply, inner_smul_right]
          rw [Finset.sum_eq_single i (fun k _ hki ↦ by
            rw [hf.2 hki, mul_zero, zero_smul]) (fun hni ↦ (hni hi).elim),
            inner_self_eq_norm_sq_to_K, hf.1 i]
          simp
        rw [hmul, traceClassTraceCLM_traceClassRankOne, inner_self_eq_norm_sq_to_K, he.1 i]
        simp
      rw [hc, ← Complex.ofReal_sum, Complex.ofReal_re]
    have hyS_sum_ge : ‖y‖ - δ ≤ ∑ i ∈ S, σ i := by
      have hyS_le : ‖yS‖ ≤ ∑ i ∈ S, σ i := by
        refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hσ₀ i),
          norm_traceClassRankOne, hf.1 i, he.1 i, mul_one, mul_one]
      have htri : ‖y‖ ≤ ‖yS‖ + ‖y - yS‖ := by
        simpa only [add_sub_cancel] using norm_add_le yS (y - yS)
      linarith
    have hWy_ge : ‖y‖ - 2 * δ <
        (TauCeti.traceClassTraceCLM ℂ H (mulLeftCLM W₀ y)).re := by
      have herr : |(TauCeti.traceClassTraceCLM ℂ H (mulLeftCLM W₀ (y - yS))).re| ≤
          ‖y - yS‖ :=
        (Complex.abs_re_le_norm _).trans ((TauCeti.norm_traceClassTraceCLM_apply_le _).trans
          (((mulLeftCLM W₀).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _)
            ((norm_mulLeftCLM_le W₀).trans hW₀_norm))))
      have hre : (TauCeti.traceClassTraceCLM ℂ H (mulLeftCLM W₀ y)).re =
          (TauCeti.traceClassTraceCLM ℂ H (mulLeftCLM W₀ yS)).re +
            (TauCeti.traceClassTraceCLM ℂ H (mulLeftCLM W₀ (y - yS))).re := by
        have hsp : y = yS + (y - yS) := (add_sub_cancel yS y).symm
        conv_lhs => rw [hsp, map_add, map_add, Complex.add_re]
      rw [hre, hyS_tr]
      linarith [neg_abs_le (TauCeti.traceClassTraceCLM ℂ H (mulLeftCLM W₀ (y - yS))).re]
    have hev_norm : ∀ᶠ n in l, |‖x n‖ - ‖y‖| < δ := by
      simpa only [Real.dist_eq] using Metric.tendsto_nhds.1 hnorm δ hδ_pos
    have hev_W₀ : ∀ᶠ n in l,
        ‖TauCeti.traceClassTraceCLM ℂ H (mulLeftCLM W₀ (x n)) -
          TauCeti.traceClassTraceCLM ℂ H (mulLeftCLM W₀ y)‖ < δ := by
      simpa only [dist_eq_norm] using Metric.tendsto_nhds.1 (hweak W₀) δ hδ_pos
    have hev_A : ∀ᶠ n in l, ‖sandwichCLM P Q (x n - y)‖ < δ := by
      let m : ℕ := S.card * S.card
      let η : ℝ := δ / (m + 1 : ℝ)
      have hη_pos : 0 < η := by positivity
      have hev_ij : ∀ p ∈ S.product S, ∀ᶠ n in l,
          ‖TauCeti.traceClassTraceCLM ℂ H
              (mulLeftCLM (rankOne ℂ (e p.2) (f p.1)) (x n)) -
            TauCeti.traceClassTraceCLM ℂ H
              (mulLeftCLM (rankOne ℂ (e p.2) (f p.1)) y)‖ < η := fun p _ ↦ by
        simpa only [dist_eq_norm] using
          Metric.tendsto_nhds.1 (hweak (rankOne ℂ (e p.2) (f p.1))) η hη_pos
      have hev_all := (Filter.eventually_all_finset (S.product S)).2 hev_ij
      refine hev_all.mono fun n hn ↦ ?_
      rw [sandwichCLM_rankOne_sum_eq e f S (x n - y)]
      have hle : ‖∑ i ∈ S, ∑ j ∈ S,
          TauCeti.traceClassTraceCLM ℂ H (mulLeftCLM (rankOne ℂ (e j) (f i)) (x n - y)) •
            traceClassRankOne (f i) (e j)‖ ≤
          ∑ i ∈ S, ∑ j ∈ S, η := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_))
        rw [norm_smul, norm_traceClassRankOne, hf.1 i, he.1 j, mul_one, mul_one,
          map_sub, map_sub]
        exact (hn (i, j) (Finset.mem_product.2 ⟨hi, hj⟩)).le
      have hsum_eq : (∑ _i ∈ S, ∑ _j ∈ S, η) = (m : ℝ) * η := by
        simp [m, mul_assoc]
      calc ‖∑ i ∈ S, ∑ j ∈ S,
              TauCeti.traceClassTraceCLM ℂ H
                  (mulLeftCLM (rankOne ℂ (e j) (f i)) (x n - y)) •
                traceClassRankOne (f i) (e j)‖
          ≤ (m : ℝ) * (δ / (m + 1 : ℝ)) := hle.trans_eq hsum_eq
        _ < δ := by
            rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
            linarith
    refine (hev_norm.and (hev_W₀.and hev_A)).mono fun n ⟨hn_norm, hn_W₀, hn_A⟩ ↦ ?_
    have hxn_lt : ‖x n‖ < ‖y‖ + δ := by linarith [abs_lt.1 hn_norm]
    have hW₀_re_gt : ‖y‖ - 3 * δ <
        (TauCeti.traceClassTraceCLM ℂ H (mulLeftCLM W₀ (x n))).re := by
      have h1 : |(TauCeti.traceClassTraceCLM ℂ H (mulLeftCLM W₀ (x n))).re -
          (TauCeti.traceClassTraceCLM ℂ H (mulLeftCLM W₀ y)).re| < δ := by
        have hsub := Complex.abs_re_le_norm
          (TauCeti.traceClassTraceCLM ℂ H (mulLeftCLM W₀ (x n)) -
            TauCeti.traceClassTraceCLM ℂ H (mulLeftCLM W₀ y))
        rw [Complex.sub_re] at hsub
        exact hsub.trans_lt hn_W₀
      linarith [abs_lt.1 h1]
    have hW₀_pos : 0 < ‖y‖ - 3 * δ := by linarith
    have hD_lt : ‖sandwichCLM (1 - P) (1 - Q) (x n)‖ < 4 * δ := by
      have hle := trace_corner_diag_le e f he hf S (x n)
      linarith
    have hB_sq : ‖sandwichCLM P (1 - Q) (x n)‖ ^ 2 ≤ 8 * δ * ‖y‖ := by
      have h1 := trace_sq_plus_corner_off_sq_le e f he hf S (x n)
      have hR_sq : (‖y‖ - 3 * δ) ^ 2 ≤
          ((TauCeti.traceClassTraceCLM ℂ H (mulLeftCLM W₀ (x n))).re) ^ 2 :=
        pow_le_pow_left₀ hW₀_pos.le hW₀_re_gt.le 2
      have hX_sq : ‖x n‖ ^ 2 ≤ (‖y‖ + δ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxn_lt.le 2
      linarith [sq_nonneg δ]
    have hB_le : ‖sandwichCLM P (1 - Q) (x n)‖ ≤ ε / 10 := by
      have hsq : ‖sandwichCLM P (1 - Q) (x n)‖ ^ 2 ≤ (ε / 10) ^ 2 :=
        hB_sq.trans (by
          calc 8 * δ * ‖y‖ ≤ 8 * (ε ^ 2 / (800 * ‖y‖)) * ‖y‖ := by gcongr
            _ = (ε / 10) ^ 2 := by field_simp [hy_pos.ne']; norm_num)
      exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq
    have hC_sq : ‖sandwichCLM (1 - P) Q (x n)‖ ^ 2 ≤ 8 * δ * ‖y‖ := by
      have h1 := trace_sq_plus_corner_off_sq_le f e hf he S (traceClassAdjointLIE (x n))
      dsimp only at h1
      have hadj_norm : ‖sandwichCLM (∑ i ∈ S, rankOne ℂ (e i) (e i))
          (1 - ∑ i ∈ S, rankOne ℂ (f i) (f i)) (traceClassAdjointLIE (x n))‖ =
          ‖sandwichCLM (1 - P) Q (x n)‖ := by
        rw [← traceClassAdjointLIE.norm_map (sandwichCLM (1 - P) Q (x n))]
        congr 1; apply TauCeti.OperatorGauge.Carrier.ext
        have hPsym : ContinuousLinearMap.adjoint P = P := by
          dsimp only [P]; rw [map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ InnerProductSpace.adjoint_rankOne _ _
        have hQsym : ContinuousLinearMap.adjoint Q = Q := by
          dsimp only [Q]; rw [map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ InnerProductSpace.adjoint_rankOne _ _
        simp only [toContinuousLinearMap_traceClassAdjointLIE,
          toContinuousLinearMap_sandwichCLM, ContinuousLinearMap.adjoint_comp, map_sub,
          ContinuousLinearMap.adjoint_one, hPsym, hQsym, ContinuousLinearMap.comp_assoc]
        rfl
      have hW₀_adj : (TauCeti.traceClassTraceCLM ℂ H (mulLeftCLM
          (∑ i ∈ S, rankOne ℂ (f i) (e i)) (traceClassAdjointLIE (x n)))).re =
          (TauCeti.traceClassTraceCLM ℂ H (mulLeftCLM W₀ (x n))).re := by
        have hadj_W₀ : (∑ i ∈ S, rankOne ℂ (f i) (e i)) = ContinuousLinearMap.adjoint W₀ := by
          dsimp only [W₀]; rw [map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ (InnerProductSpace.adjoint_rankOne _ _).symm
        have heq_adj : mulLeftCLM (ContinuousLinearMap.adjoint W₀)
            (traceClassAdjointLIE (x n)) =
            traceClassAdjointLIE (mulRightCLM W₀ (x n)) := by
          apply TauCeti.OperatorGauge.Carrier.ext
          rw [toContinuousLinearMap_mulLeftCLM,
            toContinuousLinearMap_traceClassAdjointLIE,
            toContinuousLinearMap_traceClassAdjointLIE,
            toContinuousLinearMap_mulRightCLM, ContinuousLinearMap.adjoint_comp]
        rw [hadj_W₀, heq_adj, traceClassTraceCLM_adjoint,
          ← traceClassTraceCLM_mulLeft_eq_mulRight]
        simp
      rw [hadj_norm, hW₀_adj, traceClassAdjointLIE.norm_map] at h1
      have hR_sq : (‖y‖ - 3 * δ) ^ 2 ≤
          ((TauCeti.traceClassTraceCLM ℂ H (mulLeftCLM W₀ (x n))).re) ^ 2 :=
        pow_le_pow_left₀ hW₀_pos.le hW₀_re_gt.le 2
      have hX_sq : ‖x n‖ ^ 2 ≤ (‖y‖ + δ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxn_lt.le 2
      linarith [sq_nonneg δ]
    have hC_le : ‖sandwichCLM (1 - P) Q (x n)‖ ≤ ε / 10 := by
      have hsq : ‖sandwichCLM (1 - P) Q (x n)‖ ^ 2 ≤ (ε / 10) ^ 2 :=
        hC_sq.trans (by
          calc 8 * δ * ‖y‖ ≤ 8 * (ε ^ 2 / (800 * ‖y‖)) * ‖y‖ := by gcongr
            _ = (ε / 10) ^ 2 := by field_simp [hy_pos.ne']; norm_num)
      exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq
    have hyB : ‖sandwichCLM P (1 - Q) y‖ < δ := by
      rw [show sandwichCLM P (1 - Q) y = sandwichCLM P (1 - Q) (y - yS) by
        rw [map_sub, hyS_PQ', sub_zero]]
      exact ((sandwichCLM P (1 - Q)).le_opNorm _).trans_lt (by
        calc ‖sandwichCLM P (1 - Q)‖ * ‖y - yS‖
            ≤ (‖P‖ * ‖1 - Q‖) * ‖y - yS‖ :=
              mul_le_mul_of_nonneg_right (norm_sandwichCLM_le P (1 - Q)) (norm_nonneg _)
          _ ≤ (1 * 1) * ‖y - yS‖ := by gcongr
          _ < δ := by linarith)
    have hyC : ‖sandwichCLM (1 - P) Q y‖ < δ := by
      rw [show sandwichCLM (1 - P) Q y = sandwichCLM (1 - P) Q (y - yS) by
        rw [map_sub, hyS_P'Q, sub_zero]]
      exact ((sandwichCLM (1 - P) Q).le_opNorm _).trans_lt (by
        calc ‖sandwichCLM (1 - P) Q‖ * ‖y - yS‖
            ≤ (‖1 - P‖ * ‖Q‖) * ‖y - yS‖ :=
              mul_le_mul_of_nonneg_right (norm_sandwichCLM_le (1 - P) Q) (norm_nonneg _)
          _ ≤ (1 * 1) * ‖y - yS‖ := by gcongr
          _ < δ := by linarith)
    have hyD : ‖sandwichCLM (1 - P) (1 - Q) y‖ < δ := by
      rw [show sandwichCLM (1 - P) (1 - Q) y =
        sandwichCLM (1 - P) (1 - Q) (y - yS) by rw [map_sub, hyS_P'Q', sub_zero]]
      exact ((sandwichCLM (1 - P) (1 - Q)).le_opNorm _).trans_lt (by
        calc ‖sandwichCLM (1 - P) (1 - Q)‖ * ‖y - yS‖
            ≤ (‖1 - P‖ * ‖1 - Q‖) * ‖y - yS‖ :=
              mul_le_mul_of_nonneg_right (norm_sandwichCLM_le (1 - P) (1 - Q))
                (norm_nonneg _)
          _ ≤ (1 * 1) * ‖y - yS‖ := by gcongr
          _ < δ := by linarith)
    have hsplit (z : TraceClassEnd H) :
        z = sandwichCLM P Q z + sandwichCLM P (1 - Q) z +
          sandwichCLM (1 - P) Q z + sandwichCLM (1 - P) (1 - Q) z := by
      apply TauCeti.OperatorGauge.Carrier.ext; ext v; simp
    have hdiff : x n - y = sandwichCLM P Q (x n - y) +
        (sandwichCLM P (1 - Q) (x n) - sandwichCLM P (1 - Q) y) +
        (sandwichCLM (1 - P) Q (x n) - sandwichCLM (1 - P) Q y) +
        (sandwichCLM (1 - P) (1 - Q) (x n) - sandwichCLM (1 - P) (1 - Q) y) := by
      conv_lhs => rw [hsplit (x n), hsplit y]
      rw [map_sub]
      abel
    rw [dist_eq_norm, hdiff]
    have htri := (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hn_A.le
        ((norm_sub_le _ _).trans (add_le_add hB_le hyB.le))))
        ((norm_sub_le _ _).trans (add_le_add hC_le hyC.le))))
      ((norm_sub_le _ _).trans (add_le_add hD_lt.le hyD.le)))
    linarith

/-! ### Section 4: Weak-to-strong convergence for quantum channels -/

/-- A bounded superoperator `M` on `TraceClassEnd H` is **weakly power-convergent** to
`P` if `lim_{n → ∞} Tr(B M^n(x)) = Tr(B P(x))` for every `B : H →L[ℂ] H` and
`x : TraceClassEnd H`. -/
def IsWeaklyPowerConvergentTo
    (M P : TraceClassEnd H →L[ℂ] TraceClassEnd H) : Prop :=
  ∀ (B : H →L[ℂ] H) (x : TraceClassEnd H),
    Tendsto (fun n : ℕ ↦ TauCeti.traceClassTraceCLM ℂ H (mulLeftCLM B ((M ^ n) x)))
      atTop (𝓝 (TauCeti.traceClassTraceCLM ℂ H (mulLeftCLM B (P x))))

theorem isWeaklyPowerConvergentTo_def
    (M P : TraceClassEnd H →L[ℂ] TraceClassEnd H) :
    IsWeaklyPowerConvergentTo M P =
      ∀ (B : H →L[ℂ] H) (x : TraceClassEnd H),
        Tendsto (fun n : ℕ ↦ TauCeti.traceClassTraceCLM ℂ H (mulLeftCLM B ((M ^ n) x)))
          atTop (𝓝 (TauCeti.traceClassTraceCLM ℂ H (mulLeftCLM B (P x)))) := by rfl

@[simp, grind =]
theorem isWeaklyPowerConvergentTo_iff
    {M P : TraceClassEnd H →L[ℂ] TraceClassEnd H} :
    IsWeaklyPowerConvergentTo M P ↔
      ∀ (B : H →L[ℂ] H) (x : TraceClassEnd H),
        Tendsto (fun n : ℕ ↦ TauCeti.traceClassTraceCLM ℂ H (mulLeftCLM B ((M ^ n) x)))
          atTop (𝓝 (TauCeti.traceClassTraceCLM ℂ H (mulLeftCLM B (P x)))) := by rfl

/-- A contraction `C₀`-semigroup `S` on `TraceClassEnd H` is **weakly mixing** to `P` if
`lim_{γ → ∞} Tr(B S(γ)(x)) = Tr(B P(x))` for every `B : H →L[ℂ] H` and
`x : TraceClassEnd H`. -/
def IsWeaklyMixingTo (S : ContractionSemigroup (TraceClassEnd H))
    (P : TraceClassEnd H →L[ℂ] TraceClassEnd H) : Prop :=
  ∀ (B : H →L[ℂ] H) (x : TraceClassEnd H),
    Tendsto
      (fun γ : ℝ ↦ TauCeti.traceClassTraceCLM ℂ H (mulLeftCLM B (S.realOperator γ x)))
      atTop (𝓝 (TauCeti.traceClassTraceCLM ℂ H (mulLeftCLM B (P x))))

theorem isWeaklyMixingTo_def (S : ContractionSemigroup (TraceClassEnd H))
    (P : TraceClassEnd H →L[ℂ] TraceClassEnd H) :
    IsWeaklyMixingTo S P =
      ∀ (B : H →L[ℂ] H) (x : TraceClassEnd H),
        Tendsto
          (fun γ : ℝ ↦
            TauCeti.traceClassTraceCLM ℂ H (mulLeftCLM B (S.realOperator γ x)))
          atTop (𝓝 (TauCeti.traceClassTraceCLM ℂ H (mulLeftCLM B (P x)))) := by rfl

@[simp, grind =]
theorem isWeaklyMixingTo_iff {S : ContractionSemigroup (TraceClassEnd H)}
    {P : TraceClassEnd H →L[ℂ] TraceClassEnd H} :
    IsWeaklyMixingTo S P ↔
      ∀ (B : H →L[ℂ] H) (x : TraceClassEnd H),
        Tendsto
          (fun γ : ℝ ↦
            TauCeti.traceClassTraceCLM ℂ H (mulLeftCLM B (S.realOperator γ x)))
          atTop (𝓝 (TauCeti.traceClassTraceCLM ℂ H (mulLeftCLM B (P x)))) := by rfl

private lemma isTraceClassPositive_of_weak_limit {ι : Type*} {l : Filter ι} [l.NeBot]
    {f : ι → TraceClassEnd H} {y : TraceClassEnd H}
    (hf_pos : ∀ n : ι, IsTraceClassPositive (f n))
    (hweak : ∀ B : H →L[ℂ] H,
      Tendsto (fun n ↦ TauCeti.traceClassTraceCLM ℂ H (mulLeftCLM B (f n))) l
        (𝓝 (TauCeti.traceClassTraceCLM ℂ H (mulLeftCLM B y)))) :
    IsTraceClassPositive y := by
  rw [isTraceClassPositive_iff, ContinuousLinearMap.isPositive_iff_complex]
  intro v
  have htr_inner (z : TraceClassEnd H) :
      TauCeti.traceClassTraceCLM ℂ H (mulLeftCLM (rankOne ℂ v v) z) =
        ⟪v, z.toContinuousLinearMap v⟫_ℂ := by
    rw [traceClassTraceCLM_mulLeft_eq_mulRight, TauCeti.traceClassTraceCLM_apply,
      toContinuousLinearMap_mulRightCLM]
    have hcomp : z.toContinuousLinearMap ∘L rankOne ℂ v v =
        rankOne ℂ (z.toContinuousLinearMap v) v := by ext w; simp [rankOne_apply]
    rw [hcomp, ContinuousLinearMap.operatorTrace_rankOne]
  have hin : Tendsto (fun n ↦ ⟪v, (f n).toContinuousLinearMap v⟫_ℂ) l
      (𝓝 ⟪v, y.toContinuousLinearMap v⟫_ℂ) := by
    simpa only [htr_inner] using hweak (rankOne ℂ v v)
  have hin' : Tendsto (fun n ↦ ⟪(f n).toContinuousLinearMap v, v⟫_ℂ) l
      (𝓝 ⟪y.toContinuousLinearMap v, v⟫_ℂ) := by
    simpa only [Function.comp_def, Complex.conjCLE_apply, inner_conj_symm] using
      (Complex.conjCLE.continuous.tendsto _).comp hin
  have hre : Tendsto (fun n ↦ RCLike.re ⟪(f n).toContinuousLinearMap v, v⟫_ℂ) l
      (𝓝 (RCLike.re ⟪y.toContinuousLinearMap v, v⟫_ℂ)) :=
    Complex.continuous_re.continuousAt.tendsto.comp hin'
  have hcoe : Tendsto (fun n ↦ (RCLike.re ⟪(f n).toContinuousLinearMap v, v⟫_ℂ : ℂ)) l
      (𝓝 (RCLike.re ⟪y.toContinuousLinearMap v, v⟫_ℂ : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hre
  have hfn_pos (n : ι) : ⟪(f n).toContinuousLinearMap v, v⟫_ℂ =
      (RCLike.re ⟪(f n).toContinuousLinearMap v, v⟫_ℂ : ℂ) :=
    ((ContinuousLinearMap.isPositive_iff_complex _).1
      (isTraceClassPositive_iff.1 (hf_pos n)) v).1.symm
  exact ⟨tendsto_nhds_unique hcoe (hin'.congr hfn_pos),
    ge_of_tendsto hre (Eventually.of_forall fun n ↦
      ((ContinuousLinearMap.isPositive_iff_complex _).1
        (isTraceClassPositive_iff.1 (hf_pos n)) v).2)⟩

private lemma tendsto_of_weak_cptp_seq {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → TraceClassEnd H →L[ℂ] TraceClassEnd H}
    {P : TraceClassEnd H →L[ℂ] TraceClassEnd H}
    (hF : ∀ n : ι, IsTraceClassCPTP (F n))
    (hweak : ∀ (B : H →L[ℂ] H) (x : TraceClassEnd H),
      Tendsto (fun n ↦ TauCeti.traceClassTraceCLM ℂ H (mulLeftCLM B (F n x))) l
        (𝓝 (TauCeti.traceClassTraceCLM ℂ H (mulLeftCLM B (P x)))))
    (x : TraceClassEnd H) :
    Tendsto (fun n ↦ F n x) l (𝓝 (P x)) := by
  have hpos_conv (ρ : TraceClassEnd H) (hρ : IsTraceClassPositive ρ) :
      Tendsto (fun n ↦ F n ρ) l (𝓝 (P ρ)) := by
    have hFn_pos (n : ι) : IsTraceClassPositive (F n ρ) :=
      (isTraceClassCPTP_iff.1 (hF n)).1.map_isTraceClassPositive hρ
    have hP_pos : IsTraceClassPositive (P ρ) :=
      isTraceClassPositive_of_weak_limit hFn_pos fun B ↦ hweak B ρ
    have htr_const (n : ι) :
        TauCeti.traceClassTraceCLM ℂ H (F n ρ) = TauCeti.traceClassTraceCLM ℂ H ρ :=
      isTracePreserving_iff.1 (isTraceClassCPTP_iff.1 (hF n)).2 ρ
    have hP_tr : TauCeti.traceClassTraceCLM ℂ H (P ρ) = TauCeti.traceClassTraceCLM ℂ H ρ := by
      have hw1 := hweak 1 ρ
      simp only [mulLeftCLM_one, ContinuousLinearMap.id_apply] at hw1
      exact tendsto_nhds_unique hw1 (tendsto_const_nhds.congr fun n ↦ (htr_const n).symm)
    have hnorm_eq : ‖P ρ‖ = ‖ρ‖ := by
      rw [hP_pos.norm_eq_re_traceClassTraceCLM, hP_tr, hρ.norm_eq_re_traceClassTraceCLM]
    have hnorm_seq (n : ι) : ‖F n ρ‖ = ‖P ρ‖ := by
      rw [(hFn_pos n).norm_eq_re_traceClassTraceCLM, htr_const n, hnorm_eq,
        hρ.norm_eq_re_traceClassTraceCLM]
    exact tendsto_traceClass_iff_tendsto_norm_and_weak.2
      ⟨tendsto_const_nhds.congr fun n ↦ (hnorm_seq n).symm, fun B ↦ hweak B ρ⟩
  obtain ⟨x₁, x₂, x₃, x₄, h₁, h₂, h₃, h₄, hx, _⟩ := exists_four_positive_decomp_traceClass x
  have hcomb := ((hpos_conv x₁ h₁).sub (hpos_conv x₂ h₂)).add
    ((hpos_conv x₃ h₃).sub (hpos_conv x₄ h₄) |>.const_smul Complex.I)
  refine hcomb.congr' (Eventually.of_forall fun n ↦ ?_) |>.trans_eq ?_
  · conv_rhs => rw [hx]
    simp only [map_add, map_sub, map_smul]
  · conv_rhs => rw [hx]
    simp only [map_add, map_sub, map_smul]

private lemma isTraceClassCPTP_pow {M : TraceClassEnd H →L[ℂ] TraceClassEnd H}
    (hM : IsTraceClassCPTP M) : ∀ n : ℕ, IsTraceClassCPTP (M ^ n)
  | 0 => by rw [pow_zero]; exact isTraceClassCPTP_one
  | n + 1 => by
      rw [pow_succ]; exact (isTraceClassCPTP_pow hM n).mul hM

/-- For any quantum channel `M` (`IsTraceClassCPTP M`), weak power convergence to `P` implies
strong power convergence `IsStronglyPowerConvergentTo M P` (Remark at
`General_Bino_Formel_and_Application.tex:144-146`). -/
theorem isStronglyPowerConvergentTo_of_isWeaklyPowerConvergentTo_cptp
    {M P : TraceClassEnd H →L[ℂ] TraceClassEnd H}
    (hM : IsTraceClassCPTP M) (hP : IsWeaklyPowerConvergentTo M P) :
    IsStronglyPowerConvergentTo M P := by
  rw [isStronglyPowerConvergentTo_iff]; intro x
  exact tendsto_of_weak_cptp_seq (isTraceClassCPTP_pow hM) (isWeaklyPowerConvergentTo_iff.1 hP) x

/-- Quantum Zeno limit for weakly power-convergent quantum channels `M`
(`General_Bino_Formel_and_Application.tex:144-146`, Theorem 4.1 under weak convergence). -/
theorem tendsto_zenoProd_of_isWeaklyPowerConvergentTo_cptp
    {M P : TraceClassEnd H →L[ℂ] TraceClassEnd H}
    (hM : IsTraceClassCPTP M) (hP : IsWeaklyPowerConvergentTo M P)
    (L : TraceClassEnd H →L[ℂ] TraceClassEnd H) {t : ℝ} (ht : 0 ≤ t)
    (x : TraceClassEnd H) :
    Tendsto (fun n : ℕ ↦ zenoProd M L t n x) atTop (𝓝 (effectiveZenoOp P L t x)) :=
  tendsto_zenoProd (isContraction_iff.2 hM.norm_le_one)
    (isStronglyPowerConvergentTo_of_isWeaklyPowerConvergentTo_cptp hM hP) L ht x

/-- For a complex-linear contraction `C₀`-semigroup `S` of quantum channels (`IsTraceClassCPTP`),
weak mixing to `P` implies strong mixing `IsStronglyMixingTo S P` (Remark at
`General_Bino_Formel_and_Application.tex:144-146`). -/
theorem isStronglyMixingTo_of_isWeaklyMixingTo_cptp
    {S : ContractionSemigroup (TraceClassEnd H)} (hS : S.IsComplexLinear)
    (hScptp : ∀ t : ℝ≥0, IsTraceClassCPTP (S.complexLinearOperator hS t))
    {P : TraceClassEnd H →L[ℂ] TraceClassEnd H} (hP : IsWeaklyMixingTo S P) :
    IsStronglyMixingTo S P := by
  rw [isStronglyMixingTo_iff]; intro x
  have hcptp_r : ∀ γ : ℝ, IsTraceClassCPTP
      ((S.complexLinearOperator hS γ.toNNReal) :
        TraceClassEnd H →L[ℂ] TraceClassEnd H) := fun γ ↦ hScptp γ.toNNReal
  have hw_r (B : H →L[ℂ] H) (y : TraceClassEnd H) :
      Tendsto (fun γ : ℝ ↦ TauCeti.traceClassTraceCLM ℂ H
          (mulLeftCLM B (S.complexLinearOperator hS γ.toNNReal y))) atTop
        (𝓝 (TauCeti.traceClassTraceCLM ℂ H (mulLeftCLM B (P y)))) := by
    refine (isWeaklyMixingTo_iff.1 hP B y).congr fun γ ↦ ?_
    rw [StronglyContinuousSemigroup.complexLinearOperator_apply,
      StronglyContinuousSemigroup.realOperator_def]
  refine (tendsto_of_weak_cptp_seq hcptp_r hw_r x).congr fun γ ↦ ?_
  rw [StronglyContinuousSemigroup.complexLinearOperator_apply,
    StronglyContinuousSemigroup.realOperator_def]

/-- Strong damping limit for weakly mixing quantum dynamical semigroups `S`
(`General_Bino_Formel_and_Application.tex:144-146`, Theorem 4.2 under weak mixing). -/
theorem tendsto_dampedEvolution_of_isWeaklyMixingTo_cptp
    {S : ContractionSemigroup (TraceClassEnd H)} (hS : S.IsComplexLinear)
    (hScptp : ∀ t : ℝ≥0, IsTraceClassCPTP (S.complexLinearOperator hS t))
    {P : TraceClassEnd H →L[ℂ] TraceClassEnd H} (hP : IsWeaklyMixingTo S P)
    (L : TraceClassEnd H →L[ℂ] TraceClassEnd H) {t : ℝ} (ht : 0 < t)
    (x : TraceClassEnd H) :
    Tendsto (fun γ : ℝ ↦ dampedEvolution S hS L γ t x) atTop (𝓝 (effectiveZenoOp P L t x)) :=
  tendsto_dampedEvolution hS (isStronglyMixingTo_of_isWeaklyMixingTo_cptp hS hScptp hP) L ht x

end TraceClassDecomp

end Papers.arxiv_2409_06469
