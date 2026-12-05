module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasudevarao Allu, Raju Biswas, Rajib
   Mandal, "Operator valued analogues of multidimensional refined Bohr's inequalities",
   arXiv:2411.01677, https://arxiv.org/abs/2411.01677. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorDilation.MonotoneLimit
public import Papers.arxiv_2411_01677.OperatorBohrBackground

import PaperLib.Analysis.Complex.BohrPhenomenon.BohrRadius
import PaperLib.Analysis.Complex.CauchyBinomial
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Normed.Ring.Units
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Complex.Conformal.Moebius

/-!
# Bohr Radius, Operator Absolute Value, Isometry Characterization, and Anderson–Rovnyak Bounds

This module formalizes the remaining Section 1, Section 2, and Section 4 foundational definitions
and key lemmas of Allu, Biswas, and Mandal ("Operator valued analogues of multidimensional refined
Bohr's inequalities", `arXiv:2411.01677v1`), under standard Lean axioms only:

- Section 1: the Banach-space Bohr radius `bohrRadius` (`R(X)`) with basic bounds
  (`bohrRadius_nonneg`, `bohrRadius_le_one`) and the classical value
  `bohrRadius_complex_eq_one_third` (`R(ℂ) = 1 / 3`).
- Section 2: the operator-valued $H^\infty(\mathbb{D}, \mathcal{B}(\mathcal{H}))$ supremum norm
  `opHInftyNorm` and the $H^\infty$-norm formulation of Popescu's Theorem A
  (`popescu_theoremA_hinfty`).
- Section 2 & `(4.5)`: the operator absolute value `opAbs T := (T† ∘L T).posSqrt`, its basic API
  (`opAbs_nonneg`, `opAbs_isSelfAdjoint`, `opAbs_adjoint`, `opAbs_comp_opAbs`, `norm_opAbs_apply`,
  `norm_opAbs`), and the scalar-multiple defect identity `norm_one_sub_opAbs_sq`
  (`‖I - |A₀|²‖ = 1 - |a₀|²`).
- Section 4 `Remark 4.1`: the equivalence of `T† ∘L T = 1`, inner-product preservation, and
  norm preservation for bounded operators on a complex Hilbert space
  (`isometry_tfae_adjoint_inner_norm` and pairwise equivalences).
- Section 4 `Lemma 4.1` (Anderson–Rovnyak 2006): the origin defect-operator coefficient inequality
  `norm_taylorCoeffZeroOp_le_sqrt_defect` (via symmetrization, the operator Möbius/Julia
  transform, and the `t → 1⁻` limit) and the full higher-order operator Schwarz–Pick inequality
  `anderson_rovnyak_schwarz_pick` (`anderson_rovnyak_schwarz_pick_rpow`).
-/

public section

namespace Papers.arxiv_2411_01677

open Complex Filter Metric Set Topology
open scoped InnerProductSpace InnerProduct

/-! ### Section 1: Banach-space Bohr radius `R(X)` -/

section BohrRadius

/-- The **Bohr radius** $R(X)$ of a complex normed (in particular, Banach) space $X$: the
supremum of all radii `r ∈ (0, 1)` for which every holomorphic map `f : ℂ → X` on
`Metric.ball (0 : ℂ) 1` with `‖f z‖ ≤ 1` satisfies
`∑' n, ‖taylorCoeffZeroOp f n‖ * r ^ n ≤ 1`. -/
noncomputable def bohrRadius (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] : ℝ :=
  sSup {r : ℝ | r ∈ Set.Ioo (0 : ℝ) 1 ∧
    ∀ f : ℂ → X, DifferentiableOn ℂ f (Metric.ball 0 1) →
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1) →
      Summable (fun n : ℕ ↦ ‖taylorCoeffZeroOp f n‖ * r ^ n) ∧
        (∑' n : ℕ, ‖taylorCoeffZeroOp f n‖ * r ^ n) ≤ 1}

/-- Explicit formula for `bohrRadius`. -/
theorem bohrRadius_def (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] :
    bohrRadius X = sSup {r : ℝ | r ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ f : ℂ → X, DifferentiableOn ℂ f (Metric.ball 0 1) →
        (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1) →
        Summable (fun n : ℕ ↦ ‖taylorCoeffZeroOp f n‖ * r ^ n) ∧
          (∑' n : ℕ, ‖taylorCoeffZeroOp f n‖ * r ^ n) ≤ 1} := by rfl

/-- Nonnegativity of `bohrRadius X`. -/
theorem bohrRadius_nonneg (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] :
    0 ≤ bohrRadius X :=
  Real.sSup_nonneg fun _ hr ↦ hr.1.1.le

/-- Upper bound `bohrRadius X ≤ 1`. -/
theorem bohrRadius_le_one (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] :
    bohrRadius X ≤ 1 :=
  Real.sSup_le (fun _ hr ↦ hr.1.2.le) zero_le_one

private lemma taylorCoeffZeroOp_eq_complex (f : ℂ → ℂ) (n : ℕ) :
    taylorCoeffZeroOp f n = Complex.taylorCoeffZero f n := by
  rw [taylorCoeffZeroOp_def, Complex.taylorCoeffZero_def, smul_eq_mul, div_eq_inv_mul]

/-- **Classical Bohr radius**: `bohrRadius ℂ = 1 / 3`. -/
theorem bohrRadius_complex_eq_one_third : bohrRadius ℂ = 1 / 3 := by
  let S : Set ℝ := {r : ℝ | r ∈ Set.Ioo (0 : ℝ) 1 ∧
    ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball 0 1) →
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1) →
      Summable (fun n : ℕ ↦ ‖taylorCoeffZeroOp f n‖ * r ^ n) ∧
        (∑' n : ℕ, ‖taylorCoeffZeroOp f n‖ * r ^ n) ≤ 1}
  have hS_bdd : BddAbove S := ⟨1, fun _ hr ↦ hr.1.2.le⟩
  have hmem : (1 / 3 : ℝ) ∈ S := by
    refine ⟨⟨by norm_num, by norm_num⟩, fun f hf_diff hf_bd ↦ ?_⟩
    have hf : Complex.IsDiskSchur f := Complex.isDiskSchur_iff.mpr ⟨hf_diff, hf_bd⟩
    simp_rw [taylorCoeffZeroOp_eq_complex]
    exact ⟨Complex.summable_norm_taylorCoeffZero_mul_pow hf.differentiableOn
        ⟨by norm_num, by norm_num⟩,
      by simpa only [Complex.bohrMajorantSum_def] using
        hf.bohrMajorantSum_le_one ⟨by norm_num, by norm_num⟩⟩
  have hS_ne : S.Nonempty := ⟨1 / 3, hmem⟩
  refine le_antisymm ?_ (le_csSup hS_bdd hmem)
  refine csSup_le hS_ne fun r hr ↦ ?_
  by_contra hlt
  have hgt : 1 / 3 < r := lt_of_not_ge hlt
  obtain ⟨f, hf, -, hf_gt⟩ := Complex.exists_isDiskSchur_one_lt_bohrMajorantSum ⟨hgt, hr.1.2⟩
  have hbd := (hr.2 f hf.differentiableOn (fun _ hz ↦ hf.norm_le_one hz)).2
  simp_rw [taylorCoeffZeroOp_eq_complex] at hbd
  rw [← Complex.bohrMajorantSum_def] at hbd
  linarith

end BohrRadius

/-! ### Section 2: Operator-valued $H^\infty$ norm and Theorem A -/

section OpHInftyNorm

/-- The $H^\infty(\mathbb{D}, \mathcal{B}(\mathcal{H}))$ supremum norm
`‖f‖_{H^∞} := sup_{|z| < 1} ‖f z‖`. -/
noncomputable def opHInftyNorm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (f : ℂ → (H →L[ℂ] H)) : ℝ :=
  sSup ((fun z : ℂ ↦ ‖f z‖) '' Metric.ball 0 1)

/-- Explicit formula for `opHInftyNorm`. -/
theorem opHInftyNorm_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (f : ℂ → (H →L[ℂ] H)) :
    opHInftyNorm f = sSup ((fun z : ℂ ↦ ‖f z‖) '' Metric.ball 0 1) := by rfl

/-- Nonnegativity of `opHInftyNorm f`. -/
theorem opHInftyNorm_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (f : ℂ → (H →L[ℂ] H)) : 0 ≤ opHInftyNorm f :=
  Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _)

/-- Pointwise operator-norm domination by `opHInftyNorm f` for bounded functions on the unit
disk. -/
theorem norm_le_opHInftyNorm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {f : ℂ → (H →L[ℂ] H)} (hbdd : ∃ M : ℝ, ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ M) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : ‖f z‖ ≤ opHInftyNorm f := by
  obtain ⟨M, hM⟩ := hbdd
  exact le_csSup ⟨M, by rintro _ ⟨w, hw, rfl⟩; exact hM w hw⟩ ⟨z, hz, rfl⟩

/-- If `‖f z‖ ≤ M` on `Metric.ball (0 : ℂ) 1`, then `opHInftyNorm f ≤ M`. -/
theorem opHInftyNorm_le_of_bdd {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {f : ℂ → (H →L[ℂ] H)} {M : ℝ} (hM : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ M) :
    opHInftyNorm f ≤ M :=
  Real.sSup_le (by rintro _ ⟨z, hz, rfl⟩; exact hM z hz)
    ((norm_nonneg (f 0)).trans (hM 0 (mem_ball_self one_pos)))

/-- **Popescu's Theorem A in $H^\infty$-norm form**: for `f ∈ H^\infty(\mathbb{D}, B(H))` with
`f 0 = a₀ • 1` and `r ∈ [0, 1 / 3]`, `∑' n, ‖taylorCoeffZeroOp f n‖ * r ^ n ≤ opHInftyNorm f`,
with strict inequality whenever `f` is non-constant on `Metric.ball (0 : ℂ) 1`. -/
theorem popescu_theoremA_hinfty {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {f : ℂ → (H →L[ℂ] H)} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hbdd : ∃ M : ℝ, ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ M) {a₀ : ℂ}
    (ha0 : f 0 = a₀ • (1 : H →L[ℂ] H)) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 3) :
    (∑' n : ℕ, ‖taylorCoeffZeroOp f n‖ * r ^ n) ≤ opHInftyNorm f ∧
      ((∃ z ∈ Metric.ball (0 : ℂ) 1, f z ≠ f 0) →
        ∑' n : ℕ, ‖taylorCoeffZeroOp f n‖ * r ^ n < opHInftyNorm f) :=
  popescu_theoremA_of_norm_le hf (opHInftyNorm_nonneg f)
    (fun _ hz ↦ norm_le_opHInftyNorm hbdd hz) ha0 hr0 hr

end OpHInftyNorm

/-! ### Section 2 & `(4.5)`: Operator absolute value `|T| := (T^* T)^{1/2}` -/

section OpAbs

/-- The **operator absolute value** `|T| := (T† ∘L T)^{1/2}` of a bounded linear operator `T` on a
complex Hilbert space `H`. -/
noncomputable def opAbs {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) : H →L[ℂ] H :=
  (T† ∘L T).posSqrt

/-- Explicit formula for `opAbs`. -/
theorem opAbs_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) : opAbs T = (T† ∘L T).posSqrt := by rfl

/-- `opAbs T` is nonnegative in the Loewner order. -/
theorem opAbs_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) : 0 ≤ opAbs T := by
  rw [opAbs_def]; exact ContinuousLinearMap.posSqrt_nonneg _

/-- `opAbs T` is self-adjoint. -/
theorem opAbs_isSelfAdjoint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) : IsSelfAdjoint (opAbs T) := by
  rw [opAbs_def]; exact ContinuousLinearMap.isSelfAdjoint_posSqrt _

/-- `opAbs T` equals its own adjoint. -/
@[simp] theorem opAbs_adjoint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) : (opAbs T)† = opAbs T := by
  rw [opAbs_def]; exact ContinuousLinearMap.adjoint_posSqrt _

/-- The square of `opAbs T` equals `T† ∘L T`. -/
@[simp] theorem opAbs_comp_opAbs {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) : opAbs T ∘L opAbs T = T† ∘L T := by
  rw [opAbs_def]
  exact ContinuousLinearMap.posSqrt_comp_posSqrt
    (ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (ContinuousLinearMap.isPositive_adjoint_comp_self T))

/-- Pointwise norm equality `‖opAbs T x‖ = ‖T x‖`. -/
theorem norm_opAbs_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) (x : H) : ‖opAbs T x‖ = ‖T x‖ := by
  have hpos : 0 ≤ T† ∘L T :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (ContinuousLinearMap.isPositive_adjoint_comp_self T)
  have hsq : ‖opAbs T x‖ ^ 2 = ‖T x‖ ^ 2 := by
    rw [opAbs_def, ContinuousLinearMap.norm_posSqrt_apply_sq hpos x,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
      ← @InnerProductSpace.norm_sq_eq_re_inner ℂ H]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Operator-norm equality `‖opAbs T‖ = ‖T‖`. -/
@[simp] theorem norm_opAbs {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) : ‖opAbs T‖ = ‖T‖ := by
  have hmul : ‖opAbs T‖ * ‖opAbs T‖ = ‖T‖ * ‖T‖ := by
    calc ‖opAbs T‖ * ‖opAbs T‖ = ‖(opAbs T)† ∘L opAbs T‖ :=
          (ContinuousLinearMap.norm_adjoint_comp_self (opAbs T)).symm
      _ = ‖opAbs T ∘L opAbs T‖ := by rw [opAbs_adjoint]
      _ = ‖T† ∘L T‖ := by rw [opAbs_comp_opAbs]
      _ = ‖T‖ * ‖T‖ := ContinuousLinearMap.norm_adjoint_comp_self T
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simpa only [sq] using hmul)

/-- Identity `(4.5)` for scalar-multiple operators: if `T = a₀ • 1` on a nontrivial complex
Hilbert space `H` with `‖a₀‖ ≤ 1`, then `‖1 - opAbs T ∘L opAbs T‖ = 1 - ‖a₀‖ ^ 2`. -/
theorem norm_one_sub_opAbs_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H] {T : H →L[ℂ] H} {a₀ : ℂ}
    (hT : T = a₀ • (1 : H →L[ℂ] H)) (ha0 : ‖a₀‖ ≤ 1) :
    ‖(1 : H →L[ℂ] H) - opAbs T ∘L opAbs T‖ = 1 - ‖a₀‖ ^ 2 := by
  have hconj : starRingEnd ℂ a₀ * a₀ = ((‖a₀‖ ^ 2 : ℝ) : ℂ) := by
    rw [conj_mul']; push_cast; rfl
  have hadj : T† ∘L T = ((‖a₀‖ ^ 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
    rw [hT, ← ContinuousLinearMap.star_eq_adjoint, star_smul,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_one, Complex.star_def]
    ext v
    simp only [ContinuousLinearMap.comp_apply, smul_apply, one_apply_eq_self, smul_smul, hconj]
  have hsub : (1 : H →L[ℂ] H) - opAbs T ∘L opAbs T =
      ((1 - ‖a₀‖ ^ 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
    rw [opAbs_comp_opAbs, hadj]
    ext v
    simp only [sub_apply, one_apply_eq_self, smul_apply, Complex.ofReal_sub, Complex.ofReal_one,
      sub_smul, one_smul]
  have h1a : 0 ≤ 1 - ‖a₀‖ ^ 2 := by nlinarith [norm_nonneg a₀, ha0]
  rw [hsub, norm_smul, norm_one, mul_one, Complex.norm_real, Real.norm_of_nonneg h1a]

end OpAbs

/-! ### Section 4, Remark 4.1: Isometric operator characterization -/

section Remark41

/-- **Remark 4.1**: for a bounded linear operator `T : H →L[ℂ] H` on a complex Hilbert space,
the conditions `T† ∘L T = 1`, inner-product preservation `⟪T x, T y⟫_ℂ = ⟪x, y⟫_ℂ`, and norm
preservation `‖T x‖ = ‖x‖` are equivalent. -/
theorem isometry_tfae_adjoint_inner_norm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H) :
    List.TFAE [T† ∘L T = 1, ∀ x y : H, ⟪T x, T y⟫_ℂ = ⟪x, y⟫_ℂ, ∀ x : H, ‖T x‖ = ‖x‖] := by
  tfae_have 1 → 2 := fun h x y ↦ by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply, h,
      one_apply_eq_self]
  tfae_have 2 → 3 := fun h x ↦ by
    have hsq : ‖T x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ H,
        @InnerProductSpace.norm_sq_eq_re_inner ℂ H, h x x]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  tfae_have 3 → 1 := fun h ↦ by
    have hiso : Isometry T := isometry_iff_dist_eq.mpr fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub, h (x - y)]
    exact (ContinuousLinearMap.isometry_iff_adjoint_comp_self T).mp hiso
  tfae_finish

/-- Equivalence `(T† ∘L T = 1) ↔ (∀ x y, ⟪T x, T y⟫_ℂ = ⟪x, y⟫_ℂ)`. -/
theorem adjoint_comp_self_eq_one_iff_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H) :
    T† ∘L T = 1 ↔ ∀ x y : H, ⟪T x, T y⟫_ℂ = ⟪x, y⟫_ℂ :=
  (isometry_tfae_adjoint_inner_norm T).out 1 2 (by simp) (by simp)

/-- Equivalence `(∀ x y, ⟪T x, T y⟫_ℂ = ⟪x, y⟫_ℂ) ↔ (∀ x, ‖T x‖ = ‖x‖)`. -/
theorem inner_eq_iff_norm_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) :
    (∀ x y : H, ⟪T x, T y⟫_ℂ = ⟪x, y⟫_ℂ) ↔ ∀ x : H, ‖T x‖ = ‖x‖ :=
  (isometry_tfae_adjoint_inner_norm T).out 2 3 (by simp) (by simp)

/-- Equivalence `(T† ∘L T = 1) ↔ (∀ x, ‖T x‖ = ‖x‖)`. -/
theorem adjoint_comp_self_eq_one_iff_norm_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H) :
    T† ∘L T = 1 ↔ ∀ x : H, ‖T x‖ = ‖x‖ :=
  (isometry_tfae_adjoint_inner_norm T).out 1 3 (by simp) (by simp)

end Remark41

/-! ### Section 4, Lemma 4.1: Anderson–Rovnyak operator Schwarz–Pick inequality -/

section AndersonRovnyakLemma41

private lemma opNorm_le_of_unit_inner_le' {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (T : H →L[ℂ] H) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x y : H, ‖x‖ = 1 → ‖y‖ = 1 → ‖⟪x, T y⟫_ℂ‖ ≤ C) : ‖T‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun y ↦ ?_
  by_cases hy : y = 0; · simp [hy]
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  let y₁ : H := ((‖y‖⁻¹ : ℝ) : ℂ) • y
  have hy₁ : ‖y₁‖ = 1 := by
    rw [norm_smul, norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le),
      inv_mul_cancel₀ hy_pos.ne']
  have hy_eq : y = (‖y‖ : ℂ) • y₁ := by simp [y₁, smul_smul, mul_inv_cancel₀ hy_pos.ne']
  by_cases hTy : T y₁ = 0
  · have : T y = 0 := by nth_rw 1 [hy_eq]; rw [map_smul, hTy, smul_zero]
    rw [this, norm_zero]; positivity
  have hTy_pos : 0 < ‖T y₁‖ := norm_pos_iff.mpr hTy
  let x₁ : H := ((‖T y₁‖⁻¹ : ℝ) : ℂ) • T y₁
  have hx₁ : ‖x₁‖ = 1 := by
    rw [norm_smul, norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hTy_pos.le),
      inv_mul_cancel₀ hTy_pos.ne']
  have hcalc : ⟪x₁, T y₁⟫_ℂ = (‖T y₁‖ : ℂ) := by
    simp only [x₁, inner_smul_left, conj_ofReal, inner_self_eq_norm_sq_to_K,
      Complex.coe_algebraMap]
    norm_cast; rw [sq, ← mul_assoc, inv_mul_cancel₀ hTy_pos.ne', one_mul]
  have hinner : ‖⟪x₁, T y₁⟫_ℂ‖ = ‖T y₁‖ := by
    rw [hcalc, norm_real, Real.norm_of_nonneg hTy_pos.le]
  calc ‖T y‖ = ‖y‖ * ‖T y₁‖ := by
        nth_rw 1 [hy_eq]; rw [map_smul, norm_smul, norm_real, Real.norm_of_nonneg hy_pos.le]
    _ ≤ ‖y‖ * C := mul_le_mul_of_nonneg_left (hinner ▸ h x₁ y₁ hx₁ hy₁) hy_pos.le
    _ = C * ‖y‖ := mul_comm _ _

private noncomputable def iterDslopeOp' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    ℕ → (ℂ → E) → ℂ → E
  | 0, φ => φ
  | k + 1, φ => dslope (iterDslopeOp' k φ) 0

private lemma taylorCoeffZeroOp_dslope_zero' {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {φ : ℂ → E}
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1)) (h0 : φ 0 = 0) (j : ℕ) :
    taylorCoeffZeroOp (dslope φ 0) j = taylorCoeffZeroOp φ (j + 1) := by
  have hd :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hφ
  let c : ℕ → E := fun n ↦ if n = 0 then 0 else taylorCoeffZeroOp (dslope φ 0) (n - 1)
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ z ^ n • c n) (φ z) := fun z hz ↦ by
    rw [← (by simpa [h0] using sub_smul_dslope φ 0 z : z • dslope φ 0 z = φ z)]
    refine (hasSum_nat_add_iff' 1).mp ?_
    simp only [c, Finset.sum_range_one, ↓reduceIte, pow_zero, smul_zero, sub_zero]
    refine ((hasSum_taylorCoeffZeroOp_mul_pow hd hz).const_smul z).congr_fun fun k ↦ ?_
    rw [ite_eq_right (fun hk0 ↦ absurd hk0 (Nat.succ_ne_zero k)), Nat.add_sub_cancel, pow_succ',
      smul_smul]
  exact (taylorCoeffZeroOp_eq_of_hasSum_on_ball hsum (j + 1)).symm

private lemma iterDslopeOp'_spec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {φ : ℂ → E} (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1)) (m : ℕ)
    (h0 : ∀ j < m, iteratedDeriv j φ 0 = 0) :
    DifferentiableOn ℂ (iterDslopeOp' m φ) (Metric.ball 0 1) ∧
      (∀ z : ℂ, φ z = z ^ m • iterDslopeOp' m φ z) ∧
      ∀ k : ℕ, taylorCoeffZeroOp (iterDslopeOp' m φ) k = taylorCoeffZeroOp φ (k + m) := by
  induction m with
  | zero => exact ⟨hφ, fun _ ↦ by simp [iterDslopeOp'], fun _ ↦ by simp [iterDslopeOp']⟩
  | succ m ih =>
    obtain ⟨hd, hmul, htc⟩ := ih fun j hj ↦ h0 j (Nat.lt_succ_of_lt hj)
    have hzero : iterDslopeOp' m φ 0 = 0 := by
      have hm := htc 0
      rwa [taylorCoeffZeroOp_zero, zero_add, taylorCoeffZeroOp_def, h0 m (Nat.lt_succ_self m),
        smul_zero] at hm
    have hd' :=
      (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hd
    refine ⟨hd', fun z ↦ ?_, fun k ↦ ?_⟩
    · have hstep : z • iterDslopeOp' (m + 1) φ z = iterDslopeOp' m φ z := by
        simpa [iterDslopeOp', hzero] using sub_smul_dslope (iterDslopeOp' m φ) 0 z
      rw [hmul z, ← hstep, pow_succ, smul_smul]
    · rw [iterDslopeOp', taylorCoeffZeroOp_dslope_zero' hd hzero k, htc (k + 1), add_assoc,
        add_comm 1 m]

private lemma exists_symmetrized_isOpDiskSchur' {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {f : ℂ → (H →L[ℂ] H)} (hf : IsOpDiskSchur f)
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ g : ℂ → (H →L[ℂ] H), IsOpDiskSchur g ∧ g 0 = f 0 ∧
      taylorCoeffZeroOp g n = taylorCoeffZeroOp f n ∧
      ∀ j < n, iteratedDeriv j (fun z ↦ g z - f 0) 0 = 0 := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let ω : ℂ := exp (2 * Real.pi * I / (n : ℂ))
  have hω_norm : ‖ω‖ = 1 := by
    rw [show ω = exp (((2 * Real.pi / (n : ℝ) : ℝ) : ℂ) * I) by
      dsimp [ω]; congr 1; push_cast; ring]
    exact norm_exp_ofReal_mul_I _
  have hω_pow : ω ^ n = 1 := by rw [← exp_nat_mul, mul_div_cancel₀ _ hn_ne, exp_two_pi_mul_I]
  let g : ℂ → (H →L[ℂ] H) := fun z ↦ (n : ℂ)⁻¹ • ∑ k ∈ Finset.range n, f (ω ^ k * z)
  have hrot_mem : ∀ (k : ℕ) {z : ℂ}, z ∈ Metric.ball (0 : ℂ) 1 →
      ω ^ k * z ∈ Metric.ball (0 : ℂ) 1 := fun k z hz ↦ by
    rw [mem_ball_zero_iff, norm_mul, norm_pow, hω_norm, one_pow, one_mul]
    exact mem_ball_zero_iff.mp hz
  have hg_schur : IsOpDiskSchur g := isOpDiskSchur_iff.mpr
    ⟨(DifferentiableOn.fun_sum fun k _ ↦
        hf.differentiableOn.comp (differentiableOn_id.const_mul (ω ^ k))
          fun _ hw ↦ hrot_mem k hw).const_smul (n : ℂ)⁻¹,
      fun z hz ↦ by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
        rw [norm_smul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hn_pos, mul_one]
        exact (norm_sum_le _ _).trans
          ((Finset.sum_le_sum fun k _ ↦ hf.norm_le_one (hrot_mem k hz)).trans_eq (by simp))⟩
  let c : ℕ → (H →L[ℂ] H) := fun m ↦
    ((n : ℂ)⁻¹ * ∑ k ∈ Finset.range n, (ω ^ m) ^ k) • taylorCoeffZeroOp f m
  have hg_sum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun m : ℕ ↦ z ^ m • c m) (g z) := fun z hz ↦ by
    have hterm : ∀ k ∈ Finset.range n,
        HasSum (fun m : ℕ ↦ z ^ m • ((ω ^ m) ^ k • taylorCoeffZeroOp f m)) (f (ω ^ k * z)) :=
      fun k _ ↦ (hasSum_taylorCoeffZeroOp_mul_pow hf.differentiableOn (hrot_mem k hz)).congr_fun
        fun m ↦ by simp only [smul_smul, mul_pow, ← pow_mul, mul_comm k m, mul_comm (z ^ m)]
    refine ((hasSum_sum hterm).const_smul (n : ℂ)⁻¹).congr_fun fun m ↦ ?_
    simp only [c, smul_smul, Finset.mul_sum, ← Finset.sum_smul]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hg0 : g 0 = f 0 := by
    simpa [c, hn_ne] using taylorCoeffZeroOp_eq_of_hasSum_on_ball hg_sum 0
  have hgn : taylorCoeffZeroOp g n = taylorCoeffZeroOp f n := by
    simpa [c, hω_pow, hn_ne] using taylorCoeffZeroOp_eq_of_hasSum_on_ball hg_sum n
  refine ⟨g, hg_schur, hg0, hgn, fun j hj ↦ ?_⟩
  rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hjpos; · simp [hg0]
  have hωj_ne : ω ^ j ≠ 1 := by
    rw [← exp_nat_mul, ne_eq, exp_eq_one_iff]; rintro ⟨k, hk⟩
    have him := congrArg im hk
    rw [show (j : ℂ) * (2 * ↑Real.pi * I / (n : ℂ)) =
          (((j : ℝ) * (2 * Real.pi / (n : ℝ)) : ℝ) : ℂ) * I by push_cast; ring,
        show (k : ℂ) * (2 * ↑Real.pi * I) = (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I by
          push_cast; ring, mul_I_im, mul_I_im, ofReal_re, ofReal_re] at him
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have h1 : (j : ℝ) * (2 * Real.pi) / (n : ℝ) = (k : ℝ) * (2 * Real.pi) := by
      rw [mul_div_assoc, him]
    have hjk : (j : ℝ) = (k : ℝ) * (n : ℝ) :=
      mul_right_cancel₀ (mul_pos two_pos Real.pi_pos).ne'
        (by linarith [(div_eq_iff hn_pos.ne').mp h1])
    have hk_int : (j : ℤ) = k * (n : ℤ) := by exact_mod_cast hjk
    rcases le_or_gt k 0 with hk0 | hkpos
    · have : (j : ℤ) ≤ 0 := hk_int ▸ mul_nonpos_of_nonpos_of_nonneg hk0 (Int.natCast_nonneg n)
      omega
    · have : (n : ℤ) ≤ k * (n : ℤ) := le_mul_of_one_le_left (Int.natCast_nonneg n) hkpos
      omega
  have hgeom : ∑ k ∈ Finset.range n, (ω ^ j) ^ k = 0 := by
    have hmul := geom_sum_mul (ω ^ j) n
    have hpow : (ω ^ j) ^ n = 1 := by rw [← pow_mul, mul_comm j n, pow_mul, hω_pow, one_pow]
    rw [hpow, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hωj_ne)
  have hgj : iteratedDeriv j g 0 = 0 := by
    have h := congrArg ((j.factorial : ℂ) • ·) (by
      simpa [c, hgeom] using taylorCoeffZeroOp_eq_of_hasSum_on_ball hg_sum j)
    rwa [taylorCoeffZeroOp_def, smul_inv_smul₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)),
      smul_zero] at h
  have hg_c : ContDiffAt ℂ j g 0 :=
    (hg_schur.differentiableOn.analyticAt
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).contDiffAt
  rw [iteratedDeriv_fun_sub hg_c contDiffAt_const, hgj, iteratedDeriv_const,
    ite_eq_right (fun h0 ↦ absurd h0 hjpos.ne'), sub_zero]

private lemma iteratedDeriv_pow_mul_zero_scalar_of_lt {n m : ℕ} (hnm : n < m) {G : ℂ → ℂ}
    (hG : ContDiffAt ℂ n G 0) : iteratedDeriv n (fun u : ℂ ↦ u ^ m * G u) 0 = 0 := by
  have hp : ContDiffAt ℂ n (fun u : ℂ ↦ u ^ m) 0 := contDiffAt_id.pow m
  rw [iteratedDeriv_fun_mul hp hG]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have him : i ≠ m := by have := Finset.mem_range.mp hi; omega
  rw [iteratedDeriv_fun_pow_zero, ite_eq_right (fun h ↦ absurd h him), Nat.cast_zero, mul_zero,
    zero_mul]

private lemma iteratedDeriv_pow_smul_zero_of_lt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] :
    ∀ (n : ℕ) {m : ℕ} {U : Set ℂ} {G : ℂ → E}, IsOpen U → (0 : ℂ) ∈ U →
      DifferentiableOn ℂ G U → n < m →
      iteratedDeriv n (fun u : ℂ ↦ u ^ m • G u) 0 = 0
  | 0, m, _, G, _, _, _, hm => by rw [iteratedDeriv_zero, zero_pow (by omega), zero_smul]
  | n + 1, m, U, G, hU, h0, hG, hm => by
    have hm1 : 1 ≤ m := by omega
    let G' : ℂ → E := fun u ↦ (m : ℂ) • G u + u • deriv G u
    have hG'_diff : DifferentiableOn ℂ G' U :=
      (hG.const_smul (m : ℂ)).add (differentiableOn_id.smul (hG.deriv hU))
    have hev : deriv (fun u : ℂ ↦ u ^ m • G u) =ᶠ[𝓝 (0 : ℂ)] fun u : ℂ ↦ u ^ (m - 1) • G' u := by
      filter_upwards [hU.mem_nhds h0] with u hu
      have hGu : HasDerivAt G (deriv G u) u := (hG.differentiableAt (hU.mem_nhds hu)).hasDerivAt
      have hpow : HasDerivAt (fun w : ℂ ↦ w ^ m) ((m : ℂ) * u ^ (m - 1)) u := hasDerivAt_pow m u
      rw [show (fun u : ℂ ↦ u ^ m • G u) = (fun w : ℂ ↦ w ^ m) • G from rfl,
        (hpow.smul hGu).deriv]
      have hum : u ^ m = u ^ (m - 1) * u := by
        conv_lhs => rw [← Nat.sub_add_cancel hm1, pow_succ]
      simp only [G', hum, smul_add, smul_smul]
      rw [mul_comm (u ^ (m - 1)) (m : ℂ), add_comm]
    rw [iteratedDeriv_succ', hev.iteratedDeriv_eq]
    exact iteratedDeriv_pow_smul_zero_of_lt n hU h0 hG'_diff (by omega)

private lemma ofReal_norm_sq_eq_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (x : H) : (‖x‖ : ℂ) ^ 2 = ⟪x, x⟫_ℂ :=
  (inner_self_eq_norm_sq_to_K x).symm

private lemma isUnit_of_mul_self_isUnit {M : Type*} [Monoid M] {x : M} (hx : IsUnit (x * x)) :
    IsUnit x := by
  obtain ⟨u, hu⟩ := hx
  refine ⟨⟨x, x * ↑u⁻¹, ?_, ?_⟩, rfl⟩
  · rw [← mul_assoc, ← hu, Units.mul_inv]
  · have hleft : (↑u⁻¹ * x) * x = 1 := by rw [mul_assoc, ← hu, Units.inv_mul]
    have hright : x * (x * ↑u⁻¹) = 1 := by rw [← mul_assoc, ← hu, Units.mul_inv]
    have hlr : x * ↑u⁻¹ = ↑u⁻¹ * x := by
      calc x * ↑u⁻¹ = ((↑u⁻¹ * x) * x) * (x * ↑u⁻¹) := by rw [hleft, one_mul]
        _ = (↑u⁻¹ * x) * (x * (x * ↑u⁻¹)) := by simp only [mul_assoc]
        _ = ↑u⁻¹ * x := by rw [hright, mul_one]
    rw [hlr, hleft]

private lemma defect_isPositive_of_opNorm_le_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →L[ℂ] H} (hA : ‖A‖ ≤ 1) :
    0 ≤ (1 : H →L[ℂ] H) - A† ∘L A := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff]
  refine ⟨?_, fun x ↦ ?_⟩
  · have hsa : IsSelfAdjoint ((1 : H →L[ℂ] H) - A† ∘L A) :=
      (by rw [IsSelfAdjoint, star_one] : IsSelfAdjoint (1 : H →L[ℂ] H)).sub
        (ContinuousLinearMap.isPositive_adjoint_comp_self A).isSelfAdjoint
    exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa
  · simp only [sub_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply, inner_sub_left,
      ContinuousLinearMap.adjoint_inner_left]
    rw [← ofReal_norm_sq_eq_inner x, ← ofReal_norm_sq_eq_inner (A x), ← Complex.ofReal_pow,
      ← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.zero_le_real]
    have hAx : ‖A x‖ ≤ ‖x‖ := (A.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) hA)
    nlinarith [norm_nonneg (A x), norm_nonneg x, hAx]

private lemma ringInverse_one_sub_comp_adjoint_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H)
    (hP : IsUnit ((1 : H →L[ℂ] H) - A ∘L A†)) (hQ : IsUnit ((1 : H →L[ℂ] H) - A† ∘L A)) :
    Ring.inverse ((1 : H →L[ℂ] H) - A ∘L A†) =
      1 + A ∘L Ring.inverse ((1 : H →L[ℂ] H) - A† ∘L A) ∘L A† := by
  let P : H →L[ℂ] H := 1 - A ∘L A†
  let Q : H →L[ℂ] H := 1 - A† ∘L A
  let R : H →L[ℂ] H := 1 + A ∘L Ring.inverse Q ∘L A†
  have hPR : P * R = 1 := by
    have hPA : P * A = A * Q := by
      change (1 - A * A†) * A = A * (1 - A† * A)
      rw [sub_mul, mul_sub, one_mul, mul_one, mul_assoc]
    calc P * R = P * 1 + P * (A * Ring.inverse Q * A†) := by
          simp only [R, mul_add]; rfl
      _ = P + (P * A) * Ring.inverse Q * A† := by simp only [mul_one, mul_assoc]
      _ = P + A * (Q * Ring.inverse Q) * A† := by rw [hPA]; simp only [mul_assoc]
      _ = (1 - A * A†) + A * A† := by
          rw [Ring.mul_inverse_cancel _ hQ, mul_one]; rfl
      _ = 1 := sub_add_cancel _ _
  calc Ring.inverse P = Ring.inverse P * (P * R) := by rw [hPR, mul_one]
    _ = (Ring.inverse P * P) * R := (mul_assoc _ _ _).symm
    _ = R := by rw [Ring.inverse_mul_cancel _ hP, one_mul]

private lemma norm_juliaMoebius_le_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A G : H →L[ℂ] H} (hA : ‖A‖ < 1) (hG : ‖G‖ ≤ 1) :
    let P : H →L[ℂ] H := 1 - A ∘L A†
    let Q : H →L[ℂ] H := 1 - A† ∘L A
    let D : H →L[ℂ] H := 1 - A† ∘L G
    ‖Ring.inverse P.posSqrt ∘L (G - A) ∘L Ring.inverse D ∘L Q.posSqrt‖ ≤ 1 := by
  intro P Q D
  have hAn : ‖A‖ ≤ 1 := hA.le
  have hP_pos : 0 ≤ P := by
    simpa [P, ContinuousLinearMap.adjoint_adjoint] using
      defect_isPositive_of_opNorm_le_one (A := A†) (by
        simpa [ContinuousLinearMap.adjoint.norm_map] using hAn)
  have hQ_pos : 0 ≤ Q := defect_isPositive_of_opNorm_le_one hAn
  have hP_sa : P† = P :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hP_pos).isSelfAdjoint.adjoint_eq
  have hQ_sa : Q† = Q :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hQ_pos).isSelfAdjoint.adjoint_eq
  have hAA_lt : ‖A ∘L A†‖ < 1 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans_lt (by
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact (mul_le_of_le_one_right (norm_nonneg A) hAn).trans_lt hA)
  have hAA'_lt : ‖A† ∘L A‖ < 1 := by
    rw [ContinuousLinearMap.norm_adjoint_comp_self]
    exact (mul_le_of_le_one_right (norm_nonneg A) hAn).trans_lt hA
  have hAG_lt : ‖A† ∘L G‖ < 1 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans_lt (by
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact (mul_le_of_le_one_right (norm_nonneg A) hG).trans_lt hA)
  have hP_unit : IsUnit P := isUnit_one_sub_of_norm_lt_one hAA_lt
  have hQ_unit : IsUnit Q := isUnit_one_sub_of_norm_lt_one hAA'_lt
  have hD_unit : IsUnit D := isUnit_one_sub_of_norm_lt_one hAG_lt
  have hPs_sq : P.posSqrt * P.posSqrt = P := ContinuousLinearMap.posSqrt_comp_posSqrt hP_pos
  have hQs_sq : Q.posSqrt * Q.posSqrt = Q := ContinuousLinearMap.posSqrt_comp_posSqrt hQ_pos
  have hPs_unit : IsUnit P.posSqrt :=
    isUnit_of_mul_self_isUnit (by rw [hPs_sq]; exact hP_unit)
  have hQs_unit : IsUnit Q.posSqrt :=
    isUnit_of_mul_self_isUnit (by rw [hQs_sq]; exact hQ_unit)
  have hPinv_sq : Ring.inverse P.posSqrt ∘L Ring.inverse P.posSqrt = Ring.inverse P := by
    have hmul : (Ring.inverse P.posSqrt * Ring.inverse P.posSqrt) * (P.posSqrt * P.posSqrt) =
        1 := by
      rw [← mul_assoc, mul_assoc (Ring.inverse P.posSqrt),
        Ring.inverse_mul_cancel _ hPs_unit, mul_one, Ring.inverse_mul_cancel _ hPs_unit]
    rw [hPs_sq] at hmul
    calc Ring.inverse P.posSqrt * Ring.inverse P.posSqrt
        = (Ring.inverse P.posSqrt * Ring.inverse P.posSqrt) * (P * Ring.inverse P) := by
          rw [Ring.mul_inverse_cancel _ hP_unit, mul_one]
      _ = ((Ring.inverse P.posSqrt * Ring.inverse P.posSqrt) * P) * Ring.inverse P :=
          (mul_assoc _ _ _).symm
      _ = Ring.inverse P := by rw [hmul, one_mul]
  have hQinv_sq : Ring.inverse Q.posSqrt ∘L Ring.inverse Q.posSqrt = Ring.inverse Q := by
    have hmul : (Ring.inverse Q.posSqrt * Ring.inverse Q.posSqrt) * (Q.posSqrt * Q.posSqrt) =
        1 := by
      rw [← mul_assoc, mul_assoc (Ring.inverse Q.posSqrt),
        Ring.inverse_mul_cancel _ hQs_unit, mul_one, Ring.inverse_mul_cancel _ hQs_unit]
    rw [hQs_sq] at hmul
    calc Ring.inverse Q.posSqrt * Ring.inverse Q.posSqrt
        = (Ring.inverse Q.posSqrt * Ring.inverse Q.posSqrt) * (Q * Ring.inverse Q) := by
          rw [Ring.mul_inverse_cancel _ hQ_unit, mul_one]
      _ = ((Ring.inverse Q.posSqrt * Ring.inverse Q.posSqrt) * Q) * Ring.inverse Q :=
          (mul_assoc _ _ _).symm
      _ = Ring.inverse Q := by rw [hmul, one_mul]
  have hPinv_adj : (Ring.inverse P.posSqrt)† = Ring.inverse P.posSqrt := by
    rw [← ContinuousLinearMap.ringInverse_adjoint, ContinuousLinearMap.adjoint_posSqrt]
  have hPinv_eq : Ring.inverse P = 1 + A ∘L Ring.inverse Q ∘L A† :=
    ringInverse_one_sub_comp_adjoint_eq A hP_unit hQ_unit
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul]
  let w : H := Ring.inverse D (Q.posSqrt v)
  let B : H →L[ℂ] H := G - A
  let Mv : H := (Ring.inverse P.posSqrt ∘L B ∘L Ring.inverse D ∘L Q.posSqrt) v
  have hMv_eq : Mv = Ring.inverse P.posSqrt (B w) := rfl
  have hDw : D w = Q.posSqrt v := by
    change (D * Ring.inverse D) (Q.posSqrt v) = Q.posSqrt v
    rw [Ring.mul_inverse_cancel _ hD_unit, one_apply_eq_self]
  have hv_eq : v = Ring.inverse Q.posSqrt (D w) := by
    rw [hDw, ← mul_apply_eq_comp, Ring.inverse_mul_cancel _ hQs_unit, one_apply_eq_self]
  have hv_norm : (‖v‖ ^ 2 : ℂ) = ⟪D w, Ring.inverse Q (D w)⟫_ℂ := by
    rw [ofReal_norm_sq_eq_inner v]
    conv_lhs => rw [hv_eq]
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.ringInverse_adjoint,
      ContinuousLinearMap.adjoint_posSqrt,
      ← ContinuousLinearMap.comp_apply (Ring.inverse Q.posSqrt), hQinv_sq]
  have hMv_norm : (‖Mv‖ ^ 2 : ℂ) = ⟪B w, Ring.inverse P (B w)⟫_ℂ := by
    rw [ofReal_norm_sq_eq_inner Mv, hMv_eq, ← ContinuousLinearMap.adjoint_inner_right, hPinv_adj,
      ← ContinuousLinearMap.comp_apply (Ring.inverse P.posSqrt), hPinv_sq]
  have hD_split : D = Q - A† ∘L B := by
    ext z; simp [D, Q, B]
  let u : H := Ring.inverse Q ((A†) (B w))
  have hQu : Q u = (A†) (B w) := by
    change (Q * Ring.inverse Q) ((A†) (B w)) = (A†) (B w)
    rw [Ring.mul_inverse_cancel _ hQ_unit, one_apply_eq_self]
  have hQinv_Dw : Ring.inverse Q (D w) = w - u := by
    rw [hD_split, sub_apply, map_sub]
    have hQQ : Ring.inverse Q (Q w) = w := by
      change (Ring.inverse Q * Q) w = w
      rw [Ring.inverse_mul_cancel _ hQ_unit, one_apply_eq_self]
    rw [hQQ]; rfl
  have hPinv_Bw : Ring.inverse P (B w) = B w + A u := by
    rw [hPinv_eq]; rfl
  have hdiff : (‖v‖ ^ 2 : ℂ) - (‖Mv‖ ^ 2 : ℂ) = (‖w‖ ^ 2 : ℂ) - (‖G w‖ ^ 2 : ℂ) := by
    rw [hv_norm, hMv_norm, hQinv_Dw, hPinv_Bw, hD_split, sub_apply,
      ContinuousLinearMap.comp_apply, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_add_right]
    have h1 : ⟪Q w, w⟫_ℂ = ⟪w, w⟫_ℂ - ⟪A w, A w⟫_ℂ := by
      simp only [Q, sub_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply, inner_sub_left,
        ContinuousLinearMap.adjoint_inner_left]
    have h2 : ⟪Q w, u⟫_ℂ = ⟪A w, B w⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, hQ_sa, hQu,
        ContinuousLinearMap.adjoint_inner_right]
    have h3 : ⟪(A†) (B w), w⟫_ℂ = ⟪B w, A w⟫_ℂ :=
      ContinuousLinearMap.adjoint_inner_left A w (B w)
    have h4 : ⟪(A†) (B w), u⟫_ℂ = ⟪B w, A u⟫_ℂ :=
      ContinuousLinearMap.adjoint_inner_left A u (B w)
    have hGw : G w = A w + B w := by simp [B]
    have hGw_sq : (‖G w‖ ^ 2 : ℂ) =
        ⟪A w, A w⟫_ℂ + ⟪A w, B w⟫_ℂ + ⟪B w, A w⟫_ℂ + ⟪B w, B w⟫_ℂ := by
      rw [ofReal_norm_sq_eq_inner (G w), hGw, inner_add_left, inner_add_right, inner_add_right]
      ring
    have hw_sq : (‖w‖ ^ 2 : ℂ) = ⟪w, w⟫_ℂ := ofReal_norm_sq_eq_inner w
    rw [h1, h2, h3, h4, hGw_sq, hw_sq]; ring
  have hre : ‖v‖ ^ 2 - ‖Mv‖ ^ 2 = ‖w‖ ^ 2 - ‖G w‖ ^ 2 := by
    exact_mod_cast congrArg Complex.re hdiff
  have hGw_le : ‖G w‖ ≤ ‖w‖ := (G.le_opNorm w).trans (mul_le_of_le_one_left (norm_nonneg w) hG)
  have hsq_le : ‖Mv‖ ^ 2 ≤ ‖v‖ ^ 2 := by nlinarith [norm_nonneg (G w), norm_nonneg w, hGw_le]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_le

private lemma norm_taylorCoeffZeroOp_le_sqrt_defect_aux {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {f : ℂ → (H →L[ℂ] H)} (hf : IsOpDiskSchur f)
    {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    t * ‖taylorCoeffZeroOp f n‖ ≤
      Real.sqrt ‖(1 : H →L[ℂ] H) - ((t : ℂ) • f 0)† ∘L ((t : ℂ) • f 0)‖ *
        Real.sqrt ‖(1 : H →L[ℂ] H) - ((t : ℂ) • f 0) ∘L ((t : ℂ) • f 0)†‖ := by
  obtain ⟨g, hg, hg0, hgn, hg_zero⟩ := exists_symmetrized_isOpDiskSchur' hf hn
  let G : ℂ → (H →L[ℂ] H) := fun z ↦ (t : ℂ) • g z
  let A : H →L[ℂ] H := (t : ℂ) • f 0
  have hG_diff : DifferentiableOn ℂ G (Metric.ball 0 1) := hg.differentiableOn.const_smul (t : ℂ)
  have hG_bd : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖G z‖ ≤ t := fun z hz ↦ by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    exact mul_le_of_le_one_right ht0.le (hg.norm_le_one hz)
  have hG_le_one : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖G z‖ ≤ 1 := fun z hz ↦ (hG_bd z hz).trans ht1.le
  have hG0 : G 0 = A := by simp [G, A, hg0]
  have hA_lt : ‖A‖ < 1 := by
    rw [← hG0]; exact (hG_bd 0 (mem_ball_self one_pos)).trans_lt ht1
  have hA_le : ‖A‖ ≤ 1 := hA_lt.le
  let φ : ℂ → (H →L[ℂ] H) := fun z ↦ G z - A
  have hφ_diff : DifferentiableOn ℂ φ (Metric.ball 0 1) := hG_diff.sub (differentiableOn_const A)
  have hφ_zero : ∀ j < n, iteratedDeriv j φ 0 = 0 := fun j hj ↦ by
    have heq : φ = fun z ↦ (t : ℂ) • (g z - f 0) := by
      ext z x; simp [φ, G, A, smul_sub]
    have hdiff : ContDiffAt ℂ j (fun z ↦ g z - f 0) 0 :=
      ((hg.differentiableOn.sub (differentiableOn_const (f 0))).analyticAt
        (isOpen_ball.mem_nhds (mem_ball_self one_pos))).contDiffAt
    rw [heq, show (fun z ↦ (t : ℂ) • (g z - f 0)) = (t : ℂ) • (fun z ↦ g z - f 0) from rfl,
      iteratedDeriv_const_smul hdiff, hg_zero j hj, smul_zero]
  obtain ⟨hH_diff, hH_mul, hH_tc⟩ := iterDslopeOp'_spec hφ_diff n hφ_zero
  let H_op : ℂ → (H →L[ℂ] H) := iterDslopeOp' n φ
  have hH0 : H_op 0 = taylorCoeffZeroOp G n := by
    have h0 := hH_tc 0; rw [taylorCoeffZeroOp_zero, zero_add] at h0
    have hG_c : ContDiffAt ℂ n G 0 :=
      (hG_diff.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).contDiffAt
    have hderiv : iteratedDeriv n φ 0 = iteratedDeriv n G 0 := by
      dsimp only [φ]
      rw [iteratedDeriv_fun_sub hG_c contDiffAt_const, iteratedDeriv_const,
        ite_eq_right (fun h ↦ absurd h (by omega)), sub_zero]
    change iterDslopeOp' n φ 0 = taylorCoeffZeroOp G n
    rw [h0, taylorCoeffZeroOp_def, hderiv, ← taylorCoeffZeroOp_def]
  let P : H →L[ℂ] H := 1 - A ∘L A†
  let Q : H →L[ℂ] H := 1 - A† ∘L A
  let D : ℂ → (H →L[ℂ] H) := fun z ↦ 1 - A† ∘L G z
  have hP_pos : 0 ≤ P := by
    simpa [P, ContinuousLinearMap.adjoint_adjoint] using
      defect_isPositive_of_opNorm_le_one (A := A†) (by
        simpa [ContinuousLinearMap.adjoint.norm_map] using hA_le)
  have hQ_pos : 0 ≤ Q := defect_isPositive_of_opNorm_le_one hA_le
  have hD_diff : DifferentiableOn ℂ D (Metric.ball 0 1) :=
    (differentiableOn_const _).sub
      ((ContinuousLinearMap.mul ℂ (H →L[ℂ] H) (A†)).differentiable.comp_differentiableOn hG_diff)
  have hD_unit : ∀ z ∈ Metric.ball (0 : ℂ) 1, IsUnit (D z) := fun z hz ↦
    isUnit_one_sub_of_norm_lt_one (by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans_lt ?_
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact (mul_le_of_le_one_right (norm_nonneg A) (hG_le_one z hz)).trans_lt hA_lt)
  let invD : ℂ → (H →L[ℂ] H) := fun z ↦ Ring.inverse (D z)
  have hinvD_diff : DifferentiableOn ℂ invD (Metric.ball 0 1) := hD_diff.inverse hD_unit
  let L_P : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) :=
    ContinuousLinearMap.mul ℂ (H →L[ℂ] H) (Ring.inverse P.posSqrt)
  let R_Q : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) :=
    (ContinuousLinearMap.mul ℂ (H →L[ℂ] H)).flip Q.posSqrt
  let K : ℂ → (H →L[ℂ] H) := fun z ↦ Ring.inverse P.posSqrt ∘L H_op z ∘L invD z ∘L Q.posSqrt
  let M : ℂ → (H →L[ℂ] H) := fun z ↦ Ring.inverse P.posSqrt ∘L φ z ∘L invD z ∘L Q.posSqrt
  have hK_diff : DifferentiableOn ℂ K (Metric.ball 0 1) := by
    have hHK : DifferentiableOn ℂ (fun z ↦ H_op z * invD z) (Metric.ball 0 1) :=
      hH_diff.mul hinvD_diff
    have heq : K = fun z ↦ L_P (R_Q (H_op z * invD z)) := by
      ext z x; simp [K, L_P, R_Q, ContinuousLinearMap.comp_apply]
    rw [heq]
    exact L_P.differentiable.comp_differentiableOn (R_Q.differentiable.comp_differentiableOn hHK)
  have hM_diff : DifferentiableOn ℂ M (Metric.ball 0 1) := by
    have heq : M = fun z ↦ L_P (R_Q (φ z * invD z)) := by
      ext z x; simp [M, L_P, R_Q, ContinuousLinearMap.comp_apply]
    rw [heq]
    exact L_P.differentiable.comp_differentiableOn
      (R_Q.differentiable.comp_differentiableOn (hφ_diff.mul hinvD_diff))
  have hM_schur : IsOpDiskSchur M := isOpDiskSchur_iff.mpr
    ⟨hM_diff, fun z hz ↦ norm_juliaMoebius_le_one hA_lt (hG_le_one z hz)⟩
  have hM_eq : ∀ z : ℂ, M z = z ^ n • K z := fun z ↦ by
    ext x
    simp only [M, K, H_op, hH_mul z, ContinuousLinearMap.comp_apply, smul_apply, map_smul]
  have hK0_norm : ‖K 0‖ ≤ 1 := opNorm_le_of_unit_inner_le' (K 0) zero_le_one fun x y hx hy ↦ by
    have hψ_schur := hM_schur.inner_isDiskSchur hx.le hy.le
    let L : (H →L[ℂ] H) →L[ℂ] ℂ := (innerSL ℂ x).comp (ContinuousLinearMap.apply ℂ H y)
    have hkxy_diff : DifferentiableOn ℂ (fun z ↦ ⟪x, K z y⟫_ℂ) (Metric.ball 0 1) :=
      L.differentiable.comp_differentiableOn hK_diff
    have hψ_eq : ∀ z : ℂ, ⟪x, M z y⟫_ℂ = z ^ n * ⟪x, K z y⟫_ℂ := fun z ↦ by
      rw [hM_eq z, smul_apply, inner_smul_right]
    have hψ_zero : ∀ j < n, iteratedDeriv j (fun z ↦ ⟪x, M z y⟫_ℂ) 0 = 0 := fun j hj ↦ by
      rw [show (fun z ↦ ⟪x, M z y⟫_ℂ) = fun z ↦ z ^ n * ⟪x, K z y⟫_ℂ from funext hψ_eq]
      exact iteratedDeriv_pow_mul_zero_scalar_of_lt hj
        (hkxy_diff.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).contDiffAt
    have hle_t : ∀ᶠ r : ℝ in 𝓝[>] 0, ‖⟪x, K (r : ℂ) y⟫_ℂ‖ ≤ 1 := by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with r hr
      have hmem : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hr.1.le]; exact hr.2
      have hbd := hψ_schur.norm_le_pow_of_iteratedDeriv_zero_eq_zero hψ_zero hmem
      rw [hψ_eq, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hr.1.le] at hbd
      exact le_of_mul_le_mul_left (hbd.trans_eq (mul_one _).symm) (pow_pos hr.1 n)
    exact le_of_tendsto ((hkxy_diff.analyticAt (isOpen_ball.mem_nhds
      (mem_ball_self one_pos))).continuousAt.norm.tendsto.comp
      ((continuous_ofReal.tendsto' 0 0 ofReal_zero).mono_left nhdsWithin_le_nhds)) hle_t
  have hPs_sq : P.posSqrt * P.posSqrt = P := ContinuousLinearMap.posSqrt_comp_posSqrt hP_pos
  have hQs_sq : Q.posSqrt * Q.posSqrt = Q := ContinuousLinearMap.posSqrt_comp_posSqrt hQ_pos
  have hP_unit : IsUnit P := isUnit_one_sub_of_norm_lt_one
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans_lt (by
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact (mul_le_of_le_one_right (norm_nonneg A) hA_le).trans_lt hA_lt))
  have hQ_unit : IsUnit Q := isUnit_one_sub_of_norm_lt_one (by
    rw [ContinuousLinearMap.norm_adjoint_comp_self]
    exact (mul_le_of_le_one_right (norm_nonneg A) hA_le).trans_lt hA_lt)
  have hPs_unit : IsUnit P.posSqrt :=
    isUnit_of_mul_self_isUnit (by rw [hPs_sq]; exact hP_unit)
  have hQs_unit : IsUnit Q.posSqrt :=
    isUnit_of_mul_self_isUnit (by rw [hQs_sq]; exact hQ_unit)
  have hD0 : D 0 = Q := by simp [D, Q, hG0]
  have hinvQ_mul : invD 0 * Q.posSqrt = Ring.inverse Q.posSqrt := by
    have hmul : invD 0 * Q.posSqrt * Q.posSqrt = 1 := by
      rw [mul_assoc, hQs_sq]
      dsimp only [invD]
      rw [hD0, Ring.inverse_mul_cancel _ hQ_unit]
    calc invD 0 * Q.posSqrt = (invD 0 * Q.posSqrt) * (Q.posSqrt * Ring.inverse Q.posSqrt) := by
          rw [Ring.mul_inverse_cancel _ hQs_unit, mul_one]
      _ = (invD 0 * Q.posSqrt * Q.posSqrt) * Ring.inverse Q.posSqrt := (mul_assoc _ _ _).symm
      _ = Ring.inverse Q.posSqrt := by rw [hmul, one_mul]
  have hG_tc_eq : taylorCoeffZeroOp G n = P.posSqrt ∘L K 0 ∘L Q.posSqrt := by
    have hK0_eq :
        K 0 = Ring.inverse P.posSqrt * taylorCoeffZeroOp G n * Ring.inverse Q.posSqrt := by
      change Ring.inverse P.posSqrt * H_op 0 * (invD 0 * Q.posSqrt) = _
      rw [hH0, hinvQ_mul, mul_assoc]
    calc taylorCoeffZeroOp G n
        = (P.posSqrt * Ring.inverse P.posSqrt) * taylorCoeffZeroOp G n *
            (Ring.inverse Q.posSqrt * Q.posSqrt) := by
          rw [Ring.mul_inverse_cancel _ hPs_unit, Ring.inverse_mul_cancel _ hQs_unit, one_mul,
            mul_one]
      _ = P.posSqrt * (Ring.inverse P.posSqrt * taylorCoeffZeroOp G n * Ring.inverse Q.posSqrt) *
            Q.posSqrt := by simp only [mul_assoc]
      _ = P.posSqrt ∘L K 0 ∘L Q.posSqrt := by rw [← hK0_eq]; rfl
  have htc_G : taylorCoeffZeroOp G n = (t : ℂ) • taylorCoeffZeroOp f n := by
    rw [← hgn]
    exact taylorCoeffZeroOp_eq_of_hasSum_on_ball
      (fun z hz ↦ ((hasSum_taylorCoeffZeroOp_mul_pow hg.differentiableOn hz).const_smul
        (t : ℂ)).congr_fun fun k ↦ smul_comm (z ^ k) (t : ℂ) (taylorCoeffZeroOp g k)) n
  have hP_sqrt : ‖P.posSqrt‖ = Real.sqrt ‖P‖ := by
    have hsq : ‖P.posSqrt‖ ^ 2 = ‖P‖ := by
      rw [sq, ← ContinuousLinearMap.norm_adjoint_comp_self, ContinuousLinearMap.adjoint_posSqrt]
      change ‖P.posSqrt * P.posSqrt‖ = ‖P‖
      rw [hPs_sq]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hQ_sqrt : ‖Q.posSqrt‖ = Real.sqrt ‖Q‖ := by
    have hsq : ‖Q.posSqrt‖ ^ 2 = ‖Q‖ := by
      rw [sq, ← ContinuousLinearMap.norm_adjoint_comp_self, ContinuousLinearMap.adjoint_posSqrt]
      change ‖Q.posSqrt * Q.posSqrt‖ = ‖Q‖
      rw [hQs_sq]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hnorm_G : t * ‖taylorCoeffZeroOp f n‖ = ‖taylorCoeffZeroOp G n‖ := by
    rw [htc_G, norm_smul, norm_real, Real.norm_of_nonneg ht0.le]
  calc t * ‖taylorCoeffZeroOp f n‖ = ‖P.posSqrt ∘L K 0 ∘L Q.posSqrt‖ := by rw [hnorm_G, hG_tc_eq]
    _ ≤ ‖P.posSqrt‖ * ‖K 0 ∘L Q.posSqrt‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖P.posSqrt‖ * (‖K 0‖ * ‖Q.posSqrt‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ ‖P.posSqrt‖ * (1 * ‖Q.posSqrt‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK0_norm (norm_nonneg _))
          (norm_nonneg _)
    _ = Real.sqrt ‖Q‖ * Real.sqrt ‖P‖ := by rw [one_mul, hP_sqrt, hQ_sqrt, mul_comm]

/-- **Anderson–Rovnyak operator coefficient inequality (`a = 0`)**: for `f ∈ IsOpDiskSchur` on a
complex Hilbert space `H` and `n ≥ 1`,
`‖taylorCoeffZeroOp f n‖ ≤ √‖1 - (f 0)† ∘L f 0‖ * √‖1 - f 0 ∘L (f 0)†‖`. -/
theorem norm_taylorCoeffZeroOp_le_sqrt_defect {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {f : ℂ → (H →L[ℂ] H)} (hf : IsOpDiskSchur f)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖taylorCoeffZeroOp f n‖ ≤
      Real.sqrt ‖1 - (f 0)† ∘L f 0‖ * Real.sqrt ‖1 - f 0 ∘L (f 0)†‖ := by
  let lhs : ℝ → ℝ := fun t ↦ t * ‖taylorCoeffZeroOp f n‖
  let rhs : ℝ → ℝ := fun t ↦
    Real.sqrt ‖(1 : H →L[ℂ] H) - ((t : ℂ) • f 0)† ∘L ((t : ℂ) • f 0)‖ *
      Real.sqrt ‖(1 : H →L[ℂ] H) - ((t : ℂ) • f 0) ∘L ((t : ℂ) • f 0)†‖
  have hlhs_lim : Tendsto lhs (𝓝[<] (1 : ℝ)) (𝓝 ‖taylorCoeffZeroOp f n‖) := by
    have hc : Continuous lhs := by dsimp [lhs]; fun_prop
    simpa [lhs] using hc.continuousAt (x := 1).tendsto.mono_left nhdsWithin_le_nhds
  have hrhs_cont : Continuous rhs := by
    have hsmul : Continuous (fun t : ℝ ↦ (t : ℂ) • f 0) :=
      Complex.continuous_ofReal.smul continuous_const
    have hadj : Continuous (fun t : ℝ ↦ ((t : ℂ) • f 0)†) := by
      have hfun : (fun t : ℝ ↦ ((t : ℂ) • f 0)†) = fun t : ℝ ↦ (t : ℂ) • (f 0)† := by
        funext t
        rw [← ContinuousLinearMap.star_eq_adjoint, star_smul,
          ContinuousLinearMap.star_eq_adjoint, Complex.star_def, conj_ofReal]
      rw [hfun]
      exact Complex.continuous_ofReal.smul continuous_const
    have hmul1 : Continuous (fun t : ℝ ↦ ((t : ℂ) • f 0)† ∘L ((t : ℂ) • f 0)) :=
      hadj.clm_comp hsmul
    have hmul2 : Continuous (fun t : ℝ ↦ ((t : ℂ) • f 0) ∘L ((t : ℂ) • f 0)†) :=
      hsmul.clm_comp hadj
    exact ((continuous_const.sub hmul1).norm.sqrt).mul ((continuous_const.sub hmul2).norm.sqrt)
  have hrhs_lim : Tendsto rhs (𝓝[<] (1 : ℝ))
      (𝓝 (Real.sqrt ‖1 - (f 0)† ∘L f 0‖ * Real.sqrt ‖1 - f 0 ∘L (f 0)†‖)) := by
    simpa [rhs] using hrhs_cont.continuousAt (x := 1).tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ t : ℝ in 𝓝[<] (1 : ℝ), lhs t ≤ rhs t := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    exact norm_taylorCoeffZeroOp_le_sqrt_defect_aux hf hn ht.1 ht.2
  exact le_of_tendsto_of_tendsto hlhs_lim hrhs_lim hev

private lemma moebiusTermOp_iteratedDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) (α β : ℂ) {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    iteratedDeriv n (fun u : ℂ ↦ (α * u * (1 - β * u)⁻¹) ^ k • v) 0 =
      ((n.factorial : ℂ) * ((n - 1).choose (k - 1) : ℂ) * α ^ k * β ^ (n - k)) • v := by
  have hfun : (fun u : ℂ ↦ (α * u * (1 - β * u)⁻¹) ^ k • v) =
      fun u : ℂ ↦ (α ^ k * (u ^ k * (1 - u * β)⁻¹ ^ ((k - 1) + 1))) • v := by
    ext u
    rw [Nat.sub_add_cancel hk1, mul_pow, mul_pow, mul_comm β u, mul_assoc]
  have hf_cd : ContDiffAt ℂ n
      (fun u : ℂ ↦ α ^ k * (u ^ k * (1 - u * β)⁻¹ ^ ((k - 1) + 1))) 0 := by
    refine contDiffAt_const.mul ((contDiffAt_id.pow k).mul ?_)
    have hsub : ContDiffAt ℂ n (fun u : ℂ ↦ 1 - u * β) 0 :=
      contDiffAt_const.sub (contDiffAt_id.mul contDiffAt_const)
    exact (hsub.inv (by simp)).pow ((k - 1) + 1)
  rw [hfun, iteratedDeriv_smul_const hf_cd v, iteratedDeriv_const_mul_field]
  have hp_cd : ContDiffAt ℂ n (fun u : ℂ ↦ u ^ k) 0 := contDiffAt_id.pow k
  have hinv_cd : ContDiffAt ℂ n (fun u : ℂ ↦ (1 - u * β)⁻¹ ^ ((k - 1) + 1)) 0 := by
    have hsub : ContDiffAt ℂ n (fun u : ℂ ↦ 1 - u * β) 0 :=
      contDiffAt_const.sub (contDiffAt_id.mul contDiffAt_const)
    exact (hsub.inv (by simp)).pow ((k - 1) + 1)
  rw [iteratedDeriv_fun_mul hp_cd hinv_cd, Finset.sum_eq_single k]
  · rw [iteratedDeriv_fun_pow_zero]; simp only [↓reduceIte]
    have hinv_id := Complex.inv_factorial_mul_iteratedDeriv_inv_one_sub_mul_pow (n - k) (k - 1)
      (x := 0) (y := β) (by simp)
    have hinv_eq : iteratedDeriv (n - k) (fun u : ℂ ↦ (1 - u * β)⁻¹ ^ ((k - 1) + 1)) 0 =
        (((n - k).factorial : ℂ) * (Nat.choose (n - 1) (n - k) : ℂ) * β ^ (n - k)) := by
      have hfac : (((n - k).factorial : ℂ)) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
      have hidx : (n - k) + (k - 1) = n - 1 := by omega
      rw [hidx, zero_mul, sub_zero, inv_one, one_pow, mul_one] at hinv_id
      calc iteratedDeriv (n - k) (fun u : ℂ ↦ (1 - u * β)⁻¹ ^ ((k - 1) + 1)) 0
          = ((n - k).factorial : ℂ) * (((n - k).factorial : ℂ)⁻¹ *
              iteratedDeriv (n - k) (fun u : ℂ ↦ (1 - u * β)⁻¹ ^ ((k - 1) + 1)) 0) := by
            rw [← mul_assoc, mul_inv_cancel₀ hfac, one_mul]
        _ = ((n - k).factorial : ℂ) * ((Nat.choose (n - 1) (n - k) : ℂ) * β ^ (n - k)) := by
            rw [hinv_id]
        _ = ((n - k).factorial : ℂ) * (Nat.choose (n - 1) (n - k) : ℂ) * β ^ (n - k) := by ring
    rw [hinv_eq]
    have hsymm : Nat.choose (n - 1) (n - k) = Nat.choose (n - 1) (k - 1) := by
      rw [← Nat.choose_symm (by omega : k - 1 ≤ n - 1), show n - 1 - (k - 1) = n - k by omega]
    have hcomb : (n.choose k : ℂ) * (k.factorial : ℂ) * ((n - k).factorial : ℂ) =
        (n.factorial : ℂ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
    rw [hsymm]
    congr 1
    calc α ^ k * ((n.choose k : ℂ) * (k.factorial : ℂ) *
          (((n - k).factorial : ℂ) * ((n - 1).choose (k - 1) : ℂ) * β ^ (n - k)))
        = ((n.choose k : ℂ) * (k.factorial : ℂ) * ((n - k).factorial : ℂ)) *
            ((n - 1).choose (k - 1) : ℂ) * α ^ k * β ^ (n - k) := by ring
      _ = (n.factorial : ℂ) * ((n - 1).choose (k - 1) : ℂ) * α ^ k * β ^ (n - k) := by
          rw [hcomb]
  · intro i _ hik
    rw [iteratedDeriv_fun_pow_zero, ite_eq_right (fun h ↦ absurd h hik), Nat.cast_zero,
      mul_zero, zero_mul]
  · intro hk_not; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn)) hk_not

private lemma iteratedDeriv_div_factorial_eq_moebius_sum_op {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {B : ℂ → E} (hB : DifferentiableOn ℂ B (Metric.ball 0 1))
    {n : ℕ} (hn : 1 ≤ n) {a : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1) :
    let ψ : ℂ → ℂ := fun ξ ↦ (ξ - -a) / (1 - starRingEnd ℂ (-a) * ξ)
    let α : ℂ := ((1 - ‖a‖ ^ 2 : ℝ) : ℂ)⁻¹
    let β : ℂ := starRingEnd ℂ a * α
    (n.factorial : ℂ)⁻¹ • iteratedDeriv n B a =
      ∑ j ∈ Finset.range n,
        (((n - 1).choose j : ℂ) * α ^ (j + 1) * β ^ (n - (j + 1))) •
          taylorCoeffZeroOp (B ∘ ψ) (j + 1) := by
  intro ψ α β
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have ha_neg : ‖-a‖ < 1 := by simpa using ha1
  let F : ℂ → E := B ∘ ψ
  have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 1) :=
    hB.comp (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ha_neg)
      (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha_neg)
  let P : ℂ → E := fun ξ ↦ ∑ k ∈ Finset.range (n + 1), ξ ^ k • taylorCoeffZeroOp F k
  have hP_diff : DifferentiableOn ℂ P (Metric.ball 0 1) :=
    DifferentiableOn.fun_sum fun k _ ↦ (differentiableOn_id.pow k).smul_const _
  have hFP_zero : ∀ j < n + 1, iteratedDeriv j (F - P) 0 = 0 := fun j hj ↦ by
    have hF_c : ContDiffAt ℂ j F 0 :=
      (hF_diff.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).contDiffAt
    have hterm_P : ∀ k ∈ Finset.range (n + 1),
        ContDiffAt ℂ j (fun ξ : ℂ ↦ ξ ^ k • taylorCoeffZeroOp F k) 0 :=
      fun k _ ↦ (contDiffAt_id.pow k).smul contDiffAt_const
    have hP_c : ContDiffAt ℂ j P 0 := by
      simpa only [P, Finset.sum_apply] using ContDiffAt.sum hterm_P
    rw [show F - P = fun ξ ↦ F ξ - P ξ from rfl, iteratedDeriv_fun_sub hF_c hP_c, sub_eq_zero]
    symm
    change iteratedDeriv j (fun ξ ↦ ∑ k ∈ Finset.range (n + 1),
      ξ ^ k • taylorCoeffZeroOp F k) 0 = iteratedDeriv j F 0
    rw [iteratedDeriv_fun_sum hterm_P, Finset.sum_eq_single j]
    · rw [iteratedDeriv_smul_const (contDiffAt_id.pow j), iteratedDeriv_fun_pow_zero]
      simp only [↓reduceIte]
      rw [taylorCoeffZeroOp_def,
        smul_inv_smul₀ ((Nat.cast_ne_zero (R := ℂ)).mpr (Nat.factorial_ne_zero j))]
    · intro k _ hkj
      rw [iteratedDeriv_smul_const (contDiffAt_id.pow k), iteratedDeriv_fun_pow_zero,
        ite_eq_right (fun h ↦ absurd h hkj.symm), Nat.cast_zero, zero_smul]
    · intro hj_not; exact absurd (Finset.mem_range.mpr hj) hj_not
  obtain ⟨hR_diff, hR_eq, -⟩ := iterDslopeOp'_spec (hF_diff.sub hP_diff) (n + 1) hFP_zero
  let ζ : ℂ → ℂ := fun w ↦ (w - a) / (1 - starRingEnd ℂ a * w)
  let U : Set ℂ := {u : ℂ | u + a ∈ Metric.ball (0 : ℂ) 1}
  have hU_open : IsOpen U := isOpen_ball.preimage (continuous_id.add continuous_const)
  have h0U : (0 : ℂ) ∈ U := by simpa [U] using ha
  let G : ℂ → E := fun u ↦
    ((1 - starRingEnd ℂ a * (u + a)) ^ (n + 1))⁻¹ • iterDslopeOp' (n + 1) (F - P) (ζ (u + a))
  have hG_diff : DifferentiableOn ℂ G U := by
    have hadd : DifferentiableOn ℂ (fun u : ℂ ↦ u + a) U := differentiableOn_id.add_const a
    have hdenU :
        DifferentiableOn ℂ (fun u : ℂ ↦ ((1 - starRingEnd ℂ a * (u + a)) ^ (n + 1))⁻¹) U :=
      (((differentiableOn_const (1 : ℂ)).sub
        ((differentiableOn_const _).mul hadd)).pow (n + 1)).inv fun _ hu ↦
          pow_ne_zero (n + 1) (TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hu ha)
    exact hdenU.smul (hR_diff.comp
      ((TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ha1).comp
        hadd fun _ hu ↦ hu)
      ((TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha1).comp fun _ hu ↦ hu))
  have hα_ne : ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one ha1).ne'
  have hζ_shift : ∀ u ∈ U, ζ (u + a) = α * u * (1 - β * u)⁻¹ := fun u hu ↦ by
    have hden1 : 1 - starRingEnd ℂ a * (u + a) ≠ 0 :=
      TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hu ha
    have hconj : starRingEnd ℂ a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by rw [conj_mul']; push_cast; rfl
    have hden_eq : 1 - starRingEnd ℂ a * (u + a) = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * (1 - β * u) := by
      simp only [β, α]
      calc 1 - starRingEnd ℂ a * (u + a)
          = (1 - starRingEnd ℂ a * a) - starRingEnd ℂ a * u := by ring
        _ = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) - starRingEnd ℂ a * u := by rw [hconj]; push_cast; ring
        _ = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * (1 - starRingEnd ℂ a * ((1 - ‖a‖ ^ 2 : ℝ) : ℂ)⁻¹ * u) := by
              field_simp [hα_ne]
    have hden2 : 1 - β * u ≠ 0 := fun h0 ↦ hden1 (by rw [hden_eq, h0, mul_zero])
    simp only [ζ, add_sub_cancel_right, hden_eq, α]; field_simp [hα_ne, hden2]
  have hf_shift : (fun u : ℂ ↦ B (u + a)) =ᶠ[𝓝 (0 : ℂ)] fun u : ℂ ↦
      (∑ k ∈ Finset.range (n + 1), (α * u * (1 - β * u)⁻¹) ^ k • taylorCoeffZeroOp F k) +
        u ^ (n + 1) • G u := by
    filter_upwards [hU_open.mem_nhds h0U] with u hu
    have hlinv : ψ (ζ (u + a)) = u + a :=
      TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one ha1 hu
    calc B (u + a) = F (ζ (u + a)) := by simp [F, hlinv]
      _ = P (ζ (u + a)) + (ζ (u + a)) ^ (n + 1) • iterDslopeOp' (n + 1) (F - P) (ζ (u + a)) :=
            eq_add_of_sub_eq' (hR_eq (ζ (u + a)))
      _ = (∑ k ∈ Finset.range (n + 1), (α * u * (1 - β * u)⁻¹) ^ k • taylorCoeffZeroOp F k) +
            u ^ (n + 1) • G u := by
            simp only [P, G]; congr 1
            · exact Finset.sum_congr rfl fun k _ ↦ by rw [hζ_shift u hu]
            · simp only [ζ, add_sub_cancel_right, div_eq_mul_inv, mul_pow, inv_pow, smul_smul]
  have hterm_cont : ∀ k ∈ Finset.range (n + 1),
      ContDiffAt ℂ n (fun u : ℂ ↦ (α * u * (1 - β * u)⁻¹) ^ k • taylorCoeffZeroOp F k) 0 := by
    intro k _
    have hsub : ContDiffAt ℂ n (fun u : ℂ ↦ 1 - β * u) 0 :=
      contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)
    have h1 : ContDiffAt ℂ n (fun u : ℂ ↦ (1 - β * u)⁻¹) 0 := hsub.inv (by simp)
    exact (ContDiffAt.pow ((contDiffAt_const.mul contDiffAt_id).mul h1) k).smul contDiffAt_const
  have hG_c : ContDiffAt ℂ n G 0 := (hG_diff.analyticAt (hU_open.mem_nhds h0U)).contDiffAt
  have hrem_cont : ContDiffAt ℂ n (fun u : ℂ ↦ u ^ (n + 1) • G u) 0 :=
    (contDiffAt_id.pow (n + 1)).smul hG_c
  have hsum_cont : ContDiffAt ℂ n (fun u : ℂ ↦
      ∑ k ∈ Finset.range (n + 1), (α * u * (1 - β * u)⁻¹) ^ k • taylorCoeffZeroOp F k) 0 := by
    simpa only [Finset.sum_apply] using ContDiffAt.sum hterm_cont
  have hderiv_eq : iteratedDeriv n B a =
      ∑ j ∈ Finset.range n,
        ((n.factorial : ℂ) * ((n - 1).choose j : ℂ) * α ^ (j + 1) * β ^ (n - (j + 1))) •
          taylorCoeffZeroOp F (j + 1) := by
    have hshift : iteratedDeriv n B a = iteratedDeriv n (fun u : ℂ ↦ B (u + a)) 0 := by
      have hc := congr_fun (iteratedDeriv_comp_const_add n B a) 0
      simpa [add_comm a] using hc.symm
    rw [hshift, hf_shift.iteratedDeriv_eq n, iteratedDeriv_fun_add hsum_cont hrem_cont,
      iteratedDeriv_pow_smul_zero_of_lt n hU_open h0U hG_diff (Nat.lt_succ_self n), add_zero,
      iteratedDeriv_fun_sum hterm_cont, Finset.sum_range_succ']
    have h0_const : (fun u : ℂ ↦ (α * u * (1 - β * u)⁻¹) ^ 0 • taylorCoeffZeroOp F 0) =
        fun _ ↦ taylorCoeffZeroOp F 0 := by ext; simp
    have hnpos : 0 < n := by omega
    have h0_zero : iteratedDeriv n
        (fun u : ℂ ↦ (α * u * (1 - β * u)⁻¹) ^ 0 • taylorCoeffZeroOp F 0) 0 = 0 := by
      rw [h0_const, iteratedDeriv_const, ite_eq_right (fun h ↦ absurd h hnpos.ne')]
    rw [h0_zero, add_zero]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simpa [Nat.add_sub_cancel] using
      moebiusTermOp_iteratedDeriv (taylorCoeffZeroOp F (j + 1)) α β
        (Nat.le_add_left 1 j) (Finset.mem_range.mp hj)
  rw [hderiv_eq, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfac_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [smul_smul]; congr 1; field_simp [hfac_ne]

/-- **Anderson–Rovnyak operator higher-order Schwarz–Pick inequality (`Lemma 4.1`)**: for any
`B ∈ IsOpDiskSchur` on a complex Hilbert space `H`, `a ∈ Metric.ball (0 : ℂ) 1`, and `n ≥ 1`,
`(1 - ‖a‖)^(n - 1) * ‖(n!)⁻¹ • iteratedDeriv n B a‖` is bounded by
`√‖1 - (B a)† ∘L B a‖ * √‖1 - B a ∘L (B a)†‖ / (1 - ‖a‖^2)`. -/
theorem anderson_rovnyak_schwarz_pick {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {B : ℂ → (H →L[ℂ] H)} (hB : IsOpDiskSchur B)
    {a : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1) {n : ℕ} (hn : 1 ≤ n) :
    (1 - ‖a‖) ^ (n - 1) * ‖(n.factorial : ℂ)⁻¹ • iteratedDeriv n B a‖ ≤
      Real.sqrt ‖1 - (B a)† ∘L B a‖ * Real.sqrt ‖1 - B a ∘L (B a)†‖ / (1 - ‖a‖ ^ 2) := by
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have ha_neg : ‖-a‖ < 1 := by simpa using ha1
  have ha2_pos : 0 < 1 - ‖a‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one ha1
  let ψ : ℂ → ℂ := fun ξ ↦ (ξ - -a) / (1 - starRingEnd ℂ (-a) * ξ)
  let F : ℂ → (H →L[ℂ] H) := B ∘ ψ
  have hF_schur : IsOpDiskSchur F := isOpDiskSchur_iff.mpr
    ⟨hB.differentiableOn.comp
        (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ha_neg)
        (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha_neg),
      fun _ hw ↦ hB.norm_le_one
        (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha_neg hw)⟩
  have hF0 : F 0 = B a := by simp [F, ψ]
  let α : ℂ := ((1 - ‖a‖ ^ 2 : ℝ) : ℂ)⁻¹
  let β : ℂ := starRingEnd ℂ a * α
  have hnorm_α : ‖α‖ = (1 - ‖a‖ ^ 2)⁻¹ := by
    simp only [α, norm_inv, norm_real, Real.norm_of_nonneg ha2_pos.le]
  have hnorm_β : ‖β‖ = ‖a‖ * (1 - ‖a‖ ^ 2)⁻¹ := by simp only [β, norm_mul, norm_conj, hnorm_α]
  let D : ℝ := Real.sqrt ‖1 - (B a)† ∘L B a‖ * Real.sqrt ‖1 - B a ∘L (B a)†‖
  have hD_nn : 0 ≤ D := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hcoeff : ∀ j : ℕ, ‖taylorCoeffZeroOp F (j + 1)‖ ≤ D := fun j ↦ by
    simpa [D, hF0] using norm_taylorCoeffZeroOp_le_sqrt_defect hF_schur (Nat.le_add_left 1 j)
  have hsum_bound :
      ‖(n.factorial : ℂ)⁻¹ • iteratedDeriv n B a‖ ≤
        D * (1 - ‖a‖ ^ 2)⁻¹ ^ n *
          ∑ j ∈ Finset.range n, ((n - 1).choose j : ℝ) * ‖a‖ ^ (n - 1 - j) := by
    rw [iteratedDeriv_div_factorial_eq_moebius_sum_op hB.differentiableOn hn ha]
    have hterm : ∀ j ∈ Finset.range n,
        ‖(((n - 1).choose j : ℂ) * α ^ (j + 1) * β ^ (n - (j + 1))) •
            taylorCoeffZeroOp F (j + 1)‖ ≤
          D * (1 - ‖a‖ ^ 2)⁻¹ ^ n * (((n - 1).choose j : ℝ) * ‖a‖ ^ (n - 1 - j)) := by
      intro j hj
      have hj_lt : j < n := Finset.mem_range.mp hj
      have hsub_eq : n - (j + 1) = n - 1 - j := by omega
      have hadd_eq : (j + 1) + (n - (j + 1)) = n := Nat.add_sub_of_le hj_lt
      rw [norm_smul]
      simp only [norm_mul, Complex.norm_natCast, norm_pow, hnorm_α, hnorm_β, mul_pow]
      have hpow_merge : (1 - ‖a‖ ^ 2)⁻¹ ^ (j + 1) *
          (‖a‖ ^ (n - (j + 1)) * (1 - ‖a‖ ^ 2)⁻¹ ^ (n - (j + 1))) =
          ‖a‖ ^ (n - 1 - j) * (1 - ‖a‖ ^ 2)⁻¹ ^ n := by
        calc (1 - ‖a‖ ^ 2)⁻¹ ^ (j + 1) *
              (‖a‖ ^ (n - (j + 1)) * (1 - ‖a‖ ^ 2)⁻¹ ^ (n - (j + 1)))
            = ‖a‖ ^ (n - (j + 1)) *
                ((1 - ‖a‖ ^ 2)⁻¹ ^ (j + 1) * (1 - ‖a‖ ^ 2)⁻¹ ^ (n - (j + 1))) := by ring
          _ = ‖a‖ ^ (n - 1 - j) * (1 - ‖a‖ ^ 2)⁻¹ ^ n := by rw [← pow_add, hadd_eq, hsub_eq]
      rw [mul_assoc ((n - 1).choose j : ℝ), hpow_merge]
      have hnn : 0 ≤ ((n - 1).choose j : ℝ) * (‖a‖ ^ (n - 1 - j) * (1 - ‖a‖ ^ 2)⁻¹ ^ n) :=
        mul_nonneg (Nat.cast_nonneg _)
          (mul_nonneg (pow_nonneg (norm_nonneg a) _) (pow_nonneg (inv_nonneg.mpr ha2_pos.le) n))
      exact (mul_le_mul_of_nonneg_left (hcoeff j) hnn).trans_eq (by ring)
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum _ _ _).symm)
  let m : ℕ := n - 1
  have hm : m + 1 = n := Nat.sub_add_cancel hn
  have hbinom : ∑ j ∈ Finset.range n, (m.choose j : ℝ) * ‖a‖ ^ (m - j) = (1 + ‖a‖) ^ m := by
    rw [← hm, add_pow 1 ‖a‖ m]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
  have hrhs_eq : D * (1 - ‖a‖ ^ 2)⁻¹ ^ n * (1 + ‖a‖) ^ m =
      D / ((1 - ‖a‖) ^ m * (1 - ‖a‖ ^ 2)) := by
    have hpow_split : (1 - ‖a‖ ^ 2) ^ n = (1 - ‖a‖) ^ m * (1 + ‖a‖) ^ m * (1 - ‖a‖ ^ 2) := by
      rw [← hm, pow_succ]; have hsq : 1 - ‖a‖ ^ 2 = (1 - ‖a‖) * (1 + ‖a‖) := by ring
      rw [hsq, mul_pow, ← hsq]
    rw [inv_pow, hpow_split]
    field_simp [(sub_pos.mpr ha1).ne', (show 0 < 1 + ‖a‖ by linarith [norm_nonneg a]).ne',
      ha2_pos.ne']
  have hdiv : ‖(n.factorial : ℂ)⁻¹ • iteratedDeriv n B a‖ ≤
      D / ((1 - ‖a‖) ^ (n - 1) * (1 - ‖a‖ ^ 2)) := hsum_bound.trans_eq (by rw [hbinom, hrhs_eq])
  have h1a_pos : 0 < (1 - ‖a‖) ^ (n - 1) := pow_pos (sub_pos.mpr ha1) (n - 1)
  calc (1 - ‖a‖) ^ (n - 1) * ‖(n.factorial : ℂ)⁻¹ • iteratedDeriv n B a‖
      ≤ (1 - ‖a‖) ^ (n - 1) * (D / ((1 - ‖a‖) ^ (n - 1) * (1 - ‖a‖ ^ 2))) :=
        mul_le_mul_of_nonneg_left hdiv h1a_pos.le
    _ = D / (1 - ‖a‖ ^ 2) := by
        field_simp [h1a_pos.ne', ha2_pos.ne']

/-- Power `(1 / 2 : ℝ)` form of the Anderson–Rovnyak operator Schwarz–Pick inequality
(`Lemma 4.1`). -/
theorem anderson_rovnyak_schwarz_pick_rpow {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {B : ℂ → (H →L[ℂ] H)} (hB : IsOpDiskSchur B)
    {a : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1) {n : ℕ} (hn : 1 ≤ n) :
    (1 - ‖a‖) ^ (n - 1) * ‖(n.factorial : ℂ)⁻¹ • iteratedDeriv n B a‖ ≤
      ‖1 - (B a)† ∘L B a‖ ^ (1 / 2 : ℝ) * ‖1 - B a ∘L (B a)†‖ ^ (1 / 2 : ℝ) /
        (1 - ‖a‖ ^ 2) := by
  simpa only [← Real.sqrt_eq_rpow] using anderson_rovnyak_schwarz_pick hB ha hn

end AndersonRovnyakLemma41

end Papers.arxiv_2411_01677
