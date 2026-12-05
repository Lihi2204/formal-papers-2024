/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenguo Liang, Zhengce Zhang, "A priori
   estimates and Liouville-type theorems for the semilinear parabolic equations involving the
   nonlinear gradient source", arXiv:2408.02893, https://arxiv.org/abs/2408.02893, DOI:
   https://doi.org/10.1007/s00526-024-02907-1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Core Definitions and Non-Vacuity Witnesses for `arxiv-2408.02893`

This module defines the parabolic cylinders, critical exponents, classical `C^{2,1}` regularity,
semilinear parabolic gradient-source equations `\eqref{eq1}` and `\eqref{f-g}`, and the smooth
radial Bernstein cutoff `\eqref{dfi-eta}` for Liang--Zhang (`arXiv:2408.02893v1`), together with
scaling/translation invariance lemmas and non-vacuity witnesses.

## Main declarations

* `Papers.arxiv_2408_02893.BidautVeronLt`: the Bidaut-Véron exponent condition `p < p_B`.
* `Papers.arxiv_2408_02893.criticalGradExponent`: `2p / (p + 1)`.
* `Papers.arxiv_2408_02893.criticalCouplingM0`: threshold `M₀(N, p)` from critical Bernstein
  estimates.
* `Papers.arxiv_2408_02893.parabolicCyl`, `Papers.arxiv_2408_02893.symParabolicCyl`:
  parabolic cylinders `Q_{T,R}` and `Q_R`.
* `Papers.arxiv_2408_02893.IsClassicalC21On`: classical `C^{2,1}(Ω × I)` parabolic regularity.
* `Papers.arxiv_2408_02893.IsClassicalSemilinearGradientSolOn`,
  `Papers.arxiv_2408_02893.IsClassicalGeneralGradientSolOn`: classical nonnegative solutions of
  `u_t - Δ u = u^p + M |∇ u|^q` and `u_t - Δ u = f(u) + M |∇ u|^{2p/(p+1)}`.
* `Papers.arxiv_2408_02893.exists_bernstein_cutoff`: explicit radial `C²` cutoff
  `\eqref{dfi-eta}`.
* `Papers.arxiv_2408_02893.isClassicalSemilinearGradientSolOn_ode`,
  `Papers.arxiv_2408_02893.isClassicalGeneralGradientSolOn_spatial_witness`: positive
  non-vacuity witnesses with nontrivial time dependence and nontrivial spatial gradient.

## Source correspondence

* `main.tex` (`arXiv:2408.02893v1`):
  * `\eqref{eq1}` (`main.tex:184-187`): `IsClassicalSemilinearGradientSolOn`.
  * `p_B` (`main.tex:195-202`): `BidautVeronLt`.
  * `Q_{T,R}` (`main.tex:233-236`): `parabolicCyl`.
  * `M_0` (`main.tex:289-291`): `criticalCouplingM0`.
  * `\eqref{f-g}` (`main.tex:372-375`): `IsClassicalGeneralGradientSolOn`.
  * `\eqref{dfi-eta}` (`main.tex:409-416`): `exists_bernstein_cutoff`.
  * `Q_R` (`main.tex:906`): `symParabolicCyl`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ContDiff Gradient InnerProductSpace Laplacian NNReal

namespace Papers.arxiv_2408_02893

section ExponentsAndCylinders

/-- The Bidaut-Véron critical exponent condition `p < p_B`, where `p_B = N(N + 2)/(N - 1)²`
for `N > 1` and `p_B = ∞` for `N = 1`. -/
def BidautVeronLt (N : ℕ) (p : ℝ) : Prop :=
  if N = 1 then True else p < ((N : ℝ) * ((N : ℝ) + 2)) / ((N : ℝ) - 1) ^ 2

theorem bidautVeronLt_def (N : ℕ) (p : ℝ) :
    BidautVeronLt N p ↔
      if N = 1 then True else p < ((N : ℝ) * ((N : ℝ) + 2)) / ((N : ℝ) - 1) ^ 2 := by
  rw [BidautVeronLt]

@[simp]
theorem bidautVeronLt_one (p : ℝ) : BidautVeronLt 1 p := by
  simp [BidautVeronLt]

@[simp]
theorem bidautVeronLt_of_one_lt {N : ℕ} (hN : 1 < N) (p : ℝ) :
    BidautVeronLt N p ↔ p < ((N : ℝ) * ((N : ℝ) + 2)) / ((N : ℝ) - 1) ^ 2 := by
  simp [BidautVeronLt, hN.ne']

/-- When `N ≥ 1`, `1 < p`, and `p < p_B`, the scaling integral exponent `-4p/(p - 1) + N + 2` is
strictly negative (`p < p_B ≤ p_S`). -/
theorem scaling_integral_exponent_neg {N : ℕ} (hN : 0 < N) {p : ℝ} (hp : 1 < p)
    (hpB : BidautVeronLt N p) :
    -(4 * p) / (p - 1) + (N : ℝ) + 2 < 0 := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hsum : -(4 * p) / (p - 1) + (N : ℝ) + 2 =
      (-(4 * p) + ((N : ℝ) + 2) * (p - 1)) / (p - 1) := by
    field_simp [hp1.ne']
    ring
  rw [hsum, div_neg_iff]
  right
  refine ⟨?_, hp1⟩
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hN) with hN1 | hN1
  · rw [← hN1]
    norm_num
    linarith
  · have hp_lt : p < ((N : ℝ) * ((N : ℝ) + 2)) / ((N : ℝ) - 1) ^ 2 :=
      (bidautVeronLt_of_one_lt hN1 p).mp hpB
    have hN_real : (1 : ℝ) < N := by exact_mod_cast hN1
    have hNm1 : 0 < (N : ℝ) - 1 := sub_pos.mpr hN_real
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN1
    rcases eq_or_lt_of_le hN2 with hN2_eq | hN2_lt
    · have hN_nat : N = 2 := by exact_mod_cast hN2_eq.symm
      subst hN_nat
      norm_num
    · have hNm2 : 0 < (N : ℝ) - 2 := sub_pos.mpr hN2_lt
      have hps : ((N : ℝ) * ((N : ℝ) + 2)) / ((N : ℝ) - 1) ^ 2 < ((N : ℝ) + 2) / ((N : ℝ) - 2) := by
        rw [div_lt_div_iff₀ (pow_pos hNm1 2) hNm2]
        nlinarith
      have hp_sobolev : p < ((N : ℝ) + 2) / ((N : ℝ) - 2) := hp_lt.trans hps
      have hm : p * ((N : ℝ) - 2) < (N : ℝ) + 2 := (lt_div_iff₀ hNm2).mp hp_sobolev
      linarith

/-- The critical gradient exponent `q = 2p / (p + 1)`. -/
def criticalGradExponent (p : ℝ) : ℝ :=
  2 * p / (p + 1)

theorem criticalGradExponent_def (p : ℝ) : criticalGradExponent p = 2 * p / (p + 1) := by
  rw [criticalGradExponent]

theorem criticalGradExponent_gt_one {p : ℝ} (hp : 1 < p) : 1 < criticalGradExponent p := by
  rw [criticalGradExponent_def, one_lt_div (by linarith)]
  linarith

theorem criticalGradExponent_lt_two {p : ℝ} (hp : 1 < p) : criticalGradExponent p < 2 := by
  rw [criticalGradExponent_def, div_lt_iff₀ (by linarith)]
  linarith

/-- The critical coupling threshold
`M₀(N, p) = (6 N (p + 1))^(p / (p + 1)) * ((p + 1)/(p - 1))^(1/2)`. -/
def criticalCouplingM0 (N : ℕ) (p : ℝ) : ℝ :=
  (6 * (N : ℝ) * (p + 1)) ^ (p / (p + 1)) * ((p + 1) / (p - 1)) ^ ((1 : ℝ) / 2)

theorem criticalCouplingM0_def (N : ℕ) (p : ℝ) :
    criticalCouplingM0 N p =
      (6 * (N : ℝ) * (p + 1)) ^ (p / (p + 1)) * ((p + 1) / (p - 1)) ^ ((1 : ℝ) / 2) := by
  rw [criticalCouplingM0]

theorem criticalCouplingM0_pos {N : ℕ} (hN : 0 < N) {p : ℝ} (hp : 1 < p) :
    0 < criticalCouplingM0 N p := by
  rw [criticalCouplingM0_def]
  have h1 : 0 < 6 * (N : ℝ) * (p + 1) := by positivity
  have h2 : 0 < (p + 1) / (p - 1) := div_pos (by linarith) (by linarith)
  exact mul_pos (Real.rpow_pos_of_pos h1 _) (Real.rpow_pos_of_pos h2 _)

/-- The parabolic cylinder `Q_{T, R} = B(x₀, R) × (0, T)`. -/
def parabolicCyl {N : ℕ} (x₀ : EuclideanSpace ℝ (Fin N)) (T R : ℝ) :
    Set (EuclideanSpace ℝ (Fin N) × ℝ) :=
  Metric.ball x₀ R ×ˢ Set.Ioo 0 T

theorem parabolicCyl_def {N : ℕ} (x₀ : EuclideanSpace ℝ (Fin N)) (T R : ℝ) :
    parabolicCyl x₀ T R = Metric.ball x₀ R ×ˢ Set.Ioo 0 T := by
  rw [parabolicCyl]

@[simp]
theorem mem_parabolicCyl_iff {N : ℕ} {x₀ : EuclideanSpace ℝ (Fin N)} {T R : ℝ}
    {z : EuclideanSpace ℝ (Fin N) × ℝ} :
    z ∈ parabolicCyl x₀ T R ↔ dist z.1 x₀ < R ∧ 0 < z.2 ∧ z.2 < T := by
  simp [parabolicCyl]

theorem isOpen_parabolicCyl {N : ℕ} (x₀ : EuclideanSpace ℝ (Fin N)) (T R : ℝ) :
    IsOpen (parabolicCyl x₀ T R) :=
  Metric.isOpen_ball.prod isOpen_Ioo

/-- The symmetric centered parabolic cylinder `Q_R = B(0, R) × (-R², R²)`. -/
def symParabolicCyl {N : ℕ} (R : ℝ) : Set (EuclideanSpace ℝ (Fin N) × ℝ) :=
  Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R ×ˢ Set.Ioo (-(R ^ 2)) (R ^ 2)

theorem symParabolicCyl_def {N : ℕ} (R : ℝ) :
    symParabolicCyl (N := N) R =
      Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R ×ˢ Set.Ioo (-(R ^ 2)) (R ^ 2) := by
  rw [symParabolicCyl]

@[simp]
theorem mem_symParabolicCyl_iff {N : ℕ} {R : ℝ} {z : EuclideanSpace ℝ (Fin N) × ℝ} :
    z ∈ symParabolicCyl (N := N) R ↔ ‖z.1‖ < R ∧ -(R ^ 2) < z.2 ∧ z.2 < R ^ 2 := by
  simp [symParabolicCyl, dist_zero_right]

end ExponentsAndCylinders

section Solutions

/-- Classical parabolic regularity `u ∈ C^{2,1}(Ω × I)` on an open space-time product `Ω × I`:
each time slice `x ↦ u x t` is `C²` on `Ω`, each spatial slice `t ↦ u x t` is `C¹` on `I`,
and `u`, `∇_x u`, `D²_x u`, and `∂_t u` are jointly continuous on `Ω × I`. -/
def IsClassicalC21On {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) (I : Set ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ) : Prop :=
  IsOpen Ω ∧ IsOpen I ∧
    (∀ t ∈ I, ContDiffOn ℝ 2 (fun x ↦ u x t) Ω) ∧
    (∀ x ∈ Ω, ContDiffOn ℝ 1 (u x) I) ∧
    ContinuousOn (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ u z.1 z.2) (Ω ×ˢ I) ∧
    ContinuousOn (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ gradient (fun y ↦ u y z.2) z.1)
      (Ω ×ˢ I) ∧
    ContinuousOn
      (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ fderiv ℝ (fun y ↦ fderiv ℝ (fun w ↦ u w z.2) y) z.1)
      (Ω ×ˢ I) ∧
    ContinuousOn (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ deriv (u z.1) z.2) (Ω ×ˢ I)

theorem isClassicalC21On_def {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} :
    IsClassicalC21On Ω I u ↔
      IsOpen Ω ∧ IsOpen I ∧
        (∀ t ∈ I, ContDiffOn ℝ 2 (fun x ↦ u x t) Ω) ∧
        (∀ x ∈ Ω, ContDiffOn ℝ 1 (u x) I) ∧
        ContinuousOn (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ u z.1 z.2) (Ω ×ˢ I) ∧
        ContinuousOn (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ gradient (fun y ↦ u y z.2) z.1)
          (Ω ×ˢ I) ∧
        ContinuousOn
          (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦
            fderiv ℝ (fun y ↦ fderiv ℝ (fun w ↦ u w z.2) y) z.1)
          (Ω ×ˢ I) ∧
        ContinuousOn (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ deriv (u z.1) z.2) (Ω ×ˢ I) := by
  rw [IsClassicalC21On]

theorem IsClassicalC21On.mono {N : ℕ} {Ω Ω' : Set (EuclideanSpace ℝ (Fin N))} {I I' : Set ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} (hu : IsClassicalC21On Ω I u)
    (hΩ' : IsOpen Ω') (hI' : IsOpen I') (hΩsub : Ω' ⊆ Ω) (hIsub : I' ⊆ I) :
    IsClassicalC21On Ω' I' u := by
  refine ⟨hΩ', hI', fun t ht ↦ (hu.2.2.1 t (hIsub ht)).mono hΩsub,
    fun x hx ↦ (hu.2.2.2.1 x (hΩsub hx)).mono hIsub, ?_, ?_, ?_, ?_⟩
  all_goals exact (by
    first
    | exact hu.2.2.2.2.1.mono (prod_mono hΩsub hIsub)
    | exact hu.2.2.2.2.2.1.mono (prod_mono hΩsub hIsub)
    | exact hu.2.2.2.2.2.2.1.mono (prod_mono hΩsub hIsub)
    | exact hu.2.2.2.2.2.2.2.mono (prod_mono hΩsub hIsub))

/-- A nonnegative classical `C^{2,1}(Ω × I)` solution of `u_t - Δ u = u^p + M |∇ u|^q`. -/
def IsClassicalSemilinearGradientSolOn {N : ℕ} (p q M : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin N))) (I : Set ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ) : Prop :=
  IsClassicalC21On Ω I u ∧
    (∀ x ∈ Ω, ∀ t ∈ I, 0 ≤ u x t) ∧
    (∀ x ∈ Ω, ∀ t ∈ I,
      deriv (u x) t - Δ (fun y ↦ u y t) x =
        u x t ^ p + M * ‖gradient (fun y ↦ u y t) x‖ ^ q)

theorem isClassicalSemilinearGradientSolOn_iff {N : ℕ} {p q M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} :
    IsClassicalSemilinearGradientSolOn p q M Ω I u ↔
      IsClassicalC21On Ω I u ∧
        (∀ x ∈ Ω, ∀ t ∈ I, 0 ≤ u x t) ∧
        (∀ x ∈ Ω, ∀ t ∈ I,
          deriv (u x) t - Δ (fun y ↦ u y t) x =
            u x t ^ p + M * ‖gradient (fun y ↦ u y t) x‖ ^ q) := by
  rw [IsClassicalSemilinearGradientSolOn]

theorem IsClassicalSemilinearGradientSolOn.mono {N : ℕ} {p q M : ℝ}
    {Ω Ω' : Set (EuclideanSpace ℝ (Fin N))} {I I' : Set ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hu : IsClassicalSemilinearGradientSolOn p q M Ω I u)
    (hΩ' : IsOpen Ω') (hI' : IsOpen I') (hΩsub : Ω' ⊆ Ω) (hIsub : I' ⊆ I) :
    IsClassicalSemilinearGradientSolOn p q M Ω' I' u :=
  ⟨hu.1.mono hΩ' hI' hΩsub hIsub,
    fun x hx t ht ↦ hu.2.1 x (hΩsub hx) t (hIsub ht),
    fun x hx t ht ↦ hu.2.2 x (hΩsub hx) t (hIsub ht)⟩

/-- A nonnegative classical `C^{2,1}(Ω × I)` solution of the general equation
`u_t - Δ u = f(u) + M |∇ u|^{2p/(p+1)}`. -/
def IsClassicalGeneralGradientSolOn {N : ℕ} (p M : ℝ) (f : ℝ → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin N))) (I : Set ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ) : Prop :=
  IsClassicalC21On Ω I u ∧
    (∀ x ∈ Ω, ∀ t ∈ I, 0 ≤ u x t) ∧
    (∀ x ∈ Ω, ∀ t ∈ I,
      deriv (u x) t - Δ (fun y ↦ u y t) x =
        f (u x t) + M * ‖gradient (fun y ↦ u y t) x‖ ^ (2 * p / (p + 1)))

theorem isClassicalGeneralGradientSolOn_iff {N : ℕ} {p M : ℝ} {f : ℝ → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} :
    IsClassicalGeneralGradientSolOn p M f Ω I u ↔
      IsClassicalC21On Ω I u ∧
        (∀ x ∈ Ω, ∀ t ∈ I, 0 ≤ u x t) ∧
        (∀ x ∈ Ω, ∀ t ∈ I,
          deriv (u x) t - Δ (fun y ↦ u y t) x =
            f (u x t) + M * ‖gradient (fun y ↦ u y t) x‖ ^ (2 * p / (p + 1))) := by
  rw [IsClassicalGeneralGradientSolOn]

theorem IsClassicalGeneralGradientSolOn.mono {N : ℕ} {p M : ℝ} {f : ℝ → ℝ}
    {Ω Ω' : Set (EuclideanSpace ℝ (Fin N))} {I I' : Set ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hu : IsClassicalGeneralGradientSolOn p M f Ω I u)
    (hΩ' : IsOpen Ω') (hI' : IsOpen I') (hΩsub : Ω' ⊆ Ω) (hIsub : I' ⊆ I) :
    IsClassicalGeneralGradientSolOn p M f Ω' I' u :=
  ⟨hu.1.mono hΩ' hI' hΩsub hIsub,
    fun x hx t ht ↦ hu.2.1 x (hΩsub hx) t (hIsub ht),
    fun x hx t ht ↦ hu.2.2 x (hΩsub hx) t (hIsub ht)⟩

section AffineTransforms

private lemma fderiv_comp_affine_val {N : ℕ} (g : EuclideanSpace ℝ (Fin N) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N)) (a : ℝ) (ha : a ≠ 0)
    (y : EuclideanSpace ℝ (Fin N)) :
    fderiv ℝ (fun z ↦ g (x₀ + a • z)) y = a • fderiv ℝ g (x₀ + a • y) := by
  have haff : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin N) ↦ x₀ + a • w)
      (a • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))) y :=
    ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul a).const_add x₀
  by_cases hg : DifferentiableAt ℝ g (x₀ + a • y)
  · have hd : HasFDerivAt (fun z ↦ g (x₀ + a • z))
        ((fderiv ℝ g (x₀ + a • y)).comp
          (a • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)))) y :=
      hg.hasFDerivAt.comp y haff
    rw [hd.fderiv]
    ext v
    simp
  · have hng : ¬ DifferentiableAt ℝ (fun z ↦ g (x₀ + a • z)) y := by
      intro h
      have hinv_diff : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin N) ↦ a⁻¹ • (z - x₀))
          (x₀ + a • y) :=
        ((differentiableAt_id (𝕜 := ℝ)).sub_const x₀).const_smul a⁻¹
      have harg : a⁻¹ • (x₀ + a • y - x₀) = y := by simp [smul_smul, inv_mul_cancel₀ ha]
      have hcomp2 : DifferentiableAt ℝ
          ((fun w ↦ g (x₀ + a • w)) ∘ (fun z ↦ a⁻¹ • (z - x₀))) (x₀ + a • y) := by
        have h' : DifferentiableAt ℝ (fun w ↦ g (x₀ + a • w)) (a⁻¹ • (x₀ + a • y - x₀)) := by
          rwa [harg]
        exact h'.comp (x₀ + a • y) hinv_diff
      have hinv : g = (fun w ↦ g (x₀ + a • w)) ∘ (fun z ↦ a⁻¹ • (z - x₀)) := by
        ext z; simp [Function.comp_apply, smul_smul, mul_inv_cancel₀ ha]
      exact hg (hinv ▸ hcomp2)
    rw [fderiv_zero_of_not_differentiableAt hng, fderiv_zero_of_not_differentiableAt hg, smul_zero]

private lemma gradient_comp_affine {N : ℕ} (g : EuclideanSpace ℝ (Fin N) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N)) (a : ℝ) (ha : a ≠ 0) (c : ℝ)
    (y : EuclideanSpace ℝ (Fin N)) :
    gradient (fun z ↦ c * g (x₀ + a • z)) y =
      (c * a) • gradient g (x₀ + a • y) := by
  have hcomp : fderiv ℝ (fun z ↦ g (x₀ + a • z)) y = a • fderiv ℝ g (x₀ + a • y) :=
    fderiv_comp_affine_val g x₀ a ha y
  have hmul : fderiv ℝ (fun z ↦ c * g (x₀ + a • z)) y = (c * a) • fderiv ℝ g (x₀ + a • y) := by
    by_cases hc : c = 0
    · simp [hc]
    · by_cases hg : DifferentiableAt ℝ (fun z ↦ g (x₀ + a • z)) y
      · have hd : HasFDerivAt (fun z ↦ c * g (x₀ + a • z))
            (c • fderiv ℝ (fun z ↦ g (x₀ + a • z)) y) y :=
          hg.hasFDerivAt.const_mul c
        rw [hd.fderiv, hcomp, smul_smul]
      · have hng : ¬ DifferentiableAt ℝ (fun z ↦ c * g (x₀ + a • z)) y := by
          intro h
          have h1 := h.const_mul c⁻¹
          have hinv : (fun z ↦ g (x₀ + a • z)) = fun z ↦ c⁻¹ * (c * g (x₀ + a • z)) := by
            ext z; rw [inv_mul_cancel_left₀ hc]
          exact hg (hinv ▸ h1)
        have hg' : ¬ DifferentiableAt ℝ g (x₀ + a • y) := by
          intro h
          have haff : DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin N) ↦ x₀ + a • w) y :=
            ((differentiableAt_id (𝕜 := ℝ)).const_smul a).const_add x₀
          exact hg (h.comp y haff)
        rw [fderiv_zero_of_not_differentiableAt hng, fderiv_zero_of_not_differentiableAt hg',
          smul_zero]
  rw [gradient, hmul, map_smul, ← gradient]

private lemma fderiv2_comp_affine {N : ℕ} (g : EuclideanSpace ℝ (Fin N) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N)) (a : ℝ) (ha : a ≠ 0) (c : ℝ)
    (y : EuclideanSpace ℝ (Fin N)) :
    fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ c * g (x₀ + a • w)) z) y =
      (c * a ^ 2) • fderiv ℝ (fun z ↦ fderiv ℝ g z) (x₀ + a • y) := by
  have h1 : ∀ z, fderiv ℝ (fun w ↦ g (x₀ + a • w)) z = a • fderiv ℝ g (x₀ + a • z) :=
    fun z ↦ fderiv_comp_affine_val g x₀ a ha z
  have h2 : (fun z ↦ fderiv ℝ (fun w ↦ c * g (x₀ + a • w)) z) =
      fun z ↦ (c * a) • fderiv ℝ g (x₀ + a • z) := by
    ext z v
    by_cases hc : c = 0
    · simp [hc]
    · by_cases hg : DifferentiableAt ℝ (fun w ↦ g (x₀ + a • w)) z
      · have hd : HasFDerivAt (fun w ↦ c * g (x₀ + a • w))
            (c • fderiv ℝ (fun w ↦ g (x₀ + a • w)) z) z :=
          hg.hasFDerivAt.const_mul c
        rw [hd.fderiv, h1 z, smul_smul]
      · have hng : ¬ DifferentiableAt ℝ (fun w ↦ c * g (x₀ + a • w)) z := by
          intro h
          have hinv : (fun w ↦ g (x₀ + a • w)) = fun w ↦ c⁻¹ * (c * g (x₀ + a • w)) := by
            ext w; rw [inv_mul_cancel_left₀ hc]
          exact hg (hinv ▸ h.const_mul c⁻¹)
        have hg' : ¬ DifferentiableAt ℝ g (x₀ + a • z) := by
          intro h
          have haff : DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin N) ↦ x₀ + a • w) z :=
            ((differentiableAt_id (𝕜 := ℝ)).const_smul a).const_add x₀
          exact hg (h.comp z haff)
        simp [fderiv_zero_of_not_differentiableAt hng, fderiv_zero_of_not_differentiableAt hg']
  rw [h2]
  by_cases hc : c = 0
  · simp [hc]
  · have hca : c * a ≠ 0 := mul_ne_zero hc ha
    have haff : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin N) ↦ x₀ + a • w)
        (a • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))) y :=
      ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul a).const_add x₀
    have hd2 : DifferentiableAt ℝ (fun z ↦ fderiv ℝ g (x₀ + a • z)) y ↔
        DifferentiableAt ℝ (fderiv ℝ g) (x₀ + a • y) := by
      constructor
      · intro h
        have hinv_diff : DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin N) ↦ a⁻¹ • (w - x₀))
            (x₀ + a • y) :=
          ((differentiableAt_id (𝕜 := ℝ)).sub_const x₀).const_smul a⁻¹
        have harg : a⁻¹ • (x₀ + a • y - x₀) = y := by simp [smul_smul, inv_mul_cancel₀ ha]
        have hcomp2 : DifferentiableAt ℝ
            ((fun u ↦ fderiv ℝ g (x₀ + a • u)) ∘ (fun w ↦ a⁻¹ • (w - x₀))) (x₀ + a • y) := by
          have h' : DifferentiableAt ℝ (fun u ↦ fderiv ℝ g (x₀ + a • u))
              (a⁻¹ • (x₀ + a • y - x₀)) := by
            rwa [harg]
          exact h'.comp (x₀ + a • y) hinv_diff
        have hinv : fderiv ℝ g =
            (fun u ↦ fderiv ℝ g (x₀ + a • u)) ∘ (fun w ↦ a⁻¹ • (w - x₀)) := by
          ext w v; simp [Function.comp_apply, smul_smul, mul_inv_cancel₀ ha]
        exact hinv ▸ hcomp2
      · intro h
        exact h.comp y haff.differentiableAt
    by_cases hfg : DifferentiableAt ℝ (fderiv ℝ g) (x₀ + a • y)
    · have hcomp : HasFDerivAt (fun z ↦ fderiv ℝ g (x₀ + a • z))
          ((fderiv ℝ (fun z ↦ fderiv ℝ g z) (x₀ + a • y)).comp
            (a • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)))) y :=
        hfg.hasFDerivAt.comp y haff
      have hd : HasFDerivAt (fun z ↦ (c * a) • fderiv ℝ g (x₀ + a • z))
          ((c * a) • ((fderiv ℝ (fun z ↦ fderiv ℝ g z) (x₀ + a • y)).comp
            (a • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))))) y :=
        hcomp.const_smul (c * a)
      rw [hd.fderiv]
      ext v w
      simp [smul_eq_mul]
      ring
    · have hfg' : ¬ DifferentiableAt ℝ (fun z ↦ fderiv ℝ g (x₀ + a • z)) y := fun h ↦ hfg (hd2.mp h)
      have hng : ¬ DifferentiableAt ℝ (fun z ↦ (c * a) • fderiv ℝ g (x₀ + a • z)) y := by
        intro h
        have hinv : (fun z ↦ fderiv ℝ g (x₀ + a • z)) =
            fun z ↦ (c * a)⁻¹ • ((c * a) • fderiv ℝ g (x₀ + a • z)) := by
          ext z; rw [inv_smul_smul₀ hca]
        exact hfg' (hinv ▸ h.const_smul (c * a)⁻¹)
      rw [fderiv_zero_of_not_differentiableAt hng, fderiv_zero_of_not_differentiableAt hfg,
        smul_zero]

private lemma laplacian_comp_affine {N : ℕ} (g : EuclideanSpace ℝ (Fin N) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N)) (a : ℝ) (ha : a ≠ 0) (c : ℝ)
    (y : EuclideanSpace ℝ (Fin N)) :
    Δ (fun z ↦ c * g (x₀ + a • z)) y = (c * a ^ 2) * Δ g (x₀ + a • y) := by
  rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL,
    fderiv2_comp_affine g x₀ a ha c y, map_smul, smul_eq_mul]

private lemma deriv_comp_affine {g : ℝ → ℝ} (t₀ b : ℝ) (hb : b ≠ 0) (c s : ℝ) :
    deriv (fun τ ↦ c * g (t₀ + b * τ)) s = (c * b) * deriv g (t₀ + b * s) := by
  have h1 : deriv (fun τ ↦ g (t₀ + b * τ)) s = b * deriv g (t₀ + b * s) := by
    have haff : HasDerivAt (fun τ : ℝ ↦ t₀ + b * τ) b s := by
      simpa using ((hasDerivAt_id s).const_mul b).const_add t₀
    by_cases hg : DifferentiableAt ℝ g (t₀ + b * s)
    · have hd : HasDerivAt (fun τ ↦ g (t₀ + b * τ)) (deriv g (t₀ + b * s) * b) s :=
        hg.hasDerivAt.comp s haff
      simpa [mul_comm] using hd.deriv
    · have hng : ¬ DifferentiableAt ℝ (fun τ ↦ g (t₀ + b * τ)) s := by
        intro h
        have hinv_diff : DifferentiableAt ℝ (fun τ : ℝ ↦ b⁻¹ * (τ - t₀)) (t₀ + b * s) :=
          ((differentiableAt_id (𝕜 := ℝ)).sub_const t₀).const_mul b⁻¹
        have harg : b⁻¹ * (t₀ + b * s - t₀) = s := by field_simp [hb]; ring
        have hcomp2 : DifferentiableAt ℝ
            ((fun u ↦ g (t₀ + b * u)) ∘ (fun τ ↦ b⁻¹ * (τ - t₀))) (t₀ + b * s) := by
          have h' : DifferentiableAt ℝ (fun u ↦ g (t₀ + b * u)) (b⁻¹ * (t₀ + b * s - t₀)) := by
            rwa [harg]
          exact h'.comp (t₀ + b * s) hinv_diff
        have hinv : g = (fun u ↦ g (t₀ + b * u)) ∘ (fun τ ↦ b⁻¹ * (τ - t₀)) := by
          ext τ; simp [Function.comp_apply, mul_inv_cancel_left₀ hb, add_sub_cancel]
        exact hg (hinv ▸ hcomp2)
      rw [deriv_zero_of_not_differentiableAt hng, deriv_zero_of_not_differentiableAt hg, mul_zero]
  rw [deriv_const_mul_field, h1, mul_assoc]

end AffineTransforms

/-- Parabolic shift/scaling invariance of `IsClassicalC21On` for
`ũ(y, s) = c * u(x₀ + a y, t₀ + b s)` with `a ≠ 0` and `b ≠ 0`. -/
theorem IsClassicalC21On.comp_affine {N : ℕ} {Ω Ω' : Set (EuclideanSpace ℝ (Fin N))} {I I' : Set ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} (hu : IsClassicalC21On Ω I u)
    (hΩ' : IsOpen Ω') (hI' : IsOpen I')
    (x₀ : EuclideanSpace ℝ (Fin N)) {a : ℝ} (ha : a ≠ 0)
    (t₀ : ℝ) {b : ℝ} (hb : b ≠ 0) (c : ℝ)
    (hmapΩ : ∀ y ∈ Ω', x₀ + a • y ∈ Ω) (hmapI : ∀ s ∈ I', t₀ + b * s ∈ I) :
    IsClassicalC21On Ω' I' (fun y s ↦ c * u (x₀ + a • y) (t₀ + b * s)) := by
  have hxmap : Continuous (fun y : EuclideanSpace ℝ (Fin N) ↦ x₀ + a • y) :=
    continuous_const.add (continuous_id.const_smul a)
  have htmap : Continuous (fun s : ℝ ↦ t₀ + b * s) :=
    continuous_const.add (continuous_const.mul continuous_id)
  have hzmap : Continuous (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ (x₀ + a • z.1, t₀ + b * z.2)) :=
    (hxmap.comp continuous_fst).prodMk (htmap.comp continuous_snd)
  have hmaps : MapsTo (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ (x₀ + a • z.1, t₀ + b * z.2))
      (Ω' ×ˢ I') (Ω ×ˢ I) := fun z hz ↦ ⟨hmapΩ z.1 hz.1, hmapI z.2 hz.2⟩
  refine ⟨hΩ', hI', fun s hs ↦ ?_, fun y hy ↦ ?_, ?_, ?_, ?_, ?_⟩
  · exact contDiffOn_const.mul
      ((hu.2.2.1 _ (hmapI s hs)).comp (contDiff_const.add (contDiff_id.const_smul a)).contDiffOn
        fun y hy ↦ hmapΩ y hy)
  · exact contDiffOn_const.mul
      ((hu.2.2.2.1 _ (hmapΩ y hy)).comp
        (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn
        fun s hs ↦ hmapI s hs)
  · exact continuousOn_const.mul (hu.2.2.2.2.1.comp hzmap.continuousOn hmaps)
  · refine ((continuousOn_const : ContinuousOn (fun _ ↦ c * a) _).smul
        (hu.2.2.2.2.2.1.comp hzmap.continuousOn hmaps)).congr ?_
    intro z _
    exact gradient_comp_affine (fun w ↦ u w (t₀ + b * z.2)) x₀ a ha c z.1
  · refine ((continuousOn_const : ContinuousOn (fun _ ↦ c * a ^ 2) _).smul
        (hu.2.2.2.2.2.2.1.comp hzmap.continuousOn hmaps)).congr ?_
    intro z _
    exact fderiv2_comp_affine (fun w ↦ u w (t₀ + b * z.2)) x₀ a ha c z.1
  · refine ((continuousOn_const : ContinuousOn (fun _ ↦ c * b) _).mul
        (hu.2.2.2.2.2.2.2.comp hzmap.continuousOn hmaps)).congr ?_
    intro z _
    exact deriv_comp_affine t₀ b hb c z.2

/-- Space-time translation of a solution of `\eqref{eq1}` remains a solution of `\eqref{eq1}`. -/
theorem IsClassicalSemilinearGradientSolOn.translate {N : ℕ} {p q M : ℝ}
    {Ω Ω' : Set (EuclideanSpace ℝ (Fin N))} {I I' : Set ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hu : IsClassicalSemilinearGradientSolOn p q M Ω I u)
    (hΩ' : IsOpen Ω') (hI' : IsOpen I')
    (x₀ : EuclideanSpace ℝ (Fin N)) (t₀ : ℝ)
    (hmapΩ : ∀ y ∈ Ω', x₀ + y ∈ Ω) (hmapI : ∀ s ∈ I', t₀ + s ∈ I) :
    IsClassicalSemilinearGradientSolOn p q M Ω' I' (fun y s ↦ u (x₀ + y) (t₀ + s)) := by
  have hc21_raw := hu.1.comp_affine hΩ' hI' x₀ one_ne_zero t₀ one_ne_zero 1
    (fun y hy ↦ by simpa using hmapΩ y hy) (fun s hs ↦ by simpa using hmapI s hs)
  have heq : (fun y s ↦ (1 : ℝ) * u (x₀ + (1 : ℝ) • y) (t₀ + (1 : ℝ) * s)) =
      fun y s ↦ u (x₀ + y) (t₀ + s) := by
    ext y s; simp
  have hc21 : IsClassicalC21On Ω' I' (fun y s ↦ u (x₀ + y) (t₀ + s)) := heq ▸ hc21_raw
  refine ⟨hc21, fun y hy s hs ↦ hu.2.1 _ (hmapΩ y hy) _ (hmapI s hs), fun y hy s hs ↦ ?_⟩
  have hdt := deriv_comp_affine (g := u (x₀ + y)) t₀ 1 one_ne_zero 1 s
  have hlap := laplacian_comp_affine (fun w ↦ u w (t₀ + s)) x₀ 1 one_ne_zero 1 y
  have hgrad := gradient_comp_affine (fun w ↦ u w (t₀ + s)) x₀ 1 one_ne_zero 1 y
  simp only [one_mul, one_smul, one_pow] at hdt hlap hgrad
  rw [hdt, hlap, hgrad]
  exact hu.2.2 (x₀ + y) (hmapΩ y hy) (t₀ + s) (hmapI s hs)

/-- Scaling invariance of `\eqref{eq1}` in the critical case `q = 2p / (p + 1)`:
if `u` solves `\eqref{eq1}` on `Ω × I`, then `u_R(y, s) = R^{2/(p-1)} u(x₀ + R y, t₀ + R² s)`
solves `\eqref{eq1}` with the same `(p, q, M)`. -/
theorem IsClassicalSemilinearGradientSolOn.rescale_critical {N : ℕ} {p M : ℝ}
    (hp : 1 < p) {Ω Ω' : Set (EuclideanSpace ℝ (Fin N))} {I I' : Set ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hu : IsClassicalSemilinearGradientSolOn p (2 * p / (p + 1)) M Ω I u)
    (hΩ' : IsOpen Ω') (hI' : IsOpen I')
    (x₀ : EuclideanSpace ℝ (Fin N)) (t₀ : ℝ) {R : ℝ} (hR : 0 < R)
    (hmapΩ : ∀ y ∈ Ω', x₀ + R • y ∈ Ω) (hmapI : ∀ s ∈ I', t₀ + R ^ 2 * s ∈ I) :
    IsClassicalSemilinearGradientSolOn p (2 * p / (p + 1)) M Ω' I'
      (fun y s ↦ R ^ (2 / (p - 1)) * u (x₀ + R • y) (t₀ + R ^ 2 * s)) := by
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
  have hp1p : p + 1 ≠ 0 := by linarith
  have hc21 := hu.1.comp_affine hΩ' hI' x₀ hR.ne' t₀ (pow_pos hR 2).ne' (R ^ (2 / (p - 1)))
    hmapΩ hmapI
  refine ⟨hc21, fun y hy s hs ↦ ?_, fun y hy s hs ↦ ?_⟩
  · exact mul_nonneg (Real.rpow_nonneg hR.le _) (hu.2.1 _ (hmapΩ y hy) _ (hmapI s hs))
  · have hdt := deriv_comp_affine (g := u (x₀ + R • y)) t₀ (R ^ 2) (pow_pos hR 2).ne'
      (R ^ (2 / (p - 1))) s
    have hlap := laplacian_comp_affine (fun w ↦ u w (t₀ + R ^ 2 * s)) x₀ R hR.ne'
      (R ^ (2 / (p - 1))) y
    have hgrad := gradient_comp_affine (fun w ↦ u w (t₀ + R ^ 2 * s)) x₀ R hR.ne'
      (R ^ (2 / (p - 1))) y
    have hu_nn : 0 ≤ u (x₀ + R • y) (t₀ + R ^ 2 * s) := hu.2.1 _ (hmapΩ y hy) _ (hmapI s hs)
    have hcoeff : R ^ (2 / (p - 1)) * R ^ 2 = R ^ (2 * p / (p - 1)) := by
      rw [← Real.rpow_natCast R 2, ← Real.rpow_add hR]
      congr 1
      field_simp [hp1]
      ring
    have hp_pow : (R ^ (2 / (p - 1)) * u (x₀ + R • y) (t₀ + R ^ 2 * s)) ^ p =
        R ^ (2 * p / (p - 1)) * u (x₀ + R • y) (t₀ + R ^ 2 * s) ^ p := by
      rw [Real.mul_rpow (Real.rpow_nonneg hR.le _) hu_nn, ← Real.rpow_mul hR.le]
      congr 2
      ring
    have hq_pow : ‖(R ^ (2 / (p - 1)) * R) • gradient (fun w ↦ u w (t₀ + R ^ 2 * s)) (x₀ + R • y)‖ ^
          (2 * p / (p + 1)) =
        R ^ (2 * p / (p - 1)) *
          ‖gradient (fun w ↦ u w (t₀ + R ^ 2 * s)) (x₀ + R • y)‖ ^ (2 * p / (p + 1)) := by
      have hpos : 0 ≤ R ^ (2 / (p - 1)) * R := mul_nonneg (Real.rpow_nonneg hR.le _) hR.le
      rw [norm_smul, Real.norm_of_nonneg hpos,
        Real.mul_rpow hpos (norm_nonneg _)]
      congr 1
      have h1 : R ^ (2 / (p - 1)) * R = R ^ ((p + 1) / (p - 1)) := by
        nth_rw 2 [← Real.rpow_one R]
        rw [← Real.rpow_add hR]
        congr 1
        field_simp [hp1]
        ring
      rw [h1, ← Real.rpow_mul hR.le]
      congr 1
      field_simp [hp1, hp1p]
    rw [hdt, hlap, hgrad, hcoeff, hp_pow, hq_pow, ← mul_sub, ← mul_assoc, mul_comm M, mul_assoc,
      ← mul_add, hu.2.2 _ (hmapΩ y hy) _ (hmapI s hs)]

end Solutions

section Cutoff

private def posPartPow (m : ℕ) (t : ℝ) : ℝ :=
  if 0 ≤ t then t ^ m else 0

private lemma posPartPow_of_nonneg {m : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    posPartPow m t = t ^ m := by
  simp [posPartPow, ht]

private lemma posPartPow_of_nonpos {m : ℕ} (hm : m ≠ 0) {t : ℝ} (ht : t ≤ 0) :
    posPartPow m t = 0 := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · simp [posPartPow, zero_pow hm]
  · simp [posPartPow, hlt.not_ge]

private lemma continuous_posPartPow {m : ℕ} (hm : m ≠ 0) : Continuous (posPartPow m) := by
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · exact continuousAt_const.congr (eventually_of_mem (Iio_mem_nhds hlt) fun s hs ↦
      (posPartPow_of_nonpos hm (le_of_lt hs)).symm)
  · have hzero : posPartPow m 0 = 0 := posPartPow_of_nonpos hm le_rfl
    have hlim : Tendsto (fun s : ℝ ↦ s ^ m) (𝓝 0) (𝓝 0) := by
      simpa [zero_pow hm] using ((continuous_pow m : Continuous (fun s : ℝ ↦ s ^ m)).tendsto 0)
    rw [ContinuousAt, hzero, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun s ↦ ?_)
      (by simpa using hlim.norm)
    by_cases hs : 0 ≤ s
    · simp [posPartPow, hs]
    · simp [posPartPow, hs]
  · exact (continuous_pow m).continuousAt.congr (eventually_of_mem (Ioi_mem_nhds hgt) fun s hs ↦
      (posPartPow_of_nonneg (le_of_lt hs)).symm)

private lemma hasDerivAt_posPartPow {m : ℕ} (hm : 2 ≤ m) (t : ℝ) :
    HasDerivAt (posPartPow m) ((m : ℝ) * posPartPow (m - 1) t) t := by
  have hm0 : m ≠ 0 := by omega
  have hm1 : m - 1 ≠ 0 := by omega
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · have hev : posPartPow m =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      eventually_of_mem (Iio_mem_nhds hlt) fun s hs ↦ posPartPow_of_nonpos hm0 (le_of_lt hs)
    rw [posPartPow_of_nonpos hm1 (le_of_lt hlt), mul_zero]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [posPartPow_of_nonpos hm1 le_rfl, mul_zero, hasDerivAt_iff_tendsto]
    have hlim : Tendsto (fun s : ℝ ↦ ‖s‖ ^ (m - 1)) (𝓝 0) (𝓝 0) := by
      simpa [zero_pow hm1] using ((continuous_norm (E := ℝ)).tendsto 0).pow (m - 1)
    refine squeeze_zero' (.of_forall fun _ ↦ by positivity) (.of_forall fun s ↦ ?_) hlim
    simp only [posPartPow_of_nonpos hm0 le_rfl, sub_zero, smul_eq_mul, mul_zero]
    by_cases hs : s ≤ 0
    · rw [posPartPow_of_nonpos hm0 hs, norm_zero, mul_zero]
      exact pow_nonneg (norm_nonneg s) (m - 1)
    · have hpos : 0 < s := lt_of_not_ge hs
      rw [posPartPow_of_nonneg hpos.le, Real.norm_of_nonneg (pow_nonneg hpos.le m),
        Real.norm_of_nonneg hpos.le]
      have hm_eq : m = (m - 1) + 1 := by omega
      nth_rw 1 [hm_eq]
      rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
  · have hev : posPartPow m =ᶠ[𝓝 t] fun s ↦ s ^ m :=
      eventually_of_mem (Ioi_mem_nhds hgt) fun s hs ↦ posPartPow_of_nonneg (le_of_lt hs)
    rw [posPartPow_of_nonneg (le_of_lt hgt)]
    exact (hasDerivAt_pow m t).congr_of_eventuallyEq hev

private lemma contDiff_posPartPow_two {m : ℕ} (hm : 3 ≤ m) :
    ContDiff ℝ 2 (posPartPow m) := by
  have hd1 : ∀ t, HasDerivAt (posPartPow m) ((m : ℝ) * posPartPow (m - 1) t) t :=
    fun t ↦ hasDerivAt_posPartPow (by omega) t
  have hd2 : ∀ t, HasDerivAt (fun s ↦ (m : ℝ) * posPartPow (m - 1) s)
      ((m : ℝ) * ((m - 1 : ℕ) * posPartPow (m - 2) t)) t := by
    intro t
    have h := (hasDerivAt_posPartPow (m := m - 1) (by omega) t).const_mul (m : ℝ)
    simpa [Nat.sub_sub] using h
  have hder1 : deriv (posPartPow m) = fun t ↦ (m : ℝ) * posPartPow (m - 1) t :=
    funext fun t ↦ (hd1 t).deriv
  have hder2 : deriv (deriv (posPartPow m)) =
      fun t ↦ (m : ℝ) * ((m - 1 : ℕ) * posPartPow (m - 2) t) := by
    rw [hder1]
    exact funext fun t ↦ (hd2 t).deriv
  rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (hd1 t).differentiableAt, fun h ↦ absurd h (by simp), ?_⟩
  rw [contDiff_one_iff_deriv, hder2]
  refine ⟨?_, continuous_const.mul (continuous_const.mul (continuous_posPartPow (by omega)))⟩
  rw [hder1]
  exact fun t ↦ (hd2 t).differentiableAt

private lemma exists_bernstein_1d_cutoff {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ (C₀ : ℝ) (h h1 h2 : ℝ → ℝ),
      0 < C₀ ∧
      ContDiff ℝ 2 h ∧
      (∀ r, 0 ≤ h r ∧ h r ≤ 1) ∧
      (∀ r ≤ 0, h r = 1) ∧
      (∀ r, 1 ≤ r → h r = 0) ∧
      (∀ r < 1, 0 < h r) ∧
      (∀ r, HasDerivAt h (h1 r) r) ∧
      (∀ r, HasDerivAt h1 (h2 r) r) ∧
      (∀ r < 1, |h1 r| ≤ C₀ * h r ^ α) ∧
      (∀ r < 1, |h2 r| ≤ C₀ * h r ^ α) ∧
      (∀ r < 1, (h r)⁻¹ * h1 r ^ 2 ≤ C₀ * h r ^ α) := by
  let k : ℕ := max 3 (Nat.ceil (2 / (1 - α)))
  have hk3 : 3 ≤ k := le_max_left _ _
  have hk0 : k ≠ 0 := by omega
  have hk_real : 2 / (1 - α) ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 3 (Nat.ceil (2 / (1 - α))))
  have hk_alpha : α ≤ ((k - 2 : ℕ) : ℝ) / k := by
    have hkpos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk0
    have h1a : 0 < 1 - α := sub_pos.mpr hα1
    have hsub : (k : ℝ) - 2 = ((k - 2 : ℕ) : ℝ) := by
      have : 2 ≤ k := by omega
      simp [Nat.cast_sub this]
    rw [le_div_iff₀ hkpos, ← hsub]
    have hmul : 2 ≤ (k : ℝ) * (1 - α) := (div_le_iff₀ h1a).mp hk_real
    linarith
  have hk_alpha1 : α ≤ ((k - 1 : ℕ) : ℝ) / k :=
    hk_alpha.trans (div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le_sub_left (by omega) k)
      (by positivity))
  let h : ℝ → ℝ := fun r ↦ posPartPow k (1 - posPartPow 3 r)
  have hh_cd : ContDiff ℝ 2 h :=
    (contDiff_posPartPow_two hk3).comp (contDiff_const.sub (contDiff_posPartPow_two le_rfl))
  let h1 : ℝ → ℝ := fun r ↦
    -(3 * (k : ℝ)) * posPartPow 2 r * posPartPow (k - 1) (1 - posPartPow 3 r)
  let h2 : ℝ → ℝ := fun r ↦
    -(6 * (k : ℝ)) * posPartPow 1 r * posPartPow (k - 1) (1 - posPartPow 3 r) +
      9 * (k : ℝ) * ((k - 1 : ℕ) : ℝ) * posPartPow 2 r ^ 2 *
        posPartPow (k - 2) (1 - posPartPow 3 r)
  let C₀ : ℝ := max (9 * (k : ℝ) ^ 2 + 6 * (k : ℝ) + 9 * (k : ℝ) * ((k - 1 : ℕ) : ℝ)) 1
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨C₀, h, h1, h2, hC₀_pos, hh_cd, fun r ↦ ?_, fun r hr ↦ ?_, fun r hr ↦ ?_,
    fun r hr ↦ ?_, fun r ↦ ?_, fun r ↦ ?_, fun r hr ↦ ?_, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · have h3 : 0 ≤ posPartPow 3 r := by
      by_cases hr : 0 ≤ r
      · rw [posPartPow_of_nonneg hr]; exact pow_nonneg hr 3
      · rw [posPartPow_of_nonpos (by decide) (le_of_not_ge hr)]
    by_cases hsub : 0 ≤ 1 - posPartPow 3 r
    · have hle : 1 - posPartPow 3 r ≤ 1 := by linarith
      simp only [h, posPartPow_of_nonneg hsub]
      exact ⟨pow_nonneg hsub k, pow_le_one₀ hsub hle⟩
    · simp only [h, posPartPow_of_nonpos hk0 (le_of_not_ge hsub)]
      exact ⟨le_rfl, zero_le_one⟩
  · dsimp only [h]
    rw [posPartPow_of_nonpos (by decide) hr, sub_zero,
      posPartPow_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1), one_pow]
  · have h3 : 1 ≤ posPartPow 3 r := by
      rw [posPartPow_of_nonneg (zero_le_one.trans hr)]
      exact one_le_pow₀ hr
    exact posPartPow_of_nonpos hk0 (sub_nonpos.mpr h3)
  · by_cases hr0 : r ≤ 0
    · dsimp only [h]
      rw [posPartPow_of_nonpos (by decide) hr0, sub_zero,
        posPartPow_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1), one_pow]
      exact zero_lt_one
    · have hrp : 0 < r := lt_of_not_ge hr0
      have h3 : posPartPow 3 r = r ^ 3 := posPartPow_of_nonneg hrp.le
      have hsub : 0 < 1 - posPartPow 3 r := by
        rw [h3, sub_pos]
        exact pow_lt_one₀ hrp.le hr (by decide)
      simp only [h, posPartPow_of_nonneg hsub.le]
      exact pow_pos hsub k
  · have hg1 : HasDerivAt (fun s ↦ 1 - posPartPow 3 s) (-(3 * posPartPow 2 r)) r := by
      simpa using (hasDerivAt_posPartPow (m := 3) (by decide) r).const_sub (1 : ℝ)
    have hg2 := (hasDerivAt_posPartPow (m := k) (by omega) (1 - posPartPow 3 r)).comp r hg1
    refine hg2.congr_deriv ?_
    dsimp only [h1]
    ring
  · have hA : HasDerivAt (fun s ↦ -(3 * (k : ℝ)) * posPartPow 2 s)
        (-(3 * (k : ℝ)) * (2 * posPartPow 1 r)) r := by
      simpa using (hasDerivAt_posPartPow (m := 2) le_rfl r).const_mul (-(3 * (k : ℝ)))
    have hB1 : HasDerivAt (fun s ↦ 1 - posPartPow 3 s) (-(3 * posPartPow 2 r)) r := by
      simpa using (hasDerivAt_posPartPow (m := 3) (by decide) r).const_sub (1 : ℝ)
    have hB : HasDerivAt (fun s ↦ posPartPow (k - 1) (1 - posPartPow 3 s))
        (((k - 1 : ℕ) : ℝ) * posPartPow (k - 2) (1 - posPartPow 3 r) *
          -(3 * posPartPow 2 r)) r := by
      have hcomp := (hasDerivAt_posPartPow (m := k - 1) (by omega) (1 - posPartPow 3 r)).comp r hB1
      refine hcomp.congr_deriv ?_
      rw [Nat.sub_sub]
    refine (hA.fun_mul hB).congr_deriv ?_
    dsimp only [h2]
    ring
  · by_cases hr0 : r ≤ 0
    · have hzero : posPartPow 2 r = 0 := posPartPow_of_nonpos (by decide) hr0
      have hr_nn : 0 ≤ h r ^ α := Real.rpow_nonneg (by
        dsimp only [h]
        rw [posPartPow_of_nonpos (by decide) hr0, sub_zero,
          posPartPow_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1)]
        positivity) α
      dsimp only [h1]
      rw [hzero, mul_zero, zero_mul, abs_zero]
      exact mul_nonneg hC₀_pos.le hr_nn
    · have hrp : 0 < r := lt_of_not_ge hr0
      have h13 : 0 < 1 - r ^ 3 := sub_pos.mpr (pow_lt_one₀ hrp.le hr (by decide))
      have h13_le : 1 - r ^ 3 ≤ 1 := by nlinarith [pow_nonneg hrp.le 3]
      have hr3 : posPartPow 3 r = r ^ 3 := posPartPow_of_nonneg hrp.le
      have hr2 : posPartPow 2 r = r ^ 2 := posPartPow_of_nonneg hrp.le
      have hpow_h : h r = (1 - r ^ 3) ^ k := by simp [h, hr3, posPartPow_of_nonneg h13.le]
      have hpow_k1 : posPartPow (k - 1) (1 - posPartPow 3 r) = (1 - r ^ 3) ^ (k - 1) := by
        simp [hr3, posPartPow_of_nonneg h13.le]
      have hrpow_cmp : (1 - r ^ 3) ^ (k - 1) ≤ h r ^ α := by
        rw [hpow_h, ← Real.rpow_natCast (1 - r ^ 3) k, ← Real.rpow_mul h13.le,
          ← Real.rpow_natCast (1 - r ^ 3) (k - 1)]
        refine Real.rpow_le_rpow_of_exponent_ge h13 h13_le ?_
        have hkpos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk0
        have hk_mul : α * (k : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := (le_div_iff₀ hkpos).mp hk_alpha1
        linarith
      have h2r_le : r ^ 2 ≤ 1 := by nlinarith
      have hr_nn : 0 ≤ h r ^ α := Real.rpow_nonneg (by rw [hpow_h]; exact pow_nonneg h13.le k) α
      have hk_le : 3 * (k : ℝ) ≤ C₀ := by
        refine le_trans ?_ (le_max_left _ _)
        have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
        nlinarith
      dsimp only [h1]
      rw [hr2, hpow_k1, abs_mul, abs_mul, abs_neg,
        abs_of_pos (by positivity : (0 : ℝ) < 3 * k),
        abs_of_nonneg (pow_nonneg hrp.le 2), abs_of_nonneg (pow_nonneg h13.le (k - 1))]
      calc 3 * (k : ℝ) * r ^ 2 * (1 - r ^ 3) ^ (k - 1)
          ≤ 3 * (k : ℝ) * 1 * h r ^ α :=
            mul_le_mul (mul_le_mul_of_nonneg_left h2r_le (by positivity)) hrpow_cmp
              (pow_nonneg h13.le (k - 1)) (by positivity)
        _ ≤ C₀ * h r ^ α := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_right hk_le hr_nn
  · by_cases hr0 : r ≤ 0
    · have h1z : posPartPow 1 r = 0 := posPartPow_of_nonpos one_ne_zero hr0
      have h2z : posPartPow 2 r = 0 := posPartPow_of_nonpos (by decide) hr0
      have hr_nn : 0 ≤ h r ^ α := Real.rpow_nonneg (by
        dsimp only [h]
        rw [posPartPow_of_nonpos (by decide) hr0, sub_zero,
          posPartPow_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1)]
        positivity) α
      dsimp only [h2]
      rw [h1z, h2z]
      norm_num
      exact mul_nonneg hC₀_pos.le hr_nn
    · have hrp : 0 < r := lt_of_not_ge hr0
      have h13 : 0 < 1 - r ^ 3 := sub_pos.mpr (pow_lt_one₀ hrp.le hr (by decide))
      have h13_le : 1 - r ^ 3 ≤ 1 := by nlinarith [pow_nonneg hrp.le 3]
      have hr3 : posPartPow 3 r = r ^ 3 := posPartPow_of_nonneg hrp.le
      have hr1 : posPartPow 1 r = r := by simp [posPartPow_of_nonneg hrp.le]
      have hr2 : posPartPow 2 r = r ^ 2 := posPartPow_of_nonneg hrp.le
      have hpow_h : h r = (1 - r ^ 3) ^ k := by simp [h, hr3, posPartPow_of_nonneg h13.le]
      have hpow_k1 : posPartPow (k - 1) (1 - posPartPow 3 r) = (1 - r ^ 3) ^ (k - 1) := by
        simp [hr3, posPartPow_of_nonneg h13.le]
      have hpow_k2 : posPartPow (k - 2) (1 - posPartPow 3 r) = (1 - r ^ 3) ^ (k - 2) := by
        simp [hr3, posPartPow_of_nonneg h13.le]
      have hk_sub : (1 - r ^ 3) ^ (k - 1) ≤ (1 - r ^ 3) ^ (k - 2) :=
        pow_le_pow_of_le_one h13.le h13_le (by omega)
      have hrpow_cmp : (1 - r ^ 3) ^ (k - 2) ≤ h r ^ α := by
        rw [hpow_h, ← Real.rpow_natCast (1 - r ^ 3) k, ← Real.rpow_mul h13.le,
          ← Real.rpow_natCast (1 - r ^ 3) (k - 2)]
        refine Real.rpow_le_rpow_of_exponent_ge h13 h13_le ?_
        have hkpos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk0
        have hk_mul : α * (k : ℝ) ≤ ((k - 2 : ℕ) : ℝ) := (le_div_iff₀ hkpos).mp hk_alpha
        linarith
      have hle_abs : |h2 r| ≤
          6 * (k : ℝ) * r * (1 - r ^ 3) ^ (k - 1) +
            9 * (k : ℝ) * ((k - 1 : ℕ) : ℝ) * (r ^ 2) ^ 2 * (1 - r ^ 3) ^ (k - 2) := by
        dsimp only [h2]
        rw [hpow_k1, hpow_k2, hr1, hr2]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 6 * k),
          abs_of_pos hrp, abs_of_nonneg (pow_nonneg h13.le (k - 1)),
          abs_mul,
          abs_of_nonneg (by positivity : 0 ≤ 9 * (k : ℝ) * ((k - 1 : ℕ) : ℝ) * (r ^ 2) ^ 2),
          abs_of_nonneg (pow_nonneg h13.le (k - 2))]
      refine hle_abs.trans ?_
      have hr_nn : 0 ≤ h r ^ α := Real.rpow_nonneg (by rw [hpow_h]; exact pow_nonneg h13.le k) α
      have hr_le1 : r ≤ 1 := hr.le
      have hr4_le1 : (r ^ 2) ^ 2 ≤ 1 := by nlinarith
      have hcoeff_le : 6 * (k : ℝ) + 9 * (k : ℝ) * ((k - 1 : ℕ) : ℝ) ≤ C₀ := by
        have h9nn : (0 : ℝ) ≤ 9 * (k : ℝ) ^ 2 := by positivity
        calc 6 * (k : ℝ) + 9 * (k : ℝ) * ((k - 1 : ℕ) : ℝ)
            ≤ 9 * (k : ℝ) ^ 2 + (6 * (k : ℝ) + 9 * (k : ℝ) * ((k - 1 : ℕ) : ℝ)) :=
              le_add_of_nonneg_left h9nn
          _ ≤ C₀ := by rw [← add_assoc]; exact le_max_left _ _
      calc 6 * (k : ℝ) * r * (1 - r ^ 3) ^ (k - 1) +
            9 * (k : ℝ) * ((k - 1 : ℕ) : ℝ) * (r ^ 2) ^ 2 * (1 - r ^ 3) ^ (k - 2)
          ≤ 6 * (k : ℝ) * 1 * (1 - r ^ 3) ^ (k - 2) +
              9 * (k : ℝ) * ((k - 1 : ℕ) : ℝ) * 1 * (1 - r ^ 3) ^ (k - 2) := by
            gcongr
        _ = (6 * (k : ℝ) + 9 * (k : ℝ) * ((k - 1 : ℕ) : ℝ)) * (1 - r ^ 3) ^ (k - 2) := by ring
        _ ≤ (6 * (k : ℝ) + 9 * (k : ℝ) * ((k - 1 : ℕ) : ℝ)) * h r ^ α :=
            mul_le_mul_of_nonneg_left hrpow_cmp (by positivity)
        _ ≤ C₀ * h r ^ α := mul_le_mul_of_nonneg_right hcoeff_le hr_nn
  · by_cases hr0 : r ≤ 0
    · have h2z : posPartPow 2 r = 0 := posPartPow_of_nonpos (by decide) hr0
      have hr_nn : 0 ≤ h r ^ α := Real.rpow_nonneg (by
        dsimp only [h]
        rw [posPartPow_of_nonpos (by decide) hr0, sub_zero,
          posPartPow_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1)]
        positivity) α
      dsimp only [h1]
      rw [h2z, mul_zero, zero_mul, sq, zero_mul, mul_zero]
      exact mul_nonneg hC₀_pos.le hr_nn
    · have hrp : 0 < r := lt_of_not_ge hr0
      have h13 : 0 < 1 - r ^ 3 := sub_pos.mpr (pow_lt_one₀ hrp.le hr (by decide))
      have h13_le : 1 - r ^ 3 ≤ 1 := by nlinarith [pow_nonneg hrp.le 3]
      have hr3 : posPartPow 3 r = r ^ 3 := posPartPow_of_nonneg hrp.le
      have hr2 : posPartPow 2 r = r ^ 2 := posPartPow_of_nonneg hrp.le
      have hpow_h : h r = (1 - r ^ 3) ^ k := by simp [h, hr3, posPartPow_of_nonneg h13.le]
      have hpow_k1 : posPartPow (k - 1) (1 - posPartPow 3 r) = (1 - r ^ 3) ^ (k - 1) := by
        simp [hr3, posPartPow_of_nonneg h13.le]
      have hrpow_cmp : (1 - r ^ 3) ^ (k - 2) ≤ h r ^ α := by
        rw [hpow_h, ← Real.rpow_natCast (1 - r ^ 3) k, ← Real.rpow_mul h13.le,
          ← Real.rpow_natCast (1 - r ^ 3) (k - 2)]
        refine Real.rpow_le_rpow_of_exponent_ge h13 h13_le ?_
        have hkpos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk0
        have hk_mul : α * (k : ℝ) ≤ ((k - 2 : ℕ) : ℝ) := (le_div_iff₀ hkpos).mp hk_alpha
        linarith
      have h_pow_id :
          ((1 - r ^ 3) ^ k)⁻¹ * ((1 - r ^ 3) ^ (k - 1)) ^ 2 = (1 - r ^ 3) ^ (k - 2) := by
        have hk2 : 2 ≤ k := by omega
        have h13_ne : (1 - r ^ 3) ≠ 0 := h13.ne'
        have hexp : (k - 1) * 2 = (k - 2) + k := by omega
        rw [← pow_mul, hexp, pow_add]
        field_simp [pow_ne_zero k h13_ne]
      have hr4_le : (r ^ 2) ^ 2 ≤ 1 := by nlinarith
      have hr_nn : 0 ≤ h r ^ α := Real.rpow_nonneg (by rw [hpow_h]; exact pow_nonneg h13.le k) α
      have hk_le : 9 * (k : ℝ) ^ 2 ≤ C₀ := by
        have hnn : (0 : ℝ) ≤ 6 * k + 9 * k * ((k - 1 : ℕ) : ℝ) := by positivity
        calc 9 * (k : ℝ) ^ 2 ≤ 9 * (k : ℝ) ^ 2 + (6 * k + 9 * k * ((k - 1 : ℕ) : ℝ)) :=
              le_add_of_nonneg_right hnn
          _ ≤ C₀ := by rw [← add_assoc]; exact le_max_left _ _
      dsimp only [h1]
      rw [hr2, hpow_k1]
      nth_rw 1 [hpow_h]
      calc ((1 - r ^ 3) ^ k)⁻¹ * (-(3 * (k : ℝ)) * r ^ 2 * (1 - r ^ 3) ^ (k - 1)) ^ 2
          = 9 * (k : ℝ) ^ 2 * (r ^ 2) ^ 2 *
              (((1 - r ^ 3) ^ k)⁻¹ * ((1 - r ^ 3) ^ (k - 1)) ^ 2) := by ring
        _ = 9 * (k : ℝ) ^ 2 * (r ^ 2) ^ 2 * (1 - r ^ 3) ^ (k - 2) := by rw [h_pow_id]
        _ ≤ 9 * (k : ℝ) ^ 2 * 1 * h r ^ α :=
            mul_le_mul (mul_le_mul_of_nonneg_left hr4_le (by positivity)) hrpow_cmp
              (pow_nonneg h13.le (k - 2)) (by positivity)
        _ ≤ C₀ * h r ^ α := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_right hk_le hr_nn

/-- Explicit radial `C²` cutoff `\eqref{dfi-eta}` (`main.tex:409-416`) on `ℝ^N`:
`0 ≤ η ≤ 1`, `η = 1` on `closedBall x₀ (R / 2)`, `η = 0` outside `ball x₀ (3 R / 4)`,
`η > 0` on `ball x₀ (3 R / 4)`, and `|∇ η| ≤ C R⁻¹ η^α`, `‖D² η‖ + η⁻¹ |∇ η|² ≤ C R⁻² η^α`. -/
theorem exists_bernstein_cutoff {N : ℕ} (x₀ : EuclideanSpace ℝ (Fin N)) {R α : ℝ}
    (hR : 0 < R) (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∃ η : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiff ℝ 2 η ∧
      (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
      (∀ x, ‖x - x₀‖ ≤ R / 2 → η x = 1) ∧
      (∀ x, 3 * R / 4 ≤ ‖x - x₀‖ → η x = 0) ∧
      (∀ x, ‖x - x₀‖ < 3 * R / 4 → 0 < η x) ∧
      (∀ x, ‖x - x₀‖ < 3 * R / 4 → ‖gradient η x‖ ≤ C * R⁻¹ * η x ^ α) ∧
      (∀ x, ‖x - x₀‖ < 3 * R / 4 →
        ‖fderiv ℝ (fderiv ℝ η) x‖ + (η x)⁻¹ * ‖gradient η x‖ ^ 2 ≤ C * R ^ (-2 : ℝ) * η x ^ α) := by
  obtain ⟨C₀, h, h1, h2, hC₀_pos, hh_cd, hh_range, hh_one, hh_zero, hh_pos, hh1, hh2,
    hC_h1, hC_h2, hC_inv⟩ := exists_bernstein_1d_cutoff hα0 hα1
  let a : ℝ := (R / 2) ^ 2
  let b : ℝ := (3 * R / 4) ^ 2
  let D : ℝ := b - a
  have hD : 0 < D := by dsimp [D, a, b]; nlinarith
  have hD_val : D = 5 / 16 * R ^ 2 := by dsimp [D, a, b]; ring
  let rad : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ (‖x - x₀‖ ^ 2 - a) / D
  have hrad_cd : ContDiff ℝ 2 rad :=
    (((contDiff_id.sub contDiff_const).norm_sq ℝ).sub contDiff_const).div_const D
  let η : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ h (rad x)
  have hη_cd : ContDiff ℝ 2 η := hh_cd.comp hrad_cd
  have hrad_fderiv : ∀ x, HasFDerivAt rad ((2 / D) • innerSL ℝ (x - x₀)) x := by
    intro x
    have hn : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y - x₀‖ ^ 2)
        ((2 : ℝ) • innerSL ℝ (x - x₀)) x := by
      refine (((hasFDerivAt_id (𝕜 := ℝ) x).sub_const x₀).norm_sq).congr_fderiv ?_
      ext v
      simp [two_smul]
    have hs : HasFDerivAt (fun y ↦ D⁻¹ * (‖y - x₀‖ ^ 2 - a))
        (D⁻¹ • ((2 : ℝ) • innerSL ℝ (x - x₀))) x :=
      (hn.sub_const a).const_mul D⁻¹
    have hfun : (fun y ↦ D⁻¹ * (‖y - x₀‖ ^ 2 - a)) = rad := by
      ext y; dsimp only [rad]; rw [div_eq_inv_mul]
    rw [hfun] at hs
    refine hs.congr_fderiv ?_
    ext v
    simp [div_eq_inv_mul]
    ring
  have hrad_fderiv_fn : fderiv ℝ rad = fun x ↦ (2 / D) • innerSL ℝ (x - x₀) :=
    funext fun x ↦ (hrad_fderiv x).fderiv
  have hrad_fderiv2 : ∀ x,
      HasFDerivAt (fderiv ℝ rad)
        ((2 / D) • ContinuousLinearMap.comp (innerSL ℝ).toContinuousLinearMap
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))) :
          EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) x := by
    intro x
    have hl : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ innerSL ℝ (y - x₀))
        (ContinuousLinearMap.comp (innerSL ℝ).toContinuousLinearMap
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)))) x := by
      have hid : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ y - x₀)
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))) x :=
        (hasFDerivAt_id (𝕜 := ℝ) x).sub_const x₀
      exact (innerSL ℝ (E := EuclideanSpace ℝ (Fin N))).toContinuousLinearMap.hasFDerivAt.comp x hid
    rw [hrad_fderiv_fn]
    exact hl.const_smul (2 / D)
  have hη_fderiv : ∀ x, fderiv ℝ η x = h1 (rad x) • fderiv ℝ rad x := fun x ↦ by
    have hc : HasFDerivAt (fun y ↦ h (rad y)) (h1 (rad x) • ((2 / D) • innerSL ℝ (x - x₀))) x :=
      (hh1 (rad x)).comp_hasFDerivAt x (hrad_fderiv x)
    rw [hc.fderiv, (hrad_fderiv x).fderiv]
  have hη_fderiv_fn : fderiv ℝ η = fun x ↦ h1 (rad x) • fderiv ℝ rad x :=
    funext hη_fderiv
  have hη_fderiv2 : ∀ x,
      fderiv ℝ (fderiv ℝ η) x =
        (ContinuousLinearMap.smulRight (h2 (rad x) • fderiv ℝ rad x) (fderiv ℝ rad x)) +
          h1 (rad x) • fderiv ℝ (fderiv ℝ rad) x := by
    intro x
    have hr : HasFDerivAt rad (fderiv ℝ rad x) x := by
      rw [(hrad_fderiv x).fderiv]; exact hrad_fderiv x
    have hL : HasFDerivAt (fun y ↦ h1 (rad y)) (h2 (rad x) • fderiv ℝ rad x) x :=
      (hh2 (rad x)).comp_hasFDerivAt x hr
    have hR : HasFDerivAt (fderiv ℝ rad) (fderiv ℝ (fderiv ℝ rad) x) x := by
      rw [(hrad_fderiv2 x).fderiv]; exact hrad_fderiv2 x
    rw [hη_fderiv_fn, (hL.fun_smul hR).fderiv, add_comm]
  let C : ℝ := 100 * C₀
  have hC_pos : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC_pos, η, hη_cd, fun x ↦ hh_range (rad x), fun x hx ↦ ?_, fun x hx ↦ ?_,
    fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · refine hh_one (rad x) ?_
    rw [div_nonpos_iff]
    right
    refine ⟨?_, hD.le⟩
    dsimp [a]
    nlinarith [norm_nonneg (x - x₀)]
  · refine hh_zero (rad x) ?_
    rw [le_div_iff₀ hD]
    dsimp [D, a, b]
    nlinarith [norm_nonneg (x - x₀)]
  · refine hh_pos (rad x) ?_
    rw [div_lt_one hD]
    dsimp [D, a, b]
    nlinarith [norm_nonneg (x - x₀)]
  · have hr1 : rad x < 1 := by
      rw [div_lt_one hD]
      dsimp [D, a, b]
      nlinarith [norm_nonneg (x - x₀)]
    have hfrad_norm : ‖fderiv ℝ rad x‖ ≤ 5 * R⁻¹ := by
      rw [(hrad_fderiv x).fderiv, norm_smul, Real.norm_of_nonneg (by positivity),
        innerSL_apply_norm]
      calc (2 / D) * ‖x - x₀‖
          ≤ (2 / D) * (3 * R / 4) := by gcongr
        _ = (2 / (5 / 16 * R ^ 2)) * (3 * R / 4) := by rw [hD_val]
        _ = 24 / 5 * R⁻¹ := by field_simp [hR.ne']; ring
        _ ≤ 5 * R⁻¹ := by gcongr; norm_num
    have hgrad_norm : ‖gradient η x‖ = |h1 (rad x)| * ‖fderiv ℝ rad x‖ := by
      rw [gradient, LinearIsometryEquiv.norm_map, hη_fderiv x, norm_smul, Real.norm_eq_abs]
    have hηa_nn : 0 ≤ h (rad x) ^ α := Real.rpow_nonneg (hh_range (rad x)).1 α
    have hC_le1 : 5 * C₀ ≤ C := by dsimp [C]; linarith
    rw [hgrad_norm]
    calc |h1 (rad x)| * ‖fderiv ℝ rad x‖
        ≤ (C₀ * h (rad x) ^ α) * (5 * R⁻¹) :=
          mul_le_mul (hC_h1 (rad x) hr1) hfrad_norm (norm_nonneg _) (mul_nonneg hC₀_pos.le hηa_nn)
      _ = (5 * C₀) * R⁻¹ * h (rad x) ^ α := by ring
      _ ≤ C * R⁻¹ * η x ^ α :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le1 (inv_nonneg.mpr hR.le))
            hηa_nn
  · have hr1 : rad x < 1 := by
      rw [div_lt_one hD]
      dsimp [D, a, b]
      nlinarith [norm_nonneg (x - x₀)]
    have hfrad_norm : ‖fderiv ℝ rad x‖ ≤ 5 * R⁻¹ := by
      rw [(hrad_fderiv x).fderiv, norm_smul, Real.norm_of_nonneg (by positivity),
        innerSL_apply_norm]
      calc (2 / D) * ‖x - x₀‖
          ≤ (2 / D) * (3 * R / 4) := by gcongr
        _ = (2 / (5 / 16 * R ^ 2)) * (3 * R / 4) := by rw [hD_val]
        _ = 24 / 5 * R⁻¹ := by field_simp [hR.ne']; ring
        _ ≤ 5 * R⁻¹ := by gcongr; norm_num
    have hfrad2_norm : ‖fderiv ℝ (fderiv ℝ rad) x‖ ≤ 7 * R ^ (-2 : ℝ) := by
      rw [(hrad_fderiv2 x).fderiv, norm_smul, Real.norm_of_nonneg (by positivity)]
      have hcmp_norm : ‖ContinuousLinearMap.comp (innerSL ℝ).toContinuousLinearMap
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)))‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
        simp [innerSL_apply_norm]
      calc (2 / D) * ‖ContinuousLinearMap.comp (innerSL ℝ).toContinuousLinearMap
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)))‖
          ≤ (2 / D) * 1 := by gcongr
        _ = 32 / 5 * R ^ (-2 : ℝ) := by
            rw [hD_val, Real.rpow_neg hR.le, Real.rpow_two]
            field_simp [hR.ne']; ring
        _ ≤ 7 * R ^ (-2 : ℝ) := by
            gcongr
            norm_num
    have hR2 : R⁻¹ ^ 2 = R ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hR.le, Real.rpow_two, inv_pow]
    have hf2_le : ‖fderiv ℝ (fderiv ℝ η) x‖ ≤
        |h2 (rad x)| * ‖fderiv ℝ rad x‖ ^ 2 + |h1 (rad x)| * ‖fderiv ℝ (fderiv ℝ rad) x‖ := by
      rw [hη_fderiv2 x]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (ContinuousLinearMap.norm_smulRight_apply _ _).le.trans_eq ?_
        rw [norm_smul, Real.norm_eq_abs, sq]
        ring
      · rw [norm_smul, Real.norm_eq_abs]
    have hηa_nn : 0 ≤ h (rad x) ^ α := Real.rpow_nonneg (hh_range (rad x)).1 α
    have hterm1 : |h2 (rad x)| * ‖fderiv ℝ rad x‖ ^ 2 ≤ 25 * C₀ * R ^ (-2 : ℝ) * h (rad x) ^ α := by
      calc |h2 (rad x)| * ‖fderiv ℝ rad x‖ ^ 2
          ≤ (C₀ * h (rad x) ^ α) * (5 * R⁻¹) ^ 2 :=
            mul_le_mul (hC_h2 (rad x) hr1) (pow_le_pow_left₀ (norm_nonneg _) hfrad_norm 2)
              (sq_nonneg _) (mul_nonneg hC₀_pos.le hηa_nn)
        _ = 25 * C₀ * (R⁻¹ ^ 2) * h (rad x) ^ α := by ring
        _ = 25 * C₀ * R ^ (-2 : ℝ) * h (rad x) ^ α := by rw [hR2]
    have hterm2 : |h1 (rad x)| * ‖fderiv ℝ (fderiv ℝ rad) x‖ ≤
        7 * C₀ * R ^ (-2 : ℝ) * h (rad x) ^ α := by
      calc |h1 (rad x)| * ‖fderiv ℝ (fderiv ℝ rad) x‖
          ≤ (C₀ * h (rad x) ^ α) * (7 * R ^ (-2 : ℝ)) :=
            mul_le_mul (hC_h1 (rad x) hr1) hfrad2_norm (norm_nonneg _)
              (mul_nonneg hC₀_pos.le hηa_nn)
        _ = 7 * C₀ * R ^ (-2 : ℝ) * h (rad x) ^ α := by ring
    have hterm3 : (η x)⁻¹ * ‖gradient η x‖ ^ 2 ≤ 25 * C₀ * R ^ (-2 : ℝ) * h (rad x) ^ α := by
      rw [gradient, LinearIsometryEquiv.norm_map, hη_fderiv x, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs, ← mul_assoc]
      calc ((h (rad x))⁻¹ * (h1 (rad x)) ^ 2) * ‖fderiv ℝ rad x‖ ^ 2
          ≤ (C₀ * h (rad x) ^ α) * (5 * R⁻¹) ^ 2 :=
            mul_le_mul (hC_inv (rad x) hr1) (pow_le_pow_left₀ (norm_nonneg _) hfrad_norm 2)
              (sq_nonneg _) (mul_nonneg hC₀_pos.le hηa_nn)
        _ = 25 * C₀ * (R⁻¹ ^ 2) * h (rad x) ^ α := by ring
        _ = 25 * C₀ * R ^ (-2 : ℝ) * h (rad x) ^ α := by rw [hR2]
    have hC_le2 : 57 * C₀ ≤ C := by dsimp [C]; linarith
    calc ‖fderiv ℝ (fderiv ℝ η) x‖ + (η x)⁻¹ * ‖gradient η x‖ ^ 2
        ≤ (|h2 (rad x)| * ‖fderiv ℝ rad x‖ ^ 2 + |h1 (rad x)| * ‖fderiv ℝ (fderiv ℝ rad) x‖) +
            (η x)⁻¹ * ‖gradient η x‖ ^ 2 := add_le_add hf2_le le_rfl
      _ ≤ (25 * C₀ * R ^ (-2 : ℝ) * h (rad x) ^ α + 7 * C₀ * R ^ (-2 : ℝ) * h (rad x) ^ α) +
            25 * C₀ * R ^ (-2 : ℝ) * h (rad x) ^ α := add_le_add (add_le_add hterm1 hterm2) hterm3
      _ = (57 * C₀) * R ^ (-2 : ℝ) * h (rad x) ^ α := by ring
      _ ≤ C * R ^ (-2 : ℝ) * η x ^ α :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC_le2 (Real.rpow_nonneg hR.le _)) hηa_nn

end Cutoff

section NonVacuity

/-- Zero solution is a valid `IsClassicalSemilinearGradientSolOn` for any open `Ω, I`,
`p > 1`, `q > 1`, `M > 0`. -/
theorem isClassicalSemilinearGradientSolOn_zero {N : ℕ} {p q M : ℝ} (hp : 0 < p) (hq : 0 < q)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) {I : Set ℝ} (hI : IsOpen I) :
    IsClassicalSemilinearGradientSolOn p q M Ω I (fun _ _ ↦ 0) := by
  refine ⟨⟨hΩ, hI, fun _ _ ↦ contDiffOn_const, fun _ _ ↦ contDiffOn_const,
    continuousOn_const, ?_, ?_, ?_⟩, fun _ _ _ _ ↦ le_rfl, fun x _ t _ ↦ ?_⟩
  · simpa [gradient] using continuousOn_const
  · simpa using continuousOn_const
  · simpa using continuousOn_const
  · simp [Real.zero_rpow hp.ne', Real.zero_rpow hq.ne']

/-- Explicit spatially homogeneous blow-up ODE solution
`u(x, t) = (c₀^{-(p - 1)} - (p - 1) t)^{-1 / (p - 1)}` for `p > 1`, `c₀ > 0`, `M > 0`, `q > 1` on
`Q_{T, R}` whenever `(p - 1) * T < c₀ ^ (-(p - 1))`. This is strictly positive and
time-increasing (`u_t = u^p > 0`), providing both a non-trivial positive non-vacuity witness for
`\eqref{eq1}` and the counterexample family for Remark `\eqref{eq-u0}`. -/
def odeGradientSol {N : ℕ} (p c₀ : ℝ) : EuclideanSpace ℝ (Fin N) → ℝ → ℝ :=
  fun _ t ↦ (c₀ ^ (-(p - 1)) - (p - 1) * t) ^ (-(1 : ℝ) / (p - 1))

theorem odeGradientSol_def {N : ℕ} (p c₀ : ℝ) (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    odeGradientSol p c₀ x t = (c₀ ^ (-(p - 1)) - (p - 1) * t) ^ (-(1 : ℝ) / (p - 1)) := by
  rw [odeGradientSol]

theorem isClassicalSemilinearGradientSolOn_ode {N : ℕ} {p q M c₀ : ℝ}
    (hp : 1 < p) (hq : 0 < q) (hc₀ : 0 < c₀)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) {T : ℝ}
    (hT : (p - 1) * T < c₀ ^ (-(p - 1))) :
    IsClassicalSemilinearGradientSolOn p q M Ω (Set.Ioo 0 T) (odeGradientSol p c₀) ∧
      (∀ x : EuclideanSpace ℝ (Fin N), odeGradientSol p c₀ x 0 = c₀) ∧
      (∀ x ∈ Ω, ∀ t ∈ Set.Ioo 0 T, 0 < odeGradientSol p c₀ x t) ∧
      (∀ x ∈ Ω, ∀ t ∈ Set.Ioo 0 T,
        odeGradientSol p c₀ x t = (c₀ ^ (-(p - 1)) - (p - 1) * t) ^ (-(1 : ℝ) / (p - 1)) ∧
        deriv (odeGradientSol p c₀ x) t = odeGradientSol p c₀ x t ^ p) := by
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
  have hbase_pos : ∀ t ∈ Set.Ioo 0 T, 0 < c₀ ^ (-(p - 1)) - (p - 1) * t := by
    intro t ht
    have : (p - 1) * t < (p - 1) * T := mul_lt_mul_of_pos_left ht.2 (sub_pos.mpr hp)
    linarith
  have htime_deriv : ∀ (x : EuclideanSpace ℝ (Fin N)) (t : ℝ), t ∈ Set.Ioo 0 T →
      HasDerivAt (odeGradientSol p c₀ x) (odeGradientSol p c₀ x t ^ p) t := by
    intro x t ht
    have hb := hbase_pos t ht
    have hd_base : HasDerivAt (fun s ↦ c₀ ^ (-(p - 1)) - (p - 1) * s) (-(p - 1)) t := by
      simpa using ((hasDerivAt_id t).const_mul (p - 1)).const_sub (c₀ ^ (-(p - 1)))
    have hd_pow := (Real.hasDerivAt_rpow_const (p := -(1 : ℝ) / (p - 1)) (Or.inl hb.ne')).comp t
      hd_base
    refine hd_pow.congr_deriv ?_
    have hexp : -(1 : ℝ) / (p - 1) - 1 = -(p / (p - 1)) := by
      field_simp [hp1]; ring
    rw [odeGradientSol_def, hexp, ← Real.rpow_mul hb.le]
    have hmul : -(1 : ℝ) / (p - 1) * p = -(p / (p - 1)) := by ring
    rw [hmul]
    have hcoeff : -(1 : ℝ) / (p - 1) * -(p - 1) = 1 := by field_simp [hp1]
    calc (-(1 : ℝ) / (p - 1) * (c₀ ^ (-(p - 1)) - (p - 1) * t) ^ (-(p / (p - 1)))) * -(p - 1)
        = (-(1 : ℝ) / (p - 1) * -(p - 1)) *
            (c₀ ^ (-(p - 1)) - (p - 1) * t) ^ (-(p / (p - 1))) := by ring
      _ = (c₀ ^ (-(p - 1)) - (p - 1) * t) ^ (-(p / (p - 1))) := by rw [hcoeff, one_mul]
  have hc21 : IsClassicalC21On Ω (Set.Ioo 0 T) (odeGradientSol p c₀) := by
    refine ⟨hΩ, isOpen_Ioo, fun _ _ ↦ contDiffOn_const, fun x _ ↦ ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht
      refine ContDiffAt.contDiffWithinAt ?_
      exact (Real.contDiffAt_rpow_const_of_ne (hbase_pos t ht).ne').comp t
        (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id))
    · refine ContinuousOn.rpow_const (continuousOn_const.sub
        (continuousOn_const.mul continuous_snd.continuousOn))
        fun z hz ↦ Or.inl (hbase_pos z.2 hz.2).ne'
    · have hg : (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦
          gradient (fun y ↦ odeGradientSol p c₀ y z.2) z.1) = fun _ ↦ 0 := by
        ext z i
        simp [odeGradientSol]
      rw [hg]
      exact continuousOn_const
    · have hf2 : (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦
          fderiv ℝ (fun y ↦ fderiv ℝ (fun w ↦ odeGradientSol p c₀ w z.2) y) z.1) = fun _ ↦ 0 := by
        ext z v w
        simp [odeGradientSol]
      rw [hf2]
      exact continuousOn_const
    · have hbase_cont : ContinuousOn (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦
          odeGradientSol p c₀ z.1 z.2) (Ω ×ˢ Set.Ioo 0 T) :=
        ContinuousOn.rpow_const
          (continuousOn_const.sub (continuousOn_const.mul continuous_snd.continuousOn))
          fun z hz ↦ Or.inl (hbase_pos z.2 hz.2).ne'
      have hcont : ContinuousOn (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦
          odeGradientSol p c₀ z.1 z.2 ^ p) (Ω ×ˢ Set.Ioo 0 T) :=
        hbase_cont.rpow_const fun z hz ↦ Or.inl (Real.rpow_pos_of_pos (hbase_pos z.2 hz.2) _).ne'
      refine hcont.congr fun z hz ↦ (htime_deriv z.1 z.2 hz.2).deriv
  refine ⟨⟨hc21, fun x _ t ht ↦ Real.rpow_nonneg (hbase_pos t ht).le _, fun x _ t ht ↦ ?_⟩,
    fun x ↦ ?_,
    fun x _ t ht ↦ Real.rpow_pos_of_pos (hbase_pos t ht) _,
    fun x _ t ht ↦ ⟨rfl, (htime_deriv x t ht).deriv⟩⟩
  · have hΔ0 : Δ (fun y ↦ odeGradientSol p c₀ y t) x = 0 := by
      simp [odeGradientSol, TauCeti.laplacian_eq_traceL]
    have hgrad0 : gradient (fun y ↦ odeGradientSol p c₀ y t) x = 0 := by
      simp [odeGradientSol, gradient]
    rw [(htime_deriv x t ht).deriv, hΔ0, hgrad0, sub_zero, norm_zero, Real.zero_rpow hq.ne',
      mul_zero, add_zero]
  · rw [odeGradientSol_def, mul_zero, sub_zero, ← Real.rpow_mul hc₀.le]
    have hexp1 : -(p - 1) * (-(1 : ℝ) / (p - 1)) = 1 := by field_simp [hp1]
    rw [hexp1, Real.rpow_one]

/-- Spatially nonconstant, strictly positive solution with nonvanishing gradient for `\eqref{f-g}`
on `B(0, 1) × (0, T)`: `u(x, t) = 2 - ‖x‖² / (2 N)` with
`f(s) = 1 - M ((2/N) max (2 - s) 0)^(q/2) + (max (s - 2) 0)^p`, satisfying
`lim_{s → ∞} s^{-p} f(s) = 1 > 0` and `u_t - Δ u = f(u) + M |∇ u|^q` (for any `M : ℝ`). -/
theorem isClassicalGeneralGradientSolOn_spatial_witness {N : ℕ} (hN : 0 < N) {p M T : ℝ}
    (hp : 1 < p) :
    let q : ℝ := 2 * p / (p + 1)
    let f : ℝ → ℝ := fun s ↦
      1 - M * (2 / (N : ℝ) * max (2 - s) 0) ^ (q / 2) + (max (s - 2) 0) ^ p
    let u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ := fun x _ ↦ 2 - ‖x‖ ^ 2 / (2 * (N : ℝ))
    Continuous f ∧
      Tendsto (fun s ↦ s ^ (-p) * f s) atTop (𝓝 1) ∧
      IsClassicalGeneralGradientSolOn p M f (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)
        (Set.Ioo 0 T) u ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t ∈ Set.Ioo 0 T, 1 < u x t) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
        x ≠ 0 → gradient (fun y ↦ u y 0) x ≠ 0) := by
  intro q f u
  have hq : 0 < q := by dsimp [q]; positivity
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hf_cont : Continuous f := by
    refine Continuous.add (continuous_const.sub (continuous_const.mul ?_)) ?_
    · exact ((continuous_const.mul
        ((continuous_const.sub continuous_id).max continuous_const)).rpow_const
        fun _ ↦ Or.inr (div_pos hq zero_lt_two).le)
    · exact ((continuous_id.sub continuous_const).max continuous_const).rpow_const
        fun _ ↦ Or.inr (zero_lt_one.trans hp).le
  have hf_lim : Tendsto (fun s ↦ s ^ (-p) * f s) atTop (𝓝 1) := by
    have hev : (fun s : ℝ ↦ s ^ (-p) * f s) =ᶠ[atTop]
        fun s ↦ s ^ (-p) + s ^ (-p) * (s - 2) ^ p := by
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with s hs
      have hmax1 : max (2 - s) 0 = 0 := max_eq_right (by linarith)
      have hmax2 : max (s - 2) 0 = s - 2 := max_eq_left (by linarith)
      dsimp [f]
      rw [hmax1, mul_zero, Real.zero_rpow (div_pos hq zero_lt_two).ne', mul_zero, sub_zero, hmax2]
      ring
    have h1 : Tendsto (fun s : ℝ ↦ s ^ (-p)) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (zero_lt_one.trans hp)
    have h2 : Tendsto (fun s : ℝ ↦ s ^ (-p) * (s - 2) ^ p) atTop (𝓝 1) := by
      have hev2 : (fun s : ℝ ↦ s ^ (-p) * (s - 2) ^ p) =ᶠ[atTop]
          fun s ↦ (1 - 2 / s) ^ p := by
        filter_upwards [eventually_ge_atTop (3 : ℝ)] with s hs
        have hs_pos : 0 < s := by linarith
        have hs2_nn : 0 ≤ s - 2 := by linarith
        rw [Real.rpow_neg hs_pos.le, inv_mul_eq_div, ← Real.div_rpow hs2_nn hs_pos.le]
        congr 1
        field_simp [hs_pos.ne']
      refine Tendsto.congr' hev2.symm ?_
      have hlim_base : Tendsto (fun s : ℝ ↦ 1 - 2 / s) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
      simpa using hlim_base.rpow tendsto_const_nhds (Or.inl (by norm_num : (1 : ℝ) - 0 ≠ 0))
    refine Tendsto.congr' hev.symm ?_
    simpa using h1.add h2
  have hu_cd : ∀ t, ContDiff ℝ 2 (fun x ↦ u x t) := fun _ ↦
    contDiff_const.sub ((contDiff_norm_sq ℝ (n := 2)).div_const (2 * (N : ℝ)))
  have hgrad_u : ∀ t x, gradient (fun y ↦ u y t) x = (-(1 : ℝ) / (N : ℝ)) • x := by
    intro t x
    have hn : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖ ^ 2)
        (2 • (innerSL ℝ) x ∘SL ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))) x :=
      (hasFDerivAt_id (𝕜 := ℝ) x).norm_sq
    have hs := (hn.const_mul (-(2 * (N : ℝ))⁻¹)).const_add (2 : ℝ)
    have heq : (fun y : EuclideanSpace ℝ (Fin N) ↦ 2 + -(2 * (N : ℝ))⁻¹ * ‖y‖ ^ 2) =
        fun y ↦ u y t := by
      ext y; dsimp only [u]; field_simp [hN_ne]; ring
    rw [heq] at hs
    apply ext_inner_right ℝ
    intro v
    rw [inner_smul_left, RCLike.conj_to_real]
    simp only [gradient, InnerProductSpace.toDual_symm_apply, hs.fderiv,
      smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul]
    field_simp [hN_ne]
    ring
  have hΔ_u : ∀ t x, Δ (fun y ↦ u y t) x = -1 := by
    intro t x
    let ρ : ℝ → ℝ := fun r ↦ 2 - r / (2 * (N : ℝ))
    have hρ : ContDiff ℝ 2 ρ := contDiff_const.sub (contDiff_id.div_const (2 * (N : ℝ)))
    have hd1 : ∀ r, deriv ρ r = -(1 / (2 * (N : ℝ))) := fun r ↦ by
      have hdr : HasDerivAt ρ (-(1 / (2 * (N : ℝ)))) r := by
        simpa using ((hasDerivAt_id r).div_const (2 * (N : ℝ))).const_sub (2 : ℝ)
      exact hdr.deriv
    have hd2 : deriv (deriv ρ) (‖x‖ ^ 2) = 0 := by
      have hfun : deriv ρ = fun _ ↦ -(1 / (2 * (N : ℝ))) := funext hd1
      rw [hfun, deriv_const]
    have hL := hρ.laplacian_comp_norm_sq x
    change Δ (fun y ↦ u y t) x = 4 * ‖x‖ ^ 2 * deriv (deriv ρ) (‖x‖ ^ 2) +
      2 * (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) * deriv ρ (‖x‖ ^ 2) at hL
    rw [hL, hd2, hd1 (‖x‖ ^ 2), finrank_euclideanSpace_fin, mul_zero, zero_add]
    field_simp [hN_ne]
  have hc21 : IsClassicalC21On (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) (Set.Ioo 0 T) u := by
    refine ⟨Metric.isOpen_ball, isOpen_Ioo, fun t _ ↦ (hu_cd t).contDiffOn,
      fun _ _ ↦ contDiffOn_const, ?_, ?_, ?_, ?_⟩
    · exact (continuous_const.sub
        (((continuous_norm.comp continuous_fst).pow 2).div_const _)).continuousOn
    · have hg : (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ gradient (fun y ↦ u y z.2) z.1) =
          fun z ↦ (-(1 : ℝ) / (N : ℝ)) • z.1 := funext fun z ↦ hgrad_u z.2 z.1
      rw [hg]
      exact ((continuous_const (y := -(1 : ℝ) / (N : ℝ))).smul continuous_fst).continuousOn
    · have hf2 : (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦
          fderiv ℝ (fun y ↦ fderiv ℝ (fun w ↦ u w z.2) y) z.1) =
          fun z ↦ fderiv ℝ (fun y ↦ fderiv ℝ (fun w ↦ u w 0) y) z.1 := rfl
      rw [hf2]
      exact ((((hu_cd 0).fderiv_right (by norm_num)).continuous_fderiv one_ne_zero).comp
        continuous_fst).continuousOn
    · have hd : (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ deriv (u z.1) z.2) = fun _ ↦ 0 := by
        ext z; simp [u]
      rw [hd]
      exact continuousOn_const
  have hu_gt1 : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
      ∀ t ∈ Set.Ioo 0 T, 1 < u x t := by
    intro x hx t _
    have hxn : ‖x‖ < 1 := by simpa [dist_zero_right] using hx
    have hx2 : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
    have hdiv : ‖x‖ ^ 2 / (2 * (N : ℝ)) < 1 := by
      rw [div_lt_one (by positivity)]
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    dsimp [u]
    linarith
  refine ⟨hf_cont, hf_lim, ⟨hc21, fun x hx t ht ↦ (hu_gt1 x hx t ht).le.trans' zero_le_one,
    fun x hx t ht ↦ ?_⟩, hu_gt1, fun x hx hx0 ↦ ?_⟩
  · have hdt : deriv (u x) t = 0 := by simp [u]
    rw [hdt, hΔ_u t x, zero_sub, neg_neg]
    have hle2 : u x t ≤ 2 := by
      dsimp [u]
      linarith [div_nonneg (sq_nonneg ‖x‖) (by positivity : 0 ≤ 2 * (N : ℝ))]
    have hmax1 : max (2 - u x t) 0 = ‖x‖ ^ 2 / (2 * (N : ℝ)) := by
      rw [max_eq_left (sub_nonneg.mpr hle2)]
      dsimp [u]; ring
    have hmax2 : max (u x t - 2) 0 = 0 := max_eq_right (sub_nonpos.mpr hle2)
    have hgradn : ‖gradient (fun y ↦ u y t) x‖ = ‖x‖ / (N : ℝ) := by
      rw [hgrad_u t x, norm_smul, Real.norm_eq_abs, abs_div, abs_neg, abs_one,
        abs_of_pos hN_pos, one_div, inv_mul_eq_div]
    have hnorm2 : 2 / (N : ℝ) * (‖x‖ ^ 2 / (2 * (N : ℝ))) = (‖x‖ / (N : ℝ)) ^ 2 := by
      field_simp [hN_ne]
    dsimp [f]
    rw [hmax1, hmax2, Real.zero_rpow (zero_lt_one.trans hp).ne', add_zero, hgradn, hnorm2,
      ← Real.rpow_natCast (‖x‖ / (N : ℝ)) 2,
      ← Real.rpow_mul (div_nonneg (norm_nonneg x) hN_pos.le)]
    have hexp : ((2 : ℕ) : ℝ) * (q / 2) = q := by norm_num; ring
    rw [hexp]
    ring
  · rw [hgrad_u 0 x]
    exact smul_ne_zero (div_ne_zero (by norm_num) hN_ne) hx0

end NonVacuity

end Papers.arxiv_2408_02893
