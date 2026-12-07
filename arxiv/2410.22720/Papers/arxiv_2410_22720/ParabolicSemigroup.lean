module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyi Wei, Yangshuai Wang, Kai Jiang, Lei
   Zhang, "Amplitude Expansion Phase Field Crystal (APFC) Modeling based Efficient Dislocation
   Simulations using Fourier Pseudospectral Method", arXiv:2410.22720 (v3),
   https://arxiv.org/abs/2410.22720, DOI: https://doi.org/10.1007/s10915-026-03376-8. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Eval
public import Papers.arxiv_2410_22720.WienerAlgebra
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Complex-Time Parabolic Duhamel Semigroup and Picard Fixed Point for APFC

Wirtinger multivariate polynomial symmetry models (instantiated unconditionally for the 2D
triangular and 3D BCC lattices), complex right half-disk Duhamel integral operators, Riemann-sum
holomorphicity, and explicit Picard iteration in exponentially weighted Wiener spaces `ℓ¹_σ(ℤ^d)`
constructing short-time holomorphic Fourier mode trajectories for the fourth-order parabolic APFC
system under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_22720.wirtingerAssign`, `PolynomialSymmetry`, `polynomialSymmetry_tri`,
  `polynomialSymmetry_bcc`, `polynomialSymmetry_of_symVarDeriv_zero`: polynomial Wirtinger
  representation of `δf^s / δη_j*` and concrete lattice instances.
- `Papers.arxiv_2410_22720.apfcDecayRate`, `halfDisk`, `openHalfDisk`: fourth-order linear APFC
  Fourier symbol `‖k‖² (B₀ + Bₓ ς_k(m)²)` and complex right half-disk domains.
- `Papers.arxiv_2410_22720.exists_apfc_holomorphic_modes`: short-time existence of holomorphic
  complex-time Fourier mode trajectories with uniform `ℓ¹_σ(ℤ^d)` bounds and classical real-time
  evolution on `[0, T_*)`.

## Source correspondence

- `sec:APFC Model`, `thm:analytic`, and `ex` (`template.tex`, lines 234-321): Duhamel mild/classical
  formulation of Eq. (`eqn:apfcdynamics`) on periodic real-analytic amplitude fields for general
  polynomial crystal symmetries, 2D triangular symmetry, and 3D BCC symmetry.
-/

public section

namespace Papers.arxiv_2410_22720

open scoped InnerProductSpace Laplacian NNReal ENNReal
open NumericalAnalysis

/-! ### Section 1: Wirtinger Polynomial Symmetries and Concrete Lattice Instances -/

/-- Wirtinger variable assignment `(l, false) ↦ z_l`, `(l, true) ↦ conj(z_l)`. -/
noncomputable def wirtingerAssign {M : ℕ} (z : Fin M → ℂ) : Fin M × Bool → ℂ :=
  fun lb ↦ if lb.2 then starRingEnd ℂ (z lb.1) else z lb.1

theorem wirtingerAssign_def {M : ℕ} (z : Fin M → ℂ) :
    wirtingerAssign z = fun lb ↦ if lb.2 then starRingEnd ℂ (z lb.1) else z lb.1 := by rfl

@[simp] theorem wirtingerAssign_false {M : ℕ} (z : Fin M → ℂ) (l : Fin M) :
    wirtingerAssign z (l, false) = z l := by rfl

@[simp] theorem wirtingerAssign_true {M : ℕ} (z : Fin M → ℂ) (l : Fin M) :
    wirtingerAssign z (l, true) = starRingEnd ℂ (z l) := by rfl

/-- Structural polynomial symmetry condition: the Wirtinger variational derivatives
`δf^s / δη_j*` are represented by complex multivariate polynomials in `(η, η*)`. -/
def PolynomialSymmetry (p : PfcCoefficients) {d M : ℕ} (S : CrystalSymmetry d M) : Prop :=
  ∃ P : Fin M → MvPolynomial (Fin M × Bool) ℂ,
    ∀ (j : Fin M) (z : Fin M → ℂ),
      S.symVarDeriv p j z = MvPolynomial.eval (wirtingerAssign z) (P j)

theorem polynomialSymmetry_def (p : PfcCoefficients) {d M : ℕ} (S : CrystalSymmetry d M) :
    PolynomialSymmetry p S = ∃ P : Fin M → MvPolynomial (Fin M × Bool) ℂ,
      ∀ (j : Fin M) (z : Fin M → ℂ),
        S.symVarDeriv p j z = MvPolynomial.eval (wirtingerAssign z) (P j) := by rfl

@[simp] theorem polynomialSymmetry_iff (p : PfcCoefficients) {d M : ℕ} (S : CrystalSymmetry d M) :
    PolynomialSymmetry p S ↔ ∃ P : Fin M → MvPolynomial (Fin M × Bool) ℂ,
      ∀ (j : Fin M) (z : Fin M → ℂ),
        S.symVarDeriv p j z = MvPolynomial.eval (wirtingerAssign z) (P j) := by rfl

/-- Unconditional polynomial-symmetry instance for the 2D triangular lattice (`M = 3`). -/
theorem polynomialSymmetry_tri (p : PfcCoefficients) :
    PolynomialSymmetry p triCrystalSymmetry := by
  refine ⟨fun j ↦ MvPolynomial.C (-2 * (p.gamma : ℂ)) *
    ∏ i ∈ Finset.univ.erase j, MvPolynomial.X (i, true), fun j z ↦ ?_⟩
  simp [triCrystalSymmetry_symVarDeriv]

/-- Unconditional polynomial-symmetry instance for the 3D BCC lattice (`M = 6`). -/
theorem polynomialSymmetry_bcc (p : PfcCoefficients) :
    PolynomialSymmetry p bccCrystalSymmetry := by
  let x : Fin 6 → MvPolynomial (Fin 6 × Bool) ℂ := fun i ↦ MvPolynomial.X (i, false)
  let cx : Fin 6 → MvPolynomial (Fin 6 × Bool) ℂ := fun i ↦ MvPolynomial.X (i, true)
  let cg : MvPolynomial (Fin 6 × Bool) ℂ := MvPolynomial.C (-2 * (p.gamma : ℂ))
  let cv : MvPolynomial (Fin 6 × Bool) ℂ := MvPolynomial.C (6 * (p.coeffV : ℂ))
  refine ⟨fun j ↦ match j with
    | 0 => cg * (x 2 * cx 5 + x 1 * x 3) + cv * (x 2 * x 3 * x 4 + x 1 * cx 4 * cx 5)
    | 1 => cg * (x 0 * cx 3 + x 2 * x 4) + cv * (x 0 * x 4 * x 5 + x 2 * cx 5 * cx 3)
    | 2 => cg * (x 1 * cx 4 + x 0 * x 5) + cv * (x 1 * x 5 * x 3 + x 0 * cx 3 * cx 4)
    | 3 => cg * (cx 4 * cx 5 + x 0 * cx 1) + cv * (x 0 * cx 2 * cx 4 + x 2 * cx 1 * cx 5)
    | 4 => cg * (cx 5 * cx 3 + x 1 * cx 2) + cv * (x 1 * cx 0 * cx 5 + x 0 * cx 2 * cx 3)
    | 5 => cg * (cx 3 * cx 4 + x 2 * cx 0) + cv * (x 2 * cx 1 * cx 3 + x 1 * cx 0 * cx 4),
    fun j z ↦ by fin_cases j <;> simp [x, cx, cg, cv]⟩

/-- Any symmetry model with vanishing `symVarDeriv` satisfies `PolynomialSymmetry`. -/
theorem polynomialSymmetry_of_symVarDeriv_zero {p : PfcCoefficients} {d M : ℕ}
    {S : CrystalSymmetry d M} (h0 : ∀ j z, S.symVarDeriv p j z = 0) :
    PolynomialSymmetry p S := ⟨0, fun j z ↦ by simp [h0 j z]⟩

/-! ### Section 2: Complex Right Half-Disk and Duhamel Semigroup Operator -/

/-- Fourth-order linear APFC damping rate `μ_{k, m} = ‖k‖² (B₀ + Bₓ ς_k(m)²)` on mode `m`. -/
noncomputable def apfcDecayRate (p : PfcCoefficients) {d : ℕ}
    (k : EuclideanSpace ℝ (Fin d)) (m : Fin d → ℤ) : ℝ :=
  ‖k‖ ^ 2 * (p.bZero + p.bX * apfcSigmaSymbol k m ^ 2)

theorem apfcDecayRate_def (p : PfcCoefficients) {d : ℕ}
    (k : EuclideanSpace ℝ (Fin d)) (m : Fin d → ℤ) :
    apfcDecayRate p k m = ‖k‖ ^ 2 * (p.bZero + p.bX * apfcSigmaSymbol k m ^ 2) := by rfl

@[simp] theorem apfcDecayRate_apply (p : PfcCoefficients) {d : ℕ}
    (k : EuclideanSpace ℝ (Fin d)) (m : Fin d → ℤ) :
    apfcDecayRate p k m = ‖k‖ ^ 2 * (p.bZero + p.bX * apfcSigmaSymbol k m ^ 2) := by rfl

theorem neg_norm_sq_mul_abs_le_apfcDecayRate {p : PfcCoefficients} (hbX : 0 ≤ p.bX) {d : ℕ}
    (k : EuclideanSpace ℝ (Fin d)) (m : Fin d → ℤ) :
    -(‖k‖ ^ 2 * |p.bZero|) ≤ apfcDecayRate p k m := by
  rw [apfcDecayRate_apply]
  nlinarith [neg_abs_le p.bZero, mul_nonneg hbX (sq_nonneg (apfcSigmaSymbol k m)), sq_nonneg ‖k‖]

/-- Closed complex right half-disk `{τ ∈ ℂ | 0 ≤ Re τ ∧ ‖τ‖ ≤ T}`. -/
def halfDisk (T : ℝ) : Set ℂ := {τ : ℂ | 0 ≤ τ.re ∧ ‖τ‖ ≤ T}

theorem halfDisk_def (T : ℝ) : halfDisk T = {τ : ℂ | 0 ≤ τ.re ∧ ‖τ‖ ≤ T} := by rfl

@[simp] theorem mem_halfDisk_iff {T : ℝ} {τ : ℂ} :
    τ ∈ halfDisk T ↔ 0 ≤ τ.re ∧ ‖τ‖ ≤ T := by rfl

/-- Open complex right half-disk `{τ ∈ ℂ | 0 < Re τ ∧ ‖τ‖ < T}`. -/
def openHalfDisk (T : ℝ) : Set ℂ := {τ : ℂ | 0 < τ.re ∧ ‖τ‖ < T}

theorem openHalfDisk_def (T : ℝ) : openHalfDisk T = {τ : ℂ | 0 < τ.re ∧ ‖τ‖ < T} := by rfl

@[simp] theorem mem_openHalfDisk_iff {T : ℝ} {τ : ℂ} :
    τ ∈ openHalfDisk T ↔ 0 < τ.re ∧ ‖τ‖ < T := by rfl

theorem openHalfDisk_subset_halfDisk (T : ℝ) : openHalfDisk T ⊆ halfDisk T :=
  fun _ h ↦ ⟨h.1.le, h.2.le⟩

theorem isOpen_openHalfDisk (T : ℝ) : IsOpen (openHalfDisk T) :=
  (isOpen_Ioi.preimage Complex.continuous_re).inter (isOpen_Iio.preimage continuous_norm)

theorem isCompact_halfDisk (T : ℝ) : IsCompact (halfDisk T) := by
  have heq : halfDisk T = Metric.closedBall (0 : ℂ) T ∩ {τ : ℂ | 0 ≤ τ.re} := by
    ext τ; simp [halfDisk, Metric.mem_closedBall, dist_zero_right, and_comm]
  exact heq ▸ (isCompact_closedBall (0 : ℂ) T).inter_right
    (isClosed_Ici.preimage Complex.continuous_re)

theorem ofReal_mem_halfDisk {T t : ℝ} (ht : t ∈ Set.Icc 0 T) : (t : ℂ) ∈ halfDisk T := by
  refine ⟨by simpa using ht.1, ?_⟩
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]; exact ht.2

theorem ofReal_mem_openHalfDisk {T t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    (t : ℂ) ∈ openHalfDisk T := by
  refine ⟨by simpa using ht.1, ?_⟩
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]; exact ht.2

private lemma mul_ofReal_mem_halfDisk {T : ℝ} {τ : ℂ} (hτ : τ ∈ halfDisk T)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : (s : ℂ) * τ ∈ halfDisk T := by
  refine ⟨by simpa [Complex.mul_re] using mul_nonneg hs.1 hτ.1, ?_⟩
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
  exact (mul_le_mul hs.2 hτ.2 (norm_nonneg _) zero_le_one).trans_eq (one_mul T)

private lemma mul_ofReal_mem_openHalfDisk {T : ℝ} {τ : ℂ} (hτ : τ ∈ openHalfDisk T)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) : (s : ℂ) * τ ∈ openHalfDisk T := by
  have hT_pos : 0 < T := lt_of_le_of_lt (norm_nonneg τ) hτ.2
  refine ⟨by simpa [Complex.mul_re] using mul_pos hs.1 hτ.1, ?_⟩
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs.1]
  exact (mul_le_mul_of_nonneg_left hτ.2.le hs.1.le).trans_lt
    ((mul_lt_mul_of_pos_right hs.2 hT_pos).trans_eq (one_mul T))

private lemma norm_exp_neg_mul_halfDisk_le {T μ A : ℝ} (hA : 0 ≤ A) (hμ : -A ≤ μ)
    {τ : ℂ} (hτ : τ ∈ halfDisk T) :
    ‖Complex.exp (-(μ : ℂ) * τ)‖ ≤ Real.exp (A * T) := by
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  have hre : (-(μ : ℂ) * τ).re = -μ * τ.re := by simp [Complex.mul_re]
  rw [hre]
  exact (mul_le_mul_of_nonneg_right (by linarith) hτ.1).trans
    (mul_le_mul_of_nonneg_left ((Complex.re_le_norm τ).trans hτ.2) hA)

private noncomputable def duhamelOp (μ : ℝ) (g : ℂ → ℂ) (τ : ℂ) : ℂ :=
  τ * ∫ s in (0 : ℝ)..1, Complex.exp (-(μ : ℂ) * ((1 - s : ℝ) : ℂ) * τ) * g ((s : ℂ) * τ)

private lemma continuousOn_duhamelOp {T : ℝ} (μ : ℝ) {g : ℂ → ℂ}
    (hg : ContinuousOn g (halfDisk T)) :
    ContinuousOn (duhamelOp μ g) (halfDisk T) := by
  let clamp : ℝ → ℝ := fun s ↦ max 0 (min 1 s)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ s : ℝ, clamp s ∈ Set.Icc (0 : ℝ) 1 := fun s ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hclamp_id : ∀ s ∈ Set.Icc (0 : ℝ) 1, clamp s = s := fun s hs ↦ by
    simp [clamp, min_eq_right hs.2, max_eq_right hs.1]
  let F : halfDisk T → ℝ → ℂ := fun x s ↦
    Complex.exp (-(μ : ℂ) * ((1 - clamp s : ℝ) : ℂ) * x.1) * g ((clamp s : ℂ) * x.1)
  have hF_cont : Continuous F.uncurry := by
    refine Continuous.mul ?_ ?_
    · refine Complex.continuous_exp.comp (Continuous.mul ?_ continuous_subtype_val.fst')
      exact continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.sub (hclamp_cont.comp continuous_snd)))
    · exact hg.comp_continuous ((Complex.continuous_ofReal.comp
        (hclamp_cont.comp continuous_snd)).mul (continuous_subtype_val.comp continuous_fst))
        fun p ↦ mul_ofReal_mem_halfDisk p.1.2 (hclamp_mem p.2)
  have hint_cont : Continuous (fun x : halfDisk T ↦ ∫ s in (0 : ℝ)..1, F x s) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF_cont 0 1
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_subtype_val.mul (hint_cont.congr fun x ↦ ?_)
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at hs
  simp only [F, hclamp_id s hs]

private lemma norm_duhamelOp_le {T μ A B : ℝ} (hT : 0 ≤ T) (hA : 0 ≤ A) (hμ : -A ≤ μ)
    {g : ℂ → ℂ} (hbd : ∀ τ ∈ halfDisk T, ‖g τ‖ ≤ B) {τ : ℂ} (hτ : τ ∈ halfDisk T) :
    ‖duhamelOp μ g τ‖ ≤ T * Real.exp (A * T) * B := by
  rw [duhamelOp, norm_mul]
  have hint_le : ‖∫ s in (0 : ℝ)..1,
      Complex.exp (-(μ : ℂ) * ((1 - s : ℝ) : ℂ) * τ) * g ((s : ℂ) * τ)‖ ≤
      Real.exp (A * T) * B := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun s : ℝ ↦ Complex.exp (-(μ : ℂ) * ((1 - s : ℝ) : ℂ) * τ) * g ((s : ℂ) * τ))
      (C := Real.exp (A * T) * B) fun s hs ↦ ?_
    · simpa using h
    · rw [Set.uIoc_of_le zero_le_one] at hs
      have hs_icc : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
      have h1s_icc : 1 - s ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      rw [norm_mul, mul_assoc]
      exact mul_le_mul (norm_exp_neg_mul_halfDisk_le hA hμ (mul_ofReal_mem_halfDisk hτ h1s_icc))
        (hbd _ (mul_ofReal_mem_halfDisk hτ hs_icc)) (norm_nonneg _) (Real.exp_nonneg _)
  exact (mul_le_mul hτ.2 hint_le (norm_nonneg _) hT).trans_eq (by ring)

private lemma duhamelOp_sub {T : ℝ} (μ : ℝ) {g₁ g₂ : ℂ → ℂ}
    (hg₁ : ContinuousOn g₁ (halfDisk T)) (hg₂ : ContinuousOn g₂ (halfDisk T))
    {τ : ℂ} (hτ : τ ∈ halfDisk T) :
    duhamelOp μ g₁ τ - duhamelOp μ g₂ τ = duhamelOp μ (g₁ - g₂) τ := by
  simp only [duhamelOp, Pi.sub_apply, ← mul_sub]
  congr 1
  have hc1 : ContinuousOn (fun s : ℝ ↦
      Complex.exp (-(μ : ℂ) * ((1 - s : ℝ) : ℂ) * τ) * g₁ ((s : ℂ) * τ)) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact ContinuousOn.mul (by fun_prop) (hg₁.comp (by fun_prop) fun _ hs ↦
      mul_ofReal_mem_halfDisk hτ hs)
  have hc2 : ContinuousOn (fun s : ℝ ↦
      Complex.exp (-(μ : ℂ) * ((1 - s : ℝ) : ℂ) * τ) * g₂ ((s : ℂ) * τ)) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact ContinuousOn.mul (by fun_prop) (hg₂.comp (by fun_prop) fun _ hs ↦
      mul_ofReal_mem_halfDisk hτ hs)
  rw [← intervalIntegral.integral_sub hc1.intervalIntegrable hc2.intervalIntegrable]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

private lemma differentiableOn_duhamelOp {T : ℝ} (μ : ℝ) {g : ℂ → ℂ}
    (hg_cont : ContinuousOn g (halfDisk T))
    (hg_diff : DifferentiableOn ℂ g (openHalfDisk T)) :
    DifferentiableOn ℂ (duhamelOp μ g) (openHalfDisk T) := by
  let H : ℂ × ℝ → ℂ := fun p ↦
    Complex.exp (-(μ : ℂ) * ((1 - p.2 : ℝ) : ℂ) * p.1) * g ((p.2 : ℂ) * p.1)
  have hH_cont : ContinuousOn H (halfDisk T ×ˢ Set.Icc (0 : ℝ) 1) := by
    refine ContinuousOn.mul ?_ ?_
    · exact (Complex.continuous_exp.comp (Continuous.mul (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.sub continuous_snd)))
        continuous_fst)).continuousOn
    · exact hg_cont.comp ((Complex.continuous_ofReal.comp continuous_snd).mul
        continuous_fst).continuousOn fun p hp ↦ mul_ofReal_mem_halfDisk hp.1 hp.2
  have hH_uc : UniformContinuousOn H (halfDisk T ×ˢ Set.Icc (0 : ℝ) 1) :=
    ((isCompact_halfDisk T).prod isCompact_Icc).uniformContinuousOn_of_continuous hH_cont
  let midPt : ℕ → ℕ → ℝ := fun n k ↦ ((k : ℝ) + 1 / 2) / ((n + 1 : ℕ) : ℝ)
  have hmid_oo : ∀ n k, k < n + 1 → midPt n k ∈ Set.Ioo (0 : ℝ) 1 := by
    intro n k hk
    have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    refine ⟨div_pos (by positivity) hn, (div_lt_one hn).mpr ?_⟩
    have hk' : (k : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hk
    linarith
  let Rsum : ℕ → ℂ → ℂ := fun n τ ↦
    ∑ k ∈ Finset.range (n + 1), (((n + 1 : ℕ) : ℂ))⁻¹ * H (τ, midPt n k)
  have hR_diff : ∀ n : ℕ, DifferentiableOn ℂ (Rsum n) (openHalfDisk T) := by
    intro n
    refine DifferentiableOn.fun_sum fun k hk ↦ DifferentiableOn.const_mul ?_ _
    have hs := hmid_oo n k (Finset.mem_range.mp hk)
    refine DifferentiableOn.mul ?_ ?_
    · exact (((differentiable_id (𝕜 := ℂ)).const_mul
        (-(μ : ℂ) * ((1 - midPt n k : ℝ) : ℂ))).cexp).differentiableOn
    · exact hg_diff.comp ((differentiable_id (𝕜 := ℂ)).const_mul
        (midPt n k : ℂ)).differentiableOn fun _ hτ ↦ mul_ofReal_mem_openHalfDisk hτ hs
  have hR_unif : TendstoUniformlyOn Rsum (fun τ ↦ ∫ s in (0 : ℝ)..1, H (τ, s))
      Filter.atTop (halfDisk T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    rw [Metric.uniformContinuousOn_iff] at hH_uc
    obtain ⟨δ, hδ, huc⟩ := hH_uc (ε / 2) (half_pos hε)
    refine Filter.eventually_atTop.mpr ⟨⌈δ⁻¹⌉₊, fun n hn τ hτ ↦ ?_⟩
    let N : ℝ := ((n + 1 : ℕ) : ℝ)
    have hN_pos : 0 < N := by positivity
    have hinv_lt : N⁻¹ < δ := by
      have h1 : δ⁻¹ < N :=
        lt_of_le_of_lt (Nat.le_ceil _) (Nat.cast_lt.mpr (Nat.lt_succ_of_le hn))
      exact (inv_lt_comm₀ hδ hN_pos).mp h1
    let grid : ℕ → ℝ := fun k ↦ (k : ℝ) / N
    have hgrid_le : ∀ k : ℕ, grid k ≤ grid (k + 1) := fun k ↦
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ k)) hN_pos.le
    have hsub_icc : ∀ k, k < n + 1 → Set.uIcc (grid k) (grid (k + 1)) ⊆ Set.Icc 0 1 := by
      intro k hk
      rw [Set.uIcc_of_le (hgrid_le k)]
      exact fun s hs ↦ ⟨le_trans (div_nonneg (Nat.cast_nonneg k) hN_pos.le) hs.1,
        hs.2.trans ((div_le_one hN_pos).mpr (Nat.cast_le.mpr hk))⟩
    have hH_tau_cont : ContinuousOn (fun s ↦ H (τ, s)) (Set.Icc 0 1) :=
      hH_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun s hs ↦ ⟨hτ, hs⟩
    have hadj := intervalIntegral.sum_integral_adjacent_intervals (a := grid) (n := n + 1)
      (μ := MeasureTheory.volume) (f := fun s ↦ H (τ, s)) fun k hk ↦
        (hH_tau_cont.mono (hsub_icc k hk)).intervalIntegrable
    have hg0 : grid 0 = 0 := by simp [grid]
    have hgN : grid (n + 1) = 1 := div_self hN_pos.ne'
    rw [hg0, hgN] at hadj
    have hterm_eq : ∀ k ∈ Finset.range (n + 1),
        (((n + 1 : ℕ) : ℂ))⁻¹ * H (τ, midPt n k) =
          ∫ s in grid k..grid (k + 1), H (τ, midPt n k) := by
      intro k _
      rw [intervalIntegral.integral_const, Complex.real_smul]
      have hlen : grid (k + 1) - grid k = N⁻¹ := by
        simp only [grid, Nat.cast_add, Nat.cast_one]; ring
      rw [hlen]; push_cast [N]; rfl
    rw [dist_comm, dist_eq_norm]
    have hdiff_eq : Rsum n τ - (∫ s in (0 : ℝ)..1, H (τ, s)) =
        ∑ k ∈ Finset.range (n + 1), ((∫ s in grid k..grid (k + 1), H (τ, midPt n k)) -
          (∫ s in grid k..grid (k + 1), H (τ, s))) := by
      dsimp only [Rsum]; rw [← hadj, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k hk ↦ by rw [hterm_eq k hk]
    rw [hdiff_eq]
    refine (norm_sum_le _ _).trans_lt ((Finset.sum_le_sum (g := fun _ ↦ N⁻¹ * (ε / 2))
      fun k hk ↦ ?_).trans_lt ?_)
    · have hk_lt := Finset.mem_range.mp hk
      rw [← intervalIntegral.integral_sub intervalIntegrable_const
        ((hH_tau_cont.mono (hsub_icc k hk_lt)).intervalIntegrable)]
      have hlen : |grid (k + 1) - grid k| = N⁻¹ := by
        have h1 : grid (k + 1) - grid k = N⁻¹ := by
          simp only [grid, Nat.cast_add, Nat.cast_one]; ring
        rw [h1, abs_of_pos (inv_pos.mpr hN_pos)]
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := grid k)
        (b := grid (k + 1)) (f := fun s : ℝ ↦ H (τ, midPt n k) - H (τ, s)) (C := ε / 2)
        fun s hs ↦ ?_
      · rw [hlen, mul_comm] at h; exact h
      · have hs_icc : s ∈ Set.Icc (0 : ℝ) 1 := (hsub_icc k hk_lt) (Set.uIoc_subset_uIcc hs)
        rw [Set.uIoc_of_le (hgrid_le k)] at hs
        have hmid_icc : midPt n k ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨(hmid_oo n k hk_lt).1.le, (hmid_oo n k hk_lt).2.le⟩
        have hdist_lt : dist (τ, midPt n k) (τ, s) < δ := by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
          have hs1 : (k : ℝ) / N ≤ s := hs.1.le
          have hs2 : s ≤ ((k : ℝ) + 1) / N := by simpa [grid] using hs.2
          have habs : |midPt n k - s| ≤ N⁻¹ / 2 := by
            rw [abs_le]
            have hdiv1 : ((k : ℝ) + 1 / 2) / N - ((k : ℝ) + 1) / N = -(N⁻¹ / 2) := by ring
            have hdiv2 : ((k : ℝ) + 1 / 2) / N - (k : ℝ) / N = N⁻¹ / 2 := by ring
            change -(N⁻¹ / 2) ≤ ((k : ℝ) + 1 / 2) / N - s ∧
              ((k : ℝ) + 1 / 2) / N - s ≤ N⁻¹ / 2
            constructor <;> linarith
          linarith [inv_pos.mpr hN_pos]
        rw [← dist_eq_norm]
        exact (huc (τ, midPt n k) ⟨hτ, hmid_icc⟩ (τ, s) ⟨hτ, hs_icc⟩ hdist_lt).le
    · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have heq_half : ((n + 1 : ℕ) : ℝ) * (N⁻¹ * (ε / 2)) = ε / 2 := by
        change N * (N⁻¹ * (ε / 2)) = ε / 2; field_simp [hN_pos.ne']
      rw [heq_half]
      exact half_lt_self hε
  have hint_diff : DifferentiableOn ℂ (fun τ ↦ ∫ s in (0 : ℝ)..1, H (τ, s)) (openHalfDisk T) :=
    ((hR_unif.mono (openHalfDisk_subset_halfDisk T)).tendstoLocallyUniformlyOn).differentiableOn
      (Filter.Eventually.of_forall hR_diff) (isOpen_openHalfDisk T)
  exact differentiableOn_id.mul hint_diff

private lemma duhamelOp_ofReal_eq (μ : ℝ) (g : ℂ → ℂ) (t : ℝ) :
    duhamelOp μ g (t : ℂ) =
      Complex.exp (-(μ : ℂ) * (t : ℂ)) *
        ∫ u in (0 : ℝ)..t, Complex.exp ((μ : ℂ) * (u : ℂ)) * g (u : ℂ) := by
  let f : ℝ → ℂ := fun u ↦ Complex.exp (-(μ : ℂ) * ((t - u : ℝ) : ℂ)) * g (u : ℂ)
  have hcomp := intervalIntegral.smul_integral_comp_mul_right (a := (0 : ℝ)) (b := 1) (f := f) t
  rw [zero_mul, one_mul, Complex.real_smul] at hcomp
  have hlhs : duhamelOp μ g (t : ℂ) = (t : ℂ) * ∫ s in (0 : ℝ)..1, f (s * t) := by
    rw [duhamelOp]; congr 1
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp only [f]
    congr 1
    · congr 1; push_cast; ring
    · push_cast; rfl
  rw [hlhs, hcomp, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  simp only [f, ← mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

private lemma hasDerivWithinAt_duhamelOp_ofReal {T : ℝ} (hT : 0 < T) (μ : ℝ) {g : ℂ → ℂ}
    (hg : ContinuousOn g (halfDisk T)) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun s : ℝ ↦ duhamelOp μ g (s : ℂ))
      (-(μ : ℂ) * duhamelOp μ g (t : ℂ) + g (t : ℂ)) (Set.Icc 0 T) t := by
  let clamp : ℝ → ℝ := fun u ↦ max 0 (min T u)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ u : ℝ, clamp u ∈ Set.Icc 0 T := fun u ↦
    ⟨le_max_left _ _, max_le hT.le (min_le_left _ _)⟩
  have hclamp_id : ∀ u ∈ Set.Icc 0 T, clamp u = u := fun u hu ↦ by
    simp [clamp, min_eq_right hu.2, max_eq_right hu.1]
  let fc : ℝ → ℂ := fun u ↦ Complex.exp ((μ : ℂ) * (u : ℂ)) * g ((clamp u : ℝ) : ℂ)
  have hfc_cont : Continuous fc :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      (hg.comp_continuous (Complex.continuous_ofReal.comp hclamp_cont) fun u ↦
        ofReal_mem_halfDisk (hclamp_mem u))
  have hint_deriv : HasDerivAt (fun s : ℝ ↦ ∫ u in (0 : ℝ)..s, fc u) (fc t) t :=
    intervalIntegral.integral_hasDerivAt_right (hfc_cont.intervalIntegrable _ _)
      hfc_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hfc_cont.continuousAt
  have hexp_deriv : HasDerivAt (fun s : ℝ ↦ Complex.exp (-(μ : ℂ) * (s : ℂ)))
      (-(μ : ℂ) * Complex.exp (-(μ : ℂ) * (t : ℂ))) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ -(μ : ℂ) * (s : ℂ)) (-(μ : ℂ)) t := by
      simpa [mul_one] using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-(μ : ℂ))
    exact (h1.cexp).congr_deriv (mul_comm _ _)
  have hprod : HasDerivWithinAt
      (fun s : ℝ ↦ Complex.exp (-(μ : ℂ) * (s : ℂ)) * ∫ u in (0 : ℝ)..s, fc u)
      ((-(μ : ℂ) * Complex.exp (-(μ : ℂ) * (t : ℂ))) * (∫ u in (0 : ℝ)..t, fc u) +
        Complex.exp (-(μ : ℂ) * (t : ℂ)) * fc t) (Set.Icc 0 T) t :=
    (hexp_deriv.mul hint_deriv).hasDerivWithinAt
  have heq_on : ∀ s ∈ Set.Icc 0 T,
      duhamelOp μ g (s : ℂ) = Complex.exp (-(μ : ℂ) * (s : ℂ)) * ∫ u in (0 : ℝ)..s, fc u := by
    intro s hs
    rw [duhamelOp_ofReal_eq]
    congr 1
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le hs.1] at hu
    simp only [fc, hclamp_id u ⟨hu.1, hu.2.trans hs.2⟩]
  have hval : (-(μ : ℂ) * Complex.exp (-(μ : ℂ) * (t : ℂ))) * (∫ u in (0 : ℝ)..t, fc u) +
      Complex.exp (-(μ : ℂ) * (t : ℂ)) * fc t =
      -(μ : ℂ) * duhamelOp μ g (t : ℂ) + g (t : ℂ) := by
    have h2 : Complex.exp (-(μ : ℂ) * (t : ℂ)) * fc t = g (t : ℂ) := by
      simp only [fc, hclamp_id t ht, ← mul_assoc, ← Complex.exp_add]
      have h0 : -(μ : ℂ) * (t : ℂ) + (μ : ℂ) * (t : ℂ) = 0 := by ring
      rw [h0, Complex.exp_zero, one_mul]
    rw [mul_assoc, ← heq_on t ht, h2]
  rw [hval] at hprod
  exact hprod.congr heq_on (heq_on t ht)

/-! ### Section 3: Polynomial Expression Trees and Discrete Mode Majorants -/

private inductive PolyExpr (ι : Type*) : Type _
  | const (c : ℂ)
  | var (v : ι)
  | add (p q : PolyExpr ι)
  | mul (p q : PolyExpr ι)

private noncomputable def evalScalar {ι : Type*} : PolyExpr ι → (ι → ℂ) → ℂ
  | .const c, _ => c
  | .var v, z => z v
  | .add p q, z => evalScalar p z + evalScalar q z
  | .mul p q, z => evalScalar p z * evalScalar q z

private noncomputable def evalMode {d : ℕ} {ι : Type*} :
    PolyExpr ι → (ι → (Fin d → ℤ) → ℂ) → (Fin d → ℤ) → ℂ
  | .const c, _ => modeDelta c
  | .var v, u => u v
  | .add p q, u => evalMode p u + evalMode q u
  | .mul p q, u => modeConv (evalMode p u) (evalMode q u)

private def conjExpr {M : ℕ} : PolyExpr (Fin M × Bool) → PolyExpr (Fin M × Bool)
  | .const c => .const (starRingEnd ℂ c)
  | .var (l, b) => .var (l, !b)
  | .add p q => .add (conjExpr p) (conjExpr q)
  | .mul p q => .mul (conjExpr p) (conjExpr q)

private lemma conjExpr_involutive {M : ℕ} (e : PolyExpr (Fin M × Bool)) :
    conjExpr (conjExpr e) = e := by
  induction e with
  | const c => simp [conjExpr]
  | var v => rcases v with ⟨l, b⟩; simp [conjExpr]
  | add _ _ ihp ihq => simp [conjExpr, ihp, ihq]
  | mul _ _ ihp ihq => simp [conjExpr, ihp, ihq]

private lemma exists_polyExpr_of_mvPolynomial {ι : Type*} (q : MvPolynomial ι ℂ) :
    ∃ e : PolyExpr ι, ∀ z : ι → ℂ, evalScalar e z = MvPolynomial.eval z q := by
  induction q using MvPolynomial.induction_on with
  | C c => exact ⟨.const c, fun _ ↦ by simp [evalScalar]⟩
  | add p₁ p₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨e₁, he₁⟩; rcases ih₂ with ⟨e₂, he₂⟩
    exact ⟨.add e₁ e₂, fun z ↦ by simp [evalScalar, he₁ z, he₂ z]⟩
  | mul_X p v ih =>
    rcases ih with ⟨e, he⟩
    exact ⟨.mul e (.var v), fun z ↦ by simp [evalScalar, he z]⟩

private def RealWiener {d : ℕ} (σ : ℝ) (w : (Fin d → ℤ) → ℝ) : Prop :=
  (∀ m, 0 ≤ w m) ∧ Summable (fun m : Fin d → ℤ ↦ Real.exp (σ * freqL1Norm m) * w m)

private noncomputable def realWienerNorm {d : ℕ} (σ : ℝ) (w : (Fin d → ℤ) → ℝ) : ℝ :=
  ∑' m : Fin d → ℤ, Real.exp (σ * freqL1Norm m) * w m

private lemma realWienerNorm_nonneg {d : ℕ} {σ : ℝ} {w : (Fin d → ℤ) → ℝ}
    (hw : ∀ m, 0 ≤ w m) : 0 ≤ realWienerNorm σ w :=
  tsum_nonneg fun m ↦ mul_nonneg (Real.exp_nonneg _) (hw m)

private lemma wienerSummable_ofReal_of_realWiener {d : ℕ} {σ : ℝ} {w : (Fin d → ℤ) → ℝ}
    (hw : RealWiener σ w) : WienerSummable σ (fun m ↦ (w m : ℂ)) := by
  rw [wienerSummable_iff]
  refine hw.2.congr fun m ↦ ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw.1 m)]

private lemma wienerNorm_ofReal_eq {d : ℕ} {σ : ℝ} {w : (Fin d → ℤ) → ℝ}
    (hw : ∀ m, 0 ≤ w m) : wienerNorm σ (fun m ↦ (w m : ℂ)) = realWienerNorm σ w := by
  rw [wienerNorm_def, realWienerNorm]
  refine tsum_congr fun m ↦ ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw m)]

private def realDelta {d : ℕ} (c : ℝ) (m : Fin d → ℤ) : ℝ :=
  if m = 0 then c else 0

private noncomputable def realConv {d : ℕ} (w₁ w₂ : (Fin d → ℤ) → ℝ) (m : Fin d → ℤ) : ℝ :=
  ∑' n : Fin d → ℤ, w₁ n * w₂ (m - n)

private lemma realWiener_zero {d : ℕ} (σ : ℝ) : RealWiener σ (0 : (Fin d → ℤ) → ℝ) :=
  ⟨fun _ ↦ le_rfl, by simp⟩

private lemma realWienerNorm_zero {d : ℕ} (σ : ℝ) :
    realWienerNorm σ (0 : (Fin d → ℤ) → ℝ) = 0 := by
  simp [realWienerNorm]

private lemma realWiener_realDelta {d : ℕ} (σ : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    RealWiener σ (realDelta c : (Fin d → ℤ) → ℝ) := by
  refine ⟨fun m ↦ by dsimp [realDelta]; split_ifs <;> linarith, ?_⟩
  refine summable_of_ne_finset_zero (s := {0}) fun m hm ↦ ?_
  rw [Finset.mem_singleton] at hm
  simp [realDelta, hm]

private lemma realWienerNorm_realDelta {d : ℕ} (σ : ℝ) (c : ℝ) :
    realWienerNorm σ (realDelta c : (Fin d → ℤ) → ℝ) = c := by
  rw [realWienerNorm, tsum_eq_single 0]
  · simp [realDelta]
  · intro m hm; simp [realDelta, hm]

private lemma realWiener_add {d : ℕ} {σ : ℝ} {w₁ w₂ : (Fin d → ℤ) → ℝ}
    (hw₁ : RealWiener σ w₁) (hw₂ : RealWiener σ w₂) : RealWiener σ (w₁ + w₂) :=
  ⟨fun m ↦ add_nonneg (hw₁.1 m) (hw₂.1 m),
    (hw₁.2.add hw₂.2).congr fun m ↦ by simp [Pi.add_apply, mul_add]⟩

private lemma realWienerNorm_add {d : ℕ} {σ : ℝ} {w₁ w₂ : (Fin d → ℤ) → ℝ}
    (hw₁ : RealWiener σ w₁) (hw₂ : RealWiener σ w₂) :
    realWienerNorm σ (w₁ + w₂) = realWienerNorm σ w₁ + realWienerNorm σ w₂ := by
  simp only [realWienerNorm, Pi.add_apply, mul_add]
  exact hw₁.2.tsum_add hw₂.2

private lemma summable_realConv_term {d : ℕ} {σ : ℝ} (hσ : 0 ≤ σ) {w₁ w₂ : (Fin d → ℤ) → ℝ}
    (hw₁ : RealWiener σ w₁) (hw₂ : RealWiener σ w₂) (m : Fin d → ℤ) :
    Summable (fun n : Fin d → ℤ ↦ w₁ n * w₂ (m - n)) := by
  have h := summable_modeConv_term hσ (wienerSummable_ofReal_of_realWiener hw₁)
    (wienerSummable_ofReal_of_realWiener hw₂) m
  refine h.congr fun n ↦ ?_
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (hw₁.1 n), abs_of_nonneg (hw₂.1 (m - n))]

private lemma realConv_eq_norm_modeConv {d : ℕ} {σ : ℝ} {w₁ w₂ : (Fin d → ℤ) → ℝ}
    (hw₁ : RealWiener σ w₁) (hw₂ : RealWiener σ w₂) (m : Fin d → ℤ) :
    realConv w₁ w₂ m = ‖modeConv (fun n ↦ (w₁ n : ℂ)) (fun n ↦ (w₂ n : ℂ)) m‖ := by
  have hcast : modeConv (fun n ↦ (w₁ n : ℂ)) (fun n ↦ (w₂ n : ℂ)) m =
      ((realConv w₁ w₂ m : ℝ) : ℂ) := by
    rw [modeConv_apply, realConv, Complex.ofReal_tsum]
    exact tsum_congr fun n ↦ by push_cast; rfl
  have hnn : 0 ≤ realConv w₁ w₂ m :=
    tsum_nonneg fun n ↦ mul_nonneg (hw₁.1 n) (hw₂.1 (m - n))
  rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]

private lemma realWiener_realConv {d : ℕ} {σ : ℝ} (hσ : 0 ≤ σ) {w₁ w₂ : (Fin d → ℤ) → ℝ}
    (hw₁ : RealWiener σ w₁) (hw₂ : RealWiener σ w₂) :
    RealWiener σ (realConv w₁ w₂) ∧
      realWienerNorm σ (realConv w₁ w₂) ≤ realWienerNorm σ w₁ * realWienerNorm σ w₂ := by
  have hc1 := wienerSummable_ofReal_of_realWiener hw₁
  have hc2 := wienerSummable_ofReal_of_realWiener hw₂
  have hconv := wienerSummable_iff.mp (wienerSummable_modeConv hσ hc1 hc2)
  have hle := wienerNorm_modeConv_le hσ hc1 hc2
  rw [wienerNorm_ofReal_eq hw₁.1, wienerNorm_ofReal_eq hw₂.1] at hle
  refine ⟨⟨fun m ↦ tsum_nonneg fun n ↦ mul_nonneg (hw₁.1 n) (hw₂.1 (m - n)),
    hconv.congr fun m ↦ by rw [← realConv_eq_norm_modeConv hw₁ hw₂ m]⟩, le_trans ?_ hle⟩
  rw [realWienerNorm, wienerNorm_def]
  exact le_of_eq (tsum_congr fun m ↦ by rw [realConv_eq_norm_modeConv hw₁ hw₂ m])

private noncomputable def polyMaj {d : ℕ} {ι : Type*} :
    PolyExpr ι → (ι → (Fin d → ℤ) → ℝ) → (Fin d → ℤ) → ℝ
  | .const c, _ => realDelta ‖c‖
  | .var v, w => w v
  | .add p q, w => polyMaj p w + polyMaj q w
  | .mul p q, w => realConv (polyMaj p w) (polyMaj q w)

private noncomputable def polyDiffMaj {d : ℕ} {ι : Type*} :
    PolyExpr ι → (ι → (Fin d → ℤ) → ℝ) → (ι → (Fin d → ℤ) → ℝ) →
      (ι → (Fin d → ℤ) → ℝ) → (Fin d → ℤ) → ℝ
  | .const _, _, _, _ => 0
  | .var v, _, _, dw => dw v
  | .add p q, w₁, w₂, dw => polyDiffMaj p w₁ w₂ dw + polyDiffMaj q w₁ w₂ dw
  | .mul p q, w₁, w₂, dw =>
      realConv (polyDiffMaj p w₁ w₂ dw) (polyMaj q w₁) +
        realConv (polyMaj p w₂) (polyDiffMaj q w₁ w₂ dw)

private noncomputable def polyBound {ι : Type*} : PolyExpr ι → ℝ → ℝ
  | .const c, _ => ‖c‖
  | .var _, R => R
  | .add p q, R => polyBound p R + polyBound q R
  | .mul p q, R => polyBound p R * polyBound q R

private noncomputable def polyLip {ι : Type*} : PolyExpr ι → ℝ → ℝ
  | .const _, _ => 0
  | .var _, _ => 1
  | .add p q, R => polyLip p R + polyLip q R
  | .mul p q, R => polyLip p R * polyBound q R + polyBound p R * polyLip q R

private lemma polyBound_nonneg {ι : Type*} (e : PolyExpr ι) {R : ℝ} (hR : 0 ≤ R) :
    0 ≤ polyBound e R := by
  induction e with
  | const c => exact norm_nonneg c
  | var _ => exact hR
  | add _ _ ihp ihq => exact add_nonneg ihp ihq
  | mul _ _ ihp ihq => exact mul_nonneg ihp ihq

private lemma polyLip_nonneg {ι : Type*} (e : PolyExpr ι) {R : ℝ} (hR : 0 ≤ R) :
    0 ≤ polyLip e R := by
  induction e with
  | const _ => exact le_rfl
  | var _ => exact zero_le_one
  | add _ _ ihp ihq => exact add_nonneg ihp ihq
  | mul p q ihp ihq =>
    exact add_nonneg (mul_nonneg ihp (polyBound_nonneg q hR))
      (mul_nonneg (polyBound_nonneg p hR) ihq)

private lemma evalMode_wienerSummable_and_fourierEval {d : ℕ} {ι : Type*} {σ : ℝ} (hσ : 0 ≤ σ)
    (e : PolyExpr ι) {u : ι → (Fin d → ℤ) → ℂ} (hu : ∀ v, WienerSummable σ (u v)) :
    WienerSummable σ (evalMode e u) ∧
      ∀ r : EuclideanSpace ℝ (Fin d),
        fourierEval (evalMode e u) r = evalScalar e (fun v ↦ fourierEval (u v) r) := by
  induction e with
  | const c => exact ⟨wienerSummable_modeDelta σ c, fun r ↦ fourierEval_modeDelta c r⟩
  | var v => exact ⟨hu v, fun _ ↦ rfl⟩
  | add p q ihp ihq =>
    exact ⟨ihp.1.add ihq.1, fun r ↦ by
      rw [evalMode, fourierEval_add (ihp.1.summable hσ) (ihq.1.summable hσ) r,
        ihp.2 r, ihq.2 r, evalScalar]⟩
  | mul p q ihp ihq =>
    exact ⟨wienerSummable_modeConv hσ ihp.1 ihq.1, fun r ↦ by
      rw [evalMode, fourierEval_modeConv hσ ihp.1 ihq.1 r, ihp.2 r, ihq.2 r, evalScalar]⟩

private lemma conjNegMode_evalMode {d M : ℕ} (e : PolyExpr (Fin M × Bool))
    {u : (Fin M × Bool) → (Fin d → ℤ) → ℂ}
    (hu : ∀ (l : Fin M) (b : Bool), u (l, !b) = conjNegMode (u (l, b))) :
    conjNegMode (evalMode e u) = evalMode (conjExpr e) u := by
  induction e with
  | const c => exact conjNegMode_modeDelta c
  | var v => rcases v with ⟨l, b⟩; exact (hu l b).symm
  | add p q ihp ihq =>
    ext m
    have hp := congrFun ihp m; have hq := congrFun ihq m
    rw [conjNegMode_apply] at hp hq ⊢
    simp only [evalMode, conjExpr, Pi.add_apply, map_add, hp, hq]
  | mul p q ihp ihq => rw [evalMode, conjNegMode_modeConv, ihp, ihq, conjExpr, evalMode]

private structure HalfDiskBound {d : ℕ} (σ T R : ℝ)
    (u : (Fin d → ℤ) → ℂ → ℂ) (w : (Fin d → ℤ) → ℝ) : Prop where
  wiener : RealWiener σ w
  norm_le : realWienerNorm σ w ≤ R
  cont : ∀ m, ContinuousOn (u m) (halfDisk T)
  diff : ∀ m, DifferentiableOn ℂ (u m) (openHalfDisk T)
  bd : ∀ m, ∀ τ ∈ halfDisk T, ‖u m τ‖ ≤ w m

private lemma halfDiskBound_mono_R {d : ℕ} {σ T R₁ R₂ : ℝ} (hR : R₁ ≤ R₂)
    {u : (Fin d → ℤ) → ℂ → ℂ} {w : (Fin d → ℤ) → ℝ}
    (h : HalfDiskBound σ T R₁ u w) : HalfDiskBound σ T R₂ u w :=
  ⟨h.wiener, h.norm_le.trans hR, h.cont, h.diff, h.bd⟩

private lemma evalMode_halfDiskBound {d : ℕ} {ι : Type*} {σ T R : ℝ}
    (hσ : 0 ≤ σ) (hR : 0 ≤ R) (e : PolyExpr ι)
    {u : ι → (Fin d → ℤ) → ℂ → ℂ} {w : ι → (Fin d → ℤ) → ℝ}
    (hu : ∀ v, HalfDiskBound σ T R (u v) (w v)) :
    HalfDiskBound σ T (polyBound e R)
      (fun m τ ↦ evalMode e (fun v k ↦ u v k τ) m) (polyMaj e w) := by
  induction e with
  | const c =>
    refine ⟨realWiener_realDelta σ (norm_nonneg c), ?_, fun _ ↦ continuousOn_const,
      fun _ ↦ differentiableOn_const _, fun m _ _ ↦ ?_⟩
    · rw [polyMaj, realWienerNorm_realDelta, polyBound]
    · simp only [evalMode, polyMaj, modeDelta_apply, realDelta]; split_ifs <;> simp
  | var v => exact hu v
  | add p q ihp ihq =>
    refine ⟨realWiener_add ihp.wiener ihq.wiener, ?_, fun m ↦ (ihp.cont m).add (ihq.cont m),
      fun m ↦ (ihp.diff m).add (ihq.diff m), fun m τ hτ ↦
        (norm_add_le _ _).trans (add_le_add (ihp.bd m τ hτ) (ihq.bd m τ hτ))⟩
    rw [polyMaj, realWienerNorm_add ihp.wiener ihq.wiener, polyBound]
    exact add_le_add ihp.norm_le ihq.norm_le
  | mul p q ihp ihq =>
    obtain ⟨hw_conv, hn_conv⟩ := realWiener_realConv hσ ihp.wiener ihq.wiener
    refine ⟨hw_conv, ?_, ?_, ?_, ?_⟩
    · rw [polyMaj, polyBound]
      exact hn_conv.trans (mul_le_mul ihp.norm_le ihq.norm_le
        (realWienerNorm_nonneg ihq.wiener.1) (polyBound_nonneg p hR))
    · intro m
      have hmaj := summable_realConv_term hσ ihp.wiener ihq.wiener m
      simp only [evalMode, modeConv_apply]
      refine continuousOn_tsum (fun n ↦ (ihp.cont n).mul (ihq.cont (m - n))) hmaj fun n τ hτ ↦ ?_
      rw [norm_mul]
      exact mul_le_mul (ihp.bd n τ hτ) (ihq.bd (m - n) τ hτ) (norm_nonneg _) (ihp.wiener.1 n)
    · intro m
      have hmaj := summable_realConv_term hσ ihp.wiener ihq.wiener m
      simp only [evalMode, modeConv_apply]
      refine Complex.differentiableOn_tsum_of_summable_norm hmaj
        (fun n ↦ (ihp.diff n).mul (ihq.diff (m - n))) (isOpen_openHalfDisk T) fun n τ hτ ↦ ?_
      have hτ' := openHalfDisk_subset_halfDisk T hτ
      rw [norm_mul]
      exact mul_le_mul (ihp.bd n τ hτ') (ihq.bd (m - n) τ hτ') (norm_nonneg _) (ihp.wiener.1 n)
    · intro m τ hτ
      have hmaj := summable_realConv_term hσ ihp.wiener ihq.wiener m
      have hterm_le : ∀ n,
          ‖evalMode p (fun v k ↦ u v k τ) n * evalMode q (fun v k ↦ u v k τ) (m - n)‖ ≤
            polyMaj p w n * polyMaj q w (m - n) := fun n ↦ by
        rw [norm_mul]
        exact mul_le_mul (ihp.bd n τ hτ) (ihq.bd (m - n) τ hτ) (norm_nonneg _) (ihp.wiener.1 n)
      have hnorm_sum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hmaj
      simp only [evalMode, modeConv_apply, polyMaj, realConv]
      exact (norm_tsum_le_tsum_norm hnorm_sum).trans (hnorm_sum.tsum_le_tsum hterm_le hmaj)

private lemma evalMode_diff_props {d : ℕ} {ι : Type*} {σ T R D : ℝ}
    (hσ : 0 ≤ σ) (hR : 0 ≤ R) (hD : 0 ≤ D) (e : PolyExpr ι)
    {u₁ u₂ : ι → (Fin d → ℤ) → ℂ → ℂ} {w₁ w₂ dw : ι → (Fin d → ℤ) → ℝ}
    (hu₁ : ∀ v, HalfDiskBound σ T R (u₁ v) (w₁ v))
    (hu₂ : ∀ v, HalfDiskBound σ T R (u₂ v) (w₂ v))
    (hdw : ∀ v, RealWiener σ (dw v)) (hdwD : ∀ v, realWienerNorm σ (dw v) ≤ D)
    (hdiff_bd : ∀ v m, ∀ τ ∈ halfDisk T, ‖u₁ v m τ - u₂ v m τ‖ ≤ dw v m) :
    RealWiener σ (polyDiffMaj e w₁ w₂ dw) ∧
      realWienerNorm σ (polyDiffMaj e w₁ w₂ dw) ≤ polyLip e R * D ∧
      (∀ m, ∀ τ ∈ halfDisk T,
        ‖evalMode e (fun v k ↦ u₁ v k τ) m - evalMode e (fun v k ↦ u₂ v k τ) m‖ ≤
          polyDiffMaj e w₁ w₂ dw m) := by
  induction e with
  | const c =>
    refine ⟨realWiener_zero σ, ?_, fun m _ _ ↦ by simp [evalMode, polyDiffMaj]⟩
    rw [polyDiffMaj, realWienerNorm_zero, polyLip, zero_mul]
  | var v =>
    refine ⟨hdw v, ?_, hdiff_bd v⟩
    rw [polyDiffMaj, polyLip, one_mul]; exact hdwD v
  | add p q ihp ihq =>
    rcases ihp with ⟨hwp, hnp, hbp⟩; rcases ihq with ⟨hwq, hnq, hbq⟩
    refine ⟨realWiener_add hwp hwq, ?_, ?_⟩
    · rw [polyDiffMaj, realWienerNorm_add hwp hwq, polyLip, add_mul]; exact add_le_add hnp hnq
    · intro m τ hτ
      have heq : (evalMode p (fun v k ↦ u₁ v k τ) m + evalMode q (fun v k ↦ u₁ v k τ) m) -
          (evalMode p (fun v k ↦ u₂ v k τ) m + evalMode q (fun v k ↦ u₂ v k τ) m) =
          (evalMode p (fun v k ↦ u₁ v k τ) m - evalMode p (fun v k ↦ u₂ v k τ) m) +
            (evalMode q (fun v k ↦ u₁ v k τ) m - evalMode q (fun v k ↦ u₂ v k τ) m) := by ring
      dsimp only [evalMode, Pi.add_apply, polyDiffMaj]; rw [heq]
      exact (norm_add_le _ _).trans (add_le_add (hbp m τ hτ) (hbq m τ hτ))
  | mul p q ihp ihq =>
    rcases ihp with ⟨hwp_d, hnp_d, hbp_d⟩; rcases ihq with ⟨hwq_d, hnq_d, hbq_d⟩
    have hp₁ := evalMode_halfDiskBound hσ hR p hu₁
    have hp₂ := evalMode_halfDiskBound hσ hR p hu₂
    have hq₁ := evalMode_halfDiskBound hσ hR q hu₁
    have hq₂ := evalMode_halfDiskBound hσ hR q hu₂
    obtain ⟨hw_c1, hn_c1⟩ := realWiener_realConv hσ hwp_d hq₁.wiener
    obtain ⟨hw_c2, hn_c2⟩ := realWiener_realConv hσ hp₂.wiener hwq_d
    refine ⟨realWiener_add hw_c1 hw_c2, ?_, ?_⟩
    · rw [polyDiffMaj, realWienerNorm_add hw_c1 hw_c2, polyLip, add_mul]
      exact add_le_add
        ((hn_c1.trans (mul_le_mul hnp_d hq₁.norm_le (realWienerNorm_nonneg hq₁.wiener.1)
          (mul_nonneg (polyLip_nonneg p hR) hD))).trans_eq (by ring))
        ((hn_c2.trans (mul_le_mul hp₂.norm_le hnq_d (realWienerNorm_nonneg hwq_d.1)
          (polyBound_nonneg p hR))).trans_eq (by ring))
    · intro m τ hτ
      have hsum₁ : Summable (fun n ↦
          evalMode p (fun v k ↦ u₁ v k τ) n * evalMode q (fun v k ↦ u₁ v k τ) (m - n)) :=
        Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          (fun n ↦ (norm_mul _ _).le.trans (mul_le_mul (hp₁.bd n τ hτ) (hq₁.bd (m - n) τ hτ)
            (norm_nonneg _) (hp₁.wiener.1 n)))
          (summable_realConv_term hσ hp₁.wiener hq₁.wiener m))
      have hsum₂ : Summable (fun n ↦
          evalMode p (fun v k ↦ u₂ v k τ) n * evalMode q (fun v k ↦ u₂ v k τ) (m - n)) :=
        Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          (fun n ↦ (norm_mul _ _).le.trans (mul_le_mul (hp₂.bd n τ hτ) (hq₂.bd (m - n) τ hτ)
            (norm_nonneg _) (hp₂.wiener.1 n)))
          (summable_realConv_term hσ hp₂.wiener hq₂.wiener m))
      simp only [evalMode, modeConv_apply, polyDiffMaj, Pi.add_apply]
      rw [← hsum₁.tsum_sub hsum₂]
      have hmaj1 := summable_realConv_term hσ hwp_d hq₁.wiener m
      have hmaj2 := summable_realConv_term hσ hp₂.wiener hwq_d m
      have hterm_le : ∀ n,
          ‖evalMode p (fun v k ↦ u₁ v k τ) n * evalMode q (fun v k ↦ u₁ v k τ) (m - n) -
            evalMode p (fun v k ↦ u₂ v k τ) n * evalMode q (fun v k ↦ u₂ v k τ) (m - n)‖ ≤
            polyDiffMaj p w₁ w₂ dw n * polyMaj q w₁ (m - n) +
              polyMaj p w₂ n * polyDiffMaj q w₁ w₂ dw (m - n) := by
        intro n
        have hsplit :
            evalMode p (fun v k ↦ u₁ v k τ) n * evalMode q (fun v k ↦ u₁ v k τ) (m - n) -
              evalMode p (fun v k ↦ u₂ v k τ) n * evalMode q (fun v k ↦ u₂ v k τ) (m - n) =
              (evalMode p (fun v k ↦ u₁ v k τ) n - evalMode p (fun v k ↦ u₂ v k τ) n) *
                evalMode q (fun v k ↦ u₁ v k τ) (m - n) +
              evalMode p (fun v k ↦ u₂ v k τ) n *
                (evalMode q (fun v k ↦ u₁ v k τ) (m - n) -
                  evalMode q (fun v k ↦ u₂ v k τ) (m - n)) := by ring
        rw [hsplit]
        exact (norm_add_le _ _).trans (add_le_add
          ((norm_mul _ _).le.trans (mul_le_mul (hbp_d n τ hτ) (hq₁.bd (m - n) τ hτ)
            (norm_nonneg _) (hwp_d.1 n)))
          ((norm_mul _ _).le.trans (mul_le_mul (hp₂.bd n τ hτ) (hbq_d (m - n) τ hτ)
            (norm_nonneg _) (hp₂.wiener.1 n))))
      have hnorm_sum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le (hmaj1.add hmaj2)
      rw [realConv, realConv, ← hmaj1.tsum_add hmaj2]
      exact (norm_tsum_le_tsum_norm hnorm_sum).trans
        (hnorm_sum.tsum_le_tsum hterm_le (hmaj1.add hmaj2))

/-! ### Section 4: Short-Time Holomorphic APFC Mode Existence via Picard Iteration -/

private noncomputable def finSumExpr {ι : Type*} : List (PolyExpr ι) → PolyExpr ι
  | [] => .const 0
  | e :: es => .add e (finSumExpr es)

private lemma evalScalar_finSumExpr {ι : Type*} (es : List (PolyExpr ι)) (z : ι → ℂ) :
    evalScalar (finSumExpr es) z = (es.map fun e ↦ evalScalar e z).sum := by
  induction es with
  | nil => simp [finSumExpr, evalScalar]
  | cons e es ih => simp [finSumExpr, evalScalar, ih]

private lemma exp_le_three_halves_of_le_third {x : ℝ} (hx : x ≤ 1 / 3) :
    Real.exp x ≤ 3 / 2 := by
  have h2 : 2 / 3 ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hprod : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  nlinarith [Real.exp_pos x]

private lemma realWiener_tsum_nat {d : ℕ} {σ B : ℝ} (hB : 0 ≤ B)
    {dw : ℕ → (Fin d → ℤ) → ℝ} (hdw : ∀ k, RealWiener σ (dw k))
    (hnorm : ∀ k, realWienerNorm σ (dw k) ≤ B * (1 / 2 : ℝ) ^ k) :
    (∀ m, Summable (fun k : ℕ ↦ dw k m)) ∧
      RealWiener σ (fun m ↦ ∑' k : ℕ, dw k m) ∧
      realWienerNorm σ (fun m ↦ ∑' k : ℕ, dw k m) ≤ 2 * B := by
  have hgeom : Summable (fun k : ℕ ↦ B * (1 / 2 : ℝ) ^ k) := summable_geometric_two.mul_left B
  have hgeom_sum : (∑' k : ℕ, B * (1 / 2 : ℝ) ^ k) = 2 * B := by
    rw [tsum_mul_left, tsum_geometric_two]; ring
  have hm_sum : ∀ m, Summable (fun k : ℕ ↦ dw k m) := by
    intro m
    have hexp_pos : 0 < Real.exp (σ * freqL1Norm m) := Real.exp_pos _
    refine Summable.of_nonneg_of_le (fun k ↦ (hdw k).1 m) (fun k ↦ ?_)
      (hgeom.mul_left (Real.exp (σ * freqL1Norm m))⁻¹)
    have hle : Real.exp (σ * freqL1Norm m) * dw k m ≤ B * (1 / 2 : ℝ) ^ k :=
      ((hdw k).2.le_tsum m fun n _ ↦ mul_nonneg (Real.exp_nonneg _) ((hdw k).1 n)).trans (hnorm k)
    calc
      dw k m = (Real.exp (σ * freqL1Norm m))⁻¹ * (Real.exp (σ * freqL1Norm m) * dw k m) := by
        field_simp [hexp_pos.ne']
      _ ≤ (Real.exp (σ * freqL1Norm m))⁻¹ * (B * (1 / 2 : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hexp_pos.le)
  let g : (Fin d → ℤ) → ℝ≥0 := fun m ↦
    ⟨Real.exp (σ * freqL1Norm m) * ∑' k : ℕ, dw k m,
      mul_nonneg (Real.exp_nonneg _) (tsum_nonneg fun k ↦ (hdw k).1 m)⟩
  have henn : (∑' m : Fin d → ℤ, (g m : ℝ≥0∞)) ≤ ENNReal.ofReal (2 * B) := by
    have h1 : ∀ m : Fin d → ℤ, (g m : ℝ≥0∞) =
        ∑' k : ℕ, ENNReal.ofReal (Real.exp (σ * freqL1Norm m) * dw k m) := by
      intro m
      have hcoe : (g m : ℝ≥0∞) = ENNReal.ofReal (Real.exp (σ * freqL1Norm m) * ∑' k : ℕ, dw k m) :=
        (ENNReal.ofReal_eq_coe_nnreal (g m).2).symm
      rw [hcoe, ← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg
        (fun k ↦ mul_nonneg (Real.exp_nonneg _) ((hdw k).1 m)) ((hm_sum m).mul_left _)]
    simp_rw [h1]; rw [tsum_comm]
    calc
      (∑' k : ℕ, ∑' m : Fin d → ℤ, ENNReal.ofReal (Real.exp (σ * freqL1Norm m) * dw k m))
        = ∑' k : ℕ, ENNReal.ofReal (realWienerNorm σ (dw k)) :=
          tsum_congr fun k ↦ (ENNReal.ofReal_tsum_of_nonneg
            (fun m ↦ mul_nonneg (Real.exp_nonneg _) ((hdw k).1 m)) (hdw k).2).symm
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (B * (1 / 2 : ℝ) ^ k) :=
          tsum_le_tsum fun k ↦ ENNReal.ofReal_le_ofReal (hnorm k)
      _ = ENNReal.ofReal (∑' k : ℕ, B * (1 / 2 : ℝ) ^ k) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hgeom).symm
      _ = ENNReal.ofReal (2 * B) := by rw [hgeom_sum]
  have hsum_m : Summable (fun m : Fin d → ℤ ↦ (g m : ℝ)) :=
    ENNReal.tsum_coe_ne_top_iff_summable_coe.mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top henn)
  refine ⟨hm_sum, ⟨fun m ↦ tsum_nonneg fun k ↦ (hdw k).1 m, hsum_m⟩, ?_⟩
  have htsum_coe : ENNReal.ofReal (realWienerNorm σ (fun m ↦ ∑' k : ℕ, dw k m)) =
      ∑' m : Fin d → ℤ, (g m : ℝ≥0∞) := by
    rw [realWienerNorm, ENNReal.ofReal_tsum_of_nonneg (fun m ↦ (g m).2) hsum_m]
    exact tsum_congr fun m ↦ ENNReal.ofReal_eq_coe_nnreal (g m).2
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (htsum_coe.le.trans henn)

/-- Short-time existence of holomorphic complex-time Fourier mode trajectories for the fourth-order
parabolic APFC system with polynomial symmetry `S` and `0 ≤ p.bX`, given exponentially weighted
initial Fourier coefficients `c₀ j ∈ ℓ¹_{σ₀}(ℤ^d)` (`σ₀ > 0`). -/
theorem exists_apfc_holomorphic_modes {p : PfcCoefficients} (hbX : 0 ≤ p.bX)
    {d M : ℕ} {S : CrystalSymmetry d M} (hpoly : PolynomialSymmetry p S)
    {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    {c₀ : Fin M → (Fin d → ℤ) → ℂ} (hc₀ : ∀ j, WienerSummable σ₀ (c₀ j)) :
    ∃ (T_star : ℝ) (a : Fin M → (Fin d → ℤ) → ℂ → ℂ) (w : Fin M → (Fin d → ℤ) → ℝ),
      0 < T_star ∧ (∀ j m, 0 ≤ w j m) ∧
      (∀ j, Summable (fun m : Fin d → ℤ ↦ Real.exp (σ₀ * freqL1Norm m) * w j m)) ∧
      (∀ j m, a j m 0 = c₀ j m) ∧ (∀ j m, ContinuousOn (a j m) (halfDisk T_star)) ∧
      (∀ j m, DifferentiableOn ℂ (a j m) (openHalfDisk T_star)) ∧
      (∀ j m, ∀ τ ∈ halfDisk T_star, ‖a j m τ‖ ≤ w j m) ∧
      (∀ (j : Fin M) (r : EuclideanSpace ℝ (Fin d)) (t : ℝ), t ∈ Set.Ico 0 T_star →
        HasDerivWithinAt (fun s : ℝ ↦ fourierEval (fun m ↦ a j m (s : ℂ)) r)
          (apfcRhs p S (fun l x ↦ fourierEval (fun m ↦ a l m (t : ℂ)) x) j r)
          (Set.Ico 0 T_star) t) := by
  obtain ⟨P, hP⟩ := hpoly
  choose symExpr hsymExpr using fun j ↦ exists_polyExpr_of_mvPolynomial (P j)
  let ampExpr : PolyExpr (Fin M × Bool) :=
    .mul (.const 2) (finSumExpr ((List.finRange M).map fun l ↦
      .mul (.var (l, false)) (.var (l, true))))
  let bulkExpr : Fin M → PolyExpr (Fin M × Bool) := fun j ↦
    .mul (.const (3 * (p.coeffV : ℂ)))
      (.mul (.add ampExpr (.mul (.const (-1)) (.mul (.var (j, false)) (.var (j, true)))))
        (.var (j, false)))
  let baseExpr : Fin M → PolyExpr (Fin M × Bool) := fun j ↦
    .mul (.const (-((‖S.wavevec j‖ ^ 2 : ℝ) : ℂ))) (.add (bulkExpr j) (symExpr j))
  let rhsExpr : Fin M × Bool → PolyExpr (Fin M × Bool) := fun jb ↦
    if jb.2 then conjExpr (baseExpr jb.1) else baseExpr jb.1
  have hrhs_conj : ∀ (j : Fin M) (b : Bool),
      rhsExpr (j, !b) = conjExpr (rhsExpr (j, b)) := by
    intro j b; cases b <;> simp [rhsExpr, conjExpr_involutive]
  have hbase_eval : ∀ (j : Fin M) (z : Fin M → ℂ),
      evalScalar (baseExpr j) (wirtingerAssign z) =
        -((‖S.wavevec j‖ ^ 2 : ℝ) : ℂ) *
          ((3 * p.coeffV * (amplitudeSq z - ‖z j‖ ^ 2) : ℂ) * z j + S.symVarDeriv p j z) := by
    intro j z
    have hnorm_mul : ∀ w : ℂ, w * starRingEnd ℂ w = ((‖w‖ ^ 2 : ℝ) : ℂ) := fun w ↦ by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hamp : evalScalar ampExpr (wirtingerAssign z) = (amplitudeSq z : ℂ) := by
      simp only [ampExpr, evalScalar, evalScalar_finSumExpr, List.map_map]
      have hlist : ((List.finRange M).map fun l ↦ z l * starRingEnd ℂ (z l)).sum =
          ∑ l : Fin M, ((‖z l‖ ^ 2 : ℝ) : ℂ) := by
        rw [← Fin.sum_univ_def]; exact Finset.sum_congr rfl fun l _ ↦ hnorm_mul (z l)
      change 2 * ((List.finRange M).map fun l ↦ z l * starRingEnd ℂ (z l)).sum = _
      rw [hlist, amplitudeSq_apply]; push_cast; rfl
    simp only [baseExpr, bulkExpr, evalScalar, hamp, hsymExpr j (wirtingerAssign z), ← hP j z,
      wirtingerAssign_false, wirtingerAssign_true, hnorm_mul]
    push_cast; ring
  let u₀ : (Fin M × Bool) → (Fin d → ℤ) → ℂ := fun jb ↦
    if jb.2 then conjNegMode (c₀ jb.1) else c₀ jb.1
  have hu₀_wiener : ∀ v, WienerSummable σ₀ (u₀ v) := by
    rintro ⟨j, b⟩; cases b; · exact hc₀ j
    · exact (hc₀ j).conjNegMode
  have hu₀_conj : ∀ (j : Fin M) (b : Bool), u₀ (j, !b) = conjNegMode (u₀ (j, b)) := by
    intro j b; cases b <;> simp [u₀]
  let μ : (Fin M × Bool) → (Fin d → ℤ) → ℝ := fun jb m ↦
    if jb.2 then apfcDecayRate p (S.wavevec jb.1) (-m) else apfcDecayRate p (S.wavevec jb.1) m
  have hμ_conj : ∀ (j : Fin M) (b : Bool) (m : Fin d → ℤ), μ (j, !b) m = μ (j, b) (-m) := by
    intro j b m; cases b <;> simp [μ]
  let Λ : ℝ := ∑ j : Fin M, ‖S.wavevec j‖ ^ 2 * |p.bZero|
  have hΛ_nonneg : 0 ≤ Λ := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hμ_ge : ∀ v m, -Λ ≤ μ v m := by
    rintro ⟨j, b⟩ m
    have hj : ‖S.wavevec j‖ ^ 2 * |p.bZero| ≤ Λ :=
      Finset.single_le_sum (f := fun l : Fin M ↦ ‖S.wavevec l‖ ^ 2 * |p.bZero|)
        (fun _ _ ↦ by positivity) (Finset.mem_univ j)
    cases b <;> dsimp [μ]
    · linarith [neg_norm_sq_mul_abs_le_apfcDecayRate hbX (S.wavevec j) m]
    · linarith [neg_norm_sq_mul_abs_le_apfcDecayRate hbX (S.wavevec j) (-m)]
  let N₀ : ℝ := ∑ v : Fin M × Bool, wienerNorm σ₀ (u₀ v)
  have hN₀_nonneg : 0 ≤ N₀ := Finset.sum_nonneg fun v _ ↦ wienerNorm_nonneg σ₀ (u₀ v)
  let R : ℝ := 2 * N₀ + 1
  have hR_pos : 0 < R := by linarith
  let M_R : ℝ := ∑ v : Fin M × Bool, polyBound (rhsExpr v) R
  have hMR_nonneg : 0 ≤ M_R := Finset.sum_nonneg fun v _ ↦ polyBound_nonneg (rhsExpr v) hR_pos.le
  let L_R : ℝ := ∑ v : Fin M × Bool, polyLip (rhsExpr v) R
  have hLR_nonneg : 0 ≤ L_R := Finset.sum_nonneg fun v _ ↦ polyLip_nonneg (rhsExpr v) hR_pos.le
  let denom : ℝ := 1 + 3 * Λ + 3 * M_R + 3 * L_R
  have hdenom_pos : 0 < denom := by positivity
  let T_star : ℝ := denom⁻¹
  have hT_pos : 0 < T_star := inv_pos.mpr hdenom_pos
  have hdenom_mul : denom * T_star = 1 := mul_inv_cancel₀ hdenom_pos.ne'
  have hexp_LT : Real.exp (Λ * T_star) ≤ 3 / 2 := by
    refine exp_le_three_halves_of_le_third ?_
    have hle : 3 * Λ ≤ denom := by change 3 * Λ ≤ 1 + 3 * Λ + 3 * M_R + 3 * L_R; linarith
    linarith [mul_le_mul_of_nonneg_right hle hT_pos.le]
  have hTMR_le : T_star * Real.exp (Λ * T_star) * M_R ≤ 1 / 2 := by
    have hle : 3 * M_R ≤ denom := by change 3 * M_R ≤ 1 + 3 * Λ + 3 * M_R + 3 * L_R; linarith
    have h1 := mul_le_mul_of_nonneg_right hle hT_pos.le
    linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_LT hT_pos.le) hMR_nonneg]
  have hTLR_le : T_star * Real.exp (Λ * T_star) * L_R ≤ 1 / 2 := by
    have hle : 3 * L_R ≤ denom := by change 3 * L_R ≤ 1 + 3 * Λ + 3 * M_R + 3 * L_R; linarith
    have h1 := mul_le_mul_of_nonneg_right hle hT_pos.le
    linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_LT hT_pos.le) hLR_nonneg]
  let picardStep : ((Fin M × Bool) → (Fin d → ℤ) → ℂ → ℂ) →
      (Fin M × Bool) → (Fin d → ℤ) → ℂ → ℂ := fun u v m τ ↦
    Complex.exp (-(μ v m : ℂ) * τ) * u₀ v m +
      duhamelOp (μ v m) (fun ζ ↦ evalMode (rhsExpr v) (fun w k ↦ u w k ζ) m) τ
  let uIter : ℕ → (Fin M × Bool) → (Fin d → ℤ) → ℂ → ℂ := Nat.rec 0 fun _ uk ↦ picardStep uk
  let stepMaj : ((Fin M × Bool) → (Fin d → ℤ) → ℝ) → (Fin M × Bool) → (Fin d → ℤ) → ℝ :=
    fun w v m ↦ Real.exp (Λ * T_star) * ‖u₀ v m‖ +
      T_star * Real.exp (Λ * T_star) * polyMaj (rhsExpr v) w m
  let wIter : ℕ → (Fin M × Bool) → (Fin d → ℤ) → ℝ := Nat.rec 0 fun _ wk ↦ stepMaj wk
  have hIter_props : ∀ k : ℕ,
      (∀ v, HalfDiskBound σ₀ T_star R (uIter k v) (wIter k v)) ∧
      (∀ (j : Fin M) (b : Bool) (m : Fin d → ℤ) (t : ℝ), t ∈ Set.Icc 0 T_star →
        uIter k (j, !b) m (t : ℂ) = starRingEnd ℂ (uIter k (j, b) (-m) (t : ℂ))) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun v ↦ ⟨realWiener_zero σ₀, ?_, fun _ ↦ continuousOn_const,
        fun _ ↦ differentiableOn_const _, fun _ _ _ ↦ by simp [uIter, wIter]⟩,
        fun _ _ _ _ _ ↦ by simp [uIter]⟩
      change realWienerNorm σ₀ 0 ≤ R; rw [realWienerNorm_zero]; exact hR_pos.le
    | succ k ih =>
      rcases ih with ⟨hbk, hsymk⟩
      have heval : ∀ v, _ := fun v ↦ evalMode_halfDiskBound hσ₀.le hR_pos.le (rhsExpr v) hbk
      refine ⟨fun v ↦ ?_, ?_⟩
      · have hu₀_sum := wienerSummable_iff.mp (hu₀_wiener v)
        have hw_next : RealWiener σ₀ (wIter (k + 1) v) :=
          ⟨fun m ↦ add_nonneg (by positivity) (mul_nonneg (by positivity) ((heval v).wiener.1 m)),
            ((hu₀_sum.mul_left (Real.exp (Λ * T_star))).add
              ((heval v).wiener.2.mul_left (T_star * Real.exp (Λ * T_star)))).congr fun m ↦ by
              dsimp [wIter, stepMaj]; ring⟩
        have hn_next : realWienerNorm σ₀ (wIter (k + 1) v) ≤ R := by
          have heq : realWienerNorm σ₀ (wIter (k + 1) v) =
              Real.exp (Λ * T_star) * wienerNorm σ₀ (u₀ v) +
                (T_star * Real.exp (Λ * T_star)) *
                  realWienerNorm σ₀ (polyMaj (rhsExpr v) (wIter k)) := by
            rw [realWienerNorm, realWienerNorm, wienerNorm_def]
            have hs1 : Summable (fun m ↦
                Real.exp (σ₀ * freqL1Norm m) * (Real.exp (Λ * T_star) * ‖u₀ v m‖)) :=
              (hu₀_sum.mul_left (Real.exp (Λ * T_star))).congr fun m ↦ by ring
            have hs2 : Summable (fun m ↦ Real.exp (σ₀ * freqL1Norm m) *
                (T_star * Real.exp (Λ * T_star) * polyMaj (rhsExpr v) (wIter k) m)) :=
              ((heval v).wiener.2.mul_left (T_star * Real.exp (Λ * T_star))).congr fun m ↦ by ring
            have hadd_eq : (fun m : Fin d → ℤ ↦
                Real.exp (σ₀ * freqL1Norm m) * wIter (k + 1) v m) =
                fun m ↦ Real.exp (σ₀ * freqL1Norm m) * (Real.exp (Λ * T_star) * ‖u₀ v m‖) +
                  Real.exp (σ₀ * freqL1Norm m) *
                    (T_star * Real.exp (Λ * T_star) * polyMaj (rhsExpr v) (wIter k) m) := by
              ext m; dsimp [wIter, stepMaj]; ring
            have htsum := hs1.tsum_add hs2
            rw [hadd_eq]
            change ∑' m, (Real.exp (σ₀ * freqL1Norm m) * (Real.exp (Λ * T_star) * ‖u₀ v m‖) +
                Real.exp (σ₀ * freqL1Norm m) *
                  (T_star * Real.exp (Λ * T_star) * polyMaj (rhsExpr v) (wIter k) m)) = _
            rw [htsum, ← tsum_mul_left, ← tsum_mul_left]
            congr 1 <;> exact tsum_congr fun m ↦ by ring
          rw [heq]
          have hu0_le : wienerNorm σ₀ (u₀ v) ≤ N₀ :=
            Finset.single_le_sum (f := fun w ↦ wienerNorm σ₀ (u₀ w))
              (fun w _ ↦ wienerNorm_nonneg σ₀ (u₀ w)) (Finset.mem_univ v)
          have hpb_le : polyBound (rhsExpr v) R ≤ M_R :=
            Finset.single_le_sum (f := fun w ↦ polyBound (rhsExpr w) R)
              (fun w _ ↦ polyBound_nonneg (rhsExpr w) hR_pos.le) (Finset.mem_univ v)
          have h1 : Real.exp (Λ * T_star) * wienerNorm σ₀ (u₀ v) ≤ (3 / 2) * N₀ :=
            (mul_le_mul hexp_LT hu0_le (wienerNorm_nonneg σ₀ (u₀ v)) (by positivity)).trans_eq
              (by ring)
          have h2 : (T_star * Real.exp (Λ * T_star)) *
              realWienerNorm σ₀ (polyMaj (rhsExpr v) (wIter k)) ≤ 1 / 2 :=
            (mul_le_mul_of_nonneg_left ((heval v).norm_le.trans hpb_le)
              (by positivity)).trans hTMR_le
          change _ ≤ 2 * N₀ + 1; linarith
        refine ⟨hw_next, hn_next, fun m ↦ ?_, fun m ↦ ?_, fun m τ hτ ↦ ?_⟩
        · exact ((Complex.continuous_exp.comp
            (continuous_const.mul continuous_id)).continuousOn.mul continuousOn_const).add
            (continuousOn_duhamelOp (μ v m) ((heval v).cont m))
        · exact ((((differentiable_id (𝕜 := ℂ)).const_mul
            (-(μ v m : ℂ))).cexp).differentiableOn.mul (differentiableOn_const _)).add
            (differentiableOn_duhamelOp (μ v m) ((heval v).cont m) ((heval v).diff m))
        · exact (norm_add_le _ _).trans (add_le_add
            ((norm_mul _ _).le.trans (mul_le_mul_of_nonneg_right
              (norm_exp_neg_mul_halfDisk_le hΛ_nonneg (hμ_ge v m) hτ) (norm_nonneg _)))
            (norm_duhamelOp_le hT_pos.le hΛ_nonneg (hμ_ge v m) ((heval v).bd m) hτ))
      · intro j b m t ht
        dsimp only [uIter, picardStep]
        rw [map_add, map_mul, ← Complex.exp_conj]
        congr 1
        · congr 1
          · rw [hμ_conj j b m]; simp
          · have hc := congrFun (hu₀_conj j b) m; rwa [conjNegMode_apply] at hc
        · rw [duhamelOp, duhamelOp, map_mul, Complex.conj_ofReal,
            ← intervalIntegral.intervalIntegral_conj]
          congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [Set.uIcc_of_le zero_le_one] at hs
          rw [map_mul, ← Complex.exp_conj]
          congr 1
          · rw [hμ_conj j b m]; simp
          · have hst : s * t ∈ Set.Icc 0 T_star :=
              ⟨mul_nonneg hs.1 ht.1,
                (mul_le_mul hs.2 ht.2 ht.1 zero_le_one).trans_eq (one_mul T_star)⟩
            have hconj_slice : ∀ (l : Fin M) (b' : Bool),
                (fun n ↦ uIter k (l, !b') n ((s * t : ℝ) : ℂ)) =
                  conjNegMode (fun n ↦ uIter k (l, b') n ((s * t : ℝ) : ℂ)) := by
              intro l b'; ext n; rw [conjNegMode_apply]; exact hsymk l b' n (s * t) hst
            have hcast_st : (s : ℂ) * (t : ℂ) = ((s * t : ℝ) : ℂ) := by push_cast; rfl
            change evalMode (rhsExpr (j, !b)) (fun w n ↦ uIter k w n ((s : ℂ) * (t : ℂ))) m =
              starRingEnd ℂ (evalMode (rhsExpr (j, b))
                (fun w n ↦ uIter k w n ((s : ℂ) * (t : ℂ))) (-m))
            rw [hcast_st, hrhs_conj j b,
              ← conjNegMode_evalMode (rhsExpr (j, b)) hconj_slice, conjNegMode_apply]
  let dwIter : ℕ → (Fin M × Bool) → (Fin d → ℤ) → ℝ :=
    Nat.rec (fun v ↦ wIter 1 v) fun k dwk v m ↦
      T_star * Real.exp (Λ * T_star) * polyDiffMaj (rhsExpr v) (wIter (k + 1)) (wIter k) dwk m
  set Btot : ℝ := 2 * (M : ℝ) * R + R
  have hBtot : 0 < Btot := by positivity
  have hdw_props : ∀ k : ℕ,
      (∀ v, RealWiener σ₀ (dwIter k v)) ∧
      (∑ v : Fin M × Bool, realWienerNorm σ₀ (dwIter k v)) ≤ Btot * (1 / 2 : ℝ) ^ k ∧
      (∀ v m, ∀ τ ∈ halfDisk T_star, ‖uIter (k + 1) v m τ - uIter k v m τ‖ ≤ dwIter k v m) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun v ↦ ((hIter_props 1).1 v).wiener, ?_, fun v m τ hτ ↦ ?_⟩
      · simp only [pow_zero, mul_one, dwIter]
        calc
          ∑ v : Fin M × Bool, realWienerNorm σ₀ (wIter 1 v)
            ≤ ∑ _v : Fin M × Bool, R := Finset.sum_le_sum fun v _ ↦ ((hIter_props 1).1 v).norm_le
          _ = (2 * (M : ℝ)) * R := by simp [Fintype.card_prod, mul_comm]
          _ ≤ Btot := by dsimp [Btot]; linarith
      · simpa [uIter, dwIter] using ((hIter_props 1).1 v).bd m τ hτ
    | succ k ih =>
      rcases ih with ⟨hdwk, hndwk, hbdk⟩
      set Dk : ℝ := Btot * (1 / 2 : ℝ) ^ k
      have hDk : 0 ≤ Dk := by positivity
      have hdv_le : ∀ v, realWienerNorm σ₀ (dwIter k v) ≤ Dk := fun v ↦
        (Finset.single_le_sum (f := fun w ↦ realWienerNorm σ₀ (dwIter k w))
          (fun w _ ↦ realWienerNorm_nonneg (hdwk w).1) (Finset.mem_univ v)).trans hndwk
      have hdiff_v : ∀ v, _ := fun v ↦ evalMode_diff_props hσ₀.le hR_pos.le hDk (rhsExpr v)
        (hIter_props (k + 1)).1 (hIter_props k).1 hdwk hdv_le hbdk
      have hdw_next : ∀ v, RealWiener σ₀ (dwIter (k + 1) v) := fun v ↦
        ⟨fun m ↦ mul_nonneg (by positivity) ((hdiff_v v).1.1 m),
          ((hdiff_v v).1.2.mul_left (T_star * Real.exp (Λ * T_star))).congr fun m ↦ by
            dsimp [dwIter]; ring⟩
      refine ⟨hdw_next, ?_, ?_⟩
      · have hnorm_each : ∀ v, realWienerNorm σ₀ (dwIter (k + 1) v) ≤
            (T_star * Real.exp (Λ * T_star)) * (polyLip (rhsExpr v) R * Dk) := by
          intro v
          have heq : realWienerNorm σ₀ (dwIter (k + 1) v) =
              (T_star * Real.exp (Λ * T_star)) *
                realWienerNorm σ₀
                  (polyDiffMaj (rhsExpr v) (wIter (k + 1)) (wIter k) (dwIter k)) := by
            simp only [realWienerNorm, dwIter]; rw [← tsum_mul_left]
            exact tsum_congr fun m ↦ by ring
          rw [heq]; exact mul_le_mul_of_nonneg_left (hdiff_v v).2.1 (by positivity)
        calc
          ∑ v : Fin M × Bool, realWienerNorm σ₀ (dwIter (k + 1) v)
            ≤ ∑ v : Fin M × Bool,
                (T_star * Real.exp (Λ * T_star)) * (polyLip (rhsExpr v) R * Dk) :=
              Finset.sum_le_sum fun v _ ↦ hnorm_each v
          _ = (T_star * Real.exp (Λ * T_star) * L_R) * Dk := by
              simp only [L_R, Finset.sum_mul, Finset.mul_sum]
              exact Finset.sum_congr rfl fun v _ ↦ by ring
          _ ≤ (1 / 2) * Dk := mul_le_mul_of_nonneg_right hTLR_le hDk
          _ = Btot * (1 / 2 : ℝ) ^ (k + 1) := by dsimp [Dk]; ring
      · intro v m τ hτ
        have hc1 := (evalMode_halfDiskBound hσ₀.le hR_pos.le (rhsExpr v)
          (hIter_props (k + 1)).1).cont m
        have hc2 := (evalMode_halfDiskBound hσ₀.le hR_pos.le (rhsExpr v)
          (hIter_props k).1).cont m
        have heq_step : uIter (k + 2) v m τ - uIter (k + 1) v m τ =
            duhamelOp (μ v m) ((fun ζ ↦ evalMode (rhsExpr v) (fun w n ↦ uIter (k + 1) w n ζ) m) -
              (fun ζ ↦ evalMode (rhsExpr v) (fun w n ↦ uIter k w n ζ) m)) τ := by
          dsimp only [uIter, picardStep]
          rw [add_sub_add_left_eq_sub, duhamelOp_sub (μ v m) hc1 hc2 hτ]
        rw [heq_step]
        exact norm_duhamelOp_le hT_pos.le hΛ_nonneg (hμ_ge v m) ((hdiff_v v).2.2 m) hτ
  have hLim_maj : ∀ v : Fin M × Bool, (∀ m, Summable (fun k : ℕ ↦ dwIter k v m)) ∧
      RealWiener σ₀ (fun m ↦ ∑' k : ℕ, dwIter k v m) ∧
      realWienerNorm σ₀ (fun m ↦ ∑' k : ℕ, dwIter k v m) ≤ 2 * Btot := fun v ↦
    realWiener_tsum_nat hBtot.le (fun k ↦ (hdw_props k).1 v) fun k ↦
      (Finset.single_le_sum (f := fun w ↦ realWienerNorm σ₀ (dwIter k w))
        (fun w _ ↦ realWienerNorm_nonneg ((hdw_props k).1 w).1)
        (Finset.mem_univ v)).trans (hdw_props k).2.1
  let uLim : (Fin M × Bool) → (Fin d → ℤ) → ℂ → ℂ := fun v m τ ↦
    ∑' k : ℕ, (uIter (k + 1) v m τ - uIter k v m τ)
  let wLim : (Fin M × Bool) → (Fin d → ℤ) → ℝ := fun v m ↦ ∑' k : ℕ, dwIter k v m
  have huLim_hb : ∀ v, HalfDiskBound σ₀ T_star (2 * Btot) (uLim v) (wLim v) := by
    intro v
    refine ⟨(hLim_maj v).2.1, (hLim_maj v).2.2, fun m ↦ ?_, fun m ↦ ?_, fun m τ hτ ↦ ?_⟩
    · exact continuousOn_tsum
        (fun k ↦ (((hIter_props (k + 1)).1 v).cont m).sub (((hIter_props k).1 v).cont m))
        ((hLim_maj v).1 m) fun k τ hτ ↦ (hdw_props k).2.2 v m τ hτ
    · exact Complex.differentiableOn_tsum_of_summable_norm ((hLim_maj v).1 m)
        (fun k ↦ (((hIter_props (k + 1)).1 v).diff m).sub (((hIter_props k).1 v).diff m))
        (isOpen_openHalfDisk T_star) fun k τ hτ ↦
          (hdw_props k).2.2 v m τ (openHalfDisk_subset_halfDisk T_star hτ)
    · have hnorm_s := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun k ↦ (hdw_props k).2.2 v m τ hτ) ((hLim_maj v).1 m)
      exact (norm_tsum_le_tsum_norm hnorm_s).trans
        (hnorm_s.tsum_le_tsum (fun k ↦ (hdw_props k).2.2 v m τ hτ) ((hLim_maj v).1 m))
  have htendsto_iter : ∀ v m, ∀ τ ∈ halfDisk T_star,
      Filter.Tendsto (fun N : ℕ ↦ uIter N v m τ) Filter.atTop (nhds (uLim v m τ)) := by
    intro v m τ hτ
    have hsum_c : Summable (fun k : ℕ ↦ uIter (k + 1) v m τ - uIter k v m τ) :=
      Summable.of_norm_bounded ((hLim_maj v).1 m) fun k ↦ (hdw_props k).2.2 v m τ hτ
    refine hsum_c.hasSum.tendsto_sum_nat.congr fun N ↦ ?_
    rw [Finset.sum_range_sub (fun k ↦ uIter k v m τ) N]; simp [uIter]
  have huLim_zero : ∀ j m, uLim (j, false) m 0 = c₀ j m := by
    intro j m
    have h0_mem : (0 : ℂ) ∈ halfDisk T_star := ⟨by simp, by simp [hT_pos.le]⟩
    exact tendsto_nhds_unique
      ((Filter.tendsto_add_atTop_iff_nat 1).mpr (htendsto_iter (j, false) m 0 h0_mem))
      (tendsto_const_nhds.congr fun N ↦ by simp [uIter, picardStep, duhamelOp, u₀])
  have huLim_conj : ∀ (j : Fin M) (b : Bool) (m : Fin d → ℤ) (t : ℝ), t ∈ Set.Icc 0 T_star →
      uLim (j, !b) m (t : ℂ) = starRingEnd ℂ (uLim (j, b) (-m) (t : ℂ)) := by
    intro j b m t ht
    have ht_mem := ofReal_mem_halfDisk ht
    exact tendsto_nhds_unique (htendsto_iter (j, !b) m (t : ℂ) ht_mem)
      ((Complex.continuous_conj.continuousAt.tendsto.comp
        (htendsto_iter (j, b) (-m) (t : ℂ) ht_mem)).congr fun N ↦
        ((hIter_props N).2 j b m t ht).symm)
  have huLim_fp : ∀ v m, ∀ τ ∈ halfDisk T_star, uLim v m τ = picardStep uLim v m τ := by
    intro v m τ hτ
    set R₂ : ℝ := max R (2 * Btot)
    have hR₂ : 0 ≤ R₂ := le_trans hR_pos.le (le_max_left _ _)
    let tailMaj : ℕ → (Fin M × Bool) → (Fin d → ℤ) → ℝ := fun N w n ↦
      ∑' k : ℕ, dwIter (N + k) w n
    have htail_props : ∀ (N : ℕ) (w : Fin M × Bool), RealWiener σ₀ (tailMaj N w) ∧
        realWienerNorm σ₀ (tailMaj N w) ≤ 2 * (Btot * (1 / 2 : ℝ) ^ N) ∧
        (∀ n, ∀ ζ ∈ halfDisk T_star, ‖uLim w n ζ - uIter N w n ζ‖ ≤ tailMaj N w n) := by
      intro N w
      have hsh := realWiener_tsum_nat (B := Btot * (1 / 2 : ℝ) ^ N) (by positivity)
        (dw := fun k ↦ dwIter (N + k) w) (fun k ↦ (hdw_props (N + k)).1 w) fun k ↦ by
          calc
            realWienerNorm σ₀ (dwIter (N + k) w)
              ≤ Btot * (1 / 2 : ℝ) ^ (N + k) :=
                (Finset.single_le_sum (f := fun w' ↦ realWienerNorm σ₀ (dwIter (N + k) w'))
                  (fun w' _ ↦ realWienerNorm_nonneg ((hdw_props (N + k)).1 w').1)
                  (Finset.mem_univ w)).trans (hdw_props (N + k)).2.1
            _ = (Btot * (1 / 2 : ℝ) ^ N) * (1 / 2 : ℝ) ^ k := by rw [pow_add]; ring
      refine ⟨hsh.2.1, hsh.2.2, fun n ζ hζ ↦ ?_⟩
      have hsum_c : Summable (fun k : ℕ ↦ uIter (k + 1) w n ζ - uIter k w n ζ) :=
        Summable.of_norm_bounded ((hLim_maj w).1 n) fun k ↦ (hdw_props k).2.2 w n ζ hζ
      have htel : uIter N w n ζ =
          ∑ k ∈ Finset.range N, (uIter (k + 1) w n ζ - uIter k w n ζ) := by
        rw [Finset.sum_range_sub (fun k ↦ uIter k w n ζ) N]; simp [uIter]
      have hsplit := hsum_c.sum_add_tsum_nat_add N
      have hsub : uLim w n ζ - uIter N w n ζ =
          ∑' k : ℕ, (uIter (N + k + 1) w n ζ - uIter (N + k) w n ζ) := by
        dsimp [uLim]; rw [← hsplit, htel, add_sub_cancel_left]
        exact tsum_congr fun k ↦ by simp [Nat.add_comm N k, Nat.add_assoc]
      rw [hsub]
      have hnorm_sh := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun k ↦ (hdw_props (N + k)).2.2 w n ζ hζ) (hsh.1 n)
      exact (norm_tsum_le_tsum_norm hnorm_sh).trans
        (hnorm_sh.tsum_le_tsum (fun k ↦ (hdw_props (N + k)).2.2 w n ζ hζ) (hsh.1 n))
    have hstep_tendsto : Filter.Tendsto (fun N : ℕ ↦ uIter (N + 1) v m τ) Filter.atTop
        (nhds (picardStep uLim v m τ)) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      set C_lip : ℝ := T_star * Real.exp (Λ * T_star) * (polyLip (rhsExpr v) R₂ * (2 * Btot))
      have hpow0 : Filter.Tendsto (fun N : ℕ ↦ C_lip * (1 / 2 : ℝ) ^ N)
          Filter.atTop (nhds 0) := by
        simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
          (by norm_num) (by norm_num)).const_mul C_lip
      filter_upwards [hpow0.eventually (gt_mem_nhds hε)] with N hN
      have hb_lim : ∀ w, HalfDiskBound σ₀ T_star R₂ (uLim w) (wLim w) :=
        fun w ↦ halfDiskBound_mono_R (le_max_right _ _) (huLim_hb w)
      have hb_N : ∀ w, HalfDiskBound σ₀ T_star R₂ (uIter N w) (wIter N w) :=
        fun w ↦ halfDiskBound_mono_R (le_max_left _ _) ((hIter_props N).1 w)
      have hdiff := evalMode_diff_props hσ₀.le hR₂ (by positivity) (rhsExpr v)
        hb_lim hb_N (fun w ↦ (htail_props N w).1) (fun w ↦ (htail_props N w).2.1)
        (fun w n ζ hζ ↦ (htail_props N w).2.2 n ζ hζ)
      have hc_lim := (evalMode_halfDiskBound hσ₀.le hR₂ (rhsExpr v) hb_lim).cont m
      have hc_N := (evalMode_halfDiskBound hσ₀.le hR₂ (rhsExpr v) hb_N).cont m
      rw [dist_comm, dist_eq_norm]
      have heq_d : picardStep uLim v m τ - uIter (N + 1) v m τ =
          duhamelOp (μ v m) ((fun ζ ↦ evalMode (rhsExpr v) (fun w k ↦ uLim w k ζ) m) -
            (fun ζ ↦ evalMode (rhsExpr v) (fun w k ↦ uIter N w k ζ) m)) τ := by
        dsimp only [uIter, picardStep]
        rw [add_sub_add_left_eq_sub, duhamelOp_sub (μ v m) hc_lim hc_N hτ]
      rw [heq_d]
      have hle1 := norm_duhamelOp_le hT_pos.le hΛ_nonneg (hμ_ge v m)
        (fun ζ hζ ↦ (hdiff.2.2 m ζ hζ).trans
          ((hdiff.1.2.le_tsum m fun n _ ↦ mul_nonneg (Real.exp_nonneg _) (hdiff.1.1 n)).trans'
            (le_mul_of_one_le_left (hdiff.1.1 m)
              (Real.one_le_exp (mul_nonneg hσ₀.le (freqL1Norm_nonneg m)))))) hτ
      have hle2 : T_star * Real.exp (Λ * T_star) *
          realWienerNorm σ₀ (polyDiffMaj (rhsExpr v) wLim (wIter N) (tailMaj N)) ≤
          C_lip * (1 / 2 : ℝ) ^ N :=
        (mul_le_mul_of_nonneg_left hdiff.2.1 (by positivity)).trans_eq (by dsimp [C_lip]; ring)
      exact (hle1.trans hle2).trans_lt hN
    exact tendsto_nhds_unique
      ((Filter.tendsto_add_atTop_iff_nat 1).mpr (htendsto_iter v m τ hτ)) hstep_tendsto
  refine ⟨T_star, fun j ↦ uLim (j, false), fun j ↦ wLim (j, false), hT_pos,
    fun j m ↦ (huLim_hb (j, false)).wiener.1 m, fun j ↦ (huLim_hb (j, false)).wiener.2,
    huLim_zero, fun j m ↦ (huLim_hb (j, false)).cont m,
    fun j m ↦ (huLim_hb (j, false)).diff m, fun j m ↦ (huLim_hb (j, false)).bd m, ?_⟩
  intro j r t ht
  have heval_lim := evalMode_halfDiskBound hσ₀.le (by positivity) (rhsExpr (j, false)) huLim_hb
  let dm : (Fin d → ℤ) → ℝ → ℂ := fun m s ↦
    -(apfcDecayRate p (S.wavevec j) m : ℂ) * uLim (j, false) m (s : ℂ) +
      evalMode (rhsExpr (j, false)) (fun w k ↦ uLim w k (s : ℂ)) m
  have hdm_cont : ∀ m, ContinuousOn (dm m) (Set.Icc 0 T_star) := fun m ↦
    (continuousOn_const.mul (((huLim_hb (j, false)).cont m).comp
      Complex.continuous_ofReal.continuousOn fun _ hs ↦ ofReal_mem_halfDisk hs)).add
      ((heval_lim.cont m).comp Complex.continuous_ofReal.continuousOn
        fun _ hs ↦ ofReal_mem_halfDisk hs)
  have hmode_deriv : ∀ (m : Fin d → ℤ) (s : ℝ), s ∈ Set.Icc 0 T_star →
      HasDerivWithinAt (fun y : ℝ ↦ uLim (j, false) m (y : ℂ)) (dm m s)
        (Set.Icc 0 T_star) s := by
    intro m s hs
    have hexp_d : HasDerivWithinAt
        (fun y : ℝ ↦ Complex.exp (-(μ (j, false) m : ℂ) * (y : ℂ)) * u₀ (j, false) m)
        (-(μ (j, false) m : ℂ) *
          (Complex.exp (-(μ (j, false) m : ℂ) * (s : ℂ)) * u₀ (j, false) m))
        (Set.Icc 0 T_star) s := by
      have h1 : HasDerivAt (fun y : ℝ ↦ -(μ (j, false) m : ℂ) * (y : ℂ))
          (-(μ (j, false) m : ℂ)) s := by
        simpa [mul_one] using
          (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (-(μ (j, false) m : ℂ))
      exact ((h1.cexp.mul_const (u₀ (j, false) m)).hasDerivWithinAt).congr_deriv (by ring)
    have hduh_d := hasDerivWithinAt_duhamelOp_ofReal hT_pos (μ (j, false) m) (heval_lim.cont m) hs
    have hsum_d : HasDerivWithinAt
        (fun y : ℝ ↦ Complex.exp (-(μ (j, false) m : ℂ) * (y : ℂ)) * u₀ (j, false) m +
          duhamelOp (μ (j, false) m)
            (fun ζ ↦ evalMode (rhsExpr (j, false)) (fun w k ↦ uLim w k ζ) m) (y : ℂ))
        (-(μ (j, false) m : ℂ) *
          (Complex.exp (-(μ (j, false) m : ℂ) * (s : ℂ)) * u₀ (j, false) m) +
          (-(μ (j, false) m : ℂ) * duhamelOp (μ (j, false) m)
            (fun ζ ↦ evalMode (rhsExpr (j, false)) (fun w k ↦ uLim w k ζ) m) (s : ℂ) +
            evalMode (rhsExpr (j, false)) (fun w k ↦ uLim w k (s : ℂ)) m))
        (Set.Icc 0 T_star) s := hexp_d.add hduh_d
    have hval_eq : -(μ (j, false) m : ℂ) *
        (Complex.exp (-(μ (j, false) m : ℂ) * (s : ℂ)) * u₀ (j, false) m) +
        (-(μ (j, false) m : ℂ) * duhamelOp (μ (j, false) m)
          (fun ζ ↦ evalMode (rhsExpr (j, false)) (fun w k ↦ uLim w k ζ) m) (s : ℂ) +
          evalMode (rhsExpr (j, false)) (fun w k ↦ uLim w k (s : ℂ)) m) = dm m s := by
      have hfp_s := huLim_fp (j, false) m (s : ℂ) (ofReal_mem_halfDisk hs)
      dsimp only [picardStep] at hfp_s
      have hμ_eq : μ (j, false) m = apfcDecayRate p (S.wavevec j) m := rfl
      dsimp only [dm]
      rw [← hμ_eq, ← add_assoc, ← mul_add, ← hfp_s]
    rw [hval_eq] at hsum_d
    exact hsum_d.congr (fun y hy ↦ huLim_fp (j, false) m (y : ℂ) (ofReal_mem_halfDisk hy))
      (huLim_fp (j, false) m (s : ℂ) (ofReal_mem_halfDisk hs))
  let clampT : ℝ → ℝ := fun y ↦ max 0 (min T_star y)
  have hclampT_cont : Continuous clampT := continuous_const.max (continuous_const.min continuous_id)
  have hclampT_mem : ∀ y : ℝ, clampT y ∈ Set.Icc 0 T_star := fun y ↦
    ⟨le_max_left _ _, max_le hT_pos.le (min_le_left _ _)⟩
  have hclampT_id : ∀ y ∈ Set.Icc 0 T_star, clampT y = y := fun y hy ↦ by
    simp [clampT, min_eq_right hy.2, max_eq_right hy.1]
  let gExt : (Fin d → ℤ) → ℝ → ℂ := fun m y ↦
    (c₀ j m + ∫ u in (0 : ℝ)..y, dm m (clampT u)) * planeWave m r
  have hgExt_deriv : ∀ (m : Fin d → ℤ) (y : ℝ),
      HasDerivAt (gExt m) (dm m (clampT y) * planeWave m r) y := by
    intro m y
    have hc : Continuous (fun u : ℝ ↦ dm m (clampT u)) :=
      (hdm_cont m).comp_continuous hclampT_cont hclampT_mem
    have hi : HasDerivAt (fun s : ℝ ↦ ∫ u in (0 : ℝ)..s, dm m (clampT u))
        (dm m (clampT y)) y :=
      intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
        hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
    simpa [gExt] using (hi.const_add (c₀ j m)).mul_const (planeWave m r)
  have hgExt_eq : ∀ (m : Fin d → ℤ) (s : ℝ), s ∈ Set.Icc 0 T_star →
      gExt m s = uLim (j, false) m (s : ℂ) * planeWave m r := by
    intro m s hs
    dsimp only [gExt]
    congr 1
    have hc_dm : Continuous (fun u : ℝ ↦ dm m (clampT u)) :=
      (hdm_cont m).comp_continuous hclampT_cont hclampT_mem
    have hc_u : ContinuousOn (fun y : ℝ ↦ uLim (j, false) m (y : ℂ)) (Set.Icc 0 s) :=
      ((huLim_hb (j, false)).cont m).comp Complex.continuous_ofReal.continuousOn
        fun y hy ↦ ofReal_mem_halfDisk ⟨hy.1, hy.2.trans hs.2⟩
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1 hc_u
      (fun x hx ↦ by
        have hx_T : x ∈ Set.Icc 0 T_star := ⟨hx.1.le, hx.2.le.trans hs.2⟩
        rw [hclampT_id x hx_T]
        exact (hmode_deriv m x hx_T).hasDerivAt (Icc_mem_nhds hx.1 (hx.2.trans_le hs.2)))
      (hc_dm.intervalIntegrable 0 s)
    rw [hftc, Complex.ofReal_zero, huLim_zero j m, add_sub_cancel]
  let wC : (Fin d → ℤ) → ℂ := fun m ↦ (wLim (j, false) m : ℂ)
  have hwC : WienerSummable σ₀ wC :=
    wienerSummable_ofReal_of_realWiener (huLim_hb (j, false)).wiener
  have hw_decay_sum : Summable (fun m : Fin d → ℤ ↦
      |apfcDecayRate p (S.wavevec j) m| * wLim (j, false) m) := by
    have hs1 := wienerSummable_apfcSigmaSymbol_mul (half_lt_self hσ₀) (S.wavevec j) hwC
    have hs2 := (wienerSummable_apfcSigmaSymbol_mul (half_lt_self (half_pos hσ₀))
      (S.wavevec j) hs1).summable_norm (half_pos (half_pos hσ₀)).le
    have h0 := hwC.summable_norm hσ₀.le
    refine Summable.of_nonneg_of_le
      (fun m ↦ mul_nonneg (abs_nonneg _) ((huLim_hb (j, false)).wiener.1 m)) (fun m ↦ ?_)
      ((h0.mul_left (‖S.wavevec j‖ ^ 2 * |p.bZero|)).add
        (hs2.mul_left (‖S.wavevec j‖ ^ 2 * p.bX)))
    have hnorm_s2 : ‖(apfcSigmaSymbol (S.wavevec j) m : ℂ) *
        ((apfcSigmaSymbol (S.wavevec j) m : ℂ) * wC m)‖ =
        apfcSigmaSymbol (S.wavevec j) m ^ 2 * wLim (j, false) m := by
      rw [norm_mul, norm_mul, ← mul_assoc, Complex.norm_real, Real.norm_eq_abs, ← sq, sq_abs,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ((huLim_hb (j, false)).wiener.1 m)]
    have hnorm_wC : ‖wC m‖ = wLim (j, false) m := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ((huLim_hb (j, false)).wiener.1 m)]
    simp only [hnorm_s2, hnorm_wC, apfcDecayRate_apply]
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    calc
      ‖S.wavevec j‖ ^ 2 * |p.bZero + p.bX * apfcSigmaSymbol (S.wavevec j) m ^ 2| *
          wLim (j, false) m
        ≤ ‖S.wavevec j‖ ^ 2 * (|p.bZero| + |p.bX * apfcSigmaSymbol (S.wavevec j) m ^ 2|) *
            wLim (j, false) m :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (abs_add_le _ _) (sq_nonneg _))
            ((huLim_hb (j, false)).wiener.1 m)
      _ = ‖S.wavevec j‖ ^ 2 * |p.bZero| * wLim (j, false) m +
            ‖S.wavevec j‖ ^ 2 * p.bX *
              (apfcSigmaSymbol (S.wavevec j) m ^ 2 * wLim (j, false) m) := by
          rw [abs_of_nonneg (mul_nonneg hbX (sq_nonneg _))]; ring
  let dmBound : (Fin d → ℤ) → ℝ := fun m ↦
    |apfcDecayRate p (S.wavevec j) m| * wLim (j, false) m +
      polyMaj (rhsExpr (j, false)) wLim m
  have hdmBound_sum : Summable dmBound :=
    hw_decay_sum.add ((wienerSummable_ofReal_of_realWiener heval_lim.wiener).summable_norm hσ₀.le
      |>.congr fun m ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (heval_lim.wiener.1 m)])
  have hgExt_bound : ∀ (m : Fin d → ℤ) (y : ℝ),
      ‖dm m (clampT y) * planeWave m r‖ ≤ dmBound m := by
    intro m y
    have hy_mem := ofReal_mem_halfDisk (hclampT_mem y)
    rw [norm_mul, norm_planeWave, mul_one]
    refine (norm_add_le _ _).trans (add_le_add ?_ (heval_lim.bd m _ hy_mem))
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((huLim_hb (j, false)).bd m _ hy_mem) (abs_nonneg _)
  have hgExt_sum0 : Summable (fun m : Fin d → ℤ ↦ gExt m 0) :=
    (summable_planeWave_mul ((hc₀ j).summable hσ₀.le) r).congr fun m ↦ by simp [gExt]
  have ht_icc : t ∈ Set.Icc 0 T_star := ⟨ht.1, ht.2.le⟩
  have htsum_d := (hasDerivAt_tsum hdmBound_sum hgExt_deriv hgExt_bound hgExt_sum0 t
    ).hasDerivWithinAt (s := Set.Ico 0 T_star)
  rw [hclampT_id t ht_icc] at htsum_d
  have htsum_congr : ∀ s ∈ Set.Ico 0 T_star,
      fourierEval (fun m ↦ uLim (j, false) m (s : ℂ)) r = ∑' m : Fin d → ℤ, gExt m s := by
    intro s hs
    rw [fourierEval_apply]
    exact tsum_congr fun m ↦ (hgExt_eq m s ⟨hs.1, hs.2.le⟩).symm
  have hrhs_eq : (∑' m : Fin d → ℤ, dm m t * planeWave m r) =
      apfcRhs p S (fun l x ↦ fourierEval (fun m ↦ uLim (l, false) m (t : ℂ)) x) j r := by
    have ht_mem := ofReal_mem_halfDisk ht_icc
    have hu_t : ∀ v, WienerSummable σ₀ (fun m ↦ uLim v m (t : ℂ)) := fun v ↦ by
      rw [wienerSummable_iff]
      exact Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
        (fun m ↦ mul_le_mul_of_nonneg_left ((huLim_hb v).bd m (t : ℂ) ht_mem) (Real.exp_nonneg _))
        (huLim_hb v).wiener.2
    have hlin_sum : Summable (fun m : Fin d → ℤ ↦
        -(apfcDecayRate p (S.wavevec j) m : ℂ) * uLim (j, false) m (t : ℂ)) :=
      Summable.of_norm_bounded hw_decay_sum fun m ↦ by
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left ((huLim_hb (j, false)).bd m (t : ℂ) ht_mem) (abs_nonneg _)
    have hnl_info := evalMode_wienerSummable_and_fourierEval hσ₀.le (rhsExpr (j, false)) hu_t
    have hsplit_sum : (∑' m : Fin d → ℤ, dm m t * planeWave m r) =
        fourierEval (fun m ↦
          -(apfcDecayRate p (S.wavevec j) m : ℂ) * uLim (j, false) m (t : ℂ)) r +
          fourierEval (evalMode (rhsExpr (j, false)) (fun w k ↦ uLim w k (t : ℂ))) r := by
      simp only [dm, add_mul, fourierEval_apply]
      exact (summable_planeWave_mul hlin_sum r).tsum_add
        (summable_planeWave_mul (hnl_info.1.summable hσ₀.le) r)
    rw [hsplit_sum, hnl_info.2 r]
    have hwirt_eq : (fun v : Fin M × Bool ↦ fourierEval (fun k ↦ uLim v k (t : ℂ)) r) =
        wirtingerAssign (fun l ↦ fourierEval (fun k ↦ uLim (l, false) k (t : ℂ)) r) := by
      ext ⟨l, b⟩
      cases b
      · rfl
      · have hc_eq : (fun k ↦ uLim (l, true) k (t : ℂ)) =
            conjNegMode (fun k ↦ uLim (l, false) k (t : ℂ)) := by
          ext k
          rw [conjNegMode_apply]
          exact huLim_conj l false k t ht_icc
        rw [hc_eq, fourierEval_conjNegMode, wirtingerAssign_true]
    have hrhs_false : rhsExpr (j, false) = baseExpr j := rfl
    rw [hwirt_eq, hrhs_false, hbase_eval j]
    have hsig2 := apfcSigmaOp_iter_two_fourierEval hσ₀ (S.wavevec j) (hu_t (j, false)) r
    have hs_b0 := (hu_t (j, false)).summable hσ₀.le
    have hs_bx : Summable (fun m : Fin d → ℤ ↦
        ((apfcSigmaSymbol (S.wavevec j) m ^ 2 : ℝ) : ℂ) * uLim (j, false) m (t : ℂ)) := by
      have h1 := wienerSummable_apfcSigmaSymbol_mul (half_lt_self hσ₀) (S.wavevec j)
        (hu_t (j, false))
      refine ((wienerSummable_apfcSigmaSymbol_mul (half_lt_self (half_pos hσ₀))
        (S.wavevec j) h1).summable (half_pos (half_pos hσ₀)).le).congr fun m ↦ ?_
      push_cast; ring
    have hlin_eval : fourierEval (fun m ↦
        -(apfcDecayRate p (S.wavevec j) m : ℂ) * uLim (j, false) m (t : ℂ)) r =
        -((‖S.wavevec j‖ ^ 2 : ℝ) : ℂ) *
          ((p.bZero : ℂ) * fourierEval (fun m ↦ uLim (j, false) m (t : ℂ)) r +
            (p.bX : ℂ) * apfcSigmaOp (S.wavevec j)
              (apfcSigmaOp (S.wavevec j) (fourierEval (fun m ↦ uLim (j, false) m (t : ℂ)))) r) := by
      rw [hsig2, ← fourierEval_const_mul, ← fourierEval_const_mul,
        ← fourierEval_add (hs_b0.mul_left _) (hs_bx.mul_left _) r, ← fourierEval_const_mul]
      congr 1; ext m
      simp only [Pi.add_apply, apfcDecayRate_apply]
      push_cast; ring
    rw [hlin_eval, apfcRhs_apply, apfcVarDeriv_apply]
    ring
  rw [hrhs_eq] at htsum_d
  exact htsum_d.congr htsum_congr (htsum_congr t ht)

end Papers.arxiv_2410_22720
