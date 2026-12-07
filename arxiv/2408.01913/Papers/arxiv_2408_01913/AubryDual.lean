module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Papers.arxiv_2408_01913.OperatorBridge
public import Papers.arxiv_2408_01913.Parameters

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
import TauCeti.Analysis.Normed.Lp.Reindex

/-!
# Aubry Duality, Reflected Hopping, and Resonant Borel–Cantelli Lemma

Fourier-analytic Aubry duality machinery and Borel–Cantelli resonance exclusion for Section 8 of
`arXiv:2408.01913v2` (`\eqref{md2}`, Lemma `\ref{0e}`, `\eqref{pai}`–`\eqref{poi}`).
In line 3091 of `ShiWen-manuscript.tex`, reindexing `m = n + k` in `∑_k φ(k) ξ_{n + k}(θ)` gives
`∑_m reflectHopping φ (n - m) ξ_m(θ)`, handled via `sobolevNorm_hoppingOp_reflectHopping`.
-/

public section
noncomputable section

namespace Papers.arxiv_2408_01913

open AddCircle Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate

/-! ### 1. Potential Fourier Coefficients, Dual Potential, and Aubry Dual Operator -/

section DualOperator
/-- The `k`-th Fourier coefficient `v̂(k) = ∫_0^1 v(θ) exp(-2π i k θ) dθ` of `v : ℂ → ℂ`. -/
def potentialFourierCoeff (v : ℂ → ℂ) (k : ℤ) : ℂ :=
  ∫ θ : ℝ in (0 : ℝ)..1, v θ * Complex.exp (-2 * Real.pi * Complex.I * k * θ)
theorem potentialFourierCoeff_def (v : ℂ → ℂ) (k : ℤ) :
    potentialFourierCoeff v k =
      ∫ θ : ℝ in (0 : ℝ)..1, v θ * Complex.exp (-2 * Real.pi * Complex.I * k * θ) := by rfl
/-- Canonical lift of `v ∈ mathscr{V}_R` to `C(AddCircle (1 : ℝ), ℂ)`. -/
def liftCosinePotential {R κ₁ κ₂ : ℝ} {v : ℂ → ℂ}
    (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) : C(AddCircle (1 : ℝ), ℂ) :=
  have hper_real : Function.Periodic (fun x : ℝ ↦ v x) 1 := fun x ↦ by
    dsimp only; rw [Complex.ofReal_add, Complex.ofReal_one,
      ((isCosineTypePotentialOn_def R κ₁ κ₂ v).mp hv).2.2.2.1]
  ⟨hper_real.lift, (hv.continuousOn.comp_continuous Complex.continuous_ofReal fun x ↦
    ofReal_mem_complexStrip
      ((isCosineTypePotentialOn_def R κ₁ κ₂ v).mp hv).1.le x).quotient_liftOn' _⟩
@[simp] theorem liftCosinePotential_coe {R κ₁ κ₂ : ℝ} {v : ℂ → ℂ}
    (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) (x : ℝ) :
    liftCosinePotential hv (x : AddCircle (1 : ℝ)) = v x := by rfl
/-- `potentialFourierCoeff v k` agrees with `fourierCoeff (liftCosinePotential hv) k`. -/
theorem potentialFourierCoeff_eq_fourierCoeff {R κ₁ κ₂ : ℝ} {v : ℂ → ℂ}
    (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) (k : ℤ) :
    have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
    potentialFourierCoeff v k = fourierCoeff (liftCosinePotential hv) k := by
  intro _; rw [fourierCoeff_eq_intervalIntegral _ k 0]
  simp only [one_div, inv_one, one_smul, zero_add, smul_eq_mul, potentialFourierCoeff_def]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  change v θ * Complex.exp (-2 * Real.pi * Complex.I * k * θ) =
    @fourier 1 (-k) (θ : AddCircle (1 : ℝ)) * v θ
  rw [fourier_coe_apply]; simp only [Complex.ofReal_one, div_one, Int.cast_neg]; ring_nf
/-- Exponential Fourier decay `‖v̂(k)‖ ≤ |v|_R * exp(-2π |k| R)` for `1`-periodic analytic `v`. -/
theorem norm_potentialFourierCoeff_le_exp {R : ℝ} (hR : 0 < R) {v : ℂ → ℂ}
    (hper : ∀ z, v (z + 1) = v z) (hanal : AnalyticOnNhd ℂ v (complexStrip R)) (k : ℤ) :
    ‖potentialFourierCoeff v k‖ ≤
      stripSupNorm R v * Real.exp (-(2 * Real.pi * (k.natAbs : ℝ) * R)) := by
  let y : ℝ := if 0 ≤ k then -R else R
  have hy : |y| ≤ R := by dsimp only [y]; split_ifs <;> simp [abs_of_pos hR]
  let g : ℂ → ℂ := fun ζ ↦ v ζ * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * ζ)
  have hsub : Set.uIcc (0 : ℝ) 1 ×ℂ Set.uIcc (0 : ℝ) y ⊆ complexStrip R := by
    rintro ζ ⟨_, hζim⟩; rw [mem_complexStrip]; change ζ.im ∈ Set.uIcc 0 y at hζim
    obtain ⟨hy1, hy2⟩ := abs_le.mp hy; rcases le_total 0 y with hy0 | hy0
    · rw [Set.uIcc_of_le hy0] at hζim; exact abs_le.mpr ⟨by linarith [hζim.1], by linarith [hζim.2]⟩
    · rw [Set.uIcc_of_ge hy0] at hζim; exact abs_le.mpr ⟨by linarith [hζim.1], by linarith [hζim.2]⟩
  have hdiff : DifferentiableOn ℂ g (Set.uIcc (0 : ℝ) 1 ×ℂ Set.uIcc (0 : ℝ) y) :=
    (hanal.differentiableOn.mono hsub).mul (Complex.differentiable_exp.comp
      ((differentiable_const _).mul differentiable_id)).differentiableOn
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g 0
    (1 + (y : ℂ) * Complex.I) (by simpa using hdiff)
  have hg_per (t : ℝ) : g (1 + (t : ℂ) * Complex.I) = g ((t : ℂ) * Complex.I) := by
    dsimp only [g]; rw [show (1 : ℂ) + (t : ℂ) * Complex.I = (t : ℂ) * Complex.I + 1 by ring, hper]
    congr 1; rw [show -2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((t : ℂ) * Complex.I + 1) =
        -2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((t : ℂ) * Complex.I) +
          ((-k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simp only [Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.one_re, Complex.mul_re,
    Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self,
    add_zero, Complex.add_im, Complex.one_im, Complex.mul_im, zero_add, Complex.ofReal_zero,
    zero_mul, Complex.ofReal_one] at hrect
  rw [intervalIntegral.integral_congr fun t _ ↦ hg_per t, add_sub_cancel_right] at hrect
  rw [show potentialFourierCoeff v k =
      ∫ θ : ℝ in (0 : ℝ)..1, g ((θ : ℂ) + (y : ℂ) * Complex.I) from sub_eq_zero.mp hrect]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := stripSupNorm R v *
      Real.exp (-(2 * Real.pi * (k.natAbs : ℝ) * R))) fun θ _ ↦ ?_).trans_eq (by simp)
  dsimp only [g]; rw [norm_mul, Complex.norm_exp]
  have hfn := norm_le_stripSupNorm hper hanal.continuousOn
    (show (θ : ℂ) + (y : ℂ) * Complex.I ∈ complexStrip R by simpa [mem_complexStrip] using hy)
  have hre : 2 * Real.pi * (k : ℝ) * y = -(2 * Real.pi * (k.natAbs : ℝ) * R) := by
    cases k with
    | ofNat n => simp only [y, Int.ofNat_eq_natCast, Nat.cast_nonneg, ↓reduceIte,
        Int.natAbs_natCast, Int.cast_natCast]; ring
    | negSucc n => simp only [y, not_le.mpr (Int.negSucc_lt_zero n), ↓reduceIte,
        Int.natAbs_negSucc, Int.cast_negSucc, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]; ring
  rw [show (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((θ : ℂ) + (y : ℂ) * Complex.I)).re =
      2 * Real.pi * (k : ℝ) * y by simp, hre]
  exact mul_le_mul_of_nonneg_right hfn (Real.exp_pos _).le
/-- Absolute summability `Summable (fun k ↦ ‖potentialFourierCoeff v k‖)` for `v ∈ mathscr{V}_R`. -/
theorem summable_norm_potentialFourierCoeff {R κ₁ κ₂ : ℝ} {v : ℂ → ℂ}
    (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) :
    Summable fun k : ℤ ↦ ‖potentialFourierCoeff v k‖ := by
  rcases (isCosineTypePotentialOn_def R κ₁ κ₂ v).mp hv with ⟨hR, _, _, hper, hanal, _⟩
  let r : ℝ := Real.exp (-(2 * Real.pi * R))
  have hgeom : Summable fun n : ℕ ↦ stripSupNorm R v * r ^ n :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos]))).mul_left _
  have hdom : Summable fun k : ℤ ↦ stripSupNorm R v * r ^ k.natAbs :=
    Summable.of_nat_of_neg (by simpa using hgeom) (by simpa using hgeom)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hdom
  refine (norm_potentialFourierCoeff_le_exp hR hper hanal k).trans_eq ?_
  dsimp only [r]; rw [← Real.exp_nat_mul]; congr 2; ring
/-- Uniform Fourier series expansion of `liftCosinePotential hv` on `AddCircle (1 : ℝ)`. -/
theorem hasSum_fourier_liftCosinePotential {R κ₁ κ₂ : ℝ} {v : ℂ → ℂ}
    (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) :
    have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
    HasSum (fun k : ℤ ↦ potentialFourierCoeff v k • @fourier 1 k) (liftCosinePotential hv) := by
  intro _
  have hvc_eq : fourierCoeff (liftCosinePotential hv) = potentialFourierCoeff v :=
    funext fun k ↦ (potentialFourierCoeff_eq_fourierCoeff hv k).symm
  have h := hasSum_fourier_series_of_summable
    (hvc_eq ▸ (summable_norm_potentialFourierCoeff hv).of_norm)
  rwa [hvc_eq] at h
/-- Pointwise Fourier series expansion `v(θ) = ∑' k : ℤ, v̂(k) exp(2π i k θ)` for `θ : ℝ`. -/
theorem hasSum_potentialFourierCoeff {R κ₁ κ₂ : ℝ} {v : ℂ → ℂ}
    (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) (θ : ℝ) :
    HasSum (fun k : ℤ ↦
      potentialFourierCoeff v k * Complex.exp (2 * Real.pi * Complex.I * k * θ)) (v θ) := by
  have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  have hvc_eq : fourierCoeff (liftCosinePotential hv) = potentialFourierCoeff v :=
    funext fun k ↦ (potentialFourierCoeff_eq_fourierCoeff hv k).symm
  have h := has_pointwise_sum_fourier_series_of_summable
    (hvc_eq ▸ (summable_norm_potentialFourierCoeff hv).of_norm) (θ : AddCircle (1 : ℝ))
  rw [liftCosinePotential_coe] at h
  exact h.congr_fun fun k ↦ by
    rw [hvc_eq, smul_eq_mul, fourier_coe_apply]; simp only [Complex.ofReal_one, div_one]
/-- The Aubry dual potential `u(x) = ∑' n : ℤ^d, φ(n) exp(2π i n · x)` on `ℝ^d` (`\eqref{md2}`). -/
def dualPotential {d : ℕ} (φ : (Fin d → ℤ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  ∑' n : Fin d → ℤ, φ n * Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℝ) * x i)
theorem dualPotential_def {d : ℕ} (φ : (Fin d → ℤ) → ℂ) (x : Fin d → ℝ) :
    dualPotential φ x = ∑' n : Fin d → ℤ,
      φ n * Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℝ) * x i) := by rfl
@[simp] theorem dualPotential_add_int {d : ℕ} (φ : (Fin d → ℤ) → ℂ) (x : Fin d → ℝ)
    (m : Fin d → ℤ) : dualPotential φ (x + fun i ↦ (m i : ℝ)) = dualPotential φ x := by
  rw [dualPotential_def, dualPotential_def]; refine tsum_congr fun n ↦ congrArg (φ n * ·) ?_
  have hsum : (∑ i : Fin d, (n i : ℝ) * (x i + (m i : ℝ))) =
      (∑ i : Fin d, (n i : ℝ) * x i) + ((∑ i : Fin d, n i * m i : ℤ) : ℝ) := by
    push_cast; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ mul_add _ _ _
  simp only [Pi.add_apply]; rw [hsum, Complex.ofReal_add, Complex.ofReal_intCast,
    show 2 * (Real.pi : ℂ) * Complex.I *
        (((∑ i : Fin d, (n i : ℝ) * x i : ℝ) : ℂ) + ((∑ i : Fin d, n i * m i : ℤ) : ℂ)) =
      2 * (Real.pi : ℂ) * Complex.I * ((∑ i : Fin d, (n i : ℝ) * x i : ℝ) : ℂ) +
        ((∑ i : Fin d, n i * m i : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
/-- Descent of `dualPotential` to `Fin d → AddCircle (1 : ℝ)`. -/
def dualPotentialCircle {d : ℕ} (φ : (Fin d → ℤ) → ℂ) (x : Fin d → AddCircle (1 : ℝ)) : ℂ :=
  ∑' n : Fin d → ℤ, φ n * ∏ i : Fin d, @fourier 1 (n i) (x i)
@[simp] theorem dualPotentialCircle_coe {d : ℕ} (φ : (Fin d → ℤ) → ℂ) (x : Fin d → ℝ) :
    dualPotentialCircle φ (fun i ↦ (x i : AddCircle (1 : ℝ))) = dualPotential φ x := by
  unfold dualPotentialCircle; rw [dualPotential_def]
  refine tsum_congr fun n ↦ congrArg (φ n * ·) ?_
  simp_rw [fourier_coe_apply, Complex.ofReal_one, div_one]
  rw [← Complex.exp_sum, Complex.ofReal_sum, Finset.mul_sum]
  exact congrArg Complex.exp (Finset.sum_congr rfl fun i _ ↦ by push_cast; ring)
/-- Uniform bound `‖dualPotential φ x‖ ≤ ∑' n, ‖φ n‖` whenever `φ ∈ ℓ¹(ℤ^d)`. -/
theorem norm_dualPotential_le {d : ℕ} {φ : (Fin d → ℤ) → ℂ}
    (hφ : Summable fun n : Fin d → ℤ ↦ ‖φ n‖) (x : Fin d → ℝ) :
    ‖dualPotential φ x‖ ≤ ∑' n : Fin d → ℤ, ‖φ n‖ := by
  rw [dualPotential_def]
  have hnorm_eq (n : Fin d → ℤ) :
      ‖φ n * Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℝ) * x i)‖ = ‖φ n‖ := by
    rw [norm_mul, Complex.norm_exp, show (2 * (Real.pi : ℂ) * Complex.I *
      ((∑ i : Fin d, (n i : ℝ) * x i : ℝ) : ℂ)).re = 0 by simp, Real.exp_zero, mul_one]
  exact (norm_tsum_le_tsum_norm (hφ.congr fun n ↦ (hnorm_eq n).symm)).trans_eq
    (tsum_congr hnorm_eq)
private lemma intShiftVec_mem (k : ℤ) (ψ : lp (fun _ : ℤ ↦ ℂ) 2) :
    Memℓp (fun l : ℤ ↦ ψ (l - k)) 2 := by
  simpa only [Set.indicator_univ, Function.comp_def] using (lp.memℓp ψ).indicator_comp
    (s := Set.univ) (g := fun l : ℤ ↦ l - k) sub_left_injective.injOn
private def intShiftCLM (k : ℤ) : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦ ⟨fun l ↦ ψ (l - k), intShiftVec_mem k ψ⟩,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun ψ ↦ by
      rw [one_mul]; exact lp.norm_le_of_forall_eq_indicator_comp (f := ψ)
        (f' := ⟨fun l ↦ ψ (l - k), intShiftVec_mem k ψ⟩)
        (s := Set.univ) (g := fun l : ℤ ↦ l - k) sub_left_injective.injOn fun _ ↦ by simp
/-- Bounded `1`-dimensional Toeplitz operator `W_c` on `ℓ²(ℤ; ℂ)` (totalized outside `ℓ¹`). -/
def toeplitzIntOp (c : ℤ → ℂ) : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  let _ : Decidable (Summable fun k : ℤ ↦ ‖c k‖) := Classical.dec _
  if Summable fun k : ℤ ↦ ‖c k‖ then ∑' k : ℤ, c k • intShiftCLM k else 0
theorem toeplitzIntOp_apply {c : ℤ → ℂ} (hc : Summable fun k : ℤ ↦ ‖c k‖)
    (ψ : lp (fun _ : ℤ ↦ ℂ) 2) (l : ℤ) :
    toeplitzIntOp c ψ l = ∑' l' : ℤ, c (l - l') * ψ l' := by
  unfold toeplitzIntOp; dsimp only; simp only [hc, ↓reduceIte]
  have hsum_op : Summable fun k : ℤ ↦ c k • intShiftCLM k := Summable.of_norm_bounded hc fun k ↦ by
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (LinearMap.mkContinuous_norm_le _ zero_le_one _)
  let ev : (lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) →L[ℂ] ℂ :=
    (lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 l).comp (ContinuousLinearMap.apply ℂ _ ψ)
  change ev (∑' k : ℤ, c k • intShiftCLM k) = _
  rw [← (ev.hasSum hsum_op.hasSum).tsum_eq, ← (Equiv.subLeft l).tsum_eq]
  exact tsum_congr fun l' ↦ by
    change c (l - l') * ψ (l - (l - l')) = c (l - l') * ψ l'; rw [sub_sub_cancel]
/-- Bounded diagonal multiplication operator on `ℓ²(ℤ; ℂ)` (totalized when unbounded). -/
def diagIntOp (g : ℤ → ℂ) : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  let _ : Decidable (Memℓp g ⊤) := Classical.dec _
  if h : Memℓp g ⊤ then lp.diagonalCLM (p := 2) ⟨g, h⟩ else 0
theorem diagIntOp_apply {g : ℤ → ℂ} (hg : BddAbove (Set.range fun l : ℤ ↦ ‖g l‖))
    (ψ : lp (fun _ : ℤ ↦ ℂ) 2) (l : ℤ) : diagIntOp g ψ l = g l * ψ l := by
  have hmem : Memℓp g ⊤ := memℓp_infty hg; unfold diagIntOp; dsimp only; simp [hmem]
/-- The Aubry dual operator `W_{v̂} + ε diag(l ↦ u(x + l • ω))` on `ℓ²(ℤ; ℂ)` (`\eqref{md2}`). -/
def aubryDualOp {d : ℕ} (v : ℂ → ℂ) (ω : Fin d → ℝ) (φ : (Fin d → ℤ) → ℂ) (ε : ℂ)
    (x : Fin d → ℝ) : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  toeplitzIntOp (potentialFourierCoeff v) + ε • diagIntOp (fun l : ℤ ↦ dualPotential φ (x + l • ω))
theorem aubryDualOp_def {d : ℕ} (v : ℂ → ℂ) (ω : Fin d → ℝ) (φ : (Fin d → ℤ) → ℂ) (ε : ℂ)
    (x : Fin d → ℝ) : aubryDualOp v ω φ ε x = toeplitzIntOp (potentialFourierCoeff v) +
      ε • diagIntOp (fun l : ℤ ↦ dualPotential φ (x + l • ω)) := by rfl
@[simp] theorem aubryDualOp_add_int {d : ℕ} (v : ℂ → ℂ) (ω : Fin d → ℝ) (φ : (Fin d → ℤ) → ℂ)
    (ε : ℂ) (x : Fin d → ℝ) (m : Fin d → ℤ) :
    aubryDualOp v ω φ ε (x + fun i ↦ (m i : ℝ)) = aubryDualOp v ω φ ε x := by
  rw [aubryDualOp_def, aubryDualOp_def]; congr 3; ext l
  rw [show x + (fun i ↦ (m i : ℝ)) + l • ω = (x + l • ω) + fun i ↦ (m i : ℝ) by abel,
    dualPotential_add_int]
/-- Coordinate action of `aubryDualOp` matching `\eqref{md2}` and line 3058. -/
theorem aubryDualOp_apply {d : ℕ} {v : ℂ → ℂ} (ω : Fin d → ℝ) {φ : (Fin d → ℤ) → ℂ}
    (hv : Summable fun k : ℤ ↦ ‖potentialFourierCoeff v k‖)
    (hφ : Summable fun n : Fin d → ℤ ↦ ‖φ n‖)
    (ε : ℂ) (x : Fin d → ℝ) (ψ : lp (fun _ : ℤ ↦ ℂ) 2) (l : ℤ) :
    aubryDualOp v ω φ ε x ψ l =
      (∑' l' : ℤ, potentialFourierCoeff v (l - l') * ψ l') +
        ε * dualPotential φ (x + l • ω) * ψ l := by
  have hbdd : BddAbove (Set.range fun l : ℤ ↦ ‖dualPotential φ (x + l • ω)‖) :=
    ⟨∑' n : Fin d → ℤ, ‖φ n‖, by rintro _ ⟨l, rfl⟩; exact norm_dualPotential_le hφ _⟩
  rw [aubryDualOp_def, add_apply, smul_apply, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul, toeplitzIntOp_apply hv, diagIntOp_apply hbdd, mul_assoc]
end DualOperator
/-! ### 2. Reflected Hopping Kernel (`reflectHopping`) -/
section ReflectHopping
variable {d : ℕ}
/-- Reflected hopping kernel `reflectHopping φ k = φ (-k)`. -/
def reflectHopping (φ : (Fin d → ℤ) → ℂ) : (Fin d → ℤ) → ℂ := fun k ↦ φ (-k)
theorem reflectHopping_def (φ : (Fin d → ℤ) → ℂ) : reflectHopping φ = fun k ↦ φ (-k) := by rfl
@[grind =] theorem reflectHopping_apply (φ : (Fin d → ℤ) → ℂ) (k : Fin d → ℤ) :
    reflectHopping φ k = φ (-k) := by rfl
theorem reflectHopping_zero (φ : (Fin d → ℤ) → ℂ) : reflectHopping φ 0 = φ 0 := by
  simp [reflectHopping_apply]
@[simp] theorem reflectHopping_reflectHopping (φ : (Fin d → ℤ) → ℂ) :
    reflectHopping (reflectHopping φ) = φ := by ext k; simp [reflectHopping_apply]
theorem tsum_nnnorm_reflectHopping (φ : (Fin d → ℤ) → ℂ) :
    (∑' k : Fin d → ℤ, (‖reflectHopping φ k‖₊ : ℝ≥0∞)) = ∑' k : Fin d → ℤ, (‖φ k‖₊ : ℝ≥0∞) := by
  simp_rw [reflectHopping_apply]; exact (Equiv.neg (Fin d → ℤ)).tsum_eq fun k ↦ (‖φ k‖₊ : ℝ≥0∞)
theorem tsum_norm_reflectHopping (φ : (Fin d → ℤ) → ℂ) :
    (∑' k : Fin d → ℤ, ‖reflectHopping φ k‖) = ∑' k : Fin d → ℤ, ‖φ k‖ := by
  simp_rw [reflectHopping_apply]; exact (Equiv.neg (Fin d → ℤ)).tsum_eq fun k ↦ ‖φ k‖
theorem summable_norm_reflectHopping_iff (φ : (Fin d → ℤ) → ℂ) :
    Summable (fun k : Fin d → ℤ ↦ ‖reflectHopping φ k‖) ↔ Summable (fun k : Fin d → ℤ ↦ ‖φ k‖) := by
  simp_rw [reflectHopping_apply]
  exact (Equiv.neg (Fin d → ℤ)).summable_iff (f := fun k : Fin d → ℤ ↦ ‖φ k‖)
@[simp] theorem vecSobolevNorm_reflectHopping (α : ℝ) (φ : (Fin d → ℤ) → ℂ) :
    vecSobolevNorm α (reflectHopping φ) = vecSobolevNorm α φ := by
  rw [vecSobolevNorm_def, vecSobolevNorm_def, ← (Equiv.neg (Fin d → ℤ)).tsum_eq]
  exact tsum_congr fun k ↦ by simp [reflectHopping_apply, norm_neg]
/-- `sobolevNorm α (hoppingOp (reflectHopping φ)) = sobolevNorm α (hoppingOp φ)` for all `α : ℝ`. -/
@[simp] theorem sobolevNorm_hoppingOp_reflectHopping (α : ℝ) (φ : (Fin d → ℤ) → ℂ) :
    sobolevNorm α (hoppingOp (reflectHopping φ)) = sobolevNorm α (hoppingOp φ) := by
  by_cases hφ : (∑' k : Fin d → ℤ, (‖φ k‖₊ : ℝ≥0∞)) < ⊤
  · rw [sobolevNorm_hoppingOp α (by rwa [tsum_nnnorm_reflectHopping]), sobolevNorm_hoppingOp α hφ,
      ← (Equiv.neg (Fin d → ℤ)).tsum_eq]
    exact tsum_congr fun k ↦ by simp [reflectHopping_apply, norm_neg]
  · have href : ¬ (∑' k : Fin d → ℤ, (‖reflectHopping φ k‖₊ : ℝ≥0∞)) < ⊤ := by
      rwa [tsum_nnnorm_reflectHopping]
    rw [hoppingOp_def, hoppingOp_def]; split_ifs; rfl
end ReflectHopping
/-! ### 3. Aubry Duality Bridge (`\eqref{pai}`–`\eqref{poi}`, lines 3056–3096) -/
section AubryDualityBridge
private lemma volume_unitAddCircle_eq_haar :
    have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
    (volume : Measure (AddCircle (1 : ℝ))) = @haarAddCircle (1 : ℝ) ⟨one_pos⟩ := by
  intro _; rw [AddCircle.volume_eq_smul_haarAddCircle]; simp
private lemma ae_real_of_ae_unitAddCircle {P : AddCircle (1 : ℝ) → Prop}
    (h : ∀ᵐ z : AddCircle (1 : ℝ) ∂volume, P z) : ∀ᵐ θ : ℝ ∂volume, P (θ : AddCircle (1 : ℝ)) := by
  have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩; rw [ae_iff] at h ⊢
  let S : Set ℝ := {θ : ℝ | ¬ P (θ : AddCircle (1 : ℝ))}
  have hcov : S ⊆ ⋃ m : ℤ, S ∩ Set.Ioc (m : ℝ) ((m : ℝ) + 1) := fun θ hθ ↦
    Set.mem_iUnion.mpr ⟨⌈θ⌉ - 1, hθ, by
      rw [Set.mem_Ioc]; push_cast
      exact ⟨by linarith [Int.ceil_lt_add_one θ], by linarith [Int.le_ceil θ]⟩⟩
  refine measure_mono_null hcov (measure_iUnion_null fun m ↦ ?_)
  have hmp := (UnitAddCircle.measurePreserving_mk (m : ℝ)).quasiMeasurePreserving.ae h
  rwa [ae_iff, Measure.restrict_apply' measurableSet_Ioc] at hmp
/-- The `L²` Fourier synthesis `F = fourierBasis.repr.symm ψ` on `AddCircle (1 : ℝ)`. -/
def aubryDualWave (ψ : lp (fun _ : ℤ ↦ ℂ) 2) : AddCircle (1 : ℝ) → ℂ :=
  have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  ⇑((@fourierBasis (1 : ℝ) ⟨one_pos⟩).repr.symm ψ)
theorem aubryDualWave_def (ψ : lp (fun _ : ℤ ↦ ℂ) 2) :
    have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
    aubryDualWave ψ = ⇑((@fourierBasis (1 : ℝ) ⟨one_pos⟩).repr.symm ψ) := by intro _; rfl
/-- Modulated quasi-periodic orbit `ξ_n(θ) = exp(2π i n · x) F(θ + n · ω)` on `AddCircle 1`. -/
def aubryDualSeq {d : ℕ} (x ω : Fin d → ℝ) (ψ : lp (fun _ : ℤ ↦ ℂ) 2)
    (n : Fin d → ℤ) (θ : AddCircle (1 : ℝ)) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℝ) * x i) *
    aubryDualWave ψ (θ + (dotOmega n ω : AddCircle (1 : ℝ)))
theorem aubryDualSeq_def {d : ℕ} (x ω : Fin d → ℝ) (ψ : lp (fun _ : ℤ ↦ ℂ) 2)
    (n : Fin d → ℤ) (θ : AddCircle (1 : ℝ)) :
    aubryDualSeq x ω ψ n θ = Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℝ) * x i) *
      aubryDualWave ψ (θ + (dotOmega n ω : AddCircle (1 : ℝ))) := by rfl
@[simp] theorem aubryDualSeq_zero {d : ℕ} (x ω : Fin d → ℝ) (ψ : lp (fun _ : ℤ ↦ ℂ) 2)
    (θ : AddCircle (1 : ℝ)) : aubryDualSeq x ω ψ 0 θ = aubryDualWave ψ θ := by
  simp [aubryDualSeq_def, dotOmega_zero]
@[simp] theorem norm_aubryDualSeq {d : ℕ} (x ω : Fin d → ℝ) (ψ : lp (fun _ : ℤ ↦ ℂ) 2)
    (n : Fin d → ℤ) (θ : AddCircle (1 : ℝ)) :
    ‖aubryDualSeq x ω ψ n θ‖ = ‖aubryDualWave ψ (θ + (dotOmega n ω : AddCircle (1 : ℝ)))‖ := by
  rw [aubryDualSeq_def, norm_mul, Complex.norm_exp,
    show (2 * (Real.pi : ℂ) * Complex.I * ((∑ i : Fin d, (n i : ℝ) * x i : ℝ) : ℂ)).re = 0 by
      simp, Real.exp_zero, one_mul]
@[simp] theorem nnnorm_aubryDualSeq {d : ℕ} (x ω : Fin d → ℝ) (ψ : lp (fun _ : ℤ ↦ ℂ) 2)
    (n : Fin d → ℤ) (θ : AddCircle (1 : ℝ)) :
    ‖aubryDualSeq x ω ψ n θ‖₊ = ‖aubryDualWave ψ (θ + (dotOmega n ω : AddCircle (1 : ℝ)))‖₊ :=
  Subtype.ext (norm_aubryDualSeq x ω ψ n θ)
theorem measurable_aubryDualWave (ψ : lp (fun _ : ℤ ↦ ℂ) 2) : Measurable (aubryDualWave ψ) :=
  let _ : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  (Lp.stronglyMeasurable ((@fourierBasis (1 : ℝ) ⟨one_pos⟩).repr.symm ψ)).measurable
theorem memLp_aubryDualWave (ψ : lp (fun _ : ℤ ↦ ℂ) 2) :
    MemLp (aubryDualWave ψ) 2 (volume : Measure (AddCircle (1 : ℝ))) := by
  have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩; rw [volume_unitAddCircle_eq_haar]
  exact Lp.memLp ((@fourierBasis (1 : ℝ) ⟨one_pos⟩).repr.symm ψ)
theorem fourierCoeff_aubryDualWave (ψ : lp (fun _ : ℤ ↦ ℂ) 2) (l : ℤ) :
    have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
    fourierCoeff (aubryDualWave ψ) l = ψ l := by
  intro _; rw [aubryDualWave_def, ← fourierBasis_repr, LinearIsometryEquiv.apply_symm_apply]
/-- **Parseval identity (`\eqref{pai}`)**: `∫ θ : AddCircle 1, ‖F θ‖^2 ∂volume = ‖ψ‖^2`. -/
theorem integral_norm_sq_aubryDualWave (ψ : lp (fun _ : ℤ ↦ ℂ) 2) :
    (∫ θ : AddCircle (1 : ℝ), ‖aubryDualWave ψ θ‖ ^ 2 ∂volume) = ‖ψ‖ ^ 2 := by
  have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩; rw [volume_unitAddCircle_eq_haar]
  have h1 := hasSum_sq_fourierCoeff ((@fourierBasis (1 : ℝ) ⟨one_pos⟩).repr.symm ψ)
  change HasSum (fun i : ℤ ↦ ‖fourierCoeff (aubryDualWave ψ) i‖ ^ 2) _ at h1
  simp_rw [fourierCoeff_aubryDualWave] at h1
  exact h1.unique (by simpa using lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) ψ)
/-- Non-vanishing almost everywhere (`\eqref{pai}`): if `ψ ≠ 0`, then `¬ (F =ᵐ[volume] 0)`. -/
theorem not_ae_zero_aubryDualWave {ψ : lp (fun _ : ℤ ↦ ℂ) 2} (hψ : ψ ≠ 0) :
    ¬ (aubryDualWave ψ =ᵐ[volume] 0) := fun hae ↦ by
  have hint := integral_congr_ae (μ := volume) (f := fun θ ↦ ‖aubryDualWave ψ θ‖ ^ 2) (g := 0)
    (by filter_upwards [hae] with θ hθ; simp [hθ])
  rw [integral_norm_sq_aubryDualWave, Pi.zero_def, integral_zero] at hint
  exact hψ (norm_eq_zero.mp (sq_eq_zero_iff.mp hint))
private lemma measurable_aubryDualSeq {d : ℕ} (x ω : Fin d → ℝ)
    (ψ : lp (fun _ : ℤ ↦ ℂ) 2) (k : Fin d → ℤ) : Measurable (aubryDualSeq x ω ψ k) :=
  measurable_const.mul ((measurable_aubryDualWave ψ).comp (measurable_id.add_const _))
/-- **Almost-everywhere polynomial bound (`\eqref{xizz}`, lines 3078–3083)**. -/
theorem ae_exists_poly_bound_aubryDualSeq {d : ℕ} (x ω : Fin d → ℝ) (ψ : lp (fun _ : ℤ ↦ ℂ) 2) :
    ∀ᵐ θ : AddCircle (1 : ℝ) ∂volume,
      ∃ C_θ > 0, ∀ n : Fin d → ℤ, ‖aubryDualSeq x ω ψ n θ‖ ≤ C_θ * (1 + ‖n‖) ^ d := by
  have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  have hrc : rowsConst d (2 * (d : ℝ)) < ⊤ := by
    by_cases hd : d = 0
    · subst hd; rw [rowsConst_def, tsum_fintype]
      exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top
    · exact rowsConst_lt_top d (by linarith [Nat.cast_pos (α := ℝ).mpr (Nat.pos_of_ne_zero hd)])
  rw [rowsConst_def] at hrc
  let g : (Fin d → ℤ) → AddCircle (1 : ℝ) → ℝ≥0∞ := fun n θ ↦
    ENNReal.ofReal ((1 + ‖n‖) ^ (-(2 * (d : ℝ)))) * ENNReal.ofReal (‖aubryDualSeq x ω ψ n θ‖ ^ 2)
  have hg_meas (n : Fin d → ℤ) : Measurable (g n) :=
    (((measurable_aubryDualSeq x ω ψ n).norm.pow_const 2).ennreal_ofReal).const_mul _
  have hlint_F : (∫⁻ θ : AddCircle (1 : ℝ), ENNReal.ofReal (‖aubryDualWave ψ θ‖ ^ 2) ∂volume) =
      ENNReal.ofReal (‖ψ‖ ^ 2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((memLp_aubryDualWave ψ).integrable_norm_pow (by norm_num))
      (ae_of_all _ fun _ ↦ sq_nonneg _), integral_norm_sq_aubryDualWave]
  have hlint_n (n : Fin d → ℤ) : (∫⁻ θ : AddCircle (1 : ℝ), g n θ ∂volume) =
      ENNReal.ofReal ((1 + ‖n‖) ^ (-(2 * (d : ℝ)))) * ENNReal.ofReal (‖ψ‖ ^ 2) := by
    dsimp only [g]
    rw [lintegral_const_mul _ (((measurable_aubryDualSeq x ω ψ n).norm.pow_const 2).ennreal_ofReal)]
    congr 1; simp_rw [norm_aubryDualSeq]
    rw [(measurePreserving_add_right (volume : Measure (AddCircle (1 : ℝ)))
      (dotOmega n ω : AddCircle (1 : ℝ))).lintegral_comp_emb
      (MeasurableEquiv.addRight _).measurableEmbedding
      (fun θ ↦ ENNReal.ofReal (‖aubryDualWave ψ θ‖ ^ 2)), hlint_F]
  have htot_lt : (∫⁻ θ : AddCircle (1 : ℝ), ∑' n : Fin d → ℤ, g n θ ∂volume) < ⊤ := by
    rw [lintegral_tsum fun n ↦ (hg_meas n).aemeasurable]; simp_rw [hlint_n, ENNReal.tsum_mul_right]
    exact ENNReal.mul_lt_top hrc ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top (Measurable.tsum hg_meas) htot_lt.ne] with θ hθ_lt
  let S : ℝ := (∑' n : Fin d → ℤ, g n θ).toReal
  refine ⟨Real.sqrt S + 1, by positivity, fun n ↦ ?_⟩
  have hpos : 0 < 1 + ‖n‖ := by linarith [norm_nonneg n]
  have htr := ENNReal.toReal_mono hθ_lt.ne (le_tsum (fun m ↦ g m θ) n); dsimp only [g] at htr
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hpos.le _),
    ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg hpos.le _) (sq_nonneg _))] at htr
  have hpow_eq : (1 + ‖n‖) ^ (-(2 * (d : ℝ))) * ((1 + ‖n‖) ^ d) ^ 2 = 1 := by
    rw [← pow_mul, ← Real.rpow_natCast, Nat.cast_mul, Nat.cast_ofNat, mul_comm (d : ℝ) 2,
      ← Real.rpow_add hpos, neg_add_cancel, Real.rpow_zero]
  have hsq : ‖aubryDualSeq x ω ψ n θ‖ ^ 2 ≤ S * ((1 + ‖n‖) ^ d) ^ 2 :=
    calc ‖aubryDualSeq x ω ψ n θ‖ ^ 2
        = (1 + ‖n‖) ^ (-(2 * (d : ℝ))) * ‖aubryDualSeq x ω ψ n θ‖ ^ 2 * ((1 + ‖n‖) ^ d) ^ 2 := by
          rw [mul_comm _ (‖aubryDualSeq x ω ψ n θ‖ ^ 2), mul_assoc, hpow_eq, mul_one]
      _ ≤ S * ((1 + ‖n‖) ^ d) ^ 2 := mul_le_mul_of_nonneg_right htr (sq_nonneg _)
  have hsqrt : ‖aubryDualSeq x ω ψ n θ‖ ≤ Real.sqrt S * (1 + ‖n‖) ^ d := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (pow_nonneg hpos.le d),
      ← Real.sqrt_mul ENNReal.toReal_nonneg]
    exact Real.sqrt_le_sqrt hsq
  exact hsqrt.trans (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hpos.le d))
private def hoppingOrbitSum {d : ℕ} (φ : (Fin d → ℤ) → ℂ) (x ω : Fin d → ℝ)
    (ψ : lp (fun _ : ℤ ↦ ℂ) 2) (θ : AddCircle (1 : ℝ)) : ℂ :=
  ∑' k : Fin d → ℤ, φ k * aubryDualSeq x ω ψ k θ
private lemma ae_summable_and_eLpNorm_hoppingOrbitSum {d : ℕ} {φ : (Fin d → ℤ) → ℂ}
    (hφ : Summable fun k : Fin d → ℤ ↦ ‖φ k‖) (x ω : Fin d → ℝ) (ψ : lp (fun _ : ℤ ↦ ℂ) 2) :
    (∀ᵐ θ : AddCircle (1 : ℝ) ∂volume,
      Summable fun k : Fin d → ℤ ↦ ‖φ k * aubryDualSeq x ω ψ k θ‖) ∧
    eLpNorm (hoppingOrbitSum φ x ω ψ) 2 volume ≤
      ENNReal.ofReal (∑' k : Fin d → ℤ, ‖φ k‖) * eLpNorm (aubryDualWave ψ) 2 volume := by
  have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  have hφ_enn : (∑' k : Fin d → ℤ, (‖φ k‖₊ : ℝ≥0∞)) = ENNReal.ofReal (∑' k : Fin d → ℤ, ‖φ k‖) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hφ]
    exact tsum_congr fun k ↦ by rw [← coe_nnNorm, ENNReal.ofReal_coe_nnreal]
  have hF_int : Integrable (aubryDualWave ψ) volume := (memLp_aubryDualWave ψ).integrable one_le_two
  have hterm_meas (k : Fin d → ℤ) :
      Measurable fun θ : AddCircle (1 : ℝ) ↦ (‖φ k * aubryDualSeq x ω ψ k θ‖₊ : ℝ≥0∞) :=
    ((measurable_const.mul (measurable_aubryDualSeq x ω ψ k)).nnNorm).coe_nnreal_ennreal
  have hlint_tot : (∫⁻ θ : AddCircle (1 : ℝ),
      ∑' k : Fin d → ℤ, (‖φ k * aubryDualSeq x ω ψ k θ‖₊ : ℝ≥0∞) ∂volume) < ⊤ := by
    rw [lintegral_tsum fun k ↦ (hterm_meas k).aemeasurable]
    have hshift (k : Fin d → ℤ) :
        (∫⁻ θ : AddCircle (1 : ℝ), (‖φ k * aubryDualSeq x ω ψ k θ‖₊ : ℝ≥0∞) ∂volume) =
          (‖φ k‖₊ : ℝ≥0∞) * ∫⁻ θ : AddCircle (1 : ℝ), (‖aubryDualWave ψ θ‖₊ : ℝ≥0∞) ∂volume := by
      simp_rw [nnNorm_mul, ENNReal.coe_mul]
      rw [lintegral_const_mul _ ((measurable_aubryDualSeq x ω ψ k).nnNorm.coe_nnreal_ennreal)]
      congr 1; simp_rw [nnnorm_aubryDualSeq]
      exact (measurePreserving_add_right (volume : Measure (AddCircle (1 : ℝ)))
        (dotOmega k ω : AddCircle (1 : ℝ))).lintegral_comp_emb
        (MeasurableEquiv.addRight _).measurableEmbedding (fun θ ↦ (‖aubryDualWave ψ θ‖₊ : ℝ≥0∞))
    simp_rw [hshift, ENNReal.tsum_mul_right, hφ_enn]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hF_int.2
  have hae_sum : ∀ᵐ θ : AddCircle (1 : ℝ) ∂volume,
      Summable fun k : Fin d → ℤ ↦ ‖φ k * aubryDualSeq x ω ψ k θ‖ := by
    filter_upwards [ae_lt_top (Measurable.tsum hterm_meas) hlint_tot.ne] with θ hlt
    exact NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hlt.ne)
  refine ⟨hae_sum, Lp.eLpNorm_le_of_ae_tendsto (u := (atTop : Filter (Finset (Fin d → ℤ))))
    (f := fun s θ ↦ ∑ k ∈ s, φ k * aubryDualSeq x ω ψ k θ) (Eventually.of_forall fun s ↦ ?_)
    (fun s ↦ (Finset.measurable_sum s fun k _ ↦
      measurable_const.mul (measurable_aubryDualSeq x ω ψ k)).aestronglyMeasurable)
    (Measurable.tsum fun k ↦
      measurable_const.mul (measurable_aubryDualSeq x ω ψ k)).aestronglyMeasurable ?_⟩
  · rw [show (fun θ ↦ ∑ k ∈ s, φ k * aubryDualSeq x ω ψ k θ) =
        ∑ k ∈ s, fun θ ↦ φ k * aubryDualSeq x ω ψ k θ by ext θ; simp]
    refine (eLpNorm_sum_le (p := 2) (μ := volume) one_le_two).trans ?_
    have hterm_lp (k : Fin d → ℤ) :
        eLpNorm (fun θ : AddCircle (1 : ℝ) ↦ φ k * aubryDualSeq x ω ψ k θ) 2 volume =
          (‖φ k‖₊ : ℝ≥0∞) * eLpNorm (aubryDualWave ψ) 2 volume := by
      rw [show (fun θ : AddCircle (1 : ℝ) ↦ φ k * aubryDualSeq x ω ψ k θ) =
          (φ k * Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (k i : ℝ) * x i)) •
            (aubryDualWave ψ ∘ fun θ ↦ θ + (dotOmega k ω : AddCircle (1 : ℝ))) by
        ext θ; simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, aubryDualSeq_def]; ring]
      rw [eLpNorm_const_smul, eLpNorm_comp_measurePreserving
        (memLp_aubryDualWave ψ).aestronglyMeasurable (measurePreserving_add_right volume _),
        eNorm_eq_nnNorm, nnNorm_mul, show ‖Complex.exp
          (2 * Real.pi * Complex.I * ∑ i : Fin d, (k i : ℝ) * x i)‖₊ = 1 from Subtype.ext (by
          change ‖Complex.exp _‖ = 1
          rw [Complex.norm_exp, show (2 * (Real.pi : ℂ) * Complex.I *
            ((∑ i : Fin d, (k i : ℝ) * x i : ℝ) : ℂ)).re = 0 by simp, Real.exp_zero]), mul_one]
    simp_rw [hterm_lp, ← Finset.sum_mul, ← hφ_enn]; gcongr; exact sum_le_tsum s
  · filter_upwards [hae_sum] with θ hθ using hθ.of_norm.hasSum
private lemma fourierCoeff_potential_mul_aubryDualWave {R κ₁ κ₂ : ℝ} {v : ℂ → ℂ}
    (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) (ψ : lp (fun _ : ℤ ↦ ℂ) 2) (l : ℤ) :
    have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
    fourierCoeff (fun θ : AddCircle (1 : ℝ) ↦ liftCosinePotential hv θ * aubryDualWave ψ θ) l =
      ∑' l' : ℤ, potentialFourierCoeff v (l - l') * ψ l' := by
  intro _; let μ₁ : Measure (AddCircle (1 : ℝ)) := @haarAddCircle 1 ⟨one_pos⟩
  have hv_sum := summable_norm_potentialFourierCoeff hv
  have hF_int : Integrable (aubryDualWave ψ) μ₁ := by
    dsimp only [μ₁]; rw [← volume_unitAddCircle_eq_haar]
    exact (memLp_aubryDualWave ψ).integrable one_le_two
  let fm : ℤ → AddCircle (1 : ℝ) → ℂ := fun m θ ↦
    potentialFourierCoeff v m * (@fourier 1 (-(l - m)) θ * aubryDualWave ψ θ)
  have hpt (θ : AddCircle (1 : ℝ)) :
      @fourier 1 (-l) θ • (liftCosinePotential hv θ * aubryDualWave ψ θ) = ∑' m : ℤ, fm m θ := by
    rw [smul_eq_mul]
    have hmul := (((ContinuousMap.evalCLM ℂ θ).hasSum
      (hasSum_fourier_liftCosinePotential hv)).mul_right (aubryDualWave ψ θ)).mul_left
      (@fourier 1 (-l) θ)
    change HasSum _ (@fourier 1 (-l) θ * (liftCosinePotential hv θ * aubryDualWave ψ θ)) at hmul
    rw [← hmul.tsum_eq]; refine tsum_congr fun m ↦ ?_
    change @fourier 1 (-l) θ * ((potentialFourierCoeff v m * @fourier 1 m θ) * aubryDualWave ψ θ) =
      potentialFourierCoeff v m * (@fourier 1 (-(l - m)) θ * aubryDualWave ψ θ)
    have hf : @fourier 1 (-l) θ * @fourier 1 m θ = @fourier 1 (-(l - m)) θ := by
      rw [← fourier_add, show -l + m = -(l - m) by ring]
    rw [show @fourier 1 (-l) θ * ((potentialFourierCoeff v m * @fourier 1 m θ) *
      aubryDualWave ψ θ) = potentialFourierCoeff v m *
      ((@fourier 1 (-l) θ * @fourier 1 m θ) * aubryDualWave ψ θ) by ring, hf]
  have hfm_int (m : ℤ) : Integrable (fm m) μ₁ :=
    (hF_int.fourier_smul (-(l - m))).const_mul (potentialFourierCoeff v m)
  have hfm_sum : Summable fun m : ℤ ↦ ∫ θ, ‖fm m θ‖ ∂μ₁ :=
    (hv_sum.mul_right (∫ θ, ‖aubryDualWave ψ θ‖ ∂μ₁)).congr fun m ↦ by
      have hnorm (θ : AddCircle (1 : ℝ)) :
          ‖fm m θ‖ = ‖potentialFourierCoeff v m‖ * ‖aubryDualWave ψ θ‖ := by
        dsimp only [fm]; rw [norm_mul, norm_mul, fourier_apply, Circle.norm_coe, one_mul]
      simp_rw [hnorm, integral_const_mul]
  have hterm (m : ℤ) : (∫ θ, fm m θ ∂μ₁) = potentialFourierCoeff v m * ψ (l - m) := by
    dsimp only [fm]; rw [integral_const_mul, ← fourierCoeff_aubryDualWave ψ (l - m), fourierCoeff]
    simp only [smul_eq_mul, μ₁]
  calc fourierCoeff (fun θ ↦ liftCosinePotential hv θ * aubryDualWave ψ θ) l
      = ∫ θ, ∑' m : ℤ, fm m θ ∂μ₁ := integral_congr_ae (ae_of_all _ hpt)
    _ = ∑' m : ℤ, ∫ θ, fm m θ ∂μ₁ := (integral_tsum_of_summable_integral_norm hfm_int hfm_sum).symm
    _ = ∑' m : ℤ, potentialFourierCoeff v m * ψ (l - m) := tsum_congr hterm
    _ = ∑' l' : ℤ, potentialFourierCoeff v (l - l') * ψ l' := by
          rw [← (Equiv.subLeft l).tsum_eq]
          exact tsum_congr fun l' ↦ congrArg (potentialFourierCoeff v (l - l') * ψ ·)
            (sub_sub_cancel l l')
private lemma fourierCoeff_hoppingOrbitSum {d : ℕ} {φ : (Fin d → ℤ) → ℂ}
    (hφ : Summable fun k : Fin d → ℤ ↦ ‖φ k‖) (x ω : Fin d → ℝ)
    (ψ : lp (fun _ : ℤ ↦ ℂ) 2) (l : ℤ) :
    have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
    fourierCoeff (hoppingOrbitSum φ x ω ψ) l = dualPotential φ (x + l • ω) * ψ l := by
  intro _; let μ₁ : Measure (AddCircle (1 : ℝ)) := @haarAddCircle 1 ⟨one_pos⟩
  have hF_int : Integrable (aubryDualWave ψ) μ₁ := by
    dsimp only [μ₁]; rw [← volume_unitAddCircle_eq_haar]
    exact (memLp_aubryDualWave ψ).integrable one_le_two
  let fk : (Fin d → ℤ) → AddCircle (1 : ℝ) → ℂ := fun k θ ↦
    @fourier 1 (-l) θ * (φ k * aubryDualSeq x ω ψ k θ)
  have hfk_int (k : Fin d → ℤ) : Integrable (fk k) μ₁ := by
    have hseq : Integrable (fun θ ↦ φ k * aubryDualSeq x ω ψ k θ) μ₁ := by
      simpa only [aubryDualSeq_def, ← mul_assoc] using
        (hF_int.comp_add_right (dotOmega k ω : AddCircle (1 : ℝ))).const_mul
          (φ k * Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (k i : ℝ) * x i))
    exact hseq.fourier_smul (-l)
  have hfk_sum : Summable fun k : Fin d → ℤ ↦ ∫ θ, ‖fk k θ‖ ∂μ₁ :=
    (hφ.mul_right (∫ θ, ‖aubryDualWave ψ θ‖ ∂μ₁)).congr fun k ↦ by
      have hnorm (θ : AddCircle (1 : ℝ)) :
          ‖fk k θ‖ = ‖φ k‖ * ‖aubryDualWave ψ (θ + (dotOmega k ω : AddCircle (1 : ℝ)))‖ := by
        dsimp only [fk]
        rw [norm_mul, fourier_apply, Circle.norm_coe, one_mul, norm_mul, norm_aubryDualSeq]
      simp_rw [hnorm, integral_const_mul,
        integral_add_right_eq_self (fun u : AddCircle (1 : ℝ) ↦ ‖aubryDualWave ψ u‖)]
  have hpt (θ : AddCircle (1 : ℝ)) :
      @fourier 1 (-l) θ • hoppingOrbitSum φ x ω ψ θ = ∑' k : Fin d → ℤ, fk k θ := by
    rw [smul_eq_mul, hoppingOrbitSum, ← tsum_mul_left]
  have hterm (k : Fin d → ℤ) : (∫ θ, fk k θ ∂μ₁) =
      (φ k * Complex.exp
        (2 * Real.pi * Complex.I * ∑ i : Fin d, (k i : ℝ) * (x + l • ω) i)) * ψ l := by
    let a : AddCircle (1 : ℝ) := (dotOmega k ω : AddCircle (1 : ℝ))
    have hshift : (∫ θ, @fourier 1 (-l) θ * aubryDualWave ψ (θ + a) ∂μ₁) =
        @fourier 1 l a * ψ l := by
      have hsub := integral_add_right_eq_self (μ := μ₁)
        (fun u : AddCircle (1 : ℝ) ↦ @fourier 1 (-l) (u - a) * aubryDualWave ψ u) a
      simp only [add_sub_cancel_right] at hsub
      have hfour (u : AddCircle (1 : ℝ)) : @fourier 1 (-l) (u - a) * aubryDualWave ψ u =
          @fourier 1 l a * (@fourier 1 (-l) u * aubryDualWave ψ u) := by
        rw [sub_eq_add_neg, show @fourier 1 (-l) (u + -a) = @fourier 1 (-l) u * @fourier 1 l a by
          rw [fourier_apply, fourier_apply, fourier_apply, zsmul_add, toCircle_add,
            Circle.coe_mul, show (-l) • (-a) = l • a by simp [neg_smul, smul_neg]]]; ring
      calc (∫ θ, @fourier 1 (-l) θ * aubryDualWave ψ (θ + a) ∂μ₁)
          = ∫ u, @fourier 1 (-l) (u - a) * aubryDualWave ψ u ∂μ₁ := hsub
        _ = @fourier 1 l a * ∫ u, @fourier 1 (-l) u * aubryDualWave ψ u ∂μ₁ := by
            simp_rw [hfour]; exact integral_const_mul _ _
        _ = @fourier 1 l a * ψ l := by
            rw [← fourierCoeff_aubryDualWave ψ l, fourierCoeff]; simp only [smul_eq_mul, μ₁]
    rw [show (∫ θ, fk k θ ∂μ₁) =
        (φ k * Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (k i : ℝ) * x i)) *
          ∫ θ, @fourier 1 (-l) θ * aubryDualWave ψ (θ + a) ∂μ₁ by
        rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
        dsimp only [fk, a]; rw [aubryDualSeq_def]; ring, hshift, ← mul_assoc]
    congr 1; dsimp only [a]; rw [fourier_coe_apply]; simp only [Complex.ofReal_one, div_one]
    rw [mul_assoc (φ k), ← Complex.exp_add]; congr 2; rw [dotOmega_def]
    simp only [Pi.add_apply, zsmul_eq_mul, Pi.mul_apply, Pi.intCast_def]; push_cast
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  calc fourierCoeff (hoppingOrbitSum φ x ω ψ) l
      = ∫ θ, ∑' k : Fin d → ℤ, fk k θ ∂μ₁ := integral_congr_ae (ae_of_all _ hpt)
    _ = ∑' k : Fin d → ℤ, ∫ θ, fk k θ ∂μ₁ :=
          (integral_tsum_of_summable_integral_norm hfk_int hfk_sum).symm
    _ = ∑' k : Fin d → ℤ, (φ k * Complex.exp
          (2 * Real.pi * Complex.I * ∑ i : Fin d, (k i : ℝ) * (x + l • ω) i)) * ψ l :=
          tsum_congr hterm
    _ = dualPotential φ (x + l • ω) * ψ l := by rw [tsum_mul_right, dualPotential_def]
private lemma ae_aubry_eq6 {d : ℕ} {R κ₁ κ₂ : ℝ} {v : ℂ → ℂ}
    (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) (ω : Fin d → ℝ) {φ : (Fin d → ℤ) → ℂ}
    (hφ : Summable fun k : Fin d → ℤ ↦ ‖φ k‖) (ε : ℂ) (x : Fin d → ℝ) {E : ℂ}
    {ψ : lp (fun _ : ℤ ↦ ℂ) 2} (heig : aubryDualOp v ω φ ε x ψ = E • ψ) :
    ∀ᵐ θ : AddCircle (1 : ℝ) ∂volume,
      (liftCosinePotential hv θ - E) * aubryDualWave ψ θ + ε * hoppingOrbitSum φ x ω ψ θ = 0 := by
  have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩; set vc := liftCosinePotential hv
  let μ₁ : Measure (AddCircle (1 : ℝ)) := @haarAddCircle 1 ⟨one_pos⟩
  obtain ⟨_, hH_le⟩ := ae_summable_and_eLpNorm_hoppingOrbitSum hφ x ω ψ
  have hH_memLp : MemLp (hoppingOrbitSum φ x ω ψ) 2 μ₁ := by
    dsimp only [μ₁]; rw [← volume_unitAddCircle_eq_haar, memLp_iff]
    exact lt_of_le_of_lt hH_le (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (memLp_aubryDualWave ψ))
  let vcE : C(AddCircle (1 : ℝ), ℂ) := vc - ContinuousMap.const _ E
  have hF_memLp : MemLp (aubryDualWave ψ) 2 μ₁ := by
    dsimp only [μ₁]; rw [← volume_unitAddCircle_eq_haar]; exact memLp_aubryDualWave ψ
  have hmul_memLp : MemLp (fun θ ↦ (vc θ - E) * aubryDualWave ψ θ) 2 μ₁ :=
    hF_memLp.of_le_mul
      ((vc.continuous.sub continuous_const).aestronglyMeasurable.mul hF_memLp.aestronglyMeasurable)
      (ae_of_all _ fun θ ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (vcE.norm_coe_le_norm θ) (norm_nonneg _))
  let LHS : AddCircle (1 : ℝ) → ℂ :=
    fun θ ↦ (vc θ - E) * aubryDualWave ψ θ + ε * hoppingOrbitSum φ x ω ψ θ
  have hLHS_memLp : MemLp LHS 2 μ₁ := hmul_memLp.add (hH_memLp.const_mul ε)
  have hfc_zero (l : ℤ) : fourierCoeff LHS l = 0 := by
    have hF_int := hF_memLp.integrable one_le_two
    have h1_int : Integrable (fun θ ↦ vc θ * aubryDualWave ψ θ) μ₁ :=
      hF_int.bdd_mul vc.continuous.aestronglyMeasurable (ae_of_all _ fun θ ↦ vc.norm_coe_le_norm θ)
    have heig_l := congrArg (fun u : lp (fun _ : ℤ ↦ ℂ) 2 ↦ u l) heig
    rw [aubryDualOp_apply ω (summable_norm_potentialFourierCoeff hv) hφ, lp.coeFn_smul,
      Pi.smul_apply, smul_eq_mul] at heig_l
    rw [show LHS = (fun θ ↦ (vc θ - E) * aubryDualWave ψ θ) +
          fun θ ↦ ε * hoppingOrbitSum φ x ω ψ θ from rfl,
      fourierCoeff.add (hmul_memLp.integrable one_le_two)
        ((hH_memLp.integrable one_le_two).const_mul ε), Pi.add_apply, fourierCoeff.const_mul,
      show (fun θ ↦ (vc θ - E) * aubryDualWave ψ θ) =
        (fun θ ↦ vc θ * aubryDualWave ψ θ) + fun θ ↦ (-E) * aubryDualWave ψ θ by
        ext θ; dsimp only [Pi.add_apply]; ring,
      fourierCoeff.add h1_int (hF_int.const_mul (-E)), Pi.add_apply, fourierCoeff.const_mul,
      fourierCoeff_aubryDualWave, fourierCoeff_potential_mul_aubryDualWave hv ψ l,
      fourierCoeff_hoppingOrbitSum hφ x ω ψ l]
    linear_combination heig_l
  set L := hLHS_memLp.toLp LHS
  have hrepr : (@fourierBasis (1 : ℝ) ⟨one_pos⟩).repr L = 0 := by
    ext l; rw [lp.coeFn_zero, Pi.zero_apply, fourierBasis_repr,
      congrFun (fourierCoeff_congr_ae hLHS_memLp.coeFn_toLp) l, hfc_zero]
  have hL0 : L = 0 := (@fourierBasis (1 : ℝ) ⟨one_pos⟩).repr.injective (by simp [hrepr])
  have hae_haar : LHS =ᵐ[μ₁] 0 :=
    hLHS_memLp.coeFn_toLp.symm.trans (by change ⇑L =ᵐ[_] 0; rw [hL0]; exact Lp.coeFn_zero _ _ _)
  rwa [volume_unitAddCircle_eq_haar]
/-- **(b) Automatic energy distance bound**: `∃ θ_r : ℝ, ‖E - v (θ_r : ℂ)‖ ≤ ‖ε‖ * W_norm`. -/
theorem exists_real_dist_eigenvalue_le {d : ℕ} {R κ₁ κ₂ W_norm : ℝ} {v : ℂ → ℂ}
    (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) (ω : Fin d → ℝ) {φ : (Fin d → ℤ) → ℂ}
    (hφ : Summable fun k : Fin d → ℤ ↦ ‖φ k‖) (hW : (∑' k : Fin d → ℤ, ‖φ k‖) ≤ W_norm)
    (ε : ℂ) (x : Fin d → ℝ) {E : ℂ} {ψ : lp (fun _ : ℤ ↦ ℂ) 2} (hψ : ψ ≠ 0)
    (heig : aubryDualOp v ω φ ε x ψ = E • ψ) :
    ∃ θ_r : ℝ, ‖E - v (θ_r : ℂ)‖ ≤ ‖ε‖ * W_norm := by
  have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩; set vc := liftCosinePotential hv
  obtain ⟨z_r, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (continuous_norm.comp (vc.continuous.sub continuous_const)).continuousOn
  obtain ⟨θ_r, rfl⟩ := QuotientAddGroup.mk_surjective z_r; refine ⟨θ_r, ?_⟩
  have hmin_all (z : AddCircle (1 : ℝ)) : ‖E - v (θ_r : ℂ)‖ ≤ ‖vc z - E‖ := by
    rw [norm_sub_rev, ← liftCosinePotential_coe hv θ_r]; exact hmin (Set.mem_univ z)
  obtain ⟨_, hH_le⟩ := ae_summable_and_eLpNorm_hoppingOrbitSum hφ x ω ψ
  have hae_eq : (fun θ : AddCircle (1 : ℝ) ↦ (vc θ - E) * aubryDualWave ψ θ) =ᵐ[volume]
      ((-ε) • hoppingOrbitSum φ x ω ψ) := by
    filter_upwards [ae_aubry_eq6 hv ω hφ ε x heig] with θ hθ
    simp only [Pi.smul_apply, smul_eq_mul, neg_mul]; exact eq_neg_of_add_eq_zero_left hθ
  have hW0 : 0 ≤ W_norm := (tsum_nonneg fun _ ↦ norm_nonneg _).trans hW
  have hle_enn : ENNReal.ofReal ‖E - v (θ_r : ℂ)‖ * eLpNorm (aubryDualWave ψ) 2 volume ≤
      ENNReal.ofReal (‖ε‖ * W_norm) * eLpNorm (aubryDualWave ψ) 2 volume := by
    rw [show ENNReal.ofReal ‖E - v (θ_r : ℂ)‖ * eLpNorm (aubryDualWave ψ) 2 volume =
        eLpNorm ((‖E - v (θ_r : ℂ)‖ : ℂ) • aubryDualWave ψ) 2 volume by
      rw [eLpNorm_const_smul, eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm,
        Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]]
    refine (eLpNorm_mono (g := fun θ ↦ (vc θ - E) * aubryDualWave ψ θ)
      (((memLp_aubryDualWave ψ).const_smul _).aestronglyMeasurable) fun θ ↦ ?_).trans ?_
    · simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_right (hmin_all θ) (norm_nonneg _)
    · rw [eLpNorm_congr_ae hae_eq, eLpNorm_const_smul, eNorm_eq_nnNorm, nnNorm_neg,
        ← ENNReal.ofReal_coe_nnreal, coe_nnNorm, ENNReal.ofReal_mul (norm_nonneg _), mul_assoc]
      have hH_W := hH_le.trans (by gcongr : ENNReal.ofReal (∑' k, ‖φ k‖) * _ ≤
        ENNReal.ofReal W_norm * eLpNorm (aubryDualWave ψ) 2 volume)
      gcongr
  have hF_pos : 0 < (eLpNorm (aubryDualWave ψ) 2 volume).toReal :=
    ENNReal.toReal_pos (fun h0 ↦ not_ae_zero_aubryDualWave hψ
      ((eLpNorm_eq_zero_iff (by norm_num)).mp h0)) (memLp_aubryDualWave ψ).ne
  have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (memLp_aubryDualWave ψ).ne) hle_enn
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _),
    ENNReal.toReal_ofReal (mul_nonneg (norm_nonneg _) hW0)] at htr
  exact le_of_mul_le_mul_right htr hF_pos
/-- **(b) Automatic energy strip membership**: small `‖ε‖ * W_norm` forces
`E ∈ v '' complexStrip (R / 2)`. -/
theorem exists_eta_eigenvalue_mem_image_complexStrip {R κ₁ κ₂ : ℝ} {v : ℂ → ℂ}
    (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) :
    ∃ η_v > 0, ∀ {d : ℕ} (ω : Fin d → ℝ) {φ : (Fin d → ℤ) → ℂ} {W_norm : ℝ},
      Summable (fun k : Fin d → ℤ ↦ ‖φ k‖) → (∑' k : Fin d → ℤ, ‖φ k‖) ≤ W_norm →
      ∀ (ε : ℂ) (x : Fin d → ℝ) {E : ℂ} {ψ : lp (fun _ : ℤ ↦ ℂ) 2},
        ψ ≠ 0 → aubryDualOp v ω φ ε x ψ = E • ψ → ‖ε‖ * W_norm ≤ η_v →
        E ∈ v '' complexStrip (R / 2) := by
  obtain ⟨η_v, hη_pos, hη⟩ := exists_mem_image_complexStrip_of_dist_le hv
  refine ⟨η_v, hη_pos, ?_⟩; intro d ω φ W_norm hφ hW ε x E ψ hψ heig hsmall
  obtain ⟨θ_r, hdist⟩ := exists_real_dist_eigenvalue_le hv ω hφ hW ε x hψ heig
  exact hη _ ⟨θ_r, hdist.trans hsmall⟩
/-- **(c) Simultaneous polynomial growth and pointwise eigenvalue equation on `AddCircle 1`**. -/
theorem ae_addCircle_aubryDualSeq_eigenvalue_eq {d : ℕ} {R κ₁ κ₂ : ℝ} {v : ℂ → ℂ}
    (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) (ω : Fin d → ℝ) {φ : (Fin d → ℤ) → ℂ}
    (hφ : Summable fun k : Fin d → ℤ ↦ ‖φ k‖) (ε : ℂ) (x : Fin d → ℝ) {E : ℂ}
    {ψ : lp (fun _ : ℤ ↦ ℂ) 2} (heig : aubryDualOp v ω φ ε x ψ = E • ψ) :
    ∀ᵐ z : AddCircle (1 : ℝ) ∂volume,
      (∃ C_θ > 0, ∀ n : Fin d → ℤ, ‖aubryDualSeq x ω ψ n z‖ ≤ C_θ * (1 + ‖n‖) ^ d) ∧
      (∀ n : Fin d → ℤ,
        Summable (fun m : Fin d → ℤ ↦ ‖reflectHopping φ (n - m) * aubryDualSeq x ω ψ m z‖)) ∧
      (∀ n : Fin d → ℤ,
        (liftCosinePotential hv (z + (dotOmega n ω : AddCircle (1 : ℝ))) - E) *
            aubryDualSeq x ω ψ n z +
          ε * ∑' m : Fin d → ℤ, reflectHopping φ (n - m) * aubryDualSeq x ω ψ m z = 0) := by
  have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  obtain ⟨hae_sum0, _⟩ := ae_summable_and_eLpNorm_hoppingOrbitSum hφ x ω ψ
  let P₀ : AddCircle (1 : ℝ) → Prop := fun z ↦
    (Summable fun k : Fin d → ℤ ↦ ‖φ k * aubryDualSeq x ω ψ k z‖) ∧
      (liftCosinePotential hv z - E) * aubryDualWave ψ z + ε * hoppingOrbitSum φ x ω ψ z = 0
  have hP_shift (n : Fin d → ℤ) :
      ∀ᵐ z : AddCircle (1 : ℝ) ∂volume, P₀ (z + (dotOmega n ω : AddCircle (1 : ℝ))) :=
    (measurePreserving_add_right (volume : Measure (AddCircle (1 : ℝ)))
      (dotOmega n ω : AddCircle (1 : ℝ))).quasiMeasurePreserving.ae
        (hae_sum0.and (ae_aubry_eq6 hv ω hφ ε x heig))
  filter_upwards [(ae_exists_poly_bound_aubryDualSeq x ω ψ).and (ae_all_iff.mpr hP_shift)]
    with z ⟨hpoly, hall⟩
  have hseq_shift (n k : Fin d → ℤ) :
      Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℝ) * x i) *
        aubryDualSeq x ω ψ k (z + (dotOmega n ω : AddCircle (1 : ℝ))) =
      aubryDualSeq x ω ψ (n + k) z := by
    rw [aubryDualSeq_def, aubryDualSeq_def, ← mul_assoc, ← Complex.exp_add]; congr 1
    · congr 1; push_cast
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by simp only [Pi.add_apply]; push_cast; ring
    · congr 1; rw [add_assoc, ← QuotientAddGroup.mk_add, ← dotOmega_add]
  have hsum_ref (n : Fin d → ℤ) :
      Summable fun m : Fin d → ℤ ↦ ‖reflectHopping φ (n - m) * aubryDualSeq x ω ψ m z‖ := by
    have hs_nk : Summable fun k : Fin d → ℤ ↦ ‖φ k * aubryDualSeq x ω ψ (n + k) z‖ :=
      (hall n).1.congr fun k ↦ by
        simp only [norm_mul, norm_aubryDualSeq, dotOmega_add, QuotientAddGroup.mk_add, add_assoc]
    refine ((Equiv.subRight n).summable_iff.mpr hs_nk).congr fun m ↦ ?_
    simp only [Function.comp_apply, Equiv.subRight_apply, reflectHopping_apply, neg_sub,
      add_sub_cancel]
  refine ⟨hpoly, hsum_ref, fun n ↦ ?_⟩
  have he0 := congrArg
    (Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℝ) * x i) * ·) (hall n).2
  rw [mul_zero, mul_add, show Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℝ) * x i) *
      ((liftCosinePotential hv (z + (dotOmega n ω : AddCircle (1 : ℝ))) - E) *
        aubryDualWave ψ (z + (dotOmega n ω : AddCircle (1 : ℝ)))) =
      (liftCosinePotential hv (z + (dotOmega n ω : AddCircle (1 : ℝ))) - E) *
        aubryDualSeq x ω ψ n z by rw [aubryDualSeq_def]; ring] at he0
  have h2 : Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℝ) * x i) *
      (ε * hoppingOrbitSum φ x ω ψ (z + (dotOmega n ω : AddCircle (1 : ℝ)))) =
      ε * ∑' m : Fin d → ℤ, reflectHopping φ (n - m) * aubryDualSeq x ω ψ m z := by
    rw [mul_left_comm _ ε, hoppingOrbitSum, ← tsum_mul_left]; congr 1
    simp_rw [show ∀ k : Fin d → ℤ,
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℝ) * x i) *
          (φ k * aubryDualSeq x ω ψ k (z + (dotOmega n ω : AddCircle (1 : ℝ)))) =
        φ k * aubryDualSeq x ω ψ (n + k) z from fun k ↦ by rw [mul_left_comm _ (φ k), hseq_shift]]
    rw [← (Equiv.subRight n).tsum_eq]
    exact tsum_congr fun m ↦ by
      simp only [Equiv.subRight_apply, reflectHopping_apply, neg_sub, add_sub_cancel]
  rwa [h2] at he0
/-- **(c) Simultaneous polynomial growth and pointwise `shiftedOp` eigenvalue equation on `ℝ`**. -/
theorem ae_real_aubryDualSeq_eigenvalue_eq {d : ℕ} {R κ₁ κ₂ : ℝ} {v : ℂ → ℂ}
    (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) (ω : Fin d → ℝ) {φ : (Fin d → ℤ) → ℂ}
    (hφ : Summable fun k : Fin d → ℤ ↦ ‖φ k‖) (ε : ℂ) (x : Fin d → ℝ) {E : ℂ}
    {ψ : lp (fun _ : ℤ ↦ ℂ) 2} (heig : aubryDualOp v ω φ ε x ψ = E • ψ) :
    ∀ᵐ θ : ℝ ∂volume,
      (∃ C_θ > 0, ∀ n : Fin d → ℤ,
        ‖aubryDualSeq x ω ψ n (θ : AddCircle (1 : ℝ))‖ ≤ C_θ * (1 + ‖n‖) ^ d) ∧
      (∀ n : Fin d → ℤ, Summable (fun m : Fin d → ℤ ↦
        ‖reflectHopping φ (n - m) * aubryDualSeq x ω ψ m (θ : AddCircle (1 : ℝ))‖)) ∧
      (∀ n : Fin d → ℤ,
        (v ((θ + dotOmega n ω : ℝ) : ℂ) - E) * aubryDualSeq x ω ψ n (θ : AddCircle (1 : ℝ)) +
          ε * ∑' m : Fin d → ℤ,
            reflectHopping φ (n - m) * aubryDualSeq x ω ψ m (θ : AddCircle (1 : ℝ)) = 0) ∧
      (∀ n : Fin d → ℤ,
        Summable (fun m : Fin d → ℤ ↦
          opEntry (shiftedOp v ω (reflectHopping φ) ε (θ : ℂ) E) n m *
            aubryDualSeq x ω ψ m (θ : AddCircle (1 : ℝ))) ∧
        (∑' m : Fin d → ℤ,
          opEntry (shiftedOp v ω (reflectHopping φ) ε (θ : ℂ) E) n m *
            aubryDualSeq x ω ψ m (θ : AddCircle (1 : ℝ))) = 0) := by
  rcases (isCosineTypePotentialOn_def R κ₁ κ₂ v).mp hv with ⟨hR, _, _, hper, _, _⟩
  have href_l1 : (∑' k : Fin d → ℤ, (‖reflectHopping φ k‖₊ : ℝ≥0∞)) < ⊤ := by
    rw [tsum_nnnorm_reflectHopping]; exact lt_top_iff_ne_top.mpr
      (ENNReal.tsum_coe_ne_top_iff_summable.mpr (NNReal.summable_coe.mp hφ))
  filter_upwards [ae_real_of_ae_unitAddCircle
    (ae_addCircle_aubryDualSeq_eigenvalue_eq hv ω hφ ε x heig)] with θ ⟨hpoly, hsum_ref, heq_c⟩
  have heq_ref (n : Fin d → ℤ) :
      (v ((θ + dotOmega n ω : ℝ) : ℂ) - E) * aubryDualSeq x ω ψ n (θ : AddCircle (1 : ℝ)) +
        ε * ∑' m : Fin d → ℤ,
          reflectHopping φ (n - m) * aubryDualSeq x ω ψ m (θ : AddCircle (1 : ℝ)) = 0 := by
    simpa only [← QuotientAddGroup.mk_add, liftCosinePotential_coe] using heq_c n
  have hvbdd : BddAbove (Set.range fun m : Fin d → ℤ ↦ ‖v ((θ : ℂ) + (dotOmega m ω : ℂ))‖) :=
    ⟨stripSupNorm R v, by
      rintro _ ⟨m, rfl⟩; dsimp only; rw [← Complex.ofReal_add]
      exact norm_le_stripSupNorm hper hv.continuousOn (ofReal_mem_complexStrip hR.le _)⟩
  refine ⟨hpoly, hsum_ref, heq_ref, fun n ↦ ?_⟩
  have hop_eq (m : Fin d → ℤ) :
      opEntry (shiftedOp v ω (reflectHopping φ) ε (θ : ℂ) E) n m *
          aubryDualSeq x ω ψ m (θ : AddCircle (1 : ℝ)) =
      ε * (reflectHopping φ (n - m) * aubryDualSeq x ω ψ m (θ : AddCircle (1 : ℝ))) +
        if m = n then
          (v ((θ + dotOmega n ω : ℝ) : ℂ) - E) * aubryDualSeq x ω ψ n (θ : AddCircle (1 : ℝ))
        else 0 := by
    rw [opEntry_shiftedOp ε (θ : ℂ) E href_l1 hvbdd, add_mul, mul_assoc]; congr 1
    by_cases hmn : m = n
    · subst hmn; simp [Complex.ofReal_add]
    · simp [hmn, Ne.symm hmn]
  have hs1 := (hsum_ref n).of_norm.mul_left ε
  have hs2 : Summable fun m : Fin d → ℤ ↦ if m = n then
      (v ((θ + dotOmega n ω : ℝ) : ℂ) - E) * aubryDualSeq x ω ψ n (θ : AddCircle (1 : ℝ)) else 0 :=
    summable_of_ne_finset_zero (s := {n}) fun m hm ↦ by simp [Finset.notMem_singleton.mp hm]
  simp_rw [hop_eq]; refine ⟨hs1.add hs2, ?_⟩
  rw [hs1.tsum_add hs2, tsum_mul_left, tsum_ite_eq, add_comm]; exact heq_ref n
/-- **Aubry duality bridge (`\eqref{pai}`–`\eqref{poi}`)**: packages Parseval non-vanishing,
automatic energy proximity, and simultaneous a.e. polynomial growth and `shiftedOp` equations. -/
theorem aubry_duality_bridge {d : ℕ} {R κ₁ κ₂ W_norm : ℝ} {v : ℂ → ℂ}
    (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) (ω : Fin d → ℝ) {φ : (Fin d → ℤ) → ℂ}
    (hφ : Summable fun k : Fin d → ℤ ↦ ‖φ k‖) (hW : (∑' k : Fin d → ℤ, ‖φ k‖) ≤ W_norm)
    (ε : ℂ) (x : Fin d → ℝ) {E : ℂ} {ψ : lp (fun _ : ℤ ↦ ℂ) 2} (hψ : ψ ≠ 0)
    (heig : aubryDualOp v ω φ ε x ψ = E • ψ) :
    ((∫ θ : AddCircle (1 : ℝ), ‖aubryDualWave ψ θ‖ ^ 2 ∂volume) = ‖ψ‖ ^ 2 ∧
      0 < ‖ψ‖ ^ 2 ∧ ¬ (aubryDualWave ψ =ᵐ[volume] 0)) ∧
    (∃ θ_r : ℝ, ‖E - v (θ_r : ℂ)‖ ≤ ‖ε‖ * W_norm) ∧
    (∀ᵐ θ : ℝ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      (∃ C_θ > 0, ∀ n : Fin d → ℤ,
        ‖aubryDualSeq x ω ψ n (θ : AddCircle (1 : ℝ))‖ ≤ C_θ * (1 + ‖n‖) ^ d) ∧
      (∀ n : Fin d → ℤ,
        (v ((θ + dotOmega n ω : ℝ) : ℂ) - E) * aubryDualSeq x ω ψ n (θ : AddCircle (1 : ℝ)) +
          ε * ∑' m : Fin d → ℤ,
            reflectHopping φ (n - m) * aubryDualSeq x ω ψ m (θ : AddCircle (1 : ℝ)) = 0) ∧
      (∀ n : Fin d → ℤ,
        Summable (fun m : Fin d → ℤ ↦
          opEntry (shiftedOp v ω (reflectHopping φ) ε (θ : ℂ) E) n m *
            aubryDualSeq x ω ψ m (θ : AddCircle (1 : ℝ))) ∧
        (∑' m : Fin d → ℤ,
          opEntry (shiftedOp v ω (reflectHopping φ) ε (θ : ℂ) E) n m *
            aubryDualSeq x ω ψ m (θ : AddCircle (1 : ℝ))) = 0)) := by
  refine ⟨⟨integral_norm_sq_aubryDualWave ψ, sq_pos_of_pos (norm_pos_iff.mpr hψ),
    not_ae_zero_aubryDualWave hψ⟩, exists_real_dist_eigenvalue_le hv ω hφ hW ε x hψ heig, ?_⟩
  filter_upwards [ae_restrict_of_ae (ae_real_aubryDualSeq_eigenvalue_eq hv ω hφ ε x heig)]
    with θ ⟨hpoly, _, heq, hsh⟩ using ⟨hpoly, heq, hsh⟩
/-- Existence of a nonzero `ℓ²(ℤ)` eigenvector from `Module.End.HasEigenvalue`. -/
theorem exists_eigenvector_of_hasEigenvalue {d : ℕ} (v : ℂ → ℂ) (ω : Fin d → ℝ)
    (φ : (Fin d → ℤ) → ℂ) (ε : ℂ) (x : Fin d → ℝ) {E : ℂ}
    (hE : Module.End.HasEigenvalue
      (aubryDualOp v ω φ ε x : Module.End ℂ (lp (fun _ : ℤ ↦ ℂ) 2)) E) :
    ∃ ψ : lp (fun _ : ℤ ↦ ℂ) 2, ψ ≠ 0 ∧ aubryDualOp v ω φ ε x ψ = E • ψ := by
  rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff] at hE
  obtain ⟨ψ, hmem, hψ⟩ := hE; exact ⟨ψ, hψ, Module.End.mem_eigenspace_iff.mp hmem⟩
end AubryDualityBridge
/-! ### 4. Lemma 8.1 — Borel–Cantelli Resonance Exclusion -/
section Lemma81
private def shiftedBoxFinset {d : ℕ} [DecidableEq (Fin d → ℝ)] (L : Fin d → ℤ) (R : ℕ) :
    Finset (Fin d → ℝ) :=
  (Fintype.piFinset fun i : Fin d ↦
    Finset.Icc (⌊-(L i : ℝ) / 2⌋ - (R : ℤ)) (⌊-(L i : ℝ) / 2⌋ + (R : ℤ))).image
    fun m : Fin d → ℤ ↦ (fun i ↦ (m i : ℝ)) + fun i ↦ (L i : ℝ) / 2
private lemma mem_shiftedBoxFinset_of_norm_le {d : ℕ} [DecidableEq (Fin d → ℝ)]
    {L : Fin d → ℤ} {R : ℕ} {k : Fin d → ℝ} (hk_lat : k ∈ shiftedLattice L)
    (hk_norm : ‖k‖ ≤ (R : ℝ)) : k ∈ shiftedBoxFinset L R := by
  rw [mem_shiftedLattice] at hk_lat; obtain ⟨m, rfl⟩ := hk_lat
  refine Finset.mem_image.mpr ⟨m, Fintype.mem_piFinset.mpr fun i ↦ ?_, rfl⟩
  obtain ⟨hi1, hi2⟩ := abs_le.mp (show |(m i : ℝ) + (L i : ℝ) / 2| ≤ (R : ℝ) by
    simpa only [Pi.add_apply, Real.norm_eq_abs] using
      (norm_le_pi_norm ((fun j ↦ (m j : ℝ)) + fun j ↦ (L j : ℝ) / 2) i).trans hk_norm)
  have hlo : ⌊-(L i : ℝ) / 2⌋ - (R : ℤ) ≤ m i := (Int.cast_le (R := ℝ)).mp
    (by push_cast; linarith [Int.floor_le (-(L i : ℝ) / 2)])
  have hhi : m i < ⌊-(L i : ℝ) / 2⌋ + (R : ℤ) + 1 := (Int.cast_lt (R := ℝ)).mp
    (by push_cast; linarith [Int.lt_floor_add_one (-(L i : ℝ) / 2)])
  exact Finset.mem_Icc.mpr ⟨hlo, by omega⟩
private lemma card_shiftedBoxFinset_le {d : ℕ} [DecidableEq (Fin d → ℝ)]
    (L : Fin d → ℤ) (R : ℕ) : (shiftedBoxFinset L R).card ≤ (2 * R + 1) ^ d := by
  refine Finset.card_image_le.trans ?_; rw [Fintype.card_piFinset]
  have hcard (i : Fin d) : (Finset.Icc (⌊-(L i : ℝ) / 2⌋ - (R : ℤ))
      (⌊-(L i : ℝ) / 2⌋ + (R : ℤ))).card = 2 * R + 1 := by rw [Int.card_Icc]; omega
  simp_rw [hcard]; simp
private lemma volume_addCircle_norm_add_lt_le (c δ : ℝ) :
    have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
    volume {z : AddCircle (1 : ℝ) | ‖z + (c : AddCircle (1 : ℝ))‖ < δ} ≤
      ENNReal.ofReal (2 * δ) := by
  intro _
  calc volume {z : AddCircle (1 : ℝ) | ‖z + (c : AddCircle (1 : ℝ))‖ < δ}
      ≤ volume (Metric.closedBall (-(c : AddCircle (1 : ℝ))) δ) := measure_mono fun z hz ↦ by
          rw [Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add]; exact le_of_lt hz
    _ = ENNReal.ofReal (min 1 (2 * δ)) := AddCircle.volume_closedBall 1 δ
    _ ≤ ENNReal.ofReal (2 * δ) := ENNReal.ofReal_le_ofReal (min_le_right _ _)
/-- `1`-periodic lift to `AddCircle (1 : ℝ)` of `Q_s(θ) ∩ Λ_{R} = ∅`. -/
def AddCircleResonantDisjoint {d : ℕ} (L : Fin d → ℤ) (ω : Fin d → ℝ)
    (z : AddCircle (1 : ℝ)) (θ₀ : ℂ) (δ R : ℝ) : Prop :=
  ∀ k ∈ shiftedLattice L,
    (‖z + ((realDotOmega k ω + θ₀.re : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 + θ₀.im ^ 2 < δ ^ 2 ∨
      ‖z + ((realDotOmega k ω - θ₀.re : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 + θ₀.im ^ 2 < δ ^ 2) → R < ‖k‖
theorem addCircleResonantDisjoint_def {d : ℕ} (L : Fin d → ℤ) (ω : Fin d → ℝ)
    (z : AddCircle (1 : ℝ)) (θ₀ : ℂ) (δ R : ℝ) :
    AddCircleResonantDisjoint L ω z θ₀ δ R ↔ ∀ k ∈ shiftedLattice L,
      (‖z + ((realDotOmega k ω + θ₀.re : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 + θ₀.im ^ 2 < δ ^ 2 ∨
        ‖z + ((realDotOmega k ω - θ₀.re : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 + θ₀.im ^ 2 < δ ^ 2) →
        R < ‖k‖ := by rfl
theorem addCircleResonantDisjoint_coe_iff {d : ℕ} (L : Fin d → ℤ) (ω : Fin d → ℝ) (θ : ℝ)
    (θ₀ : ℂ) {δ : ℝ} (hδ : 0 < δ) (R : ℝ) :
    AddCircleResonantDisjoint L ω (θ : AddCircle (1 : ℝ)) θ₀ δ R ↔
      ∀ k ∈ resonantSet L ω θ θ₀ δ ∪ resonantSet L ω θ (-θ₀) δ, R < ‖k‖ := by
  have hnorm_eq (x : ℝ) : ‖(x : AddCircle (1 : ℝ))‖ = torusRealNorm x := by
    rw [torusRealNorm_eq_abs_sub_round, AddCircle.norm_eq]; simp
  have hres_iff (w : ℂ) (k : Fin d → ℝ) :
      torusComplexNorm (((θ + realDotOmega k ω : ℝ) : ℂ) + w) < δ ↔
        ‖(θ : AddCircle (1 : ℝ)) + ((realDotOmega k ω + w.re : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 +
          w.im ^ 2 < δ ^ 2 := by
    rw [torusComplexNorm_def, ← QuotientAddGroup.mk_add, hnorm_eq,
      show θ + (realDotOmega k ω + w.re) = (((θ + realDotOmega k ω : ℝ) : ℂ) + w).re by
        simp [add_assoc], show w.im = (((θ + realDotOmega k ω : ℝ) : ℂ) + w).im by simp]
    exact ⟨fun h ↦ by
        have hsq := pow_lt_pow_left₀ h (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
        rwa [Real.sq_sqrt (by positivity)] at hsq,
      fun h ↦ (Real.sqrt_lt' hδ).mpr h⟩
  rw [addCircleResonantDisjoint_def]; refine ⟨fun h k hk ↦ ?_, fun h k hk_lat hdisj ↦ ?_⟩
  · rcases hk with hkpos | hkneg
    · rw [mem_resonantSet] at hkpos; exact h k hkpos.1 (Or.inl ((hres_iff θ₀ k).mp hkpos.2))
    · rw [mem_resonantSet] at hkneg; have h1 := (hres_iff (-θ₀) k).mp hkneg.2
      simp only [Complex.neg_re, Complex.neg_im, even_two.neg_pow, ← sub_eq_add_neg] at h1
      exact h k hkneg.1 (Or.inr h1)
  · rcases hdisj with h1 | h2
    · exact h k (Or.inl (mem_resonantSet.mpr ⟨hk_lat, (hres_iff θ₀ k).mpr h1⟩))
    · refine h k (Or.inr (mem_resonantSet.mpr ⟨hk_lat, (hres_iff (-θ₀) k).mpr ?_⟩))
      simpa only [Complex.neg_re, Complex.neg_im, even_two.neg_pow, ← sub_eq_add_neg] using h2
/-- **Lemma 8.1 (`\label{0e}`, `AddCircle (1 : ℝ)` form)**. -/
theorem ae_addCircle_eventually_resonantSet_disjoint_box {d : ℕ} {τ γ ε₀ : ℝ}
    (hτ : (d : ℝ) < τ) (hγ : 0 < γ) (hε₀ : 0 < ε₀) (h0 : deltaSeq γ ε₀ 0 < γ)
    (ω : Fin d → ℝ) (θ_seq : ℕ → ℂ) (L_seq : ℕ → (Fin d → ℤ)) :
    ∀ᵐ z : AddCircle (1 : ℝ) ∂volume, ∃ s₀ : ℕ, ∀ s ≥ s₀,
      AddCircleResonantDisjoint (L_seq s) ω z (θ_seq s) (deltaSeq γ ε₀ s)
        (2 * ((scaleN τ γ ε₀ s : ℝ) ^ 29)) := by
  classical
  have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  have hτpos : 0 < τ := lt_of_le_of_lt (Nat.cast_nonneg d) hτ
  let B : ℕ → Set (AddCircle (1 : ℝ)) := fun s ↦ {z |
    ¬ AddCircleResonantDisjoint (L_seq s) ω z (θ_seq s) (deltaSeq γ ε₀ s)
        (2 * ((scaleN τ γ ε₀ s : ℝ) ^ 29))}
  have hvol_B (s : ℕ) : volume (B s) ≤ ENNReal.ofReal
      (4 * (5 : ℝ) ^ d * ((scaleN τ γ ε₀ s : ℝ) ^ (29 * d) * deltaSeq γ ε₀ s)) := by
    let Ns : ℕ := scaleN τ γ ε₀ s; let Rs : ℕ := 2 * Ns ^ 29; let δs : ℝ := deltaSeq γ ε₀ s
    have hδs : 0 < δs := deltaSeq_pos hγ hε₀ s
    have hNs_pos : 1 ≤ Ns := scaleN_pos hτpos hγ hε₀ h0 s
    let F : Finset (Fin d → ℝ) := shiftedBoxFinset (L_seq s) Rs
    let slice : (Fin d → ℝ) → Set (AddCircle (1 : ℝ)) := fun k ↦
      {z | ‖z + ((realDotOmega k ω + (θ_seq s).re : ℝ) : AddCircle (1 : ℝ))‖ < δs} ∪
      {z | ‖z + ((realDotOmega k ω - (θ_seq s).re : ℝ) : AddCircle (1 : ℝ))‖ < δs}
    have hsub : B s ⊆ ⋃ k ∈ F, slice k := fun z hz ↦ by
      change ¬ AddCircleResonantDisjoint (L_seq s) ω z (θ_seq s) δs (2 * ((Ns : ℝ) ^ 29)) at hz
      rw [addCircleResonantDisjoint_def] at hz; push Not at hz
      obtain ⟨k, hk_lat, hk_res, hk_norm⟩ := hz
      refine Set.mem_biUnion (mem_shiftedBoxFinset_of_norm_le hk_lat (by simpa [Rs] using hk_norm))
        ?_
      rcases hk_res with h1 | h2
      · exact Or.inl (show ‖z + _‖ < δs by
          nlinarith [norm_nonneg (z + ((realDotOmega k ω + (θ_seq s).re : ℝ) : AddCircle (1 : ℝ))),
            sq_nonneg (θ_seq s).im])
      · exact Or.inr (show ‖z + _‖ < δs by
          nlinarith [norm_nonneg (z + ((realDotOmega k ω - (θ_seq s).re : ℝ) : AddCircle (1 : ℝ))),
            sq_nonneg (θ_seq s).im])
    have hslice_vol (k : Fin d → ℝ) : volume (slice k) ≤ ENNReal.ofReal (4 * δs) :=
      (measure_union_le _ _).trans ((add_le_add (volume_addCircle_norm_add_lt_le _ δs)
        (volume_addCircle_norm_add_lt_le _ δs)).trans_eq
        (by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring))
    have hcard_le : (F.card : ℝ) ≤ (5 : ℝ) ^ d * (Ns : ℝ) ^ (29 * d) := by
      have h1 : F.card ≤ (2 * Rs + 1) ^ d := card_shiftedBoxFinset_le (L_seq s) Rs
      have h2 : 2 * Rs + 1 ≤ 5 * Ns ^ 29 := by
        have := Nat.one_le_pow 29 Ns hNs_pos; dsimp only [Rs]; omega
      exact_mod_cast h1.trans ((Nat.pow_le_pow_left h2 d).trans_eq (by rw [mul_pow, ← pow_mul]))
    calc volume (B s)
        ≤ ∑ k ∈ F, volume (slice k) := (measure_mono hsub).trans (measure_biUnion_finset_le F slice)
      _ ≤ ∑ _k ∈ F, ENNReal.ofReal (4 * δs) := Finset.sum_le_sum fun k _ ↦ hslice_vol k
      _ = ENNReal.ofReal ((F.card : ℝ) * (4 * δs)) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal (4 * (5 : ℝ) ^ d * ((Ns : ℝ) ^ (29 * d) * δs)) :=
          ENNReal.ofReal_le_ofReal
            (by linarith [mul_le_mul_of_nonneg_right hcard_le (by positivity : 0 ≤ 4 * δs)])
  have hsum_real : Summable fun s : ℕ ↦
      4 * (5 : ℝ) ^ d * ((scaleN τ γ ε₀ s : ℝ) ^ (29 * d) * deltaSeq γ ε₀ s) :=
    (summable_scaleN_mul_deltaSeq hτ hγ hε₀ h0).mul_left (4 * (5 : ℝ) ^ d)
  have htsum_ne_top : (∑' s : ℕ, volume (B s)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hvol_B)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun s ↦ mul_nonneg (by positivity)
      (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (deltaSeq_pos hγ hε₀ s).le)) hsum_real]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem (μ := volume) htsum_ne_top] with z hz
  obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp hz; exact ⟨s₀, fun s hs ↦ not_not.mp (hs₀ s hs)⟩
/-- **Lemma 8.1 (`\label{0e}`, `[0, 1]` restricted-measure form, lines 3028–3051)**. -/
theorem ae_eventually_resonantSet_disjoint_box {d : ℕ} {τ γ ε₀ : ℝ}
    (hτ : (d : ℝ) < τ) (hγ : 0 < γ) (hε₀ : 0 < ε₀) (h0 : deltaSeq γ ε₀ 0 < γ)
    (ω : Fin d → ℝ) (θ_seq : ℕ → ℂ) (L_seq : ℕ → (Fin d → ℤ)) :
    ∀ᵐ θ : ℝ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), ∃ s₀ : ℕ, ∀ s ≥ s₀,
      ∀ k ∈ resonantSet (L_seq s) ω θ (θ_seq s) (deltaSeq γ ε₀ s) ∪
          resonantSet (L_seq s) ω θ (-θ_seq s) (deltaSeq γ ε₀ s),
        2 * ((scaleN τ γ ε₀ s : ℝ) ^ 29) < ‖k‖ := by
  refine ae_restrict_of_ae ?_; filter_upwards [ae_real_of_ae_unitAddCircle
    (ae_addCircle_eventually_resonantSet_disjoint_box hτ hγ hε₀ h0 ω θ_seq L_seq)] with θ ⟨s₀, hs₀⟩
  exact ⟨s₀, fun s hs ↦ (addCircleResonantDisjoint_coe_iff (L_seq s) ω θ (θ_seq s)
    (deltaSeq_pos hγ hε₀ s) (2 * ((scaleN τ γ ε₀ s : ℝ) ^ 29))).mp (hs₀ s hs)⟩
end Lemma81
end Papers.arxiv_2408_01913
