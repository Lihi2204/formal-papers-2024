module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennadiy Feldman, "Characterization of
   probability distributions on some locally compact Abelian groups containing an element of
   order 2", arXiv:2405.20087, https://arxiv.org/abs/2405.20087, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128579. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2405.20087/README.md.
-/

public import Papers.arxiv_2405_20087.CharFunAndCondSymmetry
public import Papers.arxiv_2405_20087.ClassTheta
public import Papers.arxiv_2405_20087.ProductCharacters

import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Real Heyde Theorem and Heyde's Theorem on `ℝ × ZMod 2`

This module establishes the continuous third-difference quadratic polynomial characterization,
continuous logarithms on `ℝ`, the real Heyde characterization of Gaussian distributions for
`a ≠ 0, -1`, the complete classification of topological automorphisms of `ℝ × ZMod 2`, and
Lemma 2.6 (`\label{le3}`) on `ℝ × ZMod 2` from Gennadiy Feldman, *Characterization of probability
distributions on some locally compact Abelian groups containing an element of order 2*
(`arXiv:2405.20087`, `main.tex`). Note that in the compiled LaTeX
numbering of `main.tex`, `\label{de1}` is Definition 2.5 and `\label{le3}` is **Lemma 2.6**.

1. **Continuous third-difference theorem and continuous logarithms on `ℝ`**:
   * `continuous_eq_quadratic_of_third_diff_eq_zero`: every continuous `ψ : ℝ → ℂ` with
     identically vanishing third finite differences is a quadratic polynomial.
   * `exists_continuous_exp_eq_of_ne_zero` and `continuous_eq_of_exp_eq_of_zero`: existence and
     uniqueness of continuous logarithms of nonvanishing continuous functions on `ℝ`.
   * `heyde_real_slice_eq_exp_quadratic`: unified exponential-quadratic solver for Hermitian,
     bounded, nonvanishing continuous solutions of the real Heyde functional equation with
     `a ≠ 0, 1, -1`, used on both the `n = 0` and `n = 1` character slices of `ℝ × ZMod 2`.
2. **Real Heyde theorem (`a ≠ 0, -1`)**:
   * `real_heyde_charFun_eq_gaussian` and `real_heyde_gaussian`: probability measures on `ℝ` with
     nonvanishing characteristic functions satisfying the Heyde equation for `a ≠ 0, -1` are
     Gaussian (`feldmanGaussian`) with `σ₁ + a * σ₂ = 0` and `m₁ + a * m₂ = 0` (covering both the
     degenerate case `a = 1` and the general case `a ≠ 1`).
3. **Automorphisms of `ℝ × ZMod 2` and Lemma 2.6 (`\label{le3}`)**:
   * `realZModTwoAut`, `adjointAut_realZModTwoAut_apply`, `exists_realZModTwoAut_of_aut`: every
     topological automorphism of `ℝ × ZMod 2` has the form `(t, m) ↦ (a * t, m)` with `a ≠ 0`,
     with adjoint `(s, n) ↦ (a * s, n)`.
   * `realZModTwo_heyde_charFun_inClassTheta` and `realZModTwo_heyde_inClassTheta`: Heyde's theorem
     on `ℝ × ZMod 2` for `a ≠ -1`, concluding membership in `InClassTheta` (both via the
     annihilator support argument for `a = 1` and the two-slice quadratic solver for `a ≠ 1`).

## Main declarations

* `Papers.«arxiv-2405.20087».continuous_eq_quadratic_of_third_diff_eq_zero`
* `Papers.«arxiv-2405.20087».exists_continuous_exp_eq_of_ne_zero`
* `Papers.«arxiv-2405.20087».continuous_eq_of_exp_eq_of_zero`
* `Papers.«arxiv-2405.20087».heyde_real_slice_eq_exp_quadratic`
* `Papers.«arxiv-2405.20087».real_heyde_charFun_eq_gaussian`
* `Papers.«arxiv-2405.20087».real_heyde_gaussian`
* `Papers.«arxiv-2405.20087».realZModTwoAut`,
  `Papers.«arxiv-2405.20087».realZModTwoAut_def`,
  `Papers.«arxiv-2405.20087».realZModTwoAut_apply`,
  `Papers.«arxiv-2405.20087».adjointAut_realZModTwoAut_apply`,
  `Papers.«arxiv-2405.20087».exists_realZModTwoAut_of_aut`
* `Papers.«arxiv-2405.20087».realZModTwo_heyde_charFun_inClassTheta`,
  `Papers.«arxiv-2405.20087».realZModTwo_heyde_inClassTheta`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2405.20087`):
* Section 1 (`main.tex:97-100`): real Heyde theorem (`real_heyde_charFun_eq_gaussian`,
  `real_heyde_gaussian`).
* Section 2, automorphisms of `ℝ × ℤ(2)` (`main.tex:294-301`): `realZModTwoAut`,
  `adjointAut_realZModTwoAut_apply`, `exists_realZModTwoAut_of_aut`.
* Section 2, Lemma 2.6 (`\label{le3}`, `main.tex:305-318`):
  `realZModTwo_heyde_charFun_inClassTheta`, `realZModTwo_heyde_inClassTheta`.
-/

public section

noncomputable section

open ComplexConjugate Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal MeasureTheory

namespace Papers.arxiv_2405_20087

/-! ### Part 1: Continuous Third-Difference Theorem and Continuous Logarithms on `ℝ` -/

section ThirdDiffAndLogs

private lemma continuous_additive_eq_mul {g : ℝ → ℂ} (hcont : Continuous g)
    (hadd : ∀ x y : ℝ, g (x + y) = g x + g y) :
    ∀ x : ℝ, g x = g 1 * (x : ℂ) := by
  have hg0 : g 0 = 0 := by
    have h := hadd 0 0; rw [add_zero] at h; linear_combination -h
  let φ : ℝ →+ ℂ := ⟨⟨g, hg0⟩, hadd⟩
  intro x
  simpa [φ, Complex.real_smul, mul_comm] using (φ.toRealLinearMap hcont).map_smul x (1 : ℝ)

private lemma continuous_eq_affine_of_second_diff_eq_zero {f : ℝ → ℂ} (hcont : Continuous f)
    (hdiff : ∀ x h₁ h₂ : ℝ, (f (x + h₁ + h₂) - f (x + h₂)) - (f (x + h₁) - f x) = 0) :
    ∀ x : ℝ, f x = (f 1 - f 0) * (x : ℂ) + f 0 := by
  let g : ℝ → ℂ := fun x ↦ f x - f 0
  have hg_add : ∀ x y : ℝ, g (x + y) = g x + g y := fun x y ↦ by
    have h := hdiff 0 x y; simp only [zero_add] at h
    dsimp only [g]; linear_combination h
  intro x
  have hx := continuous_additive_eq_mul (g := g) (hcont.sub continuous_const) hg_add x
  dsimp only [g] at hx; linear_combination hx

/-- Every continuous function `ψ : ℝ → ℂ` whose third finite differences vanish identically is a
quadratic polynomial `a * x ^ 2 + b * x + c`. -/
theorem continuous_eq_quadratic_of_third_diff_eq_zero {ψ : ℝ → ℂ} (hcont : Continuous ψ)
    (hdiff : ∀ x h₁ h₂ h₃ : ℝ,
      (((ψ (x + h₁ + h₂ + h₃) - ψ (x + h₂ + h₃)) -
          (ψ (x + h₁ + h₃) - ψ (x + h₃))) -
        ((ψ (x + h₁ + h₂) - ψ (x + h₂)) - (ψ (x + h₁) - ψ x))) = 0) :
    ∃ a b c : ℂ, ∀ x : ℝ, ψ x = a * (x : ℂ) ^ 2 + b * (x : ℂ) + c := by
  let A : ℝ → ℂ := fun h ↦ ψ h - ψ 0
  let B : ℝ → ℂ := fun h ↦ (ψ (1 + h) - ψ 1) - (ψ h - ψ 0)
  have hstep : ∀ h x : ℝ, ψ (x + h) - ψ x = B h * (x : ℂ) + A h := fun h x ↦ by
    let Δ : ℝ → ℂ := fun t ↦ ψ (t + h) - ψ t
    have hΔ_cont : Continuous Δ := (hcont.comp (continuous_id.add continuous_const)).sub hcont
    have hΔ_diff : ∀ t h₁ h₂ : ℝ,
        (Δ (t + h₁ + h₂) - Δ (t + h₂)) - (Δ (t + h₁) - Δ t) = 0 := fun t h₁ h₂ ↦ by
      dsimp only [Δ]; linear_combination hdiff t h₁ h₂ h
    simpa [Δ, A, B] using continuous_eq_affine_of_second_diff_eq_zero hΔ_cont hΔ_diff x
  have hB_cont : Continuous B :=
    ((hcont.comp (continuous_const.add continuous_id)).sub continuous_const).sub
      (hcont.sub continuous_const)
  have hB_add : ∀ h₁ h₂ : ℝ, B (h₁ + h₂) = B h₁ + B h₂ := fun h₁ h₂ ↦ by
    have h3 := hdiff 0 1 h₁ h₂
    simp only [zero_add, add_assoc] at h3
    dsimp only [B]; linear_combination h3
  have hB_lin : ∀ h : ℝ, B h = B 1 * (h : ℂ) := continuous_additive_eq_mul hB_cont hB_add
  let q : ℝ → ℂ := fun x ↦ ψ x - (B 1 / 2) * (x : ℂ) ^ 2
  have hq_cont : Continuous q := hcont.sub (continuous_const.mul (Complex.continuous_ofReal.pow 2))
  have hq_step : ∀ x h : ℝ, q (x + h) - q x = A h - (B 1 / 2) * (h : ℂ) ^ 2 := fun x h ↦ by
    have hs := hstep h x; rw [hB_lin h] at hs
    dsimp only [q]; push_cast; linear_combination hs
  have hq_diff : ∀ x h₁ h₂ : ℝ,
      (q (x + h₁ + h₂) - q (x + h₂)) - (q (x + h₁) - q x) = 0 := fun x h₁ h₂ ↦ by
    rw [show x + h₁ + h₂ = (x + h₂) + h₁ by ring, hq_step (x + h₂) h₁, hq_step x h₁, sub_self]
  refine ⟨B 1 / 2, q 1 - q 0, q 0, fun x ↦ ?_⟩
  have hx := continuous_eq_affine_of_second_diff_eq_zero hq_cont hq_diff x
  dsimp only [q] at hx; linear_combination hx

/-- Every continuous nowhere-vanishing function `f : ℝ → ℂ` admits a continuous complex logarithm
`ψ : ℝ → ℂ` satisfying `Complex.exp (ψ s) = f s` for all `s : ℝ`. -/
theorem exists_continuous_exp_eq_of_ne_zero {f : ℝ → ℂ} (hcont : Continuous f)
    (hne : ∀ s : ℝ, f s ≠ 0) :
    ∃ ψ : ℝ → ℂ, Continuous ψ ∧ ∀ s : ℝ, Complex.exp (ψ s) = f s := by
  have hsc : IsSimplyConnected (Set.univ : Set ℂ) := by
    have : ContractibleSpace (Set.univ : Set ℂ) := convex_univ.contractibleSpace Set.univ_nonempty
    exact SimplyConnectedSpace.ofContractible _
  let g : ℂ → ℂ := fun z ↦ f z.re
  have hg_ne : (0 : ℂ) ∉ g '' Set.univ := by rintro ⟨z, -, hz⟩; exact hne z.re hz
  obtain ⟨L, hL_cont, hL_eq⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc isOpen_univ
    (hcont.comp Complex.continuous_re).continuousOn hg_ne
  refine ⟨fun s : ℝ ↦ L (s : ℂ), (continuousOn_univ.mp hL_cont).comp Complex.continuous_ofReal,
    fun s ↦ ?_⟩
  simpa [g] using hL_eq (Set.mem_univ (s : ℂ))

private lemma continuous_eq_zero_of_exp_eq_one {E : Type*} [TopologicalSpace E]
    [PreconnectedSpace E] {g : E → ℂ} (hcont : Continuous g)
    (hexp : ∀ x : E, Complex.exp (g x) = 1) {x₀ : E} (hx₀ : g x₀ = 0) :
    ∀ x : E, g x = 0 := by
  let S : Set E := {x : E | g x = 0}
  have hS_closed : IsClosed S := isClosed_singleton.preimage hcont
  have hS_eq : S = {x : E | ‖g x‖ < 2 * Real.pi} := by
    ext x
    simp only [S, Set.mem_ofPred_eq]
    refine ⟨fun hx ↦ by rw [hx, norm_zero]; positivity, fun hlt ↦ ?_⟩
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (hexp x)
    rw [hn, norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one] at hlt
    have habs : |(n : ℝ)| < 1 := by nlinarith [Real.pi_pos]
    have habs_int : |n| < 1 := by exact_mod_cast habs
    have ⟨hn1, hn2⟩ := abs_lt.mp habs_int
    have hn0 : n = 0 := by omega
    simp [hn, hn0]
  have hS_open : IsOpen S := hS_eq ▸ isOpen_lt hcont.norm continuous_const
  have hS_univ : S = Set.univ := by
    rcases isClopen_iff.mp ⟨hS_closed, hS_open⟩ with hemp | huniv
    · exfalso; have hx₀S : x₀ ∈ S := hx₀; rw [hemp] at hx₀S; exact hx₀S
    · exact huniv
  intro x
  have hx : x ∈ S := by rw [hS_univ]; trivial
  exact hx

/-- Two continuous complex logarithms on `ℝ` that agree at `0` are identical. -/
theorem continuous_eq_of_exp_eq_of_zero {ψ₁ ψ₂ : ℝ → ℂ}
    (h₁ : Continuous ψ₁) (h₂ : Continuous ψ₂)
    (hexp : ∀ s : ℝ, Complex.exp (ψ₁ s) = Complex.exp (ψ₂ s))
    (h0 : ψ₁ 0 = ψ₂ 0) :
    ψ₁ = ψ₂ := by
  funext s
  exact sub_eq_zero.mp <| continuous_eq_zero_of_exp_eq_one (g := fun t ↦ ψ₁ t - ψ₂ t)
    (x₀ := (0 : ℝ)) (h₁.sub h₂)
    (fun t ↦ by rw [Complex.exp_sub, hexp t, div_self (Complex.exp_ne_zero _)])
    (sub_eq_zero.mpr h0) s

private lemma third_diff_eq_zero_of_heyde_add {ψ₁ ψ₂ : ℝ → ℂ} {a : ℝ}
    (ha1 : a ≠ 1) (han1 : a ≠ -1)
    (h : ∀ s₁ s₂ : ℝ,
      ψ₁ (s₁ + s₂) + ψ₂ (s₁ + a * s₂) = ψ₁ (s₁ - s₂) + ψ₂ (s₁ - a * s₂)) :
    ∀ x h₁ h₂ h₃ : ℝ,
      (((ψ₁ (x + h₁ + h₂ + h₃) - ψ₁ (x + h₂ + h₃)) -
          (ψ₁ (x + h₁ + h₃) - ψ₁ (x + h₃))) -
        ((ψ₁ (x + h₁ + h₂) - ψ₁ (x + h₂)) - (ψ₁ (x + h₁) - ψ₁ x))) = 0 := by
  intro x h₁ h₂ h₃
  set k : ℝ := h₁ / (a - 1)
  set l : ℝ := h₂ / (a + 1)
  set m : ℝ := h₃ / 2
  have hk : (a - 1) * k = h₁ := mul_div_cancel₀ h₁ (sub_ne_zero.mpr ha1)
  have hl : (a + 1) * l = h₂ := mul_div_cancel₀ h₂ (fun h0 ↦ han1 (by linarith))
  have hm : 2 * m = h₃ := by dsimp only [m]; ring
  have hstep1 : ∀ s₁ s₂ : ℝ,
      (ψ₁ (s₁ + s₂ + h₁) - ψ₁ (s₁ + s₂)) - (ψ₁ (s₁ - s₂ + (a + 1) * k) - ψ₁ (s₁ - s₂)) -
        (ψ₂ (s₁ - a * s₂ + 2 * a * k) - ψ₂ (s₁ - a * s₂)) = 0 := fun s₁ s₂ ↦ by
    have hA := h (s₁ + a * k) (s₂ - k)
    rw [show s₁ + a * k + (s₂ - k) = s₁ + s₂ + h₁ by linear_combination hk,
      show s₁ + a * k + a * (s₂ - k) = s₁ + a * s₂ by ring,
      show s₁ + a * k - (s₂ - k) = s₁ - s₂ + (a + 1) * k by ring,
      show s₁ + a * k - a * (s₂ - k) = s₁ - a * s₂ + 2 * a * k by ring] at hA
    linear_combination hA - h s₁ s₂
  let H₁ : ℝ → ℂ := fun t ↦ (ψ₁ (t + h₁ + h₂) - ψ₁ (t + h₂)) - (ψ₁ (t + h₁) - ψ₁ t)
  let H₂ : ℝ → ℂ := fun t ↦
    (ψ₁ (t + (a + 1) * k + (a - 1) * l) - ψ₁ (t + (a - 1) * l)) - (ψ₁ (t + (a + 1) * k) - ψ₁ t)
  have hstep2 : ∀ s₁ s₂ : ℝ, H₁ (s₁ + s₂) = H₂ (s₁ - s₂) := fun s₁ s₂ ↦ by
    have hA := hstep1 (s₁ + a * l) (s₂ + l)
    rw [show s₁ + a * l + (s₂ + l) + h₁ = s₁ + s₂ + h₁ + h₂ by linear_combination hl,
      show s₁ + a * l + (s₂ + l) = s₁ + s₂ + h₂ by linear_combination hl,
      show s₁ + a * l - (s₂ + l) + (a + 1) * k = s₁ - s₂ + (a + 1) * k + (a - 1) * l by ring,
      show s₁ + a * l - (s₂ + l) = s₁ - s₂ + (a - 1) * l by ring,
      show s₁ + a * l - a * (s₂ + l) + 2 * a * k = s₁ - a * s₂ + 2 * a * k by ring,
      show s₁ + a * l - a * (s₂ + l) = s₁ - a * s₂ by ring] at hA
    dsimp only [H₁, H₂]; linear_combination hA - hstep1 s₁ s₂
  have hC := hstep2 (x + m) m
  have hD := hstep2 x 0
  rw [show x + m + m = x + h₃ by linear_combination hm, show x + m - m = x by ring] at hC
  rw [add_zero, sub_zero] at hD
  have hfinal : H₁ (x + h₃) - H₁ x = 0 := sub_eq_zero.mpr (hC.trans hD.symm)
  dsimp only [H₁] at hfinal
  rw [show x + h₃ + h₁ + h₂ = x + h₁ + h₂ + h₃ by ring,
    show x + h₃ + h₂ = x + h₂ + h₃ by ring, show x + h₃ + h₁ = x + h₁ + h₃ by ring] at hfinal
  exact hfinal

private lemma eq_re_of_hermitian_zero {f : ℝ → ℂ} (hf : ∀ s : ℝ, f (-s) = star (f s)) :
    f 0 = ((f 0).re : ℂ) := by
  refine Complex.ext rfl ?_
  have h0 := congrArg Complex.im (hf 0)
  simp only [neg_zero, Complex.star_def, Complex.conj_im, Complex.ofReal_im] at h0 ⊢
  linarith

private lemma hermitian_bounded_exp_quadratic_params {f ψ : ℝ → ℂ}
    (hf_ne : ∀ s : ℝ, f s ≠ 0) (hf_herm : ∀ s : ℝ, f (-s) = star (f s))
    (hf_le : ∀ s : ℝ, ‖f s‖ ≤ 1)
    (hψ_cont : Continuous ψ) (hψ0 : ψ 0 = 0)
    (hψ_exp : ∀ s : ℝ, Complex.exp (ψ s) = f s / ((f 0).re : ℂ))
    (hquad : ∃ A B C : ℂ, ∀ s : ℝ, ψ s = A * (s : ℂ) ^ 2 + B * (s : ℂ) + C) :
    ∃ σ m : ℝ, 0 ≤ σ ∧ (f 0).re ≠ 0 ∧
      (∀ s : ℝ, ψ s = -(σ : ℂ) * (s : ℂ) ^ 2 + Complex.I * (m : ℂ) * (s : ℂ)) ∧
      (∀ s : ℝ, f s =
        ((f 0).re : ℂ) * Complex.exp (-(σ : ℂ) * (s : ℂ) ^ 2 + Complex.I * (m : ℂ) * (s : ℂ))) := by
  have hf0_real : f 0 = ((f 0).re : ℂ) := eq_re_of_hermitian_zero hf_herm
  set κ : ℝ := (f 0).re
  have hκ_ne : κ ≠ 0 := fun h0 ↦ hf_ne 0 (by rw [hf0_real, h0, Complex.ofReal_zero])
  have hψ_herm : ∀ s : ℝ, ψ (-s) = star (ψ s) := fun s ↦ congrFun
    (continuous_eq_of_exp_eq_of_zero (ψ₁ := fun t ↦ ψ (-t)) (ψ₂ := fun t ↦ star (ψ t))
      (hψ_cont.comp continuous_neg) (continuous_star.comp hψ_cont)
      (fun t ↦ by
        rw [hψ_exp (-t), hf_herm t, Complex.star_def, Complex.exp_conj, hψ_exp t, map_div₀,
          Complex.conj_ofReal])
      (by simp [hψ0])) s
  obtain ⟨A, B, C, hABC⟩ := hquad
  have hC : C = 0 := by
    have h0 := hABC 0
    simp only [hψ0, Complex.ofReal_zero, zero_pow two_ne_zero, mul_zero, zero_add] at h0
    exact h0.symm
  have hψ_poly : ∀ s : ℝ, ψ s = A * (s : ℂ) ^ 2 + B * (s : ℂ) := fun s ↦ by
    rw [hABC s, hC, add_zero]
  have h1 := hψ_herm 1
  have hm1 := hψ_herm (-1)
  rw [neg_neg] at hm1
  rw [hψ_poly (-1), hψ_poly 1] at h1 hm1
  simp only [Complex.ofReal_neg, Complex.ofReal_one, even_two, Even.neg_pow, one_pow, mul_one,
    mul_neg, star_add, star_neg] at h1 hm1
  have hA_im : A.im = 0 := by
    have him := congrArg Complex.im (show (2 : ℂ) * A = (2 : ℂ) * star A by
      linear_combination h1 + hm1)
    simp only [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero,
      Complex.star_def, Complex.conj_im] at him
    linarith
  have hB_re : B.re = 0 := by
    have hre := congrArg Complex.re (show (2 : ℂ) * B = -((2 : ℂ) * star B) by
      linear_combination hm1 - h1)
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
      Complex.neg_re, Complex.star_def, Complex.conj_re] at hre
    linarith
  set σ : ℝ := -A.re
  set m : ℝ := B.im
  have hA_eq : A = -(σ : ℂ) := Complex.ext (by simp [σ]) (by simp [hA_im])
  have hB_eq : B = Complex.I * (m : ℂ) := Complex.ext (by simp [hB_re]) (by simp [m])
  have hψ_form : ∀ s : ℝ, ψ s = -(σ : ℂ) * (s : ℂ) ^ 2 + Complex.I * (m : ℂ) * (s : ℂ) :=
    fun s ↦ by rw [hψ_poly s, hA_eq, hB_eq]
  have hf_form : ∀ s : ℝ,
      f s = (κ : ℂ) * Complex.exp (-(σ : ℂ) * (s : ℂ) ^ 2 + Complex.I * (m : ℂ) * (s : ℂ)) :=
    fun s ↦ by
      have hexp := hψ_exp s; rw [hψ_form s] at hexp
      exact ((eq_div_iff (Complex.ofReal_ne_zero.mpr hκ_ne)).mp hexp).symm.trans (mul_comm _ _)
  have hσ_nonneg : 0 ≤ σ := by
    by_contra hlt; push Not at hlt
    have hneg_pos : 0 < -σ := by linarith
    have habs_pos : 0 < |κ| := abs_pos.mpr hκ_ne
    let t : ℝ := Real.sqrt ((|Real.log (1 / |κ|)| + 1) / (-σ))
    have hnorm_t : ‖f t‖ = |κ| * Real.exp (-σ * t ^ 2) := by
      rw [hf_form t, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
      congr 2
      simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, sq]; ring
    have hexp_arg : -σ * t ^ 2 = |Real.log (1 / |κ|)| + 1 := by
      rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ hneg_pos.ne']
    have hexp_gt : 1 / |κ| < Real.exp (-σ * t ^ 2) := by
      rw [← Real.exp_log (by positivity : 0 < 1 / |κ|), hexp_arg]
      exact Real.exp_lt_exp.mpr (by linarith [le_abs_self (Real.log (1 / |κ|))])
    have hmul := mul_lt_mul_of_pos_left hexp_gt habs_pos
    rw [mul_one_div_cancel habs_pos.ne', ← hnorm_t] at hmul
    linarith [hf_le t]
  exact ⟨σ, m, hσ_nonneg, hκ_ne, hψ_form, hf_form⟩

/-- Unified exponential-quadratic solver for a real Heyde slice: any pair of continuous,
nowhere-vanishing, Hermitian functions `f₁, f₂ : ℝ → ℂ` bounded by `1` satisfying the Heyde
equation with parameter `a ≠ 0, 1, -1` has the form
`f_j s = κ_j * exp (-σ_j * s² + i * m_j * s)` with `σ_j ≥ 0`, `κ_j ≠ 0`,
`σ₁ + a * σ₂ = 0`, and `m₁ + a * m₂ = 0`. -/
theorem heyde_real_slice_eq_exp_quadratic {f₁ f₂ : ℝ → ℂ}
    (hf₁_cont : Continuous f₁) (hf₂_cont : Continuous f₂)
    (hf₁_ne : ∀ s : ℝ, f₁ s ≠ 0) (hf₂_ne : ∀ s : ℝ, f₂ s ≠ 0)
    (hf₁_herm : ∀ s : ℝ, f₁ (-s) = star (f₁ s)) (hf₂_herm : ∀ s : ℝ, f₂ (-s) = star (f₂ s))
    (hf₁_le : ∀ s : ℝ, ‖f₁ s‖ ≤ 1) (hf₂_le : ∀ s : ℝ, ‖f₂ s‖ ≤ 1)
    {a : ℝ} (ha0 : a ≠ 0) (ha1 : a ≠ 1) (han1 : a ≠ -1)
    (hheyde : ∀ s₁ s₂ : ℝ, f₁ (s₁ + s₂) * f₂ (s₁ + a * s₂) = f₁ (s₁ - s₂) * f₂ (s₁ - a * s₂)) :
    ∃ σ₁ σ₂ m₁ m₂ κ₁ κ₂ : ℝ, 0 ≤ σ₁ ∧ 0 ≤ σ₂ ∧ κ₁ ≠ 0 ∧ κ₂ ≠ 0 ∧
      (∀ s : ℝ, f₁ s =
        (κ₁ : ℂ) * Complex.exp (-(σ₁ : ℂ) * (s : ℂ) ^ 2 + Complex.I * (m₁ : ℂ) * (s : ℂ))) ∧
      (∀ s : ℝ, f₂ s =
        (κ₂ : ℂ) * Complex.exp (-(σ₂ : ℂ) * (s : ℂ) ^ 2 + Complex.I * (m₂ : ℂ) * (s : ℂ))) ∧
      σ₁ + a * σ₂ = 0 ∧ m₁ + a * m₂ = 0 := by
  have hf₁0_real := eq_re_of_hermitian_zero hf₁_herm
  have hf₂0_real := eq_re_of_hermitian_zero hf₂_herm
  set κ₁ : ℝ := (f₁ 0).re
  set κ₂ : ℝ := (f₂ 0).re
  have hκ₁_ne : (κ₁ : ℂ) ≠ 0 := by rw [← hf₁0_real]; exact hf₁_ne 0
  have hκ₂_ne : (κ₂ : ℂ) ≠ 0 := by rw [← hf₂0_real]; exact hf₂_ne 0
  let g₁ : ℝ → ℂ := fun s ↦ f₁ s / (κ₁ : ℂ)
  let g₂ : ℝ → ℂ := fun s ↦ f₂ s / (κ₂ : ℂ)
  obtain ⟨φ₁, hφ₁_cont, hφ₁_exp⟩ := exists_continuous_exp_eq_of_ne_zero
    (hf₁_cont.div_const _) (fun s ↦ div_ne_zero (hf₁_ne s) hκ₁_ne)
  obtain ⟨φ₂, hφ₂_cont, hφ₂_exp⟩ := exists_continuous_exp_eq_of_ne_zero
    (hf₂_cont.div_const _) (fun s ↦ div_ne_zero (hf₂_ne s) hκ₂_ne)
  let ψ₁ : ℝ → ℂ := fun s ↦ φ₁ s - φ₁ 0
  let ψ₂ : ℝ → ℂ := fun s ↦ φ₂ s - φ₂ 0
  have hψ₁_cont : Continuous ψ₁ := hφ₁_cont.sub continuous_const
  have hψ₂_cont : Continuous ψ₂ := hφ₂_cont.sub continuous_const
  have hψ₁_exp : ∀ s : ℝ, Complex.exp (ψ₁ s) = g₁ s := fun s ↦ by
    dsimp only [ψ₁, g₁]; rw [Complex.exp_sub, hφ₁_exp s, hφ₁_exp 0, hf₁0_real, div_self hκ₁_ne,
      div_one]
  have hψ₂_exp : ∀ s : ℝ, Complex.exp (ψ₂ s) = g₂ s := fun s ↦ by
    dsimp only [ψ₂, g₂]; rw [Complex.exp_sub, hφ₂_exp s, hφ₂_exp 0, hf₂0_real, div_self hκ₂_ne,
      div_one]
  have hg_heyde : ∀ s₁ s₂ : ℝ,
      g₁ (s₁ + s₂) * g₂ (s₁ + a * s₂) = g₁ (s₁ - s₂) * g₂ (s₁ - a * s₂) := fun s₁ s₂ ↦ by
    dsimp only [g₁, g₂]; rw [div_mul_div_comm, div_mul_div_comm, hheyde s₁ s₂]
  have hψ_add : ∀ s₁ s₂ : ℝ,
      ψ₁ (s₁ + s₂) + ψ₂ (s₁ + a * s₂) = ψ₁ (s₁ - s₂) + ψ₂ (s₁ - a * s₂) := by
    let D : ℝ × ℝ → ℂ := fun p ↦
      (ψ₁ (p.1 + p.2) + ψ₂ (p.1 + a * p.2)) - (ψ₁ (p.1 - p.2) + ψ₂ (p.1 - a * p.2))
    have hD_cont : Continuous D :=
      ((hψ₁_cont.comp (continuous_fst.add continuous_snd)).add
        (hψ₂_cont.comp (continuous_fst.add (continuous_const.mul continuous_snd)))).sub
      ((hψ₁_cont.comp (continuous_fst.sub continuous_snd)).add
        (hψ₂_cont.comp (continuous_fst.sub (continuous_const.mul continuous_snd))))
    have hD_exp : ∀ p : ℝ × ℝ, Complex.exp (D p) = 1 := fun p ↦ by
      dsimp only [D]
      rw [Complex.exp_sub, Complex.exp_add, Complex.exp_add, hψ₁_exp, hψ₂_exp, hψ₁_exp, hψ₂_exp,
        hg_heyde p.1 p.2,
        div_self (mul_ne_zero (div_ne_zero (hf₁_ne _) hκ₁_ne) (div_ne_zero (hf₂_ne _) hκ₂_ne))]
    have hD_zero := continuous_eq_zero_of_exp_eq_one (x₀ := ((0 : ℝ), (0 : ℝ))) hD_cont hD_exp
      (by simp [D, ψ₁, ψ₂])
    exact fun s₁ s₂ ↦ sub_eq_zero.mp (hD_zero (s₁, s₂))
  have hquad₁ := continuous_eq_quadratic_of_third_diff_eq_zero hψ₁_cont
    (third_diff_eq_zero_of_heyde_add ha1 han1 hψ_add)
  have hψ_add_swap : ∀ s₁ s₂ : ℝ,
      ψ₂ (s₁ + s₂) + ψ₁ (s₁ + a⁻¹ * s₂) = ψ₂ (s₁ - s₂) + ψ₁ (s₁ - a⁻¹ * s₂) := fun s₁ s₂ ↦ by
    have h := hψ_add s₁ (a⁻¹ * s₂)
    rw [show a * (a⁻¹ * s₂) = s₂ by field_simp [ha0]] at h
    linear_combination h
  have hquad₂ := continuous_eq_quadratic_of_third_diff_eq_zero hψ₂_cont
    (third_diff_eq_zero_of_heyde_add (fun h ↦ ha1 (by rw [← inv_inv a, h, inv_one]))
      (fun h ↦ han1 (by rw [← inv_inv a, h, inv_neg, inv_one])) hψ_add_swap)
  obtain ⟨σ₁, m₁, hσ₁, hκ₁_r, hψ₁_form, hf₁_form⟩ :=
    hermitian_bounded_exp_quadratic_params hf₁_ne hf₁_herm hf₁_le hψ₁_cont (sub_self _)
      hψ₁_exp hquad₁
  obtain ⟨σ₂, m₂, hσ₂, hκ₂_r, hψ₂_form, hf₂_form⟩ :=
    hermitian_bounded_exp_quadratic_params hf₂_ne hf₂_herm hf₂_le hψ₂_cont (sub_self _)
      hψ₂_exp hquad₂
  have hlin : ∀ s₁ s₂ : ℝ,
      -4 * ((σ₁ + a * σ₂ : ℝ) : ℂ) * (s₁ : ℂ) * (s₂ : ℂ) +
        2 * Complex.I * ((m₁ + a * m₂ : ℝ) : ℂ) * (s₂ : ℂ) = 0 := fun s₁ s₂ ↦ by
    have h := hψ_add s₁ s₂
    rw [hψ₁_form, hψ₂_form, hψ₁_form, hψ₂_form] at h
    push_cast at h ⊢
    linear_combination h
  have hm_eq : m₁ + a * m₂ = 0 := by
    have h01 := hlin 0 1
    simp only [Complex.ofReal_zero, mul_zero, Complex.ofReal_one, mul_one, zero_add] at h01
    exact Complex.ofReal_eq_zero.mp
      ((mul_eq_zero.mp h01).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero))
  have hσ_eq : σ₁ + a * σ₂ = 0 := by
    have h11 := hlin 1 1; rw [hm_eq] at h11
    simp only [Complex.ofReal_zero, mul_zero, Complex.ofReal_one, mul_one, add_zero] at h11
    exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h11).resolve_left (by norm_num))
  exact ⟨σ₁, σ₂, m₁, m₂, κ₁, κ₂, hσ₁, hσ₂, hκ₁_r, hκ₂_r, hf₁_form, hf₂_form, hσ_eq, hm_eq⟩

end ThirdDiffAndLogs

/-! ### Part 2: Real Heyde Theorem (`a ≠ 0, -1`) -/

section RealHeyde

private lemma continuous_pontryaginCharFun_realChar (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Continuous (fun s : ℝ ↦ μ.pontryaginCharFun (PontryaginDual.realChar s)) := by
  simp_rw [Measure.pontryaginCharFun_apply]
  refine continuous_of_dominated (bound := fun _ : ℝ ↦ (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
  · intro s
    exact (continuous_subtype_val.comp
      ((map_continuous (PontryaginDual.realChar s)).comp continuous_ofAdd)).aestronglyMeasurable
  · intro s; exact .of_forall fun t ↦ by rw [Circle.norm_coe]
  · refine .of_forall fun t ↦ ?_
    simp_rw [PontryaginDual.realChar_apply]
    exact continuous_subtype_val.comp
      (Circle.exp.continuous.comp (continuous_id.mul continuous_const))

private lemma exists_eq_dirac_of_norm_pontryaginCharFun_eq_one {X : Type*} [AddCommGroup X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [LocallyCompactSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (hnorm : ∀ χ : PontryaginDual (Multiplicative X), ‖μ.pontryaginCharFun χ‖ = 1) :
    ∃ m : X, μ = Measure.dirac m := by
  let negHom : X →ₜ+ X := (negAut X : X →ₜ+ X)
  let μNeg : Measure X := μ.map negHom
  have hconv : μ ∗ μNeg = Measure.dirac (0 : X) := by
    refine Measure.ext_of_forall_pontryaginCharFun_eq fun χ ↦ ?_
    rw [Measure.pontryaginCharFun_conv, Measure.pontryaginCharFun_dirac]
    dsimp only [μNeg]
    rw [Measure.pontryaginCharFun_map, (adjointAut_def (negAut X) χ).symm, adjointAut_neg,
      Measure.pontryaginCharFun_inv, ofAdd_zero, map_one, Circle.coe_one, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, hnorm χ]
    norm_num
  have hS : MeasurableSet (({0}ᶜ : Set X)) := (measurableSet_singleton (0 : X)).compl
  have h0 : (μ ∗ μNeg) ({0}ᶜ : Set X) = 0 := by rw [hconv, Measure.dirac_apply' _ hS]; simp
  have hpre : MeasurableSet ((fun p : X × X ↦ p.1 + p.2) ⁻¹' ({0}ᶜ : Set X)) := measurable_add hS
  rw [Measure.conv, Measure.map_apply measurable_add hS, Measure.prod_apply hpre,
    lintegral_eq_zero_iff (measurable_measure_prodMk_left hpre)] at h0
  have : NeBot (ae μ) := ae_neBot.mpr (IsProbabilityMeasure.ne_zero μ)
  obtain ⟨m, hm⟩ := h0.exists
  have hm_compl : μ ({m}ᶜ : Set X) = 0 := by
    have hslice : Prod.mk m ⁻¹' ((fun p : X × X ↦ p.1 + p.2) ⁻¹' ({0}ᶜ : Set X)) =
        ({-m}ᶜ : Set X) := by
      ext y; simp [eq_neg_iff_add_eq_zero, add_comm]
    have hpre_neg : negHom ⁻¹' ({-m}ᶜ : Set X) = ({m}ᶜ : Set X) := by
      ext z; simp [negHom]
    dsimp only [μNeg] at hm
    rwa [hslice, Measure.map_apply (map_continuous negHom).measurable
      (measurableSet_singleton (-m)).compl, hpre_neg] at hm
  refine ⟨m, ?_⟩
  ext A hA
  by_cases hmA : m ∈ A
  · rw [Measure.dirac_apply' m hA, Set.indicator_of_mem hmA, Pi.one_apply]
    have hAc : μ Aᶜ = 0 :=
      measure_mono_null (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hmA)) hm_compl
    have hsum := measure_add_measure_compl hA (μ := μ)
    rwa [hAc, add_zero, measure_univ] at hsum
  · rw [Measure.dirac_apply' m hA, Set.indicator_of_notMem hmA]
    exact measure_mono_null (Set.subset_compl_singleton_iff.mpr hmA) hm_compl

/-- **Real Heyde theorem (`a ≠ 0, -1`)**: if probability measures `μ₁, μ₂` on `ℝ` have
nonvanishing characteristic functions and satisfy the Heyde functional equation with parameter
`a ≠ 0, -1`, then `μ₁ = feldmanGaussian σ₁ m₁` and `μ₂ = feldmanGaussian σ₂ m₂` with
`0 ≤ σ₁`, `0 ≤ σ₂`, `σ₁ + a * σ₂ = 0`, and `m₁ + a * m₂ = 0`. -/
theorem real_heyde_charFun_eq_gaussian {μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁_ne : ∀ y, μ₁.pontryaginCharFun y ≠ 0)
    (hμ₂_ne : ∀ y, μ₂.pontryaginCharFun y ≠ 0)
    {a : ℝ} (ha0 : a ≠ 0) (han1 : a ≠ -1)
    (hheyde : ∀ s₁ s₂ : ℝ,
      μ₁.pontryaginCharFun (PontryaginDual.realChar (s₁ + s₂)) *
          μ₂.pontryaginCharFun (PontryaginDual.realChar (s₁ + a * s₂)) =
        μ₁.pontryaginCharFun (PontryaginDual.realChar (s₁ - s₂)) *
          μ₂.pontryaginCharFun (PontryaginDual.realChar (s₁ - a * s₂))) :
    ∃ σ₁ σ₂ m₁ m₂ : ℝ, 0 ≤ σ₁ ∧ 0 ≤ σ₂ ∧
      μ₁ = feldmanGaussian σ₁ m₁ ∧ μ₂ = feldmanGaussian σ₂ m₂ ∧
      σ₁ + a * σ₂ = 0 ∧ m₁ + a * m₂ = 0 := by
  by_cases ha1 : a = 1
  · subst ha1
    have hprod1 : ∀ s : ℝ,
        μ₁.pontryaginCharFun (PontryaginDual.realChar s) *
          μ₂.pontryaginCharFun (PontryaginDual.realChar s) = 1 := fun s ↦ by
      have h := hheyde (s / 2) (s / 2)
      rwa [one_mul, add_halves, sub_self, realChar_zero, Measure.pontryaginCharFun_one,
        Measure.pontryaginCharFun_one, probReal_univ, probReal_univ, Complex.ofReal_one,
        mul_one] at h
    have hnorm : ∀ χ : PontryaginDual (Multiplicative ℝ),
        ‖μ₁.pontryaginCharFun χ‖ = 1 ∧ ‖μ₂.pontryaginCharFun χ‖ = 1 := by
      intro χ; obtain ⟨s, rfl, -⟩ := existsUnique_realChar χ
      have h1 : ‖μ₁.pontryaginCharFun (PontryaginDual.realChar s)‖ *
          ‖μ₂.pontryaginCharFun (PontryaginDual.realChar s)‖ = 1 := by
        rw [← norm_mul, hprod1 s, norm_one]
      have hle₁ := Measure.norm_pontryaginCharFun_le_one μ₁ (PontryaginDual.realChar s)
      have hle₂ := Measure.norm_pontryaginCharFun_le_one μ₂ (PontryaginDual.realChar s)
      have hnn₁ : 0 ≤ ‖μ₁.pontryaginCharFun (PontryaginDual.realChar s)‖ := norm_nonneg _
      have hnn₂ : 0 ≤ ‖μ₂.pontryaginCharFun (PontryaginDual.realChar s)‖ := norm_nonneg _
      exact ⟨by nlinarith, by nlinarith⟩
    obtain ⟨m₁, hm₁⟩ := exists_eq_dirac_of_norm_pontryaginCharFun_eq_one fun χ ↦ (hnorm χ).1
    obtain ⟨m₂, hm₂⟩ := exists_eq_dirac_of_norm_pontryaginCharFun_eq_one fun χ ↦ (hnorm χ).2
    have hm_sum : m₁ + 1 * m₂ = 0 := by
      have hexp : ∀ s : ℝ, Complex.exp (Complex.I * ((m₁ + m₂ : ℝ) : ℂ) * (s : ℂ)) = 1 :=
        fun s ↦ by
          have h := hprod1 s
          rw [hm₁, hm₂, Measure.pontryaginCharFun_dirac, Measure.pontryaginCharFun_dirac,
            PontryaginDual.realChar_apply, PontryaginDual.realChar_apply, Circle.coe_exp,
            Circle.coe_exp, ← Complex.exp_add] at h
          rw [show Complex.I * ((m₁ + m₂ : ℝ) : ℂ) * (s : ℂ) =
            ((s * m₁ : ℝ) : ℂ) * Complex.I + ((s * m₂ : ℝ) : ℂ) * Complex.I by push_cast; ring]
          exact h
      have hzero := continuous_eq_zero_of_exp_eq_one
        (g := fun s : ℝ ↦ Complex.I * ((m₁ + m₂ : ℝ) : ℂ) * (s : ℂ)) (x₀ := (0 : ℝ))
        (continuous_const.mul Complex.continuous_ofReal) hexp (by simp) 1
      simp only [Complex.ofReal_one, mul_one] at hzero
      have hsum0 : m₁ + m₂ = 0 :=
        Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left Complex.I_ne_zero)
      linarith
    exact ⟨0, 0, m₁, m₂, le_rfl, le_rfl, by rw [feldmanGaussian_zero, hm₁],
      by rw [feldmanGaussian_zero, hm₂], by ring, hm_sum⟩
  · have hherm : ∀ (μ : Measure ℝ) (s : ℝ),
        μ.pontryaginCharFun (PontryaginDual.realChar (-s)) =
          star (μ.pontryaginCharFun (PontryaginDual.realChar s)) := fun μ s ↦ by
      rw [realChar_neg, Measure.pontryaginCharFun_inv, Complex.star_def]
    obtain ⟨σ₁, σ₂, m₁, m₂, κ₁, κ₂, hσ₁, hσ₂, -, -, hf₁_eq, hf₂_eq, hσ_eq, hm_eq⟩ :=
      heyde_real_slice_eq_exp_quadratic
        (continuous_pontryaginCharFun_realChar μ₁) (continuous_pontryaginCharFun_realChar μ₂)
        (fun _ ↦ hμ₁_ne _) (fun _ ↦ hμ₂_ne _) (hherm μ₁) (hherm μ₂)
        (fun _ ↦ Measure.norm_pontryaginCharFun_le_one μ₁ _)
        (fun _ ↦ Measure.norm_pontryaginCharFun_le_one μ₂ _) ha0 ha1 han1 hheyde
    have hκ₁ : (κ₁ : ℂ) = 1 := by
      have h0 := hf₁_eq 0
      rw [realChar_zero, Measure.pontryaginCharFun_one, probReal_univ, Complex.ofReal_one] at h0
      simpa using h0.symm
    have hκ₂ : (κ₂ : ℂ) = 1 := by
      have h0 := hf₂_eq 0
      rw [realChar_zero, Measure.pontryaginCharFun_one, probReal_univ, Complex.ofReal_one] at h0
      simpa using h0.symm
    refine ⟨σ₁, σ₂, m₁, m₂, hσ₁, hσ₂, ?_, ?_, hσ_eq, hm_eq⟩
    · refine Measure.ext_of_forall_pontryaginCharFun_eq fun χ ↦ ?_
      obtain ⟨s, rfl, -⟩ := existsUnique_realChar χ
      rw [feldmanGaussian_pontryaginCharFun hσ₁ m₁ s]; simpa [hκ₁] using hf₁_eq s
    · refine Measure.ext_of_forall_pontryaginCharFun_eq fun χ ↦ ?_
      obtain ⟨s, rfl, -⟩ := existsUnique_realChar χ
      rw [feldmanGaussian_pontryaginCharFun hσ₂ m₂ s]; simpa [hκ₂] using hf₂_eq s

/-- Real Heyde theorem in Gaussian-class form: under the hypotheses of
`real_heyde_charFun_eq_gaussian`, both `μ₁` and `μ₂` belong to `IsGaussianReal`. -/
theorem real_heyde_gaussian {μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁_ne : ∀ y, μ₁.pontryaginCharFun y ≠ 0)
    (hμ₂_ne : ∀ y, μ₂.pontryaginCharFun y ≠ 0)
    {a : ℝ} (ha0 : a ≠ 0) (han1 : a ≠ -1)
    (hheyde : ∀ s₁ s₂ : ℝ,
      μ₁.pontryaginCharFun (PontryaginDual.realChar (s₁ + s₂)) *
          μ₂.pontryaginCharFun (PontryaginDual.realChar (s₁ + a * s₂)) =
        μ₁.pontryaginCharFun (PontryaginDual.realChar (s₁ - s₂)) *
          μ₂.pontryaginCharFun (PontryaginDual.realChar (s₁ - a * s₂))) :
    IsGaussianReal μ₁ ∧ IsGaussianReal μ₂ := by
  obtain ⟨σ₁, σ₂, m₁, m₂, hσ₁, hσ₂, h₁, h₂, -, -⟩ :=
    real_heyde_charFun_eq_gaussian hμ₁_ne hμ₂_ne ha0 han1 hheyde
  exact ⟨h₁ ▸ feldmanGaussian_isGaussianReal hσ₁ m₁, h₂ ▸ feldmanGaussian_isGaussianReal hσ₂ m₂⟩

end RealHeyde

/-! ### Part 3: Automorphisms of `ℝ × ZMod 2` and Lemma 2.6 (`\label{le3}`) -/

section RealZModTwoAutAndHeyde

private lemma zmodTwo_cases (n : ZMod 2) : n = 0 ∨ n = 1 := by
  fin_cases n
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The topological automorphism `(t, m) ↦ (a * t, m)` of `ℝ × ZMod 2` for `a ≠ 0`. -/
def realZModTwoAut (a : ℝ) (ha : a ≠ 0) : (ℝ × ZMod 2) ≃ₜ+ (ℝ × ZMod 2) where
  toFun p := (a * p.1, p.2)
  invFun p := (a⁻¹ * p.1, p.2)
  left_inv p := by ext <;> simp [ha]
  right_inv p := by ext <;> simp [ha]
  map_add' p q := by ext <;> simp [mul_add]
  continuous_toFun := (continuous_const.mul continuous_fst).prodMk continuous_snd
  continuous_invFun := (continuous_const.mul continuous_fst).prodMk continuous_snd

/-- Definitional expansion of `realZModTwoAut`. -/
theorem realZModTwoAut_def (a : ℝ) (ha : a ≠ 0) (p : ℝ × ZMod 2) :
    realZModTwoAut a ha p = (a * p.1, p.2) := by rfl

/-- Evaluation of `realZModTwoAut a ha` at `p : ℝ × ZMod 2`. -/
@[simp]
theorem realZModTwoAut_apply (a : ℝ) (ha : a ≠ 0) (p : ℝ × ZMod 2) :
    realZModTwoAut a ha p = (a * p.1, p.2) := by rfl

/-- The adjoint automorphism of `realZModTwoAut a ha` sends `realZModTwoChar s n` to
`realZModTwoChar (a * s) n`. -/
@[simp]
theorem adjointAut_realZModTwoAut_apply (a : ℝ) (ha : a ≠ 0) (s : ℝ) (n : ZMod 2) :
    adjointAut (realZModTwoAut a ha) (realZModTwoChar s n) = realZModTwoChar (a * s) n := by
  refine PontryaginDual.ext fun x ↦ ?_
  rw [← ofAdd_toAdd x]
  rcases x.toAdd with ⟨t, m⟩
  rw [adjointAut_apply, realZModTwoAut_apply, realZModTwoChar_apply, realZModTwoChar_apply]
  congr 2; ring

/-- Every topological automorphism of `ℝ × ZMod 2` has the form `(t, m) ↦ (a * t, m)` for some
`a ≠ 0`. -/
theorem exists_realZModTwoAut_of_aut (α : (ℝ × ZMod 2) ≃ₜ+ (ℝ × ZMod 2)) :
    ∃ (a : ℝ) (ha : a ≠ 0), α = realZModTwoAut a ha := by
  have horder2 : α ((0 : ℝ), (1 : ZMod 2)) = ((0 : ℝ), (1 : ZMod 2)) := by
    have h11 : ((0 : ℝ), (1 : ZMod 2)) + ((0 : ℝ), (1 : ZMod 2)) = 0 := by
      ext
      · simp
      · decide
    have h2 : α ((0 : ℝ), (1 : ZMod 2)) + α ((0 : ℝ), (1 : ZMod 2)) = 0 := by
      rw [← map_add, h11, map_zero]
    have hne : α ((0 : ℝ), (1 : ZMod 2)) ≠ 0 := fun h0 ↦
      one_ne_zero (congrArg Prod.snd (α.injective (h0.trans (map_zero α).symm)))
    have hfst : (α ((0 : ℝ), (1 : ZMod 2))).1 = 0 := by
      have h1 := congrArg Prod.fst h2; simp only [Prod.fst_add, Prod.fst_zero] at h1; linarith
    rcases zmodTwo_cases (α ((0 : ℝ), (1 : ZMod 2))).2 with hm0 | hm1
    · exact absurd (Prod.ext hfst hm0) hne
    · exact Prod.ext hfst hm1
  have hsnd_zero : ∀ t : ℝ, (α (t, (0 : ZMod 2))).2 = 0 := by
    let g : ℝ → ZMod 2 := fun t ↦ (α (t, (0 : ZMod 2))).2
    have hg_cont : Continuous g :=
      continuous_snd.comp ((map_continuous α).comp (continuous_id.prodMk continuous_const))
    have hclopen : IsClopen (g ⁻¹' ({0} : Set (ZMod 2))) :=
      (isClopen_discrete ({0} : Set (ZMod 2))).preimage hg_cont
    have h0 : (0 : ℝ) ∈ g ⁻¹' ({0} : Set (ZMod 2)) := by change (α 0).2 = 0; simp
    rcases isClopen_iff.mp hclopen with hemp | huniv
    · rw [hemp] at h0; exact False.elim h0
    · intro t
      have ht : t ∈ g ⁻¹' ({0} : Set (ZMod 2)) := by rw [huniv]; trivial
      exact ht
  let f : ℝ →+ ℝ :=
    { toFun := fun t ↦ (α (t, (0 : ZMod 2))).1
      map_zero' := by change (α 0).1 = 0; simp
      map_add' := fun t₁ t₂ ↦ by
        rw [show (t₁ + t₂, (0 : ZMod 2)) = (t₁, 0) + (t₂, 0) by ext <;> simp,
          map_add, Prod.fst_add] }
  have hf_cont : Continuous f :=
    continuous_fst.comp ((map_continuous α).comp (continuous_id.prodMk continuous_const))
  set a : ℝ := f 1
  have hf_mul : ∀ t : ℝ, f t = a * t := fun t ↦ by
    simpa [a, smul_eq_mul, mul_comm] using (f.toRealLinearMap hf_cont).map_smul t (1 : ℝ)
  have ha0 : a ≠ 0 := fun h0 ↦ by
    have h1 : α ((1 : ℝ), (0 : ZMod 2)) = 0 := Prod.ext (by exact h0) (hsnd_zero 1)
    exact one_ne_zero (congrArg Prod.fst (α.injective (h1.trans (map_zero α).symm)))
  refine ⟨a, ha0, ?_⟩
  ext ⟨t, m⟩
  · rw [realZModTwoAut_apply, show (t, m) = (t, (0 : ZMod 2)) + ((0 : ℝ), m) by ext <;> simp,
      map_add, Prod.fst_add]
    have hm_fst : (α ((0 : ℝ), m)).1 = 0 := by
      rcases zmodTwo_cases m with rfl | rfl
      · change (α 0).1 = 0; simp
      · rw [horder2]
    change f t + (α ((0 : ℝ), m)).1 = a * ((t, (0 : ZMod 2)) + ((0 : ℝ), m)).1
    rw [hf_mul t, hm_fst, add_zero]; simp
  · rw [realZModTwoAut_apply, show (t, m) = (t, (0 : ZMod 2)) + ((0 : ℝ), m) by ext <;> simp,
      map_add, Prod.snd_add, hsnd_zero t, zero_add]
    rcases zmodTwo_cases m with rfl | rfl
    · change (α 0).2 = _; simp
    · rw [horder2]; simp

private lemma map_fst_realChar (s : ℝ) :
    PontryaginDual.map (ContinuousAddMonoidHom.fst ℝ (ZMod 2)).toMultiplicative
      (PontryaginDual.realChar s) = realZModTwoChar s 0 := by
  refine PontryaginDual.ext fun x ↦ ?_
  rw [← ofAdd_toAdd x]
  rcases x.toAdd with ⟨t, k⟩
  simp only [PontryaginDual.map_apply, ContinuousAddMonoidHom.toMultiplicative_apply_apply,
    toAdd_ofAdd, PontryaginDual.realChar_apply, realZModTwoChar_apply, ZMod.val_zero, mul_zero,
    pow_zero, mul_one]
  rfl

private lemma continuous_pontryaginCharFun_realZModTwoChar (μ : Measure (ℝ × ZMod 2))
    [IsFiniteMeasure μ] (n : ZMod 2) :
    Continuous (fun s : ℝ ↦ μ.pontryaginCharFun (realZModTwoChar s n)) := by
  simp_rw [Measure.pontryaginCharFun_apply]
  refine continuous_of_dominated (bound := fun _ : ℝ × ZMod 2 ↦ (1 : ℝ)) ?_ ?_
    (integrable_const 1) ?_
  · intro s
    exact (continuous_subtype_val.comp
      ((map_continuous (realZModTwoChar s n)).comp continuous_ofAdd)).aestronglyMeasurable
  · intro s; exact .of_forall fun p ↦ by rw [Circle.norm_coe]
  · refine .of_forall fun ⟨t, k⟩ ↦ ?_
    simp_rw [realZModTwoChar_coe_apply]
    exact (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).mul continuous_const

private lemma inClassTheta_of_marginal_eq_dirac {μ : Measure (ℝ × ZMod 2)}
    [IsProbabilityMeasure μ] {m : ℝ}
    (hmarg : μ.map (ContinuousAddMonoidHom.fst ℝ (ZMod 2)) = Measure.dirac m) :
    InClassTheta μ := by
  let τ : Measure (ℝ × ZMod 2) := μ ∗ Measure.dirac (-m, (0 : ZMod 2))
  let H : Set (PontryaginDual (Multiplicative (ℝ × ZMod 2))) :=
    {χ | ∃ s : ℝ, χ = realZModTwoChar s 0}
  have hτ_one : ∀ y ∈ H, τ.pontryaginCharFun y = 1 := by
    rintro y ⟨s, rfl⟩
    have hm_char : μ.pontryaginCharFun (realZModTwoChar s 0) =
        (PontryaginDual.realChar s (Multiplicative.ofAdd m) : ℂ) := by
      have h := congrArg (fun ν : Measure ℝ ↦ ν.pontryaginCharFun (PontryaginDual.realChar s))
        hmarg
      rwa [Measure.pontryaginCharFun_map, map_fst_realChar s, Measure.pontryaginCharFun_dirac] at h
    rw [Measure.pontryaginCharFun_conv, hm_char, Measure.pontryaginCharFun_dirac,
      PontryaginDual.realChar_apply, realZModTwoChar_apply]
    simp only [ZMod.val_zero, zero_mul, pow_zero, mul_one, Circle.coe_exp, ← Complex.exp_add]
    rw [show ((s * m : ℝ) : ℂ) * Complex.I + ((s * -m : ℝ) : ℂ) * Complex.I = 0 by
      push_cast; ring, Complex.exp_zero]
  have hann_sub : (annihilator (ℝ × ZMod 2) H : Set (ℝ × ZMod 2)) ⊆
      {p : ℝ × ZMod 2 | p.1 = 0} := by
    rintro ⟨t, k⟩ ht
    change t = 0
    by_contra ht0
    have hmem := (mem_annihilator_iff.mp ht) (realZModTwoChar (Real.pi / t) 0) ⟨Real.pi / t, rfl⟩
    rw [realZModTwoChar_apply, ZMod.val_zero, mul_zero, pow_zero, mul_one,
      div_mul_cancel₀ _ ht0] at hmem
    have hcoe := congrArg Subtype.val hmem
    rw [Circle.coe_exp, Complex.exp_pi_mul_I, Circle.coe_one] at hcoe
    norm_num at hcoe
  have hτ_ae : ∀ᵐ p : ℝ × ZMod 2 ∂τ, p.1 = 0 := by
    rw [ae_iff]
    exact measure_mono_null (Set.compl_subset_compl.mpr hann_sub)
      (ae_mem_annihilator_of_charFun_eq_one hτ_one)
  have hτ_indep : ∀ s : ℝ, ∀ n : ZMod 2,
      τ.pontryaginCharFun (realZModTwoChar s n) = τ.pontryaginCharFun (realZModTwoChar 0 n) :=
    fun s n ↦ by
      rw [Measure.pontryaginCharFun_apply, Measure.pontryaginCharFun_apply]
      refine integral_congr_ae (hτ_ae.mono fun ⟨t, k⟩ hp ↦ ?_)
      dsimp only at hp; subst hp; simp [realZModTwoChar_apply]
  have hμ_eq : ∀ s : ℝ, ∀ n : ZMod 2,
      μ.pontryaginCharFun (realZModTwoChar s n) =
        τ.pontryaginCharFun (realZModTwoChar 0 n) *
          Complex.exp (Complex.I * (m : ℂ) * (s : ℂ)) := fun s n ↦ by
    have hconv := hτ_indep s n
    rw [Measure.pontryaginCharFun_conv, Measure.pontryaginCharFun_dirac,
      realZModTwoChar_coe_apply] at hconv
    simp only [ZMod.val_zero, zero_mul, pow_zero, mul_one] at hconv
    calc μ.pontryaginCharFun (realZModTwoChar s n)
        = (μ.pontryaginCharFun (realZModTwoChar s n) *
            Complex.exp (Complex.I * ((-m : ℝ) : ℂ) * (s : ℂ))) *
            Complex.exp (Complex.I * (m : ℂ) * (s : ℂ)) := by
          rw [mul_assoc, ← Complex.exp_add,
            show Complex.I * ((-m : ℝ) : ℂ) * (s : ℂ) + Complex.I * (m : ℂ) * (s : ℂ) = 0 by
              push_cast; ring, Complex.exp_zero, mul_one]
      _ = τ.pontryaginCharFun (realZModTwoChar 0 n) *
            Complex.exp (Complex.I * (m : ℂ) * (s : ℂ)) := by rw [hconv]
  have hκ_real : τ.pontryaginCharFun (realZModTwoChar 0 1) =
      ((τ.pontryaginCharFun (realZModTwoChar 0 1)).re : ℂ) := by
    refine Complex.ext rfl ?_
    have hinv : τ.pontryaginCharFun (realZModTwoChar 0 1) =
        conj (τ.pontryaginCharFun (realZModTwoChar 0 1)) := by
      rw [← Measure.pontryaginCharFun_inv, realZModTwoChar_inv, neg_zero]
    have him := congrArg Complex.im hinv
    simp only [Complex.conj_im, Complex.ofReal_im] at him ⊢; linarith
  refine inClassTheta_of_charFun_eq_phiGaussianZModTwo (σ := 0) (σ' := 0) (m := m) (m' := m)
    (κ := (τ.pontryaginCharFun (realZModTwoChar 0 1)).re) le_rfl le_rfl fun s n ↦ ?_
  rw [hμ_eq s n]
  rcases zmodTwo_cases n with rfl | rfl
  · rw [realZModTwoChar_zero, Measure.pontryaginCharFun_one, probReal_univ, Complex.ofReal_one,
      one_mul, phiGaussianZModTwo_zero]; simp
  · rw [hκ_real, phiGaussianZModTwo_one]; simp

/-- Characteristic-function form of Heyde's theorem on `ℝ × ZMod 2`: if two probability
distributions `μ₁, μ₂` on `ℝ × ZMod 2` have nonvanishing characteristic functions and satisfy
`heydeEq (realZModTwoAut a ha0) μ₁ μ₂` with `a ≠ -1`, then both belong to `InClassTheta`. -/
theorem realZModTwo_heyde_charFun_inClassTheta {μ₁ μ₂ : Measure (ℝ × ZMod 2)}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁_ne : ∀ y, μ₁.pontryaginCharFun y ≠ 0)
    (hμ₂_ne : ∀ y, μ₂.pontryaginCharFun y ≠ 0)
    {a : ℝ} (ha0 : a ≠ 0) (han1 : a ≠ -1)
    (hheyde : heydeEq (realZModTwoAut a ha0) μ₁ μ₂) :
    InClassTheta μ₁ ∧ InClassTheta μ₂ := by
  have hslice : ∀ (n : ZMod 2) (s₁ s₂ : ℝ),
      μ₁.pontryaginCharFun (realZModTwoChar (s₁ + s₂) n) *
          μ₂.pontryaginCharFun (realZModTwoChar (s₁ + a * s₂) n) =
        μ₁.pontryaginCharFun (realZModTwoChar (s₁ - s₂) n) *
          μ₂.pontryaginCharFun (realZModTwoChar (s₁ - a * s₂) n) := fun n s₁ s₂ ↦ by
    have h := (heydeEq_def _ _ _).mp hheyde (realZModTwoChar s₁ n) (realZModTwoChar s₂ 0)
    rw [adjointAut_realZModTwoAut_apply, realZModTwoChar_inv, realZModTwoChar_inv,
      ← realZModTwoChar_add, ← realZModTwoChar_add, ← realZModTwoChar_add, ← realZModTwoChar_add,
      add_zero] at h
    simpa [sub_eq_add_neg] using h
  by_cases ha1 : a = 1
  · subst ha1
    let fstHom : (ℝ × ZMod 2) →ₜ+ ℝ := ContinuousAddMonoidHom.fst ℝ (ZMod 2)
    let ν₁ : Measure ℝ := μ₁.map fstHom
    let ν₂ : Measure ℝ := μ₂.map fstHom
    have hν₁_ne : ∀ y, ν₁.pontryaginCharFun y ≠ 0 := fun y ↦ by
      rw [Measure.pontryaginCharFun_map]; exact hμ₁_ne _
    have hν₂_ne : ∀ y, ν₂.pontryaginCharFun y ≠ 0 := fun y ↦ by
      rw [Measure.pontryaginCharFun_map]; exact hμ₂_ne _
    have hν_heyde : ∀ s₁ s₂ : ℝ,
        ν₁.pontryaginCharFun (PontryaginDual.realChar (s₁ + s₂)) *
            ν₂.pontryaginCharFun (PontryaginDual.realChar (s₁ + 1 * s₂)) =
          ν₁.pontryaginCharFun (PontryaginDual.realChar (s₁ - s₂)) *
            ν₂.pontryaginCharFun (PontryaginDual.realChar (s₁ - 1 * s₂)) := fun s₁ s₂ ↦ by
      simp only [ν₁, ν₂, fstHom, Measure.pontryaginCharFun_map, map_fst_realChar]
      exact hslice 0 s₁ s₂
    obtain ⟨σ₁, σ₂, m₁, m₂, hσ₁, hσ₂, hν₁_eq, hν₂_eq, hσ_sum, -⟩ :=
      real_heyde_charFun_eq_gaussian hν₁_ne hν₂_ne ha0 han1 hν_heyde
    rw [show σ₁ = 0 by linarith, feldmanGaussian_zero] at hν₁_eq
    rw [show σ₂ = 0 by linarith, feldmanGaussian_zero] at hν₂_eq
    exact ⟨inClassTheta_of_marginal_eq_dirac hν₁_eq, inClassTheta_of_marginal_eq_dirac hν₂_eq⟩
  · have hherm : ∀ (μ : Measure (ℝ × ZMod 2)) (n : ZMod 2) (s : ℝ),
        μ.pontryaginCharFun (realZModTwoChar (-s) n) =
          star (μ.pontryaginCharFun (realZModTwoChar s n)) := fun μ n s ↦ by
      rw [← realZModTwoChar_inv, Measure.pontryaginCharFun_inv, Complex.star_def]
    obtain ⟨σ₁, σ₂, m₁, m₂, κ₀₁, κ₀₂, hσ₁, hσ₂, -, -, hf₁0, hf₂0, -, -⟩ :=
      heyde_real_slice_eq_exp_quadratic
        (continuous_pontryaginCharFun_realZModTwoChar μ₁ 0)
        (continuous_pontryaginCharFun_realZModTwoChar μ₂ 0)
        (fun _ ↦ hμ₁_ne _) (fun _ ↦ hμ₂_ne _) (hherm μ₁ 0) (hherm μ₂ 0)
        (fun _ ↦ Measure.norm_pontryaginCharFun_le_one μ₁ _)
        (fun _ ↦ Measure.norm_pontryaginCharFun_le_one μ₂ _) ha0 ha1 han1 (hslice 0)
    obtain ⟨σ₁', σ₂', m₁', m₂', κ₁, κ₂, hσ₁', hσ₂', -, -, hf₁1, hf₂1, -, -⟩ :=
      heyde_real_slice_eq_exp_quadratic
        (continuous_pontryaginCharFun_realZModTwoChar μ₁ 1)
        (continuous_pontryaginCharFun_realZModTwoChar μ₂ 1)
        (fun _ ↦ hμ₁_ne _) (fun _ ↦ hμ₂_ne _) (hherm μ₁ 1) (hherm μ₂ 1)
        (fun _ ↦ Measure.norm_pontryaginCharFun_le_one μ₁ _)
        (fun _ ↦ Measure.norm_pontryaginCharFun_le_one μ₂ _) ha0 ha1 han1 (hslice 1)
    have hκ₀₁ : (κ₀₁ : ℂ) = 1 := by
      have h0 := hf₁0 0
      rw [realZModTwoChar_zero, Measure.pontryaginCharFun_one, probReal_univ,
        Complex.ofReal_one] at h0
      simpa using h0.symm
    have hκ₀₂ : (κ₀₂ : ℂ) = 1 := by
      have h0 := hf₂0 0
      rw [realZModTwoChar_zero, Measure.pontryaginCharFun_one, probReal_univ,
        Complex.ofReal_one] at h0
      simpa using h0.symm
    refine ⟨inClassTheta_of_charFun_eq_phiGaussianZModTwo (m := m₁) (m' := m₁') (κ := κ₁)
        hσ₁ hσ₁' fun s n ↦ ?_,
      inClassTheta_of_charFun_eq_phiGaussianZModTwo (m := m₂) (m' := m₂') (κ := κ₂)
        hσ₂ hσ₂' fun s n ↦ ?_⟩
    · rcases zmodTwo_cases n with rfl | rfl
      · simpa [hκ₀₁, phiGaussianZModTwo_zero] using hf₁0 s
      · simpa [phiGaussianZModTwo_one] using hf₁1 s
    · rcases zmodTwo_cases n with rfl | rfl
      · simpa [hκ₀₂, phiGaussianZModTwo_zero] using hf₂0 s
      · simpa [phiGaussianZModTwo_one] using hf₂1 s

/-- **Heyde's theorem on `ℝ × ZMod 2`**: for a topological automorphism `realZModTwoAut a ha0`
(`(t, m) ↦ (a * t, m)`) with `a ≠ -1` and independent measurable random variables
`ξ₁, ξ₂ : Ω → ℝ × ZMod 2` whose distributions have nonvanishing characteristic functions, if the
conditional distribution of `ξ₁ + α ∘ ξ₂` given `ξ₁ + ξ₂` is symmetric, then both `P.map ξ₁` and
`P.map ξ₂` belong to `InClassTheta`. -/
theorem realZModTwo_heyde_inClassTheta {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a : ℝ} (ha0 : a ≠ 0) (han1 : a ≠ -1)
    {ξ₁ ξ₂ : Ω → ℝ × ZMod 2} (hξ₁ : Measurable ξ₁) (hξ₂ : Measurable ξ₂)
    (hindep : IndepFun ξ₁ ξ₂ P)
    (hμ₁_ne : ∀ y, (P.map ξ₁).pontryaginCharFun y ≠ 0)
    (hμ₂_ne : ∀ y, (P.map ξ₂).pontryaginCharFun y ≠ 0)
    (hsymm : IsCondSymm (fun ω ↦ ξ₁ ω + realZModTwoAut a ha0 (ξ₂ ω))
      (fun ω ↦ ξ₁ ω + ξ₂ ω) P) :
    InClassTheta (P.map ξ₁) ∧ InClassTheta (P.map ξ₂) :=
  realZModTwo_heyde_charFun_inClassTheta hμ₁_ne hμ₂_ne ha0 han1
    ((isCondSymm_iff_heydeEq (realZModTwoAut a ha0) hξ₁ hξ₂ hindep).mp hsymm)

end RealZModTwoAutAndHeyde

end Papers.arxiv_2405_20087

end
