module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seungwon Jung, "Stop using Landau gauge for
   Tight-binding Models", arXiv:2410.11909 (v1), https://arxiv.org/abs/2410.11909v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_11909.CrystalModel
public import PaperLib.NumberTheory.IntegralLattice.RationalMatrixLattice.CoprimeErasure
public import PaperLib.NumberTheory.IntegralLattice.RationalMatrixLattice.MatrixGcd
public import PaperLib.NumberTheory.IntegralLattice.RationalMatrixLattice.PreimageSublattice
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal Nonlinear Vector Potential and Commensurate Moiré Twisted Bilayer Graphene

Formalizes Section 4 (`main.tex:190–243`) and Section 5 (`main.tex:245–288`) of `arXiv:2410.11909v1`
under standard Lean axioms:

* `sub_entry_transpose_mul_mul`, `flux_quantization_of_nonlinear_commensurable`,
  `flux_quantization_rat_iff`, `flux_quantization_lower_bound`: `Tᵀ A T ∈ ℤ^{2×2}` implies
  `Φ * T.det ∈ ℤ`, `(Φ.den : ℤ) ∣ T.det`, and `C.N_atom * Φ.den ≤ C.N_atom * (mucFinset T _).card`.
* `curl2D`, `segLineIntegral`, `loopCirculation`, `loopCirculation_eq_doubleIntegral_curl2D`,
  `muc_loop_flux_eq_mul_det`, `aharonovBohm_single_valued_iff`: closed-loop Aharonov-Bohm flux
  quantization around the magnetic unit cell parallelogram for `C¹` vector potentials.
* `nonlinearOptimalA`, `nonlinearOptimalT`, `incommensurateCrystal`: optimal nonlinear gauge
  achieving `Tᵀ A T = !![0, 0; Φ.num, 0]` and MUC size `Φ.den` for every crystal, plus a connected
  incommensurate crystal with displacement `(√2, √3)` (`zRank C.hopSet = 3 > 2`) admitting no
  nonzero linear gauge (`incommensurateCrystal_no_nonzero_flux_linear_gauge`,
  `incommensurateCrystal_no_landau_gauge`, `incommensurateCrystal_no_invertible_linear_gauge`).
* `tbgTheta`, `rot2D`, `tbg_moire_superlattice_eq`, `det_tbg_moire_superlattice`,
  `det_tbg_moire_superlattice_pos`, `tbgAtomCount`, `tbgAlpha`, `tbgMatrixD`, `tbgNonlinearSize`,
  `tbgLinearSize`, `tbgLandauSize`: commensurate moiré-TBG superlattice identity (`main.tex:250`,
  verified with zero discrepancies), Table 2 exact sizes, Figure 3 benchmarks (`Φ = 5 / 7`), and
  small-angle `θ → 0⁺` asymptotics.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_11909

open Filter Matrix MeasureTheory PaperLib Submodule Topology

/-! ### Section 4: Flux Quantization and Optimal Nonlinear Gauge -/

/-- Antisymmetric entry identity `((Tᵀ A T) 1 0 - (Tᵀ A T) 0 1) = (A 1 0 - A 0 1) * T.det`
derived from `M J Mᵀ = (det M) J` (`main.tex:219, 628`). -/
theorem sub_entry_transpose_mul_mul (A : Matrix (Fin 2) (Fin 2) ℝ) (T : Matrix (Fin 2) (Fin 2) ℤ) :
    ((intMatToReal T)ᵀ * A * intMatToReal T) 1 0 -
      ((intMatToReal T)ᵀ * A * intMatToReal T) 0 1 = (A 1 0 - A 0 1) * (T.det : ℝ) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := (intMatToReal T)ᵀ
  let B : Matrix (Fin 2) (Fin 2) ℝ := M * A * Mᵀ
  have hAA : A - Aᵀ = (A 1 0 - A 0 1) • Matrix.stdSkewTwo ℝ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.stdSkewTwo_apply]
  have hBB : B - Bᵀ = ((A 1 0 - A 0 1) * (T.det : ℝ)) • Matrix.stdSkewTwo ℝ := by
    have hsub : B - Bᵀ = M * (A - Aᵀ) * Mᵀ := by
      simp [B, Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul]
    rw [hsub, hAA, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_stdSkewTwo_mul_transpose M,
      show M.det = (T.det : ℝ) by simp [M], smul_smul]
  have h10 : (B - Bᵀ) 1 0 = (((A 1 0 - A 0 1) * (T.det : ℝ)) • Matrix.stdSkewTwo ℝ) 1 0 :=
    congr_arg (fun X ↦ X 1 0) hBB
  rw [Matrix.sub_apply, Matrix.transpose_apply, Matrix.smul_apply,
    show (Matrix.stdSkewTwo ℝ) 1 0 = 1 by simp [Matrix.stdSkewTwo_apply], smul_eq_mul,
    mul_one] at h10
  dsimp only [B, M] at h10; simpa only [Matrix.transpose_transpose] using h10

/-- If `A 1 0 - A 0 1 = Φ` and `Tᵀ A T ∈ ℤ^{2×2}` (`main.tex:201`), then `Φ * T.det ∈ ℤ`
(`main.tex:219`). -/
theorem flux_quantization_of_nonlinear_commensurable (A : Matrix (Fin 2) (Fin 2) ℝ)
    (T : Matrix (Fin 2) (Fin 2) ℤ) (Φ : ℝ) (hA : A 1 0 - A 0 1 = Φ)
    (hTAT : ∀ i j : Fin 2, ∃ z : ℤ, ((intMatToReal T)ᵀ * A * intMatToReal T) i j = z) :
    ∃ m : ℤ, Φ * (T.det : ℝ) = m := by
  obtain ⟨z₁₀, hz₁₀⟩ := hTAT 1 0
  obtain ⟨z₀₁, hz₀₁⟩ := hTAT 0 1
  have h := sub_entry_transpose_mul_mul A T
  rw [hA, hz₁₀, hz₀₁] at h
  exact ⟨z₁₀ - z₀₁, by rw [Int.cast_sub]; exact h.symm⟩

/-- For rational flux `Φ : ℚ` and `T ∈ ℤ^{2×2}`, `Φ * T.det ∈ ℤ` iff `(Φ.den : ℤ) ∣ T.det`
(`main.tex:191, 219`). -/
theorem flux_quantization_rat_iff (Φ : ℚ) (T : Matrix (Fin 2) (Fin 2) ℤ) :
    (∃ m : ℤ, (Φ : ℝ) * (T.det : ℝ) = m) ↔ (Φ.den : ℤ) ∣ T.det := by
  have hden_ne : (Φ.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Φ.den_nz
  constructor
  · rintro ⟨m, hm⟩
    have hq : Φ * (T.det : ℚ) = (m : ℚ) :=
      Rat.cast_injective (α := ℝ) (by rw [Rat.cast_mul, Rat.cast_intCast, Rat.cast_intCast, hm])
    rw [← Rat.num_div_den Φ, div_mul_eq_mul_div, div_eq_iff hden_ne] at hq
    have hint : Φ.num * T.det = m * (Φ.den : ℤ) :=
      Int.cast_injective (α := ℚ) (by simpa only [Int.cast_mul, Int.cast_natCast] using hq)
    have hdvd_abs : Φ.den ∣ Φ.num.natAbs * T.det.natAbs := by
      rw [← Int.natAbs_mul, hint, Int.natAbs_mul, Int.natAbs_natCast]
      exact dvd_mul_left Φ.den m.natAbs
    exact Int.natCast_dvd.mpr (Φ.reduced.symm.dvd_of_dvd_mul_left hdvd_abs)
  · rintro ⟨k, hk⟩
    refine ⟨Φ.num * k, ?_⟩
    have hq : Φ * (T.det : ℚ) = ((Φ.num * k : ℤ) : ℚ) := by
      conv_lhs => rw [← Rat.num_div_den Φ, hk]
      rw [Int.cast_mul, Int.cast_natCast, Int.cast_mul, div_mul_eq_mul_div, div_eq_iff hden_ne]
      ring
    have hR := congr_arg (Rat.cast : ℚ → ℝ) hq
    rwa [Rat.cast_mul, Rat.cast_intCast, Rat.cast_intCast] at hR

/-- Universal flux-quantization lower bound under `Tᵀ A T ∈ ℤ^{2×2}` (`main.tex:138, 191, 219`). -/
theorem flux_quantization_lower_bound (C : TightBindingCrystal) (A : Matrix (Fin 2) (Fin 2) ℝ)
    (T : Matrix (Fin 2) (Fin 2) ℤ) (Φ : ℚ) (hT : 0 < T.det) (hA : A 1 0 - A 0 1 = (Φ : ℝ))
    (hTAT : ∀ i j : Fin 2, ∃ z : ℤ, ((intMatToReal T)ᵀ * A * intMatToReal T) i j = z) :
    (Φ.den : ℤ) ∣ T.det ∧ (Φ.den : ℤ) ≤ T.det ∧
      C.N_atom * Φ.den ≤ C.N_atom * (mucFinset T hT.ne').card := by
  have hdvd : (Φ.den : ℤ) ∣ T.det :=
    (flux_quantization_rat_iff Φ T).mp
      (flux_quantization_of_nonlinear_commensurable A T (Φ : ℝ) hA hTAT)
  have hle_int : (Φ.den : ℤ) ≤ T.det := Int.le_of_dvd hT hdvd
  refine ⟨hdvd, hle_int, ?_⟩
  rw [card_mucFinset T hT.ne']
  exact Nat.mul_le_mul_left C.N_atom (Int.ofNat_le.mp (by rwa [Int.natAbs_of_nonneg hT.le]))

/-! ### Closed-Loop Aharonov-Bohm Flux Quantization -/

/-- Scalar perpendicular curl `(∇ × 𝒜)_z(r) = ∂₀ 𝒜₁(r) - ∂₁ 𝒜₀(r)` (`main.tex:80`). -/
def curl2D (𝒜 : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (r : Fin 2 → ℝ) : ℝ :=
  fderiv ℝ (fun x ↦ 𝒜 x 1) r ![1, 0] - fderiv ℝ (fun x ↦ 𝒜 x 0) r ![0, 1]
lemma curl2D_def (𝒜 : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (r : Fin 2 → ℝ) :
    curl2D 𝒜 r = fderiv ℝ (fun x ↦ 𝒜 x 1) r ![1, 0] - fderiv ℝ (fun x ↦ 𝒜 x 0) r ![0, 1] := by
  rw [curl2D]

/-- Straight-segment line integral `∫_p^q 𝒜 · dr` on `ℝ²` (`main.tex:93`). -/
def segLineIntegral (𝒜 : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (p q : Fin 2 → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, 𝒜 (p + s • (q - p)) ⬝ᵥ (q - p)
lemma segLineIntegral_def (𝒜 : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (p q : Fin 2 → ℝ) :
    segLineIntegral 𝒜 p q = ∫ s in (0 : ℝ)..1, 𝒜 (p + s • (q - p)) ⬝ᵥ (q - p) := by
  rw [segLineIntegral]

/-- Closed-loop boundary circulation of `𝒜` around the parallelogram at `r₀` spanned by `u₀, u₁`. -/
def loopCirculation (𝒜 : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (r₀ u₀ u₁ : Fin 2 → ℝ) : ℝ :=
  segLineIntegral 𝒜 r₀ (r₀ + u₀) + segLineIntegral 𝒜 (r₀ + u₀) (r₀ + u₀ + u₁) +
    segLineIntegral 𝒜 (r₀ + u₀ + u₁) (r₀ + u₁) + segLineIntegral 𝒜 (r₀ + u₁) r₀
lemma loopCirculation_def (𝒜 : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (r₀ u₀ u₁ : Fin 2 → ℝ) :
    loopCirculation 𝒜 r₀ u₀ u₁ =
      segLineIntegral 𝒜 r₀ (r₀ + u₀) + segLineIntegral 𝒜 (r₀ + u₀) (r₀ + u₀ + u₁) +
        segLineIntegral 𝒜 (r₀ + u₀ + u₁) (r₀ + u₁) + segLineIntegral 𝒜 (r₀ + u₁) r₀ := by
  rw [loopCirculation]

private lemma segLineIntegral_reverse {𝒜 : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (p q : Fin 2 → ℝ) :
    segLineIntegral 𝒜 q p = -segLineIntegral 𝒜 p q := by
  rw [segLineIntegral_def, segLineIntegral_def]
  have hcomp := intervalIntegral.integral_comp_sub_left
    (fun s : ℝ ↦ 𝒜 (p + s • (q - p)) ⬝ᵥ (q - p)) (1 : ℝ) (a := (0 : ℝ)) (b := (1 : ℝ))
  simp only [sub_zero, sub_self] at hcomp
  have hcongr : ∀ s : ℝ, 𝒜 (q + s • (p - q)) ⬝ᵥ (p - q) =
      -(𝒜 (p + (1 - s) • (q - p)) ⬝ᵥ (q - p)) := fun s ↦ by
    rw [show q + s • (p - q) = p + (1 - s) • (q - p) by ext i; simp; ring,
      show p - q = -(q - p) by ext i; simp, dotProduct_neg]
  simp_rw [hcongr]; rw [intervalIntegral.integral_neg, hcomp]

private lemma continuous_dot_vec {X : Type*} [TopologicalSpace X] {g : X → (Fin 2 → ℝ)}
    (hg : Continuous g) (v : Fin 2 → ℝ) : Continuous (fun x ↦ g x ⬝ᵥ v) := by
  simp only [dotProduct, Fin.sum_univ_two]
  exact (((continuous_apply 0).comp hg).mul continuous_const).add
    (((continuous_apply 1).comp hg).mul continuous_const)

private lemma hasDerivAt_dot_vec {𝒜 : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {γ : ℝ → (Fin 2 → ℝ)}
    {w v : Fin 2 → ℝ} {x : ℝ} (h𝒜 : DifferentiableAt ℝ 𝒜 (γ x)) (hγ : HasDerivAt γ w x) :
    HasDerivAt (fun τ ↦ 𝒜 (γ τ) ⬝ᵥ v) ((fderiv ℝ 𝒜 (γ x) w) ⬝ᵥ v) x := by
  let pr0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let pr1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  have hA := h𝒜.hasFDerivAt.comp_hasDerivAt x hγ
  simp only [dotProduct, Fin.sum_univ_two]
  exact ((pr0.hasFDerivAt.comp_hasDerivAt x hA).mul_const (v 0)).add
    ((pr1.hasFDerivAt.comp_hasDerivAt x hA).mul_const (v 1))

private lemma curl2D_parallelogram_pt {𝒜 : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (h𝒜 : Differentiable ℝ 𝒜) (u₀ u₁ r : Fin 2 → ℝ) :
    (fderiv ℝ 𝒜 r u₀) ⬝ᵥ u₁ - (fderiv ℝ 𝒜 r u₁) ⬝ᵥ u₀ =
      (u₀ 0 * u₁ 1 - u₀ 1 * u₁ 0) * curl2D 𝒜 r := by
  let D := fderiv ℝ 𝒜 r
  let pr0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let pr1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  have hA1 : fderiv ℝ (fun x ↦ 𝒜 x 1) r ![1, 0] = D ![1, 0] 1 :=
    congr_arg (fun L : (Fin 2 → ℝ) →L[ℝ] ℝ ↦ L ![1, 0])
      ((pr1.hasFDerivAt.comp r (h𝒜 r).hasFDerivAt).fderiv)
  have hA0 : fderiv ℝ (fun x ↦ 𝒜 x 0) r ![0, 1] = D ![0, 1] 0 :=
    congr_arg (fun L : (Fin 2 → ℝ) →L[ℝ] ℝ ↦ L ![0, 1])
      ((pr0.hasFDerivAt.comp r (h𝒜 r).hasFDerivAt).fderiv)
  have hu₀ : u₀ = u₀ 0 • ![1, 0] + u₀ 1 • ![0, 1] := by ext i; fin_cases i <;> simp
  have hu₁ : u₁ = u₁ 0 • ![1, 0] + u₁ 1 • ![0, 1] := by ext i; fin_cases i <;> simp
  rw [curl2D_def, hA1, hA0]; change (D u₀) ⬝ᵥ u₁ - (D u₁) ⬝ᵥ u₀ = _
  conv_lhs => arg 1; arg 1; rw [hu₀]
  conv_lhs => arg 2; arg 1; rw [hu₁]
  simp only [map_add, map_smul, dotProduct, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]; ring

/-- Green-Stokes theorem on any parallelogram in `ℝ²` for a `C¹` vector potential `𝒜`. -/
theorem loopCirculation_eq_doubleIntegral_curl2D {𝒜 : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (h𝒜 : ContDiff ℝ 1 𝒜) (r₀ u₀ u₁ : Fin 2 → ℝ) :
    loopCirculation 𝒜 r₀ u₀ u₁ =
      ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
        (u₀ 0 * u₁ 1 - u₀ 1 * u₁ 0) * curl2D 𝒜 (r₀ + s • u₀ + t • u₁) := by
  let P : ℝ → ℝ → (Fin 2 → ℝ) := fun s t ↦ r₀ + s • u₀ + t • u₁
  let F₁ : ℝ → ℝ → ℝ := fun s t ↦ (fderiv ℝ 𝒜 (P s t) u₀) ⬝ᵥ u₁
  let F₀ : ℝ → ℝ → ℝ := fun s t ↦ (fderiv ℝ 𝒜 (P s t) u₁) ⬝ᵥ u₀
  have h𝒜_diff : Differentiable ℝ 𝒜 := h𝒜.differentiable one_ne_zero
  have hP_cont : Continuous (Function.uncurry P) :=
    (continuous_const.add (continuous_fst.smul continuous_const)).add
      (continuous_snd.smul continuous_const)
  have hF1_cont : Continuous F₁.uncurry :=
    continuous_dot_vec (Continuous.clm_apply ((h𝒜.continuous_fderiv one_ne_zero).comp hP_cont)
      continuous_const) u₁
  have hF0_cont : Continuous F₀.uncurry :=
    continuous_dot_vec (Continuous.clm_apply ((h𝒜.continuous_fderiv one_ne_zero).comp hP_cont)
      continuous_const) u₀
  have he0 : segLineIntegral 𝒜 r₀ (r₀ + u₀) = ∫ s in (0 : ℝ)..1, 𝒜 (P s 0) ⬝ᵥ u₀ := by
    rw [segLineIntegral_def]; congr 1; ext s; simp [P]
  have he1 : segLineIntegral 𝒜 (r₀ + u₀) (r₀ + u₀ + u₁) =
      ∫ t in (0 : ℝ)..1, 𝒜 (P 1 t) ⬝ᵥ u₁ := by
    rw [segLineIntegral_def]; congr 1; ext t
    rw [show r₀ + u₀ + t • (r₀ + u₀ + u₁ - (r₀ + u₀)) = P 1 t by ext i; simp [P],
      show r₀ + u₀ + u₁ - (r₀ + u₀) = u₁ by ext i; simp]
  have he2 : segLineIntegral 𝒜 (r₀ + u₀ + u₁) (r₀ + u₁) =
      -∫ s in (0 : ℝ)..1, 𝒜 (P s 1) ⬝ᵥ u₀ := by
    rw [segLineIntegral_reverse (r₀ + u₁) (r₀ + u₀ + u₁), segLineIntegral_def]; congr 2; ext s
    rw [show r₀ + u₁ + s • (r₀ + u₀ + u₁ - (r₀ + u₁)) = P s 1 by ext i; simp [P]; ring,
      show r₀ + u₀ + u₁ - (r₀ + u₁) = u₀ by ext i; simp]
  have he3 : segLineIntegral 𝒜 (r₀ + u₁) r₀ = -∫ t in (0 : ℝ)..1, 𝒜 (P 0 t) ⬝ᵥ u₁ := by
    rw [segLineIntegral_reverse r₀ (r₀ + u₁), segLineIntegral_def]; congr 2; ext t; simp [P]
  have hftc1 : ∀ t : ℝ, 𝒜 (P 1 t) ⬝ᵥ u₁ - 𝒜 (P 0 t) ⬝ᵥ u₁ = ∫ s in (0 : ℝ)..1, F₁ s t := fun t ↦
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ 𝒜 (P s t) ⬝ᵥ u₁)
      (fun s _ ↦ hasDerivAt_dot_vec (h𝒜_diff (P s t))
        (by simpa [P, one_smul, add_assoc] using
          (((hasDerivAt_id s).smul_const u₀).add_const (t • u₁)).const_add r₀))
      ((hF1_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 1)).symm
  have hftc0 : ∀ s : ℝ, 𝒜 (P s 1) ⬝ᵥ u₀ - 𝒜 (P s 0) ⬝ᵥ u₀ = ∫ t in (0 : ℝ)..1, F₀ s t := fun s ↦
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ 𝒜 (P s t) ⬝ᵥ u₀)
      (fun t _ ↦ hasDerivAt_dot_vec (h𝒜_diff (P s t))
        (by simpa [P, one_smul, add_assoc] using
          ((hasDerivAt_id t).smul_const u₁).const_add (r₀ + s • u₀)))
      ((hF0_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)).symm
  have hswap : ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, F₁ s t =
      ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, F₁ s t := by
    symm; refine MeasureTheory.intervalIntegral_intervalIntegral_swap (F := F₁) ?_
    rw [MeasureTheory.Measure.volume_eq_prod ℝ ℝ]
    exact (hF1_cont.continuousOn.integrableOn_compact
      (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
  have hcont_e1 : ∀ c : ℝ, IntervalIntegrable (fun t ↦ 𝒜 (P c t) ⬝ᵥ u₁) volume 0 1 := fun c ↦
    (continuous_dot_vec (show Continuous fun t ↦ 𝒜 (P c t) from
      h𝒜.continuous.comp (hP_cont.comp (continuous_const.prodMk continuous_id)))
      u₁).intervalIntegrable 0 1
  have hcont_e0 : ∀ c : ℝ, IntervalIntegrable (fun s ↦ 𝒜 (P s c) ⬝ᵥ u₀) volume 0 1 := fun c ↦
    (continuous_dot_vec (show Continuous fun s ↦ 𝒜 (P s c) from
      h𝒜.continuous.comp (hP_cont.comp (continuous_id.prodMk continuous_const)))
      u₀).intervalIntegrable 0 1
  rw [loopCirculation_def, he0, he1, he2, he3, show
    (∫ s in (0 : ℝ)..1, 𝒜 (P s 0) ⬝ᵥ u₀) + (∫ t in (0 : ℝ)..1, 𝒜 (P 1 t) ⬝ᵥ u₁) +
      -(∫ s in (0 : ℝ)..1, 𝒜 (P s 1) ⬝ᵥ u₀) + -(∫ t in (0 : ℝ)..1, 𝒜 (P 0 t) ⬝ᵥ u₁) =
    ((∫ t in (0 : ℝ)..1, 𝒜 (P 1 t) ⬝ᵥ u₁) - (∫ t in (0 : ℝ)..1, 𝒜 (P 0 t) ⬝ᵥ u₁)) -
    ((∫ s in (0 : ℝ)..1, 𝒜 (P s 1) ⬝ᵥ u₀) - (∫ s in (0 : ℝ)..1, 𝒜 (P s 0) ⬝ᵥ u₀)) by ring,
    ← intervalIntegral.integral_sub (hcont_e1 1) (hcont_e1 0),
    ← intervalIntegral.integral_sub (hcont_e0 1) (hcont_e0 0)]
  simp_rw [hftc1, hftc0]
  rw [hswap, ← intervalIntegral.integral_sub
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := F₁)
      hF1_cont 0 1).intervalIntegrable 0 1)
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := F₀)
      hF0_cont 0 1).intervalIntegrable 0 1)]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [← intervalIntegral.integral_sub
    ((show Continuous (F₁ s) from
      hF1_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)
    ((show Continuous (F₀ s) from
      hF0_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)]
  exact intervalIntegral.integral_congr fun t _ ↦ curl2D_parallelogram_pt h𝒜_diff u₀ u₁ (P s t)

/-- Closed-loop magnetic flux around the MUC parallelogram spanned by `(V T) e₀` and `(V T) e₁`
equals `Φ * T.det` (`main.tex:80, 219`). -/
theorem muc_loop_flux_eq_mul_det {𝒜 : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (h𝒜 : ContDiff ℝ 1 𝒜)
    (V : Matrix (Fin 2) (Fin 2) ℝ) (T : Matrix (Fin 2) (Fin 2) ℤ) (r₀ : Fin 2 → ℝ)
    (q B h : ℝ) (hh : h ≠ 0) (hcurl : ∀ r, curl2D 𝒜 r = B) :
    let u₀ := (V * intMatToReal T) *ᵥ ![1, 0]
    let u₁ := (V * intMatToReal T) *ᵥ ![0, 1]
    let Φ := q * B * V.det / h
    (q / h) * loopCirculation 𝒜 r₀ u₀ u₁ = Φ * (T.det : ℝ) := by
  intro u₀ u₁ Φ
  rw [loopCirculation_eq_doubleIntegral_curl2D h𝒜 r₀ u₀ u₁]; simp_rw [hcurl]
  have hdet : u₀ 0 * u₁ 1 - u₀ 1 * u₁ 0 = V.det * (T.det : ℝ) := by
    rw [← det_intMatToReal, ← Matrix.det_mul, Matrix.det_fin_two]
    simp [u₀, u₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  rw [hdet]; simp only [intervalIntegral.integral_const, sub_zero, one_smul]
  dsimp [Φ]; field_simp [hh]

/-- Single-valuedness of `exp(2π i Φ |T|) = 1` around the MUC parallelogram is equivalent to
`(Φ.den : ℤ) ∣ T.det` for rational `Φ : ℚ` (`main.tex:68, 219`). -/
theorem aharonovBohm_single_valued_iff (Φ : ℚ) (T : Matrix (Fin 2) (Fin 2) ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * (((Φ : ℝ) * (T.det : ℝ) : ℝ) : ℂ)) = 1 ↔
      (Φ.den : ℤ) ∣ T.det := by
  rw [← flux_quantization_rat_iff Φ T, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    exact ⟨n, Complex.ofReal_injective (mul_left_cancel₀ hpi (hn.trans (mul_comm _ _)))⟩
  · rintro ⟨m, hm⟩; exact ⟨m, by rw [hm]; push_cast; ring⟩

/-! ### Optimal Nonlinear Gauge Choice and Incommensurate Atomic Positions -/

/-- Optimal Landau-like matrix `A = !![0, 0; Φ, 0]` (`main.tex:225`). -/
def nonlinearOptimalA (Φ : ℚ) : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; (Φ : ℝ), 0]
lemma nonlinearOptimalA_def (Φ : ℚ) : nonlinearOptimalA Φ = !![0, 0; (Φ : ℝ), 0] := by
  rw [nonlinearOptimalA]

/-- Optimal MUC matrix `T = !![Φ.den, 0; 0, 1]` (`main.tex:225`). -/
def nonlinearOptimalT (Φ : ℚ) : Matrix (Fin 2) (Fin 2) ℤ := !![(Φ.den : ℤ), 0; 0, 1]
lemma nonlinearOptimalT_def (Φ : ℚ) : nonlinearOptimalT Φ = !![(Φ.den : ℤ), 0; 0, 1] := by
  rw [nonlinearOptimalT]

/-- `nonlinearOptimalA Φ` has normalized magnetic flux `Φ` (`main.tex:197, 225`). -/
@[simp] theorem sub_entry_nonlinearOptimalA (Φ : ℚ) :
    nonlinearOptimalA Φ 1 0 - nonlinearOptimalA Φ 0 1 = (Φ : ℝ) := by
  rw [nonlinearOptimalA_def]; simp

/-- `(nonlinearOptimalT Φ).det = Φ.den` (`main.tex:225–227`). -/
@[simp] theorem det_nonlinearOptimalT (Φ : ℚ) : (nonlinearOptimalT Φ).det = (Φ.den : ℤ) := by
  rw [nonlinearOptimalT_def, Matrix.det_fin_two]; simp

/-- `0 < (nonlinearOptimalT Φ).det` for all `Φ : ℚ` (`main.tex:225`). -/
theorem det_nonlinearOptimalT_pos (Φ : ℚ) : 0 < (nonlinearOptimalT Φ).det := by
  rw [det_nonlinearOptimalT]; exact Int.natCast_pos.mpr Φ.pos

/-- Exact matrix product `Tᵀ A T = !![0, 0; Φ.num, 0]` (`main.tex:225–227, 234`). -/
theorem transpose_mul_nonlinearOptimalA_mul (Φ : ℚ) :
    (intMatToReal (nonlinearOptimalT Φ))ᵀ * nonlinearOptimalA Φ *
        intMatToReal (nonlinearOptimalT Φ) = !![0, 0; (Φ.num : ℝ), 0] := by
  rw [nonlinearOptimalA_def, nonlinearOptimalT_def]
  have hmul : (Φ : ℝ) * (Φ.den : ℝ) = (Φ.num : ℝ) := by exact_mod_cast Rat.mul_den_eq_num Φ
  ext i j
  fin_cases i <;> fin_cases j <;> simp [intMatToReal_apply, Matrix.mul_apply, Fin.sum_univ_two]
  linarith

/-- `(nonlinearOptimalA Φ, nonlinearOptimalT Φ)` satisfies `Tᵀ A T ∈ ℤ^{2×2}` (`main.tex:227`). -/
theorem nonlinearOptimal_commensurable (Φ : ℚ) (i j : Fin 2) :
    ∃ z : ℤ, ((intMatToReal (nonlinearOptimalT Φ))ᵀ * nonlinearOptimalA Φ *
      intMatToReal (nonlinearOptimalT Φ)) i j = z := by
  rw [transpose_mul_nonlinearOptimalA_mul]
  fin_cases i <;> fin_cases j
  · exact ⟨0, by simp⟩
  · exact ⟨0, by simp⟩
  · exact ⟨Φ.num, by simp⟩
  · exact ⟨0, by simp⟩

/-- Exact MUC cardinality `(mucFinset (nonlinearOptimalT Φ) _).card = Φ.den` (`main.tex:227`). -/
theorem card_mucFinset_nonlinearOptimalT (Φ : ℚ) :
    (mucFinset (nonlinearOptimalT Φ) (det_nonlinearOptimalT_pos Φ).ne').card = Φ.den := by
  rw [card_mucFinset, det_nonlinearOptimalT, Int.natAbs_natCast]

/-- `(nonlinearOptimalA Φ, nonlinearOptimalT Φ)` achieves `C.N_atom * Φ.den` (`main.tex:227`). -/
theorem hamiltonian_size_nonlinearOptimalT (C : TightBindingCrystal) (Φ : ℚ) :
    C.N_atom * (mucFinset (nonlinearOptimalT Φ) (det_nonlinearOptimalT_pos Φ).ne').card =
      C.N_atom * Φ.den := by
  rw [card_mucFinset_nonlinearOptimalT]

/-- Kagome half-flux benchmark (`Φ = 1 / 2`, `α = 2`, `main.tex:154, 183, 241`). -/
theorem kagome_half_flux_benchmark :
    (nonlinearOptimalT (1 / 2 : ℚ)).det = 2 ∧ ((1 / 2 : ℚ) / 2).den = 4 := by
  rw [det_nonlinearOptimalT]; norm_num

/-- Connected 2-atom crystal with irrational displacement `(√2 / 2, √3 / 2) ∈ [0, 1)²`
(`main.tex:70, 256`). -/
def incommensurateCrystal : TightBindingCrystal where
  N_atom := 2
  N_hop := 3
  V := 1
  hV := by simp
  atomPos n := if n.1 = 0 then ![0, 0] else ![Real.sqrt 2 / 2, Real.sqrt 3 / 2]
  bonds m :=
    if m.1 = 0 then ⟨⟨0, by decide⟩, ⟨0, by decide⟩, ![1, 0], 1⟩
    else if m.1 = 1 then ⟨⟨0, by decide⟩, ⟨0, by decide⟩, ![0, 1], 1⟩
    else ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ![0, 0], 1⟩

lemma incommensurateCrystal_hopSet :
    incommensurateCrystal.hopSet = {![1, 0], ![0, 1], ![Real.sqrt 2 / 2, Real.sqrt 3 / 2]} := by
  rw [TightBindingCrystal.hopSet_def]; ext v
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨_ | _ | _ | m, hm⟩, rfl⟩
    · exact Or.inl (by rw [TightBindingCrystal.hopDisp_def]; ext i; fin_cases i <;>
        simp [incommensurateCrystal])
    · exact Or.inr (Or.inl (by rw [TightBindingCrystal.hopDisp_def]; ext i; fin_cases i <;>
        simp [incommensurateCrystal]))
    · exact Or.inr (Or.inr (by rw [TightBindingCrystal.hopDisp_def]; ext i; fin_cases i <;>
        simp [incommensurateCrystal]))
    · exfalso; simp [incommensurateCrystal] at hm; omega
  · rintro (rfl | rfl | rfl)
    · exact ⟨⟨0, by simp [incommensurateCrystal]⟩, by
        rw [TightBindingCrystal.hopDisp_def]; ext i; fin_cases i <;> simp [incommensurateCrystal]⟩
    · exact ⟨⟨1, by simp [incommensurateCrystal]⟩, by
        rw [TightBindingCrystal.hopDisp_def]; ext i; fin_cases i <;> simp [incommensurateCrystal]⟩
    · exact ⟨⟨2, by simp [incommensurateCrystal]⟩, by
        rw [TightBindingCrystal.hopDisp_def]; ext i; fin_cases i <;> simp [incommensurateCrystal]⟩

/-- Both basis atoms of `incommensurateCrystal` lie inside the fundamental unit cell `[0, 1)²`. -/
theorem incommensurateCrystal_latFloor_atomPos (n : Fin incommensurateCrystal.N_atom) :
    latFloor incommensurateCrystal.V (incommensurateCrystal.atomPos n) = 0 := by
  rw [latFloor_eq_zero_iff]
  rcases n with ⟨_ | _ | k, hk⟩
  · intro i; fin_cases i <;> simp [incommensurateCrystal]
  · have h2 : Real.sqrt 2 < 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    have h3 : Real.sqrt 3 < 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
    have hv0 : (incommensurateCrystal.V⁻¹ *ᵥ incommensurateCrystal.atomPos ⟨1, hk⟩) 0 =
        Real.sqrt 2 / 2 := by simp [incommensurateCrystal]
    have hv1 : (incommensurateCrystal.V⁻¹ *ᵥ incommensurateCrystal.atomPos ⟨1, hk⟩) 1 =
        Real.sqrt 3 / 2 := by simp [incommensurateCrystal]
    intro i; fin_cases i
    · change (incommensurateCrystal.V⁻¹ *ᵥ incommensurateCrystal.atomPos ⟨1, hk⟩) 0 ∈
        Set.Ico (0 : ℝ) 1
      rw [hv0]; exact ⟨by positivity, by linarith⟩
    · change (incommensurateCrystal.V⁻¹ *ᵥ incommensurateCrystal.atomPos ⟨1, hk⟩) 1 ∈
        Set.Ico (0 : ℝ) 1
      rw [hv1]; exact ⟨by positivity, by linarith⟩
  · exfalso; simp [incommensurateCrystal] at hk

/-- `incommensurateCrystal` has a connected tight-binding hopping graph (`main.tex:78`). -/
theorem incommensurateCrystal_connected : incommensurateCrystal.hopGraph.Connected := by
  let a₀ : Fin incommensurateCrystal.N_atom := ⟨0, by simp [incommensurateCrystal]⟩
  have step0 : ∀ u : Fin 2 → ℤ,
      incommensurateCrystal.hopGraph.Reachable (u, a₀) (u + ![1, 0], a₀) := fun u ↦
    SimpleGraph.Adj.reachable <| (TightBindingCrystal.hopGraph_adj_iff _ _ _).mpr
      ⟨fun h ↦ by have := congr_fun (congr_arg Prod.fst h) 0; simp at this,
       Or.inl ⟨⟨0, by simp [incommensurateCrystal]⟩, by simp [a₀, incommensurateCrystal]⟩⟩
  have step1 : ∀ u : Fin 2 → ℤ,
      incommensurateCrystal.hopGraph.Reachable (u, a₀) (u + ![0, 1], a₀) := fun u ↦
    SimpleGraph.Adj.reachable <| (TightBindingCrystal.hopGraph_adj_iff _ _ _).mpr
      ⟨fun h ↦ by have := congr_fun (congr_arg Prod.fst h) 1; simp at this,
       Or.inl ⟨⟨1, by simp [incommensurateCrystal]⟩, by simp [a₀, incommensurateCrystal]⟩⟩
  have reach_nat : ∀ {d}
      (_ : ∀ w, incommensurateCrystal.hopGraph.Reachable (w, a₀) (w + d, a₀)) (n : ℕ)
      (w : Fin 2 → ℤ), incommensurateCrystal.hopGraph.Reachable (w, a₀) (w + (n : ℤ) • d, a₀) := by
    intro d hstep n; induction n with
    | zero => intro w; simp
    | succ n ih =>
      intro w
      rw [show w + ((n + 1 : ℕ) : ℤ) • d = (w + (n : ℤ) • d) + d by ext j; simp [add_smul]; ring]
      exact (ih w).trans (hstep _)
  have reach_int : ∀ {d}
      (_ : ∀ w, incommensurateCrystal.hopGraph.Reachable (w, a₀) (w + d, a₀)) (k : ℤ)
      (w : Fin 2 → ℤ), incommensurateCrystal.hopGraph.Reachable (w, a₀) (w + k • d, a₀) := by
    intro d hstep k w
    rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
    · exact reach_nat hstep n w
    · have h := (reach_nat hstep n (w + (-(n : ℤ)) • d)).symm
      rwa [show (w + (-(n : ℤ)) • d) + (n : ℤ) • d = w by ext j; simp] at h
  have reach_u : ∀ u : Fin 2 → ℤ, incommensurateCrystal.hopGraph.Reachable (0, a₀) (u, a₀) :=
    fun u ↦ by
      rw [show u = (0 + u 0 • ![1, 0]) + u 1 • ![0, 1] by ext j; fin_cases j <;> simp]
      exact (reach_int step0 (u 0) 0).trans (reach_int step1 (u 1) _)
  refine (incommensurateCrystal.hopGraph.connected_iff_exists_forall_reachable).mpr ⟨(0, a₀), ?_⟩
  rintro ⟨u, ⟨_ | _ | n, hn⟩⟩
  · exact reach_u u
  · refine (reach_u u).trans (SimpleGraph.Adj.reachable ?_)
    rw [TightBindingCrystal.hopGraph_adj_iff]
    exact ⟨fun h ↦ by have := congr_arg (fun p ↦ p.2.1) h; simp [a₀] at this,
      Or.inl ⟨⟨2, by simp [incommensurateCrystal]⟩, rfl, rfl,
        by ext j; fin_cases j <;> simp [incommensurateCrystal]⟩⟩
  · exfalso; simp [incommensurateCrystal] at hn

/-- The hopping trajectory set of `incommensurateCrystal` has `ℤ`-rank `3 > 2` (`main.tex:256`). -/
theorem zRank_incommensurateCrystal_hopSet : zRank incommensurateCrystal.hopSet = 3 := by
  rw [incommensurateCrystal_hopSet, zRank_def, zSpan_def]
  let g : Fin 3 → (Fin 2 → ℝ) := ![![1, 0], ![0, 1], ![Real.sqrt 2 / 2, Real.sqrt 3 / 2]]
  have hrange : Set.range g = {![1, 0], ![0, 1], ![Real.sqrt 2 / 2, Real.sqrt 3 / 2]} := by
    ext v; constructor
    · rintro ⟨k, rfl⟩; fin_cases k <;> simp [g]
    · rintro (rfl | rfl | rfl) <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩
  let φ : (Fin 3 → ℤ) →ₗ[ℤ] (Fin 2 → ℝ) := Fintype.linearCombination ℤ g
  have hφ_inj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro c hc; rw [LinearMap.mem_ker] at hc
    have hc0 : (c 0 : ℝ) + (c 2 : ℝ) * (Real.sqrt 2 / 2) = 0 := by
      simpa [φ, Fintype.linearCombination_apply, Fin.sum_univ_three, g] using congr_fun hc 0
    have hc1 : (c 1 : ℝ) + (c 2 : ℝ) * (Real.sqrt 3 / 2) = 0 := by
      simpa [φ, Fintype.linearCombination_apply, Fin.sum_univ_three, g] using congr_fun hc 1
    have h2 : c 2 = 0 := by
      by_contra hne
      exact irrational_sqrt_two.ne_rational (-2 * c 0) (c 2)
        (by rw [eq_div_iff (Int.cast_ne_zero.mpr hne)]; push_cast; linarith)
    have h0 : c 0 = 0 := by simpa [h2] using hc0
    have h1 : c 1 = 0 := by simpa [h2] using hc1
    ext k; fin_cases k <;> assumption
  rw [← hrange, ← Fintype.range_linearCombination ℤ g, LinearMap.finrank_range_of_inj hφ_inj]; simp

private lemma two_mul_sq_eq_three_mul_sq {a b : ℤ} (h : 2 * a ^ 2 = 3 * b ^ 2) :
    a = 0 ∧ b = 0 := by
  suffices hmain : ∀ n : ℕ, ∀ a b : ℤ, a.natAbs + b.natAbs ≤ n →
      2 * a ^ 2 = 3 * b ^ 2 → a = 0 ∧ b = 0 from
    hmain (a.natAbs + b.natAbs) a b le_rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b hle hab
    by_cases hzero : a = 0 ∧ b = 0
    · exact hzero
    · have hpos : 0 < a.natAbs + b.natAbs := by
        by_contra h0
        have ha0 : a.natAbs = 0 := by omega
        have hb0 : b.natAbs = 0 := by omega
        exact hzero ⟨Int.natAbs_eq_zero.mp ha0, Int.natAbs_eq_zero.mp hb0⟩
      have hb_even : 2 ∣ b := by
        by_contra hb_odd
        obtain ⟨k, rfl⟩ : ∃ k, b = 2 * k + 1 := ⟨b / 2, by omega⟩
        have h3b : 3 * (2 * k + 1) ^ 2 = 2 * (6 * k ^ 2 + 6 * k + 1) + 1 := by ring
        omega
      obtain ⟨b', rfl⟩ := hb_even
      have ha_even : 2 ∣ a := by
        have hsq : a ^ 2 = 2 * (3 * b' ^ 2) := by linarith
        by_contra ha_odd
        obtain ⟨k, rfl⟩ : ∃ k, a = 2 * k + 1 := ⟨a / 2, by omega⟩
        have ha2 : (2 * k + 1) ^ 2 = 2 * (2 * k ^ 2 + 2 * k) + 1 := by ring
        omega
      obtain ⟨a', rfl⟩ := ha_even
      have hdiv : 2 * a' ^ 2 = 3 * b' ^ 2 := by linarith
      have hlt : a'.natAbs + b'.natAbs < n := by
        have ha_abs : (2 * a').natAbs = 2 * a'.natAbs := by simp [Int.natAbs_mul]
        have hb_abs : (2 * b').natAbs = 2 * b'.natAbs := by simp [Int.natAbs_mul]
        omega
      obtain ⟨ha', hb'⟩ := ih (a'.natAbs + b'.natAbs) hlt a' b' le_rfl hdiv
      simp [ha', hb']

private lemma int_sqrt_two_add_sqrt_three_eq_int {a b z : ℤ}
    (h : (a : ℝ) * Real.sqrt 2 + (b : ℝ) * Real.sqrt 3 = (z : ℝ)) : a = 0 ∧ b = 0 := by
  by_cases haz : a * z = 0
  · rcases mul_eq_zero.mp haz with rfl | rfl
    · refine ⟨rfl, ?_⟩
      by_contra hb
      have h3 : (b : ℝ) * Real.sqrt 3 = (z : ℝ) := by simpa using h
      exact (Nat.Prime.irrational_sqrt (by decide : Nat.Prime 3)).ne_rational z b
        (by rw [eq_div_iff (Int.cast_ne_zero.mpr hb)]; norm_num; linarith)
    · have hsum : (a : ℝ) * Real.sqrt 2 = -((b : ℝ) * Real.sqrt 3) := by
        have h0 : (a : ℝ) * Real.sqrt 2 + (b : ℝ) * Real.sqrt 3 = 0 := by simpa using h
        linarith
      have hsq : ((a : ℝ) * Real.sqrt 2) ^ 2 = (-((b : ℝ) * Real.sqrt 3)) ^ 2 :=
        congr_arg (· ^ 2) hsum
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hintR : ((2 * a ^ 2 : ℤ) : ℝ) = ((3 * b ^ 2 : ℤ) : ℝ) := by
        push_cast; nlinarith [hsq, hsq2, hsq3]
      exact two_mul_sq_eq_three_mul_sq (Int.cast_injective hintR)
  · have hsub : (a : ℝ) * Real.sqrt 2 - (z : ℝ) = -((b : ℝ) * Real.sqrt 3) := by linarith
    have hsq : ((a : ℝ) * Real.sqrt 2 - (z : ℝ)) ^ 2 = (-((b : ℝ) * Real.sqrt 3)) ^ 2 :=
      congr_arg (· ^ 2) hsub
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hmul : ((2 * a * z : ℤ) : ℝ) * Real.sqrt 2 =
        ((2 * a ^ 2 + z ^ 2 - 3 * b ^ 2 : ℤ) : ℝ) := by
      push_cast; nlinarith [hsq, hsq2, hsq3]
    have hden_ne : (2 * a * z : ℤ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero fun ha ↦ haz (by simp [ha]))
        fun hz ↦ haz (by simp [hz])
    exfalso
    exact irrational_sqrt_two.ne_rational (2 * a ^ 2 + z ^ 2 - 3 * b ^ 2) (2 * a * z)
      (by rw [eq_div_iff (Int.cast_ne_zero.mpr hden_ne)]; linarith)

/-- No nonzero linear vector potential `(A, T)` satisfies linear commensurability on
`incommensurateCrystal` (`main.tex:70, 110, 256`). -/
theorem incommensurateCrystal_no_nonzero_linear_gauge (A : Matrix (Fin 2) (Fin 2) ℝ)
    (T : Matrix (Fin 2) (Fin 2) ℤ) (hA : A ≠ 0) (hT : T.det ≠ 0) :
    ¬ (∀ R ∈ incommensurateCrystal.hopSet, ∀ i : Fin 2,
        ∃ z : ℤ, (((intMatToReal T)ᵀ * Aᵀ) *ᵥ R) i = z) := fun hlin ↦ by
  let L : Matrix (Fin 2) (Fin 2) ℝ := (intMatToReal T)ᵀ * Aᵀ
  have hL0 : L = 0 := by
    ext i j
    obtain ⟨a₀, ha₀⟩ := hlin ![1, 0] (by rw [incommensurateCrystal_hopSet]; simp) i
    obtain ⟨a₁, ha₁⟩ := hlin ![0, 1] (by rw [incommensurateCrystal_hopSet]; simp) i
    obtain ⟨z, hz⟩ := hlin ![Real.sqrt 2 / 2, Real.sqrt 3 / 2]
      (by rw [incommensurateCrystal_hopSet]; simp) i
    have hLi0 : L i 0 = (a₀ : ℝ) := by
      simpa [L, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using ha₀
    have hLi1 : L i 1 = (a₁ : ℝ) := by
      simpa [L, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using ha₁
    have hcomb : (a₀ : ℝ) * Real.sqrt 2 + (a₁ : ℝ) * Real.sqrt 3 = ((2 * z : ℤ) : ℝ) := by
      have hdot : (L *ᵥ ![Real.sqrt 2 / 2, Real.sqrt 3 / 2]) i =
          L i 0 * (Real.sqrt 2 / 2) + L i 1 * (Real.sqrt 3 / 2) := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hdot, hLi0, hLi1] at hz
      push_cast; linarith
    obtain ⟨ha0, ha1⟩ := int_sqrt_two_add_sqrt_three_eq_int hcomb
    fin_cases j
    · simp [hLi0, ha0]
    · simp [hLi1, ha1]
  have hT_unit : IsUnit ((intMatToReal T)ᵀ).det := by
    rw [Matrix.det_transpose, det_intMatToReal]
    exact isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hT)
  have hAt : Aᵀ = 0 := by
    calc Aᵀ = 1 * Aᵀ := (Matrix.one_mul _).symm
      _ = (((intMatToReal T)ᵀ)⁻¹ * (intMatToReal T)ᵀ) * Aᵀ := by
        rw [Matrix.nonsing_inv_mul _ hT_unit]
      _ = ((intMatToReal T)ᵀ)⁻¹ * L := by rw [Matrix.mul_assoc]
      _ = 0 := by rw [hL0, Matrix.mul_zero]
  exact hA (by rw [← Matrix.transpose_transpose A, hAt, Matrix.transpose_zero])

/-- No linear vector potential `(A, T)` with nonzero magnetic flux `A 1 0 - A 0 1 ≠ 0`
(including singular gauges) satisfies linear commensurability on `incommensurateCrystal`
(`main.tex:70, 110, 256`). -/
theorem incommensurateCrystal_no_nonzero_flux_linear_gauge (A : Matrix (Fin 2) (Fin 2) ℝ)
    (T : Matrix (Fin 2) (Fin 2) ℤ) (hΦ : A 1 0 - A 0 1 ≠ 0) (hT : T.det ≠ 0) :
    ¬ (∀ R ∈ incommensurateCrystal.hopSet, ∀ i : Fin 2,
        ∃ z : ℤ, (((intMatToReal T)ᵀ * Aᵀ) *ᵥ R) i = z) :=
  incommensurateCrystal_no_nonzero_linear_gauge A T (fun hA ↦ hΦ (by simp [hA])) hT

/-- No singular Landau gauge `(!![0, 0; Φ, 0], T)` with `Φ ≠ 0` satisfies linear
commensurability on `incommensurateCrystal` (`main.tex:70, 256`). -/
theorem incommensurateCrystal_no_landau_gauge (Φ : ℝ) (hΦ : Φ ≠ 0)
    (T : Matrix (Fin 2) (Fin 2) ℤ) (hT : T.det ≠ 0) :
    ¬ (∀ R ∈ incommensurateCrystal.hopSet, ∀ i : Fin 2,
        ∃ z : ℤ,
          (((intMatToReal T)ᵀ * (!![0, 0; Φ, 0] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ) *ᵥ R) i = z) :=
  incommensurateCrystal_no_nonzero_flux_linear_gauge !![0, 0; Φ, 0] T (by simpa using hΦ) hT

/-- No invertible linear vector potential `(A, T)` satisfies linear commensurability on
`incommensurateCrystal` (`main.tex:70, 110, 256`). -/
theorem incommensurateCrystal_no_invertible_linear_gauge (A : Matrix (Fin 2) (Fin 2) ℝ)
    (T : Matrix (Fin 2) (Fin 2) ℤ) (hA : A.det ≠ 0) (hT : T.det ≠ 0) :
    ¬ (∀ R ∈ incommensurateCrystal.hopSet, ∀ i : Fin 2,
        ∃ z : ℤ, (((intMatToReal T)ᵀ * Aᵀ) *ᵥ R) i = z) :=
  incommensurateCrystal_no_nonzero_linear_gauge A T (fun h0 ↦ hA (by simp [h0])) hT

/-! ### Section 5: Commensurate Moiré Twisted Bilayer Graphene -/

/-- Commensurate twist angle `θ(t) = arccos((3t² - 1) / (3t² + 1))` (`main.tex:248`). -/
def tbgTheta (t : ℕ) : ℝ := Real.arccos ((3 * (t : ℝ) ^ 2 - 1) / (3 * (t : ℝ) ^ 2 + 1))
lemma tbgTheta_def (t : ℕ) :
    tbgTheta t = Real.arccos ((3 * (t : ℝ) ^ 2 - 1) / (3 * (t : ℝ) ^ 2 + 1)) := by rw [tbgTheta]

private lemma tbg_denom_pos (t : ℕ) : (0 : ℝ) < 3 * (t : ℝ) ^ 2 + 1 := by positivity

private lemma tbg_arg_bounds (t : ℕ) :
    -1 ≤ (3 * (t : ℝ) ^ 2 - 1) / (3 * (t : ℝ) ^ 2 + 1) ∧
      (3 * (t : ℝ) ^ 2 - 1) / (3 * (t : ℝ) ^ 2 + 1) < 1 :=
  ⟨(le_div_iff₀ (tbg_denom_pos t)).mpr (by nlinarith [sq_nonneg (t : ℝ)]),
    (div_lt_iff₀ (tbg_denom_pos t)).mpr (by linarith)⟩

/-- `0 < tbgTheta t` for all `t : ℕ` (`main.tex:248`). -/
theorem tbgTheta_pos (t : ℕ) : 0 < tbgTheta t := by
  rw [tbgTheta_def, Real.arccos_pos]; exact (tbg_arg_bounds t).2

/-- For `1 ≤ t`, `tbgTheta t < π / 2` (`main.tex:248`). -/
theorem tbgTheta_lt_pi_div_two {t : ℕ} (ht : 1 ≤ t) : tbgTheta t < Real.pi / 2 := by
  rw [tbgTheta_def, Real.arccos_lt_pi_div_two]
  have htR : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  exact div_pos (by nlinarith) (tbg_denom_pos t)

/-- Exact cosine `cos(tbgTheta t) = (3t² - 1) / (3t² + 1)` (`main.tex:248`). -/
@[simp] theorem cos_tbgTheta (t : ℕ) :
    Real.cos (tbgTheta t) = (3 * (t : ℝ) ^ 2 - 1) / (3 * (t : ℝ) ^ 2 + 1) := by
  rw [tbgTheta_def]; exact Real.cos_arccos (tbg_arg_bounds t).1 (tbg_arg_bounds t).2.le

/-- Exact sine `sin(tbgTheta t) = 2 √3 t / (3t² + 1)` (`main.tex:248`). -/
theorem sin_tbgTheta (t : ℕ) :
    Real.sin (tbgTheta t) = 2 * Real.sqrt 3 * (t : ℝ) / (3 * (t : ℝ) ^ 2 + 1) := by
  rw [tbgTheta_def, Real.sin_arccos]
  have hd := tbg_denom_pos t
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hident : 1 - ((3 * (t : ℝ) ^ 2 - 1) / (3 * (t : ℝ) ^ 2 + 1)) ^ 2 =
      (2 * Real.sqrt 3 * (t : ℝ) / (3 * (t : ℝ) ^ 2 + 1)) ^ 2 := by
    field_simp [hd.ne']; nlinarith [hsq3]
  rw [hident, Real.sqrt_sq (by positivity)]

/-- At `t = 1`, `tbgTheta 1 = π / 3` (`cos(π / 3) = 1 / 2`, `main.tex:248`). -/
theorem tbgTheta_one : tbgTheta 1 = Real.pi / 3 := by
  rw [tbgTheta_def, show (3 * ((1 : ℕ) : ℝ) ^ 2 - 1) / (3 * ((1 : ℕ) : ℝ) ^ 2 + 1) =
    Real.cos (Real.pi / 3) by rw [Real.cos_pi_div_three]; norm_num]
  exact Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])

/-- Anti-clockwise 2D rotation matrix `R_φ = !![cos φ, -sin φ; sin φ, cos φ]` (`main.tex:252`). -/
def rot2D (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos φ, -Real.sin φ; Real.sin φ, Real.cos φ]
lemma rot2D_def (φ : ℝ) : rot2D φ = !![Real.cos φ, -Real.sin φ; Real.sin φ, Real.cos φ] := by
  rw [rot2D]

/-- Every 2D rotation matrix `rot2D φ` has determinant `1`. -/
@[simp] theorem det_rot2D (φ : ℝ) : (rot2D φ).det = 1 := by
  rw [rot2D_def, Matrix.det_fin_two]; simpa [sq, sub_neg_eq_add] using Real.cos_sq_add_sin_sq φ

/-- Commensurate moiré superlattice matching identity (`main.tex:250`):
`E₁ * !![-1 - t, -2t; 2t, -1 + t] = E₁' * !![1 - t, -2t; 2t, 1 + t]`. -/
theorem tbg_moire_superlattice_eq (e₁ : Fin 2 → ℝ) (t : ℕ) :
    let e₂ := rot2D (Real.pi / 3) *ᵥ e₁
    let E₁ : Matrix (Fin 2) (Fin 2) ℝ := (Matrix.of ![e₁, e₂])ᵀ
    let E₁' : Matrix (Fin 2) (Fin 2) ℝ := rot2D (tbgTheta t) * E₁
    E₁ * !![-1 - (t : ℝ), -2 * (t : ℝ); 2 * (t : ℝ), -1 + (t : ℝ)] =
      E₁' * !![1 - (t : ℝ), -2 * (t : ℝ); 2 * (t : ℝ), 1 + (t : ℝ)] := by
  intro e₂ E₁ E₁'
  have hd : (3 * (t : ℝ) ^ 2 + 1) ≠ 0 := (tbg_denom_pos t).ne'
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [E₁', E₁, e₂, rot2D_def, cos_tbgTheta, sin_tbgTheta, Real.cos_pi_div_three,
      Real.sin_pi_div_three, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    field_simp [hd] <;> ring_nf <;> rw [hsq3] <;> ring

/-- Determinant of the moiré superlattice primitive matrix (`main.tex:250`). -/
theorem det_tbg_moire_superlattice (E₁ : Matrix (Fin 2) (Fin 2) ℝ) (t : ℕ) :
    (E₁ * !![-1 - (t : ℝ), -2 * (t : ℝ); 2 * (t : ℝ), -1 + (t : ℝ)]).det =
      (3 * (t : ℝ) ^ 2 + 1) * E₁.det := by
  have hM : (!![-1 - (t : ℝ), -2 * (t : ℝ); 2 * (t : ℝ), -1 + (t : ℝ)] :
      Matrix (Fin 2) (Fin 2) ℝ).det = 3 * (t : ℝ) ^ 2 + 1 := by
    rw [Matrix.det_fin_two]; simp; ring
  rw [Matrix.det_mul, hM, mul_comm]

/-- Positivity of the moiré superlattice determinant when `0 < E₁.det` (`main.tex:78, 250`). -/
theorem det_tbg_moire_superlattice_pos {E₁ : Matrix (Fin 2) (Fin 2) ℝ} (hE₁ : 0 < E₁.det)
    (t : ℕ) : 0 < (E₁ * !![-1 - (t : ℝ), -2 * (t : ℝ); 2 * (t : ℝ), -1 + (t : ℝ)]).det := by
  rw [det_tbg_moire_superlattice]; exact mul_pos (tbg_denom_pos t) hE₁

/-- Atom count `N_atom = 3t² + 1` per unit cell of commensurate moiré-TBG (`main.tex:248`). -/
def tbgAtomCount (t : ℕ) : ℕ := 3 * t ^ 2 + 1
lemma tbgAtomCount_def (t : ℕ) : tbgAtomCount t = 3 * t ^ 2 + 1 := by rw [tbgAtomCount]

/-- When `t` is odd, `3t² + 1` is even (`main.tex:156, 254`). -/
theorem two_dvd_tbgAtomCount {t : ℕ} (ht : Odd t) : 2 ∣ tbgAtomCount t := by
  rcases ht with ⟨k, rfl⟩; rw [tbgAtomCount_def]; exact ⟨6 * k ^ 2 + 6 * k + 2, by ring⟩

/-- Integer parameter `α_TBG(t) = (3t² + 1) / 2` of commensurate moiré-TBG (`main.tex:156, 254`). -/
def tbgAlpha (t : ℕ) : ℕ := (3 * t ^ 2 + 1) / 2
lemma tbgAlpha_def (t : ℕ) : tbgAlpha t = (3 * t ^ 2 + 1) / 2 := by rw [tbgAlpha]

/-- For odd `t`, `2 * tbgAlpha t = 3 * t ^ 2 + 1` and `0 < tbgAlpha t` (`main.tex:156, 254`). -/
theorem two_mul_tbgAlpha_of_odd {t : ℕ} (ht : Odd t) :
    2 * tbgAlpha t = 3 * t ^ 2 + 1 ∧ 0 < tbgAlpha t := by
  rcases ht with ⟨k, rfl⟩
  rw [tbgAlpha_def, show (3 * (2 * k + 1) ^ 2 + 1) / 2 = 6 * k ^ 2 + 6 * k + 2 by
    rw [show 3 * (2 * k + 1) ^ 2 + 1 = 2 * (6 * k ^ 2 + 6 * k + 2) by ring,
      Nat.mul_div_right _ (by norm_num)]]
  exact ⟨by ring, by positivity⟩

/-- Rational spanning matrix `D` of commensurate moiré-TBG (`main.tex:248`). -/
def tbgMatrixD (t : ℕ) : Matrix (Fin 2) (Fin 2) ℚ :=
  (2 / (3 * (3 * (t : ℚ) ^ 2 + 1))) • !![1, 0; 1, 3]
lemma tbgMatrixD_def (t : ℕ) :
    tbgMatrixD t = (2 / (3 * (3 * (t : ℚ) ^ 2 + 1))) • !![1, 0; 1, 3] := by rw [tbgMatrixD]

/-- For odd `t`, `(tbgMatrixD t).ratGcd = 1 / (3 * tbgAlpha t)` and
`(tbgMatrixD t).primPart = !![1, 0; 1, 3]` (`main.tex:156, 248`). -/
theorem ratGcd_and_primPart_tbgMatrixD {t : ℕ} (ht : Odd t) :
    (tbgMatrixD t).ratGcd = 1 / (3 * (tbgAlpha t : ℚ)) ∧
      (tbgMatrixD t).primPart = !![1, 0; 1, 3] := by
  obtain ⟨h2, hα_pos⟩ := two_mul_tbgAlpha_of_odd ht
  let M : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 1, 3]
  have hM_gcd : M.intGcd = 1 :=
    Nat.dvd_one.mp (Int.natCast_dvd.mp (by simpa [M] using (Matrix.intGcd_dvd (M := M) 0 0)))
  have hr_eq : (2 / (3 * (3 * (t : ℚ) ^ 2 + 1))) = 1 / (3 * (tbgAlpha t : ℚ)) := by
    have h2Q : (3 * (t : ℚ) ^ 2 + 1) = 2 * (tbgAlpha t : ℚ) := by exact_mod_cast h2.symm
    have hα_ne : (tbgAlpha t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hα_pos.ne'
    rw [h2Q]; field_simp [hα_ne]
  have hcast : (!![1, 0; 1, 3] : Matrix (Fin 2) (Fin 2) ℚ) = M.map (Int.cast : ℤ → ℚ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  have hr_pos : (0 : ℚ) < 1 / (3 * (tbgAlpha t : ℚ)) := by positivity
  rw [tbgMatrixD_def, hr_eq, hcast]
  exact ⟨Matrix.ratGcd_smul_prim_intMatrix hM_gcd hr_pos,
    Matrix.primPart_smul_prim_intMatrix hM_gcd hr_pos⟩

/-! ### Table 2: Exact Tight-Binding Hamiltonian Sizes for Moiré-TBG -/

/-- Exact Hamiltonian dimension `(3t² + 1) q_Φ` in the optimal nonlinear gauge (`main.tex:274`). -/
def tbgNonlinearSize (t : ℕ) (Φ : ℚ) : ℕ := tbgAtomCount t * Φ.den
lemma tbgNonlinearSize_def (t : ℕ) (Φ : ℚ) : tbgNonlinearSize t Φ = tbgAtomCount t * Φ.den := by
  rw [tbgNonlinearSize]

/-- Optimal linear gauge Hamiltonian size `N_atom * q_{Φ / α}` (`main.tex:129, 274`). -/
def tbgLinearSize (t : ℕ) (Φ : ℚ) : ℕ := tbgAtomCount t * (Φ / (tbgAlpha t : ℚ)).den
lemma tbgLinearSize_def (t : ℕ) (Φ : ℚ) :
    tbgLinearSize t Φ = tbgAtomCount t * (Φ / (tbgAlpha t : ℚ)).den := by rw [tbgLinearSize]

/-- Landau-like gauge Hamiltonian size `N_atom * q_{Φ / (3 α)}` (`main.tex:172, 274`). -/
def tbgLandauSize (t : ℕ) (Φ : ℚ) : ℕ := tbgAtomCount t * (Φ / (3 * (tbgAlpha t : ℚ))).den
lemma tbgLandauSize_def (t : ℕ) (Φ : ℚ) :
    tbgLandauSize t Φ = tbgAtomCount t * (Φ / (3 * (tbgAlpha t : ℚ))).den := by rw [tbgLandauSize]

private lemma rat_div_nat_den_eq (Φ : ℚ) {m : ℕ} (hm : 0 < m) :
    (Φ / (m : ℚ)).den = (m / Nat.gcd Φ.num.natAbs m) * Φ.den := by
  by_cases hΦ : Φ = 0
  · subst hΦ; simp [Nat.div_self hm]
  · let g : ℕ := Nat.gcd Φ.num.natAbs m
    have hg_pos : 0 < g := Nat.pos_of_ne_zero fun h ↦ hm.ne' (Nat.gcd_eq_zero_iff.mp h).2
    let m' : ℕ := m / g
    have hm_eq : m = g * m' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
    have hm'_pos : 0 < m' :=
      Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hm_eq; exact hm.ne' hm_eq
    obtain ⟨p', hp'⟩ : (g : ℤ) ∣ Φ.num := Int.natCast_dvd.mpr (Nat.gcd_dvd_left Φ.num.natAbs m)
    have hp'_abs : Φ.num.natAbs = g * p'.natAbs := by rw [hp', Int.natAbs_mul, Int.natAbs_natCast]
    have hcop_pm' : Nat.Coprime p'.natAbs m' :=
      Nat.mul_left_cancel hg_pos (by rw [← Nat.gcd_mul_left, ← hp'_abs, ← hm_eq, mul_one])
    have hcop_p'q : Nat.Coprime p'.natAbs Φ.den :=
      Φ.reduced.coprime_dvd_left ⟨g, by rw [hp'_abs, mul_comm]⟩
    let d : ℤ := (m' * Φ.den : ℕ)
    have hd_pos : 0 < d := Int.natCast_pos.mpr (Nat.mul_pos hm'_pos Φ.pos)
    have hcop_den : Nat.Coprime p'.natAbs d.natAbs := by
      rw [Int.natAbs_natCast]; exact hcop_pm'.mul_right hcop_p'q
    have hq_eq : Φ / (m : ℚ) = (p' : ℚ) / (d : ℚ) := by
      have hgQ : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
      have hm'Q : (m' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm'_pos.ne'
      have hqQ : (Φ.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Φ.den_nz
      conv_lhs => rw [← Rat.num_div_den Φ, hp', hm_eq]
      dsimp only [d]; push_cast; field_simp [hgQ, hm'Q, hqQ]
    rw [hq_eq]
    exact Int.ofNat_inj.mp (Rat.den_div_eq_of_coprime hd_pos hcop_den)

private lemma coprime_three_tbgAlpha {t : ℕ} (ht : Odd t) : Nat.Coprime 3 (tbgAlpha t) := by
  obtain ⟨h2, _⟩ := two_mul_tbgAlpha_of_odd ht
  refine (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr fun ⟨u, hu⟩ ↦ ?_
  have hmod : (2 * (3 * u)) % 3 = (3 * t ^ 2 + 1) % 3 := by rw [← hu, h2]
  omega

private lemma int_ediv_two_eq_tbgAlpha {t : ℕ} (ht : Odd t) :
    (3 * (t : ℤ) ^ 2 + 1) / 2 = (tbgAlpha t : ℤ) := by
  obtain ⟨h2, _⟩ := two_mul_tbgAlpha_of_odd ht
  have h2Z : 3 * (t : ℤ) ^ 2 + 1 = 2 * (tbgAlpha t : ℤ) := by exact_mod_cast h2.symm
  rw [h2Z, Int.mul_ediv_cancel_left _ (by norm_num)]

private lemma sq_tbgAtomCount_div_two_mul {t g : ℕ} (ht : Odd t) (hg_dvd : g ∣ tbgAlpha t) :
    2 * g ∣ (3 * t ^ 2 + 1) ^ 2 ∧
      (3 * t ^ 2 + 1) ^ 2 / (2 * g) = (3 * t ^ 2 + 1) * (tbgAlpha t / g) ∧
      3 * (3 * t ^ 2 + 1) ^ 2 / (2 * g) = 3 * ((3 * t ^ 2 + 1) * (tbgAlpha t / g)) := by
  obtain ⟨h2, hα_pos⟩ := two_mul_tbgAlpha_of_odd ht
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_dvd hα_pos
  obtain ⟨k, hk⟩ := hg_dvd
  have hsq : (3 * t ^ 2 + 1) ^ 2 = (2 * g) * ((3 * t ^ 2 + 1) * k) := by
    calc (3 * t ^ 2 + 1) ^ 2 = (3 * t ^ 2 + 1) * (2 * tbgAlpha t) := by rw [h2]; ring
      _ = (3 * t ^ 2 + 1) * (2 * (g * k)) := by rw [← hk]
      _ = (2 * g) * ((3 * t ^ 2 + 1) * k) := by ring
  have hdiv : tbgAlpha t / g = k := by rw [hk, Nat.mul_div_right k hg_pos]
  refine ⟨⟨(3 * t ^ 2 + 1) * k, hsq⟩, ?_, ?_⟩
  · rw [hsq, hdiv, Nat.mul_div_right _ (by positivity)]
  · rw [show 3 * (3 * t ^ 2 + 1) ^ 2 = (2 * g) * (3 * ((3 * t ^ 2 + 1) * k)) by rw [hsq]; ring,
      hdiv, Nat.mul_div_right _ (by positivity)]

/-- Table 2 exact Hamiltonian sizes for odd `t` when `¬ (3 : ℤ) ∣ Φ.num` (`main.tex:274`). -/
theorem tbg_table2_sizes_of_not_three_dvd {t : ℕ} (ht : Odd t) (Φ : ℚ)
    (h3 : ¬ (3 : ℤ) ∣ Φ.num) :
    let g₁ : ℕ := Int.gcd Φ.num ((3 * (t : ℤ) ^ 2 + 1) / 2)
    2 * g₁ ∣ (3 * t ^ 2 + 1) ^ 2 ∧
      tbgNonlinearSize t Φ = (3 * t ^ 2 + 1) * Φ.den ∧
      tbgLinearSize t Φ = ((3 * t ^ 2 + 1) ^ 2 / (2 * g₁)) * Φ.den ∧
      tbgLandauSize t Φ = (3 * (3 * t ^ 2 + 1) ^ 2 / (2 * g₁)) * Φ.den ∧
      tbgLandauSize t Φ = 3 * tbgLinearSize t Φ := by
  intro g₁
  obtain ⟨_, hα_pos⟩ := two_mul_tbgAlpha_of_odd ht
  have hg₁_eq : g₁ = Nat.gcd Φ.num.natAbs (tbgAlpha t) := by
    dsimp [g₁]; rw [int_ediv_two_eq_tbgAlpha ht, Int.gcd, Int.natAbs_natCast]
  have hg₁_dvd : g₁ ∣ tbgAlpha t := by rw [hg₁_eq]; exact Nat.gcd_dvd_right _ _
  obtain ⟨hdvd_sq, hdiv_sq, hdiv_sq3⟩ := sq_tbgAtomCount_div_two_mul ht hg₁_dvd
  have hlin : tbgLinearSize t Φ = (3 * t ^ 2 + 1) * (tbgAlpha t / g₁) * Φ.den := by
    rw [tbgLinearSize_def, tbgAtomCount_def, rat_div_nat_den_eq Φ hα_pos, ← hg₁_eq, mul_assoc]
  have hcop3p : Nat.Coprime 3 Φ.num.natAbs :=
    (Nat.Prime.coprime_iff_not_dvd (p := 3) (by decide)).mpr fun hp3 ↦ h3 (Int.natCast_dvd.mpr hp3)
  have hg_landau : Nat.gcd Φ.num.natAbs (3 * tbgAlpha t) = g₁ := by
    rw [Nat.gcd_comm, hcop3p.gcd_mul_left_cancel (tbgAlpha t), Nat.gcd_comm, ← hg₁_eq]
  have hlandau : tbgLandauSize t Φ = 3 * ((3 * t ^ 2 + 1) * (tbgAlpha t / g₁)) * Φ.den := by
    rw [tbgLandauSize_def, tbgAtomCount_def,
      show (3 * (tbgAlpha t : ℚ)) = ((3 * tbgAlpha t : ℕ) : ℚ) by push_cast; rfl,
      rat_div_nat_den_eq Φ (by positivity), hg_landau, Nat.mul_div_assoc 3 hg₁_dvd]; ring
  exact ⟨hdvd_sq, by rw [tbgNonlinearSize_def, tbgAtomCount_def],
    by rw [hlin, hdiv_sq], by rw [hlandau, hdiv_sq3], by rw [hlandau, hlin]; ring⟩

/-- Table 2 exact Hamiltonian sizes for odd `t` when `(3 : ℤ) ∣ Φ.num` (`main.tex:276`). -/
theorem tbg_table2_sizes_of_three_dvd {t : ℕ} (ht : Odd t) (Φ : ℚ) (h3 : (3 : ℤ) ∣ Φ.num) :
    let g₂ : ℕ := Int.gcd (Φ.num / 3) ((3 * (t : ℤ) ^ 2 + 1) / 2)
    2 * g₂ ∣ (3 * t ^ 2 + 1) ^ 2 ∧
      tbgNonlinearSize t Φ = (3 * t ^ 2 + 1) * Φ.den ∧
      tbgLinearSize t Φ = ((3 * t ^ 2 + 1) ^ 2 / (2 * g₂)) * Φ.den ∧
      tbgLandauSize t Φ = ((3 * t ^ 2 + 1) ^ 2 / (2 * g₂)) * Φ.den := by
  intro g₂
  obtain ⟨_, hα_pos⟩ := two_mul_tbgAlpha_of_odd ht
  obtain ⟨p', hp'⟩ := h3
  have hp'_div : Φ.num / 3 = p' := by rw [hp', Int.mul_ediv_cancel_left _ (by norm_num)]
  have hg₂_eq : g₂ = Nat.gcd p'.natAbs (tbgAlpha t) := by
    dsimp [g₂]; rw [hp'_div, int_ediv_two_eq_tbgAlpha ht, Int.gcd, Int.natAbs_natCast]
  have hg₂_dvd : g₂ ∣ tbgAlpha t := by rw [hg₂_eq]; exact Nat.gcd_dvd_right _ _
  obtain ⟨hdvd_sq, hdiv_sq, _⟩ := sq_tbgAtomCount_div_two_mul ht hg₂_dvd
  have hcop3α : Nat.Coprime 3 (tbgAlpha t) := coprime_three_tbgAlpha ht
  have hp_abs : Φ.num.natAbs = 3 * p'.natAbs := by rw [hp', Int.natAbs_mul]; rfl
  have hg_lin : Nat.gcd Φ.num.natAbs (tbgAlpha t) = g₂ := by
    rw [hp_abs, hcop3α.gcd_mul_left_cancel p'.natAbs, ← hg₂_eq]
  have hg_landau : Nat.gcd Φ.num.natAbs (3 * tbgAlpha t) = 3 * g₂ := by
    rw [hp_abs, Nat.gcd_mul_left, ← hg₂_eq]
  have hlin : tbgLinearSize t Φ = (3 * t ^ 2 + 1) * (tbgAlpha t / g₂) * Φ.den := by
    rw [tbgLinearSize_def, tbgAtomCount_def, rat_div_nat_den_eq Φ hα_pos, hg_lin, mul_assoc]
  have hlandau : tbgLandauSize t Φ = (3 * t ^ 2 + 1) * (tbgAlpha t / g₂) * Φ.den := by
    rw [tbgLandauSize_def, tbgAtomCount_def,
      show (3 * (tbgAlpha t : ℚ)) = ((3 * tbgAlpha t : ℕ) : ℚ) by push_cast; rfl,
      rat_div_nat_den_eq Φ (by positivity), hg_landau,
      Nat.mul_div_mul_left (tbgAlpha t) g₂ (by norm_num), mul_assoc]
  exact ⟨hdvd_sq, by rw [tbgNonlinearSize_def, tbgAtomCount_def],
    by rw [hlin, hdiv_sq], by rw [hlandau, hdiv_sq]⟩

/-- Concrete Figure 3 (`main.tex:283–287`) benchmark at `t = 1` (`θ = π / 3`) and `Φ = 5 / 7`. -/
theorem tbg_fig3_benchmark_t_one :
    tbgNonlinearSize 1 (5 / 7 : ℚ) = 28 ∧
      tbgLinearSize 1 (5 / 7 : ℚ) = 56 ∧ tbgLandauSize 1 (5 / 7 : ℚ) = 168 := by
  have hnum : (5 / 7 : ℚ).num = 5 := by norm_num
  have hden : (5 / 7 : ℚ).den = 7 := by norm_num
  have h3 : ¬ (3 : ℤ) ∣ (5 / 7 : ℚ).num := by rw [hnum]; decide
  obtain ⟨_, hnon, hlin, hlan, _⟩ :=
    tbg_table2_sizes_of_not_three_dvd (t := 1) ⟨0, rfl⟩ (5 / 7 : ℚ) h3
  exact ⟨by rw [hnon, hden]; decide, by rw [hlin, hnum, hden]; decide,
    by rw [hlan, hnum, hden]; decide⟩

/-- Concrete Figure 3 (`main.tex:254, 283–287`) benchmark near magic angle at `t = 31`
(`tbgAtomCount 31 = 2884`, `Φ = 5 / 7`, `g₁ = 1`): `20188` vs `29111096` vs `87333288`. -/
theorem tbg_fig3_benchmark_magic_angle_t31 :
    tbgAtomCount 31 = 2884 ∧
      Int.gcd ((5 / 7 : ℚ).num) ((3 * (31 : ℤ) ^ 2 + 1) / 2) = 1 ∧
      tbgNonlinearSize 31 (5 / 7 : ℚ) = 20188 ∧
      tbgLinearSize 31 (5 / 7 : ℚ) = 29111096 ∧
      tbgLandauSize 31 (5 / 7 : ℚ) = 87333288 := by
  have hnum : (5 / 7 : ℚ).num = 5 := by norm_num
  have hden : (5 / 7 : ℚ).den = 7 := by norm_num
  have h3 : ¬ (3 : ℤ) ∣ (5 / 7 : ℚ).num := by rw [hnum]; decide
  obtain ⟨_, hnon, hlin, hlan, _⟩ :=
    tbg_table2_sizes_of_not_three_dvd (t := 31) ⟨15, by decide⟩ (5 / 7 : ℚ) h3
  exact ⟨by rw [tbgAtomCount_def]; decide, by rw [hnum]; decide, by rw [hnon, hden]; decide,
    by rw [hlin, hnum, hden]; decide, by rw [hlan, hnum, hden]; decide⟩

/-! ### Small-Angle Asymptotics as `t = 2k + 1 → ∞` (`θ → 0⁺`) -/

private lemma tendsto_inv_odd_denom_zero :
    Filter.Tendsto (fun k : ℕ ↦ (3 * ((2 * k + 1 : ℕ) : ℝ) ^ 2 + 1)⁻¹)
      Filter.atTop (nhds 0) := by
  refine tendsto_inv_atTop_zero.comp
    (Filter.tendsto_atTop_mono (f := fun k : ℕ ↦ (k : ℝ)) (fun k ↦ ?_) tendsto_natCast_atTop_atTop)
  push_cast; nlinarith

/-- As `k → ∞` through odd integers `t = 2k + 1`, `tbgTheta (2k + 1) → 0` (`main.tex:254`). -/
theorem tendsto_tbgTheta_odd :
    Filter.Tendsto (fun k : ℕ ↦ tbgTheta (2 * k + 1)) Filter.atTop (nhds 0) := by
  have harg : Filter.Tendsto
      (fun k : ℕ ↦ (3 * ((2 * k + 1 : ℕ) : ℝ) ^ 2 - 1) / (3 * ((2 * k + 1 : ℕ) : ℝ) ^ 2 + 1))
      Filter.atTop (nhds 1) := by
    rw [show (fun k : ℕ ↦
        (3 * ((2 * k + 1 : ℕ) : ℝ) ^ 2 - 1) / (3 * ((2 * k + 1 : ℕ) : ℝ) ^ 2 + 1)) =
      fun k : ℕ ↦ 1 - 2 * (3 * ((2 * k + 1 : ℕ) : ℝ) ^ 2 + 1)⁻¹ by
      ext k; field_simp [(tbg_denom_pos (2 * k + 1)).ne']; ring]
    simpa using tendsto_const_nhds.sub (tendsto_inv_odd_denom_zero.const_mul 2)
  have h := harg.arccos; rw [Real.arccos_one] at h; simpa [tbgTheta_def] using h

private lemma tendsto_atomCount_mul_tbgTheta_sq :
    Filter.Tendsto (fun k : ℕ ↦ (tbgAtomCount (2 * k + 1) : ℝ) * (tbgTheta (2 * k + 1)) ^ 2)
      Filter.atTop (nhds 4) := by
  have hθ_nhdsNE : Filter.Tendsto (fun k : ℕ ↦ tbgTheta (2 * k + 1)) Filter.atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_tbgTheta_odd
      (Filter.Eventually.of_forall fun k ↦ (tbgTheta_pos (2 * k + 1)).ne')
  have hsin_sq : Filter.Tendsto
      (fun k : ℕ ↦ (Real.sin (tbgTheta (2 * k + 1)) / tbgTheta (2 * k + 1)) ^ 2)
      Filter.atTop (nhds 1) := by
    simpa using (Real.tendsto_sin_div_nhdsNE_zero.comp hθ_nhdsNE).pow 2
  have hnum : Filter.Tendsto
      (fun k : ℕ ↦ (tbgAtomCount (2 * k + 1) : ℝ) * (Real.sin (tbgTheta (2 * k + 1))) ^ 2)
      Filter.atTop (nhds 4) := by
    rw [show (fun k : ℕ ↦
        (tbgAtomCount (2 * k + 1) : ℝ) * (Real.sin (tbgTheta (2 * k + 1))) ^ 2) =
      fun k : ℕ ↦ 4 - 4 * (3 * ((2 * k + 1 : ℕ) : ℝ) ^ 2 + 1)⁻¹ by
      ext k; rw [tbgAtomCount_def, sin_tbgTheta]; push_cast
      have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      field_simp [(tbg_denom_pos (2 * k + 1)).ne']; nlinarith [hsq3]]
    simpa using tendsto_const_nhds.sub (tendsto_inv_odd_denom_zero.const_mul 4)
  have hquot := hnum.div hsin_sq one_ne_zero; rw [div_one] at hquot
  refine hquot.congr fun k ↦ ?_
  dsimp only [Pi.div_apply]
  have hθ_ne : tbgTheta (2 * k + 1) ≠ 0 := (tbgTheta_pos (2 * k + 1)).ne'
  have hsin_ne : Real.sin (tbgTheta (2 * k + 1)) ≠ 0 := by
    rw [sin_tbgTheta]; have hd := tbg_denom_pos (2 * k + 1); positivity
  field_simp [hθ_ne, hsin_ne]

/-- Small-angle `1 / θ²` asymptotic law for the nonlinear gauge size (`main.tex:274`). -/
theorem tendsto_tbgNonlinearSize_mul_theta_sq (Φ : ℚ) :
    Filter.Tendsto
      (fun k : ℕ ↦ ((tbgAtomCount (2 * k + 1) * Φ.den : ℕ) : ℝ) * (tbgTheta (2 * k + 1)) ^ 2)
      Filter.atTop (nhds (4 * (Φ.den : ℝ))) := by
  have h := tendsto_atomCount_mul_tbgTheta_sq.const_mul (Φ.den : ℝ)
  rw [mul_comm (Φ.den : ℝ) 4] at h; exact h.congr fun k ↦ by push_cast; ring

/-- Small-angle `1 / θ⁴` law `8 q_Φ / (g θ⁴)` in optimal linear gauge (`main.tex:274–276`). -/
theorem tendsto_tbgLinear_formula_mul_theta_pow_four (Φ : ℚ) {g : ℝ} (hg : 0 < g) :
    Filter.Tendsto
      (fun k : ℕ ↦
        (((3 * (2 * (k : ℝ) + 1) ^ 2 + 1) ^ 2 / (2 * g)) * (Φ.den : ℝ)) *
          (tbgTheta (2 * k + 1)) ^ 4)
      Filter.atTop (nhds ((8 / g) * (Φ.den : ℝ))) := by
  have hscale :=
    ((tendsto_atomCount_mul_tbgTheta_sq.pow 2).div_const (2 * g)).mul_const (Φ.den : ℝ)
  rw [show ((4 : ℝ) ^ 2 / (2 * g)) * (Φ.den : ℝ) = (8 / g) * (Φ.den : ℝ) by
    field_simp [hg.ne']; ring] at hscale
  exact hscale.congr fun k ↦ by rw [tbgAtomCount_def]; push_cast; field_simp [hg.ne']

/-- Small-angle `1 / θ⁴` law `24 q_Φ / (g θ⁴)` in Landau-like gauge (`main.tex:274`). -/
theorem tendsto_tbgLandau_formula_mul_theta_pow_four (Φ : ℚ) {g : ℝ} (hg : 0 < g) :
    Filter.Tendsto
      (fun k : ℕ ↦
        ((3 * (3 * (2 * (k : ℝ) + 1) ^ 2 + 1) ^ 2 / (2 * g)) * (Φ.den : ℝ)) *
          (tbgTheta (2 * k + 1)) ^ 4)
      Filter.atTop (nhds ((24 / g) * (Φ.den : ℝ))) := by
  have h := (tendsto_tbgLinear_formula_mul_theta_pow_four Φ hg).const_mul 3
  rw [show 3 * ((8 / g) * (Φ.den : ℝ)) = (24 / g) * (Φ.den : ℝ) by ring] at h
  exact h.congr fun k ↦ by ring

end Papers.arxiv_2410_11909
