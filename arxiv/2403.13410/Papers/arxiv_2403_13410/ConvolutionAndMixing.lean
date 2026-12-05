module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duc Trong Dang, Van Ha Hoang, Phuc Hung
   Thai, "Nonparametric density estimation for stationary processes under multiplicative
   measurement errors", arXiv:2403.13410, https://arxiv.org/abs/2403.13410. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MellinTransform.Plancherel
public import PaperLib.Probability.Ergodic.StationaryProcess
public import PaperLib.Statistics.TimeSeries.Mixing
public import PaperLib.Statistics.TimeSeries.MixingCovariance
public import PaperLib.Statistics.TimeSeries.MixingMoments
public import Papers.arxiv_2403_13410.Defs

import PaperLib.Analysis.Fourier.PaleyWienerHankel.BoundedSymbol
import PaperLib.Analysis.MellinTransform.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.MellinInversion
import Mathlib.MeasureTheory.PiSystem
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Multiplicative Convolution, Mellin Inversion, Product Mixing, and Fourier Plancherel Utilities

This module collects the shared analytic and probabilistic foundations used across the bias,
deconvolution-kernel, variance, almost sure consistency, and asymptotic normality modules:

1. Multiplicative convolution identity $\mathcal{M}_1[f * g](p) = \mathcal{M}_1[f](p) \cdot
   \mathcal{M}_1[g](p)$, density normalization $\int_0^\infty (f * g)(y)\,dy = 1$, and
   Mellin $c = 1$ inversion (`eq:11`–`eq:22`).
2. Stationarity and subadditivity of one-sided $\alpha$-mixing coefficients for independent product
   processes $Y_j = X_j U_j$: $\alpha_Y(k) \le \alpha_X(k) + \alpha_U(k)$ (Section 5.1).
3. Shared integrability, Fourier inversion, and $L^2$ Plancherel identities for `AssumptionA`
   kernels and `AssumptionB1` error densities.

## Main declarations

- `Papers.«arxiv-2403.13410».mellinOne_multConv`,
  `Papers.«arxiv-2403.13410».integral_multConv_eq_one`,
  `Papers.«arxiv-2403.13410».mellinOne_inversion_ae_eq`,
  `Papers.«arxiv-2403.13410».mellinOne_inversion_eq`: Mellin convolution, normalization, and
  $c = 1$ inversion (`eq:11`–`eq:22`).
- `Papers.«arxiv-2403.13410».isStationaryProcess_mul_of_indepFun` and
  `Papers.«arxiv-2403.13410».natProcessAlphaMixing_mul_le`: stationarity and strong mixing bound
  for products of independent stationary processes (Section 5.1).
- `Papers.«arxiv-2403.13410».integrable_kernel_of_assumptionA`,
  `Papers.«arxiv-2403.13410».integrable_norm_kernelFourier_of_assumptionA`,
  `Papers.«arxiv-2403.13410».integrable_rpow_one_add_mul_norm_kernelFourier`,
  `Papers.«arxiv-2403.13410».integrable_rpow_two_mul_norm_sq_kernelFourier`,
  `Papers.«arxiv-2403.13410».inv_two_pi_mul_integral_exp_neg_eq_fourier`,
  `Papers.«arxiv-2403.13410».ae_eq_integral_exp_neg_mul_kernelFourier`, and
  `Papers.«arxiv-2403.13410».plancherel_inv_two_pi_integral_norm_sq`: shared Fourier/Plancherel
  identities.

## Source correspondence

- `main.tex` (`arXiv:2403.13410`): Sections 1–2 (`eq:11`–`eq:22`)
  and Section 5.1 (product process stationarity and strong mixing bound citing Bradley 2005).

## Formalization notes

- None.
-/

public section

namespace Papers.arxiv_2403_13410

open MeasureTheory Complex Filter ProbabilityTheory
open PaperLib PaperLib.ProbabilityTheory
open scoped Topology FourierTransform symmDiff

/-! ### 1. Multiplicative Convolution and Mellin `c = 1` Inversion (`eq:11`–`eq:22`) -/

lemma mellinConvergent_ofReal_one {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Ioi 0) volume) :
    MellinConvergent (fun x : ℝ ↦ (f x : ℂ)) 1 := by
  rw [MellinConvergent]
  exact IntegrableOn.congr_fun (Complex.ofRealCLM.integrable_comp hf)
    (fun x _ ↦ by simp) measurableSet_Ioi

private lemma multConv_ofReal_eq_mellinMulConv (f g : ℝ → ℝ) {y : ℝ} (hy : 0 < y) :
    (multConv f g y : ℂ) =
      mellinMulConv (fun x : ℝ ↦ (f x : ℂ)) (fun x : ℝ ↦ (g x : ℂ)) y := by
  rw [mellinMulConv_comm _ _ hy, mellinMulConv_eq_integral, multConv_apply,
    ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_inv]
  ring

/-- Multiplicative convolution theorem for `mellinOne`:
$\mathcal{M}_1[f * g](p) = \mathcal{M}_1[f](p) \cdot \mathcal{M}_1[g](p)$. -/
theorem mellinOne_multConv {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ioi 0) volume) (hg : IntegrableOn g (Set.Ioi 0) volume) (p : ℝ) :
    mellinOne (multConv f g) p = mellinOne f p * mellinOne g p := by
  have hf1 : MellinConvergent (fun x : ℝ ↦ (f x : ℂ)) (1 + (p : ℂ) * I) :=
    (mellinConvergent_add_mul_I_iff p).mpr (mellinConvergent_ofReal_one hf)
  have hg1 : MellinConvergent (fun x : ℝ ↦ (g x : ℂ)) (1 + (p : ℂ) * I) :=
    (mellinConvergent_add_mul_I_iff p).mpr (mellinConvergent_ofReal_one hg)
  have hcongr : mellin (fun y : ℝ ↦ (multConv f g y : ℂ)) (1 + (p : ℂ) * I) =
      mellin (mellinMulConv (fun x : ℝ ↦ (f x : ℂ)) (fun x : ℝ ↦ (g x : ℂ)))
        (1 + (p : ℂ) * I) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    dsimp only
    rw [multConv_ofReal_eq_mellinMulConv f g hy]
  simpa only [mellinOne_apply] using hcongr.trans (mellin_mellinMulConv hf1 hg1)

/-- Density normalization under multiplicative convolution: if $f$ and $g$ integrate to $1$ on
$(0, \infty)$, then $\int_0^\infty (f * g)(y)\,dy = 1$. -/
theorem integral_multConv_eq_one {f g : ℝ → ℝ}
    (hf_int : IntegrableOn f (Set.Ioi 0) volume) (hg_int : IntegrableOn g (Set.Ioi 0) volume)
    (hf_one : (∫ x in Set.Ioi (0 : ℝ), f x) = 1)
    (hg_one : (∫ x in Set.Ioi (0 : ℝ), g x) = 1) :
    (∫ y in Set.Ioi (0 : ℝ), multConv f g y) = 1 := by
  have h0 := mellinOne_multConv hf_int hg_int 0
  have heval : ∀ h : ℝ → ℝ, mellinOne h 0 = ((∫ y in Set.Ioi (0 : ℝ), h y : ℝ) : ℂ) := by
    intro h
    rw [mellinOne_eq_integral]
    have h1 : (∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (((0 : ℝ) : ℂ) * I) * (h x : ℂ)) =
        ∫ x in Set.Ioi (0 : ℝ), (h x : ℂ) :=
      setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by simp
    rw [h1, integral_complex_ofReal]
  rw [heval, heval, heval, hf_one, hg_one] at h0
  exact Complex.ofReal_injective (by simpa using h0)

private lemma mellinInv_one_mellin_eq_inv_two_pi (f : ℝ → ℝ) (x : ℝ) :
    mellinInv 1 (mellin (fun y : ℝ ↦ (f y : ℂ))) x =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ p : ℝ, (x : ℂ) ^ (-(1 : ℂ) - (p : ℂ) * I) * mellinOne f p := by
  rw [mellinInv]
  have hcast : ((1 / (2 * Real.pi) : ℝ) : ℂ) = (2 * Real.pi : ℂ)⁻¹ := by push_cast; ring
  rw [Complex.real_smul, hcast]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mellinOne_apply]
  congr 2; push_cast; ring

/-- Almost-everywhere Mellin $c = 1$ inversion formula (`eq:22`): if $f \in L^1(0, \infty)$ and
$\mathcal{M}_1[f] \in L^1(\mathbb{R})$, then for almost every $x > 0$,
$f(x) = \frac{1}{2\pi} \int_{-\infty}^{+\infty} x^{-1 - ip} \mathcal{M}_1[f](p)\,dp$. -/
theorem mellinOne_inversion_ae_eq {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Ioi 0) volume)
    (hmf : Integrable (mellinOne f) volume) :
    (fun x : ℝ ↦ (2 * Real.pi : ℂ)⁻¹ *
      ∫ p : ℝ, (x : ℂ) ^ (-(1 : ℂ) - (p : ℂ) * I) * mellinOne f p) =ᵐ[volume.restrict (Set.Ioi 0)]
      fun x : ℝ ↦ (f x : ℂ) := by
  have hvert : Complex.VerticalIntegrable (mellin (fun y : ℝ ↦ (f y : ℂ))) 1 := by
    change Integrable (fun p : ℝ ↦ mellin (fun y : ℝ ↦ (f y : ℂ)) (1 + (p : ℂ) * I)) volume
    simpa only [← mellinOne_apply] using hmf
  have hae := mellinInv_mellin_ae_eq (mellinConvergent_ofReal_one hf) hvert
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioi] with x hx_eq _hx_pos
  rw [← mellinInv_one_mellin_eq_inv_two_pi f x]
  exact hx_eq

/-- Pointwise Mellin $c = 1$ inversion formula (`eq:22`): if $f \in L^1(0, \infty)$,
$\mathcal{M}_1[f] \in L^1(\mathbb{R})$, and $f$ is continuous at $x > 0$, then
$f(x) = \frac{1}{2\pi} \int_{-\infty}^{+\infty} x^{-1 - ip} \mathcal{M}_1[f](p)\,dp$. -/
theorem mellinOne_inversion_eq {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Ioi 0) volume)
    (hmf : Integrable (mellinOne f) volume) {x : ℝ} (hx : 0 < x) (hfx : ContinuousAt f x) :
    (2 * Real.pi : ℂ)⁻¹ *
        ∫ p : ℝ, (x : ℂ) ^ (-(1 : ℂ) - (p : ℂ) * I) * mellinOne f p =
      (f x : ℂ) := by
  have hvert : VerticalIntegrable (mellin (fun y : ℝ ↦ (f y : ℂ))) 1 := by
    change Integrable (fun p : ℝ ↦ mellin (fun y : ℝ ↦ (f y : ℂ)) (1 + (p : ℂ) * I)) volume
    simpa only [← mellinOne_apply] using hmf
  rw [← mellinInv_one_mellin_eq_inv_two_pi f x]
  exact mellinInv_mellin_eq 1 (fun y : ℝ ↦ (f y : ℂ)) hx (mellinConvergent_ofReal_one hf) hvert
    (Complex.continuous_ofReal.continuousAt.comp hfx)

/-! ### 2. Product Process Stationarity and Strong Mixing Bound (Section 5.1) -/

/-- If $X$ and $U$ are independent strictly stationary measurable processes, then the product
process $Y_j = X_j U_j$ is strictly stationary. -/
theorem isStationaryProcess_mul_of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X U : ℕ → Ω → ℝ}
    (hX_meas : ∀ j : ℕ, Measurable (X j)) (hU_meas : ∀ j : ℕ, Measurable (U j))
    (hX_stat : IsStationaryProcess X P) (hU_stat : IsStationaryProcess U P)
    (hXU : IndepFun (fun ω j ↦ X j ω) (fun ω j ↦ U j ω) P) :
    IsStationaryProcess (fun j ω ↦ X j ω * U j ω) P := by
  let Y : ℕ → Ω → ℝ := fun j ω ↦ X j ω * U j ω
  have hY_meas : ∀ j, Measurable (Y j) := fun j ↦ (hX_meas j).mul (hU_meas j)
  rw [isStationaryProcess_iff_forall_map_processShift_eq fun j ↦ (hY_meas j).aemeasurable]
  intro m
  let sh : (ℕ → ℝ) → (ℕ → ℝ) := fun f j ↦ f (j + m)
  have hsh : Measurable sh := Measurable.of_eval fun j ↦ measurable_pi_apply (j + m)
  have hX_pm : Measurable (fun ω j ↦ X j ω) := Measurable.of_eval hX_meas
  have hU_pm : Measurable (fun ω j ↦ U j ω) := Measurable.of_eval hU_meas
  have hind_sh : IndepFun (fun ω j ↦ X (j + m) ω) (fun ω j ↦ U (j + m) ω) P :=
    hXU.comp hsh hsh
  let mulp : (ℕ → ℝ) × (ℕ → ℝ) → (ℕ → ℝ) := fun p j ↦ p.1 j * p.2 j
  have hmulp : Measurable mulp := Measurable.of_eval fun j ↦
    ((measurable_pi_apply j).comp measurable_fst).mul ((measurable_pi_apply j).comp measurable_snd)
  have hshX_eq : TauCeti.Probability.processShift X m = sh ∘ fun ω j ↦ X j ω := by
    ext ω j; simp [TauCeti.Probability.processShift_apply, sh, Nat.add_comm]
  have hshU_eq : TauCeti.Probability.processShift U m = sh ∘ fun ω j ↦ U j ω := by
    ext ω j; simp [TauCeti.Probability.processShift_apply, sh, Nat.add_comm]
  have hshY_eq : TauCeti.Probability.processShift Y m =
      mulp ∘ fun ω ↦ (sh (fun j ↦ X j ω), sh (fun j ↦ U j ω)) := by
    ext ω j; simp [TauCeti.Probability.processShift_apply, mulp, sh, Y, Nat.add_comm]
  have hshX_m : P.map (sh ∘ fun ω j ↦ X j ω) = P.map (fun ω j ↦ X j ω) :=
    hshX_eq ▸ hX_stat.map_processShift_eq m
  have hshU_m : P.map (sh ∘ fun ω j ↦ U j ω) = P.map (fun ω j ↦ U j ω) :=
    hshU_eq ▸ hU_stat.map_processShift_eq m
  have h1 : P.map (TauCeti.Probability.processShift Y m) =
      ((P.map (fun ω j ↦ X j ω)).prod (P.map (fun ω j ↦ U j ω))).map mulp := by
    have hcomp_eq : TauCeti.Probability.processShift Y m =
        mulp ∘ fun ω ↦ ((sh ∘ fun ω j ↦ X j ω) ω, (sh ∘ fun ω j ↦ U j ω) ω) := hshY_eq
    rw [hcomp_eq, ← Measure.map_map hmulp ((hsh.comp hX_pm).prodMk (hsh.comp hU_pm)),
      (indepFun_iff_map_prod_eq_prod_map_map (hsh.comp hX_pm).aemeasurable
        (hsh.comp hU_pm).aemeasurable).mp hind_sh, hshX_m, hshU_m]
  have h0 : TauCeti.Probability.pathLaw P Y =
      ((P.map (fun ω j ↦ X j ω)).prod (P.map (fun ω j ↦ U j ω))).map mulp := by
    rw [TauCeti.Probability.pathLaw_def, show (fun ω j ↦ Y j ω) =
        mulp ∘ fun ω ↦ (fun j ↦ X j ω, fun j ↦ U j ω) from rfl,
      ← Measure.map_map hmulp (hX_pm.prodMk hU_pm),
      (indepFun_iff_map_prod_eq_prod_map_map hX_pm.aemeasurable hU_pm.aemeasurable).mp hXU]
  exact h1.trans h0.symm

section ProductMixing

private def rectUnion {Ω : Type*} (m₁ m₂ : MeasurableSpace Ω) : Set (Set Ω) :=
  {S : Set Ω | ∃ (n : ℕ) (A B : Fin n → Set Ω),
    (∀ i, MeasurableSet[m₁] (A i)) ∧ (∀ i, MeasurableSet[m₂] (B i)) ∧ S = ⋃ i, A i ∩ B i}

private lemma empty_mem_rectUnion {Ω : Type*} (m₁ m₂ : MeasurableSpace Ω) :
    (∅ : Set Ω) ∈ rectUnion m₁ m₂ :=
  ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, by simp⟩

private lemma union_mem_rectUnion {Ω : Type*} {m₁ m₂ : MeasurableSpace Ω}
    {S₁ S₂ : Set Ω} (h₁ : S₁ ∈ rectUnion m₁ m₂) (h₂ : S₂ ∈ rectUnion m₁ m₂) :
    S₁ ∪ S₂ ∈ rectUnion m₁ m₂ := by
  rcases h₁ with ⟨n₁, A₁, B₁, hA₁, hB₁, rfl⟩; rcases h₂ with ⟨n₂, A₂, B₂, hA₂, hB₂, rfl⟩
  refine ⟨n₁ + n₂, Fin.addCases A₁ A₂, Fin.addCases B₁ B₂,
    fun i ↦ Fin.addCases (motive := fun j ↦ MeasurableSet[m₁] (Fin.addCases A₁ A₂ j))
      (fun j ↦ by simpa using hA₁ j) (fun j ↦ by simpa using hA₂ j) i,
    fun i ↦ Fin.addCases (motive := fun j ↦ MeasurableSet[m₂] (Fin.addCases B₁ B₂ j))
      (fun j ↦ by simpa using hB₁ j) (fun j ↦ by simpa using hB₂ j) i, ?_⟩
  ext ω; simp only [Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff]
  refine ⟨?_, ?_⟩
  · rintro (⟨i, hA, hB⟩ | ⟨i, hA, hB⟩)
    · exact ⟨Fin.castAdd n₂ i, by simpa using hA, by simpa using hB⟩
    · exact ⟨Fin.natAdd n₁ i, by simpa using hA, by simpa using hB⟩
  · rintro ⟨i, hA, hB⟩
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i hA hB
    · intro hA' hB'; exact Or.inl ⟨j, by simpa using hA', by simpa using hB'⟩
    · intro hA' hB'; exact Or.inr ⟨j, by simpa using hA', by simpa using hB'⟩

private lemma inter_mem_rectUnion {Ω : Type*} {m₁ m₂ : MeasurableSpace Ω}
    {S₁ S₂ : Set Ω} (h₁ : S₁ ∈ rectUnion m₁ m₂) (h₂ : S₂ ∈ rectUnion m₁ m₂) :
    S₁ ∩ S₂ ∈ rectUnion m₁ m₂ := by
  rcases h₁ with ⟨n₁, A₁, B₁, hA₁, hB₁, rfl⟩; rcases h₂ with ⟨n₂, A₂, B₂, hA₂, hB₂, rfl⟩
  let e := finProdFinEquiv (m := n₁) (n := n₂)
  refine ⟨n₁ * n₂, fun k ↦ A₁ (e.symm k).1 ∩ A₂ (e.symm k).2,
    fun k ↦ B₁ (e.symm k).1 ∩ B₂ (e.symm k).2,
    fun k ↦ (hA₁ _).inter (hA₂ _), fun k ↦ (hB₁ _).inter (hB₂ _), ?_⟩
  ext ω; simp only [Set.mem_inter_iff, Set.mem_iUnion]
  exact ⟨fun ⟨⟨i, hAi, hBi⟩, ⟨j, hAj, hBj⟩⟩ ↦ ⟨e (i, j), ⟨by simpa using hAi, by simpa using hAj⟩,
      ⟨by simpa using hBi, by simpa using hBj⟩⟩,
    fun ⟨k, ⟨hA1, hA2⟩, ⟨hB1, hB2⟩⟩ ↦ ⟨⟨(e.symm k).1, hA1, hB1⟩, ⟨(e.symm k).2, hA2, hB2⟩⟩⟩

private lemma compl_mem_rectUnion {Ω : Type*} {m₁ m₂ : MeasurableSpace Ω}
    {S : Set Ω} (hS : S ∈ rectUnion m₁ m₂) : Sᶜ ∈ rectUnion m₁ m₂ := by
  rcases hS with ⟨n, A, B, hA, hB, rfl⟩
  induction n with
  | zero =>
    exact ⟨1, fun _ ↦ Set.univ, fun _ ↦ Set.univ,
      fun _ ↦ @MeasurableSet.univ Ω m₁, fun _ ↦ @MeasurableSet.univ Ω m₂, by ext ω; simp⟩
  | succ n ih =>
    have hlast : (A (Fin.last n) ∩ B (Fin.last n))ᶜ ∈ rectUnion m₁ m₂ := by
      have heq : (A (Fin.last n) ∩ B (Fin.last n))ᶜ =
          ((A (Fin.last n))ᶜ ∩ Set.univ) ∪ (Set.univ ∩ (B (Fin.last n))ᶜ) := by ext ω; simp
      rw [heq]
      exact union_mem_rectUnion
        ⟨1, fun _ ↦ (A (Fin.last n))ᶜ, fun _ ↦ Set.univ,
          fun _ ↦ (hA _).compl, fun _ ↦ @MeasurableSet.univ Ω m₂, by ext ω; simp⟩
        ⟨1, fun _ ↦ Set.univ, fun _ ↦ (B (Fin.last n))ᶜ,
          fun _ ↦ @MeasurableSet.univ Ω m₁, fun _ ↦ (hB _).compl, by ext ω; simp⟩
    have hsplit : (⋃ i : Fin (n + 1), A i ∩ B i)ᶜ =
        (⋃ i : Fin n, A i.castSucc ∩ B i.castSucc)ᶜ ∩ (A (Fin.last n) ∩ B (Fin.last n))ᶜ := by
      ext ω; simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_inter_iff, Fin.exists_fin_succ']
      exact not_or
    rw [hsplit]
    exact inter_mem_rectUnion
      (ih (fun i ↦ A i.castSucc) (fun i ↦ B i.castSucc) (fun i ↦ hA _) (fun i ↦ hB _)) hlast

private lemma sup_eq_generateFrom_rectUnion {Ω : Type*} (m₁ m₂ : MeasurableSpace Ω) :
    m₁ ⊔ m₂ = MeasurableSpace.generateFrom (rectUnion m₁ m₂) := by
  refine le_antisymm (sup_le ?_ ?_) (MeasurableSpace.generateFrom_le ?_)
  · exact fun A hA ↦ MeasurableSpace.measurableSet_generateFrom
      ⟨1, fun _ ↦ A, fun _ ↦ Set.univ, fun _ ↦ hA, fun _ ↦ @MeasurableSet.univ Ω m₂,
        by ext ω; simp⟩
  · exact fun B hB ↦ MeasurableSpace.measurableSet_generateFrom
      ⟨1, fun _ ↦ Set.univ, fun _ ↦ B, fun _ ↦ @MeasurableSet.univ Ω m₁, fun _ ↦ hB,
        by ext ω; simp⟩
  · rintro _ ⟨n, A, B, hA, hB, rfl⟩
    exact MeasurableSet.iUnion fun i ↦
      ((le_sup_left : m₁ ≤ m₁ ⊔ m₂) _ (hA i)).inter ((le_sup_right : m₂ ≤ m₁ ⊔ m₂) _ (hB i))

private lemma exists_rectUnion_symmDiff_lt {Ω : Type*} {m₁ m₂ : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) {S : Set Ω} (hS : MeasurableSet[m₁ ⊔ m₂] S)
    {ε : ℝ} (hε : 0 < ε) : ∃ E ∈ rectUnion m₁ m₂, P.real (S ∆ E) < ε := by
  have hm_le : m₁ ⊔ m₂ ≤ mΩ := sup_le hm₁ hm₂
  rw [sup_eq_generateFrom_rectUnion] at hS
  refine MeasurableSpace.generateFrom_induction (rectUnion m₁ m₂)
    (fun T _ ↦ ∀ δ > 0, ∃ E ∈ rectUnion m₁ m₂, P.real (T ∆ E) < δ)
    (fun T hT _ δ hδ ↦ ⟨T, hT, by simpa using hδ⟩)
    (fun δ hδ ↦ ⟨∅, empty_mem_rectUnion m₁ m₂, by simpa using hδ⟩)
    (fun T _ ih δ hδ ↦ by
      obtain ⟨E, hE, hlt⟩ := ih δ hδ
      exact ⟨Eᶜ, compl_mem_rectUnion hE, by
        rwa [show Tᶜ ∆ Eᶜ = T ∆ E by ext ω; simp [symmDiff_def]; tauto]⟩)
    (fun f hf ih δ hδ ↦ by
      have hfΩ : ∀ n, MeasurableSet (f n) := fun n ↦
        hm_le (f n) (@Eq.subst (MeasurableSpace Ω) (fun m ↦ @MeasurableSet Ω m (f n)) _ _
          (Eq.symm (sup_eq_generateFrom_rectUnion m₁ m₂)) (hf n))
      have hconv : Tendsto (fun N : ℕ ↦ P ((⋃ n, f n) \ ⋃ n ∈ Finset.range N, f n))
          atTop (𝓝 0) := by
        have h1 := tendsto_measure_iUnion_atTop (μ := P)
          (s := fun N : ℕ ↦ ⋃ n ∈ Finset.range N, f n)
          (fun _ _ hmn ↦ Set.biUnion_subset_biUnion_left fun _ hk ↦
            Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hk) hmn))
        have hunion : (⋃ N : ℕ, ⋃ n ∈ Finset.range N, f n) = ⋃ n, f n := by
          ext ω; simp only [Set.mem_iUnion, Finset.mem_range]
          exact ⟨fun ⟨_, n, _, h⟩ ↦ ⟨n, h⟩, fun ⟨n, h⟩ ↦ ⟨n + 1, n, Nat.lt_succ_self n, h⟩⟩
        rw [hunion] at h1
        have hdiff : ∀ N, P ((⋃ n, f n) \ ⋃ n ∈ Finset.range N, f n) =
            P (⋃ n, f n) - P (⋃ n ∈ Finset.range N, f n) := fun N ↦
          measure_sdiff (Set.iUnion₂_subset fun n _ ↦ Set.subset_iUnion f n)
            (Finset.measurableSet_biUnion _ fun n _ ↦ hfΩ n).nullMeasurableSet
            (measure_ne_top P _)
        simp_rw [hdiff]
        simpa using ENNReal.Tendsto.sub (tendsto_const_nhds (x := P (⋃ n, f n))) h1
          (Or.inr (measure_ne_top P _))
      obtain ⟨N, hN⟩ :=
        (((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hconv).eventually
          (gt_mem_nhds (half_pos hδ))).exists
      choose E hE_mem hE_lt using fun n ↦ ih n (δ / (2 * (N + 1 : ℝ))) (by positivity)
      have hunion_mem : ∀ M : ℕ, (⋃ n ∈ Finset.range M, E n) ∈ rectUnion m₁ m₂ := by
        intro M; induction M with
        | zero => simpa using empty_mem_rectUnion m₁ m₂
        | succ k ihk =>
          have hstep : (⋃ n ∈ Finset.range (k + 1), E n) =
              (⋃ n ∈ Finset.range k, E n) ∪ E k := by
            ext ω; simp only [Set.mem_iUnion, Finset.mem_range_succ_iff, Set.mem_union]
            exact ⟨fun ⟨n, hn, hEn⟩ ↦ (Nat.lt_or_eq_of_le hn).elim
              (fun hlt ↦ Or.inl ⟨n, Finset.mem_range.mpr hlt, hEn⟩)
              (fun heq ↦ Or.inr (heq ▸ hEn)),
              fun h ↦ h.elim (fun ⟨n, hlt, hEn⟩ ↦ ⟨n, (Finset.mem_range.mp hlt).le, hEn⟩)
                (fun hEk ↦ ⟨k, le_rfl, hEk⟩)⟩
          rw [hstep]; exact union_mem_rectUnion ihk (hE_mem k)
      refine ⟨⋃ n ∈ Finset.range N, E n, hunion_mem N, ?_⟩
      have hsub : (⋃ n, f n) ∆ (⋃ n ∈ Finset.range N, E n) ⊆
          ((⋃ n, f n) \ ⋃ n ∈ Finset.range N, f n) ∪ ⋃ n ∈ Finset.range N, (f n ∆ E n) := by
        intro ω hω; rw [Set.mem_symmDiff] at hω
        rcases hω with ⟨hL, hR⟩ | ⟨hL, hR⟩
        · by_cases hfin : ω ∈ ⋃ n ∈ Finset.range N, f n
          · right; simp only [Set.mem_iUnion, Finset.mem_range] at hfin hR ⊢
            rcases hfin with ⟨n, hn, hfn⟩; exact ⟨n, hn, Or.inl ⟨hfn, fun hEn ↦ hR ⟨n, hn, hEn⟩⟩⟩
          · exact Or.inl ⟨hL, hfin⟩
        · right; simp only [Set.mem_iUnion, Finset.mem_range] at hL hR ⊢
          rcases hL with ⟨n, hn, hEn⟩; exact ⟨n, hn, Or.inr ⟨hEn, fun hfn ↦ hR ⟨n, hfn⟩⟩⟩
      have hsum_lt : (∑ n ∈ Finset.range N, P.real (f n ∆ E n)) < δ / 2 := by
        calc (∑ n ∈ Finset.range N, P.real (f n ∆ E n))
            ≤ (N : ℝ) * (δ / (2 * (N + 1 : ℝ))) := by
              simpa [Finset.card_range] using
                Finset.sum_le_sum (s := Finset.range N) fun n _ ↦ (hE_lt n).le
          _ = ((N : ℝ) / (N + 1 : ℝ)) * (δ / 2) := by field_simp
          _ < δ / 2 :=
              mul_lt_of_lt_one_left (half_pos hδ) ((div_lt_one (by positivity)).mpr (by linarith))
      have hN_real : P.real ((⋃ n, f n) \ ⋃ n ∈ Finset.range N, f n) < δ / 2 := hN
      calc P.real ((⋃ n, f n) ∆ (⋃ n ∈ Finset.range N, E n))
          ≤ P.real ((⋃ n, f n) \ ⋃ n ∈ Finset.range N, f n) +
              P.real (⋃ n ∈ Finset.range N, (f n ∆ E n)) :=
            (measureReal_mono hsub).trans (measureReal_union_le _ _)
        _ ≤ P.real ((⋃ n, f n) \ ⋃ n ∈ Finset.range N, f n) +
              ∑ n ∈ Finset.range N, P.real (f n ∆ E n) :=
            add_le_add le_rfl (measureReal_biUnion_finset_le (Finset.range N) fun n ↦ f n ∆ E n)
        _ < δ := by linarith)
    S hS ε hε

private def boolAtom {Ω : Type*} {n : ℕ} (A : Fin n → Set Ω) (σ : Fin n → Bool) : Set Ω :=
  ⋂ i : Fin n, if σ i then A i else (A i)ᶜ

private lemma measurableSet_boolAtom {Ω : Type*} {m : MeasurableSpace Ω} {n : ℕ}
    {A : Fin n → Set Ω} (hA : ∀ i, MeasurableSet[m] (A i)) (σ : Fin n → Bool) :
    MeasurableSet[m] (boolAtom A σ) :=
  @MeasurableSet.iInter Ω (Fin n) m _ _ fun i ↦
    by cases σ i <;> simp [hA i, @MeasurableSet.compl Ω (A i) m (hA i)]

private lemma mem_boolAtom_iff {Ω : Type*} {n : ℕ} (A : Fin n → Set Ω) (σ : Fin n → Bool) (ω : Ω) :
    ω ∈ boolAtom A σ ↔ ∀ i : Fin n, (σ i = true ↔ ω ∈ A i) := by
  simp only [boolAtom, Set.mem_iInter]
  exact forall_congr' fun i ↦ by cases σ i <;> simp

private lemma pairwiseDisjoint_boolAtom {Ω : Type*} {n : ℕ} (A : Fin n → Set Ω) :
    Set.PairwiseDisjoint Set.univ (boolAtom A) := by
  intro σ₁ _ σ₂ _ hne
  rw [Function.onFun, Set.disjoint_left]; intro ω h1 h2
  apply hne; ext i
  rw [Bool.eq_iff_iff, (mem_boolAtom_iff A σ₁ ω).mp h1, (mem_boolAtom_iff A σ₂ ω).mp h2]

private lemma rectUnion_alphaMixing_bound {Ω : Type*}
    {m₁ m₂ m₃ m₄ mG₁ mG₂ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hm₁ : m₁ ≤ mG₁) (hm₃ : m₃ ≤ mG₁) (hm₂ : m₂ ≤ mG₂) (hm₄ : m₄ ≤ mG₂)
    (hmG₁ : mG₁ ≤ mΩ) (hmG₂ : mG₂ ≤ mΩ) (hindep : Indep mG₁ mG₂ P)
    {S T : Set Ω} (hS : S ∈ rectUnion m₁ m₂) (hT : T ∈ rectUnion m₃ m₄) :
    |P.real (S ∩ T) - P.real S * P.real T| ≤
      alphaMixing m₁ m₃ P + alphaMixing m₂ m₄ P := by
  classical
  rcases hS with ⟨n, A, B, hA, hB, rfl⟩; rcases hT with ⟨k, C, D, hC, hD, rfl⟩
  have hindep_real : ∀ {U W : Set Ω}, MeasurableSet[mG₁] U → MeasurableSet[mG₂] W →
      P.real (U ∩ W) = P.real U * P.real W := fun {U W} hU hW ↦ by
    have h := hindep U W hU hW; rw [ae_dirac_iff (by measurability)] at h
    simpa [Measure.real, ENNReal.toReal_mul] using congrArg ENNReal.toReal h
  let hit : ∀ {r : ℕ}, (Fin r → Bool) → (Fin r → Bool) → Bool :=
    fun σ τ ↦ decide (∃ i, σ i = true ∧ τ i = true)
  let φ : (Fin n → Bool) → (Fin n → Bool) → ℝ := fun σ τ ↦ if hit σ τ then 1 else 0
  let ψ : (Fin k → Bool) → (Fin k → Bool) → ℝ := fun u v ↦ if hit u v then 1 else 0
  let a : (Fin n → Bool) → (Fin k → Bool) → ℝ := fun σ u ↦ P.real (boolAtom A σ ∩ boolAtom C u)
  let p : (Fin n → Bool) → ℝ := fun σ ↦ P.real (boolAtom A σ)
  let r : (Fin k → Bool) → ℝ := fun u ↦ P.real (boolAtom C u)
  let b : (Fin n → Bool) → (Fin k → Bool) → ℝ := fun τ v ↦ P.real (boolAtom B τ ∩ boolAtom D v)
  let q : (Fin n → Bool) → ℝ := fun τ ↦ P.real (boolAtom B τ)
  let s : (Fin k → Bool) → ℝ := fun v ↦ P.real (boolAtom D v)
  have hdisjP : ∀ {m₁' m₂' : ℕ} {X₁ : Fin m₁' → Set Ω} {X₂ : Fin m₂' → Set Ω}
      {S₀ : Set ((Fin m₁' → Bool) × (Fin m₂' → Bool))},
      Set.PairwiseDisjoint S₀ fun x ↦ boolAtom X₁ x.1 ∩ boolAtom X₂ x.2 := by
    intro m₁' m₂' X₁ X₂ S₀ x₁ _ x₂ _ hne
    rcases ne_or_eq x₁.1 x₂.1 with h1 | h1
    · exact (pairwiseDisjoint_boolAtom X₁ trivial trivial h1).mono
        Set.inter_subset_left Set.inter_subset_left
    · exact (pairwiseDisjoint_boolAtom X₂ trivial trivial (fun h2 ↦ hne (Prod.ext h1 h2))).mono
        Set.inter_subset_right Set.inter_subset_right
  have hmA : ∀ σ, MeasurableSet (boolAtom A σ) :=
    fun σ ↦ hmG₁ _ (hm₁ _ (measurableSet_boolAtom hA σ))
  have hmB : ∀ τ, MeasurableSet (boolAtom B τ) :=
    fun τ ↦ hmG₂ _ (hm₂ _ (measurableSet_boolAtom hB τ))
  have hmC : ∀ u, MeasurableSet (boolAtom C u) :=
    fun u ↦ hmG₁ _ (hm₃ _ (measurableSet_boolAtom hC u))
  have hmD : ∀ v, MeasurableSet (boolAtom D v) :=
    fun v ↦ hmG₂ _ (hm₄ _ (measurableSet_boolAtom hD v))
  have h_union_atoms : ∀ {r' : ℕ} (X₁ X₂ : Fin r' → Set Ω),
      (⋃ i, X₁ i ∩ X₂ i) =
        ⋃ x ∈ Finset.univ.filter
            (fun x : (Fin r' → Bool) × (Fin r' → Bool) ↦ hit x.1 x.2 = true),
          boolAtom X₁ x.1 ∩ boolAtom X₂ x.2 := by
    intro r' X₁ X₂; ext ω
    simp only [Set.mem_iUnion, Set.mem_inter_iff, mem_boolAtom_iff, Finset.mem_filter,
      Finset.mem_univ, true_and, hit, decide_eq_true_eq]
    exact ⟨fun ⟨i, h1, h2⟩ ↦ ⟨(fun t ↦ decide (ω ∈ X₁ t), fun t ↦ decide (ω ∈ X₂ t)),
        ⟨i, decide_eq_true h1, decide_eq_true h2⟩,
        fun _ ↦ decide_eq_true_iff, fun _ ↦ decide_eq_true_iff⟩,
      fun ⟨_, ⟨i, h1, h2⟩, h1', h2'⟩ ↦ ⟨i, (h1' i).mp h1, (h2' i).mp h2⟩⟩
  have h_prob_atoms : ∀ {r' : ℕ} {X₁ : Fin r' → Set Ω} {X₂ : Fin r' → Set Ω},
      (∀ σ, MeasurableSet[mG₁] (boolAtom X₁ σ)) →
      (∀ τ, MeasurableSet[mG₂] (boolAtom X₂ τ)) →
      P.real (⋃ i, X₁ i ∩ X₂ i) =
        ∑ σ, ∑ τ, (if hit σ τ then (1 : ℝ) else 0) *
          (P.real (boolAtom X₁ σ) * P.real (boolAtom X₂ τ)) := by
    intro r' X₁ X₂ hmX₁ hmX₂
    rw [h_union_atoms X₁ X₂,
      measureReal_biUnion_finset (μ := P) hdisjP
        (fun x _ ↦ (hmG₁ _ (hmX₁ x.1)).inter (hmG₂ _ (hmX₂ x.2))),
      Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
    cases hit σ τ <;> simp [hindep_real (hmX₁ σ) (hmX₂ τ)]
  have hmAG1 : ∀ σ, MeasurableSet[mG₁] (boolAtom A σ) :=
    fun σ ↦ hm₁ _ (measurableSet_boolAtom hA σ)
  have hmBG2 : ∀ τ, MeasurableSet[mG₂] (boolAtom B τ) :=
    fun τ ↦ hm₂ _ (measurableSet_boolAtom hB τ)
  have hmCG1 : ∀ u, MeasurableSet[mG₁] (boolAtom C u) :=
    fun u ↦ hm₃ _ (measurableSet_boolAtom hC u)
  have hmDG2 : ∀ v, MeasurableSet[mG₂] (boolAtom D v) :=
    fun v ↦ hm₄ _ (measurableSet_boolAtom hD v)
  have hPS : P.real (⋃ i, A i ∩ B i) = ∑ σ, ∑ τ, φ σ τ * (p σ * q τ) :=
    h_prob_atoms hmAG1 hmBG2
  have hPT : P.real (⋃ j, C j ∩ D j) = ∑ u, ∑ v, ψ u v * (r u * s v) :=
    h_prob_atoms hmCG1 hmDG2
  let J := Finset.univ.filter fun x : (Fin n → Bool) × (Fin n → Bool) ↦ hit x.1 x.2 = true
  let K := Finset.univ.filter fun y : (Fin k → Bool) × (Fin k → Bool) ↦ hit y.1 y.2 = true
  have hPST : P.real ((⋃ i, A i ∩ B i) ∩ (⋃ j, C j ∩ D j)) =
      ∑ σ, ∑ τ, ∑ u, ∑ v, φ σ τ * ψ u v * (a σ u * b τ v) := by
    have hST : (⋃ i, A i ∩ B i) ∩ (⋃ j, C j ∩ D j) =
        ⋃ xy ∈ J ×ˢ K, (boolAtom A xy.1.1 ∩ boolAtom C xy.2.1) ∩
          (boolAtom B xy.1.2 ∩ boolAtom D xy.2.2) := by
      rw [h_union_atoms A B, h_union_atoms C D]; ext ω
      simp only [Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_product]
      exact ⟨fun ⟨⟨x, hx, h1, h2⟩, ⟨y, hy, h3, h4⟩⟩ ↦ ⟨(x, y), ⟨hx, hy⟩, ⟨h1, h3⟩, ⟨h2, h4⟩⟩,
        fun ⟨⟨x, y⟩, ⟨hx, hy⟩, ⟨h1, h3⟩, ⟨h2, h4⟩⟩ ↦ ⟨⟨x, hx, h1, h2⟩, ⟨y, hy, h3, h4⟩⟩⟩
    have hdisjJK : Set.PairwiseDisjoint (↑(J ×ˢ K) : Set _)
        fun xy : ((Fin n → Bool) × (Fin n → Bool)) × ((Fin k → Bool) × (Fin k → Bool)) ↦
          (boolAtom A xy.1.1 ∩ boolAtom C xy.2.1) ∩
          (boolAtom B xy.1.2 ∩ boolAtom D xy.2.2) := by
      intro xy₁ h1 xy₂ h2 hne
      rcases ne_or_eq xy₁.1 xy₂.1 with h | h
      · have hd := @hdisjP n n A B (↑J) xy₁.1 (Finset.mem_product.mp h1).1
          xy₂.1 (Finset.mem_product.mp h2).1 h
        rw [Function.onFun, Set.disjoint_left] at hd ⊢
        exact fun ω hA' hB' ↦ hd ⟨hA'.1.1, hA'.2.1⟩ ⟨hB'.1.1, hB'.2.1⟩
      · have hd := @hdisjP k k C D (↑K) xy₁.2 (Finset.mem_product.mp h1).2
          xy₂.2 (Finset.mem_product.mp h2).2 (fun h' ↦ hne (Prod.ext h h'))
        rw [Function.onFun, Set.disjoint_left] at hd ⊢
        exact fun ω hA' hB' ↦ hd ⟨hA'.1.2, hA'.2.2⟩ ⟨hB'.1.2, hB'.2.2⟩
    rw [hST, measureReal_biUnion_finset (μ := P) hdisjJK
      fun xy _ ↦ ((hmA xy.1.1).inter (hmC xy.2.1)).inter ((hmB xy.1.2).inter (hmD xy.2.2)),
      Finset.sum_product]
    dsimp only [J, K]; simp_rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
    cases h1 : hit σ τ <;> simp only [h1, Bool.false_eq_true, ↓reduceIte, φ, zero_mul, one_mul,
      Finset.sum_const_zero]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    cases h2 : hit u v <;> simp only [h2, Bool.false_eq_true, ↓reduceIte, ψ, zero_mul, one_mul]
    exact hindep_real ((hmAG1 σ).inter (hmCG1 u)) ((hmBG2 τ).inter (hmDG2 v))
  have hbi : ∀ {m₁' m₂' : ℕ} {X₁ : Fin m₁' → Set Ω} {X₂ : Fin m₂' → Set Ω}
      (_ : ∀ σ, MeasurableSet[mΩ] (boolAtom X₁ σ))
      (_ : ∀ τ, MeasurableSet[mΩ] (boolAtom X₂ τ))
      (S₁ : Finset (Fin m₁' → Bool)) (S₂ : Finset (Fin m₂' → Bool)),
      P.real ((⋃ σ ∈ S₁, boolAtom X₁ σ) ∩ (⋃ τ ∈ S₂, boolAtom X₂ τ)) =
        ∑ σ ∈ S₁, ∑ τ ∈ S₂, P.real (boolAtom X₁ σ ∩ boolAtom X₂ τ) := by
    intro m₁' m₂' X₁ X₂ hX₁ hX₂ S₁ S₂
    have h1 : (⋃ σ ∈ S₁, boolAtom X₁ σ) ∩ (⋃ τ ∈ S₂, boolAtom X₂ τ) =
        ⋃ st ∈ S₁ ×ˢ S₂, boolAtom X₁ st.1 ∩ boolAtom X₂ st.2 := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_product]
      exact ⟨fun ⟨⟨σ, hσ, h1'⟩, ⟨τ, hτ, h2'⟩⟩ ↦ ⟨(σ, τ), ⟨hσ, hτ⟩, h1', h2'⟩,
        fun ⟨⟨σ, τ⟩, ⟨hσ, hτ⟩, h1', h2'⟩ ↦ ⟨⟨σ, hσ, h1'⟩, ⟨τ, hτ, h2'⟩⟩⟩
    rw [h1, measureReal_biUnion_finset (μ := P) hdisjP
      (fun st _ ↦ (hX₁ st.1).inter (hX₂ st.2)), Finset.sum_product]
  have hsumBD : (∑ τ, ∑ v, b τ v) ≤ 1 := by
    rw [← Fintype.sum_prod_type',
      ← measureReal_biUnion_finset (μ := P) hdisjP fun tv _ ↦ (hmB tv.1).inter (hmD tv.2)]
    exact (measureReal_mono (Set.subset_univ _)).trans probReal_univ.le
  have hsumAC : (∑ σ, ∑ u, p σ * r u) ≤ 1 := by
    have hA1 : (∑ σ, p σ) ≤ 1 := by
      rw [← measureReal_biUnion_finset (μ := P)
        ((pairwiseDisjoint_boolAtom A).subset (Set.subset_univ _)) (fun σ _ ↦ hmA σ)]
      exact (measureReal_mono (Set.subset_univ _)).trans probReal_univ.le
    have hC1 : (∑ u, r u) ≤ 1 := by
      rw [← measureReal_biUnion_finset (μ := P)
        ((pairwiseDisjoint_boolAtom C).subset (Set.subset_univ _)) (fun u _ ↦ hmC u)]
      exact (measureReal_mono (Set.subset_univ _)).trans probReal_univ.le
    rw [← Finset.sum_mul_sum]
    exact (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) hA1).trans hC1
  have hbnd_gen : ∀ {n₁' k₁' : ℕ} (m₁' m₃' : MeasurableSpace Ω)
      {X₁ : Fin n₁' → Set Ω} {X₃ : Fin k₁' → Set Ω},
      (∀ i, MeasurableSet[m₁'] (X₁ i)) → (∀ j, MeasurableSet[m₃'] (X₃ j)) →
      (∀ σ, MeasurableSet[mΩ] (boolAtom X₁ σ)) →
      (∀ u, MeasurableSet[mΩ] (boolAtom X₃ u)) →
      ∀ (τ : Fin n₁' → Bool) (v : Fin k₁' → Bool),
        |∑ σ, ∑ u, (if hit σ τ then (1 : ℝ) else 0) * (if hit u v then (1 : ℝ) else 0) *
          (P.real (boolAtom X₁ σ ∩ boolAtom X₃ u) -
            P.real (boolAtom X₁ σ) * P.real (boolAtom X₃ u))| ≤
          @alphaMixing Ω m₁' m₃' mΩ P := by
    intro n₁' k₁' m₁' m₃' X₁ X₃ hX₁ hX₃ hmX₁ hmX₃ τ v
    let Sτ := Finset.univ.filter fun σ ↦ hit σ τ = true
    let Tv := Finset.univ.filter fun u ↦ hit u v = true
    have heq : (∑ σ, ∑ u, (if hit σ τ then (1 : ℝ) else 0) * (if hit u v then (1 : ℝ) else 0) *
          (P.real (boolAtom X₁ σ ∩ boolAtom X₃ u) -
            P.real (boolAtom X₁ σ) * P.real (boolAtom X₃ u))) =
        P.real ((⋃ σ ∈ Sτ, boolAtom X₁ σ) ∩ (⋃ u ∈ Tv, boolAtom X₃ u)) -
          P.real (⋃ σ ∈ Sτ, boolAtom X₁ σ) * P.real (⋃ u ∈ Tv, boolAtom X₃ u) := by
      rw [hbi hmX₁ hmX₃ Sτ Tv,
        measureReal_biUnion_finset (μ := P)
          ((pairwiseDisjoint_boolAtom X₁).subset (Set.subset_univ _)) (fun σ _ ↦ hmX₁ σ),
        measureReal_biUnion_finset (μ := P)
          ((pairwiseDisjoint_boolAtom X₃).subset (Set.subset_univ _)) (fun u _ ↦ hmX₃ u),
        Finset.sum_mul]
      dsimp only [Sτ, Tv]; simp_rw [Finset.mul_sum, Finset.sum_filter]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      cases h1 : hit σ τ <;> simp only [Bool.false_eq_true, ↓reduceIte, sub_self,
        Finset.sum_const_zero, zero_mul, one_mul]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      cases h2 : hit u v <;> simp
    rw [heq]
    have hSτ_meas : MeasurableSet[m₁'] (⋃ σ ∈ Sτ, boolAtom X₁ σ) :=
      @MeasurableSet.biUnion Ω (Fin n₁' → Bool) m₁' _ _ (Finset.countable_toSet Sτ)
        fun σ _ ↦ measurableSet_boolAtom hX₁ σ
    have hTv_meas : MeasurableSet[m₃'] (⋃ u ∈ Tv, boolAtom X₃ u) :=
      @MeasurableSet.biUnion Ω (Fin k₁' → Bool) m₃' _ _ (Finset.countable_toSet Tv)
        fun u _ ↦ measurableSet_boolAtom hX₃ u
    exact le_alphaMixing (μ := P) (mA := m₁') (mB := m₃') (mΩ := mΩ) hSτ_meas hTv_meas
  have hdecomp : P.real ((⋃ i, A i ∩ B i) ∩ (⋃ j, C j ∩ D j)) -
      P.real (⋃ i, A i ∩ B i) * P.real (⋃ j, C j ∩ D j) =
      (∑ τ, ∑ v, b τ v * (∑ σ, ∑ u, φ σ τ * ψ u v * (a σ u - p σ * r u))) +
      (∑ σ, ∑ u, p σ * r u * (∑ τ, ∑ v, φ σ τ * ψ u v * (b τ v - q τ * s v))) := by
    rw [hPST, hPS, hPT, Finset.sum_mul]; simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm (f := fun τ v ↦ ∑ σ, ∑ u, b τ v * (φ σ τ * ψ u v * (a σ u - p σ * r u)))]
    simp_rw [Finset.sum_comm (f := fun τ σ ↦ ∑ u, b τ _ * (φ σ τ * ψ u _ * (a σ u - p σ * r u)))]
    rw [Finset.sum_comm (f := fun v σ ↦ ∑ τ, ∑ u, b τ v * (φ σ τ * ψ u v * (a σ u - p σ * r u)))]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    conv_lhs => rhs; rw [Finset.sum_comm]; enter [2, u]; rw [Finset.sum_comm]
    conv_lhs => rhs; rw [Finset.sum_comm]
    conv_rhs => lhs; rw [Finset.sum_comm]; enter [2, τ]; rw [Finset.sum_comm]
    conv_rhs => rhs; rw [Finset.sum_comm]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    conv_lhs => rhs; rw [Finset.sum_comm]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ by ring
  have hweighted : ∀ {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂]
      (w : ι₁ → ι₂ → ℝ) (z : ι₁ → ι₂ → ℝ) (M : ℝ),
      (∀ i j, 0 ≤ w i j) → (∑ i, ∑ j, w i j) ≤ 1 → (∀ i j, |z i j| ≤ M) → 0 ≤ M →
      |∑ i, ∑ j, w i j * z i j| ≤ M := by
    intro ι₁ ι₂ _ _ w z M hw_nn hw_sum hz hM
    calc |∑ i, ∑ j, w i j * z i j|
        ≤ ∑ i, ∑ j, w i j * |z i j| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
              rw [abs_mul, abs_of_nonneg (hw_nn i j)]))
      _ ≤ (∑ i, ∑ j, w i j) * M := by
          simp_rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (hz i j) (hw_nn i j)
      _ ≤ M := by simpa using mul_le_mul_of_nonneg_right hw_sum hM
  have hhit_comm : ∀ {r' : ℕ} (x y : Fin r' → Bool), hit x y = hit y x := by
    intro r' x y; simp only [hit, decide_eq_decide]; exact exists_congr fun i ↦ and_comm
  let pr : (Fin n → Bool) → (Fin k → Bool) → ℝ := fun σ u ↦ p σ * r u
  rw [hdecomp]
  exact (abs_add_le _ _).trans (add_le_add
    (hweighted b _ _ (fun _ _ ↦ measureReal_nonneg) hsumBD
      (hbnd_gen m₁ m₃ hA hC hmA hmC) (@alphaMixing_nonneg Ω m₁ m₃ mΩ P))
    (hweighted pr _ _
      (fun _ _ ↦ mul_nonneg measureReal_nonneg measureReal_nonneg) hsumAC
      (fun σ u ↦ by
        simpa only [φ, ψ, hhit_comm σ, hhit_comm u] using hbnd_gen m₂ m₄ hB hD hmB hmD σ u)
      (@alphaMixing_nonneg Ω m₂ m₄ mΩ P)))

private lemma alphaMixing_sup_le_add_of_indep {Ω : Type*}
    {m₁ m₂ m₃ m₄ mG₁ mG₂ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hm₁ : m₁ ≤ mG₁) (hm₃ : m₃ ≤ mG₁) (hm₂ : m₂ ≤ mG₂) (hm₄ : m₄ ≤ mG₂)
    (hmG₁ : mG₁ ≤ mΩ) (hmG₂ : mG₂ ≤ mΩ) (hindep : Indep mG₁ mG₂ P) :
    alphaMixing (m₁ ⊔ m₂) (m₃ ⊔ m₄) P ≤ alphaMixing m₁ m₃ P + alphaMixing m₂ m₄ P := by
  rw [alphaMixing_le_iff]; intro A B hA hB
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨E, hE_mem, hAE⟩ := exists_rectUnion_symmDiff_lt (mΩ := mΩ) (P := P)
    (hm₁.trans hmG₁) (hm₂.trans hmG₂) hA (by positivity : (0 : ℝ) < ε / 4)
  obtain ⟨F, hF_mem, hBF⟩ := exists_rectUnion_symmDiff_lt (mΩ := mΩ) (P := P)
    (hm₃.trans hmG₁) (hm₄.trans hmG₂) hB (by positivity : (0 : ℝ) < ε / 4)
  have hEΩ : MeasurableSet E := (sup_le (hm₁.trans hmG₁) (hm₂.trans hmG₂)) E
    ((sup_eq_generateFrom_rectUnion m₁ m₂).symm ▸ MeasurableSpace.measurableSet_generateFrom hE_mem)
  have hFΩ : MeasurableSet F := (sup_le (hm₃.trans hmG₁) (hm₄.trans hmG₂)) F
    ((sup_eq_generateFrom_rectUnion m₃ m₄).symm ▸ MeasurableSpace.measurableSet_generateFrom hF_mem)
  have hAΩ : MeasurableSet A := (sup_le (hm₁.trans hmG₁) (hm₂.trans hmG₂)) A hA
  have hBΩ : MeasurableSet B := (sup_le (hm₃.trans hmG₁) (hm₄.trans hmG₂)) B hB
  have hdiff : ∀ U V : Set Ω, MeasurableSet U → MeasurableSet V →
      |P.real U - P.real V| ≤ P.real (U ∆ V) := fun U V _ _ ↦ by
    have h1 : P.real U ≤ P.real V + P.real (U ∆ V) :=
      (measureReal_mono fun ω hω ↦ by
        by_cases hv : ω ∈ V
        · exact Or.inl hv
        · exact Or.inr (Set.mem_symmDiff.mpr (Or.inl ⟨hω, hv⟩))).trans (measureReal_union_le _ _)
    have h2 : P.real V ≤ P.real U + P.real (U ∆ V) :=
      (measureReal_mono fun ω hω ↦ by
        by_cases hu : ω ∈ U
        · exact Or.inl hu
        · exact Or.inr (Set.mem_symmDiff.mpr (Or.inr ⟨hω, hu⟩))).trans (measureReal_union_le _ _)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hsub : (A ∩ B) ∆ (E ∩ F) ⊆ (A ∆ E) ∪ (B ∆ F) := by
    intro ω hω; simp only [Set.mem_symmDiff, Set.mem_union] at hω ⊢
    rcases hω with ⟨⟨ha, hb⟩, hef⟩ | ⟨⟨he, hf⟩, hab⟩
    · by_cases he' : ω ∈ E
      · exact Or.inr (Or.inl ⟨hb, fun hf' ↦ hef ⟨he', hf'⟩⟩)
      · exact Or.inl (Or.inl ⟨ha, he'⟩)
    · by_cases ha' : ω ∈ A
      · exact Or.inr (Or.inr ⟨hf, fun hb' ↦ hab ⟨ha', hb'⟩⟩)
      · exact Or.inl (Or.inr ⟨he, ha'⟩)
  have hAB_EF : |P.real (A ∩ B) - P.real (E ∩ F)| ≤ P.real (A ∆ E) + P.real (B ∆ F) :=
    (hdiff _ _ (hAΩ.inter hBΩ) (hEΩ.inter hFΩ)).trans
      ((measureReal_mono hsub).trans (measureReal_union_le _ _))
  have hprod_EF : |P.real A * P.real B - P.real E * P.real F| ≤
      P.real (A ∆ E) + P.real (B ∆ F) := by
    rw [show P.real A * P.real B - P.real E * P.real F =
      (P.real A - P.real E) * P.real B + P.real E * (P.real B - P.real F) by ring]
    have hB1 : P.real B ≤ 1 := (measureReal_mono (Set.subset_univ B)).trans probReal_univ.le
    have hE1 : P.real E ≤ 1 := (measureReal_mono (Set.subset_univ E)).trans probReal_univ.le
    calc |(P.real A - P.real E) * P.real B + P.real E * (P.real B - P.real F)|
        ≤ |P.real A - P.real E| * P.real B + P.real E * |P.real B - P.real F| :=
          (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg measureReal_nonneg,
            abs_of_nonneg measureReal_nonneg])
      _ ≤ P.real (A ∆ E) * 1 + 1 * P.real (B ∆ F) :=
          add_le_add (mul_le_mul (hdiff A E hAΩ hEΩ) hB1 measureReal_nonneg measureReal_nonneg)
            (mul_le_mul hE1 (hdiff B F hBΩ hFΩ) (abs_nonneg _) zero_le_one)
      _ = P.real (A ∆ E) + P.real (B ∆ F) := by ring
  have hrect := rectUnion_alphaMixing_bound hm₁ hm₃ hm₂ hm₄ hmG₁ hmG₂ hindep hE_mem hF_mem
  linarith [abs_sub_le (P.real (A ∩ B)) (P.real (E ∩ F)) (P.real A * P.real B),
    abs_sub_le (P.real (E ∩ F)) (P.real E * P.real F) (P.real A * P.real B),
    abs_sub_comm (P.real A * P.real B) (P.real E * P.real F)]

/-- Subadditivity of one-sided $\alpha$-mixing coefficients for products of independent measurable
processes (Section 5.1, citing Bradley 2005): if $X$ and $U$ are independent measurable
processes and $Y_j = X_j U_j$, then $\alpha_Y(k) \le \alpha_X(k) + \alpha_U(k)$. -/
theorem natProcessAlphaMixing_mul_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X U : ℕ → Ω → ℝ}
    (hX : ∀ s : ℕ, Measurable (X s)) (hU : ∀ s : ℕ, Measurable (U s))
    (hXU : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ U n ω) P) (k : ℕ) :
    natProcessAlphaMixing (fun j ω ↦ X j ω * U j ω) P k ≤
      natProcessAlphaMixing X P k + natProcessAlphaMixing U P k := by
  let Y : ℕ → Ω → ℝ := fun j ω ↦ X j ω * U j ω
  have hfut0 : ∀ Z : ℕ → Ω → ℝ, natFutureSigma Z 0 =
      MeasurableSpace.comap (fun ω n ↦ Z n ω) (inferInstance : MeasurableSpace (ℕ → ℝ)) := by
    intro Z
    refine le_antisymm (sSup_le fun _ ⟨s, _, hm⟩ ↦ hm ▸ ((measurable_pi_apply
      (X := fun _ : ℕ ↦ ℝ) s).comp (comap_measurable (fun ω n ↦ Z n ω))).comap_le) ?_
    exact (@measurable_pi_iff Ω ℕ (fun _ ↦ ℝ) (natFutureSigma Z 0)
      (fun _ ↦ inferInstance) (fun ω n ↦ Z n ω) |>.mpr
      fun s ↦ measurable_natFutureSigma_of_le Z (Nat.zero_le s)).comap_le
  have hindep_G : Indep (natFutureSigma X 0) (natFutureSigma U 0) P := by
    rwa [hfut0 X, hfut0 U]
  rw [natProcessAlphaMixing_le_iff]; intro t
  have hpast_le : natPastSigma Y t ≤ natPastSigma X t ⊔ natPastSigma U t :=
    sSup_le fun _ ⟨s, hst, hm⟩ ↦ hm ▸ @Measurable.comap_le _ _
      (natPastSigma X t ⊔ natPastSigma U t) _ (Y s)
      (((measurable_natPastSigma_of_le X hst).mono le_sup_left le_rfl).mul
        ((measurable_natPastSigma_of_le U hst).mono le_sup_right le_rfl))
  have hfut_le : natFutureSigma Y (t + k) ≤
      natFutureSigma X (t + k) ⊔ natFutureSigma U (t + k) :=
    sSup_le fun _ ⟨s, hts, hm⟩ ↦ hm ▸ @Measurable.comap_le _ _
      (natFutureSigma X (t + k) ⊔ natFutureSigma U (t + k)) _ (Y s)
      (((measurable_natFutureSigma_of_le X hts).mono le_sup_left le_rfl).mul
        ((measurable_natFutureSigma_of_le U hts).mono le_sup_right le_rfl))
  calc alphaMixing (natPastSigma Y t) (natFutureSigma Y (t + k)) P
      ≤ alphaMixing (natPastSigma X t ⊔ natPastSigma U t)
          (natFutureSigma X (t + k) ⊔ natFutureSigma U (t + k)) P :=
        alphaMixing_mono hpast_le hfut_le
    _ ≤ alphaMixing (natPastSigma X t) (natFutureSigma X (t + k)) P +
          alphaMixing (natPastSigma U t) (natFutureSigma U (t + k)) P :=
        alphaMixing_sup_le_add_of_indep
          (sSup_le fun _ ⟨s, _, hm⟩ ↦ hm ▸ le_sSup ⟨s, Nat.zero_le s, rfl⟩)
          (natFutureSigma_anti X (Nat.zero_le (t + k)))
          (sSup_le fun _ ⟨s, _, hm⟩ ↦ hm ▸ le_sSup ⟨s, Nat.zero_le s, rfl⟩)
          (natFutureSigma_anti U (Nat.zero_le (t + k)))
          (natFutureSigma_le hX 0) (natFutureSigma_le hU 0) hindep_G
    _ ≤ natProcessAlphaMixing X P k + natProcessAlphaMixing U P k :=
        add_le_add (alphaMixing_natPastSigma_natFutureSigma_le X P t k)
          (alphaMixing_natPastSigma_natFutureSigma_le U P t k)

end ProductMixing

/-! ### 3. Shared `AssumptionA` / `AssumptionB1` / Fourier / Plancherel Utilities -/

lemma integrableOn_Ioi_of_nonneg_of_integral_one {f : ℝ → ℝ}
    (hf_int : (∫ y in Set.Ioi (0 : ℝ), f y) = 1) :
    IntegrableOn f (Set.Ioi 0) volume := by
  by_contra hnot
  rw [integral_undef hnot] at hf_int
  norm_num at hf_int

lemma mellinOne_ne_zero_of_assumptionB1 {g : ℝ → ℝ} {κ c C D : ℝ}
    (hB1 : AssumptionB1 g κ c C D) (q : ℝ) : mellinOne g q ≠ 0 := by
  intro h0
  have hpos : 0 < c * (1 + |q|) ^ (-κ) := mul_pos hB1.hc (Real.rpow_pos_of_pos (by positivity) _)
  linarith [hB1.hg_lower q, h0 ▸ (norm_zero : ‖(0 : ℂ)‖ = 0)]

lemma integrable_kernel_of_assumptionA {K : ℝ → ℝ} {m : ℕ} {κ : ℝ}
    (hA : AssumptionA K m κ) : Integrable K volume := by
  obtain ⟨M, hM⟩ := hA.hK_bdd
  have h_ind : K = Set.indicator (Set.Icc (-1 : ℝ) 1) K := by
    ext x
    by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1
    · simp [hx]
    · simp [hx, hA.hK_supp x hx]
  rw [h_ind]
  refine IntegrableOn.integrable_indicator ?_ measurableSet_Icc
  exact (integrableOn_const (C := M) (hs := by simp)).mono'
    hA.hK_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact hM x)

lemma integrable_norm_kernelFourier_of_assumptionA {K : ℝ → ℝ} {m : ℕ} {κ : ℝ}
    (hA : AssumptionA K m κ) : Integrable (fun p : ℝ ↦ ‖kernelFourier K p‖) volume := by
  have hK_int : Integrable K volume := integrable_kernel_of_assumptionA hA
  have hcont : Continuous (fun p : ℝ ↦ ‖kernelFourier K p‖) :=
    (continuous_kernelFourier hK_int).norm
  let B : ℝ → ℝ := fun p ↦
    Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ ↦ ∫ x : ℝ, |K x|) p +
      |p| ^ κ * ‖kernelFourier K p‖
  have hB_int : Integrable B volume := by
    refine Integrable.add ?_ hA.hKft_L1
    exact IntegrableOn.integrable_indicator
      (integrableOn_const (C := ∫ x : ℝ, |K x|) (hs := by simp)) measurableSet_Icc
  refine hB_int.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  by_cases hp : p ∈ Set.Icc (-1 : ℝ) 1
  · have h1 : ‖kernelFourier K p‖ ≤
        Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ ↦ ∫ x : ℝ, |K x|) p := by
      rw [Set.indicator_of_mem hp]
      exact norm_kernelFourier_le K p
    have h2 : 0 ≤ |p| ^ κ * ‖kernelFourier K p‖ :=
      mul_nonneg (Real.rpow_nonneg (abs_nonneg p) κ) (norm_nonneg _)
    dsimp only [B]; linarith
  · have habs : 1 ≤ |p| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hp
      rcases hp with h1 | h2
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have hpow : 1 ≤ |p| ^ κ := Real.one_le_rpow habs hA.hκ.le
    have h1 : 0 ≤ Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ ↦ ∫ x : ℝ, |K x|) p := by
      rw [Set.indicator_of_notMem hp]
    have h2 : ‖kernelFourier K p‖ ≤ |p| ^ κ * ‖kernelFourier K p‖ :=
      le_mul_of_one_le_left (norm_nonneg _) hpow
    dsimp only [B]; linarith

lemma integrable_rpow_one_add_mul_norm_kernelFourier {K : ℝ → ℝ} {m : ℕ} {κ : ℝ}
    (hA : AssumptionA K m κ) :
    Integrable (fun p : ℝ ↦ (1 + |p|) ^ κ * ‖kernelFourier K p‖) volume := by
  have hL0 := integrable_norm_kernelFourier_of_assumptionA hA
  have hcont : Continuous (fun p : ℝ ↦ (1 + |p|) ^ κ * ‖kernelFourier K p‖) :=
    ((continuous_const.add continuous_abs).rpow_const
      (fun p ↦ Or.inl (by positivity : (0 : ℝ) < 1 + |p|).ne')).mul
      (continuous_kernelFourier (integrable_kernel_of_assumptionA hA)).norm
  refine ((hL0.add hA.hKft_L1).const_mul ((2 : ℝ) ^ κ)).mono'
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) κ) (norm_nonneg _))]
  have hle : (1 + |p|) ^ κ ≤ (2 : ℝ) ^ κ * (1 + |p| ^ κ) := by
    by_cases hp : |p| ≤ 1
    · calc (1 + |p|) ^ κ ≤ (2 : ℝ) ^ κ :=
            Real.rpow_le_rpow (by positivity) (by linarith) hA.hκ.le
        _ ≤ (2 : ℝ) ^ κ * (1 + |p| ^ κ) :=
            le_mul_of_one_le_right (by positivity)
              (by linarith [Real.rpow_nonneg (abs_nonneg p) κ])
    · push Not at hp
      calc (1 + |p|) ^ κ ≤ (2 * |p|) ^ κ :=
            Real.rpow_le_rpow (by positivity) (by linarith) hA.hκ.le
        _ = (2 : ℝ) ^ κ * |p| ^ κ := Real.mul_rpow (by norm_num) (abs_nonneg p)
        _ ≤ (2 : ℝ) ^ κ * (1 + |p| ^ κ) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  calc (1 + |p|) ^ κ * ‖kernelFourier K p‖
      ≤ ((2 : ℝ) ^ κ * (1 + |p| ^ κ)) * ‖kernelFourier K p‖ :=
        mul_le_mul_of_nonneg_right hle (norm_nonneg _)
    _ = (2 : ℝ) ^ κ * (‖kernelFourier K p‖ + |p| ^ κ * ‖kernelFourier K p‖) := by ring

lemma integrable_rpow_two_mul_norm_sq_kernelFourier {K : ℝ → ℝ} {m : ℕ} {κ : ℝ}
    (hA : AssumptionA K m κ) :
    Integrable (fun p : ℝ ↦ (1 + |p|) ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2) volume := by
  have hL2_0 : Integrable (fun p : ℝ ↦ ‖kernelFourier K p‖ ^ 2) volume := by
    have hcont : Continuous (fun p : ℝ ↦ ‖kernelFourier K p‖ ^ 2) :=
      ((continuous_kernelFourier (integrable_kernel_of_assumptionA hA)).norm).pow 2
    exact ((integrable_norm_kernelFourier_of_assumptionA hA).const_mul (∫ x : ℝ, |K x|)).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), sq]
        exact mul_le_mul_of_nonneg_right (norm_kernelFourier_le K p) (norm_nonneg _))
  have hcont : Continuous (fun p : ℝ ↦ (1 + |p|) ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2) :=
    ((continuous_const.add continuous_abs).rpow_const
      (fun p ↦ Or.inl (by positivity : (0 : ℝ) < 1 + |p|).ne')).mul
      (((continuous_kernelFourier (integrable_kernel_of_assumptionA hA)).norm).pow 2)
  have := hA.hκ
  refine ((hL2_0.add hA.hKft_L2).const_mul ((2 : ℝ) ^ (2 * κ))).mono'
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _))]
  have hle : (1 + |p|) ^ (2 * κ) ≤ (2 : ℝ) ^ (2 * κ) * (1 + |p| ^ (2 * κ)) := by
    by_cases hp : |p| ≤ 1
    · calc (1 + |p|) ^ (2 * κ) ≤ (2 : ℝ) ^ (2 * κ) :=
            Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
        _ ≤ (2 : ℝ) ^ (2 * κ) * (1 + |p| ^ (2 * κ)) :=
            le_mul_of_one_le_right (by positivity)
              (by linarith [Real.rpow_nonneg (abs_nonneg p) (2 * κ)])
    · push Not at hp
      calc (1 + |p|) ^ (2 * κ) ≤ (2 * |p|) ^ (2 * κ) :=
            Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
        _ = (2 : ℝ) ^ (2 * κ) * |p| ^ (2 * κ) := Real.mul_rpow (by norm_num) (abs_nonneg p)
        _ ≤ (2 : ℝ) ^ (2 * κ) * (1 + |p| ^ (2 * κ)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  calc (1 + |p|) ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2
      ≤ ((2 : ℝ) ^ (2 * κ) * (1 + |p| ^ (2 * κ))) * ‖kernelFourier K p‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hle (sq_nonneg _)
    _ = (2 : ℝ) ^ (2 * κ) *
          (‖kernelFourier K p‖ ^ 2 + |p| ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2) := by
        ring

lemma inv_two_pi_mul_integral_exp_neg_eq_fourier (H : ℝ → ℂ) (u : ℝ) :
    (2 * Real.pi : ℂ)⁻¹ * ∫ q : ℝ, Complex.exp (-I * (q : ℂ) * (u : ℂ)) * H q =
      𝓕 (fun ξ : ℝ ↦ H (-2 * Real.pi * ξ)) (-u) := by
  let G : ℝ → ℂ := fun q ↦ Complex.exp (-I * (q : ℂ) * (u : ℂ)) * H q
  have hpi_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by norm_num [Real.pi_ne_zero]
  have hcomp : (∫ q : ℝ, G q) = (∫ ξ : ℝ, G ((-2 * Real.pi) * ξ)) * (2 * Real.pi) := by
    have h := Measure.integral_comp_mul_left G (-2 * Real.pi)
    rw [abs_inv, abs_of_neg (by linarith [Real.pi_pos]),
      show -(-2 * Real.pi : ℝ) = 2 * Real.pi by ring,
      Complex.real_smul, Complex.ofReal_inv] at h
    calc (∫ q : ℝ, G q) = ((2 * Real.pi : ℝ) : ℂ) * (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ q : ℝ, G q) := by field_simp [hpi_ne]
      _ = ((2 * Real.pi : ℝ) : ℂ) * ∫ ξ : ℝ, G ((-2 * Real.pi) * ξ) := by rw [← h]
      _ = (∫ ξ : ℝ, G ((-2 * Real.pi) * ξ)) * (2 * Real.pi) := by push_cast; ring
  rw [Real.fourier_eq', hcomp]
  have hinv_eq : (∫ ξ : ℝ, G ((-2 * Real.pi) * ξ)) =
      ∫ ξ : ℝ, Complex.exp (-2 * Real.pi * I * (ξ : ℂ) * ((-u : ℝ) : ℂ)) *
        H (-2 * Real.pi * ξ) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [G]; congr 2; push_cast; ring
  rw [hinv_eq]
  have hsmul : (∫ v : ℝ, Complex.exp ((↑(-2 * Real.pi * inner ℝ v (-u)) * I)) •
        H (-2 * Real.pi * v)) =
      ∫ ξ : ℝ, Complex.exp (-2 * Real.pi * I * (ξ : ℂ) * ((-u : ℝ) : ℂ)) *
        H (-2 * Real.pi * ξ) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [smul_eq_mul, RCLike.inner_apply, conj_trivial]
    congr 2; push_cast; ring
  rw [hsmul]; push_cast; field_simp [hpi_ne]; congr 2; ext ξ; ring_nf

lemma ae_eq_integral_exp_neg_mul_kernelFourier {K : ℝ → ℝ} {m : ℕ} {κ : ℝ}
    (hA : AssumptionA K m κ) :
    (fun u : ℝ ↦ (2 * Real.pi : ℂ)⁻¹ *
      ∫ q : ℝ, Complex.exp (-I * (q : ℂ) * (u : ℂ)) * kernelFourier K q) =ᵐ[volume]
      fun u : ℝ ↦ (K u : ℂ) := by
  let fC : ℝ → ℂ := fun w ↦ (K w : ℂ)
  have hfC : Integrable fC volume :=
    Complex.ofRealCLM.integrable_comp (integrable_kernel_of_assumptionA hA)
  have hFfC_eq : ∀ ξ : ℝ, 𝓕 fC ξ = kernelFourier K (-2 * Real.pi * ξ) := by
    intro ξ; rw [Real.fourier_eq', kernelFourier_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
    dsimp only [fC]
    rw [smul_eq_mul, RCLike.inner_apply, conj_trivial]
    congr 2; push_cast; ring
  have hFfC : Integrable (𝓕 fC) volume := by
    rw [funext hFfC_eq]
    have hcont : Continuous (fun ξ : ℝ ↦ kernelFourier K ((-2 * Real.pi) * ξ)) :=
      (continuous_kernelFourier (integrable_kernel_of_assumptionA hA)).comp
        (continuous_const.mul continuous_id)
    exact ((integrable_norm_kernelFourier_of_assumptionA hA).comp_mul_left'
      (by positivity : (-2 * Real.pi : ℝ) ≠ 0)).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ ↦ le_rfl)
  filter_upwards [hfC.ae_eq_fourierInv_fourier hFfC] with u hu
  change (2 * Real.pi : ℂ)⁻¹ *
      ∫ q : ℝ, Complex.exp (-I * (q : ℂ) * (u : ℂ)) * kernelFourier K q = fC u
  rw [inv_two_pi_mul_integral_exp_neg_eq_fourier, ← funext hFfC_eq,
    ← Real.fourierInv_eq_fourier_neg, ← hu]

lemma plancherel_inv_two_pi_integral_norm_sq {H : ℝ → ℂ}
    (hH_int : Integrable H volume) (hH_L2 : MemLp H 2 volume) :
    Integrable (fun u : ℝ ↦
      ‖(2 * Real.pi : ℂ)⁻¹ * ∫ p : ℝ, Complex.exp (-I * (p : ℂ) * (u : ℂ)) * H p‖ ^ 2) volume ∧
    (∫ u : ℝ, ‖(2 * Real.pi : ℂ)⁻¹ * ∫ p : ℝ, Complex.exp (-I * (p : ℂ) * (u : ℂ)) * H p‖ ^ 2) =
      (2 * Real.pi)⁻¹ * ∫ p : ℝ, ‖H p‖ ^ 2 := by
  let G : ℝ → ℂ := fun ξ ↦ H (-2 * Real.pi * ξ)
  have hpi_ne : (-2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hG_int : Integrable G volume := hH_int.comp_mul_left' hpi_ne
  have hG_L2 : MemLp G 2 volume := by
    have hsq : Integrable (fun ξ : ℝ ↦ ‖G ξ‖ ^ 2) volume :=
      ((memLp_two_iff_integrable_sq_norm hH_L2.aestronglyMeasurable).mp hH_L2).comp_mul_left'
        hpi_ne
    exact (memLp_two_iff_integrable_sq_norm hG_int.aestronglyMeasurable).mpr hsq
  have hFG_L2 : MemLp (𝓕 G) 2 volume := hG_int.memLp_fourier_two hG_L2
  have hFG_neg_L2 : MemLp (fun u : ℝ ↦ 𝓕 G (-u)) 2 volume := by
    have hsq : Integrable (fun u : ℝ ↦ ‖𝓕 G (-u)‖ ^ 2) volume :=
      ((memLp_two_iff_integrable_sq_norm hFG_L2.aestronglyMeasurable).mp hFG_L2).comp_neg
    exact (memLp_two_iff_integrable_sq_norm
      (hFG_L2.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.measurePreserving_neg volume).quasiMeasurePreserving)).mpr hsq
  have h_eLp_sq : ∀ {f : ℝ → ℂ} (hf : MemLp f 2 volume),
      (∫ x : ℝ, ‖f x‖ ^ 2) = (eLpNorm f 2 volume).toReal ^ 2 := by
    intro f hf
    rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
      ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _)]
    norm_num
    rw [← Real.rpow_two, ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
    norm_num
  simp_rw [inv_two_pi_mul_integral_exp_neg_eq_fourier]
  refine ⟨(memLp_two_iff_integrable_sq_norm hFG_neg_L2.aestronglyMeasurable).mp hFG_neg_L2, ?_⟩
  rw [integral_neg_eq_self (fun u : ℝ ↦ ‖𝓕 G u‖ ^ 2) volume,
    h_eLp_sq hFG_L2, hG_int.eLpNorm_fourier_two_eq hG_L2, ← h_eLp_sq hG_L2]
  have hscale := Measure.integral_comp_mul_left (fun p : ℝ ↦ ‖H p‖ ^ 2) (-2 * Real.pi)
  rw [abs_inv, abs_of_neg (by linarith [Real.pi_pos] : (-2 * Real.pi : ℝ) < 0),
    show -(-2 * Real.pi : ℝ) = 2 * Real.pi by ring, smul_eq_mul] at hscale
  exact hscale

end Papers.arxiv_2403_13410
