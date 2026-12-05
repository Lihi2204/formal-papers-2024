module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksym Luz, Mikhail Moklyachuk, "Prediction
   problem for continuous time stochastic processes with periodically correlated increments
   observed with noise", arXiv:2401.08642v1, https://arxiv.org/abs/2401.08642. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08642.MinimaxClassesD0D1

/-!
# Unfactored Minimax-Robust Prediction in `D_0^k × D_{1δ}^k` (Theorem 5.1)

Formalizes unfactored Theorem 5.1 (`\label{set1_e_n_c}`, `main.tex` L1634–1640) of Maksym Luz and
Mikhail Moklyachuk, *Prediction problem for continuous time stochastic processes with periodically
correlated increments observed with noise*, `arXiv:2401.08642v1`, for the four classes
`D_0^k × D_{1δ}^k` (`k = 1, 2, 3, 4`) under standard Lean axioms.

## Main declarations

- `theorem_5_1_unfactored_D0_D1Delta_k1`
- `theorem_5_1_unfactored_D0_D1Delta_k2`
- `theorem_5_1_unfactored_D0_D1Delta_k3`
- `theorem_5_1_unfactored_D0_D1Delta_k4`

## Source correspondence

Cites `main.tex` (`arXiv:2401.08642v1`): Section 5.1 Theorem 5.1
(L1634–1640) and KKT optimality conditions `\eqref{eq_4_1f_e_n_c}`–`\eqref{eq_5_4c_e_n_c}`
(L1478–1629).
-/

public section

noncomputable section

namespace Papers.arxiv_2401_08642

open MeasureTheory Complex Filter InnerProductSpace
open scoped ComplexConjugate Topology

private abbrev Iocπ : Measure ℝ := volume.restrict (Set.Ioc (-Real.pi) Real.pi)

/-- Unfactored Theorem 5.1 (`k = 1`): saddle point, least favorability, and minimax robustness
on `classD0_1 ×ˢ classD1Delta_1`. -/
theorem theorem_5_1_unfactored_D0_D1Delta_k1 {ι : Type*} [Countable ι] {d τ : ℕ} (hτ : 0 < τ)
    {P : HOp ι} {g₁ : ℝ → HOp ι} {δ : ι → ι → ℝ}
    {B A A_tau : ℝ → HVec ι} {b_seq a_seq a_tau : ℕ → HVec ι}
    {pInvOf : (ℝ → HOp ι) × (ℝ → HOp ι) → ℝ → HOp ι}
    {cSeqOf : (ℝ → HOp ι) × (ℝ → HOp ι) → ℕ → HVec ι}
    {f₀ g₀ : ℝ → HOp ι} {α_f : HVec ι} {β : ι → ι → ℝ}
    (hf₀ : f₀ ∈ classD0_1 d τ P) (hg₀ : g₀ ∈ classD1Delta_1 g₁ δ)
    (ha_sum : Summable fun j ↦ ‖a_seq j‖) (hb_sum : Summable fun j ↦ ‖b_seq j‖)
    (hat_sum : Summable fun j ↦ ‖a_tau j‖)
    (hc_sum : ∀ fg ∈ classD0_1 d τ P ×ˢ classD1Delta_1 g₁ δ, Summable fun j ↦ ‖cSeqOf fg j‖)
    (hA_ser : A = trigSeries a_seq) (hB_ser : B = trigSeries b_seq)
    (hAtau_ser : A_tau = trigSeries a_tau)
    (hspec : ∀ fg ∈ classD0_1 d τ P ×ˢ classD1Delta_1 g₁ δ,
      ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
        (fg.1 ω).IsPositive ∧ (fg.2 ω).IsPositive ∧
        pInvOf fg ω ∘L combinedDensity d fg.1 fg.2 ω = 1 ∧
        combinedDensity d fg.1 fg.2 ω ∘L pInvOf fg ω = 1)
    (hA : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      A_tau ω = (1 - cexp (I * ω * τ)) ^ d • A ω)
    (hP_int : ∀ fg ∈ classD0_1 d τ P ×ˢ classD1Delta_1 g₁ δ,
      IntervalIntegrable (fun ω ↦ ((incWeight d τ ω)⁻¹ : ℂ) • pInvOf fg ω)
        volume (-Real.pi) Real.pi)
    (hT_int : ∀ fg ∈ classD0_1 d τ P ×ˢ classD1Delta_1 g₁ δ,
      IntervalIntegrable (fun ω ↦ ((incWeight d τ ω)⁻¹ : ℂ) • (fg.2 ω ∘L pInvOf fg ω))
        volume (-Real.pi) Real.pi)
    (hQ_int : ∀ fg ∈ classD0_1 d τ P ×ˢ classD1Delta_1 g₁ δ,
      IntervalIntegrable (fun ω ↦ fg.1 ω ∘L pInvOf fg ω ∘L fg.2 ω) volume (-Real.pi) Real.pi)
    (hsolve : ∀ fg ∈ classD0_1 d τ P ×ˢ classD1Delta_1 g₁ δ, ∀ l : ℕ,
      b_seq l - ∑' j : ℕ, tBlock d τ fg.2 (pInvOf fg) l j (a_tau j) =
        ∑' j : ℕ, pBlock d τ (pInvOf fg) l j (cSeqOf fg j))
    (hf_int : ∀ f ∈ classD0_1 d τ P, IntervalIntegrable (fun ω ↦ incWeight d τ ω *
      (spectralPairing (f ω)
        (unfactoredUF d τ g₀ (pInvOf (f₀, g₀)) A_tau (trigSeries (cSeqOf (f₀, g₀))) ω)
        (unfactoredUF d τ g₀ (pInvOf (f₀, g₀)) A_tau (trigSeries (cSeqOf (f₀, g₀))) ω)).re)
      volume (-Real.pi) Real.pi)
    (hg_int : ∀ g ∈ classD1Delta_1 g₁ δ, IntervalIntegrable (fun ω ↦ (spectralPairing (g ω)
      (unfactoredUG d τ f₀ (pInvOf (f₀, g₀)) A (trigSeries (cSeqOf (f₀, g₀))) ω)
      (unfactoredUG d τ f₀ (pInvOf (f₀, g₀)) A (trigSeries (cSeqOf (f₀, g₀))) ω)).re)
      volume (-Real.pi) Real.pi)
    (hf_loew : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      let u_f := unfactoredUF d τ g₀ (pInvOf (f₀, g₀)) A_tau (trigSeries (cSeqOf (f₀, g₀))) ω
      LoewnerLe (rankOne ℂ (conjVec u_f) (conjVec u_f)) (rankOne ℂ (conjVec α_f) (conjVec α_f)))
    (hf_cs : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      let u_f := unfactoredUF d τ g₀ (pInvOf (f₀, g₀)) A_tau (trigSeries (cSeqOf (f₀, g₀))) ω
      (rankOne ℂ (conjVec α_f) (conjVec α_f) - rankOne ℂ (conjVec u_f) (conjVec u_f)) ∘L
        f₀ ω = 0)
    (hβ : ∀ i j : ι, 0 ≤ β i j)
    (hsum : Summable fun p : ι × ι ↦ β p.1 p.2 * δ p.1 p.2)
    (hg_bound : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      let u_g := unfactoredUG d τ f₀ (pInvOf (f₀, g₀)) A (trigSeries (cSeqOf (f₀, g₀))) ω
      ∀ i j : ι, ‖opEntry (rankOne ℂ u_g u_g) i j‖ ≤ β i j)
    (hg_cs : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      let u_g := unfactoredUG d τ f₀ (pInvOf (f₀, g₀)) A (trigSeries (cSeqOf (f₀, g₀))) ω
      (spectralPairing (g₀ ω - g₁ ω) u_g u_g).re =
        ∑' p : ι × ι, β p.1 p.2 * ‖opEntry (g₀ ω - g₁ ω) p.1 p.2‖)
    (hbdy : ∀ i j : ι, β i j = 0 ∨ (2 * Real.pi)⁻¹ *
      ∫ ω in (-Real.pi)..Real.pi, ‖opEntry (g₀ ω - g₁ ω) i j‖ = δ i j) :
    IsSaddlePointOn
      (admissibleCharSet d τ B A (classD0_1 d τ P ×ˢ classD1Delta_1 g₁ δ))
      (classD0_1 d τ P ×ˢ classD1Delta_1 g₁ δ)
      (fun h fg ↦ predictionMSE d τ fg.1 fg.2 B A h)
      (optimalSpectralChar d τ g₀ (pInvOf (f₀, g₀)) B A_tau (trigSeries (cSeqOf (f₀, g₀))))
      (f₀, g₀) ∧
    IsLeastFavorable (fun h fg ↦ predictionMSE d τ fg.1 fg.2 B A h)
      (fun fg ↦ optimalSpectralChar d τ fg.2 (pInvOf fg) B A_tau (trigSeries (cSeqOf fg)))
      (classD0_1 d τ P ×ˢ classD1Delta_1 g₁ δ) (f₀, g₀) ∧
    IsMinimaxRobust (fun h fg ↦ predictionMSE d τ fg.1 fg.2 B A h)
      (admissibleCharSet d τ B A (classD0_1 d τ P ×ˢ classD1Delta_1 g₁ δ))
      (classD0_1 d τ P ×ˢ classD1Delta_1 g₁ δ)
      (optimalSpectralChar d τ g₀ (pInvOf (f₀, g₀)) B A_tau (trigSeries (cSeqOf (f₀, g₀)))) :=
  unfactored_minimax_helper hτ hf₀ hg₀ ha_sum hb_sum hat_sum hc_sum hA_ser hB_ser hAtau_ser
    hspec hA hP_int hT_int hQ_int hsolve hf_int hg_int
    (fun _ hf ↦ optimality_D0_1 α_f hf₀ hf hf_loew hf_cs (hf_int _ hf))
    (fun _ hg ↦ optimality_D1Delta_1 β hg₀ hg hβ hsum hg_bound hg_cs hbdy
      (hg_int _ hg) (hg_int g₀ hg₀))

/-- Unfactored Theorem 5.1 (`k = 2`): saddle point, least favorability, and minimax robustness
on `classD0_2 ×ˢ classD1Delta_2`. -/
theorem theorem_5_1_unfactored_D0_D1Delta_k2 {ι : Type*} {d τ : ℕ} (hτ : 0 < τ)
    {p : ℝ} {g₁ : ℝ → HOp ι} {δ : ℝ}
    {B A A_tau : ℝ → HVec ι} {b_seq a_seq a_tau : ℕ → HVec ι}
    {pInvOf : (ℝ → HOp ι) × (ℝ → HOp ι) → ℝ → HOp ι}
    {cSeqOf : (ℝ → HOp ι) × (ℝ → HOp ι) → ℕ → HVec ι}
    {f₀ g₀ : ℝ → HOp ι} {α_f β : ℝ} {γ₂ : ℝ → ℝ}
    (hf₀ : f₀ ∈ classD0_2 d τ p) (hg₀ : g₀ ∈ classD1Delta_2 g₁ δ)
    (hg1_tr : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), HasFiniteTrace (g₁ ω))
    (ha_sum : Summable fun j ↦ ‖a_seq j‖) (hb_sum : Summable fun j ↦ ‖b_seq j‖)
    (hat_sum : Summable fun j ↦ ‖a_tau j‖)
    (hc_sum : ∀ fg ∈ classD0_2 d τ p ×ˢ classD1Delta_2 g₁ δ, Summable fun j ↦ ‖cSeqOf fg j‖)
    (hA_ser : A = trigSeries a_seq) (hB_ser : B = trigSeries b_seq)
    (hAtau_ser : A_tau = trigSeries a_tau)
    (hspec : ∀ fg ∈ classD0_2 d τ p ×ˢ classD1Delta_2 g₁ δ,
      ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
        (fg.1 ω).IsPositive ∧ (fg.2 ω).IsPositive ∧
        pInvOf fg ω ∘L combinedDensity d fg.1 fg.2 ω = 1 ∧
        combinedDensity d fg.1 fg.2 ω ∘L pInvOf fg ω = 1)
    (hA : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      A_tau ω = (1 - cexp (I * ω * τ)) ^ d • A ω)
    (hP_int : ∀ fg ∈ classD0_2 d τ p ×ˢ classD1Delta_2 g₁ δ,
      IntervalIntegrable (fun ω ↦ ((incWeight d τ ω)⁻¹ : ℂ) • pInvOf fg ω)
        volume (-Real.pi) Real.pi)
    (hT_int : ∀ fg ∈ classD0_2 d τ p ×ˢ classD1Delta_2 g₁ δ,
      IntervalIntegrable (fun ω ↦ ((incWeight d τ ω)⁻¹ : ℂ) • (fg.2 ω ∘L pInvOf fg ω))
        volume (-Real.pi) Real.pi)
    (hQ_int : ∀ fg ∈ classD0_2 d τ p ×ˢ classD1Delta_2 g₁ δ,
      IntervalIntegrable (fun ω ↦ fg.1 ω ∘L pInvOf fg ω ∘L fg.2 ω) volume (-Real.pi) Real.pi)
    (hsolve : ∀ fg ∈ classD0_2 d τ p ×ˢ classD1Delta_2 g₁ δ, ∀ l : ℕ,
      b_seq l - ∑' j : ℕ, tBlock d τ fg.2 (pInvOf fg) l j (a_tau j) =
        ∑' j : ℕ, pBlock d τ (pInvOf fg) l j (cSeqOf fg j))
    (hf_int : ∀ f ∈ classD0_2 d τ p, IntervalIntegrable (fun ω ↦ incWeight d τ ω *
      (spectralPairing (f ω)
        (unfactoredUF d τ g₀ (pInvOf (f₀, g₀)) A_tau (trigSeries (cSeqOf (f₀, g₀))) ω)
        (unfactoredUF d τ g₀ (pInvOf (f₀, g₀)) A_tau (trigSeries (cSeqOf (f₀, g₀))) ω)).re)
      volume (-Real.pi) Real.pi)
    (hg_int : ∀ g ∈ classD1Delta_2 g₁ δ, IntervalIntegrable (fun ω ↦ (spectralPairing (g ω)
      (unfactoredUG d τ f₀ (pInvOf (f₀, g₀)) A (trigSeries (cSeqOf (f₀, g₀))) ω)
      (unfactoredUG d τ f₀ (pInvOf (f₀, g₀)) A (trigSeries (cSeqOf (f₀, g₀))) ω)).re)
      volume (-Real.pi) Real.pi)
    (hf_loew : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      let u_f := unfactoredUF d τ g₀ (pInvOf (f₀, g₀)) A_tau (trigSeries (cSeqOf (f₀, g₀))) ω
      LoewnerLe (rankOne ℂ (conjVec u_f) (conjVec u_f)) (((α_f ^ 2 : ℝ) : ℂ) • 1))
    (hf_cs : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      let u_f := unfactoredUF d τ g₀ (pInvOf (f₀, g₀)) A_tau (trigSeries (cSeqOf (f₀, g₀))) ω
      (((α_f ^ 2 : ℝ) : ℂ) • (1 : HOp ι) - rankOne ℂ (conjVec u_f) (conjVec u_f)) ∘L f₀ ω = 0)
    (hg_loew : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      let u_g := unfactoredUG d τ f₀ (pInvOf (f₀, g₀)) A (trigSeries (cSeqOf (f₀, g₀))) ω
      LoewnerLe (rankOne ℂ (conjVec u_g) (conjVec u_g)) (((β ^ 2 * γ₂ ω : ℝ) : ℂ) • 1))
    (hg_cs : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      let u_g := unfactoredUG d τ f₀ (pInvOf (f₀, g₀)) A (trigSeries (cSeqOf (f₀, g₀))) ω
      (((β ^ 2 * γ₂ ω : ℝ) : ℂ) • (1 : HOp ι) - rankOne ℂ (conjVec u_g) (conjVec u_g)) ∘L
        g₀ ω = 0)
    (hγ_bd : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), |γ₂ ω| ≤ 1)
    (hγ_cs : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      γ₂ ω * opTrace (g₀ ω - g₁ ω) = |opTrace (g₀ ω - g₁ ω)|)
    (hbdy : β = 0 ∨ (2 * Real.pi)⁻¹ *
      ∫ ω in (-Real.pi)..Real.pi, |opTrace (g₀ ω - g₁ ω)| = δ) :
    IsSaddlePointOn
      (admissibleCharSet d τ B A (classD0_2 d τ p ×ˢ classD1Delta_2 g₁ δ))
      (classD0_2 d τ p ×ˢ classD1Delta_2 g₁ δ)
      (fun h fg ↦ predictionMSE d τ fg.1 fg.2 B A h)
      (optimalSpectralChar d τ g₀ (pInvOf (f₀, g₀)) B A_tau (trigSeries (cSeqOf (f₀, g₀))))
      (f₀, g₀) ∧
    IsLeastFavorable (fun h fg ↦ predictionMSE d τ fg.1 fg.2 B A h)
      (fun fg ↦ optimalSpectralChar d τ fg.2 (pInvOf fg) B A_tau (trigSeries (cSeqOf fg)))
      (classD0_2 d τ p ×ˢ classD1Delta_2 g₁ δ) (f₀, g₀) ∧
    IsMinimaxRobust (fun h fg ↦ predictionMSE d τ fg.1 fg.2 B A h)
      (admissibleCharSet d τ B A (classD0_2 d τ p ×ˢ classD1Delta_2 g₁ δ))
      (classD0_2 d τ p ×ˢ classD1Delta_2 g₁ δ)
      (optimalSpectralChar d τ g₀ (pInvOf (f₀, g₀)) B A_tau (trigSeries (cSeqOf (f₀, g₀)))) :=
  unfactored_minimax_helper hτ hf₀ hg₀ ha_sum hb_sum hat_sum hc_sum hA_ser hB_ser hAtau_ser
    hspec hA hP_int hT_int hQ_int hsolve hf_int hg_int
    (fun _ hf ↦ optimality_D0_2 α_f hf₀ hf hf_loew hf_cs (hf_int _ hf))
    (fun _ hg ↦ optimality_D1Delta_2 β hg₀ hg hg1_tr hg_loew hg_cs hγ_bd hγ_cs hbdy
      (hg_int _ hg) (hg_int g₀ hg₀))

/-- Unfactored Theorem 5.1 (`k = 3`): saddle point, least favorability, and minimax robustness
on `classD0_3 ×ˢ classD1Delta_3`. -/
theorem theorem_5_1_unfactored_D0_D1Delta_k3 {ι : Type*} [Countable ι] {d τ : ℕ} (hτ : 0 < τ)
    {p : ι → ℝ} {g₁ : ℝ → HOp ι} {δ : ι → ℝ}
    {B A A_tau : ℝ → HVec ι} {b_seq a_seq a_tau : ℕ → HVec ι}
    {pInvOf : (ℝ → HOp ι) × (ℝ → HOp ι) → ℝ → HOp ι}
    {cSeqOf : (ℝ → HOp ι) × (ℝ → HOp ι) → ℕ → HVec ι}
    {f₀ g₀ : ℝ → HOp ι} {α_f β : ι → ℝ} {γ₂ : ι → ℝ → ℝ}
    (hf₀ : f₀ ∈ classD0_3 d τ p) (hg₀ : g₀ ∈ classD1Delta_3 g₁ δ)
    (ha_sum : Summable fun j ↦ ‖a_seq j‖) (hb_sum : Summable fun j ↦ ‖b_seq j‖)
    (hat_sum : Summable fun j ↦ ‖a_tau j‖)
    (hc_sum : ∀ fg ∈ classD0_3 d τ p ×ˢ classD1Delta_3 g₁ δ, Summable fun j ↦ ‖cSeqOf fg j‖)
    (hA_ser : A = trigSeries a_seq) (hB_ser : B = trigSeries b_seq)
    (hAtau_ser : A_tau = trigSeries a_tau)
    (hspec : ∀ fg ∈ classD0_3 d τ p ×ˢ classD1Delta_3 g₁ δ,
      ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
        (fg.1 ω).IsPositive ∧ (fg.2 ω).IsPositive ∧
        pInvOf fg ω ∘L combinedDensity d fg.1 fg.2 ω = 1 ∧
        combinedDensity d fg.1 fg.2 ω ∘L pInvOf fg ω = 1)
    (hA : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      A_tau ω = (1 - cexp (I * ω * τ)) ^ d • A ω)
    (hP_int : ∀ fg ∈ classD0_3 d τ p ×ˢ classD1Delta_3 g₁ δ,
      IntervalIntegrable (fun ω ↦ ((incWeight d τ ω)⁻¹ : ℂ) • pInvOf fg ω)
        volume (-Real.pi) Real.pi)
    (hT_int : ∀ fg ∈ classD0_3 d τ p ×ˢ classD1Delta_3 g₁ δ,
      IntervalIntegrable (fun ω ↦ ((incWeight d τ ω)⁻¹ : ℂ) • (fg.2 ω ∘L pInvOf fg ω))
        volume (-Real.pi) Real.pi)
    (hQ_int : ∀ fg ∈ classD0_3 d τ p ×ˢ classD1Delta_3 g₁ δ,
      IntervalIntegrable (fun ω ↦ fg.1 ω ∘L pInvOf fg ω ∘L fg.2 ω) volume (-Real.pi) Real.pi)
    (hsolve : ∀ fg ∈ classD0_3 d τ p ×ˢ classD1Delta_3 g₁ δ, ∀ l : ℕ,
      b_seq l - ∑' j : ℕ, tBlock d τ fg.2 (pInvOf fg) l j (a_tau j) =
        ∑' j : ℕ, pBlock d τ (pInvOf fg) l j (cSeqOf fg j))
    (hf_int : ∀ f ∈ classD0_3 d τ p, IntervalIntegrable (fun ω ↦ incWeight d τ ω *
      (spectralPairing (f ω)
        (unfactoredUF d τ g₀ (pInvOf (f₀, g₀)) A_tau (trigSeries (cSeqOf (f₀, g₀))) ω)
        (unfactoredUF d τ g₀ (pInvOf (f₀, g₀)) A_tau (trigSeries (cSeqOf (f₀, g₀))) ω)).re)
      volume (-Real.pi) Real.pi)
    (hg_int : ∀ g ∈ classD1Delta_3 g₁ δ, IntervalIntegrable (fun ω ↦ (spectralPairing (g ω)
      (unfactoredUG d τ f₀ (pInvOf (f₀, g₀)) A (trigSeries (cSeqOf (f₀, g₀))) ω)
      (unfactoredUG d τ f₀ (pInvOf (f₀, g₀)) A (trigSeries (cSeqOf (f₀, g₀))) ω)).re)
      volume (-Real.pi) Real.pi)
    (hbd_f : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ι, α_f k ^ 2 ≤ C)
    (hsum_f : Summable fun k : ι ↦ α_f k ^ 2 * p k)
    (hf_loew : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      let u_f := unfactoredUF d τ g₀ (pInvOf (f₀, g₀)) A_tau (trigSeries (cSeqOf (f₀, g₀))) ω
      LoewnerLe (rankOne ℂ (conjVec u_f) (conjVec u_f)) (diagOp fun k ↦ α_f k ^ 2))
    (hf_cs : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      let u_f := unfactoredUF d τ g₀ (pInvOf (f₀, g₀)) A_tau (trigSeries (cSeqOf (f₀, g₀))) ω
      (diagOp (fun k ↦ α_f k ^ 2) - rankOne ℂ (conjVec u_f) (conjVec u_f)) ∘L f₀ ω = 0)
    (hbd_g : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ι, β k ^ 2 ≤ C)
    (hsum_g : Summable fun k : ι ↦ β k ^ 2 * δ k)
    (hg_loew : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      let u_g := unfactoredUG d τ f₀ (pInvOf (f₀, g₀)) A (trigSeries (cSeqOf (f₀, g₀))) ω
      LoewnerLe (rankOne ℂ (conjVec u_g) (conjVec u_g)) (diagOp fun k ↦ β k ^ 2 * γ₂ k ω))
    (hg_cs : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      let u_g := unfactoredUG d τ f₀ (pInvOf (f₀, g₀)) A (trigSeries (cSeqOf (f₀, g₀))) ω
      (diagOp (fun k ↦ β k ^ 2 * γ₂ k ω) - rankOne ℂ (conjVec u_g) (conjVec u_g)) ∘L g₀ ω = 0)
    (hγ_bd : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), ∀ k : ι, |γ₂ k ω| ≤ 1)
    (hγ_cs : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      ∀ k : ι, γ₂ k ω * (opEntry (g₀ ω - g₁ ω) k k).re = |(opEntry (g₀ ω - g₁ ω) k k).re|)
    (hbdy : ∀ k : ι, β k = 0 ∨ (2 * Real.pi)⁻¹ *
      ∫ ω in (-Real.pi)..Real.pi, |(opEntry (g₀ ω - g₁ ω) k k).re| = δ k) :
    IsSaddlePointOn
      (admissibleCharSet d τ B A (classD0_3 d τ p ×ˢ classD1Delta_3 g₁ δ))
      (classD0_3 d τ p ×ˢ classD1Delta_3 g₁ δ)
      (fun h fg ↦ predictionMSE d τ fg.1 fg.2 B A h)
      (optimalSpectralChar d τ g₀ (pInvOf (f₀, g₀)) B A_tau (trigSeries (cSeqOf (f₀, g₀))))
      (f₀, g₀) ∧
    IsLeastFavorable (fun h fg ↦ predictionMSE d τ fg.1 fg.2 B A h)
      (fun fg ↦ optimalSpectralChar d τ fg.2 (pInvOf fg) B A_tau (trigSeries (cSeqOf fg)))
      (classD0_3 d τ p ×ˢ classD1Delta_3 g₁ δ) (f₀, g₀) ∧
    IsMinimaxRobust (fun h fg ↦ predictionMSE d τ fg.1 fg.2 B A h)
      (admissibleCharSet d τ B A (classD0_3 d τ p ×ˢ classD1Delta_3 g₁ δ))
      (classD0_3 d τ p ×ˢ classD1Delta_3 g₁ δ)
      (optimalSpectralChar d τ g₀ (pInvOf (f₀, g₀)) B A_tau (trigSeries (cSeqOf (f₀, g₀)))) :=
  unfactored_minimax_helper hτ hf₀ hg₀ ha_sum hb_sum hat_sum hc_sum hA_ser hB_ser hAtau_ser
    hspec hA hP_int hT_int hQ_int hsolve hf_int hg_int
    (fun _ hf ↦ optimality_D0_3 α_f hf₀ hf hbd_f hsum_f hf_loew hf_cs (hf_int _ hf))
    (fun _ hg ↦ optimality_D1Delta_3 β hg₀ hg hbd_g hsum_g hg_loew hg_cs hγ_bd hγ_cs hbdy
      (hg_int _ hg) (hg_int g₀ hg₀))

/-- Unfactored Theorem 5.1 (`k = 4`): saddle point, least favorability, and minimax robustness
on `classD0_4 ×ˢ classD1Delta_4`. -/
theorem theorem_5_1_unfactored_D0_D1Delta_k4 {ι : Type*} {d τ : ℕ} (hτ : 0 < τ)
    {B₁ : HOp ι} {p : ℝ} {g₁ : ℝ → HOp ι} {B₂ : HOp ι} {δ : ℝ}
    {B A A_tau : ℝ → HVec ι} {b_seq a_seq a_tau : ℕ → HVec ι}
    {pInvOf : (ℝ → HOp ι) × (ℝ → HOp ι) → ℝ → HOp ι}
    {cSeqOf : (ℝ → HOp ι) × (ℝ → HOp ι) → ℕ → HVec ι}
    {f₀ g₀ : ℝ → HOp ι} {α_f β : ℝ} {γ₂' : ℝ → ℝ}
    (hf₀ : f₀ ∈ classD0_4 d τ B₁ p) (hg₀ : g₀ ∈ classD1Delta_4 g₁ B₂ δ)
    (hg1 : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (g₁ ω).IsPositive ∧ HasFiniteTrace (g₁ ω))
    (ha_sum : Summable fun j ↦ ‖a_seq j‖) (hb_sum : Summable fun j ↦ ‖b_seq j‖)
    (hat_sum : Summable fun j ↦ ‖a_tau j‖)
    (hc_sum : ∀ fg ∈ classD0_4 d τ B₁ p ×ˢ classD1Delta_4 g₁ B₂ δ,
      Summable fun j ↦ ‖cSeqOf fg j‖)
    (hA_ser : A = trigSeries a_seq) (hB_ser : B = trigSeries b_seq)
    (hAtau_ser : A_tau = trigSeries a_tau)
    (hspec : ∀ fg ∈ classD0_4 d τ B₁ p ×ˢ classD1Delta_4 g₁ B₂ δ,
      ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
        (fg.1 ω).IsPositive ∧ (fg.2 ω).IsPositive ∧
        pInvOf fg ω ∘L combinedDensity d fg.1 fg.2 ω = 1 ∧
        combinedDensity d fg.1 fg.2 ω ∘L pInvOf fg ω = 1)
    (hA : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      A_tau ω = (1 - cexp (I * ω * τ)) ^ d • A ω)
    (hP_int : ∀ fg ∈ classD0_4 d τ B₁ p ×ˢ classD1Delta_4 g₁ B₂ δ,
      IntervalIntegrable (fun ω ↦ ((incWeight d τ ω)⁻¹ : ℂ) • pInvOf fg ω)
        volume (-Real.pi) Real.pi)
    (hT_int : ∀ fg ∈ classD0_4 d τ B₁ p ×ˢ classD1Delta_4 g₁ B₂ δ,
      IntervalIntegrable (fun ω ↦ ((incWeight d τ ω)⁻¹ : ℂ) • (fg.2 ω ∘L pInvOf fg ω))
        volume (-Real.pi) Real.pi)
    (hQ_int : ∀ fg ∈ classD0_4 d τ B₁ p ×ˢ classD1Delta_4 g₁ B₂ δ,
      IntervalIntegrable (fun ω ↦ fg.1 ω ∘L pInvOf fg ω ∘L fg.2 ω) volume (-Real.pi) Real.pi)
    (hsolve : ∀ fg ∈ classD0_4 d τ B₁ p ×ˢ classD1Delta_4 g₁ B₂ δ, ∀ l : ℕ,
      b_seq l - ∑' j : ℕ, tBlock d τ fg.2 (pInvOf fg) l j (a_tau j) =
        ∑' j : ℕ, pBlock d τ (pInvOf fg) l j (cSeqOf fg j))
    (hf_int : ∀ f ∈ classD0_4 d τ B₁ p, IntervalIntegrable (fun ω ↦ incWeight d τ ω *
      (spectralPairing (f ω)
        (unfactoredUF d τ g₀ (pInvOf (f₀, g₀)) A_tau (trigSeries (cSeqOf (f₀, g₀))) ω)
        (unfactoredUF d τ g₀ (pInvOf (f₀, g₀)) A_tau (trigSeries (cSeqOf (f₀, g₀))) ω)).re)
      volume (-Real.pi) Real.pi)
    (hg_int : ∀ g ∈ classD1Delta_4 g₁ B₂ δ, IntervalIntegrable (fun ω ↦ (spectralPairing (g ω)
      (unfactoredUG d τ f₀ (pInvOf (f₀, g₀)) A (trigSeries (cSeqOf (f₀, g₀))) ω)
      (unfactoredUG d τ f₀ (pInvOf (f₀, g₀)) A (trigSeries (cSeqOf (f₀, g₀))) ω)).re)
      volume (-Real.pi) Real.pi)
    (hf_loew : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      let u_f := unfactoredUF d τ g₀ (pInvOf (f₀, g₀)) A_tau (trigSeries (cSeqOf (f₀, g₀))) ω
      LoewnerLe (rankOne ℂ (conjVec u_f) (conjVec u_f)) (((α_f ^ 2 : ℝ) : ℂ) • B₁))
    (hf_cs : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      let u_f := unfactoredUF d τ g₀ (pInvOf (f₀, g₀)) A_tau (trigSeries (cSeqOf (f₀, g₀))) ω
      (((α_f ^ 2 : ℝ) : ℂ) • B₁ - rankOne ℂ (conjVec u_f) (conjVec u_f)) ∘L f₀ ω = 0)
    (hg_loew : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      let u_g := unfactoredUG d τ f₀ (pInvOf (f₀, g₀)) A (trigSeries (cSeqOf (f₀, g₀))) ω
      LoewnerLe (rankOne ℂ (conjVec u_g) (conjVec u_g)) (((β ^ 2 * γ₂' ω : ℝ) : ℂ) • B₂))
    (hg_cs : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      let u_g := unfactoredUG d τ f₀ (pInvOf (f₀, g₀)) A (trigSeries (cSeqOf (f₀, g₀))) ω
      (((β ^ 2 * γ₂' ω : ℝ) : ℂ) • B₂ - rankOne ℂ (conjVec u_g) (conjVec u_g)) ∘L g₀ ω = 0)
    (hγ_bd : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), |γ₂' ω| ≤ 1)
    (hγ_cs : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      γ₂' ω * opInner B₂ (g₀ ω - g₁ ω) = |opInner B₂ (g₀ ω - g₁ ω)|)
    (hbdy : β = 0 ∨ (2 * Real.pi)⁻¹ *
      ∫ ω in (-Real.pi)..Real.pi, |opInner B₂ (g₀ ω - g₁ ω)| = δ) :
    IsSaddlePointOn
      (admissibleCharSet d τ B A (classD0_4 d τ B₁ p ×ˢ classD1Delta_4 g₁ B₂ δ))
      (classD0_4 d τ B₁ p ×ˢ classD1Delta_4 g₁ B₂ δ)
      (fun h fg ↦ predictionMSE d τ fg.1 fg.2 B A h)
      (optimalSpectralChar d τ g₀ (pInvOf (f₀, g₀)) B A_tau (trigSeries (cSeqOf (f₀, g₀))))
      (f₀, g₀) ∧
    IsLeastFavorable (fun h fg ↦ predictionMSE d τ fg.1 fg.2 B A h)
      (fun fg ↦ optimalSpectralChar d τ fg.2 (pInvOf fg) B A_tau (trigSeries (cSeqOf fg)))
      (classD0_4 d τ B₁ p ×ˢ classD1Delta_4 g₁ B₂ δ) (f₀, g₀) ∧
    IsMinimaxRobust (fun h fg ↦ predictionMSE d τ fg.1 fg.2 B A h)
      (admissibleCharSet d τ B A (classD0_4 d τ B₁ p ×ˢ classD1Delta_4 g₁ B₂ δ))
      (classD0_4 d τ B₁ p ×ˢ classD1Delta_4 g₁ B₂ δ)
      (optimalSpectralChar d τ g₀ (pInvOf (f₀, g₀)) B A_tau (trigSeries (cSeqOf (f₀, g₀)))) :=
  unfactored_minimax_helper hτ hf₀ hg₀ ha_sum hb_sum hat_sum hc_sum hA_ser hB_ser hAtau_ser
    hspec hA hP_int hT_int hQ_int hsolve hf_int hg_int
    (fun _ hf ↦ optimality_D0_4 α_f hf₀ hf hf_loew hf_cs (hf_int _ hf))
    (fun _ hg ↦ optimality_D1Delta_4 β hg₀ hg hg1 hg_loew hg_cs hγ_bd hγ_cs hbdy
      (hg_int _ hg) (hg_int g₀ hg₀))

end Papers.arxiv_2401_08642
