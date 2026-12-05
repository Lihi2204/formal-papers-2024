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

public import Papers.arxiv_2401_08642.MinimaxClassesDEpsDVU

/-!
# Unfactored Minimax-Robust Prediction in `D_ε^k × D_V^{Uk}` (Theorem 5.4)

Formalizes unfactored Theorem 5.4 (`\label{set2_e_n_c}`, `main.tex` L2030–2037) of Maksym Luz and
Mikhail Moklyachuk, *Prediction problem for continuous time stochastic processes with periodically
correlated increments observed with noise*, `arXiv:2401.08642v1`, for the four classes
`D_ε^k × D_V^{Uk}` (`k = 1, 2, 3, 4`) under standard Lean axioms.

## Main declarations

- `theorem_5_4_unfactored_DEps_DVU_k1`
- `theorem_5_4_unfactored_DEps_DVU_k2`
- `theorem_5_4_unfactored_DEps_DVU_k3`
- `theorem_5_4_unfactored_DEps_DVU_k4`

## Source correspondence

Cites `main.tex` (`arXiv:2401.08642v1`): Section 5.2 Theorem 5.4
(L2030–2037) and KKT optimality conditions `\eqref{eq_5_1f_e_n_c}`–`\eqref{eq_4_4g_e_n_c}`
(L1872–2023).
-/

public section

noncomputable section

namespace Papers.arxiv_2401_08642

open MeasureTheory Complex Filter InnerProductSpace
open scoped ComplexConjugate Topology

private abbrev Iocπ : Measure ℝ := volume.restrict (Set.Ioc (-Real.pi) Real.pi)

/-- Unfactored Theorem 5.4 (`k = 1`): saddle point, least favorability, and minimax robustness
on `classDEps_1 ×ˢ classDVU_1`. -/
theorem theorem_5_4_unfactored_DEps_DVU_k1 {ι : Type*} {d τ : ℕ} (hτ : 0 < τ) {ε : ℝ}
    (hε : 0 ≤ ε) {f₁ : ℝ → HOp ι} {P : HOp ι} {V U : ℝ → HOp ι} {Q : HOp ι}
    {B A A_tau : ℝ → HVec ι} {b_seq a_seq a_tau : ℕ → HVec ι}
    {pInvOf : (ℝ → HOp ι) × (ℝ → HOp ι) → ℝ → HOp ι}
    {cSeqOf : (ℝ → HOp ι) × (ℝ → HOp ι) → ℕ → HVec ι}
    {f₀ g₀ : ℝ → HOp ι} {α_f β : HVec ι} {Γ Γ₁ Γ₂ : ℝ → HOp ι}
    (hf₀ : f₀ ∈ classDEps_1 d τ ε f₁ P) (hg₀ : g₀ ∈ classDVU_1 V U Q)
    (hTr_V : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), HasFiniteTrace (V ω))
    (hTr_U : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), HasFiniteTrace (U ω))
    (ha_sum : Summable fun j ↦ ‖a_seq j‖) (hb_sum : Summable fun j ↦ ‖b_seq j‖)
    (hat_sum : Summable fun j ↦ ‖a_tau j‖)
    (hc_sum : ∀ fg ∈ classDEps_1 d τ ε f₁ P ×ˢ classDVU_1 V U Q, Summable fun j ↦ ‖cSeqOf fg j‖)
    (hA_ser : A = trigSeries a_seq) (hB_ser : B = trigSeries b_seq)
    (hAtau_ser : A_tau = trigSeries a_tau)
    (hspec : ∀ fg ∈ classDEps_1 d τ ε f₁ P ×ˢ classDVU_1 V U Q,
      ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
        (fg.1 ω).IsPositive ∧ (fg.2 ω).IsPositive ∧
        pInvOf fg ω ∘L combinedDensity d fg.1 fg.2 ω = 1 ∧
        combinedDensity d fg.1 fg.2 ω ∘L pInvOf fg ω = 1)
    (hA : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      A_tau ω = (1 - cexp (I * ω * τ)) ^ d • A ω)
    (hP_int : ∀ fg ∈ classDEps_1 d τ ε f₁ P ×ˢ classDVU_1 V U Q,
      IntervalIntegrable (fun ω ↦ ((incWeight d τ ω)⁻¹ : ℂ) • pInvOf fg ω)
        volume (-Real.pi) Real.pi)
    (hT_int : ∀ fg ∈ classDEps_1 d τ ε f₁ P ×ˢ classDVU_1 V U Q,
      IntervalIntegrable (fun ω ↦ ((incWeight d τ ω)⁻¹ : ℂ) • (fg.2 ω ∘L pInvOf fg ω))
        volume (-Real.pi) Real.pi)
    (hQ_int : ∀ fg ∈ classDEps_1 d τ ε f₁ P ×ˢ classDVU_1 V U Q,
      IntervalIntegrable (fun ω ↦ fg.1 ω ∘L pInvOf fg ω ∘L fg.2 ω) volume (-Real.pi) Real.pi)
    (hsolve : ∀ fg ∈ classDEps_1 d τ ε f₁ P ×ˢ classDVU_1 V U Q, ∀ l : ℕ,
      b_seq l - ∑' j : ℕ, tBlock d τ fg.2 (pInvOf fg) l j (a_tau j) =
        ∑' j : ℕ, pBlock d τ (pInvOf fg) l j (cSeqOf fg j))
    (hf_int : ∀ f ∈ classDEps_1 d τ ε f₁ P, IntervalIntegrable (fun ω ↦ incWeight d τ ω *
      (spectralPairing (f ω)
        (unfactoredUF d τ g₀ (pInvOf (f₀, g₀)) A_tau (trigSeries (cSeqOf (f₀, g₀))) ω)
        (unfactoredUF d τ g₀ (pInvOf (f₀, g₀)) A_tau (trigSeries (cSeqOf (f₀, g₀))) ω)).re)
      volume (-Real.pi) Real.pi)
    (hg_int : ∀ g ∈ classDVU_1 V U Q, IntervalIntegrable (fun ω ↦ (spectralPairing (g ω)
      (unfactoredUG d τ f₀ (pInvOf (f₀, g₀)) A (trigSeries (cSeqOf (f₀, g₀))) ω)
      (unfactoredUG d τ f₀ (pInvOf (f₀, g₀)) A (trigSeries (cSeqOf (f₀, g₀))) ω)).re)
      volume (-Real.pi) Real.pi)
    (hRf_eq : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      let u_f := unfactoredUF d τ g₀ (pInvOf (f₀, g₀)) A_tau (trigSeries (cSeqOf (f₀, g₀))) ω
      rankOne ℂ (conjVec u_f) (conjVec u_f) = rankOne ℂ (conjVec α_f) (conjVec α_f) + Γ ω)
    (hΓ_neg : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), (-Γ ω).IsPositive)
    (hΓ_cs : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      Γ ω ∘L (f₀ ω - ((1 - ε : ℝ) : ℂ) • f₁ ω) = 0)
    (hRg_eq : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      let u_g := unfactoredUG d τ f₀ (pInvOf (f₀, g₀)) A (trigSeries (cSeqOf (f₀, g₀))) ω
      rankOne ℂ (conjVec u_g) (conjVec u_g) = rankOne ℂ (conjVec β) (conjVec β) + Γ₁ ω + Γ₂ ω)
    (hΓ₁_neg : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), (-Γ₁ ω).IsPositive)
    (hΓ₂_pos : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), (Γ₂ ω).IsPositive)
    (hΓ₁_cs : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), Γ₁ ω ∘L (g₀ ω - V ω) = 0)
    (hΓ₂_cs : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), Γ₂ ω ∘L (U ω - g₀ ω) = 0) :
    IsSaddlePointOn
      (admissibleCharSet d τ B A (classDEps_1 d τ ε f₁ P ×ˢ classDVU_1 V U Q))
      (classDEps_1 d τ ε f₁ P ×ˢ classDVU_1 V U Q)
      (fun h fg ↦ predictionMSE d τ fg.1 fg.2 B A h)
      (optimalSpectralChar d τ g₀ (pInvOf (f₀, g₀)) B A_tau (trigSeries (cSeqOf (f₀, g₀))))
      (f₀, g₀) ∧
    IsLeastFavorable (fun h fg ↦ predictionMSE d τ fg.1 fg.2 B A h)
      (fun fg ↦ optimalSpectralChar d τ fg.2 (pInvOf fg) B A_tau (trigSeries (cSeqOf fg)))
      (classDEps_1 d τ ε f₁ P ×ˢ classDVU_1 V U Q) (f₀, g₀) ∧
    IsMinimaxRobust (fun h fg ↦ predictionMSE d τ fg.1 fg.2 B A h)
      (admissibleCharSet d τ B A (classDEps_1 d τ ε f₁ P ×ˢ classDVU_1 V U Q))
      (classDEps_1 d τ ε f₁ P ×ˢ classDVU_1 V U Q)
      (optimalSpectralChar d τ g₀ (pInvOf (f₀, g₀)) B A_tau (trigSeries (cSeqOf (f₀, g₀)))) :=
  unfactored_minimax_helper hτ hf₀ hg₀ ha_sum hb_sum hat_sum hc_sum hA_ser hB_ser hAtau_ser
    hspec hA hP_int hT_int hQ_int hsolve hf_int hg_int
    (fun _ hf ↦ optimality_DEps_1 hε hf₀ hf (hf_int f₀ hf₀) (hf_int _ hf) hRf_eq hΓ_neg hΓ_cs)
    (fun _ hg ↦ optimality_DVU_1 hg₀ hg hTr_V hTr_U (hg_int g₀ hg₀) (hg_int _ hg)
      hRg_eq hΓ₁_neg hΓ₂_pos hΓ₁_cs hΓ₂_cs)

/-- Unfactored Theorem 5.4 (`k = 2`): saddle point, least favorability, and minimax robustness
on `classDEps_2 ×ˢ classDVU_2`. -/
theorem theorem_5_4_unfactored_DEps_DVU_k2 {ι : Type*} {d τ : ℕ} (hτ : 0 < τ) {ε : ℝ}
    (hε : 0 ≤ ε) {f₁ : ℝ → HOp ι} {p : ℝ} {V U : ℝ → HOp ι} {q : ℝ}
    {B A A_tau : ℝ → HVec ι} {b_seq a_seq a_tau : ℕ → HVec ι}
    {pInvOf : (ℝ → HOp ι) × (ℝ → HOp ι) → ℝ → HOp ι}
    {cSeqOf : (ℝ → HOp ι) × (ℝ → HOp ι) → ℕ → HVec ι}
    {f₀ g₀ : ℝ → HOp ι} {α_f β : ℝ} {γ γ₁ γ₂ : ℝ → ℝ}
    (hf₀ : f₀ ∈ classDEps_2 d τ ε f₁ p) (hg₀ : g₀ ∈ classDVU_2 V U q)
    (ha_sum : Summable fun j ↦ ‖a_seq j‖) (hb_sum : Summable fun j ↦ ‖b_seq j‖)
    (hat_sum : Summable fun j ↦ ‖a_tau j‖)
    (hc_sum : ∀ fg ∈ classDEps_2 d τ ε f₁ p ×ˢ classDVU_2 V U q, Summable fun j ↦ ‖cSeqOf fg j‖)
    (hA_ser : A = trigSeries a_seq) (hB_ser : B = trigSeries b_seq)
    (hAtau_ser : A_tau = trigSeries a_tau)
    (hspec : ∀ fg ∈ classDEps_2 d τ ε f₁ p ×ˢ classDVU_2 V U q,
      ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
        (fg.1 ω).IsPositive ∧ (fg.2 ω).IsPositive ∧
        pInvOf fg ω ∘L combinedDensity d fg.1 fg.2 ω = 1 ∧
        combinedDensity d fg.1 fg.2 ω ∘L pInvOf fg ω = 1)
    (hA : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      A_tau ω = (1 - cexp (I * ω * τ)) ^ d • A ω)
    (hP_int : ∀ fg ∈ classDEps_2 d τ ε f₁ p ×ˢ classDVU_2 V U q,
      IntervalIntegrable (fun ω ↦ ((incWeight d τ ω)⁻¹ : ℂ) • pInvOf fg ω)
        volume (-Real.pi) Real.pi)
    (hT_int : ∀ fg ∈ classDEps_2 d τ ε f₁ p ×ˢ classDVU_2 V U q,
      IntervalIntegrable (fun ω ↦ ((incWeight d τ ω)⁻¹ : ℂ) • (fg.2 ω ∘L pInvOf fg ω))
        volume (-Real.pi) Real.pi)
    (hQ_int : ∀ fg ∈ classDEps_2 d τ ε f₁ p ×ˢ classDVU_2 V U q,
      IntervalIntegrable (fun ω ↦ fg.1 ω ∘L pInvOf fg ω ∘L fg.2 ω) volume (-Real.pi) Real.pi)
    (hsolve : ∀ fg ∈ classDEps_2 d τ ε f₁ p ×ˢ classDVU_2 V U q, ∀ l : ℕ,
      b_seq l - ∑' j : ℕ, tBlock d τ fg.2 (pInvOf fg) l j (a_tau j) =
        ∑' j : ℕ, pBlock d τ (pInvOf fg) l j (cSeqOf fg j))
    (hf_int : ∀ f ∈ classDEps_2 d τ ε f₁ p, IntervalIntegrable (fun ω ↦ incWeight d τ ω *
      (spectralPairing (f ω)
        (unfactoredUF d τ g₀ (pInvOf (f₀, g₀)) A_tau (trigSeries (cSeqOf (f₀, g₀))) ω)
        (unfactoredUF d τ g₀ (pInvOf (f₀, g₀)) A_tau (trigSeries (cSeqOf (f₀, g₀))) ω)).re)
      volume (-Real.pi) Real.pi)
    (hg_int : ∀ g ∈ classDVU_2 V U q, IntervalIntegrable (fun ω ↦ (spectralPairing (g ω)
      (unfactoredUG d τ f₀ (pInvOf (f₀, g₀)) A (trigSeries (cSeqOf (f₀, g₀))) ω)
      (unfactoredUG d τ f₀ (pInvOf (f₀, g₀)) A (trigSeries (cSeqOf (f₀, g₀))) ω)).re)
      volume (-Real.pi) Real.pi)
    (hf_loew : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      let u_f := unfactoredUF d τ g₀ (pInvOf (f₀, g₀)) A_tau (trigSeries (cSeqOf (f₀, g₀))) ω
      LoewnerLe (rankOne ℂ (conjVec u_f) (conjVec u_f)) (((α_f ^ 2 + γ ω : ℝ) : ℂ) • 1))
    (hf_cs_op : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      let u_f := unfactoredUF d τ g₀ (pInvOf (f₀, g₀)) A_tau (trigSeries (cSeqOf (f₀, g₀))) ω
      (((α_f ^ 2 + γ ω : ℝ) : ℂ) • (1 : HOp ι) - rankOne ℂ (conjVec u_f) (conjVec u_f)) ∘L
        f₀ ω = 0)
    (hγ_nonpos : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), γ ω ≤ 0)
    (hγ_cs : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      γ ω * (opTrace (f₀ ω) - (1 - ε) * opTrace (f₁ ω)) = 0)
    (hg_loew : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      let u_g := unfactoredUG d τ f₀ (pInvOf (f₀, g₀)) A (trigSeries (cSeqOf (f₀, g₀))) ω
      LoewnerLe (rankOne ℂ (conjVec u_g) (conjVec u_g))
        (((β ^ 2 + γ₁ ω + γ₂ ω : ℝ) : ℂ) • 1))
    (hg_cs_op : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      let u_g := unfactoredUG d τ f₀ (pInvOf (f₀, g₀)) A (trigSeries (cSeqOf (f₀, g₀))) ω
      (((β ^ 2 + γ₁ ω + γ₂ ω : ℝ) : ℂ) • (1 : HOp ι) -
        rankOne ℂ (conjVec u_g) (conjVec u_g)) ∘L g₀ ω = 0)
    (hγ₁_nonpos : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), γ₁ ω ≤ 0)
    (hγ₁_cs : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      γ₁ ω * (opTrace (g₀ ω) - opTrace (V ω)) = 0)
    (hγ₂_nonneg : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), 0 ≤ γ₂ ω)
    (hγ₂_cs : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      γ₂ ω * (opTrace (U ω) - opTrace (g₀ ω)) = 0) :
    IsSaddlePointOn
      (admissibleCharSet d τ B A (classDEps_2 d τ ε f₁ p ×ˢ classDVU_2 V U q))
      (classDEps_2 d τ ε f₁ p ×ˢ classDVU_2 V U q)
      (fun h fg ↦ predictionMSE d τ fg.1 fg.2 B A h)
      (optimalSpectralChar d τ g₀ (pInvOf (f₀, g₀)) B A_tau (trigSeries (cSeqOf (f₀, g₀))))
      (f₀, g₀) ∧
    IsLeastFavorable (fun h fg ↦ predictionMSE d τ fg.1 fg.2 B A h)
      (fun fg ↦ optimalSpectralChar d τ fg.2 (pInvOf fg) B A_tau (trigSeries (cSeqOf fg)))
      (classDEps_2 d τ ε f₁ p ×ˢ classDVU_2 V U q) (f₀, g₀) ∧
    IsMinimaxRobust (fun h fg ↦ predictionMSE d τ fg.1 fg.2 B A h)
      (admissibleCharSet d τ B A (classDEps_2 d τ ε f₁ p ×ˢ classDVU_2 V U q))
      (classDEps_2 d τ ε f₁ p ×ˢ classDVU_2 V U q)
      (optimalSpectralChar d τ g₀ (pInvOf (f₀, g₀)) B A_tau (trigSeries (cSeqOf (f₀, g₀)))) :=
  unfactored_minimax_helper hτ hf₀ hg₀ ha_sum hb_sum hat_sum hc_sum hA_ser hB_ser hAtau_ser
    hspec hA hP_int hT_int hQ_int hsolve hf_int hg_int
    (fun _ hf ↦ optimality_DEps_2 hε hf₀ hf (hf_int f₀ hf₀) (hf_int _ hf)
      hf_loew hf_cs_op hγ_nonpos hγ_cs)
    (fun _ hg ↦ optimality_DVU_2 hg₀ hg (hg_int g₀ hg₀) (hg_int _ hg)
      hg_loew hg_cs_op hγ₁_nonpos hγ₁_cs hγ₂_nonneg hγ₂_cs)

/-- Unfactored Theorem 5.4 (`k = 3`): saddle point, least favorability, and minimax robustness
on `classDEps_3 ×ˢ classDVU_3`. -/
theorem theorem_5_4_unfactored_DEps_DVU_k3 {ι : Type*} [Countable ι] {d τ : ℕ} (hτ : 0 < τ)
    {ε : ℝ} (hε : 0 ≤ ε) {f₁ : ℝ → HOp ι} {p : ι → ℝ} {V U : ℝ → HOp ι} {q : ι → ℝ}
    {B A A_tau : ℝ → HVec ι} {b_seq a_seq a_tau : ℕ → HVec ι}
    {pInvOf : (ℝ → HOp ι) × (ℝ → HOp ι) → ℝ → HOp ι}
    {cSeqOf : (ℝ → HOp ι) × (ℝ → HOp ι) → ℕ → HVec ι}
    {f₀ g₀ : ℝ → HOp ι} {α_f β : ι → ℝ} {γ γ₁ γ₂ : ι → ℝ → ℝ}
    (hf₀ : f₀ ∈ classDEps_3 d τ ε f₁ p) (hg₀ : g₀ ∈ classDVU_3 V U q)
    (hp_sum : Summable p) (hq_sum : Summable q)
    (hsum_f : Summable fun k ↦ α_f k ^ 2 * p k) (hsum_g : Summable fun k ↦ β k ^ 2 * q k)
    (ha_sum : Summable fun j ↦ ‖a_seq j‖) (hb_sum : Summable fun j ↦ ‖b_seq j‖)
    (hat_sum : Summable fun j ↦ ‖a_tau j‖)
    (hc_sum : ∀ fg ∈ classDEps_3 d τ ε f₁ p ×ˢ classDVU_3 V U q, Summable fun j ↦ ‖cSeqOf fg j‖)
    (hA_ser : A = trigSeries a_seq) (hB_ser : B = trigSeries b_seq)
    (hAtau_ser : A_tau = trigSeries a_tau)
    (hspec : ∀ fg ∈ classDEps_3 d τ ε f₁ p ×ˢ classDVU_3 V U q,
      ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
        (fg.1 ω).IsPositive ∧ (fg.2 ω).IsPositive ∧
        pInvOf fg ω ∘L combinedDensity d fg.1 fg.2 ω = 1 ∧
        combinedDensity d fg.1 fg.2 ω ∘L pInvOf fg ω = 1)
    (hA : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      A_tau ω = (1 - cexp (I * ω * τ)) ^ d • A ω)
    (hP_int : ∀ fg ∈ classDEps_3 d τ ε f₁ p ×ˢ classDVU_3 V U q,
      IntervalIntegrable (fun ω ↦ ((incWeight d τ ω)⁻¹ : ℂ) • pInvOf fg ω)
        volume (-Real.pi) Real.pi)
    (hT_int : ∀ fg ∈ classDEps_3 d τ ε f₁ p ×ˢ classDVU_3 V U q,
      IntervalIntegrable (fun ω ↦ ((incWeight d τ ω)⁻¹ : ℂ) • (fg.2 ω ∘L pInvOf fg ω))
        volume (-Real.pi) Real.pi)
    (hQ_int : ∀ fg ∈ classDEps_3 d τ ε f₁ p ×ˢ classDVU_3 V U q,
      IntervalIntegrable (fun ω ↦ fg.1 ω ∘L pInvOf fg ω ∘L fg.2 ω) volume (-Real.pi) Real.pi)
    (hsolve : ∀ fg ∈ classDEps_3 d τ ε f₁ p ×ˢ classDVU_3 V U q, ∀ l : ℕ,
      b_seq l - ∑' j : ℕ, tBlock d τ fg.2 (pInvOf fg) l j (a_tau j) =
        ∑' j : ℕ, pBlock d τ (pInvOf fg) l j (cSeqOf fg j))
    (hf_int : ∀ f ∈ classDEps_3 d τ ε f₁ p, IntervalIntegrable (fun ω ↦ incWeight d τ ω *
      (spectralPairing (f ω)
        (unfactoredUF d τ g₀ (pInvOf (f₀, g₀)) A_tau (trigSeries (cSeqOf (f₀, g₀))) ω)
        (unfactoredUF d τ g₀ (pInvOf (f₀, g₀)) A_tau (trigSeries (cSeqOf (f₀, g₀))) ω)).re)
      volume (-Real.pi) Real.pi)
    (hg_int : ∀ g ∈ classDVU_3 V U q, IntervalIntegrable (fun ω ↦ (spectralPairing (g ω)
      (unfactoredUG d τ f₀ (pInvOf (f₀, g₀)) A (trigSeries (cSeqOf (f₀, g₀))) ω)
      (unfactoredUG d τ f₀ (pInvOf (f₀, g₀)) A (trigSeries (cSeqOf (f₀, g₀))) ω)).re)
      volume (-Real.pi) Real.pi)
    (hbd_f : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ι, |α_f k ^ 2 + γ k ω| ≤ C)
    (hf_loew : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      let u_f := unfactoredUF d τ g₀ (pInvOf (f₀, g₀)) A_tau (trigSeries (cSeqOf (f₀, g₀))) ω
      LoewnerLe (rankOne ℂ (conjVec u_f) (conjVec u_f)) (diagOp fun k ↦ α_f k ^ 2 + γ k ω))
    (hf_cs_op : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      let u_f := unfactoredUF d τ g₀ (pInvOf (f₀, g₀)) A_tau (trigSeries (cSeqOf (f₀, g₀))) ω
      (diagOp (fun k ↦ α_f k ^ 2 + γ k ω) - rankOne ℂ (conjVec u_f) (conjVec u_f)) ∘L f₀ ω = 0)
    (hγ_nonpos : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), ∀ k : ι, γ k ω ≤ 0)
    (hγ_cs : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      ∀ k : ι, γ k ω * ((opEntry (f₀ ω) k k).re - (1 - ε) * (opEntry (f₁ ω) k k).re) = 0)
    (hbd_g : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ι, |β k ^ 2 + γ₁ k ω + γ₂ k ω| ≤ C)
    (hg_loew : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      let u_g := unfactoredUG d τ f₀ (pInvOf (f₀, g₀)) A (trigSeries (cSeqOf (f₀, g₀))) ω
      LoewnerLe (rankOne ℂ (conjVec u_g) (conjVec u_g))
        (diagOp fun k ↦ β k ^ 2 + γ₁ k ω + γ₂ k ω))
    (hg_cs_op : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      let u_g := unfactoredUG d τ f₀ (pInvOf (f₀, g₀)) A (trigSeries (cSeqOf (f₀, g₀))) ω
      (diagOp (fun k ↦ β k ^ 2 + γ₁ k ω + γ₂ k ω) -
        rankOne ℂ (conjVec u_g) (conjVec u_g)) ∘L g₀ ω = 0)
    (hγ₁_nonpos : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), ∀ k : ι, γ₁ k ω ≤ 0)
    (hγ₁_cs : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      ∀ k : ι, γ₁ k ω * ((opEntry (g₀ ω) k k).re - (opEntry (V ω) k k).re) = 0)
    (hγ₂_nonneg : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), ∀ k : ι, 0 ≤ γ₂ k ω)
    (hγ₂_cs : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      ∀ k : ι, γ₂ k ω * ((opEntry (U ω) k k).re - (opEntry (g₀ ω) k k).re) = 0) :
    IsSaddlePointOn
      (admissibleCharSet d τ B A (classDEps_3 d τ ε f₁ p ×ˢ classDVU_3 V U q))
      (classDEps_3 d τ ε f₁ p ×ˢ classDVU_3 V U q)
      (fun h fg ↦ predictionMSE d τ fg.1 fg.2 B A h)
      (optimalSpectralChar d τ g₀ (pInvOf (f₀, g₀)) B A_tau (trigSeries (cSeqOf (f₀, g₀))))
      (f₀, g₀) ∧
    IsLeastFavorable (fun h fg ↦ predictionMSE d τ fg.1 fg.2 B A h)
      (fun fg ↦ optimalSpectralChar d τ fg.2 (pInvOf fg) B A_tau (trigSeries (cSeqOf fg)))
      (classDEps_3 d τ ε f₁ p ×ˢ classDVU_3 V U q) (f₀, g₀) ∧
    IsMinimaxRobust (fun h fg ↦ predictionMSE d τ fg.1 fg.2 B A h)
      (admissibleCharSet d τ B A (classDEps_3 d τ ε f₁ p ×ˢ classDVU_3 V U q))
      (classDEps_3 d τ ε f₁ p ×ˢ classDVU_3 V U q)
      (optimalSpectralChar d τ g₀ (pInvOf (f₀, g₀)) B A_tau (trigSeries (cSeqOf (f₀, g₀)))) :=
  unfactored_minimax_helper hτ hf₀ hg₀ ha_sum hb_sum hat_sum hc_sum hA_ser hB_ser hAtau_ser
    hspec hA hP_int hT_int hQ_int hsolve hf_int hg_int
    (fun _ hf ↦ optimality_DEps_3 hτ hε hf₀ hf (ae_hasFiniteTrace_of_mem_classDEps_3 hτ hp_sum
      hf₀) (ae_hasFiniteTrace_of_mem_classDEps_3 hτ hp_sum hf) (hf_int f₀ hf₀) (hf_int _ hf) hbd_f
      hf_loew hf_cs_op hγ_nonpos hγ_cs hsum_f)
    (fun _ hg ↦ optimality_DVU_3 hg₀ hg (ae_hasFiniteTrace_of_mem_classDVU_3 hq_sum hg₀)
      (ae_hasFiniteTrace_of_mem_classDVU_3 hq_sum hg) (hg_int g₀ hg₀) (hg_int _ hg) hbd_g hg_loew
      hg_cs_op hγ₁_nonpos hγ₁_cs hγ₂_nonneg hγ₂_cs hsum_g)

/-- Unfactored Theorem 5.4 (`k = 4`): saddle point, least favorability, and minimax robustness
on `classDEps_4 ×ˢ classDVU_4`. -/
theorem theorem_5_4_unfactored_DEps_DVU_k4 {ι : Type*} {d τ : ℕ} (hτ : 0 < τ) {ε : ℝ}
    (hε : 0 ≤ ε) {f₁ : ℝ → HOp ι} {B₁ : HOp ι} {p : ℝ} {V U : ℝ → HOp ι} {B₂ : HOp ι}
    {q : ℝ} {B A A_tau : ℝ → HVec ι} {b_seq a_seq a_tau : ℕ → HVec ι}
    {pInvOf : (ℝ → HOp ι) × (ℝ → HOp ι) → ℝ → HOp ι}
    {cSeqOf : (ℝ → HOp ι) × (ℝ → HOp ι) → ℕ → HVec ι}
    {f₀ g₀ : ℝ → HOp ι} {α_f β : ℝ} {γ' γ₁' γ₂' : ℝ → ℝ}
    (hB₁ : B₁.IsPositive)
    (hf₀ : f₀ ∈ classDEps_4 d τ ε f₁ B₁ p) (hg₀ : g₀ ∈ classDVU_4 V U B₂ q)
    (ha_sum : Summable fun j ↦ ‖a_seq j‖) (hb_sum : Summable fun j ↦ ‖b_seq j‖)
    (hat_sum : Summable fun j ↦ ‖a_tau j‖)
    (hc_sum : ∀ fg ∈ classDEps_4 d τ ε f₁ B₁ p ×ˢ classDVU_4 V U B₂ q,
      Summable fun j ↦ ‖cSeqOf fg j‖)
    (hA_ser : A = trigSeries a_seq) (hB_ser : B = trigSeries b_seq)
    (hAtau_ser : A_tau = trigSeries a_tau)
    (hspec : ∀ fg ∈ classDEps_4 d τ ε f₁ B₁ p ×ˢ classDVU_4 V U B₂ q,
      ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
        (fg.1 ω).IsPositive ∧ (fg.2 ω).IsPositive ∧
        pInvOf fg ω ∘L combinedDensity d fg.1 fg.2 ω = 1 ∧
        combinedDensity d fg.1 fg.2 ω ∘L pInvOf fg ω = 1)
    (hA : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      A_tau ω = (1 - cexp (I * ω * τ)) ^ d • A ω)
    (hP_int : ∀ fg ∈ classDEps_4 d τ ε f₁ B₁ p ×ˢ classDVU_4 V U B₂ q,
      IntervalIntegrable (fun ω ↦ ((incWeight d τ ω)⁻¹ : ℂ) • pInvOf fg ω)
        volume (-Real.pi) Real.pi)
    (hT_int : ∀ fg ∈ classDEps_4 d τ ε f₁ B₁ p ×ˢ classDVU_4 V U B₂ q,
      IntervalIntegrable (fun ω ↦ ((incWeight d τ ω)⁻¹ : ℂ) • (fg.2 ω ∘L pInvOf fg ω))
        volume (-Real.pi) Real.pi)
    (hQ_int : ∀ fg ∈ classDEps_4 d τ ε f₁ B₁ p ×ˢ classDVU_4 V U B₂ q,
      IntervalIntegrable (fun ω ↦ fg.1 ω ∘L pInvOf fg ω ∘L fg.2 ω) volume (-Real.pi) Real.pi)
    (hsolve : ∀ fg ∈ classDEps_4 d τ ε f₁ B₁ p ×ˢ classDVU_4 V U B₂ q, ∀ l : ℕ,
      b_seq l - ∑' j : ℕ, tBlock d τ fg.2 (pInvOf fg) l j (a_tau j) =
        ∑' j : ℕ, pBlock d τ (pInvOf fg) l j (cSeqOf fg j))
    (hf_int : ∀ f ∈ classDEps_4 d τ ε f₁ B₁ p, IntervalIntegrable (fun ω ↦ incWeight d τ ω *
      (spectralPairing (f ω)
        (unfactoredUF d τ g₀ (pInvOf (f₀, g₀)) A_tau (trigSeries (cSeqOf (f₀, g₀))) ω)
        (unfactoredUF d τ g₀ (pInvOf (f₀, g₀)) A_tau (trigSeries (cSeqOf (f₀, g₀))) ω)).re)
      volume (-Real.pi) Real.pi)
    (hg_int : ∀ g ∈ classDVU_4 V U B₂ q, IntervalIntegrable (fun ω ↦ (spectralPairing (g ω)
      (unfactoredUG d τ f₀ (pInvOf (f₀, g₀)) A (trigSeries (cSeqOf (f₀, g₀))) ω)
      (unfactoredUG d τ f₀ (pInvOf (f₀, g₀)) A (trigSeries (cSeqOf (f₀, g₀))) ω)).re)
      volume (-Real.pi) Real.pi)
    (hf_loew : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      let u_f := unfactoredUF d τ g₀ (pInvOf (f₀, g₀)) A_tau (trigSeries (cSeqOf (f₀, g₀))) ω
      LoewnerLe (rankOne ℂ (conjVec u_f) (conjVec u_f)) (((α_f ^ 2 + γ' ω : ℝ) : ℂ) • B₁))
    (hf_cs_op : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      let u_f := unfactoredUF d τ g₀ (pInvOf (f₀, g₀)) A_tau (trigSeries (cSeqOf (f₀, g₀))) ω
      (((α_f ^ 2 + γ' ω : ℝ) : ℂ) • B₁ - rankOne ℂ (conjVec u_f) (conjVec u_f)) ∘L f₀ ω = 0)
    (hγ_nonpos : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), γ' ω ≤ 0)
    (hγ_cs : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      γ' ω * (opInner B₁ (f₀ ω) - (1 - ε) * opInner B₁ (f₁ ω)) = 0)
    (hg_loew : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      let u_g := unfactoredUG d τ f₀ (pInvOf (f₀, g₀)) A (trigSeries (cSeqOf (f₀, g₀))) ω
      LoewnerLe (rankOne ℂ (conjVec u_g) (conjVec u_g))
        (((β ^ 2 + γ₁' ω + γ₂' ω : ℝ) : ℂ) • B₂))
    (hg_cs_op : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      let u_g := unfactoredUG d τ f₀ (pInvOf (f₀, g₀)) A (trigSeries (cSeqOf (f₀, g₀))) ω
      (((β ^ 2 + γ₁' ω + γ₂' ω : ℝ) : ℂ) • B₂ - rankOne ℂ (conjVec u_g) (conjVec u_g)) ∘L
        g₀ ω = 0)
    (hγ₁_nonpos : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), γ₁' ω ≤ 0)
    (hγ₁_cs : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      γ₁' ω * (opInner B₂ (g₀ ω) - opInner B₂ (V ω)) = 0)
    (hγ₂_nonneg : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), 0 ≤ γ₂' ω)
    (hγ₂_cs : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      γ₂' ω * (opInner B₂ (U ω) - opInner B₂ (g₀ ω)) = 0) :
    IsSaddlePointOn
      (admissibleCharSet d τ B A (classDEps_4 d τ ε f₁ B₁ p ×ˢ classDVU_4 V U B₂ q))
      (classDEps_4 d τ ε f₁ B₁ p ×ˢ classDVU_4 V U B₂ q)
      (fun h fg ↦ predictionMSE d τ fg.1 fg.2 B A h)
      (optimalSpectralChar d τ g₀ (pInvOf (f₀, g₀)) B A_tau (trigSeries (cSeqOf (f₀, g₀))))
      (f₀, g₀) ∧
    IsLeastFavorable (fun h fg ↦ predictionMSE d τ fg.1 fg.2 B A h)
      (fun fg ↦ optimalSpectralChar d τ fg.2 (pInvOf fg) B A_tau (trigSeries (cSeqOf fg)))
      (classDEps_4 d τ ε f₁ B₁ p ×ˢ classDVU_4 V U B₂ q) (f₀, g₀) ∧
    IsMinimaxRobust (fun h fg ↦ predictionMSE d τ fg.1 fg.2 B A h)
      (admissibleCharSet d τ B A (classDEps_4 d τ ε f₁ B₁ p ×ˢ classDVU_4 V U B₂ q))
      (classDEps_4 d τ ε f₁ B₁ p ×ˢ classDVU_4 V U B₂ q)
      (optimalSpectralChar d τ g₀ (pInvOf (f₀, g₀)) B A_tau (trigSeries (cSeqOf (f₀, g₀)))) :=
  unfactored_minimax_helper hτ hf₀ hg₀ ha_sum hb_sum hat_sum hc_sum hA_ser hB_ser hAtau_ser
    hspec hA hP_int hT_int hQ_int hsolve hf_int hg_int
    (fun _ hf ↦ optimality_DEps_4 hε hB₁ hf₀ hf (hf_int f₀ hf₀) (hf_int _ hf)
      hf_loew hf_cs_op hγ_nonpos hγ_cs)
    (fun _ hg ↦ optimality_DVU_4 hg₀ hg (hg_int g₀ hg₀) (hg_int _ hg)
      hg_loew hg_cs_op hγ₁_nonpos hγ₁_cs hγ₂_nonneg hγ₂_cs)

end Papers.arxiv_2401_08642
