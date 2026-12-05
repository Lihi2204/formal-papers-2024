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
public import Papers.arxiv_2401_08642.MinimaxFactoredBridge

/-!
# Factored Minimax-Robust Prediction in `D_ε^k` and `D_ε^k × D_V^{Uk}` (Theorems 5.5–5.6)

Formalizes factored Theorem 5.5 (`main.tex` L2046–2180) on `D_ε^k × D_V^{Uk}` and factored
known-noise Theorem 5.6 (`main.tex` L2182–2190) on `D_ε^k` (`k = 1, 2, 3, 4`) of Maksym Luz and
Mikhail Moklyachuk (`arXiv:2401.08642v1`), under standard Lean axioms. Main declarations:
`theorem_5_5_factored_DEps_DVU_k1`..`_k4` and `theorem_5_6_factored_knownG_DEps_k1`..`_k4`.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_08642

open MeasureTheory Complex Filter InnerProductSpace
open scoped ComplexConjugate Topology

/-! ### 1. Private Factored KKT Reduction Helpers -/

section FactoredKKTHelpers

private abbrev Iocπ : Measure ℝ := volume.restrict (Set.Ioc (-Real.pi) Real.pi)
private lemma clm_one_comp {ι : Type*} (M : HOp ι) : (1 : HOp ι) ∘L M = M := by ext1 v; simp

private lemma factored_eq_rankOne_add {ι : Type*} {ψ θ : ℕ → HOp ι}
    (hψ : Summable fun k ↦ ‖ψ k‖) (hθ : Summable fun k ↦ ‖θ k‖)
    (hψθ : ∀ n, ∑ r ∈ Finset.range (n + 1), ψ r ∘L θ (n - r) = if n = 0 then 1 else 0)
    (hθψ : ∀ n, ∑ r ∈ Finset.range (n + 1), θ r ∘L ψ (n - r) = if n = 0 then 1 else 0)
    (α : HVec ι) (Δ : ℝ → HOp ι) {r u : ℝ → HVec ι}
    (hu : ∀ ω, u ω = transposeOp (causalSeries ψ ω) (r ω))
    (h : ∀ᵐ ω ∂Iocπ, rankOne ℂ (r ω) (r ω) =
      transposeOp (causalSeries θ ω) ∘L (rankOne ℂ α α + Δ ω) ∘L conjOp (causalSeries θ ω)) :
    ∀ᵐ ω ∂Iocπ, rankOne ℂ (conjVec (u ω)) (conjVec (u ω)) =
      rankOne ℂ (conjVec α) (conjVec α) + transposeOp (Δ ω) := by
  filter_upwards [h] with ω hω
  rwa [hu ω, eq_rankOne_factored_iff hψ hθ hψθ hθψ, transposeOp_add,
    transposeOp_rankOne_conjVec, transposeOp_transposeOp]

private lemma factored_loewner_smul {ι : Type*} {ψ θ : ℕ → HOp ι}
    (hψ : Summable fun k ↦ ‖ψ k‖) (hθ : Summable fun k ↦ ‖θ k‖)
    (hψθ : ∀ n, ∑ r ∈ Finset.range (n + 1), ψ r ∘L θ (n - r) = if n = 0 then 1 else 0)
    (hθψ : ∀ n, ∑ r ∈ Finset.range (n + 1), θ r ∘L ψ (n - r) = if n = 0 then 1 else 0)
    (c : ℝ → ℝ) {B : HOp ι} (hB_sa : IsSelfAdjoint B) {r u : ℝ → HVec ι}
    (hu : ∀ ω, u ω = transposeOp (causalSeries ψ ω) (r ω))
    (h : ∀ᵐ ω ∂Iocπ, LoewnerLe (rankOne ℂ (r ω) (r ω)) (((c ω : ℝ) : ℂ) •
      (transposeOp (causalSeries θ ω) ∘L transposeOp B ∘L conjOp (causalSeries θ ω)))) :
    ∀ᵐ ω ∂Iocπ, LoewnerLe (rankOne ℂ (conjVec (u ω)) (conjVec (u ω)))
      (((c ω : ℝ) : ℂ) • B) := by
  filter_upwards [h] with ω hω
  rwa [hu ω, loewnerLe_rankOne_factored_smul_iff hψ hθ hψθ hθψ (c ω) hB_sa (r ω)]

private lemma factored_cs_smul {ι : Type*} {ψ θ : ℕ → HOp ι}
    (hψ : Summable fun k ↦ ‖ψ k‖) (hθ : Summable fun k ↦ ‖θ k‖)
    (hψθ : ∀ n, ∑ r ∈ Finset.range (n + 1), ψ r ∘L θ (n - r) = if n = 0 then 1 else 0)
    (hθψ : ∀ n, ∑ r ∈ Finset.range (n + 1), θ r ∘L ψ (n - r) = if n = 0 then 1 else 0)
    (c : ℝ → ℝ) (B : HOp ι) (M : ℝ → HOp ι) {r u : ℝ → HVec ι}
    (hu : ∀ ω, u ω = transposeOp (causalSeries ψ ω) (r ω))
    (h : ∀ᵐ ω ∂Iocπ, transposeOp (causalSeries ψ ω ∘L M ω) ∘L (((c ω : ℝ) : ℂ) •
      (transposeOp (causalSeries θ ω) ∘L transposeOp B ∘L conjOp (causalSeries θ ω)) -
        rankOne ℂ (r ω) (r ω)) = 0) :
    ∀ᵐ ω ∂Iocπ, (((c ω : ℝ) : ℂ) • B - rankOne ℂ (conjVec (u ω)) (conjVec (u ω))) ∘L
      M ω = 0 := by
  filter_upwards [h] with ω hω
  rw [hu ω, comp_eq_zero_rankOne_factored_iff hψ hθ hψθ hθψ (r ω)]
  simpa only [transposeOp_smul, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_smul] using hω

private lemma factored_loewner_diagOp {ι : Type*} {ψ θ : ℕ → HOp ι}
    (hψ : Summable fun k ↦ ‖ψ k‖) (hθ : Summable fun k ↦ ‖θ k‖)
    (hψθ : ∀ n, ∑ r ∈ Finset.range (n + 1), ψ r ∘L θ (n - r) = if n = 0 then 1 else 0)
    (hθψ : ∀ n, ∑ r ∈ Finset.range (n + 1), θ r ∘L ψ (n - r) = if n = 0 then 1 else 0)
    (μ : ℝ → ι → ℝ) {r u : ℝ → HVec ι} (hu : ∀ ω, u ω = transposeOp (causalSeries ψ ω) (r ω))
    (h : ∀ᵐ ω ∂Iocπ, LoewnerLe (rankOne ℂ (r ω) (r ω))
      (transposeOp (causalSeries θ ω) ∘L diagOp (μ ω) ∘L conjOp (causalSeries θ ω))) :
    ∀ᵐ ω ∂Iocπ, LoewnerLe (rankOne ℂ (conjVec (u ω)) (conjVec (u ω))) (diagOp (μ ω)) := by
  filter_upwards [h] with ω hω
  rw [hu ω, loewnerLe_rankOne_factored_iff hψ hθ hψθ hθψ (diagOp_isSelfAdjoint (μ ω)) (r ω)]
  simpa only [transposeOp_diagOp] using hω

private lemma factored_cs_diagOp {ι : Type*} {ψ θ : ℕ → HOp ι}
    (hψ : Summable fun k ↦ ‖ψ k‖) (hθ : Summable fun k ↦ ‖θ k‖)
    (hψθ : ∀ n, ∑ r ∈ Finset.range (n + 1), ψ r ∘L θ (n - r) = if n = 0 then 1 else 0)
    (hθψ : ∀ n, ∑ r ∈ Finset.range (n + 1), θ r ∘L ψ (n - r) = if n = 0 then 1 else 0)
    (μ : ℝ → ι → ℝ) (M : ℝ → HOp ι) {r u : ℝ → HVec ι}
    (hu : ∀ ω, u ω = transposeOp (causalSeries ψ ω) (r ω))
    (h : ∀ᵐ ω ∂Iocπ, transposeOp (causalSeries ψ ω ∘L M ω) ∘L
      (transposeOp (causalSeries θ ω) ∘L diagOp (μ ω) ∘L conjOp (causalSeries θ ω) -
        rankOne ℂ (r ω) (r ω)) = 0) :
    ∀ᵐ ω ∂Iocπ, (diagOp (μ ω) - rankOne ℂ (conjVec (u ω)) (conjVec (u ω))) ∘L M ω = 0 := by
  filter_upwards [h] with ω hω
  rw [hu ω, comp_eq_zero_rankOne_factored_iff hψ hθ hψθ hθψ (r ω)]
  simpa only [transposeOp_diagOp] using hω

end FactoredKKTHelpers

/-! ### 2. Factored Theorem 5.5 on `D_ε^k × D_V^{Uk}` (`k = 1, 2, 3, 4`) -/

/-- Factored minimax robustness on `classDEps_1 ×ˢ classDVU_1`. -/
theorem theorem_5_5_factored_DEps_DVU_k1 {ι : Type*} {d τ : ℕ} (hτ : 0 < τ) {ε : ℝ}
    (hε : 0 ≤ ε) {f₁ : ℝ → HOp ι} {P : HOp ι} {V U : ℝ → HOp ι} {Q : HOp ι}
    {B A A_tau : ℝ → HVec ι} {b_seq a_seq a_tau : ℕ → HVec ι}
    {ψOf θOf φOf : (ℝ → HOp ι) × (ℝ → HOp ι) → ℕ → HOp ι} {pInvOf : (ℝ → HOp ι) ×
      (ℝ → HOp ι) → ℝ → HOp ι} {f₀ g₀ : ℝ → HOp ι} {α_f β : HVec ι} {Γ Γ₁ Γ₂ : ℝ → HOp ι}
    (hf₀ : f₀ ∈ classDEps_1 d τ ε f₁ P) (hg₀ : g₀ ∈ classDVU_1 V U Q)
    (hTr_V : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), HasFiniteTrace (V ω))
    (hTr_U : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), HasFiniteTrace (U ω))
    (ha_sum : Summable fun j ↦ ‖a_seq j‖) (hb_sum : Summable fun j ↦ ‖b_seq j‖)
    (hat_sum : Summable fun j ↦ ‖a_tau j‖)
    (hψ_sum : ∀ fg ∈ classDEps_1 d τ ε f₁ P ×ˢ classDVU_1 V U Q, Summable fun k ↦ ‖ψOf fg k‖)
    (hθ_sum : ∀ fg ∈ classDEps_1 d τ ε f₁ P ×ˢ classDVU_1 V U Q, Summable fun k ↦ ‖θOf fg k‖)
    (hφ_sum : ∀ fg ∈ classDEps_1 d τ ε f₁ P ×ˢ classDVU_1 V U Q, Summable fun m ↦ ‖φOf fg m‖)
    (hA_ser : A = trigSeries a_seq) (hB_ser : B = trigSeries b_seq)
    (hAtau_ser : A_tau = trigSeries a_tau)
    (hψθ : ∀ fg ∈ classDEps_1 d τ ε f₁ P ×ˢ classDVU_1 V U Q, ∀ n,
      ∑ r ∈ Finset.range (n + 1), ψOf fg r ∘L θOf fg (n - r) = if n = 0 then 1 else 0)
    (hθψ : ∀ fg ∈ classDEps_1 d τ ε f₁ P ×ˢ classDVU_1 V U Q, ∀ n,
      ∑ r ∈ Finset.range (n + 1), θOf fg r ∘L ψOf fg (n - r) = if n = 0 then 1 else 0)
    (hspec : ∀ fg ∈ classDEps_1 d τ ε f₁ P ×ˢ classDVU_1 V U Q, ∀ᵐ ω ∂volume.restrict
      (Set.Ioc (-Real.pi) Real.pi), (fg.1 ω).IsPositive ∧ (fg.2 ω).IsPositive ∧
        pInvOf fg ω ∘L combinedDensity d fg.1 fg.2 ω = 1 ∧
        combinedDensity d fg.1 fg.2 ω ∘L pInvOf fg ω = 1)
    (hg_fact : ∀ fg ∈ classDEps_1 d τ ε f₁ P ×ˢ classDVU_1 V U Q, ∀ᵐ ω ∂volume.restrict
      (Set.Ioc (-Real.pi) Real.pi), fg.2 ω = causalSeries (φOf fg) ω ∘L
        (causalSeries (φOf fg) ω).adjoint)
    (hfact : ∀ fg ∈ classDEps_1 d τ ε f₁ P ×ˢ classDVU_1 V U Q, ∀ᵐ ω ∂volume.restrict
      (Set.Ioc (-Real.pi) Real.pi), (incWeight d τ ω : ℂ) • combinedDensity d fg.1 fg.2 ω =
        causalSeries (θOf fg) ω ∘L (causalSeries (θOf fg) ω).adjoint)
    (hA : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      A_tau ω = (1 - cexp (I * ω * τ)) ^ d • A ω)
    (hf_int : ∀ f ∈ classDEps_1 d τ ε f₁ P, IntervalIntegrable (fun ω ↦ incWeight d τ ω *
      (spectralPairing (f ω) (factoredUF (θOf (f₀, g₀)) (ψOf (f₀, g₀)) (φOf (f₀, g₀))
        b_seq a_tau ω) (factoredUF (θOf (f₀, g₀)) (ψOf (f₀, g₀)) (φOf (f₀, g₀))
        b_seq a_tau ω)).re) volume (-Real.pi) Real.pi)
    (hg_int : ∀ g ∈ classDVU_1 V U Q, IntervalIntegrable (fun ω ↦ (spectralPairing (g ω)
      (factoredUG d τ (θOf (f₀, g₀)) (ψOf (f₀, g₀)) (φOf (f₀, g₀)) b_seq a_seq a_tau ω)
      (factoredUG d τ (θOf (f₀, g₀)) (ψOf (f₀, g₀)) (φOf (f₀, g₀)) b_seq a_seq a_tau ω)).re)
      volume (-Real.pi) Real.pi)
    (hRf_eq : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), let θ₀ := θOf (f₀, g₀)
      let r_f := factoredR0F θ₀ (ψOf (f₀, g₀)) (φOf (f₀, g₀)) b_seq a_tau ω
      rankOne ℂ r_f r_f = transposeOp (causalSeries θ₀ ω) ∘L (rankOne ℂ α_f α_f + Γ ω) ∘L
        conjOp (causalSeries θ₀ ω))
    (hΓ_neg : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), (-Γ ω).IsPositive)
    (hΓ_cs : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      transposeOp (Γ ω) ∘L (f₀ ω - ((1 - ε : ℝ) : ℂ) • f₁ ω) = 0)
    (hRg_eq : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), let θ₀ := θOf (f₀, g₀)
      let r_g := factoredR0G d τ θ₀ (ψOf (f₀, g₀)) (φOf (f₀, g₀)) b_seq a_seq a_tau ω
      rankOne ℂ r_g r_g = transposeOp (causalSeries θ₀ ω) ∘L (rankOne ℂ β β + Γ₁ ω + Γ₂ ω) ∘L
        conjOp (causalSeries θ₀ ω))
    (hΓ₁_neg : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), (-Γ₁ ω).IsPositive)
    (hΓ₂_pos : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), (Γ₂ ω).IsPositive)
    (hΓ₁_cs : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      transposeOp (Γ₁ ω) ∘L (g₀ ω - V ω) = 0)
    (hΓ₂_cs : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      transposeOp (Γ₂ ω) ∘L (U ω - g₀ ω) = 0) :
    IsSaddlePointOn (admissibleCharSet d τ B A (classDEps_1 d τ ε f₁ P ×ˢ classDVU_1 V U Q))
      (classDEps_1 d τ ε f₁ P ×ˢ classDVU_1 V U Q) (fun h fg ↦ predictionMSE d τ fg.1 fg.2 B A h)
      (optimalSpectralChar d τ g₀ (pInvOf (f₀, g₀)) B A_tau (trigSeries (pInvAction (θOf (f₀, g₀))
        (fun j ↦ b_seq j - tAction (ψOf (f₀, g₀)) (φOf (f₀, g₀)) a_tau j)))) (f₀, g₀) ∧
    IsLeastFavorable (fun h fg ↦ predictionMSE d τ fg.1 fg.2 B A h) (fun fg ↦ optimalSpectralChar
      d τ fg.2 (pInvOf fg) B A_tau (trigSeries (pInvAction (θOf fg) (fun j ↦ b_seq j - tAction
        (ψOf fg) (φOf fg) a_tau j)))) (classDEps_1 d τ ε f₁ P ×ˢ classDVU_1 V U Q) (f₀, g₀) ∧
    IsMinimaxRobust (fun h fg ↦ predictionMSE d τ fg.1 fg.2 B A h) (admissibleCharSet d τ B A
      (classDEps_1 d τ ε f₁ P ×ˢ classDVU_1 V U Q)) (classDEps_1 d τ ε f₁ P ×ˢ classDVU_1 V U Q)
      (optimalSpectralChar d τ g₀ (pInvOf (f₀, g₀)) B A_tau (trigSeries (pInvAction (θOf (f₀, g₀))
        (fun j ↦ b_seq j - tAction (ψOf (f₀, g₀)) (φOf (f₀, g₀)) a_tau j)))) := by
  subst hA_ser hB_ser hAtau_ser; have h₀ := Set.mk_mem_prod hf₀ hg₀
  exact factored_minimax_helper hτ hf₀ hg₀ ha_sum hb_sum hat_sum hψ_sum hθ_sum hφ_sum hψθ hθψ
    hspec hg_fact hfact hA hf_int hg_int
    (fun _ hf ↦ optimality_DEps_1 (α_f := α_f) (Γ := fun ω ↦ transposeOp (Γ ω)) hε hf₀ hf
      (hf_int f₀ hf₀) (hf_int _ hf) (factored_eq_rankOne_add (hψ_sum _ h₀) (hθ_sum _ h₀)
        (hψθ _ h₀) (hθψ _ h₀) α_f Γ (factoredUF_def _ _ _ _ _) hRf_eq)
      (hΓ_neg.mono fun _ h ↦ by rwa [← transposeOp_neg, transposeOp_isPositive_iff]) hΓ_cs)
    (fun _ hg ↦ optimality_DVU_1 (β := β) (Γ₁ := fun ω ↦ transposeOp (Γ₁ ω))
      (Γ₂ := fun ω ↦ transposeOp (Γ₂ ω)) hg₀ hg hTr_V hTr_U (hg_int g₀ hg₀) (hg_int _ hg)
      ((factored_eq_rankOne_add (hψ_sum _ h₀) (hθ_sum _ h₀) (hψθ _ h₀) (hθψ _ h₀) β
        (fun ω ↦ Γ₁ ω + Γ₂ ω) (factoredUG_def _ _ _ _ _ _ _ _)
        (hRg_eq.mono fun _ hω ↦ by simpa only [add_assoc] using hω)).mono fun _ hω ↦ by
          simpa only [transposeOp_add, add_assoc] using hω)
      (hΓ₁_neg.mono fun _ h ↦ by rwa [← transposeOp_neg, transposeOp_isPositive_iff])
      (hΓ₂_pos.mono fun _ h ↦ (transposeOp_isPositive_iff _).mpr h) hΓ₁_cs hΓ₂_cs)

/-- Factored minimax robustness on `classDEps_2 ×ˢ classDVU_2`. -/
theorem theorem_5_5_factored_DEps_DVU_k2 {ι : Type*} {d τ : ℕ} (hτ : 0 < τ) {ε : ℝ}
    (hε : 0 ≤ ε) {f₁ : ℝ → HOp ι} {p : ℝ} {V U : ℝ → HOp ι} {q : ℝ}
    {B A A_tau : ℝ → HVec ι} {b_seq a_seq a_tau : ℕ → HVec ι}
    {ψOf θOf φOf : (ℝ → HOp ι) × (ℝ → HOp ι) → ℕ → HOp ι} {pInvOf : (ℝ → HOp ι) ×
      (ℝ → HOp ι) → ℝ → HOp ι} {f₀ g₀ : ℝ → HOp ι} {α_f β : ℝ} {γ γ₁ γ₂ : ℝ → ℝ}
    (hf₀ : f₀ ∈ classDEps_2 d τ ε f₁ p) (hg₀ : g₀ ∈ classDVU_2 V U q)
    (ha_sum : Summable fun j ↦ ‖a_seq j‖) (hb_sum : Summable fun j ↦ ‖b_seq j‖)
    (hat_sum : Summable fun j ↦ ‖a_tau j‖)
    (hψ_sum : ∀ fg ∈ classDEps_2 d τ ε f₁ p ×ˢ classDVU_2 V U q, Summable fun k ↦ ‖ψOf fg k‖)
    (hθ_sum : ∀ fg ∈ classDEps_2 d τ ε f₁ p ×ˢ classDVU_2 V U q, Summable fun k ↦ ‖θOf fg k‖)
    (hφ_sum : ∀ fg ∈ classDEps_2 d τ ε f₁ p ×ˢ classDVU_2 V U q, Summable fun m ↦ ‖φOf fg m‖)
    (hA_ser : A = trigSeries a_seq) (hB_ser : B = trigSeries b_seq)
    (hAtau_ser : A_tau = trigSeries a_tau)
    (hψθ : ∀ fg ∈ classDEps_2 d τ ε f₁ p ×ˢ classDVU_2 V U q, ∀ n,
      ∑ r ∈ Finset.range (n + 1), ψOf fg r ∘L θOf fg (n - r) = if n = 0 then 1 else 0)
    (hθψ : ∀ fg ∈ classDEps_2 d τ ε f₁ p ×ˢ classDVU_2 V U q, ∀ n,
      ∑ r ∈ Finset.range (n + 1), θOf fg r ∘L ψOf fg (n - r) = if n = 0 then 1 else 0)
    (hspec : ∀ fg ∈ classDEps_2 d τ ε f₁ p ×ˢ classDVU_2 V U q, ∀ᵐ ω ∂volume.restrict
      (Set.Ioc (-Real.pi) Real.pi), (fg.1 ω).IsPositive ∧ (fg.2 ω).IsPositive ∧
        pInvOf fg ω ∘L combinedDensity d fg.1 fg.2 ω = 1 ∧
        combinedDensity d fg.1 fg.2 ω ∘L pInvOf fg ω = 1)
    (hg_fact : ∀ fg ∈ classDEps_2 d τ ε f₁ p ×ˢ classDVU_2 V U q, ∀ᵐ ω ∂volume.restrict
      (Set.Ioc (-Real.pi) Real.pi), fg.2 ω = causalSeries (φOf fg) ω ∘L
        (causalSeries (φOf fg) ω).adjoint)
    (hfact : ∀ fg ∈ classDEps_2 d τ ε f₁ p ×ˢ classDVU_2 V U q, ∀ᵐ ω ∂volume.restrict
      (Set.Ioc (-Real.pi) Real.pi), (incWeight d τ ω : ℂ) • combinedDensity d fg.1 fg.2 ω =
        causalSeries (θOf fg) ω ∘L (causalSeries (θOf fg) ω).adjoint)
    (hA : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      A_tau ω = (1 - cexp (I * ω * τ)) ^ d • A ω)
    (hf_int : ∀ f ∈ classDEps_2 d τ ε f₁ p, IntervalIntegrable (fun ω ↦ incWeight d τ ω *
      (spectralPairing (f ω) (factoredUF (θOf (f₀, g₀)) (ψOf (f₀, g₀)) (φOf (f₀, g₀))
        b_seq a_tau ω) (factoredUF (θOf (f₀, g₀)) (ψOf (f₀, g₀)) (φOf (f₀, g₀))
        b_seq a_tau ω)).re) volume (-Real.pi) Real.pi)
    (hg_int : ∀ g ∈ classDVU_2 V U q, IntervalIntegrable (fun ω ↦ (spectralPairing (g ω)
      (factoredUG d τ (θOf (f₀, g₀)) (ψOf (f₀, g₀)) (φOf (f₀, g₀)) b_seq a_seq a_tau ω)
      (factoredUG d τ (θOf (f₀, g₀)) (ψOf (f₀, g₀)) (φOf (f₀, g₀)) b_seq a_seq a_tau ω)).re)
      volume (-Real.pi) Real.pi)
    (hf_loew : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), let θ₀ := θOf (f₀, g₀)
      let r_f := factoredR0F θ₀ (ψOf (f₀, g₀)) (φOf (f₀, g₀)) b_seq a_tau ω
      LoewnerLe (rankOne ℂ r_f r_f) (((α_f ^ 2 + γ ω : ℝ) : ℂ) •
        (transposeOp (causalSeries θ₀ ω) ∘L conjOp (causalSeries θ₀ ω))))
    (hf_cs_op : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), let θ₀ := θOf (f₀, g₀)
      let ψ₀ := ψOf (f₀, g₀); let r_f := factoredR0F θ₀ ψ₀ (φOf (f₀, g₀)) b_seq a_tau ω
      transposeOp (causalSeries ψ₀ ω ∘L f₀ ω) ∘L (((α_f ^ 2 + γ ω : ℝ) : ℂ) •
        (transposeOp (causalSeries θ₀ ω) ∘L conjOp (causalSeries θ₀ ω)) - rankOne ℂ r_f r_f) = 0)
    (hγ_nonpos : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), γ ω ≤ 0)
    (hγ_cs : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      γ ω * (opTrace (f₀ ω) - (1 - ε) * opTrace (f₁ ω)) = 0)
    (hg_loew : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), let θ₀ := θOf (f₀, g₀)
      let r_g := factoredR0G d τ θ₀ (ψOf (f₀, g₀)) (φOf (f₀, g₀)) b_seq a_seq a_tau ω
      LoewnerLe (rankOne ℂ r_g r_g) (((β ^ 2 + γ₁ ω + γ₂ ω : ℝ) : ℂ) •
        (transposeOp (causalSeries θ₀ ω) ∘L conjOp (causalSeries θ₀ ω))))
    (hg_cs_op : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), let θ₀ := θOf (f₀, g₀)
      let ψ₀ := ψOf (f₀, g₀); let r_g := factoredR0G d τ θ₀ ψ₀ (φOf (f₀, g₀)) b_seq a_seq a_tau ω
      transposeOp (causalSeries ψ₀ ω ∘L g₀ ω) ∘L (((β ^ 2 + γ₁ ω + γ₂ ω : ℝ) : ℂ) •
        (transposeOp (causalSeries θ₀ ω) ∘L conjOp (causalSeries θ₀ ω)) - rankOne ℂ r_g r_g) = 0)
    (hγ₁_nonpos : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), γ₁ ω ≤ 0)
    (hγ₁_cs : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      γ₁ ω * (opTrace (g₀ ω) - opTrace (V ω)) = 0)
    (hγ₂_nonneg : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), 0 ≤ γ₂ ω)
    (hγ₂_cs : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      γ₂ ω * (opTrace (U ω) - opTrace (g₀ ω)) = 0) :
    IsSaddlePointOn (admissibleCharSet d τ B A (classDEps_2 d τ ε f₁ p ×ˢ classDVU_2 V U q))
      (classDEps_2 d τ ε f₁ p ×ˢ classDVU_2 V U q) (fun h fg ↦ predictionMSE d τ fg.1 fg.2 B A h)
      (optimalSpectralChar d τ g₀ (pInvOf (f₀, g₀)) B A_tau (trigSeries (pInvAction (θOf (f₀, g₀))
        (fun j ↦ b_seq j - tAction (ψOf (f₀, g₀)) (φOf (f₀, g₀)) a_tau j)))) (f₀, g₀) ∧
    IsLeastFavorable (fun h fg ↦ predictionMSE d τ fg.1 fg.2 B A h) (fun fg ↦ optimalSpectralChar
      d τ fg.2 (pInvOf fg) B A_tau (trigSeries (pInvAction (θOf fg) (fun j ↦ b_seq j - tAction
        (ψOf fg) (φOf fg) a_tau j)))) (classDEps_2 d τ ε f₁ p ×ˢ classDVU_2 V U q) (f₀, g₀) ∧
    IsMinimaxRobust (fun h fg ↦ predictionMSE d τ fg.1 fg.2 B A h) (admissibleCharSet d τ B A
      (classDEps_2 d τ ε f₁ p ×ˢ classDVU_2 V U q)) (classDEps_2 d τ ε f₁ p ×ˢ classDVU_2 V U q)
      (optimalSpectralChar d τ g₀ (pInvOf (f₀, g₀)) B A_tau (trigSeries (pInvAction (θOf (f₀, g₀))
        (fun j ↦ b_seq j - tAction (ψOf (f₀, g₀)) (φOf (f₀, g₀)) a_tau j)))) := by
  subst hA_ser hB_ser hAtau_ser; have h₀ := Set.mk_mem_prod hf₀ hg₀
  exact factored_minimax_helper hτ hf₀ hg₀ ha_sum hb_sum hat_sum hψ_sum hθ_sum hφ_sum hψθ hθψ
    hspec hg_fact hfact hA hf_int hg_int
    (fun _ hf ↦ optimality_DEps_2 (α_f := α_f) (γ := γ) hε hf₀ hf (hf_int f₀ hf₀) (hf_int _ hf)
      (factored_loewner_smul (hψ_sum _ h₀) (hθ_sum _ h₀) (hψθ _ h₀) (hθψ _ h₀)
        (fun ω ↦ α_f ^ 2 + γ ω) (IsSelfAdjoint.one (HOp ι)) (factoredUF_def _ _ _ _ _)
        (hf_loew.mono fun _ hω ↦ by simpa only [transposeOp_one, clm_one_comp] using hω))
      (factored_cs_smul (hψ_sum _ h₀) (hθ_sum _ h₀) (hψθ _ h₀) (hθψ _ h₀)
        (fun ω ↦ α_f ^ 2 + γ ω) 1 f₀ (factoredUF_def _ _ _ _ _)
        (hf_cs_op.mono fun _ hω ↦ by simpa only [transposeOp_one, clm_one_comp] using hω))
      hγ_nonpos hγ_cs)
    (fun _ hg ↦ optimality_DVU_2 (β := β) (γ₁ := γ₁) (γ₂ := γ₂) hg₀ hg (hg_int g₀ hg₀)
      (hg_int _ hg) (factored_loewner_smul (hψ_sum _ h₀) (hθ_sum _ h₀) (hψθ _ h₀) (hθψ _ h₀)
        (fun ω ↦ β ^ 2 + γ₁ ω + γ₂ ω) (IsSelfAdjoint.one (HOp ι))
        (factoredUG_def _ _ _ _ _ _ _ _)
        (hg_loew.mono fun _ hω ↦ by simpa only [transposeOp_one, clm_one_comp] using hω))
      (factored_cs_smul (hψ_sum _ h₀) (hθ_sum _ h₀) (hψθ _ h₀) (hθψ _ h₀)
        (fun ω ↦ β ^ 2 + γ₁ ω + γ₂ ω) 1 g₀ (factoredUG_def _ _ _ _ _ _ _ _)
        (hg_cs_op.mono fun _ hω ↦ by simpa only [transposeOp_one, clm_one_comp] using hω))
      hγ₁_nonpos hγ₁_cs hγ₂_nonneg hγ₂_cs)

/-- Factored minimax robustness on `classDEps_3 ×ˢ classDVU_3`. -/
theorem theorem_5_5_factored_DEps_DVU_k3 {ι : Type*} [Countable ι] {d τ : ℕ} (hτ : 0 < τ)
    {ε : ℝ} (hε : 0 ≤ ε) {f₁ : ℝ → HOp ι} {p : ι → ℝ} {V U : ℝ → HOp ι} {q : ι → ℝ}
    {B A A_tau : ℝ → HVec ι} {b_seq a_seq a_tau : ℕ → HVec ι}
    {ψOf θOf φOf : (ℝ → HOp ι) × (ℝ → HOp ι) → ℕ → HOp ι} {pInvOf : (ℝ → HOp ι) ×
      (ℝ → HOp ι) → ℝ → HOp ι} {f₀ g₀ : ℝ → HOp ι} {α_f β : ι → ℝ} {γ γ₁ γ₂ : ι → ℝ → ℝ}
    (hf₀ : f₀ ∈ classDEps_3 d τ ε f₁ p) (hg₀ : g₀ ∈ classDVU_3 V U q)
    (hp_sum : Summable p) (hq_sum : Summable q)
    (hsum_f : Summable fun k ↦ α_f k ^ 2 * p k) (hsum_g : Summable fun k ↦ β k ^ 2 * q k)
    (ha_sum : Summable fun j ↦ ‖a_seq j‖) (hb_sum : Summable fun j ↦ ‖b_seq j‖)
    (hat_sum : Summable fun j ↦ ‖a_tau j‖)
    (hψ_sum : ∀ fg ∈ classDEps_3 d τ ε f₁ p ×ˢ classDVU_3 V U q, Summable fun k ↦ ‖ψOf fg k‖)
    (hθ_sum : ∀ fg ∈ classDEps_3 d τ ε f₁ p ×ˢ classDVU_3 V U q, Summable fun k ↦ ‖θOf fg k‖)
    (hφ_sum : ∀ fg ∈ classDEps_3 d τ ε f₁ p ×ˢ classDVU_3 V U q, Summable fun m ↦ ‖φOf fg m‖)
    (hA_ser : A = trigSeries a_seq) (hB_ser : B = trigSeries b_seq)
    (hAtau_ser : A_tau = trigSeries a_tau)
    (hψθ : ∀ fg ∈ classDEps_3 d τ ε f₁ p ×ˢ classDVU_3 V U q, ∀ n,
      ∑ r ∈ Finset.range (n + 1), ψOf fg r ∘L θOf fg (n - r) = if n = 0 then 1 else 0)
    (hθψ : ∀ fg ∈ classDEps_3 d τ ε f₁ p ×ˢ classDVU_3 V U q, ∀ n,
      ∑ r ∈ Finset.range (n + 1), θOf fg r ∘L ψOf fg (n - r) = if n = 0 then 1 else 0)
    (hspec : ∀ fg ∈ classDEps_3 d τ ε f₁ p ×ˢ classDVU_3 V U q, ∀ᵐ ω ∂volume.restrict
      (Set.Ioc (-Real.pi) Real.pi), (fg.1 ω).IsPositive ∧ (fg.2 ω).IsPositive ∧
        pInvOf fg ω ∘L combinedDensity d fg.1 fg.2 ω = 1 ∧
        combinedDensity d fg.1 fg.2 ω ∘L pInvOf fg ω = 1)
    (hg_fact : ∀ fg ∈ classDEps_3 d τ ε f₁ p ×ˢ classDVU_3 V U q, ∀ᵐ ω ∂volume.restrict
      (Set.Ioc (-Real.pi) Real.pi), fg.2 ω = causalSeries (φOf fg) ω ∘L
        (causalSeries (φOf fg) ω).adjoint)
    (hfact : ∀ fg ∈ classDEps_3 d τ ε f₁ p ×ˢ classDVU_3 V U q, ∀ᵐ ω ∂volume.restrict
      (Set.Ioc (-Real.pi) Real.pi), (incWeight d τ ω : ℂ) • combinedDensity d fg.1 fg.2 ω =
        causalSeries (θOf fg) ω ∘L (causalSeries (θOf fg) ω).adjoint)
    (hA : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      A_tau ω = (1 - cexp (I * ω * τ)) ^ d • A ω)
    (hf_int : ∀ f ∈ classDEps_3 d τ ε f₁ p, IntervalIntegrable (fun ω ↦ incWeight d τ ω *
      (spectralPairing (f ω) (factoredUF (θOf (f₀, g₀)) (ψOf (f₀, g₀)) (φOf (f₀, g₀))
        b_seq a_tau ω) (factoredUF (θOf (f₀, g₀)) (ψOf (f₀, g₀)) (φOf (f₀, g₀))
        b_seq a_tau ω)).re) volume (-Real.pi) Real.pi)
    (hg_int : ∀ g ∈ classDVU_3 V U q, IntervalIntegrable (fun ω ↦ (spectralPairing (g ω)
      (factoredUG d τ (θOf (f₀, g₀)) (ψOf (f₀, g₀)) (φOf (f₀, g₀)) b_seq a_seq a_tau ω)
      (factoredUG d τ (θOf (f₀, g₀)) (ψOf (f₀, g₀)) (φOf (f₀, g₀)) b_seq a_seq a_tau ω)).re)
      volume (-Real.pi) Real.pi)
    (hbd_f : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ι, |α_f k ^ 2 + γ k ω| ≤ C)
    (hf_loew : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), let θ₀ := θOf (f₀, g₀)
      let r_f := factoredR0F θ₀ (ψOf (f₀, g₀)) (φOf (f₀, g₀)) b_seq a_tau ω
      LoewnerLe (rankOne ℂ r_f r_f) (transposeOp (causalSeries θ₀ ω) ∘L
        diagOp (fun k ↦ α_f k ^ 2 + γ k ω) ∘L conjOp (causalSeries θ₀ ω)))
    (hf_cs_op : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), let θ₀ := θOf (f₀, g₀)
      let ψ₀ := ψOf (f₀, g₀); let r_f := factoredR0F θ₀ ψ₀ (φOf (f₀, g₀)) b_seq a_tau ω
      transposeOp (causalSeries ψ₀ ω ∘L f₀ ω) ∘L (transposeOp (causalSeries θ₀ ω) ∘L
        diagOp (fun k ↦ α_f k ^ 2 + γ k ω) ∘L conjOp (causalSeries θ₀ ω) - rankOne ℂ r_f r_f) = 0)
    (hγ_nonpos : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), ∀ k : ι, γ k ω ≤ 0)
    (hγ_cs : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      ∀ k : ι, γ k ω * ((opEntry (f₀ ω) k k).re - (1 - ε) * (opEntry (f₁ ω) k k).re) = 0)
    (hbd_g : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ι, |β k ^ 2 + γ₁ k ω + γ₂ k ω| ≤ C)
    (hg_loew : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), let θ₀ := θOf (f₀, g₀)
      let r_g := factoredR0G d τ θ₀ (ψOf (f₀, g₀)) (φOf (f₀, g₀)) b_seq a_seq a_tau ω
      LoewnerLe (rankOne ℂ r_g r_g) (transposeOp (causalSeries θ₀ ω) ∘L
        diagOp (fun k ↦ β k ^ 2 + γ₁ k ω + γ₂ k ω) ∘L conjOp (causalSeries θ₀ ω)))
    (hg_cs_op : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), let θ₀ := θOf (f₀, g₀)
      let ψ₀ := ψOf (f₀, g₀); let r_g := factoredR0G d τ θ₀ ψ₀ (φOf (f₀, g₀)) b_seq a_seq a_tau ω
      transposeOp (causalSeries ψ₀ ω ∘L g₀ ω) ∘L (transposeOp (causalSeries θ₀ ω) ∘L
        diagOp (fun k ↦ β k ^ 2 + γ₁ k ω + γ₂ k ω) ∘L conjOp (causalSeries θ₀ ω) -
        rankOne ℂ r_g r_g) = 0)
    (hγ₁_nonpos : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), ∀ k : ι, γ₁ k ω ≤ 0)
    (hγ₁_cs : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      ∀ k : ι, γ₁ k ω * ((opEntry (g₀ ω) k k).re - (opEntry (V ω) k k).re) = 0)
    (hγ₂_nonneg : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), ∀ k : ι, 0 ≤ γ₂ k ω)
    (hγ₂_cs : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      ∀ k : ι, γ₂ k ω * ((opEntry (U ω) k k).re - (opEntry (g₀ ω) k k).re) = 0) :
    IsSaddlePointOn (admissibleCharSet d τ B A (classDEps_3 d τ ε f₁ p ×ˢ classDVU_3 V U q))
      (classDEps_3 d τ ε f₁ p ×ˢ classDVU_3 V U q) (fun h fg ↦ predictionMSE d τ fg.1 fg.2 B A h)
      (optimalSpectralChar d τ g₀ (pInvOf (f₀, g₀)) B A_tau (trigSeries (pInvAction (θOf (f₀, g₀))
        (fun j ↦ b_seq j - tAction (ψOf (f₀, g₀)) (φOf (f₀, g₀)) a_tau j)))) (f₀, g₀) ∧
    IsLeastFavorable (fun h fg ↦ predictionMSE d τ fg.1 fg.2 B A h) (fun fg ↦ optimalSpectralChar
      d τ fg.2 (pInvOf fg) B A_tau (trigSeries (pInvAction (θOf fg) (fun j ↦ b_seq j - tAction
        (ψOf fg) (φOf fg) a_tau j)))) (classDEps_3 d τ ε f₁ p ×ˢ classDVU_3 V U q) (f₀, g₀) ∧
    IsMinimaxRobust (fun h fg ↦ predictionMSE d τ fg.1 fg.2 B A h) (admissibleCharSet d τ B A
      (classDEps_3 d τ ε f₁ p ×ˢ classDVU_3 V U q)) (classDEps_3 d τ ε f₁ p ×ˢ classDVU_3 V U q)
      (optimalSpectralChar d τ g₀ (pInvOf (f₀, g₀)) B A_tau (trigSeries (pInvAction (θOf (f₀, g₀))
        (fun j ↦ b_seq j - tAction (ψOf (f₀, g₀)) (φOf (f₀, g₀)) a_tau j)))) := by
  subst hA_ser hB_ser hAtau_ser; have h₀ := Set.mk_mem_prod hf₀ hg₀
  exact factored_minimax_helper hτ hf₀ hg₀ ha_sum hb_sum hat_sum hψ_sum hθ_sum hφ_sum hψθ hθψ
    hspec hg_fact hfact hA hf_int hg_int
    (fun _ hf ↦ optimality_DEps_3 hτ hε hf₀ hf (ae_hasFiniteTrace_of_mem_classDEps_3 hτ hp_sum
      hf₀) (ae_hasFiniteTrace_of_mem_classDEps_3 hτ hp_sum hf) (hf_int f₀ hf₀) (hf_int _ hf)
      (α_f := α_f) (γ := γ) hbd_f (factored_loewner_diagOp (hψ_sum _ h₀) (hθ_sum _ h₀)
        (hψθ _ h₀) (hθψ _ h₀) (fun ω k ↦ α_f k ^ 2 + γ k ω) (factoredUF_def _ _ _ _ _) hf_loew)
      (factored_cs_diagOp (hψ_sum _ h₀) (hθ_sum _ h₀) (hψθ _ h₀) (hθψ _ h₀)
        (fun ω k ↦ α_f k ^ 2 + γ k ω) f₀ (factoredUF_def _ _ _ _ _) hf_cs_op)
      hγ_nonpos hγ_cs hsum_f)
    (fun _ hg ↦ optimality_DVU_3 hg₀ hg (ae_hasFiniteTrace_of_mem_classDVU_3 hq_sum hg₀)
      (ae_hasFiniteTrace_of_mem_classDVU_3 hq_sum hg) (hg_int g₀ hg₀) (hg_int _ hg)
      (β := β) (γ₁ := γ₁) (γ₂ := γ₂) hbd_g (factored_loewner_diagOp (hψ_sum _ h₀) (hθ_sum _ h₀)
        (hψθ _ h₀) (hθψ _ h₀) (fun ω k ↦ β k ^ 2 + γ₁ k ω + γ₂ k ω)
        (factoredUG_def _ _ _ _ _ _ _ _) hg_loew)
      (factored_cs_diagOp (hψ_sum _ h₀) (hθ_sum _ h₀) (hψθ _ h₀) (hθψ _ h₀)
        (fun ω k ↦ β k ^ 2 + γ₁ k ω + γ₂ k ω) g₀ (factoredUG_def _ _ _ _ _ _ _ _) hg_cs_op)
      hγ₁_nonpos hγ₁_cs hγ₂_nonneg hγ₂_cs hsum_g)

/-- Factored minimax robustness on `classDEps_4 ×ˢ classDVU_4`. -/
theorem theorem_5_5_factored_DEps_DVU_k4 {ι : Type*} {d τ : ℕ} (hτ : 0 < τ) {ε : ℝ}
    (hε : 0 ≤ ε) {f₁ : ℝ → HOp ι} {B₁ : HOp ι} {p : ℝ} {V U : ℝ → HOp ι} {B₂ : HOp ι}
    {q : ℝ} {B A A_tau : ℝ → HVec ι} {b_seq a_seq a_tau : ℕ → HVec ι}
    {ψOf θOf φOf : (ℝ → HOp ι) × (ℝ → HOp ι) → ℕ → HOp ι} {pInvOf : (ℝ → HOp ι) ×
      (ℝ → HOp ι) → ℝ → HOp ι} {f₀ g₀ : ℝ → HOp ι} {α_f β : ℝ} {γ' γ₁' γ₂' : ℝ → ℝ}
    (hB₁ : B₁.IsPositive) (hB₂ : B₂.IsPositive)
    (hf₀ : f₀ ∈ classDEps_4 d τ ε f₁ B₁ p) (hg₀ : g₀ ∈ classDVU_4 V U B₂ q)
    (ha_sum : Summable fun j ↦ ‖a_seq j‖) (hb_sum : Summable fun j ↦ ‖b_seq j‖)
    (hat_sum : Summable fun j ↦ ‖a_tau j‖)
    (hψ_sum : ∀ fg ∈ classDEps_4 d τ ε f₁ B₁ p ×ˢ classDVU_4 V U B₂ q,
      Summable fun k ↦ ‖ψOf fg k‖)
    (hθ_sum : ∀ fg ∈ classDEps_4 d τ ε f₁ B₁ p ×ˢ classDVU_4 V U B₂ q,
      Summable fun k ↦ ‖θOf fg k‖)
    (hφ_sum : ∀ fg ∈ classDEps_4 d τ ε f₁ B₁ p ×ˢ classDVU_4 V U B₂ q,
      Summable fun m ↦ ‖φOf fg m‖)
    (hA_ser : A = trigSeries a_seq) (hB_ser : B = trigSeries b_seq)
    (hAtau_ser : A_tau = trigSeries a_tau)
    (hψθ : ∀ fg ∈ classDEps_4 d τ ε f₁ B₁ p ×ˢ classDVU_4 V U B₂ q, ∀ n,
      ∑ r ∈ Finset.range (n + 1), ψOf fg r ∘L θOf fg (n - r) = if n = 0 then 1 else 0)
    (hθψ : ∀ fg ∈ classDEps_4 d τ ε f₁ B₁ p ×ˢ classDVU_4 V U B₂ q, ∀ n,
      ∑ r ∈ Finset.range (n + 1), θOf fg r ∘L ψOf fg (n - r) = if n = 0 then 1 else 0)
    (hspec : ∀ fg ∈ classDEps_4 d τ ε f₁ B₁ p ×ˢ classDVU_4 V U B₂ q, ∀ᵐ ω ∂volume.restrict
      (Set.Ioc (-Real.pi) Real.pi), (fg.1 ω).IsPositive ∧ (fg.2 ω).IsPositive ∧
        pInvOf fg ω ∘L combinedDensity d fg.1 fg.2 ω = 1 ∧
        combinedDensity d fg.1 fg.2 ω ∘L pInvOf fg ω = 1)
    (hg_fact : ∀ fg ∈ classDEps_4 d τ ε f₁ B₁ p ×ˢ classDVU_4 V U B₂ q, ∀ᵐ ω ∂volume.restrict
      (Set.Ioc (-Real.pi) Real.pi), fg.2 ω = causalSeries (φOf fg) ω ∘L
        (causalSeries (φOf fg) ω).adjoint)
    (hfact : ∀ fg ∈ classDEps_4 d τ ε f₁ B₁ p ×ˢ classDVU_4 V U B₂ q, ∀ᵐ ω ∂volume.restrict
      (Set.Ioc (-Real.pi) Real.pi), (incWeight d τ ω : ℂ) • combinedDensity d fg.1 fg.2 ω =
        causalSeries (θOf fg) ω ∘L (causalSeries (θOf fg) ω).adjoint)
    (hA : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      A_tau ω = (1 - cexp (I * ω * τ)) ^ d • A ω)
    (hf_int : ∀ f ∈ classDEps_4 d τ ε f₁ B₁ p, IntervalIntegrable (fun ω ↦ incWeight d τ ω *
      (spectralPairing (f ω) (factoredUF (θOf (f₀, g₀)) (ψOf (f₀, g₀)) (φOf (f₀, g₀))
        b_seq a_tau ω) (factoredUF (θOf (f₀, g₀)) (ψOf (f₀, g₀)) (φOf (f₀, g₀))
        b_seq a_tau ω)).re) volume (-Real.pi) Real.pi)
    (hg_int : ∀ g ∈ classDVU_4 V U B₂ q, IntervalIntegrable (fun ω ↦ (spectralPairing (g ω)
      (factoredUG d τ (θOf (f₀, g₀)) (ψOf (f₀, g₀)) (φOf (f₀, g₀)) b_seq a_seq a_tau ω)
      (factoredUG d τ (θOf (f₀, g₀)) (ψOf (f₀, g₀)) (φOf (f₀, g₀)) b_seq a_seq a_tau ω)).re)
      volume (-Real.pi) Real.pi)
    (hf_loew : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), let θ₀ := θOf (f₀, g₀)
      let r_f := factoredR0F θ₀ (ψOf (f₀, g₀)) (φOf (f₀, g₀)) b_seq a_tau ω
      LoewnerLe (rankOne ℂ r_f r_f) (((α_f ^ 2 + γ' ω : ℝ) : ℂ) •
        (transposeOp (causalSeries θ₀ ω) ∘L transposeOp B₁ ∘L conjOp (causalSeries θ₀ ω))))
    (hf_cs_op : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), let θ₀ := θOf (f₀, g₀)
      let ψ₀ := ψOf (f₀, g₀); let r_f := factoredR0F θ₀ ψ₀ (φOf (f₀, g₀)) b_seq a_tau ω
      transposeOp (causalSeries ψ₀ ω ∘L f₀ ω) ∘L (((α_f ^ 2 + γ' ω : ℝ) : ℂ) •
        (transposeOp (causalSeries θ₀ ω) ∘L transposeOp B₁ ∘L conjOp (causalSeries θ₀ ω)) -
        rankOne ℂ r_f r_f) = 0)
    (hγ_nonpos : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), γ' ω ≤ 0)
    (hγ_cs : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      γ' ω * (opInner B₁ (f₀ ω) - (1 - ε) * opInner B₁ (f₁ ω)) = 0)
    (hg_loew : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), let θ₀ := θOf (f₀, g₀)
      let r_g := factoredR0G d τ θ₀ (ψOf (f₀, g₀)) (φOf (f₀, g₀)) b_seq a_seq a_tau ω
      LoewnerLe (rankOne ℂ r_g r_g) (((β ^ 2 + γ₁' ω + γ₂' ω : ℝ) : ℂ) •
        (transposeOp (causalSeries θ₀ ω) ∘L transposeOp B₂ ∘L conjOp (causalSeries θ₀ ω))))
    (hg_cs_op : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), let θ₀ := θOf (f₀, g₀)
      let ψ₀ := ψOf (f₀, g₀); let r_g := factoredR0G d τ θ₀ ψ₀ (φOf (f₀, g₀)) b_seq a_seq a_tau ω
      transposeOp (causalSeries ψ₀ ω ∘L g₀ ω) ∘L (((β ^ 2 + γ₁' ω + γ₂' ω : ℝ) : ℂ) •
        (transposeOp (causalSeries θ₀ ω) ∘L transposeOp B₂ ∘L conjOp (causalSeries θ₀ ω)) -
        rankOne ℂ r_g r_g) = 0)
    (hγ₁_nonpos : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), γ₁' ω ≤ 0)
    (hγ₁_cs : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      γ₁' ω * (opInner B₂ (g₀ ω) - opInner B₂ (V ω)) = 0)
    (hγ₂_nonneg : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), 0 ≤ γ₂' ω)
    (hγ₂_cs : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      γ₂' ω * (opInner B₂ (U ω) - opInner B₂ (g₀ ω)) = 0) :
    IsSaddlePointOn (admissibleCharSet d τ B A (classDEps_4 d τ ε f₁ B₁ p ×ˢ classDVU_4 V U B₂ q))
      (classDEps_4 d τ ε f₁ B₁ p ×ˢ classDVU_4 V U B₂ q) (fun h fg ↦ predictionMSE d τ fg.1 fg.2
        B A h) (optimalSpectralChar d τ g₀ (pInvOf (f₀, g₀)) B A_tau (trigSeries (pInvAction
        (θOf (f₀, g₀)) (fun j ↦ b_seq j - tAction (ψOf (f₀, g₀)) (φOf (f₀, g₀)) a_tau j))))
      (f₀, g₀) ∧
    IsLeastFavorable (fun h fg ↦ predictionMSE d τ fg.1 fg.2 B A h) (fun fg ↦ optimalSpectralChar
      d τ fg.2 (pInvOf fg) B A_tau (trigSeries (pInvAction (θOf fg) (fun j ↦ b_seq j - tAction
        (ψOf fg) (φOf fg) a_tau j)))) (classDEps_4 d τ ε f₁ B₁ p ×ˢ classDVU_4 V U B₂ q)
      (f₀, g₀) ∧
    IsMinimaxRobust (fun h fg ↦ predictionMSE d τ fg.1 fg.2 B A h) (admissibleCharSet d τ B A
      (classDEps_4 d τ ε f₁ B₁ p ×ˢ classDVU_4 V U B₂ q)) (classDEps_4 d τ ε f₁ B₁ p ×ˢ
      classDVU_4 V U B₂ q) (optimalSpectralChar d τ g₀ (pInvOf (f₀, g₀)) B A_tau (trigSeries
        (pInvAction (θOf (f₀, g₀)) (fun j ↦ b_seq j - tAction (ψOf (f₀, g₀)) (φOf (f₀, g₀))
          a_tau j)))) := by
  subst hA_ser hB_ser hAtau_ser; have h₀ := Set.mk_mem_prod hf₀ hg₀
  exact factored_minimax_helper hτ hf₀ hg₀ ha_sum hb_sum hat_sum hψ_sum hθ_sum hφ_sum hψθ hθψ
    hspec hg_fact hfact hA hf_int hg_int
    (fun _ hf ↦ optimality_DEps_4 (α_f := α_f) (γ' := γ') hε hB₁ hf₀ hf (hf_int f₀ hf₀)
      (hf_int _ hf) (factored_loewner_smul (hψ_sum _ h₀) (hθ_sum _ h₀) (hψθ _ h₀) (hθψ _ h₀)
        (fun ω ↦ α_f ^ 2 + γ' ω) hB₁.isSelfAdjoint (factoredUF_def _ _ _ _ _) hf_loew)
      (factored_cs_smul (hψ_sum _ h₀) (hθ_sum _ h₀) (hψθ _ h₀) (hθψ _ h₀)
        (fun ω ↦ α_f ^ 2 + γ' ω) B₁ f₀ (factoredUF_def _ _ _ _ _) hf_cs_op) hγ_nonpos hγ_cs)
    (fun _ hg ↦ optimality_DVU_4 (β := β) (γ₁' := γ₁') (γ₂' := γ₂') hg₀ hg (hg_int g₀ hg₀)
      (hg_int _ hg) (factored_loewner_smul (hψ_sum _ h₀) (hθ_sum _ h₀) (hψθ _ h₀) (hθψ _ h₀)
        (fun ω ↦ β ^ 2 + γ₁' ω + γ₂' ω) hB₂.isSelfAdjoint
        (factoredUG_def _ _ _ _ _ _ _ _) hg_loew)
      (factored_cs_smul (hψ_sum _ h₀) (hθ_sum _ h₀) (hψθ _ h₀) (hθψ _ h₀)
        (fun ω ↦ β ^ 2 + γ₁' ω + γ₂' ω) B₂ g₀ (factoredUG_def _ _ _ _ _ _ _ _) hg_cs_op)
      hγ₁_nonpos hγ₁_cs hγ₂_nonneg hγ₂_cs)

/-! ### 3. Factored Known-Noise Theorem 5.6 on `D_ε^k` (`k = 1, 2, 3, 4`) -/

/-- Factored known-noise minimax robustness on `classDEps_1`. -/
theorem theorem_5_6_factored_knownG_DEps_k1 {ι : Type*} {d τ : ℕ} (hτ : 0 < τ) {ε : ℝ}
    (hε : 0 ≤ ε) {f₁ : ℝ → HOp ι} {P : HOp ι} {g : ℝ → HOp ι} {φ₀ : ℕ → HOp ι}
    {B A A_tau : ℝ → HVec ι} {b_seq a_seq a_tau : ℕ → HVec ι} {ψOf θOf : (ℝ → HOp ι) → ℕ →
      HOp ι} {pInvOf : (ℝ → HOp ι) → ℝ → HOp ι} {f₀ : ℝ → HOp ι} {α_f : HVec ι} {Γ : ℝ → HOp ι}
    (hf₀ : f₀ ∈ classDEps_1 d τ ε f₁ P) (hφ₀_sum : Summable fun m ↦ ‖φ₀ m‖)
    (ha_sum : Summable fun j ↦ ‖a_seq j‖) (hb_sum : Summable fun j ↦ ‖b_seq j‖)
    (hat_sum : Summable fun j ↦ ‖a_tau j‖)
    (hψ_sum : ∀ f ∈ classDEps_1 d τ ε f₁ P, Summable fun k ↦ ‖ψOf f k‖)
    (hθ_sum : ∀ f ∈ classDEps_1 d τ ε f₁ P, Summable fun k ↦ ‖θOf f k‖)
    (hA_ser : A = trigSeries a_seq) (hB_ser : B = trigSeries b_seq)
    (hAtau_ser : A_tau = trigSeries a_tau)
    (hψθ : ∀ f ∈ classDEps_1 d τ ε f₁ P, ∀ n,
      ∑ r ∈ Finset.range (n + 1), ψOf f r ∘L θOf f (n - r) = if n = 0 then 1 else 0)
    (hθψ : ∀ f ∈ classDEps_1 d τ ε f₁ P, ∀ n,
      ∑ r ∈ Finset.range (n + 1), θOf f r ∘L ψOf f (n - r) = if n = 0 then 1 else 0)
    (hspec : ∀ f ∈ classDEps_1 d τ ε f₁ P, ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (f ω).IsPositive ∧ (g ω).IsPositive ∧
      pInvOf f ω ∘L combinedDensity d f g ω = 1 ∧ combinedDensity d f g ω ∘L pInvOf f ω = 1)
    (hg_fact : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      g ω = causalSeries φ₀ ω ∘L (causalSeries φ₀ ω).adjoint)
    (hfact : ∀ f ∈ classDEps_1 d τ ε f₁ P, ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (incWeight d τ ω : ℂ) • combinedDensity d f g ω =
        causalSeries (θOf f) ω ∘L (causalSeries (θOf f) ω).adjoint)
    (hA : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      A_tau ω = (1 - cexp (I * ω * τ)) ^ d • A ω)
    (hf_int : ∀ f ∈ classDEps_1 d τ ε f₁ P, IntervalIntegrable (fun ω ↦ incWeight d τ ω *
      (spectralPairing (f ω) (factoredUF (θOf f₀) (ψOf f₀) φ₀ b_seq a_tau ω)
        (factoredUF (θOf f₀) (ψOf f₀) φ₀ b_seq a_tau ω)).re) volume (-Real.pi) Real.pi)
    (hRf_eq : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), let θ₀ := θOf f₀
      let r_f := factoredR0F θ₀ (ψOf f₀) φ₀ b_seq a_tau ω
      rankOne ℂ r_f r_f = transposeOp (causalSeries θ₀ ω) ∘L (rankOne ℂ α_f α_f + Γ ω) ∘L
        conjOp (causalSeries θ₀ ω))
    (hΓ_neg : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), (-Γ ω).IsPositive)
    (hΓ_cs : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      transposeOp (Γ ω) ∘L (f₀ ω - ((1 - ε : ℝ) : ℂ) • f₁ ω) = 0) :
    IsSaddlePointOn (admissibleCharSet d τ B A (classDEps_1 d τ ε f₁ P ×ˢ {g}))
      (classDEps_1 d τ ε f₁ P) (fun h f ↦ predictionMSE d τ f g B A h) (optimalSpectralChar d τ g
        (pInvOf f₀) B A_tau (trigSeries (pInvAction (θOf f₀) (fun j ↦ b_seq j - tAction
          (ψOf f₀) φ₀ a_tau j)))) f₀ ∧
    IsLeastFavorable (fun h f ↦ predictionMSE d τ f g B A h) (fun f ↦ optimalSpectralChar d τ g
      (pInvOf f) B A_tau (trigSeries (pInvAction (θOf f) (fun j ↦ b_seq j - tAction (ψOf f) φ₀
        a_tau j)))) (classDEps_1 d τ ε f₁ P) f₀ ∧
    IsMinimaxRobust (fun h f ↦ predictionMSE d τ f g B A h) (admissibleCharSet d τ B A
      (classDEps_1 d τ ε f₁ P ×ˢ {g})) (classDEps_1 d τ ε f₁ P) (optimalSpectralChar d τ g
        (pInvOf f₀) B A_tau (trigSeries (pInvAction (θOf f₀) (fun j ↦ b_seq j - tAction
          (ψOf f₀) φ₀ a_tau j)))) := by
  subst hA_ser hB_ser hAtau_ser; exact factored_known_g_minimax_helper hτ hf₀ hφ₀_sum ha_sum
    hb_sum hat_sum hψ_sum hθ_sum hψθ hθψ hspec hg_fact hfact hA hf_int
    (fun _ hf ↦ optimality_DEps_1 (α_f := α_f) (Γ := fun ω ↦ transposeOp (Γ ω)) hε hf₀ hf
      (hf_int f₀ hf₀) (hf_int _ hf) (factored_eq_rankOne_add (hψ_sum _ hf₀) (hθ_sum _ hf₀)
        (hψθ _ hf₀) (hθψ _ hf₀) α_f Γ (factoredUF_def _ _ _ _ _) hRf_eq)
      (hΓ_neg.mono fun _ h ↦ by rwa [← transposeOp_neg, transposeOp_isPositive_iff]) hΓ_cs)

/-- Factored known-noise minimax robustness on `classDEps_2`. -/
theorem theorem_5_6_factored_knownG_DEps_k2 {ι : Type*} {d τ : ℕ} (hτ : 0 < τ) {ε : ℝ}
    (hε : 0 ≤ ε) {f₁ : ℝ → HOp ι} {p : ℝ} {g : ℝ → HOp ι} {φ₀ : ℕ → HOp ι}
    {B A A_tau : ℝ → HVec ι} {b_seq a_seq a_tau : ℕ → HVec ι} {ψOf θOf : (ℝ → HOp ι) → ℕ →
      HOp ι} {pInvOf : (ℝ → HOp ι) → ℝ → HOp ι} {f₀ : ℝ → HOp ι} {α_f : ℝ} {γ : ℝ → ℝ}
    (hf₀ : f₀ ∈ classDEps_2 d τ ε f₁ p) (hφ₀_sum : Summable fun m ↦ ‖φ₀ m‖)
    (ha_sum : Summable fun j ↦ ‖a_seq j‖) (hb_sum : Summable fun j ↦ ‖b_seq j‖)
    (hat_sum : Summable fun j ↦ ‖a_tau j‖)
    (hψ_sum : ∀ f ∈ classDEps_2 d τ ε f₁ p, Summable fun k ↦ ‖ψOf f k‖)
    (hθ_sum : ∀ f ∈ classDEps_2 d τ ε f₁ p, Summable fun k ↦ ‖θOf f k‖)
    (hA_ser : A = trigSeries a_seq) (hB_ser : B = trigSeries b_seq)
    (hAtau_ser : A_tau = trigSeries a_tau)
    (hψθ : ∀ f ∈ classDEps_2 d τ ε f₁ p, ∀ n,
      ∑ r ∈ Finset.range (n + 1), ψOf f r ∘L θOf f (n - r) = if n = 0 then 1 else 0)
    (hθψ : ∀ f ∈ classDEps_2 d τ ε f₁ p, ∀ n,
      ∑ r ∈ Finset.range (n + 1), θOf f r ∘L ψOf f (n - r) = if n = 0 then 1 else 0)
    (hspec : ∀ f ∈ classDEps_2 d τ ε f₁ p, ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (f ω).IsPositive ∧ (g ω).IsPositive ∧
      pInvOf f ω ∘L combinedDensity d f g ω = 1 ∧ combinedDensity d f g ω ∘L pInvOf f ω = 1)
    (hg_fact : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      g ω = causalSeries φ₀ ω ∘L (causalSeries φ₀ ω).adjoint)
    (hfact : ∀ f ∈ classDEps_2 d τ ε f₁ p, ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (incWeight d τ ω : ℂ) • combinedDensity d f g ω =
        causalSeries (θOf f) ω ∘L (causalSeries (θOf f) ω).adjoint)
    (hA : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      A_tau ω = (1 - cexp (I * ω * τ)) ^ d • A ω)
    (hf_int : ∀ f ∈ classDEps_2 d τ ε f₁ p, IntervalIntegrable (fun ω ↦ incWeight d τ ω *
      (spectralPairing (f ω) (factoredUF (θOf f₀) (ψOf f₀) φ₀ b_seq a_tau ω)
        (factoredUF (θOf f₀) (ψOf f₀) φ₀ b_seq a_tau ω)).re) volume (-Real.pi) Real.pi)
    (hf_loew : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), let θ₀ := θOf f₀
      let r_f := factoredR0F θ₀ (ψOf f₀) φ₀ b_seq a_tau ω
      LoewnerLe (rankOne ℂ r_f r_f) (((α_f ^ 2 + γ ω : ℝ) : ℂ) •
        (transposeOp (causalSeries θ₀ ω) ∘L conjOp (causalSeries θ₀ ω))))
    (hf_cs_op : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), let θ₀ := θOf f₀
      let ψ₀ := ψOf f₀; let r_f := factoredR0F θ₀ ψ₀ φ₀ b_seq a_tau ω
      transposeOp (causalSeries ψ₀ ω ∘L f₀ ω) ∘L (((α_f ^ 2 + γ ω : ℝ) : ℂ) •
        (transposeOp (causalSeries θ₀ ω) ∘L conjOp (causalSeries θ₀ ω)) - rankOne ℂ r_f r_f) = 0)
    (hγ_nonpos : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), γ ω ≤ 0)
    (hγ_cs : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      γ ω * (opTrace (f₀ ω) - (1 - ε) * opTrace (f₁ ω)) = 0) :
    IsSaddlePointOn (admissibleCharSet d τ B A (classDEps_2 d τ ε f₁ p ×ˢ {g}))
      (classDEps_2 d τ ε f₁ p) (fun h f ↦ predictionMSE d τ f g B A h) (optimalSpectralChar d τ g
        (pInvOf f₀) B A_tau (trigSeries (pInvAction (θOf f₀) (fun j ↦ b_seq j - tAction
          (ψOf f₀) φ₀ a_tau j)))) f₀ ∧
    IsLeastFavorable (fun h f ↦ predictionMSE d τ f g B A h) (fun f ↦ optimalSpectralChar d τ g
      (pInvOf f) B A_tau (trigSeries (pInvAction (θOf f) (fun j ↦ b_seq j - tAction (ψOf f) φ₀
        a_tau j)))) (classDEps_2 d τ ε f₁ p) f₀ ∧
    IsMinimaxRobust (fun h f ↦ predictionMSE d τ f g B A h) (admissibleCharSet d τ B A
      (classDEps_2 d τ ε f₁ p ×ˢ {g})) (classDEps_2 d τ ε f₁ p) (optimalSpectralChar d τ g
        (pInvOf f₀) B A_tau (trigSeries (pInvAction (θOf f₀) (fun j ↦ b_seq j - tAction
          (ψOf f₀) φ₀ a_tau j)))) := by
  subst hA_ser hB_ser hAtau_ser; exact factored_known_g_minimax_helper hτ hf₀ hφ₀_sum ha_sum
    hb_sum hat_sum hψ_sum hθ_sum hψθ hθψ hspec hg_fact hfact hA hf_int
    (fun _ hf ↦ optimality_DEps_2 (α_f := α_f) (γ := γ) hε hf₀ hf (hf_int f₀ hf₀) (hf_int _ hf)
      (factored_loewner_smul (hψ_sum _ hf₀) (hθ_sum _ hf₀) (hψθ _ hf₀) (hθψ _ hf₀)
        (fun ω ↦ α_f ^ 2 + γ ω) (IsSelfAdjoint.one (HOp ι)) (factoredUF_def _ _ _ _ _)
        (hf_loew.mono fun _ hω ↦ by simpa only [transposeOp_one, clm_one_comp] using hω))
      (factored_cs_smul (hψ_sum _ hf₀) (hθ_sum _ hf₀) (hψθ _ hf₀) (hθψ _ hf₀)
        (fun ω ↦ α_f ^ 2 + γ ω) 1 f₀ (factoredUF_def _ _ _ _ _)
        (hf_cs_op.mono fun _ hω ↦ by simpa only [transposeOp_one, clm_one_comp] using hω))
      hγ_nonpos hγ_cs)

/-- Factored known-noise minimax robustness on `classDEps_3`. -/
theorem theorem_5_6_factored_knownG_DEps_k3 {ι : Type*} [Countable ι] {d τ : ℕ} (hτ : 0 < τ)
    {ε : ℝ} (hε : 0 ≤ ε) {f₁ : ℝ → HOp ι} {p : ι → ℝ} {g : ℝ → HOp ι} {φ₀ : ℕ → HOp ι}
    {B A A_tau : ℝ → HVec ι} {b_seq a_seq a_tau : ℕ → HVec ι} {ψOf θOf : (ℝ → HOp ι) → ℕ →
      HOp ι} {pInvOf : (ℝ → HOp ι) → ℝ → HOp ι} {f₀ : ℝ → HOp ι} {α_f : ι → ℝ} {γ : ι → ℝ → ℝ}
    (hf₀ : f₀ ∈ classDEps_3 d τ ε f₁ p) (hp_sum : Summable p)
    (hsum_f : Summable fun k ↦ α_f k ^ 2 * p k) (hφ₀_sum : Summable fun m ↦ ‖φ₀ m‖)
    (ha_sum : Summable fun j ↦ ‖a_seq j‖) (hb_sum : Summable fun j ↦ ‖b_seq j‖)
    (hat_sum : Summable fun j ↦ ‖a_tau j‖)
    (hψ_sum : ∀ f ∈ classDEps_3 d τ ε f₁ p, Summable fun k ↦ ‖ψOf f k‖)
    (hθ_sum : ∀ f ∈ classDEps_3 d τ ε f₁ p, Summable fun k ↦ ‖θOf f k‖)
    (hA_ser : A = trigSeries a_seq) (hB_ser : B = trigSeries b_seq)
    (hAtau_ser : A_tau = trigSeries a_tau)
    (hψθ : ∀ f ∈ classDEps_3 d τ ε f₁ p, ∀ n,
      ∑ r ∈ Finset.range (n + 1), ψOf f r ∘L θOf f (n - r) = if n = 0 then 1 else 0)
    (hθψ : ∀ f ∈ classDEps_3 d τ ε f₁ p, ∀ n,
      ∑ r ∈ Finset.range (n + 1), θOf f r ∘L ψOf f (n - r) = if n = 0 then 1 else 0)
    (hspec : ∀ f ∈ classDEps_3 d τ ε f₁ p, ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (f ω).IsPositive ∧ (g ω).IsPositive ∧
      pInvOf f ω ∘L combinedDensity d f g ω = 1 ∧ combinedDensity d f g ω ∘L pInvOf f ω = 1)
    (hg_fact : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      g ω = causalSeries φ₀ ω ∘L (causalSeries φ₀ ω).adjoint)
    (hfact : ∀ f ∈ classDEps_3 d τ ε f₁ p, ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (incWeight d τ ω : ℂ) • combinedDensity d f g ω =
        causalSeries (θOf f) ω ∘L (causalSeries (θOf f) ω).adjoint)
    (hA : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      A_tau ω = (1 - cexp (I * ω * τ)) ^ d • A ω)
    (hf_int : ∀ f ∈ classDEps_3 d τ ε f₁ p, IntervalIntegrable (fun ω ↦ incWeight d τ ω *
      (spectralPairing (f ω) (factoredUF (θOf f₀) (ψOf f₀) φ₀ b_seq a_tau ω)
        (factoredUF (θOf f₀) (ψOf f₀) φ₀ b_seq a_tau ω)).re) volume (-Real.pi) Real.pi)
    (hbd_f : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ι, |α_f k ^ 2 + γ k ω| ≤ C)
    (hf_loew : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), let θ₀ := θOf f₀
      let r_f := factoredR0F θ₀ (ψOf f₀) φ₀ b_seq a_tau ω
      LoewnerLe (rankOne ℂ r_f r_f) (transposeOp (causalSeries θ₀ ω) ∘L
        diagOp (fun k ↦ α_f k ^ 2 + γ k ω) ∘L conjOp (causalSeries θ₀ ω)))
    (hf_cs_op : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), let θ₀ := θOf f₀
      let ψ₀ := ψOf f₀; let r_f := factoredR0F θ₀ ψ₀ φ₀ b_seq a_tau ω
      transposeOp (causalSeries ψ₀ ω ∘L f₀ ω) ∘L (transposeOp (causalSeries θ₀ ω) ∘L
        diagOp (fun k ↦ α_f k ^ 2 + γ k ω) ∘L conjOp (causalSeries θ₀ ω) - rankOne ℂ r_f r_f) = 0)
    (hγ_nonpos : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), ∀ k : ι, γ k ω ≤ 0)
    (hγ_cs : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      ∀ k : ι, γ k ω * ((opEntry (f₀ ω) k k).re - (1 - ε) * (opEntry (f₁ ω) k k).re) = 0) :
    IsSaddlePointOn (admissibleCharSet d τ B A (classDEps_3 d τ ε f₁ p ×ˢ {g}))
      (classDEps_3 d τ ε f₁ p) (fun h f ↦ predictionMSE d τ f g B A h) (optimalSpectralChar d τ g
        (pInvOf f₀) B A_tau (trigSeries (pInvAction (θOf f₀) (fun j ↦ b_seq j - tAction
          (ψOf f₀) φ₀ a_tau j)))) f₀ ∧
    IsLeastFavorable (fun h f ↦ predictionMSE d τ f g B A h) (fun f ↦ optimalSpectralChar d τ g
      (pInvOf f) B A_tau (trigSeries (pInvAction (θOf f) (fun j ↦ b_seq j - tAction (ψOf f) φ₀
        a_tau j)))) (classDEps_3 d τ ε f₁ p) f₀ ∧
    IsMinimaxRobust (fun h f ↦ predictionMSE d τ f g B A h) (admissibleCharSet d τ B A
      (classDEps_3 d τ ε f₁ p ×ˢ {g})) (classDEps_3 d τ ε f₁ p) (optimalSpectralChar d τ g
        (pInvOf f₀) B A_tau (trigSeries (pInvAction (θOf f₀) (fun j ↦ b_seq j - tAction
          (ψOf f₀) φ₀ a_tau j)))) := by
  subst hA_ser hB_ser hAtau_ser; exact factored_known_g_minimax_helper hτ hf₀ hφ₀_sum ha_sum
    hb_sum hat_sum hψ_sum hθ_sum hψθ hθψ hspec hg_fact hfact hA hf_int
    (fun _ hf ↦ optimality_DEps_3 hτ hε hf₀ hf (ae_hasFiniteTrace_of_mem_classDEps_3 hτ hp_sum
      hf₀) (ae_hasFiniteTrace_of_mem_classDEps_3 hτ hp_sum hf) (hf_int f₀ hf₀) (hf_int _ hf)
      (α_f := α_f) (γ := γ) hbd_f (factored_loewner_diagOp (hψ_sum _ hf₀) (hθ_sum _ hf₀)
        (hψθ _ hf₀) (hθψ _ hf₀) (fun ω k ↦ α_f k ^ 2 + γ k ω) (factoredUF_def _ _ _ _ _) hf_loew)
      (factored_cs_diagOp (hψ_sum _ hf₀) (hθ_sum _ hf₀) (hψθ _ hf₀) (hθψ _ hf₀)
        (fun ω k ↦ α_f k ^ 2 + γ k ω) f₀ (factoredUF_def _ _ _ _ _) hf_cs_op)
      hγ_nonpos hγ_cs hsum_f)

/-- Factored known-noise minimax robustness on `classDEps_4`. -/
theorem theorem_5_6_factored_knownG_DEps_k4 {ι : Type*} {d τ : ℕ} (hτ : 0 < τ) {ε : ℝ}
    (hε : 0 ≤ ε) {f₁ : ℝ → HOp ι} {B₁ : HOp ι} {p : ℝ} {g : ℝ → HOp ι} {φ₀ : ℕ → HOp ι}
    {B A A_tau : ℝ → HVec ι} {b_seq a_seq a_tau : ℕ → HVec ι} {ψOf θOf : (ℝ → HOp ι) → ℕ →
      HOp ι} {pInvOf : (ℝ → HOp ι) → ℝ → HOp ι} {f₀ : ℝ → HOp ι} {α_f : ℝ} {γ' : ℝ → ℝ}
    (hB₁ : B₁.IsPositive) (hf₀ : f₀ ∈ classDEps_4 d τ ε f₁ B₁ p)
    (hφ₀_sum : Summable fun m ↦ ‖φ₀ m‖) (ha_sum : Summable fun j ↦ ‖a_seq j‖)
    (hb_sum : Summable fun j ↦ ‖b_seq j‖) (hat_sum : Summable fun j ↦ ‖a_tau j‖)
    (hψ_sum : ∀ f ∈ classDEps_4 d τ ε f₁ B₁ p, Summable fun k ↦ ‖ψOf f k‖)
    (hθ_sum : ∀ f ∈ classDEps_4 d τ ε f₁ B₁ p, Summable fun k ↦ ‖θOf f k‖)
    (hA_ser : A = trigSeries a_seq) (hB_ser : B = trigSeries b_seq)
    (hAtau_ser : A_tau = trigSeries a_tau)
    (hψθ : ∀ f ∈ classDEps_4 d τ ε f₁ B₁ p, ∀ n,
      ∑ r ∈ Finset.range (n + 1), ψOf f r ∘L θOf f (n - r) = if n = 0 then 1 else 0)
    (hθψ : ∀ f ∈ classDEps_4 d τ ε f₁ B₁ p, ∀ n,
      ∑ r ∈ Finset.range (n + 1), θOf f r ∘L ψOf f (n - r) = if n = 0 then 1 else 0)
    (hspec : ∀ f ∈ classDEps_4 d τ ε f₁ B₁ p, ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (f ω).IsPositive ∧ (g ω).IsPositive ∧
      pInvOf f ω ∘L combinedDensity d f g ω = 1 ∧ combinedDensity d f g ω ∘L pInvOf f ω = 1)
    (hg_fact : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      g ω = causalSeries φ₀ ω ∘L (causalSeries φ₀ ω).adjoint)
    (hfact : ∀ f ∈ classDEps_4 d τ ε f₁ B₁ p, ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (incWeight d τ ω : ℂ) • combinedDensity d f g ω =
        causalSeries (θOf f) ω ∘L (causalSeries (θOf f) ω).adjoint)
    (hA : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      A_tau ω = (1 - cexp (I * ω * τ)) ^ d • A ω)
    (hf_int : ∀ f ∈ classDEps_4 d τ ε f₁ B₁ p, IntervalIntegrable (fun ω ↦ incWeight d τ ω *
      (spectralPairing (f ω) (factoredUF (θOf f₀) (ψOf f₀) φ₀ b_seq a_tau ω)
        (factoredUF (θOf f₀) (ψOf f₀) φ₀ b_seq a_tau ω)).re) volume (-Real.pi) Real.pi)
    (hf_loew : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), let θ₀ := θOf f₀
      let r_f := factoredR0F θ₀ (ψOf f₀) φ₀ b_seq a_tau ω
      LoewnerLe (rankOne ℂ r_f r_f) (((α_f ^ 2 + γ' ω : ℝ) : ℂ) •
        (transposeOp (causalSeries θ₀ ω) ∘L transposeOp B₁ ∘L conjOp (causalSeries θ₀ ω))))
    (hf_cs_op : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), let θ₀ := θOf f₀
      let ψ₀ := ψOf f₀; let r_f := factoredR0F θ₀ ψ₀ φ₀ b_seq a_tau ω
      transposeOp (causalSeries ψ₀ ω ∘L f₀ ω) ∘L (((α_f ^ 2 + γ' ω : ℝ) : ℂ) •
        (transposeOp (causalSeries θ₀ ω) ∘L transposeOp B₁ ∘L conjOp (causalSeries θ₀ ω)) -
        rankOne ℂ r_f r_f) = 0)
    (hγ_nonpos : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), γ' ω ≤ 0)
    (hγ_cs : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      γ' ω * (opInner B₁ (f₀ ω) - (1 - ε) * opInner B₁ (f₁ ω)) = 0) :
    IsSaddlePointOn (admissibleCharSet d τ B A (classDEps_4 d τ ε f₁ B₁ p ×ˢ {g}))
      (classDEps_4 d τ ε f₁ B₁ p) (fun h f ↦ predictionMSE d τ f g B A h)
      (optimalSpectralChar d τ g (pInvOf f₀) B A_tau (trigSeries (pInvAction (θOf f₀)
        (fun j ↦ b_seq j - tAction (ψOf f₀) φ₀ a_tau j)))) f₀ ∧
    IsLeastFavorable (fun h f ↦ predictionMSE d τ f g B A h) (fun f ↦ optimalSpectralChar d τ g
      (pInvOf f) B A_tau (trigSeries (pInvAction (θOf f) (fun j ↦ b_seq j - tAction (ψOf f) φ₀
        a_tau j)))) (classDEps_4 d τ ε f₁ B₁ p) f₀ ∧
    IsMinimaxRobust (fun h f ↦ predictionMSE d τ f g B A h) (admissibleCharSet d τ B A
      (classDEps_4 d τ ε f₁ B₁ p ×ˢ {g})) (classDEps_4 d τ ε f₁ B₁ p) (optimalSpectralChar d τ g
        (pInvOf f₀) B A_tau (trigSeries (pInvAction (θOf f₀) (fun j ↦ b_seq j - tAction
          (ψOf f₀) φ₀ a_tau j)))) := by
  subst hA_ser hB_ser hAtau_ser; exact factored_known_g_minimax_helper hτ hf₀ hφ₀_sum ha_sum
    hb_sum hat_sum hψ_sum hθ_sum hψθ hθψ hspec hg_fact hfact hA hf_int
    (fun _ hf ↦ optimality_DEps_4 (α_f := α_f) (γ' := γ') hε hB₁ hf₀ hf (hf_int f₀ hf₀)
      (hf_int _ hf) (factored_loewner_smul (hψ_sum _ hf₀) (hθ_sum _ hf₀) (hψθ _ hf₀)
        (hθψ _ hf₀) (fun ω ↦ α_f ^ 2 + γ' ω) hB₁.isSelfAdjoint (factoredUF_def _ _ _ _ _)
        hf_loew)
      (factored_cs_smul (hψ_sum _ hf₀) (hθ_sum _ hf₀) (hψθ _ hf₀) (hθψ _ hf₀)
        (fun ω ↦ α_f ^ 2 + γ' ω) B₁ f₀ (factoredUF_def _ _ _ _ _) hf_cs_op) hγ_nonpos hγ_cs)

end Papers.arxiv_2401_08642
