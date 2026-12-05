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
public import Papers.arxiv_2401_08642.MinimaxFactoredBridge

/-!
# Factored Minimax-Robust Prediction in `D_0^k × D_{1δ}^k` and Known Noise (Theorems 5.2–5.3)

Formalizes factored Theorem 5.2 (`main.tex` L1645–1785) and factored known-noise Theorem 5.3
(`main.tex` L1787–1795) of Maksym Luz and Mikhail Moklyachuk, *Prediction problem for continuous
time stochastic processes with periodically correlated increments observed with noise*,
`arXiv:2401.08642v1`, for the four spectral density classes `D_0^k × D_{1δ}^k` (`k = 1, 2, 3, 4`)
under standard Lean axioms.

## Main declarations

- `theorem_5_2_factored_D0_D1Delta_k1`..`theorem_5_2_factored_D0_D1Delta_k4`
- `theorem_5_3_factored_knownG_D0_k1`..`theorem_5_3_factored_knownG_D0_k4`

## Source correspondence

Cites `main.tex` (`arXiv:2401.08642v1`): Section 5.1 Theorem 5.2
(L1777–1785), factored KKT conditions `\eqref{eq_4_1f_fact_e_n_c}`–`\eqref{eq_5_4c_fact_e_n_c}`
(L1645–1771), and known-noise Theorem 5.3 (L1787–1795).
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
private lemma clm_comp_one {ι : Type*} (M : HOp ι) : M ∘L (1 : HOp ι) = M := by ext1 v; simp

private lemma rankOne_factored_eq_of_conj {ι : Type*} {ψ θ : ℕ → HOp ι} {ω : ℝ}
    (hψ : Summable fun k ↦ ‖ψ k‖) (hθ : Summable fun k ↦ ‖θ k‖)
    (hθψ : ∀ n, ∑ r ∈ Finset.range (n + 1), θ r ∘L ψ (n - r) = if n = 0 then 1 else 0)
    {M : HOp ι} {r : HVec ι}
    (h : rankOne ℂ r r = transposeOp (causalSeries θ ω) ∘L M ∘L conjOp (causalSeries θ ω)) :
    rankOne ℂ (transposeOp (causalSeries ψ ω) r) (transposeOp (causalSeries ψ ω) r) = M := by
  have hBA : transposeOp (causalSeries ψ ω) ∘L transposeOp (causalSeries θ ω) = 1 := by
    rw [← transposeOp_comp, causalSeries_comp_eq_one hθ hψ hθψ ω, transposeOp_one]
  have hCA : conjOp (causalSeries θ ω) ∘L conjOp (causalSeries ψ ω) = 1 := by
    rw [← conjOp_comp, causalSeries_comp_eq_one hθ hψ hθψ ω, conjOp_one]
  calc rankOne ℂ (transposeOp (causalSeries ψ ω) r) (transposeOp (causalSeries ψ ω) r)
      = (transposeOp (causalSeries ψ ω) ∘L rankOne ℂ r r) ∘L
          (transposeOp (causalSeries ψ ω)).adjoint := by
        rw [comp_rankOne, rankOne_comp, ContinuousLinearMap.adjoint_adjoint]
    _ = (transposeOp (causalSeries ψ ω) ∘L transposeOp (causalSeries θ ω)) ∘L M ∘L
          (conjOp (causalSeries θ ω) ∘L conjOp (causalSeries ψ ω)) := by
        rw [adjoint_transposeOp, h]; simp only [ContinuousLinearMap.comp_assoc]
    _ = M := by rw [hBA, hCA, clm_one_comp, clm_comp_one]

private lemma factored_entry_bound {ι : Type*} {ψ θ φ : ℕ → HOp ι} {b a a_tau : ℕ → HVec ι}
    {d τ : ℕ} (hψ : Summable fun k ↦ ‖ψ k‖) (hθ : Summable fun k ↦ ‖θ k‖)
    (hθψ : ∀ n, ∑ r ∈ Finset.range (n + 1), θ r ∘L ψ (n - r) = if n = 0 then 1 else 0)
    (M_g : ℝ → HOp ι) (β : ι → ι → ℝ)
    (heq : ∀ᵐ ω ∂Iocπ, let r := factoredR0G d τ θ ψ φ b a a_tau ω
      rankOne ℂ r r = transposeOp (causalSeries θ ω) ∘L M_g ω ∘L conjOp (causalSeries θ ω))
    (hbd : ∀ᵐ ω ∂Iocπ, ∀ i j : ι, ‖opEntry (M_g ω) i j‖ ≤ β i j) :
    ∀ᵐ ω ∂Iocπ, ∀ i j : ι, ‖opEntry (rankOne ℂ (factoredUG d τ θ ψ φ b a a_tau ω)
      (factoredUG d τ θ ψ φ b a a_tau ω)) i j‖ ≤ β i j := by
  filter_upwards [heq, hbd] with ω hω hbω i j
  rw [factoredUG_def, rankOne_factored_eq_of_conj hψ hθ hθψ hω]; exact hbω i j

private lemma factored_loewner {ι : Type*} {ψ θ : ℕ → HOp ι}
    (hψ : Summable fun k ↦ ‖ψ k‖) (hθ : Summable fun k ↦ ‖θ k‖)
    (hψθ : ∀ n, ∑ r ∈ Finset.range (n + 1), ψ r ∘L θ (n - r) = if n = 0 then 1 else 0)
    (hθψ : ∀ n, ∑ r ∈ Finset.range (n + 1), θ r ∘L ψ (n - r) = if n = 0 then 1 else 0)
    {K K' : ℝ → HOp ι} (hK_sa : ∀ ω, IsSelfAdjoint (K ω)) (hK : ∀ ω, transposeOp (K ω) = K' ω)
    {r u : ℝ → HVec ι} (hu : ∀ ω, u ω = transposeOp (causalSeries ψ ω) (r ω))
    (h : ∀ᵐ ω ∂Iocπ, LoewnerLe (rankOne ℂ (r ω) (r ω))
      (transposeOp (causalSeries θ ω) ∘L K' ω ∘L conjOp (causalSeries θ ω))) :
    ∀ᵐ ω ∂Iocπ, LoewnerLe (rankOne ℂ (conjVec (u ω)) (conjVec (u ω))) (K ω) := by
  filter_upwards [h] with ω hω
  rw [hu ω, loewnerLe_rankOne_factored_iff hψ hθ hψθ hθψ (hK_sa ω) (r ω), hK ω]; exact hω

private lemma factored_cs {ι : Type*} {ψ θ : ℕ → HOp ι}
    (hψ : Summable fun k ↦ ‖ψ k‖) (hθ : Summable fun k ↦ ‖θ k‖)
    (hψθ : ∀ n, ∑ r ∈ Finset.range (n + 1), ψ r ∘L θ (n - r) = if n = 0 then 1 else 0)
    (hθψ : ∀ n, ∑ r ∈ Finset.range (n + 1), θ r ∘L ψ (n - r) = if n = 0 then 1 else 0)
    {K K' : ℝ → HOp ι} (hK : ∀ ω, transposeOp (K ω) = K' ω) (M : ℝ → HOp ι)
    {r u : ℝ → HVec ι} (hu : ∀ ω, u ω = transposeOp (causalSeries ψ ω) (r ω))
    (h : ∀ᵐ ω ∂Iocπ, transposeOp (causalSeries ψ ω ∘L M ω) ∘L
      (transposeOp (causalSeries θ ω) ∘L K' ω ∘L conjOp (causalSeries θ ω) -
        rankOne ℂ (r ω) (r ω)) = 0) :
    ∀ᵐ ω ∂Iocπ, (K ω - rankOne ℂ (conjVec (u ω)) (conjVec (u ω))) ∘L M ω = 0 := by
  filter_upwards [h] with ω hω
  rw [hu ω, comp_eq_zero_rankOne_factored_iff hψ hθ hψθ hθψ (r ω), hK ω]; exact hω

private lemma factored_loewner_smul {ι : Type*} {ψ θ : ℕ → HOp ι}
    (hψ : Summable fun k ↦ ‖ψ k‖) (hθ : Summable fun k ↦ ‖θ k‖)
    (hψθ : ∀ n, ∑ r ∈ Finset.range (n + 1), ψ r ∘L θ (n - r) = if n = 0 then 1 else 0)
    (hθψ : ∀ n, ∑ r ∈ Finset.range (n + 1), θ r ∘L ψ (n - r) = if n = 0 then 1 else 0)
    (c : ℝ → ℝ) {B : HOp ι} (hB_sa : IsSelfAdjoint B)
    {r u : ℝ → HVec ι} (hu : ∀ ω, u ω = transposeOp (causalSeries ψ ω) (r ω))
    (h : ∀ᵐ ω ∂Iocπ, LoewnerLe (rankOne ℂ (r ω) (r ω)) (((c ω : ℝ) : ℂ) •
      (transposeOp (causalSeries θ ω) ∘L transposeOp B ∘L conjOp (causalSeries θ ω)))) :
    ∀ᵐ ω ∂Iocπ,
      LoewnerLe (rankOne ℂ (conjVec (u ω)) (conjVec (u ω))) (((c ω : ℝ) : ℂ) • B) := by
  filter_upwards [h] with ω hω
  rw [hu ω, loewnerLe_rankOne_factored_smul_iff hψ hθ hψθ hθψ (c ω) hB_sa (r ω)]; exact hω

private lemma factored_cs_smul {ι : Type*} {ψ θ : ℕ → HOp ι}
    (hψ : Summable fun k ↦ ‖ψ k‖) (hθ : Summable fun k ↦ ‖θ k‖)
    (hψθ : ∀ n, ∑ r ∈ Finset.range (n + 1), ψ r ∘L θ (n - r) = if n = 0 then 1 else 0)
    (hθψ : ∀ n, ∑ r ∈ Finset.range (n + 1), θ r ∘L ψ (n - r) = if n = 0 then 1 else 0)
    (c : ℝ → ℝ) (B : HOp ι) (M : ℝ → HOp ι)
    {r u : ℝ → HVec ι} (hu : ∀ ω, u ω = transposeOp (causalSeries ψ ω) (r ω))
    (h : ∀ᵐ ω ∂Iocπ, transposeOp (causalSeries ψ ω ∘L M ω) ∘L (((c ω : ℝ) : ℂ) •
      (transposeOp (causalSeries θ ω) ∘L transposeOp B ∘L conjOp (causalSeries θ ω)) -
        rankOne ℂ (r ω) (r ω)) = 0) :
    ∀ᵐ ω ∂Iocπ,
      (((c ω : ℝ) : ℂ) • B - rankOne ℂ (conjVec (u ω)) (conjVec (u ω))) ∘L M ω = 0 := by
  refine factored_cs hψ hθ hψθ hθψ (K' := fun ω ↦ (c ω : ℂ) • transposeOp B)
    (fun ω ↦ transposeOp_smul _ _) M hu ?_
  filter_upwards [h] with ω hω
  simpa only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul] using hω

end FactoredKKTHelpers

/-! ### 2. Factored Product-Class Theorems on `D_0^k × D_{1δ}^k` (`k = 1, 2, 3, 4`) -/

/-- Factored saddle point, least favorability, and minimax robustness on
`classD0_1 ×ˢ classD1Delta_1`. -/
theorem theorem_5_2_factored_D0_D1Delta_k1 {ι : Type*} [Countable ι] {d τ : ℕ} (hτ : 0 < τ)
    {P : HOp ι} {g₁ : ℝ → HOp ι} {δ : ι → ι → ℝ} {B A A_tau : ℝ → HVec ι}
    {b_seq a_seq a_tau : ℕ → HVec ι} {ψOf θOf φOf : (ℝ → HOp ι) × (ℝ → HOp ι) → ℕ → HOp ι}
    {pInvOf : (ℝ → HOp ι) × (ℝ → HOp ι) → ℝ → HOp ι} {f₀ g₀ : ℝ → HOp ι}
    {α_f : HVec ι} {β : ι → ι → ℝ} {M_g : ℝ → HOp ι}
    (hf₀ : f₀ ∈ classD0_1 d τ P) (hg₀ : g₀ ∈ classD1Delta_1 g₁ δ)
    (ha_sum : Summable fun j ↦ ‖a_seq j‖) (hb_sum : Summable fun j ↦ ‖b_seq j‖)
    (hat_sum : Summable fun j ↦ ‖a_tau j‖)
    (hψ_sum : ∀ fg ∈ classD0_1 d τ P ×ˢ classD1Delta_1 g₁ δ, Summable fun k ↦ ‖ψOf fg k‖)
    (hθ_sum : ∀ fg ∈ classD0_1 d τ P ×ˢ classD1Delta_1 g₁ δ, Summable fun k ↦ ‖θOf fg k‖)
    (hφ_sum : ∀ fg ∈ classD0_1 d τ P ×ˢ classD1Delta_1 g₁ δ, Summable fun m ↦ ‖φOf fg m‖)
    (hψθ : ∀ fg ∈ classD0_1 d τ P ×ˢ classD1Delta_1 g₁ δ, ∀ n,
      ∑ r ∈ Finset.range (n + 1), ψOf fg r ∘L θOf fg (n - r) = if n = 0 then 1 else 0)
    (hθψ : ∀ fg ∈ classD0_1 d τ P ×ˢ classD1Delta_1 g₁ δ, ∀ n,
      ∑ r ∈ Finset.range (n + 1), θOf fg r ∘L ψOf fg (n - r) = if n = 0 then 1 else 0)
    (hA_ser : A = trigSeries a_seq) (hB_ser : B = trigSeries b_seq)
    (hAtau_ser : A_tau = trigSeries a_tau)
    (hspec : ∀ fg ∈ classD0_1 d τ P ×ˢ classD1Delta_1 g₁ δ,
      ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), (fg.1 ω).IsPositive ∧
        (fg.2 ω).IsPositive ∧ pInvOf fg ω ∘L combinedDensity d fg.1 fg.2 ω = 1 ∧
        combinedDensity d fg.1 fg.2 ω ∘L pInvOf fg ω = 1)
    (hg_fact : ∀ fg ∈ classD0_1 d τ P ×ˢ classD1Delta_1 g₁ δ,
      ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
        fg.2 ω = causalSeries (φOf fg) ω ∘L (causalSeries (φOf fg) ω).adjoint)
    (hfact : ∀ fg ∈ classD0_1 d τ P ×ˢ classD1Delta_1 g₁ δ, ∀ᵐ ω ∂volume.restrict
      (Set.Ioc (-Real.pi) Real.pi), (incWeight d τ ω : ℂ) • combinedDensity d fg.1 fg.2 ω =
        causalSeries (θOf fg) ω ∘L (causalSeries (θOf fg) ω).adjoint)
    (hA : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      A_tau ω = (1 - cexp (I * ω * τ)) ^ d • A ω)
    (hf_int : ∀ f ∈ classD0_1 d τ P, IntervalIntegrable (fun ω ↦ incWeight d τ ω *
      (spectralPairing (f ω) (factoredUF (θOf (f₀, g₀)) (ψOf (f₀, g₀)) (φOf (f₀, g₀))
        b_seq a_tau ω) (factoredUF (θOf (f₀, g₀)) (ψOf (f₀, g₀)) (φOf (f₀, g₀))
        b_seq a_tau ω)).re) volume (-Real.pi) Real.pi)
    (hg_int : ∀ g ∈ classD1Delta_1 g₁ δ, IntervalIntegrable (fun ω ↦ (spectralPairing (g ω)
      (factoredUG d τ (θOf (f₀, g₀)) (ψOf (f₀, g₀)) (φOf (f₀, g₀)) b_seq a_seq a_tau ω)
      (factoredUG d τ (θOf (f₀, g₀)) (ψOf (f₀, g₀)) (φOf (f₀, g₀)) b_seq a_seq a_tau ω)).re)
      volume (-Real.pi) Real.pi)
    (hf_loew : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      let r_f := factoredR0F (θOf (f₀, g₀)) (ψOf (f₀, g₀)) (φOf (f₀, g₀)) b_seq a_tau ω
      LoewnerLe (rankOne ℂ r_f r_f) (transposeOp (causalSeries (θOf (f₀, g₀)) ω) ∘L
        rankOne ℂ α_f α_f ∘L conjOp (causalSeries (θOf (f₀, g₀)) ω)))
    (hf_cs : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      let r_f := factoredR0F (θOf (f₀, g₀)) (ψOf (f₀, g₀)) (φOf (f₀, g₀)) b_seq a_tau ω
      transposeOp (causalSeries (ψOf (f₀, g₀)) ω ∘L f₀ ω) ∘L (transposeOp
        (causalSeries (θOf (f₀, g₀)) ω) ∘L rankOne ℂ α_f α_f ∘L
        conjOp (causalSeries (θOf (f₀, g₀)) ω) - rankOne ℂ r_f r_f) = 0)
    (hβ : ∀ i j : ι, 0 ≤ β i j) (hsum : Summable fun p : ι × ι ↦ β p.1 p.2 * δ p.1 p.2)
    (hg_eq : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      let r_g := factoredR0G d τ (θOf (f₀, g₀)) (ψOf (f₀, g₀)) (φOf (f₀, g₀)) b_seq a_seq a_tau ω
      rankOne ℂ r_g r_g = transposeOp (causalSeries (θOf (f₀, g₀)) ω) ∘L M_g ω ∘L
        conjOp (causalSeries (θOf (f₀, g₀)) ω))
    (hMg_bound : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      ∀ i j : ι, ‖opEntry (M_g ω) i j‖ ≤ β i j)
    (hg_cs : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      let u_g := factoredUG d τ (θOf (f₀, g₀)) (ψOf (f₀, g₀)) (φOf (f₀, g₀)) b_seq a_seq a_tau ω
      (spectralPairing (g₀ ω - g₁ ω) u_g u_g).re =
        ∑' p : ι × ι, β p.1 p.2 * ‖opEntry (g₀ ω - g₁ ω) p.1 p.2‖)
    (hbdy : ∀ i j : ι, β i j = 0 ∨ (2 * Real.pi)⁻¹ *
      ∫ ω in (-Real.pi)..Real.pi, ‖opEntry (g₀ ω - g₁ ω) i j‖ = δ i j) :
    IsSaddlePointOn (admissibleCharSet d τ B A (classD0_1 d τ P ×ˢ classD1Delta_1 g₁ δ))
      (classD0_1 d τ P ×ˢ classD1Delta_1 g₁ δ) (fun h fg ↦ predictionMSE d τ fg.1 fg.2 B A h)
      (optimalSpectralChar d τ g₀ (pInvOf (f₀, g₀)) B A_tau (trigSeries (pInvAction (θOf (f₀, g₀))
        (fun j ↦ b_seq j - tAction (ψOf (f₀, g₀)) (φOf (f₀, g₀)) a_tau j)))) (f₀, g₀) ∧
    IsLeastFavorable (fun h fg ↦ predictionMSE d τ fg.1 fg.2 B A h)
      (fun fg ↦ optimalSpectralChar d τ fg.2 (pInvOf fg) B A_tau (trigSeries (pInvAction (θOf fg)
        (fun j ↦ b_seq j - tAction (ψOf fg) (φOf fg) a_tau j))))
      (classD0_1 d τ P ×ˢ classD1Delta_1 g₁ δ) (f₀, g₀) ∧
    IsMinimaxRobust (fun h fg ↦ predictionMSE d τ fg.1 fg.2 B A h)
      (admissibleCharSet d τ B A (classD0_1 d τ P ×ˢ classD1Delta_1 g₁ δ))
      (classD0_1 d τ P ×ˢ classD1Delta_1 g₁ δ)
      (optimalSpectralChar d τ g₀ (pInvOf (f₀, g₀)) B A_tau (trigSeries (pInvAction (θOf (f₀, g₀))
        (fun j ↦ b_seq j - tAction (ψOf (f₀, g₀)) (φOf (f₀, g₀)) a_tau j)))) := by
  subst hA_ser hB_ser hAtau_ser; have h₀ := Set.mk_mem_prod hf₀ hg₀
  exact factored_minimax_helper hτ hf₀ hg₀ ha_sum hb_sum hat_sum hψ_sum hθ_sum hφ_sum hψθ hθψ
    hspec hg_fact hfact hA hf_int hg_int
    (fun _ hf ↦ optimality_D0_1 α_f hf₀ hf (factored_loewner (hψ_sum _ h₀) (hθ_sum _ h₀)
      (hψθ _ h₀) (hθψ _ h₀) (fun _ ↦ rankOne_self_isSelfAdjoint _)
      (fun _ ↦ transposeOp_rankOne_conjVec _) (factoredUF_def _ _ _ _ _) hf_loew)
      (factored_cs (hψ_sum _ h₀) (hθ_sum _ h₀) (hψθ _ h₀) (hθψ _ h₀)
        (fun _ ↦ transposeOp_rankOne_conjVec _) f₀ (factoredUF_def _ _ _ _ _) hf_cs)
      (hf_int _ hf))
    (fun _ hg ↦ optimality_D1Delta_1 β hg₀ hg hβ hsum (factored_entry_bound (hψ_sum _ h₀)
      (hθ_sum _ h₀) (hθψ _ h₀) M_g β hg_eq hMg_bound) hg_cs hbdy (hg_int _ hg) (hg_int g₀ hg₀))

/-- Factored saddle point, least favorability, and minimax robustness on
`classD0_2 ×ˢ classD1Delta_2`. -/
theorem theorem_5_2_factored_D0_D1Delta_k2 {ι : Type*} {d τ : ℕ} (hτ : 0 < τ)
    {p : ℝ} {g₁ : ℝ → HOp ι} {δ : ℝ} {B A A_tau : ℝ → HVec ι}
    {b_seq a_seq a_tau : ℕ → HVec ι} {ψOf θOf φOf : (ℝ → HOp ι) × (ℝ → HOp ι) → ℕ → HOp ι}
    {pInvOf : (ℝ → HOp ι) × (ℝ → HOp ι) → ℝ → HOp ι} {f₀ g₀ : ℝ → HOp ι} {α_f β : ℝ}
    {γ₂ : ℝ → ℝ}
    (hf₀ : f₀ ∈ classD0_2 d τ p) (hg₀ : g₀ ∈ classD1Delta_2 g₁ δ)
    (hg1_tr : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), HasFiniteTrace (g₁ ω))
    (ha_sum : Summable fun j ↦ ‖a_seq j‖) (hb_sum : Summable fun j ↦ ‖b_seq j‖)
    (hat_sum : Summable fun j ↦ ‖a_tau j‖)
    (hψ_sum : ∀ fg ∈ classD0_2 d τ p ×ˢ classD1Delta_2 g₁ δ, Summable fun k ↦ ‖ψOf fg k‖)
    (hθ_sum : ∀ fg ∈ classD0_2 d τ p ×ˢ classD1Delta_2 g₁ δ, Summable fun k ↦ ‖θOf fg k‖)
    (hφ_sum : ∀ fg ∈ classD0_2 d τ p ×ˢ classD1Delta_2 g₁ δ, Summable fun m ↦ ‖φOf fg m‖)
    (hψθ : ∀ fg ∈ classD0_2 d τ p ×ˢ classD1Delta_2 g₁ δ, ∀ n,
      ∑ r ∈ Finset.range (n + 1), ψOf fg r ∘L θOf fg (n - r) = if n = 0 then 1 else 0)
    (hθψ : ∀ fg ∈ classD0_2 d τ p ×ˢ classD1Delta_2 g₁ δ, ∀ n,
      ∑ r ∈ Finset.range (n + 1), θOf fg r ∘L ψOf fg (n - r) = if n = 0 then 1 else 0)
    (hA_ser : A = trigSeries a_seq) (hB_ser : B = trigSeries b_seq)
    (hAtau_ser : A_tau = trigSeries a_tau)
    (hspec : ∀ fg ∈ classD0_2 d τ p ×ˢ classD1Delta_2 g₁ δ,
      ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), (fg.1 ω).IsPositive ∧
        (fg.2 ω).IsPositive ∧ pInvOf fg ω ∘L combinedDensity d fg.1 fg.2 ω = 1 ∧
        combinedDensity d fg.1 fg.2 ω ∘L pInvOf fg ω = 1)
    (hg_fact : ∀ fg ∈ classD0_2 d τ p ×ˢ classD1Delta_2 g₁ δ,
      ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
        fg.2 ω = causalSeries (φOf fg) ω ∘L (causalSeries (φOf fg) ω).adjoint)
    (hfact : ∀ fg ∈ classD0_2 d τ p ×ˢ classD1Delta_2 g₁ δ, ∀ᵐ ω ∂volume.restrict
      (Set.Ioc (-Real.pi) Real.pi), (incWeight d τ ω : ℂ) • combinedDensity d fg.1 fg.2 ω =
        causalSeries (θOf fg) ω ∘L (causalSeries (θOf fg) ω).adjoint)
    (hA : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      A_tau ω = (1 - cexp (I * ω * τ)) ^ d • A ω)
    (hf_int : ∀ f ∈ classD0_2 d τ p, IntervalIntegrable (fun ω ↦ incWeight d τ ω *
      (spectralPairing (f ω) (factoredUF (θOf (f₀, g₀)) (ψOf (f₀, g₀)) (φOf (f₀, g₀))
        b_seq a_tau ω) (factoredUF (θOf (f₀, g₀)) (ψOf (f₀, g₀)) (φOf (f₀, g₀))
        b_seq a_tau ω)).re) volume (-Real.pi) Real.pi)
    (hg_int : ∀ g ∈ classD1Delta_2 g₁ δ, IntervalIntegrable (fun ω ↦ (spectralPairing (g ω)
      (factoredUG d τ (θOf (f₀, g₀)) (ψOf (f₀, g₀)) (φOf (f₀, g₀)) b_seq a_seq a_tau ω)
      (factoredUG d τ (θOf (f₀, g₀)) (ψOf (f₀, g₀)) (φOf (f₀, g₀)) b_seq a_seq a_tau ω)).re)
      volume (-Real.pi) Real.pi)
    (hf_loew : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      let r_f := factoredR0F (θOf (f₀, g₀)) (ψOf (f₀, g₀)) (φOf (f₀, g₀)) b_seq a_tau ω
      LoewnerLe (rankOne ℂ r_f r_f) (((α_f ^ 2 : ℝ) : ℂ) •
        (transposeOp (causalSeries (θOf (f₀, g₀)) ω) ∘L conjOp (causalSeries (θOf (f₀, g₀)) ω))))
    (hf_cs : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      let r_f := factoredR0F (θOf (f₀, g₀)) (ψOf (f₀, g₀)) (φOf (f₀, g₀)) b_seq a_tau ω
      transposeOp (causalSeries (ψOf (f₀, g₀)) ω ∘L f₀ ω) ∘L (((α_f ^ 2 : ℝ) : ℂ) •
        (transposeOp (causalSeries (θOf (f₀, g₀)) ω) ∘L conjOp (causalSeries (θOf (f₀, g₀)) ω)) -
        rankOne ℂ r_f r_f) = 0)
    (hg_loew : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      let r_g := factoredR0G d τ (θOf (f₀, g₀)) (ψOf (f₀, g₀)) (φOf (f₀, g₀)) b_seq a_seq a_tau ω
      LoewnerLe (rankOne ℂ r_g r_g) (((β ^ 2 * γ₂ ω : ℝ) : ℂ) •
        (transposeOp (causalSeries (θOf (f₀, g₀)) ω) ∘L conjOp (causalSeries (θOf (f₀, g₀)) ω))))
    (hg_cs : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      let r_g := factoredR0G d τ (θOf (f₀, g₀)) (ψOf (f₀, g₀)) (φOf (f₀, g₀)) b_seq a_seq a_tau ω
      transposeOp (causalSeries (ψOf (f₀, g₀)) ω ∘L g₀ ω) ∘L (((β ^ 2 * γ₂ ω : ℝ) : ℂ) •
        (transposeOp (causalSeries (θOf (f₀, g₀)) ω) ∘L conjOp (causalSeries (θOf (f₀, g₀)) ω)) -
        rankOne ℂ r_g r_g) = 0)
    (hγ_bd : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), |γ₂ ω| ≤ 1)
    (hγ_cs : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      γ₂ ω * opTrace (g₀ ω - g₁ ω) = |opTrace (g₀ ω - g₁ ω)|)
    (hbdy : β = 0 ∨ (2 * Real.pi)⁻¹ *
      ∫ ω in (-Real.pi)..Real.pi, |opTrace (g₀ ω - g₁ ω)| = δ) :
    IsSaddlePointOn (admissibleCharSet d τ B A (classD0_2 d τ p ×ˢ classD1Delta_2 g₁ δ))
      (classD0_2 d τ p ×ˢ classD1Delta_2 g₁ δ) (fun h fg ↦ predictionMSE d τ fg.1 fg.2 B A h)
      (optimalSpectralChar d τ g₀ (pInvOf (f₀, g₀)) B A_tau (trigSeries (pInvAction (θOf (f₀, g₀))
        (fun j ↦ b_seq j - tAction (ψOf (f₀, g₀)) (φOf (f₀, g₀)) a_tau j)))) (f₀, g₀) ∧
    IsLeastFavorable (fun h fg ↦ predictionMSE d τ fg.1 fg.2 B A h)
      (fun fg ↦ optimalSpectralChar d τ fg.2 (pInvOf fg) B A_tau (trigSeries (pInvAction (θOf fg)
        (fun j ↦ b_seq j - tAction (ψOf fg) (φOf fg) a_tau j))))
      (classD0_2 d τ p ×ˢ classD1Delta_2 g₁ δ) (f₀, g₀) ∧
    IsMinimaxRobust (fun h fg ↦ predictionMSE d τ fg.1 fg.2 B A h)
      (admissibleCharSet d τ B A (classD0_2 d τ p ×ˢ classD1Delta_2 g₁ δ))
      (classD0_2 d τ p ×ˢ classD1Delta_2 g₁ δ)
      (optimalSpectralChar d τ g₀ (pInvOf (f₀, g₀)) B A_tau (trigSeries (pInvAction (θOf (f₀, g₀))
        (fun j ↦ b_seq j - tAction (ψOf (f₀, g₀)) (φOf (f₀, g₀)) a_tau j)))) := by
  subst hA_ser hB_ser hAtau_ser; have h₀ := Set.mk_mem_prod hf₀ hg₀
  exact factored_minimax_helper hτ hf₀ hg₀ ha_sum hb_sum hat_sum hψ_sum hθ_sum hφ_sum hψθ hθψ
    hspec hg_fact hfact hA hf_int hg_int
    (fun _ hf ↦ optimality_D0_2 α_f hf₀ hf (factored_loewner_smul (hψ_sum _ h₀) (hθ_sum _ h₀)
      (hψθ _ h₀) (hθψ _ h₀) (fun _ ↦ α_f ^ 2) (IsSelfAdjoint.one _) (factoredUF_def _ _ _ _ _)
      (by simpa only [transposeOp_one, clm_one_comp] using hf_loew))
      (factored_cs_smul (hψ_sum _ h₀) (hθ_sum _ h₀) (hψθ _ h₀) (hθψ _ h₀)
        (fun _ ↦ α_f ^ 2) 1 f₀ (factoredUF_def _ _ _ _ _)
        (by simpa only [transposeOp_one, clm_one_comp] using hf_cs)) (hf_int _ hf))
    (fun _ hg ↦ optimality_D1Delta_2 β hg₀ hg hg1_tr (factored_loewner_smul (hψ_sum _ h₀)
      (hθ_sum _ h₀) (hψθ _ h₀) (hθψ _ h₀) (fun ω ↦ β ^ 2 * γ₂ ω) (IsSelfAdjoint.one _)
      (factoredUG_def _ _ _ _ _ _ _ _)
      (by simpa only [transposeOp_one, clm_one_comp] using hg_loew))
      (factored_cs_smul (hψ_sum _ h₀) (hθ_sum _ h₀) (hψθ _ h₀) (hθψ _ h₀)
        (fun ω ↦ β ^ 2 * γ₂ ω) 1 g₀ (factoredUG_def _ _ _ _ _ _ _ _)
        (by simpa only [transposeOp_one, clm_one_comp] using hg_cs))
      hγ_bd hγ_cs hbdy (hg_int _ hg) (hg_int g₀ hg₀))

/-- Factored saddle point, least favorability, and minimax robustness on
`classD0_3 ×ˢ classD1Delta_3`. -/
theorem theorem_5_2_factored_D0_D1Delta_k3 {ι : Type*} [Countable ι] {d τ : ℕ} (hτ : 0 < τ)
    {p : ι → ℝ} {g₁ : ℝ → HOp ι} {δ : ι → ℝ} {B A A_tau : ℝ → HVec ι}
    {b_seq a_seq a_tau : ℕ → HVec ι} {ψOf θOf φOf : (ℝ → HOp ι) × (ℝ → HOp ι) → ℕ → HOp ι}
    {pInvOf : (ℝ → HOp ι) × (ℝ → HOp ι) → ℝ → HOp ι} {f₀ g₀ : ℝ → HOp ι} {α_f β : ι → ℝ}
    {γ₂ : ι → ℝ → ℝ}
    (hf₀ : f₀ ∈ classD0_3 d τ p) (hg₀ : g₀ ∈ classD1Delta_3 g₁ δ)
    (ha_sum : Summable fun j ↦ ‖a_seq j‖) (hb_sum : Summable fun j ↦ ‖b_seq j‖)
    (hat_sum : Summable fun j ↦ ‖a_tau j‖)
    (hψ_sum : ∀ fg ∈ classD0_3 d τ p ×ˢ classD1Delta_3 g₁ δ, Summable fun k ↦ ‖ψOf fg k‖)
    (hθ_sum : ∀ fg ∈ classD0_3 d τ p ×ˢ classD1Delta_3 g₁ δ, Summable fun k ↦ ‖θOf fg k‖)
    (hφ_sum : ∀ fg ∈ classD0_3 d τ p ×ˢ classD1Delta_3 g₁ δ, Summable fun m ↦ ‖φOf fg m‖)
    (hψθ : ∀ fg ∈ classD0_3 d τ p ×ˢ classD1Delta_3 g₁ δ, ∀ n,
      ∑ r ∈ Finset.range (n + 1), ψOf fg r ∘L θOf fg (n - r) = if n = 0 then 1 else 0)
    (hθψ : ∀ fg ∈ classD0_3 d τ p ×ˢ classD1Delta_3 g₁ δ, ∀ n,
      ∑ r ∈ Finset.range (n + 1), θOf fg r ∘L ψOf fg (n - r) = if n = 0 then 1 else 0)
    (hA_ser : A = trigSeries a_seq) (hB_ser : B = trigSeries b_seq)
    (hAtau_ser : A_tau = trigSeries a_tau)
    (hspec : ∀ fg ∈ classD0_3 d τ p ×ˢ classD1Delta_3 g₁ δ,
      ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), (fg.1 ω).IsPositive ∧
        (fg.2 ω).IsPositive ∧ pInvOf fg ω ∘L combinedDensity d fg.1 fg.2 ω = 1 ∧
        combinedDensity d fg.1 fg.2 ω ∘L pInvOf fg ω = 1)
    (hg_fact : ∀ fg ∈ classD0_3 d τ p ×ˢ classD1Delta_3 g₁ δ,
      ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
        fg.2 ω = causalSeries (φOf fg) ω ∘L (causalSeries (φOf fg) ω).adjoint)
    (hfact : ∀ fg ∈ classD0_3 d τ p ×ˢ classD1Delta_3 g₁ δ, ∀ᵐ ω ∂volume.restrict
      (Set.Ioc (-Real.pi) Real.pi), (incWeight d τ ω : ℂ) • combinedDensity d fg.1 fg.2 ω =
        causalSeries (θOf fg) ω ∘L (causalSeries (θOf fg) ω).adjoint)
    (hA : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      A_tau ω = (1 - cexp (I * ω * τ)) ^ d • A ω)
    (hf_int : ∀ f ∈ classD0_3 d τ p, IntervalIntegrable (fun ω ↦ incWeight d τ ω *
      (spectralPairing (f ω) (factoredUF (θOf (f₀, g₀)) (ψOf (f₀, g₀)) (φOf (f₀, g₀))
        b_seq a_tau ω) (factoredUF (θOf (f₀, g₀)) (ψOf (f₀, g₀)) (φOf (f₀, g₀))
        b_seq a_tau ω)).re) volume (-Real.pi) Real.pi)
    (hg_int : ∀ g ∈ classD1Delta_3 g₁ δ, IntervalIntegrable (fun ω ↦ (spectralPairing (g ω)
      (factoredUG d τ (θOf (f₀, g₀)) (ψOf (f₀, g₀)) (φOf (f₀, g₀)) b_seq a_seq a_tau ω)
      (factoredUG d τ (θOf (f₀, g₀)) (ψOf (f₀, g₀)) (φOf (f₀, g₀)) b_seq a_seq a_tau ω)).re)
      volume (-Real.pi) Real.pi)
    (hbd_f : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ι, α_f k ^ 2 ≤ C)
    (hsum_f : Summable fun k : ι ↦ α_f k ^ 2 * p k)
    (hf_loew : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      let r_f := factoredR0F (θOf (f₀, g₀)) (ψOf (f₀, g₀)) (φOf (f₀, g₀)) b_seq a_tau ω
      LoewnerLe (rankOne ℂ r_f r_f) (transposeOp (causalSeries (θOf (f₀, g₀)) ω) ∘L
        diagOp (fun k ↦ α_f k ^ 2) ∘L conjOp (causalSeries (θOf (f₀, g₀)) ω)))
    (hf_cs : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      let r_f := factoredR0F (θOf (f₀, g₀)) (ψOf (f₀, g₀)) (φOf (f₀, g₀)) b_seq a_tau ω
      transposeOp (causalSeries (ψOf (f₀, g₀)) ω ∘L f₀ ω) ∘L (transposeOp
        (causalSeries (θOf (f₀, g₀)) ω) ∘L diagOp (fun k ↦ α_f k ^ 2) ∘L
        conjOp (causalSeries (θOf (f₀, g₀)) ω) - rankOne ℂ r_f r_f) = 0)
    (hbd_g : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ι, β k ^ 2 ≤ C)
    (hsum_g : Summable fun k : ι ↦ β k ^ 2 * δ k)
    (hg_loew : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      let r_g := factoredR0G d τ (θOf (f₀, g₀)) (ψOf (f₀, g₀)) (φOf (f₀, g₀)) b_seq a_seq a_tau ω
      LoewnerLe (rankOne ℂ r_g r_g) (transposeOp (causalSeries (θOf (f₀, g₀)) ω) ∘L
        diagOp (fun k ↦ β k ^ 2 * γ₂ k ω) ∘L conjOp (causalSeries (θOf (f₀, g₀)) ω)))
    (hg_cs : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      let r_g := factoredR0G d τ (θOf (f₀, g₀)) (ψOf (f₀, g₀)) (φOf (f₀, g₀)) b_seq a_seq a_tau ω
      transposeOp (causalSeries (ψOf (f₀, g₀)) ω ∘L g₀ ω) ∘L (transposeOp
        (causalSeries (θOf (f₀, g₀)) ω) ∘L diagOp (fun k ↦ β k ^ 2 * γ₂ k ω) ∘L
        conjOp (causalSeries (θOf (f₀, g₀)) ω) - rankOne ℂ r_g r_g) = 0)
    (hγ_bd : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), ∀ k : ι, |γ₂ k ω| ≤ 1)
    (hγ_cs : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      ∀ k : ι, γ₂ k ω * (opEntry (g₀ ω - g₁ ω) k k).re = |(opEntry (g₀ ω - g₁ ω) k k).re|)
    (hbdy : ∀ k : ι, β k = 0 ∨ (2 * Real.pi)⁻¹ *
      ∫ ω in (-Real.pi)..Real.pi, |(opEntry (g₀ ω - g₁ ω) k k).re| = δ k) :
    IsSaddlePointOn (admissibleCharSet d τ B A (classD0_3 d τ p ×ˢ classD1Delta_3 g₁ δ))
      (classD0_3 d τ p ×ˢ classD1Delta_3 g₁ δ) (fun h fg ↦ predictionMSE d τ fg.1 fg.2 B A h)
      (optimalSpectralChar d τ g₀ (pInvOf (f₀, g₀)) B A_tau (trigSeries (pInvAction (θOf (f₀, g₀))
        (fun j ↦ b_seq j - tAction (ψOf (f₀, g₀)) (φOf (f₀, g₀)) a_tau j)))) (f₀, g₀) ∧
    IsLeastFavorable (fun h fg ↦ predictionMSE d τ fg.1 fg.2 B A h)
      (fun fg ↦ optimalSpectralChar d τ fg.2 (pInvOf fg) B A_tau (trigSeries (pInvAction (θOf fg)
        (fun j ↦ b_seq j - tAction (ψOf fg) (φOf fg) a_tau j))))
      (classD0_3 d τ p ×ˢ classD1Delta_3 g₁ δ) (f₀, g₀) ∧
    IsMinimaxRobust (fun h fg ↦ predictionMSE d τ fg.1 fg.2 B A h)
      (admissibleCharSet d τ B A (classD0_3 d τ p ×ˢ classD1Delta_3 g₁ δ))
      (classD0_3 d τ p ×ˢ classD1Delta_3 g₁ δ)
      (optimalSpectralChar d τ g₀ (pInvOf (f₀, g₀)) B A_tau (trigSeries (pInvAction (θOf (f₀, g₀))
        (fun j ↦ b_seq j - tAction (ψOf (f₀, g₀)) (φOf (f₀, g₀)) a_tau j)))) := by
  subst hA_ser hB_ser hAtau_ser; have h₀ := Set.mk_mem_prod hf₀ hg₀
  exact factored_minimax_helper hτ hf₀ hg₀ ha_sum hb_sum hat_sum hψ_sum hθ_sum hφ_sum hψθ hθψ
    hspec hg_fact hfact hA hf_int hg_int
    (fun _ hf ↦ optimality_D0_3 α_f hf₀ hf hbd_f hsum_f (factored_loewner (hψ_sum _ h₀)
      (hθ_sum _ h₀) (hψθ _ h₀) (hθψ _ h₀) (fun _ ↦ diagOp_isSelfAdjoint _)
      (fun _ ↦ transposeOp_diagOp _) (factoredUF_def _ _ _ _ _) hf_loew)
      (factored_cs (hψ_sum _ h₀) (hθ_sum _ h₀) (hψθ _ h₀) (hθψ _ h₀)
        (fun _ ↦ transposeOp_diagOp _) f₀ (factoredUF_def _ _ _ _ _) hf_cs) (hf_int _ hf))
    (fun _ hg ↦ optimality_D1Delta_3 β hg₀ hg hbd_g hsum_g (factored_loewner (hψ_sum _ h₀)
      (hθ_sum _ h₀) (hψθ _ h₀) (hθψ _ h₀) (fun _ ↦ diagOp_isSelfAdjoint _)
      (fun _ ↦ transposeOp_diagOp _) (factoredUG_def _ _ _ _ _ _ _ _) hg_loew)
      (factored_cs (hψ_sum _ h₀) (hθ_sum _ h₀) (hψθ _ h₀) (hθψ _ h₀)
        (fun _ ↦ transposeOp_diagOp _) g₀ (factoredUG_def _ _ _ _ _ _ _ _) hg_cs)
      hγ_bd hγ_cs hbdy (hg_int _ hg) (hg_int g₀ hg₀))

/-- Factored saddle point, least favorability, and minimax robustness on
`classD0_4 ×ˢ classD1Delta_4`. -/
theorem theorem_5_2_factored_D0_D1Delta_k4 {ι : Type*} {d τ : ℕ} (hτ : 0 < τ)
    {B₁ : HOp ι} {p : ℝ} {g₁ : ℝ → HOp ι} {B₂ : HOp ι} {δ : ℝ} {B A A_tau : ℝ → HVec ι}
    {b_seq a_seq a_tau : ℕ → HVec ι} {ψOf θOf φOf : (ℝ → HOp ι) × (ℝ → HOp ι) → ℕ → HOp ι}
    {pInvOf : (ℝ → HOp ι) × (ℝ → HOp ι) → ℝ → HOp ι} {f₀ g₀ : ℝ → HOp ι} {α_f β : ℝ}
    {γ₂' : ℝ → ℝ}
    (hB₁ : B₁.IsPositive) (hB₂ : B₂.IsPositive)
    (hf₀ : f₀ ∈ classD0_4 d τ B₁ p) (hg₀ : g₀ ∈ classD1Delta_4 g₁ B₂ δ)
    (hg1 : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (g₁ ω).IsPositive ∧ HasFiniteTrace (g₁ ω))
    (ha_sum : Summable fun j ↦ ‖a_seq j‖) (hb_sum : Summable fun j ↦ ‖b_seq j‖)
    (hat_sum : Summable fun j ↦ ‖a_tau j‖)
    (hψ_sum : ∀ fg ∈ classD0_4 d τ B₁ p ×ˢ classD1Delta_4 g₁ B₂ δ, Summable fun k ↦ ‖ψOf fg k‖)
    (hθ_sum : ∀ fg ∈ classD0_4 d τ B₁ p ×ˢ classD1Delta_4 g₁ B₂ δ, Summable fun k ↦ ‖θOf fg k‖)
    (hφ_sum : ∀ fg ∈ classD0_4 d τ B₁ p ×ˢ classD1Delta_4 g₁ B₂ δ, Summable fun m ↦ ‖φOf fg m‖)
    (hψθ : ∀ fg ∈ classD0_4 d τ B₁ p ×ˢ classD1Delta_4 g₁ B₂ δ, ∀ n,
      ∑ r ∈ Finset.range (n + 1), ψOf fg r ∘L θOf fg (n - r) = if n = 0 then 1 else 0)
    (hθψ : ∀ fg ∈ classD0_4 d τ B₁ p ×ˢ classD1Delta_4 g₁ B₂ δ, ∀ n,
      ∑ r ∈ Finset.range (n + 1), θOf fg r ∘L ψOf fg (n - r) = if n = 0 then 1 else 0)
    (hA_ser : A = trigSeries a_seq) (hB_ser : B = trigSeries b_seq)
    (hAtau_ser : A_tau = trigSeries a_tau)
    (hspec : ∀ fg ∈ classD0_4 d τ B₁ p ×ˢ classD1Delta_4 g₁ B₂ δ,
      ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), (fg.1 ω).IsPositive ∧
        (fg.2 ω).IsPositive ∧ pInvOf fg ω ∘L combinedDensity d fg.1 fg.2 ω = 1 ∧
        combinedDensity d fg.1 fg.2 ω ∘L pInvOf fg ω = 1)
    (hg_fact : ∀ fg ∈ classD0_4 d τ B₁ p ×ˢ classD1Delta_4 g₁ B₂ δ,
      ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
        fg.2 ω = causalSeries (φOf fg) ω ∘L (causalSeries (φOf fg) ω).adjoint)
    (hfact : ∀ fg ∈ classD0_4 d τ B₁ p ×ˢ classD1Delta_4 g₁ B₂ δ, ∀ᵐ ω ∂volume.restrict
      (Set.Ioc (-Real.pi) Real.pi), (incWeight d τ ω : ℂ) • combinedDensity d fg.1 fg.2 ω =
        causalSeries (θOf fg) ω ∘L (causalSeries (θOf fg) ω).adjoint)
    (hA : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      A_tau ω = (1 - cexp (I * ω * τ)) ^ d • A ω)
    (hf_int : ∀ f ∈ classD0_4 d τ B₁ p, IntervalIntegrable (fun ω ↦ incWeight d τ ω *
      (spectralPairing (f ω) (factoredUF (θOf (f₀, g₀)) (ψOf (f₀, g₀)) (φOf (f₀, g₀))
        b_seq a_tau ω) (factoredUF (θOf (f₀, g₀)) (ψOf (f₀, g₀)) (φOf (f₀, g₀))
        b_seq a_tau ω)).re) volume (-Real.pi) Real.pi)
    (hg_int : ∀ g ∈ classD1Delta_4 g₁ B₂ δ, IntervalIntegrable (fun ω ↦ (spectralPairing (g ω)
      (factoredUG d τ (θOf (f₀, g₀)) (ψOf (f₀, g₀)) (φOf (f₀, g₀)) b_seq a_seq a_tau ω)
      (factoredUG d τ (θOf (f₀, g₀)) (ψOf (f₀, g₀)) (φOf (f₀, g₀)) b_seq a_seq a_tau ω)).re)
      volume (-Real.pi) Real.pi)
    (hf_loew : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      let r_f := factoredR0F (θOf (f₀, g₀)) (ψOf (f₀, g₀)) (φOf (f₀, g₀)) b_seq a_tau ω
      LoewnerLe (rankOne ℂ r_f r_f) (((α_f ^ 2 : ℝ) : ℂ) •
        (transposeOp (causalSeries (θOf (f₀, g₀)) ω) ∘L transposeOp B₁ ∘L
          conjOp (causalSeries (θOf (f₀, g₀)) ω))))
    (hf_cs : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      let r_f := factoredR0F (θOf (f₀, g₀)) (ψOf (f₀, g₀)) (φOf (f₀, g₀)) b_seq a_tau ω
      transposeOp (causalSeries (ψOf (f₀, g₀)) ω ∘L f₀ ω) ∘L (((α_f ^ 2 : ℝ) : ℂ) •
        (transposeOp (causalSeries (θOf (f₀, g₀)) ω) ∘L transposeOp B₁ ∘L
          conjOp (causalSeries (θOf (f₀, g₀)) ω)) - rankOne ℂ r_f r_f) = 0)
    (hg_loew : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      let r_g := factoredR0G d τ (θOf (f₀, g₀)) (ψOf (f₀, g₀)) (φOf (f₀, g₀)) b_seq a_seq a_tau ω
      LoewnerLe (rankOne ℂ r_g r_g) (((β ^ 2 * γ₂' ω : ℝ) : ℂ) •
        (transposeOp (causalSeries (θOf (f₀, g₀)) ω) ∘L transposeOp B₂ ∘L
          conjOp (causalSeries (θOf (f₀, g₀)) ω))))
    (hg_cs : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      let r_g := factoredR0G d τ (θOf (f₀, g₀)) (ψOf (f₀, g₀)) (φOf (f₀, g₀)) b_seq a_seq a_tau ω
      transposeOp (causalSeries (ψOf (f₀, g₀)) ω ∘L g₀ ω) ∘L (((β ^ 2 * γ₂' ω : ℝ) : ℂ) •
        (transposeOp (causalSeries (θOf (f₀, g₀)) ω) ∘L transposeOp B₂ ∘L
          conjOp (causalSeries (θOf (f₀, g₀)) ω)) - rankOne ℂ r_g r_g) = 0)
    (hγ_bd : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), |γ₂' ω| ≤ 1)
    (hγ_cs : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      γ₂' ω * opInner B₂ (g₀ ω - g₁ ω) = |opInner B₂ (g₀ ω - g₁ ω)|)
    (hbdy : β = 0 ∨ (2 * Real.pi)⁻¹ *
      ∫ ω in (-Real.pi)..Real.pi, |opInner B₂ (g₀ ω - g₁ ω)| = δ) :
    IsSaddlePointOn (admissibleCharSet d τ B A (classD0_4 d τ B₁ p ×ˢ classD1Delta_4 g₁ B₂ δ))
      (classD0_4 d τ B₁ p ×ˢ classD1Delta_4 g₁ B₂ δ) (fun h fg ↦ predictionMSE d τ fg.1 fg.2 B A h)
      (optimalSpectralChar d τ g₀ (pInvOf (f₀, g₀)) B A_tau (trigSeries (pInvAction (θOf (f₀, g₀))
        (fun j ↦ b_seq j - tAction (ψOf (f₀, g₀)) (φOf (f₀, g₀)) a_tau j)))) (f₀, g₀) ∧
    IsLeastFavorable (fun h fg ↦ predictionMSE d τ fg.1 fg.2 B A h)
      (fun fg ↦ optimalSpectralChar d τ fg.2 (pInvOf fg) B A_tau (trigSeries (pInvAction (θOf fg)
        (fun j ↦ b_seq j - tAction (ψOf fg) (φOf fg) a_tau j))))
      (classD0_4 d τ B₁ p ×ˢ classD1Delta_4 g₁ B₂ δ) (f₀, g₀) ∧
    IsMinimaxRobust (fun h fg ↦ predictionMSE d τ fg.1 fg.2 B A h)
      (admissibleCharSet d τ B A (classD0_4 d τ B₁ p ×ˢ classD1Delta_4 g₁ B₂ δ))
      (classD0_4 d τ B₁ p ×ˢ classD1Delta_4 g₁ B₂ δ)
      (optimalSpectralChar d τ g₀ (pInvOf (f₀, g₀)) B A_tau (trigSeries (pInvAction (θOf (f₀, g₀))
        (fun j ↦ b_seq j - tAction (ψOf (f₀, g₀)) (φOf (f₀, g₀)) a_tau j)))) := by
  subst hA_ser hB_ser hAtau_ser; have h₀ := Set.mk_mem_prod hf₀ hg₀
  exact factored_minimax_helper hτ hf₀ hg₀ ha_sum hb_sum hat_sum hψ_sum hθ_sum hφ_sum hψθ hθψ
    hspec hg_fact hfact hA hf_int hg_int
    (fun _ hf ↦ optimality_D0_4 α_f hf₀ hf (factored_loewner_smul (hψ_sum _ h₀) (hθ_sum _ h₀)
      (hψθ _ h₀) (hθψ _ h₀) (fun _ ↦ α_f ^ 2) hB₁.isSelfAdjoint (factoredUF_def _ _ _ _ _)
      hf_loew) (factored_cs_smul (hψ_sum _ h₀) (hθ_sum _ h₀) (hψθ _ h₀) (hθψ _ h₀)
      (fun _ ↦ α_f ^ 2) B₁ f₀ (factoredUF_def _ _ _ _ _) hf_cs) (hf_int _ hf))
    (fun _ hg ↦ optimality_D1Delta_4 β hg₀ hg hg1 (factored_loewner_smul (hψ_sum _ h₀)
      (hθ_sum _ h₀) (hψθ _ h₀) (hθψ _ h₀) (fun ω ↦ β ^ 2 * γ₂' ω) hB₂.isSelfAdjoint
      (factoredUG_def _ _ _ _ _ _ _ _) hg_loew) (factored_cs_smul (hψ_sum _ h₀) (hθ_sum _ h₀)
      (hψθ _ h₀) (hθψ _ h₀) (fun ω ↦ β ^ 2 * γ₂' ω) B₂ g₀ (factoredUG_def _ _ _ _ _ _ _ _) hg_cs)
      hγ_bd hγ_cs hbdy (hg_int _ hg) (hg_int g₀ hg₀))

/-! ### 3. Factored Known-Noise Theorems on `D_0^k` (`k = 1, 2, 3, 4`) -/

/-- Factored known-noise saddle point, least favorability, and minimax robustness on `classD0_1`. -/
theorem theorem_5_3_factored_knownG_D0_k1 {ι : Type*} {d τ : ℕ} (hτ : 0 < τ)
    {P : HOp ι} {g : ℝ → HOp ι} {φ₀ : ℕ → HOp ι} {B A A_tau : ℝ → HVec ι}
    {b_seq a_seq a_tau : ℕ → HVec ι} {ψOf θOf : (ℝ → HOp ι) → ℕ → HOp ι}
    {pInvOf : (ℝ → HOp ι) → ℝ → HOp ι} {f₀ : ℝ → HOp ι} {α_f : HVec ι}
    (hf₀ : f₀ ∈ classD0_1 d τ P) (hφ₀_sum : Summable fun m ↦ ‖φ₀ m‖)
    (ha_sum : Summable fun j ↦ ‖a_seq j‖) (hb_sum : Summable fun j ↦ ‖b_seq j‖)
    (hat_sum : Summable fun j ↦ ‖a_tau j‖)
    (hψ_sum : ∀ f ∈ classD0_1 d τ P, Summable fun k ↦ ‖ψOf f k‖)
    (hθ_sum : ∀ f ∈ classD0_1 d τ P, Summable fun k ↦ ‖θOf f k‖)
    (hψθ : ∀ f ∈ classD0_1 d τ P, ∀ n,
      ∑ r ∈ Finset.range (n + 1), ψOf f r ∘L θOf f (n - r) = if n = 0 then 1 else 0)
    (hθψ : ∀ f ∈ classD0_1 d τ P, ∀ n,
      ∑ r ∈ Finset.range (n + 1), θOf f r ∘L ψOf f (n - r) = if n = 0 then 1 else 0)
    (hA_ser : A = trigSeries a_seq) (hB_ser : B = trigSeries b_seq)
    (hAtau_ser : A_tau = trigSeries a_tau)
    (hspec : ∀ f ∈ classD0_1 d τ P, ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (f ω).IsPositive ∧ (g ω).IsPositive ∧
      pInvOf f ω ∘L combinedDensity d f g ω = 1 ∧ combinedDensity d f g ω ∘L pInvOf f ω = 1)
    (hg_fact : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      g ω = causalSeries φ₀ ω ∘L (causalSeries φ₀ ω).adjoint)
    (hfact : ∀ f ∈ classD0_1 d τ P, ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (incWeight d τ ω : ℂ) • combinedDensity d f g ω =
        causalSeries (θOf f) ω ∘L (causalSeries (θOf f) ω).adjoint)
    (hA : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      A_tau ω = (1 - cexp (I * ω * τ)) ^ d • A ω)
    (hf_int : ∀ f ∈ classD0_1 d τ P, IntervalIntegrable (fun ω ↦ incWeight d τ ω *
      (spectralPairing (f ω) (factoredUF (θOf f₀) (ψOf f₀) φ₀ b_seq a_tau ω)
        (factoredUF (θOf f₀) (ψOf f₀) φ₀ b_seq a_tau ω)).re) volume (-Real.pi) Real.pi)
    (hf_loew : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      let r_f := factoredR0F (θOf f₀) (ψOf f₀) φ₀ b_seq a_tau ω
      LoewnerLe (rankOne ℂ r_f r_f) (transposeOp (causalSeries (θOf f₀) ω) ∘L
        rankOne ℂ α_f α_f ∘L conjOp (causalSeries (θOf f₀) ω)))
    (hf_cs : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      let r_f := factoredR0F (θOf f₀) (ψOf f₀) φ₀ b_seq a_tau ω
      transposeOp (causalSeries (ψOf f₀) ω ∘L f₀ ω) ∘L (transposeOp (causalSeries (θOf f₀) ω) ∘L
        rankOne ℂ α_f α_f ∘L conjOp (causalSeries (θOf f₀) ω) - rankOne ℂ r_f r_f) = 0) :
    IsSaddlePointOn (admissibleCharSet d τ B A (classD0_1 d τ P ×ˢ {g})) (classD0_1 d τ P)
      (fun h f ↦ predictionMSE d τ f g B A h) (optimalSpectralChar d τ g (pInvOf f₀) B A_tau
        (trigSeries (pInvAction (θOf f₀) (fun j ↦ b_seq j - tAction (ψOf f₀) φ₀ a_tau j)))) f₀ ∧
    IsLeastFavorable (fun h f ↦ predictionMSE d τ f g B A h) (fun f ↦ optimalSpectralChar d τ g
      (pInvOf f) B A_tau (trigSeries (pInvAction (θOf f)
        (fun j ↦ b_seq j - tAction (ψOf f) φ₀ a_tau j)))) (classD0_1 d τ P) f₀ ∧
    IsMinimaxRobust (fun h f ↦ predictionMSE d τ f g B A h)
      (admissibleCharSet d τ B A (classD0_1 d τ P ×ˢ {g})) (classD0_1 d τ P)
      (optimalSpectralChar d τ g (pInvOf f₀) B A_tau (trigSeries (pInvAction (θOf f₀)
        (fun j ↦ b_seq j - tAction (ψOf f₀) φ₀ a_tau j)))) := by
  subst hA_ser hB_ser hAtau_ser
  exact factored_known_g_minimax_helper hτ hf₀ hφ₀_sum ha_sum hb_sum hat_sum hψ_sum hθ_sum hψθ
    hθψ hspec hg_fact hfact hA hf_int
    (fun _ hf ↦ optimality_D0_1 α_f hf₀ hf (factored_loewner (hψ_sum _ hf₀) (hθ_sum _ hf₀)
      (hψθ _ hf₀) (hθψ _ hf₀) (fun _ ↦ rankOne_self_isSelfAdjoint _)
      (fun _ ↦ transposeOp_rankOne_conjVec _) (factoredUF_def _ _ _ _ _) hf_loew)
      (factored_cs (hψ_sum _ hf₀) (hθ_sum _ hf₀) (hψθ _ hf₀) (hθψ _ hf₀)
        (fun _ ↦ transposeOp_rankOne_conjVec _) f₀ (factoredUF_def _ _ _ _ _) hf_cs)
      (hf_int _ hf))

/-- Factored known-noise saddle point, least favorability, and minimax robustness on `classD0_2`. -/
theorem theorem_5_3_factored_knownG_D0_k2 {ι : Type*} {d τ : ℕ} (hτ : 0 < τ)
    {p : ℝ} {g : ℝ → HOp ι} {φ₀ : ℕ → HOp ι} {B A A_tau : ℝ → HVec ι}
    {b_seq a_seq a_tau : ℕ → HVec ι} {ψOf θOf : (ℝ → HOp ι) → ℕ → HOp ι}
    {pInvOf : (ℝ → HOp ι) → ℝ → HOp ι} {f₀ : ℝ → HOp ι} {α_f : ℝ}
    (hf₀ : f₀ ∈ classD0_2 d τ p) (hφ₀_sum : Summable fun m ↦ ‖φ₀ m‖)
    (ha_sum : Summable fun j ↦ ‖a_seq j‖) (hb_sum : Summable fun j ↦ ‖b_seq j‖)
    (hat_sum : Summable fun j ↦ ‖a_tau j‖)
    (hψ_sum : ∀ f ∈ classD0_2 d τ p, Summable fun k ↦ ‖ψOf f k‖)
    (hθ_sum : ∀ f ∈ classD0_2 d τ p, Summable fun k ↦ ‖θOf f k‖)
    (hψθ : ∀ f ∈ classD0_2 d τ p, ∀ n,
      ∑ r ∈ Finset.range (n + 1), ψOf f r ∘L θOf f (n - r) = if n = 0 then 1 else 0)
    (hθψ : ∀ f ∈ classD0_2 d τ p, ∀ n,
      ∑ r ∈ Finset.range (n + 1), θOf f r ∘L ψOf f (n - r) = if n = 0 then 1 else 0)
    (hA_ser : A = trigSeries a_seq) (hB_ser : B = trigSeries b_seq)
    (hAtau_ser : A_tau = trigSeries a_tau)
    (hspec : ∀ f ∈ classD0_2 d τ p, ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (f ω).IsPositive ∧ (g ω).IsPositive ∧
      pInvOf f ω ∘L combinedDensity d f g ω = 1 ∧ combinedDensity d f g ω ∘L pInvOf f ω = 1)
    (hg_fact : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      g ω = causalSeries φ₀ ω ∘L (causalSeries φ₀ ω).adjoint)
    (hfact : ∀ f ∈ classD0_2 d τ p, ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (incWeight d τ ω : ℂ) • combinedDensity d f g ω =
        causalSeries (θOf f) ω ∘L (causalSeries (θOf f) ω).adjoint)
    (hA : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      A_tau ω = (1 - cexp (I * ω * τ)) ^ d • A ω)
    (hf_int : ∀ f ∈ classD0_2 d τ p, IntervalIntegrable (fun ω ↦ incWeight d τ ω *
      (spectralPairing (f ω) (factoredUF (θOf f₀) (ψOf f₀) φ₀ b_seq a_tau ω)
        (factoredUF (θOf f₀) (ψOf f₀) φ₀ b_seq a_tau ω)).re) volume (-Real.pi) Real.pi)
    (hf_loew : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      let r_f := factoredR0F (θOf f₀) (ψOf f₀) φ₀ b_seq a_tau ω
      LoewnerLe (rankOne ℂ r_f r_f) (((α_f ^ 2 : ℝ) : ℂ) •
        (transposeOp (causalSeries (θOf f₀) ω) ∘L conjOp (causalSeries (θOf f₀) ω))))
    (hf_cs : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      let r_f := factoredR0F (θOf f₀) (ψOf f₀) φ₀ b_seq a_tau ω
      transposeOp (causalSeries (ψOf f₀) ω ∘L f₀ ω) ∘L (((α_f ^ 2 : ℝ) : ℂ) •
        (transposeOp (causalSeries (θOf f₀) ω) ∘L conjOp (causalSeries (θOf f₀) ω)) -
        rankOne ℂ r_f r_f) = 0) :
    IsSaddlePointOn (admissibleCharSet d τ B A (classD0_2 d τ p ×ˢ {g})) (classD0_2 d τ p)
      (fun h f ↦ predictionMSE d τ f g B A h) (optimalSpectralChar d τ g (pInvOf f₀) B A_tau
        (trigSeries (pInvAction (θOf f₀) (fun j ↦ b_seq j - tAction (ψOf f₀) φ₀ a_tau j)))) f₀ ∧
    IsLeastFavorable (fun h f ↦ predictionMSE d τ f g B A h) (fun f ↦ optimalSpectralChar d τ g
      (pInvOf f) B A_tau (trigSeries (pInvAction (θOf f)
        (fun j ↦ b_seq j - tAction (ψOf f) φ₀ a_tau j)))) (classD0_2 d τ p) f₀ ∧
    IsMinimaxRobust (fun h f ↦ predictionMSE d τ f g B A h)
      (admissibleCharSet d τ B A (classD0_2 d τ p ×ˢ {g})) (classD0_2 d τ p)
      (optimalSpectralChar d τ g (pInvOf f₀) B A_tau (trigSeries (pInvAction (θOf f₀)
        (fun j ↦ b_seq j - tAction (ψOf f₀) φ₀ a_tau j)))) := by
  subst hA_ser hB_ser hAtau_ser
  exact factored_known_g_minimax_helper hτ hf₀ hφ₀_sum ha_sum hb_sum hat_sum hψ_sum hθ_sum hψθ
    hθψ hspec hg_fact hfact hA hf_int
    (fun _ hf ↦ optimality_D0_2 α_f hf₀ hf (factored_loewner_smul (hψ_sum _ hf₀) (hθ_sum _ hf₀)
      (hψθ _ hf₀) (hθψ _ hf₀) (fun _ ↦ α_f ^ 2) (IsSelfAdjoint.one _) (factoredUF_def _ _ _ _ _)
      (by simpa only [transposeOp_one, clm_one_comp] using hf_loew))
      (factored_cs_smul (hψ_sum _ hf₀) (hθ_sum _ hf₀) (hψθ _ hf₀) (hθψ _ hf₀)
        (fun _ ↦ α_f ^ 2) 1 f₀ (factoredUF_def _ _ _ _ _)
        (by simpa only [transposeOp_one, clm_one_comp] using hf_cs)) (hf_int _ hf))

/-- Factored known-noise saddle point, least favorability, and minimax robustness on `classD0_3`. -/
theorem theorem_5_3_factored_knownG_D0_k3 {ι : Type*} [Countable ι] {d τ : ℕ} (hτ : 0 < τ)
    {p : ι → ℝ} {g : ℝ → HOp ι} {φ₀ : ℕ → HOp ι} {B A A_tau : ℝ → HVec ι}
    {b_seq a_seq a_tau : ℕ → HVec ι} {ψOf θOf : (ℝ → HOp ι) → ℕ → HOp ι}
    {pInvOf : (ℝ → HOp ι) → ℝ → HOp ι} {f₀ : ℝ → HOp ι} {α_f : ι → ℝ}
    (hf₀ : f₀ ∈ classD0_3 d τ p) (hφ₀_sum : Summable fun m ↦ ‖φ₀ m‖)
    (ha_sum : Summable fun j ↦ ‖a_seq j‖) (hb_sum : Summable fun j ↦ ‖b_seq j‖)
    (hat_sum : Summable fun j ↦ ‖a_tau j‖)
    (hψ_sum : ∀ f ∈ classD0_3 d τ p, Summable fun k ↦ ‖ψOf f k‖)
    (hθ_sum : ∀ f ∈ classD0_3 d τ p, Summable fun k ↦ ‖θOf f k‖)
    (hψθ : ∀ f ∈ classD0_3 d τ p, ∀ n,
      ∑ r ∈ Finset.range (n + 1), ψOf f r ∘L θOf f (n - r) = if n = 0 then 1 else 0)
    (hθψ : ∀ f ∈ classD0_3 d τ p, ∀ n,
      ∑ r ∈ Finset.range (n + 1), θOf f r ∘L ψOf f (n - r) = if n = 0 then 1 else 0)
    (hA_ser : A = trigSeries a_seq) (hB_ser : B = trigSeries b_seq)
    (hAtau_ser : A_tau = trigSeries a_tau)
    (hspec : ∀ f ∈ classD0_3 d τ p, ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (f ω).IsPositive ∧ (g ω).IsPositive ∧
      pInvOf f ω ∘L combinedDensity d f g ω = 1 ∧ combinedDensity d f g ω ∘L pInvOf f ω = 1)
    (hg_fact : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      g ω = causalSeries φ₀ ω ∘L (causalSeries φ₀ ω).adjoint)
    (hfact : ∀ f ∈ classD0_3 d τ p, ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (incWeight d τ ω : ℂ) • combinedDensity d f g ω =
        causalSeries (θOf f) ω ∘L (causalSeries (θOf f) ω).adjoint)
    (hA : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      A_tau ω = (1 - cexp (I * ω * τ)) ^ d • A ω)
    (hf_int : ∀ f ∈ classD0_3 d τ p, IntervalIntegrable (fun ω ↦ incWeight d τ ω *
      (spectralPairing (f ω) (factoredUF (θOf f₀) (ψOf f₀) φ₀ b_seq a_tau ω)
        (factoredUF (θOf f₀) (ψOf f₀) φ₀ b_seq a_tau ω)).re) volume (-Real.pi) Real.pi)
    (hbd_f : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ι, α_f k ^ 2 ≤ C)
    (hsum_f : Summable fun k : ι ↦ α_f k ^ 2 * p k)
    (hf_loew : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      let r_f := factoredR0F (θOf f₀) (ψOf f₀) φ₀ b_seq a_tau ω
      LoewnerLe (rankOne ℂ r_f r_f) (transposeOp (causalSeries (θOf f₀) ω) ∘L
        diagOp (fun k ↦ α_f k ^ 2) ∘L conjOp (causalSeries (θOf f₀) ω)))
    (hf_cs : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      let r_f := factoredR0F (θOf f₀) (ψOf f₀) φ₀ b_seq a_tau ω
      transposeOp (causalSeries (ψOf f₀) ω ∘L f₀ ω) ∘L (transposeOp (causalSeries (θOf f₀) ω) ∘L
        diagOp (fun k ↦ α_f k ^ 2) ∘L conjOp (causalSeries (θOf f₀) ω) - rankOne ℂ r_f r_f) = 0) :
    IsSaddlePointOn (admissibleCharSet d τ B A (classD0_3 d τ p ×ˢ {g})) (classD0_3 d τ p)
      (fun h f ↦ predictionMSE d τ f g B A h) (optimalSpectralChar d τ g (pInvOf f₀) B A_tau
        (trigSeries (pInvAction (θOf f₀) (fun j ↦ b_seq j - tAction (ψOf f₀) φ₀ a_tau j)))) f₀ ∧
    IsLeastFavorable (fun h f ↦ predictionMSE d τ f g B A h) (fun f ↦ optimalSpectralChar d τ g
      (pInvOf f) B A_tau (trigSeries (pInvAction (θOf f)
        (fun j ↦ b_seq j - tAction (ψOf f) φ₀ a_tau j)))) (classD0_3 d τ p) f₀ ∧
    IsMinimaxRobust (fun h f ↦ predictionMSE d τ f g B A h)
      (admissibleCharSet d τ B A (classD0_3 d τ p ×ˢ {g})) (classD0_3 d τ p)
      (optimalSpectralChar d τ g (pInvOf f₀) B A_tau (trigSeries (pInvAction (θOf f₀)
        (fun j ↦ b_seq j - tAction (ψOf f₀) φ₀ a_tau j)))) := by
  subst hA_ser hB_ser hAtau_ser
  exact factored_known_g_minimax_helper hτ hf₀ hφ₀_sum ha_sum hb_sum hat_sum hψ_sum hθ_sum hψθ
    hθψ hspec hg_fact hfact hA hf_int
    (fun _ hf ↦ optimality_D0_3 α_f hf₀ hf hbd_f hsum_f (factored_loewner (hψ_sum _ hf₀)
      (hθ_sum _ hf₀) (hψθ _ hf₀) (hθψ _ hf₀) (fun _ ↦ diagOp_isSelfAdjoint _)
      (fun _ ↦ transposeOp_diagOp _) (factoredUF_def _ _ _ _ _) hf_loew)
      (factored_cs (hψ_sum _ hf₀) (hθ_sum _ hf₀) (hψθ _ hf₀) (hθψ _ hf₀)
        (fun _ ↦ transposeOp_diagOp _) f₀ (factoredUF_def _ _ _ _ _) hf_cs) (hf_int _ hf))

/-- Factored known-noise saddle point, least favorability, and minimax robustness on `classD0_4`. -/
theorem theorem_5_3_factored_knownG_D0_k4 {ι : Type*} {d τ : ℕ} (hτ : 0 < τ)
    {B₁ : HOp ι} {p : ℝ} {g : ℝ → HOp ι} {φ₀ : ℕ → HOp ι} {B A A_tau : ℝ → HVec ι}
    {b_seq a_seq a_tau : ℕ → HVec ι} {ψOf θOf : (ℝ → HOp ι) → ℕ → HOp ι}
    {pInvOf : (ℝ → HOp ι) → ℝ → HOp ι} {f₀ : ℝ → HOp ι} {α_f : ℝ}
    (hB₁ : B₁.IsPositive) (hf₀ : f₀ ∈ classD0_4 d τ B₁ p) (hφ₀_sum : Summable fun m ↦ ‖φ₀ m‖)
    (ha_sum : Summable fun j ↦ ‖a_seq j‖) (hb_sum : Summable fun j ↦ ‖b_seq j‖)
    (hat_sum : Summable fun j ↦ ‖a_tau j‖)
    (hψ_sum : ∀ f ∈ classD0_4 d τ B₁ p, Summable fun k ↦ ‖ψOf f k‖)
    (hθ_sum : ∀ f ∈ classD0_4 d τ B₁ p, Summable fun k ↦ ‖θOf f k‖)
    (hψθ : ∀ f ∈ classD0_4 d τ B₁ p, ∀ n,
      ∑ r ∈ Finset.range (n + 1), ψOf f r ∘L θOf f (n - r) = if n = 0 then 1 else 0)
    (hθψ : ∀ f ∈ classD0_4 d τ B₁ p, ∀ n,
      ∑ r ∈ Finset.range (n + 1), θOf f r ∘L ψOf f (n - r) = if n = 0 then 1 else 0)
    (hA_ser : A = trigSeries a_seq) (hB_ser : B = trigSeries b_seq)
    (hAtau_ser : A_tau = trigSeries a_tau)
    (hspec : ∀ f ∈ classD0_4 d τ B₁ p, ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (f ω).IsPositive ∧ (g ω).IsPositive ∧
      pInvOf f ω ∘L combinedDensity d f g ω = 1 ∧ combinedDensity d f g ω ∘L pInvOf f ω = 1)
    (hg_fact : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      g ω = causalSeries φ₀ ω ∘L (causalSeries φ₀ ω).adjoint)
    (hfact : ∀ f ∈ classD0_4 d τ B₁ p, ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (incWeight d τ ω : ℂ) • combinedDensity d f g ω =
        causalSeries (θOf f) ω ∘L (causalSeries (θOf f) ω).adjoint)
    (hA : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      A_tau ω = (1 - cexp (I * ω * τ)) ^ d • A ω)
    (hf_int : ∀ f ∈ classD0_4 d τ B₁ p, IntervalIntegrable (fun ω ↦ incWeight d τ ω *
      (spectralPairing (f ω) (factoredUF (θOf f₀) (ψOf f₀) φ₀ b_seq a_tau ω)
        (factoredUF (θOf f₀) (ψOf f₀) φ₀ b_seq a_tau ω)).re) volume (-Real.pi) Real.pi)
    (hf_loew : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      let r_f := factoredR0F (θOf f₀) (ψOf f₀) φ₀ b_seq a_tau ω
      LoewnerLe (rankOne ℂ r_f r_f) (((α_f ^ 2 : ℝ) : ℂ) •
        (transposeOp (causalSeries (θOf f₀) ω) ∘L transposeOp B₁ ∘L
          conjOp (causalSeries (θOf f₀) ω))))
    (hf_cs : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      let r_f := factoredR0F (θOf f₀) (ψOf f₀) φ₀ b_seq a_tau ω
      transposeOp (causalSeries (ψOf f₀) ω ∘L f₀ ω) ∘L (((α_f ^ 2 : ℝ) : ℂ) •
        (transposeOp (causalSeries (θOf f₀) ω) ∘L transposeOp B₁ ∘L
          conjOp (causalSeries (θOf f₀) ω)) - rankOne ℂ r_f r_f) = 0) :
    IsSaddlePointOn (admissibleCharSet d τ B A (classD0_4 d τ B₁ p ×ˢ {g})) (classD0_4 d τ B₁ p)
      (fun h f ↦ predictionMSE d τ f g B A h) (optimalSpectralChar d τ g (pInvOf f₀) B A_tau
        (trigSeries (pInvAction (θOf f₀) (fun j ↦ b_seq j - tAction (ψOf f₀) φ₀ a_tau j)))) f₀ ∧
    IsLeastFavorable (fun h f ↦ predictionMSE d τ f g B A h) (fun f ↦ optimalSpectralChar d τ g
      (pInvOf f) B A_tau (trigSeries (pInvAction (θOf f)
        (fun j ↦ b_seq j - tAction (ψOf f) φ₀ a_tau j)))) (classD0_4 d τ B₁ p) f₀ ∧
    IsMinimaxRobust (fun h f ↦ predictionMSE d τ f g B A h)
      (admissibleCharSet d τ B A (classD0_4 d τ B₁ p ×ˢ {g})) (classD0_4 d τ B₁ p)
      (optimalSpectralChar d τ g (pInvOf f₀) B A_tau (trigSeries (pInvAction (θOf f₀)
        (fun j ↦ b_seq j - tAction (ψOf f₀) φ₀ a_tau j)))) := by
  subst hA_ser hB_ser hAtau_ser
  exact factored_known_g_minimax_helper hτ hf₀ hφ₀_sum ha_sum hb_sum hat_sum hψ_sum hθ_sum hψθ
    hθψ hspec hg_fact hfact hA hf_int
    (fun _ hf ↦ optimality_D0_4 α_f hf₀ hf (factored_loewner_smul (hψ_sum _ hf₀) (hθ_sum _ hf₀)
      (hψθ _ hf₀) (hθψ _ hf₀) (fun _ ↦ α_f ^ 2) hB₁.isSelfAdjoint (factoredUF_def _ _ _ _ _)
      hf_loew) (factored_cs_smul (hψ_sum _ hf₀) (hθ_sum _ hf₀) (hψθ _ hf₀) (hθψ _ hf₀)
      (fun _ ↦ α_f ^ 2) B₁ f₀ (factoredUF_def _ _ _ _ _) hf_cs) (hf_int _ hf))

end Papers.arxiv_2401_08642
