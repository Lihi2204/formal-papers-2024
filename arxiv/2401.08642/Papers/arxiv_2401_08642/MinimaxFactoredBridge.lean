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

public import Papers.arxiv_2401_08642.FactoredSpectralMSE
public import Papers.arxiv_2401_08642.MinimaxDefs

/-!
# Factored Minimax-Robust Bridges, KKT Equivalences, and Lemmas 5.2–5.4

Connects the factored spectral representation of Section 4 (`FactoredSpectralMSE`) to the
minimax-robust linear error framework of Section 5 (`MinimaxDefs`) for Maksym Luz and Mikhail
Moklyachuk, *Prediction problem for continuous time stochastic processes with periodically
correlated increments observed with noise*, `arXiv:2401.08642v1`
(`main.tex`, L1243–1389), under standard Lean axioms.

## Main declarations

- **Factored dual residual vectors & MSE bridge**: `factoredUF`, `factoredUG`,
  `mseIntegrand_factored_eq_linearError_ae`,
  `intervalIntegrable_mseIntegrand_factored_of_linearError`,
  `predictionMSE_factored_eq_linearError_add`.
- **Factored KKT equivalences**: `loewnerLe_rankOne_factored_iff`,
  `loewnerLe_rankOne_factored_smul_iff`, `eq_rankOne_factored_iff`,
  `comp_eq_zero_rankOne_factored_iff`.
- **Factored least-favorable characterizations**: `lemma_5_2_factored_leastFavorable`,
  `lemma_5_3_factored_leastFavorable_knownF`, `repairedKnownGMse`,
  `repairedAlgebraicMse_eq_phi_add_repairedKnownGMse`, `printedSimpleMinimax3`,
  `lemma_5_4_factored_leastFavorable_knownG`.
- **Factored minimax bridges**: `factored_minimax_helper`, `factored_known_g_minimax_helper`.

## Source correspondence

Cites `main.tex` (`arXiv:2401.08642v1`):
Lemmas 5.2–5.4 (`\label{simple_minimax1_e_n_c}`, `\label{simple_minimax2_e_n_c}`,
`\label{simple_minimax3_e_n_c}`, L1243–1317); factored KKT optimality reductions (L1374–1389).
-/

public section

noncomputable section

namespace Papers.arxiv_2401_08642

open Complex Filter InnerProductSpace MeasureTheory Set
open scoped ComplexConjugate

/-! ### 1. Private Integrability, Continuity, and Wiener-Hopf Helpers -/

section Helpers

private abbrev Iocπ : Measure ℝ := volume.restrict (Set.Ioc (-Real.pi) Real.pi)
private abbrev IIπ {E : Type*} [NormedAddCommGroup E] (φ : ℝ → E) : Prop :=
  IntervalIntegrable φ volume (-Real.pi) Real.pi

private lemma pi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
private lemma clm_comp_one {ι : Type*} (M : HOp ι) : M ∘L 1 = M := by ext1 v; simp
private lemma clm_one_comp {ι : Type*} (M : HOp ι) : 1 ∘L M = M := by ext1 v; simp

private lemma continuous_trigSeries {ι : Type*} {u : ℕ → HVec ι}
    (hu : Summable fun j ↦ ‖u j‖) : Continuous (trigSeries u) := by
  simp_rw [funext (trigSeries_def u)]
  exact continuous_tsum (fun _ ↦ by fun_prop) hu fun j ω ↦ by
    rw [norm_smul, show I * (ω : ℂ) * (j : ℕ) = ((ω * j : ℝ) : ℂ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I, one_mul]

private lemma continuous_vecSeriesMinusOne {ι : Type*} {v : ℕ → HVec ι}
    (hv : Summable fun m ↦ ‖v (m + 1)‖) : Continuous (vecSeriesMinusOne v) := by
  simp_rw [funext (vecSeriesMinusOne_def v)]
  exact continuous_tsum (fun _ ↦ by fun_prop) hv fun m ω ↦ by
    rw [norm_smul, show -I * (ω : ℂ) * (m + 1 : ℕ) = ((-(ω * (m + 1 : ℕ)) : ℝ) : ℂ) * I by
      push_cast; ring, norm_exp_ofReal_mul_I, one_mul]

variable {ι : Type*} {d τ : ℕ} {ψ θ φ : ℕ → HOp ι} {f g pInv : ℝ → HOp ι}

private lemma hpInv_ae_of (hτ : 0 < τ) (hψ : Summable fun k ↦ ‖ψ k‖)
    (hθ : Summable fun k ↦ ‖θ k‖)
    (hψθ : ∀ n, ∑ r ∈ Finset.range (n + 1), ψ r ∘L θ (n - r) = if n = 0 then 1 else 0)
    (hθψ : ∀ n, ∑ r ∈ Finset.range (n + 1), θ r ∘L ψ (n - r) = if n = 0 then 1 else 0)
    (hinv : ∀ᵐ x ∂Iocπ, combinedDensity d f g x ∘L pInv x = 1)
    (hfact : ∀ᵐ x ∂Iocπ, (incWeight d τ x : ℂ) • combinedDensity d f g x =
      causalSeries θ x ∘L (causalSeries θ x).adjoint) :
    ∀ᵐ x ∂Iocπ, ((incWeight d τ x)⁻¹ : ℂ) • pInv x =
      (causalSeries ψ x).adjoint ∘L causalSeries ψ x := by
  filter_upwards [ae_ne_zero_and_cexp_ne_one hτ, hinv, hfact] with x ⟨hx, hexp⟩ hi hf
  exact inv_incWeight_smul_inv_eq_adjoint_comp hψ hθ hψθ hθψ hx hexp hf hi

private lemma hPQT_int_of (hτ : 0 < τ) (hψ : Summable fun k ↦ ‖ψ k‖)
    (hθ : Summable fun k ↦ ‖θ k‖) (hφ : Summable fun m ↦ ‖φ m‖)
    (hψθ : ∀ n, ∑ r ∈ Finset.range (n + 1), ψ r ∘L θ (n - r) = if n = 0 then 1 else 0)
    (hθψ : ∀ n, ∑ r ∈ Finset.range (n + 1), θ r ∘L ψ (n - r) = if n = 0 then 1 else 0)
    (hg : ∀ᵐ x ∂Iocπ, g x = causalSeries φ x ∘L (causalSeries φ x).adjoint)
    (hinv : ∀ᵐ x ∂Iocπ, combinedDensity d f g x ∘L pInv x = 1)
    (hfact : ∀ᵐ x ∂Iocπ, (incWeight d τ x : ℂ) • combinedDensity d f g x =
      causalSeries θ x ∘L (causalSeries θ x).adjoint) :
    IIπ (fun x ↦ ((incWeight d τ x)⁻¹ : ℂ) • pInv x) ∧
      IIπ (fun x ↦ ((incWeight d τ x)⁻¹ : ℂ) • (g x ∘L pInv x)) ∧
      IIπ (fun x ↦ f x ∘L pInv x ∘L g x) := by
  have hp := hpInv_ae_of hτ hψ hθ hψθ hθψ hinv hfact
  have hcφ : Continuous fun x : ℝ ↦ causalSeries φ x ∘L (causalSeries φ x).adjoint :=
    (continuous_causalSeries hφ).mul
      (ContinuousLinearMap.adjoint.continuous.comp (continuous_causalSeries hφ))
  have hcψ : Continuous fun x : ℝ ↦ (causalSeries ψ x).adjoint ∘L causalSeries ψ x :=
    (ContinuousLinearMap.adjoint.continuous.comp (continuous_causalSeries hψ)).mul
      (continuous_causalSeries hψ)
  have hcw : Continuous fun x : ℝ ↦ ((‖(1 : ℂ) - cexp (I * x * τ)‖ ^ (2 * d) : ℝ) : ℂ) := by
    fun_prop
  refine ⟨(hcψ.intervalIntegrable (-Real.pi) Real.pi).congr_ae
      (by rw [Set.uIoc_of_le pi_le]; exact Filter.EventuallyEq.symm hp),
    ((hcφ.mul hcψ).intervalIntegrable (-Real.pi) Real.pi).congr_ae ?_,
    ((hcφ.sub (hcw.smul (hcφ.mul (hcψ.mul hcφ)))).intervalIntegrable
      (-Real.pi) Real.pi).congr_ae ?_⟩
  · rw [Set.uIoc_of_le pi_le]
    filter_upwards [hg, hp] with x hgx hpx
    change (causalSeries φ x ∘L (causalSeries φ x).adjoint) ∘L
        ((causalSeries ψ x).adjoint ∘L causalSeries ψ x) = _
    rw [← hgx, ← hpx, ContinuousLinearMap.comp_smul]
  · rw [Set.uIoc_of_le pi_le]
    filter_upwards [ae_ne_zero_and_cexp_ne_one hτ, hg, hinv, hp] with x ⟨hx, hexp⟩ hgx hix hpx
    have hw0 : incWeight d τ x ≠ 0 := incWeight_ne_zero hx hexp
    have hf_eq : f x = combinedDensity d f g x - ((x : ℂ) ^ (2 * d)) • g x := by
      rw [combinedDensity_def]; abel
    have hpinv_eq : pInv x = (incWeight d τ x : ℂ) •
        ((causalSeries ψ x).adjoint ∘L causalSeries ψ x) := by
      rw [← hpx, smul_smul, mul_inv_cancel₀ (ofReal_ne_zero.mpr hw0), one_smul]
    have hwx : (x : ℂ) ^ (2 * d) * (incWeight d τ x : ℂ) =
        ((‖(1 : ℂ) - cexp (I * x * τ)‖ ^ (2 * d) : ℝ) : ℂ) := by
      rw [incWeight_def, ofReal_div, ofReal_pow, ofReal_pow,
        mul_div_cancel₀ _ (pow_ne_zero _ (ofReal_ne_zero.mpr hx))]
    change (causalSeries φ x ∘L (causalSeries φ x).adjoint) -
        ((‖(1 : ℂ) - cexp (I * x * τ)‖ ^ (2 * d) : ℝ) : ℂ) •
          ((causalSeries φ x ∘L (causalSeries φ x).adjoint) ∘L
            ((causalSeries ψ x).adjoint ∘L causalSeries ψ x) ∘L
            (causalSeries φ x ∘L (causalSeries φ x).adjoint)) = _
    rw [← hgx, hf_eq, ContinuousLinearMap.sub_comp, ContinuousLinearMap.smul_comp]
    congr 1
    · rw [← ContinuousLinearMap.comp_assoc, hix, clm_one_comp]
    · rw [hpinv_eq, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul, hwx]

private lemma hsolve_of {b a_tau : ℕ → HVec ι} (hτ : 0 < τ)
    (hψ : Summable fun k ↦ ‖ψ k‖) (hθ : Summable fun k ↦ ‖θ k‖) (hφ : Summable fun m ↦ ‖φ m‖)
    (hb : Summable fun j ↦ ‖b j‖) (hat : Summable fun j ↦ ‖a_tau j‖)
    (hψθ : ∀ n, ∑ r ∈ Finset.range (n + 1), ψ r ∘L θ (n - r) = if n = 0 then 1 else 0)
    (hθψ : ∀ n, ∑ r ∈ Finset.range (n + 1), θ r ∘L ψ (n - r) = if n = 0 then 1 else 0)
    (hg : ∀ᵐ x ∂Iocπ, g x = causalSeries φ x ∘L (causalSeries φ x).adjoint)
    (hinv : ∀ᵐ x ∂Iocπ, combinedDensity d f g x ∘L pInv x = 1)
    (hfact : ∀ᵐ x ∂Iocπ, (incWeight d τ x : ℂ) • combinedDensity d f g x =
      causalSeries θ x ∘L (causalSeries θ x).adjoint) (l : ℕ) :
    b l - ∑' j : ℕ, tBlock d τ g pInv l j (a_tau j) =
      ∑' j : ℕ, pBlock d τ pInv l j (pInvAction θ (fun k ↦ b k - tAction ψ φ a_tau k) j) := by
  have hpInv := hpInv_ae_of hτ hψ hθ hψθ hθψ hinv hfact
  let Cb : ℝ := ∑' m : ℕ, ‖b m‖
  let Ct : ℝ := ((∑' n, ‖ψ n‖) * ((∑' n, ‖ψ n‖) * (∑' r : ℤ, ‖gFourierCoeff φ r‖))) *
    (∑' m, ‖a_tau m‖)
  have hC : 0 ≤ Cb + Ct := by positivity
  have hbd : ∀ j : ℕ, ‖b j - tAction ψ φ a_tau j‖ ≤ Cb + Ct := fun j ↦
    (norm_sub_le _ _).trans
      (add_le_add (hb.le_tsum j fun _ _ ↦ norm_nonneg _) (norm_tAction_le hψ hφ hat j))
  rw [show (∑' j : ℕ, tBlock d τ g pInv l j (a_tau j)) = tAction ψ φ a_tau l by
      rw [tAction_def]
      exact tsum_congr fun j ↦ by rw [tBlockFactored_eq_tBlock hψ hφ hg hpInv l j],
    show (∑' j : ℕ, pBlock d τ pInv l j (pInvAction θ (fun k ↦ b k - tAction ψ φ a_tau k) j)) =
      ∑' j : ℕ, pBlockFactored ψ l j (pInvAction θ (fun k ↦ b k - tAction ψ φ a_tau k) j) from
      tsum_congr fun j ↦ by rw [pBlockFactored_eq_pBlock hψ hpInv l j]]
  exact (tsum_pBlockFactored_pInvAction_eq_self hψ hθ hψθ hθψ hC hbd l).symm

end Helpers

/-! ### 2. Factored Dual Residual Vectors and MSE-to-Linear-Error Bridge -/

/-- Factored dual residual vector `u_f(ω) = Ψ⁰(ω)ᵀ r⁰_{τ,f}(ω)` for the signal density. -/
def factoredUF {ι : Type*} (θ ψ φ : ℕ → HOp ι) (b a_tau : ℕ → HVec ι) (ω : ℝ) : HVec ι :=
  transposeOp (causalSeries ψ ω) (factoredR0F θ ψ φ b a_tau ω)

theorem factoredUF_def {ι : Type*} (θ ψ φ : ℕ → HOp ι) (b a_tau : ℕ → HVec ι) (ω : ℝ) :
    factoredUF θ ψ φ b a_tau ω = transposeOp (causalSeries ψ ω) (factoredR0F θ ψ φ b a_tau ω) :=
  by rfl

/-- Factored dual residual vector `u_g(ω) = Ψ⁰(ω)ᵀ r⁰_{τ,g}(ω)` for the noise density. -/
def factoredUG {ι : Type*} (d τ : ℕ) (θ ψ φ : ℕ → HOp ι) (b a a_tau : ℕ → HVec ι)
    (ω : ℝ) : HVec ι :=
  transposeOp (causalSeries ψ ω) (factoredR0G d τ θ ψ φ b a a_tau ω)

theorem factoredUG_def {ι : Type*} (d τ : ℕ) (θ ψ φ : ℕ → HOp ι) (b a a_tau : ℕ → HVec ι)
    (ω : ℝ) :
    factoredUG d τ θ ψ φ b a a_tau ω =
      transposeOp (causalSeries ψ ω) (factoredR0G d τ θ ψ φ b a a_tau ω) := by rfl

/-- Pointwise a.e. decomposition on `(-π, π]` of `mseIntegrand` into the factored signal and
noise quadratic forms defining `linearErrorF` and `linearErrorG`. -/
theorem mseIntegrand_factored_eq_linearError_ae {ι : Type*} {d τ : ℕ} (hτ : 0 < τ)
    {ψ₀ θ₀ φ₀ : ℕ → HOp ι} {b a a_tau : ℕ → HVec ι}
    (hψ₀ : Summable fun k ↦ ‖ψ₀ k‖) (hθ₀ : Summable fun k ↦ ‖θ₀ k‖)
    (hθψ₀ : ∀ n, ∑ r ∈ Finset.range (n + 1), θ₀ r ∘L ψ₀ (n - r) = if n = 0 then 1 else 0)
    {hStar : ℝ → HVec ι} (hh : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      incFactor d τ ω • trigSeries b ω - hStar ω = hTildeTau d τ ψ₀ θ₀ φ₀ b a_tau ω)
    (f g : ℝ → HOp ι) :
    ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      mseIntegrand d τ f g (trigSeries b) (trigSeries a) hStar ω =
        incWeight d τ ω * (spectralPairing (f ω) (factoredUF θ₀ ψ₀ φ₀ b a_tau ω)
            (factoredUF θ₀ ψ₀ φ₀ b a_tau ω)).re +
          (spectralPairing (g ω) (factoredUG d τ θ₀ ψ₀ φ₀ b a a_tau ω)
            (factoredUG d τ θ₀ ψ₀ φ₀ b a a_tau ω)).re := by
  filter_upwards [ae_ne_zero_and_cexp_ne_one hτ, hh] with ω ⟨hω, _⟩ hhω
  rw [mseIntegrand_eq_factoredR0 hψ₀ hθ₀ hθψ₀ hω hhω, factoredUF_def, factoredUG_def,
    spectralPairing_transposeOp_both, spectralPairing_transposeOp_both]

/-- Integrability of the factored signal and noise quadratic forms implies `IntervalIntegrable` of
`mseIntegrand`. -/
theorem intervalIntegrable_mseIntegrand_factored_of_linearError {ι : Type*} {d τ : ℕ} (hτ : 0 < τ)
    {ψ₀ θ₀ φ₀ : ℕ → HOp ι} {b a a_tau : ℕ → HVec ι}
    (hψ₀ : Summable fun k ↦ ‖ψ₀ k‖) (hθ₀ : Summable fun k ↦ ‖θ₀ k‖)
    (hθψ₀ : ∀ n, ∑ r ∈ Finset.range (n + 1), θ₀ r ∘L ψ₀ (n - r) = if n = 0 then 1 else 0)
    {hStar : ℝ → HVec ι} (hh : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      incFactor d τ ω • trigSeries b ω - hStar ω = hTildeTau d τ ψ₀ θ₀ φ₀ b a_tau ω)
    {f g : ℝ → HOp ι}
    (hf_int : IntervalIntegrable (fun ω ↦ incWeight d τ ω * (spectralPairing (f ω)
      (factoredUF θ₀ ψ₀ φ₀ b a_tau ω) (factoredUF θ₀ ψ₀ φ₀ b a_tau ω)).re)
      volume (-Real.pi) Real.pi)
    (hg_int : IntervalIntegrable (fun ω ↦ (spectralPairing (g ω)
      (factoredUG d τ θ₀ ψ₀ φ₀ b a a_tau ω) (factoredUG d τ θ₀ ψ₀ φ₀ b a a_tau ω)).re)
      volume (-Real.pi) Real.pi) :
    IntervalIntegrable (mseIntegrand d τ f g (trigSeries b) (trigSeries a) hStar)
      volume (-Real.pi) Real.pi := by
  refine (hf_int.add hg_int).congr_ae ?_
  rw [Set.uIoc_of_le pi_le]
  exact (mseIntegrand_factored_eq_linearError_ae hτ hψ₀ hθ₀ hθψ₀ hh f g).mono fun _ hω ↦ hω.symm

/-- Concrete bridge from `predictionMSE` to `linearErrorF + linearErrorG` using the factored dual
vectors `factoredUF` and `factoredUG`. -/
theorem predictionMSE_factored_eq_linearError_add {ι : Type*} {d τ : ℕ} (hτ : 0 < τ)
    {ψ₀ θ₀ φ₀ : ℕ → HOp ι} {b a a_tau : ℕ → HVec ι}
    (hψ₀ : Summable fun k ↦ ‖ψ₀ k‖) (hθ₀ : Summable fun k ↦ ‖θ₀ k‖)
    (hθψ₀ : ∀ n, ∑ r ∈ Finset.range (n + 1), θ₀ r ∘L ψ₀ (n - r) = if n = 0 then 1 else 0)
    {hStar : ℝ → HVec ι} (hh : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      incFactor d τ ω • trigSeries b ω - hStar ω = hTildeTau d τ ψ₀ θ₀ φ₀ b a_tau ω)
    {f g : ℝ → HOp ι}
    (hf_int : IntervalIntegrable (fun ω ↦ incWeight d τ ω * (spectralPairing (f ω)
      (factoredUF θ₀ ψ₀ φ₀ b a_tau ω) (factoredUF θ₀ ψ₀ φ₀ b a_tau ω)).re)
      volume (-Real.pi) Real.pi)
    (hg_int : IntervalIntegrable (fun ω ↦ (spectralPairing (g ω)
      (factoredUG d τ θ₀ ψ₀ φ₀ b a a_tau ω) (factoredUG d τ θ₀ ψ₀ φ₀ b a a_tau ω)).re)
      volume (-Real.pi) Real.pi) :
    predictionMSE d τ f g (trigSeries b) (trigSeries a) hStar =
      linearErrorF (incWeight d τ) (factoredUF θ₀ ψ₀ φ₀ b a_tau) f +
      linearErrorG (factoredUG d τ θ₀ ψ₀ φ₀ b a a_tau) g := by
  rw [predictionMSE_def, linearErrorF_def, linearErrorG_def, ← mul_add,
    ← intervalIntegral.integral_add hf_int hg_int]
  congr 1; refine intervalIntegral.integral_congr_ae_restrict ?_
  rw [Set.uIoc_of_le pi_le]
  exact mseIntegrand_factored_eq_linearError_ae hτ hψ₀ hθ₀ hθψ₀ hh f g

/-! ### 3. Factored KKT Equivalences -/

section FactoredKKT

private lemma isSelfAdjoint_conj_adjoint {ι : Type*} (A T : HOp ι) (hT_sa : IsSelfAdjoint T) :
    IsSelfAdjoint (A ∘L T ∘L A.adjoint) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.isSelfAdjoint_iff'.mp hT_sa, ContinuousLinearMap.comp_assoc]

private lemma isPositive_conj_adjoint {ι : Type*} (A T : HOp ι)
    (hT_sa : IsSelfAdjoint T) (hT : T.IsPositive) : (A ∘L T ∘L A.adjoint).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff']
  refine ⟨isSelfAdjoint_conj_adjoint A T hT_sa, fun x ↦ ?_⟩
  simp only [ContinuousLinearMap.comp_apply]
  rw [← ContinuousLinearMap.adjoint_inner_right]
  exact hT.inner_nonneg_left (A.adjoint x)

private lemma transposeOp_causal_comp {ι : Type*} {α β : ℕ → HOp ι} (ω : ℝ)
    (hα : Summable fun k ↦ ‖α k‖) (hβ : Summable fun k ↦ ‖β k‖)
    (hαβ : ∀ n, ∑ r ∈ Finset.range (n + 1), α r ∘L β (n - r) = if n = 0 then 1 else 0) :
    transposeOp (causalSeries β ω) ∘L transposeOp (causalSeries α ω) = 1 := by
  rw [← transposeOp_comp, causalSeries_comp_eq_one hα hβ hαβ ω, transposeOp_one]

private lemma rankOne_factored_conj {ι : Type*} {ψ θ : ℕ → HOp ι} (ω : ℝ)
    (hψ : Summable fun k ↦ ‖ψ k‖) (hθ : Summable fun k ↦ ‖θ k‖)
    (hψθ : ∀ n, ∑ r ∈ Finset.range (n + 1), ψ r ∘L θ (n - r) = if n = 0 then 1 else 0)
    (r : HVec ι) :
    transposeOp (causalSeries θ ω) ∘L
      rankOne ℂ (transposeOp (causalSeries ψ ω) r) (transposeOp (causalSeries ψ ω) r) ∘L
      conjOp (causalSeries θ ω) = rankOne ℂ r r := by
  let A := transposeOp (causalSeries θ ω); let B := transposeOp (causalSeries ψ ω)
  have hAB : A ∘L B = 1 := transposeOp_causal_comp ω hψ hθ hψθ
  have hABr : A (B r) = r := by rw [← ContinuousLinearMap.comp_apply A B, hAB]; simp
  change (A ∘L rankOne ℂ (B r) (B r)) ∘L conjOp (causalSeries θ ω) = rankOne ℂ r r
  rw [← adjoint_transposeOp (causalSeries θ ω)]
  change (A ∘L rankOne ℂ (B r) (B r)) ∘L A.adjoint = rankOne ℂ r r
  rw [comp_rankOne, hABr, rankOne_comp, ContinuousLinearMap.adjoint_adjoint, hABr]

private lemma rankOne_conj_unfactored {ι : Type*} (ψ : ℕ → HOp ι) (ω : ℝ) (r : HVec ι) :
    transposeOp (causalSeries ψ ω) ∘L rankOne ℂ r r ∘L conjOp (causalSeries ψ ω) =
      rankOne ℂ (transposeOp (causalSeries ψ ω) r) (transposeOp (causalSeries ψ ω) r) := by
  let B := transposeOp (causalSeries ψ ω)
  rw [← adjoint_transposeOp (causalSeries ψ ω)]
  change (B ∘L rankOne ℂ r r) ∘L B.adjoint = rankOne ℂ (B r) (B r)
  rw [comp_rankOne, rankOne_comp, ContinuousLinearMap.adjoint_adjoint]

private lemma factored_conj_cancel {ι : Type*} {ψ θ : ℕ → HOp ι} (ω : ℝ)
    (hψ : Summable fun k ↦ ‖ψ k‖) (hθ : Summable fun k ↦ ‖θ k‖)
    (hθψ : ∀ n, ∑ r ∈ Finset.range (n + 1), θ r ∘L ψ (n - r) = if n = 0 then 1 else 0)
    (T : HOp ι) :
    transposeOp (causalSeries ψ ω) ∘L
      (transposeOp (causalSeries θ ω) ∘L T ∘L conjOp (causalSeries θ ω)) ∘L
      conjOp (causalSeries ψ ω) = T := by
  have hBA : transposeOp (causalSeries ψ ω) ∘L transposeOp (causalSeries θ ω) = 1 :=
    transposeOp_causal_comp ω hθ hψ hθψ
  have hAB_adj : conjOp (causalSeries θ ω) ∘L conjOp (causalSeries ψ ω) = 1 := by
    rw [← conjOp_comp, causalSeries_comp_eq_one hθ hψ hθψ ω, conjOp_one]
  rw [← ContinuousLinearMap.comp_assoc (transposeOp (causalSeries ψ ω)),
    ← ContinuousLinearMap.comp_assoc (transposeOp (causalSeries ψ ω)), hBA, clm_one_comp,
    ContinuousLinearMap.comp_assoc, hAB_adj, clm_comp_one]

/-- Factored Loewner-order KKT equivalence: `R ≤ K` iff `r r* ≤ Θᵀ Kᵀ Θ̄` when `K` is
self-adjoint and `Ψ`, `Θ` are mutually inverse causal factors. -/
theorem loewnerLe_rankOne_factored_iff {ι : Type*} {ψ θ : ℕ → HOp ι} {ω : ℝ} {K : HOp ι}
    (hψ : Summable fun k ↦ ‖ψ k‖) (hθ : Summable fun k ↦ ‖θ k‖)
    (hψθ : ∀ n, ∑ r ∈ Finset.range (n + 1), ψ r ∘L θ (n - r) = if n = 0 then 1 else 0)
    (hθψ : ∀ n, ∑ r ∈ Finset.range (n + 1), θ r ∘L ψ (n - r) = if n = 0 then 1 else 0)
    (hK_sa : IsSelfAdjoint K) (r : HVec ι) :
    LoewnerLe (rankOne ℂ (conjVec (transposeOp (causalSeries ψ ω) r))
        (conjVec (transposeOp (causalSeries ψ ω) r))) K ↔
      LoewnerLe (rankOne ℂ r r)
        (transposeOp (causalSeries θ ω) ∘L transposeOp K ∘L conjOp (causalSeries θ ω)) := by
  let A := transposeOp (causalSeries θ ω); let B := transposeOp (causalSeries ψ ω)
  have hKt_sa : IsSelfAdjoint (transposeOp K) := (transposeOp_isSelfAdjoint_iff K).mpr hK_sa
  have hA_conj : A.adjoint = conjOp (causalSeries θ ω) := adjoint_transposeOp _
  have hB_conj : B.adjoint = conjOp (causalSeries ψ ω) := adjoint_transposeOp _
  rw [← loewnerLe_transposeOp_iff, transposeOp_rankOne_conjVec, loewnerLe_iff, loewnerLe_iff]
  refine ⟨fun hpos ↦ ?_, fun hpos ↦ ?_⟩
  · have hconj := isPositive_conj_adjoint A _ (hKt_sa.sub (rankOne_self_isSelfAdjoint (B r))) hpos
    rwa [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, hA_conj,
      rankOne_factored_conj ω hψ hθ hψθ r] at hconj
  · have hconj := isPositive_conj_adjoint B _
      (show IsSelfAdjoint (A ∘L transposeOp K ∘L conjOp (causalSeries θ ω) - rankOne ℂ r r) from
        (hA_conj ▸ isSelfAdjoint_conj_adjoint A _ hKt_sa).sub (rankOne_self_isSelfAdjoint r)) hpos
    rwa [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, hB_conj,
      factored_conj_cancel ω hψ hθ hθψ (transposeOp K), rankOne_conj_unfactored ψ ω r] at hconj

/-- Scaled factored Loewner-order KKT equivalence for real scalar multiples `(c : ℂ) • B`. -/
theorem loewnerLe_rankOne_factored_smul_iff {ι : Type*} {ψ θ : ℕ → HOp ι} {ω : ℝ}
    (hψ : Summable fun k ↦ ‖ψ k‖) (hθ : Summable fun k ↦ ‖θ k‖)
    (hψθ : ∀ n, ∑ r ∈ Finset.range (n + 1), ψ r ∘L θ (n - r) = if n = 0 then 1 else 0)
    (hθψ : ∀ n, ∑ r ∈ Finset.range (n + 1), θ r ∘L ψ (n - r) = if n = 0 then 1 else 0)
    (c : ℝ) {B : HOp ι} (hB_sa : IsSelfAdjoint B) (r : HVec ι) :
    LoewnerLe (rankOne ℂ (conjVec (transposeOp (causalSeries ψ ω) r))
        (conjVec (transposeOp (causalSeries ψ ω) r))) ((c : ℂ) • B) ↔
      LoewnerLe (rankOne ℂ r r) ((c : ℂ) •
        (transposeOp (causalSeries θ ω) ∘L transposeOp B ∘L conjOp (causalSeries θ ω))) := by
  have hcB_sa : IsSelfAdjoint ((c : ℂ) • B) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff', ContinuousLinearMap.adjoint.map_smulₛₗ,
      conj_ofReal, ContinuousLinearMap.isSelfAdjoint_iff'.mp hB_sa]
  simpa only [transposeOp_smul, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
    using loewnerLe_rankOne_factored_iff hψ hθ hψθ hθψ hcB_sa r

/-- Factored rank-one operator equality equivalence: `R = K` iff `r r* = Θᵀ Kᵀ Θ̄`. -/
theorem eq_rankOne_factored_iff {ι : Type*} {ψ θ : ℕ → HOp ι} {ω : ℝ} {K : HOp ι}
    (hψ : Summable fun k ↦ ‖ψ k‖) (hθ : Summable fun k ↦ ‖θ k‖)
    (hψθ : ∀ n, ∑ r ∈ Finset.range (n + 1), ψ r ∘L θ (n - r) = if n = 0 then 1 else 0)
    (hθψ : ∀ n, ∑ r ∈ Finset.range (n + 1), θ r ∘L ψ (n - r) = if n = 0 then 1 else 0)
    (r : HVec ι) :
    rankOne ℂ (conjVec (transposeOp (causalSeries ψ ω) r))
        (conjVec (transposeOp (causalSeries ψ ω) r)) = K ↔
      rankOne ℂ r r =
        transposeOp (causalSeries θ ω) ∘L transposeOp K ∘L conjOp (causalSeries θ ω) := by
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have htr := congrArg transposeOp heq
    rw [transposeOp_rankOne_conjVec] at htr
    rw [← rankOne_factored_conj ω hψ hθ hψθ r, htr]
  · have h1 := congrArg
      (fun T ↦ transposeOp (causalSeries ψ ω) ∘L T ∘L conjOp (causalSeries ψ ω)) heq
    rw [rankOne_conj_unfactored ψ ω r, factored_conj_cancel ω hψ hθ hθψ (transposeOp K)] at h1
    have htr : rankOne ℂ (conjVec (transposeOp (causalSeries ψ ω) r))
        (conjVec (transposeOp (causalSeries ψ ω) r)) = transposeOp (rankOne ℂ
          (transposeOp (causalSeries ψ ω) r) (transposeOp (causalSeries ψ ω) r)) := by
      simpa only [conjVec_conjVec] using
        (transposeOp_rankOne_conjVec (conjVec (transposeOp (causalSeries ψ ω) r))).symm
    rw [htr, h1, transposeOp_transposeOp]

/-- Factored complementary-slackness equivalence
`(K - R) ∘L M = 0 ↔ (Ψ M)ᵀ (Θᵀ Kᵀ Θ̄ - r r*) = 0`. -/
theorem comp_eq_zero_rankOne_factored_iff {ι : Type*} {ψ θ : ℕ → HOp ι} {ω : ℝ} {K M : HOp ι}
    (hψ : Summable fun k ↦ ‖ψ k‖) (hθ : Summable fun k ↦ ‖θ k‖)
    (hψθ : ∀ n, ∑ r ∈ Finset.range (n + 1), ψ r ∘L θ (n - r) = if n = 0 then 1 else 0)
    (hθψ : ∀ n, ∑ r ∈ Finset.range (n + 1), θ r ∘L ψ (n - r) = if n = 0 then 1 else 0)
    (r : HVec ι) :
    (K - rankOne ℂ (conjVec (transposeOp (causalSeries ψ ω) r))
          (conjVec (transposeOp (causalSeries ψ ω) r))) ∘L M = 0 ↔
      transposeOp (causalSeries ψ ω ∘L M) ∘L
        (transposeOp (causalSeries θ ω) ∘L transposeOp K ∘L conjOp (causalSeries θ ω) -
          rankOne ℂ r r) = 0 := by
  let A := transposeOp (causalSeries θ ω); let B := transposeOp (causalSeries ψ ω)
  let R := rankOne ℂ (conjVec (B r)) (conjVec (B r))
  have hid : transposeOp (causalSeries ψ ω ∘L M) ∘L
      (A ∘L transposeOp K ∘L conjOp (causalSeries θ ω) - rankOne ℂ r r) =
      transposeOp ((K - R) ∘L M) ∘L conjOp (causalSeries θ ω) := by
    rw [← rankOne_factored_conj ω hψ hθ hψθ r, ← ContinuousLinearMap.comp_sub,
      ← ContinuousLinearMap.sub_comp, ← transposeOp_rankOne_conjVec, ← transposeOp_sub,
      transposeOp_comp (causalSeries ψ ω) M, ContinuousLinearMap.comp_assoc (transposeOp M) B,
      ← ContinuousLinearMap.comp_assoc B A, transposeOp_causal_comp ω hθ hψ hθψ, clm_one_comp,
      ← ContinuousLinearMap.comp_assoc (transposeOp M), ← transposeOp_comp (K - R) M]
  rw [hid]
  refine ⟨fun h ↦ by rw [h, transposeOp_zero, ContinuousLinearMap.zero_comp], fun h ↦ ?_⟩
  have h1 := congrArg (fun T ↦ T ∘L conjOp (causalSeries ψ ω)) h
  rw [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_assoc, ← conjOp_comp,
    causalSeries_comp_eq_one hθ hψ hθψ ω, conjOp_one, clm_comp_one] at h1
  have h2 := congrArg transposeOp h1
  rwa [transposeOp_transposeOp, transposeOp_zero] at h2

end FactoredKKT

/-! ### 4. Factored Least-Favorable Characterizations (Lemmas 5.2, 5.3, and 5.4) -/

/-- Lemma 5.2 (`\label{simple_minimax1_e_n_c}`, `main.tex` L1243–1267): on a product class
`Df ×ˢ Dg` of canonically factored densities, `(f₀, g₀)` is least favorable iff
`(f₀, g₀) ∈ Df ×ˢ Dg` and maximizes `repairedAlgebraicMse`. -/
theorem lemma_5_2_factored_leastFavorable {ι : Type*} {d τ : ℕ} (hτ : 0 < τ)
    {b_seq a_seq a_tau : ℕ → HVec ι} {Df Dg : Set (ℝ → HOp ι)}
    {ψOf θOf φOf : (ℝ → HOp ι) × (ℝ → HOp ι) → ℕ → HOp ι}
    {pInvOf : (ℝ → HOp ι) × (ℝ → HOp ι) → ℝ → HOp ι}
    (ha_sum : Summable fun j ↦ ‖a_seq j‖) (hb_sum : Summable fun j ↦ ‖b_seq j‖)
    (hat_sum : Summable fun j ↦ ‖a_tau j‖)
    (hψ_sum : ∀ fg ∈ Df ×ˢ Dg, Summable fun k ↦ ‖ψOf fg k‖)
    (hθ_sum : ∀ fg ∈ Df ×ˢ Dg, Summable fun k ↦ ‖θOf fg k‖)
    (hφ_sum : ∀ fg ∈ Df ×ˢ Dg, Summable fun m ↦ ‖φOf fg m‖)
    (hψθ : ∀ fg ∈ Df ×ˢ Dg, ∀ n,
      ∑ r ∈ Finset.range (n + 1), ψOf fg r ∘L θOf fg (n - r) = if n = 0 then 1 else 0)
    (hθψ : ∀ fg ∈ Df ×ˢ Dg, ∀ n,
      ∑ r ∈ Finset.range (n + 1), θOf fg r ∘L ψOf fg (n - r) = if n = 0 then 1 else 0)
    (hinv : ∀ fg ∈ Df ×ˢ Dg, ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      combinedDensity d fg.1 fg.2 ω ∘L pInvOf fg ω = 1)
    (hg_fact : ∀ fg ∈ Df ×ˢ Dg, ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      fg.2 ω = causalSeries (φOf fg) ω ∘L (causalSeries (φOf fg) ω).adjoint)
    (hfact : ∀ fg ∈ Df ×ˢ Dg, ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (incWeight d τ ω : ℂ) • combinedDensity d fg.1 fg.2 ω =
        causalSeries (θOf fg) ω ∘L (causalSeries (θOf fg) ω).adjoint)
    (hA : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      trigSeries a_tau ω = (1 - cexp (I * ω * τ)) ^ d • trigSeries a_seq ω)
    (f₀ g₀ : ℝ → HOp ι) :
    let hOpt := fun fg : (ℝ → HOp ι) × (ℝ → HOp ι) ↦
      optimalSpectralChar d τ fg.2 (pInvOf fg) (trigSeries b_seq) (trigSeries a_tau)
        (trigSeries (pInvAction (θOf fg) (fun j ↦ b_seq j - tAction (ψOf fg) (φOf fg) a_tau j)))
    IsLeastFavorable (fun h fg ↦ predictionMSE d τ fg.1 fg.2 (trigSeries b_seq)
        (trigSeries a_seq) h) hOpt (Df ×ˢ Dg) (f₀, g₀) ↔
      (f₀, g₀) ∈ Df ×ˢ Dg ∧ ∀ fg ∈ Df ×ˢ Dg,
        repairedAlgebraicMse (ψOf fg) (φOf fg) (θOf fg) a_seq b_seq a_tau ≤
          repairedAlgebraicMse (ψOf (f₀, g₀)) (φOf (f₀, g₀)) (θOf (f₀, g₀))
            a_seq b_seq a_tau := by
  intro hOpt
  have herr : ∀ fg ∈ Df ×ˢ Dg, predictionMSE d τ fg.1 fg.2 (trigSeries b_seq) (trigSeries a_seq)
      (hOpt fg) = repairedAlgebraicMse (ψOf fg) (φOf fg) (θOf fg) a_seq b_seq a_tau :=
    fun fg hfg ↦ optimalSpectralChar_predictionMSE_eq_repairedAlgebraicMse hτ (hψ_sum fg hfg)
      (hθ_sum fg hfg) (hφ_sum fg hfg) ha_sum hb_sum hat_sum (hψθ fg hfg) (hθψ fg hfg)
      (hinv fg hfg) (hg_fact fg hfg) (hfact fg hfg) hA
  rw [isLeastFavorable_iff]
  refine ⟨fun ⟨hm, hle⟩ ↦ ⟨hm, fun fg hfg ↦ ?_⟩, fun ⟨hm, hle⟩ ↦ ⟨hm, fun fg hfg ↦ ?_⟩⟩
  · simpa only [herr fg hfg, herr _ hm] using hle fg hfg
  · simpa only [herr fg hfg, herr _ hm] using hle fg hfg

/-- Lemma 5.3 (`\label{simple_minimax2_e_n_c}`, `main.tex` L1269–1292): for a fixed known signal
density `f`, `g₀` is least favorable in `Dg` iff `g₀ ∈ Dg` and maximizes
`repairedAlgebraicMse`. -/
theorem lemma_5_3_factored_leastFavorable_knownF {ι : Type*} {d τ : ℕ} (hτ : 0 < τ)
    {f : ℝ → HOp ι} {b_seq a_seq a_tau : ℕ → HVec ι} {Dg : Set (ℝ → HOp ι)}
    {ψOf θOf φOf : (ℝ → HOp ι) → ℕ → HOp ι} {pInvOf : (ℝ → HOp ι) → ℝ → HOp ι}
    (ha_sum : Summable fun j ↦ ‖a_seq j‖) (hb_sum : Summable fun j ↦ ‖b_seq j‖)
    (hat_sum : Summable fun j ↦ ‖a_tau j‖)
    (hψ_sum : ∀ g ∈ Dg, Summable fun k ↦ ‖ψOf g k‖)
    (hθ_sum : ∀ g ∈ Dg, Summable fun k ↦ ‖θOf g k‖)
    (hφ_sum : ∀ g ∈ Dg, Summable fun m ↦ ‖φOf g m‖)
    (hψθ : ∀ g ∈ Dg, ∀ n,
      ∑ r ∈ Finset.range (n + 1), ψOf g r ∘L θOf g (n - r) = if n = 0 then 1 else 0)
    (hθψ : ∀ g ∈ Dg, ∀ n,
      ∑ r ∈ Finset.range (n + 1), θOf g r ∘L ψOf g (n - r) = if n = 0 then 1 else 0)
    (hinv : ∀ g ∈ Dg, ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      combinedDensity d f g ω ∘L pInvOf g ω = 1)
    (hg_fact : ∀ g ∈ Dg, ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      g ω = causalSeries (φOf g) ω ∘L (causalSeries (φOf g) ω).adjoint)
    (hfact : ∀ g ∈ Dg, ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (incWeight d τ ω : ℂ) • combinedDensity d f g ω =
        causalSeries (θOf g) ω ∘L (causalSeries (θOf g) ω).adjoint)
    (hA : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      trigSeries a_tau ω = (1 - cexp (I * ω * τ)) ^ d • trigSeries a_seq ω)
    (g₀ : ℝ → HOp ι) :
    let hOpt := fun g : ℝ → HOp ι ↦
      optimalSpectralChar d τ g (pInvOf g) (trigSeries b_seq) (trigSeries a_tau)
        (trigSeries (pInvAction (θOf g) (fun j ↦ b_seq j - tAction (ψOf g) (φOf g) a_tau j)))
    IsLeastFavorable (fun h g ↦ predictionMSE d τ f g (trigSeries b_seq) (trigSeries a_seq) h)
        hOpt Dg g₀ ↔
      g₀ ∈ Dg ∧ ∀ g ∈ Dg,
        repairedAlgebraicMse (ψOf g) (φOf g) (θOf g) a_seq b_seq a_tau ≤
          repairedAlgebraicMse (ψOf g₀) (φOf g₀) (θOf g₀) a_seq b_seq a_tau := by
  intro hOpt
  have herr : ∀ g ∈ Dg, predictionMSE d τ f g (trigSeries b_seq) (trigSeries a_seq) (hOpt g) =
      repairedAlgebraicMse (ψOf g) (φOf g) (θOf g) a_seq b_seq a_tau := fun g hg ↦
    optimalSpectralChar_predictionMSE_eq_repairedAlgebraicMse hτ (hψ_sum g hg) (hθ_sum g hg)
      (hφ_sum g hg) ha_sum hb_sum hat_sum (hψθ g hg) (hθψ g hg)
      (hinv g hg) (hg_fact g hg) (hfact g hg) hA
  rw [isLeastFavorable_iff]
  exact ⟨fun ⟨hm, hle⟩ ↦ ⟨hm, fun g hg ↦ by simpa only [herr g hg, herr _ hm] using hle g hg⟩,
    fun ⟨hm, hle⟩ ↦ ⟨hm, fun g hg ↦ by simpa only [herr g hg, herr _ hm] using hle g hg⟩⟩

/-- Exact `f`-dependent algebraic MSE objective for Lemma 5.4 (known noise density `g`). -/
def repairedKnownGMse {ι : Type*} (ψ φ θ : ℕ → HOp ι) (b a_tau : ℕ → HVec ι) : ℝ :=
  (∑' m : ℕ, ‖rTauCoeff θ b m‖ ^ 2) - (∑' m : ℕ, ‖cTauGCoeff ψ φ a_tau (m + 1)‖ ^ 2) -
    2 * (∑' m : ℕ, inner ℂ (zAction ψ φ a_tau m) (rTauCoeff θ b m)).re

theorem repairedKnownGMse_def {ι : Type*} (ψ φ θ : ℕ → HOp ι) (b a_tau : ℕ → HVec ι) :
    repairedKnownGMse ψ φ θ b a_tau =
      (∑' m : ℕ, ‖rTauCoeff θ b m‖ ^ 2) - (∑' m : ℕ, ‖cTauGCoeff ψ φ a_tau (m + 1)‖ ^ 2) -
        2 * (∑' m : ℕ, inner ℂ (zAction ψ φ a_tau m) (rTauCoeff θ b m)).re := by rfl

/-- Decomposition of `repairedAlgebraicMse` into the `g`-only `Φ` norms and
`repairedKnownGMse`. -/
theorem repairedAlgebraicMse_eq_phi_add_repairedKnownGMse {ι : Type*} (ψ φ θ : ℕ → HOp ι)
    (a b a_tau : ℕ → HVec ι) :
    repairedAlgebraicMse ψ φ θ a b a_tau =
      (∑' n : ℕ, ‖phiTransposeAction φ a n‖ ^ 2) +
        (∑' m : ℕ, ‖phiTildeAction φ a (m + 1)‖ ^ 2) + repairedKnownGMse ψ φ θ b a_tau := by
  rw [repairedAlgebraicMse_def, repairedKnownGMse_def]; ring

/-- Literal printed Lemma 5.4 objective (`\label{simple_minimax3_e_n_c}`,
`main.tex` L1304–1306). -/
def printedSimpleMinimax3 {ι : Type*} (ψ φ θ : ℕ → HOp ι) (b a_tau : ℕ → HVec ι) : ℝ :=
  (∑' m : ℕ, inner ℂ (rTauCoeff θ b m)
      (rTauCoeff θ b m - if m = 0 then 0 else cTauGCoeff ψ φ a_tau m)).re -
    (∑' m : ℕ, inner ℂ (zAction ψ φ a_tau m) (rTauCoeff θ b m)).re -
    (∑' m : ℕ, inner ℂ (cTauGCoeff ψ φ a_tau (m + 1)) (zAction ψ φ a_tau (m + 1))).re

theorem printedSimpleMinimax3_def {ι : Type*} (ψ φ θ : ℕ → HOp ι) (b a_tau : ℕ → HVec ι) :
    printedSimpleMinimax3 ψ φ θ b a_tau =
      (∑' m : ℕ, inner ℂ (rTauCoeff θ b m)
          (rTauCoeff θ b m - if m = 0 then 0 else cTauGCoeff ψ φ a_tau m)).re -
        (∑' m : ℕ, inner ℂ (zAction ψ φ a_tau m) (rTauCoeff θ b m)).re -
        (∑' m : ℕ, inner ℂ (cTauGCoeff ψ φ a_tau (m + 1)) (zAction ψ φ a_tau (m + 1))).re := by
  rfl

/-- Repaired Lemma 5.4 (`\label{simple_minimax3_e_n_c}`, `main.tex` L1294–1317): for a fixed known
noise density `g` with canonical factorization `g = Φ Φ†`, `f₀` is least favorable in `Df` iff
`f₀ ∈ Df` and maximizes `repairedKnownGMse`. -/
theorem lemma_5_4_factored_leastFavorable_knownG {ι : Type*} {d τ : ℕ} (hτ : 0 < τ)
    {g : ℝ → HOp ι} {φ₀ : ℕ → HOp ι} {b_seq a_seq a_tau : ℕ → HVec ι} {Df : Set (ℝ → HOp ι)}
    {ψOf θOf : (ℝ → HOp ι) → ℕ → HOp ι} {pInvOf : (ℝ → HOp ι) → ℝ → HOp ι}
    (hφ₀_sum : Summable fun m ↦ ‖φ₀ m‖)
    (ha_sum : Summable fun j ↦ ‖a_seq j‖) (hb_sum : Summable fun j ↦ ‖b_seq j‖)
    (hat_sum : Summable fun j ↦ ‖a_tau j‖)
    (hψ_sum : ∀ f ∈ Df, Summable fun k ↦ ‖ψOf f k‖)
    (hθ_sum : ∀ f ∈ Df, Summable fun k ↦ ‖θOf f k‖)
    (hψθ : ∀ f ∈ Df, ∀ n,
      ∑ r ∈ Finset.range (n + 1), ψOf f r ∘L θOf f (n - r) = if n = 0 then 1 else 0)
    (hθψ : ∀ f ∈ Df, ∀ n,
      ∑ r ∈ Finset.range (n + 1), θOf f r ∘L ψOf f (n - r) = if n = 0 then 1 else 0)
    (hinv : ∀ f ∈ Df, ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      combinedDensity d f g ω ∘L pInvOf f ω = 1)
    (hg_fact : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      g ω = causalSeries φ₀ ω ∘L (causalSeries φ₀ ω).adjoint)
    (hfact : ∀ f ∈ Df, ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (incWeight d τ ω : ℂ) • combinedDensity d f g ω =
        causalSeries (θOf f) ω ∘L (causalSeries (θOf f) ω).adjoint)
    (hA : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      trigSeries a_tau ω = (1 - cexp (I * ω * τ)) ^ d • trigSeries a_seq ω)
    (f₀ : ℝ → HOp ι) :
    let hOpt := fun f : ℝ → HOp ι ↦
      optimalSpectralChar d τ g (pInvOf f) (trigSeries b_seq) (trigSeries a_tau)
        (trigSeries (pInvAction (θOf f) (fun j ↦ b_seq j - tAction (ψOf f) φ₀ a_tau j)))
    IsLeastFavorable (fun h f ↦ predictionMSE d τ f g (trigSeries b_seq) (trigSeries a_seq) h)
        hOpt Df f₀ ↔
      f₀ ∈ Df ∧ ∀ f ∈ Df,
        repairedKnownGMse (ψOf f) φ₀ (θOf f) b_seq a_tau ≤
          repairedKnownGMse (ψOf f₀) φ₀ (θOf f₀) b_seq a_tau := by
  intro hOpt
  have herr : ∀ f ∈ Df, predictionMSE d τ f g (trigSeries b_seq) (trigSeries a_seq) (hOpt f) =
      ((∑' n : ℕ, ‖phiTransposeAction φ₀ a_seq n‖ ^ 2) +
        (∑' m : ℕ, ‖phiTildeAction φ₀ a_seq (m + 1)‖ ^ 2)) +
        repairedKnownGMse (ψOf f) φ₀ (θOf f) b_seq a_tau := fun f hf ↦ by
    rw [optimalSpectralChar_predictionMSE_eq_repairedAlgebraicMse hτ (hψ_sum f hf) (hθ_sum f hf)
      hφ₀_sum ha_sum hb_sum hat_sum (hψθ f hf) (hθψ f hf) (hinv f hf) hg_fact (hfact f hf) hA,
      repairedAlgebraicMse_eq_phi_add_repairedKnownGMse]
  rw [isLeastFavorable_iff]
  refine ⟨fun ⟨hm, hle⟩ ↦ ⟨hm, fun f hf ↦ ?_⟩, fun ⟨hm, hle⟩ ↦ ⟨hm, fun f hf ↦ ?_⟩⟩
  · have h1 := hle f hf; rw [herr f hf, herr _ hm] at h1; exact (add_le_add_iff_left _).mp h1
  · rw [herr f hf, herr _ hm]; exact add_le_add le_rfl (hle f hf)

/-! ### 5. Factored Product-Class and Known-Noise Minimax Bridges -/

/-- Factored product-class minimax-robustness bridge: given `f₀ ∈ Df` and `g₀ ∈ Dg` maximizing
the factored `linearErrorF` and `linearErrorG` functionals at `(factoredUF, factoredUG)` of
`(f₀, g₀)`, yields a saddle point, least favorability, and minimax robustness on `Df ×ˢ Dg`. -/
theorem factored_minimax_helper {ι : Type*} {d τ : ℕ} (hτ : 0 < τ)
    {b_seq a_seq a_tau : ℕ → HVec ι} {Df Dg : Set (ℝ → HOp ι)}
    {ψOf θOf φOf : (ℝ → HOp ι) × (ℝ → HOp ι) → ℕ → HOp ι}
    {pInvOf : (ℝ → HOp ι) × (ℝ → HOp ι) → ℝ → HOp ι}
    {f₀ g₀ : ℝ → HOp ι} (hf₀ : f₀ ∈ Df) (hg₀ : g₀ ∈ Dg)
    (ha_sum : Summable fun j ↦ ‖a_seq j‖) (hb_sum : Summable fun j ↦ ‖b_seq j‖)
    (hat_sum : Summable fun j ↦ ‖a_tau j‖)
    (hψ_sum : ∀ fg ∈ Df ×ˢ Dg, Summable fun k ↦ ‖ψOf fg k‖)
    (hθ_sum : ∀ fg ∈ Df ×ˢ Dg, Summable fun k ↦ ‖θOf fg k‖)
    (hφ_sum : ∀ fg ∈ Df ×ˢ Dg, Summable fun m ↦ ‖φOf fg m‖)
    (hψθ : ∀ fg ∈ Df ×ˢ Dg, ∀ n,
      ∑ r ∈ Finset.range (n + 1), ψOf fg r ∘L θOf fg (n - r) = if n = 0 then 1 else 0)
    (hθψ : ∀ fg ∈ Df ×ˢ Dg, ∀ n,
      ∑ r ∈ Finset.range (n + 1), θOf fg r ∘L ψOf fg (n - r) = if n = 0 then 1 else 0)
    (hspec : ∀ fg ∈ Df ×ˢ Dg, ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (fg.1 ω).IsPositive ∧ (fg.2 ω).IsPositive ∧
      pInvOf fg ω ∘L combinedDensity d fg.1 fg.2 ω = 1 ∧
      combinedDensity d fg.1 fg.2 ω ∘L pInvOf fg ω = 1)
    (hg_fact : ∀ fg ∈ Df ×ˢ Dg, ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      fg.2 ω = causalSeries (φOf fg) ω ∘L (causalSeries (φOf fg) ω).adjoint)
    (hfact : ∀ fg ∈ Df ×ˢ Dg, ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (incWeight d τ ω : ℂ) • combinedDensity d fg.1 fg.2 ω =
        causalSeries (θOf fg) ω ∘L (causalSeries (θOf fg) ω).adjoint)
    (hA : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      trigSeries a_tau ω = (1 - cexp (I * ω * τ)) ^ d • trigSeries a_seq ω)
    (hf_int : ∀ f ∈ Df, IntervalIntegrable (fun ω ↦ incWeight d τ ω * (spectralPairing (f ω)
      (factoredUF (θOf (f₀, g₀)) (ψOf (f₀, g₀)) (φOf (f₀, g₀)) b_seq a_tau ω)
      (factoredUF (θOf (f₀, g₀)) (ψOf (f₀, g₀)) (φOf (f₀, g₀)) b_seq a_tau ω)).re) volume
      (-Real.pi) Real.pi)
    (hg_int : ∀ g ∈ Dg, IntervalIntegrable (fun ω ↦ (spectralPairing (g ω)
      (factoredUG d τ (θOf (f₀, g₀)) (ψOf (f₀, g₀)) (φOf (f₀, g₀)) b_seq a_seq a_tau ω)
      (factoredUG d τ (θOf (f₀, g₀)) (ψOf (f₀, g₀)) (φOf (f₀, g₀)) b_seq a_seq a_tau ω)).re)
      volume (-Real.pi) Real.pi)
    (hf_opt : ∀ f ∈ Df, linearErrorF (incWeight d τ)
        (factoredUF (θOf (f₀, g₀)) (ψOf (f₀, g₀)) (φOf (f₀, g₀)) b_seq a_tau) f ≤
      linearErrorF (incWeight d τ)
        (factoredUF (θOf (f₀, g₀)) (ψOf (f₀, g₀)) (φOf (f₀, g₀)) b_seq a_tau) f₀)
    (hg_opt : ∀ g ∈ Dg, linearErrorG
        (factoredUG d τ (θOf (f₀, g₀)) (ψOf (f₀, g₀)) (φOf (f₀, g₀)) b_seq a_seq a_tau) g ≤
      linearErrorG
        (factoredUG d τ (θOf (f₀, g₀)) (ψOf (f₀, g₀)) (φOf (f₀, g₀)) b_seq a_seq a_tau) g₀) :
    let hOpt := fun fg : (ℝ → HOp ι) × (ℝ → HOp ι) ↦
      optimalSpectralChar d τ fg.2 (pInvOf fg) (trigSeries b_seq) (trigSeries a_tau)
        (trigSeries (pInvAction (θOf fg) (fun j ↦ b_seq j - tAction (ψOf fg) (φOf fg) a_tau j)))
    let Δ := fun (h : ℝ → HVec ι) (fg : (ℝ → HOp ι) × (ℝ → HOp ι)) ↦
      predictionMSE d τ fg.1 fg.2 (trigSeries b_seq) (trigSeries a_seq) h
    IsSaddlePointOn (admissibleCharSet d τ (trigSeries b_seq) (trigSeries a_seq) (Df ×ˢ Dg))
        (Df ×ˢ Dg) Δ (hOpt (f₀, g₀)) (f₀, g₀) ∧
      IsLeastFavorable Δ hOpt (Df ×ˢ Dg) (f₀, g₀) ∧
      IsMinimaxRobust Δ (admissibleCharSet d τ (trigSeries b_seq) (trigSeries a_seq) (Df ×ˢ Dg))
        (Df ×ˢ Dg) (hOpt (f₀, g₀)) := by
  intro hOpt Δ
  let cSeqOf := fun fg : (ℝ → HOp ι) × (ℝ → HOp ι) ↦
    pInvAction (θOf fg) (fun j ↦ b_seq j - tAction (ψOf fg) (φOf fg) a_tau j)
  have hfg₀ : (f₀, g₀) ∈ Df ×ˢ Dg := ⟨hf₀, hg₀⟩
  have hinv : ∀ fg ∈ Df ×ˢ Dg, ∀ᵐ ω ∂Iocπ, combinedDensity d fg.1 fg.2 ω ∘L pInvOf fg ω = 1 :=
    fun fg hfg ↦ (hspec fg hfg).mono fun _ h ↦ h.2.2.2
  have hc_sum : ∀ fg ∈ Df ×ˢ Dg, Summable fun j ↦ ‖cSeqOf fg j‖ := fun fg hfg ↦
    summable_norm_pInvAction_sub_tAction (hψ_sum fg hfg) (hθ_sum fg hfg) (hφ_sum fg hfg)
      hb_sum hat_sum (hψθ fg hfg)
  have hPQT : ∀ fg ∈ Df ×ˢ Dg,
      IIπ (fun ω ↦ ((incWeight d τ ω)⁻¹ : ℂ) • pInvOf fg ω) ∧
      IIπ (fun ω ↦ ((incWeight d τ ω)⁻¹ : ℂ) • (fg.2 ω ∘L pInvOf fg ω)) ∧
      IIπ (fun ω ↦ fg.1 ω ∘L pInvOf fg ω ∘L fg.2 ω) := fun fg hfg ↦
    hPQT_int_of hτ (hψ_sum fg hfg) (hθ_sum fg hfg) (hφ_sum fg hfg) (hψθ fg hfg) (hθψ fg hfg)
      (hg_fact fg hfg) (hinv fg hfg) (hfact fg hfg)
  have hsolve : ∀ fg ∈ Df ×ˢ Dg, ∀ l : ℕ,
      b_seq l - ∑' j : ℕ, tBlock d τ fg.2 (pInvOf fg) l j (a_tau j) =
        ∑' j : ℕ, pBlock d τ (pInvOf fg) l j (cSeqOf fg j) := fun fg hfg l ↦
    hsolve_of hτ (hψ_sum fg hfg) (hθ_sum fg hfg) (hφ_sum fg hfg) hb_sum hat_sum
      (hψθ fg hfg) (hθψ fg hfg) (hg_fact fg hfg) (hinv fg hfg) (hfact fg hfg) l
  have hh_tilde : ∀ᵐ ω ∂Iocπ, incFactor d τ ω • trigSeries b_seq ω - hOpt (f₀, g₀) ω =
      hTildeTau d τ (ψOf (f₀, g₀)) (θOf (f₀, g₀)) (φOf (f₀, g₀)) b_seq a_tau ω := by
    filter_upwards [ae_ne_zero_and_cexp_ne_one hτ, hg_fact (f₀, g₀) hfg₀, hfact (f₀, g₀) hfg₀,
      hinv (f₀, g₀) hfg₀] with ω ⟨hω, hexp⟩ hg0 hf0 hi0
    have hopt := (optimalSpectralChar_eq_factored_and_sub_hTilde (hψ_sum _ hfg₀) (hθ_sum _ hfg₀)
      (hφ_sum _ hfg₀) hb_sum hat_sum (hψθ _ hfg₀) (hθψ _ hfg₀) hg0 hω hexp hf0 hi0).2
    change hOpt (f₀, g₀) ω = _ at hopt; rw [hopt]; abel
  have hh0_adm : hOpt (f₀, g₀) ∈
      admissibleCharSet d τ (trigSeries b_seq) (trigSeries a_seq) (Df ×ˢ Dg) := by
    rw [mem_admissibleCharSet_prod_iff]
    exact ⟨theorem_3_1_isPastAdmissible hτ hb_sum hat_sum (hc_sum (f₀, g₀) hfg₀) rfl rfl rfl
      (hPQT (f₀, g₀) hfg₀).1 (hPQT (f₀, g₀) hfg₀).2.1 (hsolve (f₀, g₀) hfg₀),
      fun f hf g hg ↦ intervalIntegrable_mseIntegrand_factored_of_linearError hτ
        (hψ_sum (f₀, g₀) hfg₀) (hθ_sum (f₀, g₀) hfg₀) (hθψ (f₀, g₀) hfg₀) hh_tilde
        (hf_int f hf) (hg_int g hg)⟩
  have hmax : ∀ fg ∈ Df ×ˢ Dg,
      predictionMSE d τ fg.1 fg.2 (trigSeries b_seq) (trigSeries a_seq) (hOpt (f₀, g₀)) ≤
        predictionMSE d τ f₀ g₀ (trigSeries b_seq) (trigSeries a_seq) (hOpt (f₀, g₀)) := by
    rintro ⟨f, g⟩ ⟨hf, hg⟩
    rw [predictionMSE_factored_eq_linearError_add hτ (hψ_sum (f₀, g₀) hfg₀)
        (hθ_sum (f₀, g₀) hfg₀) (hθψ (f₀, g₀) hfg₀) hh_tilde (hf_int f hf) (hg_int g hg),
      predictionMSE_factored_eq_linearError_add hτ (hψ_sum (f₀, g₀) hfg₀)
        (hθ_sum (f₀, g₀) hfg₀) (hθψ (f₀, g₀) hfg₀) hh_tilde (hf_int f₀ hf₀) (hg_int g₀ hg₀)]
    exact add_le_add (hf_opt f hf) (hg_opt g hg)
  exact lemma_5_1_saddlePoint_and_minimaxRobust hτ hfg₀ ha_sum hb_sum hat_sum hc_sum rfl rfl rfl
    hspec hA (fun fg hfg ↦ (hPQT fg hfg).1) (fun fg hfg ↦ (hPQT fg hfg).2.1)
    (fun fg hfg ↦ (hPQT fg hfg).2.2) hsolve hh0_adm hmax

/-- Known-noise factored minimax-robustness bridge: for fixed canonically factored noise density
`g = Φ₀ Φ₀†`, automatically establishes integrability of the `factoredUG` noise quadratic form and
reduces minimax robustness on `Df` to maximizing `linearErrorF` for `factoredUF` at `f₀`. -/
theorem factored_known_g_minimax_helper {ι : Type*} {d τ : ℕ} (hτ : 0 < τ)
    {g : ℝ → HOp ι} {φ₀ : ℕ → HOp ι} {b_seq a_seq a_tau : ℕ → HVec ι} {Df : Set (ℝ → HOp ι)}
    {ψOf θOf : (ℝ → HOp ι) → ℕ → HOp ι} {pInvOf : (ℝ → HOp ι) → ℝ → HOp ι}
    {f₀ : ℝ → HOp ι} (hf₀ : f₀ ∈ Df) (hφ₀_sum : Summable fun m ↦ ‖φ₀ m‖)
    (ha_sum : Summable fun j ↦ ‖a_seq j‖) (hb_sum : Summable fun j ↦ ‖b_seq j‖)
    (hat_sum : Summable fun j ↦ ‖a_tau j‖)
    (hψ_sum : ∀ f ∈ Df, Summable fun k ↦ ‖ψOf f k‖)
    (hθ_sum : ∀ f ∈ Df, Summable fun k ↦ ‖θOf f k‖)
    (hψθ : ∀ f ∈ Df, ∀ n,
      ∑ r ∈ Finset.range (n + 1), ψOf f r ∘L θOf f (n - r) = if n = 0 then 1 else 0)
    (hθψ : ∀ f ∈ Df, ∀ n,
      ∑ r ∈ Finset.range (n + 1), θOf f r ∘L ψOf f (n - r) = if n = 0 then 1 else 0)
    (hspec : ∀ f ∈ Df, ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (f ω).IsPositive ∧ (g ω).IsPositive ∧
      pInvOf f ω ∘L combinedDensity d f g ω = 1 ∧ combinedDensity d f g ω ∘L pInvOf f ω = 1)
    (hg_fact : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      g ω = causalSeries φ₀ ω ∘L (causalSeries φ₀ ω).adjoint)
    (hfact : ∀ f ∈ Df, ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (incWeight d τ ω : ℂ) • combinedDensity d f g ω =
        causalSeries (θOf f) ω ∘L (causalSeries (θOf f) ω).adjoint)
    (hA : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      trigSeries a_tau ω = (1 - cexp (I * ω * τ)) ^ d • trigSeries a_seq ω)
    (hf_int : ∀ f ∈ Df, IntervalIntegrable (fun ω ↦ incWeight d τ ω * (spectralPairing (f ω)
      (factoredUF (θOf f₀) (ψOf f₀) φ₀ b_seq a_tau ω)
      (factoredUF (θOf f₀) (ψOf f₀) φ₀ b_seq a_tau ω)).re) volume (-Real.pi) Real.pi)
    (hf_opt : ∀ f ∈ Df, linearErrorF (incWeight d τ)
        (factoredUF (θOf f₀) (ψOf f₀) φ₀ b_seq a_tau) f ≤
      linearErrorF (incWeight d τ)
        (factoredUF (θOf f₀) (ψOf f₀) φ₀ b_seq a_tau) f₀) :
    let hOpt := fun f : ℝ → HOp ι ↦
      optimalSpectralChar d τ g (pInvOf f) (trigSeries b_seq) (trigSeries a_tau)
        (trigSeries (pInvAction (θOf f) (fun j ↦ b_seq j - tAction (ψOf f) φ₀ a_tau j)))
    let Δ := fun (h : ℝ → HVec ι) (f : ℝ → HOp ι) ↦
      predictionMSE d τ f g (trigSeries b_seq) (trigSeries a_seq) h
    IsSaddlePointOn (admissibleCharSet d τ (trigSeries b_seq) (trigSeries a_seq) (Df ×ˢ {g}))
        Df Δ (hOpt f₀) f₀ ∧
      IsLeastFavorable Δ hOpt Df f₀ ∧
      IsMinimaxRobust Δ
        (admissibleCharSet d τ (trigSeries b_seq) (trigSeries a_seq) (Df ×ˢ {g}))
        Df (hOpt f₀) := by
  intro hOpt Δ
  have hc_ug : Continuous (factoredUG d τ (θOf f₀) (ψOf f₀) φ₀ b_seq a_seq a_tau) := by
    rw [show factoredUG d τ (θOf f₀) (ψOf f₀) φ₀ b_seq a_seq a_tau = fun ω : ℝ ↦
        transposeOp (causalSeries (ψOf f₀) ω) ((1 - cexp (-I * ω * τ)) ^ d •
          (trigSeries (rTauCoeff (θOf f₀) b_seq) ω +
            vecSeriesMinusOne (cTauGCoeff (ψOf f₀) φ₀ a_tau) ω) -
          transposeOp (causalSeries (θOf f₀) ω) (trigSeries a_seq ω)) from
      funext fun ω ↦ by rw [factoredUG_def, factoredR0G_def, factoredR0F_def]]
    refine (continuous_transposeOp.comp (continuous_causalSeries (hψ_sum f₀ hf₀))).clm_apply ?_
    exact ((by fun_prop : Continuous fun ω : ℝ ↦ (1 - cexp (-I * ω * τ)) ^ d).smul
      ((continuous_trigSeries (summable_rTau_and_cTauOne (hθ_sum f₀ hf₀) hb_sum).1).add
        (continuous_vecSeriesMinusOne
          (summable_zAction_and_cTauGCoeff (hψ_sum f₀ hf₀) hφ₀_sum hat_sum).2.1))).sub
      ((continuous_transposeOp.comp (continuous_causalSeries (hθ_sum f₀ hf₀))).clm_apply
        (continuous_trigSeries ha_sum))
  have hg_int_g : IIπ (fun ω ↦
      (spectralPairing (g ω) (factoredUG d τ (θOf f₀) (ψOf f₀) φ₀ b_seq a_seq a_tau ω)
        (factoredUG d τ (θOf f₀) (ψOf f₀) φ₀ b_seq a_seq a_tau ω)).re) := by
    have hc_norm : Continuous fun ω ↦ ‖transposeOp (causalSeries φ₀ ω)
        (factoredUG d τ (θOf f₀) (ψOf f₀) φ₀ b_seq a_seq a_tau ω)‖ ^ 2 :=
      ((continuous_transposeOp.comp (continuous_causalSeries hφ₀_sum)).clm_apply hc_ug).norm.pow 2
    refine (hc_norm.intervalIntegrable (-Real.pi) Real.pi).congr_ae ?_
    rw [Set.uIoc_of_le pi_le]
    filter_upwards [hg_fact] with ω hgω
    rw [hgω, spectralPairing_comp_adjoint_self_re]
  obtain ⟨hsaddle, hlf, hrob⟩ := factored_minimax_helper (Dg := ({g} : Set (ℝ → HOp ι)))
    (ψOf := fun fg ↦ ψOf fg.1) (θOf := fun fg ↦ θOf fg.1) (φOf := fun _ ↦ φ₀)
    (pInvOf := fun fg ↦ pInvOf fg.1) hτ hf₀ (rfl : g ∈ ({g} : Set _)) ha_sum hb_sum hat_sum
    (fun fg hfg ↦ hψ_sum fg.1 hfg.1) (fun fg hfg ↦ hθ_sum fg.1 hfg.1) (fun _ _ ↦ hφ₀_sum)
    (fun fg hfg ↦ hψθ fg.1 hfg.1) (fun fg hfg ↦ hθψ fg.1 hfg.1)
    (fun fg hfg ↦ by rw [show fg.2 = g from hfg.2]; exact hspec fg.1 hfg.1)
    (fun fg hfg ↦ by rw [show fg.2 = g from hfg.2]; exact hg_fact)
    (fun fg hfg ↦ by rw [show fg.2 = g from hfg.2]; exact hfact fg.1 hfg.1)
    hA hf_int (fun g' hg' ↦ by rw [show g' = g from hg']; exact hg_int_g)
    hf_opt (fun g' hg' ↦ by rw [show g' = g from hg'])
  have himg : ∀ h : ℝ → HVec ι,
      (fun fg : (ℝ → HOp ι) × (ℝ → HOp ι) ↦
          predictionMSE d τ fg.1 fg.2 (trigSeries b_seq) (trigSeries a_seq) h) '' (Df ×ˢ {g}) =
        (fun f ↦ Δ h f) '' Df := fun h ↦ by
    ext y; constructor
    · rintro ⟨⟨f, g'⟩, ⟨hf, hg'⟩, rfl⟩; exact ⟨f, hf, by rw [show g' = g from hg']⟩
    · rintro ⟨f, hf, rfl⟩; exact ⟨(f, g), ⟨hf, rfl⟩, rfl⟩
  rw [isLeastFavorable_iff] at hlf
  rw [isMinimaxRobust_iff] at hrob
  refine ⟨fun h hh f hf ↦ hsaddle h hh (f, g) ⟨hf, rfl⟩, ?_, ?_⟩
  · rw [isLeastFavorable_iff]; exact ⟨hf₀, fun f hf ↦ hlf.2 (f, g) ⟨hf, rfl⟩⟩
  · rw [isMinimaxRobust_iff]
    obtain ⟨hh0, M0, hM0, hLUB⟩ := hrob
    refine ⟨hh0, M0, by rw [← himg (hOpt f₀)]; exact hM0,
      fun h hh M hM ↦ hLUB h hh M (by rw [himg h]; exact hM)⟩

end Papers.arxiv_2401_08642
