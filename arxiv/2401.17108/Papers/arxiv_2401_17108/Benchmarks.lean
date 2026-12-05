module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yinchao Yang, Mohammad Shikh-Bahaei,
Zhaohui Yang, Chongwen Huang, Wei Xu, Zhaoyang Zhang, "Joint Semantic Communication and Target
Sensing for 6G Communication System", arXiv:2401.17108 (v1), https://arxiv.org/abs/2401.17108.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2401_17108.AlternatingOptimization

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# ISSC Benchmarks, Capability Ordering, Non-Vacuity, and Step 3 Erratum Counterexamples

Formalization of Section IV ("Numerical results") of `arXiv:2401.17108v1`, intended-domain
non-vacuity witnesses for both the joint ISSC problem and the ULA sensing-only
problem, and concrete intended-domain counterexamples to the convexity and
strong-duality claim for Step 3 (`\label{eq39}`, `ISAC.tex:410`, recorded in
`README.md#formalization-notes`):

1. **Section IV Benchmark 1 (No Semantic Extraction, $\rho_k = 1, \forall k$) and Secrecy Rate
   Amplification**: `noExtractionProfile`, `worstCaseSSR_scaling`,
   `worstCaseSSR_gt_noExtraction_of_lt_one`, and `worstCaseSSR_pos_iff_sup'_eavesdropperSNR_lt`.
2. **Section IV User Semantic Capability Ordering (Fig. 2 Discussion)**:
   `extractionFeasibleSet`, `extractionFeasibleSet_subset_of_lowerBound_le`,
   `semanticRate_at_lowerBound_lt_of_lowerBound_gt`, and
   `worstCaseSSR_at_lowerBound_lt_of_lowerBound_gt`.
3. **Section IV Parameters & Intended-Domain Verification**: $N = 18, K = 2, L = 3, \varsigma = 1,
   \xi = 5, F = 10$, half-wavelength ULA verification (`sim_ula_trace_and_posSemidef`), concrete
   ULA sensing-only feasibility witness (`exists_sensingOnly_ula_configuration`), and full joint
   satisfiability witness (`exists_intendedDomain_issc_configuration`).
4. **Source Erratum Counterexamples (`\label{eq39}`, `ISAC.tex:410`)**:
   - `erratum_step3_not_convex_intendedDomain`: explicit $N = 18, K = 2, L = 3, F = 10,
     \varsigma = 1$ rank-one Hermitian PSD configuration with positive secrecy rate where
     `step3ExtractionObjective` fails `ConcaveOn` on `IsStep3ExtractionFeasible`.
   - `erratum_step3_strict_duality_gap_intendedDomain`: explicit $N = 18, K = 2, L = 3, F = 10,
     \varsigma = 1$ configuration where every Step 3 feasible profile satisfies
     $\mathrm{obj}(\rho) \leq 2 + \sqrt{2}$, yet for every nonnegative Lagrange multiplier
     $\mu \geq 0$ on the computation-power constraint, the dual Lagrangian supremum is at least
     $7/2 > 2 + \sqrt{2}$.

## Main declarations

- `Papers.arxiv_2401_17108.noExtractionProfile`,
  `Papers.arxiv_2401_17108.semanticCompPower_noExtractionProfile`,
  `Papers.arxiv_2401_17108.worstCaseSSR_scaling`,
  `Papers.arxiv_2401_17108.worstCaseSSR_gt_noExtraction_of_lt_one`,
  `Papers.arxiv_2401_17108.worstCaseSSR_pos_iff_sup'_eavesdropperSNR_lt`.
- `Papers.arxiv_2401_17108.extractionFeasibleSet`,
  `Papers.arxiv_2401_17108.extractionFeasibleSet_subset_of_lowerBound_le`,
  `Papers.arxiv_2401_17108.semanticRate_at_lowerBound_lt_of_lowerBound_gt`,
  `Papers.arxiv_2401_17108.worstCaseSSR_at_lowerBound_lt_of_lowerBound_gt`.
- `Papers.arxiv_2401_17108.simNumAntennas`, `Papers.arxiv_2401_17108.simNumUsers`,
  `Papers.arxiv_2401_17108.simNumTargets`, `Papers.arxiv_2401_17108.simQoSThreshold`,
  `Papers.arxiv_2401_17108.simMismatchThreshold`, `Papers.arxiv_2401_17108.simCompCoeff`,
  `Papers.arxiv_2401_17108.sim_ula_trace_and_posSemidef`,
  `Papers.arxiv_2401_17108.exists_sensingOnly_ula_configuration`,
  `Papers.arxiv_2401_17108.exists_intendedDomain_issc_configuration`.
- `Papers.arxiv_2401_17108.erratum_step3_not_convex_intendedDomain`,
  `Papers.arxiv_2401_17108.erratum_step3_strict_duality_gap_intendedDomain`.

## Source correspondence

- Section IV Benchmark 1 & Fig. 2 secrecy comparison: `noExtractionProfile`,
  `semanticCompPower_noExtractionProfile`, `semanticRate_eq_inv_mul_semanticRate_one`,
  `worstCaseSSR_scaling`, `worstCaseSSR_gt_noExtraction_of_lt_one`,
  `worstCaseSSR_pos_iff_sup'_eavesdropperSNR_lt`.
- Section IV Fig. 2 user capability ordering: `extractionFeasibleSet`,
  `extractionFeasibleSet_subset_of_lowerBound_le`,
  `semanticRate_at_lowerBound_lt_of_lowerBound_gt`,
  `worstCaseSSR_at_lowerBound_lt_of_lowerBound_gt`.
- Section IV system constants & intended-domain non-vacuity:
  `simNumAntennas`, `simNumUsers`, `simNumTargets`, `simQoSThreshold`, `simMismatchThreshold`,
  `simCompCoeff`, `sim_ula_trace_and_posSemidef`, `exists_sensingOnly_ula_configuration`,
  `exists_intendedDomain_issc_configuration`.
- Section III-B Step 3 (`\label{eq39}`, `ISAC.tex:410`) counterexamples
  (`README.md#formalization-notes`):
  `erratum_step3_not_convex_intendedDomain`, `erratum_step3_strict_duality_gap_intendedDomain`.
-/

@[expose] public section

open scoped ComplexConjugate ComplexOrder Matrix

namespace Papers.arxiv_2401_17108

/-! ### Section IV: Benchmark 1 (No Semantic Extraction) and Secrecy Rate Amplification -/

section BenchmarkNoExtraction

/-- Benchmark 1 extraction-ratio profile $\rho_k = 1$ for all $k \in \{1, \dots, K\}$,
corresponding to conventional transmission without semantic extraction (Section IV). -/
def noExtractionProfile (K : ℕ) : Fin K → ℝ := fun _ ↦ 1
lemma noExtractionProfile_def (K : ℕ) : noExtractionProfile K = fun _ ↦ 1 := rfl
@[simp, grind =] lemma noExtractionProfile_apply (K : ℕ) (k : Fin K) :
    noExtractionProfile K k = 1 := rfl

/-- Under Benchmark 1 (`noExtractionProfile`), the semantic extraction computation power
$P_{\mathrm{comp}} = \sum_{k=1}^K F \ln(1/\rho_k)$ vanishes identically. -/
@[simp, grind =] theorem semanticCompPower_noExtractionProfile (K : ℕ) (F : ℝ) :
    semanticCompPower F (noExtractionProfile K) = 0 :=
  semanticCompPower_ones F

/-- The semantic transmission rate $S_k(\rho_k, \gamma_k)$ factors as $(1/\rho_k)$ times the
conventional non-semantic rate $S_k(1, \gamma_k) = \log_2(1 + \gamma_k)$. -/
theorem semanticRate_eq_inv_mul_semanticRate_one (ρ_k γ_k : ℝ) :
    semanticRate ρ_k γ_k = (1 / ρ_k) * semanticRate 1 γ_k := by
  simp [semanticRate_def]

/-- **Worst-Case Semantic Secrecy Rate Scaling**:
For any positive semantic extraction ratio $\rho_k > 0$, the worst-case semantic secrecy rate
scales by $1/\rho_k$ relative to the non-semantic Benchmark 1 ($\rho_k = 1$). -/
theorem worstCaseSSR_scaling {L : ℕ} [NeZero L] {ρ_k : ℝ} (hρ : 0 < ρ_k)
    (γ_k : ℝ) (Γ_k : Fin L → ℝ) :
    worstCaseSSR (semanticRate ρ_k γ_k)
        (fun l ↦ eavesdropperSemanticRate ρ_k (Γ_k l)) =
      (1 / ρ_k) * worstCaseSSR (semanticRate 1 γ_k)
        (fun l ↦ eavesdropperSemanticRate 1 (Γ_k l)) := by
  have hc : 0 ≤ 1 / ρ_k := one_div_nonneg.mpr hρ.le
  have hterm (l : Fin L) :
      max 0 (semanticRate ρ_k γ_k - eavesdropperSemanticRate ρ_k (Γ_k l)) =
        (1 / ρ_k) * max 0 (semanticRate 1 γ_k - eavesdropperSemanticRate 1 (Γ_k l)) := by
    rw [eavesdropperSemanticRate_def, eavesdropperSemanticRate_def,
      semanticRate_eq_inv_mul_semanticRate_one ρ_k γ_k,
      semanticRate_eq_inv_mul_semanticRate_one ρ_k (Γ_k l),
      ← mul_sub, mul_max_of_nonneg _ _ hc, mul_zero]
  simp_rw [worstCaseSSR_def, hterm]
  apply le_antisymm
  · obtain ⟨l₀, hl₀, hinf⟩ :=
      Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun l ↦ max 0 (semanticRate 1 γ_k - eavesdropperSemanticRate 1 (Γ_k l)))
    rw [hinf]
    exact Finset.inf'_le
      (fun l ↦ (1 / ρ_k) * max 0 (semanticRate 1 γ_k - eavesdropperSemanticRate 1 (Γ_k l))) hl₀
  · rw [Finset.le_inf'_iff]
    intro l hl
    exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ hl) hc

/-- **Semantic Secrecy Rate Amplification over Benchmark 1 (Section IV, Fig. 2)**:
Whenever semantic compression is active ($0 < \rho_k < 1$) and the physical channel supports a
strictly positive non-semantic worst-case secrecy rate, semantic extraction strictly amplifies the
worst-case semantic secrecy rate over Benchmark 1 ($\rho_k = 1$). -/
theorem worstCaseSSR_gt_noExtraction_of_lt_one {L : ℕ} [NeZero L] {ρ_k : ℝ}
    (hρ_pos : 0 < ρ_k) (hρ_lt : ρ_k < 1) (γ_k : ℝ) (Γ_k : Fin L → ℝ)
    (hsec : 0 < worstCaseSSR (semanticRate 1 γ_k)
      (fun l ↦ eavesdropperSemanticRate 1 (Γ_k l))) :
    worstCaseSSR (semanticRate 1 γ_k) (fun l ↦ eavesdropperSemanticRate 1 (Γ_k l)) <
      worstCaseSSR (semanticRate ρ_k γ_k) (fun l ↦ eavesdropperSemanticRate ρ_k (Γ_k l)) := by
  rw [worstCaseSSR_scaling hρ_pos γ_k Γ_k]
  exact lt_mul_of_one_lt_left hsec (one_lt_one_div hρ_pos hρ_lt)

/-- For any $\rho_k > 0$ and nonnegative SNRs $\gamma_k \geq 0$, $\Gamma_{l|k} \geq 0$, the
worst-case semantic secrecy rate of user $k$ is strictly positive if and only if user $k$'s SINR
strictly exceeds the maximum eavesdropper SNR $\max_{l \in \mathcal{L}} \Gamma_{l|k}$. -/
theorem worstCaseSSR_pos_iff_sup'_eavesdropperSNR_lt {L : ℕ} [NeZero L]
    {ρ_k γ_k : ℝ} {Γ_k : Fin L → ℝ}
    (hρ : 0 < ρ_k) (hγ : 0 ≤ γ_k) (hΓ : ∀ l, 0 ≤ Γ_k l) :
    0 < worstCaseSSR (semanticRate ρ_k γ_k)
        (fun l ↦ eavesdropperSemanticRate ρ_k (Γ_k l)) ↔
      Finset.univ.sup' Finset.univ_nonempty Γ_k < γ_k := by
  rw [worstCaseSSR_def, Finset.lt_inf'_iff, Finset.sup'_lt_iff]
  refine ⟨fun h l hl ↦ ?_, fun h l hl ↦ ?_⟩
  · have hl' := h l hl
    simp only [lt_max_iff, lt_self_iff_false, false_or, sub_pos,
      eavesdropperSemanticRate_def, semanticRate_def] at hl'
    have hlog : Real.logb 2 (1 + Γ_k l) < Real.logb 2 (1 + γ_k) :=
      (mul_lt_mul_iff_right₀ (one_div_pos.mpr hρ)).mp hl'
    have h1 : 1 + Γ_k l < 1 + γ_k :=
      (Real.logb_lt_logb_iff (by norm_num) (by linarith [hΓ l]) (by linarith)).mp hlog
    linarith
  · have hl' := h l hl
    simp only [lt_max_iff, lt_self_iff_false, false_or, sub_pos,
      eavesdropperSemanticRate_def, semanticRate_def]
    refine mul_lt_mul_of_pos_left ?_ (one_div_pos.mpr hρ)
    exact (Real.logb_lt_logb_iff (by norm_num) (by linarith [hΓ l]) (by linarith)).mpr
      (by linarith)

end BenchmarkNoExtraction

/-! ### Section IV: User Semantic Capability Ordering (Fig. 2 Discussion) -/

section UserCapabilityOrdering

/-- Feasible semantic extraction-ratio interval
$[(1 - \ln Q + \sum_{g=1}^G w_{g,k} \ln p_{g,k})^{-1}, 1]$ in constraint `\label{eq26b}`. -/
noncomputable def extractionFeasibleSet {G : ℕ} (Q : ℝ) (w_k p_k : Fin G → ℝ) : Set ℝ :=
  Set.Icc (extractionRatioLowerBound Q w_k p_k) 1
lemma extractionFeasibleSet_def {G : ℕ} (Q : ℝ) (w_k p_k : Fin G → ℝ) :
    extractionFeasibleSet Q w_k p_k = Set.Icc (extractionRatioLowerBound Q w_k p_k) 1 := rfl
@[simp, grind =] lemma mem_extractionFeasibleSet_iff {G : ℕ} (Q : ℝ) (w_k p_k : Fin G → ℝ)
    (ρ_k : ℝ) :
    ρ_k ∈ extractionFeasibleSet Q w_k p_k ↔
      extractionRatioLowerBound Q w_k p_k ≤ ρ_k ∧ ρ_k ≤ 1 := .rfl

/-- If user $2$ has a smaller extraction-ratio lower bound than user $1$, then user $1$'s feasible
extraction-ratio set is contained in user $2$'s feasible extraction-ratio set. -/
theorem extractionFeasibleSet_subset_of_lowerBound_le {G : ℕ} {Q : ℝ}
    {w₁ p₁ w₂ p₂ : Fin G → ℝ}
    (h : extractionRatioLowerBound Q w₂ p₂ ≤ extractionRatioLowerBound Q w₁ p₁) :
    extractionFeasibleSet Q w₁ p₁ ⊆ extractionFeasibleSet Q w₂ p₂ :=
  Set.Icc_subset_Icc_left h

/-- **User Capability Semantic Rate Ordering (Section IV)**:
At any positive SINR $\gamma > 0$, a user with a strictly higher extraction-ratio lower bound
achieves a strictly lower maximum semantic transmission rate at its lower bound. -/
theorem semanticRate_at_lowerBound_lt_of_lowerBound_gt {G : ℕ} {Q γ : ℝ}
    {w₁ p₁ w₂ p₂ : Fin G → ℝ}
    (h₂_pos : 0 < extractionRatioLowerBound Q w₂ p₂)
    (h_lt : extractionRatioLowerBound Q w₂ p₂ < extractionRatioLowerBound Q w₁ p₁)
    (hγ : 0 < γ) :
    semanticRate (extractionRatioLowerBound Q w₁ p₁) γ <
      semanticRate (extractionRatioLowerBound Q w₂ p₂) γ := by
  rw [semanticRate_def, semanticRate_def]
  exact mul_lt_mul_of_pos_right (one_div_lt_one_div_of_lt h₂_pos h_lt)
    (Real.logb_pos (by norm_num) (by linarith))

/-- **User Capability Worst-Case SSR Ordering (Section IV, Fig. 2 Discussion)**:
When user $1$ has a strictly higher extraction-ratio lower bound than user $2$
($0 < \underline{\rho}_2 < \underline{\rho}_1$) under identical positive physical-layer secrecy,
user $1$ achieves a strictly lower worst-case semantic secrecy rate at its lower bound than
user $2$. -/
theorem worstCaseSSR_at_lowerBound_lt_of_lowerBound_gt {L G : ℕ} [NeZero L]
    {Q γ : ℝ} {Γ : Fin L → ℝ} {w₁ p₁ w₂ p₂ : Fin G → ℝ}
    (h₂_pos : 0 < extractionRatioLowerBound Q w₂ p₂)
    (h_lt : extractionRatioLowerBound Q w₂ p₂ < extractionRatioLowerBound Q w₁ p₁)
    (hsec : 0 < worstCaseSSR (semanticRate 1 γ)
      (fun l ↦ eavesdropperSemanticRate 1 (Γ l))) :
    worstCaseSSR (semanticRate (extractionRatioLowerBound Q w₁ p₁) γ)
        (fun l ↦ eavesdropperSemanticRate (extractionRatioLowerBound Q w₁ p₁) (Γ l)) <
      worstCaseSSR (semanticRate (extractionRatioLowerBound Q w₂ p₂) γ)
        (fun l ↦ eavesdropperSemanticRate (extractionRatioLowerBound Q w₂ p₂) (Γ l)) := by
  have h₁_pos : 0 < extractionRatioLowerBound Q w₁ p₁ := h₂_pos.trans h_lt
  rw [worstCaseSSR_scaling h₁_pos γ Γ, worstCaseSSR_scaling h₂_pos γ Γ]
  exact mul_lt_mul_of_pos_right (one_div_lt_one_div_of_lt h₂_pos h_lt) hsec

end UserCapabilityOrdering

/-! ### Section IV: Concrete Multi-Antenna Parameters and Non-Vacuity Witnesses -/

section IntendedDomainVerification

/-- Number of BS transmit antennas $N = 18$ in Section IV. -/
def simNumAntennas : ℕ := 18
lemma simNumAntennas_def : simNumAntennas = 18 := rfl

/-- The Section IV transmit antenna count $N = 18$ is nonzero. -/
instance instNeZeroSimNumAntennas : NeZero simNumAntennas := ⟨by decide⟩

/-- Number of downlink cellular users $K = 2$ in Section IV. -/
def simNumUsers : ℕ := 2
lemma simNumUsers_def : simNumUsers = 2 := rfl

/-- The Section IV cellular user count $K = 2$ is nonzero. -/
instance instNeZeroSimNumUsers : NeZero simNumUsers := ⟨by decide⟩

/-- Number of sensing targets / potential eavesdroppers $L = 3$ in Section IV. -/
def simNumTargets : ℕ := 3
lemma simNumTargets_def : simNumTargets = 3 := rfl

/-- The Section IV sensing target count $L = 3$ is nonzero. -/
instance instNeZeroSimNumTargets : NeZero simNumTargets := ⟨by decide⟩

/-- Minimum semantic QoS rate threshold $\varsigma = 1$ in Section IV. -/
def simQoSThreshold : ℝ := 1
lemma simQoSThreshold_def : simQoSThreshold = 1 := rfl

/-- Maximum squared Frobenius beampattern mismatch threshold $\xi = 5$ in Section IV. -/
def simMismatchThreshold : ℝ := 5
lemma simMismatchThreshold_def : simMismatchThreshold = 5 := rfl

/-- Semantic computation power conversion coefficient $F = 10$ in `\label{eq18}` and Section IV. -/
def simCompCoeff : ℝ := 10
lemma simCompCoeff_def : simCompCoeff = 10 := rfl

/-- For the Section IV $N = 18$-antenna ULA with half-wavelength inter-element spacing
($d = 1, \lambda = 2$), the steering vector inner product $\mathbf{a}^H(\theta)\mathbf{a}(\theta)$
equals $18$, and the steering outer matrix $\mathbf{a}(\theta)\mathbf{a}^H(\theta)$ is Hermitian
positive semidefinite with trace $18$. -/
theorem sim_ula_trace_and_posSemidef (θ : ℝ) :
    star (ulaSteeringVec simNumAntennas 1 2 θ) ⬝ᵥ ulaSteeringVec simNumAntennas 1 2 θ = 18 ∧
    (ulaOuterMatrix simNumAntennas 1 2 θ).IsHermitian ∧
    (ulaOuterMatrix simNumAntennas 1 2 θ).PosSemidef ∧
    (ulaOuterMatrix simNumAntennas 1 2 θ).trace = 18 :=
  ⟨star_dotProduct_ulaSteeringVec_self 18 1 2 θ,
   isHermitian_ulaOuterMatrix 18 1 2 θ,
   posSemidef_ulaOuterMatrix 18 1 2 θ,
   trace_ulaOuterMatrix 18 1 2 θ⟩

private lemma ula_inner_eq_zero_of_sin_sub_eq_div_nine {θ₁ θ₂ : ℝ} {m : ℤ}
    (hm_ne : m ≠ 0) (hm_lt : |m| < 9)
    (hsin : Real.sin θ₁ - Real.sin θ₂ = (m : ℝ) / 9) :
    star (ulaSteeringVec 18 1 2 θ₁) ⬝ᵥ ulaSteeringVec 18 1 2 θ₂ = 0 := by
  let ω : ℂ := Complex.exp (((Real.pi * ((m : ℝ) / 9) : ℝ) : ℂ) * Complex.I)
  have hterm (n : Fin 18) :
      star (ulaSteeringVec 18 1 2 θ₁) n * ulaSteeringVec 18 1 2 θ₂ n = ω ^ (n : ℕ) := by
    rw [star_ulaSteeringVec_apply, ulaSteeringVec_apply, ← Complex.exp_add, ← Complex.exp_nat_mul]
    congr 1
    have hreal :
        (2 * Real.pi * (n : ℝ) * (1 / 2) * Real.sin θ₁ : ℝ) +
          -(2 * Real.pi * (n : ℝ) * (1 / 2) * Real.sin θ₂ : ℝ) =
        (n : ℝ) * (Real.pi * ((m : ℝ) / 9)) := by
      have h1 : Real.sin θ₁ - Real.sin θ₂ = (m : ℝ) / 9 := hsin
      linarith [show Real.pi * (n : ℝ) * (Real.sin θ₁ - Real.sin θ₂) =
        Real.pi * (n : ℝ) * ((m : ℝ) / 9) by rw [h1]]
    calc
      ((2 * Real.pi * (n : ℝ) * (1 / 2) * Real.sin θ₁ : ℝ) : ℂ) * Complex.I +
          -((2 * Real.pi * (n : ℝ) * (1 / 2) * Real.sin θ₂ : ℝ) : ℂ) * Complex.I
        = ((2 * Real.pi * (n : ℝ) * (1 / 2) * Real.sin θ₁ +
            -(2 * Real.pi * (n : ℝ) * (1 / 2) * Real.sin θ₂) : ℝ) : ℂ) * Complex.I := by
          rw [Complex.ofReal_add, Complex.ofReal_neg]; ring
      _ = (((n : ℝ) * (Real.pi * ((m : ℝ) / 9)) : ℝ) : ℂ) * Complex.I := by rw [hreal]
      _ = (n : ℕ) * (((Real.pi * ((m : ℝ) / 9) : ℝ) : ℂ) * Complex.I) := by
          rw [Complex.ofReal_mul, Complex.ofReal_natCast]; ring
  have hsum :
      star (ulaSteeringVec 18 1 2 θ₁) ⬝ᵥ ulaSteeringVec 18 1 2 θ₂ =
        ∑ n ∈ Finset.range 18, ω ^ n := by
    simp only [dotProduct, hterm]
    exact Fin.sum_univ_eq_sum_range (fun n ↦ ω ^ n) 18
  have hω18 : ω ^ 18 = 1 := by
    rw [show ω ^ 18 = Complex.exp ((18 : ℕ) * (((Real.pi * ((m : ℝ) / 9) : ℝ) : ℂ) * Complex.I))
      from (Complex.exp_nat_mul _ 18).symm]
    have harg :
        (18 : ℕ) * (((Real.pi * ((m : ℝ) / 9) : ℝ) : ℂ) * Complex.I) =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [harg]
    exact Complex.exp_int_mul_two_pi_mul_I m
  have hω_ne : ω ≠ 1 := by
    intro h
    rw [Complex.exp_eq_one_iff] at h
    rcases h with ⟨k, hk⟩
    have hre : Real.pi * ((m : ℝ) / 9) = (k : ℝ) * (2 * Real.pi) := by
      have hmul : (((Real.pi * ((m : ℝ) / 9) : ℝ) : ℂ) * Complex.I) =
          ((((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using hk
      have h1 : ((Real.pi * ((m : ℝ) / 9) : ℝ) : ℂ) = (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) :=
        mul_right_cancel₀ Complex.I_ne_zero hmul
      exact Complex.ofReal_injective h1
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    have hm_eq : (m : ℝ) = (k : ℝ) * 18 := by
      have : (m : ℝ) / 9 = (k : ℝ) * 2 := mul_left_cancel₀ hpi.ne' (by linarith)
      linarith
    have hm_int : m = k * 18 := by exact_mod_cast hm_eq
    have hlt : |k * 18| < 9 := by rwa [← hm_int]
    rw [abs_lt] at hlt
    have hk0 : k = 0 := by omega
    exact hm_ne (by omega)
  rw [hsum, geom_sum_eq hω_ne, hω18, sub_self, zero_div]

/-- **Intended-Domain Non-Vacuity of the ULA Sensing-Only Problem**:
On the Section IV $N = 18$-antenna half-wavelength ULA ($d = 1, \lambda = 2$) with $L = 3$
distinct target angles in $[-\pi/2, \pi/2]$ and a sidelobe angle in $[-\pi/2, \pi/2]$, there
exist a strictly positive mainlobe-to-sidelobe margin $t > 0$ and a nonzero Hermitian positive
semidefinite covariance matrix $\mathbf{R}_d$ satisfying `IsSensingOnlyFeasible`,
including exact zero cross-correlation between distinct target steering vectors. -/
theorem exists_sensingOnly_ula_configuration :
    ∃ (θ_target : Fin simNumTargets → ℝ) (Ω_sidelobe : Set ℝ) (P_t t : ℝ)
      (R_d : Matrix (Fin simNumAntennas) (Fin simNumAntennas) ℂ),
      (∀ l, |θ_target l| ≤ Real.pi / 2) ∧
      Function.Injective θ_target ∧
      (∃ θ_m ∈ Ω_sidelobe, |θ_m| ≤ Real.pi / 2) ∧
      0 < P_t ∧ 0 < t ∧ R_d ≠ 0 ∧
      IsSensingOnlyFeasible 1 2 θ_target Ω_sidelobe P_t t R_d := by
  dsimp only [simNumTargets, simNumAntennas]
  let θ_target : Fin 3 → ℝ :=
    ![Real.arcsin (-2 / 9), 0, Real.arcsin (2 / 9)]
  let θ_side : ℝ := Real.arcsin (1 / 9)
  let Ω_sidelobe : Set ℝ := {θ_side}
  let R_d : Matrix (Fin 18) (Fin 18) ℂ :=
    (1 / 18 : ℝ) • ∑ l : Fin 3, ulaOuterMatrix 18 1 2 (θ_target l)
  have hsin_target (l : Fin 3) :
      Real.sin (θ_target l) =
        match l with
        | ⟨0, _⟩ => (-2 : ℝ) / 9
        | ⟨1, _⟩ => 0
        | ⟨2, _⟩ => 2 / 9 := by
    fin_cases l
    · simp [θ_target, Real.sin_arcsin (by norm_num : (-1 : ℝ) ≤ -2 / 9) (by norm_num)]
    · simp [θ_target]
    · simp [θ_target, Real.sin_arcsin (by norm_num : (-1 : ℝ) ≤ 2 / 9) (by norm_num)]
  have hsin_side : Real.sin θ_side = 1 / 9 :=
    Real.sin_arcsin (by norm_num) (by norm_num)
  have horth_tt : ∀ l l' : Fin 3, l ≠ l' →
      star (ulaSteeringVec 18 1 2 (θ_target l)) ⬝ᵥ ulaSteeringVec 18 1 2 (θ_target l') = 0 := by
    intro l l' hne
    fin_cases l <;> fin_cases l'
    · exact absurd rfl hne
    · exact ula_inner_eq_zero_of_sin_sub_eq_div_nine (m := -2) (by decide) (by decide)
        (by rw [hsin_target ⟨0, by decide⟩, hsin_target ⟨1, by decide⟩]; norm_num)
    · exact ula_inner_eq_zero_of_sin_sub_eq_div_nine (m := -4) (by decide) (by decide)
        (by rw [hsin_target ⟨0, by decide⟩, hsin_target ⟨2, by decide⟩]; norm_num)
    · exact ula_inner_eq_zero_of_sin_sub_eq_div_nine (m := 2) (by decide) (by decide)
        (by rw [hsin_target ⟨1, by decide⟩, hsin_target ⟨0, by decide⟩]; norm_num)
    · exact absurd rfl hne
    · exact ula_inner_eq_zero_of_sin_sub_eq_div_nine (m := -2) (by decide) (by decide)
        (by rw [hsin_target ⟨1, by decide⟩, hsin_target ⟨2, by decide⟩]; norm_num)
    · exact ula_inner_eq_zero_of_sin_sub_eq_div_nine (m := 4) (by decide) (by decide)
        (by rw [hsin_target ⟨2, by decide⟩, hsin_target ⟨0, by decide⟩]; norm_num)
    · exact ula_inner_eq_zero_of_sin_sub_eq_div_nine (m := 2) (by decide) (by decide)
        (by rw [hsin_target ⟨2, by decide⟩, hsin_target ⟨1, by decide⟩]; norm_num)
    · exact absurd rfl hne
  have horth_st (l : Fin 3) :
      star (ulaSteeringVec 18 1 2 θ_side) ⬝ᵥ ulaSteeringVec 18 1 2 (θ_target l) = 0 := by
    fin_cases l
    · exact ula_inner_eq_zero_of_sin_sub_eq_div_nine (m := 3) (by decide) (by decide)
        (by rw [hsin_side, hsin_target ⟨0, by decide⟩]; norm_num)
    · exact ula_inner_eq_zero_of_sin_sub_eq_div_nine (m := 1) (by decide) (by decide)
        (by rw [hsin_side, hsin_target ⟨1, by decide⟩]; norm_num)
    · exact ula_inner_eq_zero_of_sin_sub_eq_div_nine (m := -1) (by decide) (by decide)
        (by rw [hsin_side, hsin_target ⟨2, by decide⟩]; norm_num)
  have hquad_outer (ϕ₁ ϕ₂ ϕ₃ : ℝ) :
      star (ulaSteeringVec 18 1 2 ϕ₁) ⬝ᵥ
        (ulaOuterMatrix 18 1 2 ϕ₂).mulVec (ulaSteeringVec 18 1 2 ϕ₃) =
      (star (ulaSteeringVec 18 1 2 ϕ₁) ⬝ᵥ ulaSteeringVec 18 1 2 ϕ₂) *
        (star (ulaSteeringVec 18 1 2 ϕ₂) ⬝ᵥ ulaSteeringVec 18 1 2 ϕ₃) := by
    simp only [dotProduct, Matrix.mulVec, ulaOuterMatrix_apply]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [Pi.star_apply]; ring
  have hRd_quad (ϕ₁ ϕ₃ : ℝ) :
      star (ulaSteeringVec 18 1 2 ϕ₁) ⬝ᵥ R_d.mulVec (ulaSteeringVec 18 1 2 ϕ₃) =
        ((1 / 18 : ℝ) : ℂ) * ∑ r : Fin 3,
          (star (ulaSteeringVec 18 1 2 ϕ₁) ⬝ᵥ ulaSteeringVec 18 1 2 (θ_target r)) *
            (star (ulaSteeringVec 18 1 2 (θ_target r)) ⬝ᵥ ulaSteeringVec 18 1 2 ϕ₃) := by
    have hmul :
        R_d.mulVec (ulaSteeringVec 18 1 2 ϕ₃) =
          (1 / 18 : ℝ) • ∑ r : Fin 3,
            (ulaOuterMatrix 18 1 2 (θ_target r)).mulVec (ulaSteeringVec 18 1 2 ϕ₃) := by
      ext i
      simp only [R_d, Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.sum_apply,
        Pi.smul_apply, Finset.sum_apply, Complex.real_smul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hmul, dotProduct_smul, Complex.real_smul]
    congr 1
    calc
      star (ulaSteeringVec 18 1 2 ϕ₁) ⬝ᵥ
          ∑ r : Fin 3, (ulaOuterMatrix 18 1 2 (θ_target r)).mulVec (ulaSteeringVec 18 1 2 ϕ₃)
        = ∑ i : Fin 18, ∑ r : Fin 3,
            star (ulaSteeringVec 18 1 2 ϕ₁) i *
              (ulaOuterMatrix 18 1 2 (θ_target r)).mulVec (ulaSteeringVec 18 1 2 ϕ₃) i := by
          simp only [dotProduct, Finset.sum_apply, Finset.mul_sum]
      _ = ∑ r : Fin 3,
            star (ulaSteeringVec 18 1 2 ϕ₁) ⬝ᵥ
              (ulaOuterMatrix 18 1 2 (θ_target r)).mulVec (ulaSteeringVec 18 1 2 ϕ₃) := by
          rw [Finset.sum_comm]; rfl
      _ = ∑ r : Fin 3,
            (star (ulaSteeringVec 18 1 2 ϕ₁) ⬝ᵥ ulaSteeringVec 18 1 2 (θ_target r)) *
              (star (ulaSteeringVec 18 1 2 (θ_target r)) ⬝ᵥ ulaSteeringVec 18 1 2 ϕ₃) :=
          Finset.sum_congr rfl fun r _ ↦ hquad_outer ϕ₁ (θ_target r) ϕ₃
  have hRd_psd : R_d.PosSemidef :=
    (Matrix.posSemidef_sum Finset.univ fun l _ ↦
      posSemidef_ulaOuterMatrix 18 1 2 (θ_target l)).smul (by norm_num)
  have hRd_trace : R_d.trace.re = 3 := by
    simp only [R_d, Matrix.trace_smul, Matrix.trace_sum, trace_ulaOuterMatrix, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Complex.real_smul, Complex.re_ofReal_mul]
    norm_num
  have hRd_ne : R_d ≠ 0 := by
    intro h0
    have : R_d.trace.re = 0 := by rw [h0]; simp
    linarith
  refine ⟨θ_target, Ω_sidelobe, 10, 18, R_d, ?_, ?_, ⟨θ_side, rfl, ?_⟩, by norm_num, by norm_num,
    hRd_ne, ?_, ?_, ?_, hRd_psd, hRd_psd.isHermitian⟩
  · intro l
    fin_cases l
    · exact abs_le.mpr ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
    · change |(0 : ℝ)| ≤ Real.pi / 2; rw [abs_zero]; positivity
    · exact abs_le.mpr ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
  · intro l₁ l₂ h
    have hsin_eq : Real.sin (θ_target l₁) = Real.sin (θ_target l₂) := congrArg Real.sin h
    fin_cases l₁ <;> fin_cases l₂
    · rfl
    · rw [hsin_target ⟨0, by decide⟩, hsin_target ⟨1, by decide⟩] at hsin_eq; norm_num at hsin_eq
    · rw [hsin_target ⟨0, by decide⟩, hsin_target ⟨2, by decide⟩] at hsin_eq; norm_num at hsin_eq
    · rw [hsin_target ⟨1, by decide⟩, hsin_target ⟨0, by decide⟩] at hsin_eq; norm_num at hsin_eq
    · rfl
    · rw [hsin_target ⟨1, by decide⟩, hsin_target ⟨2, by decide⟩] at hsin_eq; norm_num at hsin_eq
    · rw [hsin_target ⟨2, by decide⟩, hsin_target ⟨0, by decide⟩] at hsin_eq; norm_num at hsin_eq
    · rw [hsin_target ⟨2, by decide⟩, hsin_target ⟨1, by decide⟩] at hsin_eq; norm_num at hsin_eq
    · rfl
  · exact abs_le.mpr ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
  · intro l θ_m hθ_m
    have hθeq : θ_m = θ_side := hθ_m
    subst hθeq
    have hmain : transmitBeampattern 1 2 R_d (θ_target l) = 18 := by
      rw [transmitBeampattern_def, hRd_quad, Finset.sum_eq_single l]
      · simp [star_dotProduct_ulaSteeringVec_self]
      · intro r _ hrl
        rw [horth_tt l r hrl.symm, zero_mul]
      · intro hl; exact absurd (Finset.mem_univ l) hl
    have hside : transmitBeampattern 1 2 R_d θ_side = 0 := by
      rw [transmitBeampattern_def, hRd_quad]
      have h0 : ∑ r : Fin 3,
          (star (ulaSteeringVec 18 1 2 θ_side) ⬝ᵥ ulaSteeringVec 18 1 2 (θ_target r)) *
            (star (ulaSteeringVec 18 1 2 (θ_target r)) ⬝ᵥ ulaSteeringVec 18 1 2 θ_side) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by rw [horth_st r, zero_mul]
      rw [h0, mul_zero, Complex.zero_re]
    linarith
  · intro l l' hne
    rw [hRd_quad]
    have h0 : ∑ r : Fin 3,
        (star (ulaSteeringVec 18 1 2 (θ_target l)) ⬝ᵥ ulaSteeringVec 18 1 2 (θ_target r)) *
          (star (ulaSteeringVec 18 1 2 (θ_target r)) ⬝ᵥ
            ulaSteeringVec 18 1 2 (θ_target l')) = 0 := by
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases hlr : l = r
      · subst hlr; rw [horth_tt l l' hne, mul_zero]
      · rw [horth_tt l r hlr, zero_mul]
    rw [h0, mul_zero]
  · linarith

private def simUserAntenna (k : Fin simNumUsers) : Fin simNumAntennas :=
  ⟨k.1, by have hk : k.1 < 2 := k.2; change k.1 < 18; omega⟩

private def simTargetAntenna (l : Fin simNumTargets) : Fin simNumAntennas :=
  ⟨l.1 + 2, by have hl : l.1 < 3 := l.2; change l.1 + 2 < 18; omega⟩

private lemma simUserAntenna_injective : Function.Injective simUserAntenna := by
  intro k₁ k₂ h; exact Fin.ext (Fin.mk.inj h)

private lemma simUserAntenna_ne_simTargetAntenna (k : Fin simNumUsers)
    (l : Fin simNumTargets) :
    simUserAntenna k ≠ simTargetAntenna l := by
  intro h
  have hk : k.1 < 2 := k.2
  have hval : k.1 = l.1 + 2 := Fin.mk.inj h
  omega

private lemma channelQuadPower_single_one {N : ℕ} (i j : Fin N) :
    channelQuadPower (Pi.single i (1 : ℂ)) (beamRankOneMatrix (Pi.single j (1 : ℂ))) =
      if i = j then 1 else 0 := by
  rw [channelQuadPower_beamRankOneMatrix, dotProduct_single, mul_one, Pi.star_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

private lemma trace_beamRankOneMatrix_single_one {N : ℕ} (i : Fin N) :
    (beamRankOneMatrix (Pi.single i (1 : ℂ))).trace.re = 1 := by
  rw [trace_beamRankOneMatrix, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma beamRankOneMatrix_single_one_ne_zero {N : ℕ} (i : Fin N) :
    beamRankOneMatrix (Pi.single i (1 : ℂ)) ≠ 0 := by
  intro h
  have hii : beamRankOneMatrix (Pi.single i (1 : ℂ)) i i = 0 := by rw [h]; rfl
  simp [beamRankOneMatrix_apply] at hii

private lemma sim_cuInterferencePlusNoise_eq_one
    (k : Fin simNumUsers) :
    cuInterferencePlusNoise (fun k ↦ Pi.single (simUserAntenna k) (1 : ℂ))
      (fun k ↦ beamRankOneMatrix (Pi.single (simUserAntenna k) (1 : ℂ)))
      (fun l ↦ beamRankOneMatrix (Pi.single (simTargetAntenna l) (1 : ℂ))) 1 k = 1 := by
  rw [cuInterferencePlusNoise_def]
  have h1 :
      ∑ k' ∈ Finset.univ.erase k,
        channelQuadPower (Pi.single (simUserAntenna k) (1 : ℂ))
          (beamRankOneMatrix (Pi.single (simUserAntenna k') (1 : ℂ))) = 0 := by
    refine Finset.sum_eq_zero fun k' hk' ↦ ?_
    have hne : simUserAntenna k ≠ simUserAntenna k' :=
      fun h ↦ (Finset.ne_of_mem_erase hk') (simUserAntenna_injective h).symm
    simp [channelQuadPower_single_one, hne]
  have h2 :
      ∑ l : Fin simNumTargets,
        channelQuadPower (Pi.single (simUserAntenna k) (1 : ℂ))
          (beamRankOneMatrix (Pi.single (simTargetAntenna l) (1 : ℂ))) = 0 := by
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    simp [channelQuadPower_single_one, simUserAntenna_ne_simTargetAntenna k l]
  rw [h1, h2]; ring

private lemma sim_cuTotalPower_eq_two (k : Fin simNumUsers) :
    cuTotalPower (fun k ↦ Pi.single (simUserAntenna k) (1 : ℂ))
      (fun k ↦ beamRankOneMatrix (Pi.single (simUserAntenna k) (1 : ℂ)))
      (fun l ↦ beamRankOneMatrix (Pi.single (simTargetAntenna l) (1 : ℂ))) 1 k = 2 := by
  rw [cuTotalPower_eq_add_channelQuadPower, sim_cuInterferencePlusNoise_eq_one k,
    channelQuadPower_single_one]
  simp; norm_num

private lemma sim_eavesdropperSNR_eq_zero (l : Fin simNumTargets) (k : Fin simNumUsers) :
    eavesdropperSNR (fun l ↦ Pi.single (simTargetAntenna l) (1 : ℂ))
      (fun k ↦ beamRankOneMatrix (Pi.single (simUserAntenna k) (1 : ℂ)))
      (fun l ↦ beamRankOneMatrix (Pi.single (simTargetAntenna l) (1 : ℂ))) 1 l k = 0 := by
  rw [eavesdropperSNR_def, channelQuadPower_single_one]
  simp [(simUserAntenna_ne_simTargetAntenna k l).symm]

private lemma sim_commSensingPower_eq_five :
    commSensingPower
      (fun k : Fin simNumUsers ↦ beamRankOneMatrix (Pi.single (simUserAntenna k) (1 : ℂ)))
      (fun l : Fin simNumTargets ↦ beamRankOneMatrix (Pi.single (simTargetAntenna l) (1 : ℂ))) =
      5 := by
  rw [commSensingPower_eq_sum_trace]
  have hW : ∑ k : Fin simNumUsers,
      (beamRankOneMatrix (Pi.single (simUserAntenna k) (1 : ℂ))).trace.re = 2 := by
    simp only [trace_beamRankOneMatrix_single_one, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [Finset.card_univ, Fintype.card_fin, simNumUsers_def]
    norm_num
  have hR : ∑ l : Fin simNumTargets,
      (beamRankOneMatrix (Pi.single (simTargetAntenna l) (1 : ℂ))).trace.re = 3 := by
    simp only [trace_beamRankOneMatrix_single_one, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [Finset.card_univ, Fintype.card_fin, simNumTargets_def]
    norm_num
  linarith

private abbrev simOrthW : Fin simNumUsers → Fin simNumAntennas → ℂ :=
  fun k ↦ Pi.single (simUserAntenna k) 1

private abbrev simOrthR : Fin simNumTargets → Fin simNumAntennas → ℂ :=
  fun l ↦ Pi.single (simTargetAntenna l) 1

private noncomputable def simOrthQ : ℝ := Real.exp (-3 / 2)

private def simOrthWBLEU : Fin simNumUsers → Fin 1 → ℝ := fun _ _ ↦ 1

private noncomputable def simOrthPBLEU : Fin simNumUsers → Fin 1 → ℝ :=
  fun _ _ ↦ Real.exp (-1 / 2)

private lemma simOrth_extractionRatioLowerBound (k : Fin simNumUsers) :
    extractionRatioLowerBound simOrthQ (simOrthWBLEU k) (simOrthPBLEU k) = 1 / 2 := by
  simp only [extractionRatioLowerBound_def, simOrthQ, simOrthWBLEU, simOrthPBLEU, Real.log_exp,
    one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul]
  norm_num

private lemma simOrth_pBLEU_mem (k : Fin simNumUsers) (g : Fin 1) :
    0 < simOrthPBLEU k g ∧ simOrthPBLEU k g < 1 :=
  ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by norm_num)⟩

private lemma simOrth_log_Q_le (k : Fin simNumUsers) :
    Real.log simOrthQ ≤ ∑ g, simOrthWBLEU k g * Real.log (simOrthPBLEU k g) := by
  simp only [simOrthQ, simOrthWBLEU, simOrthPBLEU, Real.log_exp, one_mul, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, one_smul]
  norm_num

private lemma simOrth_w_ne_zero (k : Fin simNumUsers) : simOrthW k ≠ 0 := by
  intro h0
  have h1 : simOrthW k (simUserAntenna k) = 0 := by rw [h0]; rfl
  simp [simOrthW] at h1

private lemma simOrth_r_ne_zero (l : Fin simNumTargets) : simOrthR l ≠ 0 := by
  intro h0
  have h1 : simOrthR l (simTargetAntenna l) = 0 := by rw [h0]; rfl
  simp [simOrthR] at h1

private lemma simOrth_optimalSlackLambda (k : Fin simNumUsers) :
    optimalSlackLambda simOrthR (fun k ↦ beamRankOneMatrix (simOrthW k))
      (fun l ↦ beamRankOneMatrix (simOrthR l)) 1 k = 0 := by
  have heq : ∀ l, eavesdropperSNR simOrthR (fun k ↦ beamRankOneMatrix (simOrthW k))
      (fun l ↦ beamRankOneMatrix (simOrthR l)) 1 l k = 0 :=
    fun l ↦ sim_eavesdropperSNR_eq_zero l k
  simp only [optimalSlackLambda_def, heq, Finset.sup'_const]

private lemma simOrth_compPower_half :
    semanticCompPower simCompCoeff (fun _ : Fin simNumUsers ↦ (1 / 2 : ℝ)) = 20 * Real.log 2 := by
  simp only [semanticCompPower_def, simCompCoeff_def, one_div_one_div, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, simNumUsers_def, nsmul_eq_mul]
  ring

private lemma simOrth_beamMismatch :
    satisfiesBeampatternMismatch
      (transmitCovarianceMatrix (fun k ↦ beamRankOneMatrix (simOrthW k))
        (fun l ↦ beamRankOneMatrix (simOrthR l)))
      (fun k ↦ beamRankOneMatrix (simOrthW k)) (fun l ↦ beamRankOneMatrix (simOrthR l))
      simMismatchThreshold := by
  open scoped Matrix.Norms.Frobenius in
  rw [satisfiesBeampatternMismatch_iff, beampatternMismatchSq_def, simMismatchThreshold_def]
  simp

/-- **Intended-Domain Joint Satisfiability and Non-Vacuity of Problem**:
On the Section IV multi-antenna carrier dimensions ($N = 18, K = 2, L = 3, \varsigma = 1, \xi = 5,
F = 10$), there exist non-zero rank-one beamforming vectors $\mathbf{w}_k, \mathbf{r}_l \in
\mathbb{C}^{18}$, extraction ratios $\rho_k \in (0, 1)$, non-degenerate BLEU parameters
$Q \in (0, 1)$ and $p_{g,k} \in (0, 1)$, channels, positive noise variances, power budget $P_t$,
and desired sensing covariance $\mathbf{R}_d \succeq 0$ simultaneously satisfying `IsISSCFeasible`,
`IsSurrogateSDRFeasible`, `IsStep1BeamformingFeasible`, `IsStep2SlackFeasible`,
`IsStep3ExtractionFeasible`, BLEU quality $\mathrm{BLEU}_k \geq Q$, positive computation and
transmit powers, and strictly positive worst-case SSR exceeding Benchmark 1. -/
theorem exists_intendedDomain_issc_configuration :
    ∃ (w : Fin simNumUsers → Fin simNumAntennas → ℂ)
      (r : Fin simNumTargets → Fin simNumAntennas → ℂ)
      (ρ : Fin simNumUsers → ℝ)
      (Q : ℝ)
      (w_bleu p_bleu : Fin simNumUsers → Fin 1 → ℝ)
      (h : Fin simNumUsers → Fin simNumAntennas → ℂ)
      (h_eav : Fin simNumTargets → Fin simNumAntennas → ℂ)
      (σ_c_sq σ_r_sq P_t : ℝ)
      (R_d : Matrix (Fin simNumAntennas) (Fin simNumAntennas) ℂ),
      let W_mat := fun k ↦ beamRankOneMatrix (w k)
      let R_mat := fun l ↦ beamRankOneMatrix (r l)
      let B_iter := cuInterferencePlusNoise h W_mat R_mat σ_c_sq
      let lam_aux := optimalSlackLambda h_eav W_mat R_mat σ_r_sq
      0 < Q ∧ Q < 1 ∧ (∀ k g, 0 < p_bleu k g ∧ p_bleu k g < 1) ∧
      0 < σ_c_sq ∧ 0 < σ_r_sq ∧
      IsISSCFeasible h Q w_bleu p_bleu simQoSThreshold simCompCoeff P_t R_d
        simMismatchThreshold σ_c_sq W_mat R_mat ρ ∧
      IsSurrogateSDRFeasible h h_eav Q w_bleu p_bleu simQoSThreshold simCompCoeff P_t R_d
        simMismatchThreshold σ_c_sq σ_r_sq B_iter W_mat R_mat ρ lam_aux ∧
      IsStep1BeamformingFeasible h h_eav simQoSThreshold simCompCoeff P_t R_d
        simMismatchThreshold σ_c_sq σ_r_sq B_iter ρ lam_aux W_mat R_mat ∧
      IsStep2SlackFeasible h_eav W_mat R_mat σ_r_sq lam_aux ∧
      IsStep3ExtractionFeasible h Q w_bleu p_bleu simQoSThreshold simCompCoeff P_t
        σ_c_sq W_mat R_mat ρ ∧
      (∀ k, 0 < extractionRatioLowerBound Q (w_bleu k) (p_bleu k) ∧
        extractionRatioLowerBound Q (w_bleu k) (p_bleu k) ≤ ρ k ∧ ρ k < 1) ∧
      (∀ k, Q ≤ bleuScore (ρ k) (w_bleu k) (p_bleu k)) ∧
      0 < semanticCompPower simCompCoeff ρ ∧
      0 < commSensingPower W_mat R_mat ∧
      R_d.PosSemidef ∧ R_d.IsHermitian ∧
      (∀ k, (W_mat k).PosSemidef ∧ (W_mat k).IsHermitian ∧ W_mat k ≠ 0) ∧
      (∀ l, (R_mat l).PosSemidef ∧ (R_mat l).IsHermitian ∧ R_mat l ≠ 0) ∧
      (∀ k, 0 < worstCaseSSR (semanticRate (ρ k) (cuSINR h W_mat R_mat σ_c_sq k))
        (fun l ↦ eavesdropperSemanticRate (ρ k)
          (eavesdropperSNR h_eav W_mat R_mat σ_r_sq l k))) ∧
      (∀ k, worstCaseSSR (semanticRate 1 (cuSINR h W_mat R_mat σ_c_sq k))
          (fun l ↦ eavesdropperSemanticRate 1
            (eavesdropperSNR h_eav W_mat R_mat σ_r_sq l k)) <
        worstCaseSSR (semanticRate (ρ k) (cuSINR h W_mat R_mat σ_c_sq k))
          (fun l ↦ eavesdropperSemanticRate (ρ k)
            (eavesdropperSNR h_eav W_mat R_mat σ_r_sq l k))) := by
  let W_mat := fun k ↦ beamRankOneMatrix (simOrthW k)
  let R_mat := fun l ↦ beamRankOneMatrix (simOrthR l)
  let ρ : Fin simNumUsers → ℝ := fun _ ↦ 1 / 2
  let R_d := transmitCovarianceMatrix W_mat R_mat
  refine ⟨simOrthW, simOrthR, ρ, simOrthQ, simOrthWBLEU, simOrthPBLEU,
    simOrthW, simOrthR, 1, 1, 25, R_d, ?_⟩
  have hbleu (k : Fin simNumUsers) :
      bleuScore (ρ k) (simOrthWBLEU k) (simOrthPBLEU k) = simOrthQ := by
    simp only [bleuScore_def, ρ, simOrthQ, simOrthWBLEU, simOrthPBLEU, Real.log_exp, one_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul, ← Real.exp_add]
    congr 1; norm_num
  have hcu_sinr (k : Fin simNumUsers) : cuSINR simOrthW W_mat R_mat 1 k = 1 := by
    rw [cuSINR_def, sim_cuInterferencePlusNoise_eq_one k]
    simp [simOrthW, W_mat, channelQuadPower_single_one]
  have hrate_one (k : Fin simNumUsers) : semanticRate 1 (cuSINR simOrthW W_mat R_mat 1 k) = 1 := by
    rw [hcu_sinr k, semanticRate_one]; norm_num
  have hrate_rho (k : Fin simNumUsers) :
      semanticRate (ρ k) (cuSINR simOrthW W_mat R_mat 1 k) = 2 := by
    rw [semanticRate_eq_inv_mul_semanticRate_one, hrate_one k]; simp [ρ]
  have hssr_one (k : Fin simNumUsers) :
      worstCaseSSR (semanticRate 1 (cuSINR simOrthW W_mat R_mat 1 k))
        (fun l ↦ eavesdropperSemanticRate 1 (eavesdropperSNR simOrthR W_mat R_mat 1 l k)) = 1 := by
    have heq : ∀ l, eavesdropperSNR simOrthR W_mat R_mat 1 l k = 0 :=
      fun l ↦ sim_eavesdropperSNR_eq_zero l k
    simp only [worstCaseSSR_def, hrate_one k, heq, eavesdropperSemanticRate_def,
      semanticRate_zero_sinr, sub_zero, Finset.inf'_const]
    exact max_eq_right zero_le_one
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hW_psd : ∀ k, (W_mat k).PosSemidef := fun k ↦ posSemidef_beamRankOneMatrix (simOrthW k)
  have hR_psd : ∀ l, (R_mat l).PosSemidef := fun l ↦ posSemidef_beamRankOneMatrix (simOrthR l)
  have hR_d_psd : R_d.PosSemidef := posSemidef_transmitCovarianceMatrix hW_psd hR_psd
  have hρ_bounds : ∀ k,
      extractionRatioLowerBound simOrthQ (simOrthWBLEU k) (simOrthPBLEU k) ≤ ρ k ∧ ρ k ≤ 1 := by
    intro k; rw [simOrth_extractionRatioLowerBound k]; exact ⟨le_rfl, by norm_num [ρ]⟩
  have hQoS : ∀ k, simQoSThreshold ≤ semanticRate (ρ k) (cuSINR simOrthW W_mat R_mat 1 k) := by
    intro k; rw [simQoSThreshold_def, hrate_rho k]; norm_num
  have hQoS_surr : ∀ k,
      simQoSThreshold ≤ surrogateSemanticRate (ρ k) (cuTotalPower simOrthW W_mat R_mat 1 k)
        (cuInterferencePlusNoise simOrthW W_mat R_mat 1 k)
        (cuInterferencePlusNoise simOrthW W_mat R_mat 1 k) := by
    intro k
    rw [surrogateSemanticRate_self simOrthW hW_psd hR_psd zero_lt_one ρ k, userSemanticRate_def]
    exact hQoS k
  have hPow : satisfiesPowerBudget simCompCoeff ρ W_mat R_mat 25 := by
    rw [satisfiesPowerBudget_iff, simOrth_compPower_half, sim_commSensingPower_eq_five]; linarith
  have hW_herm : ∀ k, (W_mat k).PosSemidef ∧ (W_mat k).IsHermitian :=
    fun k ↦ ⟨hW_psd k, isHermitian_beamRankOneMatrix (simOrthW k)⟩
  have hR_herm : ∀ l, (R_mat l).PosSemidef ∧ (R_mat l).IsHermitian :=
    fun l ↦ ⟨hR_psd l, isHermitian_beamRankOneMatrix (simOrthR l)⟩
  have hSDR : IsISSCFeasibleSDR simOrthW simOrthQ simOrthWBLEU simOrthPBLEU simQoSThreshold
      simCompCoeff 25 R_d simMismatchThreshold 1 W_mat R_mat ρ :=
    ⟨hρ_bounds, hQoS, hPow, simOrth_beamMismatch, hW_herm, hR_herm⟩
  have hStep2 : IsStep2SlackFeasible simOrthR W_mat R_mat 1
      (optimalSlackLambda simOrthR W_mat R_mat 1) :=
    isStep2SlackFeasible_optimalSlackLambda simOrthR W_mat R_mat 1
  refine ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by norm_num), simOrth_pBLEU_mem,
    zero_lt_one, zero_lt_one,
    isISSCFeasible_beamRankOneMatrix_of_isISSCFeasibleSDR hSDR simOrth_w_ne_zero,
    ⟨hρ_bounds, hQoS_surr, hStep2, hPow, simOrth_beamMismatch, hW_herm, hR_herm⟩,
    ⟨hQoS_surr, fun k l ↦
        (linearizedEavesdropperSNR_iff simOrthR W_mat hR_psd zero_lt_one _ k l).mpr (hStep2 k l),
      hPow, simOrth_beamMismatch, hW_herm, hR_herm⟩,
    hStep2,
    ⟨hρ_bounds, fun k ↦ by
      rw [← userSemanticRate_eq_sub_logb simOrthW hW_psd hR_psd zero_lt_one ρ k,
        userSemanticRate_def]
      exact hQoS k, by rw [simOrth_compPower_half, sim_commSensingPower_eq_five]; linarith⟩,
    fun k ↦ by
      rw [simOrth_extractionRatioLowerBound k]
      exact ⟨by norm_num, le_rfl, by norm_num [ρ]⟩,
    fun k ↦ by rw [hbleu k],
    by rw [simOrth_compPower_half]; positivity,
    by rw [sim_commSensingPower_eq_five]; norm_num,
    hR_d_psd, hR_d_psd.isHermitian,
    fun k ↦ ⟨hW_psd k, isHermitian_beamRankOneMatrix (simOrthW k),
      beamRankOneMatrix_single_one_ne_zero (simUserAntenna k)⟩,
    fun l ↦ ⟨hR_psd l, isHermitian_beamRankOneMatrix (simOrthR l),
      beamRankOneMatrix_single_one_ne_zero (simTargetAntenna l)⟩,
    fun k ↦ by
      have hpos : 0 < worstCaseSSR (semanticRate 1 (cuSINR simOrthW W_mat R_mat 1 k))
          (fun l ↦ eavesdropperSemanticRate 1 (eavesdropperSNR simOrthR W_mat R_mat 1 l k)) := by
        rw [hssr_one k]; exact zero_lt_one
      exact hpos.trans (worstCaseSSR_gt_noExtraction_of_lt_one
        (by norm_num [ρ]) (by norm_num [ρ]) _ _ hpos),
    fun k ↦ by
      have hpos : 0 < worstCaseSSR (semanticRate 1 (cuSINR simOrthW W_mat R_mat 1 k))
          (fun l ↦ eavesdropperSemanticRate 1 (eavesdropperSNR simOrthR W_mat R_mat 1 l k)) := by
        rw [hssr_one k]; exact zero_lt_one
      exact worstCaseSSR_gt_noExtraction_of_lt_one
        (by norm_num [ρ]) (by norm_num [ρ]) _ _ hpos⟩

/-! ### Source Erratum Counterexamples for Step 3 (`\label{eq39}`, `ISAC.tex:410`) -/

/-- **Counterexample to Step 3 Convexity (`\label{eq39}`, `ISAC.tex:410`,
`README.md#formalization-notes`)**:
On the paper's genuine $N = 18$-antenna, $K = 2$-user, $L = 3$-target parameter regime
($\varsigma = 1, \xi = 5, F = 10$) with non-zero rank-one Hermitian PSD beamforming matrices,
Hermitian PSD desired covariance $\mathbf{R}_d$, valid BLEU parameters $Q, p_{g,k} \in (0, 1)$
satisfying $\ln Q \le \sum_g w_{g,k} \ln p_{g,k}$ (hence positive lower bounds and a convex Step 3
feasible set), positive noise powers, full `IsISSCFeasible` feasibility, and strictly positive
physical-layer secrecy margins ($\gamma_k = 1 > 0 = \lambda_k$), the Step 3 maximization objective
`step3ExtractionObjective` is **not** concave on `IsStep3ExtractionFeasible`. -/
theorem erratum_step3_not_convex_intendedDomain :
    ∃ (w : Fin simNumUsers → Fin simNumAntennas → ℂ)
      (r : Fin simNumTargets → Fin simNumAntennas → ℂ)
      (Q : ℝ) (w_bleu p_bleu : Fin simNumUsers → Fin 1 → ℝ)
      (h : Fin simNumUsers → Fin simNumAntennas → ℂ)
      (h_eav : Fin simNumTargets → Fin simNumAntennas → ℂ)
      (σ_c_sq σ_r_sq P_t : ℝ)
      (R_d : Matrix (Fin simNumAntennas) (Fin simNumAntennas) ℂ),
      let W_mat := fun k ↦ beamRankOneMatrix (w k)
      let R_mat := fun l ↦ beamRankOneMatrix (r l)
      let lam_aux := optimalSlackLambda h_eav W_mat R_mat σ_r_sq
      0 < Q ∧ Q < 1 ∧ 0 < σ_c_sq ∧ 0 < σ_r_sq ∧
      (∀ k g, 0 < p_bleu k g ∧ p_bleu k g < 1) ∧
      (∀ k, Real.log Q ≤ ∑ g, w_bleu k g * Real.log (p_bleu k g)) ∧
      (∀ k, 0 < extractionRatioLowerBound Q (w_bleu k) (p_bleu k)) ∧
      R_d.PosSemidef ∧ R_d.IsHermitian ∧
      (∀ k, w k ≠ 0) ∧ (∀ l, r l ≠ 0) ∧ (∀ l, R_mat l ≠ 0) ∧
      Convex ℝ {ρ : Fin simNumUsers → ℝ |
        IsStep3ExtractionFeasible h Q w_bleu p_bleu simQoSThreshold simCompCoeff P_t σ_c_sq
          W_mat R_mat ρ} ∧
      IsISSCFeasible h Q w_bleu p_bleu simQoSThreshold simCompCoeff P_t R_d
        simMismatchThreshold σ_c_sq W_mat R_mat (fun _ ↦ 1 / 2) ∧
      IsISSCFeasible h Q w_bleu p_bleu simQoSThreshold simCompCoeff P_t R_d
        simMismatchThreshold σ_c_sq W_mat R_mat (fun _ ↦ 1) ∧
      ¬ ConcaveOn ℝ {ρ : Fin simNumUsers → ℝ |
          IsStep3ExtractionFeasible h Q w_bleu p_bleu simQoSThreshold simCompCoeff P_t σ_c_sq
            W_mat R_mat ρ}
        (step3ExtractionObjective h W_mat R_mat σ_c_sq lam_aux) := by
  let W_mat := fun k ↦ beamRankOneMatrix (simOrthW k)
  let R_mat := fun l ↦ beamRankOneMatrix (simOrthR l)
  let R_d := transmitCovarianceMatrix W_mat R_mat
  refine ⟨simOrthW, simOrthR, simOrthQ, simOrthWBLEU, simOrthPBLEU,
    simOrthW, simOrthR, 1, 1, 25, R_d, ?_⟩
  have hlb_pos (k : Fin simNumUsers) :
      0 < extractionRatioLowerBound simOrthQ (simOrthWBLEU k) (simOrthPBLEU k) := by
    rw [simOrth_extractionRatioLowerBound k]; norm_num
  have hmargin (k : Fin simNumUsers) :
      Real.logb 2 (cuTotalPower simOrthW W_mat R_mat 1 k) -
        Real.logb 2 (cuInterferencePlusNoise simOrthW W_mat R_mat 1 k) -
        Real.logb 2 (1 + optimalSlackLambda simOrthR W_mat R_mat 1 k) = 1 := by
    rw [sim_cuTotalPower_eq_two k, sim_cuInterferencePlusNoise_eq_one k,
      simOrth_optimalSlackLambda k]
    norm_num
  have hlog2_le : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have hW_psd : ∀ k, (W_mat k).PosSemidef := fun k ↦ posSemidef_beamRankOneMatrix (simOrthW k)
  have hR_psd : ∀ l, (R_mat l).PosSemidef := fun l ↦ posSemidef_beamRankOneMatrix (simOrthR l)
  have hW_herm : ∀ k, (W_mat k).PosSemidef ∧ (W_mat k).IsHermitian :=
    fun k ↦ ⟨hW_psd k, isHermitian_beamRankOneMatrix (simOrthW k)⟩
  have hR_herm : ∀ l, (R_mat l).PosSemidef ∧ (R_mat l).IsHermitian :=
    fun l ↦ ⟨hR_psd l, isHermitian_beamRankOneMatrix (simOrthR l)⟩
  have hRd_psd : R_d.PosSemidef := posSemidef_transmitCovarianceMatrix hW_psd hR_psd
  have hstep3_half :
      IsStep3ExtractionFeasible simOrthW simOrthQ simOrthWBLEU simOrthPBLEU simQoSThreshold
        simCompCoeff 25 1 W_mat R_mat (fun _ ↦ 1 / 2) := by
    refine ⟨fun k ↦ by rw [simOrth_extractionRatioLowerBound k]; exact ⟨le_rfl, by norm_num⟩,
      fun k ↦ ?_, ?_⟩
    · rw [sim_cuTotalPower_eq_two k, sim_cuInterferencePlusNoise_eq_one k, simQoSThreshold_def]
      norm_num
    · rw [simOrth_compPower_half, sim_commSensingPower_eq_five]; linarith
  have hstep3_one :
      IsStep3ExtractionFeasible simOrthW simOrthQ simOrthWBLEU simOrthPBLEU simQoSThreshold
        simCompCoeff 25 1 W_mat R_mat (fun _ ↦ 1) := by
    refine ⟨fun k ↦ by rw [simOrth_extractionRatioLowerBound k]; exact ⟨by norm_num, le_rfl⟩,
      fun k ↦ ?_, ?_⟩
    · rw [sim_cuTotalPower_eq_two k, sim_cuInterferencePlusNoise_eq_one k, simQoSThreshold_def]
      norm_num
    · rw [semanticCompPower_ones, sim_commSensingPower_eq_five]; norm_num
  have hfeas_of_step3 : ∀ ρ,
      IsStep3ExtractionFeasible simOrthW simOrthQ simOrthWBLEU simOrthPBLEU simQoSThreshold
        simCompCoeff 25 1 W_mat R_mat ρ →
      IsISSCFeasible simOrthW simOrthQ simOrthWBLEU simOrthPBLEU simQoSThreshold simCompCoeff 25
        R_d simMismatchThreshold 1 W_mat R_mat ρ := by
    intro ρ h3
    refine isISSCFeasible_beamRankOneMatrix_of_isISSCFeasibleSDR
      ⟨h3.1, fun k ↦ ?_, ?_, simOrth_beamMismatch, hW_herm, hR_herm⟩ simOrth_w_ne_zero
    · rw [userSemanticRate_eq_sub_logb simOrthW hW_psd hR_psd zero_lt_one ρ k]; exact h3.2.1 k
    · rw [satisfiesPowerBudget_iff]; linarith [h3.2.2]
  refine ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by norm_num), zero_lt_one, zero_lt_one,
    simOrth_pBLEU_mem, simOrth_log_Q_le, hlb_pos, hRd_psd, hRd_psd.isHermitian,
    simOrth_w_ne_zero, simOrth_r_ne_zero,
    fun l ↦ beamRankOneMatrix_single_one_ne_zero (simTargetAntenna l),
    convex_setOf_isStep3ExtractionFeasible simOrthW simOrthQ simOrthWBLEU simOrthPBLEU
      simQoSThreshold 25 1 W_mat R_mat hlb_pos (by norm_num [simCompCoeff_def]),
    hfeas_of_step3 _ hstep3_half, hfeas_of_step3 _ hstep3_one,
    not_concaveOn_step3ExtractionObjective_of_pos simOrthW simOrthQ simOrthWBLEU simOrthPBLEU
      simQoSThreshold simCompCoeff 25 1 W_mat R_mat (optimalSlackLambda simOrthR W_mat R_mat 1)
      (fun k ↦ by rw [hmargin k]; norm_num)
      (k₀ := ⟨0, by decide⟩) (by rw [hmargin ⟨0, by decide⟩]; norm_num)
      hstep3_half hstep3_one (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (by norm_num)⟩

/-- **Strict Lagrangian Duality Gap for Step 3 (`\label{eq39}`, `ISAC.tex:410`,
`README.md#formalization-notes`)**:
On the paper's $N = 18$-antenna, $K = 2$-user, $L = 3$-target parameter regime ($\varsigma = 1,
\xi = 5, F = 10$) with power budget $P_t = 5 + 15 \ln 2$, non-zero rank-one Hermitian PSD
beamforming matrices, Hermitian PSD desired covariance $\mathbf{R}_d$, valid BLEU parameters
$Q, p_{g,k} \in (0, 1)$ satisfying $\ln Q \le \sum_g w_{g,k} \ln p_{g,k}$, full `IsISSCFeasible`
and `IsStep3ExtractionFeasible` primal feasibility at $\rho = \mathbf{1}$ with strict Slater
power slack, every Step 3 feasible extraction-ratio profile achieves objective value at most
$2 + \sqrt{2}$, yet for every nonnegative Lagrange multiplier $\mu \geq 0$ dualizing the
computation-power constraint `\label{eq39d}`, there exists a box- and QoS-feasible profile whose
Lagrangian value is at least $7/2 > 2 + \sqrt{2}$. Hence
strong duality fails for Problem `\label{eq39}`. -/
theorem erratum_step3_strict_duality_gap_intendedDomain :
    ∃ (w : Fin simNumUsers → Fin simNumAntennas → ℂ)
      (r : Fin simNumTargets → Fin simNumAntennas → ℂ)
      (Q : ℝ) (w_bleu p_bleu : Fin simNumUsers → Fin 1 → ℝ)
      (h : Fin simNumUsers → Fin simNumAntennas → ℂ)
      (h_eav : Fin simNumTargets → Fin simNumAntennas → ℂ)
      (σ_c_sq σ_r_sq P_t : ℝ)
      (R_d : Matrix (Fin simNumAntennas) (Fin simNumAntennas) ℂ),
      let W_mat := fun k ↦ beamRankOneMatrix (w k)
      let R_mat := fun l ↦ beamRankOneMatrix (r l)
      let lam_aux := optimalSlackLambda h_eav W_mat R_mat σ_r_sq
      0 < Q ∧ Q < 1 ∧ 0 < σ_c_sq ∧ 0 < σ_r_sq ∧
      (∀ k g, 0 < p_bleu k g ∧ p_bleu k g < 1) ∧
      (∀ k, Real.log Q ≤ ∑ g, w_bleu k g * Real.log (p_bleu k g)) ∧
      (∀ k, 0 < extractionRatioLowerBound Q (w_bleu k) (p_bleu k)) ∧
      R_d.PosSemidef ∧ R_d.IsHermitian ∧
      (∀ k, w k ≠ 0) ∧ (∀ l, r l ≠ 0) ∧ (∀ l, R_mat l ≠ 0) ∧
      IsISSCFeasible h Q w_bleu p_bleu simQoSThreshold simCompCoeff P_t R_d
        simMismatchThreshold σ_c_sq W_mat R_mat (fun _ ↦ 1) ∧
      IsStep3ExtractionFeasible h Q w_bleu p_bleu simQoSThreshold simCompCoeff P_t σ_c_sq
        W_mat R_mat (fun _ ↦ 1) ∧
      semanticCompPower simCompCoeff (fun _ : Fin simNumUsers ↦ 1) <
        P_t - commSensingPower W_mat R_mat ∧
      (∀ ρ, IsStep3ExtractionFeasible h Q w_bleu p_bleu simQoSThreshold simCompCoeff P_t σ_c_sq
          W_mat R_mat ρ →
        step3ExtractionObjective h W_mat R_mat σ_c_sq lam_aux ρ ≤ 2 + Real.sqrt 2) ∧
      (∀ μ : ℝ, 0 ≤ μ → ∃ ρ : Fin simNumUsers → ℝ,
        (∀ k, extractionRatioLowerBound Q (w_bleu k) (p_bleu k) ≤ ρ k ∧ ρ k ≤ 1) ∧
        (∀ k, simQoSThreshold ≤ (1 / ρ k) *
          (Real.logb 2 (cuTotalPower h W_mat R_mat σ_c_sq k) -
            Real.logb 2 (cuInterferencePlusNoise h W_mat R_mat σ_c_sq k))) ∧
        (7 / 2 : ℝ) ≤ step3ExtractionObjective h W_mat R_mat σ_c_sq lam_aux ρ -
          μ * (semanticCompPower simCompCoeff ρ - (P_t - commSensingPower W_mat R_mat))) ∧
      2 + Real.sqrt 2 < (7 / 2 : ℝ) := by
  let W_mat := fun k ↦ beamRankOneMatrix (simOrthW k)
  let R_mat := fun l ↦ beamRankOneMatrix (simOrthR l)
  let P_t : ℝ := 5 + 15 * Real.log 2
  let R_d := transmitCovarianceMatrix W_mat R_mat
  refine ⟨simOrthW, simOrthR, simOrthQ, simOrthWBLEU, simOrthPBLEU,
    simOrthW, simOrthR, 1, 1, P_t, R_d, ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hW_psd : ∀ k, (W_mat k).PosSemidef := fun k ↦ posSemidef_beamRankOneMatrix (simOrthW k)
  have hR_psd : ∀ l, (R_mat l).PosSemidef := fun l ↦ posSemidef_beamRankOneMatrix (simOrthR l)
  have hW_herm : ∀ k, (W_mat k).PosSemidef ∧ (W_mat k).IsHermitian :=
    fun k ↦ ⟨hW_psd k, isHermitian_beamRankOneMatrix (simOrthW k)⟩
  have hR_herm : ∀ l, (R_mat l).PosSemidef ∧ (R_mat l).IsHermitian :=
    fun l ↦ ⟨hR_psd l, isHermitian_beamRankOneMatrix (simOrthR l)⟩
  have hRd_psd : R_d.PosSemidef := posSemidef_transmitCovarianceMatrix hW_psd hR_psd
  have hSlater :
      semanticCompPower simCompCoeff (fun _ : Fin simNumUsers ↦ (1 : ℝ)) <
        P_t - commSensingPower W_mat R_mat := by
    rw [semanticCompPower_ones, sim_commSensingPower_eq_five]
    simp only [P_t]
    linarith
  have hstep3_one :
      IsStep3ExtractionFeasible simOrthW simOrthQ simOrthWBLEU simOrthPBLEU simQoSThreshold
        simCompCoeff P_t 1 W_mat R_mat (fun _ ↦ 1) := by
    refine ⟨fun k ↦ by rw [simOrth_extractionRatioLowerBound k]; exact ⟨by norm_num, le_rfl⟩,
      fun k ↦ ?_, hSlater.le⟩
    rw [sim_cuTotalPower_eq_two k, sim_cuInterferencePlusNoise_eq_one k, simQoSThreshold_def]
    norm_num
  have hissc_one :
      IsISSCFeasible simOrthW simOrthQ simOrthWBLEU simOrthPBLEU simQoSThreshold simCompCoeff P_t
        R_d simMismatchThreshold 1 W_mat R_mat (fun _ ↦ 1) := by
    refine isISSCFeasible_beamRankOneMatrix_of_isISSCFeasibleSDR
      ⟨hstep3_one.1, fun k ↦ ?_, ?_, simOrth_beamMismatch, hW_herm, hR_herm⟩ simOrth_w_ne_zero
    · rw [userSemanticRate_eq_sub_logb simOrthW hW_psd hR_psd zero_lt_one _ k]
      exact hstep3_one.2.1 k
    · rw [satisfiesPowerBudget_iff]; linarith [hstep3_one.2.2]
  have huniv2 :
      (Finset.univ : Finset (Fin simNumUsers)) = {⟨0, by decide⟩, ⟨1, by decide⟩} := by
    decide
  have hne01 : (⟨0, by decide⟩ : Fin simNumUsers) ≠ ⟨1, by decide⟩ := by decide
  have hobj (ρ : Fin simNumUsers → ℝ) :
      step3ExtractionObjective simOrthW W_mat R_mat 1 (optimalSlackLambda simOrthR W_mat R_mat 1)
          ρ = 1 / ρ ⟨0, by decide⟩ + 1 / ρ ⟨1, by decide⟩ := by
    rw [step3ExtractionObjective_def, huniv2, Finset.sum_pair hne01]
    have h0 : Real.logb 2 (cuTotalPower simOrthW W_mat R_mat 1 ⟨0, by decide⟩) -
        Real.logb 2 (cuInterferencePlusNoise simOrthW W_mat R_mat 1 ⟨0, by decide⟩) -
        Real.logb 2 (1 + optimalSlackLambda simOrthR W_mat R_mat 1 ⟨0, by decide⟩) = 1 := by
      rw [sim_cuTotalPower_eq_two, sim_cuInterferencePlusNoise_eq_one,
        simOrth_optimalSlackLambda]; norm_num
    have h1 : Real.logb 2 (cuTotalPower simOrthW W_mat R_mat 1 ⟨1, by decide⟩) -
        Real.logb 2 (cuInterferencePlusNoise simOrthW W_mat R_mat 1 ⟨1, by decide⟩) -
        Real.logb 2 (1 + optimalSlackLambda simOrthR W_mat R_mat 1 ⟨1, by decide⟩) = 1 := by
      rw [sim_cuTotalPower_eq_two, sim_cuInterferencePlusNoise_eq_one,
        simOrth_optimalSlackLambda]; norm_num
    rw [h0, h1, mul_one, mul_one]
  have hgap : 2 + Real.sqrt 2 < (7 / 2 : ℝ) := by
    have hsq : Real.sqrt 2 < 3 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  refine ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by norm_num), zero_lt_one, zero_lt_one,
    simOrth_pBLEU_mem, simOrth_log_Q_le,
    fun k ↦ by rw [simOrth_extractionRatioLowerBound k]; norm_num,
    hRd_psd, hRd_psd.isHermitian, simOrth_w_ne_zero, simOrth_r_ne_zero,
    fun l ↦ beamRankOneMatrix_single_one_ne_zero (simTargetAntenna l),
    hissc_one, hstep3_one, hSlater, ?_, ?_, hgap⟩
  · intro ρ hfeas
    rw [hobj ρ]
    set x : ℝ := 1 / ρ ⟨0, by decide⟩
    set y : ℝ := 1 / ρ ⟨1, by decide⟩
    have hρ0_lb : 1 / 2 ≤ ρ ⟨0, by decide⟩ := by
      simpa [simOrth_extractionRatioLowerBound] using (hfeas.1 ⟨0, by decide⟩).1
    have hρ1_lb : 1 / 2 ≤ ρ ⟨1, by decide⟩ := by
      simpa [simOrth_extractionRatioLowerBound] using (hfeas.1 ⟨1, by decide⟩).1
    have hρ0_pos : 0 < ρ ⟨0, by decide⟩ := by linarith
    have hρ1_pos : 0 < ρ ⟨1, by decide⟩ := by linarith
    have hx_pos : 0 < x := one_div_pos.mpr hρ0_pos
    have hy_pos : 0 < y := one_div_pos.mpr hρ1_pos
    have hx_le : x ≤ 2 := by
      simpa only [x, one_div_one_div] using
        one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2) hρ0_lb
    have hy_le : y ≤ 2 := by
      simpa only [y, one_div_one_div] using
        one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2) hρ1_lb
    have hpow : 10 * Real.log x + 10 * Real.log y ≤ 15 * Real.log 2 := by
      have hp := hfeas.2.2
      rw [semanticCompPower_def, simCompCoeff_def, huniv2, Finset.sum_pair hne01,
        sim_commSensingPower_eq_five] at hp
      change 10 * Real.log x + 10 * Real.log y ≤ P_t - 5 at hp
      linarith [show P_t - 5 = 15 * Real.log 2 by simp [P_t]]
    have hlog_xy : Real.log (x * y) ≤ Real.log (2 * Real.sqrt 2) := by
      rw [Real.log_mul hx_pos.ne' hy_pos.ne',
        Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (Real.sqrt_pos.mpr (by norm_num)).ne',
        Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
    have hxy_le : x * y ≤ 2 * Real.sqrt 2 :=
      (Real.log_le_log_iff (mul_pos hx_pos hy_pos)
        (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num)))).mp hlog_xy
    have hnonneg : 0 ≤ (2 - x) * (2 - y) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  · intro μ _
    by_cases hμ : μ * (10 * Real.log 2) ≤ 1
    · refine ⟨fun _ ↦ 1 / 2,
        fun k ↦ by rw [simOrth_extractionRatioLowerBound k]; exact ⟨le_rfl, by norm_num⟩,
        fun k ↦ ?_, ?_⟩
      · rw [sim_cuTotalPower_eq_two k, sim_cuInterferencePlusNoise_eq_one k, simQoSThreshold_def]
        norm_num
      · rw [hobj, sim_commSensingPower_eq_five, simOrth_compPower_half]
        have hP : P_t - 5 = 15 * Real.log 2 := by simp [P_t]
        rw [hP]
        nlinarith
    · refine ⟨fun _ ↦ 1,
        fun k ↦ by rw [simOrth_extractionRatioLowerBound k]; exact ⟨by norm_num, le_rfl⟩,
        fun k ↦ ?_, ?_⟩
      · rw [sim_cuTotalPower_eq_two k, sim_cuInterferencePlusNoise_eq_one k, simQoSThreshold_def]
        norm_num
      · rw [hobj, semanticCompPower_ones, sim_commSensingPower_eq_five]
        have hP : P_t - 5 = 15 * Real.log 2 := by simp [P_t]
        rw [hP]
        push Not at hμ
        nlinarith

end IntendedDomainVerification

end Papers.arxiv_2401_17108
