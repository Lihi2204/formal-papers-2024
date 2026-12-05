module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Butzek, Peter Eichelsbacher,
   "Non-uniform Berry–Esseen bounds for Gaussian, Poisson and Rademacher processes",
   arXiv:2409.09439, https://arxiv.org/abs/2409.09439, DOI: https://doi.org/10.1214/26-ejp1607.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09439.SecondOrderPoincare

/-!
# Non-Uniform Malliavin–Stein Berry–Esseen Bounds (Section 2.2 & Section 3)

Formalization of the main first-order non-uniform Berry–Esseen theorems and exponential-tail
remarks in Section 2.2 and Section 3 of Butzek and Eichelsbacher (`arXiv:2409.09439`):

* **Gaussian Wiener Space (`theorem_2_2`, `theorem_2_2_exists`, `theorem_2_2_wiener_chaos`,
  `theorem_2_2_wiener_chaos_exists`, `exists_theorem_2_2_witness`, `remark_2_3_one_sided`,
  `remark_2_3_two_sided`, `remark_2_3_subgamma_chaos`)**: Theorem 2.2 (`\label{Gaussianmain}`,
  `main.tex:285-297`, including the `k = 3` fixed Wiener chaos specialization via Nelson's `5^{3q}`
  sixth-moment bound) and Remark 2.3 (`\label{conGauss}`, `main.tex:299-309`).
* **Poisson Configuration Space (`theorem_2_5`, `theorem_2_5_combined`, `theorem_2_5_exists`,
  `remark_2_6_one_sided`, `remark_2_6_tail_transfer`, `remark_2_6_subgamma`,
  `exists_theorem_2_5_witness`)**: Theorem 2.5 (`\label{Poissonmain}`, `main.tex:383-397`) and
  Remark 2.6 (`\label{conPoisson}`, `main.tex:399-415`).
* **Rademacher Sequence Space (`theorem_2_8`, `theorem_2_8_combined`, `theorem_2_8_exists`,
  `theorem_2_8_tail_transfer`, `exists_theorem_2_8_witness`)**: Theorem 2.8
  (`\label{Theorem:NU_Rademacher}`, `main.tex:504-526`).

## Implementation Notes

* In Theorems 2.2, 2.5, and 2.8 (`main.tex:290, 394, 520`), the prefactor constant `C` depends on
  both `k ∈ ℕ` and the `2k`-th moment bound `M ≥ 𝔼[F^{2k}]`; we record the explicit formulas
  `steinIndicatorDerivMomentConst k M` and `steinIndicatorFactorMomentConst k M`.
* In Theorem 2.2 (`main.tex:287`), absolute continuity of the law of `F` is unnecessary; in
  Theorem 2.5 (`main.tex:390`) and Theorem 2.8 (`main.tex:509`), the auxiliary indicator Sobolev
  assumptions are discharged automatically.
* All real-valued `√(𝔼[(1 - Θ_F)²])` bounds carry explicit `MemLp` integrability hypotheses so
  Bochner's zero-on-non-integrable convention is never exploited.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2409_09439

/-! ### Theorem 2.2 & Remark 2.3: Non-Uniform Berry–Esseen Bounds on Wiener Space -/

/-- **Theorem 2.2 (`\label{Gaussianmain}`, `main.tex:285-291`)**:
for any centered `F ∈ InIsonormalSobolev W P` with `isonormalSteinWeight hW F ∈ L²(P)` and
`∫ ω, F ω ^ (2 * k) ∂P ≤ M`, for every `x : ℝ`,
`|P.real {ω | F ω ≤ x} - Φ(x)| ≤
  (steinIndicatorDerivMomentConst k M / (1 + |x|) ^ k) * √(∫ ω, (1 - Θ_F ω) ^ 2 ∂P)`
(proved without requiring absolute continuity of the law of `F`). -/
theorem theorem_2_2 {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace Ω] {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsIsonormalProcess W P) {F : Lp ℝ 2 P} (hF : InIsonormalSobolev W P F)
    (hmean : ∫ ω, F ω ∂P = 0) (hW2 : MemLp (isonormalSteinWeight hW F) 2 P)
    {k : ℕ} {M : ℝ} (hint : Integrable (fun ω ↦ F ω ^ (2 * k)) P)
    (hM : ∫ ω, F ω ^ (2 * k) ∂P ≤ M) (x : ℝ) :
    |P.real {ω | F ω ≤ x} - cdf (gaussianReal 0 1) x| ≤
      (steinIndicatorDerivMomentConst k M / (1 + |x|) ^ k) *
        Real.sqrt (∫ ω, (1 - isonormalSteinWeight hW F ω) ^ 2 ∂P) := by
  have := hW.isProbabilityMeasure
  have h1w : MemLp (fun ω ↦ 1 - isonormalSteinWeight hW F ω) 2 P := (memLp_const 1).sub hW2
  rw [measureReal_le_sub_cdf_eq_integral_isonormalSteinWeight hW hF hmean x]
  exact abs_integral_le_integral_abs.trans
    (integral_abs_steinIndicatorDeriv_mul_le_of_integral_pow_le
      (Lp.aestronglyMeasurable F).aemeasurable h1w hint hM x)

/-- **Theorem 2.2 Fixed Wiener Chaos Specialization (`\label{Gaussianmain}`, `main.tex:292-296`)**:
for `1 ≤ q` (in particular `2 ≤ q`) and unit-variance `F ∈ isonormalWienerChaos W P q`, Nelson
hypercontractivity gives `∫ F ^ 6 ≤ 5 ^ (3 q)`, yielding the explicit `(1 + |x|)⁻³` fourth-moment
Berry–Esseen bound for all `x : ℝ`. -/
theorem theorem_2_2_wiener_chaos {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace Ω] {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsIsonormalProcess W P) {q : ℕ} (hq : 1 ≤ q) {F : Lp ℝ 2 P}
    (hF : F ∈ isonormalWienerChaos W P q) (hvar : ∫ ω, F ω ^ 2 ∂P = 1) (x : ℝ) :
    |P.real {ω | F ω ≤ x} - cdf (gaussianReal 0 1) x| ≤
      (steinIndicatorDerivMomentConst 3 ((5 : ℝ) ^ (3 * q)) / (1 + |x|) ^ 3) *
        Real.sqrt (((q : ℝ) - 1) / (3 * (q : ℝ)) * (∫ ω, F ω ^ 4 ∂P - 3)) := by
  obtain ⟨_, hW2, hbd⟩ := fourthMoment_steinWeight_variance_le hW hq hF hvar
  have hSob := hW.inIsonormalSobolev_of_mem_isonormalWienerChaos hF
  have hmean := hW.integral_eq_zero_of_mem_isonormalWienerChaos hq hF
  have hint6 : Integrable (fun ω ↦ F ω ^ (2 * 3)) P :=
    integrable_pow_even_of_mem_isonormalWienerChaos hW (by norm_num : 1 ≤ 3) hF
  have hm6 : ∫ ω, F ω ^ (2 * 3) ∂P ≤ (5 : ℝ) ^ (3 * q) := by
    simpa using integral_pow_six_le_of_mem_isonormalWienerChaos hW hF hvar
  have hbase := theorem_2_2 hW hSob hmean hW2 hint6 hm6 x
  exact hbase.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hbd)
    (div_nonneg (steinIndicatorDerivMomentConst_nonneg _ _) (by positivity)))

/-- **Existential Form of Theorem 2.2 on the `q`-th Wiener Chaos (`main.tex:292-296`)**:
for every `q ≥ 2`, there exists `C > 0` depending only on `q` such that every unit-variance
`F ∈ isonormalWienerChaos W P q` satisfies
`|P(F ≤ x) - Φ(x)| ≤ (C / (1 + |x|) ^ 3) * √(((q - 1) / (3 q)) * (𝔼[F ^ 4] - 3))`. -/
theorem theorem_2_2_wiener_chaos_exists {H Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace Ω] {W : H →ₗ[ℝ] (Ω → ℝ)}
    {P : Measure Ω} (hW : IsIsonormalProcess W P) {q : ℕ} (hq : 2 ≤ q) :
    ∃ C > 0, ∀ (F : Lp ℝ 2 P), F ∈ isonormalWienerChaos W P q → ∫ ω, F ω ^ 2 ∂P = 1 →
      ∀ x : ℝ, |P.real {ω | F ω ≤ x} - cdf (gaussianReal 0 1) x| ≤
        (C / (1 + |x|) ^ 3) *
          Real.sqrt (((q : ℝ) - 1) / (3 * (q : ℝ)) * (∫ ω, F ω ^ 4 ∂P - 3)) := by
  let C := steinIndicatorDerivMomentConst 3 ((5 : ℝ) ^ (3 * q)) + 1
  have hC_pos : 0 < C := by
    have := steinIndicatorDerivMomentConst_nonneg 3 ((5 : ℝ) ^ (3 * q))
    dsimp only [C]; linarith
  refine ⟨C, hC_pos, fun F hF hvar x ↦ ?_⟩
  have hbase := theorem_2_2_wiener_chaos hW (by omega : 1 ≤ q) hF hvar x
  have hle : steinIndicatorDerivMomentConst 3 ((5 : ℝ) ^ (3 * q)) / (1 + |x|) ^ 3 ≤
      C / (1 + |x|) ^ 3 :=
    div_le_div_of_nonneg_right (by dsimp only [C]; linarith) (by positivity)
  exact hbase.trans (mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _))

/-- **Remark 2.3 One-Sided Tail Prefactor (`main.tex:299-303`)**:
for `z ≥ 0`, the polynomial prefactor in Theorem 2.2 refines to
`2 * exp (-z ^ 2 / 4) + √(P(F > z / 2))`. -/
theorem remark_2_3_one_sided {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace Ω] {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsIsonormalProcess W P) {F : Lp ℝ 2 P} (hF : InIsonormalSobolev W P F)
    (hmean : ∫ ω, F ω ∂P = 0) (hW2 : MemLp (isonormalSteinWeight hW F) 2 P)
    {z : ℝ} (hz : 0 ≤ z) :
    |P.real {ω | F ω ≤ z} - cdf (gaussianReal 0 1) z| ≤
      (2 * Real.exp (-z ^ 2 / 4) + Real.sqrt (P.real {ω | z / 2 < F ω})) *
        Real.sqrt (∫ ω, (1 - isonormalSteinWeight hW F ω) ^ 2 ∂P) := by
  have := hW.isProbabilityMeasure
  have h1w : MemLp (fun ω ↦ 1 - isonormalSteinWeight hW F ω) 2 P := (memLp_const 1).sub hW2
  rw [measureReal_le_sub_cdf_eq_integral_isonormalSteinWeight hW hF hmean z]
  exact abs_integral_le_integral_abs.trans
    (integral_abs_steinIndicatorDeriv_mul_le_of_nonneg_of_tail_le
      (Lp.aestronglyMeasurable F).aemeasurable h1w hz le_rfl)

/-- **Remark 2.3 Two-Sided Tail Prefactor (`main.tex:299-308`)**:
for all `z : ℝ`, any half-threshold tail bound `P.real {ω | |z| / 2 ≤ |F ω|} ≤ B` yields
`|P(F ≤ z) - Φ(z)| ≤ (2 * exp (-z ^ 2 / 4) + √B) * √(∫ (1 - Θ_F) ^ 2 ∂P)`. -/
theorem remark_2_3_two_sided {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace Ω] {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsIsonormalProcess W P) {F : Lp ℝ 2 P} (hF : InIsonormalSobolev W P F)
    (hmean : ∫ ω, F ω ∂P = 0) (hW2 : MemLp (isonormalSteinWeight hW F) 2 P)
    {B : ℝ} (z : ℝ) (htail : P.real {ω | |z| / 2 ≤ |F ω|} ≤ B) :
    |P.real {ω | F ω ≤ z} - cdf (gaussianReal 0 1) z| ≤
      (2 * Real.exp (-z ^ 2 / 4) + Real.sqrt B) *
        Real.sqrt (∫ ω, (1 - isonormalSteinWeight hW F ω) ^ 2 ∂P) := by
  have := hW.isProbabilityMeasure
  have h1w : MemLp (fun ω ↦ 1 - isonormalSteinWeight hW F ω) 2 P := (memLp_const 1).sub hW2
  rw [measureReal_le_sub_cdf_eq_integral_isonormalSteinWeight hW hF hmean z]
  exact abs_integral_le_integral_abs.trans
    (integral_abs_steinIndicatorDeriv_mul_le_of_tail_le
      (Lp.aestronglyMeasurable F).aemeasurable h1w z htail)

/-- **Remark 2.3 Schulte–Thäle Sub-Weibull Chaos Concentration Transfer (`\eqref{conGauss}`,
`main.tex:304-309`)**:
given a Schulte–Thäle concentration bound `(2.4)` at threshold `|z| / 2` for `F` in the `q`-th
Wiener chaos, combines `fourthMoment_steinWeight_variance_le` with `remark_2_3_two_sided`. -/
theorem remark_2_3_subgamma_chaos {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace Ω] {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsIsonormalProcess W P) {q : ℕ} (hq : 1 ≤ q) {F : Lp ℝ 2 P}
    (hF : F ∈ isonormalWienerChaos W P q) (hvar : ∫ ω, F ω ^ 2 ∂P = 1) {c z : ℝ}
    (htail : P.real {ω | |z| / 2 ≤ |F ω|} ≤
      2 * Real.exp (-(1 / 4) *
        min ((|z| / 2) ^ 2 / (2 : ℝ) ^ ((q : ℝ) / 2)) ((c * (|z| / 2)) ^ ((2 : ℝ) / (q : ℝ))))) :
    |P.real {ω | F ω ≤ z} - cdf (gaussianReal 0 1) z| ≤
      (2 * Real.exp (-z ^ 2 / 4) +
        Real.sqrt (2 * Real.exp (-(1 / 4) *
          min ((|z| / 2) ^ 2 / (2 : ℝ) ^ ((q : ℝ) / 2))
            ((c * (|z| / 2)) ^ ((2 : ℝ) / (q : ℝ)))))) *
        Real.sqrt (((q : ℝ) - 1) / (3 * (q : ℝ)) * (∫ ω, F ω ^ 4 ∂P - 3)) := by
  obtain ⟨_, hW2, hbd⟩ := fourthMoment_steinWeight_variance_le hW hq hF hvar
  have hSob := hW.inIsonormalSobolev_of_mem_isonormalWienerChaos hF
  have hmean := hW.integral_eq_zero_of_mem_isonormalWienerChaos hq hF
  have hbase := remark_2_3_two_sided hW hSob hmean hW2 z htail
  exact hbase.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hbd) (by positivity))

/-! ### Theorem 2.5 & Remark 2.6: Non-Uniform Berry–Esseen Bounds for Poisson Functionals -/

private lemma poisson_first_order_split {X : Type*} [MeasurableSpace X] {Λ : Measure X}
    [SigmaFinite Λ] {F K : Measure X → ℝ} (hF : InPoissonSobolev Λ F)
    (hF0 : ∫ μ, F μ ∂Λ.poissonLaw = 0)
    (hdiv : HasPoissonSkorokhodDiv Λ
      (fun p ↦ addOneDiff F p.1 p.2 * |addOneDiff (poissonPseudoInvOU Λ F) p.1 p.2|) K)
    {c1 c2 : ℝ} (z : ℝ)
    (hd1 : ∫ μ, |steinIndicatorDeriv z (F μ) * (1 - poissonSteinWeight Λ F μ)|
      ∂Λ.poissonLaw ≤ c1)
    (hd_pos : 0 ≤ z → ∫ μ, |steinIndicatorFactor z (F μ) * K μ| ∂Λ.poissonLaw ≤ c2)
    (hd_neg : z ≤ 0 → ∫ μ, |(F μ * steinIndicatorSol z (F μ) -
      (Set.Iic z).indicator (1 : ℝ → ℝ) (F μ)) * K μ| ∂Λ.poissonLaw ≤ c2) :
    |(Λ.poissonLaw).real {μ | F μ ≤ z} - cdf (gaussianReal 0 1) z| ≤ c1 + c2 := by
  let P := Λ.poissonLaw
  have hK_m : MemLp K 2 P := (hasPoissonSkorokhodDiv_iff.mp hdiv).2.2.2.1
  have hKm : Measurable K := (hasPoissonSkorokhodDiv_iff.mp hdiv).2.2.1
  have hint_upper : Integrable (fun μ ↦ steinUpperFactor z (F μ) * K μ) P :=
    ((hK_m.integrable one_le_two).abs.const_mul 2).mono'
      (((measurable_steinUpperFactor z).comp hF.measurable).mul hKm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun μ ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_steinUpperFactor_le_two z (F μ)) (abs_nonneg _))
  have hdecomp := abs_measureReal_le_sub_cdf_le_poisson_stein_decomp hF hF0 hdiv z
  rcases le_or_gt 0 z with hz | hz
  · have hm : Integrable (fun μ ↦ |steinIndicatorFactor z (F μ) * K μ|) P :=
      ((hK_m.integrable one_le_two).abs.const_mul 2).mono'
        (continuous_abs.measurable.comp
          (((measurable_steinIndicatorFactor z).comp hF.measurable).mul hKm)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun μ ↦ by
          rw [Real.norm_eq_abs, abs_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (abs_steinIndicatorFactor_le_two z (F μ))
            (abs_nonneg _))
    exact hdecomp.1.trans (add_le_add hd1
      ((integral_mono hint_upper hm fun μ ↦ by
        rw [steinUpperFactor_eq_steinIndicatorFactor_of_nonneg hz]; exact le_abs_self _).trans
          (hd_pos hz)))
  · have hK_int : Integrable (fun μ ↦ (F μ * steinIndicatorSol z (F μ) -
        (Set.Iic z).indicator (1 : ℝ → ℝ) (F μ)) * K μ) P := by
      rw [show (fun μ ↦ (F μ * steinIndicatorSol z (F μ) -
            (Set.Iic z).indicator (1 : ℝ → ℝ) (F μ)) * K μ) =
          fun μ ↦ steinUpperFactor z (F μ) * K μ - K μ by
        ext μ; rw [steinUpperFactor_eq_sub_indicator_Iic]; ring]
      exact hint_upper.sub (hK_m.integrable one_le_two)
    have hm_abs : Integrable (fun μ ↦ |(F μ * steinIndicatorSol z (F μ) -
        (Set.Iic z).indicator (1 : ℝ → ℝ) (F μ)) * K μ|) P := by
      have hm : Measurable fun w ↦
          w * steinIndicatorSol z w - (Set.Iic z).indicator (1 : ℝ → ℝ) w :=
        (measurable_id.mul (measurable_steinIndicatorSol z)).sub
          (measurable_const.indicator measurableSet_Iic)
      refine ((hK_m.integrable one_le_two).abs.const_mul 2).mono'
        (continuous_abs.measurable.comp ((hm.comp hF.measurable).mul hKm)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun μ ↦ ?_)
      rw [Real.norm_eq_abs, abs_abs, abs_mul]
      refine mul_le_mul_of_nonneg_right ((abs_sub _ _).trans ?_) (abs_nonneg _)
      have hind : |(Set.Iic z).indicator (1 : ℝ → ℝ) (F μ)| ≤ 1 := by
        by_cases h : F μ ≤ z <;> simp [h]
      linarith [abs_mul_steinIndicatorSol_le_one z (F μ)]
    exact hdecomp.2.trans (add_le_add hd1
      ((integral_mono hK_int hm_abs fun _ ↦ le_abs_self _).trans (hd_neg hz.le)))

/-- **Theorem 2.5 (`\label{Poissonmain}`, `main.tex:383-397`, Two-Term Pre-Factor Form)**:
non-uniform Berry–Esseen bound for centered Poisson functionals `F ∈ InPoissonSobolev Λ` under
`∫ μ, F μ ^ (2 * k) ∂Λ.poissonLaw ≤ M` and `1 - poissonSteinWeight Λ F ∈ L²(Λ.poissonLaw)`. -/
theorem theorem_2_5 {X : Type*} [MeasurableSpace X] {Λ : Measure X} [SigmaFinite Λ]
    {F K : Measure X → ℝ} (hF : InPoissonSobolev Λ F) (hF0 : ∫ μ, F μ ∂Λ.poissonLaw = 0)
    (hW : MemLp (fun μ ↦ 1 - poissonSteinWeight Λ F μ) 2 Λ.poissonLaw)
    (hdiv : HasPoissonSkorokhodDiv Λ
      (fun p ↦ addOneDiff F p.1 p.2 * |addOneDiff (poissonPseudoInvOU Λ F) p.1 p.2|) K)
    {k : ℕ} {M : ℝ} (hint : Integrable (fun μ ↦ F μ ^ (2 * k)) Λ.poissonLaw)
    (hM : ∫ μ, F μ ^ (2 * k) ∂Λ.poissonLaw ≤ M) (z : ℝ) :
    |(Λ.poissonLaw).real {μ | F μ ≤ z} - cdf (gaussianReal 0 1) z| ≤
      (steinIndicatorDerivMomentConst k M / (1 + |z|) ^ k) *
          Real.sqrt (∫ μ, (1 - poissonSteinWeight Λ F μ) ^ 2 ∂Λ.poissonLaw) +
        (steinIndicatorFactorMomentConst k M / (1 + |z|) ^ k) *
          Real.sqrt (∫ μ, K μ ^ 2 ∂Λ.poissonLaw) := by
  have hK_m : MemLp K 2 Λ.poissonLaw := (hasPoissonSkorokhodDiv_iff.mp hdiv).2.2.2.1
  exact poisson_first_order_split hF hF0 hdiv z
    (integral_abs_steinIndicatorDeriv_mul_le_of_integral_pow_le
      hF.measurable.aemeasurable hW hint hM z)
    (fun _ ↦ integral_abs_steinIndicatorFactor_mul_le_of_integral_pow_le
      hF.measurable.aemeasurable hK_m hint hM z)
    (fun hz ↦ integral_abs_mul_steinIndicatorSol_sub_indicator_Iic_mul_le_of_integral_pow_le
      hF.measurable.aemeasurable hK_m hint hM hz)

/-- **Theorem 2.5 (`\label{Poissonmain}`, `main.tex:394`, Combined Single-Prefactor Form)**:
combines the two prefactors into `max (steinIndicatorDerivMomentConst k M)
(steinIndicatorFactorMomentConst k M) / (1 + |z|) ^ k`. -/
theorem theorem_2_5_combined {X : Type*} [MeasurableSpace X] {Λ : Measure X} [SigmaFinite Λ]
    {F K : Measure X → ℝ} (hF : InPoissonSobolev Λ F) (hF0 : ∫ μ, F μ ∂Λ.poissonLaw = 0)
    (hW : MemLp (fun μ ↦ 1 - poissonSteinWeight Λ F μ) 2 Λ.poissonLaw)
    (hdiv : HasPoissonSkorokhodDiv Λ
      (fun p ↦ addOneDiff F p.1 p.2 * |addOneDiff (poissonPseudoInvOU Λ F) p.1 p.2|) K)
    {k : ℕ} {M : ℝ} (hint : Integrable (fun μ ↦ F μ ^ (2 * k)) Λ.poissonLaw)
    (hM : ∫ μ, F μ ^ (2 * k) ∂Λ.poissonLaw ≤ M) (z : ℝ) :
    |(Λ.poissonLaw).real {μ | F μ ≤ z} - cdf (gaussianReal 0 1) z| ≤
      (max (steinIndicatorDerivMomentConst k M) (steinIndicatorFactorMomentConst k M) /
          (1 + |z|) ^ k) *
        (Real.sqrt (∫ μ, (1 - poissonSteinWeight Λ F μ) ^ 2 ∂Λ.poissonLaw) +
          Real.sqrt (∫ μ, K μ ^ 2 ∂Λ.poissonLaw)) := by
  have hb := theorem_2_5 hF hF0 hW hdiv hint hM z
  let C := max (steinIndicatorDerivMomentConst k M) (steinIndicatorFactorMomentConst k M)
  have hd : steinIndicatorDerivMomentConst k M / (1 + |z|) ^ k ≤ C / (1 + |z|) ^ k :=
    div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
  have hf : steinIndicatorFactorMomentConst k M / (1 + |z|) ^ k ≤ C / (1 + |z|) ^ k :=
    div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
  refine hb.trans ?_
  calc (steinIndicatorDerivMomentConst k M / (1 + |z|) ^ k) *
          Real.sqrt (∫ μ, (1 - poissonSteinWeight Λ F μ) ^ 2 ∂Λ.poissonLaw) +
        (steinIndicatorFactorMomentConst k M / (1 + |z|) ^ k) *
          Real.sqrt (∫ μ, K μ ^ 2 ∂Λ.poissonLaw)
      ≤ (C / (1 + |z|) ^ k) *
          Real.sqrt (∫ μ, (1 - poissonSteinWeight Λ F μ) ^ 2 ∂Λ.poissonLaw) +
        (C / (1 + |z|) ^ k) *
          Real.sqrt (∫ μ, K μ ^ 2 ∂Λ.poissonLaw) :=
        add_le_add (mul_le_mul_of_nonneg_right hd (Real.sqrt_nonneg _))
          (mul_le_mul_of_nonneg_right hf (Real.sqrt_nonneg _))
    _ = (C / (1 + |z|) ^ k) *
          (Real.sqrt (∫ μ, (1 - poissonSteinWeight Λ F μ) ^ 2 ∂Λ.poissonLaw) +
            Real.sqrt (∫ μ, K μ ^ 2 ∂Λ.poissonLaw)) := by ring

/-- **Remark 2.6 Exponential-Tail Transfer for Poisson Functionals (`\label{conPoisson}`,
`main.tex:399-415`)**:
given any half-threshold tail bound `(Λ.poissonLaw).real {μ | |z| / 2 ≤ |F μ|} ≤ B` (such as
`(2.5)` when available), replaces the polynomial `(1 + |z|)⁻ᵏ` prefactor by
`2 * exp (-z ^ 2 / 4) + √B` and `3 * exp (-z ^ 2 / 4) + 3 * √B`. -/
theorem remark_2_6_tail_transfer {X : Type*} [MeasurableSpace X] {Λ : Measure X} [SigmaFinite Λ]
    {F K : Measure X → ℝ} (hF : InPoissonSobolev Λ F) (hF0 : ∫ μ, F μ ∂Λ.poissonLaw = 0)
    (hW : MemLp (fun μ ↦ 1 - poissonSteinWeight Λ F μ) 2 Λ.poissonLaw)
    (hdiv : HasPoissonSkorokhodDiv Λ
      (fun p ↦ addOneDiff F p.1 p.2 * |addOneDiff (poissonPseudoInvOU Λ F) p.1 p.2|) K)
    {B : ℝ} (z : ℝ) (htail : (Λ.poissonLaw).real {μ | |z| / 2 ≤ |F μ|} ≤ B) :
    |(Λ.poissonLaw).real {μ | F μ ≤ z} - cdf (gaussianReal 0 1) z| ≤
      (2 * Real.exp (-z ^ 2 / 4) + Real.sqrt B) *
          Real.sqrt (∫ μ, (1 - poissonSteinWeight Λ F μ) ^ 2 ∂Λ.poissonLaw) +
        (3 * Real.exp (-z ^ 2 / 4) + 3 * Real.sqrt B) *
          Real.sqrt (∫ μ, K μ ^ 2 ∂Λ.poissonLaw) := by
  have hK_m : MemLp K 2 Λ.poissonLaw := (hasPoissonSkorokhodDiv_iff.mp hdiv).2.2.2.1
  exact poisson_first_order_split hF hF0 hdiv z
    (integral_abs_steinIndicatorDeriv_mul_le_of_tail_le
      hF.measurable.aemeasurable hW z htail)
    (fun _ ↦ integral_abs_steinIndicatorFactor_mul_le_of_tail_le
      hF.measurable.aemeasurable hK_m z htail)
    (fun hz ↦ integral_abs_mul_steinIndicatorSol_sub_indicator_Iic_mul_le_of_tail_le
      hF.measurable.aemeasurable hK_m hz htail)

/-! ### Theorem 2.8: Non-Uniform Berry–Esseen Bounds for Rademacher Functionals -/

/-- **Theorem 2.8 (`\label{Theorem:NU_Rademacher}`, `main.tex:504-526`, Two-Term Pre-Factor
Form)**:
non-uniform Berry–Esseen bound for centered Rademacher functionals `F ∈ InRademacherSobolev p`
under `∫ x, F x ^ (2 * k) ∂(rademacherSeqLaw p) ≤ M` (proved without the redundant Sobolev
assumption `F f_z(F) + 1_{F > z} ∈ D^{1,2}`). -/
theorem theorem_2_8 {p : ℕ → ℝ} (hp : ∀ j, p j ∈ Set.Ioo 0 1) {F K : (ℕ → ℝ) → ℝ}
    (hF : InRademacherSobolev p F) (hF0 : ∫ x, F x ∂(rademacherSeqLaw p) = 0)
    (hW : MemLp (fun x ↦ 1 - rademacherSteinWeight p F x) 2 (rademacherSeqLaw p))
    (hdiv : HasRademacherDiv p
      (fun j x ↦ (Real.sqrt (p j * (1 - p j)))⁻¹ * rademacherGrad p j F x *
        |rademacherGrad p j (rademacherPseudoInvOU p F) x|) K)
    {k : ℕ} {M : ℝ} (hint : Integrable (fun x ↦ F x ^ (2 * k)) (rademacherSeqLaw p))
    (hM : ∫ x, F x ^ (2 * k) ∂(rademacherSeqLaw p) ≤ M) (z : ℝ) :
    |(rademacherSeqLaw p).real {x | F x ≤ z} - cdf (gaussianReal 0 1) z| ≤
      (steinIndicatorDerivMomentConst k M / (1 + |z|) ^ k) *
          Real.sqrt (∫ x, (1 - rademacherSteinWeight p F x) ^ 2 ∂(rademacherSeqLaw p)) +
        (steinIndicatorFactorMomentConst k M / (1 + |z|) ^ k) *
          Real.sqrt (∫ x, K x ^ 2 ∂(rademacherSeqLaw p)) :=
  abs_measureReal_le_sub_cdf_le_rademacher_of_integral_pow_le hp hF hF0 hW hdiv hint hM z

/-- **Theorem 2.8 (`\label{Theorem:NU_Rademacher}`, `main.tex:520-522`, Combined Single-Prefactor
Form)**:
combines the two prefactors into `max (steinIndicatorDerivMomentConst k M)
(steinIndicatorFactorMomentConst k M) / (1 + |z|) ^ k`. -/
theorem theorem_2_8_combined {p : ℕ → ℝ} (hp : ∀ j, p j ∈ Set.Ioo 0 1) {F K : (ℕ → ℝ) → ℝ}
    (hF : InRademacherSobolev p F) (hF0 : ∫ x, F x ∂(rademacherSeqLaw p) = 0)
    (hW : MemLp (fun x ↦ 1 - rademacherSteinWeight p F x) 2 (rademacherSeqLaw p))
    (hdiv : HasRademacherDiv p
      (fun j x ↦ (Real.sqrt (p j * (1 - p j)))⁻¹ * rademacherGrad p j F x *
        |rademacherGrad p j (rademacherPseudoInvOU p F) x|) K)
    {k : ℕ} {M : ℝ} (hint : Integrable (fun x ↦ F x ^ (2 * k)) (rademacherSeqLaw p))
    (hM : ∫ x, F x ^ (2 * k) ∂(rademacherSeqLaw p) ≤ M) (z : ℝ) :
    |(rademacherSeqLaw p).real {x | F x ≤ z} - cdf (gaussianReal 0 1) z| ≤
      (max (steinIndicatorDerivMomentConst k M) (steinIndicatorFactorMomentConst k M) /
          (1 + |z|) ^ k) *
        (Real.sqrt (∫ x, (1 - rademacherSteinWeight p F x) ^ 2 ∂(rademacherSeqLaw p)) +
          Real.sqrt (∫ x, K x ^ 2 ∂(rademacherSeqLaw p))) := by
  have hb := theorem_2_8 hp hF hF0 hW hdiv hint hM z
  let C := max (steinIndicatorDerivMomentConst k M) (steinIndicatorFactorMomentConst k M)
  have hd : steinIndicatorDerivMomentConst k M / (1 + |z|) ^ k ≤ C / (1 + |z|) ^ k :=
    div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
  have hf : steinIndicatorFactorMomentConst k M / (1 + |z|) ^ k ≤ C / (1 + |z|) ^ k :=
    div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
  refine hb.trans ?_
  calc (steinIndicatorDerivMomentConst k M / (1 + |z|) ^ k) *
          Real.sqrt (∫ x, (1 - rademacherSteinWeight p F x) ^ 2 ∂(rademacherSeqLaw p)) +
        (steinIndicatorFactorMomentConst k M / (1 + |z|) ^ k) *
          Real.sqrt (∫ x, K x ^ 2 ∂(rademacherSeqLaw p))
      ≤ (C / (1 + |z|) ^ k) *
          Real.sqrt (∫ x, (1 - rademacherSteinWeight p F x) ^ 2 ∂(rademacherSeqLaw p)) +
        (C / (1 + |z|) ^ k) *
          Real.sqrt (∫ x, K x ^ 2 ∂(rademacherSeqLaw p)) :=
        add_le_add (mul_le_mul_of_nonneg_right hd (Real.sqrt_nonneg _))
          (mul_le_mul_of_nonneg_right hf (Real.sqrt_nonneg _))
    _ = (C / (1 + |z|) ^ k) *
          (Real.sqrt (∫ x, (1 - rademacherSteinWeight p F x) ^ 2 ∂(rademacherSeqLaw p)) +
            Real.sqrt (∫ x, K x ^ 2 ∂(rademacherSeqLaw p))) := by ring

/-- **Exponential-Tail Transfer for Rademacher Functionals**:
replaces the moment-to-polynomial prefactor in Theorem 2.8 by `2 * exp (-z ^ 2 / 4) + √B` and
`3 * exp (-z ^ 2 / 4) + 3 * √B` whenever `(rademacherSeqLaw p).real {x | |z| / 2 ≤ |F x|} ≤ B`.
-/
theorem theorem_2_8_tail_transfer {p : ℕ → ℝ} (hp : ∀ j, p j ∈ Set.Ioo 0 1)
    {F K : (ℕ → ℝ) → ℝ} (hF : InRademacherSobolev p F)
    (hF0 : ∫ x, F x ∂(rademacherSeqLaw p) = 0)
    (hW : MemLp (fun x ↦ 1 - rademacherSteinWeight p F x) 2 (rademacherSeqLaw p))
    (hdiv : HasRademacherDiv p
      (fun j x ↦ (Real.sqrt (p j * (1 - p j)))⁻¹ * rademacherGrad p j F x *
        |rademacherGrad p j (rademacherPseudoInvOU p F) x|) K)
    {B : ℝ} (z : ℝ) (htail : (rademacherSeqLaw p).real {x | |z| / 2 ≤ |F x|} ≤ B) :
    |(rademacherSeqLaw p).real {x | F x ≤ z} - cdf (gaussianReal 0 1) z| ≤
      (2 * Real.exp (-z ^ 2 / 4) + Real.sqrt B) *
          Real.sqrt (∫ x, (1 - rademacherSteinWeight p F x) ^ 2 ∂(rademacherSeqLaw p)) +
        (3 * Real.exp (-z ^ 2 / 4) + 3 * Real.sqrt B) *
          Real.sqrt (∫ x, K x ^ 2 ∂(rademacherSeqLaw p)) :=
  abs_measureReal_le_sub_cdf_le_rademacher_of_tail_le hp hF hF0 hW hdiv z htail

/-- **Existential Form of Theorem 2.2 (`\label{Gaussianmain}`, `main.tex:285-291`)**:
for every `k : ℕ` and `M : ℝ`, there exists `C > 0` such that every centered
`F ∈ InIsonormalSobolev W P` with `isonormalSteinWeight hW F ∈ L²(P)` and
`∫ ω, F ω ^ (2 * k) ∂P ≤ M` satisfies
`|P(F ≤ x) - Φ(x)| ≤ (C / (1 + |x|) ^ k) * √(∫ (1 - Θ_F) ^ 2 ∂P)`. -/
theorem theorem_2_2_exists (k : ℕ) (M : ℝ) :
    ∃ C > 0, ∀ {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [CompleteSpace H] [MeasurableSpace Ω] {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
      (hW : IsIsonormalProcess W P) (F : Lp ℝ 2 P), InIsonormalSobolev W P F →
        ∫ ω, F ω ∂P = 0 → MemLp (isonormalSteinWeight hW F) 2 P →
        Integrable (fun ω ↦ F ω ^ (2 * k)) P → ∫ ω, F ω ^ (2 * k) ∂P ≤ M →
        ∀ x : ℝ, |P.real {ω | F ω ≤ x} - cdf (gaussianReal 0 1) x| ≤
          (C / (1 + |x|) ^ k) *
            Real.sqrt (∫ ω, (1 - isonormalSteinWeight hW F ω) ^ 2 ∂P) := by
  let C := steinIndicatorDerivMomentConst k M + 1
  have hC_pos : 0 < C := by
    have := steinIndicatorDerivMomentConst_nonneg k M
    dsimp only [C]; linarith
  refine ⟨C, hC_pos, fun hW F hF hmean hW2 hint hM x ↦ ?_⟩
  have hbase := theorem_2_2 hW hF hmean hW2 hint hM x
  have hle : steinIndicatorDerivMomentConst k M / (1 + |x|) ^ k ≤ C / (1 + |x|) ^ k :=
    div_le_div_of_nonneg_right (by dsimp only [C]; linarith) (by positivity)
  exact hbase.trans (mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _))

/-- **Joint-Hypothesis Non-Vacuity Witness for Theorem 2.2 (`main.tex:285-291`, under standard
Lean axioms)**:
on `EuclideanSpace ℝ (Fin 2)` under `stdGaussian`, the normalized second-chaos observable
`F = (1 / √2) • H₂(W e₀)` satisfies `InIsonormalSobolev W P F`, `∫ ω, F ω ∂P = 0`,
`∫ ω, F ω ^ 2 ∂P = 1`, `MemLp (isonormalSteinWeight hW F) 2 P`, `Integrable (fun ω ↦ F ω ^ (2 * 2))
P`, `∫ ω, F ω ^ (2 * 2) ∂P = 15`, and `∫ ω, (1 - isonormalSteinWeight hW F ω) ^ 2 ∂P = 2`. -/
theorem exists_theorem_2_2_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let W := stdGaussianLinearObservable E
    let P := stdGaussian E
    let hW := isIsonormalProcess_stdGaussian E
    ∃ F : Lp ℝ 2 P,
      InIsonormalSobolev W P F ∧
      (∫ ω, F ω ∂P = 0) ∧
      (∫ ω, F ω ^ 2 ∂P = 1) ∧
      MemLp (isonormalSteinWeight hW F) 2 P ∧
      Integrable (fun ω ↦ F ω ^ (2 * 2)) P ∧
      (∫ ω, F ω ^ (2 * 2) ∂P = 15) ∧
      (∫ ω, (1 - isonormalSteinWeight hW F ω) ^ 2 ∂P = 2) := by
  let E := EuclideanSpace ℝ (Fin 2)
  let W := stdGaussianLinearObservable E
  let P := stdGaussian E
  let hW := isIsonormalProcess_stdGaussian E
  obtain ⟨F, hF_c2, hmean, hvar, hF4, hW2, hm4, hstein, _⟩ :=
    exists_isonormal_second_chaos_fourth_moment_exact_witness
  have hint4 : Integrable (fun ω ↦ F ω ^ (2 * 2)) P := by
    have hnorm := hF4.integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)
    refine hnorm.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    change ‖F ω‖ ^ 4 = F ω ^ (2 * 2)
    rw [Real.norm_eq_abs, show (2 * 2 : ℕ) = 4 from rfl, show (4 : ℕ) = 2 * 2 from rfl,
      pow_mul, sq_abs, ← pow_mul]
  exact ⟨F, hW.inIsonormalSobolev_of_mem_isonormalWienerChaos hF_c2, hmean, hvar, hW2, hint4,
    hm4, hstein⟩

/-- **Existential Form of Theorem 2.5 (`\label{Poissonmain}`, `main.tex:394`)**:
for every `k : ℕ` and `M : ℝ`, there exists `C > 0` such that every centered Poisson functional
`F ∈ InPoissonSobolev Λ` with `∫ μ, F μ ^ (2 * k) ∂Λ.poissonLaw ≤ M` satisfies the non-uniform
Berry–Esseen bound with prefactor `C / (1 + |z|) ^ k`. -/
theorem theorem_2_5_exists (k : ℕ) (M : ℝ) :
    ∃ C > 0, ∀ {X : Type*} [MeasurableSpace X] {Λ : Measure X} [SigmaFinite Λ]
      (F K : Measure X → ℝ), InPoissonSobolev Λ F → ∫ μ, F μ ∂Λ.poissonLaw = 0 →
      MemLp (fun μ ↦ 1 - poissonSteinWeight Λ F μ) 2 Λ.poissonLaw →
      HasPoissonSkorokhodDiv Λ
        (fun p ↦ addOneDiff F p.1 p.2 * |addOneDiff (poissonPseudoInvOU Λ F) p.1 p.2|) K →
      Integrable (fun μ ↦ F μ ^ (2 * k)) Λ.poissonLaw →
      ∫ μ, F μ ^ (2 * k) ∂Λ.poissonLaw ≤ M →
      ∀ z : ℝ, |(Λ.poissonLaw).real {μ | F μ ≤ z} - cdf (gaussianReal 0 1) z| ≤
        (C / (1 + |z|) ^ k) *
          (Real.sqrt (∫ μ, (1 - poissonSteinWeight Λ F μ) ^ 2 ∂Λ.poissonLaw) +
            Real.sqrt (∫ μ, K μ ^ 2 ∂Λ.poissonLaw)) := by
  let C := max (steinIndicatorDerivMomentConst k M) (steinIndicatorFactorMomentConst k M) + 1
  have hC_pos : 0 < C := by
    have := steinIndicatorDerivMomentConst_nonneg k M
    have hle : steinIndicatorDerivMomentConst k M ≤
        max (steinIndicatorDerivMomentConst k M) (steinIndicatorFactorMomentConst k M) :=
      le_max_left _ _
    dsimp only [C]; linarith
  refine ⟨C, hC_pos, fun F K hF hF0 hW hdiv hint hM z ↦ ?_⟩
  have hbase := theorem_2_5_combined hF hF0 hW hdiv hint hM z
  have hle : max (steinIndicatorDerivMomentConst k M) (steinIndicatorFactorMomentConst k M) /
      (1 + |z|) ^ k ≤ C / (1 + |z|) ^ k :=
    div_le_div_of_nonneg_right (by dsimp only [C]; linarith) (by positivity)
  exact hbase.trans (mul_le_mul_of_nonneg_right hle (by positivity))

/-- **Remark 2.6 One-Sided Tail Prefactor (`main.tex:399-403`)**:
for `0 ≤ z`, the polynomial prefactors in Theorem 2.5 refine to
`2 * exp (-z ^ 2 / 4) + √(P(F > z / 2))` and `3 * exp (-z ^ 2 / 4) + 3 * √(P(F > z / 2))`. -/
theorem remark_2_6_one_sided {X : Type*} [MeasurableSpace X] {Λ : Measure X} [SigmaFinite Λ]
    {F K : Measure X → ℝ} (hF : InPoissonSobolev Λ F) (hF0 : ∫ μ, F μ ∂Λ.poissonLaw = 0)
    (hW : MemLp (fun μ ↦ 1 - poissonSteinWeight Λ F μ) 2 Λ.poissonLaw)
    (hdiv : HasPoissonSkorokhodDiv Λ
      (fun p ↦ addOneDiff F p.1 p.2 * |addOneDiff (poissonPseudoInvOU Λ F) p.1 p.2|) K)
    {z : ℝ} (hz : 0 ≤ z) :
    |(Λ.poissonLaw).real {μ | F μ ≤ z} - cdf (gaussianReal 0 1) z| ≤
      (2 * Real.exp (-z ^ 2 / 4) + Real.sqrt ((Λ.poissonLaw).real {μ | z / 2 < F μ})) *
          Real.sqrt (∫ μ, (1 - poissonSteinWeight Λ F μ) ^ 2 ∂Λ.poissonLaw) +
        (3 * Real.exp (-z ^ 2 / 4) + 3 * Real.sqrt ((Λ.poissonLaw).real {μ | z / 2 < F μ})) *
          Real.sqrt (∫ μ, K μ ^ 2 ∂Λ.poissonLaw) := by
  have hK_m : MemLp K 2 Λ.poissonLaw := (hasPoissonSkorokhodDiv_iff.mp hdiv).2.2.2.1
  have hKm : Measurable K := (hasPoissonSkorokhodDiv_iff.mp hdiv).2.2.1
  have hint_upper : Integrable (fun μ ↦ steinUpperFactor z (F μ) * K μ) Λ.poissonLaw :=
    ((hK_m.integrable one_le_two).abs.const_mul 2).mono'
      (((measurable_steinUpperFactor z).comp hF.measurable).mul hKm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun μ ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_steinUpperFactor_le_two z (F μ)) (abs_nonneg _))
  have hm : Integrable (fun μ ↦ |steinIndicatorFactor z (F μ) * K μ|) Λ.poissonLaw :=
    ((hK_m.integrable one_le_two).abs.const_mul 2).mono'
      (continuous_abs.measurable.comp
        (((measurable_steinIndicatorFactor z).comp hF.measurable).mul hKm)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun μ ↦ by
        rw [Real.norm_eq_abs, abs_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_steinIndicatorFactor_le_two z (F μ))
          (abs_nonneg _))
  have hd1 := integral_abs_steinIndicatorDeriv_mul_le_of_nonneg_of_tail_le
    hF.measurable.aemeasurable hW hz le_rfl
  have hd2 := integral_abs_steinIndicatorFactor_mul_le_of_nonneg_of_tail_le
    hF.measurable.aemeasurable hK_m hz le_rfl
  exact (abs_measureReal_le_sub_cdf_le_poisson_stein_decomp hF hF0 hdiv z).1.trans
    (add_le_add hd1
      ((integral_mono hint_upper hm fun μ ↦ by
        rw [steinUpperFactor_eq_steinIndicatorFactor_of_nonneg hz]; exact le_abs_self _).trans hd2))

/-- **Remark 2.6 Schulte–Thäle Poisson Chaos Concentration Transfer (`\eqref{conPoisson}`,
`main.tex:404-410`)**:
given a Schulte–Thäle concentration bound `(2.5)` at threshold `|z| / 2` for a Poisson functional
`F`, instantiates `remark_2_6_tail_transfer` to obtain an exponential-type Berry–Esseen bound. -/
theorem remark_2_6_subgamma {X : Type*} [MeasurableSpace X] {Λ : Measure X} [SigmaFinite Λ]
    {F K : Measure X → ℝ} (hF : InPoissonSobolev Λ F) (hF0 : ∫ μ, F μ ∂Λ.poissonLaw = 0)
    (hW : MemLp (fun μ ↦ 1 - poissonSteinWeight Λ F μ) 2 Λ.poissonLaw)
    (hdiv : HasPoissonSkorokhodDiv Λ
      (fun p ↦ addOneDiff F p.1 p.2 * |addOneDiff (poissonPseudoInvOU Λ F) p.1 p.2|) K)
    {q : ℕ} {c z : ℝ}
    (htail : (Λ.poissonLaw).real {μ | |z| / 2 ≤ |F μ|} ≤
      2 * Real.exp (-(1 / 4) *
        min ((|z| / 2) ^ 2 / (2 : ℝ) ^ q) ((c * (|z| / 2)) ^ ((1 : ℝ) / (q : ℝ))))) :
    |(Λ.poissonLaw).real {μ | F μ ≤ z} - cdf (gaussianReal 0 1) z| ≤
      (2 * Real.exp (-z ^ 2 / 4) +
        Real.sqrt (2 * Real.exp (-(1 / 4) *
          min ((|z| / 2) ^ 2 / (2 : ℝ) ^ q) ((c * (|z| / 2)) ^ ((1 : ℝ) / (q : ℝ)))))) *
        Real.sqrt (∫ μ, (1 - poissonSteinWeight Λ F μ) ^ 2 ∂Λ.poissonLaw) +
      (3 * Real.exp (-z ^ 2 / 4) +
        3 * Real.sqrt (2 * Real.exp (-(1 / 4) *
          min ((|z| / 2) ^ 2 / (2 : ℝ) ^ q) ((c * (|z| / 2)) ^ ((1 : ℝ) / (q : ℝ)))))) *
        Real.sqrt (∫ μ, K μ ^ 2 ∂Λ.poissonLaw) :=
  remark_2_6_tail_transfer hF hF0 hW hdiv z htail

/-- **Joint-Hypothesis Non-Vacuity Witness for Theorem 2.5 (`main.tex:383-397`)**:
on `Λ = volume.restrict (Icc (0 : ℝ) 1)`, the centered unit-rate Poisson count
`F μ = (∫ x, (Icc (0 : ℝ) 1).indicator 1 x ∂μ) - 1` with `K = F`, `k = 1`, and `M = 1` satisfies
all hypotheses of `theorem_2_5`. -/
theorem exists_theorem_2_5_witness :
    let Λ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    let F : Measure ℝ → ℝ := fun μ ↦ (∫ x, (Icc (0 : ℝ) 1).indicator 1 x ∂μ) - 1
    InPoissonSobolev Λ F ∧
      ∫ μ, F μ ∂Λ.poissonLaw = 0 ∧
      MemLp (fun μ ↦ 1 - poissonSteinWeight Λ F μ) 2 Λ.poissonLaw ∧
      HasPoissonSkorokhodDiv Λ
        (fun p ↦ addOneDiff F p.1 p.2 * |addOneDiff (poissonPseudoInvOU Λ F) p.1 p.2|) F ∧
      Integrable (fun μ ↦ F μ ^ (2 * 1)) Λ.poissonLaw ∧
      ∫ μ, F μ ^ (2 * 1) ∂Λ.poissonLaw ≤ 1 := by
  intro Λ F
  obtain ⟨hF, hF0, hVar, _, hw_ae, hdiv, _, _⟩ := exists_poisson_malliavin_stein_witness_real
  have hW : MemLp (fun μ ↦ 1 - poissonSteinWeight Λ F μ) 2 Λ.poissonLaw := by
    refine (MemLp.zero (p := 2) (μ := Λ.poissonLaw)).ae_eq ?_
    filter_upwards [hw_ae] with μ hμ
    change (0 : ℝ) = 1 - poissonSteinWeight Λ F μ
    rw [hμ, sub_self]
  have hint : Integrable (fun μ ↦ F μ ^ (2 * 1)) Λ.poissonLaw := by
    dsimp only [Λ, F]
    rw [mul_one]
    exact hF.memLp.integrable_sq
  have hM : ∫ μ, F μ ^ (2 * 1) ∂Λ.poissonLaw ≤ 1 := by
    have hsq : ∫ μ, F μ ^ 2 ∂Λ.poissonLaw = 1 := by
      dsimp only [Λ, F]
      have hv := variance_eq_sub hF.memLp
      rw [hVar, hF0] at hv
      dsimp only [Pi.pow_apply] at hv
      linarith
    rw [mul_one]
    exact hsq.le
  exact ⟨hF, hF0, hW, hdiv, hint, hM⟩

/-- **Existential Form of Theorem 2.8 (`\label{Theorem:NU_Rademacher}`, `main.tex:520-522`)**:
for every `k : ℕ` and `M : ℝ`, there exists `C > 0` such that every centered Rademacher functional
`F ∈ InRademacherSobolev p` with `∫ x, F x ^ (2 * k) ∂(rademacherSeqLaw p) ≤ M` satisfies the
non-uniform Berry–Esseen bound with prefactor `C / (1 + |z|) ^ k`. -/
theorem theorem_2_8_exists (k : ℕ) (M : ℝ) :
    ∃ C > 0, ∀ {p : ℕ → ℝ}, (∀ j, p j ∈ Set.Ioo 0 1) →
      ∀ (F K : (ℕ → ℝ) → ℝ), InRademacherSobolev p F →
        ∫ x, F x ∂(rademacherSeqLaw p) = 0 →
        MemLp (fun x ↦ 1 - rademacherSteinWeight p F x) 2 (rademacherSeqLaw p) →
        HasRademacherDiv p
          (fun j x ↦ (Real.sqrt (p j * (1 - p j)))⁻¹ * rademacherGrad p j F x *
            |rademacherGrad p j (rademacherPseudoInvOU p F) x|) K →
        Integrable (fun x ↦ F x ^ (2 * k)) (rademacherSeqLaw p) →
        ∫ x, F x ^ (2 * k) ∂(rademacherSeqLaw p) ≤ M →
        ∀ z : ℝ, |(rademacherSeqLaw p).real {x | F x ≤ z} - cdf (gaussianReal 0 1) z| ≤
          (C / (1 + |z|) ^ k) *
            (Real.sqrt (∫ x, (1 - rademacherSteinWeight p F x) ^ 2 ∂(rademacherSeqLaw p)) +
              Real.sqrt (∫ x, K x ^ 2 ∂(rademacherSeqLaw p))) := by
  let C := max (steinIndicatorDerivMomentConst k M) (steinIndicatorFactorMomentConst k M) + 1
  have hC_pos : 0 < C := by
    have := steinIndicatorDerivMomentConst_nonneg k M
    have hle : steinIndicatorDerivMomentConst k M ≤
        max (steinIndicatorDerivMomentConst k M) (steinIndicatorFactorMomentConst k M) :=
      le_max_left _ _
    dsimp only [C]; linarith
  refine ⟨C, hC_pos, fun hp F K hF hF0 hW hdiv hint hM z ↦ ?_⟩
  have hbase := theorem_2_8_combined hp hF hF0 hW hdiv hint hM z
  have hle : max (steinIndicatorDerivMomentConst k M) (steinIndicatorFactorMomentConst k M) /
      (1 + |z|) ^ k ≤ C / (1 + |z|) ^ k :=
    div_le_div_of_nonneg_right (by dsimp only [C]; linarith) (by positivity)
  exact hbase.trans (mul_le_mul_of_nonneg_right hle (by positivity))

/-- **Joint-Hypothesis Non-Vacuity Witness for Theorem 2.8 (`main.tex:504-526`)**:
for `p ≡ 1 / 2` and `F = rademacherStdCoord p 0`, `F ^ (2 * k) = 1` almost everywhere under
`rademacherSeqLaw p`, so `F` satisfies all hypotheses of `theorem_2_8` across every `k : ℕ` with
`M = 1`. -/
theorem exists_theorem_2_8_witness :
    let p : ℕ → ℝ := fun _ ↦ 1 / 2
    let F : (ℕ → ℝ) → ℝ := rademacherStdCoord p 0
    let K : (ℕ → ℝ) → ℝ := rademacherDiv p (fun j x ↦
      (Real.sqrt (p j * (1 - p j)))⁻¹ * rademacherGrad p j F x *
        |rademacherGrad p j (rademacherPseudoInvOU p F) x|)
    (∀ j, p j ∈ Set.Ioo 0 1) ∧
      InRademacherSobolev p F ∧
      ∫ x, F x ∂(rademacherSeqLaw p) = 0 ∧
      MemLp (fun x ↦ 1 - rademacherSteinWeight p F x) 2 (rademacherSeqLaw p) ∧
      HasRademacherDiv p
        (fun j x ↦ (Real.sqrt (p j * (1 - p j)))⁻¹ * rademacherGrad p j F x *
          |rademacherGrad p j (rademacherPseudoInvOU p F) x|) K ∧
      ∀ k : ℕ, Integrable (fun x ↦ F x ^ (2 * k)) (rademacherSeqLaw p) ∧
        ∫ x, F x ^ (2 * k) ∂(rademacherSeqLaw p) ≤ 1 := by
  dsimp only
  let p : ℕ → ℝ := fun _ ↦ 1 / 2
  let F : (ℕ → ℝ) → ℝ := rademacherStdCoord p 0
  let K : (ℕ → ℝ) → ℝ := rademacherDiv p (fun j x ↦
    (Real.sqrt (p j * (1 - p j)))⁻¹ * rademacherGrad p j F x *
      |rademacherGrad p j (rademacherPseudoInvOU p F) x|)
  obtain ⟨hp, hF, hmean, _, _, _, _, _, _, _, _, _, _, _, heLpW, _, hdiv, _, _, _, _⟩ :=
    rademacherSecondOrder_stdCoord_witness
  have : IsProbabilityMeasure (rademacherSeqLaw p) :=
    isProbabilityMeasure_rademacherSeqMeasure_of_mem_Ioo hp
  have hW : MemLp (fun x ↦ 1 - rademacherSteinWeight p F x) 2 (rademacherSeqLaw p) := by
    rw [MemLp, heLpW]
    exact ENNReal.zero_lt_top
  have hae_sq : (fun x ↦ F x ^ 2) =ᵐ[rademacherSeqLaw p] fun _ ↦ (1 : ℝ) := by
    have hcoord := ae_coord_eq_one_or_neg_one_rademacherSeqMeasure
      (fun i ↦ ⟨(hp i).1.le, (hp i).2.le⟩) 0
    filter_upwards [hcoord] with x hx
    have hFx : F x = x 0 := by
      dsimp only [F]
      rw [rademacherStdCoord_apply]
      have hden : 2 * Real.sqrt ((1 - p 0) * p 0) = 1 := by
        rw [show (1 - p 0) * p 0 = (1 / 2 : ℝ) ^ 2 by norm_num [p],
          Real.sqrt_sq (by norm_num)]
        norm_num
      rw [hden]; norm_num [p]
    rcases hx with hx1 | hx1 <;> simp [hFx, hx1]
  refine ⟨hp, hF, hmean, hW, hdiv, fun k ↦ ?_⟩
  have hae_pow : (fun x ↦ F x ^ (2 * k)) =ᵐ[rademacherSeqLaw p] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hae_sq] with x hx
    rw [pow_mul, hx, one_pow]
  refine ⟨(integrable_const (1 : ℝ)).congr hae_pow.symm, ?_⟩
  rw [integral_congr_ae hae_pow, integral_const, probReal_univ, one_smul]

end Papers.arxiv_2409_09439

end
