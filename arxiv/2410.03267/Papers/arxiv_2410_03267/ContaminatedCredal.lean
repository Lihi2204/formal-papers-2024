module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michele Caprio, "Optimal Transport for
   $ε$-Contaminated Credal Sets: To the Memory of Sayan Mukherjee", arXiv:2410.03267 (v3),
   https://arxiv.org/abs/2410.03267. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03267.LowerProbability

import Mathlib.MeasureTheory.Integral.Layercake

/-!
# $\epsilon$-Contaminated Credal Sets and Their Lower Envelopes

Formalizes Section 3 (`\eqref{contam-def}` through `\label{equality-cores}`) and Appendix A of
Michele Caprio, *Optimal Transport for $\epsilon$-Contaminated Credal Sets: To the Memory of
Sayan Mukherjee* (`arXiv:2410.03267v3`):

1. **$\epsilon$-contaminated credal sets** (`\eqref{contam-def}`): `epsContamSet P ε`, convexity,
   and nonemptiness.
2. **Properties of $\epsilon$-contaminated credal sets** (Lemma 6):
   - Lower envelope `sInf_epsContamSet_eq_epsContamLowerEnvelope` (`\eqref{first_lp}`).
   - Core characterization `epsContamSet_eq_core_epsContamLowerEnvelope` (`\eqref{eq_imp}`).
   - Weak*-noncompactness of countably additive $\epsilon$-contaminations on `ℕ` at `ε = 1`
     (`not_exists_tendsto_diracCharge_nat`, Section 3 remark).
3. **Coincidence of cores** (Lemma 7):
   `core_epsContamLowerEnvelope_eq_core_epsContamScaledLowerProb`, showing that the incoherent
   scaled lower probability `(1 - ε) P` (`\eqref{second_lp}`) has the exact same core as the
   coherent lower envelope `\underline{P}'`.
4. **Choquet integrals under $\epsilon$-contamination** (Section 3 & Appendix A):
   `choquetIntegral_epsContamScaledLowerProb_eq` and
   `choquetIntegral_epsContamLowerEnvelope_bounded`.
-/

namespace Papers.arxiv_2410_03267

open Function MeasureTheory Set Filter Topology
open scoped ENNReal

public section

variable {X : Type*} [MeasurableSpace X]

/-- The **$\epsilon$-contaminated credal set** `\mathcal{P}_\epsilon` around a countably
additive probability measure `P` (`\eqref{contam-def}`):
`\mathcal{P}_\epsilon = \{\Pi \in \Delta^{\mathrm{fa}}_{\mathcal{X}} : \Pi(A) = (1 - \epsilon)P(A)
+ \epsilon R(A) \text{ for some } R \in \Delta^{\mathrm{fa}}_{\mathcal{X}} \text{ and all }
A \in \mathcal{F}\}`. -/
def epsContamSet (P : Measure X) (ε : ℝ) : Set (BoundedCharge X) :=
  {μ : BoundedCharge X | IsFinitelyAdditiveProbCharge μ ∧
    ∃ R : BoundedCharge X, IsFinitelyAdditiveProbCharge R ∧
      ∀ A : Set X, MeasurableSet A → μ A = (1 - ε) * P.real A + ε * R A}

/-- Definitional characterization of membership in `epsContamSet`. -/
theorem mem_epsContamSet_iff {P : Measure X} {ε : ℝ} {μ : BoundedCharge X} :
    μ ∈ epsContamSet P ε ↔ IsFinitelyAdditiveProbCharge μ ∧
      ∃ R : BoundedCharge X, IsFinitelyAdditiveProbCharge R ∧
        ∀ A : Set X, MeasurableSet A → μ A = (1 - ε) * P.real A + ε * R A := by
  rfl

/-- `BoundedCharge.ofMeasure P` always belongs to `epsContamSet P ε`. -/
theorem ofMeasure_mem_epsContamSet (P : Measure X) [IsProbabilityMeasure P] (ε : ℝ) :
    BoundedCharge.ofMeasure P ∈ epsContamSet P ε := by
  refine ⟨isFinitelyAdditiveProbCharge_ofMeasure P, BoundedCharge.ofMeasure P,
    isFinitelyAdditiveProbCharge_ofMeasure P, fun A hA ↦ ?_⟩
  rw [BoundedCharge.ofMeasure_apply P hA, Measure.real]
  ring

/-- `epsContamSet P ε` is nonempty whenever `P` is a probability measure. -/
theorem epsContamSet_nonempty (P : Measure X) [IsProbabilityMeasure P] (ε : ℝ) :
    (epsContamSet P ε).Nonempty :=
  ⟨BoundedCharge.ofMeasure P, ofMeasure_mem_epsContamSet P ε⟩

private lemma isFinitelyAdditiveProbCharge_combo {μ₁ μ₂ : BoundedCharge X}
    (h₁ : IsFinitelyAdditiveProbCharge μ₁) (h₂ : IsFinitelyAdditiveProbCharge μ₂)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsFinitelyAdditiveProbCharge (a • μ₁ + b • μ₂) := by
  rw [isFinitelyAdditiveProbCharge_iff] at h₁ h₂ ⊢
  refine ⟨add_nonneg (smul_nonneg ha h₁.1) (smul_nonneg hb h₂.1), ?_⟩
  simp only [add_apply, smul_apply, smul_eq_mul, h₁.2, h₂.2]
  linarith

/-- `epsContamSet P ε` is convex. -/
theorem convex_epsContamSet (P : Measure X) (ε : ℝ) :
    Convex ℝ (epsContamSet P ε) := by
  intro μ₁ hμ₁ μ₂ hμ₂ a b ha hb hab
  rcases hμ₁ with ⟨hfa₁, R₁, hR₁, h₁⟩
  rcases hμ₂ with ⟨hfa₂, R₂, hR₂, h₂⟩
  refine ⟨isFinitelyAdditiveProbCharge_combo hfa₁ hfa₂ ha hb hab,
    a • R₁ + b • R₂, isFinitelyAdditiveProbCharge_combo hR₁ hR₂ ha hb hab, fun A hA ↦ ?_⟩
  simp only [add_apply, smul_apply, smul_eq_mul, h₁ A hA, h₂ A hA]
  calc
    a * ((1 - ε) * P.real A + ε * R₁ A) + b * ((1 - ε) * P.real A + ε * R₂ A)
        = (a + b) * ((1 - ε) * P.real A) + ε * (a * R₁ A + b * R₂ A) := by ring
    _ = (1 - ε) * P.real A + ε * (a * R₁ A + b * R₂ A) := by rw [hab, one_mul]

/-- The coherent lower envelope `\underline{P}'` of `\mathcal{P}_\epsilon` (`\eqref{first_lp}`):
`\underline{P}'(A) = (1 - \epsilon)P(A)` for `A \neq \mathcal{X}` and `\underline{P}'(\mathcal{X})
= 1`. -/
noncomputable def epsContamLowerEnvelope (P : Measure X) (ε : ℝ) (A : Set X) : ℝ := by
  classical
  exact if A = Set.univ then 1 else (1 - ε) * P.real A

@[simp]
theorem epsContamLowerEnvelope_univ (P : Measure X) (ε : ℝ) :
    epsContamLowerEnvelope P ε Set.univ = 1 := by
  classical
  simp [epsContamLowerEnvelope]

theorem epsContamLowerEnvelope_of_ne_univ (P : Measure X) (ε : ℝ) {A : Set X}
    (hA : A ≠ Set.univ) :
    epsContamLowerEnvelope P ε A = (1 - ε) * P.real A := by
  classical
  simp [epsContamLowerEnvelope, hA]

@[simp]
theorem epsContamLowerEnvelope_empty (P : Measure X) (ε : ℝ) [Nonempty X] :
    epsContamLowerEnvelope P ε ∅ = 0 := by
  rw [epsContamLowerEnvelope_of_ne_univ P ε Set.empty_ne_univ]
  simp

/-- The unnormalized (incoherent) scaled lower probability `\underline{P}(A) = (1 - \epsilon)P(A)`
(`\eqref{second_lp}`). -/
def epsContamScaledLowerProb (P : Measure X) (ε : ℝ) (A : Set X) : ℝ :=
  (1 - ε) * P.real A

/-- Definitional unfolding of `epsContamScaledLowerProb`. -/
theorem epsContamScaledLowerProb_def (P : Measure X) (ε : ℝ) (A : Set X) :
    epsContamScaledLowerProb P ε A = (1 - ε) * P.real A := by
  rfl

@[simp]
theorem epsContamScaledLowerProb_univ (P : Measure X) [IsProbabilityMeasure P] (ε : ℝ) :
    epsContamScaledLowerProb P ε Set.univ = 1 - ε := by
  simp [epsContamScaledLowerProb]

@[simp]
theorem epsContamScaledLowerProb_empty (P : Measure X) (ε : ℝ) :
    epsContamScaledLowerProb P ε ∅ = 0 := by
  simp [epsContamScaledLowerProb]

/-- Monotonicity of `epsContamScaledLowerProb P ε` when `ε ≤ 1` and `[IsFiniteMeasure P]`. -/
theorem epsContamScaledLowerProb_mono (P : Measure X) [IsFiniteMeasure P]
    {ε : ℝ} (hε₁ : ε ≤ 1) {A B : Set X} (hAB : A ⊆ B) :
    epsContamScaledLowerProb P ε A ≤ epsContamScaledLowerProb P ε B := by
  unfold epsContamScaledLowerProb
  exact mul_le_mul_of_nonneg_left (measureReal_mono hAB) (sub_nonneg.2 hε₁)

/-- `range (epsContamScaledLowerProb P ε)` is bounded above when `[IsFiniteMeasure P]` and
`ε ≤ 1`. -/
theorem bddAbove_range_epsContamScaledLowerProb (P : Measure X) [IsFiniteMeasure P]
    {ε : ℝ} (hε₁ : ε ≤ 1) :
    BddAbove (range (epsContamScaledLowerProb P ε)) := by
  refine ⟨(1 - ε) * P.real Set.univ, ?_⟩
  rintro _ ⟨A, rfl⟩
  exact epsContamScaledLowerProb_mono P hε₁ (subset_univ A)

/-- **Properties of $\epsilon$-Contaminated Credal Sets, Part 1** (Lemma 6,
`\eqref{first_lp}`): the pointwise infimum of `\Pi(A)` over `\Pi \in \mathcal{P}_\epsilon` equals
`\underline{P}'(A)`. -/
theorem sInf_epsContamSet_eq_epsContamLowerEnvelope (P : Measure X) [IsProbabilityMeasure P]
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) {A : Set X} (hA : MeasurableSet A) :
    sInf ((fun μ : BoundedCharge X ↦ μ A) '' epsContamSet P ε) =
      epsContamLowerEnvelope P ε A := by
  by_cases hAu : A = Set.univ
  · subst hAu
    rw [epsContamLowerEnvelope_univ]
    have himg : ((fun μ : BoundedCharge X ↦ μ Set.univ) '' epsContamSet P ε) = {1} := by
      ext y
      simp only [mem_image, mem_singleton_iff]
      constructor
      · rintro ⟨μ, hμ, rfl⟩
        exact (isFinitelyAdditiveProbCharge_iff.1 hμ.1).2
      · rintro rfl
        exact ⟨BoundedCharge.ofMeasure P, ofMeasure_mem_epsContamSet P ε,
          (isFinitelyAdditiveProbCharge_iff.1 (isFinitelyAdditiveProbCharge_ofMeasure P)).2⟩
    rw [himg, csInf_singleton]
  · rw [epsContamLowerEnvelope_of_ne_univ P ε hAu]
    obtain ⟨x₀, hx₀⟩ := Set.nonempty_compl.2 hAu
    let R₀ : BoundedCharge X := BoundedCharge.dirac x₀
    let μ₀ : BoundedCharge X := (1 - ε) • BoundedCharge.ofMeasure P + ε • R₀
    have hμ₀_mem : μ₀ ∈ epsContamSet P ε := by
      have hfa : IsFinitelyAdditiveProbCharge μ₀ :=
        isFinitelyAdditiveProbCharge_combo (isFinitelyAdditiveProbCharge_ofMeasure P)
          (isFinitelyAdditiveProbCharge_dirac x₀) (sub_nonneg.2 hε₁) hε₀ (sub_add_cancel 1 ε)
      refine ⟨hfa, R₀, isFinitelyAdditiveProbCharge_dirac x₀, fun B hB ↦ ?_⟩
      simp only [μ₀, R₀, add_apply, smul_apply, smul_eq_mul,
        BoundedCharge.ofMeasure_apply P hB, Measure.real]
    have hμ₀_val : μ₀ A = (1 - ε) * P.real A := by
      have hx₀_not : x₀ ∉ A := hx₀
      simp only [μ₀, R₀, add_apply, smul_apply, smul_eq_mul,
        BoundedCharge.ofMeasure_apply P hA, Measure.real,
        BoundedCharge.dirac_apply_of_notMem x₀ hx₀_not, mul_zero, add_zero]
    have hlb : ∀ μ ∈ epsContamSet P ε, (1 - ε) * P.real A ≤ μ A := by
      rintro μ ⟨_, R, hR, hμ⟩
      rw [hμ A hA]
      have hR0 : 0 ≤ R A := BoundedCharge.nonneg_apply (isFinitelyAdditiveProbCharge_iff.1 hR).1 A
      linarith [mul_nonneg hε₀ hR0]
    refine le_antisymm ?_ ?_
    · exact csInf_le ⟨(1 - ε) * P.real A, by rintro _ ⟨μ, hμ, rfl⟩; exact hlb μ hμ⟩
        ⟨μ₀, hμ₀_mem, hμ₀_val⟩
    · refine le_csInf ⟨μ₀ A, μ₀, hμ₀_mem, rfl⟩ ?_
      rintro _ ⟨μ, hμ, rfl⟩
      exact hlb μ hμ

/-- **Properties of $\epsilon$-Contaminated Credal Sets, Part 2** (Lemma 6,
`\eqref{eq_imp}`): `\mathcal{P}_\epsilon` coincides with the finitely additive core
`\mathcal{M}(\underline{P}')`. -/
theorem epsContamSet_eq_core_epsContamLowerEnvelope (P : Measure X) [IsProbabilityMeasure P]
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    epsContamSet P ε = core (epsContamLowerEnvelope P ε) := by
  ext μ
  simp only [mem_epsContamSet_iff, mem_core_iff]
  constructor
  · rintro ⟨hfa, R, hR, hμ⟩
    refine ⟨hfa, fun A hA ↦ ?_⟩
    by_cases hAu : A = Set.univ
    · subst hAu
      rw [epsContamLowerEnvelope_univ, (isFinitelyAdditiveProbCharge_iff.1 hfa).2]
    · rw [epsContamLowerEnvelope_of_ne_univ P ε hAu, hμ A hA]
      have hR0 : 0 ≤ R A := BoundedCharge.nonneg_apply (isFinitelyAdditiveProbCharge_iff.1 hR).1 A
      linarith [mul_nonneg hε₀ hR0]
  · rintro ⟨hfa, hdom⟩
    have hfa_u : μ Set.univ = 1 := (isFinitelyAdditiveProbCharge_iff.1 hfa).2
    rcases eq_or_lt_of_le hε₀ with rfl | hε_pos
    · refine ⟨hfa, BoundedCharge.ofMeasure P, isFinitelyAdditiveProbCharge_ofMeasure P,
        fun A hA ↦ ?_⟩
      simp only [sub_zero, one_mul, zero_mul, add_zero]
      by_cases hAu : A = Set.univ
      · subst hAu
        simp [hfa_u]
      · have hle : P.real A ≤ μ A := by
          have := hdom A hA
          rwa [epsContamLowerEnvelope_of_ne_univ P 0 hAu, sub_zero, one_mul] at this
        have hge : μ A ≤ P.real A := by
          by_cases hAc_u : Aᶜ = Set.univ
          · have hA_emp : A = ∅ := compl_univ_iff.1 hAc_u
            subst hA_emp
            simp
          · have hAc := hdom Aᶜ hA.compl
            rw [epsContamLowerEnvelope_of_ne_univ P 0 hAc_u, sub_zero, one_mul] at hAc
            have hμ_compl : μ Aᶜ = 1 - μ A := by
              rw [BoundedCharge.apply_compl μ hA, hfa_u]
            have hP_compl : P.real Aᶜ = 1 - P.real A := by
              rw [measureReal_compl hA, probReal_univ]
            linarith
        exact le_antisymm hge hle
    · let R : BoundedCharge X := ε⁻¹ • (μ - (1 - ε) • BoundedCharge.ofMeasure P)
      have hR : IsFinitelyAdditiveProbCharge R := by
        rw [isFinitelyAdditiveProbCharge_iff]
        refine ⟨BoundedCharge.nonneg_iff.2 fun A hA ↦ ?_, ?_⟩
        · simp only [R, smul_apply, sub_apply, smul_eq_mul,
            BoundedCharge.ofMeasure_apply P hA, Measure.real]
          refine mul_nonneg (inv_nonneg.2 hε₀) ?_
          by_cases hAu : A = Set.univ
          · subst hAu
            rw [hfa_u, ← Measure.real, probReal_univ]
            linarith
          · have hA_dom := hdom A hA
            rw [epsContamLowerEnvelope_of_ne_univ P ε hAu, Measure.real] at hA_dom
            linarith
        · simp only [R, smul_apply, sub_apply, smul_eq_mul, hfa_u,
            BoundedCharge.ofMeasure_apply P MeasurableSet.univ, probReal_univ]
          field_simp [hε_pos.ne']
          ring
      refine ⟨hfa, R, hR, fun A hA ↦ ?_⟩
      simp only [R, smul_apply, sub_apply, smul_eq_mul,
        BoundedCharge.ofMeasure_apply P hA, Measure.real]
      field_simp [hε_pos.ne']
      ring

/-- **Weak*-noncompactness of countably additive $\epsilon$-contaminations** (Section 3 remark,
Walley's escaping-Dirac example on `ℕ` at `ε = 1`): every Dirac charge `\delta_n` belongs to
`\mathcal{P}_1`, yet no subsequence converges setwise to a countably additive probability charge
on `ℕ`. -/
theorem not_exists_tendsto_diracCharge_nat (P : Measure ℕ) :
    (∀ n : ℕ, BoundedCharge.dirac n ∈ epsContamSet P 1) ∧
    ¬ ∃ (μ₀ : BoundedCharge ℕ) (φ : ℕ → ℕ),
      IsFinitelyAdditiveProbCharge μ₀ ∧ μ₀.IsCountablyAdditive ∧ StrictMono φ ∧
        ∀ A : Set ℕ, Tendsto (fun k ↦ BoundedCharge.dirac (φ k) A) atTop (𝓝 (μ₀ A)) := by
  refine ⟨fun n ↦ ?_, ?_⟩
  · refine ⟨isFinitelyAdditiveProbCharge_dirac n, BoundedCharge.dirac n,
      isFinitelyAdditiveProbCharge_dirac n, fun A _ ↦ by ring⟩
  · rintro ⟨μ₀, φ, hfa₀, hca₀, hφ, hlim⟩
    have hsingle : ∀ n : ℕ, μ₀ {n} = 0 := by
      intro n
      have hev : (fun k ↦ (0 : ℝ)) =ᶠ[atTop] fun k ↦ BoundedCharge.dirac (φ k) {n} := by
        have hlt : ∀ᶠ k in atTop, n < φ k :=
          (hφ.tendsto_atTop).eventually (eventually_gt_atTop n)
        filter_upwards [hlt] with k hk
        exact (BoundedCharge.dirac_apply_of_notMem (φ k)
          (show φ k ∉ ({n} : Set ℕ) from ne_of_gt hk)).symm
      exact tendsto_nhds_unique (hlim {n}) (tendsto_const_nhds.congr' hev)
    have huniv : μ₀ Set.univ = 0 := by
      have hdisj : Pairwise (Disjoint on fun n : ℕ ↦ ({n} : Set ℕ)) := fun i j hij ↦
        disjoint_singleton.2 hij
      have hsum := hca₀.hasSum (fun _ ↦ MeasurableSet.singleton _) hdisj
      have hunion : (⋃ n : ℕ, ({n} : Set ℕ)) = Set.univ := iUnion_of_singleton ℕ
      rw [hunion] at hsum
      simp only [hsingle] at hsum
      exact (hasSum_zero.unique hsum).symm
    have h1 : μ₀ Set.univ = 1 := (isFinitelyAdditiveProbCharge_iff.1 hfa₀).2
    linarith

/-- **A More Convenient Core** (Lemma 7): the finitely additive core
`\mathcal{M}(\underline{P}')` of the coherent lower envelope `\underline{P}'` coincides with the
finitely additive core `\mathcal{M}(\underline{P})` of the scaled lower probability
`\underline{P}(A) = (1 - \epsilon)P(A)`. -/
theorem core_epsContamLowerEnvelope_eq_core_epsContamScaledLowerProb
    (P : Measure X) [IsProbabilityMeasure P] {ε : ℝ} (hε₀ : 0 ≤ ε) :
    core (epsContamLowerEnvelope P ε) = core (epsContamScaledLowerProb P ε) := by
  ext μ
  simp only [mem_core_iff]
  refine and_congr_right fun hfa ↦ ⟨fun hdom A hA ↦ ?_, fun hdom A hA ↦ ?_⟩
  · have hfa_u : μ Set.univ = 1 := (isFinitelyAdditiveProbCharge_iff.1 hfa).2
    by_cases hAu : A = Set.univ
    · subst hAu
      rw [hfa_u, epsContamScaledLowerProb_univ]
      linarith
    · have h := hdom A hA
      rwa [epsContamLowerEnvelope_of_ne_univ P ε hAu] at h
  · have hfa_u : μ Set.univ = 1 := (isFinitelyAdditiveProbCharge_iff.1 hfa).2
    by_cases hAu : A = Set.univ
    · subst hAu
      rw [hfa_u, epsContamLowerEnvelope_univ]
    · rw [epsContamLowerEnvelope_of_ne_univ P ε hAu]
      exact hdom A hA

/-- Combining Lemma 6 and Lemma 7: `\mathcal{P}_\epsilon = \mathcal{M}(\underline{P})`. -/
theorem epsContamSet_eq_core_epsContamScaledLowerProb
    (P : Measure X) [IsProbabilityMeasure P] {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    epsContamSet P ε = core (epsContamScaledLowerProb P ε) := by
  rw [epsContamSet_eq_core_epsContamLowerEnvelope P hε₀ hε₁,
    core_epsContamLowerEnvelope_eq_core_epsContamScaledLowerProb P hε₀]

/-- Weak*-compactness of the $\epsilon$-contaminated credal set `\mathcal{P}_\epsilon` in the
weak* topology on the dual of bounded Borel functions. -/
theorem isCompact_weakStar_epsContamSet (P : Measure X) [IsProbabilityMeasure P]
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    IsCompact ((fun μ : BoundedCharge X ↦ StrongDual.toWeakDual (BoundedCharge.dualEquiv μ)) ''
      epsContamSet P ε) := by
  rw [epsContamSet_eq_core_epsContamScaledLowerProb P hε₀ hε₁]
  exact isCompact_weakStar_core (epsContamScaledLowerProb P ε)

/-- The lower envelope `\underline{P}'` (`epsContamLowerEnvelope P ε`) is a coherent lower
probability for `0 ≤ ε ≤ 1` (Section 3, Lemma 7 proof, line 262). -/
theorem isCoherentLowerProb_epsContamLowerEnvelope (P : Measure X) [IsProbabilityMeasure P]
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    IsCoherentLowerProb (epsContamLowerEnvelope P ε) := by
  rw [isCoherentLowerProb_iff, ← epsContamSet_eq_core_epsContamLowerEnvelope P hε₀ hε₁]
  refine ⟨epsContamSet_nonempty P ε, fun A hA ↦ ?_⟩
  rw [lowerEnvelopeCharges_apply, sInf_epsContamSet_eq_epsContamLowerEnvelope P hε₀ hε₁ hA]

/-- Proper-event characterization of `\mathcal{M}(\underline{P})` (Section 3 remark, line 272):
a finitely additive probability charge belongs to `\mathcal{M}(\underline{P}') =
\mathcal{M}(\underline{P})` if and only if it dominates `(1 - \epsilon) P` on every proper
measurable event `A \neq \mathcal{X}`. -/
theorem mem_core_epsContamScaledLowerProb_iff_ne_univ (P : Measure X) [IsProbabilityMeasure P]
    {ε : ℝ} (hε₀ : 0 ≤ ε) {μ : BoundedCharge X} :
    μ ∈ core (epsContamScaledLowerProb P ε) ↔
      IsFinitelyAdditiveProbCharge μ ∧
        ∀ A, MeasurableSet A → A ≠ Set.univ → epsContamScaledLowerProb P ε A ≤ μ A := by
  rw [← core_epsContamLowerEnvelope_eq_core_epsContamScaledLowerProb P hε₀, mem_core_iff]
  refine and_congr_right fun hfa ↦ ⟨fun h A hA hAu ↦ ?_, fun h A hA ↦ ?_⟩
  · have hdom := h A hA
    rwa [epsContamLowerEnvelope_of_ne_univ P ε hAu] at hdom
  · by_cases hAu : A = Set.univ
    · subst hAu
      rw [epsContamLowerEnvelope_univ, (isFinitelyAdditiveProbCharge_iff.1 hfa).2]
    · rw [epsContamLowerEnvelope_of_ne_univ P ε hAu]
      exact h A hA hAu

/-- **2-monotonicity (supermodularity) of `\underline{P}'`** (Section 3.1 remark, line 306):
for any `0 ≤ ε` and measurable event `B`,
`\underline{P}'(A) + \underline{P}'(B) ≤ \underline{P}'(A ∪ B) + \underline{P}'(A ∩ B)`. -/
theorem epsContamLowerEnvelope_twoMonotone (P : Measure X) [IsProbabilityMeasure P]
    {ε : ℝ} (hε₀ : 0 ≤ ε) {A B : Set X} (hB : MeasurableSet B) :
    epsContamLowerEnvelope P ε A + epsContamLowerEnvelope P ε B ≤
      epsContamLowerEnvelope P ε (A ∪ B) + epsContamLowerEnvelope P ε (A ∩ B) := by
  by_cases hAu : A = Set.univ
  · subst hAu
    simp
  · by_cases hBu : B = Set.univ
    · subst hBu
      rw [union_univ, inter_univ, add_comm]
    · have hAB_inter_ne : A ∩ B ≠ Set.univ :=
        fun h ↦ hAu (eq_univ_of_univ_subset (h ▸ inter_subset_left))
      have hmod : P.real (A ∪ B) + P.real (A ∩ B) = P.real A + P.real B :=
        measureReal_union_add_inter hB
      by_cases hAB_union : A ∪ B = Set.univ
      · rw [epsContamLowerEnvelope_of_ne_univ P ε hAu,
          epsContamLowerEnvelope_of_ne_univ P ε hBu,
          hAB_union, epsContamLowerEnvelope_univ,
          epsContamLowerEnvelope_of_ne_univ P ε hAB_inter_ne]
        rw [hAB_union, probReal_univ] at hmod
        nlinarith
      · rw [epsContamLowerEnvelope_of_ne_univ P ε hAu,
          epsContamLowerEnvelope_of_ne_univ P ε hBu,
          epsContamLowerEnvelope_of_ne_univ P ε hAB_union,
          epsContamLowerEnvelope_of_ne_univ P ε hAB_inter_ne]
        nlinarith

/-- **Choquet integral with respect to `(1 - ε) P`** (Section 3, `\eqref{trick}`): for any
nonnegative measurable function `f : X → ℝ` and `ε ≤ 1`, the Choquet integral with respect to
`\underline{P} = (1 - \epsilon)P` equals `(1 - \epsilon) \int_{\mathcal{X}} f \, \mathrm{d}P`. -/
theorem choquetIntegral_epsContamScaledLowerProb_eq
    (P : Measure X) [IsProbabilityMeasure P] {ε : ℝ} (hε₁ : ε ≤ 1)
    {f : X → ℝ} (hf_nonneg : ∀ x, 0 ≤ f x) (hf_meas : Measurable f) :
    choquetIntegral (epsContamScaledLowerProb P ε) f = (1 - ε) * ∫ x, f x ∂P := by
  rw [choquetIntegral_eq_Ioi_nonneg
    (fun _ _ _ _ hAB ↦ epsContamScaledLowerProb_mono P hε₁ hAB) hf_nonneg hf_meas]
  simp only [epsContamScaledLowerProb_def]
  rw [integral_const_mul]
  congr 1
  by_cases hf_int : Integrable f P
  · exact (hf_int.integral_eq_integral_meas_le (Eventually.of_forall hf_nonneg)).symm
  · rw [integral_undef hf_int]
    have hlint : (∫⁻ x, ENNReal.ofReal (f x) ∂P) = ⊤ := by
      by_contra htop
      have henorm : (∫⁻ x, ‖f x‖ₑ ∂P) = ∫⁻ x, ENNReal.ofReal (f x) ∂P :=
        lintegral_congr fun x ↦ Real.eNorm_eq_ofReal (hf_nonneg x)
      exact hf_int ⟨hf_meas.aestronglyMeasurable, lt_top_iff_ne_top.2 (henorm.trans_ne htop)⟩
    rw [lintegral_eq_lintegral_meas_le P (Eventually.of_forall hf_nonneg) hf_meas.aemeasurable]
      at hlint
    have hnot_intOn : ¬ IntegrableOn (fun t : ℝ ↦ P.real {x | t ≤ f x}) (Ioi (0 : ℝ)) := by
      intro hintOn
      have hfin := ofReal_integral_eq_lintegral_ofReal hintOn
        (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      have heq : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (P.real {x | t ≤ f x})) =
          ∫⁻ t in Ioi (0 : ℝ), P {x | t ≤ f x} := by
        refine setLIntegral_congr_fun measurableSet_Ioi (fun t _ ↦ ?_)
        exact ENNReal.ofReal_toReal (measure_ne_top P _)
      rw [heq, hlint] at hfin
      exact ENNReal.ofReal_ne_top hfin
    rw [integral_undef hnot_intOn]

/-- **Choquet integral with respect to the coherent lower envelope `\underline{P}'` for bounded
nonnegative costs** (Appendix A): when `0 ≤ c_min = \inf_x f(x) ≤ f(x) ≤ c_max`,
`\int f \, \mathrm{d}\underline{P}' = \epsilon c_{\min} + (1 - \epsilon) \int f \, \mathrm{d}P`,
which agrees with `(1 - \epsilon)\int f \, \mathrm{d}P` if and only if `\epsilon c_{\min} = 0`. -/
theorem choquetIntegral_epsContamLowerEnvelope_bounded
    (P : Measure X) [IsProbabilityMeasure P] [Nonempty X]
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1)
    {f : X → ℝ} (hf_meas : Measurable f)
    {c_min c_max : ℝ} (hc_nonneg : 0 ≤ c_min)
    (hc_ge : ∀ x, c_min ≤ f x) (hc_inf : sInf (range f) = c_min) (hc_sup : ∀ x, f x ≤ c_max) :
    choquetIntegral (epsContamLowerEnvelope P ε) f =
      ε * c_min + (1 - ε) * ∫ x, f x ∂P := by
  have hf_nonneg : ∀ x, 0 ≤ f x := fun x ↦ hc_nonneg.trans (hc_ge x)
  have hf_int : Integrable f P := by
    refine Integrable.of_bound hf_meas.aestronglyMeasurable c_max (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (hf_nonneg x)]
    exact hc_sup x
  have hmono : ∀ A B, MeasurableSet A → MeasurableSet B → A ⊆ B →
      epsContamLowerEnvelope P ε A ≤ epsContamLowerEnvelope P ε B := by
    intro A B _ _ hAB
    by_cases hBu : B = Set.univ
    · subst hBu
      rw [epsContamLowerEnvelope_univ]
      by_cases hAu : A = Set.univ
      · subst hAu; rw [epsContamLowerEnvelope_univ]
      · rw [epsContamLowerEnvelope_of_ne_univ P ε hAu]
        have hP1 : P.real A ≤ 1 := (measureReal_mono (subset_univ A)).trans_eq probReal_univ
        nlinarith [measureReal_nonneg (μ := P) (s := A)]
    · have hAu : A ≠ Set.univ := fun h ↦ hBu (eq_univ_of_univ_subset (h ▸ hAB))
      rw [epsContamLowerEnvelope_of_ne_univ P ε hAu, epsContamLowerEnvelope_of_ne_univ P ε hBu]
      exact mul_le_mul_of_nonneg_left (measureReal_mono hAB) (sub_nonneg.2 hε₁)
  rw [choquetIntegral_eq_Ioi_nonneg hmono hf_nonneg hf_meas]
  have hunion : Ioi (0 : ℝ) = Ioc 0 c_min ∪ Ioi c_min := (Ioc_union_Ioi_eq_Ioi hc_nonneg).symm
  have hset_le : ∀ t ∈ Ioc (0 : ℝ) c_min, {x | t ≤ f x} = Set.univ := by
    intro t ht
    ext x
    simp only [mem_ofPred_eq, mem_univ, iff_true]
    exact ht.2.trans (hc_ge x)
  have hset_gt : ∀ t ∈ Ioi c_min, {x | t ≤ f x} ≠ Set.univ := by
    intro t ht hall
    have hle : t ≤ sInf (range f) := by
      refine le_csInf (range_nonempty f) ?_
      rintro _ ⟨x, rfl⟩
      have hx : x ∈ {y | t ≤ f y} := hall.symm ▸ mem_univ x
      exact hx
    linarith [show c_min < t from ht]
  have hanti_P : Antitone (fun t : ℝ ↦ P.real {x | t ≤ f x}) := fun s t hst ↦
    measureReal_mono fun _ (hz : t ≤ f _) ↦ hst.trans hz
  have hint_P_meas : Measurable (fun t : ℝ ↦ P.real {x | t ≤ f x}) := hanti_P.measurable
  have hint_P_ioi : IntegrableOn (fun t : ℝ ↦ P.real {x | t ≤ f x}) (Ioi (0 : ℝ)) volume := by
    refine ⟨hint_P_meas.aestronglyMeasurable, ?_⟩
    refine hasFiniteIntegral_iff_eNorm.2 (lt_of_le_of_lt (b := volume (Ioc (0 : ℝ) c_max)) ?_
      measure_Ioc_lt_top)
    calc
      (∫⁻ t in Ioi (0 : ℝ), ‖P.real {x | t ≤ f x}‖ₑ)
          ≤ ∫⁻ t in Ioi (0 : ℝ), (Ioc (0 : ℝ) c_max).indicator (fun _ ↦ (1 : ℝ≥0∞)) t := by
            refine setLIntegral_mono (measurable_const.indicator measurableSet_Ioc)
              fun t (ht0 : 0 < t) ↦ ?_
            rw [Real.eNorm_eq_ofReal measureReal_nonneg]
            by_cases htm : t ≤ c_max
            · rw [indicator_of_mem (show t ∈ Ioc (0 : ℝ) c_max from ⟨ht0, htm⟩),
                ← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal
                ((measureReal_mono (subset_univ _)).trans_eq probReal_univ)
            · have hemp : {x | t ≤ f x} = ∅ := by
                ext x
                simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
                linarith [hc_sup x]
              simp [hemp]
      _ = volume (Ioc (0 : ℝ) c_max ∩ Ioi (0 : ℝ)) := by
            rw [setLIntegral_indicator measurableSet_Ioc, lintegral_const, one_mul,
              Measure.restrict_apply_univ]
      _ ≤ volume (Ioc (0 : ℝ) c_max) := measure_mono inter_subset_left
  have hint_P_split :
      (∫ x, f x ∂P) = c_min + ∫ t in Ioi c_min, P.real {x | t ≤ f x} := by
    rw [hf_int.integral_eq_integral_meas_le (Eventually.of_forall hf_nonneg), hunion,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_P_ioi.mono_set (hunion ▸ subset_union_left))
        (hint_P_ioi.mono_set (hunion ▸ subset_union_right))]
    congr 1
    have h1 : EqOn (fun t : ℝ ↦ P.real {x | t ≤ f x}) (fun _ ↦ (1 : ℝ)) (Ioc 0 c_min) := by
      intro t ht
      dsimp only
      rw [hset_le t ht, probReal_univ]
    rw [setIntegral_congr_fun measurableSet_Ioc h1, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Ioc_of_le hc_nonneg, sub_zero]
  have hint_env_ioi :
      IntegrableOn (fun t : ℝ ↦ epsContamLowerEnvelope P ε {x | t ≤ f x}) (Ioi c_min) volume := by
    have hcongr : EqOn (fun t : ℝ ↦ epsContamLowerEnvelope P ε {x | t ≤ f x})
        (fun t : ℝ ↦ (1 - ε) * P.real {x | t ≤ f x}) (Ioi c_min) := by
      intro t ht
      exact epsContamLowerEnvelope_of_ne_univ P ε (hset_gt t ht)
    exact IntegrableOn.congr_fun ((hint_P_ioi.mono_set (hunion ▸ subset_union_right)).const_mul
      (1 - ε)) hcongr.symm measurableSet_Ioi
  have h1_env : EqOn (fun t : ℝ ↦ epsContamLowerEnvelope P ε {x | t ≤ f x})
      (fun _ ↦ (1 : ℝ)) (Ioc 0 c_min) := by
    intro t ht
    dsimp only
    rw [hset_le t ht, epsContamLowerEnvelope_univ]
  rw [hunion, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    ((integrableOn_const (μ := volume) (hs := measure_Ioc_lt_top.ne)).congr_fun
      h1_env.symm measurableSet_Ioc)
    hint_env_ioi]
  have hleft :
      (∫ t in Ioc 0 c_min, epsContamLowerEnvelope P ε {x | t ≤ f x}) = c_min := by
    rw [setIntegral_congr_fun measurableSet_Ioc h1_env, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Ioc_of_le hc_nonneg, sub_zero]
  have hright :
      (∫ t in Ioi c_min, epsContamLowerEnvelope P ε {x | t ≤ f x}) =
        (1 - ε) * ∫ t in Ioi c_min, P.real {x | t ≤ f x} := by
    have hcongr : EqOn (fun t : ℝ ↦ epsContamLowerEnvelope P ε {x | t ≤ f x})
        (fun t : ℝ ↦ (1 - ε) * P.real {x | t ≤ f x}) (Ioi c_min) := by
      intro t ht
      exact epsContamLowerEnvelope_of_ne_univ P ε (hset_gt t ht)
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]
  rw [hleft, hright, hint_P_split]
  ring

end

end Papers.arxiv_2410_03267
