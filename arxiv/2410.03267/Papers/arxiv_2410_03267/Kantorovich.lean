module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michele Caprio, "Optimal Transport for
   $ε$-Contaminated Credal Sets: To the Memory of Sayan Mukherjee", arXiv:2410.03267 (v1),
   https://arxiv.org/abs/2410.03267. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03267.ContaminatedCredal
public import TauCeti.MeasureTheory.OptimalTransport.Cost.Basic
public import Mathlib.MeasureTheory.Measure.Tight

import TauCeti.MeasureTheory.OptimalTransport.Compactness
import TauCeti.MeasureTheory.OptimalTransport.Existence.Basic

/-!
# Lower Probability Kantorovich (LPK) and Restricted LPK (RLPK) Problems

Formalizes Sections 3.2–3.3 and Appendix B of Michele Caprio, *Optimal Transport for
$\epsilon$-Contaminated Credal Sets: To the Memory of Sayan Mukherjee* (`arXiv:2410.03267v1`):

1. **Marginal lower probabilities, geometric conditioning, and generalized Bayes' conditioning**:
   `fstLowerProb`, `sndLowerProb`, `geomCondLowerProbFst`, `geomCondLowerProbSnd`
   (`\eqref{geom-cond}`), `upperEnvelopeCharges`, `sSup_epsContamSet_eq`,
   `epsContamScaledUpperProb`, `gbcCondLowerProbFst`, `gbcCondLowerProbSnd`, and comparison
   inequalities between generalized Bayes' and geometric conditioning (Appendix B).
2. **Lower Probability Kantorovich (LPK) problem** (Definition 11,
   `\eqref{lpk_problem}`): `IsJointLowerProbCoupling`, `lpkPlanECost`, `lpkECost`, and
   `IsLPKOptimalPlan`.
3. **Restricted LPK (RLPK) problem and equivalence with classical Kantorovich OT**
   (Definition 12, `\eqref{rest_kant}`, and Theorem 13): `restrictedEpsCouplingSet`,
   `IsRestrictedEpsCoupling`,
   `isRestrictedEpsCoupling_iff_exists_isCoupling`, `rlpkECost_eq_mul_transportCost`,
   `isRLPKOptimalPlan_epsContam_iff_isOptimalCoupling`, convexity of `\Gamma_R`, and the
   heterogeneous-`\epsilon` remark (`eq_eps_of_restrictedCoupling_heterogeneous`).
4. **Tightness and existence of optimal lower transport plans** (Definition 14, Lemma 15, and
   Corollary 16):
   - Verbatim `IsLowerProbSetTight`, proving its forward implication to `IsTightMeasureSet`
     for all `\epsilon \in [0, 1)`, full equivalence at `\epsilon = 0`, and a counterexample
     (`not_isLowerProbSetTight_of_eps_pos`, `not_isLowerProbSetTight_dirac_real`) to the reverse
     direction when `0 < \epsilon < 1`.
   - Mass-normalized `IsNormalizedLowerProbSetTight`, proving the repaired characterization
     `isNormalizedLowerProbSetTight_iff_isTightMeasureSet` for all `\epsilon \in [0, 1)` and
     existence of optimal plans (`exists_isRLPKOptimalPlan_of_tight`,
     `exists_isRLPKOptimalPlan_polish`).
-/

namespace Papers.arxiv_2410_03267

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

public section

noncomputable section

/-! ### 1. Marginals, Geometric Conditioning, and Generalized Bayes' Conditioning -/

section Conditioning

/-- First marginal lower probability `\underline{\alpha}_{\mathcal{X}}(A) =
\underline{\alpha}(A \times \mathcal{Y})`. -/
def fstLowerProb {X Y : Type*} (α_low : Set (X × Y) → ℝ) (A : Set X) : ℝ :=
  α_low (A ×ˢ Set.univ)

/-- Definitional unfolding of `fstLowerProb`. -/
theorem fstLowerProb_def {X Y : Type*} (α_low : Set (X × Y) → ℝ) :
    fstLowerProb α_low = fun A ↦ α_low (A ×ˢ Set.univ) := by rfl

/-- Pointwise evaluation of `fstLowerProb`. -/
@[simp, grind =]
theorem fstLowerProb_apply {X Y : Type*} (α_low : Set (X × Y) → ℝ) (A : Set X) :
    fstLowerProb α_low A = α_low (A ×ˢ Set.univ) := by rfl

/-- `fstLowerProb` coincides with the pushforward lower probability along `Prod.fst`. -/
theorem fstLowerProb_eq_pushforwardLowerProb {X Y : Type*} (α_low : Set (X × Y) → ℝ) :
    fstLowerProb α_low = pushforwardLowerProb Prod.fst α_low := by
  ext A
  rw [fstLowerProb_apply, pushforwardLowerProb_apply]
  exact congrArg α_low (by ext ⟨x, y⟩; simp)

/-- Second marginal lower probability `\underline{\alpha}_{\mathcal{Y}}(B) =
\underline{\alpha}(\mathcal{X} \times B)`. -/
def sndLowerProb {X Y : Type*} (α_low : Set (X × Y) → ℝ) (B : Set Y) : ℝ :=
  α_low (Set.univ ×ˢ B)

/-- Definitional unfolding of `sndLowerProb`. -/
theorem sndLowerProb_def {X Y : Type*} (α_low : Set (X × Y) → ℝ) :
    sndLowerProb α_low = fun B ↦ α_low (Set.univ ×ˢ B) := by rfl

/-- Pointwise evaluation of `sndLowerProb`. -/
@[simp, grind =]
theorem sndLowerProb_apply {X Y : Type*} (α_low : Set (X × Y) → ℝ) (B : Set Y) :
    sndLowerProb α_low B = α_low (Set.univ ×ˢ B) := by rfl

/-- `sndLowerProb` coincides with the pushforward lower probability along `Prod.snd`. -/
theorem sndLowerProb_eq_pushforwardLowerProb {X Y : Type*} (α_low : Set (X × Y) → ℝ) :
    sndLowerProb α_low = pushforwardLowerProb Prod.snd α_low := by
  ext B
  rw [sndLowerProb_apply, pushforwardLowerProb_apply]
  exact congrArg α_low (by ext ⟨x, y⟩; simp)

/-- Geometric conditional lower probability `\underline{G}(A \mid B) =
\underline{G}(A \times B) / \underline{G}_{\mathcal{Y}}(B)` (`\eqref{geom-cond}`). -/
def geomCondLowerProbFst {X Y : Type*} (G_low : Set (X × Y) → ℝ) (A : Set X) (B : Set Y) : ℝ :=
  G_low (A ×ˢ B) / sndLowerProb G_low B

/-- Definitional unfolding of `geomCondLowerProbFst`. -/
theorem geomCondLowerProbFst_def {X Y : Type*} (G_low : Set (X × Y) → ℝ) :
    geomCondLowerProbFst G_low = fun A B ↦ G_low (A ×ˢ B) / sndLowerProb G_low B := by rfl

/-- Pointwise evaluation of `geomCondLowerProbFst`. -/
@[simp, grind =]
theorem geomCondLowerProbFst_apply {X Y : Type*} (G_low : Set (X × Y) → ℝ)
    (A : Set X) (B : Set Y) :
    geomCondLowerProbFst G_low A B = G_low (A ×ˢ B) / sndLowerProb G_low B := by rfl

/-- Geometric conditional lower probability `\underline{G}(B \mid A) =
\underline{G}(A \times B) / \underline{G}_{\mathcal{X}}(A)` (`\eqref{geom-cond}`). -/
def geomCondLowerProbSnd {X Y : Type*} (G_low : Set (X × Y) → ℝ) (B : Set Y) (A : Set X) : ℝ :=
  G_low (A ×ˢ B) / fstLowerProb G_low A

/-- Definitional unfolding of `geomCondLowerProbSnd`. -/
theorem geomCondLowerProbSnd_def {X Y : Type*} (G_low : Set (X × Y) → ℝ) :
    geomCondLowerProbSnd G_low = fun B A ↦ G_low (A ×ˢ B) / fstLowerProb G_low A := by rfl

/-- Pointwise evaluation of `geomCondLowerProbSnd`. -/
@[simp, grind =]
theorem geomCondLowerProbSnd_apply {X Y : Type*} (G_low : Set (X × Y) → ℝ)
    (B : Set Y) (A : Set X) :
    geomCondLowerProbSnd G_low B A = G_low (A ×ˢ B) / fstLowerProb G_low A := by rfl

/-- Upper envelope `E ↦ sup_{μ ∈ M} μ(E)` of a set `M` of bounded charges. -/
def upperEnvelopeCharges {Z : Type*} [MeasurableSpace Z] (M : Set (BoundedCharge Z))
    (E : Set Z) : ℝ :=
  sSup ((fun μ : BoundedCharge Z ↦ μ E) '' M)

/-- Definitional unfolding of `upperEnvelopeCharges`. -/
theorem upperEnvelopeCharges_def {Z : Type*} [MeasurableSpace Z] (M : Set (BoundedCharge Z)) :
    upperEnvelopeCharges M = fun E ↦ sSup ((fun μ : BoundedCharge Z ↦ μ E) '' M) := by rfl

/-- Pointwise evaluation of `upperEnvelopeCharges`. -/
@[simp, grind =]
theorem upperEnvelopeCharges_apply {Z : Type*} [MeasurableSpace Z] (M : Set (BoundedCharge Z))
    (E : Set Z) :
    upperEnvelopeCharges M E = sSup ((fun μ : BoundedCharge Z ↦ μ E) '' M) := by rfl

private lemma convex_combo_isFinitelyAdditiveProbCharge {X : Type*} [MeasurableSpace X]
    {μ₁ μ₂ : BoundedCharge X}
    (h₁ : IsFinitelyAdditiveProbCharge μ₁) (h₂ : IsFinitelyAdditiveProbCharge μ₂)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsFinitelyAdditiveProbCharge (a • μ₁ + b • μ₂) := by
  rw [isFinitelyAdditiveProbCharge_iff] at h₁ h₂ ⊢
  refine ⟨add_nonneg (smul_nonneg ha h₁.1) (smul_nonneg hb h₂.1), ?_⟩
  simp only [add_apply, smul_apply, smul_eq_mul, h₁.2, h₂.2]
  linarith

/-- **Upper envelope of an $\epsilon$-contaminated credal set** (Appendix B,
citing Wasserman Example 3): for measurable `A`, `\overline{P}'(A) = (1 - \epsilon) P(A) + \epsilon`
when `A \neq \emptyset`, and `\overline{P}'(\emptyset) = 0`. -/
theorem sSup_epsContamSet_eq {X : Type*} [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1)
    {A : Set X} (hA : MeasurableSet A) :
    upperEnvelopeCharges (epsContamSet P ε) A =
      if A = ∅ then 0 else (1 - ε) * P.real A + ε := by
  classical
  rw [upperEnvelopeCharges_apply]
  by_cases hAe : A = ∅
  · subst hAe
    simp only [↓reduceIte]
    have himg : ((fun μ : BoundedCharge X ↦ μ ∅) '' epsContamSet P ε) = {0} := by
      ext y
      simp only [mem_image, mem_singleton_iff]
      constructor
      · rintro ⟨μ, _, rfl⟩
        exact μ.apply_empty
      · rintro rfl
        exact ⟨BoundedCharge.ofMeasure P, ofMeasure_mem_epsContamSet P ε,
          (BoundedCharge.ofMeasure P).apply_empty⟩
    rw [himg, csSup_singleton]
  · simp only [hAe, ↓reduceIte]
    obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.2 hAe
    let R₀ : BoundedCharge X := BoundedCharge.dirac x₀
    let μ₀ : BoundedCharge X := (1 - ε) • BoundedCharge.ofMeasure P + ε • R₀
    have hμ₀_mem : μ₀ ∈ epsContamSet P ε := by
      rw [mem_epsContamSet_iff]
      have hfa : IsFinitelyAdditiveProbCharge μ₀ :=
        convex_combo_isFinitelyAdditiveProbCharge (isFinitelyAdditiveProbCharge_ofMeasure P)
          (isFinitelyAdditiveProbCharge_dirac x₀) (sub_nonneg.2 hε₁) hε₀ (sub_add_cancel 1 ε)
      refine ⟨hfa, R₀, isFinitelyAdditiveProbCharge_dirac x₀, fun B hB ↦ ?_⟩
      simp only [μ₀, R₀, add_apply, smul_apply, smul_eq_mul,
        BoundedCharge.ofMeasure_apply P hB, Measure.real]
    have hμ₀_val : μ₀ A = (1 - ε) * P.real A + ε := by
      simp only [μ₀, R₀, add_apply, smul_apply, smul_eq_mul,
        BoundedCharge.ofMeasure_apply P hA, Measure.real,
        BoundedCharge.dirac_apply_of_mem x₀ hA hx₀, mul_one]
    have hub : ∀ μ ∈ epsContamSet P ε, μ A ≤ (1 - ε) * P.real A + ε := by
      intro μ hμ
      rw [mem_epsContamSet_iff] at hμ
      rcases hμ with ⟨_, R, hR, hμ⟩
      rw [hμ A hA]
      have hR1 : R A ≤ 1 := (mem_Icc_of_isFinitelyAdditiveProbCharge hR A).2
      nlinarith
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨μ₀ A, μ₀, hμ₀_mem, rfl⟩ ?_
      rintro _ ⟨μ, hμ, rfl⟩
      exact hub μ hμ
    · exact le_csSup ⟨(1 - ε) * P.real A + ε, by rintro _ ⟨μ, hμ, rfl⟩; exact hub μ hμ⟩
        ⟨μ₀, hμ₀_mem, hμ₀_val⟩

/-- The unnormalized (incoherent) scaled upper probability `\overline{P}(A) =
(1 - \epsilon) P(A) + \epsilon` (Appendix B). -/
def epsContamScaledUpperProb {X : Type*} [MeasurableSpace X] (P : Measure X) (ε : ℝ)
    (A : Set X) : ℝ :=
  (1 - ε) * P.real A + ε

/-- Definitional unfolding of `epsContamScaledUpperProb`. -/
theorem epsContamScaledUpperProb_def {X : Type*} [MeasurableSpace X] (P : Measure X) (ε : ℝ) :
    epsContamScaledUpperProb P ε = fun A ↦ (1 - ε) * P.real A + ε := by rfl

/-- Pointwise evaluation of `epsContamScaledUpperProb`. -/
@[simp, grind =]
theorem epsContamScaledUpperProb_apply {X : Type*} [MeasurableSpace X] (P : Measure X) (ε : ℝ)
    (A : Set X) :
    epsContamScaledUpperProb P ε A = (1 - ε) * P.real A + ε := by rfl

/-- Generalized Bayes' conditional lower probability `\underline{G}^{\mathrm{GBC}}(A \mid B) =
\underline{G}(A \times B) / \overline{G}_{\mathcal{Y}}(B)` (Appendix B). -/
def gbcCondLowerProbFst {X Y : Type*} (G_low : Set (X × Y) → ℝ) (G_up_Y : Set Y → ℝ)
    (A : Set X) (B : Set Y) : ℝ :=
  G_low (A ×ˢ B) / G_up_Y B

/-- Definitional unfolding of `gbcCondLowerProbFst`. -/
theorem gbcCondLowerProbFst_def {X Y : Type*} (G_low : Set (X × Y) → ℝ) (G_up_Y : Set Y → ℝ) :
    gbcCondLowerProbFst G_low G_up_Y = fun A B ↦ G_low (A ×ˢ B) / G_up_Y B := by rfl

/-- Pointwise evaluation of `gbcCondLowerProbFst`. -/
@[simp, grind =]
theorem gbcCondLowerProbFst_apply {X Y : Type*} (G_low : Set (X × Y) → ℝ) (G_up_Y : Set Y → ℝ)
    (A : Set X) (B : Set Y) :
    gbcCondLowerProbFst G_low G_up_Y A B = G_low (A ×ˢ B) / G_up_Y B := by rfl

/-- Generalized Bayes' conditional lower probability `\underline{G}^{\mathrm{GBC}}(B \mid A) =
\underline{G}(A \times B) / \overline{G}_{\mathcal{X}}(A)` (Appendix B). -/
def gbcCondLowerProbSnd {X Y : Type*} (G_low : Set (X × Y) → ℝ) (G_up_X : Set X → ℝ)
    (B : Set Y) (A : Set X) : ℝ :=
  G_low (A ×ˢ B) / G_up_X A

/-- Definitional unfolding of `gbcCondLowerProbSnd`. -/
theorem gbcCondLowerProbSnd_def {X Y : Type*} (G_low : Set (X × Y) → ℝ) (G_up_X : Set X → ℝ) :
    gbcCondLowerProbSnd G_low G_up_X = fun B A ↦ G_low (A ×ˢ B) / G_up_X A := by rfl

/-- Pointwise evaluation of `gbcCondLowerProbSnd`. -/
@[simp, grind =]
theorem gbcCondLowerProbSnd_apply {X Y : Type*} (G_low : Set (X × Y) → ℝ) (G_up_X : Set X → ℝ)
    (B : Set Y) (A : Set X) :
    gbcCondLowerProbSnd G_low G_up_X B A = G_low (A ×ˢ B) / G_up_X A := by rfl

/-- Generalized Bayes' conditioning is bounded above by geometric conditioning whenever
`\overline{G}_{\mathcal{Y}}(B) \geq \underline{G}_{\mathcal{Y}}(B) > 0` and
`\underline{G}(A \times B) \geq 0` (Appendix B). -/
theorem gbcCondLowerProbFst_le_geomCondLowerProbFst {X Y : Type*}
    {G_low : Set (X × Y) → ℝ} {G_up_Y : Set Y → ℝ} {A : Set X} {B : Set Y}
    (hAB : 0 ≤ G_low (A ×ˢ B)) (hB_pos : 0 < sndLowerProb G_low B)
    (hB_le : sndLowerProb G_low B ≤ G_up_Y B) :
    gbcCondLowerProbFst G_low G_up_Y A B ≤ geomCondLowerProbFst G_low A B :=
  div_le_div_of_nonneg_left hAB hB_pos hB_le

/-- Explicit formula for generalized Bayes' conditioning `\underline{G}^{\mathrm{GBC}}(A \mid B)`
under `\epsilon`-contamination (Appendix B). -/
theorem gbcCondLowerProbFst_epsContam_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (G : Measure (X × Y)) (Q : Measure Y) (ε : ℝ) (A : Set X) (B : Set Y) :
    gbcCondLowerProbFst (epsContamScaledLowerProb G ε) (epsContamScaledUpperProb Q ε) A B =
      ((1 - ε) * G.real (A ×ˢ B)) / ((1 - ε) * Q.real B + ε) := by
  simp only [gbcCondLowerProbFst_apply, epsContamScaledLowerProb_def,
    epsContamScaledUpperProb_apply]

/-- Explicit formula for generalized Bayes' conditioning `\underline{G}^{\mathrm{GBC}}(B \mid A)`
under `\epsilon`-contamination (Appendix B). -/
theorem gbcCondLowerProbSnd_epsContam_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (G : Measure (X × Y)) (P : Measure X) (ε : ℝ) (B : Set Y) (A : Set X) :
    gbcCondLowerProbSnd (epsContamScaledLowerProb G ε) (epsContamScaledUpperProb P ε) B A =
      ((1 - ε) * G.real (A ×ˢ B)) / ((1 - ε) * P.real A + ε) := by
  simp only [gbcCondLowerProbSnd_apply, epsContamScaledLowerProb_def,
    epsContamScaledUpperProb_apply]

/-- Strict separation between generalized Bayes' conditioning and geometric conditioning for
`\epsilon`-contaminations when `0 < \epsilon < 1` and `G(A \times B) > 0`
(Appendix B). -/
theorem gbcCondLowerProbFst_epsContam_lt_geomCondLowerProbFst
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (G : Measure (X × Y)) [IsFiniteMeasure G] (Q : Measure Y)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) {A : Set X} {B : Set Y}
    (hB_marg : G.real (Set.univ ×ˢ B) = Q.real B) (hAB_pos : 0 < G.real (A ×ˢ B)) :
    gbcCondLowerProbFst (epsContamScaledLowerProb G ε) (epsContamScaledUpperProb Q ε) A B <
      geomCondLowerProbFst (epsContamScaledLowerProb G ε) A B := by
  have h1ε : 0 < 1 - ε := sub_pos.2 hε₁
  have hQB_pos : 0 < Q.real B := by
    rw [← hB_marg]
    exact lt_of_lt_of_le hAB_pos (measureReal_mono (Set.prod_mono (Set.subset_univ A) Subset.rfl))
  have hnum : 0 < epsContamScaledLowerProb G ε (A ×ˢ B) := by
    rw [epsContamScaledLowerProb_def]
    exact mul_pos h1ε hAB_pos
  have hden_pos : 0 < sndLowerProb (epsContamScaledLowerProb G ε) B := by
    simp only [sndLowerProb_apply, epsContamScaledLowerProb_def, hB_marg]
    exact mul_pos h1ε hQB_pos
  have hden_lt : sndLowerProb (epsContamScaledLowerProb G ε) B <
      epsContamScaledUpperProb Q ε B := by
    simp only [sndLowerProb_apply, epsContamScaledLowerProb_def, epsContamScaledUpperProb_apply,
      hB_marg]
    linarith
  exact div_lt_div_of_pos_left hnum hden_pos hden_lt

/-- **Walley's generalized Bayes' conditioning formula on an `\epsilon`-contaminated joint credal
set** (Appendix B, lines 687–698, citing Walley 1991, Theorem 6.4.6 and
Section 6.6.2): for measurable `A ≠ univ` and `B` with `G(univ × B) = Q(B) > 0` and
`0 ≤ ε < 1`, the infimum of `\Pi(A × B) / \Pi(univ × B)` over `\Pi \in \mathcal{P}_\epsilon(G)`
equals `\underline{G}^{\mathrm{GBC}}(A \mid B) = ((1 - \epsilon) G(A × B)) / ((1 - \epsilon) Q(B)
+ \epsilon)`, with every denominator strictly positive across `\mathcal{P}_\epsilon(G)`. -/
theorem sInf_cond_epsContamSet_eq_gbcCondLowerProbFst
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (G : Measure (X × Y)) [IsProbabilityMeasure G] (Q : Measure Y)
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    {A : Set X} (hA : MeasurableSet A) (hAu : A ≠ Set.univ)
    {B : Set Y} (hB : MeasurableSet B)
    (hB_marg : G.real (Set.univ ×ˢ B) = Q.real B) (hQB_pos : 0 < Q.real B) :
    (∀ μ ∈ epsContamSet G ε, 0 < μ (Set.univ ×ˢ B)) ∧
      sInf ((fun μ : BoundedCharge (X × Y) ↦ μ (A ×ˢ B) / μ (Set.univ ×ˢ B)) ''
        epsContamSet G ε) =
      gbcCondLowerProbFst (epsContamScaledLowerProb G ε) (epsContamScaledUpperProb Q ε) A B := by
  have h1ε : 0 < 1 - ε := sub_pos.2 hε₁
  have hAB_meas : MeasurableSet (A ×ˢ B) := hA.prod hB
  have huB_meas : MeasurableSet (Set.univ ×ˢ B : Set (X × Y)) := MeasurableSet.univ.prod hB
  have hden_pos_all : ∀ μ ∈ epsContamSet G ε, 0 < μ (Set.univ ×ˢ B) := by
    intro μ hμ
    rcases mem_epsContamSet_iff.1 hμ with ⟨_, R, hR, hμ_eq⟩
    rw [hμ_eq _ huB_meas, hB_marg]
    have hR0 : 0 ≤ R (Set.univ ×ˢ B) := (isFinitelyAdditiveProbCharge_iff.1 hR).1 _ huB_meas
    nlinarith
  refine ⟨hden_pos_all, ?_⟩
  have hB_ne : B.Nonempty := by
    by_contra hBe
    rw [not_nonempty_iff_eq_empty.1 hBe] at hQB_pos
    have h0 : G.real (Set.univ ×ˢ (∅ : Set Y)) = 0 := by simp
    rw [not_nonempty_iff_eq_empty.1 hBe] at hB_marg
    linarith
  obtain ⟨x₀, hx₀⟩ := Set.nonempty_compl.2 hAu
  obtain ⟨y₀, hy₀⟩ := hB_ne
  let R₀ : BoundedCharge (X × Y) := BoundedCharge.dirac (x₀, y₀)
  let μ₀ : BoundedCharge (X × Y) := (1 - ε) • BoundedCharge.ofMeasure G + ε • R₀
  have hμ₀_mem : μ₀ ∈ epsContamSet G ε := by
    rw [mem_epsContamSet_iff]
    refine ⟨convex_combo_isFinitelyAdditiveProbCharge (isFinitelyAdditiveProbCharge_ofMeasure G)
      (isFinitelyAdditiveProbCharge_dirac (x₀, y₀)) h1ε.le hε₀ (sub_add_cancel 1 ε),
      R₀, isFinitelyAdditiveProbCharge_dirac (x₀, y₀), fun E hE ↦ ?_⟩
    simp [μ₀, R₀, BoundedCharge.ofMeasure_apply G hE, Measure.real]
  have hx₀_not : (x₀, y₀) ∉ A ×ˢ B := fun h ↦ hx₀ h.1
  have hy₀_mem : (x₀, y₀) ∈ (Set.univ ×ˢ B : Set (X × Y)) := ⟨mem_univ x₀, hy₀⟩
  have hμ₀_val :
      μ₀ (A ×ˢ B) / μ₀ (Set.univ ×ˢ B) =
        gbcCondLowerProbFst (epsContamScaledLowerProb G ε) (epsContamScaledUpperProb Q ε) A B := by
    rw [gbcCondLowerProbFst_epsContam_eq, ← hB_marg]
    simp only [μ₀, R₀, add_apply, smul_apply, smul_eq_mul,
      BoundedCharge.ofMeasure_apply G hAB_meas, BoundedCharge.ofMeasure_apply G huB_meas,
      Measure.real, BoundedCharge.dirac_apply_of_notMem (x₀, y₀) hx₀_not,
      BoundedCharge.dirac_apply_of_mem (x₀, y₀) huB_meas hy₀_mem]
    ring
  have hlb : ∀ μ ∈ epsContamSet G ε,
      gbcCondLowerProbFst (epsContamScaledLowerProb G ε) (epsContamScaledUpperProb Q ε) A B ≤
        μ (A ×ˢ B) / μ (Set.univ ×ˢ B) := by
    intro μ hμ
    have hμ_den_pos := hden_pos_all μ hμ
    rcases mem_epsContamSet_iff.1 hμ with ⟨_, R, hR, hμ_eq⟩
    rw [gbcCondLowerProbFst_epsContam_eq, hμ_eq _ hAB_meas, hμ_eq _ huB_meas, hB_marg]
    have hR_AB : 0 ≤ R (A ×ˢ B) := (isFinitelyAdditiveProbCharge_iff.1 hR).1 _ hAB_meas
    have hR_uB : R (Set.univ ×ˢ B) ≤ 1 :=
      (mem_Icc_of_isFinitelyAdditiveProbCharge hR (Set.univ ×ˢ B)).2
    have h1 :
        ((1 - ε) * G.real (A ×ˢ B)) / ((1 - ε) * Q.real B + ε) ≤
          ((1 - ε) * G.real (A ×ˢ B)) / ((1 - ε) * Q.real B + ε * R (Set.univ ×ˢ B)) := by
      refine div_le_div_of_nonneg_left (mul_nonneg h1ε.le measureReal_nonneg) ?_ (by nlinarith)
      rw [hμ_eq _ huB_meas, hB_marg] at hμ_den_pos
      exact hμ_den_pos
    have h2 :
        ((1 - ε) * G.real (A ×ˢ B)) / ((1 - ε) * Q.real B + ε * R (Set.univ ×ˢ B)) ≤
          ((1 - ε) * G.real (A ×ˢ B) + ε * R (A ×ˢ B)) /
            ((1 - ε) * Q.real B + ε * R (Set.univ ×ˢ B)) := by
      refine div_le_div_of_nonneg_right (by nlinarith) ?_
      rw [hμ_eq _ huB_meas, hB_marg] at hμ_den_pos
      exact hμ_den_pos.le
    exact h1.trans h2
  refine le_antisymm ?_ ?_
  · exact csInf_le ⟨_, by rintro _ ⟨μ, hμ, rfl⟩; exact hlb μ hμ⟩ ⟨μ₀, hμ₀_mem, hμ₀_val⟩
  · refine le_csInf ⟨_, μ₀, hμ₀_mem, rfl⟩ ?_
    rintro _ ⟨μ, hμ, rfl⟩
    exact hlb μ hμ

/-- Product-rule recovery of `\underline{G}(A \times B)` from generalized Bayes' conditioning and
the conjugate upper marginals `\overline{Q}(B)` and `\overline{P}(A)` when positive
(Appendix B, line 699). -/
theorem gbcCondLowerProb_mul_upperProb_eq
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (G : Measure (X × Y)) (P : Measure X) (Q : Measure Y) (ε : ℝ)
    {A : Set X} {B : Set Y}
    (hPA : epsContamScaledUpperProb P ε A ≠ 0) (hQB : epsContamScaledUpperProb Q ε B ≠ 0) :
    gbcCondLowerProbFst (epsContamScaledLowerProb G ε) (epsContamScaledUpperProb Q ε) A B *
        epsContamScaledUpperProb Q ε B = epsContamScaledLowerProb G ε (A ×ˢ B) ∧
      gbcCondLowerProbSnd (epsContamScaledLowerProb G ε) (epsContamScaledUpperProb P ε) B A *
        epsContamScaledUpperProb P ε A = epsContamScaledLowerProb G ε (A ×ˢ B) :=
  ⟨div_mul_cancel₀ _ hQB, div_mul_cancel₀ _ hPA⟩

end Conditioning

/-! ### 2. Lower Probability Kantorovich (LPK) Problem (Definition 11) -/

section LPK

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- A set function `\underline{\alpha}` on `X × Y` is a **joint lower probability coupling** in
`\Gamma(\underline{P}, \underline{Q})` (Definition 11) when it is monotone on
measurable events, vanishes at `\emptyset`, is bounded above on measurable events, has nonempty
finitely additive core, and has measurable marginals `\underline{P}` and `\underline{Q}`. -/
def IsJointLowerProbCoupling (P_low : Set X → ℝ) (Q_low : Set Y → ℝ)
    (α_low : Set (X × Y) → ℝ) : Prop :=
  (∀ E₁ E₂, MeasurableSet E₁ → MeasurableSet E₂ → E₁ ⊆ E₂ → α_low E₁ ≤ α_low E₂) ∧
  α_low ∅ = 0 ∧
  BddAbove (α_low '' {E : Set (X × Y) | MeasurableSet E}) ∧
  (core α_low).Nonempty ∧
  (∀ A, MeasurableSet A → fstLowerProb α_low A = P_low A) ∧
  (∀ B, MeasurableSet B → sndLowerProb α_low B = Q_low B)

/-- Definitional unfolding of `IsJointLowerProbCoupling`. -/
theorem isJointLowerProbCoupling_def (P_low : Set X → ℝ) (Q_low : Set Y → ℝ)
    (α_low : Set (X × Y) → ℝ) :
    IsJointLowerProbCoupling P_low Q_low α_low =
      ((∀ E₁ E₂, MeasurableSet E₁ → MeasurableSet E₂ → E₁ ⊆ E₂ → α_low E₁ ≤ α_low E₂) ∧
      α_low ∅ = 0 ∧
      BddAbove (α_low '' {E : Set (X × Y) | MeasurableSet E}) ∧
      (core α_low).Nonempty ∧
      (∀ A, MeasurableSet A → fstLowerProb α_low A = P_low A) ∧
      (∀ B, MeasurableSet B → sndLowerProb α_low B = Q_low B)) := by rfl

/-- Characterization of `IsJointLowerProbCoupling`. -/
@[simp, grind =]
theorem isJointLowerProbCoupling_iff {P_low : Set X → ℝ} {Q_low : Set Y → ℝ}
    {α_low : Set (X × Y) → ℝ} :
    IsJointLowerProbCoupling P_low Q_low α_low ↔
      (∀ E₁ E₂, MeasurableSet E₁ → MeasurableSet E₂ → E₁ ⊆ E₂ → α_low E₁ ≤ α_low E₂) ∧
      α_low ∅ = 0 ∧
      BddAbove (α_low '' {E : Set (X × Y) | MeasurableSet E}) ∧
      (core α_low).Nonempty ∧
      (∀ A, MeasurableSet A → fstLowerProb α_low A = P_low A) ∧
      (∀ B, MeasurableSet B → sndLowerProb α_low B = Q_low B) := by rfl

/-- The core of `(1 - \epsilon) G` is nonempty for any probability measure `G` and
`0 \leq \epsilon \leq 1`. -/
theorem core_epsContamScaledLowerProb_nonempty {Z : Type*} [MeasurableSpace Z]
    (G : Measure Z) [IsProbabilityMeasure G] {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    (core (epsContamScaledLowerProb G ε)).Nonempty := by
  rw [← epsContamSet_eq_core_epsContamScaledLowerProb G hε₀ hε₁]
  exact epsContamSet_nonempty G ε

/-- Extended `ℝ≥0∞`-valued Choquet transport cost `\int_{\mathcal{X}\times\mathcal{Y}} c \,
\mathrm{d}\underline{\alpha}` of a nonnegative cost `c` under a lower probability
`\underline{\alpha}` (Definition 11). -/
def lpkPlanECost (c : X × Y → ℝ) (α_low : Set (X × Y) → ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (innerLowerProb α_low {z | t ≤ c z})

/-- Definitional unfolding of `lpkPlanECost`. -/
theorem lpkPlanECost_def (c : X × Y → ℝ) (α_low : Set (X × Y) → ℝ) :
    lpkPlanECost c α_low =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (innerLowerProb α_low {z | t ≤ c z}) := by rfl

/-- Optimal extended transport cost of the Lower Probability Kantorovich (LPK) problem
(`\eqref{lpk_problem}`). -/
def lpkECost (c : X × Y → ℝ) (P_low : Set X → ℝ) (Q_low : Set Y → ℝ) : ℝ≥0∞ :=
  ⨅ (α_low) (_ : IsJointLowerProbCoupling P_low Q_low α_low), lpkPlanECost c α_low

/-- Definitional unfolding of `lpkECost`. -/
theorem lpkECost_def (c : X × Y → ℝ) (P_low : Set X → ℝ) (Q_low : Set Y → ℝ) :
    lpkECost c P_low Q_low =
      ⨅ (α_low) (_ : IsJointLowerProbCoupling P_low Q_low α_low), lpkPlanECost c α_low := by rfl

/-- Lower bound on `lpkECost` by the cost of any joint lower probability coupling. -/
theorem lpkECost_le_lpkPlanECost {c : X × Y → ℝ} {P_low : Set X → ℝ} {Q_low : Set Y → ℝ}
    {α_low : Set (X × Y) → ℝ} (hα : IsJointLowerProbCoupling P_low Q_low α_low) :
    lpkECost c P_low Q_low ≤ lpkPlanECost c α_low :=
  iInf₂_le α_low hα

/-- An optimal lower transport plan for the LPK problem (`\eqref{lpk_problem}`). -/
def IsLPKOptimalPlan (c : X × Y → ℝ) (P_low : Set X → ℝ) (Q_low : Set Y → ℝ)
    (α_low : Set (X × Y) → ℝ) : Prop :=
  IsJointLowerProbCoupling P_low Q_low α_low ∧
    lpkPlanECost c α_low = lpkECost c P_low Q_low

/-- Characterization of LPK optimality via comparison against all joint lower couplings. -/
theorem isLPKOptimalPlan_iff {c : X × Y → ℝ} {P_low : Set X → ℝ} {Q_low : Set Y → ℝ}
    {α_low : Set (X × Y) → ℝ} :
    IsLPKOptimalPlan c P_low Q_low α_low ↔
      IsJointLowerProbCoupling P_low Q_low α_low ∧
        ∀ β_low, IsJointLowerProbCoupling P_low Q_low β_low →
          lpkPlanECost c α_low ≤ lpkPlanECost c β_low := by
  refine ⟨fun ⟨hα, heq⟩ ↦ ⟨hα, fun β hβ ↦ heq ▸ lpkECost_le_lpkPlanECost hβ⟩,
    fun ⟨hα, hle⟩ ↦ ⟨hα, le_antisymm (le_iInf₂ hle) (lpkECost_le_lpkPlanECost hα)⟩⟩

end LPK

/-! ### 3. Restricted LPK (RLPK) and Equivalence with Classical Kantorovich (Theorem 13) -/

section RLPK

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The restricted coupling set `\Gamma_R(\underline{P}, \underline{Q})` (Definition 12) of joint
lower probabilities agreeing on measurable sets with `(1 - \epsilon)G` for some countably additive
probability measure `G` and having measurable marginals `\underline{P}` and `\underline{Q}`. -/
def restrictedEpsCouplingSet (_P : Measure X) (_Q : Measure Y) (ε : ℝ)
    (P_low : Set X → ℝ) (Q_low : Set Y → ℝ) : Set (Set (X × Y) → ℝ) :=
  {α_low | (∃ G : Measure (X × Y), IsProbabilityMeasure G ∧
      ∀ E, MeasurableSet E → α_low E = epsContamScaledLowerProb G ε E) ∧
    (∀ A, MeasurableSet A → fstLowerProb α_low A = P_low A) ∧
    (∀ B, MeasurableSet B → sndLowerProb α_low B = Q_low B)}

/-- Canonical restricted `\epsilon`-contaminated joint lower probability plan
`\underline{\alpha} = (1 - \epsilon) G` with marginals `\underline{P} = (1 - \epsilon) P` and
`\underline{Q} = (1 - \epsilon) Q` (Definition 12). -/
def IsRestrictedEpsCoupling (P : Measure X) (Q : Measure Y) (ε : ℝ)
    (α_low : Set (X × Y) → ℝ) : Prop :=
  ∃ G : Measure (X × Y), IsProbabilityMeasure G ∧
    α_low = epsContamScaledLowerProb G ε ∧
    (∀ A, MeasurableSet A → fstLowerProb α_low A = epsContamScaledLowerProb P ε A) ∧
    (∀ B, MeasurableSet B → sndLowerProb α_low B = epsContamScaledLowerProb Q ε B)

/-- Definitional unfolding of `IsRestrictedEpsCoupling`. -/
theorem isRestrictedEpsCoupling_def (P : Measure X) (Q : Measure Y) (ε : ℝ)
    (α_low : Set (X × Y) → ℝ) :
    IsRestrictedEpsCoupling P Q ε α_low =
      (∃ G : Measure (X × Y), IsProbabilityMeasure G ∧
        α_low = epsContamScaledLowerProb G ε ∧
        (∀ A, MeasurableSet A → fstLowerProb α_low A = epsContamScaledLowerProb P ε A) ∧
        (∀ B, MeasurableSet B → sndLowerProb α_low B = epsContamScaledLowerProb Q ε B)) := by rfl

/-- `\Gamma_R(\underline{P}, \underline{Q}) \subseteq \Gamma(\underline{P}, \underline{Q})`
for `0 \leq \epsilon \leq 1` (Definition 12). -/
theorem restrictedEpsCoupling_subset_jointLowerProbCoupling
    (P : Measure X) (Q : Measure Y) {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (P_low : Set X → ℝ) (Q_low : Set Y → ℝ) :
    restrictedEpsCouplingSet P Q ε P_low Q_low ⊆
      {α_low | IsJointLowerProbCoupling P_low Q_low α_low} := by
  rintro α_low ⟨⟨G, hG, hαG⟩, hfst, hsnd⟩
  refine ⟨fun E₁ E₂ hE₁ hE₂ hsub ↦ ?_, ?_, ?_, ?_, hfst, hsnd⟩
  · rw [hαG E₁ hE₁, hαG E₂ hE₂]
    exact epsContamScaledLowerProb_mono G hε₁ hsub
  · rw [hαG ∅ MeasurableSet.empty, epsContamScaledLowerProb_empty]
  · refine ⟨(1 - ε) * G.real Set.univ, ?_⟩
    rintro _ ⟨E, hE, rfl⟩
    rw [hαG E hE, ← epsContamScaledLowerProb_def G ε Set.univ]
    exact epsContamScaledLowerProb_mono G hε₁ (Set.subset_univ E)
  · obtain ⟨μ₀, hμ₀⟩ := core_epsContamScaledLowerProb_nonempty G hε₀ hε₁
    rw [mem_core_iff] at hμ₀
    refine ⟨μ₀, mem_core_iff.2 ⟨hμ₀.1, fun E hE ↦ ?_⟩⟩
    rw [hαG E hE]
    exact hμ₀.2 E hE

/-- Every canonical restricted `\epsilon`-contaminated coupling is a joint lower probability
coupling. -/
theorem isRestrictedEpsCoupling_imp_isJointLowerProbCoupling
    (P : Measure X) (Q : Measure Y) {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1)
    {α_low : Set (X × Y) → ℝ} (hα : IsRestrictedEpsCoupling P Q ε α_low) :
    IsJointLowerProbCoupling
      (epsContamScaledLowerProb P ε) (epsContamScaledLowerProb Q ε) α_low := by
  apply restrictedEpsCoupling_subset_jointLowerProbCoupling P Q hε₀ hε₁
  rcases hα with ⟨G, hG, rfl, hfst, hsnd⟩
  exact ⟨⟨G, hG, fun _ _ ↦ rfl⟩, hfst, hsnd⟩

/-- Geometric conditioning under a restricted `\epsilon`-contaminated coupling cancels
`(1 - \epsilon)` and recovers `G(A \times B) / Q(B)` (Section 3.3, lines 451–455). -/
theorem geomCondLowerProbFst_epsContam_eq_div {G : Measure (X × Y)} {P : Measure X} {Q : Measure Y}
    (hG : TauCeti.IsCoupling G P Q) {ε : ℝ} (hε₁ : ε < 1)
    (A : Set X) {B : Set Y} (hB : MeasurableSet B) :
    geomCondLowerProbFst (epsContamScaledLowerProb G ε) A B = G.real (A ×ˢ B) / Q.real B := by
  have h1ε : 1 - ε ≠ 0 := sub_ne_zero.2 hε₁.ne'
  have hmarg : G.real (Set.univ ×ˢ B) = Q.real B := by
    simp only [Measure.real, hG.measure_univ_prod hB]
  simp only [geomCondLowerProbFst_apply, sndLowerProb_apply, epsContamScaledLowerProb_def, hmarg]
  exact mul_div_mul_left _ _ h1ε

/-- Geometric conditioning `\underline{G}(B \mid A)` under a restricted `\epsilon`-contaminated
coupling cancels `(1 - \epsilon)` and recovers `G(A \times B) / P(A)`
(Section 3.3, lines 451–455). -/
theorem geomCondLowerProbSnd_epsContam_eq_div {G : Measure (X × Y)} {P : Measure X} {Q : Measure Y}
    (hG : TauCeti.IsCoupling G P Q) {ε : ℝ} (hε₁ : ε < 1)
    (B : Set Y) {A : Set X} (hA : MeasurableSet A) :
    geomCondLowerProbSnd (epsContamScaledLowerProb G ε) B A = G.real (A ×ˢ B) / P.real A := by
  have h1ε : 1 - ε ≠ 0 := sub_ne_zero.2 hε₁.ne'
  have hmarg : G.real (A ×ˢ Set.univ) = P.real A := by
    simp only [Measure.real, hG.measure_prod_univ hA]
  simp only [geomCondLowerProbSnd_apply, fstLowerProb_apply, epsContamScaledLowerProb_def, hmarg]
  exact mul_div_mul_left _ _ h1ε

/-- **Bijection between restricted `\epsilon`-contaminated couplings and classical couplings**
(Theorem 13, `\eqref{first-eq-imp}`–`\eqref{second-eq-imp}`): for
`\epsilon \in [0, 1)`, `\Gamma_R(\underline{P}, \underline{Q}) = (1 - \epsilon)\Gamma(P, Q)`. -/
theorem isRestrictedEpsCoupling_iff_exists_isCoupling
    (P : Measure X) [IsProbabilityMeasure P] (Q : Measure Y) [IsProbabilityMeasure Q]
    {ε : ℝ} (hε₁ : ε < 1) (α_low : Set (X × Y) → ℝ) :
    IsRestrictedEpsCoupling P Q ε α_low ↔
      ∃ G : Measure (X × Y), TauCeti.IsCoupling G P Q ∧ α_low = epsContamScaledLowerProb G ε := by
  have h1ε : 1 - ε ≠ 0 := sub_ne_zero.2 hε₁.ne'
  constructor
  · rintro ⟨G, hG, rfl, hfst, hsnd⟩
    refine ⟨G, TauCeti.isCoupling_of_measure_prod_univ_of_measure_univ_prod (fun A hA ↦ ?_)
      (fun B hB ↦ ?_), rfl⟩
    · have hA_eq := hfst A hA
      simp only [fstLowerProb_apply, epsContamScaledLowerProb_def] at hA_eq
      have hreal : G.real (A ×ˢ Set.univ) = P.real A := mul_left_cancel₀ h1ε hA_eq
      rw [← ENNReal.ofReal_toReal (measure_ne_top G _),
        ← ENNReal.ofReal_toReal (measure_ne_top P _)]
      exact congrArg ENNReal.ofReal hreal
    · have hB_eq := hsnd B hB
      simp only [sndLowerProb_apply, epsContamScaledLowerProb_def] at hB_eq
      have hreal : G.real (Set.univ ×ˢ B) = Q.real B := mul_left_cancel₀ h1ε hB_eq
      rw [← ENNReal.ofReal_toReal (measure_ne_top G _),
        ← ENNReal.ofReal_toReal (measure_ne_top Q _)]
      exact congrArg ENNReal.ofReal hreal
  · rintro ⟨G, hG, rfl⟩
    refine ⟨G, hG.isProbabilityMeasure, rfl, fun A hA ↦ ?_, fun B hB ↦ ?_⟩
    · simp only [fstLowerProb_apply, epsContamScaledLowerProb_def, Measure.real,
        hG.measure_prod_univ hA]
    · simp only [sndLowerProb_apply, epsContamScaledLowerProb_def, Measure.real,
        hG.measure_univ_prod hB]

/-- Set-level identity `\Gamma_R(\underline{P}, \underline{Q}) = (1 - \epsilon) \Gamma(P, Q)`
(Theorem 13 proof, line 481). -/
theorem setOf_isRestrictedEpsCoupling_eq_image
    (P : Measure X) [IsProbabilityMeasure P] (Q : Measure Y) [IsProbabilityMeasure Q]
    {ε : ℝ} (hε₁ : ε < 1) :
    {α_low | IsRestrictedEpsCoupling P Q ε α_low} =
      (fun G : Measure (X × Y) ↦ epsContamScaledLowerProb G ε) ''
        {G : Measure (X × Y) | TauCeti.IsCoupling G P Q} := by
  ext α_low
  simp only [mem_ofPred_eq, mem_image, isRestrictedEpsCoupling_iff_exists_isCoupling P Q hε₁]
  exact ⟨fun ⟨G, hG, heq⟩ ↦ ⟨G, hG, heq.symm⟩, fun ⟨G, hG, heq⟩ ↦ ⟨G, hG, heq.symm⟩⟩

/-- `{α_low | IsRestrictedEpsCoupling P Q ε α_low}` is nonempty when `P` and `Q` are probability
measures and `\epsilon < 1`. -/
theorem isRestrictedEpsCoupling_nonempty
    (P : Measure X) [IsProbabilityMeasure P] (Q : Measure Y) [IsProbabilityMeasure Q]
    {ε : ℝ} (hε₁ : ε < 1) :
    {α_low | IsRestrictedEpsCoupling P Q ε α_low}.Nonempty := by
  refine ⟨epsContamScaledLowerProb (P.prod Q) ε, ?_⟩
  rw [mem_ofPred_eq, isRestrictedEpsCoupling_iff_exists_isCoupling P Q hε₁]
  exact ⟨P.prod Q, TauCeti.isCoupling_prod P Q, rfl⟩

/-- Convexity of `\Gamma_R(\underline{P}, \underline{Q})` (Theorem 13 proof, line 481). -/
theorem convex_isRestrictedEpsCoupling
    (P : Measure X) [IsProbabilityMeasure P] (Q : Measure Y) [IsProbabilityMeasure Q]
    {ε : ℝ} (hε₁ : ε < 1) :
    Convex ℝ {α_low | IsRestrictedEpsCoupling P Q ε α_low} := by
  intro α₁ hα₁ α₂ hα₂ a b ha hb hab
  rw [mem_ofPred_eq, isRestrictedEpsCoupling_iff_exists_isCoupling P Q hε₁] at hα₁ hα₂ ⊢
  obtain ⟨G₁, hG₁, rfl⟩ := hα₁
  obtain ⟨G₂, hG₂, rfl⟩ := hα₂
  have : IsProbabilityMeasure G₁ := hG₁.isProbabilityMeasure
  have : IsProbabilityMeasure G₂ := hG₂.isProbabilityMeasure
  let a' : ℝ≥0 := ⟨a, ha⟩
  let b' : ℝ≥0 := ⟨b, hb⟩
  have hab' : a' + b' = 1 := Subtype.ext hab
  let G : Measure (X × Y) := (a' : ℝ≥0∞) • G₁ + (b' : ℝ≥0∞) • G₂
  have hG_coup : TauCeti.IsCoupling G P Q := hG₁.smul_add_smul hG₂ hab'
  refine ⟨G, hG_coup, ?_⟩
  ext E
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, epsContamScaledLowerProb_def, G,
    Measure.real, add_apply, smul_apply,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top G₁ E))
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top G₂ E)),
    ENNReal.toReal_mul, ENNReal.coe_toReal]
  change a * ((1 - ε) * (G₁ E).toReal) + b * ((1 - ε) * (G₂ E).toReal) =
    (1 - ε) * (a * (G₁ E).toReal + b * (G₂ E).toReal)
  ring

/-- Optimal extended transport cost of the Restricted Lower Probability Kantorovich (RLPK)
problem (`\eqref{rest_kant}`). -/
def rlpkECost (c : X × Y → ℝ) (P : Measure X) (Q : Measure Y) (ε : ℝ) : ℝ≥0∞ :=
  ⨅ (α_low) (_ : IsRestrictedEpsCoupling P Q ε α_low), lpkPlanECost c α_low

/-- Definitional unfolding of `rlpkECost`. -/
theorem rlpkECost_def (c : X × Y → ℝ) (P : Measure X) (Q : Measure Y) (ε : ℝ) :
    rlpkECost c P Q ε =
      ⨅ (α_low) (_ : IsRestrictedEpsCoupling P Q ε α_low), lpkPlanECost c α_low := by rfl

/-- Lower bound on `rlpkECost` by the cost of any restricted `\epsilon`-contaminated coupling. -/
theorem rlpkECost_le_lpkPlanECost {c : X × Y → ℝ} {P : Measure X} {Q : Measure Y} {ε : ℝ}
    {α_low : Set (X × Y) → ℝ} (hα : IsRestrictedEpsCoupling P Q ε α_low) :
    rlpkECost c P Q ε ≤ lpkPlanECost c α_low :=
  iInf₂_le α_low hα

/-- An optimal lower transport plan for the RLPK problem (`\eqref{rest_kant}`). -/
def IsRLPKOptimalPlan (c : X × Y → ℝ) (P : Measure X) (Q : Measure Y) (ε : ℝ)
    (α_low : Set (X × Y) → ℝ) : Prop :=
  IsRestrictedEpsCoupling P Q ε α_low ∧
    lpkPlanECost c α_low = rlpkECost c P Q ε

/-- Extended Choquet cost of a nonnegative measurable function `c` under `(1 - \epsilon) G` equals
`ENNReal.ofReal (1 - \epsilon) * \int^- c \,\mathrm{d}G` (`\eqref{last-but-one-eq}`). -/
theorem lpkPlanECost_epsContam_eq (G : Measure (X × Y)) [IsFiniteMeasure G]
    {ε : ℝ} (hε₁ : ε ≤ 1) {c : X × Y → ℝ} (hc_nonneg : ∀ z, 0 ≤ c z) (hc_meas : Measurable c) :
    lpkPlanECost c (epsContamScaledLowerProb G ε) =
      ENNReal.ofReal (1 - ε) * ∫⁻ z, ENNReal.ofReal (c z) ∂G := by
  rw [lpkPlanECost_def]
  have hcongr :
      (∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (innerLowerProb (epsContamScaledLowerProb G ε) {z | t ≤ c z})) =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (1 - ε) * G {z | t ≤ c z} := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have hmeas_t : MeasurableSet {z | t ≤ c z} := hc_meas measurableSet_Ici
    rw [innerLowerProb_eq_of_measurable
      (fun _ _ _ _ hsub ↦ epsContamScaledLowerProb_mono G hε₁ hsub) hmeas_t]
    simp only [epsContamScaledLowerProb_def, Measure.real]
    rw [ENNReal.ofReal_mul (sub_nonneg.2 hε₁), ENNReal.ofReal_toReal (measure_ne_top G _)]
  rw [hcongr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_eq_lintegral_meas_le G (Eventually.of_forall hc_nonneg) hc_meas.aemeasurable]

/-- Real-valued Choquet integral of a nonnegative measurable cost under `(1 - \epsilon) G`
(Theorem 13, `\eqref{last-but-one-eq}`). -/
theorem choquetIntegral_epsContamScaledLowerProb_prod_eq
    (G : Measure (X × Y)) [IsProbabilityMeasure G] {ε : ℝ} (hε₁ : ε ≤ 1)
    {c : X × Y → ℝ} (hc_nonneg : ∀ z, 0 ≤ c z) (hc_meas : Measurable c) :
    choquetIntegral (epsContamScaledLowerProb G ε) c = (1 - ε) * ∫ z, c z ∂G :=
  choquetIntegral_epsContamScaledLowerProb_eq G hε₁ hc_nonneg hc_meas

/-- **Optimal RLPK value scales classical Kantorovich transport cost by `(1 - \epsilon)`**
(Theorem 13, `\eqref{last-but-one-eq}`–`\eqref{last_eq}`). -/
theorem rlpkECost_eq_mul_transportCost
    (P : Measure X) [IsProbabilityMeasure P] (Q : Measure Y) [IsProbabilityMeasure Q]
    {ε : ℝ} (hε₁ : ε < 1) {c : X × Y → ℝ} (hc_nonneg : ∀ z, 0 ≤ c z) (hc_meas : Measurable c) :
    rlpkECost c P Q ε =
      ENNReal.ofReal (1 - ε) * TauCeti.transportCost (fun z ↦ ENNReal.ofReal (c z)) P Q := by
  have h1ε_pos : 0 < 1 - ε := sub_pos.2 hε₁
  have ha₀ : ENNReal.ofReal (1 - ε) ≠ 0 := (ENNReal.ofReal_pos.2 h1ε_pos).ne'
  have ha_top : ENNReal.ofReal (1 - ε) ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [← TauCeti.transportCost_const_mul ha₀ ha_top, TauCeti.transportCost_def, rlpkECost_def]
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun G hG ↦ ?_
    have : IsProbabilityMeasure G := hG.isProbabilityMeasure
    have hmem : IsRestrictedEpsCoupling P Q ε (epsContamScaledLowerProb G ε) :=
      (isRestrictedEpsCoupling_iff_exists_isCoupling P Q hε₁ _).2 ⟨G, hG, rfl⟩
    calc (⨅ (α_low) (_ : IsRestrictedEpsCoupling P Q ε α_low), lpkPlanECost c α_low)
        ≤ lpkPlanECost c (epsContamScaledLowerProb G ε) := iInf₂_le _ hmem
      _ = ENNReal.ofReal (1 - ε) * ∫⁻ z, ENNReal.ofReal (c z) ∂G :=
          lpkPlanECost_epsContam_eq G hε₁.le hc_nonneg hc_meas
      _ = ∫⁻ z, ENNReal.ofReal (1 - ε) * ENNReal.ofReal (c z) ∂G :=
          (lintegral_const_mul' _ _ ha_top).symm
  · refine le_iInf₂ fun α_low hα ↦ ?_
    obtain ⟨G, hG, rfl⟩ := (isRestrictedEpsCoupling_iff_exists_isCoupling P Q hε₁ α_low).1 hα
    have : IsProbabilityMeasure G := hG.isProbabilityMeasure
    calc (⨅ (G') (_ : TauCeti.IsCoupling G' P Q),
            ∫⁻ z, ENNReal.ofReal (1 - ε) * ENNReal.ofReal (c z) ∂G')
        ≤ ∫⁻ z, ENNReal.ofReal (1 - ε) * ENNReal.ofReal (c z) ∂G := iInf₂_le G hG
      _ = ENNReal.ofReal (1 - ε) * ∫⁻ z, ENNReal.ofReal (c z) ∂G :=
          lintegral_const_mul' _ _ ha_top
      _ = lpkPlanECost c (epsContamScaledLowerProb G ε) :=
          (lpkPlanECost_epsContam_eq G hε₁.le hc_nonneg hc_meas).symm

/-- **Theorem 13 (`\label{thm-equiv}`, explicit plan form)**: `(1 - \epsilon) G` is an optimal
RLPK plan if and only if `G` is an optimal classical Kantorovich coupling between `P` and `Q`. -/
theorem isRLPKOptimalPlan_epsContam_iff_isOptimalCoupling
    (P : Measure X) [IsProbabilityMeasure P] (Q : Measure Y) [IsProbabilityMeasure Q]
    {ε : ℝ} (hε₁ : ε < 1) {c : X × Y → ℝ} (hc_nonneg : ∀ z, 0 ≤ c z) (hc_meas : Measurable c)
    (G : Measure (X × Y)) :
    IsRLPKOptimalPlan c P Q ε (epsContamScaledLowerProb G ε) ↔
      TauCeti.IsOptimalCoupling (fun z ↦ ENNReal.ofReal (c z)) G P Q := by
  have h1ε_pos : 0 < 1 - ε := sub_pos.2 hε₁
  have h1ε_ne : 1 - ε ≠ 0 := h1ε_pos.ne'
  have ha₀ : ENNReal.ofReal (1 - ε) ≠ 0 := (ENNReal.ofReal_pos.2 h1ε_pos).ne'
  have ha_top : ENNReal.ofReal (1 - ε) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hrestr_iff :
      IsRestrictedEpsCoupling P Q ε (epsContamScaledLowerProb G ε) ↔ TauCeti.IsCoupling G P Q := by
    rw [isRestrictedEpsCoupling_iff_exists_isCoupling P Q hε₁]
    refine ⟨?_, fun hG ↦ ⟨G, hG, rfl⟩⟩
    rintro ⟨G', hG', heq⟩
    have : IsProbabilityMeasure G' := hG'.isProbabilityMeasure
    have huniv_real : G.real Set.univ = 1 := by
      have hu := congrFun heq Set.univ
      simp only [epsContamScaledLowerProb_def, probReal_univ, mul_one] at hu
      exact mul_left_cancel₀ h1ε_ne (hu.trans (mul_one (1 - ε)).symm)
    have hG_fin : IsFiniteMeasure G := by
      refine ⟨lt_top_iff_ne_top.2 fun htop ↦ ?_⟩
      rw [Measure.real, htop, ENNReal.toReal_top] at huniv_real
      norm_num at huniv_real
    have hGG' : G = G' := by
      ext E _
      have hE := congrFun heq E
      simp only [epsContamScaledLowerProb_def] at hE
      have hreal : G.real E = G'.real E := mul_left_cancel₀ h1ε_ne hE
      rw [← ENNReal.ofReal_toReal (measure_ne_top G E),
        ← ENNReal.ofReal_toReal (measure_ne_top G' E)]
      exact congrArg ENNReal.ofReal hreal
    rwa [hGG']
  constructor
  · rintro ⟨hrestr, hcost⟩
    have hG : TauCeti.IsCoupling G P Q := hrestr_iff.1 hrestr
    have : IsProbabilityMeasure G := hG.isProbabilityMeasure
    rw [lpkPlanECost_epsContam_eq G hε₁.le hc_nonneg hc_meas,
      rlpkECost_eq_mul_transportCost P Q hε₁ hc_nonneg hc_meas,
      ENNReal.mul_right_inj ha₀ ha_top] at hcost
    exact ⟨hG, hcost⟩
  · rintro ⟨hG, hcost⟩
    have : IsProbabilityMeasure G := hG.isProbabilityMeasure
    refine ⟨hrestr_iff.2 hG, ?_⟩
    rw [lpkPlanECost_epsContam_eq G hε₁.le hc_nonneg hc_meas,
      rlpkECost_eq_mul_transportCost P Q hε₁ hc_nonneg hc_meas, hcost]

/-- **Theorem 13 (`\label{thm-equiv}`, existential form)**: `\underline{\alpha}` is an optimal
RLPK plan if and only if `\underline{\alpha} = (1 - \epsilon) G` for an optimal classical
Kantorovich coupling `G` between `P` and `Q`. -/
theorem isRLPKOptimalPlan_iff_exists_isOptimalCoupling
    (P : Measure X) [IsProbabilityMeasure P] (Q : Measure Y) [IsProbabilityMeasure Q]
    {ε : ℝ} (hε₁ : ε < 1) {c : X × Y → ℝ} (hc_nonneg : ∀ z, 0 ≤ c z) (hc_meas : Measurable c)
    (α_low : Set (X × Y) → ℝ) :
    IsRLPKOptimalPlan c P Q ε α_low ↔
      ∃ G : Measure (X × Y),
        TauCeti.IsOptimalCoupling (fun z ↦ ENNReal.ofReal (c z)) G P Q ∧
          α_low = epsContamScaledLowerProb G ε := by
  constructor
  · rintro ⟨hrestr, hcost⟩
    obtain ⟨G, _, rfl⟩ := (isRestrictedEpsCoupling_iff_exists_isCoupling P Q hε₁ α_low).1 hrestr
    exact ⟨G, (isRLPKOptimalPlan_epsContam_iff_isOptimalCoupling P Q hε₁ hc_nonneg hc_meas G).1
      ⟨hrestr, hcost⟩, rfl⟩
  · rintro ⟨G, hopt, rfl⟩
    exact (isRLPKOptimalPlan_epsContam_iff_isOptimalCoupling P Q hε₁ hc_nonneg hc_meas G).2 hopt

end RLPK

/-! ### 4. Heterogeneous Contamination Parameters Remark (Section 3.3, line 492) -/

section HeterogeneousEps

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- **Equality of contamination parameters across marginals** (Section 3.3 remark, line 492):
if a joint lower probability `\underline{\alpha} = (1 - \epsilon'') G` has marginals
`(1 - \epsilon) P` and `(1 - \epsilon') Q` with `P, Q, G` probability measures, then
`\epsilon = \epsilon'` and `\epsilon = \epsilon''`. -/
theorem eq_eps_of_restrictedCoupling_heterogeneous
    (P : Measure X) [IsProbabilityMeasure P] (Q : Measure Y) [IsProbabilityMeasure Q]
    (G : Measure (X × Y)) [IsProbabilityMeasure G] {ε ε' ε'' : ℝ}
    {α_low : Set (X × Y) → ℝ}
    (hαG : ∀ E, MeasurableSet E → α_low E = epsContamScaledLowerProb G ε'' E)
    (hfst : ∀ A, MeasurableSet A → fstLowerProb α_low A = epsContamScaledLowerProb P ε A)
    (hsnd : ∀ B, MeasurableSet B → sndLowerProb α_low B = epsContamScaledLowerProb Q ε' B) :
    ε = ε' ∧ ε = ε'' := by
  have h1 : α_low Set.univ = 1 - ε := by
    have h := hfst Set.univ MeasurableSet.univ
    simpa [fstLowerProb_apply, Set.univ_prod_univ] using h
  have h2 : α_low Set.univ = 1 - ε' := by
    have h := hsnd Set.univ MeasurableSet.univ
    simpa [sndLowerProb_apply, Set.univ_prod_univ] using h
  have h3 : α_low Set.univ = 1 - ε'' := by
    have h := hαG Set.univ MeasurableSet.univ
    simpa using h
  exact ⟨by linarith, by linarith⟩

end HeterogeneousEps

/-! ### 5. Tightness of Restricted Couplings and Existence of Optimal Plans -/

section TightnessAndExistence

/-- Verbatim tightness predicate for a family `\Gamma` of set functions (Definition 14): for every
`\delta \in (0, 1]`, there exists a compact measurable set `K` such that
`\underline{\alpha}(K) > 1 - \delta` for all `\underline{\alpha} \in \Gamma`. -/
def IsLowerProbSetTight {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
    (Γ : Set (Set Z → ℝ)) : Prop :=
  ∀ δ ∈ Set.Ioc (0 : ℝ) 1, ∃ K : Set Z, IsCompact K ∧ MeasurableSet K ∧
    ∀ α_low ∈ Γ, 1 - δ < α_low K

/-- Definitional unfolding of `IsLowerProbSetTight`. -/
theorem isLowerProbSetTight_def {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
    (Γ : Set (Set Z → ℝ)) :
    IsLowerProbSetTight Γ =
      (∀ δ ∈ Set.Ioc (0 : ℝ) 1, ∃ K : Set Z, IsCompact K ∧ MeasurableSet K ∧
        ∀ α_low ∈ Γ, 1 - δ < α_low K) := by rfl

/-- Mass-normalized tightness predicate for `\epsilon`-contaminated sets of lower probabilities:
for every `\delta \in (0, 1]`, there exists a compact measurable set `K` capturing strictly more
than `(1 - \epsilon)(1 - \delta)` of mass. At `\epsilon = 0`, this coincides with
`IsLowerProbSetTight`. -/
def IsNormalizedLowerProbSetTight {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
    (ε : ℝ) (Γ : Set (Set Z → ℝ)) : Prop :=
  ∀ δ ∈ Set.Ioc (0 : ℝ) 1, ∃ K : Set Z, IsCompact K ∧ MeasurableSet K ∧
    ∀ α_low ∈ Γ, (1 - ε) * (1 - δ) < α_low K

/-- Definitional unfolding of `IsNormalizedLowerProbSetTight`. -/
theorem isNormalizedLowerProbSetTight_def {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
    (ε : ℝ) (Γ : Set (Set Z → ℝ)) :
    IsNormalizedLowerProbSetTight ε Γ =
      (∀ δ ∈ Set.Ioc (0 : ℝ) 1, ∃ K : Set Z, IsCompact K ∧ MeasurableSet K ∧
        ∀ α_low ∈ Γ, (1 - ε) * (1 - δ) < α_low K) := by rfl

/-- At `\epsilon = 0`, `IsNormalizedLowerProbSetTight 0 Γ` coincides with
`IsLowerProbSetTight Γ`. -/
@[simp]
theorem isNormalizedLowerProbSetTight_zero_iff {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
    (Γ : Set (Set Z → ℝ)) :
    IsNormalizedLowerProbSetTight 0 Γ ↔ IsLowerProbSetTight Γ := by
  simp [IsNormalizedLowerProbSetTight, IsLowerProbSetTight]

/-- Whenever `0 \leq \epsilon`, `IsLowerProbSetTight Γ` implies
`IsNormalizedLowerProbSetTight ε Γ`. -/
theorem isNormalizedLowerProbSetTight_of_isLowerProbSetTight
    {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
    {ε : ℝ} (hε₀ : 0 ≤ ε) {Γ : Set (Set Z → ℝ)} (hΓ : IsLowerProbSetTight Γ) :
    IsNormalizedLowerProbSetTight ε Γ := by
  intro δ hδ
  obtain ⟨K, hK_comp, hK_meas, hK⟩ := hΓ δ hδ
  refine ⟨K, hK_comp, hK_meas, fun α_low hα ↦ ?_⟩
  have h1δ : 0 ≤ 1 - δ := sub_nonneg.2 hδ.2
  nlinarith [hK α_low hα]

/-- **Repaired Lemma 15**: for all `\epsilon \in [0, 1)` on a Hausdorff
space with Borel sets measurable, `\Gamma_R(\underline{P}, \underline{Q})` satisfies
mass-normalized tightness if and only if `\Gamma(P, Q)` is a tight set of measures. -/
theorem isNormalizedLowerProbSetTight_iff_isTightMeasureSet
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space (X × Y)] [MeasurableSpace X] [MeasurableSpace Y] [OpensMeasurableSpace (X × Y)]
    (P : Measure X) [IsProbabilityMeasure P] (Q : Measure Y) [IsProbabilityMeasure Q]
    {ε : ℝ} (_hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    IsNormalizedLowerProbSetTight ε {α_low | IsRestrictedEpsCoupling P Q ε α_low} ↔
      IsTightMeasureSet {G : Measure (X × Y) | TauCeti.IsCoupling G P Q} := by
  have h1ε : 0 < 1 - ε := sub_pos.2 hε₁
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  constructor
  · intro htight η hη
    rcases le_or_gt 1 η with hη1 | hη1
    · refine ⟨∅, isCompact_empty, fun G hG ↦ ?_⟩
      have : IsProbabilityMeasure G := hG.isProbabilityMeasure
      simpa using hη1
    · have hη_top : η ≠ ⊤ := ne_top_of_lt hη1
      let δ : ℝ := η.toReal
      have hδ_pos : 0 < δ := ENNReal.toReal_pos hη.ne' hη_top
      have hδ_lt : δ < 1 := by
        rw [← ENNReal.toReal_one]
        exact (ENNReal.toReal_lt_toReal hη_top ENNReal.one_ne_top).2 hη1
      obtain ⟨K, hK_comp, hK_meas, hK⟩ := htight δ ⟨hδ_pos, hδ_lt.le⟩
      refine ⟨K, hK_comp, fun G hG ↦ ?_⟩
      have : IsProbabilityMeasure G := hG.isProbabilityMeasure
      have hα_mem : epsContamScaledLowerProb G ε ∈ {α_low | IsRestrictedEpsCoupling P Q ε α_low} :=
        (isRestrictedEpsCoupling_iff_exists_isCoupling P Q hε₁ _).2 ⟨G, hG, rfl⟩
      have hlt : (1 - ε) * (1 - δ) < (1 - ε) * G.real K := by
        rw [← epsContamScaledLowerProb_def]
        exact hK _ hα_mem
      have hK_lt : 1 - δ < G.real K := lt_of_mul_lt_mul_left hlt h1ε.le
      have hcompl : G.real Kᶜ < δ := by
        have hsum : G.real Kᶜ = 1 - G.real K := by
          rw [measureReal_compl hK_meas, probReal_univ]
        linarith
      rw [← ENNReal.ofReal_toReal (measure_ne_top G Kᶜ), ← ENNReal.ofReal_toReal hη_top]
      exact ENNReal.ofReal_le_ofReal hcompl.le
  · intro htight δ hδ
    let η : ℝ≥0∞ := ENNReal.ofReal (δ / 2)
    have hη : 0 < η := ENNReal.ofReal_pos.2 (half_pos hδ.1)
    obtain ⟨K, hK_comp, hK⟩ := htight η hη
    have hK_meas : MeasurableSet K := hK_comp.isClosed.measurableSet
    refine ⟨K, hK_comp, hK_meas, fun α_low hα ↦ ?_⟩
    obtain ⟨G, hG, rfl⟩ := (isRestrictedEpsCoupling_iff_exists_isCoupling P Q hε₁ α_low).1 hα
    have : IsProbabilityMeasure G := hG.isProbabilityMeasure
    have hcompl_le : G.real Kᶜ ≤ δ / 2 := by
      have hle := hK G hG
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
      rwa [ENNReal.toReal_ofReal (half_pos hδ.1).le] at h1
    have hK_gt : 1 - δ < G.real K := by
      have hsum : G.real Kᶜ = 1 - G.real K := by
        rw [measureReal_compl hK_meas, probReal_univ]
      linarith [hδ.1]
    simp only [epsContamScaledLowerProb_def]
    exact mul_lt_mul_of_pos_left hK_gt h1ε

/-- **Forward direction of verbatim Lemma 15**: for all
`\epsilon \in [0, 1)`, verbatim `IsLowerProbSetTight` of `\Gamma_R(\underline{P}, \underline{Q})`
implies tightness of `\Gamma(P, Q)`. -/
theorem isTightMeasureSet_of_isLowerProbSetTight
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space (X × Y)] [MeasurableSpace X] [MeasurableSpace Y] [OpensMeasurableSpace (X × Y)]
    (P : Measure X) [IsProbabilityMeasure P] (Q : Measure Y) [IsProbabilityMeasure Q]
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (htight : IsLowerProbSetTight {α_low | IsRestrictedEpsCoupling P Q ε α_low}) :
    IsTightMeasureSet {G : Measure (X × Y) | TauCeti.IsCoupling G P Q} :=
  (isNormalizedLowerProbSetTight_iff_isTightMeasureSet P Q hε₀ hε₁).1
    (isNormalizedLowerProbSetTight_of_isLowerProbSetTight hε₀ htight)

/-- **Exact equivalence of verbatim Lemma 15 at `\epsilon = 0`**: when `\epsilon = 0`,
`IsLowerProbSetTight` of `\Gamma_R(\underline{P}, \underline{Q})` holds if and only if
`\Gamma(P, Q)` is tight. -/
theorem isLowerProbSetTight_epsZero_iff_isTightMeasureSet
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space (X × Y)] [MeasurableSpace X] [MeasurableSpace Y] [OpensMeasurableSpace (X × Y)]
    (P : Measure X) [IsProbabilityMeasure P] (Q : Measure Y) [IsProbabilityMeasure Q] :
    IsLowerProbSetTight {α_low | IsRestrictedEpsCoupling P Q 0 α_low} ↔
      IsTightMeasureSet {G : Measure (X × Y) | TauCeti.IsCoupling G P Q} := by
  rw [← isNormalizedLowerProbSetTight_zero_iff]
  exact isNormalizedLowerProbSetTight_iff_isTightMeasureSet P Q le_rfl zero_lt_one

/-- **Counterexample to the reverse direction of verbatim Lemma 15 for
`0 < \epsilon < 1`**: for any probability measures `P, Q`, every `\underline{\alpha} \in
\Gamma_R(\underline{P}, \underline{Q})` has total mass `1 - \epsilon`, so for
`\delta = \epsilon / 2` no compact set `K` can satisfy `\underline{\alpha}(K) > 1 - \delta`. -/
theorem not_isLowerProbSetTight_of_eps_pos
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) [IsProbabilityMeasure P] (Q : Measure Y) [IsProbabilityMeasure Q]
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ¬ IsLowerProbSetTight {α_low | IsRestrictedEpsCoupling P Q ε α_low} := by
  intro htight
  obtain ⟨K, _, _, hK⟩ := htight (ε / 2) ⟨half_pos hε₀, by linarith⟩
  have hmem : epsContamScaledLowerProb (P.prod Q) ε ∈
      {α_low | IsRestrictedEpsCoupling P Q ε α_low} :=
    (isRestrictedEpsCoupling_iff_exists_isCoupling P Q hε₁ _).2
      ⟨P.prod Q, TauCeti.isCoupling_prod P Q, rfl⟩
  have hlt := hK _ hmem
  simp only [epsContamScaledLowerProb_def] at hlt
  have hle : (P.prod Q).real K ≤ 1 := (measureReal_mono (Set.subset_univ K)).trans_eq probReal_univ
  nlinarith

/-- Concrete instantiated counterexample to verbatim Lemma 15 on `ℝ × ℝ` with Dirac measures
`P = Q = \delta_0` and `0 < \epsilon < 1` (even though `\Gamma(\delta_0, \delta_0) =
\{\delta_{(0,0)}\}` is compactly supported). -/
theorem not_isLowerProbSetTight_dirac_real {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ¬ IsLowerProbSetTight
      {α_low | IsRestrictedEpsCoupling (Measure.dirac (0 : ℝ)) (Measure.dirac (0 : ℝ)) ε α_low} :=
  not_isLowerProbSetTight_of_eps_pos (Measure.dirac (0 : ℝ)) (Measure.dirac (0 : ℝ)) hε₀ hε₁

/-- **Corollary 16 (`\label{cor_1}`, under mass-normalized tightness)**: on separable metric spaces
with Borel `\sigma`-algebras, if `\epsilon \in [0, 1)`, `\Gamma_R(\underline{P}, \underline{Q})` is
mass-normalized tight, and `c : X × Y → ℝ` is nonnegative and lower semicontinuous, then an optimal
RLPK plan exists. -/
theorem exists_isRLPKOptimalPlan_of_tight
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    [SecondCountableTopologyEither X Y]
    (P : Measure X) [IsProbabilityMeasure P] (Q : Measure Y) [IsProbabilityMeasure Q]
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    {c : X × Y → ℝ} (hc_nonneg : ∀ z, 0 ≤ c z) (hc_lsc : LowerSemicontinuous c)
    (htight : IsNormalizedLowerProbSetTight ε {α_low | IsRestrictedEpsCoupling P Q ε α_low}) :
    ∃ α_low, IsRLPKOptimalPlan c P Q ε α_low := by
  have hΓ_tight : IsTightMeasureSet {G : Measure (X × Y) | TauCeti.IsCoupling G P Q} :=
    (isNormalizedLowerProbSetTight_iff_isTightMeasureSet P Q hε₀ hε₁).1 htight
  have hprod_tight : IsTightMeasureSet ({P.prod Q} : Set (Measure (X × Y))) :=
    hΓ_tight.subset (singleton_subset_iff.2 (TauCeti.isCoupling_prod P Q))
  have hP_tight : IsTightMeasureSet ({P} : Set (Measure X)) := by
    have hmap := hprod_tight.map continuous_fst
    simpa [image_singleton, Measure.map_fst_prod] using hmap
  have hQ_tight : IsTightMeasureSet ({Q} : Set (Measure Y)) := by
    have hmap := hprod_tight.map continuous_snd
    simpa [image_singleton, Measure.map_snd_prod] using hmap
  have hc_enlsc : LowerSemicontinuous (fun z ↦ ENNReal.ofReal (c z)) :=
    ENNReal.continuous_ofReal.comp_lowerSemicontinuous hc_lsc ENNReal.ofReal_mono
  obtain ⟨G, hG_opt⟩ :=
    TauCeti.exists_isOptimalCoupling_of_isTightMeasureSet hP_tight hQ_tight hc_enlsc
  exact ⟨epsContamScaledLowerProb G ε,
    (isRLPKOptimalPlan_epsContam_iff_isOptimalCoupling
      P Q hε₁ hc_nonneg hc_lsc.measurable G).2 hG_opt⟩

/-- **Corollary 16 (`\label{cor_1}`, under verbatim `IsLowerProbSetTight`)**: if verbatim
`IsLowerProbSetTight` holds for `\Gamma_R(\underline{P}, \underline{Q})`, then an optimal RLPK
plan exists. -/
theorem exists_isRLPKOptimalPlan_of_isLowerProbSetTight
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    [SecondCountableTopologyEither X Y]
    (P : Measure X) [IsProbabilityMeasure P] (Q : Measure Y) [IsProbabilityMeasure Q]
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    {c : X × Y → ℝ} (hc_nonneg : ∀ z, 0 ≤ c z) (hc_lsc : LowerSemicontinuous c)
    (htight : IsLowerProbSetTight {α_low | IsRestrictedEpsCoupling P Q ε α_low}) :
    ∃ α_low, IsRLPKOptimalPlan c P Q ε α_low :=
  exists_isRLPKOptimalPlan_of_tight P Q hε₀ hε₁ hc_nonneg hc_lsc
    (isNormalizedLowerProbSetTight_of_isLowerProbSetTight hε₀ htight)

/-- **Polish-space specialization of Corollary 16** (Section 3.3 remark, line 525): when `X` and
`Y` are Polish metric spaces, `\Gamma_R(\underline{P}, \underline{Q})` automatically satisfies
mass-normalized tightness and an optimal RLPK plan exists. -/
theorem exists_isRLPKOptimalPlan_polish
    {X Y : Type*} [MetricSpace X] [PolishSpace X] [MetricSpace Y] [PolishSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    (P : Measure X) [IsProbabilityMeasure P] (Q : Measure Y) [IsProbabilityMeasure Q]
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    {c : X × Y → ℝ} (hc_nonneg : ∀ z, 0 ≤ c z) (hc_lsc : LowerSemicontinuous c) :
    IsNormalizedLowerProbSetTight ε {α_low | IsRestrictedEpsCoupling P Q ε α_low} ∧
      ∃ α_low, IsRLPKOptimalPlan c P Q ε α_low := by
  have hP_tight : IsTightMeasureSet ({P} : Set (Measure X)) := isTightMeasureSet_singleton
  have hQ_tight : IsTightMeasureSet ({Q} : Set (Measure Y)) := isTightMeasureSet_singleton
  have hΓ_tight : IsTightMeasureSet {G : Measure (X × Y) | TauCeti.IsCoupling G P Q} :=
    TauCeti.isTightMeasureSet_setOfPred_isCoupling hP_tight hQ_tight
  have hnorm : IsNormalizedLowerProbSetTight ε {α_low | IsRestrictedEpsCoupling P Q ε α_low} :=
    (isNormalizedLowerProbSetTight_iff_isTightMeasureSet P Q hε₀ hε₁).2 hΓ_tight
  exact ⟨hnorm, exists_isRLPKOptimalPlan_of_tight P Q hε₀ hε₁ hc_nonneg hc_lsc hnorm⟩

end TightnessAndExistence

end

end

end Papers.arxiv_2410_03267
