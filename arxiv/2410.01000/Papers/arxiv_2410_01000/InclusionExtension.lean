module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Adenyo, Mireille E. Schnitzer,
   David Berger, Jason R. Guertin, Bernard Candas, and Denis Talbot, "Longitudinal efficient
   adjustment sets for time-varying treatment effect estimation in nonparametric causal
   graphical models" (arXiv metadata title: "Efficient adjustment sets for time-dependent
   treatment effect estimation in nonparametric causal graphical model"), arXiv:2410.01000v2,
   https://arxiv.org/abs/2410.01000. Original paper copyright (c) 2025 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_01000.InclusionVariance

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Moments.Variance
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.Probability.Moments.Covariance

/-!
# Extension of Lemma 4.1 to Nested `B` with Potentially Non-Nested `(G, B)`

Extends Lemma 4.1 (`InclusionVariance.lean`) to nested `B` (`IsNestedAdjSet mB SB`) with
arbitrary `(G, B)` (`Main.tex`, Sec. 4–5, Appendix).
-/

public section

namespace Papers.arxiv_2410_01000

open MeasureTheory ProbabilityTheory Filter TauCeti.Probability
open scoped BigOperators ENNReal ProbabilityTheory

/-! ### 1. Private Probability, Measurability, and Orthogonality Helpers -/

section PrivateHelpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {p : ℕ} {α : Fin (p + 1) → Type*}

section SigmaHelpers
variable [∀ k, MeasurableSpace (α k)] {A : ∀ k : Fin (p + 1), Ω → α k}
  (mC : Fin (p + 1) → MeasurableSpace Ω) (S : Fin (p + 1) → Finset (Fin (p + 1)))
omit [IsFiniteMeasure P] in private lemma mC_le_adjSigma' (k : Fin (p + 1)) :
    mC k ≤ adjSigma A mC S k := adjSigma_def A mC S k ▸ le_sup_left
omit [IsFiniteMeasure P] in private lemma pastTrtSigma_le_adjSigma' (k : Fin (p + 1)) :
    pastTrtSigma A (S k) k ≤ adjSigma A mC S k := adjSigma_def A mC S k ▸ le_sup_right
omit [IsFiniteMeasure P] in private lemma adjSigma_le_stepSigma' (k : Fin (p + 1)) :
    adjSigma A mC S k ≤ stepSigma A mC S k := stepSigma_def A mC S k ▸ le_sup_left
end SigmaHelpers

private lemma propensityFactor_pos_le_one [∀ k, MeasurableSpace (α k)]
    [∀ k, DiscreteMeasurableSpace (α k)] {A : ∀ k : Fin (p + 1), Ω → α k}
    (hA : ∀ k, Measurable (A k)) (mC : Fin (p + 1) → MeasurableSpace Ω)
    (S : Fin (p + 1) → Finset (Fin (p + 1))) (a : ∀ k : Fin (p + 1), α k) (k : Fin (p + 1))
    (hpos : ∀ᵐ ω ∂P, P[(activeStepEvent A S a k).indicator (fun _ ↦ (1 : ℝ)) | mC k] ω ≠ 0) :
    ∀ᵐ ω ∂P, 0 < propensityFactor P A mC S a k ω ∧ propensityFactor P A mC S a k ω ≤ 1 := by
  have hu : 0 ≤ᵐ[P] P[(activeStepEvent A S a k).indicator (fun _ ↦ (1 : ℝ)) | mC k] :=
    condExp_nonneg (.of_forall fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  have huv := condExp_mono (μ := P) (m := mC k) ((integrable_const (1 : ℝ)).indicator
    (measurableSet_activeStepEvent hA S a k)) ((integrable_const (1 : ℝ)).indicator
    (measurableSet_activePastEvent hA S a k)) (.of_forall <| Set.indicator_le_indicator_of_subset
    (activeStepEvent_subset_activePastEvent A S a k) fun _ ↦ zero_le_one)
  filter_upwards [hu, huv, hpos, condExp_activePast_ne_zero_of_activeStep hA mC S a k hpos]
    with ω hu0 hle hs hp; have hv0 := lt_of_le_of_ne (hu0.trans hle) hp.symm
  rw [propensityFactor_apply]
  exact ⟨div_pos (lt_of_le_of_ne hu0 hs.symm) hv0, (div_le_one hv0).mpr hle⟩

private lemma lambdaProd_pos_le_one [∀ k, MeasurableSpace (α k)]
    [∀ k, DiscreteMeasurableSpace (α k)] {A : ∀ k : Fin (p + 1), Ω → α k}
    (hA : ∀ k, Measurable (A k)) (mC : Fin (p + 1) → MeasurableSpace Ω)
    (S : Fin (p + 1) → Finset (Fin (p + 1))) (a : ∀ k : Fin (p + 1), α k)
    (hpos : ∀ k, ∀ᵐ ω ∂P,
      P[(activeStepEvent A S a k).indicator (fun _ ↦ (1 : ℝ)) | mC k] ω ≠ 0) (k : ℕ) :
    ∀ᵐ ω ∂P, 0 < lambdaProd P A mC S a k ω ∧ lambdaProd P A mC S a k ω ≤ 1 := by
  filter_upwards [ae_all_iff.mpr fun j ↦ propensityFactor_pos_le_one hA mC S a j (hpos j)]
    with ω hω; rw [lambdaProd_def]
  refine ⟨Finset.prod_pos fun j _ ↦ ?_, Finset.prod_le_one₀ (fun j _ ↦ ?_) fun j _ ↦ ?_⟩ <;>
    by_cases hj : j.1 < k <;> simp only [hj, ↓reduceIte]
  exacts [(hω j).1, zero_lt_one, (hω j).1.le, zero_le_one, (hω j).2, le_rfl]

private lemma condExp_indicator_drop_of_subsigmaCondIndep
    {m_step m_f m_hist : MeasurableSpace Ω} (hm_step : m_step ≤ mΩ) (hm_f : m_f ≤ mΩ)
    (hm_hist : m_hist ≤ mΩ) {E : Set Ω} (hE_step : MeasurableSet[m_step] E) {f : Ω → ℝ}
    (hf_sm : StronglyMeasurable[m_f] f) (hf_int : Integrable (E.indicator f) P)
    (hCI : SubsigmaCondIndep m_step m_f m_hist P) :
    P[E.indicator f | m_step ⊔ m_hist] =ᵐ[P] P[E.indicator f | m_step] := by
  have hCI' := (subsigmaCondIndep_of_le_left hm_step le_rfl hm_hist).sup_left hm_step hm_step
    hm_f hm_hist (by simpa only [sup_idem] using hCI); rw [sup_comm m_step m_hist]
  exact condExp_ae_eq_of_subsigmaCondIndep hm_step (sup_le hm_step hm_f) hm_hist hCI'
    ((hf_sm.mono le_sup_right).indicator ((le_sup_left : m_step ≤ _) E hE_step)) hf_int

omit [IsFiniteMeasure P] in private lemma condExp_indicator_mul_sub_ae_eq_zero
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {E : Set Ω} {w f g : Ω → ℝ}
    (hw_sm : StronglyMeasurable[m] w) (hw_ind : ∀ ω, w ω = E.indicator w ω)
    (hf_int : Integrable (E.indicator f) P) (hg_int : Integrable (E.indicator g) P)
    (hfg_ce : P[E.indicator f | m] =ᵐ[P] P[E.indicator g | m])
    (hwfg_int : Integrable (fun ω ↦ w ω * (f ω - g ω)) P) :
    P[fun ω ↦ w ω * (f ω - g ω) | m] =ᵐ[P] 0 := by
  let C : ℕ → Set Ω := fun N ↦ (fun ω ↦ ‖w ω‖) ⁻¹' Set.Iic (N : ℝ)
  have hN0 : ∀ N : ℕ, (C N).indicator (P[fun ω ↦ w ω * (f ω - g ω) | m]) =ᵐ[P] 0 := fun N ↦ by
    have hCm : MeasurableSet[m] (C N) := hw_sm.norm.measurable measurableSet_Iic
    let wN := (C N).indicator w; have hwN_m := hw_sm.indicator hCm
    have hsplit : (C N).indicator (fun ω ↦ w ω * (f ω - g ω)) = wN * E.indicator f -
        wN * E.indicator g := by
      ext ω; by_cases hCN : ω ∈ C N <;> by_cases hEω : ω ∈ E <;> simp [wN, hCN, hEω, mul_sub,
        show ω ∉ E → w ω = 0 from fun h ↦ by simpa [h] using hw_ind ω]
    have hint : ∀ {φ}, Integrable φ P → Integrable (wN * φ) P := fun {φ} hφ ↦
      Integrable.mono' (hφ.norm.const_mul (N : ℝ)) ((hwN_m.mono hm).aestronglyMeasurable.mul
        hφ.aestronglyMeasurable) (.of_forall fun ω ↦ by
          rw [Pi.mul_apply, norm_mul]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          by_cases hω : ω ∈ C N
          · dsimp only [wN]; rw [Set.indicator_of_mem hω]; exact hω
          · dsimp only [wN]; rw [Set.indicator_of_notMem hω, norm_zero]; exact Nat.cast_nonneg N)
    filter_upwards [condExp_indicator (m := m) hwfg_int hCm, condExp_sub (hint hf_int)
      (hint hg_int) m, condExp_mul_of_stronglyMeasurable_left hwN_m (hint hf_int) hf_int,
      condExp_mul_of_stronglyMeasurable_left hwN_m (hint hg_int) hg_int, hfg_ce]
      with ω hl hr hp1 hp2 hce; rw [← hl, hsplit, hr, Pi.sub_apply, hp1, hp2]; simp [hce]
  filter_upwards [ae_all_iff.mpr hN0] with ω hω
  obtain ⟨N, hN⟩ := exists_nat_ge ‖w ω‖; exact (Set.indicator_of_mem hN _).symm.trans (hω N)

omit [IsFiniteMeasure P] in private lemma stronglyMeasurable_lambdaProd_of_le
    {A : ∀ k : Fin (p + 1), Ω → α k} {mC : Fin (p + 1) → MeasurableSpace Ω}
    {S : Fin (p + 1) → Finset (Fin (p + 1))} {m : MeasurableSpace Ω} (k : ℕ)
    (hmC : ∀ j : Fin (p + 1), j.1 < k → mC j ≤ m) (a : ∀ k : Fin (p + 1), α k) :
    StronglyMeasurable[m] (lambdaProd P A mC S a k) := by
  classical rw [lambdaProd_def]
  refine (Finset.measurable_fun_prod Finset.univ fun j _ ↦ ?_).stronglyMeasurable
  by_cases hj : j.1 < k <;> simp only [hj, ↓reduceIte]
  exacts [((stronglyMeasurable_propensityFactor P A mC S a j).mono (hmC j hj)).measurable,
    measurable_const]

private lemma covariance_eq_zero_of_condExp_ae_zero {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {X Z : Ω → ℝ} (hX : MemLp X 2 P) (hZ : MemLp Z 2 P)
    (hZm : AEStronglyMeasurable[m] Z P) (hce : P[X | m] =ᵐ[P] 0) : cov[Z, X; P] = 0 := by
  have hEX : P[X] = 0 := by rw [← integral_condExp hm, integral_congr_ae hce]; simp
  have hpull := condExp_mul_of_aestronglyMeasurable_left (hZm.sub aestronglyMeasurable_const)
    ((hZ.sub (memLp_const P[Z])).integrable_mul hX) (hX.integrable one_le_two) (m := m)
  rw [covariance, show (fun ω ↦ (Z ω - ∫ x, Z x ∂P) * (X ω - ∫ x, X x ∂P)) =
    (Z - fun _ ↦ P[Z]) * X from funext fun ω ↦ by simp [hEX], ← integral_condExp hm,
    integral_congr_ae (hpull.trans (show (Z - fun _ ↦ P[Z]) * P[X | m] =ᵐ[P] 0 from by
      filter_upwards [hce] with ω hω; simp [hω]))]; simp

end PrivateHelpers

/-! ### 2. Nested-`B` Union Identities, `trueWeight` Invariance, and `trueEIF` Decomposition -/

section NestedRightIdentities

variable {Ω : Type*} {p : ℕ} {α : Fin (p + 1) → Type*}

/-- When `(mB, SB)` is nested, `activePastEvent` on `SG ∪ SB` equals `fullTrtPrefixEvent`. -/
theorem activePastEvent_union_of_nested_right {mB : Fin (p + 1) → MeasurableSpace Ω}
    {SB : Fin (p + 1) → Finset (Fin (p + 1))} (hnest_B : IsNestedAdjSet mB SB)
    (SG : Fin (p + 1) → Finset (Fin (p + 1))) (A : ∀ k : Fin (p + 1), Ω → α k)
    (a : ∀ k : Fin (p + 1), α k) (k : Fin (p + 1)) :
    activePastEvent A (fun j ↦ SG j ∪ SB j) a k = fullTrtPrefixEvent A a k.1 := by
  rw [activePastEvent_union, hnest_B.activePastEvent_eq]
  exact Set.inter_eq_right.mpr (fullTrtPrefixEvent_subset_activePastEvent A SG a k)

/-- When `(mB, SB)` is nested, `activeStepEvent` on `SG ∪ SB` is `fullTrtPrefixEvent (k + 1)`. -/
theorem activeStepEvent_union_of_nested_right {mB : Fin (p + 1) → MeasurableSpace Ω}
    {SB : Fin (p + 1) → Finset (Fin (p + 1))} (hnest_B : IsNestedAdjSet mB SB)
    (SG : Fin (p + 1) → Finset (Fin (p + 1))) (A : ∀ k : Fin (p + 1), Ω → α k)
    (a : ∀ k : Fin (p + 1), α k) (k : Fin (p + 1)) :
    activeStepEvent A (fun j ↦ SG j ∪ SB j) a k = fullTrtPrefixEvent A a (k.1 + 1) := by
  rw [activeStepEvent_def, activePastEvent_union_of_nested_right hnest_B SG,
    fullTrtPrefixEvent_succ A a k.2, Set.inter_comm]

/-- When `(mB, SB)` is nested, `pastTrtSigma` on `SG k ∪ SB k` equals `pastTrtSigma` on `SB k`. -/
theorem pastTrtSigma_union_of_nested_right [∀ k, MeasurableSpace (α k)]
    {mB : Fin (p + 1) → MeasurableSpace Ω} {SB : Fin (p + 1) → Finset (Fin (p + 1))}
    (hnest_B : IsNestedAdjSet mB SB) (SG : Fin (p + 1) → Finset (Fin (p + 1)))
    (A : ∀ k : Fin (p + 1), Ω → α k) (k : Fin (p + 1)) :
    pastTrtSigma A (SG k ∪ SB k) k = pastTrtSigma A (SB k) k := by
  rw [pastTrtSigma_union, sup_eq_right, pastTrtSigma_def, pastTrtSigma_def]
  exact blockSigma_mono fun j hj ↦ ⟨hnest_B.mem_of_lt hj.2, hj.2⟩

/-- If `(mB, SB)` is nested and `mG p ≤ mB p`, `bSeq ... p` agrees on `(G, B)` and `B`. -/
theorem bSeq_p_eq_of_le_of_nestedB {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (A : ∀ k : Fin (p + 1), Ω → α k) (Y : Ω → ℝ) {mB mG : Fin (p + 1) → MeasurableSpace Ω}
    {SB SG : Fin (p + 1) → Finset (Fin (p + 1))} (hnest_B : IsNestedAdjSet mB SB)
    (hle : mG ⟨p, Nat.lt_succ_self p⟩ ≤ mB ⟨p, Nat.lt_succ_self p⟩) (a : ∀ k : Fin (p + 1), α k) :
    bSeq P A Y (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) a p = bSeq P A Y mB SB a p := by
  rw [bSeq_p_eq, bSeq_p_eq, sup_eq_right.mpr hle,
    activeStepEvent_union_of_nested_right hnest_B SG, hnest_B.activeStepEvent_eq]

end NestedRightIdentities

section NestedRightEIF

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {p : ℕ} {α : Fin (p + 1) → Type*} [∀ k, MeasurableSpace (α k)]
  [∀ k, DiscreteMeasurableSpace (α k)]

/-- When `B` is nested, `trueWeight` on `(G, B)` agrees `P`-a.e. with
`1_{fullTrtPrefixEvent k} / lambdaProd B k` for all `k ≤ p + 1`. -/
theorem trueWeight_GB_ae_eq_prefix_div_lambdaProd {A : ∀ k : Fin (p + 1), Ω → α k}
    (hA : ∀ k, Measurable (A k)) {mB mG : Fin (p + 1) → MeasurableSpace Ω}
    (hmB : ∀ k, mB k ≤ mΩ) (hmG : ∀ k, mG k ≤ mΩ) {SB SG : Fin (p + 1) → Finset (Fin (p + 1))}
    (hnest_B : IsNestedAdjSet mB SB) (hCI_A : ∀ k : Fin (p + 1), SubsigmaCondIndep
      (adjSigma A mB SB k) (MeasurableSpace.comap (A k) inferInstance) (adjSigma A mG SG k) P)
    (a : ∀ k : Fin (p + 1), α k) (hpos_GB : ∀ k : Fin (p + 1), ∀ᵐ ω ∂P, P[(activeStepEvent A
      (fun j ↦ SG j ∪ SB j) a k).indicator (fun _ ↦ (1 : ℝ)) | mG k ⊔ mB k] ω ≠ 0)
    (hint_lamB : ∀ k : Fin (p + 1), Integrable (fun ω ↦ (fullTrtPrefixEvent A a
      k.1).indicator (fun _ ↦ (1 : ℝ)) ω / lambdaProd P A mB SB a k.1 ω) P) :
    ∀ k : ℕ, k ≤ p + 1 → trueWeight P A (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) a k =ᵐ[P]
      fun ω ↦ (fullTrtPrefixEvent A a k).indicator (fun _ ↦ (1 : ℝ)) ω /
        lambdaProd P A mB SB a k ω := by
  let mGB := fun j ↦ mG j ⊔ mB j; let SGB := fun j ↦ SG j ∪ SB j; intro k hk
  induction k with
  | zero => exact .of_eq (by simp [trueWeight_zero, fullTrtPrefixEvent_zero, lambdaProd_zero])
  | succ k ih =>
    have hk_lt : k < p + 1 := Nat.lt_of_succ_le hk; let kf : Fin (p + 1) := ⟨k, hk_lt⟩
    have hinv_sm : StronglyMeasurable[mGB kf] (fun ω ↦ (lambdaProd P A mB SB a k ω)⁻¹) :=
      (((stronglyMeasurable_lambdaProd_of_nested P A hnest_B a k kf fun j hj ↦
        Fin.le_def.mpr hj.le).mono
        (le_sup_right : mB kf ≤ mGB kf)).measurable.inv).stronglyMeasurable
    have hdiv_eq : (fun ω ↦ (fullTrtPrefixEvent A a k).indicator (fun _ ↦ (1 : ℝ)) ω /
        lambdaProd P A mB SB a k ω) = (fun ω ↦ (lambdaProd P A mB SB a k ω)⁻¹) *
        (activePastEvent A SGB a kf).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; rw [activePastEvent_union_of_nested_right hnest_B SG, Pi.mul_apply, div_eq_inv_mul,
        mul_comm]
    have hpull := condExp_mul_of_stronglyMeasurable_left hinv_sm (hdiv_eq ▸ hint_lamB kf)
      ((integrable_const (1 : ℝ)).indicator (measurableSet_activePastEvent hA SGB a kf))
    filter_upwards [condExp_congr_ae (m := mGB kf) (ih (Nat.le_of_lt hk_lt)), hpull,
      condExp_activePast_ne_zero_of_activeStep hA mGB SGB a kf (hpos_GB kf), hpos_GB kf,
      propensityFactor_ae_eq_of_inclusion hA hmB hmG hCI_A a hpos_GB kf]
      with ω hce_ih hpω hpastω hstepω hpiω
    dsimp only [mGB, SGB, kf] at hce_ih hpω hpastω hstepω
    rw [activeStepEvent_union_of_nested_right hnest_B SG, Fin.val_mk] at hstepω
    rw [trueWeight_succ P A mGB SGB a hk_lt, lambdaProd_succ P A mB SB a hk_lt, ← hpiω,
      propensityFactor_apply]; dsimp only [mGB, SGB, kf]
    rw [hce_ih, hdiv_eq, hpω, Pi.mul_apply, activeStepEvent_union_of_nested_right hnest_B SG,
      Fin.val_mk]
    by_cases hmem : ω ∈ fullTrtPrefixEvent A a (k + 1)
    · rw [Set.indicator_of_mem hmem]
      by_cases hlam0 : lambdaProd P A mB SB a k ω = 0 <;> [simp [hlam0]; field_simp]
    · simp only [Set.indicator_of_notMem hmem, mul_zero, zero_div]

/-- When `B` is nested, `trueWeight` on `(G, B)` agrees `P`-a.e. with `trueWeight` on `B`. -/
theorem trueWeight_ae_eq_of_inclusion_of_nestedB {A : ∀ k : Fin (p + 1), Ω → α k}
    (hA : ∀ k, Measurable (A k)) {mB mG : Fin (p + 1) → MeasurableSpace Ω}
    (hmB : ∀ k, mB k ≤ mΩ) (hmG : ∀ k, mG k ≤ mΩ) {SB SG : Fin (p + 1) → Finset (Fin (p + 1))}
    (hnest_B : IsNestedAdjSet mB SB) (hCI_A : ∀ k : Fin (p + 1), SubsigmaCondIndep
      (adjSigma A mB SB k) (MeasurableSpace.comap (A k) inferInstance) (adjSigma A mG SG k) P)
    (a : ∀ k : Fin (p + 1), α k) (hpos_GB : ∀ k : Fin (p + 1), ∀ᵐ ω ∂P, P[(activeStepEvent A
      (fun j ↦ SG j ∪ SB j) a k).indicator (fun _ ↦ (1 : ℝ)) | mG k ⊔ mB k] ω ≠ 0)
    (hint_lamB : ∀ k : Fin (p + 1), Integrable (fun ω ↦ (fullTrtPrefixEvent A a
      k.1).indicator (fun _ ↦ (1 : ℝ)) ω / lambdaProd P A mB SB a k.1 ω) P) :
    ∀ k : ℕ, k ≤ p + 1 → trueWeight P A (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) a k =ᵐ[P]
      trueWeight P A mB SB a k := fun k hk ↦
  (trueWeight_GB_ae_eq_prefix_div_lambdaProd hA hmB hmG hnest_B hCI_A a hpos_GB hint_lamB k
      hk).trans (hnest_B.trueWeight_ae_eq hA a (fun r ↦ positivity_of_inclusion hA hmB hmG a r
    (hpos_GB r)) hint_lamB k hk).symm

/-- When `B` is nested, `trueEIF` on `(G, B)` agrees `P`-a.e. with `paperEIF` on `(G, B)`. -/
theorem trueEIF_GB_ae_eq_paperEIF_of_nestedB {A : ∀ k : Fin (p + 1), Ω → α k}
    (hA : ∀ k, Measurable (A k)) (Y : Ω → ℝ) {mB mG : Fin (p + 1) → MeasurableSpace Ω}
    (hmB : ∀ k, mB k ≤ mΩ) (hmG : ∀ k, mG k ≤ mΩ) {SB SG : Fin (p + 1) → Finset (Fin (p + 1))}
    (hnest_B : IsNestedAdjSet mB SB) (hCI_A : ∀ k : Fin (p + 1), SubsigmaCondIndep
      (adjSigma A mB SB k) (MeasurableSpace.comap (A k) inferInstance) (adjSigma A mG SG k) P)
    (a : ∀ k : Fin (p + 1), α k) (chi : ℝ) (hpos_GB : ∀ k : Fin (p + 1), ∀ᵐ ω ∂P,
      P[(activeStepEvent A (fun j ↦ SG j ∪ SB j) a k).indicator (fun _ ↦ (1 : ℝ)) |
        mG k ⊔ mB k] ω ≠ 0) (hint_lamB : ∀ k : Fin (p + 1), Integrable (fun ω ↦
      (fullTrtPrefixEvent A a k.1).indicator (fun _ ↦ (1 : ℝ)) ω /
        lambdaProd P A mB SB a k.1 ω) P) :
    trueEIF P A Y (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) a chi =ᵐ[P]
      paperEIF P A Y (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) a chi := by
  have hw :=
    trueWeight_GB_ae_eq_prefix_div_lambdaProd hA hmB hmG hnest_B hCI_A a hpos_GB hint_lamB
  have hlam := lambdaProd_ae_eq_of_inclusion hA hmB hmG hCI_A a hpos_GB
  filter_upwards [hw (p + 1) le_rfl, hlam (p + 1), ae_all_iff.mpr fun k : Fin (p + 1) ↦
    hw k.1 k.2.le, ae_all_iff.mpr fun k : Fin (p + 1) ↦ hlam k.1] with ω hwl hll hwt hlt
  rw [trueEIF_def, paperEIF_def]; dsimp only; rw [hwl, hll]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [hwt k, hlt k]

/-- Exact `trueEIF` residual decomposition when `B` is nested and `(G, B)` is arbitrary. -/
theorem trueEIF_ae_eq_add_sum_inclusionResid_of_nestedB {A : ∀ k : Fin (p + 1), Ω → α k}
    (hA : ∀ k, Measurable (A k)) (Y : Ω → ℝ) {mB mG : Fin (p + 1) → MeasurableSpace Ω}
    (hmB : ∀ k, mB k ≤ mΩ) (hmG : ∀ k, mG k ≤ mΩ) {SB SG : Fin (p + 1) → Finset (Fin (p + 1))}
    (hnest_B : IsNestedAdjSet mB SB) (hCI_A : ∀ k : Fin (p + 1), SubsigmaCondIndep
      (adjSigma A mB SB k) (MeasurableSpace.comap (A k) inferInstance) (adjSigma A mG SG k) P)
    (a : ∀ k : Fin (p + 1), α k) (chi : ℝ) (hpos_GB : ∀ k : Fin (p + 1), ∀ᵐ ω ∂P,
      P[(activeStepEvent A (fun j ↦ SG j ∪ SB j) a k).indicator (fun _ ↦ (1 : ℝ)) |
        mG k ⊔ mB k] ω ≠ 0) (hint_lamB : ∀ k : Fin (p + 1), Integrable (fun ω ↦
      (fullTrtPrefixEvent A a k.1).indicator (fun _ ↦ (1 : ℝ)) ω /
        lambdaProd P A mB SB a k.1 ω) P) :
    trueEIF P A Y mB SB a chi =ᵐ[P] fun ω ↦
      trueEIF P A Y (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) a chi ω +
        ∑ k : Fin (p + 1), inclusionResid P A Y mB mG SB SG a k ω := by
  filter_upwards [hnest_B.trueEIF_ae_eq_paperEIF hA Y a chi (fun k ↦ positivity_of_inclusion hA
      hmB hmG a k (hpos_GB k)) hint_lamB, paperEIF_ae_eq_add_sum_inclusionResid hA Y hmB hmG hCI_A
      a chi hpos_GB, trueEIF_GB_ae_eq_paperEIF_of_nestedB hA Y hmB hmG hnest_B hCI_A a chi hpos_GB
      hint_lamB] with ω h1 h2 h3; rw [h1, h2, ← h3]

end NestedRightEIF

/-! ### 3. History Filtration `inclFilt` and Lemma 4.1 Extension -/

section InclusionFiltration

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {p : ℕ} {α : Fin (p + 1) → Type*}
  [∀ k, MeasurableSpace (α k)]

/-- Cumulative `(G, B)` step history sub-$\sigma$-algebra up to stage `k : Fin (p + 1)`. -/
@[implicit_reducible]
def inclFilt (A : ∀ k : Fin (p + 1), Ω → α k) (mG mB : Fin (p + 1) → MeasurableSpace Ω)
    (SG SB : Fin (p + 1) → Finset (Fin (p + 1))) (k : Fin (p + 1)) : MeasurableSpace Ω :=
  stepSigma A (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) k ⊔ ⨆ (j : Fin (p + 1)) (_ : j < k),
    stepSigma A (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) j
lemma inclFilt_def (A : ∀ k : Fin (p + 1), Ω → α k) (mG mB : Fin (p + 1) → MeasurableSpace Ω)
    (SG SB : Fin (p + 1) → Finset (Fin (p + 1))) (k : Fin (p + 1)) :
    inclFilt A mG mB SG SB k = stepSigma A (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) k ⊔
      ⨆ (j : Fin (p + 1)) (_ : j < k),
        stepSigma A (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) j := by rfl

/-- `inclFilt A mG mB SG SB k` is bounded above by `mΩ`. -/
lemma inclFilt_le {A : ∀ k : Fin (p + 1), Ω → α k} (hA : ∀ k, Measurable (A k))
    {mG mB : Fin (p + 1) → MeasurableSpace Ω} (hmG : ∀ k, mG k ≤ mΩ) (hmB : ∀ k, mB k ≤ mΩ)
    (SG SB : Fin (p + 1) → Finset (Fin (p + 1))) (k : Fin (p + 1)) :
    inclFilt A mG mB SG SB k ≤ mΩ :=
  sup_le (stepSigma_le hA (fun j ↦ sup_le (hmG j) (hmB j)) _ k)
    (iSup₂_le fun j _ ↦ stepSigma_le hA (fun r ↦ sup_le (hmG r) (hmB r)) _ j)

/-- Every stage `r ≤ k` satisfies `stepSigma (G, B) r ≤ inclFilt A mG mB SG SB k`. -/
lemma stepSigma_le_inclFilt (A : ∀ k : Fin (p + 1), Ω → α k)
    (mG mB : Fin (p + 1) → MeasurableSpace Ω) (SG SB : Fin (p + 1) → Finset (Fin (p + 1)))
    {r k : Fin (p + 1)} (hrk : r ≤ k) :
    stepSigma A (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) r ≤ inclFilt A mG mB SG SB k :=
  inclFilt_def A mG mB SG SB k ▸ (eq_or_lt_of_le hrk).elim (fun h ↦ h ▸ le_sup_left) fun hlt ↦
    le_sup_of_le_right (le_iSup_of_le r (le_iSup_of_le hlt le_rfl))

/-- `inclFilt` is monotone in the stage index `k`. -/
lemma inclFilt_mono (A : ∀ k : Fin (p + 1), Ω → α k) (mG mB : Fin (p + 1) → MeasurableSpace Ω)
    (SG SB : Fin (p + 1) → Finset (Fin (p + 1))) {j k : Fin (p + 1)} (hjk : j ≤ k) :
    inclFilt A mG mB SG SB j ≤ inclFilt A mG mB SG SB k :=
  inclFilt_def A mG mB SG SB j ▸ sup_le (stepSigma_le_inclFilt A mG mB SG SB hjk)
    (iSup₂_le fun _ hrj ↦ stepSigma_le_inclFilt A mG mB SG SB (hrj.le.trans hjk))

end InclusionFiltration

section ExtensionOrthogonality

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {p : ℕ} {α : Fin (p + 1) → Type*} [∀ k, MeasurableSpace (α k)]
  [∀ k, DiscreteMeasurableSpace (α k)]

omit [IsFiniteMeasure P] in private lemma stronglyMeasurable_paperEIFTerm_of_nestedB_le
    {A : ∀ k : Fin (p + 1), Ω → α k} (Y : Ω → ℝ) {mB mG : Fin (p + 1) → MeasurableSpace Ω}
    {SB SG : Fin (p + 1) → Finset (Fin (p + 1))} (hnest_B : IsNestedAdjSet mB SB)
    (a : ∀ k : Fin (p + 1), α k) (chi : ℝ) {j : Fin (p + 2)} {k : Fin (p + 1)} (hjk : j.1 ≤ k.1) :
    StronglyMeasurable[adjSigma A (fun r ↦ mG r ⊔ mB r) (fun r ↦ SG r ∪ SB r) k ⊔
        ⨆ (r : Fin (p + 1)) (_ : r < k),
          stepSigma A (fun i ↦ mG i ⊔ mB i) (fun i ↦ SG i ∪ SB i) r]
      (paperEIFTerm P A Y (fun r ↦ mG r ⊔ mB r) (fun r ↦ SG r ∪ SB r) a chi j) := by
  let mGB := fun r ↦ mG r ⊔ mB r; let SGB := fun r ↦ SG r ∪ SB r
  let m := adjSigma A mGB SGB k ⊔ ⨆ (r : Fin (p + 1)) (_ : r < k), stepSigma A mGB SGB r
  have hj_lt : j.1 < p + 1 := Nat.lt_of_le_of_lt hjk k.2; let jf : Fin (p + 1) := ⟨j.1, hj_lt⟩
  have hadj : ∀ r ≤ k, adjSigma A mGB SGB r ≤ m := fun r hrk ↦ (eq_or_lt_of_le hrk).elim
    (fun h ↦ h ▸ le_sup_left) fun hlt ↦ le_sup_of_le_right ((adjSigma_le_stepSigma' mGB SGB
      r).trans (le_iSup₂ (f := fun i (_ : i < k) ↦ stepSigma A mGB SGB i) r hlt))
  have hm_le : ∀ r ≤ k, mGB r ≤ m := fun r hrk ↦ (mC_le_adjSigma' mGB SGB r).trans (hadj r hrk)
  have hE_m : MeasurableSet[m] (fullTrtPrefixEvent A a j.1) :=
    ((pastTrtSigma_le_adjSigma' mGB SGB jf).trans (hadj jf (Fin.le_def.mpr hjk))) _
      (activePastEvent_union_of_nested_right hnest_B SG A a jf ▸
        measurableSet_pastTrtSigma_activePastEvent A SGB a jf)
  have hb_prev : StronglyMeasurable[m]
      (fun ω ↦ if j.1 = 0 then chi else bSeq P A Y mGB SGB a (j.1 - 1) ω) :=
    if hj0 : j.1 = 0 then by simpa only [hj0, ↓reduceIte] using stronglyMeasurable_const else by
      simpa only [hj0, ↓reduceIte] using (stronglyMeasurable_bSeq P A Y mGB SGB a
        (by omega)).mono (hm_le ⟨j.1 - 1, by omega⟩
          (Fin.le_def.mpr (Nat.le_trans (Nat.sub_le _ _) hjk)))
  rw [paperEIFTerm_def]; simp only [hj_lt, ↓reduceIte]
  exact (((stronglyMeasurable_const.indicator hE_m : StronglyMeasurable[m] _).measurable.div
    (stronglyMeasurable_lambdaProd_of_le j.1 (fun r hr ↦ hm_le r (Fin.le_def.mpr (by omega)))
      a).measurable).mul (((stronglyMeasurable_bSeq P A Y mGB SGB a hj_lt).mono (hm_le jf
      (Fin.le_def.mpr hjk))).measurable.sub hb_prev.measurable)).stronglyMeasurable

omit [IsFiniteMeasure P] in private lemma stronglyMeasurable_inclusionResid_of_nestedB
    {A : ∀ k : Fin (p + 1), Ω → α k} (Y : Ω → ℝ) {mB mG : Fin (p + 1) → MeasurableSpace Ω}
    {SB SG : Fin (p + 1) → Finset (Fin (p + 1))} (hnest_B : IsNestedAdjSet mB SB)
    (a : ∀ k : Fin (p + 1), α k) (k : Fin (p + 1)) :
    StronglyMeasurable[stepSigma A (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) k]
      (inclusionResid P A Y mB mG SB SG a k) := by
  let mGB := fun j ↦ mG j ⊔ mB j; let SGB := fun j ↦ SG j ∪ SB j
  have hmGB := (mC_le_adjSigma' (A := A) mGB SGB k).trans (adjSigma_le_stepSigma' mGB SGB k)
  have hmB_le : mB k ≤ stepSigma A mGB SGB k := le_sup_right.trans hmGB
  have hE_step : MeasurableSet[stepSigma A mGB SGB k] (fullTrtPrefixEvent A a k.1) :=
    ((pastTrtSigma_le_adjSigma' mGB SGB k).trans (adjSigma_le_stepSigma' mGB SGB k)) _
      (activePastEvent_union_of_nested_right hnest_B SG A a k ▸
        measurableSet_pastTrtSigma_activePastEvent A SGB a k)
  rw [inclusionResid_def]
  exact (((((stronglyMeasurable_const.indicator hE_step).measurable.div
    (stronglyMeasurable_lambdaProd_of_le k.1 (fun j hj ↦ (hnest_B.mC_mono (Fin.le_def.mpr
      hj.le)).trans hmB_le) a).measurable).mul (((stronglyMeasurable_const.indicator
      ((stepSigma_def A mGB SGB k ▸ le_sup_right : MeasurableSpace.comap (A k) inferInstance ≤ _)
        _ ⟨{a k}, measurableSet_singleton _, rfl⟩)).measurable.div
      ((stronglyMeasurable_propensityFactor P A mB SB a k).mono hmB_le).measurable).sub
      measurable_const)).mul (((stronglyMeasurable_bSeq P A Y mGB SGB a k.2).mono
      hmGB).measurable.sub ((stronglyMeasurable_bSeq P A Y mB SB a k.2).mono
      hmB_le).measurable))).stronglyMeasurable

/-- Conditional expectation of `inclusionResid k` given history vanishes under nested `B`. -/
theorem condExp_inclusionResid_ae_eq_zero_of_nestedB_historyIndep
    {A : ∀ k : Fin (p + 1), Ω → α k} (hA : ∀ k, Measurable (A k)) (Y : Ω → ℝ)
    {mB mG : Fin (p + 1) → MeasurableSpace Ω} (hmB : ∀ k, mB k ≤ mΩ) (hmG : ∀ k, mG k ≤ mΩ)
    {SB SG : Fin (p + 1) → Finset (Fin (p + 1))} (hnest_B : IsNestedAdjSet mB SB)
    (hCI_A : ∀ k : Fin (p + 1), SubsigmaCondIndep (adjSigma A mB SB k)
      (MeasurableSpace.comap (A k) inferInstance) (adjSigma A mG SG k) P)
    (a : ∀ k : Fin (p + 1), α k) (k : Fin (p + 1)) (hstep_incl_k : (bSeq P A Y
      (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) a k.1 =ᵐ[P] bSeq P A Y mB SB a k.1) ∨
      SubsigmaCondIndep (adjSigma A mB SB k) (MeasurableSpace.comap (A k) inferInstance)
        (adjSigma A mG SG k ⊔ ⨆ (j : Fin (p + 1)) (_ : j < k), stepSigma A
          (fun r ↦ mG r ⊔ mB r) (fun r ↦ SG r ∪ SB r) j) P) (hpos_GB : ∀ r : Fin (p + 1),
      ∀ᵐ ω ∂P, P[(activeStepEvent A (fun j ↦ SG j ∪ SB j) a r).indicator (fun _ ↦ (1 : ℝ)) |
        mG r ⊔ mB r] ω ≠ 0) (hR_int : Integrable (inclusionResid P A Y mB mG SB SG a k) P) :
    P[inclusionResid P A Y mB mG SB SG a k | adjSigma A (fun j ↦ mG j ⊔ mB j)
      (fun j ↦ SG j ∪ SB j) k ⊔ ⨆ (j : Fin (p + 1)) (_ : j < k), stepSigma A
      (fun r ↦ mG r ⊔ mB r) (fun r ↦ SG r ∪ SB r) j] =ᵐ[P] 0 := by
  let mGB := fun j ↦ mG j ⊔ mB j; let SGB := fun j ↦ SG j ∪ SB j
  let m_hist := ⨆ (j : Fin (p + 1)) (_ : j < k), stepSigma A mGB SGB j
  have hmGB : ∀ r, mGB r ≤ mΩ := fun r ↦ sup_le (hmG r) (hmB r)
  rcases hstep_incl_k with hb_eq | hCI_hist
  · exact (condExp_congr_ae (by filter_upwards [hb_eq] with ω hω; simp [inclusionResid_apply,
      hω])).trans (.of_eq condExp_zero)
  · let m := adjSigma A mGB SGB k ⊔ m_hist; let E := fullTrtPrefixEvent A a k.1
    let J : Ω → ℝ := {ω' | A k ω' = a k}.indicator fun _ ↦ 1
    let πB := propensityFactor P A mB SB a k
    have hm_hist : m_hist ≤ mΩ := iSup₂_le fun j _ ↦ stepSigma_le hA hmGB SGB j
    have hm : m ≤ mΩ := sup_le (adjSigma_le hA hmGB SGB k) hm_hist
    have hmGB_k : mGB k ≤ m := (mC_le_adjSigma' mGB SGB k).trans le_sup_left
    have hE_eq : E = activePastEvent A SB a k := (hnest_B.activePastEvent_eq A a k).symm
    have hE_m : MeasurableSet[m] E := by
      dsimp only [E]; rw [← activePastEvent_union_of_nested_right hnest_B SG A a k]
      exact ((pastTrtSigma_le_adjSigma' mGB SGB k).trans le_sup_left) _
        (measurableSet_pastTrtSigma_activePastEvent A SGB a k)
    have hJ_int : Integrable J P :=
      (integrable_const (μ := P) (1 : ℝ)).indicator ((hA k) (measurableSet_singleton (a k)))
    have hπB_bnd : ∀ᵐ ω ∂P, 0 < πB ω ∧ πB ω ≤ 1 := by
      filter_upwards [propensityFactor_pos_le_one hA mGB SGB a k (hpos_GB k),
        propensityFactor_ae_eq_of_inclusion hA hmB hmG hCI_A a hpos_GB k] with ω h01 hpi
      simpa only [πB, ← hpi] using h01
    have hmB_k : mB k ≤ m := le_sup_right.trans hmGB_k
    have hg_sm := (stronglyMeasurable_propensityFactor P A mB SB a k).mono hmB_k
    have hEg_int : Integrable (E.indicator πB) P := Integrable.mono' (integrable_const (1 : ℝ))
      ((hg_sm.indicator hE_m).mono hm).aestronglyMeasurable <| by
        filter_upwards [hπB_bnd] with ω ⟨h0, h1⟩
        by_cases hω : ω ∈ E <;> simp [hω, Real.norm_of_nonneg h0.le, h1]
    have hdrop : P[J | m] =ᵐ[P] P[J | adjSigma A mB SB k] := by
      rw [show m = (adjSigma A mG SG k ⊔ m_hist) ⊔ adjSigma A mB SB k by
        dsimp only [m]; rw [adjSigma_sup_union]; ac_rfl]
      exact condExp_ae_eq_of_subsigmaCondIndep (adjSigma_le hA hmB SB k) (hA k).comap_le (sup_le
        (adjSigma_le hA hmG SG k) hm_hist) hCI_hist (stronglyMeasurable_const.indicator
          ⟨{a k}, measurableSet_singleton _, rfl⟩) hJ_int
    have hatom := indicator_condExpOnEvent_ae_eq_indicator_condExp (P := P) (f := J) (hmB k)
      (pastTrtSigma_le hA (SB k) k) (hE_eq ▸ measurableSet_pastTrtSigma_activePastEvent A SB a k)
      (fun _ ht ↦ hE_eq ▸ activePastEvent_atom A SB a k ht) hJ_int
    rw [← adjSigma_def A mB SB k, show condExpOnEvent P (mB k) E J = πB by
      rw [hE_eq, ← propensityFactor_eq_condExpOnEvent]] at hatom
    have hfg_ce : P[E.indicator J | m] =ᵐ[P] P[E.indicator πB | m] := by
      filter_upwards [condExp_indicator (m := m) hJ_int hE_m, hdrop, hatom] with ω h1 h2 h3
      rw [h1, condExp_of_stronglyMeasurable hm (hg_sm.indicator hE_m) hEg_int]
      if hω : ω ∈ E then simp only [Set.indicator_of_mem hω] at h3 ⊢; rw [h2, ← h3] else simp [hω]
    let w : Ω → ℝ := fun ω ↦ (E.indicator (fun _ ↦ (1 : ℝ)) ω / lambdaProd P A mB SB a k.1 ω) *
      (bSeq P A Y mGB SGB a k.1 ω - bSeq P A Y mB SB a k.1 ω) / πB ω
    have hw_sm : StronglyMeasurable[m] w := ((((stronglyMeasurable_const.indicator
      hE_m).measurable.div (stronglyMeasurable_lambdaProd_of_le k.1 (fun j hj ↦ (hnest_B.mC_mono
        (Fin.le_def.mpr hj.le)).trans hmB_k) a).measurable).mul (((stronglyMeasurable_bSeq
        P A Y mGB SGB a k.2).mono hmGB_k).measurable.sub ((stronglyMeasurable_bSeq P A Y mB
        SB a k.2).mono hmB_k).measurable)).div hg_sm.measurable).stronglyMeasurable
    have hR_ae : inclusionResid P A Y mB mG SB SG a k =ᵐ[P] fun ω ↦ w ω * (J ω - πB ω) := by
      filter_upwards [hπB_bnd] with ω ⟨h0, _⟩
      rw [inclusionResid_apply, div_sub_one h0.ne']; dsimp only [w, E, J]; ring
    exact (condExp_congr_ae hR_ae).trans (condExp_indicator_mul_sub_ae_eq_zero hm hw_sm
      (fun ω ↦ by by_cases hω : ω ∈ E <;> simp [w, hω]) (hJ_int.indicator (hm _ hE_m)) hEg_int
      hfg_ce (hR_int.congr hR_ae))

/-- Conditional expectation of `paperEIFTerm (G, B) j` (`1 ≤ j`) given `inclFilt` vanishes. -/
theorem condExp_paperEIFTerm_succ_inclFilt_ae_eq_zero_of_nestedB
    {A : ∀ k : Fin (p + 1), Ω → α k} (hA : ∀ k, Measurable (A k)) {Y : Ω → ℝ}
    (hY_meas : Measurable Y) {mB mG : Fin (p + 1) → MeasurableSpace Ω} (hmB : ∀ k, mB k ≤ mΩ)
    (hmG : ∀ k, mG k ≤ mΩ) {SB SG : Fin (p + 1) → Finset (Fin (p + 1))}
    (hnest_B : IsNestedAdjSet mB SB) (hCI_Y_hist : SubsigmaCondIndep (stepSigma A
      (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) ⟨p, Nat.lt_succ_self p⟩)
      (MeasurableSpace.comap Y inferInstance) (⨆ (r : Fin (p + 1))
      (_ : r < ⟨p, Nat.lt_succ_self p⟩), stepSigma A (fun j ↦ mG j ⊔ mB j)
      (fun j ↦ SG j ∪ SB j) r) P)
    (hCI_b_hist : ∀ (k : Fin (p + 1)) (hk : k.1 + 1 < p + 1), SubsigmaCondIndep (stepSigma A
      (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) k) (mG ⟨k.1 + 1, hk⟩ ⊔ mB ⟨k.1 + 1, hk⟩)
      (⨆ (r : Fin (p + 1)) (_ : r < k), stepSigma A (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j)
      r) P) (a : ∀ k : Fin (p + 1), α k) (chi : ℝ) (hpos_GB : ∀ r : Fin (p + 1), ∀ᵐ ω ∂P,
      P[(activeStepEvent A (fun j ↦ SG j ∪ SB j) a r).indicator (fun _ ↦ (1 : ℝ)) |
        mG r ⊔ mB r] ω ≠ 0) {j : Fin (p + 2)} (hj1 : 1 ≤ j.1) (hTerm_int : Integrable
      (paperEIFTerm P A Y (fun r ↦ mG r ⊔ mB r) (fun r ↦ SG r ∪ SB r) a chi j) P) :
    P[paperEIFTerm P A Y (fun r ↦ mG r ⊔ mB r) (fun r ↦ SG r ∪ SB r) a chi j |
        inclFilt A mG mB SG SB ⟨j.1 - 1, by omega⟩] =ᵐ[P] 0 := by
  let mGB := fun r ↦ mG r ⊔ mB r; let SGB := fun r ↦ SG r ∪ SB r
  let jm1 : Fin (p + 1) := ⟨j.1 - 1, by omega⟩; let m := inclFilt A mG mB SG SB jm1
  let E := activeStepEvent A SGB a jm1
  let f := if j.1 < p + 1 then bSeq P A Y mGB SGB a j.1 else Y
  let g := condExpOnEvent P (mGB jm1) E f
  let w := fun ω ↦ E.indicator (fun _ ↦ (1 : ℝ)) ω / lambdaProd P A mGB SGB a j.1 ω
  have hmGB : ∀ r, mGB r ≤ mΩ := fun r ↦ sup_le (hmG r) (hmB r)
  have hm : m ≤ mΩ := inclFilt_le hA hmG hmB SG SB jm1
  have hm_step : stepSigma A mGB SGB jm1 ≤ m := stepSigma_le_inclFilt A mG mB SG SB le_rfl
  have hE_step : MeasurableSet[stepSigma A mGB SGB jm1] E := by
    rw [stepSigma_def, adjSigma_def, sup_assoc]
    exact (le_sup_right (α := MeasurableSpace Ω)) _
      (measurableSet_stepTrt_activeStepEvent A SGB a jm1)
  have hE_m : MeasurableSet[m] E := hm_step _ hE_step
  have hact_eq : E = fullTrtPrefixEvent A a j.1 := by
    dsimp only [E]; rw [activeStepEvent_union_of_nested_right hnest_B SG, Nat.sub_add_cancel hj1]
  have hb_eq : ∀ ω, (if j.1 = 0 then chi else bSeq P A Y mGB SGB a (j.1 - 1) ω) = g ω := by
    intro ω; simp only [Nat.ne_of_gt hj1, ↓reduceIte, g, f, E]; by_cases hj : j.1 < p + 1
    · have hbf := bSeq_fin_eq P A Y mGB SGB a jm1; simp only [hj, ↓reduceIte]
      rw [show jm1.1 + 1 = j.1 by simp [jm1]; omega] at hbf; rw [hbf]
    · have hjm1p : jm1 = ⟨p, Nat.lt_succ_self p⟩ := Fin.ext (by simp [jm1]; omega)
      simp only [hj, ↓reduceIte, hjm1p, show j.1 - 1 = p by omega, bSeq_p_eq]
  have hTerm_eq : paperEIFTerm P A Y mGB SGB a chi j = fun ω ↦ w ω * (f ω - g ω) := by
    ext ω; rw [paperEIFTerm_apply, ← hact_eq, ← hb_eq]; dsimp only [w, f, g, E, jm1]
    by_cases hj : j.1 < p + 1 <;> simp only [hj, ↓reduceIte]
  have hlam_sm : StronglyMeasurable[m] (lambdaProd P A mGB SGB a j.1) :=
    stronglyMeasurable_lambdaProd_of_le j.1 (fun r hr ↦ (mC_le_adjSigma' mGB SGB r).trans
      ((adjSigma_le_stepSigma' mGB SGB r).trans (stepSigma_le_inclFilt A mG mB SG SB
        (Fin.le_def.mpr (by simp [jm1]; omega))))) a
  have hf_int : Integrable (E.indicator f) P := by
    have hlam_bnd := lambdaProd_pos_le_one hA mGB SGB a hpos_GB j.1
    have hdiff_ae : E.indicator (fun ω ↦ f ω - g ω) =ᵐ[P] fun ω ↦
        lambdaProd P A mGB SGB a j.1 ω * (w ω * (f ω - g ω)) := by
      filter_upwards [hlam_bnd] with ω ⟨hd0, _⟩
      by_cases hω : ω ∈ E <;> simp [w, hω]; field_simp [hd0.ne']
    have hdiff_int := Integrable.mono' (hTerm_eq ▸ hTerm_int).norm (((hlam_sm.mono
      hm).aestronglyMeasurable.mul (hTerm_eq ▸ hTerm_int).aestronglyMeasurable).congr
        hdiff_ae.symm) <| by
      filter_upwards [hlam_bnd] with ω ⟨hd0, hd1⟩; by_cases hω : ω ∈ E
      · simp only [Set.indicator_of_mem hω, Real.norm_eq_abs, abs_mul, w, abs_div, abs_one,
          abs_of_pos hd0]; exact le_mul_of_one_le_left (abs_nonneg _) (one_le_one_div hd0 hd1)
      · simp only [Set.indicator_of_notMem hω, norm_zero]; positivity
    by_contra hnot
    have hg0 : g = 0 := by ext ω; simp [g, condExpOnEvent_apply, condExp_of_not_integrable hnot]
    exact hnot ((show E.indicator (fun ω ↦ f ω - g ω) = E.indicator f by
      ext ω; by_cases hω : ω ∈ E <;> simp [hω, hg0]) ▸ hdiff_int)
  have hg_int := integrable_indicator_condExpOnEvent (hmGB jm1) (hm _ hE_m) hf_int
  have hdrop : P[E.indicator f | m] =ᵐ[P] P[E.indicator f | stepSigma A mGB SGB jm1] := by
    dsimp only [m]; rw [inclFilt_def]
    by_cases hj : j.1 < p + 1
    · have hj_succ : jm1.1 + 1 < p + 1 := by simp [jm1]; omega
      simp only [f, hj, ↓reduceIte] at hf_int ⊢
      exact condExp_indicator_drop_of_subsigmaCondIndep (stepSigma_le hA hmGB SGB jm1)
        (hmGB ⟨jm1.1 + 1, hj_succ⟩) (iSup₂_le fun r _ ↦ stepSigma_le hA hmGB SGB r) hE_step
        (by convert stronglyMeasurable_bSeq P A Y mGB SGB a hj; simp [jm1]; omega) hf_int
        (hCI_b_hist jm1 hj_succ)
    · have hjm1p : jm1 = ⟨p, Nat.lt_succ_self p⟩ := Fin.ext (by simp [jm1]; have := j.2; omega)
      simp only [f, hj, ↓reduceIte] at hf_int ⊢; rw [hjm1p] at hE_step ⊢
      exact condExp_indicator_drop_of_subsigmaCondIndep (stepSigma_le hA hmGB SGB _)
        hY_meas.comap_le (iSup₂_le fun r _ ↦ stepSigma_le hA hmGB SGB r) hE_step
        (Measurable.of_comap_le le_rfl).stronglyMeasurable hf_int hCI_Y_hist
  have hce_f : P[E.indicator f | m] =ᵐ[P] E.indicator g := by
    have h1 := condExp_indicator (m := stepSigma A mGB SGB jm1) hf_int hE_step
    simp only [Set.indicator_indicator, Set.inter_self] at h1
    have h2 : E.indicator (condExpOnEvent P (mGB jm1) E (E.indicator f)) = E.indicator g := by
      ext ω; by_cases hω : ω ∈ E <;> simp [g, hω, condExpOnEvent_apply, Set.indicator_indicator]
    have hatom := indicator_condExpOnEvent_ae_eq_indicator_condExp (hmGB jm1) (sup_le
      (pastTrtSigma_le hA (SGB jm1) jm1) (hA jm1).comap_le)
      (measurableSet_stepTrt_activeStepEvent A SGB a jm1)
      (fun _ ht ↦ activeStepEvent_atom A SGB a jm1 ht) hf_int
    rw [← sup_assoc, ← adjSigma_def, ← stepSigma_def] at hatom
    exact hdrop.trans (h1.trans (h2 ▸ hatom.symm))
  have hg_sm : StronglyMeasurable[m] g := (stronglyMeasurable_condExpOnEvent P (mGB jm1) E f).mono
    ((mC_le_adjSigma' mGB SGB jm1).trans ((adjSigma_le_stepSigma' mGB SGB jm1).trans hm_step))
  have hw_sm : StronglyMeasurable[m] w := ((stronglyMeasurable_const.indicator
    hE_m).measurable.div hlam_sm.measurable).stronglyMeasurable
  rw [hTerm_eq]; exact condExp_indicator_mul_sub_ae_eq_zero hm hw_sm
    (fun ω ↦ by by_cases hω : ω ∈ E <;> simp [w, hω]) hf_int hg_int
    (hce_f.trans (.of_eq (condExp_of_stronglyMeasurable hm (hg_sm.indicator hE_m) hg_int).symm))
    (hTerm_eq ▸ hTerm_int)

/-- Contrast variance decomposition for `trueEIF`: nested `B` with history-indep `(G, B)`. -/
theorem lemma4_1_trueEIF_contrast_variance_of_nestedB_historyIndep_eq {ι : Type*} [Fintype ι]
    (c : ι → ℝ) {A : ∀ k : Fin (p + 1), Ω → α k} (hA : ∀ k, Measurable (A k)) {Y : Ω → ℝ}
    (hY_meas : Measurable Y) {mB mG : Fin (p + 1) → MeasurableSpace Ω} (hmB : ∀ k, mB k ≤ mΩ)
    (hmG : ∀ k, mG k ≤ mΩ) {SB SG : Fin (p + 1) → Finset (Fin (p + 1))}
    (hnest_B : IsNestedAdjSet mB SB) (hCI_A : ∀ k : Fin (p + 1), SubsigmaCondIndep
      (adjSigma A mB SB k) (MeasurableSpace.comap (A k) inferInstance) (adjSigma A mG SG k) P)
    (hCI_Y_hist : SubsigmaCondIndep (stepSigma A (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j)
      ⟨p, Nat.lt_succ_self p⟩) (MeasurableSpace.comap Y inferInstance) (⨆ (r : Fin (p + 1))
      (_ : r < ⟨p, Nat.lt_succ_self p⟩), stepSigma A (fun j ↦ mG j ⊔ mB j)
      (fun j ↦ SG j ∪ SB j) r) P) (hCI_b_hist : ∀ (k : Fin (p + 1)) (hk : k.1 + 1 < p + 1),
      SubsigmaCondIndep (stepSigma A (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) k)
      (mG ⟨k.1 + 1, hk⟩ ⊔ mB ⟨k.1 + 1, hk⟩) (⨆ (r : Fin (p + 1)) (_ : r < k), stepSigma A
      (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) r) P) (a : ι → (∀ k : Fin (p + 1), α k))
    (chi : ι → ℝ) (hstep_incl : ∀ i : ι, ∀ k : Fin (p + 1), (bSeq P A Y (fun j ↦ mG j ⊔ mB j)
      (fun j ↦ SG j ∪ SB j) (a i) k.1 =ᵐ[P] bSeq P A Y mB SB (a i) k.1) ∨ SubsigmaCondIndep
      (adjSigma A mB SB k) (MeasurableSpace.comap (A k) inferInstance) (adjSigma A mG SG k ⊔
      ⨆ (j : Fin (p + 1)) (_ : j < k), stepSigma A (fun j ↦ mG j ⊔ mB j)
      (fun j ↦ SG j ∪ SB j) j) P) (hpos_GB : ∀ i : ι, ∀ k : Fin (p + 1), ∀ᵐ ω ∂P,
      P[(activeStepEvent A (fun j ↦ SG j ∪ SB j) (a i) k).indicator (fun _ ↦ (1 : ℝ)) |
        mG k ⊔ mB k] ω ≠ 0) (hint_lamB : ∀ i : ι, ∀ k : Fin (p + 1), Integrable (fun ω ↦
      (fullTrtPrefixEvent A (a i) k.1).indicator (fun _ ↦ (1 : ℝ)) ω /
        lambdaProd P A mB SB (a i) k.1 ω) P) (hTerm_Lp : ∀ i : ι, ∀ j : Fin (p + 2), MemLp
      (paperEIFTerm P A Y (fun r ↦ mG r ⊔ mB r) (fun r ↦ SG r ∪ SB r) (a i) (chi i) j) 2 P)
    (hR_Lp : ∀ i : ι, ∀ k : Fin (p + 1), MemLp (inclusionResid P A Y mB mG SB SG (a i) k) 2 P) :
    asymptoticVariance P (contrastEIF c fun i ↦ trueEIF P A Y mB SB (a i) (chi i)) =
      asymptoticVariance P (contrastEIF c fun i ↦ trueEIF P A Y (fun j ↦ mG j ⊔ mB j)
        (fun j ↦ SG j ∪ SB j) (a i) (chi i)) + ∑ k : Fin (p + 1), asymptoticVariance P
        (contrastEIF c fun i ↦ inclusionResid P A Y mB mG SB SG (a i) k) := by
  classical
  let mGB := fun j ↦ mG j ⊔ mB j; let SGB := fun j ↦ SG j ∪ SB j
  let S := fun j ↦ contrastEIF c fun i ↦ paperEIFTerm P A Y mGB SGB (a i) (chi i) j
  let T := fun k ↦ contrastEIF c fun i ↦ inclusionResid P A Y mB mG SB SG (a i) k
  have hmGB : ∀ r, mGB r ≤ mΩ := fun r ↦ sup_le (hmG r) (hmB r)
  have hGB_ae : contrastEIF c (fun i ↦ trueEIF P A Y mGB SGB (a i) (chi i)) =ᵐ[P]
      fun ω ↦ ∑ j : Fin (p + 2), S j ω := by
    filter_upwards [ae_all_iff.mpr fun i ↦ trueEIF_GB_ae_eq_paperEIF_of_nestedB hA Y hmB hmG
      hnest_B hCI_A (a i) (chi i) (hpos_GB i) (hint_lamB i)] with ω hω
    simp only [contrastEIF_apply, S, mGB, SGB, hω, paperEIF_eq_sum_paperEIFTerm,
      Finset.mul_sum]; exact Finset.sum_comm
  have hdecomp_c : contrastEIF c (fun i ↦ trueEIF P A Y mB SB (a i) (chi i)) =ᵐ[P] fun ω ↦
      contrastEIF c (fun i ↦ trueEIF P A Y mGB SGB (a i) (chi i)) ω + ∑ k, T k ω := by
    filter_upwards [ae_all_iff.mpr fun i ↦ trueEIF_ae_eq_add_sum_inclusionResid_of_nestedB hA Y
      hmB hmG hnest_B hCI_A (a i) (chi i) (hpos_GB i) (hint_lamB i)] with ω hω
    simp only [contrastEIF_apply, T, mGB, SGB, hω, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum]; exact congrArg (_ + ·) Finset.sum_comm
  have hc_Lp : ∀ {F : ι → Ω → ℝ}, (∀ i, MemLp (F i) 2 P) → MemLp (contrastEIF c F) 2 P :=
    fun hF ↦ by rw [contrastEIF_def]; exact memLp_finsetSum _ fun i _ ↦ (hF i).const_mul _
  have hS_Lp : ∀ j, MemLp (S j) 2 P := fun j ↦ hc_Lp fun i ↦ hTerm_Lp i j
  have hT_Lp : ∀ k, MemLp (T k) 2 P := fun k ↦ hc_Lp fun i ↦ hR_Lp i k
  let m_res : Fin (p + 1) → MeasurableSpace Ω := fun k ↦
    adjSigma A mGB SGB k ⊔ ⨆ (w : Fin (p + 1)) (_ : w < k), stepSigma A mGB SGB w
  have hm_res : ∀ k, m_res k ≤ mΩ := fun k ↦ sup_le (adjSigma_le hA hmGB SGB k) (iSup₂_le
    fun w _ ↦ stepSigma_le hA hmGB SGB w)
  have hce_R : ∀ i k, P[inclusionResid P A Y mB mG SB SG (a i) k | m_res k] =ᵐ[P] 0 := fun i k ↦
    condExp_inclusionResid_ae_eq_zero_of_nestedB_historyIndep hA Y hmB hmG hnest_B hCI_A (a i) k
      (hstep_incl i k) (hpos_GB i) ((hR_Lp i k).integrable one_le_two)
  have hlt : ∀ {i₁ i₂ u v}, u < v → cov[inclusionResid P A Y mB mG SB SG (a i₁) u,
      inclusionResid P A Y mB mG SB SG (a i₂) v; P] = 0 := fun {i₁ i₂ u v} huv ↦
    covariance_eq_zero_of_condExp_ae_zero (hm_res v) (hR_Lp i₂ v) (hR_Lp i₁ u)
      ((stronglyMeasurable_inclusionResid_of_nestedB Y hnest_B (a i₁) u).mono (le_sup_of_le_right
        (le_iSup_of_le u (le_iSup_of_le huv le_rfl)) : stepSigma A mGB SGB u ≤ m_res v)
      ).aestronglyMeasurable (hce_R i₂ v)
  have hcov_c : ∀ {F G : ι → Ω → ℝ}, (∀ i, MemLp (F i) 2 P) → (∀ i, MemLp (G i) 2 P) →
      (∀ i₁ i₂, cov[F i₁, G i₂; P] = 0) → cov[contrastEIF c F, contrastEIF c G; P] = 0 := by
    intro F G hF hG h0; simp only [contrastEIF_def]; rw [covariance_fun_sum_fun_sum
      (fun i ↦ (hF i).const_mul _) (fun i ↦ (hG i).const_mul _)]
    exact Finset.sum_eq_zero fun i₁ _ ↦ Finset.sum_eq_zero fun i₂ _ ↦ by rw
      [covariance_const_mul_left, covariance_const_mul_right, h0 i₁ i₂, mul_zero, mul_zero]
  have hcov_sum : cov[contrastEIF c fun i ↦ trueEIF P A Y mGB SGB (a i) (chi i),
      fun ω ↦ ∑ k : Fin (p + 1), T k ω; P] = 0 := by
    rw [TauCeti.covariance_congr_ae hGB_ae .rfl, covariance_fun_sum_fun_sum hS_Lp hT_Lp]
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦
      hcov_c (fun i ↦ hTerm_Lp i j) (fun i ↦ hR_Lp i k) fun i₁ i₂ ↦ ?_
    by_cases hjk : j.1 ≤ k.1
    · exact covariance_eq_zero_of_condExp_ae_zero (hm_res k) (hR_Lp i₂ k) (hTerm_Lp i₁ j)
        (stronglyMeasurable_paperEIFTerm_of_nestedB_le Y hnest_B (a i₁) (chi i₁)
          hjk).aestronglyMeasurable (hce_R i₂ k)
    · rw [covariance_comm]; exact covariance_eq_zero_of_condExp_ae_zero
        (inclFilt_le hA hmG hmB SG SB _) (hTerm_Lp i₁ j) (hR_Lp i₂ k)
        ((stronglyMeasurable_inclusionResid_of_nestedB Y hnest_B (a i₂) k).mono
          (stepSigma_le_inclFilt A mG mB SG SB (Fin.le_def.mpr (by dsimp; omega)))
        ).aestronglyMeasurable (condExp_paperEIFTerm_succ_inclFilt_ae_eq_zero_of_nestedB hA
          hY_meas hmB hmG hnest_B hCI_Y_hist hCI_b_hist (a i₁) (chi i₁) (hpos_GB i₁)
          (by omega) ((hTerm_Lp i₁ j).integrable one_le_two))
  have hvar_sum : Var[fun ω ↦ ∑ k : Fin (p + 1), T k ω; P] = ∑ k : Fin (p + 1), Var[T k; P] := by
    rw [variance_fun_sum hT_Lp]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i (fun k _ hki ↦ hcov_c (fun r ↦ hR_Lp r i) (fun r ↦ hR_Lp r k)
      fun i₁ i₂ ↦ (lt_or_gt_of_ne hki.symm).elim hlt fun h ↦ (covariance_comm _ _).trans
        (hlt h)) fun hi ↦ (hi (Finset.mem_univ i)).elim, covariance_self (hT_Lp i).aemeasurable]
  rw [asymptoticVariance_def, variance_congr hdecomp_c,
    variance_fun_add ((memLp_finsetSum Finset.univ fun j _ ↦ hS_Lp j).ae_eq hGB_ae.symm)
      (memLp_finsetSum Finset.univ fun k _ ↦ hT_Lp k), hcov_sum, mul_zero, add_zero, hvar_sum]
  simp only [asymptoticVariance_def, T, mGB, SGB]

/-- Contrast variance reduction for `trueEIF`: nested `B` with history-indep `(G, B)`. -/
theorem lemma4_1_trueEIF_contrast_variance_of_nestedB_historyIndep {ι : Type*} [Fintype ι]
    (c : ι → ℝ) {A : ∀ k : Fin (p + 1), Ω → α k} (hA : ∀ k, Measurable (A k)) {Y : Ω → ℝ}
    (hY_meas : Measurable Y) {mB mG : Fin (p + 1) → MeasurableSpace Ω} (hmB : ∀ k, mB k ≤ mΩ)
    (hmG : ∀ k, mG k ≤ mΩ) {SB SG : Fin (p + 1) → Finset (Fin (p + 1))}
    (hnest_B : IsNestedAdjSet mB SB) (hCI_A : ∀ k : Fin (p + 1), SubsigmaCondIndep
      (adjSigma A mB SB k) (MeasurableSpace.comap (A k) inferInstance) (adjSigma A mG SG k) P)
    (hCI_Y_hist : SubsigmaCondIndep (stepSigma A (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j)
      ⟨p, Nat.lt_succ_self p⟩) (MeasurableSpace.comap Y inferInstance) (⨆ (r : Fin (p + 1))
      (_ : r < ⟨p, Nat.lt_succ_self p⟩), stepSigma A (fun j ↦ mG j ⊔ mB j)
      (fun j ↦ SG j ∪ SB j) r) P) (hCI_b_hist : ∀ (k : Fin (p + 1)) (hk : k.1 + 1 < p + 1),
      SubsigmaCondIndep (stepSigma A (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) k)
      (mG ⟨k.1 + 1, hk⟩ ⊔ mB ⟨k.1 + 1, hk⟩) (⨆ (r : Fin (p + 1)) (_ : r < k), stepSigma A
      (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) r) P) (a : ι → (∀ k : Fin (p + 1), α k))
    (chi : ι → ℝ) (hstep_incl : ∀ i : ι, ∀ k : Fin (p + 1), (bSeq P A Y (fun j ↦ mG j ⊔ mB j)
      (fun j ↦ SG j ∪ SB j) (a i) k.1 =ᵐ[P] bSeq P A Y mB SB (a i) k.1) ∨ SubsigmaCondIndep
      (adjSigma A mB SB k) (MeasurableSpace.comap (A k) inferInstance) (adjSigma A mG SG k ⊔
      ⨆ (j : Fin (p + 1)) (_ : j < k), stepSigma A (fun j ↦ mG j ⊔ mB j)
      (fun j ↦ SG j ∪ SB j) j) P) (hpos_GB : ∀ i : ι, ∀ k : Fin (p + 1), ∀ᵐ ω ∂P,
      P[(activeStepEvent A (fun j ↦ SG j ∪ SB j) (a i) k).indicator (fun _ ↦ (1 : ℝ)) |
        mG k ⊔ mB k] ω ≠ 0) (hint_lamB : ∀ i : ι, ∀ k : Fin (p + 1), Integrable (fun ω ↦
      (fullTrtPrefixEvent A (a i) k.1).indicator (fun _ ↦ (1 : ℝ)) ω /
        lambdaProd P A mB SB (a i) k.1 ω) P) (hTerm_Lp : ∀ i : ι, ∀ j : Fin (p + 2), MemLp
      (paperEIFTerm P A Y (fun r ↦ mG r ⊔ mB r) (fun r ↦ SG r ∪ SB r) (a i) (chi i) j) 2 P)
    (hR_Lp : ∀ i : ι, ∀ k : Fin (p + 1), MemLp (inclusionResid P A Y mB mG SB SG (a i) k) 2 P) :
    asymptoticVariance P (contrastEIF c fun i ↦
        trueEIF P A Y (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) (a i) (chi i)) ≤
      asymptoticVariance P (contrastEIF c fun i ↦ trueEIF P A Y mB SB (a i) (chi i)) :=
  (lemma4_1_trueEIF_contrast_variance_of_nestedB_historyIndep_eq c hA hY_meas hmB hmG hnest_B
      hCI_A hCI_Y_hist hCI_b_hist a chi hstep_incl hpos_GB hint_lamB hTerm_Lp hR_Lp) ▸
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ by
      rw [asymptoticVariance_def]; exact variance_nonneg _ P)

/-- Single-regime variance decomposition: nested `B` with history-indep `(G, B)`. -/
theorem lemma4_1_trueEIF_variance_of_nestedB_historyIndep_eq {A : ∀ k : Fin (p + 1), Ω → α k}
    (hA : ∀ k, Measurable (A k)) {Y : Ω → ℝ} (hY_meas : Measurable Y)
    {mB mG : Fin (p + 1) → MeasurableSpace Ω} (hmB : ∀ k, mB k ≤ mΩ) (hmG : ∀ k, mG k ≤ mΩ)
    {SB SG : Fin (p + 1) → Finset (Fin (p + 1))} (hnest_B : IsNestedAdjSet mB SB)
    (hCI_A : ∀ k : Fin (p + 1), SubsigmaCondIndep (adjSigma A mB SB k)
      (MeasurableSpace.comap (A k) inferInstance) (adjSigma A mG SG k) P)
    (hCI_Y_hist : SubsigmaCondIndep (stepSigma A (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j)
      ⟨p, Nat.lt_succ_self p⟩) (MeasurableSpace.comap Y inferInstance) (⨆ (r : Fin (p + 1))
      (_ : r < ⟨p, Nat.lt_succ_self p⟩), stepSigma A (fun j ↦ mG j ⊔ mB j)
      (fun j ↦ SG j ∪ SB j) r) P) (hCI_b_hist : ∀ (k : Fin (p + 1)) (hk : k.1 + 1 < p + 1),
      SubsigmaCondIndep (stepSigma A (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) k)
      (mG ⟨k.1 + 1, hk⟩ ⊔ mB ⟨k.1 + 1, hk⟩) (⨆ (r : Fin (p + 1)) (_ : r < k), stepSigma A
      (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) r) P) (a : ∀ k : Fin (p + 1), α k) (chi : ℝ)
    (hstep_incl : ∀ k : Fin (p + 1), (bSeq P A Y (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j)
      a k.1 =ᵐ[P] bSeq P A Y mB SB a k.1) ∨ SubsigmaCondIndep (adjSigma A mB SB k)
      (MeasurableSpace.comap (A k) inferInstance) (adjSigma A mG SG k ⊔ ⨆ (j : Fin (p + 1))
      (_ : j < k), stepSigma A (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) j) P)
    (hpos_GB : ∀ k : Fin (p + 1), ∀ᵐ ω ∂P, P[(activeStepEvent A (fun j ↦ SG j ∪ SB j) a
      k).indicator (fun _ ↦ (1 : ℝ)) | mG k ⊔ mB k] ω ≠ 0) (hint_lamB : ∀ k : Fin (p + 1),
      Integrable (fun ω ↦ (fullTrtPrefixEvent A a k.1).indicator (fun _ ↦ (1 : ℝ)) ω /
        lambdaProd P A mB SB a k.1 ω) P) (hTerm_Lp : ∀ j : Fin (p + 2), MemLp (paperEIFTerm P A Y
      (fun r ↦ mG r ⊔ mB r) (fun r ↦ SG r ∪ SB r) a chi j) 2 P)
    (hR_Lp : ∀ k : Fin (p + 1), MemLp (inclusionResid P A Y mB mG SB SG a k) 2 P) :
    asymptoticVariance P (trueEIF P A Y mB SB a chi) =
      asymptoticVariance P (trueEIF P A Y (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) a chi) +
        ∑ k : Fin (p + 1), asymptoticVariance P (inclusionResid P A Y mB mG SB SG a k) := by
  simpa only [contrastEIF_def, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
    Finset.sum_singleton, one_mul] using
    lemma4_1_trueEIF_contrast_variance_of_nestedB_historyIndep_eq (ι := Unit) (fun _ ↦ 1) hA
      hY_meas hmB hmG hnest_B hCI_A hCI_Y_hist hCI_b_hist (fun _ ↦ a) (fun _ ↦ chi)
      (fun _ ↦ hstep_incl) (fun _ ↦ hpos_GB) (fun _ ↦ hint_lamB) (fun _ ↦ hTerm_Lp)
      (fun _ ↦ hR_Lp)

/-- Single-regime variance reduction: nested `B` with history-indep `(G, B)`. -/
theorem lemma4_1_trueEIF_variance_of_nestedB_historyIndep {A : ∀ k : Fin (p + 1), Ω → α k}
    (hA : ∀ k, Measurable (A k)) {Y : Ω → ℝ} (hY_meas : Measurable Y)
    {mB mG : Fin (p + 1) → MeasurableSpace Ω} (hmB : ∀ k, mB k ≤ mΩ) (hmG : ∀ k, mG k ≤ mΩ)
    {SB SG : Fin (p + 1) → Finset (Fin (p + 1))} (hnest_B : IsNestedAdjSet mB SB)
    (hCI_A : ∀ k : Fin (p + 1), SubsigmaCondIndep (adjSigma A mB SB k)
      (MeasurableSpace.comap (A k) inferInstance) (adjSigma A mG SG k) P)
    (hCI_Y_hist : SubsigmaCondIndep (stepSigma A (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j)
      ⟨p, Nat.lt_succ_self p⟩) (MeasurableSpace.comap Y inferInstance) (⨆ (r : Fin (p + 1))
      (_ : r < ⟨p, Nat.lt_succ_self p⟩), stepSigma A (fun j ↦ mG j ⊔ mB j)
      (fun j ↦ SG j ∪ SB j) r) P) (hCI_b_hist : ∀ (k : Fin (p + 1)) (hk : k.1 + 1 < p + 1),
      SubsigmaCondIndep (stepSigma A (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) k)
      (mG ⟨k.1 + 1, hk⟩ ⊔ mB ⟨k.1 + 1, hk⟩) (⨆ (r : Fin (p + 1)) (_ : r < k), stepSigma A
      (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) r) P) (a : ∀ k : Fin (p + 1), α k) (chi : ℝ)
    (hstep_incl : ∀ k : Fin (p + 1), (bSeq P A Y (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j)
      a k.1 =ᵐ[P] bSeq P A Y mB SB a k.1) ∨ SubsigmaCondIndep (adjSigma A mB SB k)
      (MeasurableSpace.comap (A k) inferInstance) (adjSigma A mG SG k ⊔ ⨆ (j : Fin (p + 1))
      (_ : j < k), stepSigma A (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) j) P)
    (hpos_GB : ∀ k : Fin (p + 1), ∀ᵐ ω ∂P, P[(activeStepEvent A (fun j ↦ SG j ∪ SB j) a
      k).indicator (fun _ ↦ (1 : ℝ)) | mG k ⊔ mB k] ω ≠ 0) (hint_lamB : ∀ k : Fin (p + 1),
      Integrable (fun ω ↦ (fullTrtPrefixEvent A a k.1).indicator (fun _ ↦ (1 : ℝ)) ω /
        lambdaProd P A mB SB a k.1 ω) P) (hTerm_Lp : ∀ j : Fin (p + 2), MemLp (paperEIFTerm P A Y
      (fun r ↦ mG r ⊔ mB r) (fun r ↦ SG r ∪ SB r) a chi j) 2 P)
    (hR_Lp : ∀ k : Fin (p + 1), MemLp (inclusionResid P A Y mB mG SB SG a k) 2 P) :
    asymptoticVariance P (trueEIF P A Y (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) a chi) ≤
      asymptoticVariance P (trueEIF P A Y mB SB a chi) :=
  (lemma4_1_trueEIF_variance_of_nestedB_historyIndep_eq hA hY_meas hmB hmG hnest_B hCI_A
      hCI_Y_hist hCI_b_hist a chi hstep_incl hpos_GB hint_lamB hTerm_Lp hR_Lp) ▸
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ by
      rw [asymptoticVariance_def]; exact variance_nonneg _ P)

end ExtensionOrthogonality

end Papers.arxiv_2410_01000
