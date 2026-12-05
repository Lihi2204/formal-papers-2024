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

public import Papers.arxiv_2410_01000.ExclusionWeights
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import TauCeti.MeasureTheory.Function.ConditionalExpectation

/-!
# Exclusion Filtration Projection and Martingale Increment Properties (Lemma 4.2)

Middle step of Lemma 4.2 from `arXiv:2410.01000v2` (Section 4 and Appendix) formalized under
standard Lean axioms: termwise decomposition `trueEIFTerm` of `trueEIF`, exclusion projection
filtration `exclFilt`, conditional-expectation projection `condExp_trueEIFTerm_ae_eq_of_exclusion`,
$L^2$-transfer `memLp_trueEIFTerm_of_exclusion`, and martingale increment vanishing with respect to
both `stepSigma` and the joint history filtration `histGB`.

## Main declarations

- `Papers.«arxiv-2410.01000».trueEIFTerm`, `Papers.«arxiv-2410.01000».trueEIFTerm_zero`,
  `Papers.«arxiv-2410.01000».trueEIFTerm_succ`,
  `Papers.«arxiv-2410.01000».trueEIF_eq_sum_trueEIFTerm`
- `Papers.«arxiv-2410.01000».exclFilt`, `Papers.«arxiv-2410.01000».exclFilt_le`,
  `Papers.«arxiv-2410.01000».stronglyMeasurable_trueEIFTerm`,
  `Papers.«arxiv-2410.01000».condExp_trueEIFTerm_ae_eq_of_exclusion`,
  `Papers.«arxiv-2410.01000».memLp_trueEIFTerm_of_exclusion`
- `Papers.«arxiv-2410.01000».histGB`, `Papers.«arxiv-2410.01000».histGB_le`,
  `Papers.«arxiv-2410.01000».stepSigma_le_histGB`,
  `Papers.«arxiv-2410.01000».stepSigma_G_le_histGB`,
  `Papers.«arxiv-2410.01000».exclFilt_GB_le_histGB`,
  `Papers.«arxiv-2410.01000».exclFilt_le_histGB`,
  `Papers.«arxiv-2410.01000».histGB_eq_stepSigma_of_nested`,
  `Papers.«arxiv-2410.01000».condExp_trueEIFTerm_succ_eq_zero`,
  `Papers.«arxiv-2410.01000».integral_trueEIFTerm_succ_eq_zero`,
  `Papers.«arxiv-2410.01000».condExp_trueEIFTerm_succ_histGB_ae_eq_zero`,
  `Papers.«arxiv-2410.01000».condExp_trueEIFTerm_succ_histGB_ae_eq_zero_GB`

## Source correspondence

`Main.tex` (`arXiv:2410.01000v2`):
- Section 4 (`\label{lemma:2}`, `\label{eq:lemma2.1}`, `\label{eq:lemma2.2}`) and Appendix
  "Proof of Lemma 4.2" (`Main.tex:723-892`).

## Formalization notes

None in this module; full discussion of non-nested `paperEIF` discrepancies in Lemma 4.2 is
recorded in `ExclusionVariance.lean`.
-/

public section

namespace Papers.arxiv_2410_01000

open MeasureTheory ProbabilityTheory Filter TauCeti.Probability
open scoped BigOperators ENNReal ProbabilityTheory Topology

/-! ### 1. Termwise EIF Decomposition and Exclusion Filtration Projection -/

section TermDefs

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {p : ℕ} {α : Fin (p + 1) → Type*}

/-- Term `t : Fin (p + 2)` in the additive expansion of `trueEIF P A Y mC S a chi`, indexed in
chronological order: `t = 0` gives `bSeq ... 0 - chi`, `1 ≤ t ≤ p` gives `trueWeight ... t *
(bSeq ... t - bSeq ... (t - 1))`, and `t = p + 1` gives `trueWeight ... (p + 1) *
(Y - bSeq ... p)`. -/
noncomputable def trueEIFTerm (P : Measure Ω) (A : ∀ k : Fin (p + 1), Ω → α k) (Y : Ω → ℝ)
    (mC : Fin (p + 1) → MeasurableSpace Ω) (S : Fin (p + 1) → Finset (Fin (p + 1)))
    (a : ∀ k : Fin (p + 1), α k) (chi : ℝ) (t : Fin (p + 2)) (ω : Ω) : ℝ :=
  if _ht : t.1 < p + 1 then
    trueWeight P A mC S a t.1 ω *
      (bSeq P A Y mC S a t.1 ω -
        if t.1 = 0 then chi else bSeq P A Y mC S a (t.1 - 1) ω)
  else
    trueWeight P A mC S a (p + 1) ω * (Y ω - bSeq P A Y mC S a p ω)

lemma trueEIFTerm_def (P : Measure Ω) (A : ∀ k : Fin (p + 1), Ω → α k) (Y : Ω → ℝ)
    (mC : Fin (p + 1) → MeasurableSpace Ω) (S : Fin (p + 1) → Finset (Fin (p + 1)))
    (a : ∀ k : Fin (p + 1), α k) (chi : ℝ) (t : Fin (p + 2)) :
    trueEIFTerm P A Y mC S a chi t = fun ω ↦
      if t.1 < p + 1 then
        trueWeight P A mC S a t.1 ω *
          (bSeq P A Y mC S a t.1 ω -
            if t.1 = 0 then chi else bSeq P A Y mC S a (t.1 - 1) ω)
      else
        trueWeight P A mC S a (p + 1) ω * (Y ω - bSeq P A Y mC S a p ω) := by rfl

@[simp]
lemma trueEIFTerm_zero (P : Measure Ω) (A : ∀ k : Fin (p + 1), Ω → α k) (Y : Ω → ℝ)
    (mC : Fin (p + 1) → MeasurableSpace Ω) (S : Fin (p + 1) → Finset (Fin (p + 1)))
    (a : ∀ k : Fin (p + 1), α k) (chi : ℝ) (ω : Ω) :
    trueEIFTerm P A Y mC S a chi 0 ω = bSeq P A Y mC S a 0 ω - chi := by
  simp [trueEIFTerm_def, trueWeight_zero]

lemma trueEIFTerm_succ (P : Measure Ω) (A : ∀ k : Fin (p + 1), Ω → α k) (Y : Ω → ℝ)
    (mC : Fin (p + 1) → MeasurableSpace Ω) (S : Fin (p + 1) → Finset (Fin (p + 1)))
    (a : ∀ k : Fin (p + 1), α k) (chi : ℝ) (m : Fin (p + 1)) (ω : Ω) :
    trueEIFTerm P A Y mC S a chi ⟨m.1 + 1, Nat.succ_lt_succ m.2⟩ ω =
      trueWeight P A mC S a (m.1 + 1) ω *
        (bSeq P A Y mC S a (m.1 + 1) ω - bSeq P A Y mC S a m.1 ω) := by
  by_cases hm : m.1 + 1 < p + 1
  · simp [trueEIFTerm_def, hm]
  · have hmp : m.1 = p := by omega
    rw [trueEIFTerm_def]; simp [hmp, bSeq_last]

lemma trueEIFTerm_castSucc (P : Measure Ω) (A : ∀ k : Fin (p + 1), Ω → α k) (Y : Ω → ℝ)
    (mC : Fin (p + 1) → MeasurableSpace Ω) (S : Fin (p + 1) → Finset (Fin (p + 1)))
    (a : ∀ k : Fin (p + 1), α k) (chi : ℝ) (k : Fin (p + 1)) (ω : Ω) :
    trueEIFTerm P A Y mC S a chi k.castSucc ω =
      trueWeight P A mC S a k.1 ω *
        (bSeq P A Y mC S a k.1 ω -
          if k.1 = 0 then chi else bSeq P A Y mC S a (k.1 - 1) ω) := by
  simp [trueEIFTerm_def, k.2]

lemma trueEIFTerm_last (P : Measure Ω) (A : ∀ k : Fin (p + 1), Ω → α k) (Y : Ω → ℝ)
    (mC : Fin (p + 1) → MeasurableSpace Ω) (S : Fin (p + 1) → Finset (Fin (p + 1)))
    (a : ∀ k : Fin (p + 1), α k) (chi : ℝ) (ω : Ω) :
    trueEIFTerm P A Y mC S a chi (Fin.last (p + 1)) ω =
      trueWeight P A mC S a (p + 1) ω * (Y ω - bSeq P A Y mC S a p ω) := by
  simp [trueEIFTerm_def]

/-- `trueEIF` equals the sum over `t : Fin (p + 2)` of `trueEIFTerm`. -/
theorem trueEIF_eq_sum_trueEIFTerm (P : Measure Ω) (A : ∀ k : Fin (p + 1), Ω → α k) (Y : Ω → ℝ)
    (mC : Fin (p + 1) → MeasurableSpace Ω) (S : Fin (p + 1) → Finset (Fin (p + 1)))
    (a : ∀ k : Fin (p + 1), α k) (chi : ℝ) (ω : Ω) :
    trueEIF P A Y mC S a chi ω = ∑ t : Fin (p + 2), trueEIFTerm P A Y mC S a chi t ω := by
  rw [Fin.sum_univ_castSucc, trueEIFTerm_last, add_comm, trueEIF_def]
  simp_rw [trueEIFTerm_castSucc]

end TermDefs

section FiltrationDefs

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {p : ℕ} {α : Fin (p + 1) → Type*}
  [∀ k, MeasurableSpace (α k)]

/-- Exclusion projection sub-$\sigma$-algebra `exclFilt A Y mG SG t` at step `t : Fin (p + 2)`:
`adjSigma A mG SG 0` at `t = 0`, `stepSigma A mG SG (t - 1) ⊔ adjSigma A mG SG t` for
`1 ≤ t ≤ p`, and `stepSigma A mG SG p ⊔ comap Y` at `t = p + 1`. -/
@[implicit_reducible]
def exclFilt (A : ∀ k : Fin (p + 1), Ω → α k) (Y : Ω → ℝ)
    (mG : Fin (p + 1) → MeasurableSpace Ω) (SG : Fin (p + 1) → Finset (Fin (p + 1))) :
    Fin (p + 2) → MeasurableSpace Ω
  | ⟨0, _⟩ => adjSigma A mG SG 0
  | ⟨k + 1, _⟩ =>
    if hk1 : k + 1 < p + 1 then
      stepSigma A mG SG ⟨k, Nat.lt_of_succ_lt hk1⟩ ⊔ adjSigma A mG SG ⟨k + 1, hk1⟩
    else
      stepSigma A mG SG ⟨p, Nat.lt_succ_self p⟩ ⊔ MeasurableSpace.comap Y inferInstance

lemma exclFilt_zero (A : ∀ k : Fin (p + 1), Ω → α k) (Y : Ω → ℝ)
    (mG : Fin (p + 1) → MeasurableSpace Ω) (SG : Fin (p + 1) → Finset (Fin (p + 1))) :
    exclFilt A Y mG SG 0 = adjSigma A mG SG 0 := by rfl

lemma exclFilt_succ_lt (A : ∀ k : Fin (p + 1), Ω → α k) (Y : Ω → ℝ)
    (mG : Fin (p + 1) → MeasurableSpace Ω) (SG : Fin (p + 1) → Finset (Fin (p + 1)))
    {m : Fin (p + 1)} (hm : m.1 + 1 < p + 1) :
    exclFilt A Y mG SG ⟨m.1 + 1, Nat.succ_lt_succ m.2⟩ =
      stepSigma A mG SG m ⊔ adjSigma A mG SG ⟨m.1 + 1, hm⟩ := by
  change (if hk1 : m.1 + 1 < p + 1 then
      stepSigma A mG SG ⟨m.1, Nat.lt_of_succ_lt hk1⟩ ⊔ adjSigma A mG SG ⟨m.1 + 1, hk1⟩
    else _) = _
  simp [hm]

lemma exclFilt_last (A : ∀ k : Fin (p + 1), Ω → α k) (Y : Ω → ℝ)
    (mG : Fin (p + 1) → MeasurableSpace Ω) (SG : Fin (p + 1) → Finset (Fin (p + 1))) :
    exclFilt A Y mG SG (Fin.last (p + 1)) =
      stepSigma A mG SG ⟨p, Nat.lt_succ_self p⟩ ⊔ MeasurableSpace.comap Y inferInstance := by
  change (if hk1 : p + 1 < p + 1 then _ else _) = _; simp

/-- Every `exclFilt A Y mG SG t` is bounded above by the ambient $\sigma$-algebra `mΩ`. -/
lemma exclFilt_le {A : ∀ k : Fin (p + 1), Ω → α k} (hA : ∀ k, Measurable (A k))
    {Y : Ω → ℝ} (hY : Measurable Y) {mG : Fin (p + 1) → MeasurableSpace Ω} (hmG : ∀ k, mG k ≤ mΩ)
    (SG : Fin (p + 1) → Finset (Fin (p + 1))) (t : Fin (p + 2)) :
    exclFilt A Y mG SG t ≤ mΩ := by
  rcases t with ⟨_ | k, hk⟩
  · exact adjSigma_le hA hmG SG 0
  · change (if hk1 : k + 1 < p + 1 then _ else _) ≤ mΩ
    split_ifs with hk1
    · exact sup_le (stepSigma_le hA hmG SG ⟨k, Nat.lt_of_succ_lt hk1⟩)
        (adjSigma_le hA hmG SG ⟨k + 1, hk1⟩)
    · exact sup_le (stepSigma_le hA hmG SG ⟨p, Nat.lt_succ_self p⟩) hY.comap_le

lemma adjSigma_mono {A : ∀ k : Fin (p + 1), Ω → α k}
    {m₁ m₂ : Fin (p + 1) → MeasurableSpace Ω} (hm : ∀ k, m₁ k ≤ m₂ k)
    {S₁ S₂ : Fin (p + 1) → Finset (Fin (p + 1))} (hS : ∀ k, S₁ k ⊆ S₂ k) (k : Fin (p + 1)) :
    adjSigma A m₁ S₁ k ≤ adjSigma A m₂ S₂ k := by
  rw [adjSigma_def, adjSigma_def, pastTrtSigma_def, pastTrtSigma_def]
  have hsub : {j : Fin (p + 1) | j ∈ S₁ k ∧ j < k} ⊆ {j : Fin (p + 1) | j ∈ S₂ k ∧ j < k} :=
    fun _ hj ↦ ⟨hS k hj.1, hj.2⟩
  exact sup_le ((hm k).trans le_sup_left) ((blockSigma_mono (Z := A) hsub).trans le_sup_right)

lemma stepSigma_mono {A : ∀ k : Fin (p + 1), Ω → α k}
    {m₁ m₂ : Fin (p + 1) → MeasurableSpace Ω} (hm : ∀ k, m₁ k ≤ m₂ k)
    {S₁ S₂ : Fin (p + 1) → Finset (Fin (p + 1))} (hS : ∀ k, S₁ k ⊆ S₂ k) (k : Fin (p + 1)) :
    stepSigma A m₁ S₁ k ≤ stepSigma A m₂ S₂ k := by
  rw [stepSigma_def, stepSigma_def]
  exact sup_le ((adjSigma_mono hm hS k).trans le_sup_left) le_sup_right

private lemma stronglyMeasurable_bSeq_diff_exclFilt (P : Measure Ω)
    (A : ∀ k : Fin (p + 1), Ω → α k) (Y : Ω → ℝ) (mG : Fin (p + 1) → MeasurableSpace Ω)
    (SG : Fin (p + 1) → Finset (Fin (p + 1))) (a : ∀ k : Fin (p + 1), α k)
    (kf : Fin (p + 1)) :
    StronglyMeasurable[exclFilt A Y mG SG ⟨kf.1 + 1, Nat.succ_lt_succ kf.2⟩]
      (fun ω ↦ bSeq P A Y mG SG a (kf.1 + 1) ω - bSeq P A Y mG SG a kf.1 ω) := by
  have hm0 : mG kf ≤ stepSigma A mG SG kf := by
    rw [stepSigma_def, adjSigma_def]; exact le_sup_left.trans le_sup_left
  by_cases hk1 : kf.1 + 1 < p + 1
  · rw [exclFilt_succ_lt A Y mG SG hk1]
    have hm1 : mG ⟨kf.1 + 1, hk1⟩ ≤ adjSigma A mG SG ⟨kf.1 + 1, hk1⟩ := by
      rw [adjSigma_def]; exact le_sup_left
    exact ((stronglyMeasurable_bSeq P A Y mG SG a hk1).mono (hm1.trans le_sup_right)).sub
      ((stronglyMeasurable_bSeq P A Y mG SG a kf.2).mono (hm0.trans le_sup_left))
  · have hkp : kf.1 = p := by have := kf.2; omega
    have hkf_eq : kf = ⟨p, Nat.lt_succ_self p⟩ := Fin.ext hkp
    have hlast : (⟨kf.1 + 1, Nat.succ_lt_succ kf.2⟩ : Fin (p + 2)) = Fin.last (p + 1) :=
      Fin.ext (by dsimp; omega)
    rw [hlast, exclFilt_last]
    have hY_sm : StronglyMeasurable[stepSigma A mG SG ⟨p, Nat.lt_succ_self p⟩ ⊔
          MeasurableSpace.comap Y inferInstance] (bSeq P A Y mG SG a (kf.1 + 1)) := by
      rw [show kf.1 + 1 = p + 1 by omega, bSeq_last]
      exact (Measurable.of_comap_le le_rfl).stronglyMeasurable.mono le_sup_right
    have hm0' : mG kf ≤ stepSigma A mG SG ⟨p, Nat.lt_succ_self p⟩ := by
      rw [← hkf_eq]; exact hm0
    exact hY_sm.sub ((stronglyMeasurable_bSeq P A Y mG SG a kf.2).mono (hm0'.trans le_sup_left))

/-- Each `trueEIFTerm P A Y mG SG a chi t` is strongly measurable with respect to
`exclFilt A Y mG SG t`. -/
theorem stronglyMeasurable_trueEIFTerm [∀ k, DiscreteMeasurableSpace (α k)]
    (P : Measure Ω) (A : ∀ k : Fin (p + 1), Ω → α k) (Y : Ω → ℝ)
    (mG : Fin (p + 1) → MeasurableSpace Ω) (SG : Fin (p + 1) → Finset (Fin (p + 1)))
    (a : ∀ k : Fin (p + 1), α k) (chi : ℝ) (t : Fin (p + 2)) :
    StronglyMeasurable[exclFilt A Y mG SG t] (trueEIFTerm P A Y mG SG a chi t) := by
  rcases t with ⟨_ | k, ht⟩
  · have hsub : trueEIFTerm P A Y mG SG a chi 0 = fun ω ↦ bSeq P A Y mG SG a 0 ω - chi := by
      ext ω; exact trueEIFTerm_zero P A Y mG SG a chi ω
    rw [show (⟨0, ht⟩ : Fin (p + 2)) = 0 from rfl, exclFilt_zero, hsub]
    have hm0 : mG 0 ≤ adjSigma A mG SG 0 := by rw [adjSigma_def]; exact le_sup_left
    exact ((stronglyMeasurable_bSeq P A Y mG SG a (Nat.zero_lt_succ p)).mono hm0).sub
      stronglyMeasurable_const
  · let kf : Fin (p + 1) := ⟨k, Nat.lt_of_succ_lt_succ ht⟩
    have hsucc : trueEIFTerm P A Y mG SG a chi ⟨kf.1 + 1, Nat.succ_lt_succ kf.2⟩ =
        fun ω ↦ trueWeight P A mG SG a (kf.1 + 1) ω *
          (bSeq P A Y mG SG a (kf.1 + 1) ω - bSeq P A Y mG SG a kf.1 ω) := by
      ext ω; exact trueEIFTerm_succ P A Y mG SG a chi kf ω
    change StronglyMeasurable[exclFilt A Y mG SG ⟨kf.1 + 1, Nat.succ_lt_succ kf.2⟩]
      (trueEIFTerm P A Y mG SG a chi ⟨kf.1 + 1, Nat.succ_lt_succ kf.2⟩)
    rw [hsucc]
    refine (StronglyMeasurable.mono (stronglyMeasurable_trueWeight A mG SG a kf.2) ?_).mul
      (stronglyMeasurable_bSeq_diff_exclFilt P A Y mG SG a kf)
    by_cases hk1 : kf.1 + 1 < p + 1
    · rw [exclFilt_succ_lt A Y mG SG hk1]; exact le_sup_left
    · have hkf_eq : kf = ⟨p, Nat.lt_succ_self p⟩ := Fin.ext (by dsimp; have := kf.2; omega)
      have hlast : (⟨kf.1 + 1, Nat.succ_lt_succ kf.2⟩ : Fin (p + 2)) = Fin.last (p + 1) :=
        Fin.ext (by dsimp; have := kf.2; omega)
      rw [hlast, exclFilt_last, ← hkf_eq]; exact le_sup_left

end FiltrationDefs

section DiscreteProjection

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {p : ℕ} {α : Fin (p + 1) → Type*} [∀ k, MeasurableSpace (α k)]
  [∀ k, DiscreteMeasurableSpace (α k)]

/-- Conditional-expectation projection of `trueEIFTerm (G, B)` onto `exclFilt A Y mG SG t`
recovers `trueEIFTerm G` almost everywhere under `\label{eq:lemma2.1}` and `\label{eq:lemma2.2}`,
without requiring nestedness of `G` or `(G, B)`. -/
theorem condExp_trueEIFTerm_ae_eq_of_exclusion {A : ∀ k : Fin (p + 1), Ω → α k}
    (hA : ∀ k, Measurable (A k)) {Y : Ω → ℝ} (hY_meas : Measurable Y) (hY_int : Integrable Y P)
    {mB mG : Fin (p + 1) → MeasurableSpace Ω} (hmB : ∀ k, mB k ≤ mΩ) (hmG : ∀ k, mG k ≤ mΩ)
    {SB SG : Fin (p + 1) → Finset (Fin (p + 1))}
    (hCI_Y : SubsigmaCondIndep (stepSigma A mG SG ⟨p, Nat.lt_succ_self p⟩)
      (MeasurableSpace.comap Y inferInstance) (adjSigma A mB SB ⟨p, Nat.lt_succ_self p⟩) P)
    (hCI_step : ∀ (k : Fin (p + 1)) (hk : k.1 + 1 < p + 1),
      SubsigmaCondIndep (stepSigma A mG SG k) (adjSigma A mG SG ⟨k.1 + 1, hk⟩)
        (adjSigma A mB SB k) P)
    (a : ∀ k : Fin (p + 1), α k) (chi : ℝ)
    (hb_int : ∀ k : Fin (p + 1), Integrable (bSeq P A Y mG SG a k.1) P)
    (hpos_GB : ∀ k : Fin (p + 1), ∀ᵐ ω ∂P,
      P[(activeStepEvent A (fun j ↦ SG j ∪ SB j) a k).indicator (fun _ ↦ (1 : ℝ)) |
        mG k ⊔ mB k] ω ≠ 0)
    (t : Fin (p + 2))
    (heif_int : Integrable
      (trueEIFTerm P A Y (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) a chi t) P) :
    P[trueEIFTerm P A Y (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) a chi t |
        exclFilt A Y mG SG t] =ᵐ[P] trueEIFTerm P A Y mG SG a chi t := by
  let mGB := fun j ↦ mG j ⊔ mB j
  let SGB := fun j ↦ SG j ∪ SB j
  have hb_ae := bSeq_ae_eq_of_exclusion hA hY_meas hY_int hmB hmG hCI_Y hCI_step a hb_int hpos_GB
  rcases t with ⟨_ | k, ht⟩
  · have h0_GB : trueEIFTerm P A Y mGB SGB a chi ⟨0, ht⟩ =ᵐ[P]
        trueEIFTerm P A Y mG SG a chi ⟨0, ht⟩ := by
      filter_upwards [hb_ae 0 (Nat.zero_le _)] with ω hω
      change trueEIFTerm P A Y mGB SGB a chi 0 ω = trueEIFTerm P A Y mG SG a chi 0 ω
      simp only [trueEIFTerm_zero]
      rw [hω]
    have heif_int_G : Integrable (trueEIFTerm P A Y mG SG a chi ⟨0, ht⟩) P :=
      heif_int.congr h0_GB
    refine (condExp_congr_ae h0_GB).trans ?_
    exact EventuallyEq.of_eq (condExp_of_stronglyMeasurable (exclFilt_le hA hY_meas hmG SG 0)
      (stronglyMeasurable_trueEIFTerm P A Y mG SG a chi 0) heif_int_G)
  · have hkf : k < p + 1 := Nat.lt_of_succ_lt_succ ht
    let kf : Fin (p + 1) := ⟨k, hkf⟩
    let tf : Fin (p + 2) := ⟨k + 1, ht⟩
    let Δ : Ω → ℝ := fun ω ↦ bSeq P A Y mG SG a (kf.1 + 1) ω - bSeq P A Y mG SG a kf.1 ω
    have hmGB : ∀ j, mGB j ≤ mΩ := fun j ↦ sup_le (hmG j) (hmB j)
    have htf_ae : trueEIFTerm P A Y mGB SGB a chi tf =ᵐ[P]
        trueWeight P A mGB SGB a (kf.1 + 1) * Δ := by
      filter_upwards [hb_ae (kf.1 + 1) (Nat.succ_le_of_lt kf.2),
        hb_ae kf.1 (Nat.le_of_lt kf.2)] with ω h1 h0
      change trueEIFTerm P A Y mGB SGB a chi ⟨kf.1 + 1, Nat.succ_lt_succ kf.2⟩ ω = _
      rw [trueEIFTerm_succ, Pi.mul_apply, h1, h0]
    have hwΔ_int : Integrable (trueWeight P A mGB SGB a (kf.1 + 1) * Δ) P :=
      heif_int.congr htf_ae
    have hw_int : Integrable (trueWeight P A mGB SGB a (kf.1 + 1)) P :=
      trueWeight_integrable hA hmGB SGB a hpos_GB (kf.1 + 1) (Nat.succ_le_of_lt kf.2)
    have hw_ce_step : P[trueWeight P A mGB SGB a (kf.1 + 1) | stepSigma A mG SG kf] =ᵐ[P]
        trueWeight P A mG SG a (kf.1 + 1) :=
      condExp_trueWeight_ae_eq_of_exclusion hA hmB hmG hCI_step a hpos_GB kf
    have hw_sm_GB : StronglyMeasurable[stepSigma A mG SG kf ⊔ adjSigma A mB SB kf]
        (trueWeight P A mGB SGB a (kf.1 + 1)) := by
      rw [← stepSigma_sup_union_eq]
      exact stronglyMeasurable_trueWeight A mGB SGB a kf.2
    have hΔ_sm : StronglyMeasurable[exclFilt A Y mG SG tf] Δ :=
      stronglyMeasurable_bSeq_diff_exclFilt P A Y mG SG a kf
    have hpull : P[trueWeight P A mGB SGB a (kf.1 + 1) * Δ | exclFilt A Y mG SG tf] =ᵐ[P]
        P[trueWeight P A mGB SGB a (kf.1 + 1) | exclFilt A Y mG SG tf] * Δ :=
      condExp_mul_of_stronglyMeasurable_right hΔ_sm hwΔ_int hw_int
    have hw_ce_filt :
        P[trueWeight P A mGB SGB a (kf.1 + 1) | exclFilt A Y mG SG tf] =ᵐ[P]
          trueWeight P A mG SG a (kf.1 + 1) := by
      by_cases hk1 : k + 1 < p + 1
      · have hk1' : kf.1 + 1 < p + 1 := hk1
        change P[trueWeight P A mGB SGB a (kf.1 + 1) |
            exclFilt A Y mG SG ⟨kf.1 + 1, Nat.succ_lt_succ kf.2⟩] =ᵐ[P] _
        rw [exclFilt_succ_lt A Y mG SG hk1', sup_comm]
        have hCI_drop : SubsigmaCondIndep (stepSigma A mG SG kf)
            (stepSigma A mG SG kf ⊔ adjSigma A mB SB kf) (adjSigma A mG SG ⟨kf.1 + 1, hk1'⟩) P :=
          subsigmaCondIndep_sup_left_self (stepSigma_le hA hmG SG kf) (adjSigma_le hA hmB SB kf)
            (adjSigma_le hA hmG SG ⟨kf.1 + 1, hk1'⟩) (hCI_step kf hk1').symm
        exact (condExp_ae_eq_of_subsigmaCondIndep (stepSigma_le hA hmG SG kf)
          (sup_le (stepSigma_le hA hmG SG kf) (adjSigma_le hA hmB SB kf))
          (adjSigma_le hA hmG SG ⟨kf.1 + 1, hk1'⟩) hCI_drop hw_sm_GB hw_int).trans hw_ce_step
      · have hkp : kf = ⟨p, Nat.lt_succ_self p⟩ := Fin.ext (by change k = p; omega)
        have hlast : tf = Fin.last (p + 1) := Fin.ext (by change k + 1 = p + 1; omega)
        rw [hlast, exclFilt_last, sup_comm]
        have hw_sm_GB' : StronglyMeasurable[stepSigma A mG SG ⟨p, Nat.lt_succ_self p⟩ ⊔
              adjSigma A mB SB ⟨p, Nat.lt_succ_self p⟩]
            (trueWeight P A mGB SGB a (kf.1 + 1)) := hkp ▸ hw_sm_GB
        have hCI_drop : SubsigmaCondIndep (stepSigma A mG SG ⟨p, Nat.lt_succ_self p⟩)
            (stepSigma A mG SG ⟨p, Nat.lt_succ_self p⟩ ⊔ adjSigma A mB SB ⟨p, Nat.lt_succ_self p⟩)
            (MeasurableSpace.comap Y inferInstance) P :=
          subsigmaCondIndep_sup_left_self (stepSigma_le hA hmG SG ⟨p, Nat.lt_succ_self p⟩)
            (adjSigma_le hA hmB SB ⟨p, Nat.lt_succ_self p⟩) hY_meas.comap_le hCI_Y.symm
        exact (condExp_ae_eq_of_subsigmaCondIndep (stepSigma_le hA hmG SG ⟨p, Nat.lt_succ_self p⟩)
          (sup_le (stepSigma_le hA hmG SG ⟨p, Nat.lt_succ_self p⟩)
            (adjSigma_le hA hmB SB ⟨p, Nat.lt_succ_self p⟩))
          hY_meas.comap_le hCI_drop hw_sm_GB' hw_int).trans (hkp ▸ hw_ce_step)
    refine (condExp_congr_ae htf_ae).trans (hpull.trans ?_)
    filter_upwards [hw_ce_filt] with ω hω
    change P[trueWeight P A mGB SGB a (kf.1 + 1) | exclFilt A Y mG SG tf] ω * Δ ω =
      trueEIFTerm P A Y mG SG a chi ⟨kf.1 + 1, Nat.succ_lt_succ kf.2⟩ ω
    rw [hω, trueEIFTerm_succ]

/-- `MemLp 2` transfers from `trueEIFTerm (G, B)` to `trueEIFTerm G` via orthogonal conditional
expectation projection in $L^2(P)$. -/
theorem memLp_trueEIFTerm_of_exclusion {A : ∀ k : Fin (p + 1), Ω → α k}
    (hA : ∀ k, Measurable (A k)) {Y : Ω → ℝ} (hY_meas : Measurable Y) (hY_int : Integrable Y P)
    {mB mG : Fin (p + 1) → MeasurableSpace Ω} (hmB : ∀ k, mB k ≤ mΩ) (hmG : ∀ k, mG k ≤ mΩ)
    {SB SG : Fin (p + 1) → Finset (Fin (p + 1))}
    (hCI_Y : SubsigmaCondIndep (stepSigma A mG SG ⟨p, Nat.lt_succ_self p⟩)
      (MeasurableSpace.comap Y inferInstance) (adjSigma A mB SB ⟨p, Nat.lt_succ_self p⟩) P)
    (hCI_step : ∀ (k : Fin (p + 1)) (hk : k.1 + 1 < p + 1),
      SubsigmaCondIndep (stepSigma A mG SG k) (adjSigma A mG SG ⟨k.1 + 1, hk⟩)
        (adjSigma A mB SB k) P)
    (a : ∀ k : Fin (p + 1), α k) (chi : ℝ)
    (hb_int : ∀ k : Fin (p + 1), Integrable (bSeq P A Y mG SG a k.1) P)
    (hpos_GB : ∀ k : Fin (p + 1), ∀ᵐ ω ∂P,
      P[(activeStepEvent A (fun j ↦ SG j ∪ SB j) a k).indicator (fun _ ↦ (1 : ℝ)) |
        mG k ⊔ mB k] ω ≠ 0)
    (t : Fin (p + 2))
    (hmem : MemLp
      (trueEIFTerm P A Y (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) a chi t) 2 P) :
    MemLp (trueEIFTerm P A Y mG SG a chi t) 2 P := by
  have hle := exclFilt_le hA hY_meas hmG SG t
  have hL2 := MemLp.condExpL2_ae_eq_condExp (E := ℝ) (𝕜 := ℝ) hle hmem
  have hproj := condExp_trueEIFTerm_ae_eq_of_exclusion hA hY_meas hY_int hmB hmG hCI_Y hCI_step
    a chi hb_int hpos_GB t (hmem.integrable one_le_two)
  exact (Lp.memLp _).ae_eq (hL2.trans hproj)

end DiscreteProjection

/-! ### 2. Cumulative Joint History Filtration and Increment Orthogonality -/

section HistoryFiltration

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {p : ℕ} {α : Fin (p + 1) → Type*}
  [∀ k, MeasurableSpace (α k)]

/-- Cumulative joint history filtration `histGB A mG mB SG SB m` up to treatment stage
`m : Fin (p + 1)`. -/
@[implicit_reducible]
def histGB (A : ∀ k : Fin (p + 1), Ω → α k)
    (mG mB : Fin (p + 1) → MeasurableSpace Ω)
    (SG SB : Fin (p + 1) → Finset (Fin (p + 1))) (m : Fin (p + 1)) :
    MeasurableSpace Ω :=
  ⨆ (r : Fin (p + 1)) (_ : r ≤ m),
    stepSigma A (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) r

/-- `histGB A mG mB SG SB m` is bounded above by `mΩ`. -/
lemma histGB_le {A : ∀ k : Fin (p + 1), Ω → α k} (hA : ∀ k, Measurable (A k))
    {mG mB : Fin (p + 1) → MeasurableSpace Ω} (hmG : ∀ k, mG k ≤ mΩ) (hmB : ∀ k, mB k ≤ mΩ)
    (SG SB : Fin (p + 1) → Finset (Fin (p + 1))) (m : Fin (p + 1)) :
    histGB A mG mB SG SB m ≤ mΩ :=
  iSup₂_le fun r _ ↦ stepSigma_le hA (fun j ↦ sup_le (hmG j) (hmB j)) _ r

/-- Every stage `r ≤ m` satisfies `stepSigma (G, B) r ≤ histGB A mG mB SG SB m`. -/
lemma stepSigma_le_histGB (A : ∀ k : Fin (p + 1), Ω → α k)
    (mG mB : Fin (p + 1) → MeasurableSpace Ω)
    (SG SB : Fin (p + 1) → Finset (Fin (p + 1))) {r m : Fin (p + 1)} (hrm : r ≤ m) :
    stepSigma A (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) r ≤ histGB A mG mB SG SB m :=
  le_iSup₂ (f := fun j (_ : j ≤ m) ↦
    stepSigma A (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) j) r hrm

/-- Every stage `r ≤ m` satisfies `stepSigma G r ≤ histGB A mG mB SG SB m`. -/
lemma stepSigma_G_le_histGB (A : ∀ k : Fin (p + 1), Ω → α k)
    (mG mB : Fin (p + 1) → MeasurableSpace Ω)
    (SG SB : Fin (p + 1) → Finset (Fin (p + 1))) {r m : Fin (p + 1)} (hrm : r ≤ m) :
    stepSigma A mG SG r ≤ histGB A mG mB SG SB m :=
  (stepSigma_mono (fun _ ↦ le_sup_left) (fun _ ↦ Finset.subset_union_left) r).trans
    (stepSigma_le_histGB A mG mB SG SB hrm)

/-- For `s < m + 1`, `exclFilt A Y (G, B) s ≤ histGB A mG mB SG SB m`. -/
lemma exclFilt_GB_le_histGB (A : ∀ k : Fin (p + 1), Ω → α k) (Y : Ω → ℝ)
    (mG mB : Fin (p + 1) → MeasurableSpace Ω)
    (SG SB : Fin (p + 1) → Finset (Fin (p + 1))) {s : Fin (p + 2)} {m : Fin (p + 1)}
    (hsm : s.1 < m.1 + 1) :
    exclFilt A Y (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) s ≤ histGB A mG mB SG SB m := by
  rcases s with ⟨_ | k, hs⟩
  · have hadj : adjSigma A (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) 0 ≤
        stepSigma A (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) 0 := by
      rw [stepSigma_def]; exact le_sup_left
    exact hadj.trans (stepSigma_le_histGB A mG mB SG SB (Fin.zero_le m))
  · have hk1 : k + 1 < p + 1 := Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp hsm) m.2
    change (if h : k + 1 < p + 1 then _ else _) ≤ _
    simp only [hk1, ↓reduceDIte]
    have hle1 := stepSigma_le_histGB A mG mB SG SB
      (r := ⟨k, Nat.lt_of_succ_lt hk1⟩) (Fin.le_def.mpr (Nat.le_of_lt (Nat.lt_of_succ_lt_succ hsm)))
    have hadj : adjSigma A (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) ⟨k + 1, hk1⟩ ≤
        stepSigma A (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) ⟨k + 1, hk1⟩ := by
      rw [stepSigma_def]; exact le_sup_left
    exact sup_le hle1 (hadj.trans (stepSigma_le_histGB A mG mB SG SB
      (Fin.le_def.mpr (Nat.lt_succ_iff.mp hsm))))

/-- For `s < m + 1`, the exclusion filtration `exclFilt A Y mG SG s` is contained in
`histGB A mG mB SG SB m`. -/
lemma exclFilt_le_histGB (A : ∀ k : Fin (p + 1), Ω → α k) (Y : Ω → ℝ)
    (mG mB : Fin (p + 1) → MeasurableSpace Ω)
    (SG SB : Fin (p + 1) → Finset (Fin (p + 1))) {s : Fin (p + 2)} {m : Fin (p + 1)}
    (hsm : s.1 < m.1 + 1) :
    exclFilt A Y mG SG s ≤ histGB A mG mB SG SB m := by
  have hs_le : exclFilt A Y mG SG s ≤
      exclFilt A Y (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) s := by
    rcases s with ⟨_ | k, hs⟩
    · exact adjSigma_mono (fun _ ↦ le_sup_left) (fun _ ↦ Finset.subset_union_left) 0
    · change (if hk1 : k + 1 < p + 1 then _ else _) ≤ (if hk1 : k + 1 < p + 1 then _ else _)
      split_ifs with hk1
      · exact sup_le
          ((stepSigma_mono (fun _ ↦ le_sup_left) (fun _ ↦ Finset.subset_union_left)
            ⟨k, Nat.lt_of_succ_lt hk1⟩).trans le_sup_left)
          ((adjSigma_mono (fun _ ↦ le_sup_left) (fun _ ↦ Finset.subset_union_left)
            ⟨k + 1, hk1⟩).trans le_sup_right)
      · exact sup_le
          ((stepSigma_mono (fun _ ↦ le_sup_left) (fun _ ↦ Finset.subset_union_left)
            ⟨p, Nat.lt_succ_self p⟩).trans le_sup_left) le_sup_right
  exact hs_le.trans (exclFilt_GB_le_histGB A Y mG mB SG SB hsm)

/-- When `(mG ⊔ mB, SG ∪ SB)` is nested, `histGB A mG mB SG SB m` collapses to
`stepSigma A (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) m`. -/
lemma histGB_eq_stepSigma_of_nested (A : ∀ k : Fin (p + 1), Ω → α k)
    {mG mB : Fin (p + 1) → MeasurableSpace Ω} {SG SB : Fin (p + 1) → Finset (Fin (p + 1))}
    (hnest : IsNestedAdjSet (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j)) (m : Fin (p + 1)) :
    histGB A mG mB SG SB m = stepSigma A (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) m := by
  refine le_antisymm (iSup₂_le fun r hr ↦ ?_) (stepSigma_le_histGB A mG mB SG SB le_rfl)
  rcases eq_or_lt_of_le hr with rfl | hlt
  · exact le_rfl
  · exact (hnest.stepSigma_le_adjSigma A hlt).trans (by rw [stepSigma_def]; exact le_sup_left)

private lemma histGB_eq_stepSigma_sup (A : ∀ k : Fin (p + 1), Ω → α k)
    (mG mB : Fin (p + 1) → MeasurableSpace Ω) (SG SB : Fin (p + 1) → Finset (Fin (p + 1)))
    (m : Fin (p + 1)) :
    histGB A mG mB SG SB m =
      (adjSigma A mB SB m ⊔
          ⨆ (r : Fin (p + 1)) (_ : r < m),
            stepSigma A (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) r) ⊔
        stepSigma A mG SG m := by
  let mGB := fun j ↦ mG j ⊔ mB j
  let SGB := fun j ↦ SG j ∪ SB j
  refine le_antisymm (iSup₂_le fun r hr ↦ ?_) (sup_le (sup_le ?_ ?_) ?_)
  · rcases eq_or_lt_of_le hr with rfl | hlt
    · rw [stepSigma_sup_union_eq]
      exact sup_le le_sup_right (le_sup_left.trans le_sup_left)
    · exact (le_iSup₂ (f := fun j (_ : j < m) ↦ stepSigma A mGB SGB j) r hlt).trans
        (le_sup_right.trans le_sup_left)
  · have hadj : adjSigma A mB SB m ≤ stepSigma A mGB SGB m := by
      rw [stepSigma_sup_union_eq]; exact le_sup_right
    exact hadj.trans (stepSigma_le_histGB A mG mB SG SB le_rfl)
  · exact iSup₂_le fun r hr ↦ stepSigma_le_histGB A mG mB SG SB hr.le
  · exact stepSigma_G_le_histGB A mG mB SG SB le_rfl

end HistoryFiltration

section MartingaleIncrements

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

private lemma condExp_mul_sub_eq_zero_of_indicator_ae_eq {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {E : Set Ω} {w f b : Ω → ℝ} (hw_sm : StronglyMeasurable[m] w)
    (hw_zero : ∀ ω, ω ∉ E → w ω = 0) (hf_int : Integrable f P)
    (hfb_ae : E.indicator b =ᵐ[P] E.indicator P[f | m])
    (hwfb_int : Integrable (fun ω ↦ w ω * (f ω - b ω)) P) :
    P[fun ω ↦ w ω * (f ω - b ω) | m] =ᵐ[P] (0 : Ω → ℝ) := by
  let _ : MeasurableSpace Ω := mΩ
  let U : ℕ → Set Ω := fun n ↦ (fun ω ↦ |w ω|) ⁻¹' Set.Iic (n : ℝ)
  have hU_m : ∀ n, MeasurableSet[m] (U n) := fun n ↦
    hw_sm.norm.measurable measurableSet_Iic
  have hU_ev : ∀ ω, ∀ᶠ n in Filter.atTop, ω ∈ U n := fun ω ↦ by
    obtain ⟨N, hN⟩ := exists_nat_ge |w ω|
    exact Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ le_trans hN (Nat.cast_le.mpr hn)⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hwfb_int (fun _ _ _ ↦ integrableOn_zero)
    (fun s hs _ ↦ ?_) stronglyMeasurable_zero.aestronglyMeasurable).symm
  simp only [integral_zero]
  have heq : ∀ n : ℕ, ∫ ω, (s ∩ U n).indicator (fun ω ↦ w ω * (f ω - b ω)) ω ∂P = 0 := fun n ↦ by
    let g : Ω → ℝ := (s ∩ U n).indicator w
    have hg_sm : StronglyMeasurable[m] g := hw_sm.indicator (hs.inter (hU_m n))
    have hg_bdd : ∀ ω, ‖g ω‖ ≤ (n : ℝ) := fun ω ↦ by
      by_cases hmem : ω ∈ s ∩ U n
      · have hle : |w ω| ≤ (n : ℝ) := hmem.2; simpa [g, hmem] using hle
      · simp [g, hmem]
    have hgf_int : Integrable (g * f) P :=
      hf_int.bdd_mul (hg_sm.mono hm).aestronglyMeasurable (Filter.Eventually.of_forall hg_bdd)
    have hgb_ae : g * b =ᵐ[P] g * P[f | m] := by
      filter_upwards [hfb_ae] with ω hω
      by_cases hE : ω ∈ E
      · have hbω : b ω = P[f | m] ω := by simpa [Set.indicator_of_mem hE] using hω
        simp [Pi.mul_apply, hbω]
      · simp [g, hw_zero ω hE]
    have hgce_int : Integrable (g * P[f | m]) P :=
      integrable_condExp.bdd_mul (hg_sm.mono hm).aestronglyMeasurable
        (Filter.Eventually.of_forall hg_bdd)
    have hgb_int : Integrable (g * b) P := hgce_int.congr hgb_ae.symm
    have hsub_eq : (s ∩ U n).indicator (fun ω ↦ w ω * (f ω - b ω)) = g * f - g * b := by
      ext ω; by_cases hmem : ω ∈ s ∩ U n <;> simp [g, hmem, mul_sub]
    have hpull_f := condExp_mul_of_stronglyMeasurable_left hg_sm hgf_int hf_int
    have hpull_b : P[g * b | m] =ᵐ[P] g * P[f | m] :=
      (condExp_congr_ae hgb_ae).trans (EventuallyEq.of_eq
        (condExp_of_stronglyMeasurable hm (hg_sm.mul stronglyMeasurable_condExp) hgce_int))
    have hce_zero : P[(s ∩ U n).indicator (fun ω ↦ w ω * (f ω - b ω)) | m] =ᵐ[P]
        (0 : Ω → ℝ) := by
      rw [hsub_eq]
      refine (condExp_sub hgf_int hgb_int m).trans ?_
      filter_upwards [hpull_f, hpull_b] with ω h1 h2; simp [Pi.sub_apply, h1, h2]
    rw [← integral_condExp hm, integral_congr_ae hce_zero]; simp
  have hlim : Filter.Tendsto (fun n ↦ ∫ ω, (s ∩ U n).indicator (fun ω ↦ w ω * (f ω - b ω)) ω ∂P)
      Filter.atTop (𝓝 (∫ ω, s.indicator (fun ω ↦ w ω * (f ω - b ω)) ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ ‖w ω * (f ω - b ω)‖)
      (fun n ↦ (hwfb_int.indicator (hm _ (hs.inter (hU_m n)))).aestronglyMeasurable) hwfb_int.norm
      (fun n ↦ Filter.Eventually.of_forall fun ω ↦ by
        by_cases hmem : ω ∈ s ∩ U n
        · simp [hmem]
        · simp only [Set.indicator_of_notMem hmem, norm_zero]; exact norm_nonneg _) ?_
    refine Filter.Eventually.of_forall fun ω ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [hU_ev ω] with n hn
    by_cases hsω : ω ∈ s <;> simp [hsω, hn]
  rw [← integral_indicator (hm _ hs)]; exact (tendsto_nhds_unique hlim (by simp [heq])).symm

variable {p : ℕ} {α : Fin (p + 1) → Type*} [∀ k, MeasurableSpace (α k)]
  [∀ k, DiscreteMeasurableSpace (α k)]

omit [IsProbabilityMeasure P] [∀ k, MeasurableSpace (α k)]
  [∀ k, DiscreteMeasurableSpace (α k)] in
private lemma integrable_bSeq_succ {A : ∀ k : Fin (p + 1), Ω → α k} {Y : Ω → ℝ}
    (hY_int : Integrable Y P) (mC : Fin (p + 1) → MeasurableSpace Ω)
    (S : Fin (p + 1) → Finset (Fin (p + 1))) (a : ∀ k : Fin (p + 1), α k)
    (hb_int : ∀ k : Fin (p + 1), Integrable (bSeq P A Y mC S a k.1) P) (m : Fin (p + 1)) :
    Integrable (bSeq P A Y mC S a (m.1 + 1)) P := by
  by_cases hm1 : m.1 + 1 < p + 1
  · exact hb_int ⟨m.1 + 1, hm1⟩
  · have hmp : m.1 + 1 = p + 1 := have := m.2; by omega
    rw [hmp, bSeq_last]; exact hY_int

/-- Each increment `trueEIFTerm ... (m + 1)` has conditional expectation zero given
`stepSigma A mC S m`. -/
theorem condExp_trueEIFTerm_succ_eq_zero {A : ∀ k : Fin (p + 1), Ω → α k}
    (hA : ∀ k, Measurable (A k)) {Y : Ω → ℝ} (hY_int : Integrable Y P)
    {mC : Fin (p + 1) → MeasurableSpace Ω} (hmC : ∀ k, mC k ≤ mΩ)
    (S : Fin (p + 1) → Finset (Fin (p + 1))) (a : ∀ k : Fin (p + 1), α k) (chi : ℝ)
    (hb_int : ∀ k : Fin (p + 1), Integrable (bSeq P A Y mC S a k.1) P)
    (m : Fin (p + 1))
    (hterm_int : Integrable (trueEIFTerm P A Y mC S a chi ⟨m.1 + 1, Nat.succ_lt_succ m.2⟩) P) :
    P[trueEIFTerm P A Y mC S a chi ⟨m.1 + 1, Nat.succ_lt_succ m.2⟩ | stepSigma A mC S m] =ᵐ[P]
      (0 : Ω → ℝ) := by
  have hterm_eq : trueEIFTerm P A Y mC S a chi ⟨m.1 + 1, Nat.succ_lt_succ m.2⟩ =
      fun ω ↦ trueWeight P A mC S a (m.1 + 1) ω *
        (bSeq P A Y mC S a (m.1 + 1) ω - bSeq P A Y mC S a m.1 ω) := by
    ext ω; exact trueEIFTerm_succ P A Y mC S a chi m ω
  rw [hterm_eq]
  have hf_int := integrable_bSeq_succ hY_int mC S a hb_int m
  have hind_ce :
      (activeStepEvent A S a m).indicator (bSeq P A Y mC S a m.1) =ᵐ[P]
        (activeStepEvent A S a m).indicator
          P[bSeq P A Y mC S a (m.1 + 1) | stepSigma A mC S m] := by
    rw [bSeq_fin_eq, stepSigma_def, adjSigma_def, sup_assoc]
    exact indicator_condExpOnEvent_ae_eq_indicator_condExp (hmC m)
      (sup_le (pastTrtSigma_le hA (S m) m) (hA m).comap_le)
      (measurableSet_stepTrt_activeStepEvent A S a m)
      (fun _ ht ↦ activeStepEvent_atom A S a m ht) hf_int
  exact condExp_mul_sub_eq_zero_of_indicator_ae_eq (stepSigma_le hA hmC S m)
    (stronglyMeasurable_trueWeight A mC S a m.2)
    (fun _ hω ↦ trueWeight_eq_zero_of_notMem_activeStep mC S a m.2 hω)
    hf_int hind_ce (hterm_eq ▸ hterm_int)

/-- Each increment `trueEIFTerm ... (m + 1)` has mean zero. -/
theorem integral_trueEIFTerm_succ_eq_zero {A : ∀ k : Fin (p + 1), Ω → α k}
    (hA : ∀ k, Measurable (A k)) {Y : Ω → ℝ} (hY_int : Integrable Y P)
    {mC : Fin (p + 1) → MeasurableSpace Ω} (hmC : ∀ k, mC k ≤ mΩ)
    (S : Fin (p + 1) → Finset (Fin (p + 1))) (a : ∀ k : Fin (p + 1), α k) (chi : ℝ)
    (hb_int : ∀ k : Fin (p + 1), Integrable (bSeq P A Y mC S a k.1) P)
    (m : Fin (p + 1))
    (hterm_int : Integrable (trueEIFTerm P A Y mC S a chi ⟨m.1 + 1, Nat.succ_lt_succ m.2⟩) P) :
    ∫ ω, trueEIFTerm P A Y mC S a chi ⟨m.1 + 1, Nat.succ_lt_succ m.2⟩ ω ∂P = 0 := by
  rw [← integral_condExp (stepSigma_le hA hmC S m),
    integral_congr_ae (condExp_trueEIFTerm_succ_eq_zero hA hY_int hmC S a chi hb_int m hterm_int)]
  simp

private lemma indicator_bSeq_ae_eq_condExp_histGB {A : ∀ k : Fin (p + 1), Ω → α k}
    (hA : ∀ k, Measurable (A k)) {Y : Ω → ℝ} (hY_meas : Measurable Y) (hY_int : Integrable Y P)
    {mB mG : Fin (p + 1) → MeasurableSpace Ω} (hmB : ∀ k, mB k ≤ mΩ) (hmG : ∀ k, mG k ≤ mΩ)
    {SB SG : Fin (p + 1) → Finset (Fin (p + 1))}
    (hCI_Y_hist : SubsigmaCondIndep (stepSigma A mG SG ⟨p, Nat.lt_succ_self p⟩)
      (MeasurableSpace.comap Y inferInstance)
      (adjSigma A mB SB ⟨p, Nat.lt_succ_self p⟩ ⊔
        ⨆ (r : Fin (p + 1)) (_ : r < ⟨p, Nat.lt_succ_self p⟩),
          stepSigma A (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) r) P)
    (hCI_step_hist : ∀ (k : Fin (p + 1)) (hk : k.1 + 1 < p + 1),
      SubsigmaCondIndep (stepSigma A mG SG k) (adjSigma A mG SG ⟨k.1 + 1, hk⟩)
        (adjSigma A mB SB k ⊔
          ⨆ (r : Fin (p + 1)) (_ : r < k),
            stepSigma A (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) r) P)
    (a : ∀ k : Fin (p + 1), α k)
    (hb_int : ∀ k : Fin (p + 1), Integrable (bSeq P A Y mG SG a k.1) P) (m : Fin (p + 1)) :
    (activeStepEvent A SG a m).indicator (bSeq P A Y mG SG a m.1) =ᵐ[P]
      (activeStepEvent A SG a m).indicator
        P[bSeq P A Y mG SG a (m.1 + 1) | histGB A mG mB SG SB m] := by
  let mGB := fun j ↦ mG j ⊔ mB j
  let SGB := fun j ↦ SG j ∪ SB j
  have hmGB : ∀ j, mGB j ≤ mΩ := fun j ↦ sup_le (hmG j) (hmB j)
  have hf_int := integrable_bSeq_succ hY_int mG SG a hb_int m
  have hstep_ae :
      (activeStepEvent A SG a m).indicator (bSeq P A Y mG SG a m.1) =ᵐ[P]
        (activeStepEvent A SG a m).indicator
          P[bSeq P A Y mG SG a (m.1 + 1) | stepSigma A mG SG m] := by
    rw [bSeq_fin_eq, stepSigma_def, adjSigma_def, sup_assoc]
    exact indicator_condExpOnEvent_ae_eq_indicator_condExp (hmG m)
      (sup_le (pastTrtSigma_le hA (SG m) m) (hA m).comap_le)
      (measurableSet_stepTrt_activeStepEvent A SG a m)
      (fun _ ht ↦ activeStepEvent_atom A SG a m ht) hf_int
  have hhist_ae :
      P[bSeq P A Y mG SG a (m.1 + 1) | histGB A mG mB SG SB m] =ᵐ[P]
        P[bSeq P A Y mG SG a (m.1 + 1) | stepSigma A mG SG m] := by
    rw [histGB_eq_stepSigma_sup]
    have hm_extra : adjSigma A mB SB m ⊔
        ⨆ (r : Fin (p + 1)) (_ : r < m), stepSigma A mGB SGB r ≤ mΩ :=
      sup_le (adjSigma_le hA hmB SB m) (iSup₂_le fun r _ ↦ stepSigma_le hA hmGB SGB r)
    by_cases hm1 : m.1 + 1 < p + 1
    · have hf_sm : StronglyMeasurable[adjSigma A mG SG ⟨m.1 + 1, hm1⟩]
          (bSeq P A Y mG SG a (m.1 + 1)) :=
        (stronglyMeasurable_bSeq P A Y mG SG a hm1).mono (by rw [adjSigma_def]; exact le_sup_left)
      exact condExp_ae_eq_of_subsigmaCondIndep (stepSigma_le hA hmG SG m)
        (adjSigma_le hA hmG SG ⟨m.1 + 1, hm1⟩) hm_extra (hCI_step_hist m hm1) hf_sm hf_int
    · have hmp : m = ⟨p, Nat.lt_succ_self p⟩ := Fin.ext (by dsimp; have := m.2; omega)
      subst hmp
      have hf_sm : StronglyMeasurable[MeasurableSpace.comap Y inferInstance]
          (bSeq P A Y mG SG a (p + 1)) := by
        rw [bSeq_last]; exact (Measurable.of_comap_le le_rfl).stronglyMeasurable
      exact condExp_ae_eq_of_subsigmaCondIndep (stepSigma_le hA hmG SG ⟨p, Nat.lt_succ_self p⟩)
        hY_meas.comap_le hm_extra hCI_Y_hist hf_sm hf_int
  filter_upwards [hstep_ae, hhist_ae] with ω h1 h2
  rw [h1]
  by_cases hE : ω ∈ activeStepEvent A SG a m
  · simp [Set.indicator_of_mem hE, h2]
  · simp [Set.indicator_of_notMem hE]

/-- Under history-exclusion conditional independence,
`P[trueEIFTerm G (m + 1) | histGB m] =ᵐ 0`. -/
theorem condExp_trueEIFTerm_succ_histGB_ae_eq_zero {A : ∀ k : Fin (p + 1), Ω → α k}
    (hA : ∀ k, Measurable (A k)) {Y : Ω → ℝ} (hY_meas : Measurable Y) (hY_int : Integrable Y P)
    {mB mG : Fin (p + 1) → MeasurableSpace Ω} (hmB : ∀ k, mB k ≤ mΩ) (hmG : ∀ k, mG k ≤ mΩ)
    {SB SG : Fin (p + 1) → Finset (Fin (p + 1))}
    (hCI_Y_hist : SubsigmaCondIndep (stepSigma A mG SG ⟨p, Nat.lt_succ_self p⟩)
      (MeasurableSpace.comap Y inferInstance)
      (adjSigma A mB SB ⟨p, Nat.lt_succ_self p⟩ ⊔
        ⨆ (r : Fin (p + 1)) (_ : r < ⟨p, Nat.lt_succ_self p⟩),
          stepSigma A (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) r) P)
    (hCI_step_hist : ∀ (k : Fin (p + 1)) (hk : k.1 + 1 < p + 1),
      SubsigmaCondIndep (stepSigma A mG SG k) (adjSigma A mG SG ⟨k.1 + 1, hk⟩)
        (adjSigma A mB SB k ⊔
          ⨆ (r : Fin (p + 1)) (_ : r < k),
            stepSigma A (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) r) P)
    (a : ∀ k : Fin (p + 1), α k) (chi : ℝ)
    (hb_int : ∀ k : Fin (p + 1), Integrable (bSeq P A Y mG SG a k.1) P)
    (m : Fin (p + 1))
    (hterm_int : Integrable (trueEIFTerm P A Y mG SG a chi ⟨m.1 + 1, Nat.succ_lt_succ m.2⟩) P) :
    P[trueEIFTerm P A Y mG SG a chi ⟨m.1 + 1, Nat.succ_lt_succ m.2⟩ |
        histGB A mG mB SG SB m] =ᵐ[P] (0 : Ω → ℝ) := by
  have hterm_eq : trueEIFTerm P A Y mG SG a chi ⟨m.1 + 1, Nat.succ_lt_succ m.2⟩ =
      fun ω ↦ trueWeight P A mG SG a (m.1 + 1) ω *
        (bSeq P A Y mG SG a (m.1 + 1) ω - bSeq P A Y mG SG a m.1 ω) := by
    ext ω; exact trueEIFTerm_succ P A Y mG SG a chi m ω
  rw [hterm_eq]
  exact condExp_mul_sub_eq_zero_of_indicator_ae_eq (histGB_le hA hmG hmB SG SB m)
    ((stronglyMeasurable_trueWeight A mG SG a m.2).mono
      (stepSigma_G_le_histGB A mG mB SG SB le_rfl))
    (fun _ hω ↦ trueWeight_eq_zero_of_notMem_activeStep mG SG a m.2 hω)
    (integrable_bSeq_succ hY_int mG SG a hb_int m)
    (indicator_bSeq_ae_eq_condExp_histGB hA hY_meas hY_int hmB hmG hCI_Y_hist hCI_step_hist a
      hb_int m) (hterm_eq ▸ hterm_int)

/-- Under history-exclusion conditional independence,
`P[trueEIFTerm (G, B) (m + 1) | histGB m] =ᵐ 0` with no separate `bSeq (G, B)` history
independence assumption. -/
theorem condExp_trueEIFTerm_succ_histGB_ae_eq_zero_GB {A : ∀ k : Fin (p + 1), Ω → α k}
    (hA : ∀ k, Measurable (A k)) {Y : Ω → ℝ} (hY_meas : Measurable Y) (hY_int : Integrable Y P)
    {mB mG : Fin (p + 1) → MeasurableSpace Ω} (hmB : ∀ k, mB k ≤ mΩ) (hmG : ∀ k, mG k ≤ mΩ)
    {SB SG : Fin (p + 1) → Finset (Fin (p + 1))}
    (hCI_Y_hist : SubsigmaCondIndep (stepSigma A mG SG ⟨p, Nat.lt_succ_self p⟩)
      (MeasurableSpace.comap Y inferInstance)
      (adjSigma A mB SB ⟨p, Nat.lt_succ_self p⟩ ⊔
        ⨆ (r : Fin (p + 1)) (_ : r < ⟨p, Nat.lt_succ_self p⟩),
          stepSigma A (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) r) P)
    (hCI_step_hist : ∀ (k : Fin (p + 1)) (hk : k.1 + 1 < p + 1),
      SubsigmaCondIndep (stepSigma A mG SG k) (adjSigma A mG SG ⟨k.1 + 1, hk⟩)
        (adjSigma A mB SB k ⊔
          ⨆ (r : Fin (p + 1)) (_ : r < k),
            stepSigma A (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) r) P)
    (a : ∀ k : Fin (p + 1), α k) (chi : ℝ)
    (hb_int : ∀ k : Fin (p + 1), Integrable (bSeq P A Y mG SG a k.1) P)
    (hpos_GB : ∀ k : Fin (p + 1), ∀ᵐ ω ∂P,
      P[(activeStepEvent A (fun j ↦ SG j ∪ SB j) a k).indicator (fun _ ↦ (1 : ℝ)) |
        mG k ⊔ mB k] ω ≠ 0)
    (m : Fin (p + 1))
    (hterm_int : Integrable (trueEIFTerm P A Y (fun j ↦ mG j ⊔ mB j)
      (fun j ↦ SG j ∪ SB j) a chi ⟨m.1 + 1, Nat.succ_lt_succ m.2⟩) P) :
    P[trueEIFTerm P A Y (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) a chi
        ⟨m.1 + 1, Nat.succ_lt_succ m.2⟩ | histGB A mG mB SG SB m] =ᵐ[P] (0 : Ω → ℝ) := by
  let mGB := fun j ↦ mG j ⊔ mB j; let SGB := fun j ↦ SG j ∪ SB j
  have hCI_Y : SubsigmaCondIndep (stepSigma A mG SG ⟨p, Nat.lt_succ_self p⟩)
      (MeasurableSpace.comap Y inferInstance) (adjSigma A mB SB ⟨p, Nat.lt_succ_self p⟩) P :=
    hCI_Y_hist.mono_right le_sup_left
  have hCI_step : ∀ (k : Fin (p + 1)) (hk : k.1 + 1 < p + 1),
      SubsigmaCondIndep (stepSigma A mG SG k) (adjSigma A mG SG ⟨k.1 + 1, hk⟩)
        (adjSigma A mB SB k) P := fun k hk ↦ (hCI_step_hist k hk).mono_right le_sup_left
  have hb_ae := bSeq_ae_eq_of_exclusion hA hY_meas hY_int hmB hmG hCI_Y hCI_step a hb_int hpos_GB
  let fprod : Ω → ℝ := fun ω ↦ trueWeight P A mGB SGB a (m.1 + 1) ω *
    (bSeq P A Y mG SG a (m.1 + 1) ω - bSeq P A Y mG SG a m.1 ω)
  have hterm_ae : trueEIFTerm P A Y mGB SGB a chi ⟨m.1 + 1, Nat.succ_lt_succ m.2⟩ =ᵐ[P] fprod := by
    filter_upwards [hb_ae (m.1 + 1) (Nat.succ_le_of_lt m.2),
      hb_ae m.1 (Nat.le_of_lt m.2)] with ω h1 h0
    rw [trueEIFTerm_succ, h1, h0]
  have hw_zero : ∀ ω, ω ∉ activeStepEvent A SG a m →
      trueWeight P A mGB SGB a (m.1 + 1) ω = 0 := fun ω hnot ↦
    trueWeight_eq_zero_of_notMem_activeStep mGB SGB a m.2 fun hmem ↦
      hnot ((activeStepEvent_union A SG SB a m ▸ hmem).1)
  refine (condExp_congr_ae hterm_ae).trans (condExp_mul_sub_eq_zero_of_indicator_ae_eq
    (histGB_le hA hmG hmB SG SB m) ((stronglyMeasurable_trueWeight A mGB SGB a m.2).mono
      (stepSigma_le_histGB A mG mB SG SB le_rfl))
    hw_zero (integrable_bSeq_succ hY_int mG SG a hb_int m)
    (indicator_bSeq_ae_eq_condExp_histGB hA hY_meas hY_int hmB hmG hCI_Y_hist hCI_step_hist a
      hb_int m) (hterm_int.congr hterm_ae))

end MartingaleIncrements

end Papers.arxiv_2410_01000
