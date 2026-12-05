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

public import Papers.arxiv_2410_01000.ExclusionProjection
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Moments.Covariance

/-!
# Orthogonal Projection Variance Reduction under Exclusion (Lemma 4.2)

Variance comparison theorem (Lemma 4.2) from `arXiv:2410.01000v2` (Section 4 and Appendix)
formalized under standard Lean axioms: martingale term orthogonality
`covariance_trueEIFTerm_diff_eq_zero`, exact Pythagorean decompositions and variance inequalities
for `trueEIF` under history-exclusion conditional independence and under nested `(G, B)` (for any
potentially non-nested `G`), and specialization to `paperEIF` when both `G` and `(G, B)` are
nested.

## Main declarations

- `Papers.«arxiv-2410.01000».covariance_trueEIFTerm_diff_eq_zero`
- `Papers.«arxiv-2410.01000».lemma4_2_trueEIF_contrast_variance_eq_of_historyIndep`,
  `Papers.«arxiv-2410.01000».lemma4_2_trueEIF_contrast_variance_of_historyIndep`,
  `Papers.«arxiv-2410.01000».lemma4_2_trueEIF_variance_eq_of_historyIndep`,
  `Papers.«arxiv-2410.01000».lemma4_2_trueEIF_variance_of_historyIndep`
- `Papers.«arxiv-2410.01000».lemma4_2_trueEIF_contrast_variance_eq`,
  `Papers.«arxiv-2410.01000».lemma4_2_trueEIF_contrast_variance`,
  `Papers.«arxiv-2410.01000».lemma4_2_trueEIF_variance_eq`,
  `Papers.«arxiv-2410.01000».lemma4_2_trueEIF_variance`
- `Papers.«arxiv-2410.01000».lemma4_2_paperEIF_contrast_variance_of_nested`,
  `Papers.«arxiv-2410.01000».lemma4_2_paperEIF_variance_of_nested`

## Source correspondence

`Main.tex` (`arXiv:2410.01000v2`):
- Section 4 (`\label{lemma:2}`, `\label{eq:lemma2.1}`, `\label{eq:lemma2.2}`) and Appendix
  "Proof of Lemma 4.2" (`Main.tex:723-892`).

## Formalization notes

In the Appendix proof of Lemma 4.2 (`Main.tex:724-892`), the paper uses the naive `paperEIF`
expression even when `G` is non-nested (`Main.tex:788-813`), identifying $b_{\mathbf{a}_k}(
\bar{\mathbf{G}}_k; P) = b_{\mathbf{a}_k}(\mathbf{G}_k; P)$ and $\lambda_{\bar{a}_{k-1}}(
\bar{\mathbf{G}}_{k-1}; P)$ without nestedness. For non-nested `G` (as in Example 1 Set 14 and
Example 2 Set 24), `paperEIF` is not generally the efficient influence function; the true
nonparametric EIF is `trueEIF` (`EstimationDefs.lean`), for which orthogonal projection onto
`exclFilt` and asymptotic variance reduction hold cleanly for arbitrary `(G, B)` and `G`
(`lemma4_2_trueEIF_variance`), specializing to `paperEIF` when both `G` and `(G, B)` are nested
(`lemma4_2_paperEIF_variance_of_nested`).
-/

public section

namespace Papers.arxiv_2410_01000

open MeasureTheory ProbabilityTheory Filter TauCeti.Probability
open scoped BigOperators ENNReal ProbabilityTheory Topology

/-! ### 1. Orthogonality and History-Independence Variance Reduction -/

section Helpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

private lemma covariance_eq_zero_of_stronglyMeasurable_of_condExp_eq_zero
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {u v : Ω → ℝ}
    (hu_sm : StronglyMeasurable[m] u) (hu_mem : MemLp u 2 P) (hv_mem : MemLp v 2 P)
    (hv_ce : P[v | m] =ᵐ[P] 0) :
    cov[u, v; P] = 0 := by
  have hv_int : Integrable v P := hv_mem.integrable one_le_two
  have huv_int : Integrable (u * v) P := hu_mem.integrable_mul hv_mem
  have hv_mean : ∫ ω, v ω ∂P = 0 := by
    rw [← integral_condExp hm, integral_congr_ae hv_ce]
    simp
  have huv_ce : P[u * v | m] =ᵐ[P] u * P[v | m] :=
    condExp_mul_of_stronglyMeasurable_left hu_sm huv_int hv_int
  have huv_mean : ∫ ω, (u * v) ω ∂P = 0 := by
    rw [← integral_condExp hm, integral_congr_ae huv_ce]
    have hzero : u * P[v | m] =ᵐ[P] 0 := by
      filter_upwards [hv_ce] with ω hω
      simp [Pi.mul_apply, hω]
    rw [integral_congr_ae hzero]
    simp
  rw [covariance_eq_sub hu_mem hv_mem]
  change (∫ ω, (u * v) ω ∂P) - (∫ ω, u ω ∂P) * (∫ ω, v ω ∂P) = 0
  rw [huv_mean, hv_mean, mul_zero, sub_zero]

private lemma memLp_sum_univ {ι : Type*} [Fintype ι] {f : ι → Ω → ℝ}
    (hf : ∀ i, MemLp (f i) 2 P) : MemLp (fun ω ↦ ∑ i : ι, f i ω) 2 P := by
  have hpi : MemLp (∑ i : ι, f i) 2 P := by
    classical
    refine Finset.induction_on (Finset.univ : Finset ι) ?_ (fun i s hi ih ↦ ?_)
    · simp only [Finset.sum_empty]
      exact (memLp_const (0 : ℝ) : MemLp (fun _ : Ω ↦ (0 : ℝ)) 2 P)
    · simpa [Finset.sum_insert hi] using (hf i).add ih
  have heq : (∑ i : ι, f i) = fun ω ↦ ∑ i : ι, f i ω := by
    ext ω; simp [Finset.sum_apply]
  exact heq ▸ hpi

end Helpers

section ExclusionVarianceReduction

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {p : ℕ} {α : Fin (p + 1) → Type*} [∀ k, MeasurableSpace (α k)]
  [∀ k, DiscreteMeasurableSpace (α k)]

/-- Orthogonality of `trueEIFTerm G (a₁, t)` and the projection residual
`trueEIFTerm (G, B) (a₂, s) - trueEIFTerm G (a₂, s)` across all pairs of regimes `a₁, a₂` and all
steps `t, s : Fin (p + 2)`. -/
theorem covariance_trueEIFTerm_diff_eq_zero {A : ∀ k : Fin (p + 1), Ω → α k}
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
    {a₁ a₂ : ∀ k : Fin (p + 1), α k} (chi₁ chi₂ : ℝ)
    (hb_int₁ : ∀ k : Fin (p + 1), Integrable (bSeq P A Y mG SG a₁ k.1) P)
    (hb_int₂ : ∀ k : Fin (p + 1), Integrable (bSeq P A Y mG SG a₂ k.1) P)
    (hpos_GB₁ : ∀ k : Fin (p + 1), ∀ᵐ ω ∂P,
      P[(activeStepEvent A (fun j ↦ SG j ∪ SB j) a₁ k).indicator (fun _ ↦ (1 : ℝ)) |
        mG k ⊔ mB k] ω ≠ 0)
    (hpos_GB₂ : ∀ k : Fin (p + 1), ∀ᵐ ω ∂P,
      P[(activeStepEvent A (fun j ↦ SG j ∪ SB j) a₂ k).indicator (fun _ ↦ (1 : ℝ)) |
        mG k ⊔ mB k] ω ≠ 0)
    (t s : Fin (p + 2))
    (hmem₁ : MemLp (trueEIFTerm P A Y (fun j ↦ mG j ⊔ mB j)
      (fun j ↦ SG j ∪ SB j) a₁ chi₁ t) 2 P)
    (hmem₂ : MemLp (trueEIFTerm P A Y (fun j ↦ mG j ⊔ mB j)
      (fun j ↦ SG j ∪ SB j) a₂ chi₂ s) 2 P) :
    cov[trueEIFTerm P A Y mG SG a₁ chi₁ t,
        fun ω ↦ trueEIFTerm P A Y (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) a₂ chi₂ s ω -
          trueEIFTerm P A Y mG SG a₂ chi₂ s ω; P] = 0 := by
  let mGB := fun j ↦ mG j ⊔ mB j
  let SGB := fun j ↦ SG j ∪ SB j
  have hCI_Y : SubsigmaCondIndep (stepSigma A mG SG ⟨p, Nat.lt_succ_self p⟩)
      (MeasurableSpace.comap Y inferInstance) (adjSigma A mB SB ⟨p, Nat.lt_succ_self p⟩) P :=
    hCI_Y_hist.mono_right le_sup_left
  have hCI_step : ∀ (k : Fin (p + 1)) (hk : k.1 + 1 < p + 1),
      SubsigmaCondIndep (stepSigma A mG SG k) (adjSigma A mG SG ⟨k.1 + 1, hk⟩)
        (adjSigma A mB SB k) P :=
    fun k hk ↦ (hCI_step_hist k hk).mono_right le_sup_left
  have hmem₁_G : MemLp (trueEIFTerm P A Y mG SG a₁ chi₁ t) 2 P :=
    memLp_trueEIFTerm_of_exclusion hA hY_meas hY_int hmB hmG hCI_Y hCI_step a₁ chi₁ hb_int₁
      hpos_GB₁ t hmem₁
  have hmem₂_G : MemLp (trueEIFTerm P A Y mG SG a₂ chi₂ s) 2 P :=
    memLp_trueEIFTerm_of_exclusion hA hY_meas hY_int hmB hmG hCI_Y hCI_step a₂ chi₂ hb_int₂
      hpos_GB₂ s hmem₂
  have hmem_D : MemLp (fun ω ↦ trueEIFTerm P A Y mGB SGB a₂ chi₂ s ω -
      trueEIFTerm P A Y mG SG a₂ chi₂ s ω) 2 P := hmem₂.sub hmem₂_G
  rcases lt_trichotomy t s with hts | rfl | hst
  · rcases s with ⟨_ | m, hs⟩
    · exact (Nat.not_lt_zero _ hts).elim
    · let mf : Fin (p + 1) := ⟨m, Nat.lt_of_succ_lt_succ hs⟩
      have htm : t.1 < mf.1 + 1 := hts
      have hs_eq : (⟨m + 1, hs⟩ : Fin (p + 2)) = ⟨mf.1 + 1, Nat.succ_lt_succ mf.2⟩ := rfl
      rw [hs_eq] at hmem₂ hmem₂_G hmem_D ⊢
      have hce_GB := condExp_trueEIFTerm_succ_histGB_ae_eq_zero_GB hA hY_meas hY_int hmB hmG
        hCI_Y_hist hCI_step_hist a₂ chi₂ hb_int₂ hpos_GB₂ mf (hmem₂.integrable one_le_two)
      have hce_G := condExp_trueEIFTerm_succ_histGB_ae_eq_zero hA hY_meas hY_int hmB hmG
        hCI_Y_hist hCI_step_hist a₂ chi₂ hb_int₂ mf (hmem₂_G.integrable one_le_two)
      have hce_D : P[fun ω ↦ trueEIFTerm P A Y mGB SGB a₂ chi₂ ⟨mf.1 + 1, Nat.succ_lt_succ mf.2⟩ ω -
          trueEIFTerm P A Y mG SG a₂ chi₂ ⟨mf.1 + 1, Nat.succ_lt_succ mf.2⟩ ω |
            histGB A mG mB SG SB mf] =ᵐ[P] 0 := by
        refine (condExp_sub (hmem₂.integrable one_le_two) (hmem₂_G.integrable one_le_two)
          (histGB A mG mB SG SB mf)).trans ?_
        filter_upwards [hce_GB, hce_G] with ω h1 h2
        simp [Pi.sub_apply, h1, h2]
      exact covariance_eq_zero_of_stronglyMeasurable_of_condExp_eq_zero
        (histGB_le hA hmG hmB SG SB mf)
        ((stronglyMeasurable_trueEIFTerm P A Y mG SG a₁ chi₁ t).mono
          (exclFilt_le_histGB A Y mG mB SG SB htm))
        hmem₁_G hmem_D hce_D
  · have hproj := condExp_trueEIFTerm_ae_eq_of_exclusion hA hY_meas hY_int hmB hmG hCI_Y hCI_step
      a₂ chi₂ hb_int₂ hpos_GB₂ t (hmem₂.integrable one_le_two)
    have hce_G : P[trueEIFTerm P A Y mG SG a₂ chi₂ t | exclFilt A Y mG SG t] =ᵐ[P]
        trueEIFTerm P A Y mG SG a₂ chi₂ t :=
      EventuallyEq.of_eq (condExp_of_stronglyMeasurable (exclFilt_le hA hY_meas hmG SG t)
        (stronglyMeasurable_trueEIFTerm P A Y mG SG a₂ chi₂ t) (hmem₂_G.integrable one_le_two))
    have hce_D : P[fun ω ↦ trueEIFTerm P A Y mGB SGB a₂ chi₂ t ω -
        trueEIFTerm P A Y mG SG a₂ chi₂ t ω | exclFilt A Y mG SG t] =ᵐ[P] 0 := by
      refine (condExp_sub (hmem₂.integrable one_le_two) (hmem₂_G.integrable one_le_two)
        (exclFilt A Y mG SG t)).trans ?_
      filter_upwards [hproj, hce_G] with ω h1 h2
      simp [Pi.sub_apply, h1, h2]
    exact covariance_eq_zero_of_stronglyMeasurable_of_condExp_eq_zero
      (exclFilt_le hA hY_meas hmG SG t)
      (stronglyMeasurable_trueEIFTerm P A Y mG SG a₁ chi₁ t)
      hmem₁_G hmem_D hce_D
  · rcases t with ⟨_ | m, ht⟩
    · exact (Nat.not_lt_zero _ hst).elim
    · let mf : Fin (p + 1) := ⟨m, Nat.lt_of_succ_lt_succ ht⟩
      have hsm : s.1 < mf.1 + 1 := hst
      have ht_eq : (⟨m + 1, ht⟩ : Fin (p + 2)) = ⟨mf.1 + 1, Nat.succ_lt_succ mf.2⟩ := rfl
      rw [ht_eq] at hmem₁ hmem₁_G ⊢
      have hce_G := condExp_trueEIFTerm_succ_histGB_ae_eq_zero hA hY_meas hY_int hmB hmG
        hCI_Y_hist hCI_step_hist a₁ chi₁ hb_int₁ mf (hmem₁_G.integrable one_le_two)
      have hD_sm : StronglyMeasurable[histGB A mG mB SG SB mf]
          (fun ω ↦ trueEIFTerm P A Y mGB SGB a₂ chi₂ s ω -
            trueEIFTerm P A Y mG SG a₂ chi₂ s ω) :=
        ((stronglyMeasurable_trueEIFTerm P A Y mGB SGB a₂ chi₂ s).mono
          (exclFilt_GB_le_histGB A Y mG mB SG SB hsm)).sub
          ((stronglyMeasurable_trueEIFTerm P A Y mG SG a₂ chi₂ s).mono
            (exclFilt_le_histGB A Y mG mB SG SB hsm))
      rw [covariance_comm]
      exact covariance_eq_zero_of_stronglyMeasurable_of_condExp_eq_zero
        (histGB_le hA hmG hmB SG SB mf) hD_sm hmem_D hmem₁_G hce_G

/-- Exact Pythagorean variance decomposition for causal contrasts of `trueEIF` under
history-exclusion conditional independence. -/
theorem lemma4_2_trueEIF_contrast_variance_eq_of_historyIndep {ι : Type*} [Fintype ι]
    {A : ∀ k : Fin (p + 1), Ω → α k} (hA : ∀ k, Measurable (A k)) {Y : Ω → ℝ}
    (hY_meas : Measurable Y) (hY_int : Integrable Y P)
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
    (c : ι → ℝ) (a : ι → (∀ k : Fin (p + 1), α k)) (chi : ι → ℝ)
    (hb_int : ∀ i : ι, ∀ k : Fin (p + 1), Integrable (bSeq P A Y mG SG (a i) k.1) P)
    (hpos_GB : ∀ i : ι, ∀ k : Fin (p + 1), ∀ᵐ ω ∂P,
      P[(activeStepEvent A (fun j ↦ SG j ∪ SB j) (a i) k).indicator (fun _ ↦ (1 : ℝ)) |
        mG k ⊔ mB k] ω ≠ 0)
    (hmem_GB : ∀ i : ι, ∀ t : Fin (p + 2), MemLp (trueEIFTerm P A Y (fun j ↦ mG j ⊔ mB j)
      (fun j ↦ SG j ∪ SB j) (a i) (chi i) t) 2 P) :
    asymptoticVariance P
        (contrastEIF c (fun i ↦ trueEIF P A Y (fun j ↦ mG j ⊔ mB j)
          (fun j ↦ SG j ∪ SB j) (a i) (chi i))) =
      asymptoticVariance P (contrastEIF c (fun i ↦ trueEIF P A Y mG SG (a i) (chi i))) +
        asymptoticVariance P (fun ω ↦
          contrastEIF c (fun i ↦ trueEIF P A Y (fun j ↦ mG j ⊔ mB j)
            (fun j ↦ SG j ∪ SB j) (a i) (chi i)) ω -
          contrastEIF c (fun i ↦ trueEIF P A Y mG SG (a i) (chi i)) ω) := by
  let mGB := fun j ↦ mG j ⊔ mB j
  let SGB := fun j ↦ SG j ∪ SB j
  have hCI_Y : SubsigmaCondIndep (stepSigma A mG SG ⟨p, Nat.lt_succ_self p⟩)
      (MeasurableSpace.comap Y inferInstance) (adjSigma A mB SB ⟨p, Nat.lt_succ_self p⟩) P :=
    hCI_Y_hist.mono_right le_sup_left
  have hCI_step : ∀ (k : Fin (p + 1)) (hk : k.1 + 1 < p + 1),
      SubsigmaCondIndep (stepSigma A mG SG k) (adjSigma A mG SG ⟨k.1 + 1, hk⟩)
        (adjSigma A mB SB k) P :=
    fun k hk ↦ (hCI_step_hist k hk).mono_right le_sup_left
  have hmem_G : ∀ i t, MemLp (trueEIFTerm P A Y mG SG (a i) (chi i) t) 2 P := fun i t ↦
    memLp_trueEIFTerm_of_exclusion hA hY_meas hY_int hmB hmG hCI_Y hCI_step (a i) (chi i)
      (hb_int i) (hpos_GB i) t (hmem_GB i t)
  let X_G : Fin (p + 2) → Ω → ℝ := fun t ω ↦
    ∑ i : ι, c i * trueEIFTerm P A Y mG SG (a i) (chi i) t ω
  let D : Fin (p + 2) → Ω → ℝ := fun s ω ↦
    ∑ i : ι, c i * (trueEIFTerm P A Y mGB SGB (a i) (chi i) s ω -
      trueEIFTerm P A Y mG SG (a i) (chi i) s ω)
  have hX_G_sum : contrastEIF c (fun i ↦ trueEIF P A Y mG SG (a i) (chi i)) =
      fun ω ↦ ∑ t : Fin (p + 2), X_G t ω := by
    ext ω
    simp only [contrastEIF_apply, trueEIF_eq_sum_trueEIFTerm, Finset.mul_sum, X_G]
    exact Finset.sum_comm
  have hD_sum : (fun ω ↦ contrastEIF c (fun i ↦ trueEIF P A Y mGB SGB (a i) (chi i)) ω -
      contrastEIF c (fun i ↦ trueEIF P A Y mG SG (a i) (chi i)) ω) =
      fun ω ↦ ∑ s : Fin (p + 2), D s ω := by
    ext ω
    simp only [contrastEIF_apply, trueEIF_eq_sum_trueEIFTerm, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← mul_sub, D]
    exact Finset.sum_comm
  have hX_GB_add : contrastEIF c (fun i ↦ trueEIF P A Y mGB SGB (a i) (chi i)) =
      (fun ω ↦ ∑ t : Fin (p + 2), X_G t ω) + (fun ω ↦ ∑ s : Fin (p + 2), D s ω) := by
    ext ω
    simp only [Pi.add_apply, ← hX_G_sum, ← hD_sum, add_sub_cancel]
  have hmem_XG : ∀ t, MemLp (X_G t) 2 P := fun t ↦
    memLp_sum_univ fun i ↦ (hmem_G i t).const_mul (c i)
  have hmem_D : ∀ s, MemLp (D s) 2 P := fun s ↦
    memLp_sum_univ fun i ↦ ((hmem_GB i s).sub (hmem_G i s)).const_mul (c i)
  have hmem_sum_XG : MemLp (fun ω ↦ ∑ t : Fin (p + 2), X_G t ω) 2 P := memLp_sum_univ hmem_XG
  have hmem_sum_D : MemLp (fun ω ↦ ∑ s : Fin (p + 2), D s ω) 2 P := memLp_sum_univ hmem_D
  have hcov_sum : cov[fun ω ↦ ∑ t : Fin (p + 2), X_G t ω,
      fun ω ↦ ∑ s : Fin (p + 2), D s ω; P] = 0 := by
    rw [covariance_fun_sum_fun_sum hmem_XG hmem_D]
    refine Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
    let f₁ : ι → Ω → ℝ := fun i ω ↦ c i * trueEIFTerm P A Y mG SG (a i) (chi i) t ω
    let f₂ : ι → Ω → ℝ := fun j ω ↦
      c j * (trueEIFTerm P A Y mGB SGB (a j) (chi j) s ω -
        trueEIFTerm P A Y mG SG (a j) (chi j) s ω)
    have hf₁ : ∀ i, MemLp (f₁ i) 2 P := fun i ↦ (hmem_G i t).const_mul (c i)
    have hf₂ : ∀ j, MemLp (f₂ j) 2 P := fun j ↦ by
      have heq : (fun ω ↦ trueEIFTerm P A Y mGB SGB (a j) (chi j) s ω -
          trueEIFTerm P A Y mG SG (a j) (chi j) s ω) =
          trueEIFTerm P A Y mGB SGB (a j) (chi j) s -
            trueEIFTerm P A Y mG SG (a j) (chi j) s := rfl
      exact (heq ▸ ((hmem_GB j s).sub (hmem_G j s))).const_mul (c j)
    change cov[fun ω ↦ ∑ i : ι, f₁ i ω, fun ω ↦ ∑ j : ι, f₂ j ω; P] = 0
    rw [covariance_fun_sum_fun_sum hf₁ hf₂]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    dsimp only [f₁, f₂]
    rw [covariance_const_mul_left, covariance_const_mul_right,
      covariance_trueEIFTerm_diff_eq_zero hA hY_meas hY_int hmB hmG hCI_Y_hist hCI_step_hist
        (chi i) (chi j) (hb_int i) (hb_int j) (hpos_GB i) (hpos_GB j) t s (hmem_GB i t)
        (hmem_GB j s),
      mul_zero, mul_zero]
  rw [asymptoticVariance_def, asymptoticVariance_def, asymptoticVariance_def]
  rw [hD_sum]
  conv_lhs => rw [hX_GB_add]
  conv_rhs => lhs; rw [hX_G_sum]
  rw [variance_add hmem_sum_XG hmem_sum_D, hcov_sum, mul_zero, add_zero]

/-- Asymptotic variance inequality for causal contrasts of `trueEIF` under history-exclusion
conditional independence. -/
theorem lemma4_2_trueEIF_contrast_variance_of_historyIndep {ι : Type*} [Fintype ι]
    {A : ∀ k : Fin (p + 1), Ω → α k} (hA : ∀ k, Measurable (A k)) {Y : Ω → ℝ}
    (hY_meas : Measurable Y) (hY_int : Integrable Y P)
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
    (c : ι → ℝ) (a : ι → (∀ k : Fin (p + 1), α k)) (chi : ι → ℝ)
    (hb_int : ∀ i : ι, ∀ k : Fin (p + 1), Integrable (bSeq P A Y mG SG (a i) k.1) P)
    (hpos_GB : ∀ i : ι, ∀ k : Fin (p + 1), ∀ᵐ ω ∂P,
      P[(activeStepEvent A (fun j ↦ SG j ∪ SB j) (a i) k).indicator (fun _ ↦ (1 : ℝ)) |
        mG k ⊔ mB k] ω ≠ 0)
    (hmem_GB : ∀ i : ι, ∀ t : Fin (p + 2), MemLp (trueEIFTerm P A Y (fun j ↦ mG j ⊔ mB j)
      (fun j ↦ SG j ∪ SB j) (a i) (chi i) t) 2 P) :
    asymptoticVariance P (contrastEIF c (fun i ↦ trueEIF P A Y mG SG (a i) (chi i))) ≤
      asymptoticVariance P
        (contrastEIF c (fun i ↦ trueEIF P A Y (fun j ↦ mG j ⊔ mB j)
          (fun j ↦ SG j ∪ SB j) (a i) (chi i))) := by
  rw [lemma4_2_trueEIF_contrast_variance_eq_of_historyIndep hA hY_meas hY_int hmB hmG hCI_Y_hist
    hCI_step_hist c a chi hb_int hpos_GB hmem_GB]
  simp only [asymptoticVariance_def]
  exact le_add_of_nonneg_right (variance_nonneg _ P)

/-- Exact Pythagorean variance decomposition for single-regime `trueEIF` under history-exclusion
conditional independence. -/
theorem lemma4_2_trueEIF_variance_eq_of_historyIndep
    {A : ∀ k : Fin (p + 1), Ω → α k} (hA : ∀ k, Measurable (A k)) {Y : Ω → ℝ}
    (hY_meas : Measurable Y) (hY_int : Integrable Y P)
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
    (hmem_GB : ∀ t : Fin (p + 2), MemLp (trueEIFTerm P A Y (fun j ↦ mG j ⊔ mB j)
      (fun j ↦ SG j ∪ SB j) a chi t) 2 P) :
    asymptoticVariance P
        (trueEIF P A Y (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) a chi) =
      asymptoticVariance P (trueEIF P A Y mG SG a chi) +
        asymptoticVariance P (fun ω ↦
          trueEIF P A Y (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) a chi ω -
            trueEIF P A Y mG SG a chi ω) := by
  have h := lemma4_2_trueEIF_contrast_variance_eq_of_historyIndep (ι := Unit) hA hY_meas hY_int
    hmB hmG hCI_Y_hist hCI_step_hist (fun _ ↦ 1) (fun _ ↦ a) (fun _ ↦ chi)
    (fun _ ↦ hb_int) (fun _ ↦ hpos_GB) (fun _ ↦ hmem_GB)
  have hunit : ∀ ψ : Ω → ℝ, contrastEIF (ι := Unit) (fun _ ↦ 1) (fun _ ↦ ψ) = ψ := fun ψ ↦ by
    ext ω; simp [contrastEIF_apply]
  simpa only [hunit] using h

/-- Asymptotic variance inequality (`\label{lemma:2}`) for single-regime `trueEIF` under
history-exclusion conditional independence. -/
theorem lemma4_2_trueEIF_variance_of_historyIndep
    {A : ∀ k : Fin (p + 1), Ω → α k} (hA : ∀ k, Measurable (A k)) {Y : Ω → ℝ}
    (hY_meas : Measurable Y) (hY_int : Integrable Y P)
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
    (hmem_GB : ∀ t : Fin (p + 2), MemLp (trueEIFTerm P A Y (fun j ↦ mG j ⊔ mB j)
      (fun j ↦ SG j ∪ SB j) a chi t) 2 P) :
    asymptoticVariance P (trueEIF P A Y mG SG a chi) ≤
      asymptoticVariance P
        (trueEIF P A Y (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) a chi) := by
  rw [lemma4_2_trueEIF_variance_eq_of_historyIndep hA hY_meas hY_int hmB hmG hCI_Y_hist
    hCI_step_hist a chi hb_int hpos_GB hmem_GB]
  simp only [asymptoticVariance_def]
  exact le_add_of_nonneg_right (variance_nonneg _ P)

end ExclusionVarianceReduction

/-! ### 2. Nested-Parent Variance Reduction (Lemma 4.2) and `paperEIF` Specialization -/

section NestedBridge

variable {Ω : Type*} {p : ℕ} {α : Fin (p + 1) → Type*} [∀ k, MeasurableSpace (α k)]

private lemma sup_lt_stepSigma_le_of_nested (A : ∀ k : Fin (p + 1), Ω → α k)
    {mC : Fin (p + 1) → MeasurableSpace Ω} {S : Fin (p + 1) → Finset (Fin (p + 1))}
    (hnest : IsNestedAdjSet mC S) (m : Fin (p + 1)) :
    (⨆ (r : Fin (p + 1)) (_ : r < m), stepSigma A mC S r) ≤ stepSigma A mC S m := by
  refine iSup₂_le fun r hr ↦ ?_
  exact (hnest.stepSigma_le_adjSigma A hr).trans (by rw [stepSigma_def]; exact le_sup_left)

end NestedBridge

section NestedExclusionVariance

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {p : ℕ} {α : Fin (p + 1) → Type*} [∀ k, MeasurableSpace (α k)]
  [∀ k, DiscreteMeasurableSpace (α k)]

omit [∀ k, DiscreteMeasurableSpace (α k)] in
private lemma historyIndep_of_nested_GB {A : ∀ k : Fin (p + 1), Ω → α k}
    (hA : ∀ k, Measurable (A k)) {Y : Ω → ℝ} (hY_meas : Measurable Y)
    {mB mG : Fin (p + 1) → MeasurableSpace Ω} (hmB : ∀ k, mB k ≤ mΩ) (hmG : ∀ k, mG k ≤ mΩ)
    {SB SG : Fin (p + 1) → Finset (Fin (p + 1))}
    (hnest_GB : IsNestedAdjSet (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j))
    (hCI_Y : SubsigmaCondIndep (stepSigma A mG SG ⟨p, Nat.lt_succ_self p⟩)
      (MeasurableSpace.comap Y inferInstance) (adjSigma A mB SB ⟨p, Nat.lt_succ_self p⟩) P)
    (hCI_step : ∀ (k : Fin (p + 1)) (hk : k.1 + 1 < p + 1),
      SubsigmaCondIndep (stepSigma A mG SG k) (adjSigma A mG SG ⟨k.1 + 1, hk⟩)
        (adjSigma A mB SB k) P) :
    SubsigmaCondIndep (stepSigma A mG SG ⟨p, Nat.lt_succ_self p⟩)
        (MeasurableSpace.comap Y inferInstance)
        (adjSigma A mB SB ⟨p, Nat.lt_succ_self p⟩ ⊔
          ⨆ (r : Fin (p + 1)) (_ : r < ⟨p, Nat.lt_succ_self p⟩),
            stepSigma A (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) r) P ∧
      ∀ (k : Fin (p + 1)) (hk : k.1 + 1 < p + 1),
        SubsigmaCondIndep (stepSigma A mG SG k) (adjSigma A mG SG ⟨k.1 + 1, hk⟩)
          (adjSigma A mB SB k ⊔
            ⨆ (r : Fin (p + 1)) (_ : r < k),
              stepSigma A (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) r) P := by
  let mGB := fun j ↦ mG j ⊔ mB j
  let SGB := fun j ↦ SG j ∪ SB j
  have hsub : ∀ m : Fin (p + 1),
      adjSigma A mB SB m ⊔ ⨆ (r : Fin (p + 1)) (_ : r < m), stepSigma A mGB SGB r ≤
        stepSigma A mG SG m ⊔ adjSigma A mB SB m := fun m ↦ by
    rw [← stepSigma_sup_union_eq]
    refine sup_le ?_ (sup_lt_stepSigma_le_of_nested A hnest_GB m)
    rw [stepSigma_sup_union_eq]; exact le_sup_right
  refine ⟨?_, fun k hk ↦ ?_⟩
  · exact (subsigmaCondIndep_sup_right_self
      (stepSigma_le hA hmG SG ⟨p, Nat.lt_succ_self p⟩) hY_meas.comap_le
      (adjSigma_le hA hmB SB ⟨p, Nat.lt_succ_self p⟩) hCI_Y).mono_right (hsub _)
  · exact (subsigmaCondIndep_sup_right_self
      (stepSigma_le hA hmG SG k) (adjSigma_le hA hmG SG ⟨k.1 + 1, hk⟩)
      (adjSigma_le hA hmB SB k) (hCI_step k hk)).mono_right (hsub k)

/-- **Lemma 4.2 (Pythagorean contrast decomposition for `trueEIF`)**: when `(G, B)` is nested and
`\label{eq:lemma2.1}`–`\label{eq:lemma2.2}` hold, `Var(contrastEIF (G, B)) = Var(contrastEIF G) +
Var(contrastEIF (G, B) - contrastEIF G)` for any potentially non-nested `G`. -/
theorem lemma4_2_trueEIF_contrast_variance_eq {ι : Type*} [Fintype ι]
    {A : ∀ k : Fin (p + 1), Ω → α k} (hA : ∀ k, Measurable (A k)) {Y : Ω → ℝ}
    (hY_meas : Measurable Y) (hY_int : Integrable Y P)
    {mB mG : Fin (p + 1) → MeasurableSpace Ω} (hmB : ∀ k, mB k ≤ mΩ) (hmG : ∀ k, mG k ≤ mΩ)
    {SB SG : Fin (p + 1) → Finset (Fin (p + 1))}
    (hnest_GB : IsNestedAdjSet (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j))
    (hCI_Y : SubsigmaCondIndep (stepSigma A mG SG ⟨p, Nat.lt_succ_self p⟩)
      (MeasurableSpace.comap Y inferInstance) (adjSigma A mB SB ⟨p, Nat.lt_succ_self p⟩) P)
    (hCI_step : ∀ (k : Fin (p + 1)) (hk : k.1 + 1 < p + 1),
      SubsigmaCondIndep (stepSigma A mG SG k) (adjSigma A mG SG ⟨k.1 + 1, hk⟩)
        (adjSigma A mB SB k) P)
    (c : ι → ℝ) (a : ι → (∀ k : Fin (p + 1), α k)) (chi : ι → ℝ)
    (hb_int : ∀ i : ι, ∀ k : Fin (p + 1), Integrable (bSeq P A Y mG SG (a i) k.1) P)
    (hpos_GB : ∀ i : ι, ∀ k : Fin (p + 1), ∀ᵐ ω ∂P,
      P[(activeStepEvent A (fun j ↦ SG j ∪ SB j) (a i) k).indicator (fun _ ↦ (1 : ℝ)) |
        mG k ⊔ mB k] ω ≠ 0)
    (hmem_GB : ∀ i : ι, ∀ t : Fin (p + 2), MemLp (trueEIFTerm P A Y (fun j ↦ mG j ⊔ mB j)
      (fun j ↦ SG j ∪ SB j) (a i) (chi i) t) 2 P) :
    asymptoticVariance P
        (contrastEIF c (fun i ↦ trueEIF P A Y (fun j ↦ mG j ⊔ mB j)
          (fun j ↦ SG j ∪ SB j) (a i) (chi i))) =
      asymptoticVariance P (contrastEIF c (fun i ↦ trueEIF P A Y mG SG (a i) (chi i))) +
        asymptoticVariance P (fun ω ↦
          contrastEIF c (fun i ↦ trueEIF P A Y (fun j ↦ mG j ⊔ mB j)
            (fun j ↦ SG j ∪ SB j) (a i) (chi i)) ω -
          contrastEIF c (fun i ↦ trueEIF P A Y mG SG (a i) (chi i)) ω) := by
  obtain ⟨hY_h, hstep_h⟩ := historyIndep_of_nested_GB hA hY_meas hmB hmG hnest_GB hCI_Y hCI_step
  exact lemma4_2_trueEIF_contrast_variance_eq_of_historyIndep hA hY_meas hY_int hmB hmG hY_h
    hstep_h c a chi hb_int hpos_GB hmem_GB

/-- **Lemma 4.2 (contrast asymptotic variance inequality for `trueEIF`)**: when `(G, B)` is nested
and `\label{eq:lemma2.1}`–`\label{eq:lemma2.2}` hold, excluding `B` does not increase the
contrast variance of `trueEIF`, even when `G` is non-nested. -/
theorem lemma4_2_trueEIF_contrast_variance {ι : Type*} [Fintype ι]
    {A : ∀ k : Fin (p + 1), Ω → α k} (hA : ∀ k, Measurable (A k)) {Y : Ω → ℝ}
    (hY_meas : Measurable Y) (hY_int : Integrable Y P)
    {mB mG : Fin (p + 1) → MeasurableSpace Ω} (hmB : ∀ k, mB k ≤ mΩ) (hmG : ∀ k, mG k ≤ mΩ)
    {SB SG : Fin (p + 1) → Finset (Fin (p + 1))}
    (hnest_GB : IsNestedAdjSet (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j))
    (hCI_Y : SubsigmaCondIndep (stepSigma A mG SG ⟨p, Nat.lt_succ_self p⟩)
      (MeasurableSpace.comap Y inferInstance) (adjSigma A mB SB ⟨p, Nat.lt_succ_self p⟩) P)
    (hCI_step : ∀ (k : Fin (p + 1)) (hk : k.1 + 1 < p + 1),
      SubsigmaCondIndep (stepSigma A mG SG k) (adjSigma A mG SG ⟨k.1 + 1, hk⟩)
        (adjSigma A mB SB k) P)
    (c : ι → ℝ) (a : ι → (∀ k : Fin (p + 1), α k)) (chi : ι → ℝ)
    (hb_int : ∀ i : ι, ∀ k : Fin (p + 1), Integrable (bSeq P A Y mG SG (a i) k.1) P)
    (hpos_GB : ∀ i : ι, ∀ k : Fin (p + 1), ∀ᵐ ω ∂P,
      P[(activeStepEvent A (fun j ↦ SG j ∪ SB j) (a i) k).indicator (fun _ ↦ (1 : ℝ)) |
        mG k ⊔ mB k] ω ≠ 0)
    (hmem_GB : ∀ i : ι, ∀ t : Fin (p + 2), MemLp (trueEIFTerm P A Y (fun j ↦ mG j ⊔ mB j)
      (fun j ↦ SG j ∪ SB j) (a i) (chi i) t) 2 P) :
    asymptoticVariance P (contrastEIF c (fun i ↦ trueEIF P A Y mG SG (a i) (chi i))) ≤
      asymptoticVariance P
        (contrastEIF c (fun i ↦ trueEIF P A Y (fun j ↦ mG j ⊔ mB j)
          (fun j ↦ SG j ∪ SB j) (a i) (chi i))) := by
  obtain ⟨hY_h, hstep_h⟩ := historyIndep_of_nested_GB hA hY_meas hmB hmG hnest_GB hCI_Y hCI_step
  exact lemma4_2_trueEIF_contrast_variance_of_historyIndep hA hY_meas hY_int hmB hmG hY_h hstep_h
    c a chi hb_int hpos_GB hmem_GB

/-- **Lemma 4.2 (single-regime variance equality for `trueEIF`)**. -/
theorem lemma4_2_trueEIF_variance_eq {A : ∀ k : Fin (p + 1), Ω → α k}
    (hA : ∀ k, Measurable (A k)) {Y : Ω → ℝ} (hY_meas : Measurable Y) (hY_int : Integrable Y P)
    {mB mG : Fin (p + 1) → MeasurableSpace Ω} (hmB : ∀ k, mB k ≤ mΩ) (hmG : ∀ k, mG k ≤ mΩ)
    {SB SG : Fin (p + 1) → Finset (Fin (p + 1))}
    (hnest_GB : IsNestedAdjSet (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j))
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
    (hmem_GB : ∀ t : Fin (p + 2), MemLp (trueEIFTerm P A Y (fun j ↦ mG j ⊔ mB j)
      (fun j ↦ SG j ∪ SB j) a chi t) 2 P) :
    asymptoticVariance P (trueEIF P A Y (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) a chi) =
      asymptoticVariance P (trueEIF P A Y mG SG a chi) +
        asymptoticVariance P (fun ω ↦
          trueEIF P A Y (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) a chi ω -
            trueEIF P A Y mG SG a chi ω) := by
  obtain ⟨hY_h, hstep_h⟩ := historyIndep_of_nested_GB hA hY_meas hmB hmG hnest_GB hCI_Y hCI_step
  exact lemma4_2_trueEIF_variance_eq_of_historyIndep hA hY_meas hY_int hmB hmG hY_h hstep_h a chi
    hb_int hpos_GB hmem_GB

/-- **Lemma 4.2 (single-regime asymptotic variance inequality for `trueEIF`)**. -/
theorem lemma4_2_trueEIF_variance {A : ∀ k : Fin (p + 1), Ω → α k}
    (hA : ∀ k, Measurable (A k)) {Y : Ω → ℝ} (hY_meas : Measurable Y) (hY_int : Integrable Y P)
    {mB mG : Fin (p + 1) → MeasurableSpace Ω} (hmB : ∀ k, mB k ≤ mΩ) (hmG : ∀ k, mG k ≤ mΩ)
    {SB SG : Fin (p + 1) → Finset (Fin (p + 1))}
    (hnest_GB : IsNestedAdjSet (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j))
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
    (hmem_GB : ∀ t : Fin (p + 2), MemLp (trueEIFTerm P A Y (fun j ↦ mG j ⊔ mB j)
      (fun j ↦ SG j ∪ SB j) a chi t) 2 P) :
    asymptoticVariance P (trueEIF P A Y mG SG a chi) ≤
      asymptoticVariance P
        (trueEIF P A Y (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) a chi) := by
  obtain ⟨hY_h, hstep_h⟩ := historyIndep_of_nested_GB hA hY_meas hmB hmG hnest_GB hCI_Y hCI_step
  exact lemma4_2_trueEIF_variance_of_historyIndep hA hY_meas hY_int hmB hmG hY_h hstep_h a chi
    hb_int hpos_GB hmem_GB

/-- **Lemma 4.2 for `paperEIF` when both `G` and `(G, B)` are nested (contrast version)**. -/
theorem lemma4_2_paperEIF_contrast_variance_of_nested {ι : Type*} [Fintype ι]
    {A : ∀ k : Fin (p + 1), Ω → α k} (hA : ∀ k, Measurable (A k)) {Y : Ω → ℝ}
    (hY_meas : Measurable Y) (hY_int : Integrable Y P)
    {mB mG : Fin (p + 1) → MeasurableSpace Ω} (hmB : ∀ k, mB k ≤ mΩ) (hmG : ∀ k, mG k ≤ mΩ)
    {SB SG : Fin (p + 1) → Finset (Fin (p + 1))}
    (hnest_G : IsNestedAdjSet mG SG)
    (hnest_GB : IsNestedAdjSet (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j))
    (hCI_Y : SubsigmaCondIndep (stepSigma A mG SG ⟨p, Nat.lt_succ_self p⟩)
      (MeasurableSpace.comap Y inferInstance) (adjSigma A mB SB ⟨p, Nat.lt_succ_self p⟩) P)
    (hCI_step : ∀ (k : Fin (p + 1)) (hk : k.1 + 1 < p + 1),
      SubsigmaCondIndep (stepSigma A mG SG k) (adjSigma A mG SG ⟨k.1 + 1, hk⟩)
        (adjSigma A mB SB k) P)
    (c : ι → ℝ) (a : ι → (∀ k : Fin (p + 1), α k)) (chi : ι → ℝ)
    (hb_int : ∀ i : ι, ∀ k : Fin (p + 1), Integrable (bSeq P A Y mG SG (a i) k.1) P)
    (hpos_GB : ∀ i : ι, ∀ k : Fin (p + 1), ∀ᵐ ω ∂P,
      P[(activeStepEvent A (fun j ↦ SG j ∪ SB j) (a i) k).indicator (fun _ ↦ (1 : ℝ)) |
        mG k ⊔ mB k] ω ≠ 0)
    (hint_lam_G : ∀ i : ι, ∀ k : Fin (p + 1),
      Integrable (fun ω ↦ (fullTrtPrefixEvent A (a i) k.1).indicator (fun _ ↦ (1 : ℝ)) ω /
        lambdaProd P A mG SG (a i) k.1 ω) P)
    (hint_lam_GB : ∀ i : ι, ∀ k : Fin (p + 1),
      Integrable (fun ω ↦ (fullTrtPrefixEvent A (a i) k.1).indicator (fun _ ↦ (1 : ℝ)) ω /
        lambdaProd P A (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) (a i) k.1 ω) P)
    (hmem_GB : ∀ i : ι, ∀ t : Fin (p + 2), MemLp (trueEIFTerm P A Y (fun j ↦ mG j ⊔ mB j)
      (fun j ↦ SG j ∪ SB j) (a i) (chi i) t) 2 P) :
    asymptoticVariance P (contrastEIF c (fun i ↦ paperEIF P A Y mG SG (a i) (chi i))) ≤
      asymptoticVariance P
        (contrastEIF c (fun i ↦ paperEIF P A Y (fun j ↦ mG j ⊔ mB j)
          (fun j ↦ SG j ∪ SB j) (a i) (chi i))) := by
  let mGB := fun j ↦ mG j ⊔ mB j
  let SGB := fun j ↦ SG j ∪ SB j
  have hpos_G : ∀ i k, ∀ᵐ ω ∂P,
      P[(activeStepEvent A SG (a i) k).indicator (fun _ ↦ (1 : ℝ)) | mG k] ω ≠ 0 :=
    fun i k ↦ positivity_of_exclusion hA hmB hmG (a i) k (hpos_GB i k)
  have hG_ae : contrastEIF c (fun i ↦ paperEIF P A Y mG SG (a i) (chi i)) =ᵐ[P]
      contrastEIF c (fun i ↦ trueEIF P A Y mG SG (a i) (chi i)) := by
    have hi : ∀ i : ι, paperEIF P A Y mG SG (a i) (chi i) =ᵐ[P]
        trueEIF P A Y mG SG (a i) (chi i) := fun i ↦
      (hnest_G.trueEIF_ae_eq_paperEIF hA Y (a i) (chi i) (hpos_G i) (hint_lam_G i)).symm
    filter_upwards [ae_all_iff.mpr hi] with ω hω
    simp only [contrastEIF_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hω i]
  have hGB_ae : contrastEIF c (fun i ↦ paperEIF P A Y mGB SGB (a i) (chi i)) =ᵐ[P]
      contrastEIF c (fun i ↦ trueEIF P A Y mGB SGB (a i) (chi i)) := by
    have hi : ∀ i : ι, paperEIF P A Y mGB SGB (a i) (chi i) =ᵐ[P]
        trueEIF P A Y mGB SGB (a i) (chi i) := fun i ↦
      (hnest_GB.trueEIF_ae_eq_paperEIF hA Y (a i) (chi i) (hpos_GB i) (hint_lam_GB i)).symm
    filter_upwards [ae_all_iff.mpr hi] with ω hω
    simp only [contrastEIF_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hω i]
  rw [asymptoticVariance_def, asymptoticVariance_def, variance_congr hG_ae, variance_congr hGB_ae]
  simpa only [asymptoticVariance_def] using
    lemma4_2_trueEIF_contrast_variance hA hY_meas hY_int hmB hmG hnest_GB hCI_Y hCI_step
      c a chi hb_int hpos_GB hmem_GB

/-- **Lemma 4.2 for `paperEIF` when both `G` and `(G, B)` are nested (single-regime version)**. -/
theorem lemma4_2_paperEIF_variance_of_nested {A : ∀ k : Fin (p + 1), Ω → α k}
    (hA : ∀ k, Measurable (A k)) {Y : Ω → ℝ} (hY_meas : Measurable Y) (hY_int : Integrable Y P)
    {mB mG : Fin (p + 1) → MeasurableSpace Ω} (hmB : ∀ k, mB k ≤ mΩ) (hmG : ∀ k, mG k ≤ mΩ)
    {SB SG : Fin (p + 1) → Finset (Fin (p + 1))}
    (hnest_G : IsNestedAdjSet mG SG)
    (hnest_GB : IsNestedAdjSet (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j))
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
    (hint_lam_G : ∀ k : Fin (p + 1),
      Integrable (fun ω ↦ (fullTrtPrefixEvent A a k.1).indicator (fun _ ↦ (1 : ℝ)) ω /
        lambdaProd P A mG SG a k.1 ω) P)
    (hint_lam_GB : ∀ k : Fin (p + 1),
      Integrable (fun ω ↦ (fullTrtPrefixEvent A a k.1).indicator (fun _ ↦ (1 : ℝ)) ω /
        lambdaProd P A (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) a k.1 ω) P)
    (hmem_GB : ∀ t : Fin (p + 2), MemLp (trueEIFTerm P A Y (fun j ↦ mG j ⊔ mB j)
      (fun j ↦ SG j ∪ SB j) a chi t) 2 P) :
    asymptoticVariance P (paperEIF P A Y mG SG a chi) ≤
      asymptoticVariance P
        (paperEIF P A Y (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) a chi) := by
  have h := lemma4_2_paperEIF_contrast_variance_of_nested (ι := Unit) hA hY_meas hY_int hmB hmG
    hnest_G hnest_GB hCI_Y hCI_step (fun _ ↦ 1) (fun _ ↦ a) (fun _ ↦ chi) (fun _ ↦ hb_int)
    (fun _ ↦ hpos_GB) (fun _ ↦ hint_lam_G) (fun _ ↦ hint_lam_GB) (fun _ ↦ hmem_GB)
  have hunit : ∀ ψ : Ω → ℝ, contrastEIF (ι := Unit) (fun _ ↦ 1) (fun _ ↦ ψ) = ψ := fun ψ ↦ by
    ext ω; simp [contrastEIF_apply]
  simpa only [hunit] using h

end NestedExclusionVariance

end Papers.arxiv_2410_01000
