module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Nicholas Uhorchak, Ruben A. Proano, Sandra Eksioglu, Fatih Cengil, Burak Eksioglu, "Pediatric
   vaccine tender scheduling in low- and middle-income countries", arXiv:2403.07755 (v1),
   https://arxiv.org/abs/2403.07755v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2403_07755.FeasibilityAndErrata
public import Papers.arxiv_2403_07755.McCormickLinearization

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Pediatric Supply Network Case Study, Maximal Tender Duration, and Sensitivity Analysis

Formalizes the structural optimization results and case-study models of Sections 3–4 of Nicholas
Uhorchak, Ruben A. Proano, Sandra Eksioglu, Fatih Cengil, and Burak Eksioglu, *"Pediatric vaccine
tender scheduling in low- and middle-income countries"* (`arXiv:2403.07755v1`,
`IISE_Short_paper_19FEB24.tex`):

1. **Maximal 5-year tender duration optimality**: merging any two consecutive tenders `[t₁, m]`
   and `[m + 1, τ₂]` of combined span `τ₂ - t₁ + 1 ≤ 5` into a single tender `[t₁, τ₂]` preserves
   repaired MINLP feasibility while strictly reducing `totalObjective` by
   `δ^(m + 1) * g_{m + 1}` whenever `g_{m + 1} > 0`.
2. **Schedule cosine similarity**: Euclidean inner product, norm, and cosine similarity on
   multi-antigen tender indicator arrays, with Cauchy–Schwarz bounds `0 ≤ cos(u, v) ≤ 1` and
   unit self-similarity.
3. **Parametric sensitivity in the unvaccinated-children penalty $\beta$**: revealed-preference
   monotonicity showing that as $\beta$ increases, optimal discounted unvaccinated children are
   nonincreasing while adjusted procurement cost and total objective are nondecreasing, together
   with exact stabilization thresholds above which optimal schedules eliminate shortages.
4. **12-antigen, 6-vaccine WHO pediatric supply network & 30-year non-vacuity**: explicit
   formalization of the monovalent and combination pediatric vaccine portfolio (`MMR`, `Penta`,
   `Hexa`, `Rotavirus`, `HPV`, `PCV`) across all 12 target antigens, with explicit 30-year
   feasible schedules for synchronized combination-vaccine and offset-horizon procurement.

## Main declarations

- **Maximal tender duration optimality**:
  `Papers.arxiv_2403_07755.mergeTenderVar`,
  `Papers.arxiv_2403_07755.mergeTenders`,
  `Papers.arxiv_2403_07755.mergeTenders_repairedFeasible`,
  `Papers.arxiv_2403_07755.totalObjective_mergeTenders`,
  `Papers.arxiv_2403_07755.totalObjective_mergeTenders_lt`,
  `Papers.arxiv_2403_07755.not_adjacent_short_tenders_of_isRepairedMINLPOptimal`.
- **Euclidean schedule comparison & cosine similarity**:
  `Papers.arxiv_2403_07755.scheduleTenderInner`,
  `Papers.arxiv_2403_07755.scheduleTenderNormSq`,
  `Papers.arxiv_2403_07755.scheduleTenderNorm`,
  `Papers.arxiv_2403_07755.scheduleCosineSimilarity`,
  `Papers.arxiv_2403_07755.abs_scheduleTenderInner_le_mul_norm`,
  `Papers.arxiv_2403_07755.scheduleCosineSimilarity_nonneg`,
  `Papers.arxiv_2403_07755.scheduleCosineSimilarity_le_one`,
  `Papers.arxiv_2403_07755.scheduleCosineSimilarity_self`.
- **Unvaccinated penalty $\beta$-sensitivity & stabilization**:
  `Papers.arxiv_2403_07755.discountedUnvax_antitone_of_optimal`,
  `Papers.arxiv_2403_07755.adjustedObjective_mono_of_optimal`,
  `Papers.arxiv_2403_07755.totalObjective_mono_of_optimal`,
  `Papers.arxiv_2403_07755.discountedUnvax_eq_zero_of_penalty_gt`,
  `Papers.arxiv_2403_07755.unvaccinated_eq_zero_of_discountedUnvax_eq_zero`.
- **12-antigen, 6-vaccine pediatric network & 30-year schedules**:
  `Papers.arxiv_2403_07755.PediatricAntigen`,
  `Papers.arxiv_2403_07755.PediatricVaccine`,
  `Papers.arxiv_2403_07755.pediatricSupplyNetwork`,
  `Papers.arxiv_2403_07755.pediatricParams30`,
  `Papers.arxiv_2403_07755.pediatricCombinationSchedule30`,
  `Papers.arxiv_2403_07755.pediatricOffsetSchedule30`,
  `Papers.arxiv_2403_07755.pediatricCombinationSchedule30_repairedFeasible`,
  `Papers.arxiv_2403_07755.pediatricCombinationSchedule30_milpFeasible`,
  `Papers.arxiv_2403_07755.pediatricOffsetSchedule30_repairedFeasible`.

## Source correspondence

- `IISE_Short_paper_19FEB24.tex`:
  - Section 3, Table `\label{tab:vaccines_antigens}`: `PediatricAntigen`, `PediatricVaccine`,
    `pediatricSupplyNetwork`.
  - Section 4, Figures `\label{fig:both2}`:
    5-year tender optimality (`mergeTenders`,
    `not_adjacent_short_tenders_of_isRepairedMINLPOptimal`),
    cosine similarity (`scheduleCosineSimilarity`), and 30-year synchronized vs. offset
    schedules (`pediatricCombinationSchedule30`, `pediatricOffsetSchedule30`).
  - Section 4, Figures `\label{fig:both1}`:
    $\beta$-sensitivity trade-off and zero-unvaccinated stabilization theorems.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_07755

/-! ### Maximal 5-Year Tender Duration Optimality -/

section MaximalTenderDuration

/-- Tender indicator obtained by merging two consecutive tenders `[t₁, m]` and `[m + 1, τ₂]`
for antigen `a₀` into a single tender `[t₁, τ₂]`. -/
def mergeTenderVar {A : Type*} [DecidableEq A]
    (F : A → ℕ → ℕ → ℝ) (a₀ : A) (t₁ m τ₂ : ℕ) (a : A) (t τ : ℕ) : ℝ :=
  if a = a₀ ∧ t = t₁ ∧ τ = τ₂ then 1
  else if a = a₀ ∧ ((t = t₁ ∧ τ = m) ∨ (t = m + 1 ∧ τ = τ₂)) then 0
  else F a t τ

lemma mergeTenderVar_def {A : Type*} [DecidableEq A]
    (F : A → ℕ → ℕ → ℝ) (a₀ : A) (t₁ m τ₂ : ℕ) (a : A) (t τ : ℕ) :
    mergeTenderVar F a₀ t₁ m τ₂ a t τ =
      if a = a₀ ∧ t = t₁ ∧ τ = τ₂ then 1
      else if a = a₀ ∧ ((t = t₁ ∧ τ = m) ∨ (t = m + 1 ∧ τ = τ₂)) then 0
      else F a t τ := rfl

private lemma isBinary_mergeTenderVar {A : Type*} [DecidableEq A]
    {F : A → ℕ → ℕ → ℝ} {a : A} {t τ : ℕ} (hF : Optimization.IsBinary (F a t τ))
    (a₀ : A) (t₁ m τ₂ : ℕ) :
    Optimization.IsBinary (mergeTenderVar F a₀ t₁ m τ₂ a t τ) := by
  rw [mergeTenderVar_def]
  split_ifs
  · exact Optimization.isBinary_one
  · exact Optimization.isBinary_zero
  · exact hF

private lemma mergeTenderVar_eq_of_not_modified {A : Type*} [DecidableEq A]
    (F : A → ℕ → ℕ → ℝ) (a₀ : A) (t₁ m τ₂ : ℕ) {a : A} {t τ : ℕ}
    (hnot : ¬ ((t = t₁ ∧ (τ = m ∨ τ = τ₂)) ∨ (t = m + 1 ∧ τ = τ₂))) :
    mergeTenderVar F a₀ t₁ m τ₂ a t τ = F a t τ := by
  rw [mergeTenderVar_def]
  split_ifs with h1 h2
  · exact False.elim (hnot (Or.inl ⟨h1.2.1, Or.inr h1.2.2⟩))
  · rcases h2.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact False.elim (hnot (Or.inl ⟨rfl, Or.inl rfl⟩))
    · exact False.elim (hnot (Or.inr ⟨rfl, rfl⟩))
  · rfl

/-- Merges two consecutive tenders `[t₁, m]` and `[m + 1, τ₂]` for antigen `a₀` into a single
tender `[t₁, τ₂]`, recomputing producer commitment indicators `W_{ptτ}` and tight commitments
`Q_{vptτ}` on the three affected `(t, τ)` pairs while keeping deliveries, production indicators,
capacity extensions, inventories, and vaccination counts unchanged. -/
noncomputable def mergeTenders {V A P : Type*} [DecidableEq A]
    (net : SupplyNetwork V A P) (sched : TenderSchedule V A P)
    (a₀ : A) (t₁ m τ₂ : ℕ) : TenderSchedule V A P where
  tender := mergeTenderVar sched.tender a₀ t₁ m τ₂
  commitment v p t τ :=
    if (t = t₁ ∧ (τ = m ∨ τ = τ₂)) ∨ (t = m + 1 ∧ τ = τ₂) then
      (if ∃ a ∈ net.producerAntigens p,
        mergeTenderVar sched.tender a₀ t₁ m τ₂ a t τ = 1 then 1 else 0) *
        ∑ l ∈ Finset.Icc t τ, sched.delivery v p l
    else sched.commitment v p t τ
  delivery := sched.delivery
  produces := sched.produces
  hasCommitment p t τ :=
    if (t = t₁ ∧ (τ = m ∨ τ = τ₂)) ∨ (t = m + 1 ∧ τ = τ₂) then
      if ∃ a ∈ net.producerAntigens p,
        mergeTenderVar sched.tender a₀ t₁ m τ₂ a t τ = 1 then 1 else 0
    else sched.hasCommitment p t τ
  extendsCap := sched.extendsCap
  inventory := sched.inventory
  vaccinated := sched.vaccinated
  unvaccinated := sched.unvaccinated

lemma mergeTenders_def {V A P : Type*} [DecidableEq A]
    (net : SupplyNetwork V A P) (sched : TenderSchedule V A P)
    (a₀ : A) (t₁ m τ₂ : ℕ) :
    mergeTenders net sched a₀ t₁ m τ₂ = {
      tender := mergeTenderVar sched.tender a₀ t₁ m τ₂,
      commitment := fun v p t τ ↦
        if (t = t₁ ∧ (τ = m ∨ τ = τ₂)) ∨ (t = m + 1 ∧ τ = τ₂) then
          (if ∃ a ∈ net.producerAntigens p,
            mergeTenderVar sched.tender a₀ t₁ m τ₂ a t τ = 1 then 1 else 0) *
            ∑ l ∈ Finset.Icc t τ, sched.delivery v p l
        else sched.commitment v p t τ,
      delivery := sched.delivery,
      produces := sched.produces,
      hasCommitment := fun p t τ ↦
        if (t = t₁ ∧ (τ = m ∨ τ = τ₂)) ∨ (t = m + 1 ∧ τ = τ₂) then
          if ∃ a ∈ net.producerAntigens p,
            mergeTenderVar sched.tender a₀ t₁ m τ₂ a t τ = 1 then 1 else 0
        else sched.hasCommitment p t τ,
      extendsCap := sched.extendsCap,
      inventory := sched.inventory,
      vaccinated := sched.vaccinated,
      unvaccinated := sched.unvaccinated
    } := rfl

private lemma mergeTenders_effectiveCapacity {V A P : Type*} [DecidableEq A]
    (net : SupplyNetwork V A P) (params : TenderParameters V A P)
    (sched : TenderSchedule V A P) (a₀ : A) (t₁ m τ₂ : ℕ) (p : P) (t : ℕ) :
    effectiveCapacity params (mergeTenders net sched a₀ t₁ m τ₂) p t =
      effectiveCapacity params sched p t := rfl

private lemma sum_Icc_split_aux {f : ℕ → ℝ} {a m b : ℕ} (ham : a ≤ m) (hmb : m < b) :
    ∑ l ∈ Finset.Icc a b, f l = ∑ l ∈ Finset.Icc a m, f l + ∑ l ∈ Finset.Icc (m + 1) b, f l := by
  induction b with
  | zero => omega
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hmb) with rfl | hmk
    · rw [Finset.Icc_self, Finset.sum_singleton]
    · rw [Finset.sum_Icc_succ_top (by omega), ih hmk, add_assoc]

private lemma horizonSet_mem_of_Icc {T t τ l : ℕ} (ht : t ∈ horizonSet T)
    (hτ : τ ∈ tenderEndSet T t) (hl : l ∈ Finset.Icc t τ) : l ∈ horizonSet T :=
  mem_horizonSet_iff.mpr ⟨(mem_horizonSet_iff.mp ht).1.trans (Finset.mem_Icc.mp hl).1,
    (Finset.mem_Icc.mp hl).2.trans (mem_tenderEndSet_iff_le.mp hτ).2.2⟩

/-- Merging two consecutive tenders `[t₁, m]` and `[m + 1, τ₂]` whose combined duration
`τ₂ - t₁ + 1 ≤ 5` (i.e. `τ₂ ∈ tenderEndSet params.horizon t₁`) preserves repaired MINLP feasibility
under admissible parameters. -/
theorem mergeTenders_repairedFeasible {V A P : Type*} [Fintype V] [DecidableEq V] [Fintype P]
    [DecidableEq A] {net : SupplyNetwork V A P} {params : TenderParameters V A P}
    {sched : TenderSchedule V A P} (hadm : IsAdmissibleParameters params)
    (hfeas : IsRepairedMINLPFeasible net params sched)
    {a₀ : A} {t₁ m τ₂ : ℕ}
    (ht₁ : t₁ ∈ horizonSet params.horizon) (hm : m ∈ tenderEndSet params.horizon t₁)
    (hτ₂ : τ₂ ∈ tenderEndSet params.horizon t₁) (hmτ₂ : m < τ₂)
    (hF1 : sched.tender a₀ t₁ m = 1) (hF2 : sched.tender a₀ (m + 1) τ₂ = 1) :
    IsRepairedMINLPFeasible net params (mergeTenders net sched a₀ t₁ m τ₂) := by
  obtain ⟨hinit, hsup, hov, hcov, hlink, hccap, hbil, hpcap, hinv, hunvax, hroi, hnn, hbin⟩ :=
    (isRepairedMINLPFeasible_def net params sched).mp hfeas
  have hF_bin := (meetsBinaryIntegrality_def params sched).mp hbin |>.1
  have hY_bin := (meetsBinaryIntegrality_def params sched).mp hbin |>.2.2
  have ht₁_mem := mem_horizonSet_iff.mp ht₁
  have hm_mem := mem_tenderEndSet_iff_le.mp hm
  have hτ₂_mem := mem_tenderEndSet_iff_le.mp hτ₂
  have hm1_hor : m + 1 ∈ horizonSet params.horizon :=
    mem_horizonSet_iff.mpr ⟨by omega, by omega⟩
  have hτ₂_end2 : τ₂ ∈ tenderEndSet params.horizon (m + 1) :=
    mem_tenderEndSet_iff_le.mpr ⟨by omega, by omega, hτ₂_mem.2.2⟩
  rw [isRepairedMINLPFeasible_def]
  refine ⟨hinit, ?_, ?_, ?_, ?_, ?_, ?_, hpcap, hinv, hunvax, hroi, ?_, ?_⟩
  · rw [meetsTenderSupply_def]
    intro a t ht τ hτ
    rw [mergeTenders_def]
    dsimp only
    by_cases hmerge : a = a₀ ∧ t = t₁ ∧ τ = τ₂
    · obtain ⟨ha_eq, ht_eq, hτ_eq⟩ := hmerge
      subst a t τ
      rw [mergeTenderVar_def]
      simp only [and_self, ↓reduceIte, mul_one]
      have hsup1 := (meetsTenderSupply_def net params sched).mp hsup a₀ t₁ ht₁ m hm
      have hsup2 := (meetsTenderSupply_def net params sched).mp hsup a₀ (m + 1) hm1_hor τ₂ hτ₂_end2
      rw [hF1, mul_one] at hsup1
      rw [hF2, mul_one] at hsup2
      have hsplit : ∀ p ∈ net.antigenProducers a₀,
          ∑ l ∈ Finset.Icc t₁ τ₂, sched.produces p l =
            ∑ l ∈ Finset.Icc t₁ m, sched.produces p l +
              ∑ l ∈ Finset.Icc (m + 1) τ₂, sched.produces p l :=
        fun p _ ↦ sum_Icc_split_aux hm_mem.1 hmτ₂
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
      have hdur : ((τ₂ - t₁ + 1 : ℕ) : ℝ) =
          ((m - t₁ + 1 : ℕ) : ℝ) + ((τ₂ - (m + 1) + 1 : ℕ) : ℝ) := by
        have hnat : τ₂ - t₁ + 1 = (m - t₁ + 1) + (τ₂ - (m + 1) + 1) := by omega
        exact_mod_cast hnat
      linarith
    · have hle : mergeTenderVar sched.tender a₀ t₁ m τ₂ a t τ ≤ sched.tender a t τ := by
        rw [mergeTenderVar_def]
        by_cases h1 : a = a₀ ∧ t = t₁ ∧ τ = τ₂
        · exact False.elim (hmerge h1)
        · simp only [h1, ↓reduceIte]
          split_ifs
          · exact (hF_bin a t ht τ hτ).nonneg
          · exact le_rfl
      have hdur_nn : (0 : ℝ) ≤ ((τ - t + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      exact (mul_le_mul_of_nonneg_left hle hdur_nn).trans
        ((meetsTenderSupply_def net params sched).mp hsup a t ht τ hτ)
  · rw [meetsNoSameStartOverlap_def]
    intro a t ht τ hτ τ' hτ' hne
    rw [mergeTenders_def]
    dsimp only
    by_cases ha : a = a₀ ∧ t = t₁
    · obtain ⟨ha_eq, ht_eq⟩ := ha
      subst a t
      have hτ_le1 : mergeTenderVar sched.tender a₀ t₁ m τ₂ a₀ t₁ τ ≤ 1 :=
        (isBinary_mergeTenderVar (hF_bin a₀ t₁ ht₁ τ hτ) a₀ t₁ m τ₂).le_one
      have hτ'_le1 : mergeTenderVar sched.tender a₀ t₁ m τ₂ a₀ t₁ τ' ≤ 1 :=
        (isBinary_mergeTenderVar (hF_bin a₀ t₁ ht₁ τ' hτ') a₀ t₁ m τ₂).le_one
      by_cases hτ_eq : τ = τ₂
      · subst τ
        have hτ'_0 : mergeTenderVar sched.tender a₀ t₁ m τ₂ a₀ t₁ τ' = 0 := by
          rw [mergeTenderVar_def]
          split_ifs with h1 h2
          · exact False.elim (hne.symm h1.2.2)
          · rfl
          · have hnotm : τ' ≠ m := fun heq ↦ h2 ⟨rfl, Or.inl ⟨rfl, heq⟩⟩
            have hov' := (meetsNoSameStartOverlap_def params sched).mp hov a₀ t₁ ht₁ m hm τ' hτ'
              hnotm.symm
            rw [hF1] at hov'
            linarith [(hF_bin a₀ t₁ ht₁ τ' hτ').nonneg]
        linarith
      · have hτ_0 : mergeTenderVar sched.tender a₀ t₁ m τ₂ a₀ t₁ τ = 0 := by
          rw [mergeTenderVar_def]
          split_ifs with h1 h2
          · exact False.elim (hτ_eq h1.2.2)
          · rfl
          · have hnotm : τ ≠ m := fun heq ↦ h2 ⟨rfl, Or.inl ⟨rfl, heq⟩⟩
            have hov' := (meetsNoSameStartOverlap_def params sched).mp hov a₀ t₁ ht₁ m hm τ hτ
              hnotm.symm
            rw [hF1] at hov'
            linarith [(hF_bin a₀ t₁ ht₁ τ hτ).nonneg]
        linarith
    · have hle1 : mergeTenderVar sched.tender a₀ t₁ m τ₂ a t τ ≤ sched.tender a t τ := by
        rw [mergeTenderVar_def]
        split_ifs with h1 h2
        · exact False.elim (ha ⟨h1.1, h1.2.1⟩)
        · exact (hF_bin a t ht τ hτ).nonneg
        · exact le_rfl
      have hle2 : mergeTenderVar sched.tender a₀ t₁ m τ₂ a t τ' ≤ sched.tender a t τ' := by
        rw [mergeTenderVar_def]
        split_ifs with h1 h2
        · exact False.elim (ha ⟨h1.1, h1.2.1⟩)
        · exact (hF_bin a t ht τ' hτ').nonneg
        · exact le_rfl
      exact (add_le_add hle1 hle2).trans
        ((meetsNoSameStartOverlap_def params sched).mp hov a t ht τ hτ τ' hτ' hne)
  · rw [meetsActiveHorizonCoverage_def]
    intro a l hl
    rw [mergeTenders_def]
    dsimp only
    have hcov' := (meetsActiveHorizonCoverage_def params sched).mp hcov a l hl
    by_cases ha : a = a₀
    · subst a
      by_cases hl_win : t₁ ≤ l ∧ l ≤ τ₂
      · have hhl := mem_horizonSet_iff.mp hl
        have ht₁_icc : t₁ ∈ Finset.Icc (max 1 (l - 4)) l :=
          Finset.mem_Icc.mpr ⟨max_le ht₁_mem.1 (by omega), hl_win.1⟩
        have hτ₂_filt : τ₂ ∈ (tenderEndSet params.horizon t₁).filter (fun τ ↦ l ≤ τ) :=
          Finset.mem_filter.mpr ⟨hτ₂, hl_win.2⟩
        have hnonneg : ∀ t ∈ Finset.Icc (max 1 (l - 4)) l,
            ∀ τ ∈ (tenderEndSet params.horizon t).filter (fun τ ↦ l ≤ τ),
              0 ≤ mergeTenderVar sched.tender a₀ t₁ m τ₂ a₀ t τ := by
          intro t ht τ hτ
          have ht_icc := Finset.mem_Icc.mp ht
          have ht_hor : t ∈ horizonSet params.horizon :=
            mem_horizonSet_iff.mpr ⟨(le_max_left 1 (l - 4)).trans ht_icc.1, ht_icc.2.trans hhl.2⟩
          exact (isBinary_mergeTenderVar (hF_bin a₀ t ht_hor τ (Finset.mem_filter.mp hτ).1)
            a₀ t₁ m τ₂).nonneg
        have hle1 := Finset.single_le_sum (hnonneg t₁ ht₁_icc) hτ₂_filt
        have hle2 := Finset.single_le_sum (fun t ht ↦ Finset.sum_nonneg (hnonneg t ht)) ht₁_icc
        have h1 : (1 : ℝ) = mergeTenderVar sched.tender a₀ t₁ m τ₂ a₀ t₁ τ₂ := by
          rw [mergeTenderVar_def]; simp
        linarith
      · refine hcov'.trans (Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun τ hτ ↦ ?_)
        have hlτ : l ≤ τ := (Finset.mem_filter.mp hτ).2
        rw [mergeTenderVar_def]
        split_ifs with h1 h2
        · rcases h1 with ⟨_, rfl, rfl⟩
          exact False.elim (hl_win ⟨(Finset.mem_Icc.mp ‹_›).2, hlτ⟩)
        · rcases h2.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact False.elim (hl_win ⟨(Finset.mem_Icc.mp ‹_›).2, hlτ.trans hmτ₂.le⟩)
          · have hm1_le : m + 1 ≤ l := (Finset.mem_Icc.mp ‹_›).2
            exact False.elim (hl_win ⟨by omega, hlτ⟩)
        · exact le_rfl
    · refine hcov'.trans (Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun τ _ ↦ ?_)
      rw [mergeTenderVar_def]
      split_ifs with h1 h2
      · exact False.elim (ha h1.1)
      · exact False.elim (ha h2.1)
      · exact le_rfl
  · rw [meetsPortfolioLinking_def]
    intro p t ht τ hτ
    rw [mergeTenders_def]
    dsimp only
    by_cases hmod : (t = t₁ ∧ (τ = m ∨ τ = τ₂)) ∨ (t = m + 1 ∧ τ = τ₂)
    · simp only [hmod, ↓reduceIte]
      by_cases hex : ∃ a ∈ net.producerAntigens p,
          mergeTenderVar sched.tender a₀ t₁ m τ₂ a t τ = 1
      · simp only [hex, ↓reduceIte, mul_one]
        obtain ⟨a, ha, ha1⟩ := hex
        have hnn : ∀ x ∈ net.producerAntigens p,
            0 ≤ mergeTenderVar sched.tender a₀ t₁ m τ₂ x t τ :=
          fun x _ ↦ (isBinary_mergeTenderVar (hF_bin x t ht τ hτ) a₀ t₁ m τ₂).nonneg
        have hle1 : mergeTenderVar sched.tender a₀ t₁ m τ₂ a t τ ≤
            ∑ x ∈ net.producerAntigens p, mergeTenderVar sched.tender a₀ t₁ m τ₂ x t τ :=
          Finset.single_le_sum hnn ha
        have hle2 : ∑ x ∈ net.producerAntigens p,
              mergeTenderVar sched.tender a₀ t₁ m τ₂ x t τ ≤
            ∑ _x ∈ net.producerAntigens p, (1 : ℝ) :=
          Finset.sum_le_sum fun x _ ↦
            (isBinary_mergeTenderVar (hF_bin x t ht τ hτ) a₀ t₁ m τ₂).le_one
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hle2
        exact ⟨by linarith, hle2⟩
      · simp only [hex, ↓reduceIte, mul_zero]
        have hsum0 : ∑ a ∈ net.producerAntigens p,
            mergeTenderVar sched.tender a₀ t₁ m τ₂ a t τ = 0 := by
          refine Finset.sum_eq_zero fun a ha ↦ ?_
          exact (isBinary_mergeTenderVar (hF_bin a t ht τ hτ) a₀ t₁ m τ₂).eq_zero_of_ne_one
            fun h1 ↦ hex ⟨a, ha, h1⟩
        rw [hsum0]
        exact ⟨le_rfl, le_rfl⟩
    · simp only [hmod, ↓reduceIte]
      have heq : ∑ a ∈ net.producerAntigens p, mergeTenderVar sched.tender a₀ t₁ m τ₂ a t τ =
          ∑ a ∈ net.producerAntigens p, sched.tender a t τ :=
        Finset.sum_congr rfl fun a _ ↦
          mergeTenderVar_eq_of_not_modified sched.tender a₀ t₁ m τ₂ hmod
      rw [heq]
      exact (meetsPortfolioLinking_def net params sched).mp hlink p t ht τ hτ
  · rw [meetsCommitmentCapacity_def]
    intro p t ht τ hτ
    simp_rw [mergeTenders_effectiveCapacity]
    rw [mergeTenders_def]
    dsimp only
    by_cases hmod : (t = t₁ ∧ (τ = m ∨ τ = τ₂)) ∨ (t = m + 1 ∧ τ = τ₂)
    · simp only [hmod, ↓reduceIte, ← Finset.mul_sum]
      set W' : ℝ := if ∃ a ∈ net.producerAntigens p,
          mergeTenderVar sched.tender a₀ t₁ m τ₂ a t τ = 1 then 1 else 0
      have hW'_nn : 0 ≤ W' := by dsimp only [W']; split_ifs <;> norm_num
      have hcomm : ∑ v ∈ net.producerVaccines p, ∑ l ∈ Finset.Icc t τ, sched.delivery v p l =
          ∑ l ∈ Finset.Icc t τ, ∑ v ∈ net.producerVaccines p, sched.delivery v p l :=
        Finset.sum_comm
      rw [hcomm]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l hl ↦ ?_) hW'_nn
      have hl_hor := horizonSet_mem_of_Icc ht hτ hl
      have hpcap_l := (meetsPeriodCapacity_def net params sched).mp hpcap p l hl_hor
      have hcap_nn : 0 ≤ effectiveCapacity params sched p l :=
        (hadm.2.2.2.2.1 p l).trans
          (baseCapacity_le_effectiveCapacity params sched p l hadm fun k hk ↦
            (hY_bin p k (mem_horizonSet_iff.mpr
              ⟨(Finset.mem_Icc.mp hk).1,
                (Finset.mem_Icc.mp hk).2.trans (mem_horizonSet_iff.mp hl_hor).2⟩)).2.nonneg)
      have hY_le1 := (hY_bin p l hl_hor).1.le_one
      exact hpcap_l.trans (mul_le_of_le_one_left hcap_nn hY_le1)
    · simp only [hmod, ↓reduceIte]
      exact (meetsCommitmentCapacity_def net params sched).mp hccap p t ht τ hτ
  · rw [meetsBilinearDeliveryBound_def]
    intro v p hp t ht τ hτ
    rw [mergeTenders_def]
    dsimp only
    by_cases hmod : (t = t₁ ∧ (τ = m ∨ τ = τ₂)) ∨ (t = m + 1 ∧ τ = τ₂)
    · simp only [hmod, ↓reduceIte, le_rfl]
    · simp only [hmod, ↓reduceIte]
      exact (meetsBilinearDeliveryBound_def net params sched).mp hbil v p hp t ht τ hτ
  · rw [meetsNonnegativity_def]
    refine ⟨fun v p hp t ht ↦ ⟨fun τ hτ ↦ ?_,
        ((meetsNonnegativity_def net params sched).mp hnn).1 v p hp t ht |>.2⟩,
      ((meetsNonnegativity_def net params sched).mp hnn).2⟩
    rw [mergeTenders_def]
    dsimp only
    by_cases hmod : (t = t₁ ∧ (τ = m ∨ τ = τ₂)) ∨ (t = m + 1 ∧ τ = τ₂)
    · simp only [hmod, ↓reduceIte]
      refine mul_nonneg (by split_ifs <;> norm_num) (Finset.sum_nonneg fun l hl ↦ ?_)
      exact (((meetsNonnegativity_def net params sched).mp hnn).1 v p hp l
        (horizonSet_mem_of_Icc ht hτ hl)).2
    · simp only [hmod, ↓reduceIte]
      exact (((meetsNonnegativity_def net params sched).mp hnn).1 v p hp t ht).1 τ hτ
  · rw [meetsBinaryIntegrality_def]
    refine ⟨fun a t ht τ hτ ↦ ?_, fun p t ht τ hτ ↦ ?_,
      (meetsBinaryIntegrality_def params sched).mp hbin |>.2.2⟩
    · rw [mergeTenders_def]
      exact isBinary_mergeTenderVar (hF_bin a t ht τ hτ) a₀ t₁ m τ₂
    · rw [mergeTenders_def]
      dsimp only
      split_ifs
      · exact Optimization.isBinary_one
      · exact Optimization.isBinary_zero
      · exact (meetsBinaryIntegrality_def params sched).mp hbin |>.2.1 p t ht τ hτ

/-- Exact objective identity under `mergeTenders`: for any schedule satisfying same-start
non-overlap and binary tender integrality, merging consecutive tenders `[t₁, m]` and `[m + 1, τ₂]`
for antigen `a₀` reduces `totalObjective` by exactly
`params.discountFactor ^ (m + 1) * params.tenderSetupCost (m + 1)`. -/
theorem totalObjective_mergeTenders {V A P : Type*} [Fintype V] [DecidableEq V] [Fintype A]
    [Fintype P] [DecidableEq A] (net : SupplyNetwork V A P) (params : TenderParameters V A P)
    (sched : TenderSchedule V A P) (hov : MeetsNoSameStartOverlap params sched)
    (hbin : MeetsBinaryIntegrality params sched) {a₀ : A} {t₁ m τ₂ : ℕ}
    (ht₁ : t₁ ∈ horizonSet params.horizon) (hm : m ∈ tenderEndSet params.horizon t₁)
    (hτ₂ : τ₂ ∈ tenderEndSet params.horizon t₁) (hmτ₂ : m < τ₂)
    (hF1 : sched.tender a₀ t₁ m = 1) (hF2 : sched.tender a₀ (m + 1) τ₂ = 1) :
    totalObjective net params (mergeTenders net sched a₀ t₁ m τ₂) =
      totalObjective net params sched -
        params.discountFactor ^ (m + 1) * params.tenderSetupCost (m + 1) := by
  have hm_mem := mem_tenderEndSet_iff_le.mp hm
  have hτ₂_mem := mem_tenderEndSet_iff_le.mp hτ₂
  have hm1_hor : m + 1 ∈ horizonSet params.horizon :=
    mem_horizonSet_iff.mpr ⟨by omega, by omega⟩
  have hτ₂_end2 : τ₂ ∈ tenderEndSet params.horizon (m + 1) :=
    mem_tenderEndSet_iff_le.mpr ⟨by omega, by omega, hτ₂_mem.2.2⟩
  have hF_bin := (meetsBinaryIntegrality_def params sched).mp hbin |>.1
  have hFτ₂_0 : sched.tender a₀ t₁ τ₂ = 0 := by
    have hov' := (meetsNoSameStartOverlap_def params sched).mp hov a₀ t₁ ht₁ m hm τ₂ hτ₂ hmτ₂.ne
    rw [hF1] at hov'
    linarith [(hF_bin a₀ t₁ ht₁ τ₂ hτ₂).nonneg]
  have hperiod : ∀ t ∈ horizonSet params.horizon,
      periodTenderCost params (mergeTenders net sched a₀ t₁ m τ₂) t =
        periodTenderCost params sched t -
          if t = m + 1 then params.tenderSetupCost (m + 1) else 0 := by
    intro t _
    rw [periodTenderCost_def, periodTenderCost_def, mergeTenders_def]
    dsimp only
    by_cases ht1 : t = t₁
    · subst t
      have ht₁_ne : t₁ ≠ m + 1 := by omega
      simp only [ht₁_ne, ↓reduceIte, sub_zero]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases ha : a = a₀
      · subst a
        rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
        have hterm : ∀ τ ∈ tenderEndSet params.horizon t₁,
            params.tenderSetupCost t₁ * mergeTenderVar sched.tender a₀ t₁ m τ₂ a₀ t₁ τ -
              params.tenderSetupCost t₁ * sched.tender a₀ t₁ τ =
            (if τ = τ₂ then params.tenderSetupCost t₁ else 0) -
              (if τ = m then params.tenderSetupCost t₁ else 0) := by
          intro τ _
          by_cases hτ₂' : τ = τ₂
          · subst τ
            have hne : τ₂ ≠ m := hmτ₂.ne'
            simp [mergeTenderVar_def, hne, hFτ₂_0]
          · by_cases hm' : τ = m
            · subst τ
              simp [mergeTenderVar_def, hτ₂', hF1]
            · simp [mergeTenderVar_def, hτ₂', hm']
        rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
        simp only [Finset.sum_ite_eq', hτ₂, hm, ↓reduceIte, sub_self]
      · refine Finset.sum_congr rfl fun τ _ ↦ ?_
        simp [mergeTenderVar_def, ha]
    · by_cases hm1 : t = m + 1
      · subst t
        simp only [↓reduceIte]
        have hterm : ∀ a : A, ∀ τ ∈ tenderEndSet params.horizon (m + 1),
            params.tenderSetupCost (m + 1) * mergeTenderVar sched.tender a₀ t₁ m τ₂ a (m + 1) τ =
              params.tenderSetupCost (m + 1) * sched.tender a (m + 1) τ -
                if a = a₀ ∧ τ = τ₂ then params.tenderSetupCost (m + 1) else 0 := by
          intro a τ _
          by_cases ha : a = a₀
          · subst a
            by_cases hτ₂' : τ = τ₂
            · subst τ
              simp [mergeTenderVar_def, ht1, hF2]
            · simp [mergeTenderVar_def, ht1, hτ₂']
          · simp [mergeTenderVar_def, ha]
        rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl (hterm a)]
        simp only [Finset.sum_sub_distrib]
        have hsub : (∑ a : A, ∑ τ ∈ tenderEndSet params.horizon (m + 1),
              if a = a₀ ∧ τ = τ₂ then params.tenderSetupCost (m + 1) else 0) =
            params.tenderSetupCost (m + 1) := by
          have h1 : ∀ a : A, (∑ τ ∈ tenderEndSet params.horizon (m + 1),
                if a = a₀ ∧ τ = τ₂ then params.tenderSetupCost (m + 1) else 0) =
              if a = a₀ then params.tenderSetupCost (m + 1) else 0 := fun a ↦ by
            by_cases ha : a = a₀
            · subst ha; simp [hτ₂_end2]
            · simp [ha]
          rw [Finset.sum_congr rfl fun a _ ↦ h1 a]
          simp
        rw [hsub]
      · simp only [hm1, ↓reduceIte, sub_zero]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
        rw [mergeTenderVar_eq_of_not_modified]
        rintro (⟨hcontra, _⟩ | ⟨hcontra, _⟩)
        · exact ht1 hcontra
        · exact hm1 hcontra
  have hpurch : ∀ t, periodPurchaseCost net params (mergeTenders net sched a₀ t₁ m τ₂) t =
      periodPurchaseCost net params sched t := fun _ ↦ rfl
  have hunvax : ∀ t, periodUnvaxCost params (mergeTenders net sched a₀ t₁ m τ₂) t =
      periodUnvaxCost params sched t := fun _ ↦ rfl
  have hhold : ∀ t, periodHoldingCost params (mergeTenders net sched a₀ t₁ m τ₂) t =
      periodHoldingCost params sched t := fun _ ↦ rfl
  have hcap : ∀ t, periodCapExtCost params (mergeTenders net sched a₀ t₁ m τ₂) t =
      periodCapExtCost params sched t := fun _ ↦ rfl
  rw [totalObjective_def, totalObjective_def]
  have hcongr : ∀ t ∈ horizonSet params.horizon,
      params.discountFactor ^ t *
        (periodTenderCost params (mergeTenders net sched a₀ t₁ m τ₂) t +
          periodPurchaseCost net params (mergeTenders net sched a₀ t₁ m τ₂) t +
          periodUnvaxCost params (mergeTenders net sched a₀ t₁ m τ₂) t +
          periodHoldingCost params (mergeTenders net sched a₀ t₁ m τ₂) t +
          periodCapExtCost params (mergeTenders net sched a₀ t₁ m τ₂) t) =
      params.discountFactor ^ t *
        (periodTenderCost params sched t + periodPurchaseCost net params sched t +
          periodUnvaxCost params sched t + periodHoldingCost params sched t +
          periodCapExtCost params sched t) -
        if t = m + 1 then params.discountFactor ^ (m + 1) * params.tenderSetupCost (m + 1)
        else 0 := by
    intro t ht
    rw [hperiod t ht, hpurch t, hunvax t, hhold t, hcap t]
    split_ifs with h
    · subst h; ring
    · ring
  rw [Finset.sum_congr rfl hcongr, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq', hm1_hor, ↓reduceIte]

/-- Strict objective improvement under `mergeTenders` whenever the eliminated initiation cost
`params.tenderSetupCost (m + 1)` is strictly positive. -/
theorem totalObjective_mergeTenders_lt {V A P : Type*} [Fintype V] [DecidableEq V] [Fintype A]
    [Fintype P] [DecidableEq A] (net : SupplyNetwork V A P) (params : TenderParameters V A P)
    (sched : TenderSchedule V A P) (hadm : IsAdmissibleParameters params)
    (hov : MeetsNoSameStartOverlap params sched) (hbin : MeetsBinaryIntegrality params sched)
    {a₀ : A} {t₁ m τ₂ : ℕ}
    (ht₁ : t₁ ∈ horizonSet params.horizon) (hm : m ∈ tenderEndSet params.horizon t₁)
    (hτ₂ : τ₂ ∈ tenderEndSet params.horizon t₁) (hmτ₂ : m < τ₂)
    (hF1 : sched.tender a₀ t₁ m = 1) (hF2 : sched.tender a₀ (m + 1) τ₂ = 1)
    (hg : 0 < params.tenderSetupCost (m + 1)) :
    totalObjective net params (mergeTenders net sched a₀ t₁ m τ₂) <
      totalObjective net params sched := by
  rw [totalObjective_mergeTenders net params sched hov hbin ht₁ hm hτ₂ hmτ₂ hF1 hF2]
  have hdisc_pos : 0 < params.discountFactor ^ (m + 1) :=
    pow_pos hadm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _
  have hpos : 0 < params.discountFactor ^ (m + 1) * params.tenderSetupCost (m + 1) :=
    mul_pos hdisc_pos hg
  linarith

/-- Optimality exclusion of adjacent short tenders: under admissible parameters and positive
tender setup cost `g_{m + 1} > 0`, no schedule optimal for the repaired MINLP can schedule two
consecutive tenders `[t₁, m]` and `[m + 1, τ₂]` for the same antigen whose combined span
`τ₂ - t₁ + 1 ≤ 5`. -/
theorem not_adjacent_short_tenders_of_isRepairedMINLPOptimal {V A P : Type*} [Fintype V]
    [DecidableEq V] [Fintype A] [Fintype P] [DecidableEq A]
    {net : SupplyNetwork V A P} {params : TenderParameters V A P}
    {sched : TenderSchedule V A P} (hadm : IsAdmissibleParameters params)
    (hopt : IsRepairedMINLPOptimal net params sched)
    {a₀ : A} {t₁ m τ₂ : ℕ}
    (ht₁ : t₁ ∈ horizonSet params.horizon) (hm : m ∈ tenderEndSet params.horizon t₁)
    (hτ₂ : τ₂ ∈ tenderEndSet params.horizon t₁) (hmτ₂ : m < τ₂)
    (hg : 0 < params.tenderSetupCost (m + 1)) :
    ¬ (sched.tender a₀ t₁ m = 1 ∧ sched.tender a₀ (m + 1) τ₂ = 1) := by
  rintro ⟨hF1, hF2⟩
  obtain ⟨hfeas, hmin⟩ := (isRepairedMINLPOptimal_def net params sched).mp hopt
  have hfeas_raw := (isRepairedMINLPFeasible_def net params sched).mp hfeas
  have hov := hfeas_raw.2.2.1
  have hbin := hfeas_raw.2.2.2.2.2.2.2.2.2.2.2.2
  have hmerged_feas := mergeTenders_repairedFeasible hadm hfeas ht₁ hm hτ₂ hmτ₂ hF1 hF2
  have hlt := totalObjective_mergeTenders_lt net params sched hadm hov hbin
    ht₁ hm hτ₂ hmτ₂ hF1 hF2 hg
  have hle := hmin _ hmerged_feas
  linarith

end MaximalTenderDuration

/-! ### Euclidean Schedule Vector Space and Cosine Similarity -/

section CosineSimilarity

private def tenderIndexSigma (A : Type*) [Fintype A] (T : ℕ) : Finset (Σ _ : A, Σ _ : ℕ, ℕ) :=
  Finset.univ.sigma fun _ ↦ (horizonSet T).sigma (tenderEndSet T)

/-- Euclidean inner product of the tender-indicator vectors of two schedules over `A` and
horizon `T`. -/
def scheduleTenderInner {V A P : Type*} [Fintype A] (T : ℕ)
    (sched₁ sched₂ : TenderSchedule V A P) : ℝ :=
  ∑ a : A, ∑ t ∈ horizonSet T, ∑ τ ∈ tenderEndSet T t,
    sched₁.tender a t τ * sched₂.tender a t τ

lemma scheduleTenderInner_def {V A P : Type*} [Fintype A] (T : ℕ)
    (sched₁ sched₂ : TenderSchedule V A P) :
    scheduleTenderInner T sched₁ sched₂ =
      ∑ a : A, ∑ t ∈ horizonSet T, ∑ τ ∈ tenderEndSet T t,
        sched₁.tender a t τ * sched₂.tender a t τ := rfl

private lemma scheduleTenderInner_eq_sum_sigma {V A P : Type*} [Fintype A] (T : ℕ)
    (sched₁ sched₂ : TenderSchedule V A P) :
    scheduleTenderInner T sched₁ sched₂ =
      ∑ x ∈ tenderIndexSigma A T,
        sched₁.tender x.1 x.2.1 x.2.2 * sched₂.tender x.1 x.2.1 x.2.2 := by
  simp only [scheduleTenderInner_def, tenderIndexSigma, Finset.sum_sigma]

/-- Squared Euclidean norm of a schedule's tender-indicator vector. -/
def scheduleTenderNormSq {V A P : Type*} [Fintype A] (T : ℕ)
    (sched : TenderSchedule V A P) : ℝ :=
  scheduleTenderInner T sched sched

lemma scheduleTenderNormSq_def {V A P : Type*} [Fintype A] (T : ℕ)
    (sched : TenderSchedule V A P) :
    scheduleTenderNormSq T sched = scheduleTenderInner T sched sched := rfl

/-- Euclidean norm of a schedule's tender-indicator vector. -/
noncomputable def scheduleTenderNorm {V A P : Type*} [Fintype A] (T : ℕ)
    (sched : TenderSchedule V A P) : ℝ :=
  Real.sqrt (scheduleTenderNormSq T sched)

lemma scheduleTenderNorm_def {V A P : Type*} [Fintype A] (T : ℕ)
    (sched : TenderSchedule V A P) :
    scheduleTenderNorm T sched = Real.sqrt (scheduleTenderNormSq T sched) := rfl

/-- Cosine similarity between the tender-indicator vectors of two schedules. -/
noncomputable def scheduleCosineSimilarity {V A P : Type*} [Fintype A] (T : ℕ)
    (sched₁ sched₂ : TenderSchedule V A P) : ℝ :=
  scheduleTenderInner T sched₁ sched₂ /
    (scheduleTenderNorm T sched₁ * scheduleTenderNorm T sched₂)

lemma scheduleCosineSimilarity_def {V A P : Type*} [Fintype A] (T : ℕ)
    (sched₁ sched₂ : TenderSchedule V A P) :
    scheduleCosineSimilarity T sched₁ sched₂ =
      scheduleTenderInner T sched₁ sched₂ /
        (scheduleTenderNorm T sched₁ * scheduleTenderNorm T sched₂) := rfl

lemma scheduleTenderNormSq_nonneg {V A P : Type*} [Fintype A] (T : ℕ)
    (sched : TenderSchedule V A P) :
    0 ≤ scheduleTenderNormSq T sched := by
  rw [scheduleTenderNormSq_def, scheduleTenderInner_def]
  exact Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun t _ ↦
    Finset.sum_nonneg fun τ _ ↦ mul_self_nonneg _

lemma scheduleTenderNorm_nonneg {V A P : Type*} [Fintype A] (T : ℕ)
    (sched : TenderSchedule V A P) :
    0 ≤ scheduleTenderNorm T sched :=
  Real.sqrt_nonneg _

/-- Symmetry of the schedule tender inner product. -/
theorem scheduleTenderInner_comm {V A P : Type*} [Fintype A] (T : ℕ)
    (sched₁ sched₂ : TenderSchedule V A P) :
    scheduleTenderInner T sched₁ sched₂ = scheduleTenderInner T sched₂ sched₁ := by
  simp only [scheduleTenderInner_def, mul_comm]

/-- Symmetry of schedule cosine similarity. -/
theorem scheduleCosineSimilarity_comm {V A P : Type*} [Fintype A] (T : ℕ)
    (sched₁ sched₂ : TenderSchedule V A P) :
    scheduleCosineSimilarity T sched₁ sched₂ = scheduleCosineSimilarity T sched₂ sched₁ := by
  rw [scheduleCosineSimilarity_def, scheduleCosineSimilarity_def,
    scheduleTenderInner_comm, mul_comm (scheduleTenderNorm T sched₁)]

/-- Cauchy–Schwarz inequality for schedule tender-indicator vectors. -/
theorem abs_scheduleTenderInner_le_mul_norm {V A P : Type*} [Fintype A] (T : ℕ)
    (sched₁ sched₂ : TenderSchedule V A P) :
    |scheduleTenderInner T sched₁ sched₂| ≤
      scheduleTenderNorm T sched₁ * scheduleTenderNorm T sched₂ := by
  have hcs : (scheduleTenderInner T sched₁ sched₂) ^ 2 ≤
      scheduleTenderNormSq T sched₁ * scheduleTenderNormSq T sched₂ := by
    rw [scheduleTenderNormSq_def, scheduleTenderNormSq_def,
      scheduleTenderInner_eq_sum_sigma, scheduleTenderInner_eq_sum_sigma,
      scheduleTenderInner_eq_sum_sigma]
    have h := Finset.sum_mul_sq_le_sq_mul_sq (tenderIndexSigma A T)
      (fun x ↦ sched₁.tender x.1 x.2.1 x.2.2) (fun x ↦ sched₂.tender x.1 x.2.1 x.2.2)
    simpa only [sq] using h
  rw [← Real.sqrt_sq_eq_abs, scheduleTenderNorm_def, scheduleTenderNorm_def,
    ← Real.sqrt_mul (scheduleTenderNormSq_nonneg T sched₁)]
  exact Real.sqrt_le_sqrt hcs

/-- Cosine similarity of any two tender schedules is at most `1`. -/
theorem scheduleCosineSimilarity_le_one {V A P : Type*} [Fintype A] (T : ℕ)
    (sched₁ sched₂ : TenderSchedule V A P) :
    scheduleCosineSimilarity T sched₁ sched₂ ≤ 1 := by
  rw [scheduleCosineSimilarity_def]
  have hprod_nn : 0 ≤ scheduleTenderNorm T sched₁ * scheduleTenderNorm T sched₂ :=
    mul_nonneg (scheduleTenderNorm_nonneg T sched₁) (scheduleTenderNorm_nonneg T sched₂)
  rcases eq_or_lt_of_le hprod_nn with hzero | hpos
  · rw [← hzero, div_zero]
    exact zero_le_one
  · rw [div_le_one hpos]
    exact (le_abs_self _).trans (abs_scheduleTenderInner_le_mul_norm T sched₁ sched₂)

/-- Cosine similarity of any two schedules with nonnegative tender variables is nonnegative. -/
theorem scheduleCosineSimilarity_nonneg {V A P : Type*} [Fintype A] (T : ℕ)
    {sched₁ sched₂ : TenderSchedule V A P}
    (h1 : ∀ a : A, ∀ t ∈ horizonSet T, ∀ τ ∈ tenderEndSet T t, 0 ≤ sched₁.tender a t τ)
    (h2 : ∀ a : A, ∀ t ∈ horizonSet T, ∀ τ ∈ tenderEndSet T t, 0 ≤ sched₂.tender a t τ) :
    0 ≤ scheduleCosineSimilarity T sched₁ sched₂ := by
  rw [scheduleCosineSimilarity_def]
  refine div_nonneg ?_ (mul_nonneg (scheduleTenderNorm_nonneg T sched₁)
    (scheduleTenderNorm_nonneg T sched₂))
  rw [scheduleTenderInner_def]
  exact Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun t ht ↦
    Finset.sum_nonneg fun τ hτ ↦ mul_nonneg (h1 a t ht τ hτ) (h2 a t ht τ hτ)

/-- Unit self-similarity: any schedule with at least one nonzero tender variable over horizon `T`
has cosine similarity `1` with itself. -/
theorem scheduleCosineSimilarity_self {V A P : Type*} [Fintype A] (T : ℕ)
    {sched : TenderSchedule V A P}
    (hne : ∃ a : A, ∃ t ∈ horizonSet T, ∃ τ ∈ tenderEndSet T t, sched.tender a t τ ≠ 0) :
    scheduleCosineSimilarity T sched sched = 1 := by
  obtain ⟨a, t, ht, τ, hτ, hnz⟩ := hne
  have ha : a ∈ (Finset.univ : Finset A) := Finset.mem_univ a
  have hsq_pos : 0 < scheduleTenderNormSq T sched := by
    rw [scheduleTenderNormSq_def, scheduleTenderInner_def]
    have hnn : ∀ a' ∈ (Finset.univ : Finset A), ∀ t' ∈ horizonSet T,
        ∀ τ' ∈ tenderEndSet T t', 0 ≤ sched.tender a' t' τ' * sched.tender a' t' τ' :=
      fun _ _ _ _ _ _ ↦ mul_self_nonneg _
    have h1 : sched.tender a t τ * sched.tender a t τ ≤
        ∑ τ' ∈ tenderEndSet T t, sched.tender a t τ' * sched.tender a t τ' :=
      Finset.single_le_sum (hnn a ha t ht) hτ
    have h2 : (∑ τ' ∈ tenderEndSet T t, sched.tender a t τ' * sched.tender a t τ') ≤
        ∑ t' ∈ horizonSet T, ∑ τ' ∈ tenderEndSet T t',
          sched.tender a t' τ' * sched.tender a t' τ' :=
      Finset.single_le_sum (fun t' ht' ↦ Finset.sum_nonneg (hnn a ha t' ht')) ht
    have h3 : (∑ t' ∈ horizonSet T, ∑ τ' ∈ tenderEndSet T t',
          sched.tender a t' τ' * sched.tender a t' τ') ≤
        ∑ a' : A, ∑ t' ∈ horizonSet T, ∑ τ' ∈ tenderEndSet T t',
          sched.tender a' t' τ' * sched.tender a' t' τ' :=
      Finset.single_le_sum (fun a' ha' ↦ Finset.sum_nonneg
        fun t' ht' ↦ Finset.sum_nonneg (hnn a' ha' t' ht')) ha
    exact lt_of_lt_of_le (mul_self_pos.mpr hnz) (h1.trans (h2.trans h3))
  rw [scheduleCosineSimilarity_def, scheduleTenderNorm_def, ← scheduleTenderNormSq_def,
    Real.mul_self_sqrt hsq_pos.le, div_self hsq_pos.ne']

end CosineSimilarity

/-! ### Unvaccinated-Children Penalty $\beta$-Sensitivity and Stabilization -/

section BetaSensitivity

/-- Revealed-preference monotonicity of discounted unvaccinated children with respect to the
unvaccinated-children penalty $\beta$: for any feasibility predicate `Feas`, if `sched₁` minimizes
`totalObjective` at penalty `β₁` and `sched₂` minimizes `totalObjective` at penalty `β₂ > β₁`,
then `discountedUnvax params sched₂ ≤ discountedUnvax params sched₁`. -/
theorem discountedUnvax_antitone_of_optimal {V A P : Type*} [Fintype V] [DecidableEq V]
    [Fintype A] [Fintype P] (net : SupplyNetwork V A P) (params : TenderParameters V A P)
    (Feas : TenderSchedule V A P → Prop) {β₁ β₂ : ℝ} (hβ : β₁ < β₂)
    {sched₁ sched₂ : TenderSchedule V A P}
    (hf₁ : Feas sched₁) (hf₂ : Feas sched₂)
    (hopt₁ : ∀ s, Feas s →
      totalObjective net (params.withUnvaxPenalty β₁) sched₁ ≤
        totalObjective net (params.withUnvaxPenalty β₁) s)
    (hopt₂ : ∀ s, Feas s →
      totalObjective net (params.withUnvaxPenalty β₂) sched₂ ≤
        totalObjective net (params.withUnvaxPenalty β₂) s) :
    discountedUnvax params sched₂ ≤ discountedUnvax params sched₁ := by
  have h1 := hopt₁ sched₂ hf₂
  have h2 := hopt₂ sched₁ hf₁
  simp only [totalObjective_eq_adjustedObjective_add, adjustedObjective_withUnvaxPenalty,
    discountedUnvax_withUnvaxPenalty, TenderParameters.withUnvaxPenalty_unvaxPenalty] at h1 h2
  have hprod : 0 ≤ (β₂ - β₁) * (discountedUnvax params sched₁ - discountedUnvax params sched₂) := by
    linarith
  have hdiff : 0 ≤ discountedUnvax params sched₁ - discountedUnvax params sched₂ :=
    nonneg_of_mul_nonneg_right hprod (sub_pos.mpr hβ)
  linarith

/-- Revealed-preference monotonicity of adjusted operational/procurement cost with respect to
nonnegative penalties `0 ≤ β₁ < β₂`: strictly increasing $\beta$ weakly increases
`adjustedObjective` on optimal schedules. -/
theorem adjustedObjective_mono_of_optimal {V A P : Type*} [Fintype V] [DecidableEq V]
    [Fintype A] [Fintype P] (net : SupplyNetwork V A P) (params : TenderParameters V A P)
    (Feas : TenderSchedule V A P → Prop) {β₁ β₂ : ℝ} (hβ₀ : 0 ≤ β₁) (hβ : β₁ < β₂)
    {sched₁ sched₂ : TenderSchedule V A P}
    (hf₁ : Feas sched₁) (hf₂ : Feas sched₂)
    (hopt₁ : ∀ s, Feas s →
      totalObjective net (params.withUnvaxPenalty β₁) sched₁ ≤
        totalObjective net (params.withUnvaxPenalty β₁) s)
    (hopt₂ : ∀ s, Feas s →
      totalObjective net (params.withUnvaxPenalty β₂) sched₂ ≤
        totalObjective net (params.withUnvaxPenalty β₂) s) :
    adjustedObjective net params sched₁ ≤ adjustedObjective net params sched₂ := by
  have hu := discountedUnvax_antitone_of_optimal net params Feas hβ hf₁ hf₂ hopt₁ hopt₂
  have h1 := hopt₁ sched₂ hf₂
  simp only [totalObjective_eq_adjustedObjective_add, adjustedObjective_withUnvaxPenalty,
    discountedUnvax_withUnvaxPenalty, TenderParameters.withUnvaxPenalty_unvaxPenalty] at h1
  have hmul : β₁ * discountedUnvax params sched₂ ≤ β₁ * discountedUnvax params sched₁ :=
    mul_le_mul_of_nonneg_left hu hβ₀
  linarith

/-- Monotonicity of the optimal total objective value with respect to the unvaccinated-children
penalty $\beta$ whenever optimal schedules have nonnegative `discountedUnvax`. -/
theorem totalObjective_mono_of_optimal {V A P : Type*} [Fintype V] [DecidableEq V]
    [Fintype A] [Fintype P] (net : SupplyNetwork V A P) (params : TenderParameters V A P)
    (Feas : TenderSchedule V A P → Prop) {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂)
    {sched₁ sched₂ : TenderSchedule V A P} (hf₂ : Feas sched₂)
    (hu₂ : 0 ≤ discountedUnvax params sched₂)
    (hopt₁ : ∀ s, Feas s →
      totalObjective net (params.withUnvaxPenalty β₁) sched₁ ≤
        totalObjective net (params.withUnvaxPenalty β₁) s) :
    totalObjective net (params.withUnvaxPenalty β₁) sched₁ ≤
      totalObjective net (params.withUnvaxPenalty β₂) sched₂ := by
  have h1 := hopt₁ sched₂ hf₂
  simp only [totalObjective_eq_adjustedObjective_add, adjustedObjective_withUnvaxPenalty,
    discountedUnvax_withUnvaxPenalty, TenderParameters.withUnvaxPenalty_unvaxPenalty] at h1 ⊢
  have hmul : β₁ * discountedUnvax params sched₂ ≤ β₂ * discountedUnvax params sched₂ :=
    mul_le_mul_of_nonneg_right hβ hu₂
  linarith

/-- Specialization of `discountedUnvax_antitone_of_optimal` to `IsRepairedMINLPOptimal`. -/
theorem discountedUnvax_antitone_of_isRepairedMINLPOptimal {V A P : Type*} [Fintype V]
    [DecidableEq V] [Fintype A] [Fintype P] [DecidableEq A]
    (net : SupplyNetwork V A P) (params : TenderParameters V A P)
    {β₁ β₂ : ℝ} (hβ : β₁ < β₂) {sched₁ sched₂ : TenderSchedule V A P}
    (hopt₁ : IsRepairedMINLPOptimal net (params.withUnvaxPenalty β₁) sched₁)
    (hopt₂ : IsRepairedMINLPOptimal net (params.withUnvaxPenalty β₂) sched₂) :
    discountedUnvax params sched₂ ≤ discountedUnvax params sched₁ := by
  rw [isRepairedMINLPOptimal_def] at hopt₁ hopt₂
  exact discountedUnvax_antitone_of_optimal net params (IsRepairedMINLPFeasible net params)
    hβ hopt₁.1 hopt₂.1 hopt₁.2 hopt₂.2

/-- Exact stabilization threshold for unvaccinated children: if `sched₀` minimizes
`adjustedObjective` among zero-unvaccinated feasible schedules
(`discountedUnvax params sched₀ = 0`), every feasible schedule with positive discounted unvaccinated
children satisfies `uMin ≤ discountedUnvax params s` (`0 < uMin`), and
`adjMin ≤ adjustedObjective net params s` across all feasible schedules, then for every penalty
`β > (adjustedObjective net params sched₀ - adjMin) / uMin`, every optimal schedule `sched` at
penalty `β` achieves `discountedUnvax params sched = 0` and
`adjustedObjective net params sched = adjustedObjective net params sched₀`. -/
theorem discountedUnvax_eq_zero_of_penalty_gt {V A P : Type*} [Fintype V] [DecidableEq V]
    [Fintype A] [Fintype P] (net : SupplyNetwork V A P) (params : TenderParameters V A P)
    (Feas : TenderSchedule V A P → Prop)
    {sched₀ : TenderSchedule V A P} (hf₀ : Feas sched₀) (hu₀ : discountedUnvax params sched₀ = 0)
    (hadj₀ : ∀ s, Feas s → discountedUnvax params s = 0 →
      adjustedObjective net params sched₀ ≤ adjustedObjective net params s)
    {adjMin uMin : ℝ} (huMin : 0 < uMin)
    (hadj_lb : ∀ s, Feas s → adjMin ≤ adjustedObjective net params s)
    (hu_gap : ∀ s, Feas s → discountedUnvax params s = 0 ∨ uMin ≤ discountedUnvax params s)
    {β : ℝ} (hβ : (adjustedObjective net params sched₀ - adjMin) / uMin < β)
    {sched : TenderSchedule V A P} (hf : Feas sched)
    (hopt : ∀ s, Feas s →
      totalObjective net (params.withUnvaxPenalty β) sched ≤
        totalObjective net (params.withUnvaxPenalty β) s) :
    discountedUnvax params sched = 0 ∧
      adjustedObjective net params sched = adjustedObjective net params sched₀ := by
  have hle := hopt sched₀ hf₀
  simp only [totalObjective_eq_adjustedObjective_add, adjustedObjective_withUnvaxPenalty,
    discountedUnvax_withUnvaxPenalty, TenderParameters.withUnvaxPenalty_unvaxPenalty,
    hu₀, mul_zero, add_zero] at hle
  rcases hu_gap sched hf with hu | hu
  · rw [hu, mul_zero, add_zero] at hle
    exact ⟨hu, le_antisymm hle (hadj₀ sched hf hu)⟩
  · have h1 : adjustedObjective net params sched₀ - adjMin < β * uMin :=
      (div_lt_iff₀ huMin).mp hβ
    have h2 : β * uMin ≤ β * discountedUnvax params sched := by
      have hβ_pos : 0 < β := by
        have hnn : 0 ≤ (adjustedObjective net params sched₀ - adjMin) / uMin :=
          div_nonneg (sub_nonneg.mpr (hadj_lb sched₀ hf₀)) huMin.le
        linarith
      exact mul_le_mul_of_nonneg_left hu hβ_pos.le
    have h3 := hadj_lb sched hf
    linarith

/-- Whenever `discountedUnvax params sched = 0` under positive discount factor and nonnegative
unvaccinated counts, every antigen has zero unvaccinated children in every period of the horizon. -/
theorem unvaccinated_eq_zero_of_discountedUnvax_eq_zero {V A P : Type*} [Fintype A]
    {params : TenderParameters V A P} {sched : TenderSchedule V A P}
    (hdisc : 0 < params.discountFactor)
    (hnn : ∀ a : A, ∀ t ∈ horizonSet params.horizon, 0 ≤ sched.unvaccinated a t)
    (hu : discountedUnvax params sched = 0)
    {a : A} {t : ℕ} (ht : t ∈ horizonSet params.horizon) :
    sched.unvaccinated a t = 0 := by
  rw [discountedUnvax_def] at hu
  have hterm0 : params.discountFactor ^ t * periodUnvaxCount sched t = 0 := by
    refine (Finset.sum_eq_zero_iff_of_nonneg fun t' ht' ↦ ?_).mp hu t ht
    exact mul_nonneg (pow_nonneg hdisc.le _)
      (Finset.sum_nonneg fun a' _ ↦ hnn a' t' ht')
  rcases mul_eq_zero.mp hterm0 with hpow | hcnt
  · exact False.elim ((pow_pos hdisc t).ne' hpow)
  · rw [periodUnvaxCount_def] at hcnt
    exact (Finset.sum_eq_zero_iff_of_nonneg fun a' _ ↦ hnn a' t ht).mp hcnt a (Finset.mem_univ a)

end BetaSensitivity

/-! ### 12-Antigen, 6-Vaccine Pediatric Supply Network and 30-Year Schedules -/

section PediatricCaseStudy

/-- Twelve pediatric target antigens from the WHO-prequalified portfolio and 30-year schedules. -/
inductive PediatricAntigen
  | Diphtheria | Tetanus | Pertussis | Hib | Polio | HepatitisB
  | Measles | Mumps | Rubella | Rotavirus | HPV | PCV
  deriving DecidableEq, Repr

instance : Fintype PediatricAntigen :=
  Fintype.ofList [.Diphtheria, .Tetanus, .Pertussis, .Hib, .Polio, .HepatitisB,
    .Measles, .Mumps, .Rubella, .Rotavirus, .HPV, .PCV] fun x ↦ by cases x <;> decide

/-- Six WHO-prequalified pediatric vaccines (combination `MMR`, `Penta`, `Hexa` and monovalent
`Rota`, `HPVVax`, `PCVVax`). -/
inductive PediatricVaccine
  | MMR | Penta | Hexa | Rota | HPVVax | PCVVax
  deriving DecidableEq, Repr

instance : Fintype PediatricVaccine :=
  Fintype.ofList [.MMR, .Penta, .Hexa, .Rota, .HPVVax, .PCVVax] fun x ↦ by cases x <;> decide

/-- Antigen composition of each of the six WHO-prequalified pediatric vaccines. -/
def pediatricVaccineAntigens : PediatricVaccine → Finset PediatricAntigen
  | .MMR => {.Measles, .Mumps, .Rubella}
  | .Penta => {.Diphtheria, .Tetanus, .Pertussis, .Hib, .HepatitisB}
  | .Hexa => {.Diphtheria, .Tetanus, .Pertussis, .Hib, .Polio, .HepatitisB}
  | .Rota => {.Rotavirus}
  | .HPVVax => {.HPV}
  | .PCVVax => {.PCV}

/-- Multi-product producer portfolio across three manufacturers sharing capacity between
combination and monovalent vaccines. -/
def pediatricProducerVaccines : Fin 3 → Finset PediatricVaccine
  | ⟨0, _⟩ => {.MMR, .Rota}
  | ⟨1, _⟩ => {.Hexa, .PCVVax}
  | ⟨2, _⟩ => {.Penta, .HPVVax}

/-- Multi-antigen, multi-vaccine, multi-producer pediatric vaccine supply network. -/
def pediatricSupplyNetwork : SupplyNetwork PediatricVaccine PediatricAntigen (Fin 3) where
  vaccineAntigens := pediatricVaccineAntigens
  producerVaccines := pediatricProducerVaccines

theorem card_pediatricAntigen : Fintype.card PediatricAntigen = 12 := by decide

theorem card_pediatricVaccine : Fintype.card PediatricVaccine = 6 := by decide

/-- `MMR`, `Penta`, and `Hexa` are combination vaccines targeting 3, 5, and 6 antigens. -/
theorem pediatricSupplyNetwork_combinationVaccines :
    pediatricSupplyNetwork.IsCombinationVaccine .MMR ∧
      pediatricSupplyNetwork.IsCombinationVaccine .Penta ∧
      pediatricSupplyNetwork.IsCombinationVaccine .Hexa ∧
      (pediatricSupplyNetwork.vaccineAntigens .MMR).card = 3 ∧
      (pediatricSupplyNetwork.vaccineAntigens .Penta).card = 5 ∧
      (pediatricSupplyNetwork.vaccineAntigens .Hexa).card = 6 := by
  rw [SupplyNetwork.isCombinationVaccine_iff, SupplyNetwork.isCombinationVaccine_iff,
    SupplyNetwork.isCombinationVaccine_iff, pediatricSupplyNetwork]
  decide

/-- `Rota`, `HPVVax`, and `PCVVax` are monovalent vaccines targeting 1 antigen each. -/
theorem pediatricSupplyNetwork_monovalentVaccines :
    pediatricSupplyNetwork.IsMonovalent .Rota ∧
      pediatricSupplyNetwork.IsMonovalent .HPVVax ∧
      pediatricSupplyNetwork.IsMonovalent .PCVVax := by
  rw [SupplyNetwork.isMonovalent_iff, SupplyNetwork.isMonovalent_iff,
    SupplyNetwork.isMonovalent_iff, pediatricSupplyNetwork]
  decide

/-- `pediatricSupplyNetwork` covers all 12 target pediatric antigens. -/
theorem pediatricSupplyNetwork_hasFullCoverage :
    pediatricSupplyNetwork.HasFullCoverage := by
  rw [SupplyNetwork.hasFullCoverage_def]
  intro a
  cases a <;> decide

/-- Admissible 30-year parameter instance on `pediatricSupplyNetwork` with discount factor
$\delta = 9/10$ and unvaccinated penalty $\beta = 6$. -/
noncomputable def pediatricParams30 :
    TenderParameters PediatricVaccine PediatricAntigen (Fin 3) where
  horizon := 30
  roi := fun _ _ ↦ (1 : ℝ) / 5
  demand := fun _ _ ↦ 10
  prodSetupCost := fun _ _ _ ↦ 1
  baseCapacity := fun _ _ ↦ 100
  holdingRate := fun _ ↦ (1 : ℝ) / 20
  tenderSetupCost := fun _ ↦ 5
  reservationPrice := fun _ _ _ ↦ 2
  capExtCost := fun _ ↦ 10
  avgPrice := fun _ _ ↦ 2
  capExtRate := (1 : ℝ) / 2
  initUnvax := fun _ ↦ 10
  initInventory := fun v ↦ if v = .Penta then 0 else 10
  unvaxPenalty := 6
  discountFactor := (9 : ℝ) / 10

/-- `pediatricParams30` satisfies `IsAdmissibleParameters`. -/
theorem isAdmissibleParameters_pediatricParams30 :
    IsAdmissibleParameters pediatricParams30 := by
  rw [isAdmissibleParameters_def, pediatricParams30]
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num⟩ <;>
    intros <;> dsimp only <;> (try split_ifs) <;> norm_num

/-- Parametric 30-year pediatric schedule driven by a tender window relation `Win t τ`, procuring
`MMR`, `Hexa`, `Rota`, `HPVVax`, and `PCVVax` to satisfy all 12 antigen demands with zero
unvaccinated shortages across periods `1..30`. -/
noncomputable def mkPediatricSchedule30 (Win : ℕ → ℕ → Prop) [∀ t τ, Decidable (Win t τ)] :
    TenderSchedule PediatricVaccine PediatricAntigen (Fin 3) where
  tender := fun _ t τ ↦ if Win t τ then 1 else 0
  commitment := fun v p t τ ↦
    if Win t τ then
      if v ∈ pediatricProducerVaccines p ∧ v ≠ .Penta then ((τ - t + 1 : ℕ) : ℝ) * 10 else 0
    else 0
  delivery := fun v p _ ↦ if v ∈ pediatricProducerVaccines p ∧ v ≠ .Penta then 10 else 0
  produces := fun _ _ ↦ 1
  hasCommitment := fun _ t τ ↦ if Win t τ then 1 else 0
  extendsCap := fun _ _ ↦ 0
  inventory := fun v t ↦ if v = .Penta then 0 else if t = 0 then 10 else 0
  vaccinated := fun v t ↦ if v = .Penta then 0 else if t = 1 then 20 else 10
  unvaccinated := fun _ t ↦ if t = 0 then 10 else 0

private lemma pediatricSupplyNetwork_sum_delivery_vaccine (v : PediatricVaccine) :
    ∑ p ∈ pediatricSupplyNetwork.vaccineProducers v,
      (if v ∈ pediatricProducerVaccines p ∧ v ≠ .Penta then (10 : ℝ) else 0) =
    if v = .Penta then 0 else 10 := by
  have hnat : ((∑ p ∈ pediatricSupplyNetwork.vaccineProducers v,
      if v ∈ pediatricProducerVaccines p ∧ v ≠ .Penta then 10 else 0 : ℕ) : ℝ) =
      ((if v = .Penta then 0 else 10 : ℕ) : ℝ) :=
    congrArg Nat.cast (by cases v <;> decide)
  simpa only [Nat.cast_sum, apply_ite Nat.cast, Nat.cast_zero, Nat.cast_ofNat] using hnat

private lemma pediatricSupplyNetwork_sum_vaccinated_antigen (a : PediatricAntigen) (t : ℕ) :
    ∑ v ∈ pediatricSupplyNetwork.antigenVaccines a,
      (if v = .Penta then (0 : ℝ) else if t = 1 then 20 else 10) =
    if t = 1 then 20 else 10 := by
  have hunit : ∑ v ∈ pediatricSupplyNetwork.antigenVaccines a,
      (if v = .Penta then (0 : ℝ) else 1) = 1 := by
    have hnat : ((∑ v ∈ pediatricSupplyNetwork.antigenVaccines a,
        if v = .Penta then 0 else 1 : ℕ) : ℝ) = ((1 : ℕ) : ℝ) :=
      congrArg Nat.cast (by cases a <;> decide)
    simpa only [Nat.cast_sum, apply_ite Nat.cast, Nat.cast_zero, Nat.cast_one] using hnat
  have hterm : ∀ v ∈ pediatricSupplyNetwork.antigenVaccines a,
      (if v = .Penta then (0 : ℝ) else if t = 1 then 20 else 10) =
        (if v = .Penta then (0 : ℝ) else 1) * (if t = 1 then 20 else 10) := fun v _ ↦ by
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hunit, one_mul]

private lemma pediatricSupplyNetwork_producer_delivery_le (p : Fin 3) :
    ∑ v ∈ pediatricSupplyNetwork.producerVaccines p,
      (if v ∈ pediatricProducerVaccines p ∧ v ≠ .Penta then (10 : ℝ) else 0) ≤ 20 := by
  fin_cases p <;> simp [pediatricSupplyNetwork, pediatricProducerVaccines] <;> norm_num

private lemma pediatricSupplyNetwork_producer_roi (p : Fin 3) :
    ∑ _v ∈ pediatricSupplyNetwork.producerVaccines p, ((1 + (1 : ℝ) / 5) * 1 * 1) ≤
      ∑ v ∈ pediatricSupplyNetwork.producerVaccines p,
        2 * (if v ∈ pediatricProducerVaccines p ∧ v ≠ .Penta then (10 : ℝ) else 0) := by
  fin_cases p <;> simp [pediatricSupplyNetwork, pediatricProducerVaccines] <;> norm_num

private lemma pediatricSupplyNetwork_producerAntigens_nonempty (p : Fin 3) :
    (pediatricSupplyNetwork.producerAntigens p).Nonempty := by
  fin_cases p <;> decide

private lemma pediatricSupplyNetwork_antigenProducers_nonempty (a : PediatricAntigen) :
    (pediatricSupplyNetwork.antigenProducers a).Nonempty :=
  pediatricSupplyNetwork_hasFullCoverage a

private lemma isBinary_ite_pediatric {P : Prop} [Decidable P] :
    Optimization.IsBinary (if P then (1 : ℝ) else 0) := by
  split_ifs <;> [exact Optimization.isBinary_one; exact Optimization.isBinary_zero]

private lemma pediatric30_initialState_inventory (v : PediatricVaccine) :
    (if v = PediatricVaccine.Penta then (0 : ℝ) else if (0 : ℕ) = 0 then 10 else 0) =
      if v = PediatricVaccine.Penta then 0 else 10 := by
  cases v <;> simp

private lemma pediatric30_inventory_balance (v : PediatricVaccine) {t : ℕ}
    (ht : t ∈ horizonSet 30) :
    (if v = PediatricVaccine.Penta then (0 : ℝ) else if t - 1 = 0 then 10 else 0) +
        ∑ p ∈ pediatricSupplyNetwork.vaccineProducers v,
          (if v ∈ pediatricProducerVaccines p ∧ v ≠ PediatricVaccine.Penta then
            (10 : ℝ) else 0) =
      (if v = PediatricVaccine.Penta then (0 : ℝ) else if t = 1 then 20 else 10) +
        (if v = PediatricVaccine.Penta then (0 : ℝ) else if t = 0 then 10 else 0) := by
  have ht_mem := mem_horizonSet_iff.mp ht
  rw [pediatricSupplyNetwork_sum_delivery_vaccine v]
  have ht0 : t ≠ 0 := by omega
  by_cases hv : v = .Penta
  · subst hv; simp
  · by_cases ht1 : t = 1
    · subst ht1; simp [hv]; norm_num
    · have ht1_sub : t - 1 ≠ 0 := by omega
      simp [hv, ht1, ht0, ht1_sub]

private lemma pediatric30_unvax_balance (a : PediatricAntigen) {t : ℕ} (ht : t ∈ horizonSet 30) :
    10 - ∑ v ∈ pediatricSupplyNetwork.antigenVaccines a,
        (if v = PediatricVaccine.Penta then (0 : ℝ) else if t = 1 then 20 else 10) +
      (if t - 1 = 0 then (10 : ℝ) else 0) ≤ if t = 0 then 10 else 0 := by
  have ht_mem := mem_horizonSet_iff.mp ht
  rw [pediatricSupplyNetwork_sum_vaccinated_antigen a t]
  have ht0 : t ≠ 0 := by omega
  by_cases ht1 : t = 1
  · subst ht1; simp; norm_num
  · have ht1_sub : t - 1 ≠ 0 := by omega
    simp [ht1, ht0, ht1_sub]

private lemma card_Icc_real {a b : ℕ} (hab : a ≤ b) :
    ((Finset.Icc a b).card : ℝ) = ((b - a + 1 : ℕ) : ℝ) := by
  rw [Nat.card_Icc]
  exact_mod_cast (by omega : b + 1 - a = b - a + 1)

/-- General repaired-MINLP feasibility theorem for `mkPediatricSchedule30 Win`: any tender window
family `Win` with durations in `1..5`, at most one tender starting per period, and active coverage
of periods `1..30` yields a repaired-MINLP-feasible 30-year schedule. -/
theorem mkPediatricSchedule30_repairedFeasible (Win : ℕ → ℕ → Prop) [∀ t τ, Decidable (Win t τ)]
    (hspan : ∀ t τ, Win t τ → t ≤ τ ∧ τ - t + 1 ≤ 5)
    (huniq : ∀ t τ τ', Win t τ → Win t τ' → τ = τ')
    (hcov : ∀ l ∈ horizonSet 30, ∃ t ∈ Finset.Icc (max 1 (l - 4)) l,
      ∃ τ ∈ (tenderEndSet 30 t).filter (fun τ ↦ l ≤ τ), Win t τ) :
    IsRepairedMINLPFeasible pediatricSupplyNetwork pediatricParams30
      (mkPediatricSchedule30 Win) := by
  rw [isRepairedMINLPFeasible_def, meetsInitialState_def, meetsTenderSupply_def,
    meetsNoSameStartOverlap_def, meetsActiveHorizonCoverage_def, meetsPortfolioLinking_def,
    meetsCommitmentCapacity_def, meetsBilinearDeliveryBound_def, meetsPeriodCapacity_def,
    meetsInventoryBalance_def, meetsUnvaxBalance_def, meetsProducerROI_def,
    meetsNonnegativity_def, meetsBinaryIntegrality_def]
  have hcap100 : ∀ (p : Fin 3) (l : ℕ),
      100 ≤ effectiveCapacity pediatricParams30 (mkPediatricSchedule30 Win) p l :=
    fun p l ↦ (baseCapacity_le_effectiveCapacity _ _ p l isAdmissibleParameters_pediatricParams30
      fun _ _ ↦ by rw [mkPediatricSchedule30]).trans' (by rw [pediatricParams30])
  rw [pediatricParams30, mkPediatricSchedule30]
  dsimp only
  refine ⟨⟨pediatric30_initialState_inventory, fun _ ↦ rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun v _ ht ↦ pediatric30_inventory_balance v ht, fun a _ ht ↦ pediatric30_unvax_balance a ht,
    fun p _ _ ↦ pediatricSupplyNetwork_producer_roi p, ?_, ?_⟩
  · intro a t _ τ _
    split_ifs with h
    · obtain ⟨hle, hle5⟩ := hspan t τ h
      have hdur_le : ((τ - t + 1 : ℕ) : ℝ) ≤ 5 := by exact_mod_cast hle5
      have hinner : ∀ p ∈ pediatricSupplyNetwork.antigenProducers a,
          ∑ _l ∈ Finset.Icc t τ, (1 : ℝ) = ((Finset.Icc t τ).card : ℝ) := fun p _ ↦ by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hpos : (1 : ℝ) ≤ ((pediatricSupplyNetwork.antigenProducers a).card : ℝ) := by
        exact_mod_cast (pediatricSupplyNetwork_antigenProducers_nonempty a).card_pos
      rw [card_Icc_real hle]
      nlinarith
    · rw [mul_zero]
      exact Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun l _ ↦ zero_le_one
  · intro a t _ τ _ τ' _ hne
    split_ifs with h1 h2
    · exact False.elim (hne (huniq t τ τ' h1 h2))
    · norm_num
    · norm_num
    · norm_num
  · intro a l hl
    obtain ⟨t₀, ht₀_win, τ₀, hτ₀_end, hwin⟩ := hcov l hl
    have hnonneg : ∀ t ∈ Finset.Icc (max 1 (l - 4)) l,
        ∀ τ ∈ (tenderEndSet 30 t).filter (fun τ ↦ l ≤ τ),
          0 ≤ (if Win t τ then (1 : ℝ) else 0) :=
      fun t _ τ _ ↦ by split_ifs <;> norm_num
    have hle1 := Finset.single_le_sum (hnonneg t₀ ht₀_win) hτ₀_end
    have hle2 := Finset.single_le_sum (fun t ht ↦ Finset.sum_nonneg (hnonneg t ht)) ht₀_win
    have hval : (1 : ℝ) = if Win t₀ τ₀ then 1 else 0 := by simp [hwin]
    linarith
  · intro p t _ τ _
    simp only [Finset.sum_const, nsmul_eq_mul]
    have hpos : (1 : ℝ) ≤ ((pediatricSupplyNetwork.producerAntigens p).card : ℝ) := by
      exact_mod_cast (pediatricSupplyNetwork_producerAntigens_nonempty p).card_pos
    split_ifs
    · exact ⟨by simpa using hpos, le_rfl⟩
    · simp
  · intro p t _ τ _
    split_ifs with h
    · obtain ⟨hle, _⟩ := hspan t τ h
      rw [one_mul]
      have hcomm : ∑ v ∈ pediatricSupplyNetwork.producerVaccines p,
            (if v ∈ pediatricProducerVaccines p ∧ v ≠ .Penta then
              ((τ - t + 1 : ℕ) : ℝ) * 10 else 0) =
          ((τ - t + 1 : ℕ) : ℝ) * ∑ v ∈ pediatricSupplyNetwork.producerVaccines p,
            (if v ∈ pediatricProducerVaccines p ∧ v ≠ .Penta then (10 : ℝ) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        split_ifs <;> ring
      have hdeliv_le := pediatricSupplyNetwork_producer_delivery_le p
      have hcap_sum : ((τ - t + 1 : ℕ) : ℝ) * 100 ≤ ∑ l ∈ Finset.Icc t τ,
          effectiveCapacity pediatricParams30 (mkPediatricSchedule30 Win) p l := by
        have hle_sum : ∑ _l ∈ Finset.Icc t τ, (100 : ℝ) ≤
            ∑ l ∈ Finset.Icc t τ,
              effectiveCapacity pediatricParams30 (mkPediatricSchedule30 Win) p l :=
          Finset.sum_le_sum fun l _ ↦ hcap100 p l
        rw [Finset.sum_const, nsmul_eq_mul, card_Icc_real hle] at hle_sum
        exact hle_sum
      rw [pediatricParams30, mkPediatricSchedule30] at hcap_sum
      have hdur_nn : (0 : ℝ) ≤ ((τ - t + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    · rw [Finset.sum_const_zero, zero_mul]
  · intro v p _ t _ τ _
    split_ifs with h1 _
    · rw [one_mul, Finset.sum_const, nsmul_eq_mul, card_Icc_real (hspan t τ h1).1]
    · simp
    · simp
    · simp
  · intro p t _
    rw [one_mul]
    have hle := pediatricSupplyNetwork_producer_delivery_le p
    have hc := hcap100 p t
    rw [pediatricParams30, mkPediatricSchedule30] at hc
    linarith
  · refine ⟨fun v p _ t _ ↦ ⟨fun τ _ ↦ ?_, ?_⟩, fun v t _ ↦ ⟨?_, ?_⟩, fun _ t _ ↦ ?_⟩ <;>
      split_ifs <;> positivity
  · exact ⟨fun _ _ _ _ _ ↦ isBinary_ite_pediatric, fun _ _ _ _ _ ↦ isBinary_ite_pediatric,
      fun _ _ _ ↦ ⟨Optimization.isBinary_one, Optimization.isBinary_zero⟩⟩

/-- Synchronized 5-year tender window predicate `[1, 5], [6, 10], ..., [26, 30]`. -/
def syncWindowCond (t τ : ℕ) : Prop := (t - 1) % 5 = 0 ∧ τ = t + 4

instance (t τ : ℕ) : Decidable (syncWindowCond t τ) :=
  inferInstanceAs (Decidable ((t - 1) % 5 = 0 ∧ τ = t + 4))

/-- Synchronized 30-year combination-vaccine tender schedule using six 5-year tenders
`[1, 5], [6, 10], [11, 15], [16, 20], [21, 25], [26, 30]` across all 12 antigens and procuring
`MMR`, `Hexa`, `Rota`, `HPVVax`, and `PCVVax` to drive unvaccinated shortages to zero. -/
noncomputable def pediatricCombinationSchedule30 :
    TenderSchedule PediatricVaccine PediatricAntigen (Fin 3) :=
  mkPediatricSchedule30 syncWindowCond

/-- `pediatricCombinationSchedule30` satisfies all constraints of the repaired MINLP formulation
over the 30-year planning horizon. -/
theorem pediatricCombinationSchedule30_repairedFeasible :
    IsRepairedMINLPFeasible pediatricSupplyNetwork pediatricParams30
      pediatricCombinationSchedule30 := by
  refine mkPediatricSchedule30_repairedFeasible syncWindowCond
    (fun t τ ⟨_, hτ⟩ ↦ ⟨by omega, by omega⟩) (fun _ _ _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ h1.trans h2.symm)
    fun l hl ↦ ?_
  have hl_mem := mem_horizonSet_iff.mp hl
  set t₀ : ℕ := ((l - 1) / 5) * 5 + 1
  exact ⟨t₀, Finset.mem_Icc.mpr ⟨max_le (by omega) (by omega), by omega⟩, t₀ + 4,
    Finset.mem_filter.mpr ⟨mem_tenderEndSet_iff_le.mpr ⟨by omega, le_rfl, by omega⟩, by omega⟩,
    ⟨by omega, rfl⟩⟩

/-- `pediatricCombinationSchedule30` also satisfies the manuscript's original MINLP
feasibility predicate. -/
theorem pediatricCombinationSchedule30_feasible :
    IsMINLPFeasible pediatricSupplyNetwork pediatricParams30
      pediatricCombinationSchedule30 :=
  pediatricCombinationSchedule30_repairedFeasible.toMINLPFeasible

/-- `pediatricCombinationSchedule30.toMILP` is feasible for the McCormick-linearized repaired
MILP under `canonicalMcCormickBounds`. -/
theorem pediatricCombinationSchedule30_milpFeasible :
    Papers.arxiv_2403_07755.IsRepairedMILPFeasible pediatricSupplyNetwork pediatricParams30
      (canonicalMcCormickBounds pediatricParams30) pediatricCombinationSchedule30.toMILP :=
  pediatricCombinationSchedule30_repairedFeasible.toMILP
    (fun _ _ _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl)
    (fun _ _ hp _ ht _ hτ ↦
      ⟨pediatricCombinationSchedule30_repairedFeasible.cumDelivery_nonneg hp ht hτ,
        pediatricCombinationSchedule30_repairedFeasible.cumDelivery_le_canonicalUpper
          isAdmissibleParameters_pediatricParams30 hp ht hτ⟩)

/-- `pediatricCombinationSchedule30` eliminates unvaccinated shortages across all 12 antigens in
every period `t ∈ horizonSet 30`. -/
theorem pediatricCombinationSchedule30_unvaccinated_eq_zero (a : PediatricAntigen)
    {t : ℕ} (ht : t ∈ horizonSet pediatricParams30.horizon) :
    pediatricCombinationSchedule30.unvaccinated a t = 0 := by
  have ht_mem := mem_horizonSet_iff.mp ht
  rw [pediatricParams30] at ht_mem
  rw [pediatricCombinationSchedule30, mkPediatricSchedule30]
  dsimp only
  have ht0 : t ≠ 0 := by omega
  simp [ht0]

/-- `pediatricCombinationSchedule30` achieves zero discounted unvaccinated children
(`discountedUnvax pediatricParams30 pediatricCombinationSchedule30 = 0`). -/
theorem pediatricCombinationSchedule30_discountedUnvax_eq_zero :
    discountedUnvax pediatricParams30 pediatricCombinationSchedule30 = 0 := by
  rw [discountedUnvax_def]
  refine Finset.sum_eq_zero fun t ht ↦ ?_
  rw [periodUnvaxCount_def]
  have hsum0 : ∑ a : PediatricAntigen, pediatricCombinationSchedule30.unvaccinated a t = 0 :=
    Finset.sum_eq_zero fun a _ ↦ pediatricCombinationSchedule30_unvaccinated_eq_zero a ht
  rw [hsum0, mul_zero]

/-- Phase-offset tender window predicate `[1, 1], [2, 6], [7, 11], [12, 16], [17, 21], [22, 26],
[26, 30]`. -/
def offsetWindowCond (t τ : ℕ) : Prop :=
  (t = 1 ∧ τ = 1) ∨ (t = 2 ∧ τ = 6) ∨ (t = 7 ∧ τ = 11) ∨
    (t = 12 ∧ τ = 16) ∨ (t = 17 ∧ τ = 21) ∨ (t = 22 ∧ τ = 26) ∨ (t = 26 ∧ τ = 30)

instance (t τ : ℕ) : Decidable (offsetWindowCond t τ) :=
  inferInstanceAs (Decidable ((t = 1 ∧ τ = 1) ∨ (t = 2 ∧ τ = 6) ∨ (t = 7 ∧ τ = 11) ∨
    (t = 12 ∧ τ = 16) ∨ (t = 17 ∧ τ = 21) ∨ (t = 22 ∧ τ = 26) ∨ (t = 26 ∧ τ = 30)))

/-- Offset 30-year tender schedule initiating a 1-year tender `[1, 1]` before synchronizing into
5-year tenders `[2, 6], [7, 11], [12, 16], [17, 21], [22, 26], [26, 30]`, modeling boundary
offset schedules compared via cosine similarity. -/
noncomputable def pediatricOffsetSchedule30 :
    TenderSchedule PediatricVaccine PediatricAntigen (Fin 3) :=
  mkPediatricSchedule30 offsetWindowCond

private lemma pediatricOffset_active_window {l : ℕ} (hl : 1 ≤ l ∧ l ≤ 30) :
    ∃ t₀ ∈ Finset.Icc (max 1 (l - 4)) l,
      ∃ τ₀ ∈ (tenderEndSet 30 t₀).filter (fun τ ↦ l ≤ τ), offsetWindowCond t₀ τ₀ := by
  have mk : ∀ t₀ τ₀ : ℕ, max 1 (l - 4) ≤ t₀ → t₀ ≤ l → t₀ ≤ τ₀ → τ₀ ≤ t₀ + 4 → τ₀ ≤ 30 →
      l ≤ τ₀ → offsetWindowCond t₀ τ₀ →
      ∃ t₀ ∈ Finset.Icc (max 1 (l - 4)) l,
        ∃ τ₀ ∈ (tenderEndSet 30 t₀).filter (fun τ ↦ l ≤ τ), offsetWindowCond t₀ τ₀ :=
    fun t₀ τ₀ h1 h2 h3 h4 h5 h6 hc ↦
      ⟨t₀, Finset.mem_Icc.mpr ⟨h1, h2⟩, τ₀,
        Finset.mem_filter.mpr ⟨mem_tenderEndSet_iff_le.mpr ⟨h3, h4, h5⟩, h6⟩, hc⟩
  have mk5 : ∀ t₀ : ℕ, 1 ≤ t₀ → t₀ ≤ l → l ≤ t₀ + 4 → t₀ + 4 ≤ 30 →
      offsetWindowCond t₀ (t₀ + 4) →
      ∃ t₀ ∈ Finset.Icc (max 1 (l - 4)) l,
        ∃ τ₀ ∈ (tenderEndSet 30 t₀).filter (fun τ ↦ l ≤ τ), offsetWindowCond t₀ τ₀ :=
    fun t₀ ht₀ h1 h2 h30 hc ↦ mk t₀ (t₀ + 4) (by omega) h1 (by omega) le_rfl h30 h2 hc
  rcases (by omega : l = 1 ∨ (2 ≤ l ∧ l ≤ 6) ∨ (7 ≤ l ∧ l ≤ 11) ∨ (12 ≤ l ∧ l ≤ 16) ∨
      (17 ≤ l ∧ l ≤ 21) ∨ (22 ≤ l ∧ l ≤ 26) ∨ (27 ≤ l ∧ l ≤ 30)) with
    rfl | h | h | h | h | h | h
  · exact mk 1 1 (by omega) (by omega) le_rfl (by omega) (by omega) le_rfl (Or.inl ⟨rfl, rfl⟩)
  · exact mk5 2 (by omega) h.1 h.2 (by omega) (by simp [offsetWindowCond])
  · exact mk5 7 (by omega) h.1 h.2 (by omega) (by simp [offsetWindowCond])
  · exact mk5 12 (by omega) h.1 h.2 (by omega) (by simp [offsetWindowCond])
  · exact mk5 17 (by omega) h.1 h.2 (by omega) (by simp [offsetWindowCond])
  · exact mk5 22 (by omega) h.1 h.2 (by omega) (by simp [offsetWindowCond])
  · exact mk5 26 (by omega) (by omega) h.2 le_rfl (by simp [offsetWindowCond])

/-- `pediatricOffsetSchedule30` also satisfies `IsRepairedMINLPFeasible` over the 30-year
planning horizon. -/
theorem pediatricOffsetSchedule30_repairedFeasible :
    IsRepairedMINLPFeasible pediatricSupplyNetwork pediatricParams30
      pediatricOffsetSchedule30 := by
  refine mkPediatricSchedule30_repairedFeasible offsetWindowCond ?_ ?_
    fun l hl ↦ pediatricOffset_active_window (mem_horizonSet_iff.mp hl)
  · intro t τ h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · intro t τ τ' h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases h2 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
      ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega

/-- Self-cosine similarity of `pediatricCombinationSchedule30` equals `1`. -/
theorem pediatricCombinationSchedule30_cosineSimilarity_self :
    scheduleCosineSimilarity 30 pediatricCombinationSchedule30
      pediatricCombinationSchedule30 = 1 := by
  refine scheduleCosineSimilarity_self 30 ⟨.Diphtheria, 1,
    mem_horizonSet_iff.mpr ⟨le_rfl, by decide⟩, 5,
    mem_tenderEndSet_iff_le.mpr ⟨by decide, by decide, by decide⟩, ?_⟩
  rw [pediatricCombinationSchedule30, mkPediatricSchedule30]
  simp [syncWindowCond]

private lemma mkPediatricSchedule30_isBinary (Win : ℕ → ℕ → Prop) [∀ t τ, Decidable (Win t τ)]
    (a : PediatricAntigen) (t τ : ℕ) :
    Optimization.IsBinary ((mkPediatricSchedule30 Win).tender a t τ) := by
  rw [mkPediatricSchedule30]
  exact isBinary_ite_pediatric

private lemma binary_sum3_lt (T : ℕ) (f g : PediatricAntigen → ℕ → ℕ → ℝ)
    (hle : ∀ a t τ, f a t τ ≤ g a t τ)
    {a₀ : PediatricAntigen} {t₀ τ₀ : ℕ}
    (ht₀ : t₀ ∈ horizonSet T) (hτ₀ : τ₀ ∈ tenderEndSet T t₀) (hlt : f a₀ t₀ τ₀ < g a₀ t₀ τ₀) :
    (∑ a : PediatricAntigen, ∑ t ∈ horizonSet T, ∑ τ ∈ tenderEndSet T t, f a t τ) <
      ∑ a : PediatricAntigen, ∑ t ∈ horizonSet T, ∑ τ ∈ tenderEndSet T t, g a t τ :=
  Finset.sum_lt_sum (fun a _ ↦ Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun τ _ ↦ hle a t τ)
    ⟨a₀, Finset.mem_univ _, Finset.sum_lt_sum (fun t _ ↦ Finset.sum_le_sum fun τ _ ↦ hle a₀ t τ)
      ⟨t₀, ht₀, Finset.sum_lt_sum (fun τ _ ↦ hle a₀ t₀ τ) ⟨τ₀, hτ₀, hlt⟩⟩⟩

private lemma isBinary_mul_le_sq_left {x y : ℝ}
    (hx : Optimization.IsBinary x) (hy : Optimization.IsBinary y) : x * y ≤ x * x := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num

private lemma isBinary_mul_le_sq_right {x y : ℝ}
    (hx : Optimization.IsBinary x) (hy : Optimization.IsBinary y) : x * y ≤ y * y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num

/-- Cosine similarity between `pediatricCombinationSchedule30` and `pediatricOffsetSchedule30` is
strictly between `0` and `1`: positive overlap on `[26, 30]` yields strictly positive similarity,
while the initial phase shift makes the two schedule vectors non-collinear (`< 1`). -/
theorem pediatricSchedules_cosineSimilarity_bounds :
    0 < scheduleCosineSimilarity 30 pediatricCombinationSchedule30 pediatricOffsetSchedule30 ∧
      scheduleCosineSimilarity 30 pediatricCombinationSchedule30 pediatricOffsetSchedule30 < 1 := by
  set u := pediatricCombinationSchedule30
  set v := pediatricOffsetSchedule30
  have hu_bin : ∀ a t τ, Optimization.IsBinary (u.tender a t τ) :=
    mkPediatricSchedule30_isBinary syncWindowCond
  have hv_bin : ∀ a t τ, Optimization.IsBinary (v.tender a t τ) :=
    mkPediatricSchedule30_isBinary offsetWindowCond
  have hmem : ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ a + 4 → b ≤ 30 →
      a ∈ horizonSet 30 ∧ b ∈ tenderEndSet 30 a :=
    fun _ _ h1 h2 h3 h4 ↦ ⟨mem_horizonSet_iff.mpr ⟨h1, by omega⟩,
      mem_tenderEndSet_iff_le.mpr ⟨h2, h3, h4⟩⟩
  obtain ⟨h26, h30⟩ := hmem 26 30 (by omega) (by omega) (by omega) (by omega)
  obtain ⟨h1, h5⟩ := hmem 1 5 (by omega) (by omega) (by omega) (by omega)
  obtain ⟨_, h1_end⟩ := hmem 1 1 (by omega) (by omega) (by omega) (by omega)
  have hu26 : u.tender .Diphtheria 26 30 = 1 := by
    simp [u, pediatricCombinationSchedule30, mkPediatricSchedule30, syncWindowCond]
  have hv26 : v.tender .Diphtheria 26 30 = 1 := by
    simp [v, pediatricOffsetSchedule30, mkPediatricSchedule30, offsetWindowCond]
  have hu15 : u.tender .Diphtheria 1 5 = 1 := by
    simp [u, pediatricCombinationSchedule30, mkPediatricSchedule30, syncWindowCond]
  have hv15 : v.tender .Diphtheria 1 5 = 0 := by
    simp [v, pediatricOffsetSchedule30, mkPediatricSchedule30, offsetWindowCond]
  have hu11 : u.tender .Diphtheria 1 1 = 0 := by
    simp [u, pediatricCombinationSchedule30, mkPediatricSchedule30, syncWindowCond]
  have hv11 : v.tender .Diphtheria 1 1 = 1 := by
    simp [v, pediatricOffsetSchedule30, mkPediatricSchedule30, offsetWindowCond]
  have hinner_pos : 0 < scheduleTenderInner 30 u v := by
    rw [scheduleTenderInner_def]
    have hz : (0 : ℝ) = ∑ _a : PediatricAntigen, ∑ _t ∈ horizonSet 30,
        ∑ _τ ∈ tenderEndSet 30 _t, (0 : ℝ) := by simp
    rw [hz]
    refine @binary_sum3_lt 30 (fun _ _ _ ↦ 0) (fun a t τ ↦ u.tender a t τ * v.tender a t τ)
      (fun a t τ ↦ mul_nonneg (hu_bin a t τ).nonneg (hv_bin a t τ).nonneg) .Diphtheria 26 30
      h26 h30 (by rw [hu26, hv26, mul_one]; norm_num)
  have hinner_lt_u : scheduleTenderInner 30 u v < scheduleTenderNormSq 30 u := by
    rw [scheduleTenderNormSq_def, scheduleTenderInner_def, scheduleTenderInner_def]
    exact binary_sum3_lt 30 _ _ (fun a t τ ↦ isBinary_mul_le_sq_left (hu_bin a t τ) (hv_bin a t τ))
      h1 h5 (by rw [hu15, hv15]; norm_num)
  have hinner_lt_v : scheduleTenderInner 30 u v < scheduleTenderNormSq 30 v := by
    rw [scheduleTenderNormSq_def, scheduleTenderInner_def, scheduleTenderInner_def]
    exact binary_sum3_lt 30 _ _
      (fun a t τ ↦ isBinary_mul_le_sq_right (hu_bin a t τ) (hv_bin a t τ))
      h1 h1_end (by rw [hu11, hv11]; norm_num)
  have hden_pos : 0 < scheduleTenderNorm 30 u * scheduleTenderNorm 30 v :=
    mul_pos (Real.sqrt_pos.mpr (hinner_pos.trans hinner_lt_u))
      (Real.sqrt_pos.mpr (hinner_pos.trans hinner_lt_v))
  refine ⟨div_pos hinner_pos hden_pos, (div_lt_one hden_pos).mpr ?_⟩
  have hsq_lt : (scheduleTenderInner 30 u v) ^ 2 <
      scheduleTenderNormSq 30 u * scheduleTenderNormSq 30 v := by
    rw [sq]; exact mul_lt_mul'' hinner_lt_u hinner_lt_v hinner_pos.le hinner_pos.le
  rw [← Real.sqrt_sq hinner_pos.le, scheduleTenderNorm_def, scheduleTenderNorm_def,
    ← Real.sqrt_mul (scheduleTenderNormSq_nonneg 30 u)]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt

end PediatricCaseStudy

end Papers.arxiv_2403_07755
