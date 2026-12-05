module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ege C. Kaya, Michael Hibbard, Takashi
   Tanaka, Ufuk Topcu, Abolfazl Hashemi, "Randomized Greedy Methods for Weak Submodular Sensor
   Selection with Robustness Considerations", arXiv:2404.03740 (arXiv:2404.03740v2),
   https://arxiv.org/abs/2404.03740, DOI: https://doi.org/10.1016/j.automatica.2024.111984.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_03740.BisectionSearch

/-!
# Submodular Saturation Algorithm and Multi-Objective Cardinality Guarantees

Formalizes the repaired midpoint-bisection Submodular Saturation Algorithm (`ssaRun`) for
real-valued polymatroid objectives (`> OPT - 1 / n`) and integer-threshold `SSA` (`ssaIntRun`) for
integer-valued polymatroid objectives (`≥ OPT` with exact unscaled factor
`α = 1 + log (max_j ∑_i f^i({j}))`).

## Main declarations

* `Papers.arxiv_2404_03740.ssaStep`, `Papers.arxiv_2404_03740.ssaIter`,
  `Papers.arxiv_2404_03740.ssaRun`, `Papers.arxiv_2404_03740.card_ssaRun_le`,
  `Papers.arxiv_2404_03740.card_ssaRun_le_and_worstCaseObj_gt`
* `Papers.arxiv_2404_03740.ssaIntStep`, `Papers.arxiv_2404_03740.ssaIntIter`,
  `Papers.arxiv_2404_03740.ssaIntRun`,
  `Papers.arxiv_2404_03740.card_ssaIntRun_le_and_worstCaseObj_ge`,
  `Papers.arxiv_2404_03740.card_ssaIntRun_le_and_worstCaseObj_ge_of_pos_sum`

## Source correspondence

Formalizes `\label{alg:ssa}` (`main.tex:732–755`) and `\label{thm:ssa}` (`main.tex:764–770`) of
`main.tex` (`arXiv:2404.03740v2`).

## Formalization Notes

* See `Papers.arxiv_2404_03740.SaturationCounterexamples` and `README.md#formalization-notes` for
  the counterexamples
  motivating midpoint `(hi + lo) / 2`, the `- 1 / n` stopping tolerance for real-valued objectives,
  and integer-threshold bisection for the exact unscaled Krause et al. guarantee.
-/

public section

namespace Papers.arxiv_2404_03740

section RepairedSSA

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Single midpoint bisection step of repaired `SSA`: evaluates unit-cost deterministic Greedy on
`avgTruncSetFn f k` at `k = (st.2.1 + st.1) / 2`, lowers the upper endpoint if
`α * K < S_hat.card`, and advances `(k, st.2.1, S_hat)` otherwise. -/
noncomputable def ssaStep {n : ℕ} (f : Fin n → Finset E → ℝ) (K : ℕ) (α : ℝ)
    (st : ℝ × ℝ × Finset E) : ℝ × ℝ × Finset E :=
  let k := (st.2.1 + st.1) / 2
  let S_hat := drgDetRun (avgTruncSetFn f k) (fun _ ↦ 1) k
  if α * (K : ℝ) < (S_hat.card : ℝ) then
    (st.1, k, st.2.2)
  else
    (k, st.2.1, S_hat)

/-- Definitional formula for `ssaStep`. -/
theorem ssaStep_def {n : ℕ} (f : Fin n → Finset E → ℝ) (K : ℕ) (α : ℝ)
    (st : ℝ × ℝ × Finset E) :
    ssaStep f K α st =
      let k := (st.2.1 + st.1) / 2
      let S_hat := drgDetRun (avgTruncSetFn f k) (fun _ ↦ 1) k
      if α * (K : ℝ) < (S_hat.card : ℝ) then (st.1, k, st.2.2)
      else (k, st.2.1, S_hat) := by rfl

/-- State sequence `(k_m, k_M, S)` of repaired `SSA` initialized at
`(0, worstCaseObj hn f Finset.univ, ∅)`. -/
noncomputable def ssaIter {n : ℕ} (hn : 0 < n) (f : Fin n → Finset E → ℝ) (K : ℕ) (α : ℝ) :
    ℕ → ℝ × ℝ × Finset E
  | 0 => (0, worstCaseObj hn f Finset.univ, ∅)
  | p + 1 => ssaStep f K α (ssaIter hn f K α p)

@[simp, grind =] theorem ssaIter_zero {n : ℕ} (hn : 0 < n) (f : Fin n → Finset E → ℝ) (K : ℕ)
    (α : ℝ) :
    ssaIter hn f K α 0 = (0, worstCaseObj hn f Finset.univ, ∅) := by rfl

@[simp, grind =] theorem ssaIter_succ {n : ℕ} (hn : 0 < n) (f : Fin n → Finset E → ℝ) (K : ℕ)
    (α : ℝ) (p : ℕ) :
    ssaIter hn f K α (p + 1) = ssaStep f K α (ssaIter hn f K α p) := by rfl

/-- Subset returned by repaired `SSA` after `bisectRounds n (worstCaseObj hn f Finset.univ)`
midpoint bisection rounds. -/
noncomputable def ssaRun {n : ℕ} (hn : 0 < n) (f : Fin n → Finset E → ℝ) (K : ℕ) (α : ℝ) :
    Finset E :=
  (ssaIter hn f K α (bisectRounds n (worstCaseObj hn f Finset.univ))).2.2

/-- Definitional formula for `ssaRun`. -/
theorem ssaRun_def {n : ℕ} (hn : 0 < n) (f : Fin n → Finset E → ℝ) (K : ℕ) (α : ℝ) :
    ssaRun hn f K α =
      (ssaIter hn f K α (bisectRounds n (worstCaseObj hn f Finset.univ))).2.2 := by rfl

private lemma ssaIter_pathwise_invariants {n : ℕ} (hn : 0 < n) {f : Fin n → Finset E → ℝ}
    (hf0 : ∀ i, f i ∅ = 0) (hf_mono : ∀ i, Monotone (f i)) (K : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    let M₀ := worstCaseObj hn f Finset.univ
    let P := bisectRounds n M₀
    (∀ p ≤ P,
      0 ≤ (ssaIter hn f K α p).1 ∧
      (ssaIter hn f K α p).1 ≤ (ssaIter hn f K α p).2.1 ∧
      (ssaIter hn f K α p).2.1 ≤ M₀ ∧
      ((ssaIter hn f K α p).2.2.card : ℝ) ≤ α * (K : ℝ) ∧
      (ssaIter hn f K α p).1 ≤ worstCaseObj hn f (ssaIter hn f K α p).2.2 ∧
      (ssaIter hn f K α p).2.1 - (ssaIter hn f K α p).1 = M₀ / (2 : ℝ) ^ p) ∧
    (∀ p < P, ((ssaIter hn f K α p).2.1 + (ssaIter hn f K α p).1) / 2 ∈ bisectQuerySet n M₀) := by
  let M₀ := worstCaseObj hn f Finset.univ
  let P := bisectRounds n M₀
  have hM₀_nonneg : 0 ≤ M₀ := worstCaseObj_nonneg hn hf0 hf_mono Finset.univ
  have hmid := midpoint_bisect_sub_eq_and_mem_bisectQuerySet (n := n) (m := P) (M₀ := M₀)
    (lo := fun p ↦ (ssaIter hn f K α p).1) (hi := fun p ↦ (ssaIter hn f K α p).2.1)
    rfl rfl fun p _ ↦ by
      rw [ssaIter_succ, ssaStep_def]; dsimp only
      split_ifs <;> [exact Or.inl ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩]
  refine ⟨fun p hp ↦ ?_, hmid.2 le_rfl⟩
  induction p with
  | zero =>
    refine ⟨le_rfl, hM₀_nonneg, le_rfl, ?_, ?_, by simp⟩
    · simp only [ssaIter_zero, Finset.card_empty, Nat.cast_zero]; positivity
    · simp [worstCaseObj_empty hn hf0]
  | succ p ih =>
    obtain ⟨hlo0, hlohi, hhiM, hcard, hfeas, _⟩ := ih (Nat.le_of_succ_le hp)
    have hwidth := (hmid.1 (p + 1) hp).1
    rw [ssaIter_succ, ssaStep_def] at hwidth ⊢; dsimp only at hwidth ⊢
    set k := ((ssaIter hn f K α p).2.1 + (ssaIter hn f K α p).1) / 2 with hk_def
    have hk_univ : k ≤ avgTruncSetFn f k Finset.univ :=
      (k_le_avgTruncSetFn_iff_le_worstCaseObj hn).mpr (by linarith)
    have hk_Shat : k ≤ worstCaseObj hn f (drgDetRun (avgTruncSetFn f k) (fun _ ↦ 1) k) :=
      (k_le_avgTruncSetFn_iff_le_worstCaseObj hn).mp (le_map_drgDetRun hk_univ)
    split_ifs at hwidth ⊢ with hgt <;> dsimp only at hwidth ⊢
    · exact ⟨hlo0, by linarith, by linarith, hcard, hfeas, hwidth⟩
    · exact ⟨by linarith, by linarith, hhiM, not_lt.mp hgt, hk_Shat, hwidth⟩

/-- For any `0 ≤ α`, `ssaRun hn f K α` has cardinality at most `α * K`. -/
theorem card_ssaRun_le {n : ℕ} (hn : 0 < n) {f : Fin n → Finset E → ℝ}
    (hf0 : ∀ i, f i ∅ = 0) (hf_mono : ∀ i, Monotone (f i)) (K : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    ((ssaRun hn f K α).card : ℝ) ≤ α * (K : ℝ) :=
  ((ssaIter_pathwise_invariants hn hf0 hf_mono K hα).1 _ le_rfl).2.2.2.1

/-- When all objectives are normalized and monotone and `0 ≤ α`, `worstCaseObj hn f (ssaRun ...)`
is nonnegative. -/
theorem worstCaseObj_ssaRun_nonneg {n : ℕ} (hn : 0 < n) {f : Fin n → Finset E → ℝ}
    (hf0 : ∀ i, f i ∅ = 0) (hf_mono : ∀ i, Monotone (f i)) (K : ℕ) :
    ∀ {α : ℝ}, 0 ≤ α → 0 ≤ worstCaseObj hn f (ssaRun hn f K α) := fun _ ↦
  worstCaseObj_nonneg hn hf0 hf_mono _

/-- **Repaired Performance Guarantee of `SSA` (Real-Valued Polymatroid Objectives)**: for any
finite family of `n > 0` real-valued polymatroid functions `f`, cardinality bound `K : ℕ`, and
relaxation factor `1 ≤ α` satisfying
`1 + Real.log (maxObjSingletonVal hn f / bisectMinPosGain hn f) ≤ α` (when
`0 < maxObjSingletonVal hn f`), `ssaRun hn f K α` returns a subset `S_hat` with
`(S_hat.card : ℝ) ≤ α * K`, `0 ≤ worstCaseObj hn f S_hat`, and
`robustCardOpt hn f K - 1 / n < worstCaseObj hn f S_hat`. -/
theorem card_ssaRun_le_and_worstCaseObj_gt {n : ℕ} (hn : 0 < n) {f : Fin n → Finset E → ℝ}
    (hf : ∀ i, IsPolymatroidFn (f i)) (K : ℕ) {α : ℝ} (hα1 : 1 ≤ α)
    (hα : 0 < maxObjSingletonVal hn f →
      1 + Real.log (maxObjSingletonVal hn f / bisectMinPosGain hn f) ≤ α) :
    ((ssaRun hn f K α).card : ℝ) ≤ α * (K : ℝ) ∧
      0 ≤ worstCaseObj hn f (ssaRun hn f K α) ∧
      robustCardOpt hn f K - 1 / (n : ℝ) < worstCaseObj hn f (ssaRun hn f K α) := by
  have hf0 : ∀ i, f i ∅ = 0 := fun i ↦ (hf i).map_empty
  have hf_mono : ∀ i, Monotone (f i) := fun i ↦ (hf i).monotone
  have hα0 : 0 ≤ α := zero_le_one.trans hα1
  obtain ⟨hinv, hquery⟩ := ssaIter_pathwise_invariants hn hf0 hf_mono K hα0
  let M₀ := worstCaseObj hn f Finset.univ
  let P := bisectRounds n M₀
  obtain ⟨S_opt, hS_opt_card, hS_opt_eq⟩ := exists_card_le_and_worstCaseObj_eq_robustCardOpt hn f K
  let OPT := robustCardOpt hn f K
  have hOPT_hi : ∀ p ≤ P, OPT ≤ (ssaIter hn f K α p).2.1 := by
    intro p hp
    induction p with
    | zero => exact robustCardOpt_le_worstCaseObj_univ hn hf_mono K
    | succ p ih =>
      have hp_lt : p < P := Nat.lt_of_succ_le hp
      have hhi_p := ih hp_lt.le
      have hlohi_p := (hinv p hp_lt.le).2.1
      set k := ((ssaIter hn f K α p).2.1 + (ssaIter hn f K α p).1) / 2
      have hk_mem : k ∈ bisectQuerySet n M₀ := hquery p hp_lt
      obtain ⟨_, hk_pos, _⟩ := pos_and_lt_of_mem_bisectQuerySet hn hk_mem
      rw [ssaIter_succ, ssaStep_def]; dsimp only
      rcases le_or_gt OPT k with hle | hlt
      · split_ifs <;> [exact hle; exact hhi_p]
      · let g := avgTruncSetFn f k
        have hg_poly : IsPolymatroidFn g := ⟨avgTruncSetFn_empty hf0 hk_pos.le,
          (isWeakSubmodular_avgTruncSetFn
            (fun i ↦ IsWeakSubmodular.of_isPolymatroidFn (hf i)) k).monotone,
          isSubmodular_avgTruncSetFn hf_mono (fun i ↦ (hf i).submodular) k⟩
        have hg_opt : k ≤ g S_opt :=
          (k_le_avgTruncSetFn_iff_le_worstCaseObj hn).mpr (hlt.le.trans_eq hS_opt_eq.symm)
        have hSne : S_opt.Nonempty := by
          rcases S_opt.eq_empty_or_nonempty with rfl | hne
          · rw [hg_poly.map_empty] at hg_opt; linarith
          · exact hne
        have hE : Nonempty E := ⟨hSne.choose⟩
        have hL_pos : 0 < drgDetSteps g (fun _ ↦ 1) k := by
          rw [drgDetSteps_def, lt_drgSteps_iff, drgSeq_zero, hg_poly.map_empty]
          exact ⟨hk_pos, ⟨hSne.choose, by simp⟩⟩
        have hwolsey := (setCost_drgDetRun_div_le_one_add_log_of_le hg_poly
          (avgTruncSetFn_le hn f k) hk_pos (c := fun _ ↦ 1) (fun _ ↦ zero_lt_one) hg_opt).2
        have hMg_pos : 0 < maxSingletonVal g := by
          have hex_j : ∃ j ∈ S_opt, 0 < g {j} := by
            by_contra! hall0
            linarith [hg_opt, hg_poly.le_sum_singleton S_opt, Finset.sum_nonpos hall0]
          obtain ⟨j₁, _, hj₁⟩ := hex_j
          exact hj₁.trans_le (singleton_le_maxSingletonVal g j₁)
        have hM_le : maxSingletonVal g ≤ maxObjSingletonVal hn f :=
          maxSingletonVal_avgTruncSetFn_le hn f k
        have hM_pos : 0 < maxObjSingletonVal hn f := hMg_pos.trans_le hM_le
        have hm_le : bisectMinPosGain hn f ≤ drgDetMinPosGain g (fun _ ↦ 1) k := by
          rw [drgDetMinPosGain_def]
          exact bisectMinPosGain_le_drgMinPosGain hn
            (fun i ↦ IsWeakSubmodular.of_isPolymatroidFn (hf i)) hk_mem
            (drgDetSteps_def g (fun _ ↦ 1) k ▸ hL_pos)
        have hm_pos := bisectMinPosGain_pos hn f
        have hdm_pos := drgDetMinPosGain_pos g (fun _ ↦ 1) k
        have hdiv_le : maxSingletonVal g / drgDetMinPosGain g (fun _ ↦ 1) k ≤
            maxObjSingletonVal hn f / bisectMinPosGain hn f :=
          (div_le_div_of_nonneg_right hM_le hdm_pos.le).trans
            (div_le_div_of_nonneg_left hM_pos.le hm_pos hm_le)
        have hlog_le : 1 + Real.log (maxSingletonVal g / drgDetMinPosGain g (fun _ ↦ 1) k) ≤ α :=
          (add_le_add_right (Real.log_le_log (div_pos hMg_pos hdm_pos) hdiv_le) 1).trans (hα hM_pos)
        have hcard_le : ((drgDetRun g (fun _ ↦ 1) k).card : ℝ) ≤ α * (K : ℝ) := by
          simp only [setCost_const_one] at hwolsey
          have hc1 := (div_le_iff₀ (Nat.cast_pos.mpr hSne.card_pos)).mp (hwolsey.trans hlog_le)
          exact hc1.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hS_opt_card) hα0)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hcard_le)]
        exact hhi_p
  obtain ⟨_, _, _, hcardP, hfeasP, hwidthP⟩ := hinv P le_rfl
  have hlt_n : (ssaIter hn f K α P).2.1 - (ssaIter hn f K α P).1 < 1 / (n : ℝ) := by
    rw [hwidthP]; exact div_two_pow_bisectRounds_lt hn M₀
  have hhiP := hOPT_hi P le_rfl
  refine ⟨hcardP, worstCaseObj_ssaRun_nonneg hn hf0 hf_mono K hα0, ?_⟩
  rw [ssaRun_def]
  linarith

/-- Single step of integer-threshold `SSA` (`ssaIntRun`): when `st.1 < st.2.1`, probes the upper
integer midpoint `m = (st.1 + st.2.1 + 1) / 2`, updates `(st.1, m - 1, st.2.2)` if
`α * K < S_hat.card`, and updates `(m, st.2.1, S_hat)` otherwise. -/
noncomputable def ssaIntStep {n : ℕ} (f : Fin n → Finset E → ℝ) (K : ℕ) (α : ℝ)
    (st : ℕ × ℕ × Finset E) : ℕ × ℕ × Finset E :=
  if st.1 < st.2.1 then
    let m : ℕ := (st.1 + st.2.1 + 1) / 2
    let S_hat := drgDetRun (avgTruncSetFn f (m : ℝ)) (fun _ ↦ 1) (m : ℝ)
    if α * (K : ℝ) < (S_hat.card : ℝ) then
      (st.1, m - 1, st.2.2)
    else
      (m, st.2.1, S_hat)
  else st

/-- Definitional formula for `ssaIntStep`. -/
theorem ssaIntStep_def {n : ℕ} (f : Fin n → Finset E → ℝ) (K : ℕ) (α : ℝ)
    (st : ℕ × ℕ × Finset E) :
    ssaIntStep f K α st =
      if st.1 < st.2.1 then
        let m : ℕ := (st.1 + st.2.1 + 1) / 2
        let S_hat := drgDetRun (avgTruncSetFn f (m : ℝ)) (fun _ ↦ 1) (m : ℝ)
        if α * (K : ℝ) < (S_hat.card : ℝ) then (st.1, m - 1, st.2.2) else (m, st.2.1, S_hat)
      else st := by rfl

/-- Iteration sequence `(lo, hi, S)` of integer-threshold `SSA` initialized at
`(0, ⌊worstCaseObj hn f Finset.univ⌋₊, ∅)`. -/
noncomputable def ssaIntIter {n : ℕ} (hn : 0 < n) (f : Fin n → Finset E → ℝ) (K : ℕ) (α : ℝ) :
    ℕ → ℕ × ℕ × Finset E
  | 0 => (0, ⌊worstCaseObj hn f Finset.univ⌋₊, ∅)
  | p + 1 => ssaIntStep f K α (ssaIntIter hn f K α p)

@[simp, grind =] theorem ssaIntIter_zero {n : ℕ} (hn : 0 < n) (f : Fin n → Finset E → ℝ) (K : ℕ)
    (α : ℝ) :
    ssaIntIter hn f K α 0 = (0, ⌊worstCaseObj hn f Finset.univ⌋₊, ∅) := by rfl

@[simp, grind =] theorem ssaIntIter_succ {n : ℕ} (hn : 0 < n) (f : Fin n → Finset E → ℝ) (K : ℕ)
    (α : ℝ) (p : ℕ) :
    ssaIntIter hn f K α (p + 1) = ssaIntStep f K α (ssaIntIter hn f K α p) := by rfl

/-- Subset returned by integer-threshold `SSA` after `Nat.clog 2 (⌊M₀⌋₊ + 1)` logarithmic binary
search steps. -/
noncomputable def ssaIntRun {n : ℕ} (hn : 0 < n) (f : Fin n → Finset E → ℝ) (K : ℕ) (α : ℝ) :
    Finset E :=
  (ssaIntIter hn f K α (Nat.clog 2 (⌊worstCaseObj hn f Finset.univ⌋₊ + 1))).2.2

/-- Definitional formula for `ssaIntRun`. -/
theorem ssaIntRun_def {n : ℕ} (hn : 0 < n) (f : Fin n → Finset E → ℝ) (K : ℕ) (α : ℝ) :
    ssaIntRun hn f K α =
      (ssaIntIter hn f K α (Nat.clog 2 (⌊worstCaseObj hn f Finset.univ⌋₊ + 1))).2.2 := by rfl

private lemma exists_nat_eq_of_nonneg_int {x : ℝ} (hx0 : 0 ≤ x) (hx_int : ∃ z : ℤ, x = z) :
    (⌊x⌋₊ : ℝ) = x := by
  obtain ⟨z, rfl⟩ := hx_int
  have hz0 : 0 ≤ z := by exact_mod_cast hx0
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hz0
  simp

private lemma card_drgDetRun_avgTruncSetFn_nat_le {n : ℕ} (hn : 0 < n) {f : Fin n → Finset E → ℝ}
    (hf : ∀ i, IsPolymatroidFn (f i)) (hf_int : ∀ i S, ∃ z : ℤ, f i S = z) {K m : ℕ} {α : ℝ}
    {S_opt : Finset E} (hα0 : 0 ≤ α) (hm_pos : 0 < (m : ℝ)) (hS_opt_card : S_opt.card ≤ K)
    (hg_opt : (m : ℝ) ≤ avgTruncSetFn f (m : ℝ) S_opt)
    (hα : ∀ hE : (Finset.univ : Finset E).Nonempty,
      0 < Finset.univ.sup' hE (fun j ↦ ∑ i : Fin n, f i {j}) →
        1 + Real.log (Finset.univ.sup' hE (fun j ↦ ∑ i : Fin n, f i {j})) ≤ α) :
    ((drgDetRun (avgTruncSetFn f (m : ℝ)) (fun _ ↦ 1) (m : ℝ)).card : ℝ) ≤ α * (K : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set g := avgTruncSetFn f (m : ℝ)
  have hg_poly : IsPolymatroidFn g := ⟨avgTruncSetFn_empty (fun i ↦ (hf i).map_empty) hm_pos.le,
    (isWeakSubmodular_avgTruncSetFn
      (fun i ↦ IsWeakSubmodular.of_isPolymatroidFn (hf i)) (m : ℝ)).monotone,
    isSubmodular_avgTruncSetFn (fun i ↦ (hf i).monotone) (fun i ↦ (hf i).submodular) (m : ℝ)⟩
  have hSne : S_opt.Nonempty := by
    rcases S_opt.eq_empty_or_nonempty with rfl | hne
    · rw [hg_poly.map_empty] at hg_opt; linarith
    · exact hne
  have hm_univ : (m : ℝ) ≤ g Finset.univ := hg_opt.trans (hg_poly.monotone (Finset.subset_univ _))
  have hE_univ : (Finset.univ : Finset E).Nonempty := ⟨hSne.choose, Finset.mem_univ _⟩
  have hwolsey := (setCost_drgDetRun_div_le_one_add_log_of_le hg_poly
    (avgTruncSetFn_le hn f (m : ℝ)) hm_pos (c := fun _ ↦ 1) (fun _ ↦ zero_lt_one) hg_opt).2
  have hMg_pos : 0 < maxSingletonVal g := by
    have hex_j : ∃ j ∈ S_opt, 0 < g {j} := by
      by_contra! hall0
      linarith [hg_opt, hg_poly.le_sum_singleton S_opt, Finset.sum_nonpos hall0]
    obtain ⟨j₁, _, hj₁⟩ := hex_j
    exact hj₁.trans_le (singleton_le_maxSingletonVal g j₁)
  set sumMax := Finset.univ.sup' hE_univ (fun j ↦ ∑ i : Fin n, f i {j})
  have hMg_le : maxSingletonVal g ≤ (n : ℝ)⁻¹ * sumMax := by
    have : Nonempty E := ⟨hSne.choose⟩
    refine maxSingletonVal_le fun j ↦ ?_
    dsimp only [g]; rw [avgTruncSetFn_apply]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hn_pos.le)
    exact (Finset.sum_le_sum fun i _ ↦ min_le_left _ _).trans
      (Finset.le_sup' (fun k ↦ ∑ i : Fin n, f i {k}) (Finset.mem_univ j))
  have hsumMax_pos : 0 < sumMax :=
    pos_of_mul_pos_right (hMg_pos.trans_le hMg_le) (inv_nonneg.mpr hn_pos.le)
  have hL_pos : 0 < drgSteps g (fun _ ↦ 1) (m : ℝ) (fun _ ↦ Finset.univ) := by
    rw [lt_drgSteps_iff, drgSeq_zero, hg_poly.map_empty]
    exact ⟨hm_pos, ⟨hSne.choose, by simp⟩⟩
  have hm_gain : (n : ℝ)⁻¹ ≤ drgDetMinPosGain g (fun _ ↦ 1) (m : ℝ) := by
    rw [drgDetMinPosGain_def]
    refine le_drgMinPosGain (IsWeakSubmodular.of_isPolymatroidFn hg_poly) hm_univ hL_pos
      fun t _ j hpos ↦ ?_
    have hsum_int : ∀ T : Finset E, ∃ Z : ℤ, ∑ i : Fin n, min (f i T) (m : ℝ) = Z := fun T ↦ by
      have ht_i : ∀ i : Fin n, ∃ z : ℤ, min (f i T) (m : ℝ) = z := fun i ↦ by
        obtain ⟨zi, hzi⟩ := hf_int i T
        exact ⟨min zi (m : ℤ), by rw [hzi, Int.cast_min, Int.cast_natCast]⟩
      choose z hz using ht_i
      exact ⟨∑ i : Fin n, z i, by simp [hz]⟩
    obtain ⟨Z₁, hZ₁⟩ := hsum_int (insert j (drgSeq g (fun _ ↦ 1) (m : ℝ) (fun _ ↦ Finset.univ) t))
    obtain ⟨Z₂, hZ₂⟩ := hsum_int (drgSeq g (fun _ ↦ 1) (m : ℝ) (fun _ ↦ Finset.univ) t)
    have hmrg : marginalReturn g j (drgSeq g (fun _ ↦ 1) (m : ℝ) (fun _ ↦ Finset.univ) t) =
        (n : ℝ)⁻¹ * ((Z₁ - Z₂ : ℤ) : ℝ) := by
      rw [marginalReturn_def]; dsimp only [g]
      rw [avgTruncSetFn_apply, avgTruncSetFn_apply, hZ₁, hZ₂, Int.cast_sub, mul_sub]
    rw [hmrg] at hpos ⊢
    have hZ_pos : 0 < Z₁ - Z₂ :=
      Int.cast_pos.mp (pos_of_mul_pos_right hpos (inv_nonneg.mpr hn_pos.le))
    have hZ_ge1 : (1 : ℝ) ≤ ((Z₁ - Z₂ : ℤ) : ℝ) := by
      exact_mod_cast (Int.lt_iff_add_one_le.mp hZ_pos)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hZ_ge1 (inv_nonneg.mpr hn_pos.le)
  have hdm_pos := drgDetMinPosGain_pos g (fun _ ↦ 1) (m : ℝ)
  have hinv_pos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr hn_pos
  have hdiv_le : maxSingletonVal g / drgDetMinPosGain g (fun _ ↦ 1) (m : ℝ) ≤ sumMax := by
    calc maxSingletonVal g / drgDetMinPosGain g (fun _ ↦ 1) (m : ℝ)
        ≤ ((n : ℝ)⁻¹ * sumMax) / drgDetMinPosGain g (fun _ ↦ 1) (m : ℝ) :=
          div_le_div_of_nonneg_right hMg_le hdm_pos.le
      _ ≤ ((n : ℝ)⁻¹ * sumMax) / (n : ℝ)⁻¹ :=
          div_le_div_of_nonneg_left (mul_nonneg hinv_pos.le hsumMax_pos.le) hinv_pos hm_gain
      _ = sumMax := mul_div_cancel_left₀ sumMax hinv_pos.ne'
  have hlog_le : 1 + Real.log (maxSingletonVal g / drgDetMinPosGain g (fun _ ↦ 1) (m : ℝ)) ≤ α :=
    (add_le_add_right (Real.log_le_log (div_pos hMg_pos hdm_pos) hdiv_le) 1).trans
      (hα hE_univ hsumMax_pos)
  simp only [setCost_const_one] at hwolsey
  have hc1 := (div_le_iff₀ (Nat.cast_pos.mpr hSne.card_pos)).mp (hwolsey.trans hlog_le)
  exact hc1.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hS_opt_card) hα0)

/-- **Repaired Performance Guarantee of Integer-Threshold `SSA` (Krause et al. 2008 Integer-Valued
Polymatroid Objectives)**: when every `f i` is an integer-valued polymatroid function and `1 ≤ α`
satisfies `1 + Real.log (max_{j ∈ E} ∑ i, f i {j}) ≤ α` whenever that maximum singleton sum is
positive, `ssaIntRun hn f K α` returns `S_hat` with `(S_hat.card : ℝ) ≤ α * K` and exact optimality
`robustCardOpt hn f K ≤ worstCaseObj hn f S_hat`. -/
theorem card_ssaIntRun_le_and_worstCaseObj_ge {n : ℕ} (hn : 0 < n) {f : Fin n → Finset E → ℝ}
    (hf : ∀ i, IsPolymatroidFn (f i)) (hf_int : ∀ i S, ∃ z : ℤ, f i S = z) (K : ℕ) {α : ℝ}
    (hα1 : 1 ≤ α)
    (hα : ∀ hE : (Finset.univ : Finset E).Nonempty,
      0 < Finset.univ.sup' hE (fun j ↦ ∑ i : Fin n, f i {j}) →
        1 + Real.log (Finset.univ.sup' hE (fun j ↦ ∑ i : Fin n, f i {j})) ≤ α) :
    ((ssaIntRun hn f K α).card : ℝ) ≤ α * (K : ℝ) ∧
      robustCardOpt hn f K ≤ worstCaseObj hn f (ssaIntRun hn f K α) := by
  have hf0 : ∀ i, f i ∅ = 0 := fun i ↦ (hf i).map_empty
  have hf_mono : ∀ i, Monotone (f i) := fun i ↦ (hf i).monotone
  have hα0 : 0 ≤ α := zero_le_one.trans hα1
  have hwc_int : ∀ S : Finset E, (⌊worstCaseObj hn f S⌋₊ : ℝ) = worstCaseObj hn f S := fun S ↦ by
    obtain ⟨i₀, hi₀⟩ := exists_eq_worstCaseObj hn f S
    exact exists_nat_eq_of_nonneg_int (worstCaseObj_nonneg hn hf0 hf_mono S)
      (hi₀ ▸ hf_int i₀ S)
  let M_nat := ⌊worstCaseObj hn f Finset.univ⌋₊
  have hM_eq : (M_nat : ℝ) = worstCaseObj hn f Finset.univ := hwc_int Finset.univ
  obtain ⟨S_opt, hS_opt_card, hS_opt_eq⟩ := exists_card_le_and_worstCaseObj_eq_robustCardOpt hn f K
  let OPT_nat := ⌊worstCaseObj hn f S_opt⌋₊
  have hOPT_eq : (OPT_nat : ℝ) = robustCardOpt hn f K := (hwc_int S_opt).trans hS_opt_eq
  have hOPT_le_M : OPT_nat ≤ M_nat := by
    exact_mod_cast (hOPT_eq.trans_le
      ((robustCardOpt_le_worstCaseObj_univ hn hf_mono K).trans_eq hM_eq.symm))
  let P_int := Nat.clog 2 (M_nat + 1)
  have hinv : ∀ p ≤ P_int,
      (ssaIntIter hn f K α p).1 ≤ (ssaIntIter hn f K α p).2.1 ∧
      (ssaIntIter hn f K α p).2.1 ≤ M_nat ∧
      OPT_nat ≤ (ssaIntIter hn f K α p).2.1 ∧
      ((ssaIntIter hn f K α p).2.2.card : ℝ) ≤ α * (K : ℝ) ∧
      ((ssaIntIter hn f K α p).1 : ℝ) ≤ worstCaseObj hn f (ssaIntIter hn f K α p).2.2 ∧
      (ssaIntIter hn f K α p).2.1 - (ssaIntIter hn f K α p).1 < 2 ^ (P_int - p) := by
    intro p hp
    induction p with
    | zero =>
      refine ⟨Nat.zero_le _, le_rfl, hOPT_le_M, ?_, ?_, ?_⟩
      · simp only [ssaIntIter_zero, Finset.card_empty, Nat.cast_zero]; positivity
      · simp [worstCaseObj_empty hn hf0]
      · simp only [ssaIntIter_zero, Nat.sub_zero]
        exact (Nat.lt_succ_self M_nat).trans_le (Nat.le_pow_clog (by decide) (M_nat + 1))
    | succ p ih =>
      have hp_lt : p < P_int := Nat.lt_of_succ_le hp
      obtain ⟨hlohi, hhiM, hOPThi, hcard, hfeas, hgap⟩ := ih hp_lt.le
      have hpow : 2 ^ (P_int - p) = 2 * 2 ^ (P_int - (p + 1)) := by
        rw [show P_int - p = (P_int - (p + 1)) + 1 by omega, pow_succ']
      rw [hpow] at hgap
      rw [ssaIntIter_succ, ssaIntStep_def]
      split_ifs with hlt
      · dsimp only
        set lo := (ssaIntIter hn f K α p).1
        set hi := (ssaIntIter hn f K α p).2.1
        set m : ℕ := (lo + hi + 1) / 2
        have hm_gt : lo < m := by omega
        have hm_le : m ≤ hi := by omega
        have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hm_gt)
        have hm_univ : (m : ℝ) ≤ avgTruncSetFn f (m : ℝ) Finset.univ :=
          (k_le_avgTruncSetFn_iff_le_worstCaseObj hn).mpr
            (((Nat.cast_le.mpr (hm_le.trans hhiM)).trans_eq hM_eq))
        have hm_Shat : (m : ℝ) ≤
            worstCaseObj hn f (drgDetRun (avgTruncSetFn f (m : ℝ)) (fun _ ↦ 1) (m : ℝ)) :=
          (k_le_avgTruncSetFn_iff_le_worstCaseObj hn).mp (le_map_drgDetRun hm_univ)
        rcases lt_or_ge OPT_nat m with hOPT_lt | hOPT_ge
        · split_ifs with hcard_gt <;> dsimp only
          · exact ⟨by omega, by omega, by omega, hcard, hfeas, by omega⟩
          · exact ⟨hm_le, hhiM, hOPThi, not_lt.mp hcard_gt, hm_Shat, by omega⟩
        · have hg_opt : (m : ℝ) ≤ avgTruncSetFn f (m : ℝ) S_opt :=
            (k_le_avgTruncSetFn_iff_le_worstCaseObj hn).mpr
              (((Nat.cast_le.mpr hOPT_ge).trans_eq hOPT_eq).trans_eq hS_opt_eq.symm)
          have hcard_le := card_drgDetRun_avgTruncSetFn_nat_le hn hf hf_int hα0 hm_pos
            hS_opt_card hg_opt hα
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hcard_le)]
          dsimp only
          exact ⟨hm_le, hhiM, hOPThi, hcard_le, hm_Shat, by omega⟩
      · have heq : (ssaIntIter hn f K α p).2.1 = (ssaIntIter hn f K α p).1 := by omega
        refine ⟨hlohi, hhiM, hOPThi, hcard, hfeas, ?_⟩
        rw [heq, Nat.sub_self]; exact pow_pos (by decide) _
  obtain ⟨hlohi, _, hOPThi, hcardP, hfeasP, hgapP⟩ := hinv P_int le_rfl
  rw [Nat.sub_self, pow_zero] at hgapP
  have hOPT_le_lo : OPT_nat ≤ (ssaIntIter hn f K α P_int).1 := by omega
  refine ⟨hcardP, ?_⟩
  rw [ssaIntRun_def, ← hOPT_eq]
  exact (Nat.cast_le.mpr hOPT_le_lo).trans hfeasP

/-- **Exact Krause et al. (2008) Integer-Valued `SSA` Guarantee**: on a nonempty ground set `E`,
for integer-valued polymatroid functions `f` with `0 < max_{j ∈ E} ∑ i, f i {j}`, setting the exact
source relaxation factor `α = 1 + Real.log (max_{j ∈ E} ∑ i, f i {j})` yields
`((ssaIntRun hn f K α).card : ℝ) ≤ α * K` and
`robustCardOpt hn f K ≤ worstCaseObj hn f (ssaIntRun hn f K α)`. -/
theorem card_ssaIntRun_le_and_worstCaseObj_ge_of_pos_sum [Nonempty E] {n : ℕ} (hn : 0 < n)
    {f : Fin n → Finset E → ℝ} (hf : ∀ i, IsPolymatroidFn (f i))
    (hf_int : ∀ i S, ∃ z : ℤ, f i S = z) (K : ℕ)
    (hpos : 0 < Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ∑ i : Fin n, f i {j})) :
    let α := 1 + Real.log (Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ∑ i : Fin n, f i {j}))
    ((ssaIntRun hn f K α).card : ℝ) ≤ α * (K : ℝ) ∧
      robustCardOpt hn f K ≤ worstCaseObj hn f (ssaIntRun hn f K α) := by
  set sumMax := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ∑ i : Fin n, f i {j})
  obtain ⟨j₀, _, hj₀⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ ∑ i : Fin n, f i {j})
  have hsum_int : ∃ Z : ℤ, sumMax = Z := by
    have ht : ∀ i : Fin n, ∃ z : ℤ, f i {j₀} = z := fun i ↦ hf_int i {j₀}
    choose z hz using ht
    exact ⟨∑ i : Fin n, z i, by dsimp only [sumMax]; rw [hj₀]; simp [hz]⟩
  obtain ⟨Z, hZ⟩ := hsum_int
  have hZ1 : (1 : ℝ) ≤ sumMax := by
    rw [hZ] at hpos ⊢
    exact_mod_cast (Int.lt_iff_add_one_le.mp (Int.cast_pos.mp hpos))
  have hα1 : 1 ≤ 1 + Real.log sumMax := le_add_of_nonneg_right (Real.log_nonneg hZ1)
  exact card_ssaIntRun_le_and_worstCaseObj_ge hn hf hf_int K hα1 fun _ _ ↦ le_rfl

end RepairedSSA

end Papers.arxiv_2404_03740

end
