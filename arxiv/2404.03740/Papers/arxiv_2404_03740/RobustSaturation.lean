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

public import Papers.arxiv_2404_03740.DualGreedy
public import Papers.arxiv_2404_03740.SubmodularSaturation

/-!
# Randomized Weak Submodular Saturation Algorithm (`Random-WSSA`)

Formalizes the executable `Random-WSSA` algorithm (`randomWssaRun`), its deterministic `SSA`
specialization, pathwise budget and utility feasibility, product-measure `(1 - δ) ^ P` multi-round
induction, and high-probability multi-objective weak-submodular guarantees for both uniform and
general positive selection costs.

## Main declarations

* `Papers.arxiv_2404_03740.randomWssaStep`, `Papers.arxiv_2404_03740.randomWssaIter`,
  `Papers.arxiv_2404_03740.randomWssaRun`,
  `Papers.arxiv_2404_03740.randomWssaRun_univ_const_one_eq_ssaRun`,
  `Papers.arxiv_2404_03740.setCost_and_worstCaseObj_randomWssaRun`
* `Papers.arxiv_2404_03740.measureReal_pi_le_randomWssaIter_hi`,
  `Papers.arxiv_2404_03740.measureReal_pi_randomWssaRun_of_single_round`
* `Papers.arxiv_2404_03740.measureReal_randomWssaRun_const_cost_ge`,
  `Papers.arxiv_2404_03740.measureReal_randomWssaRun_const_cost_wsc_ge`,
  `Papers.arxiv_2404_03740.measureReal_randomWssaRun_cost_ge`,
  `Papers.arxiv_2404_03740.measureReal_randomWssaRun_cost_wsc_ge`

## Source correspondence

Formalizes `\label{alg:random-wssa}` (`main.tex:845–868`) and `\label{thm:random-wssa}`
(`main.tex:876–895`) of `main.tex` (`arXiv:2404.03740v2`).

## Formalization Notes

* See `Papers.arxiv_2404_03740.SaturationCounterexamples` and `README.md#formalization-notes` for
  the counterexamples
  motivating midpoint `(hi + lo) / 2`, the `- 1 / n` stopping tolerance, and well-defined a priori
  `α` via `maxObjWsc`, `bisectMinPosGain`, `1 / (μ * B)`, and deterministic variance bounds.
-/

public section

namespace Papers.arxiv_2404_03740

open MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory ProbabilityTheory

section RandomWssaAlg

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Single midpoint bisection step of repaired `Random-WSSA`: evaluates `drgRun` on
`avgTruncSetFn f k` at `k = (hi + lo) / 2` using candidate-pool sequence `R_round`, updates
`(lo, k, S)` when `α * B < setCost c S_hat`, and updates `(k, hi, S_hat)` otherwise. -/
noncomputable def randomWssaStep {n : ℕ} (f : Fin n → Finset E → ℝ) (c : E → ℝ)
    (B α lo hi : ℝ) (S : Finset E) (R_round : ℕ → Finset E) : ℝ × ℝ × Finset E :=
  let k := (hi + lo) / 2
  let S_hat := drgRun (avgTruncSetFn f k) c k R_round
  if α * B < setCost c S_hat then (lo, k, S) else (k, hi, S_hat)

/-- Definitional formula for `randomWssaStep`. -/
theorem randomWssaStep_def {n : ℕ} (f : Fin n → Finset E → ℝ) (c : E → ℝ)
    (B α lo hi : ℝ) (S : Finset E) (R_round : ℕ → Finset E) :
    randomWssaStep f c B α lo hi S R_round =
      let k := (hi + lo) / 2
      let S_hat := drgRun (avgTruncSetFn f k) c k R_round
      if α * B < setCost c S_hat then (lo, k, S) else (k, hi, S_hat) := by rfl

/-- Multi-round recursion of `Random-WSSA` over `m : ℕ` midpoint bisection rounds driven by
per-round candidate-pool sequences `R_rounds : Fin m → ℕ → Finset E`. -/
noncomputable def randomWssaIter {n : ℕ} (f : Fin n → Finset E → ℝ) (c : E → ℝ) (B α : ℝ) :
    (m : ℕ) → ℝ → ℝ → Finset E → (Fin m → ℕ → Finset E) → ℝ × ℝ × Finset E
  | 0, lo, hi, S, _ => (lo, hi, S)
  | m + 1, lo, hi, S, R_rounds =>
      let next := randomWssaStep f c B α lo hi S (R_rounds 0)
      randomWssaIter f c B α m next.1 next.2.1 next.2.2 (fun i ↦ R_rounds i.succ)

@[simp, grind =] theorem randomWssaIter_zero {n : ℕ} (f : Fin n → Finset E → ℝ) (c : E → ℝ)
    (B α lo hi : ℝ) (S : Finset E) (R_rounds : Fin 0 → ℕ → Finset E) :
    randomWssaIter f c B α 0 lo hi S R_rounds = (lo, hi, S) := by rfl

@[simp, grind =] theorem randomWssaIter_succ {n : ℕ} (f : Fin n → Finset E → ℝ) (c : E → ℝ)
    (B α : ℝ) (m : ℕ) (lo hi : ℝ) (S : Finset E)
    (R_rounds : Fin (m + 1) → ℕ → Finset E) :
    randomWssaIter f c B α (m + 1) lo hi S R_rounds =
      let next := randomWssaStep f c B α lo hi S (R_rounds 0)
      randomWssaIter f c B α m next.1 next.2.1 next.2.2 (fun i ↦ R_rounds i.succ) := by rfl

/-- Subset returned by repaired `Random-WSSA` after `bisectRounds n (worstCaseObj hn f Finset.univ)`
midpoint bisection rounds initialized at `(0, worstCaseObj hn f Finset.univ, ∅)`. -/
noncomputable def randomWssaRun {n : ℕ} (hn : 0 < n) (f : Fin n → Finset E → ℝ) (c : E → ℝ)
    (B α : ℝ)
    (R_rounds : Fin (bisectRounds n (worstCaseObj hn f Finset.univ)) → ℕ → Finset E) :
    Finset E :=
  (randomWssaIter f c B α (bisectRounds n (worstCaseObj hn f Finset.univ))
    0 (worstCaseObj hn f Finset.univ) ∅ R_rounds).2.2

/-- Definitional formula for `randomWssaRun`. -/
theorem randomWssaRun_def {n : ℕ} (hn : 0 < n) (f : Fin n → Finset E → ℝ) (c : E → ℝ)
    (B α : ℝ)
    (R_rounds : Fin (bisectRounds n (worstCaseObj hn f Finset.univ)) → ℕ → Finset E) :
    randomWssaRun hn f c B α R_rounds =
      (randomWssaIter f c B α (bisectRounds n (worstCaseObj hn f Finset.univ))
        0 (worstCaseObj hn f Finset.univ) ∅ R_rounds).2.2 := by rfl

/-- Under full-ground-set sampling `fun _ _ ↦ Finset.univ` and unit costs `fun _ ↦ 1` with budget
`B = K`, `randomWssaRun` coincides identically with deterministic `ssaRun`. -/
theorem randomWssaRun_univ_const_one_eq_ssaRun {n : ℕ} (hn : 0 < n) (f : Fin n → Finset E → ℝ)
    (K : ℕ) (α : ℝ) :
    randomWssaRun hn f (fun _ ↦ 1) (K : ℝ) α (fun _ _ ↦ Finset.univ) = ssaRun hn f K α := by
  have hstep_eq : ∀ st : ℝ × ℝ × Finset E,
      randomWssaStep f (fun _ ↦ 1) (K : ℝ) α st.1 st.2.1 st.2.2 (fun _ ↦ Finset.univ) =
        ssaStep f K α st := fun st ↦ by
    rw [randomWssaStep_def, ssaStep_def]
    simp only [drgDetRun_def, setCost_const_one]
  have hiter_shift : ∀ (m : ℕ) (st : ℝ × ℝ × Finset E),
      randomWssaIter f (fun _ ↦ 1) (K : ℝ) α m st.1 st.2.1 st.2.2 (fun _ _ ↦ Finset.univ) =
        Nat.iterate (ssaStep f K α) m st := by
    intro m
    induction m with
    | zero => intro st; rfl
    | succ m ih =>
      intro st
      rw [randomWssaIter_succ, hstep_eq st, ih (ssaStep f K α st), Function.iterate_succ_apply]
  have hbot : ∀ m : ℕ, ssaIter hn f K α m =
      Nat.iterate (ssaStep f K α) m (0, worstCaseObj hn f Finset.univ, ∅) := by
    intro m
    induction m with
    | zero => exact ssaIter_zero hn f K α
    | succ m ih =>
      exact (ssaIter_succ hn f K α m).trans
        ((congrArg (ssaStep f K α) ih).trans (Function.iterate_succ_apply' _ _ _).symm)
  rw [randomWssaRun_def, ssaRun_def, hbot,
    ← hiter_shift (bisectRounds n (worstCaseObj hn f Finset.univ))
      (0, worstCaseObj hn f Finset.univ, ∅)]

private lemma randomWssaIter_pathwise {n : ℕ} (hn : 0 < n) (f : Fin n → Finset E → ℝ)
    (c : E → ℝ) (B α : ℝ) :
    ∀ (m : ℕ) (lo hi : ℝ) (S : Finset E) (R_rounds : Fin m → ℕ → Finset E),
      0 ≤ lo → lo ≤ hi → hi ≤ worstCaseObj hn f Finset.univ →
      setCost c S ≤ α * B → lo ≤ worstCaseObj hn f S →
      let out := randomWssaIter f c B α m lo hi S R_rounds
      0 ≤ out.1 ∧ out.1 ≤ out.2.1 ∧ out.2.1 ≤ worstCaseObj hn f Finset.univ ∧
        setCost c out.2.2 ≤ α * B ∧ out.1 ≤ worstCaseObj hn f out.2.2 ∧
        out.2.1 - out.1 = (hi - lo) / (2 : ℝ) ^ m := by
  intro m
  induction m with
  | zero =>
    intro lo hi S _ hlo0 hlohi hhiM hcost hfeas
    exact ⟨hlo0, hlohi, hhiM, hcost, hfeas, by simp⟩
  | succ m ih =>
    intro lo hi S R_rounds hlo0 hlohi hhiM hcost hfeas
    rw [randomWssaIter_succ, randomWssaStep_def]
    set k := (hi + lo) / 2 with hk_def
    have hk_univ : k ≤ avgTruncSetFn f k Finset.univ :=
      (k_le_avgTruncSetFn_iff_le_worstCaseObj hn).mpr (by linarith)
    have hk_Shat : k ≤ worstCaseObj hn f (drgRun (avgTruncSetFn f k) c k (R_rounds 0)) :=
      (k_le_avgTruncSetFn_iff_le_worstCaseObj hn).mp (le_map_drgRun hk_univ (R_rounds 0))
    dsimp only
    split_ifs with hgt <;> dsimp only
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
        ih lo k S (fun i ↦ R_rounds i.succ) hlo0 (by linarith) (by linarith) hcost hfeas
      refine ⟨h1, h2, h3, h4, h5, h6.trans ?_⟩
      rw [show k - lo = (hi - lo) / 2 by dsimp only [k]; ring, div_div, ← pow_succ']
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
        ih k hi (drgRun (avgTruncSetFn f k) c k (R_rounds 0)) (fun i ↦ R_rounds i.succ)
          (by linarith) (by linarith) hhiM (not_lt.mp hgt) hk_Shat
      refine ⟨h1, h2, h3, h4, h5, h6.trans ?_⟩
      rw [show hi - k = (hi - lo) / 2 by dsimp only [k]; ring, div_div, ← pow_succ']

/-- Deterministic pathwise budget bound: whenever `0 ≤ B` and `0 ≤ α`, `randomWssaRun` returns a
subset of cost at most `α * B` for every `R_rounds`. -/
theorem setCost_randomWssaRun_le {n : ℕ} (hn : 0 < n) (f : Fin n → Finset E → ℝ) (c : E → ℝ)
    {B α : ℝ} (hB : 0 ≤ B) (hα : 0 ≤ α)
    (R_rounds : Fin (bisectRounds n (worstCaseObj hn f Finset.univ)) → ℕ → Finset E) :
    setCost c (randomWssaRun hn f c B α R_rounds) ≤ α * B := by
  have hcost_iter : ∀ (m : ℕ) (lo hi : ℝ) (S : Finset E) (R_m : Fin m → ℕ → Finset E),
      setCost c S ≤ α * B →
      setCost c (randomWssaIter f c B α m lo hi S R_m).2.2 ≤ α * B := by
    intro m
    induction m with
    | zero => intro _ _ _ _ hS; exact hS
    | succ m ih =>
      intro lo hi S R_m hS
      rw [randomWssaIter_succ, randomWssaStep_def]; dsimp only
      split_ifs with hgt <;> dsimp only
      · exact ih lo _ S _ hS
      · exact ih _ hi _ _ (not_lt.mp hgt)
  exact hcost_iter _ 0 _ ∅ R_rounds (by rw [setCost_empty]; positivity)

/-- Deterministic pathwise feasibility of `Random-WSSA`: when all objectives vanish on `∅` and are
monotone, `0 ≤ B`, and `0 ≤ α`, every trajectory `R_rounds` produces `setCost c S_hat ≤ α * B` and
`0 ≤ worstCaseObj hn f S_hat`. -/
theorem setCost_and_worstCaseObj_randomWssaRun {n : ℕ} (hn : 0 < n) {f : Fin n → Finset E → ℝ}
    (hf0 : ∀ i, f i ∅ = 0) (hf_mono : ∀ i, Monotone (f i)) (c : E → ℝ) {B α : ℝ}
    (hB : 0 ≤ B) (hα : 0 ≤ α)
    (R_rounds : Fin (bisectRounds n (worstCaseObj hn f Finset.univ)) → ℕ → Finset E) :
    setCost c (randomWssaRun hn f c B α R_rounds) ≤ α * B ∧
      0 ≤ worstCaseObj hn f (randomWssaRun hn f c B α R_rounds) := by
  have hM₀ : 0 ≤ worstCaseObj hn f Finset.univ := worstCaseObj_nonneg hn hf0 hf_mono Finset.univ
  have hp := randomWssaIter_pathwise hn f c B α
    (bisectRounds n (worstCaseObj hn f Finset.univ)) 0 (worstCaseObj hn f Finset.univ) ∅ R_rounds
    le_rfl hM₀ le_rfl (by rw [setCost_empty]; positivity) (by simp [worstCaseObj_empty hn hf0])
  exact ⟨hp.2.2.2.1, hp.1.trans hp.2.2.2.2.1⟩

end RandomWssaAlg

open MeasureTheory

private lemma measurableSet_drgSeq_eq {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [Fintype E] [DecidableEq E] {ℱ : Filtration ℕ mΩ}
    (g : Finset E → ℝ) (c : E → ℝ) (A : ℝ) {R : ℕ → Ω → Finset E}
    (hR : IsAdaptedPoolSeq ℱ R) (t : ℕ) (s : Finset E) :
    MeasurableSet {ω : Ω | drgSeq g c A (fun r ↦ R r ω) t = s} := by
  induction t generalizing s with
  | zero =>
    by_cases hs : (∅ : Finset E) = s
    · rw [show {ω : Ω | drgSeq g c A (fun r ↦ R r ω) 0 = s} = Set.univ by ext ω; simp [hs]]
      exact MeasurableSet.univ
    · rw [show {ω : Ω | drgSeq g c A (fun r ↦ R r ω) 0 = s} = ∅ by ext ω; simp [hs]]
      exact MeasurableSet.empty
  | succ t ih =>
    let pairs := (Finset.univ : Finset (Finset E × Finset E)).filter
      fun p ↦ drgNext g c A p.1 p.2 = s
    have heq : {ω : Ω | drgSeq g c A (fun r ↦ R r ω) (t + 1) = s} =
        ⋃ p ∈ pairs, ({ω : Ω | R t ω = p.1} ∩
          {ω : Ω | drgSeq g c A (fun r ↦ R r ω) t = p.2}) := by
      ext ω
      simp only [drgSeq_succ, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, pairs,
        Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists]
      exact ⟨fun h ↦ ⟨_, _, h, rfl, rfl⟩, fun ⟨a, b, h, ha, hb⟩ ↦ by rw [ha, hb, h]⟩
    rw [heq]
    exact Finset.measurableSet_biUnion _ fun p _ ↦
      (ℱ.le (t + 1) _ (hR t p.1)).inter (ih p.2)

private lemma measurableSet_drgRun_eq {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [Fintype E] [DecidableEq E] {ℱ : Filtration ℕ mΩ}
    (g : Finset E → ℝ) (c : E → ℝ) (A : ℝ) {R : ℕ → Ω → Finset E}
    (hR : IsAdaptedPoolSeq ℱ R) (s : Finset E) :
    MeasurableSet {ω : Ω | drgRun g c A (fun r ↦ R r ω) = s} := by
  have heq : {ω : Ω | drgRun g c A (fun r ↦ R r ω) = s} =
      {ω : Ω | drgSeq g c A (fun r ↦ R r ω) (Fintype.card E) = s} := by
    ext ω; simp [drgRun_def]
  rw [heq]
  exact measurableSet_drgSeq_eq g c A hR (Fintype.card E) s

private noncomputable def wssaStepBranch {E : Type*} (c : E → ℝ) (B α lo hi : ℝ) (S s : Finset E) :
    ℝ × ℝ × Finset E :=
  let k := (hi + lo) / 2
  if α * B < setCost c s then (lo, k, S) else (k, hi, s)

private noncomputable def wssaDrgSlice {Ω E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}
    (f : Fin n → Finset E → ℝ) (c : E → ℝ) (lo hi : ℝ) (R : ℕ → Ω → Finset E)
    (s : Finset E) : Set Ω :=
  let k := (hi + lo) / 2
  {ω₀ : Ω | drgRun (avgTruncSetFn f k) c k (fun t ↦ R t ω₀) = s}

private noncomputable def wssaTailEvent {Ω E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}
    (f : Fin n → Finset E → ℝ) (c : E → ℝ) (B α : ℝ) (R : ℕ → Ω → Finset E)
    (m : ℕ) (lo hi : ℝ) (S : Finset E) (Q : ℝ × ℝ × Finset E → Prop)
    (s : Finset E) : Set (Fin m → Ω) :=
  let nxt := wssaStepBranch c B α lo hi S s
  {ω_t : Fin m → Ω | Q (randomWssaIter f c B α m nxt.1 nxt.2.1 nxt.2.2 (fun p t ↦ R t (ω_t p)))}

private lemma iter_succ_preimage_biUnion_eq {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [Fintype E] [DecidableEq E] {n : ℕ} (f : Fin n → Finset E → ℝ) (c : E → ℝ) (B α : ℝ)
    (R : ℕ → Ω → Finset E) (m : ℕ) (lo hi : ℝ) (S : Finset E)
    (Q : ℝ × ℝ × Finset E → Prop) :
    {ω : Fin (m + 1) → Ω |
      Q (randomWssaIter f c B α (m + 1) lo hi S (fun p t ↦ R t (ω p)))} =
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Ω) 0) ⁻¹'
        (⋃ s ∈ (Finset.univ : Finset (Finset E)),
          wssaDrgSlice f c lo hi R s ×ˢ wssaTailEvent f c B α R m lo hi S Q s) := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Ω) 0
  have he1 : ∀ ω, (e ω).1 = ω 0 := fun _ ↦ rfl
  have he2 : ∀ ω, (e ω).2 = fun i : Fin m ↦ ω i.succ := fun _ ↦ rfl
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_iUnion, Finset.mem_univ,
    exists_true_left, Set.mem_prod, he1, he2, randomWssaIter_succ, randomWssaStep_def,
    wssaDrgSlice, wssaTailEvent, wssaStepBranch]
  exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨s, hs, h⟩ ↦ hs ▸ h⟩

private lemma measurableSet_randomWssaIter_pred {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [Fintype E] [DecidableEq E] {ℱ : Filtration ℕ mΩ} {n : ℕ}
    (f : Fin n → Finset E → ℝ) (c : E → ℝ) (B α : ℝ) {R : ℕ → Ω → Finset E}
    (hR : IsAdaptedPoolSeq ℱ R) :
    ∀ (m : ℕ) (lo hi : ℝ) (S : Finset E) (Q : ℝ × ℝ × Finset E → Prop),
      MeasurableSet {ω : Fin m → Ω |
        Q (randomWssaIter f c B α m lo hi S (fun p t ↦ R t (ω p)))} := by
  intro m
  induction m with
  | zero =>
    intro lo hi S Q
    by_cases hQ : Q (lo, hi, S)
    · rw [show {ω : Fin 0 → Ω | Q (randomWssaIter f c B α 0 lo hi S (fun p t ↦ R t (ω p)))} =
          Set.univ by ext ω; simp [hQ]]
      exact MeasurableSet.univ
    · rw [show {ω : Fin 0 → Ω | Q (randomWssaIter f c B α 0 lo hi S (fun p t ↦ R t (ω p)))} =
          ∅ by ext ω; simp [hQ]]
      exact MeasurableSet.empty
  | succ m ih =>
    intro lo hi S Q
    rw [iter_succ_preimage_biUnion_eq f c B α R m lo hi S Q]
    refine (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Ω) 0).measurable ?_
    exact Finset.measurableSet_biUnion _ fun s _ ↦
      (measurableSet_drgRun_eq (avgTruncSetFn f ((hi + lo) / 2)) c ((hi + lo) / 2) hR s).prod
        (ih (wssaStepBranch c B α lo hi S s).1 (wssaStepBranch c B α lo hi S s).2.1
          (wssaStepBranch c B α lo hi S s).2.2 Q)

private lemma measure_pi_succ_iter_eq_sum {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [Fintype E] [DecidableEq E] (P : Measure Ω) [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {n : ℕ} (f : Fin n → Finset E → ℝ) (c : E → ℝ) (B α : ℝ)
    {R : ℕ → Ω → Finset E} (hR : IsAdaptedPoolSeq ℱ R) (m : ℕ) (lo hi : ℝ) (S : Finset E)
    (OPT : ℝ) :
    Set.PairwiseDisjoint (↑(Finset.univ : Finset (Finset E))) (wssaDrgSlice f c lo hi R) ∧
    (∀ s, MeasurableSet (wssaDrgSlice f c lo hi R s)) ∧
    (Measure.pi (fun _ : Fin (m + 1) ↦ P))
        {ω : Fin (m + 1) → Ω |
          OPT ≤ (randomWssaIter f c B α (m + 1) lo hi S (fun p t ↦ R t (ω p))).2.1} =
      ∑ s : Finset E, P (wssaDrgSlice f c lo hi R s) *
        (Measure.pi (fun _ : Fin m ↦ P))
          (wssaTailEvent f c B α R m lo hi S (fun st ↦ OPT ≤ st.2.1) s) := by
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ P) 0
  let A_set := wssaDrgSlice f c lo hi R
  let T_set := wssaTailEvent f c B α R m lo hi S (fun st ↦ OPT ≤ st.2.1)
  have hA_meas : ∀ s, MeasurableSet (A_set s) :=
    fun s ↦ measurableSet_drgRun_eq (avgTruncSetFn f ((hi + lo) / 2)) c ((hi + lo) / 2) hR s
  have hT_meas : ∀ s, MeasurableSet (T_set s) := fun s ↦
    measurableSet_randomWssaIter_pred f c B α hR m (wssaStepBranch c B α lo hi S s).1
      (wssaStepBranch c B α lo hi S s).2.1 (wssaStepBranch c B α lo hi S s).2.2
      (fun st ↦ OPT ≤ st.2.1)
  have hA_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Finset E))) A_set := by
    intro s₁ _ s₂ _ hne
    dsimp only [Function.onFun, A_set, wssaDrgSlice]; rw [Set.disjoint_left]
    intro _ h1 h2; exact hne (h1.symm.trans h2)
  have hprod_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Finset E)))
      (fun s ↦ A_set s ×ˢ T_set s) := by
    intro s₁ _ s₂ _ hne
    dsimp only [Function.onFun]; rw [Set.disjoint_left]
    rintro ⟨_, _⟩ h1 h2
    exact Set.disjoint_left.mp (hA_disj (Finset.mem_univ s₁) (Finset.mem_univ s₂) hne) h1.1 h2.1
  let U := ⋃ s ∈ (Finset.univ : Finset (Finset E)), A_set s ×ˢ T_set s
  have hU_meas : MeasurableSet U :=
    Finset.measurableSet_biUnion _ fun s _ ↦ (hA_meas s).prod (hT_meas s)
  refine ⟨hA_disj, hA_meas, ?_⟩
  rw [iter_succ_preimage_biUnion_eq f c B α R m lo hi S (fun st ↦ OPT ≤ st.2.1),
    hmp.measure_preimage hU_meas.nullMeasurableSet,
    measure_biUnion_finset hprod_disj (fun s _ ↦ (hA_meas s).prod (hT_meas s))]
  exact Finset.sum_congr rfl fun s _ ↦ Measure.prod_prod (A_set s) (T_set s)

/-- **Product-measure `(1 - δ) ^ m` adaptive midpoint bisection bound**: along `m` rounds from any
dyadic subinterval `(lo, hi) = (a / 2^q * M₀, (a + 1) / 2^q * M₀)` (`q + m ≤ P`, `a < 2 ^ q`)
containing `OPT ≤ hi`, if every reachable midpoint `k ∈ bisectQuerySet n M₀` with `k < OPT` has
single-round DRG budget-feasibility probability at least `1 - δ` (`0 ≤ δ ≤ 1`), then the `m`-fold
product probability of `OPT ≤ (randomWssaIter ...).2.1` is at least `(1 - δ) ^ m`. -/
theorem measureReal_pi_le_randomWssaIter_hi {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [Fintype E] [DecidableEq E] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {n : ℕ} (f : Fin n → Finset E → ℝ) (c : E → ℝ)
    {B α M₀ OPT δ : ℝ} {R : ℕ → Ω → Finset E}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hR : IsAdaptedPoolSeq ℱ R)
    (hsingle : ∀ k ∈ bisectQuerySet n M₀, k < OPT →
      1 - δ ≤ P.real {ω₀ : Ω | setCost c (drgRun (avgTruncSetFn f k) c k (fun t ↦ R t ω₀)) ≤
        α * B}) :
    ∀ (m q a : ℕ) (lo hi : ℝ) (S : Finset E),
      q + m ≤ bisectRounds n M₀ →
      a < 2 ^ q →
      lo = (a : ℝ) / (2 : ℝ) ^ q * M₀ →
      hi = ((a : ℝ) + 1) / (2 : ℝ) ^ q * M₀ →
      OPT ≤ hi →
      (1 - δ) ^ m ≤ (Measure.pi (fun _ : Fin m ↦ P)).real
        {ω : Fin m → Ω |
          OPT ≤ (randomWssaIter f c B α m lo hi S (fun p t ↦ R t (ω p))).2.1} := by
  have h1δ_nonneg : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1
  have h1δ_le1 : 1 - δ ≤ 1 := sub_le_self 1 hδ0
  intro m
  induction m with
  | zero =>
    intro q a lo hi S _ _ _ _ hOPT
    have huniv : {ω : Fin 0 → Ω |
        OPT ≤ (randomWssaIter f c B α 0 lo hi S (fun p t ↦ R t (ω p))).2.1} = Set.univ := by
      ext ω; simp [hOPT]
    rw [pow_zero, huniv, measureReal_def, measure_univ, ENNReal.toReal_one]
  | succ m ih =>
    intro q a lo hi S hqm ha hlo hhi hOPT
    let P_m := Measure.pi (fun _ : Fin m ↦ P)
    let P_succ := Measure.pi (fun _ : Fin (m + 1) ↦ P)
    let k := (hi + lo) / 2
    have hk_eq : k = (2 * (a : ℝ) + 1) / (2 : ℝ) ^ (q + 1) * M₀ := by
      dsimp only [k]; rw [hlo, hhi, pow_succ]; ring
    have hk_mem : k ∈ bisectQuerySet n M₀ :=
      mem_bisectQuerySet_iff.mpr ⟨q, by omega, a, ha, hk_eq.symm⟩
    let A_set := wssaDrgSlice f c lo hi R
    let T_set := wssaTailEvent f c B α R m lo hi S (fun st ↦ OPT ≤ st.2.1)
    obtain ⟨hA_disj, hA_meas, hmeas_sum⟩ :=
      measure_pi_succ_iter_eq_sum P f c B α hR m lo hi S OPT
    have hqm' : (q + 1) + m ≤ bisectRounds n M₀ := by omega
    have hlo_branch : lo = ((2 * a : ℕ) : ℝ) / (2 : ℝ) ^ (q + 1) * M₀ ∧
        k = (((2 * a : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (q + 1) * M₀ := by
      refine ⟨?_, ?_⟩
      · rw [hlo, Nat.cast_mul, Nat.cast_ofNat, pow_succ]; ring
      · rw [hk_eq, Nat.cast_mul, Nat.cast_ofNat]
    have hhi_branch : k = ((2 * a + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (q + 1) * M₀ ∧
        hi = (((2 * a + 1 : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (q + 1) * M₀ := by
      refine ⟨?_, ?_⟩
      · rw [hk_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      · rw [hhi, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, pow_succ]; ring
    have hT_ge_of_hi : ∀ s : Finset E, OPT ≤ (wssaStepBranch c B α lo hi S s).2.1 →
        ENNReal.ofReal ((1 - δ) ^ m) ≤ P_m (T_set s) := fun s hOs ↦ by
      have hreal : (1 - δ) ^ m ≤ P_m.real (T_set s) := by
        dsimp only [wssaStepBranch, T_set, wssaTailEvent] at hOs ⊢
        split_ifs at hOs ⊢ with hgt
        · exact ih (q + 1) (2 * a) lo k S hqm' (by rw [pow_succ']; omega)
            hlo_branch.1 hlo_branch.2 hOs
        · exact ih (q + 1) (2 * a + 1) k hi s hqm' (by rw [pow_succ']; omega)
            hhi_branch.1 hhi_branch.2 hOs
      rw [measureReal_def] at hreal
      exact (ENNReal.ofReal_le_ofReal hreal).trans_eq (ENNReal.ofReal_toReal (measure_ne_top _ _))
    have hmain_enn : ENNReal.ofReal ((1 - δ) ^ (m + 1)) ≤
        P_succ {ω : Fin (m + 1) → Ω |
          OPT ≤ (randomWssaIter f c B α (m + 1) lo hi S (fun p t ↦ R t (ω p))).2.1} := by
      rw [hmeas_sum, pow_succ', ENNReal.ofReal_mul h1δ_nonneg]
      rcases le_or_gt OPT k with hOPT_le_k | hk_lt_OPT
      · have hall : ∀ s : Finset E, ENNReal.ofReal ((1 - δ) ^ m) ≤ P_m (T_set s) := fun s ↦
          hT_ge_of_hi s (by
            dsimp only [wssaStepBranch]; split_ifs <;> [exact hOPT_le_k; exact hOPT])
        have hsumA : ∑ s : Finset E, P (A_set s) = 1 := by
          rw [← measure_biUnion_finset hA_disj (fun s _ ↦ hA_meas s)]
          have hu : (⋃ s ∈ (Finset.univ : Finset (Finset E)), A_set s) = Set.univ := by
            ext ω₀; simp [A_set, wssaDrgSlice]
          rw [hu, measure_univ]
        calc ENNReal.ofReal (1 - δ) * ENNReal.ofReal ((1 - δ) ^ m)
            ≤ 1 * ENNReal.ofReal ((1 - δ) ^ m) :=
              mul_le_mul_of_nonneg_right
                ((ENNReal.ofReal_le_ofReal h1δ_le1).trans_eq ENNReal.ofReal_one) zero_le
          _ = (∑ s : Finset E, P (A_set s)) * ENNReal.ofReal ((1 - δ) ^ m) := by rw [hsumA]
          _ = ∑ s : Finset E, P (A_set s) * ENNReal.ofReal ((1 - δ) ^ m) := Finset.sum_mul _ _ _
          _ ≤ ∑ s : Finset E, P (A_set s) * P_m (T_set s) :=
              Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hall s) zero_le
      · let Feas := (Finset.univ : Finset (Finset E)).filter (fun s ↦ setCost c s ≤ α * B)
        have hFeas_T : ∀ s ∈ Feas, ENNReal.ofReal ((1 - δ) ^ m) ≤ P_m (T_set s) := fun s hs ↦ by
          have hle : ¬ (α * B < setCost c s) := not_lt.mpr (Finset.mem_filter.mp hs).2
          exact hT_ge_of_hi s (by
            dsimp only [wssaStepBranch]
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle]; exact hOPT)
        have hFeas_union : (⋃ s ∈ Feas, A_set s) =
            {ω₀ : Ω | setCost c (drgRun (avgTruncSetFn f k) c k (fun t ↦ R t ω₀)) ≤ α * B} := by
          ext ω₀
          simp [Feas, A_set, wssaDrgSlice, k]
        have hFeas_prob : ENNReal.ofReal (1 - δ) ≤ ∑ s ∈ Feas, P (A_set s) := by
          have hs1 := hsingle k hk_mem hk_lt_OPT
          rw [measureReal_def, ← hFeas_union] at hs1
          have h1 := (ENNReal.ofReal_le_ofReal hs1).trans_eq
            (ENNReal.ofReal_toReal (measure_ne_top _ _))
          rwa [measure_biUnion_finset (hA_disj.subset (Finset.subset_univ Feas))
            (fun s _ ↦ hA_meas s)] at h1
        calc ENNReal.ofReal (1 - δ) * ENNReal.ofReal ((1 - δ) ^ m)
            ≤ (∑ s ∈ Feas, P (A_set s)) * ENNReal.ofReal ((1 - δ) ^ m) :=
              mul_le_mul_of_nonneg_right hFeas_prob zero_le
          _ = ∑ s ∈ Feas, P (A_set s) * ENNReal.ofReal ((1 - δ) ^ m) := Finset.sum_mul _ _ _
          _ ≤ ∑ s ∈ Feas, P (A_set s) * P_m (T_set s) :=
              Finset.sum_le_sum fun s hs ↦ mul_le_mul_of_nonneg_left (hFeas_T s hs) zero_le
          _ ≤ ∑ s : Finset E, P (A_set s) * P_m (T_set s) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ ↦ zero_le
    rw [measureReal_def]
    exact (ENNReal.toReal_ofReal (pow_nonneg h1δ_nonneg (m + 1))).symm.trans_le
      (ENNReal.toReal_mono (measure_ne_top _ _) hmain_enn)

/-- **Multi-round product-measure guarantee for `Random-WSSA`**: whenever every reachable midpoint
`k ∈ bisectQuerySet n (worstCaseObj hn f Finset.univ)` strictly below `robustBudgetOpt hn f c hB`
achieves single-round DRG budget feasibility `setCost c S_drg ≤ α * B` with probability at least
`1 - δ`, the `P`-round product probability that `randomWssaRun` achieves both
`setCost c S_hat ≤ α * B` and `robustBudgetOpt hn f c hB - 1 / n < worstCaseObj hn f S_hat` is at
least `(1 - δ) ^ P`. -/
theorem measureReal_pi_randomWssaRun_of_single_round {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [Fintype E] [DecidableEq E] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {n : ℕ} (hn : 0 < n) {f : Fin n → Finset E → ℝ}
    (hf0 : ∀ i, f i ∅ = 0) (hf_mono : ∀ i, Monotone (f i)) {c : E → ℝ} {B α δ : ℝ}
    (hB : 0 ≤ B) (hα : 0 ≤ α) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {R : ℕ → Ω → Finset E} (hR : IsAdaptedPoolSeq ℱ R)
    (hsingle : ∀ k ∈ bisectQuerySet n (worstCaseObj hn f Finset.univ),
      k < robustBudgetOpt hn f c hB →
      1 - δ ≤ P.real {ω₀ : Ω | setCost c (drgRun (avgTruncSetFn f k) c k (fun t ↦ R t ω₀)) ≤
        α * B}) :
    let P_rounds := bisectRounds n (worstCaseObj hn f Finset.univ)
    let P_pi := Measure.pi (fun _ : Fin P_rounds ↦ P)
    (1 - δ) ^ P_rounds ≤ P_pi.real {ω : Fin P_rounds → Ω |
      let S_hat := randomWssaRun hn f c B α (fun p t ↦ R t (ω p))
      setCost c S_hat ≤ α * B ∧
        robustBudgetOpt hn f c hB - 1 / (n : ℝ) < worstCaseObj hn f S_hat} := by
  let M₀ := worstCaseObj hn f Finset.univ
  let P_rounds := bisectRounds n M₀
  have hM₀ : 0 ≤ M₀ := worstCaseObj_nonneg hn hf0 hf_mono Finset.univ
  have hOPT_le : robustBudgetOpt hn f c hB ≤ M₀ :=
    robustBudgetOpt_le_worstCaseObj_univ hn hf_mono c hB
  have hbase := measureReal_pi_le_randomWssaIter_hi (P := P) f c hδ0 hδ1 hR hsingle
    P_rounds 0 0 0 M₀ ∅ (by simp [P_rounds, M₀]) (by decide) (by simp) (by simp [M₀]) hOPT_le
  refine hbase.trans (measureReal_mono fun ω hω ↦ ?_)
  dsimp only [Set.mem_ofPred_eq] at hω ⊢
  have hp := randomWssaIter_pathwise hn f c B α P_rounds 0 M₀ ∅ (fun p t ↦ R t (ω p))
    le_rfl hM₀ le_rfl (by rw [setCost_empty]; positivity) (by simp [worstCaseObj_empty hn hf0])
  obtain ⟨_, _, _, hcost_f, hlo_f, hgap_f⟩ := hp
  have hgap_lt : (randomWssaIter f c B α P_rounds 0 M₀ ∅ (fun p t ↦ R t (ω p))).2.1 -
      (randomWssaIter f c B α P_rounds 0 M₀ ∅ (fun p t ↦ R t (ω p))).1 < 1 / (n : ℝ) := by
    rw [hgap_f, sub_zero]; exact div_two_pow_bisectRounds_lt hn M₀
  exact ⟨hcost_f, by rw [randomWssaRun_def]; linarith⟩

private lemma single_round_cost_le_of_drg_ratio {E : Type*} [Fintype E] [DecidableEq E]
    {n : ℕ} (hn : 0 < n) {f : Fin n → Finset E → ℝ} (hf : ∀ i, IsWeakSubmodular (f i))
    (hf0 : ∀ i, f i ∅ = 0) {c : E → ℝ} (hc : ∀ j, 0 < c j) {k W μ B V α : ℝ}
    {S_opt : Finset E} {R_round : ℕ → Finset E}
    (hk_mem : k ∈ bisectQuerySet n (worstCaseObj hn f Finset.univ))
    (hW1 : 1 ≤ W) (hμ0 : 0 < μ) (hS_opt_B : setCost c S_opt ≤ B)
    (hk_opt : k ≤ avgTruncSetFn f k S_opt)
    (hα : 0 < B → 0 < maxObjSingletonVal hn f →
      (W / μ) * (1 + ((Fintype.card E : ℝ) - 1) * Real.log W +
        Real.log (maxObjSingletonVal hn f / bisectMinPosGain hn f)) +
        1 / (μ * B) * V ≤ α)
    (hratio : setCost c (drgRun (avgTruncSetFn f k) c k R_round) / setCost c S_opt ≤
      (W / μ) * (1 + ((drgSteps (avgTruncSetFn f k) c k R_round : ℝ) - 1) * Real.log W +
        Real.log (maxSingletonVal (avgTruncSetFn f k) /
          drgMinPosGain (avgTruncSetFn f k) c k R_round)) +
        1 / (μ * setCost c S_opt) * V) :
    setCost c (drgRun (avgTruncSetFn f k) c k R_round) ≤ α * B := by
  obtain ⟨_, hk_pos, _⟩ := pos_and_lt_of_mem_bisectQuerySet hn hk_mem
  set g := avgTruncSetFn f k
  have hg : IsWeakSubmodular g := isWeakSubmodular_avgTruncSetFn hf k
  have hg0 : g ∅ = 0 := avgTruncSetFn_empty hf0 hk_pos.le
  have hSne : S_opt.Nonempty := by
    rcases S_opt.eq_empty_or_nonempty with rfl | hne
    · rw [hg0] at hk_opt; linarith
    · exact hne
  have hc_opt_pos : 0 < setCost c S_opt := by
    rw [setCost_def]; exact Finset.sum_pos (fun j _ ↦ hc j) hSne
  have hB_pos : 0 < B := hc_opt_pos.trans_le hS_opt_B
  have hcard_pos : 1 ≤ Fintype.card E := Fintype.card_pos_iff.mpr ⟨hSne.choose⟩
  have hL_pos : 0 < drgSteps g c k R_round := by
    rw [lt_drgSteps_iff, drgSeq_zero, hg0]
    exact ⟨hk_pos, ⟨hSne.choose, by simp⟩⟩
  have hex_j : ∃ j ∈ S_opt, 0 < g {j} := by
    by_contra! hall0
    have hsum0 : ∑ j ∈ S_opt, g {j} ≤ 0 := Finset.sum_nonpos hall0
    linarith [hk_opt, (hg.le_weakSubmodularityConst_mul_sum_singleton hg0 S_opt).trans
      (mul_nonpos_of_nonneg_of_nonpos (weakSubmodularityConst_nonneg g) hsum0)]
  obtain ⟨j₀, _, hj₀_pos⟩ := hex_j
  have hMg_pos : 0 < maxSingletonVal g := hj₀_pos.trans_le (singleton_le_maxSingletonVal g j₀)
  have hMg_le : maxSingletonVal g ≤ maxObjSingletonVal hn f :=
    maxSingletonVal_avgTruncSetFn_le hn f k
  have hM_pos : 0 < maxObjSingletonVal hn f := hMg_pos.trans_le hMg_le
  have hm_pos : 0 < bisectMinPosGain hn f := bisectMinPosGain_pos hn f
  have hdm_pos : 0 < drgMinPosGain g c k R_round := drgMinPosGain_pos g c k R_round
  have hm_le_dm : bisectMinPosGain hn f ≤ drgMinPosGain g c k R_round :=
    bisectMinPosGain_le_drgMinPosGain hn hf hk_mem hL_pos
  have hm_le_M : bisectMinPosGain hn f ≤ maxObjSingletonVal hn f := by
    have hm_j₀ : bisectMinPosGain hn f ≤ marginalReturn g j₀ ∅ :=
      bisectMinPosGain_le_marginalReturn hn hk_mem ∅ j₀
        (by rwa [marginalReturn_empty_of_map_empty hg0])
    rw [marginalReturn_empty_of_map_empty hg0] at hm_j₀
    exact hm_j₀.trans ((singleton_le_maxSingletonVal g j₀).trans hMg_le)
  have hdiv_le : maxSingletonVal g / drgMinPosGain g c k R_round ≤
      maxObjSingletonVal hn f / bisectMinPosGain hn f :=
    (div_le_div_of_nonneg_right hMg_le hdm_pos.le).trans
      (div_le_div_of_nonneg_left hM_pos.le hm_pos hm_le_dm)
  have hlog_le : Real.log (maxSingletonVal g / drgMinPosGain g c k R_round) ≤
      Real.log (maxObjSingletonVal hn f / bisectMinPosGain hn f) :=
    Real.log_le_log (div_pos hMg_pos hdm_pos) hdiv_le
  have hL_le : ((drgSteps g c k R_round : ℝ) - 1) * Real.log W ≤
      ((Fintype.card E : ℝ) - 1) * Real.log W :=
    mul_le_mul_of_nonneg_right
      (sub_le_sub_right (Nat.cast_le.mpr (drgSteps_le_card g c k R_round)) 1)
      (Real.log_nonneg hW1)
  let A_coeff := (W / μ) * (1 + ((Fintype.card E : ℝ) - 1) * Real.log W +
    Real.log (maxObjSingletonVal hn f / bisectMinPosGain hn f))
  have hWμ_nonneg : 0 ≤ W / μ := div_nonneg (zero_le_one.trans hW1) hμ0.le
  have hA_nonneg : 0 ≤ A_coeff := by
    refine mul_nonneg hWμ_nonneg ?_
    have h1 : 0 ≤ ((Fintype.card E : ℝ) - 1) * Real.log W :=
      mul_nonneg (sub_nonneg.mpr (Nat.one_le_cast.mpr hcard_pos)) (Real.log_nonneg hW1)
    have h2 : 0 ≤ Real.log (maxObjSingletonVal hn f / bisectMinPosGain hn f) :=
      Real.log_nonneg ((one_le_div hm_pos).mpr hm_le_M)
    linarith
  have hratio' : setCost c (drgRun g c k R_round) / setCost c S_opt ≤
      A_coeff + 1 / (μ * setCost c S_opt) * V := by
    refine hratio.trans (add_le_add_left ?_ _)
    exact mul_le_mul_of_nonneg_left (by linarith) hWμ_nonneg
  have hcost1 := (div_le_iff₀ hc_opt_pos).mp hratio'
  calc setCost c (drgRun g c k R_round)
      ≤ (A_coeff + 1 / (μ * setCost c S_opt) * V) * setCost c S_opt := hcost1
    _ = A_coeff * setCost c S_opt + V / μ := by
        rw [add_mul]; congr 1; field_simp [hμ0.ne', hc_opt_pos.ne']
    _ ≤ A_coeff * B + V / μ := add_le_add_left (mul_le_mul_of_nonneg_left hS_opt_B hA_nonneg) _
    _ = (A_coeff + 1 / (μ * B) * V) * B := by
        rw [add_mul]; congr 1; field_simp [hμ0.ne', hB_pos.ne']
    _ ≤ α * B := mul_le_mul_of_nonneg_right (hα hB_pos hM_pos) hB_pos.le

/-- **Repaired High-Probability Guarantee for `Random-WSSA` (Uniform Selection Costs)**: for `n > 0`
normalized weak-submodular objectives `f` with `weakSubmodularityConst (f i) ≤ W` (`1 ≤ W`),
uniform positive selection costs `c = fun _ ↦ c₀` (`0 < c₀`), budget `0 ≤ B`, adapted pool sequence
`R`, conditional step-efficiency drift `μ ∈ (0, 1]` at every reachable midpoint
`k ∈ bisectQuerySet n (worstCaseObj hn f Finset.univ)`, confidence parameter `0 < δ < 1`, and
relaxation factor `1 ≤ α` bounded below via `setCostSq c Finset.univ`, `Random-WSSA` achieves
`setCost c S_hat ≤ α * B` and `robustBudgetOpt hn f c hB - 1 / n < worstCaseObj hn f S_hat` with
product probability at least `(1 - δ) ^ P`. -/
theorem measureReal_randomWssaRun_const_cost_ge {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [Fintype E] [DecidableEq E] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {n : ℕ} (hn : 0 < n) {f : Fin n → Finset E → ℝ}
    {c₀ B W μ δ α : ℝ} {R : ℕ → Ω → Finset E}
    (hf : ∀ i, IsWeakSubmodular (f i)) (hf0 : ∀ i, f i ∅ = 0)
    (hW1 : 1 ≤ W) (hW : ∀ i, weakSubmodularityConst (f i) ≤ W)
    (hc₀ : 0 < c₀) (hB : 0 ≤ B) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hR : IsAdaptedPoolSeq ℱ R)
    (hdrift : ∀ k ∈ bisectQuerySet n (worstCaseObj hn f Finset.univ),
      ∀ t < Fintype.card E, ∀ᵐ ω ∂P,
        t < drgSteps (avgTruncSetFn f k) (fun _ ↦ c₀) k (fun s ↦ R s ω) →
        μ ≤ P[fun ω' ↦ drgStepEff (avgTruncSetFn f k) (fun _ ↦ c₀) k
          (fun s ↦ R s ω') t | ℱ t] ω)
    (hα1 : 1 ≤ α)
    (hα : 0 < B → 0 < maxObjSingletonVal hn f →
      (W / μ) * (1 + ((Fintype.card E : ℝ) - 1) * Real.log W +
        Real.log (maxObjSingletonVal hn f / bisectMinPosGain hn f)) +
        1 / (μ * B) *
          Real.sqrt (1 / 2 * Real.log (1 / δ) * setCostSq (fun _ : E ↦ c₀) Finset.univ) ≤ α) :
    let P_rounds := bisectRounds n (worstCaseObj hn f Finset.univ)
    let P_pi := Measure.pi (fun _ : Fin P_rounds ↦ P)
    let c : E → ℝ := fun _ ↦ c₀
    (1 - δ) ^ P_rounds ≤ P_pi.real {ω : Fin P_rounds → Ω |
      let S_hat := randomWssaRun hn f c B α (fun p t ↦ R t (ω p))
      setCost c S_hat ≤ α * B ∧
        robustBudgetOpt hn f c hB - 1 / (n : ℝ) < worstCaseObj hn f S_hat} := by
  let c : E → ℝ := fun _ ↦ c₀
  obtain ⟨S_opt, hS_opt_B, hS_opt_eq⟩ :=
    exists_setCost_le_and_worstCaseObj_eq_robustBudgetOpt hn f c hB
  refine measureReal_pi_randomWssaRun_of_single_round hn hf0 (fun i ↦ (hf i).monotone) hB
    (zero_le_one.trans hα1) hδ0.le hδ1.le hR fun k hk_mem hk_lt ↦ ?_
  obtain ⟨_, hk_pos, _⟩ := pos_and_lt_of_mem_bisectQuerySet hn hk_mem
  have hk_opt : k ≤ avgTruncSetFn f k S_opt :=
    (k_le_avgTruncSetFn_iff_le_worstCaseObj hn).mpr (hk_lt.le.trans_eq hS_opt_eq.symm)
  have hdrg := measureReal_drgRun_const_cost_ge (P := P) (ℱ := ℱ)
    (isWeakSubmodular_avgTruncSetFn hf k) (avgTruncSetFn_empty hf0 hk_pos.le)
    (avgTruncSetFn_le hn f k) hk_pos hW1 (weakSubmodularityConst_avgTruncSetFn_le hf hW1 hW k)
    hc₀ hk_opt hμ0 hμ1 hδ0 hδ1 hR (hdrift k hk_mem)
  refine hdrg.trans (measureReal_mono fun ω₀ hω₀ ↦ ?_)
  exact single_round_cost_le_of_drg_ratio hn hf hf0 (fun _ ↦ hc₀) hk_mem hW1 hμ0
    hS_opt_B hk_opt hα hω₀.2

/-- **Repaired High-Probability Guarantee for `Random-WSSA` (General Non-Uniform Positive Costs)**:
for arbitrary positive selection costs `c : E → ℝ` (`∀ j, 0 < c j`), under conditional cost-weighted
step-efficiency drift at every reachable midpoint in
`bisectQuerySet n (worstCaseObj hn f Finset.univ)` and relaxation factor `1 ≤ α` bounded below via
`maxCost c * √(|E| / 2 * log (1 / δ))`, `Random-WSSA` achieves `setCost c S_hat ≤ α * B` and
`robustBudgetOpt hn f c hB - 1 / n < worstCaseObj hn f S_hat` with product probability at least
`(1 - δ) ^ P`. -/
theorem measureReal_randomWssaRun_cost_ge {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [Fintype E] [DecidableEq E] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {n : ℕ} (hn : 0 < n) {f : Fin n → Finset E → ℝ}
    {c : E → ℝ} {B W μ δ α : ℝ} {R : ℕ → Ω → Finset E}
    (hf : ∀ i, IsWeakSubmodular (f i)) (hf0 : ∀ i, f i ∅ = 0)
    (hW1 : 1 ≤ W) (hW : ∀ i, weakSubmodularityConst (f i) ≤ W)
    (hc : ∀ j, 0 < c j) (hB : 0 ≤ B) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hR : IsAdaptedPoolSeq ℱ R)
    (hdrift : ∀ k ∈ bisectQuerySet n (worstCaseObj hn f Finset.univ),
      ∀ t < Fintype.card E, ∀ hE : Nonempty E, ∀ᵐ ω ∂P,
        t < drgSteps (avgTruncSetFn f k) c k (fun s ↦ R s ω) →
        0 ≤ P[fun ω' ↦ c (@drgChoice E _ _ hE (avgTruncSetFn f k) c k (fun s ↦ R s ω') t) *
          (drgStepEff (avgTruncSetFn f k) c k (fun s ↦ R s ω') t - μ) | ℱ t] ω)
    (hα1 : 1 ≤ α)
    (hα : 0 < B → 0 < maxObjSingletonVal hn f →
      (W / μ) * (1 + ((Fintype.card E : ℝ) - 1) * Real.log W +
        Real.log (maxObjSingletonVal hn f / bisectMinPosGain hn f)) +
        1 / (μ * B) * maxCost c *
          Real.sqrt ((Fintype.card E : ℝ) / 2 * Real.log (1 / δ)) ≤ α) :
    let P_rounds := bisectRounds n (worstCaseObj hn f Finset.univ)
    let P_pi := Measure.pi (fun _ : Fin P_rounds ↦ P)
    (1 - δ) ^ P_rounds ≤ P_pi.real {ω : Fin P_rounds → Ω |
      let S_hat := randomWssaRun hn f c B α (fun p t ↦ R t (ω p))
      setCost c S_hat ≤ α * B ∧
        robustBudgetOpt hn f c hB - 1 / (n : ℝ) < worstCaseObj hn f S_hat} := by
  obtain ⟨S_opt, hS_opt_B, hS_opt_eq⟩ :=
    exists_setCost_le_and_worstCaseObj_eq_robustBudgetOpt hn f c hB
  refine measureReal_pi_randomWssaRun_of_single_round hn hf0 (fun i ↦ (hf i).monotone) hB
    (zero_le_one.trans hα1) hδ0.le hδ1.le hR fun k hk_mem hk_lt ↦ ?_
  obtain ⟨_, hk_pos, _⟩ := pos_and_lt_of_mem_bisectQuerySet hn hk_mem
  have hk_opt : k ≤ avgTruncSetFn f k S_opt :=
    (k_le_avgTruncSetFn_iff_le_worstCaseObj hn).mpr (hk_lt.le.trans_eq hS_opt_eq.symm)
  have hdrg := measureReal_drgRun_cost_ge (P := P) (ℱ := ℱ)
    (isWeakSubmodular_avgTruncSetFn hf k) (avgTruncSetFn_empty hf0 hk_pos.le)
    (avgTruncSetFn_le hn f k) hk_pos hW1 (weakSubmodularityConst_avgTruncSetFn_le hf hW1 hW k)
    hc hk_opt hμ0 hμ1 hδ0 hδ1 hR (hdrift k hk_mem)
  let V := maxCost c * Real.sqrt ((Fintype.card E : ℝ) / 2 * Real.log (1 / δ))
  refine hdrg.trans (measureReal_mono fun ω₀ hω₀ ↦ ?_)
  have hratio : setCost c (drgRun (avgTruncSetFn f k) c k (fun s ↦ R s ω₀)) / setCost c S_opt ≤
      (W / μ) * (1 + ((drgSteps (avgTruncSetFn f k) c k (fun s ↦ R s ω₀) : ℝ) - 1) * Real.log W +
        Real.log (maxSingletonVal (avgTruncSetFn f k) /
          drgMinPosGain (avgTruncSetFn f k) c k (fun s ↦ R s ω₀))) +
        1 / (μ * setCost c S_opt) * V := by
    convert hω₀.2 using 2; dsimp only [V]; ring
  exact single_round_cost_le_of_drg_ratio hn hf hf0 hc hk_mem hW1 hμ0 hS_opt_B hk_opt
    (fun hBp hMp ↦ by convert hα hBp hMp using 2; dsimp only [V]; ring) hratio


/-- **Direct `maxObjWsc` high-probability guarantee for `Random-WSSA` (uniform costs)**:
eliminates any auxiliary upper-bound parameter `W` by using the canonical family bound
`W = maxObjWsc hn f = max 1 (max_i w_{f^i})`. -/
theorem measureReal_randomWssaRun_const_cost_wsc_ge {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [Fintype E] [DecidableEq E] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {n : ℕ} (hn : 0 < n) {f : Fin n → Finset E → ℝ}
    {c₀ B μ δ α : ℝ} {R : ℕ → Ω → Finset E}
    (hf : ∀ i, IsWeakSubmodular (f i)) (hf0 : ∀ i, f i ∅ = 0)
    (hc₀ : 0 < c₀) (hB : 0 ≤ B) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hR : IsAdaptedPoolSeq ℱ R)
    (hdrift : ∀ k ∈ bisectQuerySet n (worstCaseObj hn f Finset.univ),
      ∀ t < Fintype.card E, ∀ᵐ ω ∂P,
        t < drgSteps (avgTruncSetFn f k) (fun _ ↦ c₀) k (fun s ↦ R s ω) →
        μ ≤ P[fun ω' ↦ drgStepEff (avgTruncSetFn f k) (fun _ ↦ c₀) k
          (fun s ↦ R s ω') t | ℱ t] ω)
    (hα1 : 1 ≤ α)
    (hα : 0 < B → 0 < maxObjSingletonVal hn f →
      let W := maxObjWsc hn f
      (W / μ) * (1 + ((Fintype.card E : ℝ) - 1) * Real.log W +
        Real.log (maxObjSingletonVal hn f / bisectMinPosGain hn f)) +
        1 / (μ * B) *
          Real.sqrt (1 / 2 * Real.log (1 / δ) * setCostSq (fun _ : E ↦ c₀) Finset.univ) ≤ α) :
    let P_rounds := bisectRounds n (worstCaseObj hn f Finset.univ)
    let P_pi := Measure.pi (fun _ : Fin P_rounds ↦ P)
    let c : E → ℝ := fun _ ↦ c₀
    (1 - δ) ^ P_rounds ≤ P_pi.real {ω : Fin P_rounds → Ω |
      let S_hat := randomWssaRun hn f c B α (fun p t ↦ R t (ω p))
      setCost c S_hat ≤ α * B ∧
        robustBudgetOpt hn f c hB - 1 / (n : ℝ) < worstCaseObj hn f S_hat} :=
  measureReal_randomWssaRun_const_cost_ge hn hf hf0 (one_le_maxObjWsc hn f)
    (weakSubmodularityConst_le_maxObjWsc hn f) hc₀ hB hμ0 hμ1 hδ0 hδ1 hR hdrift hα1 hα

/-- **Direct `maxObjWsc` high-probability guarantee for `Random-WSSA` (general positive costs)**:
eliminates any auxiliary upper-bound parameter `W` by using `W = maxObjWsc hn f`. -/
theorem measureReal_randomWssaRun_cost_wsc_ge {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [Fintype E] [DecidableEq E] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {n : ℕ} (hn : 0 < n) {f : Fin n → Finset E → ℝ}
    {c : E → ℝ} {B μ δ α : ℝ} {R : ℕ → Ω → Finset E}
    (hf : ∀ i, IsWeakSubmodular (f i)) (hf0 : ∀ i, f i ∅ = 0)
    (hc : ∀ j, 0 < c j) (hB : 0 ≤ B) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hR : IsAdaptedPoolSeq ℱ R)
    (hdrift : ∀ k ∈ bisectQuerySet n (worstCaseObj hn f Finset.univ),
      ∀ t < Fintype.card E, ∀ hE : Nonempty E, ∀ᵐ ω ∂P,
        t < drgSteps (avgTruncSetFn f k) c k (fun s ↦ R s ω) →
        0 ≤ P[fun ω' ↦ c (@drgChoice E _ _ hE (avgTruncSetFn f k) c k (fun s ↦ R s ω') t) *
          (drgStepEff (avgTruncSetFn f k) c k (fun s ↦ R s ω') t - μ) | ℱ t] ω)
    (hα1 : 1 ≤ α)
    (hα : 0 < B → 0 < maxObjSingletonVal hn f →
      let W := maxObjWsc hn f
      (W / μ) * (1 + ((Fintype.card E : ℝ) - 1) * Real.log W +
        Real.log (maxObjSingletonVal hn f / bisectMinPosGain hn f)) +
        1 / (μ * B) * maxCost c *
          Real.sqrt ((Fintype.card E : ℝ) / 2 * Real.log (1 / δ)) ≤ α) :
    (1 - δ) ^ bisectRounds n (worstCaseObj hn f Finset.univ) ≤
      (Measure.pi (fun _ : Fin (bisectRounds n (worstCaseObj hn f Finset.univ)) ↦ P)).real
        {ω | setCost c (randomWssaRun hn f c B α (fun p t ↦ R t (ω p))) ≤ α * B ∧
          robustBudgetOpt hn f c hB - 1 / (n : ℝ) <
            worstCaseObj hn f (randomWssaRun hn f c B α (fun p t ↦ R t (ω p)))} :=
  measureReal_randomWssaRun_cost_ge hn hf hf0 (one_le_maxObjWsc hn f)
    (weakSubmodularityConst_le_maxObjWsc hn f) hc hB hμ0 hμ1 hδ0 hδ1 hR hdrift hα1 hα


end Papers.arxiv_2404_03740

end
