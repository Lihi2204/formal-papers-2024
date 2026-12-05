module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Chen, Mo Liu, Yining Wang, Yuan Zhou, "A
   Re-solving Heuristic for Dynamic Assortment Optimization with Knapsack Constraints",
   arXiv:2407.05564, https://arxiv.org/abs/2407.05564. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2407_05564.EpochMoments

/-!
# Maximal Inequalities, Stopping-Time Bound, and High-Probability Good Events

Establishes the discrete nonnegative submartingale Doob maximal inequality, second-moment Markov
inequality, harmonic-logarithmic sum bounds, the canonical stopping time `tauSharp` with its
repaired expectation bound, and the `ℱ_k`-measurable pre-good event `PreGood` together with its
deterministic tracking consequences and failure probability bound, proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2407_05564.doob_maximal_ineq`: discrete Doob maximal inequality for nonnegative
  submartingales.
- `Papers.arxiv_2407_05564.markov_sq_ge`: second-moment Markov inequality.
- `Papers.arxiv_2407_05564.sum_inv_range_le_one_add_log`,
  `Papers.arxiv_2407_05564.sum_inv_sub_le_one_add_log`: harmonic-logarithmic upper bounds.
- `Papers.arxiv_2407_05564.TrackGood`, `Papers.arxiv_2407_05564.tauSharp`,
  `Papers.arxiv_2407_05564.lem_tausharp_bound`,
  `Papers.arxiv_2407_05564.lem_tausharp_bound_of_one_le`: canonical stopping time and its
  repaired expectation bounds.
- `Papers.arxiv_2407_05564.Bcut`, `Papers.arxiv_2407_05564.PreGood`,
  `Papers.arxiv_2407_05564.preGood_measurableSet`,
  `Papers.arxiv_2407_05564.preGood_implies_activePrefix_and_tracking`,
  `Papers.arxiv_2407_05564.preGood_failure_prob_le`: pre-good event measurability, tracking
  implications, and failure probability bound.

## Source correspondence

- Canonical stopping time and expectation bound: `arxiv.tex`.
- High-probability good events and tracking: `arxiv.tex`
  (`\label{eq:proof-tausharp-1}`–`\label{eq:proof-tausharp-6}`).
-/

namespace Papers.arxiv_2407_05564

public section

open Finset Preorder MeasureTheory ProbabilityTheory

section ProbabilisticInequalities

/-- Discrete Doob maximal inequality for a nonnegative submartingale on a finite measure space. -/
theorem doob_maximal_ineq {Ω : Type*} [m₀ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (ℱ : Filtration ℕ m₀) {X : ℕ → Ω → ℝ} (hsub : Submartingale X ℱ P)
    (hnn : ∀ k ω, 0 ≤ X k ω) {c : ℝ} (hc : 0 < c) (m : ℕ) :
    P.real {ω | ∃ k ≤ m, c < X k ω} ≤ (∫ ω, X m ω ∂P) / c := by
  classical
  let E : ℕ → Set Ω := fun k ↦ {ω | c < X k ω}
  let H : ℕ → Set Ω := fun k ↦ E k \ ⋃ r ∈ Finset.range k, E r
  have hE_meas : ∀ k, MeasurableSet[ℱ k] (E k) := fun k ↦
    measurableSet_Ioi.preimage (hsub.1 k).measurable
  have hH_meas : ∀ k, MeasurableSet[ℱ k] (H k) := fun k ↦
    (hE_meas k).diff <| Finset.measurableSet_biUnion (Finset.range k) fun r hr ↦
      ℱ.mono (Nat.le_of_lt (Finset.mem_range.mp hr)) _ (hE_meas r)
  have hH_m₀ : ∀ k, MeasurableSet (H k) := fun k ↦ ℱ.le k _ (hH_meas k)
  have hdisj : Set.PairwiseDisjoint (Finset.range (m + 1) : Set ℕ) H := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h₁ h₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h₂.2 (Set.mem_biUnion (Finset.mem_range.mpr hlt) h₁.1)
    · exact h₁.2 (Set.mem_biUnion (Finset.mem_range.mpr hgt) h₂.1)
  have hunion : {ω | ∃ k ≤ m, c < X k ω} = ⋃ k ∈ Finset.range (m + 1), H k := by
    ext ω
    constructor
    · rintro ⟨k, hkm, hk⟩
      have hex : ∃ n, c < X n ω := ⟨k, hk⟩
      let k₀ := Nat.find hex
      have hk₀ : c < X k₀ ω := Nat.find_spec hex
      have hk₀_le : k₀ ≤ m := le_trans (Nat.find_min' hex hk) hkm
      refine Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le hk₀_le)) ⟨hk₀, ?_⟩
      simp only [Set.mem_iUnion, exists_prop, not_exists, not_and]
      intro r hr
      exact Nat.find_min hex (Finset.mem_range.mp hr)
    · intro hω
      rcases Set.mem_iUnion₂.mp hω with ⟨k, hk, hHk⟩
      exact ⟨k, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk), hHk.1⟩
  have hmul : c * P.real {ω | ∃ k ≤ m, c < X k ω} ≤ ∫ ω, X m ω ∂P := by
    rw [hunion, measureReal_biUnion_finset hdisj (fun k _ ↦ hH_m₀ k), Finset.mul_sum]
    calc ∑ k ∈ Finset.range (m + 1), c * P.real (H k)
        ≤ ∑ k ∈ Finset.range (m + 1), ∫ ω in H k, X k ω ∂P := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [show c * P.real (H k) = ∫ _ in H k, c ∂P by
            rw [setIntegral_const, smul_eq_mul, mul_comm]]
          exact setIntegral_mono_on integrableOn_const (hsub.integrable k).integrableOn
            (hH_m₀ k) fun ω hω ↦ hω.1.le
      _ ≤ ∑ k ∈ Finset.range (m + 1), ∫ ω in H k, X m ω ∂P :=
          Finset.sum_le_sum fun k hk ↦
            hsub.setIntegral_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) (hH_meas k)
      _ = ∫ ω in ⋃ k ∈ Finset.range (m + 1), H k, X m ω ∂P :=
          (integral_biUnion_finset (Finset.range (m + 1)) (fun k _ ↦ hH_m₀ k) hdisj
            fun k _ ↦ (hsub.integrable m).integrableOn).symm
      _ ≤ ∫ ω, X m ω ∂P :=
          setIntegral_le_integral (hsub.integrable m) (Filter.Eventually.of_forall (hnn m))
  exact (le_div_iff₀' hc).mpr hmul

/-- Second-moment Markov inequality for an `L²`-integrable real random variable. -/
theorem markov_sq_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {f : Ω → ℝ} (hf2 : Integrable (fun ω ↦ (f ω) ^ 2) P) {c : ℝ}
    (hm : MeasurableSet {ω | c < |f ω|}) (hc : 0 < c) :
    P.real {ω | c < |f ω|} ≤ (∫ ω, (f ω) ^ 2 ∂P) / c ^ 2 := by
  have hmul : c ^ 2 * P.real {ω | c < |f ω|} ≤ ∫ ω, (f ω) ^ 2 ∂P := by
    rw [show c ^ 2 * P.real {ω | c < |f ω|} = ∫ _ in {ω | c < |f ω|}, c ^ 2 ∂P by
      rw [setIntegral_const, smul_eq_mul, mul_comm]]
    calc ∫ _ in {ω | c < |f ω|}, c ^ 2 ∂P
        ≤ ∫ ω in {ω | c < |f ω|}, (f ω) ^ 2 ∂P :=
          setIntegral_mono_on integrableOn_const hf2.integrableOn hm fun ω hω ↦ by
            simpa only [sq_abs] using pow_le_pow_left₀ hc.le (le_of_lt hω) 2
      _ ≤ ∫ ω, (f ω) ^ 2 ∂P :=
          setIntegral_le_integral hf2 (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
  exact (le_div_iff₀' (sq_pos_of_pos hc)).mpr hmul

/-- First-moment Markov inequality for an integrable nonnegative real random variable. -/
private lemma markov_nonneg_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {f : Ω → ℝ} (hf : Integrable f P) (hnn : ∀ ω, 0 ≤ f ω) {c : ℝ}
    (hm : MeasurableSet {ω | c < f ω}) (hc : 0 < c) :
    P.real {ω | c < f ω} ≤ (∫ ω, f ω ∂P) / c := by
  have hmul : c * P.real {ω | c < f ω} ≤ ∫ ω, f ω ∂P := by
    rw [show c * P.real {ω | c < f ω} = ∫ _ in {ω | c < f ω}, c ∂P by
      rw [setIntegral_const, smul_eq_mul, mul_comm]]
    calc ∫ _ in {ω | c < f ω}, c ∂P
        ≤ ∫ ω in {ω | c < f ω}, f ω ∂P :=
          setIntegral_mono_on integrableOn_const hf.integrableOn hm fun ω hω ↦ le_of_lt hω
      _ ≤ ∫ ω, f ω ∂P :=
          setIntegral_le_integral hf (Filter.Eventually.of_forall hnn)
  exact (le_div_iff₀' hc).mpr hmul

/-- Harmonic-logarithmic upper bound `∑_{k < n} 1 / (k + 1) ≤ 1 + log(max(T, 1))` for `n ≤ T`. -/
lemma sum_inv_range_le_one_add_log {n T : ℕ} (hn : n ≤ T) :
    ∑ k ∈ Finset.range n, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ 1 + Real.log (max (T : ℝ) 1) := by
  have hlog_nn : 0 ≤ Real.log (max (T : ℝ) 1) := Real.log_nonneg (le_max_right _ _)
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp; linarith
  have haux : ∀ m : ℕ, 1 ≤ m →
      ∑ k ∈ Finset.range m, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ 1 + Real.log (m : ℝ) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
        rcases Nat.eq_zero_or_pos m with rfl | hm_pos
        · simp
        · rw [Finset.sum_range_succ]
          have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
          have hm1_r : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
          have hlog := Real.log_le_sub_one_of_pos (div_pos hm_r hm1_r)
          rw [Real.log_div hm_r.ne' hm1_r.ne'] at hlog
          have hsub : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -(1 / ((m + 1 : ℕ) : ℝ)) := by
            push_cast; field_simp [hm1_r.ne']; ring
          linarith [ih hm_pos]
  have hlog_le : Real.log (n : ℝ) ≤ Real.log (max (T : ℝ) 1) :=
    Real.log_le_log (Nat.cast_pos.mpr hn_pos) (le_trans (Nat.cast_le.mpr hn) (le_max_left _ _))
  linarith [haux n hn_pos]

/-- Reversed harmonic-logarithmic bound `∑_{k < m} 1 / (τ₀ - k) ≤ 1 + log(max(T, 1))`. -/
lemma sum_inv_sub_le_one_add_log {m τ₀ T : ℕ} (hm : m ≤ τ₀) (hτ : τ₀ ≤ T) :
    ∑ k ∈ Finset.range m, (1 : ℝ) / ((τ₀ - k : ℕ) : ℝ) ≤ 1 + Real.log (max (T : ℝ) 1) := by
  calc ∑ k ∈ Finset.range m, (1 : ℝ) / ((τ₀ - k : ℕ) : ℝ)
      ≤ ∑ k ∈ Finset.range τ₀, (1 : ℝ) / ((τ₀ - k : ℕ) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm) fun _ _ _ ↦ by positivity
    _ = ∑ k ∈ Finset.range τ₀, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
        rw [← Finset.sum_range_reflect (fun k ↦ (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) τ₀]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hlt : k < τ₀ := Finset.mem_range.mp hk
        rw [show τ₀ - 1 - k + 1 = τ₀ - k by omega]
    _ ≤ 1 + Real.log (max (T : ℝ) 1) := sum_inv_range_le_one_add_log hτ

end ProbabilisticInequalities

section FactorAndExceedanceHelpers

private lemma frestrictLe₂_frestrictLe {α : ℕ → Type*} {m k : ℕ} (hm : m ≤ k) (ω : Π n, α n) :
    frestrictLe₂ (π := α) hm (frestrictLe k ω) = frestrictLe m ω := rfl

private lemma martS_factors {N M : ℕ} (model : MNLAssortmentModel N M)
    (K T : ℕ) (C₀ : Fin M → ℝ) (τ₀ m : ℕ) :
    ∃ g : (Π _ : Iic m, EpochOutcome N) → ℝ,
      martS model K T C₀ τ₀ m = g ∘ frestrictLe (π := fun _ : ℕ ↦ EpochOutcome N) m := by
  refine ⟨fun h ↦ ∑ k : Fin m,
      let hk := frestrictLe₂ (π := fun _ : ℕ ↦ EpochOutcome N) k.2.le h
      let e := h ⟨k.1 + 1, mem_Iic.mpr k.2⟩
      if ActivePrefix model K T C₀ τ₀ k.1 hk then
        epochDeltaSum model (epochXHist model K T C₀ τ₀ k.1 hk) (e.assortment, e.purchases) /
          ((τ₀ - k.1 - 1 : ℕ) : ℝ)
      else 0, ?_⟩
  funext ω
  dsimp only [Function.comp_apply]
  rw [martS_def, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [martDeltaS_def, epochOutcomeSL_def]; rfl

private lemma martGamma_factors {N M : ℕ} (model : MNLAssortmentModel N M)
    (K T : ℕ) (C₀ : Fin M → ℝ) (τ₀ : ℕ) (A₀ B₀ : ℝ) (m : ℕ) (j : Fin M) :
    ∃ g : (Π _ : Iic m, EpochOutcome N) → ℝ,
      (fun ω ↦ martGamma model K T C₀ τ₀ A₀ B₀ m j ω) =
        g ∘ frestrictLe (π := fun _ : ℕ ↦ EpochOutcome N) m := by
  refine ⟨fun h ↦ ∑ k : Fin m,
      let hk := frestrictLe₂ (π := fun _ : ℕ ↦ EpochOutcome N) k.2.le h
      let e := h ⟨k.1 + 1, mem_Iic.mpr k.2⟩
      if ActivePrefix model K T C₀ τ₀ k.1 hk then
        epochResNum model A₀ B₀ K (epochGammaHist model T C₀ k.1 hk)
          (epochXHist model K T C₀ τ₀ k.1 hk) (e.assortment, e.purchases) j /
            (tRemHist T k.1 hk : ℝ)
      else 0, ?_⟩
  funext ω
  dsimp only [Function.comp_apply]
  rw [martGamma_def, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [martDeltaGamma_def, epochOutcomeSL_def]; rfl

private lemma driftGamma_factors {N M : ℕ} (model : MNLAssortmentModel N M)
    (K T : ℕ) (C₀ : Fin M → ℝ) (τ₀ : ℕ) (A₀ B₀ : ℝ) (m : ℕ) (j : Fin M) :
    ∃ g : (Π _ : Iic m, EpochOutcome N) → ℝ,
      (fun ω ↦ driftGamma model K T C₀ τ₀ A₀ B₀ m j ω) =
        g ∘ frestrictLe (π := fun _ : ℕ ↦ EpochOutcome N) m := by
  refine ⟨fun h ↦ ∑ k : Fin m,
      let hk := frestrictLe₂ (π := fun _ : ℕ ↦ EpochOutcome N) k.2.le h
      let e := h ⟨k.1 + 1, mem_Iic.mpr k.2⟩
      if ActivePrefix model K T C₀ τ₀ k.1 hk then
        2 * |epochResNum model A₀ B₀ K (epochGammaHist model T C₀ k.1 hk)
          (epochXHist model K T C₀ τ₀ k.1 hk) (e.assortment, e.purchases) j| *
          (epochLength e.purchases : ℝ) / (((τ₀ - k.1 : ℕ) : ℝ) ^ 2)
      else 0, ?_⟩
  funext ω
  dsimp only [Function.comp_apply]
  rw [driftGamma_def, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [driftStepGamma_def, epochOutcomeSL_def]; rfl

private lemma measurableSet_piLE_of_factor {N : ℕ} (k : ℕ) {Q : EpochTraj N → Prop}
    (hfac : ∃ P : (Π _ : Iic k, EpochOutcome N) → Prop, ∀ ω, Q ω ↔ P (frestrictLe k ω)) :
    MeasurableSet[Filtration.piLE k] {ω : EpochTraj N | Q ω} := by
  obtain ⟨P, hP⟩ := hfac
  have heq : {ω : EpochTraj N | Q ω} = frestrictLe k ⁻¹' {h | P h} := by ext ω; exact hP ω
  rw [heq]
  exact (measurableSet_iic_epochOutcome _).preimage (measurable_frestrictLe_piLE k)

private lemma measurableSet_driftGamma_gt {N M : ℕ} (model : MNLAssortmentModel N M)
    (K T : ℕ) (C₀ : Fin M → ℝ) (τ₀ : ℕ) (A₀ B₀ : ℝ) (m : ℕ) (j : Fin M) (c : ℝ) :
    MeasurableSet {ω : EpochTraj N | c < |driftGamma model K T C₀ τ₀ A₀ B₀ m j ω|} := by
  obtain ⟨g, hg⟩ := driftGamma_factors model K T C₀ τ₀ A₀ B₀ m j
  refine Filtration.piLE.le m _ (measurableSet_piLE_of_factor m ⟨fun h ↦ c < |g h|, fun ω ↦ ?_⟩)
  rw [congrFun hg ω]; rfl

private lemma abs_tildeS_sub_eq {N M : ℕ} (model : MNLAssortmentModel N M)
    (K T : ℕ) (C₀ : Fin M → ℝ) (τ₀ : ℕ) (xF : Fin N → ℝ) (m : ℕ) (ω : EpochTraj N) :
    |tildeS model K T C₀ τ₀ xF m ω - mnlDenom model xF| = |martS model K T C₀ τ₀ m ω| := by
  rw [tildeS_def, sub_sub_cancel_left, abs_neg]

private lemma abs_tildeGamma_sub_eq {N M : ℕ} (model : MNLAssortmentModel N M)
    (K T : ℕ) (C₀ : Fin M → ℝ) (τ₀ : ℕ) (A₀ B₀ : ℝ) (γ₀ : Fin M → ℝ)
    (m : ℕ) (j : Fin M) (ω : EpochTraj N) :
    |tildeGamma model K T C₀ τ₀ A₀ B₀ γ₀ m j ω - γ₀ j| =
      |martGamma model K T C₀ τ₀ A₀ B₀ m j ω + driftGamma model K T C₀ τ₀ A₀ B₀ m j ω| := by
  rw [tildeGamma_def, show γ₀ j - martGamma model K T C₀ τ₀ A₀ B₀ m j ω -
      driftGamma model K T C₀ τ₀ A₀ B₀ m j ω - γ₀ j =
      -(martGamma model K T C₀ τ₀ A₀ B₀ m j ω + driftGamma model K T C₀ τ₀ A₀ B₀ m j ω) by ring,
    abs_neg]

private lemma one_le_K_and_ρ₀_lt {N M : ℕ} {model : MNLAssortmentModel N M}
    {K : ℕ} {γ₀ : Fin M → ℝ} {A₀ B₀ γmin ρ₀ χ₀ : ℝ} {xF : Fin N → ℝ}
    {B : Fin N → PsiConstraintIdx N M}
    (hA : AssumptionsA1A2A3 model K γ₀ A₀ B₀ γmin ρ₀ χ₀ xF B) :
    1 ≤ K ∧ ρ₀ < B₀ * (K : ℝ) ∧ 1 ≤ (1 + B₀ * (K : ℝ)) ^ 2 / ρ₀ ^ 2 := by
  have hfl := ((isFluidOptimal_iff model K γ₀ xF).mp hA.xF_opt).1
  have hx01 := ((fluidFeasible_iff model K γ₀ xF).mp hfl).1
  have hxK := ((fluidFeasible_iff model K γ₀ xF).mp hfl).2.1
  have hsum_le : ∑ i : Fin N, model.v i * xF i ≤ B₀ * (K : ℝ) := by
    calc ∑ i : Fin N, model.v i * xF i
        ≤ ∑ i : Fin N, B₀ * xF i :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hA.v_le_B₀ i) (hx01 i).1
      _ = B₀ * ∑ i : Fin N, xF i := by rw [← Finset.mul_sum]
      _ ≤ B₀ * (K : ℝ) := mul_le_mul_of_nonneg_left hxK hA.B₀_pos.le
  have hρ_lt : ρ₀ < B₀ * (K : ℝ) := lt_of_lt_of_le hA.denom_slack_gt_ρ₀ hsum_le
  have hK_pos : (0 : ℝ) < (K : ℝ) := by
    by_contra hle
    push Not at hle
    have hK0 : (K : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
    rw [hK0, mul_zero] at hρ_lt
    linarith [hA.ρ₀_pos]
  have h1_le : 1 ≤ (1 + B₀ * (K : ℝ)) ^ 2 / ρ₀ ^ 2 := by
    rw [one_le_div (sq_pos_of_pos hA.ρ₀_pos)]
    exact pow_le_pow_left₀ hA.ρ₀_pos.le (by linarith) 2
  exact ⟨Nat.succ_le_of_lt (Nat.cast_pos.mp hK_pos), hρ_lt, h1_le⟩

private lemma resolveNumEpochs_le_T {N M : ℕ} {model : MNLAssortmentModel N M}
    {K : ℕ} {γ₀ : Fin M → ℝ} {A₀ B₀ γmin ρ₀ χ₀ : ℝ} {xF : Fin N → ℝ}
    {B : Fin N → PsiConstraintIdx N M}
    (hA : AssumptionsA1A2A3 model K γ₀ A₀ B₀ γmin ρ₀ χ₀ xF B) (T : ℕ) :
    resolveNumEpochs model T xF ≤ T := by
  have hx0 : ∀ i, 0 ≤ xF i := fun i ↦
    (((fluidFeasible_iff model K γ₀ xF).mp ((isFluidOptimal_iff model K γ₀ xF).mp hA.xF_opt).1).1
      i).1
  rw [resolveNumEpochs_def]
  exact Nat.floor_le_of_le (div_le_self (Nat.cast_nonneg T) (one_le_mnlDenom model hx0))

private lemma prob_mart_drift_exceed_le {N M : ℕ} (model : MNLAssortmentModel N M)
    (K T : ℕ) (C₀ : Fin M → ℝ) {τ₀ r : ℕ} (hr : r < τ₀) {A₀ B₀ δ : ℝ}
    (hA₀_nn : 0 ≤ A₀) (hB₀_nn : 0 ≤ B₀) (hA₀ : ∀ i j, model.A i j ≤ A₀)
    (hB₀ : ∀ i, model.v i ≤ B₀) (hδ : 0 < δ) (hδ_le : δ ≤ 1 + B₀ * (K : ℝ)) :
    let P := resolveMeasure model K T C₀ τ₀
    let U : ℝ := (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 4 / (((τ₀ - r : ℕ) : ℝ) * δ ^ 2)
    P.real {ω | ∃ m ≤ r, δ ^ 2 < (martS model K T C₀ τ₀ m ω) ^ 2} ≤ 4 * U ∧
    (∀ j : Fin M,
      P.real {ω | ∃ m ≤ r, (δ / 2) ^ 2 < (martGamma model K T C₀ τ₀ A₀ B₀ m j ω) ^ 2} ≤
        16 * U) ∧
    (∀ j : Fin M,
      P.real {ω | δ / 2 < |driftGamma model K T C₀ τ₀ A₀ B₀ r j ω|} ≤ 24 * U) := by
  dsimp only
  set P := resolveMeasure model K T C₀ τ₀
  set U : ℝ := (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 4 / (((τ₀ - r : ℕ) : ℝ) * δ ^ 2)
  have h1BK : 1 ≤ 1 + B₀ * (K : ℝ) := by linarith [mul_nonneg hB₀_nn (Nat.cast_nonneg (α := ℝ) K)]
  have h1A : 1 ≤ 1 + A₀ := by linarith
  have hA2 : A₀ ^ 2 ≤ (1 + A₀) ^ 2 := pow_le_pow_left₀ hA₀_nn (by linarith) 2
  have hBK2 : B₀ * (K : ℝ) * (1 + 2 * B₀ * (K : ℝ)) ≤ 2 * (1 + B₀ * (K : ℝ)) ^ 2 := by
    nlinarith [mul_le_mul (show B₀ * (K : ℝ) ≤ 1 + B₀ * (K : ℝ) by linarith)
      (show 1 + 2 * B₀ * (K : ℝ) ≤ 2 * (1 + B₀ * (K : ℝ)) by linarith)
      (by positivity) (by positivity)]
  have hS_mart := martS_martingale_and_sq_le model K T C₀ τ₀ hB₀_nn hB₀
  refine ⟨?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · have hcoef : 2 * B₀ * (K : ℝ) * (1 + 2 * B₀ * (K : ℝ)) ≤
        4 * (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 4 := by
      have hpow : (1 + B₀ * (K : ℝ)) ^ 2 ≤ (1 + B₀ * (K : ℝ)) ^ 4 :=
        pow_le_pow_right₀ h1BK (by decide)
      have h1A2 : (1 : ℝ) ≤ (1 + A₀) ^ 2 := one_le_pow₀ h1A
      nlinarith [pow_nonneg (by positivity : 0 ≤ 1 + B₀ * (K : ℝ)) 4]
    calc P.real {ω | ∃ m ≤ r, δ ^ 2 < (martS model K T C₀ τ₀ m ω) ^ 2}
        ≤ (∫ ω, (martS model K T C₀ τ₀ r ω) ^ 2 ∂P) / δ ^ 2 :=
          doob_maximal_ineq Filtration.piLE hS_mart.2.1 (fun _ _ ↦ sq_nonneg _)
            (sq_pos_of_pos hδ) r
      _ ≤ (2 * B₀ * (K : ℝ) * (1 + 2 * B₀ * (K : ℝ)) / ((τ₀ - r : ℕ) : ℝ)) / δ ^ 2 :=
          div_le_div_of_nonneg_right (hS_mart.2.2.2 hr) (sq_nonneg _)
      _ ≤ (4 * (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 4 / ((τ₀ - r : ℕ) : ℝ)) / δ ^ 2 :=
          div_le_div_of_nonneg_right
            (div_le_div_of_nonneg_right hcoef (Nat.cast_nonneg _)) (sq_nonneg _)
      _ = 4 * U := by dsimp only [U]; ring
  · have hG_mart := martGamma_martingale_and_sq_le model K T C₀ τ₀ hA₀_nn hB₀_nn hA₀ hB₀ j
    have hcoef : 4 * (2 * A₀ ^ 2 * B₀ * (K : ℝ) * (1 + 2 * B₀ * (K : ℝ)) *
          (1 + B₀ * (K : ℝ)) ^ 2) ≤ 16 * (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 4 := by
      have hmul1 : B₀ * (K : ℝ) * (1 + 2 * B₀ * (K : ℝ)) * (1 + B₀ * (K : ℝ)) ^ 2 ≤
          2 * (1 + B₀ * (K : ℝ)) ^ 4 := by
        calc B₀ * (K : ℝ) * (1 + 2 * B₀ * (K : ℝ)) * (1 + B₀ * (K : ℝ)) ^ 2
            ≤ 2 * (1 + B₀ * (K : ℝ)) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 2 :=
              mul_le_mul_of_nonneg_right hBK2 (sq_nonneg _)
          _ = 2 * (1 + B₀ * (K : ℝ)) ^ 4 := by ring
      have hmul2 := mul_le_mul hA2 hmul1 (by positivity) (sq_nonneg _)
      linarith
    calc P.real {ω | ∃ m ≤ r, (δ / 2) ^ 2 < (martGamma model K T C₀ τ₀ A₀ B₀ m j ω) ^ 2}
        ≤ (∫ ω, (martGamma model K T C₀ τ₀ A₀ B₀ r j ω) ^ 2 ∂P) / (δ / 2) ^ 2 :=
          doob_maximal_ineq Filtration.piLE hG_mart.2.1 (fun _ _ ↦ sq_nonneg _)
            (sq_pos_of_pos (half_pos hδ)) r
      _ ≤ (2 * A₀ ^ 2 * B₀ * (K : ℝ) * (1 + 2 * B₀ * (K : ℝ)) * (1 + B₀ * (K : ℝ)) ^ 2 /
            ((τ₀ - r : ℕ) : ℝ)) / (δ / 2) ^ 2 :=
          div_le_div_of_nonneg_right (hG_mart.2.2.2 hr) (sq_nonneg _)
      _ = (4 * (2 * A₀ ^ 2 * B₀ * (K : ℝ) * (1 + 2 * B₀ * (K : ℝ)) *
            (1 + B₀ * (K : ℝ)) ^ 2)) / (((τ₀ - r : ℕ) : ℝ) * δ ^ 2) := by ring
      _ ≤ 16 * (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 4 / (((τ₀ - r : ℕ) : ℝ) * δ ^ 2) :=
          div_le_div_of_nonneg_right hcoef (by positivity)
      _ = 16 * U := by dsimp only [U]; ring
  · have hD_mom := driftGamma_integrable_and_moments model K T C₀ τ₀ hA₀_nn hB₀_nn hA₀ hB₀ j
    have hset_eq : {ω : EpochTraj N | δ / 2 < |driftGamma model K T C₀ τ₀ A₀ B₀ r j ω|} =
        {ω : EpochTraj N | δ / 2 < driftGamma model K T C₀ τ₀ A₀ B₀ r j ω} := by
      ext ω
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq,
        abs_of_nonneg (driftGamma_nonneg model K T C₀ τ₀ A₀ B₀ r j ω)]
    have hm_pos : MeasurableSet
        {ω : EpochTraj N | δ / 2 < driftGamma model K T C₀ τ₀ A₀ B₀ r j ω} :=
      hset_eq ▸ measurableSet_driftGamma_gt model K T C₀ τ₀ A₀ B₀ r j (δ / 2)
    have hA_sq : A₀ ≤ (1 + A₀) ^ 2 := by nlinarith [sq_nonneg A₀]
    have hnum : 24 * A₀ * (1 + B₀ * (K : ℝ)) ^ 3 * δ ≤
        24 * (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 4 := by
      calc 24 * A₀ * (1 + B₀ * (K : ℝ)) ^ 3 * δ
          ≤ 24 * (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 3 * (1 + B₀ * (K : ℝ)) := by gcongr
        _ = 24 * (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 4 := by ring
    calc P.real {ω | δ / 2 < |driftGamma model K T C₀ τ₀ A₀ B₀ r j ω|}
        = P.real {ω | δ / 2 < driftGamma model K T C₀ τ₀ A₀ B₀ r j ω} := by rw [hset_eq]
      _ ≤ (∫ ω, driftGamma model K T C₀ τ₀ A₀ B₀ r j ω ∂P) / (δ / 2) :=
          markov_nonneg_ge (hD_mom.1 r) (driftGamma_nonneg model K T C₀ τ₀ A₀ B₀ r j)
            hm_pos (half_pos hδ)
      _ ≤ (12 * A₀ * (1 + B₀ * (K : ℝ)) ^ 3 / ((τ₀ - r : ℕ) : ℝ)) / (δ / 2) :=
          div_le_div_of_nonneg_right (hD_mom.2.2.1 hr) (by positivity)
      _ = (24 * A₀ * (1 + B₀ * (K : ℝ)) ^ 3 * δ) / (((τ₀ - r : ℕ) : ℝ) * δ ^ 2) := by
          field_simp [hδ.ne']; ring
      _ ≤ 24 * (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 4 / (((τ₀ - r : ℕ) : ℝ) * δ ^ 2) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = 24 * U := by dsimp only [U]; ring

end FactorAndExceedanceHelpers

section TauSharpStoppingTime

/-- Good tracking event at step `m`: both `tildeS` and every coordinate of `tildeGamma` stay
within `ρ₀` of their fluid targets `(mnlDenom model xF, γ₀)`. -/
def TrackGood {N M : ℕ} (model : MNLAssortmentModel N M) (K T : ℕ) (C₀ : Fin M → ℝ)
    (τ₀ : ℕ) (A₀ B₀ ρ₀ : ℝ) (γ₀ : Fin M → ℝ) (xF : Fin N → ℝ) (m : ℕ) (ω : EpochTraj N) : Prop :=
  |tildeS model K T C₀ τ₀ xF m ω - mnlDenom model xF| ≤ ρ₀ ∧
    ∀ j : Fin M, |tildeGamma model K T C₀ τ₀ A₀ B₀ γ₀ m j ω - γ₀ j| ≤ ρ₀

lemma trackGood_def {N M : ℕ} (model : MNLAssortmentModel N M) (K T : ℕ) (C₀ : Fin M → ℝ)
    (τ₀ : ℕ) (A₀ B₀ ρ₀ : ℝ) (γ₀ : Fin M → ℝ) (xF : Fin N → ℝ) (m : ℕ) (ω : EpochTraj N) :
    TrackGood model K T C₀ τ₀ A₀ B₀ ρ₀ γ₀ xF m ω =
      (|tildeS model K T C₀ τ₀ xF m ω - mnlDenom model xF| ≤ ρ₀ ∧
        ∀ j : Fin M, |tildeGamma model K T C₀ τ₀ A₀ B₀ γ₀ m j ω - γ₀ j| ≤ ρ₀) := by rfl

@[simp]
lemma trackGood_iff {N M : ℕ} (model : MNLAssortmentModel N M) (K T : ℕ) (C₀ : Fin M → ℝ)
    (τ₀ : ℕ) (A₀ B₀ ρ₀ : ℝ) (γ₀ : Fin M → ℝ) (xF : Fin N → ℝ) (m : ℕ) (ω : EpochTraj N) :
    TrackGood model K T C₀ τ₀ A₀ B₀ ρ₀ γ₀ xF m ω ↔
      |tildeS model K T C₀ τ₀ xF m ω - mnlDenom model xF| ≤ ρ₀ ∧
        ∀ j : Fin M, |tildeGamma model K T C₀ τ₀ A₀ B₀ γ₀ m j ω - γ₀ j| ≤ ρ₀ := by rfl

/-- Canonical remaining-epoch stopping time `τ♯` measuring how many final epochs fail to stay
within the `ρ₀`-tracking tube. -/
noncomputable def tauSharp {N M : ℕ} (model : MNLAssortmentModel N M) (K T : ℕ) (C₀ : Fin M → ℝ)
    (τ₀ : ℕ) (A₀ B₀ ρ₀ : ℝ) (γ₀ : Fin M → ℝ) (xF : Fin N → ℝ) (ω : EpochTraj N) : ℕ := by
  classical
  exact if τ₀ = 0 then 0 else
    2 + ∑ r ∈ Finset.Ico 1 τ₀,
      if ¬(∀ m ≤ r, TrackGood model K T C₀ τ₀ A₀ B₀ ρ₀ γ₀ xF m ω) then 1 else 0

lemma tauSharp_def {N M : ℕ} (model : MNLAssortmentModel N M) (K T : ℕ) (C₀ : Fin M → ℝ)
    (τ₀ : ℕ) (A₀ B₀ ρ₀ : ℝ) (γ₀ : Fin M → ℝ) (xF : Fin N → ℝ) (ω : EpochTraj N) :
    tauSharp model K T C₀ τ₀ A₀ B₀ ρ₀ γ₀ xF ω = by
      classical
      exact if τ₀ = 0 then 0 else
        2 + ∑ r ∈ Finset.Ico 1 τ₀,
          if ¬(∀ m ≤ r, TrackGood model K T C₀ τ₀ A₀ B₀ ρ₀ γ₀ xF m ω) then 1 else 0 := by rfl

/-- Lower bound `2 ≤ tauSharp` whenever `1 ≤ τ₀`. -/
lemma two_le_tauSharp {N M : ℕ} (model : MNLAssortmentModel N M) (K T : ℕ) (C₀ : Fin M → ℝ)
    {τ₀ : ℕ} (hτ₀ : 1 ≤ τ₀) (A₀ B₀ ρ₀ : ℝ) (γ₀ : Fin M → ℝ) (xF : Fin N → ℝ) (ω : EpochTraj N) :
    2 ≤ tauSharp model K T C₀ τ₀ A₀ B₀ ρ₀ γ₀ xF ω := by
  classical
  rw [tauSharp_def, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 (by omega))]
  exact Nat.le_add_right 2 _

/-- Equivalence between the indicator-sum definition of `tauSharp` and `1 + inf {τ | ...}`. -/
lemma tauSharp_eq_sInf_add_one {N M : ℕ} (model : MNLAssortmentModel N M) (K T : ℕ)
    (C₀ : Fin M → ℝ) {τ₀ : ℕ} (hτ₀ : 1 ≤ τ₀) (A₀ B₀ : ℝ) {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀)
    (γ₀ : Fin M → ℝ) (xF : Fin N → ℝ) (ω : EpochTraj N) :
    tauSharp model K T C₀ τ₀ A₀ B₀ ρ₀ γ₀ xF ω =
      sInf {τ : ℕ | 1 ≤ τ ∧ τ ≤ τ₀ ∧
        ∀ m ≤ τ₀ - τ, TrackGood model K T C₀ τ₀ A₀ B₀ ρ₀ γ₀ xF m ω} + 1 := by
  classical
  let P : ℕ → Prop := fun r ↦ ∀ m ≤ r, TrackGood model K T C₀ τ₀ A₀ B₀ ρ₀ γ₀ xF m ω
  let S : Set ℕ := {τ : ℕ | 1 ≤ τ ∧ τ ≤ τ₀ ∧ P (τ₀ - τ)}
  have hP0 : P 0 := by
    intro m hm
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
    subst hm0
    rw [trackGood_iff, abs_tildeS_sub_eq, martS_zero, abs_zero]
    refine ⟨hρ₀, fun j ↦ ?_⟩
    rw [abs_tildeGamma_sub_eq, martGamma_zero, driftGamma_zero, add_zero, abs_zero]
    exact hρ₀
  have hmem : sInf S ∈ S := Nat.sInf_mem ⟨τ₀, hτ₀, le_rfl, by simpa only [Nat.sub_self] using hP0⟩
  set τs := sInf S
  have hiff : ∀ r ∈ Finset.Ico 1 τ₀, ¬P r ↔ τ₀ - τs < r := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
    have hr2 : r < τ₀ := (Finset.mem_Ico.mp hr).2
    constructor
    · intro hnr
      by_contra hle
      exact hnr (fun m hm ↦ hmem.2.2 m (le_trans hm (not_lt.mp hle)))
    · intro hgt hPr
      have hle : τs ≤ τ₀ - r := Nat.sInf_le ⟨by omega, by omega,
        by simpa only [show τ₀ - (τ₀ - r) = r by omega] using hPr⟩
      omega
  rw [tauSharp_def, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 (by omega))]
  have hsum_eq : ∑ r ∈ Finset.Ico 1 τ₀, (if ¬P r then 1 else 0) =
      (Finset.Ico (τ₀ - τs + 1) τ₀).card := by
    have hcongr : ∑ r ∈ Finset.Ico 1 τ₀, (if ¬P r then 1 else 0) =
        ∑ r ∈ Finset.Ico 1 τ₀, (if τ₀ - τs < r then 1 else 0) :=
      Finset.sum_congr rfl fun r hr ↦ by
        by_cases hpr : P r
        · have hn : ¬(τ₀ - τs < r) := fun hlt ↦ (hiff r hr).mpr hlt hpr
          rw [ite_eq_right_iff.mpr fun h ↦ absurd hpr h,
            ite_eq_right_iff.mpr fun h ↦ absurd h hn]
        · have hy : τ₀ - τs < r := (hiff r hr).mp hpr
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hpr h,
            ite_eq_left_iff.mpr fun h ↦ absurd hy h]
    rw [hcongr, Finset.sum_boole, Nat.cast_id]
    congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
  rw [hsum_eq, Nat.card_Ico]
  have := hmem.1; have := hmem.2.1; omega

private lemma measurableSet_not_forall_trackGood {N M : ℕ} (model : MNLAssortmentModel N M)
    (K T : ℕ) (C₀ : Fin M → ℝ) (τ₀ : ℕ) (A₀ B₀ ρ₀ : ℝ) (γ₀ : Fin M → ℝ) (xF : Fin N → ℝ)
    (r : ℕ) :
    MeasurableSet[Filtration.piLE r]
      {ω : EpochTraj N | ¬(∀ m ≤ r, TrackGood model K T C₀ τ₀ A₀ B₀ ρ₀ γ₀ xF m ω)} := by
  have hS := fun m ↦ martS_factors model K T C₀ τ₀ m
  have hG := fun m j ↦ martGamma_factors model K T C₀ τ₀ A₀ B₀ m j
  have hD := fun m j ↦ driftGamma_factors model K T C₀ τ₀ A₀ B₀ m j
  refine measurableSet_piLE_of_factor r ⟨fun h ↦ ¬(∀ m : Fin (r + 1),
      |(hS m.1).choose (frestrictLe₂ (π := fun _ : ℕ ↦ EpochOutcome N)
        (Nat.lt_succ_iff.mp m.2) h)| ≤ ρ₀ ∧
      ∀ j : Fin M, |(hG m.1 j).choose (frestrictLe₂ (π := fun _ : ℕ ↦ EpochOutcome N)
        (Nat.lt_succ_iff.mp m.2) h) +
        (hD m.1 j).choose (frestrictLe₂ (π := fun _ : ℕ ↦ EpochOutcome N)
        (Nat.lt_succ_iff.mp m.2) h)| ≤ ρ₀), fun ω ↦ ?_⟩
  have hS_eq : ∀ ω m (hm : m ≤ r),
      (hS m).choose (frestrictLe₂ (π := fun _ : ℕ ↦ EpochOutcome N) hm (frestrictLe r ω)) =
        martS model K T C₀ τ₀ m ω := fun ω m hm ↦ by
    rw [frestrictLe₂_frestrictLe hm]
    exact (congrFun (hS m).choose_spec ω).symm
  have hG_eq : ∀ ω m j (hm : m ≤ r),
      (hG m j).choose (frestrictLe₂ (π := fun _ : ℕ ↦ EpochOutcome N) hm (frestrictLe r ω)) =
        martGamma model K T C₀ τ₀ A₀ B₀ m j ω := fun ω m j hm ↦ by
    rw [frestrictLe₂_frestrictLe hm]
    exact (congrFun (hG m j).choose_spec ω).symm
  have hD_eq : ∀ ω m j (hm : m ≤ r),
      (hD m j).choose (frestrictLe₂ (π := fun _ : ℕ ↦ EpochOutcome N) hm (frestrictLe r ω)) =
        driftGamma model K T C₀ τ₀ A₀ B₀ m j ω := fun ω m j hm ↦ by
    rw [frestrictLe₂_frestrictLe hm]
    exact (congrFun (hD m j).choose_spec ω).symm
  refine not_congr ⟨fun h m ↦ ?_, fun h m hm ↦ ?_⟩
  · have hm_le := Nat.lt_succ_iff.mp m.2
    have htg := h m.1 hm_le
    rw [trackGood_iff, abs_tildeS_sub_eq] at htg
    refine ⟨?_, fun j ↦ ?_⟩
    · rw [hS_eq]; exact htg.1
    · have htgj := htg.2 j; rw [abs_tildeGamma_sub_eq] at htgj
      rw [hG_eq, hD_eq]; exact htgj
  · have hm' := h ⟨m, Nat.lt_succ_of_le hm⟩
    rw [trackGood_iff, abs_tildeS_sub_eq]
    refine ⟨?_, fun j ↦ ?_⟩
    · have h1 := hm'.1; rwa [hS_eq] at h1
    · rw [abs_tildeGamma_sub_eq]
      have hj := hm'.2 j; rwa [hG_eq, hD_eq] at hj

private lemma tauSharp_cast_eq_indicator_sum {N M : ℕ} (model : MNLAssortmentModel N M)
    (K T : ℕ) (C₀ : Fin M → ℝ) {τ₀ : ℕ} (hτ₀ : τ₀ ≠ 0) (A₀ B₀ ρ₀ : ℝ)
    (γ₀ : Fin M → ℝ) (xF : Fin N → ℝ) :
    (fun ω ↦ (tauSharp model K T C₀ τ₀ A₀ B₀ ρ₀ γ₀ xF ω : ℝ)) =
      fun ω ↦ (2 : ℝ) + ∑ r ∈ Finset.Ico 1 τ₀,
        ({ω' : EpochTraj N |
          ¬(∀ m ≤ r, TrackGood model K T C₀ τ₀ A₀ B₀ ρ₀ γ₀ xF m ω')}).indicator
            (fun _ ↦ (1 : ℝ)) ω := by
  classical
  funext ω
  rw [tauSharp_def, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hτ₀)]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases hp : ¬(∀ m ≤ r, TrackGood model K T C₀ τ₀ A₀ B₀ ρ₀ γ₀ xF m ω)
  · rw [Set.indicator_of_mem hp, ite_eq_left_iff.mpr (fun hn ↦ absurd hp hn)]
  · rw [Set.indicator_of_notMem hp, ite_eq_right_iff.mpr (fun h ↦ absurd h hp)]

/-- Integrability of `tauSharp` under the Algorithm 3 trajectory measure. -/
lemma tauSharp_integrable {N M : ℕ} (model : MNLAssortmentModel N M) (K T : ℕ) (C₀ : Fin M → ℝ)
    (τ₀ : ℕ) (A₀ B₀ ρ₀ : ℝ) (γ₀ : Fin M → ℝ) (xF : Fin N → ℝ) :
    Integrable (fun ω ↦ (tauSharp model K T C₀ τ₀ A₀ B₀ ρ₀ γ₀ xF ω : ℝ))
      (resolveMeasure model K T C₀ τ₀) := by
  by_cases hτ₀ : τ₀ = 0
  · have hz : (fun ω ↦ (tauSharp model K T C₀ τ₀ A₀ B₀ ρ₀ γ₀ xF ω : ℝ)) = 0 := by
      funext ω; simp [tauSharp_def, hτ₀]
    rw [hz]; exact integrable_zero _ _ _
  · rw [tauSharp_cast_eq_indicator_sum model K T C₀ hτ₀ A₀ B₀ ρ₀ γ₀ xF]
    refine (integrable_const (2 : ℝ)).add (integrable_finsetSum _ fun r _ ↦ ?_)
    exact (integrable_const (1 : ℝ)).indicator
      (Filtration.piLE.le r _ (measurableSet_not_forall_trackGood model K T C₀ τ₀ A₀ B₀ ρ₀ γ₀ xF r))

/-- Repaired stopping-time expectation bound valid uniformly for all `N, M, K, T` (including
`M = 0`, `A₀ = 0`, `B₀ < 1`, and `T = 1`). -/
theorem lem_tausharp_bound {N M : ℕ} (model : MNLAssortmentModel N M)
    {K : ℕ} {γ₀ : Fin M → ℝ} {A₀ B₀ γmin ρ₀ χ₀ : ℝ} {xF : Fin N → ℝ}
    {B : Fin N → PsiConstraintIdx N M}
    (hA : AssumptionsA1A2A3 model K γ₀ A₀ B₀ γmin ρ₀ χ₀ xF B) (T : ℕ) :
    let C₀ : Fin M → ℝ := fun j ↦ (T : ℝ) * γ₀ j
    let τ₀ : ℕ := resolveNumEpochs model T xF
    let P := resolveMeasure model K T C₀ τ₀
    ∫ ω, (tauSharp model K T C₀ τ₀ A₀ B₀ ρ₀ γ₀ xF ω : ℝ) ∂P ≤
      124 * ((M : ℝ) + 1) * (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 4 *
        Real.log (T : ℝ) / ρ₀ ^ 2 := by
  classical
  dsimp only
  set C₀ : Fin M → ℝ := fun j ↦ (T : ℝ) * γ₀ j
  set τ₀ : ℕ := resolveNumEpochs model T xF
  set P := resolveMeasure model K T C₀ τ₀
  have hlog_nn : 0 ≤ Real.log (T : ℝ) := by
    rcases Nat.eq_zero_or_pos T with rfl | hT
    · simp
    · exact Real.log_nonneg (by exact_mod_cast hT)
  have hA₀_nn := hA.A₀_nonneg
  have hB₀_nn := hA.B₀_pos.le
  have hρ₀_pos := hA.ρ₀_pos
  by_cases hτ₀ : τ₀ = 0
  · have hz : (fun ω ↦ (tauSharp model K T C₀ τ₀ A₀ B₀ ρ₀ γ₀ xF ω : ℝ)) = fun _ ↦ 0 := by
      funext ω; simp [tauSharp_def, hτ₀]
    rw [hz, integral_zero]
    positivity
  have hfl := ((isFluidOptimal_iff model K γ₀ xF).mp hA.xF_opt).1
  have hx0 : ∀ i, 0 ≤ xF i := fun i ↦ (((fluidFeasible_iff model K γ₀ xF).mp hfl).1 i).1
  have hden_pos : 0 < mnlDenom model xF := mnlDenom_pos model hx0
  have hden_gt1 : 1 < mnlDenom model xF := by
    rw [mnlDenom_def]
    linarith [hA.denom_slack_gt_ρ₀, hρ₀_pos]
  have hdiv_ge1 : 1 ≤ (T : ℝ) / mnlDenom model xF := by
    by_contra hlt
    push Not at hlt
    have hfl0 : τ₀ = 0 := by
      rw [show τ₀ = Nat.floor ((T : ℝ) / mnlDenom model xF) from resolveNumEpochs_def model T xF]
      exact Nat.floor_eq_zero.mpr hlt
    exact hτ₀ hfl0
  have hT_gt1 : (1 : ℝ) < (T : ℝ) := hden_gt1.trans_le ((one_le_div hden_pos).mp hdiv_ge1)
  have hT_ge2 : 2 ≤ T := by
    by_contra hlt
    have hle1 : (T : ℝ) ≤ 1 := by exact_mod_cast (by omega : T ≤ 1)
    linarith
  have hρ_le : ρ₀ ≤ 1 + B₀ * (K : ℝ) := by linarith [(one_le_K_and_ρ₀_lt hA).2.1]
  have hprob_r : ∀ r ∈ Finset.Ico 1 τ₀,
      P.real {ω | ¬(∀ m ≤ r, TrackGood model K T C₀ τ₀ A₀ B₀ ρ₀ γ₀ xF m ω)} ≤
        (40 * ((M : ℝ) + 1) * (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 4) /
          (((τ₀ - r : ℕ) : ℝ) * ρ₀ ^ 2) := by
    intro r hr
    have hr_lt : r < τ₀ := (Finset.mem_Ico.mp hr).2
    set ES : Set (EpochTraj N) := {ω | ∃ m ≤ r, ρ₀ ^ 2 < (martS model K T C₀ τ₀ m ω) ^ 2}
    set EG : Fin M → Set (EpochTraj N) := fun j ↦
      {ω | ∃ m ≤ r, (ρ₀ / 2) ^ 2 < (martGamma model K T C₀ τ₀ A₀ B₀ m j ω) ^ 2}
    set ED : Fin M → Set (EpochTraj N) := fun j ↦
      {ω | ρ₀ / 2 < |driftGamma model K T C₀ τ₀ A₀ B₀ r j ω|}
    have hcover : {ω | ¬(∀ m ≤ r, TrackGood model K T C₀ τ₀ A₀ B₀ ρ₀ γ₀ xF m ω)} ⊆
        ES ∪ (⋃ j : Fin M, EG j ∪ ED j) := by
      intro ω hω
      push Not at hω
      obtain ⟨m, hmr, hbad⟩ := hω
      rw [trackGood_iff, abs_tildeS_sub_eq] at hbad
      by_cases hs : |martS model K T C₀ τ₀ m ω| ≤ ρ₀
      · right
        have hnotj : ¬(∀ j : Fin M,
            |tildeGamma model K T C₀ τ₀ A₀ B₀ γ₀ m j ω - γ₀ j| ≤ ρ₀) := fun hj ↦ hbad ⟨hs, hj⟩
        push Not at hnotj
        obtain ⟨j, hj⟩ := hnotj
        rw [abs_tildeGamma_sub_eq] at hj
        refine Set.mem_iUnion.mpr ⟨j, ?_⟩
        by_cases hmg : ρ₀ / 2 < |martGamma model K T C₀ τ₀ A₀ B₀ m j ω|
        · left
          refine ⟨m, hmr, ?_⟩
          simpa only [sq_abs] using pow_lt_pow_left₀ hmg (by positivity) two_ne_zero
        · right
          have htri := abs_add_le (martGamma model K T C₀ τ₀ A₀ B₀ m j ω)
            (driftGamma model K T C₀ τ₀ A₀ B₀ m j ω)
          have hd_gt : ρ₀ / 2 < |driftGamma model K T C₀ τ₀ A₀ B₀ m j ω| := by linarith
          rw [abs_of_nonneg (driftGamma_nonneg model K T C₀ τ₀ A₀ B₀ m j ω)] at hd_gt
          rw [Set.mem_ofPred_eq, abs_of_nonneg (driftGamma_nonneg model K T C₀ τ₀ A₀ B₀ r j ω)]
          exact lt_of_lt_of_le hd_gt (driftGamma_mono model K T C₀ τ₀ A₀ B₀ hmr j ω)
      · left
        refine ⟨m, hmr, ?_⟩
        simpa only [sq_abs] using pow_lt_pow_left₀ (lt_of_not_ge hs) hρ₀_pos.le two_ne_zero
    obtain ⟨hP_ES, hP_EG, hP_ED⟩ := prob_mart_drift_exceed_le model K T C₀ hr_lt hA₀_nn hB₀_nn
      hA.A_le_A₀ hA.v_le_B₀ hρ₀_pos hρ_le
    set U : ℝ := (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 4 / (((τ₀ - r : ℕ) : ℝ) * ρ₀ ^ 2)
    have hU_nn : 0 ≤ U := by positivity
    calc P.real {ω | ¬(∀ m ≤ r, TrackGood model K T C₀ τ₀ A₀ B₀ ρ₀ γ₀ xF m ω)}
        ≤ P.real (ES ∪ (⋃ j : Fin M, EG j ∪ ED j)) := measureReal_mono hcover
      _ ≤ P.real ES + P.real (⋃ j : Fin M, EG j ∪ ED j) := measureReal_union_le _ _
      _ ≤ P.real ES + ∑ j : Fin M, (P.real (EG j) + P.real (ED j)) := by
          gcongr
          calc P.real (⋃ j : Fin M, EG j ∪ ED j)
              ≤ ∑ j : Fin M, P.real (EG j ∪ ED j) := by
                simpa only [Finset.mem_univ, Set.iUnion_true] using
                  measureReal_biUnion_finset_le (μ := P) (Finset.univ : Finset (Fin M))
                    (fun j ↦ EG j ∪ ED j)
            _ ≤ ∑ j : Fin M, (P.real (EG j) + P.real (ED j)) :=
                Finset.sum_le_sum fun j _ ↦ measureReal_union_le _ _
      _ ≤ 4 * U + ∑ _j : Fin M, (16 * U + 24 * U) :=
          add_le_add hP_ES (Finset.sum_le_sum fun j _ ↦ add_le_add (hP_EG j) (hP_ED j))
      _ = (4 + 40 * (M : ℝ)) * U := by simp [Finset.sum_const]; ring
      _ ≤ (40 * ((M : ℝ) + 1)) * U :=
          mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) M]) hU_nn
      _ = (40 * ((M : ℝ) + 1) * (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 4) /
            (((τ₀ - r : ℕ) : ℝ) * ρ₀ ^ 2) := by dsimp only [U]; ring
  have hint_eq : ∫ ω, (tauSharp model K T C₀ τ₀ A₀ B₀ ρ₀ γ₀ xF ω : ℝ) ∂P =
      2 + ∑ r ∈ Finset.Ico 1 τ₀,
        P.real {ω | ¬(∀ m ≤ r, TrackGood model K T C₀ τ₀ A₀ B₀ ρ₀ γ₀ xF m ω)} := by
    have hind : ∀ r ∈ Finset.Ico 1 τ₀, Integrable
        (({ω' : EpochTraj N |
          ¬(∀ m ≤ r, TrackGood model K T C₀ τ₀ A₀ B₀ ρ₀ γ₀ xF m ω')}).indicator
            (fun _ ↦ (1 : ℝ))) P := fun r _ ↦
      (integrable_const (1 : ℝ)).indicator (Filtration.piLE.le r _
        (measurableSet_not_forall_trackGood model K T C₀ τ₀ A₀ B₀ ρ₀ γ₀ xF r))
    rw [tauSharp_cast_eq_indicator_sum model K T C₀ hτ₀ A₀ B₀ ρ₀ γ₀ xF,
      integral_add (integrable_const (2 : ℝ)) (integrable_finsetSum _ hind),
      integral_finsetSum _ hind]
    have hconst : ∫ _ : EpochTraj N, (2 : ℝ) ∂P = 2 := by
      simp [MeasureTheory.integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one]
    rw [hconst]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [integral_indicator_const (1 : ℝ) (Filtration.piLE.le r _
        (measurableSet_not_forall_trackGood model K T C₀ τ₀ A₀ B₀ ρ₀ γ₀ xF r)),
      smul_eq_mul, mul_one]
  set Cfac : ℝ := 40 * ((M : ℝ) + 1) * (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 4
  have hmax : max (T : ℝ) 1 = (T : ℝ) := max_eq_left (by exact_mod_cast (by omega : 1 ≤ T))
  have hsum_le : ∑ r ∈ Finset.Ico 1 τ₀, (1 : ℝ) / ((τ₀ - r : ℕ) : ℝ) ≤
      1 + Real.log (T : ℝ) := by
    have hsub : Finset.Ico 1 τ₀ ⊆ Finset.range τ₀ := fun r hr ↦
      Finset.mem_range.mpr (Finset.mem_Ico.mp hr).2
    calc ∑ r ∈ Finset.Ico 1 τ₀, (1 : ℝ) / ((τ₀ - r : ℕ) : ℝ)
        ≤ ∑ r ∈ Finset.range τ₀, (1 : ℝ) / ((τ₀ - r : ℕ) : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ ≤ 1 + Real.log (max (T : ℝ) 1) :=
          sum_inv_sub_le_one_add_log le_rfl (resolveNumEpochs_le_T hA T)
      _ = 1 + Real.log (T : ℝ) := by rw [hmax]
  have h2T : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT_ge2
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hhalf := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv] at hhalf
    linarith
  have hlog_ge : 1 / 2 ≤ Real.log (T : ℝ) :=
    hlog2.trans (Real.log_le_log zero_lt_two h2T)
  have h1_add_log : 1 + Real.log (T : ℝ) ≤ 3 * Real.log (T : ℝ) := by linarith
  have hρ_ratio : 1 ≤ (1 + B₀ * (K : ℝ)) ^ 2 / ρ₀ ^ 2 := (one_le_K_and_ρ₀_lt hA).2.2
  have h2_le : (2 : ℝ) ≤
      4 * ((M : ℝ) + 1) * (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 4 *
        Real.log (T : ℝ) / ρ₀ ^ 2 := by
    have h1M : (1 : ℝ) ≤ (M : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) M]
    have h1A : (1 : ℝ) ≤ (1 + A₀) ^ 2 := one_le_pow₀ (by linarith)
    have h1BK : (1 : ℝ) ≤ (1 + B₀ * (K : ℝ)) ^ 2 :=
      one_le_pow₀ (by linarith [mul_nonneg hB₀_nn (Nat.cast_nonneg (α := ℝ) K)])
    have h1_prod : (1 : ℝ) ≤ ((M : ℝ) + 1) * (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 2 *
        ((1 + B₀ * (K : ℝ)) ^ 2 / ρ₀ ^ 2) :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1M h1A) h1BK)
        hρ_ratio
    calc (2 : ℝ)
        ≤ 4 * Real.log (T : ℝ) := by linarith
      _ = (4 * Real.log (T : ℝ)) * 1 := (mul_one _).symm
      _ ≤ (4 * Real.log (T : ℝ)) * (((M : ℝ) + 1) * (1 + A₀) ^ 2 *
            (1 + B₀ * (K : ℝ)) ^ 2 * ((1 + B₀ * (K : ℝ)) ^ 2 / ρ₀ ^ 2)) :=
          mul_le_mul_of_nonneg_left h1_prod (by positivity)
      _ = 4 * ((M : ℝ) + 1) * (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 4 *
            Real.log (T : ℝ) / ρ₀ ^ 2 := by ring
  rw [hint_eq]
  have hsum_prob : ∑ r ∈ Finset.Ico 1 τ₀,
        P.real {ω | ¬(∀ m ≤ r, TrackGood model K T C₀ τ₀ A₀ B₀ ρ₀ γ₀ xF m ω)} ≤
      120 * ((M : ℝ) + 1) * (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 4 *
        Real.log (T : ℝ) / ρ₀ ^ 2 := by
    calc ∑ r ∈ Finset.Ico 1 τ₀,
          P.real {ω | ¬(∀ m ≤ r, TrackGood model K T C₀ τ₀ A₀ B₀ ρ₀ γ₀ xF m ω)}
        ≤ ∑ r ∈ Finset.Ico 1 τ₀, (Cfac / ρ₀ ^ 2) * (1 / ((τ₀ - r : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun r hr ↦ (hprob_r r hr).trans_eq (by ring)
      _ = (Cfac / ρ₀ ^ 2) * ∑ r ∈ Finset.Ico 1 τ₀, (1 : ℝ) / ((τ₀ - r : ℕ) : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ (Cfac / ρ₀ ^ 2) * (1 + Real.log (T : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_le (by dsimp only [Cfac]; positivity)
      _ ≤ (Cfac / ρ₀ ^ 2) * (3 * Real.log (T : ℝ)) :=
          mul_le_mul_of_nonneg_left h1_add_log (by dsimp only [Cfac]; positivity)
      _ = 120 * ((M : ℝ) + 1) * (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 4 *
            Real.log (T : ℝ) / ρ₀ ^ 2 := by dsimp only [Cfac]; ring
  exact (add_le_add h2_le hsum_prob).trans_eq (by ring)

/-- Simplified stopping-time expectation bound under `1 ≤ M`, `1 ≤ A₀`, and `1 ≤ B₀`. -/
theorem lem_tausharp_bound_of_one_le {N M : ℕ} (model : MNLAssortmentModel N M)
    {K : ℕ} {γ₀ : Fin M → ℝ} {A₀ B₀ γmin ρ₀ χ₀ : ℝ} {xF : Fin N → ℝ}
    {B : Fin N → PsiConstraintIdx N M}
    (hA : AssumptionsA1A2A3 model K γ₀ A₀ B₀ γmin ρ₀ χ₀ xF B) (T : ℕ)
    (hM : 1 ≤ M) (hA₀ : 1 ≤ A₀) (hB₀ : 1 ≤ B₀) :
    let C₀ : Fin M → ℝ := fun j ↦ (T : ℝ) * γ₀ j
    let τ₀ : ℕ := resolveNumEpochs model T xF
    let P := resolveMeasure model K T C₀ τ₀
    ∫ ω, (tauSharp model K T C₀ τ₀ A₀ B₀ ρ₀ γ₀ xF ω : ℝ) ∂P ≤
      15872 * A₀ ^ 2 * B₀ ^ 4 * (K : ℝ) ^ 4 * (M : ℝ) * Real.log (T : ℝ) / ρ₀ ^ 2 := by
  dsimp only
  have hbase := lem_tausharp_bound model hA T
  have h1K : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr (one_le_K_and_ρ₀_lt hA).1
  have h1M : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM
  have h1BK : (1 : ℝ) ≤ B₀ * (K : ℝ) := one_le_mul_of_one_le_of_one_le hB₀ h1K
  have hA_le : (1 + A₀) ^ 2 ≤ 4 * A₀ ^ 2 := by
    nlinarith [pow_le_pow_left₀ (by linarith) (by linarith : 1 + A₀ ≤ 2 * A₀) 2]
  have hBK_le : (1 + B₀ * (K : ℝ)) ^ 4 ≤ 16 * B₀ ^ 4 * (K : ℝ) ^ 4 :=
    (pow_le_pow_left₀ (by linarith)
      (by linarith : 1 + B₀ * (K : ℝ) ≤ 2 * (B₀ * (K : ℝ))) 4).trans_eq (by ring)
  have hprod : ((M : ℝ) + 1) * (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 4 ≤
      128 * A₀ ^ 2 * B₀ ^ 4 * (K : ℝ) ^ 4 * (M : ℝ) := by
    have h12 : ((M : ℝ) + 1) * (1 + A₀) ^ 2 ≤ (2 * (M : ℝ)) * (4 * A₀ ^ 2) :=
      mul_le_mul (by linarith) hA_le (sq_nonneg _) (by positivity)
    linarith [mul_le_mul h12 hBK_le (by positivity) (by positivity)]
  have hlog_nn : 0 ≤ Real.log (T : ℝ) := by
    rcases Nat.eq_zero_or_pos T with rfl | hT
    · simp
    · exact Real.log_nonneg (by exact_mod_cast hT)
  have hfrac : 124 * ((M : ℝ) + 1) * (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 4 *
        Real.log (T : ℝ) / ρ₀ ^ 2 ≤
      15872 * A₀ ^ 2 * B₀ ^ 4 * (K : ℝ) ^ 4 * (M : ℝ) * Real.log (T : ℝ) / ρ₀ ^ 2 := by
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    linarith [mul_le_mul_of_nonneg_right
      (show 124 * (((M : ℝ) + 1) * (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 4) ≤
        124 * (128 * A₀ ^ 2 * B₀ ^ 4 * (K : ℝ) ^ 4 * (M : ℝ)) by linarith) hlog_nn]
  exact hbase.trans hfrac

end TauSharpStoppingTime

section PreGoodEvent

/-- Terminal epoch cutoff ensuring sufficient remaining inventory to absorb one epoch. -/
noncomputable def Bcut (A₀ γmin : ℝ) : ℕ := 2 * Nat.ceil (2 * A₀ / γmin) + 2

lemma Bcut_def (A₀ γmin : ℝ) : Bcut A₀ γmin = 2 * Nat.ceil (2 * A₀ / γmin) + 2 := by rfl

lemma two_le_Bcut (A₀ γmin : ℝ) : 2 ≤ Bcut A₀ γmin := by rw [Bcut_def]; omega

lemma Bcut_le_real {A₀ γmin : ℝ} (hA₀ : 0 ≤ A₀) (hγ : 0 < γmin) :
    (Bcut A₀ γmin : ℝ) ≤ 4 * A₀ / γmin + 4 := by
  rw [Bcut_def]; push_cast
  have hceil : (Nat.ceil (2 * A₀ / γmin) : ℝ) < 2 * A₀ / γmin + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (by linarith) hγ.le)
  have hring : 2 * (2 * A₀ / γmin + 1) + 2 = 4 * A₀ / γmin + 4 := by ring
  linarith

lemma two_mul_A₀_le_γmin_mul_Bcut {A₀ γmin : ℝ} (hγ : 0 < γmin) :
    2 * A₀ ≤ γmin * (Bcut A₀ γmin : ℝ) := by
  have h1 : 2 * A₀ / γmin ≤ (Nat.ceil (2 * A₀ / γmin) : ℝ) := Nat.le_ceil _
  have h2 : (Nat.ceil (2 * A₀ / γmin) : ℝ) ≤ (Bcut A₀ γmin : ℝ) := by
    rw [Bcut_def]; exact_mod_cast (by omega : Nat.ceil (2 * A₀ / γmin) ≤
      2 * Nat.ceil (2 * A₀ / γmin) + 2)
  have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) hγ.le
  rwa [mul_div_cancel₀ _ hγ.ne'] at h3

/-- `ℱ_k`-measurable pre-good event controlling martingale deviations, drift, epoch lengths, and
assortment support through epoch `k`. -/
def PreGood {N M : ℕ} (model : MNLAssortmentModel N M) (K T : ℕ) (C₀ : Fin M → ℝ)
    (τ₀ : ℕ) (A₀ B₀ ρ₀ : ℝ) (k : ℕ) (ω : EpochTraj N) : Prop :=
  (∀ m ≤ k, |martS model K T C₀ τ₀ m ω| ≤ ρ₀ / 2) ∧
  (∀ m ≤ k, ∀ j : Fin M,
    |martGamma model K T C₀ τ₀ A₀ B₀ m j ω +
        driftGamma model K T C₀ τ₀ A₀ B₀ m j ω| ≤ ρ₀ / 2) ∧
  (∀ r < k, (epochLength (ω (r + 1)).purchases : ℝ) ≤ (tRem T r ω : ℝ) / 2) ∧
  (∀ r < k, (ω (r + 1)).assortment.card ≤ K ∧
    ∀ i ∈ (ω (r + 1)).purchases, i ∈ (ω (r + 1)).assortment)

lemma preGood_def {N M : ℕ} (model : MNLAssortmentModel N M) (K T : ℕ) (C₀ : Fin M → ℝ)
    (τ₀ : ℕ) (A₀ B₀ ρ₀ : ℝ) (k : ℕ) (ω : EpochTraj N) :
    PreGood model K T C₀ τ₀ A₀ B₀ ρ₀ k ω =
      ((∀ m ≤ k, |martS model K T C₀ τ₀ m ω| ≤ ρ₀ / 2) ∧
       (∀ m ≤ k, ∀ j : Fin M,
         |martGamma model K T C₀ τ₀ A₀ B₀ m j ω +
             driftGamma model K T C₀ τ₀ A₀ B₀ m j ω| ≤ ρ₀ / 2) ∧
       (∀ r < k, (epochLength (ω (r + 1)).purchases : ℝ) ≤ (tRem T r ω : ℝ) / 2) ∧
       (∀ r < k, (ω (r + 1)).assortment.card ≤ K ∧
         ∀ i ∈ (ω (r + 1)).purchases, i ∈ (ω (r + 1)).assortment)) := by rfl

@[simp]
lemma preGood_iff {N M : ℕ} (model : MNLAssortmentModel N M) (K T : ℕ) (C₀ : Fin M → ℝ)
    (τ₀ : ℕ) (A₀ B₀ ρ₀ : ℝ) (k : ℕ) (ω : EpochTraj N) :
    PreGood model K T C₀ τ₀ A₀ B₀ ρ₀ k ω ↔
      (∀ m ≤ k, |martS model K T C₀ τ₀ m ω| ≤ ρ₀ / 2) ∧
      (∀ m ≤ k, ∀ j : Fin M,
        |martGamma model K T C₀ τ₀ A₀ B₀ m j ω +
            driftGamma model K T C₀ τ₀ A₀ B₀ m j ω| ≤ ρ₀ / 2) ∧
      (∀ r < k, (epochLength (ω (r + 1)).purchases : ℝ) ≤ (tRem T r ω : ℝ) / 2) ∧
      (∀ r < k, (ω (r + 1)).assortment.card ≤ K ∧
        ∀ i ∈ (ω (r + 1)).purchases, i ∈ (ω (r + 1)).assortment) := by rfl

/-- The pre-good event at step `k` is measurable with respect to `Filtration.piLE k`. -/
lemma preGood_measurableSet {N M : ℕ} (model : MNLAssortmentModel N M) (K T : ℕ)
    (C₀ : Fin M → ℝ) (τ₀ : ℕ) (A₀ B₀ ρ₀ : ℝ) (k : ℕ) :
    MeasurableSet[Filtration.piLE k]
      {ω : EpochTraj N | PreGood model K T C₀ τ₀ A₀ B₀ ρ₀ k ω} := by
  have hS := fun m ↦ martS_factors model K T C₀ τ₀ m
  have hG := fun m j ↦ martGamma_factors model K T C₀ τ₀ A₀ B₀ m j
  have hD := fun m j ↦ driftGamma_factors model K T C₀ τ₀ A₀ B₀ m j
  refine measurableSet_piLE_of_factor k ⟨fun h ↦
      (∀ m : Fin (k + 1),
        |(hS m.1).choose (frestrictLe₂ (π := fun _ : ℕ ↦ EpochOutcome N)
          (Nat.lt_succ_iff.mp m.2) h)| ≤ ρ₀ / 2) ∧
      (∀ m : Fin (k + 1), ∀ j : Fin M,
        |(hG m.1 j).choose (frestrictLe₂ (π := fun _ : ℕ ↦ EpochOutcome N)
          (Nat.lt_succ_iff.mp m.2) h) +
          (hD m.1 j).choose (frestrictLe₂ (π := fun _ : ℕ ↦ EpochOutcome N)
          (Nat.lt_succ_iff.mp m.2) h)| ≤ ρ₀ / 2) ∧
      (∀ r : Fin k,
        (epochLength (h ⟨r.1 + 1, mem_Iic.mpr r.2⟩).purchases : ℝ) ≤
          (tRemHist T r.1 (frestrictLe₂ (π := fun _ : ℕ ↦ EpochOutcome N) r.2.le h) : ℝ) / 2) ∧
      (∀ r : Fin k,
        (h ⟨r.1 + 1, mem_Iic.mpr r.2⟩).assortment.card ≤ K ∧
        ∀ i ∈ (h ⟨r.1 + 1, mem_Iic.mpr r.2⟩).purchases,
          i ∈ (h ⟨r.1 + 1, mem_Iic.mpr r.2⟩).assortment), fun ω ↦ ?_⟩
  have hS_eq : ∀ ω m (hm : m ≤ k),
      (hS m).choose (frestrictLe₂ (π := fun _ : ℕ ↦ EpochOutcome N) hm (frestrictLe k ω)) =
        martS model K T C₀ τ₀ m ω := fun ω m hm ↦ by
    rw [frestrictLe₂_frestrictLe hm]
    exact (congrFun (hS m).choose_spec ω).symm
  have hG_eq : ∀ ω m j (hm : m ≤ k),
      (hG m j).choose (frestrictLe₂ (π := fun _ : ℕ ↦ EpochOutcome N) hm (frestrictLe k ω)) =
        martGamma model K T C₀ τ₀ A₀ B₀ m j ω := fun ω m j hm ↦ by
    rw [frestrictLe₂_frestrictLe hm]
    exact (congrFun (hG m j).choose_spec ω).symm
  have hD_eq : ∀ ω m j (hm : m ≤ k),
      (hD m j).choose (frestrictLe₂ (π := fun _ : ℕ ↦ EpochOutcome N) hm (frestrictLe k ω)) =
        driftGamma model K T C₀ τ₀ A₀ B₀ m j ω := fun ω m j hm ↦ by
    rw [frestrictLe₂_frestrictLe hm]
    exact (congrFun (hD m j).choose_spec ω).symm
  rw [preGood_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun m ↦ ?_, fun m j ↦ ?_, fun r ↦ ?_, fun r ↦ h4 r.1 r.2⟩
    · rw [hS_eq]; exact h1 m.1 (Nat.lt_succ_iff.mp m.2)
    · rw [hG_eq, hD_eq]; exact h2 m.1 (Nat.lt_succ_iff.mp m.2) j
    · rw [frestrictLe₂_frestrictLe r.2.le, ← tRem_def]
      exact h3 r.1 r.2
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun m hm ↦ ?_, fun m hm j ↦ ?_, fun r hr ↦ ?_, fun r hr ↦ h4 ⟨r, hr⟩⟩
    · have h' := h1 ⟨m, Nat.lt_succ_of_le hm⟩
      rwa [hS_eq] at h'
    · have h' := h2 ⟨m, Nat.lt_succ_of_le hm⟩ j
      rwa [hG_eq, hD_eq] at h'
    · have h' := h3 ⟨r, hr⟩
      rwa [frestrictLe₂_frestrictLe, ← tRem_def] at h'

/-- Deterministic tracking consequences of `PreGood`: active prefixes, positive remaining
horizons, surrogate tracking bounds, `ρ₀ / 2`-tube membership, and linear inventory lower bounds
throughout `0 ≤ m ≤ k`. -/
theorem preGood_implies_activePrefix_and_tracking {N M : ℕ} (model : MNLAssortmentModel N M)
    {K : ℕ} {γ₀ : Fin M → ℝ} {A₀ B₀ γmin ρ₀ χ₀ : ℝ} {xF : Fin N → ℝ}
    {B : Fin N → PsiConstraintIdx N M}
    (hA : AssumptionsA1A2A3 model K γ₀ A₀ B₀ γmin ρ₀ χ₀ xF B)
    (T : ℕ) {k : ℕ} {ω : EpochTraj N}
    (hk : k + Bcut A₀ γmin < resolveNumEpochs model T xF)
    (hpg : PreGood model K T (fun j ↦ (T : ℝ) * γ₀ j) (resolveNumEpochs model T xF)
      A₀ B₀ ρ₀ k ω) :
    let C₀ : Fin M → ℝ := fun j ↦ (T : ℝ) * γ₀ j
    let τ₀ : ℕ := resolveNumEpochs model T xF
    (∀ m ≤ k, ActivePrefix model K T C₀ τ₀ m (frestrictLe m ω)) ∧
    (∀ m ≤ k, ∀ r < m, 0 < tRem T (r + 1) ω) ∧
    (∀ m ≤ k, tildeS model K T C₀ τ₀ xF m ω ≤ epochS T τ₀ m ω) ∧
    (∀ m ≤ k, ∀ j, tildeGamma model K T C₀ τ₀ A₀ B₀ γ₀ m j ω ≤ epochGamma model T C₀ m ω j) ∧
    (∀ m ≤ k, |tildeS model K T C₀ τ₀ xF m ω - mnlDenom model xF| ≤ ρ₀ / 2) ∧
    (∀ m ≤ k, ∀ j, |tildeGamma model K T C₀ τ₀ A₀ B₀ γ₀ m j ω - γ₀ j| ≤ ρ₀ / 2) ∧
    (∀ m ≤ k, ∀ j, (γmin / 2) * ((τ₀ - m : ℕ) : ℝ) ≤ cRem model C₀ m ω j) := by
  dsimp only
  set C₀ : Fin M → ℝ := fun j ↦ (T : ℝ) * γ₀ j
  set τ₀ : ℕ := resolveNumEpochs model T xF
  obtain ⟨hS_bd, hG_bd, hlen_bd, _⟩ := (preGood_iff _ _ _ _ _ _ _ _ _ _).mp hpg
  have hBcut : 2 ≤ Bcut A₀ γmin := two_le_Bcut A₀ γmin
  have hτ₀_pos : 1 ≤ τ₀ := by omega
  have hT_pos : 0 < T := lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega))
    (resolveNumEpochs_le_T hA T)
  have hx0 : ∀ i, 0 ≤ xF i := fun i ↦
    (((fluidFeasible_iff model K γ₀ xF).mp ((isFluidOptimal_iff model K γ₀ xF).mp hA.xF_opt).1).1
      i).1
  have hden_pos : 0 < mnlDenom model xF := mnlDenom_pos model hx0
  have hd_le : mnlDenom model xF ≤ (T : ℝ) / (τ₀ : ℝ) := by
    have hfl : (τ₀ : ℝ) ≤ (T : ℝ) / mnlDenom model xF := by
      rw [show τ₀ = Nat.floor ((T : ℝ) / mnlDenom model xF) from resolveNumEpochs_def model T xF]
      exact Nat.floor_le (div_nonneg (Nat.cast_nonneg T) hden_pos.le)
    rw [le_div_iff₀ (Nat.cast_pos.mpr hτ₀_pos)]
    linarith [(le_div_iff₀ hden_pos).mp hfl]
  have htS_tube : ∀ m ≤ k, |tildeS model K T C₀ τ₀ xF m ω - mnlDenom model xF| ≤ ρ₀ / 2 :=
    fun m hm ↦ by rw [abs_tildeS_sub_eq]; exact hS_bd m hm
  have htG_tube : ∀ m ≤ k, ∀ j, |tildeGamma model K T C₀ τ₀ A₀ B₀ γ₀ m j ω - γ₀ j| ≤ ρ₀ / 2 :=
    fun m hm j ↦ by rw [abs_tildeGamma_sub_eq]; exact hG_bd m hm j
  have htS_ge1 : ∀ m ≤ k, 1 ≤ tildeS model K T C₀ τ₀ xF m ω := fun m hm ↦ by
    have h1 := (abs_le.mp (htS_tube m hm)).1
    have h2 : 1 + ρ₀ < mnlDenom model xF := by rw [mnlDenom_def]; linarith [hA.denom_slack_gt_ρ₀]
    linarith [hA.ρ₀_pos]
  have htG_ge : ∀ m ≤ k, ∀ j, γmin / 2 ≤ tildeGamma model K T C₀ τ₀ A₀ B₀ γ₀ m j ω :=
    fun m hm j ↦ by
      have h1 := (abs_le.mp (htG_tube m hm j)).1
      linarith [hA.γmin_le_γ₀ j, hA.ρ₀_lt_γmin]
  have hact_all : ∀ m ≤ k, ActivePrefix model K T C₀ τ₀ m (frestrictLe m ω) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hmk
      have hact_lt : ∀ r < m, ActivePrefix model K T C₀ τ₀ r (frestrictLe r ω) :=
        fun r hr ↦ ih r hr (le_trans hr.le hmk)
      have htpos_lt : ∀ r < m, 0 < tRemHist T (r + 1) (frestrictLe (r + 1) ω) := fun r hr ↦ by
        have htr : 0 < tRem T r ω := by
          rw [tRem_def]; exact ((activePrefix_iff _ _ _ _ _ _ _).mp (hact_lt r hr)).2.1
        have htr_r : (0 : ℝ) < (tRem T r ω : ℝ) := Int.cast_pos.mpr htr
        have hlen := hlen_bd r (lt_of_lt_of_le hr hmk)
        have hcast : (tRem T (r + 1) ω : ℝ) =
            (tRem T r ω : ℝ) - (epochLength (ω (r + 1)).purchases : ℝ) := by
          exact_mod_cast tRem_succ T r ω
        have hpos_r : (0 : ℝ) < (tRem T (r + 1) ω : ℝ) := by linarith
        rw [← tRem_def]; exact Int.cast_pos.mp hpos_r
      have htm_pos : 0 < tRemHist T m (frestrictLe m ω) := by
        rcases Nat.eq_zero_or_pos m with rfl | hm_pos
        · rw [tRemHist_zero]; exact_mod_cast hT_pos
        · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm_pos)
          exact htpos_lt m' (Nat.lt_succ_self m')
      have hts_le := tracking_tildeS_le model K T C₀ τ₀ A₀ B₀ xF hτ₀_pos hA.A₀_nonneg hA.B₀_pos.le
        hA.A_le_A₀ hA.v_le_B₀ hd_le hact_lt htpos_lt
      have htG_le := tracking_tildeGamma_le model K T C₀ τ₀ A₀ B₀ γ₀ hT_pos hA.A₀_nonneg
        hA.B₀_pos.le hA.A_le_A₀ hA.v_le_B₀ (fun _ ↦ rfl) hact_lt htpos_lt
        (fun r hr ↦ by simpa only [← tRem_def] using hlen_bd r (lt_of_lt_of_le hr hmk))
      have hcm_nn : ∀ j, 0 ≤ cRemHist model C₀ m (frestrictLe m ω) j := fun j ↦ by
        have hgj := (htG_ge m hmk j).trans (htG_le j)
        rw [epochGamma_def, epochGammaHist_def,
          ite_eq_left_iff.mpr (fun hn ↦ absurd htm_pos hn)] at hgj
        have htm_r : (0 : ℝ) < (tRemHist T m (frestrictLe m ω) : ℝ) := Int.cast_pos.mpr htm_pos
        have hmul := (le_div_iff₀ htm_r).mp hgj
        linarith [mul_nonneg (half_pos hA.γmin_pos).le htm_r.le]
      rw [activePrefix_iff]
      exact ⟨by omega, htm_pos, hcm_nn,
        (htS_ge1 m hmk).trans (by simpa only [epochS_def] using hts_le)⟩
  have htpos_all : ∀ m ≤ k, ∀ r < m, 0 < tRem T (r + 1) ω := fun m hm r hr ↦ by
    have htr : 0 < tRem T r ω := by
      rw [tRem_def]
      exact ((activePrefix_iff _ _ _ _ _ _ _).mp (hact_all r (le_trans hr.le hm))).2.1
    have htr_r : (0 : ℝ) < (tRem T r ω : ℝ) := Int.cast_pos.mpr htr
    have hlen := hlen_bd r (lt_of_lt_of_le hr hm)
    have hcast : (tRem T (r + 1) ω : ℝ) =
        (tRem T r ω : ℝ) - (epochLength (ω (r + 1)).purchases : ℝ) := by
      exact_mod_cast tRem_succ T r ω
    have hpos_r : (0 : ℝ) < (tRem T (r + 1) ω : ℝ) := by linarith
    exact Int.cast_pos.mp hpos_r
  have htS_all : ∀ m ≤ k, tildeS model K T C₀ τ₀ xF m ω ≤ epochS T τ₀ m ω := fun m hm ↦
    tracking_tildeS_le model K T C₀ τ₀ A₀ B₀ xF hτ₀_pos hA.A₀_nonneg hA.B₀_pos.le
      hA.A_le_A₀ hA.v_le_B₀ hd_le (fun r hr ↦ hact_all r (le_trans hr.le hm))
      (fun r hr ↦ by rw [← tRem_def]; exact htpos_all m hm r hr)
  have htG_all : ∀ m ≤ k, ∀ j,
      tildeGamma model K T C₀ τ₀ A₀ B₀ γ₀ m j ω ≤ epochGamma model T C₀ m ω j := fun m hm ↦
    tracking_tildeGamma_le model K T C₀ τ₀ A₀ B₀ γ₀ hT_pos hA.A₀_nonneg hA.B₀_pos.le
      hA.A_le_A₀ hA.v_le_B₀ (fun _ ↦ rfl) (fun r hr ↦ hact_all r (le_trans hr.le hm))
      (fun r hr ↦ by rw [← tRem_def]; exact htpos_all m hm r hr)
      (fun r hr ↦ by simpa only [← tRem_def] using hlen_bd r (lt_of_lt_of_le hr hm))
  have hcRem_all : ∀ m ≤ k, ∀ j, (γmin / 2) * ((τ₀ - m : ℕ) : ℝ) ≤ cRem model C₀ m ω j :=
    fun m hm j ↦ by
      have hact := hact_all m hm
      have htm_pos : 0 < tRemHist T m (frestrictLe m ω) :=
        ((activePrefix_iff _ _ _ _ _ _ _).mp hact).2.1
      have htm_r : (0 : ℝ) < (tRemHist T m (frestrictLe m ω) : ℝ) := Int.cast_pos.mpr htm_pos
      have hgj := (htG_ge m hm j).trans (htG_all m hm j)
      rw [epochGamma_def, epochGammaHist_def,
        ite_eq_left_iff.mpr (fun hn ↦ absurd htm_pos hn)] at hgj
      rw [cRem_def]
      exact (mul_le_mul_of_nonneg_left hact.tRemHist_ge_real
        (half_pos hA.γmin_pos).le).trans ((le_div_iff₀ htm_r).mp hgj)
  exact ⟨hact_all, htpos_all, htS_all, htG_all, htS_tube, htG_tube, hcRem_all⟩

/-- Failure probability bound for the pre-good event at any epoch `k` prior to the `Bcut`
terminal window. -/
theorem preGood_failure_prob_le {N M : ℕ} (model : MNLAssortmentModel N M)
    {K : ℕ} {γ₀ : Fin M → ℝ} {A₀ B₀ γmin ρ₀ χ₀ : ℝ} {xF : Fin N → ℝ}
    {B : Fin N → PsiConstraintIdx N M}
    (hA : AssumptionsA1A2A3 model K γ₀ A₀ B₀ γmin ρ₀ χ₀ xF B)
    (T : ℕ) {k : ℕ} (hk : k + Bcut A₀ γmin < resolveNumEpochs model T xF) :
    let C₀ : Fin M → ℝ := fun j ↦ (T : ℝ) * γ₀ j
    let τ₀ : ℕ := resolveNumEpochs model T xF
    (resolveMeasure model K T C₀ τ₀).real
        {ω | ¬PreGood model K T C₀ τ₀ A₀ B₀ ρ₀ k ω} ≤
      (160 * ((M : ℝ) + 1) * (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 4) /
        (((τ₀ - k : ℕ) : ℝ) * ρ₀ ^ 2) +
      384 * (1 + B₀ * (K : ℝ)) ^ 4 / ((τ₀ - k : ℕ) : ℝ) ^ 3 := by
  classical
  dsimp only
  set C₀ : Fin M → ℝ := fun j ↦ (T : ℝ) * γ₀ j
  set τ₀ : ℕ := resolveNumEpochs model T xF
  set P := resolveMeasure model K T C₀ τ₀
  have hBcut : 2 ≤ Bcut A₀ γmin := two_le_Bcut A₀ γmin
  have hk_lt : k < τ₀ := by omega
  have hρ₀_pos := hA.ρ₀_pos
  have hρ_half_le : ρ₀ / 2 ≤ 1 + B₀ * (K : ℝ) := by linarith [(one_le_K_and_ρ₀_lt hA).2.1]
  set ES : Set (EpochTraj N) := {ω | ∃ m ≤ k, (ρ₀ / 2) ^ 2 < (martS model K T C₀ τ₀ m ω) ^ 2}
  set EG : Fin M → Set (EpochTraj N) := fun j ↦
    {ω | ∃ m ≤ k, ((ρ₀ / 2) / 2) ^ 2 < (martGamma model K T C₀ τ₀ A₀ B₀ m j ω) ^ 2}
  set ED : Fin M → Set (EpochTraj N) := fun j ↦
    {ω | (ρ₀ / 2) / 2 < |driftGamma model K T C₀ τ₀ A₀ B₀ k j ω|}
  set EL : ℕ → Set (EpochTraj N) := fun r ↦
    {ω | ActivePrefix model K T C₀ τ₀ r (frestrictLe r ω) ∧
      (tRem T r ω : ℝ) / 2 < (epochLength (ω (r + 1)).purchases : ℝ)}
  set ESupp : ℕ → Set (EpochTraj N) := fun r ↦
    {ω | ¬((ω (r + 1)).assortment.card ≤ K ∧
      ∀ i ∈ (ω (r + 1)).purchases, i ∈ (ω (r + 1)).assortment)}
  have hcover : {ω | ¬PreGood model K T C₀ τ₀ A₀ B₀ ρ₀ k ω} ⊆
      (ES ∪ (⋃ j : Fin M, EG j ∪ ED j)) ∪
        ((⋃ r ∈ Finset.range k, EL r) ∪ (⋃ r ∈ Finset.range k, ESupp r)) := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hnot
    rcases hnot with ⟨⟨hnS, hnGD⟩, ⟨hnL, hnSupp⟩⟩
    have h1 : ∀ m ≤ k, |martS model K T C₀ τ₀ m ω| ≤ ρ₀ / 2 := fun m hm ↦ by
      by_contra hgt
      exact hnS ⟨m, hm, by
        simpa only [sq_abs] using pow_lt_pow_left₀ (lt_of_not_ge hgt) (by positivity) two_ne_zero⟩
    have h2 : ∀ m ≤ k, ∀ j : Fin M,
        |martGamma model K T C₀ τ₀ A₀ B₀ m j ω +
          driftGamma model K T C₀ τ₀ A₀ B₀ m j ω| ≤ ρ₀ / 2 := fun m hm j ↦ by
      have hnj := hnGD j
      have hmg : |martGamma model K T C₀ τ₀ A₀ B₀ m j ω| ≤ (ρ₀ / 2) / 2 := by
        by_contra hgt
        exact hnj.1 ⟨m, hm, by
          simpa only [sq_abs] using pow_lt_pow_left₀ (lt_of_not_ge hgt) (by positivity) two_ne_zero⟩
      have hd_k : |driftGamma model K T C₀ τ₀ A₀ B₀ k j ω| ≤ (ρ₀ / 2) / 2 := not_lt.mp hnj.2
      rw [abs_of_nonneg (driftGamma_nonneg model K T C₀ τ₀ A₀ B₀ k j ω)] at hd_k
      have hd_m : |driftGamma model K T C₀ τ₀ A₀ B₀ m j ω| ≤ (ρ₀ / 2) / 2 := by
        rw [abs_of_nonneg (driftGamma_nonneg model K T C₀ τ₀ A₀ B₀ m j ω)]
        exact (driftGamma_mono model K T C₀ τ₀ A₀ B₀ hm j ω).trans hd_k
      linarith [abs_add_le (martGamma model K T C₀ τ₀ A₀ B₀ m j ω)
        (driftGamma model K T C₀ τ₀ A₀ B₀ m j ω)]
    have h4 : ∀ r < k, (ω (r + 1)).assortment.card ≤ K ∧
        ∀ i ∈ (ω (r + 1)).purchases, i ∈ (ω (r + 1)).assortment := fun r hr ↦ by
      by_contra hbad; exact hnSupp r (Finset.mem_range.mpr hr) hbad
    have h3 : ∀ r < k, (epochLength (ω (r + 1)).purchases : ℝ) ≤ (tRem T r ω : ℝ) / 2 := by
      by_contra hbad
      push Not at hbad
      let r₀ := Nat.find hbad
      have hr₀ := Nat.find_spec hbad
      have hpg_r₀ : PreGood model K T C₀ τ₀ A₀ B₀ ρ₀ r₀ ω := by
        rw [preGood_iff]
        refine ⟨fun m hm ↦ h1 m (le_trans hm hr₀.1.le),
          fun m hm j ↦ h2 m (le_trans hm hr₀.1.le) j, fun r hr ↦ ?_,
          fun r hr ↦ h4 r (lt_trans hr hr₀.1)⟩
        by_contra hgt
        exact Nat.find_min hbad hr ⟨lt_trans hr hr₀.1, lt_of_not_ge hgt⟩
      have hact_r₀ := (preGood_implies_activePrefix_and_tracking model hA T
        (by omega : r₀ + Bcut A₀ γmin < resolveNumEpochs model T xF) hpg_r₀).1 r₀ le_rfl
      exact hnL r₀ (Finset.mem_range.mpr hr₀.1) ⟨hact_r₀, hr₀.2⟩
    exact hω ((preGood_iff _ _ _ _ _ _ _ _ _ _).mpr ⟨h1, h2, h3, h4⟩)
  obtain ⟨hP_ES0, hP_EG0, hP_ED0⟩ := prob_mart_drift_exceed_le model K T C₀ hk_lt hA.A₀_nonneg
    hA.B₀_pos.le hA.A_le_A₀ hA.v_le_B₀ (half_pos hρ₀_pos) hρ_half_le
  set U : ℝ := (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 4 / (((τ₀ - k : ℕ) : ℝ) * ρ₀ ^ 2)
  have hU_nn : 0 ≤ U := by positivity
  have hU_half : (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 4 /
      (((τ₀ - k : ℕ) : ℝ) * (ρ₀ / 2) ^ 2) = 4 * U := by dsimp only [U]; ring
  have hP_ES : P.real ES ≤ 16 * U := by rw [hU_half] at hP_ES0; linarith
  have hP_EG : ∀ j : Fin M, P.real (EG j) ≤ 64 * U := fun j ↦ by
    have := hP_EG0 j; rw [hU_half] at this; linarith
  have hP_ED : ∀ j : Fin M, P.real (ED j) ≤ 96 * U := fun j ↦ by
    have := hP_ED0 j; rw [hU_half] at this; linarith
  have hP_EL : P.real (⋃ r ∈ Finset.range k, EL r) ≤
      384 * (1 + B₀ * (K : ℝ)) ^ 4 / ((τ₀ - k : ℕ) : ℝ) ^ 3 := by
    set u : ℝ := ((τ₀ - k : ℕ) : ℝ)
    have hu_pos : 0 < u := by dsimp only [u]; exact_mod_cast (by omega : 0 < τ₀ - k)
    have hsum_inv4 : ∑ r ∈ Finset.range k, 1 / (((τ₀ - r : ℕ) : ℝ) ^ 4) ≤ 1 / u ^ 3 := by
      calc ∑ r ∈ Finset.range k, 1 / (((τ₀ - r : ℕ) : ℝ) ^ 4)
          ≤ ∑ r ∈ Finset.range k, (1 / u ^ 2) * (1 / (((τ₀ - r : ℕ) : ℝ) ^ 2)) := by
            refine Finset.sum_le_sum fun r hr ↦ ?_
            have hr_lt : r < k := Finset.mem_range.mp hr
            have huv : u ≤ ((τ₀ - r : ℕ) : ℝ) := by
              dsimp only [u]; exact_mod_cast (by omega : τ₀ - k ≤ τ₀ - r)
            have hv_pos : (0 : ℝ) < ((τ₀ - r : ℕ) : ℝ) := lt_of_lt_of_le hu_pos huv
            have hsq : u ^ 2 ≤ ((τ₀ - r : ℕ) : ℝ) ^ 2 :=
              pow_le_pow_left₀ hu_pos.le huv 2
            have hden : u ^ 2 * ((τ₀ - r : ℕ) : ℝ) ^ 2 ≤ ((τ₀ - r : ℕ) : ℝ) ^ 4 := by
              calc u ^ 2 * ((τ₀ - r : ℕ) : ℝ) ^ 2
                  ≤ ((τ₀ - r : ℕ) : ℝ) ^ 2 * ((τ₀ - r : ℕ) : ℝ) ^ 2 :=
                    mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
                _ = ((τ₀ - r : ℕ) : ℝ) ^ 4 := by ring
            have hdiv := div_le_div_of_nonneg_left zero_le_one (by positivity) hden
            exact hdiv.trans_eq (by ring)
        _ = (1 / u ^ 2) * ∑ r ∈ Finset.range k, 1 / (((τ₀ - r : ℕ) : ℝ) ^ 2) := by
            rw [← Finset.mul_sum]
        _ ≤ (1 / u ^ 2) * (1 / u) :=
            mul_le_mul_of_nonneg_left (sum_inv_sq_le_one_div hk_lt) (by positivity)
        _ = 1 / u ^ 3 := by ring
    have hB₀_nn := hA.B₀_pos.le
    calc P.real (⋃ r ∈ Finset.range k, EL r)
        ≤ ∑ r ∈ Finset.range k, P.real (EL r) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ r ∈ Finset.range k,
            384 * (1 + B₀ * (K : ℝ)) ^ 4 * (1 / (((τ₀ - r : ℕ) : ℝ) ^ 4)) :=
          Finset.sum_le_sum fun r hr ↦
            (epochLength_tail_prob_le model K T C₀ (lt_trans (Finset.mem_range.mp hr) hk_lt)
              hB₀_nn hA.v_le_B₀).trans_eq (by ring)
      _ = 384 * (1 + B₀ * (K : ℝ)) ^ 4 *
            ∑ r ∈ Finset.range k, 1 / (((τ₀ - r : ℕ) : ℝ) ^ 4) := by
          rw [← Finset.mul_sum]
      _ ≤ 384 * (1 + B₀ * (K : ℝ)) ^ 4 * (1 / u ^ 3) :=
          mul_le_mul_of_nonneg_left hsum_inv4 (by positivity)
      _ = 384 * (1 + B₀ * (K : ℝ)) ^ 4 / u ^ 3 := by ring
  have hP_ESupp : P.real (⋃ r ∈ Finset.range k, ESupp r) ≤ 0 := by
    calc P.real (⋃ r ∈ Finset.range k, ESupp r)
        ≤ ∑ r ∈ Finset.range k, P.real (ESupp r) := measureReal_biUnion_finset_le _ _
      _ = ∑ _r ∈ Finset.range k, (0 : ℝ) :=
          Finset.sum_congr rfl fun r hr ↦
            epochSupport_prob_zero model K T C₀ (lt_trans (Finset.mem_range.mp hr) hk_lt)
      _ = 0 := by simp
  calc P.real {ω | ¬PreGood model K T C₀ τ₀ A₀ B₀ ρ₀ k ω}
      ≤ P.real ((ES ∪ (⋃ j : Fin M, EG j ∪ ED j)) ∪
          ((⋃ r ∈ Finset.range k, EL r) ∪ (⋃ r ∈ Finset.range k, ESupp r))) :=
        measureReal_mono hcover
    _ ≤ P.real (ES ∪ (⋃ j : Fin M, EG j ∪ ED j)) +
          P.real ((⋃ r ∈ Finset.range k, EL r) ∪ (⋃ r ∈ Finset.range k, ESupp r)) :=
        measureReal_union_le _ _
    _ ≤ (P.real ES + P.real (⋃ j : Fin M, EG j ∪ ED j)) +
          (P.real (⋃ r ∈ Finset.range k, EL r) + P.real (⋃ r ∈ Finset.range k, ESupp r)) :=
        add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _)
    _ ≤ (P.real ES + ∑ j : Fin M, (P.real (EG j) + P.real (ED j))) +
          (384 * (1 + B₀ * (K : ℝ)) ^ 4 / ((τ₀ - k : ℕ) : ℝ) ^ 3 + 0) := by
        refine add_le_add (add_le_add le_rfl ?_) (add_le_add hP_EL hP_ESupp)
        calc P.real (⋃ j : Fin M, EG j ∪ ED j)
            ≤ ∑ j : Fin M, P.real (EG j ∪ ED j) := by
              simpa only [Finset.mem_univ, Set.iUnion_true] using
                measureReal_biUnion_finset_le (μ := P) (Finset.univ : Finset (Fin M))
                  (fun j ↦ EG j ∪ ED j)
          _ ≤ ∑ j : Fin M, (P.real (EG j) + P.real (ED j)) :=
              Finset.sum_le_sum fun j _ ↦ measureReal_union_le _ _
    _ ≤ (16 * U + ∑ _j : Fin M, (64 * U + 96 * U)) +
          384 * (1 + B₀ * (K : ℝ)) ^ 4 / ((τ₀ - k : ℕ) : ℝ) ^ 3 := by
        rw [add_zero]
        exact add_le_add (add_le_add hP_ES (Finset.sum_le_sum fun j _ ↦
          add_le_add (hP_EG j) (hP_ED j))) le_rfl
    _ = (16 + 160 * (M : ℝ)) * U +
          384 * (1 + B₀ * (K : ℝ)) ^ 4 / ((τ₀ - k : ℕ) : ℝ) ^ 3 := by
        simp [Finset.sum_const]; ring
    _ ≤ (160 * ((M : ℝ) + 1)) * U +
          384 * (1 + B₀ * (K : ℝ)) ^ 4 / ((τ₀ - k : ℕ) : ℝ) ^ 3 :=
        add_le_add (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) M]) hU_nn)
          le_rfl
    _ = (160 * ((M : ℝ) + 1) * (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 4) /
          (((τ₀ - k : ℕ) : ℝ) * ρ₀ ^ 2) +
        384 * (1 + B₀ * (K : ℝ)) ^ 4 / ((τ₀ - k : ℕ) : ℝ) ^ 3 := by
        dsimp only [U]; ring

/-- Simplified failure probability bound for `PreGood` when `1 + B₀ K ≤ τ₀ - k`. -/
theorem preGood_failure_prob_le_of_le {N M : ℕ} (model : MNLAssortmentModel N M)
    {K : ℕ} {γ₀ : Fin M → ℝ} {A₀ B₀ γmin ρ₀ χ₀ : ℝ} {xF : Fin N → ℝ}
    {B : Fin N → PsiConstraintIdx N M}
    (hA : AssumptionsA1A2A3 model K γ₀ A₀ B₀ γmin ρ₀ χ₀ xF B)
    (T : ℕ) {k : ℕ} (hk : k + Bcut A₀ γmin < resolveNumEpochs model T xF)
    (hku : 1 + B₀ * (K : ℝ) ≤ ((resolveNumEpochs model T xF - k : ℕ) : ℝ)) :
    let C₀ : Fin M → ℝ := fun j ↦ (T : ℝ) * γ₀ j
    let τ₀ : ℕ := resolveNumEpochs model T xF
    (resolveMeasure model K T C₀ τ₀).real
        {ω | ¬PreGood model K T C₀ τ₀ A₀ B₀ ρ₀ k ω} ≤
      (544 * ((M : ℝ) + 1) * (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 4) /
        (((τ₀ - k : ℕ) : ℝ) * ρ₀ ^ 2) := by
  dsimp only
  set C₀ : Fin M → ℝ := fun j ↦ (T : ℝ) * γ₀ j
  set τ₀ : ℕ := resolveNumEpochs model T xF
  set u : ℝ := ((τ₀ - k : ℕ) : ℝ)
  have hBcut : 2 ≤ Bcut A₀ γmin := two_le_Bcut A₀ γmin
  have hu_pos : 0 < u := by dsimp only [u]; exact_mod_cast (by omega : 0 < τ₀ - k)
  have hρ₀_pos := hA.ρ₀_pos
  have hA₀_nn := hA.A₀_nonneg
  have hB₀_nn := hA.B₀_pos.le
  have hbase := preGood_failure_prob_le model hA T hk
  have hρ_lt := (one_le_K_and_ρ₀_lt hA).2.1
  have hρ_le_u : ρ₀ ≤ u := by dsimp only [u]; linarith
  have hρ2_le_u2 : ρ₀ ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hρ₀_pos.le hρ_le_u 2
  have hden_le : u * ρ₀ ^ 2 ≤ u ^ 3 := by
    calc u * ρ₀ ^ 2 ≤ u * u ^ 2 := mul_le_mul_of_nonneg_left hρ2_le_u2 hu_pos.le
      _ = u ^ 3 := by ring
  have hinv_le : 1 / u ^ 3 ≤ 1 / (u * ρ₀ ^ 2) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) hden_le
  have h1M : (1 : ℝ) ≤ (M : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) M]
  have h1A : (1 : ℝ) ≤ (1 + A₀) ^ 2 := one_le_pow₀ (by linarith)
  have h1MA : (1 : ℝ) ≤ ((M : ℝ) + 1) * (1 + A₀) ^ 2 :=
    one_le_mul_of_one_le_of_one_le h1M h1A
  have htail : 384 * (1 + B₀ * (K : ℝ)) ^ 4 / u ^ 3 ≤
      (384 * ((M : ℝ) + 1) * (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 4) / (u * ρ₀ ^ 2) := by
    calc 384 * (1 + B₀ * (K : ℝ)) ^ 4 / u ^ 3
        = (384 * (1 + B₀ * (K : ℝ)) ^ 4) * (1 / u ^ 3) := by ring
      _ ≤ (384 * ((M : ℝ) + 1) * (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 4) *
            (1 / (u * ρ₀ ^ 2)) := by
          refine mul_le_mul ?_ hinv_le (by positivity) (by positivity)
          have hnn : 0 ≤ 384 * (1 + B₀ * (K : ℝ)) ^ 4 := by positivity
          calc 384 * (1 + B₀ * (K : ℝ)) ^ 4
              ≤ (384 * (1 + B₀ * (K : ℝ)) ^ 4) * (((M : ℝ) + 1) * (1 + A₀) ^ 2) :=
                le_mul_of_one_le_right hnn h1MA
            _ = 384 * ((M : ℝ) + 1) * (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 4 := by ring
      _ = (384 * ((M : ℝ) + 1) * (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 4) / (u * ρ₀ ^ 2) := by
          ring
  calc (resolveMeasure model K T C₀ τ₀).real
        {ω | ¬PreGood model K T C₀ τ₀ A₀ B₀ ρ₀ k ω}
      ≤ (160 * ((M : ℝ) + 1) * (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 4) / (u * ρ₀ ^ 2) +
          384 * (1 + B₀ * (K : ℝ)) ^ 4 / u ^ 3 := hbase
    _ ≤ (160 * ((M : ℝ) + 1) * (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 4) / (u * ρ₀ ^ 2) +
          (384 * ((M : ℝ) + 1) * (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 4) / (u * ρ₀ ^ 2) :=
        add_le_add le_rfl htail
    _ = (544 * ((M : ℝ) + 1) * (1 + A₀) ^ 2 * (1 + B₀ * (K : ℝ)) ^ 4) / (u * ρ₀ ^ 2) := by
        ring

end PreGoodEvent

end

end Papers.arxiv_2407_05564
