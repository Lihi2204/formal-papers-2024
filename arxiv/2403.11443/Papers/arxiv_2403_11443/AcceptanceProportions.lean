module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dipayan Banerjee, Alan Erera, Alejandro
   Toriello, "On Linear Threshold Policies for Continuous-Time Dynamic Yield Management",
   arXiv:2403.11443, https://arxiv.org/abs/2403.11443. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_11443.RegimeBounds

import PaperLib.Probability.Martingale.OptionalStopping.DriftWaitingTime
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Probability.HasLaw
import TauCeti.Probability.Distributions.Poisson.Mixed.Basic

/-!
# Online Acceptance Proportions in the High- and Low-Inventory Regimes (Section 2.5)

Formalizes Section 2.5 of Banerjee, Erera, and Toriello (`arXiv:2403.11443v1`) under standard Lean
axioms: `acceptedOnline`, `expectedOnlineAcceptProportion`, Poisson moments, pathwise accept-all
and reject-all characterizations, and convergence to DLP optima `z₂* = 1` (`α > λ₁ + λ₂`) and
`z₂* = 0` (`0 < α < λ₁ < β`).

## Source correspondence

- `_main.tex` (`arXiv:2403.11443v1`), Section 2.5 (lines 445–446)
  and `\eqref{baseDLP}` (line 157): all declarations in this module.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2403_11443

/-! ### 1. Online Acceptance Count, Expected Proportion, and Poisson Moments -/

/-- Number of online customers accepted by the `β`-LT policy over `[0, T]` from initial
inventory `n` on arrival realization `(μ₁, μ₂)`. -/
noncomputable def acceptedOnline (β : ℝ) (n : ℕ) (μ₁ μ₂ : Measure ℝ≥0) (T : ℝ≥0) : ℕ :=
  (ltEvalList β T (n : ℤ) (arrivalEvents μ₁ μ₂ T)).2.2.2

/-- Definitional unfolding of `acceptedOnline`. -/
theorem acceptedOnline_def : acceptedOnline =
    fun (β : ℝ) (n : ℕ) (μ₁ μ₂ : Measure ℝ≥0) (T : ℝ≥0) ↦
      (ltEvalList β T (n : ℤ) (arrivalEvents μ₁ μ₂ T)).2.2.2 := by rfl

/-- Pointwise evaluation of `acceptedOnline`. -/
@[simp] theorem acceptedOnline_apply (β : ℝ) (n : ℕ) (μ₁ μ₂ : Measure ℝ≥0) (T : ℝ≥0) :
    acceptedOnline β n μ₁ μ₂ T = (ltEvalList β T (n : ℤ) (arrivalEvents μ₁ μ₂ T)).2.2.2 := by
  rfl

/-- Expected online acceptance proportion `𝔼[acceptedOnline] / (λ₂ * T)` of the `β`-LT policy
under arrival rates `(lam₁, lam₂)`, initial inventory `n`, and horizon `T`. -/
noncomputable def expectedOnlineAcceptProportion (lam₁ lam₂ : ℝ≥0) (β : ℝ) (n : ℕ)
    (T : ℝ≥0) : ℝ :=
  (∫ ω, (acceptedOnline β n ω.1 ω.2 T : ℝ) ∂canonicalTwoClassMeasure lam₁ lam₂) /
    ((lam₂ : ℝ) * (T : ℝ))

/-- Definitional unfolding of `expectedOnlineAcceptProportion`. -/
theorem expectedOnlineAcceptProportion_def : expectedOnlineAcceptProportion =
    fun (lam₁ lam₂ : ℝ≥0) (β : ℝ) (n : ℕ) (T : ℝ≥0) ↦
      (∫ ω, (acceptedOnline β n ω.1 ω.2 T : ℝ) ∂canonicalTwoClassMeasure lam₁ lam₂) /
        ((lam₂ : ℝ) * (T : ℝ)) := by rfl

/-- Pointwise evaluation of `expectedOnlineAcceptProportion`. -/
@[simp] theorem expectedOnlineAcceptProportion_apply (lam₁ lam₂ : ℝ≥0) (β : ℝ) (n : ℕ)
    (T : ℝ≥0) : expectedOnlineAcceptProportion lam₁ lam₂ β n T =
      (∫ ω, (acceptedOnline β n ω.1 ω.2 T : ℝ) ∂canonicalTwoClassMeasure lam₁ lam₂) /
        ((lam₂ : ℝ) * (T : ℝ)) := by rfl

private theorem length_filter_arrivalEvents_eq (μ₁ μ₂ : Measure ℝ≥0) (T : ℝ≥0) (b : Bool) :
    ((arrivalEvents μ₁ μ₂ T).filter (fun ev ↦ cond b ev.2 (!ev.2))).length =
      if b then arrivalCount μ₁ T else arrivalCount μ₂ T := by
  have hperm := (List.mergeSort_perm (offlineEvents μ₁ T ++ onlineEvents μ₂ T)
    (fun a b ↦ decide (a.1 ≤ b.1))).filter (fun ev ↦ cond b ev.2 (!ev.2))
  have hf (μ : Measure ℝ≥0) (c : Bool) :
      ((List.range (arrivalCount μ T)).map (fun k ↦ ((μ.occurrenceTime k).toNNReal, c))).filter
        (fun ev ↦ cond b ev.2 (!ev.2)) = if c == b then (List.range (arrivalCount μ T)).map
          (fun k ↦ ((μ.occurrenceTime k).toNNReal, c)) else [] := by
    cases b <;> cases c <;> simp [List.filter_eq_nil_iff, List.filter_eq_self]
  rw [arrivalEvents_def, hperm.length_eq, List.filter_append, offlineEvents_def, onlineEvents_def,
    hf μ₁ true, hf μ₂ false]
  cases b <;> simp [List.length_map, List.length_range]

/-- Number of accepted online arrivals never exceeds total online arrivals `arrivalCount μ₂ T`.
-/
theorem acceptedOnline_le_arrivalCount (β : ℝ) (n : ℕ) (μ₁ μ₂ : Measure ℝ≥0) (T : ℝ≥0) :
    acceptedOnline β n μ₁ μ₂ T ≤ arrivalCount μ₂ T := by
  have h := (ltEvalList_invariants β T n (arrivalEvents μ₁ μ₂ T)).2.2.1
  have hlen := length_filter_arrivalEvents_eq μ₁ μ₂ T false
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.cond_false] at hlen
  simpa [acceptedOnline_apply, hlen] using h

private theorem aemeasurable_acceptedOnline (lam₁ lam₂ : ℝ≥0) (β : ℝ) (n : ℕ) (T : ℝ≥0) :
    AEMeasurable (fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦ acceptedOnline β n ω.1 ω.2 T)
      (canonicalTwoClassMeasure lam₁ lam₂) :=
  (Measurable.of_discrete : Measurable (fun st : ℕ × ℤ × ℕ × ℕ ↦ st.2.2.2)).comp_aemeasurable
    (aemeasurable_ltEvalList (isPoissonRandomMeasure_fst_canonicalTwoClass lam₁ lam₂)
      (isPoissonRandomMeasure_snd_canonicalTwoClass lam₁ lam₂)
      (indepFun_canonicalTwoClass lam₁ lam₂) β T n)

/-- The real-valued accepted online count is integrable under `canonicalTwoClassMeasure`. -/
theorem integrable_acceptedOnline (lam₁ lam₂ : ℝ≥0) (β : ℝ) (n : ℕ) (T : ℝ≥0) :
    Integrable (fun ω ↦ (acceptedOnline β n ω.1 ω.2 T : ℝ))
      (canonicalTwoClassMeasure lam₁ lam₂) :=
  (integrable_arrivalCount (isPoissonRandomMeasure_snd_canonicalTwoClass lam₁ lam₂) T).mono'
    (Measurable.of_discrete.comp_aemeasurable
      (aemeasurable_acceptedOnline lam₁ lam₂ β n T)).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact Nat.cast_le.mpr (acceptedOnline_le_arrivalCount β n ω.1 ω.2 T))

private theorem memLp_arrivalCount_snd (lam₁ lam₂ T : ℝ≥0) :
    MemLp (fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦ (arrivalCount ω.2 T : ℝ)) 2
      (canonicalTwoClassMeasure lam₁ lam₂) := by
  refine (hasLaw_arrivalCount
    (isPoissonRandomMeasure_snd_canonicalTwoClass lam₁ lam₂) T).memLp_comp ?_
  rw [← mixedPoissonMeasure_dirac (lam₂ * T)]
  exact memLp_two_natCast_mixedPoissonMeasure_iff.mpr
    ((memLp_const ((lam₂ * T : ℝ≥0) : ℝ)).ae_eq (by rw [EventuallyEq, ae_dirac_eq]; rfl))

/-- Expected number of online arrivals during `[0, T]` equals `λ₂ * T`. -/
theorem integral_arrivalCount_snd (lam₁ lam₂ T : ℝ≥0) :
    ∫ ω, (arrivalCount ω.2 T : ℝ) ∂canonicalTwoClassMeasure lam₁ lam₂ = (lam₂ : ℝ) * (T : ℝ) := by
  have hlaw := hasLaw_arrivalCount (isPoissonRandomMeasure_snd_canonicalTwoClass lam₁ lam₂) T
  change ∫ ω, ((Nat.cast : ℕ → ℝ) ∘ fun ω ↦ arrivalCount ω.2 T) ω
      ∂canonicalTwoClassMeasure lam₁ lam₂ = _
  rw [hlaw.integral_comp Measurable.of_discrete.aestronglyMeasurable,
    ← mixedPoissonMeasure_dirac (lam₂ * T),
    integral_natCast_mixedPoissonMeasure (Measure.dirac (lam₂ * T)),
    integral_dirac (fun x : ℝ≥0 ↦ (x : ℝ)) (lam₂ * T), NNReal.coe_mul]

/-- The squared online arrival count is integrable under `canonicalTwoClassMeasure`, with second
moment `(λ₂ * T)^2 + λ₂ * T`. -/
theorem integrable_sq_arrivalCount_snd (lam₁ lam₂ T : ℝ≥0) :
    Integrable (fun ω ↦ (arrivalCount ω.2 T : ℝ) ^ 2) (canonicalTwoClassMeasure lam₁ lam₂) ∧
      ∫ ω, (arrivalCount ω.2 T : ℝ) ^ 2 ∂canonicalTwoClassMeasure lam₁ lam₂ =
        ((lam₂ : ℝ) * (T : ℝ)) ^ 2 + (lam₂ : ℝ) * (T : ℝ) := by
  refine ⟨(memLp_arrivalCount_snd lam₁ lam₂ T).integrable_sq, ?_⟩
  have hlaw := hasLaw_arrivalCount (isPoissonRandomMeasure_snd_canonicalTwoClass lam₁ lam₂) T
  change ∫ ω, ((fun k : ℕ ↦ (k : ℝ) ^ 2) ∘ fun ω ↦ arrivalCount ω.2 T) ω
      ∂canonicalTwoClassMeasure lam₁ lam₂ = _
  rw [hlaw.integral_comp Measurable.of_discrete.aestronglyMeasurable,
    ← mixedPoissonMeasure_dirac (lam₂ * T), integral_natCast_sq_mixedPoissonMeasure
      ((memLp_const ((lam₂ * T : ℝ≥0) : ℝ)).ae_eq (by rw [EventuallyEq, ae_dirac_eq]; rfl)),
    integral_dirac (fun x : ℝ≥0 ↦ (x : ℝ) ^ 2) (lam₂ * T),
    integral_dirac (fun x : ℝ≥0 ↦ (x : ℝ)) (lam₂ * T), NNReal.coe_mul]

/-! ### 2. Pathwise Acceptance Characterizations Above and Below the `β`-Line -/

private theorem prefix_append_singleton_eq_arrivalEvents' {μ₁ μ₂ : Measure ℝ≥0}
    (hcfg : IsSimpleDisjointConfig μ₁ μ₂) {u : ℝ≥0} (xs suf : List (ℝ≥0 × Bool))
    (ev : ℝ≥0 × Bool) (heq : arrivalEvents μ₁ μ₂ u = xs ++ ev :: suf) :
    xs ++ [ev] = arrivalEvents μ₁ μ₂ ev.1 := by
  have hvu : ev.1 ≤ u :=
    ((mem_arrivalEvents_iff hcfg u ev).mp (heq ▸ List.mem_append_right xs List.mem_cons_self)).1.2
  have hp := pairwise_lt_arrivalEvents hcfg u; rw [heq] at hp
  have hf_xs : xs.filter (fun x ↦ decide (x.1 ≤ ev.1)) = xs := List.filter_eq_self.mpr fun x hx ↦
    decide_eq_true ((List.pairwise_append.mp hp).2.2 x hx ev List.mem_cons_self).le
  have hf_suf : suf.filter (fun x ↦ decide (x.1 ≤ ev.1)) = [] := List.filter_eq_nil_iff.mpr
    fun y hy ↦ by simp only [decide_eq_true_eq, not_le]
                  exact (List.pairwise_cons.mp (List.pairwise_append.mp hp).2.1).1 y hy
  rw [← filter_le_arrivalEvents hcfg hvu, heq, List.filter_append, List.filter_cons]
  simp [hf_xs, hf_suf]

private theorem prefix_offline_eq_arrivalCount_of_online' {μ₁ μ₂ : Measure ℝ≥0}
    (hcfg : IsSimpleDisjointConfig μ₁ μ₂) {u v : ℝ≥0} (xs suf : List (ℝ≥0 × Bool))
    (heq : arrivalEvents μ₁ μ₂ u = xs ++ (v, false) :: suf) :
    (xs.filter (fun ev ↦ ev.2)).length = arrivalCount μ₁ v := by
  have hlen := congrArg (fun L ↦ (L.filter (fun ev ↦ ev.2)).length)
    (prefix_append_singleton_eq_arrivalEvents' hcfg xs suf (v, false) heq)
  have hev := length_filter_arrivalEvents_eq μ₁ μ₂ v true
  simp only [↓reduceIte, Bool.cond_true] at hev; rw [hev] at hlen
  simpa [List.filter_append] using hlen

/-- If the `β`-induced sample path never crosses strictly below `β * t` on `[0, T]` and `μ₂` has
no atom at `T`, then the `β`-LT policy accepts every arriving online customer. -/
theorem acceptedOnline_eq_arrivalCount_of_no_cross {μ₁ μ₂ : Measure ℝ≥0}
    (hcfg : IsSimpleDisjointConfig μ₁ μ₂) {β : ℝ} (hβ : 0 < β) (n : ℕ) {T : ℝ≥0}
    (hnoT : μ₂ {T} = 0)
    (hno_cross : ∀ t ∈ Set.Icc (0 : ℝ≥0) T, β * (t : ℝ) ≤ (samplePath β n μ₁ μ₂ T t : ℝ)) :
    acceptedOnline β n μ₁ μ₂ T = arrivalCount μ₂ T := by
  have hpref (pref suf : List (ℝ≥0 × Bool)) (heq : arrivalEvents μ₁ μ₂ T = pref ++ suf) :
      (pref.foldl (ltStep β T) (n, (n : ℤ), 0, 0)).2.2.2 =
        (pref.filter (fun ev ↦ !ev.2)).length := by
    induction pref using List.reverseRecOn generalizing suf with
    | nil => simp
    | append_singleton xs ev ih =>
      have heq' : arrivalEvents μ₁ μ₂ T = xs ++ ev :: suf := by simpa using heq
      have ihxs := ih (ev :: suf) heq'
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.filter_append,
        List.length_append]
      set st := xs.foldl (ltStep β T) (n, (n : ℤ), 0, 0); rcases ev with ⟨u, b⟩; cases b
      · obtain ⟨⟨_, huT⟩, hmu2⟩ := (mem_arrivalEvents_iff hcfg T (u, false)).mp
          (heq' ▸ List.mem_append_right xs List.mem_cons_self)
        have hu_ne : u ≠ T := fun h ↦ by
          subst h; simp only [Bool.cond_false, hnoT] at hmu2; exact zero_ne_one hmu2
        have hrem_pos : 0 < (T : ℝ) - (u : ℝ) :=
          sub_pos.mpr (NNReal.coe_lt_coe.mpr (lt_of_le_of_ne huT hu_ne))
        have hsample_ge : β * ((T : ℝ) - (u : ℝ)) ≤ (samplePath β n μ₁ μ₂ T (T - u) : ℝ) := by
          simpa [NNReal.coe_sub huT] using hno_cross (T - u) ⟨zero_le, tsub_le_self⟩
        have hsample_eq : samplePath β n μ₁ μ₂ T (T - u) = (ltStep β T st (u, false)).2.1 := by
          rw [samplePath_def, tsub_tsub_cancel_of_le huT, ltEvalList_def,
            ← prefix_append_singleton_eq_arrivalEvents' hcfg xs suf (u, false) heq',
            Int.toNat_natCast, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hstep_le : (ltStep β T st (u, false)).2.1 ≤ st.2.1 := by
          rw [ltStep_def]; rcases st with ⟨p, z, a₁, a₂⟩
          simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> dsimp only <;> omega
        have hlt_z : β * ((T : ℝ) - (u : ℝ)) ≤ (st.2.1 : ℝ) := by
          have : ((ltStep β T st (u, false)).2.1 : ℝ) ≤ (st.2.1 : ℝ) := by exact_mod_cast hstep_le
          linarith [hsample_eq ▸ hsample_ge]
        have hz_pos : 0 < st.2.1 := by exact_mod_cast (mul_pos hβ hrem_pos).trans_le hlt_z
        have hp_eq : st.1 = st.2.1.toNat := by
          simpa [st, ltEvalList_def, Int.toNat_natCast] using (ltEvalList_invariants β T n xs).1
        have hp_pos : 0 < st.1 := by omega
        rw [show ([(u, false)].filter (fun ev ↦ !ev.2)).length = 1 by simp, ltStep_def]
        simp only [Bool.false_eq_true, ↓reduceIte, hp_pos, hlt_z, and_self]; omega
      · rw [show ([(u, true)].filter (fun ev ↦ !ev.2)).length = 0 by simp, add_zero, ltStep_def]
        simp only [↓reduceIte]; split_ifs <;> simpa using ihxs
  have hlen := length_filter_arrivalEvents_eq μ₁ μ₂ T false
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.cond_false] at hlen
  rw [acceptedOnline_apply, ltEvalList_def, Int.toNat_natCast,
    hpref (arrivalEvents μ₁ μ₂ T) [] (List.append_nil _).symm, hlen]

private theorem ltEvalList_eq_of_online_cond {μ₁ μ₂ : Measure ℝ≥0}
    (hcfg : IsSimpleDisjointConfig μ₁ μ₂) (β : ℝ) (n : ℕ) (T u : ℝ≥0)
    (hcond : ∀ v : ℝ≥0, (v, false) ∈ arrivalEvents μ₁ μ₂ u →
      (n : ℝ) - (arrivalCount μ₁ v : ℝ) < β * ((T : ℝ) - (v : ℝ)) ∨ n ≤ arrivalCount μ₁ v) :
    (ltEvalList β T n (arrivalEvents μ₁ μ₂ u)).2.1 = (n : ℤ) - (arrivalCount μ₁ u : ℤ) ∧
      (ltEvalList β T n (arrivalEvents μ₁ μ₂ u)).2.2.2 = 0 := by
  have hpref (pref suf : List (ℝ≥0 × Bool)) (heq : arrivalEvents μ₁ μ₂ u = pref ++ suf) :
      let st := pref.foldl (ltStep β T) (n, (n : ℤ), 0, 0)
      st.1 = st.2.1.toNat ∧ st.2.2.2 = 0 ∧
        st.2.1 = (n : ℤ) - ((pref.filter (fun ev ↦ ev.2)).length : ℤ) := by
    induction pref using List.reverseRecOn generalizing suf with
    | nil => simp
    | append_singleton xs ev ih =>
      have heq' : arrivalEvents μ₁ μ₂ u = xs ++ ev :: suf := by simpa using heq
      obtain ⟨hp, ha₂, hz⟩ := ih (ev :: suf) heq'
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.filter_append,
        List.length_append]
      generalize xs.foldl (ltStep β T) (n, (n : ℤ), 0, 0) = st at hp ha₂ hz ⊢
      rcases st with ⟨p, z, a₁, a₂⟩; dsimp only at hp ha₂ hz; rcases ev with ⟨v, b⟩; cases b
      · have hcnt := prefix_offline_eq_arrivalCount_of_online' hcfg xs suf heq'
        have hncond : ¬ (0 < p ∧ β * ((T : ℝ) - (v : ℝ)) ≤ (z : ℝ)) := by
          rintro ⟨hp_pos, hle_z⟩
          rcases hcond v (heq' ▸ List.mem_append_right xs List.mem_cons_self) with hlt_v | hle_v
          · have : (z : ℝ) = (n : ℝ) - (arrivalCount μ₁ v : ℝ) := by
              rw [hz, hcnt]; push_cast; ring
            linarith
          · omega
        rw [show ([(v, false)].filter (fun x ↦ x.2)).length = 0 by simp, add_zero, ltStep_def]
        simp only [Bool.false_eq_true, ↓reduceIte, hncond]; exact ⟨hp, ha₂, hz⟩
      · rw [show ([(v, true)].filter (fun x ↦ x.2)).length = 1 by simp, ltStep_def]
        simp only [↓reduceIte]; split_ifs <;> (dsimp only; refine ⟨by omega, ha₂, by omega⟩)
  obtain ⟨_, ha₂, hz⟩ := hpref (arrivalEvents μ₁ μ₂ u) [] (List.append_nil _).symm
  have hlen := length_filter_arrivalEvents_eq μ₁ μ₂ u true
  simp only [↓reduceIte, Bool.cond_true] at hlen; rw [hlen] at hz
  rw [ltEvalList_def, Int.toNat_natCast]; exact ⟨hz, ha₂⟩

private theorem below_online_cond_of_below_line {μ₁ μ₂ : Measure ℝ≥0}
    (hcfg : IsSimpleDisjointConfig μ₁ μ₂) (β : ℝ) (n : ℕ) (T : ℝ≥0)
    (hbelow : ∀ t ∈ Set.Ioc (0 : ℝ≥0) T,
      (n : ℝ) - (arrivalCount μ₁ (T - t) : ℝ) < β * (t : ℝ)) :
    ∀ u ≤ T, ∀ v : ℝ≥0, (v, false) ∈ arrivalEvents μ₁ μ₂ u →
      (n : ℝ) - (arrivalCount μ₁ v : ℝ) < β * ((T : ℝ) - (v : ℝ)) ∨ n ≤ arrivalCount μ₁ v := by
  have := hcfg.1; intro u huT v hv
  have hmem_v := (mem_arrivalEvents_iff hcfg u (v, false)).mp hv; dsimp only at hmem_v
  rcases eq_or_lt_of_le (hmem_v.1.2.trans huT) with rfl | hv_lt
  · have hTpos : 0 < v := hmem_v.1.1
    have hβ : 0 < β := by
      have hlt := hbelow v ⟨hTpos, le_rfl⟩
      rw [tsub_self, arrivalCount_zero, Nat.cast_zero, sub_zero] at hlt
      nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n), NNReal.coe_pos.mpr hTpos]
    let t₀ : ℝ≥0 := min v ⟨1 / (2 * β), (div_pos zero_lt_one (mul_pos two_pos hβ)).le⟩
    have hhalf : β * (t₀ : ℝ) ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hβ.le).trans_eq (by field_simp [hβ.ne'])
    have hlt1 : (n : ℝ) - (arrivalCount μ₁ (v - t₀) : ℝ) < 1 :=
      (hbelow t₀ ⟨lt_min hTpos (div_pos zero_lt_one (mul_pos two_pos hβ)),
        min_le_left _ _⟩).trans_le (by linarith)
    have hltZ : (n : ℤ) - (arrivalCount μ₁ (v - t₀) : ℤ) < 1 := by exact_mod_cast hlt1
    have hle_cnt : n ≤ arrivalCount μ₁ (v - t₀) := by omega
    exact Or.inr (hle_cnt.trans (arrivalCount_mono tsub_le_self))
  · have hb := hbelow (T - v) ⟨tsub_pos_of_lt hv_lt, tsub_le_self⟩
    rw [tsub_tsub_cancel_of_le hv_lt.le, NNReal.coe_sub hv_lt.le] at hb; exact Or.inl hb

/-- If `n - N₁(T - t) < β * t` holds for all remaining times `t ∈ (0, T]`, then the `β`-induced
sample path stays strictly below the `β`-line on `(0, T]`. -/
theorem samplePath_lt_of_below_line {μ₁ μ₂ : Measure ℝ≥0}
    (hcfg : IsSimpleDisjointConfig μ₁ μ₂) {β : ℝ} {n : ℕ} {T : ℝ≥0}
    (hbelow : ∀ t ∈ Set.Ioc (0 : ℝ≥0) T,
      (n : ℝ) - (arrivalCount μ₁ (T - t) : ℝ) < β * (t : ℝ)) :
    ∀ t ∈ Set.Ioc (0 : ℝ≥0) T, (samplePath β n μ₁ μ₂ T t : ℝ) < β * (t : ℝ) := fun t ht ↦ by
  have heq := (ltEvalList_eq_of_online_cond hcfg β n T (T - t)
    (below_online_cond_of_below_line hcfg β n T hbelow (T - t) tsub_le_self)).1
  rw [samplePath_def, heq, Int.cast_sub, Int.cast_natCast]; exact hbelow t ht

/-- If `n - N₁(T - t) < β * t` holds for all remaining times `t ∈ (0, T]`, then the `β`-LT policy
accepts zero online customers. -/
theorem acceptedOnline_eq_zero_of_below_line {μ₁ μ₂ : Measure ℝ≥0}
    (hcfg : IsSimpleDisjointConfig μ₁ μ₂) {β : ℝ} {n : ℕ} {T : ℝ≥0}
    (hbelow : ∀ t ∈ Set.Ioc (0 : ℝ≥0) T,
      (n : ℝ) - (arrivalCount μ₁ (T - t) : ℝ) < β * (t : ℝ)) :
    acceptedOnline β n μ₁ μ₂ T = 0 := by
  rw [acceptedOnline_apply]
  exact (ltEvalList_eq_of_online_cond hcfg β n T T
    (below_online_cond_of_below_line hcfg β n T hbelow T le_rfl)).2

private theorem below_line_of_no_hit {μ₁ μ₂ : Measure ℝ≥0}
    (hcfg : IsSimpleDisjointConfig μ₁ μ₂) {β : ℝ≥0} (hβ : 0 < β) {n : ℕ} {T : ℝ≥0}
    (hn : (n : ℝ) < (β : ℝ) * (T : ℝ))
    (hnoatom : ∀ m ∈ Finset.Icc 1 n, μ₂ {T - (m : ℝ≥0) / β} = 0)
    (hnohit : ¬ ∃ t ∈ Set.Ioc (0 : ℝ≥0) T,
      (samplePath (β : ℝ) n μ₁ μ₂ T t : ℝ) = (β : ℝ) * (t : ℝ)) :
    ∀ t ∈ Set.Ioc (0 : ℝ≥0) T, (n : ℝ) - (arrivalCount μ₁ (T - t) : ℝ) < (β : ℝ) * (t : ℝ) := by
  have := hcfg.1; have hβR : (0 : ℝ) < (β : ℝ) := NNReal.coe_pos.mpr hβ
  have hgrid (m : ℕ) (hm : m ≤ n) : (m : ℝ≥0) / β < T := NNReal.coe_lt_coe.mp (by
    rw [NNReal.coe_div, NNReal.coe_natCast, div_lt_iff₀ hβR, mul_comm]
    exact lt_of_le_of_lt (Nat.cast_le.mpr hm) hn)
  intro t ⟨ht0, _⟩; by_contra! hge
  have hcnt_lt : arrivalCount μ₁ (T - t) < n := by
    have : (arrivalCount μ₁ (T - t) : ℤ) < (n : ℤ) := by
      exact_mod_cast sub_pos.mp ((mul_pos hβR (NNReal.coe_pos.mpr ht0)).trans_le hge)
    omega
  set m₀ : ℕ := n - arrivalCount μ₁ (T - t)
  have ht_le : t ≤ (m₀ : ℝ≥0) / β := NNReal.coe_le_coe.mp (by
    rw [NNReal.coe_div, NNReal.coe_natCast, le_div_iff₀ hβR, mul_comm]
    have hsum : (m₀ : ℝ) + (arrivalCount μ₁ (T - t) : ℝ) = (n : ℝ) := by
      exact_mod_cast (by omega : m₀ + _ = n)
    linarith)
  let S : Finset ℕ := (Finset.Icc 1 n).filter (fun m ↦ arrivalCount μ₁ (T - (m : ℝ≥0) / β) ≤ n - m)
  have hSne : S.Nonempty := ⟨m₀, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
    by have := arrivalCount_mono (μ := μ₁) (tsub_le_tsub_left ht_le T); omega⟩⟩
  obtain ⟨hmI, hmL⟩ := Finset.mem_filter.mp (Finset.max'_mem S hSne)
  set mS : ℕ := S.max' hSne
  have hm1 : 1 ≤ mS := (Finset.mem_Icc.mp hmI).1; have hmn : mS ≤ n := (Finset.mem_Icc.mp hmI).2
  let tS : ℝ≥0 := (mS : ℝ≥0) / β; let uS : ℝ≥0 := T - tS; have htS_lt : tS < T := hgrid mS hmn
  have heq_cnt : arrivalCount μ₁ uS = n - mS := by
    change arrivalCount μ₁ (T - (mS : ℝ≥0) / β) = n - mS
    rcases eq_or_lt_of_le hmn with h | hm_lt
    · rw [h, Nat.sub_self] at hmL ⊢; exact Nat.eq_zero_of_le_zero hmL
    · have hk : n - (mS + 1) < arrivalCount μ₁ (T - ((mS + 1 : ℕ) : ℝ≥0) / β) := by
        by_contra! hle
        exact (Finset.le_max' S (mS + 1) (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hle⟩)).not_gt (Nat.lt_succ_self _)
      have hm := arrivalCount_mono (μ := μ₁) (tsub_le_tsub_left (div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (by omega : mS ≤ mS + 1)) (zero_le (a := β))) T)
      omega
  have hcond (v : ℝ≥0) (hv : (v, false) ∈ arrivalEvents μ₁ μ₂ uS) :
      (n : ℝ) - (arrivalCount μ₁ v : ℝ) < (β : ℝ) * ((T : ℝ) - (v : ℝ)) ∨
        n ≤ arrivalCount μ₁ v := by
    refine Or.inl ?_; obtain ⟨⟨_, hvu⟩, hv2⟩ := (mem_arrivalEvents_iff hcfg uS (v, false)).mp hv
    have hv_ne : v ≠ uS := fun h ↦ by
      subst h; have hz : μ₂ {uS} = 0 := hnoatom mS hmI; simp only [Bool.cond_false, hz] at hv2
      exact zero_ne_one hv2
    by_contra! hge_v
    have hrem : (tS : ℝ) < (T : ℝ) - (v : ℝ) := by
      have hvR : (v : ℝ) < (uS : ℝ) := NNReal.coe_lt_coe.mpr (lt_of_le_of_ne hvu hv_ne)
      dsimp only [uS] at hvR; rw [NNReal.coe_sub htS_lt.le] at hvR; linarith
    have hmul : (β : ℝ) * (tS : ℝ) = (mS : ℝ) := by
      dsimp only [tS]; rw [NNReal.coe_div, NNReal.coe_natCast, mul_div_cancel₀ _ hβR.ne']
    have hcnt_v : arrivalCount μ₁ v < n - mS := by
      have : (mS : ℤ) < (n : ℤ) - (arrivalCount μ₁ v : ℤ) := by
        exact_mod_cast (by linarith [mul_lt_mul_of_pos_left hrem hβR] :
          (mS : ℝ) < (n : ℝ) - (arrivalCount μ₁ v : ℝ))
      omega
    set k : ℕ := n - arrivalCount μ₁ v; have hk_n : k ≤ n := by omega
    have huk_v : T - (k : ℝ≥0) / β ≤ v := NNReal.coe_le_coe.mp (by
      rw [NNReal.coe_sub (hgrid k hk_n).le, NNReal.coe_div, NNReal.coe_natCast]
      have hsum : (k : ℝ) + (arrivalCount μ₁ v : ℝ) = (n : ℝ) := by
        exact_mod_cast (by omega : k + _ = n)
      have hdiv : (T : ℝ) - (v : ℝ) ≤ (k : ℝ) / (β : ℝ) := (le_div_iff₀ hβR).mpr (by linarith)
      linarith)
    exact (Finset.le_max' S k (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hk_n⟩,
      (arrivalCount_mono huk_v).trans (by omega)⟩)).not_gt (by omega)
  have hsp := (ltEvalList_eq_of_online_cond hcfg (β : ℝ) n T uS hcond).1
  refine hnohit ⟨tS, ⟨div_pos (Nat.cast_pos.mpr hm1) hβ, htS_lt.le⟩, ?_⟩
  rw [samplePath_def]
  rw [hsp, heq_cnt]
  have hm_eq : (n : ℤ) - ((n - mS : ℕ) : ℤ) = (mS : ℤ) := by omega
  change (((n : ℤ) - ((n - mS : ℕ) : ℤ) : ℤ) : ℝ) = (β : ℝ) * (tS : ℝ)
  rw [hm_eq, Int.cast_natCast]; dsimp only [tS]
  rw [NNReal.coe_div, NNReal.coe_natCast, mul_div_cancel₀ _ hβR.ne']

/-! ### 3. Asymptotic Acceptance Limits and DLP Optimality Connection -/

private theorem tendsto_prob_one_of_ae_compl_subset {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S E : ℕ → Set Ω}
    (hS : Tendsto (fun n ↦ P.real (S n)) atTop (𝓝 0))
    (hsub : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, ω ∉ S n → ω ∈ E n) :
    Tendsto (fun n ↦ P.real (E n)) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa [sub_zero] using tendsto_const_nhds.sub hS) tendsto_const_nhds
    (hsub.mono fun n hn ↦ ?_) (Eventually.of_forall fun k ↦ by
      rw [measureReal_def]; exact ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by simpa using (measure_mono (Set.subset_univ (E k)) : P (E k) ≤ P Set.univ)))
  let N : Set Ω := {ω | ¬ (ω ∉ S n → ω ∈ E n)}
  have hPN : P.real N = 0 := by rw [measureReal_def, ae_iff.mp hn, ENNReal.toReal_zero]
  have huniv : Set.univ ⊆ S n ∪ (E n ∪ N) := fun ω _ ↦ by
    by_cases hSn : ω ∈ S n; · exact Or.inl hSn
    · by_cases hEn : ω ∈ E n <;>
        [exact Or.inr (Or.inl hEn); exact Or.inr (Or.inr fun h ↦ hEn (h hSn))]
  have h1 : (1 : ℝ) = P.real Set.univ := by simp
  have h2 : P.real Set.univ ≤ P.real (S n) + (P.real (E n) + P.real N) :=
    (measureReal_mono huniv (measure_ne_top P _)).trans
      ((measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _)))
  linarith

private theorem ae_singleton_zero_snd (lam₁ lam₂ : ℝ≥0) (x : ℝ≥0) :
    ∀ᵐ ω : Measure ℝ≥0 × Measure ℝ≥0 ∂canonicalTwoClassMeasure lam₁ lam₂, ω.2 {x} = 0 := by
  have hlaw := (isPoissonRandomMeasure_snd_canonicalTwoClass lam₁ lam₂).hasLaw
    (measurableSet_singleton x) (by simp)
  have hz : (((lam₂ : ℝ≥0∞) • nnvolume) {x}).toNNReal = 0 := by simp
  rw [hz, poissonMeasure_zero, Measure.map_dirac] at hlaw
  simp only [Nat.cast_zero] at hlaw; exact HasLaw.ae_eq_of_dirac hlaw

private theorem ae_finset_forall' {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {p : ι → Ω → Prop} (hp : ∀ i ∈ s, ∀ᵐ ω ∂P, p i ω) :
    ∀ᵐ ω ∂P, ∀ i ∈ s, p i ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    filter_upwards [hp a (Finset.mem_insert_self a s),
      ih fun i hi ↦ hp i (Finset.mem_insert_of_mem hi)] with ω ha hs i hi
    rcases Finset.mem_insert.mp hi with rfl | hi' <;> [exact ha; exact hs i hi']

private theorem tendsto_div_of_ae_le_indicator {lam₁ lam₂ α : ℝ≥0} (hlam₂ : 0 < lam₂)
    (hα_pos : (0 : ℝ) < (α : ℝ)) {E : ℕ → Set (Measure ℝ≥0 × Measure ℝ≥0)}
    (hE_tend : Tendsto (fun n ↦ (canonicalTwoClassMeasure lam₁ lam₂).real (E n)) atTop (𝓝 0))
    {f : ℕ → Measure ℝ≥0 × Measure ℝ≥0 → ℝ}
    (hf : ∀ᶠ n in atTop, 1 ≤ n ∧ Integrable (f n) (canonicalTwoClassMeasure lam₁ lam₂) ∧
      0 ≤ (∫ ω, f n ω ∂canonicalTwoClassMeasure lam₁ lam₂) /
        ((lam₂ : ℝ) * (((n : ℝ≥0) / α : ℝ≥0) : ℝ)) ∧
      ∃ M : Set (Measure ℝ≥0 × Measure ℝ≥0), MeasurableSet M ∧
        M ≤ᵐ[canonicalTwoClassMeasure lam₁ lam₂] E n ∧
        f n ≤ᵐ[canonicalTwoClassMeasure lam₁ lam₂] fun ω ↦
          (arrivalCount ω.2 ((n : ℝ≥0) / α) : ℝ) * M.indicator (fun _ ↦ (1 : ℝ)) ω) :
    Tendsto (fun n : ℕ ↦ (∫ ω, f n ω ∂canonicalTwoClassMeasure lam₁ lam₂) /
      ((lam₂ : ℝ) * (((n : ℝ≥0) / α : ℝ≥0) : ℝ))) atTop (𝓝 0) := by
  let P := canonicalTwoClassMeasure lam₁ lam₂
  have hc_pos : 0 < (lam₂ : ℝ) / (α : ℝ) := div_pos (NNReal.coe_pos.mpr hlam₂) hα_pos
  have ht_inv : Tendsto (fun n : ℕ ↦ 1 + 1 / (((lam₂ : ℝ) / (α : ℝ)) * (n : ℝ))) atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop hc_pos))
  have ht_mul : Tendsto (fun n : ℕ ↦ Real.sqrt (1 + 1 / (((lam₂ : ℝ) / (α : ℝ)) * (n : ℝ))) *
      Real.sqrt (P.real (E n))) atTop (𝓝 0) := by
    have hs1 := (Real.continuous_sqrt.tendsto 1).comp ht_inv
    have hs0 := (Real.continuous_sqrt.tendsto 0).comp hE_tend
    simpa only [mul_zero, Function.comp_def, Real.sqrt_one, Real.sqrt_zero] using hs1.mul hs0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht_mul
    (hf.mono fun _ h ↦ h.2.2.1) ?_
  filter_upwards [hf] with n ⟨hn, hf_int, _, M, hM_meas, hM_ae, hf_le⟩
  let T_n : ℝ≥0 := (n : ℝ≥0) / α; let u_n : ℝ := (lam₂ : ℝ) * (T_n : ℝ)
  have hu_eq : u_n = ((lam₂ : ℝ) / (α : ℝ)) * (n : ℝ) := by
    dsimp [u_n, T_n]; rw [NNReal.coe_natCast]; ring
  have hu_pos : 0 < u_n := by rw [hu_eq]; exact mul_pos hc_pos (Nat.cast_pos.mpr hn)
  have hint_ind : Integrable (fun ω ↦
      (arrivalCount ω.2 T_n : ℝ) * M.indicator (fun _ ↦ (1 : ℝ)) ω) P := by
    have heq : (fun ω ↦ (arrivalCount ω.2 T_n : ℝ) * M.indicator (fun _ ↦ (1 : ℝ)) ω) =
        M.indicator (fun ω ↦ (arrivalCount ω.2 T_n : ℝ)) := by
      ext ω; by_cases h : ω ∈ M <;> simp [h]
    rw [heq]; exact (integrable_arrivalCount
      (isPoissonRandomMeasure_snd_canonicalTwoClass lam₁ lam₂) T_n).indicator hM_meas
  have hcs := integral_mul_indicator_le_sqrt_sq_mul_sqrt_measureReal (μ := P)
    (X := fun ω ↦ (arrivalCount ω.2 T_n : ℝ)) (E := M) (ae_of_all P fun _ ↦ Nat.cast_nonneg _)
    (memLp_arrivalCount_snd lam₁ lam₂ T_n) hM_meas (measure_ne_top P M)
  rw [(integrable_sq_arrivalCount_snd lam₁ lam₂ T_n).2] at hcs
  have hint_le : ∫ ω, f n ω ∂P ≤ Real.sqrt (u_n ^ 2 + u_n) * Real.sqrt (P.real (E n)) := calc
    ∫ ω, f n ω ∂P ≤ ∫ ω, (arrivalCount ω.2 T_n : ℝ) * M.indicator (fun _ ↦ (1 : ℝ)) ω ∂P :=
        integral_mono_ae hf_int hint_ind hf_le
    _ ≤ Real.sqrt (u_n ^ 2 + u_n) * Real.sqrt (P.real M) := hcs
    _ ≤ Real.sqrt (u_n ^ 2 + u_n) * Real.sqrt (P.real (E n)) := mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hM_ae)))
        (Real.sqrt_nonneg _)
  have hsqrt_div : Real.sqrt (u_n ^ 2 + u_n) / u_n = Real.sqrt (1 + 1 / u_n) := by
    rw [show 1 + 1 / u_n = (u_n ^ 2 + u_n) / u_n ^ 2 by field_simp [hu_pos.ne'],
      Real.sqrt_div (by positivity), Real.sqrt_sq hu_pos.le]
  calc (∫ ω, f n ω ∂P) / u_n
    _ ≤ (Real.sqrt (u_n ^ 2 + u_n) * Real.sqrt (P.real (E n))) / u_n :=
        div_le_div_of_nonneg_right hint_le hu_pos.le
    _ = (Real.sqrt (u_n ^ 2 + u_n) / u_n) * Real.sqrt (P.real (E n)) := by ring
    _ = Real.sqrt (1 + 1 / (((lam₂ : ℝ) / (α : ℝ)) * (n : ℝ))) * Real.sqrt (P.real (E n)) := by
        rw [hsqrt_div, hu_eq]

/-- When `α > λ₁ + λ₂` and `0 < β ≤ λ₁ + λ₂`, the probability that the `β`-induced sample path
stays at or above `β * t` on `[0, n / α]` and the `β`-LT policy accepts every online arrival
converges to `1` as `n → ∞`. -/
theorem tendsto_prob_all_online_accepted_high_alpha {lam₁ lam₂ β α : ℝ≥0}
    (hβ₀ : 0 < β) (hβ₂ : (β : ℝ) ≤ ((lam₁ + lam₂ : ℝ≥0) : ℝ))
    (hα : ((lam₁ + lam₂ : ℝ≥0) : ℝ) < (α : ℝ)) :
    Tendsto (fun n : ℕ ↦ (canonicalTwoClassMeasure lam₁ lam₂).real
      {ω | (∀ t ∈ Set.Icc (0 : ℝ≥0) ((n : ℝ≥0) / α),
          (β : ℝ) * (t : ℝ) ≤ (samplePath (β : ℝ) n ω.1 ω.2 ((n : ℝ≥0) / α) t : ℝ)) ∧
        acceptedOnline (β : ℝ) n ω.1 ω.2 ((n : ℝ≥0) / α) =
          arrivalCount ω.2 ((n : ℝ≥0) / α)})
      atTop (𝓝 1) := by
  refine tendsto_prob_one_of_ae_compl_subset (tendsto_prob_cross_high_alpha hβ₂ hα)
    (Eventually.of_forall fun n ↦ ?_)
  filter_upwards [ae_isSimpleDisjointConfig (isPoissonRandomMeasure_fst_canonicalTwoClass _ _)
    (isPoissonRandomMeasure_snd_canonicalTwoClass _ _) (indepFun_canonicalTwoClass lam₁ lam₂),
    ae_singleton_zero_snd lam₁ lam₂ ((n : ℝ≥0) / α)] with ω hcfg hnoT hnot
  have hno_cross : ∀ t ∈ Set.Icc (0 : ℝ≥0) ((n : ℝ≥0) / α),
      (β : ℝ) * (t : ℝ) ≤ (samplePath (β : ℝ) n ω.1 ω.2 ((n : ℝ≥0) / α) t : ℝ) := fun t ht ↦ by
    by_contra! hlt; exact hnot ⟨t, ht, hlt⟩
  exact ⟨hno_cross, acceptedOnline_eq_arrivalCount_of_no_cross hcfg
    (NNReal.coe_pos.mpr hβ₀) n hnoT hno_cross⟩

/-- High-inventory online acceptance limit: when `0 < λ₂`, `0 < β ≤ λ₁ + λ₂`, and `α > λ₁ + λ₂`,
the expected online acceptance proportion `expectedOnlineAcceptProportion lam₁ lam₂ β n (n / α)`
converges to `1` as `n → ∞`. -/
theorem tendsto_expectedOnlineAcceptProportion_high_alpha {lam₁ lam₂ β α : ℝ≥0}
    (hlam₂ : 0 < lam₂) (hβ₀ : 0 < β) (hβ₂ : (β : ℝ) ≤ ((lam₁ + lam₂ : ℝ≥0) : ℝ))
    (hα : ((lam₁ + lam₂ : ℝ≥0) : ℝ) < (α : ℝ)) :
    Tendsto (fun n : ℕ ↦
      expectedOnlineAcceptProportion lam₁ lam₂ (β : ℝ) n ((n : ℝ≥0) / α)) atTop (𝓝 1) := by
  let P := canonicalTwoClassMeasure lam₁ lam₂
  have hM₂ := isPoissonRandomMeasure_snd_canonicalTwoClass lam₁ lam₂
  have hα_posR : (0 : ℝ) < (α : ℝ) := lt_of_le_of_lt (lam₁ + lam₂).coe_nonneg hα
  have hlam₂R : (0 : ℝ) < (lam₂ : ℝ) := NNReal.coe_pos.mpr hlam₂
  let f : ℕ → Measure ℝ≥0 × Measure ℝ≥0 → ℝ := fun n ω ↦
    (arrivalCount ω.2 ((n : ℝ≥0) / α) : ℝ) -
      (acceptedOnline (β : ℝ) n ω.1 ω.2 ((n : ℝ≥0) / α) : ℝ)
  have hsub_tend : Tendsto (fun n : ℕ ↦ (∫ ω, f n ω ∂P) /
      ((lam₂ : ℝ) * (((n : ℝ≥0) / α : ℝ≥0) : ℝ))) atTop (𝓝 0) := by
    refine tendsto_div_of_ae_le_indicator hlam₂ hα_posR (tendsto_prob_cross_high_alpha hβ₂ hα) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    let T_n : ℝ≥0 := (n : ℝ≥0) / α
    have hu_pos : 0 < (lam₂ : ℝ) * (T_n : ℝ) := by
      dsimp [T_n]; rw [NNReal.coe_natCast]
      exact mul_pos hlam₂R (div_pos (Nat.cast_pos.mpr hn) hα_posR)
    obtain ⟨g, hg_meas, hg_ae⟩ := aemeasurable_acceptedOnline lam₁ lam₂ (β : ℝ) n T_n
    let M : Set (Measure ℝ≥0 × Measure ℝ≥0) := {ω | g ω ≠ arrivalCount ω.2 T_n}
    refine ⟨hn, (integrable_arrivalCount hM₂ T_n).sub (integrable_acceptedOnline _ _ _ _ _),
      div_nonneg (integral_nonneg fun ω ↦ sub_nonneg.mpr
        (Nat.cast_le.mpr (acceptedOnline_le_arrivalCount _ _ _ _ _))) hu_pos.le,
      M, (measurableSet_eq_fun hg_meas (hM₂.measurable_nat_count T_n)).compl, ?_, ?_⟩
    · filter_upwards [ae_isSimpleDisjointConfig (isPoissonRandomMeasure_fst_canonicalTwoClass _ _)
        hM₂ (indepFun_canonicalTwoClass _ _), ae_singleton_zero_snd lam₁ lam₂ T_n, hg_ae]
        with ω hcfg hnoT hgw hωM
      by_contra hnot
      have hno_cross : ∀ t ∈ Set.Icc (0 : ℝ≥0) T_n,
          (β : ℝ) * (t : ℝ) ≤ (samplePath (β : ℝ) n ω.1 ω.2 T_n t : ℝ) := fun t ht ↦ by
        by_contra! hlt; exact hnot ⟨t, ht, hlt⟩
      exact hωM (hgw.symm.trans (acceptedOnline_eq_arrivalCount_of_no_cross hcfg
        (NNReal.coe_pos.mpr hβ₀) n hnoT hno_cross))
    · filter_upwards [hg_ae] with ω hgw
      by_cases hωM : ω ∈ M
      · rw [Set.indicator_of_mem hωM, mul_one]; dsimp only [f]
        linarith [(Nat.cast_nonneg (acceptedOnline (β : ℝ) n ω.1 ω.2 T_n) : (0 : ℝ) ≤ _)]
      · have heq : acceptedOnline (β : ℝ) n ω.1 ω.2 T_n = arrivalCount ω.2 T_n :=
          hgw.trans (by simpa [M] using hωM)
        dsimp only [f]; rw [Set.indicator_of_notMem hωM, mul_zero, heq, sub_self]
  refine Tendsto.congr' ?_ (by simpa [sub_zero] using (tendsto_const_nhds (x := 1)).sub hsub_tend)
  filter_upwards [eventually_ge_atTop 1] with n hn
  let T_n : ℝ≥0 := (n : ℝ≥0) / α
  have hu_pos : 0 < (lam₂ : ℝ) * (T_n : ℝ) := by
    dsimp [T_n]; rw [NNReal.coe_natCast]
    exact mul_pos hlam₂R (div_pos (Nat.cast_pos.mpr hn) hα_posR)
  have hsub_eq : (∫ ω, f n ω ∂P) / ((lam₂ : ℝ) * (((n : ℝ≥0) / α : ℝ≥0) : ℝ)) =
      1 - expectedOnlineAcceptProportion lam₁ lam₂ (β : ℝ) n ((n : ℝ≥0) / α) := by
    dsimp only [f]
    rw [expectedOnlineAcceptProportion_apply, integral_sub
      (integrable_arrivalCount hM₂ ((n : ℝ≥0) / α))
      (integrable_acceptedOnline lam₁ lam₂ (β : ℝ) n ((n : ℝ≥0) / α)), integral_arrivalCount_snd,
      one_sub_div hu_pos.ne']
  rw [NNReal.coe_div, NNReal.coe_natCast] at hsub_eq; rw [hsub_eq]; ring

/-- High-inventory DLP connection: when `0 < λ₁`, `0 < λ₂`, `0 < β ≤ λ₁ + λ₂`, `α > λ₁ + λ₂`,
and `0 < p₂ ≤ p₁`, for every `n ≥ 1` the optimal online acceptance proportion in `\eqref{baseDLP}`
at horizon `T = n / α` is `z₂* = 1`, and `expectedOnlineAcceptProportion` converges to `z₂* = 1`.
-/
theorem tendsto_expectedOnlineAcceptProportion_high_alpha_dlp {p₁ p₂ : ℝ}
    (hp₂ : 0 < p₂) (hp : p₂ ≤ p₁) {lam₁ lam₂ β α : ℝ≥0}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hβ₀ : 0 < β) (hβ₂ : (β : ℝ) ≤ ((lam₁ + lam₂ : ℝ≥0) : ℝ))
    (hα : ((lam₁ + lam₂ : ℝ≥0) : ℝ) < (α : ℝ)) :
    (∀ n : ℕ, 1 ≤ n →
      let T : ℝ≥0 := (n : ℝ≥0) / α
      dlpFeasible (lam₁ : ℝ) (lam₂ : ℝ) (T : ℝ) (n : ℝ) 1 1 ∧
        ∀ w₁ w₂, dlpFeasible (lam₁ : ℝ) (lam₂ : ℝ) (T : ℝ) (n : ℝ) w₁ w₂ →
          dlpObjective (lam₁ : ℝ) (lam₂ : ℝ) (T : ℝ) p₁ p₂ w₁ w₂ ≤
            dlpObjective (lam₁ : ℝ) (lam₂ : ℝ) (T : ℝ) p₁ p₂ 1 1) ∧
    Tendsto (fun n : ℕ ↦
      expectedOnlineAcceptProportion lam₁ lam₂ (β : ℝ) n ((n : ℝ≥0) / α)) atTop (𝓝 1) := by
  have hα_posR : (0 : ℝ) < (α : ℝ) := lt_of_le_of_lt (lam₁ + lam₂).coe_nonneg hα
  refine ⟨fun n hn ↦ ?_, tendsto_expectedOnlineAcceptProportion_high_alpha hlam₂ hβ₀ hβ₂ hα⟩
  have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hT_pos : (0 : ℝ) < (((n : ℝ≥0) / α : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_div, NNReal.coe_natCast]; exact div_pos hn_posR hα_posR
  have hhigh : ((lam₁ : ℝ) + (lam₂ : ℝ)) * (((n : ℝ≥0) / α : ℝ≥0) : ℝ) ≤ (n : ℝ) := by
    rw [NNReal.coe_div, NNReal.coe_natCast, mul_div_assoc', div_le_iff₀ hα_posR]
    exact (mul_le_mul_of_nonneg_right (by simpa [NNReal.coe_add] using hα.le)
      hn_posR.le).trans_eq (mul_comm _ _)
  exact dlp_optimal_high (NNReal.coe_pos.mpr hlam₁) (NNReal.coe_pos.mpr hlam₂) hT_pos
    (hp₂.trans_le hp) hp₂ hhigh

/-- When `0 < α < λ₁ < β`, the probability that the `β`-induced sample path stays strictly below
`β * t` on `(0, n / α]` and the `β`-LT policy accepts zero online customers converges to `1` as
`n → ∞`. -/
theorem tendsto_prob_zero_online_accepted_low_alpha {lam₁ lam₂ β α : ℝ≥0}
    (hα₀ : 0 < α) (hα : (α : ℝ) < (lam₁ : ℝ)) (hβ₁ : (lam₁ : ℝ) < (β : ℝ)) :
    Tendsto (fun n : ℕ ↦ (canonicalTwoClassMeasure lam₁ lam₂).real
      {ω | (∀ t ∈ Set.Ioc (0 : ℝ≥0) ((n : ℝ≥0) / α),
          (samplePath (β : ℝ) n ω.1 ω.2 ((n : ℝ≥0) / α) t : ℝ) < (β : ℝ) * (t : ℝ)) ∧
        acceptedOnline (β : ℝ) n ω.1 ω.2 ((n : ℝ≥0) / α) = 0})
      atTop (𝓝 1) := by
  have hα_posR : (0 : ℝ) < (α : ℝ) := NNReal.coe_pos.mpr hα₀
  have hβ_pos : 0 < β := NNReal.coe_pos.mp (lt_trans (lt_trans hα_posR hα) hβ₁)
  refine tendsto_prob_one_of_ae_compl_subset
    (tendsto_prob_hit_low_alpha (lam₂ := lam₂) hα₀ hα hβ₁) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hae_noatom := ae_finset_forall' (Finset.Icc 1 n) fun m _ ↦
    ae_singleton_zero_snd lam₁ lam₂ (((n : ℝ≥0) / α) - (m : ℝ≥0) / β)
  filter_upwards [ae_isSimpleDisjointConfig (isPoissonRandomMeasure_fst_canonicalTwoClass _ _)
    (isPoissonRandomMeasure_snd_canonicalTwoClass _ _) (indepFun_canonicalTwoClass lam₁ lam₂),
    hae_noatom] with ω hcfg hnoatom hnot
  have hn_lt : (n : ℝ) < (β : ℝ) * (((n : ℝ≥0) / α : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_div, NNReal.coe_natCast, ← mul_div_assoc, lt_div_iff₀ hα_posR,
      mul_comm (n : ℝ) (α : ℝ)]
    exact mul_lt_mul_of_pos_right (lt_trans hα hβ₁) (Nat.cast_pos.mpr hn)
  have hbelow := below_line_of_no_hit hcfg hβ_pos hn_lt hnoatom hnot
  exact ⟨samplePath_lt_of_below_line hcfg hbelow,
    acceptedOnline_eq_zero_of_below_line hcfg hbelow⟩

/-- Low-inventory online acceptance limit: when `0 < α < λ₁ < β` and `0 < λ₂`, the expected
online acceptance proportion `expectedOnlineAcceptProportion lam₁ lam₂ β n (n / α)` converges to
`0` as `n → ∞`. -/
theorem tendsto_expectedOnlineAcceptProportion_low_alpha {lam₁ lam₂ β α : ℝ≥0}
    (hα₀ : 0 < α) (hα : (α : ℝ) < (lam₁ : ℝ)) (hβ₁ : (lam₁ : ℝ) < (β : ℝ))
    (hlam₂ : 0 < lam₂) :
    Tendsto (fun n : ℕ ↦
      expectedOnlineAcceptProportion lam₁ lam₂ (β : ℝ) n ((n : ℝ≥0) / α)) atTop (𝓝 0) := by
  let P := canonicalTwoClassMeasure lam₁ lam₂
  have hα_posR : (0 : ℝ) < (α : ℝ) := NNReal.coe_pos.mpr hα₀
  have hβ_pos : 0 < β := NNReal.coe_pos.mp (lt_trans (lt_trans hα_posR hα) hβ₁)
  refine tendsto_div_of_ae_le_indicator hlam₂ hα_posR
    (tendsto_prob_hit_low_alpha (lam₂ := lam₂) hα₀ hα hβ₁) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  let T_n : ℝ≥0 := (n : ℝ≥0) / α
  have hn_lt : (n : ℝ) < (β : ℝ) * (T_n : ℝ) := by
    dsimp [T_n]; rw [NNReal.coe_natCast, ← mul_div_assoc, lt_div_iff₀ hα_posR,
      mul_comm (n : ℝ) (α : ℝ)]
    exact mul_lt_mul_of_pos_right (lt_trans hα hβ₁) (Nat.cast_pos.mpr hn)
  obtain ⟨g, hg_meas, hg_ae⟩ := aemeasurable_acceptedOnline lam₁ lam₂ (β : ℝ) n T_n
  let M : Set (Measure ℝ≥0 × Measure ℝ≥0) := {ω | g ω ≠ 0}
  have hae_noatom : ∀ᵐ ω ∂P, ∀ m ∈ Finset.Icc 1 n, ω.2 {T_n - (m : ℝ≥0) / β} = 0 :=
    ae_finset_forall' (Finset.Icc 1 n) fun m _ ↦ ae_singleton_zero_snd lam₁ lam₂ _
  refine ⟨hn, integrable_acceptedOnline lam₁ lam₂ (β : ℝ) n T_n,
    div_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _)
      (mul_nonneg (NNReal.coe_pos.mpr hlam₂).le (NNReal.coe_nonneg _)),
    M, ((measurableSet_singleton (0 : ℕ)).preimage hg_meas).compl, ?_, ?_⟩
  · filter_upwards [ae_isSimpleDisjointConfig (isPoissonRandomMeasure_fst_canonicalTwoClass _ _)
      (isPoissonRandomMeasure_snd_canonicalTwoClass _ _) (indepFun_canonicalTwoClass _ _),
      hae_noatom, hg_ae] with ω hcfg hnoatom hgw hωM
    by_contra hnot
    exact hωM (hgw.symm.trans (acceptedOnline_eq_zero_of_below_line hcfg
      (below_line_of_no_hit hcfg hβ_pos hn_lt hnoatom hnot)))
  · filter_upwards [hg_ae] with ω hgw
    by_cases hωM : ω ∈ M
    · rw [Set.indicator_of_mem hωM, mul_one]
      exact Nat.cast_le.mpr (acceptedOnline_le_arrivalCount (β : ℝ) n ω.1 ω.2 T_n)
    · have heq : acceptedOnline (β : ℝ) n ω.1 ω.2 T_n = 0 := hgw.trans (by simpa [M] using hωM)
      rw [Set.indicator_of_notMem hωM, mul_zero, heq, Nat.cast_zero]

/-- Low-inventory DLP connection: when `0 < α < λ₁ < β`, `0 < λ₂`, and `0 < p₂ ≤ p₁`, for every
`n ≥ 1` the optimal online acceptance proportion in `\eqref{baseDLP}` at horizon `T = n / α` is
`z₂* = 0`, and `expectedOnlineAcceptProportion` converges to `z₂* = 0` as `n → ∞`. -/
theorem tendsto_expectedOnlineAcceptProportion_low_alpha_dlp {p₁ p₂ : ℝ}
    (hp₂ : 0 < p₂) (hp : p₂ ≤ p₁) {lam₁ lam₂ β α : ℝ≥0}
    (hα₀ : 0 < α) (hα : (α : ℝ) < (lam₁ : ℝ)) (hβ₁ : (lam₁ : ℝ) < (β : ℝ))
    (hlam₂ : 0 < lam₂) :
    (∀ n : ℕ, 1 ≤ n →
      let T : ℝ≥0 := (n : ℝ≥0) / α
      let z₁ : ℝ := (n : ℝ) / ((lam₁ : ℝ) * (T : ℝ))
      dlpFeasible (lam₁ : ℝ) (lam₂ : ℝ) (T : ℝ) (n : ℝ) z₁ 0 ∧
        ∀ w₁ w₂, dlpFeasible (lam₁ : ℝ) (lam₂ : ℝ) (T : ℝ) (n : ℝ) w₁ w₂ →
          dlpObjective (lam₁ : ℝ) (lam₂ : ℝ) (T : ℝ) p₁ p₂ w₁ w₂ ≤
            dlpObjective (lam₁ : ℝ) (lam₂ : ℝ) (T : ℝ) p₁ p₂ z₁ 0) ∧
    Tendsto (fun n : ℕ ↦
      expectedOnlineAcceptProportion lam₁ lam₂ (β : ℝ) n ((n : ℝ≥0) / α)) atTop (𝓝 0) := by
  have hα_posR : (0 : ℝ) < (α : ℝ) := NNReal.coe_pos.mpr hα₀
  have hlam₁_posR : (0 : ℝ) < (lam₁ : ℝ) := hα_posR.trans hα
  refine ⟨fun n hn ↦ ?_, tendsto_expectedOnlineAcceptProportion_low_alpha hα₀ hα hβ₁ hlam₂⟩
  have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hT_pos : (0 : ℝ) < (((n : ℝ≥0) / α : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_div, NNReal.coe_natCast]; exact div_pos hn_posR hα_posR
  have hlow : (n : ℝ) ≤ (lam₁ : ℝ) * (((n : ℝ≥0) / α : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_div, NNReal.coe_natCast, mul_div_assoc', le_div_iff₀ hα_posR]
    exact (mul_le_mul_of_nonneg_right hα.le hn_posR.le).trans_eq' (mul_comm _ _)
  exact dlp_optimal_low hlam₁_posR (NNReal.coe_pos.mpr hlam₂) hT_pos hp₂ hp
    (Nat.cast_nonneg n) hlow

end Papers.arxiv_2403_11443
