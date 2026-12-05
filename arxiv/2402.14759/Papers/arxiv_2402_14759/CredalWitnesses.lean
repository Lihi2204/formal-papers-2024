module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Cuzzolin, "Generalising realisability
   in statistical learning theory under epistemic uncertainty", arXiv:2402.14759 (v1),
   https://arxiv.org/abs/2402.14759. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_14759.CredalRealisability

/-!
# Credal Realisability Counterexamples and Non-Vacuity Witnesses

This module accompanies `Papers.arxiv_2402_14759.CredalRealisability` for Section 5
(`\label{sec:sketch}`, `Theorem 2`) of Fabio Cuzzolin, *Generalising
realisability in statistical learning theory under epistemic uncertainty* (`arXiv:2402.14759v1`),
providing compiling counterexamples and a non-degenerate intended-domain witness on `Bool × Bool`:

1. **Counterexample 1 (`exists_credalRealisable_not_empiricalRisk_eq_zero_counterexample`)**:
   refutes Eq. (15) under existential credal realisability alone (Eq. (16)) when $\hat{p} \ne
   p^*$, confirming lines 364–368 of `belief2018pac.tex`.
2. **Counterexample 2 (`exists_uniformlyCredalRealisable_upperCredalRisk_eq_one_counterexample`)**:
   constructs a non-singleton credal segment $\mathcal{P}$ and 2-element hypothesis class
   $\mathcal{H} = \{\mathrm{id}, \mathrm{const}\;\mathrm{false}\}$ satisfying strong uniform credal
   realisability ($\exists h^* \in \mathcal{H}, \forall p \in \mathcal{P}, L_p(h^*) = 0$, implying
   both Option 1 aligned training and Option 2 Eq. (18)) together with a global ERM family
   $\hat{h}_n$ such that for every $n > 0$ and every $\varepsilon < 1$,
   $\mathbb{P}_{p_0^{\otimes n}}(\sup_{p \in \mathcal{P}} L_p(\hat{h}_n(T)) > \varepsilon) = 1$.
   Thus no $n$-vanishing worst-case credal PAC bound can hold without controlling the credal risk
   spread $\Delta(\mathcal{H}, \mathcal{P})$ (which equals $1$ here).
3. **Non-vacuity witness (`exists_uniformlyCredalRealisable_nontrivial_pac_witness`)**:
   constructs a genuinely non-degenerate credal segment $\mathcal{P}$ on `Bool × Bool` with
   strictly intermediate credal risk spread $0 < \Delta(\mathcal{H}, \mathcal{P}) = 1/4 < 1/2$,
   uniform credal realisability (Eq. (18)), nonempty worst-case bad hypothesis set
   $B_{\mathcal{P}}(1/3)$, and the canonical repaired Theorem 2 confidence bound (Eq. (17)) with
   threshold `credalPACEpsilon 𝓟 ℋ n δ` for all $\hat{p} \in \mathcal{P}$, $n > 0$, and
   $\delta > 0$.

## Main declarations

* `Papers.arxiv_2402_14759.exists_credalRealisable_not_empiricalRisk_eq_zero_counterexample`
* `Papers.arxiv_2402_14759.exists_uniformlyCredalRealisable_upperCredalRisk_eq_one_counterexample`
* `Papers.arxiv_2402_14759.exists_uniformlyCredalRealisable_nontrivial_pac_witness`

## Source correspondence

* `belief2018pac.tex` (`arXiv:2402.14759v1`):
  - Section 5, Theorem 2, lines 337–379:
    - Lines 364–368 (failure of Eq. (15), under existential credal
      realisability Eq. (16), when $\hat{p} \ne p^*$):
      `exists_credalRealisable_not_empiricalRisk_eq_zero_counterexample`.
    - Lines 349–352 & 370–378 (necessity of the credal risk spread term in Eq. (17) even under
      strong uniform credal realisability Eq. (18) and aligned training):
      `exists_uniformlyCredalRealisable_upperCredalRisk_eq_one_counterexample`.
    - Lines 349–352 & 372 (non-degenerate intended-domain instantiation of repaired Theorem 2 with
      $0 < \Delta(\mathcal{H}, \mathcal{P}) < 1/2$):
      `exists_uniformlyCredalRealisable_nontrivial_pac_witness`.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2402_14759

/-! ### 1. Counterexample to Eq. (15) under Existential Credal Realisability (Eq. (16)) -/

/-- **Counterexample 1: failure of Eq. (15) and Theorem 2 under existential
credal realisability (Eq. (16)) alone when $\hat{p} \ne p^*$** (confirming
Section 5, lines 364–368 and `README.md#formalization-notes`): on `Bool × Bool`, let
$\mathcal{H} = \{\mathrm{id}\}$
and let $\mathcal{P}$ be the convex credal segment between $p^* = \delta_{(\mathrm{false},
\mathrm{false})}$ and $\hat{p} = \delta_{(\mathrm{false}, \mathrm{true})}$. Then:
1. $\mathcal{P}$ is a credal set (`IsCredalSet 𝓟`) and $\mathcal{H}$ satisfies existential credal
   realisability `IsCredalRealisable 𝓟 zeroOneLoss ℋ` (since $L_{p^*}(\mathrm{id}) = 0$).
2. Under the training distribution $\hat{p} \in \mathcal{P}$ and sample size $n = 1$, for the
   unique ERM $\hat{h}(T) = \mathrm{id}$,
   - $\mathbb{P}_{\hat{p}^{\otimes 1}}(\hat{h}(T) \in B_{\mathcal{P}}(1/2)) = 1$,
   - $\mathbb{P}_{\hat{p}^{\otimes 1}}(\exists h \in B_{\mathcal{P}}(1/2), \hat{L}_T(h) = 0) = 0$,
   so Eq. (15) ($\mathbb{P}(\hat{h} \in B) \le \mathbb{P}(\exists h \in B, \hat{L}(h) = 0)$) fails
   strictly ($1 > 0$). -/
theorem exists_credalRealisable_not_empiricalRisk_eq_zero_counterexample :
    ∃ (𝓟 : Set (Measure (Bool × Bool))) (pStar pHat : Measure (Bool × Bool))
      (ℋ : Finset (Bool → Bool)) (hHat : (Fin 1 → Bool × Bool) → (Bool → Bool)),
      IsCredalSet 𝓟 ∧
      pStar ∈ 𝓟 ∧ pHat ∈ 𝓟 ∧
      IsCredalRealisable 𝓟 zeroOneLoss (ℋ : Set (Bool → Bool)) ∧
      (∀ T, IsEmpiricalRiskMinimizer zeroOneLoss (ℋ : Set (Bool → Bool)) T (hHat T)) ∧
      (Measure.pi fun _ : Fin 1 ↦ pHat).real
        {T : Fin 1 → Bool × Bool | hHat T ∈ credalBadHypotheses 𝓟 ℋ (1 / 2)} = 1 ∧
      (Measure.pi fun _ : Fin 1 ↦ pHat).real
        {T : Fin 1 → Bool × Bool | ∃ h ∈ credalBadHypotheses 𝓟 ℋ (1 / 2),
          empiricalRisk zeroOneLoss T h = 0} = 0 := by
  let pStar : Measure (Bool × Bool) := Measure.dirac (false, false)
  let pHat : Measure (Bool × Bool) := Measure.dirac (false, true)
  let 𝓟 : Set (Measure (Bool × Bool)) := credalSegment pStar pHat
  let ℋ : Finset (Bool → Bool) := {id}
  let hHat : (Fin 1 → Bool × Bool) → (Bool → Bool) := fun _ ↦ id
  have hcred : IsCredalSet 𝓟 := isCredalSet_credalSegment pStar pHat
  have hprob : ∀ p ∈ 𝓟, IsProbabilityMeasure p := (isCredalSet_iff.mp hcred).2.1
  have hpStar : pStar ∈ 𝓟 := left_mem_credalSegment pStar pHat
  have hpHat : pHat ∈ 𝓟 := right_mem_credalSegment pStar pHat
  have hm_id : MeasurableSet (errorEvent (id : Bool → Bool)) := MeasurableSet.of_discrete
  have hL_star : expectedRisk pStar zeroOneLoss (id : Bool → Bool) = 0 := by
    rw [expectedRisk_zeroOneLoss_eq_measureReal_errorEvent pStar hm_id]
    have hnot : (false, false) ∉ errorEvent (id : Bool → Bool) := by simp [mem_errorEvent_iff]
    simp [measureReal_def, pStar, Measure.dirac_apply' _ hm_id, hnot]
  have hL_hat : expectedRisk pHat zeroOneLoss (id : Bool → Bool) = 1 := by
    rw [expectedRisk_zeroOneLoss_eq_measureReal_errorEvent pHat hm_id]
    have hmem : (false, true) ∈ errorEvent (id : Bool → Bool) := by simp [mem_errorEvent_iff]
    simp [measureReal_def, pHat, Measure.dirac_apply' _ hm_id, hmem]
  have hreal : IsCredalRealisable 𝓟 zeroOneLoss (ℋ : Set (Bool → Bool)) :=
    isCredalRealisable_iff.mpr ⟨id, by simp [ℋ], pStar, hpStar, hL_star⟩
  have herm : ∀ T, IsEmpiricalRiskMinimizer zeroOneLoss (ℋ : Set (Bool → Bool)) T (hHat T) := by
    intro T
    refine ⟨by simp [ℋ, hHat], fun h hh ↦ ?_⟩
    have : h = id := by simpa [ℋ] using hh
    subst this; exact le_rfl
  have hid_bad : (id : Bool → Bool) ∈ credalBadHypotheses 𝓟 ℋ (1 / 2) := by
    rw [mem_credalBadHypotheses_iff]
    refine ⟨by simp [ℋ], ?_⟩
    have h1 : (1 : ℝ) ≤ upperCredalRisk 𝓟 zeroOneLoss (id : Bool → Bool) :=
      hL_hat ▸ expectedRisk_zeroOneLoss_le_upperCredalRisk hprob hpHat id
    linarith
  have hprob_bad : (Measure.pi fun _ : Fin 1 ↦ pHat).real
      {T : Fin 1 → Bool × Bool | hHat T ∈ credalBadHypotheses 𝓟 ℋ (1 / 2)} = 1 := by
    have hset : {T : Fin 1 → Bool × Bool | hHat T ∈ credalBadHypotheses 𝓟 ℋ (1 / 2)} =
        Set.univ := by
      ext T; simp only [mem_ofPred_eq, mem_univ, iff_true, hHat]; exact hid_bad
    rw [hset, probReal_univ]
  have hprob_zero : (Measure.pi fun _ : Fin 1 ↦ pHat).real
      {T : Fin 1 → Bool × Bool | ∃ h ∈ credalBadHypotheses 𝓟 ℋ (1 / 2),
        empiricalRisk zeroOneLoss T h = 0} = 0 := by
    have hsub : {T : Fin 1 → Bool × Bool | ∃ h ∈ credalBadHypotheses 𝓟 ℋ (1 / 2),
        empiricalRisk zeroOneLoss T h = 0} ⊆
        {T : Fin 1 → Bool × Bool | empiricalRisk zeroOneLoss T (id : Bool → Bool) = 0} := by
      rintro T ⟨h, hh, hzero⟩
      have h_in : h ∈ ℋ := credalBadHypotheses_subset 𝓟 ℋ (1 / 2) hh
      have : h = id := by simpa [ℋ] using h_in
      rwa [← this]
    have hzero_id : (Measure.pi fun _ : Fin 1 ↦ pHat).real
        {T : Fin 1 → Bool × Bool | empiricalRisk zeroOneLoss T (id : Bool → Bool) = 0} = 0 := by
      rw [measureReal_empiricalRisk_zeroOneLoss_eq_zero pHat zero_lt_one hm_id, hL_hat,
        sub_self, zero_pow one_ne_zero]
    exact le_antisymm
      ((measureReal_mono hsub (measure_ne_top _ _)).trans_eq hzero_id) measureReal_nonneg
  exact ⟨𝓟, pStar, pHat, ℋ, hHat, hcred, hpStar, hpHat, hreal, herm, hprob_bad, hprob_zero⟩

/-! ### 2. Necessity of `credalRiskSpread` under Strong Uniform Credal Realisability -/

/-- **Counterexample 2: impossibility of an $n$-vanishing worst-case credal PAC bound even under
strong uniform credal realisability (Eq. (18)) and aligned training (Option 1)**:
on `Bool × Bool`, let $p_0 = \delta_{(\mathrm{false}, \mathrm{false})}$,
$p_1 = \delta_{(\mathrm{true}, \mathrm{true})}$, $\mathcal{P} = \mathrm{credalSegment}\;p_0\;p_1$,
and $\mathcal{H} = \{\mathrm{id}, \mathrm{const}\;\mathrm{false}\}$. Then:
1. $\mathcal{P}$ is a non-singleton credal set ($p_0 \ne p_1$) and $|\mathcal{H}| = 2$.
2. Strong uniform credal realisability holds: $h^* = \mathrm{id} \in \mathcal{H}$ achieves
   $L_p(\mathrm{id}) = 0$ simultaneously for every $p \in \mathcal{P}$, implying both Option 1
   aligned training and Option 2 uniform credal realisability (Eq. (18)).
3. The credal risk spread equals $\Delta(\mathcal{H}, \mathcal{P}) = 1$.
4. There exists a global ERM family $\hat{h}_n$ (minimising empirical zero-one risk over
   $\mathcal{H}$ on every sample $T : \mathrm{Fin}\;n \to \mathrm{Bool} \times \mathrm{Bool}$)
   such that for every $n > 0$ and every $\varepsilon < 1$,
   $\mathbb{P}_{T \sim p_0^{\otimes n}}(\sup_{p \in \mathcal{P}} L_p(\hat{h}_n(T)) > \varepsilon)
   = 1$. -/
theorem exists_uniformlyCredalRealisable_upperCredalRisk_eq_one_counterexample :
    ∃ (𝓟 : Set (Measure (Bool × Bool))) (p₀ p₁ : Measure (Bool × Bool))
      (ℋ : Finset (Bool → Bool))
      (hHat : ∀ n : ℕ, (Fin n → Bool × Bool) → (Bool → Bool)),
      IsCredalSet 𝓟 ∧
      p₀ ∈ 𝓟 ∧ p₁ ∈ 𝓟 ∧ p₀ ≠ p₁ ∧
      ℋ.card = 2 ∧
      (∃ hStar ∈ ℋ, ∀ p ∈ 𝓟, expectedRisk p zeroOneLoss hStar = 0) ∧
      IsUniformlyCredalRealisable 𝓟 zeroOneLoss (ℋ : Set (Bool → Bool)) ∧
      credalRiskSpread 𝓟 zeroOneLoss (ℋ : Set (Bool → Bool)) = 1 ∧
      (∀ (n : ℕ) (T : Fin n → Bool × Bool),
        IsEmpiricalRiskMinimizer zeroOneLoss (ℋ : Set (Bool → Bool)) T (hHat n T)) ∧
      ∀ (n : ℕ), 0 < n → ∀ (ε : ℝ), ε < 1 →
        (Measure.pi fun _ : Fin n ↦ p₀).real
          {T : Fin n → Bool × Bool |
            ε < upperCredalRisk 𝓟 zeroOneLoss (hHat n T)} = 1 := by
  classical
  let p₀ : Measure (Bool × Bool) := Measure.dirac (false, false)
  let p₁ : Measure (Bool × Bool) := Measure.dirac (true, true)
  let 𝓟 : Set (Measure (Bool × Bool)) := credalSegment p₀ p₁
  let hFalse : Bool → Bool := fun _ ↦ false
  let ℋ : Finset (Bool → Bool) := {id, hFalse}
  let hHat : ∀ n : ℕ, (Fin n → Bool × Bool) → (Bool → Bool) := fun _ T ↦
    if empiricalRisk zeroOneLoss T hFalse ≤ empiricalRisk zeroOneLoss T id then hFalse else id
  have hcred : IsCredalSet 𝓟 := isCredalSet_credalSegment p₀ p₁
  have hprob : ∀ p ∈ 𝓟, IsProbabilityMeasure p := (isCredalSet_iff.mp hcred).2.1
  have hp₀ : p₀ ∈ 𝓟 := left_mem_credalSegment p₀ p₁
  have hp₁ : p₁ ∈ 𝓟 := right_mem_credalSegment p₀ p₁
  have hp_ne : p₀ ≠ p₁ := by
    intro h
    have hval : p₀ {(false, false)} = p₁ {(false, false)} :=
      congrArg (fun μ ↦ μ {(false, false)}) h
    have h0 : p₀ {(false, false)} = 1 := by
      simp [p₀, Measure.dirac_apply' _ MeasurableSet.of_discrete]
    have h1 : p₁ {(false, false)} = 0 := by
      simp [p₁, Measure.dirac_apply' _ MeasurableSet.of_discrete]
    rw [h0, h1] at hval
    exact one_ne_zero hval
  have hne_fn : (id : Bool → Bool) ≠ hFalse := fun h ↦ by
    have := congrFun h true; revert this; decide
  have hcard : ℋ.card = 2 := Finset.card_pair hne_fn
  have hm_id : MeasurableSet (errorEvent (id : Bool → Bool)) := MeasurableSet.of_discrete
  have hm_f : MeasurableSet (errorEvent hFalse) := MeasurableSet.of_discrete
  have hL_id : ∀ p ∈ 𝓟, expectedRisk p zeroOneLoss (id : Bool → Bool) = 0 := by
    intro p hp
    rcases mem_credalSegment_iff.mp hp with ⟨a, b, _, rfl⟩
    rw [expectedRisk_zeroOneLoss_eq_measureReal_errorEvent _ hm_id]
    have h0 : (false, false) ∉ errorEvent (id : Bool → Bool) := by simp [mem_errorEvent_iff]
    have h1 : (true, true) ∉ errorEvent (id : Bool → Bool) := by simp [mem_errorEvent_iff]
    simp [measureReal_def, p₀, p₁, Measure.dirac_apply' _ hm_id, h0, h1]
  have hstrong : ∃ hStar ∈ ℋ, ∀ p ∈ 𝓟, expectedRisk p zeroOneLoss hStar = 0 :=
    ⟨id, by simp [ℋ], hL_id⟩
  have hunif : IsUniformlyCredalRealisable 𝓟 zeroOneLoss (ℋ : Set (Bool → Bool)) :=
    isUniformlyCredalRealisable_iff.mpr fun p hp ↦ ⟨id, by simp [ℋ], hL_id p hp⟩
  have hL_f₀ : expectedRisk p₀ zeroOneLoss hFalse = 0 := by
    rw [expectedRisk_zeroOneLoss_eq_measureReal_errorEvent p₀ hm_f]
    have h0 : (false, false) ∉ errorEvent hFalse := by simp [mem_errorEvent_iff, hFalse]
    simp [measureReal_def, p₀, Measure.dirac_apply' _ hm_f, h0]
  have hL_f₁ : expectedRisk p₁ zeroOneLoss hFalse = 1 := by
    rw [expectedRisk_zeroOneLoss_eq_measureReal_errorEvent p₁ hm_f]
    have h1 : (true, true) ∈ errorEvent hFalse := by simp [mem_errorEvent_iff, hFalse]
    simp [measureReal_def, p₁, Measure.dirac_apply' _ hm_f, h1]
  have hup_f : upperCredalRisk 𝓟 zeroOneLoss hFalse = 1 :=
    le_antisymm (upperCredalRisk_zeroOneLoss_le_one hprob hFalse)
      (hL_f₁ ▸ expectedRisk_zeroOneLoss_le_upperCredalRisk hprob hp₁ hFalse)
  have hlo_f : lowerCredalRisk 𝓟 zeroOneLoss hFalse = 0 :=
    le_antisymm (hL_f₀ ▸ lowerCredalRisk_le_expectedRisk_zeroOneLoss hp₀ hFalse)
      (lowerCredalRisk_zeroOneLoss_nonneg 𝓟 hFalse)
  have hup_id : upperCredalRisk 𝓟 zeroOneLoss (id : Bool → Bool) = 0 := by
    refine le_antisymm ?_
      ((hL_id p₀ hp₀) ▸ expectedRisk_zeroOneLoss_le_upperCredalRisk hprob hp₀ id)
    rw [upperCredalRisk_def]
    refine csSup_le (Set.Nonempty.image _ ⟨p₀, hp₀⟩) ?_
    rintro _ ⟨p, hp, rfl⟩
    exact (hL_id p hp).le
  have hlo_id : lowerCredalRisk 𝓟 zeroOneLoss (id : Bool → Bool) = 0 :=
    le_antisymm ((hL_id p₀ hp₀) ▸ lowerCredalRisk_le_expectedRisk_zeroOneLoss hp₀ id)
      (lowerCredalRisk_zeroOneLoss_nonneg 𝓟 id)
  have hspread : credalRiskSpread 𝓟 zeroOneLoss (ℋ : Set (Bool → Bool)) = 1 := by
    rw [credalRiskSpread_def]
    have himg :
        (fun h ↦ upperCredalRisk 𝓟 zeroOneLoss h - lowerCredalRisk 𝓟 zeroOneLoss h) ''
          (ℋ : Set (Bool → Bool)) = {0, 1} := by
      ext x
      simp only [mem_image, Finset.mem_coe, ℋ, Finset.mem_insert, Finset.mem_singleton,
        mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨h, rfl | rfl, rfl⟩
        · left; rw [hup_id, hlo_id, sub_self]
        · right; rw [hup_f, hlo_f, sub_zero]
      · rintro (rfl | rfl)
        · exact ⟨id, Or.inl rfl, by rw [hup_id, hlo_id, sub_self]⟩
        · exact ⟨hFalse, Or.inr rfl, by rw [hup_f, hlo_f, sub_zero]⟩
    rw [himg, csSup_pair, max_eq_right zero_le_one]
  have herm : ∀ (n : ℕ) (T : Fin n → Bool × Bool),
      IsEmpiricalRiskMinimizer zeroOneLoss (ℋ : Set (Bool → Bool)) T (hHat n T) := by
    intro n T
    by_cases hle : empiricalRisk zeroOneLoss T hFalse ≤ empiricalRisk zeroOneLoss T id
    · refine ⟨by simp [hHat, hle, ℋ], fun h hh ↦ ?_⟩
      simp only [hHat, hle, ↓reduceIte]
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hh) with rfl | hh'
      · exact hle
      · rw [Finset.mem_singleton.mp hh']
    · refine ⟨by simp [hHat, hle, ℋ], fun h hh ↦ ?_⟩
      simp only [hHat, hle, ↓reduceIte]
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hh) with rfl | hh'
      · exact le_rfl
      · rw [Finset.mem_singleton.mp hh']
        exact (not_le.mp hle).le
  have hfail : ∀ (n : ℕ), 0 < n → ∀ (ε : ℝ), ε < 1 →
      (Measure.pi fun _ : Fin n ↦ p₀).real
        {T : Fin n → Bool × Bool | ε < upperCredalRisk 𝓟 zeroOneLoss (hHat n T)} = 1 := by
    intro n hn ε hε
    let Pn : Measure (Fin n → Bool × Bool) := Measure.pi fun _ : Fin n ↦ p₀
    have : IsProbabilityMeasure Pn := by dsimp [Pn]; infer_instance
    have hsub : {T : Fin n → Bool × Bool | empiricalRisk zeroOneLoss T hFalse = 0} ⊆
        {T : Fin n → Bool × Bool | ε < upperCredalRisk 𝓟 zeroOneLoss (hHat n T)} := by
      intro T hT
      have hzero : empiricalRisk zeroOneLoss T hFalse = 0 := by
        simpa only [mem_ofPred_eq] using hT
      have hnn : 0 ≤ empiricalRisk zeroOneLoss T (id : Bool → Bool) :=
        mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
          (Finset.sum_nonneg fun i _ ↦ zeroOneLoss_nonneg id (T i))
      have hle : empiricalRisk zeroOneLoss T hFalse ≤
          empiricalRisk zeroOneLoss T (id : Bool → Bool) := hzero.symm ▸ hnn
      change ε < upperCredalRisk 𝓟 zeroOneLoss (hHat n T)
      simp only [hHat, hle, ↓reduceIte, hup_f]
      exact hε
    have hprob_one : Pn.real {T : Fin n → Bool × Bool | empiricalRisk zeroOneLoss T hFalse = 0} =
        1 := by
      dsimp [Pn]
      rw [measureReal_empiricalRisk_zeroOneLoss_eq_zero p₀ hn hm_f, hL_f₀, sub_zero, one_pow]
    have hle_one : Pn.real
        {T : Fin n → Bool × Bool | ε < upperCredalRisk 𝓟 zeroOneLoss (hHat n T)} ≤ 1 := by
      simpa only [probReal_univ] using
        measureReal_mono (subset_univ _) (measure_ne_top Pn _)
    exact le_antisymm hle_one
      (hprob_one ▸ measureReal_mono hsub (measure_ne_top Pn _))
  exact ⟨𝓟, p₀, p₁, ℋ, hHat, hcred, hp₀, hp₁, hp_ne, hcard, hstrong, hunif, hspread, herm, hfail⟩

/-! ### 3. Non-Degenerate Intended-Domain Witness for Repaired Theorem 2 -/

/-- **Intended-domain non-vacuity witness for uniform credal realisability (Eq. (18)) and
canonical repaired Theorem 2 (Eq. (17)) with strictly positive credal risk spread**:
on `Bool × Bool`, let $p_0 = \frac{3}{4}\delta_{(\mathrm{false}, \mathrm{false})} +
\frac{1}{4}\delta_{(\mathrm{true}, \mathrm{true})}$,
$p_1 = \frac{1}{2}\delta_{(\mathrm{false}, \mathrm{false})} +
\frac{1}{2}\delta_{(\mathrm{true}, \mathrm{true})}$,
$\mathcal{P} = \mathrm{credalSegment}\;p_0\;p_1$, and
$\mathcal{H} = \{\mathrm{id}, \mathrm{const}\;\mathrm{false}\}$. Then:
1. `IsCredalSet 𝓟` with distinct endpoints $p_0 \ne p_1$ and $|\mathcal{H}| = 2$;
2. `IsUniformlyCredalRealisable 𝓟 zeroOneLoss ℋ` (since $L_p(\mathrm{id}) = 0$ for all
   $p \in \mathcal{P}$);
3. Genuine non-constant credal risk on `const false`:
   $\inf_{p \in \mathcal{P}} L_p(\mathrm{const}\;\mathrm{false}) = 1/4$,
   $\sup_{p \in \mathcal{P}} L_p(\mathrm{const}\;\mathrm{false}) = 1/2$, and
   $\Delta(\mathcal{H}, \mathcal{P}) = 1/4 \in (0, 1/2)$;
4. `credalBadHypotheses 𝓟 ℋ (1 / 3)` is nonempty;
5. For every training distribution $\hat{p} \in \mathcal{P}$, sample size $n > 0$, and confidence
   parameter $\delta > 0$, the canonical ERM `finsetERM` satisfies
   $\mathbb{P}_{T \sim \hat{p}^{\otimes n}}\left(\sup_{p \in \mathcal{P}} L_p(\hat{h}(T)) \le
     \varepsilon(\mathcal{H}, \mathcal{P}, n, \delta)\right) \ge 1 - \delta$. -/
theorem exists_uniformlyCredalRealisable_nontrivial_pac_witness :
    ∃ (𝓟 : Set (Measure (Bool × Bool))) (p₀ p₁ : Measure (Bool × Bool))
      (ℋ : Finset (Bool → Bool)) (hℋ : ℋ.Nonempty),
      IsCredalSet 𝓟 ∧
      p₀ ∈ 𝓟 ∧ p₁ ∈ 𝓟 ∧ p₀ ≠ p₁ ∧
      ℋ.card = 2 ∧
      IsUniformlyCredalRealisable 𝓟 zeroOneLoss (ℋ : Set (Bool → Bool)) ∧
      lowerCredalRisk 𝓟 zeroOneLoss (fun _ : Bool ↦ false) = 1 / 4 ∧
      upperCredalRisk 𝓟 zeroOneLoss (fun _ : Bool ↦ false) = 1 / 2 ∧
      credalRiskSpread 𝓟 zeroOneLoss (ℋ : Set (Bool → Bool)) = 1 / 4 ∧
      (credalBadHypotheses 𝓟 ℋ (1 / 3)).Nonempty ∧
      ∀ pHat ∈ 𝓟, ∀ (n : ℕ), 0 < n → ∀ (δ : ℝ), 0 < δ →
        1 - δ ≤ (Measure.pi fun _ : Fin n ↦ pHat).real
          {T : Fin n → Bool × Bool |
            upperCredalRisk 𝓟 zeroOneLoss (finsetERM zeroOneLoss ℋ hℋ T) ≤
              credalPACEpsilon 𝓟 ℋ n δ} := by
  classical
  let δ₀ : Measure (Bool × Bool) := Measure.dirac (false, false)
  let δ₁ : Measure (Bool × Bool) := Measure.dirac (true, true)
  let p₀ : Measure (Bool × Bool) := (3 / 4 : ℝ≥0∞) • δ₀ + (1 / 4 : ℝ≥0∞) • δ₁
  let p₁ : Measure (Bool × Bool) := (1 / 2 : ℝ≥0∞) • δ₀ + (1 / 2 : ℝ≥0∞) • δ₁
  let 𝓟 : Set (Measure (Bool × Bool)) := credalSegment p₀ p₁
  let hFalse : Bool → Bool := fun _ ↦ false
  let ℋ : Finset (Bool → Bool) := {id, hFalse}
  have h34 : (3 / 4 : ℝ≥0∞) + (1 / 4 : ℝ≥0∞) = 1 := by
    rw [← ENNReal.add_div]
    have h4 : (3 : ℝ≥0∞) + 1 = 4 := by norm_num
    rw [h4, ENNReal.div_self (by norm_num) (by norm_num)]
  have h12 : (1 / 2 : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) = 1 := ENNReal.add_halves 1
  have hp₀_prob : IsProbabilityMeasure p₀ := isProbabilityMeasure_convex_combo h34
  have hp₁_prob : IsProbabilityMeasure p₁ := isProbabilityMeasure_convex_combo h12
  have hcred : IsCredalSet 𝓟 := isCredalSet_credalSegment p₀ p₁
  have hprob : ∀ p ∈ 𝓟, IsProbabilityMeasure p := (isCredalSet_iff.mp hcred).2.1
  have hp₀ : p₀ ∈ 𝓟 := left_mem_credalSegment p₀ p₁
  have hp₁ : p₁ ∈ 𝓟 := right_mem_credalSegment p₀ p₁
  have hp_ne : p₀ ≠ p₁ := by
    intro h
    have hval : p₀ {(true, true)} = p₁ {(true, true)} :=
      congrArg (fun μ ↦ μ {(true, true)}) h
    have h0 : p₀ {(true, true)} = 1 / 4 := by
      simp [p₀, δ₀, δ₁, Measure.dirac_apply' _ MeasurableSet.of_discrete]
    have h1 : p₁ {(true, true)} = 1 / 2 := by
      simp [p₁, δ₀, δ₁, Measure.dirac_apply' _ MeasurableSet.of_discrete]
    rw [h0, h1] at hval
    have hreal : ((1 / 4 : ℝ≥0∞)).toReal = ((1 / 2 : ℝ≥0∞)).toReal :=
      congrArg ENNReal.toReal hval
    norm_num at hreal
  have hne_fn : (id : Bool → Bool) ≠ hFalse := fun h ↦ by
    have := congrFun h true; revert this; decide
  have hℋ_ne : ℋ.Nonempty := ⟨id, by simp [ℋ]⟩
  have hcard : ℋ.card = 2 := Finset.card_pair hne_fn
  have hm_id : MeasurableSet (errorEvent (id : Bool → Bool)) := MeasurableSet.of_discrete
  have hm_f : MeasurableSet (errorEvent hFalse) := MeasurableSet.of_discrete
  have h0_id : (false, false) ∉ errorEvent (id : Bool → Bool) := by simp [mem_errorEvent_iff]
  have h1_id : (true, true) ∉ errorEvent (id : Bool → Bool) := by simp [mem_errorEvent_iff]
  have h0_f : (false, false) ∉ errorEvent hFalse := by simp [mem_errorEvent_iff, hFalse]
  have h1_f : (true, true) ∈ errorEvent hFalse := by simp [mem_errorEvent_iff, hFalse]
  have hL_id : ∀ p ∈ 𝓟, expectedRisk p zeroOneLoss (id : Bool → Bool) = 0 := by
    intro p hp
    rcases mem_credalSegment_iff.mp hp with ⟨a, b, _, rfl⟩
    rw [expectedRisk_zeroOneLoss_eq_measureReal_errorEvent _ hm_id]
    simp [measureReal_def, p₀, p₁, δ₀, δ₁, Measure.dirac_apply' _ hm_id, h0_id, h1_id]
  have hunif : IsUniformlyCredalRealisable 𝓟 zeroOneLoss (ℋ : Set (Bool → Bool)) :=
    isUniformlyCredalRealisable_iff.mpr fun p hp ↦ ⟨id, by simp [ℋ], hL_id p hp⟩
  have hp₀_f : p₀ (errorEvent hFalse) = 1 / 4 := by
    simp [p₀, δ₀, δ₁, Measure.dirac_apply' _ hm_f, h0_f, h1_f]
  have hp₁_f : p₁ (errorEvent hFalse) = 1 / 2 := by
    simp [p₁, δ₀, δ₁, Measure.dirac_apply' _ hm_f, h0_f, h1_f]
  have hL_f₀ : expectedRisk p₀ zeroOneLoss hFalse = 1 / 4 := by
    rw [expectedRisk_zeroOneLoss_eq_measureReal_errorEvent p₀ hm_f, measureReal_def, hp₀_f]
    norm_num
  have hL_f₁ : expectedRisk p₁ zeroOneLoss hFalse = 1 / 2 := by
    rw [expectedRisk_zeroOneLoss_eq_measureReal_errorEvent p₁ hm_f, measureReal_def, hp₁_f]
    norm_num
  have hL_f_bounds : ∀ p ∈ 𝓟,
      (1 / 4 : ℝ) ≤ expectedRisk p zeroOneLoss hFalse ∧
        expectedRisk p zeroOneLoss hFalse ≤ 1 / 2 := by
    intro p hp
    rcases mem_credalSegment_iff.mp hp with ⟨a, b, hab, rfl⟩
    have ha_ne : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans_eq hab)
    have hb_ne : b ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (le_add_self.trans_eq hab)
    have hsum : a.toReal + b.toReal = 1 := by
      rw [← ENNReal.toReal_add ha_ne hb_ne, hab, ENNReal.toReal_one]
    have ha0 : 0 ≤ a.toReal := ENNReal.toReal_nonneg
    have hb0 : 0 ≤ b.toReal := ENNReal.toReal_nonneg
    have hval : expectedRisk (a • p₀ + b • p₁) zeroOneLoss hFalse =
        a.toReal * (1 / 4) + b.toReal * (1 / 2) := by
      rw [expectedRisk_zeroOneLoss_eq_measureReal_errorEvent _ hm_f, measureReal_def]
      simp only [add_apply, smul_apply, smul_eq_mul, hp₀_f, hp₁_f]
      have h14_ne : (1 / 4 : ℝ≥0∞) ≠ ⊤ := by norm_num
      have h12_ne : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by norm_num
      rw [ENNReal.toReal_add (ENNReal.mul_ne_top ha_ne h14_ne)
        (ENNReal.mul_ne_top hb_ne h12_ne), ENNReal.toReal_mul, ENNReal.toReal_mul]
      norm_num
    rw [hval]
    constructor <;> linarith
  have hlo_f : lowerCredalRisk 𝓟 zeroOneLoss hFalse = 1 / 4 := by
    refine le_antisymm (hL_f₀ ▸ lowerCredalRisk_le_expectedRisk_zeroOneLoss hp₀ hFalse) ?_
    rw [lowerCredalRisk_def]
    refine le_csInf (Set.Nonempty.image _ ⟨p₀, hp₀⟩) ?_
    rintro _ ⟨p, hp, rfl⟩
    exact (hL_f_bounds p hp).1
  have hup_f : upperCredalRisk 𝓟 zeroOneLoss hFalse = 1 / 2 := by
    refine le_antisymm ?_ (hL_f₁ ▸ expectedRisk_zeroOneLoss_le_upperCredalRisk hprob hp₁ hFalse)
    rw [upperCredalRisk_def]
    refine csSup_le (Set.Nonempty.image _ ⟨p₀, hp₀⟩) ?_
    rintro _ ⟨p, hp, rfl⟩
    exact (hL_f_bounds p hp).2
  have hup_id : upperCredalRisk 𝓟 zeroOneLoss (id : Bool → Bool) = 0 := by
    refine le_antisymm ?_
      ((hL_id p₀ hp₀) ▸ expectedRisk_zeroOneLoss_le_upperCredalRisk hprob hp₀ id)
    rw [upperCredalRisk_def]
    refine csSup_le (Set.Nonempty.image _ ⟨p₀, hp₀⟩) ?_
    rintro _ ⟨p, hp, rfl⟩
    exact (hL_id p hp).le
  have hlo_id : lowerCredalRisk 𝓟 zeroOneLoss (id : Bool → Bool) = 0 :=
    le_antisymm ((hL_id p₀ hp₀) ▸ lowerCredalRisk_le_expectedRisk_zeroOneLoss hp₀ id)
      (lowerCredalRisk_zeroOneLoss_nonneg 𝓟 id)
  have hspread : credalRiskSpread 𝓟 zeroOneLoss (ℋ : Set (Bool → Bool)) = 1 / 4 := by
    rw [credalRiskSpread_def]
    have himg :
        (fun h ↦ upperCredalRisk 𝓟 zeroOneLoss h - lowerCredalRisk 𝓟 zeroOneLoss h) ''
          (ℋ : Set (Bool → Bool)) = {0, 1 / 4} := by
      ext x
      simp only [mem_image, Finset.mem_coe, ℋ, Finset.mem_insert, Finset.mem_singleton,
        mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨h, rfl | rfl, rfl⟩
        · left; rw [hup_id, hlo_id, sub_self]
        · right; rw [hup_f, hlo_f]; norm_num
      · rintro (rfl | rfl)
        · exact ⟨id, Or.inl rfl, by rw [hup_id, hlo_id, sub_self]⟩
        · exact ⟨hFalse, Or.inr rfl, by rw [hup_f, hlo_f]; norm_num⟩
    rw [himg, csSup_pair, max_eq_right (by norm_num)]
  have hbad : hFalse ∈ credalBadHypotheses 𝓟 ℋ (1 / 3) := by
    rw [mem_credalBadHypotheses_iff]
    refine ⟨by simp [ℋ], ?_⟩
    rw [hup_f]
    norm_num
  refine ⟨𝓟, p₀, p₁, ℋ, hℋ_ne, hcred, hp₀, hp₁, hp_ne, hcard, hunif, hlo_f, hup_f, hspread,
    ⟨hFalse, hbad⟩, fun pHat hpHat n hn δ hδ ↦ ?_⟩
  exact measureReal_upperCredalRisk_erm_le_credalPACEpsilon_ge hprob hpHat hn
    (fun _ _ ↦ MeasurableSet.of_discrete) hunif
    (isEmpiricalRiskMinimizer_finsetERM zeroOneLoss ℋ hℋ_ne) hδ

end Papers.arxiv_2402_14759
