module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Collet, Servet Martínez, "Maxentropy
   completion and properties of some partially defined Stationary Markov chains",
   arXiv:2402.14019, https://arxiv.org/abs/2402.14019. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_14019.TwoSidedRenewalLaws

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Two-Sided Excursion Laws and Size-Biased Straddling Interval

Establishes the exact size-biased distribution of $X_{S^X_{-1}}$ and the conditional and
size-biased labyrinth excursion block laws (`\label{eqa3}` and `\label{eqa3'}`) in Section 4.2 of
Pierre Collet and Servet Martínez, *"Maxentropy completion and properties of some partially defined
Stationary Markov chains"* (`arXiv:2402.14019`).

## Main declarations

* `Papers.arxiv_2402_14019.twoSidedChainLaw_eval_neg_one_renewalTime_eq`: exact size-biased
  visible distribution $\mathbb{P}(X_{S^X_{-1}} = i) = \pi(i)(1 + \sum_d P(i,d) / \pi(I))$.
* `Papers.arxiv_2402_14019.palmStageMeasure_excursion_eq`,
  `Papers.arxiv_2402_14019.palmStageMeasure_excursion_cond_eq`,
  `Papers.arxiv_2402_14019.twoSidedChainLaw_excursion_cond_eq`: conditional law of the
  inter-renewal labyrinth excursion $(W_{S_n+1}, \dots, W_{S_{n+1}-1})$ for $n \ne -1$.
* `Papers.arxiv_2402_14019.palmStageMeasure_neg_one_excursion_eq`,
  `Papers.arxiv_2402_14019.twoSidedChainLaw_neg_one_excursion_eq`: size-biased excursion law
  across $[S_{-1} + 1, S_0 - 1]$.

## Source correspondence

* Section 4.2, Equations,, and in Pierre
  Collet and Servet Martínez, `obsres6.7.tex`.

## Formalization Notes

* `\label{eqa3}` (`obsres6.7.tex`, line 1531) states $n \ne 0$ and $(Z_k : k = 0, \dots, \tau - 2)$
  whereas the excursion strictly between $S_n$ and $S_{n+1} = S_n + \tau^n + 1$ has $\tau^n$
  states $(Z_k : k = 0, \dots, \tau - 1)$ and independence holds for $n \ne -1$.
-/

public section

namespace Papers.arxiv_2402_14019

open MeasureTheory ProbabilityTheory
open scoped ENNReal

section TwoSidedExcursions

variable {I E : Type*}

private lemma inr_getRight_eq {α β : Type*} {x : α ⊕ β} (hx : x.isRight) :
    Sum.inr (x.getRight hx) = x := by cases x <;> [simp at hx; rfl]

private theorem measure_inter_eq_of_compl_null {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {S A : Set α} (hS : μ Sᶜ = 0) : μ (S ∩ A) = μ A := by
  refine le_antisymm (measure_mono Set.inter_subset_right) ?_
  calc
    μ A ≤ μ ((S ∩ A) ∪ Sᶜ) := measure_mono fun x hx ↦ by by_cases hs : x ∈ S <;> simp [hs, hx]
    _ ≤ μ (S ∩ A) + μ Sᶜ := measure_union_le _ _
    _ = μ (S ∩ A) := by rw [hS, add_zero]

/-- Exact size-biased visible distribution at `S^X_{-1}` under `twoSidedChainLaw`:
`ℙ(X_{S^X_{-1}} = i) = π(i) (1 + ∑_{d ∈ E} P(i, d) / π(I))`. -/
theorem twoSidedChainLaw_eval_neg_one_renewalTime_eq [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsPositiveDist pi)
    (hH1 : SatisfiesH1 P pi) (hH2 : SatisfiesH2 P pi) (i : I) :
    twoSidedChainLaw hP hstat hpi.isProbDist
        {x | x (twoSidedRenewalTimeX (-1) x) = .inl i} =
      ENNReal.ofReal (pi (.inl i) * (1 + (∑ d : E, blockIE P i d) / piMassI pi)) := by
  have hnull := twoSidedChainLaw_goodTwoSidedXSet_compl hP hstat hpi hH1 hH2
  let E_k : ℕ → Set (ℤ → I ⊕ E) := fun k ↦
    {x | twoSidedRenewalTimeX (-1) x = -(k + 1 : ℤ) ∧ x (-(k + 1 : ℤ)) = .inl i}
  have hunion : goodTwoSidedXSet I E ∩ {x : ℤ → I ⊕ E | x (twoSidedRenewalTimeX (-1) x) = .inl i} =
      goodTwoSidedXSet I E ∩ ⋃ k : ℕ, E_k k := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, E_k]
    constructor
    · rintro ⟨hx, hxi⟩
      have hle := twoSidedRenewalTimeX_neg_one_le x
      refine ⟨hx, (-twoSidedRenewalTimeX (-1) x - 1).toNat, ?_, ?_⟩ <;>
        [omega; rwa [show -((-twoSidedRenewalTimeX (-1) x - 1).toNat + 1 : ℤ) =
          twoSidedRenewalTimeX (-1) x by omega]]
    · rintro ⟨hx, k, hk, hxi⟩; exact ⟨hx, hk ▸ hxi⟩
  have hdisj : Pairwise (Function.onFun Disjoint E_k) := by
    intro k₁ k₂ hne; rw [Function.onFun, Set.disjoint_left]; intro x h1 h2
    simp only [Set.mem_ofPred_eq, E_k] at h1 h2; omega
  have hmeas : ∀ k : ℕ, MeasurableSet (E_k k) := fun k ↦
    ((measurableSet_singleton (-(k + 1 : ℤ))).preimage (measurable_twoSidedRenewalTimeX (-1))).inter
      ((measurableSet_singleton (.inl i : I ⊕ E)).preimage (measurable_pi_apply (-(k + 1 : ℤ))))
  rw [← measure_inter_eq_of_compl_null hnull, hunion, measure_inter_eq_of_compl_null hnull,
    measure_iUnion hdisj hmeas]
  have heval : ∀ k : ℕ, twoSidedChainLaw hP hstat hpi.isProbDist (E_k k) =
      ENNReal.ofReal (if k = 0 then pi (.inl i)
        else pi (.inl i) * (∑ d : E, blockIE P i d) * (piMassE pi) ^ (k - 1)) := by
    intro k
    have heq_good : goodTwoSidedXSet I E ∩ E_k k = goodTwoSidedXSet I E ∩
        match k with
        | 0 => {x | x (-1) = .inl i}
        | r + 1 => {x | x (-((r + 2 : ℕ) : ℤ)) = .inl i ∧
            ∀ j : Fin (r + 1), (x (-((r + 1 : ℕ) : ℤ) + j.1)).isRight} := by
      cases k with
      | zero =>
        ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, E_k]
        exact ⟨fun ⟨hx, _, hxi⟩ ↦ ⟨hx, by simpa using hxi⟩,
          fun ⟨hx, hxi⟩ ↦ ⟨hx, (twoSidedRenewalTimeX_neg_one_eq_iff hx (k := 1) le_rfl).mpr
            ⟨fun j hj1 hj2 ↦ by omega, by simp [hxi]⟩, by simpa using hxi⟩⟩
      | succ r =>
        ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, E_k]
        constructor
        · rintro ⟨hx, hk, hxi⟩
          have hspec := (twoSidedRenewalTimeX_neg_one_eq_iff hx (k := r + 2) (by omega)).mp
            (by push_cast at hk ⊢; exact hk)
          refine ⟨hx, by push_cast at hxi ⊢; exact hxi, fun j ↦ ?_⟩
          have hj := hspec.1 (r + 1 - j.1) (by omega) (by omega)
          rwa [show (-((r + 1 : ℕ) : ℤ) + j.1) = -((r + 1 - j.1 : ℕ) : ℤ) by push_cast; omega]
        · rintro ⟨hx, hxi, hr⟩
          refine ⟨hx, (twoSidedRenewalTimeX_neg_one_eq_iff hx (k := r + 2) (by omega)).mpr
              ⟨fun j hj1 hj2 ↦ ?_, by
                push_cast at hxi ⊢
                rw [hxi]
                rfl⟩, ?_⟩
          · have hj := hr ⟨r + 1 - j, by omega⟩
            rwa [show -((r + 1 : ℕ) : ℤ) + ((r + 1 - j : ℕ) : ℤ) = -(j : ℤ) by
              push_cast; omega] at hj
          · push_cast at hxi ⊢; exact hxi
    rw [← measure_inter_eq_of_compl_null hnull, heq_good, measure_inter_eq_of_compl_null hnull]
    cases k with
    | zero =>
      simp only [↓reduceIte]
      simpa using twoSidedChainLaw_eval_singleton hP hstat hpi.isProbDist (-1) (.inl i)
    | succ r =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      let cyl : (Fin (r + 1) → E) → Set (ℤ → I ⊕ E) := fun d ↦
        {x | ∀ t : Fin (r + 2), x (-((r + 2 : ℕ) : ℤ) + t.1) =
          Fin.cases (.inl i : I ⊕ E) (fun q ↦ .inr (d q)) t}
      have hunion_d : {x : ℤ → I ⊕ E | x (-((r + 2 : ℕ) : ℤ)) = .inl i ∧
            ∀ j : Fin (r + 1), (x (-((r + 1 : ℕ) : ℤ) + j.1)).isRight} =
          ⋃ d : Fin (r + 1) → E, cyl d := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, cyl]
        constructor
        · rintro ⟨hxi, hr⟩
          refine ⟨fun j ↦ (x (-((r + 1 : ℕ) : ℤ) + j.1)).getRight (hr j), fun t ↦ ?_⟩
          refine Fin.cases (by simpa using hxi) (fun q ↦ ?_) t
          have hq_eq : -((r + 2 : ℕ) : ℤ) + (q.succ.1 : ℤ) = -((r + 1 : ℕ) : ℤ) + q.1 := by
            simp only [Fin.val_succ]; push_cast; ring
          rw [hq_eq, Fin.cases_succ, inr_getRight_eq (hr q)]
        · rintro ⟨d, hd⟩
          refine ⟨by simpa using hd 0, fun j ↦ ?_⟩
          have hj_eq : -((r + 1 : ℕ) : ℤ) + j.1 = -((r + 2 : ℕ) : ℤ) + j.succ.1 := by
            simp only [Fin.val_succ]; push_cast; ring
          rw [hj_eq, hd j.succ]; simp
      have hdisj_d : Pairwise (Function.onFun Disjoint cyl) := by
        intro d₁ d₂ hne; rw [Function.onFun, Set.disjoint_left]; intro x h1 h2
        apply hne; funext q
        have hq1 := h1 q.succ; rw [h2 q.succ] at hq1; exact Sum.inr.inj hq1.symm
      have hmeas_d : ∀ d : Fin (r + 1) → E, MeasurableSet (cyl d) := fun d ↦ by
        have hcyl_eq : cyl d = ⋂ t : Fin (r + 2),
            (fun x : ℤ → I ⊕ E ↦ x (-((r + 2 : ℕ) : ℤ) + t.1)) ⁻¹'
              {Fin.cases (.inl i : I ⊕ E) (fun q ↦ .inr (d q)) t} := by
          ext x; simp [cyl]
        rw [hcyl_eq]
        exact MeasurableSet.iInter fun t ↦
          (measurableSet_singleton _).preimage (measurable_pi_apply _)
      rw [hunion_d, measure_iUnion hdisj_d hmeas_d, tsum_fintype]
      have hterm_d : ∀ d : Fin (r + 1) → E, twoSidedChainLaw hP hstat hpi.isProbDist (cyl d) =
          ENNReal.ofReal (pi (.inl i) * blockIE P i (d 0) *
            ∏ j : Fin r, blockEE P (d j.castSucc) (d j.succ)) := fun d ↦ by
        rw [twoSidedChainLaw_window_cyl hP hstat hpi.isProbDist (-((r + 2 : ℕ) : ℤ)) (r + 1)]
        congr 1; rw [Fin.cases_zero, Fin.prod_univ_succ]; simp only [Fin.castSucc_zero,
          Fin.cases_zero, Fin.succ_zero_eq_one, Fin.cases_succ]
        rw [blockIE_apply, mul_assoc]; rfl
      simp_rw [hterm_d]
      have hnn : ∀ d ∈ (Finset.univ : Finset (Fin (r + 1) → E)),
          0 ≤ pi (.inl i) * blockIE P i (d 0) *
            ∏ j : Fin r, blockEE P (d j.castSucc) (d j.succ) := fun d _ ↦
        mul_nonneg (mul_nonneg (hpi.1 _).le (hP.1 _ _)) (Finset.prod_nonneg fun j _ ↦ hP.1 _ _)
      rw [← ENNReal.ofReal_sum_of_nonneg hnn]
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum, sum_blockEE_path hP hpi.isProbDist hH1 r (fun e ↦ blockIE P i e)]
  simp_rw [heval]
  rw [tsum_eq_zero_add' CompleteLattice.summable]
  simp only [↓reduceIte, Nat.add_one_ne_zero, Nat.add_sub_cancel]
  have hr0 : 0 ≤ piMassE pi := (piMassE_pos hpi.1).le
  have hr1 : piMassE pi < 1 := piMassE_lt_one hpi
  have hnorm : ‖piMassE pi‖ < 1 := by rw [Real.norm_of_nonneg hr0]; exact hr1
  have h1r : 1 - piMassE pi = piMassI pi := by linarith [piMassI_add_piMassE_eq_one hpi.isProbDist]
  have hI_pos : 0 < piMassI pi := piMassI_pos hpi.1
  have hc_nn : 0 ≤ pi (.inl i) * ∑ d : E, blockIE P i d :=
    mul_nonneg (hpi.1 _).le (Finset.sum_nonneg fun d _ ↦ hP.1 _ _)
  have hsum_tail := (hasSum_geometric_of_norm_lt_one hnorm).mul_left
    (pi (.inl i) * ∑ d : E, blockIE P i d)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun r ↦ mul_nonneg hc_nn (pow_nonneg hr0 r))
      hsum_tail.summable, hsum_tail.tsum_eq, h1r,
    ← ENNReal.ofReal_add (hpi.1 (.inl i)).le (mul_nonneg hc_nn (inv_nonneg.mpr hI_pos.le))]
  congr 1; field_simp [hI_pos.ne']

/-- Equation: for every `n ≠ -1`, `M : ℕ`, and `d : Fin (M + 1) → E`, the joint
distribution of `(S_{n+1} - S_n = M + 2, W_{S_n+1..S_{n+1}-1} = d)` under `palmStageMeasure`
equals `π(E)` times the killed excursion law `initialExcursionLaw hP pi` of `(Z_0, ..., Z_M)` with
`τ_I = M + 1`. -/
theorem palmStageMeasure_excursion_eq [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsPositiveDist pi)
    (hH1 : SatisfiesH1 P pi) (hH2 : SatisfiesH2 P pi) {n : ℤ} (hn : n ≠ -1)
    (M : ℕ) (d : Fin (M + 1) → E) :
    palmStageMeasure hP hstat hpi hH1
        {ω | twoSidedRenewalTime (n + 1) ω.2 ω.1 - twoSidedRenewalTime n ω.2 ω.1 = (M + 2 : ℤ) ∧
          ∀ r : Fin (M + 1), twoSidedProcess (twoSidedRenewalTime n ω.2 ω.1 + 1 + r.1) ω =
            .inr (d r)} =
      ENNReal.ofReal (piMassE pi) *
        initialExcursionLaw hP pi
          (goodExcursionSet I E ∩
            {z | firstHitI z = M + 1 ∧ ∀ r : Fin (M + 1), z r.1 = .inr (d r)}) := by
  let Z : Set (ℕ → I ⊕ E) := goodExcursionSet I E ∩
    {z | firstHitI z = M + 1 ∧ ∀ r : Fin (M + 1), z r.1 = .inr (d r)}
  have hZ_meas : MeasurableSet Z := by
    have hZ_eq : Z = goodExcursionSet I E ∩ ((firstHitI ⁻¹' {M + 1}) ∩
        ⋂ r : Fin (M + 1), (fun z : ℕ → I ⊕ E ↦ z r.1) ⁻¹' {(.inr (d r) : I ⊕ E)}) := by
      ext z; simp [Z]
    rw [hZ_eq]
    exact measurableSet_goodExcursionSet.inter
      (((measurableSet_singleton (M + 1)).preimage measurable_firstHitI).inter
        (MeasurableSet.iInter fun r ↦
          (measurableSet_singleton (.inr (d r) : I ⊕ E)).preimage (measurable_pi_apply r.1)))
  let E_set : Set (RenewalStage I E) := {σ | σ.2.2.1 = false ∧ σ.2.2.2 ∈ Z}
  have hE : MeasurableSet E_set :=
    ((measurableSet_singleton false).preimage
      (measurable_fst.comp (measurable_snd.comp measurable_snd))).inter
      (hZ_meas.preimage (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have hgood_null := palmStageMeasure_good_compl hP hstat hpi hH1
  have hset_eq : goodPalmSet I E ∩ {ω : ℕ × (ℤ → RenewalStage I E) |
        twoSidedRenewalTime (n + 1) ω.2 ω.1 - twoSidedRenewalTime n ω.2 ω.1 = (M + 2 : ℤ) ∧
        ∀ r : Fin (M + 1), twoSidedProcess (twoSidedRenewalTime n ω.2 ω.1 + 1 + r.1) ω =
          .inr (d r)} =
      goodPalmSet I E ∩ {ω | ω.2 n ∈ E_set} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, E_set, Z]
    constructor
    · rintro ⟨hω, hgap, hdr⟩
      have hgap' : stageGap (ω.2 n) = M + 2 := by
        rw [twoSidedRenewalTime_add_one] at hgap; omega
      have hgf : (ω.2 n).2.2.1 = false := by
        cases h : (ω.2 n).2.2.1 with
        | false => rfl | true => simp [stageGap_def, h] at hgap'
      have hhit : firstHitI (ω.2 n).2.2.2 = M + 1 := by
        simp [stageGap_def, hgf] at hgap'; omega
      refine ⟨hω, hgf, hω.2.2.1 n, hhit, fun r ↦ ?_⟩
      have hbt := twoSidedProcess_between_renewalTime (n := n) (ω := ω)
        (t := twoSidedRenewalTime n ω.2 ω.1 + 1 + r.1) (by omega)
        (by rw [twoSidedRenewalTime_add_one, hgap']; omega)
      rw [show (twoSidedRenewalTime n ω.2 ω.1 + 1 + ↑r - twoSidedRenewalTime n ω.2 ω.1 - 1).toNat =
        r.1 by omega] at hbt
      rw [← hbt, hdr r]
    · rintro ⟨hω, hgf, _, hhit, hdr⟩
      have hgap : stageGap (ω.2 n) = M + 2 := by simp [stageGap_def, hgf, hhit]
      refine ⟨hω, by rw [twoSidedRenewalTime_add_one, hgap]; push_cast; ring, fun r ↦ ?_⟩
      have hbt := twoSidedProcess_between_renewalTime (n := n) (ω := ω)
        (t := twoSidedRenewalTime n ω.2 ω.1 + 1 + r.1) (by omega)
        (by rw [twoSidedRenewalTime_add_one, hgap]; omega)
      rw [show (twoSidedRenewalTime n ω.2 ω.1 + 1 + ↑r - twoSidedRenewalTime n ω.2 ω.1 - 1).toNat =
        r.1 by omega] at hbt
      rw [hbt, hdr r]
  have hfact : ∀ i0 : I, initStageMeasure hP pi (E_set ∩ {σ | σ.2.1 = i0}) =
      ENNReal.ofReal (piHatI pi i0) * initStageMeasure hP pi E_set := fun i0 ↦ by
    rw [show E_set ∩ {σ | σ.2.1 = i0} =
        {σ : RenewalStage I E | σ.2.1 = i0 ∧ σ.2.2.1 = false ∧ σ.2.2.2 ∈ Z} by
        ext σ; simp [E_set, and_comm],
      initStageMeasure_snd_false_apply hP hpi i0 hZ_meas,
      show E_set = {σ | σ.2.2.1 = false ∧ σ.2.2.2 ∈ Z} from rfl,
      initStageMeasure_false_apply hP hpi hZ_meas]
  have hinit_val : initStageMeasure hP pi E_set =
      ENNReal.ofReal (piMassE pi) * initialExcursionLaw hP pi Z := by
    change initStageMeasure hP pi {τ | τ.2.2.1 = false ∧ τ.2.2.2 ∈ Z} = _
    rw [initStageMeasure_false_apply hP hpi hZ_meas]
    have hex_i : ∀ i : I, excursionLawFrom hP i Z =
        ENNReal.ofReal (entranceOrDefaultDist P i (d 0) *
          (∏ k : Fin M, blockEE P (d k.castSucc) (d k.succ)) * piMassI pi) := fun i ↦ by
      rw [excursionLawFrom_def]
      exact chainPathLaw_firstHitI_from_inr hP hpi hH1 (entranceOrDefaultDist_nonneg hP.1 i) M d
    simp_rw [hex_i]
    have hterm : ∀ i : I,
        ENNReal.ofReal (piHatI pi i * ∑ e : E, blockIE P i e) *
          ENNReal.ofReal (entranceOrDefaultDist P i (d 0) *
            (∏ k : Fin M, blockEE P (d k.castSucc) (d k.succ)) * piMassI pi) =
          ENNReal.ofReal ((piHatI pi i * (∑ e : E, blockIE P i e) *
            entranceOrDefaultDist P i (d 0)) *
            ((∏ k : Fin M, blockEE P (d k.castSucc) (d k.succ)) * piMassI pi)) := fun i ↦ by
      rw [← ENNReal.ofReal_mul (mul_nonneg ((piHatI_isPositiveDist hpi.1).1 i).le
        (Finset.sum_nonneg fun e _ ↦ by rw [blockIE_apply]; exact hP.1 _ _))]
      congr 1; ring
    simp_rw [hterm]
    have hnn : ∀ i ∈ (Finset.univ : Finset I),
        0 ≤ (piHatI pi i * (∑ e : E, blockIE P i e) * entranceOrDefaultDist P i (d 0)) *
          ((∏ k : Fin M, blockEE P (d k.castSucc) (d k.succ)) * piMassI pi) := fun i _ ↦
      mul_nonneg (mul_nonneg (mul_nonneg ((piHatI_isPositiveDist hpi.1).1 i).le
        (Finset.sum_nonneg fun e _ ↦ by rw [blockIE_apply]; exact hP.1 _ _))
        (entranceOrDefaultDist_nonneg hP.1 i _))
        (mul_nonneg (Finset.prod_nonneg fun k _ ↦ by rw [blockEE_apply]; exact hP.1 _ _)
          (piMassI_pos hpi.1).le)
    rw [← ENNReal.ofReal_sum_of_nonneg hnn, ← Finset.sum_mul,
      sum_piHatI_blockIE_mul_entrance hP hstat hpi hH2 (d 0)]
    have hposE := piHatE_isPositiveDist hpi.1
    have h0 : (0 : I → ℝ) = fun _ : I ↦ (0 : ℝ) := rfl
    rw [initialExcursionLaw_def, h0,
      chainPathLaw_firstHitI_from_inr hP hpi hH1 (fun e ↦ (hposE.1 e).le) M d,
      ← ENNReal.ofReal_mul (piMassE_pos hpi.1).le]
    congr 1
    have hpi_d0 : piMassE pi * piHatE pi (d 0) = pi (.inr (d 0)) := by
      simp only [piHatE_apply]; exact mul_inv_cancel_left₀ (piMassE_pos hpi.1).ne' _
    rw [← hpi_d0]; ring
  rw [← measure_inter_eq_of_compl_null hgood_null, hset_eq,
    measure_inter_eq_of_compl_null hgood_null,
    palmStageMeasure_eval_of_stageGap_inter hP hstat hpi hH1 n hE
      (fun hr ↦ twoSidedStageLaw_stageGap_neg_one_inter_factored hP hstat hpi hH1 hn hr hE hfact),
    hinit_val]

/-- Conditional excursion law: for `n ≠ -1`, conditional on `2 ≤ S_{n+1} - S_n`,
`(W_{S_n+1}, ..., W_{S_{n+1}-1})` has the law of `(Z_0, ..., Z_{τ-1})` under
`initialExcursionLaw hP pi`. -/
theorem palmStageMeasure_excursion_cond_eq [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsPositiveDist pi)
    (hH1 : SatisfiesH1 P pi) (hH2 : SatisfiesH2 P pi) {n : ℤ} (hn : n ≠ -1)
    (M : ℕ) (d : Fin (M + 1) → E) :
    (palmStageMeasure hP hstat hpi hH1)[
        {ω | twoSidedRenewalTime (n + 1) ω.2 ω.1 - twoSidedRenewalTime n ω.2 ω.1 = (M + 2 : ℤ) ∧
          ∀ r : Fin (M + 1), twoSidedProcess (twoSidedRenewalTime n ω.2 ω.1 + 1 + r.1) ω =
            .inr (d r)} |
        {ω | (2 : ℤ) ≤ twoSidedRenewalTime (n + 1) ω.2 ω.1 - twoSidedRenewalTime n ω.2 ω.1}] =
      initialExcursionLaw hP pi
        (goodExcursionSet I E ∩
          {z | firstHitI z = M + 1 ∧ ∀ r : Fin (M + 1), z r.1 = .inr (d r)}) := by
  let G : Set (ℕ × (ℤ → RenewalStage I E)) :=
    {ω | (2 : ℤ) ≤ twoSidedRenewalTime (n + 1) ω.2 ω.1 - twoSidedRenewalTime n ω.2 ω.1}
  let A : Set (ℕ × (ℤ → RenewalStage I E)) :=
    {ω | twoSidedRenewalTime (n + 1) ω.2 ω.1 - twoSidedRenewalTime n ω.2 ω.1 = (M + 2 : ℤ) ∧
      ∀ r : Fin (M + 1), twoSidedProcess (twoSidedRenewalTime n ω.2 ω.1 + 1 + r.1) ω = .inr (d r)}
  have hG_meas : MeasurableSet G :=
    (MeasurableSet.of_discrete : MeasurableSet (Set.Ici (2 : ℤ))).preimage
    ((measurable_twoSidedRenewalTime (n + 1)).sub (measurable_twoSidedRenewalTime n))
  have hAG : G ∩ A = A := Set.inter_eq_right.mpr fun ω ⟨hgap, _⟩ ↦ by dsimp [G]; omega
  have hG_compl : Gᶜ =
      {ω | twoSidedRenewalTime (n + 1) ω.2 ω.1 - twoSidedRenewalTime n ω.2 ω.1 = 1} := by
    ext ω; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, G, twoSidedRenewalTime_add_one]
    have := one_le_stageGap (ω.2 n); omega
  have hG_val : palmStageMeasure hP hstat hpi hH1 G = ENNReal.ofReal (piMassE pi) := by
    have h1 := palmStageMeasure_renewalGap_eq_geometric hP hstat hpi hH1 hn (m := 1) le_rfl
    have hsum := measure_add_measure_compl hG_meas (μ := palmStageMeasure hP hstat hpi hH1)
    rw [Nat.cast_one] at h1
    rw [measure_univ, hG_compl, h1] at hsum
    simp only [Nat.sub_self, pow_zero, mul_one] at hsum
    have h1r : 1 - piMassI pi = piMassE pi := by
      linarith [piMassI_add_piMassE_eq_one hpi.isProbDist]
    calc
      palmStageMeasure hP hstat hpi hH1 G
        = palmStageMeasure hP hstat hpi hH1 G + ENNReal.ofReal (piMassI pi) -
            ENNReal.ofReal (piMassI pi) :=
          (ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top).symm
      _ = 1 - ENNReal.ofReal (piMassI pi) := by rw [hsum]
      _ = ENNReal.ofReal (1 - piMassI pi) := by
          rw [ENNReal.ofReal_sub 1 (piMassI_pos hpi.1).le, ENNReal.ofReal_one]
      _ = ENNReal.ofReal (piMassE pi) := by rw [h1r]
  rw [ProbabilityTheory.cond_apply hG_meas, hAG, hG_val,
    palmStageMeasure_excursion_eq hP hstat hpi hH1 hH2 hn M d, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (piMassE_pos hpi.1)).ne' ENNReal.ofReal_ne_top,
    one_mul]

/-- Equation for the intrinsic process `(X, S^X)` under `twoSidedChainLaw`. -/
theorem twoSidedChainLaw_excursion_cond_eq [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsPositiveDist pi)
    (hH1 : SatisfiesH1 P pi) (hH2 : SatisfiesH2 P pi) {n : ℤ} (hn : n ≠ -1)
    (M : ℕ) (d : Fin (M + 1) → E) :
    (twoSidedChainLaw hP hstat hpi.isProbDist)[
        {x | twoSidedRenewalTimeX (n + 1) x - twoSidedRenewalTimeX n x = (M + 2 : ℤ) ∧
          ∀ r : Fin (M + 1), x (twoSidedRenewalTimeX n x + 1 + r.1) = .inr (d r)} |
        {x | (2 : ℤ) ≤ twoSidedRenewalTimeX (n + 1) x - twoSidedRenewalTimeX n x}] =
      initialExcursionLaw hP pi
        (goodExcursionSet I E ∩
          {z | firstHitI z = M + 1 ∧ ∀ r : Fin (M + 1), z r.1 = .inr (d r)}) := by
  let Gx : Set (ℤ → I ⊕ E) :=
    {x | (2 : ℤ) ≤ twoSidedRenewalTimeX (n + 1) x - twoSidedRenewalTimeX n x}
  let Ax : Set (ℤ → I ⊕ E) :=
    {x | twoSidedRenewalTimeX (n + 1) x - twoSidedRenewalTimeX n x = (M + 2 : ℤ) ∧
      ∀ r : Fin (M + 1), x (twoSidedRenewalTimeX n x + 1 + r.1) = .inr (d r)}
  let Gw : Set (ℕ × (ℤ → RenewalStage I E)) :=
    {ω | (2 : ℤ) ≤ twoSidedRenewalTime (n + 1) ω.2 ω.1 - twoSidedRenewalTime n ω.2 ω.1}
  let Aw : Set (ℕ × (ℤ → RenewalStage I E)) :=
    {ω | twoSidedRenewalTime (n + 1) ω.2 ω.1 - twoSidedRenewalTime n ω.2 ω.1 = (M + 2 : ℤ) ∧
      ∀ r : Fin (M + 1), twoSidedProcess (twoSidedRenewalTime n ω.2 ω.1 + 1 + r.1) ω = .inr (d r)}
  have hGx_meas : MeasurableSet Gx :=
    (MeasurableSet.of_discrete : MeasurableSet (Set.Ici (2 : ℤ))).preimage
      ((measurable_twoSidedRenewalTimeX (n + 1)).sub (measurable_twoSidedRenewalTimeX n))
  have hGw_meas : MeasurableSet Gw :=
    (MeasurableSet.of_discrete : MeasurableSet (Set.Ici (2 : ℤ))).preimage
      ((measurable_twoSidedRenewalTime (n + 1)).sub (measurable_twoSidedRenewalTime n))
  have hAx_meas : MeasurableSet Ax := by
    have hAx_eq : Ax =
        ((fun x ↦ twoSidedRenewalTimeX (n + 1) x - twoSidedRenewalTimeX n x) ⁻¹'
          {(M + 2 : ℤ)}) ∩
          ⋂ r : Fin (M + 1), {x | x (twoSidedRenewalTimeX n x + (1 + r.1)) = .inr (d r)} := by
      ext x; simp [Ax, add_assoc]
    rw [hAx_eq]
    exact ((measurableSet_singleton (M + 2 : ℤ)).preimage
      ((measurable_twoSidedRenewalTimeX (n + 1)).sub (measurable_twoSidedRenewalTimeX n))).inter
      (MeasurableSet.iInter fun r ↦
        measurableSet_eval_twoSidedRenewalTimeX n (1 + r.1) (.inr (d r)))
  have hGx_inter : Gx ∩ Ax = Ax := Set.inter_eq_right.mpr fun x ⟨hgap, _⟩ ↦ by dsimp [Gx]; omega
  have hGw_inter : Gw ∩ Aw = Aw := Set.inter_eq_right.mpr fun ω ⟨hgap, _⟩ ↦ by dsimp [Gw]; omega
  have hG_eq := twoSidedChainLaw_eq_palmStageMeasure_of_goodPalmSet hP hstat hpi hH1 hH2 hGx_meas
    (B := Gw) fun ω hω ↦ by simp [Gx, Gw, twoSidedRenewalTime_eq_twoSidedRenewalTimeX hω]
  have hA_eq := twoSidedChainLaw_eq_palmStageMeasure_of_goodPalmSet hP hstat hpi hH1 hH2 hAx_meas
    (B := Aw) fun ω hω ↦ by
      simp only [Ax, Aw, Set.mem_ofPred_eq, twoSidedRenewalTime_eq_twoSidedRenewalTimeX hω]
  rw [ProbabilityTheory.cond_apply hGx_meas, hGx_inter, hG_eq, hA_eq,
    ← hGw_inter, ← ProbabilityTheory.cond_apply hGw_meas]
  exact palmStageMeasure_excursion_cond_eq hP hstat hpi hH1 hH2 hn M d

/-- Equation: excursion law in the interval `[S_{-1} + 1, S_0 - 1]` straddling
time `0`: under `palmStageMeasure`, fixing `S_0 - S_{-1} = M + 2` and the `M + 1` states `d`
carries the size-biased factor `(M + 2) π(I) π(E)` times the killed excursion law
`initialExcursionLaw hP pi`. -/
theorem palmStageMeasure_neg_one_excursion_eq [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsPositiveDist pi)
    (hH1 : SatisfiesH1 P pi) (hH2 : SatisfiesH2 P pi) (M : ℕ) (d : Fin (M + 1) → E) :
    palmStageMeasure hP hstat hpi hH1
        {ω | twoSidedRenewalTime 0 ω.2 ω.1 - twoSidedRenewalTime (-1) ω.2 ω.1 = (M + 2 : ℤ) ∧
          ∀ r : Fin (M + 1), twoSidedProcess (twoSidedRenewalTime (-1) ω.2 ω.1 + 1 + r.1) ω =
            .inr (d r)} =
      ENNReal.ofReal ((M + 2 : ℝ) * piMassI pi * piMassE pi) *
        initialExcursionLaw hP pi
          (goodExcursionSet I E ∩
            {z | firstHitI z = M + 1 ∧ ∀ r : Fin (M + 1), z r.1 = .inr (d r)}) := by
  let Z : Set (ℕ → I ⊕ E) := goodExcursionSet I E ∩
    {z | firstHitI z = M + 1 ∧ ∀ r : Fin (M + 1), z r.1 = .inr (d r)}
  have hZ_meas : MeasurableSet Z := by
    have hZ_eq : Z = goodExcursionSet I E ∩ ((firstHitI ⁻¹' {M + 1}) ∩
        ⋂ r : Fin (M + 1), (fun z : ℕ → I ⊕ E ↦ z r.1) ⁻¹' {(.inr (d r) : I ⊕ E)}) := by
      ext z; simp [Z]
    rw [hZ_eq]
    exact measurableSet_goodExcursionSet.inter
      (((measurableSet_singleton (M + 1)).preimage measurable_firstHitI).inter
        (MeasurableSet.iInter fun r ↦
          (measurableSet_singleton (.inr (d r) : I ⊕ E)).preimage (measurable_pi_apply r.1)))
  let E_set : Set (RenewalStage I E) := {σ | σ.2.2.1 = false ∧ σ.2.2.2 ∈ Z}
  have hE : MeasurableSet E_set :=
    ((measurableSet_singleton false).preimage
      (measurable_fst.comp (measurable_snd.comp measurable_snd))).inter
      (hZ_meas.preimage (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have hgood_null := palmStageMeasure_good_compl hP hstat hpi hH1
  have hset_eq : goodPalmSet I E ∩ {ω : ℕ × (ℤ → RenewalStage I E) |
        twoSidedRenewalTime 0 ω.2 ω.1 - twoSidedRenewalTime (-1) ω.2 ω.1 = (M + 2 : ℤ) ∧
        ∀ r : Fin (M + 1), twoSidedProcess (twoSidedRenewalTime (-1) ω.2 ω.1 + 1 + r.1) ω =
          .inr (d r)} =
      goodPalmSet I E ∩ {ω | ω.2 (-1) ∈ E_set} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, E_set, Z]
    constructor
    · rintro ⟨hω, hgap, hdr⟩
      have hgap' : stageGap (ω.2 (-1)) = M + 2 := by
        rw [twoSidedRenewalTime_zero, twoSidedRenewalTime_neg_one] at hgap; omega
      have hgf : (ω.2 (-1)).2.2.1 = false := by
        cases h : (ω.2 (-1)).2.2.1 with | false => rfl | true => simp [stageGap_def, h] at hgap'
      have hhit : firstHitI (ω.2 (-1)).2.2.2 = M + 1 := by
        simp [stageGap_def, hgf] at hgap'; omega
      refine ⟨hω, hgf, hω.2.2.1 (-1), hhit, fun r ↦ ?_⟩
      have hbt := twoSidedProcess_between_renewalTime (n := -1) (ω := ω)
        (t := twoSidedRenewalTime (-1) ω.2 ω.1 + 1 + r.1) (by omega)
        (by rw [show (-1 : ℤ) + 1 = 0 by omega, twoSidedRenewalTime_zero,
          twoSidedRenewalTime_neg_one, hgap']; omega)
      rw [show (twoSidedRenewalTime (-1) ω.2 ω.1 + 1 + ↑r -
        twoSidedRenewalTime (-1) ω.2 ω.1 - 1).toNat = r.1 by omega] at hbt
      rw [← hbt, hdr r]
    · rintro ⟨hω, hgf, _, hhit, hdr⟩
      have hgap : stageGap (ω.2 (-1)) = M + 2 := by simp [stageGap_def, hgf, hhit]
      refine ⟨hω, (by
        rw [twoSidedRenewalTime_zero, twoSidedRenewalTime_neg_one, hgap]; push_cast; ring),
        fun r ↦ ?_⟩
      have hbt := twoSidedProcess_between_renewalTime (n := -1) (ω := ω)
        (t := twoSidedRenewalTime (-1) ω.2 ω.1 + 1 + r.1) (by omega)
        (by rw [show (-1 : ℤ) + 1 = 0 by omega, twoSidedRenewalTime_zero,
          twoSidedRenewalTime_neg_one, hgap]; omega)
      rw [show (twoSidedRenewalTime (-1) ω.2 ω.1 + 1 + ↑r -
        twoSidedRenewalTime (-1) ω.2 ω.1 - 1).toNat = r.1 by omega] at hbt
      rw [hbt, hdr r]
  have hmeas_b : MeasurableSet {ω : ℕ × (ℤ → RenewalStage I E) | ω.2 (-1) ∈ E_set} :=
    hE.preimage ((measurable_pi_apply (-1)).comp measurable_snd)
  rw [← measure_inter_eq_of_compl_null hgood_null, hset_eq,
    measure_inter_eq_of_compl_null hgood_null,
    palmStageMeasure_apply hP hstat hpi hH1 hmeas_b]
  have hfib : ∀ k : ℕ, twoSidedStageLaw hP hstat hpi hH1
      (Prod.mk k ⁻¹' {ω : ℕ × (ℤ → RenewalStage I E) | ω.2 (-1) ∈ E_set} ∩
        {τ | 1 ≤ k ∧ k ≤ stageGap (τ (-1))}) =
      if k ∈ Finset.Icc 1 (M + 2) then initStageMeasure hP pi E_set else 0 := by
    intro k
    have hgap_of : ∀ σ ∈ E_set, stageGap σ = M + 2 := fun σ ⟨hgf, _, hhit, _⟩ ↦ by
      simp [stageGap_def, hgf, hhit]
    by_cases hk : k ∈ Finset.Icc 1 (M + 2)
    · rw [Finset.mem_Icc] at hk
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Icc.mpr hk) h]
      have heq : (Prod.mk k ⁻¹' {ω : ℕ × (ℤ → RenewalStage I E) | ω.2 (-1) ∈ E_set} ∩
          {τ | 1 ≤ k ∧ k ≤ stageGap (τ (-1))}) = {τ | τ (-1) ∈ E_set} := by
        ext τ; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
        exact ⟨fun ⟨h1, _⟩ ↦ h1, fun h1 ↦ ⟨h1, hk.1, (hgap_of _ h1) ▸ hk.2⟩⟩
      have hpre : ((fun τ : ℤ → RenewalStage I E ↦ τ (-1)) ⁻¹' E_set) = {τ | τ (-1) ∈ E_set} := rfl
      rw [heq, ← hpre, ← Measure.map_apply (measurable_pi_apply (-1)) hE,
        twoSidedStageLaw_eval_eq hP hstat hpi hH1 (-1)]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
      have hemp : (Prod.mk k ⁻¹' {ω : ℕ × (ℤ → RenewalStage I E) | ω.2 (-1) ∈ E_set} ∩
          {τ | 1 ≤ k ∧ k ≤ stageGap (τ (-1))}) = ∅ := by
        ext τ; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro h1 hk1 hk2; exact hk (Finset.mem_Icc.mpr ⟨hk1, (hgap_of _ h1) ▸ hk2⟩)
      rw [hemp, measure_empty]
  simp_rw [hfib]
  rw [ENNReal.tsum_mul_left,
    tsum_eq_sum (s := Finset.Icc 1 (M + 2)) (fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hk),
    Finset.sum_congr rfl (fun k hk ↦ ite_eq_left_iff.mpr fun h ↦ absurd hk h),
    Finset.sum_const, Nat.card_Icc,
    Nat.add_sub_cancel, nsmul_eq_mul]
  have hinit_val : initStageMeasure hP pi E_set =
      ENNReal.ofReal (piMassE pi) * initialExcursionLaw hP pi Z := by
    change initStageMeasure hP pi {τ | τ.2.2.1 = false ∧ τ.2.2.2 ∈ Z} = _
    rw [initStageMeasure_false_apply hP hpi hZ_meas]
    have hex_i : ∀ i : I, excursionLawFrom hP i Z =
        ENNReal.ofReal (entranceOrDefaultDist P i (d 0) *
          (∏ k : Fin M, blockEE P (d k.castSucc) (d k.succ)) * piMassI pi) := fun i ↦ by
      rw [excursionLawFrom_def]
      exact chainPathLaw_firstHitI_from_inr hP hpi hH1 (entranceOrDefaultDist_nonneg hP.1 i) M d
    simp_rw [hex_i]
    have hterm : ∀ i : I,
        ENNReal.ofReal (piHatI pi i * ∑ e : E, blockIE P i e) *
          ENNReal.ofReal (entranceOrDefaultDist P i (d 0) *
            (∏ k : Fin M, blockEE P (d k.castSucc) (d k.succ)) * piMassI pi) =
          ENNReal.ofReal ((piHatI pi i * (∑ e : E, blockIE P i e) *
            entranceOrDefaultDist P i (d 0)) *
            ((∏ k : Fin M, blockEE P (d k.castSucc) (d k.succ)) * piMassI pi)) := fun i ↦ by
      rw [← ENNReal.ofReal_mul (mul_nonneg ((piHatI_isPositiveDist hpi.1).1 i).le
        (Finset.sum_nonneg fun e _ ↦ by rw [blockIE_apply]; exact hP.1 _ _))]
      congr 1; ring
    simp_rw [hterm]
    have hnn : ∀ i ∈ (Finset.univ : Finset I),
        0 ≤ (piHatI pi i * (∑ e : E, blockIE P i e) * entranceOrDefaultDist P i (d 0)) *
          ((∏ k : Fin M, blockEE P (d k.castSucc) (d k.succ)) * piMassI pi) := fun i _ ↦
      mul_nonneg (mul_nonneg (mul_nonneg ((piHatI_isPositiveDist hpi.1).1 i).le
        (Finset.sum_nonneg fun e _ ↦ by rw [blockIE_apply]; exact hP.1 _ _))
        (entranceOrDefaultDist_nonneg hP.1 i _))
        (mul_nonneg (Finset.prod_nonneg fun k _ ↦ by rw [blockEE_apply]; exact hP.1 _ _)
          (piMassI_pos hpi.1).le)
    rw [← ENNReal.ofReal_sum_of_nonneg hnn, ← Finset.sum_mul,
      sum_piHatI_blockIE_mul_entrance hP hstat hpi hH2 (d 0)]
    have hposE := piHatE_isPositiveDist hpi.1
    have h0 : (0 : I → ℝ) = fun _ : I ↦ (0 : ℝ) := rfl
    rw [initialExcursionLaw_def, h0,
      chainPathLaw_firstHitI_from_inr hP hpi hH1 (fun e ↦ (hposE.1 e).le) M d,
      ← ENNReal.ofReal_mul (piMassE_pos hpi.1).le]
    congr 1
    have hpi_d0 : piMassE pi * piHatE pi (d 0) = pi (.inr (d 0)) := by
      simp only [piHatE_apply]; exact mul_inv_cancel_left₀ (piMassE_pos hpi.1).ne' _
    rw [← hpi_d0]; ring
  rw [hinit_val]
  calc
    ENNReal.ofReal (piMassI pi) * (((M + 2 : ℕ) : ℝ≥0∞) *
        (ENNReal.ofReal (piMassE pi) * initialExcursionLaw hP pi Z))
      = (ENNReal.ofReal (M + 2 : ℝ) * ENNReal.ofReal (piMassI pi) *
          ENNReal.ofReal (piMassE pi)) * initialExcursionLaw hP pi Z := by
          rw [← ENNReal.ofReal_natCast (M + 2), Nat.cast_add, Nat.cast_ofNat]; ring
    _ = ENNReal.ofReal ((M + 2 : ℝ) * piMassI pi * piMassE pi) * initialExcursionLaw hP pi Z := by
          rw [← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (piMassI_pos hpi.1).le)]

/-- Equation for `(X, S^X)` under `twoSidedChainLaw`. -/
theorem twoSidedChainLaw_neg_one_excursion_eq [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsPositiveDist pi)
    (hH1 : SatisfiesH1 P pi) (hH2 : SatisfiesH2 P pi) (M : ℕ) (d : Fin (M + 1) → E) :
    twoSidedChainLaw hP hstat hpi.isProbDist
        {x | twoSidedRenewalTimeX 0 x - twoSidedRenewalTimeX (-1) x = (M + 2 : ℤ) ∧
          ∀ r : Fin (M + 1), x (twoSidedRenewalTimeX (-1) x + 1 + r.1) = .inr (d r)} =
      ENNReal.ofReal ((M + 2 : ℝ) * piMassI pi * piMassE pi) *
        initialExcursionLaw hP pi
          (goodExcursionSet I E ∩
            {z | firstHitI z = M + 1 ∧ ∀ r : Fin (M + 1), z r.1 = .inr (d r)}) := by
  have hA : MeasurableSet {x : ℤ → I ⊕ E |
      twoSidedRenewalTimeX 0 x - twoSidedRenewalTimeX (-1) x = (M + 2 : ℤ) ∧
      ∀ r : Fin (M + 1), x (twoSidedRenewalTimeX (-1) x + 1 + r.1) = .inr (d r)} := by
    have hA_eq : {x : ℤ → I ⊕ E |
          twoSidedRenewalTimeX 0 x - twoSidedRenewalTimeX (-1) x = (M + 2 : ℤ) ∧
          ∀ r : Fin (M + 1), x (twoSidedRenewalTimeX (-1) x + 1 + r.1) = .inr (d r)} =
        ((fun x ↦ twoSidedRenewalTimeX 0 x - twoSidedRenewalTimeX (-1) x) ⁻¹' {(M + 2 : ℤ)}) ∩
          ⋂ r : Fin (M + 1), {x | x (twoSidedRenewalTimeX (-1) x + (1 + r.1)) = .inr (d r)} := by
      ext x; simp [add_assoc]
    rw [hA_eq]
    exact ((measurableSet_singleton (M + 2 : ℤ)).preimage
      ((measurable_twoSidedRenewalTimeX 0).sub (measurable_twoSidedRenewalTimeX (-1)))).inter
      (MeasurableSet.iInter fun r ↦
        measurableSet_eval_twoSidedRenewalTimeX (-1) (1 + r.1) (.inr (d r)))
  rw [twoSidedChainLaw_eq_palmStageMeasure_of_goodPalmSet hP hstat hpi hH1 hH2 hA
      (B := {ω | twoSidedRenewalTime 0 ω.2 ω.1 - twoSidedRenewalTime (-1) ω.2 ω.1 = (M + 2 : ℤ) ∧
        ∀ r : Fin (M + 1), twoSidedProcess (twoSidedRenewalTime (-1) ω.2 ω.1 + 1 + r.1) ω =
          .inr (d r)})
      fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq, twoSidedRenewalTime_eq_twoSidedRenewalTimeX hω 0,
          twoSidedRenewalTime_eq_twoSidedRenewalTimeX hω (-1)],
    palmStageMeasure_neg_one_excursion_eq hP hstat hpi hH1 hH2 M d]


end TwoSidedExcursions

end Papers.arxiv_2402_14019
