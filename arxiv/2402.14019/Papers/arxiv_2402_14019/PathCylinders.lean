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

public import Papers.arxiv_2402_14019.Reconstruction

/-!
# Path Cylinder and Hitting-Time Laws for Labyrinth Excursions

Cylinder probability identities, almost-sure return to the visible set $I$, and exact hitting-time
distributions for excursions started in the labyrinth $\mathcal{E}$, supporting the proof of
Theorem 4.1 of Pierre Collet and Servet Martínez, *"Maxentropy completion and
properties of some partially defined Stationary Markov chains"* (`arXiv:2402.14019`).

## Main declarations

* `Papers.arxiv_2402_14019.chainPathLaw_prefix_singleton`: exact finite-prefix cylinder
  probability formula for `chainPathLaw hP mu`.
* `Papers.arxiv_2402_14019.chainPathLaw_ae_hitsI`: almost-sure return to the visible set $I$ for
  excursions started in $\mathcal{E}$.
* `Papers.arxiv_2402_14019.chainPathLaw_inr_tail_eq`,
  `Papers.arxiv_2402_14019.chainPathLaw_firstHitI_one`,
  `Papers.arxiv_2402_14019.chainPathLaw_firstHitI_succ_succ`: exact labyrinth path and first-hit
  cylinder weights used in the renewal-excursion splicing theorem.

## Source correspondence

* Section 4.2, proof of Theorem 4.1 (`\label{thmreg}`, lines 1503–1632).
-/

public section

namespace Papers.arxiv_2402_14019

open MeasureTheory ProbabilityTheory
open scoped ENNReal

section PathCylinderLemmas

variable {I E : Type*}

/-- Exact finite-prefix cylinder probability formula for `chainPathLaw hP mu`. -/
theorem chainPathLaw_prefix_singleton [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace (I ⊕ E)]
    [MeasurableSingletonClass (I ⊕ E)] {P : Matrix (I ⊕ E) (I ⊕ E) ℝ}
    (hP : IsStochasticMatrix P) {mu : I ⊕ E → ℝ} (hmu : ∀ a, 0 ≤ mu a)
    (n : ℕ) (w : Fin (n + 1) → I ⊕ E) :
    chainPathLaw hP mu {z : ℕ → I ⊕ E | ∀ k : Fin (n + 1), z k.1 = w k} =
      ENNReal.ofReal (mu (w 0) * ∏ k : Fin n, P (w k.castSucc) (w k.succ)) := by
  have hmeas : Measurable fun (z : ℕ → I ⊕ E) (k : Fin (n + 1)) ↦ z k.1 := by fun_prop
  have hpre : ((fun (z : ℕ → I ⊕ E) (k : Fin (n + 1)) ↦ z k.1) ⁻¹' {w}) =
      {z : ℕ → I ⊕ E | ∀ k : Fin (n + 1), z k.1 = w k} := by
    ext z; simp [funext_iff]
  rw [← hpre, ← Measure.map_apply hmeas (measurableSet_singleton w), chainPathLaw_def,
    TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton]
  have hinit : initialMeasure mu {w 0} = ENNReal.ofReal (mu (w 0)) := by
    rw [initialMeasure_def, Measure.sum_apply _ (measurableSet_singleton (w 0)), tsum_fintype,
      Finset.sum_eq_single (w 0)]
    · simp [Measure.dirac_apply' _ (measurableSet_singleton (w 0))]
    · intro b _ hba
      simp [Measure.dirac_apply' _ (measurableSet_singleton (w 0)), Ne.symm hba]
    · intro ha
      exact absurd (Finset.mem_univ (w 0)) ha
  rw [hinit]
  simp only [Matrix.rowStochastic.toKernel_apply_singleton]
  have hcoe : ∀ k : Fin n,
      ((hP.toRowStochastic).val (w k.castSucc) (w k.succ) : ℝ≥0∞) =
        ENNReal.ofReal (P (w k.castSucc) (w k.succ)) := fun _ ↦ by
    rw [← ENNReal.ofReal_coe_nnreal, IsStochasticMatrix.coe_toRowStochastic_apply]
  simp_rw [hcoe]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun k _ ↦ hP.1 _ _), ← ENNReal.ofReal_mul (hmu (w 0))]

private def finSnocEquivE (α : Type*) (n : ℕ) :
    ((Fin (n + 1) → α) × α) ≃ (Fin (n + 2) → α) where
  toFun p := Fin.snoc (α := fun _ ↦ α) p.1 p.2
  invFun w := (Fin.init w, w (Fin.last (n + 1)))
  left_inv p := by
    ext k
    · simp [Fin.init]
    · simp
  right_inv w := by
    ext k
    refine Fin.lastCases ?_ ?_ k
    · simp
    · intro j
      simp [Fin.init]

/-- Total weight of all `B`-step paths inside the labyrinth `E` started from `muE`. -/
theorem sum_blockEE_path [Fintype I] [Fintype E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} {pi : I ⊕ E → ℝ}
    (hP : IsStochasticMatrix P)
    (hpi : IsProbDist pi) (hH1 : SatisfiesH1 P pi)
    (B : ℕ) (muE : E → ℝ) :
    (∑ d : Fin (B + 1) → E,
      muE (d 0) * ∏ k : Fin B, blockEE P (d k.castSucc) (d k.succ)) =
    (∑ d₀ : E, muE d₀) * (piMassE pi) ^ B := by
  induction B with
  | zero =>
    simp only [Fin.prod_univ_zero, mul_one, pow_zero]
    exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) E) _ _ fun d ↦ by
      simp [Equiv.funUnique]
  | succ B ih =>
    rw [← Equiv.sum_comp (finSnocEquivE E B), Fintype.sum_prod_type]
    have hterm : ∀ d : Fin (B + 1) → E,
        (∑ e : E,
          muE ((finSnocEquivE E B (d, e)) 0) *
            ∏ k : Fin (B + 1), blockEE P ((finSnocEquivE E B (d, e)) k.castSucc)
              ((finSnocEquivE E B (d, e)) k.succ)) =
          (muE (d 0) * ∏ k : Fin B, blockEE P (d k.castSucc) (d k.succ)) * piMassE pi := by
      intro d
      have hprod : ∀ e : E,
          muE ((finSnocEquivE E B (d, e)) 0) *
            ∏ k : Fin (B + 1), blockEE P ((finSnocEquivE E B (d, e)) k.castSucc)
              ((finSnocEquivE E B (d, e)) k.succ) =
            (muE (d 0) * ∏ k : Fin B, blockEE P (d k.castSucc) (d k.succ)) *
              blockEE P (d (Fin.last B)) e := by
        intro e
        have hd0 : (finSnocEquivE E B (d, e)) 0 = d 0 := by simp [finSnocEquivE]
        rw [hd0, Fin.prod_univ_castSucc]
        have hlast : blockEE P ((finSnocEquivE E B (d, e)) (Fin.last B).castSucc)
            ((finSnocEquivE E B (d, e)) (Fin.last B).succ) = blockEE P (d (Fin.last B)) e := by
          simp [finSnocEquivE]
        have hinit : ∀ k : Fin B,
            blockEE P ((finSnocEquivE E B (d, e)) k.castSucc.castSucc)
              ((finSnocEquivE E B (d, e)) k.castSucc.succ) =
              blockEE P (d k.castSucc) (d k.succ) := by
          intro k
          have h1 : (finSnocEquivE E B (d, e)) k.castSucc.castSucc = d k.castSucc := by
            simp [finSnocEquivE]
          have h2 : (finSnocEquivE E B (d, e)) k.castSucc.succ = d k.succ := by
            simp [finSnocEquivE, ← Fin.castSucc_succ]
          rw [h1, h2]
        simp_rw [hinit, hlast]
        ring
      simp_rw [hprod, ← Finset.mul_sum, blockEE_rowSum_eq hP hpi hH1]
    simp_rw [hterm, ← Finset.sum_mul, ih, pow_succ]
    ring

/-- Almost-sure return to the visible set `I` for trajectories initialized in `E`. -/
theorem chainPathLaw_ae_hitsI [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace (I ⊕ E)]
    [MeasurableSingletonClass (I ⊕ E)] [Nonempty I]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hpi : IsPositiveDist pi)
    (hH1 : SatisfiesH1 P pi) {muE : E → ℝ} (hmu0 : ∀ d, 0 ≤ muE d)
    (hmu1 : ∑ d : E, muE d = 1) :
    chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) muE)
      {z : ℕ → I ⊕ E | ¬ ∃ k : ℕ, 1 ≤ k ∧ (z k).isLeft} = 0 := by
  have hmu_nonneg : ∀ a : I ⊕ E, 0 ≤ Sum.elim (fun _ : I ↦ (0 : ℝ)) muE a := fun a ↦ by
    cases a with
    | inl _ => exact le_rfl
    | inr d => exact hmu0 d
  have hsub : {z : ℕ → I ⊕ E | ¬ ∃ k : ℕ, 1 ≤ k ∧ (z k).isLeft} ⊆
      (⋃ i : I, {z : ℕ → I ⊕ E | z 0 = .inl i}) ∪
        (⋂ B : ℕ, {z : ℕ → I ⊕ E | ∀ k : Fin (B + 1), (z k.1).isRight}) := by
    intro z hz
    simp only [Set.mem_ofPred_eq, not_exists, not_and] at hz
    cases hz0 : z 0 with
    | inl i =>
      exact Or.inl (Set.mem_iUnion.mpr ⟨i, hz0⟩)
    | inr d₀ =>
      refine Or.inr (Set.mem_iInter.mpr fun B k ↦ ?_)
      rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
      · have hzk : z k.1 = z 0 := by congr 1
        rw [hzk, hz0]; simp
      · have hnot := hz k.1 hkpos
        cases hzk : z k.1 with
        | inl i => simp [hzk] at hnot
        | inr d => simp
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · refine measure_iUnion_null fun i ↦ ?_
    have h0 := chainPathLaw_prefix_singleton hP hmu_nonneg 0 (fun _ ↦ .inl i)
    simpa using h0
  · have hB : ∀ B : ℕ,
        chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) muE)
            {z : ℕ → I ⊕ E | ∀ k : Fin (B + 1), (z k.1).isRight} =
          ENNReal.ofReal ((piMassE pi) ^ B) := by
      intro B
      have hunion : {z : ℕ → I ⊕ E | ∀ k : Fin (B + 1), (z k.1).isRight} =
          ⋃ d : Fin (B + 1) → E, {z : ℕ → I ⊕ E | ∀ k : Fin (B + 1), z k.1 = .inr (d k)} := by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
        constructor
        · intro hr
          refine ⟨fun k ↦ (z k.1).getRight (hr k), fun k ↦ ?_⟩
          cases hzk : z k.1 with
          | inl i => have := hr k; simp [hzk] at this
          | inr d => exact congrArg Sum.inr (by simp [hzk])
        · rintro ⟨d, hd⟩ k
          rw [hd k]; simp
      have hdisj : Pairwise (Function.onFun Disjoint
          fun d : Fin (B + 1) → E ↦ {z : ℕ → I ⊕ E | ∀ k : Fin (B + 1), z k.1 = .inr (d k)}) := by
        intro d₁ d₂ hne
        rw [Function.onFun, Set.disjoint_left]
        intro z hz₁ hz₂
        apply hne; funext k
        have h1 := hz₁ k; rw [hz₂ k] at h1
        exact Sum.inr.inj h1.symm
      have hmeas : ∀ d : Fin (B + 1) → E,
          MeasurableSet {z : ℕ → I ⊕ E | ∀ k : Fin (B + 1), z k.1 = .inr (d k)} := by
        intro d
        have hpre : ((fun (z : ℕ → I ⊕ E) (k : Fin (B + 1)) ↦ z k.1) ⁻¹'
            {fun k ↦ Sum.inr (d k)}) =
            {z : ℕ → I ⊕ E | ∀ k : Fin (B + 1), z k.1 = .inr (d k)} := by
          ext z; simp [funext_iff]
        rw [← hpre]
        exact (measurableSet_singleton _).preimage (by fun_prop)
      rw [hunion, measure_iUnion hdisj hmeas, tsum_fintype]
      have hterm : ∀ d : Fin (B + 1) → E,
          chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) muE)
              {z | ∀ k : Fin (B + 1), z k.1 = .inr (d k)} =
            ENNReal.ofReal (muE (d 0) * ∏ k : Fin B, blockEE P (d k.castSucc) (d k.succ)) := by
        intro d
        rw [chainPathLaw_prefix_singleton hP hmu_nonneg B (fun k ↦ .inr (d k))]
        rfl
      simp_rw [hterm]
      have hnn : ∀ d ∈ (Finset.univ : Finset (Fin (B + 1) → E)),
          0 ≤ muE (d 0) * ∏ k : Fin B, blockEE P (d k.castSucc) (d k.succ) := fun d _ ↦
        mul_nonneg (hmu0 _) (Finset.prod_nonneg fun k _ ↦ hP.1 _ _)
      rw [← ENNReal.ofReal_sum_of_nonneg hnn,
        sum_blockEE_path hP hpi.isProbDist hH1 B muE, hmu1, one_mul]
    have hE0 : 0 ≤ piMassE pi := Finset.sum_nonneg fun d _ ↦ (hpi.1 _).le
    have hElt : piMassE pi < 1 := by
      have hsum := piMassI_add_piMassE pi
      have hIpos := piMassI_pos hpi.1
      linarith [hpi.2]
    have htend : Filter.Tendsto (fun B : ℕ ↦ ENNReal.ofReal ((piMassE pi) ^ B))
        Filter.atTop (nhds 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one hE0 hElt)
    have hle : chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) muE)
        (⋂ B : ℕ, {z : ℕ → I ⊕ E | ∀ k : Fin (B + 1), (z k.1).isRight}) ≤ 0 := by
      refine le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun B ↦ ?_
      rw [← hB B]
      exact measure_mono (Set.iInter_subset _ B)
    exact le_antisymm hle bot_le

/-- Shifted labyrinth cylinder probability for `z 1 = d 0, ..., z (M + 1) = d M` when `z` starts
from `muE` on `E` and eventually hits `I`. -/
theorem chainPathLaw_inr_tail_eq [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace (I ⊕ E)]
    [MeasurableSingletonClass (I ⊕ E)] [Nonempty I]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hpi : IsPositiveDist pi)
    (hH1 : SatisfiesH1 P pi) {muE : E → ℝ} (hmu0 : ∀ d, 0 ≤ muE d)
    (hmu1 : ∑ d : E, muE d = 1) (M : ℕ) (d : Fin (M + 1) → E) :
    chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) muE)
      {z : ℕ → I ⊕ E | (∀ r : Fin (M + 1), z (r.1 + 1) = .inr (d r)) ∧
        ∃ k : ℕ, 1 ≤ k ∧ (z k).isLeft} =
      ENNReal.ofReal ((∑ d₀ : E, muE d₀ * blockEE P d₀ (d 0)) *
        ∏ r : Fin M, blockEE P (d r.castSucc) (d r.succ)) := by
  have hnull := chainPathLaw_ae_hitsI hP hpi hH1 hmu0 hmu1
  have hcongr : chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) muE)
      {z : ℕ → I ⊕ E | (∀ r : Fin (M + 1), z (r.1 + 1) = .inr (d r)) ∧
        ∃ k : ℕ, 1 ≤ k ∧ (z k).isLeft} =
      chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) muE)
        {z : ℕ → I ⊕ E | ∀ r : Fin (M + 1), z (r.1 + 1) = .inr (d r)} := by
    refine le_antisymm (measure_mono fun _ hz ↦ hz.1) ?_
    have hsub : {z : ℕ → I ⊕ E | ∀ r : Fin (M + 1), z (r.1 + 1) = .inr (d r)} ⊆
        {z | (∀ r : Fin (M + 1), z (r.1 + 1) = .inr (d r)) ∧ ∃ k : ℕ, 1 ≤ k ∧ (z k).isLeft} ∪
          {z | ¬ ∃ k : ℕ, 1 ≤ k ∧ (z k).isLeft} := by
      intro z hz
      by_cases hex : ∃ k : ℕ, 1 ≤ k ∧ (z k).isLeft
      · exact Or.inl ⟨hz, hex⟩
      · exact Or.inr hex
    calc
      chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) muE)
          {z | ∀ r : Fin (M + 1), z (r.1 + 1) = .inr (d r)}
        ≤ chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) muE)
            ({z | (∀ r : Fin (M + 1), z (r.1 + 1) = .inr (d r)) ∧ ∃ k : ℕ, 1 ≤ k ∧ (z k).isLeft} ∪
              {z | ¬ ∃ k : ℕ, 1 ≤ k ∧ (z k).isLeft}) := measure_mono hsub
      _ ≤ chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) muE)
            {z | (∀ r : Fin (M + 1), z (r.1 + 1) = .inr (d r)) ∧ ∃ k : ℕ, 1 ≤ k ∧ (z k).isLeft} +
            chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) muE)
              {z | ¬ ∃ k : ℕ, 1 ≤ k ∧ (z k).isLeft} :=
          measure_union_le _ _
      _ = chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) muE)
            {z | (∀ r : Fin (M + 1), z (r.1 + 1) = .inr (d r)) ∧
              ∃ k : ℕ, 1 ≤ k ∧ (z k).isLeft} := by
          rw [hnull, add_zero]
  rw [hcongr]
  have hunion : {z : ℕ → I ⊕ E | ∀ r : Fin (M + 1), z (r.1 + 1) = .inr (d r)} =
      ⋃ a : I ⊕ E, {z : ℕ → I ⊕ E | ∀ k : Fin (M + 2),
        z k.1 = Fin.cases a (fun r ↦ .inr (d r)) k} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hz
      refine ⟨z 0, fun k ↦ ?_⟩
      refine Fin.cases rfl (fun r ↦ hz r) k
    · rintro ⟨a, ha⟩ r
      exact ha r.succ
  have hdisj : Pairwise (Function.onFun Disjoint fun a : I ⊕ E ↦
      {z : ℕ → I ⊕ E | ∀ k : Fin (M + 2), z k.1 = Fin.cases a (fun r ↦ .inr (d r)) k}) := by
    intro a₁ a₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro z hz₁ hz₂
    apply hne
    have h1 := hz₁ 0; rw [hz₂ 0] at h1
    exact h1.symm
  have hmeas : ∀ a : I ⊕ E, MeasurableSet
      {z : ℕ → I ⊕ E | ∀ k : Fin (M + 2), z k.1 = Fin.cases a (fun r ↦ .inr (d r)) k} := by
    intro a
    have hpre : ((fun (z : ℕ → I ⊕ E) (k : Fin (M + 2)) ↦ z k.1) ⁻¹'
        {Fin.cases a (fun r ↦ .inr (d r))}) =
        {z : ℕ → I ⊕ E | ∀ k : Fin (M + 2), z k.1 = Fin.cases a (fun r ↦ .inr (d r)) k} := by
      ext z; simp [funext_iff]
    rw [← hpre]
    exact (measurableSet_singleton _).preimage (by fun_prop)
  rw [hunion, measure_iUnion hdisj hmeas, tsum_fintype, Fintype.sum_sum_type]
  have hinl : ∀ i : I,
      chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) muE)
        {z | ∀ k : Fin (M + 2), z k.1 = Fin.cases (.inl i) (fun r ↦ .inr (d r)) k} = 0 := by
    intro i
    rw [chainPathLaw_prefix_singleton hP
      (fun a ↦ Sum.casesOn a (fun _ ↦ (le_rfl : (0 : ℝ) ≤ 0)) hmu0)]
    simp
  simp_rw [hinl, Finset.sum_const_zero, zero_add]
  have hinr : ∀ d₀ : E,
      chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) muE)
        {z | ∀ k : Fin (M + 2), z k.1 = Fin.cases (.inr d₀) (fun r ↦ .inr (d r)) k} =
        ENNReal.ofReal (muE d₀ * blockEE P d₀ (d 0) *
          ∏ r : Fin M, blockEE P (d r.castSucc) (d r.succ)) := by
    intro d₀
    rw [chainPathLaw_prefix_singleton hP
      (fun a ↦ Sum.casesOn a (fun _ ↦ (le_rfl : (0 : ℝ) ≤ 0)) hmu0)]
    congr 1
    have hp0 : Fin.cases (Sum.inr d₀ : I ⊕ E) (fun r : Fin (M + 1) ↦ Sum.inr (d r)) 0 =
        Sum.inr d₀ := rfl
    rw [hp0, Sum.elim_inr, Fin.prod_univ_succ]
    simp only [Fin.castSucc_zero, hp0]
    have hmid : ∀ r : Fin M,
        P (Fin.cases (Sum.inr d₀ : I ⊕ E) (fun q ↦ Sum.inr (d q)) r.succ.castSucc)
          (Fin.cases (Sum.inr d₀ : I ⊕ E) (fun q ↦ Sum.inr (d q)) r.succ.succ) =
          blockEE P (d r.castSucc) (d r.succ) := fun _ ↦ rfl
    simp_rw [hmid]
    rw [← mul_assoc]
    rfl
  simp_rw [hinr]
  have hnn : ∀ d₀ ∈ (Finset.univ : Finset E),
      0 ≤ muE d₀ * blockEE P d₀ (d 0) * ∏ r : Fin M, blockEE P (d r.castSucc) (d r.succ) :=
    fun d₀ _ ↦ mul_nonneg (mul_nonneg (hmu0 d₀) (hP.1 _ _))
      (Finset.prod_nonneg fun r _ ↦ hP.1 _ _)
  rw [← ENNReal.ofReal_sum_of_nonneg hnn, ← Finset.sum_mul]

/-- Probability that an excursion started in `E` hits `I` at step `1` (`S_0 = 0`). -/
theorem chainPathLaw_firstHitI_one [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace (I ⊕ E)]
    [MeasurableSingletonClass (I ⊕ E)] [Nonempty I]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hpi : IsPositiveDist pi)
    (hH1 : SatisfiesH1 P pi) {muE : E → ℝ} (hmu0 : ∀ d, 0 ≤ muE d)
    (hmu1 : ∑ d : E, muE d = 1) :
    chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) muE) {z : ℕ → I ⊕ E | firstHitI z = 1} =
      ENNReal.ofReal (piMassI pi) := by
  have heq : {z : ℕ → I ⊕ E | firstHitI z = 1} =
      {z : ℕ → I ⊕ E | (z 1).isLeft} ∪ {z : ℕ → I ⊕ E | ¬ ∃ k : ℕ, 1 ≤ k ∧ (z k).isLeft} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · intro h1
      by_cases hex : ∃ k : ℕ, 1 ≤ k ∧ (z k).isLeft
      · left
        cases hz1 : z 1 with
        | inl i => simp
        | inr d =>
          exfalso
          have hlt := lt_firstHitI_of_isRight_of_exists (B := 1) hex fun j hj1 hjb ↦ by
            have hj : j = 1 := by omega
            simp [hj, hz1]
          omega
      · exact Or.inr hex
    · rintro (hl1 | hno)
      · exact firstHitI_eq_of_isLeft le_rfl (fun _ _ hlt ↦ by omega) hl1
      · by_contra hne
        have hl := isLeft_firstHitI_of_ne_one hne
        exact hno ⟨firstHitI z, one_le_firstHitI z, hl⟩
  have hdisj : Disjoint {z : ℕ → I ⊕ E | (z 1).isLeft}
      {z : ℕ → I ⊕ E | ¬ ∃ k : ℕ, 1 ≤ k ∧ (z k).isLeft} := by
    rw [Set.disjoint_left]
    intro z hl1 hno
    exact hno ⟨1, le_rfl, hl1⟩
  have hmeas_no : MeasurableSet {z : ℕ → I ⊕ E | ¬ ∃ k : ℕ, 1 ≤ k ∧ (z k).isLeft} := by
    have hpre : (firstHitI (I := I) (E := E) ⁻¹' {1}) = {z | firstHitI z = 1} := rfl
    have h1m : MeasurableSet {z : ℕ → I ⊕ E | firstHitI z = 1} :=
      hpre ▸ (measurableSet_singleton 1).preimage measurable_firstHitI
    have hleft1 : MeasurableSet {z : ℕ → I ⊕ E | (z 1).isLeft} := by
      have hp : ((fun z : ℕ → I ⊕ E ↦ (z 1).isLeft) ⁻¹' {true}) = {z | (z 1).isLeft} := by
        ext z; simp
      rw [← hp]
      exact (measurableSet_singleton true).preimage
        ((measurable_of_countable Sum.isLeft).comp (measurable_pi_apply 1))
    have hdiff : {z : ℕ → I ⊕ E | ¬ ∃ k : ℕ, 1 ≤ k ∧ (z k).isLeft} =
        {z | firstHitI z = 1} \ {z | (z 1).isLeft} := by
      rw [heq, Set.union_sdiff_cancel_left (Set.disjoint_iff.mp hdisj)]
    rw [hdiff]
    exact h1m.diff hleft1
  rw [heq, measure_union hdisj hmeas_no, chainPathLaw_ae_hitsI hP hpi hH1 hmu0 hmu1,
    add_zero]
  have hunion : {z : ℕ → I ⊕ E | (z 1).isLeft} =
      ⋃ p : (I ⊕ E) × I, {z : ℕ → I ⊕ E | ∀ k : Fin 2, z k.1 = ![p.1, .inl p.2] k} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hl1
      cases hz1 : z 1 with
      | inl i =>
        refine ⟨(z 0, i), fun k ↦ ?_⟩
        fin_cases k <;> simp [hz1]
      | inr d => simp [hz1] at hl1
    · rintro ⟨⟨a, i⟩, hp⟩
      have h1 := hp 1
      simp only [Fin.val_one, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
      rw [h1]; simp
  have hdisj2 : Pairwise (Function.onFun Disjoint fun p : (I ⊕ E) × I ↦
      {z : ℕ → I ⊕ E | ∀ k : Fin 2, z k.1 = ![p.1, .inl p.2] k}) := by
    intro p₁ p₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro z hz₁ hz₂
    apply hne
    have h0 := hz₁ 0; rw [hz₂ 0] at h0
    have h1 := hz₁ 1; rw [hz₂ 1] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
    exact Prod.ext h0.symm (Sum.inl.inj h1.symm)
  have hmeas2 : ∀ p : (I ⊕ E) × I, MeasurableSet
      {z : ℕ → I ⊕ E | ∀ k : Fin 2, z k.1 = ![p.1, .inl p.2] k} := by
    intro p
    have hpre : ((fun (z : ℕ → I ⊕ E) (k : Fin 2) ↦ z k.1) ⁻¹' {![p.1, .inl p.2]}) =
        {z : ℕ → I ⊕ E | ∀ k : Fin 2, z k.1 = ![p.1, .inl p.2] k} := by
      ext z; simp [funext_iff]
    rw [← hpre]
    exact (measurableSet_singleton _).preimage (by fun_prop)
  rw [hunion, measure_iUnion hdisj2 hmeas2, tsum_fintype, Fintype.sum_prod_type,
    Fintype.sum_sum_type]
  have hinl : ∀ j : I, ∑ i : I,
      chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) muE)
        {z | ∀ k : Fin 2, z k.1 = ![Sum.inl j, Sum.inl i] k} = 0 := by
    intro j
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [chainPathLaw_prefix_singleton hP
      (fun a ↦ Sum.casesOn a (fun _ ↦ (le_rfl : (0 : ℝ) ≤ 0)) hmu0)]
    simp
  simp_rw [hinl, Finset.sum_const_zero, zero_add]
  have hinr : ∀ d₀ : E, ∀ i : I,
      chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) muE)
        {z | ∀ k : Fin 2, z k.1 = ![Sum.inr d₀, Sum.inl i] k} =
        ENNReal.ofReal (muE d₀ * pi (.inl i)) := by
    intro d₀ i
    rw [chainPathLaw_prefix_singleton hP
      (fun a ↦ Sum.casesOn a (fun _ ↦ (le_rfl : (0 : ℝ) ≤ 0)) hmu0)]
    congr 1
    simp only [Matrix.cons_val_zero, Sum.elim_inr, Fin.prod_univ_one]
    exact congrArg (muE d₀ * ·) (hH1 d₀ i)
  simp_rw [hinr]
  have hinner_nn : ∀ d₀ : E, ∀ i ∈ (Finset.univ : Finset I),
      0 ≤ muE d₀ * pi (.inl i) := fun d₀ i _ ↦ mul_nonneg (hmu0 d₀) (hpi.1 _).le
  have houter_nn : ∀ d₀ ∈ (Finset.univ : Finset E),
      0 ≤ ∑ i : I, muE d₀ * pi (.inl i) := fun d₀ _ ↦ Finset.sum_nonneg (hinner_nn d₀)
  have hinner_rw : ∀ d₀ : E,
      (∑ i : I, ENNReal.ofReal (muE d₀ * pi (.inl i))) =
      ENNReal.ofReal (∑ i : I, muE d₀ * pi (.inl i)) := fun d₀ ↦
    (ENNReal.ofReal_sum_of_nonneg (hinner_nn d₀)).symm
  simp_rw [hinner_rw]
  rw [← ENNReal.ofReal_sum_of_nonneg houter_nn]
  have hsum : ∑ d₀ : E, ∑ i : I, muE d₀ * pi (.inl i) = piMassI pi := by
    simp_rw [← Finset.mul_sum, ← piMassI_def, ← Finset.sum_mul, hmu1, one_mul]
  rw [hsum]

/-- Joint probability that an excursion started in `E` hits `I` at `M + 2` along the labyrinth
prefix `z 1 = d 0, ..., z (M + 1) = d M`. -/
theorem chainPathLaw_firstHitI_succ_succ [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace (I ⊕ E)]
    [MeasurableSingletonClass (I ⊕ E)]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hpi : IsPositiveDist pi) (hH1 : SatisfiesH1 P pi)
    {muE : E → ℝ} (hmu0 : ∀ d, 0 ≤ muE d)
    (M : ℕ) (d : Fin (M + 1) → E) :
    chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) muE)
      {z : ℕ → I ⊕ E | firstHitI z = M + 2 ∧
        ∀ r : Fin (M + 1), z (r.1 + 1) = .inr (d r)} =
      ENNReal.ofReal ((∑ d₀ : E, muE d₀ * blockEE P d₀ (d 0)) *
        (∏ r : Fin M, blockEE P (d r.castSucc) (d r.succ)) * piMassI pi) := by
  have heq : {z : ℕ → I ⊕ E | firstHitI z = M + 2 ∧
        ∀ r : Fin (M + 1), z (r.1 + 1) = .inr (d r)} =
      {z : ℕ → I ⊕ E | (∀ r : Fin (M + 1), z (r.1 + 1) = .inr (d r)) ∧ (z (M + 2)).isLeft} := by
    ext z
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hm, hr⟩
      have hne : firstHitI z ≠ 1 := by omega
      have hl := isLeft_firstHitI_of_ne_one hne
      rw [hm] at hl
      exact ⟨hr, hl⟩
    · rintro ⟨hr, hl⟩
      refine ⟨firstHitI_eq_of_isLeft (by omega) (fun j hj1 hjm ↦ ?_) hl, hr⟩
      have hlt : j - 1 < M + 1 := by omega
      have hzk := hr ⟨j - 1, hlt⟩
      have hidx : j - 1 + 1 = j := by omega
      rw [hidx] at hzk
      rw [hzk]; simp
  rw [heq]
  let pathOf : (I ⊕ E) × I → Fin (M + 3) → I ⊕ E := fun p k ↦
    Fin.cases p.1 (fun q : Fin (M + 2) ↦
      Fin.lastCases (motive := fun _ ↦ I ⊕ E) (.inl p.2) (fun r : Fin (M + 1) ↦ .inr (d r)) q) k
  have hunion : {z : ℕ → I ⊕ E | (∀ r : Fin (M + 1), z (r.1 + 1) = .inr (d r)) ∧
        (z (M + 2)).isLeft} =
      ⋃ p : (I ⊕ E) × I, {z : ℕ → I ⊕ E | ∀ k : Fin (M + 3), z k.1 = pathOf p k} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨hr, hl⟩
      cases hzm : z (M + 2) with
      | inl i =>
        refine ⟨(z 0, i), fun k ↦ ?_⟩
        refine Fin.cases rfl (fun q ↦ ?_) k
        refine Fin.lastCases ?_ (fun r ↦ ?_) q
        · simp only [Fin.val_succ, Fin.val_last, pathOf, Fin.cases_succ, Fin.lastCases_last]
          exact hzm
        · simp only [Fin.val_succ, Fin.val_castSucc, pathOf, Fin.cases_succ,
            Fin.lastCases_castSucc]
          exact hr r
      | inr e => simp [hzm] at hl
    · rintro ⟨⟨a, i⟩, hp⟩
      refine ⟨fun r ↦ ?_, ?_⟩
      · have h := hp (Fin.succ (Fin.castSucc r))
        simpa [pathOf] using h
      · have h := hp (Fin.last (M + 2))
        have hlast : Fin.last (M + 2) = Fin.succ (Fin.last (M + 1)) := rfl
        rw [hlast] at h
        simp only [pathOf, Fin.cases_succ, Fin.lastCases_last, Fin.val_succ, Fin.val_last] at h
        rw [h]; simp
  have hdisj : Pairwise (Function.onFun Disjoint fun p : (I ⊕ E) × I ↦
      {z : ℕ → I ⊕ E | ∀ k : Fin (M + 3), z k.1 = pathOf p k}) := by
    intro p₁ p₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro z hz₁ hz₂
    apply hne
    have h0 := hz₁ 0; rw [hz₂ 0] at h0
    have hl := hz₁ (Fin.last (M + 2)); rw [hz₂ (Fin.last (M + 2))] at hl
    have hlast : Fin.last (M + 2) = Fin.succ (Fin.last (M + 1)) := rfl
    rw [hlast] at hl
    simp only [pathOf, Fin.cases_zero, Fin.cases_succ, Fin.lastCases_last] at h0 hl
    exact Prod.ext h0.symm (Sum.inl.inj hl.symm)
  have hmeas : ∀ p : (I ⊕ E) × I, MeasurableSet
      {z : ℕ → I ⊕ E | ∀ k : Fin (M + 3), z k.1 = pathOf p k} := by
    intro p
    have hpre : ((fun (z : ℕ → I ⊕ E) (k : Fin (M + 3)) ↦ z k.1) ⁻¹' {pathOf p}) =
        {z : ℕ → I ⊕ E | ∀ k : Fin (M + 3), z k.1 = pathOf p k} := by
      ext z; simp [funext_iff]
    rw [← hpre]
    exact (measurableSet_singleton _).preimage (by fun_prop)
  rw [hunion, measure_iUnion hdisj hmeas, tsum_fintype, Fintype.sum_prod_type,
    Fintype.sum_sum_type]
  have hinl : ∀ j : I, ∑ i : I,
      chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) muE)
        {z | ∀ k : Fin (M + 3), z k.1 = pathOf (.inl j, i) k} = 0 := by
    intro j
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [chainPathLaw_prefix_singleton hP
      (fun a ↦ Sum.casesOn a (fun _ ↦ (le_rfl : (0 : ℝ) ≤ 0)) hmu0)]
    simp [pathOf]
  simp_rw [hinl, Finset.sum_const_zero, zero_add]
  have hinr : ∀ d₀ : E, ∀ i : I,
      chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) muE)
        {z | ∀ k : Fin (M + 3), z k.1 = pathOf (.inr d₀, i) k} =
        ENNReal.ofReal (muE d₀ * blockEE P d₀ (d 0) *
          (∏ r : Fin M, blockEE P (d r.castSucc) (d r.succ)) * pi (.inl i)) := by
    intro d₀ i
    rw [chainPathLaw_prefix_singleton hP
      (fun a ↦ Sum.casesOn a (fun _ ↦ (le_rfl : (0 : ℝ) ≤ 0)) hmu0)]
    congr 1
    have hp0 : pathOf (.inr d₀, i) 0 = .inr d₀ := rfl
    rw [hp0, Sum.elim_inr, Fin.prod_univ_succ, Fin.prod_univ_castSucc]
    have hfirst : P (pathOf (.inr d₀, i) (0 : Fin (M + 2)).castSucc)
        (pathOf (.inr d₀, i) (0 : Fin (M + 2)).succ) = blockEE P d₀ (d 0) := by
      have ha : pathOf (.inr d₀, i) (0 : Fin (M + 2)).castSucc = .inr d₀ := by
        dsimp only [pathOf]; exact Fin.cases_zero
      have hb : pathOf (.inr d₀, i) (0 : Fin (M + 2)).succ = .inr (d 0) := by
        dsimp only [pathOf]; rw [Fin.cases_succ]; exact Fin.lastCases_castSucc (0 : Fin (M + 1))
      rw [ha, hb, blockEE_apply]
    have hlast : P (pathOf (.inr d₀, i) (Fin.last M).succ.castSucc)
        (pathOf (.inr d₀, i) (Fin.last M).succ.succ) = pi (.inl i) := by
      have ha : pathOf (.inr d₀, i) (Fin.last M).succ.castSucc = .inr (d (Fin.last M)) := by
        dsimp only [pathOf]; rw [Fin.castSucc_succ, Fin.cases_succ]
        exact Fin.lastCases_castSucc (Fin.last M)
      have hb : pathOf (.inr d₀, i) (Fin.last M).succ.succ = .inl i := by
        dsimp only [pathOf]; rw [Fin.cases_succ]; exact Fin.lastCases_last
      rw [ha, hb, hH1]
    have hmid : ∀ r : Fin M,
        P (pathOf (.inr d₀, i) r.castSucc.succ.castSucc)
          (pathOf (.inr d₀, i) r.castSucc.succ.succ) =
          blockEE P (d r.castSucc) (d r.succ) := fun r ↦ by
      have ha : pathOf (.inr d₀, i) r.castSucc.succ.castSucc = .inr (d r.castSucc) := by
        dsimp only [pathOf]; rw [Fin.castSucc_succ, Fin.cases_succ]
        exact Fin.lastCases_castSucc r.castSucc
      have hb : pathOf (.inr d₀, i) r.castSucc.succ.succ = .inr (d r.succ) := by
        dsimp only [pathOf]; rw [Fin.cases_succ]; exact Fin.lastCases_castSucc r.succ
      rw [ha, hb, blockEE_apply]
    rw [hfirst, hlast]
    simp_rw [hmid]
    ring
  simp_rw [hinr]
  have hinner_nn : ∀ d₀ : E, ∀ i ∈ (Finset.univ : Finset I),
      0 ≤ muE d₀ * blockEE P d₀ (d 0) * (∏ r : Fin M, blockEE P (d r.castSucc) (d r.succ)) *
        pi (.inl i) := fun d₀ i _ ↦
    mul_nonneg (mul_nonneg (mul_nonneg (hmu0 d₀) (hP.1 _ _))
      (Finset.prod_nonneg fun r _ ↦ hP.1 _ _)) (hpi.1 _).le
  have houter_nn : ∀ d₀ ∈ (Finset.univ : Finset E),
      0 ≤ ∑ i : I, muE d₀ * blockEE P d₀ (d 0) *
        (∏ r : Fin M, blockEE P (d r.castSucc) (d r.succ)) * pi (.inl i) := fun d₀ _ ↦
    Finset.sum_nonneg (hinner_nn d₀)
  have hinner_rw : ∀ d₀ : E,
      (∑ i : I, ENNReal.ofReal (muE d₀ * blockEE P d₀ (d 0) *
        (∏ r : Fin M, blockEE P (d r.castSucc) (d r.succ)) * pi (.inl i))) =
      ENNReal.ofReal (∑ i : I, muE d₀ * blockEE P d₀ (d 0) *
        (∏ r : Fin M, blockEE P (d r.castSucc) (d r.succ)) * pi (.inl i)) := fun d₀ ↦
    (ENNReal.ofReal_sum_of_nonneg (hinner_nn d₀)).symm
  simp_rw [hinner_rw]
  rw [← ENNReal.ofReal_sum_of_nonneg houter_nn]
  have hsum : ∑ d₀ : E, ∑ i : I,
      muE d₀ * blockEE P d₀ (d 0) * (∏ r : Fin M, blockEE P (d r.castSucc) (d r.succ)) *
        pi (.inl i) =
      (∑ d₀ : E, muE d₀ * blockEE P d₀ (d 0)) *
        (∏ r : Fin M, blockEE P (d r.castSucc) (d r.succ)) * piMassI pi := by
    simp_rw [← Finset.mul_sum, ← piMassI_def, ← Finset.sum_mul]
  rw [hsum]

end PathCylinderLemmas

end Papers.arxiv_2402_14019
