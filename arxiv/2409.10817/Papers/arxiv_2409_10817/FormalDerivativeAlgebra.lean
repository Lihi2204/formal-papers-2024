module

public import Papers.arxiv_2409_10817.IteratedParaproductSeq

import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Algebraic Cancellation, Continuity, and Geometric Series Helpers (`arXiv:2409.10817v1`, §2)

This module proves the binary cancellation identity (`DSeq_eq_FSeq_add_binary`, `(2.3)` /
`\eqref{eq:WDofD}`), equality `DSeq = FSeq` above regularity (`DSeq_eq_FSeq_of_ge`), continuity of
`DSeq`/`CSeq` given continuity of `DFunc` on strictly shorter intervals, and the partial-sum
expansion and geometric-series helpers used to establish Lemmas 2.6 and 2.7 in
`IteratedParaproductBounds.lean` for `arXiv:2409.10817v1`.
-/

public section

noncomputable section

open Distribution Filter FourierTransform MeasureTheory Metric ProbabilityTheory
open SchwartzMap TauCeti TemperedDistribution Topology
open scoped ContDiff ENNReal NNReal SchwartzMap

namespace Papers.arxiv_2409_10817

section AlgebraicCancellation

variable {d : ℕ}

private theorem multiIndex_choose_mul (k : MultiIndex d) {k₁ p₁ : MultiIndex d}
    (hp₁ : p₁ ≤ k₁) :
    MultiIndex.choose k k₁ * MultiIndex.choose k₁ p₁ =
      MultiIndex.choose k p₁ * MultiIndex.choose (k - p₁) (k₁ - p₁) := by
  simp only [MultiIndex.choose_def, Pi.sub_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact Nat.choose_mul (n := k i) (hp₁ i)

/-- Sigma-reindexing helper for substituting `CSeq` into `partialDeriv k (iteratedProd ...)`. -/
theorem partialDeriv_iteratedProd_eq_FSeq_add (N : ℕ)
    {f : ℕ → ℕ → CoordinateSpace d → ℂ} (α : ℕ → ℝ) {a b : ℕ} (hab : a + 1 < b)
    (hf_cd : ∀ i ∈ Finset.Ico a b, ∀ j : ℕ, ContDiff ℝ ∞ (f i j))
    (k : MultiIndex d) (j : ℕ) (x : CoordinateSpace d) :
    partialDeriv k (iteratedProd N f a b j) x =
      FSeq N f α a b k j x +
        ∑ m ∈ Finset.Ico (a + 1) b,
          ∑ k₁ ∈ (MultiIndex.iicFinset k).filter (fun k₁ ↦ (k₁.degree : ℝ) < alphaSum α a m),
            (MultiIndex.choose k k₁ : ℝ) •
              (DFunc N f α a m k₁ x * FSeq N f α m b (k - k₁) j x) := by
  have hcd_prev : ∀ j' : ℕ, ContDiff ℝ ∞ (iteratedProd N f a (b - 1) j') :=
    contDiff_iteratedProd N fun i hi j' ↦
      hf_cd i (Finset.mem_Ico.2 ⟨(Finset.mem_Ico.1 hi).1,
        by have := (Finset.mem_Ico.1 hi).2; omega⟩) j'
  have hcd_sum : ContDiff ℝ ∞ (partialSumLt N (iteratedProd N f a (b - 1)) j) :=
    ContDiff.sum fun i _ ↦ hcd_prev i
  have hcd_last : ContDiff ℝ ∞ (f (b - 1) j) :=
    hf_cd (b - 1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩) j
  have hprod_eq : iteratedProd N f a b j =
      fun z ↦ partialSumLt N (iteratedProd N f a (b - 1)) j z * f (b - 1) j z := by
    funext z
    have hlt : a < b - 1 := by omega
    have hpred : (b - 1) + 1 = b := by omega
    calc iteratedProd N f a b j z
        = iteratedProd N f a ((b - 1) + 1) j z := by rw [hpred]
      _ = bpairProd N (iteratedProd N f a (b - 1)) (f (b - 1)) j z := by
          rw [iteratedProd_succ N f hlt]
      _ = partialSumLt N (iteratedProd N f a (b - 1)) j z * f (b - 1) j z := rfl
  rw [hprod_eq, partialDeriv_mul k (hcd_sum.of_le (by exact_mod_cast le_top))
    (hcd_last.of_le (by exact_mod_cast le_top)) x]
  have hsub_C : ∀ k₁ ∈ MultiIndex.iicFinset k,
      partialDeriv k₁ (partialSumLt N (iteratedProd N f a (b - 1)) j) x =
        CSeq N f α a (b - 1) k₁ j x +
          (if (k₁.degree : ℝ) < alphaSum α a (b - 1) then DFunc N f α a (b - 1) k₁ x else 0) +
          ∑ m ∈ Finset.Ico (a + 1) (b - 1),
            ∑ p₁ ∈ (MultiIndex.iicFinset k₁).filter
                (fun p₁ ↦ (p₁.degree : ℝ) < alphaSum α a m),
              (MultiIndex.choose k₁ p₁ : ℝ) •
                (DFunc N f α a m p₁ x * CSeq N f α m (b - 1) (k₁ - p₁) j x) := by
    intro k₁ _
    rw [CSeq_eq N f α (by omega : a < b - 1) k₁ j x]
    ring
  calc ∑ k₁ ∈ MultiIndex.iicFinset k, (MultiIndex.choose k k₁ : ℝ) •
        (partialDeriv k₁ (partialSumLt N (iteratedProd N f a (b - 1)) j) x *
          partialDeriv (k - k₁) (f (b - 1) j) x)
      = ∑ k₁ ∈ MultiIndex.iicFinset k, (MultiIndex.choose k k₁ : ℝ) •
          ((CSeq N f α a (b - 1) k₁ j x +
            (if (k₁.degree : ℝ) < alphaSum α a (b - 1) then DFunc N f α a (b - 1) k₁ x else 0) +
            ∑ m ∈ Finset.Ico (a + 1) (b - 1),
              ∑ p₁ ∈ (MultiIndex.iicFinset k₁).filter
                  (fun p₁ ↦ (p₁.degree : ℝ) < alphaSum α a m),
                (MultiIndex.choose k₁ p₁ : ℝ) •
                  (DFunc N f α a m p₁ x * CSeq N f α m (b - 1) (k₁ - p₁) j x)) *
            partialDeriv (k - k₁) (f (b - 1) j) x) := by
        refine Finset.sum_congr rfl fun k₁ hk₁ ↦ ?_
        rw [hsub_C k₁ hk₁]
    _ = FSeq N f α a b k j x +
          ∑ k₁ ∈ (MultiIndex.iicFinset k).filter
              (fun k₁ ↦ (k₁.degree : ℝ) < alphaSum α a (b - 1)),
            (MultiIndex.choose k k₁ : ℝ) •
              (DFunc N f α a (b - 1) k₁ x * FSeq N f α (b - 1) b (k - k₁) j x) +
          ∑ m ∈ Finset.Ico (a + 1) (b - 1),
            ∑ k₁ ∈ MultiIndex.iicFinset k,
              ∑ p₁ ∈ (MultiIndex.iicFinset k₁).filter
                  (fun p₁ ↦ (p₁.degree : ℝ) < alphaSum α a m),
                (MultiIndex.choose k k₁ : ℝ) • ((MultiIndex.choose k₁ p₁ : ℝ) •
                  (DFunc N f α a m p₁ x * CSeq N f α m (b - 1) (k₁ - p₁) j x *
                    partialDeriv (k - k₁) (f (b - 1) j) x)) := by
        simp only [add_mul, smul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.smul_sum]
        congr 1
        · congr 1
          · exact (FSeq_eq N f α hab k j x).symm
          · trans ∑ k₁ ∈ MultiIndex.iicFinset k,
                if (k₁.degree : ℝ) < alphaSum α a (b - 1) then
                  (MultiIndex.choose k k₁ : ℝ) •
                    (DFunc N f α a (b - 1) k₁ x * FSeq N f α (b - 1) b (k - k₁) j x)
                else 0
            · refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
              split_ifs with hcond
              · rw [FSeq_pred_succ N f α hab]
              · simp
            · rw [Finset.sum_filter]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k₁ _ ↦
            Finset.sum_congr rfl fun p₁ _ ↦ ?_
          rw [smul_mul_assoc]
    _ = FSeq N f α a b k j x +
          ∑ m ∈ Finset.Ico (a + 1) b,
            ∑ p₁ ∈ (MultiIndex.iicFinset k).filter (fun p₁ ↦ (p₁.degree : ℝ) < alphaSum α a m),
              (MultiIndex.choose k p₁ : ℝ) •
                (DFunc N f α a m p₁ x * FSeq N f α m b (k - p₁) j x) := by
        have hswap (m : ℕ) (hm : m ∈ Finset.Ico (a + 1) (b - 1)) :
            ∑ k₁ ∈ MultiIndex.iicFinset k,
              ∑ p₁ ∈ (MultiIndex.iicFinset k₁).filter
                  (fun p₁ ↦ (p₁.degree : ℝ) < alphaSum α a m),
                (MultiIndex.choose k k₁ : ℝ) • ((MultiIndex.choose k₁ p₁ : ℝ) •
                  (DFunc N f α a m p₁ x * CSeq N f α m (b - 1) (k₁ - p₁) j x *
                    partialDeriv (k - k₁) (f (b - 1) j) x)) =
              ∑ p₁ ∈ (MultiIndex.iicFinset k).filter
                  (fun p₁ ↦ (p₁.degree : ℝ) < alphaSum α a m),
                (MultiIndex.choose k p₁ : ℝ) •
                  (DFunc N f α a m p₁ x * FSeq N f α m b (k - p₁) j x) := by
          let S := (MultiIndex.iicFinset k).sigma fun k₁ ↦
            (MultiIndex.iicFinset k₁).filter (fun p₁ ↦ (p₁.degree : ℝ) < alphaSum α a m)
          let T := ((MultiIndex.iicFinset k).filter
              (fun p₁ ↦ (p₁.degree : ℝ) < alphaSum α a m)).sigma
            fun p₁ ↦ MultiIndex.iicFinset (k - p₁)
          rw [Finset.sum_sigma']
          have hbij : ∑ z ∈ S, (MultiIndex.choose k z.1 : ℝ) •
                ((MultiIndex.choose z.1 z.2 : ℝ) •
                  (DFunc N f α a m z.2 x * CSeq N f α m (b - 1) (z.1 - z.2) j x *
                    partialDeriv (k - z.1) (f (b - 1) j) x)) =
              ∑ w ∈ T, (MultiIndex.choose k w.1 : ℝ) •
                (DFunc N f α a m w.1 x *
                  ((MultiIndex.choose (k - w.1) w.2 : ℝ) •
                    (CSeq N f α m (b - 1) w.2 j x *
                      partialDeriv ((k - w.1) - w.2) (f (b - 1) j) x))) := by
            refine Finset.sum_bij (fun z _ ↦ ⟨z.2, z.1 - z.2⟩) ?_ ?_ ?_ ?_
            · rintro ⟨k₁, p₁⟩ hz
              simp only [S, T, Finset.mem_sigma, Finset.mem_filter,
                MultiIndex.mem_iicFinset_iff] at hz ⊢
              exact ⟨⟨hz.2.1.trans hz.1, hz.2.2⟩, fun i ↦ Nat.sub_le_sub_right (hz.1 i) (p₁ i)⟩
            · rintro ⟨k₁, p₁⟩ hz₁ ⟨k₁', p₁'⟩ hz₂ heq
              simp only [S, Finset.mem_sigma, Finset.mem_filter,
                MultiIndex.mem_iicFinset_iff] at hz₁ hz₂
              have hfst : p₁ = p₁' := congrArg Sigma.fst heq
              subst hfst
              have hsnd : k₁ - p₁ = k₁' - p₁ := by simpa using congrArg Sigma.snd heq
              have hk_eq : k₁ = k₁' := by
                rw [← MultiIndex.sub_add_cancel hz₁.2.1, ← MultiIndex.sub_add_cancel hz₂.2.1, hsnd]
              subst hk_eq
              rfl
            · rintro ⟨p₁, q⟩ hw
              simp only [T, S, Finset.mem_sigma, Finset.mem_filter,
                MultiIndex.mem_iicFinset_iff] at hw ⊢
              refine ⟨⟨p₁ + q, p₁⟩, ⟨fun i ↦ ?_, fun i ↦ Nat.le_add_right _ _, hw.1.2⟩, ?_⟩
              · have := hw.2 i; have := hw.1.1 i
                simp only [Pi.add_apply, Pi.sub_apply] at *; omega
              · exact congrArg (Sigma.mk p₁) (funext fun i ↦ Nat.add_sub_cancel_left _ _)
            · rintro ⟨k₁, p₁⟩ hz
              simp only [S, Finset.mem_sigma, Finset.mem_filter,
                MultiIndex.mem_iicFinset_iff] at hz
              have hk_sub : k - k₁ = (k - p₁) - (k₁ - p₁) := by
                ext i; have := hz.1 i; have := hz.2.1 i
                simp only [Pi.sub_apply] at *; omega
              have hch := congrArg (Nat.cast (R := ℝ)) (multiIndex_choose_mul k hz.2.1)
              push_cast at hch
              rw [hk_sub, smul_smul, hch, ← smul_smul]
              simp only [Complex.real_smul]
              ring
          dsimp only [S, T] at hbij
          rw [hbij]
          trans ∑ p₁ ∈ (MultiIndex.iicFinset k).filter
              (fun p₁ ↦ (p₁.degree : ℝ) < alphaSum α a m),
              ∑ q ∈ MultiIndex.iicFinset (k - p₁),
                (MultiIndex.choose k p₁ : ℝ) •
                  (DFunc N f α a m p₁ x *
                    ((MultiIndex.choose (k - p₁) q : ℝ) •
                      (CSeq N f α m (b - 1) q j x *
                        partialDeriv ((k - p₁) - q) (f (b - 1) j) x)))
          · exact Finset.sum_sigma _ _ _
          · refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
            have hm_lt : m + 1 < b := by have := (Finset.mem_Ico.1 hm).2; omega
            rw [FSeq_eq N f α hm_lt, Finset.mul_sum, Finset.smul_sum]
        have hIco : Finset.Ico (a + 1) b = insert (b - 1) (Finset.Ico (a + 1) (b - 1)) := by
          ext m; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
        rw [add_assoc, hIco, Finset.sum_insert (by simp)]
        congr 1
        congr 1
        exact Finset.sum_congr rfl hswap

private theorem DSeq_eq_FSeq_add_binary_and_ge (N : ℕ) (α : ℕ → ℝ) :
    ∀ len : ℕ, ∀ (a b : ℕ) (k : MultiIndex d), a < b → b - a - 1 = len →
      ∀ {f : ℕ → ℕ → CoordinateSpace d → ℂ},
        (∀ i ∈ Finset.Ico a b, ∀ j : ℕ, ContDiff ℝ ∞ (f i j)) →
        ∀ (j : ℕ) (x : CoordinateSpace d),
          ((a + 1 < b →
            DSeq N f α a b k j x = FSeq N f α a b k j x +
              ∑ m ∈ Finset.Ico (a + 1) b,
                ∑ k₁ ∈ (MultiIndex.iicFinset k).filter (fun k₁ ↦
                    (k₁.degree : ℝ) < alphaSum α a m ∧
                      ((k - k₁).degree : ℝ) < alphaSum α m b),
                  (MultiIndex.choose k k₁ : ℝ) •
                    (DFunc N f α a m k₁ x * FSeq N f α m b (k - k₁) j x)) ∧
          (alphaSum α a b ≤ (k.degree : ℝ) →
            DSeq N f α a b k j x = FSeq N f α a b k j x)) := by
  intro len
  induction len using Nat.strong_induction_on with
  | ind len ih =>
    intro a b k hab hlen f hf_cd j x
    by_cases hab2 : a + 1 < b
    · have hbin : DSeq N f α a b k j x = FSeq N f α a b k j x +
          ∑ m ∈ Finset.Ico (a + 1) b,
            ∑ k₁ ∈ (MultiIndex.iicFinset k).filter (fun k₁ ↦
                (k₁.degree : ℝ) < alphaSum α a m ∧
                  ((k - k₁).degree : ℝ) < alphaSum α m b),
              (MultiIndex.choose k k₁ : ℝ) •
                (DFunc N f α a m k₁ x * FSeq N f α m b (k - k₁) j x) := by
        rw [DSeq_eq N f α hab2 k j x, partialDeriv_iteratedProd_eq_FSeq_add N α hab2 hf_cd k j x]
        have hsub_eq : ∑ m ∈ Finset.Ico (a + 1) b,
            ∑ k₁ ∈ (MultiIndex.iicFinset k).filter (fun k₁ ↦
                (k₁.degree : ℝ) < alphaSum α a m ∧ alphaSum α m b ≤ ((k - k₁).degree : ℝ)),
              (MultiIndex.choose k k₁ : ℝ) •
                (DFunc N f α a m k₁ x * DSeq N f α m b (k - k₁) j x) =
            ∑ m ∈ Finset.Ico (a + 1) b,
              ∑ k₁ ∈ (MultiIndex.iicFinset k).filter (fun k₁ ↦
                  (k₁.degree : ℝ) < alphaSum α a m ∧ alphaSum α m b ≤ ((k - k₁).degree : ℝ)),
                (MultiIndex.choose k k₁ : ℝ) •
                  (DFunc N f α a m k₁ x * FSeq N f α m b (k - k₁) j x) := by
          refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun k₁ hk₁ ↦ ?_
          have hm' := Finset.mem_Ico.1 hm
          have hk_ge : alphaSum α m b ≤ ((k - k₁).degree : ℝ) := (Finset.mem_filter.1 hk₁).2.2
          have hlt_m : b - m - 1 < len := by omega
          have hD_ih := (ih (b - m - 1) hlt_m m b (k - k₁) hm'.2 rfl
            (fun i hi ↦ hf_cd i (Finset.Ico_subset_Ico_left (by omega) hi)) j x).2 hk_ge
          rw [hD_ih]
        rw [hsub_eq, add_sub_assoc]
        congr 1
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [sub_eq_iff_eq_add]
        have hpart := Finset.sum_filter_add_sum_filter_not
          ((MultiIndex.iicFinset k).filter (fun k₁ ↦ (k₁.degree : ℝ) < alphaSum α a m))
          (fun k₁ ↦ ((k - k₁).degree : ℝ) < alphaSum α m b)
          (fun k₁ ↦ (MultiIndex.choose k k₁ : ℝ) •
            (DFunc N f α a m k₁ x * FSeq N f α m b (k - k₁) j x))
        simp only [Finset.filter_filter, not_lt] at hpart
        exact hpart.symm
      refine ⟨fun _ ↦ hbin, fun hge ↦ ?_⟩
      rw [hbin]
      have hzero : ∑ m ∈ Finset.Ico (a + 1) b,
          ∑ k₁ ∈ (MultiIndex.iicFinset k).filter (fun k₁ ↦
              (k₁.degree : ℝ) < alphaSum α a m ∧ ((k - k₁).degree : ℝ) < alphaSum α m b),
            (MultiIndex.choose k k₁ : ℝ) •
              (DFunc N f α a m k₁ x * FSeq N f α m b (k - k₁) j x) = 0 := by
        refine Finset.sum_eq_zero fun m hm ↦ Finset.sum_eq_zero fun k₁ hk₁ ↦ ?_
        exfalso
        have hm' := Finset.mem_Ico.1 hm
        have hk' := Finset.mem_filter.1 hk₁
        have hk₁_le : k₁ ≤ k := MultiIndex.mem_iicFinset_iff.1 hk'.1
        have hdeg : k.degree = k₁.degree + (k - k₁).degree := by
          have := congrArg MultiIndex.degree (MultiIndex.sub_add_cancel hk₁_le)
          rw [MultiIndex.degree_add] at this; omega
        have hsplit := alphaSum_split α (by omega : a ≤ m) (by omega : m ≤ b)
        have hcast : (k.degree : ℝ) = (k₁.degree : ℝ) + ((k - k₁).degree : ℝ) := by
          exact_mod_cast hdeg
        linarith [hk'.2.1, hk'.2.2]
      rw [hzero, add_zero]
    · have hba : b = a + 1 := by omega
      subst hba
      refine ⟨fun h ↦ absurd h hab2, fun _ ↦ by rw [DSeq_singleton, FSeq_singleton]⟩

/-- Binary cancellation identity expressing `DSeq` in terms of `FSeq` and products of `DFunc` with
right-subinterval `FSeq` factors. -/
theorem DSeq_eq_FSeq_add_binary (N : ℕ) (α : ℕ → ℝ) {f : ℕ → ℕ → CoordinateSpace d → ℂ}
    {a b : ℕ} (hab : a + 1 < b)
    (hf_cd : ∀ i ∈ Finset.Ico a b, ∀ j : ℕ, ContDiff ℝ ∞ (f i j))
    (k : MultiIndex d) (j : ℕ) (x : CoordinateSpace d) :
    DSeq N f α a b k j x = FSeq N f α a b k j x +
      ∑ m ∈ Finset.Ico (a + 1) b,
        ∑ k₁ ∈ (MultiIndex.iicFinset k).filter (fun k₁ ↦
            (k₁.degree : ℝ) < alphaSum α a m ∧ ((k - k₁).degree : ℝ) < alphaSum α m b),
          (MultiIndex.choose k k₁ : ℝ) •
            (DFunc N f α a m k₁ x * FSeq N f α m b (k - k₁) j x) :=
  (DSeq_eq_FSeq_add_binary_and_ge N α (b - a - 1) a b k (by omega) rfl hf_cd j x).1 hab

/-- Above the regularity threshold `alphaSum α a b ≤ |k|`, `DSeq` coincides with `FSeq`. -/
theorem DSeq_eq_FSeq_of_ge (N : ℕ) (α : ℕ → ℝ) {f : ℕ → ℕ → CoordinateSpace d → ℂ}
    {a b : ℕ} (hab : a < b)
    (hf_cd : ∀ i ∈ Finset.Ico a b, ∀ j : ℕ, ContDiff ℝ ∞ (f i j))
    {k : MultiIndex d} (hk : alphaSum α a b ≤ (k.degree : ℝ)) (j : ℕ) (x : CoordinateSpace d) :
    DSeq N f α a b k j x = FSeq N f α a b k j x :=
  (DSeq_eq_FSeq_add_binary_and_ge N α (b - a - 1) a b k hab rfl hf_cd j x).2 hk

end AlgebraicCancellation

section ContinuityAndSeriesHelpers

variable {d : ℕ}

/-- Continuity of `DSeq` and `CSeq` on `[a, b)` assuming continuity of `DFunc` on all sub-threshold
subintervals. -/
theorem continuous_DSeq_and_CSeq (N : ℕ) (α : ℕ → ℝ)
    {f : ℕ → ℕ → CoordinateSpace d → ℂ} {a₀ b₀ : ℕ}
    (hf : ∀ i ∈ Finset.Ico a₀ b₀, ∀ j : ℕ, ContDiff ℝ ∞ (f i j))
    (hDF_cont : ∀ a b k, a₀ ≤ a → a < b → b ≤ b₀ →
      (k.degree : ℝ) < alphaSum α a b → Continuous (DFunc N f α a b k)) :
    ∀ len : ℕ, ∀ a b k j, a₀ ≤ a → a < b → b ≤ b₀ → b - a - 1 = len →
      Continuous (DSeq N f α a b k j) ∧ Continuous (CSeq N f α a b k j) := by
  intro len
  induction len using Nat.strong_induction_on with
  | ind len ih =>
    intro a b k j ha0 hab hb0 hlen
    have hf_ab : ∀ i ∈ Finset.Ico a b, ∀ j', ContDiff ℝ ∞ (f i j') := fun i hi ↦
      hf i (Finset.Ico_subset_Ico ha0 hb0 hi)
    have hD : Continuous (DSeq N f α a b k j) := by
      rcases (by omega : b = a + 1 ∨ a + 1 < b) with rfl | hab2
      · have hfn : DSeq N f α a (a + 1) k j = partialDeriv k (f a j) :=
          funext fun x ↦ DSeq_singleton N f α a k j x
        rw [hfn]
        exact (contDiff_partialDeriv
          (hf a (Finset.mem_Ico.2 ⟨ha0, by omega⟩) j) k).continuous
      · have hfn : DSeq N f α a b k j = fun x ↦
            partialDeriv k (iteratedProd N f a b j) x -
              ∑ m ∈ Finset.Ico (a + 1) b,
                ∑ k₁ ∈ (MultiIndex.iicFinset k).filter (fun k₁ ↦
                    (k₁.degree : ℝ) < alphaSum α a m ∧ alphaSum α m b ≤ ((k - k₁).degree : ℝ)),
                  (MultiIndex.choose k k₁ : ℝ) •
                    (DFunc N f α a m k₁ x * DSeq N f α m b (k - k₁) j x) :=
          funext fun x ↦ DSeq_eq N f α hab2 k j x
        rw [hfn]
        refine (contDiff_partialDeriv (contDiff_iteratedProd N hf_ab j) k).continuous.sub ?_
        refine continuous_finsetSum _ fun m hm ↦ continuous_finsetSum _ fun k₁ hk₁ ↦ ?_
        have hm' := Finset.mem_Ico.1 hm
        have hlt : b - m - 1 < len := by omega
        have hDF := hDF_cont a m k₁ ha0 (by omega) (by omega) (Finset.mem_filter.1 hk₁).2.1
        have hD2 := (ih (b - m - 1) hlt m b (k - k₁) j (by omega) hm'.2 hb0 rfl).1
        exact (hDF.mul hD2).const_smul (MultiIndex.choose k k₁ : ℝ)
    have hC : Continuous (CSeq N f α a b k j) := by
      have hfn : CSeq N f α a b k j = fun x ↦
          partialDeriv k (partialSumLt N (iteratedProd N f a b) j) x -
            (if (k.degree : ℝ) < alphaSum α a b then DFunc N f α a b k x else 0) -
            ∑ m ∈ Finset.Ico (a + 1) b,
              ∑ k₁ ∈ (MultiIndex.iicFinset k).filter (fun k₁ ↦ (k₁.degree : ℝ) < alphaSum α a m),
                (MultiIndex.choose k k₁ : ℝ) •
                  (DFunc N f α a m k₁ x * CSeq N f α m b (k - k₁) j x) :=
        funext fun x ↦ CSeq_eq N f α hab k j x
      rw [hfn]
      have hsum_cd : ContDiff ℝ ∞ (partialSumLt N (iteratedProd N f a b) j) :=
        ContDiff.sum fun i _ ↦ contDiff_iteratedProd N hf_ab i
      refine ((contDiff_partialDeriv hsum_cd k).continuous.sub ?_).sub ?_
      · split_ifs with hk
        · exact hDF_cont a b k ha0 hab hb0 hk
        · exact continuous_const
      · refine continuous_finsetSum _ fun m hm ↦ continuous_finsetSum _ fun k₁ hk₁ ↦ ?_
        have hm' := Finset.mem_Ico.1 hm
        have hlt : b - m - 1 < len := by omega
        have hDF := hDF_cont a m k₁ ha0 (by omega) (by omega) (Finset.mem_filter.1 hk₁).2
        have hC2 := (ih (b - m - 1) hlt m b (k - k₁) j (by omega) hm'.2 hb0 rfl).2
        exact (hDF.mul hC2).const_smul (MultiIndex.choose k k₁ : ℝ)
    exact ⟨hD, hC⟩

/-- Continuity of `DSeq N f α a b k j` assuming continuity of `DFunc` only on strictly shorter
subintervals `b' - a' - 1 < b₀ - a₀ - 1`. -/
theorem continuous_DSeq (N : ℕ) (α : ℕ → ℝ)
    {f : ℕ → ℕ → CoordinateSpace d → ℂ} {a₀ b₀ : ℕ}
    (hf : ∀ i ∈ Finset.Ico a₀ b₀, ∀ j : ℕ, ContDiff ℝ ∞ (f i j))
    (hDF_cont : ∀ a' b' k', a₀ ≤ a' → a' < b' → b' ≤ b₀ → b' - a' - 1 < b₀ - a₀ - 1 →
      (k'.degree : ℝ) < alphaSum α a' b' → Continuous (DFunc N f α a' b' k')) :
    ∀ len : ℕ, ∀ a b k j, a₀ ≤ a → a < b → b ≤ b₀ → b - a - 1 = len → len ≤ b₀ - a₀ - 1 →
      Continuous (DSeq N f α a b k j) := by
  intro len
  induction len using Nat.strong_induction_on with
  | ind len ih =>
    intro a b k j ha0 hab hb0 hlen hlen_le
    have hf_ab : ∀ i ∈ Finset.Ico a b, ∀ j', ContDiff ℝ ∞ (f i j') := fun i hi ↦
      hf i (Finset.Ico_subset_Ico ha0 hb0 hi)
    rcases (by omega : b = a + 1 ∨ a + 1 < b) with rfl | hab2
    · have hfn : DSeq N f α a (a + 1) k j = partialDeriv k (f a j) :=
        funext fun x ↦ DSeq_singleton N f α a k j x
      rw [hfn]
      exact (contDiff_partialDeriv
        (hf a (Finset.mem_Ico.2 ⟨ha0, by omega⟩) j) k).continuous
    · have hfn : DSeq N f α a b k j = fun x ↦
          partialDeriv k (iteratedProd N f a b j) x -
            ∑ m ∈ Finset.Ico (a + 1) b,
              ∑ k₁ ∈ (MultiIndex.iicFinset k).filter (fun k₁ ↦
                  (k₁.degree : ℝ) < alphaSum α a m ∧ alphaSum α m b ≤ ((k - k₁).degree : ℝ)),
                (MultiIndex.choose k k₁ : ℝ) •
                  (DFunc N f α a m k₁ x * DSeq N f α m b (k - k₁) j x) :=
        funext fun x ↦ DSeq_eq N f α hab2 k j x
      rw [hfn]
      refine (contDiff_partialDeriv (contDiff_iteratedProd N hf_ab j) k).continuous.sub ?_
      refine continuous_finsetSum _ fun m hm ↦ continuous_finsetSum _ fun k₁ hk₁ ↦ ?_
      have hm' := Finset.mem_Ico.1 hm
      have hlt : b - m - 1 < len := by omega
      have hlt_l : m - a - 1 < b₀ - a₀ - 1 := by omega
      have hDF := hDF_cont a m k₁ ha0 (by omega) (by omega) hlt_l
        (Finset.mem_filter.1 hk₁).2.1
      have hD2 := ih (b - m - 1) hlt m b (k - k₁) j (by omega) hm'.2 hb0 rfl (by omega)
      exact (hDF.mul hD2).const_smul (MultiIndex.choose k k₁ : ℝ)

/-- Shifted dyadic decay bound `2 ^ (-((j - N : ℕ) * θ)) ≤ 2 ^ (N * θ) * 2 ^ (-(j * θ))` for
`0 < θ`. -/
theorem rpow_neg_tsub_le (N j : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    (2 : ℝ) ^ (-(((j - N : ℕ) : ℝ) * θ)) ≤
      (2 : ℝ) ^ ((N : ℝ) * θ) * (2 : ℝ) ^ (-((j : ℝ) * θ)) := by
  rw [← Real.rpow_add two_pos]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
  have h1 : (j : ℝ) - (N : ℝ) ≤ ((j - N : ℕ) : ℝ) := by
    have hz : (j : ℤ) - (N : ℤ) ≤ ((j - N : ℕ) : ℤ) := by omega
    exact_mod_cast hz
  nlinarith

/-- Geometric partial-sum bound `∑_{i < j - N} 2 ^ (i * θ) ≤ (2 ^ θ - 1)⁻¹ * 2 ^ (j * θ)` for
`0 < θ`. -/
theorem sum_rpow_range_lt_le {θ : ℝ} (hθ : 0 < θ) (N j : ℕ) :
    ∑ i ∈ Finset.range (j - N), (2 : ℝ) ^ ((i : ℝ) * θ) ≤
      ((2 : ℝ) ^ θ - 1)⁻¹ * (2 : ℝ) ^ ((j : ℝ) * θ) := by
  have hr : (1 : ℝ) < (2 : ℝ) ^ θ := Real.one_lt_rpow one_lt_two hθ
  have hrew : (fun i : ℕ ↦ (2 : ℝ) ^ ((i : ℝ) * θ)) = fun i : ℕ ↦ ((2 : ℝ) ^ θ) ^ i := by
    ext i; rw [← Real.rpow_mul_natCast zero_le_two, mul_comm]
  rw [hrew]
  calc ∑ i ∈ Finset.range (j - N), ((2 : ℝ) ^ θ) ^ i
      ≤ ∑ i ∈ Finset.range j, ((2 : ℝ) ^ θ) ^ i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le j N))
          fun _ _ _ ↦ by positivity
    _ = (((2 : ℝ) ^ θ) ^ j - 1) / ((2 : ℝ) ^ θ - 1) := geom_sum_eq hr.ne' j
    _ ≤ ((2 : ℝ) ^ θ) ^ j / ((2 : ℝ) ^ θ - 1) :=
        div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) (sub_nonneg.2 hr.le)
    _ = ((2 : ℝ) ^ θ - 1)⁻¹ * (2 : ℝ) ^ ((j : ℝ) * θ) := by
        rw [div_eq_inv_mul, ← Real.rpow_mul_natCast zero_le_two, mul_comm (j : ℝ) θ, mul_comm]

/-- Expansion of `partialDeriv k (partialSumLt N (iteratedProd N f a b) j)` in terms of partial
sums of `FSeq` and products with `DFunc`. -/
theorem partialDeriv_partialSumLt_expand (N : ℕ) (α : ℕ → ℝ)
    {f : ℕ → ℕ → CoordinateSpace d → ℂ} {a b : ℕ} (hab : a + 1 < b)
    (hf_cd : ∀ i ∈ Finset.Ico a b, ∀ j : ℕ, ContDiff ℝ ∞ (f i j))
    (k : MultiIndex d) (j : ℕ) (x : CoordinateSpace d) :
    partialDeriv k (partialSumLt N (iteratedProd N f a b) j) x =
      ∑ i ∈ Finset.range (j - N), FSeq N f α a b k i x +
        ∑ m ∈ Finset.Ico (a + 1) b,
          ∑ k₁ ∈ (MultiIndex.iicFinset k).filter (fun k₁ ↦ (k₁.degree : ℝ) < alphaSum α a m),
            (MultiIndex.choose k k₁ : ℝ) •
              (DFunc N f α a m k₁ x *
                ∑ i ∈ Finset.range (j - N), FSeq N f α m b (k - k₁) i x) := by
  have hfn : partialSumLt N (iteratedProd N f a b) j =
      ∑ i ∈ Finset.range (j - N), iteratedProd N f a b i := by
    funext z; simp [partialSumLt_apply]
  rw [hfn, partialDeriv_sum (Finset.range (j - N)) k fun i _ ↦
    (contDiff_iteratedProd N hf_cd i).of_le (by exact_mod_cast le_top)]
  simp only [Finset.sum_apply]
  calc ∑ i ∈ Finset.range (j - N), partialDeriv k (iteratedProd N f a b i) x
      = ∑ i ∈ Finset.range (j - N), (FSeq N f α a b k i x +
          ∑ m ∈ Finset.Ico (a + 1) b,
            ∑ k₁ ∈ (MultiIndex.iicFinset k).filter
                (fun k₁ ↦ (k₁.degree : ℝ) < alphaSum α a m),
              (MultiIndex.choose k k₁ : ℝ) •
                (DFunc N f α a m k₁ x * FSeq N f α m b (k - k₁) i x)) :=
        Finset.sum_congr rfl fun i _ ↦ partialDeriv_iteratedProd_eq_FSeq_add N α hab hf_cd k i x
    _ = _ := by
        rw [Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
        simp_rw [← Finset.smul_sum, ← Finset.mul_sum]

/-- Uniform geometric decay of continuous terms `DSeq N f α a b k j` implies pointwise summability,
continuity of `DFunc N f α a b k`, and a uniform supremum bound. -/
theorem tsum_DSeq_continuous_and_bound (N : ℕ) (α : ℕ → ℝ)
    {f : ℕ → ℕ → CoordinateSpace d → ℂ} {a b : ℕ} {k : MultiIndex d}
    {M θ : ℝ} (hθ : 0 < θ)
    (hpt : ∀ (j : ℕ) (x : CoordinateSpace d),
      ‖DSeq N f α a b k j x‖ ≤ M * (2 : ℝ) ^ (-((j : ℝ) * θ)))
    (hcont : ∀ j : ℕ, Continuous (DSeq N f α a b k j)) :
    (∀ x : CoordinateSpace d, Summable (fun j : ℕ ↦ DSeq N f α a b k j x)) ∧
      Continuous (DFunc N f α a b k) ∧
      (∀ x : CoordinateSpace d, ‖DFunc N f α a b k x‖ ≤ (1 - (2 : ℝ) ^ (-θ))⁻¹ * M) := by
  have hrθ : (2 : ℝ) ^ (-θ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hθ)
  have hgeom : Summable (fun j : ℕ ↦ M * ((2 : ℝ) ^ (-θ)) ^ j) :=
    (summable_geometric_of_lt_one (by positivity) hrθ).mul_left M
  have hpt_bound (j : ℕ) (x : CoordinateSpace d) :
      ‖DSeq N f α a b k j x‖ ≤ M * ((2 : ℝ) ^ (-θ)) ^ j := by
    refine (hpt j x).trans_eq ?_
    rw [← Real.rpow_mul_natCast zero_le_two, mul_comm (-θ) (j : ℝ), mul_neg]
  have hsumm (x : CoordinateSpace d) : Summable (fun j : ℕ ↦ DSeq N f α a b k j x) :=
    (hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ hpt_bound j x)).of_norm
  have hcont_DF : Continuous (DFunc N f α a b k) :=
    continuous_tsum hcont hgeom fun j x ↦ hpt_bound j x
  have hDF_bound (x : CoordinateSpace d) :
      ‖DFunc N f α a b k x‖ ≤ (1 - (2 : ℝ) ^ (-θ))⁻¹ * M := by
    have hnsum : Summable (fun j : ℕ ↦ ‖DSeq N f α a b k j x‖) :=
      hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ hpt_bound j x)
    calc ‖∑' j : ℕ, DSeq N f α a b k j x‖
        ≤ ∑' j : ℕ, ‖DSeq N f α a b k j x‖ := norm_tsum_le_tsum_norm hnsum
      _ ≤ ∑' j : ℕ, M * ((2 : ℝ) ^ (-θ)) ^ j :=
          hnsum.tsum_le_tsum (fun j ↦ hpt_bound j x) hgeom
      _ = (1 - (2 : ℝ) ^ (-θ))⁻¹ * M := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hrθ, mul_comm]
  exact ⟨hsumm, hcont_DF, hDF_bound⟩

end ContinuityAndSeriesHelpers

end Papers.arxiv_2409_10817
