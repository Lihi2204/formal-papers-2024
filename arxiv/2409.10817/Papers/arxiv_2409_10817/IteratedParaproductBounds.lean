module

public import Papers.arxiv_2409_10817.FormalDerivativeAlgebra

/-!
# Quantitative Estimates for Iterated Paraproducts (`arXiv:2409.10817v1`, §2)

This module proves Lemmas 2.6 and 2.7 (`lem:D^kisBC` and `lmm3`) of Masato Hoshino's
*"A note on the Taylor estimates of iterated paraproducts"* (`arXiv:2409.10817v1`) for any
low-pass offset `N : ℕ`:

* `DFunc_continuous_and_bound`: for `|k| < alphaSum α a b`, `DSeq N f α a b k · x` is absolutely
  summable with geometric decay `2 ^ (-j θ)`, its sum `DFunc N f α a b k` is bounded and
  continuous, and `‖DFunc N f α a b k x‖ ≤ C * ∏_{i ∈ [a, b)} ‖f_i‖_{α_i}`.
* `CSeq_eq_explicit`: explicit tail/prefix representation `(2.5)` (`\eqref{eq:explicitC}`) for
  `CSeq`.
* `norm_CSeq_le`: sharp geometric estimate `‖CSeq N f α a b k j x‖ ≤ C * ∏_i ‖f_i‖_{α_i} *
  2 ^ (-j (α_{[a, b)} - |k|))` for every `k : MultiIndex d`.
* `DFunc_singleton_eq`: singleton identification `DFunc N f α a (a + 1) k = ∂^k (∑ f_a)`.
-/

public section

noncomputable section

open Distribution Filter FourierTransform MeasureTheory Metric ProbabilityTheory
open SchwartzMap TauCeti TemperedDistribution Topology
open scoped ContDiff ENNReal NNReal SchwartzMap

namespace Papers.arxiv_2409_10817

section MutualBounds

variable {d : ℕ}

private theorem iteratedParaproduct_bounds_induction (N : ℕ) {R α : ℕ → ℝ} {a₀ b₀ : ℕ}
    (hR : ∀ i ∈ Finset.Ico a₀ b₀, 0 < R i)
    (_hα : ∀ i ∈ Finset.Ico a₀ b₀, 0 < α i)
    (hNI : IsNonIntInterval α a₀ b₀) :
    ∀ len : ℕ, ∀ (a b : ℕ) (k : MultiIndex d), a₀ ≤ a → a < b → b ≤ b₀ → b - a - 1 = len →
      (∃ C_F : ℝ, 0 ≤ C_F ∧
        ∀ {f : ℕ → ℕ → CoordinateSpace d → ℂ},
          (∀ i ∈ Finset.Ico a b, IsDyadicBlockSeq (R i) (α i) ∞ ∞ (f i)) →
          ∀ (j : ℕ) (x : CoordinateSpace d),
            ‖FSeq N f α a b k j x‖ ≤
              C_F * (∏ i ∈ Finset.Ico a b, dyadicNorm (α i) ∞ ∞ (f i)) *
                (2 : ℝ) ^ (-((j : ℝ) * (alphaSum α a b - k.degree)))) ∧
      ((k.degree : ℝ) < alphaSum α a b →
        ∃ C_D θ : ℝ, 0 ≤ C_D ∧ 0 < θ ∧
          ∀ {f : ℕ → ℕ → CoordinateSpace d → ℂ},
            (∀ i ∈ Finset.Ico a b, IsDyadicBlockSeq (R i) (α i) ∞ ∞ (f i)) →
            (∀ (j : ℕ) (x : CoordinateSpace d),
              ‖DSeq N f α a b k j x‖ ≤
                C_D * (∏ i ∈ Finset.Ico a b, dyadicNorm (α i) ∞ ∞ (f i)) *
                  (2 : ℝ) ^ (-((j : ℝ) * θ))) ∧
            (∀ x : CoordinateSpace d, Summable (fun j : ℕ ↦ DSeq N f α a b k j x)) ∧
            Continuous (DFunc N f α a b k) ∧
            (∀ x : CoordinateSpace d,
              ‖DFunc N f α a b k x‖ ≤
                (1 - (2 : ℝ) ^ (-θ))⁻¹ * C_D *
                  (∏ i ∈ Finset.Ico a b, dyadicNorm (α i) ∞ ∞ (f i)))) ∧
      (∃ C_C : ℝ, 0 ≤ C_C ∧
        ∀ {f : ℕ → ℕ → CoordinateSpace d → ℂ},
          (∀ i ∈ Finset.Ico a b, IsDyadicBlockSeq (R i) (α i) ∞ ∞ (f i)) →
          ∀ (j : ℕ) (x : CoordinateSpace d),
            ((k.degree : ℝ) < alphaSum α a b →
              Summable (fun i : ℕ ↦ FSeq N f α a b k i x) ∧
              CSeq N f α a b k j x = - ∑' s : ℕ, FSeq N f α a b k ((j - N) + s) x) ∧
            (alphaSum α a b ≤ (k.degree : ℝ) →
              CSeq N f α a b k j x = ∑ i ∈ Finset.range (j - N), FSeq N f α a b k i x) ∧
            ‖CSeq N f α a b k j x‖ ≤
              C_C * (∏ i ∈ Finset.Ico a b, dyadicNorm (α i) ∞ ∞ (f i)) *
                (2 : ℝ) ^ (-((j : ℝ) * (alphaSum α a b - k.degree)))) := by
  intro len
  induction len using Nat.strong_induction_on with
  | ind len ih =>
    intro a b k ha0 hab hb0 hlen
    have hF_bd : ∃ C_F : ℝ, 0 ≤ C_F ∧
        ∀ {f : ℕ → ℕ → CoordinateSpace d → ℂ},
          (∀ i ∈ Finset.Ico a b, IsDyadicBlockSeq (R i) (α i) ∞ ∞ (f i)) →
          ∀ (j : ℕ) (x : CoordinateSpace d),
            ‖FSeq N f α a b k j x‖ ≤
              C_F * (∏ i ∈ Finset.Ico a b, dyadicNorm (α i) ∞ ∞ (f i)) *
                (2 : ℝ) ^ (-((j : ℝ) * (alphaSum α a b - k.degree))) := by
      by_cases hab2 : a + 1 < b
      · have hlt_prev : b - 1 - a - 1 < len := by omega
        choose C₁ hC₁0 hC₁ using fun k₁ : MultiIndex d ↦
          (ih (b - 1 - a - 1) hlt_prev a (b - 1) k₁ ha0 (by omega) (by omega) rfl).2.2
        let C_F : ℝ := ∑ k₁ ∈ MultiIndex.iicFinset k, (MultiIndex.choose k k₁ : ℝ) *
          (C₁ k₁ * (bernsteinConst d (k - k₁) * R (b - 1) ^ (k - k₁).degree))
        have hCF0 : 0 ≤ C_F := Finset.sum_nonneg fun k₁ _ ↦
          mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hC₁0 k₁)
            (mul_nonneg (bernsteinConst_nonneg d (k - k₁))
              (pow_nonneg (hR (b - 1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)).le _)))
        refine ⟨C_F, hCF0, fun {f} hf j x ↦ ?_⟩
        have hf_prev : ∀ i ∈ Finset.Ico a (b - 1), IsDyadicBlockSeq (R i) (α i) ∞ ∞ (f i) :=
          fun i hi ↦ hf i (Finset.mem_Ico.2 ⟨(Finset.mem_Ico.1 hi).1,
            by have := (Finset.mem_Ico.1 hi).2; omega⟩)
        have hlast := hf (b - 1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
        rw [FSeq_eq N f α hab2 k j x]
        refine (norm_sum_le _ _).trans ?_
        calc ∑ k₁ ∈ MultiIndex.iicFinset k,
              ‖(MultiIndex.choose k k₁ : ℝ) •
                (CSeq N f α a (b - 1) k₁ j x * partialDeriv (k - k₁) (f (b - 1) j) x)‖
            ≤ ∑ k₁ ∈ MultiIndex.iicFinset k, (MultiIndex.choose k k₁ : ℝ) *
                (C₁ k₁ * (bernsteinConst d (k - k₁) * R (b - 1) ^ (k - k₁).degree)) *
                  ((∏ i ∈ Finset.Ico a b, dyadicNorm (α i) ∞ ∞ (f i)) *
                    (2 : ℝ) ^ (-((j : ℝ) * (alphaSum α a b - k.degree)))) := by
              refine Finset.sum_le_sum fun k₁ hk₁ ↦ ?_
              have hk₁_le : k₁ ≤ k := MultiIndex.mem_iicFinset_iff.1 hk₁
              have hdeg : k.degree = k₁.degree + (k - k₁).degree := by
                have := congrArg MultiIndex.degree (MultiIndex.sub_add_cancel hk₁_le)
                rw [MultiIndex.degree_add] at this; omega
              have hC_k₁ := (hC₁ k₁ hf_prev j x).2.2
              have hpd := isDyadicBlockSeq_partialDerivSeq (k - k₁) hlast
              have hdf_le : ‖partialDeriv (k - k₁) (f (b - 1) j) x‖ ≤
                  (bernsteinConst d (k - k₁) * R (b - 1) ^ (k - k₁).degree) *
                    dyadicNorm (α (b - 1)) ∞ ∞ (f (b - 1)) *
                    (2 : ℝ) ^ (-((j : ℝ) * (α (b - 1) - (k - k₁).degree))) := by
                calc ‖partialDeriv (k - k₁) (f (b - 1) j) x‖
                    ≤ (2 : ℝ) ^ (-((j : ℝ) * (α (b - 1) - (k - k₁).degree))) *
                        dyadicNorm (α (b - 1) - (k - k₁).degree) ∞ ∞
                          (partialDerivSeq (k - k₁) (f (b - 1))) :=
                      norm_dyadicBlock_le hpd.1 j x
                  _ ≤ (2 : ℝ) ^ (-((j : ℝ) * (α (b - 1) - (k - k₁).degree))) *
                        (bernsteinConst d (k - k₁) * R (b - 1) ^ (k - k₁).degree *
                          dyadicNorm (α (b - 1)) ∞ ∞ (f (b - 1))) :=
                      mul_le_mul_of_nonneg_left hpd.2 (by positivity)
                  _ = _ := by ring
              have hexp : (2 : ℝ) ^ (-((j : ℝ) * (alphaSum α a (b - 1) - k₁.degree))) *
                    (2 : ℝ) ^ (-((j : ℝ) * (α (b - 1) - (k - k₁).degree))) =
                  (2 : ℝ) ^ (-((j : ℝ) * (alphaSum α a b - k.degree))) := by
                rw [← Real.rpow_add two_pos]
                congr 1
                have hsp : alphaSum α a (b - 1) + α (b - 1) = alphaSum α a b := by
                  rw [alphaSum_def, alphaSum_def,
                    ← Finset.sum_Ico_succ_top (by omega : a ≤ b - 1) α,
                    show b - 1 + 1 = b by omega]
                have hcast : (k.degree : ℝ) = (k₁.degree : ℝ) + ((k - k₁).degree : ℝ) := by
                  exact_mod_cast hdeg
                rw [← hsp, hcast]
                ring
              have hprod_eq : (∏ i ∈ Finset.Ico a (b - 1), dyadicNorm (α i) ∞ ∞ (f i)) *
                  dyadicNorm (α (b - 1)) ∞ ∞ (f (b - 1)) =
                  ∏ i ∈ Finset.Ico a b, dyadicNorm (α i) ∞ ∞ (f i) := by
                simpa [show b - 1 + 1 = b by omega] using
                  (Finset.prod_Ico_succ_top (by omega : a ≤ b - 1)
                    (f := fun i ↦ dyadicNorm (α i) ∞ ∞ (f i))).symm
              rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _), norm_mul]
              refine (mul_le_mul_of_nonneg_left (mul_le_mul hC_k₁ hdf_le (norm_nonneg _)
                (mul_nonneg (mul_nonneg (hC₁0 k₁)
                  (Finset.prod_nonneg fun _ _ ↦ dyadicNorm_nonneg _ _ _ _))
                  (by positivity))) (Nat.cast_nonneg _)).trans_eq ?_
              calc (MultiIndex.choose k k₁ : ℝ) *
                    ((C₁ k₁ * (∏ i ∈ Finset.Ico a (b - 1), dyadicNorm (α i) ∞ ∞ (f i)) *
                        (2 : ℝ) ^ (-((j : ℝ) * (alphaSum α a (b - 1) - k₁.degree)))) *
                      (bernsteinConst d (k - k₁) * R (b - 1) ^ (k - k₁).degree *
                        dyadicNorm (α (b - 1)) ∞ ∞ (f (b - 1)) *
                        (2 : ℝ) ^ (-((j : ℝ) * (α (b - 1) - (k - k₁).degree)))))
                  = (MultiIndex.choose k k₁ : ℝ) *
                      (C₁ k₁ * (bernsteinConst d (k - k₁) * R (b - 1) ^ (k - k₁).degree)) *
                      (((∏ i ∈ Finset.Ico a (b - 1), dyadicNorm (α i) ∞ ∞ (f i)) *
                          dyadicNorm (α (b - 1)) ∞ ∞ (f (b - 1))) *
                        ((2 : ℝ) ^ (-((j : ℝ) * (alphaSum α a (b - 1) - k₁.degree))) *
                          (2 : ℝ) ^ (-((j : ℝ) * (α (b - 1) - (k - k₁).degree))))) := by ring
                _ = _ := by rw [hprod_eq, hexp]
          _ = C_F * (∏ i ∈ Finset.Ico a b, dyadicNorm (α i) ∞ ∞ (f i)) *
                (2 : ℝ) ^ (-((j : ℝ) * (alphaSum α a b - k.degree))) := by
              rw [← Finset.sum_mul, mul_assoc]
      · have hba : b = a + 1 := by omega
        subst hba
        let C_F : ℝ := bernsteinConst d k * R a ^ k.degree
        have hCF0 : 0 ≤ C_F := mul_nonneg (bernsteinConst_nonneg d k)
          (pow_nonneg (hR a (Finset.mem_Ico.2 ⟨ha0, by omega⟩)).le _)
        refine ⟨C_F, hCF0, fun {f} hf j x ↦ ?_⟩
        have hfa := hf a (Finset.mem_Ico.2 ⟨le_rfl, Nat.lt_succ_self a⟩)
        have hpd := isDyadicBlockSeq_partialDerivSeq k hfa
        rw [FSeq_singleton, alphaSum_singleton]
        calc ‖partialDeriv k (f a j) x‖
            ≤ (2 : ℝ) ^ (-((j : ℝ) * (α a - k.degree))) *
                dyadicNorm (α a - k.degree) ∞ ∞ (partialDerivSeq k (f a)) :=
              norm_dyadicBlock_le hpd.1 j x
          _ ≤ (2 : ℝ) ^ (-((j : ℝ) * (α a - k.degree))) *
                (C_F * dyadicNorm (α a) ∞ ∞ (f a)) :=
              mul_le_mul_of_nonneg_left hpd.2 (by positivity)
          _ = C_F * (∏ i ∈ Finset.Ico a (a + 1), dyadicNorm (α i) ∞ ∞ (f i)) *
                (2 : ℝ) ^ (-((j : ℝ) * (α a - k.degree))) := by
              rw [Nat.Ico_succ_singleton, Finset.prod_singleton]; ring
    have hD_bd : (k.degree : ℝ) < alphaSum α a b →
        ∃ C_D θ : ℝ, 0 ≤ C_D ∧ 0 < θ ∧
          ∀ {f : ℕ → ℕ → CoordinateSpace d → ℂ},
            (∀ i ∈ Finset.Ico a b, IsDyadicBlockSeq (R i) (α i) ∞ ∞ (f i)) →
            (∀ (j : ℕ) (x : CoordinateSpace d),
              ‖DSeq N f α a b k j x‖ ≤
                C_D * (∏ i ∈ Finset.Ico a b, dyadicNorm (α i) ∞ ∞ (f i)) *
                  (2 : ℝ) ^ (-((j : ℝ) * θ))) ∧
            (∀ x : CoordinateSpace d, Summable (fun j : ℕ ↦ DSeq N f α a b k j x)) ∧
            Continuous (DFunc N f α a b k) ∧
            (∀ x : CoordinateSpace d,
              ‖DFunc N f α a b k x‖ ≤
                (1 - (2 : ℝ) ^ (-θ))⁻¹ * C_D *
                  (∏ i ∈ Finset.Ico a b, dyadicNorm (α i) ∞ ∞ (f i))) := by
      intro hk_lt
      obtain ⟨C_F, hCF0, hCF⟩ := hF_bd
      by_cases hab2 : a + 1 < b
      · let idx := (Finset.Ico (a + 1) b).sigma fun m ↦
          (MultiIndex.iicFinset k).filter (fun k₁ ↦
            (k₁.degree : ℝ) < alphaSum α a m ∧ ((k - k₁).degree : ℝ) < alphaSum α m b)
        have hF_right (z : Sigma fun m : ℕ ↦ MultiIndex d) (hz : z ∈ idx) :
            ∃ C_m : ℝ, 0 ≤ C_m ∧
              ∀ {f : ℕ → ℕ → CoordinateSpace d → ℂ},
                (∀ i ∈ Finset.Ico z.1 b, IsDyadicBlockSeq (R i) (α i) ∞ ∞ (f i)) →
                ∀ (j : ℕ) (x : CoordinateSpace d),
                  ‖FSeq N f α z.1 b (k - z.2) j x‖ ≤
                    C_m * (∏ i ∈ Finset.Ico z.1 b, dyadicNorm (α i) ∞ ∞ (f i)) *
                      (2 : ℝ) ^ (-((j : ℝ) * (alphaSum α z.1 b - (k - z.2).degree))) := by
          rcases z with ⟨m, k₁⟩
          have hm := Finset.mem_Ico.1 (Finset.mem_sigma.1 hz).1
          dsimp only at hm
          have hlt_r : b - m - 1 < len := by omega
          exact (ih (b - m - 1) hlt_r m b (k - k₁) (by omega) hm.2 hb0 rfl).1
        have hD_left (z : Sigma fun m : ℕ ↦ MultiIndex d) (hz : z ∈ idx) :
            ∃ K_m : ℝ, 0 ≤ K_m ∧
              ∀ {f : ℕ → ℕ → CoordinateSpace d → ℂ},
                (∀ i ∈ Finset.Ico a z.1, IsDyadicBlockSeq (R i) (α i) ∞ ∞ (f i)) →
                Continuous (DFunc N f α a z.1 z.2) ∧
                ∀ x : CoordinateSpace d,
                  ‖DFunc N f α a z.1 z.2 x‖ ≤
                    K_m * (∏ i ∈ Finset.Ico a z.1, dyadicNorm (α i) ∞ ∞ (f i)) := by
          rcases z with ⟨m, k₁⟩
          have hz' := Finset.mem_sigma.1 hz
          have hm := Finset.mem_Ico.1 hz'.1
          dsimp only at hm
          have hk₁ := (Finset.mem_filter.1 hz'.2).2.1
          have hlt_l : m - a - 1 < len := by omega
          obtain ⟨C_D1, θ₁, hCD1, hθ1, h1⟩ :=
            (ih (m - a - 1) hlt_l a m k₁ ha0 hm.1 (by omega) rfl).2.1 hk₁
          have hr1 : (2 : ℝ) ^ (-θ₁) < 1 :=
            Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hθ1)
          refine ⟨(1 - (2 : ℝ) ^ (-θ₁))⁻¹ * C_D1,
            mul_nonneg (inv_nonneg.2 (sub_nonneg.2 hr1.le)) hCD1, fun {f} hf ↦ ?_⟩
          have hres := h1 hf
          exact ⟨hres.2.2.1, hres.2.2.2⟩
        choose C_m hCm0 hCm using hF_right
        choose K_m hKm0 hKm using hD_left
        let θ : ℝ := min (alphaSum α a b - k.degree)
          (Finset.inf' (insert ⟨a + 1, 0⟩ idx) (Finset.insert_nonempty _ _)
            fun z ↦ if z ∈ idx then alphaSum α z.1 b - (k - z.2).degree
              else alphaSum α a b - k.degree)
        have hθ_pos : 0 < θ := by
          refine lt_min (sub_pos.2 hk_lt) ?_
          rw [Finset.lt_inf'_iff]
          intro z _
          by_cases hz : z ∈ idx
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hz)]
            have hz' := Finset.mem_sigma.1 hz
            exact sub_pos.2 (Finset.mem_filter.1 hz'.2).2.2
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hz)]
            exact sub_pos.2 hk_lt
        have hθ_main : θ ≤ alphaSum α a b - k.degree := min_le_left _ _
        have hθ_sub (z : Sigma fun m : ℕ ↦ MultiIndex d) (hz : z ∈ idx) :
            θ ≤ alphaSum α z.1 b - (k - z.2).degree := by
          refine (min_le_right _ _).trans ?_
          have h1 := Finset.inf'_le (s := insert ⟨a + 1, 0⟩ idx) (f := fun z ↦ if z ∈ idx then
            alphaSum α z.1 b - (k - z.2).degree else alphaSum α a b - k.degree)
            (Finset.mem_insert_of_mem hz)
          rw [ite_eq_left_of_eq_true _ _ (eq_true hz)] at h1
          exact h1
        let C_D : ℝ := C_F + ∑ z ∈ idx.attach,
          (MultiIndex.choose k z.1.2 : ℝ) * (K_m z.1 z.2 * C_m z.1 z.2)
        have hCD0 : 0 ≤ C_D := add_nonneg hCF0 (Finset.sum_nonneg fun z _ ↦
          mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hKm0 z.1 z.2) (hCm0 z.1 z.2)))
        refine ⟨C_D, θ, hCD0, hθ_pos, fun {f} hf ↦ ?_⟩
        have hf_cd : ∀ i ∈ Finset.Ico a b, ∀ j : ℕ, ContDiff ℝ ∞ (f i j) := fun i hi j ↦
          (hf i hi).2.1 j
        have hD_pt (j : ℕ) (x : CoordinateSpace d) :
            ‖DSeq N f α a b k j x‖ ≤
              C_D * (∏ i ∈ Finset.Ico a b, dyadicNorm (α i) ∞ ∞ (f i)) *
                (2 : ℝ) ^ (-((j : ℝ) * θ)) := by
          rw [DSeq_eq_FSeq_add_binary N α hab2 hf_cd k j x]
          refine (norm_add_le _ _).trans ?_
          have hF_term : ‖FSeq N f α a b k j x‖ ≤
              C_F * (∏ i ∈ Finset.Ico a b, dyadicNorm (α i) ∞ ∞ (f i)) *
                (2 : ℝ) ^ (-((j : ℝ) * θ)) := by
            refine (hCF hf j x).trans ?_
            have h2le : (2 : ℝ) ^ (-((j : ℝ) * (alphaSum α a b - k.degree))) ≤
                (2 : ℝ) ^ (-((j : ℝ) * θ)) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)
            exact mul_le_mul_of_nonneg_left h2le
              (mul_nonneg hCF0 (Finset.prod_nonneg fun _ _ ↦ dyadicNorm_nonneg _ _ _ _))
          have hsum_term : ‖∑ m ∈ Finset.Ico (a + 1) b,
              ∑ k₁ ∈ (MultiIndex.iicFinset k).filter (fun k₁ ↦
                  (k₁.degree : ℝ) < alphaSum α a m ∧
                    ((k - k₁).degree : ℝ) < alphaSum α m b),
                (MultiIndex.choose k k₁ : ℝ) •
                  (DFunc N f α a m k₁ x * FSeq N f α m b (k - k₁) j x)‖ ≤
              (∑ z ∈ idx.attach, (MultiIndex.choose k z.1.2 : ℝ) * (K_m z.1 z.2 * C_m z.1 z.2)) *
                (∏ i ∈ Finset.Ico a b, dyadicNorm (α i) ∞ ∞ (f i)) *
                (2 : ℝ) ^ (-((j : ℝ) * θ)) := by
            rw [Finset.sum_sigma', ← Finset.sum_attach idx]
            refine (norm_sum_le _ _).trans ?_
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_le_sum fun z _ ↦ ?_
            rcases z with ⟨⟨m, k₁⟩, hz⟩
            dsimp only
            have hz' := Finset.mem_sigma.1 hz
            have hm := Finset.mem_Ico.1 hz'.1
            dsimp only at hm
            have hf_l : ∀ i ∈ Finset.Ico a m, IsDyadicBlockSeq (R i) (α i) ∞ ∞ (f i) :=
              fun i hi ↦ hf i (Finset.Ico_subset_Ico_right (by omega) hi)
            have hf_r : ∀ i ∈ Finset.Ico m b, IsDyadicBlockSeq (R i) (α i) ∞ ∞ (f i) :=
              fun i hi ↦ hf i (Finset.Ico_subset_Ico_left (by omega) hi)
            have hl := (hKm ⟨m, k₁⟩ hz hf_l).2 x
            have hr := hCm ⟨m, k₁⟩ hz hf_r j x
            dsimp only at hl hr
            have hprod_eq : (∏ i ∈ Finset.Ico a m, dyadicNorm (α i) ∞ ∞ (f i)) *
                (∏ i ∈ Finset.Ico m b, dyadicNorm (α i) ∞ ∞ (f i)) =
                ∏ i ∈ Finset.Ico a b, dyadicNorm (α i) ∞ ∞ (f i) :=
              Finset.prod_Ico_consecutive (fun i ↦ dyadicNorm (α i) ∞ ∞ (f i))
                (by omega) (by omega)
            have h2le : (2 : ℝ) ^ (-((j : ℝ) * (alphaSum α m b - (k - k₁).degree))) ≤
                (2 : ℝ) ^ (-((j : ℝ) * θ)) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two
                (by nlinarith [hθ_sub ⟨m, k₁⟩ hz])
            rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _), norm_mul]
            refine (mul_le_mul_of_nonneg_left (mul_le_mul hl hr (norm_nonneg _)
              (mul_nonneg (hKm0 ⟨m, k₁⟩ hz)
                (Finset.prod_nonneg fun _ _ ↦ dyadicNorm_nonneg _ _ _ _)))
              (Nat.cast_nonneg _)).trans ?_
            calc (MultiIndex.choose k k₁ : ℝ) *
                  ((K_m ⟨m, k₁⟩ hz * ∏ i ∈ Finset.Ico a m, dyadicNorm (α i) ∞ ∞ (f i)) *
                    ((C_m ⟨m, k₁⟩ hz * ∏ i ∈ Finset.Ico m b, dyadicNorm (α i) ∞ ∞ (f i)) *
                      (2 : ℝ) ^ (-((j : ℝ) * (alphaSum α m b - (k - k₁).degree)))))
                = (MultiIndex.choose k k₁ : ℝ) * (K_m ⟨m, k₁⟩ hz * C_m ⟨m, k₁⟩ hz) *
                    ((∏ i ∈ Finset.Ico a m, dyadicNorm (α i) ∞ ∞ (f i)) *
                      (∏ i ∈ Finset.Ico m b, dyadicNorm (α i) ∞ ∞ (f i))) *
                    (2 : ℝ) ^ (-((j : ℝ) * (alphaSum α m b - (k - k₁).degree))) := by ring
              _ = (MultiIndex.choose k k₁ : ℝ) * (K_m ⟨m, k₁⟩ hz * C_m ⟨m, k₁⟩ hz) *
                    (∏ i ∈ Finset.Ico a b, dyadicNorm (α i) ∞ ∞ (f i)) *
                    (2 : ℝ) ^ (-((j : ℝ) * (alphaSum α m b - (k - k₁).degree))) := by
                  rw [hprod_eq]
              _ ≤ _ := mul_le_mul_of_nonneg_left h2le
                  (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
                    (mul_nonneg (hKm0 ⟨m, k₁⟩ hz) (hCm0 ⟨m, k₁⟩ hz)))
                    (Finset.prod_nonneg fun _ _ ↦ dyadicNorm_nonneg _ _ _ _))
          exact (add_le_add hF_term hsum_term).trans_eq (by dsimp only [C_D]; ring)
        have hDF_cont_left : ∀ a' b' k', a ≤ a' → a' < b' → b' ≤ b → b' - a' - 1 < b - a - 1 →
            (k'.degree : ℝ) < alphaSum α a' b' → Continuous (DFunc N f α a' b' k') := by
          intro a' b' k' ha' hab' hb' hlen' hk'
          obtain ⟨C', θ', _, _, h'⟩ :=
            (ih (b' - a' - 1) (by omega) a' b' k' (by omega) hab' (by omega) rfl).2.1 hk'
          exact (h' fun i hi ↦ hf i (Finset.Ico_subset_Ico ha' hb' hi)).2.2.1
        have hcont_terms (j : ℕ) : Continuous (DSeq N f α a b k j) :=
          continuous_DSeq N α hf_cd hDF_cont_left len a b k j le_rfl hab le_rfl hlen
            (by omega)
        obtain ⟨hsumm, hcont_DF, hDF_bound⟩ :=
          tsum_DSeq_continuous_and_bound N α hθ_pos hD_pt hcont_terms
        exact ⟨hD_pt, hsumm, hcont_DF, fun x ↦ (hDF_bound x).trans_eq (by ring)⟩
      · have hba : b = a + 1 := by omega
        subst hba
        let θ : ℝ := alphaSum α a (a + 1) - k.degree
        have hθ_pos : 0 < θ := sub_pos.2 hk_lt
        refine ⟨C_F, θ, hCF0, hθ_pos, fun {f} hf ↦ ?_⟩
        have hD_pt (j : ℕ) (x : CoordinateSpace d) :
            ‖DSeq N f α a (a + 1) k j x‖ ≤
              C_F * (∏ i ∈ Finset.Ico a (a + 1), dyadicNorm (α i) ∞ ∞ (f i)) *
                (2 : ℝ) ^ (-((j : ℝ) * θ)) := by
          rw [DSeq_singleton, ← FSeq_singleton N f α a k j x]
          exact hCF hf j x
        have hcont_terms (j : ℕ) : Continuous (DSeq N f α a (a + 1) k j) := by
          have ha := hf a (Finset.mem_Ico.2 ⟨le_rfl, Nat.lt_succ_self a⟩)
          have hfn : DSeq N f α a (a + 1) k j = partialDeriv k (f a j) :=
            funext fun x ↦ DSeq_singleton N f α a k j x
          rw [hfn]
          exact (contDiff_partialDeriv (ha.2.1 j) k).continuous
        obtain ⟨hsumm, hcont_DF, hDF_bound⟩ :=
          tsum_DSeq_continuous_and_bound N α hθ_pos hD_pt hcont_terms
        exact ⟨hD_pt, hsumm, hcont_DF, fun x ↦ (hDF_bound x).trans_eq (by ring)⟩
    obtain ⟨C_F, hCF0, hCF⟩ := hF_bd
    let C_lt_const : ℝ := if (k.degree : ℝ) < alphaSum α a b then
      (2 : ℝ) ^ ((N : ℝ) * (alphaSum α a b - k.degree)) *
        (1 - (2 : ℝ) ^ (-(alphaSum α a b - k.degree)))⁻¹ * C_F
      else 0
    let C_ge_const : ℝ := if alphaSum α a b ≤ (k.degree : ℝ) then
      ((2 : ℝ) ^ ((k.degree : ℝ) - alphaSum α a b) - 1)⁻¹ * C_F
      else 0
    let C_C : ℝ := max C_lt_const C_ge_const
    have hCC0 : 0 ≤ C_C := by
      dsimp only [C_C, C_lt_const, C_ge_const]
      rcases lt_or_ge (k.degree : ℝ) (alphaSum α a b) with hlt | hge
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
        have hr : (2 : ℝ) ^ (-(alphaSum α a b - k.degree)) < 1 :=
          Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos (sub_pos.2 hlt))
        exact le_max_of_le_left (mul_nonneg (mul_nonneg (by positivity)
          (inv_nonneg.2 (sub_nonneg.2 hr.le))) hCF0)
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hge)]
        have hne := hNI a b ha0 hab hb0 k.degree
        have hlt : alphaSum α a b < (k.degree : ℝ) := lt_of_le_of_ne hge hne
        have hr : (1 : ℝ) < (2 : ℝ) ^ ((k.degree : ℝ) - alphaSum α a b) :=
          Real.one_lt_rpow one_lt_two (sub_pos.2 hlt)
        exact le_max_of_le_right (mul_nonneg (inv_nonneg.2 (sub_nonneg.2 hr.le)) hCF0)
    refine ⟨⟨C_F, hCF0, hCF⟩, hD_bd, C_C, hCC0, fun {f} hf j x ↦ ?_⟩
    have hf_cd : ∀ i ∈ Finset.Ico a b, ∀ j', ContDiff ℝ ∞ (f i j') := fun i hi j' ↦
      (hf i hi).2.1 j'
    have hC_lt (hk_lt : (k.degree : ℝ) < alphaSum α a b) :
        Summable (fun i : ℕ ↦ FSeq N f α a b k i x) ∧
        CSeq N f α a b k j x = - ∑' s : ℕ, FSeq N f α a b k ((j - N) + s) x := by
      have hk_pos : 0 < alphaSum α a b - k.degree := sub_pos.2 hk_lt
      have hr : (2 : ℝ) ^ (-(alphaSum α a b - k.degree)) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hk_pos)
      have hsumm_F : Summable (fun i : ℕ ↦ FSeq N f α a b k i x) := by
        refine ((summable_geometric_of_lt_one (by positivity) hr).mul_left
          (C_F * ∏ i ∈ Finset.Ico a b, dyadicNorm (α i) ∞ ∞ (f i))).of_norm_bounded fun i ↦ ?_
        refine (hCF hf i x).trans_eq ?_
        rw [← Real.rpow_mul_natCast zero_le_two, mul_comm (-(alphaSum α a b - k.degree)) (i : ℝ),
          mul_neg]
      refine ⟨hsumm_F, ?_⟩
      by_cases hab2 : a + 1 < b
      · have hF_sub_summ : ∀ m ∈ Finset.Ico (a + 1) b,
            ∀ k₁ ∈ (MultiIndex.iicFinset k).filter (fun k₁ ↦
                (k₁.degree : ℝ) < alphaSum α a m ∧ ((k - k₁).degree : ℝ) < alphaSum α m b),
              Summable (fun i : ℕ ↦ FSeq N f α m b (k - k₁) i x) := by
          intro m hm k₁ hk₁
          have hm' := Finset.mem_Ico.1 hm
          have hlt_m : b - m - 1 < len := by omega
          have hf_r : ∀ i ∈ Finset.Ico m b, IsDyadicBlockSeq (R i) (α i) ∞ ∞ (f i) :=
            fun i hi ↦ hf i (Finset.Ico_subset_Ico_left (by omega) hi)
          exact ((ih (b - m - 1) hlt_m m b (k - k₁) (by omega) hm'.2 hb0 rfl).2.2.choose_spec.2
            hf_r 0 x).1 (Finset.mem_filter.1 hk₁).2.2 |>.1
        have hDF_tsum : DFunc N f α a b k x = (∑' i : ℕ, FSeq N f α a b k i x) +
            ∑ m ∈ Finset.Ico (a + 1) b,
              ∑ k₁ ∈ (MultiIndex.iicFinset k).filter (fun k₁ ↦
                  (k₁.degree : ℝ) < alphaSum α a m ∧ ((k - k₁).degree : ℝ) < alphaSum α m b),
                (MultiIndex.choose k k₁ : ℝ) •
                  (DFunc N f α a m k₁ x * ∑' i : ℕ, FSeq N f α m b (k - k₁) i x) := by
          have hbin_fun : (fun i : ℕ ↦ DSeq N f α a b k i x) = fun i : ℕ ↦
              FSeq N f α a b k i x +
                ∑ m ∈ Finset.Ico (a + 1) b,
                  ∑ k₁ ∈ (MultiIndex.iicFinset k).filter (fun k₁ ↦
                      (k₁.degree : ℝ) < alphaSum α a m ∧ ((k - k₁).degree : ℝ) < alphaSum α m b),
                    (MultiIndex.choose k k₁ : ℝ) •
                      (DFunc N f α a m k₁ x * FSeq N f α m b (k - k₁) i x) :=
            funext fun i ↦ DSeq_eq_FSeq_add_binary N α hab2 hf_cd k i x
          rw [DFunc_def, hbin_fun]
          have hsumm_pair : Summable (fun i : ℕ ↦
              ∑ m ∈ Finset.Ico (a + 1) b,
                ∑ k₁ ∈ (MultiIndex.iicFinset k).filter (fun k₁ ↦
                    (k₁.degree : ℝ) < alphaSum α a m ∧ ((k - k₁).degree : ℝ) < alphaSum α m b),
                  (MultiIndex.choose k k₁ : ℝ) •
                    (DFunc N f α a m k₁ x * FSeq N f α m b (k - k₁) i x)) := by
            refine summable_sum fun m hm ↦ summable_sum fun k₁ hk₁ ↦ ?_
            exact ((hF_sub_summ m hm k₁ hk₁).mul_left _).const_smul _
          rw [hsumm_F.tsum_add hsumm_pair]
          congr 1
          rw [Summable.tsum_finsetSum (fun m hm ↦ summable_sum fun k₁ hk₁ ↦
            ((hF_sub_summ m hm k₁ hk₁).mul_left _).const_smul _)]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          rw [Summable.tsum_finsetSum (fun k₁ hk₁ ↦
            ((hF_sub_summ m hm k₁ hk₁).mul_left _).const_smul _)]
          refine Finset.sum_congr rfl fun k₁ hk₁ ↦ ?_
          have h1 := ((hF_sub_summ m hm k₁ hk₁).mul_left (DFunc N f α a m k₁ x)).hasSum.const_smul
            (MultiIndex.choose k k₁ : ℝ)
          rw [h1.tsum_eq]
          congr 1
          exact (((hF_sub_summ m hm k₁ hk₁).hasSum.mul_left (DFunc N f α a m k₁ x)).tsum_eq)
        have hC_sub_eq : ∀ m ∈ Finset.Ico (a + 1) b,
            ∀ k₁ ∈ (MultiIndex.iicFinset k).filter (fun k₁ ↦ (k₁.degree : ℝ) < alphaSum α a m),
              ∑ i ∈ Finset.range (j - N), FSeq N f α m b (k - k₁) i x -
                CSeq N f α m b (k - k₁) j x =
              if ((k - k₁).degree : ℝ) < alphaSum α m b then
                ∑' i : ℕ, FSeq N f α m b (k - k₁) i x else 0 := by
          intro m hm k₁ _
          have hm' := Finset.mem_Ico.1 hm
          have hlt_m : b - m - 1 < len := by omega
          have hf_r : ∀ i ∈ Finset.Ico m b, IsDyadicBlockSeq (R i) (α i) ∞ ∞ (f i) :=
            fun i hi ↦ hf i (Finset.Ico_subset_Ico_left (by omega) hi)
          have hC_ih :=
            (ih (b - m - 1) hlt_m m b (k - k₁) (by omega) hm'.2 hb0 rfl).2.2.choose_spec.2
              hf_r j x
          split_ifs with hk2
          · obtain ⟨hs, hval⟩ := hC_ih.1 hk2
            rw [hval, sub_neg_eq_add]
            simpa [Nat.add_comm] using hs.sum_add_tsum_nat_add (j - N)
          · rw [hC_ih.2.1 (not_lt.1 hk2), sub_self]
        rw [CSeq_eq N f α hab k j x, ite_eq_left_of_eq_true _ _ (eq_true hk_lt),
          partialDeriv_partialSumLt_expand N α hab2 hf_cd k j x]
        have hcancel_sum : ∑ m ∈ Finset.Ico (a + 1) b,
            ∑ k₁ ∈ (MultiIndex.iicFinset k).filter (fun k₁ ↦ (k₁.degree : ℝ) < alphaSum α a m),
              (MultiIndex.choose k k₁ : ℝ) •
                (DFunc N f α a m k₁ x * ∑ i ∈ Finset.range (j - N), FSeq N f α m b (k - k₁) i x) -
            ∑ m ∈ Finset.Ico (a + 1) b,
              ∑ k₁ ∈ (MultiIndex.iicFinset k).filter (fun k₁ ↦ (k₁.degree : ℝ) < alphaSum α a m),
                (MultiIndex.choose k k₁ : ℝ) •
                  (DFunc N f α a m k₁ x * CSeq N f α m b (k - k₁) j x) =
            ∑ m ∈ Finset.Ico (a + 1) b,
              ∑ k₁ ∈ (MultiIndex.iicFinset k).filter (fun k₁ ↦
                  (k₁.degree : ℝ) < alphaSum α a m ∧
                    ((k - k₁).degree : ℝ) < alphaSum α m b),
                (MultiIndex.choose k k₁ : ℝ) •
                  (DFunc N f α a m k₁ x * ∑' i : ℕ, FSeq N f α m b (k - k₁) i x) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          rw [← Finset.sum_sub_distrib]
          calc ∑ k₁ ∈ (MultiIndex.iicFinset k).filter (fun k₁ ↦ (k₁.degree : ℝ) < alphaSum α a m),
                ((MultiIndex.choose k k₁ : ℝ) •
                    (DFunc N f α a m k₁ x *
                      ∑ i ∈ Finset.range (j - N), FSeq N f α m b (k - k₁) i x) -
                  (MultiIndex.choose k k₁ : ℝ) •
                    (DFunc N f α a m k₁ x * CSeq N f α m b (k - k₁) j x))
              = ∑ k₁ ∈ (MultiIndex.iicFinset k).filter (fun k₁ ↦ (k₁.degree : ℝ) < alphaSum α a m),
                  if ((k - k₁).degree : ℝ) < alphaSum α m b then
                    (MultiIndex.choose k k₁ : ℝ) •
                      (DFunc N f α a m k₁ x * ∑' i : ℕ, FSeq N f α m b (k - k₁) i x)
                  else 0 := by
                refine Finset.sum_congr rfl fun k₁ hk₁ ↦ ?_
                rw [← smul_sub, ← mul_sub, hC_sub_eq m hm k₁ hk₁]
                split_ifs <;> simp
            _ = _ := by
                rw [← Finset.sum_filter, Finset.filter_filter]
        have htsum_split : ∑ i ∈ Finset.range (j - N), FSeq N f α a b k i x -
            ∑' i : ℕ, FSeq N f α a b k i x =
            - ∑' s : ℕ, FSeq N f α a b k ((j - N) + s) x := by
          have h := hsumm_F.sum_add_tsum_nat_add (j - N)
          simp_rw [Nat.add_comm (j - N)]
          rw [← h]
          ring
        calc (∑ i ∈ Finset.range (j - N), FSeq N f α a b k i x +
                ∑ m ∈ Finset.Ico (a + 1) b,
                  ∑ k₁ ∈ (MultiIndex.iicFinset k).filter
                      (fun k₁ ↦ (k₁.degree : ℝ) < alphaSum α a m),
                    (MultiIndex.choose k k₁ : ℝ) •
                      (DFunc N f α a m k₁ x *
                        ∑ i ∈ Finset.range (j - N), FSeq N f α m b (k - k₁) i x)) -
              DFunc N f α a b k x -
              ∑ m ∈ Finset.Ico (a + 1) b,
                ∑ k₁ ∈ (MultiIndex.iicFinset k).filter
                    (fun k₁ ↦ (k₁.degree : ℝ) < alphaSum α a m),
                  (MultiIndex.choose k k₁ : ℝ) •
                    (DFunc N f α a m k₁ x * CSeq N f α m b (k - k₁) j x)
            = (∑ i ∈ Finset.range (j - N), FSeq N f α a b k i x -
                ∑' i : ℕ, FSeq N f α a b k i x) +
                ((∑ m ∈ Finset.Ico (a + 1) b,
                    ∑ k₁ ∈ (MultiIndex.iicFinset k).filter
                        (fun k₁ ↦ (k₁.degree : ℝ) < alphaSum α a m),
                      (MultiIndex.choose k k₁ : ℝ) •
                        (DFunc N f α a m k₁ x *
                          ∑ i ∈ Finset.range (j - N), FSeq N f α m b (k - k₁) i x) -
                    ∑ m ∈ Finset.Ico (a + 1) b,
                      ∑ k₁ ∈ (MultiIndex.iicFinset k).filter
                          (fun k₁ ↦ (k₁.degree : ℝ) < alphaSum α a m),
                        (MultiIndex.choose k k₁ : ℝ) •
                          (DFunc N f α a m k₁ x * CSeq N f α m b (k - k₁) j x)) -
                  ∑ m ∈ Finset.Ico (a + 1) b,
                    ∑ k₁ ∈ (MultiIndex.iicFinset k).filter (fun k₁ ↦
                        (k₁.degree : ℝ) < alphaSum α a m ∧
                          ((k - k₁).degree : ℝ) < alphaSum α m b),
                      (MultiIndex.choose k k₁ : ℝ) •
                        (DFunc N f α a m k₁ x * ∑' i : ℕ, FSeq N f α m b (k - k₁) i x)) := by
              rw [hDF_tsum]; ring
          _ = - ∑' s : ℕ, FSeq N f α a b k ((j - N) + s) x := by
              rw [hcancel_sum, sub_self, add_zero, htsum_split]
      · have hba : b = a + 1 := by omega
        subst hba
        rw [CSeq_eq N f α hab k j x, ite_eq_left_of_eq_true _ _ (eq_true hk_lt),
          Finset.Ico_self, Finset.sum_empty, sub_zero]
        have hpd_sum : partialDeriv k (partialSumLt N (iteratedProd N f a (a + 1)) j) x =
            ∑ i ∈ Finset.range (j - N), FSeq N f α a (a + 1) k i x := by
          have hfn : partialSumLt N (iteratedProd N f a (a + 1)) j =
              ∑ i ∈ Finset.range (j - N), f a i := by
            funext z; simp [partialSumLt_apply]
          rw [hfn, partialDeriv_sum (Finset.range (j - N)) k fun i _ ↦
            ((hf a (Finset.mem_Ico.2 ⟨le_rfl, Nat.lt_succ_self a⟩)).2.1 i).of_le
              (by exact_mod_cast le_top)]
          simp [FSeq_singleton]
        have hDF_eq : DFunc N f α a (a + 1) k x = ∑' i : ℕ, FSeq N f α a (a + 1) k i x := by
          refine tsum_congr fun i ↦ ?_
          rw [DSeq_singleton, FSeq_singleton]
        rw [hpd_sum, hDF_eq]
        have h := hsumm_F.sum_add_tsum_nat_add (j - N)
        simp_rw [Nat.add_comm (j - N)]
        rw [← h]
        ring
    have hC_ge (hk_ge : alphaSum α a b ≤ (k.degree : ℝ)) :
        CSeq N f α a b k j x = ∑ i ∈ Finset.range (j - N), FSeq N f α a b k i x := by
      rw [CSeq_eq N f α hab k j x,
        ite_eq_right_of_eq_false _ _ (eq_false (not_lt.2 hk_ge)), sub_zero]
      by_cases hab2 : a + 1 < b
      · rw [partialDeriv_partialSumLt_expand N α hab2 hf_cd k j x]
        have hC_sub_eq : ∑ m ∈ Finset.Ico (a + 1) b,
            ∑ k₁ ∈ (MultiIndex.iicFinset k).filter (fun k₁ ↦ (k₁.degree : ℝ) < alphaSum α a m),
              (MultiIndex.choose k k₁ : ℝ) •
                (DFunc N f α a m k₁ x * CSeq N f α m b (k - k₁) j x) =
            ∑ m ∈ Finset.Ico (a + 1) b,
              ∑ k₁ ∈ (MultiIndex.iicFinset k).filter (fun k₁ ↦ (k₁.degree : ℝ) < alphaSum α a m),
                (MultiIndex.choose k k₁ : ℝ) •
                  (DFunc N f α a m k₁ x *
                    ∑ i ∈ Finset.range (j - N), FSeq N f α m b (k - k₁) i x) := by
          refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun k₁ hk₁ ↦ ?_
          have hm' := Finset.mem_Ico.1 hm
          have hk₁_le : k₁ ≤ k := MultiIndex.mem_iicFinset_iff.1 (Finset.mem_filter.1 hk₁).1
          have hk_deg : k.degree = k₁.degree + (k - k₁).degree := by
            have := congrArg MultiIndex.degree (MultiIndex.sub_add_cancel hk₁_le)
            rw [MultiIndex.degree_add] at this; omega
          have hsp := alphaSum_split α (by omega : a ≤ m) (by omega : m ≤ b)
          have hlt1 : (k₁.degree : ℝ) < alphaSum α a m := (Finset.mem_filter.1 hk₁).2
          have hcast : (k.degree : ℝ) = (k₁.degree : ℝ) + ((k - k₁).degree : ℝ) := by
            exact_mod_cast hk_deg
          have hk₂_ge : alphaSum α m b ≤ ((k - k₁).degree : ℝ) := by linarith
          have hlt_m : b - m - 1 < len := by omega
          have hf_r : ∀ i ∈ Finset.Ico m b, IsDyadicBlockSeq (R i) (α i) ∞ ∞ (f i) :=
            fun i hi ↦ hf i (Finset.Ico_subset_Ico_left (by omega) hi)
          have hC_ih :=
            ((ih (b - m - 1) hlt_m m b (k - k₁) (by omega) hm'.2 hb0 rfl).2.2.choose_spec.2
              hf_r j x).2.1 hk₂_ge
          rw [hC_ih]
        rw [hC_sub_eq, add_sub_cancel_right]
      · have hba : b = a + 1 := by omega
        subst hba
        have hfn : partialSumLt N (iteratedProd N f a (a + 1)) j =
            ∑ i ∈ Finset.range (j - N), f a i := by
          funext z; simp [partialSumLt_apply]
        rw [hfn, partialDeriv_sum (Finset.range (j - N)) k fun i _ ↦
          ((hf a (Finset.mem_Ico.2 ⟨le_rfl, Nat.lt_succ_self a⟩)).2.1 i).of_le
            (by exact_mod_cast le_top)]
        simp [FSeq_singleton]
    have hC_bd : ‖CSeq N f α a b k j x‖ ≤
        C_C * (∏ i ∈ Finset.Ico a b, dyadicNorm (α i) ∞ ∞ (f i)) *
          (2 : ℝ) ^ (-((j : ℝ) * (alphaSum α a b - k.degree))) := by
      rcases lt_or_ge (k.degree : ℝ) (alphaSum α a b) with hlt | hge
      · obtain ⟨hsumm_F, hval⟩ := hC_lt hlt
        have hle_const : C_lt_const ≤ C_C := le_max_left _ _
        have hCC_val : C_lt_const =
            (2 : ℝ) ^ ((N : ℝ) * (alphaSum α a b - k.degree)) *
              (1 - (2 : ℝ) ^ (-(alphaSum α a b - k.degree)))⁻¹ * C_F := by
          dsimp only [C_lt_const]; rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
        have hk_pos : 0 < alphaSum α a b - k.degree := sub_pos.2 hlt
        have hr : (2 : ℝ) ^ (-(alphaSum α a b - k.degree)) < 1 :=
          Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hk_pos)
        let M : ℝ := C_F * (∏ i ∈ Finset.Ico a b, dyadicNorm (α i) ∞ ∞ (f i))
        have hM0 : 0 ≤ M :=
          mul_nonneg hCF0 (Finset.prod_nonneg fun _ _ ↦ dyadicNorm_nonneg _ _ _ _)
        have hsumm_shift : Summable (fun s : ℕ ↦ ‖FSeq N f α a b k ((j - N) + s) x‖) :=
          hsumm_F.norm.comp_injective (add_right_injective (j - N))
        have hpt (s : ℕ) : ‖FSeq N f α a b k ((j - N) + s) x‖ ≤
            (M * (2 : ℝ) ^ (-(((j - N : ℕ) : ℝ) * (alphaSum α a b - k.degree)))) *
              ((2 : ℝ) ^ (-(alphaSum α a b - k.degree))) ^ s := by
          refine (hCF hf ((j - N) + s) x).trans_eq ?_
          rw [← Real.rpow_mul_natCast zero_le_two, Nat.cast_add, add_mul, neg_add,
            Real.rpow_add two_pos, mul_comm (-(alphaSum α a b - k.degree)) (s : ℝ), mul_neg]
          dsimp only [M]; ring
        have hgeom : Summable (fun s : ℕ ↦
            (M * (2 : ℝ) ^ (-(((j - N : ℕ) : ℝ) * (alphaSum α a b - k.degree)))) *
              ((2 : ℝ) ^ (-(alphaSum α a b - k.degree))) ^ s) :=
          (summable_geometric_of_lt_one (by positivity) hr).mul_left _
        rw [hval, norm_neg]
        calc ‖∑' s : ℕ, FSeq N f α a b k ((j - N) + s) x‖
            ≤ ∑' s : ℕ, ‖FSeq N f α a b k ((j - N) + s) x‖ := norm_tsum_le_tsum_norm hsumm_shift
          _ ≤ ∑' s : ℕ, (M * (2 : ℝ) ^ (-(((j - N : ℕ) : ℝ) * (alphaSum α a b - k.degree)))) *
                ((2 : ℝ) ^ (-(alphaSum α a b - k.degree))) ^ s :=
              hsumm_shift.tsum_le_tsum hpt hgeom
          _ = (1 - (2 : ℝ) ^ (-(alphaSum α a b - k.degree)))⁻¹ * M *
                (2 : ℝ) ^ (-(((j - N : ℕ) : ℝ) * (alphaSum α a b - k.degree))) := by
              rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hr]; ring
          _ ≤ (1 - (2 : ℝ) ^ (-(alphaSum α a b - k.degree)))⁻¹ * M *
                ((2 : ℝ) ^ ((N : ℝ) * (alphaSum α a b - k.degree)) *
                  (2 : ℝ) ^ (-((j : ℝ) * (alphaSum α a b - k.degree)))) := by
              exact mul_le_mul_of_nonneg_left (rpow_neg_tsub_le N j hk_pos)
                (mul_nonneg (inv_nonneg.2 (sub_nonneg.2 hr.le)) hM0)
          _ = C_lt_const * (∏ i ∈ Finset.Ico a b, dyadicNorm (α i) ∞ ∞ (f i)) *
                (2 : ℝ) ^ (-((j : ℝ) * (alphaSum α a b - k.degree))) := by
              rw [hCC_val]; dsimp only [M]; ring
          _ ≤ C_C * (∏ i ∈ Finset.Ico a b, dyadicNorm (α i) ∞ ∞ (f i)) *
                (2 : ℝ) ^ (-((j : ℝ) * (alphaSum α a b - k.degree))) := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hle_const
                  (Finset.prod_nonneg fun _ _ ↦ dyadicNorm_nonneg _ _ _ _)) (by positivity)
      · have hne := hNI a b ha0 hab hb0 k.degree
        have hlt : alphaSum α a b < (k.degree : ℝ) := lt_of_le_of_ne hge hne
        have hθ : 0 < (k.degree : ℝ) - alphaSum α a b := sub_pos.2 hlt
        have hCC_val : C_ge_const = ((2 : ℝ) ^ ((k.degree : ℝ) - alphaSum α a b) - 1)⁻¹ * C_F := by
          dsimp only [C_ge_const]; rw [ite_eq_left_of_eq_true _ _ (eq_true hge)]
        have hle_const : C_ge_const ≤ C_C := le_max_right _ _
        rw [hC_ge hge]
        refine (norm_sum_le _ _).trans ?_
        calc ∑ i ∈ Finset.range (j - N), ‖FSeq N f α a b k i x‖
            ≤ ∑ i ∈ Finset.range (j - N),
                (C_F * (∏ t ∈ Finset.Ico a b, dyadicNorm (α t) ∞ ∞ (f t))) *
                  (2 : ℝ) ^ ((i : ℝ) * ((k.degree : ℝ) - alphaSum α a b)) := by
              refine Finset.sum_le_sum fun i _ ↦ (hCF hf i x).trans_eq ?_
              have hexp : -((i : ℝ) * (alphaSum α a b - k.degree)) =
                  (i : ℝ) * ((k.degree : ℝ) - alphaSum α a b) := by ring
              rw [hexp, mul_assoc]
          _ = (C_F * (∏ t ∈ Finset.Ico a b, dyadicNorm (α t) ∞ ∞ (f t))) *
                ∑ i ∈ Finset.range (j - N),
                  (2 : ℝ) ^ ((i : ℝ) * ((k.degree : ℝ) - alphaSum α a b)) :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ (C_F * (∏ t ∈ Finset.Ico a b, dyadicNorm (α t) ∞ ∞ (f t))) *
                (((2 : ℝ) ^ ((k.degree : ℝ) - alphaSum α a b) - 1)⁻¹ *
                  (2 : ℝ) ^ ((j : ℝ) * ((k.degree : ℝ) - alphaSum α a b))) := by
              exact mul_le_mul_of_nonneg_left (sum_rpow_range_lt_le hθ N j)
                (mul_nonneg hCF0 (Finset.prod_nonneg fun _ _ ↦ dyadicNorm_nonneg _ _ _ _))
          _ = C_ge_const * (∏ t ∈ Finset.Ico a b, dyadicNorm (α t) ∞ ∞ (f t)) *
                (2 : ℝ) ^ (-((j : ℝ) * (alphaSum α a b - k.degree))) := by
              rw [hCC_val, show -((j : ℝ) * (alphaSum α a b - k.degree)) =
                (j : ℝ) * ((k.degree : ℝ) - alphaSum α a b) by ring]
              ring
          _ ≤ _ := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hle_const
                  (Finset.prod_nonneg fun _ _ ↦ dyadicNorm_nonneg _ _ _ _)) (by positivity)
    exact ⟨hC_lt, hC_ge, hC_bd⟩

/-- Under `IsNonIntInterval α a₀ b₀`, for `|k| < alphaSum α a b`, `DSeq N f α a b k · x` decays
geometrically as `2 ^ (-j θ)` (`θ > 0`), is summable, and sums to a bounded continuous function
`DFunc N f α a b k` satisfying `‖DFunc N f α a b k x‖ ≤ (1 - 2 ^ (-θ))⁻¹ * C *
∏_{i ∈ [a, b)} ‖f_i‖_{α_i}`. -/
theorem DFunc_continuous_and_bound (N : ℕ) {R α : ℕ → ℝ} {a₀ b₀ a b : ℕ}
    (ha0 : a₀ ≤ a) (hab : a < b) (hb0 : b ≤ b₀)
    (hR : ∀ i ∈ Finset.Ico a₀ b₀, 0 < R i)
    (hα : ∀ i ∈ Finset.Ico a₀ b₀, 0 < α i)
    (hNI : IsNonIntInterval α a₀ b₀)
    {k : MultiIndex d} (hk : (k.degree : ℝ) < alphaSum α a b) :
    ∃ C θ : ℝ, 0 ≤ C ∧ 0 < θ ∧
      ∀ {f : ℕ → ℕ → CoordinateSpace d → ℂ},
        (∀ i ∈ Finset.Ico a b, IsDyadicBlockSeq (R i) (α i) ∞ ∞ (f i)) →
        (∀ (j : ℕ) (x : CoordinateSpace d),
          ‖DSeq N f α a b k j x‖ ≤
            C * (∏ i ∈ Finset.Ico a b, dyadicNorm (α i) ∞ ∞ (f i)) *
              (2 : ℝ) ^ (-((j : ℝ) * θ))) ∧
        (∀ x : CoordinateSpace d, Summable (fun j : ℕ ↦ DSeq N f α a b k j x)) ∧
        Continuous (DFunc N f α a b k) ∧
        (∀ x : CoordinateSpace d,
          ‖DFunc N f α a b k x‖ ≤
            (1 - (2 : ℝ) ^ (-θ))⁻¹ * C *
              (∏ i ∈ Finset.Ico a b, dyadicNorm (α i) ∞ ∞ (f i))) :=
  (iteratedParaproduct_bounds_induction (d := d) N hR hα hNI (b - a - 1)
    a b k ha0 hab hb0 rfl).2.1 hk

/-- Under `IsNonIntInterval α a₀ b₀`, for every `k : MultiIndex d`, `CSeq N f α a b k j x`
satisfies the dyadic bound
`‖CSeq N f α a b k j x‖ ≤ C * ∏_{i ∈ [a, b)} ‖f_i‖_{α_i} * 2^{-j(α_{[a,b)} - |k|)}`. -/
theorem norm_CSeq_le (N : ℕ) {R α : ℕ → ℝ} {a₀ b₀ a b : ℕ}
    (ha0 : a₀ ≤ a) (hab : a < b) (hb0 : b ≤ b₀)
    (hR : ∀ i ∈ Finset.Ico a₀ b₀, 0 < R i)
    (hα : ∀ i ∈ Finset.Ico a₀ b₀, 0 < α i)
    (hNI : IsNonIntInterval α a₀ b₀) (k : MultiIndex d) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {f : ℕ → ℕ → CoordinateSpace d → ℂ},
        (∀ i ∈ Finset.Ico a b, IsDyadicBlockSeq (R i) (α i) ∞ ∞ (f i)) →
        ∀ (j : ℕ) (x : CoordinateSpace d),
          ‖CSeq N f α a b k j x‖ ≤
            C * (∏ i ∈ Finset.Ico a b, dyadicNorm (α i) ∞ ∞ (f i)) *
              (2 : ℝ) ^ (-((j : ℝ) * (alphaSum α a b - k.degree))) := by
  obtain ⟨C, hC0, hC⟩ := (iteratedParaproduct_bounds_induction (d := d) N hR hα hNI (b - a - 1)
    a b k ha0 hab hb0 rfl).2.2
  exact ⟨C, hC0, fun hf j x ↦ (hC hf j x).2.2⟩

/-- Explicit tail-series and prefix-sum formulas for `CSeq N f α a b k j x` in terms of `FSeq`
below and above the regularity threshold `alphaSum α a b`. -/
theorem CSeq_eq_explicit (N : ℕ) {R α : ℕ → ℝ} {a₀ b₀ a b : ℕ}
    (ha0 : a₀ ≤ a) (hab : a < b) (hb0 : b ≤ b₀)
    (hR : ∀ i ∈ Finset.Ico a₀ b₀, 0 < R i)
    (hα : ∀ i ∈ Finset.Ico a₀ b₀, 0 < α i)
    (hNI : IsNonIntInterval α a₀ b₀) (k : MultiIndex d)
    {f : ℕ → ℕ → CoordinateSpace d → ℂ}
    (hf : ∀ i ∈ Finset.Ico a b, IsDyadicBlockSeq (R i) (α i) ∞ ∞ (f i))
    (j : ℕ) (x : CoordinateSpace d) :
    ((k.degree : ℝ) < alphaSum α a b →
      Summable (fun i : ℕ ↦ FSeq N f α a b k i x) ∧
      CSeq N f α a b k j x = - ∑' s : ℕ, FSeq N f α a b k ((j - N) + s) x) ∧
    (alphaSum α a b ≤ (k.degree : ℝ) →
      CSeq N f α a b k j x = ∑ i ∈ Finset.range (j - N), FSeq N f α a b k i x) := by
  obtain ⟨_, _, hC⟩ := (iteratedParaproduct_bounds_induction (d := d) N hR hα hNI (b - a - 1)
    a b k ha0 hab hb0 rfl).2.2
  exact ⟨(hC hf j x).1, (hC hf j x).2.1⟩

/-- On singleton intervals `[a, a + 1)`, `DFunc N f α a (a + 1) k x` equals
`partialDeriv k (dyadicSum (f a)) x` whenever `|k| < α a`. -/
theorem DFunc_singleton_eq (N : ℕ) {R α : ℕ → ℝ} {a : ℕ} (hα : 0 < α a)
    {f : ℕ → ℕ → CoordinateSpace d → ℂ}
    (hf : IsDyadicBlockSeq (R a) (α a) ∞ ∞ (f a))
    {k : MultiIndex d} (hk : (k.degree : ℝ) < α a) (x : CoordinateSpace d) :
    DFunc N f α a (a + 1) k x = partialDeriv k (dyadicSum (f a)) x := by
  rw [DFunc_def, partialDeriv_dyadicSum_eq_tsum hα hf hk x]
  refine tsum_congr fun j ↦ ?_
  rw [DSeq_singleton]

end MutualBounds

end Papers.arxiv_2409_10817
