module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuelei Lin, Jiamei Dong, Sean Hon, "A
   single-sided all-at-once preconditioning for linear system from a non-local evolutionary
   equation with weakly singular kernels", arXiv:2404.13974 (v1),
   https://arxiv.org/abs/2404.13974. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_13974.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Spatial Riesz Fractional-Difference Discretization Schemes

This module proves under standard Lean axioms that all three spatial Riesz fractional-difference
schemes in Appendices A–C of Xuelei Lin, Jiamei Dong, and Sean Hon (`arXiv:2404.13974v1`) satisfy
`IsSpatialSchemeWeights` (Property 1) for all $\beta \in (1, 2)$.

## Main declarations

- **Çelik–Duman**: `celikDumanWeight`, `celikDumanWeight_zero_pos`,
  `celikDumanWeight_neg_of_one_le`, `celikDumanWeight_strictMono_from_one`,
  `hasSum_abs_celikDumanWeight`, `isSpatialSchemeWeights_celikDuman`.
- **Shifted Grünwald**: `shiftedGrunwaldG`, `shiftedGrunwaldTildeW`, `shiftedGrunwaldGamma`,
  `shiftedGrunwaldWeight`, `shiftedGrunwaldGamma_pos`, `hasSum_shiftedGrunwaldG`,
  `isSpatialSchemeWeights_shiftedGrunwald`.
- **Sousa–Li**: `sousaLiP`, `sousaLiHatW`, `sousaLiGamma`, `sousaLiWeight`, `sousaLiGamma_pos`,
  `hasSum_sousaLiP`, `isSpatialSchemeWeights_sousaLi`.

## Source correspondence & formalization notes

- `main.tex` (`arXiv:2404.13974v1`): Appendices A–C.
- Formalization notes: None.
-/

public section
namespace Papers.arxiv_2404_13974

private lemma bernoulli_ratio_step {u β : ℝ} (hu : 0 < u) (hβ : 1 ≤ β) :
    u ^ β ≤ (u + 1) ^ β * (u / (u + β)) := by
  have huβ : 0 < u + β := by linarith
  have h1u : 0 ≤ 1 / u := div_nonneg zero_le_one hu.le
  have hbern : 1 + β * (1 / u) ≤ (1 + 1 / u) ^ β :=
    one_add_mul_self_le_rpow_one_add (by linarith) hβ
  rw [show 1 + β * (1 / u) = (u + β) / u by field_simp,
    show 1 + 1 / u = (u + 1) / u by field_simp, Real.div_rpow (by linarith) hu.le,
    div_le_div_iff₀ hu (Real.rpow_pos_of_pos hu β)] at hbern
  exact ((le_div_iff₀ huβ).mpr (by linarith)).trans_eq (mul_div_assoc _ _ _)
private lemma ratio_seq_rpow_lower {X : ℕ → ℝ} {K : ℕ} {c β : ℝ} (hc : 0 < (K : ℝ) - c)
    (hβ : 1 ≤ β) (hpos : ∀ d : ℕ, 0 ≤ X (d + K)) (hrec : ∀ d : ℕ, X (d + 1 + K) =
      ((((d + K : ℕ) : ℝ) - c) / (((d + K : ℕ) : ℝ) - c + β)) * X (d + K)) (d : ℕ) :
    ((K : ℝ) - c) ^ β * X K ≤ (((d + K : ℕ) : ℝ) - c) ^ β * X (d + K) := by
  induction d with
  | zero => simp
  | succ d ih =>
    let u : ℝ := ((d + K : ℕ) : ℝ) - c
    have hdK : (K : ℝ) ≤ (d + K : ℕ) := by exact_mod_cast Nat.le_add_left K d
    have hu : 0 < u := by dsimp [u]; linarith
    rw [hrec d, show ((d + 1 + K : ℕ) : ℝ) - c = u + 1 by dsimp [u]; push_cast; ring, ← mul_assoc]
    exact ih.trans (mul_le_mul_of_nonneg_right (bernoulli_ratio_step hu hβ) (hpos d))
private lemma ratio_seq_tendsto_zero {X : ℕ → ℝ} {K : ℕ} (hpos : ∀ k : ℕ, K ≤ k → 0 ≤ X k)
    (hrec : ∀ k : ℕ, K ≤ k → ((k + 1 : ℕ) : ℝ) * X (k + 1) ≤ (k : ℝ) * X k) :
    Filter.Tendsto X Filter.atTop (nhds 0) := by
  have hstep : ∀ d : ℕ, ((d + K : ℕ) : ℝ) * X (d + K) ≤ (K : ℝ) * X K := fun d ↦ by
    induction d with
    | zero => simp
    | succ d ih =>
      exact (show ((d + 1 + K : ℕ) : ℝ) * X (d + 1 + K) ≤ ((d + K : ℕ) : ℝ) * X (d + K) from by
        simpa [Nat.succ_add] using hrec (d + K) (Nat.le_add_left K d)).trans ih
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_div_atTop_nhds_zero_nat ((K : ℝ) * X K))
    (Filter.eventually_atTop.mpr ⟨K, hpos⟩) (Filter.eventually_atTop.mpr ⟨max K 1, fun k hk ↦ ?_⟩)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (le_of_max_le_left hk)
  rw [le_div_iff₀ (Nat.cast_pos.mpr (le_of_max_le_right hk)), add_comm K d, mul_comm]
  exact hstep d
private lemma hasSum_zero_of_nonpos_from {a : ℕ → ℝ} (K : ℕ) (hneg : ∀ d : ℕ, a (d + K) ≤ 0)
    (htend : Filter.Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, a k) Filter.atTop (nhds 0)) :
    HasSum a 0 := by
  rw [← hasSum_nat_add_iff' K, zero_sub]
  have hnn : HasSum (fun d : ℕ ↦ -a (d + K)) (∑ i ∈ Finset.range K, a i) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun d ↦ neg_nonneg.mpr (hneg d))]
    have heq : ∀ m : ℕ, ∑ d ∈ Finset.range m, (-a (d + K)) =
        (∑ i ∈ Finset.range K, a i) - ∑ i ∈ Finset.range (m + K), a i := fun m ↦ by
      have hsp := Finset.sum_range_add a K m
      simp_rw [add_comm K] at hsp; rw [Finset.sum_neg_distrib]; linarith
    simp_rw [heq]
    simpa using tendsto_const_nhds.sub (htend.comp (Filter.tendsto_add_atTop_nat K))
  simpa using hnn.neg
private lemma symmShift_partialSum {g w : ℕ → ℝ} (h0 : w 0 = 2 * g 1) (h1 : w 1 = g 0 + g 2)
    (h2 : ∀ k : ℕ, w (k + 2) = g (k + 3)) (d : ℕ) :
    w 0 + 2 * ∑ k ∈ Finset.Ico 1 (d + 2), w k = 2 * ∑ k ∈ Finset.range (d + 3), g k := by
  induction d with
  | zero => simp [Finset.sum_range_succ, h0, h1]; ring
  | succ d ih =>
    rw [show d + 1 + 2 = (d + 2) + 1 by omega, Finset.sum_Ico_succ_top (by omega), mul_add,
      ← add_assoc, ih, h2 d, show d + 1 + 3 = (d + 3) + 1 by omega,
      Finset.sum_range_succ _ (d + 3), mul_add]
private lemma cos_beta_pi_div_two_neg {β : ℝ} (hβ : β ∈ Set.Ioo 1 2) :
    Real.cos (β * Real.pi / 2) < 0 := by
  have hpi := Real.pi_pos
  exact Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith [hβ.1]) (by nlinarith [hβ.2])
private lemma inf_pos_of_uniform_lower_bound {β : ℝ} {w : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hle : ∀ m : ℕ+, c ≤ propertyOneTerm β w m) : 0 < propertyOneInf β w := by
  rw [propertyOneInf_def]
  exact lt_of_lt_of_le hc <| le_csInf ⟨propertyOneTerm β w 1, 1, rfl⟩ <| by
    rintro _ ⟨m, rfl⟩; exact hle m
private lemma isSpatialSchemeWeights_of_symmShift {β γ : ℝ} {g tildeW w : ℕ → ℝ}
    (hw : ∀ k, w k = γ * tildeW k) (ht0 : tildeW 0 = 2 * g 1) (ht1 : tildeW 1 = g 0 + g 2)
    (ht2 : ∀ k, tildeW (k + 2) = g (k + 3)) (hγ : 0 < γ) (hg1 : 0 < g 1) (hw1_neg : tildeW 1 ≤ 0)
    (hg_neg : ∀ k, g (k + 3) ≤ 0) (hw12 : tildeW 1 ≤ tildeW 2)
    (hg_mono : ∀ k, g (k + 3) ≤ g (k + 4)) {c : ℝ} (hc : 0 < c)
    (hsum : ∀ d : ℕ, c ≤ (((d + 2 : ℕ) : ℝ) + 1) ^ β * ∑ k ∈ Finset.range (d + 3), g k) :
    IsSpatialSchemeWeights β w where
  w_zero_pos := by rw [hw 0, ht0]; exact mul_pos hγ (mul_pos zero_lt_two hg1)
  w_nonpos k hk := by
    rw [hw k]; rcases eq_or_lt_of_le hk with rfl | hk2
    · exact mul_nonpos_of_nonneg_of_nonpos hγ.le hw1_neg
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk2
      rw [add_comm 2 d, ht2]; exact mul_nonpos_of_nonneg_of_nonpos hγ.le (hg_neg d)
  mono_from_one k hk := by
    rw [hw k, hw (k + 1)]; refine mul_le_mul_of_nonneg_left ?_ hγ.le
    rcases eq_or_lt_of_le hk with rfl | hk2
    · exact hw12
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk2
      rw [add_comm 2 d, show d + 2 + 1 = (d + 1) + 2 by omega, ht2, ht2]; exact hg_mono d
  inf_pos := by
    let c₁ : ℝ := (2 : ℝ) ^ β * (γ * (2 * g 1))
    let c₂ : ℝ := γ * (2 * c)
    have hc₁ : 0 < c₁ :=
      mul_pos (Real.rpow_pos_of_pos zero_lt_two β) (mul_pos hγ (mul_pos zero_lt_two hg1))
    refine inf_pos_of_uniform_lower_bound (lt_min hc₁ (mul_pos hγ (mul_pos zero_lt_two hc)))
      fun m ↦ ?_
    have hm_ge : 1 ≤ (m : ℕ) := m.pos
    rcases eq_or_lt_of_le hm_ge with hm1 | hm2
    · have hm_eq : m = 1 := PNat.eq hm1.symm
      rw [hm_eq, propertyOneTerm_one, hw 0, ht0]; exact min_le_left c₁ c₂
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hm2
      rw [add_comm 2 d] at hd; refine (min_le_right c₁ c₂).trans ?_
      rw [propertyOneTerm_def, hd]; simp_rw [hw, ← Finset.mul_sum]
      rw [show γ * tildeW 0 + 2 * (γ * ∑ k ∈ Finset.Ico 1 (d + 2), tildeW k) =
          γ * (tildeW 0 + 2 * ∑ k ∈ Finset.Ico 1 (d + 2), tildeW k) by ring,
        symmShift_partialSum ht0 ht1 ht2 d]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hsum d) zero_le_two)
        hγ.le).trans_eq (by ring)

/-! ### 1. Çelik–Duman Fractional Centered Difference Weights -/
section CelikDuman
/-- Çelik–Duman fractional centered difference stencil weights $w_k^{(\beta)}$ for $k \ge 0$. -/
noncomputable def celikDumanWeight (β : ℝ) : ℕ → ℝ
  | 0 => Real.Gamma (β + 1) / (Real.Gamma (β / 2 + 1)) ^ 2
  | k + 1 => (1 - (β + 1) / (β / 2 + (k : ℝ) + 1)) * celikDumanWeight β k
@[simp, grind =] theorem celikDumanWeight_zero (β : ℝ) :
    celikDumanWeight β 0 = Real.Gamma (β + 1) / (Real.Gamma (β / 2 + 1)) ^ 2 := by rfl
@[simp, grind =] theorem celikDumanWeight_succ (β : ℝ) (k : ℕ) : celikDumanWeight β (k + 1) =
    (1 - (β + 1) / (β / 2 + (k : ℝ) + 1)) * celikDumanWeight β k := by rfl
/-- Positivity of the center Çelik–Duman weight $w_0^{(\beta)} > 0$ for $\beta \in (1, 2)$. -/
theorem celikDumanWeight_zero_pos {β : ℝ} (hβ : β ∈ Set.Ioo 1 2) : 0 < celikDumanWeight β 0 :=
  div_pos (Real.Gamma_pos_of_pos (by linarith [hβ.1]))
    (sq_pos_of_pos (Real.Gamma_pos_of_pos (by linarith [hβ.1])))
private lemma celikDuman_ratio_eq {β : ℝ} (hβ : 0 < β + 2) (k : ℕ) :
    1 - (β + 1) / (β / 2 + (k : ℝ) + 1) = (2 * (k : ℝ) - β) / (2 * (k : ℝ) + β + 2) := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [one_sub_div (by linarith), div_eq_div_iff (by linarith) (by linarith)]; ring
/-- Strict negativity of off-center Çelik–Duman weights $w_k^{(\beta)} < 0$ for $k \ge 1$. -/
theorem celikDumanWeight_neg_of_one_le {β : ℝ} (hβ : β ∈ Set.Ioo 1 2) {k : ℕ} (hk : 1 ≤ k) :
    celikDumanWeight β k < 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk; clear hk
  induction m with
  | zero =>
    rw [Nat.add_zero, celikDumanWeight_succ, celikDuman_ratio_eq (by linarith [hβ.1]) 0]
    simp only [Nat.cast_zero, mul_zero, zero_sub, zero_add]
    exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by linarith [hβ.1]) (by linarith [hβ.1]))
      (celikDumanWeight_zero_pos hβ)
  | succ m ih =>
    rw [show 1 + (m + 1) = (1 + m) + 1 by omega, celikDumanWeight_succ,
      celikDuman_ratio_eq (by linarith [hβ.1]) (1 + m)]
    have hm : (1 : ℝ) ≤ (1 + m : ℕ) := by exact_mod_cast Nat.le_add_right 1 m
    exact mul_neg_of_pos_of_neg (div_pos (by linarith [hβ.2]) (by linarith [hβ.1])) ih
/-- Strict monotonicity $w_k^{(\beta)} < w_{k+1}^{(\beta)}$ of off-center Çelik–Duman weights. -/
theorem celikDumanWeight_strictMono_from_one {β : ℝ} (hβ : β ∈ Set.Ioo 1 2) {k : ℕ} (hk : 1 ≤ k) :
    celikDumanWeight β k < celikDumanWeight β (k + 1) := by
  rw [celikDumanWeight_succ, celikDuman_ratio_eq (by linarith [hβ.1]) k]
  have hk_cast : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have hr_lt : (2 * (k : ℝ) - β) / (2 * (k : ℝ) + β + 2) < 1 :=
    (div_lt_one (by linarith [hβ.1])).mpr (by linarith [hβ.1])
  nlinarith [celikDumanWeight_neg_of_one_le hβ hk]
private noncomputable def celikDumanT (β : ℝ) (k : ℕ) : ℝ :=
  (2 * (k : ℝ) + β) * (-celikDumanWeight β k)
private lemma celikDumanT_succ {β : ℝ} (hβ : 0 < β + 2) (k : ℕ) :
    celikDumanT β (k + 1) = (2 * (k : ℝ) - β) * (-celikDumanWeight β k) := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hden : 2 * (k : ℝ) + β + 2 ≠ 0 := by linarith
  simp only [celikDumanT, celikDumanWeight_succ, celikDuman_ratio_eq hβ k, Nat.cast_add,
    Nat.cast_one]; field_simp; ring
private lemma celikDuman_partialSum_eq {β : ℝ} (hβ : β ∈ Set.Ioo 1 2) {m : ℕ} (hm : 1 ≤ m) :
    celikDumanWeight β 0 + 2 * ∑ k ∈ Finset.Ico 1 m, celikDumanWeight β k =
      celikDumanT β m / β := by
  have hβ0 : β ≠ 0 := by linarith [hβ.1]
  have hβ2 : 0 < β + 2 := by linarith [hβ.1]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm; clear hm
  induction d with
  | zero =>
    have h1 : celikDumanT β 1 = β * celikDumanWeight β 0 := by simpa using celikDumanT_succ hβ2 0
    simp [h1, mul_div_cancel_left₀ _ hβ0]
  | succ d ih =>
    rw [show 1 + (d + 1) = (1 + d) + 1 by omega, Finset.sum_Ico_succ_top (by omega),
      mul_add, ← add_assoc, ih, celikDumanT_succ hβ2 (1 + d), celikDumanT]; field_simp; ring
/-- Summability $2 \sum_{k=1}^\infty |w_k^{(\beta)}| = w_0^{(\beta)}$ for $\beta \in (1, 2)$. -/
theorem hasSum_abs_celikDumanWeight {β : ℝ} (hβ : β ∈ Set.Ioo 1 2) :
    HasSum (fun k : ℕ ↦ |celikDumanWeight β (k + 1)|) (celikDumanWeight β 0 / 2) := by
  have hβ2 : 0 < β + 2 := by linarith [hβ.1]
  have hT0 : Filter.Tendsto (celikDumanT β) Filter.atTop (nhds 0) := by
    refine ratio_seq_tendsto_zero (K := 1)
      (fun k hk ↦ mul_nonneg (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith [hβ.1])
        (neg_nonneg.mpr (celikDumanWeight_neg_of_one_le hβ hk).le)) fun k hk ↦ ?_
    rw [celikDumanT_succ hβ2 k, celikDumanT, ← mul_assoc, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_
      (neg_nonneg.mpr (celikDumanWeight_neg_of_one_le hβ hk).le)
    have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk; push_cast; nlinarith [hβ.1]
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ abs_nonneg _)]
  have hsum_eq : ∀ n : ℕ, ∑ k ∈ Finset.range n, |celikDumanWeight β (k + 1)| =
      (celikDumanWeight β 0 - celikDumanT β (n + 1) / β) / 2 := fun n ↦ by
    have hIco : ∑ k ∈ Finset.range n, |celikDumanWeight β (k + 1)| =
        -∑ k ∈ Finset.Ico 1 (n + 1), celikDumanWeight β k := by
      rw [← Finset.sum_neg_distrib, Finset.sum_Ico_eq_sum_range, show n + 1 - 1 = n by omega]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [add_comm 1 k, abs_of_neg (celikDumanWeight_neg_of_one_le hβ (by omega))]
    linarith [celikDuman_partialSum_eq hβ (m := n + 1) (by omega)]
  simp_rw [hsum_eq]
  have ht : Filter.Tendsto (fun n : ℕ ↦ celikDumanT β (n + 1) / β) Filter.atTop (nhds 0) := by
    simpa using (hT0.comp (Filter.tendsto_add_atTop_nat 1)).div_const β
  simpa using (tendsto_const_nhds.sub ht).div_const (2 : ℝ)
/-- The Çelik–Duman weights satisfy `IsSpatialSchemeWeights` for every $\beta \in (1, 2)$. -/
theorem isSpatialSchemeWeights_celikDuman {β : ℝ} (hβ : β ∈ Set.Ioo 1 2) :
    IsSpatialSchemeWeights β (celikDumanWeight β) where
  w_zero_pos := celikDumanWeight_zero_pos hβ
  w_nonpos _ hk := (celikDumanWeight_neg_of_one_le hβ hk).le
  mono_from_one _ hk := (celikDumanWeight_strictMono_from_one hβ hk).le
  inf_pos := by
    have hβ_pos : 0 < β := by linarith [hβ.1]
    have hβ2 : 0 < β + 2 := by linarith [hβ.1]
    refine inf_pos_of_uniform_lower_bound
      (mul_pos (Real.rpow_pos_of_pos (by linarith [hβ.2] : 0 < 1 - β / 2) β)
        (celikDumanWeight_zero_pos hβ)) fun m ↦ ?_
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (m.pos : 1 ≤ (m : ℕ))
    rw [add_comm 1 d] at hd; rw [propertyOneTerm_def, celikDuman_partialSum_eq hβ m.pos, hd]
    have hlow : (1 - β / 2) ^ β * celikDumanT β 1 ≤
        (((d + 1 : ℕ) : ℝ) - β / 2) ^ β * celikDumanT β (d + 1) := by
      simpa using ratio_seq_rpow_lower (X := celikDumanT β) (K := 1) (c := β / 2)
        (by push_cast; linarith [hβ.2]) hβ.1.le (fun j ↦ mul_nonneg (by positivity)
          (neg_nonneg.mpr (celikDumanWeight_neg_of_one_le hβ (by omega)).le))
        (fun j ↦ by
          rw [celikDumanT_succ hβ2 (j + 1), celikDumanT]
          have hden : ((j + 1 : ℕ) : ℝ) - β / 2 + β ≠ 0 := by
            have hj : (0 : ℝ) ≤ (j + 1 : ℕ) := Nat.cast_nonneg _; linarith [hβ.1]
          rw [div_mul_eq_mul_div, eq_div_iff hden]; ring) d
    have hT1 : celikDumanT β 1 = β * celikDumanWeight β 0 := by simpa using celikDumanT_succ hβ2 0
    rw [hT1] at hlow
    have hT_nn : 0 ≤ celikDumanT β (d + 1) := mul_nonneg (by positivity)
      (neg_nonneg.mpr (celikDumanWeight_neg_of_one_le hβ (by omega)).le)
    have hrpow_le : (((d + 1 : ℕ) : ℝ) - β / 2) ^ β ≤ (((d + 1 : ℕ) : ℝ) + 1) ^ β :=
      Real.rpow_le_rpow (by
        have : (1 : ℝ) ≤ (d + 1 : ℕ) := by exact_mod_cast Nat.succ_pos d
        linarith [hβ.2]) (by linarith) hβ_pos.le
    have hmul := hlow.trans (mul_le_mul_of_nonneg_right hrpow_le hT_nn)
    exact ((le_div_iff₀ hβ_pos).mpr (by linarith)).trans_eq (mul_div_assoc _ _ _)
end CelikDuman

/-! ### 2. Meerschaert–Tadjeran Shifted Grünwald Weights -/
section ShiftedGrunwald
/-- Grünwald binomial coefficients $g_k^{(\beta)}$ for $k \ge 0$. -/
noncomputable def shiftedGrunwaldG (β : ℝ) : ℕ → ℝ
  | 0 => -1
  | k + 1 => (1 - (β + 1) / ((k : ℝ) + 1)) * shiftedGrunwaldG β k
@[simp, grind =] theorem shiftedGrunwaldG_zero (β : ℝ) : shiftedGrunwaldG β 0 = -1 := by rfl
@[simp, grind =] theorem shiftedGrunwaldG_succ (β : ℝ) (k : ℕ) :
    shiftedGrunwaldG β (k + 1) = (1 - (β + 1) / ((k : ℝ) + 1)) * shiftedGrunwaldG β k := by rfl
/-- Unscaled symmetrized shifted Grünwald stencil $\tilde{w}_k^{(\beta)}$. -/
noncomputable def shiftedGrunwaldTildeW (β : ℝ) : ℕ → ℝ
  | 0 => 2 * shiftedGrunwaldG β 1
  | 1 => shiftedGrunwaldG β 0 + shiftedGrunwaldG β 2
  | k + 2 => shiftedGrunwaldG β (k + 3)
@[simp, grind =] theorem shiftedGrunwaldTildeW_zero (β : ℝ) :
    shiftedGrunwaldTildeW β 0 = 2 * shiftedGrunwaldG β 1 := by rfl
@[simp, grind =] theorem shiftedGrunwaldTildeW_one (β : ℝ) :
    shiftedGrunwaldTildeW β 1 = shiftedGrunwaldG β 0 + shiftedGrunwaldG β 2 := by rfl
@[simp, grind =] theorem shiftedGrunwaldTildeW_add_two (β : ℝ) (k : ℕ) :
    shiftedGrunwaldTildeW β (k + 2) = shiftedGrunwaldG β (k + 3) := by rfl
/-- Trigonometric normalization factor $\gamma_\beta = -1 / (2 \cos(\beta \pi / 2))$. -/
noncomputable def shiftedGrunwaldGamma (β : ℝ) : ℝ := -1 / (2 * Real.cos (β * Real.pi / 2))
theorem shiftedGrunwaldGamma_def (β : ℝ) :
    shiftedGrunwaldGamma β = -1 / (2 * Real.cos (β * Real.pi / 2)) := by rfl
/-- Shifted Grünwald stencil weights $w_k^{(\beta)} = \gamma_\beta \tilde{w}_k^{(\beta)}$. -/
noncomputable def shiftedGrunwaldWeight (β : ℝ) (k : ℕ) : ℝ :=
  shiftedGrunwaldGamma β * shiftedGrunwaldTildeW β k
theorem shiftedGrunwaldWeight_def (β : ℝ) :
    shiftedGrunwaldWeight β = fun k ↦ shiftedGrunwaldGamma β * shiftedGrunwaldTildeW β k := by rfl
@[simp, grind =] theorem shiftedGrunwaldWeight_apply (β : ℝ) (k : ℕ) :
    shiftedGrunwaldWeight β k = shiftedGrunwaldGamma β * shiftedGrunwaldTildeW β k := by rfl
/-- Positivity of $\gamma_\beta > 0$ for $\beta \in (1, 2)$. -/
theorem shiftedGrunwaldGamma_pos {β : ℝ} (hβ : β ∈ Set.Ioo 1 2) : 0 < shiftedGrunwaldGamma β :=
  div_pos_of_neg_of_neg (by norm_num) (by linarith [cos_beta_pi_div_two_neg hβ])
private lemma shiftedGrunwaldG_one (β : ℝ) : shiftedGrunwaldG β 1 = β := by simp
private lemma shiftedGrunwaldG_two (β : ℝ) : shiftedGrunwaldG β 2 = β * (1 - β) / 2 := by
  rw [shiftedGrunwaldG_succ, shiftedGrunwaldG_one]; push_cast; ring
private lemma shiftedGrunwald_ratio_eq (β : ℝ) (k : ℕ) :
    1 - (β + 1) / ((k : ℝ) + 1) = ((k : ℝ) - β) / ((k : ℝ) + 1) := by
  rw [one_sub_div (by positivity)]; ring_nf
private lemma shiftedGrunwaldG_neg_of_two_le {β : ℝ} (hβ : β ∈ Set.Ioo 1 2) {k : ℕ} (hk : 2 ≤ k) :
    shiftedGrunwaldG β k < 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk; clear hk
  induction d with
  | zero =>
    rw [Nat.add_zero, shiftedGrunwaldG_two]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith [hβ.1]) (by linarith [hβ.1]))
      zero_lt_two
  | succ d ih =>
    rw [show 2 + (d + 1) = (2 + d) + 1 by omega, shiftedGrunwaldG_succ,
      shiftedGrunwald_ratio_eq β (2 + d)]
    have hd2 : (2 : ℝ) ≤ (2 + d : ℕ) := by exact_mod_cast Nat.le_add_right 2 d
    exact mul_neg_of_pos_of_neg (div_pos (by linarith [hβ.2]) (by positivity)) ih
private lemma shiftedGrunwaldG_strictMono_from_two {β : ℝ} (hβ : β ∈ Set.Ioo 1 2) {k : ℕ}
    (hk : 2 ≤ k) : shiftedGrunwaldG β k < shiftedGrunwaldG β (k + 1) := by
  rw [shiftedGrunwaldG_succ, shiftedGrunwald_ratio_eq]
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hr_lt : ((k : ℝ) - β) / ((k : ℝ) + 1) < 1 :=
    (div_lt_one (by positivity)).mpr (by linarith [hβ.1])
  nlinarith [shiftedGrunwaldG_neg_of_two_le hβ hk]
private noncomputable def shiftedGrunwaldV (β : ℝ) (k : ℕ) : ℝ :=
  (k : ℝ) * (-shiftedGrunwaldG β k)
private lemma shiftedGrunwaldV_succ (β : ℝ) (k : ℕ) :
    shiftedGrunwaldV β (k + 1) = ((k : ℝ) - β) * (-shiftedGrunwaldG β k) := by
  have hden : (k : ℝ) + 1 ≠ 0 := by positivity
  simp only [shiftedGrunwaldV, shiftedGrunwaldG_succ, shiftedGrunwald_ratio_eq, Nat.cast_add,
    Nat.cast_one]; field_simp
private lemma sum_shiftedGrunwaldG_eq {β : ℝ} (hβ : β ≠ 0) (n : ℕ) :
    ∑ k ∈ Finset.range n, shiftedGrunwaldG β k = shiftedGrunwaldV β n / β := by
  induction n with
  | zero => simp [shiftedGrunwaldV]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, shiftedGrunwaldV_succ, shiftedGrunwaldV]; field_simp; ring
/-- Zero total sum $\sum_{k=0}^\infty g_k^{(\beta)} = 0$ for $\beta \in (1, 2)$. -/
theorem hasSum_shiftedGrunwaldG {β : ℝ} (hβ : β ∈ Set.Ioo 1 2) :
    HasSum (shiftedGrunwaldG β) 0 := by
  refine hasSum_zero_of_nonpos_from 2
    (fun d ↦ (shiftedGrunwaldG_neg_of_two_le hβ (by omega)).le) ?_
  simp_rw [sum_shiftedGrunwaldG_eq (show β ≠ 0 by linarith [hβ.1])]
  have hV0 : Filter.Tendsto (shiftedGrunwaldV β) Filter.atTop (nhds 0) := by
    refine ratio_seq_tendsto_zero (K := 2) (fun k hk ↦ mul_nonneg (Nat.cast_nonneg k)
      (neg_nonneg.mpr (shiftedGrunwaldG_neg_of_two_le hβ hk).le)) fun k hk ↦ ?_
    rw [shiftedGrunwaldV_succ, shiftedGrunwaldV, ← mul_assoc, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_
      (neg_nonneg.mpr (shiftedGrunwaldG_neg_of_two_le hβ hk).le)
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    push_cast; nlinarith [hβ.1]
  simpa using hV0.div_const β
/-- The shifted Grünwald weights satisfy `IsSpatialSchemeWeights` for every $\beta \in (1, 2)$. -/
theorem isSpatialSchemeWeights_shiftedGrunwald {β : ℝ} (hβ : β ∈ Set.Ioo 1 2) :
    IsSpatialSchemeWeights β (shiftedGrunwaldWeight β) := by
  have hβ_pos : 0 < β := by linarith [hβ.1]
  have hV3_pos : 0 < shiftedGrunwaldV β 3 :=
    mul_pos (by positivity) (neg_pos.mpr (shiftedGrunwaldG_neg_of_two_le hβ (by omega)))
  refine isSpatialSchemeWeights_of_symmShift (shiftedGrunwaldWeight_apply β)
    (shiftedGrunwaldTildeW_zero β) (shiftedGrunwaldTildeW_one β) (shiftedGrunwaldTildeW_add_two β)
    (shiftedGrunwaldGamma_pos hβ) (by rw [shiftedGrunwaldG_one]; exact hβ_pos)
    (by rw [shiftedGrunwaldTildeW_one, shiftedGrunwaldG_zero, shiftedGrunwaldG_two]
        nlinarith [hβ.1, hβ.2]) (fun k ↦ (shiftedGrunwaldG_neg_of_two_le hβ (by omega)).le)
    (by change shiftedGrunwaldTildeW β 1 ≤ shiftedGrunwaldTildeW β (0 + 2)
        rw [shiftedGrunwaldTildeW_one, shiftedGrunwaldTildeW_add_two, shiftedGrunwaldG_zero,
          show (0 + 3 : ℕ) = 2 + 1 by rfl, shiftedGrunwaldG_succ β 2, shiftedGrunwaldG_two]
        have hpos : 0 < β * (β - 1) * (β + 1) :=
          mul_pos (mul_pos hβ_pos (by linarith [hβ.1])) (by linarith [hβ.1])
        have hdiff : (1 - (β + 1) / ((2 : ℝ) + 1)) * (β * (1 - β) / 2) -
            (-1 + β * (1 - β) / 2) = 1 + β * (β - 1) * (β + 1) / 6 := by ring
        linarith) (fun k ↦ (shiftedGrunwaldG_strictMono_from_two hβ (by omega)).le)
    (div_pos (mul_pos (Real.rpow_pos_of_pos (by linarith [hβ.2] : 0 < 3 - β) β) hV3_pos) hβ_pos)
    fun d ↦ ?_
  rw [sum_shiftedGrunwaldG_eq hβ_pos.ne', ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hβ_pos.le
  have hlow : (3 - β) ^ β * shiftedGrunwaldV β 3 ≤
      (((d + 3 : ℕ) : ℝ) - β) ^ β * shiftedGrunwaldV β (d + 3) := by
    simpa using ratio_seq_rpow_lower (X := shiftedGrunwaldV β) (K := 3) (c := β)
      (by push_cast; linarith [hβ.2]) hβ.1.le (fun j ↦ mul_nonneg (by positivity)
        (neg_nonneg.mpr (shiftedGrunwaldG_neg_of_two_le hβ (by omega)).le))
      (fun j ↦ by
        rw [show j + 1 + 3 = (j + 3) + 1 by omega, shiftedGrunwaldV_succ, shiftedGrunwaldV,
          sub_add_cancel]
        have hden : ((j + 3 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp) d
  have hrpow_le : (((d + 3 : ℕ) : ℝ) - β) ^ β ≤ (((d + 2 : ℕ) : ℝ) + 1) ^ β := by
    have hd3 : (3 : ℝ) ≤ (d + 3 : ℕ) := by exact_mod_cast Nat.le_add_left 3 d
    exact Real.rpow_le_rpow (by linarith [hβ.2]) (by push_cast; linarith) hβ_pos.le
  exact hlow.trans <| mul_le_mul_of_nonneg_right hrpow_le <|
    mul_nonneg (by positivity) (neg_nonneg.mpr (shiftedGrunwaldG_neg_of_two_le hβ (by omega)).le)
end ShiftedGrunwald

/-! ### 3. Sousa–Li Weighted Finite-Difference Weights -/
section SousaLi
/-- Sousa–Li weighted fourth-difference coefficients $p_k^{(\beta)}$ for $k \ge 0$. -/
noncomputable def sousaLiP (β : ℝ) : ℕ → ℝ
  | 0 => -1
  | 1 => 4 - (2 : ℝ) ^ (3 - β)
  | 2 => -(3 : ℝ) ^ (3 - β) + 4 * (2 : ℝ) ^ (3 - β) - 6
  | k + 3 => -(((k : ℝ) + 4) ^ (3 - β)) + 4 * (((k : ℝ) + 3) ^ (3 - β)) -
      6 * (((k : ℝ) + 2) ^ (3 - β)) + 4 * (((k : ℝ) + 1) ^ (3 - β)) - ((k : ℝ) ^ (3 - β))
@[simp, grind =] theorem sousaLiP_zero (β : ℝ) : sousaLiP β 0 = -1 := by rfl
@[simp, grind =] theorem sousaLiP_one (β : ℝ) : sousaLiP β 1 = 4 - (2 : ℝ) ^ (3 - β) := by rfl
@[simp, grind =] theorem sousaLiP_two (β : ℝ) :
    sousaLiP β 2 = -(3 : ℝ) ^ (3 - β) + 4 * (2 : ℝ) ^ (3 - β) - 6 := by rfl
@[simp, grind =] theorem sousaLiP_add_three (β : ℝ) (k : ℕ) : sousaLiP β (k + 3) =
    -(((k : ℝ) + 4) ^ (3 - β)) + 4 * (((k : ℝ) + 3) ^ (3 - β)) -
      6 * (((k : ℝ) + 2) ^ (3 - β)) + 4 * (((k : ℝ) + 1) ^ (3 - β)) -
      ((k : ℝ) ^ (3 - β)) := by rfl
/-- Unscaled symmetrized Sousa–Li stencil $\hat{w}_k^{(\beta)}$. -/
noncomputable def sousaLiHatW (β : ℝ) : ℕ → ℝ
  | 0 => 2 * sousaLiP β 1
  | 1 => sousaLiP β 0 + sousaLiP β 2
  | k + 2 => sousaLiP β (k + 3)
@[simp, grind =] theorem sousaLiHatW_zero (β : ℝ) : sousaLiHatW β 0 = 2 * sousaLiP β 1 := by rfl
@[simp, grind =] theorem sousaLiHatW_one (β : ℝ) :
    sousaLiHatW β 1 = sousaLiP β 0 + sousaLiP β 2 := by rfl
@[simp, grind =] theorem sousaLiHatW_add_two (β : ℝ) (k : ℕ) :
    sousaLiHatW β (k + 2) = sousaLiP β (k + 3) := by rfl
/-- Normalization factor $\hat{\gamma}_\beta = -1 / (2 \cos(\beta \pi / 2) \Gamma(4 - \beta))$. -/
noncomputable def sousaLiGamma (β : ℝ) : ℝ :=
  -1 / (2 * Real.cos (β * Real.pi / 2) * Real.Gamma (4 - β))
theorem sousaLiGamma_def (β : ℝ) :
    sousaLiGamma β = -1 / (2 * Real.cos (β * Real.pi / 2) * Real.Gamma (4 - β)) := by rfl
/-- Sousa–Li stencil weights $w_k^{(\beta)} = \hat{\gamma}_\beta \hat{w}_k^{(\beta)}$. -/
noncomputable def sousaLiWeight (β : ℝ) (k : ℕ) : ℝ := sousaLiGamma β * sousaLiHatW β k
theorem sousaLiWeight_def (β : ℝ) :
    sousaLiWeight β = fun k ↦ sousaLiGamma β * sousaLiHatW β k := by rfl
@[simp, grind =] theorem sousaLiWeight_apply (β : ℝ) (k : ℕ) :
    sousaLiWeight β k = sousaLiGamma β * sousaLiHatW β k := by rfl
/-- Positivity of $\hat{\gamma}_\beta > 0$ for $\beta \in (1, 2)$. -/
theorem sousaLiGamma_pos {β : ℝ} (hβ : β ∈ Set.Ioo 1 2) : 0 < sousaLiGamma β :=
  div_pos_of_neg_of_neg (by norm_num) <|
    mul_neg_of_neg_of_pos (by linarith [cos_beta_pi_div_two_neg hβ])
      (Real.Gamma_pos_of_pos (by linarith [hβ.2]))
private def fwdDiff (F : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, x => F x
  | n + 1, x => fwdDiff F n (x + 1) - fwdDiff F n x
private def descPochhammer (p : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => p * descPochhammer (p - 1) n
private lemma continuousOn_fwdDiff {F : ℝ → ℝ} {a : ℝ} (hF : ContinuousOn F (Set.Ici a)) (n : ℕ) :
    ContinuousOn (fwdDiff F n) (Set.Ici a) := by
  induction n with
  | zero => exact hF
  | succ n ih =>
    exact (ih.comp (continuous_id.add continuous_const).continuousOn fun x hx ↦ by
      change a ≤ x at hx; change a ≤ x + 1; linarith).sub ih
private lemma hasDerivAt_fwdDiff {F F' : ℝ → ℝ} {a : ℝ} (hF : ∀ x > a, HasDerivAt F (F' x) x)
    (n : ℕ) {x : ℝ} (hx : a < x) : HasDerivAt (fwdDiff F n) (fwdDiff F' n x) x := by
  induction n generalizing x with
  | zero => exact hF x hx
  | succ n ih =>
    have h1 := (ih (by linarith : a < x + 1)).comp x ((hasDerivAt_id x).add_const (1 : ℝ))
    rw [mul_one] at h1; exact h1.sub (ih hx)
private lemma fwdDiff_succ_eq_mvt {F F' : ℝ → ℝ} {a : ℝ} (hcont : ContinuousOn F (Set.Ici a))
    (hderiv : ∀ x > a, HasDerivAt F (F' x) x) (n : ℕ) :
    ∃ ξ ∈ Set.Ioo a (a + 1), fwdDiff F (n + 1) a = fwdDiff F' n ξ := by
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (fwdDiff F n) (by linarith : a < a + 1)
    ((continuousOn_fwdDiff hcont n).mono fun _ hx ↦ hx.1)
    (fun _ hx ↦ (hasDerivAt_fwdDiff hderiv n hx.1).differentiableAt.differentiableWithinAt)
  rw [(hasDerivAt_fwdDiff hderiv n hξ.1).deriv, add_sub_cancel_left, div_one] at hslope
  exact ⟨ξ, hξ, hslope.symm⟩
private lemma fwdDiff_const_mul_rpow_step {c p a : ℝ} (ha : 0 < a) (k : ℕ) :
    ∃ ξ ∈ Set.Ioo a (a + 1), fwdDiff (fun x : ℝ ↦ c * x ^ p) (k + 1) a =
      fwdDiff (fun x : ℝ ↦ (c * p) * x ^ (p - 1)) k ξ := by
  have hcont : ContinuousOn (fun x : ℝ ↦ c * x ^ p) (Set.Ici a) := continuousOn_const.mul <|
    ContinuousOn.rpow_const continuousOn_id fun _ (hx : a ≤ _) ↦ Or.inl (lt_of_lt_of_le ha hx).ne'
  have hderiv : ∀ x > a, HasDerivAt (fun y : ℝ ↦ c * y ^ p) ((c * p) * x ^ (p - 1)) x :=
    fun x hx ↦ by
      convert (Real.hasDerivAt_rpow_const (p := p) (Or.inl (lt_trans ha hx).ne')).const_mul c
        using 1; ring
  exact fwdDiff_succ_eq_mvt hcont hderiv k
private lemma fwdDiff_pos_rpow_mvt (m : ℕ) : ∀ {c p a : ℝ}, 0 < a →
    ∃ ξ ∈ Set.Ioo a (a + ((m + 1 : ℕ) : ℝ)), fwdDiff (fun x : ℝ ↦ c * x ^ p) (m + 1) a =
      c * descPochhammer p (m + 1) * ξ ^ (p - ((m + 1 : ℕ) : ℝ)) := by
  induction m with
  | zero =>
    intro c p a ha; obtain ⟨ξ, hξ, h1⟩ := fwdDiff_const_mul_rpow_step (c := c) (p := p) ha 0
    refine ⟨ξ, by simpa using hξ, ?_⟩
    rw [h1]; simp only [fwdDiff, descPochhammer, zero_add, Nat.cast_one]; ring
  | succ m ih =>
    intro c p a ha
    obtain ⟨ξ₁, hξ₁, h1⟩ := fwdDiff_const_mul_rpow_step (c := c) (p := p) ha (m + 1)
    obtain ⟨ξ, hξ, h2⟩ := ih (c := c * p) (p := p - 1) (lt_trans ha hξ₁.1)
    refine ⟨ξ, ⟨lt_trans hξ₁.1 hξ.1, by push_cast at hξ ⊢; linarith [hξ₁.2, hξ.2]⟩, ?_⟩
    rw [h1, h2, show p - 1 - ((m + 1 : ℕ) : ℝ) = p - ((m + 1 + 1 : ℕ) : ℝ) by push_cast; ring]
    simp only [descPochhammer]; ring
private lemma fwdDiff_rpow_mvt {s a : ℝ} (hs : 0 < s) (ha : 0 ≤ a) (m : ℕ) :
    ∃ ξ ∈ Set.Ioo a (a + ((m + 2 : ℕ) : ℝ)), fwdDiff (fun x : ℝ ↦ x ^ s) (m + 2) a =
      descPochhammer s (m + 2) * ξ ^ (s - ((m + 2 : ℕ) : ℝ)) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ s) (Set.Ici a) :=
    ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hs.le
  have hderiv : ∀ x > a, HasDerivAt (fun y : ℝ ↦ y ^ s) (s * x ^ (s - 1)) x :=
    fun _ hx ↦ Real.hasDerivAt_rpow_const (Or.inl (lt_of_le_of_lt ha hx).ne')
  obtain ⟨ξ₁, hξ₁, h1⟩ := fwdDiff_succ_eq_mvt hcont hderiv (m + 1)
  obtain ⟨ξ, hξ, h2⟩ := fwdDiff_pos_rpow_mvt m (c := s) (p := s - 1) (lt_of_le_of_lt ha hξ₁.1)
  refine ⟨ξ, ⟨lt_trans hξ₁.1 hξ.1, by push_cast at hξ ⊢; linarith [hξ₁.2, hξ.2]⟩, ?_⟩
  rw [h1, h2, show s - 1 - ((m + 1 : ℕ) : ℝ) = s - ((m + 2 : ℕ) : ℝ) by push_cast; ring]
  simp only [descPochhammer]
private lemma sousaLiP_add_three_eq_neg_fwdDiff (β : ℝ) (k : ℕ) :
    sousaLiP β (k + 3) = -fwdDiff (fun x : ℝ ↦ x ^ (3 - β)) 4 (k : ℝ) := by
  simp only [sousaLiP_add_three, fwdDiff]; ring_nf
private lemma descPochhammer_four_pos {β : ℝ} (hβ : β ∈ Set.Ioo 1 2) :
    0 < descPochhammer (3 - β) 4 := by
  have heq : descPochhammer (3 - β) 4 =
      ((3 - β) * (3 - β - 1)) * ((3 - β - 2) * (3 - β - 3)) := by simp [descPochhammer]; ring
  rw [heq]; exact mul_pos (mul_pos (by linarith [hβ.2]) (by linarith [hβ.2]))
    (mul_pos_of_neg_of_neg (by linarith [hβ.1]) (by linarith [hβ.1]))
private lemma sousaLiP_add_three_neg {β : ℝ} (hβ : β ∈ Set.Ioo 1 2) (k : ℕ) :
    sousaLiP β (k + 3) < 0 := by
  rw [sousaLiP_add_three_eq_neg_fwdDiff]
  obtain ⟨ξ, hξ, h4⟩ := fwdDiff_rpow_mvt (s := 3 - β) (by linarith [hβ.2]) (Nat.cast_nonneg k) 2
  rw [h4]; exact neg_neg_of_pos (mul_pos (descPochhammer_four_pos hβ)
    (Real.rpow_pos_of_pos (lt_of_le_of_lt (Nat.cast_nonneg k) hξ.1) _))
private lemma sousaLiP_add_three_strictMono {β : ℝ} (hβ : β ∈ Set.Ioo 1 2) (k : ℕ) :
    sousaLiP β (k + 3) < sousaLiP β (k + 4) := by
  suffices 0 < sousaLiP β (k + 4) - sousaLiP β (k + 3) by linarith
  have hdiff : sousaLiP β (k + 4) - sousaLiP β (k + 3) =
      -fwdDiff (fun x : ℝ ↦ x ^ (3 - β)) 5 (k : ℝ) := by
    rw [show k + 4 = (k + 1) + 3 by omega, sousaLiP_add_three_eq_neg_fwdDiff,
      sousaLiP_add_three_eq_neg_fwdDiff, Nat.cast_add, Nat.cast_one]; simp only [fwdDiff]; ring
  obtain ⟨ξ, hξ, h5⟩ := fwdDiff_rpow_mvt (s := 3 - β) (by linarith [hβ.2]) (Nat.cast_nonneg k) 3
  have h5_eq : descPochhammer (3 - β) 5 = descPochhammer (3 - β) 4 * (3 - β - 4) := by
    simp only [descPochhammer]; ring
  rw [hdiff, h5, h5_eq]; exact neg_pos.mpr (mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (descPochhammer_four_pos hβ) (by linarith [hβ.1]))
    (Real.rpow_pos_of_pos (lt_of_le_of_lt (Nat.cast_nonneg k) hξ.1) _))
private lemma sousaLiHatW_one_neg {β : ℝ} (hβ : β ∈ Set.Ioo 1 2) : sousaLiHatW β 1 < 0 := by
  let s : ℝ := 3 - β
  have hs2 : s < 2 := by dsimp [s]; linarith [hβ.1]
  let g : ℝ → ℝ := fun t ↦ (3 : ℝ) ^ t - 4 * (2 : ℝ) ^ t + 7
  have hd (a : ℝ) (ha : 0 < a) (t : ℝ) : HasDerivAt (fun x ↦ a ^ x) (a ^ t * Real.log a) t :=
    (Real.hasStrictDerivAt_const_rpow ha t).hasDerivAt
  have hg_d : ∀ t, HasDerivAt g ((3 : ℝ) ^ t * Real.log 3 - 4 * ((2 : ℝ) ^ t * Real.log 2)) t :=
    fun t ↦ ((hd 3 (by norm_num) t).sub ((hd 2 zero_lt_two t).const_mul 4)).add_const 7
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g hs2
    (fun t _ ↦ (hg_d t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hg_d t).differentiableAt.differentiableWithinAt)
  rw [(hg_d c).deriv, show g 2 = 0 by dsimp [g]; norm_num, zero_sub] at hslope
  have hlog : 9 * Real.log 3 < 16 * Real.log 2 := by
    simpa [Real.log_pow] using
      Real.log_lt_log (by norm_num) (show (3 : ℝ) ^ 9 < 2 ^ 16 by norm_num)
  have h2pos : 0 < (2 : ℝ) ^ c := Real.rpow_pos_of_pos zero_lt_two c
  have hratio : 4 * (3 : ℝ) ^ c < 9 * (2 : ℝ) ^ c := by
    have hlt := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 3 / 2) hc.2
    rw [Real.div_rpow (by norm_num) zero_le_two, show (3 / 2 : ℝ) ^ (2 : ℝ) = 9 / 4 by norm_num,
      div_lt_iff₀ h2pos] at hlt; linarith
  have hd_neg : (3 : ℝ) ^ c * Real.log 3 - 4 * ((2 : ℝ) ^ c * Real.log 2) < 0 := by
    nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 3)]
  have hgs := (div_neg_iff.mp (hslope ▸ hd_neg)).resolve_left (by intro h; linarith [h.2])
  have hhat : sousaLiHatW β 1 = -g s := by
    simp only [sousaLiHatW_one, sousaLiP_zero, sousaLiP_two, g, s]; ring
  linarith [hgs.1]
private lemma sousaLiHatW_one_lt_two {β : ℝ} (hβ : β ∈ Set.Ioo 1 2) :
    sousaLiHatW β 1 < sousaLiHatW β 2 := by
  let s : ℝ := 3 - β
  have hs1 : 1 < s := by dsimp [s]; linarith [hβ.2]
  have hs2 : s < 2 := by dsimp [s]; linarith [hβ.1]
  let f : ℝ → ℝ := fun t ↦ (2 : ℝ) ^ t - 5 * (3 / 2 : ℝ) ^ t + 10 - 11 * (1 / 2 : ℝ) ^ t
  let f' : ℝ → ℝ := fun t ↦ (2 : ℝ) ^ t * Real.log 2 -
    5 * ((3 / 2 : ℝ) ^ t * Real.log (3 / 2)) - 11 * ((1 / 2 : ℝ) ^ t * Real.log (1 / 2))
  let f'' : ℝ → ℝ := fun t ↦ (2 : ℝ) ^ t * Real.log 2 * Real.log 2 -
    5 * ((3 / 2 : ℝ) ^ t * Real.log (3 / 2) * Real.log (3 / 2)) -
    11 * ((1 / 2 : ℝ) ^ t * Real.log (1 / 2) * Real.log (1 / 2))
  have hd (a : ℝ) (ha : 0 < a) (t : ℝ) : HasDerivAt (fun x ↦ a ^ x) (a ^ t * Real.log a) t :=
    (Real.hasStrictDerivAt_const_rpow ha t).hasDerivAt
  have hf_d : ∀ t : ℝ, HasDerivAt f (f' t) t := fun t ↦
    (((hd 2 zero_lt_two t).sub ((hd (3 / 2) (by norm_num) t).const_mul 5)).add_const 10).sub
      ((hd (1 / 2) (by norm_num) t).const_mul 11)
  have hf'_d : ∀ t : ℝ, HasDerivAt f' (f'' t) t := fun t ↦
    (((hd 2 zero_lt_two t).mul_const (Real.log 2)).sub
      (((hd (3 / 2) (by norm_num) t).mul_const (Real.log (3 / 2))).const_mul 5)).sub
      (((hd (1 / 2) (by norm_num) t).mul_const (Real.log (1 / 2))).const_mul 11)
  have hlog_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  have hlog32_lb : 7 * Real.log 2 < 12 * Real.log (3 / 2 : ℝ) := by
    simpa [Real.log_pow] using
      Real.log_lt_log (by norm_num) (show (2 : ℝ) ^ 7 < (3 / 2) ^ 12 by norm_num)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hf''_neg : ∀ t ∈ Set.Icc (1 : ℝ) 2, f'' t < 0 := fun t ht ↦ by
    have h2_ub := (Real.rpow_le_rpow_of_exponent_le one_le_two ht.2).trans_eq
      (show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num)
    have hhalf_lb : (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) ^ t := by
      have := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) ht.2
      norm_num at this; exact this
    have h32_lb := (show (3 / 2 : ℝ) = (3 / 2) ^ (1 : ℝ) by norm_num).trans_le
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) ht.1)
    have hsq : (49 / 144 : ℝ) * (Real.log 2) ^ 2 < (Real.log (3 / 2 : ℝ)) ^ 2 := by nlinarith
    have hrew : f'' t = ((2 : ℝ) ^ t - 11 * (1 / 2 : ℝ) ^ t) * (Real.log 2) ^ 2 -
        5 * ((3 / 2 : ℝ) ^ t * (Real.log (3 / 2 : ℝ)) ^ 2) := by dsimp [f'']; rw [hlog_half]; ring
    rw [hrew]; nlinarith [sq_pos_of_pos hlog2_pos]
  have hf'2_pos : 0 < f' 2 := by
    have h256 : 5 * Real.log 3 < 8 * Real.log 2 := by
      simpa [Real.log_pow] using
        Real.log_lt_log (by norm_num) (show (3 : ℝ) ^ 5 < 2 ^ 8 by norm_num)
    have hval : f' 2 = (9 / 4 : ℝ) * (8 * Real.log 2 - 5 * Real.log 3) := by
      dsimp [f']; rw [hlog_half, Real.log_div (by norm_num) (by norm_num)]; norm_num; ring
    rw [hval]; linarith
  obtain ⟨c₂, hc₂, hslope_f⟩ := exists_deriv_eq_slope f hs2
    (fun t _ ↦ (hf_d t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hf_d t).differentiableAt.differentiableWithinAt)
  obtain ⟨c₁, hc₁, hslope_f'⟩ := exists_deriv_eq_slope f' hc₂.2
    (fun t _ ↦ (hf'_d t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hf'_d t).differentiableAt.differentiableWithinAt)
  rw [(hf_d c₂).deriv, show f 2 = 0 by dsimp [f]; norm_num, zero_sub] at hslope_f
  rw [(hf'_d c₁).deriv] at hslope_f'
  have hfc₂_pos : 0 < f' c₂ := by
    have hneg := hslope_f' ▸ hf''_neg c₁ ⟨by linarith [hs1, hc₂.1, hc₁.1], hc₁.2.le⟩
    linarith [((div_neg_iff.mp hneg).resolve_left (by intro h; linarith [h.2, hc₂.2])).1]
  have hfs_neg : f s < 0 := by
    linarith [((div_pos_iff.mp (hslope_f ▸ hfc₂_pos)).resolve_right
      (by intro h; linarith [h.2])).1]
  have hdiff_eq : sousaLiHatW β 1 - sousaLiHatW β 2 = (2 : ℝ) ^ s * f s := by
    change sousaLiHatW β 1 - sousaLiHatW β (0 + 2) = (2 : ℝ) ^ s * f s
    rw [sousaLiHatW_one, sousaLiHatW_add_two, sousaLiP_zero, sousaLiP_two, sousaLiP_add_three]
    simp only [Nat.cast_zero, zero_add,
      Real.zero_rpow (show 3 - β ≠ 0 by linarith), Real.one_rpow, f, s]
    have hm (a : ℝ) (ha : 0 ≤ a) : (2 : ℝ) ^ (3 - β) * a ^ (3 - β) = (2 * a) ^ (3 - β) :=
      (Real.mul_rpow zero_le_two ha).symm
    have h4 := hm 2 zero_le_two; have h3 := hm (3 / 2) (by norm_num)
    have h1 := hm (1 / 2) (by norm_num); norm_num at h4 h3 h1; linarith
  linarith [mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos zero_lt_two s) hfs_neg]
private lemma sum_sousaLiP_eq_neg_fwdDiff_three {β : ℝ} (hβ : 3 - β ≠ 0) (d : ℕ) :
    ∑ k ∈ Finset.range (d + 3), sousaLiP β k = -fwdDiff (fun x : ℝ ↦ x ^ (3 - β)) 3 (d : ℝ) := by
  induction d with
  | zero => simp [Finset.sum_range_succ, fwdDiff, Real.zero_rpow hβ, Real.one_rpow]; ring_nf
  | succ d ih =>
    rw [show d + 1 + 3 = (d + 3) + 1 by omega, Finset.sum_range_succ, ih,
      sousaLiP_add_three_eq_neg_fwdDiff, Nat.cast_add, Nat.cast_one]; simp only [fwdDiff]; ring
private lemma sum_sousaLiP_mvt {β : ℝ} (hβ : β ∈ Set.Ioo 1 2) (d : ℕ) :
    ∃ ξ ∈ Set.Ioo (d : ℝ) ((d : ℝ) + ((1 + 2 : ℕ) : ℝ)),
      ∑ k ∈ Finset.range (d + 3), sousaLiP β k =
        ((3 - β) * (3 - β - 1) * (2 - (3 - β))) * ξ ^ (-β) := by
  have hs_pos : 0 < 3 - β := by linarith [hβ.2]
  obtain ⟨ξ, hξ, h3⟩ := fwdDiff_rpow_mvt hs_pos (Nat.cast_nonneg d) 1
  refine ⟨ξ, hξ, ?_⟩; rw [sum_sousaLiP_eq_neg_fwdDiff_three hs_pos.ne' d, h3,
    show 3 - β - ((1 + 2 : ℕ) : ℝ) = -β by push_cast; ring]; simp only [descPochhammer]; ring
/-- Zero total sum $\sum_{k=0}^\infty p_k^{(\beta)} = 0$ for $\beta \in (1, 2)$. -/
theorem hasSum_sousaLiP {β : ℝ} (hβ : β ∈ Set.Ioo 1 2) : HasSum (sousaLiP β) 0 := by
  have hβ_pos : 0 < β := by linarith [hβ.1]
  let C : ℝ := (3 - β) * (3 - β - 1) * (2 - (3 - β))
  have hC_pos : 0 < C :=
    mul_pos (mul_pos (by linarith [hβ.2]) (by linarith [hβ.2])) (by linarith [hβ.1])
  have ht : Filter.Tendsto (fun d : ℕ ↦ C * (d : ℝ) ^ (-β)) Filter.atTop (nhds 0) := by
    simpa using ((tendsto_rpow_neg_atTop hβ_pos).comp tendsto_natCast_atTop_atTop).const_mul C
  refine hasSum_zero_of_nonpos_from 3 (fun d ↦ (sousaLiP_add_three_neg hβ d).le) <|
    (Filter.tendsto_add_atTop_iff_nat 3).mp <|
      squeeze_zero_norm' (Filter.eventually_atTop.mpr ⟨1, fun d hd ↦ ?_⟩) ht
  obtain ⟨ξ, hξ, hval⟩ := sum_sousaLiP_mvt hβ d
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [Real.norm_eq_abs, hval,
    abs_of_pos (mul_pos hC_pos (Real.rpow_pos_of_pos (hd_pos.trans hξ.1) _))]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hd_pos hξ.1.le (by linarith)) hC_pos.le
/-- The Sousa–Li weights satisfy `IsSpatialSchemeWeights` for every $\beta \in (1, 2)$. -/
theorem isSpatialSchemeWeights_sousaLi {β : ℝ} (hβ : β ∈ Set.Ioo 1 2) :
    IsSpatialSchemeWeights β (sousaLiWeight β) := by
  let C : ℝ := (3 - β) * (3 - β - 1) * (2 - (3 - β))
  have hC_pos : 0 < C :=
    mul_pos (mul_pos (by linarith [hβ.2]) (by linarith [hβ.2])) (by linarith [hβ.1])
  refine isSpatialSchemeWeights_of_symmShift (sousaLiWeight_apply β) (sousaLiHatW_zero β)
    (sousaLiHatW_one β) (sousaLiHatW_add_two β) (sousaLiGamma_pos hβ)
    (by rw [sousaLiP_one]
        have := (Real.rpow_lt_rpow_of_exponent_lt one_lt_two
          (by linarith [hβ.1] : 3 - β < 2)).trans_eq (by norm_num : (2 : ℝ) ^ (2 : ℝ) = 4)
        linarith) (sousaLiHatW_one_neg hβ).le (fun k ↦ (sousaLiP_add_three_neg hβ k).le)
    (sousaLiHatW_one_lt_two hβ).le (fun k ↦ (sousaLiP_add_three_strictMono hβ k).le) hC_pos
    fun d ↦ ?_
  obtain ⟨ξ, hξ, hval⟩ := sum_sousaLiP_mvt hβ d; rw [hval]
  have hm1_pos : 0 < ((d + 2 : ℕ) : ℝ) + 1 := by positivity
  have hξ_ub : ξ ≤ ((d + 2 : ℕ) : ℝ) + 1 := by
    have : (d : ℝ) + ((1 + 2 : ℕ) : ℝ) = ((d + 2 : ℕ) : ℝ) + 1 := by push_cast; ring
    linarith [hξ.2]
  have hrpow_lb : (((d + 2 : ℕ) : ℝ) + 1) ^ (-β) ≤ ξ ^ (-β) :=
    Real.rpow_le_rpow_of_nonpos (lt_of_le_of_lt (Nat.cast_nonneg d) hξ.1) hξ_ub
      (by linarith [hβ.1])
  calc C = C * ((((d + 2 : ℕ) : ℝ) + 1) ^ β * (((d + 2 : ℕ) : ℝ) + 1) ^ (-β)) := by
          rw [← Real.rpow_add hm1_pos, add_neg_cancel, Real.rpow_zero, mul_one]
    _ = (((d + 2 : ℕ) : ℝ) + 1) ^ β * (C * (((d + 2 : ℕ) : ℝ) + 1) ^ (-β)) := by ring
    _ ≤ (((d + 2 : ℕ) : ℝ) + 1) ^ β * (C * ξ ^ (-β)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow_lb hC_pos.le)
          (Real.rpow_pos_of_pos hm1_pos β).le
end SousaLi

end Papers.arxiv_2404_13974
