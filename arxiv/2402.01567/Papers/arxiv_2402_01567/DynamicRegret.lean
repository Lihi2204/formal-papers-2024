module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwangjun Ahn, Zhiyu Zhang, Yunbum Kook, Yan
   Dai, "Understanding Adam Optimizer via Online Learning of Updates: Adam is FTRL in Disguise",
   arXiv:2402.01567 (v2), https://arxiv.org/abs/2402.01567. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_01567.ScaleFreeFtrl

/-!
# Discounted-to-Dynamic Regret and Dynamic Regret of `β`-FTRL (`arXiv:2402.01567v2`)

Discounted-to-dynamic regret conversion over interval partitions, adaptive `variation` and
path-length dynamic regret bounds for `β`-FTRL and `β`-FTRL`_D`, horizon-tuned corollaries, and
small-path counterexamples (`arXiv:2402.01567v2`), proved under standard Lean axioms.

## Main declarations (`main_ICML.tex`)

- `\label{lem:to_static}`, `\label{thm:discount_to_dynamic}`: `lem_to_static`,
  `thm_discount_to_dynamic`, `thm_discount_to_dynamic_partitionVariation`.
- `\label{thm:dftrl_formal}`, `\label{thm:dftrl-clip}`:
  `bddBelow_variationSet`, `thm_dftrl_formal`, `variation_le_singleton_sum`,
  `discountedVariance_le_div_one_sub`, `abs_discountedSum_le_div_one_sub`,
  `dftrl_dynamicRegret_le_general`, `thm_dftrl_explicit`, `thm_dftrl`, `thm_dftrl_clip_explicit`,
  `thm_dftrl_clip`.
- `\label{cor:discount_bound}`, `\label{cor:discount_unbound}`: `cor_discount_bound_explicit`,
  `cor_discount_bound`, `cor_discount_bound_optimal`, `cor_discount_unbound_explicit`,
  `cor_discount_unbound`, `cor_discount_unbound_optimal`, `cor_discount_unbound_beta_one_exact`,
  `cor_discount_unbound_beta_one`, `counterexample_cor_discount_bound_optimal_small_path`,
  `counterexample_cor_discount_unbound_small_path` (see `README.md#formalization-notes`).
-/

public section
namespace Papers.arxiv_2402_01567
open scoped BigOperators NNReal

/-! ### Subinterval static-to-discounted identity and discounted-to-dynamic conversion -/
private lemma sum_Icc_sub_pred (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ t ∈ Finset.Icc a b, (f t - f (t - 1)) = f b - f (a - 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; induction d with
  | zero => simp
  | succ k ih => rw [Nat.add_succ, Finset.sum_Icc_succ_top (by omega), ih (by omega),
      Nat.add_sub_cancel]; ring

/-- Subinterval conversion between static regret and `β`-discounted regret on `[a, b]`. -/
theorem lem_to_static (β : ℝ) (v Δ : ℕ → ℝ) (u : ℝ) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (∑ t ∈ Finset.Icc a b, v t * (Δ (t - 1) - u)) =
      (1 - β) * (∑ t ∈ Finset.Icc a b, discountedRegret β v Δ u t) +
        β * (discountedRegret β v Δ u b - discountedRegret β v Δ u (a - 1)) := by
  have hstep : ∀ t ∈ Finset.Icc a b, v t * (Δ (t - 1) - u) = (1 - β) * discountedRegret β v Δ u t +
      β * (discountedRegret β v Δ u t - discountedRegret β v Δ u (t - 1)) := fun t ht ↦ by
    have hrec := discountedRegret_succ β v Δ u (t - 1)
    rw [Nat.sub_add_cancel (ha.trans (Finset.mem_Icc.mp ht).1)] at hrec; linarith
  rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_Icc_sub_pred (fun t ↦ discountedRegret β v Δ u t) hab]

private lemma IntervalPartition.one_le_a {T : ℕ} (P : IntervalPartition T) : ∀ i, 1 ≤ P.a i
  | ⟨0, _⟩ => by rw [P.first_eq]
  | ⟨j + 1, hk⟩ => by rw [P.contiguous j hk]; omega
private lemma discountedRegret_sub_discountedRegret (β : ℝ) (v Δ : ℕ → ℝ) (u₁ u₂ : ℝ) (b : ℕ) :
    discountedRegret β v Δ u₁ b - discountedRegret β v Δ u₂ b =
      (∑ t ∈ Finset.Icc 1 b, β ^ (b - t) * v t) * (u₂ - u₁) := by
  rw [discountedRegret_eq_sum, discountedRegret_eq_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Algorithm-independent discounted-to-dynamic regret conversion over `P : IntervalPartition T`. -/
theorem thm_discount_to_dynamic (β : ℝ) {T : ℕ} (v Δ u : ℕ → ℝ)
    (P : IntervalPartition T) (uBar : Fin P.N → ℝ) :
    dynamicRegret1D v Δ u T =
      β * discountedRegret β v Δ (uBar ⟨P.N - 1, Nat.sub_lt P.hN zero_lt_one⟩) T +
        (1 - β) * (∑ i : Fin P.N, ∑ t ∈ Finset.Icc (P.a i) (P.b i),
          discountedRegret β v Δ (uBar i) t) +
        β * (∑ i : Fin (P.N - 1),
          (∑ t ∈ Finset.Icc 1 (P.b ⟨i.val, by omega⟩), β ^ (P.b ⟨i.val, by omega⟩ - t) * v t) *
            (uBar ⟨i.val + 1, by omega⟩ - uBar ⟨i.val, by omega⟩)) +
        ∑ i : Fin P.N, ∑ t ∈ Finset.Icc (P.a i) (P.b i), v t * (uBar i - u (t - 1)) := by
  rw [dynamicRegret1D_eq_sum, ← P.sum_blocks_eq]
  trans ∑ i : Fin P.N, ((1 - β) * (∑ t ∈ Finset.Icc (P.a i) (P.b i),
      discountedRegret β v Δ (uBar i) t) + β * (discountedRegret β v Δ (uBar i) (P.b i) -
      discountedRegret β v Δ (uBar i) (P.a i - 1)) +
      ∑ t ∈ Finset.Icc (P.a i) (P.b i), v t * (uBar i - u (t - 1)))
  · exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_congr rfl fun t _ ↦ (by ring :
      v t * (Δ (t - 1) - u (t - 1)) = v t * (Δ (t - 1) - uBar i) + v t * (uBar i - u (t - 1))),
      Finset.sum_add_distrib, lem_to_static β v Δ (uBar i) (P.one_le_a i) (P.le_endpoints i)]
  have hprefix : ∀ (k : ℕ) (hk : k < P.N), (∑ i : Fin (k + 1),
      (discountedRegret β v Δ (uBar ⟨i.val, by omega⟩) (P.b ⟨i.val, by omega⟩) -
        discountedRegret β v Δ (uBar ⟨i.val, by omega⟩) (P.a ⟨i.val, by omega⟩ - 1))) =
      discountedRegret β v Δ (uBar ⟨k, hk⟩) (P.b ⟨k, hk⟩) +
        ∑ j : Fin k, (discountedRegret β v Δ (uBar ⟨j.val, by omega⟩) (P.b ⟨j.val, by omega⟩) -
          discountedRegret β v Δ (uBar ⟨j.val + 1, by omega⟩) (P.b ⟨j.val, by omega⟩)) := by
    intro k; induction k with
    | zero => intro _; simp [P.first_eq]
    | succ m ih =>
      intro hk; (conv_lhs => rw [Fin.sum_univ_castSucc]); (conv_rhs => rw [Fin.sum_univ_castSucc])
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.lt_of_succ_lt hk), P.contiguous m hk, Nat.add_sub_cancel]; ring
  have hN := P.hN; have hlast := hprefix (P.N - 1) (Nat.sub_lt hN zero_lt_one)
  rw [P.last_eq] at hlast
  have hlhs : (∑ i : Fin P.N, (discountedRegret β v Δ (uBar i) (P.b i) -
        discountedRegret β v Δ (uBar i) (P.a i - 1))) = ∑ i : Fin (P.N - 1 + 1),
      (discountedRegret β v Δ (uBar ⟨i.val, by omega⟩) (P.b ⟨i.val, by omega⟩) -
        discountedRegret β v Δ (uBar ⟨i.val, by omega⟩) (P.a ⟨i.val, by omega⟩ - 1)) :=
    Fintype.sum_equiv (finCongr (Nat.sub_add_cancel hN).symm) _ _ fun _ ↦ rfl
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hlhs,
    hlast, Finset.sum_congr rfl fun _ _ ↦ discountedRegret_sub_discountedRegret β v Δ _ _ _]; ring

/-- Discounted-to-dynamic regret conversion folded in terms of `partitionVariation`. -/
theorem thm_discount_to_dynamic_partitionVariation (β : ℝ) {T : ℕ} (v Δ u : ℕ → ℝ)
    (P : IntervalPartition T) (uBar : Fin P.N → ℝ) :
    dynamicRegret1D v Δ u T =
      β * discountedRegret β v Δ (uBar ⟨P.N - 1, Nat.sub_lt P.hN zero_lt_one⟩) T +
        (1 - β) * (∑ i : Fin P.N, ∑ t ∈ Finset.Icc (P.a i) (P.b i),
          discountedRegret β v Δ (uBar i) t) + partitionVariation β v u P uBar := by
  rw [thm_discount_to_dynamic β v Δ u P uBar, partitionVariation_eq]; ring

/-! ### Adaptive `variation` dynamic regret bound for `β`-FTRL -/
private noncomputable def dftrlFormalPrefix (α β U : ℝ) (v : ℕ → ℝ) (T : ℕ) : ℝ :=
  (U ^ 2 / (2 * α) + Real.sqrt 2 * α) * (β * Real.sqrt (discountedVariance β v T) +
    (1 - β) * ∑ t ∈ Finset.Icc 1 T, Real.sqrt (discountedVariance β v t)) +
  2 * β * (maxAbsOn (dftrl α β v) T * maxAbsOn (fun t ↦ β ^ (T - t) * v t) T) +
  2 * (1 - β) * ∑ t ∈ Finset.Icc 1 T,
    maxAbsOn (dftrl α β v) t * maxAbsOn (fun s ↦ β ^ (t - s) * v s) t
private lemma dftrl_dynamicRegret_le_add_partitionVariation {α β U : ℝ} (hα : 0 < α)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) {T : ℕ} (v u : ℕ → ℝ)
    (P : IntervalPartition T) (uBar : Fin P.N → ℝ) (huBar : ∀ i : Fin P.N, |uBar i| ≤ U) :
    dynamicRegret1D v (dftrl α β v) u T ≤
      dftrlFormalPrefix α β U v T + partitionVariation β v u P uBar := by
  have hT : 1 ≤ T := P.last_eq ▸ (P.one_le_a _).trans (P.le_endpoints _)
  let g : ℕ → ℝ := fun t ↦ (U ^ 2 / (2 * α) + Real.sqrt 2 * α) *
    Real.sqrt (discountedVariance β v t) +
      2 * (maxAbsOn (dftrl α β v) t * maxAbsOn (fun s ↦ β ^ (t - s) * v s) t)
  have hbound : ∀ (w : ℝ), |w| ≤ U → ∀ {t : ℕ}, 1 ≤ t →
      discountedRegret β v (dftrl α β v) w t ≤ g t := fun w hw {t} ht ↦ by
    have hw2 : w ^ 2 ≤ U ^ 2 := (sq_abs w).symm ▸ pow_le_pow_left₀ (abs_nonneg w) hw 2
    linarith [thm_dftrl_discount_regret hα hβ0 hβ1 ht v w, mul_le_mul_of_nonneg_right
      (by linarith [div_le_div_of_nonneg_right hw2 (by positivity : 0 ≤ 2 * α)] :
        w ^ 2 / (2 * α) + Real.sqrt 2 * α ≤ U ^ 2 / (2 * α) + Real.sqrt 2 * α)
      (Real.sqrt_nonneg (discountedVariance β v t))]
  have hblocks := (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ Finset.sum_le_sum (g := g)
    fun _ ht ↦ hbound (uBar i) (huBar i)
      ((P.one_le_a i).trans (Finset.mem_Icc.mp ht).1)).trans_eq (P.sum_blocks_eq g)
  have hm1 := mul_le_mul_of_nonneg_left
    (hbound _ (huBar ⟨P.N - 1, Nat.sub_lt P.hN zero_lt_one⟩) hT) hβ0.le
  have hm2 := mul_le_mul_of_nonneg_left hblocks (sub_nonneg.mpr hβ1)
  rw [thm_discount_to_dynamic_partitionVariation β v (dftrl α β v) u P uBar]
  dsimp [dftrlFormalPrefix, g] at hm1 hm2 ⊢
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hm2; linarith

/-- Lower-boundedness of `variationSet β v u U T` for `β ∈ (0, 1]`. -/
theorem bddBelow_variationSet {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (v u : ℕ → ℝ) (U : ℝ) (T : ℕ) : BddBelow (variationSet β v u U T) := by
  refine ⟨dynamicRegret1D v (dftrl 1 β v) u T - dftrlFormalPrefix 1 β U v T, fun x hx ↦ ?_⟩
  rcases mem_variationSet_iff.mp hx with ⟨P, uBar, huBar, rfl⟩
  linarith [dftrl_dynamicRegret_le_add_partitionVariation zero_lt_one hβ0 hβ1 v u P uBar huBar]

/-- Adaptive dynamic regret bound for `β`-FTRL in terms of `discountedVariance` and `variation`. -/
theorem thm_dftrl_formal {α β U : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {T : ℕ} (hT : 1 ≤ T) (v u : ℕ → ℝ) (hu : ∀ t < T, |u t| ≤ U) :
    dynamicRegret1D v (dftrl α β v) u T ≤
      (U ^ 2 / (2 * α) + Real.sqrt 2 * α) * (β * Real.sqrt (discountedVariance β v T) +
        (1 - β) * ∑ t ∈ Finset.Icc 1 T, Real.sqrt (discountedVariance β v t)) +
      2 * β * (maxAbsOn (dftrl α β v) T * maxAbsOn (fun t ↦ β ^ (T - t) * v t) T) +
      2 * (1 - β) * (∑ t ∈ Finset.Icc 1 T,
        maxAbsOn (dftrl α β v) t * maxAbsOn (fun s ↦ β ^ (t - s) * v s) t) +
      variation β v u U T := by
  have hle_inf : dynamicRegret1D v (dftrl α β v) u T - dftrlFormalPrefix α β U v T ≤
      variation β v u U T := variation_eq_sInf β v u U T ▸
    le_csInf (variationSet_nonempty β v u ((abs_nonneg _).trans (hu 0 hT)) hT) fun x hx ↦ by
      rcases mem_variationSet_iff.mp hx with ⟨P, uBar, huBar, rfl⟩
      linarith [dftrl_dynamicRegret_le_add_partitionVariation hα hβ0 hβ1 v u P uBar huBar]
  dsimp [dftrlFormalPrefix] at hle_inf; linarith

private def singletonPartition {T : ℕ} (hT : 1 ≤ T) : IntervalPartition T :=
  ⟨T, hT, fun i ↦ i.val + 1, fun i ↦ i.val + 1, rfl, Nat.sub_add_cancel hT,
    fun _ ↦ le_rfl, fun _ _ ↦ rfl⟩
private lemma singletonPartition_intra {T : ℕ} (hT : 1 ≤ T) (v u : ℕ → ℝ) :
    (∑ i : Fin (singletonPartition hT).N,
      ∑ t ∈ Finset.Icc ((singletonPartition hT).a i) ((singletonPartition hT).b i),
        v t * (u i.val - u (t - 1))) = 0 :=
  Finset.sum_eq_zero fun _ _ ↦ by simp [singletonPartition]
private lemma singletonPartition_inter {T : ℕ} (hT : 1 ≤ T) (β : ℝ) (v u : ℕ → ℝ) :
    (∑ i : Fin ((singletonPartition hT).N - 1),
      (∑ t ∈ Finset.Icc 1 ((singletonPartition hT).b ⟨i.val, by omega⟩),
        β ^ ((singletonPartition hT).b ⟨i.val, by omega⟩ - t) * v t) * (u (i.val + 1) - u i.val)) =
      ∑ t ∈ Finset.range (T - 1),
        (∑ s ∈ Finset.Icc 1 (t + 1), β ^ (t + 1 - s) * v s) * (u (t + 1) - u t) := by
  simp only [singletonPartition]
  exact Fin.sum_univ_eq_sum_range
    (fun t ↦ (∑ s ∈ Finset.Icc 1 (t + 1), β ^ (t + 1 - s) * v s) * (u (t + 1) - u t)) (T - 1)

/-- Singleton-partition upper bound on `variation β v u U T` for `β ∈ (0, 1]` and `|u_t| ≤ U`. -/
theorem variation_le_singleton_sum {β U : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {T : ℕ} (hT : 1 ≤ T) (v u : ℕ → ℝ) (hu : ∀ t < T, |u t| ≤ U) :
    variation β v u U T ≤ β * ∑ t ∈ Finset.range (T - 1),
      (∑ s ∈ Finset.Icc 1 (t + 1), β ^ (t + 1 - s) * v s) * (u (t + 1) - u t) := by
  have hcs := csInf_le (bddBelow_variationSet hβ0 hβ1 v u U T)
    (mem_variationSet_iff.mpr ⟨singletonPartition hT, fun i ↦ u i.val, fun i ↦ hu i.val i.isLt,
      rfl⟩)
  rw [← variation_eq_sInf] at hcs
  exact hcs.trans_eq (by rw [partitionVariation_eq, singletonPartition_intra, add_zero,
    singletonPartition_inter])

/-! ### Path-length dynamic regret bounds on unbounded and bounded domains -/
private lemma sqrt_two_le_three_halves : Real.sqrt 2 ≤ 3 / 2 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
private lemma beta_mul_le_of_le {β a b : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hab : a ≤ b) (hb : 0 ≤ b) : β * a ≤ b :=
  (mul_le_mul_of_nonneg_left hab hβ0).trans (mul_le_of_le_one_left hb hβ1)
private lemma sum_Icc_const_real {T : ℕ} (c : ℝ) : ∑ _t ∈ Finset.Icc 1 T, c = (T : ℝ) * c := by
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
private lemma regret_and_maxAbsOn_eq_zero_of_forall_zero {v Δ u : ℕ → ℝ} {T : ℕ}
    (h0 : ∀ t ∈ Finset.Icc 1 T, v t = 0) :
    dynamicRegret1D v Δ u T = 0 ∧ maxAbsOn v T = 0 :=
  ⟨by rw [dynamicRegret1D_eq_sum]; exact Finset.sum_eq_zero fun t ht ↦ by simp [h0 t ht],
   le_antisymm ((maxAbsOn_le_iff le_rfl).mpr fun t ht ↦ by simp [h0 t ht]) (maxAbsOn_nonneg v T)⟩
private lemma pathLength_real_eq (u : ℕ → ℝ) (T : ℕ) :
    Optimization.pathLength u T = ∑ t ∈ Finset.range (T - 1), |u (t + 1) - u t| := by
  rw [Optimization.pathLength_def]; exact Finset.sum_congr rfl fun _ _ ↦ Real.norm_eq_abs _
private lemma sum_mul_sub_le_pathLength {f u : ℕ → ℝ} {B : ℝ} {T : ℕ}
    (hf : ∀ t, t + 1 ≤ T → f (t + 1) ≤ B) :
    ∑ t ∈ Finset.range (T - 1), f (t + 1) * |u (t + 1) - u t| ≤
      B * Optimization.pathLength u T := by
  rw [pathLength_real_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have := Finset.mem_range.mp ht; exact hf t (by omega)
private lemma sum_Icc_pow_sub_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : ℕ) :
    ∑ s ∈ Finset.Icc 1 t, r ^ (t - s) ≤ 1 / (1 - r) := by
  induction t with
  | zero => simp; linarith
  | succ m ih =>
    have hmul : ∑ s ∈ Finset.Icc 1 m, r ^ (m + 1 - s) = r * ∑ s ∈ Finset.Icc 1 m, r ^ (m - s) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s hs ↦ by
        rw [Nat.succ_sub (Finset.mem_Icc.mp hs).2, pow_succ']
    rw [Finset.sum_Icc_succ_top (by omega), Nat.sub_self, pow_zero, hmul]
    linarith [mul_le_mul_of_nonneg_left ih hr0,
      (show r * (1 / (1 - r)) + 1 = 1 / (1 - r) by field_simp [ne_of_gt (sub_pos.mpr hr1)]; ring)]

/-- Geometric-series bound `discountedVariance β v t ≤ G^2 / (1 - β)` for `β ∈ (0, 1)`, `t ≤ T`. -/
theorem discountedVariance_le_div_one_sub {β : ℝ} (_hβ0 : 0 < β) (hβ1 : β < 1)
    (v : ℕ → ℝ) {t T : ℕ} (ht : t ≤ T) :
    discountedVariance β v t ≤ maxAbsOn v T ^ 2 / (1 - β) := by
  have hle : discountedVariance β v t ≤
      (∑ s ∈ Finset.Icc 1 t, (β ^ 2) ^ (t - s)) * maxAbsOn v T ^ 2 := by
    rw [discountedVariance_eq_sum, Finset.sum_mul]; refine Finset.sum_le_sum fun s hs ↦ ?_
    have hv : v s ^ 2 ≤ maxAbsOn v T ^ 2 := (sq_abs (v s)).symm ▸
      pow_le_pow_left₀ (abs_nonneg _) (abs_le_maxAbsOn v (Finset.Icc_subset_Icc_right ht hs)) 2
    rw [show (β ^ (t - s) * v s) ^ 2 = (β ^ 2) ^ (t - s) * v s ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left hv (pow_nonneg (sq_nonneg β) _)
  have hgeom := (sum_Icc_pow_sub_le (sq_nonneg β) (by nlinarith) t).trans
    (one_div_le_one_div_of_le (sub_pos.mpr hβ1) (by nlinarith))
  exact hle.trans ((mul_le_mul_of_nonneg_right hgeom (sq_nonneg _)).trans_eq (by ring))
private lemma sqrt_discountedVariance_le_div_sqrt {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (v : ℕ → ℝ) {t T : ℕ} (ht : t ≤ T) :
    Real.sqrt (discountedVariance β v t) ≤ maxAbsOn v T / Real.sqrt (1 - β) :=
  (Real.sqrt_le_sqrt (discountedVariance_le_div_one_sub hβ0 hβ1 v ht)).trans_eq
    (by rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (maxAbsOn_nonneg v T)])

/-- Geometric-series bound `|∑_{s = 1}^t β^{t - s} v_s| ≤ G / (1 - β)` for `β ∈ (0, 1)`, `t ≤ T`. -/
theorem abs_discountedSum_le_div_one_sub {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (v : ℕ → ℝ) {t T : ℕ} (ht : t ≤ T) :
    |∑ s ∈ Finset.Icc 1 t, β ^ (t - s) * v s| ≤ maxAbsOn v T / (1 - β) := by
  refine ((Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun s hs ↦ ?_).trans_eq
    (Finset.sum_mul _ _ _).symm)).trans ((mul_le_mul_of_nonneg_right
      (sum_Icc_pow_sub_le hβ0.le hβ1 t) (maxAbsOn_nonneg v T)).trans_eq (by ring))
  rw [abs_mul, abs_of_pos (pow_pos hβ0 _)]
  exact mul_le_mul_of_nonneg_left
    (abs_le_maxAbsOn v (Finset.Icc_subset_Icc_right ht hs)) (pow_pos hβ0 _).le
private lemma maxAbsOn_discounted_le_maxAbsOn {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (v : ℕ → ℝ) {t T : ℕ} (ht : t ≤ T) :
    maxAbsOn (fun s ↦ β ^ (t - s) * v s) t ≤ maxAbsOn v T := by
  refine (maxAbsOn_le_iff (maxAbsOn_nonneg v T)).mpr fun s hs ↦ ?_
  rw [abs_mul, abs_of_pos (pow_pos hβ0 _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hβ0.le hβ1)).trans
    (abs_le_maxAbsOn v (Finset.Icc_subset_Icc_right ht hs))
private lemma one_sub_beta_bounds {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    1 ≤ 1 / Real.sqrt (1 - β) ∧ 1 - β ≤ Real.sqrt (1 - β) := by
  have h1β_pos : 0 < 1 - β := sub_pos.mpr hβ1
  have hle1 : Real.sqrt (1 - β) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  refine ⟨(one_le_div (Real.sqrt_pos.mpr h1β_pos)).mpr hle1, ?_⟩
  simpa using (Real.mul_self_sqrt h1β_pos.le).symm.trans_le
    (mul_le_of_le_one_left (Real.sqrt_nonneg _) hle1)

/-- `β`-general dynamic regret bound (`β ∈ (0, 1]`) under `discountedMaxRatio β v T ≤ M`. -/
theorem dftrl_dynamicRegret_le_general {α β M : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {T : ℕ} (hT : 1 ≤ T) (v u : ℕ → ℝ) (hM : discountedMaxRatio β v T ≤ M)
    (hu : ∀ t < T, |u t| ≤ α * M) :
    dynamicRegret1D v (dftrl α β v) u T ≤
      (α * M ^ 2 / 2 + Real.sqrt 2 * α) * (Real.sqrt (discountedVariance β v T) +
        (1 - β) * ∑ t ∈ Finset.Icc 1 T, Real.sqrt (discountedVariance β v t)) +
      2 * α * M * maxAbsOn v T * (1 + (1 - β) * (T : ℝ)) +
      M * ∑ t ∈ Finset.range (T - 1),
        Real.sqrt (discountedVariance β v (t + 1)) * |u (t + 1) - u t| := by
  have hM0 : 0 ≤ M := (discountedMaxRatio_nonneg β v T).trans hM
  have hformal := thm_dftrl_formal hα hβ0 hβ1 hT v u hu
  rw [show (α * M) ^ 2 / (2 * α) = α * M ^ 2 / 2 by field_simp [ne_of_gt hα]] at hformal
  have hvar1 := mul_le_mul_of_nonneg_left
    (by nlinarith [Real.sqrt_nonneg (discountedVariance β v T)] :
      β * Real.sqrt (discountedVariance β v T) + (1 - β) * ∑ t ∈ Finset.Icc 1 T,
        Real.sqrt (discountedVariance β v t) ≤ Real.sqrt (discountedVariance β v T) +
        (1 - β) * ∑ t ∈ Finset.Icc 1 T, Real.sqrt (discountedVariance β v t))
    (by positivity : 0 ≤ α * M ^ 2 / 2 + Real.sqrt 2 * α)
  have hmax_dftrl : maxAbsOn (dftrl α β v) T ≤ α * M :=
    (maxAbsOn_le_iff (by positivity)).mpr fun _ hs ↦
      (abs_dftrl_le_mul_discountedMaxRatio hα.le β v hs).trans (mul_le_mul_of_nonneg_left hM hα.le)
  have hprod_le : ∀ t ≤ T, maxAbsOn (dftrl α β v) t * maxAbsOn (fun s ↦ β ^ (t - s) * v s) t ≤
      α * M * maxAbsOn v T := fun t ht ↦
    mul_le_mul ((maxAbsOn_mono (dftrl α β v) ht).trans hmax_dftrl)
      (maxAbsOn_discounted_le_maxAbsOn hβ0 hβ1 v ht) (maxAbsOn_nonneg _ t) (by positivity)
  have h2 := (Finset.sum_le_sum fun t ht ↦ hprod_le t (Finset.mem_Icc.mp ht).2).trans_eq
    (sum_Icc_const_real (α * M * maxAbsOn v T))
  have hvariation : variation β v u (α * M) T ≤ M * ∑ t ∈ Finset.range (T - 1),
      Real.sqrt (discountedVariance β v (t + 1)) * |u (t + 1) - u t| := by
    refine (variation_le_singleton_sum hβ0 hβ1 hT v u hu).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun t ht ↦ ?_
    have ht1 : t + 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨by omega,
      by have := Finset.mem_range.mp ht; omega⟩
    have h1 := (abs_discountedSum_le_discountedMaxRatio_mul_sqrt hβ0 v ht1).trans
      (mul_le_mul_of_nonneg_right hM (Real.sqrt_nonneg _))
    exact beta_mul_le_of_le hβ0.le hβ1 (((le_abs_self _).trans_eq (abs_mul _ _)).trans
      ((mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans_eq (by ring))) (by positivity)
  nlinarith [hprod_le T le_rfl, sub_nonneg.mpr hβ1,
    mul_nonneg (mul_nonneg hα.le hM0) (maxAbsOn_nonneg v T)]

private theorem dftrl_dynamicRegret_le_explicit_of_le {α β M : ℝ} (hα : 0 < α)
    (hβ0 : 0 < β) (hβ1 : β < 1) {T : ℕ} (hT : 1 ≤ T) (v u : ℕ → ℝ)
    (hM : discountedMaxRatio β v T ≤ M) (hu : ∀ t < T, |u t| ≤ α * M) :
    dynamicRegret1D v (dftrl α β v) u T ≤ (5 / 2 + Real.sqrt 2) *
      (((α * M ^ 2 + M * Optimization.pathLength u T) * maxAbsOn v T) / Real.sqrt (1 - β) +
        Real.sqrt (1 - β) * (α * M ^ 2 * maxAbsOn v T * (T : ℝ))) := by
  classical
  set G := maxAbsOn v T; set P := Optimization.pathLength u T
  by_cases hex : ∃ t ∈ Finset.Icc 1 T, v t ≠ 0
  · have h1M : 1 ≤ M := (one_le_discountedMaxRatio_of_exists_ne_zero v hex).trans hM
    have hM0 : 0 ≤ M := zero_le_one.trans h1M; have hG_nn : 0 ≤ G := maxAbsOn_nonneg v T
    have h1β_pos : 0 < 1 - β := sub_pos.mpr hβ1; have hsqrt_pos := Real.sqrt_pos.mpr h1β_pos
    rcases one_sub_beta_bounds hβ0 hβ1 with ⟨hone_le_inv_sqrt, h1β_le_sqrt⟩
    have hgen := dftrl_dynamicRegret_le_general hα hβ0 hβ1.le hT v u hM hu
    set S := (α * M ^ 2 * G) / Real.sqrt (1 - β) + Real.sqrt (1 - β) * (α * M ^ 2 * G * (T : ℝ))
    have hsum_V : Real.sqrt (discountedVariance β v T) +
        (1 - β) * ∑ t ∈ Finset.Icc 1 T, Real.sqrt (discountedVariance β v t) ≤
        G / Real.sqrt (1 - β) + Real.sqrt (1 - β) * G * (T : ℝ) := by
      have hVsum := (Finset.sum_le_sum fun t ht ↦ sqrt_discountedVariance_le_div_sqrt hβ0 hβ1 v
        (T := T) (Finset.mem_Icc.mp ht).2).trans_eq (sum_Icc_const_real (G / Real.sqrt (1 - β)))
      have hsimp : (1 - β) * ((T : ℝ) * (G / Real.sqrt (1 - β))) =
          Real.sqrt (1 - β) * G * (T : ℝ) := by
        field_simp [ne_of_gt hsqrt_pos]; rw [Real.sq_sqrt h1β_pos.le]; ring
      linarith [sqrt_discountedVariance_le_div_sqrt hβ0 hβ1 v (t := T) le_rfl,
        mul_le_mul_of_nonneg_left hVsum h1β_pos.le]
    have hcoef_le : α * M ^ 2 / 2 + Real.sqrt 2 * α ≤ (1 / 2 + Real.sqrt 2) * (α * M ^ 2) := by
      have hm := mul_le_mul_of_nonneg_left (by nlinarith : 1 ≤ M ^ 2)
        (mul_nonneg (Real.sqrt_nonneg 2) hα.le)
      linarith [show (Real.sqrt 2 * α) * M ^ 2 = Real.sqrt 2 * (α * M ^ 2) by ring]
    have hpart1 := (mul_le_mul hcoef_le hsum_V (add_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg h1β_pos.le (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)))
      (by positivity)).trans_eq (show (1 / 2 + Real.sqrt 2) * (α * M ^ 2) *
        (G / Real.sqrt (1 - β) + Real.sqrt (1 - β) * G * (T : ℝ)) =
        (1 / 2 + Real.sqrt 2) * S by dsimp [S]; ring)
    have hpart2 : 2 * α * M * G * (1 + (1 - β) * (T : ℝ)) ≤ 2 * S := by
      have hm := mul_le_mul (by nlinarith [mul_nonneg hα.le hG_nn, (by nlinarith : M ≤ M ^ 2)] :
        α * M * G ≤ α * M ^ 2 * G) (add_le_add hone_le_inv_sqrt (mul_le_mul_of_nonneg_right
          h1β_le_sqrt (Nat.cast_nonneg T))) (by positivity) (by positivity)
      dsimp [S]; linarith [show α * M ^ 2 * G * (1 / Real.sqrt (1 - β) +
        Real.sqrt (1 - β) * (T : ℝ)) = S by dsimp [S]; ring]
    have hpart3 := (mul_le_mul_of_nonneg_left (sum_mul_sub_le_pathLength
      (f := fun k ↦ Real.sqrt (discountedVariance β v k)) fun t ht ↦
      sqrt_discountedVariance_le_div_sqrt hβ0 hβ1 v ht) hM0).trans_eq
      (show M * (G / Real.sqrt (1 - β) * Optimization.pathLength u T) =
        (M * P * G) / Real.sqrt (1 - β) by ring)
    have halg : (1 / 2 + Real.sqrt 2) * S + 2 * S +
        (5 / 2 + Real.sqrt 2) * ((M * P * G) / Real.sqrt (1 - β)) = (5 / 2 + Real.sqrt 2) *
        (((α * M ^ 2 + M * P) * G) / Real.sqrt (1 - β) +
          Real.sqrt (1 - β) * (α * M ^ 2 * G * (T : ℝ))) := by dsimp [S]; ring
    nlinarith [hgen, hpart1, hpart2, hpart3, halg, Real.sqrt_nonneg 2,
      div_nonneg (mul_nonneg (mul_nonneg hM0 (Optimization.pathLength_nonneg u T)) hG_nn)
        hsqrt_pos.le]
  · push Not at hex; rcases regret_and_maxAbsOn_eq_zero_of_forall_zero hex with ⟨hR, hG⟩
    rw [hR]; dsimp only [G]; rw [hG]; simp

/-- Explicit path-length dynamic regret bound for unconstrained `β`-FTRL (`β ∈ (0, 1)`). -/
theorem thm_dftrl_explicit {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1)
    {T : ℕ} (hT : 1 ≤ T) (v u : ℕ → ℝ) (hu : ∀ t < T, |u t| ≤ α * discountedMaxRatio β v T) :
    let Mβ := discountedMaxRatio β v T; let G := maxAbsOn v T; let P := Optimization.pathLength u T
    dynamicRegret1D v (dftrl α β v) u T ≤
      (5 / 2 + Real.sqrt 2) * (((α * Mβ ^ 2 + Mβ * P) * G) / Real.sqrt (1 - β) +
        Real.sqrt (1 - β) * (α * Mβ ^ 2 * G * (T : ℝ))) :=
  dftrl_dynamicRegret_le_explicit_of_le hα hβ0 hβ1 hT v u le_rfl hu

/-- Universal-constant path-length dynamic regret bound for unconstrained `β`-FTRL. -/
theorem thm_dftrl :
    ∃ C > 0, ∀ {α β : ℝ}, 0 < α → 0 < β → β < 1 → ∀ {T : ℕ}, 1 ≤ T → ∀ (v u : ℕ → ℝ),
      (∀ t < T, |u t| ≤ α * discountedMaxRatio β v T) →
      let Mβ := discountedMaxRatio β v T; let G := maxAbsOn v T
      let P := Optimization.pathLength u T
      dynamicRegret1D v (dftrl α β v) u T ≤ C * (((α * Mβ ^ 2 + Mβ * P) * G) / Real.sqrt (1 - β) +
        Real.sqrt (1 - β) * (α * Mβ ^ 2 * G * (T : ℝ))) :=
  ⟨5 / 2 + Real.sqrt 2, by positivity,
    fun {_ _} hα hβ0 hβ1 {_} hT v u hu ↦ thm_dftrl_explicit hα hβ0 hβ1 hT v u hu⟩

/-- Explicit path-length dynamic regret bound for `[-D, D]`-clipped `β`-FTRL`_D` (`α = D > 0`). -/
theorem thm_dftrl_clip_explicit {D β : ℝ} (hD : 0 < D) (hβ0 : 0 < β) (hβ1 : β < 1)
    {T : ℕ} (hT : 1 ≤ T) (v u : ℕ → ℝ) (hu : ∀ t < T, |u t| ≤ D) :
    dynamicRegret1D v (dftrlClip D D β v) u T ≤ 4 * (D * maxAbsOn v T / Real.sqrt (1 - β)) +
      maxAbsOn v T * Optimization.pathLength u T / (1 - β) +
      4 * (Real.sqrt (1 - β) * D * maxAbsOn v T * (T : ℝ)) := by
  set G := maxAbsOn v T; set P := Optimization.pathLength u T
  have hG_nn : 0 ≤ G := maxAbsOn_nonneg v T; have h1β_pos : 0 < 1 - β := sub_pos.mpr hβ1
  have hsqrt_pos : 0 < Real.sqrt (1 - β) := Real.sqrt_pos.mpr h1β_pos
  let B0 : ℝ := 4 * (D * G / Real.sqrt (1 - β))
  have hB0_nn := mul_nonneg (by norm_num : (0 : ℝ) ≤ 4)
    (div_nonneg (mul_nonneg hD.le hG_nn) hsqrt_pos.le)
  have hDG_le : D * G ≤ D * G / Real.sqrt (1 - β) := by
    simpa [div_eq_mul_inv] using
      mul_le_mul_of_nonneg_left (one_sub_beta_bounds hβ0 hβ1).1 (mul_nonneg hD.le hG_nn)
  have hdisc_bd : ∀ {w : ℝ}, |w| ≤ D → ∀ {t : ℕ}, 1 ≤ t → t ≤ T →
      discountedRegret β v (dftrlClip D D β v) w t ≤ B0 := fun {w} hw {t} ht1 htT ↦ by
    have hw2 : w ^ 2 ≤ D ^ 2 := (sq_abs w).symm ▸ pow_le_pow_left₀ (abs_nonneg w) hw 2
    have hdiv : w ^ 2 / (2 * D) ≤ D / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hc1 : w ^ 2 / (2 * D) + Real.sqrt 2 * D ≤ 2 * D := by
      linarith [mul_le_mul_of_nonneg_right sqrt_two_le_three_halves hD.le]
    dsimp [B0]; linarith [thm_dftrl_clip_discount_regret hD.le hD hβ0 hβ1.le ht1 v hw,
      mul_le_mul hc1 (sqrt_discountedVariance_le_div_sqrt hβ0 hβ1 v htT)
        (Real.sqrt_nonneg _) (by positivity),
      mul_le_mul_of_nonneg_left (maxAbsOn_discounted_le_maxAbsOn hβ0 hβ1.le v htT)
        (by positivity : 0 ≤ 2 * D),
      show 2 * D * (G / Real.sqrt (1 - β)) = 2 * (D * G / Real.sqrt (1 - β)) by ring]
  have hconv := thm_discount_to_dynamic β v (dftrlClip D D β v) u
    (singletonPartition hT) (fun i ↦ u i.val)
  rw [singletonPartition_intra hT v u, add_zero, singletonPartition_inter hT β v u] at hconv
  have hinter := beta_mul_le_of_le hβ0.le hβ1.le ((Finset.sum_le_sum fun t (_ : t ∈ Finset.range
      (T - 1)) ↦ (le_abs_self ((∑ s ∈ Finset.Icc 1 (t + 1), β ^ (t + 1 - s) * v s) *
        (u (t + 1) - u t))).trans_eq (abs_mul _ _)).trans ((sum_mul_sub_le_pathLength
          (f := fun k ↦ |∑ s ∈ Finset.Icc 1 k, β ^ (k - s) * v s|)
          fun _ ht ↦ abs_discountedSum_le_div_one_sub hβ0 hβ1 v ht).trans_eq (by ring)))
    (div_nonneg (mul_nonneg (maxAbsOn_nonneg v T) (Optimization.pathLength_nonneg u T)) h1β_pos.le)
  have hT_term : β * discountedRegret β v (dftrlClip D D β v) (u (⟨(singletonPartition hT).N - 1,
      Nat.sub_lt (singletonPartition hT).hN zero_lt_one⟩ : Fin _).val) T ≤ B0 :=
    beta_mul_le_of_le hβ0.le hβ1.le (hdisc_bd (hu _ (Nat.sub_lt hT zero_lt_one)) hT le_rfl) hB0_nn
  have hblk := (Finset.sum_le_sum (s := Finset.univ) fun (i : Fin (singletonPartition hT).N) _ ↦
    Finset.sum_le_sum (s := Finset.Icc ((singletonPartition hT).a i) ((singletonPartition hT).b i))
      (f := fun t ↦ discountedRegret β v (dftrlClip D D β v) (u i.val) t) (g := fun _ ↦ B0)
      fun t ht ↦ hdisc_bd (hu i.val i.isLt)
        (((singletonPartition hT).one_le_a i).trans (Finset.mem_Icc.mp ht).1)
        ((Finset.mem_Icc.mp ht).2.trans i.isLt)).trans_eq
    (by rw [(singletonPartition hT).sum_blocks_eq, sum_Icc_const_real])
  have hsimp : (1 - β) * ((T : ℝ) * B0) = 4 * (Real.sqrt (1 - β) * D * G * (T : ℝ)) := by
    dsimp [B0]; field_simp [ne_of_gt hsqrt_pos]; rw [Real.sq_sqrt h1β_pos.le]; ring
  linarith [mul_le_mul_of_nonneg_left hblk h1β_pos.le,
    show maxAbsOn v T / (1 - β) * Optimization.pathLength u T = G * P / (1 - β) by ring]

/-- Universal-constant path-length dynamic regret bound for `[-D, D]`-clipped `β`-FTRL`_D`. -/
theorem thm_dftrl_clip :
    ∃ C > 0, ∀ {D β : ℝ}, 0 < D → 0 < β → β < 1 → ∀ {T : ℕ}, 1 ≤ T →
      ∀ (v u : ℕ → ℝ), (∀ t < T, |u t| ≤ D) →
        let G := maxAbsOn v T; let P := Optimization.pathLength u T
        dynamicRegret1D v (dftrlClip D D β v) u T ≤
          C * (D * G / Real.sqrt (1 - β) + G * P / (1 - β) + Real.sqrt (1 - β) * D * G * (T : ℝ)) :=
  ⟨4, by norm_num, fun {D β} hD hβ0 hβ1 {T} hT v u hu ↦ by
    linarith [thm_dftrl_clip_explicit hD hβ0 hβ1 hT v u hu,
      div_nonneg (mul_nonneg (maxAbsOn_nonneg v T) (Optimization.pathLength_nonneg u T))
        (sub_nonneg.mpr hβ1.le)]⟩

/-! ### Horizon-tuned corollaries and small-path sharpness counterexamples -/
private lemma rpow_mul_neg_eq_one {x : ℝ} (hx : 0 < x) (p : ℝ) : x ^ p * x ^ (-p) = 1 := by
  rw [← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero]

/-- Explicit 3-term dynamic regret bound for `β`-FTRL`_D` with `β = 1 - c T^{-2/3} > 0`. -/
theorem cor_discount_bound_explicit {c D : ℝ} (hc : 0 < c) (hD : 0 < D)
    {T : ℕ} (hT : 1 ≤ T) (hβ : 0 < 1 - c * (T : ℝ) ^ (-(2 / 3 : ℝ)))
    (v u : ℕ → ℝ) (hu : ∀ t < T, |u t| ≤ D) :
    let β := 1 - c * (T : ℝ) ^ (-(2 / 3 : ℝ)); let G := maxAbsOn v T
    let P := Optimization.pathLength u T
    dynamicRegret1D v (dftrlClip D D β v) u T ≤
      4 * (D * G * (T : ℝ) ^ (1 / 3 : ℝ) / Real.sqrt c) + P * G * (T : ℝ) ^ (2 / 3 : ℝ) / c +
        4 * (Real.sqrt c * D * G * (T : ℝ) ^ (2 / 3 : ℝ)) := by
  intro β G P; have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  have hrpow_pos : 0 < (T : ℝ) ^ (-(2 / 3 : ℝ)) := Real.rpow_pos_of_pos hT_pos _
  refine (thm_dftrl_clip_explicit hD hβ (by linarith [mul_pos hc hrpow_pos]) hT v u hu).trans_eq ?_
  have h1β : 1 - β = c * (T : ℝ) ^ (-(2 / 3 : ℝ)) := by dsimp [β]; ring
  have hsqrt_1β : Real.sqrt (1 - β) = Real.sqrt c * (T : ℝ) ^ (-(1 / 3 : ℝ)) := by
    rw [h1β, Real.sqrt_mul hc.le, show Real.sqrt ((T : ℝ) ^ (-(2 / 3 : ℝ))) =
      (T : ℝ) ^ (-(1 / 3 : ℝ)) by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT_pos.le]; norm_num]
  have ht3 : (T : ℝ) ^ (-(1 / 3 : ℝ)) * (T : ℝ) = (T : ℝ) ^ (2 / 3 : ℝ) := by
    (conv_lhs => arg 2; rw [← Real.rpow_one (T : ℝ)]); rw [← Real.rpow_add hT_pos]; norm_num
  dsimp only [G, P]; change 4 * (D * G / Real.sqrt (1 - β)) + G * P / (1 - β) +
    4 * (Real.sqrt (1 - β) * D * G * (T : ℝ)) = _
  rw [hsqrt_1β, h1β, show Real.sqrt c * (T : ℝ) ^ (-(1 / 3 : ℝ)) * D * G * (T : ℝ) =
    Real.sqrt c * D * G * ((T : ℝ) ^ (-(1 / 3 : ℝ)) * (T : ℝ)) by ring, ht3]
  field_simp [ne_of_gt hc, ne_of_gt (Real.sqrt_pos.mpr hc),
    ne_of_gt (Real.rpow_pos_of_pos hT_pos (-(1 / 3 : ℝ))), ne_of_gt hrpow_pos]
  have h1 := rpow_mul_neg_eq_one hT_pos (1 / 3); have h2 := rpow_mul_neg_eq_one hT_pos (2 / 3)
  linear_combination -4 * D * G * c * (T : ℝ) ^ (-(2 / 3 : ℝ)) * h1 -
    P * G * Real.sqrt c * (T : ℝ) ^ (-(1 / 3 : ℝ)) * h2

/-- `O(D G T^{2/3} √c (1 + c^{-3/2} P / D))` bound for `β`-FTRL`_D` (`β = 1 - c T^{-2/3} > 0`). -/
theorem cor_discount_bound (c : ℝ) (hc : 0 < c) :
    ∃ C > 0, ∀ {D : ℝ}, 0 < D → ∀ {T : ℕ}, 1 ≤ T →
      0 < 1 - c * (T : ℝ) ^ (-(2 / 3 : ℝ)) → ∀ (v u : ℕ → ℝ), (∀ t < T, |u t| ≤ D) →
        let β := 1 - c * (T : ℝ) ^ (-(2 / 3 : ℝ)); let G := maxAbsOn v T
        let P := Optimization.pathLength u T
        dynamicRegret1D v (dftrlClip D D β v) u T ≤
          C * (D * G * (T : ℝ) ^ (2 / 3 : ℝ) * Real.sqrt c * (1 + c ^ (-(3 / 2 : ℝ)) * P / D)) := by
  refine ⟨4 * (1 + c⁻¹), by positivity, fun {D} hD {T} hT hβ v u hu ↦ ?_⟩
  have hexp := cor_discount_bound_explicit hc hD hT hβ v u hu
  dsimp only at hexp ⊢; set G := maxAbsOn v T; set P := Optimization.pathLength u T
  have hG_nn : 0 ≤ G := maxAbsOn_nonneg v T
  have hP_nn : 0 ≤ P := Optimization.pathLength_nonneg u T
  have hrhs : D * G * (T : ℝ) ^ (2 / 3 : ℝ) * Real.sqrt c * (1 + c ^ (-(3 / 2 : ℝ)) * P / D) =
      Real.sqrt c * D * G * (T : ℝ) ^ (2 / 3 : ℝ) + P * G * (T : ℝ) ^ (2 / 3 : ℝ) / c := by
    rw [show D * G * (T : ℝ) ^ (2 / 3 : ℝ) * Real.sqrt c * (1 + c ^ (-(3 / 2 : ℝ)) * P / D) =
      Real.sqrt c * D * G * (T : ℝ) ^ (2 / 3 : ℝ) +
        (D / D) * G * (T : ℝ) ^ (2 / 3 : ℝ) * (Real.sqrt c * c ^ (-(3 / 2 : ℝ))) * P by ring,
      div_self (ne_of_gt hD), Real.sqrt_eq_rpow, ← Real.rpow_add hc,
      show (1 / 2 : ℝ) + -(3 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]; ring
  have hterm1 : D * G * (T : ℝ) ^ (1 / 3 : ℝ) / Real.sqrt c ≤
      c⁻¹ * (Real.sqrt c * D * G * (T : ℝ) ^ (2 / 3 : ℝ)) :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (Nat.one_le_cast.mpr hT) (by norm_num : (1 / 3 : ℝ) ≤ 2 / 3)) (mul_nonneg hD.le hG_nn))
      (Real.sqrt_nonneg c)).trans_eq (by
        field_simp [ne_of_gt hc, ne_of_gt (Real.sqrt_pos.mpr hc)]; rw [Real.sq_sqrt hc.le])
  have hpos1 : 0 ≤ P * G * (T : ℝ) ^ (2 / 3 : ℝ) / c := by positivity
  have hpos2 : 0 ≤ Real.sqrt c * D * G * (T : ℝ) ^ (2 / 3 : ℝ) := by positivity
  rw [hrhs]; nlinarith [hexp, hterm1, inv_nonneg.mpr hc.le]

/-- Optimal-tuning `O(D^{2/3} G P^{1/3} T^{2/3})` bound when `D T^{-1/2} ≤ P < D T`. -/
theorem cor_discount_bound_optimal {D : ℝ} (hD : 0 < D) {T : ℕ} (hT : 1 ≤ T)
    (v u : ℕ → ℝ) (hP_lo : D * (T : ℝ) ^ (-(1 / 2 : ℝ)) ≤ Optimization.pathLength u T)
    (hP_hi : Optimization.pathLength u T < D * (T : ℝ)) (hu : ∀ t < T, |u t| ≤ D) :
    let P := Optimization.pathLength u T; let c := (P / D) ^ (2 / 3 : ℝ)
    let β := 1 - c * (T : ℝ) ^ (-(2 / 3 : ℝ))
    (0 < β ∧ β < 1) ∧ dynamicRegret1D v (dftrlClip D D β v) u T ≤
      9 * (D ^ (2 / 3 : ℝ) * maxAbsOn v T * P ^ (1 / 3 : ℝ) * (T : ℝ) ^ (2 / 3 : ℝ)) := by
  intro P c β; have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  have hP_pos : 0 < P := lt_of_lt_of_le (by positivity) hP_lo
  have hPD_pos : 0 < P / D := div_pos hP_pos hD
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hPD_pos _
  have hβ0 : 0 < β := by
    have hp := (mul_lt_mul_of_pos_right (Real.rpow_lt_rpow hPD_pos.le
      ((div_lt_iff₀' hD).mpr hP_hi) (by norm_num)) (Real.rpow_pos_of_pos hT_pos _)).trans_eq
      (rpow_mul_neg_eq_one hT_pos (2 / 3))
    dsimp [β]; linarith
  refine ⟨⟨hβ0, by
    dsimp [β]; linarith [mul_pos hc_pos (Real.rpow_pos_of_pos hT_pos (-(2 / 3 : ℝ)))]⟩, ?_⟩
  have hexp := cor_discount_bound_explicit hc_pos hD hT hβ0 v u hu
  dsimp only at hexp; set G := maxAbsOn v T
  set R := D ^ (2 / 3 : ℝ) * G * P ^ (1 / 3 : ℝ) * (T : ℝ) ^ (2 / 3 : ℝ)
  have hsqrt_c : Real.sqrt c = (P / D) ^ (1 / 3 : ℝ) := by
    dsimp [c]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hPD_pos.le]; norm_num
  have hrpow23 : ∀ {x : ℝ}, 0 < x → x ^ (2 / 3 : ℝ) * x ^ (1 / 3 : ℝ) = x := fun hx ↦ by
    rw [← Real.rpow_add hx, show (2 / 3 : ℝ) + 1 / 3 = 1 by norm_num, Real.rpow_one]
  have hterm3 : Real.sqrt c * D * G * (T : ℝ) ^ (2 / 3 : ℝ) = R := by
    dsimp [R]; rw [hsqrt_c, Real.div_rpow hP_pos.le hD.le]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hD _)]; (conv_lhs => rw [← hrpow23 hD]); ring
  have hterm2 : P * G * (T : ℝ) ^ (2 / 3 : ℝ) / c = R := by
    dsimp [c, R]; rw [Real.div_rpow hP_pos.le hD.le]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hD _), ne_of_gt (Real.rpow_pos_of_pos hP_pos _)]
    (conv_lhs => rw [← hrpow23 hP_pos]); ring
  have hterm1 : D * G * (T : ℝ) ^ (1 / 3 : ℝ) / Real.sqrt c ≤ R := by
    have hc_lo : (T : ℝ) ^ (-(1 / 3 : ℝ)) ≤ c := by
      dsimp [c]; rw [show (-(1 / 3 : ℝ)) = -(1 / 2 : ℝ) * (2 / 3 : ℝ) by norm_num,
        Real.rpow_mul hT_pos.le]
      exact Real.rpow_le_rpow (by positivity) ((le_div_iff₀' hD).mpr hP_lo) (by norm_num)
    rw [← hterm3, div_le_iff₀ (Real.sqrt_pos.mpr hc_pos), show Real.sqrt c * D * G *
      (T : ℝ) ^ (2 / 3 : ℝ) * Real.sqrt c = D * G * ((Real.sqrt c * Real.sqrt c) *
        (T : ℝ) ^ (2 / 3 : ℝ)) by ring, Real.mul_self_sqrt hc_pos.le,
      show (1 / 3 : ℝ) = -(1 / 3 : ℝ) + 2 / 3 by norm_num, Real.rpow_add hT_pos]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc_lo (by positivity))
      (mul_nonneg hD.le (maxAbsOn_nonneg v T))
  linarith [hexp, hterm1, hterm2, hterm3]

private def ceV (t : ℕ) : ℝ := if t = 1 then 1 else 0
private def ceU (ε : ℝ) (t : ℕ) : ℝ := if t = 0 then -1 else -1 + ε
private lemma ce_props {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (∀ t < 2, |ceU ε t| ≤ 1) ∧ Optimization.pathLength (ceU ε) 2 = ε ∧ maxAbsOn ceV 2 = 1 ∧
      (∀ β ∈ Set.Ioc (0 : ℝ) 1, discountedMaxRatio β ceV 2 ≤ 1) ∧
      (∀ {Δ : ℕ → ℝ}, Δ 0 = 0 → dynamicRegret1D ceV Δ (ceU ε) 2 = 1) := by
  refine ⟨fun t _ ↦ ?_, ?_, ?_, fun β hβ ↦ ?_, fun hΔ0 ↦ ?_⟩
  · simp only [ceU]; split_ifs <;> simp [abs_le]; constructor <;> linarith
  · rw [pathLength_real_eq]; simp [ceU, abs_of_pos hε0]
  · rw [maxAbsOn_succ, maxAbsOn_succ, maxAbsOn_zero]; simp [ceV]
  · rw [discountedMaxRatio_def, ← Real.coe_toNNReal 1 zero_le_one, NNReal.coe_le_coe,
      Finset.sup_le_iff]
    intro t ht; rcases Finset.mem_Icc.mp ht with ⟨_, _⟩; refine Real.toNNReal_le_toNNReal ?_
    rcases (by omega : t = 1 ∨ t = 2) with rfl | rfl
    · rw [discountedRatio_eq, discountedVariance_eq_sum]; simp [ceV]
    · rw [discountedRatio_eq, discountedVariance_eq_sum, Finset.sum_Icc_succ_top (by norm_num),
        Finset.sum_Icc_succ_top (by norm_num)]
      simp [ceV, abs_of_pos hβ.1, Real.sqrt_sq hβ.1.le, div_self (ne_of_gt hβ.1)]
  · rw [dynamicRegret1D_succ, dynamicRegret1D_succ, dynamicRegret1D_zero]; simp [ceV, ceU, hΔ0]
private lemma mul_inv_two_add_one_lt_one {A x : ℝ} (hA : 0 ≤ A) (hx0 : 0 ≤ x)
    (hx : x ≤ 1 / (2 * (A + 1))) : A * x < 1 := by
  have hK : 0 < A + 1 := by linarith
  have hle := (mul_le_mul (by linarith : A ≤ A + 1) hx hx0 hK.le).trans_eq
    (by field_simp [ne_of_gt hK] : (A + 1) * (1 / (2 * (A + 1))) = 1 / 2)
  linarith

/-- Counterexample refuting a single-term `O(D^{2/3} G P^{1/3} T^{2/3})` bound as `P → 0⁺`. -/
theorem counterexample_cor_discount_bound_optimal_small_path :
    ¬ ∃ C > 0, ∀ (D : ℝ), 0 < D → ∀ (T : ℕ), 2 ≤ T → ∀ (v u : ℕ → ℝ),
      (∀ t < T, |u t| ≤ D) → 0 < Optimization.pathLength u T → ∃ β ∈ Set.Ioo (0 : ℝ) 1,
        dynamicRegret1D v (dftrlClip D D β v) u T ≤ C * (D ^ (2 / 3 : ℝ) * maxAbsOn v T *
          (Optimization.pathLength u T) ^ (1 / 3 : ℝ) * (T : ℝ) ^ (2 / 3 : ℝ)) := by
  rintro ⟨C, hC_pos, hall⟩
  let A : ℝ := C * (2 : ℝ) ^ (2 / 3 : ℝ); let ε : ℝ := min 1 ((1 / (2 * (A + 1))) ^ 3)
  have hε_pos : 0 < ε := lt_min zero_lt_one (by positivity)
  rcases ce_props hε_pos (min_le_left _ _) with ⟨hu_bd, hP, hG, _, hR⟩
  obtain ⟨β, _, hle⟩ := hall 1 zero_lt_one 2 le_rfl ceV (ceU ε) hu_bd (by rwa [hP])
  have hε_rpow : ε ^ (1 / 3 : ℝ) ≤ 1 / (2 * (A + 1)) :=
    (Real.rpow_le_rpow hε_pos.le (min_le_right _ _) (by norm_num)).trans_eq (by
      rw [show ((1 / (2 * (A + 1))) ^ 3 : ℝ) = (1 / (2 * (A + 1))) ^ (3 : ℝ) by norm_cast,
        ← Real.rpow_mul (by positivity)]; norm_num)
  rw [hR (dftrlClip_zero 1 1 β ceV), hG, hP, Real.one_rpow] at hle; push_cast at hle
  linarith [mul_inv_two_add_one_lt_one (by dsimp [A]; positivity) (by positivity) hε_rpow,
    show C * (1 * 1 * ε ^ (1 / 3 : ℝ) * (2 : ℝ) ^ (2 / 3 : ℝ)) = A * ε ^ (1 / 3 : ℝ) by
      dsimp [A]; ring]

/-- Explicit dynamic regret bound for unconstrained `β`-FTRL under `β = 1 - c T^{-1} > 0`. -/
theorem cor_discount_unbound_explicit {c α M : ℝ} (hc : 0 < c) (hα : 0 < α)
    {T : ℕ} (hT : 1 ≤ T) (hβ : 0 < 1 - c * (T : ℝ)⁻¹)
    (v u : ℕ → ℝ) (henv : ∀ β ∈ Set.Ioc (0 : ℝ) 1, discountedMaxRatio β v T ≤ M)
    (hu : ∀ t < T, |u t| ≤ α * M) :
    let β := 1 - c * (T : ℝ)⁻¹; let G := maxAbsOn v T; let P := Optimization.pathLength u T
    dynamicRegret1D v (dftrl α β v) u T ≤
      4 * ((α * M ^ 2 + M * P) * G * Real.sqrt (T : ℝ) / Real.sqrt c +
        Real.sqrt c * α * M ^ 2 * G * Real.sqrt (T : ℝ)) := by
  intro β G P; have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  have hβ1 : β < 1 := by dsimp [β]; linarith [mul_pos hc (inv_pos.mpr hT_pos)]
  have hM_le : discountedMaxRatio β v T ≤ M := henv β ⟨hβ, hβ1.le⟩
  have hM0 : 0 ≤ M := (discountedMaxRatio_nonneg β v T).trans hM_le
  have hG_nn : 0 ≤ G := maxAbsOn_nonneg v T
  have hP_nn : 0 ≤ P := Optimization.pathLength_nonneg u T
  have hsum_nn : 0 ≤ ((α * M ^ 2 + M * P) * G) / Real.sqrt (1 - β) +
      Real.sqrt (1 - β) * (α * M ^ 2 * G * (T : ℝ)) := by positivity
  refine ((dftrl_dynamicRegret_le_explicit_of_le hα hβ hβ1 hT v u hM_le hu).trans
    (mul_le_mul_of_nonneg_right (by linarith [sqrt_two_le_three_halves] : 5 / 2 + Real.sqrt 2 ≤ 4)
      hsum_nn)).trans_eq ?_
  dsimp only [G, P]; change 4 * (((α * M ^ 2 + M * P) * G) / Real.sqrt (1 - β) +
    Real.sqrt (1 - β) * (α * M ^ 2 * G * (T : ℝ))) = _
  rw [show 1 - β = c / (T : ℝ) by dsimp [β]; ring, Real.sqrt_div hc.le]
  field_simp [ne_of_gt (Real.sqrt_pos.mpr hc), ne_of_gt (Real.sqrt_pos.mpr hT_pos)]
  rw [Real.sq_sqrt hT_pos.le]; ring

/-- `O(α M^2 G √T √c (1 + c⁻¹ P / (α M)))` bound for `β`-FTRL with `β = 1 - c T⁻¹ > 0`. -/
theorem cor_discount_unbound (c : ℝ) (hc : 0 < c) :
    ∃ C > 0, ∀ {α M : ℝ}, 0 < α → 0 ≤ M → ∀ {T : ℕ}, 1 ≤ T →
      0 < 1 - c * (T : ℝ)⁻¹ → ∀ (v u : ℕ → ℝ),
        (∀ β ∈ Set.Ioc (0 : ℝ) 1, discountedMaxRatio β v T ≤ M) → (∀ t < T, |u t| ≤ α * M) →
        let β := 1 - c * (T : ℝ)⁻¹; let G := maxAbsOn v T; let P := Optimization.pathLength u T
        dynamicRegret1D v (dftrl α β v) u T ≤
          C * (α * M ^ 2 * G * Real.sqrt (T : ℝ) * Real.sqrt c * (1 + c⁻¹ * P / (α * M))) := by
  refine ⟨4 * (2 + c⁻¹), by positivity, fun {α M} hα hM {T} hT hβ v u henv hu ↦ ?_⟩
  dsimp only; rcases eq_or_lt_of_le hM with rfl | hM_pos
  · have hv0 : ∀ t ∈ Finset.Icc 1 T, v t = 0 := fun t ht ↦ by
      by_contra hne; linarith [one_le_discountedMaxRatio_of_exists_ne_zero (β := 1) v ⟨t, ht, hne⟩,
        henv 1 ⟨zero_lt_one, le_rfl⟩]
    rw [(regret_and_maxAbsOn_eq_zero_of_forall_zero hv0).1]; simp
  · have hexp := cor_discount_unbound_explicit hc hα hT hβ v u henv hu
    dsimp only at hexp; set G := maxAbsOn v T; set P := Optimization.pathLength u T
    have hG_nn : 0 ≤ G := maxAbsOn_nonneg v T
    have hP_nn : 0 ≤ P := Optimization.pathLength_nonneg u T
    have hdiff : 4 * (2 + c⁻¹) * (α * M ^ 2 * G * Real.sqrt (T : ℝ) * Real.sqrt c *
        (1 + c⁻¹ * P / (α * M))) - 4 * ((α * M ^ 2 + M * P) * G * Real.sqrt (T : ℝ) / Real.sqrt c +
        Real.sqrt c * α * M ^ 2 * G * Real.sqrt (T : ℝ)) =
        4 * (Real.sqrt c * α * M ^ 2 * G * Real.sqrt (T : ℝ) +
          (1 + c⁻¹) * (M * P * G * Real.sqrt (T : ℝ) / Real.sqrt c)) := by
      field_simp [ne_of_gt hc, ne_of_gt (Real.sqrt_pos.mpr hc), ne_of_gt hα, ne_of_gt hM_pos]
      rw [Real.sq_sqrt hc.le]; ring
    have hpos : 0 ≤ 4 * (Real.sqrt c * α * M ^ 2 * G * Real.sqrt (T : ℝ) +
        (1 + c⁻¹) * (M * P * G * Real.sqrt (T : ℝ) / Real.sqrt c)) := by positivity
    linarith [hexp, hdiff]

/-- Optimal-tuning `O(√α M^{3/2} G √(P T))` bound for `β`-FTRL when `α M ≤ P < α M T`. -/
theorem cor_discount_unbound_optimal {α M : ℝ} (hα : 0 < α) (hM : 0 < M)
    {T : ℕ} (hT : 1 ≤ T) (v u : ℕ → ℝ) (hP_lo : α * M ≤ Optimization.pathLength u T)
    (hP_hi : Optimization.pathLength u T < α * M * (T : ℝ))
    (henv : ∀ β ∈ Set.Ioc (0 : ℝ) 1, discountedMaxRatio β v T ≤ M) (hu : ∀ t < T, |u t| ≤ α * M) :
    let P := Optimization.pathLength u T; let c := P / (α * M); let β := 1 - c * (T : ℝ)⁻¹
    (0 < β ∧ β < 1) ∧ dynamicRegret1D v (dftrl α β v) u T ≤
      12 * (Real.sqrt α * M ^ (3 / 2 : ℝ) * maxAbsOn v T * Real.sqrt (P * (T : ℝ))) := by
  intro P c β; have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  have hP_pos : 0 < P := lt_of_lt_of_le (mul_pos hα hM) hP_lo
  have hc_pos : 0 < c := div_pos hP_pos (mul_pos hα hM)
  have hβ0 : 0 < β := sub_pos.mpr (by
    dsimp [c]; rw [← div_eq_mul_inv, div_lt_one hT_pos, div_lt_iff₀' (mul_pos hα hM)]; linarith)
  refine ⟨⟨hβ0, by dsimp [β]; linarith [mul_pos hc_pos (inv_pos.mpr hT_pos)]⟩, ?_⟩
  have hexp := cor_discount_unbound_explicit hc_pos hα hT hβ0 v u henv hu
  dsimp only at hexp; set G := maxAbsOn v T
  have hstep := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by nlinarith : α * M ^ 2 + M * P ≤ 2 * M * P) (maxAbsOn_nonneg v T))
    (Real.sqrt_nonneg (T : ℝ))) (Real.sqrt_nonneg c)
  refine (hexp.trans (by linarith [hstep] : _ ≤ 4 * (2 * M * P * G * Real.sqrt (T : ℝ) /
      Real.sqrt c + Real.sqrt c * α * M ^ 2 * G * Real.sqrt (T : ℝ)))).trans_eq ?_
  have hM32 : M ^ (3 / 2 : ℝ) = M * Real.sqrt M := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hM.le (by norm_num)]; norm_num
  dsimp only [c]; rw [Real.sqrt_div hP_pos.le, Real.sqrt_mul hα.le, hM32, Real.sqrt_mul hP_pos.le]
  field_simp [ne_of_gt (Real.sqrt_pos.mpr hP_pos), ne_of_gt (Real.sqrt_pos.mpr hα),
    ne_of_gt (Real.sqrt_pos.mpr hM)]
  rw [Real.sq_sqrt hP_pos.le, Real.sq_sqrt hα.le, Real.sq_sqrt hM.le]; ring

/-- Exact undiscounted (`β = 1`) dynamic regret bound for `dftrl α 1 v`. -/
theorem cor_discount_unbound_beta_one_exact {α M : ℝ} (hα : 0 < α)
    {T : ℕ} (hT : 1 ≤ T) (v u : ℕ → ℝ) (hM : discountedMaxRatio 1 v T ≤ M)
    (hu : ∀ t < T, |u t| ≤ α * M) :
    dynamicRegret1D v (dftrl α 1 v) u T ≤
      (α * M ^ 2 / 2 + Real.sqrt 2 * α) * Real.sqrt (discountedVariance 1 v T) +
        2 * α * M * maxAbsOn v T + M * ∑ t ∈ Finset.range (T - 1),
          Real.sqrt (discountedVariance 1 v (t + 1)) * |u (t + 1) - u t| := by
  simpa using dftrl_dynamicRegret_le_general hα zero_lt_one le_rfl hT v u hM hu

/-- Undiscounted (`β = 1`) `O(M G P √T)` dynamic regret bound for `dftrl α 1 v` when `α M ≤ P`. -/
theorem cor_discount_unbound_beta_one {α M : ℝ} (hα : 0 < α)
    {T : ℕ} (hT : 1 ≤ T) (v u : ℕ → ℝ) (hM : discountedMaxRatio 1 v T ≤ M)
    (hP : α * M ≤ Optimization.pathLength u T) (hu : ∀ t < T, |u t| ≤ α * M) :
    dynamicRegret1D v (dftrl α 1 v) u T ≤
      5 * (M * maxAbsOn v T * Optimization.pathLength u T * Real.sqrt (T : ℝ)) := by
  classical
  set G := maxAbsOn v T; set P := Optimization.pathLength u T
  by_cases hex : ∃ t ∈ Finset.Icc 1 T, v t ≠ 0
  · have h1M : 1 ≤ M := (one_le_discountedMaxRatio_of_exists_ne_zero v hex).trans hM
    have hM0 : 0 ≤ M := zero_le_one.trans h1M; have hG_nn : 0 ≤ G := maxAbsOn_nonneg v T
    have hP_nn : 0 ≤ P := Optimization.pathLength_nonneg u T
    have h1_sqrtT : 1 ≤ Real.sqrt (T : ℝ) := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hT)
    have hsqrt_V : ∀ {t : ℕ}, t ≤ T →
        Real.sqrt (discountedVariance 1 v t) ≤ G * Real.sqrt (T : ℝ) := fun {t} ht ↦ by
      refine (Real.sqrt_le_sqrt (y := G ^ 2 * (T : ℝ)) ?_).trans_eq
        (by rw [Real.sqrt_mul (sq_nonneg G), Real.sqrt_sq hG_nn])
      rw [discountedVariance_eq_sum]
      refine (Finset.sum_le_sum (g := fun _ ↦ G ^ 2) fun s hs ↦ ?_).trans
        ((sum_Icc_const_real _).trans_le ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht)
          (sq_nonneg G)).trans_eq (by ring)))
      simp only [one_pow, one_mul, ← sq_abs (v s)]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (abs_le_maxAbsOn v (Finset.Icc_subset_Icc_right ht hs)) 2
    have hexact := cor_discount_unbound_beta_one_exact hα hT v u hM hu
    have hcoef_le : α * M ^ 2 / 2 + Real.sqrt 2 * α ≤ 2 * (M * P) := by
      have h1 : Real.sqrt 2 * α ≤ (3 / 2) * (α * M ^ 2) :=
        (mul_le_mul sqrt_two_le_three_halves (le_mul_of_one_le_right hα.le
          (by nlinarith : 1 ≤ M ^ 2)) hα.le (by norm_num)).trans_eq (by ring)
      have h2 : α * M ^ 2 ≤ M * P := (by ring : α * M ^ 2 = (α * M) * M).trans_le
        ((mul_le_mul_of_nonneg_right hP hM0).trans_eq (by ring))
      linarith
    have hterm1 := mul_le_mul hcoef_le (hsqrt_V le_rfl) (Real.sqrt_nonneg _)
      (mul_nonneg (by norm_num) (mul_nonneg hM0 hP_nn))
    have h1 := (mul_le_mul_of_nonneg_right hP hG_nn).trans
      (le_mul_of_one_le_left (mul_nonneg hP_nn hG_nn) h1M)
    have hterm2 := le_mul_of_one_le_right (mul_nonneg hM0 (mul_nonneg hP_nn hG_nn)) h1_sqrtT
    have hterm3 := (mul_le_mul_of_nonneg_left (sum_mul_sub_le_pathLength
      (f := fun k ↦ Real.sqrt (discountedVariance 1 v k)) fun _ ht ↦ hsqrt_V ht) hM0).trans_eq
      (show M * (G * Real.sqrt (T : ℝ) * Optimization.pathLength u T) =
        M * G * P * Real.sqrt (T : ℝ) by ring)
    linarith
  · push Not at hex; rcases regret_and_maxAbsOn_eq_zero_of_forall_zero hex with ⟨hR, hG⟩
    rw [hR]; dsimp only [G]; rw [hG]; simp

/-- Counterexample refuting universal single-term bounds in `cor_discount_unbound` (`P → 0⁺`). -/
theorem counterexample_cor_discount_unbound_small_path :
    (¬ ∃ C > 0, ∀ (α M : ℝ), 0 < α → 0 < M → ∀ (T : ℕ), 2 ≤ T → ∀ (v u : ℕ → ℝ),
      (∀ β ∈ Set.Ioc (0 : ℝ) 1, discountedMaxRatio β v T ≤ M) →
      (∀ t < T, |u t| ≤ α * M) → 0 < Optimization.pathLength u T → ∃ β ∈ Set.Ioo (0 : ℝ) 1,
        dynamicRegret1D v (dftrl α β v) u T ≤ C * (Real.sqrt α * M ^ (3 / 2 : ℝ) * maxAbsOn v T *
          Real.sqrt (Optimization.pathLength u T * (T : ℝ)))) ∧
    (¬ ∃ C > 0, ∀ (α M : ℝ), 0 < α → 0 < M → ∀ (T : ℕ), 2 ≤ T → ∀ (v u : ℕ → ℝ),
      (∀ β ∈ Set.Ioc (0 : ℝ) 1, discountedMaxRatio β v T ≤ M) →
      (∀ t < T, |u t| ≤ α * M) → 0 < Optimization.pathLength u T →
        dynamicRegret1D v (dftrl α 1 v) u T ≤
          C * (M * maxAbsOn v T * Optimization.pathLength u T * Real.sqrt (T : ℝ))) := by
  constructor <;> rintro ⟨C, hC_pos, hall⟩
  · let A : ℝ := C * Real.sqrt 2; let ε : ℝ := min 1 ((1 / (2 * (A + 1))) ^ 2)
    have hε_pos : 0 < ε := lt_min zero_lt_one (by positivity)
    rcases ce_props hε_pos (min_le_left _ _) with ⟨hu_bd, hP, hG, hv_env, hR⟩
    obtain ⟨β, _, hle⟩ := hall 1 1 zero_lt_one zero_lt_one 2 le_rfl ceV (ceU ε) hv_env
      (fun t ht ↦ by simpa using hu_bd t ht) (by rwa [hP])
    have hsqrt_ε := (Real.sqrt_le_sqrt (min_le_right 1 ((1 / (2 * (A + 1))) ^ 2))).trans_eq
      (Real.sqrt_sq (by positivity))
    rw [hR (dftrl_zero 1 β ceV), hG, hP, Real.sqrt_one, Real.one_rpow,
      Real.sqrt_mul hε_pos.le] at hle; push_cast at hle
    linarith [mul_inv_two_add_one_lt_one (by dsimp [A]; positivity) (Real.sqrt_nonneg _) hsqrt_ε,
      show C * (1 * 1 * 1 * (Real.sqrt ε * Real.sqrt 2)) = A * Real.sqrt ε by dsimp [A]; ring]
  · let A : ℝ := C * Real.sqrt 2; let ε : ℝ := min 1 (1 / (2 * (A + 1)))
    have hε_pos : 0 < ε := lt_min zero_lt_one (by positivity)
    rcases ce_props hε_pos (min_le_left _ _) with ⟨hu_bd, hP, hG, hv_env, hR⟩
    have hle := hall 1 1 zero_lt_one zero_lt_one 2 le_rfl ceV (ceU ε) hv_env
      (fun t ht ↦ by simpa using hu_bd t ht) (by rwa [hP])
    rw [hR (dftrl_zero 1 1 ceV), hG, hP] at hle; push_cast at hle
    linarith [mul_inv_two_add_one_lt_one (by dsimp [A]; positivity) hε_pos.le (min_le_right _ _),
      show C * (1 * 1 * ε * Real.sqrt 2) = A * ε by dsimp [A]; ring]

end Papers.arxiv_2402_01567
