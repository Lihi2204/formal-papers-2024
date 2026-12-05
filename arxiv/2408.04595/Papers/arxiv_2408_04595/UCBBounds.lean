module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koulik Khamaru, Cun-Hui Zhang, "Inference
   with the Upper Confidence Bound Algorithm", arXiv:2408.04595 (v1),
   https://arxiv.org/abs/2408.04595. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_04595.Defs

/-!
# Pathwise UCB Pull-Count Bounds on the Concentration Event

This module formalizes the deterministic pathwise upper and lower bounds, sandwich inequality,
and optimal-arm pull count lower bound for the Upper Confidence Bound (UCB) algorithm on the
uniform concentration event `\mathcal{E}_T` (`goodEvent`) in Khamaru and Zhang
(`arXiv:2408.04595v1`, Section 5.1.1–5.1.3).

## Main declarations

* `Papers.«arxiv-2408.04595».one_le_pullCount_of_le`,
  `Papers.«arxiv-2408.04595».exists_lastPull_step`: initialization lower bound and last-pull
  decomposition for any arm pulled at least twice.
* `Papers.«arxiv-2408.04595».armPull_upper_bound`: upper bound on `n_{a, T}` (Section 5.1.1).
* `Papers.«arxiv-2408.04595».armPull_lower_bound`: lower bound on `n_{a, T}` (Section 5.1.2).
* `Papers.«arxiv-2408.04595».optimal_arm_pull_ge_div_two_K`: lower bound
  `n_{0, T} \ge T / (2K)` for an optimal arm on `goodEvent` (Section 5.1.3).
* `Papers.«arxiv-2408.04595».armPull_sandwich`: two-sided sandwich inequality relating `n_{a, T}`
  and `n_{0, T}` (Section 5.1.3).

## Source correspondence

Corresponds to `arXiv:2408.04595v1`, Section 5.1.1–5.1.3.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2408_04595

section PathwiseUCBBounds

/-- Under `IsUCBAllocation A X T ω`, every arm is pulled at least once by any round `t` with
`K ≤ t`. -/
lemma one_le_pullCount_of_le {Ω : Type*} {K : ℕ} {A : ℕ → Ω → Fin K} {X : ℕ → Ω → ℝ}
    {T : ℕ} {ω : Ω} (hucb : IsUCBAllocation A X T ω) (a : Fin K) {t : ℕ} (htK : K ≤ t) :
    1 ≤ pullCount A a t ω := by
  calc 1 = pullCount A a K ω := (hucb.1 a).symm
    _ ≤ pullCount A a t ω := pullCount_mono A a htK ω

/-- If arm `a` is pulled at least twice during rounds `1, ..., T` under `IsUCBAllocation`, there
exists a last round `t₁ + 1` with `K ≤ t₁ < T` at which `a` is pulled, so
`pullCount A a t₁ ω = pullCount A a T ω - 1 ≥ 1` and `a` is maximal in `ucbIndex` at `t₁`. -/
lemma exists_lastPull_step {Ω : Type*} {K : ℕ} {A : ℕ → Ω → Fin K} {X : ℕ → Ω → ℝ}
    {T : ℕ} {ω : Ω} (hucb : IsUCBAllocation A X T ω) (hKT : K ≤ T) (a : Fin K)
    (ha2 : 2 ≤ pullCount A a T ω) :
    ∃ t₁ : ℕ, K ≤ t₁ ∧ t₁ < T ∧ A (t₁ + 1) ω = a ∧
      pullCount A a t₁ ω = pullCount A a T ω - 1 ∧
      ∀ b : Fin K, ucbIndex A X b t₁ T ω ≤ ucbIndex A X a t₁ T ω := by
  let S := (Finset.Icc (K + 1) T).filter fun s ↦ A s ω = a
  have hpart : pullCount A a T ω = pullCount A a K ω + S.card := by
    rw [pullCount_def, pullCount_def]
    dsimp only [S]
    have hunion : Finset.Icc 1 T = Finset.Icc 1 K ∪ Finset.Icc (K + 1) T := by
      ext s
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Icc 1 K) (Finset.Icc (K + 1) T) := by
      rw [Finset.disjoint_left]
      intro s hs1 hs2
      simp only [Finset.mem_Icc] at hs1 hs2
      omega
    rw [hunion, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
  have hS_ne : S.Nonempty := by
    rw [← Finset.card_pos]
    have h1 := hucb.1 a
    omega
  let s₁ := S.max' hS_ne
  have hs₁_mem : s₁ ∈ S := Finset.max'_mem S hS_ne
  simp only [S, Finset.mem_filter, Finset.mem_Icc] at hs₁_mem
  obtain ⟨t₁, ht₁_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s₁ ≠ 0)
  rw [ht₁_eq] at hs₁_mem
  have ht₁K : K ≤ t₁ := by omega
  have ht₁T : t₁ < T := by omega
  have hno_after : ∀ s ∈ Finset.Icc (t₁ + 2) T, A s ω ≠ a := by
    intro s hs hAs
    have hs_mem : s ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hs ⊢
      exact ⟨⟨by omega, hs.2⟩, hAs⟩
    have hle := Finset.le_max' S s hs_mem
    simp only [Finset.mem_Icc] at hs
    omega
  have hcount_eq : pullCount A a T ω = pullCount A a (t₁ + 1) ω := by
    rw [pullCount_def, pullCount_def]
    congr 1
    ext s
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨fun ⟨⟨hs1, hsT⟩, hAs⟩ ↦ ⟨⟨hs1, ?_⟩, hAs⟩,
      fun ⟨⟨hs1, hst⟩, hAs⟩ ↦ ⟨⟨hs1, by omega⟩, hAs⟩⟩
    by_contra hgt
    exact hno_after s (Finset.mem_Icc.mpr ⟨by omega, hsT⟩) hAs
  refine ⟨t₁, ht₁K, ht₁T, hs₁_mem.2, ?_, fun b ↦ ?_⟩
  · simp [hcount_eq, pullCount_succ, hs₁_mem.2]
  · have hmax := hucb.2 t₁ ht₁K ht₁T b
    rwa [hs₁_mem.2] at hmax

/-- Upper bound on `n_{a, T}` on `goodEvent` (Section 5.1.1): if arm `a` is
pulled at least twice (`2 ≤ pullCount A a T ω`) and arm `0` is optimal (`Δ 0 = 0`, `0 ≤ Δ a`),
then
`((√(2 log T) - λ_0 g_T) / (√(2 log T) + λ_a g_T)) * √((n_{a, T} - 1) / n_{a, T}) *`
`(√(2 log T / n_{0, T}) + Δ a) ≤ √(2 log T / n_{a, T})`. -/
theorem armPull_upper_bound {Ω : Type*} {K T : ℕ} (hK : 0 < K) (hKT : K ≤ T) (hT : 2 ≤ T)
    {A : ℕ → Ω → Fin K} {X : ℕ → Ω → ℝ} {Y : Fin K → ℕ → Ω → ℝ}
    {μ lam : Fin K → ℝ} {ω : Ω}
    (hucb : IsUCBAllocation A X T ω) (hreal : IsRewardTableRealization A X Y T ω)
    (hgood : ω ∈ goodEvent Y μ lam T) (hlam_nn : ∀ b, 0 ≤ lam b)
    (hB : ∀ b, lam b * lilScale K T ≤ Real.sqrt (2 * Real.log T))
    (hΔ_nn : ∀ b, 0 ≤ μ ⟨0, hK⟩ - μ b) {a : Fin K} (ha2 : 2 ≤ pullCount A a T ω) :
    ((Real.sqrt (2 * Real.log T) - lam ⟨0, hK⟩ * lilScale K T) /
        (Real.sqrt (2 * Real.log T) + lam a * lilScale K T)) *
      Real.sqrt (((pullCount A a T ω : ℝ) - 1) / (pullCount A a T ω : ℝ)) *
      (Real.sqrt (2 * Real.log T / (pullCount A ⟨0, hK⟩ T ω : ℝ)) + (μ ⟨0, hK⟩ - μ a)) ≤
    Real.sqrt (2 * Real.log T / (pullCount A a T ω : ℝ)) := by
  have hlog_pos : 0 < Real.log T := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  have h2log_pos : 0 < 2 * Real.log T := by positivity
  have hsqrt2log_pos : 0 < Real.sqrt (2 * Real.log T) := Real.sqrt_pos.mpr h2log_pos
  have hg_nn : 0 ≤ lilScale K T := Real.sqrt_nonneg _
  have hnum_nn : 0 ≤ Real.sqrt (2 * Real.log T) - lam ⟨0, hK⟩ * lilScale K T :=
    sub_nonneg.mpr (hB ⟨0, hK⟩)
  have hden_pos : 0 < Real.sqrt (2 * Real.log T) + lam a * lilScale K T := by
    have : 0 ≤ lam a * lilScale K T := mul_nonneg (hlam_nn a) hg_nn
    linarith
  obtain ⟨t₁, ht₁K, ht₁T, _, hna_t₁, hmax_t₁⟩ := exists_lastPull_step hucb hKT a ha2
  have hna_t₁_ge1 : 1 ≤ pullCount A a t₁ ω := by omega
  have hna_t₁_leT : pullCount A a t₁ ω ≤ T := (pullCount_le A a t₁ ω).trans ht₁T.le
  have hn0_t₁_ge1 : 1 ≤ pullCount A ⟨0, hK⟩ t₁ ω := one_le_pullCount_of_le hucb ⟨0, hK⟩ ht₁K
  have hn0_t₁_leT : pullCount A ⟨0, hK⟩ t₁ ω ≤ T :=
    (pullCount_le A ⟨0, hK⟩ t₁ ω).trans ht₁T.le
  have hn0_le : pullCount A ⟨0, hK⟩ t₁ ω ≤ pullCount A ⟨0, hK⟩ T ω :=
    pullCount_mono A ⟨0, hK⟩ ht₁T.le ω
  have hconc_a :
      sampleMean A X a t₁ ω - μ a ≤
        lam a * lilScale K T / Real.sqrt (pullCount A a t₁ ω : ℝ) := by
    rw [sampleMean_eq_sum_rewardTable hreal a ht₁T.le]
    exact (abs_le.mp (hgood a (pullCount A a t₁ ω) (Finset.mem_Icc.mpr ⟨hna_t₁_ge1, hna_t₁_leT⟩))).2
  have hconc_0 :
      -(lam ⟨0, hK⟩ * lilScale K T / Real.sqrt (pullCount A ⟨0, hK⟩ t₁ ω : ℝ)) ≤
        sampleMean A X ⟨0, hK⟩ t₁ ω - μ ⟨0, hK⟩ := by
    rw [sampleMean_eq_sum_rewardTable hreal ⟨0, hK⟩ ht₁T.le]
    exact (abs_le.mp (hgood ⟨0, hK⟩ (pullCount A ⟨0, hK⟩ t₁ ω)
      (Finset.mem_Icc.mpr ⟨hn0_t₁_ge1, hn0_t₁_leT⟩))).1
  have hucb_cmp := hmax_t₁ ⟨0, hK⟩
  simp only [ucbIndex_def] at hucb_cmp
  have hsq_div_a :
      Real.sqrt (2 * Real.log T / (pullCount A a t₁ ω : ℝ)) =
        Real.sqrt (2 * Real.log T) / Real.sqrt (pullCount A a t₁ ω : ℝ) :=
    Real.sqrt_div h2log_pos.le _
  have hsq_div_0 :
      Real.sqrt (2 * Real.log T / (pullCount A ⟨0, hK⟩ t₁ ω : ℝ)) =
        Real.sqrt (2 * Real.log T) / Real.sqrt (pullCount A ⟨0, hK⟩ t₁ ω : ℝ) :=
    Real.sqrt_div h2log_pos.le _
  have hstep1 :
      (Real.sqrt (2 * Real.log T) - lam ⟨0, hK⟩ * lilScale K T) /
          Real.sqrt (pullCount A ⟨0, hK⟩ t₁ ω : ℝ) + (μ ⟨0, hK⟩ - μ a) ≤
        (Real.sqrt (2 * Real.log T) + lam a * lilScale K T) /
          Real.sqrt (pullCount A a t₁ ω : ℝ) := by
    rw [sub_div, add_div, ← hsq_div_0, ← hsq_div_a]
    linarith
  have hstep2 :
      (Real.sqrt (2 * Real.log T) - lam ⟨0, hK⟩ * lilScale K T) /
          Real.sqrt (pullCount A ⟨0, hK⟩ T ω : ℝ) +
        ((Real.sqrt (2 * Real.log T) - lam ⟨0, hK⟩ * lilScale K T) /
          Real.sqrt (2 * Real.log T)) * (μ ⟨0, hK⟩ - μ a) ≤
        (Real.sqrt (2 * Real.log T) + lam a * lilScale K T) /
          Real.sqrt (pullCount A a t₁ ω : ℝ) := by
    have h1 :
        (Real.sqrt (2 * Real.log T) - lam ⟨0, hK⟩ * lilScale K T) /
            Real.sqrt (pullCount A ⟨0, hK⟩ T ω : ℝ) ≤
          (Real.sqrt (2 * Real.log T) - lam ⟨0, hK⟩ * lilScale K T) /
            Real.sqrt (pullCount A ⟨0, hK⟩ t₁ ω : ℝ) := by
      refine div_le_div_of_nonneg_left hnum_nn
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))) (Real.sqrt_le_sqrt ?_)
      exact_mod_cast hn0_le
    have h2 :
        ((Real.sqrt (2 * Real.log T) - lam ⟨0, hK⟩ * lilScale K T) /
            Real.sqrt (2 * Real.log T)) * (μ ⟨0, hK⟩ - μ a) ≤
          1 * (μ ⟨0, hK⟩ - μ a) := by
      refine mul_le_mul_of_nonneg_right ?_ (hΔ_nn a)
      rw [div_le_one hsqrt2log_pos]
      have : 0 ≤ lam ⟨0, hK⟩ * lilScale K T := mul_nonneg (hlam_nn ⟨0, hK⟩) hg_nn
      linarith
    linarith
  have hcast_sub : (pullCount A a t₁ ω : ℝ) = (pullCount A a T ω : ℝ) - 1 := by
    rw [hna_t₁, Nat.cast_sub (by omega), Nat.cast_one]
  have hnaT_pos : (0 : ℝ) < (pullCount A a T ω : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnat1_pos : (0 : ℝ) < (pullCount A a t₁ ω : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlhs_eq :
      (Real.sqrt (2 * Real.log T) - lam ⟨0, hK⟩ * lilScale K T) /
          Real.sqrt (pullCount A ⟨0, hK⟩ T ω : ℝ) +
        ((Real.sqrt (2 * Real.log T) - lam ⟨0, hK⟩ * lilScale K T) /
          Real.sqrt (2 * Real.log T)) * (μ ⟨0, hK⟩ - μ a) =
        ((Real.sqrt (2 * Real.log T) - lam ⟨0, hK⟩ * lilScale K T) /
          Real.sqrt (2 * Real.log T)) *
          (Real.sqrt (2 * Real.log T / (pullCount A ⟨0, hK⟩ T ω : ℝ)) + (μ ⟨0, hK⟩ - μ a)) := by
    rw [Real.sqrt_div h2log_pos.le]
    field_simp [hsqrt2log_pos.ne',
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega : 0 < pullCount A ⟨0, hK⟩ T ω))).ne']
  have hrhs_eq :
      Real.sqrt (2 * Real.log T / (pullCount A a T ω : ℝ)) =
        Real.sqrt (((pullCount A a T ω : ℝ) - 1) / (pullCount A a T ω : ℝ)) *
          (Real.sqrt (2 * Real.log T) / Real.sqrt (pullCount A a t₁ ω : ℝ)) := by
    rw [← hcast_sub, Real.sqrt_div h2log_pos.le, Real.sqrt_div hnat1_pos.le]
    field_simp [(Real.sqrt_pos.mpr hnaT_pos).ne', (Real.sqrt_pos.mpr hnat1_pos).ne']
  rw [hlhs_eq] at hstep2
  rw [hrhs_eq]
  have hmul' :
      ((Real.sqrt (2 * Real.log T) - lam ⟨0, hK⟩ * lilScale K T) /
          (Real.sqrt (2 * Real.log T) + lam a * lilScale K T)) *
        (Real.sqrt (2 * Real.log T / (pullCount A ⟨0, hK⟩ T ω : ℝ)) + (μ ⟨0, hK⟩ - μ a)) ≤
      Real.sqrt (2 * Real.log T) / Real.sqrt (pullCount A a t₁ ω : ℝ) := by
    calc ((Real.sqrt (2 * Real.log T) - lam ⟨0, hK⟩ * lilScale K T) /
            (Real.sqrt (2 * Real.log T) + lam a * lilScale K T)) *
          (Real.sqrt (2 * Real.log T / (pullCount A ⟨0, hK⟩ T ω : ℝ)) + (μ ⟨0, hK⟩ - μ a))
        = (((Real.sqrt (2 * Real.log T) - lam ⟨0, hK⟩ * lilScale K T) /
            Real.sqrt (2 * Real.log T)) *
            (Real.sqrt (2 * Real.log T / (pullCount A ⟨0, hK⟩ T ω : ℝ)) + (μ ⟨0, hK⟩ - μ a))) *
            (Real.sqrt (2 * Real.log T) /
              (Real.sqrt (2 * Real.log T) + lam a * lilScale K T)) := by
          field_simp [hsqrt2log_pos.ne', hden_pos.ne']
      _ ≤ ((Real.sqrt (2 * Real.log T) + lam a * lilScale K T) /
            Real.sqrt (pullCount A a t₁ ω : ℝ)) *
            (Real.sqrt (2 * Real.log T) /
              (Real.sqrt (2 * Real.log T) + lam a * lilScale K T)) :=
          mul_le_mul_of_nonneg_right hstep2 (div_nonneg hsqrt2log_pos.le hden_pos.le)
      _ = Real.sqrt (2 * Real.log T) / Real.sqrt (pullCount A a t₁ ω : ℝ) := by
          field_simp [hden_pos.ne', (Real.sqrt_pos.mpr hnat1_pos).ne']
  calc ((Real.sqrt (2 * Real.log T) - lam ⟨0, hK⟩ * lilScale K T) /
          (Real.sqrt (2 * Real.log T) + lam a * lilScale K T)) *
        Real.sqrt (((pullCount A a T ω : ℝ) - 1) / (pullCount A a T ω : ℝ)) *
        (Real.sqrt (2 * Real.log T / (pullCount A ⟨0, hK⟩ T ω : ℝ)) + (μ ⟨0, hK⟩ - μ a))
      = Real.sqrt (((pullCount A a T ω : ℝ) - 1) / (pullCount A a T ω : ℝ)) *
          (((Real.sqrt (2 * Real.log T) - lam ⟨0, hK⟩ * lilScale K T) /
            (Real.sqrt (2 * Real.log T) + lam a * lilScale K T)) *
            (Real.sqrt (2 * Real.log T / (pullCount A ⟨0, hK⟩ T ω : ℝ)) + (μ ⟨0, hK⟩ - μ a))) := by
        ring
    _ ≤ Real.sqrt (((pullCount A a T ω : ℝ) - 1) / (pullCount A a T ω : ℝ)) *
          (Real.sqrt (2 * Real.log T) / Real.sqrt (pullCount A a t₁ ω : ℝ)) :=
        mul_le_mul_of_nonneg_left hmul' (Real.sqrt_nonneg _)

/-- Lower bound on `n_{a, T}` on `goodEvent` (Section 5.1.2): if optimal arm `0`
is pulled at least twice (`2 ≤ pullCount A 0 T ω`) and `lam b * lilScale K T < √(2 log T)` for
all `b`, then for every arm `a : Fin K`,
`√((n_{0, T} - 1) / n_{0, T}) * √(2 log T / n_{a, T}) ≤`
`((√(2 log T) + λ_0 g_T) / (√(2 log T) - λ_a g_T)) * (√(2 log T / n_{0, T}) + Δ a)`. -/
theorem armPull_lower_bound {Ω : Type*} {K T : ℕ} (hK : 0 < K) (hKT : K ≤ T) (hT : 2 ≤ T)
    {A : ℕ → Ω → Fin K} {X : ℕ → Ω → ℝ} {Y : Fin K → ℕ → Ω → ℝ}
    {μ lam : Fin K → ℝ} {ω : Ω}
    (hucb : IsUCBAllocation A X T ω) (hreal : IsRewardTableRealization A X Y T ω)
    (hgood : ω ∈ goodEvent Y μ lam T) (hlam_nn : ∀ b, 0 ≤ lam b)
    (hB : ∀ b, lam b * lilScale K T < Real.sqrt (2 * Real.log T))
    (hΔ_nn : ∀ b, 0 ≤ μ ⟨0, hK⟩ - μ b)
    (h0_ge2 : 2 ≤ pullCount A ⟨0, hK⟩ T ω) (a : Fin K) :
    Real.sqrt (((pullCount A ⟨0, hK⟩ T ω : ℝ) - 1) / (pullCount A ⟨0, hK⟩ T ω : ℝ)) *
      Real.sqrt (2 * Real.log T / (pullCount A a T ω : ℝ)) ≤
    ((Real.sqrt (2 * Real.log T) + lam ⟨0, hK⟩ * lilScale K T) /
        (Real.sqrt (2 * Real.log T) - lam a * lilScale K T)) *
      (Real.sqrt (2 * Real.log T / (pullCount A ⟨0, hK⟩ T ω : ℝ)) + (μ ⟨0, hK⟩ - μ a)) := by
  have hlog_pos : 0 < Real.log T := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  have h2log_pos : 0 < 2 * Real.log T := by positivity
  have hsqrt2log_pos : 0 < Real.sqrt (2 * Real.log T) := Real.sqrt_pos.mpr h2log_pos
  have hg_nn : 0 ≤ lilScale K T := Real.sqrt_nonneg _
  have hden_pos : 0 < Real.sqrt (2 * Real.log T) - lam a * lilScale K T :=
    sub_pos.mpr (hB a)
  have hnum_pos : 0 < Real.sqrt (2 * Real.log T) + lam ⟨0, hK⟩ * lilScale K T := by
    have : 0 ≤ lam ⟨0, hK⟩ * lilScale K T := mul_nonneg (hlam_nn ⟨0, hK⟩) hg_nn
    linarith
  obtain ⟨t₀, ht₀K, ht₀T, _, hn0_t₀, hmax_t₀⟩ := exists_lastPull_step hucb hKT ⟨0, hK⟩ h0_ge2
  have hn0_t₀_ge1 : 1 ≤ pullCount A ⟨0, hK⟩ t₀ ω := by omega
  have hn0_t₀_leT : pullCount A ⟨0, hK⟩ t₀ ω ≤ T :=
    (pullCount_le A ⟨0, hK⟩ t₀ ω).trans ht₀T.le
  have hna_t₀_ge1 : 1 ≤ pullCount A a t₀ ω := one_le_pullCount_of_le hucb a ht₀K
  have hna_t₀_leT : pullCount A a t₀ ω ≤ T := (pullCount_le A a t₀ ω).trans ht₀T.le
  have hna_le : pullCount A a t₀ ω ≤ pullCount A a T ω := pullCount_mono A a ht₀T.le ω
  have hconc_a :
      -(lam a * lilScale K T / Real.sqrt (pullCount A a t₀ ω : ℝ)) ≤
        sampleMean A X a t₀ ω - μ a := by
    rw [sampleMean_eq_sum_rewardTable hreal a ht₀T.le]
    exact (abs_le.mp (hgood a (pullCount A a t₀ ω) (Finset.mem_Icc.mpr ⟨hna_t₀_ge1, hna_t₀_leT⟩))).1
  have hconc_0 :
      sampleMean A X ⟨0, hK⟩ t₀ ω - μ ⟨0, hK⟩ ≤
        lam ⟨0, hK⟩ * lilScale K T / Real.sqrt (pullCount A ⟨0, hK⟩ t₀ ω : ℝ) := by
    rw [sampleMean_eq_sum_rewardTable hreal ⟨0, hK⟩ ht₀T.le]
    exact (abs_le.mp (hgood ⟨0, hK⟩ (pullCount A ⟨0, hK⟩ t₀ ω)
      (Finset.mem_Icc.mpr ⟨hn0_t₀_ge1, hn0_t₀_leT⟩))).2
  have hucb_cmp := hmax_t₀ a
  simp only [ucbIndex_def] at hucb_cmp
  have hstep1 :
      (Real.sqrt (2 * Real.log T) - lam a * lilScale K T) /
          Real.sqrt (pullCount A a t₀ ω : ℝ) ≤
        (Real.sqrt (2 * Real.log T) + lam ⟨0, hK⟩ * lilScale K T) /
          Real.sqrt (pullCount A ⟨0, hK⟩ t₀ ω : ℝ) + (μ ⟨0, hK⟩ - μ a) := by
    rw [sub_div, add_div, ← Real.sqrt_div h2log_pos.le, ← Real.sqrt_div h2log_pos.le]
    linarith
  have hstep2 :
      (Real.sqrt (2 * Real.log T) - lam a * lilScale K T) /
          Real.sqrt (pullCount A a T ω : ℝ) ≤
        ((Real.sqrt (2 * Real.log T) + lam ⟨0, hK⟩ * lilScale K T) /
          Real.sqrt (2 * Real.log T)) *
          (Real.sqrt (2 * Real.log T) / Real.sqrt (pullCount A ⟨0, hK⟩ t₀ ω : ℝ) +
            (μ ⟨0, hK⟩ - μ a)) := by
    have h1 :
        (Real.sqrt (2 * Real.log T) - lam a * lilScale K T) /
            Real.sqrt (pullCount A a T ω : ℝ) ≤
          (Real.sqrt (2 * Real.log T) - lam a * lilScale K T) /
            Real.sqrt (pullCount A a t₀ ω : ℝ) := by
      refine div_le_div_of_nonneg_left hden_pos.le
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))) (Real.sqrt_le_sqrt ?_)
      exact_mod_cast hna_le
    have h2 :
        (μ ⟨0, hK⟩ - μ a) ≤
          ((Real.sqrt (2 * Real.log T) + lam ⟨0, hK⟩ * lilScale K T) /
            Real.sqrt (2 * Real.log T)) * (μ ⟨0, hK⟩ - μ a) := by
      have hge1 : 1 ≤ (Real.sqrt (2 * Real.log T) + lam ⟨0, hK⟩ * lilScale K T) /
          Real.sqrt (2 * Real.log T) := by
        rw [one_le_div hsqrt2log_pos]
        have : 0 ≤ lam ⟨0, hK⟩ * lilScale K T := mul_nonneg (hlam_nn ⟨0, hK⟩) hg_nn
        linarith
      nlinarith [hΔ_nn a]
    have h3 :
        (Real.sqrt (2 * Real.log T) + lam ⟨0, hK⟩ * lilScale K T) /
            Real.sqrt (pullCount A ⟨0, hK⟩ t₀ ω : ℝ) =
          ((Real.sqrt (2 * Real.log T) + lam ⟨0, hK⟩ * lilScale K T) /
            Real.sqrt (2 * Real.log T)) *
            (Real.sqrt (2 * Real.log T) / Real.sqrt (pullCount A ⟨0, hK⟩ t₀ ω : ℝ)) := by
      field_simp [hsqrt2log_pos.ne',
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega : 0 < pullCount A ⟨0, hK⟩ t₀ ω))).ne']
    linarith
  have hcast_sub : (pullCount A ⟨0, hK⟩ t₀ ω : ℝ) = (pullCount A ⟨0, hK⟩ T ω : ℝ) - 1 := by
    rw [hn0_t₀, Nat.cast_sub (by omega), Nat.cast_one]
  have hn0T_pos : (0 : ℝ) < (pullCount A ⟨0, hK⟩ T ω : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn0t0_pos : (0 : ℝ) < (pullCount A ⟨0, hK⟩ t₀ ω : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnaT_pos : (0 : ℝ) < (pullCount A a T ω : ℝ) := Nat.cast_pos.mpr (by omega)
  have hstep3 :
      Real.sqrt (((pullCount A ⟨0, hK⟩ T ω : ℝ) - 1) / (pullCount A ⟨0, hK⟩ T ω : ℝ)) *
        ((Real.sqrt (2 * Real.log T) - lam a * lilScale K T) /
          Real.sqrt (pullCount A a T ω : ℝ)) ≤
      ((Real.sqrt (2 * Real.log T) + lam ⟨0, hK⟩ * lilScale K T) /
        Real.sqrt (2 * Real.log T)) *
        (Real.sqrt (2 * Real.log T / (pullCount A ⟨0, hK⟩ T ω : ℝ)) + (μ ⟨0, hK⟩ - μ a)) := by
    have hsq_le_one :
        Real.sqrt (((pullCount A ⟨0, hK⟩ T ω : ℝ) - 1) / (pullCount A ⟨0, hK⟩ T ω : ℝ)) ≤ 1 := by
      rw [Real.sqrt_le_one, div_le_one hn0T_pos]
      linarith
    have hmul_left :
        Real.sqrt (((pullCount A ⟨0, hK⟩ T ω : ℝ) - 1) / (pullCount A ⟨0, hK⟩ T ω : ℝ)) *
          ((Real.sqrt (2 * Real.log T) - lam a * lilScale K T) /
            Real.sqrt (pullCount A a T ω : ℝ)) ≤
        1 * ((Real.sqrt (2 * Real.log T) - lam a * lilScale K T) /
          Real.sqrt (pullCount A a T ω : ℝ)) :=
      mul_le_mul_of_nonneg_right hsq_le_one (div_nonneg hden_pos.le (Real.sqrt_nonneg _))
    have hmul_right :
        Real.sqrt (((pullCount A ⟨0, hK⟩ T ω : ℝ) - 1) / (pullCount A ⟨0, hK⟩ T ω : ℝ)) *
          (Real.sqrt (2 * Real.log T) / Real.sqrt (pullCount A ⟨0, hK⟩ t₀ ω : ℝ) +
            (μ ⟨0, hK⟩ - μ a)) ≤
        Real.sqrt (2 * Real.log T / (pullCount A ⟨0, hK⟩ T ω : ℝ)) + (μ ⟨0, hK⟩ - μ a) := by
      have heq_0 :
          Real.sqrt (((pullCount A ⟨0, hK⟩ T ω : ℝ) - 1) / (pullCount A ⟨0, hK⟩ T ω : ℝ)) *
            (Real.sqrt (2 * Real.log T) / Real.sqrt (pullCount A ⟨0, hK⟩ t₀ ω : ℝ)) =
          Real.sqrt (2 * Real.log T / (pullCount A ⟨0, hK⟩ T ω : ℝ)) := by
        rw [← hcast_sub, Real.sqrt_div h2log_pos.le, Real.sqrt_div hn0t0_pos.le]
        field_simp [(Real.sqrt_pos.mpr hn0T_pos).ne', (Real.sqrt_pos.mpr hn0t0_pos).ne']
      rw [mul_add, heq_0]
      exact add_le_add_right (mul_le_of_le_one_left (hΔ_nn a) hsq_le_one) _
    calc Real.sqrt (((pullCount A ⟨0, hK⟩ T ω : ℝ) - 1) / (pullCount A ⟨0, hK⟩ T ω : ℝ)) *
          ((Real.sqrt (2 * Real.log T) - lam a * lilScale K T) /
            Real.sqrt (pullCount A a T ω : ℝ))
        ≤ Real.sqrt (((pullCount A ⟨0, hK⟩ T ω : ℝ) - 1) / (pullCount A ⟨0, hK⟩ T ω : ℝ)) *
            (((Real.sqrt (2 * Real.log T) + lam ⟨0, hK⟩ * lilScale K T) /
              Real.sqrt (2 * Real.log T)) *
              (Real.sqrt (2 * Real.log T) / Real.sqrt (pullCount A ⟨0, hK⟩ t₀ ω : ℝ) +
                (μ ⟨0, hK⟩ - μ a))) :=
          mul_le_mul_of_nonneg_left hstep2 (Real.sqrt_nonneg _)
      _ = ((Real.sqrt (2 * Real.log T) + lam ⟨0, hK⟩ * lilScale K T) /
            Real.sqrt (2 * Real.log T)) *
            (Real.sqrt (((pullCount A ⟨0, hK⟩ T ω : ℝ) - 1) / (pullCount A ⟨0, hK⟩ T ω : ℝ)) *
              (Real.sqrt (2 * Real.log T) / Real.sqrt (pullCount A ⟨0, hK⟩ t₀ ω : ℝ) +
                (μ ⟨0, hK⟩ - μ a))) := by ring
      _ ≤ ((Real.sqrt (2 * Real.log T) + lam ⟨0, hK⟩ * lilScale K T) /
            Real.sqrt (2 * Real.log T)) *
            (Real.sqrt (2 * Real.log T / (pullCount A ⟨0, hK⟩ T ω : ℝ)) + (μ ⟨0, hK⟩ - μ a)) :=
          mul_le_mul_of_nonneg_left hmul_right (div_nonneg hnum_pos.le hsqrt2log_pos.le)
  have hdiv_step := (le_div_iff₀' (div_pos hden_pos hsqrt2log_pos)).mpr (by
    calc ((Real.sqrt (2 * Real.log T) - lam a * lilScale K T) / Real.sqrt (2 * Real.log T)) *
          (Real.sqrt (((pullCount A ⟨0, hK⟩ T ω : ℝ) - 1) / (pullCount A ⟨0, hK⟩ T ω : ℝ)) *
            Real.sqrt (2 * Real.log T / (pullCount A a T ω : ℝ)))
        = Real.sqrt (((pullCount A ⟨0, hK⟩ T ω : ℝ) - 1) / (pullCount A ⟨0, hK⟩ T ω : ℝ)) *
            ((Real.sqrt (2 * Real.log T) - lam a * lilScale K T) /
              Real.sqrt (pullCount A a T ω : ℝ)) := by
          rw [Real.sqrt_div h2log_pos.le]
          field_simp [hsqrt2log_pos.ne', (Real.sqrt_pos.mpr hnaT_pos).ne']
      _ ≤ ((Real.sqrt (2 * Real.log T) + lam ⟨0, hK⟩ * lilScale K T) /
            Real.sqrt (2 * Real.log T)) *
            (Real.sqrt (2 * Real.log T / (pullCount A ⟨0, hK⟩ T ω : ℝ)) + (μ ⟨0, hK⟩ - μ a)) :=
          hstep3)
  refine hdiv_step.trans_eq ?_
  field_simp [hsqrt2log_pos.ne', hden_pos.ne']

/-- Optimal-arm pull count lower bound on `goodEvent` (Section 5.1.3):
whenever `4 * K ≤ T` and `lam b * lilScale K T ≤ (1 / 12) * √(2 log T)` for all `b`,
`T / (2 * K) ≤ pullCount A 0 T ω` on `goodEvent`. -/
theorem optimal_arm_pull_ge_div_two_K {Ω : Type*} {K T : ℕ} (hK : 0 < K) (hKT4 : 4 * K ≤ T)
    {A : ℕ → Ω → Fin K} {X : ℕ → Ω → ℝ} {Y : Fin K → ℕ → Ω → ℝ}
    {μ lam : Fin K → ℝ} {ω : Ω}
    (hucb : IsUCBAllocation A X T ω) (hreal : IsRewardTableRealization A X Y T ω)
    (hgood : ω ∈ goodEvent Y μ lam T) (hlam_nn : ∀ b, 0 ≤ lam b)
    (hB12 : ∀ b, lam b * lilScale K T ≤ (1 / 12) * Real.sqrt (2 * Real.log T))
    (hΔ_nn : ∀ b, 0 ≤ μ ⟨0, hK⟩ - μ b) :
    (T : ℝ) / (2 * (K : ℝ)) ≤ (pullCount A ⟨0, hK⟩ T ω : ℝ) := by
  have hT : 2 ≤ T := by omega
  have hKT : K ≤ T := by omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log T := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  have h2log_pos : 0 < 2 * Real.log T := by positivity
  have hsqrt2log_pos : 0 < Real.sqrt (2 * Real.log T) := Real.sqrt_pos.mpr h2log_pos
  have hg_nn : 0 ≤ lilScale K T := Real.sqrt_nonneg _
  have hB : ∀ b, lam b * lilScale K T ≤ Real.sqrt (2 * Real.log T) := fun b ↦
    (hB12 b).trans (by linarith)
  by_contra hlt
  push Not at hlt
  have hex_arm : ∃ a : Fin K, (T : ℝ) / (K : ℝ) < (pullCount A a T ω : ℝ) := by
    by_contra hall
    push Not at hall
    have hsum_eq : (∑ a : Fin K, (pullCount A a T ω : ℝ)) = (T : ℝ) := by
      exact_mod_cast sum_pullCount_eq A T ω
    have hsum_lt : (∑ a : Fin K, (pullCount A a T ω : ℝ)) < ∑ _a : Fin K, (T : ℝ) / (K : ℝ) := by
      refine Finset.sum_lt_sum (fun a _ ↦ hall a) ⟨⟨0, hK⟩, Finset.mem_univ _, ?_⟩
      have : (T : ℝ) / (2 * (K : ℝ)) < (T : ℝ) / (K : ℝ) := by
        rw [div_lt_div_iff₀ (by positivity) hK_pos]
        nlinarith
      linarith
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hK_pos.ne'] at hsum_lt
    linarith
  obtain ⟨a, ha_gt⟩ := hex_arm
  have hTK_ge4 : (4 : ℝ) ≤ (T : ℝ) / (K : ℝ) := by
    rw [le_div_iff₀ hK_pos]
    exact_mod_cast hKT4
  have ha2 : 2 ≤ pullCount A a T ω := by
    have : (2 : ℝ) < (pullCount A a T ω : ℝ) := by linarith
    exact_mod_cast this.le
  have hub := armPull_upper_bound hK hKT hT hucb hreal hgood hlam_nn hB hΔ_nn ha2
  have hratio_ge :
      (11 : ℝ) / 13 ≤
        (Real.sqrt (2 * Real.log T) - lam ⟨0, hK⟩ * lilScale K T) /
          (Real.sqrt (2 * Real.log T) + lam a * lilScale K T) := by
    have hden_pos : 0 < Real.sqrt (2 * Real.log T) + lam a * lilScale K T := by
      have : 0 ≤ lam a * lilScale K T := mul_nonneg (hlam_nn a) hg_nn
      linarith
    rw [le_div_iff₀ hden_pos]
    linarith [hB12 ⟨0, hK⟩, hB12 a]
  have hn0_pos : (0 : ℝ) < (pullCount A ⟨0, hK⟩ T ω : ℝ) :=
    Nat.cast_pos.mpr (one_le_pullCount_of_le hucb ⟨0, hK⟩ hKT)
  have hna_pos : (0 : ℝ) < (pullCount A a T ω : ℝ) := Nat.cast_pos.mpr (by omega)
  have hub_drop :
      ((11 : ℝ) / 13) *
          Real.sqrt (((pullCount A a T ω : ℝ) - 1) / (pullCount A a T ω : ℝ)) *
          Real.sqrt (2 * Real.log T / (pullCount A ⟨0, hK⟩ T ω : ℝ)) ≤
        Real.sqrt (2 * Real.log T / (pullCount A a T ω : ℝ)) := by
    have h1 :
        ((11 : ℝ) / 13) *
            Real.sqrt (((pullCount A a T ω : ℝ) - 1) / (pullCount A a T ω : ℝ)) *
            Real.sqrt (2 * Real.log T / (pullCount A ⟨0, hK⟩ T ω : ℝ)) ≤
          ((Real.sqrt (2 * Real.log T) - lam ⟨0, hK⟩ * lilScale K T) /
              (Real.sqrt (2 * Real.log T) + lam a * lilScale K T)) *
            Real.sqrt (((pullCount A a T ω : ℝ) - 1) / (pullCount A a T ω : ℝ)) *
            (Real.sqrt (2 * Real.log T / (pullCount A ⟨0, hK⟩ T ω : ℝ)) + (μ ⟨0, hK⟩ - μ a)) := by
      refine mul_le_mul ?_ (by linarith [hΔ_nn a]) (Real.sqrt_nonneg _)
        (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
      exact mul_le_mul_of_nonneg_right hratio_ge (Real.sqrt_nonneg _)
    exact h1.trans hub
  have hsq_ineq :
      ((11 : ℝ) / 13) ^ 2 *
          (((pullCount A a T ω : ℝ) - 1) / (pullCount A a T ω : ℝ)) *
          (2 * Real.log T / (pullCount A ⟨0, hK⟩ T ω : ℝ)) ≤
        2 * Real.log T / (pullCount A a T ω : ℝ) := by
    have hpow := pow_le_pow_left₀ (by positivity) hub_drop 2
    rw [mul_pow, mul_pow,
      Real.sq_sqrt (div_nonneg (by
        have : (2 : ℝ) ≤ (pullCount A a T ω : ℝ) := by exact_mod_cast ha2
        linarith) hna_pos.le),
      Real.sq_sqrt (div_nonneg h2log_pos.le hn0_pos.le),
      Real.sq_sqrt (div_nonneg h2log_pos.le hna_pos.le)] at hpow
    exact hpow
  have hcancel :
      ((11 : ℝ) / 13) ^ 2 * ((pullCount A a T ω : ℝ) - 1) ≤ (pullCount A ⟨0, hK⟩ T ω : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hsq_ineq (mul_nonneg hna_pos.le hn0_pos.le)
    have hlhs :
        ((11 : ℝ) / 13) ^ 2 * (((pullCount A a T ω : ℝ) - 1) / (pullCount A a T ω : ℝ)) *
            (2 * Real.log T / (pullCount A ⟨0, hK⟩ T ω : ℝ)) *
            ((pullCount A a T ω : ℝ) * (pullCount A ⟨0, hK⟩ T ω : ℝ)) =
          (2 * Real.log T) * (((11 : ℝ) / 13) ^ 2 * ((pullCount A a T ω : ℝ) - 1)) := by
      field_simp [hna_pos.ne', hn0_pos.ne']
    have hrhs :
        (2 * Real.log T / (pullCount A a T ω : ℝ)) *
            ((pullCount A a T ω : ℝ) * (pullCount A ⟨0, hK⟩ T ω : ℝ)) =
          (2 * Real.log T) * (pullCount A ⟨0, hK⟩ T ω : ℝ) := by
      field_simp [hna_pos.ne']
    rw [hlhs, hrhs] at hmul
    exact le_of_mul_le_mul_left hmul h2log_pos
  have hsub_ge : (3 / 4 : ℝ) * ((T : ℝ) / (K : ℝ)) ≤ (pullCount A a T ω : ℝ) - 1 := by
    linarith
  have hn0_ge : (363 / 676 : ℝ) * ((T : ℝ) / (K : ℝ)) ≤ (pullCount A ⟨0, hK⟩ T ω : ℝ) := by
    nlinarith
  have hTK_pos : (0 : ℝ) < (T : ℝ) / (K : ℝ) := div_pos hT_pos hK_pos
  have : (T : ℝ) / (2 * (K : ℝ)) = (1 / 2 : ℝ) * ((T : ℝ) / (K : ℝ)) := by ring
  linarith

/-- Two-sided sandwich inequality (Section 5.1.3) relating `n_{a, T}` and
`n_{0, T}` on `goodEvent` whenever both `2 ≤ n_{0, T}` and `2 ≤ n_{a, T}`. -/
theorem armPull_sandwich {Ω : Type*} {K T : ℕ} (hK : 0 < K) (hKT : K ≤ T) (hT : 2 ≤ T)
    {A : ℕ → Ω → Fin K} {X : ℕ → Ω → ℝ} {Y : Fin K → ℕ → Ω → ℝ}
    {μ lam : Fin K → ℝ} {ω : Ω}
    (hucb : IsUCBAllocation A X T ω) (hreal : IsRewardTableRealization A X Y T ω)
    (hgood : ω ∈ goodEvent Y μ lam T) (hlam_nn : ∀ b, 0 ≤ lam b)
    (hB : ∀ b, lam b * lilScale K T < Real.sqrt (2 * Real.log T))
    (hΔ_nn : ∀ b, 0 ≤ μ ⟨0, hK⟩ - μ b)
    (h0_ge2 : 2 ≤ pullCount A ⟨0, hK⟩ T ω) {a : Fin K} (ha2 : 2 ≤ pullCount A a T ω) :
    (((pullCount A ⟨0, hK⟩ T ω : ℝ) - 1) / (pullCount A ⟨0, hK⟩ T ω : ℝ)) *
        ((Real.sqrt (2 * Real.log T) - lam a * lilScale K T) /
          (Real.sqrt (2 * Real.log T) + lam ⟨0, hK⟩ * lilScale K T)) ^ 2 ≤
      (pullCount A a T ω : ℝ) *
        (1 / Real.sqrt (pullCount A ⟨0, hK⟩ T ω : ℝ) +
          Real.sqrt ((μ ⟨0, hK⟩ - μ a) ^ 2 / (2 * Real.log T))) ^ 2 ∧
    (pullCount A a T ω : ℝ) *
        (1 / Real.sqrt (pullCount A ⟨0, hK⟩ T ω : ℝ) +
          Real.sqrt ((μ ⟨0, hK⟩ - μ a) ^ 2 / (2 * Real.log T))) ^ 2 ≤
      ((Real.sqrt (2 * Real.log T) + lam a * lilScale K T) /
          (Real.sqrt (2 * Real.log T) - lam ⟨0, hK⟩ * lilScale K T)) ^ 2 *
        ((pullCount A a T ω : ℝ) / ((pullCount A a T ω : ℝ) - 1)) := by
  have hlog_pos : 0 < Real.log T := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  have h2log_pos : 0 < 2 * Real.log T := by positivity
  have hsqrt2log_pos : 0 < Real.sqrt (2 * Real.log T) := Real.sqrt_pos.mpr h2log_pos
  have hg_nn : 0 ≤ lilScale K T := Real.sqrt_nonneg _
  have hB_le : ∀ b, lam b * lilScale K T ≤ Real.sqrt (2 * Real.log T) := fun b ↦ (hB b).le
  have hub := armPull_upper_bound hK hKT hT hucb hreal hgood hlam_nn hB_le hΔ_nn ha2
  have hlb := armPull_lower_bound hK hKT hT hucb hreal hgood hlam_nn hB hΔ_nn h0_ge2 a
  have hn0_pos : (0 : ℝ) < (pullCount A ⟨0, hK⟩ T ω : ℝ) := Nat.cast_pos.mpr (by omega)
  have hna_pos : (0 : ℝ) < (pullCount A a T ω : ℝ) := Nat.cast_pos.mpr (by omega)
  have hna_sub_pos : (0 : ℝ) < (pullCount A a T ω : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (pullCount A a T ω : ℝ) := by exact_mod_cast ha2
    linarith
  have hrate_eq :
      (Real.sqrt (2 * Real.log T / (pullCount A ⟨0, hK⟩ T ω : ℝ)) + (μ ⟨0, hK⟩ - μ a)) ^ 2 =
        (2 * Real.log T) *
          (1 / Real.sqrt (pullCount A ⟨0, hK⟩ T ω : ℝ) +
            Real.sqrt ((μ ⟨0, hK⟩ - μ a) ^ 2 / (2 * Real.log T))) ^ 2 := by
    have hd_sq :
        Real.sqrt ((μ ⟨0, hK⟩ - μ a) ^ 2 / (2 * Real.log T)) =
          (μ ⟨0, hK⟩ - μ a) / Real.sqrt (2 * Real.log T) := by
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (hΔ_nn a)]
    rw [Real.sqrt_div h2log_pos.le, hd_sq]
    have hinner :
        Real.sqrt (2 * Real.log T) / Real.sqrt (pullCount A ⟨0, hK⟩ T ω : ℝ) +
            (μ ⟨0, hK⟩ - μ a) =
          Real.sqrt (2 * Real.log T) *
            (1 / Real.sqrt (pullCount A ⟨0, hK⟩ T ω : ℝ) +
              (μ ⟨0, hK⟩ - μ a) / Real.sqrt (2 * Real.log T)) := by
      rw [mul_add, mul_one_div, ← mul_div_assoc, mul_div_cancel_left₀ _ hsqrt2log_pos.ne']
    rw [hinner, mul_pow, Real.sq_sqrt h2log_pos.le]
  constructor
  · have hpow := pow_le_pow_left₀ (by positivity) hlb 2
    rw [mul_pow, mul_pow,
      Real.sq_sqrt (div_nonneg (by
        have : (2 : ℝ) ≤ (pullCount A ⟨0, hK⟩ T ω : ℝ) := by exact_mod_cast h0_ge2
        linarith) hn0_pos.le),
      Real.sq_sqrt (div_nonneg h2log_pos.le hna_pos.le), hrate_eq] at hpow
    have hmul := mul_le_mul_of_nonneg_right hpow hna_pos.le
    have hlhs :
        (((pullCount A ⟨0, hK⟩ T ω : ℝ) - 1) / (pullCount A ⟨0, hK⟩ T ω : ℝ)) *
            (2 * Real.log T / (pullCount A a T ω : ℝ)) * (pullCount A a T ω : ℝ) =
          (2 * Real.log T) *
            (((pullCount A ⟨0, hK⟩ T ω : ℝ) - 1) / (pullCount A ⟨0, hK⟩ T ω : ℝ)) := by
      field_simp [hna_pos.ne', hn0_pos.ne']
    have hrhs :
        ((Real.sqrt (2 * Real.log T) + lam ⟨0, hK⟩ * lilScale K T) /
            (Real.sqrt (2 * Real.log T) - lam a * lilScale K T)) ^ 2 *
          ((2 * Real.log T) *
            (1 / Real.sqrt (pullCount A ⟨0, hK⟩ T ω : ℝ) +
              Real.sqrt ((μ ⟨0, hK⟩ - μ a) ^ 2 / (2 * Real.log T))) ^ 2) *
          (pullCount A a T ω : ℝ) =
        (2 * Real.log T) *
          (((Real.sqrt (2 * Real.log T) + lam ⟨0, hK⟩ * lilScale K T) /
              (Real.sqrt (2 * Real.log T) - lam a * lilScale K T)) ^ 2 *
            ((pullCount A a T ω : ℝ) *
              (1 / Real.sqrt (pullCount A ⟨0, hK⟩ T ω : ℝ) +
                Real.sqrt ((μ ⟨0, hK⟩ - μ a) ^ 2 / (2 * Real.log T))) ^ 2)) := by
      ring
    rw [hlhs, hrhs] at hmul
    have hdiv := le_of_mul_le_mul_left hmul h2log_pos
    have hden_pos :
        0 < ((Real.sqrt (2 * Real.log T) + lam ⟨0, hK⟩ * lilScale K T) /
          (Real.sqrt (2 * Real.log T) - lam a * lilScale K T)) ^ 2 := by
      refine sq_pos_of_pos (div_pos ?_ (sub_pos.mpr (hB a)))
      have : 0 ≤ lam ⟨0, hK⟩ * lilScale K T := mul_nonneg (hlam_nn ⟨0, hK⟩) hg_nn
      linarith
    have hdiv' := (div_le_iff₀' hden_pos).mpr hdiv
    rwa [div_eq_mul_inv, ← inv_pow, inv_div] at hdiv'
  · have hpow := pow_le_pow_left₀ (by
      refine mul_nonneg (mul_nonneg ?_ (Real.sqrt_nonneg _)) ?_
      · exact div_nonneg (sub_nonneg.mpr (hB_le ⟨0, hK⟩)) (by
          have : 0 ≤ lam a * lilScale K T := mul_nonneg (hlam_nn a) hg_nn
          linarith)
      · linarith [Real.sqrt_nonneg (2 * Real.log T / (pullCount A ⟨0, hK⟩ T ω : ℝ)), hΔ_nn a]) hub 2
    rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hna_sub_pos.le hna_pos.le),
      hrate_eq, Real.sq_sqrt (div_nonneg h2log_pos.le hna_pos.le)] at hpow
    have hmul := mul_le_mul_of_nonneg_right hpow
      (mul_nonneg (sq_nonneg (pullCount A a T ω : ℝ)) (inv_nonneg.mpr hna_sub_pos.le))
    have hcancel_na :
        (((pullCount A a T ω : ℝ) - 1) / (pullCount A a T ω : ℝ)) *
          ((pullCount A a T ω : ℝ) * ((pullCount A a T ω : ℝ) - 1)⁻¹) = 1 := by
      field_simp [hna_pos.ne', hna_sub_pos.ne']
    have hrearr :
        ∀ r1 b c1 c2 na d : ℝ,
          (r1 * b) * (c1 * c2) * (na ^ 2 * d) = c1 * (r1 * (na * c2)) * (b * (na * d)) :=
      fun _ _ _ _ _ _ ↦ by ring
    have hlhs :
        ((Real.sqrt (2 * Real.log T) - lam ⟨0, hK⟩ * lilScale K T) /
            (Real.sqrt (2 * Real.log T) + lam a * lilScale K T)) ^ 2 *
          (((pullCount A a T ω : ℝ) - 1) / (pullCount A a T ω : ℝ)) *
          ((2 * Real.log T) *
            (1 / Real.sqrt (pullCount A ⟨0, hK⟩ T ω : ℝ) +
              Real.sqrt ((μ ⟨0, hK⟩ - μ a) ^ 2 / (2 * Real.log T))) ^ 2) *
          ((pullCount A a T ω : ℝ) ^ 2 * ((pullCount A a T ω : ℝ) - 1)⁻¹) =
        (2 * Real.log T) *
          (((Real.sqrt (2 * Real.log T) - lam ⟨0, hK⟩ * lilScale K T) /
              (Real.sqrt (2 * Real.log T) + lam a * lilScale K T)) ^ 2 *
            ((pullCount A a T ω : ℝ) *
              (1 / Real.sqrt (pullCount A ⟨0, hK⟩ T ω : ℝ) +
                Real.sqrt ((μ ⟨0, hK⟩ - μ a) ^ 2 / (2 * Real.log T))) ^ 2)) := by
      rw [hrearr, hcancel_na, mul_one]
    have hrhs :
        (2 * Real.log T / (pullCount A a T ω : ℝ)) *
            ((pullCount A a T ω : ℝ) ^ 2 * ((pullCount A a T ω : ℝ) - 1)⁻¹) =
          (2 * Real.log T) * ((pullCount A a T ω : ℝ) / ((pullCount A a T ω : ℝ) - 1)) := by
      field_simp [hna_pos.ne', hna_sub_pos.ne']
    rw [hlhs, hrhs] at hmul
    have hdiv := le_of_mul_le_mul_left hmul h2log_pos
    have hratio_pos :
        0 < ((Real.sqrt (2 * Real.log T) - lam ⟨0, hK⟩ * lilScale K T) /
          (Real.sqrt (2 * Real.log T) + lam a * lilScale K T)) ^ 2 := by
      refine sq_pos_of_pos (div_pos (sub_pos.mpr (hB ⟨0, hK⟩)) ?_)
      have : 0 ≤ lam a * lilScale K T := mul_nonneg (hlam_nn a) hg_nn
      linarith
    have hinv_eq :
        (((Real.sqrt (2 * Real.log T) - lam ⟨0, hK⟩ * lilScale K T) /
            (Real.sqrt (2 * Real.log T) + lam a * lilScale K T)) ^ 2)⁻¹ =
          ((Real.sqrt (2 * Real.log T) + lam a * lilScale K T) /
            (Real.sqrt (2 * Real.log T) - lam ⟨0, hK⟩ * lilScale K T)) ^ 2 := by
      rw [← inv_pow, inv_div]
    calc (pullCount A a T ω : ℝ) *
          (1 / Real.sqrt (pullCount A ⟨0, hK⟩ T ω : ℝ) +
            Real.sqrt ((μ ⟨0, hK⟩ - μ a) ^ 2 / (2 * Real.log T))) ^ 2
        ≤ ((pullCount A a T ω : ℝ) / ((pullCount A a T ω : ℝ) - 1)) /
            ((Real.sqrt (2 * Real.log T) - lam ⟨0, hK⟩ * lilScale K T) /
              (Real.sqrt (2 * Real.log T) + lam a * lilScale K T)) ^ 2 :=
          (le_div_iff₀' hratio_pos).mpr hdiv
      _ = ((Real.sqrt (2 * Real.log T) + lam a * lilScale K T) /
            (Real.sqrt (2 * Real.log T) - lam ⟨0, hK⟩ * lilScale K T)) ^ 2 *
            ((pullCount A a T ω : ℝ) / ((pullCount A a T ω : ℝ) - 1)) := by
          rw [div_eq_mul_inv, hinv_eq, mul_comm]

end PathwiseUCBBounds

end Papers.arxiv_2408_04595

end
