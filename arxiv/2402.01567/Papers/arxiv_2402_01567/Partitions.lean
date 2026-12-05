module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwangjun Ahn, Zhiyu Zhang, Yunbum Kook, Yan
   Dai, "Understanding Adam Optimizer via Online Learning of Updates: Adam is FTRL in Disguise",
   arXiv:2402.01567 (v1), https://arxiv.org/abs/2402.01567. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_01567.Defs

/-!
# Discounted Variance, Ratio Complexity, and Interval Partitions (`arXiv:2402.01567v1`)

Complexity quantities, self-bounding discounted-ratio bounds, contiguous interval partitions of
`[1, T]`, and the adaptive comparator `variation` functional for the discounted-to-dynamic regret
analysis of Ahn, Zhang, Kook, and Dai (`arXiv:2402.01567v1`), proved under standard Lean axioms.

## Main declarations

- **Variance and maximum norms**: `discountedVariance`, `maxAbsOn`, `discountedRatio`,
  `discountedMaxRatio`, `abs_discountedSum_le_discountedMaxRatio_mul_sqrt`,
  `one_le_discountedMaxRatio_of_exists_ne_zero`.
- **Contiguous partitions and variation**: `IntervalPartition`, `IntervalPartition.trivial`,
  `IntervalPartition.singletons`, `IntervalPartition.sum_blocks_eq`, `partitionVariation`,
  `variationSet`, `variation`, `variationSet_nonempty`.

## Source correspondence

- `main_ICML.tex` `\label{thm:dftrl}` (L322–329), L813: `maxAbsOn`, `discountedRatio`,
  `discountedMaxRatio`, `one_le_discountedMaxRatio_of_exists_ne_zero`.
- `main_ICML.tex` `\label{thm:discount_to_dynamic}` (L851–866), `\label{thm:dftrl_formal}`
  (L882–889), L995–999: `discountedVariance`, `abs_discountedSum_le_discountedMaxRatio_mul_sqrt`,
  `IntervalPartition`, `partitionVariation`, `variation`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_01567

open scoped BigOperators NNReal

/-! ### Discounted variance, maximum loss norms, and ratio complexity `M_β` -/

/-- Discounted empirical second moment `V_β(v_{1 : t}) = ∑_{s = 1}^t (β^{t - s} v_s)^2`. -/
noncomputable def discountedVariance (β : ℝ) (v : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ s ∈ Finset.Icc 1 t, (β ^ (t - s) * v s) ^ 2

theorem discountedVariance_def :
    discountedVariance = fun β v t ↦ ∑ s ∈ Finset.Icc 1 t, (β ^ (t - s) * v s) ^ 2 := by rfl

theorem discountedVariance_eq_sum (β : ℝ) (v : ℕ → ℝ) (t : ℕ) :
    discountedVariance β v t = ∑ s ∈ Finset.Icc 1 t, (β ^ (t - s) * v s) ^ 2 := by rfl

@[simp, grind =]
theorem discountedVariance_zero (β : ℝ) (v : ℕ → ℝ) :
    discountedVariance β v 0 = 0 := by
  simp [discountedVariance]

theorem discountedVariance_nonneg (β : ℝ) (v : ℕ → ℝ) (t : ℕ) :
    0 ≤ discountedVariance β v t :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Maximum loss magnitude `G_T = max_{t ∈ [1, T]} |v_t|` (equal to `0` at `T = 0`). -/
noncomputable def maxAbsOn (v : ℕ → ℝ) (T : ℕ) : ℝ :=
  (((Finset.Icc 1 T).sup (fun t : ℕ ↦ Real.toNNReal |v t|) : ℝ≥0) : ℝ)

theorem maxAbsOn_def :
    maxAbsOn = fun v T ↦
      (((Finset.Icc 1 T).sup (fun t : ℕ ↦ Real.toNNReal |v t|) : ℝ≥0) : ℝ) := by rfl

@[simp, grind =]
theorem maxAbsOn_zero (v : ℕ → ℝ) : maxAbsOn v 0 = 0 := by
  simp [maxAbsOn]

theorem maxAbsOn_nonneg (v : ℕ → ℝ) (T : ℕ) : 0 ≤ maxAbsOn v T := by
  rw [maxAbsOn]
  exact NNReal.coe_nonneg _

theorem abs_le_maxAbsOn (v : ℕ → ℝ) {t T : ℕ} (ht : t ∈ Finset.Icc 1 T) :
    |v t| ≤ maxAbsOn v T := by
  rw [maxAbsOn]
  have hle : Real.toNNReal |v t| ≤ (Finset.Icc 1 T).sup (fun s : ℕ ↦ Real.toNNReal |v s|) :=
    Finset.le_sup (f := fun s : ℕ ↦ Real.toNNReal |v s|) ht
  exact (Real.coe_toNNReal |v t| (abs_nonneg _)).symm.trans_le (NNReal.coe_le_coe.mpr hle)

theorem maxAbsOn_mono (v : ℕ → ℝ) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    maxAbsOn v t₁ ≤ maxAbsOn v t₂ := by
  rw [maxAbsOn, maxAbsOn]
  exact NNReal.coe_le_coe.mpr (Finset.sup_mono (Finset.Icc_subset_Icc_right h))

theorem maxAbsOn_succ (v : ℕ → ℝ) (t : ℕ) :
    maxAbsOn v (t + 1) = max (maxAbsOn v t) |v (t + 1)| := by
  have hins : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [maxAbsOn, maxAbsOn, hins, Finset.sup_insert, NNReal.coe_max,
    Real.coe_toNNReal _ (abs_nonneg _), max_comm]

theorem maxAbsOn_le_iff {v : ℕ → ℝ} {T : ℕ} {B : ℝ} (hB : 0 ≤ B) :
    maxAbsOn v T ≤ B ↔ ∀ t ∈ Finset.Icc 1 T, |v t| ≤ B := by
  constructor
  · intro h t ht
    exact (abs_le_maxAbsOn v ht).trans h
  · intro h
    rw [maxAbsOn, ← Real.coe_toNNReal B hB, NNReal.coe_le_coe, Finset.sup_le_iff]
    intro t ht
    exact Real.toNNReal_le_toNNReal (h t ht)

/-- Pointwise discounted gradient-to-variance ratio
`|∑_{s = 1}^t β^{t - s} v_s| / √(∑_{s = 1}^t (β^{t - s} v_s)^2)`. -/
noncomputable def discountedRatio (β : ℝ) (v : ℕ → ℝ) (t : ℕ) : ℝ :=
  |∑ s ∈ Finset.Icc 1 t, β ^ (t - s) * v s| / Real.sqrt (discountedVariance β v t)

theorem discountedRatio_def :
    discountedRatio = fun β v t ↦
      |∑ s ∈ Finset.Icc 1 t, β ^ (t - s) * v s| / Real.sqrt (discountedVariance β v t) := by rfl

theorem discountedRatio_eq (β : ℝ) (v : ℕ → ℝ) (t : ℕ) :
    discountedRatio β v t =
      |∑ s ∈ Finset.Icc 1 t, β ^ (t - s) * v s| / Real.sqrt (discountedVariance β v t) := by rfl

theorem discountedRatio_nonneg (β : ℝ) (v : ℕ → ℝ) (t : ℕ) :
    0 ≤ discountedRatio β v t :=
  div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)

/-- Maximum discounted ratio `M_β = max_{t ∈ [1, T]} discountedRatio β v t`. -/
noncomputable def discountedMaxRatio (β : ℝ) (v : ℕ → ℝ) (T : ℕ) : ℝ :=
  (((Finset.Icc 1 T).sup (fun t : ℕ ↦ Real.toNNReal (discountedRatio β v t)) : ℝ≥0) : ℝ)

theorem discountedMaxRatio_def :
    discountedMaxRatio = fun β v T ↦
      (((Finset.Icc 1 T).sup (fun t : ℕ ↦ Real.toNNReal (discountedRatio β v t)) : ℝ≥0) : ℝ) := by
  rfl

theorem discountedMaxRatio_nonneg (β : ℝ) (v : ℕ → ℝ) (T : ℕ) :
    0 ≤ discountedMaxRatio β v T := by
  rw [discountedMaxRatio]
  exact NNReal.coe_nonneg _

theorem discountedRatio_le_discountedMaxRatio (β : ℝ) (v : ℕ → ℝ) {t T : ℕ}
    (ht : t ∈ Finset.Icc 1 T) :
    discountedRatio β v t ≤ discountedMaxRatio β v T := by
  rw [discountedMaxRatio]
  have hle : Real.toNNReal (discountedRatio β v t) ≤
      (Finset.Icc 1 T).sup (fun s : ℕ ↦ Real.toNNReal (discountedRatio β v s)) :=
    Finset.le_sup (f := fun s : ℕ ↦ Real.toNNReal (discountedRatio β v s)) ht
  exact (Real.coe_toNNReal _ (discountedRatio_nonneg β v t)).symm.trans_le
    (NNReal.coe_le_coe.mpr hle)

/-- `|dftrl α β v t| = α * discountedRatio β v t` for `α ≥ 0`. -/
theorem abs_dftrl_eq_mul_discountedRatio {α : ℝ} (hα : 0 ≤ α) (β : ℝ) (v : ℕ → ℝ) (t : ℕ) :
    |dftrl α β v t| = α * discountedRatio β v t := by
  rw [dftrl_eq, discountedRatio_eq, discountedVariance_eq_sum, neg_mul, neg_div, abs_neg,
    abs_div, abs_mul, abs_of_nonneg hα, abs_of_nonneg (Real.sqrt_nonneg _), mul_div_assoc]

/-- Uniform update bound `|dftrl α β v t| ≤ α * M_β` for `α ≥ 0` and `t ∈ [1, T]`. -/
theorem abs_dftrl_le_mul_discountedMaxRatio {α : ℝ} (hα : 0 ≤ α) (β : ℝ) (v : ℕ → ℝ)
    {t T : ℕ} (ht : t ∈ Finset.Icc 1 T) :
    |dftrl α β v t| ≤ α * discountedMaxRatio β v T := by
  rw [abs_dftrl_eq_mul_discountedRatio hα]
  exact mul_le_mul_of_nonneg_left (discountedRatio_le_discountedMaxRatio β v ht) hα

/-- Self-bounding inequality `|∑_{s = 1}^t β^{t - s} v_s| ≤ M_β √(V_β(v_{1 : t}))` for `β > 0`
and `t ∈ [1, T]`. -/
theorem abs_discountedSum_le_discountedMaxRatio_mul_sqrt {β : ℝ} (_hβ : 0 < β)
    (v : ℕ → ℝ) {t T : ℕ} (ht : t ∈ Finset.Icc 1 T) :
    |∑ s ∈ Finset.Icc 1 t, β ^ (t - s) * v s| ≤
      discountedMaxRatio β v T * Real.sqrt (discountedVariance β v t) := by
  by_cases hV : discountedVariance β v t = 0
  · have hV' : ∑ s ∈ Finset.Icc 1 t, (β ^ (t - s) * v s) ^ 2 = 0 := by
      rwa [discountedVariance_eq_sum] at hV
    have hall : ∀ s ∈ Finset.Icc 1 t, β ^ (t - s) * v s = 0 := by
      intro s hs
      have hsq : (β ^ (t - s) * v s) ^ 2 = 0 :=
        le_antisymm
          ((Finset.single_le_sum (f := fun r ↦ (β ^ (t - r) * v r) ^ 2)
            (fun r _ ↦ sq_nonneg _) hs).trans_eq hV')
          (sq_nonneg _)
      exact sq_eq_zero_iff.mp hsq
    rw [Finset.sum_eq_zero hall, abs_zero, hV, Real.sqrt_zero, mul_zero]
  · have hsqrt : 0 < Real.sqrt (discountedVariance β v t) :=
      Real.sqrt_pos.mpr (lt_of_le_of_ne (discountedVariance_nonneg β v t) (Ne.symm hV))
    have hle := discountedRatio_le_discountedMaxRatio β v ht
    rw [discountedRatio, div_le_iff₀ hsqrt] at hle
    exact hle

/-- Whenever at least one loss `v_t` (`1 ≤ t ≤ T`) is nonzero, the first nonzero index forces
`1 ≤ M_β`. -/
theorem one_le_discountedMaxRatio_of_exists_ne_zero {β : ℝ} (v : ℕ → ℝ) {T : ℕ}
    (hv : ∃ t ∈ Finset.Icc 1 T, v t ≠ 0) :
    1 ≤ discountedMaxRatio β v T := by
  classical
  have hex : ∃ t, t ∈ Finset.Icc 1 T ∧ v t ≠ 0 := hv
  let t₀ := Nat.find hex
  rcases Nat.find_spec hex with ⟨ht₀_mem, hvt₀⟩
  have ht₀_self : t₀ ∈ Finset.Icc 1 t₀ :=
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht₀_mem).1, le_rfl⟩
  have hzero_before : ∀ s ∈ Finset.Icc 1 t₀, s < t₀ → v s = 0 := by
    intro s hs hslt
    by_contra hne
    exact Nat.find_min hex hslt ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hs).1,
      (le_of_lt hslt).trans (Finset.mem_Icc.mp ht₀_mem).2⟩, hne⟩
  have hsum1 : ∑ s ∈ Finset.Icc 1 t₀, β ^ (t₀ - s) * v s = v t₀ := by
    rw [← Finset.add_sum_erase _ _ ht₀_self]
    have herase : ∑ s ∈ (Finset.Icc 1 t₀).erase t₀, β ^ (t₀ - s) * v s = 0 := by
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      rcases Finset.mem_erase.mp hs with ⟨hne, hmem⟩
      have hslt : s < t₀ := lt_of_le_of_ne (Finset.mem_Icc.mp hmem).2 hne
      simp [hzero_before s hmem hslt]
    rw [herase]; simp
  have hsum2 : discountedVariance β v t₀ = v t₀ ^ 2 := by
    rw [discountedVariance, ← Finset.add_sum_erase _ _ ht₀_self]
    have herase : ∑ s ∈ (Finset.Icc 1 t₀).erase t₀, (β ^ (t₀ - s) * v s) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      rcases Finset.mem_erase.mp hs with ⟨hne, hmem⟩
      have hslt : s < t₀ := lt_of_le_of_ne (Finset.mem_Icc.mp hmem).2 hne
      simp [hzero_before s hmem hslt]
    rw [herase]; simp
  have hrat : discountedRatio β v t₀ = 1 := by
    rw [discountedRatio, hsum1, hsum2, Real.sqrt_sq_eq_abs, div_self (abs_ne_zero.mpr hvt₀)]
  exact hrat ▸ discountedRatio_le_discountedMaxRatio β v ht₀_mem

/-! ### Contiguous interval partitions and variation functional -/

/-- Contiguous interval partition `⋃_{i = 0}^{N - 1} [a_i, b_i]` of `[1, T]` into `N ≥ 1`
nonempty integer subintervals satisfying `a_0 = 1`, `a_{i + 1} = b_i + 1`, and `b_{N - 1} = T`. -/
structure IntervalPartition (T : ℕ) where
  /-- Number of subintervals `N ≥ 1`. -/
  N : ℕ
  /-- Positivity `1 ≤ N`. -/
  hN : 1 ≤ N
  /-- Left endpoints `a_i`. -/
  a : Fin N → ℕ
  /-- Right endpoints `b_i`. -/
  b : Fin N → ℕ
  /-- First interval starts at `1`. -/
  first_eq : a ⟨0, hN⟩ = 1
  /-- Last interval ends at `T`. -/
  last_eq : b ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ = T
  /-- Each subinterval `[a_i, b_i]` is nonempty (`a_i ≤ b_i`). -/
  le_endpoints : ∀ i : Fin N, a i ≤ b i
  /-- Adjacent subintervals are contiguous (`a_{i + 1} = b_i + 1`). -/
  contiguous : ∀ (i : ℕ) (hi : i + 1 < N),
    a ⟨i + 1, hi⟩ = b ⟨i, Nat.lt_of_succ_lt hi⟩ + 1

/-- Trivial one-block partition `[1, T]` for `1 ≤ T`. -/
def IntervalPartition.trivial {T : ℕ} (hT : 1 ≤ T) : IntervalPartition T where
  N := 1
  hN := le_rfl
  a := fun _ ↦ 1
  b := fun _ ↦ T
  first_eq := rfl
  last_eq := rfl
  le_endpoints := fun _ ↦ hT
  contiguous := fun _ hi ↦ absurd hi (by omega)

/-- Singleton partition `⋃_{t = 1}^T [t, t]` for `1 ≤ T`. -/
def IntervalPartition.singletons {T : ℕ} (hT : 1 ≤ T) : IntervalPartition T where
  N := T
  hN := hT
  a := fun i ↦ i.val + 1
  b := fun i ↦ i.val + 1
  first_eq := rfl
  last_eq := Nat.sub_add_cancel hT
  le_endpoints := fun _ ↦ le_rfl
  contiguous := fun _ _ ↦ rfl

/-- Summing any real-valued sequence across the blocks of an `IntervalPartition T` equals the full
sum over `Finset.Icc 1 T`. -/
theorem IntervalPartition.sum_blocks_eq {T : ℕ} (P : IntervalPartition T) (f : ℕ → ℝ) :
    (∑ i : Fin P.N, ∑ t ∈ Finset.Icc (P.a i) (P.b i), f t) =
      ∑ t ∈ Finset.Icc 1 T, f t := by
  have hprefix : ∀ (k : ℕ) (hk : k < P.N),
      (∑ i : Fin (k + 1),
        ∑ t ∈ Finset.Icc (P.a ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩)
          (P.b ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩), f t) =
        ∑ t ∈ Finset.Icc 1 (P.b ⟨k, hk⟩), f t := by
    intro k
    induction k with
    | zero =>
      intro hk
      simp [P.first_eq]
    | succ k ih =>
      intro hk
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.lt_of_succ_lt hk), P.contiguous k hk]
      have h1 : 1 ≤ P.b ⟨k, Nat.lt_of_succ_lt hk⟩ := by
        have hmono : ∀ (j : ℕ) (hj : j < P.N), 1 ≤ P.a ⟨j, hj⟩ := by
          intro j
          induction j with
          | zero => intro _; rw [P.first_eq]
          | succ j ihj =>
            intro hj
            rw [P.contiguous j hj]
            omega
        exact (hmono k (Nat.lt_of_succ_lt hk)).trans (P.le_endpoints _)
      have h2 : P.b ⟨k, Nat.lt_of_succ_lt hk⟩ ≤ P.b ⟨k + 1, hk⟩ := by
        have hle := P.le_endpoints ⟨k + 1, hk⟩
        rw [P.contiguous k hk] at hle
        omega
      have hdisj : Disjoint (Finset.Icc 1 (P.b ⟨k, Nat.lt_of_succ_lt hk⟩))
          (Finset.Icc (P.b ⟨k, Nat.lt_of_succ_lt hk⟩ + 1) (P.b ⟨k + 1, hk⟩)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        have := (Finset.mem_Icc.mp hx1).2
        have := (Finset.mem_Icc.mp hx2).1
        omega
      have hunion : Finset.Icc 1 (P.b ⟨k, Nat.lt_of_succ_lt hk⟩) ∪
          Finset.Icc (P.b ⟨k, Nat.lt_of_succ_lt hk⟩ + 1) (P.b ⟨k + 1, hk⟩) =
          Finset.Icc 1 (P.b ⟨k + 1, hk⟩) := by
        ext x
        simp only [Finset.mem_union, Finset.mem_Icc]
        omega
      rw [← Finset.sum_union hdisj, hunion]
  have hlast := hprefix (P.N - 1) (Nat.sub_lt P.hN zero_lt_one)
  rw [P.last_eq] at hlast
  rw [← hlast]
  refine Fintype.sum_equiv (finCongr (Nat.sub_add_cancel P.hN).symm) _ _ fun i ↦ ?_
  rfl

/-- Combined inter-partition and intra-partition comparator variation for a given partition `P` of
`[1, T]` and representative comparators `uBar : Fin P.N → ℝ`. -/
noncomputable def partitionVariation {T : ℕ} (β : ℝ) (v u : ℕ → ℝ)
    (P : IntervalPartition T) (uBar : Fin P.N → ℝ) : ℝ :=
  β * (∑ i : Fin (P.N - 1),
    (∑ t ∈ Finset.Icc 1 (P.b ⟨i.val, by omega⟩), β ^ (P.b ⟨i.val, by omega⟩ - t) * v t) *
      (uBar ⟨i.val + 1, by omega⟩ - uBar ⟨i.val, by omega⟩)) +
    ∑ i : Fin P.N, ∑ t ∈ Finset.Icc (P.a i) (P.b i), v t * (uBar i - u (t - 1))

theorem partitionVariation_def {T : ℕ} :
    partitionVariation (T := T) = fun β v u P uBar ↦
      β * (∑ i : Fin (P.N - 1),
        (∑ t ∈ Finset.Icc 1 (P.b ⟨i.val, by omega⟩), β ^ (P.b ⟨i.val, by omega⟩ - t) * v t) *
          (uBar ⟨i.val + 1, by omega⟩ - uBar ⟨i.val, by omega⟩)) +
        ∑ i : Fin P.N, ∑ t ∈ Finset.Icc (P.a i) (P.b i), v t * (uBar i - u (t - 1)) := by rfl

theorem partitionVariation_eq {T : ℕ} (β : ℝ) (v u : ℕ → ℝ)
    (P : IntervalPartition T) (uBar : Fin P.N → ℝ) :
    partitionVariation β v u P uBar =
      β * (∑ i : Fin (P.N - 1),
        (∑ t ∈ Finset.Icc 1 (P.b ⟨i.val, by omega⟩), β ^ (P.b ⟨i.val, by omega⟩ - t) * v t) *
          (uBar ⟨i.val + 1, by omega⟩ - uBar ⟨i.val, by omega⟩)) +
        ∑ i : Fin P.N, ∑ t ∈ Finset.Icc (P.a i) (P.b i), v t * (uBar i - u (t - 1)) := by rfl

/-- Admissible set of `partitionVariation` values over all partitions `P` of `[1, T]` and
`U`-bounded representative comparators `|uBar_i| ≤ U`. -/
def variationSet (β : ℝ) (v u : ℕ → ℝ) (U : ℝ) (T : ℕ) : Set ℝ :=
  { x : ℝ | ∃ (P : IntervalPartition T) (uBar : Fin P.N → ℝ),
      (∀ i : Fin P.N, |uBar i| ≤ U) ∧ x = partitionVariation β v u P uBar }

theorem variationSet_def :
    variationSet = fun β v u U T ↦
      { x : ℝ | ∃ (P : IntervalPartition T) (uBar : Fin P.N → ℝ),
          (∀ i : Fin P.N, |uBar i| ≤ U) ∧ x = partitionVariation β v u P uBar } := by rfl

@[simp, grind =]
theorem mem_variationSet_iff {β : ℝ} {v u : ℕ → ℝ} {U : ℝ} {T : ℕ} {x : ℝ} :
    x ∈ variationSet β v u U T ↔
      ∃ (P : IntervalPartition T) (uBar : Fin P.N → ℝ),
        (∀ i : Fin P.N, |uBar i| ≤ U) ∧ x = partitionVariation β v u P uBar := by rfl

/-- Adaptive variation complexity `VARIATION = inf (variationSet β v u U T)`. -/
noncomputable def variation (β : ℝ) (v u : ℕ → ℝ) (U : ℝ) (T : ℕ) : ℝ :=
  sInf (variationSet β v u U T)

theorem variation_def :
    variation = fun β v u U T ↦ sInf (variationSet β v u U T) := by rfl

theorem variation_eq_sInf (β : ℝ) (v u : ℕ → ℝ) (U : ℝ) (T : ℕ) :
    variation β v u U T = sInf (variationSet β v u U T) := by rfl

/-- Nonemptiness of `variationSet` whenever `1 ≤ T` and `0 ≤ U`. -/
theorem variationSet_nonempty (β : ℝ) (v u : ℕ → ℝ) {U : ℝ} (hU : 0 ≤ U)
    {T : ℕ} (hT : 1 ≤ T) :
    (variationSet β v u U T).Nonempty :=
  ⟨partitionVariation β v u (IntervalPartition.trivial hT) (fun _ ↦ 0),
    IntervalPartition.trivial hT, fun _ ↦ 0, fun _ ↦ by simpa using hU, rfl⟩

end Papers.arxiv_2402_01567
