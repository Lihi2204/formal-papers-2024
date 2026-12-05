module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabyasachi Chatterjee, "Minmax Trend
   Filtering: Generalizations of Total Variation Denoising via a Local Minmax/Maxmin Formula",
   arXiv:2410.03041 (v4), https://arxiv.org/abs/2410.03041. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03041.PiecewisePolyPartition
import Mathlib.Data.Nat.Log

/-!
# Piecewise Polynomial Approximation and Slow-Rate Partition Bounds (`arXiv:2410.03041v4`)

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
boundary-distance harmonic sums, `r ≥ 2` dyadic shell sums, greedy `r = 1` bounded-variation
partitioning (`thm:slow`), and full `prop:piecewise` across all `r ≥ 1`.

## Main declarations

- **Boundary harmonic sums and `r ≥ 2` bounds**: `harmonic_sum_le_log_add_one`,
  `sum_inv_distBoundary_Icc_le`, `sum_inv_distBoundary_le_card_mul_log`,
  `sum_inv_card_rdpPartition_ge_three`, `sum_inv_card_rdpPartition_two`.
- **Greedy `r = 1` partition and `prop:piecewise`**: `greedyVariationPartition`,
  `isIntervalPartition_greedyVariationPartition`, `exists_slow_rate_partition_one`,
  `exists_slow_rate_partition_one_of_le`, `prop_piecewise`.

## Source correspondence

- Appendix D (`standalone_approx.tex:4–25`, `124–168`, `\label{prop:piecewise}`) and Appendix G
  (`slowfastproofs.tex:1–118`, `\label{thm:slow}` partition bounds) of `arXiv:2410.03041v4`.
-/

public section

namespace Papers.arxiv_2410_03041

open Finset Real
open scoped BigOperators

/-! ### 4. Boundary Harmonic Sum and `r ≥ 2` Shell Bounds -/

section PartitionSumBounds

private theorem sum_biUnion_le_sum_of_nonneg {α β : Type*} [DecidableEq β]
    {s : Finset α} {t : α → Finset β} {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert has]
    have hu := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    linarith [Finset.sum_nonneg fun b (_ : b ∈ t a ∩ s.biUnion t) ↦ hf b]

/-- Harmonic sum bound: `∑_{k=0}^{m-1} 1 / (k + 1) ≤ Real.log m + 1` for `m ≥ 1`. -/
theorem harmonic_sum_le_log_add_one (m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ Finset.range m, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log (m : ℝ) + 1 := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_range_succ]
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
    have hlog := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
    rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at hlog
    have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
      push_cast; have : (m : ℝ) / ((m : ℝ) + 1) - 1 = -(1 / ((m : ℝ) + 1)) := by
        field_simp [hm1_pos.ne']; ring
      linarith
    linarith

/-- Boundary harmonic sum on a single discrete interval `[a : b]`. -/
theorem sum_inv_distBoundary_Icc_le {n : ℕ} {a b : Fin n} (hab : a ≤ b) :
    ∑ i ∈ Finset.Icc a b, (1 : ℝ) / (distBoundary i (Finset.Icc a b) : ℝ) ≤
      2 * (Real.log ((Finset.Icc a b).card : ℝ) + 1) := by
  let m := b.val - a.val + 1
  have hterm : ∀ i ∈ Finset.Icc a b,
      (1 : ℝ) / (distBoundary i (Finset.Icc a b) : ℝ) ≤
        (1 : ℝ) / ((i.val - a.val + 1 : ℕ) : ℝ) +
          (1 : ℝ) / ((b.val - i.val + 1 : ℕ) : ℝ) := fun i hi ↦ by
    rw [Finset.mem_Icc] at hi; rw [distBoundary_Icc hi.1 hi.2]
    rcases le_total (i.val - a.val + 1) (b.val - i.val + 1) with hle | hle
    · rw [min_eq_left hle]
      linarith [div_pos zero_lt_one (by positivity : (0 : ℝ) < ((b.val - i.val + 1 : ℕ) : ℝ))]
    · rw [min_eq_right hle]
      linarith [div_pos zero_lt_one (by positivity : (0 : ℝ) < ((i.val - a.val + 1 : ℕ) : ℝ))]
  have hL : ∑ i ∈ Finset.Icc a b, (1 : ℝ) / ((i.val - a.val + 1 : ℕ) : ℝ) =
      ∑ k ∈ Finset.range m, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) :=
    Finset.sum_bij (fun i _ ↦ i.val - a.val)
      (fun i hi ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hi; have := hi.2; omega))
      (fun i₁ hi₁ i₂ hi₂ _ ↦ by
        rw [Finset.mem_Icc] at hi₁ hi₂
        have : a.val ≤ i₁.val := hi₁.1; have : a.val ≤ i₂.val := hi₂.1; exact Fin.ext (by omega))
      (fun k hk ↦ ⟨⟨a.val + k, by rw [Finset.mem_range] at hk; omega⟩,
        Finset.mem_Icc.mpr ⟨Fin.mk_le_mk.mpr (by omega),
          Fin.mk_le_mk.mpr (by rw [Finset.mem_range] at hk; omega)⟩, by simp⟩)
      fun _ _ ↦ rfl
  have hR : ∑ i ∈ Finset.Icc a b, (1 : ℝ) / ((b.val - i.val + 1 : ℕ) : ℝ) =
      ∑ k ∈ Finset.range m, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) :=
    Finset.sum_bij (fun i _ ↦ b.val - i.val)
      (fun i hi ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hi; have := hi.1; omega))
      (fun i₁ hi₁ i₂ hi₂ _ ↦ by
        rw [Finset.mem_Icc] at hi₁ hi₂
        have : i₁.val ≤ b.val := hi₁.2; have : i₂.val ≤ b.val := hi₂.2; exact Fin.ext (by omega))
      (fun k hk ↦ ⟨⟨b.val - k, by rw [Finset.mem_range] at hk; omega⟩,
        Finset.mem_Icc.mpr ⟨Fin.mk_le_mk.mpr (by rw [Finset.mem_range] at hk; omega),
          Fin.mk_le_mk.mpr (by omega)⟩, by rw [Finset.mem_range] at hk; dsimp; omega⟩)
      fun _ _ ↦ rfl
  calc ∑ i ∈ Finset.Icc a b, (1 : ℝ) / (distBoundary i (Finset.Icc a b) : ℝ)
      ≤ ∑ i ∈ Finset.Icc a b, ((1 : ℝ) / ((i.val - a.val + 1 : ℕ) : ℝ) +
          (1 : ℝ) / ((b.val - i.val + 1 : ℕ) : ℝ)) := Finset.sum_le_sum hterm
    _ = 2 * ∑ k ∈ Finset.range m, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
        rw [Finset.sum_add_distrib, hL, hR, two_mul]
    _ ≤ 2 * (Real.log (m : ℝ) + 1) := by linarith [harmonic_sum_le_log_add_one m (by omega)]
    _ = 2 * (Real.log ((Finset.Icc a b).card : ℝ) + 1) := by rw [card_Icc_fin hab]

/-- Total inverse boundary distance bound over any interval partition `P`:
`∑ i, 1 / distBoundary i (pieceOf P i) ≤ 2 * P.card * (Real.log n + 1)`. -/
theorem sum_inv_distBoundary_le_card_mul_log {n : ℕ} (_hn : 0 < n)
    {P : Finset (Finset (Fin n))} (hP : IsIntervalPartition n P) :
    ∑ i : Fin n, (1 : ℝ) / (distBoundary i (pieceOf P i) : ℝ) ≤
      2 * (P.card : ℝ) * (Real.log (n : ℝ) + 1) := by
  rw [sum_partition_eq hP]
  calc ∑ J ∈ P, ∑ i ∈ J, (1 : ℝ) / (distBoundary i (pieceOf P i) : ℝ)
      = ∑ J ∈ P, ∑ i ∈ J, (1 : ℝ) / (distBoundary i J : ℝ) :=
        Finset.sum_congr rfl fun J hJ ↦ Finset.sum_congr rfl fun i hi ↦ by
          rw [pieceOf_eq_of_mem hP hJ hi]
    _ ≤ ∑ _ ∈ P, 2 * (Real.log (n : ℝ) + 1) := by
        refine Finset.sum_le_sum fun J hJ ↦ ?_
        have hJ_int := ((isIntervalPartition_iff n P).mp hP).1 J hJ
        have hne := nonempty_of_mem_discreteIntervals hJ_int
        have h1 : ∑ i ∈ J, (1 : ℝ) / (distBoundary i J : ℝ) ≤
            2 * (Real.log (J.card : ℝ) + 1) := by
          conv_lhs => rw [eq_Icc_min'_max' hJ_int]
          conv_rhs => rw [eq_Icc_min'_max' hJ_int]
          exact sum_inv_distBoundary_Icc_le (Finset.min'_le J _ (Finset.max'_mem J hne))
        have hlog : Real.log (J.card : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log
          (Nat.cast_pos.mpr hne.card_pos)
          (by exact_mod_cast (Finset.card_le_univ J).trans_eq (Fintype.card_fin n))
        linarith
    _ = 2 * (P.card : ℝ) * (Real.log (n : ℝ) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]; ring

private theorem rdpPartition_inv_card_shell_sum_le {r : ℕ} (hr : 1 ≤ r) :
    ∃ C₀ > 0, ∀ {n : ℕ} (_hn : 0 < n) (θ : EuclideanSpace ℝ (Fin n)) {δ : ℝ}
      (_hδ0 : 0 < δ) (_hδ1 : δ ≤ 1),
      ∑ I ∈ rdpPartition r θ δ, (1 : ℝ) / (I.card : ℝ) ≤
        (2 * C₀ / (n : ℝ)) * ∑ ℓ ∈ Finset.range (Nat.log 2 n + 1),
          (2 : ℝ) ^ ℓ * min ((2 : ℝ) ^ (-((ℓ : ℝ) * ((r : ℝ) - 1))) / δ) ((2 : ℝ) ^ ℓ) := by
  obtain ⟨C₀, hC₀, hshell⟩ := rdpPartition_shell_card_le hr
  refine ⟨C₀, hC₀, fun {n} hn θ {δ} hδ0 hδ1 ↦ ?_⟩
  let P := rdpPartition r θ δ
  let shell := fun ℓ : ℕ ↦ P.filter fun I ↦
    (1 / 2 : ℝ) * (n : ℝ) / (2 : ℝ) ^ ℓ ≤ (I.card : ℝ) ∧
      (I.card : ℝ) ≤ 2 * (n : ℝ) / (2 : ℝ) ^ ℓ
  have hP := isIntervalPartition_rdpPartition hn r θ δ
  have hcov := rdpPartition_subset_biUnion_shell (r := r) hn θ δ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  calc ∑ I ∈ P, (1 : ℝ) / (I.card : ℝ)
      ≤ ∑ I ∈ (Finset.range (Nat.log 2 n + 1)).biUnion shell, (1 : ℝ) / (I.card : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ ↦ by positivity
    _ ≤ ∑ ℓ ∈ Finset.range (Nat.log 2 n + 1), ∑ I ∈ shell ℓ, (1 : ℝ) / (I.card : ℝ) :=
        sum_biUnion_le_sum_of_nonneg fun _ ↦ by positivity
    _ ≤ ∑ ℓ ∈ Finset.range (Nat.log 2 n + 1), (2 * C₀ / (n : ℝ)) *
          ((2 : ℝ) ^ ℓ * min ((2 : ℝ) ^ (-((ℓ : ℝ) * ((r : ℝ) - 1))) / δ) ((2 : ℝ) ^ ℓ)) := by
        refine Finset.sum_le_sum fun ℓ _ ↦ ?_
        have hinv : ∀ I ∈ shell ℓ, (1 : ℝ) / (I.card : ℝ) ≤ 2 * (2 : ℝ) ^ ℓ / (n : ℝ) := by
          intro I hI; have hlo := (Finset.mem_filter.mp hI).2.1
          have hI_pos : (0 : ℝ) < I.card := Nat.cast_pos.mpr (card_pos_of_mem_discreteIntervals
            (((isIntervalPartition_iff n P).mp hP).1 I (Finset.mem_filter.mp hI).1))
          rw [div_le_div_iff₀ hI_pos hn_pos]; rw [div_le_iff₀ (by positivity)] at hlo; linarith
        calc ∑ I ∈ shell ℓ, (1 : ℝ) / (I.card : ℝ)
            ≤ ((shell ℓ).card : ℝ) * (2 * (2 : ℝ) ^ ℓ / (n : ℝ)) :=
              (Finset.sum_le_sum hinv).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
          _ ≤ (C₀ * min ((2 : ℝ) ^ (-((ℓ : ℝ) * ((r : ℝ) - 1))) / δ) ((2 : ℝ) ^ ℓ)) *
                (2 * (2 : ℝ) ^ ℓ / (n : ℝ)) :=
              mul_le_mul_of_nonneg_right (hshell hn θ hδ0 hδ1 ℓ) (by positivity)
          _ = _ := by ring
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- Shell sum bound on `T_2 = ∑ I ∈ rdpPartition r θ δ, 1 / |I|` for `r ≥ 3`. -/
theorem sum_inv_card_rdpPartition_ge_three {r : ℕ} (hr : 3 ≤ r) :
    ∃ C > 0, ∀ {n : ℕ} (_hn : 0 < n) (θ : EuclideanSpace ℝ (Fin n)) {δ : ℝ}
      (_hδ0 : 0 < δ) (_hδ1 : δ ≤ 1),
      ∑ I ∈ rdpPartition r θ δ, (1 : ℝ) / (I.card : ℝ) ≤
        C * δ ^ (-(2 / (r : ℝ))) / (n : ℝ) := by
  obtain ⟨C₀, hC₀, hbase⟩ := rdpPartition_inv_card_shell_sum_le (by omega : 1 ≤ r)
  refine ⟨12 * C₀, by positivity, fun {n} hn θ {δ} hδ0 hδ1 ↦ ?_⟩
  have hr3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hgeom := min_two_pow_sum_le (by norm_num : (1 : ℝ) ≤ 2)
    (by linarith : (1 : ℝ) ≤ (r : ℝ) - 2) hδ0 hδ1 (Nat.log 2 n + 1)
  rw [show (2 : ℝ) + ((r : ℝ) - 2) = (r : ℝ) by ring,
    show (2 : ℝ) ^ (2 : ℝ) + 2 = 6 by norm_num] at hgeom
  have heq : ∑ ℓ ∈ Finset.range (Nat.log 2 n + 1),
      (2 : ℝ) ^ ℓ * min ((2 : ℝ) ^ (-((ℓ : ℝ) * ((r : ℝ) - 1))) / δ) ((2 : ℝ) ^ ℓ) =
      ∑ ℓ ∈ Finset.range (Nat.log 2 n + 1),
        min ((2 : ℝ) ^ (-((ℓ : ℝ) * ((r : ℝ) - 2))) / δ) ((2 : ℝ) ^ ((ℓ : ℝ) * (2 : ℝ))) := by
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [mul_min_of_nonneg _ _ (by positivity)]; congr 1
    · rw [mul_div_assoc', ← Real.rpow_natCast (2 : ℝ) ℓ, ← Real.rpow_add (by norm_num)]
      congr 2; ring
    · rw [← Real.rpow_natCast (2 : ℝ) ℓ, ← Real.rpow_add (by norm_num)]; congr 1; ring
  exact (((hbase hn θ hδ0 hδ1).trans_eq (by rw [heq])).trans
    (mul_le_mul_of_nonneg_left hgeom (by positivity))).trans_eq (by ring)

/-- Shell sum bound on `T_2 = ∑ I ∈ rdpPartition 2 θ δ, 1 / |I|` for `r = 2` (`n ≥ 2`). -/
theorem sum_inv_card_rdpPartition_two :
    ∃ C > 0, ∀ {n : ℕ} (_hn : 2 ≤ n) (θ : EuclideanSpace ℝ (Fin n)) {δ : ℝ}
      (_hδ0 : 0 < δ) (_hδ1 : δ ≤ 1),
      ∑ I ∈ rdpPartition 2 θ δ, (1 : ℝ) / (I.card : ℝ) ≤
        C * Real.log (n : ℝ) / ((n : ℝ) * δ) := by
  obtain ⟨C₀, hC₀, hbase⟩ := rdpPartition_inv_card_shell_sum_le (r := 2) (by norm_num)
  refine ⟨4 * C₀ / Real.log 2, div_pos (by positivity) (Real.log_pos one_lt_two),
    fun {n} hn θ {δ} hδ0 hδ1 ↦ ?_⟩
  have hn_pos : 0 < n := by omega
  have hterm : ∀ ℓ ∈ Finset.range (Nat.log 2 n + 1),
      (2 : ℝ) ^ ℓ * min ((2 : ℝ) ^ (-((ℓ : ℝ) * (((2 : ℕ) : ℝ) - 1))) / δ) ((2 : ℝ) ^ ℓ) ≤
        1 / δ := fun ℓ _ ↦ by
    have h1 := min_le_left ((2 : ℝ) ^ (-((ℓ : ℝ) * (((2 : ℕ) : ℝ) - 1))) / δ) ((2 : ℝ) ^ ℓ)
    have hcancel : (2 : ℝ) ^ ℓ * ((2 : ℝ) ^ (-((ℓ : ℝ) * (((2 : ℕ) : ℝ) - 1))) / δ) = 1 / δ := by
      rw [show ((2 : ℕ) : ℝ) - 1 = 1 by norm_num, mul_one, mul_div_assoc',
        ← Real.rpow_natCast (2 : ℝ) ℓ, ← Real.rpow_add (by norm_num), add_neg_cancel,
        Real.rpow_zero]
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq hcancel
  have hlog_ge1 : 1 ≤ Nat.log 2 n :=
    (Nat.le_log_iff_pow_le (by norm_num) hn_pos.ne').mpr (by omega)
  have hlog_le : (Nat.log 2 n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := by
    rw [le_div_iff₀ (Real.log_pos one_lt_two)]
    have hlog := Real.log_le_log (by positivity)
      (by exact_mod_cast Nat.pow_log_le_self 2 hn_pos.ne' : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ))
    rwa [Real.log_pow] at hlog
  have hcount : ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ 2 * (Real.log (n : ℝ) / Real.log 2) := by
    push_cast; linarith [show (1 : ℝ) ≤ (Nat.log 2 n : ℝ) by exact_mod_cast hlog_ge1]
  have hsum : ∑ ℓ ∈ Finset.range (Nat.log 2 n + 1),
      (2 : ℝ) ^ ℓ * min ((2 : ℝ) ^ (-((ℓ : ℝ) * (((2 : ℕ) : ℝ) - 1))) / δ) ((2 : ℝ) ^ ℓ) ≤
      2 * (Real.log (n : ℝ) / Real.log 2) * (1 / δ) :=
    (Finset.sum_le_sum hterm).trans (by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcount (by positivity))
  exact ((hbase hn_pos θ hδ0 hδ1).trans
    (mul_le_mul_of_nonneg_left hsum (by positivity))).trans_eq (by ring)

end PartitionSumBounds

/-! ### 5. Greedy `r = 1` Partition (`thm:slow`) and Full `prop:piecewise` -/

section GreedyVariationPartition

private noncomputable def greedyScanPairs (n : ℕ) (P : ℕ → ℕ → Prop)
    [DecidableRel P] (a : ℕ) : List (ℕ × ℕ) :=
  if ha : a < n then
    let S := (Finset.Ico a n).filter (P a)
    if hS : S.Nonempty then
      if hb1 : S.max' hS + 1 < n then (a, S.max' hS) :: greedyScanPairs n P (S.max' hS + 1)
      else [(a, S.max' hS)]
    else [(a, n - 1)]
  else []
termination_by n - a
decreasing_by
  have := (Finset.mem_Ico.mp (Finset.mem_filter.mp
    (((Finset.Ico a n).filter (P a)).max'_mem hS)).1).1
  omega

private theorem greedyScanPairs_def (n : ℕ) (P : ℕ → ℕ → Prop) [DecidableRel P] (a : ℕ) :
    greedyScanPairs n P a =
      if _ha : a < n then
        let S := (Finset.Ico a n).filter (P a)
        if hS : S.Nonempty then
          if _hb1 : S.max' hS + 1 < n then (a, S.max' hS) :: greedyScanPairs n P (S.max' hS + 1)
          else [(a, S.max' hS)]
        else [(a, n - 1)]
      else [] := by conv_lhs => rw [greedyScanPairs]

private def IsContiguousChain (a endIdx : ℕ) : List (ℕ × ℕ) → Prop
  | [] => False
  | [(x, y)] => x = a ∧ x ≤ y ∧ y = endIdx
  | (x, y) :: q :: rest => x = a ∧ x ≤ y ∧ IsContiguousChain (y + 1) endIdx (q :: rest)

private theorem isContiguousChain_le {a e : ℕ} {L : List (ℕ × ℕ)}
    (hL : IsContiguousChain a e L) : a ≤ e := by
  induction L generalizing a with
  | nil => exact absurd hL (by simp [IsContiguousChain])
  | cons _ rest ih =>
    rcases rest with _ | ⟨_, _⟩
    · obtain ⟨rfl, h1, rfl⟩ := hL; exact h1
    · obtain ⟨rfl, h1, h2⟩ := hL; exact h1.trans ((Nat.le_succ _).trans (ih h2))

private theorem isContiguousChain_length_pos {a e : ℕ} {L : List (ℕ × ℕ)}
    (hL : IsContiguousChain a e L) : 1 ≤ L.length := by
  cases L with
  | nil => exact absurd hL (by simp [IsContiguousChain])
  | cons _ _ => simp

private theorem isContiguousChain_snd_lt {n a x y : ℕ} {q : ℕ × ℕ} {rest : List (ℕ × ℕ)}
    (hL : IsContiguousChain a (n - 1) ((x, y) :: q :: rest)) : y + 1 < n := by
  obtain ⟨_, _, hrest⟩ := hL; have h1 := isContiguousChain_le hrest; rcases q with ⟨qx, _⟩
  have h2 : qx = y + 1 := by cases rest <;> exact hrest.1
  omega

private def NonLastViolates (n : ℕ) (P : ℕ → ℕ → Prop) : List (ℕ × ℕ) → Prop
  | [] | [_] => True
  | (x, y) :: q :: rest => y + 1 < n ∧ ¬ P x (y + 1) ∧ NonLastViolates n P (q :: rest)

private theorem greedyScanPairs_spec (n : ℕ) (P : ℕ → ℕ → Prop) [DecidableRel P]
    (hPrefl : ∀ a < n, P a a) (a : ℕ) (ha : a < n) :
    IsContiguousChain a (n - 1) (greedyScanPairs n P a) ∧
      (∀ p ∈ greedyScanPairs n P a, P p.1 p.2) ∧
      NonLastViolates n P (greedyScanPairs n P a) := by
  rw [greedyScanPairs_def, dite_eq_left ha]
  set S := (Finset.Ico a n).filter (P a)
  have hS : S.Nonempty :=
    ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, ha⟩, hPrefl a ha⟩⟩
  rw [dite_eq_left hS]; set b := S.max' hS
  have hb_mem := Finset.mem_filter.mp (S.max'_mem hS)
  have hba : a ≤ b := (Finset.mem_Ico.mp hb_mem.1).1
  have hbn : b < n := (Finset.mem_Ico.mp hb_mem.1).2
  by_cases hb1 : b + 1 < n
  · rw [dite_eq_left hb1]
    have hba' : a ≤ ((Finset.Ico a n).filter (P a)).max' hS := hba
    have hb1' : ((Finset.Ico a n).filter (P a)).max' hS + 1 < n := hb1
    have ih := greedyScanPairs_spec n P hPrefl (b + 1) hb1
    have hnon : greedyScanPairs n P (b + 1) ≠ [] := fun he ↦ by
      have hch := ih.1; rw [he, IsContiguousChain] at hch; exact hch
    obtain ⟨q, rest, hqr⟩ := List.exists_cons_of_ne_nil hnon
    have hviol : ¬ P a (b + 1) := fun hP1 ↦ by
      have hle := Finset.le_max' S (b + 1)
        (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hb1⟩, hP1⟩)
      change b + 1 ≤ b at hle; omega
    refine ⟨?_, fun p hp ↦ (List.mem_cons.mp hp).elim (· ▸ hb_mem.2) (ih.2.1 p), ?_⟩
    · rw [hqr]; exact ⟨rfl, hba, hqr ▸ ih.1⟩
    · rw [hqr]; exact ⟨hb1, hviol, hqr ▸ ih.2.2⟩
  · rw [dite_eq_right hb1]
    exact ⟨⟨rfl, hba, by omega⟩, fun p hp ↦ (List.mem_singleton.mp hp).symm ▸ hb_mem.2, trivial⟩
termination_by n - a
decreasing_by omega

private def pairIcc (n : ℕ) (p : ℕ × ℕ) : Finset (Fin n) :=
  if h : p.1 ≤ p.2 ∧ p.2 < n then Finset.Icc ⟨p.1, by omega⟩ ⟨p.2, h.2⟩ else ∅

private def pairsToFinset (n : ℕ) (L : List (ℕ × ℕ)) : Finset (Finset (Fin n)) :=
  (L.map (pairIcc n)).toFinset

private theorem pairsToFinset_aux {n a : ℕ} (ha : a < n) (L : List (ℕ × ℕ))
    (hL : IsContiguousChain a (n - 1) L) :
    (∀ I ∈ pairsToFinset n L, I ∈ discreteIntervals n) ∧
      (pairsToFinset n L : Set (Finset (Fin n))).PairwiseDisjoint id ∧
      (pairsToFinset n L).biUnion id =
        Finset.Icc ⟨a, ha⟩ ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ := by
  induction L generalizing a with
  | nil => exact absurd hL (by simp [IsContiguousChain])
  | cons p rest ih =>
    rcases rest with _ | ⟨q, rest'⟩
    · rcases p with ⟨x, y⟩; obtain ⟨rfl, hxy, rfl⟩ := hL
      have hp : pairIcc n (x, n - 1) =
          Finset.Icc ⟨x, ha⟩ ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ := by
        rw [pairIcc, dite_eq_left ⟨hxy, Nat.sub_lt (by omega) Nat.one_pos⟩]
      rw [show pairsToFinset n [(x, n - 1)] =
          {Finset.Icc ⟨x, ha⟩ ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩} by
        simp [pairsToFinset, hp]]
      exact ⟨fun I hI ↦ (Finset.mem_singleton.mp hI).symm ▸
        Icc_mem_discreteIntervals (Fin.mk_le_mk.mpr hxy), by simp, by simp⟩
    · rcases p with ⟨x, y⟩; have hyn1 := isContiguousChain_snd_lt hL
      obtain ⟨rfl, hxy, hrest⟩ := hL; have ih' := ih hyn1 hrest
      have hp : pairIcc n (x, y) = Finset.Icc ⟨x, ha⟩ ⟨y, by omega⟩ := by
        rw [pairIcc, dite_eq_left ⟨hxy, by omega⟩]
      rw [show pairsToFinset n ((x, y) :: q :: rest') =
          insert (Finset.Icc ⟨x, ha⟩ ⟨y, by omega⟩) (pairsToFinset n (q :: rest')) by
        simp [pairsToFinset, hp]]
      refine ⟨fun I hI ↦ (Finset.mem_insert.mp hI).elim
        (· ▸ Icc_mem_discreteIntervals (Fin.mk_le_mk.mpr hxy)) (ih'.1 I), ?_, ?_⟩
      · rw [Finset.coe_insert]; refine ih'.2.1.insert fun J hJ _ ↦ ?_
        rw [Finset.disjoint_left]; intro z hzI hzJ; dsimp only [id_eq] at hzI hzJ
        have hzU := Finset.subset_biUnion_of_mem id hJ hzJ
        rw [ih'.2.2, Finset.mem_Icc] at hzU; rw [Finset.mem_Icc] at hzI
        have : z.val ≤ y := hzI.2; have : y + 1 ≤ z.val := hzU.1; omega
      · rw [Finset.biUnion_insert, id_eq, ih'.2.2]
        ext z; simp only [Finset.mem_union, Finset.mem_Icc, Fin.le_def]; omega

private theorem isIntervalPartition_pairsToFinset {n : ℕ} (hn : 0 < n) (L : List (ℕ × ℕ))
    (hL : IsContiguousChain 0 (n - 1) L) : IsIntervalPartition n (pairsToFinset n L) := by
  have h := pairsToFinset_aux hn L hL
  refine (isIntervalPartition_iff n _).mpr ⟨h.1, h.2.1, ?_⟩
  rw [h.2.2]; ext x
  simp only [Finset.mem_Icc, Finset.mem_univ, Fin.le_def, Nat.zero_le, true_and, iff_true]
  omega

private theorem pairsToFinset_card_le {n : ℕ} (L : List (ℕ × ℕ)) :
    (pairsToFinset n L).card ≤ L.length := by
  rw [pairsToFinset]; exact (List.toFinset_card_le _).trans (by simp)

private theorem pairsToFinset_sum_le {n : ℕ} (L : List (ℕ × ℕ)) (f : Finset (Fin n) → ℝ)
    (hf : ∀ I, 0 ≤ f I) :
    ∑ I ∈ pairsToFinset n L, f I ≤ (L.map (fun p ↦ f (pairIcc n p))).sum := by
  induction L with
  | nil => simp [pairsToFinset]
  | cons p rest ih =>
    rw [show pairsToFinset n (p :: rest) = insert (pairIcc n p) (pairsToFinset n rest) by
      simp [pairsToFinset], List.map_cons, List.sum_cons]
    by_cases hmem : pairIcc n p ∈ pairsToFinset n rest
    · rw [Finset.insert_eq_of_mem hmem]; linarith [hf (pairIcc n p)]
    · rw [Finset.sum_insert hmem]; linarith

private noncomputable def nonLastExtSum {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) :
    List (ℕ × ℕ) → ℝ
  | [] | [_] => 0
  | (x, y) :: q :: rest =>
      (if h : x ≤ y + 1 ∧ y + 1 < n then
        intervalTotalVariation 1 (Finset.Icc ⟨x, by omega⟩ ⟨y + 1, h.2⟩) θ else 0) +
        nonLastExtSum θ (q :: rest)

private theorem nonLastExtSum_le {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) {a : ℕ} (ha : a < n)
    (L : List (ℕ × ℕ)) (hL : IsContiguousChain a (n - 1) L) :
    nonLastExtSum θ L ≤ ∑ k ∈ Finset.Ico a (n - 1), |edgeDiff θ k| := by
  induction L generalizing a with
  | nil => exact absurd hL (by simp [IsContiguousChain])
  | cons p rest ih =>
    rcases rest with _ | ⟨q, rest'⟩
    · rw [nonLastExtSum]; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    · rcases p with ⟨x, y⟩; have hyn1 := isContiguousChain_snd_lt hL
      obtain ⟨rfl, _, hrest⟩ := hL; have ih' := ih hyn1 hrest
      rw [nonLastExtSum, dite_eq_left ⟨by omega, hyn1⟩,
        intervalTotalVariation_one_Icc (Fin.mk_le_mk.mpr (by omega))]
      have hconsec := Finset.sum_Ico_consecutive (f := fun k ↦ |edgeDiff θ k|)
        (by omega : x ≤ y + 1) (by omega : y + 1 ≤ n - 1)
      change ∑ k ∈ Finset.Ico x (y + 1), |edgeDiff θ k| + nonLastExtSum θ (q :: rest') ≤ _
      linarith

private theorem sum_Ico_edgeDiff_eq_tv {n : ℕ} (hn : 0 < n) (θ : EuclideanSpace ℝ (Fin n)) :
    ∑ k ∈ Finset.Ico 0 (n - 1), |edgeDiff θ k| = totalVariation 1 θ := by
  rw [← intervalTotalVariation_univ hn 1 θ]
  have huni : (Finset.univ : Finset (Fin n)) =
      Finset.Icc ⟨0, hn⟩ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_Icc, Fin.le_def, Nat.zero_le, true_and, true_iff]
    omega
  rw [huni, intervalTotalVariation_one_Icc (Fin.mk_le_mk.mpr (Nat.zero_le _))]

private abbrev tvGreedyPred {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) (τ : ℝ) (a b : ℕ) : Prop :=
  if h : a ≤ b ∧ b < n then
    intervalTotalVariation 1 (Finset.Icc ⟨a, by omega⟩ ⟨b, h.2⟩) θ ≤ τ
  else False

private theorem nonLastExtSum_ge_of_tv {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) (τ : ℝ) :
    ∀ {a} (L : List (ℕ × ℕ)), IsContiguousChain a (n - 1) L →
      NonLastViolates n (tvGreedyPred θ τ) L →
      ((L.length - 1 : ℕ) : ℝ) * τ ≤ nonLastExtSum θ L
  | _, [], hch, _ => absurd hch (by simp [IsContiguousChain])
  | _, [_], _, _ => by simp [nonLastExtSum]
  | _, (x, y) :: q :: rest, hch, hv => by
    obtain ⟨rfl, _, hch'⟩ := hch; obtain ⟨hyn1, hnot, hv'⟩ := hv
    dsimp [tvGreedyPred] at hnot; rw [dite_eq_left ⟨by omega, hyn1⟩] at hnot
    have hgt := lt_of_not_ge hnot
    have ih := nonLastExtSum_ge_of_tv θ τ (q :: rest) hch' hv'
    rw [nonLastExtSum, dite_eq_left ⟨by omega, hyn1⟩, List.length_cons, Nat.add_sub_cancel]
    have hlen : ((q :: rest).length : ℝ) = (((q :: rest).length - 1 : ℕ) : ℝ) + 1 := by
      simp only [List.length_cons, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    rw [hlen]; linarith

private theorem greedy_tv_len_one_of_zero {n : ℕ} (hn : 0 < n) (θ : EuclideanSpace ℝ (Fin n))
    (δ : ℝ) (hV0 : totalVariation 1 θ = 0) (L : List (ℕ × ℕ))
    (hch : IsContiguousChain 0 (n - 1) L)
    (hv : NonLastViolates n (tvGreedyPred θ (totalVariation 1 θ * δ)) L) : L.length = 1 := by
  rcases L with _ | ⟨⟨x, y⟩, _ | ⟨q, rest'⟩⟩
  · exact absurd hch (by simp [IsContiguousChain])
  · rfl
  · obtain ⟨rfl, _, _⟩ := hch; obtain ⟨hyn1, hnot, _⟩ := hv
    dsimp [tvGreedyPred] at hnot; rw [dite_eq_left ⟨by omega, hyn1⟩] at hnot
    have hgt := lt_of_not_ge hnot
    have htot := (intervalTotalVariation_mono_subset 1 (univ_mem_discreteIntervals hn)
      (Finset.subset_univ (Finset.Icc ⟨0, by omega⟩ ⟨y + 1, hyn1⟩)) θ).trans_eq
      (intervalTotalVariation_univ hn 1 θ)
    rw [hV0] at hgt htot; linarith

private theorem greedyTVPartition_spec {n : ℕ} (hn : 0 < n) (θ : EuclideanSpace ℝ (Fin n))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let L := greedyScanPairs n (tvGreedyPred θ (totalVariation 1 θ * δ)) 0
    let P := pairsToFinset n L
    IsIntervalPartition n P ∧
      (∀ I ∈ P, intervalTotalVariation 1 I θ ≤ totalVariation 1 θ * δ) ∧
      (P.card : ℝ) ≤ 2 * δ ^ (-(1 / ((1 : ℕ) : ℝ))) := by
  let V := totalVariation 1 θ
  have hPrefl : ∀ a < n, tvGreedyPred θ (V * δ) a a := fun a ha ↦ by
    dsimp [tvGreedyPred]; rw [dite_eq_left ⟨le_rfl, ha⟩, intervalTotalVariation_one_Icc le_rfl]
    simp only [Finset.Ico_self, Finset.sum_empty]
    exact mul_nonneg (totalVariation_nonneg 1 θ) hδ0.le
  let L := greedyScanPairs n (tvGreedyPred θ (V * δ)) 0
  have hspec := greedyScanPairs_spec n (tvGreedyPred θ (V * δ)) hPrefl 0 hn
  let P := pairsToFinset n L
  have hpart : IsIntervalPartition n P := isIntervalPartition_pairsToFinset hn L hspec.1
  have htv : ∀ I ∈ P, intervalTotalVariation 1 I θ ≤ V * δ := by
    intro I hI; dsimp only [P, pairsToFinset] at hI; rw [List.mem_toFinset, List.mem_map] at hI
    obtain ⟨p, hpL, rfl⟩ := hI; have hp := hspec.2.1 p hpL
    dsimp [tvGreedyPred] at hp; split_ifs at hp with h; rw [pairIcc, dite_eq_left h]; exact hp
  have hle_V : ((L.length - 1 : ℕ) : ℝ) * (V * δ) ≤ V :=
    (nonLastExtSum_ge_of_tv θ (V * δ) L hspec.1 hspec.2.2).trans
      ((nonLastExtSum_le θ hn L hspec.1).trans_eq (sum_Ico_edgeDiff_eq_tv hn θ))
  have hcard_le : (P.card : ℝ) ≤ 2 * δ ^ (-(1 / ((1 : ℕ) : ℝ))) := by
    rw [Nat.cast_one, div_one, Real.rpow_neg_one, ← div_eq_mul_inv]
    have h1_le_inv : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ0).mpr hδ1
    have hP_le_L : (P.card : ℝ) ≤ (L.length : ℝ) := by exact_mod_cast pairsToFinset_card_le L
    have hL_pos := isContiguousChain_length_pos hspec.1
    have hL_cast : (L.length : ℝ) = ((L.length - 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (Nat.sub_add_cancel hL_pos).symm
    by_cases hV0 : V = 0
    · have hL1 := greedy_tv_len_one_of_zero hn θ δ hV0 L hspec.1 hspec.2.2
      rw [hL1, Nat.cast_one] at hP_le_L; rw [div_eq_mul_inv]; linarith
    · have hVpos : 0 < V := lt_of_le_of_ne (totalVariation_nonneg 1 θ) (Ne.symm hV0)
      have hmul : ((L.length - 1 : ℕ) : ℝ) * δ * V ≤ 1 * V := by linarith
      have hLm1 : ((L.length - 1 : ℕ) : ℝ) ≤ 1 / δ :=
        (le_div_iff₀ hδ0).mpr (le_of_mul_le_mul_right hmul hVpos)
      rw [div_eq_mul_inv] at hLm1 ⊢; linarith
  exact ⟨hpart, htv, hcard_le⟩

private noncomputable def mergeLastPair (τ V : ℝ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | [p] => [p]
  | [p, q] => if ((q.2 - q.1 + 1 : ℕ) : ℝ) < τ / V then [(p.1, q.2)] else [p, q]
  | p :: q :: r :: rest => p :: mergeLastPair τ V (q :: r :: rest)

private theorem mergeLastPair_length_le (τ V : ℝ) (L : List (ℕ × ℕ)) :
    (mergeLastPair τ V L).length ≤ L.length := by
  match L with
  | [] | [_] => simp [mergeLastPair]
  | [_, _] => rw [mergeLastPair]; split_ifs <;> simp
  | _ :: q :: r :: rest =>
    rw [mergeLastPair, List.length_cons, List.length_cons]
    exact Nat.succ_le_succ (mergeLastPair_length_le τ V (q :: r :: rest))

private theorem isContiguousChain_mergeLastPair (τ V : ℝ) {a endIdx : ℕ} (L : List (ℕ × ℕ))
    (hL : IsContiguousChain a endIdx L) : IsContiguousChain a endIdx (mergeLastPair τ V L) := by
  match L with
  | [] | [_] => exact hL
  | [p, q] =>
    rw [mergeLastPair]; split_ifs
    · rcases p with ⟨x, y⟩; rcases q with ⟨u, v⟩
      obtain ⟨rfl, hp, rfl, hq, rfl⟩ := hL; exact ⟨rfl, by omega, rfl⟩
    · exact hL
  | _ :: q :: r :: rest =>
    rw [mergeLastPair]; obtain ⟨rfl, hp, hrest⟩ := hL
    have ih := isContiguousChain_mergeLastPair τ V (q :: r :: rest) hrest
    have hne : mergeLastPair τ V (q :: r :: rest) ≠ [] := fun he ↦ by
      rw [he, IsContiguousChain] at ih; exact ih
    obtain ⟨q', rest', hqr⟩ := List.exists_cons_of_ne_nil hne
    rw [hqr] at ih ⊢; exact ⟨rfl, hp, ih⟩

private abbrev slowGreedyPred {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) (τ : ℝ) (a b : ℕ) : Prop :=
  if h : a ≤ b ∧ b < n then
    ((b - a + 1 : ℕ) : ℝ) * intervalTotalVariation 1 (Finset.Icc ⟨a, by omega⟩ ⟨b, h.2⟩) θ ≤ τ
  else False

/-- Greedy variation partition of `Fin n` for `r = 1` (Fused Lasso / TVD) at scale `τ`. -/
noncomputable def greedyVariationPartition {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) (τ : ℝ) :
    Finset (Finset (Fin n)) :=
  if 0 < n then
    pairsToFinset n (mergeLastPair τ (totalVariation 1 θ)
      (greedyScanPairs n (slowGreedyPred θ τ) 0))
  else ∅

theorem isIntervalPartition_greedyVariationPartition {n : ℕ} (hn : 0 < n)
    (θ : EuclideanSpace ℝ (Fin n)) {τ : ℝ} (hτ : 0 < τ) :
    IsIntervalPartition n (greedyVariationPartition θ τ) := by
  rw [greedyVariationPartition, ite_eq_left hn]
  have hPrefl : ∀ a < n, slowGreedyPred θ τ a a := fun a ha ↦ by
    dsimp [slowGreedyPred]; rw [dite_eq_left ⟨le_rfl, ha⟩, intervalTotalVariation_one_Icc le_rfl]
    simp only [Finset.Ico_self, Finset.sum_empty, mul_zero]; exact hτ.le
  have hspec := greedyScanPairs_spec n (slowGreedyPred θ τ) hPrefl 0 hn
  exact isIntervalPartition_pairsToFinset hn _ (isContiguousChain_mergeLastPair _ _ _ hspec.1)

private theorem sum_inv_sq_shift_le (L : ℕ) (hL : 1 ≤ L) (m : ℕ) :
    ∑ k ∈ Finset.range m, (1 : ℝ) / ((k + 1 + L : ℕ) : ℝ) ^ 2 ≤
      (1 : ℝ) / (L : ℝ) - (1 : ℝ) / ((L + m : ℕ) : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have h1 : (0 : ℝ) < (L + m : ℕ) := by positivity
    have hc1 : ((L + (m + 1) : ℕ) : ℝ) = ((L + m : ℕ) : ℝ) + 1 := by push_cast; ring
    have hc2 : ((m + 1 + L : ℕ) : ℝ) = ((L + m : ℕ) : ℝ) + 1 := by push_cast; ring
    have hstep : (1 : ℝ) / ((m + 1 + L : ℕ) : ℝ) ^ 2 ≤
        (1 : ℝ) / ((L + m : ℕ) : ℝ) - (1 : ℝ) / ((L + (m + 1) : ℕ) : ℝ) := by
      rw [hc1, hc2, div_sub_div _ _ h1.ne' (by linarith : ((L + m : ℕ) : ℝ) + 1 ≠ 0),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

private noncomputable def pairBiasSq {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) (a b : ℕ) : ℝ :=
  if h : a ≤ b ∧ b < n then
    let J := Finset.Icc (⟨a, by omega⟩ : Fin n) ⟨b, h.2⟩
    ∑ i ∈ J, (max |biasPos 0 i J θ| |biasNeg 0 i J θ|) ^ 2
  else 0

private theorem pairBiasSq_unmerged_le {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) {a b : ℕ}
    (hab : a ≤ b) (hbn : b < n) {τ : ℝ}
    (hle : ((b - a + 1 : ℕ) : ℝ) *
      intervalTotalVariation 1 (Finset.Icc ⟨a, by omega⟩ ⟨b, hbn⟩) θ ≤ τ) :
    pairBiasSq θ a b ≤ τ * intervalTotalVariation 1 (Finset.Icc ⟨a, by omega⟩ ⟨b, hbn⟩) θ := by
  rw [pairBiasSq, dite_eq_left ⟨hab, hbn⟩]
  let J := Finset.Icc (⟨a, by omega⟩ : Fin n) ⟨b, hbn⟩
  have hJ_int :=
    Icc_mem_discreteIntervals (Fin.mk_le_mk.mpr hab : (⟨a, by omega⟩ : Fin n) ≤ ⟨b, hbn⟩)
  have hterm : ∀ i ∈ J, (max |biasPos 0 i J θ| |biasNeg 0 i J θ|) ^ 2 ≤
      (intervalTotalVariation 1 J θ) ^ 2 := fun i hi ↦
    (sq_le_sq₀ (le_max_of_le_left (abs_nonneg _)) (intervalTotalVariation_nonneg _ _ _)).mpr
      (abs_bias_le_of_uniform_bound hi θ fun I hI ↦ by
        rw [mem_subintervalsContaining] at hI
        exact (abs_localPolyProj_zero_sub_le hI.1 θ hI.2.1).trans
          (intervalTotalVariation_mono_subset 1 hJ_int hI.2.2 θ))
  calc ∑ i ∈ J, (max |biasPos 0 i J θ| |biasNeg 0 i J θ|) ^ 2
      ≤ (J.card : ℝ) * (intervalTotalVariation 1 J θ) ^ 2 :=
        (Finset.sum_le_sum hterm).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    _ = (((b - a + 1 : ℕ) : ℝ) * intervalTotalVariation 1 J θ) *
          intervalTotalVariation 1 J θ := by
        rw [card_Icc_fin (Fin.mk_le_mk.mpr hab)]; dsimp; ring
    _ ≤ τ * intervalTotalVariation 1 J θ :=
        mul_le_mul_of_nonneg_right hle (intervalTotalVariation_nonneg _ _ _)

private theorem bias_merged_left_pt {n : ℕ} (θ : EuclideanSpace ℝ (Fin n))
    {a b c d : ℕ} (hab : a ≤ b) (hbc : b + 1 = c) (hcd : c ≤ d) (hdn : d < n)
    {i : Fin n} (hiBp : i ∈ Finset.Icc (⟨a, by omega⟩ : Fin n) ⟨b, by omega⟩) :
    max |biasPos 0 i (Finset.Icc ⟨a, by omega⟩ ⟨d, hdn⟩) θ|
        |biasNeg 0 i (Finset.Icc ⟨a, by omega⟩ ⟨d, hdn⟩) θ| ≤
      intervalTotalVariation 1 (Finset.Icc ⟨a, by omega⟩ ⟨b, by omega⟩) θ +
        ((d - c + 1 : ℕ) : ℝ) / ((b - i.val + 1 + (d - c + 1) : ℕ) : ℝ) *
          intervalTotalVariation 1 (Finset.Icc ⟨a, by omega⟩ ⟨d, hdn⟩) θ := by
  let Bp := Finset.Icc (⟨a, by omega⟩ : Fin n) ⟨b, by omega⟩
  let B' := Finset.Icc (⟨a, by omega⟩ : Fin n) ⟨d, hdn⟩
  have hBp_int := Icc_mem_discreteIntervals
    (Fin.mk_le_mk.mpr hab : (⟨a, by omega⟩ : Fin n) ≤ ⟨b, by omega⟩)
  have hB'_int := Icc_mem_discreteIntervals
    (Fin.mk_le_mk.mpr (by omega : a ≤ d) : (⟨a, by omega⟩ : Fin n) ≤ ⟨d, hdn⟩)
  have hiBp_mem : i ∈ Bp := hiBp
  have hi_le_b : i.val ≤ b := (Finset.mem_Icc.mp hiBp).2
  have hiB' : i ∈ B' := Finset.mem_Icc.mpr
    ⟨(Finset.mem_Icc.mp hiBp).1, (Finset.mem_Icc.mp hiBp).2.trans (Fin.mk_le_mk.mpr (by omega))⟩
  refine abs_bias_le_of_uniform_bound hiB' θ fun I hI ↦ ?_
  rw [mem_subintervalsContaining] at hI
  obtain ⟨x, y, hxy, rfl⟩ := mem_discreteIntervals_iff.mp hI.1
  have hxi : x.val ≤ i.val := (Finset.mem_Icc.mp hI.2.1).1
  have hxB' : a ≤ x.val := (Finset.mem_Icc.mp (hI.2.2 (Finset.mem_Icc.mpr ⟨le_rfl, hxy⟩))).1
  have hyB' : y.val ≤ d := (Finset.mem_Icc.mp (hI.2.2 (Finset.mem_Icc.mpr ⟨hxy, le_rfl⟩))).2
  by_cases hyb : y.val ≤ b
  · have hsub : Finset.Icc x y ⊆ Bp := fun t ht ↦ by
      rw [Finset.mem_Icc] at ht ⊢
      exact ⟨Fin.mk_le_mk.mpr (hxB'.trans ht.1),
        Fin.mk_le_mk.mpr ((Fin.le_def.mp ht.2).trans hyb)⟩
    exact (abs_localPolyProj_zero_sub_le hI.1 θ hI.2.1).trans
      ((intervalTotalVariation_mono_subset 1 hBp_int hsub θ).trans (le_add_of_nonneg_right
        (mul_nonneg (by positivity) (intervalTotalVariation_nonneg _ _ _))))
  · let I1 := Finset.Icc x ⟨b, by omega⟩; let I2 := Finset.Icc ⟨c, by omega⟩ y
    have hsplit : Finset.Icc x y = I1 ∪ I2 := by
      ext t; simp only [I1, I2, Finset.mem_union, Finset.mem_Icc, Fin.le_def]; omega
    have hdisj : Disjoint I1 I2 := by
      rw [Finset.disjoint_left]; intro t h1 h2; rw [Finset.mem_Icc] at h1 h2
      have : t.val ≤ b := h1.2; have : c ≤ t.val := h2.1; omega
    have hI1_ge : b - i.val + 1 ≤ I1.card := by
      rw [show I1.card = b - x.val + 1 from
        card_Icc_fin (Fin.mk_le_mk.mpr (hxi.trans hi_le_b) : x ≤ ⟨b, by omega⟩)]; omega
    have hI2_le : I2.card ≤ d - c + 1 := by
      rw [show I2.card = y.val - c + 1 from
        card_Icc_fin (Fin.mk_le_mk.mpr (by omega : c ≤ y.val) : ⟨c, by omega⟩ ≤ y)]; omega
    have hcard_eq : (Finset.Icc x y).card = I1.card + I2.card := by
      rw [hsplit, Finset.card_union_of_disjoint hdisj]
    have hcard_pos : (0 : ℝ) < (Finset.Icc x y).card :=
      Nat.cast_pos.mpr (card_pos_of_mem_discreteIntervals hI.1)
    rw [localPolyProj_zero_eq_localMean ⟨i, hI.2.1⟩ θ hI.2.1, localMean_def]
    have hsub_eq : (∑ j ∈ Finset.Icc x y, θ j) / ((Finset.Icc x y).card : ℝ) - θ i =
        (∑ j ∈ Finset.Icc x y, (θ j - θ i)) / ((Finset.Icc x y).card : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, sub_div, mul_comm _ (θ i),
        mul_div_cancel_right₀ _ hcard_pos.ne']
    rw [hsub_eq, abs_div, abs_of_pos hcard_pos, div_le_iff₀ hcard_pos]
    have hsum1 : ∑ j ∈ I1, |θ j - θ i| ≤ (I1.card : ℝ) * intervalTotalVariation 1 Bp θ :=
      (Finset.sum_le_sum fun j hj ↦ by
        have hj' := Finset.mem_Icc.mp (by dsimp only [I1] at hj; exact hj)
        have hj_mem : j ∈ Bp := Finset.mem_Icc.mpr
          ⟨Fin.le_def.mpr (hxB'.trans (Fin.le_def.mp hj'.1)), hj'.2⟩
        exact abs_sub_le_intervalTotalVariation_one hBp_int θ hiBp_mem hj_mem).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul])
    have hsum2 : ∑ j ∈ I2, |θ j - θ i| ≤ (I2.card : ℝ) * intervalTotalVariation 1 B' θ :=
      (Finset.sum_le_sum fun j hj ↦ by
        have hj_mem : j ∈ Finset.Icc x y := hsplit ▸ Finset.mem_union_right I1 hj
        exact abs_sub_le_intervalTotalVariation_one hB'_int θ hiB' (hI.2.2 hj_mem)).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul])
    have hnum : |∑ j ∈ Finset.Icc x y, (θ j - θ i)| ≤
        (I1.card : ℝ) * intervalTotalVariation 1 Bp θ +
          (I2.card : ℝ) * intervalTotalVariation 1 B' θ := by
      rw [hsplit, Finset.sum_union hdisj]
      exact (abs_add_le _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans hsum1)
        ((Finset.abs_sum_le_sum_abs _ _).trans hsum2))
    have hfrac : (I2.card : ℝ) / ((I1.card + I2.card : ℕ) : ℝ) ≤
        ((d - c + 1 : ℕ) : ℝ) / ((b - i.val + 1 + (d - c + 1) : ℕ) : ℝ) := by
      have hm1 : ((b - i.val + 1 : ℕ) : ℝ) ≤ (I1.card : ℝ) := by exact_mod_cast hI1_ge
      have hm2 : (I2.card : ℝ) ≤ ((d - c + 1 : ℕ) : ℝ) := by exact_mod_cast hI2_le
      have hc1 : (0 : ℝ) < (I1.card + I2.card : ℕ) := by rw [← hcard_eq]; exact hcard_pos
      rw [div_le_div_iff₀ hc1 (by positivity)]
      push_cast at hm1 hm2 ⊢; nlinarith
    have hden : ((I1.card + I2.card : ℕ) : ℝ) ≠ 0 := by rw [← hcard_eq]; exact hcard_pos.ne'
    have hmul_eq : (I1.card : ℝ) * intervalTotalVariation 1 Bp θ +
          (I2.card : ℝ) * intervalTotalVariation 1 B' θ ≤
        (intervalTotalVariation 1 Bp θ + (I2.card : ℝ) / ((I1.card + I2.card : ℕ) : ℝ) *
          intervalTotalVariation 1 B' θ) * ((I1.card + I2.card : ℕ) : ℝ) := by
      have hdiv : ((I2.card : ℝ) / ((I1.card + I2.card : ℕ) : ℝ) *
          intervalTotalVariation 1 B' θ) * ((I1.card + I2.card : ℕ) : ℝ) =
          (I2.card : ℝ) * intervalTotalVariation 1 B' θ := by
        rw [mul_right_comm, div_mul_cancel₀ _ hden]
      rw [add_mul, hdiv]
      have : (I1.card : ℝ) ≤ ((I1.card + I2.card : ℕ) : ℝ) := by push_cast; linarith
      nlinarith [intervalTotalVariation_nonneg 1 Bp θ]
    refine (hnum.trans hmul_eq).trans ?_; rw [hcard_eq]
    exact mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hfrac (intervalTotalVariation_nonneg _ _ _)))
      (Nat.cast_nonneg _)

private theorem pairBiasSq_merged_le {n : ℕ} (hn : 0 < n) (θ : EuclideanSpace ℝ (Fin n))
    {a b c d : ℕ} (hab : a ≤ b) (hbc : b + 1 = c) (hcd : c ≤ d) (hdn : d < n) {τ : ℝ}
    (hτ : 0 < τ)
    (hle_p : ((b - a + 1 : ℕ) : ℝ) *
      intervalTotalVariation 1 (Finset.Icc ⟨a, by omega⟩ ⟨b, by omega⟩) θ ≤ τ)
    (hlt_q : ((d - c + 1 : ℕ) : ℝ) < τ / totalVariation 1 θ) :
    pairBiasSq θ a d ≤
      2 * τ * intervalTotalVariation 1 (Finset.Icc ⟨a, by omega⟩ ⟨b, by omega⟩) θ +
        3 * τ * totalVariation 1 θ := by
  let V := totalVariation 1 θ
  have hVpos : 0 < V := by
    by_contra hV0
    have : τ / V ≤ 0 := div_nonpos_of_nonneg_of_nonpos hτ.le (not_lt.mp hV0)
    have : (1 : ℝ) ≤ ((d - c + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d - c + 1)
    linarith
  have hqV : ((d - c + 1 : ℕ) : ℝ) * V < τ := (lt_div_iff₀ hVpos).mp hlt_q
  let Bp := Finset.Icc (⟨a, by omega⟩ : Fin n) ⟨b, by omega⟩
  let Bq := Finset.Icc (⟨c, by omega⟩ : Fin n) ⟨d, hdn⟩
  let B' := Finset.Icc (⟨a, by omega⟩ : Fin n) ⟨d, hdn⟩
  let g (i : Fin n) : ℝ := max |biasPos 0 i B' θ| |biasNeg 0 i B' θ|
  have hB'_int := Icc_mem_discreteIntervals
    (Fin.mk_le_mk.mpr (by omega : a ≤ d) : (⟨a, by omega⟩ : Fin n) ≤ ⟨d, hdn⟩)
  have hV_B' : intervalTotalVariation 1 B' θ ≤ V :=
    (intervalTotalVariation_mono_subset 1 (univ_mem_discreteIntervals hn)
      (Finset.subset_univ B') θ).trans_eq (intervalTotalVariation_univ hn 1 θ)
  have hdisj : Disjoint Bp Bq := by
    rw [Finset.disjoint_left]; intro x h1 h2; rw [Finset.mem_Icc] at h1 h2
    have : x.val ≤ b := h1.2; have : c ≤ x.val := h2.1; omega
  have hunion : B' = Bp ∪ Bq := by
    ext x; simp only [B', Bp, Bq, Finset.mem_union, Finset.mem_Icc, Fin.le_def]; omega
  let L := d - c + 1
  have hBq_sum : ∑ i ∈ Bq, g i ^ 2 ≤ τ * V := by
    have hterm : ∀ i ∈ Bq, g i ^ 2 ≤ V ^ 2 := fun i hi ↦
      (sq_le_sq₀ (le_max_of_le_left (abs_nonneg _)) (totalVariation_nonneg 1 θ)).mpr
        (abs_bias_le_of_uniform_bound (hunion ▸ Finset.mem_union_right _ hi) θ fun I hI ↦ by
          rw [mem_subintervalsContaining] at hI
          exact (abs_localPolyProj_zero_sub_le hI.1 θ hI.2.1).trans
            ((intervalTotalVariation_mono_subset 1 hB'_int hI.2.2 θ).trans hV_B'))
    calc ∑ i ∈ Bq, g i ^ 2 ≤ (Bq.card : ℝ) * V ^ 2 :=
          (Finset.sum_le_sum hterm).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      _ = (((d - c + 1 : ℕ) : ℝ) * V) * V := by
          rw [card_Icc_fin (Fin.mk_le_mk.mpr hcd : (⟨c, by omega⟩ : Fin n) ≤ ⟨d, hdn⟩)]
          dsimp; ring
      _ ≤ τ * V := mul_le_mul_of_nonneg_right hqV.le hVpos.le
  have hBp_sum : ∑ i ∈ Bp, g i ^ 2 ≤ 2 * τ * intervalTotalVariation 1 Bp θ + 2 * τ * V := by
    have hsq : ∀ i ∈ Bp, g i ^ 2 ≤ 2 * (intervalTotalVariation 1 Bp θ) ^ 2 +
        2 * (V * L) ^ 2 * ((1 : ℝ) / ((b - i.val + 1 + L : ℕ) : ℝ) ^ 2) := fun i hi ↦ by
      have hm := (bias_merged_left_pt θ hab hbc hcd hdn hi).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hV_B' (by positivity)))
      have htv0 := intervalTotalVariation_nonneg 1 Bp θ
      have h1 : g i ^ 2 ≤ (intervalTotalVariation 1 Bp θ +
          (L : ℝ) / ((b - i.val + 1 + L : ℕ) : ℝ) * V) ^ 2 :=
        (sq_le_sq₀ (le_max_of_le_left (abs_nonneg _)) (by positivity)).mpr hm
      have hid : (intervalTotalVariation 1 Bp θ +
            (L : ℝ) / ((b - i.val + 1 + L : ℕ) : ℝ) * V) ^ 2 +
          (intervalTotalVariation 1 Bp θ - (L : ℝ) / ((b - i.val + 1 + L : ℕ) : ℝ) * V) ^ 2 =
          2 * (intervalTotalVariation 1 Bp θ) ^ 2 +
            2 * (V * L) ^ 2 * ((1 : ℝ) / ((b - i.val + 1 + L : ℕ) : ℝ) ^ 2) := by ring
      nlinarith [sq_nonneg (intervalTotalVariation 1 Bp θ -
        (L : ℝ) / ((b - i.val + 1 + L : ℕ) : ℝ) * V), hid]
    have hbij : ∑ i ∈ Bp, (1 : ℝ) / ((b - i.val + 1 + L : ℕ) : ℝ) ^ 2 =
        ∑ k ∈ Finset.range (b - a + 1), (1 : ℝ) / ((k + 1 + L : ℕ) : ℝ) ^ 2 :=
      Finset.sum_bij (fun i _ ↦ b - i.val)
        (fun i hi ↦ Finset.mem_range.mpr (by
          rw [Finset.mem_Icc] at hi; have : a ≤ i.val := hi.1; omega))
        (fun i₁ hi₁ i₂ hi₂ _ ↦ by
          rw [Finset.mem_Icc] at hi₁ hi₂
          have : i₁.val ≤ b := hi₁.2; have : i₂.val ≤ b := hi₂.2; exact Fin.ext (by omega))
        (fun k hk ↦ ⟨⟨b - k, by rw [Finset.mem_range] at hk; omega⟩,
          Finset.mem_Icc.mpr ⟨Fin.mk_le_mk.mpr (by rw [Finset.mem_range] at hk; omega),
            Fin.mk_le_mk.mpr (by omega)⟩,
          by rw [Finset.mem_range] at hk; dsimp; omega⟩) fun _ _ ↦ rfl
    have htel : ∑ i ∈ Bp, (1 : ℝ) / ((b - i.val + 1 + L : ℕ) : ℝ) ^ 2 ≤ 1 / (L : ℝ) := by
      rw [hbij]; linarith [sum_inv_sq_shift_le L (by omega : 1 ≤ L) (b - a + 1),
        show (0 : ℝ) ≤ (1 : ℝ) / ((L + (b - a + 1) : ℕ) : ℝ) by positivity]
    have hterm1 : (Bp.card : ℝ) * (2 * (intervalTotalVariation 1 Bp θ) ^ 2) ≤
        2 * τ * intervalTotalVariation 1 Bp θ := by
      rw [card_Icc_fin (Fin.mk_le_mk.mpr hab : (⟨a, by omega⟩ : Fin n) ≤ ⟨b, by omega⟩)]; dsimp
      have := intervalTotalVariation_nonneg 1 Bp θ
      calc (((b - a + 1 : ℕ) : ℝ)) * (2 * (intervalTotalVariation 1 Bp θ) ^ 2)
          = 2 * (((b - a + 1 : ℕ) : ℝ) * intervalTotalVariation 1 Bp θ) *
              intervalTotalVariation 1 Bp θ := by ring
        _ ≤ 2 * τ * intervalTotalVariation 1 Bp θ := by gcongr
    have hterm2 : 2 * (V * L) ^ 2 * (1 / (L : ℝ)) ≤ 2 * τ * V := by
      have hL_ne : (L : ℝ) ≠ 0 := by positivity
      calc 2 * (V * L) ^ 2 * (1 / (L : ℝ)) = 2 * ((L : ℝ) * V) * V := by field_simp [hL_ne]
        _ ≤ 2 * τ * V :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqV.le (by norm_num)) hVpos.le
    calc ∑ i ∈ Bp, g i ^ 2
        ≤ (Bp.card : ℝ) * (2 * (intervalTotalVariation 1 Bp θ) ^ 2) +
            2 * (V * L) ^ 2 * ∑ i ∈ Bp, (1 : ℝ) / ((b - i.val + 1 + L : ℕ) : ℝ) ^ 2 := by
          rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum hsq
      _ ≤ 2 * τ * intervalTotalVariation 1 Bp θ + 2 * (V * L) ^ 2 * (1 / (L : ℝ)) := by gcongr
      _ ≤ 2 * τ * intervalTotalVariation 1 Bp θ + 2 * τ * V := by linarith
  have hsum_eq : ∑ i ∈ B', g i ^ 2 = ∑ i ∈ Bp, g i ^ 2 + ∑ i ∈ Bq, g i ^ 2 := by
    rw [hunion, Finset.sum_union hdisj]
  rw [pairBiasSq, dite_eq_left ⟨by omega, hdn⟩]
  change ∑ i ∈ B', g i ^ 2 ≤ _
  rw [hsum_eq]; dsimp only [Bp, Bq, V] at hBp_sum hBq_sum ⊢; linarith

private noncomputable def invCardSum : List (ℕ × ℕ) → ℝ
  | [] => 0
  | p :: rest => (1 : ℝ) / ((p.2 - p.1 + 1 : ℕ) : ℝ) + invCardSum rest

private theorem inv_card_le_two_div_tv {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) {τ : ℝ} (hτ : 0 < τ)
    {x y : ℕ} (hxy : x ≤ y) (hyn1 : y + 1 < n) (hnot : ¬ slowGreedyPred θ τ x (y + 1)) :
    (1 : ℝ) / ((y - x + 1 : ℕ) : ℝ) ≤
      (2 / τ) * intervalTotalVariation 1 (Finset.Icc ⟨x, by omega⟩ ⟨y + 1, hyn1⟩) θ := by
  dsimp [slowGreedyPred] at hnot; rw [dite_eq_left ⟨by omega, hyn1⟩] at hnot
  have hgt := lt_of_not_ge hnot
  have h1 : (1 : ℝ) / ((y - x + 1 : ℕ) : ℝ) ≤ 2 / ((y + 1 - x + 1 : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (by omega : 1 * (y + 1 - x + 1) ≤ 2 * (y - x + 1))
  have h2 : 2 / ((y + 1 - x + 1 : ℕ) : ℝ) ≤
      (2 / τ) * intervalTotalVariation 1 (Finset.Icc ⟨x, by omega⟩ ⟨y + 1, hyn1⟩) θ := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hτ]; nlinarith
  exact h1.trans h2

private theorem mergeLastPair_invCardSum_le {n : ℕ} (hn : 0 < n) (θ : EuclideanSpace ℝ (Fin n))
    {τ : ℝ} (hτ : 0 < τ) {a : ℕ} (ha : a < n) (L : List (ℕ × ℕ))
    (hch : IsContiguousChain a (n - 1) L) (hviol : NonLastViolates n (slowGreedyPred θ τ) L) :
    invCardSum (mergeLastPair τ (totalVariation 1 θ) L) ≤
      (2 / τ) * nonLastExtSum θ L +
        if L.length = 1 then (1 : ℝ) / ((n - a : ℕ) : ℝ) else totalVariation 1 θ / τ := by
  let V := totalVariation 1 θ
  match L with
  | [] => exact absurd hch (by simp [IsContiguousChain])
  | [p] =>
    rcases p with ⟨x, y⟩; obtain ⟨rfl, _, rfl⟩ := hch
    rw [mergeLastPair, invCardSum, invCardSum, nonLastExtSum, List.length_singleton,
      ite_eq_left rfl, mul_zero, zero_add, add_zero, show n - 1 - x + 1 = n - x by omega]
  | [p, q] =>
    rcases p with ⟨x, y⟩; rcases q with ⟨u, v⟩; have hyn1 := isContiguousChain_snd_lt hch
    obtain ⟨rfl, hxy, rfl, huv, rfl⟩ := hch; obtain ⟨_, hnot, _⟩ := hviol
    have hp_inv := inv_card_le_two_div_tv θ hτ hxy hyn1 hnot
    have hnext : nonLastExtSum θ [(x, y), (y + 1, n - 1)] =
        intervalTotalVariation 1 (Finset.Icc ⟨x, by omega⟩ ⟨y + 1, hyn1⟩) θ := by
      rw [nonLastExtSum, nonLastExtSum, dite_eq_left ⟨by omega, hyn1⟩, add_zero]
    rw [List.length_cons, List.length_singleton, ite_eq_right (by norm_num : ¬ (2 = 1)), hnext,
      mergeLastPair]
    split_ifs with hlt
    · rw [invCardSum, invCardSum, add_zero]
      have hle : (1 : ℝ) / ((n - 1 - x + 1 : ℕ) : ℝ) ≤ (1 : ℝ) / ((y - x + 1 : ℕ) : ℝ) :=
        one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast (by omega : y - x + 1 ≤ n - 1 - x + 1))
      linarith [show (0 : ℝ) ≤ V / τ from div_nonneg (totalVariation_nonneg 1 θ) hτ.le]
    · have hVpos : 0 < V := by
        have hleV := (intervalTotalVariation_mono_subset 1 (univ_mem_discreteIntervals hn)
          (Finset.subset_univ (Finset.Icc ⟨x, by omega⟩ ⟨y + 1, hyn1⟩)) θ).trans_eq
          (intervalTotalVariation_univ hn 1 θ)
        dsimp [slowGreedyPred] at hnot; rw [dite_eq_left ⟨by omega, hyn1⟩] at hnot
        have htv0 : 0 < intervalTotalVariation 1 (Finset.Icc ⟨x, by omega⟩ ⟨y + 1, hyn1⟩) θ := by
          by_contra h0; nlinarith [not_lt.mp h0, lt_of_not_ge hnot,
            show (0 : ℝ) ≤ ((y + 1 - x + 1 : ℕ) : ℝ) from by positivity]
        exact htv0.trans_le hleV
      have hq_inv : (1 : ℝ) / ((n - 1 - (y + 1) + 1 : ℕ) : ℝ) ≤ V / τ := by
        rw [div_le_div_iff₀ (by positivity) hτ]; linarith [(div_le_iff₀ hVpos).mp (not_lt.mp hlt)]
      rw [invCardSum, invCardSum, invCardSum, add_zero]; linarith
  | p :: q :: r :: rest =>
    rcases p with ⟨x, y⟩; have hyn1 := isContiguousChain_snd_lt hch
    obtain ⟨rfl, hxy, hrest⟩ := hch; obtain ⟨_, hnot, hv'⟩ := hviol
    have ih := mergeLastPair_invCardSum_le hn θ hτ hyn1 (q :: r :: rest) hrest hv'
    rw [ite_eq_right (by simp : (q :: r :: rest).length ≠ 1)] at ih
    rw [ite_eq_right (by simp : ((x, y) :: q :: r :: rest).length ≠ 1),
      mergeLastPair, invCardSum, nonLastExtSum, dite_eq_left ⟨by omega, hyn1⟩, mul_add]
    have hp_inv := inv_card_le_two_div_tv θ hτ hxy hyn1 hnot; linarith

private theorem tau_ico_split_le {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) {τ : ℝ} (hτ : 0 ≤ τ)
    {x y : ℕ} (hxy : x ≤ y + 1) (hyn : y + 1 ≤ n - 1) :
    τ * ∑ k ∈ Finset.Ico x y, |edgeDiff θ k| +
      2 * τ * ∑ k ∈ Finset.Ico (y + 1) (n - 1), |edgeDiff θ k| ≤
      2 * τ * ∑ k ∈ Finset.Ico x (n - 1), |edgeDiff θ k| := by
  have hconsec := Finset.sum_Ico_consecutive (f := fun k ↦ |edgeDiff θ k|) hxy hyn
  have hsub : ∑ k ∈ Finset.Ico x y, |edgeDiff θ k| ≤
      ∑ k ∈ Finset.Ico x (y + 1), |edgeDiff θ k| :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (by omega))
      fun _ _ _ ↦ abs_nonneg _
  have hnn : 0 ≤ τ * ∑ k ∈ Finset.Ico x (y + 1), |edgeDiff θ k| :=
    mul_nonneg hτ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  rw [← hconsec]; linarith [mul_le_mul_of_nonneg_left hsub hτ]

private theorem mergeLastPair_biasSq_le {n : ℕ} (hn : 0 < n) (θ : EuclideanSpace ℝ (Fin n))
    {τ : ℝ} (hτ : 0 < τ) {a : ℕ} (ha : a < n) (L : List (ℕ × ℕ))
    (hch : IsContiguousChain a (n - 1) L) (hle : ∀ p ∈ L, slowGreedyPred θ τ p.1 p.2) :
    ((mergeLastPair τ (totalVariation 1 θ) L).map fun p ↦ pairBiasSq θ p.1 p.2).sum ≤
      2 * τ * ∑ k ∈ Finset.Ico a (n - 1), |edgeDiff θ k| + 3 * τ * totalVariation 1 θ := by
  match L with
  | [] => exact absurd hch (by simp [IsContiguousChain])
  | [p] =>
    rcases p with ⟨x, y⟩; obtain ⟨rfl, hxy, rfl⟩ := hch
    have hp := hle (x, n - 1) (by simp)
    dsimp [slowGreedyPred] at hp; rw [dite_eq_left ⟨hxy, Nat.sub_lt hn Nat.one_pos⟩] at hp
    rw [mergeLastPair, List.map_singleton, List.sum_singleton]
    have h1 := pairBiasSq_unmerged_le θ hxy (Nat.sub_lt hn Nat.one_pos) hp
    rw [intervalTotalVariation_one_Icc (Fin.mk_le_mk.mpr hxy)] at h1; dsimp only at h1 ⊢
    have h0 : 0 ≤ 2 * τ * ∑ k ∈ Finset.Ico x (n - 1), |edgeDiff θ k| :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    nlinarith [totalVariation_nonneg 1 θ]
  | [p, q] =>
    rcases p with ⟨x, y⟩; rcases q with ⟨u, v⟩; have hyn1 := isContiguousChain_snd_lt hch
    obtain ⟨rfl, hxy, rfl, huv, rfl⟩ := hch
    have hp := hle (x, y) (by simp); have hq := hle (y + 1, n - 1) (by simp)
    dsimp [slowGreedyPred] at hp hq
    rw [dite_eq_left ⟨hxy, by omega⟩] at hp
    rw [dite_eq_left ⟨huv, Nat.sub_lt hn Nat.one_pos⟩] at hq
    rw [mergeLastPair]; split_ifs with hlt
    · rw [List.map_singleton, List.sum_singleton]
      have h1 := pairBiasSq_merged_le hn θ hxy rfl huv (Nat.sub_lt hn Nat.one_pos) hτ hp hlt
      rw [intervalTotalVariation_one_Icc (Fin.mk_le_mk.mpr hxy)] at h1; dsimp only at h1 ⊢
      have hsub : ∑ k ∈ Finset.Ico x y, |edgeDiff θ k| ≤
          ∑ k ∈ Finset.Ico x (n - 1), |edgeDiff θ k| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (by omega))
          fun (_ : ℕ) _ _ ↦ abs_nonneg _
      nlinarith [mul_le_mul_of_nonneg_left hsub hτ.le]
    · rw [List.map_cons, List.map_singleton, List.sum_cons, List.sum_singleton]
      have h1 := pairBiasSq_unmerged_le θ hxy (by omega) hp
      have h2 := pairBiasSq_unmerged_le θ huv (Nat.sub_lt hn Nat.one_pos) hq
      rw [intervalTotalVariation_one_Icc (Fin.mk_le_mk.mpr hxy)] at h1
      rw [intervalTotalVariation_one_Icc (Fin.mk_le_mk.mpr huv)] at h2
      dsimp only at h1 h2 ⊢
      have hsp := tau_ico_split_le θ hτ.le (by omega : x ≤ y + 1) (by omega : y + 1 ≤ n - 1)
      have h2' : τ * ∑ k ∈ Finset.Ico (y + 1) (n - 1), |edgeDiff θ k| ≤
          2 * τ * ∑ k ∈ Finset.Ico (y + 1) (n - 1), |edgeDiff θ k| := by
        have hnn : 0 ≤ τ * ∑ k ∈ Finset.Ico (y + 1) (n - 1), |edgeDiff θ k| :=
          mul_nonneg hτ.le (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        linarith
      nlinarith [totalVariation_nonneg 1 θ]
  | p :: q :: r :: rest =>
    rcases p with ⟨x, y⟩; have hyn1 := isContiguousChain_snd_lt hch
    obtain ⟨rfl, hxy, hrest⟩ := hch; have hp := hle (x, y) (by simp)
    dsimp [slowGreedyPred] at hp; rw [dite_eq_left ⟨hxy, by omega⟩] at hp
    have ih := mergeLastPair_biasSq_le hn θ hτ hyn1 (q :: r :: rest) hrest
      fun p' hp' ↦ hle p' (List.mem_cons_of_mem _ hp')
    rw [mergeLastPair, List.map_cons, List.sum_cons]
    have h1 := pairBiasSq_unmerged_le θ hxy (by omega) hp
    rw [intervalTotalVariation_one_Icc (Fin.mk_le_mk.mpr hxy)] at h1; dsimp only at h1 ⊢
    have hsp := tau_ico_split_le θ hτ.le (by omega : x ≤ y + 1) (by omega : y + 1 ≤ n - 1)
    linarith

private theorem greedyScanPairs_cs_aux {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) {τ : ℝ}
    (hτ : 0 < τ) : ∀ {a : ℕ} (L : List (ℕ × ℕ)),
    IsContiguousChain a (n - 1) L → NonLastViolates n (slowGreedyPred θ τ) L →
    ∃ ls ts : ℝ, ls ≤ 2 * ((n - a : ℕ) : ℝ) ∧ ts ≤ nonLastExtSum θ L ∧
      0 ≤ ls ∧ 0 ≤ ts ∧ ((L.length - 1 : ℕ) : ℝ) ^ 2 * τ ≤ ls * ts := by
  intro a L hch hv; induction L generalizing a with
  | nil => exact absurd hch (by simp [IsContiguousChain])
  | cons p rest ih =>
    rcases rest with _ | ⟨q, rest'⟩
    · refine ⟨0, 0, by positivity, by rw [nonLastExtSum], le_rfl, le_rfl, by simp⟩
    · rcases p with ⟨x, y⟩; obtain ⟨rfl, _, hrest⟩ := hch; obtain ⟨hyn1, hnot, hv_r⟩ := hv
      obtain ⟨ls, ts, hls, hts, hls0, hts0, hcs⟩ := ih hrest hv_r
      dsimp [slowGreedyPred] at hnot; rw [dite_eq_left ⟨by omega, hyn1⟩] at hnot
      have hgt := (lt_of_not_ge hnot).le
      let l₁ : ℝ := ((y + 1 - x + 1 : ℕ) : ℝ)
      let t₁ : ℝ := intervalTotalVariation 1 (Finset.Icc ⟨x, by omega⟩ ⟨y + 1, hyn1⟩) θ
      have ht1_0 : 0 ≤ t₁ := intervalTotalVariation_nonneg _ _ _
      have hl1_le : l₁ ≤ 2 * ((y + 1 - x : ℕ) : ℝ) := by
        dsimp [l₁]; exact_mod_cast (by omega : y + 1 - x + 1 ≤ 2 * (y + 1 - x))
      have hna : ((n - x : ℕ) : ℝ) = ((y + 1 - x : ℕ) : ℝ) + ((n - (y + 1) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : n - x = (y + 1 - x) + (n - (y + 1)))
      refine ⟨l₁ + ls, t₁ + ts, by linarith,
        by rw [nonLastExtSum, dite_eq_left ⟨by omega, hyn1⟩]; linarith,
        by positivity, add_nonneg ht1_0 hts0, ?_⟩
      have hlen1 : (((q :: rest').length + 1 - 1 : ℕ) : ℝ) =
          (((q :: rest').length - 1 : ℕ) : ℝ) + 1 := by
        simp only [List.length_cons, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      rw [List.length_cons, hlen1]
      have hprod : τ * ((((q :: rest').length - 1 : ℕ) : ℝ) ^ 2 * τ) ≤ (l₁ * t₁) * (ls * ts) :=
        mul_le_mul hgt hcs (by positivity) (by positivity)
      have hsq : (2 * (((q :: rest').length - 1 : ℕ) : ℝ) * τ) ^ 2 ≤ (l₁ * ts + ls * t₁) ^ 2 := by
        linarith [sq_nonneg (l₁ * ts - ls * t₁)]
      have hcs_cross : 2 * (((q :: rest').length - 1 : ℕ) : ℝ) * τ ≤ l₁ * ts + ls * t₁ :=
        le_of_sq_le_sq hsq (add_nonneg (mul_nonneg (by positivity) hts0) (mul_nonneg hls0 ht1_0))
      nlinarith

private theorem greedyScanPairs_length_le_sqrt {n : ℕ} (hn : 0 < n)
    (θ : EuclideanSpace ℝ (Fin n)) {τ : ℝ} (hτ : 0 < τ)
    (L : List (ℕ × ℕ)) (hch : IsContiguousChain 0 (n - 1) L)
    (hviol : NonLastViolates n (slowGreedyPred θ τ) L) :
    (L.length : ℝ) ≤ 2 * Real.sqrt ((n : ℝ) * totalVariation 1 θ / τ) + 1 := by
  let V := totalVariation 1 θ
  obtain ⟨ls, ts, hls, hts, _, _, hcs⟩ := greedyScanPairs_cs_aux θ hτ L hch hviol
  have hprod : ((L.length - 1 : ℕ) : ℝ) ^ 2 ≤ 2 * (n : ℝ) * nonLastExtSum θ L / τ := by
    rw [le_div_iff₀ hτ]
    exact hcs.trans (mul_le_mul (hls.trans (by simp)) hts (by positivity) (by positivity))
  have h1 : ((L.length - 1 : ℕ) : ℝ) ≤ Real.sqrt (2 * (n : ℝ) * nonLastExtSum θ L / τ) :=
    (le_abs_self _).trans (Real.abs_le_sqrt hprod)
  have hL_pos := isContiguousChain_length_pos hch
  have hL_cast : (L.length : ℝ) = ((L.length - 1 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (Nat.sub_add_cancel hL_pos).symm
  have htv : nonLastExtSum θ L ≤ V :=
    (nonLastExtSum_le θ hn L hch).trans_eq (sum_Ico_edgeDiff_eq_tv hn θ)
  have hsqrt : Real.sqrt (2 * (n : ℝ) * nonLastExtSum θ L / τ) ≤
      2 * Real.sqrt ((n : ℝ) * V / τ) := by
    have h2le : Real.sqrt (2 * (n : ℝ) * nonLastExtSum θ L / τ) ≤
        Real.sqrt (4 * ((n : ℝ) * V / τ)) := by
      apply Real.sqrt_le_sqrt
      have hdiv : 2 * (n : ℝ) * nonLastExtSum θ L / τ ≤ 2 * (n : ℝ) * V / τ := by gcongr
      have h4 : 2 * (n : ℝ) * V / τ ≤ 4 * ((n : ℝ) * V / τ) := by
        rw [mul_div_assoc']; exact div_le_div_of_nonneg_right
          (by nlinarith [mul_nonneg (Nat.cast_nonneg n) (totalVariation_nonneg 1 θ)]) hτ.le
      exact hdiv.trans h4
    have hs4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rwa [Real.sqrt_mul (by norm_num), hs4] at h2le
  linarith

private theorem slow_rate_of_chain {n : ℕ} (hn : 0 < n) (θ : EuclideanSpace ℝ (Fin n))
    {τ : ℝ} (hτ : 0 < τ) (L : List (ℕ × ℕ)) (hch : IsContiguousChain 0 (n - 1) L)
    (hle : ∀ p ∈ L, slowGreedyPred θ τ p.1 p.2)
    (hv : NonLastViolates n (slowGreedyPred θ τ) L) :
    let L' := mergeLastPair τ (totalVariation 1 θ) L
    let P := pairsToFinset n L'
    IsIntervalPartition n P ∧
      (P.card : ℝ) ≤ 2 * Real.sqrt ((n : ℝ) * totalVariation 1 θ / τ) + 1 ∧
      ∑ i : Fin n,
        (max |biasPos 0 i (pieceOf P i) θ| |biasNeg 0 i (pieceOf P i) θ|) ^ 2 ≤
          5 * τ * totalVariation 1 θ ∧
      ∑ i : Fin n, (1 : ℝ) / ((pieceOf P i).card : ℝ) ^ 2 ≤
        3 * totalVariation 1 θ / τ + 1 / (n : ℝ) := by
  let L' := mergeLastPair τ (totalVariation 1 θ) L
  let P := pairsToFinset n L'
  have hpart : IsIntervalPartition n P :=
    isIntervalPartition_pairsToFinset hn L' (isContiguousChain_mergeLastPair _ _ _ hch)
  refine ⟨hpart, ?_, ?_, ?_⟩
  · calc (P.card : ℝ) ≤ (L'.length : ℝ) := by exact_mod_cast pairsToFinset_card_le L'
      _ ≤ (L.length : ℝ) := by exact_mod_cast mergeLastPair_length_le _ _ _
      _ ≤ 2 * Real.sqrt ((n : ℝ) * totalVariation 1 θ / τ) + 1 :=
          greedyScanPairs_length_le_sqrt hn θ hτ L hch hv
  · rw [sum_partition_eq hpart]
    have hsum_eq : ∑ J ∈ P, ∑ i ∈ J,
        (max |biasPos 0 i (pieceOf P i) θ| |biasNeg 0 i (pieceOf P i) θ|) ^ 2 =
        ∑ J ∈ P, ∑ i ∈ J, (max |biasPos 0 i J θ| |biasNeg 0 i J θ|) ^ 2 :=
      Finset.sum_congr rfl fun J hJ ↦ Finset.sum_congr rfl fun i hi ↦ by
        rw [pieceOf_eq_of_mem hpart hJ hi]
    rw [hsum_eq]
    have hle_sum := pairsToFinset_sum_le L'
      (fun J ↦ ∑ i ∈ J, (max |biasPos 0 i J θ| |biasNeg 0 i J θ|) ^ 2)
      (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hmap : (L'.map fun p ↦ ∑ i ∈ pairIcc n p,
        (max |biasPos 0 i (pairIcc n p) θ| |biasNeg 0 i (pairIcc n p) θ|) ^ 2).sum =
        (L'.map fun p ↦ pairBiasSq θ p.1 p.2).sum := by
      congr 1; refine List.map_congr_left fun p _ ↦ ?_
      by_cases hp : p.1 ≤ p.2 ∧ p.2 < n
      · rw [pairIcc, dite_eq_left hp, pairBiasSq, dite_eq_left hp]
      · rw [pairIcc, dite_eq_right hp, pairBiasSq, dite_eq_right hp, Finset.sum_empty]
    have hbias := mergeLastPair_biasSq_le hn θ hτ hn L hch hle
    rw [sum_Ico_edgeDiff_eq_tv hn θ] at hbias; linarith
  · rw [sum_pieceOf_inv_card_sq hpart]
    have hle_sum := pairsToFinset_sum_le (n := n) L' (fun J ↦ (1 : ℝ) / (J.card : ℝ))
      (fun _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg _))
    have hmap : (L'.map fun p ↦ (1 : ℝ) / ((pairIcc n p).card : ℝ)).sum ≤ invCardSum L' := by
      clear hle_sum; induction L' with
      | nil => simp [invCardSum]
      | cons p rest ih =>
        rw [List.map_cons, List.sum_cons, invCardSum]; refine add_le_add ?_ ih
        by_cases hp : p.1 ≤ p.2 ∧ p.2 < n
        · rw [pairIcc, dite_eq_left hp, card_Icc_fin (Fin.mk_le_mk.mpr hp.1)]
        · rw [pairIcc, dite_eq_right hp, Finset.card_empty, Nat.cast_zero, div_zero]; positivity
    have hinv : invCardSum L' ≤ (2 / τ) * nonLastExtSum θ L +
        if L.length = 1 then (1 : ℝ) / ((n - 0 : ℕ) : ℝ) else totalVariation 1 θ / τ :=
      mergeLastPair_invCardSum_le hn θ hτ hn L hch hv
    have hext : nonLastExtSum θ L ≤ totalVariation 1 θ :=
      (nonLastExtSum_le θ hn L hch).trans_eq (sum_Ico_edgeDiff_eq_tv hn θ)
    have hite : (if L.length = 1 then (1 : ℝ) / ((n - 0 : ℕ) : ℝ) else totalVariation 1 θ / τ) ≤
        totalVariation 1 θ / τ + 1 / (n : ℝ) := by
      split_ifs
      · simp only [Nat.sub_zero]
        linarith [show (0 : ℝ) ≤ totalVariation 1 θ / τ from
          div_nonneg (totalVariation_nonneg 1 θ) hτ.le]
      · linarith [show (0 : ℝ) ≤ 1 / (n : ℝ) from by positivity]
    have h2le : (2 / τ) * nonLastExtSum θ L ≤ 2 * totalVariation 1 θ / τ := by
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (by linarith) hτ.le
    have h3 : 2 * totalVariation 1 θ / τ + totalVariation 1 θ / τ =
        3 * totalVariation 1 θ / τ := by ring
    change ∑ J ∈ pairsToFinset n L', (1 : ℝ) / (J.card : ℝ) ≤ _
    linarith

/-- Slow-rate partition existence for `r = 1` (Fused Lasso / TVD): for all `n ≥ 1`, `θ`, and
`τ > 0`, `greedyVariationPartition θ τ` satisfies the three simultaneous bounds for `thm:slow`.
-/
theorem exists_slow_rate_partition_one {n : ℕ} (hn : 0 < n)
    (θ : EuclideanSpace ℝ (Fin n)) {τ : ℝ} (hτ : 0 < τ) :
    ∃ P : Finset (Finset (Fin n)),
      IsIntervalPartition n P ∧
        (P.card : ℝ) ≤ 2 * Real.sqrt ((n : ℝ) * totalVariation 1 θ / τ) + 1 ∧
        ∑ i : Fin n,
          (max |biasPos 0 i (pieceOf P i) θ| |biasNeg 0 i (pieceOf P i) θ|) ^ 2 ≤
            5 * τ * totalVariation 1 θ ∧
        ∑ i : Fin n, (1 : ℝ) / ((pieceOf P i).card : ℝ) ^ 2 ≤
          3 * totalVariation 1 θ / τ + 1 / (n : ℝ) := by
  have hPrefl : ∀ a < n, slowGreedyPred θ τ a a := fun a ha ↦ by
    dsimp [slowGreedyPred]; rw [dite_eq_left ⟨le_rfl, ha⟩, intervalTotalVariation_one_Icc le_rfl]
    simp only [Finset.Ico_self, Finset.sum_empty, mul_zero]; exact hτ.le
  have hspec := greedyScanPairs_spec n (slowGreedyPred θ τ) hPrefl 0 hn
  refine ⟨greedyVariationPartition θ τ, ?_⟩
  rw [greedyVariationPartition, ite_eq_left hn]
  exact slow_rate_of_chain hn θ hτ _ hspec.1 hspec.2.1 hspec.2.2

/-- Slow-rate partition existence for `r = 1` when `τ ≤ n * totalVariation 1 θ`. -/
theorem exists_slow_rate_partition_one_of_le {n : ℕ} (hn : 0 < n)
    (θ : EuclideanSpace ℝ (Fin n)) {τ : ℝ} (hτ : 0 < τ)
    (hτn : τ ≤ (n : ℝ) * totalVariation 1 θ) :
    ∃ P : Finset (Finset (Fin n)),
      IsIntervalPartition n P ∧
        (P.card : ℝ) ≤ 2 * Real.sqrt ((n : ℝ) * totalVariation 1 θ / τ) + 1 ∧
        ∑ i : Fin n,
          (max |biasPos 0 i (pieceOf P i) θ| |biasNeg 0 i (pieceOf P i) θ|) ^ 2 ≤
            5 * τ * totalVariation 1 θ ∧
        ∑ i : Fin n, (1 : ℝ) / ((pieceOf P i).card : ℝ) ^ 2 ≤
          4 * totalVariation 1 θ / τ := by
  obtain ⟨P, hP, hcard, hbias, hinv⟩ := exists_slow_rate_partition_one hn θ hτ
  have h1n : (1 : ℝ) / (n : ℝ) ≤ totalVariation 1 θ / τ := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hn) hτ]; linarith
  have h4eq : 3 * totalVariation 1 θ / τ + totalVariation 1 θ / τ =
      4 * totalVariation 1 θ / τ := by ring
  exact ⟨P, hP, hcard, hbias, by linarith⟩

/-- Proposition `prop:piecewise` across all `r ≥ 1` and `0 < δ ≤ 1` (using `rdpPartition` for
`r ≥ 2` and greedy bounded-variation partitioning for `r = 1`). -/
theorem prop_piecewise {r : ℕ} (hr : 1 ≤ r) :
    ∃ C > 0, ∀ {n : ℕ} (_hn : 0 < n) (θ : EuclideanSpace ℝ (Fin n)) {δ : ℝ}
      (_hδ0 : 0 < δ) (_hδ1 : δ ≤ 1),
      ∃ P : Finset (Finset (Fin n)),
        IsIntervalPartition n P ∧
          (∀ I ∈ P, intervalTotalVariation r I θ ≤ totalVariation r θ * δ) ∧
          (∀ i : Fin n,
            max |biasPos (r - 1) i (pieceOf P i) θ|
              |biasNeg (r - 1) i (pieceOf P i) θ| ≤
              C * totalVariation r θ * δ) ∧
          (P.card : ℝ) ≤ C * δ ^ (-(1 / (r : ℝ))) ∧
          ∀ ℓ : ℕ,
            ((P.filter fun I ↦
                (1 / 2 : ℝ) * (n : ℝ) / (2 : ℝ) ^ ℓ ≤ (I.card : ℝ) ∧
                  (I.card : ℝ) ≤ 2 * (n : ℝ) / (2 : ℝ) ^ ℓ).card : ℝ) ≤
              C * min ((2 : ℝ) ^ (-((ℓ : ℝ) * ((r : ℝ) - 1))) / δ) ((2 : ℝ) ^ ℓ) := by
  by_cases hr2 : 2 ≤ r
  · obtain ⟨Cb, _, hbias⟩ := bias_le_of_mem_rdpPartition hr
    obtain ⟨Cc, _, hcard⟩ := rdpPartition_card_le hr2
    obtain ⟨Cd, _, hshell⟩ := rdpPartition_shell_card_le hr
    refine ⟨max Cb (max Cc Cd), by positivity, fun {n} hn θ {δ} hδ0 hδ1 ↦
      ⟨rdpPartition r θ δ, isIntervalPartition_rdpPartition hn r θ δ,
        fun I hI ↦ intervalTotalVariation_le_of_mem_rdpPartition hn hr θ hδ0.le hI,
        fun i ↦ (hbias hn θ hδ0.le i).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (totalVariation_nonneg r θ)) hδ0.le),
        (hcard hn θ hδ0 hδ1).trans (mul_le_mul_of_nonneg_right
          ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)),
        fun ℓ ↦ (hshell hn θ hδ0 hδ1 ℓ).trans (mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_max_right _ _)) (by positivity))⟩⟩
  · have hr1 : r = 1 := by omega
    subst hr1; refine ⟨2, by norm_num, fun {n} hn θ {δ} hδ0 hδ1 ↦ ?_⟩
    obtain ⟨hpart, htv, hcard⟩ := greedyTVPartition_spec hn θ hδ0 hδ1
    refine ⟨_, hpart, htv, fun i ↦ ?_, hcard, fun ℓ ↦ ?_⟩
    · have hbias1 := abs_bias_le_of_uniform_bound (mem_pieceOf hpart i) θ fun I hI ↦ by
        rw [mem_subintervalsContaining] at hI
        exact (abs_localPolyProj_zero_sub_le hI.1 θ hI.2.1).trans
          ((intervalTotalVariation_mono_subset 1
            (pieceOf_mem_discreteIntervals hpart i) hI.2.2 θ).trans
            (htv _ (pieceOf_mem hpart i)))
      have hnn : 0 ≤ totalVariation 1 θ * δ := mul_nonneg (totalVariation_nonneg 1 θ) hδ0.le
      simpa only [Nat.sub_self] using hbias1.trans (by linarith)
    · let P := pairsToFinset n (greedyScanPairs n
          (tvGreedyPred θ (totalVariation 1 θ * δ)) 0)
      let shell := P.filter fun I ↦
        (1 / 2 : ℝ) * (n : ℝ) / (2 : ℝ) ^ ℓ ≤ (I.card : ℝ) ∧
          (I.card : ℝ) ≤ 2 * (n : ℝ) / (2 : ℝ) ^ ℓ
      have h1 : (shell.card : ℝ) ≤
          2 * ((2 : ℝ) ^ (-((ℓ : ℝ) * ((1 : ℕ) - 1 : ℝ))) / δ) := by
        have hc : (shell.card : ℝ) ≤ (P.card : ℝ) := by
          exact_mod_cast Finset.card_filter_le _ _
        rw [show ((1 : ℕ) : ℝ) - 1 = 0 by norm_num, mul_zero, neg_zero, Real.rpow_zero, one_div]
        rw [Nat.cast_one, div_one, Real.rpow_neg_one] at hcard
        exact hc.trans (hcard.trans_eq (by ring))
      rw [mul_min_of_nonneg _ _ (by norm_num)]
      exact le_min h1 (shell_card_le_two_pow_of_partition hn hpart ℓ)

end GreedyVariationPartition

end Papers.arxiv_2410_03041
