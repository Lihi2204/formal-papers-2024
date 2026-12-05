module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Paul Allouche, Yining Hu, Claude
   Morin, "Ellipsephic harmonic series revisited", arXiv:2403.05678,
   https://arxiv.org/abs/2403.05678. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2403_05678.BlockCount

import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Kempner-Like Block-Counting Harmonic Series and Comparison Principle

This file proves the convergence of the ellipsephic (Kempner-like) block-counting harmonic series
$\sum_{n \ge 1,\, a_{w,B}(n) = k} \frac{1}{n}$ for every base $B \ge 2$, every nonempty word $w$
over $\{0, \dots, B - 1\}$, and every $k \ge 0$, following the base-$B^{|w|}$ counting argument
in Section 2 of Allouche, Hu, and Morin (`arXiv:2403.05678`), together with affine-shifted
fiber summability and the Section 2 $\mathcal{O}(1/n^2)$ comparison principle.

## Main declarations

- `Papers.arxiv_2403_05678.blockHarmonicSum`: guarded fiber sum
  $\sum_{n \ge 1,\, a_{w,B}(n) = k} \frac{1}{n}$.
- `Papers.arxiv_2403_05678.summable_inv_of_blockCount_le`,
  `Papers.arxiv_2403_05678.summable_inv_of_blockCount_eq`,
  `Papers.arxiv_2403_05678.summable_subtype_inv_of_blockCount_eq`: Kempner-like convergence
  for every base $B \ge 2$, valid word $w$, and multiplicity $k \ge 0$.
- `Papers.arxiv_2403_05678.summable_inv_affine_of_blockCount_eq`: affine-shifted reciprocal
  summability over fibers $a_{w,B}(a n + b) = k$.
- `Papers.arxiv_2403_05678.tendsto_tsum_of_isBigO_inv_sq_of_blockCount_eq`: fiberwise
  vanishing of $\mathcal{O}(1/n^2)$ error series as $k \to \infty$.
- `Papers.arxiv_2403_05678.tendsto_blockHarmonicSum_of_tendsto_fiberSum`: Section 2 comparison
  principle reducing $\lim_{k \to \infty} \sum_{n \ge 1,\, a_{w,B}(n) = k} \frac{1}{n}$ to
  $B^{|w|} A_w$ whenever $f(n) - \frac{1}{B^{|w|} n} = \mathcal{O}(1/n^2)$.

## Source correspondence

- Section 2 convergence and comparison principle (`main.tex`,
  lines 153–164): `summable_inv_of_blockCount_eq`, `tendsto_tsum_of_isBigO_inv_sq_of_blockCount_eq`,
  `tendsto_blockHarmonicSum_of_tendsto_fiberSum`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_05678

section KempnerSummability

open Finset Filter
open scoped Topology

/-- The guarded ellipsephic harmonic sum $\sum_{n \ge 1,\, a_{w,B}(n) = k} \frac{1}{n}$. -/
noncomputable def blockHarmonicSum (B : ℕ) (w : List ℕ) (k : ℕ) : ℝ :=
  ∑' n : ℕ, if 1 ≤ n ∧ blockCount B w n = k then (n : ℝ)⁻¹ else 0

lemma blockHarmonicSum_def (B : ℕ) (w : List ℕ) (k : ℕ) :
    blockHarmonicSum B w k =
      ∑' n : ℕ, if 1 ≤ n ∧ blockCount B w n = k then (n : ℝ)⁻¹ else 0 := by rfl

lemma blockHarmonicSum_nonneg (B : ℕ) (w : List ℕ) (k : ℕ) :
    0 ≤ blockHarmonicSum B w k :=
  tsum_nonneg fun _ ↦ by split_ifs <;> positivity

private lemma digitCount_mul_add_pos {M v q r : ℕ} (hM : 2 ≤ M) (hq : 1 ≤ q) (hr : r < M) :
    digitCount M v (M * q + r) = digitCount M v q + if r = v then 1 else 0 := by
  rw [digitCount_def, digitCount_def, add_comm,
    Nat.digits_add M hM r q hr (Or.inr (by omega : q ≠ 0)), List.count_cons]
  by_cases h : r = v <;> simp [h]

private lemma card_Ico_digitCount_le {M : ℕ} (hM : 2 ≤ M) {v : ℕ} (hv : v < M) (j r : ℕ) :
    ({n ∈ Ico (M ^ j) (M ^ (j + 1)) | digitCount M v n ≤ r}).card ≤
      (j + r).choose r * (M - 1) ^ (j + 1) := by
  have hM0 : 0 < M := by omega
  have hM1 : 1 ≤ M - 1 := by omega
  induction j generalizing r with
  | zero =>
    simp only [pow_zero, pow_one, zero_add, Nat.choose_self, one_mul]
    calc ({n ∈ Ico 1 M | digitCount M v n ≤ r}).card
      _ ≤ (Ico 1 M).card := card_le_card (filter_subset _ _)
      _ = M - 1 := Nat.card_Ico 1 M
  | succ j ih =>
    let S := {n ∈ Ico (M ^ (j + 1)) (M ^ (j + 2)) | digitCount M v n ≤ r}
    let S_ne := {n ∈ S | n % M ≠ v}
    let S_eq := {n ∈ S | n % M = v}
    have hsplit : S.card = S_ne.card + S_eq.card := by
      rw [← card_union_of_disjoint]
      · congr 1; ext n; simp only [S_ne, S_eq, mem_union, mem_filter]; tauto
      · rw [disjoint_left]; intro n h1 h2
        exact (mem_filter.mp h1).2 (mem_filter.mp h2).2
    have hdiv_mem : ∀ n ∈ Ico (M ^ (j + 1)) (M ^ (j + 2)),
        n / M ∈ Ico (M ^ j) (M ^ (j + 1)) := by
      intro n hn
      simp only [mem_Ico] at hn ⊢
      refine ⟨?_, ?_⟩
      · rw [Nat.le_div_iff_mul_le hM0, mul_comm, ← pow_succ']; exact hn.1
      · rw [Nat.div_lt_iff_lt_mul hM0, mul_comm, ← pow_succ']; exact hn.2
    have hcnt_div : ∀ n ∈ Ico (M ^ (j + 1)) (M ^ (j + 2)),
        digitCount M v n = digitCount M v (n / M) + if n % M = v then 1 else 0 := by
      intro n hn
      have hq1 : 1 ≤ n / M :=
        (Nat.pow_pos hM0).trans_le (mem_Ico.mp (hdiv_mem n hn)).1
      have hstep := digitCount_mul_add_pos (v := v) hM hq1 (Nat.mod_lt n hM0)
      rwa [Nat.div_add_mod] at hstep
    have hne_card : S_ne.card ≤ (j + r).choose r * (M - 1) ^ (j + 1) * (M - 1) := by
      let f : ℕ → ℕ × ℕ := fun n ↦ (n / M, n % M)
      have hinj : Set.InjOn f (S_ne : Set ℕ) := fun x _ y _ hxy ↦ by
        have h1 : x / M = y / M := congrArg Prod.fst hxy
        have h2 : x % M = y % M := congrArg Prod.snd hxy
        rw [← Nat.div_add_mod x M, ← Nat.div_add_mod y M, h1, h2]
      let T := ({q ∈ Ico (M ^ j) (M ^ (j + 1)) | digitCount M v q ≤ r}) ×ˢ
        ((range M).erase v)
      have hsub : image f S_ne ⊆ T := by
        intro p hp
        rcases mem_image.mp hp with ⟨n, hn, rfl⟩
        simp only [S_ne, S, mem_filter] at hn
        have hq := hdiv_mem n hn.1.1
        have hcnt := hcnt_div n hn.1.1
        simp only [T, f, mem_product, mem_filter, mem_erase, mem_range]
        refine ⟨⟨hq, ?_⟩, hn.2, Nat.mod_lt n hM0⟩
        have : digitCount M v (n / M) ≤ digitCount M v n := by omega
        exact this.trans hn.1.2
      have herase : ((range M).erase v).card = M - 1 := by
        rw [card_erase_of_mem (mem_range.mpr hv), card_range]
      have hprod : T.card ≤ (j + r).choose r * (M - 1) ^ (j + 1) * (M - 1) := by
        rw [card_product, herase]
        exact Nat.mul_le_mul_right _ (ih r)
      exact (card_image_of_injOn hinj).symm.trans_le ((card_le_card hsub).trans hprod)
    cases r with
    | zero =>
      have heq0 : S_eq.card = 0 := by
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro n hn
        simp only [S_eq, S, mem_filter] at hn
        have hcnt := hcnt_div n hn.1.1
        rw [hn.2] at hcnt
        simp only [↓reduceIte] at hcnt
        omega
      rw [hsplit, heq0, add_zero, add_zero, Nat.choose_zero_right, one_mul, pow_succ]
      simpa using hne_card
    | succ r =>
      have heq_card : S_eq.card ≤ (j + r).choose r * (M - 1) ^ (j + 1) := by
        have hinj : Set.InjOn (· / M) (S_eq : Set ℕ) := fun x hx y hy hxy ↦ by
          dsimp at hxy
          have hx' := (mem_filter.mp hx).2
          have hy' := (mem_filter.mp hy).2
          rw [← Nat.div_add_mod x M, ← Nat.div_add_mod y M, hxy, hx', hy']
        have hsub : image (· / M) S_eq ⊆
            {q ∈ Ico (M ^ j) (M ^ (j + 1)) | digitCount M v q ≤ r} := by
          intro q hq
          rcases mem_image.mp hq with ⟨n, hn, rfl⟩
          simp only [S_eq, S, mem_filter] at hn
          have hcnt := hcnt_div n hn.1.1
          rw [hn.2] at hcnt
          simp only [↓reduceIte] at hcnt
          exact mem_filter.mpr ⟨hdiv_mem n hn.1.1, by omega⟩
        exact (card_image_of_injOn hinj).symm.trans_le ((card_le_card hsub).trans (ih r))
      have hchoose : (j + (r + 1)).choose (r + 1) + (j + r).choose r ≤
          (j + 1 + (r + 1)).choose (r + 1) := by
        have hle : (j + r).choose r ≤ (j + r + 1).choose r :=
          Nat.choose_le_choose r (by omega)
        have hsucc : (j + 1 + (r + 1)).choose (r + 1) =
            (j + r + 1).choose r + (j + r + 1).choose (r + 1) := by
          rw [show j + 1 + (r + 1) = (j + r + 1) + 1 by omega, Nat.choose_succ_succ]
        rw [hsucc, show j + (r + 1) = j + r + 1 by omega]
        omega
      calc S.card
        _ = S_ne.card + S_eq.card := hsplit
        _ ≤ (j + (r + 1)).choose (r + 1) * (M - 1) ^ (j + 1) * (M - 1) +
            (j + r).choose r * (M - 1) ^ (j + 1) := Nat.add_le_add hne_card heq_card
        _ ≤ (j + (r + 1)).choose (r + 1) * (M - 1) ^ (j + 2) +
            (j + r).choose r * (M - 1) ^ (j + 2) := by
          rw [pow_succ (M - 1) (j + 1), ← mul_assoc ((j + (r + 1)).choose (r + 1))]
          refine Nat.add_le_add_left ?_ _
          rw [← mul_assoc]
          exact Nat.le_mul_of_pos_right _ hM1
        _ = ((j + (r + 1)).choose (r + 1) + (j + r).choose r) * (M - 1) ^ (j + 2) := by ring
        _ ≤ (j + 1 + (r + 1)).choose (r + 1) * (M - 1) ^ (j + 2) :=
          Nat.mul_le_mul_right _ hchoose

/-- Stronger Kempner-like convergence: for $B \ge 2$, any nonempty word $w$ over
$\{0, \dots, B - 1\}$, and any $k \in \mathbb{N}$,
$\sum_{n \ge 1,\, a_{w,B}(n) \le k} \frac{1}{n}$ converges. -/
theorem summable_inv_of_blockCount_le {B : ℕ} (hB : 2 ≤ B) {w : List ℕ}
    (hw : IsBaseWord B w) (k : ℕ) :
    Summable (fun n : ℕ ↦ if 1 ≤ n ∧ blockCount B w n ≤ k then (n : ℝ)⁻¹ else 0) := by
  set M := B ^ w.length
  set v := wordVal B w
  have hw1 : 1 ≤ w.length := hw.length_pos
  have hM2 : 2 ≤ M := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ B ^ 1 := Nat.pow_le_pow_left hB 1
      _ ≤ B ^ w.length := Nat.pow_le_pow_right (by omega) hw1
  have hv_lt : v < M := wordVal_lt_pow hw.forall_lt_base
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  let q : ℝ := ((M - 1 : ℕ) : ℝ) / (M : ℝ)
  have hq_nonneg : 0 ≤ q := by dsimp [q]; positivity
  have hq_lt_one : q < 1 := by
    dsimp [q]
    rw [div_lt_one hM_pos]
    exact_mod_cast (show M - 1 < M by omega)
  have hq_norm : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hq_nonneg]
  have hgeom : Summable (fun j : ℕ ↦
      ((M - 1 : ℕ) : ℝ) * (((j + k).choose k : ℝ) * q ^ j)) :=
    (summable_choose_mul_geometric_of_norm_lt_one k hq_norm).mul_left ((M - 1 : ℕ) : ℝ)
  have hstep : ∀ j : ℕ,
      (∑ n ∈ Ico (M ^ j) (M ^ (j + 1)),
        if 1 ≤ n ∧ blockCount B w n ≤ k then (n : ℝ)⁻¹ else 0) ≤
        ((M - 1 : ℕ) : ℝ) * (((j + k).choose k : ℝ) * q ^ j) := by
    intro j
    have hcard : ({n ∈ Ico (M ^ j) (M ^ (j + 1)) | 1 ≤ n ∧ blockCount B w n ≤ k}).card ≤
        (j + k).choose k * (M - 1) ^ (j + 1) := by
      have hsub : {n ∈ Ico (M ^ j) (M ^ (j + 1)) | 1 ≤ n ∧ blockCount B w n ≤ k} ⊆
          {n ∈ Ico (M ^ j) (M ^ (j + 1)) | digitCount M v n ≤ k} := fun n hn ↦ by
        simp only [mem_filter] at hn ⊢
        exact ⟨hn.1, (digitCount_le_blockCount hB hw n).trans hn.2.2⟩
      exact (card_le_card hsub).trans (card_Ico_digitCount_le hM2 hv_lt j k)
    rw [← sum_filter]
    have hle1 : (∑ n ∈ {n ∈ Ico (M ^ j) (M ^ (j + 1)) | 1 ≤ n ∧ blockCount B w n ≤ k},
          (n : ℝ)⁻¹) ≤
        ∑ _n ∈ {n ∈ Ico (M ^ j) (M ^ (j + 1)) | 1 ≤ n ∧ blockCount B w n ≤ k},
          ((M ^ j : ℕ) : ℝ)⁻¹ :=
      sum_le_sum fun n hn ↦
        inv_anti₀ (by positivity) (Nat.cast_le.mpr (mem_Ico.mp (mem_filter.mp hn).1).1)
    refine hle1.trans ?_
    simp only [sum_const, nsmul_eq_mul]
    have hcardR : (({n ∈ Ico (M ^ j) (M ^ (j + 1)) | 1 ≤ n ∧ blockCount B w n ≤ k}).card : ℝ) ≤
        ((j + k).choose k : ℝ) * ((M - 1 : ℕ) : ℝ) ^ (j + 1) := by
      exact_mod_cast hcard
    have hpow_nonneg : (0 : ℝ) ≤ ((M ^ j : ℕ) : ℝ)⁻¹ := by positivity
    calc (({n ∈ Ico (M ^ j) (M ^ (j + 1)) | 1 ≤ n ∧ blockCount B w n ≤ k}).card : ℝ) *
          ((M ^ j : ℕ) : ℝ)⁻¹
      _ ≤ (((j + k).choose k : ℝ) * ((M - 1 : ℕ) : ℝ) ^ (j + 1)) * ((M ^ j : ℕ) : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right hcardR hpow_nonneg
      _ = ((M - 1 : ℕ) : ℝ) * (((j + k).choose k : ℝ) * q ^ j) := by
        dsimp [q]; rw [pow_succ', div_pow, Nat.cast_pow]; ring
  have hIco : ∀ J : ℕ,
      (∑ n ∈ range (M ^ J), if 1 ≤ n ∧ blockCount B w n ≤ k then (n : ℝ)⁻¹ else 0) =
        ∑ j ∈ range J, ∑ n ∈ Ico (M ^ j) (M ^ (j + 1)),
          if 1 ≤ n ∧ blockCount B w n ≤ k then (n : ℝ)⁻¹ else 0 := by
    intro J
    induction J with
    | zero => simp
    | succ J ih =>
      rw [← sum_range_add_sum_Ico _ (Nat.pow_le_pow_right (by omega) (Nat.le_succ J)),
        ih, sum_range_succ]
  refine summable_of_sum_le
    (c := ∑' j : ℕ, ((M - 1 : ℕ) : ℝ) * (((j + k).choose k : ℝ) * q ^ j))
    (fun _ ↦ by split_ifs <;> positivity) fun s ↦ ?_
  let J := s.sup id + 1
  have hs : s ⊆ range (M ^ J) := fun n hn ↦ mem_range.mpr <|
    (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)).trans_le (Nat.lt_pow_self (by omega)).le
  exact (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ ↦ by split_ifs <;> positivity).trans <|
    (hIco J).trans_le <| (sum_le_sum fun j _ ↦ hstep j).trans
      (hgeom.sum_le_tsum (range J) fun _ _ ↦ by positivity)

/-- Kempner-like convergence (`main.tex` line 153): for $B \ge 2$, any nonempty word $w$ over
$\{0, \dots, B - 1\}$, and any $k \in \mathbb{N}$,
$\sum_{n \ge 1,\, a_{w,B}(n) = k} \frac{1}{n}$ converges. -/
theorem summable_inv_of_blockCount_eq {B : ℕ} (hB : 2 ≤ B) {w : List ℕ}
    (hw : IsBaseWord B w) (k : ℕ) :
    Summable (fun n : ℕ ↦ if 1 ≤ n ∧ blockCount B w n = k then (n : ℝ)⁻¹ else 0) :=
  Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
    (fun n ↦ by
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd ⟨h1.1, h1.2.le⟩ h2
      · positivity
      · exact le_rfl)
    (summable_inv_of_blockCount_le hB hw k)

/-- Subtype form of Kempner-like convergence for $a_{w,B}(n) = k$. -/
theorem summable_subtype_inv_of_blockCount_eq {B : ℕ} (hB : 2 ≤ B) {w : List ℕ}
    (hw : IsBaseWord B w) (k : ℕ) :
    Summable (fun n : {n : ℕ // 1 ≤ n ∧ blockCount B w n = k} ↦ (n.1 : ℝ)⁻¹) :=
  ((summable_inv_of_blockCount_eq hB hw k).comp_injective Subtype.val_injective).congr fun n ↦ by
    simp [n.2]

/-- Affine-shifted reciprocal summability: for $B \ge 2$, valid $w$, $a \ge 1$, $c \ge 1$, and
any $b, d, k \in \mathbb{N}$,
$\sum_{a_{w,B}(a n + b) = k} \frac{1}{c n + d}$ is summable (with $0^{-1} = 0$). -/
theorem summable_inv_affine_of_blockCount_eq {B : ℕ} (hB : 2 ≤ B) {w : List ℕ}
    (hw : IsBaseWord B w) {a c : ℕ} (ha : 1 ≤ a) (hc : 1 ≤ c) (b d k : ℕ) :
    Summable (fun n : ℕ ↦
      if blockCount B w (a * n + b) = k then ((c * n + d : ℕ) : ℝ)⁻¹ else 0) := by
  have hinj : Function.Injective (fun n : ℕ ↦ a * n + b) :=
    (add_left_injective b).comp (mul_right_injective₀ (by omega : a ≠ 0))
  have hbase : Summable (fun n : ℕ ↦
      if 1 ≤ a * n + b ∧ blockCount B w (a * n + b) = k then ((a * n + b : ℕ) : ℝ)⁻¹ else 0) :=
    (summable_inv_of_blockCount_eq hB hw k).comp_injective hinj
  have h0 : Summable (fun n : ℕ ↦ if n = 0 then ((d : ℝ)⁻¹) else 0) :=
    summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by simp at hn; simp [hn]
  refine Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) (fun n ↦ ?_)
    (h0.add (hbase.mul_left ((a + b : ℕ) : ℝ)))
  rcases eq_zero_or_pos n with rfl | hn
  · simp only [mul_zero, zero_add, ↓reduceIte]
    have hd_nn : (0 : ℝ) ≤ (d : ℝ)⁻¹ := by positivity
    have hbb_nn : (0 : ℝ) ≤ ((a + b : ℕ) : ℝ) * (b : ℝ)⁻¹ := by positivity
    split_ifs <;> linarith
  · have hab1 : 1 ≤ a * n + b := by
      have : 1 ≤ a * n := Nat.mul_pos ha hn
      omega
    have hcn1 : 1 ≤ c * n + d := by
      have : 1 ≤ c * n := Nat.mul_pos hc hn
      omega
    simp only [hn.ne', ↓reduceIte, zero_add, hab1, true_and]
    split_ifs with h
    · have hle : a * n + b ≤ (a + b) * (c * n + d) := by
        have h1 : a * n ≤ a * (c * n + d) :=
          Nat.mul_le_mul_left a ((Nat.le_mul_of_pos_left n hc).trans (Nat.le_add_right _ d))
        have h2 : b ≤ b * (c * n + d) := Nat.le_mul_of_pos_right b hcn1
        nlinarith
      have hpos_ab : (0 : ℝ) < ((a * n + b : ℕ) : ℝ) := by positivity
      have hpos_cd : (0 : ℝ) < ((c * n + d : ℕ) : ℝ) := by positivity
      have hleR : ((a * n + b : ℕ) : ℝ) ≤ ((a + b : ℕ) : ℝ) * ((c * n + d : ℕ) : ℝ) := by
        exact_mod_cast hle
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hpos_cd hpos_ab]
      linarith
    · positivity

end KempnerSummability

section ComparisonPrinciple

open Asymptotics Finset Filter
open scoped Topology

/-- Fiberwise vanishing: if $g : \mathbb{N} \to \mathbb{R}$ is summable, then
$\sum_{n \ge 1,\, a_{w,B}(n) = k} g(n) \to 0$ as $k \to \infty$ (since $a_{w,B}(n) \le n$). -/
theorem tendsto_tsum_of_summable_of_blockCount_eq {B : ℕ} (hB : 2 ≤ B) {w : List ℕ}
    (hw : IsBaseWord B w) {g : ℕ → ℝ} (hg : Summable g) :
    Tendsto (fun k : ℕ ↦ ∑' n : ℕ, if 1 ≤ n ∧ blockCount B w n = k then g n else 0)
      atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (_root_.tendsto_sum_nat_add fun n ↦ |g n|) (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  have hPk_abs : Summable (fun n : ℕ ↦ ‖if 1 ≤ n ∧ blockCount B w n = k then g n else 0‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ by split_ifs <;> simp) hg.abs
  have hsupp : Function.support
        (fun n : ℕ ↦ ‖if 1 ≤ n ∧ blockCount B w n = k then g n else 0‖) ⊆
      Set.range (fun m : ℕ ↦ m + k) := fun n hn ↦ by
    rw [Function.mem_support] at hn
    by_cases h1 : 1 ≤ n ∧ blockCount B w n = k
    · exact ⟨n - k, Nat.sub_add_cancel (h1.2 ▸ blockCount_le_self hB hw.ne_nil n)⟩
    · simp [h1] at hn
  refine (norm_tsum_le_tsum_norm hPk_abs).trans ?_
  rw [← (add_left_injective k).tsum_eq hsupp]
  exact (hPk_abs.comp_injective (add_left_injective k)).tsum_le_tsum
    (fun m ↦ by split_ifs <;> simp [Real.norm_eq_abs])
    (hg.abs.comp_injective (add_left_injective k))

/-- Fiberwise vanishing for $\mathcal{O}(1/n^2)$ errors over fibers $a_{w,B}(n) = k$. -/
theorem tendsto_tsum_of_isBigO_inv_sq_of_blockCount_eq {B : ℕ} (hB : 2 ≤ B) {w : List ℕ}
    (hw : IsBaseWord B w) {g : ℕ → ℝ}
    (hg : g =O[atTop] (fun n : ℕ ↦ 1 / ((n : ℝ) ^ 2))) :
    Tendsto (fun k : ℕ ↦ ∑' n : ℕ, if 1 ≤ n ∧ blockCount B w n = k then g n else 0)
      atTop (𝓝 0) :=
  tendsto_tsum_of_summable_of_blockCount_eq hB hw
    (summable_of_isBigO_nat (Real.summable_one_div_nat_pow.mpr one_lt_two) hg)

/-- Section 2 comparison principle (`main.tex` lines 156–164): if
$f(n) - \frac{1}{B^{|w|} n} = \mathcal{O}(1/n^2)$ and
$\sum_{n \ge 1,\, a_{w,B}(n) = k} f(n) \to A_w$ as $k \to \infty$, then
$\lim_{k \to \infty} \sum_{n \ge 1,\, a_{w,B}(n) = k} \frac{1}{n} = B^{|w|} A_w$. -/
theorem tendsto_blockHarmonicSum_of_tendsto_fiberSum {B : ℕ} (hB : 2 ≤ B) {w : List ℕ}
    (hw : IsBaseWord B w) {f : ℕ → ℝ} {A : ℝ}
    (hbigO : (fun n : ℕ ↦ f n - 1 / ((B : ℝ) ^ w.length * (n : ℝ))) =O[atTop]
      (fun n : ℕ ↦ 1 / ((n : ℝ) ^ 2)))
    (hlim : Tendsto (fun k : ℕ ↦ ∑' n : ℕ, if 1 ≤ n ∧ blockCount B w n = k then f n else 0)
      atTop (𝓝 A)) :
    Tendsto (blockHarmonicSum B w) atTop (𝓝 ((B : ℝ) ^ w.length * A)) := by
  have hBpow_pos : (0 : ℝ) < (B : ℝ) ^ w.length := by positivity
  let g : ℕ → ℝ := fun n ↦ f n - 1 / ((B : ℝ) ^ w.length * (n : ℝ))
  have hg_sum : Summable g :=
    summable_of_isBigO_nat (Real.summable_one_div_nat_pow.mpr one_lt_two) hbigO
  have hg_lim : Tendsto (fun k : ℕ ↦ ∑' n : ℕ, if 1 ≤ n ∧ blockCount B w n = k then g n else 0)
      atTop (𝓝 0) := tendsto_tsum_of_summable_of_blockCount_eq hB hw hg_sum
  have hsub_lim : Tendsto (fun k : ℕ ↦
      ((∑' n : ℕ, if 1 ≤ n ∧ blockCount B w n = k then f n else 0) -
        ∑' n : ℕ, if 1 ≤ n ∧ blockCount B w n = k then g n else 0) * (B : ℝ) ^ w.length)
      atTop (𝓝 ((A - 0) * (B : ℝ) ^ w.length)) :=
    (hlim.sub hg_lim).mul_const ((B : ℝ) ^ w.length)
  rw [sub_zero, mul_comm] at hsub_lim
  refine hsub_lim.congr fun k ↦ ?_
  have hinv_k : Summable (fun n : ℕ ↦
      if 1 ≤ n ∧ blockCount B w n = k then 1 / ((B : ℝ) ^ w.length * (n : ℝ)) else 0) := by
    refine ((summable_inv_of_blockCount_eq hB hw k).mul_left (((B : ℝ) ^ w.length)⁻¹)).congr
      fun n ↦ ?_
    split_ifs
    · field_simp [hBpow_pos.ne']
    · simp
  have hg_k : Summable (fun n : ℕ ↦ if 1 ≤ n ∧ blockCount B w n = k then g n else 0) :=
    Summable.of_norm_bounded hg_sum.abs fun n ↦ by split_ifs <;> simp [Real.norm_eq_abs]
  have hf_k : Summable (fun n : ℕ ↦ if 1 ≤ n ∧ blockCount B w n = k then f n else 0) :=
    (hinv_k.add hg_k).congr fun n ↦ by dsimp [g]; split_ifs <;> ring
  rw [← hf_k.tsum_sub hg_k]
  have hcongr : (∑' n : ℕ,
      ((if 1 ≤ n ∧ blockCount B w n = k then f n else 0) -
        (if 1 ≤ n ∧ blockCount B w n = k then g n else 0))) =
      (((B : ℝ) ^ w.length)⁻¹) * blockHarmonicSum B w k := by
    rw [blockHarmonicSum_def, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    dsimp [g]; split_ifs
    · field_simp [hBpow_pos.ne']; ring
    · simp
  rw [hcongr]
  field_simp [hBpow_pos.ne']

end ComparisonPrinciple

end Papers.arxiv_2403_05678
