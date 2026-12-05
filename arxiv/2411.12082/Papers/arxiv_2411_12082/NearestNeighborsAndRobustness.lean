module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Bryan E. Cain,
"Characteristics of Distance Matrices, A Second Look",
arXiv:2411.12082 (v1, 2024-11-18), https://arxiv.org/abs/2411.12082.
Original paper copyright (c) 2024 Bryan E. Cain, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, statements, and proofs translated
and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2411_12082.Defs
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Nearest Neighbors, Thin-Set Genericity, and Robustness of Distance Matrices

Formalizes the nearest-neighbor and robustness results of Bryan E. Cain,
*Characteristics of Distance Matrices, A Second Look* (`arXiv:2411.12082v1`, lines 152–324 of
`main.tex`).

## Main declarations

* Nearest-neighbor bounds (`nearSet_eq_empty_of_le_one`, `nearCount_eq_zero_of_le_one`,
  `nearSet_nonempty`, `one_le_card_nearSet`, `card_nearSet_le`, `le_nearCount`, `nearCount_le`).
* Upper-bound characterization & symmetry obstruction (`nearCount_eq_mul_pred_iff`,
  `nearCount_ne_mul_pred_sub_one`).
* Empty-interior / thin-set theorem (`exists_nearCount_eq_in_ball`): density of matrices with
  `nearCount N W = n` in every open `N`-ball of positive radius.
* Robustness bounds, invariance, and grid discretization (`robPlus_nonneg`, `robPlus_le_one`,
  `robPlus_lt_one_iff`, `robPlus_appendSingleCol_const`, `robPlus_mem_grid`,
  `robPlus_tendsto_mem_grid`, `robPlus_eventually_const_of_tendsto`, `robMinus_nonneg`,
  `robMinus_le_one`, `robMinus_eq_one_of_all_rows_eq`).
* Strict monotonicity of finite $p$-norms (`lpRowNorm_lt_lpRowNorm_of_nonneg`, plus counterexample
  `lpRowNorm_strict_mono_counterexample` for unguarded negative inputs), dyadic differences
  (`dyadicDiff`, `dyadicDiff_injOn_lt`, `dyadicDiff_row_injective`), and the main robustness
  theorem (`exists_oneColExt_robPlus_le`):
  `robPlus (lpRowNorm p) X X' ≤ n / nearCount (lpRowNorm p) X`.

## Formalization notes

See `README.md` (`## Formalization Notes`, Section 4 on `2j - 2i` and Section 5 on strict
$p$-norm monotonicity without nonnegativity).
-/

public section

open scoped ENNReal Topology

namespace Papers.arxiv_2411_12082

/-! ### Nearest-neighbor cardinality bounds -/

/-- When `n ≤ 1`, every row has an empty nearest-neighbor set. -/
theorem nearSet_eq_empty_of_le_one (F : RowFunctional) {n k : ℕ} (hn : n ≤ 1)
    (X : Matrix (Fin n) (Fin k) ℝ) (i : Fin n) : nearSet F X i = ∅ := by
  have : Subsingleton (Fin n) := ⟨fun a b ↦ Fin.ext (by omega)⟩
  ext j; simp only [mem_nearSet_iff, Finset.notMem_empty, iff_false, not_and]
  exact fun hji ↦ absurd (Subsingleton.elim j i) hji

/-- When `n ≤ 1`, the total nearest-neighbor count `nearCount F X` is `0`. -/
theorem nearCount_eq_zero_of_le_one (F : RowFunctional) {n k : ℕ} (hn : n ≤ 1)
    (X : Matrix (Fin n) (Fin k) ℝ) : nearCount F X = 0 := by
  simp [nearCount_def, nearSet_eq_empty_of_le_one F hn]

/-- When `1 < n`, every row `i` has at least one off-diagonal nearest neighbor. -/
theorem nearSet_nonempty (F : RowFunctional) {n k : ℕ} (hn : 1 < n)
    (X : Matrix (Fin n) (Fin k) ℝ) (i : Fin n) : (nearSet F X i).Nonempty := by
  obtain ⟨j, hjS, hmin⟩ := Finset.exists_min_image (Finset.univ.erase i)
    (fun j ↦ distanceMatrix F X i j) (Finset.card_pos.mp (by simp; omega))
  exact ⟨j, mem_nearSet_iff.mpr ⟨Finset.ne_of_mem_erase hjS,
    fun m hm ↦ hmin m (Finset.mem_erase.mpr ⟨hm, Finset.mem_univ m⟩)⟩⟩

/-- When `1 < n`, every row's nearest-neighbor set has cardinality at least `1`. -/
theorem one_le_card_nearSet (F : RowFunctional) {n k : ℕ} (hn : 1 < n)
    (X : Matrix (Fin n) (Fin k) ℝ) (i : Fin n) : 1 ≤ (nearSet F X i).card :=
  Finset.one_le_card.mpr (nearSet_nonempty F hn X i)

/-- Every row's nearest-neighbor set is contained in `Finset.univ.erase i` and hence has
cardinality at most `n - 1`. -/
theorem card_nearSet_le (F : RowFunctional) {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (i : Fin n) :
    (nearSet F X i).card ≤ n - 1 := by
  have hsub : nearSet F X i ⊆ Finset.univ.erase i := fun j hj ↦
    Finset.mem_erase.mpr ⟨(mem_nearSet_iff.mp hj).1, Finset.mem_univ j⟩
  exact (Finset.card_le_card hsub).trans_eq (by simp)

/-- When `1 < n`, the total nearest-neighbor count satisfies `n ≤ nearCount F X`. -/
theorem le_nearCount (F : RowFunctional) {n k : ℕ} (hn : 1 < n)
    (X : Matrix (Fin n) (Fin k) ℝ) : n ≤ nearCount F X := by
  rw [nearCount_def]
  calc n = ∑ _ : Fin n, 1 := by simp
    _ ≤ ∑ i : Fin n, (nearSet F X i).card :=
        Finset.sum_le_sum fun i _ ↦ one_le_card_nearSet F hn X i

/-- The total nearest-neighbor count always satisfies `nearCount F X ≤ n * (n - 1)`. -/
theorem nearCount_le (F : RowFunctional) {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) :
    nearCount F X ≤ n * (n - 1) := by
  rw [nearCount_def]
  calc ∑ i : Fin n, (nearSet F X i).card ≤ ∑ _ : Fin n, (n - 1) :=
        Finset.sum_le_sum fun i _ ↦ card_nearSet_le F X i
    _ = n * (n - 1) := by simp

/-! ### Upper bound characterization and symmetry obstruction -/

private lemma nearSet_eq_erase_iff (F : RowFunctional) {n k : ℕ}
    (X : Matrix (Fin n) (Fin k) ℝ) (i : Fin n) :
    nearSet F X i = Finset.univ.erase i ↔
      ∀ j m : Fin n, j ≠ i → m ≠ i → distanceMatrix F X i j = distanceMatrix F X i m := by
  refine ⟨fun h j m hj hm ↦ ?_, fun h ↦ ?_⟩
  · have hj' : j ∈ nearSet F X i := h ▸ Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
    have hm' : m ∈ nearSet F X i := h ▸ Finset.mem_erase.mpr ⟨hm, Finset.mem_univ m⟩
    exact le_antisymm ((mem_nearSet_iff.mp hj').2 m hm) ((mem_nearSet_iff.mp hm').2 j hj)
  · ext j; simp only [mem_nearSet_iff, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun hj ↦ hj.1, fun hj ↦ ⟨hj, fun m hm ↦ (h j m hj hm).le⟩⟩

private lemma card_nearSet_eq_pred_iff (F : RowFunctional) {n k : ℕ}
    (X : Matrix (Fin n) (Fin k) ℝ) (i : Fin n) :
    (nearSet F X i).card = n - 1 ↔ nearSet F X i = Finset.univ.erase i := by
  have hsub : nearSet F X i ⊆ Finset.univ.erase i := fun j hj ↦
    Finset.mem_erase.mpr ⟨(mem_nearSet_iff.mp hj).1, Finset.mem_univ j⟩
  refine ⟨fun hc ↦ Finset.eq_of_subset_of_card_le hsub (by rw [hc]; simp),
    fun heq ↦ by rw [heq]; simp⟩

/-- For `1 < n` and a row norm `N`, `nearCount N X = n * (n - 1)` holds if and only if all
off-diagonal entries of `distanceMatrix N X` are equal to a single nonnegative constant `c`. -/
theorem nearCount_eq_mul_pred_iff (N : RowFunctional) [IsRowNorm N] {n k : ℕ} (hn : 1 < n)
    (X : Matrix (Fin n) (Fin k) ℝ) :
    nearCount N X = n * (n - 1) ↔
      ∃ c : ℝ, 0 ≤ c ∧ ∀ i j : Fin n, i ≠ j → distanceMatrix N X i j = c := by
  refine ⟨fun hcount ↦ ?_, fun ⟨c, _, hc⟩ ↦ ?_⟩
  · rw [nearCount_def] at hcount
    have hall : ∀ i : Fin n, (nearSet N X i).card = n - 1 := fun i ↦
      (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ card_nearSet_le N X j)).mp (by simpa using hcount)
        i (Finset.mem_univ i)
    have hrow : ∀ i j m : Fin n, j ≠ i → m ≠ i →
        distanceMatrix N X i j = distanceMatrix N X i m :=
      fun i ↦ (nearSet_eq_erase_iff N X i).mp ((card_nearSet_eq_pred_iff N X i).mp (hall i))
    let i₀ : Fin n := ⟨0, by omega⟩; let j₀ : Fin n := ⟨1, by omega⟩
    have hj₀i₀ : j₀ ≠ i₀ := fun h ↦ by simpa [i₀, j₀] using congrArg Fin.val h
    refine ⟨distanceMatrix N X i₀ j₀, distanceMatrix_nonneg N X i₀ j₀, fun i j hij ↦ ?_⟩
    by_cases hi : i = i₀
    · subst hi; exact hrow i₀ j j₀ hij.symm hj₀i₀
    · calc distanceMatrix N X i j = distanceMatrix N X i i₀ := hrow i j i₀ hij.symm (Ne.symm hi)
        _ = distanceMatrix N X i₀ i := distanceMatrix_comm N X i i₀
        _ = distanceMatrix N X i₀ j₀ := hrow i₀ i j₀ hi hj₀i₀
  · rw [nearCount_def]
    have hall : ∀ i : Fin n, (nearSet N X i).card = n - 1 := fun i ↦
      (card_nearSet_eq_pred_iff N X i).mpr
        ((nearSet_eq_erase_iff N X i).mpr fun j m hj hm ↦ by rw [hc i j hj.symm, hc i m hm.symm])
    simp [hall]

/-- Symmetry of `distanceMatrix N X` prevents `nearCount N X` from ever equaling `n * (n - 1) - 1`
when `1 < n`. -/
theorem nearCount_ne_mul_pred_sub_one (N : RowFunctional) [IsRowNorm N] {n k : ℕ} (hn : 1 < n)
    (X : Matrix (Fin n) (Fin k) ℝ) : nearCount N X ≠ n * (n - 1) - 1 := by
  intro hcount
  have hn3 : 3 ≤ n := by
    by_contra hlt; have hn2 : n = 2 := by omega
    have hge := le_nearCount N hn X; have hmul2 : n * (n - 1) - 1 = 1 := by rw [hn2]
    omega
  obtain ⟨P, hP_def⟩ : ∃ P, P = n * (n - 1) := ⟨_, rfl⟩
  have hP : 1 ≤ P := by
    rw [hP_def]; exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  let a : Fin n → ℕ := fun i ↦ (nearSet N X i).card
  let b : Fin n → ℕ := fun i ↦ (n - 1) - a i
  have ha_le : ∀ i, a i ≤ n - 1 := fun i ↦ card_nearSet_le N X i
  have hsum_a : ∑ i : Fin n, a i = P - 1 := by rw [hP_def]; simpa [a, nearCount_def] using hcount
  have hsum_ab : ∑ i : Fin n, (a i + b i) = P := by
    rw [hP_def]; calc ∑ i : Fin n, (a i + b i) = ∑ _ : Fin n, (n - 1) :=
          Finset.sum_congr rfl fun i _ ↦ Nat.add_sub_of_le (ha_le i)
      _ = n * (n - 1) := by simp
  rw [Finset.sum_add_distrib, hsum_a] at hsum_ab
  have hsum_b : ∑ i : Fin n, b i = 1 := by omega
  obtain ⟨i₀, hi₀_ne⟩ : ∃ i₀ : Fin n, b i₀ ≠ 0 := by
    by_contra hall0; push Not at hall0; simp [hall0] at hsum_b
  have hbi₀ : b i₀ = 1 := by
    have hle := Finset.single_le_sum (fun i _ ↦ Nat.zero_le (b i)) (Finset.mem_univ i₀); omega
  have hb_other : ∀ i : Fin n, i ≠ i₀ → b i = 0 := fun i hi ↦ by
    have hle2 := Finset.add_le_sum (fun x _ ↦ Nat.zero_le (b x))
      (Finset.mem_univ i₀) (Finset.mem_univ i) hi.symm
    omega
  have hai₀ : a i₀ = n - 2 := by have := ha_le i₀; dsimp [b] at hbi₀; omega
  have ha_other : ∀ i : Fin n, i ≠ i₀ → a i = n - 1 := fun i hi ↦ by
    have := ha_le i; have hbi := hb_other i hi; dsimp [b] at hbi; omega
  have hsub : nearSet N X i₀ ⊆ Finset.univ.erase i₀ := fun j hj ↦
    Finset.mem_erase.mpr ⟨(mem_nearSet_iff.mp hj).1, Finset.mem_univ j⟩
  have hsdiff_card : (Finset.univ.erase i₀ \ nearSet N X i₀).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub]
    have her : (Finset.univ.erase i₀).card = n - 1 := by simp
    change (Finset.univ.erase i₀).card - a i₀ = 1; omega
  obtain ⟨j₀, hj₀_sdiff⟩ :=
    Finset.card_pos.mp (by omega : 0 < (Finset.univ.erase i₀ \ nearSet N X i₀).card)
  rw [Finset.mem_sdiff, Finset.mem_erase] at hj₀_sdiff
  obtain ⟨⟨hj₀i₀, _⟩, hj₀_not_mem⟩ := hj₀_sdiff
  obtain ⟨m, hm_mem⟩ := nearSet_nonempty N hn X i₀
  have hmi₀ : m ≠ i₀ := (mem_nearSet_iff.mp hm_mem).1
  have hmj₀ : m ≠ j₀ := fun h ↦ hj₀_not_mem (h ▸ hm_mem)
  have hlt : distanceMatrix N X i₀ m < distanceMatrix N X i₀ j₀ := by
    refine lt_of_le_of_ne ((mem_nearSet_iff.mp hm_mem).2 j₀ hj₀i₀) fun heq ↦
      hj₀_not_mem (mem_nearSet_iff.mpr ⟨hj₀i₀, fun r hr ↦ heq ▸ (mem_nearSet_iff.mp hm_mem).2 r hr⟩)
  have hdj₀ : distanceMatrix N X j₀ i₀ = distanceMatrix N X j₀ m :=
    (nearSet_eq_erase_iff N X j₀).mp ((card_nearSet_eq_pred_iff N X j₀).mp (ha_other j₀ hj₀i₀))
      i₀ m hj₀i₀.symm hmj₀
  have hdm : distanceMatrix N X m i₀ = distanceMatrix N X m j₀ :=
    (nearSet_eq_erase_iff N X m).mp ((card_nearSet_eq_pred_iff N X m).mp (ha_other m hmi₀))
      i₀ j₀ hmi₀.symm hmj₀.symm
  have heq_ij : distanceMatrix N X i₀ j₀ = distanceMatrix N X i₀ m := by
    calc distanceMatrix N X i₀ j₀ = distanceMatrix N X j₀ i₀ := distanceMatrix_comm N X i₀ j₀
      _ = distanceMatrix N X j₀ m := hdj₀
      _ = distanceMatrix N X m j₀ := distanceMatrix_comm N X j₀ m
      _ = distanceMatrix N X m i₀ := hdm.symm
      _ = distanceMatrix N X i₀ m := distanceMatrix_comm N X m i₀
  exact hlt.ne heq_ij.symm

/-! ### Thin-set / empty-interior theorem -/

private noncomputable def ordPair {n : ℕ} (i j : Fin n) : Fin n × Fin n :=
  if i < j then (i, j) else (j, i)

private lemma ordPair_lt {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (ordPair i j).1 < (ordPair i j).2 := by
  dsimp [ordPair]; split_ifs with h
  · exact h
  · exact lt_of_le_of_ne (not_lt.mp h) hij.symm

private lemma ordPair_eq_iff {n : ℕ} {i j m : Fin n} (hij : j ≠ i) (him : m ≠ i) :
    ordPair i j = ordPair i m ↔ j = m := by
  have _ := hij; have _ := him
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  dsimp [ordPair] at h; split_ifs at h with h1 h2 h2
  · exact (Prod.mk.inj h).2
  · exact absurd ((Prod.mk.inj h).2 ▸ h1) (lt_irrefl i)
  · exact absurd ((Prod.mk.inj h).2 ▸ h2) (lt_irrefl m)
  · exact (Prod.mk.inj h).1

private noncomputable def flatNorm (N : RowFunctional) {n k : ℕ}
    (M : Matrix (Fin n) (Fin k) ℝ) : ℝ :=
  N (fun idx : Fin (n * k) ↦ M (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2)

private lemma flatNorm_zero (N : RowFunctional) [IsRowNorm N] {n k : ℕ} :
    flatNorm N (0 : Matrix (Fin n) (Fin k) ℝ) = 0 := by
  have hz : (fun idx : Fin (n * k) ↦ (0 : Matrix (Fin n) (Fin k) ℝ)
      (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2) = 0 := by ext idx; simp
  rw [flatNorm, hz, apply_zero' N]

private lemma flatNorm_nonneg (N : RowFunctional) [IsRowNorm N] {n k : ℕ}
    (M : Matrix (Fin n) (Fin k) ℝ) : 0 ≤ flatNorm N M := apply_nonneg N _

private lemma flatNorm_smul (N : RowFunctional) [IsRowNorm N] {n k : ℕ} (c : ℝ)
    (M : Matrix (Fin n) (Fin k) ℝ) : flatNorm N (c • M) = |c| * flatNorm N M := by
  rw [flatNorm, show (fun idx : Fin (n * k) ↦ (c • M) (finProdFinEquiv.symm idx).1
      (finProdFinEquiv.symm idx).2) = c • fun idx : Fin (n * k) ↦
      M (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 by ext idx; simp,
    IsRowNorm.map_smul (N := N), flatNorm]

private lemma flatNorm_add_le (N : RowFunctional) [IsRowNorm N] {n k : ℕ}
    (A B : Matrix (Fin n) (Fin k) ℝ) :
    flatNorm N (A + B) ≤ flatNorm N A + flatNorm N B := by
  rw [flatNorm, show (fun idx : Fin (n * k) ↦ (A + B) (finProdFinEquiv.symm idx).1
      (finProdFinEquiv.symm idx).2) =
    (fun idx : Fin (n * k) ↦ A (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2) +
    (fun idx : Fin (n * k) ↦ B (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2) by
      ext idx; simp]
  exact IsRowNorm.add_le (N := N) _ _

private lemma flatNorm_sub_le (N : RowFunctional) [IsRowNorm N] {n k : ℕ}
    (A B C : Matrix (Fin n) (Fin k) ℝ) :
    flatNorm N (A - C) ≤ flatNorm N (A - B) + flatNorm N (B - C) := by
  rw [show A - C = (A - B) + (B - C) by abel]; exact flatNorm_add_le N (A - B) (B - C)

private lemma exists_coord_le_norm (N : RowFunctional) [IsRowNorm N] (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : Fin m → ℝ, ∀ idx : Fin m, |z idx| ≤ C * N z := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨1, zero_lt_one, fun _ idx ↦ Fin.elim0 idx⟩
  · have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
    let C₀ : ℝ := ∑ idx : Fin m, N (Pi.single idx (1 : ℝ))
    have hC₀ : 0 ≤ C₀ := Finset.sum_nonneg fun idx _ ↦ apply_nonneg N _
    have hle_pi : ∀ v : Fin m → ℝ, N v ≤ C₀ * ‖v‖ := fun v ↦ by
      have hv : v = ∑ idx : Fin m, v idx • Pi.single idx (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      have hsum : N v ≤ ∑ idx : Fin m, N (v idx • Pi.single idx (1 : ℝ)) := by
        conv_lhs => rw [hv]
        exact Finset.le_sum_of_subadditive (fun w : Fin m → ℝ ↦ N w) (apply_zero' N).le
          (fun a b ↦ IsRowNorm.add_le (N := N) a b) (Finset.univ : Finset (Fin m)) _
      calc N v ≤ ∑ idx : Fin m, |v idx| * N (Pi.single idx (1 : ℝ)) :=
            hsum.trans (Finset.sum_le_sum fun idx _ ↦ (IsRowNorm.map_smul _ _).le)
        _ ≤ ∑ idx : Fin m, ‖v‖ * N (Pi.single idx (1 : ℝ)) := Finset.sum_le_sum fun idx _ ↦
            mul_le_mul_of_nonneg_right (norm_le_pi_norm v idx) (apply_nonneg N _)
        _ = C₀ * ‖v‖ := by rw [← Finset.mul_sum]; dsimp [C₀]; ring
    have hcont : Continuous (fun v : Fin m → ℝ ↦ N v) := by
      refine Metric.continuous_iff.mpr fun v ε hε ↦ ⟨ε / (C₀ + 1), by positivity, fun w hw ↦ ?_⟩
      rw [Real.dist_eq]
      have h1 : |N w - N v| ≤ C₀ * ‖w - v‖ := (abs_sub_apply_le N w v).trans (hle_pi (w - v))
      have h2 : ‖w - v‖ < ε / (C₀ + 1) := by simpa [dist_eq_norm] using hw
      calc |N w - N v| ≤ (C₀ + 1) * ‖w - v‖ :=
            h1.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
        _ < (C₀ + 1) * (ε / (C₀ + 1)) := mul_lt_mul_of_pos_left h2 (by positivity)
        _ = ε := by field_simp
    obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := (isCompact_sphere (0 : Fin m → ℝ) 1).exists_isMinOn
      (NormedSpace.sphere_nonempty.mpr zero_le_one) hcont.continuousOn
    have hu₀_norm : ‖u₀‖ = 1 := by simpa using hu₀_mem
    have hμ_pos : 0 < N u₀ :=
      IsRowNorm.pos_of_ne_zero (N := N) fun h0 ↦ by simp [h0] at hu₀_norm
    refine ⟨(N u₀)⁻¹, inv_pos.mpr hμ_pos, fun z idx ↦ ?_⟩
    by_cases hz : z = 0
    · subst hz; simp [apply_zero' N]
    · have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
      let u : Fin m → ℝ := ‖z‖⁻¹ • z
      have hmin : N u₀ ≤ N u := hu₀_min (by simp [u, norm_smul, inv_mul_cancel₀ hzn.ne'])
      have hNu : N u = ‖z‖⁻¹ * N z := by
        dsimp [u]; rw [IsRowNorm.map_smul (N := N), abs_of_pos (inv_pos.mpr hzn)]
      have hnorm_le : ‖z‖ ≤ (N u₀)⁻¹ * N z := by
        rw [hNu] at hmin
        have h1 : ‖z‖ * N u₀ ≤ ‖z‖ * (‖z‖⁻¹ * N z) := mul_le_mul_of_nonneg_left hmin hzn.le
        rw [← mul_assoc, mul_inv_cancel₀ hzn.ne', one_mul] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hμ_pos.le)
        rw [show (N u₀)⁻¹ * (‖z‖ * N u₀) = ‖z‖ by field_simp [hμ_pos.ne']] at h2; exact h2
      exact (norm_le_pi_norm z idx).trans hnorm_le

private lemma exists_rowDiff_le_flatNorm (N : RowFunctional) [IsRowNorm N] (n k : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (M : Matrix (Fin n) (Fin k) ℝ) (a b : Fin n),
      N (M b - M a) ≤ K * flatNorm N M := by
  obtain ⟨C, hC, hcoord_vec⟩ := exists_coord_le_norm N (n * k)
  let w0 : ℝ := ∑ l : Fin k, N (Pi.single l (1 : ℝ))
  have hw0 : 0 ≤ w0 := Finset.sum_nonneg fun l _ ↦ apply_nonneg N _
  refine ⟨2 * C * w0 + 1, by positivity, fun M a b ↦ ?_⟩
  let z : Fin (n * k) → ℝ :=
    fun idx ↦ M (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
  have hcoord : ∀ (r : Fin n) (l : Fin k), |M r l| ≤ C * flatNorm N M := fun r l ↦ by
    simpa only [z, Equiv.symm_apply_apply, flatNorm] using hcoord_vec z (finProdFinEquiv (r, l))
  have hdecomp : M b - M a = ∑ l : Fin k, (M b l - M a l) • Pi.single l (1 : ℝ) := by
    ext l; simp [Finset.sum_apply, Pi.single_apply]
  have hsum_le : N (M b - M a) ≤ ∑ l : Fin k, N ((M b l - M a l) • Pi.single l (1 : ℝ)) := by
    rw [hdecomp]; exact Finset.le_sum_of_subadditive (fun w : Fin k → ℝ ↦ N w) (apply_zero' N).le
      (fun u w ↦ IsRowNorm.add_le (N := N) u w) Finset.univ _
  have hterm : ∀ l : Fin k, N ((M b l - M a l) • Pi.single l (1 : ℝ)) ≤
      2 * C * flatNorm N M * N (Pi.single l (1 : ℝ)) := fun l ↦ by
    rw [IsRowNorm.map_smul (N := N)]
    exact mul_le_mul_of_nonneg_right
      ((abs_sub _ _).trans (by linarith [hcoord b l, hcoord a l])) (apply_nonneg N _)
  calc N (M b - M a) ≤ ∑ l : Fin k, 2 * C * flatNorm N M * N (Pi.single l (1 : ℝ)) :=
        hsum_le.trans (Finset.sum_le_sum fun l _ ↦ hterm l)
    _ = 2 * C * w0 * flatNorm N M := by rw [← Finset.mul_sum]; dsimp [w0]; ring
    _ ≤ (2 * C * w0 + 1) * flatNorm N M :=
        mul_le_mul_of_nonneg_right (by linarith) (flatNorm_nonneg N M)

private lemma exists_distinct_endpoint {n : ℕ} {p₁ p₂ : Fin n × Fin n}
    (hp₁ : p₁.1 < p₁.2) (hp₂ : p₂.1 < p₂.2) (hne : p₁ ≠ p₂) :
    ∃ (i j : Fin n) (swapped : Bool),
      j ≠ i ∧ (if swapped then p₂ else p₁) = ordPair i j ∧
      i ≠ (if swapped then p₁ else p₂).1 ∧ i ≠ (if swapped then p₁ else p₂).2 := by
  by_cases h1 : p₁.1 ≠ p₂.1 ∧ p₁.1 ≠ p₂.2
  · exact ⟨p₁.1, p₁.2, false, hp₁.ne', by simp [ordPair, hp₁], h1.1, h1.2⟩
  · by_cases h2 : p₁.2 ≠ p₂.1 ∧ p₁.2 ≠ p₂.2
    · exact ⟨p₁.2, p₁.1, false, hp₁.ne, by simp [ordPair, not_lt.mpr hp₁.le], h2.1, h2.2⟩
    · by_cases h3 : p₂.1 ≠ p₁.1 ∧ p₂.1 ≠ p₁.2
      · exact ⟨p₂.1, p₂.2, true, hp₂.ne', by simp [ordPair, hp₂], h3.1, h3.2⟩
      · by_cases h4 : p₂.2 ≠ p₁.1 ∧ p₂.2 ≠ p₁.2
        · exact ⟨p₂.2, p₂.1, true, hp₂.ne, by simp [ordPair, not_lt.mpr hp₂.le], h4.1, h4.2⟩
        · exfalso; apply hne; ext <;> omega

private lemma separate_pair_in_ball (N : RowFunctional) [IsRowNorm N] {n k : ℕ} (hk : 1 ≤ k)
    (K : ℝ) (hK : 0 < K)
    (hK_bound : ∀ (M : Matrix (Fin n) (Fin k) ℝ) (a b : Fin n),
      N (M b - M a) ≤ K * flatNorm N M)
    {p₁ p₂ : Fin n × Fin n} (hp₁ : p₁.1 < p₁.2) (hp₂ : p₂.1 < p₂.2) (hne : p₁ ≠ p₂)
    (W : Matrix (Fin n) (Fin k) ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (W' : Matrix (Fin n) (Fin k) ℝ) (δ' : ℝ),
      0 < δ' ∧ flatNorm N (W' - W) + δ' ≤ δ ∧
      ∀ W'' : Matrix (Fin n) (Fin k) ℝ, flatNorm N (W'' - W') < δ' →
        distanceMatrix N W'' p₁.1 p₁.2 ≠ distanceMatrix N W'' p₂.1 p₂.2 := by
  obtain ⟨i, j, swapped, hji, h_eq_ij, hni1, hni2⟩ := exists_distinct_endpoint hp₁ hp₂ hne
  let q₁ := if swapped then p₂ else p₁; let q₂ := if swapped then p₁ else p₂
  have hq₁_dist : ∀ M : Matrix (Fin n) (Fin k) ℝ,
      distanceMatrix N M q₁.1 q₁.2 = N (M i - M j) := fun M ↦ by
    change distanceMatrix N M (if swapped then p₂ else p₁).1 (if swapped then p₂ else p₁).2 = _
    rw [h_eq_ij]; dsimp [ordPair]; split_ifs
    · change distanceMatrix N M i j = N (M i - M j)
      rw [distanceMatrix_comm N M i j, distanceMatrix_apply]
    · change distanceMatrix N M j i = N (M i - M j); rw [distanceMatrix_apply]
  let v : Fin k → ℝ := if W i - W j ≠ 0 then W i - W j else Pi.single ⟨0, hk⟩ (1 : ℝ)
  have hv_ne : v ≠ 0 := by
    by_cases hdiff : W i - W j = 0
    · intro h0; have := congrFun h0 ⟨0, hk⟩; simp [v, hdiff] at this
    · intro h0; simp [v, hdiff] at h0
  have hNv_pos : 0 < N v := IsRowNorm.pos_of_ne_zero (N := N) hv_ne
  let u : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun r l ↦ if r = i then v l else 0
  have hu_row : ∀ r : Fin n, u r = if r = i then v else 0 := fun r ↦ by
    ext l; by_cases hr : r = i <;> simp [u, hr]
  have hshift_q₁ : ∀ t : ℝ, 0 < t →
      distanceMatrix N (W + t • u) q₁.1 q₁.2 = distanceMatrix N W q₁.1 q₁.2 + t * N v := by
    intro t ht; rw [hq₁_dist (W + t • u), hq₁_dist W]
    have hrow_diff : (W + t • u) i - (W + t • u) j = (W i - W j) + t • v := by
      ext l; simp [hu_row, hji]; ring
    rw [hrow_diff]; by_cases hdiff : W i - W j = 0
    · have hv : v = Pi.single ⟨0, hk⟩ (1 : ℝ) := by simp [v, hdiff]
      rw [hdiff, hv, zero_add, IsRowNorm.map_smul (N := N), abs_of_pos ht, apply_zero' N, zero_add]
    · have hv : v = W i - W j := by simp [v, hdiff]
      have hsmul : (W i - W j) + t • v = (1 + t) • (W i - W j) := by rw [hv, add_smul, one_smul]
      rw [hsmul, IsRowNorm.map_smul (N := N), abs_of_pos (by linarith), hv]; ring
  have hshift_q₂ : ∀ t : ℝ,
      distanceMatrix N (W + t • u) q₂.1 q₂.2 = distanceMatrix N W q₂.1 q₂.2 := fun t ↦ by
    simp only [distanceMatrix_apply]; congr 1; ext l
    simp only [Pi.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hu_row q₂.2, hu_row q₂.1, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hni2,
      ite_eq_right_iff.mpr fun h ↦ absurd h.symm hni1]
    simp only [Pi.zero_apply, mul_zero, add_zero]
  let c₀ : ℝ := flatNorm N u + 1
  have hc₀ : 0 < c₀ := by dsimp [c₀]; linarith [flatNorm_nonneg N u]
  let t₁ : ℝ := δ / (2 * c₀); let t₂ : ℝ := δ / (4 * c₀)
  have ht₁_pos : 0 < t₁ := by positivity
  have ht₂_pos : 0 < t₂ := by positivity
  have ht_ne : t₁ ≠ t₂ := by
    dsimp [t₁, t₂]; intro h; have h1 := congrArg (· * (4 * c₀)) h
    rw [show δ / (2 * c₀) * (4 * c₀) = 2 * δ by field_simp [hc₀.ne']; ring,
      show δ / (4 * c₀) * (4 * c₀) = δ by field_simp [hc₀.ne']] at h1; linarith
  have hne_pair : ∃ t : ℝ, 0 < t ∧ t ≤ δ / (2 * c₀) ∧
      distanceMatrix N (W + t • u) q₁.1 q₁.2 ≠ distanceMatrix N (W + t • u) q₂.1 q₂.2 := by
    by_cases h1 :
        distanceMatrix N (W + t₁ • u) q₁.1 q₁.2 ≠ distanceMatrix N (W + t₁ • u) q₂.1 q₂.2
    · exact ⟨t₁, ht₁_pos, le_rfl, h1⟩
    · push Not at h1
      refine ⟨t₂, ht₂_pos, div_le_div_of_nonneg_left hδ.le (by positivity) (by linarith),
        fun h2 ↦ ?_⟩
      rw [hshift_q₁ t₁ ht₁_pos, hshift_q₂ t₁] at h1; rw [hshift_q₁ t₂ ht₂_pos, hshift_q₂ t₂] at h2
      exact ht_ne (mul_right_cancel₀ hNv_pos.ne' (by linarith))
  obtain ⟨t, ht_pos, ht_le, hsep_t⟩ := hne_pair
  let W' := W + t • u
  have hW'_dist : flatNorm N (W' - W) ≤ δ / 2 := by
    rw [show W' - W = t • u from add_sub_cancel_left W (t • u), flatNorm_smul N t u,
      abs_of_pos ht_pos]
    calc t * flatNorm N u ≤ (δ / (2 * c₀)) * c₀ :=
          mul_le_mul ht_le (by dsimp [c₀]; linarith) (flatNorm_nonneg N u) (by positivity)
      _ = δ / 2 := by field_simp [hc₀.ne']
  let Δ : ℝ := |distanceMatrix N W' q₁.1 q₁.2 - distanceMatrix N W' q₂.1 q₂.2|
  have hΔ_pos : 0 < Δ := abs_pos.mpr (sub_ne_zero.mpr hsep_t)
  let δ' : ℝ := min (δ / 2) (Δ / (2 * K + 1))
  refine ⟨W', δ', lt_min (by positivity) (by positivity),
    by linarith [min_le_left (δ / 2) (Δ / (2 * K + 1))], fun W'' hW'' heq_p ↦ ?_⟩
  have heq_q : distanceMatrix N W'' q₁.1 q₁.2 = distanceMatrix N W'' q₂.1 q₂.2 := by
    dsimp [q₁, q₂]; split_ifs <;> [exact heq_p.symm; exact heq_p]
  have hd_diff : ∀ a b : Fin n,
      |distanceMatrix N W'' a b - distanceMatrix N W' a b| ≤ K * flatNorm N (W'' - W') := by
    intro a b; simp only [distanceMatrix_apply]
    have hdiff : (W'' b - W'' a) - (W' b - W' a) = (W'' - W') b - (W'' - W') a := by
      ext l; simp; ring
    exact (abs_sub_apply_le N _ _).trans (hdiff ▸ hK_bound (W'' - W') a b)
  have hKδ' : K * flatNorm N (W'' - W') < Δ / 2 := by
    have h1 : flatNorm N (W'' - W') < Δ / (2 * K + 1) := hW''.trans_le (min_le_right _ _)
    have h2 : K * flatNorm N (W'' - W') < K * (Δ / (2 * K + 1)) := mul_lt_mul_of_pos_left h1 hK
    have hprod : K * (Δ / (2 * K + 1)) * (2 * (2 * K + 1)) < (Δ / 2) * (2 * (2 * K + 1)) := by
      rw [show K * (Δ / (2 * K + 1)) * (2 * (2 * K + 1)) = 2 * K * Δ by field_simp,
        show (Δ / 2) * (2 * (2 * K + 1)) = (2 * K + 1) * Δ by field_simp]; nlinarith
    exact h2.trans (lt_of_mul_lt_mul_right hprod (by positivity))
  have htri : Δ ≤ |distanceMatrix N W'' q₁.1 q₁.2 - distanceMatrix N W' q₁.1 q₁.2| +
      |distanceMatrix N W'' q₂.1 q₂.2 - distanceMatrix N W' q₂.1 q₂.2| := by
    dsimp [Δ]; calc |distanceMatrix N W' q₁.1 q₁.2 - distanceMatrix N W' q₂.1 q₂.2|
        ≤ |distanceMatrix N W' q₁.1 q₁.2 - distanceMatrix N W'' q₁.1 q₁.2| +
            |distanceMatrix N W'' q₁.1 q₁.2 - distanceMatrix N W' q₂.1 q₂.2| := abs_sub_le _ _ _
      _ = |distanceMatrix N W'' q₁.1 q₁.2 - distanceMatrix N W' q₁.1 q₁.2| +
            |distanceMatrix N W'' q₂.1 q₂.2 - distanceMatrix N W' q₂.1 q₂.2| := by
          rw [abs_sub_comm (distanceMatrix N W' q₁.1 q₁.2), heq_q]
  linarith [hd_diff q₁.1 q₁.2, hd_diff q₂.1 q₂.2]

private lemma separate_pair_list (N : RowFunctional) [IsRowNorm N] {n k : ℕ} (hk : 1 ≤ k)
    (K : ℝ) (hK : 0 < K)
    (hK_bound : ∀ (M : Matrix (Fin n) (Fin k) ℝ) (a b : Fin n),
      N (M b - M a) ≤ K * flatNorm N M)
    (L : List ((Fin n × Fin n) × (Fin n × Fin n)))
    (hL : ∀ pair ∈ L, pair.1.1 < pair.1.2 ∧ pair.2.1 < pair.2.2 ∧ pair.1 ≠ pair.2) :
    ∀ (W : Matrix (Fin n) (Fin k) ℝ) {δ : ℝ}, 0 < δ →
      ∃ (W' : Matrix (Fin n) (Fin k) ℝ) (δ' : ℝ),
        0 < δ' ∧ flatNorm N (W' - W) + δ' ≤ δ ∧
        ∀ pair ∈ L, ∀ W'' : Matrix (Fin n) (Fin k) ℝ, flatNorm N (W'' - W') < δ' →
          distanceMatrix N W'' pair.1.1 pair.1.2 ≠ distanceMatrix N W'' pair.2.1 pair.2.2 := by
  induction L with
  | nil => intro W δ hδ; exact ⟨W, δ, hδ, by simp [flatNorm_zero N], by simp⟩
  | cons pair tl ih =>
    intro W δ hδ; obtain ⟨hp₁, hp₂, hne⟩ := hL pair (by simp)
    obtain ⟨W₁, δ₁, hδ₁, _, hsep₁⟩ := separate_pair_in_ball N hk K hK hK_bound hp₁ hp₂ hne W hδ
    obtain ⟨W₂, δ₂, hδ₂, _, hsep₂⟩ := ih (fun p hp ↦ hL p (by simp [hp])) W₁ hδ₁
    refine ⟨W₂, δ₂, hδ₂, by linarith [flatNorm_sub_le N W₂ W₁ W], fun q hq W'' hW'' ↦ ?_⟩
    simp only [List.mem_cons] at hq; rcases hq with rfl | hq
    · exact hsep₁ W'' (by linarith [flatNorm_sub_le N W'' W₂ W₁])
    · exact hsep₂ q hq W'' hW''

/-- The set of `n × k` real matrices `X` with `nearCount N X > n` has empty interior with respect
to the row norm `N`: inside every open `N`-ball of radius `r > 0` around any matrix `Z`, there is
a matrix `W` with `nearCount N W = n`. -/
theorem exists_nearCount_eq_in_ball (N : RowFunctional) [IsRowNorm N] {n k : ℕ}
    (hn : 1 < n) (hk : 1 ≤ k) (Z : Matrix (Fin n) (Fin k) ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ W : Matrix (Fin n) (Fin k) ℝ,
      N (fun idx : Fin (n * k) ↦
        (W - Z) (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2) < r ∧
      nearCount N W = n := by
  obtain ⟨K, hK, hK_bound⟩ := exists_rowDiff_le_flatNorm N n k
  let pairsFinset : Finset ((Fin n × Fin n) × (Fin n × Fin n)) :=
    Finset.univ.filter fun pair ↦ pair.1.1 < pair.1.2 ∧ pair.2.1 < pair.2.2 ∧ pair.1 ≠ pair.2
  obtain ⟨W, δ, hδ, _, hsep⟩ := separate_pair_list N hk K hK hK_bound pairsFinset.toList
    (fun pair hp ↦ (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).2) Z (half_pos hr)
  refine ⟨W, ?_, ?_⟩
  · change flatNorm N (W - Z) < r; linarith
  · rw [nearCount_def]
    have hcard_eq : ∀ i : Fin n, (nearSet N W i).card = 1 := fun i ↦ by
      refine le_antisymm (Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦ ?_)
        (one_le_card_nearSet N hn W i)
      obtain ⟨hj₁i, hmin₁⟩ := mem_nearSet_iff.mp hj₁
      obtain ⟨hj₂i, hmin₂⟩ := mem_nearSet_iff.mp hj₂
      have hd_eq : distanceMatrix N W i j₁ = distanceMatrix N W i j₂ :=
        le_antisymm (hmin₁ j₂ hj₂i) (hmin₂ j₁ hj₁i)
      have hp_dist : ∀ j : Fin n,
          distanceMatrix N W (ordPair i j).1 (ordPair i j).2 = distanceMatrix N W i j := fun j ↦ by
        dsimp [ordPair]; split_ifs <;> [rfl; exact distanceMatrix_comm N W j i]
      have hp_eq : ordPair i j₁ = ordPair i j₂ := by
        by_contra hp_ne
        have hmem : (ordPair i j₁, ordPair i j₂) ∈ pairsFinset.toList := by
          rw [Finset.mem_toList, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, ordPair_lt hj₁i.symm, ordPair_lt hj₂i.symm, hp_ne⟩
        exact hsep _ hmem W (by simpa [flatNorm_zero N] using hδ)
          ((hp_dist j₁).trans (hd_eq.trans (hp_dist j₂).symm))
      exact (ordPair_eq_iff hj₁i hj₂i).mp hp_eq
    simp [hcard_eq]

/-! ### Robustness `ROB⁺` and `ROB⁻` bounds & range discretization -/

/-- Column-addition robustness `robPlus F X X'` is always nonnegative. -/
theorem robPlus_nonneg (F : RowFunctional) {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    (X' : Matrix (Fin n) (Fin (k + 1)) ℝ) : 0 ≤ robPlus F X X' := by
  rw [robPlus_def]; positivity

/-- When `1 < n`, column-addition robustness `robPlus F X X'` never exceeds `1`. -/
theorem robPlus_le_one (F : RowFunctional) {n k : ℕ} (hn : 1 < n)
    (X : Matrix (Fin n) (Fin k) ℝ) (X' : Matrix (Fin n) (Fin (k + 1)) ℝ) :
    robPlus F X X' ≤ 1 := by
  rw [robPlus_def]
  have hden : 0 < (nearCount F X : ℝ) := by
    exact_mod_cast (zero_lt_one.trans hn).trans_le (le_nearCount F hn X)
  rw [nearCount_def] at hden ⊢; refine div_le_one_of_le₀ ?_ hden.le
  exact_mod_cast Finset.sum_le_sum fun i _ ↦ Finset.card_le_card Finset.inter_subset_left

/-- When `1 < n`, `robPlus F X X' < 1` holds if and only if some row loses at least one nearest
neighbor upon passing from `X` to `X'`. -/
theorem robPlus_lt_one_iff (F : RowFunctional) {n k : ℕ} (hn : 1 < n)
    (X : Matrix (Fin n) (Fin k) ℝ) (X' : Matrix (Fin n) (Fin (k + 1)) ℝ) :
    robPlus F X X' < 1 ↔
      ∃ i : Fin n, (nearSet F X i ∩ nearSet F X' i).card < (nearSet F X i).card := by
  rw [robPlus_def]
  have hden : 0 < (nearCount F X : ℝ) := by
    exact_mod_cast (zero_lt_one.trans hn).trans_le (le_nearCount F hn X)
  rw [nearCount_def] at hden ⊢; rw [div_lt_one hden]; norm_cast
  refine ⟨fun hlt ↦ ?_, fun ⟨i, hi⟩ ↦ Finset.sum_lt_sum
    (fun j _ ↦ Finset.card_le_card Finset.inter_subset_left) ⟨i, Finset.mem_univ i, hi⟩⟩
  by_contra hall; push Not at hall; exact hlt.not_ge (Finset.sum_le_sum fun i _ ↦ hall i)

/-- Adjoining a constant final column leaves all nearest-neighbor sets unchanged for a zero-drop
invariant row norm `N`, yielding `robPlus N X (appendSingleCol X (fun _ ↦ c)) = 1`. -/
theorem robPlus_appendSingleCol_const (N : RowFunctional) [IsRowNorm N] [IsZeroDropInvariant N]
    {n k : ℕ} (hn : 1 < n) (X : Matrix (Fin n) (Fin k) ℝ) (c : ℝ) :
    robPlus N X (appendSingleCol X (fun _ ↦ c)) = 1 := by
  have hd := IsRowNorm.distanceMatrix_appendSingleCol_const N X c
  rw [robPlus_def]
  have hinter : ∀ i : Fin n,
      nearSet N X i ∩ nearSet N (appendSingleCol X (fun _ ↦ c)) i = nearSet N X i := fun i ↦ by
    rw [nearSet_congr_distanceMatrix hd, Finset.inter_self]
  simp only [hinter, ← nearCount_def]
  exact div_self (by exact_mod_cast ((zero_lt_one.trans hn).trans_le (le_nearCount N hn X)).ne')

/-- For `1 < n`, every value of `robPlus F X X'` belongs to the finite rational grid
`{m / nearCount F X | m ≤ nearCount F X}`. -/
theorem robPlus_mem_grid (F : RowFunctional) {n k : ℕ} (hn : 1 < n)
    (X : Matrix (Fin n) (Fin k) ℝ) (X' : Matrix (Fin n) (Fin (k + 1)) ℝ) :
    robPlus F X X' ∈
      {q : ℝ | ∃ m ≤ nearCount F X, q = (m : ℝ) / (nearCount F X : ℝ)} := by
  have _ := hn
  refine ⟨∑ i : Fin n, (nearSet F X i ∩ nearSet F X' i).card, ?_, robPlus_def F X X'⟩
  rw [nearCount_def]; exact Finset.sum_le_sum fun i _ ↦ Finset.card_le_card Finset.inter_subset_left

private noncomputable def robPlusGrid (F : RowFunctional) {n k : ℕ}
    (X : Matrix (Fin n) (Fin k) ℝ) : Finset ℝ :=
  (Finset.Iic (nearCount F X)).image (fun m : ℕ ↦ (m : ℝ) / (nearCount F X : ℝ))

private lemma robPlus_mem_robPlusGrid (F : RowFunctional) {n k : ℕ} (hn : 1 < n)
    (X : Matrix (Fin n) (Fin k) ℝ) (X' : Matrix (Fin n) (Fin (k + 1)) ℝ) :
    robPlus F X X' ∈ robPlusGrid F X := by
  obtain ⟨m, hm, hq⟩ := robPlus_mem_grid F hn X X'
  exact Finset.mem_image.mpr ⟨m, Finset.mem_Iic.mpr hm, hq.symm⟩

/-- Any filter limit of `robPlus F X (X' r)` along one-column extensions `X' r` belongs to the
finite grid `{m / nearCount F X | m ≤ nearCount F X}`. -/
theorem robPlus_tendsto_mem_grid (F : RowFunctional) {n k : ℕ} (hn : 1 < n)
    (X : Matrix (Fin n) (Fin k) ℝ) {α : Type*} {l : Filter α} [l.NeBot]
    (X' : α → Matrix (Fin n) (Fin (k + 1)) ℝ) {L : ℝ}
    (hL : Filter.Tendsto (fun r ↦ robPlus F X (X' r)) l (nhds L)) :
    L ∈ {q : ℝ | ∃ m ≤ nearCount F X, q = (m : ℝ) / (nearCount F X : ℝ)} := by
  have hmem : L ∈ (robPlusGrid F X : Set ℝ) :=
    (robPlusGrid F X).finite_toSet.isClosed.mem_of_tendsto hL
      (Filter.Eventually.of_forall fun r ↦ robPlus_mem_robPlusGrid F hn X (X' r))
  obtain ⟨m, hm, hq⟩ := Finset.mem_image.mp hmem; exact ⟨m, Finset.mem_Iic.mp hm, hq.symm⟩

/-- Any converging family `r ↦ robPlus F X (X' r)` along a filter `l` is eventually constant
equal to its limit `L`. -/
theorem robPlus_eventually_const_of_tendsto (F : RowFunctional) {n k : ℕ} (hn : 1 < n)
    (X : Matrix (Fin n) (Fin k) ℝ) {α : Type*} {l : Filter α}
    (X' : α → Matrix (Fin n) (Fin (k + 1)) ℝ) {L : ℝ}
    (hL : Filter.Tendsto (fun r ↦ robPlus F X (X' r)) l (nhds L)) :
    ∀ᶠ r in l, robPlus F X (X' r) = L := by
  let G' : Finset ℝ := (robPlusGrid F X).erase L
  have hev : ∀ᶠ r in l, robPlus F X (X' r) ∉ (G' : Set ℝ) :=
    hL.eventually ((isOpen_compl_iff.mpr G'.finite_toSet.isClosed).mem_nhds (by simp [G']))
  filter_upwards [hev] with r hr
  have hgrid := robPlus_mem_robPlusGrid F hn X (X' r)
  by_contra hne; exact hr (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne, hgrid⟩))

/-- Column-removal robustness `robMinus F X` is always nonnegative. -/
theorem robMinus_nonneg (F : RowFunctional) {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) :
    0 ≤ robMinus F X := by
  rw [robMinus_def, sub_nonneg]
  by_cases hnk : n * k = 0
  · simp [hnk]
  · have hden : 0 < ((n * k : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hnk
    refine (div_le_one hden).mpr ?_
    have hsum : ∑ j : Fin k, robMinusRowChanges F X j ≤ n * k := by
      calc ∑ j : Fin k, robMinusRowChanges F X j ≤ ∑ _ : Fin k, n :=
            Finset.sum_le_sum fun j _ ↦ by
              rw [robMinusRowChanges_def]; exact (Finset.card_filter_le _ _).trans_eq (by simp)
        _ = n * k := by simp [Nat.mul_comm]
    exact_mod_cast hsum

/-- Column-removal robustness `robMinus F X` never exceeds `1`. -/
theorem robMinus_le_one (F : RowFunctional) {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) :
    robMinus F X ≤ 1 := by
  rw [robMinus_def]
  have hnonneg :
      0 ≤ ((∑ j : Fin k, robMinusRowChanges F X j : ℕ) : ℝ) / ((n * k : ℕ) : ℝ) := by
    positivity
  linarith

/-- When `1 < n`, `1 < k`, and all rows of `X` are identical, removing any column leaves all
nearest-neighbor sets unchanged, so `robMinus N X = 1`. -/
theorem robMinus_eq_one_of_all_rows_eq (N : RowFunctional) [IsRowNorm N] {n k : ℕ}
    (hn : 1 < n) (hk : 1 < k) (X : Matrix (Fin n) (Fin k) ℝ)
    (hrows : ∀ i j : Fin n, X i = X j) : robMinus N X = 1 := by
  have _ := hn; have _ := hk; rw [robMinus_def]
  have hzero : ∀ j : Fin k, robMinusRowChanges N X j = 0 := fun j ↦ by
    rw [robMinusRowChanges_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ hne; apply hne; refine nearSet_congr_distanceMatrix ?_ i
    ext a b; simp only [distanceMatrix_apply]
    have hab₁ : X b - X a = 0 := sub_eq_zero.mpr (hrows b a)
    have hab₂ : removeCol X j b - removeCol X j a = 0 := by
      ext l; simp [removeCol_apply, hrows b a]
    rw [hab₁, hab₂, apply_zero' N, apply_zero' N]
  simp [hzero]

/-! ### Strict monotonicity of finite $p$-norms, dyadic differences, and main theorem -/

/-- For finite `1 ≤ p < ∞`, `lpRowNorm p` is strictly monotone on coordinatewise nonnegative
vectors whenever at least one coordinate inequality is strict. -/
theorem lpRowNorm_lt_lpRowNorm_of_nonneg {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ⊤) {k : ℕ}
    {w v : Fin k → ℝ} (hw : ∀ l, 0 ≤ w l) (hwv : ∀ l, w l ≤ v l)
    (hlt : ∃ l₀, w l₀ < v l₀) : lpRowNorm p w < lpRowNorm p v := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hpt
  rw [lpRowNorm_of_ne_top_apply hp0, lpRowNorm_of_ne_top_apply hp0]
  refine Real.rpow_lt_rpow (Finset.sum_nonneg fun l _ ↦ Real.rpow_nonneg (abs_nonneg _) _) ?_
    (one_div_pos.mpr hp0)
  obtain ⟨l₀, hl₀⟩ := hlt
  refine Finset.sum_lt_sum (fun l _ ↦ ?_) ⟨l₀, Finset.mem_univ l₀, ?_⟩
  · rw [abs_of_nonneg (hw l), abs_of_nonneg ((hw l).trans (hwv l))]
    exact Real.rpow_le_rpow (hw l) (hwv l) hp0.le
  · rw [abs_of_nonneg (hw l₀), abs_of_nonneg ((hw l₀).trans hl₀.le)]
    exact Real.rpow_lt_rpow (hw l₀) hl₀ hp0

/-- **Erratum counterexample** for `main.tex`, lines 314–316: without assuming coordinatewise
nonnegativity, `w l < v l` does not imply `lpRowNorm p w < lpRowNorm p v`
for any `1 ≤ p ≤ ∞` (witnessed by `w = ![-2]` and `v = ![-1]`). -/
theorem lpRowNorm_strict_mono_counterexample {p : ℝ≥0∞} (hp1 : 1 ≤ p) :
    let w : Fin 1 → ℝ := ![-2]
    let v : Fin 1 → ℝ := ![-1]
    (∀ l, w l < v l) ∧ lpRowNorm p v < lpRowNorm p w := by
  intro w v
  have : IsRowNorm (lpRowNorm p) := isRowNorm_lpRowNorm hp1
  have : IsUnitNormalized (lpRowNorm p) := isUnitNormalized_lpRowNorm hp1
  refine ⟨fun l ↦ by fin_cases l; norm_num [w, v], ?_⟩
  rw [apply_fin_one (lpRowNorm p) v, apply_fin_one (lpRowNorm p) w]
  norm_num [w, v]

/-- Symmetric dyadic difference `2^j - 2^i` (for `i < j`) used to break nearest-neighbor ties
along the final column `y i = 2^i - 1`. -/
@[expose] def dyadicDiff {n : ℕ} (i j : Fin n) : ℕ :=
  if i < j then 2 ^ j.val - 2 ^ i.val else if j < i then 2 ^ i.val - 2 ^ j.val else 0

/-- Unfolding lemma for `dyadicDiff`. -/
theorem dyadicDiff_def {n : ℕ} (i j : Fin n) :
    dyadicDiff i j =
      if i < j then 2 ^ j.val - 2 ^ i.val else if j < i then 2 ^ i.val - 2 ^ j.val else 0 := rfl

/-- Evaluation of `dyadicDiff i j` when `i < j`. -/
theorem dyadicDiff_of_lt {n : ℕ} {i j : Fin n} (h : i < j) :
    dyadicDiff i j = 2 ^ j.val - 2 ^ i.val := by
  rw [dyadicDiff_def, ite_eq_left_iff.mpr fun hn ↦ absurd h hn]

/-- `dyadicDiff` vanishes on the diagonal. -/
@[simp, grind =]
theorem dyadicDiff_self {n : ℕ} (i : Fin n) : dyadicDiff i i = 0 := by simp [dyadicDiff_def]

/-- `dyadicDiff` is symmetric. -/
theorem dyadicDiff_comm {n : ℕ} (i j : Fin n) : dyadicDiff i j = dyadicDiff j i := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · simp [dyadicDiff_def, hlt, hlt.not_gt]
  · rfl
  · simp [dyadicDiff_def, hgt, hgt.not_gt]

/-- `dyadicDiff i j` is strictly positive if and only if `i ≠ j`. -/
theorem dyadicDiff_pos_iff {n : ℕ} {i j : Fin n} : 0 < dyadicDiff i j ↔ i ≠ j := by
  rw [dyadicDiff_def]; split_ifs with h1 h2
  · exact ⟨fun _ ↦ h1.ne, fun _ ↦ Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by norm_num) h1)⟩
  · exact ⟨fun _ ↦ h2.ne', fun _ ↦ Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by norm_num) h2)⟩
  · exact ⟨fun h ↦ by simp at h, fun hne ↦ absurd (le_antisymm (not_lt.mp h2) (not_lt.mp h1)) hne⟩

private lemma two_pow_lt_sub_of_lt {a b c d : ℕ} (hab : a < b) (hcd : c < d) (hbd : b < d) :
    2 ^ b - 2 ^ a < 2 ^ d - 2 ^ c := by
  have h1 : 2 ^ c ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ b ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hd : 2 ^ d = 2 * 2 ^ (d - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ d), pow_succ']
  have ha : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by norm_num) hab
  have hapos : 0 < 2 ^ a := Nat.two_pow_pos a; omega

private lemma two_pow_sub_eq_imp_eq {a b c d : ℕ} (hab : a < b) (hcd : c < d)
    (heq : 2 ^ b - 2 ^ a = 2 ^ d - 2 ^ c) : a = c ∧ b = d := by
  have hbd : b = d := by
    rcases lt_trichotomy b d with hlt | rfl | hgt
    · exact absurd heq (two_pow_lt_sub_of_lt hab hcd hlt).ne
    · rfl
    · exact absurd heq.symm (two_pow_lt_sub_of_lt hcd hab hgt).ne
  subst hbd; have ha_lt : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by norm_num) hab
  have hc_lt : 2 ^ c < 2 ^ b := Nat.pow_lt_pow_right (by norm_num) hcd
  have hpow : 2 ^ a = 2 ^ c := by omega
  exact ⟨Nat.pow_right_injective (by norm_num : 1 < 2) hpow, rfl⟩

/-- The dyadic difference `(i, j) ↦ 2^j - 2^i` is injective on the strict upper triangle
`{(i, j) | i < j}`. -/
theorem dyadicDiff_injOn_lt (n : ℕ) :
    Set.InjOn (fun p : Fin n × Fin n ↦ dyadicDiff p.1 p.2)
      {p : Fin n × Fin n | p.1 < p.2} := by
  intro p₁ hp₁ p₂ hp₂ heq
  change p₁.1 < p₁.2 at hp₁; change p₂.1 < p₂.2 at hp₂; dsimp only at heq
  rw [dyadicDiff_of_lt hp₁, dyadicDiff_of_lt hp₂] at heq
  obtain ⟨h1, h2⟩ := two_pow_sub_eq_imp_eq hp₁ hp₂ heq
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

/-- For every fixed row `i : Fin n`, the map `j ↦ dyadicDiff i j` is injective on `Fin n`. -/
theorem dyadicDiff_row_injective {n : ℕ} (i : Fin n) :
    Function.Injective (fun j : Fin n ↦ dyadicDiff i j) := by
  intro j₁ j₂ heq; dsimp only at heq
  by_cases hj₁ : j₁ = i
  · subst hj₁; rw [dyadicDiff_self, eq_comm] at heq
    by_contra hj₂; exact (dyadicDiff_pos_iff.mpr hj₂).ne' heq
  · by_cases hj₂ : j₂ = i
    · subst hj₂; rw [dyadicDiff_self] at heq
      exact absurd heq (dyadicDiff_pos_iff.mpr (Ne.symm hj₁)).ne'
    · have hp_eq : ∀ j : Fin n, dyadicDiff (ordPair i j).1 (ordPair i j).2 = dyadicDiff i j :=
        fun j ↦ by dsimp [ordPair]; split_ifs <;> [rfl; exact dyadicDiff_comm j i]
      exact (ordPair_eq_iff hj₁ hj₂).mp <|
        dyadicDiff_injOn_lt n (ordPair_lt (Ne.symm hj₁)) (ordPair_lt (Ne.symm hj₂))
          ((hp_eq j₁).trans (heq.trans (hp_eq j₂).symm))

private lemma abs_dyadicVec_sub {n : ℕ} (i j : Fin n) :
    |((2 : ℝ) ^ j.val - 1) - ((2 : ℝ) ^ i.val - 1)| = (dyadicDiff i j : ℝ) := by
  rw [show ((2 : ℝ) ^ j.val - 1) - ((2 : ℝ) ^ i.val - 1) =
    (2 : ℝ) ^ j.val - (2 : ℝ) ^ i.val by ring, dyadicDiff_def]
  split_ifs with h1 h2
  · rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_right₀ (by norm_num) h1.le)),
      Nat.cast_sub (Nat.pow_le_pow_right (by norm_num) h1.le)]; simp
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_right₀ (by norm_num) h2.le)),
      Nat.cast_sub (Nat.pow_le_pow_right (by norm_num) h2.le)]; simp
  · have heq : i = j := le_antisymm (not_lt.mp h2) (not_lt.mp h1); subst heq; simp

private lemma abs_smul_dyadicVec_sub {n : ℕ} {t : ℝ} (ht : 0 < t) (i j : Fin n) :
    |t * ((2 : ℝ) ^ j.val - 1) - t * ((2 : ℝ) ^ i.val - 1)| = t * (dyadicDiff i j : ℝ) := by
  rw [show t * ((2 : ℝ) ^ j.val - 1) - t * ((2 : ℝ) ^ i.val - 1) =
    t * (((2 : ℝ) ^ j.val - 1) - ((2 : ℝ) ^ i.val - 1)) by ring,
    abs_mul, abs_of_pos ht, abs_dyadicVec_sub]

private lemma dist_appendSingleCol_dyadic_top {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    {t : ℝ} (ht : 0 < t) (i j : Fin n) :
    distanceMatrix (lpRowNorm ⊤)
        (appendSingleCol X (t • fun r : Fin n ↦ (2 : ℝ) ^ r.val - 1)) i j =
      max (distanceMatrix (lpRowNorm ⊤) X i j) (t * (dyadicDiff i j : ℝ)) := by
  simp only [distanceMatrix_apply, lpRowNorm_top_apply]
  let X' := appendSingleCol X (t • fun r : Fin n ↦ (2 : ℝ) ^ r.val - 1)
  have hlast : |(X' j - X' i) (Fin.last k)| = t * (dyadicDiff i j : ℝ) := by
    simp only [X', Pi.sub_apply, appendSingleCol_last, Pi.smul_apply, smul_eq_mul]
    exact abs_smul_dyadicVec_sub ht i j
  have : Nonempty (Fin (k + 1)) := ⟨Fin.last k⟩
  refine le_antisymm ?_ (max_le ?_ ?_)
  · refine ciSup_le fun l ↦ Fin.lastCases (by rw [hlast]; exact le_max_right _ _) (fun r ↦ ?_) l
    have : Nonempty (Fin k) := ⟨r⟩
    rw [show |(X' j - X' i) r.castSucc| = |(X j - X i) r| by
      simp only [X', Pi.sub_apply, appendSingleCol_castSucc]]
    exact (le_ciSup (Finite.bddAbove_range fun l' : Fin k ↦ |(X j - X i) l'|) r).trans
      (le_max_left _ _)
  · by_cases hk : Nonempty (Fin k)
    · refine ciSup_le fun r ↦ ?_
      rw [show |(X j - X i) r| = |(X' j - X' i) r.castSucc| by
        simp only [X', Pi.sub_apply, appendSingleCol_castSucc]]
      exact le_ciSup (Finite.bddAbove_range fun l : Fin (k + 1) ↦ |(X' j - X' i) l|) r.castSucc
    · rw [not_nonempty_iff] at hk; rw [Real.iSup_of_isEmpty]
      exact Real.iSup_nonneg fun _ ↦ abs_nonneg _
  · rw [← hlast]
    exact le_ciSup (Finite.bddAbove_range fun l : Fin (k + 1) ↦ |(X' j - X' i) l|) (Fin.last k)

private lemma dist_appendSingleCol_dyadic_finite {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ⊤)
    {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) {t : ℝ} (ht : 0 < t) (i j : Fin n) :
    distanceMatrix (lpRowNorm p)
        (appendSingleCol X (t • fun r : Fin n ↦ (2 : ℝ) ^ r.val - 1)) i j =
      ((distanceMatrix (lpRowNorm p) X i j) ^ p.toReal +
        (t * (dyadicDiff i j : ℝ)) ^ p.toReal) ^ (1 / p.toReal) := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hpt
  simp only [distanceMatrix_apply, lpRowNorm_of_ne_top_apply hp0]
  have hsum : ∑ l : Fin (k + 1),
        |(appendSingleCol X (t • fun r : Fin n ↦ (2 : ℝ) ^ r.val - 1) j -
          appendSingleCol X (t • fun r : Fin n ↦ (2 : ℝ) ^ r.val - 1) i) l| ^ p.toReal =
      (∑ r : Fin k, |(X j - X i) r| ^ p.toReal) + (t * (dyadicDiff i j : ℝ)) ^ p.toReal := by
    rw [Fin.sum_univ_castSucc]
    simp only [Pi.sub_apply, appendSingleCol_castSucc, appendSingleCol_last, Pi.smul_apply,
      smul_eq_mul, abs_smul_dyadicVec_sub ht i j]
  have hpow : ((∑ r : Fin k, |(X j - X i) r| ^ p.toReal) ^ (1 / p.toReal)) ^ p.toReal =
      ∑ r : Fin k, |(X j - X i) r| ^ p.toReal := by
    rw [← Real.rpow_mul (Finset.sum_nonneg fun r _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      one_div_mul_cancel hp0.ne', Real.rpow_one]
  rw [hsum, hpow]

private lemma robPlus_le_of_card_nearSet_le_one (F : RowFunctional) {n k : ℕ} (hn : 1 < n)
    (X : Matrix (Fin n) (Fin k) ℝ) (X' : Matrix (Fin n) (Fin (k + 1)) ℝ)
    (hcard : ∀ i : Fin n, (nearSet F X' i).card ≤ 1) :
    robPlus F X X' ≤ (n : ℝ) / (nearCount F X : ℝ) := by
  rw [robPlus_def]
  have hden : 0 < (nearCount F X : ℝ) := by
    exact_mod_cast (zero_lt_one.trans hn).trans_le (le_nearCount F hn X)
  refine div_le_div_of_nonneg_right ?_ hden.le
  have hsum : ∑ i : Fin n, (nearSet F X i ∩ nearSet F X' i).card ≤ n := by
    calc ∑ i : Fin n, (nearSet F X i ∩ nearSet F X' i).card ≤ ∑ _ : Fin n, 1 :=
          Finset.sum_le_sum fun i _ ↦
            (Finset.card_le_card Finset.inter_subset_right).trans (hcard i)
      _ = n := by simp
  exact_mod_cast hsum

/-- Main robustness theorem (`arXiv:2411.12082v1`): for every `1 ≤ p ≤ ∞` and every `n × k` real
matrix `X` (`1 < n`), there exists a one-column extension `X'` of `X` satisfying
`robPlus (lpRowNorm p) X X' ≤ n / nearCount (lpRowNorm p) X`. -/
theorem exists_oneColExt_robPlus_le (p : ℝ≥0∞) (hp : 1 ≤ p) {n k : ℕ} (hn : 1 < n)
    (X : Matrix (Fin n) (Fin k) ℝ) :
    ∃ X' : Matrix (Fin n) (Fin (k + 1)) ℝ,
      IsOneColExt X X' ∧
      robPlus (lpRowNorm p) X X' ≤ (n : ℝ) / (nearCount (lpRowNorm p) X : ℝ) := by
  have : IsRowNorm (lpRowNorm p) := isRowNorm_lpRowNorm hp
  let y : Fin n → ℝ := fun r ↦ (2 : ℝ) ^ r.val - 1
  rcases eq_or_ne p ⊤ with rfl | hpt
  · let M : ℝ := ∑ i : Fin n, ∑ j : Fin n, distanceMatrix (lpRowNorm ⊤) X i j
    have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      distanceMatrix_nonneg (lpRowNorm ⊤) X i j
    let t : ℝ := M + 1; have ht : 0 < t := by linarith
    refine ⟨appendSingleCol X (t • y), isOneColExt_appendSingleCol X (t • y),
      robPlus_le_of_card_nearSet_le_one (lpRowNorm ⊤) hn X _ fun i ↦ ?_⟩
    refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦ ?_
    obtain ⟨hj₁i, hmin₁⟩ := mem_nearSet_iff.mp hj₁
    obtain ⟨hj₂i, hmin₂⟩ := mem_nearSet_iff.mp hj₂
    have hdist_eq : distanceMatrix (lpRowNorm ⊤) (appendSingleCol X (t • y)) i j₁ =
        distanceMatrix (lpRowNorm ⊤) (appendSingleCol X (t • y)) i j₂ :=
      le_antisymm (hmin₁ j₂ hj₂i) (hmin₂ j₁ hj₁i)
    have hval : ∀ j : Fin n, j ≠ i →
        distanceMatrix (lpRowNorm ⊤) (appendSingleCol X (t • y)) i j =
          t * (dyadicDiff i j : ℝ) := fun j hji ↦ by
      rw [dist_appendSingleCol_dyadic_top X ht i j, max_eq_right_iff]
      have hd_le : distanceMatrix (lpRowNorm ⊤) X i j ≤ M :=
        (Finset.single_le_sum (fun m _ ↦ distanceMatrix_nonneg (lpRowNorm ⊤) X i m)
          (Finset.mem_univ j)).trans (Finset.single_le_sum
            (fun r _ ↦ Finset.sum_nonneg fun m _ ↦ distanceMatrix_nonneg (lpRowNorm ⊤) X r m)
            (Finset.mem_univ i))
      have hdy : (1 : ℝ) ≤ (dyadicDiff i j : ℝ) := by
        exact_mod_cast dyadicDiff_pos_iff.mpr hji.symm
      nlinarith
    rw [hval j₁ hj₁i, hval j₂ hj₂i] at hdist_eq
    exact dyadicDiff_row_injective i (by exact_mod_cast mul_left_cancel₀ ht.ne' hdist_eq)
  · have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hpt
    choose jstar hjstar_mem hjstar_min using fun i ↦
      Finset.exists_min_image (nearSet (lpRowNorm p) X i) (fun j ↦ dyadicDiff i j)
        (nearSet_nonempty (lpRowNorm p) hn X i)
    let nonNearPairs : Finset (Fin n × Fin n) :=
      Finset.univ.filter fun q : Fin n × Fin n ↦ q.2 ≠ q.1 ∧ q.2 ∉ nearSet (lpRowNorm p) X q.1
    have hex_s : ∀ q ∈ nonNearPairs, ∃ s : ℝ, 0 < s ∧ ∀ t : ℝ, 0 < t → t < s →
        distanceMatrix (lpRowNorm p) (appendSingleCol X (t • y)) q.1 (jstar q.1) <
          distanceMatrix (lpRowNorm p) (appendSingleCol X (t • y)) q.1 q.2 := by
      intro q hq; obtain ⟨_, hq21, hq2_not_mem⟩ := Finset.mem_filter.mp hq
      obtain ⟨_, hj_min⟩ := mem_nearSet_iff.mp (hjstar_mem q.1)
      have hstrict : distanceMatrix (lpRowNorm p) X q.1 (jstar q.1) <
          distanceMatrix (lpRowNorm p) X q.1 q.2 :=
        lt_of_le_of_ne (hj_min q.2 hq21) fun heq ↦
          hq2_not_mem (mem_nearSet_iff.mpr ⟨hq21, fun m hm ↦ heq ▸ hj_min m hm⟩)
      let f : Fin n → ℝ → ℝ := fun j t ↦
        ((distanceMatrix (lpRowNorm p) X q.1 j) ^ p.toReal +
          (t * (dyadicDiff q.1 j : ℝ)) ^ p.toReal) ^ (1 / p.toReal)
      have hf_cont : ∀ j : Fin n, Continuous (f j) := fun j ↦
        Continuous.rpow_const (continuous_const.add
          (Continuous.rpow_const (continuous_id.mul continuous_const) fun _ ↦ Or.inr hp0.le))
          fun _ ↦ Or.inr (one_div_nonneg.mpr hp0.le)
      have hf_zero : ∀ j : Fin n, f j 0 = distanceMatrix (lpRowNorm p) X q.1 j := fun j ↦ by
        dsimp [f]; rw [zero_mul, Real.zero_rpow hp0.ne', add_zero,
          ← Real.rpow_mul (distanceMatrix_nonneg (lpRowNorm p) X q.1 j),
          mul_one_div_cancel hp0.ne', Real.rpow_one]
      obtain ⟨s, hs, hball⟩ := Metric.eventually_nhds_iff.mp
        (((hf_cont (jstar q.1)).tendsto 0).eventually_lt ((hf_cont q.2).tendsto 0)
          (by rw [hf_zero, hf_zero]; exact hstrict))
      refine ⟨s, hs, fun t ht_pos ht_lt ↦ ?_⟩
      rw [dist_appendSingleCol_dyadic_finite hp hpt X ht_pos q.1 (jstar q.1),
        dist_appendSingleCol_dyadic_finite hp hpt X ht_pos q.1 q.2]
      exact hball (by simpa [Real.dist_eq, abs_of_pos ht_pos] using ht_lt)
    choose s_of hs_pos hs_lt using hex_s
    let t : ℝ := if hne : nonNearPairs.Nonempty then
      (nonNearPairs.attach.image fun q ↦ s_of q.1 q.2).min' (hne.attach.image _) / 2 else 1
    have ht_pos : 0 < t := by
      dsimp [t]; split_ifs with hne
      · apply half_pos; rw [Finset.lt_min'_iff]; intro x hx
        obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hx; exact hs_pos q.1 q.2
      · exact zero_lt_one
    refine ⟨appendSingleCol X (t • y), isOneColExt_appendSingleCol X (t • y),
      robPlus_le_of_card_nearSet_le_one (lpRowNorm p) hn X _ fun i ↦ ?_⟩
    have hsub : nearSet (lpRowNorm p) (appendSingleCol X (t • y)) i ⊆ {jstar i} := by
      intro m hm; rw [Finset.mem_singleton]; by_contra hmj
      obtain ⟨hmi, hm_min⟩ := mem_nearSet_iff.mp hm
      obtain ⟨hj_ne, hj_min⟩ := mem_nearSet_iff.mp (hjstar_mem i)
      have hlt_m : distanceMatrix (lpRowNorm p) (appendSingleCol X (t • y)) i (jstar i) <
          distanceMatrix (lpRowNorm p) (appendSingleCol X (t • y)) i m := by
        by_cases hm_near : m ∈ nearSet (lpRowNorm p) X i
        · have hd_eq : distanceMatrix (lpRowNorm p) X i (jstar i) =
              distanceMatrix (lpRowNorm p) X i m :=
            le_antisymm (hj_min m hmi) ((mem_nearSet_iff.mp hm_near).2 (jstar i) hj_ne)
          have hdy_lt : (dyadicDiff i (jstar i) : ℝ) < (dyadicDiff i m : ℝ) := by
            exact_mod_cast lt_of_le_of_ne (hjstar_min i m hm_near)
              (fun h ↦ hmj (dyadicDiff_row_injective i h).symm)
          rw [dist_appendSingleCol_dyadic_finite hp hpt X ht_pos i (jstar i),
            dist_appendSingleCol_dyadic_finite hp hpt X ht_pos i m, hd_eq]
          refine Real.rpow_lt_rpow
            (add_nonneg (Real.rpow_nonneg (distanceMatrix_nonneg (lpRowNorm p) X i m) _)
              (Real.rpow_nonneg (mul_nonneg ht_pos.le (Nat.cast_nonneg _)) _))
            (add_lt_add_right (Real.rpow_lt_rpow (mul_nonneg ht_pos.le (Nat.cast_nonneg _))
              (mul_lt_mul_of_pos_left hdy_lt ht_pos) hp0) _) (one_div_pos.mpr hp0)
        · have hq_mem : (i, m) ∈ nonNearPairs :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmi, hm_near⟩
          have hne_pairs : nonNearPairs.Nonempty := ⟨(i, m), hq_mem⟩
          have ht_eq : t = (nonNearPairs.attach.image fun q ↦ s_of q.1 q.2).min'
              (hne_pairs.attach.image _) / 2 := by dsimp [t]; split <;> [rfl; contradiction]
          have ht_lt : t < s_of (i, m) hq_mem := by
            rw [ht_eq]
            have hle : (nonNearPairs.attach.image fun q ↦ s_of q.1 q.2).min'
                (hne_pairs.attach.image _) ≤ s_of (i, m) hq_mem := Finset.min'_le _ _
              (Finset.mem_image.mpr ⟨⟨(i, m), hq_mem⟩, Finset.mem_attach _ _, rfl⟩)
            linarith [hs_pos (i, m) hq_mem]
          exact hs_lt (i, m) hq_mem t ht_pos ht_lt
      exact hlt_m.not_ge (hm_min (jstar i) hj_ne)
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)

end Papers.arxiv_2411_12082
