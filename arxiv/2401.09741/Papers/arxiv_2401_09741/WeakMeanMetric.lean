module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongxuan Yang, Xiaojun Huang, "A note on
   weak mean equicontinuity and strong mean sensitivity", arXiv:2401.09741v1,
   https://arxiv.org/abs/2401.09741. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_09741.Defs
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Basic Properties of the Weak-Mean Pseudometric and Observable Variant

This module establishes the Section 2.1 density bridge and the foundational metric, symmetry,
triangle-inequality, shift-invariance, cardinality-count, and Markov exceedance estimates for
`weakMeanStep`, `upperWeakMeanDist` ($\overline{F}$), `lowerWeakMeanDist` ($\underline{F}$),
`upperFuncWeakMeanDist` ($d_f$), and `lowerFuncWeakMeanDist` ($\underline{d}_f$).

## Main declarations

* `Papers.arxiv_2401_09741.upperAsymptoticDensity_eq_upperNaturalDensity`,
  `hasAsymptoticDensity_iff_lower_eq_upper_asymptotic`,
  `exists_hasAsymptoticDensity_iff_lower_eq_upper_asymptotic`: Section 2.1 equivalence between
  `Dynamics.upperAsymptoticDensity`, `ProbabilityTheory.lowerAsymptoticDensity`, and
  `ProbabilityTheory.HasAsymptoticDensity`.
* `Papers.arxiv_2401_09741.permDistSum_nonneg`, `permDistSum_comm`, `permDistSum_triangle`:
  Lemma 2.1(1)–(2) and Proposition 8.3(1)–(2).
* `Papers.arxiv_2401_09741.upperWeakMeanDist_comm`, `lowerWeakMeanDist_comm`,
  `upperWeakMeanDist_triangle`, `lowerWeakMeanDist_triangle`, `lemma2_1_part2_counterexample`:
  Lemma 2.1(3)–(4) and refutation of the literal $\frac{1}{n-m}$ denominator typo.
* `Papers.arxiv_2401_09741.upperWeakMeanDist_iterate`, `lowerWeakMeanDist_iterate`,
  `hasWeakMeanDist_iterate`: Lemma 2.2.
* `Papers.arxiv_2401_09741.upperFuncWeakMeanDist_comm`, `lowerFuncWeakMeanDist_comm`,
  `upperFuncWeakMeanDist_triangle`, `lowerFuncWeakMeanDist_triangle`,
  `upperFuncWeakMeanDist_iterate`, `lowerFuncWeakMeanDist_iterate`: Propositions 8.3 and 8.4.
* `Papers.arxiv_2401_09741.permExceedCount_mul_le_weakMeanStep`,
  `weakMeanStep_le_diam_mul_permExceedCount`: Markov-type conversion between averages and
  permutation exceedance counts.
* `Papers.arxiv_2401_09741.permHitCount_eq_sub`, `permHitCount_shift_le`: combinatorial
  identity and prefix-shift comparison for hit counts.

## Source correspondence

* Section 2.1 (`main.tex:156–164`).
* Lemma 2.1 (`main.tex:184–220`).
* Lemma 2.2 (`main.tex:221–232`).
* Proposition 8.3 (`main.tex:1424–1462`).
* Proposition 8.4 (`main.tex:1463–1470`).

## Formalization Notes

* Lemma 2.1(2) (`main.tex:200`) prints $\frac{1}{n-m}$ on the left-hand side instead of
  $\frac{1}{n}$; `lemma2_1_part2_counterexample` refutes the literal $\frac{1}{n-m}$ inequality on
  `Bool` under `id` (with $n = 2, m = 1, x = y = \mathrm{false}, z = \mathrm{true}$), and
  `weakMeanStepZero_triangle` proves the intended $\frac{1}{n}$ inequality.
-/

public section

namespace Papers.arxiv_2401_09741

open Filter Topology

/-! ### Section 2.1: Asymptotic Density Bridge -/

section DensityBridge

/-- Equivalence between `Dynamics.upperAsymptoticDensity` and `Dynamics.upperNaturalDensity`. -/
theorem upperAsymptoticDensity_eq_upperNaturalDensity (F : Set ℕ) :
    Dynamics.upperAsymptoticDensity F = Dynamics.upperNaturalDensity F := by
  classical
  rw [Dynamics.upperAsymptoticDensity_eq_limsup_filter,
    ProbabilityTheory.upperNaturalDensity_eq_limsup_natInitialDensity]
  congr 1; funext n
  rw [ProbabilityTheory.natInitialDensity_def,
    ProbabilityTheory.natInitialCount_eq_card_filter]

/-- A subset `F ⊆ ℕ` has asymptotic density `d` iff its lower and upper asymptotic densities both
equal `d` (`main.tex:156–164`). -/
theorem hasAsymptoticDensity_iff_lower_eq_upper_asymptotic {F : Set ℕ} {d : ℝ} :
    ProbabilityTheory.HasAsymptoticDensity F d ↔
      ProbabilityTheory.lowerAsymptoticDensity F = d ∧
        Dynamics.upperAsymptoticDensity F = d := by
  rw [upperAsymptoticDensity_eq_upperNaturalDensity,
    ProbabilityTheory.hasAsymptoticDensity_iff_lower_eq_upper]

/-- A subset `F ⊆ ℕ` admits an asymptotic density iff its lower and upper asymptotic densities
coincide (`main.tex:156–164`). -/
theorem exists_hasAsymptoticDensity_iff_lower_eq_upper_asymptotic (F : Set ℕ) :
    (∃ d : ℝ, ProbabilityTheory.HasAsymptoticDensity F d) ↔
      ProbabilityTheory.lowerAsymptoticDensity F = Dynamics.upperAsymptoticDensity F := by
  rw [upperAsymptoticDensity_eq_upperNaturalDensity,
    ProbabilityTheory.exists_hasAsymptoticDensity_iff_lower_eq_upper]

end DensityBridge

/-! ### Permutation sum symmetries, triangle inequalities, and shift identities -/

section PermDistSum

/-- Nonnegativity of permutation-minimized orbital sums for a nonnegative cost function. -/
lemma permDistSum_nonneg {X : Type*} {c : X → X → ℝ} (hc : ∀ a b, 0 ≤ c a b)
    {n : ℕ} (x y : Fin n → X) : 0 ≤ permDistSum c x y := by
  rw [permDistSum_def, Finset.le_inf'_iff]
  intro σ _
  exact Finset.sum_nonneg fun k _ ↦ hc _ _

/-- Reflexivity upper bound `permDistSum c x x ≤ 0` when `c a a = 0`. -/
lemma permDistSum_self {X : Type*} {c : X → X → ℝ} (hc : ∀ a, c a a = 0)
    {n : ℕ} (x : Fin n → X) : permDistSum c x x ≤ 0 := by
  rw [permDistSum_def]
  refine (Finset.inf'_le _ (Finset.mem_univ (Equiv.refl (Fin n)))).trans_eq ?_
  simp [hc]

/-- Lemma 2.1(1) / Proposition 8.3(1): symmetry of permutation-minimized orbital sums. -/
lemma permDistSum_comm {X : Type*} {c : X → X → ℝ} (hc : ∀ a b, c a b = c b a)
    {n : ℕ} (x y : Fin n → X) : permDistSum c x y = permDistSum c y x := by
  rw [permDistSum_def, permDistSum_def]
  refine le_antisymm ?_ ?_
  · rw [Finset.le_inf'_iff]
    intro σ _
    refine (Finset.inf'_le _ (Finset.mem_univ σ⁻¹)).trans_eq ?_
    exact (Fintype.sum_equiv σ (fun k ↦ c (y k) (x (σ k))) (fun k ↦ c (x k) (y (σ⁻¹ k)))
      fun k ↦ by simp [hc]).symm
  · rw [Finset.le_inf'_iff]
    intro σ _
    refine (Finset.inf'_le _ (Finset.mem_univ σ⁻¹)).trans_eq ?_
    exact (Fintype.sum_equiv σ (fun k ↦ c (x k) (y (σ k))) (fun k ↦ c (y k) (x (σ⁻¹ k)))
      fun k ↦ by simp [hc]).symm

/-- Lemma 2.1(2) / Proposition 8.3(2): triangle inequality for permutation-minimized sums. -/
lemma permDistSum_triangle {X : Type*} {c : X → X → ℝ}
    (hc : ∀ a b d, c a d ≤ c a b + c b d) {n : ℕ} (x y z : Fin n → X) :
    permDistSum c x z ≤ permDistSum c x y + permDistSum c y z := by
  rw [permDistSum_def, permDistSum_def, permDistSum_def]
  obtain ⟨σ₁, _, hσ₁⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun σ : Equiv.Perm (Fin n) ↦ ∑ k : Fin n, c (x k) (y (σ k)))
  obtain ⟨σ₂, _, hσ₂⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun σ : Equiv.Perm (Fin n) ↦ ∑ k : Fin n, c (y k) (z (σ k)))
  rw [hσ₁, hσ₂]
  refine (Finset.inf'_le _ (Finset.mem_univ (σ₁.trans σ₂))).trans ?_
  have hsum : ∑ k : Fin n, c (x k) (z ((σ₁.trans σ₂) k)) ≤
      ∑ k : Fin n, (c (x k) (y (σ₁ k)) + c (y (σ₁ k)) (z (σ₂ (σ₁ k)))) :=
    Finset.sum_le_sum fun k _ ↦ hc _ _ _
  refine hsum.trans_eq ?_
  rw [Finset.sum_add_distrib]
  congr 1
  exact Fintype.sum_equiv σ₁ _ (fun k ↦ c (y k) (z (σ₂ k))) fun _ ↦ rfl

/-- Diameter upper bound on `permDistSum dist x y` in a compact pseudometric space. -/
lemma permDistSum_le_mul_diam {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    (n : ℕ) (x y : Fin n → X) :
    permDistSum dist x y ≤ (n : ℝ) * Metric.diam (Set.univ : Set X) := by
  rw [permDistSum_def]
  refine (Finset.inf'_le _ (Finset.mem_univ (Equiv.refl (Fin n)))).trans ?_
  calc ∑ k : Fin n, dist (x k) (y k)
      ≤ ∑ _ : Fin n, Metric.diam (Set.univ : Set X) :=
        Finset.sum_le_sum fun k _ ↦ Metric.dist_le_diam_of_mem
          (isCompact_univ.isBounded) (Set.mem_univ _) (Set.mem_univ _)
    _ = (n : ℝ) * Metric.diam (Set.univ : Set X) := by simp

private lemma card_filter_add_ge_le {n r : ℕ} :
    (Finset.univ.filter fun i : Fin n ↦ ¬(i.1 + r < n)).card ≤ r := by
  have hsub : Finset.univ.filter (fun i : Fin n ↦ ¬(i.1 + r < n)) ⊆
      (Finset.Ico (n - r) n).attach.map
        ⟨fun k ↦ ⟨k.1, (Finset.mem_Ico.mp k.2).2⟩, fun a b h ↦ by
          ext; exact congrArg Fin.val h⟩ := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Finset.mem_map,
      Finset.mem_attach, Subtype.exists, Finset.mem_Ico] at hi ⊢
    exact ⟨i.1, ⟨Nat.sub_le_of_le_add hi, i.2⟩, Fin.ext rfl⟩
  calc (Finset.univ.filter fun i : Fin n ↦ ¬(i.1 + r < n)).card
      ≤ ((Finset.Ico (n - r) n).attach.map _).card := Finset.card_le_card hsub
    _ = (Finset.Ico (n - r) n).card := by simp
    _ = n - (n - r) := Nat.card_Ico _ _
    _ ≤ r := by omega

private lemma permDistSum_shift_diff_le {X : Type*} {c : X → X → ℝ}
    (hc_nonneg : ∀ a b, 0 ≤ c a b) {M : ℝ} (hc_bd : ∀ a b, c a b ≤ M)
    (T : X → X) (x y : X) (n r s : ℕ) :
    permDistSum c (fun i : Fin n ↦ T^[i.1 + 1] (T^[r] x))
        (fun i : Fin n ↦ T^[i.1 + 1] (T^[s] y)) ≤
      permDistSum c (fun i : Fin n ↦ T^[i.1 + 1] x) (fun i : Fin n ↦ T^[i.1 + 1] y) +
        (r + s : ℝ) * M := by
  have hM : 0 ≤ M := (hc_nonneg x y).trans (hc_bd x y)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : permDistSum c (fun i : Fin 0 ↦ T^[i.1 + 1] x)
        (fun i : Fin 0 ↦ T^[i.1 + 1] y) = 0 := by
      rw [permDistSum_def, le_antisymm_iff]; constructor
      · exact (Finset.inf'_le _ (Finset.mem_univ (Equiv.refl _))).trans_eq (by simp)
      · exact Finset.le_inf' _ _ fun _ _ ↦ by simp
    have h1 : permDistSum c (fun i : Fin 0 ↦ T^[i.1 + 1] (T^[r] x))
        (fun i : Fin 0 ↦ T^[i.1 + 1] (T^[s] y)) = 0 := by
      rw [permDistSum_def, le_antisymm_iff]; constructor
      · exact (Finset.inf'_le _ (Finset.mem_univ (Equiv.refl _))).trans_eq (by simp)
      · exact Finset.le_inf' _ _ fun _ _ ↦ by simp
    rw [h0, h1]
    nlinarith [hM]
  · let _ : NeZero n := ⟨hn.ne'⟩
    let cr : Equiv.Perm (Fin n) := Equiv.addRight ⟨r % n, Nat.mod_lt r hn⟩
    let cs : Equiv.Perm (Fin n) := Equiv.addRight ⟨s % n, Nat.mod_lt s hn⟩
    have hperm_inv : permDistSum c (fun i : Fin n ↦ T^[i.1 + 1] x) (fun i : Fin n ↦ T^[i.1 + 1] y) =
        permDistSum c (fun i : Fin n ↦ T^[(cr i).1 + 1] x)
          (fun i : Fin n ↦ T^[(cs i).1 + 1] y) := by
      rw [permDistSum_def, permDistSum_def]
      refine le_antisymm ?_ ?_
      · rw [Finset.le_inf'_iff]
        intro σ _
        refine (Finset.inf'_le _ (Finset.mem_univ (cr⁻¹.trans (σ.trans cs)))).trans_eq ?_
        exact (Fintype.sum_equiv cr _ _ fun i ↦ by simp [Equiv.trans_apply]).symm
      · rw [Finset.le_inf'_iff]
        intro σ _
        refine (Finset.inf'_le _ (Finset.mem_univ (cr.trans (σ.trans cs⁻¹)))).trans_eq ?_
        exact (Fintype.sum_equiv cr⁻¹ _ _ fun i ↦ by simp [Equiv.trans_apply]).symm
    rw [hperm_inv, permDistSum_def, permDistSum_def]
    obtain ⟨σ, _, hσ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun σ : Equiv.Perm (Fin n) ↦
        ∑ i : Fin n, c (T^[(cr i).1 + 1] x) (T^[(cs (σ i)).1 + 1] y))
    rw [hσ]
    refine (Finset.inf'_le _ (Finset.mem_univ σ)).trans ?_
    have hterm : ∀ i : Fin n,
        c (T^[i.1 + 1] (T^[r] x)) (T^[(σ i).1 + 1] (T^[s] y)) ≤
          c (T^[(cr i).1 + 1] x) (T^[(cs (σ i)).1 + 1] y) +
            (if i.1 + r < n then (0 : ℝ) else M) +
            (if (σ i).1 + s < n then (0 : ℝ) else M) := by
      intro i
      by_cases hi : i.1 + r < n <;> by_cases hj : (σ i).1 + s < n
      · have hcr : (cr i).1 = i.1 + r := by
          have hrn : r < n := lt_of_le_of_lt (Nat.le_add_left _ _) hi
          simp [cr, Fin.val_add, Nat.mod_eq_of_lt hrn, Nat.mod_eq_of_lt hi]
        have hcs : (cs (σ i)).1 = (σ i).1 + s := by
          have hsn : s < n := lt_of_le_of_lt (Nat.le_add_left _ _) hj
          simp [cs, Fin.val_add, Nat.mod_eq_of_lt hsn, Nat.mod_eq_of_lt hj]
        have hx : T^[i.1 + 1] (T^[r] x) = T^[(cr i).1 + 1] x := by
          rw [← Function.iterate_add_apply, hcr, Nat.add_assoc, Nat.add_comm 1 r, ← Nat.add_assoc]
        have hy : T^[(σ i).1 + 1] (T^[s] y) = T^[(cs (σ i)).1 + 1] y := by
          rw [← Function.iterate_add_apply, hcs, Nat.add_assoc, Nat.add_comm 1 s, ← Nat.add_assoc]
        simp only [hi, ↓reduceIte, hj, add_zero, hx, hy, le_refl]
      · simp only [hi, ↓reduceIte, hj, add_zero]
        have := hc_bd (T^[i.1 + 1] (T^[r] x)) (T^[(σ i).1 + 1] (T^[s] y))
        have := hc_nonneg (T^[(cr i).1 + 1] x) (T^[(cs (σ i)).1 + 1] y)
        linarith
      · simp only [hi, ↓reduceIte, hj, add_zero]
        have := hc_bd (T^[i.1 + 1] (T^[r] x)) (T^[(σ i).1 + 1] (T^[s] y))
        have := hc_nonneg (T^[(cr i).1 + 1] x) (T^[(cs (σ i)).1 + 1] y)
        linarith
      · simp only [hi, ↓reduceIte, hj]
        have := hc_bd (T^[i.1 + 1] (T^[r] x)) (T^[(σ i).1 + 1] (T^[s] y))
        have := hc_nonneg (T^[(cr i).1 + 1] x) (T^[(cs (σ i)).1 + 1] y)
        linarith
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
    have hr_bad : (∑ i : Fin n, if i.1 + r < n then (0 : ℝ) else M) ≤ (r : ℝ) * M := by
      calc ∑ i : Fin n, (if i.1 + r < n then (0 : ℝ) else M)
          = ((Finset.univ.filter fun i : Fin n ↦ ¬(i.1 + r < n)).card : ℝ) * M := by
            simp [Finset.sum_ite]
        _ ≤ (r : ℝ) * M := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_filter_add_ge_le) hM
    have hs_bad : (∑ i : Fin n, if (σ i).1 + s < n then (0 : ℝ) else M) ≤ (s : ℝ) * M := by
      rw [Fintype.sum_equiv σ _ (fun i ↦ if i.1 + s < n then (0 : ℝ) else M) fun _ ↦ rfl]
      calc ∑ i : Fin n, (if i.1 + s < n then (0 : ℝ) else M)
          = ((Finset.univ.filter fun i : Fin n ↦ ¬(i.1 + s < n)).card : ℝ) * M := by
            simp [Finset.sum_ite]
        _ ≤ (s : ℝ) * M := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_filter_add_ge_le) hM
    linarith

private lemma permDistSum_shift_sub_le {X : Type*} {c : X → X → ℝ}
    (hc_nonneg : ∀ a b, 0 ≤ c a b) {M : ℝ} (hc_bd : ∀ a b, c a b ≤ M)
    (T : X → X) (x y : X) (n r s : ℕ) :
    permDistSum c (fun i : Fin n ↦ T^[i.1 + 1] x) (fun i : Fin n ↦ T^[i.1 + 1] y) ≤
      permDistSum c (fun i : Fin n ↦ T^[i.1 + 1] (T^[r] x))
          (fun i : Fin n ↦ T^[i.1 + 1] (T^[s] y)) +
        (r + s : ℝ) * M := by
  have hM : 0 ≤ M := (hc_nonneg x y).trans (hc_bd x y)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : permDistSum c (fun i : Fin 0 ↦ T^[i.1 + 1] x)
        (fun i : Fin 0 ↦ T^[i.1 + 1] y) = 0 := by
      rw [permDistSum_def, le_antisymm_iff]; constructor
      · exact (Finset.inf'_le _ (Finset.mem_univ (Equiv.refl _))).trans_eq (by simp)
      · exact Finset.le_inf' _ _ fun _ _ ↦ by simp
    have h1 : permDistSum c (fun i : Fin 0 ↦ T^[i.1 + 1] (T^[r] x))
        (fun i : Fin 0 ↦ T^[i.1 + 1] (T^[s] y)) = 0 := by
      rw [permDistSum_def, le_antisymm_iff]; constructor
      · exact (Finset.inf'_le _ (Finset.mem_univ (Equiv.refl _))).trans_eq (by simp)
      · exact Finset.le_inf' _ _ fun _ _ ↦ by simp
    rw [h0, h1]
    nlinarith [hM]
  · let _ : NeZero n := ⟨hn.ne'⟩
    let cr : Equiv.Perm (Fin n) := Equiv.addRight ⟨r % n, Nat.mod_lt r hn⟩
    let cs : Equiv.Perm (Fin n) := Equiv.addRight ⟨s % n, Nat.mod_lt s hn⟩
    have hperm_inv : permDistSum c (fun i : Fin n ↦ T^[i.1 + 1] x) (fun i : Fin n ↦ T^[i.1 + 1] y) =
        permDistSum c (fun i : Fin n ↦ T^[(cr i).1 + 1] x)
          (fun i : Fin n ↦ T^[(cs i).1 + 1] y) := by
      rw [permDistSum_def, permDistSum_def]
      refine le_antisymm ?_ ?_
      · rw [Finset.le_inf'_iff]
        intro σ _
        refine (Finset.inf'_le _ (Finset.mem_univ (cr⁻¹.trans (σ.trans cs)))).trans_eq ?_
        exact (Fintype.sum_equiv cr _ _ fun i ↦ by simp [Equiv.trans_apply]).symm
      · rw [Finset.le_inf'_iff]
        intro σ _
        refine (Finset.inf'_le _ (Finset.mem_univ (cr.trans (σ.trans cs⁻¹)))).trans_eq ?_
        exact (Fintype.sum_equiv cr⁻¹ _ _ fun i ↦ by simp [Equiv.trans_apply]).symm
    rw [hperm_inv, permDistSum_def, permDistSum_def]
    obtain ⟨σ, _, hσ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun σ : Equiv.Perm (Fin n) ↦
        ∑ i : Fin n, c (T^[i.1 + 1] (T^[r] x)) (T^[(σ i).1 + 1] (T^[s] y)))
    rw [hσ]
    refine (Finset.inf'_le _ (Finset.mem_univ σ)).trans ?_
    have hterm : ∀ i : Fin n,
        c (T^[(cr i).1 + 1] x) (T^[(cs (σ i)).1 + 1] y) ≤
          c (T^[i.1 + 1] (T^[r] x)) (T^[(σ i).1 + 1] (T^[s] y)) +
            (if i.1 + r < n then (0 : ℝ) else M) +
            (if (σ i).1 + s < n then (0 : ℝ) else M) := by
      intro i
      by_cases hi : i.1 + r < n <;> by_cases hj : (σ i).1 + s < n
      · have hcr : (cr i).1 = i.1 + r := by
          have hrn : r < n := lt_of_le_of_lt (Nat.le_add_left _ _) hi
          simp [cr, Fin.val_add, Nat.mod_eq_of_lt hrn, Nat.mod_eq_of_lt hi]
        have hcs : (cs (σ i)).1 = (σ i).1 + s := by
          have hsn : s < n := lt_of_le_of_lt (Nat.le_add_left _ _) hj
          simp [cs, Fin.val_add, Nat.mod_eq_of_lt hsn, Nat.mod_eq_of_lt hj]
        have hx : T^[i.1 + 1] (T^[r] x) = T^[(cr i).1 + 1] x := by
          rw [← Function.iterate_add_apply, hcr, Nat.add_assoc, Nat.add_comm 1 r, ← Nat.add_assoc]
        have hy : T^[(σ i).1 + 1] (T^[s] y) = T^[(cs (σ i)).1 + 1] y := by
          rw [← Function.iterate_add_apply, hcs, Nat.add_assoc, Nat.add_comm 1 s, ← Nat.add_assoc]
        simp only [hi, ↓reduceIte, hj, add_zero, hx, hy, le_refl]
      · simp only [hi, ↓reduceIte, hj, add_zero]
        have := hc_bd (T^[(cr i).1 + 1] x) (T^[(cs (σ i)).1 + 1] y)
        have := hc_nonneg (T^[i.1 + 1] (T^[r] x)) (T^[(σ i).1 + 1] (T^[s] y))
        linarith
      · simp only [hi, ↓reduceIte, hj, add_zero]
        have := hc_bd (T^[(cr i).1 + 1] x) (T^[(cs (σ i)).1 + 1] y)
        have := hc_nonneg (T^[i.1 + 1] (T^[r] x)) (T^[(σ i).1 + 1] (T^[s] y))
        linarith
      · simp only [hi, ↓reduceIte, hj]
        have := hc_bd (T^[(cr i).1 + 1] x) (T^[(cs (σ i)).1 + 1] y)
        have := hc_nonneg (T^[i.1 + 1] (T^[r] x)) (T^[(σ i).1 + 1] (T^[s] y))
        linarith
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
    have hr_bad : (∑ i : Fin n, if i.1 + r < n then (0 : ℝ) else M) ≤ (r : ℝ) * M := by
      calc ∑ i : Fin n, (if i.1 + r < n then (0 : ℝ) else M)
          = ((Finset.univ.filter fun i : Fin n ↦ ¬(i.1 + r < n)).card : ℝ) * M := by
            simp [Finset.sum_ite]
        _ ≤ (r : ℝ) * M := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_filter_add_ge_le) hM
    have hs_bad : (∑ i : Fin n, if (σ i).1 + s < n then (0 : ℝ) else M) ≤ (s : ℝ) * M := by
      rw [Fintype.sum_equiv σ _ (fun i ↦ if i.1 + s < n then (0 : ℝ) else M) fun _ ↦ rfl]
      calc ∑ i : Fin n, (if i.1 + s < n then (0 : ℝ) else M)
          = ((Finset.univ.filter fun i : Fin n ↦ ¬(i.1 + s < n)).card : ℝ) * M := by
            simp [Finset.sum_ite]
        _ ≤ (s : ℝ) * M := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_filter_add_ge_le) hM
    linarith

end PermDistSum

/-! ### Weak-mean pseudometrics: Lemma 2.1, Lemma 2.2, Proposition 8.3, Proposition 8.4 -/

section WeakMeanStepAndMetric

/-- Nonnegativity of the finite-$n$ weak-mean step `weakMeanStep T n x y`. -/
lemma weakMeanStep_nonneg {X : Type*} [PseudoMetricSpace X] (T : X → X) (n : ℕ) (x y : X) :
    0 ≤ weakMeanStep T n x y := by
  rw [weakMeanStep_def]
  exact div_nonneg (permDistSum_nonneg (fun _ _ ↦ dist_nonneg) _ _) (Nat.cast_nonneg n)

/-- Value of `weakMeanStep` at $n = 0$. -/
lemma weakMeanStep_zero {X : Type*} [PseudoMetricSpace X] (T : X → X) (x y : X) :
    weakMeanStep T 0 x y = 0 := by
  simp [weakMeanStep_def]

/-- Reflexivity of `weakMeanStep`: `weakMeanStep T n x x = 0`. -/
lemma weakMeanStep_self {X : Type*} [PseudoMetricSpace X] (T : X → X) (n : ℕ) (x : X) :
    weakMeanStep T n x x = 0 := by
  refine le_antisymm ?_ (weakMeanStep_nonneg T n x x)
  rw [weakMeanStep_def]
  exact div_nonpos_of_nonpos_of_nonneg (permDistSum_self dist_self _) (Nat.cast_nonneg n)

/-- Symmetry of `weakMeanStep`. -/
lemma weakMeanStep_comm {X : Type*} [PseudoMetricSpace X] (T : X → X) (n : ℕ) (x y : X) :
    weakMeanStep T n x y = weakMeanStep T n y x := by
  simp only [weakMeanStep_def, permDistSum_comm dist_comm]

/-- Lemma 2.1(1): symmetry of the zero-indexed weak-mean step `weakMeanStepZero`. -/
lemma weakMeanStepZero_comm {X : Type*} [PseudoMetricSpace X] (T : X → X) (n : ℕ) (x y : X) :
    weakMeanStepZero T n x y = weakMeanStepZero T n y x := by
  simp only [weakMeanStepZero_def, permDistSum_comm dist_comm]

/-- Triangle inequality for `weakMeanStep`. -/
lemma weakMeanStep_triangle {X : Type*} [PseudoMetricSpace X] (T : X → X) (n : ℕ)
    (x y z : X) :
    weakMeanStep T n x z ≤ weakMeanStep T n x y + weakMeanStep T n y z := by
  rw [weakMeanStep_def, weakMeanStep_def, weakMeanStep_def, ← add_div]
  exact div_le_div_of_nonneg_right (permDistSum_triangle dist_triangle _ _ _) (Nat.cast_nonneg n)

/-- Lemma 2.1(2) (repaired $\frac{1}{n}$ denominator): triangle inequality for
`weakMeanStepZero`. -/
lemma weakMeanStepZero_triangle {X : Type*} [PseudoMetricSpace X] (T : X → X) (n : ℕ)
    (x y z : X) :
    weakMeanStepZero T n x z ≤ weakMeanStepZero T n x y + weakMeanStepZero T n y z := by
  rw [weakMeanStepZero_def, weakMeanStepZero_def, weakMeanStepZero_def, ← add_div]
  exact div_le_div_of_nonneg_right (permDistSum_triangle dist_triangle _ _ _) (Nat.cast_nonneg n)

/-- Diameter bound on `weakMeanStep T n x y` in a compact pseudometric space. -/
lemma weakMeanStep_le_diam {X : Type*} [PseudoMetricSpace X] [CompactSpace X] (T : X → X)
    (n : ℕ) (x y : X) :
    weakMeanStep T n x y ≤ Metric.diam (Set.univ : Set X) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa [weakMeanStep_zero] using Metric.diam_nonneg
  · rw [weakMeanStep_def, div_le_iff₀ (Nat.cast_pos.mpr hn)]
    simpa [mul_comm] using permDistSum_le_mul_diam n
      (fun i : Fin n ↦ T^[i.1 + 1] x) (fun i : Fin n ↦ T^[i.1 + 1] y)

/-- Upper boundedness of `weakMeanStep T · x y` along `atTop`. -/
lemma isBoundedUnder_weakMeanStep {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    (T : X → X) (x y : X) :
    IsBoundedUnder (· ≤ ·) atTop (fun n ↦ weakMeanStep T n x y) :=
  isBoundedUnder_of ⟨Metric.diam (Set.univ : Set X), fun n ↦ weakMeanStep_le_diam T n x y⟩

/-- Coboundedness from below (`≥`) of `weakMeanStep T · x y` along `atTop`. -/
lemma isCoboundedUnder_ge_weakMeanStep {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    (T : X → X) (x y : X) :
    IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ weakMeanStep T n x y) :=
  isCoboundedUnder_ge_of_eventually_le atTop
    (Eventually.of_forall fun n ↦ weakMeanStep_le_diam T n x y)

/-- Lower boundedness of `weakMeanStep T · x y` along `atTop`. -/
lemma isBoundedUnder_ge_weakMeanStep {X : Type*} [PseudoMetricSpace X]
    (T : X → X) (x y : X) :
    IsBoundedUnder (· ≥ ·) atTop (fun n ↦ weakMeanStep T n x y) :=
  isBoundedUnder_of ⟨0, fun n ↦ weakMeanStep_nonneg T n x y⟩

/-- Coboundedness from above (`≤`) of `weakMeanStep T · x y` along `atTop`. -/
lemma isCoboundedUnder_le_weakMeanStep {X : Type*} [PseudoMetricSpace X]
    (T : X → X) (x y : X) :
    IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ weakMeanStep T n x y) :=
  isCoboundedUnder_le_of_eventually_le atTop
    (Eventually.of_forall fun n ↦ weakMeanStep_nonneg T n x y)

/-- Lemma 2.1(3): $\overline{F}(x, y) = \overline{F}(y, x)$. -/
theorem upperWeakMeanDist_comm {X : Type*} [PseudoMetricSpace X] (T : X → X) (x y : X) :
    upperWeakMeanDist T x y = upperWeakMeanDist T y x := by
  simp only [upperWeakMeanDist_def, weakMeanStep_comm]

/-- Lemma 2.1(3): $\underline{F}(x, y) = \underline{F}(y, x)$. -/
theorem lowerWeakMeanDist_comm {X : Type*} [PseudoMetricSpace X] (T : X → X) (x y : X) :
    lowerWeakMeanDist T x y = lowerWeakMeanDist T y x := by
  simp only [lowerWeakMeanDist_def, weakMeanStep_comm]

/-- Nonnegativity of $\overline{F}(x, y)$. -/
theorem upperWeakMeanDist_nonneg {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    (T : X → X) (x y : X) : 0 ≤ upperWeakMeanDist T x y := by
  rw [upperWeakMeanDist_def]
  exact le_limsup_of_frequently_le (Frequently.of_forall fun n ↦ weakMeanStep_nonneg T n x y)
    (isBoundedUnder_weakMeanStep T x y)

/-- Nonnegativity of $\underline{F}(x, y)$. -/
theorem lowerWeakMeanDist_nonneg {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    (T : X → X) (x y : X) : 0 ≤ lowerWeakMeanDist T x y := by
  rw [lowerWeakMeanDist_def]
  exact le_liminf_of_le (isCoboundedUnder_ge_weakMeanStep T x y)
    (Eventually.of_forall fun n ↦ weakMeanStep_nonneg T n x y)

@[simp]
theorem upperWeakMeanDist_self {X : Type*} [PseudoMetricSpace X] (T : X → X) (x : X) :
    upperWeakMeanDist T x x = 0 := by
  simp [upperWeakMeanDist_def, weakMeanStep_self]

@[simp]
theorem lowerWeakMeanDist_self {X : Type*} [PseudoMetricSpace X] (T : X → X) (x : X) :
    lowerWeakMeanDist T x x = 0 := by
  simp [lowerWeakMeanDist_def, weakMeanStep_self]

/-- $\underline{F}(x, y) \le \overline{F}(x, y)$. -/
theorem lowerWeakMeanDist_le_upperWeakMeanDist {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] (T : X → X) (x y : X) :
    lowerWeakMeanDist T x y ≤ upperWeakMeanDist T x y := by
  rw [lowerWeakMeanDist_def, upperWeakMeanDist_def]
  exact liminf_le_limsup (isBoundedUnder_weakMeanStep T x y) (isBoundedUnder_ge_weakMeanStep T x y)

/-- Lemma 2.1(4): $\overline{F}(x, z) \le \overline{F}(x, y) + \overline{F}(y, z)$. -/
theorem upperWeakMeanDist_triangle {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    (T : X → X) (x y z : X) :
    upperWeakMeanDist T x z ≤ upperWeakMeanDist T x y + upperWeakMeanDist T y z := by
  rw [upperWeakMeanDist_def, upperWeakMeanDist_def, upperWeakMeanDist_def]
  have h1 := isBoundedUnder_weakMeanStep T x y
  have h2 := isBoundedUnder_weakMeanStep T y z
  have hg1 := isBoundedUnder_ge_weakMeanStep T x y
  have hc2 := isCoboundedUnder_le_weakMeanStep T y z
  calc limsup (fun n ↦ weakMeanStep T n x z) atTop
      ≤ limsup (fun n ↦ weakMeanStep T n x y + weakMeanStep T n y z) atTop :=
        limsup_le_limsup (Eventually.of_forall fun n ↦ weakMeanStep_triangle T n x y z)
          (isCoboundedUnder_le_weakMeanStep T x z) (isBoundedUnder_le_add h1 h2)
    _ ≤ limsup (fun n ↦ weakMeanStep T n x y) atTop +
          limsup (fun n ↦ weakMeanStep T n y z) atTop :=
        limsup_add_le hg1 h1 hc2 h2

/-- Lemma 2.1(4): $\underline{F}(x, z) \le \underline{F}(x, y) + \overline{F}(y, z)$. -/
theorem lowerWeakMeanDist_triangle {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    (T : X → X) (x y z : X) :
    lowerWeakMeanDist T x z ≤ lowerWeakMeanDist T x y + upperWeakMeanDist T y z := by
  rw [lowerWeakMeanDist_def, lowerWeakMeanDist_def, upperWeakMeanDist_def]
  have h1 := isBoundedUnder_ge_weakMeanStep T x y
  have h2 := isBoundedUnder_weakMeanStep T y z
  have h3 := isBoundedUnder_ge_weakMeanStep T y z
  have hc1 := isCoboundedUnder_ge_weakMeanStep T x y
  have hc2 := isCoboundedUnder_ge_weakMeanStep T y z
  calc liminf (fun n ↦ weakMeanStep T n x z) atTop
      ≤ liminf (fun n ↦ weakMeanStep T n y z + weakMeanStep T n x y) atTop :=
        liminf_le_liminf
          (Eventually.of_forall fun n ↦ by linarith [weakMeanStep_triangle T n x y z])
          (isBoundedUnder_ge_weakMeanStep T x z) (isCoboundedUnder_ge_add h2 hc1)
    _ ≤ limsup (fun n ↦ weakMeanStep T n y z) atTop +
          liminf (fun n ↦ weakMeanStep T n x y) atTop :=
        liminf_add_le h3 h2 h1 hc1
    _ = liminf (fun n ↦ weakMeanStep T n x y) atTop +
          limsup (fun n ↦ weakMeanStep T n y z) atTop := add_comm _ _

/-- Errata counterexample for Lemma 2.1(2) (`main.tex:200`): the printed denominator $\frac{1}{n-m}$
on the left-hand side fails on the two-point discrete system `Bool` under `id`, with
$n = 2, m = 1, x = y = \mathrm{false}, z = \mathrm{true}$. -/
theorem lemma2_1_part2_counterexample :
    let _ : MetricSpace Bool := MetricSpace.ofDistTopology
      (fun a b : Bool ↦ if a = b then (0 : ℝ) else 1)
      (fun _ ↦ ite_eq_left rfl)
      (fun a b ↦ by cases a <;> cases b <;> simp)
      (fun a b c ↦ by cases a <;> cases b <;> cases c <;> simp)
      (fun s ↦ ⟨fun _ x hx ↦ ⟨1, zero_lt_one, fun y hy ↦ by
        have : x = y := by by_contra h; simp [h] at hy
        exact this ▸ hx⟩, fun _ ↦ isOpen_discrete s⟩)
      (fun {a b} h ↦ by cases a <;> cases b <;> simp_all)
    let T : Bool → Bool := id
    let x : Bool := false
    let y : Bool := false
    let z : Bool := true
    let n : ℕ := 2
    let m : ℕ := 1
    weakMeanStepZero T n x y + weakMeanStepZero T n y z <
      (Finset.univ : Finset (Equiv.Perm (Fin n))).inf' Finset.univ_nonempty
        (fun σ ↦ ∑ k : Fin n, dist (T^[k.1] x) (T^[(σ k).1] z)) / ((n - m : ℕ) : ℝ) := by
  intro _ T x y z n m
  have hxy : weakMeanStepZero T n x y = 0 := by
    rw [weakMeanStepZero_def, permDistSum_def]
    have hle : (Finset.univ : Finset (Equiv.Perm (Fin n))).inf' Finset.univ_nonempty
        (fun σ ↦ ∑ k : Fin n, dist (T^[k.1] x) (T^[(σ k).1] y)) ≤ 0 :=
      (Finset.inf'_le _ (Finset.mem_univ (Equiv.refl (Fin n)))).trans_eq (by simp [T, x, y])
    have hge : 0 ≤ (Finset.univ : Finset (Equiv.Perm (Fin n))).inf' Finset.univ_nonempty
        (fun σ ↦ ∑ k : Fin n, dist (T^[k.1] x) (T^[(σ k).1] y)) :=
      Finset.le_inf' _ _ fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ dist_nonneg
    rw [le_antisymm hle hge, zero_div]
  have hdt : dist (false : Bool) true = 1 := rfl
  have hyz : weakMeanStepZero T n y z = 1 := by
    rw [weakMeanStepZero_def, permDistSum_def]
    have hconst : ∀ σ : Equiv.Perm (Fin n),
        ∑ k : Fin n, dist (T^[k.1] y) (T^[(σ k).1] z) = 2 := by
      intro σ
      have h1 : ∀ k : Fin n, dist (T^[k.1] y) (T^[(σ k).1] z) = 1 := fun k ↦ by
        simp [T, y, z, hdt]
      simp [h1, n]
    have hinf : (Finset.univ : Finset (Equiv.Perm (Fin n))).inf' Finset.univ_nonempty
        (fun σ ↦ ∑ k : Fin n, dist (T^[k.1] y) (T^[(σ k).1] z)) = 2 := by
      refine le_antisymm ((Finset.inf'_le _ (Finset.mem_univ (Equiv.refl _))).trans_eq (hconst _))
        (Finset.le_inf' _ _ fun σ _ ↦ (hconst σ).ge)
    rw [hinf]; norm_num [n]
  have hxz : (Finset.univ : Finset (Equiv.Perm (Fin n))).inf' Finset.univ_nonempty
      (fun σ ↦ ∑ k : Fin n, dist (T^[k.1] x) (T^[(σ k).1] z)) / ((n - m : ℕ) : ℝ) = 2 := by
    have hconst : ∀ σ : Equiv.Perm (Fin n),
        ∑ k : Fin n, dist (T^[k.1] x) (T^[(σ k).1] z) = 2 := by
      intro σ
      have h1 : ∀ k : Fin n, dist (T^[k.1] x) (T^[(σ k).1] z) = 1 := fun k ↦ by
        simp [T, x, z, hdt]
      simp [h1, n]
    have hinf : (Finset.univ : Finset (Equiv.Perm (Fin n))).inf' Finset.univ_nonempty
        (fun σ ↦ ∑ k : Fin n, dist (T^[k.1] x) (T^[(σ k).1] z)) = 2 :=
      le_antisymm ((Finset.inf'_le _ (Finset.mem_univ (Equiv.refl _))).trans_eq (hconst _))
        (Finset.le_inf' _ _ fun σ _ ↦ (hconst σ).ge)
    rw [hinf]; norm_num [n, m]
  linarith

private lemma limsup_add_vanishing {u v : ℕ → ℝ}
    (hu_bd : IsBoundedUnder (· ≤ ·) atTop u) (hu_ge : IsBoundedUnder (· ≥ ·) atTop u)
    (hv_tend : Tendsto v atTop (𝓝 0)) :
    limsup (fun n ↦ u n + v n) atTop = limsup u atTop := by
  have hv_bd : IsBoundedUnder (· ≤ ·) atTop v := hv_tend.isBoundedUnder_le
  have hv_ge : IsBoundedUnder (· ≥ ·) atTop v := hv_tend.isBoundedUnder_ge
  have hv_cobd : IsCoboundedUnder (· ≤ ·) atTop v := hv_tend.isCoboundedUnder_le
  have h1 : limsup (fun n ↦ u n + v n) atTop ≤ limsup u atTop + limsup v atTop :=
    limsup_add_le hu_ge hu_bd hv_cobd hv_bd
  rw [hv_tend.limsup_eq, add_zero] at h1
  have hvneg_tend : Tendsto (fun n ↦ -v n) atTop (𝓝 0) := by simpa using hv_tend.neg
  have h2 : limsup u atTop ≤ limsup (fun n ↦ u n + v n) atTop + limsup (fun n ↦ -v n) atTop := by
    calc limsup u atTop
        = limsup (fun n ↦ (u n + v n) + (-v n)) atTop := by simp
      _ ≤ limsup (fun n ↦ u n + v n) atTop + limsup (fun n ↦ -v n) atTop :=
          limsup_add_le (isBoundedUnder_ge_add hu_ge hv_ge) (isBoundedUnder_le_add hu_bd hv_bd)
            hvneg_tend.isCoboundedUnder_le hvneg_tend.isBoundedUnder_le
  rw [hvneg_tend.limsup_eq, add_zero] at h2
  exact le_antisymm h1 h2

private lemma liminf_add_vanishing {u v : ℕ → ℝ}
    (hu_bd : IsBoundedUnder (· ≥ ·) atTop u) (hu_le : IsBoundedUnder (· ≤ ·) atTop u)
    (hu_cobd : IsCoboundedUnder (· ≥ ·) atTop u)
    (hv_tend : Tendsto v atTop (𝓝 0)) :
    liminf (fun n ↦ u n + v n) atTop = liminf u atTop := by
  have hv_bd : IsBoundedUnder (· ≥ ·) atTop v := hv_tend.isBoundedUnder_ge
  have hv_bd_le : IsBoundedUnder (· ≤ ·) atTop v := hv_tend.isBoundedUnder_le
  have hvneg : Tendsto (fun n ↦ -v n) atTop (𝓝 0) := by simpa using hv_tend.neg
  have huv_le : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ u n + v n) :=
    isBoundedUnder_le_add hu_le hv_bd_le
  have huv_ge : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ u n + v n) :=
    isBoundedUnder_ge_add hu_bd hv_bd
  have huv_cobd : IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ u n + v n) :=
    huv_le.isCoboundedUnder_ge
  have h1 : liminf u atTop ≤ liminf (fun n ↦ u n + v n) atTop := by
    have hle : liminf (fun n ↦ (-v n) + (u n + v n)) atTop ≤
        limsup (fun n ↦ -v n) atTop + liminf (fun n ↦ u n + v n) atTop :=
      liminf_add_le hvneg.isBoundedUnder_ge hvneg.isBoundedUnder_le huv_ge huv_cobd
    have hsimp : (fun n ↦ -v n + (u n + v n)) = u := by ext n; ring
    rw [hsimp, hvneg.limsup_eq, zero_add] at hle
    exact hle
  have h2 : liminf (fun n ↦ u n + v n) atTop ≤ liminf u atTop := by
    have hle := liminf_add_le hv_bd hv_bd_le hu_bd hu_cobd
    have hsimp : (fun n ↦ v n + u n) = (fun n ↦ u n + v n) := by ext n; ring
    rw [Pi.add_def, hsimp, hv_tend.limsup_eq, zero_add] at hle
    exact hle
  exact le_antisymm h2 h1

/-- Lemma 2.2: $\overline{F}(T^r x, T^s y) = \overline{F}(x, y)$. -/
theorem upperWeakMeanDist_iterate {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    (T : X → X) (x y : X) (r s : ℕ) :
    upperWeakMeanDist T (T^[r] x) (T^[s] y) = upperWeakMeanDist T x y := by
  rw [upperWeakMeanDist_def, upperWeakMeanDist_def]
  let M := Metric.diam (Set.univ : Set X)
  have hbd : ∀ a b : X, dist a b ≤ M := fun a b ↦
    Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ _) (Set.mem_univ _)
  have hub : ∀ n : ℕ, weakMeanStep T n (T^[r] x) (T^[s] y) ≤
      weakMeanStep T n x y + ((r + s : ℝ) * M) / (n : ℝ) := fun n ↦ by
    rw [weakMeanStep_def, weakMeanStep_def, ← add_div]
    exact div_le_div_of_nonneg_right
      (permDistSum_shift_diff_le (fun _ _ ↦ dist_nonneg) hbd T x y n r s) (Nat.cast_nonneg n)
  have hlb : ∀ n : ℕ, weakMeanStep T n x y ≤
      weakMeanStep T n (T^[r] x) (T^[s] y) + ((r + s : ℝ) * M) / (n : ℝ) := fun n ↦ by
    rw [weakMeanStep_def, weakMeanStep_def, ← add_div]
    exact div_le_div_of_nonneg_right
      (permDistSum_shift_sub_le (fun _ _ ↦ dist_nonneg) hbd T x y n r s) (Nat.cast_nonneg n)
  have hv : Tendsto (fun n : ℕ ↦ ((r + s : ℝ) * M) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hle1 : limsup (fun n ↦ weakMeanStep T n (T^[r] x) (T^[s] y)) atTop ≤
      limsup (fun n ↦ weakMeanStep T n x y) atTop := by
    calc limsup (fun n ↦ weakMeanStep T n (T^[r] x) (T^[s] y)) atTop
        ≤ limsup (fun n ↦ weakMeanStep T n x y + ((r + s : ℝ) * M) / (n : ℝ)) atTop :=
          limsup_le_limsup (Eventually.of_forall hub)
            (isCoboundedUnder_le_weakMeanStep T _ _)
            (isBoundedUnder_le_add (isBoundedUnder_weakMeanStep T x y) hv.isBoundedUnder_le)
      _ = limsup (fun n ↦ weakMeanStep T n x y) atTop :=
          limsup_add_vanishing (isBoundedUnder_weakMeanStep T x y)
            (isBoundedUnder_ge_weakMeanStep T x y) hv
  have hle2 : limsup (fun n ↦ weakMeanStep T n x y) atTop ≤
      limsup (fun n ↦ weakMeanStep T n (T^[r] x) (T^[s] y)) atTop := by
    calc limsup (fun n ↦ weakMeanStep T n x y) atTop
        ≤ limsup (fun n ↦ weakMeanStep T n (T^[r] x) (T^[s] y) +
            ((r + s : ℝ) * M) / (n : ℝ)) atTop :=
          limsup_le_limsup (Eventually.of_forall hlb)
            (isCoboundedUnder_le_weakMeanStep T x y)
            (isBoundedUnder_le_add (isBoundedUnder_weakMeanStep T _ _) hv.isBoundedUnder_le)
      _ = limsup (fun n ↦ weakMeanStep T n (T^[r] x) (T^[s] y)) atTop :=
          limsup_add_vanishing (isBoundedUnder_weakMeanStep T _ _)
            (isBoundedUnder_ge_weakMeanStep T _ _) hv
  exact le_antisymm hle1 hle2

/-- Lemma 2.2: $\underline{F}(T^r x, T^s y) = \underline{F}(x, y)$. -/
theorem lowerWeakMeanDist_iterate {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    (T : X → X) (x y : X) (r s : ℕ) :
    lowerWeakMeanDist T (T^[r] x) (T^[s] y) = lowerWeakMeanDist T x y := by
  rw [lowerWeakMeanDist_def, lowerWeakMeanDist_def]
  let M := Metric.diam (Set.univ : Set X)
  have hbd : ∀ a b : X, dist a b ≤ M := fun a b ↦
    Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ _) (Set.mem_univ _)
  have hub : ∀ n : ℕ, weakMeanStep T n (T^[r] x) (T^[s] y) ≤
      weakMeanStep T n x y + ((r + s : ℝ) * M) / (n : ℝ) := fun n ↦ by
    rw [weakMeanStep_def, weakMeanStep_def, ← add_div]
    exact div_le_div_of_nonneg_right
      (permDistSum_shift_diff_le (fun _ _ ↦ dist_nonneg) hbd T x y n r s) (Nat.cast_nonneg n)
  have hlb : ∀ n : ℕ, weakMeanStep T n x y ≤
      weakMeanStep T n (T^[r] x) (T^[s] y) + ((r + s : ℝ) * M) / (n : ℝ) := fun n ↦ by
    rw [weakMeanStep_def, weakMeanStep_def, ← add_div]
    exact div_le_div_of_nonneg_right
      (permDistSum_shift_sub_le (fun _ _ ↦ dist_nonneg) hbd T x y n r s) (Nat.cast_nonneg n)
  have hv : Tendsto (fun n : ℕ ↦ ((r + s : ℝ) * M) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hle1 : liminf (fun n ↦ weakMeanStep T n (T^[r] x) (T^[s] y)) atTop ≤
      liminf (fun n ↦ weakMeanStep T n x y) atTop := by
    calc liminf (fun n ↦ weakMeanStep T n (T^[r] x) (T^[s] y)) atTop
        ≤ liminf (fun n ↦ weakMeanStep T n x y + ((r + s : ℝ) * M) / (n : ℝ)) atTop :=
          liminf_le_liminf (Eventually.of_forall hub)
            (isBoundedUnder_ge_weakMeanStep T _ _)
            (isCoboundedUnder_ge_add (isBoundedUnder_weakMeanStep T x y) hv.isCoboundedUnder_ge)
      _ = liminf (fun n ↦ weakMeanStep T n x y) atTop :=
          liminf_add_vanishing (isBoundedUnder_ge_weakMeanStep T x y)
            (isBoundedUnder_weakMeanStep T x y) (isCoboundedUnder_ge_weakMeanStep T x y) hv
  have hle2 : liminf (fun n ↦ weakMeanStep T n x y) atTop ≤
      liminf (fun n ↦ weakMeanStep T n (T^[r] x) (T^[s] y)) atTop := by
    calc liminf (fun n ↦ weakMeanStep T n x y) atTop
        ≤ liminf (fun n ↦ weakMeanStep T n (T^[r] x) (T^[s] y) +
            ((r + s : ℝ) * M) / (n : ℝ)) atTop :=
          liminf_le_liminf (Eventually.of_forall hlb)
            (isBoundedUnder_ge_weakMeanStep T x y)
            (isCoboundedUnder_ge_add (isBoundedUnder_weakMeanStep T _ _)
              hv.isCoboundedUnder_ge)
      _ = liminf (fun n ↦ weakMeanStep T n (T^[r] x) (T^[s] y)) atTop :=
          liminf_add_vanishing (isBoundedUnder_ge_weakMeanStep T _ _)
            (isBoundedUnder_weakMeanStep T _ _) (isCoboundedUnder_ge_weakMeanStep T _ _) hv
  exact le_antisymm hle1 hle2

/-- Lemma 2.2: if the weak-mean limit $F(x, y)$ exists, then $F(T^r x, T^s y) = F(x, y)$. -/
theorem hasWeakMeanDist_iterate {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    (T : X → X) (x y : X) {v : ℝ} (hv : HasWeakMeanDist T x y v) (r s : ℕ) :
    HasWeakMeanDist T (T^[r] x) (T^[s] y) v := by
  rw [hasWeakMeanDist_iff] at hv ⊢
  let M := Metric.diam (Set.univ : Set X)
  have hbd : ∀ a b : X, dist a b ≤ M := fun a b ↦
    Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ _) (Set.mem_univ _)
  have hvan : Tendsto (fun n : ℕ ↦ ((r + s : ℝ) * M) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using hv.sub hvan) (by simpa using hv.add hvan) ?_ ?_
  · intro n
    have hlb := permDistSum_shift_sub_le (fun _ _ ↦ dist_nonneg) hbd T x y n r s
    have hstep : weakMeanStep T n x y ≤
        weakMeanStep T n (T^[r] x) (T^[s] y) + ((r + s : ℝ) * M) / (n : ℝ) := by
      rw [weakMeanStep_def, weakMeanStep_def, ← add_div]
      exact div_le_div_of_nonneg_right hlb (Nat.cast_nonneg n)
    linarith
  · intro n
    have hub := permDistSum_shift_diff_le (fun _ _ ↦ dist_nonneg) hbd T x y n r s
    have hstep : weakMeanStep T n (T^[r] x) (T^[s] y) ≤
        weakMeanStep T n x y + ((r + s : ℝ) * M) / (n : ℝ) := by
      rw [weakMeanStep_def, weakMeanStep_def, ← add_div]
      exact div_le_div_of_nonneg_right hub (Nat.cast_nonneg n)
    exact hstep

end WeakMeanStepAndMetric

/-! ### Observable weak-mean pseudometrics: Propositions 8.3 and 8.4 -/

section FuncWeakMeanStepAndMetric

/-- Nonnegativity of finite-$n$ observable step `funcWeakMeanStep T f n x y`. -/
lemma funcWeakMeanStep_nonneg {X : Type*} (T : X → X) (f : X → ℝ) (n : ℕ) (x y : X) :
    0 ≤ funcWeakMeanStep T f n x y := by
  rw [funcWeakMeanStep_def]
  exact div_nonneg (permDistSum_nonneg (fun _ _ ↦ abs_nonneg _) _ _) (Nat.cast_nonneg n)

/-- Value of `funcWeakMeanStep` at $n = 0$. -/
lemma funcWeakMeanStep_zero {X : Type*} (T : X → X) (f : X → ℝ) (x y : X) :
    funcWeakMeanStep T f 0 x y = 0 := by
  simp [funcWeakMeanStep_def]

/-- Reflexivity of `funcWeakMeanStep`. -/
lemma funcWeakMeanStep_self {X : Type*} (T : X → X) (f : X → ℝ) (n : ℕ) (x : X) :
    funcWeakMeanStep T f n x x = 0 := by
  refine le_antisymm ?_ (funcWeakMeanStep_nonneg T f n x x)
  rw [funcWeakMeanStep_def]
  exact div_nonpos_of_nonpos_of_nonneg (permDistSum_self (fun a ↦ by simp) _) (Nat.cast_nonneg n)

/-- Symmetry of `funcWeakMeanStep`. -/
lemma funcWeakMeanStep_comm {X : Type*} (T : X → X) (f : X → ℝ) (n : ℕ) (x y : X) :
    funcWeakMeanStep T f n x y = funcWeakMeanStep T f n y x := by
  simp only [funcWeakMeanStep_def, permDistSum_comm (fun a b ↦ abs_sub_comm _ _)]

/-- Proposition 8.3(1): symmetry of zero-indexed `funcWeakMeanStepZero`. -/
lemma funcWeakMeanStepZero_comm {X : Type*} (T : X → X) (f : X → ℝ) (n : ℕ) (x y : X) :
    funcWeakMeanStepZero T f n x y = funcWeakMeanStepZero T f n y x := by
  simp only [funcWeakMeanStepZero_def, permDistSum_comm (fun a b ↦ abs_sub_comm _ _)]

/-- Triangle inequality for `funcWeakMeanStep`. -/
lemma funcWeakMeanStep_triangle {X : Type*} (T : X → X) (f : X → ℝ) (n : ℕ) (x y z : X) :
    funcWeakMeanStep T f n x z ≤ funcWeakMeanStep T f n x y + funcWeakMeanStep T f n y z := by
  rw [funcWeakMeanStep_def, funcWeakMeanStep_def, funcWeakMeanStep_def, ← add_div]
  exact div_le_div_of_nonneg_right
    (permDistSum_triangle (fun a b d ↦ abs_sub_le (f a) (f b) (f d)) _ _ _) (Nat.cast_nonneg n)

/-- Proposition 8.3(2): triangle inequality for `funcWeakMeanStepZero`. -/
lemma funcWeakMeanStepZero_triangle {X : Type*} (T : X → X) (f : X → ℝ) (n : ℕ) (x y z : X) :
    funcWeakMeanStepZero T f n x z ≤
      funcWeakMeanStepZero T f n x y + funcWeakMeanStepZero T f n y z := by
  rw [funcWeakMeanStepZero_def, funcWeakMeanStepZero_def, funcWeakMeanStepZero_def, ← add_div]
  exact div_le_div_of_nonneg_right
    (permDistSum_triangle (fun a b d ↦ abs_sub_le (f a) (f b) (f d)) _ _ _) (Nat.cast_nonneg n)

/-- Oscillation bound $|f(a) - f(b)| \le M$ for a continuous function on a compact space. -/
lemma continuous_bound_abs_sub {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (f : C(X, ℝ)) : ∃ M : ℝ, 0 ≤ M ∧ ∀ a b : X, |f a - f b| ≤ M := by
  rcases isEmpty_or_nonempty X with hE | hNE
  · exact ⟨0, le_rfl, fun a ↦ (IsEmpty.false a).elim⟩
  · obtain ⟨B, hB⟩ := isCompact_univ.bddAbove_image f.continuous.abs.continuousOn
    refine ⟨2 * B, ?_, fun a b ↦ ?_⟩
    · have h0 : 0 ≤ B := (abs_nonneg (f hNE.some)).trans (hB ⟨hNE.some, Set.mem_univ _, rfl⟩)
      linarith
    · have ha : |f a| ≤ B := hB ⟨a, Set.mem_univ _, rfl⟩
      have hb : |f b| ≤ B := hB ⟨b, Set.mem_univ _, rfl⟩
      calc |f a - f b| ≤ |f a| + |f b| := abs_sub _ _
        _ ≤ B + B := add_le_add ha hb
        _ = 2 * B := by ring

/-- Uniform bound on `funcWeakMeanStep T f n x y` from a uniform oscillation bound on `f`. -/
lemma funcWeakMeanStep_le_of_bound {X : Type*} (T : X → X) (f : X → ℝ) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ a b : X, |f a - f b| ≤ M) (n : ℕ) (x y : X) :
    funcWeakMeanStep T f n x y ≤ M := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa [funcWeakMeanStep_zero] using hM0
  · rw [funcWeakMeanStep_def, div_le_iff₀ (Nat.cast_pos.mpr hn), permDistSum_def]
    refine (Finset.inf'_le _ (Finset.mem_univ (Equiv.refl (Fin n)))).trans ?_
    calc ∑ i : Fin n, |f (T^[i.1 + 1] x) - f (T^[i.1 + 1] y)|
        ≤ ∑ _ : Fin n, M := Finset.sum_le_sum fun _ _ ↦ hM _ _
      _ = M * (n : ℝ) := by simp [mul_comm]

/-- Upper boundedness of `funcWeakMeanStep T f · x y` along `atTop`. -/
lemma isBoundedUnder_funcWeakMeanStep {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (T : X → X) (f : C(X, ℝ)) (x y : X) :
    IsBoundedUnder (· ≤ ·) atTop (fun n ↦ funcWeakMeanStep T f n x y) := by
  obtain ⟨M, hM0, hM⟩ := continuous_bound_abs_sub f
  exact isBoundedUnder_of ⟨M, fun n ↦ funcWeakMeanStep_le_of_bound T f hM0 hM n x y⟩

/-- Coboundedness from below (`≥`) of `funcWeakMeanStep T f · x y` along `atTop`. -/
lemma isCoboundedUnder_ge_funcWeakMeanStep {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (T : X → X) (f : C(X, ℝ)) (x y : X) :
    IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ funcWeakMeanStep T f n x y) := by
  obtain ⟨M, hM0, hM⟩ := continuous_bound_abs_sub f
  exact isCoboundedUnder_ge_of_eventually_le atTop
    (Eventually.of_forall fun n ↦ funcWeakMeanStep_le_of_bound T f hM0 hM n x y)

/-- Lower boundedness of `funcWeakMeanStep T f · x y` along `atTop`. -/
lemma isBoundedUnder_ge_funcWeakMeanStep {X : Type*} (T : X → X) (f : X → ℝ) (x y : X) :
    IsBoundedUnder (· ≥ ·) atTop (fun n ↦ funcWeakMeanStep T f n x y) :=
  isBoundedUnder_of ⟨0, fun n ↦ funcWeakMeanStep_nonneg T f n x y⟩

/-- Coboundedness from above (`≤`) of `funcWeakMeanStep T f · x y` along `atTop`. -/
lemma isCoboundedUnder_le_funcWeakMeanStep {X : Type*} (T : X → X) (f : X → ℝ) (x y : X) :
    IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ funcWeakMeanStep T f n x y) :=
  isCoboundedUnder_le_of_eventually_le atTop
    (Eventually.of_forall fun n ↦ funcWeakMeanStep_nonneg T f n x y)

/-- Proposition 8.3(3): $d_f(x, y) = d_f(y, x)$. -/
theorem upperFuncWeakMeanDist_comm {X : Type*} (T : X → X) (f : X → ℝ) (x y : X) :
    upperFuncWeakMeanDist T f x y = upperFuncWeakMeanDist T f y x := by
  simp only [upperFuncWeakMeanDist_def, funcWeakMeanStep_comm]

/-- Proposition 8.3(3): $\underline{d}_f(x, y) = \underline{d}_f(y, x)$. -/
theorem lowerFuncWeakMeanDist_comm {X : Type*} (T : X → X) (f : X → ℝ) (x y : X) :
    lowerFuncWeakMeanDist T f x y = lowerFuncWeakMeanDist T f y x := by
  simp only [lowerFuncWeakMeanDist_def, funcWeakMeanStep_comm]

/-- Nonnegativity of $d_f(x, y)$. -/
theorem upperFuncWeakMeanDist_nonneg {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (T : X → X) (f : C(X, ℝ)) (x y : X) : 0 ≤ upperFuncWeakMeanDist T f x y := by
  rw [upperFuncWeakMeanDist_def]
  exact le_limsup_of_frequently_le (Frequently.of_forall fun n ↦ funcWeakMeanStep_nonneg T f n x y)
    (isBoundedUnder_funcWeakMeanStep T f x y)

/-- Nonnegativity of $\underline{d}_f(x, y)$. -/
theorem lowerFuncWeakMeanDist_nonneg {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (T : X → X) (f : C(X, ℝ)) (x y : X) : 0 ≤ lowerFuncWeakMeanDist T f x y := by
  rw [lowerFuncWeakMeanDist_def]
  exact le_liminf_of_le (isCoboundedUnder_ge_funcWeakMeanStep T f x y)
    (Eventually.of_forall fun n ↦ funcWeakMeanStep_nonneg T f n x y)

@[simp]
theorem upperFuncWeakMeanDist_self {X : Type*} (T : X → X) (f : X → ℝ) (x : X) :
    upperFuncWeakMeanDist T f x x = 0 := by
  simp [upperFuncWeakMeanDist_def, funcWeakMeanStep_self]

@[simp]
theorem lowerFuncWeakMeanDist_self {X : Type*} (T : X → X) (f : X → ℝ) (x : X) :
    lowerFuncWeakMeanDist T f x x = 0 := by
  simp [lowerFuncWeakMeanDist_def, funcWeakMeanStep_self]

/-- $\underline{d}_f(x, y) \le d_f(x, y)$. -/
theorem lowerFuncWeakMeanDist_le_upperFuncWeakMeanDist {X : Type*} [TopologicalSpace X]
    [CompactSpace X] (T : X → X) (f : C(X, ℝ)) (x y : X) :
    lowerFuncWeakMeanDist T f x y ≤ upperFuncWeakMeanDist T f x y := by
  rw [lowerFuncWeakMeanDist_def, upperFuncWeakMeanDist_def]
  exact liminf_le_limsup (isBoundedUnder_funcWeakMeanStep T f x y)
    (isBoundedUnder_ge_funcWeakMeanStep T f x y)

/-- Proposition 8.3(4): $d_f(x, z) \le d_f(x, y) + d_f(y, z)$. -/
theorem upperFuncWeakMeanDist_triangle {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (T : X → X) (f : C(X, ℝ)) (x y z : X) :
    upperFuncWeakMeanDist T f x z ≤
      upperFuncWeakMeanDist T f x y + upperFuncWeakMeanDist T f y z := by
  rw [upperFuncWeakMeanDist_def, upperFuncWeakMeanDist_def, upperFuncWeakMeanDist_def]
  have h1 := isBoundedUnder_funcWeakMeanStep T f x y
  have h2 := isBoundedUnder_funcWeakMeanStep T f y z
  have hg1 := isBoundedUnder_ge_funcWeakMeanStep T f x y
  have hc2 := isCoboundedUnder_le_funcWeakMeanStep T f y z
  calc limsup (fun n ↦ funcWeakMeanStep T f n x z) atTop
      ≤ limsup (fun n ↦ funcWeakMeanStep T f n x y + funcWeakMeanStep T f n y z) atTop :=
        limsup_le_limsup (Eventually.of_forall fun n ↦ funcWeakMeanStep_triangle T f n x y z)
          (isCoboundedUnder_le_funcWeakMeanStep T f x z) (isBoundedUnder_le_add h1 h2)
    _ ≤ limsup (fun n ↦ funcWeakMeanStep T f n x y) atTop +
          limsup (fun n ↦ funcWeakMeanStep T f n y z) atTop :=
        limsup_add_le hg1 h1 hc2 h2

/-- Proposition 8.3(4): $\underline{d}_f(x, z) \le \underline{d}_f(x, y) + d_f(y, z)$. -/
theorem lowerFuncWeakMeanDist_triangle {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (T : X → X) (f : C(X, ℝ)) (x y z : X) :
    lowerFuncWeakMeanDist T f x z ≤
      lowerFuncWeakMeanDist T f x y + upperFuncWeakMeanDist T f y z := by
  rw [lowerFuncWeakMeanDist_def, lowerFuncWeakMeanDist_def, upperFuncWeakMeanDist_def]
  have h1 := isBoundedUnder_ge_funcWeakMeanStep T f x y
  have h2 := isBoundedUnder_funcWeakMeanStep T f y z
  have h3 := isBoundedUnder_ge_funcWeakMeanStep T f y z
  have hc1 := isCoboundedUnder_ge_funcWeakMeanStep T f x y
  calc liminf (fun n ↦ funcWeakMeanStep T f n x z) atTop
      ≤ liminf (fun n ↦ funcWeakMeanStep T f n y z + funcWeakMeanStep T f n x y) atTop :=
        liminf_le_liminf
          (Eventually.of_forall fun n ↦ by linarith [funcWeakMeanStep_triangle T f n x y z])
          (isBoundedUnder_ge_funcWeakMeanStep T f x z) (isCoboundedUnder_ge_add h2 hc1)
    _ ≤ limsup (fun n ↦ funcWeakMeanStep T f n y z) atTop +
          liminf (fun n ↦ funcWeakMeanStep T f n x y) atTop :=
        liminf_add_le h3 h2 h1 hc1
    _ = liminf (fun n ↦ funcWeakMeanStep T f n x y) atTop +
          limsup (fun n ↦ funcWeakMeanStep T f n y z) atTop := add_comm _ _

/-- Proposition 8.4: $d_f(T^r x, T^s y) = d_f(x, y)$. -/
theorem upperFuncWeakMeanDist_iterate {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (T : X → X) (f : C(X, ℝ)) (x y : X) (r s : ℕ) :
    upperFuncWeakMeanDist T f (T^[r] x) (T^[s] y) = upperFuncWeakMeanDist T f x y := by
  rw [upperFuncWeakMeanDist_def, upperFuncWeakMeanDist_def]
  obtain ⟨M, _, hM⟩ := continuous_bound_abs_sub f
  have hub : ∀ n : ℕ, funcWeakMeanStep T f n (T^[r] x) (T^[s] y) ≤
      funcWeakMeanStep T f n x y + ((r + s : ℝ) * M) / (n : ℝ) := fun n ↦ by
    rw [funcWeakMeanStep_def, funcWeakMeanStep_def, ← add_div]
    exact div_le_div_of_nonneg_right
      (permDistSum_shift_diff_le (fun _ _ ↦ abs_nonneg _) hM T x y n r s) (Nat.cast_nonneg n)
  have hlb : ∀ n : ℕ, funcWeakMeanStep T f n x y ≤
      funcWeakMeanStep T f n (T^[r] x) (T^[s] y) + ((r + s : ℝ) * M) / (n : ℝ) := fun n ↦ by
    rw [funcWeakMeanStep_def, funcWeakMeanStep_def, ← add_div]
    exact div_le_div_of_nonneg_right
      (permDistSum_shift_sub_le (fun _ _ ↦ abs_nonneg _) hM T x y n r s) (Nat.cast_nonneg n)
  have hv : Tendsto (fun n : ℕ ↦ ((r + s : ℝ) * M) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hle1 : limsup (fun n ↦ funcWeakMeanStep T f n (T^[r] x) (T^[s] y)) atTop ≤
      limsup (fun n ↦ funcWeakMeanStep T f n x y) atTop := by
    calc limsup (fun n ↦ funcWeakMeanStep T f n (T^[r] x) (T^[s] y)) atTop
        ≤ limsup (fun n ↦ funcWeakMeanStep T f n x y + ((r + s : ℝ) * M) / (n : ℝ)) atTop :=
          limsup_le_limsup (Eventually.of_forall hub)
            (isCoboundedUnder_le_funcWeakMeanStep T f _ _)
            (isBoundedUnder_le_add (isBoundedUnder_funcWeakMeanStep T f x y) hv.isBoundedUnder_le)
      _ = limsup (fun n ↦ funcWeakMeanStep T f n x y) atTop :=
          limsup_add_vanishing (isBoundedUnder_funcWeakMeanStep T f x y)
            (isBoundedUnder_ge_funcWeakMeanStep T f x y) hv
  have hle2 : limsup (fun n ↦ funcWeakMeanStep T f n x y) atTop ≤
      limsup (fun n ↦ funcWeakMeanStep T f n (T^[r] x) (T^[s] y)) atTop := by
    calc limsup (fun n ↦ funcWeakMeanStep T f n x y) atTop
        ≤ limsup (fun n ↦ funcWeakMeanStep T f n (T^[r] x) (T^[s] y) +
            ((r + s : ℝ) * M) / (n : ℝ)) atTop :=
          limsup_le_limsup (Eventually.of_forall hlb)
            (isCoboundedUnder_le_funcWeakMeanStep T f x y)
            (isBoundedUnder_le_add (isBoundedUnder_funcWeakMeanStep T f _ _)
              hv.isBoundedUnder_le)
      _ = limsup (fun n ↦ funcWeakMeanStep T f n (T^[r] x) (T^[s] y)) atTop :=
          limsup_add_vanishing (isBoundedUnder_funcWeakMeanStep T f _ _)
            (isBoundedUnder_ge_funcWeakMeanStep T f _ _) hv
  exact le_antisymm hle1 hle2

/-- Proposition 8.4: $\underline{d}_f(T^r x, T^s y) = \underline{d}_f(x, y)$. -/
theorem lowerFuncWeakMeanDist_iterate {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (T : X → X) (f : C(X, ℝ)) (x y : X) (r s : ℕ) :
    lowerFuncWeakMeanDist T f (T^[r] x) (T^[s] y) = lowerFuncWeakMeanDist T f x y := by
  rw [lowerFuncWeakMeanDist_def, lowerFuncWeakMeanDist_def]
  obtain ⟨M, _, hM⟩ := continuous_bound_abs_sub f
  have hub : ∀ n : ℕ, funcWeakMeanStep T f n (T^[r] x) (T^[s] y) ≤
      funcWeakMeanStep T f n x y + ((r + s : ℝ) * M) / (n : ℝ) := fun n ↦ by
    rw [funcWeakMeanStep_def, funcWeakMeanStep_def, ← add_div]
    exact div_le_div_of_nonneg_right
      (permDistSum_shift_diff_le (fun _ _ ↦ abs_nonneg _) hM T x y n r s) (Nat.cast_nonneg n)
  have hlb : ∀ n : ℕ, funcWeakMeanStep T f n x y ≤
      funcWeakMeanStep T f n (T^[r] x) (T^[s] y) + ((r + s : ℝ) * M) / (n : ℝ) := fun n ↦ by
    rw [funcWeakMeanStep_def, funcWeakMeanStep_def, ← add_div]
    exact div_le_div_of_nonneg_right
      (permDistSum_shift_sub_le (fun _ _ ↦ abs_nonneg _) hM T x y n r s) (Nat.cast_nonneg n)
  have hv : Tendsto (fun n : ℕ ↦ ((r + s : ℝ) * M) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hle1 : liminf (fun n ↦ funcWeakMeanStep T f n (T^[r] x) (T^[s] y)) atTop ≤
      liminf (fun n ↦ funcWeakMeanStep T f n x y) atTop := by
    calc liminf (fun n ↦ funcWeakMeanStep T f n (T^[r] x) (T^[s] y)) atTop
        ≤ liminf (fun n ↦ funcWeakMeanStep T f n x y + ((r + s : ℝ) * M) / (n : ℝ)) atTop :=
          liminf_le_liminf (Eventually.of_forall hub)
            (isBoundedUnder_ge_funcWeakMeanStep T f _ _)
            (isCoboundedUnder_ge_add (isBoundedUnder_funcWeakMeanStep T f x y)
              hv.isCoboundedUnder_ge)
      _ = liminf (fun n ↦ funcWeakMeanStep T f n x y) atTop :=
          liminf_add_vanishing (isBoundedUnder_ge_funcWeakMeanStep T f x y)
            (isBoundedUnder_funcWeakMeanStep T f x y)
            (isCoboundedUnder_ge_funcWeakMeanStep T f x y) hv
  have hle2 : liminf (fun n ↦ funcWeakMeanStep T f n x y) atTop ≤
      liminf (fun n ↦ funcWeakMeanStep T f n (T^[r] x) (T^[s] y)) atTop := by
    calc liminf (fun n ↦ funcWeakMeanStep T f n x y) atTop
        ≤ liminf (fun n ↦ funcWeakMeanStep T f n (T^[r] x) (T^[s] y) +
            ((r + s : ℝ) * M) / (n : ℝ)) atTop :=
          liminf_le_liminf (Eventually.of_forall hlb)
            (isBoundedUnder_ge_funcWeakMeanStep T f x y)
            (isCoboundedUnder_ge_add (isBoundedUnder_funcWeakMeanStep T f _ _)
              hv.isCoboundedUnder_ge)
      _ = liminf (fun n ↦ funcWeakMeanStep T f n (T^[r] x) (T^[s] y)) atTop :=
          liminf_add_vanishing (isBoundedUnder_ge_funcWeakMeanStep T f _ _)
            (isBoundedUnder_funcWeakMeanStep T f _ _)
            (isCoboundedUnder_ge_funcWeakMeanStep T f _ _) hv
  exact le_antisymm hle1 hle2

end FuncWeakMeanStepAndMetric

/-! ### Markov exceedance bounds and permutation hit-count estimates -/

section ExceedAndHitCounts

/-- Cardinality bound `permExceedCount T n η x y ≤ n`. -/
lemma permExceedCount_le_n {X : Type*} [PseudoMetricSpace X] (T : X → X) (n : ℕ) (η : ℝ)
    (x y : X) : permExceedCount T n η x y ≤ n := by
  rw [permExceedCount_def]
  refine (Finset.inf'_le _ (Finset.mem_univ (Equiv.refl (Fin n)))).trans ?_
  simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n)) _

/-- Monotonicity of `permExceedCount` in the threshold parameter `η`. -/
lemma permExceedCount_antitone {X : Type*} [PseudoMetricSpace X] (T : X → X) (n : ℕ)
    {η₁ η₂ : ℝ} (hη : η₁ ≤ η₂) (x y : X) :
    permExceedCount T n η₂ x y ≤ permExceedCount T n η₁ x y := by
  rw [permExceedCount_def, permExceedCount_def, Finset.le_inf'_iff]
  intro σ _
  refine (Finset.inf'_le _ (Finset.mem_univ σ)).trans ?_
  exact Finset.card_le_card fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hη.trans_lt hi

/-- Markov lower bound relating exceedance count density to `weakMeanStep`. -/
lemma permExceedCount_mul_le_weakMeanStep {X : Type*} [PseudoMetricSpace X] (T : X → X) (n : ℕ)
    {η : ℝ} (hη : 0 ≤ η) (x y : X) :
    η * ((permExceedCount T n η x y : ℝ) / (n : ℝ)) ≤ weakMeanStep T n x y := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [weakMeanStep_zero]
  · rw [weakMeanStep_def, permExceedCount_def, permDistSum_def, mul_div_assoc',
      div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hn), Finset.le_inf'_iff]
    intro σ _
    have hinf : (Finset.univ : Finset (Equiv.Perm (Fin n))).inf' Finset.univ_nonempty (fun τ ↦
        (@Finset.filter (Fin n) (fun i ↦ η < dist (T^[i.1 + 1] x) (T^[(τ i).1 + 1] y))
          (Classical.decPred _) Finset.univ).card) ≤
        (@Finset.filter (Fin n) (fun i ↦ η < dist (T^[i.1 + 1] x) (T^[(σ i).1 + 1] y))
          (Classical.decPred _) Finset.univ).card :=
      Finset.inf'_le _ (Finset.mem_univ σ)
    have h1 : η * ((@Finset.filter (Fin n)
        (fun i ↦ η < dist (T^[i.1 + 1] x) (T^[(σ i).1 + 1] y))
        (Classical.decPred _) Finset.univ).card : ℝ) ≤
        ∑ i ∈ @Finset.filter (Fin n) (fun i ↦ η < dist (T^[i.1 + 1] x) (T^[(σ i).1 + 1] y))
          (Classical.decPred _) Finset.univ, dist (T^[i.1 + 1] x) (T^[(σ i).1 + 1] y) := by
      have hcard : ∀ i ∈ @Finset.filter (Fin n)
          (fun i ↦ η < dist (T^[i.1 + 1] x) (T^[(σ i).1 + 1] y))
          (Classical.decPred _) Finset.univ,
          η ≤ dist (T^[i.1 + 1] x) (T^[(σ i).1 + 1] y) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact hi.le
      calc η * ((@Finset.filter (Fin n) _ (Classical.decPred _) Finset.univ).card : ℝ)
          = ∑ _ ∈ @Finset.filter (Fin n) _ (Classical.decPred _) Finset.univ, η := by
            simp [mul_comm]
        _ ≤ ∑ i ∈ @Finset.filter (Fin n) _ (Classical.decPred _) Finset.univ,
              dist (T^[i.1 + 1] x) (T^[(σ i).1 + 1] y) :=
            Finset.sum_le_sum hcard
    have h2 : ∑ i ∈ @Finset.filter (Fin n)
          (fun i ↦ η < dist (T^[i.1 + 1] x) (T^[(σ i).1 + 1] y))
          (Classical.decPred _) Finset.univ, dist (T^[i.1 + 1] x) (T^[(σ i).1 + 1] y) ≤
        ∑ i : Fin n, dist (T^[i.1 + 1] x) (T^[(σ i).1 + 1] y) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ dist_nonneg
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hinf) hη).trans (h1.trans h2)

/-- Markov-type upper bound on `weakMeanStep` via `permExceedCount`. -/
lemma weakMeanStep_le_diam_mul_permExceedCount {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    (T : X → X) (n : ℕ) {η : ℝ} (hη : 0 ≤ η) (x y : X) :
    weakMeanStep T n x y ≤
      Metric.diam (Set.univ : Set X) * ((permExceedCount T n η x y : ℝ) / (n : ℝ)) + η := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa [weakMeanStep_zero] using hη
  · rw [weakMeanStep_def, permExceedCount_def]
    obtain ⟨σ, _, hσ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun σ : Equiv.Perm (Fin n) ↦
        (@Finset.filter (Fin n) (fun i ↦ η < dist (T^[i.1 + 1] x) (T^[(σ i).1 + 1] y))
          (Classical.decPred _) Finset.univ).card)
    rw [hσ, permDistSum_def]
    have hinf := Finset.inf'_le (fun τ : Equiv.Perm (Fin n) ↦
      ∑ i : Fin n, dist (T^[i.1 + 1] x) (T^[(τ i).1 + 1] y)) (Finset.mem_univ σ)
    have hsum : ∑ i : Fin n, dist (T^[i.1 + 1] x) (T^[(σ i).1 + 1] y) ≤
        Metric.diam (Set.univ : Set X) *
          ((@Finset.filter (Fin n) (fun i ↦ η < dist (T^[i.1 + 1] x) (T^[(σ i).1 + 1] y))
            (Classical.decPred _) Finset.univ).card : ℝ) + η * (n : ℝ) := by
      have hterm : ∀ i : Fin n, dist (T^[i.1 + 1] x) (T^[(σ i).1 + 1] y) ≤
          (if η < dist (T^[i.1 + 1] x) (T^[(σ i).1 + 1] y)
            then Metric.diam (Set.univ : Set X) else 0) + η := by
        intro i
        by_cases hi : η < dist (T^[i.1 + 1] x) (T^[(σ i).1 + 1] y)
        · have hd' := Metric.dist_le_diam_of_mem isCompact_univ.isBounded
            (Set.mem_univ (T^[i.1 + 1] x)) (Set.mem_univ (T^[(σ i).1 + 1] y))
          simp only [hi, ↓reduceIte]
          linarith
        · simp only [hi, ↓reduceIte, zero_add]
          exact not_lt.mp hi
      calc ∑ i : Fin n, dist (T^[i.1 + 1] x) (T^[(σ i).1 + 1] y)
          ≤ ∑ i : Fin n, ((if η < dist (T^[i.1 + 1] x) (T^[(σ i).1 + 1] y)
              then Metric.diam (Set.univ : Set X) else 0) + η) :=
            Finset.sum_le_sum fun i _ ↦ hterm i
        _ = Metric.diam (Set.univ : Set X) *
            ((@Finset.filter (Fin n) (fun i ↦ η < dist (T^[i.1 + 1] x) (T^[(σ i).1 + 1] y))
              (Classical.decPred _) Finset.univ).card : ℝ) + η * (n : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_ite]
            simp [mul_comm]
    have hdiv := div_le_div_of_nonneg_right (hinf.trans hsum) (Nat.cast_nonneg n)
    have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    refine hdiv.trans_eq ?_
    field_simp [hn0]

/-- Cardinality bound `permHitCount T n U₁ U₂ y₁ y₂ ≤ n`. -/
lemma permHitCount_le_n {X : Type*} (T : X → X) (n : ℕ) (U₁ U₂ : Set X) (y₁ y₂ : X) :
    permHitCount T n U₁ U₂ y₁ y₂ ≤ n := by
  rw [permHitCount_def]
  refine (Finset.inf'_le _ (Finset.mem_univ (Equiv.refl (Fin n)))).trans ?_
  calc (@Finset.filter (Fin n) (fun i ↦ T^[i.1 + 1] y₁ ∈ U₁ ∧ T^[i.1 + 1] y₂ ∈ U₂)
        (Classical.decPred _) Finset.univ).card
      ≤ (Finset.univ : Finset (Fin n)).card :=
        @Finset.card_filter_le _ _ _ (Classical.decPred _)
    _ = n := Fintype.card_fin n

/-- Monotonicity of `permHitCount` in the target sets `U₁` and `U₂`. -/
lemma permHitCount_mono {X : Type*} (T : X → X) (n : ℕ) {U₁ U₂ V₁ V₂ : Set X}
    (h₁ : U₁ ⊆ V₁) (h₂ : U₂ ⊆ V₂) (y₁ y₂ : X) :
    permHitCount T n U₁ U₂ y₁ y₂ ≤ permHitCount T n V₁ V₂ y₁ y₂ := by
  rw [permHitCount_def, permHitCount_def, Finset.le_inf'_iff]
  intro σ _
  refine (Finset.inf'_le _ (Finset.mem_univ σ)).trans ?_
  exact Finset.card_le_card fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨h₁ hi.1, h₂ hi.2⟩

/-- Upper bound comparing permutation hit count on `A ⊆ U₁ ×ˢ U₂` to `permHitCount`. -/
lemma permHitCount_subset_pair {X : Type*} (T : X → X) (n : ℕ) (U₁ U₂ : Set X)
    (A : Set (X × X)) (hsub : A ⊆ U₁ ×ˢ U₂) (y₁ y₂ : X) :
    (Finset.univ : Finset (Equiv.Perm (Fin n))).inf' Finset.univ_nonempty (fun σ ↦
      (@Finset.filter (Fin n) (fun i ↦ (T^[i.1 + 1] y₁, T^[(σ i).1 + 1] y₂) ∈ A)
        (Classical.decPred _) Finset.univ).card) ≤
      permHitCount T n U₁ U₂ y₁ y₂ := by
  rw [permHitCount_def, Finset.le_inf'_iff]
  intro σ _
  refine (Finset.inf'_le _ (Finset.mem_univ σ)).trans ?_
  exact Finset.card_le_card fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hsub hi

/-- Lower bound comparing `permHitCount` on `U₁ ×ˢ U₂ ⊆ A` to hits in `A`. -/
lemma permHitCount_pair_le_set {X : Type*} (T : X → X) (n : ℕ) (U₁ U₂ : Set X)
    (A : Set (X × X)) (hsub : U₁ ×ˢ U₂ ⊆ A) (y₁ y₂ : X) :
    permHitCount T n U₁ U₂ y₁ y₂ ≤
      (Finset.univ : Finset (Equiv.Perm (Fin n))).inf' Finset.univ_nonempty (fun σ ↦
        (@Finset.filter (Fin n) (fun i ↦ (T^[i.1 + 1] y₁, T^[(σ i).1 + 1] y₂) ∈ A)
          (Classical.decPred _) Finset.univ).card) := by
  rw [permHitCount_def, Finset.le_inf'_iff]
  intro σ _
  refine (Finset.inf'_le _ (Finset.mem_univ σ)).trans ?_
  exact Finset.card_le_card fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hsub ⟨hi.1, hi.2⟩

private lemma perm_partition_swap {n : ℕ} {A S : Finset (Fin n)} (hcard : A.card = S.card) :
    ∃ e : Equiv.Perm (Fin n), ∀ i : Fin n, i ∈ A ↔ e i ∈ S := by
  classical
  have hcompl : (Finset.univ \ A).card = (Finset.univ \ S).card := by
    rw [Finset.card_sdiff, Finset.card_sdiff, Finset.inter_univ, Finset.inter_univ, hcard]
  let e1 : A ≃ S := Finset.equivOfCardEq hcard
  let e2 : (Finset.univ \ A : Finset (Fin n)) ≃ (Finset.univ \ S : Finset (Fin n)) :=
    Finset.equivOfCardEq hcompl
  let toFun : Fin n → Fin n := fun i ↦
    if hi : i ∈ A then (e1 ⟨i, hi⟩).1
    else (e2 ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩).1
  let invFun : Fin n → Fin n := fun j ↦
    if hj : j ∈ S then (e1.symm ⟨j, hj⟩).1
    else (e2.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩).1
  have hleft : Function.LeftInverse invFun toFun := fun i ↦ by
    dsimp only [toFun, invFun]
    split_ifs with hi hmem hnot
    · simp [Subtype.coe_eta]
    · exact False.elim (hmem (e1 ⟨i, hi⟩).2)
    · exact False.elim ((Finset.mem_sdiff.mp
        (e2 ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩).2).2 hnot)
    · simp [Subtype.coe_eta]
  have hright : Function.RightInverse invFun toFun := fun j ↦ by
    dsimp only [toFun, invFun]
    split_ifs with hj hmem hnot
    · simp [Subtype.coe_eta]
    · exact False.elim (hmem (e1.symm ⟨j, hj⟩).2)
    · exact False.elim ((Finset.mem_sdiff.mp
        (e2.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩).2).2 hnot)
    · simp [Subtype.coe_eta]
  refine ⟨⟨toFun, invFun, hleft, hright⟩, fun i ↦ ?_⟩
  change i ∈ A ↔ toFun i ∈ S
  dsimp only [toFun]
  split_ifs with hi
  · exact iff_of_true hi (e1 ⟨i, hi⟩).2
  · exact iff_of_false hi (Finset.mem_sdiff.mp
      (e2 ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩).2).2

/-- Exact combinatorial decoupling formula for `permHitCount`:
`permHitCount T n U₁ U₂ y₁ y₂ = #{i : T^{i+1} y₁ ∈ U₁} + #{j : T^{j+1} y₂ ∈ U₂} - n` in `ℕ`. -/
theorem permHitCount_eq_sub {X : Type*} (T : X → X) (n : ℕ) (U₁ U₂ : Set X) (y₁ y₂ : X) :
    permHitCount T n U₁ U₂ y₁ y₂ =
      (@Finset.filter (Fin n) (fun i ↦ T^[i.1 + 1] y₁ ∈ U₁)
        (Classical.decPred _) Finset.univ).card +
      (@Finset.filter (Fin n) (fun j ↦ T^[j.1 + 1] y₂ ∈ U₂)
        (Classical.decPred _) Finset.univ).card - n := by
  classical
  let A : Finset (Fin n) := @Finset.filter (Fin n) (fun i ↦ T^[i.1 + 1] y₁ ∈ U₁)
    (Classical.decPred _) Finset.univ
  let B : Finset (Fin n) := @Finset.filter (Fin n) (fun j ↦ T^[j.1 + 1] y₂ ∈ U₂)
    (Classical.decPred _) Finset.univ
  have hRHS :
      (@Finset.filter (Fin n) (fun i ↦ T^[i.1 + 1] y₁ ∈ U₁)
        (Classical.decPred _) Finset.univ).card +
      (@Finset.filter (Fin n) (fun j ↦ T^[j.1 + 1] y₂ ∈ U₂)
        (Classical.decPred _) Finset.univ).card - n = A.card + B.card - n := rfl
  rw [hRHS, permHitCount_def]
  refine le_antisymm ?_ ?_
  · let S₁ : Finset (Fin n) := Finset.univ.filter (fun k : Fin n ↦ k.1 < A.card)
    let S₂ : Finset (Fin n) := Finset.univ.filter (fun k : Fin n ↦ n - B.card ≤ k.1)
    have hA_le : A.card ≤ n :=
      (@Finset.card_filter_le _ _ _ (Classical.decPred _)).trans_eq (Fintype.card_fin n)
    have hB_le : B.card ≤ n :=
      (@Finset.card_filter_le _ _ _ (Classical.decPred _)).trans_eq (Fintype.card_fin n)
    have hS₁_card : A.card = S₁.card := by
      have hmap : S₁ = (Finset.range A.card).attach.map
          ⟨fun m ↦ ⟨m.1, (Finset.mem_range.mp m.2).trans_le hA_le⟩,
            fun a b h ↦ Subtype.ext (congrArg Fin.val h)⟩ := by
        ext k
        simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        exact ⟨fun hk ↦ ⟨k.1, hk, Fin.ext rfl⟩, fun ⟨m, hm, hmk⟩ ↦ hmk ▸ hm⟩
      rw [hmap, Finset.card_map, Finset.card_attach, Finset.card_range]
    have hS₂_card : B.card = S₂.card := by
      have hmap : S₂ = (Finset.Ico (n - B.card) n).attach.map
          ⟨fun m ↦ ⟨m.1, (Finset.mem_Ico.mp m.2).2⟩,
            fun a b h ↦ Subtype.ext (congrArg Fin.val h)⟩ := by
        ext k
        simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_attach, Subtype.exists, Finset.mem_Ico]
        exact ⟨fun hk ↦ ⟨k.1, ⟨hk, k.2⟩, Fin.ext rfl⟩, fun ⟨m, hm, hmk⟩ ↦ hmk ▸ hm.1⟩
      rw [hmap, Finset.card_map, Finset.card_attach, Nat.card_Ico]
      omega
    obtain ⟨eA, heA⟩ := perm_partition_swap hS₁_card
    obtain ⟨eB, heB⟩ := perm_partition_swap hS₂_card.symm
    let σ : Equiv.Perm (Fin n) := eA.trans eB
    refine (Finset.inf'_le _ (Finset.mem_univ σ)).trans ?_
    have hfilter_eq : (@Finset.filter (Fin n)
        (fun i ↦ T^[i.1 + 1] y₁ ∈ U₁ ∧ T^[(σ i).1 + 1] y₂ ∈ U₂)
        (Classical.decPred _) Finset.univ) = (S₁ ∩ S₂).map eA.symm.toEmbedding := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Equiv.toEmbedding_apply, Finset.mem_inter, S₁, S₂]
      constructor
      · intro ⟨hi1, hi2⟩
        refine ⟨eA i, ⟨?_, ?_⟩, Equiv.symm_apply_apply eA i⟩
        · exact (Finset.mem_filter.mp ((heA i).mp
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi1⟩))).2
        · have hBσ : eB (eA i) ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi2⟩
          exact (Finset.mem_filter.mp ((heB (eA i)).mpr hBσ)).2
      · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
        have hAi : eA.symm k ∈ A := by
          rw [heA]
          simpa [S₁] using hk1
        have hBσ : σ (eA.symm k) ∈ B := by
          rw [Equiv.trans_apply, Equiv.apply_symm_apply, ← heB]
          simpa [S₂] using hk2
        exact ⟨(Finset.mem_filter.mp hAi).2, (Finset.mem_filter.mp hBσ).2⟩
    rw [hfilter_eq, Finset.card_map]
    have hinter_map : S₁ ∩ S₂ = (Finset.Ico (n - B.card) A.card).attach.map
        ⟨fun m ↦ ⟨m.1, (Finset.mem_Ico.mp m.2).2.trans_le hA_le⟩,
          fun a b h ↦ Subtype.ext (congrArg Fin.val h)⟩ := by
      ext k
      simp only [S₁, S₂, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_map, Finset.mem_attach, Subtype.exists, Finset.mem_Ico]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨k.1, ⟨h2, h1⟩, Fin.ext rfl⟩,
        fun ⟨m, hm, hmk⟩ ↦ hmk ▸ ⟨hm.2, hm.1⟩⟩
    rw [hinter_map, Finset.card_map, Finset.card_attach, Nat.card_Ico]
    omega
  · rw [Finset.le_inf'_iff]
    intro σ _
    let B' : Finset (Fin n) := B.map σ⁻¹.toEmbedding
    have hB'card : B'.card = B.card := Finset.card_map _
    have hinter : (@Finset.filter (Fin n)
        (fun i ↦ T^[i.1 + 1] y₁ ∈ U₁ ∧ T^[(σ i).1 + 1] y₂ ∈ U₂)
        (Classical.decPred _) Finset.univ) = A ∩ B' := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter, A, B', B,
        Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · intro ⟨h1, h2⟩
        exact ⟨h1, ⟨σ i, h2, Equiv.symm_apply_apply σ i⟩⟩
      · rintro ⟨h1, ⟨j, hj, rfl⟩⟩
        simpa using ⟨h1, hj⟩
    rw [hinter]
    have hcu := Finset.card_inter_add_card_union A B'
    have hunion : (A ∪ B').card ≤ n := by
      calc (A ∪ B').card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
        _ = n := Fintype.card_fin n
    omega

private lemma orbit_hit_shift_le {X : Type*} (T : X → X) (n k : ℕ) (U : Set X) (y : X) :
    (@Finset.filter (Fin n) (fun i ↦ T^[i.1 + 1] y ∈ U) (Classical.decPred _) Finset.univ).card ≤
      (@Finset.filter (Fin n) (fun i ↦ T^[i.1 + 1] (T^[k] y) ∈ U)
        (Classical.decPred _) Finset.univ).card + k := by
  classical
  let A := @Finset.filter (Fin n) (fun i ↦ T^[i.1 + 1] y ∈ U) (Classical.decPred _) Finset.univ
  let B := @Finset.filter (Fin n) (fun i ↦ T^[i.1 + 1] (T^[k] y) ∈ U)
    (Classical.decPred _) Finset.univ
  let A₁ := A.filter (fun i : Fin n ↦ i.1 < k)
  let A₂ := A.filter (fun i : Fin n ↦ k ≤ i.1)
  have hsub : A ⊆ A₁ ∪ A₂ := fun i hi ↦ by
    by_cases h : i.1 < k
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, Nat.le_of_not_lt h⟩)
  have h1 : A₁.card ≤ k := by
    calc A₁.card ≤ (Finset.range k).card :=
          Finset.card_le_card_of_injOn Fin.val
            (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
            (fun _ _ _ _ h ↦ Fin.ext h)
      _ = k := Finset.card_range k
  have h2 : A₂.card ≤ B.card := by
    refine Finset.card_le_card_of_injOn (fun i : Fin n ↦ ⟨i.1 - k, by omega⟩) (fun i hi ↦ ?_)
      (fun a ha b hb h ↦ ?_)
    · obtain ⟨hiA, hik⟩ := Finset.mem_filter.mp hi
      have hmem : T^[i.1 + 1] y ∈ U := (Finset.mem_filter.mp hiA).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [← Function.iterate_add_apply]
      have hid : i.1 - k + 1 + k = i.1 + 1 := by omega
      rwa [hid]
    · have ha' : k ≤ a.1 := (Finset.mem_filter.mp ha).2
      have hb' : k ≤ b.1 := (Finset.mem_filter.mp hb).2
      have hv : a.1 - k = b.1 - k := congrArg Fin.val h
      exact Fin.ext (by omega)
  calc A.card ≤ (A₁ ∪ A₂).card := Finset.card_le_card hsub
    _ ≤ A₁.card + A₂.card := Finset.card_union_le _ _
    _ ≤ B.card + k := by omega

/-- Prefix-shift inequality for permutation hit counts. -/
lemma permHitCount_shift_le {X : Type*} (T : X → X) (n k : ℕ) (U₁ U₂ : Set X) (y₁ y₂ : X) :
    permHitCount T n U₁ U₂ y₁ y₂ ≤ permHitCount T n U₁ U₂ (T^[k] y₁) (T^[k] y₂) + 2 * k := by
  rw [permHitCount_eq_sub, permHitCount_eq_sub]
  have h₁ := orbit_hit_shift_le T n k U₁ y₁
  have h₂ := orbit_hit_shift_le T n k U₂ y₂
  omega

end ExceedAndHitCounts

end Papers.arxiv_2401_09741
