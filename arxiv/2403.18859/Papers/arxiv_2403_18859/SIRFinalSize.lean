module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maddalena Donà, Pieter Trapman, "Possible
   counter-intuitive impact of local vaccine mandates for vaccine-preventable infectious
   diseases", arXiv:2403.18859 (v1), https://arxiv.org/abs/2403.18859v1. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Andersson–Britton SIR Final-Size Distribution and Graph Representation (`Appendix B`)

Formalizes the standard SIR classroom final-size distribution `P^n_j(p_L)` used in Appendix B of
Maddalena Donà and Pieter Trapman, *Possible counter-intuitive impact of local vaccine mandates for
vaccine-preventable infectious diseases* (`arXiv:2403.18859v1`):

1. **Lower-triangular system (`Paper.tex:364`)**: strong-recursive definition `sirFinalSizeProb`,
   Andersson–Britton triangular identity `sum_sirFinalSizeProb_triangular`, and normalization
   `sum_sirFinalSizeProb_eq_one_all`.
2. **Finite directed random-graph representation (`Paper.tex:364, 372`)**: identification with
   directed random-graph reachability `sirGraphReachProb`, proving nonnegativity (`0 ≤ P^n_j ≤ 1`),
   multiplicative diagonal factorization `sirFinalSizeProb_eq_mul_diag`, the two-step union bound
   `one_sub_twoStepBound_le_sirFinalSizeProb`, and the large-class limit `P^n_n → 1` as `n → ∞`
   (`tendsto_sirFinalSizeProb_diag_one`).

## Source correspondence

* `Paper.tex` (`arXiv:2403.18859v1`), Appendix B (`Non trivial local infection probabilities`,
  lines 361–372).
-/

public section

namespace Papers.arxiv_2403_18859

open Filter
open scoped BigOperators Topology

/-! ### 1. Andersson–Britton SIR final-size probabilities `P^n_j(p_L)` -/

/-- Andersson–Britton standard SIR final-size probabilities `P^n_j(p_L)` (`Paper.tex:364`,
Andersson–Britton Theorem 2.2 with infectious period `1` and `1 - p_L = e^{-\lambda_L / n}`),
defined by strong recursion on `j` solving the lower-triangular linear system. -/
@[expose, nolint defsWithUnderscore]
noncomputable def sirFinalSizeProb (p_L : ℝ) (n : ℕ) : ℕ → ℝ
  | j =>
    if hj : j ≤ n then
      (1 - p_L) ^ ((n - j) * (j + 1)) *
        ((n.choose j : ℝ) -
          ∑ i ∈ (Finset.range j).attach,
            ((n - i.1).choose (j - i.1) : ℝ) * sirFinalSizeProb p_L n i.1 /
              (1 - p_L) ^ ((n - j) * (i.1 + 1)))
    else 0
termination_by j => j
decreasing_by
  exact Finset.mem_range.mp i.2

theorem sirFinalSizeProb_eq_zero_of_gt {p_L : ℝ} {n j : ℕ} (hj : n < j) :
    sirFinalSizeProb p_L n j = 0 := by
  rw [sirFinalSizeProb, dite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_le.mpr hj)]

theorem sirFinalSizeProb_of_le {p_L : ℝ} {n j : ℕ} (hj : j ≤ n) :
    sirFinalSizeProb p_L n j =
      (1 - p_L) ^ ((n - j) * (j + 1)) *
        ((n.choose j : ℝ) -
          ∑ i ∈ Finset.range j,
            ((n - i).choose (j - i) : ℝ) * sirFinalSizeProb p_L n i /
              (1 - p_L) ^ ((n - j) * (i + 1))) := by
  rw [sirFinalSizeProb, dite_eq_left_iff.mpr fun h ↦ absurd hj h]
  congr 2
  exact Finset.sum_attach (Finset.range j) fun i ↦
    ((n - i).choose (j - i) : ℝ) * sirFinalSizeProb p_L n i / (1 - p_L) ^ ((n - j) * (i + 1))

/-- Andersson–Britton lower-triangular linear system (`Paper.tex:364`, Theorem 2.2): for every
`0 ≤ k ≤ n` and `p_L ≠ 1`,
`∑_{j=0}^k C(n - j, k - j) P^n_j / (1 - p_L)^{(n - k)(j + 1)} = C(n, k)`. -/
theorem sum_sirFinalSizeProb_triangular {p_L : ℝ} (hp : p_L ≠ 1) {n k : ℕ} (hk : k ≤ n) :
    ∑ j ∈ Finset.range (k + 1),
      ((n - j).choose (k - j) : ℝ) * sirFinalSizeProb p_L n j /
        (1 - p_L) ^ ((n - k) * (j + 1)) = (n.choose k : ℝ) := by
  have h1p : 1 - p_L ≠ 0 := sub_ne_zero.mpr (Ne.symm hp)
  have hpow : (1 - p_L) ^ ((n - k) * (k + 1)) ≠ 0 := pow_ne_zero _ h1p
  rw [Finset.sum_range_succ, sirFinalSizeProb_of_le hk]
  simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_mul]
  rw [mul_div_cancel_left₀ _ hpow]
  ring

/-- Total probability identity for the Andersson–Britton final-size distribution (`k = n`):
`∑_{j=0}^n P^n_j(p_L) = 1` for all `p_L ≠ 1`. -/
theorem sum_sirFinalSizeProb_eq_one {p_L : ℝ} (hp : p_L ≠ 1) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), sirFinalSizeProb p_L n j = 1 := by
  have htri := sum_sirFinalSizeProb_triangular hp (le_refl n)
  simpa using htri

@[simp]
theorem sirFinalSizeProb_zero_zero (p_L : ℝ) :
    sirFinalSizeProb p_L 0 0 = 1 := by
  rw [sirFinalSizeProb_of_le (le_refl 0)]
  simp

@[simp]
theorem sirFinalSizeProb_one_zero (p_L : ℝ) :
    sirFinalSizeProb p_L 1 0 = 1 - p_L := by
  rw [sirFinalSizeProb_of_le (Nat.zero_le 1)]
  simp

theorem sirFinalSizeProb_one_one {p_L : ℝ} (hp : p_L ≠ 1) :
    sirFinalSizeProb p_L 1 1 = p_L := by
  have hsum := sum_sirFinalSizeProb_eq_one hp 1
  rw [Finset.sum_range_succ, Finset.sum_range_one, sirFinalSizeProb_one_zero] at hsum
  linarith

theorem sirFinalSizeProb_one_eq_ite (n j : ℕ) :
    sirFinalSizeProb 1 n j = if j = n then 1 else 0 := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases hj : j ≤ n
    · rcases eq_or_lt_of_le hj with rfl | hlt
      · simp only [↓reduceIte]
        rw [sirFinalSizeProb_of_le (le_refl j)]
        have hsum : ∑ i ∈ Finset.range j,
            ((j - i).choose (j - i) : ℝ) * sirFinalSizeProb 1 j i /
              (1 - 1 : ℝ) ^ ((j - j) * (i + 1)) = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hij : i < j := Finset.mem_range.mp hi
          rw [ih i hij, ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_lt hij), mul_zero,
            zero_div]
        rw [hsum]
        simp
      · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_lt hlt)]
        rw [sirFinalSizeProb_of_le hj]
        have hpos : (n - j) * (j + 1) ≠ 0 :=
          Nat.mul_ne_zero (Nat.sub_ne_zero_of_lt hlt) (Nat.succ_ne_zero j)
        simp [zero_pow hpos]
    · have hgt : n < j := Nat.lt_of_not_le hj
      rw [sirFinalSizeProb_eq_zero_of_gt hgt, ite_eq_right_iff.mpr fun h ↦
        absurd h (ne_of_gt hgt)]

theorem sum_sirFinalSizeProb_eq_one_all (p_L : ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), sirFinalSizeProb p_L n j = 1 := by
  by_cases hp : p_L = 1
  · subst hp
    simp [sirFinalSizeProb_one_eq_ite, Finset.mem_range]
  · exact sum_sirFinalSizeProb_eq_one hp n

/-! ### 2. Finite directed random-graph representation, nonnegativity, and `P^n_n → 1` -/

private noncomputable def edgeWeight {α : Type*} [DecidableEq α]
    (p_L : ℝ) (S E : Finset α) : ℝ :=
  ∏ e ∈ S, if e ∈ E then p_L else 1 - p_L

private lemma edgeWeight_nonneg {α : Type*} [DecidableEq α] {p_L : ℝ}
    (hp0 : 0 ≤ p_L) (hp1 : p_L ≤ 1) (S E : Finset α) :
    0 ≤ edgeWeight p_L S E := by
  refine Finset.prod_nonneg fun e _ ↦ ?_
  split_ifs <;> linarith

private lemma edgeWeight_union {α : Type*} [DecidableEq α] (p_L : ℝ)
    {S₁ S₂ : Finset α} (hdisj : Disjoint S₁ S₂) (E : Finset α) :
    edgeWeight p_L (S₁ ∪ S₂) E = edgeWeight p_L S₁ E * edgeWeight p_L S₂ E :=
  Finset.prod_union hdisj

private lemma edgeWeight_congr_inter {α : Type*} [DecidableEq α] (p_L : ℝ)
    (S E : Finset α) :
    edgeWeight p_L S E = edgeWeight p_L S (E ∩ S) := by
  refine Finset.prod_congr rfl fun e he ↦ ?_
  simp [he]

private lemma sum_edgeWeight_powerset {α : Type*} [DecidableEq α] (p_L : ℝ) (S : Finset α) :
    ∑ E ∈ S.powerset, edgeWeight p_L S E = 1 := by
  induction S using Finset.induction_on with
  | empty => simp [edgeWeight]
  | @insert a S ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have himg : ∑ E ∈ S.powerset.image (insert a), edgeWeight p_L (insert a S) E =
          p_L * ∑ E ∈ S.powerset, edgeWeight p_L S E := by
        rw [Finset.sum_image]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun E hE ↦ ?_
          rw [edgeWeight, Finset.prod_insert ha,
            ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_insert_self a E) h]
          congr 1
          refine Finset.prod_congr rfl fun e he ↦ ?_
          have hne : e ≠ a := fun h ↦ ha (h ▸ he)
          simp [hne]
        · intro E₁ hE₁ E₂ hE₂ h
          have ha1 : a ∉ E₁ := fun h1 ↦ ha (Finset.mem_powerset.mp hE₁ h1)
          have ha2 : a ∉ E₂ := fun h2 ↦ ha (Finset.mem_powerset.mp hE₂ h2)
          ext x
          by_cases hx : x = a
          · subst hx; simp [ha1, ha2]
          · simpa [hx] using Finset.ext_iff.mp h x
      have hrest : ∑ E ∈ S.powerset, edgeWeight p_L (insert a S) E =
          (1 - p_L) * ∑ E ∈ S.powerset, edgeWeight p_L S E := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun E hE ↦ ?_
        have haE : a ∉ E := fun h ↦ ha (Finset.mem_powerset.mp hE h)
        rw [edgeWeight, Finset.prod_insert ha, ite_eq_right_iff.mpr fun h ↦ absurd h haE]
        rfl
      rw [himg, hrest, ih]
      ring
    · rw [Finset.disjoint_left]
      intro E hE1 hE2
      rw [Finset.mem_powerset] at hE1
      rcases Finset.mem_image.mp hE2 with ⟨E', _, rfl⟩
      exact ha (hE1 (Finset.mem_insert_self a E'))

private lemma sum_edgeWeight_union_factor {α : Type*} [DecidableEq α] (p_L : ℝ)
    {S₁ S₂ : Finset α} (hdisj : Disjoint S₁ S₂) (g : Finset α → ℝ)
    (hg : ∀ E ∈ (S₁ ∪ S₂).powerset, g E = g (E ∩ S₁)) :
    ∑ E ∈ (S₁ ∪ S₂).powerset, g E * edgeWeight p_L (S₁ ∪ S₂) E =
      ∑ E₁ ∈ S₁.powerset, g E₁ * edgeWeight p_L S₁ E₁ := by
  induction S₂ using Finset.induction_on generalizing S₁ with
  | empty => simp
  | @insert a S₂ ha ih =>
    have ha1 : a ∉ S₁ := (Finset.disjoint_insert_right.mp hdisj).1
    have hdisj' : Disjoint S₁ S₂ := (Finset.disjoint_insert_right.mp hdisj).2
    have ha12 : a ∉ S₁ ∪ S₂ := Finset.notMem_union.mpr ⟨ha1, ha⟩
    have hunion : S₁ ∪ insert a S₂ = insert a (S₁ ∪ S₂) := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert]; exact or_left_comm
    rw [hunion, Finset.powerset_insert, Finset.sum_union]
    · have himg : ∑ E ∈ (S₁ ∪ S₂).powerset.image (insert a),
            g E * edgeWeight p_L (insert a (S₁ ∪ S₂)) E =
          p_L * ∑ E ∈ (S₁ ∪ S₂).powerset, g E * edgeWeight p_L (S₁ ∪ S₂) E := by
        rw [Finset.sum_image, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun E hE ↦ ?_
          have hEsub : insert a E ∈ (S₁ ∪ insert a S₂).powerset := by
            rw [Finset.mem_powerset, hunion]
            exact Finset.insert_subset_insert a (Finset.mem_powerset.mp hE)
          have hEsub' : E ∈ (S₁ ∪ insert a S₂).powerset := by
            rw [Finset.mem_powerset]
            exact (Finset.mem_powerset.mp hE).trans (Finset.union_subset_union_right
              (Finset.subset_insert a S₂))
          have hgin : g (insert a E) = g E := by
            rw [hg _ hEsub, hg _ hEsub', Finset.insert_inter_of_notMem ha1]
          rw [hgin, edgeWeight, Finset.prod_insert ha12,
            ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_insert_self a E) h]
          have hprod : ∏ e ∈ S₁ ∪ S₂, (if e ∈ insert a E then p_L else 1 - p_L) =
              edgeWeight p_L (S₁ ∪ S₂) E := by
            refine Finset.prod_congr rfl fun e he ↦ ?_
            have hne : e ≠ a := fun h ↦ ha12 (h ▸ he)
            simp [hne]
          rw [hprod]
          ring
        · intro E₁ hE₁ E₂ hE₂ h
          have haE1 : a ∉ E₁ := fun h1 ↦ ha12 (Finset.mem_powerset.mp hE₁ h1)
          have haE2 : a ∉ E₂ := fun h2 ↦ ha12 (Finset.mem_powerset.mp hE₂ h2)
          ext x
          by_cases hx : x = a
          · subst hx; simp [haE1, haE2]
          · simpa [hx] using Finset.ext_iff.mp h x
      have hrest : ∑ E ∈ (S₁ ∪ S₂).powerset,
            g E * edgeWeight p_L (insert a (S₁ ∪ S₂)) E =
          (1 - p_L) * ∑ E ∈ (S₁ ∪ S₂).powerset, g E * edgeWeight p_L (S₁ ∪ S₂) E := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun E hE ↦ ?_
        have haE : a ∉ E := fun h ↦ ha12 (Finset.mem_powerset.mp hE h)
        rw [edgeWeight, Finset.prod_insert ha12, ite_eq_right_iff.mpr fun h ↦ absurd h haE]
        change g E * ((1 - p_L) * edgeWeight p_L (S₁ ∪ S₂) E) = _
        ring
      rw [himg, hrest, ← add_mul, sub_add_cancel, one_mul]
      refine ih hdisj' fun E hE ↦ hg E ?_
      rw [Finset.mem_powerset] at hE ⊢
      exact hE.trans (Finset.union_subset_union_right (Finset.subset_insert a S₂))
    · rw [Finset.disjoint_left]
      intro E hE1 hE2
      rw [Finset.mem_powerset] at hE1
      rcases Finset.mem_image.mp hE2 with ⟨E', _, rfl⟩
      exact ha12 (hE1 (Finset.mem_insert_self a E'))

private def offDiagEdges (n : ℕ) : Finset (Fin (n + 1) × Fin (n + 1)) :=
  Finset.univ.filter (fun e ↦ e.1 ≠ e.2)

private def reachStep {m : ℕ} (E : Finset (Fin (m + 1) × Fin (m + 1)))
    (A : Finset (Fin (m + 1))) : Finset (Fin (m + 1)) :=
  A ∪ A.biUnion (fun u ↦ Finset.univ.filter (fun v ↦ (u, v) ∈ E))

private lemma subset_reachStep {m : ℕ} (E : Finset (Fin (m + 1) × Fin (m + 1)))
    (A : Finset (Fin (m + 1))) : A ⊆ reachStep E A :=
  Finset.subset_union_left

private lemma reachStep_mono {m : ℕ} {E₁ E₂ : Finset (Fin (m + 1) × Fin (m + 1))}
    (hE : E₁ ⊆ E₂) {A₁ A₂ : Finset (Fin (m + 1))} (hA : A₁ ⊆ A₂) :
    reachStep E₁ A₁ ⊆ reachStep E₂ A₂ := by
  intro v hv
  rcases Finset.mem_union.mp hv with hv | hv
  · exact Finset.mem_union_left _ (hA hv)
  · rcases Finset.mem_biUnion.mp hv with ⟨u, hu, huv⟩
    have huv' : (u, v) ∈ E₁ := (Finset.mem_filter.mp huv).2
    exact Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨u, hA hu, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE huv'⟩⟩)

private def reachSet (n : ℕ) (E : Finset (Fin (n + 1) × Fin (n + 1))) : Finset (Fin (n + 1)) :=
  (reachStep E)^[n] {0}

private lemma zero_mem_reachSet (n : ℕ) (E : Finset (Fin (n + 1) × Fin (n + 1))) :
    0 ∈ reachSet n E := by
  have hsub : ∀ t : ℕ, {0} ⊆ (reachStep E)^[t] {0} := by
    intro t
    induction t with
    | zero => exact Finset.Subset.rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (subset_reachStep E _)
  exact hsub n (Finset.mem_singleton_self 0)

private lemma reachStep_reachSet (n : ℕ) (E : Finset (Fin (n + 1) × Fin (n + 1))) :
    reachStep E (reachSet n E) = reachSet n E := by
  by_contra hne
  have hinc : ∀ k ≤ n, (reachStep E)^[k] {0} ⊂ (reachStep E)^[k + 1] {0} := by
    intro k hk
    rw [Function.iterate_succ_apply']
    refine ssubset_iff_subset_ne.mpr ⟨subset_reachStep E _, fun heq ↦ hne ?_⟩
    have hfix : ∀ d : ℕ, (reachStep E)^[k + d] {0} = (reachStep E)^[k] {0} := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        have hstep : (reachStep E)^[k + (d + 1)] {0} =
            reachStep E ((reachStep E)^[k + d] {0}) :=
          Function.iterate_succ_apply' (reachStep E) (k + d) {0}
        rw [hstep, ih, ← heq]
    have hn1 := hfix (n + 1 - k)
    have hn0 := hfix (n - k)
    rw [Nat.add_sub_cancel' (by omega)] at hn1
    rw [Nat.add_sub_cancel' hk] at hn0
    rw [reachSet, ← Function.iterate_succ_apply' (reachStep E) n {0}, hn1, hn0]
  have hcard : ∀ k ≤ n + 1, k + 1 ≤ ((reachStep E)^[k] {0}).card := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' : k ≤ n := by omega
      have hlt := Finset.card_lt_card (hinc k hk')
      have ih' := ih (by omega)
      omega
  have hmax : ((reachStep E)^[n + 1] {0}).card ≤ n + 1 := by
    simpa using Finset.card_le_univ ((reachStep E)^[n + 1] {0})
  have hmin := hcard (n + 1) (le_refl _)
  omega

private lemma mem_reachSet_of_edge {n : ℕ} {E : Finset (Fin (n + 1) × Fin (n + 1))}
    {u v : Fin (n + 1)} (hu : u ∈ reachSet n E) (huv : (u, v) ∈ E) :
    v ∈ reachSet n E := by
  rw [← reachStep_reachSet n E]
  exact Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩⟩)

private noncomputable def sirGraphReachProb (p_L : ℝ) (n j : ℕ) : ℝ :=
  ∑ E ∈ (offDiagEdges n).powerset with ((reachSet n E).erase 0).card = j,
    edgeWeight p_L (offDiagEdges n) E

private lemma sirGraphReachProb_nonneg {p_L : ℝ} (hp0 : 0 ≤ p_L) (hp1 : p_L ≤ 1) (n j : ℕ) :
    0 ≤ sirGraphReachProb p_L n j := by
  refine Finset.sum_nonneg fun E _ ↦ edgeWeight_nonneg hp0 hp1 _ _

private lemma sum_sirGraphReachProb_eq_one (p_L : ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), sirGraphReachProb p_L n j = 1 := by
  have hcard_lt : ∀ E : Finset (Fin (n + 1) × Fin (n + 1)),
      ((reachSet n E).erase 0).card ∈ Finset.range (n + 1) := by
    intro E
    rw [Finset.mem_range]
    have hle : ((reachSet n E).erase 0).card ≤ (Finset.univ.erase (0 : Fin (n + 1))).card :=
      Finset.card_le_card (Finset.erase_subset_erase 0 (Finset.subset_univ _))
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin] at hle
    omega
  unfold sirGraphReachProb
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  have hsingle : ∀ E ∈ (offDiagEdges n).powerset,
      ∑ j ∈ Finset.range (n + 1),
        (if ((reachSet n E).erase 0).card = j then edgeWeight p_L (offDiagEdges n) E else 0) =
      edgeWeight p_L (offDiagEdges n) E := by
    intro E _
    rw [Finset.sum_ite_eq]
    simp [hcard_lt E]
  rw [Finset.sum_congr rfl hsingle]
  exact sum_edgeWeight_powerset p_L (offDiagEdges n)

private lemma sirGraphReachProb_le_one {p_L : ℝ} (hp0 : 0 ≤ p_L) (hp1 : p_L ≤ 1) (n j : ℕ) :
    sirGraphReachProb p_L n j ≤ 1 := by
  by_cases hj : j ≤ n
  · have hmem : j ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum (f := fun i ↦ sirGraphReachProb p_L n i)
      (fun i _ ↦ sirGraphReachProb_nonneg hp0 hp1 n i) hmem
    linarith [sum_sirGraphReachProb_eq_one p_L n]
  · have hzero : sirGraphReachProb p_L n j = 0 := by
      unfold sirGraphReachProb
      refine Finset.sum_eq_zero fun E hE ↦ ?_
      have hcard : ((reachSet n E).erase 0).card = j := (Finset.mem_filter.mp hE).2
      have hle : ((reachSet n E).erase 0).card ≤ (Finset.univ.erase (0 : Fin (n + 1))).card :=
        Finset.card_le_card (Finset.erase_subset_erase 0 (Finset.subset_univ _))
      rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin] at hle
      omega
    linarith

private lemma reachSet_eq_iff_inter_and_out {n : ℕ}
    {E : Finset (Fin (n + 1) × Fin (n + 1))} {V₀ : Finset (Fin (n + 1))} (h0 : 0 ∈ V₀) :
    reachSet n E = V₀ ↔
      reachSet n (E ∩ (V₀ ×ˢ V₀)) = V₀ ∧
        E ∩ (V₀ ×ˢ (Finset.univ \ V₀)) = ∅ := by
  constructor
  · intro hEq
    refine ⟨?_, ?_⟩
    · have hstep : ∀ t : ℕ, (reachStep E)^[t] {0} ⊆ V₀ →
          (reachStep (E ∩ (V₀ ×ˢ V₀)))^[t] {0} = (reachStep E)^[t] {0} := by
        intro t ht
        induction t with
        | zero => rfl
        | succ t ih =>
          have ht0 : (reachStep E)^[t] {0} ⊆ V₀ := by
            intro x hx
            apply ht
            rw [Function.iterate_succ_apply']
            exact subset_reachStep E _ hx
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih ht0]
          apply Finset.Subset.antisymm
          · exact reachStep_mono Finset.inter_subset_left Finset.Subset.rfl
          · intro v hv
            rcases Finset.mem_union.mp hv with hv | hv
            · exact Finset.mem_union_left _ hv
            · rcases Finset.mem_biUnion.mp hv with ⟨u, hu, huv⟩
              have huvE : (u, v) ∈ E := (Finset.mem_filter.mp huv).2
              have hvV : v ∈ V₀ := ht (by
                rw [Function.iterate_succ_apply']
                exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, hu, huv⟩))
              refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, hu, ?_⟩)
              rw [Finset.mem_filter]
              exact ⟨Finset.mem_univ _, Finset.mem_inter.mpr
                ⟨huvE, Finset.mem_product.mpr ⟨ht0 hu, hvV⟩⟩⟩
      have hsub : (reachStep E)^[n] {0} ⊆ V₀ := by rw [← reachSet, hEq]
      rw [reachSet, hstep n hsub, ← reachSet, hEq]
    · rw [Finset.eq_empty_iff_forall_notMem]
      rintro ⟨u, v⟩ he
      rcases Finset.mem_inter.mp he with ⟨heE, heP⟩
      rcases Finset.mem_product.mp heP with ⟨huV, hvnot⟩
      have huR : u ∈ reachSet n E := hEq ▸ huV
      have hvR : v ∈ reachSet n E := mem_reachSet_of_edge huR heE
      rw [hEq] at hvR
      exact (Finset.mem_sdiff.mp hvnot).2 hvR
  · rintro ⟨hIn, hOut⟩
    have hsub1 : V₀ ⊆ reachSet n E := by
      have hmono_iter : ∀ t : ℕ,
          (reachStep (E ∩ (V₀ ×ˢ V₀)))^[t] {0} ⊆ (reachStep E)^[t] {0} := by
        intro t
        induction t with
        | zero => exact Finset.Subset.rfl
        | succ t ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          exact reachStep_mono Finset.inter_subset_left ih
      rw [← hIn, reachSet, reachSet]
      exact hmono_iter n
    have hsub2 : ∀ t : ℕ, (reachStep E)^[t] {0} ⊆ V₀ := by
      intro t
      induction t with
      | zero => simpa using Finset.singleton_subset_iff.mpr h0
      | succ t ih =>
        rw [Function.iterate_succ_apply']
        intro v hv
        rcases Finset.mem_union.mp hv with hv | hv
        · exact ih hv
        · rcases Finset.mem_biUnion.mp hv with ⟨u, hu, huv⟩
          have huvE : (u, v) ∈ E := (Finset.mem_filter.mp huv).2
          by_contra hvV
          have hmem : (u, v) ∈ E ∩ (V₀ ×ˢ (Finset.univ \ V₀)) :=
            Finset.mem_inter.mpr ⟨huvE, Finset.mem_product.mpr
              ⟨ih hu, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvV⟩⟩⟩
          rw [hOut] at hmem
          simp at hmem
    exact Finset.Subset.antisymm (hsub2 n) hsub1

private lemma reachSet_stabilizes_of_card_le {n m : ℕ}
    (E : Finset (Fin (n + 1) × Fin (n + 1))) (V₀ : Finset (Fin (n + 1)))
    (h0 : 0 ∈ V₀) (hE : E ⊆ V₀ ×ˢ V₀) (hm : V₀.card ≤ m + 1) :
    (reachStep E)^[m] {0} ⊆ V₀ ∧ ((reachStep E)^[m] {0} = V₀ ↔ reachSet n E = V₀) := by
  have hsub : ∀ t : ℕ, (reachStep E)^[t] {0} ⊆ V₀ := by
    intro t
    induction t with
    | zero => simpa using Finset.singleton_subset_iff.mpr h0
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      intro v hv
      rcases Finset.mem_union.mp hv with hv | hv
      · exact ih hv
      · rcases Finset.mem_biUnion.mp hv with ⟨u, hu, huv⟩
        have huvE : (u, v) ∈ E := (Finset.mem_filter.mp huv).2
        exact (Finset.mem_product.mp (hE huvE)).2
  refine ⟨hsub m, ?_⟩
  have hstab : ∀ a b : ℕ, (reachStep E)^[a] {0} = (reachStep E)^[a + 1] {0} →
      a ≤ b → (reachStep E)^[b] {0} = (reachStep E)^[a] {0} := by
    intro a b heq hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← add_assoc, Function.iterate_succ_apply', ih (Nat.le_add_right a d),
        ← Function.iterate_succ_apply' (reachStep E) a {0}, ← heq]
  have hmin : ∃ k ≤ m, (reachStep E)^[k] {0} = (reachStep E)^[k + 1] {0} := by
    by_contra hno
    push Not at hno
    have hcard : ∀ k ≤ m + 1, k + 1 ≤ ((reachStep E)^[k] {0}).card := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hk' : k ≤ m := by omega
        have hlt : ((reachStep E)^[k] {0}).card < ((reachStep E)^[k + 1] {0}).card := by
          rw [Function.iterate_succ_apply']
          have hne_k : (reachStep E)^[k] {0} ≠ reachStep E ((reachStep E)^[k] {0}) := by
            simpa [Function.iterate_succ_apply'] using hno k hk'
          exact Finset.card_lt_card
            (ssubset_iff_subset_ne.mpr ⟨subset_reachStep E _, hne_k⟩)
        have ih' := ih (by omega)
        omega
    have hmax : ((reachStep E)^[m + 1] {0}).card ≤ V₀.card := Finset.card_le_card (hsub (m + 1))
    have hmin' := hcard (m + 1) (le_refl _)
    omega
  rcases hmin with ⟨k, hkm, hkeq⟩
  have hm_eq : (reachStep E)^[m] {0} = (reachStep E)^[k] {0} := hstab k m hkeq hkm
  have hmono_k : ∀ t : ℕ, k ≤ t → (reachStep E)^[t] {0} = (reachStep E)^[k] {0} :=
    fun t ht ↦ hstab k t hkeq ht
  by_cases hkn : k ≤ n
  · rw [reachSet, hm_eq, hmono_k n hkn]
  · have hnk : n ≤ k := by omega
    constructor
    · intro hV
      have hfix_n := reachStep_reachSet n E
      have hstab_n : ∀ d : ℕ, (reachStep E)^[n + d] {0} = (reachStep E)^[n] {0} := by
        intro d
        induction d with
        | zero => simp
        | succ d ih =>
          rw [← add_assoc, Function.iterate_succ_apply', ih, ← reachSet, hfix_n]
      have hk_eq_n := hstab_n (k - n)
      rw [Nat.add_sub_cancel' hnk] at hk_eq_n
      rw [← hV, hm_eq, hk_eq_n, reachSet]
    · intro hV
      have hfix_n := reachStep_reachSet n E
      have hstab_n : ∀ d : ℕ, (reachStep E)^[n + d] {0} = (reachStep E)^[n] {0} := by
        intro d
        induction d with
        | zero => simp
        | succ d ih =>
          rw [← add_assoc, Function.iterate_succ_apply', ih, ← reachSet, hfix_n]
      have hk_eq_n := hstab_n (k - n)
      rw [Nat.add_sub_cancel' hnk] at hk_eq_n
      rw [hm_eq, hk_eq_n, ← reachSet, hV]

private lemma prob_reachSet_eq_singleton {p_L : ℝ} {n : ℕ}
    {V₀ : Finset (Fin (n + 1))} (h0 : 0 ∈ V₀) :
    ∑ E ∈ (offDiagEdges n).powerset with reachSet n E = V₀, edgeWeight p_L (offDiagEdges n) E =
      (1 - p_L) ^ (V₀.card * (n + 1 - V₀.card)) *
        sirGraphReachProb p_L (V₀.card - 1) (V₀.card - 1) := by
  let S₁ : Finset (Fin (n + 1) × Fin (n + 1)) := offDiagEdges n ∩ (V₀ ×ˢ V₀)
  let S₂ : Finset (Fin (n + 1) × Fin (n + 1)) := V₀ ×ˢ (Finset.univ \ V₀)
  let S₃ : Finset (Fin (n + 1) × Fin (n + 1)) := offDiagEdges n \ (S₁ ∪ S₂)
  have hS₂_sub : S₂ ⊆ offDiagEdges n := by
    intro e he
    rcases Finset.mem_product.mp he with ⟨h1, h2⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun heq ↦ ?_⟩
    exact (Finset.mem_sdiff.mp h2).2 (heq ▸ h1)
  have hdisj₁₂ : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    have hv1 := (Finset.mem_product.mp (Finset.mem_inter.mp h1).2).2
    have hv2 := (Finset.mem_sdiff.mp (Finset.mem_product.mp h2).2).2
    exact hv2 hv1
  have hdisj₁₂_₃ : Disjoint (S₁ ∪ S₂) S₃ := disjoint_sdiff_self_right
  have hunion : S₁ ∪ S₂ ∪ S₃ = offDiagEdges n := by
    rw [Finset.union_sdiff_of_subset]
    exact Finset.union_subset Finset.inter_subset_left hS₂_sub
  have hg_factor : ∑ E ∈ (offDiagEdges n).powerset,
        (if reachSet n (E ∩ (V₀ ×ˢ V₀)) = V₀ ∧ E ∩ (V₀ ×ˢ (Finset.univ \ V₀)) = ∅
          then (1 : ℝ) else 0) * edgeWeight p_L (offDiagEdges n) E =
      ∑ E₁₂ ∈ (S₁ ∪ S₂).powerset,
        (if reachSet n (E₁₂ ∩ (V₀ ×ˢ V₀)) = V₀ ∧ E₁₂ ∩ (V₀ ×ˢ (Finset.univ \ V₀)) = ∅
          then (1 : ℝ) else 0) * edgeWeight p_L (S₁ ∪ S₂) E₁₂ := by
    rw [← hunion]
    refine sum_edgeWeight_union_factor p_L hdisj₁₂_₃
      (fun E ↦ if reachSet n (E ∩ (V₀ ×ˢ V₀)) = V₀ ∧ E ∩ (V₀ ×ˢ (Finset.univ \ V₀)) = ∅
        then (1 : ℝ) else 0) ?_
    · intro E hE
      have heq1 : (E ∩ (S₁ ∪ S₂)) ∩ (V₀ ×ˢ V₀) = E ∩ (V₀ ×ˢ V₀) := by
        ext e
        simp only [Finset.mem_inter, Finset.mem_union, S₁, offDiagEdges, Finset.mem_filter,
          Finset.mem_univ, true_and, S₂]
        constructor
        · rintro ⟨⟨heE, _⟩, heV⟩; exact ⟨heE, heV⟩
        · rintro ⟨heE, heV⟩
          have hne : e.1 ≠ e.2 := by
            rw [Finset.mem_powerset] at hE
            have heOff := hunion ▸ hE heE
            exact (Finset.mem_filter.mp heOff).2
          exact ⟨⟨heE, Or.inl ⟨hne, heV⟩⟩, heV⟩
      have heq2 : (E ∩ (S₁ ∪ S₂)) ∩ (V₀ ×ˢ (Finset.univ \ V₀)) =
          E ∩ (V₀ ×ˢ (Finset.univ \ V₀)) := by
        ext e
        simp only [Finset.mem_inter, Finset.mem_union, S₂]
        tauto
      rw [heq1, heq2]
  have hLHS : ∑ E ∈ (offDiagEdges n).powerset with reachSet n E = V₀,
        edgeWeight p_L (offDiagEdges n) E =
      ∑ E ∈ (offDiagEdges n).powerset,
        (if reachSet n (E ∩ (V₀ ×ˢ V₀)) = V₀ ∧ E ∩ (V₀ ×ˢ (Finset.univ \ V₀)) = ∅
          then (1 : ℝ) else 0) * edgeWeight p_L (offDiagEdges n) E := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun E _ ↦ ?_
    by_cases hreach : reachSet n E = V₀
    · have hR := (reachSet_eq_iff_inter_and_out h0).mp hreach
      simp [hreach, hR.1, hR.2]
    · have hR : ¬ (reachSet n (E ∩ (V₀ ×ˢ V₀)) = V₀ ∧ E ∩ (V₀ ×ˢ (Finset.univ \ V₀)) = ∅) :=
        fun h ↦ hreach ((reachSet_eq_iff_inter_and_out h0).mpr h)
      simp [hreach, hR]
  have hS₁₂ : ∑ E₁₂ ∈ (S₁ ∪ S₂).powerset,
        (if reachSet n (E₁₂ ∩ (V₀ ×ˢ V₀)) = V₀ ∧ E₁₂ ∩ (V₀ ×ˢ (Finset.univ \ V₀)) = ∅
          then (1 : ℝ) else 0) * edgeWeight p_L (S₁ ∪ S₂) E₁₂ =
      (1 - p_L) ^ (V₀.card * (n + 1 - V₀.card)) *
        ∑ E₁ ∈ S₁.powerset with reachSet n E₁ = V₀, edgeWeight p_L S₁ E₁ := by
    have hsplit : ∑ E₁₂ ∈ (S₁ ∪ S₂).powerset,
          (if reachSet n (E₁₂ ∩ (V₀ ×ˢ V₀)) = V₀ ∧ E₁₂ ∩ (V₀ ×ˢ (Finset.univ \ V₀)) = ∅
            then (1 : ℝ) else 0) * edgeWeight p_L (S₁ ∪ S₂) E₁₂ =
        ∑ E₁ ∈ S₁.powerset,
          (if reachSet n E₁ = V₀ then (1 : ℝ) else 0) *
            edgeWeight p_L S₁ E₁ * edgeWeight p_L S₂ ∅ := by
      have hite1 : ∀ E₁₂ : Finset (Fin (n + 1) × Fin (n + 1)),
          (if reachSet n (E₁₂ ∩ (V₀ ×ˢ V₀)) = V₀ ∧ E₁₂ ∩ (V₀ ×ˢ (Finset.univ \ V₀)) = ∅
            then (1 : ℝ) else 0) * edgeWeight p_L (S₁ ∪ S₂) E₁₂ =
          if reachSet n (E₁₂ ∩ (V₀ ×ˢ V₀)) = V₀ ∧ E₁₂ ∩ (V₀ ×ˢ (Finset.univ \ V₀)) = ∅
            then edgeWeight p_L (S₁ ∪ S₂) E₁₂ else 0 := fun _ ↦ by split_ifs <;> ring
      have hite2 : ∀ E₁ : Finset (Fin (n + 1) × Fin (n + 1)),
          (if reachSet n E₁ = V₀ then (1 : ℝ) else 0) *
            edgeWeight p_L S₁ E₁ * edgeWeight p_L S₂ ∅ =
          if reachSet n E₁ = V₀ then edgeWeight p_L S₁ E₁ * edgeWeight p_L S₂ ∅ else 0 :=
        fun _ ↦ by split_ifs <;> ring
      simp_rw [hite1, hite2]
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      refine Finset.sum_bij (fun E₁₂ _ ↦ E₁₂) ?_ ?_ ?_ ?_
      · intro E₁₂ hE
        rcases Finset.mem_filter.mp hE with ⟨hEsub, hreach, hE2⟩
        have hE₁₂sub : E₁₂ ⊆ S₁ := by
          rw [Finset.mem_powerset] at hEsub
          intro e he
          rcases Finset.mem_union.mp (hEsub he) with h1 | h2
          · exact h1
          · exfalso
            have hmem : e ∈ E₁₂ ∩ S₂ := Finset.mem_inter.mpr ⟨he, h2⟩
            rw [show S₂ = V₀ ×ˢ (Finset.univ \ V₀) from rfl, hE2] at hmem
            simp at hmem
        have hinter : E₁₂ ∩ (V₀ ×ˢ V₀) = E₁₂ :=
          Finset.inter_eq_left.mpr (hE₁₂sub.trans Finset.inter_subset_right)
        rw [hinter] at hreach
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hE₁₂sub, hreach⟩
      · intro _ _ _ _ h; exact h
      · intro E₁ hE₁
        rcases Finset.mem_filter.mp hE₁ with ⟨hE₁_pw, hreach⟩
        have hE₁sub := Finset.mem_powerset.mp hE₁_pw
        have hE₁_inter : E₁ ∩ (V₀ ×ˢ V₀) = E₁ :=
          Finset.inter_eq_left.mpr (hE₁sub.trans Finset.inter_subset_right)
        have hE₁_out : E₁ ∩ S₂ = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro e he
          rcases Finset.mem_inter.mp he with ⟨he1, he2⟩
          exact Finset.disjoint_left.mp hdisj₁₂ (hE₁sub he1) he2
        exact ⟨E₁, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          (hE₁sub.trans Finset.subset_union_left), by simpa [hE₁_inter, hE₁_out, S₂] using hreach⟩,
          rfl⟩
      · intro E₁₂ hE
        rcases Finset.mem_filter.mp hE with ⟨_, _, hE2⟩
        rw [edgeWeight_union p_L hdisj₁₂, edgeWeight_congr_inter p_L S₂ E₁₂,
          show S₂ = V₀ ×ˢ (Finset.univ \ V₀) from rfl, hE2]
    rw [hsplit]
    have hw2 : edgeWeight p_L S₂ ∅ = (1 - p_L) ^ (V₀.card * (n + 1 - V₀.card)) := by
      rw [edgeWeight]
      simp only [Finset.notMem_empty, ↓reduceIte, Finset.prod_const]
      have hcardS2 : S₂.card = V₀.card * (n + 1 - V₀.card) := by
        rw [Finset.card_product, Finset.card_sdiff_of_subset (Finset.subset_univ V₀),
          Finset.card_univ, Fintype.card_fin]
      rw [hcardS2]
    rw [hw2, mul_comm, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun E₁ _ ↦ by split_ifs <;> ring
  -- Now relate ∑ E₁ ∈ S₁.powerset with reachSet n E₁ = V₀ to sirGraphReachProb
  have hVcard : 1 ≤ V₀.card := Finset.card_pos.mpr ⟨0, h0⟩
  set j : ℕ := V₀.card - 1
  have hj_eq : j + 1 = V₀.card := Nat.sub_add_cancel hVcard
  have hbij_V : ∃ e : Fin (j + 1) ≃ V₀, e 0 = ⟨0, h0⟩ := by
    have hV0_card : (V₀.erase 0).card = j := by
      rw [Finset.card_erase_of_mem h0]
    let e0 : Fin j ≃ (V₀.erase 0) :=
      ((V₀.erase 0).equivFin.trans (Equiv.cast (congrArg Fin hV0_card))).symm
    refine ⟨{
      toFun := fun i ↦ if hi : i = 0 then ⟨0, h0⟩
        else ⟨(e0 ⟨i.1 - 1, by omega⟩).1, Finset.mem_of_mem_erase (e0 ⟨i.1 - 1, by omega⟩).2⟩
      invFun := fun v ↦ if hv : v.1 = 0 then 0 else
        ⟨(e0.symm ⟨v.1, Finset.mem_erase.mpr ⟨hv, v.2⟩⟩).1 + 1, by
          have := (e0.symm ⟨v.1, Finset.mem_erase.mpr ⟨hv, v.2⟩⟩).2
          omega⟩
      left_inv := fun i ↦ by
        by_cases hi : i = 0
        · subst hi; simp
        · simp only [hi, ↓reduceDIte]
          have hne0 : (e0 ⟨i.1 - 1, by omega⟩).1 ≠ 0 :=
            (Finset.mem_erase.mp (e0 ⟨i.1 - 1, by omega⟩).2).1
          simp only [hne0, ↓reduceDIte]
          ext
          simp only
          have := e0.symm_apply_apply ⟨i.1 - 1, by omega⟩
          have hmem_e0 : ↑(e0 ⟨i.1 - 1, by omega⟩) ∈ V₀.erase 0 :=
            Finset.mem_erase.mpr ⟨hne0, Finset.mem_of_mem_erase (e0 ⟨i.1 - 1, by omega⟩).2⟩
          have hidx : (e0.symm ⟨↑(e0 ⟨i.1 - 1, by omega⟩), hmem_e0⟩).1 = i.1 - 1 := by
            have hsub : (⟨↑(e0 ⟨i.1 - 1, by omega⟩), hmem_e0⟩ : ↥(V₀.erase 0)) =
                e0 ⟨i.1 - 1, by omega⟩ := by ext; rfl
            rw [hsub, e0.symm_apply_apply]
          rw [hidx]
          have hi1 : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
          omega
      right_inv := fun v ↦ by
        by_cases hv : v.1 = 0
        · simp only [hv, ↓reduceDIte]
          exact Subtype.ext hv.symm
        · simp only [hv, ↓reduceDIte]
          have hne0 : (⟨(e0.symm ⟨v.1, Finset.mem_erase.mpr ⟨hv, v.2⟩⟩).1 + 1, by
              have := (e0.symm ⟨v.1, Finset.mem_erase.mpr ⟨hv, v.2⟩⟩).2
              omega⟩ : Fin (j + 1)) ≠ 0 := by
            intro h; have := congrArg Fin.val h; simp at this
          simp only [hne0, ↓reduceDIte]
          ext
          simp only [Nat.add_sub_cancel]
          have hsub : (⟨(e0.symm ⟨v.1, Finset.mem_erase.mpr ⟨hv, v.2⟩⟩).1, by
            have := (e0.symm ⟨v.1, Finset.mem_erase.mpr ⟨hv, v.2⟩⟩).2; omega⟩ : Fin j) =
            e0.symm ⟨v.1, Finset.mem_erase.mpr ⟨hv, v.2⟩⟩ := by ext; rfl
          rw [hsub, e0.apply_symm_apply]
    }, by simp⟩
  rcases hbij_V with ⟨eV, heV0⟩
  let mapEdge : Fin (j + 1) × Fin (j + 1) → Fin (n + 1) × Fin (n + 1) :=
    fun p ↦ ((eV p.1).1, (eV p.2).1)
  have hmapInj : Function.Injective mapEdge := by
    intro p q h
    have h1 := Subtype.ext (congrArg Prod.fst h)
    have h2 := Subtype.ext (congrArg Prod.snd h)
    exact Prod.ext (eV.injective h1) (eV.injective h2)
  have hmapS₁ : (offDiagEdges j).map ⟨mapEdge, hmapInj⟩ = S₁ := by
    ext p
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, offDiagEdges, Finset.mem_filter,
      Finset.mem_univ, true_and, S₁, Finset.mem_inter, Finset.mem_product]
    constructor
    · rintro ⟨⟨a, b⟩, hab, rfl⟩
      exact ⟨fun heq ↦ hab (eV.injective (Subtype.ext heq)), (eV a).2, (eV b).2⟩
    · rintro ⟨hne, h1, h2⟩
      refine ⟨(eV.symm ⟨p.1, h1⟩, eV.symm ⟨p.2, h2⟩), ?_, ?_⟩
      · intro heq
        have := congrArg (fun x ↦ (eV x).1) heq
        simp only [eV.apply_symm_apply] at this
        exact hne this
      · simp [mapEdge]
  have hS₁_eq : ∑ E₁ ∈ S₁.powerset with reachSet n E₁ = V₀, edgeWeight p_L S₁ E₁ =
      sirGraphReachProb p_L j j := by
    unfold sirGraphReachProb
    symm
    refine Finset.sum_bij (fun E _ ↦ E.map ⟨mapEdge, hmapInj⟩) ?_ ?_ ?_ ?_
    · intro E hE
      rcases Finset.mem_filter.mp hE with ⟨hEsub, hcard⟩
      have hreach_univ : reachSet j E = Finset.univ := by
        have hsub : (reachSet j E).erase 0 ⊆ Finset.univ.erase 0 :=
          Finset.erase_subset_erase 0 (Finset.subset_univ _)
        have hcard_univ : (Finset.univ.erase (0 : Fin (j + 1))).card = j := by simp
        have heq_erase : (reachSet j E).erase 0 = Finset.univ.erase 0 :=
          Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hcard_univ])
        ext x
        by_cases hx : x = 0
        · subst hx; simp [zero_mem_reachSet]
        · have : x ∈ (reachSet j E).erase 0 := by
            rw [heq_erase]
            exact Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩
          simp [Finset.mem_of_mem_erase this]
      have hE1_sub : E.map ⟨mapEdge, hmapInj⟩ ⊆ S₁ := by
        rw [← hmapS₁]
        exact Finset.map_subset_map.mpr (Finset.mem_powerset.mp hEsub)
      have hstep_comm : ∀ t : ℕ,
          (reachStep (E.map ⟨mapEdge, hmapInj⟩))^[t] {0} =
            ((reachStep E)^[t] {0}).map
              ⟨fun x ↦ (eV x).1, fun _ _ h ↦ eV.injective (Subtype.ext h)⟩ := by
        intro t
        induction t with
        | zero =>
          ext v
          simp only [Function.iterate_zero, id_eq, Finset.mem_singleton, Finset.mem_map]
          constructor
          · rintro rfl
            exact ⟨0, rfl, by change (eV 0).1 = 0; rw [heV0]⟩
          · rintro ⟨x, rfl, hxv⟩
            change (eV 0).1 = v at hxv
            rw [← hxv, heV0]
        | succ t ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
          ext v
          simp only [reachStep, Finset.mem_union, Finset.mem_biUnion, Finset.mem_map,
            Function.Embedding.coeFn_mk, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro (⟨x, hx, rfl⟩ | ⟨u, ⟨x, hx, rfl⟩, ⟨a, b⟩, hab, hmap⟩)
            · exact ⟨x, Or.inl hx, rfl⟩
            · simp only [mapEdge, Prod.mk.injEq] at hmap
              have hax : a = x := eV.injective (Subtype.ext hmap.1)
              subst hax
              exact ⟨b, Or.inr ⟨a, hx, hab⟩, hmap.2⟩
          · rintro ⟨y, hy | ⟨a, ha, hab⟩, rfl⟩
            · exact Or.inl ⟨y, hy, rfl⟩
            · exact Or.inr ⟨(eV a).1, ⟨a, ha, rfl⟩, (a, y), hab, rfl⟩
      have hfin : (reachStep (E.map ⟨mapEdge, hmapInj⟩))^[j] {0} = V₀ := by
        rw [hstep_comm j, ← reachSet, hreach_univ]
        ext v
        simp only [Finset.mem_map, Finset.mem_univ, true_and]
        exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ (eV x).2,
          fun hv ↦ ⟨eV.symm ⟨v, hv⟩, congrArg Subtype.val (eV.apply_symm_apply ⟨v, hv⟩)⟩⟩
      have hstab := (reachSet_stabilizes_of_card_le (m := j) (E.map ⟨mapEdge, hmapInj⟩) V₀ h0
        (hE1_sub.trans Finset.inter_subset_right) (by omega)).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hE1_sub, hstab.mp hfin⟩
    · intro E₁ _ E₂ _ h
      exact Finset.map_injective ⟨mapEdge, hmapInj⟩ h
    · intro E₁ hE₁
      rcases Finset.mem_filter.mp hE₁ with ⟨hE₁sub, hreach⟩
      rw [Finset.mem_powerset, ← hmapS₁] at hE₁sub
      have hE_pre : ∃ E ⊆ offDiagEdges j, E.map ⟨mapEdge, hmapInj⟩ = E₁ := by
        refine ⟨(offDiagEdges j).filter (fun e ↦ mapEdge e ∈ E₁), Finset.filter_subset _ _, ?_⟩
        ext p
        simp only [Finset.mem_map, Finset.mem_filter, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨e, ⟨_, he1⟩, rfl⟩; exact he1
        · intro hp
          rcases Finset.mem_map.mp (hE₁sub hp) with ⟨e, he, rfl⟩
          exact ⟨e, ⟨he, hp⟩, rfl⟩
      rcases hE_pre with ⟨E, hEsub, rfl⟩
      have hstep_comm : ∀ t : ℕ,
          (reachStep (E.map ⟨mapEdge, hmapInj⟩))^[t] {0} =
            ((reachStep E)^[t] {0}).map
              ⟨fun x ↦ (eV x).1, fun _ _ h ↦ eV.injective (Subtype.ext h)⟩ := by
        intro t
        induction t with
        | zero =>
          ext v
          simp only [Function.iterate_zero, id_eq, Finset.mem_singleton, Finset.mem_map]
          constructor
          · rintro rfl
            exact ⟨0, rfl, by change (eV 0).1 = 0; rw [heV0]⟩
          · rintro ⟨x, rfl, hxv⟩
            change (eV 0).1 = v at hxv
            rw [← hxv, heV0]
        | succ t ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
          ext v
          simp only [reachStep, Finset.mem_union, Finset.mem_biUnion, Finset.mem_map,
            Function.Embedding.coeFn_mk, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro (⟨x, hx, rfl⟩ | ⟨u, ⟨x, hx, rfl⟩, ⟨a, b⟩, hab, hmap⟩)
            · exact ⟨x, Or.inl hx, rfl⟩
            · simp only [mapEdge, Prod.mk.injEq] at hmap
              have hax : a = x := eV.injective (Subtype.ext hmap.1)
              subst hax
              exact ⟨b, Or.inr ⟨a, hx, hab⟩, hmap.2⟩
          · rintro ⟨y, hy | ⟨a, ha, hab⟩, rfl⟩
            · exact Or.inl ⟨y, hy, rfl⟩
            · exact Or.inr ⟨(eV a).1, ⟨a, ha, rfl⟩, (a, y), hab, rfl⟩
      have hstab := (reachSet_stabilizes_of_card_le (m := j) (E.map ⟨mapEdge, hmapInj⟩) V₀ h0
        ((Finset.map_subset_map.mpr hEsub).trans (hmapS₁.subset.trans Finset.inter_subset_right))
        (by omega)).2
      have hfin : (reachStep (E.map ⟨mapEdge, hmapInj⟩))^[j] {0} = V₀ := hstab.mpr hreach
      rw [hstep_comm j, ← reachSet] at hfin
      have huniv : reachSet j E = Finset.univ := by
        ext x
        simp only [Finset.mem_univ, iff_true]
        have hxV : (eV x).1 ∈ (reachSet j E).map
            ⟨fun x ↦ (eV x).1, fun _ _ h ↦ eV.injective (Subtype.ext h)⟩ :=
          hfin.symm ▸ (eV x).2
        rw [Finset.mem_map] at hxV
        rcases hxV with ⟨y, hy, hyx⟩
        have hy_eq : y = x := eV.injective (Subtype.ext hyx)
        exact hy_eq ▸ hy
      have hcard : ((reachSet j E).erase 0).card = j := by
        rw [huniv, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin]
        simp
      exact ⟨E, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hEsub, hcard⟩, rfl⟩
    · intro E _
      rw [edgeWeight, edgeWeight, ← hmapS₁, Finset.prod_map]
      refine Finset.prod_congr rfl fun e _ ↦ ?_
      simp
  rw [Finset.sum_filter]
  calc
    ∑ E ∈ (offDiagEdges n).powerset,
        (if reachSet n E = V₀ then edgeWeight p_L (offDiagEdges n) E else 0)
      = ∑ E ∈ (offDiagEdges n).powerset,
          (if reachSet n E = V₀ then (1 : ℝ) else 0) * edgeWeight p_L (offDiagEdges n) E := by
        refine Finset.sum_congr rfl fun E _ ↦ by split_ifs <;> ring
    _ = ∑ E ∈ (offDiagEdges n).powerset,
          (if reachSet n (E ∩ (V₀ ×ˢ V₀)) = V₀ ∧ E ∩ (V₀ ×ˢ (Finset.univ \ V₀)) = ∅
            then (1 : ℝ) else 0) * edgeWeight p_L (offDiagEdges n) E := by
        refine Finset.sum_congr rfl fun E _ ↦ ?_
        by_cases hreach : reachSet n E = V₀
        · have hR := (reachSet_eq_iff_inter_and_out h0).mp hreach
          simp [hreach, hR.1, hR.2]
        · have hR : ¬ (reachSet n (E ∩ (V₀ ×ˢ V₀)) = V₀ ∧ E ∩ (V₀ ×ˢ (Finset.univ \ V₀)) = ∅) :=
            fun h ↦ hreach ((reachSet_eq_iff_inter_and_out h0).mpr h)
          simp [hreach, hR]
    _ = ∑ E₁₂ ∈ (S₁ ∪ S₂).powerset,
          (if reachSet n (E₁₂ ∩ (V₀ ×ˢ V₀)) = V₀ ∧ E₁₂ ∩ (V₀ ×ˢ (Finset.univ \ V₀)) = ∅
            then (1 : ℝ) else 0) * edgeWeight p_L (S₁ ∪ S₂) E₁₂ := hg_factor
    _ = (1 - p_L) ^ (V₀.card * (n + 1 - V₀.card)) *
          ∑ E₁ ∈ S₁.powerset with reachSet n E₁ = V₀, edgeWeight p_L S₁ E₁ := hS₁₂
    _ = (1 - p_L) ^ (V₀.card * (n + 1 - V₀.card)) * sirGraphReachProb p_L j j := by
        rw [hS₁_eq]

private lemma sirGraphReachProb_eq_mul_diag (p_L : ℝ) {n j : ℕ} (hj : j ≤ n) :
    sirGraphReachProb p_L n j =
      (n.choose j : ℝ) * sirGraphReachProb p_L j j * (1 - p_L) ^ ((j + 1) * (n - j)) := by
  let nonZero : Finset (Fin (n + 1)) := Finset.univ.erase 0
  have hnz_card : nonZero.card = n := by simp [nonZero]
  have hfiber : sirGraphReachProb p_L n j =
      ∑ T₀ ∈ nonZero.powersetCard j,
        ∑ E ∈ (offDiagEdges n).powerset with reachSet n E = insert 0 T₀,
          edgeWeight p_L (offDiagEdges n) E := by
    unfold sirGraphReachProb
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun E ↦ (reachSet n E).erase 0)
      (s := (offDiagEdges n).powerset.filter (fun E ↦ ((reachSet n E).erase 0).card = j))
      (t := nonZero.powersetCard j)]
    · refine Finset.sum_congr rfl fun T₀ hT₀ ↦ ?_
      have hT0sub : T₀ ⊆ nonZero := (Finset.mem_powersetCard.mp hT₀).1
      have h0not : 0 ∉ T₀ := fun h ↦ (Finset.mem_erase.mp (hT0sub h)).1 rfl
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext E
      simp only [Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨⟨hE, hcard⟩, hEq⟩
        refine ⟨hE, ?_⟩
        rw [← hEq, Finset.insert_erase (zero_mem_reachSet n E)]
      · rintro ⟨hE, hEq⟩
        have hEr : (reachSet n E).erase 0 = T₀ := by
          rw [hEq, Finset.erase_insert h0not]
        exact ⟨⟨hE, hEr ▸ (Finset.mem_powersetCard.mp hT₀).2⟩, hEr⟩
    · intro E hE
      rw [Finset.mem_filter] at hE
      refine Finset.mem_powersetCard.mpr ⟨?_, hE.2⟩
      intro x hx
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ _⟩
  rw [hfiber]
  have hterm : ∀ T₀ ∈ nonZero.powersetCard j,
      ∑ E ∈ (offDiagEdges n).powerset with reachSet n E = insert 0 T₀,
        edgeWeight p_L (offDiagEdges n) E =
      (1 - p_L) ^ ((j + 1) * (n - j)) * sirGraphReachProb p_L j j := by
    intro T₀ hT₀
    have hT0sub := (Finset.mem_powersetCard.mp hT₀).1
    have hT0card := (Finset.mem_powersetCard.mp hT₀).2
    have h0not : 0 ∉ T₀ := fun h ↦ (Finset.mem_erase.mp (hT0sub h)).1 rfl
    have hcard : (insert (0 : Fin (n + 1)) T₀).card = j + 1 := by
      rw [Finset.card_insert_of_notMem h0not, hT0card]
    have hprob := prob_reachSet_eq_singleton (p_L := p_L) (Finset.mem_insert_self 0 T₀)
    rwa [hcard, show j + 1 - 1 = j from rfl,
      show n + 1 - (j + 1) = n - j from by omega] at hprob
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, hnz_card,
    nsmul_eq_mul]
  ring

private lemma sirFinalSizeProb_eq_sirGraphReachProb {p_L : ℝ} (hp : p_L ≠ 1) (n : ℕ) :
    ∀ j ≤ n, sirFinalSizeProb p_L n j = sirGraphReachProb p_L n j := by
  have htri_graph : ∀ k ≤ n,
      ∑ j ∈ Finset.range (k + 1),
        ((n - j).choose (k - j) : ℝ) * sirGraphReachProb p_L n j /
          (1 - p_L) ^ ((n - k) * (j + 1)) = (n.choose k : ℝ) := by
    intro k hk
    have hsum_k := sum_sirGraphReachProb_eq_one p_L k
    have hid : ∑ j ∈ Finset.range (k + 1),
          ((n - j).choose (k - j) : ℝ) * sirGraphReachProb p_L n j /
            (1 - p_L) ^ ((n - k) * (j + 1)) =
        (n.choose k : ℝ) * ∑ j ∈ Finset.range (k + 1), sirGraphReachProb p_L k j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hjn : j ≤ n := hjk.trans hk
      rw [sirGraphReachProb_eq_mul_diag p_L hjn, sirGraphReachProb_eq_mul_diag p_L hjk]
      have hchoose : (n.choose k : ℝ) * (k.choose j : ℝ) =
          (n.choose j : ℝ) * ((n - j).choose (k - j) : ℝ) := by
        exact_mod_cast Nat.choose_mul hjk
      have h1p : 1 - p_L ≠ 0 := sub_ne_zero.mpr (Ne.symm hp)
      have hpow : (1 - p_L) ^ ((n - k) * (j + 1)) ≠ 0 := pow_ne_zero _ h1p
      have hexp : (j + 1) * (n - j) = (j + 1) * (k - j) + (n - k) * (j + 1) := by
        have : n - j = (k - j) + (n - k) := by omega
        rw [this]
        ring
      rw [hexp, pow_add]
      calc
        ((n - j).choose (k - j) : ℝ) *
            ((n.choose j : ℝ) * sirGraphReachProb p_L j j *
              ((1 - p_L) ^ ((j + 1) * (k - j)) * (1 - p_L) ^ ((n - k) * (j + 1)))) /
            (1 - p_L) ^ ((n - k) * (j + 1))
          = (((n - j).choose (k - j) : ℝ) * (n.choose j : ℝ) *
              sirGraphReachProb p_L j j * (1 - p_L) ^ ((j + 1) * (k - j))) *
              ((1 - p_L) ^ ((n - k) * (j + 1)) / (1 - p_L) ^ ((n - k) * (j + 1))) := by ring
        _ = ((n.choose k : ℝ) * (k.choose j : ℝ) *
              sirGraphReachProb p_L j j * (1 - p_L) ^ ((j + 1) * (k - j))) * 1 := by
              rw [div_self hpow, mul_comm ((n - j).choose (k - j) : ℝ), ← hchoose]
        _ = (n.choose k : ℝ) *
              ((k.choose j : ℝ) * sirGraphReachProb p_L j j * (1 - p_L) ^ ((j + 1) * (k - j))) := by
              ring
    rw [hid, hsum_k, mul_one]
  intro j hj
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have htri1 := sum_sirFinalSizeProb_triangular hp hj
    have htri2 := htri_graph j hj
    rw [Finset.sum_range_succ] at htri1 htri2
    have hprefix : ∑ i ∈ Finset.range j,
        ((n - i).choose (j - i) : ℝ) * sirFinalSizeProb p_L n i /
          (1 - p_L) ^ ((n - j) * (i + 1)) =
      ∑ i ∈ Finset.range j,
        ((n - i).choose (j - i) : ℝ) * sirGraphReachProb p_L n i /
          (1 - p_L) ^ ((n - j) * (i + 1)) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hij : i < j := Finset.mem_range.mp hi
      rw [ih i hij (by omega)]
    rw [hprefix] at htri1
    have h1p : 1 - p_L ≠ 0 := sub_ne_zero.mpr (Ne.symm hp)
    have hpow : (1 - p_L) ^ ((n - j) * (j + 1)) ≠ 0 := pow_ne_zero _ h1p
    have hlast : ((n - j).choose (j - j) : ℝ) * sirFinalSizeProb p_L n j /
          (1 - p_L) ^ ((n - j) * (j + 1)) =
        ((n - j).choose (j - j) : ℝ) * sirGraphReachProb p_L n j /
          (1 - p_L) ^ ((n - j) * (j + 1)) := by linarith
    simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_mul] at hlast
    exact (div_left_inj₀ hpow).mp hlast

/-- Nonnegativity of the Andersson–Britton SIR final-size probabilities for `0 ≤ p_L ≤ 1`
(`Paper.tex:364`). -/
theorem sirFinalSizeProb_nonneg {p_L : ℝ} (hp0 : 0 ≤ p_L) (hp1 : p_L ≤ 1) (n j : ℕ) :
    0 ≤ sirFinalSizeProb p_L n j := by
  by_cases hj : j ≤ n
  · by_cases hp : p_L = 1
    · subst hp; rw [sirFinalSizeProb_one_eq_ite]; split_ifs <;> norm_num
    · rw [sirFinalSizeProb_eq_sirGraphReachProb hp n j hj]
      exact sirGraphReachProb_nonneg hp0 hp1 n j
  · rw [sirFinalSizeProb_eq_zero_of_gt (Nat.lt_of_not_le hj)]

/-- Upper bound `sirFinalSizeProb p_L n j ≤ 1` for `0 ≤ p_L ≤ 1` (`Paper.tex:364`). -/
theorem sirFinalSizeProb_le_one {p_L : ℝ} (hp0 : 0 ≤ p_L) (hp1 : p_L ≤ 1) (n j : ℕ) :
    sirFinalSizeProb p_L n j ≤ 1 := by
  by_cases hj : j ≤ n
  · by_cases hp : p_L = 1
    · subst hp; rw [sirFinalSizeProb_one_eq_ite]; split_ifs <;> norm_num
    · rw [sirFinalSizeProb_eq_sirGraphReachProb hp n j hj]
      exact sirGraphReachProb_le_one hp0 hp1 n j
  · rw [sirFinalSizeProb_eq_zero_of_gt (Nat.lt_of_not_le hj)]
    norm_num

/-- Multiplicative factorization of the SIR final-size distribution for `j ≤ n` (`Paper.tex:364`):
`P^n_j(p_L) = C(n, j) P^j_j(p_L) (1 - p_L)^{(j+1)(n-j)}`. -/
theorem sirFinalSizeProb_eq_mul_diag (p_L : ℝ) {n j : ℕ} (hj : j ≤ n) :
    sirFinalSizeProb p_L n j =
      (n.choose j : ℝ) * sirFinalSizeProb p_L j j * (1 - p_L) ^ ((j + 1) * (n - j)) := by
  by_cases hp : p_L = 1
  · subst hp
    rw [sirFinalSizeProb_one_eq_ite, sirFinalSizeProb_one_eq_ite,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one]
    rcases eq_or_lt_of_le hj with rfl | hlt
    · simp
    · have hpos : (j + 1) * (n - j) ≠ 0 :=
        Nat.mul_ne_zero (Nat.succ_ne_zero j) (Nat.sub_ne_zero_of_lt hlt)
      simp [ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_lt hlt), zero_pow hpos]
  · rw [sirFinalSizeProb_eq_sirGraphReachProb hp n j hj,
      sirFinalSizeProb_eq_sirGraphReachProb hp j j (le_refl j)]
    exact sirGraphReachProb_eq_mul_diag p_L hj

private lemma twoStepAvoid_event_prob {p_L : ℝ} (n : ℕ) (hn : 1 ≤ n)
    (v : Fin (n + 1)) (hv0 : v ≠ 0) :
    ∑ E ∈ (offDiagEdges n).powerset with
        (0, v) ∉ E ∧ ∀ w : Fin (n + 1), w ≠ 0 → w ≠ v → ¬ ((0, w) ∈ E ∧ (w, v) ∈ E),
      edgeWeight p_L (offDiagEdges n) E =
    (1 - p_L) * (1 - p_L ^ 2) ^ (n - 1) := by
  let W : Finset (Fin (n + 1)) := (Finset.univ.erase 0).erase v
  have hW_card : W.card = n - 1 := by
    have hv_mem : v ∈ Finset.univ.erase (0 : Fin (n + 1)) :=
      Finset.mem_erase.mpr ⟨hv0, Finset.mem_univ _⟩
    rw [Finset.card_erase_of_mem hv_mem, Finset.card_erase_of_mem (Finset.mem_univ 0),
      Finset.card_univ, Fintype.card_fin]
    omega
  let S₀ : Finset (Fin (n + 1) × Fin (n + 1)) := {(0, v)}
  let pairOf : Fin (n + 1) → Finset (Fin (n + 1) × Fin (n + 1)) := fun w ↦ {(0, w), (w, v)}
  let S₁ : Finset (Fin (n + 1) × Fin (n + 1)) := S₀ ∪ W.biUnion pairOf
  let S₂ : Finset (Fin (n + 1) × Fin (n + 1)) := offDiagEdges n \ S₁
  have hdisj_pairs' : (W : Set (Fin (n + 1))).PairwiseDisjoint pairOf := by
    intro w₁ hw1 w₂ hw2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro e he1 he2
    have hw1_0 : w₁ ≠ 0 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hw1)).1
    have hw2_0 : w₂ ≠ 0 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hw2)).1
    simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at he1 he2
    rcases he1 with rfl | rfl <;> rcases he2 with h2 | h2
    · exact hne (congrArg Prod.snd h2)
    · exact hw2_0 (congrArg Prod.fst h2).symm
    · exact hw1_0 (congrArg Prod.fst h2)
    · exact hne (congrArg Prod.fst h2)
  have hS₁_sub : S₁ ⊆ offDiagEdges n := by
    intro e he
    rcases Finset.mem_union.mp he with he0 | heW
    · rw [Finset.mem_singleton.mp he0]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0.symm⟩
    · rcases Finset.mem_biUnion.mp heW with ⟨w, hw, heP⟩
      have hw0 : w ≠ 0 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hw)).1
      have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
      rcases Finset.mem_insert.mp heP with rfl | heP2
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw0.symm⟩
      · rw [Finset.mem_singleton.mp heP2]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwv⟩
  have hdisj₁₂ : Disjoint S₁ S₂ := disjoint_sdiff_self_right
  have hunion : S₁ ∪ S₂ = offDiagEdges n := Finset.union_sdiff_of_subset hS₁_sub
  let pred : Finset (Fin (n + 1) × Fin (n + 1)) → Prop :=
    fun E ↦ (0, v) ∉ E ∧ ∀ w ∈ W, ¬ ((0, w) ∈ E ∧ (w, v) ∈ E)
  have hpred_iff : ∀ E : Finset (Fin (n + 1) × Fin (n + 1)),
      ((0, v) ∉ E ∧ ∀ w : Fin (n + 1), w ≠ 0 → w ≠ v → ¬ ((0, w) ∈ E ∧ (w, v) ∈ E)) ↔
      pred E := by
    intro E
    simp only [pred, W, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun w ⟨wv, h0⟩ ↦ h2 w h0 wv⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun w h0 wv ↦ h2 w ⟨wv, h0⟩⟩
  have hsum_eq : ∑ E ∈ (offDiagEdges n).powerset with
        (0, v) ∉ E ∧ ∀ w : Fin (n + 1), w ≠ 0 → w ≠ v → ¬ ((0, w) ∈ E ∧ (w, v) ∈ E),
      edgeWeight p_L (offDiagEdges n) E =
      ∑ E₁ ∈ S₁.powerset, (if pred E₁ then (1 : ℝ) else 0) * edgeWeight p_L S₁ E₁ := by
    rw [Finset.sum_filter]
    have h1 : ∑ E ∈ (offDiagEdges n).powerset,
          (if (0, v) ∉ E ∧ ∀ w : Fin (n + 1), w ≠ 0 → w ≠ v → ¬ ((0, w) ∈ E ∧ (w, v) ∈ E)
            then edgeWeight p_L (offDiagEdges n) E else 0) =
        ∑ E ∈ (S₁ ∪ S₂).powerset,
          (if pred E then (1 : ℝ) else 0) * edgeWeight p_L (S₁ ∪ S₂) E := by
      rw [hunion]
      refine Finset.sum_congr rfl fun E _ ↦ ?_
      simp only [hpred_iff E]
      split_ifs <;> ring
    rw [h1]
    refine sum_edgeWeight_union_factor p_L hdisj₁₂ (fun E ↦ if pred E then (1 : ℝ) else 0) ?_
    intro E _
    have h0v : (0, v) ∈ S₁ := Finset.mem_union_left _ (Finset.mem_singleton_self _)
    have hw_mem : ∀ w ∈ W, (0, w) ∈ S₁ ∧ (w, v) ∈ S₁ := fun w hw ↦
      ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, hw, Finset.mem_insert_self _ _⟩),
       Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, hw,
         Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)⟩
    have hiff : pred E ↔ pred (E ∩ S₁) := by
      simp only [pred, Finset.mem_inter, h0v, and_true]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun w hw ⟨ha, hb⟩ ↦ h2 w hw ⟨ha.1, hb.1⟩⟩
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun w hw ⟨ha, hb⟩ ↦ h2 w hw ⟨⟨ha, (hw_mem w hw).1⟩, ⟨hb, (hw_mem w hw).2⟩⟩⟩
    simp [hiff]
  have hS₁_eval : ∑ E₁ ∈ S₁.powerset, (if pred E₁ then (1 : ℝ) else 0) * edgeWeight p_L S₁ E₁ =
      (1 - p_L) * (1 - p_L ^ 2) ^ W.card := by
    have hS0_disj : Disjoint S₀ (W.biUnion pairOf) := by
      rw [Finset.disjoint_left]
      intro e he0 heW
      rw [Finset.mem_singleton.mp he0] at heW
      rcases Finset.mem_biUnion.mp heW with ⟨w, hw, heP⟩
      have hw0 : w ≠ 0 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hw)).1
      have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
      rcases Finset.mem_insert.mp heP with h | h
      · exact hwv (congrArg Prod.snd h).symm
      · exact hw0 (congrArg Prod.fst (Finset.mem_singleton.mp h)).symm
    have hprod_ind : ∀ (U : Finset (Fin (n + 1))),
        (U : Set (Fin (n + 1))).PairwiseDisjoint pairOf →
        Disjoint S₀ (U.biUnion pairOf) →
        ∑ E ∈ (S₀ ∪ U.biUnion pairOf).powerset,
          (if (0, v) ∉ E ∧ ∀ w ∈ U, ¬ ((0, w) ∈ E ∧ (w, v) ∈ E) then (1 : ℝ) else 0) *
            edgeWeight p_L (S₀ ∪ U.biUnion pairOf) E =
        (1 - p_L) * (1 - p_L ^ 2) ^ U.card := by
      intro U hU_disj hU0
      induction U using Finset.induction_on with
      | empty =>
        simp only [Finset.biUnion_empty, Finset.union_empty, Finset.notMem_empty, false_imp_iff,
          implies_true, and_true, Finset.card_empty, pow_zero, mul_one]
        rw [show S₀ = insert (0, v) ∅ from rfl, Finset.powerset_insert]
        simp [edgeWeight]
      | @insert w U hw ih =>
        have hU_disj' : (U : Set (Fin (n + 1))).PairwiseDisjoint pairOf :=
          hU_disj.subset (Finset.subset_insert w U)
        have hU0' : Disjoint S₀ (U.biUnion pairOf) :=
          hU0.mono_right (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.subset_insert w U))
        have hw_disj_U : Disjoint (pairOf w) (U.biUnion pairOf) := by
          rw [Finset.disjoint_biUnion_right]
          intro u hu
          exact hU_disj (Finset.mem_insert_self w U) (Finset.mem_insert_of_mem hu)
            (fun h ↦ hw (h ▸ hu))
        have hw_disj_S0 : Disjoint S₀ (pairOf w) :=
          hU0.mono_right (Finset.subset_biUnion_of_mem pairOf (Finset.mem_insert_self w U))
        have hdisj_all : Disjoint (S₀ ∪ U.biUnion pairOf) (pairOf w) :=
          Finset.disjoint_union_left.mpr ⟨hw_disj_S0, hw_disj_U.symm⟩
        have hunion_w : S₀ ∪ (insert w U).biUnion pairOf = (S₀ ∪ U.biUnion pairOf) ∪ pairOf w := by
          rw [Finset.biUnion_insert]
          ext e
          simp only [Finset.mem_union]
          tauto
        rw [hunion_w]
        have hsplit_pw : ∑ E ∈ ((S₀ ∪ U.biUnion pairOf) ∪ pairOf w).powerset,
              (if (0, v) ∉ E ∧ ∀ u ∈ insert w U, ¬ ((0, u) ∈ E ∧ (u, v) ∈ E) then (1 : ℝ) else 0) *
                edgeWeight p_L ((S₀ ∪ U.biUnion pairOf) ∪ pairOf w) E =
            ∑ E₁ ∈ (S₀ ∪ U.biUnion pairOf).powerset,
              (if (0, v) ∉ E₁ ∧ ∀ u ∈ U, ¬ ((0, u) ∈ E₁ ∧ (u, v) ∈ E₁) then (1 : ℝ) else 0) *
                edgeWeight p_L (S₀ ∪ U.biUnion pairOf) E₁ *
                ∑ E₂ ∈ (pairOf w).powerset,
                  (if ¬ ((0, w) ∈ E₂ ∧ (w, v) ∈ E₂) then (1 : ℝ) else 0) *
                    edgeWeight p_L (pairOf w) E₂ := by
          let A := S₀ ∪ U.biUnion pairOf
          let B := pairOf w
          have hpair : ∑ E ∈ (A ∪ B).powerset,
                (if (0, v) ∉ E ∧ ∀ u ∈ insert w U, ¬ ((0, u) ∈ E ∧ (u, v) ∈ E)
                  then (1 : ℝ) else 0) *
                  edgeWeight p_L (A ∪ B) E =
              ∑ p ∈ A.powerset ×ˢ B.powerset,
                (if (0, v) ∉ p.1 ∧ ∀ u ∈ U, ¬ ((0, u) ∈ p.1 ∧ (u, v) ∈ p.1) then (1 : ℝ) else 0) *
                  edgeWeight p_L A p.1 *
                ((if ¬ ((0, w) ∈ p.2 ∧ (w, v) ∈ p.2) then (1 : ℝ) else 0) *
                  edgeWeight p_L B p.2) := by
            refine Finset.sum_bij (fun E _ ↦ (E ∩ A, E ∩ B)) ?_ ?_ ?_ ?_
            · intro E _
              exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
                Finset.mem_powerset.mpr Finset.inter_subset_right⟩
            · intro E₁ hE₁ E₂ hE₂ h
              have h1 : E₁ ∩ A = E₂ ∩ A := congrArg Prod.fst h
              have h2 : E₁ ∩ B = E₂ ∩ B := congrArg Prod.snd h
              calc
                E₁ = E₁ ∩ (A ∪ B) :=
                  (Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hE₁)).symm
                _ = E₁ ∩ A ∪ E₁ ∩ B := Finset.inter_union_distrib_left _ _ _
                _ = E₂ ∩ A ∪ E₂ ∩ B := by rw [h1, h2]
                _ = E₂ ∩ (A ∪ B) := (Finset.inter_union_distrib_left _ _ _).symm
                _ = E₂ := Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hE₂)
            · intro p hp
              rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
              have hp1s := Finset.mem_powerset.mp hp1
              have hp2s := Finset.mem_powerset.mp hp2
              have hA_eq : (p.1 ∪ p.2) ∩ A = p.1 := by
                rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hp1s,
                  Finset.disjoint_iff_inter_eq_empty.mp (hdisj_all.symm.mono_left hp2s),
                  Finset.union_empty]
              have hB_eq : (p.1 ∪ p.2) ∩ B = p.2 := by
                rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hp2s,
                  Finset.disjoint_iff_inter_eq_empty.mp (hdisj_all.mono_left hp1s),
                  Finset.empty_union]
              exact ⟨p.1 ∪ p.2, Finset.mem_powerset.mpr (Finset.union_subset_union hp1s hp2s),
                Prod.ext hA_eq hB_eq⟩
            · intro E _
              rw [edgeWeight_union p_L hdisj_all, edgeWeight_congr_inter p_L A E,
                edgeWeight_congr_inter p_L B E]
              have h0v : (0, v) ∈ A := Finset.mem_union_left _ (Finset.mem_singleton_self _)
              have hUmem : ∀ u ∈ U, (0, u) ∈ A ∧ (u, v) ∈ A := fun u hu ↦
                ⟨Finset.mem_union_right _
                  (Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_insert_self _ _⟩),
                 Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, hu,
                   Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)⟩
              have hw1 : (0, w) ∈ B := Finset.mem_insert_self _ _
              have hw2 : (w, v) ∈ B := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
              have hiff1 : ((0, v) ∉ E ∧ ∀ u ∈ insert w U, ¬ ((0, u) ∈ E ∧ (u, v) ∈ E)) ↔
                  ((0, v) ∉ E ∩ A ∧ ∀ u ∈ U, ¬ ((0, u) ∈ E ∩ A ∧ (u, v) ∈ E ∩ A)) ∧
                    ¬ ((0, w) ∈ E ∩ B ∧ (w, v) ∈ E ∩ B) := by
                simp only [Finset.mem_insert, forall_eq_or_imp, Finset.mem_inter, h0v, hw1, hw2,
                  and_true]
                constructor
                · rintro ⟨h1, h2, h3⟩
                  exact ⟨⟨h1, fun u hu ⟨ha, hb⟩ ↦ h3 u hu ⟨ha.1, hb.1⟩⟩, h2⟩
                · rintro ⟨⟨h1, h3⟩, h2⟩
                  exact ⟨h1, h2,
                    fun u hu ⟨ha, hb⟩ ↦ h3 u hu ⟨⟨ha, (hUmem u hu).1⟩, ⟨hb, (hUmem u hu).2⟩⟩⟩
              by_cases hA : (0, v) ∉ E ∩ A ∧ ∀ u ∈ U, ¬ ((0, u) ∈ E ∩ A ∧ (u, v) ∈ E ∩ A) <;>
                by_cases hB : ¬ ((0, w) ∈ E ∩ B ∧ (w, v) ∈ E ∩ B)
              · have hAB : (0, v) ∉ E ∧ ∀ u ∈ insert w U, ¬ ((0, u) ∈ E ∧ (u, v) ∈ E) :=
                  hiff1.mpr ⟨hA, hB⟩
                rw [ite_eq_left_iff.mpr fun h ↦ absurd hAB h,
                  ite_eq_left_iff.mpr fun h ↦ absurd hA h,
                  ite_eq_left_iff.mpr fun h ↦ absurd hB h]
                ring
              · have hAB : ¬ ((0, v) ∉ E ∧ ∀ u ∈ insert w U, ¬ ((0, u) ∈ E ∧ (u, v) ∈ E)) :=
                  fun h ↦ hB (hiff1.mp h).2
                rw [ite_eq_right_iff.mpr fun h ↦ absurd h hAB,
                  ite_eq_left_iff.mpr fun h ↦ absurd hA h,
                  ite_eq_right_iff.mpr fun h ↦ absurd h hB]
                ring
              · have hAB : ¬ ((0, v) ∉ E ∧ ∀ u ∈ insert w U, ¬ ((0, u) ∈ E ∧ (u, v) ∈ E)) :=
                  fun h ↦ hA (hiff1.mp h).1
                rw [ite_eq_right_iff.mpr fun h ↦ absurd h hAB,
                  ite_eq_right_iff.mpr fun h ↦ absurd h hA,
                  ite_eq_left_iff.mpr fun h ↦ absurd hB h]
                ring
              · have hAB : ¬ ((0, v) ∉ E ∧ ∀ u ∈ insert w U, ¬ ((0, u) ∈ E ∧ (u, v) ∈ E)) :=
                  fun h ↦ hA (hiff1.mp h).1
                rw [ite_eq_right_iff.mpr fun h ↦ absurd h hAB,
                  ite_eq_right_iff.mpr fun h ↦ absurd h hA,
                  ite_eq_right_iff.mpr fun h ↦ absurd h hB]
                ring
          rw [hpair, Finset.sum_product]
          dsimp only [A, B]
          refine Finset.sum_congr rfl fun E₁ _ ↦ ?_
          rw [Finset.mul_sum]
        have hB_eval : ∑ E₂ ∈ (pairOf w).powerset,
              (if ¬ ((0, w) ∈ E₂ ∧ (w, v) ∈ E₂) then (1 : ℝ) else 0) *
                edgeWeight p_L (pairOf w) E₂ = 1 - p_L ^ 2 := by
          have hpair_diff : (0, w) ≠ (w, v) := by
            intro h
            have hmem1 : (0, w) ∈ (insert w U).biUnion pairOf :=
              Finset.mem_biUnion.mpr ⟨w, Finset.mem_insert_self w U, Finset.mem_insert_self _ _⟩
            have hnot := Finset.disjoint_left.mp hU0 (Finset.mem_singleton_self (0, v))
            have hv0' : w = v := congrArg Prod.snd h
            have h0v_in : (0, v) ∈ (insert w U).biUnion pairOf := by
              rw [← hv0']
              exact hmem1
            exact hnot h0v_in
          have hsub1 : ∀ E₂ ∈ (pairOf w).powerset,
              (if ¬ ((0, w) ∈ E₂ ∧ (w, v) ∈ E₂) then (1 : ℝ) else 0) =
                1 - (if E₂ = pairOf w then 1 else 0) := by
            intro E₂ hE₂
            have hE₂sub := Finset.mem_powerset.mp hE₂
            by_cases hboth : (0, w) ∈ E₂ ∧ (w, v) ∈ E₂
            · have heq : E₂ = pairOf w := by
                apply Finset.Subset.antisymm hE₂sub
                intro e he
                rcases Finset.mem_insert.mp he with rfl | he'
                · exact hboth.1
                · rw [Finset.mem_singleton.mp he']
                  exact hboth.2
              simp [heq, pairOf]
            · have hne : E₂ ≠ pairOf w := fun heq ↦ hboth (by subst heq; simp [pairOf])
              simp [hboth, hne]
          calc
            ∑ E₂ ∈ (pairOf w).powerset,
                (if ¬ ((0, w) ∈ E₂ ∧ (w, v) ∈ E₂) then (1 : ℝ) else 0) *
                  edgeWeight p_L (pairOf w) E₂
              = ∑ E₂ ∈ (pairOf w).powerset,
                  (1 - (if E₂ = pairOf w then (1 : ℝ) else 0)) * edgeWeight p_L (pairOf w) E₂ := by
                refine Finset.sum_congr rfl fun E₂ hE₂ ↦ by rw [hsub1 E₂ hE₂]
            _ = ∑ E₂ ∈ (pairOf w).powerset, edgeWeight p_L (pairOf w) E₂ -
                  edgeWeight p_L (pairOf w) (pairOf w) := by
                simp only [sub_mul, one_mul, Finset.sum_sub_distrib, ite_mul, zero_mul]
                congr 1
                rw [Finset.sum_ite_eq']
                simp [Finset.mem_powerset]
            _ = 1 - p_L ^ 2 := by
                rw [sum_edgeWeight_powerset, edgeWeight, Finset.prod_pair hpair_diff]
                simp [pairOf, sq]
        rw [hsplit_pw, hB_eval, ← Finset.sum_mul, ih hU_disj' hU0',
          Finset.card_insert_of_notMem hw, pow_succ]
        ring
    exact hprod_ind W hdisj_pairs' hS0_disj
  rw [hsum_eq, hS₁_eval, hW_card]

/-- Two-step union bound on the SIR full-infection probability (`Paper.tex:342, 372`):
for `0 ≤ p_L ≤ 1` and `1 ≤ n`, `1 - n * (1 - p_L) * (1 - p_L^2)^{n-1} ≤ P^n_n(p_L)`. -/
theorem one_sub_twoStepBound_le_sirFinalSizeProb {p_L : ℝ} (hp0 : 0 ≤ p_L) (hp1 : p_L ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) :
    1 - (n : ℝ) * ((1 - p_L) * (1 - p_L ^ 2) ^ (n - 1)) ≤ sirFinalSizeProb p_L n n := by
  by_cases hp : p_L = 1
  · subst hp
    rw [sirFinalSizeProb_one_eq_ite, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    norm_num
  · rw [sirFinalSizeProb_eq_sirGraphReachProb hp n n (le_refl n)]
    unfold sirGraphReachProb
    have hfull : ∑ E ∈ (offDiagEdges n).powerset, edgeWeight p_L (offDiagEdges n) E = 1 :=
      sum_edgeWeight_powerset p_L (offDiagEdges n)
    have hsplit : ∑ E ∈ (offDiagEdges n).powerset with ((reachSet n E).erase 0).card = n,
          edgeWeight p_L (offDiagEdges n) E +
        ∑ E ∈ (offDiagEdges n).powerset with ((reachSet n E).erase 0).card ≠ n,
          edgeWeight p_L (offDiagEdges n) E = 1 := by
      rw [Finset.sum_filter_add_sum_filter_not, hfull]
    let nonZero : Finset (Fin (n + 1)) := Finset.univ.erase 0
    have hnz_card : nonZero.card = n := by simp [nonZero]
    let avoidSet : Fin (n + 1) → Finset (Finset (Fin (n + 1) × Fin (n + 1))) := fun v ↦
      (offDiagEdges n).powerset.filter (fun E ↦
        (0, v) ∉ E ∧ ∀ w : Fin (n + 1), w ≠ 0 → w ≠ v → ¬ ((0, w) ∈ E ∧ (w, v) ∈ E))
    have hsub_bad : (offDiagEdges n).powerset.filter (fun E ↦ ((reachSet n E).erase 0).card ≠ n) ⊆
        nonZero.biUnion avoidSet := by
      intro E hE
      rcases Finset.mem_filter.mp hE with ⟨hEsub, hcard_ne⟩
      have hssub : (reachSet n E).erase 0 ⊂ nonZero := by
        refine ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ ?_, fun heq ↦ hcard_ne (by rw [heq, hnz_card])⟩
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ _⟩
      rcases Finset.exists_of_ssubset hssub with ⟨v, hv_nz, hv_not⟩
      have hv0 : v ≠ 0 := (Finset.mem_erase.mp hv_nz).1
      have hvR : v ∉ reachSet n E := fun h ↦ hv_not (Finset.mem_erase.mpr ⟨hv0, h⟩)
      refine Finset.mem_biUnion.mpr ⟨v, hv_nz, Finset.mem_filter.mpr ⟨hEsub, ?_, ?_⟩⟩
      · intro h0v
        exact hvR (mem_reachSet_of_edge (zero_mem_reachSet n E) h0v)
      · intro w _ _ ⟨h0w, hwv⟩
        have hwR : w ∈ reachSet n E := mem_reachSet_of_edge (zero_mem_reachSet n E) h0w
        exact hvR (mem_reachSet_of_edge hwR hwv)
    have hbi : ∑ E ∈ nonZero.biUnion avoidSet, edgeWeight p_L (offDiagEdges n) E ≤
        ∑ v ∈ nonZero, ∑ E ∈ avoidSet v, edgeWeight p_L (offDiagEdges n) E := by
      refine Finset.induction_on nonZero (by simp) fun v s hv ih ↦ ?_
      rw [Finset.biUnion_insert, Finset.sum_insert hv]
      have hunion := Finset.sum_union_inter (s₁ := avoidSet v) (s₂ := s.biUnion avoidSet)
        (f := edgeWeight p_L (offDiagEdges n))
      have hinter : 0 ≤ ∑ E ∈ avoidSet v ∩ s.biUnion avoidSet,
          edgeWeight p_L (offDiagEdges n) E :=
        Finset.sum_nonneg fun E _ ↦ edgeWeight_nonneg hp0 hp1 _ _
      linarith
    have hbad_le : ∑ E ∈ (offDiagEdges n).powerset with ((reachSet n E).erase 0).card ≠ n,
          edgeWeight p_L (offDiagEdges n) E ≤
        (n : ℝ) * ((1 - p_L) * (1 - p_L ^ 2) ^ (n - 1)) := by
      calc
        ∑ E ∈ (offDiagEdges n).powerset with ((reachSet n E).erase 0).card ≠ n,
            edgeWeight p_L (offDiagEdges n) E
          ≤ ∑ E ∈ nonZero.biUnion avoidSet, edgeWeight p_L (offDiagEdges n) E :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_bad
              (fun E _ _ ↦ edgeWeight_nonneg hp0 hp1 _ _)
        _ ≤ ∑ v ∈ nonZero, ∑ E ∈ avoidSet v, edgeWeight p_L (offDiagEdges n) E := hbi
        _ = ∑ _v ∈ nonZero, (1 - p_L) * (1 - p_L ^ 2) ^ (n - 1) := by
            refine Finset.sum_congr rfl fun v hv ↦ ?_
            exact twoStepAvoid_event_prob n hn v (Finset.mem_erase.mp hv).1
        _ = (n : ℝ) * ((1 - p_L) * (1 - p_L ^ 2) ^ (n - 1)) := by
            rw [Finset.sum_const, hnz_card, nsmul_eq_mul]
    linarith

/-- Large-class limit (`Paper.tex:372`, `Fig. 6`): keeping `p_L ∈ (0, 1]` fixed, the probability
`P^n_n(p_L)` that all `n` initial susceptibles in a class get infected converges to `1` as
`n → ∞`. -/
theorem tendsto_sirFinalSizeProb_diag_one {p_L : ℝ} (hp0 : 0 < p_L) (hp1 : p_L ≤ 1) :
    Tendsto (fun n : ℕ ↦ sirFinalSizeProb p_L n n) atTop (𝓝 1) := by
  by_cases hp : p_L = 1
  · subst hp
    simp [sirFinalSizeProb_one_eq_ite]
  · have hp_lt : p_L < 1 := lt_of_le_of_ne hp1 hp
    have hr_nonneg : 0 ≤ 1 - p_L ^ 2 := by nlinarith
    have hr_lt : 1 - p_L ^ 2 < 1 := by nlinarith
    have hpow_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - p_L ^ 2) ^ n) atTop (𝓝 0) :=
      tendsto_self_mul_const_pow_of_lt_one hr_nonneg hr_lt
    have hbound_lim : Tendsto (fun n : ℕ ↦
        1 - ((n + 1 : ℕ) : ℝ) * ((1 - p_L) * (1 - p_L ^ 2) ^ n)) atTop (𝓝 1) := by
      have hratio : Tendsto (fun n : ℕ ↦
          ((n : ℝ) * (1 - p_L ^ 2) ^ n + (1 - p_L ^ 2) ^ n) * (1 - p_L)) atTop (𝓝 0) := by
        have hpow0 : Tendsto (fun n : ℕ ↦ (1 - p_L ^ 2) ^ n) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt
        simpa using ((hpow_lim.add hpow0).mul_const (1 - p_L))
      have h1 : Tendsto (fun n : ℕ ↦
          1 - ((n : ℝ) * (1 - p_L ^ 2) ^ n + (1 - p_L ^ 2) ^ n) * (1 - p_L)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub hratio
      refine h1.congr fun n ↦ ?_
      push_cast
      ring
    have hshift : Tendsto (fun n : ℕ ↦ sirFinalSizeProb p_L (n + 1) (n + 1)) atTop (𝓝 1) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le hbound_lim tendsto_const_nhds
        (fun n ↦ by
          simpa using one_sub_twoStepBound_le_sirFinalSizeProb hp0.le hp1 (n := n + 1)
            (Nat.succ_pos n))
        (fun n ↦ sirFinalSizeProb_le_one hp0.le hp1 (n + 1) (n + 1))
    rwa [← tendsto_add_atTop_iff_nat 1]


end Papers.arxiv_2403_18859
