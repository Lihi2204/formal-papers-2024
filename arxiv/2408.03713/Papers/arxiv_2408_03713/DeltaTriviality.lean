module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hsin-Lun Li,
   "Mixed Hegselmann-Krause Dynamics on infinite graphs", arXiv:2408.03713 (v1),
   https://arxiv.org/abs/2408.03713. Original paper copyright (c) 2024 Hsin-Lun Li, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Papers.arxiv_2408_03713.Model

/-!
# Zero-Sum Pairwise Matching, `δ`-Triviality Preservation, and Integer-Line Benchmark

Formalization of the zero-sum positive/negative weight matching decomposition, preservation of
`δ`-triviality under mixed Hegselmann-Krause updates on locally finite graphs, and the stationary
non-consensus benchmark on the bi-infinite integer line.

## Main declarations

- **Zero-sum pairwise matching**:
  `exists_nonneg_weights_finset_sum_smul_sub_of_sum_eq_zero`,
  `exists_nonneg_weights_sum_smul_sub_of_sum_eq_zero`,
  `exists_nonneg_weights_euclidean_sum_smul_sub_of_sum_eq_zero`.
- **Preservation of `δ`-triviality**: `IsHKDeltaTrivial.mixedHKStep`,
  `isHKDeltaTrivial_mixedHKTrajectory_of_le`, `IsHKDeltaTrivial.mixedHKTrajectory`,
  `hkProfileGraph_mixedHKTrajectory_eq_of_isHKDeltaTrivial`.
- **Bi-infinite integer path non-consensus benchmark**: `intPathGraph`, `connected_intPathGraph`,
  `instLocallyFiniteIntPathGraph`, `mixedHKTrajectory_intPathGraph_intCast`.

## Source correspondence

- `main.tex` (`arXiv:2408.03713v1`), line 96: stationary
  non-consensus configuration `x_i(0) = i` at threshold `ε = 1` on `ℤ` with nearest-neighbor edges
  `(i, i + 1)`.
- `main.tex` (`arXiv:2408.03713v1`), lines 106, 118–124
  (Lemma 4): zero-sum positive/negative weight matching into pairwise differences and
  preservation of `δ`-triviality.

## Formalization notes

- Terminology note on `main.tex`, line 96 (`arXiv:2408.03713v1`):
  the `2`-regular graph on `ℤ` with edges `(i, i + 1)` is referred to in prose as an "infinite
  cycle on `ℤ`"; it is formalized by its explicit edge relation `Adj i j := i + 1 = j ∨ j + 1 = i`
  as `intPathGraph`.
-/

public section

namespace Papers.arxiv_2408_03713

/-! ### 1. Zero-sum pairwise matching -/

section ZeroSumMatching

/-- For any finite index set `s : Finset ι`, real weights `w : ι → ℝ` with `∑ i ∈ s, w i = 0`, and
vectors `x : ι → E` in a real module, `∑ i ∈ s, w i • x i` decomposes as a nonnegative combination
of pairwise differences `x p.1 - x p.2` over `p ∈ s ×ˢ s` whose nonnegative coefficients sum to
`∑ j ∈ s.filter (fun j ↦ 0 ≤ w j), w j`. -/
theorem exists_nonneg_weights_finset_sum_smul_sub_of_sum_eq_zero
    {ι E : Type*} [AddCommGroup E] [Module ℝ E] (s : Finset ι) {w : ι → ℝ}
    (hw : ∑ i ∈ s, w i = 0) (x : ι → E) :
    ∃ c : ι × ι → ℝ, (∀ p, 0 ≤ c p) ∧
      ∑ i ∈ s, w i • x i = ∑ p ∈ s ×ˢ s, c p • (x p.1 - x p.2) ∧
      ∑ p ∈ s ×ˢ s, c p = ∑ j ∈ s.filter (fun j ↦ 0 ≤ w j), w j := by
  let wp : ι → ℝ := fun i ↦ max (w i) 0
  let wm : ι → ℝ := fun i ↦ max (-w i) 0
  have hwp_nonneg (i : ι) : 0 ≤ wp i := le_max_right _ _
  have hwm_nonneg (i : ι) : 0 ≤ wm i := le_max_right _ _
  have hdecomp (i : ι) : wp i - wm i = w i := by
    dsimp [wp, wm]
    rcases le_total 0 (w i) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  set S : ℝ := ∑ j ∈ s.filter (fun j ↦ 0 ≤ w j), w j
  have hS_wp : ∑ i ∈ s, wp i = S := by
    rw [← Finset.sum_filter_add_sum_filter_not s (fun j ↦ 0 ≤ w j) wp]
    have h₁ : ∑ j ∈ s.filter (fun j ↦ 0 ≤ w j), wp j = S :=
      Finset.sum_congr rfl fun j hj ↦ max_eq_left (Finset.mem_filter.mp hj).2
    have h₂ : ∑ j ∈ s.filter (fun j ↦ ¬ 0 ≤ w j), wp j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ max_eq_right (le_of_not_ge (Finset.mem_filter.mp hj).2)
    rw [h₁, h₂, add_zero]
  have hS_wm : ∑ i ∈ s, wm i = S := by
    have hsub : ∑ i ∈ s, (wp i - wm i) = 0 := by simp_rw [hdecomp]; exact hw
    rw [Finset.sum_sub_distrib, hS_wp, sub_eq_zero] at hsub; exact hsub.symm
  have hS_nonneg : 0 ≤ S := hS_wp ▸ Finset.sum_nonneg fun i _ ↦ hwp_nonneg i
  by_cases hS0 : S = 0
  · refine ⟨0, fun _ ↦ le_rfl, ?_, by simp [hS0]⟩
    have hwp_zero : ∀ i ∈ s, wp i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hwp_nonneg i).mp (hS_wp.trans hS0)
    have hwm_zero : ∀ i ∈ s, wm i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hwm_nonneg i).mp (hS_wm.trans hS0)
    have hw_zero : ∀ i ∈ s, w i = 0 := fun i hi ↦ by
      rw [← hdecomp i, hwp_zero i hi, hwm_zero i hi, sub_zero]
    rw [Finset.sum_eq_zero fun i hi ↦ by rw [hw_zero i hi, zero_smul]]; simp
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nonneg (Ne.symm hS0)
    refine ⟨fun p ↦ wp p.1 * wm p.2 / S,
      fun p ↦ div_nonneg (mul_nonneg (hwp_nonneg p.1) (hwm_nonneg p.2)) hS_pos.le, ?_, ?_⟩
    · simp_rw [smul_sub]; rw [Finset.sum_sub_distrib, Finset.sum_product, Finset.sum_product]
      have hleft : ∑ j ∈ s, ∑ k ∈ s, (wp j * wm k / S) • x j = ∑ j ∈ s, wp j • x j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_smul]
        have hcoef : ∑ k ∈ s, wp j * wm k / S = wp j := by
          simp_rw [div_eq_mul_inv, mul_assoc]
          rw [← Finset.mul_sum, ← Finset.sum_mul, hS_wm, mul_inv_cancel₀ hS0, mul_one]
        rw [hcoef]
      have hright : ∑ j ∈ s, ∑ k ∈ s, (wp j * wm k / S) • x k = ∑ k ∈ s, wm k • x k := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Finset.sum_smul]
        have hcoef : ∑ j ∈ s, wp j * wm k / S = wm k := by
          simp_rw [mul_comm (wp _) (wm k), div_eq_mul_inv, mul_assoc]
          rw [← Finset.mul_sum, ← Finset.sum_mul, hS_wp, mul_inv_cancel₀ hS0, mul_one]
        rw [hcoef]
      rw [hleft, hright, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← sub_smul, hdecomp]
    · rw [Finset.sum_product]
      simp_rw [div_eq_mul_inv, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [hS_wp, hS_wm, mul_inv_cancel₀ hS0, mul_one]

/-- Zero-sum pairwise difference matching on `Fin n` in any real module `E`: if `∑ i, w i = 0`,
there exist nonnegative weights `c : Fin n × Fin n → ℝ` summing to
`∑ j ∈ Finset.univ.filter (fun j ↦ 0 ≤ w j), w j` with
`∑ i, w i • x i = ∑ p, c p • (x p.1 - x p.2)`. -/
theorem exists_nonneg_weights_sum_smul_sub_of_sum_eq_zero
    {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E] {w : Fin n → ℝ}
    (hw : ∑ i, w i = 0) (x : Fin n → E) :
    ∃ c : Fin n × Fin n → ℝ, (∀ p, 0 ≤ c p) ∧
      ∑ i, w i • x i = ∑ p : Fin n × Fin n, c p • (x p.1 - x p.2) ∧
      ∑ p : Fin n × Fin n, c p = ∑ j ∈ Finset.univ.filter (fun j ↦ 0 ≤ w j), w j := by
  obtain ⟨c, hc_nonneg, hc_vec, hc_sum⟩ :=
    exists_nonneg_weights_finset_sum_smul_sub_of_sum_eq_zero Finset.univ hw x
  rw [Finset.univ_product_univ] at hc_vec hc_sum
  exact ⟨c, hc_nonneg, hc_vec, hc_sum⟩

/-- Specialization of `exists_nonneg_weights_sum_smul_sub_of_sum_eq_zero` to
`EuclideanSpace ℝ (Fin d)`. -/
theorem exists_nonneg_weights_euclidean_sum_smul_sub_of_sum_eq_zero
    {n d : ℕ} {w : Fin n → ℝ} (hw : ∑ i, w i = 0) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∃ c : Fin n × Fin n → ℝ, (∀ p, 0 ≤ c p) ∧
      ∑ i, w i • x i = ∑ p : Fin n × Fin n, c p • (x p.1 - x p.2) ∧
      ∑ p : Fin n × Fin n, c p = ∑ j ∈ Finset.univ.filter (fun j ↦ 0 ≤ w j), w j :=
  exists_nonneg_weights_sum_smul_sub_of_sum_eq_zero hw x

end ZeroSumMatching

/-! ### 2. Preservation of `δ`-triviality -/

section DeltaTrivialityPreservation

variable {V E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- On any locally finite social graph `G`, `mixedHKStep` preserves `δ`-triviality whenever all
stubbornness parameters lie in `[0, 1]`, proved via zero-sum pairwise matching on the union of the
two finite update neighborhoods. -/
theorem IsHKDeltaTrivial.mixedHKStep {δ : ℝ} (G : SimpleGraph V) [G.LocallyFinite]
    (Gtilde : SimpleGraph V) (ε : ℝ) {α : V → ℝ} {x : V → E} (h : IsHKDeltaTrivial δ x)
    (hα : ∀ i, α i ∈ Set.Icc (0 : ℝ) 1) :
    IsHKDeltaTrivial δ (mixedHKStep G Gtilde ε α x) := by
  classical
  rw [isHKDeltaTrivial_iff] at h ⊢
  intro i j
  have hδ : 0 ≤ δ := by have h0 := h i i; rwa [sub_self, norm_zero] at h0
  set s : Finset V := hkUpdateNeighbors G Gtilde ε x i ∪ hkUpdateNeighbors G Gtilde ε x j
  obtain ⟨w₁, hw₁_nonneg, hw₁_supp, hw₁_sum, hw₁_eq⟩ :=
    exists_stochastic_weights_mixedHKStep G Gtilde ε x (hα i)
  obtain ⟨w₂, hw₂_nonneg, hw₂_supp, hw₂_sum, hw₂_eq⟩ :=
    exists_stochastic_weights_mixedHKStep G Gtilde ε x (hα j)
  have hw₁_sum_s : ∑ k ∈ s, w₁ k = 1 := by
    rw [← Finset.sum_subset Finset.subset_union_left (fun k _ hk ↦ hw₁_supp k hk), hw₁_sum]
  have hw₂_sum_s : ∑ k ∈ s, w₂ k = 1 := by
    rw [← Finset.sum_subset Finset.subset_union_right (fun k _ hk ↦ hw₂_supp k hk), hw₂_sum]
  have hw₁_vec_s : ∑ k ∈ s, w₁ k • x k = arxiv_2408_03713.mixedHKStep G Gtilde ε α x i := by
    rw [← Finset.sum_subset Finset.subset_union_left
      (fun k _ hk ↦ by rw [hw₁_supp k hk, zero_smul]), hw₁_eq]
  have hw₂_vec_s : ∑ k ∈ s, w₂ k • x k = arxiv_2408_03713.mixedHKStep G Gtilde ε α x j := by
    rw [← Finset.sum_subset Finset.subset_union_right
      (fun k _ hk ↦ by rw [hw₂_supp k hk, zero_smul]), hw₂_eq]
  let lam : V → ℝ := fun k ↦ w₁ k - w₂ k
  have hlam_zero : ∑ k ∈ s, lam k = 0 := by
    dsimp [lam]; rw [Finset.sum_sub_distrib, hw₁_sum_s, hw₂_sum_s, sub_self]
  obtain ⟨c, hc_nonneg, hc_vec, hc_sum⟩ :=
    exists_nonneg_weights_finset_sum_smul_sub_of_sum_eq_zero s hlam_zero x
  have hdiff : arxiv_2408_03713.mixedHKStep G Gtilde ε α x i -
      arxiv_2408_03713.mixedHKStep G Gtilde ε α x j =
      ∑ p ∈ s ×ˢ s, c p • (x p.1 - x p.2) := by
    rw [← hw₁_vec_s, ← hw₂_vec_s, ← Finset.sum_sub_distrib]; simp_rw [← sub_smul]; exact hc_vec
  have hc_sum_le : ∑ p ∈ s ×ˢ s, c p ≤ 1 := by
    rw [hc_sum]
    calc ∑ k ∈ s.filter (fun k ↦ 0 ≤ lam k), lam k
        ≤ ∑ k ∈ s.filter (fun k ↦ 0 ≤ lam k), w₁ k :=
          Finset.sum_le_sum fun k _ ↦ sub_le_self (w₁ k) (hw₂_nonneg k)
      _ ≤ ∑ k ∈ s, w₁ k :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ ↦ hw₁_nonneg k
      _ = 1 := hw₁_sum_s
  rw [hdiff]
  calc ‖∑ p ∈ s ×ˢ s, c p • (x p.1 - x p.2)‖
      ≤ ∑ p ∈ s ×ˢ s, ‖c p • (x p.1 - x p.2)‖ := norm_sum_le _ _
    _ = ∑ p ∈ s ×ˢ s, c p * ‖x p.1 - x p.2‖ :=
        Finset.sum_congr rfl fun p _ ↦ by rw [norm_smul, Real.norm_of_nonneg (hc_nonneg p)]
    _ ≤ ∑ p ∈ s ×ˢ s, c p * δ :=
        Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left (h p.1 p.2) (hc_nonneg p)
    _ = (∑ p ∈ s ×ˢ s, c p) * δ := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * δ := mul_le_mul_of_nonneg_right hc_sum_le hδ
    _ = δ := one_mul δ

/-- Preservation of `δ`-triviality along `mixedHKTrajectory` from time `s` to any `t ≥ s` when
stubbornness values lie in `[0, 1]` from time `s` onward. -/
theorem isHKDeltaTrivial_mixedHKTrajectory_of_le {δ : ℝ} (G : SimpleGraph V) [G.LocallyFinite]
    (Gtilde : ℕ → SimpleGraph V) (ε : ℝ) {α : ℕ → V → ℝ} {x₀ : V → E} {s t : ℕ}
    (hst : s ≤ t) (hs : IsHKDeltaTrivial δ (mixedHKTrajectory G Gtilde ε α x₀ s))
    (hα : ∀ k ≥ s, ∀ i, α k i ∈ Set.Icc (0 : ℝ) 1) :
    IsHKDeltaTrivial δ (mixedHKTrajectory G Gtilde ε α x₀ t) := by
  induction t, hst using Nat.le_induction with
  | base => exact hs
  | succ k hsk ih => rw [mixedHKTrajectory_succ]; exact ih.mixedHKStep G (Gtilde k) ε (hα k hsk)

/-- Preservation of initial `δ`-triviality along `mixedHKTrajectory` for all `t : ℕ` when
`∀ t i, α t i ∈ [0, 1]`. -/
theorem IsHKDeltaTrivial.mixedHKTrajectory {δ : ℝ} (G : SimpleGraph V) [G.LocallyFinite]
    (Gtilde : ℕ → SimpleGraph V) (ε : ℝ) {α : ℕ → V → ℝ} {x₀ : V → E}
    (hx₀ : IsHKDeltaTrivial δ x₀) (hα : ∀ t i, α t i ∈ Set.Icc (0 : ℝ) 1) (t : ℕ) :
    IsHKDeltaTrivial δ (arxiv_2408_03713.mixedHKTrajectory G Gtilde ε α x₀ t) :=
  isHKDeltaTrivial_mixedHKTrajectory_of_le G Gtilde ε (Nat.zero_le t) (by simpa using hx₀)
    fun k _ ↦ hα k

/-- Under group interaction (`Gtilde = fun _ ↦ G`), if the configuration at time `s` is `ε`-trivial
and stubbornness values lie in `[0, 1]` for all `t ≥ s`, then `hkProfileGraph` equals `G` for all
`t ≥ s`. -/
theorem hkProfileGraph_mixedHKTrajectory_eq_of_isHKDeltaTrivial (G : SimpleGraph V)
    [G.LocallyFinite] (ε : ℝ) {α : ℕ → V → ℝ} {x₀ : V → E} {s : ℕ}
    (hs : IsHKDeltaTrivial ε (mixedHKTrajectory G (fun _ ↦ G) ε α x₀ s))
    (hα : ∀ t ≥ s, ∀ i, α t i ∈ Set.Icc (0 : ℝ) 1) :
    ∀ t ≥ s, hkProfileGraph G ε (mixedHKTrajectory G (fun _ ↦ G) ε α x₀ t) = G := fun t hst ↦
  hkProfileGraph_eq_of_isHKDeltaTrivial G
    (isHKDeltaTrivial_mixedHKTrajectory_of_le (t := t) G (fun _ ↦ G) ε hst hs hα)

end DeltaTrivialityPreservation

/-! ### 3. Bi-infinite integer path non-consensus benchmark -/

section IntPathGraph

/-- Bi-infinite integer path graph on `ℤ` with nearest-neighbor edges `(i, i + 1)`. -/
def intPathGraph : SimpleGraph ℤ where
  Adj i j := i + 1 = j ∨ j + 1 = i
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩

/-- Explicit definition of `intPathGraph`. -/
theorem intPathGraph_def :
    intPathGraph = { Adj := fun i j : ℤ ↦ i + 1 = j ∨ j + 1 = i,
                     symm := ⟨fun _ _ h ↦ h.symm⟩, loopless := ⟨fun _ h ↦ by omega⟩ } := by rfl

/-- Adjacency in `intPathGraph`: `i + 1 = j` or `j + 1 = i`. -/
@[simp, grind =]
theorem intPathGraph_adj {i j : ℤ} : intPathGraph.Adj i j ↔ i + 1 = j ∨ j + 1 = i := by rfl

/-- `intPathGraph` is locally finite, with neighbors `{i - 1, i + 1}` at each integer `i`. -/
instance instLocallyFiniteIntPathGraph : intPathGraph.LocallyFinite := fun i ↦
  Fintype.ofFinset {i - 1, i + 1} fun j ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, SimpleGraph.mem_neighborSet,
      intPathGraph_adj]; omega

/-- The open social neighborhood finset of `i` in `intPathGraph` is `{i - 1, i + 1}`. -/
theorem neighborFinset_intPathGraph (i : ℤ) : intPathGraph.neighborFinset i = {i - 1, i + 1} := by
  ext j
  simp only [SimpleGraph.mem_neighborFinset, intPathGraph_adj, Finset.mem_insert,
    Finset.mem_singleton]; omega

/-- The closed social neighborhood finset of `i` in `intPathGraph` is `{i - 1, i, i + 1}`. -/
theorem closedSocialNeighbors_intPathGraph (i : ℤ) :
    closedSocialNeighbors intPathGraph i = {i - 1, i, i + 1} := by
  ext j
  simp only [mem_closedSocialNeighbors, intPathGraph_adj, Finset.mem_insert,
    Finset.mem_singleton]; omega

/-- Every vertex in `intPathGraph` has degree `2`. -/
theorem degree_intPathGraph (i : ℤ) : intPathGraph.degree i = 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_intPathGraph]
  exact Finset.card_pair (by omega)

/-- `intPathGraph` is connected. -/
theorem connected_intPathGraph : intPathGraph.Connected := by
  have hadd : ∀ (a : ℤ) (n : ℕ), intPathGraph.Reachable a (a + n) := fun a n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      exact ih.trans (SimpleGraph.Adj.reachable (intPathGraph_adj.mpr (Or.inl (by omega))))
  refine SimpleGraph.Connected.mk fun a b ↦ ?_
  rcases le_total a b with hab | hba
  · have hb : b = a + (b - a).toNat := by omega
    rw [hb]; exact hadd a (b - a).toNat
  · have ha : a = b + (a - b).toNat := by omega
    have hba_reach := hadd b (a - b).toNat
    rw [← ha] at hba_reach; exact hba_reach.symm

/-- For `x₀(i) = (i : ℝ)` and threshold `ε = 1`, `hkProfileGraph` on `intPathGraph` equals
`intPathGraph`. -/
theorem hkProfileGraph_intPathGraph_intCast :
    hkProfileGraph intPathGraph 1 (fun i : ℤ ↦ (i : ℝ)) = intPathGraph := by
  ext i j; rw [hkProfileGraph_adj]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  rcases h with rfl | rfl
  · push_cast; rw [show (i : ℝ) - ((i : ℝ) + 1) = -1 by ring, norm_neg, norm_one]
  · push_cast; rw [show ((j : ℝ) + 1) - (j : ℝ) = 1 by ring, norm_one]

/-- Under group interaction on `intPathGraph` at threshold `ε = 1`, `i ↦ (i : ℝ)` is a fixed point
of `mixedHKStep` for every stubbornness function `α : ℤ → ℝ`. -/
theorem mixedHKStep_intPathGraph_intCast (α : ℤ → ℝ) :
    mixedHKStep intPathGraph intPathGraph 1 α (fun i : ℤ ↦ (i : ℝ)) = fun i : ℤ ↦ (i : ℝ) := by
  ext i
  have hN : hkUpdateNeighbors intPathGraph intPathGraph 1 (fun k : ℤ ↦ (k : ℝ)) i =
      {i - 1, i, i + 1} := by
    rw [hkUpdateNeighbors_eq_closedSocialNeighbors_of_profile_eq
      hkProfileGraph_intPathGraph_intCast, closedSocialNeighbors_intPathGraph]
  have hne1 : i - 1 ∉ ({i, i + 1} : Finset ℤ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have hne2 : i ∉ ({i + 1} : Finset ℤ) := by simp only [Finset.mem_singleton]; omega
  rw [mixedHKStep_apply, hN, Finset.card_insert_of_notMem hne1, Finset.card_insert_of_notMem hne2,
    Finset.card_singleton, Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_singleton]
  push_cast; simp only [smul_eq_mul]; ring

/-- Bi-infinite integer path non-consensus theorem: on `intPathGraph` under group interaction
(`Gtilde = fun _ ↦ intPathGraph`) with `x₀(i) = (i : ℝ)` and threshold `ε = 1`, for every
stubbornness sequence `α : ℕ → ℤ → ℝ`, the profile graph at every time `t` equals `intPathGraph`
and is connected, every agent stays stationary at `x_t(i) = i` for all `t`, and
`‖x_t(0) - x_t(1)‖` does not converge to `0` as `t → ∞`. -/
theorem mixedHKTrajectory_intPathGraph_intCast (α : ℕ → ℤ → ℝ) :
    (∀ t, hkProfileGraph intPathGraph 1
      (mixedHKTrajectory intPathGraph (fun _ ↦ intPathGraph) 1 α (fun i : ℤ ↦ (i : ℝ)) t) =
        intPathGraph) ∧
    (∀ t, (hkProfileGraph intPathGraph 1
      (mixedHKTrajectory intPathGraph (fun _ ↦ intPathGraph) 1 α
        (fun i : ℤ ↦ (i : ℝ)) t)).Connected) ∧
    (∀ t i, mixedHKTrajectory intPathGraph (fun _ ↦ intPathGraph) 1 α
      (fun i : ℤ ↦ (i : ℝ)) t i = (i : ℝ)) ∧
    ¬ Filter.Tendsto
      (fun t ↦ ‖mixedHKTrajectory intPathGraph (fun _ ↦ intPathGraph) 1 α
        (fun i : ℤ ↦ (i : ℝ)) t 0 -
        mixedHKTrajectory intPathGraph (fun _ ↦ intPathGraph) 1 α
          (fun i : ℤ ↦ (i : ℝ)) t 1‖)
      Filter.atTop (nhds 0) := by
  have htraj : ∀ t, mixedHKTrajectory intPathGraph (fun _ ↦ intPathGraph) 1 α
      (fun i : ℤ ↦ (i : ℝ)) t = fun i : ℤ ↦ (i : ℝ) := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih => rw [mixedHKTrajectory_succ, ih, mixedHKStep_intPathGraph_intCast]
  have hprof : ∀ t, hkProfileGraph intPathGraph 1
      (mixedHKTrajectory intPathGraph (fun _ ↦ intPathGraph) 1 α (fun i : ℤ ↦ (i : ℝ)) t) =
        intPathGraph := fun t ↦ by rw [htraj t]; exact hkProfileGraph_intPathGraph_intCast
  refine ⟨hprof, fun t ↦ (hprof t).symm ▸ connected_intPathGraph,
    fun t i ↦ congr_fun (htraj t) i, ?_⟩
  have hconst : (fun t ↦ ‖mixedHKTrajectory intPathGraph (fun _ ↦ intPathGraph) 1 α
      (fun i : ℤ ↦ (i : ℝ)) t 0 -
      mixedHKTrajectory intPathGraph (fun _ ↦ intPathGraph) 1 α
        (fun i : ℤ ↦ (i : ℝ)) t 1‖) = fun _ : ℕ ↦ (1 : ℝ) := by
    ext t; rw [congr_fun (htraj t) 0, congr_fun (htraj t) 1]; norm_num
  rw [hconst]; exact fun h0 ↦ one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h0)

end IntPathGraph

end Papers.arxiv_2408_03713
