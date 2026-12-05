module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexey Bufetov and Kailun Chen, "Local central limit theorem for Mallows measure",
arXiv:2409.10415 (v1), https://arxiv.org/abs/2409.10415. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2409_10415.HeightFunction

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.Perm.Fin

/-!
# Multi-Point Height Function Factorization and Explicit Product Formulas

This module formalizes Section 3.2 (`\label{deff:MalHeightInfManyPoints}`, Proposition 3.2
`\label{prop:MalHeightInfManyPoints}` / `\label{eq:MalHeightInfManyPoints}`, and Remark 3.3) and
the cumulative multi-point height factorization used in Section 4.4 (Theorem 4.16
`\label{th:CLT-multi}`) of Alexey Bufetov and Kailun Chen, *Local central limit theorem for
Mallows measure* (`arXiv:2409.10415v1`).

## Main declarations

* `Papers.arxiv_2409_10415.intervalHeightFun`, `intervalHeightFun_def`,
  `intervalHeightFun_zero_left`, `heightFun_add_intervalHeightFun`: interval height function
  $H^{(N)}_{[a, b); K}(w)$ and its additivity with `heightFun`.
* `Papers.arxiv_2409_10415.prevL`, `prevL_def`, `prevL_zero`, `prevL_succ`, `prevL_le`,
  `partialSum`, `partialSum_def`, `partialSum_zero`, `partialSum_succ`, `partialSum_sub_prevL`:
  grid predecessor lookup $L_{i - 1}$ and prefix sums $\sum_{j < i} s_j$ with telescoping on
  monotone sequences.
* `Papers.arxiv_2409_10415.multiHeightFun`, `multiHeightFun_def`, `multiHeightFun_apply`,
  `mallowsMeasure_real_multiHeightFun`: multi-point height function and Proposition 3.2.
* `Papers.arxiv_2409_10415.mallowsMeasure_real_multiHeightFun_eq_prod_qPochhammer`,
  `mallowsMeasure_real_multiHeightFun_eq_prod_qPochhammerInf`: Remark 3.3 explicit finite and
  infinite $q$-Pochhammer product formulas for the multi-point height distribution.
* `Papers.arxiv_2409_10415.forall_heightFun_eq_iff_multiHeightFun_eq`,
  `mallowsMeasure_real_forall_heightFun_eq_multiHeightFun`,
  `mallowsMeasure_real_forall_heightFun_eq`,
  `mallowsMeasure_real_forall_heightFun_eq_swap`: cumulative multi-point height factorization
  for $\mathcal{M}_N^q(\forall i,\, H^{(N)}_{L, K_i}(w) = s_i)$ via permutation inversion and
  $(L, K)$-swap symmetry.

## Source correspondence

* Section 3.2: `intervalHeightFun`, `multiHeightFun`,
  `mallowsMeasure_real_multiHeightFun`.
* Section 3.2, Remark 3.3: `mallowsMeasure_real_multiHeightFun_eq_prod_qPochhammer`,
  `mallowsMeasure_real_multiHeightFun_eq_prod_qPochhammerInf`.
* Section 4.4 (`\label{th:CLT-multi}`, first two display equations of proof):
  `mallowsMeasure_real_forall_heightFun_eq_multiHeightFun`,
  `mallowsMeasure_real_forall_heightFun_eq`, `mallowsMeasure_real_forall_heightFun_eq_swap`.
-/

public section

namespace Papers.arxiv_2409_10415

open scoped BigOperators Papers.arxiv_2409_10415
open MeasureTheory Set TauCeti

/-! ### Section 3.2a: Interval Height Function, Grid Predecessors, and Prefix Sums -/

section MultiPointDefs

/-- The interval height function
$H^{(N)}_{[a, b); K}(w) = \#\{i \in \{0, \dots, N - 1\} : a \le i < b \text{ and } w(i) < K\}$
of a permutation `w` on `Fin N` (corresponding to 1-indexed interval $[a + 1, b]$). -/
def intervalHeightFun (a b K : ℕ) {N : ℕ} (w : Equiv.Perm (Fin N)) : ℕ :=
  (Finset.univ.filter fun i : Fin N ↦ a ≤ i.val ∧ i.val < b ∧ (w i).val < K).card

/-- Definitional unfolding of `intervalHeightFun`. -/
theorem intervalHeightFun_def (a b K : ℕ) {N : ℕ} (w : Equiv.Perm (Fin N)) :
    intervalHeightFun a b K w =
      (Finset.univ.filter fun i : Fin N ↦ a ≤ i.val ∧ i.val < b ∧ (w i).val < K).card := by rfl

/-- At left endpoint `0`, `intervalHeightFun 0 L K w` coincides with `heightFun L K w`. -/
@[simp, grind =]
theorem intervalHeightFun_zero_left (L K : ℕ) {N : ℕ} (w : Equiv.Perm (Fin N)) :
    intervalHeightFun 0 L K w = heightFun L K w := by
  simp [intervalHeightFun_def, heightFun_def]

/-- For `a ≤ b`, splitting the prefix `[0, b)` at `a` decomposes `heightFun b K w` as
`heightFun a K w + intervalHeightFun a b K w`. -/
@[simp, grind =]
theorem heightFun_add_intervalHeightFun {a b : ℕ} (hab : a ≤ b) (K : ℕ) {N : ℕ}
    (w : Equiv.Perm (Fin N)) :
    heightFun a K w + intervalHeightFun a b K w = heightFun b K w := by
  rw [heightFun_def, intervalHeightFun_def, heightFun_def]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun i : Fin N ↦ i.val < b ∧ (w i).val < K)
    (fun i : Fin N ↦ i.val < a)
  rw [← hsplit]
  congr 1
  · congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hia, hw⟩ ↦ ⟨⟨lt_of_lt_of_le hia hab, hw⟩, hia⟩,
      fun ⟨⟨_, hw⟩, hia⟩ ↦ ⟨hia, hw⟩⟩
  · congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    exact ⟨fun ⟨hai, hib, hw⟩ ↦ ⟨⟨hib, hw⟩, hai⟩,
      fun ⟨⟨hib, hw⟩, hai⟩ ↦ ⟨hai, hib, hw⟩⟩

/-- Previous grid endpoint $L_{i - 1}$ for `L : Fin r → ℕ`, with convention $L_{-1} = 0$. -/
@[expose] def prevL {r : ℕ} (L : Fin r → ℕ) (i : Fin r) : ℕ :=
  if h : i.val = 0 then 0 else L ⟨i.val - 1, by omega⟩

/-- Definitional unfolding of `prevL`. -/
theorem prevL_def {r : ℕ} (L : Fin r → ℕ) (i : Fin r) :
    prevL L i = if h : i.val = 0 then 0 else L ⟨i.val - 1, by omega⟩ := rfl

/-- At index `0`, `prevL L 0 = 0`. -/
@[simp, grind =]
theorem prevL_zero {r : ℕ} (L : Fin (r + 1) → ℕ) : prevL L 0 = 0 := rfl

/-- At successor index `i.succ`, `prevL L i.succ = L i.castSucc`. -/
@[simp, grind =]
theorem prevL_succ {r : ℕ} (L : Fin (r + 1) → ℕ) (i : Fin r) :
    prevL L i.succ = L i.castSucc := rfl

/-- For a monotone sequence `L : Fin r → ℕ`, `prevL L i ≤ L i`. -/
theorem prevL_le {r : ℕ} {L : Fin r → ℕ} (hmono : Monotone L) (i : Fin r) :
    prevL L i ≤ L i := by
  rw [prevL_def]
  split_ifs with hi0
  · exact Nat.zero_le _
  · exact hmono (Fin.le_def.mpr (by dsimp; omega))

/-- Prefix sum $\sum_{j < i} s_j$ of increments `s : Fin r → ℕ`. -/
def partialSum {r : ℕ} (s : Fin r → ℕ) (i : Fin r) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ j.val < i.val), s j

/-- Definitional unfolding of `partialSum`. -/
theorem partialSum_def {r : ℕ} (s : Fin r → ℕ) (i : Fin r) :
    partialSum s i = ∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ j.val < i.val), s j := by rfl

/-- At index `0`, `partialSum s 0 = 0`. -/
@[simp, grind =]
theorem partialSum_zero {r : ℕ} (s : Fin (r + 1) → ℕ) : partialSum s 0 = 0 := by
  simp [partialSum_def]

/-- At successor index `i.succ`, `partialSum s i.succ = partialSum s i.castSucc + s i.castSucc`. -/
@[simp, grind =]
theorem partialSum_succ {r : ℕ} (s : Fin (r + 1) → ℕ) (i : Fin r) :
    partialSum s i.succ = partialSum s i.castSucc + s i.castSucc := by
  rw [partialSum_def, partialSum_def]
  have hfilt : (Finset.univ.filter fun j : Fin (r + 1) ↦ j.val < i.succ.val) =
      insert i.castSucc (Finset.univ.filter fun j : Fin (r + 1) ↦ j.val < i.castSucc.val) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, Fin.val_succ, Fin.val_castSucc,
      Finset.mem_insert, Fin.ext_iff, true_and]
    omega
  have hnotmem : i.castSucc ∉
      Finset.univ.filter (fun j : Fin (r + 1) ↦ j.val < i.castSucc.val) := by
    simp
  rw [hfilt, Finset.sum_insert hnotmem, add_comm]

/-- Telescoping sum of increments: for a monotone sequence `s : Fin r → ℕ`, the prefix sum of
`j ↦ s j - prevL s j` over `j < i` equals `prevL s i`. -/
@[simp]
theorem partialSum_sub_prevL {r : ℕ} {s : Fin r → ℕ} (hmono : Monotone s) (i : Fin r) :
    partialSum (fun j ↦ s j - prevL s j) i = prevL s i := by
  rw [partialSum_def]
  let g : ℕ → ℕ := fun m ↦
    if m = 0 then 0 else if hr : m - 1 < r then s ⟨m - 1, hr⟩ else 0
  have hg_tel : ∀ n ≤ r, ∑ m ∈ Finset.range n, (g (m + 1) - g m) = g n := by
    intro n hn
    induction n with
    | zero => simp [g]
    | succ n ihn =>
      rw [Finset.sum_range_succ, ihn (Nat.le_of_succ_le hn)]
      have hle : g n ≤ g (n + 1) := by
        by_cases hn0 : n = 0
        · subst hn0; simp [g]
        · have hr1 : n - 1 < r := by omega
          have hr2 : n < r := hn
          simp only [g, hn0, ↓reduceIte, hr1, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero,
            and_false, Nat.add_sub_cancel, hr2]
          exact hmono (Fin.le_def.mpr (by dsimp; omega))
      omega
  have hbij :
      (∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ j.val < i.val), (s j - prevL s j)) =
        ∑ m ∈ Finset.range i.val, (g (m + 1) - g m) := by
    refine Finset.sum_bij (fun j _ ↦ j.val)
      (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, lt_trans (Finset.mem_range.mp hm) i.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
      (fun j _ ↦ ?_)
    have hgm1 : g (j.val + 1) = s j := by
      simp [g, j.isLt]
    have hgm : g j.val = prevL s j := by
      rw [prevL_def]
      by_cases hj0 : j.val = 0
      · simp [g, hj0]
      · have hr1 : j.val - 1 < r := by omega
        simp [g, hj0, hr1]
    rw [hgm1, hgm]
  have hgi : g i.val = prevL s i := by
    rw [prevL_def]
    by_cases hi0 : i.val = 0
    · simp [g, hi0]
    · have hr1 : i.val - 1 < r := by omega
      simp [g, hi0, hr1]
  rw [hbij, hg_tel i.val i.isLt.le, hgi]

/-- The multi-point height function mapping a permutation `w` on `Fin N` to the vector of interval
heights $i \mapsto H^{(N)}_{[L_{i-1}, L_i); K}(w)$. -/
def multiHeightFun {r : ℕ} (L : Fin r → ℕ) (K : ℕ) {N : ℕ} (w : Equiv.Perm (Fin N)) :
    Fin r → ℕ :=
  fun i ↦ intervalHeightFun (prevL L i) (L i) K w

/-- Definitional unfolding of `multiHeightFun`. -/
theorem multiHeightFun_def {r : ℕ} (L : Fin r → ℕ) (K : ℕ) {N : ℕ} (w : Equiv.Perm (Fin N)) :
    multiHeightFun L K w = fun i ↦ intervalHeightFun (prevL L i) (L i) K w := by rfl

/-- Evaluation of `multiHeightFun` at coordinate `i`. -/
@[simp, grind =]
theorem multiHeightFun_apply {r : ℕ} (L : Fin r → ℕ) (K : ℕ) {N : ℕ}
    (w : Equiv.Perm (Fin N)) (i : Fin r) :
    multiHeightFun L K w i = intervalHeightFun (prevL L i) (L i) K w := by rfl

end MultiPointDefs

/-! ### Section 3.2b: Proposition 3.2 and Remark 3.3 Explicit Product Formulas -/

section MultiPointDistribution

private lemma intervalHeightFun_extendPrefix {L₀ N a b K s₀ : ℕ} (hm : L₀ ≤ N) (hK : K ≤ N)
    (ha : L₀ ≤ a) (hb : b ≤ N) (π : Fin L₀ ↪ Fin N) (hπ : prefixHeight K π = s₀)
    (τ : Equiv.Perm (Fin (N - L₀))) :
    intervalHeightFun a b K (Equiv.Perm.extendPrefix hm π τ) =
      intervalHeightFun (a - L₀) (b - L₀) (K - s₀) τ := by
  rw [intervalHeightFun_def, intervalHeightFun_def]
  refine Finset.card_bij (fun i hi ↦ (⟨i.val - L₀, by
      have := (Finset.mem_filter.mp hi).2.1; omega⟩ : Fin (N - L₀)))
    (fun i hi ↦ ?_)
    (fun i₁ hi₁ i₂ hi₂ h ↦ Fin.ext (by
      have := (Finset.mem_filter.mp hi₁).2.1
      have := (Finset.mem_filter.mp hi₂).2.1
      have hv := congrArg Fin.val h
      dsimp only at hv
      omega))
    (fun j hj ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rcases hi with ⟨hai, hib, hwi⟩
    have hge : L₀ ≤ i.val := le_trans ha hai
    rw [Equiv.Perm.extendPrefix_apply_ge hm π τ i hge] at hwi
    exact ⟨by omega, by omega, (complementVal_val_lt_iff hK π hπ _).mp hwi⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rcases hj with ⟨haj, hjb, hτj⟩
    refine ⟨⟨L₀ + j.val, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
    refine ⟨by dsimp; omega, by dsimp; omega, ?_⟩
    rw [Equiv.Perm.extendPrefix_apply_ge hm π τ ⟨L₀ + j.val, by omega⟩ (Nat.le_add_right L₀ j.val)]
    have hfin : (⟨L₀ + j.val - L₀, by omega⟩ : Fin (N - L₀)) = j := Fin.ext (by dsimp; omega)
    rw [hfin]
    exact (complementVal_val_lt_iff hK π hπ (τ j)).mpr hτj

/-- The joint distribution of the multi-point height vector $H^{(N)}_{L_1, \dots, L_r; K}(w)$ under
the Mallows measure $\mathcal{M}_N^q$ factorizes as a product of single-point height probabilities
over the sequential blocks $[L_{i-1}, L_i)$ of remaining sizes $N - L_{i-1}$ and remaining
thresholds $K - \sum_{j < i} s_j$. -/
theorem mallowsMeasure_real_multiHeightFun {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {r N K : ℕ}
    {L : Fin r → ℕ} (hmono : Monotone L) (hL : ∀ i, L i ≤ N) (hK : K ≤ N) (s : Fin r → ℕ) :
    (mallowsMeasure q N).real {w | multiHeightFun L K w = s} =
      ∏ i : Fin r,
        (mallowsMeasure q (N - prevL L i)).real
          {w | heightFun (L i - prevL L i) (K - partialSum s i) w = s i} := by
  induction r generalizing N K with
  | zero =>
    have huniv : ({w : Equiv.Perm (Fin N) | multiHeightFun L K w = s} :
        Set (Equiv.Perm (Fin N))) = Set.univ := by
      ext w
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      ext i
      exact Fin.elim0 i
    have hprob := isProbabilityMeasure_mallowsMeasure hq0 hq1 N
    rw [huniv, Finset.univ_eq_empty, Finset.prod_empty, Measure.real,
      measure_univ, ENNReal.toReal_one]
  | succ r ih =>
    let L₀ : ℕ := L 0
    let s₀ : ℕ := s 0
    have hm : L₀ ≤ N := hL 0
    let L' : Fin r → ℕ := fun j ↦ L j.succ - L₀
    let s' : Fin r → ℕ := fun j ↦ s j.succ
    have hmono' : Monotone L' := fun i j hij ↦
      Nat.sub_le_sub_right (hmono (Fin.succ_le_succ_iff.mpr hij)) L₀
    have hL' : ∀ j, L' j ≤ N - L₀ := fun j ↦ Nat.sub_le_sub_right (hL j.succ) L₀
    have hprev' : ∀ j : Fin r, prevL L' j = L j.castSucc - L₀ := fun j ↦ by
      rw [prevL_def]
      split_ifs with hj0
      · have hjz : j.castSucc = 0 := Fin.ext hj0
        simp [hjz, L₀]
      · have hjs : (⟨j.val - 1, by omega⟩ : Fin r).succ = j.castSucc := Fin.ext (by dsimp; omega)
        simp only [L', hjs]
    have h_iff : ∀ (π : Fin L₀ ↪ Fin N) (τ : Equiv.Perm (Fin (N - L₀))),
        multiHeightFun L K (Equiv.Perm.extendPrefix hm π τ) = s ↔
          prefixHeight K π = s₀ ∧ multiHeightFun L' (K - s₀) τ = s' := by
      intro π τ
      rw [funext_iff, Fin.forall_fin_succ]
      simp only [multiHeightFun_apply, prevL_zero, intervalHeightFun_zero_left]
      have h0_eq : heightFun L₀ K (Equiv.Perm.extendPrefix hm π τ) = prefixHeight K π := by
        rw [heightFun_eq_prefixHeight hm, Equiv.Perm.restrictPrefix_extendPrefix]
      rw [h0_eq]
      constructor
      · rintro ⟨hπ, hrest⟩
        refine ⟨hπ, funext fun j ↦ ?_⟩
        have hj := hrest j
        rw [prevL_succ, intervalHeightFun_extendPrefix hm hK
          (hmono (Fin.zero_le j.castSucc)) (hL j.succ) π hπ τ, ← hprev' j] at hj
        exact hj
      · rintro ⟨hπ, hrest⟩
        refine ⟨hπ, fun j ↦ ?_⟩
        have hj := congrFun hrest j
        rw [prevL_succ, intervalHeightFun_extendPrefix hm hK
          (hmono (Fin.zero_le j.castSucc)) (hL j.succ) π hπ τ, ← hprev' j]
        exact hj
    have h_factor :
        (mallowsMeasure q N).real {w | multiHeightFun L K w = s} =
          (mallowsMeasure q N).real {w | heightFun L₀ K w = s₀} *
            (mallowsMeasure q (N - L₀)).real {τ | multiHeightFun L' (K - s₀) τ = s'} := by
      have hgeneral : ∀ (P : Equiv.Perm (Fin (N - L₀)) → Prop) [DecidablePred P],
          (mallowsMeasure q N).real
              {w | prefixHeight K (w.restrictPrefix hm) = s₀ ∧ P (w.residualPerm hm)} =
            (∑ π ∈ Finset.univ.filter (fun π : Fin L₀ ↪ Fin N ↦ prefixHeight K π = s₀),
              q ^ π.partialInversionCount * (mallowsNorm q N / mallowsNorm q (N - L₀))) *
              (mallowsMeasure q (N - L₀)).real {τ | P τ} := by
        intro P _
        rw [mallowsMeasure_real_set hq0 N, mallowsMeasure_real_set hq0 (N - L₀)]
        simp_rw [Finset.sum_filter]
        rw [← Equiv.sum_comp (Equiv.Perm.prefixResidualEquiv hm).symm, Fintype.sum_prod_type]
        have hnorm_pos := mallowsNorm_pos hq0 hq1 (N - L₀)
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun π _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        simp only [Equiv.Perm.prefixResidualEquiv_symm_apply,
          Equiv.Perm.restrictPrefix_extendPrefix, Equiv.Perm.residualPerm_extendPrefix,
          mem_ofPred_eq]
        by_cases hπ : prefixHeight K π = s₀
        · simp only [hπ, true_and, ↓reduceIte]
          by_cases hP : P τ
          · simp only [hP, ↓reduceIte]
            rw [mallowsWeight_def, mallowsWeight_def, invCount_def,
              Equiv.Perm.card_inversions_eq_partial_add_residual _ hm,
              Equiv.Perm.restrictPrefix_extendPrefix, Equiv.Perm.residualPerm_extendPrefix,
              invCount_def, pow_add]
            field_simp [hnorm_pos.ne']
          · simp [hP]
        · simp [hπ]
      have hset_eq :
          ({w : Equiv.Perm (Fin N) | multiHeightFun L K w = s} : Set (Equiv.Perm (Fin N))) =
            {w | prefixHeight K (w.restrictPrefix hm) = s₀ ∧
              multiHeightFun L' (K - s₀) (w.residualPerm hm) = s'} := by
        ext w
        simp only [mem_ofPred_eq]
        have hw : Equiv.Perm.extendPrefix hm (w.restrictPrefix hm) (w.residualPerm hm) = w :=
          (Equiv.Perm.prefixResidualEquiv hm).symm_apply_apply w
        conv_lhs => rw [← hw]
        exact h_iff (w.restrictPrefix hm) (w.residualPerm hm)
      have hset0_eq :
          ({w : Equiv.Perm (Fin N) | heightFun L₀ K w = s₀} : Set (Equiv.Perm (Fin N))) =
            {w | prefixHeight K (w.restrictPrefix hm) = s₀ ∧ True} := by
        ext w
        simp [heightFun_eq_prefixHeight hm]
      have huniv_prob : (mallowsMeasure q (N - L₀)).real {τ | True} = 1 := by
        have hprob := isProbabilityMeasure_mallowsMeasure hq0 hq1 (N - L₀)
        simp [Measure.real]
      rw [hset_eq, hgeneral (fun τ ↦ multiHeightFun L' (K - s₀) τ = s'),
        hset0_eq, hgeneral (fun _ ↦ True), huniv_prob, mul_one]
    by_cases hsupp : L₀ + K - N ≤ s₀ ∧ s₀ ≤ min L₀ K
    · rw [h_factor, Fin.prod_univ_succ, partialSum_zero]
      congr 1
      rw [ih hmono' hL' (by omega) s']
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hprev_eq : N - L₀ - prevL L' j = N - prevL L j.succ := by
        rw [hprev' j, prevL_succ]
        have := hmono (Fin.zero_le j.castSucc)
        have := hL j.castSucc
        omega
      have hlen_eq : L' j - prevL L' j = L j.succ - prevL L j.succ := by
        rw [hprev' j, prevL_succ]
        dsimp only [L']
        have := hmono (Fin.zero_le j.castSucc)
        have := hmono (Fin.castSucc_le_succ j)
        omega
      have hsum_eq : K - s₀ - partialSum s' j = K - partialSum s j.succ := by
        have hps : partialSum s j.succ = s₀ + partialSum s' j := by
          simp only [partialSum_def, Finset.sum_filter, Fin.sum_univ_succ, Fin.val_zero,
            Fin.val_succ, Nat.zero_lt_succ, ↓reduceIte, Nat.add_lt_add_iff_right, s₀, s']
        rw [hps]
        omega
      rw [hprev_eq, hlen_eq, hsum_eq]
    · have hzero_left : (mallowsMeasure q N).real {w | heightFun L₀ K w = s₀} = 0 :=
        mallowsMeasure_real_heightFun_eq_zero_of_not_mem q hm hK hsupp
      rw [h_factor, hzero_left, zero_mul]
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (r + 1))) ?_
      rw [partialSum_zero]
      exact hzero_left

private lemma sub_partialSum_le_sub_prevL {r N K : ℕ} {L s : Fin r → ℕ}
    (hmono : Monotone L) (hL : ∀ i, L i ≤ N) (hK : K ≤ N)
    (hsK : ∀ i, s i ≤ K - partialSum s i)
    (hLK : ∀ i, (L i - prevL L i) + (K - partialSum s i) ≤ (N - prevL L i) + s i)
    (i : Fin r) :
    K - partialSum s i ≤ N - prevL L i := by
  by_cases hi0 : i.val = 0
  · have hprev0 : prevL L i = 0 := by simp [prevL_def, hi0]
    have hps0 : partialSum s i = 0 := by
      rw [partialSum_def]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have := (Finset.mem_filter.mp hj).2
      omega
    rw [hprev0, hps0, Nat.sub_zero, Nat.sub_zero]
    exact hK
  · let j : Fin r := ⟨i.val - 1, by omega⟩
    have hprev_eq : prevL L i = L j := by simp [prevL_def, hi0, j]
    have hps_eq : partialSum s i = partialSum s j + s j := by
      rw [partialSum_def, partialSum_def]
      have hfilt : (Finset.univ.filter fun k : Fin r ↦ k.val < i.val) =
          insert j (Finset.univ.filter fun k : Fin r ↦ k.val < j.val) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_insert, Fin.ext_iff, true_and, j]
        omega
      have hnotmem : j ∉ Finset.univ.filter (fun k : Fin r ↦ k.val < j.val) := by simp
      rw [hfilt, Finset.sum_insert hnotmem, add_comm]
    have h1 := prevL_le hmono j
    have h2 := hL j
    have h3 := hsK j
    have h4 := hLK j
    rw [hprev_eq, hps_eq]
    omega

/-- Explicit finite $q$-Pochhammer product formula for the multi-point height distribution under
sequential support bounds. -/
theorem mallowsMeasure_real_multiHeightFun_eq_prod_qPochhammer {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {r N K : ℕ} {L s : Fin r → ℕ} (hmono : Monotone L) (hL : ∀ i, L i ≤ N) (hK : K ≤ N)
    (hsL : ∀ i, s i ≤ L i - prevL L i) (hsK : ∀ i, s i ≤ K - partialSum s i)
    (hLK : ∀ i, (L i - prevL L i) + (K - partialSum s i) ≤ (N - prevL L i) + s i) :
    (mallowsMeasure q N).real {w | multiHeightFun L K w = s} =
      ∏ i : Fin r,
        q ^ ((K - partialSum s i - s i) * (L i - prevL L i - s i)) *
          (QAnalogue.qPochhammer q q (K - partialSum s i) *
            QAnalogue.qPochhammer q q (L i - prevL L i) *
            QAnalogue.qPochhammer q q (N - prevL L i - (K - partialSum s i)) *
            QAnalogue.qPochhammer q q (N - prevL L i - (L i - prevL L i))) /
          (QAnalogue.qPochhammer q q (s i) *
            QAnalogue.qPochhammer q q (K - partialSum s i - s i) *
            QAnalogue.qPochhammer q q (L i - prevL L i - s i) *
            QAnalogue.qPochhammer q q
              (N - prevL L i + s i - (K - partialSum s i) - (L i - prevL L i)) *
            QAnalogue.qPochhammer q q (N - prevL L i)) := by
  rw [mallowsMeasure_real_multiHeightFun hq0 hq1 hmono hL hK s]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact mallowsMeasure_real_heightFun_eq_qPochhammer hq0 hq1
    (Nat.sub_le_sub_right (hL i) _)
    (sub_partialSum_le_sub_prevL hmono hL hK hsK hLK i)
    (hsL i) (hsK i) (hLK i)

/-- Explicit infinite $q$-Pochhammer product formula for the multi-point height distribution under
sequential support bounds. -/
theorem mallowsMeasure_real_multiHeightFun_eq_prod_qPochhammerInf {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q < 1) {r N K : ℕ} {L s : Fin r → ℕ} (hmono : Monotone L) (hL : ∀ i, L i ≤ N)
    (hK : K ≤ N) (hsL : ∀ i, s i ≤ L i - prevL L i) (hsK : ∀ i, s i ≤ K - partialSum s i)
    (hLK : ∀ i, (L i - prevL L i) + (K - partialSum s i) ≤ (N - prevL L i) + s i) :
    (mallowsMeasure q N).real {w | multiHeightFun L K w = s} =
      ∏ i : Fin r,
        q ^ ((K - partialSum s i - s i) * (L i - prevL L i - s i)) *
          (TauCeti.qPochhammerInf (q ^ (s i + 1)) q *
            TauCeti.qPochhammerInf (q ^ (N - prevL L i + 1)) q *
            TauCeti.qPochhammerInf (q ^ (K - partialSum s i - s i + 1)) q *
            TauCeti.qPochhammerInf (q ^ (L i - prevL L i - s i + 1)) q *
            TauCeti.qPochhammerInf
              (q ^ (N - prevL L i + s i + 1 - (K - partialSum s i) - (L i - prevL L i))) q) /
          (TauCeti.qPochhammerInf (q ^ (K - partialSum s i + 1)) q *
            TauCeti.qPochhammerInf (q ^ (L i - prevL L i + 1)) q *
            TauCeti.qPochhammerInf (q ^ (N - prevL L i - (K - partialSum s i) + 1)) q *
            TauCeti.qPochhammerInf (q ^ (N - prevL L i - (L i - prevL L i) + 1)) q *
            TauCeti.qPochhammerInf q q) := by
  rw [mallowsMeasure_real_multiHeightFun hq0 hq1 hmono hL hK s]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact mallowsMeasure_real_heightFun_eq_qPochhammerInf hq0 hq1
    (Nat.sub_le_sub_right (hL i) _)
    (sub_partialSum_le_sub_prevL hmono hL hK hsK hLK i)
    (hsL i) (hsK i) (hLK i)

end MultiPointDistribution

/-! ### Section 4.4 Prerequisite: Cumulative Multi-Point Height Factorization -/

section CumulativeMultiPointHeight

/-- For monotone cutoffs `K` and monotone cumulative counts `s`, the cumulative height conditions
`∀ i, heightFun (K i) L u = s i` are equivalent to the interval-increment condition
`multiHeightFun K L u = fun i ↦ s i - prevL s i`. -/
theorem forall_heightFun_eq_iff_multiHeightFun_eq {r N L : ℕ} {K s : Fin r → ℕ}
    (hmonoK : Monotone K) (hmonos : Monotone s) (u : Equiv.Perm (Fin N)) :
    (∀ i : Fin r, heightFun (K i) L u = s i) ↔
      multiHeightFun K L u = fun i ↦ s i - prevL s i := by
  rw [funext_iff]
  constructor
  · intro h i
    rw [multiHeightFun_apply]
    by_cases hi0 : i.val = 0
    · have hpK : prevL K i = 0 := by simp [prevL_def, hi0]
      have hps : prevL s i = 0 := by simp [prevL_def, hi0]
      rw [hpK, hps, intervalHeightFun_zero_left, Nat.sub_zero, h i]
    · let j : Fin r := ⟨i.val - 1, by omega⟩
      have hpK : prevL K i = K j := by simp [prevL_def, hi0, j]
      have hps : prevL s i = s j := by simp [prevL_def, hi0, j]
      have hKj : K j ≤ K i := hmonoK (Fin.le_def.mpr (by dsimp [j]; omega))
      have hadd := heightFun_add_intervalHeightFun hKj L u
      rw [h j, h i] at hadd
      rw [hpK, hps]
      omega
  · intro h
    suffices h_ind : ∀ n (hn : n < r), heightFun (K ⟨n, hn⟩) L u = s ⟨n, hn⟩ from
      fun i ↦ h_ind i.val i.isLt
    intro n
    induction n with
    | zero =>
      intro hn
      have h0 := h ⟨0, hn⟩
      rw [multiHeightFun_apply] at h0
      have hpK : prevL K ⟨0, hn⟩ = 0 := by simp [prevL_def]
      have hps : prevL s ⟨0, hn⟩ = 0 := by simp [prevL_def]
      rw [hpK, hps, intervalHeightFun_zero_left, Nat.sub_zero] at h0
      exact h0
    | succ m ihm =>
      intro hn
      let i' : Fin r := ⟨m + 1, hn⟩
      let j' : Fin r := ⟨m, Nat.lt_of_succ_lt hn⟩
      have hj_eq : heightFun (K j') L u = s j' := ihm (Nat.lt_of_succ_lt hn)
      have hi_inc := h i'
      rw [multiHeightFun_apply] at hi_inc
      have hpK : prevL K i' = K j' := by simp [prevL_def, i', j']
      have hps : prevL s i' = s j' := by simp [prevL_def, i', j']
      have hK_le : K j' ≤ K i' := hmonoK (Fin.le_def.mpr (Nat.le_succ m))
      have hs_le : s j' ≤ s i' := hmonos (Fin.le_def.mpr (Nat.le_succ m))
      have hadd := heightFun_add_intervalHeightFun hK_le L u
      rw [hpK, hps] at hi_inc
      rw [← hadd, hj_eq, hi_inc]
      exact Nat.add_sub_of_le hs_le

/-- By permutation inversion symmetry and `forall_heightFun_eq_iff_multiHeightFun_eq`, the joint
Mallows probability of cumulative heights `heightFun L (K i) w = s i` equals that of the
multi-point height vector `multiHeightFun K L w = fun i ↦ s i - prevL s i`. -/
theorem mallowsMeasure_real_forall_heightFun_eq_multiHeightFun {q : ℝ} (hq0 : 0 ≤ q)
    {r N L : ℕ} {K s : Fin r → ℕ} (hmonoK : Monotone K) (hmonos : Monotone s) :
    (mallowsMeasure q N).real {w | ∀ i : Fin r, heightFun L (K i) w = s i} =
      (mallowsMeasure q N).real {w | multiHeightFun K L w = fun i ↦ s i - prevL s i} := by
  rw [mallowsMeasure_real_set hq0 N, mallowsMeasure_real_set hq0 N]
  refine Finset.sum_bij (fun w _ ↦ w⁻¹)
    (fun w hw ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, mem_ofPred_eq, true_and] at hw ⊢
      exact (forall_heightFun_eq_iff_multiHeightFun_eq hmonoK hmonos w⁻¹).mp fun i ↦ by
        rw [heightFun_inv]; exact hw i)
    (fun _ _ _ _ h ↦ inv_injective h)
    (fun u hu ↦ ⟨u⁻¹, by
      simp only [Finset.mem_filter, Finset.mem_univ, mem_ofPred_eq, true_and] at hu ⊢
      have hu' := (forall_heightFun_eq_iff_multiHeightFun_eq hmonoK hmonos u).mpr hu
      intro i
      rw [← heightFun_inv, inv_inv]
      exact hu' i, inv_inv u⟩)
    (fun w _ ↦ (mallowsWeight_inv q w).symm)

/-- Factorization of the joint Mallows probability of cumulative heights
`∀ i, heightFun L (K i) w = s i` into single-point height probabilities of
`heightFun (K i - prevL K i) (L - prevL s i)`. -/
theorem mallowsMeasure_real_forall_heightFun_eq {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {r N L : ℕ} {K s : Fin r → ℕ} (hL : L ≤ N) (hmonoK : Monotone K)
    (hK : ∀ i, K i ≤ N) (hmonos : Monotone s) :
    (mallowsMeasure q N).real {w | ∀ i : Fin r, heightFun L (K i) w = s i} =
      ∏ i : Fin r,
        (mallowsMeasure q (N - prevL K i)).real
          {τ | heightFun (K i - prevL K i) (L - prevL s i) τ = s i - prevL s i} := by
  rw [mallowsMeasure_real_forall_heightFun_eq_multiHeightFun hq0 hmonoK hmonos,
    mallowsMeasure_real_multiHeightFun hq0 hq1 hmonoK hK hL]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [partialSum_sub_prevL hmonos i]

/-- Swapped-argument form of `mallowsMeasure_real_forall_heightFun_eq`, expressing each block
factor in terms of `heightFun (L - prevL s i) (K i - prevL K i)`. -/
theorem mallowsMeasure_real_forall_heightFun_eq_swap {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {r N L : ℕ} {K s : Fin r → ℕ} (hL : L ≤ N) (hmonoK : Monotone K)
    (hK : ∀ i, K i ≤ N) (hmonos : Monotone s) :
    (mallowsMeasure q N).real {w | ∀ i : Fin r, heightFun L (K i) w = s i} =
      ∏ i : Fin r,
        (mallowsMeasure q (N - prevL K i)).real
          {τ | heightFun (L - prevL s i) (K i - prevL K i) τ = s i - prevL s i} := by
  rw [mallowsMeasure_real_forall_heightFun_eq hq0 hq1 hL hmonoK hK hmonos]
  refine Finset.prod_congr rfl fun i _ ↦ mallowsMeasure_heightFun_swap hq0 _ _ _ _

end CumulativeMultiPointHeight

end Papers.arxiv_2409_10415
