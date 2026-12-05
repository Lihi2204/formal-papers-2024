module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustafa Ismail Ozkaraca, "The Fibonacci
   Space-Filling Curve", arXiv:2406.05583 (v1), https://arxiv.org/abs/2406.05583v1. Original
   paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_05583.ScaledPartitions

/-!
# The Fibonacci Space-Filling Curve `F` and Connectedness

Formalization of Section 3 (`main.tex:2833-2958`) of `arXiv:2406.05583v1` (*The Fibonacci
Space-Filling Curve*):
1. Limit curve `fibonacciCurve p` (`fibCurve := fibonacciCurve .A1p`) via Cantor nested
   intersection over `ScaledPartitions`, well-definedness across boundary interval sequences
   (`fibonacciCurve_eq_of_nested`), and exact subdivision-point evaluation
   (`fibonacciCurve_subdivPt`, `fibonacciCurve_zero`, `fibonacciCurve_one`, `fibCurve_endpoints`).
2. Theorem `t_fibonacci_sfc`: maps `[0, 1]` into `[0, 1]²`, surjectivity onto `[0, 1]²`,
   continuity via the sharp modulus `2 * √2 * φ^(-N) < ε` for `|x - y| < φ^(-2N-2)`,
   `1/2`-Hölder continuity, and endpoints `(0, 0)` and `(1, 0)`.
3. Connectedness (`main.tex:2958`): consecutive scaled tiles `J^k_i` and `J^k_{i+1}` share a
   nondegenerate grid edge of length at least `φ^(-(k+1))` (`scaledTiles_share_edge`,
   `fibonacciCurve_connected`).

## Main declarations

* `Papers.arxiv_2406_05583.fibonacciCurve`, `fibCurve`, `fibonacciCurve_mem_scaledTileSupport`,
  `fibonacciCurve_eq_of_nested`, `fibonacciCurve_subdivPt`, `fibonacciCurve_zero`,
  `fibonacciCurve_one`, `fibCurve_endpoints`.
* `Papers.arxiv_2406_05583.t_fibonacci_sfc_mapsTo`, `t_fibonacci_sfc_surjective`,
  `t_fibonacci_sfc_modulus`, `t_fibonacci_sfc_continuousOn`, `t_fibonacci_sfc_holder`,
  `t_fibonacci_sfc`.
* `Papers.arxiv_2406_05583.scaledTiles_share_edge`, `fibonacciCurve_connected`.

## Source correspondence

* `main.tex` (`arXiv:2406.05583v1`, Section 3):
  - Theorem `t_fibonacci_sfc` (`main.tex:2837-2956`): `fibonacciCurve`, `fibCurve`,
    `fibonacciCurve_eq_of_nested`, `t_fibonacci_sfc_mapsTo`, `t_fibonacci_sfc_surjective`,
    `t_fibonacci_sfc_modulus`, `t_fibonacci_sfc_continuousOn`, `t_fibonacci_sfc_holder`,
    `t_fibonacci_sfc`.
  - Connectedness (`main.tex:2958`): `scaledTiles_share_edge`, `fibonacciCurve_connected`.

## Formalization Notes

* `main.tex:2955` chooses `h_N < ε` and `|x - y| < g_N / 2`; `t_fibonacci_sfc_modulus` and
  `t_fibonacci_sfc_continuousOn` formalize the sharp corrected modulus `2 * h_N < ε` and
  `δ = φ^(-2N-2)` (see `Papers/arxiv_2406_05583/Errata.lean` and `README.md`).
-/

public section

namespace Papers.arxiv_2406_05583

open EuclideanGeometry Metric Set
open scoped Pointwise BigOperators

/-! ### 1. Nested-intersection limit curve `fibonacciCurve` -/

private lemma gc_zero_add (x : GoldenCoord) : 0 + x = x :=
  GoldenCoord.toReal_injective (by simp)

private lemma gc_add_zero (x : GoldenCoord) : x + 0 = x :=
  GoldenCoord.toReal_injective (by simp)

private noncomputable def nestedIdxAux (p : Proto24) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∀ k : ℕ, { i : ℕ // i < (omegaList k p).length ∧ t ∈ scaledInterval p k i }
  | 0 =>
    ⟨0, by simp [omegaList_zero], by
      rw [mem_scaledInterval_iff, subdivPt_zero,
        show (0 + 1 : ℕ) = (omegaList 0 p).length by simp [omegaList_zero], subdivPt_length]
      exact ht⟩
  | k + 1 =>
    let prev := nestedIdxAux p t ht k
    let hex := exists_refine_scaledInterval prev.2.1 prev.2.2
    let r := Classical.choose hex
    have hspec := Classical.choose_spec hex
    ⟨refineStart p k prev.1 + r,
      (omegaList_succ_getElem_refine p k prev.1 r prev.2.1 hspec.1).1, hspec.2⟩

private lemma nestedIdxAux_refine (p : Proto24) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    scaledTileSupport p (k + 1) (nestedIdxAux p t ht (k + 1)).1
        (nestedIdxAux p t ht (k + 1)).2.1 ⊆
      scaledTileSupport p k (nestedIdxAux p t ht k).1 (nestedIdxAux p t ht k).2.1 := by
  let prev := nestedIdxAux p t ht k
  let hex := exists_refine_scaledInterval prev.2.1 prev.2.2
  exact scaledTileSupport_refine_subset p k prev.1 (Classical.choose hex) prev.2.1
    (Classical.choose_spec hex).1

private lemma exists_mem_iInter_nested (p : Proto24) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (⋂ k : ℕ, scaledTileSupport p k (nestedIdxAux p t ht k).1
      (nestedIdxAux p t ht k).2.1).Nonempty :=
  IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun k ↦ scaledTileSupport p k (nestedIdxAux p t ht k).1 (nestedIdxAux p t ht k).2.1)
    (nestedIdxAux_refine p t ht)
    (fun k ↦ scaledTileSupport_nonempty p k _ _)
    (scaledTileSupport_isCompact p 0 _ _)
    (fun k ↦ scaledTileSupport_isClosed p k _ _)

private noncomputable def fibCurveIcc (p : Proto24) (t : Set.Icc (0 : ℝ) 1) :
    EuclideanSpace ℝ (Fin 2) :=
  Classical.choose (exists_mem_iInter_nested p t.1 t.2)

/-- The Fibonacci limit curve `F_p : [0, 1] → ℝ²` attached to prototile `p` (clamped outside
`[0, 1]` to `max 0 (min 1 t)`). -/
noncomputable def fibonacciCurve (p : Proto24) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  fibCurveIcc p ⟨max 0 (min 1 t), ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 t)⟩⟩

/-- The primary Fibonacci Space-Filling Curve `F = fibonacciCurve .A1p`. -/
noncomputable def fibCurve : ℝ → EuclideanSpace ℝ (Fin 2) :=
  fibonacciCurve .A1p

theorem fibCurve_def (t : ℝ) : fibCurve t = fibonacciCurve .A1p t := by rfl

private lemma fibonacciCurve_mem_nestedIdx (p : Proto24) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (k : ℕ) :
    fibonacciCurve p t ∈
      scaledTileSupport p k (nestedIdxAux p t ht k).1 (nestedIdxAux p t ht k).2.1 := by
  have hsub : (⟨max 0 (min 1 t), ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 t)⟩⟩ :
      Set.Icc (0 : ℝ) 1) = ⟨t, ht⟩ := by
    apply Subtype.ext
    dsimp only
    rw [min_eq_right ht.2, max_eq_right ht.1]
  have hval : fibonacciCurve p t = fibCurveIcc p ⟨t, ht⟩ := congrArg (fibCurveIcc p) hsub
  rw [hval]
  exact Set.mem_iInter.mp (Classical.choose_spec (exists_mem_iInter_nested p t ht)) k

private lemma scaledTileSupport_congr {p : Proto24} {k i j : ℕ} (hij : i = j)
    (hi : i < (omegaList k p).length) (hj : j < (omegaList k p).length) :
    scaledTileSupport p k i hi = scaledTileSupport p k j hj := by
  subst hij; rfl

private lemma dist_le_of_nested_aux (p : Proto24) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {k i : ℕ} (hi : i < (omegaList k p).length) (hti : t ∈ scaledInterval p k i)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ scaledTileSupport p k i hi) :
    dist z (fibonacciCurve p t) ≤ 2 * (Real.sqrt 2 * (Real.goldenRatio⁻¹) ^ k) := by
  set j := (nestedIdxAux p t ht k).1
  have hj : j < (omegaList k p).length := (nestedIdxAux p t ht k).2.1
  have htj : t ∈ scaledInterval p k j := (nestedIdxAux p t ht k).2.2
  have hfj : fibonacciCurve p t ∈ scaledTileSupport p k j hj :=
    fibonacciCurve_mem_nestedIdx p ht k
  have hdiam_i : ∀ a b, a ∈ scaledTileSupport p k i hi → b ∈ scaledTileSupport p k i hi →
      dist a b ≤ Real.sqrt 2 * (Real.goldenRatio⁻¹) ^ k := fun a b ha hb ↦
    (Metric.dist_le_diam_of_mem (scaledTileSupport_isCompact p k i hi).isBounded ha hb).trans
      (scaledTileSupport_diam_le p k i hi)
  have hdiam_j : ∀ a b, a ∈ scaledTileSupport p k j hj → b ∈ scaledTileSupport p k j hj →
      dist a b ≤ Real.sqrt 2 * (Real.goldenRatio⁻¹) ^ k := fun a b ha hb ↦
    (Metric.dist_le_diam_of_mem (scaledTileSupport_isCompact p k j hj).isBounded ha hb).trans
      (scaledTileSupport_diam_le p k j hj)
  rcases scaledInterval_adj_of_inter hi hj hti htj with hij | h1 | h2
  · have hfj' : fibonacciCurve p t ∈ scaledTileSupport p k i hi :=
      scaledTileSupport_congr hij hi hj ▸ hfj
    have hnn : 0 ≤ Real.sqrt 2 * (Real.goldenRatio⁻¹) ^ k :=
      mul_nonneg (Real.sqrt_nonneg 2) (pow_nonneg inv_goldenRatio_pos.le k)
    linarith [hdiam_i z (fibonacciCurve p t) hz hfj']
  · obtain ⟨w, hwi, hwj⟩ := scaledTileSupport_adj_inter_nonempty p k i (by omega)
    have hwj' : w ∈ scaledTileSupport p k j hj := scaledTileSupport_congr h1 (by omega) hj ▸ hwj
    exact (dist_triangle z w (fibonacciCurve p t)).trans
      (by linarith [hdiam_i z w hz hwi, hdiam_j w (fibonacciCurve p t) hwj' hfj])
  · obtain ⟨w, hwj, hwi⟩ := scaledTileSupport_adj_inter_nonempty p k j (by omega)
    have hwi' : w ∈ scaledTileSupport p k i hi := scaledTileSupport_congr h2 (by omega) hi ▸ hwi
    exact (dist_triangle z w (fibonacciCurve p t)).trans
      (by linarith [hdiam_i z w hz hwi', hdiam_j w (fibonacciCurve p t) hwj hfj])

private noncomputable def nestedFromIntervalStep (p : Proto24) {t : ℝ} (k i : ℕ)
    (hi : i < (omegaList k p).length) (hti : t ∈ scaledInterval p k i) :
    ∀ n : ℕ, { r : ℕ // r < (omegaList (k + n) p).length ∧ t ∈ scaledInterval p (k + n) r }
  | 0 => ⟨i, hi, hti⟩
  | n + 1 =>
    let prev := nestedFromIntervalStep p k i hi hti n
    let hex := exists_refine_scaledInterval prev.2.1 prev.2.2
    ⟨refineStart p (k + n) prev.1 + Classical.choose hex,
      (omegaList_succ_getElem_refine p (k + n) prev.1 _ prev.2.1
        (Classical.choose_spec hex).1).1,
      (Classical.choose_spec hex).2⟩

private lemma nested_from_interval (p : Proto24) {t : ℝ} (k i : ℕ)
    (hi : i < (omegaList k p).length) (hti : t ∈ scaledInterval p k i) :
    ∃ m : (n : ℕ) → { r : ℕ // r < (omegaList (k + n) p).length },
      (m 0).1 = i ∧
      (∀ n, t ∈ scaledInterval p (k + n) (m n).1) ∧
      (∀ n, scaledTileSupport p (k + n + 1) (m (n + 1)).1 (m (n + 1)).2 ⊆
        scaledTileSupport p (k + n) (m n).1 (m n).2) := by
  refine ⟨fun n ↦ ⟨(nestedFromIntervalStep p k i hi hti n).1,
      (nestedFromIntervalStep p k i hi hti n).2.1⟩, rfl,
    fun n ↦ (nestedFromIntervalStep p k i hi hti n).2.2, fun n ↦ ?_⟩
  let prev := nestedFromIntervalStep p k i hi hti n
  let hex := exists_refine_scaledInterval prev.2.1 prev.2.2
  exact scaledTileSupport_refine_subset p (k + n) prev.1 (Classical.choose hex) prev.2.1
    (Classical.choose_spec hex).1

private lemma tendsto_inv_pow_add_const (k : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ (Real.goldenRatio⁻¹) ^ (k + n)) Filter.atTop (nhds 0) := by
  have hmul : Filter.Tendsto (fun n : ℕ ↦ (Real.goldenRatio⁻¹) ^ k * (Real.goldenRatio⁻¹) ^ n)
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := (Real.goldenRatio⁻¹) ^ k)).mul
      tendsto_inv_pow_goldenRatio
  simpa only [pow_add] using hmul

/-- Universal interval-to-tile membership: whenever `t ∈ I^k_i`, `fibonacciCurve p t ∈ J^k_i`. -/
theorem fibonacciCurve_mem_scaledTileSupport {p : Proto24} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {k i : ℕ} (hi : i < (omegaList k p).length) (hti : t ∈ scaledInterval p k i) :
    fibonacciCurve p t ∈ scaledTileSupport p k i hi := by
  obtain ⟨m, hm0, hmt, hmsub⟩ := nested_from_interval p k i hi hti
  have hne : (⋂ n : ℕ, scaledTileSupport p (k + n) (m n).1 (m n).2).Nonempty :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n ↦ scaledTileSupport p (k + n) (m n).1 (m n).2) hmsub
      (fun n ↦ scaledTileSupport_nonempty p (k + n) (m n).1 (m n).2)
      (scaledTileSupport_isCompact p (k + 0) (m 0).1 (m 0).2)
      (fun n ↦ scaledTileSupport_isClosed p (k + n) (m n).1 (m n).2)
  obtain ⟨z, hz⟩ := hne
  rw [Set.mem_iInter] at hz
  have hdist : ∀ n : ℕ,
      dist z (fibonacciCurve p t) ≤ 2 * (Real.sqrt 2 * (Real.goldenRatio⁻¹) ^ (k + n)) :=
    fun n ↦ dist_le_of_nested_aux p ht (m n).2 (hmt n) (hz n)
  have htend : Filter.Tendsto (fun n : ℕ ↦ 2 * (Real.sqrt 2 * (Real.goldenRatio⁻¹) ^ (k + n)))
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      tendsto_const_nhds.mul (tendsto_const_nhds.mul (tendsto_inv_pow_add_const k))
  have hzero : dist z (fibonacciCurve p t) = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds htend
      (Filter.Eventually.of_forall hdist)) dist_nonneg
  have hzf : z = fibonacciCurve p t := dist_eq_zero.mp hzero
  rw [← hzf]
  have hz0 := hz 0
  simpa [hm0] using hz0

/-- Well-definedness (`main.tex:2949-2953`): for any sequence `m_k` with `t ∈ I^k_{m_k}`,
`⋂ k, J^k_{m_k} = {fibonacciCurve p t}`. -/
theorem fibonacciCurve_eq_of_nested {p : Proto24} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {m : ℕ → ℕ} (hm : ∀ k, ∃ _ : m k < (omegaList k p).length, t ∈ scaledInterval p k (m k))
    {y : EuclideanSpace ℝ (Fin 2)}
    (hy : ∀ k, y ∈ scaledTileSupport p k (m k) (hm k).1) :
    fibonacciCurve p t = y := by
  have hdist : ∀ k : ℕ,
      dist (fibonacciCurve p t) y ≤ Real.sqrt 2 * (Real.goldenRatio⁻¹) ^ k := fun k ↦
    (Metric.dist_le_diam_of_mem (scaledTileSupport_isCompact p k (m k) (hm k).1).isBounded
      (fibonacciCurve_mem_scaledTileSupport ht (hm k).1 (hm k).2) (hy k)).trans
      (scaledTileSupport_diam_le p k (m k) (hm k).1)
  have htend : Filter.Tendsto (fun k : ℕ ↦ Real.sqrt 2 * (Real.goldenRatio⁻¹) ^ k)
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul tendsto_inv_pow_goldenRatio
  have hzero : dist (fibonacciCurve p t) y = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds htend
      (Filter.Eventually.of_forall hdist)) dist_nonneg
  exact dist_eq_zero.mp hzero

/-! ### 2. Exact subdivision-point evaluation and endpoints -/

private lemma omegaList_head_succ_step (m : ℕ) (q : Proto24) :
    (omegaList (m + 1) q).head (omegaList_nonempty (m + 1) q) =
      (let y := (omegaList m q).head (omegaList_nonempty m q)
       let c := (omegaChildren y.1)[0]'(List.length_pos_of_ne_nil (omegaChildren_nonempty _))
       (c.1, y.2.1.mulPhi + c.2.1, y.2.2.mulPhi + c.2.2)) := by
  have heq : omegaList (m + 1) q = omegaStepList (omegaList m q) := omegaList_succ_eq_step m q
  have hhead_congr : ∀ {l₁ l₂ : List (Proto24 × GoldenCoord × GoldenCoord)}
      (h : l₁ = l₂) (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []), l₁.head h₁ = l₂.head h₂ := by
    intro _ _ h _ _; subst h; rfl
  have hhead : (omegaList (m + 1) q).head (omegaList_nonempty (m + 1) q) =
      (omegaStepList (omegaList m q)).head (heq ▸ omegaList_nonempty (m + 1) q) :=
    hhead_congr heq _ _
  have hhead' : (omegaStepList (omegaList m q)).head (heq ▸ omegaList_nonempty (m + 1) q) =
      ((omegaList m q).flatMap fun y ↦ (omegaChildren y.1).map fun c ↦
          (c.1, y.2.1.mulPhi + c.2.1, y.2.2.mulPhi + c.2.2)).head
        (omegaStepList_def (omegaList m q) ▸ (heq ▸ omegaList_nonempty (m + 1) q)) :=
    hhead_congr (omegaStepList_def (omegaList m q)) _ _
  rw [hhead, hhead']
  obtain ⟨y, ys, hcons⟩ := List.exists_cons_of_ne_nil (omegaList_nonempty m q)
  have hmap_ne : ((omegaChildren y.1).map fun c ↦
      (c.1, y.2.1.mulPhi + c.2.1, y.2.2.mulPhi + c.2.2)) ≠ [] := fun hm ↦
    omegaChildren_nonempty y.1 (List.map_eq_nil_iff.mp hm)
  have hl1 : ((omegaList m q).flatMap fun y ↦ (omegaChildren y.1).map fun c ↦
      (c.1, y.2.1.mulPhi + c.2.1, y.2.2.mulPhi + c.2.2)).head
      (omegaStepList_def (omegaList m q) ▸ (heq ▸ omegaList_nonempty (m + 1) q)) =
      ((y :: ys).flatMap fun y ↦ (omegaChildren y.1).map fun c ↦
        (c.1, y.2.1.mulPhi + c.2.1, y.2.2.mulPhi + c.2.2)).head
        (by rw [← hcons]; exact omegaStepList_def (omegaList m q) ▸
          (heq ▸ omegaList_nonempty (m + 1) q)) :=
    hhead_congr (congrArg (fun l ↦ l.flatMap fun y ↦ (omegaChildren y.1).map fun c ↦
      (c.1, y.2.1.mulPhi + c.2.1, y.2.2.mulPhi + c.2.2)) hcons) _ _
  have hr1 : (omegaList m q).head (omegaList_nonempty m q) =
      (y :: ys).head (by simp) := hhead_congr hcons _ _
  rw [hl1, hr1]
  simp only [List.flatMap_cons, List.head_append_of_ne_nil hmap_ne, List.head_eq_getElem,
    List.getElem_map, List.getElem_cons_zero]

private lemma refineStart_iter_idx (p : Proto24) (k i : ℕ) (hi : i < (omegaList k p).length) :
    ∀ m : ℕ, ∃ j : ℕ, ∃ hj : j < (omegaList (k + m) p).length,
      subdivPt p (k + m) j = subdivPt p k i ∧
      (omegaList (k + m) p)[j]'hj =
        (let y := (omegaList k p)[i]
         let z := (omegaList m y.1).head (omegaList_nonempty m y.1)
         (z.1, y.2.1.mulPhiPow m + z.2.1, y.2.2.mulPhiPow m + z.2.2)) := by
  intro m
  induction m with
  | zero =>
    exact ⟨i, hi, rfl, by simp [omegaList_zero, GoldenCoord.mulPhiPow_zero, gc_add_zero]⟩
  | succ m ih =>
    obtain ⟨j, hj, hsub, heq⟩ := ih
    obtain ⟨hlt, heq'⟩ := omegaList_succ_getElem_refine p (k + m) j 0 hj
      (List.length_pos_of_ne_nil (omegaChildren_nonempty _))
    have hlt' : refineStart p (k + m) j + 0 < (omegaList (k + (m + 1)) p).length := by
      simpa only [Nat.add_zero, ← Nat.add_assoc] using hlt
    refine ⟨refineStart p (k + m) j + 0, hlt', ?_, ?_⟩
    · simpa only [Nat.add_zero, ← Nat.add_assoc] using
        (subdivPt_refineStart p (k + m) j hj.le).trans hsub
    · dsimp only at heq ⊢
      have he1 : (omegaList (k + (m + 1)) p)[refineStart p (k + m) j + 0]'hlt' =
          (omegaList (k + m + 1) p)[refineStart p (k + m) j + 0]'hlt := rfl
      rw [he1, heq']
      dsimp only
      rw [heq, omegaList_head_succ_step m (omegaList k p)[i].1]
      dsimp only
      refine Prod.ext rfl (Prod.ext ?_ ?_) <;> apply GoldenCoord.toReal_injective <;>
        simp [GoldenCoord.toReal_add, GoldenCoord.toReal_mulPhi, GoldenCoord.toReal_mulPhiPow] <;>
        ring

private lemma refineStart_head_subdivPt_eq (p : Proto24) (k i : ℕ) (hi : i < (omegaList k p).length)
    (m : ℕ) :
    ∃ j : ℕ, ∃ hj : j < (omegaList (k + m) p).length,
      subdivPt p k i ∈ scaledInterval p (k + m) j ∧
      scaledFactor (k + m) • pt2
          (((omegaList k p)[i].2.1.mulPhiPow m +
            ((omegaList m (omegaList k p)[i].1).head (omegaList_nonempty _ _)).2.1).toReal +
            (protoStartG ((omegaList m (omegaList k p)[i].1).head
              (omegaList_nonempty _ _)).1).1.toReal)
          (((omegaList k p)[i].2.2.mulPhiPow m +
            ((omegaList m (omegaList k p)[i].1).head (omegaList_nonempty _ _)).2.2).toReal +
            (protoStartG ((omegaList m (omegaList k p)[i].1).head
              (omegaList_nonempty _ _)).1).2.toReal) ∈
        scaledTileSupport p (k + m) j hj := by
  obtain ⟨j, hj, hsub, heq⟩ := refineStart_iter_idx p k i hi m
  refine ⟨j, hj, ?_, ?_⟩
  · exact mem_scaledInterval_iff.mpr
      ⟨hsub.le, hsub.symm.le.trans (subdivPt_mono p (k + m) hj (Nat.le_succ j))⟩
  · rw [scaledTileSupport_eq_smul, tileOfEntry_def, Set.mem_smul_set]
    refine ⟨_, ?_, rfl⟩
    rw [EuclideanTile.support_translate]
    refine ⟨(protoDecoration ((omegaList (k + m) p)[j]'hj).1).startPt,
      (protoDecoration _).range_subset ⟨0, by simp⟩, ?_⟩
    dsimp only
    rw [protoDecoration_startPt_eq, pt2_add, heq]
    dsimp only
    ext a; fin_cases a <;> simp [GoldenCoord.toReal_add, add_comm]

/-- Exact closed-form evaluation of `fibonacciCurve p` at every level-`k` subdivision breakpoint
`subdivPt p k i` (`i < (omegaList k p).length`). -/
theorem fibonacciCurve_subdivPt (p : Proto24) (k i : ℕ) (hi : i < (omegaList k p).length) :
    fibonacciCurve p (subdivPt p k i) =
      scaledFactor k • pt2
        (((omegaList k p)[i].2.1 + (protoStartG (omegaList k p)[i].1).1).toReal)
        (((omegaList k p)[i].2.2 + (protoStartG (omegaList k p)[i].1).2).toReal) := by
  set y := scaledFactor k • pt2
    (((omegaList k p)[i].2.1 + (protoStartG (omegaList k p)[i].1).1).toReal)
    (((omegaList k p)[i].2.2 + (protoStartG (omegaList k p)[i].1).2).toReal)
  have ht : subdivPt p k i ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨subdivPt_nonneg p k i, subdivPt_le_one p k i⟩
  have hdist : ∀ m : ℕ,
      dist y (fibonacciCurve p (subdivPt p k i)) ≤
        2 * (Real.sqrt 2 * (Real.goldenRatio⁻¹) ^ (k + m)) := by
    intro m
    obtain ⟨j, hj, hmemI, hmemJ⟩ := refineStart_head_subdivPt_eq p k i hi m
    have hh := omegaList_head_start m (omegaList k p)[i].1
    dsimp only at hh
    have hh1 := congrArg (GoldenCoord.toReal ∘ Prod.fst) hh
    have hh2 := congrArg (GoldenCoord.toReal ∘ Prod.snd) hh
    simp only [Function.comp_apply, GoldenCoord.toReal_add, GoldenCoord.toReal_mulPhiPow]
      at hh1 hh2
    have hy_eq : y = scaledFactor (k + m) • pt2
        (((omegaList k p)[i].2.1.mulPhiPow m +
          ((omegaList m (omegaList k p)[i].1).head (omegaList_nonempty _ _)).2.1).toReal +
          (protoStartG ((omegaList m (omegaList k p)[i].1).head
            (omegaList_nonempty _ _)).1).1.toReal)
        (((omegaList k p)[i].2.2.mulPhiPow m +
          ((omegaList m (omegaList k p)[i].1).head (omegaList_nonempty _ _)).2.2).toReal +
          (protoStartG ((omegaList m (omegaList k p)[i].1).head
            (omegaList_nonempty _ _)).1).2.toReal) := by
      have hsc : scaledFactor (k + m) * Real.goldenRatio ^ m = scaledFactor k := by
        rw [scaledFactor_def, scaledFactor_def, show k + m + 1 = (k + 1) + m by omega, pow_add,
          mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne_zero m Real.goldenRatio_pos.ne'), mul_one]
      simp only [y, pt2_smul, GoldenCoord.toReal_add, GoldenCoord.toReal_mulPhiPow]
      congr 1
      · rw [add_assoc, hh1, ← add_mul, ← mul_assoc, mul_right_comm, hsc]
      · rw [add_assoc, hh2, ← add_mul, ← mul_assoc, mul_right_comm, hsc]
    rw [← hy_eq] at hmemJ
    exact dist_le_of_nested_aux p ht hj hmemI hmemJ
  have htend : Filter.Tendsto (fun m : ℕ ↦ 2 * (Real.sqrt 2 * (Real.goldenRatio⁻¹) ^ (k + m)))
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      tendsto_const_nhds.mul (tendsto_const_nhds.mul (tendsto_inv_pow_add_const k))
  have hzero : dist y (fibonacciCurve p (subdivPt p k i)) = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds htend
      (Filter.Eventually.of_forall hdist)) dist_nonneg
  exact (dist_eq_zero.mp hzero).symm

/-- Exact initial endpoint `fibonacciCurve p 0 = φ⁻¹ • protoStartG p`. -/
theorem fibonacciCurve_zero (p : Proto24) :
    fibonacciCurve p 0 =
      Real.goldenRatio⁻¹ • pt2 (protoStartG p).1.toReal (protoStartG p).2.toReal := by
  have h0 := fibonacciCurve_subdivPt p 0 0 (by simp [omegaList_zero])
  simpa [subdivPt_zero, omegaList_zero, scaledFactor_zero, gc_zero_add] using h0

/-- Exact terminal endpoint `fibonacciCurve p 1 = φ⁻¹ • protoEndG p`. -/
theorem fibonacciCurve_one (p : Proto24) :
    fibonacciCurve p 1 =
      Real.goldenRatio⁻¹ • pt2 (protoEndG p).1.toReal (protoEndG p).2.toReal := by
  set y := Real.goldenRatio⁻¹ • pt2 (protoEndG p).1.toReal (protoEndG p).2.toReal
  have ht : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hdist : ∀ m : ℕ,
      dist y (fibonacciCurve p 1) ≤ 2 * (Real.sqrt 2 * (Real.goldenRatio⁻¹) ^ m) := by
    intro m
    have hpos : 0 < (omegaList m p).length := List.length_pos_of_ne_nil (omegaList_nonempty m p)
    have hlast_idx : (omegaList m p).length - 1 < (omegaList m p).length :=
      Nat.sub_lt hpos zero_lt_one
    have h1I : (1 : ℝ) ∈ scaledInterval p m ((omegaList m p).length - 1) := by
      rw [mem_scaledInterval_iff, show ((omegaList m p).length - 1) + 1 = (omegaList m p).length by
        omega, subdivPt_length]
      exact ⟨subdivPt_le_one p m _, le_rfl⟩
    have hl := omegaList_last_end m p
    dsimp only at hl
    have heq_last : (omegaList m p).getLast (omegaList_nonempty m p) =
        (omegaList m p)[(omegaList m p).length - 1]'hlast_idx :=
      List.getLast_eq_getElem (omegaList_nonempty m p)
    rw [heq_last] at hl
    set e := (omegaList m p)[(omegaList m p).length - 1]'hlast_idx
    have hyJ : y ∈ scaledTileSupport p m ((omegaList m p).length - 1) hlast_idx := by
      rw [scaledTileSupport_eq_smul, tileOfEntry_def, Set.mem_smul_set]
      refine ⟨pt2 (e.2.1.toReal + (protoEndG e.1).1.toReal)
        (e.2.2.toReal + (protoEndG e.1).2.toReal), ?_, ?_⟩
      · rw [EuclideanTile.support_translate]
        refine ⟨(protoDecoration e.1).endPt, (protoDecoration e.1).range_subset ⟨1, by simp⟩, ?_⟩
        dsimp only
        rw [protoDecoration_endPt_eq, pt2_add]
        ext a; fin_cases a <;> simp [e, add_comm]
      · have hx : e.2.1.toReal + (protoEndG e.1).1.toReal =
            (protoEndG p).1.toReal * Real.goldenRatio ^ m := by
          simpa [GoldenCoord.toReal_add, GoldenCoord.toReal_mulPhiPow] using
            congrArg (GoldenCoord.toReal ∘ Prod.fst) hl
        have hy' : e.2.2.toReal + (protoEndG e.1).2.toReal =
            (protoEndG p).2.toReal * Real.goldenRatio ^ m := by
          simpa [GoldenCoord.toReal_add, GoldenCoord.toReal_mulPhiPow] using
            congrArg (GoldenCoord.toReal ∘ Prod.snd) hl
        have hsc : scaledFactor m * Real.goldenRatio ^ m = Real.goldenRatio⁻¹ := by
          rw [scaledFactor_def, pow_succ, mul_inv, mul_right_comm,
            inv_mul_cancel₀ (pow_ne_zero m Real.goldenRatio_pos.ne'), one_mul]
        rw [hx, hy', pt2_smul]
        simp only [y, pt2_smul]
        congr 1
        · rw [← mul_assoc, mul_right_comm, hsc, mul_comm]
        · rw [← mul_assoc, mul_right_comm, hsc, mul_comm]
    exact dist_le_of_nested_aux p ht hlast_idx h1I hyJ
  have htend : Filter.Tendsto (fun m : ℕ ↦ 2 * (Real.sqrt 2 * (Real.goldenRatio⁻¹) ^ m))
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      tendsto_const_nhds.mul (tendsto_const_nhds.mul tendsto_inv_pow_goldenRatio)
  have hzero : dist y (fibonacciCurve p 1) = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds htend
      (Filter.Eventually.of_forall hdist)) dist_nonneg
  exact (dist_eq_zero.mp hzero).symm

/-- Endpoint values of the primary Fibonacci curve `fibCurve`: `(0, 0)` and `(1, 0)`. -/
theorem fibCurve_endpoints :
    fibCurve 0 = pt2 0 0 ∧ fibCurve 1 = pt2 1 0 := by
  have hs0 : protoStartG .A1p = (0, 0) := by
    change (if (0 : ℕ) = 0 then (0 : GoldenCoord) else fibWidth2G (psiColor .A1p),
      if (0 : ℕ) = 0 then (0 : GoldenCoord) else fibHeight2G (psiColor .A1p)) = (0, 0)
    rfl
  have he1 : protoEndG .A1p = (GoldenCoord.phi, 0) := by
    change (if (1 : ℕ) = 0 then (0 : GoldenCoord) else fibWidth2G (psiColor .A1p),
      if (0 : ℕ) = 0 then (0 : GoldenCoord) else fibHeight2G (psiColor .A1p)) =
      (GoldenCoord.phi, 0)
    rw [ite_eq_right Nat.one_ne_zero, ite_eq_left rfl, psiColor_def, fibWidth2G_A]
  constructor
  · rw [fibCurve, fibonacciCurve_zero, hs0]
    simp only [GoldenCoord.toReal_zero, pt2_smul, mul_zero]
  · rw [fibCurve, fibonacciCurve_one, he1]
    simp only [GoldenCoord.toReal_phi, GoldenCoord.toReal_zero, pt2_smul, mul_zero,
      inv_mul_cancel₀ Real.goldenRatio_pos.ne']

/-! ### 3. Theorem `t_fibonacci_sfc` (`main.tex:2837`) -/

private lemma mem_scaledInterval_zero {p : Proto24} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    t ∈ scaledInterval p 0 0 := by
  rw [mem_scaledInterval_iff, subdivPt_zero,
    show (0 + 1 : ℕ) = (omegaList 0 p).length by simp [omegaList_zero], subdivPt_length]
  exact ht

/-- Theorem `t_fibonacci_sfc` (part 1): for any `A`-tile, `fibonacciCurve p` maps `[0, 1]` into
`[0, 1]²`. -/
theorem t_fibonacci_sfc_mapsTo {p : Proto24} (hp : psiColor p = .A) :
    Set.MapsTo (fibonacciCurve p) (Set.Icc 0 1) (boxSet (vec2 0 0) (vec2 1 1)) := by
  intro t ht
  exact scaledTileSupport_subset_unitSquare hp 0 0 (by simp [omegaList_zero])
    (fibonacciCurve_mem_scaledTileSupport ht
      (by simp [omegaList_zero]) (mem_scaledInterval_zero ht))

private lemma mem_refine_scaledTileSupport (p : Proto24) (k i : ℕ)
    (hi : i < (omegaList k p).length) {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ scaledTileSupport p k i hi) :
    ∃ r < (omegaChildren (omegaList k p)[i].1).length,
      ∃ hlt : refineStart p k i + r < (omegaList (k + 1) p).length,
        y ∈ scaledTileSupport p (k + 1) (refineStart p k i + r) hlt := by
  set e := (omegaList k p)[i]
  rw [scaledTileSupport_eq_smul, Set.mem_smul_set] at hy
  rcases hy with ⟨z, hz, rfl⟩
  have hz' : z ∈ (tileOfEntry e).support := hz
  rw [tileOfEntry_def] at hz'
  have hqω : protoTile e.1 ∈ omegaSub.protoset := (mem_omegaSub_protoset_iff _).mpr ⟨e.1, rfl⟩
  have hz_ext : Real.goldenRatio • z ∈ (omegaSub.extend (tileOfEntry e)).support := by
    rw [tileOfEntry_def, omegaSub.support_extend_of_translate hqω, omegaSub_factor]
    exact ⟨z, hz', rfl⟩
  rw [tileOfEntry_def, omegaSub.extend_translate hqω, TilePatch.mem_support_iff] at hz_ext
  rcases hz_ext with ⟨t, ht, hzt⟩
  rw [TilePatch.mem_translate_tiles_iff] at ht
  rcases ht with ⟨u, hu, rfl⟩
  rw [mem_omegaPatch_tiles_iff] at hu
  rcases hu with ⟨c, hc, rfl⟩
  obtain ⟨r, hr, hcr⟩ := List.mem_iff_getElem.mp hc
  obtain ⟨hlt, heq⟩ := omegaList_succ_getElem_refine p k i r hi hr
  refine ⟨r, hr, hlt, ?_⟩
  rw [scaledTileSupport_eq_smul, Set.mem_smul_set]
  refine ⟨Real.goldenRatio • z, ?_, ?_⟩
  · have htr : ((protoTile c.1).translate (pt2 c.2.1.toReal c.2.2.toReal)).translate
        (omegaSub.factor • pt2 e.2.1.toReal e.2.2.toReal) =
        tileOfEntry ((omegaList (k + 1) p)[refineStart p k i + r]'hlt) := by
      rw [heq, ← hcr]
      dsimp only [e]
      rw [EuclideanTile.translate_translate, tileOfEntry_def, omegaSub_factor]
      congr 1
      simp only [GoldenCoord.toReal_add, GoldenCoord.toReal_mulPhi, pt2_smul, pt2_add]
      ext a; fin_cases a <;> simp [add_comm, mul_comm]
    rwa [← htr]
  · rw [smul_smul]
    congr 1
    rw [scaledFactor_def, scaledFactor_def, show k + 1 + 1 = (k + 1) + 1 by omega,
      pow_succ Real.goldenRatio (k + 1), mul_inv, mul_assoc,
      inv_mul_cancel₀ Real.goldenRatio_pos.ne', mul_one]

private noncomputable def surjIdxAux {p : Proto24} (hp : psiColor p = .A)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ boxSet (vec2 0 0) (vec2 1 1)) :
    ∀ k : ℕ, { i : ℕ // ∃ hi : i < (omegaList k p).length, y ∈ scaledTileSupport p k i hi }
  | 0 => ⟨0, by simp [omegaList_zero], by
      obtain ⟨i, hi, hzi⟩ := mem_unitSquare_exists_scaledTile hp 0 hy
      have hi0 : i = 0 := by
        simp only [omegaList_zero, List.length_singleton, Nat.lt_one_iff] at hi
        exact hi
      subst hi0; exact hzi⟩
  | k + 1 =>
    let prev := surjIdxAux hp hy k
    let hex := mem_refine_scaledTileSupport p k prev.1 prev.2.1 prev.2.2
    ⟨refineStart p k prev.1 + Classical.choose hex,
      (Classical.choose_spec hex).2.1,
      (Classical.choose_spec hex).2.2⟩

/-- Theorem `t_fibonacci_sfc` (part 2): for any `A`-tile, `fibonacciCurve p` maps `[0, 1]`
onto `[0, 1]²`. -/
theorem t_fibonacci_sfc_surjective {p : Proto24} (hp : psiColor p = .A) :
    fibonacciCurve p '' Set.Icc 0 1 = boxSet (vec2 0 0) (vec2 1 1) := by
  refine Set.Subset.antisymm ((t_fibonacci_sfc_mapsTo hp).image_subset) ?_
  intro y hy
  have hsubI : ∀ k : ℕ,
      scaledInterval p (k + 1) (surjIdxAux hp hy (k + 1)).1 ⊆
        scaledInterval p k (surjIdxAux hp hy k).1 := by
    intro k
    let prev := surjIdxAux hp hy k
    let hex := mem_refine_scaledTileSupport p k prev.1 prev.2.1 prev.2.2
    exact scaledInterval_refine_subset p k prev.1 (Classical.choose hex) prev.2.1
      (Classical.choose_spec hex).1
  have hne : (⋂ k : ℕ, scaledInterval p k (surjIdxAux hp hy k).1).Nonempty :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun k ↦ scaledInterval p k (surjIdxAux hp hy k).1) hsubI
      (fun k ↦ scaledInterval_nonempty p k (surjIdxAux hp hy k).1 (surjIdxAux hp hy k).2.1)
      (by rw [scaledInterval_def]; exact isCompact_Icc)
      (fun k ↦ by rw [scaledInterval_def]; exact isClosed_Icc)
  obtain ⟨x, hx⟩ := hne
  rw [Set.mem_iInter] at hx
  have hx01 : x ∈ Set.Icc (0 : ℝ) 1 :=
    scaledInterval_subset_Icc p 0 (surjIdxAux hp hy 0).1 (surjIdxAux hp hy 0).2.1 (hx 0)
  refine ⟨x, hx01, ?_⟩
  exact fibonacciCurve_eq_of_nested hx01 (fun k ↦ ⟨(surjIdxAux hp hy k).2.1, hx k⟩)
    fun k ↦ (surjIdxAux hp hy k).2.2

/-- Sharp corrected continuity modulus (`main.tex:2955` repair): whenever
`2 * √2 * φ^(-N) < ε` and `x, y ∈ [0, 1]` satisfy `|x - y| < φ^(-2N - 2)`,
`dist (fibonacciCurve p x) (fibonacciCurve p y) < ε`. -/
theorem t_fibonacci_sfc_modulus {p : Proto24} (hp : psiColor p = .A) {N : ℕ} {ε : ℝ}
    (hε : 2 * (Real.sqrt 2 * (Real.goldenRatio⁻¹) ^ N) < ε)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hxy : |x - y| < (Real.goldenRatio⁻¹) ^ (2 * N + 2)) :
    dist (fibonacciCurve p x) (fibonacciCurve p y) < ε := by
  obtain ⟨i, hi, hxi⟩ := exists_subdiv_index p N hx
  obtain ⟨j, hj, hyj⟩ := exists_subdiv_index p N hy
  have hxi' := mem_scaledInterval_iff.mp hxi
  have hyj' := mem_scaledInterval_iff.mp hyj
  have hadj : i = j ∨ i + 1 = j ∨ j + 1 = i := by
    by_contra hnot
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hi1 : i + 1 < j := by omega
      have hge : (Real.goldenRatio⁻¹) ^ (2 * N + 2) ≤ y - x := by
        have hgap : subdivPt p N (i + 2) - subdivPt p N (i + 1) =
            tileArea p N (i + 1) (by omega) := by
          rw [subdivPt_succ p N (i + 1) (by omega), add_sub_cancel_left]
        have hle1 : subdivPt p N (i + 2) ≤ subdivPt p N j := subdivPt_mono p N hj.le (by omega)
        linarith [hxi'.2, hyj'.1, tileArea_ge_of_A hp N (i + 1) (by omega)]
      have habs : y - x ≤ |x - y| := by rw [abs_sub_comm]; exact le_abs_self _
      linarith
    · exact hnot (Or.inl rfl)
    · have hj1 : j + 1 < i := by omega
      have hge : (Real.goldenRatio⁻¹) ^ (2 * N + 2) ≤ x - y := by
        have hgap : subdivPt p N (j + 2) - subdivPt p N (j + 1) =
            tileArea p N (j + 1) (by omega) := by
          rw [subdivPt_succ p N (j + 1) (by omega), add_sub_cancel_left]
        have hle1 : subdivPt p N (j + 2) ≤ subdivPt p N i := subdivPt_mono p N hi.le (by omega)
        linarith [hyj'.2, hxi'.1, tileArea_ge_of_A hp N (j + 1) (by omega)]
      exact absurd (hge.trans (le_abs_self _)) (not_le.mpr hxy)
  have hfx := fibonacciCurve_mem_scaledTileSupport hx hi hxi
  have hfy := fibonacciCurve_mem_scaledTileSupport hy hj hyj
  have hdiam : ∀ (r : ℕ) (hr : r < (omegaList N p).length) {a b : EuclideanSpace ℝ (Fin 2)},
      a ∈ scaledTileSupport p N r hr → b ∈ scaledTileSupport p N r hr →
      dist a b ≤ Real.sqrt 2 * (Real.goldenRatio⁻¹) ^ N := fun r hr a b ha hb ↦
    (Metric.dist_le_diam_of_mem (scaledTileSupport_isCompact p N r hr).isBounded ha hb).trans
      (scaledTileSupport_diam_le p N r hr)
  have hnn : 0 ≤ Real.sqrt 2 * (Real.goldenRatio⁻¹) ^ N :=
    mul_nonneg (Real.sqrt_nonneg 2) (pow_nonneg inv_goldenRatio_pos.le N)
  rcases hadj with rfl | h1 | h2
  · exact lt_of_le_of_lt (hdiam i hi hfx hfy) (by linarith)
  · obtain ⟨w, hwi, hwj⟩ := scaledTileSupport_adj_inter_nonempty p N i (by omega)
    have hwj' : w ∈ scaledTileSupport p N j hj := by subst h1; exact hwj
    exact lt_of_le_of_lt
      ((dist_triangle _ w _).trans (add_le_add (hdiam i hi hfx hwi) (hdiam j hj hwj' hfy)))
      (by linarith)
  · obtain ⟨w, hwj, hwi⟩ := scaledTileSupport_adj_inter_nonempty p N j (by omega)
    have hwi' : w ∈ scaledTileSupport p N i hi := by subst h2; exact hwi
    exact lt_of_le_of_lt
      ((dist_triangle _ w _).trans (add_le_add (hdiam i hi hfx hwi') (hdiam j hj hwj hfy)))
      (by linarith)

/-- Theorem `t_fibonacci_sfc` (part 3): `fibonacciCurve p` is continuous on `[0, 1]` for every
`A`-tile `p`. -/
theorem t_fibonacci_sfc_continuousOn {p : Proto24} (hp : psiColor p = .A) :
    ContinuousOn (fibonacciCurve p) (Set.Icc 0 1) := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  have htend : Filter.Tendsto (fun N : ℕ ↦ 2 * (Real.sqrt 2 * (Real.goldenRatio⁻¹) ^ N))
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul
      (tendsto_const_nhds.mul tendsto_inv_pow_goldenRatio)
  obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds hε)).exists
  refine ⟨(Real.goldenRatio⁻¹) ^ (2 * N + 2), pow_pos inv_goldenRatio_pos _, fun y hy hdy ↦ ?_⟩
  rw [Real.dist_eq, abs_sub_comm] at hdy
  rw [dist_comm]
  exact t_fibonacci_sfc_modulus hp hN hx hy hdy

/-- Sharp `1/2`-Hölder continuity bound on `[0, 1]`:
`dist (fibonacciCurve p x) (fibonacciCurve p y) ≤ 2 * √2 * φ^2 * √|x - y|`. -/
theorem t_fibonacci_sfc_holder {p : Proto24} (hp : psiColor p = .A)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    dist (fibonacciCurve p x) (fibonacciCurve p y) ≤
      2 * Real.sqrt 2 * Real.goldenRatio ^ 2 * Real.sqrt |x - y| := by
  by_cases hxy0 : x = y
  · subst hxy0; simp
  have hpos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy0)
  have hsqrt2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hphi := Real.goldenRatio_pos
  have hphi1 := Real.one_lt_goldenRatio
  by_cases hbig : (Real.goldenRatio⁻¹) ^ 2 ≤ |x - y|
  · have hmem0 : fibonacciCurve p x ∈ scaledTileSupport p 0 0 (by simp [omegaList_zero]) :=
      fibonacciCurve_mem_scaledTileSupport hx
        (by simp [omegaList_zero]) (mem_scaledInterval_zero hx)
    have hmem1 : fibonacciCurve p y ∈ scaledTileSupport p 0 0 (by simp [omegaList_zero]) :=
      fibonacciCurve_mem_scaledTileSupport hy
        (by simp [omegaList_zero]) (mem_scaledInterval_zero hy)
    have hdiam := (Metric.dist_le_diam_of_mem
      (scaledTileSupport_isCompact p 0 0
        (by simp [omegaList_zero])).isBounded hmem0 hmem1).trans
      (scaledTileSupport_diam_le p 0 0 (by simp [omegaList_zero]))
    simp only [pow_zero, mul_one] at hdiam
    have hsq : Real.goldenRatio⁻¹ ≤ Real.sqrt |x - y| := by
      rw [← Real.sqrt_sq inv_goldenRatio_pos.le]; exact Real.sqrt_le_sqrt hbig
    have h1 : 1 ≤ 2 * Real.goldenRatio ^ 2 * Real.goldenRatio⁻¹ := by
      have hid : 2 * Real.goldenRatio ^ 2 * Real.goldenRatio⁻¹ = 2 * Real.goldenRatio := by
        rw [sq, mul_assoc, mul_assoc, mul_inv_cancel₀ hphi.ne', mul_one]
      linarith
    have h2 : 1 ≤ 2 * Real.goldenRatio ^ 2 * Real.sqrt |x - y| :=
      h1.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
    calc dist (fibonacciCurve p x) (fibonacciCurve p y)
        ≤ Real.sqrt 2 * 1 := by simpa using hdiam
      _ ≤ Real.sqrt 2 * (2 * Real.goldenRatio ^ 2 * Real.sqrt |x - y|) :=
          mul_le_mul_of_nonneg_left h2 hsqrt2
      _ = 2 * Real.sqrt 2 * Real.goldenRatio ^ 2 * Real.sqrt |x - y| := by ring
  · have htend : Filter.Tendsto (fun n : ℕ ↦ (Real.goldenRatio⁻¹) ^ (2 * n + 2))
        Filter.atTop (nhds 0) := by
      simpa [pow_add, pow_mul] using
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg inv_goldenRatio_pos.le 2)
          (pow_lt_one₀ inv_goldenRatio_pos.le inv_goldenRatio_lt_one (by omega))).mul
          tendsto_const_nhds)
    have hex : ∃ n : ℕ, (Real.goldenRatio⁻¹) ^ (2 * n + 2) ≤ |x - y| := by
      obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hpos)).exists
      exact ⟨n, hn.le⟩
    classical
    let m := Nat.find hex
    have hm_le : (Real.goldenRatio⁻¹) ^ (2 * m + 2) ≤ |x - y| := Nat.find_spec hex
    have hm_pos : 0 < m := by
      by_contra hm0
      have heq0 : m = 0 := by omega
      rw [heq0] at hm_le
      exact hbig (by simpa using hm_le)
    let N := m - 1
    have hm_succ : m = N + 1 := (Nat.succ_pred_eq_of_pos hm_pos).symm
    have hltN : |x - y| < (Real.goldenRatio⁻¹) ^ (2 * N + 2) :=
      not_le.mp (Nat.find_min hex (show N < m by omega))
    have hle_dist : dist (fibonacciCurve p x) (fibonacciCurve p y) ≤
        2 * (Real.sqrt 2 * (Real.goldenRatio⁻¹) ^ N) := by
      by_contra hgt
      push Not at hgt
      have hδ_def : (dist (fibonacciCurve p x) (fibonacciCurve p y) -
          2 * (Real.sqrt 2 * (Real.goldenRatio⁻¹) ^ N)) / 2 > 0 := by linarith
      have hlt_eps := t_fibonacci_sfc_modulus hp
        (ε := 2 * (Real.sqrt 2 * (Real.goldenRatio⁻¹) ^ N) +
          (dist (fibonacciCurve p x) (fibonacciCurve p y) -
            2 * (Real.sqrt 2 * (Real.goldenRatio⁻¹) ^ N)) / 2)
        (by linarith) hx hy hltN
      linarith
    have hpow_le : (Real.goldenRatio⁻¹) ^ (2 * (N + 2)) ≤ |x - y| := by
      rw [show 2 * (N + 2) = 2 * m + 2 by omega]
      exact hm_le
    have hsqrt_le : (Real.goldenRatio⁻¹) ^ (N + 2) ≤ Real.sqrt |x - y| := by
      rw [← Real.sqrt_sq (pow_nonneg inv_goldenRatio_pos.le (N + 2)), ← pow_mul, mul_comm (N + 2)]
      exact Real.sqrt_le_sqrt hpow_le
    have hinv_le : (Real.goldenRatio⁻¹) ^ N ≤ Real.goldenRatio ^ 2 * Real.sqrt |x - y| := by
      have hmul := mul_le_mul_of_nonneg_left hsqrt_le (pow_nonneg hphi.le 2)
      refine le_trans (le_of_eq ?_) hmul
      rw [pow_add, mul_left_comm, ← mul_pow, mul_inv_cancel₀ hphi.ne', one_pow, mul_one]
    calc dist (fibonacciCurve p x) (fibonacciCurve p y)
        ≤ 2 * Real.sqrt 2 * (Real.goldenRatio⁻¹) ^ N := by linarith
      _ ≤ 2 * Real.sqrt 2 * (Real.goldenRatio ^ 2 * Real.sqrt |x - y|) :=
          mul_le_mul_of_nonneg_left hinv_le (mul_nonneg zero_le_two hsqrt2)
      _ = 2 * Real.sqrt 2 * Real.goldenRatio ^ 2 * Real.sqrt |x - y| := by ring

/-- Theorem `t_fibonacci_sfc` (`main.tex:2837`): `fibCurve` is a continuous surjection from
`[0, 1]` onto `[0, 1] × [0, 1]` with endpoints `(0, 0)` and `(1, 0)`. -/
theorem t_fibonacci_sfc :
    ContinuousOn fibCurve (Set.Icc 0 1) ∧
      Set.MapsTo fibCurve (Set.Icc 0 1) (boxSet (vec2 0 0) (vec2 1 1)) ∧
      fibCurve '' Set.Icc 0 1 = boxSet (vec2 0 0) (vec2 1 1) ∧
      fibCurve 0 = pt2 0 0 ∧ fibCurve 1 = pt2 1 0 :=
  ⟨t_fibonacci_sfc_continuousOn rfl, t_fibonacci_sfc_mapsTo rfl,
    t_fibonacci_sfc_surjective rfl, fibCurve_endpoints.1, fibCurve_endpoints.2⟩

/-! ### 4. Connectedness via shared grid edges (`main.tex:2958`) -/

private lemma fibGridOffsets1_succ_sub_ge (k : ℕ) (c : FibLabel1) (u : ℕ)
    (hu : u < (fibWord1 k c).length) :
    1 ≤ ((fibGridOffsets1 k c)[u + 1]'(by
        rw [fibGridOffsets1_def, fibGridOffsetsG_length]; omega)).toReal -
      ((fibGridOffsets1 k c)[u]'(by
        rw [fibGridOffsets1_def, fibGridOffsetsG_length]; omega)).toReal := by
  have hs : (fibGridOffsets1 k c)[u + 1]'(by
      rw [fibGridOffsets1_def, fibGridOffsetsG_length]; omega) =
      (fibGridOffsets1 k c)[u]'(by
        rw [fibGridOffsets1_def, fibGridOffsetsG_length]; omega) +
        fibWidth1G (fibWord1 k c)[u] := by
    simpa only [fibGridOffsets1_def] using fibGridOffsetsG_succ (fibWord1 k c) u hu
  rw [hs, GoldenCoord.toReal_add, add_sub_cancel_left]
  cases (fibWord1 k c)[u] <;> simp [Real.one_lt_goldenRatio.le]

private lemma boxSet_inter_horz_edge {x₀ x₁ y₀ y₁ y₂ : ℝ} (hy0 : y₀ ≤ y₁) (hy1 : y₁ ≤ y₂) :
    boxSet (vec2 x₀ y₀) (vec2 x₁ y₁) ∩ boxSet (vec2 x₀ y₁) (vec2 x₁ y₂) =
      boxSet (vec2 x₀ y₁) (vec2 x₁ y₁) := by
  ext z
  simp only [Set.mem_inter_iff, mem_boxSet_vec2_iff]
  exact ⟨fun ⟨⟨hx1, hx2, _, hz2⟩, ⟨_, _, hz3, _⟩⟩ ↦ ⟨hx1, hx2, hz3, hz2⟩,
    fun ⟨hx1, hx2, hz3, hz2⟩ ↦ ⟨⟨hx1, hx2, hy0.trans hz3, hz2⟩, ⟨hx1, hx2, hz3, hz2.trans hy1⟩⟩⟩

private lemma boxSet_inter_vert_edge {x₀ x₁ x₂ y₀ y₁ : ℝ} (hx0 : x₀ ≤ x₁) (hx1 : x₁ ≤ x₂) :
    boxSet (vec2 x₀ y₀) (vec2 x₁ y₁) ∩ boxSet (vec2 x₁ y₀) (vec2 x₂ y₁) =
      boxSet (vec2 x₁ y₀) (vec2 x₁ y₁) := by
  ext z
  simp only [Set.mem_inter_iff, mem_boxSet_vec2_iff]
  exact ⟨fun ⟨⟨_, hz2, hy1, hy2⟩, ⟨hz3, _, _, _⟩⟩ ↦ ⟨hz3, hz2, hy1, hy2⟩,
    fun ⟨hz3, hz2, hy1, hy2⟩ ↦ ⟨⟨hx0.trans hz3, hz2, hy1, hy2⟩, ⟨hz3, hz2.trans hx1, hy1, hy2⟩⟩⟩

private lemma scale_boxSet_eq {k : ℕ} (a₀ a₁ b₀ b₁ : ℝ) :
    scaledFactor k • boxSet (vec2 a₀ a₁) (vec2 b₀ b₁) =
      boxSet (vec2 (scaledFactor k * a₀) (scaledFactor k * a₁))
        (vec2 (scaledFactor k * b₀) (scaledFactor k * b₁)) := by
  have hs := scaledFactor_pos k
  ext z
  simp only [Set.mem_smul_set, mem_boxSet_vec2_iff]
  constructor
  · rintro ⟨w, hw, rfl⟩
    simp only [PiLp.smul_apply, smul_eq_mul]
    exact ⟨mul_le_mul_of_nonneg_left hw.1 hs.le, mul_le_mul_of_nonneg_left hw.2.1 hs.le,
      mul_le_mul_of_nonneg_left hw.2.2.1 hs.le, mul_le_mul_of_nonneg_left hw.2.2.2 hs.le⟩
  · intro hz
    refine ⟨(scaledFactor k)⁻¹ • z, ?_, smul_inv_smul₀ hs.ne' z⟩
    simp only [PiLp.smul_apply, smul_eq_mul]
    exact ⟨(le_inv_mul_iff₀ hs).mpr (by simpa [mul_comm] using hz.1),
      (inv_mul_le_iff₀ hs).mpr hz.2.1,
      (le_inv_mul_iff₀ hs).mpr (by simpa [mul_comm] using hz.2.2.1),
      (inv_mul_le_iff₀ hs).mpr hz.2.2.2⟩

/-- Connectedness (`main.tex:2958`): every pair of consecutive scaled tiles `J^k_i` and
`J^k_{i+1}` intersects in a nondegenerate horizontal or vertical grid edge of length at least
`φ^(-(k + 1))`. -/
theorem scaledTiles_share_edge (p : Proto24) (k i : ℕ) (hi : i + 1 < (omegaList k p).length) :
    (∃ (x₀ x₁ y₀ : ℝ), scaledFactor k ≤ x₁ - x₀ ∧
        scaledTileSupport p k i (by omega) ∩ scaledTileSupport p k (i + 1) hi =
          boxSet (vec2 x₀ y₀) (vec2 x₁ y₀)) ∨
      (∃ (x₀ y₀ y₁ : ℝ), scaledFactor k ≤ y₁ - y₀ ∧
        scaledTileSupport p k i (by omega) ∩ scaledTileSupport p k (i + 1) hi =
          boxSet (vec2 x₀ y₀) (vec2 x₀ y₁)) := by
  have hs := scaledFactor_pos k
  have hi0 : i < (omegaList k p).length := by omega
  have hgi := tileOfEntry_support_grid k p hi0
  have hgj := tileOfEntry_support_grid k p hi
  dsimp only at hgi hgj
  set c1 := (fibLabel2EquivProd (psiColor p)).1
  set c2 := (fibLabel2EquivProd (psiColor p)).2
  set ui := ((omegaGridList k p)[i]'((omegaGridList_length k p).symm ▸ hi0)).1
  set vi := ((omegaGridList k p)[i]'((omegaGridList_length k p).symm ▸ hi0)).2
  set uj := ((omegaGridList k p)[i + 1]'((omegaGridList_length k p).symm ▸ hi)).1
  set vj := ((omegaGridList k p)[i + 1]'((omegaGridList_length k p).symm ▸ hi)).2
  have hui_lt : ui < (fibWord1 k c1).length := by
    rw [← gridCols_def]; exact omegaGridList_fst_lt k p hi0
  have hvi_lt : vi < (fibWord1 k c2).length := by
    rw [← gridRows_def]; exact omegaGridList_snd_lt k p hi0
  have huj_lt : uj < (fibWord1 k c1).length := by
    rw [← gridCols_def]; exact omegaGridList_fst_lt k p hi
  have hvj_lt : vj < (fibWord1 k c2).length := by
    rw [← gridRows_def]; exact omegaGridList_snd_lt k p hi
  have hbox_i : scaledTileSupport p k i hi0 =
      boxSet (vec2 (scaledFactor k * ((fibGridOffsets1 k c1)[ui]'(by
          rw [fibGridOffsets1_def, fibGridOffsetsG_length]; omega)).toReal)
        (scaledFactor k * ((fibGridOffsets1 k c2)[vi]'(by
          rw [fibGridOffsets1_def, fibGridOffsetsG_length]; omega)).toReal))
        (vec2 (scaledFactor k * ((fibGridOffsets1 k c1)[ui + 1]'(by
          rw [fibGridOffsets1_def, fibGridOffsetsG_length]; omega)).toReal)
        (scaledFactor k * ((fibGridOffsets1 k c2)[vi + 1]'(by
          rw [fibGridOffsets1_def, fibGridOffsetsG_length]; omega)).toReal)) := by
    rw [scaledTileSupport_eq_smul, hgi, scale_boxSet_eq]
  have hbox_j : scaledTileSupport p k (i + 1) hi =
      boxSet (vec2 (scaledFactor k * ((fibGridOffsets1 k c1)[uj]'(by
          rw [fibGridOffsets1_def, fibGridOffsetsG_length]; omega)).toReal)
        (scaledFactor k * ((fibGridOffsets1 k c2)[vj]'(by
          rw [fibGridOffsets1_def, fibGridOffsetsG_length]; omega)).toReal))
        (vec2 (scaledFactor k * ((fibGridOffsets1 k c1)[uj + 1]'(by
          rw [fibGridOffsets1_def, fibGridOffsetsG_length]; omega)).toReal)
        (scaledFactor k * ((fibGridOffsets1 k c2)[vj + 1]'(by
          rw [fibGridOffsets1_def, fibGridOffsetsG_length]; omega)).toReal)) := by
    rw [scaledTileSupport_eq_smul, hgj, scale_boxSet_eq]
  have hmono_x : ∀ (a : ℕ) (ha : a + 1 < (fibWord1 k c1).length + 1),
      ((fibGridOffsets1 k c1)[a]'(by
        rw [fibGridOffsets1_def, fibGridOffsetsG_length]; omega)).toReal ≤
        ((fibGridOffsets1 k c1)[a + 1]'(by
          rw [fibGridOffsets1_def, fibGridOffsetsG_length]; exact ha)).toReal := by
    intro a ha
    have hlt := fibGridOffsetsG_strictMono (fibWord1 k c1)
      (by rw [fibGridOffsetsG_length]; exact ha) (Nat.lt_succ_self a)
    exact le_of_lt (by simpa only [fibGridOffsets1_def] using hlt)
  have hmono_y : ∀ (a : ℕ) (ha : a + 1 < (fibWord1 k c2).length + 1),
      ((fibGridOffsets1 k c2)[a]'(by
        rw [fibGridOffsets1_def, fibGridOffsetsG_length]; omega)).toReal ≤
        ((fibGridOffsets1 k c2)[a + 1]'(by
          rw [fibGridOffsets1_def, fibGridOffsetsG_length]; exact ha)).toReal := by
    intro a ha
    have hlt := fibGridOffsetsG_strictMono (fibWord1 k c2)
      (by rw [fibGridOffsetsG_length]; exact ha) (Nat.lt_succ_self a)
    exact le_of_lt (by simpa only [fibGridOffsets1_def] using hlt)
  have hget_eq : ∀ {c : FibLabel1} {a b : ℕ} (hab : a = b)
      (ha : a < (fibGridOffsets1 k c).length) (hb : b < (fibGridOffsets1 k c).length),
      ((fibGridOffsets1 k c)[a]'ha).toReal = ((fibGridOffsets1 k c)[b]'hb).toReal := by
    intro c a b hab _ _; subst hab; rfl
  rcases (gridAdj_iff _ _).mp (manhattan_adj k p i hi) with ⟨hux, hy⟩ | ⟨hvy, hx⟩
  · left
    have hux' : ui = uj := hux
    have hlen_x : scaledFactor k ≤
        scaledFactor k * ((fibGridOffsets1 k c1)[ui + 1]'(by
          rw [fibGridOffsets1_def, fibGridOffsetsG_length]; omega)).toReal -
        scaledFactor k * ((fibGridOffsets1 k c1)[ui]'(by
          rw [fibGridOffsets1_def, fibGridOffsetsG_length]; omega)).toReal := by
      rw [← mul_sub]
      simpa using mul_le_mul_of_nonneg_left (fibGridOffsets1_succ_sub_ge k c1 ui hui_lt) hs.le
    rcases hy with hy1 | hy2
    · have hvi1_lt : vi + 1 < (fibGridOffsets1 k c2).length := by
        rw [fibGridOffsets1_def, fibGridOffsetsG_length]; omega
      have hvj1_lt : vj + 1 < (fibGridOffsets1 k c2).length := by
        rw [fibGridOffsets1_def, fibGridOffsetsG_length]; omega
      have hvi_lt' : vi < (fibGridOffsets1 k c2).length := by
        rw [fibGridOffsets1_def, fibGridOffsetsG_length]; omega
      have hvj_lt' : vj < (fibGridOffsets1 k c2).length := by
        rw [fibGridOffsets1_def, fibGridOffsetsG_length]; omega
      have hui_lt' : ui < (fibGridOffsets1 k c1).length := by
        rw [fibGridOffsets1_def, fibGridOffsetsG_length]; omega
      have huj_lt' : uj < (fibGridOffsets1 k c1).length := by
        rw [fibGridOffsets1_def, fibGridOffsetsG_length]; omega
      have hui1_lt' : ui + 1 < (fibGridOffsets1 k c1).length := by
        rw [fibGridOffsets1_def, fibGridOffsetsG_length]; omega
      have huj1_lt' : uj + 1 < (fibGridOffsets1 k c1).length := by
        rw [fibGridOffsets1_def, fibGridOffsetsG_length]; omega
      have hvi11_lt : vi + 1 + 1 < (fibWord1 k c2).length + 1 := by omega
      refine ⟨_, _, scaledFactor k * ((fibGridOffsets1 k c2)[vi + 1]'hvi1_lt).toReal, hlen_x, ?_⟩
      rw [hbox_i, hbox_j]
      rw [hget_eq hux'.symm huj_lt' hui_lt',
        hget_eq (congrArg (· + 1) hux'.symm) huj1_lt' hui1_lt',
        hget_eq hy1.symm hvj_lt' hvi1_lt,
        hget_eq (congrArg (· + 1) hy1.symm) hvj1_lt (by
          rw [fibGridOffsets1_def, fibGridOffsetsG_length]; exact hvi11_lt)]
      exact boxSet_inter_horz_edge
        (mul_le_mul_of_nonneg_left (hmono_y vi (by omega)) hs.le)
        (mul_le_mul_of_nonneg_left (hmono_y (vi + 1) hvi11_lt) hs.le)
    · have hvi1_lt : vi + 1 < (fibGridOffsets1 k c2).length := by
        rw [fibGridOffsets1_def, fibGridOffsetsG_length]; omega
      have hvj1_lt : vj + 1 < (fibGridOffsets1 k c2).length := by
        rw [fibGridOffsets1_def, fibGridOffsetsG_length]; omega
      have hvi_lt' : vi < (fibGridOffsets1 k c2).length := by
        rw [fibGridOffsets1_def, fibGridOffsetsG_length]; omega
      have hvj_lt' : vj < (fibGridOffsets1 k c2).length := by
        rw [fibGridOffsets1_def, fibGridOffsetsG_length]; omega
      have hui_lt' : ui < (fibGridOffsets1 k c1).length := by
        rw [fibGridOffsets1_def, fibGridOffsetsG_length]; omega
      have huj_lt' : uj < (fibGridOffsets1 k c1).length := by
        rw [fibGridOffsets1_def, fibGridOffsetsG_length]; omega
      have hui1_lt' : ui + 1 < (fibGridOffsets1 k c1).length := by
        rw [fibGridOffsets1_def, fibGridOffsetsG_length]; omega
      have huj1_lt' : uj + 1 < (fibGridOffsets1 k c1).length := by
        rw [fibGridOffsets1_def, fibGridOffsetsG_length]; omega
      have hvj11_lt : vj + 1 + 1 < (fibWord1 k c2).length + 1 := by omega
      refine ⟨_, _, scaledFactor k * ((fibGridOffsets1 k c2)[vj + 1]'hvj1_lt).toReal, hlen_x, ?_⟩
      rw [hbox_i, hbox_j, Set.inter_comm]
      rw [hget_eq hux'.symm huj_lt' hui_lt',
        hget_eq (congrArg (· + 1) hux'.symm) huj1_lt' hui1_lt',
        hget_eq hy2.symm hvi_lt' hvj1_lt,
        hget_eq (congrArg (· + 1) hy2.symm) hvi1_lt (by
          rw [fibGridOffsets1_def, fibGridOffsetsG_length]; exact hvj11_lt)]
      exact boxSet_inter_horz_edge
        (mul_le_mul_of_nonneg_left (hmono_y vj (by omega)) hs.le)
        (mul_le_mul_of_nonneg_left (hmono_y (vj + 1) hvj11_lt) hs.le)
  · right
    have hvy' : vi = vj := hvy
    have hlen_y : scaledFactor k ≤
        scaledFactor k * ((fibGridOffsets1 k c2)[vi + 1]'(by
          rw [fibGridOffsets1_def, fibGridOffsetsG_length]; omega)).toReal -
        scaledFactor k * ((fibGridOffsets1 k c2)[vi]'(by
          rw [fibGridOffsets1_def, fibGridOffsetsG_length]; omega)).toReal := by
      rw [← mul_sub]
      simpa using mul_le_mul_of_nonneg_left (fibGridOffsets1_succ_sub_ge k c2 vi hvi_lt) hs.le
    rcases hx with hx1 | hx2
    · have hui1_lt : ui + 1 < (fibGridOffsets1 k c1).length := by
        rw [fibGridOffsets1_def, fibGridOffsetsG_length]; omega
      have huj1_lt : uj + 1 < (fibGridOffsets1 k c1).length := by
        rw [fibGridOffsets1_def, fibGridOffsetsG_length]; omega
      have hui_lt' : ui < (fibGridOffsets1 k c1).length := by
        rw [fibGridOffsets1_def, fibGridOffsetsG_length]; omega
      have huj_lt' : uj < (fibGridOffsets1 k c1).length := by
        rw [fibGridOffsets1_def, fibGridOffsetsG_length]; omega
      have hvi_lt' : vi < (fibGridOffsets1 k c2).length := by
        rw [fibGridOffsets1_def, fibGridOffsetsG_length]; omega
      have hvj_lt' : vj < (fibGridOffsets1 k c2).length := by
        rw [fibGridOffsets1_def, fibGridOffsetsG_length]; omega
      have hvi1_lt' : vi + 1 < (fibGridOffsets1 k c2).length := by
        rw [fibGridOffsets1_def, fibGridOffsetsG_length]; omega
      have hvj1_lt' : vj + 1 < (fibGridOffsets1 k c2).length := by
        rw [fibGridOffsets1_def, fibGridOffsetsG_length]; omega
      have hui11_lt : ui + 1 + 1 < (fibWord1 k c1).length + 1 := by omega
      refine ⟨scaledFactor k * ((fibGridOffsets1 k c1)[ui + 1]'hui1_lt).toReal, _, _, hlen_y, ?_⟩
      rw [hbox_i, hbox_j]
      rw [hget_eq hvy'.symm hvj_lt' hvi_lt',
        hget_eq (congrArg (· + 1) hvy'.symm) hvj1_lt' hvi1_lt',
        hget_eq hx1.symm huj_lt' hui1_lt,
        hget_eq (congrArg (· + 1) hx1.symm) huj1_lt (by
          rw [fibGridOffsets1_def, fibGridOffsetsG_length]; exact hui11_lt)]
      exact boxSet_inter_vert_edge
        (mul_le_mul_of_nonneg_left (hmono_x ui (by omega)) hs.le)
        (mul_le_mul_of_nonneg_left (hmono_x (ui + 1) hui11_lt) hs.le)
    · have hui1_lt : ui + 1 < (fibGridOffsets1 k c1).length := by
        rw [fibGridOffsets1_def, fibGridOffsetsG_length]; omega
      have huj1_lt : uj + 1 < (fibGridOffsets1 k c1).length := by
        rw [fibGridOffsets1_def, fibGridOffsetsG_length]; omega
      have hui_lt' : ui < (fibGridOffsets1 k c1).length := by
        rw [fibGridOffsets1_def, fibGridOffsetsG_length]; omega
      have huj_lt' : uj < (fibGridOffsets1 k c1).length := by
        rw [fibGridOffsets1_def, fibGridOffsetsG_length]; omega
      have hvi_lt' : vi < (fibGridOffsets1 k c2).length := by
        rw [fibGridOffsets1_def, fibGridOffsetsG_length]; omega
      have hvj_lt' : vj < (fibGridOffsets1 k c2).length := by
        rw [fibGridOffsets1_def, fibGridOffsetsG_length]; omega
      have hvi1_lt' : vi + 1 < (fibGridOffsets1 k c2).length := by
        rw [fibGridOffsets1_def, fibGridOffsetsG_length]; omega
      have hvj1_lt' : vj + 1 < (fibGridOffsets1 k c2).length := by
        rw [fibGridOffsets1_def, fibGridOffsetsG_length]; omega
      have huj11_lt : uj + 1 + 1 < (fibWord1 k c1).length + 1 := by omega
      refine ⟨scaledFactor k * ((fibGridOffsets1 k c1)[uj + 1]'huj1_lt).toReal, _, _, hlen_y, ?_⟩
      rw [hbox_i, hbox_j, Set.inter_comm]
      rw [hget_eq hvy'.symm hvj_lt' hvi_lt',
        hget_eq (congrArg (· + 1) hvy'.symm) hvj1_lt' hvi1_lt',
        hget_eq hx2.symm hui_lt' huj1_lt,
        hget_eq (congrArg (· + 1) hx2.symm) hui1_lt (by
          rw [fibGridOffsets1_def, fibGridOffsetsG_length]; exact huj11_lt)]
      exact boxSet_inter_vert_edge
        (mul_le_mul_of_nonneg_left (hmono_x uj (by omega)) hs.le)
        (mul_le_mul_of_nonneg_left (hmono_x (uj + 1) huj11_lt) hs.le)

/-- Every pair of adjacent level-`k` intervals `I^k_i, I^k_{i+1}` maps under `fibCurve` onto
rectangles `J^k_i, J^k_{i+1}` sharing a nondegenerate grid edge (`main.tex:2958`). -/
theorem fibonacciCurve_connected (k i : ℕ) (hi : i + 1 < Nat.fib (k + 2) ^ 2) :
    let hi0 : i < (omegaList k .A1p).length := by
      rw [omegaList_length_A rfl]; exact Nat.lt_of_succ_lt hi
    let hi1 : i + 1 < (omegaList k .A1p).length := by
      rw [omegaList_length_A rfl]; exact hi
    fibCurve '' scaledInterval .A1p k i ⊆ scaledTileSupport .A1p k i hi0 ∧
      fibCurve '' scaledInterval .A1p k (i + 1) ⊆ scaledTileSupport .A1p k (i + 1) hi1 ∧
      ((∃ (x₀ x₁ y₀ : ℝ), scaledFactor k ≤ x₁ - x₀ ∧
          scaledTileSupport .A1p k i hi0 ∩ scaledTileSupport .A1p k (i + 1) hi1 =
            boxSet (vec2 x₀ y₀) (vec2 x₁ y₀)) ∨
        (∃ (x₀ y₀ y₁ : ℝ), scaledFactor k ≤ y₁ - y₀ ∧
          scaledTileSupport .A1p k i hi0 ∩ scaledTileSupport .A1p k (i + 1) hi1 =
            boxSet (vec2 x₀ y₀) (vec2 x₀ y₁))) := by
  intro hi0 hi1
  refine ⟨?_, ?_, scaledTiles_share_edge .A1p k i hi1⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact fibonacciCurve_mem_scaledTileSupport (scaledInterval_subset_Icc .A1p k i hi0 ht) hi0 ht
  · rintro _ ⟨t, ht, rfl⟩
    exact fibonacciCurve_mem_scaledTileSupport (scaledInterval_subset_Icc .A1p k (i + 1) hi1 ht)
      hi1 ht

end Papers.arxiv_2406_05583
