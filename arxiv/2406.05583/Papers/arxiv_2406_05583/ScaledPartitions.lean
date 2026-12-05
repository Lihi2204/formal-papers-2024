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

public import Papers.arxiv_2406_05583.PlaneTessellation
public import Papers.arxiv_2406_05583.SubstitutionMatrix

/-!
# Scaled Supertile Partitions `J^k_i` and Interval Partitions `I^k_i`

Formalization of the level-`k` unit-square and unit-interval partitions from Section 3
(`main.tex:2841-2937`) of `arXiv:2406.05583v1` (*The Fibonacci Space-Filling Curve*):
1. Multi-step list expansion `omegaList_add` and exact unscaled area sums `omegaList_fibArea_sum`.
2. Scaled `k`-supertile patches `φ^(-(k+1)) • ω^k(p)` (`scaledPatch`), indexed scaled tile
   supports `scaledTileSupport p k i` (`J^k_i`), unit-square coverage, diameter bound
   `√2 * φ^(-k)`, and consecutive intersection `scaledTileSupport_adj_inter_nonempty`.
3. Normalized tile areas `tileArea`, cumulative endpoints `subdivPt`, closed subintervals
   `scaledInterval p k i` (`I^k_i`), all three partition properties (`scaledInterval_properties`),
   and hierarchical `k → k + 1` refinement (`refineStart`, `subdivPt_refineStart`,
   `scaledInterval_refine_subset`, `exists_refine_scaledInterval`,
   `scaledTileSupport_refine_subset`).

## Main declarations

* `Papers.arxiv_2406_05583.omegaList_add`, `omegaList_fibArea_sum`.
* `Papers.arxiv_2406_05583.scaledFactor`, `scaledPatch`, `scaledPatch_support_eq_unitSquare`,
  `scaledTile`, `scaledTileSupport`, `scaledTileSupport_diam_le`,
  `scaledTileSupport_adj_inter_nonempty`.
* `Papers.arxiv_2406_05583.tileArea`, `tileArea_ge_of_A`, `tileArea_le_of_A`, `subdivPt`,
  `scaledInterval`, `scaledInterval_properties`.
* `Papers.arxiv_2406_05583.refineStart`, `subdivPt_refineStart`,
  `scaledInterval_refine_subset`, `exists_refine_scaledInterval`, `scaledTileSupport_refine_subset`.

## Source correspondence

* `main.tex` (`arXiv:2406.05583v1`, Section 3):
  - Scaled supertile partitions `J^k_i = φ^(-(k+1)) ω^k(A₁⁺)` (`main.tex:2841-2880`):
    `scaledPatch`, `scaledTileSupport`, `scaledTileSupport_diam_le`.
  - Unit-interval partitions `I^k_i` (`main.tex:2882-2937`, items (i)-(iii)): `tileArea`,
    `subdivPt`, `scaledInterval`, `scaledInterval_properties`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2406_05583

open EuclideanGeometry Metric Set
open scoped Pointwise BigOperators

/-! ### 1. Multi-step `omegaList_add` and tile-area sums -/

private lemma gc_add_zero (x : GoldenCoord) : x + 0 = x :=
  GoldenCoord.toReal_injective (by simp)

private lemma gc_add_assoc (x y z : GoldenCoord) : (x + y) + z = x + (y + z) :=
  GoldenCoord.toReal_injective (by simp [add_assoc])

private lemma gc_mulPhiPow_add_arg (k : ℕ) (x y : GoldenCoord) :
    (x + y).mulPhiPow k = x.mulPhiPow k + y.mulPhiPow k :=
  GoldenCoord.toReal_injective (by simp [add_mul])

/-- Exact multi-step list expansion `ω^(k + m)(p)` obtained by applying `ω^m` to every tile of
`ω^k(p)`. -/
theorem omegaList_add (k m : ℕ) (p : Proto24) :
    omegaList (k + m) p = (omegaList k p).flatMap fun y ↦
      (omegaList m y.1).map fun z ↦
        (z.1, y.2.1.mulPhiPow m + z.2.1, y.2.2.mulPhiPow m + z.2.2) := by
  induction m generalizing k p with
  | zero =>
    simp only [Nat.add_zero, omegaList_zero, GoldenCoord.mulPhiPow_zero, List.map_cons,
      List.map_nil, gc_add_zero]
    induction (omegaList k p) with
    | nil => rfl
    | cons y ys ih =>
      rcases y with ⟨q, ox, oy⟩
      simp only [List.flatMap_cons]
      exact congrArg ((q, ox, oy) :: ·) ih
  | succ m ih =>
    rw [← Nat.add_assoc, omegaList_succ_eq_step, ih k p, omegaStepList_def]
    simp only [List.flatMap_assoc]
    congr 1; funext y
    rw [omegaList_succ_eq_step, omegaStepList_def]
    simp only [List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def]
    congr 1; funext z
    congr 1; funext c
    simp only [GoldenCoord.mulPhiPow_succ]
    have hx : (y.2.1.mulPhiPow m + z.2.1).mulPhi =
        (y.2.1.mulPhiPow m).mulPhi + z.2.1.mulPhi := by
      apply GoldenCoord.toReal_injective; simp [add_mul]
    have hy : (y.2.2.mulPhiPow m + z.2.2).mulPhi =
        (y.2.2.mulPhiPow m).mulPhi + z.2.2.mulPhi := by
      apply GoldenCoord.toReal_injective; simp [add_mul]
    rw [hx, hy, gc_add_assoc, gc_add_assoc]

private lemma omegaChildren_fibArea_sum (p : Proto24) :
    ((omegaChildren p).map fun c ↦ fibArea (psiColor c.1)).sum =
      fibArea (psiColor p) * Real.goldenRatio ^ 2 := by
  have hsq : Real.goldenRatio * Real.goldenRatio = Real.goldenRatio + 1 := by
    simpa only [sq] using Real.goldenRatio_sq
  cases p <;>
    simp only [omegaChildren_def, psiColor_def, fibArea_A, fibArea_B, fibArea_C, fibArea_D,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;>
    nlinarith [hsq]

private lemma sum_map_flatMap_real {α β : Type*} (L : List α) (F : α → List β) (g : β → ℝ) :
    ((L.flatMap F).map g).sum = (L.map fun a ↦ ((F a).map g).sum).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

/-- Total unscaled Euclidean tile area in `ω^k(p)` equals `fibArea (psiColor p) * φ ^ (2 * k)`. -/
theorem omegaList_fibArea_sum (k : ℕ) (p : Proto24) :
    ((omegaList k p).map fun e ↦ fibArea (psiColor e.1)).sum =
      fibArea (psiColor p) * Real.goldenRatio ^ (2 * k) := by
  induction k generalizing p with
  | zero => simp [omegaList_zero]
  | succ k ih =>
    rw [omegaList_succ, sum_map_flatMap_real]
    have hflat : ((omegaChildren p).map fun c ↦
        (((omegaList k c.1).map fun y ↦
          (y.1, c.2.1.mulPhiPow k + y.2.1, c.2.2.mulPhiPow k + y.2.2)).map
          fun e ↦ fibArea (psiColor e.1)).sum).sum =
        ((omegaChildren p).map fun c ↦
          fibArea (psiColor c.1) * Real.goldenRatio ^ (2 * k)).sum := by
      refine congrArg List.sum (List.map_congr_left fun c _ ↦ ?_)
      rw [List.map_map]
      simpa [Function.comp_def] using ih c.1
    rw [hflat]
    have hmul : ((omegaChildren p).map fun c ↦
        fibArea (psiColor c.1) * Real.goldenRatio ^ (2 * k)).sum =
        ((omegaChildren p).map fun c ↦ fibArea (psiColor c.1)).sum *
          Real.goldenRatio ^ (2 * k) := by
      clear hflat ih
      induction (omegaChildren p) with
      | nil => simp
      | cons a as iha => simp [iha, add_mul]
    rw [hmul, omegaChildren_fibArea_sum, mul_assoc, ← pow_add,
      show 2 + 2 * k = 2 * (k + 1) by omega]

theorem goldenRatio_lt_two : Real.goldenRatio < 2 := by
  have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  nlinarith [Real.goldenRatio_pos]

theorem inv_goldenRatio_pos : 0 < Real.goldenRatio⁻¹ :=
  inv_pos.mpr Real.goldenRatio_pos

theorem inv_goldenRatio_lt_one : Real.goldenRatio⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio

theorem tendsto_inv_pow_goldenRatio :
    Filter.Tendsto (fun k : ℕ ↦ (Real.goldenRatio⁻¹) ^ k) Filter.atTop (nhds 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one inv_goldenRatio_pos.le inv_goldenRatio_lt_one

/-! ### 2. Scaled patches and tile rectangles `J^k_i` -/

/-- Inverse scaling factor `φ^(-(k + 1))` normalizing `ω^k(A₁⁺)` to the unit square `[0, 1]²`. -/
noncomputable def scaledFactor (k : ℕ) : ℝ :=
  (Real.goldenRatio ^ (k + 1))⁻¹

theorem scaledFactor_def (k : ℕ) : scaledFactor k = (Real.goldenRatio ^ (k + 1))⁻¹ := by rfl

@[simp] theorem scaledFactor_zero : scaledFactor 0 = Real.goldenRatio⁻¹ := by
  simp [scaledFactor]

theorem scaledFactor_succ (k : ℕ) : scaledFactor (k + 1) = scaledFactor k * Real.goldenRatio⁻¹ := by
  rw [scaledFactor, scaledFactor, pow_succ, mul_inv]

theorem scaledFactor_pos (k : ℕ) : 0 < scaledFactor k :=
  inv_pos.mpr (pow_pos Real.goldenRatio_pos (k + 1))

theorem scaledFactor_ne_zero (k : ℕ) : scaledFactor k ≠ 0 :=
  (scaledFactor_pos k).ne'

/-- Scaled `k`-supertile patch `φ^(-(k+1)) • ω^k(p)`. -/
noncomputable def scaledPatch (p : Proto24) (k : ℕ) : TilePatch 2 Proto24 :=
  (omegaSub.supertilePatch k (protoTile p)).scale (scaledFactor_ne_zero k)

/-- For every `A`-color prototile `p`, `scaledPatch p k` partitions the unit square `[0, 1]²`. -/
theorem scaledPatch_support_eq_unitSquare {p : Proto24} (hp : psiColor p = .A) (k : ℕ) :
    (scaledPatch p k).support = boxSet (vec2 0 0) (vec2 1 1) := by
  have hpω : protoTile p ∈ omegaSub.protoset := (mem_omegaSub_protoset_iff _).mpr ⟨p, rfl⟩
  rw [scaledPatch, TilePatch.support_scale, omegaSub.support_supertilePatch k hpω,
    omegaSub_factor, support_protoTile, hp, fibWidth2G_A, fibHeight2G_A, GoldenCoord.toReal_phi,
    smul_boxSet_zero_two _ _ _ (pow_pos Real.goldenRatio_pos k),
    smul_boxSet_zero_two _ _ _ (scaledFactor_pos k), scaledFactor]
  have hphi := Real.goldenRatio_pos
  have h1 : (Real.goldenRatio ^ (k + 1))⁻¹ * (Real.goldenRatio ^ k * Real.goldenRatio) = 1 := by
    rw [← pow_succ, inv_mul_cancel₀ (pow_ne_zero _ hphi.ne')]
  rw [h1]

/-- The `i`-th scaled tile in `φ^(-(k+1)) • ω^k(p)` along the decoration traversal. -/
noncomputable def scaledTile (p : Proto24) (k i : ℕ) (hi : i < (omegaList k p).length) :
    EuclideanTile 2 Proto24 :=
  (tileOfEntry (omegaList k p)[i]).scale (scaledFactor_ne_zero k)

/-- Support `J^k_i` of the `i`-th scaled tile in `φ^(-(k+1)) • ω^k(p)`. -/
noncomputable def scaledTileSupport (p : Proto24) (k i : ℕ) (hi : i < (omegaList k p).length) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  (scaledTile p k i hi).support

theorem scaledTile_mem_scaledPatch (p : Proto24) (k i : ℕ) (hi : i < (omegaList k p).length) :
    scaledTile p k i hi ∈ (scaledPatch p k).tiles := by
  rw [scaledPatch, scaledTile, TilePatch.mem_scale_tiles_iff]
  refine ⟨tileOfEntry (omegaList k p)[i], ?_, rfl⟩
  exact (mem_omegaList_tiles_iff k p _).mp (List.mem_map.mpr ⟨_, List.getElem_mem hi, rfl⟩)

theorem scaledTileSupport_eq_smul (p : Proto24) (k i : ℕ) (hi : i < (omegaList k p).length) :
    scaledTileSupport p k i hi =
      scaledFactor k • (tileOfEntry (omegaList k p)[i]).support := by
  simp [scaledTileSupport, scaledTile]

theorem scaledTileSupport_eq_boxSet (p : Proto24) (k i : ℕ) (hi : i < (omegaList k p).length) :
    let e := (omegaList k p)[i]
    let s := scaledFactor k
    scaledTileSupport p k i hi =
      boxSet (vec2 (s * e.2.1.toReal) (s * e.2.2.toReal))
        (vec2 (s * (e.2.1.toReal + (fibWidth2G (psiColor e.1)).toReal))
          (s * (e.2.2.toReal + (fibHeight2G (psiColor e.1)).toReal))) := by
  dsimp only
  set e := (omegaList k p)[i]
  set s := scaledFactor k
  have hs := scaledFactor_pos k
  rw [scaledTileSupport_eq_smul, tileOfEntry_def, protoTile_translate_support]
  ext z
  simp only [Set.mem_smul_set, mem_boxSet_vec2_iff]
  constructor
  · rintro ⟨w, hw, rfl⟩
    simp only [PiLp.smul_apply, smul_eq_mul]
    exact ⟨mul_le_mul_of_nonneg_left hw.1 hs.le,
      mul_le_mul_of_nonneg_left hw.2.1 hs.le,
      mul_le_mul_of_nonneg_left hw.2.2.1 hs.le,
      mul_le_mul_of_nonneg_left hw.2.2.2 hs.le⟩
  · intro hz
    refine ⟨s⁻¹ • z, ?_, smul_inv_smul₀ hs.ne' z⟩
    simp only [PiLp.smul_apply, smul_eq_mul]
    exact ⟨(le_inv_mul_iff₀ hs).mpr (by simpa [mul_comm] using hz.1),
      (inv_mul_le_iff₀ hs).mpr hz.2.1,
      (le_inv_mul_iff₀ hs).mpr (by simpa [mul_comm] using hz.2.2.1),
      (inv_mul_le_iff₀ hs).mpr hz.2.2.2⟩

theorem scaledTileSupport_nonempty (p : Proto24) (k i : ℕ) (hi : i < (omegaList k p).length) :
    (scaledTileSupport p k i hi).Nonempty :=
  (scaledTile p k i hi).nonempty

theorem scaledTileSupport_isCompact (p : Proto24) (k i : ℕ) (hi : i < (omegaList k p).length) :
    IsCompact (scaledTileSupport p k i hi) :=
  (scaledTile p k i hi).isCompact

theorem scaledTileSupport_isClosed (p : Proto24) (k i : ℕ) (hi : i < (omegaList k p).length) :
    IsClosed (scaledTileSupport p k i hi) :=
  (scaledTile p k i hi).isClosed

theorem scaledTileSupport_subset_unitSquare {p : Proto24} (hp : psiColor p = .A)
    (k i : ℕ) (hi : i < (omegaList k p).length) :
    scaledTileSupport p k i hi ⊆ boxSet (vec2 0 0) (vec2 1 1) := by
  intro z hz
  rw [← scaledPatch_support_eq_unitSquare hp k, TilePatch.mem_support_iff]
  exact ⟨scaledTile p k i hi, scaledTile_mem_scaledPatch p k i hi, hz⟩

theorem mem_unitSquare_exists_scaledTile {p : Proto24} (hp : psiColor p = .A) (k : ℕ)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ boxSet (vec2 0 0) (vec2 1 1)) :
    ∃ (i : ℕ) (hi : i < (omegaList k p).length), z ∈ scaledTileSupport p k i hi := by
  rw [← scaledPatch_support_eq_unitSquare hp k, TilePatch.mem_support_iff] at hz
  rcases hz with ⟨t, ht, hzt⟩
  rw [scaledPatch, TilePatch.mem_scale_tiles_iff] at ht
  rcases ht with ⟨s, hs, rfl⟩
  rw [← mem_omegaList_tiles_iff] at hs
  rcases List.mem_map.mp hs with ⟨e, he, rfl⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  exact ⟨i, hi, hzt⟩

theorem iUnion_scaledTileSupport_eq_unitSquare {p : Proto24} (hp : psiColor p = .A) (k : ℕ) :
    (⋃ i : Fin (omegaList k p).length, scaledTileSupport p k i.1 i.2) =
      boxSet (vec2 0 0) (vec2 1 1) := by
  ext z
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨⟨i, hi⟩, hz⟩; exact scaledTileSupport_subset_unitSquare hp k i hi hz
  · intro hz
    obtain ⟨i, hi, hzi⟩ := mem_unitSquare_exists_scaledTile hp k hz
    exact ⟨⟨i, hi⟩, hzi⟩

private lemma fibWidth2G_le_phi (c : FibLabel2) : (fibWidth2G c).toReal ≤ Real.goldenRatio := by
  cases c <;> simp [Real.one_lt_goldenRatio.le]

private lemma fibHeight2G_le_phi (c : FibLabel2) : (fibHeight2G c).toReal ≤ Real.goldenRatio := by
  cases c <;> simp [Real.one_lt_goldenRatio.le]

/-- Diameter bound on every scaled `k`-supertile: `diam(J^k_i) ≤ √2 * φ^(-k)`. -/
theorem scaledTileSupport_diam_le (p : Proto24) (k i : ℕ) (hi : i < (omegaList k p).length) :
    Metric.diam (scaledTileSupport p k i hi) ≤ Real.sqrt 2 * (Real.goldenRatio⁻¹) ^ k := by
  have hs := scaledFactor_pos k
  have hinv_nn : 0 ≤ Real.goldenRatio⁻¹ := (inv_pos.mpr Real.goldenRatio_pos).le
  have hC : 0 ≤ Real.sqrt 2 * (Real.goldenRatio⁻¹) ^ k :=
    mul_nonneg (Real.sqrt_nonneg 2) (pow_nonneg hinv_nn k)
  refine Metric.diam_le_of_forall_dist_le hC fun x hx y hy ↦ ?_
  rw [scaledTileSupport_eq_boxSet, mem_boxSet_vec2_iff] at hx hy
  set e := (omegaList k p)[i]
  set s := scaledFactor k
  have hdx : |x 0 - y 0| ≤ (Real.goldenRatio⁻¹) ^ k := by
    have hdiff : |x 0 - y 0| ≤ s * (fibWidth2G (psiColor e.1)).toReal := by
      rw [abs_le]
      exact ⟨by linarith [hx.1, hy.2.1], by linarith [hx.2.1, hy.1]⟩
    refine hdiff.trans ?_
    have hle := mul_le_mul_of_nonneg_left (fibWidth2G_le_phi (psiColor e.1)) hs.le
    refine hle.trans_eq ?_
    dsimp only [s]
    rw [scaledFactor, pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ Real.goldenRatio_pos.ne',
      mul_one, inv_pow]
  have hdy : |x 1 - y 1| ≤ (Real.goldenRatio⁻¹) ^ k := by
    have hdiff : |x 1 - y 1| ≤ s * (fibHeight2G (psiColor e.1)).toReal := by
      rw [abs_le]
      exact ⟨by linarith [hx.2.2.1, hy.2.2.2], by linarith [hx.2.2.2, hy.2.2.1]⟩
    refine hdiff.trans ?_
    have hle := mul_le_mul_of_nonneg_left (fibHeight2G_le_phi (psiColor e.1)) hs.le
    refine hle.trans_eq ?_
    dsimp only [s]
    rw [scaledFactor, pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ Real.goldenRatio_pos.ne',
      mul_one, inv_pow]
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq]
  have hsqx : |x 0 - y 0| ^ 2 ≤ ((Real.goldenRatio⁻¹) ^ k) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) hdx 2
  have hsqy : |x 1 - y 1| ^ 2 ≤ ((Real.goldenRatio⁻¹) ^ k) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) hdy 2
  calc √(|x 0 - y 0| ^ 2 + |x 1 - y 1| ^ 2)
      ≤ √(((Real.goldenRatio⁻¹) ^ k) ^ 2 + ((Real.goldenRatio⁻¹) ^ k) ^ 2) :=
          Real.sqrt_le_sqrt (add_le_add hsqx hsqy)
    _ = √(2 * ((Real.goldenRatio⁻¹) ^ k) ^ 2) := by ring_nf
    _ = √2 * (Real.goldenRatio⁻¹) ^ k := by
          rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq (pow_nonneg hinv_nn k)]

/-- Consecutive scaled tiles `J^k_i` and `J^k_{i+1}` intersect at their shared decoration
junction point. -/
theorem scaledTileSupport_adj_inter_nonempty (p : Proto24) (k i : ℕ)
    (hi : i + 1 < (omegaList k p).length) :
    (scaledTileSupport p k i (by omega) ∩ scaledTileSupport p k (i + 1) hi).Nonempty := by
  have hchain := omegaList_adj_chain k p i hi
  dsimp only at hchain
  set a := (omegaList k p)[i]
  set b := (omegaList k p)[i + 1]
  set s := scaledFactor k
  let q := s • pt2 (a.2.1.toReal + (protoEndG a.1).1.toReal)
    (a.2.2.toReal + (protoEndG a.1).2.toReal)
  have hmem_a : q ∈ scaledTileSupport p k i (by omega) := by
    rw [scaledTileSupport_eq_smul, tileOfEntry_def]
    refine ⟨pt2 (a.2.1.toReal + (protoEndG a.1).1.toReal)
      (a.2.2.toReal + (protoEndG a.1).2.toReal), ?_, rfl⟩
    rw [EuclideanTile.support_translate]
    refine ⟨(protoDecoration a.1).endPt, (protoDecoration a.1).range_subset ⟨1, by simp⟩, ?_⟩
    dsimp only
    rw [protoDecoration_endPt_eq, pt2_add]
    ext c; fin_cases c <;> simp [a, add_comm]
  have hmem_b : q ∈ scaledTileSupport p k (i + 1) hi := by
    have hq1 : a.2.1.toReal + (protoEndG a.1).1.toReal =
        b.2.1.toReal + (protoStartG b.1).1.toReal := by
      simpa [GoldenCoord.toReal_add] using congrArg (GoldenCoord.toReal ∘ Prod.fst) hchain
    have hq2 : a.2.2.toReal + (protoEndG a.1).2.toReal =
        b.2.2.toReal + (protoStartG b.1).2.toReal := by
      simpa [GoldenCoord.toReal_add] using congrArg (GoldenCoord.toReal ∘ Prod.snd) hchain
    rw [scaledTileSupport_eq_smul, tileOfEntry_def]
    refine ⟨pt2 (a.2.1.toReal + (protoEndG a.1).1.toReal)
      (a.2.2.toReal + (protoEndG a.1).2.toReal), ?_, rfl⟩
    rw [hq1, hq2, EuclideanTile.support_translate]
    refine ⟨(protoDecoration b.1).startPt, (protoDecoration b.1).range_subset ⟨0, by simp⟩, ?_⟩
    dsimp only
    rw [protoDecoration_startPt_eq, pt2_add]
    ext c; fin_cases c <;> simp [b, add_comm]
  exact ⟨q, hmem_a, hmem_b⟩

/-! ### 3. Normalized tile areas, interval partition `I^k_i`, and refinement -/

/-- Exact normalized area of `J^k_i` (`area(J^k_i)` when `psiColor p = .A`). -/
noncomputable def tileArea (p : Proto24) (k i : ℕ) (hi : i < (omegaList k p).length) : ℝ :=
  fibArea (psiColor (omegaList k p)[i].1) / (fibArea (psiColor p) * Real.goldenRatio ^ (2 * k))

theorem tileArea_pos (p : Proto24) (k i : ℕ) (hi : i < (omegaList k p).length) :
    0 < tileArea p k i hi :=
  div_pos (fibArea_pos _) (mul_pos (fibArea_pos _) (pow_pos Real.goldenRatio_pos _))

theorem tileArea_eq_A {p : Proto24} (hp : psiColor p = .A) (k i : ℕ)
    (hi : i < (omegaList k p).length) :
    tileArea p k i hi =
      (scaledFactor k * (fibWidth2G (psiColor (omegaList k p)[i].1)).toReal) *
        (scaledFactor k * (fibHeight2G (psiColor (omegaList k p)[i].1)).toReal) := by
  rw [tileArea, hp, fibArea_A, fibArea_eq_width_mul_height]
  have hsc : scaledFactor k * scaledFactor k =
      (Real.goldenRatio ^ 2 * Real.goldenRatio ^ (2 * k))⁻¹ := by
    rw [scaledFactor, ← mul_inv, ← pow_add, show k + 1 + (k + 1) = 2 + 2 * k by omega, pow_add]
  have h1 : (scaledFactor k * (fibWidth2G (psiColor (omegaList k p)[i].1)).toReal) *
      (scaledFactor k * (fibHeight2G (psiColor (omegaList k p)[i].1)).toReal) =
      ((fibWidth2G (psiColor (omegaList k p)[i].1)).toReal *
        (fibHeight2G (psiColor (omegaList k p)[i].1)).toReal) *
        (scaledFactor k * scaledFactor k) := by
    ring
  rw [h1, hsc, div_eq_mul_inv]

private lemma one_le_fibArea (c : FibLabel2) : 1 ≤ fibArea c := by
  have h1 := Real.one_lt_goldenRatio.le
  cases c
  · simpa [fibArea_A] using pow_le_pow_left₀ zero_le_one h1 2
  · simpa [fibArea_B] using h1
  · simpa [fibArea_C] using h1
  · simp [fibArea_D]

private lemma fibArea_le_sq (c : FibLabel2) : fibArea c ≤ Real.goldenRatio ^ 2 := by
  have h1 := Real.one_lt_goldenRatio.le
  cases c
  · simp [fibArea_A]
  · simp [fibArea_B]
  · simp [fibArea_C]
  · simpa [fibArea_D] using pow_le_pow_left₀ zero_le_one h1 2

theorem tileArea_ge_of_A {p : Proto24} (hp : psiColor p = .A) (k i : ℕ)
    (hi : i < (omegaList k p).length) :
    (Real.goldenRatio⁻¹) ^ (2 * k + 2) ≤ tileArea p k i hi := by
  rw [tileArea, hp, fibArea_A]
  have hden : 0 < Real.goldenRatio ^ 2 * Real.goldenRatio ^ (2 * k) :=
    mul_pos (pow_pos Real.goldenRatio_pos 2) (pow_pos Real.goldenRatio_pos (2 * k))
  have hdiv := div_le_div_of_nonneg_right (one_le_fibArea (psiColor (omegaList k p)[i].1)) hden.le
  refine le_trans (le_of_eq ?_) hdiv
  rw [← pow_add, inv_pow, one_div, add_comm 2 (2 * k)]

theorem tileArea_le_of_A {p : Proto24} (hp : psiColor p = .A) (k i : ℕ)
    (hi : i < (omegaList k p).length) :
    tileArea p k i hi ≤ (Real.goldenRatio⁻¹) ^ (2 * k) := by
  rw [tileArea, hp, fibArea_A]
  have hden : 0 < Real.goldenRatio ^ 2 * Real.goldenRatio ^ (2 * k) :=
    mul_pos (pow_pos Real.goldenRatio_pos 2) (pow_pos Real.goldenRatio_pos (2 * k))
  have hdiv := div_le_div_of_nonneg_right (fibArea_le_sq (psiColor (omegaList k p)[i].1)) hden.le
  refine hdiv.trans_eq ?_
  have hne : Real.goldenRatio ^ 2 ≠ 0 := pow_ne_zero 2 Real.goldenRatio_pos.ne'
  rw [div_mul_cancel_left₀ hne, inv_pow]

/-- Cumulative area subdivision endpoint `subdivPt p k j = ∑ i < j, tileArea p k i`. -/
noncomputable def subdivPt (p : Proto24) (k j : ℕ) : ℝ :=
  (((omegaList k p).take j).map fun e ↦ fibArea (psiColor e.1)).sum /
    (fibArea (psiColor p) * Real.goldenRatio ^ (2 * k))

theorem subdivPt_def (p : Proto24) (k j : ℕ) :
    subdivPt p k j = (((omegaList k p).take j).map fun e ↦ fibArea (psiColor e.1)).sum /
      (fibArea (psiColor p) * Real.goldenRatio ^ (2 * k)) := by rfl

theorem subdivPt_zero (p : Proto24) (k : ℕ) : subdivPt p k 0 = 0 := by
  simp [subdivPt]

theorem subdivPt_length (p : Proto24) (k : ℕ) : subdivPt p k (omegaList k p).length = 1 := by
  rw [subdivPt, List.take_length, omegaList_fibArea_sum,
    div_self (mul_pos (fibArea_pos _) (pow_pos Real.goldenRatio_pos _)).ne']

private lemma list_take_succ_eq_append_getElem {α : Type*} (L : List α) {i : ℕ}
    (hi : i < L.length) : L.take (i + 1) = L.take i ++ [L[i]] := by
  induction L generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ i =>
      rw [List.take_succ_cons, List.take_succ_cons, ih (Nat.succ_lt_succ_iff.mp hi),
        List.cons_append, List.getElem_cons_succ]

theorem subdivPt_succ (p : Proto24) (k i : ℕ) (hi : i < (omegaList k p).length) :
    subdivPt p k (i + 1) = subdivPt p k i + tileArea p k i hi := by
  rw [subdivPt, subdivPt, tileArea, ← add_div]
  congr 1
  rw [list_take_succ_eq_append_getElem _ hi, List.map_append, List.map_singleton, List.sum_append,
    List.sum_singleton]

theorem subdivPt_strictMono (p : Proto24) (k : ℕ) {i j : ℕ}
    (hj : j ≤ (omegaList k p).length) (hij : i < j) :
    subdivPt p k i < subdivPt p k j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
  induction d with
  | zero =>
    rw [subdivPt_succ p k i (by omega)]
    exact lt_add_of_pos_right _ (tileArea_pos p k i (by omega))
  | succ d ih =>
    have h1 := ih (by omega) (by omega)
    have h2 : subdivPt p k (i + d + 1) < subdivPt p k (i + d + 1 + 1) := by
      rw [subdivPt_succ p k (i + d + 1) (by omega)]
      exact lt_add_of_pos_right _ (tileArea_pos p k (i + d + 1) (by omega))
    exact lt_trans h1 (by simpa [add_assoc] using h2)

theorem subdivPt_mono (p : Proto24) (k : ℕ) {i j : ℕ}
    (hj : j ≤ (omegaList k p).length) (hij : i ≤ j) :
    subdivPt p k i ≤ subdivPt p k j := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (subdivPt_strictMono p k hj hlt).le

theorem subdivPt_nonneg (p : Proto24) (k j : ℕ) : 0 ≤ subdivPt p k j := by
  by_cases hj : j ≤ (omegaList k p).length
  · rw [← subdivPt_zero p k]
    exact subdivPt_mono p k hj (Nat.zero_le j)
  · have h1 : subdivPt p k j = 1 := by
      rw [subdivPt, List.take_of_length_le (Nat.le_of_not_ge hj), omegaList_fibArea_sum,
        div_self (mul_pos (fibArea_pos _) (pow_pos Real.goldenRatio_pos _)).ne']
    rw [h1]
    exact zero_le_one

theorem subdivPt_le_one (p : Proto24) (k j : ℕ) : subdivPt p k j ≤ 1 := by
  by_cases hj : j ≤ (omegaList k p).length
  · rw [← subdivPt_length p k]; exact subdivPt_mono p k le_rfl hj
  · rw [subdivPt, List.take_of_length_le (Nat.le_of_not_ge hj), omegaList_fibArea_sum,
      div_self (mul_pos (fibArea_pos _) (pow_pos Real.goldenRatio_pos _)).ne']

/-- Closed level-`k` subinterval `I^k_i = [subdivPt p k i, subdivPt p k (i + 1)]`. -/
noncomputable def scaledInterval (p : Proto24) (k i : ℕ) : Set ℝ :=
  Set.Icc (subdivPt p k i) (subdivPt p k (i + 1))

theorem scaledInterval_def (p : Proto24) (k i : ℕ) :
    scaledInterval p k i = Set.Icc (subdivPt p k i) (subdivPt p k (i + 1)) := by rfl

@[simp] theorem mem_scaledInterval_iff {p : Proto24} {k i : ℕ} {t : ℝ} :
    t ∈ scaledInterval p k i ↔ subdivPt p k i ≤ t ∧ t ≤ subdivPt p k (i + 1) := by
  rfl

theorem scaledInterval_nonempty (p : Proto24) (k i : ℕ) (hi : i < (omegaList k p).length) :
    (scaledInterval p k i).Nonempty :=
  ⟨subdivPt p k i, le_rfl, (subdivPt_strictMono p k hi (Nat.lt_succ_self i)).le⟩

theorem scaledInterval_subset_Icc (p : Proto24) (k i : ℕ) (_hi : i < (omegaList k p).length) :
    scaledInterval p k i ⊆ Set.Icc 0 1 :=
  fun _ hx ↦ ⟨(subdivPt_nonneg p k i).trans hx.1, hx.2.trans (subdivPt_le_one p k (i + 1))⟩

private lemma mem_Icc_exists_subinterval (f : ℕ → ℝ) (n : ℕ) (t : ℝ)
    (h0 : f 0 ≤ t) (hn : t ≤ f n) (hpos : 0 < n) :
    ∃ i < n, t ∈ Set.Icc (f i) (f (i + 1)) := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m'
    · exact ⟨0, zero_lt_one, h0, hn⟩
    · by_cases hm : t ≤ f (m' + 1)
      · obtain ⟨i, hi, hti⟩ := ih hm (by omega)
        exact ⟨i, by omega, hti⟩
      · exact ⟨m' + 1, by omega, (not_le.mp hm).le, hn⟩

/-- Every `t ∈ [0, 1]` lies in some level-`k` interval `I^k_i`. -/
theorem exists_subdiv_index (p : Proto24) (k : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ i < (omegaList k p).length, t ∈ scaledInterval p k i := by
  have hpos : 0 < (omegaList k p).length := List.length_pos_of_ne_nil (omegaList_nonempty k p)
  obtain ⟨i, hi, hti⟩ := mem_Icc_exists_subinterval (subdivPt p k) (omegaList k p).length t
    (by simpa [subdivPt_zero] using ht.1) (by simpa [subdivPt_length] using ht.2) hpos
  exact ⟨i, hi, hti⟩

/-- All three partition properties (`main.tex:2883-2887`) of `scaledInterval`. -/
theorem scaledInterval_properties (p : Proto24) (k : ℕ) :
    (∀ i (hi : i < (omegaList k p).length),
        subdivPt p k (i + 1) - subdivPt p k i = tileArea p k i hi) ∧
      (∀ i, IsClosed (scaledInterval p k i)) ∧
      (∀ i j, i < (omegaList k p).length → j < (omegaList k p).length →
        (subdivPt p k i < subdivPt p k j ↔ i < j)) ∧
      (⋃ i : Fin (omegaList k p).length, scaledInterval p k i.1) = Set.Icc 0 1 := by
  refine ⟨fun i hi ↦ by rw [subdivPt_succ p k i hi, add_sub_cancel_left],
    fun i ↦ isClosed_Icc,
    fun i j hi hj ↦ ⟨fun hlt ↦ ?_, fun hij ↦ subdivPt_strictMono p k hj.le hij⟩, ?_⟩
  · by_contra hle
    exact absurd (subdivPt_mono p k hi.le (not_lt.mp hle)) (not_le.mpr hlt)
  · ext t
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨⟨i, hi⟩, ht⟩ ↦ scaledInterval_subset_Icc p k i hi ht,
      fun ht ↦ let ⟨i, hi, hti⟩ := exists_subdiv_index p k ht; ⟨⟨i, hi⟩, hti⟩⟩

theorem scaledInterval_adj_of_inter {p : Proto24} {k i j : ℕ}
    (hi : i < (omegaList k p).length) (hj : j < (omegaList k p).length)
    {t : ℝ} (hti : t ∈ scaledInterval p k i) (htj : t ∈ scaledInterval p k j) :
    i = j ∨ i + 1 = j ∨ j + 1 = i := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · by_cases h1 : i + 1 = j
    · exact Or.inr (Or.inl h1)
    · have hlt : subdivPt p k (i + 1) < subdivPt p k j :=
        subdivPt_strictMono p k hj.le (by omega)
      linarith [hti.2, htj.1]
  · exact Or.inl rfl
  · by_cases h1 : j + 1 = i
    · exact Or.inr (Or.inr h1)
    · have hlt : subdivPt p k (j + 1) < subdivPt p k i :=
        subdivPt_strictMono p k hi.le (by omega)
      linarith [htj.2, hti.1]

/-- Starting index in `omegaList (k + 1) p` of the children of tile `j` from `omegaList k p`. -/
def refineStart (p : Proto24) (k j : ℕ) : ℕ :=
  (((omegaList k p).take j).map fun y ↦ (omegaChildren y.1).length).sum

theorem refineStart_succ (p : Proto24) (k i : ℕ) (hi : i < (omegaList k p).length) :
    refineStart p k (i + 1) = refineStart p k i + (omegaChildren (omegaList k p)[i].1).length := by
  rw [refineStart, refineStart, list_take_succ_eq_append_getElem _ hi, List.map_append,
    List.map_singleton, List.sum_append, List.sum_singleton]

private lemma refineStart_mono (p : Proto24) (k : ℕ) {i j : ℕ}
    (hj : j ≤ (omegaList k p).length) (hij : i ≤ j) :
    refineStart p k i ≤ refineStart p k j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    have h1 := ih (by omega) (by omega)
    have h2 : refineStart p k (i + d) ≤ refineStart p k (i + d + 1) := by
      rw [refineStart_succ p k (i + d) (by omega)]; exact Nat.le_add_right _ _
    exact h1.trans h2

theorem refineStart_length (p : Proto24) (k : ℕ) :
    refineStart p k (omegaList k p).length = (omegaList (k + 1) p).length := by
  rw [refineStart, List.take_length, omegaList_succ_eq_step, omegaStepList_def, List.length_flatMap]
  refine congrArg List.sum (List.map_congr_left fun y _ ↦ ?_)
  simp

theorem omegaList_succ_getElem_refine (p : Proto24) (k i r : ℕ)
    (hi : i < (omegaList k p).length) (hr : r < (omegaChildren (omegaList k p)[i].1).length) :
    ∃ hlt : refineStart p k i + r < (omegaList (k + 1) p).length,
      (omegaList (k + 1) p)[refineStart p k i + r]'hlt =
        (let y := (omegaList k p)[i]
         let c := (omegaChildren y.1)[r]
         (c.1, y.2.1.mulPhi + c.2.1, y.2.2.mulPhi + c.2.2)) := by
  let G := fun y : Proto24 × GoldenCoord × GoldenCoord ↦
    (omegaChildren y.1).map fun c ↦ (c.1, y.2.1.mulPhi + c.2.1, y.2.2.mulPhi + c.2.2)
  have htake : (omegaList (k + 1) p) =
      ((omegaList k p).take i).flatMap G ++ G (omegaList k p)[i] ++
        ((omegaList k p).drop (i + 1)).flatMap G := by
    rw [omegaList_succ_eq_step, omegaStepList_def]
    conv_lhs => rw [← List.take_append_drop i (omegaList k p)]
    rw [List.flatMap_append, List.append_assoc]
    congr 1
    rw [List.drop_eq_getElem_cons hi, List.flatMap_cons]
  have hlen_take : (((omegaList k p).take i).flatMap G).length = refineStart p k i := by
    rw [refineStart, List.length_flatMap]
    refine congrArg List.sum (List.map_congr_left fun y _ ↦ ?_)
    simp [G]
  have hlen_G : (G (omegaList k p)[i]).length = (omegaChildren (omegaList k p)[i].1).length := by
    simp [G]
  have hlt : refineStart p k i + r < (omegaList (k + 1) p).length := by
    rw [htake, List.length_append, List.length_append, hlen_take, hlen_G]; omega
  refine ⟨hlt, ?_⟩
  have hlt1 : refineStart p k i + r <
      (((omegaList k p).take i).flatMap G ++ G (omegaList k p)[i]).length := by
    rw [List.length_append, hlen_take, hlen_G]; omega
  have heq1 : (omegaList (k + 1) p)[refineStart p k i + r]'hlt =
      (((omegaList k p).take i).flatMap G ++ G (omegaList k p)[i])[refineStart p k i + r]'hlt1 := by
    have htmp : (((omegaList k p).take i).flatMap G ++ G (omegaList k p)[i] ++
        ((omegaList k p).drop (i + 1)).flatMap G)[refineStart p k i + r]'(by
          rw [← htake]; exact hlt) =
        (((omegaList k p).take i).flatMap G ++ G (omegaList k p)[i])[refineStart p k i + r]'hlt1 :=
      List.getElem_append_left hlt1
    calc (omegaList (k + 1) p)[refineStart p k i + r]'hlt
        = (((omegaList k p).take i).flatMap G ++ G (omegaList k p)[i] ++
            ((omegaList k p).drop (i + 1)).flatMap G)[refineStart p k i + r]'(by
              rw [← htake]; exact hlt) := by simp only [htake]
      _ = _ := htmp
  rw [heq1, List.getElem_append_right (by rw [hlen_take]; omega)]
  simp only [hlen_take, Nat.add_sub_cancel_left, G, List.getElem_map]

private lemma take_omegaList_succ_refineStart (p : Proto24) (k j : ℕ)
    (_hj : j ≤ (omegaList k p).length) :
    (omegaList (k + 1) p).take (refineStart p k j) =
      ((omegaList k p).take j).flatMap fun y ↦
        (omegaChildren y.1).map fun c ↦
          (c.1, y.2.1.mulPhi + c.2.1, y.2.2.mulPhi + c.2.2) := by
  let G := fun y : Proto24 × GoldenCoord × GoldenCoord ↦
    (omegaChildren y.1).map fun c ↦ (c.1, y.2.1.mulPhi + c.2.1, y.2.2.mulPhi + c.2.2)
  have hlen : (((omegaList k p).take j).flatMap G).length = refineStart p k j := by
    rw [refineStart, List.length_flatMap]
    refine congrArg List.sum (List.map_congr_left fun y _ ↦ ?_)
    simp [G]
  have hsplit : omegaList (k + 1) p =
      ((omegaList k p).take j).flatMap G ++ ((omegaList k p).drop j).flatMap G := by
    rw [omegaList_succ_eq_step, omegaStepList_def, ← List.flatMap_append, List.take_append_drop]
  rw [hsplit, List.take_left' hlen]

/-- Exact hierarchical matching of subdivision endpoints across levels `k` and `k + 1`. -/
theorem subdivPt_refineStart (p : Proto24) (k j : ℕ) (hj : j ≤ (omegaList k p).length) :
    subdivPt p (k + 1) (refineStart p k j) = subdivPt p k j := by
  rw [subdivPt, subdivPt, take_omegaList_succ_refineStart p k j hj, sum_map_flatMap_real]
  have hflat : (((omegaList k p).take j).map fun y ↦
      (((omegaChildren y.1).map fun c ↦
        (c.1, y.2.1.mulPhi + c.2.1, y.2.2.mulPhi + c.2.2)).map
        fun e ↦ fibArea (psiColor e.1)).sum).sum =
      (((omegaList k p).take j).map fun y ↦
        fibArea (psiColor y.1) * Real.goldenRatio ^ 2).sum := by
    refine congrArg List.sum (List.map_congr_left fun y _ ↦ ?_)
    rw [List.map_map]
    simpa [Function.comp_def] using omegaChildren_fibArea_sum y.1
  rw [hflat]
  have hmul : (((omegaList k p).take j).map fun y ↦
      fibArea (psiColor y.1) * Real.goldenRatio ^ 2).sum =
      (((omegaList k p).take j).map fun y ↦ fibArea (psiColor y.1)).sum *
        Real.goldenRatio ^ 2 := by
    clear hflat hj
    induction ((omegaList k p).take j) with
    | nil => simp
    | cons a as iha => simp only [List.map_cons, List.sum_cons, iha, add_mul]
  rw [hmul, show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
  have hne : Real.goldenRatio ^ 2 ≠ 0 := pow_ne_zero 2 Real.goldenRatio_pos.ne'
  rw [← mul_assoc (fibArea (psiColor p)), mul_div_mul_right _ _ hne]

/-- Every child interval `I^{k+1}_{refineStart p k i + r}` is contained in `I^k_i`. -/
theorem scaledInterval_refine_subset (p : Proto24) (k i r : ℕ)
    (hi : i < (omegaList k p).length) (hr : r < (omegaChildren (omegaList k p)[i].1).length) :
    scaledInterval p (k + 1) (refineStart p k i + r) ⊆ scaledInterval p k i := by
  have hlen1 : refineStart p k (i + 1) ≤ (omegaList (k + 1) p).length := by
    rw [← refineStart_length p k]
    exact refineStart_mono p k le_rfl hi
  have hlo : subdivPt p k i ≤ subdivPt p (k + 1) (refineStart p k i + r) := by
    rw [← subdivPt_refineStart p k i hi.le]
    exact subdivPt_mono p (k + 1) (by rw [refineStart_succ p k i hi] at hlen1; omega)
      (Nat.le_add_right _ _)
  have hhi : subdivPt p (k + 1) (refineStart p k i + r + 1) ≤ subdivPt p k (i + 1) := by
    rw [← subdivPt_refineStart p k (i + 1) hi]
    exact subdivPt_mono p (k + 1) hlen1 (by rw [refineStart_succ p k i hi]; omega)
  exact fun _ ht ↦ ⟨hlo.trans ht.1, ht.2.trans hhi⟩

/-- Every `t ∈ I^k_i` belongs to at least one child interval `I^{k+1}_{refineStart p k i + r}`. -/
theorem exists_refine_scaledInterval {p : Proto24} {k i : ℕ} (hi : i < (omegaList k p).length)
    {t : ℝ} (ht : t ∈ scaledInterval p k i) :
    ∃ r < (omegaChildren (omegaList k p)[i].1).length,
      t ∈ scaledInterval p (k + 1) (refineStart p k i + r) := by
  set m := (omegaChildren (omegaList k p)[i].1).length
  have hm_pos : 0 < m := List.length_pos_of_ne_nil (omegaChildren_nonempty _)
  have h0 : subdivPt p (k + 1) (refineStart p k i + 0) ≤ t := by
    simpa [subdivPt_refineStart p k i hi.le] using ht.1
  have hm : t ≤ subdivPt p (k + 1) (refineStart p k i + m) := by
    have hsucc : refineStart p k i + m = refineStart p k (i + 1) :=
      (refineStart_succ p k i hi).symm
    rw [hsucc, subdivPt_refineStart p k (i + 1) hi]
    exact ht.2
  obtain ⟨r, hr, htr⟩ := mem_Icc_exists_subinterval
    (fun j ↦ subdivPt p (k + 1) (refineStart p k i + j)) m t h0 hm hm_pos
  exact ⟨r, hr, by simpa [scaledInterval, Nat.add_assoc] using htr⟩

/-- Every child scaled tile `J^{k+1}_{refineStart p k i + r}` is geometrically contained in
`J^k_i`. -/
theorem scaledTileSupport_refine_subset (p : Proto24) (k i r : ℕ)
    (hi : i < (omegaList k p).length) (hr : r < (omegaChildren (omegaList k p)[i].1).length) :
    scaledTileSupport p (k + 1) (refineStart p k i + r)
        (omegaList_succ_getElem_refine p k i r hi hr).1 ⊆
      scaledTileSupport p k i hi := by
  obtain ⟨hlt, heq⟩ := omegaList_succ_getElem_refine p k i r hi hr
  have hsup : (tileOfEntry ((omegaList (k + 1) p)[refineStart p k i + r]'hlt)).support ⊆
      Real.goldenRatio • (tileOfEntry (omegaList k p)[i]).support := by
    have hqω : protoTile (omegaList k p)[i].1 ∈ omegaSub.protoset :=
      (mem_omegaSub_protoset_iff _).mpr ⟨_, rfl⟩
    simp only [tileOfEntry_def]
    rw [← omegaSub_factor, ← omegaSub.support_extend_of_translate hqω]
    intro w hw
    let c := (omegaChildren (omegaList k p)[i].1)[r]
    have hteq : (protoTile ((omegaList (k + 1) p)[refineStart p k i + r]'hlt).1).translate
          (pt2 ((omegaList (k + 1) p)[refineStart p k i + r]'hlt).2.1.toReal
            ((omegaList (k + 1) p)[refineStart p k i + r]'hlt).2.2.toReal) =
        ((protoTile c.1).translate (pt2 c.2.1.toReal c.2.2.toReal)).translate
          (omegaSub.factor • pt2 (omegaList k p)[i].2.1.toReal (omegaList k p)[i].2.2.toReal) := by
      rw [heq, EuclideanTile.translate_translate]
      congr 1
      simp only [c, GoldenCoord.toReal_add, GoldenCoord.toReal_mulPhi, omegaSub_factor, pt2_smul,
        pt2_add]
      ext a; fin_cases a <;> simp [add_comm, mul_comm]
    refine TilePatch.mem_support_iff.mpr ⟨_, ?_, hw⟩
    rw [omegaSub.extend_translate hqω, TilePatch.mem_translate_tiles_iff, hteq]
    exact ⟨_, (mem_omegaPatch_tiles_iff _ _).mpr ⟨c, List.getElem_mem hr, rfl⟩, rfl⟩
  intro z hz
  rw [scaledTileSupport_eq_smul, Set.mem_smul_set] at hz ⊢
  rcases hz with ⟨w, hw, rfl⟩
  rcases hsup hw with ⟨u, hu, rfl⟩
  refine ⟨u, hu, ?_⟩
  rw [smul_smul]
  congr 1
  rw [scaledFactor, scaledFactor, show k + 1 + 1 = (k + 1) + 1 by omega,
    pow_succ Real.goldenRatio (k + 1), mul_inv, mul_assoc,
    inv_mul_cancel₀ Real.goldenRatio_pos.ne', mul_one]

end Papers.arxiv_2406_05583
