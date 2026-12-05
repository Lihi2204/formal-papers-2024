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

public import PaperLib.Topology.PL.Interval
public import Papers.arxiv_2406_05583.Curve

/-!
# Approximating Polygons of the Fibonacci Space-Filling Curve

Formalization of `d_nth-approximant-of-F` (`main.tex:2970-3027`) and the neat center-polyline
visualization `figure_tesselation_quater_neat` (`main.tex:2751`, `2803-2830`) from
`arXiv:2406.05583v1` (*The Fibonacci Space-Filling Curve*), built directly on
`TauCeti.polygonalInterp` from `PaperLib/Topology/PL/Interval.lean`:
1. Tile center `tileCenter p k i` (`x(J^k_i)`) and membership in `J^k_i`.
2. Strictly monotone knots `approxKnot k` on `[0, 1]` and polygonal approximant
   `approxPolygon k := TauCeti.polygonalInterp (approxKnot k) (approxVertex k)` for `k ≥ 1`.
3. Continuity, piecewise linearity (`TauCeti.IsPLOn`), exact nodal center interpolation,
   segment union image, strict injectivity on `[0, 1]` ("simple curve"), and uniform convergence
   `dist (approxPolygon k t) (fibCurve t) ≤ 2 * √2 * φ^(-k)` on `[0, 1]`.
4. Scaled unnormalized center polyline `neatSupertileCurve k` for `figure_tesselation_quater_neat`.

## Main declarations

* `Papers.arxiv_2406_05583.tileCenter`, `tileCenter_mem_scaledTileSupport`,
  `tileCenter_eq_gridMid`.
* `Papers.arxiv_2406_05583.fibSqCount_ge_four`, `approxKnot`, `approxVertex`,
  `approxPolygon`, `approxKnot_strictMono`, `approxKnot_zero`, `approxKnot_last`.
* `Papers.arxiv_2406_05583.approxPolygon_vertex`, `approxPolygon_continuous`,
  `approxPolygon_isPL`, `approxPolygon_image_Icc`, `approxPolygon_injOn`,
  `approxPolygon_dist_fibCurve_le`.
* `Papers.arxiv_2406_05583.neatSupertileCurve`, `neatSupertileCurve_injOn`,
  `neatSupertileCurve_vertex`.

## Source correspondence

* `main.tex` (`arXiv:2406.05583v1`):
  - Neat center curve on `ω^k(A₁⁺)` (`main.tex:2751`, `2803-2830`, Figure
    `figure_tesselation_quater_neat`): `neatSupertileCurve`, `neatSupertileCurve_injOn`,
    `neatSupertileCurve_vertex`.
  - Definition `d_nth-approximant-of-F` (`main.tex:2970-3027`, Figures
    `Figure_Approximating_Polygons`, `figure_4th_approximating_polygon`): `tileCenter`,
    `approxPolygon`, `approxPolygon_vertex`, `approxPolygon_isPL`, `approxPolygon_image_Icc`,
    `approxPolygon_injOn`, `approxPolygon_dist_fibCurve_le`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2406_05583

open EuclideanGeometry Metric Set
open scoped Pointwise

/-! ### 1. Tile centers `x(J^k_i)` and grid-midpoint coordinates -/

/-- The geometric center `x(J^k_i)` of the `i`-th scaled tile in `φ^(-(k+1)) • ω^k(p)`. -/
noncomputable def tileCenter (p : Proto24) (k i : ℕ) (hi : i < (omegaList k p).length) :
    EuclideanSpace ℝ (Fin 2) :=
  let e := (omegaList k p)[i]
  let s := scaledFactor k
  pt2 (s * (e.2.1.toReal + (fibWidth2G (psiColor e.1)).toReal / 2))
    (s * (e.2.2.toReal + (fibHeight2G (psiColor e.1)).toReal / 2))

theorem tileCenter_def (p : Proto24) (k i : ℕ) (hi : i < (omegaList k p).length) :
    tileCenter p k i hi =
      let e := (omegaList k p)[i]
      let s := scaledFactor k
      pt2 (s * (e.2.1.toReal + (fibWidth2G (psiColor e.1)).toReal / 2))
        (s * (e.2.2.toReal + (fibHeight2G (psiColor e.1)).toReal / 2)) := by
  rfl

/-- Every tile center `x(J^k_i)` belongs to its scaled tile rectangle `J^k_i`. -/
theorem tileCenter_mem_scaledTileSupport (p : Proto24) (k i : ℕ)
    (hi : i < (omegaList k p).length) :
    tileCenter p k i hi ∈ scaledTileSupport p k i hi := by
  rw [tileCenter_def, scaledTileSupport_eq_boxSet, mem_boxSet_vec2_iff]
  have hs := scaledFactor_pos k
  have hw := fibWidth2_pos (psiColor (omegaList k p)[i].1)
  have hh := fibHeight2_pos (psiColor (omegaList k p)[i].1)
  simp only [pt2_apply_zero, pt2_apply_one]
  refine ⟨mul_le_mul_of_nonneg_left (by linarith) hs.le,
    mul_le_mul_of_nonneg_left (by linarith) hs.le,
    mul_le_mul_of_nonneg_left (by linarith) hs.le,
    mul_le_mul_of_nonneg_left (by linarith) hs.le⟩

/-- Midpoint `x`-coordinate of grid column `u` in `φ^(-(k+1)) • ω^k(p)`. -/
noncomputable def gridMidX (p : Proto24) (k u : ℕ) : ℝ :=
  let c1 := (fibLabel2EquivProd (psiColor p)).1
  scaledFactor k *
    ((((fibGridOffsets1 k c1).getD u 0).toReal +
      ((fibGridOffsets1 k c1).getD (u + 1) 0).toReal) / 2)

/-- Midpoint `y`-coordinate of grid row `v` in `φ^(-(k+1)) • ω^k(p)`. -/
noncomputable def gridMidY (p : Proto24) (k v : ℕ) : ℝ :=
  let c2 := (fibLabel2EquivProd (psiColor p)).2
  scaledFactor k *
    ((((fibGridOffsets1 k c2).getD v 0).toReal +
      ((fibGridOffsets1 k c2).getD (v + 1) 0).toReal) / 2)

private lemma gridOffsets1_strictMono (k : ℕ) (c : FibLabel1) {a b : ℕ}
    (hb : b < (fibGridOffsets1 k c).length) (hab : a < b) :
    ((fibGridOffsets1 k c)[a]'(hab.trans hb)).toReal < ((fibGridOffsets1 k c)[b]'hb).toReal := by
  simpa only [fibGridOffsets1_def] using
    fibGridOffsetsG_strictMono (fibWord1 k c) (by simpa only [fibGridOffsets1_def] using hb) hab

private lemma getD_eq_getElem {α : Type*} (l : List α) {i : ℕ} (hi : i < l.length) (d : α) :
    l.getD i d = l[i]'hi := by
  simp [List.getD_eq_getElem?_getD, hi]

private lemma gridMidX_strictMono (p : Proto24) (k : ℕ) {u₁ u₂ : ℕ}
    (hu₂ : u₂ < gridCols k (psiColor p)) (hlt : u₁ < u₂) :
    gridMidX p k u₁ < gridMidX p k u₂ := by
  set c1 := (fibLabel2EquivProd (psiColor p)).1
  have hu2_len : u₂ + 1 < (fibGridOffsets1 k c1).length := by
    rw [fibGridOffsets1_def, fibGridOffsetsG_length, ← gridCols_def]; omega
  have hu1_len : u₁ + 1 < (fibGridOffsets1 k c1).length := by omega
  have hu1_0 : u₁ < (fibGridOffsets1 k c1).length := by omega
  have hu2_0 : u₂ < (fibGridOffsets1 k c1).length := by omega
  dsimp only [gridMidX]
  rw [getD_eq_getElem _ hu1_0, getD_eq_getElem _ hu1_len,
    getD_eq_getElem _ hu2_0, getD_eq_getElem _ hu2_len]
  refine mul_lt_mul_of_pos_left ?_ (scaledFactor_pos k)
  have h1 : ((fibGridOffsets1 k c1)[u₁]'hu1_0).toReal <
      ((fibGridOffsets1 k c1)[u₂]'hu2_0).toReal := gridOffsets1_strictMono k c1 hu2_0 hlt
  have h2 : ((fibGridOffsets1 k c1)[u₁ + 1]'hu1_len).toReal ≤
      ((fibGridOffsets1 k c1)[u₂ + 1]'hu2_len).toReal := by
    have hle : u₁ + 1 ≤ u₂ := hlt
    have hlt' : u₁ + 1 < u₂ + 1 := by omega
    exact (gridOffsets1_strictMono k c1 hu2_len hlt').le
  linarith

private lemma gridMidY_strictMono (p : Proto24) (k : ℕ) {v₁ v₂ : ℕ}
    (hv₂ : v₂ < gridRows k (psiColor p)) (hlt : v₁ < v₂) :
    gridMidY p k v₁ < gridMidY p k v₂ := by
  set c2 := (fibLabel2EquivProd (psiColor p)).2
  have hv2_len : v₂ + 1 < (fibGridOffsets1 k c2).length := by
    rw [fibGridOffsets1_def, fibGridOffsetsG_length, ← gridRows_def]; omega
  have hv1_len : v₁ + 1 < (fibGridOffsets1 k c2).length := by omega
  have hv1_0 : v₁ < (fibGridOffsets1 k c2).length := by omega
  have hv2_0 : v₂ < (fibGridOffsets1 k c2).length := by omega
  dsimp only [gridMidY]
  rw [getD_eq_getElem _ hv1_0, getD_eq_getElem _ hv1_len,
    getD_eq_getElem _ hv2_0, getD_eq_getElem _ hv2_len]
  refine mul_lt_mul_of_pos_left ?_ (scaledFactor_pos k)
  have h1 : ((fibGridOffsets1 k c2)[v₁]'hv1_0).toReal <
      ((fibGridOffsets1 k c2)[v₂]'hv2_0).toReal := gridOffsets1_strictMono k c2 hv2_0 hlt
  have h2 : ((fibGridOffsets1 k c2)[v₁ + 1]'hv1_len).toReal ≤
      ((fibGridOffsets1 k c2)[v₂ + 1]'hv2_len).toReal := by
    have hlt' : v₁ + 1 < v₂ + 1 := by omega
    exact (gridOffsets1_strictMono k c2 hv2_len hlt').le
  linarith

private lemma boxSet_vec2_eq_bounds {a₀ a₁ b₀ b₁ c₀ c₁ d₀ d₁ : ℝ}
    (ha : a₀ ≤ b₀) (hc : a₁ ≤ b₁) (hb : c₀ ≤ d₀) (hd : c₁ ≤ d₁)
    (heq : boxSet (vec2 a₀ a₁) (vec2 b₀ b₁) = boxSet (vec2 c₀ c₁) (vec2 d₀ d₁)) :
    a₀ = c₀ ∧ b₀ = d₀ ∧ a₁ = c₁ ∧ b₁ = d₁ := by
  have hp1 : pt2 a₀ a₁ ∈ boxSet (vec2 c₀ c₁) (vec2 d₀ d₁) := by
    rw [← heq, mem_boxSet_vec2_iff, pt2_apply_zero, pt2_apply_one]; exact ⟨le_rfl, ha, le_rfl, hc⟩
  have hp2 : pt2 b₀ b₁ ∈ boxSet (vec2 c₀ c₁) (vec2 d₀ d₁) := by
    rw [← heq, mem_boxSet_vec2_iff, pt2_apply_zero, pt2_apply_one]; exact ⟨ha, le_rfl, hc, le_rfl⟩
  have hq1 : pt2 c₀ c₁ ∈ boxSet (vec2 a₀ a₁) (vec2 b₀ b₁) := by
    rw [heq, mem_boxSet_vec2_iff, pt2_apply_zero, pt2_apply_one]; exact ⟨le_rfl, hb, le_rfl, hd⟩
  have hq2 : pt2 d₀ d₁ ∈ boxSet (vec2 a₀ a₁) (vec2 b₀ b₁) := by
    rw [heq, mem_boxSet_vec2_iff, pt2_apply_zero, pt2_apply_one]; exact ⟨hb, le_rfl, hd, le_rfl⟩
  rw [mem_boxSet_vec2_iff, pt2_apply_zero, pt2_apply_one] at hp1 hp2 hq1 hq2
  exact ⟨le_antisymm hq1.1 hp1.1, le_antisymm hp2.2.1 hq2.2.1,
    le_antisymm hq1.2.2.1 hp1.2.2.1, le_antisymm hp2.2.2.2 hq2.2.2.2⟩

/-- Grid-midpoint characterization of `tileCenter p k i` (`(gridMidX, gridMidY)`). -/
theorem tileCenter_eq_gridMid (p : Proto24) (k i : ℕ) (hi : i < (omegaList k p).length) :
    let uv := (omegaGridList k p)[i]'((omegaGridList_length k p).symm ▸ hi)
    tileCenter p k i hi = pt2 (gridMidX p k uv.1) (gridMidY p k uv.2) := by
  dsimp only
  set e := (omegaList k p)[i]
  set s := scaledFactor k
  set c1 := (fibLabel2EquivProd (psiColor p)).1
  set c2 := (fibLabel2EquivProd (psiColor p)).2
  set u := ((omegaGridList k p)[i]'((omegaGridList_length k p).symm ▸ hi)).1
  set v := ((omegaGridList k p)[i]'((omegaGridList_length k p).symm ▸ hi)).2
  have hu_lt : u < (fibWord1 k c1).length := by
    rw [← gridCols_def]; exact omegaGridList_fst_lt k p hi
  have hv_lt : v < (fibWord1 k c2).length := by
    rw [← gridRows_def]; exact omegaGridList_snd_lt k p hi
  have hu0 : u < (fibGridOffsets1 k c1).length := by
    rw [fibGridOffsets1_def, fibGridOffsetsG_length]; omega
  have hu1 : u + 1 < (fibGridOffsets1 k c1).length := by
    rw [fibGridOffsets1_def, fibGridOffsetsG_length]; omega
  have hv0 : v < (fibGridOffsets1 k c2).length := by
    rw [fibGridOffsets1_def, fibGridOffsetsG_length]; omega
  have hv1 : v + 1 < (fibGridOffsets1 k c2).length := by
    rw [fibGridOffsets1_def, fibGridOffsetsG_length]; omega
  have hsup := tileOfEntry_support_grid k p hi
  rw [tileOfEntry_def, protoTile_translate_support] at hsup
  have hmono_x : ((fibGridOffsets1 k c1)[u]'hu0).toReal ≤
      ((fibGridOffsets1 k c1)[u + 1]'hu1).toReal :=
    (gridOffsets1_strictMono k c1 hu1 (Nat.lt_succ_self u)).le
  have hmono_y : ((fibGridOffsets1 k c2)[v]'hv0).toReal ≤
      ((fibGridOffsets1 k c2)[v + 1]'hv1).toReal :=
    (gridOffsets1_strictMono k c2 hv1 (Nat.lt_succ_self v)).le
  have hbd := boxSet_vec2_eq_bounds
    (by linarith [(fibWidth2_pos (psiColor e.1)).le])
    (by linarith [(fibHeight2_pos (psiColor e.1)).le]) hmono_x hmono_y hsup
  dsimp only [tileCenter, gridMidX, gridMidY]
  rw [getD_eq_getElem _ hu0, getD_eq_getElem _ hu1,
    getD_eq_getElem _ hv0, getD_eq_getElem _ hv1]
  congr 2
  · linarith [hbd.1, hbd.2.1]
  · linarith [hbd.2.2.1, hbd.2.2.2]

/-! ### 2. `k`-th approximating polygon (`d_nth-approximant-of-F`) -/

/-- For every `k ≥ 1`, `Nat.fib (k + 2) ^ 2 ≥ 4`. -/
theorem fibSqCount_ge_four {k : ℕ} (hk : 1 ≤ k) : 4 ≤ Nat.fib (k + 2) ^ 2 := by
  have hfib : 2 ≤ Nat.fib (k + 2) := by
    have hm : Nat.fib 3 ≤ Nat.fib (k + 2) := Nat.fib_mono (by omega)
    have hf3 : Nat.fib 3 = 2 := by decide
    omega
  nlinarith

private lemma fibSqCount_sub_add_two {k : ℕ} (hk : 1 ≤ k) :
    (Nat.fib (k + 2) ^ 2 - 2) + 2 = Nat.fib (k + 2) ^ 2 := by
  have h4 := fibSqCount_ge_four hk
  omega

/-- Strictly monotone parameter knots on `[0, 1]` for the `k`-th approximating polygon (`k ≥ 1`):
`s 0 = 0`, `s i = (subdivPt .A1p k i + subdivPt .A1p k (i + 1)) / 2` for `0 < i < F_{k+2}^2 - 1`,
and `s (F_{k+2}^2 - 1) = 1`. -/
noncomputable def approxKnot (k : ℕ) (_hk : 1 ≤ k) :
    Fin ((Nat.fib (k + 2) ^ 2 - 2) + 2) → ℝ := fun i ↦
  if i.1 = 0 then 0
  else if i.1 + 1 = Nat.fib (k + 2) ^ 2 then 1
  else (subdivPt .A1p k i.1 + subdivPt .A1p k (i.1 + 1)) / 2

/-- Vertex centers `x(J^k_i)` indexed by `Fin ((Nat.fib (k + 2) ^ 2 - 2) + 2)`. -/
noncomputable def approxVertex (k : ℕ) (hk : 1 ≤ k) :
    Fin ((Nat.fib (k + 2) ^ 2 - 2) + 2) → EuclideanSpace ℝ (Fin 2) := fun i ↦
  tileCenter .A1p k i.1
    (by rw [omegaList_length_A (p := .A1p) rfl k]; have h4 := fibSqCount_ge_four hk; omega)

/-- The `k`-th approximating polygon of `fibCurve` (`d_nth-approximant-of-F`, `main.tex:2972-2974`),
realized via `TauCeti.polygonalInterp`. -/
noncomputable def approxPolygon (k : ℕ) (hk : 1 ≤ k) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  TauCeti.polygonalInterp (approxKnot k hk) (approxVertex k hk) t

theorem approxKnot_zero (k : ℕ) (hk : 1 ≤ k) : approxKnot k hk 0 = 0 := by
  simp [approxKnot]

theorem approxKnot_last (k : ℕ) (hk : 1 ≤ k) :
    approxKnot k hk (Fin.last ((Nat.fib (k + 2) ^ 2 - 2) + 1)) = 1 := by
  have h4 := fibSqCount_ge_four hk
  simp only [approxKnot, Fin.val_last]
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]

private lemma approxKnot_mem_scaledInterval (k : ℕ) (hk : 1 ≤ k)
    (i : Fin ((Nat.fib (k + 2) ^ 2 - 2) + 2)) :
    approxKnot k hk i ∈ scaledInterval .A1p k i.1 := by
  have h4 := fibSqCount_ge_four hk
  have hlen : (omegaList k .A1p).length = Nat.fib (k + 2) ^ 2 :=
    omegaList_length_A (p := .A1p) rfl k
  have hi_lt : i.1 < (omegaList k .A1p).length := by rw [hlen]; omega
  rw [mem_scaledInterval_iff]
  simp only [approxKnot]
  split_ifs with h0 hlast
  · rw [h0, subdivPt_zero]
    exact ⟨le_rfl, subdivPt_nonneg .A1p k 1⟩
  · have hlast' : i.1 + 1 = (omegaList k .A1p).length := by rw [hlen, hlast]
    rw [hlast', subdivPt_length]
    exact ⟨subdivPt_le_one .A1p k i.1, le_rfl⟩
  · have hlt : subdivPt .A1p k i.1 < subdivPt .A1p k (i.1 + 1) :=
      subdivPt_strictMono .A1p k hi_lt (Nat.lt_succ_self i.1)
    exact ⟨by linarith, by linarith⟩

theorem approxKnot_strictMono (k : ℕ) (hk : 1 ≤ k) : StrictMono (approxKnot k hk) := by
  have h4 := fibSqCount_ge_four hk
  have hlen : (omegaList k .A1p).length = Nat.fib (k + 2) ^ 2 :=
    omegaList_length_A (p := .A1p) rfl k
  have hstep : ∀ j : Fin (Nat.fib (k + 2) ^ 2 - 2 + 1),
      approxKnot k hk j.castSucc < approxKnot k hk j.succ := by
    intro j
    have hj_lt : j.1 + 1 < Nat.fib (k + 2) ^ 2 := by omega
    have hj_mem := approxKnot_mem_scaledInterval k hk j.castSucc
    have hs_mem := approxKnot_mem_scaledInterval k hk j.succ
    rw [mem_scaledInterval_iff, Fin.val_castSucc] at hj_mem
    rw [mem_scaledInterval_iff, Fin.val_succ] at hs_mem
    by_cases hj0 : j.1 = 0
    · have h0 : approxKnot k hk j.castSucc = 0 := by simp [approxKnot, hj0]
      rw [h0]
      have hpos : 0 < subdivPt .A1p k 1 := by
        rw [← subdivPt_zero .A1p k]
        exact subdivPt_strictMono .A1p k (by rw [hlen]; omega) zero_lt_one
      have hs1 : subdivPt .A1p k 1 ≤ approxKnot k hk j.succ := by
        simpa [hj0] using hs_mem.1
      linarith
    · have hlt_mid : approxKnot k hk j.castSucc < subdivPt .A1p k (j.1 + 1) := by
        simp only [approxKnot, Fin.val_castSucc]
        rw [ite_eq_right hj0, ite_eq_right (show j.1 + 1 ≠ Nat.fib (k + 2) ^ 2 by omega)]
        have hlt := subdivPt_strictMono .A1p k (by rw [hlen]; omega) (Nat.lt_succ_self j.1)
        linarith
      by_cases hlast : (j.1 + 1) + 1 = Nat.fib (k + 2) ^ 2
      · have h1 : approxKnot k hk j.succ = 1 := by
          simp only [approxKnot, Fin.val_succ]
          rw [ite_eq_right (Nat.succ_ne_zero j.1), ite_eq_left hlast]
        rw [h1]
        have hle1 : subdivPt .A1p k (j.1 + 1) ≤ 1 := subdivPt_le_one .A1p k (j.1 + 1)
        linarith
      · have hlt2 : subdivPt .A1p k (j.1 + 1) < approxKnot k hk j.succ := by
          simp only [approxKnot, Fin.val_succ]
          rw [ite_eq_right (Nat.succ_ne_zero j.1), ite_eq_right hlast]
          have hlt := subdivPt_strictMono .A1p k (by rw [hlen]; omega)
            (Nat.lt_succ_self (j.1 + 1))
          linarith
        linarith
  exact Fin.strictMono_iff_lt_succ.mpr hstep

/-- `approxPolygon k hk` visits every tile center `x(J^k_i)` in exact traversal order. -/
theorem approxPolygon_vertex (k : ℕ) (hk : 1 ≤ k)
    (i : Fin ((Nat.fib (k + 2) ^ 2 - 2) + 2)) :
    approxPolygon k hk (approxKnot k hk i) = approxVertex k hk i :=
  TauCeti.polygonalInterp_node (approxKnot_strictMono k hk) (approxVertex k hk) i

/-- Every approximating polygon `approxPolygon k hk` is continuous on `ℝ`. -/
theorem approxPolygon_continuous (k : ℕ) (hk : 1 ≤ k) : Continuous (approxPolygon k hk) :=
  TauCeti.continuous_polygonalInterp (approxKnot_strictMono k hk) (approxVertex k hk)

/-- Every approximating polygon `approxPolygon k hk` is piecewise linear (`TauCeti.IsPLOn`)
on `[0, 1]`. -/
theorem approxPolygon_isPL (k : ℕ) (hk : 1 ≤ k) :
    TauCeti.IsPLOn (approxPolygon k hk) (Set.Icc 0 1) :=
  TauCeti.isPLOn_polygonalInterp (approxKnot_strictMono k hk) (approxVertex k hk) (Set.Icc 0 1)

/-- The image of `[0, 1]` under `approxPolygon k hk` is the exact polygonal union of line
segments connecting consecutive tile centers `x(J^k_i)` and `x(J^k_{i+1})`. -/
theorem approxPolygon_image_Icc (k : ℕ) (hk : 1 ≤ k) :
    approxPolygon k hk '' Set.Icc 0 1 =
      ⋃ i : Fin ((Nat.fib (k + 2) ^ 2 - 2) + 1),
        affineSegment ℝ (approxVertex k hk i.castSucc) (approxVertex k hk i.succ) := by
  have hs := approxKnot_strictMono k hk
  have hsub : Order.IsStrictIntervalSubdivision (approxKnot k hk) 0 1 :=
    Order.isStrictIntervalSubdivision_iff.mpr ⟨hs, approxKnot_zero k hk, approxKnot_last k hk⟩
  rw [← hsub.isIntervalSubdivision.iUnion_Icc_castSucc_succ (Nat.succ_pos _), Set.image_iUnion]
  exact Set.iUnion_congr fun i ↦ TauCeti.image_polygonalInterp_Icc hs (approxVertex k hk) i

private lemma affineSegment_axis_mem_eq {n : ℕ} (a b z : EuclideanSpace ℝ (Fin n)) (c : Fin n)
    (hz : z ∈ affineSegment ℝ a b) :
    (a c ≤ b c → z c ∈ Set.Icc (a c) (b c)) ∧
      (b c ≤ a c → z c ∈ Set.Icc (b c) (a c)) := by
  rcases hz with ⟨u, hu, rfl⟩
  simp only [AffineMap.lineMap_apply_module', PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
    smul_eq_mul]
  constructor <;> intro h
  · exact ⟨by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2]⟩
  · exact ⟨by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2]⟩

private lemma approxVertex_adj (k : ℕ) (hk : 1 ≤ k)
    (m : Fin ((Nat.fib (k + 2) ^ 2 - 2) + 1)) :
    let hi0 : m.1 < (omegaList k .A1p).length := by
      rw [omegaList_length_A (p := .A1p) rfl k]; have := fibSqCount_ge_four hk; omega
    let hi1 : m.1 + 1 < (omegaList k .A1p).length := by
      rw [omegaList_length_A (p := .A1p) rfl k]; have := fibSqCount_ge_four hk; omega
    let uv0 := (omegaGridList k .A1p)[m.1]'((omegaGridList_length k .A1p).symm ▸ hi0)
    let uv1 := (omegaGridList k .A1p)[m.1 + 1]'((omegaGridList_length k .A1p).symm ▸ hi1)
    GridAdj uv0 uv1 ∧
      approxVertex k hk m.castSucc = pt2 (gridMidX .A1p k uv0.1) (gridMidY .A1p k uv0.2) ∧
      approxVertex k hk m.succ = pt2 (gridMidX .A1p k uv1.1) (gridMidY .A1p k uv1.2) := by
  intro hi0 hi1 uv0 uv1
  refine ⟨manhattan_adj k .A1p m.1 hi1, ?_, ?_⟩
  · simpa [approxVertex, Fin.val_castSucc] using tileCenter_eq_gridMid .A1p k m.1 hi0
  · simpa [approxVertex, Fin.val_succ] using tileCenter_eq_gridMid .A1p k (m.1 + 1) hi1

private lemma approxVertex_inj (k : ℕ) (hk : 1 ≤ k) :
    Function.Injective (approxVertex k hk) := by
  intro a b hab
  have h4 := fibSqCount_ge_four hk
  have ha_lt : a.1 < (omegaList k .A1p).length := by
    rw [omegaList_length_A (p := .A1p) rfl k]; omega
  have hb_lt : b.1 < (omegaList k .A1p).length := by
    rw [omegaList_length_A (p := .A1p) rfl k]; omega
  rw [approxVertex, approxVertex, tileCenter_eq_gridMid .A1p k a.1 ha_lt,
    tileCenter_eq_gridMid .A1p k b.1 hb_lt] at hab
  have h0 : gridMidX .A1p k (gridCoord k .A1p ⟨a.1, ha_lt⟩).1.1 =
      gridMidX .A1p k (gridCoord k .A1p ⟨b.1, hb_lt⟩).1.1 := by
    simpa [gridCoord_fst] using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hab
  have h1 : gridMidY .A1p k (gridCoord k .A1p ⟨a.1, ha_lt⟩).2.1 =
      gridMidY .A1p k (gridCoord k .A1p ⟨b.1, hb_lt⟩).2.1 := by
    simpa [gridCoord_snd] using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hab
  have hu : (gridCoord k .A1p ⟨a.1, ha_lt⟩).1.1 = (gridCoord k .A1p ⟨b.1, hb_lt⟩).1.1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact absurd h0 (gridMidX_strictMono .A1p k (gridCoord k .A1p ⟨b.1, hb_lt⟩).1.2 hlt).ne
    · exact absurd h0.symm (gridMidX_strictMono .A1p k (gridCoord k .A1p ⟨a.1, ha_lt⟩).1.2 hlt).ne
  have hv : (gridCoord k .A1p ⟨a.1, ha_lt⟩).2.1 = (gridCoord k .A1p ⟨b.1, hb_lt⟩).2.1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact absurd h1 (gridMidY_strictMono .A1p k (gridCoord k .A1p ⟨b.1, hb_lt⟩).2.2 hlt).ne
    · exact absurd h1.symm (gridMidY_strictMono .A1p k (gridCoord k .A1p ⟨a.1, ha_lt⟩).2.2 hlt).ne
  have hgc : gridCoord k .A1p ⟨a.1, ha_lt⟩ = gridCoord k .A1p ⟨b.1, hb_lt⟩ :=
    Prod.ext (Fin.ext hu) (Fin.ext hv)
  have heq := (gridCoord_bijective k .A1p).1 hgc
  exact Fin.ext (congrArg (Fin.val : Fin (omegaList k .A1p).length → ℕ) heq)

private lemma gridMidX_lt_iff {p : Proto24} {k a b : ℕ}
    (ha : a < gridCols k (psiColor p)) (hb : b < gridCols k (psiColor p)) :
    gridMidX p k a < gridMidX p k b ↔ a < b := by
  refine ⟨fun h ↦ ?_, fun hab ↦ gridMidX_strictMono p k hb hab⟩
  by_contra hge
  rcases eq_or_lt_of_le (Nat.le_of_not_gt hge) with rfl | hlt
  · exact h.ne rfl
  · exact absurd h (not_lt_of_gt (gridMidX_strictMono p k ha hlt))

private lemma gridMidY_lt_iff {p : Proto24} {k a b : ℕ}
    (ha : a < gridRows k (psiColor p)) (hb : b < gridRows k (psiColor p)) :
    gridMidY p k a < gridMidY p k b ↔ a < b := by
  refine ⟨fun h ↦ ?_, fun hab ↦ gridMidY_strictMono p k hb hab⟩
  by_contra hge
  rcases eq_or_lt_of_le (Nat.le_of_not_gt hge) with rfl | hlt
  · exact h.ne rfl
  · exact absurd h (not_lt_of_gt (gridMidY_strictMono p k ha hlt))

private lemma gridMidX_inj {p : Proto24} {k a b : ℕ}
    (ha : a < gridCols k (psiColor p)) (hb : b < gridCols k (psiColor p))
    (h : gridMidX p k a = gridMidX p k b) : a = b := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact absurd h (gridMidX_strictMono p k hb hlt).ne
  · exact absurd h.symm (gridMidX_strictMono p k ha hlt).ne

private lemma gridMidY_inj {p : Proto24} {k a b : ℕ}
    (ha : a < gridRows k (psiColor p)) (hb : b < gridRows k (psiColor p))
    (h : gridMidY p k a = gridMidY p k b) : a = b := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact absurd h (gridMidY_strictMono p k hb hlt).ne
  · exact absurd h.symm (gridMidY_strictMono p k ha hlt).ne

private lemma approxVertex_eq_pt2 {k : ℕ} (hk : 1 ≤ k)
    (m : Fin ((Nat.fib (k + 2) ^ 2 - 2) + 2)) :
    let hi : m.1 < (omegaList k .A1p).length := by
      rw [omegaList_length_A (p := .A1p) rfl k]; have := fibSqCount_ge_four hk; omega
    let uv := (omegaGridList k .A1p)[m.1]'((omegaGridList_length k .A1p).symm ▸ hi)
    approxVertex k hk m = pt2 (gridMidX .A1p k uv.1) (gridMidY .A1p k uv.2) := by
  intro hi uv
  exact tileCenter_eq_gridMid .A1p k m.1 hi

private lemma pt2_mem_affineSegment_vert {x y z : EuclideanSpace ℝ (Fin 2)}
    {x₀ y₀ y₀' : ℝ} (hx : x = pt2 x₀ y₀) (hy : y = pt2 x₀ y₀') (hz : z ∈ affineSegment ℝ x y) :
    z 0 = x₀ ∧ ((y₀ ≤ y₀' → z 1 ∈ Set.Icc y₀ y₀') ∧ (y₀' ≤ y₀ → z 1 ∈ Set.Icc y₀' y₀)) := by
  rcases hz with ⟨u, hu, rfl⟩
  rw [hx, hy]
  simp only [AffineMap.lineMap_apply_module', PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
    smul_eq_mul, pt2_apply_zero, pt2_apply_one]
  refine ⟨by ring, ⟨fun _ ↦ ⟨by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2]⟩,
    fun _ ↦ ⟨by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2]⟩⟩⟩

private lemma pt2_mem_affineSegment_horz {x y z : EuclideanSpace ℝ (Fin 2)}
    {x₀ x₀' y₀ : ℝ} (hx : x = pt2 x₀ y₀) (hy : y = pt2 x₀' y₀) (hz : z ∈ affineSegment ℝ x y) :
    z 1 = y₀ ∧ ((x₀ ≤ x₀' → z 0 ∈ Set.Icc x₀ x₀') ∧ (x₀' ≤ x₀ → z 0 ∈ Set.Icc x₀' x₀)) := by
  rcases hz with ⟨u, hu, rfl⟩
  rw [hx, hy]
  simp only [AffineMap.lineMap_apply_module', PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
    smul_eq_mul, pt2_apply_zero, pt2_apply_one]
  refine ⟨by ring, ⟨fun _ ↦ ⟨by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2]⟩,
    fun _ ↦ ⟨by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2]⟩⟩⟩

private lemma open_inter_closed_disjoint_1d {f : ℕ → ℝ} {a₁ a₂ b₁ b₂ : ℕ}
    (hf : StrictMono f) {r : ℝ}
    (ha_adj : a₁ + 1 = a₂ ∨ a₂ + 1 = a₁) (hb_adj : b₁ + 1 = b₂ ∨ b₂ + 1 = b₁)
    (hdisj : ¬ ((a₁ = b₁ ∧ a₂ = b₂) ∨ (a₁ = b₂ ∧ a₂ = b₁)))
    (hr1 : (f a₁ ≤ f a₂ → r ∈ Set.Icc (f a₁) (f a₂)) ∧
      (f a₂ ≤ f a₁ → r ∈ Set.Icc (f a₂) (f a₁)))
    (hr2 : (f b₁ ≤ f b₂ → r ∈ Set.Icc (f b₁) (f b₂)) ∧
      (f b₂ ≤ f b₁ → r ∈ Set.Icc (f b₂) (f b₁))) :
    r = f a₁ ∨ r = f a₂ := by
  let lo₁ := min a₁ a₂; let hi₁ := max a₁ a₂
  let lo₂ := min b₁ b₂; let hi₂ := max b₁ b₂
  have h1_succ : hi₁ = lo₁ + 1 := by omega
  have h2_succ : hi₂ = lo₂ + 1 := by omega
  have hne : lo₁ ≠ lo₂ := by
    intro h
    have hhi : hi₁ = hi₂ := by omega
    apply hdisj
    rcases ha_adj with h1 | h1 <;> rcases hb_adj with h2 | h2 <;> omega
  have hI1 : r ∈ Set.Icc (f lo₁) (f hi₁) := by
    rcases ha_adj with h1 | h1
    · have ha : a₁ ≤ a₂ := by omega
      simp only [lo₁, hi₁, min_eq_left ha, max_eq_right ha]
      exact hr1.1 (hf.monotone ha)
    · have ha : a₂ ≤ a₁ := by omega
      simp only [lo₁, hi₁, min_eq_right ha, max_eq_left ha]
      exact hr1.2 (hf.monotone ha)
  have hI2 : r ∈ Set.Icc (f lo₂) (f hi₂) := by
    rcases hb_adj with h2 | h2
    · have hb : b₁ ≤ b₂ := by omega
      simp only [lo₂, hi₂, min_eq_left hb, max_eq_right hb]
      exact hr2.1 (hf.monotone hb)
    · have hb : b₂ ≤ b₁ := by omega
      simp only [lo₂, hi₂, min_eq_right hb, max_eq_left hb]
      exact hr2.2 (hf.monotone hb)
  have h_end : r = f lo₁ ∨ r = f hi₁ := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : hi₁ ≤ lo₂ := by omega
      have hfle : f hi₁ ≤ f lo₂ := hf.monotone hle
      have hge : f hi₁ ≤ r := hfle.trans hI2.1
      exact Or.inr (le_antisymm hI1.2 hge)
    · have hle : hi₂ ≤ lo₁ := by omega
      have hfle : f hi₂ ≤ f lo₁ := hf.monotone hle
      have hrle : r ≤ f lo₁ := hI2.2.trans hfle
      exact Or.inl (le_antisymm hrle hI1.1)
  rcases h_end with h | h
  · rcases ha_adj with ha | ha
    · left; have hmin : lo₁ = a₁ := min_eq_left (by omega); rwa [← hmin]
    · right; have hmin : lo₁ = a₂ := min_eq_right (by omega); rwa [← hmin]
  · rcases ha_adj with ha | ha
    · right; have hmax : hi₁ = a₂ := max_eq_right (by omega); rwa [← hmax]
    · left; have hmax : hi₁ = a₁ := max_eq_left (by omega); rwa [← hmax]

private lemma grid_seg_inter_endpoints {fx fy : ℕ → ℝ} (hfx : StrictMono fx) (hfy : StrictMono fy)
    {p₁ q₁ p₂ q₂ : ℕ × ℕ} {z : EuclideanSpace ℝ (Fin 2)}
    (ha₁ : GridAdj p₁ q₁) (ha₂ : GridAdj p₂ q₂)
    (hne : ¬ ((p₁ = p₂ ∧ q₁ = q₂) ∨ (p₁ = q₂ ∧ q₁ = p₂)))
    (hz1 : z ∈ affineSegment ℝ (pt2 (fx p₁.1) (fy p₁.2)) (pt2 (fx q₁.1) (fy q₁.2)))
    (hz2 : z ∈ affineSegment ℝ (pt2 (fx p₂.1) (fy p₂.2)) (pt2 (fx q₂.1) (fy q₂.2))) :
    z = pt2 (fx p₁.1) (fy p₁.2) ∨ z = pt2 (fx q₁.1) (fy q₁.2) ∨
      z = pt2 (fx p₂.1) (fy p₂.2) ∨ z = pt2 (fx q₂.1) (fy q₂.2) := by
  rw [gridAdj_iff] at ha₁ ha₂
  rcases ha₁ with ⟨hux1, hy1⟩ | ⟨hvy1, hx1⟩ <;> rcases ha₂ with ⟨hux2, hy2⟩ | ⟨hvy2, hx2⟩
  · have h1 := pt2_mem_affineSegment_vert rfl (congrArg (fun u ↦ pt2 (fx u) (fy q₁.2)) hux1.symm)
      hz1
    have h2 := pt2_mem_affineSegment_vert rfl (congrArg (fun u ↦ pt2 (fx u) (fy q₂.2)) hux2.symm)
      hz2
    have hux : p₁.1 = p₂.1 := hfx.injective (h1.1.symm.trans h2.1)
    have hdisj : ¬ ((p₁.2 = p₂.2 ∧ q₁.2 = q₂.2) ∨ (p₁.2 = q₂.2 ∧ q₁.2 = p₂.2)) := by
      rintro (⟨e1, e2⟩ | ⟨e1, e2⟩)
      · exact hne (Or.inl ⟨Prod.ext hux e1, Prod.ext (hux1.symm.trans (hux.trans hux2)) e2⟩)
      · exact hne (Or.inr ⟨Prod.ext (hux.trans hux2) e1, Prod.ext (hux1.symm.trans hux) e2⟩)
    rcases open_inter_closed_disjoint_1d hfy hy1 hy2 hdisj h1.2 h2.2 with hyz | hyz
    · left; ext c; fin_cases c <;> simp [h1.1, hyz]
    · right; left; rw [← hux1]; ext c; fin_cases c <;> simp [h1.1, hyz]
  · have h1 := pt2_mem_affineSegment_vert rfl (congrArg (fun u ↦ pt2 (fx u) (fy q₁.2)) hux1.symm)
      hz1
    have h2 := pt2_mem_affineSegment_horz rfl (congrArg (fun v ↦ pt2 (fx q₂.1) (fy v)) hvy2.symm)
      hz2
    have hmem : p₂.2 = p₁.2 ∨ p₂.2 = q₁.2 := by
      have hz_y : fy p₂.2 = z 1 := h2.1.symm
      rcases hy1 with hsucc | hsucc
      · have hb := h1.2.1 (hfy.monotone (by omega))
        rw [← hz_y] at hb
        have a1 : p₁.2 ≤ p₂.2 := hfy.le_iff_le.mp hb.1
        have a2 : p₂.2 ≤ q₁.2 := hfy.le_iff_le.mp hb.2
        omega
      · have hb := h1.2.2 (hfy.monotone (by omega))
        rw [← hz_y] at hb
        have a1 : q₁.2 ≤ p₂.2 := hfy.le_iff_le.mp hb.1
        have a2 : p₂.2 ≤ p₁.2 := hfy.le_iff_le.mp hb.2
        omega
    rcases hmem with hv | hv
    · left; ext c; fin_cases c <;> simp [h1.1, h2.1, hv]
    · right; left; rw [← hux1]; ext c; fin_cases c <;> simp [h1.1, h2.1, hv]
  · have h1 := pt2_mem_affineSegment_horz rfl (congrArg (fun v ↦ pt2 (fx q₁.1) (fy v)) hvy1.symm)
      hz1
    have h2 := pt2_mem_affineSegment_vert rfl (congrArg (fun u ↦ pt2 (fx u) (fy q₂.2)) hux2.symm)
      hz2
    have hmem : p₁.2 = p₂.2 ∨ p₁.2 = q₂.2 := by
      have hz_y : fy p₁.2 = z 1 := h1.1.symm
      rcases hy2 with hsucc | hsucc
      · have hb := h2.2.1 (hfy.monotone (by omega))
        rw [← hz_y] at hb
        have a1 : p₂.2 ≤ p₁.2 := hfy.le_iff_le.mp hb.1
        have a2 : p₁.2 ≤ q₂.2 := hfy.le_iff_le.mp hb.2
        omega
      · have hb := h2.2.2 (hfy.monotone (by omega))
        rw [← hz_y] at hb
        have a1 : q₂.2 ≤ p₁.2 := hfy.le_iff_le.mp hb.1
        have a2 : p₁.2 ≤ p₂.2 := hfy.le_iff_le.mp hb.2
        omega
    rcases hmem with hv | hv
    · right; right; left; ext c; fin_cases c <;> simp [h1.1, h2.1, hv]
    · right; right; right; rw [← hux2]; ext c; fin_cases c <;> simp [h1.1, h2.1, hv]
  · have h1 := pt2_mem_affineSegment_horz rfl (congrArg (fun v ↦ pt2 (fx q₁.1) (fy v)) hvy1.symm)
      hz1
    have h2 := pt2_mem_affineSegment_horz rfl (congrArg (fun v ↦ pt2 (fx q₂.1) (fy v)) hvy2.symm)
      hz2
    have hvy : p₁.2 = p₂.2 := hfy.injective (h1.1.symm.trans h2.1)
    have hdisj : ¬ ((p₁.1 = p₂.1 ∧ q₁.1 = q₂.1) ∨ (p₁.1 = q₂.1 ∧ q₁.1 = p₂.1)) := by
      rintro (⟨e1, e2⟩ | ⟨e1, e2⟩)
      · exact hne (Or.inl ⟨Prod.ext e1 hvy, Prod.ext e2 (hvy1.symm.trans (hvy.trans hvy2))⟩)
      · exact hne (Or.inr ⟨Prod.ext e1 (hvy.trans hvy2), Prod.ext e2 (hvy1.symm.trans hvy)⟩)
    rcases open_inter_closed_disjoint_1d hfx hx1 hx2 hdisj h1.2 h2.2 with hxz | hxz
    · left; ext c; fin_cases c <;> simp [h1.1, hxz]
    · right; left; rw [← hvy1]; ext c; fin_cases c <;> simp [h1.1, hxz]

private lemma grid_seg_mem_vertex_iff {fx fy : ℕ → ℝ} (hfx : StrictMono fx) (hfy : StrictMono fy)
    {p q r : ℕ × ℕ} (ha : GridAdj p q)
    (hr : pt2 (fx r.1) (fy r.2) ∈ affineSegment ℝ (pt2 (fx p.1) (fy p.2)) (pt2 (fx q.1) (fy q.2))) :
    r = p ∨ r = q := by
  rw [gridAdj_iff] at ha
  rcases ha with ⟨hux, hy⟩ | ⟨hvy, hx⟩
  · have h := pt2_mem_affineSegment_vert rfl (congrArg (fun u ↦ pt2 (fx u) (fy q.2)) hux.symm) hr
    have hr1 : r.1 = p.1 := hfx.injective (by simpa [pt2_apply_zero] using h.1)
    have hr2 : r.2 = p.2 ∨ r.2 = q.2 := by
      rcases hy with hsucc | hsucc
      · have hb := h.2.1 (hfy.monotone (by omega))
        simp only [pt2_apply_one] at hb
        have a1 : p.2 ≤ r.2 := hfy.le_iff_le.mp hb.1
        have a2 : r.2 ≤ q.2 := hfy.le_iff_le.mp hb.2
        omega
      · have hb := h.2.2 (hfy.monotone (by omega))
        simp only [pt2_apply_one] at hb
        have a1 : q.2 ≤ r.2 := hfy.le_iff_le.mp hb.1
        have a2 : r.2 ≤ p.2 := hfy.le_iff_le.mp hb.2
        omega
    rcases hr2 with hr2 | hr2
    · left; exact Prod.ext hr1 hr2
    · right; exact Prod.ext (hr1.trans hux) hr2
  · have h := pt2_mem_affineSegment_horz rfl (congrArg (fun v ↦ pt2 (fx q.1) (fy v)) hvy.symm) hr
    have hr2 : r.2 = p.2 := hfy.injective (by simpa [pt2_apply_one] using h.1)
    have hr1 : r.1 = p.1 ∨ r.1 = q.1 := by
      rcases hx with hsucc | hsucc
      · have hb := h.2.1 (hfx.monotone (by omega))
        simp only [pt2_apply_zero] at hb
        have a1 : p.1 ≤ r.1 := hfx.le_iff_le.mp hb.1
        have a2 : r.1 ≤ q.1 := hfx.le_iff_le.mp hb.2
        omega
      · have hb := h.2.2 (hfx.monotone (by omega))
        simp only [pt2_apply_zero] at hb
        have a1 : q.1 ≤ r.1 := hfx.le_iff_le.mp hb.1
        have a2 : r.1 ≤ p.1 := hfx.le_iff_le.mp hb.2
        omega
    rcases hr1 with hr1 | hr1
    · left; exact Prod.ext hr1 hr2
    · right; exact Prod.ext hr1 (hr2.trans hvy)

private lemma seg_inter_eq_vertex_of_lt {k : ℕ} (hk : 1 ≤ k)
    {m₁ m₂ : Fin ((Nat.fib (k + 2) ^ 2 - 2) + 1)} (hm : m₁ < m₂)
    {z : EuclideanSpace ℝ (Fin 2)}
    (hz1 : z ∈ affineSegment ℝ (approxVertex k hk m₁.castSucc) (approxVertex k hk m₁.succ))
    (hz2 : z ∈ affineSegment ℝ (approxVertex k hk m₂.castSucc) (approxVertex k hk m₂.succ)) :
    z = approxVertex k hk m₁.succ ∧ m₂.1 = m₁.1 + 1 := by
  have h4 := fibSqCount_ge_four hk
  have hadj1 := approxVertex_adj k hk m₁
  have hadj2 := approxVertex_adj k hk m₂
  have hm1_0 : m₁.1 < (omegaList k .A1p).length := by
    rw [omegaList_length_A (p := .A1p) rfl k]; omega
  have hm1_1 : m₁.1 + 1 < (omegaList k .A1p).length := by
    rw [omegaList_length_A (p := .A1p) rfl k]; omega
  have hm2_0 : m₂.1 < (omegaList k .A1p).length := by
    rw [omegaList_length_A (p := .A1p) rfl k]; omega
  have hm2_1 : m₂.1 + 1 < (omegaList k .A1p).length := by
    rw [omegaList_length_A (p := .A1p) rfl k]; omega
  set uv1 := (omegaGridList k .A1p)[m₁.1]'((omegaGridList_length k .A1p).symm ▸ hm1_0)
  set uv1' := (omegaGridList k .A1p)[m₁.1 + 1]'((omegaGridList_length k .A1p).symm ▸ hm1_1)
  set uv2 := (omegaGridList k .A1p)[m₂.1]'((omegaGridList_length k .A1p).symm ▸ hm2_0)
  set uv2' := (omegaGridList k .A1p)[m₂.1 + 1]'((omegaGridList_length k .A1p).symm ▸ hm2_1)
  have hu1_lt : uv1.1 < gridCols k (psiColor .A1p) := omegaGridList_fst_lt k .A1p hm1_0
  have hv1_lt : uv1.2 < gridRows k (psiColor .A1p) := omegaGridList_snd_lt k .A1p hm1_0
  have hu1'_lt : uv1'.1 < gridCols k (psiColor .A1p) := omegaGridList_fst_lt k .A1p hm1_1
  have hv1'_lt : uv1'.2 < gridRows k (psiColor .A1p) := omegaGridList_snd_lt k .A1p hm1_1
  have hu2_lt : uv2.1 < gridCols k (psiColor .A1p) := omegaGridList_fst_lt k .A1p hm2_0
  have hv2_lt : uv2.2 < gridRows k (psiColor .A1p) := omegaGridList_snd_lt k .A1p hm2_0
  have hu2'_lt : uv2'.1 < gridCols k (psiColor .A1p) := omegaGridList_fst_lt k .A1p hm2_1
  have hv2'_lt : uv2'.2 < gridRows k (psiColor .A1p) := omegaGridList_snd_lt k .A1p hm2_1
  have hcell_inj : ∀ {a b : ℕ} (ha : a < (omegaList k .A1p).length)
      (hb : b < (omegaList k .A1p).length),
      ((omegaGridList k .A1p)[a]'((omegaGridList_length k .A1p).symm ▸ ha)) =
        ((omegaGridList k .A1p)[b]'((omegaGridList_length k .A1p).symm ▸ hb)) → a = b := by
    intro a b ha hb heq
    have hgc : gridCoord k .A1p ⟨a, ha⟩ = gridCoord k .A1p ⟨b, hb⟩ :=
      Prod.ext
        (Fin.ext (by rw [gridCoord_fst, gridCoord_fst, heq]))
        (Fin.ext (by rw [gridCoord_snd, gridCoord_snd, heq]))
    exact congrArg Fin.val ((gridCoord_bijective k .A1p).1 hgc)
  have hm_lt : m₁.1 < m₂.1 := Fin.lt_def.mp hm
  have hdisj : ¬ ((uv1 = uv2 ∧ uv1' = uv2') ∨ (uv1 = uv2' ∧ uv1' = uv2)) := by
    rintro (⟨e1, _⟩ | ⟨e1, e2⟩)
    · exact hm_lt.ne (hcell_inj hm1_0 hm2_0 e1)
    · have a1 := hcell_inj hm1_0 hm2_1 e1
      have a2 := hcell_inj hm1_1 hm2_0 e2
      omega
  let nX := gridCols k (psiColor .A1p)
  let nY := gridRows k (psiColor .A1p)
  let fx : ℕ → ℝ := fun u ↦
    if h : u < nX then gridMidX .A1p k u else gridMidX .A1p k (nX - 1) + (u - (nX - 1) : ℕ)
  let fy : ℕ → ℝ := fun v ↦
    if h : v < nY then gridMidY .A1p k v else gridMidY .A1p k (nY - 1) + (v - (nY - 1) : ℕ)
  have hnX : 0 < nX := gridCols_pos k _
  have hnY : 0 < nY := gridRows_pos k _
  have hfx : StrictMono fx := by
    intro a b hab
    by_cases ha : a < nX <;> by_cases hb : b < nX
    · simpa only [fx, ha, hb, ↓reduceDIte] using gridMidX_strictMono .A1p k hb hab
    · simp only [fx, ha, hb, ↓reduceDIte]
      have h1 : gridMidX .A1p k a ≤ gridMidX .A1p k (nX - 1) := by
        rcases eq_or_lt_of_le (show a ≤ nX - 1 by omega) with rfl | hlt
        · exact le_rfl
        · exact (gridMidX_strictMono .A1p k (by omega) hlt).le
      have h2 : (0 : ℝ) < ((b - (nX - 1) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < b - (nX - 1))
      linarith
    · omega
    · simp only [fx, ha, hb, ↓reduceDIte]
      have hlt : ((a - (nX - 1) : ℕ) : ℝ) < ((b - (nX - 1) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : a - (nX - 1) < b - (nX - 1))
      linarith
  have hfy : StrictMono fy := by
    intro a b hab
    by_cases ha : a < nY <;> by_cases hb : b < nY
    · simpa only [fy, ha, hb, ↓reduceDIte] using gridMidY_strictMono .A1p k hb hab
    · simp only [fy, ha, hb, ↓reduceDIte]
      have h1 : gridMidY .A1p k a ≤ gridMidY .A1p k (nY - 1) := by
        rcases eq_or_lt_of_le (show a ≤ nY - 1 by omega) with rfl | hlt
        · exact le_rfl
        · exact (gridMidY_strictMono .A1p k (by omega) hlt).le
      have h2 : (0 : ℝ) < ((b - (nY - 1) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < b - (nY - 1))
      linarith
    · omega
    · simp only [fy, ha, hb, ↓reduceDIte]
      have hlt : ((a - (nY - 1) : ℕ) : ℝ) < ((b - (nY - 1) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : a - (nY - 1) < b - (nY - 1))
      linarith
  have hfx_eq : ∀ {u}, u < nX → fx u = gridMidX .A1p k u := fun hu ↦ by
    dsimp only [fx]; split_ifs; rfl
  have hfy_eq : ∀ {v}, v < nY → fy v = gridMidY .A1p k v := fun hv ↦ by
    dsimp only [fy]; split_ifs; rfl
  have hpt1 : approxVertex k hk m₁.castSucc = pt2 (fx uv1.1) (fy uv1.2) := by
    rw [hadj1.2.1, hfx_eq hu1_lt, hfy_eq hv1_lt]
  have hpt1' : approxVertex k hk m₁.succ = pt2 (fx uv1'.1) (fy uv1'.2) := by
    rw [hadj1.2.2, hfx_eq hu1'_lt, hfy_eq hv1'_lt]
  have hpt2 : approxVertex k hk m₂.castSucc = pt2 (fx uv2.1) (fy uv2.2) := by
    rw [hadj2.2.1, hfx_eq hu2_lt, hfy_eq hv2_lt]
  have hpt2' : approxVertex k hk m₂.succ = pt2 (fx uv2'.1) (fy uv2'.2) := by
    rw [hadj2.2.2, hfx_eq hu2'_lt, hfy_eq hv2'_lt]
  have hz1' := hz1; rw [hpt1, hpt1'] at hz1'
  have hz2' := hz2; rw [hpt2, hpt2'] at hz2'
  have hseg_end_iff : ∀ (m : Fin ((Nat.fib (k + 2) ^ 2 - 2) + 1)) (v : _),
      v ∈ affineSegment ℝ (approxVertex k hk m.castSucc) (approxVertex k hk m.succ) →
      ∀ j : Fin ((Nat.fib (k + 2) ^ 2 - 2) + 2),
      v = approxVertex k hk j → j = m.castSucc ∨ j = m.succ := by
    intro m v hv j hj
    rw [hj] at hv
    have hadjm := approxVertex_adj k hk m
    have hm0 : m.1 < (omegaList k .A1p).length := by
      rw [omegaList_length_A (p := .A1p) rfl k]; omega
    have hm1 : m.1 + 1 < (omegaList k .A1p).length := by
      rw [omegaList_length_A (p := .A1p) rfl k]; omega
    have hj0 : j.1 < (omegaList k .A1p).length := by
      rw [omegaList_length_A (p := .A1p) rfl k]; omega
    have hj_pt := approxVertex_eq_pt2 hk j
    set c0 := (omegaGridList k .A1p)[m.1]'((omegaGridList_length k .A1p).symm ▸ hm0)
    set c1 := (omegaGridList k .A1p)[m.1 + 1]'((omegaGridList_length k .A1p).symm ▸ hm1)
    set cj := (omegaGridList k .A1p)[j.1]'((omegaGridList_length k .A1p).symm ▸ hj0)
    have hcj1 : cj.1 < nX := omegaGridList_fst_lt k .A1p hj0
    have hcj2 : cj.2 < nY := omegaGridList_snd_lt k .A1p hj0
    have hc01 : c0.1 < nX := omegaGridList_fst_lt k .A1p hm0
    have hc02 : c0.2 < nY := omegaGridList_snd_lt k .A1p hm0
    have hc11 : c1.1 < nX := omegaGridList_fst_lt k .A1p hm1
    have hc12 : c1.2 < nY := omegaGridList_snd_lt k .A1p hm1
    have hp0 : approxVertex k hk m.castSucc = pt2 (fx c0.1) (fy c0.2) := by
      rw [hadjm.2.1, hfx_eq hc01, hfy_eq hc02]
    have hp1 : approxVertex k hk m.succ = pt2 (fx c1.1) (fy c1.2) := by
      rw [hadjm.2.2, hfx_eq hc11, hfy_eq hc12]
    have hpj : approxVertex k hk j = pt2 (fx cj.1) (fy cj.2) := by
      rw [hj_pt, hfx_eq hcj1, hfy_eq hcj2]
    rw [hpj, hp0, hp1] at hv
    rcases grid_seg_mem_vertex_iff hfx hfy hadjm.1 hv with h | h
    · left; exact Fin.ext (hcell_inj hm0 hj0 h.symm).symm
    · right; exact Fin.ext (hcell_inj hm1 hj0 h.symm).symm
  have hz_is_end : z = approxVertex k hk m₁.castSucc ∨ z = approxVertex k hk m₁.succ ∨
      z = approxVertex k hk m₂.castSucc ∨ z = approxVertex k hk m₂.succ := by
    rcases grid_seg_inter_endpoints hfx hfy hadj1.1 hadj2.1 hdisj hz1' hz2' with h | h | h | h
    · exact Or.inl (h.trans hpt1.symm)
    · exact Or.inr (Or.inl (h.trans hpt1'.symm))
    · exact Or.inr (Or.inr (Or.inl (h.trans hpt2.symm)))
    · exact Or.inr (Or.inr (Or.inr (h.trans hpt2'.symm)))
  rcases hz_is_end with h | h | h | h
  · have h2 := hseg_end_iff m₂ z hz2 m₁.castSucc h
    rcases h2 with heq | heq <;> exfalso <;> have hve := congrArg Fin.val heq <;>
      simp only [Fin.val_castSucc, Fin.val_succ] at hve <;> omega
  · have h2 := hseg_end_iff m₂ z hz2 m₁.succ h
    rcases h2 with heq | heq
    · have hve := congrArg Fin.val heq
      simp only [Fin.val_succ, Fin.val_castSucc] at hve
      exact ⟨h, hve.symm⟩
    · have hve := congrArg Fin.val heq
      simp only [Fin.val_succ] at hve
      omega
  · have h1 := hseg_end_iff m₁ z hz1 m₂.castSucc h
    rcases h1 with heq | heq
    · have hve := congrArg Fin.val heq
      simp only [Fin.val_castSucc] at hve
      omega
    · have hve := congrArg Fin.val heq
      simp only [Fin.val_castSucc, Fin.val_succ] at hve
      exact ⟨h.trans (congrArg (approxVertex k hk) heq), hve⟩
  · have h1 := hseg_end_iff m₁ z hz1 m₂.succ h
    rcases h1 with heq | heq <;> exfalso <;> have hve := congrArg Fin.val heq <;>
      simp only [Fin.val_castSucc, Fin.val_succ] at hve <;> omega

private lemma secantAffineMap_inj {N : ℕ} {s : Fin (N + 2) → ℝ} (hs : StrictMono s)
    {v : Fin (N + 2) → EuclideanSpace ℝ (Fin 2)} (hv : Function.Injective v) (k : Fin (N + 1)) :
    Function.Injective (TauCeti.secantAffineMap s v k) := by
  intro t₁ t₂ heq
  simp only [TauCeti.secantAffineMap_apply] at heq
  have hdiff : ((s k.succ - s k.castSucc)⁻¹ * (t₁ - t₂)) • (v k.succ - v k.castSucc) = 0 := by
    have hsub := sub_eq_zero.mpr heq
    have hid : (v k.castSucc + ((s k.succ - s k.castSucc)⁻¹ * (t₁ - s k.castSucc)) •
          (v k.succ - v k.castSucc)) -
        (v k.castSucc + ((s k.succ - s k.castSucc)⁻¹ * (t₂ - s k.castSucc)) •
          (v k.succ - v k.castSucc)) =
        ((s k.succ - s k.castSucc)⁻¹ * (t₁ - t₂)) • (v k.succ - v k.castSucc) := by
      rw [add_sub_add_left_eq_sub, ← sub_smul]
      congr 1; ring
    rwa [hid] at hsub
  rcases smul_eq_zero.mp hdiff with ht | hdv
  · rcases mul_eq_zero.mp ht with hinv | hsub
    · exact absurd hinv (inv_ne_zero (sub_ne_zero.mpr (hs k.castSucc_lt_succ).ne'))
    · exact sub_eq_zero.mp hsub
  · have hveq := congrArg Fin.val (hv (sub_eq_zero.mp hdv))
    simp only [Fin.val_castSucc, Fin.val_succ] at hveq
    omega

/-- Every `k`-th approximating polygon (`k ≥ 1`) is a simple curve on `[0, 1]`
(`d_nth-approximant-of-F`, `main.tex:2972-2974`). -/
theorem approxPolygon_injOn (k : ℕ) (hk : 1 ≤ k) :
    Set.InjOn (approxPolygon k hk) (Set.Icc 0 1) := by
  have hs := approxKnot_strictMono k hk
  have hv := approxVertex_inj k hk
  have hsub : Order.IsStrictIntervalSubdivision (approxKnot k hk) 0 1 :=
    Order.isStrictIntervalSubdivision_iff.mpr ⟨hs, approxKnot_zero k hk, approxKnot_last k hk⟩
  intro t₁ ht₁ t₂ ht₂ heq
  rw [← hsub.isIntervalSubdivision.iUnion_Icc_castSucc_succ (Nat.succ_pos _)] at ht₁ ht₂
  obtain ⟨m₁, hm₁⟩ := Set.mem_iUnion.mp ht₁
  obtain ⟨m₂, hm₂⟩ := Set.mem_iUnion.mp ht₂
  rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
  · have hz1 : approxPolygon k hk t₁ ∈
        affineSegment ℝ (approxVertex k hk m₁.castSucc) (approxVertex k hk m₁.succ) := by
      rw [← TauCeti.image_polygonalInterp_Icc hs]; exact ⟨t₁, hm₁, rfl⟩
    have hz2 : approxPolygon k hk t₁ ∈
        affineSegment ℝ (approxVertex k hk m₂.castSucc) (approxVertex k hk m₂.succ) := by
      rw [← TauCeti.image_polygonalInterp_Icc hs]; exact ⟨t₂, hm₂, heq.symm⟩
    obtain ⟨hzv, hval⟩ := seg_inter_eq_vertex_of_lt hk hlt hz1 hz2
    have hkm1 : approxKnot k hk m₁.succ = approxKnot k hk m₂.castSucc :=
      congrArg (approxKnot k hk) (Fin.ext (by simp [hval]))
    have ht1_eq : t₁ = approxKnot k hk m₁.succ := by
      apply secantAffineMap_inj hs hv m₁
      rw [← TauCeti.polygonalInterp_eq_secantAffineMap hs (approxVertex k hk) m₁ hm₁,
        ← TauCeti.polygonalInterp_eq_secantAffineMap hs (approxVertex k hk) m₁
          ⟨(hs m₁.castSucc_lt_succ).le, le_rfl⟩,
        TauCeti.polygonalInterp_node hs]
      exact hzv
    have ht2_eq : t₂ = approxKnot k hk m₂.castSucc := by
      apply secantAffineMap_inj hs hv m₂
      rw [← TauCeti.polygonalInterp_eq_secantAffineMap hs (approxVertex k hk) m₂ hm₂,
        ← TauCeti.polygonalInterp_eq_secantAffineMap hs (approxVertex k hk) m₂
          ⟨le_rfl, (hs m₂.castSucc_lt_succ).le⟩,
        TauCeti.polygonalInterp_node hs]
      change approxPolygon k hk t₂ = approxVertex k hk m₂.castSucc
      rw [← heq, hzv]
      exact congrArg (approxVertex k hk) (Fin.ext (by simp [hval]))
    rw [ht1_eq, ht2_eq, hkm1]
  · apply secantAffineMap_inj hs hv m₁
    rw [← TauCeti.polygonalInterp_eq_secantAffineMap hs (approxVertex k hk) m₁ hm₁,
      ← TauCeti.polygonalInterp_eq_secantAffineMap hs (approxVertex k hk) m₁ hm₂]
    exact heq
  · have hz1 : approxPolygon k hk t₂ ∈
        affineSegment ℝ (approxVertex k hk m₂.castSucc) (approxVertex k hk m₂.succ) := by
      rw [← TauCeti.image_polygonalInterp_Icc hs]; exact ⟨t₂, hm₂, rfl⟩
    have hz2 : approxPolygon k hk t₂ ∈
        affineSegment ℝ (approxVertex k hk m₁.castSucc) (approxVertex k hk m₁.succ) := by
      rw [← TauCeti.image_polygonalInterp_Icc hs]; exact ⟨t₁, hm₁, heq⟩
    obtain ⟨hzv, hval⟩ := seg_inter_eq_vertex_of_lt hk hgt hz1 hz2
    have hkm2 : approxKnot k hk m₂.succ = approxKnot k hk m₁.castSucc :=
      congrArg (approxKnot k hk) (Fin.ext (by simp [hval]))
    have ht2_eq : t₂ = approxKnot k hk m₂.succ := by
      apply secantAffineMap_inj hs hv m₂
      rw [← TauCeti.polygonalInterp_eq_secantAffineMap hs (approxVertex k hk) m₂ hm₂,
        ← TauCeti.polygonalInterp_eq_secantAffineMap hs (approxVertex k hk) m₂
          ⟨(hs m₂.castSucc_lt_succ).le, le_rfl⟩,
        TauCeti.polygonalInterp_node hs]
      exact hzv
    have ht1_eq : t₁ = approxKnot k hk m₁.castSucc := by
      apply secantAffineMap_inj hs hv m₁
      rw [← TauCeti.polygonalInterp_eq_secantAffineMap hs (approxVertex k hk) m₁ hm₁,
        ← TauCeti.polygonalInterp_eq_secantAffineMap hs (approxVertex k hk) m₁
          ⟨le_rfl, (hs m₁.castSucc_lt_succ).le⟩,
        TauCeti.polygonalInterp_node hs]
      change approxPolygon k hk t₁ = approxVertex k hk m₁.castSucc
      rw [heq, hzv]
      exact congrArg (approxVertex k hk) (Fin.ext (by simp [hval]))
    rw [ht1_eq, ht2_eq, hkm2]

/-- Uniform convergence bound: on `[0, 1]`, the `k`-th approximating polygon lies within
`2 * √2 * φ^(-k)` of `fibCurve`. -/
theorem approxPolygon_dist_fibCurve_le (k : ℕ) (hk : 1 ≤ k) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist (approxPolygon k hk t) (fibCurve t) ≤ 2 * (Real.sqrt 2 * (Real.goldenRatio⁻¹) ^ k) := by
  have hs := approxKnot_strictMono k hk
  have h4 := fibSqCount_ge_four hk
  have hlen : (omegaList k .A1p).length = Nat.fib (k + 2) ^ 2 :=
    omegaList_length_A (p := .A1p) rfl k
  have hsub : Order.IsStrictIntervalSubdivision (approxKnot k hk) 0 1 :=
    Order.isStrictIntervalSubdivision_iff.mpr ⟨hs, approxKnot_zero k hk, approxKnot_last k hk⟩
  have ht' := ht
  rw [← hsub.isIntervalSubdivision.iUnion_Icc_castSucc_succ (Nat.succ_pos _)] at ht'
  obtain ⟨m, hm⟩ := Set.mem_iUnion.mp ht'
  have hm0 : m.1 < (omegaList k .A1p).length := by rw [hlen]; omega
  have hm1 : m.1 + 1 < (omegaList k .A1p).length := by rw [hlen]; omega
  obtain ⟨w, hwm0, hwm1⟩ := scaledTileSupport_adj_inter_nonempty .A1p k m.1 hm1
  have hdiam0 : ∀ z ∈ scaledTileSupport .A1p k m.1 hm0,
      dist z w ≤ Real.sqrt 2 * (Real.goldenRatio⁻¹) ^ k := fun z hz ↦
    (Metric.dist_le_diam_of_mem
      (scaledTileSupport_isCompact .A1p k m.1 hm0).isBounded hz hwm0).trans
      (scaledTileSupport_diam_le .A1p k m.1 hm0)
  have hdiam1 : ∀ z ∈ scaledTileSupport .A1p k (m.1 + 1) hm1,
      dist z w ≤ Real.sqrt 2 * (Real.goldenRatio⁻¹) ^ k := fun z hz ↦
    (Metric.dist_le_diam_of_mem (scaledTileSupport_isCompact .A1p k (m.1 + 1) hm1).isBounded hz
      hwm1).trans (scaledTileSupport_diam_le .A1p k (m.1 + 1) hm1)
  have hv0 : approxVertex k hk m.castSucc ∈
      Metric.closedBall w (Real.sqrt 2 * (Real.goldenRatio⁻¹) ^ k) :=
    Metric.mem_closedBall.mpr (hdiam0 _ (tileCenter_mem_scaledTileSupport .A1p k m.1 hm0))
  have hv1 : approxVertex k hk m.succ ∈
      Metric.closedBall w (Real.sqrt 2 * (Real.goldenRatio⁻¹) ^ k) :=
    Metric.mem_closedBall.mpr (hdiam1 _ (tileCenter_mem_scaledTileSupport .A1p k (m.1 + 1) hm1))
  have hap_seg : approxPolygon k hk t ∈
      segment ℝ (approxVertex k hk m.castSucc) (approxVertex k hk m.succ) := by
    rw [← affineSegment_eq_segment, ← TauCeti.image_polygonalInterp_Icc hs]
    exact ⟨t, hm, rfl⟩
  have hap_ball : approxPolygon k hk t ∈
      Metric.closedBall w (Real.sqrt 2 * (Real.goldenRatio⁻¹) ^ k) :=
    (convex_closedBall w _).segment_subset hv0 hv1 hap_seg
  have ht_union : t ∈ scaledInterval .A1p k m.1 ∨ t ∈ scaledInterval .A1p k (m.1 + 1) := by
    have ha := approxKnot_mem_scaledInterval k hk m.castSucc
    have hb := approxKnot_mem_scaledInterval k hk m.succ
    rw [mem_scaledInterval_iff, Fin.val_castSucc] at ha
    rw [mem_scaledInterval_iff, Fin.val_succ] at hb
    rcases le_total t (subdivPt .A1p k (m.1 + 1)) with hle | hle
    · left; exact mem_scaledInterval_iff.mpr ⟨ha.1.trans hm.1, hle⟩
    · right; exact mem_scaledInterval_iff.mpr ⟨hle, hm.2.trans hb.2⟩
  have hfib_ball : fibCurve t ∈
      Metric.closedBall w (Real.sqrt 2 * (Real.goldenRatio⁻¹) ^ k) := by
    have hfib_eq : fibCurve t = fibonacciCurve .A1p t := fibCurve_def t
    rw [Metric.mem_closedBall, hfib_eq]
    rcases ht_union with hI0 | hI1
    · exact hdiam0 _ (fibonacciCurve_mem_scaledTileSupport ht hm0 hI0)
    · exact hdiam1 _ (fibonacciCurve_mem_scaledTileSupport ht hm1 hI1)
  have hd1 := Metric.mem_closedBall.mp hap_ball
  have hd2 := Metric.mem_closedBall.mp hfib_ball
  exact (dist_triangle (approxPolygon k hk t) w (fibCurve t)).trans (by rw [dist_comm w]; linarith)

/-! ### 3. Neat center polyline on `ω^k(A₁⁺)` (`figure_tesselation_quater_neat`) -/

/-- Unscaled center polyline connecting centers of tiles of `ω^k(A₁⁺)` in decoration order
(`main.tex:2751`, Figure `figure_tesselation_quater_neat`). -/
noncomputable def neatSupertileCurve (k : ℕ) (hk : 1 ≤ k) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  Real.goldenRatio ^ (k + 1) • approxPolygon k hk t

theorem neatSupertileCurve_injOn (k : ℕ) (hk : 1 ≤ k) :
    Set.InjOn (neatSupertileCurve k hk) (Set.Icc 0 1) := by
  intro t₁ ht₁ t₂ ht₂ heq
  have hne : Real.goldenRatio ^ (k + 1) ≠ 0 := pow_ne_zero _ Real.goldenRatio_pos.ne'
  exact approxPolygon_injOn k hk ht₁ ht₂ (smul_right_injective _ hne heq)

theorem neatSupertileCurve_vertex (k : ℕ) (hk : 1 ≤ k)
    (i : Fin ((Nat.fib (k + 2) ^ 2 - 2) + 2)) :
    neatSupertileCurve k hk (approxKnot k hk i) =
      Real.goldenRatio ^ (k + 1) • approxVertex k hk i := by
  simp [neatSupertileCurve, approxPolygon_vertex]

end Papers.arxiv_2406_05583

