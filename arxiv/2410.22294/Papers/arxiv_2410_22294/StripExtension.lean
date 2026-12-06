module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Dymond, Vojtěch Kaluža, "Planar
   bilipschitz extension from separated nets", arXiv:2410.22294,
   https://arxiv.org/abs/2410.22294, DOI: https://doi.org/10.1112/jlms.70540. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PlanarBiLipschitz.DiskToSquare
public import Mathlib.Analysis.Convex.Hull

import PaperLib.Analysis.Holder.PlanarBiLipschitz.Kovalev
import PaperLib.Analysis.PlanarBiLipschitz.PiecewiseAffine
import Papers.arxiv_2410_22294.StripLadder

/-!
# Bi-Lipschitz Extension from the Boundary of a Planar Strip (`arXiv:2410.22294`)

This module completes the bi-Lipschitz extension of mappings from the boundary `ℝ × {0, h}` of a
horizontal planar strip to the closed strip `ℝ × [0, h]` from Dymond and Kaluža (`arXiv:2410.22294`,
`2d_p.tex`). Combining the bridge-and-ladder construction from
`Papers.arxiv_2410_22294.StripLadder` with `(7 * q / 4)`-bi-Lipschitz parameterizations of the
intervening strip trapezia `P_k`, deformed-square extensions `G_k` on each `P_k`, frontier gluing,
and homogeneous rescaling from unit height `1` to arbitrary height `h > 0`, every symmetrically
`L`-bi-Lipschitz map on `{z | z 1 = 0 ∨ z 1 = h}` extends to a symmetrically
`(10 ^ 19 * L ^ 7)`-bi-Lipschitz map on `{z | 0 ≤ z 1 ∧ z 1 ≤ h}`.

The strip-trapezium parameterization (`exists_stripTrapezium_bilipschitz`) holds under standard
Lean axioms; the full strip extension (`exists_strip_extension`) additionally depends on Kovalev's
published circle-to-disk bi-Lipschitz extension megatheorem
(`EuclideanSpace.exists_kovalev_circle_extension`).

## Main declarations

- `Papers.arxiv_2410_22294.stripTrapezium`: the `k`-th strip trapezium
  `convexHull ℝ {x k, x (k + 1), y k, y (k + 1)}`.
- `Papers.arxiv_2410_22294.exists_stripTrapezium_bilipschitz`: `(7 * q / 4)`-bi-Lipschitz
  bijection from `[0, 1]²` onto `stripTrapezium x y k`.
- `Papers.arxiv_2410_22294.exists_strip_extension`: `(10 ^ 19 * L ^ 7)`-bi-Lipschitz extension
  from `{z | z 1 = 0 ∨ z 1 = h}` to `{z | 0 ≤ z 1 ∧ z 1 ≤ h}` for `1 ≤ L` and `0 < h`.

## Source correspondence

- `2d_p.tex` (`arXiv:2410.22294`):
  Theorem 1.8 (`2d_p.tex:339-341`),
  Section 6, Eq. (44) (`2d_p.tex:1260-1262`).

## Formalization Notes

- None.
-/

public section

open Filter Function Metric Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2410_22294

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

private lemma norm_fin2_sq (z : R2) : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma norm_sub_fin2_sq (u v : R2) : ‖u - v‖ ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  simpa using norm_fin2_sq (u - v)

private lemma combo_lt_combo {t a₁ b₁ a₂ b₂ : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : a₁ < a₂) (hb : b₁ < b₂) : (1 - t) * a₁ + t * b₁ < (1 - t) * a₂ + t * b₂ := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · linarith
  · nlinarith

/-! ### Strip Trapezia and Strip Boundary Extension -/

/-- The `k`-th strip trapezium `P_k = convexHull ℝ {x k, x (k + 1), y k, y (k + 1)}`. -/
def stripTrapezium (x y : ℤ → EuclideanSpace ℝ (Fin 2)) (k : ℤ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  convexHull ℝ {x k, x (k + 1), y k, y (k + 1)}

/-- Definitional unfolding of `stripTrapezium`. -/
theorem stripTrapezium_def (x y : ℤ → EuclideanSpace ℝ (Fin 2)) (k : ℤ) :
    stripTrapezium x y k = convexHull ℝ {x k, x (k + 1), y k, y (k + 1)} := by rfl

private noncomputable def signShiftIsometry (sx sy tx ty : ℝ)
    (hsx : sx ^ 2 = 1) (hsy : sy ^ 2 = 1) : R2 ≃ᵢ R2 where
  toFun z := !₂[sx * z 0 + tx, sy * z 1 + ty]
  invFun z := !₂[sx * (z 0 - tx), sy * (z 1 - ty)]
  left_inv z := by
    ext i; fin_cases i
    · change sx * (sx * z 0 + tx - tx) = z 0; linear_combination z 0 * hsx
    · change sy * (sy * z 1 + ty - ty) = z 1; linear_combination z 1 * hsy
  right_inv z := by
    ext i; fin_cases i
    · change sx * (sx * (z 0 - tx)) + tx = z 0; linear_combination (z 0 - tx) * hsx
    · change sy * (sy * (z 1 - ty)) + ty = z 1; linear_combination (z 1 - ty) * hsy
  isometry_toFun := Isometry.of_dist_eq fun u v ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
    rw [norm_sub_fin2_sq, norm_sub_fin2_sq]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (u 0 - v 0) ^ 2 * hsx + (u 1 - v 1) ^ 2 * hsy

private lemma signShiftIsometry_image_convexHull (sx sy tx ty : ℝ)
    (hsx : sx ^ 2 = 1) (hsy : sy ^ 2 = 1) (S : Set R2) :
    signShiftIsometry sx sy tx ty hsx hsy '' convexHull ℝ S =
      convexHull ℝ (signShiftIsometry sx sy tx ty hsx hsy '' S) := by
  let L : R2 →ₗ[ℝ] R2 :=
    { toFun := fun z ↦ !₂[sx * z 0, sy * z 1]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp [mul_left_comm] }
  let A : R2 →ᵃ[ℝ] R2 :=
    { toFun := fun z ↦ L z + !₂[tx, ty], linear := L
      map_vadd' := fun p v ↦ by simp [vadd_eq_add]; abel }
  have hA : (A : R2 → R2) = signShiftIsometry sx sy tx ty hsx hsy := by
    funext z; ext i; fin_cases i <;> simp [A, L, signShiftIsometry]
  simpa only [hA] using AffineMap.image_convexHull A S

private lemma exists_std_iso_for_unit_trapezium (a₀ b₀ a₁ b₁ : ℝ) :
    ∃ (Φ : R2 ≃ᵢ R2) (B₁ B₂ x₀ : ℝ),
      B₁ = min (b₀ - a₀) (b₁ - a₁) ∧ B₂ = max (b₀ - a₀) (b₁ - a₁) ∧
      ((x₀ ^ 2 + 1 = (a₁ - a₀) ^ 2 + 1 ∧ (x₀ + B₁ - B₂) ^ 2 + 1 = (b₁ - b₀) ^ 2 + 1) ∨
        (x₀ ^ 2 + 1 = (b₁ - b₀) ^ 2 + 1 ∧ (x₀ + B₁ - B₂) ^ 2 + 1 = (a₁ - a₀) ^ 2 + 1)) ∧
      (x₀ + B₁ - B₂) ^ 2 + 1 ≤ x₀ ^ 2 + 1 ∧
      Φ '' EuclideanSpace.stdTrapezium B₁ B₂ x₀ 1 =
        convexHull ℝ {!₂[a₀, 0], !₂[b₀, 0], !₂[a₁, 1], !₂[b₁, 1]} := by
  have hvec : ∀ (p q p' q' : ℝ), p = p' → q = q' → (!₂[p, q] : R2) = !₂[p', q'] := by
    rintro _ _ _ _ rfl rfl; rfl
  have hmk : ∀ (u₀ v₀ u₁ v₁ sy ty : ℝ) (hsy : sy ^ 2 = 1)
      (_ : {!₂[u₀, sy * 0 + ty], !₂[v₀, sy * 0 + ty], !₂[u₁, sy * 1 + ty], !₂[v₁, sy * 1 + ty]} =
        ({!₂[a₀, 0], !₂[b₀, 0], !₂[a₁, 1], !₂[b₁, 1]} : Set R2)),
      ∃ (Φ : R2 ≃ᵢ R2) (x₀ : ℝ),
        ((x₀ ^ 2 + 1 = (u₁ - u₀) ^ 2 + 1 ∧
            (x₀ + (v₁ - u₁) - (v₀ - u₀)) ^ 2 + 1 = (v₁ - v₀) ^ 2 + 1) ∨
          (x₀ ^ 2 + 1 = (v₁ - v₀) ^ 2 + 1 ∧
            (x₀ + (v₁ - u₁) - (v₀ - u₀)) ^ 2 + 1 = (u₁ - u₀) ^ 2 + 1)) ∧
        (x₀ + (v₁ - u₁) - (v₀ - u₀)) ^ 2 + 1 ≤ x₀ ^ 2 + 1 ∧
        Φ '' EuclideanSpace.stdTrapezium (v₁ - u₁) (v₀ - u₀) x₀ 1 =
          convexHull ℝ {!₂[a₀, 0], !₂[b₀, 0], !₂[a₁, 1], !₂[b₁, 1]} := by
    intro u₀ v₀ u₁ v₁ sy ty hsy hverts
    by_cases hleg : (v₁ - v₀) ^ 2 ≤ (u₁ - u₀) ^ 2
    · refine ⟨signShiftIsometry 1 sy u₀ ty (by norm_num) hsy, u₁ - u₀, Or.inl ⟨rfl, by ring⟩, by
        have h1 : (u₁ - u₀ + (v₁ - u₁) - (v₀ - u₀)) ^ 2 = (v₁ - v₀) ^ 2 := by ring
        linarith, ?_⟩
      rw [EuclideanSpace.stdTrapezium_def, signShiftIsometry_image_convexHull, ← hverts]
      simp only [image_insert_eq, image_singleton, signShiftIsometry, IsometryEquiv.coe_mk,
        Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hvec (1 * 0 + u₀) _ u₀ _ (by ring) rfl, hvec (1 * (v₀ - u₀) + u₀) _ v₀ _ (by ring) rfl,
        hvec (1 * (u₁ - u₀) + u₀) _ u₁ _ (by ring) rfl,
        hvec (1 * (u₁ - u₀ + (v₁ - u₁)) + u₀) _ v₁ _ (by ring) rfl]
    · refine ⟨signShiftIsometry (-1) sy v₀ ty (by norm_num) hsy, v₀ - v₁,
        Or.inr ⟨by ring, by ring⟩, by
          have h1 : (v₀ - v₁ + (v₁ - u₁) - (v₀ - u₀)) ^ 2 = (u₁ - u₀) ^ 2 := by ring
          have h2 : (v₀ - v₁) ^ 2 = (v₁ - v₀) ^ 2 := by ring
          linarith, ?_⟩
      rw [EuclideanSpace.stdTrapezium_def, signShiftIsometry_image_convexHull, ← hverts]
      simp only [image_insert_eq, image_singleton, signShiftIsometry, IsometryEquiv.coe_mk,
        Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hvec (-1 * 0 + v₀) _ v₀ _ (by ring) rfl, hvec (-1 * (v₀ - u₀) + v₀) _ u₀ _ (by ring) rfl,
        hvec (-1 * (v₀ - v₁) + v₀) _ v₁ _ (by ring) rfl,
        hvec (-1 * (v₀ - v₁ + (v₁ - u₁)) + v₀) _ u₁ _ (by ring) rfl]
      congr 1; ext z; simp only [mem_insert_iff, mem_singleton_iff]; tauto
  by_cases hbase : b₁ - a₁ ≤ b₀ - a₀
  · obtain ⟨Φ, x₀, hlegs, hle, himg⟩ := hmk a₀ b₀ a₁ b₁ 1 0 (by norm_num) (by norm_num)
    exact ⟨Φ, b₁ - a₁, b₀ - a₀, x₀, (min_eq_right hbase).symm, (max_eq_left hbase).symm,
      hlegs, hle, himg⟩
  · have hbase' : b₀ - a₀ ≤ b₁ - a₁ := le_of_not_ge hbase
    have hverts : {!₂[a₁, (-1 : ℝ) * 0 + 1], !₂[b₁, (-1 : ℝ) * 0 + 1],
        !₂[a₀, (-1 : ℝ) * 1 + 1], !₂[b₀, (-1 : ℝ) * 1 + 1]} =
        ({!₂[a₀, 0], !₂[b₀, 0], !₂[a₁, 1], !₂[b₁, 1]} : Set R2) := by
      norm_num; ext z; simp only [mem_insert_iff, mem_singleton_iff]; tauto
    obtain ⟨Φ, x₀, hlegs, hle, himg⟩ := hmk a₁ b₁ a₀ b₀ (-1) 1 (by norm_num) hverts
    refine ⟨Φ, b₀ - a₀, b₁ - a₁, x₀, (min_eq_left hbase').symm, (max_eq_right hbase').symm,
      ?_, hle, himg⟩
    rcases hlegs with ⟨hl1, hl2⟩ | ⟨hl1, hl2⟩
    · exact Or.inl ⟨by linarith [show (a₀ - a₁) ^ 2 = (a₁ - a₀) ^ 2 by ring],
        by linarith [show (b₀ - b₁) ^ 2 = (b₁ - b₀) ^ 2 by ring]⟩
    · exact Or.inr ⟨by linarith [show (b₀ - b₁) ^ 2 = (b₁ - b₀) ^ 2 by ring],
        by linarith [show (a₀ - a₁) ^ 2 = (a₁ - a₀) ^ 2 by ring]⟩

/-- For `L ≥ 1`, `q ≥ 4 * L ^ 2`, and bridge sequences `(x k)` on `ℝ × {0}` and `(y k)` on
`ℝ × {1}` within distance `L ^ 2` of `!₂[k * q, 0]` (with leg lengths `‖x k - y k‖ ≤ L ^ 2`), every
strip trapezium `P_k = stripTrapezium x y k` admits a symmetrically `(7 * q / 4)`-bi-Lipschitz
bijection `T` from `EuclideanSpace.unitSquare` onto `P_k`. -/
theorem exists_stripTrapezium_bilipschitz {L q : ℝ} (hL : 1 ≤ L) (hq : 4 * L ^ 2 ≤ q)
    {x y : ℤ → EuclideanSpace ℝ (Fin 2)}
    (hx : ∀ k : ℤ, x k 1 = 0) (hy : ∀ k : ℤ, y k 1 = 1)
    (hx_dist : ∀ k : ℤ, ‖x k - !₂[(k : ℝ) * q, 0]‖ ≤ L ^ 2)
    (hy_dist : ∀ k : ℤ, ‖y k - !₂[(k : ℝ) * q, 0]‖ ≤ L ^ 2)
    (hleg_dist : ∀ k : ℤ, ‖x k - y k‖ ≤ L ^ 2) (k : ℤ) :
    ∃ T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      BijOn T EuclideanSpace.unitSquare (stripTrapezium x y k) ∧
      T '' frontier EuclideanSpace.unitSquare = frontier (stripTrapezium x y k) ∧
      SymmBiLipschitzOnWith (7 * q / 4) T EuclideanSpace.unitSquare := by
  have hdiff : ∀ (u : ℤ → R2), (∀ m, ‖u m - !₂[(m : ℝ) * q, 0]‖ ≤ L ^ 2) →
      q - 2 * L ^ 2 ≤ u (k + 1) 0 - u k 0 ∧ u (k + 1) 0 - u k 0 ≤ q + 2 * L ^ 2 := fun u hu ↦ by
    have habs : ∀ m : ℤ, |u m 0 - (m : ℝ) * q| ≤ L ^ 2 := fun m ↦ le_of_sq_le_sq (by
      have hsq := norm_sub_fin2_sq (u m) !₂[(m : ℝ) * q, 0]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hsq
      rw [sq_abs]; linarith [pow_le_pow_left₀ (norm_nonneg _) (hu m) 2, sq_nonneg (u m 1 - 0)])
      (by positivity)
    have ha := abs_le.mp (habs k); have hb := abs_le.mp (habs (k + 1))
    rw [show ((k + 1 : ℤ) : ℝ) * q = (k : ℝ) * q + q by push_cast; ring] at hb
    exact ⟨by linarith, by linarith⟩
  have hdx := hdiff x hx_dist; have hdy := hdiff y hy_dist; have hq_pos : 0 < q := by nlinarith
  obtain ⟨Φ, b₁, b₂, x₀, hb₁_eq, hb₂_eq, hlegs, hleg_le, hΦ_eq⟩ :=
    exists_std_iso_for_unit_trapezium (x k 0) (x (k + 1) 0) (y k 0) (y (k + 1) 0)
  have hPk_eq : stripTrapezium x y k = Φ '' EuclideanSpace.stdTrapezium b₁ b₂ x₀ 1 := by
    rw [stripTrapezium_def, hΦ_eq]
    have hpt : ∀ (z : R2) (c : ℝ), z 1 = c → !₂[z 0, c] = z := fun z c hc ↦ by
      ext i; fin_cases i <;> simp [hc]
    rw [hpt (x k) 0 (hx k), hpt (x (k + 1)) 0 (hx (k + 1)),
      hpt (y k) 1 (hy k), hpt (y (k + 1)) 1 (hy (k + 1))]
  have hb₁_lo : q - 2 * L ^ 2 ≤ b₁ := hb₁_eq ▸ le_min hdx.1 hdy.1
  have hb₂_hi : b₂ ≤ q + 2 * L ^ 2 := hb₂_eq ▸ max_le hdx.2 hdy.2
  have hb₁_pos : 0 < b₁ := by nlinarith
  have hb₁₂ : b₁ ≤ b₂ := by rw [hb₁_eq, hb₂_eq]; exact min_le_max
  set l₁ : ℝ := Real.sqrt ((x₀ + b₁ - b₂) ^ 2 + 1); set l₂ : ℝ := Real.sqrt (x₀ ^ 2 + 1)
  have hl₁_pos : 0 < l₁ := Real.sqrt_pos.mpr (by positivity)
  have hl₁₂ : l₁ ≤ l₂ := Real.sqrt_le_sqrt hleg_le
  have hl₂_le : l₂ ≤ L ^ 2 := Real.sqrt_le_iff.mpr ⟨by positivity, by
    have hleg : ∀ m : ℤ, (y m 0 - x m 0) ^ 2 + 1 ≤ (L ^ 2) ^ 2 := fun m ↦ by
      have hsq := norm_sub_fin2_sq (x m) (y m); rw [hx m, hy m] at hsq
      linarith [pow_le_pow_left₀ (norm_nonneg _) (hleg_dist m) 2,
        show (x m 0 - y m 0) ^ 2 = (y m 0 - x m 0) ^ 2 by ring]
    rcases hlegs with ⟨h, -⟩ | ⟨h, -⟩ <;> [exact h ▸ hleg k; exact h ▸ hleg (k + 1)]⟩
  obtain ⟨T, hBij, hfr, -, -, hBi⟩ := exists_trapezium_bilipschitz Φ one_pos hb₁_pos hb₁₂
    hl₁_pos hl₁₂ (by rw [one_pow, Real.sq_sqrt (by positivity)])
    (by rw [one_pow, Real.sq_sqrt (by positivity)])
  have hmax_le : max (b₂ + l₂) (Real.sqrt (b₂ ^ 2 + 3 * l₂ ^ 2 / 2) / (b₁ * 1)) ≤ 7 * q / 4 := by
    refine max_le (by linarith) (le_trans ?_ (by nlinarith : (4 : ℝ) ≤ 7 * q / 4))
    rw [mul_one, div_le_iff₀ hb₁_pos]; refine le_of_sq_le_sq ?_ (by positivity)
    rw [Real.sq_sqrt (by positivity), mul_pow]
    have := pow_le_pow_left₀ (hb₁_pos.trans_le hb₁₂).le (by linarith : b₂ ≤ 3 * q / 2) 2
    have := pow_le_pow_left₀ (hl₁_pos.trans_le hl₁₂).le (by linarith : l₂ ≤ q / 4) 2
    have := pow_le_pow_left₀ (by positivity) (by linarith : q / 2 ≤ b₁) 2
    nlinarith
  rw [← hPk_eq] at hBij hfr; exact ⟨T, hBij, hfr, hBi.mono Subset.rfl hmax_le⟩

private lemma stripTrapezium_coords_and_top {x y : ℤ → R2}
    (hx : ∀ k : ℤ, x k 1 = 0) (hy : ∀ k : ℤ, y k 1 = 1)
    (hx_lt : ∀ k : ℤ, x k 0 < x (k + 1) 0) (hy_lt : ∀ k : ℤ, y k 0 < y (k + 1) 0) (k : ℤ) :
    (∀ z, z ∈ stripTrapezium x y k ↔ z 1 ∈ Icc 0 1 ∧
      (1 - z 1) * x k 0 + z 1 * y k 0 ≤ z 0 ∧
      z 0 ≤ (1 - z 1) * x (k + 1) 0 + z 1 * y (k + 1) 0) ∧
    IsClosed (stripTrapezium x y k) ∧
    interior (stripTrapezium x y k) = {z : R2 | z 1 ∈ Ioo 0 1 ∧
      (1 - z 1) * x k 0 + z 1 * y k 0 < z 0 ∧
      z 0 < (1 - z 1) * x (k + 1) 0 + z 1 * y (k + 1) 0} ∧
    frontier (stripTrapezium x y k) =
      stripTrapezium x y k ∩ ({z : R2 | z 1 = 0 ∨ z 1 = 1} ∪
        segment ℝ (x k) (y k) ∪ segment ℝ (x (k + 1)) (y (k + 1))) := by
  let ℓ : ℤ → ℝ → ℝ := fun m t ↦ (1 - t) * x m 0 + t * y m 0
  have hiff : ∀ z, z ∈ stripTrapezium x y k ↔
      z 1 ∈ Icc 0 1 ∧ ℓ k (z 1) ≤ z 0 ∧ z 0 ≤ ℓ (k + 1) (z 1) := fun z ↦ by
    let S : Set R2 := {w | w 1 ∈ Icc 0 1 ∧ ℓ k (w 1) ≤ w 0 ∧ w 0 ≤ ℓ (k + 1) (w 1)}
    have hS_conv : Convex ℝ S := fun u hu v hv a b ha hb hab ↦ by
      simp only [S, ℓ, mem_ofPred_eq, mem_Icc, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul] at hu hv ⊢
      refine ⟨⟨by nlinarith [hu.1.1, hv.1.1], by nlinarith [hu.1.2, hv.1.2]⟩, ?_, ?_⟩
      · rw [show (1 - (a * u 1 + b * v 1)) * x k 0 + (a * u 1 + b * v 1) * y k 0 =
            a * ((1 - u 1) * x k 0 + u 1 * y k 0) + b * ((1 - v 1) * x k 0 + v 1 * y k 0) by
          linear_combination hab.symm * x k 0]; nlinarith [hu.2.1, hv.2.1]
      · rw [show (1 - (a * u 1 + b * v 1)) * x (k + 1) 0 + (a * u 1 + b * v 1) * y (k + 1) 0 =
            a * ((1 - u 1) * x (k + 1) 0 + u 1 * y (k + 1) 0) +
              b * ((1 - v 1) * x (k + 1) 0 + v 1 * y (k + 1) 0) by
          linear_combination hab.symm * x (k + 1) 0]; nlinarith [hu.2.2, hv.2.2]
    have hV : ({x k, x (k + 1), y k, y (k + 1)} : Set R2) ⊆ S := by
      rintro w (rfl | rfl | rfl | rfl) <;> simp [S, ℓ, hx, hy, (hx_lt k).le, (hy_lt k).le]
    refine ⟨fun hz ↦ convexHull_min hV hS_conv hz, fun ⟨⟨ht0, ht1⟩, hlo, hhi⟩ ↦ ?_⟩
    set t := z 1; set pL := (1 - t) • x k + t • y k; set pR := (1 - t) • x (k + 1) + t • y (k + 1)
    have hden_pos : 0 < ℓ (k + 1) t - ℓ k t :=
      sub_pos.mpr (combo_lt_combo ht0 ht1 (hx_lt k) (hy_lt k))
    set s := (z 0 - ℓ k t) / (ℓ (k + 1) t - ℓ k t)
    have hpL : pL ∈ stripTrapezium x y k := (convex_convexHull ℝ _).segment_subset
      (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
      ⟨1 - t, t, sub_nonneg.mpr ht1, ht0, sub_add_cancel 1 t, rfl⟩
    have hpR : pR ∈ stripTrapezium x y k := (convex_convexHull ℝ _).segment_subset
      (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
      ⟨1 - t, t, sub_nonneg.mpr ht1, ht0, sub_add_cancel 1 t, rfl⟩
    have hz_eq : (1 - s) • pL + s • pR = z := by
      ext i; fin_cases i
      · change (1 - s) * ℓ k t + s * ℓ (k + 1) t = z 0; dsimp only [s]; field_simp [hden_pos.ne']
        ring
      · change (1 - s) * ((1 - t) * x k 1 + t * y k 1) +
            s * ((1 - t) * x (k + 1) 1 + t * y (k + 1) 1) = t; rw [hx, hy, hx, hy]; ring
    exact hz_eq ▸ convex_convexHull ℝ _ hpL hpR
      (sub_nonneg.mpr ((div_le_one hden_pos).mpr (by linarith)))
      (div_nonneg (sub_nonneg.mpr hlo) hden_pos.le) (sub_add_cancel 1 s)
  have hc0 : Continuous (fun z : R2 ↦ z 0) := PiLp.continuous_apply 2 _ 0
  have hc1 : Continuous (fun z : R2 ↦ z 1) := PiLp.continuous_apply 2 _ 1
  have hℓc : ∀ m, Continuous (fun z : R2 ↦ ℓ m (z 1)) := fun m ↦ by dsimp only [ℓ]; fun_prop
  have hcl : IsClosed (stripTrapezium x y k) := by
    rw [show stripTrapezium x y k = {z | z 1 ∈ Icc 0 1 ∧ ℓ k (z 1) ≤ z 0 ∧
      z 0 ≤ ℓ (k + 1) (z 1)} from Set.ext hiff]
    exact (isClosed_Icc.preimage hc1).inter
      ((isClosed_le (hℓc k) hc0).inter (isClosed_le hc0 (hℓc (k + 1))))
  let U : Set R2 := {z | z 1 ∈ Ioo 0 1 ∧ ℓ k (z 1) < z 0 ∧ z 0 < ℓ (k + 1) (z 1)}
  have hint : interior (stripTrapezium x y k) = U := by
    refine Subset.antisymm (fun z hz ↦ ?_) (interior_maximal
      (fun z hz ↦ (hiff z).mpr ⟨Ioo_subset_Icc_self hz.1, hz.2.1.le, hz.2.2.le⟩)
      ((isOpen_Ioo.preimage hc1).inter
        ((isOpen_lt (hℓc k) hc0).inter (isOpen_lt hc0 (hℓc (k + 1))))))
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
    have hpt : ∀ a b : ℝ, a ^ 2 + b ^ 2 < ε ^ 2 → z + !₂[a, b] ∈ stripTrapezium x y k :=
      fun a b hab ↦ hball <| by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
        exact lt_of_pow_lt_pow_left₀ 2 hε.le (by rw [norm_fin2_sq]; simpa using hab)
    have hp0 := (hiff _).mp (hpt (ε / 2) 0 (by nlinarith))
    have hm0 := (hiff _).mp (hpt (-(ε / 2)) 0 (by nlinarith))
    have hp1 := (hiff _).mp (hpt 0 (ε / 2) (by nlinarith))
    have hm1 := (hiff _).mp (hpt 0 (-(ε / 2)) (by nlinarith))
    simp only [PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      add_zero] at hp0 hm0 hp1 hm1
    exact ⟨⟨by linarith [hm1.1.1], by linarith [hp1.1.2]⟩,
      by linarith [hm0.2.1], by linarith [hp0.2.2]⟩
  refine ⟨hiff, hcl, hint, Set.ext fun z ↦ ?_⟩
  rw [frontier, hcl.closure_eq, hint, Set.mem_sdiff, mem_inter_iff]
  have hseg : ∀ m : ℤ, z 1 ∈ Icc 0 1 → (z 0 = ℓ m (z 1) ↔ z ∈ segment ℝ (x m) (y m)) := fun m h1 ↦
    ⟨fun h0 ↦ ⟨1 - z 1, z 1, sub_nonneg.mpr h1.2, h1.1, sub_add_cancel 1 _, by
      ext i; fin_cases i
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; exact h0.symm
      · simp [hx m, hy m]⟩,
     fun ⟨a, b, ha, hb, hab, heq⟩ ↦ by
      subst heq; have hb1 : (a • x m + b • y m) 1 = b := by simp [hx m, hy m]
      rw [hb1]; dsimp only [ℓ]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [show a = 1 - b by linarith]⟩
  constructor
  · rintro ⟨hzP, hznotU⟩; refine ⟨hzP, ?_⟩; have hc := (hiff z).mp hzP
    by_cases hbd : z 1 = 0 ∨ z 1 = 1
    · exact Or.inl (Or.inl hbd)
    · have h1oo : z 1 ∈ Ioo 0 1 := ⟨lt_of_le_of_ne hc.1.1 fun h ↦ hbd (Or.inl h.symm),
        lt_of_le_of_ne hc.1.2 fun h ↦ hbd (Or.inr h)⟩
      by_cases hL : z 0 = ℓ k (z 1)
      · exact Or.inl (Or.inr ((hseg k hc.1).mp hL))
      · by_cases hR : z 0 = ℓ (k + 1) (z 1)
        · exact Or.inr ((hseg (k + 1) hc.1).mp hR)
        · exact absurd ⟨h1oo, lt_of_le_of_ne hc.2.1 (Ne.symm hL), lt_of_le_of_ne hc.2.2 hR⟩ hznotU
  · rintro ⟨hzP, (hbd | hsegL) | hsegR⟩
    · exact ⟨hzP, fun hzU ↦ by
        rcases hbd with h0 | h1 <;> [linarith [hzU.1.1]; linarith [hzU.1.2]]⟩
    · exact ⟨hzP, fun hzU ↦ by linarith [(hseg k ((hiff z).mp hzP).1).mpr hsegL, hzU.2.1]⟩
    · exact ⟨hzP, fun hzU ↦ by linarith [(hseg (k + 1) ((hiff z).mp hzP).1).mpr hsegR, hzU.2.2]⟩

private lemma preconnected_subset_open_of_disjoint_frontier {U S : Set R2} (hU : IsOpen U)
    (hS : IsPreconnected S) (hdisj : Disjoint S (frontier U)) (hne : (S ∩ U).Nonempty) :
    S ⊆ U :=
  hS.subset_left_of_subset_union hU isClosed_closure.isOpen_compl
    ((disjoint_compl_right : Disjoint (closure U) (closure U)ᶜ).mono_left subset_closure)
    (fun w hw ↦ by
      by_cases hwU : w ∈ U
      · exact Or.inl hwU
      · exact Or.inr fun hwcl ↦ Set.disjoint_left.mp hdisj hw ⟨hwcl, by rwa [hU.interior_eq]⟩)
    hne

private lemma horiz_ray_props (c a s : ℝ) (hc : c = 0 ∨ c = 1) (hs : s ^ 2 = 1) :
    let ray : Set R2 := (fun t : ℝ ↦ !₂[a + s * t, c]) '' Ioi 0
    ray ⊆ {z : R2 | z 1 = 0 ∨ z 1 = 1} ∧ IsPreconnected ray ∧ ¬ Bornology.IsBounded ray := by
  have hφ : Continuous (fun t : ℝ ↦ (!₂[a + s * t, c] : R2)) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp <| continuous_pi fun i ↦ by
      fin_cases i <;> [exact continuous_const.add (continuous_const.mul continuous_id);
        exact continuous_const]
  refine ⟨fun _ ⟨t, _, h⟩ ↦ h ▸ by simpa using hc,
    isPreconnected_Ioi.image _ hφ.continuousOn, fun hbd ↦ ?_⟩
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hbd; set t : ℝ := |a| + |M| + 1
  have hnorm := hM !₂[a + s * t, c] ⟨t, mem_Ioi.mpr (by positivity), rfl⟩
  have hsq := norm_fin2_sq !₂[a + s * t, c]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hsq
  have hle : |a + s * t| ≤ M := le_of_sq_le_sq
    (by rw [sq_abs]; linarith [pow_le_pow_left₀ (norm_nonneg _) hnorm 2, sq_nonneg c])
    ((norm_nonneg _).trans hnorm)
  have habs_s : |s| = 1 := sq_eq_sq₀ (abs_nonneg s) zero_le_one |>.mp (by rw [sq_abs, hs]; ring)
  have h1 := abs_sub_abs_le_abs_sub (s * t) (-a)
  rw [sub_neg_eq_add, add_comm, abs_neg, abs_mul, habs_s, one_mul,
    abs_of_pos (by positivity : 0 < t)] at h1; linarith [le_abs_self M]

private lemma deformed_square_interior_props {P : Set R2} {T Gk G : R2 → R2} {K C : ℝ}
    (hP_cl : IsClosed P) (hT_bij : BijOn T EuclideanSpace.unitSquare P)
    (hT_bi : SymmBiLipschitzOnWith K T EuclideanSpace.unitSquare)
    (hGk_bi : SymmBiLipschitzOnWith C Gk P) (hGk_eq : EqOn Gk G (frontier P)) :
    IsOpen (Gk '' interior P) ∧ Bornology.IsBounded (Gk '' interior P) ∧
      frontier (Gk '' interior P) = G '' frontier P ∧ closure (interior P) = P := by
  have hT_int : interior P = T '' interior EuclideanSpace.unitSquare := by
    rw [← hT_bij.image_eq,
      EuclideanSpace.interior_image_unitSquare_of_symmBiLipschitzOnWith hT_bi]
  have hT_fr : frontier P = T '' frontier EuclideanSpace.unitSquare := by
    rw [← hT_bij.image_eq,
      EuclideanSpace.frontier_image_unitSquare_of_symmBiLipschitzOnWith hT_bi]
  have hcomp := hGk_bi.comp hT_bi hT_bij.mapsTo
  have himg : Gk '' interior P = (Gk ∘ T) '' interior EuclideanSpace.unitSquare := by
    rw [hT_int, image_comp]
  have hopen : IsOpen (Gk '' interior P) := by
    rw [himg, ← EuclideanSpace.interior_image_unitSquare_of_symmBiLipschitzOnWith hcomp]
    exact isOpen_interior
  have hcl_P : closure (interior P) = P := Subset.antisymm (closure_minimal interior_subset hP_cl)
    (by have h := ContinuousOn.image_closure
          (by rw [EuclideanSpace.closure_interior_unitSquare]; exact hT_bi.continuousOn)
        rwa [EuclideanSpace.closure_interior_unitSquare, hT_bij.image_eq, ← hT_int] at h)
  have hcl_G : closure (Gk '' interior P) = (Gk ∘ T) '' EuclideanSpace.unitSquare := by
    rw [himg]; refine Subset.antisymm (closure_minimal (image_mono interior_subset)
      (EuclideanSpace.isClosed_image_unitSquare_of_symmBiLipschitzOnWith hcomp)) ?_
    have h := ContinuousOn.image_closure
      (by rw [EuclideanSpace.closure_interior_unitSquare]; exact hcomp.continuousOn)
    rwa [EuclideanSpace.closure_interior_unitSquare] at h
  refine ⟨hopen, (EuclideanSpace.isCompact_image_unitSquare_of_symmBiLipschitzOnWith
    hcomp).isBounded.subset (himg ▸ image_mono interior_subset), ?_, hcl_P⟩
  rw [frontier, hcl_G, hopen.interior_eq, himg,
    show (Gk ∘ T) '' EuclideanSpace.unitSquare \ (Gk ∘ T) '' interior EuclideanSpace.unitSquare =
      (Gk ∘ T) '' frontier EuclideanSpace.unitSquare by
      rw [← EuclideanSpace.frontier_image_unitSquare_of_symmBiLipschitzOnWith hcomp, frontier,
        (EuclideanSpace.isClosed_image_unitSquare_of_symmBiLipschitzOnWith hcomp).closure_eq,
        EuclideanSpace.interior_image_unitSquare_of_symmBiLipschitzOnWith hcomp],
    image_comp, ← hT_fr]
  exact image_congr hGk_eq

private lemma exists_strip_extension_unit {L : ℝ} (hL : 1 ≤ L) {f : R2 → R2}
    (hf : SymmBiLipschitzOnWith L f {z : R2 | z 1 = 0 ∨ z 1 = 1}) :
    ∃ F : R2 → R2, SymmBiLipschitzOnWith (10 ^ 19 * L ^ 7) F {z : R2 | 0 ≤ z 1 ∧ z 1 ≤ 1} ∧
      EqOn F f {z : R2 | z 1 = 0 ∨ z 1 = 1} := by
  classical
  set q : ℝ := 4 * L ^ 2; let B : Set R2 := {z | z 1 = 0 ∨ z 1 = 1}
  let xb : ℤ → R2 := fun k ↦ !₂[(k : ℝ) * q, 0]
  choose x y hx hy hfx hfy hmin hx_dist hy_dist hxy_dist using
    fun k : ℤ ↦ exists_strip_bridge_pair hL hf (xb k) rfl
  let D : Set R2 := B ∪ ⋃ k : ℤ, segment ℝ (x k) (y k); let G := stripLadderMap f x y
  obtain ⟨hG_eq, -, -, hG_bi⟩ := stripLadderMap_bilipschitz hL le_rfl hf hx hy hfx hfy hmin
  have hG_bd : EqOn G f B := fun z hz ↦ by
    dsimp only [G]; rw [hG_eq 0 (Or.inl hz), stripBridgeMap_of_boundary hz]
  have hstep : ∀ (u : ℤ → R2), (∀ m, ‖u m - xb m‖ ≤ L ^ 2) →
      ∀ k : ℤ, 2 * L ^ 2 ≤ u (k + 1) 0 - u k 0 := fun u hu k ↦ by
    have habs : ∀ m, |u m 0 - (m : ℝ) * q| ≤ L ^ 2 := fun m ↦ le_of_sq_le_sq (by
      have hsq := norm_sub_fin2_sq (u m) (xb m)
      simp only [xb, Matrix.cons_val_zero, Matrix.cons_val_one] at hsq
      rw [sq_abs]; linarith [pow_le_pow_left₀ (norm_nonneg _) (hu m) 2, sq_nonneg (u m 1 - 0)])
      (by positivity)
    have ha := abs_le.mp (habs k); have hb := abs_le.mp (habs (k + 1))
    rw [show ((k + 1 : ℤ) : ℝ) * q = (k : ℝ) * q + q by push_cast; ring] at hb; nlinarith
  have hx_step := hstep x hx_dist; have hy_step := hstep y hy_dist
  have hx_lt : ∀ k : ℤ, x k 0 < x (k + 1) 0 := fun k ↦ by nlinarith [hx_step k]
  have hy_lt : ∀ k : ℤ, y k 0 < y (k + 1) 0 := fun k ↦ by nlinarith [hy_step k]
  have hx_mono : StrictMono (fun k : ℤ ↦ x k 0) := strictMono_int_of_lt_succ hx_lt
  have hy_mono : StrictMono (fun k : ℤ ↦ y k 0) := strictMono_int_of_lt_succ hy_lt
  let P := stripTrapezium x y
  have hP := fun k ↦ stripTrapezium_coords_and_top hx hy hx_lt hy_lt k
  have hfr_sub_D : ∀ k : ℤ, frontier (P k) ⊆ P k ∩ D := fun k z hz ↦ by
    rw [(hP k).2.2.2] at hz; refine ⟨hz.1, ?_⟩
    rcases hz.2 with (hB | hL) | hR
    · exact Or.inl hB
    · exact Or.inr (mem_iUnion.mpr ⟨k, hL⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨k + 1, hR⟩)
  have hP_inter_D : ∀ k : ℤ, P k ∩ D = frontier (P k) := fun k ↦
    Subset.antisymm (fun z ⟨hzP, hzD⟩ ↦ by
      rw [(hP k).2.2.2]; refine ⟨hzP, ?_⟩
      rcases hzD with hB | hU
      · exact Or.inl (Or.inl hB)
      · obtain ⟨m, hm⟩ := mem_iUnion.mp hU
        obtain ⟨-, hm_eq, -⟩ := mem_segment_unit_strip (f := f) (hx m) (hy m) hm
        have hz0 : z 0 = (1 - z 1) * x m 0 + z 1 * y m 0 := by simpa using congrArg (· 0) hm_eq
        have hc := ((hP k).1 z).mp hzP
        rcases lt_trichotomy m k with hmk | rfl | hkm
        · exact absurd hc.2.1 (not_le.mpr (hz0 ▸ combo_lt_combo hc.1.1 hc.1.2
            (hx_mono hmk) (hy_mono hmk)))
        · exact Or.inl (Or.inr hm)
        · rcases eq_or_lt_of_le (Int.add_one_le_iff.mpr hkm) with rfl | hkm1
          · exact Or.inr hm
          · exact absurd hc.2.2 (not_le.mpr (hz0 ▸ combo_lt_combo hc.1.1 hc.1.2
              (hx_mono hkm1) (hy_mono hkm1)))) (hfr_sub_D k)
  have hP_inter_P : ∀ {k l : ℤ}, k ≠ l → P k ∩ P l ⊆ frontier (P k) ∩ frontier (P l) :=
    fun {k l} hkl z ⟨hzk, hzl⟩ ↦ by
      have hnot : ∀ m n : ℤ, m ≠ n → z ∈ P n → z ∉ interior (P m) := fun m n hmn hzn hzint ↦ by
        rw [(hP m).2.2.1] at hzint; have hcn := ((hP n).1 z).mp hzn
        rcases lt_or_gt_of_ne hmn with hlt | hgt
        · have := hx_mono.monotone (Int.add_one_le_iff.mpr hlt)
          have := hy_mono.monotone (Int.add_one_le_iff.mpr hlt)
          nlinarith [hzint.1.1, hzint.1.2, hzint.2.2, hcn.2.1]
        · have := hx_mono.monotone (Int.add_one_le_iff.mpr hgt)
          have := hy_mono.monotone (Int.add_one_le_iff.mpr hgt)
          nlinarith [hzint.1.1, hzint.1.2, hzint.2.1, hcn.2.2]
      exact ⟨⟨(hP k).2.1.closure_eq.symm ▸ hzk, hnot k l hkl hzl⟩,
        ⟨(hP l).2.1.closure_eq.symm ▸ hzl, hnot l k hkl.symm hzk⟩⟩
  set C : ℝ := 10 ^ 19 * L ^ 7; have hC_pos : 0 < C := by positivity
  have hG_le_C : 24 * L ^ 3 ≤ C := by
    have : 1 ≤ L ^ 4 := one_le_pow₀ hL; have : 0 ≤ L ^ 3 := by positivity
    dsimp only [C]; nlinarith [show L ^ 7 = L ^ 3 * L ^ 4 by ring]
  have hGk_ex : ∀ k : ℤ, ∃ T Gk : R2 → R2, BijOn T EuclideanSpace.unitSquare (P k) ∧
      SymmBiLipschitzOnWith (7 * q / 4) T EuclideanSpace.unitSquare ∧
      SymmBiLipschitzOnWith C Gk (P k) ∧ EqOn Gk G (frontier (P k)) := fun k ↦ by
    obtain ⟨T, hBij, -, hT_bi⟩ :=
      exists_stripTrapezium_bilipschitz hL le_rfl hx hy hx_dist hy_dist hxy_dist k
    have hfr_T : frontier (T '' EuclideanSpace.unitSquare) = frontier (P k) := by
      rw [hBij.image_eq]
    obtain ⟨Gk, hGk_bi, hGk_eq⟩ :=
      PaperLib.EuclideanSpace.exists_kovalev_deformedSquare_extension_five
        hT_bi (hG_bi.mono (hfr_T ▸ fun z hz ↦ (hfr_sub_D k hz).2) le_rfl)
    rw [hBij.image_eq] at hGk_bi; rw [hfr_T] at hGk_eq
    have hconst : 5 * 10 ^ 15 * (7 * q / 4) ^ 2 * (24 * L ^ 3) ≤ C := by
      dsimp only [q, C]; have hL7 : 0 ≤ L ^ 7 := by positivity
      linarith [show 5 * 10 ^ 15 * (7 * (4 * L ^ 2) / 4) ^ 2 * (24 * L ^ 3) =
        588 * 10 ^ 16 * L ^ 7 by ring]
    exact ⟨T, Gk, hBij, hT_bi, hGk_bi.mono Subset.rfl hconst, hGk_eq⟩
  choose T Gk hT_bij hT_bi hGk_bi hGk_eq using hGk_ex
  have hGk_int := fun k ↦ deformed_square_interior_props (hP k).2.1 (hT_bij k) (hT_bi k)
    (hGk_bi k) (hGk_eq k)
  have hGk_disj_D : ∀ k : ℤ, ∀ z ∈ D, z ∉ frontier (P k) → G z ∉ Gk k '' interior (P k) := by
    intro k z hzD hz_not_fr
    have hmiss : ∀ {E : Set R2}, z ∈ E → E ⊆ D → Disjoint E (frontier (P k)) →
        IsPreconnected E → ¬ Bornology.IsBounded E → G z ∉ Gk k '' interior (P k) :=
      fun {E} hzE hED hEdisj hEconn hEunbdd hmem ↦ by
        have hGE_unbdd : ¬ Bornology.IsBounded (G '' E) := fun hbd ↦ hEunbdd <| by
          obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hbd
          rw [isBounded_iff_forall_norm_le]
          refine ⟨‖z‖ + 24 * L ^ 3 * (M + ‖G z‖), fun w hw ↦ ?_⟩
          have h1 := hG_bi.dist_le_mul_dist_image (hED hw) (hED hzE)
          rw [dist_eq_norm, dist_eq_norm] at h1
          have := norm_sub_le (G w) (G z); have := hM _ (mem_image_of_mem G hw)
          have := norm_add_le z (w - z); rw [add_sub_cancel] at this
          nlinarith [hL, show 0 ≤ 24 * L ^ 3 by positivity]
        have hGE_fr : Disjoint (G '' E) (frontier (Gk k '' interior (P k))) := by
          rw [(hGk_int k).2.2.1, Set.disjoint_left]
          rintro _ ⟨w, hwE, rfl⟩ ⟨u, hu_fr, hGuw⟩
          exact Set.disjoint_left.mp hEdisj hwE
            ((hG_bi.injOn (hED hwE) (hfr_sub_D k hu_fr).2 hGuw.symm) ▸ hu_fr)
        exact hGE_unbdd ((hGk_int k).2.1.subset (preconnected_subset_open_of_disjoint_frontier
          (hGk_int k).1 (hEconn.image G (hG_bi.continuousOn.mono hED)) hGE_fr
          ⟨G z, mem_image_of_mem G hzE, hmem⟩))
    have hnot_fr : ∀ (c : ℝ) (hc : c = 0 ∨ c = 1) (t : ℝ),
        (c = 0 → t < x k 0 ∨ x (k + 1) 0 < t) → (c = 1 → t < y k 0 ∨ y (k + 1) 0 < t) →
        (!₂[t, c] : R2) ∉ frontier (P k) := fun c hc t h0 h1 hmem ↦ by
      have hco := ((hP k).1 _).mp ((hP k).2.2.2 ▸ hmem).1
      rcases hc with rfl | rfl
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, one_mul, zero_mul,
          add_zero] at hco; rcases h0 rfl with h | h <;> linarith [hco.2.1, hco.2.2]
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, zero_mul, one_mul,
          zero_add] at hco; rcases h1 rfl with h | h <;> linarith [hco.2.1, hco.2.2]
    have hray_ok : ∀ (c a s : ℝ) (hc : c = 0 ∨ c = 1) (hs : s ^ 2 = 1),
        (∀ t > 0, (c = 0 → a + s * t < x k 0 ∨ x (k + 1) 0 < a + s * t) ∧
          (c = 1 → a + s * t < y k 0 ∨ y (k + 1) 0 < a + s * t)) →
        let ray : Set R2 := (fun t : ℝ ↦ !₂[a + s * t, c]) '' Ioi 0
        ray ⊆ D ∧ Disjoint ray (frontier (P k)) ∧
          IsPreconnected ray ∧ ¬ Bornology.IsBounded ray :=
      fun c a s hc hs hdisj ↦ by
        obtain ⟨hB, hC, hU⟩ := horiz_ray_props c a s hc hs
        exact ⟨hB.trans subset_union_left, Set.disjoint_left.mpr fun _ ⟨t, ht, heq⟩ ↦ heq ▸
          hnot_fr c hc _ (hdisj t ht).1 (hdisj t ht).2, hC, hU⟩
    have hbd_case : ∀ (c aL aR : ℝ) (hc : c = 0 ∨ c = 1), z 1 = c →
        (c = 0 → aL = x k 0 ∧ aR = x (k + 1) 0) → (c = 1 → aL = y k 0 ∧ aR = y (k + 1) 0) →
        G z ∉ Gk k '' interior (P k) := fun c aL aR hc hzc h0 h1 ↦ by
      have hz_eq : z = !₂[z 0, c] := by ext i; fin_cases i <;> simp [hzc]
      have hout : z 0 < aL ∨ aR < z 0 := by
        by_contra h; push Not at h; apply hz_not_fr
        rw [(hP k).2.2.2]; refine ⟨((hP k).1 z).mpr ?_, Or.inl (Or.inl (by simpa [hzc] using hc))⟩
        rcases hc with rfl | rfl
        · obtain ⟨rfl, rfl⟩ := h0 rfl; simp [hzc, h.1, h.2]
        · obtain ⟨rfl, rfl⟩ := h1 rfl; simp [hzc, h.1, h.2]
      rcases hout with hlt | hgt
      · obtain ⟨hD, hF, hC, hU⟩ := hray_ok c aL (-1) hc (by norm_num) fun t ht ↦
          ⟨fun h ↦ Or.inl (by linarith [(h0 h).1]), fun h ↦ Or.inl (by linarith [(h1 h).1])⟩
        exact hmiss (by rw [hz_eq]; exact ⟨aL - z 0, sub_pos.mpr hlt, by
          ext i; fin_cases i <;> simp⟩) hD hF hC hU
      · obtain ⟨hD, hF, hC, hU⟩ := hray_ok c aR 1 hc (by norm_num) fun t ht ↦
          ⟨fun h ↦ Or.inr (by linarith [(h0 h).2]), fun h ↦ Or.inr (by linarith [(h1 h).2])⟩
        exact hmiss (by rw [hz_eq]; exact ⟨z 0 - aR, sub_pos.mpr hgt, by
          ext i; fin_cases i <;> simp⟩) hD hF hC hU
    rcases hzD with (hz0 | hz1) | hzU
    · exact hbd_case 0 (x k 0) (x (k + 1) 0) (Or.inl rfl) hz0 (fun _ ↦ ⟨rfl, rfl⟩)
        (fun h ↦ by norm_num at h)
    · exact hbd_case 1 (y k 0) (y (k + 1) 0) (Or.inr rfl) hz1 (fun h ↦ by norm_num at h)
        (fun _ ↦ ⟨rfl, rfl⟩)
    · obtain ⟨m, hm⟩ := mem_iUnion.mp hzU
      have hm_ne_k : m ≠ k := fun h ↦ by
        subst h; exact hz_not_fr ((hP m).2.2.2.symm ▸ ⟨(convex_convexHull ℝ _).segment_subset
          (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) hm,
          Or.inl (Or.inr hm)⟩)
      have hm_ne_k1 : m ≠ k + 1 := fun h ↦ by
        subst h; exact hz_not_fr ((hP k).2.2.2.symm ▸ ⟨(convex_convexHull ℝ _).segment_subset
          (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) hm, Or.inr hm⟩)
      have hseg_disj : Disjoint (segment ℝ (x m) (y m)) (frontier (P k)) := by
        rw [Set.disjoint_left]; intro w hw hfr
        have hco := ((hP k).1 w).mp ((hP k).2.2.2 ▸ hfr).1
        obtain ⟨-, hw_eq, -⟩ := mem_segment_unit_strip (f := f) (hx m) (hy m) hw
        have hw0 : w 0 = (1 - w 1) * x m 0 + w 1 * y m 0 := by simpa using congrArg (· 0) hw_eq
        rcases lt_or_gt_of_ne hm_ne_k with hlt | hgt
        · exact not_le.mpr (hw0 ▸ combo_lt_combo hco.1.1 hco.1.2 (hx_mono hlt) (hy_mono hlt))
            hco.2.1
        · have hgt1 : k + 1 < m := lt_of_le_of_ne (Int.add_one_le_iff.mpr hgt) hm_ne_k1.symm
          exact not_le.mpr (hw0 ▸ combo_lt_combo hco.1.1 hco.1.2 (hx_mono hgt1) (hy_mono hgt1))
            hco.2.2
      rcases lt_or_gt_of_ne hm_ne_k with hlt | hgt
      · obtain ⟨hD, hF, hC, hU⟩ := hray_ok 0 (x k 0) (-1) (Or.inl rfl) (by norm_num)
          fun t ht ↦ ⟨fun _ ↦ Or.inl (by linarith), fun h ↦ by norm_num at h⟩
        have hxm : x m ∈ (fun t : ℝ ↦ !₂[x k 0 + -1 * t, 0]) '' Ioi 0 :=
          ⟨x k 0 - x m 0, sub_pos.mpr (hx_mono hlt), by ext i; fin_cases i <;> simp [hx m]⟩
        exact hmiss (Or.inl hm) (union_subset (fun _ hw ↦ Or.inr (mem_iUnion.mpr ⟨m, hw⟩)) hD)
          (disjoint_union_left.mpr ⟨hseg_disj, hF⟩)
          ((convex_segment (x m) (y m)).isPreconnected.union'
            ⟨x m, left_mem_segment _ _ _, hxm⟩ hC) (fun hb ↦ hU (hb.subset subset_union_right))
      · have hgt1 : k + 1 < m := lt_of_le_of_ne (Int.add_one_le_iff.mpr hgt) hm_ne_k1.symm
        obtain ⟨hD, hF, hC, hU⟩ := hray_ok 0 (x (k + 1) 0) 1 (Or.inl rfl) (by norm_num)
          fun t ht ↦ ⟨fun _ ↦ Or.inr (by linarith), fun h ↦ by norm_num at h⟩
        have hxm : x m ∈ (fun t : ℝ ↦ !₂[x (k + 1) 0 + 1 * t, 0]) '' Ioi 0 :=
          ⟨x m 0 - x (k + 1) 0, sub_pos.mpr (hx_mono hgt1), by ext i; fin_cases i <;> simp [hx m]⟩
        exact hmiss (Or.inl hm) (union_subset (fun _ hw ↦ Or.inr (mem_iUnion.mpr ⟨m, hw⟩)) hD)
          (disjoint_union_left.mpr ⟨hseg_disj, hF⟩)
          ((convex_segment (x m) (y m)).isPreconnected.union'
            ⟨x m, left_mem_segment _ _ _, hxm⟩ hC) (fun hb ↦ hU (hb.subset subset_union_right))
  have hGk_D_img : ∀ k : ℤ, (Gk k '' P k) ∩ (G '' D) = Gk k '' (P k ∩ D) := fun k ↦
    Subset.antisymm (by
      rintro _ ⟨⟨u, huP, rfl⟩, ⟨v, hvD, hGv⟩⟩
      by_cases hu_int : u ∈ interior (P k)
      · exfalso; by_cases hv_fr : v ∈ frontier (P k)
        · exact hv_fr.2 (((hGk_bi k).injOn huP (hfr_sub_D k hv_fr).1
            (hGv.symm.trans (hGk_eq k hv_fr).symm)) ▸ hu_int)
        · exact hGk_disj_D k v hvD hv_fr (hGv ▸ mem_image_of_mem (Gk k) hu_int)
      · exact mem_image_of_mem (Gk k) (hfr_sub_D k ⟨(hP k).2.1.closure_eq.symm ▸ huP, hu_int⟩))
      (subset_inter (image_mono inter_subset_left) fun _ ⟨u, hu, heq⟩ ↦ by
        rw [← heq, hGk_eq k (hP_inter_D k ▸ hu)]; exact mem_image_of_mem G hu.2)
  let Hk : ℤ → R2 → R2 := fun k ↦ Set.gluePair (P k) (Gk k) G
  have hHk_compat : ∀ k : ℤ, EqOn (Gk k) G (P k ∩ D) := fun k z hz ↦ hGk_eq k (hP_inter_D k ▸ hz)
  have hHk_L : ∀ k, EqOn (Hk k) (Gk k) (P k) := fun k ↦ Set.eqOn_gluePair_left (P k) (Gk k) G
  have hHk_R : ∀ k, EqOn (Hk k) G D := fun k ↦ Set.eqOn_gluePair_right (hHk_compat k)
  have hHk_bi : ∀ k : ℤ, SymmBiLipschitzOnWith C (Hk k) (P k ∪ D) := fun k ↦
    Metric.symmBiLipschitzOnWith_union_of_frontier_subset (hHk_L k) (hHk_R k)
      (hGk_bi k) (hG_bi.mono Subset.rfl hG_le_C) (hfr_sub_D k) (hGk_D_img k)
  have hGk_int_disj : ∀ {k l : ℤ}, k ≠ l →
      Disjoint (Gk k '' interior (P k)) (Gk l '' interior (P l)) := fun {k l} hkl ↦ by
    have hdisj_fr : Disjoint (Gk l '' interior (P l)) (frontier (Gk k '' interior (P k))) := by
      rw [(hGk_int k).2.2.1, Set.disjoint_left]
      rintro _ ⟨u, hu_int, rfl⟩ ⟨v, hv_fr, hGv⟩
      by_cases hv_frl : v ∈ frontier (P l)
      · exact hv_frl.2 (((hGk_bi l).injOn (interior_subset hu_int) (hfr_sub_D l hv_frl).1
          (hGv.symm.trans (hGk_eq l hv_frl).symm)) ▸ hu_int)
      · exact hGk_disj_D l v (hfr_sub_D k hv_fr).2 hv_frl (hGv ▸ mem_image_of_mem (Gk l) hu_int)
    rw [Set.disjoint_left]; intro y hyk hyl
    have hconv_Pl : Convex ℝ (P l) := convex_convexHull ℝ _
    have hincl := preconnected_subset_open_of_disjoint_frontier (hGk_int k).1
      (hconv_Pl.interior.isPreconnected.image (Gk l)
        ((hGk_bi l).continuousOn.mono interior_subset)) hdisj_fr ⟨y, hyl, hyk⟩
    let ml : R2 := !₂[(x l 0 + x (l + 1) 0) / 2, 0]
    have hml_P : ml ∈ P l := ((hP l).1 ml).mpr <| by
      simp [ml]; constructor <;> linarith [hx_lt l]
    have hml_frl : ml ∈ frontier (P l) :=
      (hP l).2.2.2.symm ▸ ⟨hml_P, Or.inl (Or.inl (Or.inl rfl))⟩
    have hml_clk : G ml ∈ closure (Gk k '' interior (P k)) := closure_mono hincl <| by
      rw [← hGk_eq l hml_frl]
      exact ContinuousOn.image_closure (by rw [(hGk_int l).2.2.2]; exact (hGk_bi l).continuousOn)
        ⟨ml, (hGk_int l).2.2.2.symm ▸ hml_P, rfl⟩
    have hml_not_frk : ml ∉ frontier (P k) := fun hfrk ↦ by
      have hck := ((hP k).1 ml).mp ((hP k).2.2.2 ▸ hfrk).1
      simp only [ml, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, one_mul, zero_mul,
        add_zero] at hck
      rcases lt_or_gt_of_ne hkl with hlt | hgt
      · have := hx_mono.monotone (Int.add_one_le_iff.mpr hlt); linarith [hx_lt l, hck.2.2]
      · have := hx_mono.monotone (Int.add_one_le_iff.mpr hgt); linarith [hx_lt l, hck.2.1]
    exact hGk_disj_D k ml (Or.inl (Or.inl rfl)) hml_not_frk <| by
      by_contra hnot
      have hfr_mem : G ml ∈ frontier (Gk k '' interior (P k)) :=
        ⟨hml_clk, by rwa [(hGk_int k).1.interior_eq]⟩
      rw [(hGk_int k).2.2.1] at hfr_mem; obtain ⟨v, hv_frk, hGeq⟩ := hfr_mem
      exact hml_not_frk ((hG_bi.injOn (Or.inl (Or.inl (rfl : ml 1 = 0)))
        (hfr_sub_D k hv_frk).2 hGeq.symm) ▸ hv_frk)
  have hcompat_P : Set.PairwiseEqOn P Gk := by
    rw [Set.pairwiseEqOn_iff]; intro k l z hzk hzl
    by_cases hkl : k = l
    · subst hkl; rfl
    · have hfr := hP_inter_P hkl ⟨hzk, hzl⟩; rw [hGk_eq k hfr.1, hGk_eq l hfr.2]
  let F := Set.glueFamily P Gk f
  have hF_eq : ∀ k : ℤ, EqOn F (Gk k) (P k) := fun k _ hz ↦ Set.glueFamily_of_mem hcompat_P hz
  have hpair_F : ∀ k l : ℤ, SymmBiLipschitzOnWith C F (P k ∪ P l) := fun k l ↦ by
    by_cases hkl : k = l
    · subst hkl; rw [union_self]; exact (hGk_bi k).congr (hF_eq k).symm
    · have hcompat_kl : EqOn (Gk k) (Hk l) (P k ∩ (P l ∪ D)) := by
        rintro z ⟨hzk, hzl | hzD⟩
        · rw [hHk_L l hzl]; exact hcompat_P k l ⟨hzk, hzl⟩
        · rw [hHk_R l hzD]; exact hHk_compat k ⟨hzk, hzD⟩
      have himg_kl : (Gk k '' P k) ∩ (Hk l '' (P l ∪ D)) = Gk k '' (P k ∩ (P l ∪ D)) :=
        Subset.antisymm (by
          rintro _ ⟨⟨u, huP, rfl⟩, ⟨v, hvPl | hvD, hHlv⟩⟩
          · rw [hHk_L l hvPl] at hHlv
            by_cases hu_int : u ∈ interior (P k)
            · exfalso; by_cases hv_int : v ∈ interior (P l)
              · exact Set.disjoint_left.mp (hGk_int_disj hkl)
                  (mem_image_of_mem (Gk k) hu_int) (hHlv ▸ mem_image_of_mem (Gk l) hv_int)
              · have hv_frl : v ∈ frontier (P l) := ⟨(hP l).2.1.closure_eq.symm ▸ hvPl, hv_int⟩
                rw [hGk_eq l hv_frl] at hHlv
                by_cases hv_frk : v ∈ frontier (P k)
                · exact hv_frk.2 (((hGk_bi k).injOn huP (hfr_sub_D k hv_frk).1
                    (hHlv.symm.trans (hGk_eq k hv_frk).symm)) ▸ hu_int)
                · exact hGk_disj_D k v (hfr_sub_D l hv_frl).2 hv_frk
                    (hHlv ▸ mem_image_of_mem (Gk k) hu_int)
            · exact mem_image_of_mem (Gk k)
                ⟨huP, Or.inr (hfr_sub_D k ⟨(hP k).2.1.closure_eq.symm ▸ huP, hu_int⟩).2⟩
          · rw [hHk_R l hvD] at hHlv
            have hmem : Gk k u ∈ (Gk k '' P k) ∩ (G '' D) :=
              ⟨mem_image_of_mem (Gk k) huP, v, hvD, hHlv⟩
            rw [hGk_D_img k] at hmem; obtain ⟨w, ⟨hwP, hwD⟩, hGkw⟩ := hmem
            exact ⟨w, ⟨hwP, Or.inr hwD⟩, hGkw⟩)
          (subset_inter (image_mono inter_subset_left) fun _ ⟨u, hu, heq⟩ ↦ by
            rw [← heq, hcompat_kl hu]; exact mem_image_of_mem (Hk l) hu.2)
      have hHkl := Metric.symmBiLipschitzOnWith_union_of_frontier_subset
        (Set.eqOn_gluePair_left (P k) (Gk k) (Hk l)) (Set.eqOn_gluePair_right hcompat_kl)
        (hGk_bi k) (hHk_bi l) (fun z hz ↦ ⟨(hfr_sub_D k hz).1, Or.inr (hfr_sub_D k hz).2⟩) himg_kl
      refine (hHkl.mono (union_subset_union_right (P k) subset_union_left) le_rfl).congr ?_
      rintro z (hzk | hzl)
      · rw [Set.gluePair_of_mem_left hzk, hF_eq k hzk]
      · rw [Set.eqOn_gluePair_right hcompat_kl (Or.inl hzl), hHk_L l hzl, hF_eq l hzl]
  have hcov : (⋃ k : ℤ, P k) = {z : R2 | 0 ≤ z 1 ∧ z 1 ≤ 1} := by
    refine Subset.antisymm (iUnion_subset fun k z hz ↦ (((hP k).1 z).mp hz).1) fun z hz ↦ ?_
    let ts : ℤ → ℝ := fun k ↦ (1 - z 1) * x k 0 + z 1 * y k 0
    have hts_step : ∀ k : ℤ, 2 * L ^ 2 ≤ ts k - ts (k - 1) := fun k ↦ by
      have hx' := hx_step (k - 1); have hy' := hy_step (k - 1)
      rw [sub_add_cancel] at hx' hy'; dsimp only [ts]; nlinarith [hz.1, hz.2]
    have hmem : z 0 ∈ ⋃ k : ℤ, Icc (ts (k - 1)) (ts k) := by
      rw [Metric.iUnion_Icc_eq_univ_of_sub_ge (by positivity : 0 < 2 * L ^ 2)
        (fun k ↦ by nlinarith [hts_step k]) hts_step]; trivial
    obtain ⟨m, hm⟩ := mem_iUnion.mp hmem
    refine mem_iUnion.mpr ⟨m - 1, ((hP (m - 1)).1 z).mpr ?_⟩
    rw [sub_add_cancel]; exact ⟨hz, hm.1, hm.2⟩
  refine ⟨F, hcov ▸ Metric.symmBiLipschitzOnWith_iUnion_of_pairwise hC_pos hpair_F, fun z hz ↦ ?_⟩
  have hz_strip : z ∈ ⋃ k : ℤ, P k := hcov.symm ▸
    (by rcases hz with h0 | h1 <;> [exact ⟨h0.ge, by linarith⟩; exact ⟨by linarith, h1.le⟩])
  obtain ⟨k, hzk⟩ := mem_iUnion.mp hz_strip
  rw [hF_eq k hzk, hGk_eq k ((hP k).2.2.2.symm ▸ ⟨hzk, Or.inl (Or.inl hz)⟩), hG_bd hz]

private lemma symmBiLipschitzOnWith_smul_conj {L c : ℝ} (hc : 0 < c) {f : R2 → R2} {S T : Set R2}
    (hf : SymmBiLipschitzOnWith L f S) (hmaps : ∀ x ∈ T, c • x ∈ S) :
    SymmBiLipschitzOnWith L (fun x ↦ c⁻¹ • f (c • x)) T := by
  rw [symmBiLipschitzOnWith_iff_norm]; refine ⟨hf.pos, fun x hx y hy ↦ ?_⟩
  have hfg : ‖c⁻¹ • f (c • x) - c⁻¹ • f (c • y)‖ = c⁻¹ * ‖f (c • x) - f (c • y)‖ := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
  have hxy : ‖c • x - c • y‖ = c * ‖x - y‖ := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hc.le]
  have hlo := hf.inv_mul_dist_le (hmaps x hx) (hmaps y hy)
  have hhi := hf.dist_le_mul (hmaps x hx) (hmaps y hy)
  rw [dist_eq_norm, dist_eq_norm, hxy] at hlo hhi; rw [hfg]; constructor
  · calc L⁻¹ * ‖x - y‖ = c⁻¹ * (L⁻¹ * (c * ‖x - y‖)) := by field_simp [hc.ne']
      _ ≤ c⁻¹ * ‖f (c • x) - f (c • y)‖ := mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hc.le)
  · calc c⁻¹ * ‖f (c • x) - f (c • y)‖ ≤ c⁻¹ * (L * (c * ‖x - y‖)) :=
          mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr hc.le)
      _ = L * ‖x - y‖ := by field_simp [hc.ne']

/-- For `L ≥ 1`, `h > 0`, and any symmetrically `L`-bi-Lipschitz mapping `f : ℝ² → ℝ²` on the strip
boundary `{z | z 1 = 0 ∨ z 1 = h}`, there exists a symmetrically `(10 ^ 19 * L ^ 7)`-bi-Lipschitz
mapping `F : ℝ² → ℝ²` on the closed strip `{z | 0 ≤ z 1 ∧ z 1 ≤ h}` extending `f`. -/
theorem exists_strip_extension {L h : ℝ} (hL : 1 ≤ L) (hh : 0 < h)
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf : SymmBiLipschitzOnWith L f {z : EuclideanSpace ℝ (Fin 2) | z 1 = 0 ∨ z 1 = h}) :
    ∃ F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      SymmBiLipschitzOnWith (10 ^ 19 * L ^ 7) F
        {z : EuclideanSpace ℝ (Fin 2) | 0 ≤ z 1 ∧ z 1 ≤ h} ∧
      EqOn F f {z : EuclideanSpace ℝ (Fin 2) | z 1 = 0 ∨ z 1 = h} := by
  have hg : SymmBiLipschitzOnWith L (fun x ↦ h⁻¹ • f (h • x))
      {z : R2 | z 1 = 0 ∨ z 1 = 1} :=
    symmBiLipschitzOnWith_smul_conj hh hf fun x hx ↦ by
      rcases hx with h0 | h1 <;> [exact Or.inl (by simp [h0]); exact Or.inr (by simp [h1])]
  obtain ⟨G, hG_bi, hG_eq⟩ := exists_strip_extension_unit hL hg
  have hF_bi := symmBiLipschitzOnWith_smul_conj (inv_pos.mpr hh) hG_bi
    (T := {z : R2 | 0 ≤ z 1 ∧ z 1 ≤ h}) fun x hx ↦
      ⟨by simp [mul_nonneg (inv_nonneg.mpr hh.le) hx.1],
        by simp [← div_eq_inv_mul, (div_le_one hh).mpr hx.2]⟩
  simp only [inv_inv] at hF_bi
  refine ⟨fun x ↦ h • G (h⁻¹ • x), hF_bi, fun x hx ↦ ?_⟩
  have hx' : h⁻¹ • x ∈ {z : R2 | z 1 = 0 ∨ z 1 = 1} := by
    rcases hx with h0 | h1
    · exact Or.inl (by simp [h0])
    · exact Or.inr (by simp [h1, inv_mul_cancel₀ hh.ne'])
  dsimp only; rw [hG_eq hx', smul_smul, mul_inv_cancel₀ hh.ne', one_smul,
    smul_smul, mul_inv_cancel₀ hh.ne', one_smul]

end Papers.arxiv_2410_22294
