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

public import PaperLib.Analysis.PlanarBiLipschitz.Basic
public import PaperLib.Analysis.PlanarBiLipschitz.DiskToSquare
public import PaperLib.Topology.MetricSpace.SeparatedSet
public import Mathlib.Analysis.Convex.Segment

import PaperLib.Analysis.PlanarBiLipschitz.PiecewiseAffine

/-!
# Periodic Square-Wave Curve and Lattice Square Preimages (`arXiv:2410.22294`)

This module constructs the periodic square-wave curve `sepPhi` (`φ : ℝ → ℝ²`), its fundamental
period `sepPsi` (`ψ`), the shifted lattice anchors `sepAnchor` (`q_x ∈ (rℤ \ 4rℤ) × rℤ`), and the
associated `ℓ_∞`-squares `sepSquare` (`Q_x = cl B_∞(q_x, 4r)`) from Section 4 of Dymond and Kaluža
(`arXiv:2410.22294`, `2d_p.tex`), proving under standard Lean axioms
that `sepPhi w (s / 100)` is `(w / (s / 100))`-bi-Lipschitz and meets each square `Q_x` in a single
vertical interior segment `[a_x, b_x]`.

## Main declarations

- `Papers.arxiv_2410_22294.sepNode`, `Papers.arxiv_2410_22294.sepPhi`,
  `Papers.arxiv_2410_22294.sepPsi`: node sequence, periodic square-wave curve, and single period.
- `Papers.arxiv_2410_22294.sepPhi_period_shift`,
  `Papers.arxiv_2410_22294.abs_sepPhi_zero_sub_le`,
  `Papers.arxiv_2410_22294.symmBiLipschitzWith_sepPhi`: periodicity, horizontal displacement, and
  global symmetric `(w / (s / 100))`-bi-Lipschitz bound for `sepPhi`.
- `Papers.arxiv_2410_22294.sepAnchor`, `Papers.arxiv_2410_22294.sepSquare`,
  `Papers.arxiv_2410_22294.sepEntry`, `Papers.arxiv_2410_22294.sepExit`: lattice anchors,
  `ℓ_∞`-squares, and vertical-leg entry/exit parameters.
- `Papers.arxiv_2410_22294.sepAnchor_spec`,
  `Papers.arxiv_2410_22294.dist_sepSquare_gt_eighty_mul`,
  `Papers.arxiv_2410_22294.sepPhi_entry_exit_spec`,
  `Papers.arxiv_2410_22294.sepPhi_preimage_sepSquare_spec`: anchor approximation, pairwise square
  separation, and preimage interval characterization.

## Source correspondence

- `2d_p.tex` (`arXiv:2410.22294`):
  Section 4 (`2d_p.tex:629`),
  Section 4, Claim 2 (`2d_p.tex:716-725`).

## Formalization Notes

None.
-/

public section

open EuclideanSpace Function Metric Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2410_22294

/-! ### Planar Norm, Segment Box, and Piecewise-Affine Helpers -/

private lemma norm_sq_eq (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
  simp [Real.norm_eq_abs, sq_abs]

private lemma inner_eq (x y : EuclideanSpace ℝ (Fin 2)) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma abs_coord_le_norm (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : |x i| ≤ ‖x‖ :=
  (abs_apply_le_supNorm x i).trans (supNorm_le_norm x)

private lemma norm_vec2_zero_right (a : ℝ) :
    ‖(!₂[a, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2))‖ = |a| :=
  sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _) |>.mp (by rw [norm_sq_eq]; simp [sq_abs])

private lemma coord_mem_segment {u v z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ segment ℝ u v)
    (i : Fin 2) : min (u i) (v i) ≤ z i ∧ z i ≤ max (u i) (v i) := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  have hval : (a • u + b • v) i = a * u i + b * v i := rfl
  rw [hval]
  refine ⟨?_, ?_⟩
  · calc min (u i) (v i) = (a + b) * min (u i) (v i) := by rw [hab, one_mul]
      _ = a * min (u i) (v i) + b * min (u i) (v i) := add_mul a b _
      _ ≤ a * u i + b * v i := add_le_add
          (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
          (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)
  · calc a * u i + b * v i ≤ a * max (u i) (v i) + b * max (u i) (v i) := add_le_add
          (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
      _ = (a + b) * max (u i) (v i) := (add_mul a b _).symm
      _ = max (u i) (v i) := by rw [hab, one_mul]

/-- Doubly infinite piecewise-affine planar curve interpolating vertices `v k ∈ ℝ²` across node
intervals `[p (k - 1), p k]` via `Set.glueFamily`. -/
noncomputable def sepPwAffine (p : ℤ → ℝ) (v : ℤ → EuclideanSpace ℝ (Fin 2)) :
    ℝ → EuclideanSpace ℝ (Fin 2) :=
  Set.glueFamily (fun k : ℤ ↦ Icc (p (k - 1)) (p k))
    (fun k s ↦ ((p k - s) / (p k - p (k - 1))) • v (k - 1) +
      ((s - p (k - 1)) / (p k - p (k - 1))) • v k) (fun _ ↦ 0)

/-- When `p (k - 1) < p k` for all `k : ℤ`, `sepPwAffine p v` evaluates to `v k` at `p k`, is
affine on each interval `[p (k - 1), p k]`, and maps `[p (k - 1), p k]` into the closed segment
`segment ℝ (v (k - 1)) (v k)`. -/
theorem sepPwAffine_spec {p : ℤ → ℝ} {v : ℤ → EuclideanSpace ℝ (Fin 2)}
    (hp_lt : ∀ k : ℤ, p (k - 1) < p k) :
    (∀ k : ℤ, sepPwAffine p v (p k) = v k) ∧
    (∀ k : ℤ, ∀ s ∈ Icc (p (k - 1)) (p k),
      sepPwAffine p v s = ((p k - s) / (p k - p (k - 1))) • sepPwAffine p v (p (k - 1)) +
        ((s - p (k - 1)) / (p k - p (k - 1))) • sepPwAffine p v (p k)) ∧
    (∀ k : ℤ, ∀ s ∈ Icc (p (k - 1)) (p k), sepPwAffine p v s ∈ segment ℝ (v (k - 1)) (v k)) := by
  have hp_mono := Metric.strictMono_of_pred_lt hp_lt
  let piece : ℤ → ℝ → EuclideanSpace ℝ (Fin 2) := fun k s ↦
    ((p k - s) / (p k - p (k - 1))) • v (k - 1) + ((s - p (k - 1)) / (p k - p (k - 1))) • v k
  have hlt : ∀ {j k : ℤ} {s : ℝ}, j < k → s ∈ Icc (p (j - 1)) (p j) →
      s ∈ Icc (p (k - 1)) (p k) → piece j s = piece k s := fun {j k s} hjk hsj hsk ↦ by
    have hle : p j ≤ p (k - 1) := hp_mono.monotone (by omega)
    have hse : s = p j := le_antisymm hsj.2 (hle.trans hsk.1)
    have hke : j = k - 1 := hp_mono.injective (le_antisymm hle (hse ▸ hsk.1))
    simp [piece, hse, hke, div_self (sub_pos.mpr (hp_lt _)).ne']
  have hcompat : PairwiseEqOn (fun k : ℤ ↦ Icc (p (k - 1)) (p k)) piece :=
    fun j k s ⟨hj, hk⟩ ↦ by
      rcases lt_trichotomy j k with h | rfl | h
      · exact hlt h hj hk
      · rfl
      · exact (hlt h hk hj).symm
  have hmem : ∀ k : ℤ, ∀ s ∈ Icc (p (k - 1)) (p k), sepPwAffine p v s = piece k s :=
    fun k s hs ↦ glueFamily_of_mem hcompat hs
  have hnode : ∀ k : ℤ, sepPwAffine p v (p k) = v k := fun k ↦ by
    rw [hmem k (p k) ⟨(hp_lt k).le, le_rfl⟩]
    simp [piece, div_self (sub_pos.mpr (hp_lt k)).ne']
  refine ⟨hnode, fun k s hs ↦ by rw [hmem k s hs, hnode (k - 1), hnode k], fun k s hs ↦ ?_⟩
  have hdt := sub_pos.mpr (hp_lt k)
  exact ⟨(p k - s) / (p k - p (k - 1)), (s - p (k - 1)) / (p k - p (k - 1)),
    div_nonneg (sub_nonneg.mpr hs.2) hdt.le, div_nonneg (sub_nonneg.mpr hs.1) hdt.le,
    by rw [← add_div, sub_add_sub_cancel, div_self hdt.ne'], (hmem k s hs).symm⟩

/-! ### Base Square-Wave Period `ψ`, Nodes `p_n`, and Periodic Extension `φ` -/

/-- Node sequence `p_k` for the periodic square-wave curve of height `w` and grid scale `r`,
satisfying `sepNode w r (4 * n + l) = 16 * n * r + sepNode w r l`. -/
noncomputable def sepNode (w r : ℝ) (k : ℤ) : ℝ :=
  8 * ((k / 2 : ℤ) : ℝ) * r + if k % 2 = 0 then 0 else 8 * w * r / (w + 8 * r)

/-- Four-step periodicity identity `sepNode w r (4 * n + l) = 16 * n * r + sepNode w r l`. -/
theorem sepNode_four_mul_add (w r : ℝ) (n l : ℤ) :
    sepNode w r (4 * n + l) = 16 * (n : ℝ) * r + sepNode w r l := by
  simp only [sepNode, show (4 * n + l) / 2 = 2 * n + l / 2 by omega,
    show (4 * n + l) % 2 = l % 2 by omega, Int.cast_add, Int.cast_mul, Int.cast_ofNat]; ring

/-- Planar vertex sequence `v_k ∈ ℝ × {0, w}` of the periodic square-wave curve at height `w` and
grid scale `r`. -/
noncomputable def sepVertex (w r : ℝ) (k : ℤ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[8 * ((k / 2 : ℤ) : ℝ) * r, if k % 4 = 1 ∨ k % 4 = 2 then w else 0]

@[simp]
theorem sepVertex_apply_zero (w r : ℝ) (k : ℤ) :
    sepVertex w r k 0 = 8 * ((k / 2 : ℤ) : ℝ) * r := by
  rfl

@[simp]
theorem sepVertex_apply_one (w r : ℝ) (k : ℤ) :
    sepVertex w r k 1 = if k % 4 = 1 ∨ k % 4 = 2 then w else 0 := by
  rfl

/-- Periodic square-wave curve `φ : ℝ → ℝ²` of strip height `w` and grid scale `r`, interpolating
`sepVertex w r` across the node sequence `sepNode w r`. -/
noncomputable def sepPhi (w r : ℝ) : ℝ → EuclideanSpace ℝ (Fin 2) :=
  sepPwAffine (sepNode w r) (sepVertex w r)

/-- Base square-wave period `ψ : ℝ → ℝ²` clamped to `[0, 16 * r]`. -/
noncomputable def sepPsi (w r t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  sepPhi w r (max 0 (min (16 * r) t))

/-- Positivity of node increments, strict monotonicity of `sepNode w r`, and interval covering of
`ℝ` by `[sepNode w r (k - 1), sepNode w r k]` for `w > 0` and `r > 0`. -/
theorem sepNode_step {w r : ℝ} (hw : 0 < w) (hr : 0 < r) :
    let p₁ := 8 * w * r / (w + 8 * r)
    0 < p₁ ∧ p₁ < 8 * r ∧ (∀ k : ℤ, sepNode w r (k - 1) < sepNode w r k) ∧
    (∀ t : ℝ, ∃ k : ℤ, t ∈ Icc (sepNode w r (k - 1)) (sepNode w r k)) := by
  have hden : 0 < w + 8 * r := by positivity
  set p₁ := 8 * w * r / (w + 8 * r)
  have hp₁0 : 0 < p₁ := by positivity
  have hp₁8 : p₁ < 8 * r := by rw [div_lt_iff₀ hden]; nlinarith
  have hdiff : ∀ k : ℤ, sepNode w r k - sepNode w r (k - 1) =
      if k % 2 = 1 then p₁ else 8 * r - p₁ := fun k ↦ by
    rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
    · simp only [sepNode, show (2 * m - 1) / 2 = m - 1 by omega,
        show (2 * m - 1) % 2 = 1 by omega, show (2 * m) / 2 = m by omega,
        show (2 * m) % 2 = 0 by omega, ↓reduceIte, one_ne_zero, zero_ne_one, Int.cast_sub,
        Int.cast_one]; ring
    · simp only [sepNode, show (2 * m + 1 - 1) / 2 = m by omega,
        show (2 * m + 1 - 1) % 2 = 0 by omega, show (2 * m + 1) / 2 = m by omega,
        show (2 * m + 1) % 2 = 1 by omega, ↓reduceIte, one_ne_zero]; ring
  have hlt : ∀ k : ℤ, sepNode w r (k - 1) < sepNode w r k := fun k ↦ by
    have := hdiff k; split_ifs at this <;> linarith
  have hmin : ∀ k : ℤ, min p₁ (8 * r - p₁) ≤ sepNode w r k - sepNode w r (k - 1) := fun k ↦ by
    rw [hdiff k]; split_ifs <;> [exact min_le_left _ _; exact min_le_right _ _]
  exact ⟨hp₁0, hp₁8, hlt, fun t ↦ mem_iUnion.mp
    ((Metric.iUnion_Icc_eq_univ_of_sub_ge (lt_min hp₁0 (sub_pos.mpr hp₁8)) hlt hmin) ▸ mem_univ t)⟩

/-- Node evaluation, affine interpolation, and segment membership for `sepPhi w r`. -/
theorem sepPhi_pwAffine_spec {w r : ℝ} (hw : 0 < w) (hr : 0 < r) :
    (∀ k : ℤ, sepPhi w r (sepNode w r k) = sepVertex w r k) ∧
    (∀ k : ℤ, ∀ t ∈ Icc (sepNode w r (k - 1)) (sepNode w r k),
      sepPhi w r t = ((sepNode w r k - t) / (sepNode w r k - sepNode w r (k - 1))) •
          sepPhi w r (sepNode w r (k - 1)) +
        ((t - sepNode w r (k - 1)) / (sepNode w r k - sepNode w r (k - 1))) •
          sepPhi w r (sepNode w r k)) ∧
    (∀ k : ℤ, ∀ t ∈ Icc (sepNode w r (k - 1)) (sepNode w r k),
      sepPhi w r t ∈ segment ℝ (sepPhi w r (sepNode w r (k - 1)))
        (sepPhi w r (sepNode w r k))) := by
  obtain ⟨hnode, haff, hseg⟩ := sepPwAffine_spec (v := sepVertex w r) (sepNode_step hw hr).2.2.1
  refine ⟨hnode, haff, fun k t ht ↦ ?_⟩
  rw [sepPhi, hnode (k - 1), hnode k]
  exact hseg k t ht

/-- Periodic shift identity `sepPhi w r (16 * n * r + t) = (16 * n * r + sepPsi₁(t), sepPsi₂(t))`
for `t ∈ [0, 16 * r]`. -/
theorem sepPhi_period_shift {w r : ℝ} (hw : 0 < w) (hr : 0 < r) (n : ℤ)
    {t : ℝ} (ht : t ∈ Icc 0 (16 * r)) :
    sepPhi w r (16 * (n : ℝ) * r + t) =
      !₂[16 * (n : ℝ) * r + sepPsi w r t 0, sepPsi w r t 1] := by
  obtain ⟨-, -, hp_lt, hcov⟩ := sepNode_step hw hr
  obtain ⟨hnode, haff, -⟩ := sepPhi_pwAffine_spec hw hr
  obtain ⟨k, hk⟩ := hcov t
  have hψt : sepPsi w r t = sepPhi w r t := by simp [sepPsi, min_eq_right ht.2, max_eq_right ht.1]
  have hk' : 16 * (n : ℝ) * r + t ∈
      Icc (sepNode w r (4 * n + k - 1)) (sepNode w r (4 * n + k)) := by
    rw [show 4 * n + k - 1 = 4 * n + (k - 1) by omega, sepNode_four_mul_add, sepNode_four_mul_add]
    exact ⟨by linarith [hk.1], by linarith [hk.2]⟩
  have hvs : ∀ m : ℤ, sepVertex w r (4 * n + m) = !₂[16 * (n : ℝ) * r, 0] + sepVertex w r m :=
    fun m ↦ by
      simp only [sepVertex, show (4 * n + m) / 2 = 2 * n + m / 2 by omega,
        show (4 * n + m) % 4 = m % 4 by omega, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
      ext i; fin_cases i <;> [(simp; ring); simp]
  rw [hψt, haff k t hk, haff (4 * n + k) _ hk', hnode, hnode, hnode, hnode,
    show 4 * n + k - 1 = 4 * n + (k - 1) by omega, sepNode_four_mul_add, sepNode_four_mul_add,
    hvs, hvs]
  have hd : sepNode w r k - sepNode w r (k - 1) ≠ 0 := (sub_pos.mpr (hp_lt k)).ne'
  set α := (sepNode w r k - t) / (sepNode w r k - sepNode w r (k - 1))
  set β := (t - sepNode w r (k - 1)) / (sepNode w r k - sepNode w r (k - 1))
  rw [show (16 * (n : ℝ) * r + sepNode w r k - (16 * (n : ℝ) * r + t)) /
        (16 * (n : ℝ) * r + sepNode w r k - (16 * (n : ℝ) * r + sepNode w r (k - 1))) = α by
      simp only [α]; congr 1 <;> ring,
    show (16 * (n : ℝ) * r + t - (16 * (n : ℝ) * r + sepNode w r (k - 1))) /
        (16 * (n : ℝ) * r + sepNode w r k - (16 * (n : ℝ) * r + sepNode w r (k - 1))) = β by
      simp only [β]; congr 1 <;> ring]
  have h1 : α + β = 1 := by simp only [α, β]; field_simp [hd]; ring
  ext i; fin_cases i <;> [simp; simp]; linear_combination 16 * (n : ℝ) * r * h1

/-- Horizontal displacement bound `|sepPhi w r t 0 - t| ≤ 8 * r` and vertical strip confinement
`0 ≤ sepPhi w r t 1 ≤ w` for all `t : ℝ`. -/
theorem abs_sepPhi_zero_sub_le {w r : ℝ} (hw : 0 < w) (hr : 0 < r) (t : ℝ) :
    |sepPhi w r t 0 - t| ≤ 8 * r ∧ 0 ≤ sepPhi w r t 1 ∧ sepPhi w r t 1 ≤ w := by
  obtain ⟨hp₁0, hp₁8, hp_lt, hcov⟩ := sepNode_step hw hr
  obtain ⟨hnode, haff, -⟩ := sepPhi_pwAffine_spec hw hr
  obtain ⟨k, hk⟩ := hcov t
  have hdt := sub_pos.mpr (hp_lt k)
  have hvd : ∀ m : ℤ, |sepVertex w r m 0 - sepNode w r m| ≤ 8 * r ∧
      0 ≤ sepVertex w r m 1 ∧ sepVertex w r m 1 ≤ w := fun m ↦ by
    simp only [sepVertex_apply_zero, sepVertex_apply_one, sepNode]
    refine ⟨?_, by split_ifs <;> linarith, by split_ifs <;> linarith⟩
    split_ifs
    · simp [hr.le]
    · rw [sub_add_cancel_left, abs_neg, abs_of_pos hp₁0]; exact hp₁8.le
  rw [haff k t hk, hnode, hnode]
  set α := (sepNode w r k - t) / (sepNode w r k - sepNode w r (k - 1))
  set β := (t - sepNode w r (k - 1)) / (sepNode w r k - sepNode w r (k - 1))
  have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr hk.2) hdt.le
  have hβ0 : 0 ≤ β := div_nonneg (sub_nonneg.mpr hk.1) hdt.le
  have hαβ : α + β = 1 := by simp only [α, β]; field_simp [hdt.ne']; ring
  obtain ⟨hd1, hlo1, hhi1⟩ := hvd (k - 1); obtain ⟨hd2, hlo2, hhi2⟩ := hvd k
  change |α * sepVertex w r (k - 1) 0 + β * sepVertex w r k 0 - t| ≤ 8 * r ∧
    0 ≤ α * sepVertex w r (k - 1) 1 + β * sepVertex w r k 1 ∧
    α * sepVertex w r (k - 1) 1 + β * sepVertex w r k 1 ≤ w
  refine ⟨?_, by nlinarith, by nlinarith⟩
  rw [show α * sepVertex w r (k - 1) 0 + β * sepVertex w r k 0 - t =
      α * (sepVertex w r (k - 1) 0 - sepNode w r (k - 1)) +
      β * (sepVertex w r k 0 - sepNode w r k) by simp only [α, β]; field_simp [hdt.ne']; ring]
  exact (abs_add_le _ _).trans (by
    rw [abs_mul, abs_mul, abs_of_nonneg hα0, abs_of_nonneg hβ0]; nlinarith)

/-- Coarse lower bound `|s₂ - s₁| - 16 * r ≤ ‖sepPhi w r s₂ - sepPhi w r s₁‖` derived from the
horizontal displacement bound of `sepPhi`. -/
theorem sepPhi_far_lb {w r : ℝ} (hw : 0 < w) (hr : 0 < r) (s₁ s₂ : ℝ) :
    |s₂ - s₁| - 16 * r ≤ ‖sepPhi w r s₂ - sepPhi w r s₁‖ := by
  have hd1 := (abs_sepPhi_zero_sub_le hw hr s₁).1
  have hd2 := (abs_sepPhi_zero_sub_le hw hr s₂).1
  have h1 : |(s₂ - s₁) - (sepPhi w r s₂ 0 - sepPhi w r s₁ 0)| ≤ 16 * r := by
    rw [show (s₂ - s₁) - (sepPhi w r s₂ 0 - sepPhi w r s₁ 0) =
      (s₂ - sepPhi w r s₂ 0) + (sepPhi w r s₁ 0 - s₁) by ring]
    exact (abs_add_le _ _).trans (by rw [abs_sub_comm s₂]; linarith)
  have htri := abs_sub_abs_le_abs_sub (s₂ - s₁) (sepPhi w r s₂ 0 - sepPhi w r s₁ 0)
  have hle : |s₂ - s₁| - 16 * r ≤ |(sepPhi w r s₂ - sepPhi w r s₁) 0| := by
    rw [PiLp.sub_apply]; linarith
  exact hle.trans (abs_coord_le_norm (sepPhi w r s₂ - sepPhi w r s₁) 0)

/-- Constant segment speed `(w + 8 * r) / (8 * r)` of `sepPhi w r` across every node interval
`[sepNode w r (k - 1), sepNode w r k]`. -/
theorem sepPhi_speed {w r : ℝ} (hw : 0 < w) (hr : 0 < r) (k : ℤ) :
    ‖sepPhi w r (sepNode w r k) - sepPhi w r (sepNode w r (k - 1))‖ /
      (sepNode w r k - sepNode w r (k - 1)) = (w + 8 * r) / (8 * r) := by
  have hden : 0 < w + 8 * r := by positivity
  obtain ⟨-, hp₁8, -, -⟩ := sepNode_step hw hr
  obtain ⟨hnode, -, -⟩ := sepPhi_pwAffine_spec hw hr
  rw [hnode k, hnode (k - 1)]
  rcases Int.even_or_odd' (k - 1) with ⟨q, hq | hq⟩
  · have hk : k = 2 * q + 1 := by omega
    rw [show sepNode w r k - sepNode w r (k - 1) = 8 * w * r / (w + 8 * r) by
        rw [hq, hk]; simp [sepNode, show (2 * q + 1) / 2 = q by omega,
          show (2 * q) / 2 = q by omega, show (2 * q + 1) % 2 = 1 by omega],
      show ‖sepVertex w r k - sepVertex w r (k - 1)‖ = w from
        sq_eq_sq₀ (norm_nonneg _) hw.le |>.mp (by
          rw [norm_sq_eq]; simp only [PiLp.sub_apply, sepVertex_apply_zero, sepVertex_apply_one,
            show k / 2 = (k - 1) / 2 by omega, sub_self, zero_pow two_ne_zero, zero_add]
          rcases Int.even_or_odd' q with ⟨n, rfl | rfl⟩ <;>
            [simp [show k % 4 = 1 by omega, show (k - 1) % 4 = 0 by omega];
             simp [show k % 4 = 3 by omega, show (k - 1) % 4 = 2 by omega]])]
    field_simp [hden.ne', hr.ne', hw.ne']
  · have hk : k = 2 * q + 2 := by omega
    rw [show sepNode w r k - sepNode w r (k - 1) = 8 * r - 8 * w * r / (w + 8 * r) by
        rw [hq, hk]; simp only [sepNode, show (2 * q + 2) / 2 = q + 1 by omega,
          show (2 * q + 1) / 2 = q by omega, show (2 * q + 2) % 2 = 0 by omega,
          show (2 * q + 1) % 2 = 1 by omega, ↓reduceIte, one_ne_zero, Int.cast_add, Int.cast_one]
        ring,
      show sepVertex w r k - sepVertex w r (k - 1) = !₂[8 * r, 0] by
        simp only [sepVertex, show k / 2 = (k - 1) / 2 + 1 by omega,
          show (k % 4 = 1 ∨ k % 4 = 2) ↔ ((k - 1) % 4 = 1 ∨ (k - 1) % 4 = 2) by omega,
          Int.cast_add, Int.cast_one]
        ext i; fin_cases i <;> [(simp; ring); simp],
      norm_vec2_zero_right, abs_of_pos (by positivity),
      div_eq_div_iff (sub_pos.mpr hp₁8).ne' (by positivity)]
    field_simp [hden.ne']; ring

/-- Coordinate bounds and exact vertical/horizontal values along the `k`-th segment of `sepPhi`. -/
theorem sepPhi_segment_coords {w r : ℝ} (hw : 0 < w) (hr : 0 < r) (k : ℤ)
    {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ segment ℝ (sepPhi w r (sepNode w r (k - 1))) (sepPhi w r (sepNode w r k))) :
    8 * (((k - 1) / 2 : ℤ) : ℝ) * r ≤ p 0 ∧ p 0 ≤ 8 * ((k / 2 : ℤ) : ℝ) * r ∧
    (k % 2 = 1 → p 0 = 8 * (((k - 1) / 2 : ℤ) : ℝ) * r) ∧
    (k % 4 = 2 → p 1 = w) ∧ (k % 4 = 0 → p 1 = 0) := by
  obtain ⟨hnode, -, -⟩ := sepPhi_pwAffine_spec hw hr
  rw [hnode (k - 1), hnode k] at hp
  have hc0 := coord_mem_segment hp 0; have hc1 := coord_mem_segment hp 1
  have hd : (((k - 1) / 2 : ℤ) : ℝ) ≤ ((k / 2 : ℤ) : ℝ) := by exact_mod_cast (by omega : _)
  simp only [sepVertex_apply_zero, sepVertex_apply_one] at hc0 hc1
  rw [min_eq_left (by nlinarith), max_eq_right (by nlinarith)] at hc0
  refine ⟨hc0.1, hc0.2, fun hk1 ↦ le_antisymm (hc0.2.trans (by
      simp [show k / 2 = (k - 1) / 2 by omega])) hc0.1, fun hk2 ↦ ?_, fun hk0 ↦ ?_⟩
  · simp only [show (k - 1) % 4 = 1 by omega, hk2, true_or, or_true, ↓reduceIte, min_self,
      max_self] at hc1; linarith
  · have h3 : ¬ ((k - 1) % 4 = 1 ∨ (k - 1) % 4 = 2) := by omega
    have h0 : ¬ (k % 4 = 1 ∨ k % 4 = 2) := by omega
    simp only [h3, h0, ↓reduceIte, min_self, max_self] at hc1; linarith

/-- Every point `(x₀, 0)` with `8 * r ≤ x₀ ≤ 16 * r` is attained by `sepPhi w r` at some parameter
`t ∈ [sepNode w r 3, sepNode w r 4]`. -/
theorem exists_mem_Icc_sepNode_three_four_eq {w r : ℝ} (hw : 0 < w) (hr : 0 < r)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (8 * r) (16 * r)) :
    ∃ t ∈ Icc (sepNode w r 3) (sepNode w r 4), sepPhi w r t = !₂[x₀, 0] := by
  obtain ⟨-, -, hp_lt, -⟩ := sepNode_step hw hr
  obtain ⟨hnode, haff, -⟩ := sepPhi_pwAffine_spec hw hr
  have hp34 : sepNode w r 3 < sepNode w r 4 := by simpa using hp_lt 4
  have hd : sepNode w r 4 - sepNode w r 3 ≠ 0 := (sub_pos.mpr hp34).ne'
  set lam := (x₀ - 8 * r) / (8 * r)
  have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.mpr hx₀.1) (by positivity)
  have hlam1 : lam ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [hx₀.2])
  set t := (1 - lam) * sepNode w r 3 + lam * sepNode w r 4
  have ht : t ∈ Icc (sepNode w r 3) (sepNode w r 4) := ⟨by nlinarith, by nlinarith⟩
  refine ⟨t, ht, ?_⟩
  have h := haff 4 t (by simpa using ht)
  simp only [show (4 : ℤ) - 1 = 3 by norm_num] at h
  rw [h, hnode 3, hnode 4]
  ext i; fin_cases i
  · simp only [t, lam, sepVertex, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    norm_num; field_simp [hd, hr.ne']; ring
  · simp

/-- Non-adjacent segments of `sepPhi w r` are separated by Euclidean distance at least `8 * r`
whenever `0 < r` and `8 * r ≤ w`. -/
theorem sepPhi_buffer {w r : ℝ} (hr : 0 < r) (hrw : 8 * r ≤ w) {j k : ℤ}
    (hjk : 2 ≤ |j - k|) {p q : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ segment ℝ (sepPhi w r (sepNode w r (j - 1))) (sepPhi w r (sepNode w r j)))
    (hq : q ∈ segment ℝ (sepPhi w r (sepNode w r (k - 1))) (sepPhi w r (sepNode w r k))) :
    8 * r ≤ ‖p - q‖ := by
  have hw : 0 < w := by linarith
  wlog hlt : j < k generalizing j k p q
  · rw [norm_sub_rev]
    exact this (by rwa [abs_sub_comm]) hq hp (by rcases le_abs.mp hjk with h | h <;> omega)
  have hjk2 : j + 2 ≤ k := by rcases le_abs.mp hjk with h | h <;> omega
  obtain ⟨_, hp0b, _, hp1w, hp10⟩ := sepPhi_segment_coords hw hr j hp
  obtain ⟨hq0a, _, _, hq1w, hq10⟩ := sepPhi_segment_coords hw hr k hq
  by_cases hd : j / 2 < (k - 1) / 2
  · have hd1 : ((j / 2 : ℤ) : ℝ) + 1 ≤ (((k - 1) / 2 : ℤ) : ℝ) := by
      exact_mod_cast Int.add_one_le_of_lt hd
    exact (show 8 * r ≤ |(p - q) 0| by
      rw [PiLp.sub_apply, abs_sub_comm, abs_of_nonneg (by nlinarith)]; nlinarith).trans
      (abs_coord_le_norm (p - q) 0)
  · rcases (by omega : j % 4 = 0 ∨ j % 4 = 2) with hj0 | hj2
    · exact (show 8 * r ≤ |(p - q) 1| by
        rw [PiLp.sub_apply, hp10 hj0, hq1w (by omega), zero_sub, abs_neg, abs_of_pos hw]
        exact hrw).trans (abs_coord_le_norm (p - q) 1)
    · exact (show 8 * r ≤ |(p - q) 1| by
        rw [PiLp.sub_apply, hp1w hj2, hq10 (by omega), sub_zero, abs_of_pos hw]
        exact hrw).trans (abs_coord_le_norm (p - q) 1)

/-- For `0 < s < 1 ≤ w`, the periodic square-wave curve `sepPhi w (s / 100)` is globally
symmetrically `(w / (s / 100))`-bi-Lipschitz. -/
theorem symmBiLipschitzWith_sepPhi {s w : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hw : 1 ≤ w) :
    Metric.SymmBiLipschitzWith (w / (s / 100)) (sepPhi w (s / 100)) := by
  set r := s / 100; have hr : 0 < r := by positivity
  have hw0 : 0 < w := by positivity
  have hrw : 8 * r ≤ w := by simp only [r]; linarith
  obtain ⟨-, -, hp_lt, -⟩ := sepNode_step hw0 hr
  obtain ⟨hnode, haff, -⟩ := sepPhi_pwAffine_spec hw0 hr
  set C₁ := w / (4 * r); have hC₁ : 0 < C₁ := by positivity
  have hspeed : ∀ k : ℤ,
      C₁⁻¹ ≤ ‖sepPhi w r (sepNode w r k) - sepPhi w r (sepNode w r (k - 1))‖ /
          (sepNode w r k - sepNode w r (k - 1)) ∧
        ‖sepPhi w r (sepNode w r k) - sepPhi w r (sepNode w r (k - 1))‖ /
          (sepNode w r k - sepNode w r (k - 1)) ≤ C₁ := fun k ↦ by
    rw [sepPhi_speed hw0 hr k]
    refine ⟨?_, ?_⟩
    · rw [show C₁⁻¹ = 4 * r / w by simp [C₁], div_le_div_iff₀ hw0 (by positivity)]; nlinarith
    · simp only [C₁]; rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hangle : ∀ k : ℤ,
      ⟪sepPhi w r (sepNode w r (k - 1)) - sepPhi w r (sepNode w r k),
        sepPhi w r (sepNode w r (k + 1)) - sepPhi w r (sepNode w r k)⟫ ≤
        Real.cos (Real.pi / 2) *
          ‖sepPhi w r (sepNode w r (k - 1)) - sepPhi w r (sepNode w r k)‖ *
          ‖sepPhi w r (sepNode w r (k + 1)) - sepPhi w r (sepNode w r k)‖ := fun k ↦ by
    rw [Real.cos_pi_div_two, zero_mul, zero_mul, inner_eq, hnode, hnode, hnode]
    rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
    · simp [show (2 * m + 1) / 2 = m by omega, show (2 * m) / 2 = m by omega,
        show ((2 * m - 1) % 4 = 1 ∨ (2 * m - 1) % 4 = 2) ↔
          ((2 * m) % 4 = 1 ∨ (2 * m) % 4 = 2) by omega]
    · simp [show (2 * m) / 2 = m by omega, show (2 * m + 1) / 2 = m by omega,
        show ((2 * m + 1 + 1) % 4 = 1 ∨ (2 * m + 1 + 1) % 4 = 2) ↔
          ((2 * m + 1) % 4 = 1 ∨ (2 * m + 1) % 4 = 2) by omega]
  have hpw := Metric.symmBiLipschitzWith_piecewiseAffine_of_far hp_lt haff hC₁
    (by positivity : 0 < 8 * r) (by positivity : 0 < 32 * r)
    ⟨by positivity, by linarith [Real.pi_pos]⟩ hspeed hangle
    (fun j k hjk p hp q hq ↦ sepPhi_buffer hr hrw hjk hp hq) two_pos
    (fun s₁ s₂ hge ↦ by linarith [sepPhi_far_lb hw0 hr s₁ s₂])
  have hmax : max (4 * C₁ / Real.sqrt (1 - Real.cos (Real.pi / 2)))
      (max 2 (32 * r / (8 * r))) = w / r := by
    rw [Real.cos_pi_div_two, sub_zero, Real.sqrt_one, div_one,
      show 4 * C₁ = w / r by simp [C₁]; ring,
      show 32 * r / (8 * r) = 4 by field_simp [hr.ne']; ring,
      max_eq_right (by norm_num : (2 : ℝ) ≤ 4), max_eq_left]
    rw [le_div_iff₀ hr]; simp only [r]; linarith
  rwa [hmax] at hpw

/-! ### Lattice Anchors `q_x`, Squares `Q_x`, and Preimage Intervals `[a_x, b_x]` -/

/-- Shifted lattice anchor `q_x ∈ (rℤ \ 4rℤ) × rℤ` within Euclidean distance `√2 * r` of `x`. -/
noncomputable def sepAnchor (r : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  let m₁ := ⌊x 0 / r⌋
  let k₁ : ℤ := if 4 ∣ m₁ then m₁ + 1 else m₁
  !₂[(k₁ : ℝ) * r, (⌊x 1 / r⌋ : ℝ) * r]

/-- Closed `ℓ_∞`-square `Q_x = cl B_∞(q_x, 4 * r)` of side length `8 * r` centered at `q_x`. -/
noncomputable def sepSquare (r : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | supNorm (z - sepAnchor r x) ≤ 4 * r}

@[simp]
theorem mem_sepSquare_iff {r : ℝ} {x z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ sepSquare r x ↔ supNorm (z - sepAnchor r x) ≤ 4 * r :=
  Iff.rfl

/-- Integer coordinate representation and coordinate-wise `r`-approximation for `sepAnchor r x`. -/
theorem sepAnchor_int_coords {r : ℝ} (hr : 0 < r) (x : EuclideanSpace ℝ (Fin 2)) :
    let k₁ := ⌊sepAnchor r x 0 / r⌋
    ¬ 4 ∣ k₁ ∧ sepAnchor r x 0 = (k₁ : ℝ) * r ∧
    |sepAnchor r x 0 - x 0| ≤ r ∧ |sepAnchor r x 1 - x 1| ≤ r := by
  set m₁ := ⌊x 0 / r⌋; set k₁ : ℤ := if 4 ∣ m₁ then m₁ + 1 else m₁
  have hq0 : sepAnchor r x 0 = (k₁ : ℝ) * r := rfl
  have hfl : ⌊sepAnchor r x 0 / r⌋ = k₁ := by
    rw [hq0, mul_div_cancel_right₀ _ hr.ne', Int.floor_intCast]
  have hm₁0 : (m₁ : ℝ) * r ≤ x 0 := (le_div_iff₀ hr).mp (Int.floor_le _)
  have hm₁1 : x 0 < ((m₁ : ℝ) + 1) * r := (div_lt_iff₀ hr).mp (Int.lt_floor_add_one _)
  have hm₂0 : (⌊x 1 / r⌋ : ℝ) * r ≤ x 1 := (le_div_iff₀ hr).mp (Int.floor_le _)
  have hm₂1 : x 1 < ((⌊x 1 / r⌋ : ℝ) + 1) * r := (div_lt_iff₀ hr).mp (Int.lt_floor_add_one _)
  refine ⟨hfl ▸ (by dsimp only [k₁]; split_ifs <;> omega), hfl ▸ hq0, ?_, ?_⟩
  · rw [hq0]; dsimp only [k₁]; split_ifs <;> push_cast <;>
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  · change |(⌊x 1 / r⌋ : ℝ) * r - x 1| ≤ r; exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- Lattice membership `q_x ∈ (rℤ \ 4rℤ) × rℤ` and Euclidean approximation bound
`‖sepAnchor r x - x‖ ≤ √2 * r ≤ 2 * r`. -/
theorem sepAnchor_spec {r : ℝ} (hr : 0 < r) (x : EuclideanSpace ℝ (Fin 2)) :
    sepAnchor r x 0 ∈ range (fun m : ℤ ↦ (m : ℝ) * r) \
      range (fun m : ℤ ↦ (4 * (m : ℝ)) * r) ∧
    sepAnchor r x 1 ∈ range (fun m : ℤ ↦ (m : ℝ) * r) ∧
    ‖sepAnchor r x - x‖ ≤ Real.sqrt 2 * r ∧ Real.sqrt 2 * r ≤ 2 * r := by
  obtain ⟨hndiv, hq0, hd0, hd1⟩ := sepAnchor_int_coords hr x
  have hsqrt2 : Real.sqrt 2 ≤ 2 :=
    le_of_sq_le_sq (by rw [Real.sq_sqrt zero_le_two]; norm_num) two_pos.le
  refine ⟨⟨⟨⌊sepAnchor r x 0 / r⌋, hq0.symm⟩, fun ⟨m, hm⟩ ↦ hndiv
    ⟨m, (by exact_mod_cast mul_right_cancel₀ hr.ne' (hm.trans hq0) : 4 * m = _).symm⟩⟩,
    ⟨⌊x 1 / r⌋, rfl⟩,
    (norm_le_sqrt_two_mul_supNorm _).trans
      (mul_le_mul_of_nonneg_left (max_le hd0 hd1) (Real.sqrt_nonneg 2)),
    mul_le_mul_of_nonneg_right hsqrt2 hr.le⟩

/-- Closedness, interior, and frontier characterizations of the `ℓ_∞`-square `sepSquare r x`. -/
theorem sepSquare_topology {r : ℝ} (hr : 0 < r) (x : EuclideanSpace ℝ (Fin 2)) :
    IsClosed (sepSquare r x) ∧
    interior (sepSquare r x) = {z | supNorm (z - sepAnchor r x) < 4 * r} ∧
    frontier (sepSquare r x) = {z | supNorm (z - sepAnchor r x) = 4 * r} := by
  have h8 : (8 * r : ℝ) ≠ 0 := by positivity
  let e : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun z ↦ (8 * r)⁻¹ • (z - sepAnchor r x) + !₂[1 / 2, 1 / 2]
      invFun := fun y ↦ (8 * r) • (y - !₂[1 / 2, 1 / 2]) + sepAnchor r x
      left_inv := fun z ↦ by dsimp; rw [add_sub_cancel_right, smul_inv_smul₀ h8, sub_add_cancel]
      right_inv := fun y ↦ by dsimp; rw [add_sub_cancel_right, inv_smul_smul₀ h8, sub_add_cancel]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have he : ∀ z, supNorm (e z - !₂[1 / 2, 1 / 2]) = (8 * r)⁻¹ * supNorm (z - sepAnchor r x) :=
    fun z ↦ by
      change supNorm (((8 * r)⁻¹ • (z - sepAnchor r x) + !₂[1 / 2, 1 / 2]) - _) = _
      rw [add_sub_cancel_right, supNorm_smul, abs_inv, abs_of_pos (by positivity)]
  have hpre : e ⁻¹' unitSquare = sepSquare r x := by
    ext z; rw [mem_preimage, mem_unitSquare_iff_supNorm, he, mem_sepSquare_iff,
      inv_mul_le_iff₀ (by positivity)]; constructor <;> intro h <;> linarith
  refine ⟨hpre ▸ isClosed_unitSquare.preimage e.continuous, ?_, ?_⟩
  · rw [← hpre, ← e.preimage_interior]; ext z
    rw [mem_preimage, mem_interior_unitSquare_iff_supNorm, he, mem_ofPred_eq,
      inv_mul_lt_iff₀ (by positivity)]; constructor <;> intro h <;> linarith
  · rw [← hpre, ← e.preimage_frontier]; ext z
    rw [mem_preimage, mem_frontier_unitSquare_iff_supNorm, he, mem_ofPred_eq]
    exact ⟨fun h ↦ by linarith [congrArg (8 * r * ·) h,
        mul_inv_cancel_left₀ h8 (supNorm (z - sepAnchor r x))],
      fun h ↦ by rw [h]; field_simp [hr.ne']; ring⟩

/-- Pairwise Euclidean separation `80 * (s / 100) < dist u v` between distinct squares
`sepSquare (s / 100) x` and `sepSquare (s / 100) y` associated to an `s`-separated set `X`. -/
theorem dist_sepSquare_gt_eighty_mul {s : ℝ} (hs0 : 0 < s)
    {X : Set (EuclideanSpace ℝ (Fin 2))} (hX_sep : Metric.IsSeparatedBy s X)
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ X) (hy : y ∈ X) (hne : x ≠ y)
    {u v : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ sepSquare (s / 100) x)
    (hv : v ∈ sepSquare (s / 100) y) :
    80 * (s / 100) < dist u v := by
  set r := s / 100; have hr : 0 < r := by positivity
  rw [mem_sepSquare_iff] at hu hv
  have hxy : 100 * r ≤ dist x y := by linarith [hX_sep hx hy hne, show s = 100 * r by ring]
  have hqx : dist x (sepAnchor r x) ≤ Real.sqrt 2 * r := by
    rw [dist_comm, dist_eq_norm]; exact (sepAnchor_spec hr x).2.2.1
  have hqy : dist (sepAnchor r y) y ≤ Real.sqrt 2 * r := by
    rw [dist_eq_norm]; exact (sepAnchor_spec hr y).2.2.1
  have huq : dist (sepAnchor r x) u ≤ Real.sqrt 2 * (4 * r) := by
    rw [dist_comm, dist_eq_norm]
    exact (norm_le_sqrt_two_mul_supNorm _).trans
      (mul_le_mul_of_nonneg_left hu (Real.sqrt_nonneg 2))
  have hvq : dist v (sepAnchor r y) ≤ Real.sqrt 2 * (4 * r) := by
    rw [dist_eq_norm]
    exact (norm_le_sqrt_two_mul_supNorm _).trans
      (mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg 2))
  have hsq2 : Real.sqrt 2 < 19 / 10 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  nlinarith [dist_triangle x (sepAnchor r x) y, dist_triangle (sepAnchor r x) u y,
    dist_triangle u v y, dist_triangle v (sepAnchor r y) y]

/-- Parameter `a_x` at which `sepPhi w r` enters `sepSquare r x` along its unique intersecting
vertical segment. -/
noncomputable def sepEntry (w r : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let k := (⌊sepAnchor r x 0 / r⌋ + 3) / 8
  sepNode w r (2 * k) + (if k % 2 = 0 then sepAnchor r x 1 - 4 * r
    else w - (sepAnchor r x 1 + 4 * r)) / ((w + 8 * r) / (8 * r))

/-- Parameter `b_x` at which `sepPhi w r` exits `sepSquare r x` along its unique intersecting
vertical segment. -/
noncomputable def sepExit (w r : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let k := (⌊sepAnchor r x 0 / r⌋ + 3) / 8
  sepNode w r (2 * k) + (if k % 2 = 0 then sepAnchor r x 1 + 4 * r
    else w - (sepAnchor r x 1 - 4 * r)) / ((w + 8 * r) / (8 * r))

private lemma sepPhi_vertical_leg {w r : ℝ} (hw : 0 < w) (hr : 0 < r) (k : ℤ)
    {t : ℝ} (ht : t ∈ Icc (sepNode w r (2 * k)) (sepNode w r (2 * k + 1))) :
    sepPhi w r t = !₂[8 * (k : ℝ) * r,
      if k % 2 = 0 then ((w + 8 * r) / (8 * r)) * (t - sepNode w r (2 * k))
      else w - ((w + 8 * r) / (8 * r)) * (t - sepNode w r (2 * k))] := by
  have hden : 0 < w + 8 * r := by positivity
  obtain ⟨hnode, haff, -⟩ := sepPhi_pwAffine_spec hw hr
  have h := haff (2 * k + 1) t (by simpa using ht)
  simp only [add_sub_cancel_right] at h
  rw [h, hnode (2 * k), hnode (2 * k + 1)]
  set t₀ := sepNode w r (2 * k)
  rw [show sepNode w r (2 * k + 1) = t₀ + 8 * w * r / (w + 8 * r) by
      simp [t₀, sepNode, show (2 * k + 1) / 2 = k by omega, show (2 * k) / 2 = k by omega,
        show (2 * k + 1) % 2 = 1 by omega, show (2 * k) % 2 = 0 by omega],
    add_sub_cancel_left]
  simp only [sepVertex, show (2 * k) / 2 = k by omega, show (2 * k + 1) / 2 = k by omega]
  rcases Int.even_or_odd' k with ⟨n, rfl | rfl⟩
  · simp only [show ¬ ((2 * (2 * n)) % 4 = 1 ∨ (2 * (2 * n)) % 4 = 2) by omega,
      show (2 * (2 * n) + 1) % 4 = 1 ∨ (2 * (2 * n) + 1) % 4 = 2 by omega,
      show (2 * n) % 2 = 0 by omega, ↓reduceIte]
    ext i; fin_cases i
    · simp; field_simp [hden.ne', hr.ne', hw.ne']; ring
    · simp; field_simp [hden.ne', hr.ne', hw.ne']
  · simp only [show (2 * (2 * n + 1)) % 4 = 1 ∨ (2 * (2 * n + 1)) % 4 = 2 by omega,
      show ¬ ((2 * (2 * n + 1) + 1) % 4 = 1 ∨ (2 * (2 * n + 1) + 1) % 4 = 2) by omega,
      show (2 * n + 1) % 2 = 1 by omega, one_ne_zero, ↓reduceIte]
    ext i; fin_cases i
    · simp; field_simp [hden.ne', hr.ne', hw.ne']; ring
    · simp; field_simp [hden.ne', hr.ne', hw.ne']; ring

/-- Quantitative specification of the entry/exit interval `[sepEntry w r x, sepExit w r x]` for
`r = s / 100`, `0 < s < 1 ≤ w`, and `x` in the interior strip `s ≤ x 1 ≤ w - s`: exact preimage
equality, vertical-leg interior inclusion, opposite horizontal side endpoints, horizontal offset
bounds `r ≤ |q_{x,1} - 8 * k * r| ≤ 3 * r`, vertical anchor bounds, and `r`-separation from all
other segments of `sepPhi`. -/
theorem sepPhi_entry_exit_spec {s w : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hw : 1 ≤ w)
    {x : EuclideanSpace ℝ (Fin 2)} (hx_strip : s ≤ x 1 ∧ x 1 ≤ w - s) :
    let r := s / 100; let k := (⌊sepAnchor r x 0 / r⌋ + 3) / 8
    let a_x := sepEntry w r x; let b_x := sepExit w r x
    a_x < b_x ∧ b_x - a_x = 8 * r / ((w + 8 * r) / (8 * r)) ∧
    sepPhi w r ⁻¹' sepSquare r x = Icc a_x b_x ∧
    Icc a_x b_x ⊆ Ioo (sepNode w r (2 * k)) (sepNode w r (2 * k + 1)) ∧
    sepPhi w r a_x ∈ frontier (sepSquare r x) ∧ sepPhi w r b_x ∈ frontier (sepSquare r x) ∧
    sepPhi w r a_x = !₂[8 * (k : ℝ) * r,
      if k % 2 = 0 then sepAnchor r x 1 - 4 * r else sepAnchor r x 1 + 4 * r] ∧
    sepPhi w r b_x = !₂[8 * (k : ℝ) * r,
      if k % 2 = 0 then sepAnchor r x 1 + 4 * r else sepAnchor r x 1 - 4 * r] ∧
    r ≤ |sepAnchor r x 0 - 8 * (k : ℝ) * r| ∧ |sepAnchor r x 0 - 8 * (k : ℝ) * r| ≤ 3 * r ∧
    99 * r ≤ sepAnchor r x 1 ∧ sepAnchor r x 1 ≤ w - 99 * r ∧
    (∀ m : ℤ, m ≠ 2 * k →
      ∀ p ∈ segment ℝ (sepPhi w r (sepNode w r m)) (sepPhi w r (sepNode w r (m + 1))),
      ∀ z ∈ sepSquare r x, r ≤ dist p z) := by
  dsimp only; set r := s / 100
  have hr : 0 < r := by positivity
  have hw0 : 0 < w := by positivity
  have hden : 0 < w + 8 * r := by positivity
  obtain ⟨-, -, hp_lt, hcov⟩ := sepNode_step hw0 hr
  obtain ⟨hnode, -, hseg_pw⟩ := sepPhi_pwAffine_spec hw0 hr
  obtain ⟨hndiv, hq0, -, hd1⟩ := sepAnchor_int_coords hr x
  set k₁ := ⌊sepAnchor r x 0 / r⌋; set k := (k₁ + 3) / 8; set v := (w + 8 * r) / (8 * r)
  have hv : 0 < v := by positivity
  have hka : sepEntry w r x = sepNode w r (2 * k) +
      (if k % 2 = 0 then sepAnchor r x 1 - 4 * r else w - (sepAnchor r x 1 + 4 * r)) / v := rfl
  have hkb : sepExit w r x = sepNode w r (2 * k) +
      (if k % 2 = 0 then sepAnchor r x 1 + 4 * r else w - (sepAnchor r x 1 - 4 * r)) / v := rfl
  have hndiv_mod : k₁ % 4 ≠ 0 := fun h ↦ hndiv (Int.dvd_iff_emod_eq_zero.mpr h)
  have hq1_lo : 99 * r ≤ sepAnchor r x 1 := by
    have := (abs_le.mp hd1).1; simp only [r] at this ⊢; linarith [hx_strip.1]
  have hq1_hi : sepAnchor r x 1 ≤ w - 99 * r := by
    have := (abs_le.mp hd1).2; simp only [r] at this ⊢; linarith [hx_strip.2]
  have hq0_bnd : r ≤ |sepAnchor r x 0 - 8 * (k : ℝ) * r| ∧
      |sepAnchor r x 0 - 8 * (k : ℝ) * r| ≤ 3 * r := by
    rw [hq0, show (k₁ : ℝ) * r - 8 * (k : ℝ) * r = ((k₁ - 8 * k : ℤ) : ℝ) * r by push_cast; ring,
      abs_mul, abs_of_pos hr, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have h1 : (1 : ℝ) ≤ ((k₁ - 8 * k).natAbs : ℝ) := by exact_mod_cast (by omega : 1 ≤ _)
    have h3 : ((k₁ - 8 * k).natAbs : ℝ) ≤ 3 := by exact_mod_cast (by omega : _ ≤ 3)
    exact ⟨by nlinarith, by nlinarith⟩
  have hsep_other : ∀ m : ℤ, m ≠ 2 * k →
      ∀ p ∈ segment ℝ (sepPhi w r (sepNode w r m)) (sepPhi w r (sepNode w r (m + 1))),
      ∀ z ∈ sepSquare r x, r ≤ dist p z := by
    intro m hm p hp z hz
    rw [mem_sepSquare_iff] at hz
    have hz0 : |z 0 - sepAnchor r x 0| ≤ 4 * r := by
      simpa [PiLp.sub_apply] using (abs_apply_le_supNorm (z - sepAnchor r x) 0).trans hz
    have hz1 : |z 1 - sepAnchor r x 1| ≤ 4 * r := by
      simpa [PiLp.sub_apply] using (abs_apply_le_supNorm (z - sepAnchor r x) 1).trans hz
    obtain ⟨-, -, hodd, hm2, hm0⟩ := sepPhi_segment_coords hw0 hr (m + 1) (by simpa using hp)
    rw [dist_eq_norm]
    rcases Int.even_or_odd' m with ⟨j, rfl | rfl⟩
    · have hp0 : p 0 = 8 * (j : ℝ) * r := by
        simpa [show (2 * j + 1 - 1) / 2 = j by omega] using hodd (by omega)
      have h5 : (5 : ℝ) ≤ ((k₁ - 8 * j).natAbs : ℝ) := by
        exact_mod_cast (by omega : 5 ≤ (k₁ - 8 * j).natAbs)
      have hdiff0 : 5 * r ≤ |sepAnchor r x 0 - p 0| := by
        rw [hp0, hq0, show (k₁ : ℝ) * r - 8 * (j : ℝ) * r =
          ((k₁ - 8 * j : ℤ) : ℝ) * r by push_cast; ring, abs_mul, abs_of_pos hr, ← Int.cast_abs,
          Int.abs_eq_natAbs, Int.cast_natCast]; nlinarith
      refine (?_ : r ≤ |(p - z) 0|).trans (abs_coord_le_norm (p - z) 0)
      rw [PiLp.sub_apply]
      have htri := abs_sub_abs_le_abs_sub (sepAnchor r x 0 - p 0) (sepAnchor r x 0 - z 0)
      rw [abs_sub_comm (sepAnchor r x 0) (z 0),
        show (sepAnchor r x 0 - p 0) - (sepAnchor r x 0 - z 0) = z 0 - p 0 by ring,
        abs_sub_comm (z 0) (p 0)] at htri; linarith
    · rcases (by omega : (2 * j + 1 + 1) % 4 = 2 ∨ (2 * j + 1 + 1) % 4 = 0) with h2 | h0
      · refine (?_ : r ≤ |(p - z) 1|).trans (abs_coord_le_norm (p - z) 1)
        rw [PiLp.sub_apply, hm2 h2, abs_of_nonneg (by linarith [(abs_le.mp hz1).2])]
        linarith [(abs_le.mp hz1).2]
      · refine (?_ : r ≤ |(p - z) 1|).trans (abs_coord_le_norm (p - z) 1)
        rw [PiLp.sub_apply, hm0 h0, zero_sub, abs_neg,
          abs_of_nonneg (by linarith [(abs_le.mp hz1).1])]
        linarith [(abs_le.mp hz1).1]
  have hstep : sepNode w r (2 * k + 1) - sepNode w r (2 * k) = w / v := by
    simp only [sepNode, show (2 * k + 1) / 2 = k by omega, show (2 * k) / 2 = k by omega,
      show (2 * k + 1) % 2 = 1 by omega, show (2 * k) % 2 = 0 by omega, ↓reduceIte, one_ne_zero,
      add_zero, v]; field_simp [hden.ne', hr.ne']; ring
  have hab_diff : sepExit w r x - sepEntry w r x = 8 * r / v := by
    rw [hka, hkb]; split_ifs <;> [field_simp [hv.ne']; field_simp [hv.ne']] <;> ring
  have hab_lt : sepEntry w r x < sepExit w r x := by
    linarith [div_pos (by positivity : 0 < 8 * r) hv]
  have hab_sub : Icc (sepEntry w r x) (sepExit w r x) ⊆
      Ioo (sepNode w r (2 * k)) (sepNode w r (2 * k + 1)) := fun t ht ↦ by
    refine ⟨lt_of_lt_of_le ?_ ht.1, lt_of_le_of_lt ht.2 ?_⟩
    · rw [hka]; split_ifs <;> exact lt_add_of_pos_right _ (div_pos (by linarith) hv)
    · rw [hkb, show sepNode w r (2 * k + 1) = sepNode w r (2 * k) + w / v by linarith]
      split_ifs <;> exact add_lt_add_of_le_of_lt le_rfl
        ((div_lt_div_iff_of_pos_right hv).mpr (by linarith))
  have ha_val : sepPhi w r (sepEntry w r x) = !₂[8 * (k : ℝ) * r,
      if k % 2 = 0 then sepAnchor r x 1 - 4 * r else sepAnchor r x 1 + 4 * r] := by
    rw [sepPhi_vertical_leg hw0 hr k (Ioo_subset_Icc_self (hab_sub ⟨le_rfl, hab_lt.le⟩)),
      show (w + 8 * r) / (8 * r) = v from rfl, hka, add_sub_cancel_left]
    ext i; fin_cases i
    · rfl
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      split_ifs <;> [exact mul_div_cancel₀ _ hv.ne'; (rw [mul_div_cancel₀ _ hv.ne']; ring)]
  have hb_val : sepPhi w r (sepExit w r x) = !₂[8 * (k : ℝ) * r,
      if k % 2 = 0 then sepAnchor r x 1 + 4 * r else sepAnchor r x 1 - 4 * r] := by
    rw [sepPhi_vertical_leg hw0 hr k (Ioo_subset_Icc_self (hab_sub ⟨hab_lt.le, le_rfl⟩)),
      show (w + 8 * r) / (8 * r) = v from rfl, hkb, add_sub_cancel_left]
    ext i; fin_cases i
    · rfl
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      split_ifs <;> [exact mul_div_cancel₀ _ hv.ne'; (rw [mul_div_cancel₀ _ hv.ne']; ring)]
  have hfr_mk : ∀ y : ℝ, |y - sepAnchor r x 1| = 4 * r →
      (!₂[8 * (k : ℝ) * r, y] : EuclideanSpace ℝ (Fin 2)) ∈ frontier (sepSquare r x) :=
    fun y hy ↦ by
      rw [(sepSquare_topology hr x).2.2, mem_ofPred_eq, supNorm_def]
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, hy]
      exact max_eq_right (by rw [abs_sub_comm]; linarith [hq0_bnd.2])
  have ha_fr : sepPhi w r (sepEntry w r x) ∈ frontier (sepSquare r x) := ha_val ▸ hfr_mk _ (by
    split_ifs <;> [rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)];
      rw [add_sub_cancel_left, abs_of_pos (by positivity)]])
  have hb_fr : sepPhi w r (sepExit w r x) ∈ frontier (sepSquare r x) := hb_val ▸ hfr_mk _ (by
    split_ifs <;> [rw [add_sub_cancel_left, abs_of_pos (by positivity)];
      rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]])
  have hpre : sepPhi w r ⁻¹' sepSquare r x = Icc (sepEntry w r x) (sepExit w r x) := by
    ext t; simp only [mem_preimage, mem_Icc]
    by_cases ht_in : t ∈ Icc (sepNode w r (2 * k)) (sepNode w r (2 * k + 1))
    · rw [mem_sepSquare_iff, sepPhi_vertical_leg hw0 hr k ht_in, supNorm_def, max_le_iff]
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      rw [show (w + 8 * r) / (8 * r) = v from rfl,
        and_iff_right (by rw [abs_sub_comm]; linarith [hq0_bnd.2]), abs_sub_le_iff, hka, hkb]
      have hsh : ∀ c : ℝ, sepNode w r (2 * k) + c / v ≤ t ↔ c ≤ v * (t - sepNode w r (2 * k)) :=
        fun c ↦ by rw [← le_sub_iff_add_le', div_le_iff₀ hv]; constructor <;> intro h <;> linarith
      have hsh' : ∀ c : ℝ, t ≤ sepNode w r (2 * k) + c / v ↔ v * (t - sepNode w r (2 * k)) ≤ c :=
        fun c ↦ by rw [← sub_le_iff_le_add', le_div_iff₀ hv]; constructor <;> intro h <;> linarith
      split_ifs <;> rw [hsh, hsh'] <;> constructor <;> rintro ⟨h1, h2⟩ <;>
        exact ⟨by linarith, by linarith⟩
    · refine ⟨fun hmem ↦ ?_, fun ht_ab ↦ (ht_in (Ioo_subset_Icc_self (hab_sub ht_ab))).elim⟩
      obtain ⟨j, hj⟩ := hcov t
      have hj_ne : j - 1 ≠ 2 * k :=
        fun heq ↦ ht_in (by simpa [show j = 2 * k + 1 by omega] using hj)
      have hseg := hseg_pw j t hj
      have hd := hsep_other (j - 1) hj_ne (sepPhi w r t)
        (by simpa [sub_add_cancel] using hseg) (sepPhi w r t) hmem
      simp only [dist_self] at hd; linarith
  exact ⟨hab_lt, hab_diff, hpre, hab_sub, ha_fr, hb_fr, ha_val, hb_val, hq0_bnd.1, hq0_bnd.2,
    hq1_lo, hq1_hi, hsep_other⟩

/-- For `0 < s < 1 ≤ w`, `r = s / 100`, and `x` in the interior strip `s ≤ x 1 ≤ w - s`, there
exist `n_x : ℤ`, `i_x ∈ ({0, 2} : Set ℤ)`, and `a_x < b_x` such that the preimage of
`sepSquare r x` under `sepPhi w r` is `[a_x, b_x] ⊆ (sepNode w r (4 * n_x + i_x),
sepNode w r (4 * n_x + i_x + 1))`, its endpoints are vertically opposite points on the horizontal
sides of `∂(sepSquare r x)`, the vertical segment has horizontal offset between `r` and `3 * r`
from `sepAnchor r x`, and all other segments of `sepPhi w r` lie at distance at least `r` from
`sepSquare r x`. -/
theorem sepPhi_preimage_sepSquare_spec {s w : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hw : 1 ≤ w)
    {x : EuclideanSpace ℝ (Fin 2)} (hx_strip : s ≤ x 1 ∧ x 1 ≤ w - s) :
    let r := s / 100
    ∃ n_x : ℤ, ∃ i_x ∈ ({0, 2} : Set ℤ), ∃ a_x b_x : ℝ,
      a_x < b_x ∧ sepPhi w r ⁻¹' sepSquare r x = Icc a_x b_x ∧
      Icc a_x b_x ⊆ Ioo (sepNode w r (4 * n_x + i_x)) (sepNode w r (4 * n_x + i_x + 1)) ∧
      sepPhi w r a_x ∈ frontier (sepSquare r x) ∧ sepPhi w r b_x ∈ frontier (sepSquare r x) ∧
      sepPhi w r a_x 0 = sepPhi w r b_x 0 ∧
      ({sepPhi w r a_x 1, sepPhi w r b_x 1} : Set ℝ) =
        {sepAnchor r x 1 - 4 * r, sepAnchor r x 1 + 4 * r} ∧
      (∀ t ∈ Icc (sepNode w r (4 * n_x + i_x)) (sepNode w r (4 * n_x + i_x + 1)),
        r ≤ |sepAnchor r x 0 - sepPhi w r t 0| ∧ |sepAnchor r x 0 - sepPhi w r t 0| ≤ 3 * r) ∧
      (∀ m : ℤ, m ≠ 4 * n_x + i_x →
        ∀ p ∈ segment ℝ (sepPhi w r (sepNode w r m)) (sepPhi w r (sepNode w r (m + 1))),
        ∀ z ∈ sepSquare r x, r ≤ dist p z) := by
  dsimp only; set r := s / 100
  obtain ⟨hab_lt, -, hpre, hab_sub, ha_fr, hb_fr, ha_val, hb_val, hq0_lo, hq0_hi, -, -,
    hsep_other⟩ := sepPhi_entry_exit_spec hs0 hs1 hw hx_strip
  set k := (⌊sepAnchor r x 0 / r⌋ + 3) / 8
  have h4ni : 4 * (k / 2) + 2 * (k % 2) = 2 * k := by omega
  refine ⟨k / 2, 2 * (k % 2), by simp only [mem_insert_iff, mem_singleton_iff]; omega,
    sepEntry w r x, sepExit w r x, hab_lt, hpre, h4ni.symm ▸ hab_sub, ha_fr, hb_fr,
    by rw [ha_val, hb_val]; simp, ?_, ?_, fun m hm ↦ hsep_other m (by omega)⟩
  · rw [ha_val, hb_val]
    change ({if k % 2 = 0 then sepAnchor r x 1 - 4 * r else sepAnchor r x 1 + 4 * r,
      if k % 2 = 0 then sepAnchor r x 1 + 4 * r else sepAnchor r x 1 - 4 * r} : Set ℝ) = _
    split_ifs <;> [rfl; exact Set.pair_comm _ _]
  · intro t ht; rw [h4ni] at ht
    rw [sepPhi_vertical_leg (by positivity) (by positivity) k ht]; exact ⟨hq0_lo, hq0_hi⟩

end Papers.arxiv_2410_22294
