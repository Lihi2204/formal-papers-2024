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

public import Papers.arxiv_2410_22294.SeparationSquareWave

import PaperLib.Analysis.PlanarBiLipschitz.PiecewiseAffine

/-!
# Single-Square Detours and Combined Bi-Lipschitz Separating Curve (`arXiv:2410.22294`)

This module constructs the single-square detour curves `sepPhiDetour` (`φ_x : ℝ → ℝ²`) routing the
periodic square-wave `sepPhi` around a chosen side of `∂(sepSquare r x)` according to membership in
`Y`, together with the combined curve `sepGamma` (`γ : ℝ → ℝ²`) simultaneously routing around every
square `sepSquare (s / 100) x` for `x ∈ X` from Section 4 of Dymond and Kaluža (`arXiv:2410.22294`,
`2d_p.tex`), proving under standard Lean axioms that both
`sepPhiDetour` and `sepGamma` are globally symmetrically `(12 * (w / (s / 100)))`-bi-Lipschitz.

## Main declarations

- `Papers.arxiv_2410_22294.sepDetourDir`, `Papers.arxiv_2410_22294.sepPhiDetour`: horizontal
  detour sign `±1` and single-square constant-speed boundary detour curve `φ_x : ℝ → ℝ²`.
- `Papers.arxiv_2410_22294.sepPhiDetour_props`,
  `Papers.arxiv_2410_22294.symmBiLipschitzWith_sepPhiDetour`: agreement outside `(a_x, b_x)`,
  frontier and side-selection bounds on `[a_x, b_x]`, `16 * r` supremum distance to `sepPhi`,
  `3 * (w / r)`-Lipschitz bound, and global `(12 * (w / (s / 100)))`-bi-Lipschitz bound.
- `Papers.arxiv_2410_22294.sepGamma`, `Papers.arxiv_2410_22294.sepGamma_eq_spec`,
  `Papers.arxiv_2410_22294.symmBiLipschitzWith_sepGamma`: combined separating curve `γ : ℝ → ℝ²`,
  piecewise evaluation over disjoint intervals `[a_x, b_x]`, and global symmetric
  `(12 * (w / (s / 100)))`-bi-Lipschitz bound.

## Source correspondence

- `2d_p.tex` (`arXiv:2410.22294`):
  Section 4, Condition (A) (`2d_p.tex:758`),
  Section 4, Claim 4 (`2d_p.tex:846-848`).

## Formalization Notes

None.
-/

public section

open EuclideanSpace Function Metric Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2410_22294

/-! ### Local Planar Norm, Segment, and Node-Insertion Helpers -/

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

private lemma norm_vec2_zero_left (b : ℝ) :
    ‖(!₂[(0 : ℝ), b] : EuclideanSpace ℝ (Fin 2))‖ = |b| :=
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

private lemma sep_segment_of_coord {u₁ v₁ u₂ v₂ p q : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hr : 0 ≤ r) (hp : p ∈ segment ℝ u₁ v₁) (hq : q ∈ segment ℝ u₂ v₂) (i : Fin 2)
    (h : max (u₁ i) (v₁ i) + r ≤ min (u₂ i) (v₂ i) ∨
      max (u₂ i) (v₂ i) + r ≤ min (u₁ i) (v₁ i)) :
    r ≤ ‖p - q‖ := by
  have hp' := coord_mem_segment hp i
  have hq' := coord_mem_segment hq i
  refine (?_ : r ≤ |(p - q) i|).trans (abs_coord_le_norm (p - q) i)
  rw [PiLp.sub_apply]
  rcases h with h1 | h2
  · rw [abs_sub_comm, abs_of_nonneg (by linarith [hp'.2, hq'.1])]; linarith [hp'.2, hq'.1]
  · rw [abs_of_nonneg (by linarith [hp'.1, hq'.2])]; linarith [hp'.1, hq'.2]

private lemma affine_subinterval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B A' B' : ℝ} {f : ℝ → E} (hAB : A < B) (hA'B' : A' < B') (hsub : Icc A' B' ⊆ Icc A B)
    (hf : ∀ s ∈ Icc A B, f s = ((B - s) / (B - A)) • f A + ((s - A) / (B - A)) • f B) :
    ‖f B' - f A'‖ / (B' - A') = ‖f B - f A‖ / (B - A) ∧
    ∀ s ∈ Icc A' B', ((B' - s) / (B' - A')) • f A' + ((s - A') / (B' - A')) • f B' = f s := by
  have hd : 0 < B - A := sub_pos.mpr hAB
  have hd' : 0 < B' - A' := sub_pos.mpr hA'B'
  have hlin : ∀ x ∈ Icc A B,
      f x = ((B / (B - A)) • f A - (A / (B - A)) • f B) + x • ((B - A)⁻¹ • (f B - f A)) := by
    intro x hx
    rw [hf x hx, show (B - x) / (B - A) = B / (B - A) - x * (B - A)⁻¹ by field_simp,
      show (x - A) / (B - A) = x * (B - A)⁻¹ - A / (B - A) by field_simp]
    module
  have hdiff : f B' - f A' = ((B' - A') / (B - A)) • (f B - f A) := by
    rw [hlin B' (hsub ⟨hA'B'.le, le_rfl⟩), hlin A' (hsub ⟨le_rfl, hA'B'.le⟩), div_eq_mul_inv]
    module
  refine ⟨?_, fun s hs ↦ ?_⟩
  · rw [hdiff, norm_smul, Real.norm_of_nonneg (div_nonneg hd'.le hd.le)]
    field_simp [hd.ne', hd'.ne']
  · rw [hlin s (hsub hs), hlin A' (hsub ⟨le_rfl, hA'B'.le⟩), hlin B' (hsub ⟨hA'B'.le, le_rfl⟩),
      show (B' - s) / (B' - A') = B' * (B' - A')⁻¹ - s * (B' - A')⁻¹ by field_simp,
      show (s - A') / (B' - A') = s * (B' - A')⁻¹ - A' * (B' - A')⁻¹ by field_simp]
    set P := (B / (B - A)) • f A - (A / (B - A)) • f B
    set Q := (B - A)⁻¹ • (f B - f A)
    calc _ = ((B' - A') * (B' - A')⁻¹) • P + (s * ((B' - A') * (B' - A')⁻¹)) • Q := by module
      _ = P + s • Q := by rw [mul_inv_cancel₀ hd'.ne', one_smul, mul_one]

private def insertFour {α : Type*} (f : ℤ → α) (k₀ : ℤ) (x₁ x₂ x₃ x₄ : α) (m : ℤ) : α :=
  if m ≤ k₀ then f m else if m = k₀ + 1 then x₁ else if m = k₀ + 2 then x₂
  else if m = k₀ + 3 then x₃ else if m = k₀ + 4 then x₄ else f (m - 4)

private lemma insertFour_spec {α : Type*} (f : ℤ → α) (k₀ : ℤ) (x₁ x₂ x₃ x₄ : α) :
    (∀ m ≤ k₀, insertFour f k₀ x₁ x₂ x₃ x₄ m = f m) ∧
    insertFour f k₀ x₁ x₂ x₃ x₄ (k₀ + 1) = x₁ ∧ insertFour f k₀ x₁ x₂ x₃ x₄ (k₀ + 2) = x₂ ∧
    insertFour f k₀ x₁ x₂ x₃ x₄ (k₀ + 3) = x₃ ∧ insertFour f k₀ x₁ x₂ x₃ x₄ (k₀ + 4) = x₄ ∧
    (∀ m : ℤ, k₀ + 5 ≤ m → insertFour f k₀ x₁ x₂ x₃ x₄ m = f (m - 4)) :=
  ⟨fun m hm ↦ by dsimp [insertFour]; split_ifs; rfl,
    by dsimp [insertFour]; split_ifs <;> first | rfl | omega,
    by dsimp [insertFour]; split_ifs <;> first | rfl | omega,
    by dsimp [insertFour]; split_ifs <;> first | rfl | omega,
    by dsimp [insertFour]; split_ifs <;> first | rfl | omega,
    fun m hm ↦ by dsimp [insertFour]; split_ifs <;> first | rfl | omega⟩

/-! ### Single-Square Detour Curve `φ_x` -/

/-- Horizontal detour sign `±1` selecting which vertical side of `∂(sepSquare r x)` is traversed
by `sepPhiDetour`, determined by the parity of `(⌊sepAnchor r x 0 / r⌋ + 3) / 8` and whether
`x ∈ Y`. -/
noncomputable def sepDetourDir (r : ℝ) (Y : Set (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (if ((⌊sepAnchor r x 0 / r⌋ + 3) / 8) % 2 = 0 then -1 else 1) *
    @ite ℝ (x ∈ Y) (Classical.propDecidable _) 1 (-1)

/-- `sepDetourDir r Y x` takes values in `{1, -1}`. -/
theorem sepDetourDir_cases (r : ℝ) (Y : Set (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) :
    sepDetourDir r Y x = 1 ∨ sepDetourDir r Y x = -1 := by
  by_cases hk : ((⌊sepAnchor r x 0 / r⌋ + 3) / 8) % 2 = 0 <;>
    by_cases hx : x ∈ Y <;> simp [sepDetourDir, hk, hx]

/-- Value of `sepDetourDir r Y x` when `x ∈ Y`. -/
theorem sepDetourDir_of_mem {r : ℝ} {Y : Set (EuclideanSpace ℝ (Fin 2))}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Y) :
    sepDetourDir r Y x =
      if ((⌊sepAnchor r x 0 / r⌋ + 3) / 8) % 2 = 0 then -1 else 1 := by
  simp [sepDetourDir, hx]

/-- Value of `sepDetourDir r Y x` when `x ∉ Y`. -/
theorem sepDetourDir_of_notMem {r : ℝ} {Y : Set (EuclideanSpace ℝ (Fin 2))}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ Y) :
    sepDetourDir r Y x =
      if ((⌊sepAnchor r x 0 / r⌋ + 3) / 8) % 2 = 0 then 1 else -1 := by
  by_cases hk : ((⌊sepAnchor r x 0 / r⌋ + 3) / 8) % 2 = 0 <;> simp [sepDetourDir, hk, hx]

/-- Single-square detour curve `φ_x : ℝ → ℝ²` agreeing with `sepPhi w r` outside
`(sepEntry w r x, sepExit w r x)` and traversing three sides of `∂(sepSquare r x)` at constant
speed on `[sepEntry w r x, sepExit w r x]` in direction `sepDetourDir r Y x`. -/
noncomputable def sepPhiDetour (w r : ℝ) (Y : Set (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ → EuclideanSpace ℝ (Fin 2) :=
  let k := (⌊sepAnchor r x 0 / r⌋ + 3) / 8
  let a := sepEntry w r x; let b := sepExit w r x
  let x_side := sepAnchor r x 0 + sepDetourDir r Y x * (4 * r)
  let L_h := |x_side - 8 * (k : ℝ) * r|; let L_tot := 2 * L_h + 8 * r
  let y_a := if k % 2 = 0 then sepAnchor r x 1 - 4 * r else sepAnchor r x 1 + 4 * r
  let y_b := if k % 2 = 0 then sepAnchor r x 1 + 4 * r else sepAnchor r x 1 - 4 * r
  sepPwAffine (insertFour (sepNode w r) (2 * k) a (a + (L_h / L_tot) * (b - a))
      (b - (L_h / L_tot) * (b - a)) b)
    (insertFour (sepVertex w r) (2 * k) !₂[8 * (k : ℝ) * r, y_a] !₂[x_side, y_a]
      !₂[x_side, y_b] !₂[8 * (k : ℝ) * r, y_b])

private noncomputable def detourP (w r : ℝ) (Y : Set (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) : ℤ → ℝ :=
  let k := (⌊sepAnchor r x 0 / r⌋ + 3) / 8
  let a := sepEntry w r x; let b := sepExit w r x
  let x_side := sepAnchor r x 0 + sepDetourDir r Y x * (4 * r)
  let L_h := |x_side - 8 * (k : ℝ) * r|; let L_tot := 2 * L_h + 8 * r
  insertFour (sepNode w r) (2 * k) a (a + (L_h / L_tot) * (b - a))
    (b - (L_h / L_tot) * (b - a)) b

private noncomputable def detourV (w r : ℝ) (Y : Set (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) : ℤ → EuclideanSpace ℝ (Fin 2) :=
  let k := (⌊sepAnchor r x 0 / r⌋ + 3) / 8
  let x_side := sepAnchor r x 0 + sepDetourDir r Y x * (4 * r)
  let y_a := if k % 2 = 0 then sepAnchor r x 1 - 4 * r else sepAnchor r x 1 + 4 * r
  let y_b := if k % 2 = 0 then sepAnchor r x 1 + 4 * r else sepAnchor r x 1 - 4 * r
  insertFour (sepVertex w r) (2 * k) !₂[8 * (k : ℝ) * r, y_a] !₂[x_side, y_a]
    !₂[x_side, y_b] !₂[8 * (k : ℝ) * r, y_b]

private lemma detourP_spec (w r : ℝ) (Y : Set (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) :
    let k := (⌊sepAnchor r x 0 / r⌋ + 3) / 8
    let a := sepEntry w r x; let b := sepExit w r x
    let x_side := sepAnchor r x 0 + sepDetourDir r Y x * (4 * r)
    let L_h := |x_side - 8 * (k : ℝ) * r|; let L_tot := 2 * L_h + 8 * r
    let c := a + (L_h / L_tot) * (b - a); let d := b - (L_h / L_tot) * (b - a)
    (∀ m ≤ 2 * k, detourP w r Y x m = sepNode w r m) ∧
    detourP w r Y x (2 * k + 1) = a ∧ detourP w r Y x (2 * k + 2) = c ∧
    detourP w r Y x (2 * k + 3) = d ∧ detourP w r Y x (2 * k + 4) = b ∧
    (∀ m : ℤ, 2 * k + 5 ≤ m → detourP w r Y x m = sepNode w r (m - 4)) :=
  insertFour_spec (sepNode w r) _ _ _ _ _

private lemma detourV_spec (w r : ℝ) (Y : Set (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) :
    let k := (⌊sepAnchor r x 0 / r⌋ + 3) / 8
    let x_side := sepAnchor r x 0 + sepDetourDir r Y x * (4 * r)
    let y_a := if k % 2 = 0 then sepAnchor r x 1 - 4 * r else sepAnchor r x 1 + 4 * r
    let y_b := if k % 2 = 0 then sepAnchor r x 1 + 4 * r else sepAnchor r x 1 - 4 * r
    (∀ m ≤ 2 * k, detourV w r Y x m = sepVertex w r m) ∧
    detourV w r Y x (2 * k + 1) = !₂[8 * (k : ℝ) * r, y_a] ∧
    detourV w r Y x (2 * k + 2) = !₂[x_side, y_a] ∧
    detourV w r Y x (2 * k + 3) = !₂[x_side, y_b] ∧
    detourV w r Y x (2 * k + 4) = !₂[8 * (k : ℝ) * r, y_b] ∧
    (∀ m : ℤ, 2 * k + 5 ≤ m → detourV w r Y x m = sepVertex w r (m - 4)) :=
  insertFour_spec (sepVertex w r) _ _ _ _ _

private lemma sepPhiDetour_eq_pwAffine (w r : ℝ) (Y : Set (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) :
    sepPhiDetour w r Y x = sepPwAffine (detourP w r Y x) (detourV w r Y x) :=
  rfl

private lemma detour_P_lt {s w : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hw : 1 ≤ w)
    (Y : Set (EuclideanSpace ℝ (Fin 2))) {x : EuclideanSpace ℝ (Fin 2)}
    (hx_strip : s ≤ x 1 ∧ x 1 ≤ w - s) :
    ∀ m : ℤ, detourP w (s / 100) Y x (m - 1) < detourP w (s / 100) Y x m := by
  let r := s / 100; have hr : 0 < r := by positivity
  have hw0 : 0 < w := by positivity
  obtain ⟨hab_lt, -, -, hab_sub, -, -, -, -, -, hq0_hi, -⟩ :=
    sepPhi_entry_exit_spec hs0 hs1 hw hx_strip
  change |(sepAnchor r x).ofLp 0 - _ * r| ≤ 3 * r at hq0_hi
  obtain ⟨-, -, hp_lt, -⟩ := sepNode_step hw0 hr
  set k := (⌊sepAnchor r x 0 / r⌋ + 3) / 8; set a := sepEntry w r x; set b := sepExit w r x
  set x_side := sepAnchor r x 0 + sepDetourDir r Y x * (4 * r)
  set L_h := |x_side - 8 * (k : ℝ) * r|; set L_tot := 2 * L_h + 8 * r
  have hLh_pos : 0 < L_h := by
    have hd := abs_le.mp hq0_hi
    rcases sepDetourDir_cases r Y x with hσ | hσ <;>
      simp only [x_side, L_h, hσ, one_mul, neg_one_mul]
    · rw [abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonpos (by linarith)]; linarith
  have hLtot_pos : 0 < L_tot := by positivity
  have hab_pos : 0 < b - a := sub_pos.mpr hab_lt
  set c := a + (L_h / L_tot) * (b - a); set d := b - (L_h / L_tot) * (b - a)
  have hac_lt : a < c := lt_add_of_pos_right a (mul_pos (div_pos hLh_pos hLtot_pos) hab_pos)
  have hcd_lt : c < d := by
    have hdiff : d - c = (8 * r / L_tot) * (b - a) := by
      simp only [c, d, L_tot]; field_simp [hLtot_pos.ne']; ring
    exact sub_pos.mp (hdiff ▸ mul_pos (div_pos (by positivity) hLtot_pos) hab_pos)
  have hdb_lt : d < b := sub_lt_self b (mul_pos (div_pos hLh_pos hLtot_pos) hab_pos)
  have hp2k_a : sepNode w r (2 * k) < a := (hab_sub ⟨le_rfl, hab_lt.le⟩).1
  have hb_p2k1 : b < sepNode w r (2 * k + 1) := (hab_sub ⟨hab_lt.le, le_rfl⟩).2
  obtain ⟨hp_le, hp1, hp2, hp3, hp4, hp_ge⟩ := detourP_spec w r Y x
  intro m
  rcases (by omega : m ≤ 2 * k ∨ m = 2 * k + 1 ∨ m = 2 * k + 2 ∨ m = 2 * k + 3 ∨
      m = 2 * k + 4 ∨ m = 2 * k + 5 ∨ 2 * k + 6 ≤ m) with
    hm | rfl | rfl | rfl | rfl | rfl | hm
  · rw [hp_le (m - 1) (by omega), hp_le m hm]; exact hp_lt m
  · rw [show 2 * k + 1 - 1 = 2 * k by omega, hp_le _ le_rfl, hp1]; exact hp2k_a
  · rw [show 2 * k + 2 - 1 = 2 * k + 1 by omega, hp1, hp2]; exact hac_lt
  · rw [show 2 * k + 3 - 1 = 2 * k + 2 by omega, hp2, hp3]; exact hcd_lt
  · rw [show 2 * k + 4 - 1 = 2 * k + 3 by omega, hp3, hp4]; exact hdb_lt
  · rw [show 2 * k + 5 - 1 = 2 * k + 4 by omega, hp4, hp_ge _ le_rfl,
      show 2 * k + 5 - 4 = 2 * k + 1 by omega]; exact hb_p2k1
  · rw [hp_ge (m - 1) (by omega), hp_ge m (by omega), show m - 1 - 4 = m - 4 - 1 by omega]
    exact hp_lt (m - 4)

private lemma detour_speed {s w : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hw : 1 ≤ w)
    (Y : Set (EuclideanSpace ℝ (Fin 2))) {x : EuclideanSpace ℝ (Fin 2)}
    (hx_strip : s ≤ x 1 ∧ x 1 ≤ w - s) :
    let r := s / 100; let C₁ := 3 * (w / r)
    ∀ m : ℤ,
      C₁⁻¹ ≤ ‖sepPhiDetour w r Y x (detourP w r Y x m) -
          sepPhiDetour w r Y x (detourP w r Y x (m - 1))‖ /
          (detourP w r Y x m - detourP w r Y x (m - 1)) ∧
        ‖sepPhiDetour w r Y x (detourP w r Y x m) -
          sepPhiDetour w r Y x (detourP w r Y x (m - 1))‖ /
          (detourP w r Y x m - detourP w r Y x (m - 1)) ≤ C₁ := by
  dsimp only; let r := s / 100; have hr : 0 < r := by positivity
  have hw0 : 0 < w := by positivity
  obtain ⟨hab_lt, hab_diff, -, hab_sub, -, -, ha_val, hb_val, -, hq0_hi, -⟩ :=
    sepPhi_entry_exit_spec hs0 hs1 hw hx_strip
  change |(sepAnchor r x).ofLp 0 - _ * r| ≤ 3 * r at hq0_hi
  obtain ⟨-, -, hp_lt, -⟩ := sepNode_step hw0 hr
  obtain ⟨hnode_phi, haff_phi, -⟩ := sepPhi_pwAffine_spec hw0 hr
  set k := (⌊sepAnchor r x 0 / r⌋ + 3) / 8; set a := sepEntry w r x; set b := sepExit w r x
  set σ := sepDetourDir r Y x; set x_side := sepAnchor r x 0 + σ * (4 * r)
  set L_h := |x_side - 8 * (k : ℝ) * r|; set L_tot := 2 * L_h + 8 * r
  have hLh_bnd : r ≤ L_h ∧ L_h ≤ 7 * r := by
    have hd := abs_le.mp hq0_hi
    rcases sepDetourDir_cases r Y x with hσ | hσ <;>
      simp only [x_side, L_h, σ, hσ, one_mul, neg_one_mul]
    · rw [abs_of_nonneg (by linarith)]; exact ⟨by linarith, by linarith⟩
    · rw [abs_of_nonpos (by linarith)]; exact ⟨by linarith, by linarith⟩
  have hLh_pos : 0 < L_h := hr.trans_le hLh_bnd.1
  have hLtot_lo : 10 * r ≤ L_tot := by simp only [L_tot]; linarith
  have hLtot_hi : L_tot ≤ 22 * r := by simp only [L_tot]; linarith
  have hLtot_pos : 0 < L_tot := by positivity
  have hab_pos : 0 < b - a := sub_pos.mpr hab_lt
  set c := a + (L_h / L_tot) * (b - a); set d := b - (L_h / L_tot) * (b - a)
  set y_a := if k % 2 = 0 then sepAnchor r x 1 - 4 * r else sepAnchor r x 1 + 4 * r
  set y_b := if k % 2 = 0 then sepAnchor r x 1 + 4 * r else sepAnchor r x 1 - 4 * r
  have hcd_diff : d - c = (8 * r / L_tot) * (b - a) := by
    simp only [c, d, L_tot]; field_simp [hLtot_pos.ne']; ring
  have hp2k_a : sepNode w r (2 * k) < a := (hab_sub ⟨le_rfl, hab_lt.le⟩).1
  have hb_p2k1 : b < sepNode w r (2 * k + 1) := (hab_sub ⟨hab_lt.le, le_rfl⟩).2
  have haff_2k : ∀ t ∈ Icc (sepNode w r (2 * k)) (sepNode w r (2 * k + 1)),
      sepPhi w r t = ((sepNode w r (2 * k + 1) - t) /
          (sepNode w r (2 * k + 1) - sepNode w r (2 * k))) • sepPhi w r (sepNode w r (2 * k)) +
        ((t - sepNode w r (2 * k)) / (sepNode w r (2 * k + 1) - sepNode w r (2 * k))) •
          sepPhi w r (sepNode w r (2 * k + 1)) := fun t ht ↦ by
    have h := haff_phi (2 * k + 1) t (by simpa using ht)
    simp only [add_sub_cancel_right] at h; exact h
  have hsub_left := affine_subinterval (by simpa using hp_lt (2 * k + 1)) hp2k_a
    (fun t ht ↦ ⟨ht.1, (ht.2.trans hab_lt.le).trans hb_p2k1.le⟩) haff_2k
  have hsub_right := affine_subinterval (by simpa using hp_lt (2 * k + 1)) hb_p2k1
    (fun t ht ↦ ⟨(hp2k_a.le.trans hab_lt.le).trans ht.1, ht.2⟩) haff_2k
  set C₁ := 3 * (w / r)
  have h100 : (100 : ℝ) ≤ w / r := by rw [le_div_iff₀ hr]; simp only [r]; linarith
  have h8rw : 8 * r ≤ w := by simp only [r]; linarith
  have hv_bnd : C₁⁻¹ ≤ (w + 8 * r) / (8 * r) ∧ (w + 8 * r) / (8 * r) ≤ C₁ / 3 := by
    refine ⟨(inv_le_one_of_one_le₀ (by simp only [C₁]; linarith)).trans
      ((one_le_div (by positivity)).mpr (by linarith)), ?_⟩
    simp only [C₁]; rw [mul_div_cancel_left₀ _ (by norm_num),
      div_le_div_iff₀ (by positivity) hr]; nlinarith
  have hdet_speed : C₁⁻¹ ≤ L_tot / (b - a) ∧ L_tot / (b - a) ≤ C₁ := by
    rw [show L_tot / (b - a) = (L_tot / (8 * r)) * ((w + 8 * r) / (8 * r)) by
      change b - a = 8 * r / ((w + 8 * r) / (8 * r)) at hab_diff
      rw [hab_diff]; field_simp [hr.ne', (by positivity : (0 : ℝ) < w + 8 * r).ne']]
    have hL1 : 1 ≤ L_tot / (8 * r) := (one_le_div (by positivity)).mpr (by linarith)
    have hL3 : L_tot / (8 * r) ≤ 3 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    exact ⟨(one_mul C₁⁻¹).symm.trans_le (mul_le_mul hL1 hv_bnd.1 (by positivity) (by positivity)),
      (mul_le_mul hL3 hv_bnd.2 (by positivity) (by positivity)).trans (by linarith)⟩
  have hy_abs : |y_b - y_a| = 8 * r := by
    dsimp only [y_a, y_b]; split_ifs
    · rw [show sepAnchor r x 1 + 4 * r - (sepAnchor r x 1 - 4 * r) = 8 * r by ring,
        abs_of_pos (by positivity)]
    · rw [show sepAnchor r x 1 - 4 * r - (sepAnchor r x 1 + 4 * r) = -(8 * r) by ring,
        abs_neg, abs_of_pos (by positivity)]
  have hspeed_2k1 :
      ‖sepPhi w r (sepNode w r (2 * k + 1)) - sepPhi w r (sepNode w r (2 * k))‖ /
        (sepNode w r (2 * k + 1) - sepNode w r (2 * k)) = (w + 8 * r) / (8 * r) := by
    simpa [add_sub_cancel_right] using sepPhi_speed hw0 hr (2 * k + 1)
  have hbase : ∀ n : ℤ, ‖sepVertex w r n - sepVertex w r (n - 1)‖ /
      (sepNode w r n - sepNode w r (n - 1)) = (w + 8 * r) / (8 * r) := fun n ↦ by
    have hs := sepPhi_speed hw0 hr n; rwa [hnode_phi n, hnode_phi (n - 1)] at hs
  obtain ⟨hp_le, hp1, hp2, hp3, hp4, hp_ge⟩ := detourP_spec w r Y x
  obtain ⟨hv_le, hv1, hv2, hv3, hv4, hv_ge⟩ := detourV_spec w r Y x
  obtain ⟨hnode', -, -⟩ :=
    sepPwAffine_spec (v := detourV w r Y x) (detour_P_lt hs0 hs1 hw Y hx_strip)
  intro m
  rw [sepPhiDetour_eq_pwAffine, hnode' m, hnode' (m - 1)]
  rcases (by omega : m ≤ 2 * k ∨ m = 2 * k + 1 ∨ m = 2 * k + 2 ∨ m = 2 * k + 3 ∨
      m = 2 * k + 4 ∨ m = 2 * k + 5 ∨ 2 * k + 6 ≤ m) with
    hm | rfl | rfl | rfl | rfl | rfl | hm
  · rw [hp_le m hm, hp_le (m - 1) (by omega), hv_le m hm, hv_le (m - 1) (by omega), hbase m]
    exact ⟨hv_bnd.1, hv_bnd.2.trans (by linarith)⟩
  · rw [show 2 * k + 1 - 1 = 2 * k by omega, hp1, hp_le _ le_rfl, hv1, hv_le _ le_rfl,
      ← ha_val, ← hnode_phi (2 * k)]
    change _ ≤ ‖sepPhi w r a - sepPhi w r (sepNode w r (2 * k))‖ / _ ∧ _
    rw [hsub_left.1, hspeed_2k1]
    exact ⟨hv_bnd.1, hv_bnd.2.trans (by linarith)⟩
  · rw [show 2 * k + 2 - 1 = 2 * k + 1 by omega, hp2, hp1, hv2, hv1,
      show (!₂[x_side, y_a] - !₂[8 * (k : ℝ) * r, y_a] : EuclideanSpace ℝ (Fin 2)) =
        !₂[x_side - 8 * (k : ℝ) * r, 0] by ext i; fin_cases i <;> simp, norm_vec2_zero_right,
      show |x_side - 8 * (k : ℝ) * r| = L_h from rfl, show c - a = (L_h / L_tot) * (b - a) by
        simp [c], show L_h / ((L_h / L_tot) * (b - a)) = L_tot / (b - a) by
        field_simp [hLh_pos.ne', hLtot_pos.ne', hab_pos.ne']]; exact hdet_speed
  · rw [show 2 * k + 3 - 1 = 2 * k + 2 by omega, hp3, hp2, hv3, hv2, hcd_diff,
      show (!₂[x_side, y_b] - !₂[x_side, y_a] : EuclideanSpace ℝ (Fin 2)) =
        !₂[0, y_b - y_a] by ext i; fin_cases i <;> simp, norm_vec2_zero_left, hy_abs,
      show (8 * r) / ((8 * r / L_tot) * (b - a)) = L_tot / (b - a) by
        field_simp [hr.ne', hLtot_pos.ne', hab_pos.ne']]; exact hdet_speed
  · rw [show 2 * k + 4 - 1 = 2 * k + 3 by omega, hp4, hp3, hv4, hv3,
      show (!₂[8 * (k : ℝ) * r, y_b] - !₂[x_side, y_b] : EuclideanSpace ℝ (Fin 2)) =
        !₂[8 * (k : ℝ) * r - x_side, 0] by ext i; fin_cases i <;> simp, norm_vec2_zero_right,
      abs_sub_comm, show |x_side - 8 * (k : ℝ) * r| = L_h from rfl,
      show b - d = (L_h / L_tot) * (b - a) by simp [d],
      show L_h / ((L_h / L_tot) * (b - a)) = L_tot / (b - a) by
        field_simp [hLh_pos.ne', hLtot_pos.ne', hab_pos.ne']]; exact hdet_speed
  · rw [show 2 * k + 5 - 1 = 2 * k + 4 by omega, hp_ge _ le_rfl, hp4, hv_ge _ le_rfl, hv4,
      show 2 * k + 5 - 4 = 2 * k + 1 by omega, ← hb_val, ← hnode_phi (2 * k + 1)]
    change _ ≤ ‖sepPhi w r (sepNode w r (2 * k + 1)) - sepPhi w r b‖ / _ ∧ _
    rw [hsub_right.1, hspeed_2k1]
    exact ⟨hv_bnd.1, hv_bnd.2.trans (by linarith)⟩
  · rw [hp_ge m (by omega), hp_ge (m - 1) (by omega), hv_ge m (by omega),
      hv_ge (m - 1) (by omega), show m - 1 - 4 = m - 4 - 1 by omega, hbase (m - 4)]
    exact ⟨hv_bnd.1, hv_bnd.2.trans (by linarith)⟩

private lemma detour_V_ortho (w r : ℝ) (Y : Set (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) :
    ∀ m : ℤ, (m % 2 = 1 → detourV w r Y x m 0 = detourV w r Y x (m - 1) 0) ∧
      (m % 2 = 0 → detourV w r Y x m 1 = detourV w r Y x (m - 1) 1) := by
  set k := (⌊sepAnchor r x 0 / r⌋ + 3) / 8
  obtain ⟨hv_le, hv1, hv2, hv3, hv4, hv_ge⟩ := detourV_spec w r Y x
  have hb0 : ∀ n : ℤ, n % 2 = 1 → sepVertex w r n 0 = sepVertex w r (n - 1) 0 := fun n _ ↦ by
    simp [show n / 2 = (n - 1) / 2 by omega]
  have hb1 : ∀ n : ℤ, n % 2 = 0 → sepVertex w r n 1 = sepVertex w r (n - 1) 1 := fun n _ ↦ by
    simp [show (n % 4 = 1 ∨ n % 4 = 2) ↔ ((n - 1) % 4 = 1 ∨ (n - 1) % 4 = 2) by omega]
  intro m
  rcases (by omega : m ≤ 2 * k ∨ m = 2 * k + 1 ∨ m = 2 * k + 2 ∨ m = 2 * k + 3 ∨
      m = 2 * k + 4 ∨ m = 2 * k + 5 ∨ 2 * k + 6 ≤ m) with
    hm | rfl | rfl | rfl | rfl | rfl | hm
  · rw [hv_le m hm, hv_le (m - 1) (by omega)]; exact ⟨hb0 m, hb1 m⟩
  · rw [show 2 * k + 1 - 1 = 2 * k by omega, hv1, hv_le _ le_rfl]
    exact ⟨fun _ ↦ by rw [sepVertex_apply_zero, show (2 * k) / 2 = k by omega]; rfl,
      fun h ↦ absurd h (by omega)⟩
  · rw [show 2 * k + 2 - 1 = 2 * k + 1 by omega, hv2, hv1]
    exact ⟨fun h ↦ absurd h (by omega), fun _ ↦ rfl⟩
  · rw [show 2 * k + 3 - 1 = 2 * k + 2 by omega, hv3, hv2]
    exact ⟨fun _ ↦ rfl, fun h ↦ absurd h (by omega)⟩
  · rw [show 2 * k + 4 - 1 = 2 * k + 3 by omega, hv4, hv3]
    exact ⟨fun h ↦ absurd h (by omega), fun _ ↦ rfl⟩
  · rw [show 2 * k + 5 - 1 = 2 * k + 4 by omega, hv_ge _ le_rfl, hv4,
      show 2 * k + 5 - 4 = 2 * k + 1 by omega]
    exact ⟨fun _ ↦ by rw [sepVertex_apply_zero, show (2 * k + 1) / 2 = k by omega]; rfl,
      fun h ↦ absurd h (by omega)⟩
  · rw [hv_ge m (by omega), hv_ge (m - 1) (by omega), show m - 1 - 4 = m - 4 - 1 by omega]
    exact ⟨fun h ↦ hb0 (m - 4) (by omega), fun h ↦ hb1 (m - 4) (by omega)⟩

private lemma detour_mid_frontier {s w : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hw : 1 ≤ w)
    (Y : Set (EuclideanSpace ℝ (Fin 2))) {x : EuclideanSpace ℝ (Fin 2)}
    (hx_strip : s ≤ x 1 ∧ x 1 ≤ w - s) :
    let r := s / 100; let k := (⌊sepAnchor r x 0 / r⌋ + 3) / 8
    ∀ m : ℤ, (m = 2 * k + 2 ∨ m = 2 * k + 3 ∨ m = 2 * k + 4) →
      ∀ z ∈ segment ℝ (detourV w r Y x (m - 1)) (detourV w r Y x m),
        z ∈ frontier (sepSquare r x) ∧ 0 ≤ sepDetourDir r Y x * (z 0 - 8 * (k : ℝ) * r) := by
  dsimp only; let r := s / 100; have hr : 0 < r := by positivity
  obtain ⟨-, -, -, -, -, -, -, -, -, hq0_hi, -⟩ := sepPhi_entry_exit_spec hs0 hs1 hw hx_strip
  change |(sepAnchor r x).ofLp 0 - _ * r| ≤ 3 * r at hq0_hi
  set k := (⌊sepAnchor r x 0 / r⌋ + 3) / 8; set σ := sepDetourDir r Y x
  have hσ_cases : σ = 1 ∨ σ = -1 := sepDetourDir_cases r Y x
  set x_side := sepAnchor r x 0 + σ * (4 * r); set L_h := |x_side - 8 * (k : ℝ) * r|
  have hLh_eq : σ * (x_side - 8 * (k : ℝ) * r) = L_h ∧ r ≤ L_h := by
    have hd := abs_le.mp hq0_hi
    rcases hσ_cases with hσ | hσ <;> simp only [x_side, L_h, σ, hσ, one_mul, neg_one_mul]
    · rw [abs_of_nonneg (by linarith)]; exact ⟨by ring, by linarith⟩
    · rw [abs_of_nonpos (by linarith)]; exact ⟨by ring, by linarith⟩
  set y_a := if k % 2 = 0 then sepAnchor r x 1 - 4 * r else sepAnchor r x 1 + 4 * r
  set y_b := if k % 2 = 0 then sepAnchor r x 1 + 4 * r else sepAnchor r x 1 - 4 * r
  have hy_abs : |y_a - sepAnchor r x 1| = 4 * r ∧ |y_b - sepAnchor r x 1| = 4 * r := by
    dsimp only [y_a, y_b]; split_ifs
    · exact ⟨by rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)],
        by rw [add_sub_cancel_left, abs_of_pos (by positivity)]⟩
    · exact ⟨by rw [add_sub_cancel_left, abs_of_pos (by positivity)],
        by rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]⟩
  have hx_abs : |x_side - sepAnchor r x 0| = 4 * r := by
    simp only [x_side, add_sub_cancel_left, abs_mul, abs_of_pos (by positivity : 0 < 4 * r)]
    rcases hσ_cases with h | h <;> rw [h] <;> norm_num
  obtain ⟨-, hv1, hv2, hv3, hv4, -⟩ := detourV_spec w r Y x
  have hhoriz : ∀ y : ℝ, |y - sepAnchor r x 1| = 4 * r →
      ∀ u ∈ segment ℝ (!₂[8 * (k : ℝ) * r, y] : EuclideanSpace ℝ (Fin 2)) !₂[x_side, y],
        u ∈ frontier (sepSquare r x) ∧ 0 ≤ σ * (u 0 - 8 * (k : ℝ) * r) := fun y hy u hu ↦ by
    have hc0 := coord_mem_segment hu 0; have hc1 := coord_mem_segment hu 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, min_self, max_self] at hc0 hc1
    have h8q : |8 * (k : ℝ) * r - sepAnchor r x 0| ≤ 4 * r := by
      rw [abs_sub_comm]; linarith [hq0_hi]
    have h8q' := abs_le.mp h8q
    have hx' := abs_le.mp hx_abs.le
    have hu0 : |u 0 - sepAnchor r x 0| ≤ 4 * r := abs_le.mpr
      ⟨by rcases min_cases (8 * (k : ℝ) * r) x_side with ⟨h, -⟩ | ⟨h, -⟩ <;>
            rw [h] at hc0 <;> linarith [hc0.1],
       by rcases max_cases (8 * (k : ℝ) * r) x_side with ⟨h, -⟩ | ⟨h, -⟩ <;>
            rw [h] at hc0 <;> linarith [hc0.2]⟩
    rw [(sepSquare_topology hr x).2.2, mem_ofPred_eq, supNorm_def, PiLp.sub_apply,
      PiLp.sub_apply, le_antisymm hc1.2 hc1.1, hy, max_eq_right hu0]
    refine ⟨rfl, ?_⟩
    rcases hσ_cases with hσ | hσ <;> simp only [hσ, one_mul, neg_one_mul] at hLh_eq ⊢
    · have hle : 8 * (k : ℝ) * r ≤ x_side := by linarith [hLh_eq.1, hLh_eq.2]
      rw [min_eq_left hle] at hc0; linarith [hc0.1]
    · have hle : x_side ≤ 8 * (k : ℝ) * r := by linarith [hLh_eq.1, hLh_eq.2]
      rw [max_eq_left hle] at hc0; linarith [hc0.2]
  intro m hm z hz
  rcases hm with rfl | rfl | rfl
  · rw [show 2 * k + 2 - 1 = 2 * k + 1 by omega, hv1, hv2] at hz; exact hhoriz y_a hy_abs.1 z hz
  · rw [show 2 * k + 3 - 1 = 2 * k + 2 by omega, hv2, hv3] at hz
    have hc0 := coord_mem_segment hz 0; have hc1 := coord_mem_segment hz 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, min_self, max_self] at hc0 hc1
    have hya' := abs_le.mp hy_abs.1.le
    have hyb' := abs_le.mp hy_abs.2.le
    have hz1 : |z 1 - sepAnchor r x 1| ≤ 4 * r := abs_le.mpr
      ⟨by rcases min_cases y_a y_b with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at hc1 <;> linarith [hc1.1],
       by rcases max_cases y_a y_b with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at hc1 <;> linarith [hc1.2]⟩
    rw [(sepSquare_topology hr x).2.2, mem_ofPred_eq, supNorm_def, PiLp.sub_apply,
      PiLp.sub_apply, le_antisymm hc0.2 hc0.1, hx_abs, max_eq_left hz1, hLh_eq.1]
    exact ⟨rfl, hr.le.trans hLh_eq.2⟩
  · rw [show 2 * k + 4 - 1 = 2 * k + 3 by omega, hv3, hv4, segment_symm] at hz
    exact hhoriz y_b hy_abs.2 z hz

private lemma detour_V_y_bnd {w r : ℝ} (Y : Set (EuclideanSpace ℝ (Fin 2)))
    {x : EuclideanSpace ℝ (Fin 2)}
    (hq1 : 4 * r ≤ sepAnchor r x 1 ∧ sepAnchor r x 1 ≤ w - 4 * r) :
    let k := (⌊sepAnchor r x 0 / r⌋ + 3) / 8
    (∀ i : ℤ, (i = 2 * k - 1 ∨ i = 2 * k ∨ i = 2 * k + 1 ∨ i = 2 * k + 2) →
      if k % 2 = 0 then detourV w r Y x i 1 ≤ sepAnchor r x 1 - 4 * r
      else sepAnchor r x 1 + 4 * r ≤ detourV w r Y x i 1) ∧
    (∀ i : ℤ, (i = 2 * k + 3 ∨ i = 2 * k + 4 ∨ i = 2 * k + 5 ∨ i = 2 * k + 6) →
      if k % 2 = 0 then sepAnchor r x 1 + 4 * r ≤ detourV w r Y x i 1
      else detourV w r Y x i 1 ≤ sepAnchor r x 1 - 4 * r) := by
  dsimp only; set k := (⌊sepAnchor r x 0 / r⌋ + 3) / 8
  obtain ⟨hv_le, hv1, hv2, hv3, hv4, hv_ge⟩ := detourV_spec w r Y x
  have hsv := sepVertex_apply_one w r
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rcases hi with rfl | rfl | rfl | rfl
    · rw [hv_le _ (by omega), hsv]; split_ifs with hk h1 h2
      · exfalso; have : (2 * k - 1) % 4 = 3 := by omega
        rcases h1 with h | h <;> omega
      · linarith [hq1.1]
      · linarith [hq1.2]
      · exfalso; have : (2 * k - 1) % 4 = 1 := by omega
        exact h2 (Or.inl this)
    · rw [hv_le _ le_rfl, hsv]; split_ifs with hk h1 h2
      · exfalso; have : (2 * k) % 4 = 0 := by omega
        rcases h1 with h | h <;> omega
      · linarith [hq1.1]
      · linarith [hq1.2]
      · exfalso; have : (2 * k) % 4 = 2 := by omega
        exact h2 (Or.inr this)
    · rw [hv1]; simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
      split_ifs <;> linarith
    · rw [hv2]; simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
      split_ifs <;> linarith
  · rcases hi with rfl | rfl | rfl | rfl
    · rw [hv3]; simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
      split_ifs <;> linarith
    · rw [hv4]; simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
      split_ifs <;> linarith
    · rw [hv_ge _ le_rfl, show 2 * k + 5 - 4 = 2 * k + 1 by omega, hsv]
      split_ifs with hk h1 h2
      · linarith [hq1.2]
      · exfalso; have : (2 * k + 1) % 4 = 1 := by omega
        exact h1 (Or.inl this)
      · exfalso; have : (2 * k + 1) % 4 = 3 := by omega
        rcases h2 with h | h <;> omega
      · linarith [hq1.1]
    · rw [hv_ge _ (by omega), show 2 * k + 6 - 4 = 2 * k + 2 by omega, hsv]
      split_ifs with hk h1 h2
      · linarith [hq1.2]
      · exfalso; have : (2 * k + 2) % 4 = 2 := by omega
        exact h1 (Or.inr this)
      · exfalso; have : (2 * k + 2) % 4 = 0 := by omega
        rcases h2 with h | h <;> omega
      · linarith [hq1.1]

private lemma detour_sep_lt {s w : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hw : 1 ≤ w)
    (Y : Set (EuclideanSpace ℝ (Fin 2))) {x : EuclideanSpace ℝ (Fin 2)}
    (hx_strip : s ≤ x 1 ∧ x 1 ≤ w - s) :
    let r := s / 100
    ∀ {j m : ℤ}, j < m → 2 ≤ |j - m| →
      ∀ p ∈ segment ℝ (detourV w r Y x (j - 1)) (detourV w r Y x j),
      ∀ q ∈ segment ℝ (detourV w r Y x (m - 1)) (detourV w r Y x m), r ≤ ‖p - q‖ := by
  dsimp only; let r := s / 100; have hr : 0 < r := by positivity
  have hw0 : 0 < w := by positivity
  have hrw : 8 * r ≤ w := by simp only [r]; linarith
  obtain ⟨hab_lt, -, -, hab_sub, -, -, ha_val, hb_val, -, hq0_hi, hq1_lo, hq1_hi, hsep_other⟩ :=
    sepPhi_entry_exit_spec hs0 hs1 hw hx_strip
  change |(sepAnchor r x).ofLp 0 - _ * r| ≤ 3 * r at hq0_hi
  change 99 * r ≤ (sepAnchor r x).ofLp 1 at hq1_lo
  change (sepAnchor r x).ofLp 1 ≤ w - 99 * r at hq1_hi
  have hq1_4 : 4 * r ≤ sepAnchor r x 1 ∧ sepAnchor r x 1 ≤ w - 4 * r :=
    ⟨by linarith, by linarith⟩
  obtain ⟨hnode_phi, -, hseg_phi⟩ := sepPhi_pwAffine_spec hw0 hr
  set k := (⌊sepAnchor r x 0 / r⌋ + 3) / 8; set σ := sepDetourDir r Y x
  set x_side := sepAnchor r x 0 + σ * (4 * r)
  obtain ⟨hv_le, hv1, hv2, hv3, hv4, hv_ge⟩ := detourV_spec w r Y x
  have hy_bnd := detour_V_y_bnd Y hq1_4
  have hmid := detour_mid_frontier hs0 hs1 hw Y hx_strip
  have hout : ∀ l : ℤ, (l ≤ 2 * k → segment ℝ (detourV w r Y x (l - 1)) (detourV w r Y x l) =
        segment ℝ (sepPhi w r (sepNode w r (l - 1))) (sepPhi w r (sepNode w r l))) ∧
      (2 * k + 6 ≤ l → segment ℝ (detourV w r Y x (l - 1)) (detourV w r Y x l) =
        segment ℝ (sepPhi w r (sepNode w r (l - 5))) (sepPhi w r (sepNode w r (l - 4)))) :=
    fun l ↦ ⟨fun hl ↦ by rw [hv_le (l - 1) (by omega), hv_le l hl, hnode_phi, hnode_phi],
      fun hl ↦ by rw [hv_ge (l - 1) (by omega), hv_ge l (by omega), hnode_phi, hnode_phi,
        show l - 1 - 4 = l - 5 by omega]⟩
  intro j m hlt hjm p hp q hq
  change p ∈ segment ℝ (detourV w r Y x (j - 1)) (detourV w r Y x j) at hp
  change q ∈ segment ℝ (detourV w r Y x (m - 1)) (detourV w r Y x m) at hq
  have hjm2 : j + 2 ≤ m := by rcases le_abs.mp hjm with h | h <;> omega
  by_cases hy_pair : (j = 2 * k ∨ j = 2 * k + 1 ∨ j = 2 * k + 2) ∧
      (m = 2 * k + 4 ∨ m = 2 * k + 5 ∨ m = 2 * k + 6)
  · have hj1 := hy_bnd.1 (j - 1) (by rcases hy_pair.1 with rfl | rfl | rfl <;> omega)
    have hj2 := hy_bnd.1 j (by rcases hy_pair.1 with rfl | rfl | rfl <;> omega)
    have hm1 := hy_bnd.2 (m - 1) (by rcases hy_pair.2 with rfl | rfl | rfl <;> omega)
    have hm2 := hy_bnd.2 m (by rcases hy_pair.2 with rfl | rfl | rfl <;> omega)
    refine sep_segment_of_coord hr.le hp hq 1 ?_
    split_ifs at hj1 hj2 hm1 hm2
    · exact Or.inl (by
        have h1 : max (detourV w r Y x (j - 1) 1) (detourV w r Y x j 1) ≤
            sepAnchor r x 1 - 4 * r := max_le hj1 hj2
        have h2 : sepAnchor r x 1 + 4 * r ≤
            min (detourV w r Y x (m - 1) 1) (detourV w r Y x m 1) := le_min hm1 hm2
        change _ + r ≤ _; linarith)
    · exact Or.inr (by
        have h1 : max (detourV w r Y x (m - 1) 1) (detourV w r Y x m 1) ≤
            sepAnchor r x 1 - 4 * r := max_le hm1 hm2
        have h2 : sepAnchor r x 1 + 4 * r ≤
            min (detourV w r Y x (j - 1) 1) (detourV w r Y x j 1) := le_min hj1 hj2
        change _ + r ≤ _; linarith)
  · by_cases hx_pair : (j = 2 * k + 1 ∧ m = 2 * k + 3) ∨ (j = 2 * k + 3 ∧ m = 2 * k + 5)
    · have hx8 : ∀ l : ℤ, (l = 2 * k ∨ l = 2 * k + 1 ∨ l = 2 * k + 4 ∨ l = 2 * k + 5) →
          detourV w r Y x l 0 = 8 * (k : ℝ) * r := fun l hl ↦ by
        rcases hl with rfl | rfl | rfl | rfl
        · rw [hv_le _ le_rfl, sepVertex_apply_zero, show (2 * k) / 2 = k by omega]
        · rw [hv1]; rfl
        · rw [hv4]; rfl
        · rw [hv_ge _ le_rfl, show 2 * k + 5 - 4 = 2 * k + 1 by omega,
            sepVertex_apply_zero, show (2 * k + 1) / 2 = k by omega]
      have hx_gap : x_side - 8 * (k : ℝ) * r ≤ -r ∨ r ≤ x_side - 8 * (k : ℝ) * r := by
        have hd := abs_le.mp hq0_hi
        rcases (sepDetourDir_cases r Y x : σ = 1 ∨ σ = -1) with hσ | hσ
        · exact Or.inr (by dsimp only [x_side, σ]; rw [hσ, one_mul]; linarith)
        · exact Or.inl (by dsimp only [x_side, σ]; rw [hσ, neg_one_mul]; linarith)
      refine sep_segment_of_coord hr.le hp hq 0 ?_
      rcases hx_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have h0a := hx8 (2 * k) (Or.inl rfl)
        have h0b := hx8 (2 * k + 1) (Or.inr (Or.inl rfl))
        have h2v : detourV w r Y x (2 * k + 2) 0 = x_side := by rw [hv2]; rfl
        have h3v : detourV w r Y x (2 * k + 3) 0 = x_side := by rw [hv3]; rfl
        rw [show 2 * k + 1 - 1 = 2 * k by omega, show 2 * k + 3 - 1 = 2 * k + 2 by omega,
          h0a, h0b, h2v, h3v, min_self, max_self, min_self, max_self]
        rcases hx_gap with h | h
        · exact Or.inr (by change x_side + r ≤ _; linarith)
        · exact Or.inl (by change 8 * (k : ℝ) * r + r ≤ _; linarith)
      · have h0a := hx8 (2 * k + 4) (Or.inr (Or.inr (Or.inl rfl)))
        have h0b := hx8 (2 * k + 5) (Or.inr (Or.inr (Or.inr rfl)))
        have h2v : detourV w r Y x (2 * k + 2) 0 = x_side := by rw [hv2]; rfl
        have h3v : detourV w r Y x (2 * k + 3) 0 = x_side := by rw [hv3]; rfl
        rw [show 2 * k + 3 - 1 = 2 * k + 2 by omega, show 2 * k + 5 - 1 = 2 * k + 4 by omega,
          h2v, h3v, h0a, h0b, min_self, max_self, min_self, max_self]
        rcases hx_gap with h | h
        · exact Or.inl (by change x_side + r ≤ _; linarith)
        · exact Or.inr (by change 8 * (k : ℝ) * r + r ≤ _; linarith)
    · by_cases hj_mid : j = 2 * k + 2 ∨ j = 2 * k + 3 ∨ j = 2 * k + 4
      · have hm6 : 2 * k + 6 ≤ m := by
          rcases hj_mid with rfl | rfl | rfl <;> omega
        have hp_sq := frontier_subset_iff_isClosed.mpr (sepSquare_topology hr x).1
          (hmid j hj_mid p hp).1
        rw [← dist_eq_norm, dist_comm]; rw [(hout m).2 hm6] at hq
        exact hsep_other (m - 5) (by omega) q
          (by simpa [show m - 5 + 1 = m - 4 by omega] using hq) p hp_sq
      · by_cases hm_mid : m = 2 * k + 2 ∨ m = 2 * k + 3 ∨ m = 2 * k + 4
        · have hj0 : j ≤ 2 * k := by
            rcases hm_mid with rfl | rfl | rfl <;> omega
          have hq_sq := frontier_subset_iff_isClosed.mpr (sepSquare_topology hr x).1
            (hmid m hm_mid q hq).1
          rw [← dist_eq_norm]; rw [(hout j).1 hj0] at hp
          exact hsep_other (j - 1) (by omega) p (by simpa [sub_add_cancel] using hp) q hq_sq
        · let orig : ℤ → ℤ := fun l ↦
            if l ≤ 2 * k then l else if l ≤ 2 * k + 5 then 2 * k + 1 else l - 4
          have hseg_o : ∀ l : ℤ, ¬ (l = 2 * k + 2 ∨ l = 2 * k + 3 ∨ l = 2 * k + 4) →
              segment ℝ (detourV w r Y x (l - 1)) (detourV w r Y x l) ⊆
                segment ℝ (sepPhi w r (sepNode w r (orig l - 1)))
                  (sepPhi w r (sepNode w r (orig l))) := fun l hl ↦ by
            rcases (by omega : l ≤ 2 * k ∨ l = 2 * k + 1 ∨ l = 2 * k + 5 ∨ 2 * k + 6 ≤ l) with
              h | rfl | rfl | h
            · simp only [orig, h, ↓reduceIte]; exact ((hout l).1 h).subset
            · simp only [orig, show ¬ 2 * k + 1 ≤ 2 * k by omega,
                show 2 * k + 1 ≤ 2 * k + 5 by omega, ↓reduceIte, add_sub_cancel_right]
              rw [hv_le _ le_rfl, hv1, ← ha_val, ← hnode_phi (2 * k)]
              exact (convex_segment _ _).segment_subset (left_mem_segment _ _ _)
                (by simpa [add_sub_cancel_right] using (hseg_phi (2 * k + 1) (sepEntry w r x)
                  (by simpa using Ioo_subset_Icc_self (hab_sub ⟨le_rfl, hab_lt.le⟩))))
            · simp only [orig, show ¬ 2 * k + 5 ≤ 2 * k by omega, le_rfl, ↓reduceIte,
                add_sub_cancel_right]
              rw [show 2 * k + 5 - 1 = 2 * k + 4 by omega, hv4, hv_ge _ le_rfl,
                show 2 * k + 5 - 4 = 2 * k + 1 by omega, ← hb_val, ← hnode_phi (2 * k + 1)]
              exact (convex_segment _ _).segment_subset
                (by simpa [add_sub_cancel_right] using (hseg_phi (2 * k + 1) (sepExit w r x)
                  (by simpa using Ioo_subset_Icc_self (hab_sub ⟨hab_lt.le, le_rfl⟩))))
                (right_mem_segment _ _ _)
            · simp only [orig, show ¬ l ≤ 2 * k by omega, show ¬ l ≤ 2 * k + 5 by omega,
                ↓reduceIte, show l - 4 - 1 = l - 5 by omega]; exact ((hout l).2 h).subset
          have horig_le : ∀ l ≤ 2 * k, orig l = l := fun l hl ↦ ite_eq_left hl
          have horig_2k1 : orig (2 * k + 1) = 2 * k + 1 := by
            dsimp [orig]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
          have horig_2k5 : orig (2 * k + 5) = 2 * k + 1 := by
            dsimp [orig]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
          have horig_ge : ∀ l : ℤ, 2 * k + 6 ≤ l → orig l = l - 4 := fun l hl ↦ by
            dsimp [orig]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          have horig2_sub : 2 ≤ orig m - orig j := by
            simp only [not_and, not_or] at hy_pair hx_pair
            have h1 : j ≤ 2 * k ∨ j = 2 * k + 1 ∨ j = 2 * k + 5 ∨ 2 * k + 6 ≤ j := by omega
            have h2 : m ≤ 2 * k ∨ m = 2 * k + 1 ∨ m = 2 * k + 5 ∨ 2 * k + 6 ≤ m := by omega
            rcases h1 with hj | rfl | rfl | hj <;> rcases h2 with hm | hme | hme | hm
            · rw [horig_le j hj, horig_le m hm]; omega
            · rw [horig_le j hj, hme, horig_2k1]; omega
            · have hne : j ≠ 2 * k := fun h ↦ hy_pair (Or.inl h) |>.2.1 hme
              rw [horig_le j hj, hme, horig_2k5]; omega
            · have hne : j = 2 * k → m ≠ 2 * k + 6 := fun h ↦ hy_pair (Or.inl h) |>.2.2
              rw [horig_le j hj, horig_ge m hm]; omega
            · omega
            · omega
            · exfalso; exact hy_pair (Or.inr (Or.inl rfl)) |>.2.1 hme
            · have hne : m ≠ 2 * k + 6 := hy_pair (Or.inr (Or.inl rfl)) |>.2.2
              rw [horig_2k1, horig_ge m hm]; omega
            · omega
            · omega
            · omega
            · rw [horig_2k5, horig_ge m hm]; omega
            · omega
            · omega
            · omega
            · rw [horig_ge j hj, horig_ge m hm]; omega
          have horig2 : 2 ≤ |orig j - orig m| := by
            rw [abs_sub_comm]; exact horig2_sub.trans (le_abs_self _)
          exact (by linarith : r ≤ 8 * r).trans
            (sepPhi_buffer hr hrw horig2 (hseg_o j hj_mid hp) (hseg_o m hm_mid hq))

private lemma detour_heq_out {s w : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hw : 1 ≤ w)
    (Y : Set (EuclideanSpace ℝ (Fin 2))) {x : EuclideanSpace ℝ (Fin 2)}
    (hx_strip : s ≤ x 1 ∧ x 1 ≤ w - s)
    (hcov' : ∀ t : ℝ, ∃ m : ℤ,
      t ∈ Icc (detourP w (s / 100) Y x (m - 1)) (detourP w (s / 100) Y x m)) :
    ∀ t : ℝ, t ∉ Ioo (sepEntry w (s / 100) x) (sepExit w (s / 100) x) →
      sepPhiDetour w (s / 100) Y x t = sepPhi w (s / 100) t := by
  let r := s / 100; have hr : 0 < r := by positivity
  have hw0 : 0 < w := by positivity
  obtain ⟨hab_lt, -, -, hab_sub, -, -, ha_val, hb_val, -, hq0_hi, -⟩ :=
    sepPhi_entry_exit_spec hs0 hs1 hw hx_strip
  change |(sepAnchor r x).ofLp 0 - _ * r| ≤ 3 * r at hq0_hi
  obtain ⟨-, -, hp_lt, -⟩ := sepNode_step hw0 hr
  obtain ⟨hnode_phi, haff_phi, -⟩ := sepPhi_pwAffine_spec hw0 hr
  set k := (⌊sepAnchor r x 0 / r⌋ + 3) / 8; set a := sepEntry w r x; set b := sepExit w r x
  set x_side := sepAnchor r x 0 + sepDetourDir r Y x * (4 * r)
  set L_h := |x_side - 8 * (k : ℝ) * r|; set L_tot := 2 * L_h + 8 * r
  have hLh_pos : 0 < L_h := by
    have hd := abs_le.mp hq0_hi
    rcases sepDetourDir_cases r Y x with hσ | hσ <;>
      simp only [x_side, L_h, hσ, one_mul, neg_one_mul]
    · rw [abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonpos (by linarith)]; linarith
  have hLtot_pos : 0 < L_tot := by positivity
  have hab_pos : 0 < b - a := sub_pos.mpr hab_lt
  set c := a + (L_h / L_tot) * (b - a); set d := b - (L_h / L_tot) * (b - a)
  have hac_lt : a < c := lt_add_of_pos_right a (mul_pos (div_pos hLh_pos hLtot_pos) hab_pos)
  have hcd_lt : c < d := by
    have hdiff : d - c = (8 * r / L_tot) * (b - a) := by
      simp only [c, d, L_tot]; field_simp [hLtot_pos.ne']; ring
    exact sub_pos.mp (hdiff ▸ mul_pos (div_pos (by positivity) hLtot_pos) hab_pos)
  have hdb_lt : d < b := sub_lt_self b (mul_pos (div_pos hLh_pos hLtot_pos) hab_pos)
  have hp2k_a : sepNode w r (2 * k) < a := (hab_sub ⟨le_rfl, hab_lt.le⟩).1
  have hb_p2k1 : b < sepNode w r (2 * k + 1) := (hab_sub ⟨hab_lt.le, le_rfl⟩).2
  have haff_2k : ∀ t ∈ Icc (sepNode w r (2 * k)) (sepNode w r (2 * k + 1)),
      sepPhi w r t = ((sepNode w r (2 * k + 1) - t) /
          (sepNode w r (2 * k + 1) - sepNode w r (2 * k))) • sepPhi w r (sepNode w r (2 * k)) +
        ((t - sepNode w r (2 * k)) / (sepNode w r (2 * k + 1) - sepNode w r (2 * k))) •
          sepPhi w r (sepNode w r (2 * k + 1)) := fun t ht ↦ by
    have h := haff_phi (2 * k + 1) t (by simpa using ht)
    simp only [add_sub_cancel_right] at h; exact h
  have hsub_left := affine_subinterval (by simpa using hp_lt (2 * k + 1)) hp2k_a
    (fun t ht ↦ ⟨ht.1, (ht.2.trans hab_lt.le).trans hb_p2k1.le⟩) haff_2k
  have hsub_right := affine_subinterval (by simpa using hp_lt (2 * k + 1)) hb_p2k1
    (fun t ht ↦ ⟨(hp2k_a.le.trans hab_lt.le).trans ht.1, ht.2⟩) haff_2k
  obtain ⟨hp_le, hp1, hp2, hp3, hp4, hp_ge⟩ := detourP_spec w r Y x
  obtain ⟨hv_le, hv1, hv2, hv3, hv4, hv_ge⟩ := detourV_spec w r Y x
  obtain ⟨hnode', haff', -⟩ := sepPwAffine_spec (v := detourV w r Y x)
    (detour_P_lt hs0 hs1 hw Y hx_strip)
  intro t ht_out; obtain ⟨m, hm⟩ := hcov' t
  rcases (by omega : m ≤ 2 * k ∨ m = 2 * k + 1 ∨ m = 2 * k + 2 ∨ m = 2 * k + 3 ∨
      m = 2 * k + 4 ∨ m = 2 * k + 5 ∨ 2 * k + 6 ≤ m) with
    hle | rfl | rfl | rfl | rfl | rfl | hge
  · rw [sepPhiDetour_eq_pwAffine, haff' m t hm, hnode', hnode',
      hp_le m hle, hp_le (m - 1) (by omega), hv_le m hle, hv_le (m - 1) (by omega),
      haff_phi m t (by rwa [hp_le m hle, hp_le (m - 1) (by omega)] at hm), hnode_phi, hnode_phi]
  · have hm' : t ∈ Icc (sepNode w r (2 * k)) a := by
      rwa [show 2 * k + 1 - 1 = 2 * k by omega, hp_le _ le_rfl, hp1] at hm
    rw [sepPhiDetour_eq_pwAffine, haff' (2 * k + 1) t hm, hnode', hnode',
      show 2 * k + 1 - 1 = 2 * k by omega, hp_le _ le_rfl, hp1, hv_le _ le_rfl, hv1,
      ← ha_val, ← hnode_phi (2 * k)]
    exact hsub_left.2 t hm'
  · rw [show 2 * k + 2 - 1 = 2 * k + 1 by omega, hp1, hp2] at hm
    have hta : t = a := le_antisymm
      (by by_contra hgt; exact ht_out ⟨lt_of_not_ge hgt, hm.2.trans_lt (hcd_lt.trans hdb_lt)⟩)
      hm.1
    rw [hta]; have ha_eq : a = detourP w r Y x (2 * k + 1) := hp1.symm
    rw [ha_eq, sepPhiDetour_eq_pwAffine, hnode', hv1, ← ha_eq]
    exact ha_val.symm
  · rw [show 2 * k + 3 - 1 = 2 * k + 2 by omega, hp2, hp3] at hm
    exact (ht_out ⟨hac_lt.trans_le hm.1, hm.2.trans_lt hdb_lt⟩).elim
  · rw [show 2 * k + 4 - 1 = 2 * k + 3 by omega, hp3, hp4] at hm
    have htb : t = b := le_antisymm hm.2
      (by by_contra hlt; exact ht_out ⟨(hac_lt.trans hcd_lt).trans_le hm.1, lt_of_not_ge hlt⟩)
    rw [htb]; have hb_eq : b = detourP w r Y x (2 * k + 4) := hp4.symm
    rw [hb_eq, sepPhiDetour_eq_pwAffine, hnode', hv4, ← hb_eq]
    exact hb_val.symm
  · have hm' : t ∈ Icc b (sepNode w r (2 * k + 1)) := by
      rwa [show 2 * k + 5 - 1 = 2 * k + 4 by omega, hp4, hp_ge _ le_rfl,
        show 2 * k + 5 - 4 = 2 * k + 1 by omega] at hm
    rw [sepPhiDetour_eq_pwAffine, haff' (2 * k + 5) t hm, hnode', hnode',
      show 2 * k + 5 - 1 = 2 * k + 4 by omega, hp4, hp_ge _ le_rfl, hv4, hv_ge _ le_rfl,
      show 2 * k + 5 - 4 = 2 * k + 1 by omega, ← hb_val, ← hnode_phi (2 * k + 1)]
    exact hsub_right.2 t hm'
  · have hm4 : t ∈ Icc (sepNode w r (m - 4 - 1)) (sepNode w r (m - 4)) := by
      rwa [hp_ge (m - 1) (by omega), hp_ge m (by omega), show m - 1 - 4 = m - 4 - 1 by omega] at hm
    rw [sepPhiDetour_eq_pwAffine, haff' m t hm, hnode', hnode', hp_ge m (by omega),
      hp_ge (m - 1) (by omega), hv_ge m (by omega), hv_ge (m - 1) (by omega),
      show m - 1 - 4 = m - 4 - 1 by omega, haff_phi (m - 4) t hm4, hnode_phi, hnode_phi]

/-- Structural and metric properties of `sepPhiDetour w (s / 100) Y x` for `0 < s < 1 ≤ w` and
`s ≤ x 1 ≤ w - s`: agreement with `sepPhi` outside `(a_x, b_x)`, frontier and horizontal-side
bounds on `[a_x, b_x]`, uniform `16 * r` proximity to `sepPhi`, global `3 * (w / r)`-Lipschitz
continuity, and global symmetric `(12 * (w / r))`-bi-Lipschitz continuity. -/
theorem sepPhiDetour_props {s w : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hw : 1 ≤ w)
    (Y : Set (EuclideanSpace ℝ (Fin 2))) {x : EuclideanSpace ℝ (Fin 2)}
    (hx_strip : s ≤ x 1 ∧ x 1 ≤ w - s) :
    let r := s / 100; let k := (⌊sepAnchor r x 0 / r⌋ + 3) / 8
    let a := sepEntry w r x; let b := sepExit w r x
    (∀ t, t ∉ Ioo a b → sepPhiDetour w r Y x t = sepPhi w r t) ∧
    (∀ t ∈ Icc a b, sepPhiDetour w r Y x t ∈ frontier (sepSquare r x) ∧
      0 ≤ sepDetourDir r Y x * (sepPhiDetour w r Y x t 0 - 8 * (k : ℝ) * r)) ∧
    (∀ t, ‖sepPhiDetour w r Y x t - sepPhi w r t‖ ≤ 16 * r) ∧
    (∀ s₁ s₂,
      ‖sepPhiDetour w r Y x s₂ - sepPhiDetour w r Y x s₁‖ ≤ 3 * (w / r) * |s₂ - s₁|) ∧
    Metric.SymmBiLipschitzWith (12 * (w / r)) (sepPhiDetour w r Y x) := by
  dsimp only
  let r := s / 100; have hr : 0 < r := by positivity
  have hw0 : 0 < w := by positivity
  obtain ⟨hab_lt, -, hpre, -, -, -, -, -, -, hq0_hi, -⟩ :=
    sepPhi_entry_exit_spec hs0 hs1 hw hx_strip
  change |(sepAnchor r x).ofLp 0 - _ * r| ≤ 3 * r at hq0_hi
  set k := (⌊sepAnchor r x 0 / r⌋ + 3) / 8; set a := sepEntry w r x; set b := sepExit w r x
  set σ := sepDetourDir r Y x
  set x_side := sepAnchor r x 0 + σ * (4 * r)
  set L_h := |x_side - 8 * (k : ℝ) * r|; set L_tot := 2 * L_h + 8 * r
  have hLh_pos : 0 < L_h := by
    have hd := abs_le.mp hq0_hi
    rcases sepDetourDir_cases r Y x with hσ | hσ <;>
      simp only [x_side, L_h, σ, hσ, one_mul, neg_one_mul]
    · rw [abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonpos (by linarith)]; linarith
  have hLtot_pos : 0 < L_tot := by positivity
  have hab_pos : 0 < b - a := sub_pos.mpr hab_lt
  set c := a + (L_h / L_tot) * (b - a); set d := b - (L_h / L_tot) * (b - a)
  set C₁ := 3 * (w / r); have hC₁ : 0 < C₁ := by positivity
  have hp'_lt := detour_P_lt hs0 hs1 hw Y hx_strip
  obtain ⟨hnode', haff', hseg'⟩ := sepPwAffine_spec (v := detourV w r Y x) hp'_lt
  have hspeed' := detour_speed hs0 hs1 hw Y hx_strip
  have hv'_ortho := detour_V_ortho w r Y x
  have hangle' : ∀ m : ℤ,
      ⟪sepPhiDetour w r Y x (detourP w r Y x (m - 1)) -
          sepPhiDetour w r Y x (detourP w r Y x m),
        sepPhiDetour w r Y x (detourP w r Y x (m + 1)) -
          sepPhiDetour w r Y x (detourP w r Y x m)⟫ ≤
        Real.cos (Real.pi / 2) *
          ‖sepPhiDetour w r Y x (detourP w r Y x (m - 1)) -
            sepPhiDetour w r Y x (detourP w r Y x m)‖ *
          ‖sepPhiDetour w r Y x (detourP w r Y x (m + 1)) -
            sepPhiDetour w r Y x (detourP w r Y x m)‖ := fun m ↦ by
    rw [Real.cos_pi_div_two, zero_mul, zero_mul, inner_eq, sepPhiDetour_eq_pwAffine,
      hnode', hnode', hnode']
    simp only [PiLp.sub_apply]
    rcases Int.even_or_odd' m with ⟨q, rfl | rfl⟩
    · rw [(hv'_ortho (2 * q)).2 (by omega), sub_self, zero_mul, add_zero,
        (hv'_ortho (2 * q + 1)).1 (by omega), add_sub_cancel_right, sub_self, mul_zero]
    · rw [(hv'_ortho (2 * q + 1)).1 (by omega), sub_self, zero_mul, zero_add,
        (hv'_ortho (2 * q + 1 + 1)).2 (by omega), show 2 * q + 1 + 1 - 1 = 2 * q + 1 by omega,
        sub_self, mul_zero]
  have hsep' : ∀ j m : ℤ, 2 ≤ |j - m| →
      ∀ p ∈ segment ℝ (sepPhiDetour w r Y x (detourP w r Y x (j - 1)))
          (sepPhiDetour w r Y x (detourP w r Y x j)),
      ∀ q ∈ segment ℝ (sepPhiDetour w r Y x (detourP w r Y x (m - 1)))
          (sepPhiDetour w r Y x (detourP w r Y x m)),
      r ≤ ‖p - q‖ := by
    intro j m hjm p hp q hq
    rw [sepPhiDetour_eq_pwAffine, hnode', hnode'] at hp hq
    rcases lt_trichotomy j m with hlt | rfl | hgt
    · exact detour_sep_lt hs0 hs1 hw Y hx_strip hlt hjm p hp q hq
    · simp at hjm
    · rw [norm_sub_rev]
      exact detour_sep_lt hs0 hs1 hw Y hx_strip hgt (by rwa [abs_sub_comm]) q hq p hp
  have hcov' : ∀ t : ℝ, ∃ m : ℤ,
      t ∈ Icc (detourP w r Y x (m - 1)) (detourP w r Y x m) := fun t ↦
    mem_iUnion.mp ((Metric.iUnion_Icc_eq_univ_of_sub_ge (div_pos hr hC₁) hp'_lt
      (Metric.div_le_sub_of_piecewiseAffine_sep hp'_lt hC₁ hspeed' hsep')) ▸ mem_univ t)
  have heq_out := detour_heq_out hs0 hs1 hw Y hx_strip hcov'
  have hmid_fr := detour_mid_frontier hs0 hs1 hw Y hx_strip
  obtain ⟨-, hp1, hp2, hp3, hp4, -⟩ := detourP_spec w r Y x
  have hin_ab : ∀ t ∈ Icc a b, sepPhiDetour w r Y x t ∈ frontier (sepSquare r x) ∧
      0 ≤ σ * (sepPhiDetour w r Y x t 0 - 8 * (k : ℝ) * r) := fun t ht ↦ by
    rw [sepPhiDetour_eq_pwAffine]
    by_cases htc : t ≤ c
    · exact hmid_fr (2 * k + 2) (Or.inl rfl) _
        (hseg' (2 * k + 2) t (by
          rw [show 2 * k + 2 - 1 = 2 * k + 1 by omega, hp1, hp2]; exact ⟨ht.1, htc⟩))
    · by_cases htd : t ≤ d
      · exact hmid_fr (2 * k + 3) (Or.inr (Or.inl rfl)) _
          (hseg' (2 * k + 3) t (by
            rw [show 2 * k + 3 - 1 = 2 * k + 2 by omega, hp2, hp3]; exact ⟨le_of_not_ge htc, htd⟩))
      · exact hmid_fr (2 * k + 4) (Or.inr (Or.inr rfl)) _
          (hseg' (2 * k + 4) t (by
            rw [show 2 * k + 4 - 1 = 2 * k + 3 by omega, hp3, hp4]; exact ⟨le_of_not_ge htd, ht.2⟩))
  have hdisp : ∀ t : ℝ, ‖sepPhiDetour w r Y x t - sepPhi w r t‖ ≤ 16 * r := fun t ↦ by
    by_cases ht : t ∈ Ioo a b
    · have h1 := frontier_subset_iff_isClosed.mpr (sepSquare_topology hr x).1
        (hin_ab t (Ioo_subset_Icc_self ht)).1
      have h2 : sepPhi w r t ∈ sepSquare r x :=
        mem_preimage.mp (by rw [hpre]; exact Ioo_subset_Icc_self ht)
      rw [mem_sepSquare_iff] at h1 h2
      have hsup : supNorm (sepPhiDetour w r Y x t - sepPhi w r t) ≤ 8 * r := by
        rw [show sepPhiDetour w r Y x t - sepPhi w r t =
          (sepPhiDetour w r Y x t - sepAnchor r x) + (sepAnchor r x - sepPhi w r t) by abel]
        exact (supNorm_add_le _ _).trans
          (by rw [supNorm_sub_comm (sepAnchor r x)]; linarith [h1, h2])
      have hsq2 : Real.sqrt 2 ≤ 2 :=
        le_of_sq_le_sq (by rw [Real.sq_sqrt zero_le_two]; norm_num) two_pos.le
      exact (norm_le_sqrt_two_mul_supNorm _).trans
        ((mul_le_mul hsq2 hsup (supNorm_nonneg _) zero_le_two).trans_eq (by ring))
    · rw [heq_out t ht, sub_self, norm_zero]; positivity
  have hfar' : ∀ s₁ s₂ : ℝ, 96 * r ≤ |s₂ - s₁| →
      (2 : ℝ)⁻¹ * |s₂ - s₁| ≤ ‖sepPhiDetour w r Y x s₂ - sepPhiDetour w r Y x s₁‖ := by
    intro s₁ s₂ hge
    have h1 := norm_sub_le_norm_sub_add_norm_sub
      (sepPhi w r s₂) (sepPhiDetour w r Y x s₂) (sepPhi w r s₁)
    have h2 := norm_sub_le_norm_sub_add_norm_sub
      (sepPhiDetour w r Y x s₂) (sepPhiDetour w r Y x s₁) (sepPhi w r s₁)
    have hphi_far := sepPhi_far_lb hw0 hr s₁ s₂
    have hd1 := hdisp s₁
    have hd2 := hdisp s₂
    rw [norm_sub_rev (sepPhiDetour w r Y x s₂)] at hd2
    have h3 : |s₂ - s₁| - 16 * r - 32 * r ≤
        ‖sepPhiDetour w r Y x s₂ - sepPhiDetour w r Y x s₁‖ := by
      linarith
    have h4 : (2 : ℝ)⁻¹ * |s₂ - s₁| ≤ |s₂ - s₁| - 16 * r - 32 * r := by linarith
    exact h4.trans h3
  have haff_det : ∀ m : ℤ, ∀ t ∈ Icc (detourP w r Y x (m - 1)) (detourP w r Y x m),
      sepPhiDetour w r Y x t =
        ((detourP w r Y x m - t) / (detourP w r Y x m - detourP w r Y x (m - 1))) •
            sepPhiDetour w r Y x (detourP w r Y x (m - 1)) +
          ((t - detourP w r Y x (m - 1)) / (detourP w r Y x m - detourP w r Y x (m - 1))) •
            sepPhiDetour w r Y x (detourP w r Y x m) := haff'
  have hpw' := Metric.symmBiLipschitzWith_piecewiseAffine_of_far hp'_lt haff_det hC₁ hr
    (by positivity : 0 < 96 * r) ⟨by positivity, by linarith [Real.pi_pos]⟩ hspeed' hangle' hsep'
    two_pos hfar'
  rw [show max (4 * C₁ / Real.sqrt (1 - Real.cos (Real.pi / 2))) (max 2 (96 * r / r)) =
      12 * (w / r) by
    rw [Real.cos_pi_div_two, sub_zero, Real.sqrt_one, div_one,
      show 4 * C₁ = 12 * (w / r) by simp [C₁]; ring, show 96 * r / r = 96 by field_simp [hr.ne'],
      max_eq_right (by norm_num : (2 : ℝ) ≤ 96), max_eq_left]
    have h100 : (100 : ℝ) ≤ w / r := by rw [le_div_iff₀ hr]; simp only [r]; linarith
    linarith] at hpw'
  exact ⟨heq_out, hin_ab, hdisp,
    Metric.norm_sub_le_of_piecewiseAffine hp'_lt haff_det hC₁ hr hspeed' hsep', hpw'⟩

/-- For `0 < s < 1 ≤ w` and `x` in the interior strip `s ≤ x 1 ≤ w - s`, the single-square detour
curve `sepPhiDetour w (s / 100) Y x` is globally symmetrically
`(12 * (w / (s / 100)))`-bi-Lipschitz. -/
theorem symmBiLipschitzWith_sepPhiDetour {s w : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hw : 1 ≤ w)
    (Y : Set (EuclideanSpace ℝ (Fin 2))) {x : EuclideanSpace ℝ (Fin 2)}
    (hx_strip : s ≤ x 1 ∧ x 1 ≤ w - s) :
    Metric.SymmBiLipschitzWith (12 * (w / (s / 100))) (sepPhiDetour w (s / 100) Y x) :=
  (sepPhiDetour_props hs0 hs1 hw Y hx_strip).2.2.2.2

/-! ### Combined Separating Curve `γ` -/

/-- Combined separating curve `γ : ℝ → ℝ²` gluing `sepPhiDetour w r Y x` on
`[sepEntry w r x, sepExit w r x]` for each `x ∈ X` with `sepPhi w r` outside those intervals. -/
noncomputable def sepGamma (w r : ℝ) (X Y : Set (EuclideanSpace ℝ (Fin 2))) :
    ℝ → EuclideanSpace ℝ (Fin 2) :=
  Set.glueFamily (fun x : X ↦ Icc (sepEntry w r x) (sepExit w r x))
    (fun x ↦ sepPhiDetour w r Y x) (sepPhi w r)

/-- Pairwise interval disjointness and piecewise evaluation rules for `sepGamma w (s / 100) X Y`
when `X ⊆ ℝ × [s, w - s]` is `s`-separated. -/
theorem sepGamma_eq_spec {s w : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hw : 1 ≤ w)
    {X Y : Set (EuclideanSpace ℝ (Fin 2))}
    (hX_strip : X ⊆ {z : EuclideanSpace ℝ (Fin 2) | s ≤ z 1 ∧ z 1 ≤ w - s})
    (hX_sep : Metric.IsSeparatedBy s X) :
    let r := s / 100
    (∀ x ∈ X, ∀ y ∈ X, x ≠ y →
      Disjoint (Icc (sepEntry w r x) (sepExit w r x)) (Icc (sepEntry w r y) (sepExit w r y))) ∧
    (∀ x ∈ X, ∀ t ∈ Icc (sepEntry w r x) (sepExit w r x),
      sepGamma w r X Y t = sepPhiDetour w r Y x t) ∧
    (∀ t, (∀ x ∈ X, t ∉ Ioo (sepEntry w r x) (sepExit w r x)) →
      sepGamma w r X Y t = sepPhi w r t) ∧
    (∀ x ∈ X, ∀ t, (∀ z ∈ X, z ≠ x → t ∉ Ioo (sepEntry w r z) (sepExit w r z)) →
      sepGamma w r X Y t = sepPhiDetour w r Y x t) := by
  dsimp only; set r := s / 100
  have hdisj : ∀ x ∈ X, ∀ y ∈ X, x ≠ y →
      Disjoint (Icc (sepEntry w r x) (sepExit w r x)) (Icc (sepEntry w r y) (sepExit w r y)) := by
    intro x hx y hy hne; rw [Set.disjoint_left]; intro t htx hty
    have hprex : sepPhi w r ⁻¹' sepSquare r x = Icc (sepEntry w r x) (sepExit w r x) :=
      (sepPhi_entry_exit_spec hs0 hs1 hw (hX_strip hx)).2.2.1
    have hprey : sepPhi w r ⁻¹' sepSquare r y = Icc (sepEntry w r y) (sepExit w r y) :=
      (sepPhi_entry_exit_spec hs0 hs1 hw (hX_strip hy)).2.2.1
    have hpx : sepPhi w r t ∈ sepSquare r x := mem_preimage.mp (hprex.symm ▸ htx)
    have hpy : sepPhi w r t ∈ sepSquare r y := mem_preimage.mp (hprey.symm ▸ hty)
    have hd := dist_sepSquare_gt_eighty_mul hs0 hX_sep hx hy hne hpx hpy
    simp only [dist_self] at hd; linarith
  have hcompat : PairwiseEqOn (fun x : X ↦ Icc (sepEntry w r x) (sepExit w r x))
      (fun x ↦ sepPhiDetour w r Y x) := fun x y t ⟨htx, hty⟩ ↦ by
    by_cases hxy : (x : EuclideanSpace ℝ (Fin 2)) = y
    · cases Subtype.ext hxy; rfl
    · exact (Set.disjoint_left.mp (hdisj x x.2 y y.2 hxy) htx hty).elim
  have hmem : ∀ x ∈ X, ∀ t ∈ Icc (sepEntry w r x) (sepExit w r x),
      sepGamma w r X Y t = sepPhiDetour w r Y x t :=
    fun x hx t ht ↦ glueFamily_of_mem hcompat (i := ⟨x, hx⟩) ht
  have hout : ∀ t, (∀ x ∈ X, t ∉ Ioo (sepEntry w r x) (sepExit w r x)) →
      sepGamma w r X Y t = sepPhi w r t := fun t ht ↦ by
    by_cases hmem_u : t ∈ ⋃ x : X, Icc (sepEntry w r x) (sepExit w r x)
    · obtain ⟨⟨x, hx⟩, htx⟩ := mem_iUnion.mp hmem_u
      have hdet_out : sepPhiDetour w r Y x t = sepPhi w r t :=
        (sepPhiDetour_props hs0 hs1 hw Y (hX_strip hx)).1 t (ht x hx)
      rw [hmem x hx t htx, hdet_out]
    · exact glueFamily_of_notMem hmem_u
  refine ⟨hdisj, hmem, hout, fun x hx t ht ↦ ?_⟩
  by_cases htx : t ∈ Icc (sepEntry w r x) (sepExit w r x)
  · exact hmem x hx t htx
  · have hdet_out : sepPhiDetour w r Y x t = sepPhi w r t :=
      (sepPhiDetour_props hs0 hs1 hw Y (hX_strip hx)).1 t (fun h ↦ htx (Ioo_subset_Icc_self h))
    rw [hout t (fun z hz ↦ if hzx : z = x then fun h ↦ htx (hzx ▸ Ioo_subset_Icc_self h)
      else ht z hz hzx), hdet_out]

/-- For `0 < s < 1 ≤ w` and any `s`-separated subset `X ⊆ ℝ × [s, w - s]`, the combined curve
`sepGamma w (s / 100) X Y` is globally symmetrically `(12 * (w / (s / 100)))`-bi-Lipschitz. -/
theorem symmBiLipschitzWith_sepGamma {s w : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hw : 1 ≤ w)
    {X Y : Set (EuclideanSpace ℝ (Fin 2))}
    (hX_strip : X ⊆ {z : EuclideanSpace ℝ (Fin 2) | s ≤ z 1 ∧ z 1 ≤ w - s})
    (hX_sep : Metric.IsSeparatedBy s X) :
    Metric.SymmBiLipschitzWith (12 * (w / (s / 100))) (sepGamma w (s / 100) X Y) := by
  classical
  set r := s / 100; set K := w / r; set γ := sepGamma w r X Y
  have hr : 0 < r := by positivity
  have hK : 0 < K := by positivity
  have hphi : Metric.SymmBiLipschitzWith K (sepPhi w r) := symmBiLipschitzWith_sepPhi hs0 hs1 hw
  have hγ_spec :
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y →
        Disjoint (Icc (sepEntry w r x) (sepExit w r x)) (Icc (sepEntry w r y) (sepExit w r y))) ∧
      (∀ x ∈ X, ∀ t ∈ Icc (sepEntry w r x) (sepExit w r x),
        γ t = sepPhiDetour w r Y x t) ∧
      (∀ t, (∀ x ∈ X, t ∉ Ioo (sepEntry w r x) (sepExit w r x)) → γ t = sepPhi w r t) ∧
      (∀ x ∈ X, ∀ t, (∀ z ∈ X, z ≠ x → t ∉ Ioo (sepEntry w r z) (sepExit w r z)) →
        γ t = sepPhiDetour w r Y x t) :=
    sepGamma_eq_spec (Y := Y) hs0 hs1 hw hX_strip hX_sep
  obtain ⟨hdisj, hmem, hout, hsingle⟩ := hγ_spec
  have hdet_lip : ∀ {x : EuclideanSpace ℝ (Fin 2)}, x ∈ X → ∀ s₁ s₂ : ℝ,
      ‖sepPhiDetour w r Y x s₂ - sepPhiDetour w r Y x s₁‖ ≤ 3 * K * |s₂ - s₁| :=
    fun hx ↦ (sepPhiDetour_props hs0 hs1 hw Y (hX_strip hx)).2.2.2.1
  have hab_lt_of : ∀ {x : EuclideanSpace ℝ (Fin 2)}, x ∈ X → sepEntry w r x < sepExit w r x :=
    fun hx ↦ (sepPhi_entry_exit_spec hs0 hs1 hw (hX_strip hx)).1
  have hlip : ∀ t₁ t₂ : ℝ, ‖γ t₂ - γ t₁‖ ≤ 3 * K * |t₂ - t₁| := by
    intro t₁ t₂
    wlog hle : t₁ ≤ t₂ generalizing t₁ t₂
    · rw [norm_sub_rev, abs_sub_comm]; exact this t₂ t₁ (le_of_not_ge hle)
    by_cases hsame : ∃ x ∈ X, t₁ ∈ Icc (sepEntry w r x) (sepExit w r x) ∧
        t₂ ∈ Icc (sepEntry w r x) (sepExit w r x)
    · obtain ⟨x, hx, h1, h2⟩ := hsame
      rw [hmem x hx t₁ h1, hmem x hx t₂ h2]
      exact hdet_lip hx t₁ t₂
    · let t₁' := if h : ∃ x ∈ X, t₁ ∈ Ioo (sepEntry w r x) (sepExit w r x)
        then sepExit w r h.choose else t₁
      let t₂' := if h : ∃ y ∈ X, t₂ ∈ Ioo (sepEntry w r y) (sepExit w r y)
        then sepEntry w r h.choose else t₂
      have ht1 : t₁ ≤ t₁' ∧ ‖γ t₁' - γ t₁‖ ≤ 3 * K * (t₁' - t₁) ∧
          ∀ z ∈ X, t₁' ∉ Ioo (sepEntry w r z) (sepExit w r z) := by
        dsimp only [t₁']; split_ifs with h
        · obtain ⟨hx, h1⟩ := h.choose_spec
          have h1' : t₁ ≤ sepExit w r h.choose := h1.2.le
          refine ⟨h1', ?_, fun z hz htz ↦ ?_⟩
          · rw [hmem _ hx _ ⟨(hab_lt_of hx).le, le_rfl⟩, hmem _ hx t₁ (Ioo_subset_Icc_self h1)]
            have hl := hdet_lip hx t₁ (sepExit w r h.choose)
            rwa [abs_of_nonneg (sub_nonneg.mpr h1')] at hl
          · by_cases hze : z = h.choose
            · exact (hze ▸ htz).2.ne rfl
            · exact Set.disjoint_left.mp (hdisj _ hx z hz (Ne.symm hze))
                ⟨(hab_lt_of hx).le, le_rfl⟩ (Ioo_subset_Icc_self htz)
        · push Not at h; exact ⟨le_rfl, by simp, h⟩
      have ht2 : t₂' ≤ t₂ ∧ ‖γ t₂ - γ t₂'‖ ≤ 3 * K * (t₂ - t₂') ∧
          ∀ z ∈ X, t₂' ∉ Ioo (sepEntry w r z) (sepExit w r z) := by
        dsimp only [t₂']; split_ifs with h
        · obtain ⟨hy, h2⟩ := h.choose_spec
          have h2' : sepEntry w r h.choose ≤ t₂ := h2.1.le
          refine ⟨h2', ?_, fun z hz htz ↦ ?_⟩
          · rw [hmem _ hy t₂ (Ioo_subset_Icc_self h2), hmem _ hy _ ⟨le_rfl, (hab_lt_of hy).le⟩]
            have hl := hdet_lip hy (sepEntry w r h.choose) t₂
            rwa [abs_of_nonneg (sub_nonneg.mpr h2')] at hl
          · by_cases hze : z = h.choose
            · exact (hze ▸ htz).1.ne rfl
            · exact Set.disjoint_left.mp (hdisj _ hy z hz (Ne.symm hze))
                ⟨le_rfl, (hab_lt_of hy).le⟩ (Ioo_subset_Icc_self htz)
        · push Not at h; exact ⟨le_rfl, by simp, h⟩
      have ht12 : t₁' ≤ t₂' := by
        by_contra hgt; push Not at hgt
        by_cases h1 : ∃ x ∈ X, t₁ ∈ Ioo (sepEntry w r x) (sepExit w r x) <;>
          by_cases h2 : ∃ y ∈ X, t₂ ∈ Ioo (sepEntry w r y) (sepExit w r y) <;>
          simp only [t₁', t₂', h1, h2, ↓reduceDIte] at hgt
        · obtain ⟨hx, h1x⟩ := h1.choose_spec; obtain ⟨hy, h2y⟩ := h2.choose_spec
          by_cases hxy : h1.choose = h2.choose
          · exact hsame ⟨h1.choose, hx, Ioo_subset_Icc_self h1x, hxy ▸ Ioo_subset_Icc_self h2y⟩
          · have hm1 : min (sepExit w r h1.choose) t₂ ∈
                Icc (sepEntry w r h1.choose) (sepExit w r h1.choose) :=
              ⟨le_min (h1x.1.le.trans h1x.2.le) (h1x.1.le.trans hle), min_le_left _ _⟩
            exact Set.disjoint_left.mp (hdisj _ hx _ hy hxy) hm1
              ⟨le_min hgt.le h2y.1.le, (min_le_right _ _).trans h2y.2.le⟩
        · obtain ⟨hx, h1x⟩ := h1.choose_spec
          exact hsame ⟨h1.choose, hx, Ioo_subset_Icc_self h1x, ⟨h1x.1.le.trans hle, hgt.le⟩⟩
        · obtain ⟨hy, h2y⟩ := h2.choose_spec
          exact hsame ⟨h2.choose, hy, ⟨hgt.le, hle.trans h2y.2.le⟩, Ioo_subset_Icc_self h2y⟩
        · linarith
      have hmid : ‖γ t₂' - γ t₁'‖ ≤ K * (t₂' - t₁') := by
        rw [hout t₁' ht1.2.2, hout t₂' ht2.2.2]
        have h := (Metric.symmBiLipschitzWith_iff_norm.mp hphi).2 t₂' t₁'
        simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht12)] using h.2
      have htri : ‖γ t₂ - γ t₁‖ ≤ ‖γ t₂ - γ t₂'‖ + ‖γ t₂' - γ t₁'‖ + ‖γ t₁' - γ t₁‖ :=
        (norm_sub_le_norm_sub_add_norm_sub (γ t₂) (γ t₂') (γ t₁)).trans
          (by linarith [norm_sub_le_norm_sub_add_norm_sub (γ t₂') (γ t₁') (γ t₁)])
      rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      nlinarith [ht1.2.1, ht2.2.1]
  refine Metric.symmBiLipschitzWith_iff_norm.mpr ⟨by positivity, fun t₁ t₂ ↦ ⟨?_, ?_⟩⟩
  · by_cases htwo : ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧
        t₁ ∈ Icc (sepEntry w r x) (sepExit w r x) ∧ t₂ ∈ Icc (sepEntry w r y) (sepExit w r y)
    · obtain ⟨x, hx, y, hy, hxy, h1, h2⟩ := htwo
      rw [Real.norm_eq_abs]
      have hpx_fr : sepPhiDetour w r Y x t₁ ∈ frontier (sepSquare r x) :=
        ((sepPhiDetour_props hs0 hs1 hw Y (hX_strip hx)).2.1 t₁ h1).1
      have hpy_fr : sepPhiDetour w r Y y t₂ ∈ frontier (sepSquare r y) :=
        ((sepPhiDetour_props hs0 hs1 hw Y (hX_strip hy)).2.1 t₂ h2).1
      have hpx_disp : ‖sepPhiDetour w r Y x t₁ - sepPhi w r t₁‖ ≤ 16 * r :=
        (sepPhiDetour_props hs0 hs1 hw Y (hX_strip hx)).2.2.1 t₁
      have hpy_disp : ‖sepPhiDetour w r Y y t₂ - sepPhi w r t₂‖ ≤ 16 * r :=
        (sepPhiDetour_props hs0 hs1 hw Y (hX_strip hy)).2.2.1 t₂
      by_cases hM : |t₁ - t₂| ≤ 112 * K * r
      · have hsqx := frontier_subset_iff_isClosed.mpr (sepSquare_topology hr x).1 hpx_fr
        have hsqy := frontier_subset_iff_isClosed.mpr (sepSquare_topology hr y).1 hpy_fr
        have hd : 80 * r < ‖γ t₁ - γ t₂‖ := by
          have hd0 := dist_sepSquare_gt_eighty_mul hs0 hX_sep hx hy hxy hsqx hsqy
          rwa [dist_eq_norm, ← hmem x hx t₁ h1, ← hmem y hy t₂ h2] at hd0
        have h12 : (12 * K)⁻¹ * (112 * K * r) ≤ 80 * r := by
          rw [show (12 * K)⁻¹ * (112 * K * r) = (112 / 12) * r by field_simp [hK.ne']]; linarith
        have hle1 : (12 * K)⁻¹ * |t₁ - t₂| ≤ (12 * K)⁻¹ * (112 * K * r) :=
          mul_le_mul_of_nonneg_left hM (by positivity)
        linarith
      · push Not at hM
        have hphi_lb := (Metric.symmBiLipschitzWith_iff_norm.mp hphi).2 t₁ t₂ |>.1
        rw [Real.norm_eq_abs] at hphi_lb
        have hd1 : ‖γ t₁ - sepPhi w r t₁‖ ≤ 16 * r := by rw [hmem x hx t₁ h1]; exact hpx_disp
        have hd2 : ‖γ t₂ - sepPhi w r t₂‖ ≤ 16 * r := by rw [hmem y hy t₂ h2]; exact hpy_disp
        have ht1 := norm_sub_le_norm_sub_add_norm_sub (sepPhi w r t₁) (γ t₁) (sepPhi w r t₂)
        have ht2 := norm_sub_le_norm_sub_add_norm_sub (γ t₁) (γ t₂) (sepPhi w r t₂)
        rw [norm_sub_rev (sepPhi w r t₁) (γ t₁)] at ht1
        have hkr : 32 * r ≤ (32 / 112) * K⁻¹ * |t₁ - t₂| := by
          have h1 : 32 * r * (112 * K) ≤ 32 * |t₁ - t₂| := by nlinarith
          have h2 : 32 * r ≤ 32 * |t₁ - t₂| / (112 * K) := (le_div_iff₀ (by positivity)).mpr h1
          rwa [show 32 * |t₁ - t₂| / (112 * K) = (32 / 112) * K⁻¹ * |t₁ - t₂| by
            field_simp [hK.ne']] at h2
        have hcoef : (12 * K)⁻¹ ≤ K⁻¹ - (32 / 112) * K⁻¹ := by
          rw [show (12 * K)⁻¹ = (1 / 12) * K⁻¹ by field_simp [hK.ne']]; nlinarith [inv_pos.mpr hK]
        have hmul : (12 * K)⁻¹ * |t₁ - t₂| ≤ (K⁻¹ - (32 / 112) * K⁻¹) * |t₁ - t₂| :=
          mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
        linarith
    · by_cases hone : ∃ x ∈ X, t₁ ∈ Icc (sepEntry w r x) (sepExit w r x) ∨
          t₂ ∈ Icc (sepEntry w r x) (sepExit w r x)
      · obtain ⟨x, hx, h12⟩ := hone
        have heq1 : γ t₁ = sepPhiDetour w r Y x t₁ := hsingle x hx t₁ (fun z hz hzx htz ↦ by
          rcases h12 with h1 | h2
          · exact Set.disjoint_left.mp (hdisj x hx z hz (Ne.symm hzx)) h1 (Ioo_subset_Icc_self htz)
          · exact htwo ⟨z, hz, x, hx, hzx, Ioo_subset_Icc_self htz, h2⟩)
        have heq2 : γ t₂ = sepPhiDetour w r Y x t₂ := hsingle x hx t₂ (fun z hz hzx htz ↦ by
          rcases h12 with h1 | h2
          · exact htwo ⟨x, hx, z, hz, Ne.symm hzx, h1, Ioo_subset_Icc_self htz⟩
          · exact Set.disjoint_left.mp (hdisj x hx z hz (Ne.symm hzx)) h2
              (Ioo_subset_Icc_self htz))
        rw [heq1, heq2]
        exact (Metric.symmBiLipschitzWith_iff_norm.mp
          (symmBiLipschitzWith_sepPhiDetour hs0 hs1 hw Y (hX_strip hx))).2 t₁ t₂ |>.1
      · push Not at hone
        rw [hout t₁ (fun z hz h ↦ (hone z hz).1 (Ioo_subset_Icc_self h)),
          hout t₂ (fun z hz h ↦ (hone z hz).2 (Ioo_subset_Icc_self h))]
        exact (Metric.symmBiLipschitzWith_iff_norm.mp
          (hphi.mono (by linarith : K ≤ 12 * K))).2 t₁ t₂ |>.1
  · rw [Real.norm_eq_abs]
    exact (hlip t₂ t₁).trans (by nlinarith [abs_nonneg (t₁ - t₂)])

end Papers.arxiv_2410_22294
