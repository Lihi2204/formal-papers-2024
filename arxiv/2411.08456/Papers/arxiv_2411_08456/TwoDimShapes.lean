module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-François Marckert, Ludovic Morin, "The
   Sylvester question in $\mathbb{R}^d$: convex sets with a flat floor", arXiv:2411.08456 (v2),
   https://arxiv.org/abs/2411.08456, DOI: https://doi.org/10.1214/YY-TN. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Papers.arxiv_2411_08456.TwoDimDecomp
public import Papers.arxiv_2411_08456.TwoDimShapesComb

/-!
# Exact 2D Computations: Triangle, Square, and Parabola (Section 3.2)

This module proves the exact closed-form formulas for `Q^G_n` in dimension 2 from Section 3.2
of Marckert and Morin (`arXiv:2411.08456v2`, `arkiv_version.tex:715-793`), applying the general
2D decomposition formula (`theo_peigne` in `TwoDimDecomp.lean`) together with the Beta-integral,
Vandermonde, and Cycle-Lemma recurrences from `TwoDimShapesComb.lean`:

- **Theorem `theo:tri`** (`theo_tri`): for the bi-pointed triangle `G(x) = 2x`,
  `t_n = 2^n / (n! (n + 1)!)` for all `n ≥ 0`.
- **Proposition `pro:q`** (`pro_q`): for the bi-pointed square `G(x) = 1`,
  `q_n = C(2n, n) / (n! (n + 1)!)` for all `n ≥ 0`.
- **Theorem `theo:para`** (`theo_para`): for the bi-pointed parabola `G(x) = 6x(1 - x)`,
  `p_n = 12^(n + 1) / (6 (2n + 2)!)` for all `n ≥ 0`.
-/

namespace Papers.arxiv_2411_08456

open MeasureTheory Set
open scoped BigOperators

public section

/-! ### Horizontal reflection invariance of `Q2D` -/

/-- Horizontal reflection `(x, y) ↦ (1 - x, y)` as an invertible affine map on `ℝ^2`. -/
private noncomputable def horizReflect2D :
    EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  { toFun := fun p => WithLp.toLp 2 ![1 - p 0, p 1]
    invFun := fun p => WithLp.toLp 2 ![1 - p 0, p 1]
    left_inv := fun p => by
      ext i
      fin_cases i <;> simp
    right_inv := fun p => by
      ext i
      fin_cases i <;> simp
    linear :=
      { toFun := fun p => WithLp.toLp 2 ![-p 0, p 1]
        invFun := fun p => WithLp.toLp 2 ![-p 0, p 1]
        left_inv := fun p => by ext i; fin_cases i <;> simp
        right_inv := fun p => by ext i; fin_cases i <;> simp
        map_add' := fun p q => by ext i; fin_cases i <;> simp [add_comm]
        map_smul' := fun c p => by ext i; fin_cases i <;> simp }
    map_vadd' := fun p v => by
      ext i
      fin_cases i
      · simp [vadd_eq_add]; ring
      · simp [vadd_eq_add] }

private theorem horizReflect2D_apply (p : EuclideanSpace ℝ (Fin 2)) :
    horizReflect2D p = WithLp.toLp 2 ![1 - p 0, p 1] := rfl

private theorem embedFloor2D_coord0 (z : EuclideanSpace ℝ (Fin 1)) :
    (embedFloor (d := 2) (by decide) z) 0 = z 0 := by
  have h := congrArg (fun w : EuclideanSpace ℝ (Fin 1) => w 0)
    (initCoords_embedFloor (d := 2) (by decide) z)
  rw [initCoords_apply] at h
  exact h

private theorem embedFloor2D_coord1 (z : EuclideanSpace ℝ (Fin 1)) :
    (embedFloor (d := 2) (by decide) z) 1 = 0 := by
  have h := lastCoord_embedFloor (d := 2) (by decide) z
  simpa [lastCoord_apply] using h

private theorem horizReflect2D_image_floor2D :
    horizReflect2D '' (embedFloor (d := 2) (by decide) '' floor2D) =
      embedFloor (d := 2) (by decide) '' floor2D := by
  ext q
  simp only [Set.mem_image]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rw [mem_floor2D_iff] at hz
    refine ⟨WithLp.toLp 2 ![1 - z 0], ?_, ?_⟩
    · rw [mem_floor2D_iff]
      simp only [Set.mem_Icc] at hz ⊢
      exact ⟨by simp; linarith, by simp; linarith⟩
    · ext i
      fin_cases i
      · simp [horizReflect2D_apply, embedFloor2D_coord0]
      · simp [horizReflect2D_apply, embedFloor2D_coord1]
  · rintro ⟨z, hz, rfl⟩
    rw [mem_floor2D_iff] at hz
    refine ⟨embedFloor (d := 2) (by decide) (WithLp.toLp 2 ![1 - z 0]),
      ⟨WithLp.toLp 2 ![1 - z 0], ?_, rfl⟩, ?_⟩
    · rw [mem_floor2D_iff]
      simp only [Set.mem_Icc] at hz ⊢
      exact ⟨by simp; linarith, by simp; linarith⟩
    · ext i
      fin_cases i
      · simp [horizReflect2D_apply, embedFloor2D_coord0]
      · simp [horizReflect2D_apply, embedFloor2D_coord1]

private theorem horizReflect2D_image_hypograph (G : ℝ → ℝ) :
    horizReflect2D '' hypograph G = hypograph (fun x => G (1 - x)) := by
  ext q
  simp only [Set.mem_image, mem_hypograph_iff]
  constructor
  · rintro ⟨p, ⟨hp0, hp1, hpG⟩, rfl⟩
    simp only [horizReflect2D_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_Icc]
      at hp0 ⊢
    exact ⟨⟨by linarith, by linarith⟩, hp1, by simpa using hpG⟩
  · rintro ⟨hq0, hq1, hqG⟩
    refine ⟨WithLp.toLp 2 ![1 - q 0, q 1], ?_, ?_⟩
    · simp only [Set.mem_Icc] at hq0 ⊢
      exact ⟨⟨by simp; linarith, by simp; linarith⟩, by simpa using hq1, by simpa using hqG⟩
    · ext i
      fin_cases i <;> simp [horizReflect2D_apply]

/-- Horizontal reflection `x ↦ G (1 - x)` preserves `Q2D`. -/
theorem Q2D_reflect {G : ℝ → ℝ} (hG : G ∈ Conca) (n : ℕ) :
    Q2D (fun x => G (1 - x)) n = Q2D G n := by
  have hvol : volume (hypograph G) = 1 := volume_hypograph_eq_one hG
  have h0 : volume (hypograph G) ≠ 0 := by rw [hvol]; exact one_ne_zero
  have htop : volume (hypograph G) ≠ ⊤ := by rw [hvol]; exact ENNReal.one_ne_top
  rw [Q2D_def, Q2D_def, QFloor_def, QFloor_def]
  conv_lhs => rw [← horizReflect2D_image_hypograph G, ← horizReflect2D_image_floor2D]
  exact Q_image_affineEquiv horizReflect2D h0 htop

private theorem ae_ne_zero_one : ∀ᵐ t : ℝ ∂volume, t ≠ 0 ∧ t ≠ 1 := by
  have h0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by
    rw [ae_iff]
    simp
  have h1 : ∀ᵐ t : ℝ ∂volume, t ≠ 1 := by
    rw [ae_iff]
    simp
  exact h0.and h1

private theorem integral_id_zero (b : ℝ) : ∫ x in (0 : ℝ)..b, x = b ^ 2 / 2 := by
  simp

/-! ### Section 3.2.1: The bi-pointed triangular case (`theo:tri`) -/

/-- Top function `G(x) = 2x` for the unit-area bi-pointed triangle (`arkiv_version.tex:718`). -/
def triTopFun (x : ℝ) : ℝ := 2 * x

theorem triTopFun_apply (x : ℝ) : triTopFun x = 2 * x := by rfl

/-- Reflected triangle top function `G(x) = 2(1 - x)`. -/
def triTopFunRev (x : ℝ) : ℝ := 2 * (1 - x)

theorem triTopFunRev_apply (x : ℝ) : triTopFunRev x = 2 * (1 - x) := by rfl

theorem triTopFun_mem_conca : triTopFun ∈ Conca := by
  rw [mem_conca_iff]
  refine ⟨⟨convex_Icc 0 1, ?_⟩, ?_, ?_, ?_⟩
  · intro x _ y _ a b _ _ _
    simp only [triTopFun, smul_eq_mul]
    nlinarith
  · exact (continuous_const.mul continuous_id).continuousOn
  · intro x hx
    simp only [triTopFun]
    linarith [hx.1]
  · change ∫ x in (0 : ℝ)..1, (2 : ℝ) * x = 1
    rw [intervalIntegral.integral_const_mul, integral_id_zero]
    norm_num

theorem leftArea_triTopFun {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    leftArea triTopFun t = 0 := by
  rw [leftArea_eq triTopFun_mem_conca ht]
  have h : ∫ x in (0 : ℝ)..t, triTopFun x = t ^ 2 := by
    change ∫ x in (0 : ℝ)..t, (2 : ℝ) * x = t ^ 2
    rw [intervalIntegral.integral_const_mul, integral_id_zero]
    ring
  rw [h, triTopFun_apply]
  ring

theorem rightArea_triTopFun {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    rightArea triTopFun t = 1 - t := by
  have hsum := leftArea_add_rightArea triTopFun_mem_conca ht
  rw [leftArea_triTopFun ht, triTopFun_apply] at hsum
  linarith

theorem normRight_triTopFun {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    normRight triTopFun t = triTopFun := by
  funext u
  rw [normRight_def]
  have hpos : 0 < rightArea triTopFun t := by
    rw [rightArea_triTopFun ht]; linarith [ht.2]
  rw [ite_eq_left ⟨hpos, ht⟩, rightArea_triTopFun ht, triTopFun_apply, triTopFun_apply,
    triTopFun_apply]
  have hne : 1 - t ≠ 0 := by linarith [ht.2]
  field_simp [hne]
  ring

/-- Exact closed form `Q_△(n) = t_n = 2^n / (n! (n + 1)!)` for all `n ≥ 0`. -/
theorem theo_tri_all (n : ℕ) : Q2D triTopFun n = tSeq n := by
  induction n with
  | zero =>
    rw [Q2D_zero triTopFun_mem_conca, tSeq_zero]
  | succ n ih =>
    rw [theo_peigne triTopFun_mem_conca (Nat.succ_pos n)]
    have hsplit : ∑ m ∈ Finset.range (n + 1),
        ((Nat.choose n m : ℝ)) *
          ∫ t in (0 : ℝ)..1, triTopFun t * Q2D (normLeft triTopFun t) m *
            Q2D (normRight triTopFun t) (n - m) *
            (leftArea triTopFun t) ^ m * (rightArea triTopFun t) ^ (n - m) =
        ∫ t in (0 : ℝ)..1, (2 * t) * (1 - t) ^ n * tSeq n := by
      rw [Finset.sum_range_succ']
      have hzero : ∀ m ∈ Finset.range n,
          ((Nat.choose n (m + 1) : ℝ)) *
            ∫ t in (0 : ℝ)..1, triTopFun t * Q2D (normLeft triTopFun t) (m + 1) *
              Q2D (normRight triTopFun t) (n - (m + 1)) *
              (leftArea triTopFun t) ^ (m + 1) * (rightArea triTopFun t) ^ (n - (m + 1)) = 0 := by
        intro m _
        suffices hint : ∫ t in (0 : ℝ)..1, triTopFun t * Q2D (normLeft triTopFun t) (m + 1) *
            Q2D (normRight triTopFun t) (n - (m + 1)) *
            (leftArea triTopFun t) ^ (m + 1) * (rightArea triTopFun t) ^ (n - (m + 1)) = 0 by
          rw [hint, mul_zero]
        have hcongr : ∫ t in (0 : ℝ)..1, triTopFun t * Q2D (normLeft triTopFun t) (m + 1) *
            Q2D (normRight triTopFun t) (n - (m + 1)) *
            (leftArea triTopFun t) ^ (m + 1) * (rightArea triTopFun t) ^ (n - (m + 1)) =
            ∫ _t in (0 : ℝ)..1, (0 : ℝ) := by
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards [ae_ne_zero_one] with t ⟨_, ht1⟩ htmem
          rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at htmem
          have ht : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨htmem.1, lt_of_le_of_ne htmem.2 ht1⟩
          rw [leftArea_triTopFun ht, zero_pow (Nat.succ_ne_zero m), mul_zero, zero_mul]
        rw [hcongr, intervalIntegral.integral_zero]
      rw [Finset.sum_eq_zero hzero, zero_add]
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, pow_zero, mul_one]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ae_ne_zero_one] with t ⟨_, ht1⟩ htmem
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at htmem
      have ht : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨htmem.1, lt_of_le_of_ne htmem.2 ht1⟩
      rw [Q2D_zero (normLeft_mem_conca triTopFun_mem_conca t), mul_one,
        normRight_triTopFun ht, ih, rightArea_triTopFun ht, triTopFun_apply]
      ring
    simp only [Nat.succ_sub_one]
    rw [hsplit, intervalIntegral.integral_mul_const, tSeq_succ]

/-- Theorem `theo:tri` (`arkiv_version.tex:722-724`): for all `n ≥ 1`,
`Q_△(n) = t_n = 2^n / (n! (n + 1)!)`. -/
theorem theo_tri {n : ℕ} (_hn : 1 ≤ n) : Q2D triTopFun n = tSeq n :=
  theo_tri_all n

/-! ### Section 3.2.2: The bi-pointed square case (`pro:q`) -/

/-- Top function `G(x) = 1` for the unit square `[0, 1]^2` (`arkiv_version.tex:744`). -/
def sqTopFun (_x : ℝ) : ℝ := 1

theorem sqTopFun_apply (x : ℝ) : sqTopFun x = 1 := by rfl

theorem sqTopFun_mem_conca : sqTopFun ∈ Conca := by
  rw [mem_conca_iff]
  refine ⟨⟨convex_Icc 0 1, ?_⟩, continuousOn_const, ?_, ?_⟩
  · intro x _ y _ a b _ _ hab
    simp only [sqTopFun, smul_eq_mul, mul_one]
    linarith
  · intro _ _; simp [sqTopFun]
  · simp [sqTopFun]

theorem leftArea_sqTopFun {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    leftArea sqTopFun t = t / 2 := by
  rw [leftArea_eq sqTopFun_mem_conca ht]
  simp only [sqTopFun, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
  ring

theorem rightArea_sqTopFun {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    rightArea sqTopFun t = (1 - t) / 2 := by
  have hsum := leftArea_add_rightArea sqTopFun_mem_conca ht
  rw [leftArea_sqTopFun ht, sqTopFun_apply] at hsum
  linarith

theorem normLeft_sqTopFun {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    normLeft sqTopFun t = triTopFunRev := by
  funext u
  rw [normLeft_def]
  have hpos : 0 < leftArea sqTopFun t := by
    rw [leftArea_sqTopFun ht]; linarith [ht.1]
  rw [ite_eq_left ⟨hpos, ht⟩, leftArea_sqTopFun ht, sqTopFun_apply, sqTopFun_apply,
    triTopFunRev_apply]
  have hne : t ≠ 0 := ne_of_gt ht.1
  field_simp [hne]

theorem normRight_sqTopFun {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    normRight sqTopFun t = triTopFun := by
  funext u
  rw [normRight_def]
  have hpos : 0 < rightArea sqTopFun t := by
    rw [rightArea_sqTopFun ht]; linarith [ht.2]
  rw [ite_eq_left ⟨hpos, ht⟩, rightArea_sqTopFun ht, sqTopFun_apply, sqTopFun_apply,
    triTopFun_apply]
  have hne : 1 - t ≠ 0 := by linarith [ht.2]
  field_simp [hne]
  ring

/-- Proposition `pro:q` (`arkiv_version.tex:745-747`): for all `n ≥ 0`,
`Q_{[0,1]^2}(n) = q_n = C(2n, n) / (n! (n + 1)!)`. -/
theorem pro_q (n : ℕ) : Q2D sqTopFun n = qSeq n := by
  rcases n with _ | n
  · rw [Q2D_zero sqTopFun_mem_conca, qSeq_zero]
  · rw [theo_peigne sqTopFun_mem_conca (Nat.succ_pos n), qSeq_eq_sum_tSeq (n + 1) (Nat.succ_pos n)]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Nat.succ_sub_one]
    have htriRev : Q2D triTopFunRev m = tSeq m := by
      have hfun : triTopFunRev = fun x => triTopFun (1 - x) := by
        funext x; simp [triTopFunRev, triTopFun]
      rw [hfun, Q2D_reflect triTopFun_mem_conca m, theo_tri_all m]
    have hint : ∫ t in (0 : ℝ)..1,
        sqTopFun t * Q2D (normLeft sqTopFun t) m * Q2D (normRight sqTopFun t) (n - m) *
          (leftArea sqTopFun t) ^ m * (rightArea sqTopFun t) ^ (n - m) =
        tSeq m * tSeq (n - m) * ∫ t in (0 : ℝ)..1, (t / 2) ^ m * ((1 - t) / 2) ^ (n - m) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ae_ne_zero_one] with t ⟨_, ht1⟩ htmem
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at htmem
      have ht : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨htmem.1, lt_of_le_of_ne htmem.2 ht1⟩
      rw [sqTopFun_apply, one_mul, normLeft_sqTopFun ht, normRight_sqTopFun ht,
        htriRev, theo_tri_all (n - m), leftArea_sqTopFun ht, rightArea_sqTopFun ht]
      ring
    rw [hint]
    ring

/-! ### Section 3.2.3: The bi-pointed parabola case (`theo:para`) -/

/-- Top function `G(x) = 6x(1 - x)` for the unit-area parabola (`arkiv_version.tex:762`). -/
def paraTopFun (x : ℝ) : ℝ := 6 * x * (1 - x)

theorem paraTopFun_apply (x : ℝ) : paraTopFun x = 6 * x * (1 - x) := by rfl

theorem paraTopFun_mem_conca : paraTopFun ∈ Conca := by
  rw [mem_conca_iff]
  refine ⟨⟨convex_Icc 0 1, ?_⟩, ?_, ?_, ?_⟩
  · intro x _ y _ a b ha hb hab
    simp only [paraTopFun, smul_eq_mul]
    have hsq : 0 ≤ 6 * a * b * (x - y) ^ 2 := by positivity
    have hdiff : 6 * (a * x + b * y) * (1 - (a * x + b * y)) -
        (a * (6 * x * (1 - x)) + b * (6 * y * (1 - y))) =
        6 * a * b * (x - y) ^ 2 := by
      have hb' : b = 1 - a := by linarith
      rw [hb']
      ring
    linarith
  · exact ((continuous_const.mul continuous_id).mul
      (continuous_const.sub continuous_id)).continuousOn
  · intro x hx
    simp only [paraTopFun]
    have h1 : 0 ≤ x := hx.1
    have h2 : 0 ≤ 1 - x := by linarith [hx.2]
    positivity
  · have hfn : paraTopFun = fun x : ℝ => 6 * x - 6 * x ^ 2 := by
      funext x; simp [paraTopFun]; ring
    have hi1 : IntervalIntegrable (fun x : ℝ => 6 * x) volume 0 1 :=
      (continuous_const.mul continuous_id).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun x : ℝ => 6 * x ^ 2) volume 0 1 :=
      (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
    rw [hfn, intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_id_zero, integral_pow]
    norm_num

theorem leftArea_paraTopFun {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    leftArea paraTopFun t = t ^ 3 := by
  rw [leftArea_eq paraTopFun_mem_conca ht]
  have hfn : paraTopFun = fun x : ℝ => 6 * x - 6 * x ^ 2 := by
    funext x; simp [paraTopFun]; ring
  have hi1 : IntervalIntegrable (fun x : ℝ => 6 * x) volume 0 t :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun x : ℝ => 6 * x ^ 2) volume 0 t :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
  have hint : ∫ x in (0 : ℝ)..t, paraTopFun x = 3 * t ^ 2 - 2 * t ^ 3 := by
    rw [hfn, intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_id_zero, integral_pow]
    ring
  rw [hint, paraTopFun_apply]
  ring

theorem rightArea_paraTopFun {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    rightArea paraTopFun t = (1 - t) ^ 3 := by
  have hsum := leftArea_add_rightArea paraTopFun_mem_conca ht
  rw [leftArea_paraTopFun ht, paraTopFun_apply] at hsum
  linarith

theorem normLeft_paraTopFun {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    normLeft paraTopFun t = paraTopFun := by
  funext u
  rw [normLeft_def]
  have hpos : 0 < leftArea paraTopFun t := by
    rw [leftArea_paraTopFun ht]; exact pow_pos ht.1 3
  rw [ite_eq_left ⟨hpos, ht⟩, leftArea_paraTopFun ht, paraTopFun_apply, paraTopFun_apply,
    paraTopFun_apply]
  have hne : t ≠ 0 := ne_of_gt ht.1
  field_simp [hne]
  ring

theorem normRight_paraTopFun {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    normRight paraTopFun t = paraTopFun := by
  funext u
  rw [normRight_def]
  have hpos : 0 < rightArea paraTopFun t := by
    rw [rightArea_paraTopFun ht]; exact pow_pos (by linarith [ht.2]) 3
  rw [ite_eq_left ⟨hpos, ht⟩, rightArea_paraTopFun ht, paraTopFun_apply, paraTopFun_apply,
    paraTopFun_apply]
  have hne : 1 - t ≠ 0 := by linarith [ht.2]
  field_simp [hne]
  ring

/-- Theorem `theo:para` (`arkiv_version.tex:764-766`): for all `n ≥ 0`,
`Q_{para}(n) = p_n = 12^(n + 1) / (6 (2n + 2)!)`. -/
theorem theo_para (n : ℕ) : Q2D paraTopFun n = pSeq n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | n
    · rw [Q2D_zero paraTopFun_mem_conca, pSeq_zero]
    · rw [theo_peigne paraTopFun_mem_conca (Nat.succ_pos n),
        pSeq_eq_sum (n + 1) (Nat.succ_pos n)]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Nat.succ_sub_one]
      have hk_lt : k < n + 1 := Finset.mem_range.mp hk
      have hnk_lt : n - k < n + 1 := by omega
      have hint : ∫ t in (0 : ℝ)..1,
          paraTopFun t * Q2D (normLeft paraTopFun t) k * Q2D (normRight paraTopFun t) (n - k) *
            (leftArea paraTopFun t) ^ k * (rightArea paraTopFun t) ^ (n - k) =
          pSeq k * pSeq (n - k) *
            ∫ t in (0 : ℝ)..1, (6 * t * (1 - t)) * t ^ (3 * k) * (1 - t) ^ (3 * (n - k)) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [ae_ne_zero_one] with t ⟨_, ht1⟩ htmem
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at htmem
        have ht : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨htmem.1, lt_of_le_of_ne htmem.2 ht1⟩
        rw [normLeft_paraTopFun ht, normRight_paraTopFun ht, ih k hk_lt, ih (n - k) hnk_lt,
          leftArea_paraTopFun ht, rightArea_paraTopFun ht, paraTopFun_apply,
          ← pow_mul, ← pow_mul]
        ring
      rw [hint]
      ring

end

end Papers.arxiv_2411_08456
