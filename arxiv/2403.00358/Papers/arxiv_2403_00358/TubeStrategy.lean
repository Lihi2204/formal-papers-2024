module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kuniyasu Misu, "A game-theoretic approach
   to the asymptotic behavior of solutions to an obstacle problem for the mean curvature flow
   equation", arXiv:2403.00358, https://arxiv.org/abs/2403.00358. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_00358.RadialRecurrence
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.MetricSpace.Thickening

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Bounded-Curvature Curves and Γ-Tube Strategy

Bounded-curvature planar curves `\mathcal{L}_ν`, Paul's `Γ`-tube strategy (`def:ghose`,
`fig:hosest`), literal endpoint counterexample (`lem_ghose_literal_counterexample`), and repaired
uniform endpoint-exclusion theorem (`lem_ghose_repaired`) for Kuniyasu Misu, *"A game-theoretic
approach to the asymptotic behavior of solutions to an obstacle problem for the mean curvature flow
equation"* (`arXiv:2403.00358`), under standard Lean axioms.

## Formalization Notes

* `lem:ghose` (`0_main.tex:1032-1039`, `arXiv:2403.00358`): the literal endpoint exclusion
  `x_n ∉ B_δ(γ(0)) ∪ B_δ(γ(1))` fails for arbitrarily small `ε > 0` near endpoints
  (`lem_ghose_literal_counterexample`); replacing `δ` with any `r > δ` on the endpoint exclusion
  balls yields uniform preservation (`lem_ghose_repaired`).
-/

public section

noncomputable section

namespace Papers.arxiv_2403_00358

open Filter Metric Set Topology
open scoped RealInnerProductSpace

/-! ### Bounded-Curvature Curves `\mathcal{L}_ν`, `Γ`-Tube Strategy, and `lem:ghose` -/

/-- A `C²([0, 1]; ℝ²)` regular curve with curvature bounded by `ν` on `(0, 1)`
(`0_main.tex:1015`). -/
def HasBoundedCurvatureCurve (ν : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ContDiffOn ℝ 2 γ (Icc 0 1) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, derivWithin γ (Icc 0 1) t ≠ 0) ∧
    (∀ t ∈ Ioo (0 : ℝ) 1,
      ‖deriv (fun s ↦ ‖deriv γ s‖⁻¹ • deriv γ s) t‖ ≤ ν * ‖deriv γ t‖)

theorem hasBoundedCurvatureCurve_def (ν : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    HasBoundedCurvatureCurve ν γ =
      (ContDiffOn ℝ 2 γ (Icc 0 1) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, derivWithin γ (Icc 0 1) t ≠ 0) ∧
        (∀ t ∈ Ioo (0 : ℝ) 1,
          ‖deriv (fun s ↦ ‖deriv γ s‖⁻¹ • deriv γ s) t‖ ≤ ν * ‖deriv γ t‖)) := by
  rw [HasBoundedCurvatureCurve]

/-- Class `\mathcal{L}_ν` of images `γ([0, 1])` of `ν`-curvature-bounded curves
(`0_main.tex:1015`). -/
def curveClassL (ν : ℝ) : Set (Set (EuclideanSpace ℝ (Fin 2))) :=
  {Γ | ∃ γ, HasBoundedCurvatureCurve ν γ ∧ Γ = γ '' Icc 0 1}

theorem mem_curveClassL_iff (ν : ℝ) (Γ : Set (EuclideanSpace ℝ (Fin 2))) :
    Γ ∈ curveClassL ν ↔ ∃ γ, HasBoundedCurvatureCurve ν γ ∧ Γ = γ '' Icc 0 1 := by
  rw [curveClassL]; rfl

/-- Paul's `Γ`-tube strategy at `x` with nearest point `xHat ∈ Γ` (`def:ghose`). -/
def IsGammaTubeStrategy (ν : ℝ) (Γ : Set (EuclideanSpace ℝ (Fin 2)))
    (x xHat : EuclideanSpace ℝ (Fin 2))
    (v : Fin 1 → EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 2)) : Prop :=
  xHat ∈ Γ ∧ (∀ y ∈ Γ, dist x xHat ≤ dist x y) ∧
    IsPaulConcentric x (xHat + (ν * ‖xHat - x‖)⁻¹ • (xHat - x)) v w

theorem isGammaTubeStrategy_def (ν : ℝ) (Γ : Set (EuclideanSpace ℝ (Fin 2)))
    (x xHat : EuclideanSpace ℝ (Fin 2))
    (v : Fin 1 → EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 2)) :
    IsGammaTubeStrategy ν Γ x xHat v w =
      (xHat ∈ Γ ∧ (∀ y ∈ Γ, dist x xHat ≤ dist x y) ∧
        IsPaulConcentric x (xHat + (ν * ‖xHat - x‖)⁻¹ • (xHat - x)) v w) := by
  rw [IsGammaTubeStrategy]

theorem exists_isGammaTubeStrategy (ν : ℝ) {Γ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΓ_ne : Γ.Nonempty) (hΓ_cp : IsCompact Γ) (x : EuclideanSpace ℝ (Fin 2)) :
    ∃ (xHat : EuclideanSpace ℝ (Fin 2)) (v : Fin 1 → EuclideanSpace ℝ (Fin 2))
      (w : EuclideanSpace ℝ (Fin 2)), IsGammaTubeStrategy ν Γ x xHat v w := by
  obtain ⟨xHat, hxHat, hmin⟩ :=
    hΓ_cp.exists_isMinOn hΓ_ne (continuous_const.dist continuous_id).continuousOn
  obtain ⟨v, w, hvw⟩ :=
    exists_isPaulConcentric (by decide : 1 ≤ 2) x (xHat + (ν * ‖xHat - x‖)⁻¹ • (xHat - x))
  exact ⟨xHat, v, w, hxHat, fun y hy ↦ hmin hy, hvw⟩

private lemma fin2_dist_sq (a b : EuclideanSpace ℝ (Fin 2)) :
    dist a b ^ 2 = (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

/-- Counterexample showing the literal endpoint exclusion `ball (γ 0) δ ∪ ball (γ 1) δ` in
`lem:ghose` (`0_main.tex:1032-1039`) fails for arbitrarily small `ε > 0`. -/
theorem lem_ghose_literal_counterexample :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2), HasBoundedCurvatureCurve 1 γ ∧
      ∀ ε ∈ Ioo (0 : ℝ) (1 / 3),
        ∃ x xHat : EuclideanSpace ℝ (Fin 2),
        ∃ v : Fin 1 → EuclideanSpace ℝ (Fin 2), ∃ w : EuclideanSpace ℝ (Fin 2),
        ∃ b : Fin 1 → Bool,
          IsGammaTubeStrategy 1 (γ '' Icc 0 1) x xHat v w ∧
          x ∈ thickening (1 / 2) (γ '' Icc 0 1) \ (ball (γ 0) (1 / 2) ∪ ball (γ 1) (1 / 2)) ∧
          x + playerStep ε 1 v w b ∉ thickening (1 / 2) (γ '' Icc 0 1) := by
  let e1 : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let e2 : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (2 * t - 1) • e1
  have he1 : ‖e1‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e1, Fin.sum_univ_two]
  have he2 : ‖e2‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e2, Fin.sum_univ_two]
  have hd : ∀ t : ℝ, HasDerivAt γ ((2 : ℝ) • e1) t := fun t ↦ by
    have h1 := (((hasDerivAt_id' t).const_mul 2).sub_const 1).smul_const e1
    exact h1.congr_deriv (by rw [mul_one])
  have hγ : HasBoundedCurvatureCurve 1 γ := by
    refine ⟨((contDiff_const.mul contDiff_id).sub contDiff_const).smul contDiff_const |>.contDiffOn,
      fun t ht ↦ ?_, fun t _ ↦ ?_⟩
    · rw [(hd t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one t ht)]
      intro h0; have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h0; norm_num [e1] at this
    · have hfn : (fun s ↦ ‖deriv γ s‖⁻¹ • deriv γ s) = fun _ ↦ ‖(2 : ℝ) • e1‖⁻¹ • ((2 : ℝ) • e1) :=
        funext fun s ↦ by rw [(hd s).deriv]
      rw [hfn, deriv_const]; simp
  refine ⟨γ, hγ, fun ε ⟨hε0, hε1⟩ ↦ ?_⟩
  let x : EuclideanSpace ℝ (Fin 2) := (-1 + ε ^ 2) • e1 + (1 / 2 - ε ^ 4) • e2
  let xHat : EuclideanSpace ℝ (Fin 2) := (-1 + ε ^ 2) • e1
  let v : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ e1
  let w : EuclideanSpace ℝ (Fin 2) := -e2
  let b : Fin 1 → Bool := fun _ ↦ false
  have hε2 : ε ^ 2 < 1 / 9 := by nlinarith
  have hε4 : ε ^ 4 < 1 / 2 := by nlinarith [sq_nonneg ε]
  have hxHat_mem : xHat ∈ γ '' Icc 0 1 :=
    ⟨ε ^ 2 / 2, ⟨by positivity, by nlinarith⟩,
      by simp only [γ]; ext i; fin_cases i <;> simp [e1, xHat]; ring⟩
  have hxHat_min : ∀ y ∈ γ '' Icc 0 1, dist x xHat ≤ dist x y := by
    rintro y ⟨t, ht, rfl⟩
    rw [← sq_le_sq₀ dist_nonneg dist_nonneg, fin2_dist_sq, fin2_dist_sq]
    simp [x, xHat, γ, e1, e2]; nlinarith
  have hx_sub : xHat - x = (1 / 2 - ε ^ 4) • w := by
    ext i; fin_cases i <;> simp [x, xHat, w, e1, e2]
  have hnorm_hx : ‖xHat - x‖ = 1 / 2 - ε ^ 4 := by
    rw [hx_sub, norm_smul, norm_neg, he2, mul_one, Real.norm_of_nonneg (by linarith)]
  have hpaul : IsPaulConcentric x (xHat + (1 * ‖xHat - x‖)⁻¹ • (xHat - x)) v w := by
    rw [isPaulConcentric_def]
    refine ⟨(orthonormal_fin1_iff v).mpr he1, by simp [w, he2], fun j ↦ ?_, fun _ ↦ ?_⟩
    · fin_cases j
      simp [v, w, e1, e2, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    · have hz_sub : xHat + (1 * ‖xHat - x‖)⁻¹ • (xHat - x) - x = (3 / 2 - ε ^ 4) • w := by
        rw [show xHat + (1 * ‖xHat - x‖)⁻¹ • (xHat - x) - x =
            (xHat - x) + ‖xHat - x‖⁻¹ • (xHat - x) by rw [one_mul]; abel,
          hnorm_hx, hx_sub, smul_smul, inv_mul_cancel₀ (by linarith), one_smul]
        ext i; simp; ring
      rw [hz_sub, norm_smul, norm_neg, he2, mul_one, Real.norm_of_nonneg (by linarith), smul_smul,
        inv_mul_cancel₀ (by linarith), one_smul]
  refine ⟨x, xHat, v, w, b, ⟨hxHat_mem, hxHat_min, hpaul⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [mem_thickening_iff]
    refine ⟨xHat, hxHat_mem, ?_⟩
    rw [dist_comm, dist_eq_norm, hnorm_hx]; nlinarith [sq_pos_of_pos hε0]
  · rintro (h | h) <;> rw [mem_ball] at h
    · have hsq : dist x (γ 0) ^ 2 < (1 / 2) ^ 2 := by
        nlinarith [dist_nonneg (x := x) (y := γ 0)]
      rw [fin2_dist_sq] at hsq; simp [x, γ, e1, e2] at hsq
      nlinarith [sq_pos_of_pos (sq_pos_of_pos (sq_pos_of_pos hε0))]
    · have hsq : dist x (γ 1) ^ 2 < (1 / 2) ^ 2 := by
        nlinarith [dist_nonneg (x := x) (y := γ 1)]
      rw [fin2_dist_sq] at hsq; simp [x, γ, e1, e2] at hsq; nlinarith
  · rw [mem_thickening_iff]; rintro ⟨y, ⟨t, ht, rfl⟩, hlt⟩
    have hsq : dist (x + playerStep ε 1 v w b) (γ t) ^ 2 < (1 / 2) ^ 2 := by
      nlinarith [dist_nonneg (x := x + playerStep ε 1 v w b) (y := γ t)]
    rw [fin2_dist_sq] at hsq
    have hstep : playerStep ε 1 v w b = (-(Real.sqrt 2 * ε)) • e1 + (ε ^ 2) • (-e2) := by
      rw [playerStep_def, Fin.sum_univ_one]
      simp only [signReal_false, neg_smul, one_smul, one_mul, v, w, b]
      module
    have hcoord0 : (x + playerStep ε 1 v w b) 0 - γ t 0 =
        (-1 + ε ^ 2 - Real.sqrt 2 * ε) - (2 * t - 1) := by
      simp only [hstep, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul,
        Fin.isValue, Matrix.cons_val_zero, x, γ, e1, e2]
      ring
    have hcoord1 : (x + playerStep ε 1 v w b) 1 - γ t 1 = 1 / 2 - ε ^ 4 - ε ^ 2 := by
      simp only [hstep, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul,
        Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, x, γ, e1, e2]
      ring
    rw [hcoord0, hcoord1] at hsq
    have hsqrt1 : 1 < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    have h2sq : 2 * Real.sqrt 2 < 3 := by nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt zero_le_two]
    have hx0_le : Real.sqrt 2 * ε - ε ^ 2 ≤ (2 * t - 1) - (-1 + ε ^ 2 - Real.sqrt 2 * ε) := by
      linarith [ht.1]
    have hpos1 : 0 ≤ Real.sqrt 2 * ε - ε ^ 2 := by nlinarith
    have hterm0 : (Real.sqrt 2 * ε - ε ^ 2) ^ 2 ≤
        ((-1 + ε ^ 2 - Real.sqrt 2 * ε) - (2 * t - 1)) ^ 2 := by
      nlinarith
    have hid : (Real.sqrt 2 * ε - ε ^ 2) ^ 2 + (1 / 2 - ε ^ 4 - ε ^ 2) ^ 2 =
        1 / 4 + ε ^ 2 * (1 - 2 * Real.sqrt 2 * ε) + (ε ^ 2 + ε ^ 4) ^ 2 := by
      nlinarith [Real.sq_sqrt zero_le_two]
    have hpos2 : 0 < ε ^ 2 * (1 - 2 * Real.sqrt 2 * ε) + (ε ^ 2 + ε ^ 4) ^ 2 := by
      have : 0 < 1 - 2 * Real.sqrt 2 * ε := by nlinarith
      positivity
    linarith

private lemma fin2_onb_decomp {e₁ e₂ : EuclideanSpace ℝ (Fin 2)}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (ho : ⟪e₁, e₂⟫ = 0) (u : EuclideanSpace ℝ (Fin 2)) :
    u = ⟪e₁, u⟫ • e₁ + ⟪e₂, u⟫ • e₂ ∧ ‖u‖ ^ 2 = ⟪e₁, u⟫ ^ 2 + ⟪e₂, u⟫ ^ 2 := by
  have hn1 : e₁ 0 ^ 2 + e₁ 1 ^ 2 = 1 := by
    have := congrArg (· ^ 2) he₁
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)] at this
    simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using this
  have hn2 : e₂ 0 ^ 2 + e₂ 1 ^ 2 = 1 := by
    have := congrArg (· ^ 2) he₂
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)] at this
    simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using this
  have ho' : e₁ 0 * e₂ 0 + e₁ 1 * e₂ 1 = 0 := by
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm] using ho
  let s := ⟪perp2 e₁, e₂⟫
  have hs2 : s ^ 2 = 1 := by
    have hlag : (-e₁ 1 * e₂ 0 + e₁ 0 * e₂ 1) ^ 2 + (e₁ 0 * e₂ 0 + e₁ 1 * e₂ 1) ^ 2 =
        (e₁ 0 ^ 2 + e₁ 1 ^ 2) * (e₂ 0 ^ 2 + e₂ 1 ^ 2) := by ring
    simp only [s, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_two, perp2_apply_zero, perp2_apply_one] at hlag ⊢
    rw [hn1, hn2, ho'] at hlag; linarith
  have he2_eq : e₂ = s • perp2 e₁ := by
    have hsq0 : ‖e₂ - s • perp2 e₁‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, he₂, norm_smul, norm_perp2, he₁, Real.norm_eq_abs, mul_one,
        inner_smul_right, real_inner_comm (perp2 e₁) e₂, sq_abs]
      dsimp only [s] at hs2
      nlinarith [hs2]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
  have hu : u = ⟪e₁, u⟫ • e₁ + ⟪e₂, u⟫ • e₂ := by
    ext i; fin_cases i
    · change u 0 = (⟪e₁, u⟫ • e₁ + ⟪e₂, u⟫ • e₂) 0
      rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, he2_eq]
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_two, PiLp.smul_apply, smul_eq_mul, perp2_apply_zero, perp2_apply_one]
      calc u 0 = (e₁ 0 ^ 2 + s ^ 2 * e₁ 1 ^ 2) * u 0 + (1 - s ^ 2) * e₁ 0 * e₁ 1 * u 1 := by
            rw [hs2]; linear_combination -u 0 * hn1
        _ = _ := by ring
    · change u 1 = (⟪e₁, u⟫ • e₁ + ⟪e₂, u⟫ • e₂) 1
      rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, he2_eq]
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_two, PiLp.smul_apply, smul_eq_mul, perp2_apply_zero, perp2_apply_one]
      calc u 1 = (1 - s ^ 2) * e₁ 0 * e₁ 1 * u 0 + (e₁ 1 ^ 2 + s ^ 2 * e₁ 0 ^ 2) * u 1 := by
            rw [hs2]; linear_combination -u 1 * hn1
        _ = _ := by ring
  refine ⟨hu, ?_⟩
  conv_lhs => rw [hu]
  rw [norm_add_sq_real, norm_smul, norm_smul, he₁, he₂, mul_one, mul_one, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs, inner_smul_left, inner_smul_right, ho]
  ring

private lemma c2_curve_taylor_err {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {a b t₀ t₁ η_err : ℝ}
    (hcd : ∀ t ∈ Icc a b, ContDiffAt ℝ 2 γ t) (ht₀ : t₀ ∈ Icc a b) (ht₁ : t₁ ∈ Icc a b)
    (hη : 0 ≤ η_err)
    (hbd : ∀ t ∈ uIcc t₀ t₁, ‖deriv (deriv γ) t - deriv (deriv γ) t₀‖ ≤ η_err) :
    ‖γ t₁ - γ t₀ - (t₁ - t₀) • deriv γ t₀ - ((t₁ - t₀) ^ 2 / 2) • deriv (deriv γ) t₀‖ ≤
      η_err * (t₁ - t₀) ^ 2 := by
  let h' : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun s ↦ deriv γ s - deriv γ t₀ - (s - t₀) • deriv (deriv γ) t₀
  let h : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun s ↦ γ s - γ t₀ - (s - t₀) • deriv γ t₀ - ((s - t₀) ^ 2 / 2) • deriv (deriv γ) t₀
  have hd_h' : ∀ s ∈ uIcc t₀ t₁, HasDerivAt h' (deriv (deriv γ) s - deriv (deriv γ) t₀) s := by
    intro s hs; have hsJ := uIcc_subset_Icc ht₀ ht₁ hs
    have hd2 : DifferentiableAt ℝ (deriv γ) s :=
      ((hcd s hsJ).derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hfun : HasDerivAt (fun s ↦ deriv γ s - deriv γ t₀ - (s - t₀) • deriv (deriv γ) t₀)
        (deriv (deriv γ) s - 0 - (1 : ℝ) • deriv (deriv γ) t₀) s :=
      (hd2.hasDerivAt.fun_sub (hasDerivAt_const s (deriv γ t₀))).fun_sub
        (((hasDerivAt_id' s).sub_const t₀).smul_const (deriv (deriv γ) t₀))
    exact hfun.congr_deriv (by simp)
  have hd_h : ∀ s ∈ uIcc t₀ t₁, HasDerivAt h (h' s) s := by
    intro s hs; have hsJ := uIcc_subset_Icc ht₀ ht₁ hs
    have hd1 : DifferentiableAt ℝ γ s := (hcd s hsJ).differentiableAt (by simp)
    have hq : HasDerivAt (fun s ↦ (s - t₀) ^ 2 / 2) (s - t₀) s := by
      have hq0 := (((hasDerivAt_id' s).sub_const t₀).pow 2).div_const 2
      exact hq0.congr_deriv (by simp)
    have hfun : HasDerivAt (fun s ↦ γ s - γ t₀ - (s - t₀) • deriv γ t₀ -
          ((s - t₀) ^ 2 / 2) • deriv (deriv γ) t₀)
        (deriv γ s - 0 - (1 : ℝ) • deriv γ t₀ - (s - t₀) • deriv (deriv γ) t₀) s :=
      ((hd1.hasDerivAt.fun_sub (hasDerivAt_const s (γ t₀))).fun_sub
        (((hasDerivAt_id' s).sub_const t₀).smul_const (deriv γ t₀))).fun_sub
        (hq.smul_const (deriv (deriv γ) t₀))
    exact hfun.congr_deriv (by dsimp only [h']; simp)
  have hh'_bd : ∀ s ∈ uIcc t₀ t₁, ‖deriv h s‖ ≤ η_err * |t₁ - t₀| := by
    intro s hs
    have h1 := (convex_uIcc t₀ t₁).norm_image_sub_le_of_norm_deriv_le
      (fun u hu ↦ (hd_h' u hu).differentiableAt)
      (fun u hu ↦ by rw [(hd_h' u hu).deriv]; exact hbd u hu)
      (left_mem_uIcc) hs
    have hht0 : h' t₀ = 0 := by simp [h']
    have habs : ‖s - t₀‖ ≤ |t₁ - t₀| := by
      rw [Real.norm_eq_abs]; rcases mem_uIcc.mp hs with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ <;>
        rw [abs_le] <;> constructor <;> linarith [abs_nonneg (t₁ - t₀), le_abs_self (t₁ - t₀),
          neg_le_abs (t₁ - t₀)]
    rw [(hd_h s hs).deriv]
    calc ‖h' s‖ = ‖h' s - h' t₀‖ := by rw [hht0, sub_zero]
      _ ≤ η_err * ‖s - t₀‖ := h1
      _ ≤ η_err * |t₁ - t₀| := mul_le_mul_of_nonneg_left habs hη
  have hfin := (convex_uIcc t₀ t₁).norm_image_sub_le_of_norm_deriv_le
    (fun u hu ↦ (hd_h u hu).differentiableAt) hh'_bd left_mem_uIcc right_mem_uIcc
  have hh0 : h t₀ = 0 := by simp [h]
  rw [hh0, sub_zero, Real.norm_eq_abs] at hfin
  calc ‖h t₁‖ ≤ (η_err * |t₁ - t₀|) * |t₁ - t₀| := hfin
    _ = η_err * (t₁ - t₀) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

private lemma c2_curve_normal_accel_le {ν : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t₀ : ℝ}
    (hcd : ContDiffAt ℝ 2 γ t₀) (hne : deriv γ t₀ ≠ 0)
    (hκ : ‖deriv (fun s ↦ ‖deriv γ s‖⁻¹ • deriv γ s) t₀‖ ≤ ν * ‖deriv γ t₀‖)
    {w : EuclideanSpace ℝ (Fin 2)} (hw : ‖w‖ = 1) (hwo : ⟪w, deriv γ t₀⟫ = 0) :
    |⟪w, deriv (deriv γ) t₀⟫| ≤ ν * ‖deriv γ t₀‖ ^ 2 := by
  let g' := deriv γ
  let uTan : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ ‖g' s‖⁻¹ • g' s
  have hg'd : DifferentiableAt ℝ g' t₀ :=
    (hcd.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hg' : HasDerivAt g' (deriv g' t₀) t₀ := hg'd.hasDerivAt
  have hnrm_sq : HasDerivAt (fun s ↦ ‖g' s‖ ^ 2) (2 * ⟪g' t₀, deriv g' t₀⟫) t₀ := hg'.norm_sq
  have hsqrt_eq : (fun s ↦ Real.sqrt (‖g' s‖ ^ 2)) = (fun s ↦ ‖g' s‖) :=
    funext fun s ↦ Real.sqrt_sq (norm_nonneg _)
  have hnrm : HasDerivAt (fun s ↦ ‖g' s‖)
      (2 * ⟪g' t₀, deriv g' t₀⟫ / (2 * Real.sqrt (‖g' t₀‖ ^ 2))) t₀ := by
    have h1 := hnrm_sq.sqrt (ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr hne)))
    rwa [hsqrt_eq] at h1
  set c' := 2 * ⟪g' t₀, deriv g' t₀⟫ / (2 * Real.sqrt (‖g' t₀‖ ^ 2))
  have hinv : HasDerivAt (fun s ↦ ‖g' s‖⁻¹) _ t₀ := hnrm.inv (norm_ne_zero_iff.mpr hne)
  have huTan : DifferentiableAt ℝ uTan t₀ := (hinv.smul hg').differentiableAt
  have hprod : HasDerivAt (fun s ↦ ‖g' s‖ • uTan s) (‖g' t₀‖ • deriv uTan t₀ + c' • uTan t₀) t₀ :=
    hnrm.smul huTan.hasDerivAt
  have hev : (fun s ↦ ‖g' s‖ • uTan s) =ᶠ[𝓝 t₀] g' := by
    filter_upwards [hg'd.continuousAt.eventually_ne hne] with s hs
    simp only [uTan, smul_inv_smul₀ (norm_ne_zero_iff.mpr hs)]
  have hderiv_id : deriv g' t₀ = ‖g' t₀‖ • deriv uTan t₀ + c' • uTan t₀ :=
    (hprod.congr_of_eventuallyEq hev.symm).deriv
  have hwu : ⟪w, uTan t₀⟫ = 0 := by simp only [uTan, g', inner_smul_right, hwo, mul_zero]
  rw [hderiv_id, inner_add_right, inner_smul_right, inner_smul_right, hwu, mul_zero, add_zero,
    abs_mul, abs_of_nonneg (norm_nonneg _)]
  have hcs := abs_real_inner_le_norm w (deriv uTan t₀)
  rw [hw, one_mul] at hcs
  calc ‖g' t₀‖ * |⟪w, deriv uTan t₀⟫| ≤ ‖g' t₀‖ * ‖deriv uTan t₀‖ :=
        mul_le_mul_of_nonneg_left hcs (norm_nonneg _)
    _ ≤ ‖g' t₀‖ * (ν * ‖g' t₀‖) := mul_le_mul_of_nonneg_left hκ (norm_nonneg _)
    _ = ν * ‖g' t₀‖ ^ 2 := by ring

/-- Repaired `lem:ghose` (`0_main.tex:1032-1039`): excluding open balls of any radius `r > δ` around
the endpoints `γ 0` and `γ 1` yields uniform tube preservation `x_{n+1} ∈ B_δ(Γ)` for all
sufficiently small `ε > 0`. -/
theorem lem_ghose_repaired {ν : ℝ} (hν : 0 < ν)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : HasBoundedCurvatureCurve ν γ)
    {δ r : ℝ} (hδ : 0 < δ) (hr : δ < r) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
      ∀ x xHat : EuclideanSpace ℝ (Fin 2),
      ∀ v : Fin 1 → EuclideanSpace ℝ (Fin 2), ∀ w : EuclideanSpace ℝ (Fin 2),
      ∀ b : Fin 1 → Bool,
        IsGammaTubeStrategy ν (γ '' Icc 0 1) x xHat v w →
        x ∈ thickening δ (γ '' Icc 0 1) \ (ball (γ 0) r ∪ ball (γ 1) r) →
        x + playerStep ε ν v w b ∈ thickening δ (γ '' Icc 0 1) := by
  have hcont := hγ.1.continuousOn
  obtain ⟨ηa, hηa, ha_bd⟩ :=
    Metric.continuousOn_iff.mp hcont 0 (by norm_num : (0 : ℝ) ∈ Icc 0 1) (r - δ) (sub_pos.mpr hr)
  obtain ⟨ηb, hηb, hb_bd⟩ :=
    Metric.continuousOn_iff.mp hcont 1 (by norm_num : (1 : ℝ) ∈ Icc 0 1) (r - δ) (sub_pos.mpr hr)
  set η₀ : ℝ := min (min (ηa / 2) (ηb / 2)) (1 / 4)
  have hη₀_pos : 0 < η₀ := by positivity
  have hη₀_le : η₀ ≤ 1 / 4 := min_le_right _ _
  set aJ := η₀ / 2; set bJ := 1 - η₀ / 2; set J := Icc aJ bJ
  have hJ_sub : J ⊆ Ioo 0 1 := fun t ⟨ht0, ht1⟩ ↦ by
    dsimp only [aJ, bJ] at ht0 ht1
    exact ⟨by linarith, by linarith⟩
  have hJ_ne : J.Nonempty := ⟨1 / 2, by simp only [J, aJ, bJ, mem_Icc]; constructor <;> linarith⟩
  have hcdJ : ∀ t ∈ J, ContDiffAt ℝ 2 γ t := fun t ht ↦
    hγ.1.contDiffAt (Icc_mem_nhds (hJ_sub ht).1 (hJ_sub ht).2)
  have hneJ : ∀ t ∈ J, deriv γ t ≠ 0 := fun t ht ↦ by
    have h := hγ.2.1 t ⟨(hJ_sub ht).1.le, (hJ_sub ht).2.le⟩
    rwa [derivWithin_of_mem_nhds (Icc_mem_nhds (hJ_sub ht).1 (hJ_sub ht).2)] at h
  have hcont_d1 : ContinuousOn (fun t ↦ ‖deriv γ t‖) J := fun t ht ↦
    ((hcdJ t ht).derivWithin (m := 1) (by norm_num)).continuousAt.norm.continuousWithinAt
  obtain ⟨t_min, ht_min_mem, ht_min⟩ := isCompact_Icc.exists_isMinOn hJ_ne hcont_d1
  set v_min := ‖deriv γ t_min‖
  have hv_min_pos : 0 < v_min := norm_pos_iff.mpr (hneJ t_min ht_min_mem)
  have hcont_d2 : ContinuousOn (deriv (deriv γ)) J := fun t ht ↦
    (((hcdJ t ht).derivWithin (m := 1) (by norm_num)).derivWithin (m := 0)
      (by norm_num)).continuousAt.continuousWithinAt
  obtain ⟨t_max, _, ht_max⟩ := isCompact_Icc.exists_isMaxOn hJ_ne hcont_d2.norm
  set M₂ := ‖deriv (deriv γ) t_max‖
  have hM₂_nonneg : 0 ≤ M₂ := norm_nonneg _
  set c₁ := 2 * ν ^ 2 * (δ / 2) ^ 2 / (1 + ν * δ)
  have hc₁_pos : 0 < c₁ := by positivity
  set η_err := c₁ * v_min ^ 2 / (16 * δ)
  have hη_err_pos : 0 < η_err := by positivity
  obtain ⟨η₁, hη₁_pos, huc_d2⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hcont_d2) η_err hη_err_pos
  set B := 2 * Real.sqrt 2 * (M₂ / v_min ^ 2) + (M₂ / v_min ^ 2) ^ 2 + (ν + M₂ / v_min ^ 2) ^ 2
  have hB_nonneg : 0 ≤ B := by positivity
  set ε₀ := min (min (min 1 (δ / (4 * (Real.sqrt 2 + ν)))) (c₁ / (2 * (B + 1))))
    (v_min * min (η₀ / 2) η₁ / Real.sqrt 2)
  refine ⟨ε₀, by positivity, fun ε ⟨hε0, hε1⟩ x xHat v w b ⟨hxHat_mem, hxHat_min, hpaul⟩
      ⟨hx_th, hx_out⟩ ↦ ?_⟩
  rw [isPaulConcentric_def] at hpaul
  simp only [ε₀, lt_min_iff] at hε1
  rcases hε1 with ⟨⟨⟨hε_lt1, hε_small⟩, hε_B⟩, hε_dt⟩
  rcases lt_or_ge (dist x xHat) (δ / 2) with hclose | hfar
  · rw [mem_thickening_iff]; refine ⟨xHat, hxHat_mem, ?_⟩
    have hstep := norm_playerStep_le hε0.le ν hpaul.1 hpaul.2.1 b
    rw [show ((2 - 1 : ℕ) : ℝ) = 1 by norm_num, mul_one, abs_of_nonneg hν.le] at hstep
    have htri : dist (x + playerStep ε ν v w b) xHat ≤ ‖playerStep ε ν v w b‖ + dist x xHat := by
      rw [dist_eq_norm, dist_eq_norm, show x + playerStep ε ν v w b - xHat =
          playerStep ε ν v w b + (x - xHat) by abel]
      exact norm_add_le _ _
    have h4 : Real.sqrt 2 * ε + ν * ε ^ 2 < δ / 2 := by
      have hsq : ε ^ 2 ≤ ε := calc
        ε ^ 2 = ε * ε := sq ε
        _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hε_lt1.le hε0.le
        _ = ε := mul_one ε
      have hmul : ε * (Real.sqrt 2 + ν) < δ / 4 := by
        have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * (Real.sqrt 2 + ν))).mp hε_small
        linarith
      have h5 : Real.sqrt 2 * ε + ν * ε ^ 2 ≤ ε * (Real.sqrt 2 + ν) := by
        have h6 := mul_le_mul_of_nonneg_left hsq hν.le
        linarith
      linarith
    linarith
  · rw [mem_thickening_iff] at hx_th; obtain ⟨y_th, hy_th, hdist_th⟩ := hx_th
    set q := ‖x - xHat‖
    have hq_lo : δ / 2 ≤ q := by simpa [q, dist_eq_norm] using hfar
    have hq_hi : q < δ :=
      (by simpa [q, dist_eq_norm] using hxHat_min y_th hy_th : q ≤ dist x y_th).trans_lt hdist_th
    have hq_pos : 0 < q := lt_of_lt_of_le (by positivity) hq_lo
    obtain ⟨t₀, ht₀_mem, rfl⟩ := hxHat_mem
    have ht₀_int : t₀ ∈ Icc η₀ (1 - η₀) := by
      have hr0 : r ≤ dist x (γ 0) := by
        simpa [mem_union, mem_ball, not_or, not_lt] using (not_or.mp hx_out).1
      have hr1 : r ≤ dist x (γ 1) := by
        simpa [mem_union, mem_ball, not_or, not_lt] using (not_or.mp hx_out).2
      have hxd : dist x (γ t₀) = q := dist_eq_norm x (γ t₀)
      have hdg0 : r - δ < dist (γ t₀) (γ 0) := by
        have := dist_triangle x (γ t₀) (γ 0); linarith
      have hdg1 : r - δ < dist (γ t₀) (γ 1) := by
        have := dist_triangle x (γ t₀) (γ 1); linarith
      refine ⟨?_, ?_⟩ <;> by_contra hbad <;> rw [not_le] at hbad
      · have hd0 : dist t₀ 0 < ηa := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg ht₀_mem.1]
          have hle : η₀ ≤ ηa / 2 := (min_le_left _ _).trans (min_le_left _ _)
          linarith [half_lt_self hηa]
        linarith [ha_bd t₀ ht₀_mem hd0]
      · have hd1 : dist t₀ 1 < ηb := by
          rw [Real.dist_eq, abs_of_nonpos (by linarith [ht₀_mem.2]), neg_sub]
          have hle : η₀ ≤ ηb / 2 := (min_le_left _ _).trans (min_le_right _ _)
          linarith [half_lt_self hηb]
        linarith [hb_bd t₀ ht₀_mem hd1]
    have ht₀_J : t₀ ∈ J :=
      ⟨by dsimp only [aJ]; linarith [ht₀_int.1, hη₀_pos],
       by dsimp only [bJ]; linarith [ht₀_int.2, hη₀_pos]⟩
    set z := γ t₀ + (ν * ‖γ t₀ - x‖)⁻¹ • (γ t₀ - x)
    have hzx : x ≠ z := by
      intro heq
      have hsub : z - x = (1 + (ν * q)⁻¹) • (γ t₀ - x) := by
        simp only [z, q, norm_sub_rev x (γ t₀)]; rw [add_sub_right_comm]; module
      have hne_vec : γ t₀ - x ≠ 0 := by
        intro h0; have : q = 0 := by dsimp only [q]; rw [← norm_sub_rev (γ t₀) x, h0, norm_zero]
        linarith
      have hsc : 1 + (ν * q)⁻¹ ≠ 0 := by positivity
      have : z - x = 0 := by rw [← heq, sub_self]
      rw [hsub, smul_eq_zero] at this; exact hsc (this.resolve_right hne_vec)
    have hw_eq : w = q⁻¹ • (γ t₀ - x) := by
      have hwz := hpaul.2.2.2 hzx
      have hsub : z - x = (1 + (ν * q)⁻¹) • (γ t₀ - x) := by
        simp only [z, q, norm_sub_rev x (γ t₀)]; rw [add_sub_right_comm]; module
      have hpos_sc : 0 < 1 + (ν * q)⁻¹ := by positivity
      rw [hsub, norm_smul, Real.norm_of_nonneg hpos_sc.le, norm_sub_rev (γ t₀) x] at hwz
      rw [hwz, smul_smul]; congr 1
      rw [show ‖x - γ t₀‖ = q from rfl]
      field_simp [hpos_sc.ne', hq_pos.ne']
    have hx_eq : x = γ t₀ - q • w := by
      rw [hw_eq, smul_smul, mul_inv_cancel₀ hq_pos.ne', one_smul]; abel
    have hv0_norm : ‖v 0‖ = 1 := hpaul.1.1 0
    have hvw_orth : ⟪v 0, w⟫ = 0 := hpaul.2.2.1 0
    have hloc_min : IsLocalMin (fun s ↦ ‖x - γ s‖ ^ 2) t₀ := by
      filter_upwards [Icc_mem_nhds (hJ_sub ht₀_J).1 (hJ_sub ht₀_J).2] with s hs
      have h1 := hxHat_min (γ s) ⟨s, hs, rfl⟩
      rw [dist_eq_norm, dist_eq_norm] at h1
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hfermat : ⟪w, deriv γ t₀⟫ = 0 := by
      have hd1 : HasDerivAt (fun s ↦ x - γ s) (-deriv γ t₀) t₀ :=
        ((hasDerivAt_const t₀ x).fun_sub
          ((hcdJ t₀ ht₀_J).differentiableAt (by simp)).hasDerivAt).congr_deriv (by simp)
      have hderiv0 := (hd1.norm_sq).deriv ▸ hloc_min.deriv_eq_zero
      have hinner0 : ⟪x - γ t₀, -deriv γ t₀⟫ = 0 := by linarith
      rw [hx_eq, sub_sub_cancel_left, inner_neg_left, inner_neg_right, neg_neg,
        inner_smul_left] at hinner0
      exact (mul_eq_zero.mp hinner0).resolve_left hq_pos.ne'
    set g' := deriv γ t₀; set g'' := deriv (deriv γ) t₀
    have hg'_pos : 0 < ‖g'‖ := norm_pos_iff.mpr (hneJ t₀ ht₀_J)
    have hvg_orth : ⟪w, ‖g'‖⁻¹ • g'⟫ = 0 := by simp [inner_smul_right, hfermat]
    obtain ⟨htan_eq, htan_sq⟩ := fin2_onb_decomp hv0_norm hpaul.2.1 hvw_orth (‖g'‖⁻¹ • g')
    rw [hvg_orth, zero_smul, add_zero] at htan_eq
    rw [hvg_orth, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hg'_pos.ne', one_pow] at htan_sq
    set s₀ := ⟪v 0, ‖g'‖⁻¹ • g'⟫
    have hs₀_sq : s₀ ^ 2 = 1 := by linarith [show (0 : ℝ) ^ 2 = 0 by norm_num]
    have hg'_eq : g' = (s₀ * ‖g'‖) • v 0 := by
      conv_lhs => rw [← smul_inv_smul₀ hg'_pos.ne' g', htan_eq, smul_smul, mul_comm]
    set α := (1 + ν * q)⁻¹; set σ := signReal (b 0)
    have hα_pos : 0 < α := by positivity
    have hα_le1 : α ≤ 1 := inv_le_one_of_one_le₀ (by linarith [mul_nonneg hν.le hq_pos.le])
    have hσ_sq : σ ^ 2 = 1 := signReal_sq (b 0)
    set Δt := α * σ * s₀ * Real.sqrt 2 * ε / ‖g'‖
    have hdt_abs : |Δt| ≤ Real.sqrt 2 * ε / v_min := by
      have hv_ge : v_min ≤ ‖g'‖ := ht_min ht₀_J
      rw [show Δt = (α * σ * s₀) * (Real.sqrt 2 * ε / ‖g'‖) by ring, abs_mul,
        abs_of_nonneg (a := Real.sqrt 2 * ε / ‖g'‖) (by positivity)]
      have hfac1 : |α * σ * s₀| ≤ 1 := by
        rw [abs_mul, abs_mul, abs_of_pos hα_pos, abs_signReal,
          show |s₀| = 1 from (sq_eq_one_iff.mp hs₀_sq).elim (fun h ↦ by simp [h])
            (fun h ↦ by simp [h])]
        linarith
      calc |α * σ * s₀| * (Real.sqrt 2 * ε / ‖g'‖) ≤ 1 * (Real.sqrt 2 * ε / v_min) :=
            mul_le_mul hfac1 (div_le_div_of_nonneg_left (by positivity) hv_min_pos hv_ge)
              (by positivity) zero_le_one
        _ = _ := one_mul _
    have hdt_lt_min : |Δt| < min (η₀ / 2) η₁ := by
      have h1 : Real.sqrt 2 * ε < v_min * min (η₀ / 2) η₁ := by
        have := (lt_div_iff₀ (by positivity : 0 < Real.sqrt 2)).mp hε_dt; linarith
      exact hdt_abs.trans_lt ((div_lt_iff₀ hv_min_pos).mpr (by linarith))
    have ht1_J : t₀ + Δt ∈ J := by
      have h1 : |Δt| < η₀ / 2 := hdt_lt_min.trans_le (min_le_left _ _)
      rw [abs_lt] at h1
      dsimp only [J, aJ, bJ]
      exact ⟨by linarith [ht₀_int.1], by linarith [ht₀_int.2]⟩
    have htay := c2_curve_taylor_err hcdJ ht₀_J ht1_J hη_err_pos.le fun t ht ↦ by
      have hdt : dist t t₀ < η₁ := by
        rw [Real.dist_eq]
        have h1 : |Δt| < η₁ := hdt_lt_min.trans_le (min_le_right _ _)
        rw [abs_lt] at h1 ⊢
        rcases mem_uIcc.mp ht with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ <;> constructor <;> linarith
      exact (huc_d2 t (uIcc_subset_Icc ht₀_J ht1_J ht) t₀ ht₀_J hdt).le
    set rem := γ (t₀ + Δt) - γ t₀ - (t₀ + Δt - t₀) • g' - ((t₀ + Δt - t₀) ^ 2 / 2) • g''
    have hdt_sq_bd : Δt ^ 2 ≤ 2 * ε ^ 2 / v_min ^ 2 := by
      have h1 : Δt ^ 2 ≤ (Real.sqrt 2 * ε / v_min) ^ 2 := by
        rw [← sq_abs Δt]
        exact pow_le_pow_left₀ (abs_nonneg Δt) hdt_abs 2
      calc Δt ^ 2 ≤ (Real.sqrt 2 * ε / v_min) ^ 2 := h1
        _ = 2 * ε ^ 2 / v_min ^ 2 := by rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two]
    have hrem_bd : ‖rem‖ ≤ (c₁ / (8 * δ)) * ε ^ 2 := by
      have h1 : ‖rem‖ ≤ η_err * Δt ^ 2 := by simpa [rem, add_sub_cancel_left] using htay
      calc ‖rem‖ ≤ η_err * Δt ^ 2 := h1
        _ ≤ η_err * (2 * ε ^ 2 / v_min ^ 2) := mul_le_mul_of_nonneg_left hdt_sq_bd hη_err_pos.le
        _ = (c₁ / (8 * δ)) * ε ^ 2 := by
            simp only [η_err]; field_simp [hv_min_pos.ne', hδ.ne']; ring
    set P := (x + playerStep ε ν v w b) - (γ t₀ + Δt • g' + (Δt ^ 2 / 2) • g'')
    have hdiff_id : (x + playerStep ε ν v w b) - γ (t₀ + Δt) = P - rem := by
      simp only [P, rem, add_sub_cancel_left]; abel
    have hP_id : P = (Real.sqrt 2 * ε * σ * (1 - α)) • v 0 + (ν * ε ^ 2 - q) • w -
        (Δt ^ 2 / 2) • g'' := by
      dsimp only [P]
      rw [playerStep_def, Fin.sum_univ_one, hx_eq, hg'_eq]
      have hsc : Δt * (s₀ * ‖g'‖) = α * (Real.sqrt 2 * ε * σ) := by
        dsimp only [Δt]
        calc (α * σ * s₀ * Real.sqrt 2 * ε / ‖g'‖) * (s₀ * ‖g'‖)
            = α * (Real.sqrt 2 * ε * σ) * (s₀ ^ 2) * (‖g'‖ / ‖g'‖) := by ring
          _ = α * (Real.sqrt 2 * ε * σ) * 1 * 1 := by rw [hs₀_sq, div_self hg'_pos.ne']
          _ = α * (Real.sqrt 2 * ε * σ) := by ring
      have hdtv : Δt • (s₀ * ‖g'‖) • v 0 = (α * (Real.sqrt 2 * ε * σ)) • v 0 := by
        rw [smul_smul, hsc]
      rw [hdtv, show signReal (b 0) = σ from rfl, smul_smul]
      module
    have hPv : ⟪v 0, P⟫ = Real.sqrt 2 * ε * σ * (1 - α) - (Δt ^ 2 / 2) * ⟪v 0, g''⟫ := by
      rw [hP_id, inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right,
        inner_smul_right, real_inner_self_eq_norm_sq, hv0_norm, one_pow, mul_one, hvw_orth,
        mul_zero, add_zero]
    have hPw : ⟪w, P⟫ = -(q - ν * ε ^ 2 + (Δt ^ 2 / 2) * ⟪w, g''⟫) := by
      rw [hP_id, inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right,
        inner_smul_right, real_inner_comm (v 0) w, hvw_orth, mul_zero, zero_add,
        real_inner_self_eq_norm_sq, hpaul.2.1, one_pow, mul_one]
      ring
    have hP_sq := (fin2_onb_decomp hv0_norm hpaul.2.1 hvw_orth P).2
    have hcurv : |⟪w, g''⟫| ≤ ν * ‖g'‖ ^ 2 :=
      c2_curve_normal_accel_le (hcdJ t₀ ht₀_J) (hneJ t₀ ht₀_J)
        (hγ.2.2 t₀ (hJ_sub ht₀_J)) hpaul.2.1 hfermat
    have hdt2_id : Δt ^ 2 / 2 = α ^ 2 * ε ^ 2 / ‖g'‖ ^ 2 := by
      have hnum : (α * σ * s₀ * Real.sqrt 2 * ε) ^ 2 = 2 * α ^ 2 * ε ^ 2 := by
        calc (α * σ * s₀ * Real.sqrt 2 * ε) ^ 2
            = α ^ 2 * σ ^ 2 * s₀ ^ 2 * (Real.sqrt 2) ^ 2 * ε ^ 2 := by ring
          _ = α ^ 2 * 1 * 1 * 2 * ε ^ 2 := by rw [hσ_sq, hs₀_sq, Real.sq_sqrt zero_le_two]
          _ = 2 * α ^ 2 * ε ^ 2 := by ring
      dsimp only [Δt]
      rw [div_pow, hnum]
      field_simp [hg'_pos.ne']
    set A₁ := Real.sqrt 2 * ε * σ * (1 - α)
    set B₁ := -(Δt ^ 2 / 2) * ⟪v 0, g''⟫
    set B₂ := -ν * ε ^ 2 + (Δt ^ 2 / 2) * ⟪w, g''⟫
    have hPv_eq : ⟪v 0, P⟫ = A₁ + B₁ := by simp only [hPv, A₁, B₁]; ring
    have hPw_eq : ⟪w, P⟫ = -(q + B₂) := by simp only [hPw, B₂]; ring
    have hlead : A₁ ^ 2 + 2 * q * B₂ ≤ -(c₁ * ε ^ 2) := by
      have hA1 : A₁ ^ 2 = 2 * (1 - α) ^ 2 * ε ^ 2 := by
        simp only [A₁]
        calc (Real.sqrt 2 * ε * σ * (1 - α)) ^ 2
            = (Real.sqrt 2) ^ 2 * σ ^ 2 * (1 - α) ^ 2 * ε ^ 2 := by ring
          _ = 2 * 1 * (1 - α) ^ 2 * ε ^ 2 := by rw [Real.sq_sqrt zero_le_two, hσ_sq]
          _ = 2 * (1 - α) ^ 2 * ε ^ 2 := by ring
      have hwg_le : (Δt ^ 2 / 2) * ⟪w, g''⟫ ≤ α ^ 2 * ε ^ 2 * ν := by
        calc (Δt ^ 2 / 2) * ⟪w, g''⟫ ≤ (Δt ^ 2 / 2) * (ν * ‖g'‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) hcurv) (by positivity)
          _ = α ^ 2 * ε ^ 2 * ν := by rw [hdt2_id]; field_simp [hg'_pos.ne']
      have hcoef_id : 2 * (1 - α) ^ 2 - 2 * q * ν * (1 - α ^ 2) =
          -(2 * ν ^ 2 * q ^ 2 / (1 + ν * q)) := by
        simp only [α]; field_simp [show (1 + ν * q) ≠ 0 by positivity]; ring
      have hc1_le : c₁ ≤ 2 * ν ^ 2 * q ^ 2 / (1 + ν * q) := by
        dsimp only [c₁]
        have hq_pos0 : 0 < 1 + ν * q := by linarith [mul_pos hν hq_pos]
        have hδ_pos0 : 0 < 1 + ν * δ := by linarith [mul_pos hν hδ]
        rw [div_le_div_iff₀ hδ_pos0 hq_pos0]
        have hq2 : (δ / 2) ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ (by positivity) hq_lo 2
        have h1q : 1 + ν * q ≤ 1 + ν * δ := by linarith [mul_le_mul_of_nonneg_left hq_hi.le hν.le]
        have hnum_le : 2 * ν ^ 2 * (δ / 2) ^ 2 ≤ 2 * ν ^ 2 * q ^ 2 :=
          mul_le_mul_of_nonneg_left hq2 (by positivity)
        exact mul_le_mul hnum_le h1q hq_pos0.le (by positivity)
      have hB2_le : B₂ ≤ -ν * ε ^ 2 + α ^ 2 * ε ^ 2 * ν := by
        dsimp only [B₂]; linarith
      have hqB2_le : 2 * q * B₂ ≤ 2 * q * (-ν * ε ^ 2 + α ^ 2 * ε ^ 2 * ν) :=
        mul_le_mul_of_nonneg_left hB2_le (by positivity)
      calc A₁ ^ 2 + 2 * q * B₂
          ≤ 2 * (1 - α) ^ 2 * ε ^ 2 + 2 * q * (-ν * ε ^ 2 + α ^ 2 * ε ^ 2 * ν) := by
            linarith [hA1, hqB2_le]
        _ = (2 * (1 - α) ^ 2 - 2 * q * ν * (1 - α ^ 2)) * ε ^ 2 := by ring
        _ = -(2 * ν ^ 2 * q ^ 2 / (1 + ν * q)) * ε ^ 2 := by rw [hcoef_id]
        _ ≤ -(c₁ * ε ^ 2) := by
            rw [show -(c₁ * ε ^ 2) = (-c₁) * ε ^ 2 by ring]
            exact mul_le_mul_of_nonneg_right (neg_le_neg hc1_le) (sq_nonneg ε)
    have hdt2_le : Δt ^ 2 / 2 ≤ ε ^ 2 / v_min ^ 2 := by
      have hv_ge : v_min ^ 2 ≤ ‖g'‖ ^ 2 := pow_le_pow_left₀ hv_min_pos.le (ht_min ht₀_J) 2
      have hα2 : α ^ 2 ≤ 1 := by
        calc α ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ hα_pos.le hα_le1 2
          _ = 1 := one_pow 2
      rw [hdt2_id]
      calc α ^ 2 * ε ^ 2 / ‖g'‖ ^ 2
          ≤ (1 * ε ^ 2) / v_min ^ 2 :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hα2 (sq_nonneg ε))
              (sq_pos_of_pos hv_min_pos) hv_ge
        _ = ε ^ 2 / v_min ^ 2 := by ring
    have hg2_bd : ‖g''‖ ≤ M₂ := ht_max ht₀_J
    have hB1_abs : |B₁| ≤ (M₂ / v_min ^ 2) * ε ^ 2 := by
      simp only [B₁, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ Δt ^ 2 / 2)]
      have h1 : |⟪v 0, g''⟫| ≤ M₂ := by
        simpa [hv0_norm] using (abs_real_inner_le_norm (v 0) g'').trans
          (mul_le_mul_of_nonneg_left hg2_bd (norm_nonneg _))
      calc (Δt ^ 2 / 2) * |⟪v 0, g''⟫| ≤ (ε ^ 2 / v_min ^ 2) * M₂ :=
            mul_le_mul hdt2_le h1 (abs_nonneg _) (by positivity)
        _ = (M₂ / v_min ^ 2) * ε ^ 2 := by ring
    have hB2_abs : |B₂| ≤ (ν + M₂ / v_min ^ 2) * ε ^ 2 := by
      simp only [B₂]
      have h1 : |⟪w, g''⟫| ≤ M₂ := by
        simpa [hpaul.2.1] using (abs_real_inner_le_norm w g'').trans
          (mul_le_mul_of_nonneg_left hg2_bd (norm_nonneg _))
      calc |-ν * ε ^ 2 + (Δt ^ 2 / 2) * ⟪w, g''⟫|
          ≤ |-ν * ε ^ 2| + |(Δt ^ 2 / 2) * ⟪w, g''⟫| := abs_add_le _ _
        _ = ν * ε ^ 2 + (Δt ^ 2 / 2) * |⟪w, g''⟫| := by
            rw [abs_mul, abs_neg, abs_of_nonneg hν.le, abs_of_nonneg (sq_nonneg ε),
              abs_mul, abs_of_nonneg (by positivity : 0 ≤ Δt ^ 2 / 2)]
        _ ≤ ν * ε ^ 2 + (ε ^ 2 / v_min ^ 2) * M₂ := by gcongr
        _ = (ν + M₂ / v_min ^ 2) * ε ^ 2 := by ring
    have hA1_abs : |A₁| ≤ Real.sqrt 2 * ε := by
      simp only [A₁, σ, abs_mul, abs_signReal, abs_of_nonneg (Real.sqrt_nonneg 2),
        abs_of_pos hε0, mul_one]
      have h1 : |1 - α| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      calc Real.sqrt 2 * ε * |1 - α| ≤ Real.sqrt 2 * ε * 1 :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := mul_one _
    have htail : 2 * A₁ * B₁ + B₁ ^ 2 + B₂ ^ 2 ≤ (c₁ / 2) * ε ^ 2 := by
      have ht1 : 2 * A₁ * B₁ ≤ 2 * Real.sqrt 2 * (M₂ / v_min ^ 2) * ε ^ 3 := by
        calc 2 * A₁ * B₁ ≤ 2 * |A₁| * |B₁| := by
              have h1 := le_abs_self (A₁ * B₁)
              rw [abs_mul] at h1
              linarith
          _ ≤ 2 * (Real.sqrt 2 * ε) * ((M₂ / v_min ^ 2) * ε ^ 2) := by gcongr
          _ = 2 * Real.sqrt 2 * (M₂ / v_min ^ 2) * ε ^ 3 := by ring
      have ht2 : B₁ ^ 2 ≤ (M₂ / v_min ^ 2) ^ 2 * ε ^ 4 := by
        calc B₁ ^ 2 = |B₁| ^ 2 := (sq_abs B₁).symm
          _ ≤ ((M₂ / v_min ^ 2) * ε ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg B₁) hB1_abs 2
          _ = (M₂ / v_min ^ 2) ^ 2 * ε ^ 4 := by ring
      have ht3 : B₂ ^ 2 ≤ (ν + M₂ / v_min ^ 2) ^ 2 * ε ^ 4 := by
        calc B₂ ^ 2 = |B₂| ^ 2 := (sq_abs B₂).symm
          _ ≤ ((ν + M₂ / v_min ^ 2) * ε ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg B₂) hB2_abs 2
          _ = (ν + M₂ / v_min ^ 2) ^ 2 * ε ^ 4 := by ring
      have hε43 : ε ^ 4 ≤ ε ^ 3 := by
        calc ε ^ 4 = ε * ε ^ 3 := by ring
          _ ≤ 1 * ε ^ 3 := mul_le_mul_of_nonneg_right hε_lt1.le (by positivity)
          _ = ε ^ 3 := one_mul _
      have ht2' : B₁ ^ 2 ≤ (M₂ / v_min ^ 2) ^ 2 * ε ^ 3 :=
        ht2.trans (mul_le_mul_of_nonneg_left hε43 (sq_nonneg _))
      have ht3' : B₂ ^ 2 ≤ (ν + M₂ / v_min ^ 2) ^ 2 * ε ^ 3 :=
        ht3.trans (mul_le_mul_of_nonneg_left hε43 (sq_nonneg _))
      have hB_lt : ε * B < c₁ / 2 := by
        have h1 : ε * (B + 1) < c₁ / 2 := by
          have h2 := (lt_div_iff₀ (by positivity : 0 < 2 * (B + 1))).mp hε_B
          linarith
        have hle : ε * B ≤ ε * (B + 1) := mul_le_mul_of_nonneg_left (by linarith) hε0.le
        linarith
      calc 2 * A₁ * B₁ + B₁ ^ 2 + B₂ ^ 2
          ≤ 2 * Real.sqrt 2 * (M₂ / v_min ^ 2) * ε ^ 3 + (M₂ / v_min ^ 2) ^ 2 * ε ^ 3 +
              (ν + M₂ / v_min ^ 2) ^ 2 * ε ^ 3 := by linarith [ht1, ht2', ht3']
        _ = (ε * B) * ε ^ 2 := by simp only [B]; ring
        _ ≤ (c₁ / 2) * ε ^ 2 := mul_le_mul_of_nonneg_right hB_lt.le (sq_nonneg ε)
    have hP_sq_bd : ‖P‖ ^ 2 ≤ q ^ 2 - (c₁ / 2) * ε ^ 2 := by
      have hid : (A₁ + B₁) ^ 2 + (-(q + B₂)) ^ 2 =
          q ^ 2 + (A₁ ^ 2 + 2 * q * B₂) + (2 * A₁ * B₁ + B₁ ^ 2 + B₂ ^ 2) := by ring
      rw [hP_sq, hPv_eq, hPw_eq, hid]
      linarith [hlead, htail]
    have hP_lt_q : ‖P‖ < q := by
      have hsq_lt : ‖P‖ ^ 2 < q ^ 2 := by linarith [mul_pos (half_pos hc₁_pos) (sq_pos_of_pos hε0)]
      exact (sq_lt_sq₀ (norm_nonneg P) hq_pos.le).mp hsq_lt
    have hP_lin : ‖P‖ ≤ q - (c₁ / (4 * δ)) * ε ^ 2 := by
      have hqp_pos : 0 ≤ q - ‖P‖ := sub_nonneg.mpr hP_lt_q.le
      have h2 : (c₁ / 2) * ε ^ 2 ≤ (q - ‖P‖) * (2 * δ) := by
        calc (c₁ / 2) * ε ^ 2 ≤ q ^ 2 - ‖P‖ ^ 2 := by linarith
          _ = (q - ‖P‖) * (q + ‖P‖) := by ring
          _ ≤ (q - ‖P‖) * (2 * δ) := mul_le_mul_of_nonneg_left (by linarith) hqp_pos
      have h_eq : (c₁ / (4 * δ)) * ε ^ 2 * (2 * δ) = (c₁ / 2) * ε ^ 2 := by
        field_simp [hδ.ne']; ring
      have hmul : (c₁ / (4 * δ)) * ε ^ 2 * (2 * δ) ≤ (q - ‖P‖) * (2 * δ) := by linarith
      have hdiff := le_of_mul_le_mul_right hmul (by positivity : 0 < 2 * δ)
      linarith
    rw [mem_thickening_iff]
    refine ⟨γ (t₀ + Δt), ⟨t₀ + Δt, ⟨(hJ_sub ht1_J).1.le, (hJ_sub ht1_J).2.le⟩, rfl⟩, ?_⟩
    have htri : dist (x + playerStep ε ν v w b) (γ (t₀ + Δt)) ≤ ‖P‖ + ‖rem‖ := by
      rw [dist_eq_norm, hdiff_id]
      calc ‖P - rem‖ = ‖P + (-rem)‖ := by rw [sub_eq_add_neg]
        _ ≤ ‖P‖ + ‖-rem‖ := norm_add_le _ _
        _ = ‖P‖ + ‖rem‖ := by rw [norm_neg]
    have h_half : (c₁ / (4 * δ)) * ε ^ 2 = 2 * ((c₁ / (8 * δ)) * ε ^ 2) := by ring
    have hgap_pos : 0 < (c₁ / (8 * δ)) * ε ^ 2 := by positivity
    linarith

end Papers.arxiv_2403_00358
