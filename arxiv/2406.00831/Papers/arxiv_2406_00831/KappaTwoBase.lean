module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayar Karmakar, Moumanti Podder, Souvik
   Roy, Soumyarup Sadhukhan, "Percolation games on rooted, edge-weighted random trees",
   arXiv:2406.00831, https://arxiv.org/abs/2406.00831v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00831.DrawZeroDichotomy
public import Papers.arxiv_2406_00831.FixedPointThm1

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Scalar Fixed-Point Theory for $\kappa = 2$ and Two-Point Offspring Measures

This module develops the one-dimensional fixed-point characterization for $\kappa = 2$,
constructs the counterexample and sharp repair for `Lemma~\ref{lem:max_derivative_leq_1}`,
and defines the two-point offspring measure `twoPointOffspringMeasure` on `{0, d}` along with
its PGF and derivative API.

## Main declarations

- `Papers.arxiv_2406_00831.gKappa2`, `Papers.arxiv_2406_00831.hKappa2`,
  `Papers.arxiv_2406_00831.drawProb_kappa2_eq_zero_iff_unique_fixed_point`
- `Papers.arxiv_2406_00831.lem_max_derivative_leq_1_counterexample`,
  `Papers.arxiv_2406_00831.lem_max_derivative_leq_1_repaired`
- `Papers.arxiv_2406_00831.drawProb_kappa2_eq_zero_of_deriv_le_one`,
  `Papers.arxiv_2406_00831.drawProb_kappa2_ne_zero_of_point`
- `Papers.arxiv_2406_00831.twoPointOffspringMeasure`,
  `Papers.arxiv_2406_00831.pgf_twoPointOffspringMeasure`,
  `Papers.arxiv_2406_00831.hasDerivAt_pgf_twoPointOffspringMeasure`

## Source correspondence

- `arXiv:2406.00831v1` §6.6 (`\eqref{g_h_defn_kappa=2}`, `Lemma~\ref{lem:max_derivative_leq_1}`,
  §6.6.4).

## Formalization Notes

See `README.md#formalization-notes` regarding `Lemma~\ref{lem:max_derivative_leq_1}` at
$(p_{-1}, p_0, p_1) = (0, 1, 0)$ and $\chi = \delta_1$ (`lem_max_derivative_leq_1_counterexample`).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory NNReal Topology

namespace Papers.arxiv_2406_00831

/-! ### 1. Scalar fixed-point operators for `κ = 2` -/

section ScalarKappa2

/-- Half-step scalar map $g(x) = 1 - p_1 - p_0 G(x)$ for $\kappa = 2$
(`\eqref{g_h_defn_kappa=2}`). -/
def gKappa2 (χ : Measure ℕ) (p0 p1 x : ℝ) : ℝ :=
  1 - p1 - p0 * TauCeti.Probability.pgf id χ x

/-- Definitional unfolding of `gKappa2`. -/
theorem gKappa2_def (χ : Measure ℕ) (p0 p1 : ℝ) :
    gKappa2 χ p0 p1 = fun x ↦ 1 - p1 - p0 * TauCeti.Probability.pgf id χ x := rfl

/-- Pointwise evaluation of `gKappa2`. -/
@[simp, grind =]
theorem gKappa2_apply (χ : Measure ℕ) (p0 p1 x : ℝ) :
    gKappa2 χ p0 p1 x = 1 - p1 - p0 * TauCeti.Probability.pgf id χ x := rfl

/-- Fixed-point scalar map $h(x) = g(g(x))$ for $\kappa = 2$ (`\eqref{g_h_defn_kappa=2}`). -/
def hKappa2 (χ : Measure ℕ) (p0 p1 x : ℝ) : ℝ :=
  gKappa2 χ p0 p1 (gKappa2 χ p0 p1 x)

/-- Definitional unfolding of `hKappa2`. -/
theorem hKappa2_def (χ : Measure ℕ) (p0 p1 : ℝ) :
    hKappa2 χ p0 p1 = fun x ↦ gKappa2 χ p0 p1 (gKappa2 χ p0 p1 x) := rfl

/-- Pointwise evaluation of `hKappa2`. -/
@[simp, grind =]
theorem hKappa2_apply (χ : Measure ℕ) (p0 p1 x : ℝ) :
    hKappa2 χ p0 p1 x = gKappa2 χ p0 p1 (gKappa2 χ p0 p1 x) := rfl

/-- `gKappa2` is continuous on `[0, 1]`. -/
theorem continuousOn_gKappa2_Icc (χ : Measure ℕ) [IsProbabilityMeasure χ] (p0 p1 : ℝ) :
    ContinuousOn (gKappa2 χ p0 p1) (Icc (0 : ℝ) 1) := by
  have hsub : Icc (0 : ℝ) 1 ⊆ Icc (-1 : ℝ) 1 := fun _ hx ↦ ⟨by linarith [hx.1], hx.2⟩
  exact continuousOn_const.sub (continuousOn_const.mul ((continuousOn_pgf_Icc χ).mono hsub))

private lemma matH_kappa2_entry (χ : Measure ℕ) {pm1 p0 p1 : ℝ} (hsum : pm1 + p0 + p1 = 1)
    (X : Matrix (Fin 1) (Fin 1) ℝ) :
    matH χ pm1 p0 p1 (κ := 2) X 0 0 =
      TauCeti.Probability.pgf id χ
        (1 - p1 - p0 * TauCeti.Probability.pgf id χ (1 - p1 - p0 * X 0 0)) := by
  have hg : ∀ Y : Matrix (Fin 1) (Fin 1) ℝ,
      matG χ pm1 p0 p1 (κ := 2) Y 0 0 =
        TauCeti.Probability.pgf id χ (1 - p1 - p0 * Y 0 0) := by
    intro Y
    rw [matG_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
      vecE1_apply, vecOne_apply, Matrix.mul_apply, Fin.sum_univ_one]
    simp only [Fin.val_zero, ↓reduceIte, mul_one, matP_apply, Matrix.sub_apply, matJ_apply,
      Matrix.transpose_apply, show (0 : ℕ) ≠ 0 + 1 by omega]
    congr 1; linarith
  rw [matH_apply, hg, hg]

/-- `gKappa2` is antitone on `[0, 1]`. -/
theorem gKappa2_antitoneOn (χ : Measure ℕ) [IsProbabilityMeasure χ] {p0 : ℝ} (hp0 : 0 ≤ p0)
    (p1 : ℝ) : AntitoneOn (gKappa2 χ p0 p1) (Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  have hG := monotoneOn_pgf_Icc χ hx hy hxy
  simp only [gKappa2_apply]
  nlinarith

section BasicProps

variable (χ : Measure ℕ) [IsProbabilityMeasure χ] {pm1 p0 p1 : ℝ}
  (hpm1 : 0 ≤ pm1) (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hsum : pm1 + p0 + p1 = 1)

include hpm1 hp0 hp1 hsum

/-- `gKappa2` maps `[0, 1]` into `[0, 1]`. -/
theorem gKappa2_mapsTo : MapsTo (gKappa2 χ p0 p1) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := by
  intro x hx
  have hG := mapsTo_pgf_Icc χ hx
  rw [gKappa2_apply, Set.mem_Icc]
  constructor <;> nlinarith [hG.1, hG.2]

/-- `hKappa2` maps `[0, 1]` into `[0, 1]`. -/
theorem hKappa2_mapsTo : MapsTo (hKappa2 χ p0 p1) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) :=
  fun _ hx ↦ gKappa2_mapsTo χ hpm1 hp0 hp1 hsum (gKappa2_mapsTo χ hpm1 hp0 hp1 hsum hx)

/-- `hKappa2` is monotone on `[0, 1]`. -/
theorem hKappa2_monotoneOn : MonotoneOn (hKappa2 χ p0 p1) (Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  exact gKappa2_antitoneOn χ hp0 p1
    (gKappa2_mapsTo χ hpm1 hp0 hp1 hsum hy) (gKappa2_mapsTo χ hpm1 hp0 hp1 hsum hx)
    (gKappa2_antitoneOn χ hp0 p1 hx hy hxy)

/-- `hKappa2` is continuous on `[0, 1]`. -/
theorem continuousOn_hKappa2_Icc : ContinuousOn (hKappa2 χ p0 p1) (Icc (0 : ℝ) 1) :=
  (continuousOn_gKappa2_Icc χ p0 p1).comp (continuousOn_gKappa2_Icc χ p0 p1)
    (gKappa2_mapsTo χ hpm1 hp0 hp1 hsum)

/-- `gKappa2` always has a unique fixed point in `[0, 1]`. -/
theorem exists_unique_fixed_point_gKappa2 :
    ∃! x ∈ Icc (0 : ℝ) 1, gKappa2 χ p0 p1 x = x := by
  let ψ : ℝ → ℝ := fun x ↦ gKappa2 χ p0 p1 x - x
  have hcont : ContinuousOn ψ (Icc (0 : ℝ) 1) :=
    (continuousOn_gKappa2_Icc χ p0 p1).sub continuousOn_id
  have h0 : 0 ≤ ψ 0 := by
    have hm := (gKappa2_mapsTo χ hpm1 hp0 hp1 hsum ⟨le_rfl, zero_le_one⟩).1
    change 0 ≤ gKappa2 χ p0 p1 0 - 0; linarith
  have h1 : ψ 1 ≤ 0 := by
    have hm := (gKappa2_mapsTo χ hpm1 hp0 hp1 hsum ⟨zero_le_one, le_rfl⟩).2
    change gKappa2 χ p0 p1 1 - 1 ≤ 0; linarith
  obtain ⟨α, hαmem, hαeq⟩ := intermediate_value_Icc' zero_le_one hcont ⟨h1, h0⟩
  have hαfix : gKappa2 χ p0 p1 α = α := sub_eq_zero.mp hαeq
  refine ⟨α, ⟨hαmem, hαfix⟩, fun x ⟨hxmem, hxfix⟩ ↦ ?_⟩
  rcases lt_trichotomy x α with hlt | rfl | hgt
  · have hanti := gKappa2_antitoneOn χ hp0 p1 hxmem hαmem hlt.le
    linarith
  · rfl
  · have hanti := gKappa2_antitoneOn χ hp0 p1 hαmem hxmem hgt.le
    linarith

/-- For $\kappa = 2$, $d_{1,1} = 0$ if and only if $h$ has a unique fixed point in $[0, 1]$. -/
theorem drawProb_kappa2_eq_zero_iff_unique_fixed_point :
    drawProb χ pm1 p0 p1 2 1 1 = 0 ↔
      ∃! x ∈ Icc (0 : ℝ) 1, hKappa2 χ p0 p1 x = x := by
  have hthm1 := (thm_1 χ hpm1 hp0 hp1 hsum 2).2.2.1
  have hdraw_iff :
      (∀ i j, 1 ≤ i → i < 2 → 1 ≤ j → j < 2 → drawProb χ pm1 p0 p1 2 i j = 0) ↔
        drawProb χ pm1 p0 p1 2 1 1 = 0 :=
    ⟨fun h ↦ h 1 1 le_rfl (by omega) le_rfl (by omega),
      fun h i j hi0 hi2 hj0 hj2 ↦ by
        have : i = 1 := by omega
        have : j = 1 := by omega
        subst_vars; exact h⟩
  rw [← hdraw_iff, hthm1]
  let φ : ℝ → ℝ := fun y ↦ 1 - p1 - p0 * y
  have hφ_mem : ∀ {y}, y ∈ Icc (0 : ℝ) 1 → φ y ∈ Icc (0 : ℝ) 1 := fun hy ↦ by
    dsimp [φ]; constructor <;> nlinarith [hy.1, hy.2]
  constructor
  · rintro ⟨Y, ⟨hYS, hYfix⟩, hYuniq⟩
    have hy0 : Y 0 0 ∈ Icc (0 : ℝ) 1 := hYS 0 0
    have hy_fix :
        TauCeti.Probability.pgf id χ
          (1 - p1 - p0 * TauCeti.Probability.pgf id χ (1 - p1 - p0 * Y 0 0)) = Y 0 0 := by
      have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) hYfix
      rwa [matH_kappa2_entry χ hsum] at h00
    refine ⟨φ (Y 0 0), ⟨hφ_mem hy0, ?_⟩, fun x ⟨hxmem, hxfix⟩ ↦ ?_⟩
    · simp only [hKappa2_apply, gKappa2_apply, φ] at hy_fix ⊢
      rw [hy_fix]
    · let X : Matrix (Fin 1) (Fin 1) ℝ :=
        Matrix.of fun _ _ ↦ TauCeti.Probability.pgf id χ (gKappa2 χ p0 p1 x)
      have hXS : X ∈ matS 2 := fun _ _ ↦
        mapsTo_pgf_Icc χ (gKappa2_mapsTo χ hpm1 hp0 hp1 hsum hxmem)
      have hXfix : matH χ pm1 p0 p1 (κ := 2) X = X := by
        ext a b
        have ha : a = 0 := Fin.eq_zero a
        have hb : b = 0 := Fin.eq_zero b
        subst ha; subst hb
        rw [matH_kappa2_entry χ hsum]
        have hx_eq : 1 - p1 - p0 * X 0 0 = x := by
          simpa [X, hKappa2_apply, gKappa2_apply] using hxfix
        rw [hx_eq]
        simp only [X, Matrix.of_apply, gKappa2_apply]
      have hXY := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) (hYuniq X ⟨hXS, hXfix⟩)
      have hx_eq : φ (X 0 0) = x := by
        simpa [X, φ, hKappa2_apply, gKappa2_apply] using hxfix
      rw [← hx_eq, hXY]
  · rintro ⟨x₀, ⟨hx₀mem, hx₀fix⟩, hx₀uniq⟩
    let Y : Matrix (Fin 1) (Fin 1) ℝ :=
      Matrix.of fun _ _ ↦ TauCeti.Probability.pgf id χ (gKappa2 χ p0 p1 x₀)
    have hYS : Y ∈ matS 2 := fun _ _ ↦
      mapsTo_pgf_Icc χ (gKappa2_mapsTo χ hpm1 hp0 hp1 hsum hx₀mem)
    have hYfix : matH χ pm1 p0 p1 (κ := 2) Y = Y := by
      ext a b
      have ha : a = 0 := Fin.eq_zero a
      have hb : b = 0 := Fin.eq_zero b
      subst ha; subst hb
      rw [matH_kappa2_entry χ hsum]
      have hx_eq : 1 - p1 - p0 * Y 0 0 = x₀ := by
        simpa [Y, hKappa2_apply, gKappa2_apply] using hx₀fix
      rw [hx_eq]
      simp only [Y, Matrix.of_apply, gKappa2_apply]
    refine ⟨Y, ⟨hYS, hYfix⟩, fun X ⟨hXS, hXfix⟩ ↦ ?_⟩
    have hX0_mem : X 0 0 ∈ Icc (0 : ℝ) 1 := hXS 0 0
    have hX0_fix :
        TauCeti.Probability.pgf id χ
          (1 - p1 - p0 * TauCeti.Probability.pgf id χ (1 - p1 - p0 * X 0 0)) = X 0 0 := by
      have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) hXfix
      rwa [matH_kappa2_entry χ hsum] at h00
    have hφX_fix : hKappa2 χ p0 p1 (φ (X 0 0)) = φ (X 0 0) := by
      simp only [hKappa2_apply, gKappa2_apply, φ] at hX0_fix ⊢
      rw [hX0_fix]
    have hφX_eq : φ (X 0 0) = x₀ := hx₀uniq (φ (X 0 0)) ⟨hφ_mem hX0_mem, hφX_fix⟩
    have hX0_eq : X 0 0 = Y 0 0 := by
      calc X 0 0 = TauCeti.Probability.pgf id χ (gKappa2 χ p0 p1 (φ (X 0 0))) := by
            simpa [φ, gKappa2_apply] using hX0_fix.symm
        _ = TauCeti.Probability.pgf id χ (gKappa2 χ p0 p1 x₀) := by rw [hφX_eq]
        _ = Y 0 0 := rfl
    ext a b
    have ha : a = 0 := Fin.eq_zero a
    have hb : b = 0 := Fin.eq_zero b
    subst ha; subst hb; exact hX0_eq

end BasicProps

end ScalarKappa2

/-! ### 2. Counterexample and sharp repair for `Lemma~\ref{lem:max_derivative_leq_1}` -/

section MaxDerivativeLemma

/-- Counterexample to the unamended `Lemma~\ref{lem:max_derivative_leq_1}`: for
$\chi = \delta_1$ and $(p_{-1}, p_0, p_1) = (0, 1, 0)$, we have $\chi(\{0\}) = 0 < 1$,
strict monotonicity of $G$ on $[0, 1]$, and $h'(x) = 1 \le 1$ everywhere on $[0, 1]$, yet
$h(x) = x$ for all $x \in [0, 1]$, $h$ has infinitely many fixed points in $[0, 1]$, and
$d_{1,1} = 1 \ne 0$. -/
theorem lem_max_derivative_leq_1_counterexample :
    let χ : Measure ℕ := Measure.dirac 1
    χ.real {0} < 1 ∧
      StrictMonoOn (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, deriv (hKappa2 χ 1 0) x ≤ 1) ∧
      hKappa2 χ 1 0 0 = 0 ∧
      hKappa2 χ 1 0 1 = 1 ∧
      ¬ (∃! x ∈ Icc (0 : ℝ) 1, hKappa2 χ 1 0 x = x) ∧
      drawProb χ 0 1 0 2 1 1 = 1 ∧
      drawProb χ 0 1 0 2 1 1 ≠ 0 := by
  intro χ
  have hpgf : ∀ x : ℝ, TauCeti.Probability.pgf id χ x = x := fun x ↦ by
    rw [TauCeti.Probability.pgf_def, integral_dirac]
    simp
  have h_id : hKappa2 χ 1 0 = id := by
    ext x
    simp [hKappa2_apply, gKappa2_apply, hpgf]
  have hχ0 : χ.real {0} = 0 := by
    have h0 : χ ({0} : Set ℕ) = 0 := by
      rw [Measure.dirac_apply' _ (measurableSet_singleton 0)]; simp
    simp [Measure.real, h0]
  have hsm : StrictMonoOn (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1) := by
    intro x _ y _ hxy; simpa [hpgf] using hxy
  have hderiv : ∀ x ∈ Icc (0 : ℝ) 1, deriv (hKappa2 χ 1 0) x ≤ 1 := fun x _ ↦ by
    rw [h_id, deriv_id]
  have hnotuniq : ¬ (∃! x ∈ Icc (0 : ℝ) 1, hKappa2 χ 1 0 x = x) := by
    rintro ⟨x, _, hxuniq⟩
    have h01 : (0 : ℝ) = 1 :=
      (hxuniq 0 ⟨⟨le_rfl, zero_le_one⟩, by rw [h_id]; rfl⟩).trans
        (hxuniq 1 ⟨⟨zero_le_one, le_rfl⟩, by rw [h_id]; rfl⟩).symm
    norm_num at h01
  have hfin : ∀ n : ℕ,
      winFinProb χ 0 1 0 2 n 1 1 = 0 ∧ lossFinProb χ 0 1 0 2 n 1 1 = 0 := by
    intro n; induction n with
    | zero =>
      exact ⟨winFinProb_zero χ (by omega) (by omega) (by omega) (by omega),
        lossFinProb_zero χ (by omega) (by omega) (by omega) (by omega)⟩
    | succ m ih =>
      have hsum010 : (0 : ℝ) + 1 + 0 = 1 := by norm_num
      have hw : winFinProb χ 0 1 0 2 (m + 1) 1 1 = 0 := by
        rw [winFinProb_succ χ le_rfl zero_le_one le_rfl hsum010
          (by omega) (by omega) (by omega) (by omega), hpgf, ih.2]
        ring
      have hl : lossFinProb χ 0 1 0 2 (m + 1) 1 1 = 0 := by
        rw [lossFinProb_succ χ le_rfl zero_le_one le_rfl hsum010
          (by omega) (by omega) (by omega) (by omega), hpgf, ih.1]
        ring
      exact ⟨hw, hl⟩
  have hw0 : winProb χ 0 1 0 2 1 1 = 0 :=
    tendsto_nhds_unique (tendsto_winFinProb_winProb χ le_rfl zero_le_one le_rfl
      (by norm_num) 2 1 1) (by simp_rw [(hfin _).1]; exact tendsto_const_nhds)
  have hl0 : lossProb χ 0 1 0 2 1 1 = 0 :=
    tendsto_nhds_unique (tendsto_lossFinProb_lossProb χ le_rfl zero_le_one le_rfl
      (by norm_num) 2 1 1) (by simp_rw [(hfin _).2]; exact tendsto_const_nhds)
  have hd1 : drawProb χ 0 1 0 2 1 1 = 1 := by
    rw [drawProb_eq_one_sub χ le_rfl zero_le_one le_rfl (by norm_num), hw0, hl0]
    ring
  refine ⟨by linarith [hχ0], hsm, hderiv, by rw [h_id]; rfl, by rw [h_id]; rfl,
    hnotuniq, hd1, by linarith⟩

private lemma pgf_pos_of_pos (χ : Measure ℕ) [IsProbabilityMeasure χ] {x : ℝ}
    (hx0 : 0 < x) (hx1 : x ≤ 1) : 0 < TauCeti.Probability.pgf id χ x := by
  have hx_abs : |x| ≤ 1 := abs_le.mpr ⟨by linarith, hx1⟩
  have hs := TauCeti.Probability.hasSum_pgf χ hx_abs
  have h1 := TauCeti.Probability.hasSum_pgf χ (by norm_num : |(1 : ℝ)| ≤ 1)
  have hnonneg : 0 ≤ TauCeti.Probability.pgf id χ x := by
    rw [← hs.tsum_eq]
    exact tsum_nonneg fun k ↦ mul_nonneg measureReal_nonneg (pow_nonneg hx0.le k)
  refine lt_of_le_of_ne hnonneg ?_
  intro heq
  have hsum0 : (∑' k : ℕ, χ.real {k} * x ^ k) = 0 := hs.tsum_eq.trans heq.symm
  have hzero : ∀ k : ℕ, χ.real {k} = 0 := fun k ↦ by
    have hle : χ.real {k} * x ^ k ≤ ∑' j : ℕ, χ.real {j} * x ^ j :=
      hs.summable.le_tsum k fun j _ ↦ mul_nonneg measureReal_nonneg (pow_nonneg hx0.le j)
    have hk0 : χ.real {k} * x ^ k = 0 :=
      le_antisymm (hsum0 ▸ hle) (mul_nonneg measureReal_nonneg (pow_nonneg hx0.le k))
    exact (mul_eq_zero.mp hk0).resolve_right (pow_pos hx0 k).ne'
  have htot : (∑' k : ℕ, χ.real {k} * (1 : ℝ) ^ k) = 1 := by
    simpa using h1.tsum_eq
  simp [hzero] at htot

private lemma analyticOnNhd_gKappa2_Ioo (χ : Measure ℕ) [IsProbabilityMeasure χ] (p0 p1 : ℝ) :
    AnalyticOnNhd ℝ (gKappa2 χ p0 p1) (Ioo (-1 : ℝ) 1) := by
  intro x hx
  have hG : AnalyticAt ℝ (TauCeti.Probability.pgf id χ) x :=
    TauCeti.Probability.analyticOnNhd_pgf χ x hx
  rw [gKappa2_def]
  exact analyticAt_const.sub (analyticAt_const.mul hG)

private lemma analyticOnNhd_hKappa2_Ioo (χ : Measure ℕ) [IsProbabilityMeasure χ] {pm1 p0 p1 : ℝ}
    (hpm1 : 0 ≤ pm1) (hp0 : 0 < p0) (hp1 : 0 ≤ p1) (hsum : pm1 + p0 + p1 = 1) :
    AnalyticOnNhd ℝ (hKappa2 χ p0 p1) (Ioo (0 : ℝ) 1) := by
  intro x hx
  have hg_mem : gKappa2 χ p0 p1 x ∈ Ioo (-1 : ℝ) 1 := by
    have hGpos := pgf_pos_of_pos χ hx.1 hx.2.le
    have hGle := (mapsTo_pgf_Icc χ ⟨hx.1.le, hx.2.le⟩).2
    rw [gKappa2_apply, Set.mem_Ioo]
    constructor <;> nlinarith
  have hg_an : AnalyticAt ℝ (gKappa2 χ p0 p1) x :=
    analyticOnNhd_gKappa2_Ioo χ p0 p1 x ⟨by linarith [hx.1], hx.2⟩
  have hgg_an : AnalyticAt ℝ (gKappa2 χ p0 p1) (gKappa2 χ p0 p1 x) :=
    analyticOnNhd_gKappa2_Ioo χ p0 p1 (gKappa2 χ p0 p1 x) hg_mem
  rw [hKappa2_def]
  exact hgg_an.comp hg_an

private lemma no_interval_fixed_points_hKappa2 (χ : Measure ℕ) [IsProbabilityMeasure χ]
    {pm1 p0 p1 : ℝ} (hpm1 : 0 ≤ pm1) (hp0 : 0 < p0) (hp1 : 0 ≤ p1) (hsum : pm1 + p0 + p1 = 1)
    (hp0_or : p0 < 1 ∨ 0 < χ.real {0}) {a b : ℝ} (hab : a < b)
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hflat : ∀ z ∈ Icc a b, hKappa2 χ p0 p1 z = z) : False := by
  have han_h := analyticOnNhd_hKappa2_Ioo χ hpm1 hp0 hp1 hsum
  have hcont_h := continuousOn_hKappa2_Icc χ hpm1 hp0.le hp1 hsum
  let c : ℝ := (a + b) / 2
  have hc_mem : c ∈ Ioo (0 : ℝ) 1 :=
    ⟨by dsimp [c]; linarith [ha.1, hab], by dsimp [c]; linarith [hb.2, hab]⟩
  have hev : hKappa2 χ p0 p1 =ᶠ[𝓝 c] id := by
    filter_upwards [Ioo_mem_nhds (show a < c by dsimp [c]; linarith)
      (show c < b by dsimp [c]; linarith)] with z hz
    exact hflat z ⟨hz.1.le, hz.2.le⟩
  have heqOn_Ioo : EqOn (hKappa2 χ p0 p1) id (Ioo (0 : ℝ) 1) :=
    han_h.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_id isPreconnected_Ioo hc_mem hev
  have heqOn_Icc : EqOn (hKappa2 χ p0 p1) id (Icc (0 : ℝ) 1) :=
    heqOn_Ioo.of_subset_closure hcont_h continuousOn_id
      Ioo_subset_Icc_self (by rw [closure_Ioo zero_ne_one])
  have h0eq : hKappa2 χ p0 p1 0 = 0 := heqOn_Icc ⟨le_rfl, zero_le_one⟩
  have h1eq : hKappa2 χ p0 p1 1 = 1 := heqOn_Icc ⟨zero_le_one, le_rfl⟩
  have h1_aux : p1 + p0 * TauCeti.Probability.pgf id χ (gKappa2 χ p0 p1 1) = 0 := by
    rw [hKappa2_apply, gKappa2_apply] at h1eq; linarith
  have hg1_mem := gKappa2_mapsTo χ hpm1 hp0.le hp1 hsum ⟨zero_le_one, le_rfl⟩
  have hGg1_nonneg : 0 ≤ TauCeti.Probability.pgf id χ (gKappa2 χ p0 p1 1) :=
    (mapsTo_pgf_Icc χ hg1_mem).1
  have hp1_zero : p1 = 0 := by linarith [mul_nonneg hp0.le hGg1_nonneg]
  have hGg1_zero : TauCeti.Probability.pgf id χ (gKappa2 χ p0 p1 1) = 0 := by
    have : p0 * TauCeti.Probability.pgf id χ (gKappa2 χ p0 p1 1) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hp0.ne'
  have hp0_eq_one : p0 = 1 := by
    simp only [hKappa2_apply, gKappa2_apply, hp1_zero, sub_zero] at h0eq
    have hg0_mem : 1 - p0 * TauCeti.Probability.pgf id χ 0 ∈ Icc (0 : ℝ) 1 := by
      simpa [gKappa2_apply, hp1_zero] using
        gKappa2_mapsTo χ hpm1 hp0.le hp1 hsum ⟨le_rfl, zero_le_one⟩
    have hG_le : TauCeti.Probability.pgf id χ (1 - p0 * TauCeti.Probability.pgf id χ 0) ≤ 1 :=
      (mapsTo_pgf_Icc χ hg0_mem).2
    have hmul_le : p0 * TauCeti.Probability.pgf id χ (1 - p0 * TauCeti.Probability.pgf id χ 0) ≤
        p0 := mul_le_of_le_one_right hp0.le hG_le
    have hp0_le : p0 ≤ 1 := by linarith
    linarith
  rcases hp0_or with hp0_lt | hχ0_pos
  · linarith
  · have hle := monotoneOn_pgf_Icc χ ⟨le_rfl, zero_le_one⟩ hg1_mem hg1_mem.1
    rw [TauCeti.Probability.pgf_zero, hGg1_zero] at hle
    linarith

/-- **Sharp repair of `Lemma~\ref{lem:max_derivative_leq_1}`**: if $p_0 < 1$ or
$\chi(\{0\}) > 0$, and $h'(x) \le 1$ on $(0, 1)$, then $h$ has a unique fixed point in
$[0, 1]$. -/
theorem lem_max_derivative_leq_1_repaired (χ : Measure ℕ) [IsProbabilityMeasure χ]
    {pm1 p0 p1 : ℝ} (hpm1 : 0 ≤ pm1) (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hsum : pm1 + p0 + p1 = 1)
    (hp0_or : p0 < 1 ∨ 0 < χ.real {0})
    (hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, deriv (hKappa2 χ p0 p1) x ≤ 1) :
    ∃! x ∈ Icc (0 : ℝ) 1, hKappa2 χ p0 p1 x = x := by
  rcases hp0.eq_or_lt with rfl | hp0_pos
  · have hconst : ∀ x : ℝ, hKappa2 χ 0 p1 x = 1 - p1 := fun x ↦ by
      simp [hKappa2_apply, gKappa2_apply]
    refine ⟨1 - p1, ⟨⟨by linarith, by linarith⟩, hconst _⟩, fun x ⟨_, hx⟩ ↦ ?_⟩
    rw [hconst] at hx; exact hx.symm
  · let φ : ℝ → ℝ := fun x ↦ hKappa2 χ p0 p1 x - x
    have hcont_h := continuousOn_hKappa2_Icc χ hpm1 hp0 hp1 hsum
    have hcont_φ : ContinuousOn φ (Icc (0 : ℝ) 1) := hcont_h.sub continuousOn_id
    have han_h := analyticOnNhd_hKappa2_Ioo χ hpm1 hp0_pos hp1 hsum
    have hdiff_h : DifferentiableOn ℝ (hKappa2 χ p0 p1) (interior (Icc (0 : ℝ) 1)) := by
      rw [interior_Icc]
      exact fun x hx ↦ (han_h x hx).differentiableAt.differentiableWithinAt
    have hanti : AntitoneOn φ (Icc (0 : ℝ) 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hcont_φ ?_ ?_
      · exact hdiff_h.sub differentiableOn_id
      · intro x hx
        rw [interior_Icc] at hx
        have hd : DifferentiableAt ℝ (hKappa2 χ p0 p1) x := (han_h x hx).differentiableAt
        have hd_sub : HasDerivAt (fun t ↦ hKappa2 χ p0 p1 t - t)
            (deriv (hKappa2 χ p0 p1) x - 1) x := hd.hasDerivAt.sub (hasDerivAt_id x)
        rw [show deriv φ x = deriv (fun t ↦ hKappa2 χ p0 p1 t - t) x from rfl, hd_sub.deriv]
        linarith [hderiv x hx]
    have h0 : 0 ≤ φ 0 := by
      have hm := (hKappa2_mapsTo χ hpm1 hp0 hp1 hsum ⟨le_rfl, zero_le_one⟩).1
      change 0 ≤ hKappa2 χ p0 p1 0 - 0; linarith
    have h1 : φ 1 ≤ 0 := by
      have hm := (hKappa2_mapsTo χ hpm1 hp0 hp1 hsum ⟨zero_le_one, le_rfl⟩).2
      change hKappa2 χ p0 p1 1 - 1 ≤ 0; linarith
    obtain ⟨x₀, hx₀mem, hx₀eq⟩ := intermediate_value_Icc' zero_le_one hcont_φ ⟨h1, h0⟩
    have hx₀fix : hKappa2 χ p0 p1 x₀ = x₀ := sub_eq_zero.mp hx₀eq
    refine ⟨x₀, ⟨hx₀mem, hx₀fix⟩, fun y ⟨hymem, hyfix⟩ ↦ ?_⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine no_interval_fixed_points_hKappa2 χ hpm1 hp0_pos hp1 hsum hp0_or hlt
        hymem hx₀mem fun z hz ↦ ?_
      have hzmem : z ∈ Icc (0 : ℝ) 1 := ⟨hymem.1.trans hz.1, hz.2.trans hx₀mem.2⟩
      have hφy : φ y = 0 := sub_eq_zero.mpr hyfix
      have hφx₀ : φ x₀ = 0 := sub_eq_zero.mpr hx₀fix
      exact sub_eq_zero.mp (le_antisymm
        (hφy ▸ hanti hymem hzmem hz.1) (hφx₀ ▸ hanti hzmem hx₀mem hz.2))
    · refine no_interval_fixed_points_hKappa2 χ hpm1 hp0_pos hp1 hsum hp0_or hgt
        hx₀mem hymem fun z hz ↦ ?_
      have hzmem : z ∈ Icc (0 : ℝ) 1 := ⟨hx₀mem.1.trans hz.1, hz.2.trans hymem.2⟩
      have hφy : φ y = 0 := sub_eq_zero.mpr hyfix
      have hφx₀ : φ x₀ = 0 := sub_eq_zero.mpr hx₀fix
      exact sub_eq_zero.mp (le_antisymm
        (hφx₀ ▸ hanti hx₀mem hzmem hz.1) (hφy ▸ hanti hzmem hymem hz.2))

/-- Sufficient condition for $d_{1,1} = 0$ at $\kappa = 2$ via `lem_max_derivative_leq_1_repaired`.
-/
theorem drawProb_kappa2_eq_zero_of_deriv_le_one (χ : Measure ℕ) [IsProbabilityMeasure χ]
    {pm1 p0 p1 : ℝ} (hpm1 : 0 ≤ pm1) (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hsum : pm1 + p0 + p1 = 1)
    (hp0_or : p0 < 1 ∨ 0 < χ.real {0})
    (hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, deriv (hKappa2 χ p0 p1) x ≤ 1) :
    drawProb χ pm1 p0 p1 2 1 1 = 0 :=
  (drawProb_kappa2_eq_zero_iff_unique_fixed_point χ hpm1 hp0 hp1 hsum).mpr
    (lem_max_derivative_leq_1_repaired χ hpm1 hp0 hp1 hsum hp0_or hderiv)

/-- Witness criterion for $d_{1,1} \ne 0$ at $\kappa = 2$: if $x_0 \in [0, 1]$ satisfies
$h(x_0) \le x_0 < g(x_0)$, then $h$ has a fixed point strictly below the unique fixed point of
$g$, so $d_{1,1} \ne 0$. -/
theorem drawProb_kappa2_ne_zero_of_point (χ : Measure ℕ) [IsProbabilityMeasure χ]
    {pm1 p0 p1 : ℝ} (hpm1 : 0 ≤ pm1) (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hsum : pm1 + p0 + p1 = 1)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) (hh : hKappa2 χ p0 p1 x₀ ≤ x₀)
    (hg : x₀ < gKappa2 χ p0 p1 x₀) :
    drawProb χ pm1 p0 p1 2 1 1 ≠ 0 := by
  intro hd0
  rw [drawProb_kappa2_eq_zero_iff_unique_fixed_point χ hpm1 hp0 hp1 hsum] at hd0
  let φ : ℝ → ℝ := fun x ↦ hKappa2 χ p0 p1 x - x
  have hcont_φ : ContinuousOn φ (Icc (0 : ℝ) x₀) :=
    ((continuousOn_hKappa2_Icc χ hpm1 hp0 hp1 hsum).mono
      (Icc_subset_Icc_right hx₀.2)).sub continuousOn_id
  have h0 : 0 ≤ φ 0 := by
    have hm := (hKappa2_mapsTo χ hpm1 hp0 hp1 hsum ⟨le_rfl, zero_le_one⟩).1
    change 0 ≤ hKappa2 χ p0 p1 0 - 0; linarith
  have hx₀φ : φ x₀ ≤ 0 := by change hKappa2 χ p0 p1 x₀ - x₀ ≤ 0; linarith
  obtain ⟨x₁, hx₁mem, hx₁eq⟩ := intermediate_value_Icc' hx₀.1 hcont_φ ⟨hx₀φ, h0⟩
  have hx₁_fix : hKappa2 χ p0 p1 x₁ = x₁ := sub_eq_zero.mp hx₁eq
  have hx₁_Icc : x₁ ∈ Icc (0 : ℝ) 1 := ⟨hx₁mem.1, hx₁mem.2.trans hx₀.2⟩
  obtain ⟨α, ⟨hαmem, hαfix⟩, _⟩ := exists_unique_fixed_point_gKappa2 χ hpm1 hp0 hp1 hsum
  have hα_fix_h : hKappa2 χ p0 p1 α = α := by rw [hKappa2_apply, hαfix, hαfix]
  have hx₀_lt_α : x₀ < α := by
    by_contra hle; push Not at hle
    have hanti := gKappa2_antitoneOn χ hp0 p1 hαmem hx₀ hle
    linarith
  obtain ⟨_, _, hx_u_uniq⟩ := hd0
  have heq : x₁ = α := (hx_u_uniq x₁ ⟨hx₁_Icc, hx₁_fix⟩).trans
    (hx_u_uniq α ⟨hαmem, hα_fix_h⟩).symm
  linarith [hx₁mem.2, hx₀_lt_α]

end MaxDerivativeLemma

/-! ### 3. Two-point offspring distribution supported on `{0, d}` -/

section TwoPointMeasure

/-- Two-point offspring probability measure assigning mass $1 - \pi$ to $0$ and mass $\pi$ to
$d$. -/
def twoPointOffspringMeasure (π : ℝ) (d : ℕ) : Measure ℕ :=
  ENNReal.ofReal (1 - π) • Measure.dirac 0 + ENNReal.ofReal π • Measure.dirac d

/-- Definitional unfolding of `twoPointOffspringMeasure`. -/
theorem twoPointOffspringMeasure_def (π : ℝ) (d : ℕ) :
    twoPointOffspringMeasure π d =
      ENNReal.ofReal (1 - π) • Measure.dirac 0 + ENNReal.ofReal π • Measure.dirac d := rfl

/-- When $0 \le \pi \le 1$, `twoPointOffspringMeasure π d` is a probability measure. -/
theorem isProbabilityMeasure_twoPointOffspringMeasure {π : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1)
    (d : ℕ) : IsProbabilityMeasure (twoPointOffspringMeasure π d) := by
  refine ⟨?_⟩
  rw [twoPointOffspringMeasure_def]
  simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hπ1) hπ0]
  simp

/-- Mass at `{0}` of `twoPointOffspringMeasure π d` for `0 < d` and `π ≤ 1`. -/
theorem twoPointOffspringMeasure_real_zero {π : ℝ} (hπ1 : π ≤ 1) {d : ℕ} (hd : 0 < d) :
    (twoPointOffspringMeasure π d).real {0} = 1 - π := by
  rw [twoPointOffspringMeasure_def, Measure.real]
  simp [Measure.dirac_apply' _ (measurableSet_singleton 0), hd.ne',
    ENNReal.toReal_ofReal (sub_nonneg.mpr hπ1)]

/-- Strict monotonicity of the PGF of `twoPointOffspringMeasure π d` on `[0, 1]` when `0 < π ≤ 1`
and `0 < d`. -/
theorem strictMonoOn_pgf_twoPointOffspringMeasure {π : ℝ} (hπ0 : 0 < π) (hπ1 : π ≤ 1)
    {d : ℕ} (hd : 0 < d) :
    StrictMonoOn (TauCeti.Probability.pgf id (twoPointOffspringMeasure π d)) (Icc (0 : ℝ) 1) := by
  have := isProbabilityMeasure_twoPointOffspringMeasure hπ0.le hπ1 d
  rw [strictMonoOn_pgf_Icc_iff, twoPointOffspringMeasure_real_zero hπ1 hd]
  linarith

/-- Probability generating function of `twoPointOffspringMeasure π d`. -/
@[simp]
theorem pgf_twoPointOffspringMeasure {π : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (d : ℕ) (t : ℝ) :
    TauCeti.Probability.pgf id (twoPointOffspringMeasure π d) t = (1 - π) + π * t ^ d := by
  rw [TauCeti.Probability.pgf_def, twoPointOffspringMeasure_def,
    MeasureTheory.integral_add_measure
      ((MeasureTheory.integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_lt_top.ne)
      ((MeasureTheory.integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_lt_top.ne),
    MeasureTheory.integral_smul_measure, MeasureTheory.integral_smul_measure,
    MeasureTheory.integral_dirac, MeasureTheory.integral_dirac]
  simp [ENNReal.toReal_ofReal (sub_nonneg.mpr hπ1), ENNReal.toReal_ofReal hπ0]

/-- Derivative of the PGF of `twoPointOffspringMeasure π d`. -/
theorem hasDerivAt_pgf_twoPointOffspringMeasure {π : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (d : ℕ)
    (t : ℝ) :
    HasDerivAt (TauCeti.Probability.pgf id (twoPointOffspringMeasure π d))
      (π * (d : ℝ) * t ^ (d - 1)) t := by
  have hfun : TauCeti.Probability.pgf id (twoPointOffspringMeasure π d) =
      fun s ↦ (1 - π) + π * s ^ d :=
    funext (pgf_twoPointOffspringMeasure hπ0 hπ1 d)
  rw [hfun]
  have hd := ((hasDerivAt_pow d t).const_mul π).const_add (1 - π)
  convert hd using 1
  ring

/-- Differentiability on `[0, 1]` of the PGF of `twoPointOffspringMeasure π d`. -/
theorem differentiableOn_pgf_Icc_twoPointOffspringMeasure {π : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1)
    (d : ℕ) :
    DifferentiableOn ℝ (TauCeti.Probability.pgf id (twoPointOffspringMeasure π d))
      (Icc (0 : ℝ) 1) :=
  fun t _ ↦ (hasDerivAt_pgf_twoPointOffspringMeasure hπ0 hπ1 d t).differentiableAt
    |>.differentiableWithinAt

/-- Derivative within `[0, 1]` of the PGF of `twoPointOffspringMeasure π d`. -/
theorem derivWithin_pgf_Icc_twoPointOffspringMeasure {π : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1)
    (d : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    derivWithin (TauCeti.Probability.pgf id (twoPointOffspringMeasure π d)) (Icc (0 : ℝ) 1) t =
      π * (d : ℝ) * t ^ (d - 1) :=
  (hasDerivAt_pgf_twoPointOffspringMeasure hπ0 hπ1 d t).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc zero_lt_one t ht)

end TwoPointMeasure

/-! ### 4. Shared derivative and power-inequality helpers -/

section SharedHelpers

/-- Chain-rule derivative formula for `hKappa2 = gKappa2 ∘ gKappa2`. -/
theorem hasDerivAt_hKappa2_of_hasDerivAt_pgf (χ : Measure ℕ) (p0 p1 x G'_x G'_gx : ℝ)
    (hx : HasDerivAt (TauCeti.Probability.pgf id χ) G'_x x)
    (hgx : HasDerivAt (TauCeti.Probability.pgf id χ) G'_gx (gKappa2 χ p0 p1 x)) :
    HasDerivAt (hKappa2 χ p0 p1) (p0 ^ 2 * G'_gx * G'_x) x := by
  have hg_der : ∀ (t dt : ℝ), HasDerivAt (TauCeti.Probability.pgf id χ) dt t →
      HasDerivAt (gKappa2 χ p0 p1) (-p0 * dt) t := by
    intro t dt ht
    rw [gKappa2_def]
    convert (ht.const_mul p0).const_sub (1 - p1) using 1
    ring
  have hh := (hg_der _ _ hgx).comp x (hg_der _ _ hx)
  rw [show p0 ^ 2 * G'_gx * G'_x = -p0 * G'_gx * (-p0 * G'_x) by ring]
  exact hh

/-- Polynomial tangent inequality $a^{d+1} - (d+1)a + d \ge 0$ for all $a \ge 0$ and $d \in
\mathbb{N}$. -/
theorem pow_succ_sub_mul_add_nonneg {a : ℝ} (ha : 0 ≤ a) (d : ℕ) :
    0 ≤ a ^ (d + 1) - ((d : ℝ) + 1) * a + d := by
  have hid : a ^ (d + 1) - ((d : ℝ) + 1) * a + d =
      (a - 1) * ∑ k ∈ Finset.range (d + 1), (a ^ k - 1) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      mul_sub, mul_comm (a - 1), geom_sum_mul a (d + 1)]
    push_cast; ring
  rw [hid]
  rcases le_total 1 a with ha1 | ha1
  · refine mul_nonneg (sub_nonneg.mpr ha1) (Finset.sum_nonneg fun k _ ↦ ?_)
    exact sub_nonneg.mpr (one_le_pow₀ ha1)
  · refine mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ha1) (Finset.sum_nonpos fun k _ ↦ ?_)
    exact sub_nonpos.mpr (pow_le_one₀ ha ha1)

/-- Elementary threshold bound $(d + 1)^{d - 1} / d^d < 1$ for every $d \ge 2$. -/
theorem succ_pow_pred_lt_pow {d : ℕ} (hd : 2 ≤ d) :
    ((d : ℝ) + 1) ^ (d - 1) / (d : ℝ) ^ d < 1 := by
  rcases (show d = 2 ∨ d = 3 ∨ 4 ≤ d by omega) with rfl | rfl | hd4
  · norm_num
  · norm_num
  · have hd_pos : (0 : ℝ) < d := by positivity
    have hpow : ((d : ℝ) + 1) ^ (d - 1) / (d : ℝ) ^ d =
        (1 + (d : ℝ)⁻¹) ^ (d - 1) / (d : ℝ) := by
      have hm : d = (d - 1) + 1 := by omega
      have hpowd : (d : ℝ) ^ d = (d : ℝ) ^ (d - 1) * (d : ℝ) := by
        conv_lhs => arg 2; rw [hm]
        exact pow_succ (d : ℝ) (d - 1)
      rw [hpowd, div_mul_eq_div_div, ← div_pow, add_div, div_self hd_pos.ne', one_div]
    have hexp1 : (1 + (d : ℝ)⁻¹) ^ (d - 1) ≤ Real.exp (((d - 1 : ℕ) : ℝ) * (d : ℝ)⁻¹) := by
      have hle : 1 + (d : ℝ)⁻¹ ≤ Real.exp (d : ℝ)⁻¹ := by
        simpa [add_comm] using Real.add_one_le_exp (d : ℝ)⁻¹
      calc (1 + (d : ℝ)⁻¹) ^ (d - 1)
          ≤ (Real.exp (d : ℝ)⁻¹) ^ (d - 1) := pow_le_pow_left₀ (by positivity) hle (d - 1)
        _ = Real.exp (((d - 1 : ℕ) : ℝ) * (d : ℝ)⁻¹) := by rw [← Real.exp_nat_mul]
    have hfrac : ((d - 1 : ℕ) : ℝ) * (d : ℝ)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hd_pos]
      exact_mod_cast Nat.sub_le d 1
    have hexp4 : Real.exp 1 < 4 := by
      have hhalf : (1 / 2 : ℝ) < Real.exp (-1 / 2) := by
        have hlt := Real.add_one_lt_exp (show (-1 / 2 : ℝ) ≠ 0 by norm_num)
        linarith
      have hsq : (1 / 4 : ℝ) < Real.exp (-1) := by
        have h1 : (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
        have h2 : Real.exp (-1 : ℝ) = (Real.exp (-1 / 2)) ^ 2 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [h1, h2]
        exact sq_lt_sq' (by linarith) hhalf
      rw [Real.exp_neg, lt_inv_comm₀ (by positivity) (Real.exp_pos 1)] at hsq
      linarith
    have hexp2 : Real.exp (((d - 1 : ℕ) : ℝ) * (d : ℝ)⁻¹) < (d : ℝ) := by
      have h1 : Real.exp (((d - 1 : ℕ) : ℝ) * (d : ℝ)⁻¹) ≤ Real.exp 1 :=
        Real.exp_le_exp.mpr hfrac
      have h3 : (4 : ℝ) ≤ d := by exact_mod_cast hd4
      linarith
    rw [hpow, div_lt_one hd_pos]
    exact lt_of_le_of_lt hexp1 hexp2

end SharedHelpers

end Papers.arxiv_2406_00831
