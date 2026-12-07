module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Rose, "Gaussian upper heat kernel
   bounds and Faber-Krahn inequalities on graphs", arXiv:2410.11715,
   https://arxiv.org/abs/2410.11715v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_11715.PendantSpineExamples

/-!
# Exponential and Oscillating Degree-Growth Examples

Building on the weighted pendant-spine graph family on $\mathbb{Z} \times \mathrm{Bool}$ from
`PendantSpineExamples`, this module constructs two sharp diagnostic witnesses under standard Lean
axioms:
- **Exponential-degree witness** (`expLeafWeight k = exp |k|`): satisfies all global hypotheses
  $(G), (L), (V)$ and $\mathrm{diam}_\rho = \infty$ of `thm:countingmainglobal` and
  `thm:generalmainglobal`, witnesses failure of the circular $B_o(A r)$ fixed-point condition
  `choiceScaleA ... (B_o(A r)) ≤ A` (`main.tex:533`) for every sufficiently large radius, and
  simultaneously realizes both repaired global converse theorems (`countingConvScaleA` and
  `generalConvScaleA`).
- **Oscillating $O(r^4)$ witness** (`oscLeafWeight`, spiking as $|k|^4$ at sparse radii
  $R_{2 m}$ along $R_{j+1} = R_j^{j+10}$): satisfies uniform polynomial degree growth
  $\|\deg\|_{B_o(r)} \le 2 r^4$ while $\lim_{r \to \infty} n'_o(r)$ fails to exist (oscillating
  between $3$ at $R_{2m}$ and $1$ at $R_{2m+1}$) for both the repaired variable dimension
  `convVarDim` and the literal `Remark 1.8` (`main.tex:434–468`) formula `mainRemarkVarDim`.

## Main declarations

- **Exponential-degree witness**: `Papers.arxiv_2410_11715.expLeafWeight`,
  `Papers.arxiv_2410_11715.exists_expDegreeGraph_vacuous_circularScaleA_and_inhabited_converses`.
- **Oscillating $O(r^4)$ witness**: `Papers.arxiv_2410_11715.oscRadius`,
  `Papers.arxiv_2410_11715.oscLeafWeight`, `Papers.arxiv_2410_11715.mainRemarkVarDim`,
  `Papers.arxiv_2410_11715.exists_oscillating_polyDegreeGrowth_no_dim_limit`.
-/

public section

open scoped ENNReal

namespace Papers.arxiv_2410_11715

open WeightedGraph

/-! ### Exponential-Degree Graph: Circular `hA` Vacuity and Inhabited Converses -/

section ExponentialDegreeGraph

/-- Exponential pendant leaf weight $W_{\exp}(k) = \exp |k| \ge 1$. -/
noncomputable def expLeafWeight (k : ℤ) : ℝ := Real.exp |(k : ℝ)|

lemma expLeafWeight_def (k : ℤ) : expLeafWeight k = Real.exp |(k : ℝ)| := by
  unfold expLeafWeight; rfl

lemma half_le_expLeafWeight (k : ℤ) : 1 / 2 ≤ expLeafWeight k := by
  rw [expLeafWeight_def]
  have h1 : 1 ≤ Real.exp |(k : ℝ)| := Real.one_le_exp (abs_nonneg (k : ℝ))
  linarith only [h1]

/-- **Exponential-degree witness**: on $(\mathbb{Z} \times \mathrm{Bool}, b_{W_{\exp}}, 1)$
satisfying all global hypotheses $(G), (L), (V)$ and $\mathrm{diam}_\rho = \infty$ of
`thm:countingmainglobal` and `thm:generalmainglobal`, the circular $B_o(A r)$ scale inequality
`choiceScaleA ... (B_o(A r)) \le A` (`main.tex:533`) admits **zero** solutions $A \in \mathbb{R}$
for any $r \ge 8 \, \mathrm{varScaleThreshold}(289, 4)$, whereas the repaired unconditional
counting (`countingConvScaleA`) and one-hop general (`generalConvScaleA`) converse theorems both
hold non-vacuously. -/
theorem exists_expDegreeGraph_vacuous_circularScaleA_and_inhabited_converses :
    let hW := half_le_expLeafWeight
    let b := intBoolWeight expLeafWeight
    let m : ℤ × Bool → ℝ := fun _ ↦ 1
    let ρ := intBoolDist expLeafWeight hW
    let C_cnt := countingFwdConst 1 (1 / 576) 1
    let C_gen := generalFwdConst 1 288 (fun _ _ ↦ 1 / 576) (fun _ _ ↦ 1)
    let A_cnt := countingConvScaleA b ρ 289 C_cnt 1
    let A_gen := generalConvScaleA b m ρ 288 C_gen (fun _ _ ↦ 1)
    IsIntrinsicPathMetric b m ρ ∧
      jumpSize b ρ = 1 ∧
      intrinsicDiam ρ = ⊤ ∧
      (1 ≤ C_cnt ∧
        GaussianUpperBoundFrom b m ρ 289
          (fun x y s ↦ C_cnt * psiTerm b m ρ 1 (fun _ _ ↦ 1) x y s) (fun _ _ ↦ 1) Set.univ ∧
        LocalRegularityFrom m ρ 289
          (fun x _ ↦ C_cnt * nuTerm b m x 1) (fun _ _ ↦ 1) Set.univ ∧
        VolumeDoublingGlobal m ρ
          (fun x r R' ↦ C_cnt * phiFull b m 1 289 (fun _ _ ↦ 1) x r R') (fun _ _ ↦ 1)
          Set.univ) ∧
      (∀ r : ℝ, 8 * varScaleThreshold 289 4 ≤ r →
        ¬ ∃ A : ℝ,
          let r' := (Real.log r) ^ (4 : ℝ)
          let φ_deg := max 1 (setSup (weightedDegree b) (intrinsicBall ρ (0, false) (A * r)))
          let Φ_QA := φ_deg ^ ((1 / 2 : ℝ) * theta 1 1 (r' / 16))
          choiceScaleA 1 ((2 : ℝ) ^ (18 * (1 : ℝ)) * C_cnt ^ 10) C_cnt Φ_QA Φ_QA ≤ A) ∧
      FaberKrahnFrom b m ρ (8 * varScaleThreshold 289 4)
        (convVarConst ρ 289 A_cnt (fun _ _ ↦ C_cnt) (fun _ _ ↦ 1))
        (convVarDim b m ρ 289 A_cnt (fun _ _ ↦ 1)) Set.univ ∧
      FaberKrahnFrom b m ρ (8 * Real.exp (max 1 (8 * 288)))
        (convVarConst ρ 288 A_gen C_gen (fun _ _ ↦ 1))
        (convVarDim b m ρ 288 A_gen (fun _ _ ↦ 1)) Set.univ := by
  intro hW b m ρ C_cnt C_gen A_cnt A_gen
  obtain ⟨hG, hS, hdiam, hcnt_fwd, _, hFK_cnt, hFK_gen⟩ :=
    intBool_counting_and_general_characterization hW
  have hno_circ : ∀ r : ℝ, 8 * varScaleThreshold 289 4 ≤ r →
      ¬ ∃ A : ℝ,
        let r' := (Real.log r) ^ (4 : ℝ)
        let φ_deg := max 1 (setSup (weightedDegree b) (intrinsicBall ρ (0, false) (A * r)))
        let Φ_QA := φ_deg ^ ((1 / 2 : ℝ) * theta 1 1 (r' / 16))
        choiceScaleA 1 ((2 : ℝ) ^ (18 * (1 : ℝ)) * C_cnt ^ 10) C_cnt Φ_QA Φ_QA ≤ A := by
    intro r hr ⟨A, hA_le⟩
    dsimp only at hA_le
    have hC_ge : 1 ≤ C_cnt := hcnt_fwd.1
    have hC_pos : 0 < C_cnt := zero_lt_one.trans_le hC_ge
    have hγ_pos : 0 < (2 : ℝ) ^ (18 * (1 : ℝ)) * C_cnt ^ 10 := by positivity
    have hγ_ge : 1 ≤ (2 : ℝ) ^ (18 * (1 : ℝ)) * C_cnt ^ 10 :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_rpow one_le_two (by norm_num))
        (one_le_pow₀ hC_ge)
    have hv_ge : 8 * Real.exp 2312 ≤ r := by
      rw [varScaleThreshold_def] at hr
      norm_num [max_eq_right, max_eq_left] at hr
      exact hr
    have hlog_ge : 2312 ≤ Real.log r := by
      have h1 : Real.exp 2312 ≤ r := by linarith only [hv_ge, Real.exp_pos (2312 : ℝ)]
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2312) h1
    let Φ_QA := (max 1 (setSup (weightedDegree b) (intrinsicBall ρ (0, false) (A * r)))) ^
      ((1 / 2 : ℝ) * theta 1 1 ((Real.log r) ^ (4 : ℝ) / 16))
    have hΦ_ge_1 : 1 ≤ Φ_QA :=
      Real.one_le_rpow (le_max_left 1 _)
        (mul_nonneg (by norm_num) (theta_nonneg zero_le_one one_pos (by positivity)))
    have hΦ_pos : 0 < Φ_QA := zero_lt_one.trans_le hΦ_ge_1
    have hA_gt_1 : 1 < A :=
      lt_of_lt_of_le (one_lt_choiceScaleA hγ_pos hC_pos hΦ_pos hΦ_pos) hA_le
    have hr_ge_8 : 8 ≤ r := by
      have h1 := Real.add_one_le_exp (2312 : ℝ); linarith only [hv_ge, h1]
    have hAr_gt_8 : 8 < A * r := by nlinarith only [hA_gt_1, hr_ge_8]
    let k : ℕ := Nat.floor (A * r)
    have hk_le : (k : ℝ) ≤ A * r := Nat.floor_le (by positivity)
    have hk_gt : A * r - 1 < (k : ℝ) := by linarith [Nat.lt_floor_add_one (A * r)]
    have hk_mem : ((k : ℤ), false) ∈ intrinsicBall ρ (0, false) (A * r) := by
      rw [mem_intrinsicBall_intBool_false]
      simpa only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ _)] using hk_le
    have hdeg_ge : Real.exp (A * r - 1) ≤ weightedDegree b ((k : ℤ), false) := by
      rw [weightedDegree_intBoolWeight_false, expLeafWeight_def]
      have habs : A * r - 1 ≤ |((k : ℤ) : ℝ)| := by
        simpa [abs_of_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ _)] using hk_gt.le
      linarith [Real.exp_le_exp.mpr habs]
    have hsup_ge : Real.exp (A * r - 1) ≤
        max 1 (setSup (weightedDegree b) (intrinsicBall ρ (0, false) (A * r))) := by
      have h1 : weightedDegree b ((k : ℤ), false) ≤
          setSup (weightedDegree b) (intrinsicBall ρ (0, false) (A * r)) :=
        (le_abs_self _).trans (abs_le_setSup_of_finite (hG.hballs _ _) hk_mem)
      exact (hdeg_ge.trans h1).trans (le_max_right 1 _)
    have hlog4_ge : 4608 ≤ (Real.log r) ^ (4 : ℝ) := by
      have h2 : (2312 : ℝ) ^ 4 ≤ (Real.log r) ^ (4 : ℝ) := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact pow_le_pow_left₀ (by norm_num) hlog_ge 4
      linarith only [h2]
    have hθ_ge : 24 / (Real.log r) ^ (4 / 3 : ℝ) ≤
        theta 1 1 ((Real.log r) ^ (4 : ℝ) / 16) := by
      rw [theta_def, show ((1 : ℝ) + 2) / 1 = 3 by norm_num, mul_one,
        show (1 : ℝ) / (1 + 2) = 1 / 3 by norm_num]
      have hle1 : (288 / ((Real.log r) ^ (4 : ℝ) / 16)) ^ (1 / 3 : ℝ) ≤ 1 := by
        refine Real.rpow_le_one (by positivity) ?_ (by norm_num)
        rw [div_le_one (by positivity)]
        linarith only [hlog4_ge]
      have hmin_eq : min 1 ((288 / ((Real.log r) ^ (4 : ℝ) / 16)) ^ (1 / 3 : ℝ)) =
          (4608 / (Real.log r) ^ (4 : ℝ)) ^ (1 / 3 : ℝ) := by
        rw [min_eq_right hle1]
        congr 1; ring
      rw [hmin_eq, Real.div_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by positivity),
        show (4 : ℝ) * (1 / 3 : ℝ) = 4 / 3 by norm_num, ← mul_div_assoc]
      have h4608 : (16 : ℝ) ≤ (4608 : ℝ) ^ (1 / 3 : ℝ) := by
        rw [show (16 : ℝ) = ((4096 : ℝ) ^ (1 / 3 : ℝ)) by
          rw [show (4096 : ℝ) = 16 ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num)]; norm_num]
        exact Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
      exact div_le_div_of_nonneg_right (by linarith only [h4608]) (by positivity)
    have hlogr_sq : (Real.log r) ^ (4 / 3 : ℝ) ≤ 4 * r := by
      have h1_le_log : 1 ≤ Real.log r := by linarith only [hlog_ge]
      have h43_le_2 : (Real.log r) ^ (4 / 3 : ℝ) ≤ (Real.log r) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h1_le_log (by norm_num)
      have hr_pos : 0 < r := by linarith only [hr_ge_8]
      have hsq_le : (Real.log r) ^ (2 : ℝ) ≤ 4 * r := by
        have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hr_pos)
        have hlog_sqrt : Real.log r = 2 * Real.log (Real.sqrt r) := by
          have hs := Real.sqrt_pos.mpr hr_pos
          conv_lhs => rw [← Real.mul_self_sqrt hr_pos.le]
          rw [Real.log_mul hs.ne' hs.ne']; ring
        have hle_2sqrt : Real.log r ≤ 2 * Real.sqrt r := by linarith only [h2, hlog_sqrt]
        have hsq := pow_le_pow_left₀ (by linarith only [hlog_ge]) hle_2sqrt 2
        rw [mul_pow, Real.sq_sqrt hr_pos.le] at hsq
        norm_num at hsq; simpa [Real.rpow_natCast] using hsq
      exact h43_le_2.trans hsq_le
    have hexp_ge : 3 / r ≤ (1 / 2 : ℝ) * theta 1 1 ((Real.log r) ^ (4 : ℝ) / 16) := by
      have h3r : 3 / r ≤ 12 / (Real.log r) ^ (4 / 3 : ℝ) := by
        have hlog43_pos : 0 < (Real.log r) ^ (4 / 3 : ℝ) :=
          Real.rpow_pos_of_pos (by linarith only [hlog_ge]) _
        rw [div_le_div_iff₀ (by linarith only [hr_ge_8]) hlog43_pos]
        linarith only [hlogr_sq]
      have hhalf : 12 / (Real.log r) ^ (4 / 3 : ℝ) ≤
          (1 / 2 : ℝ) * theta 1 1 ((Real.log r) ^ (4 : ℝ) / 16) := by
        calc 12 / (Real.log r) ^ (4 / 3 : ℝ)
            = (1 / 2 : ℝ) * (24 / (Real.log r) ^ (4 / 3 : ℝ)) := by ring
          _ ≤ (1 / 2 : ℝ) * theta 1 1 ((Real.log r) ^ (4 : ℝ) / 16) := by linarith only [hθ_ge]
      exact h3r.trans hhalf
    have hAr_frac : (7 / 8 : ℝ) * (A * r) ≤ A * r - 1 := by linarith only [hAr_gt_8]
    have hΦ_ge_exp : Real.exp ((21 / 8 : ℝ) * A) ≤ Φ_QA := by
      have hr_pos : 0 < r := by linarith only [hr_ge_8]
      have h1 : Real.exp ((21 / 8 : ℝ) * A) =
          (Real.exp ((7 / 8 : ℝ) * (A * r))) ^ (3 / r) := by
        rw [← Real.exp_mul]; congr 1; field_simp [hr_pos.ne']; ring
      have h2 : (Real.exp ((7 / 8 : ℝ) * (A * r))) ^ (3 / r) ≤
          (Real.exp (A * r - 1)) ^ (3 / r) :=
        Real.rpow_le_rpow (Real.exp_pos _).le (Real.exp_le_exp.mpr hAr_frac) (by positivity)
      have h3 : (Real.exp (A * r - 1)) ^ (3 / r) ≤
          (Real.exp (A * r - 1)) ^ ((1 / 2 : ℝ) * theta 1 1 ((Real.log r) ^ (4 : ℝ) / 16)) :=
        Real.rpow_le_rpow_of_exponent_le (Real.one_le_exp (by linarith only [hAr_gt_8])) hexp_ge
      have h4 : (Real.exp (A * r - 1)) ^ ((1 / 2 : ℝ) * theta 1 1 ((Real.log r) ^ (4 : ℝ) / 16)) ≤
          Φ_QA :=
        Real.rpow_le_rpow (Real.exp_pos _).le hsup_ge
          (mul_nonneg (by norm_num) (theta_nonneg zero_le_one one_pos (by positivity)))
      exact (h1 ▸ h2).trans (h3.trans h4)
    have h21_lt : A < Real.exp ((21 / 8 : ℝ) * A) := by
      have hexp := Real.add_one_le_exp ((21 / 8 : ℝ) * A)
      linarith only [hexp, hA_gt_1]
    have hΦ_gt_A : A < Φ_QA := lt_of_lt_of_le h21_lt hΦ_ge_exp
    let C_arg : ℝ := (2 : ℝ) ^ (42 * (1 : ℝ) + 2) * Real.exp 1 *
      ((2 : ℝ) ^ (18 * (1 : ℝ)) * C_cnt ^ 10) * C_cnt ^ 31 * Φ_QA ^ 20 * Φ_QA
    have hΦ21 : Φ_QA ≤ Φ_QA ^ 20 * Φ_QA := by
      have hpow : 1 ≤ Φ_QA ^ 20 := one_le_pow₀ hΦ_ge_1
      calc Φ_QA = 1 * Φ_QA := (one_mul _).symm
        _ ≤ Φ_QA ^ 20 * Φ_QA := mul_le_mul_of_nonneg_right hpow (zero_le_one.trans hΦ_ge_1)
    have harg : Φ_QA ≤ C_arg := by
      have hK_ge : 1 ≤ (2 : ℝ) ^ (42 * (1 : ℝ) + 2) * Real.exp 1 *
          ((2 : ℝ) ^ (18 * (1 : ℝ)) * C_cnt ^ 10) * C_cnt ^ 31 := by
        have h1 : 1 ≤ (2 : ℝ) ^ (42 * (1 : ℝ) + 2) := Real.one_le_rpow one_le_two (by norm_num)
        have h2 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
        have h3 : 1 ≤ C_cnt ^ 31 := one_le_pow₀ hC_ge
        exact one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) hγ_ge) h3
      calc Φ_QA ≤ Φ_QA ^ 20 * Φ_QA := hΦ21
        _ = 1 * (Φ_QA ^ 20 * Φ_QA) := (one_mul _).symm
        _ ≤ ((2 : ℝ) ^ (42 * (1 : ℝ) + 2) * Real.exp 1 *
              ((2 : ℝ) ^ (18 * (1 : ℝ)) * C_cnt ^ 10) * C_cnt ^ 31) * (Φ_QA ^ 20 * Φ_QA) :=
            mul_le_mul_of_nonneg_right hK_ge (by positivity)
        _ = C_arg := by dsimp only [C_arg]; ring
    have hch_gt : A < choiceScaleA 1 ((2 : ℝ) ^ (18 * (1 : ℝ)) * C_cnt ^ 10) C_cnt Φ_QA Φ_QA := by
      rw [choiceScaleA_def]
      have hlt_exp : Φ_QA < Real.exp C_arg :=
        lt_of_le_of_lt harg (by linarith [Real.add_one_le_exp C_arg])
      exact hΦ_gt_A.trans hlt_exp
    dsimp only [Φ_QA] at hch_gt
    linarith only [hA_le, hch_gt]
  exact ⟨hG, hS, hdiam, hcnt_fwd, hno_circ, hFK_cnt, hFK_gen⟩

end ExponentialDegreeGraph

/-! ### Oscillating Polynomial-Degree Graph Refuting $\lim_{r \to \infty} n'_o(r)$ -/

section OscillatingDegreeGrowth

/-- Exponentially separated radius tower $R_0 = 100$, $R_{j+1} = R_j^{j + 10}$. -/
def oscRadius : ℕ → ℕ
  | 0 => 100
  | j + 1 => (oscRadius j) ^ (j + 10)

lemma oscRadius_zero : oscRadius 0 = 100 := by unfold oscRadius; rfl

lemma oscRadius_succ (j : ℕ) : oscRadius (j + 1) = (oscRadius j) ^ (j + 10) := by
  conv_lhs => unfold oscRadius

lemma hundred_le_oscRadius (j : ℕ) : 100 ≤ oscRadius j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [oscRadius_succ]
    exact ih.trans (Nat.le_self_pow (by omega) _)

lemma oscRadius_strictMono : StrictMono oscRadius := by
  refine strictMono_nat_of_lt_succ fun j ↦ ?_
  have hj := hundred_le_oscRadius j
  rw [oscRadius_succ]
  have h1 : oscRadius j * 1 < oscRadius j * oscRadius j :=
    Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have h2 : (oscRadius j) ^ 2 ≤ (oscRadius j) ^ (j + 10) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith only [h1, h2]

lemma tendsto_oscRadius_atTop :
    Filter.Tendsto (fun j : ℕ ↦ (oscRadius j : ℝ)) Filter.atTop Filter.atTop := by
  have hge : ∀ j : ℕ, j ≤ oscRadius j := fun j ↦ by
    induction j with
    | zero => simp [oscRadius_zero]
    | succ j ih =>
      have hj := hundred_le_oscRadius j
      rw [oscRadius_succ]
      have h2 : (oscRadius j) ^ 2 ≤ (oscRadius j) ^ (j + 10) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      nlinarith only [hj, ih, h2]
  exact Filter.tendsto_atTop_atTop.mpr fun B ↦ ⟨Nat.ceil (max B 0), fun j hj ↦ by
    have h1 : max B 0 ≤ (Nat.ceil (max B 0) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (max B 0) : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
    have h3 : (j : ℝ) ≤ (oscRadius j : ℝ) := Nat.cast_le.mpr (hge j)
    linarith only [le_max_left B 0, h1, h2, h3]⟩

/-- Leaf weight on $\mathbb{Z}$ placing degree spikes $|k|^4$ solely at $|k| = R_{2 m}$ and weight
$1 / 2$ elsewhere. -/
noncomputable def oscLeafWeight (k : ℤ) : ℝ := by
  classical
  exact if ∃ m : ℕ, k.natAbs = oscRadius (2 * m) then ((k.natAbs : ℝ) ^ 4) else 1 / 2

lemma oscLeafWeight_def (k : ℤ) :
    oscLeafWeight k = by
      classical
      exact if ∃ m : ℕ, k.natAbs = oscRadius (2 * m) then ((k.natAbs : ℝ) ^ 4) else 1 / 2 := by
  classical
  unfold oscLeafWeight
  split_ifs <;> rfl

lemma half_le_oscLeafWeight (k : ℤ) : 1 / 2 ≤ oscLeafWeight k := by
  classical
  unfold oscLeafWeight
  split_ifs with h
  · obtain ⟨m, hm⟩ := h
    have h100 : (100 : ℝ) ≤ (k.natAbs : ℝ) := by exact_mod_cast hm ▸ hundred_le_oscRadius (2 * m)
    have h4 : (100 : ℝ) ^ 4 ≤ (k.natAbs : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) h100 4
    linarith only [h4]
  · exact le_rfl

lemma oscLeafWeight_at_even (m : ℕ) :
    oscLeafWeight (oscRadius (2 * m) : ℤ) = (oscRadius (2 * m) : ℝ) ^ 4 := by
  classical
  unfold oscLeafWeight
  split_ifs with h
  · rw [Int.natAbs_natCast]
  · exact False.elim (h ⟨m, Int.natAbs_natCast _⟩)

lemma setSup_weightedDegree_osc_poly_le {r : ℝ} (hr : 1 ≤ r) :
    setSup (weightedDegree (intBoolWeight oscLeafWeight))
      (intrinsicBall (intBoolDist oscLeafWeight half_le_oscLeafWeight) (0, false) r) ≤
      2 * r ^ (4 : ℝ) := by
  have hG := isIntrinsicPathMetric_intBool half_le_oscLeafWeight
  rw [setSup_def]
  refine csSup_le ⟨|weightedDegree (intBoolWeight oscLeafWeight) (0, false)|,
    (0, false), self_mem_intrinsicBall hG.isPseudometric _ (zero_le_one.trans hr), rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  have hdeg_nn : 0 ≤ weightedDegree (intBoolWeight oscLeafWeight) x :=
    weightedDegree_nonneg hG.hb x
  dsimp only; rw [abs_of_nonneg hdeg_nn]
  have hx_le : |(x.1 : ℝ)| ≤ r := by
    have := abs_fst_le_of_mem_intBool_ball half_le_oscLeafWeight hx
    simpa only [Int.cast_zero, zero_sub, abs_neg] using this
  have hx_nat : (x.1.natAbs : ℝ) ≤ r := by rwa [Nat.cast_natAbs, Int.cast_abs]
  have hW_le : oscLeafWeight x.1 ≤ r ^ 4 := by
    classical
    unfold oscLeafWeight
    split_ifs
    · exact pow_le_pow_left₀ (Nat.cast_nonneg _) hx_nat 4
    · have hr4 : (1 : ℝ) ≤ r ^ 4 := one_le_pow₀ hr
      linarith only [hr4]
  have hr4_real : r ^ (4 : ℝ) = r ^ 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hle := weightedDegree_intBoolWeight_le (W := oscLeafWeight) x
  have hr4_1 : 1 ≤ r ^ 4 := one_le_pow₀ hr
  rw [hr4_real]
  linarith only [hle, hW_le, hr4_1]

/-- Literal un-repaired variable-dimension formula from `Remark 1.8` (`main.tex:434–440`). -/
noncomputable def mainRemarkVarDim {X : Type*} (b : X → X → ℝ) (ρ : X → X → ℝ) (C n : ℝ)
    (o : X) (r : ℝ) : ℝ :=
  let S := jumpSize b ρ
  let C_θ := (288 : ℝ) ^ (1 / (n + 2)) * ((n + 2) / n)
  let C_nS := 176 * C_θ * S ^ (1 / (n + 2))
  let ϑ := C_nS / (Real.log r) ^ ((n + 3) / (n + 2))
  let ι := 1 / (2 * Real.log (r / (Real.log r) ^ (n + 3)))
  let A_main := Real.exp ((2 : ℝ) ^ (19 * n) * Real.exp 1 * C *
    max 1 ((setSup (weightedDegree b) (intrinsicBall ρ o r)) ^ ϑ))
  n * max 1 (Real.log (((A_main * r) ^ 2 *
    max 1 (setSup (weightedDegree b) (intrinsicBall ρ o (A_main * r)))) ^ (ι + ϑ)))

lemma mainRemarkVarDim_def {X : Type*} (b : X → X → ℝ) (ρ : X → X → ℝ) (C n : ℝ)
    (o : X) (r : ℝ) :
    mainRemarkVarDim b ρ C n o r =
      let S := jumpSize b ρ
      let C_θ := (288 : ℝ) ^ (1 / (n + 2)) * ((n + 2) / n)
      let C_nS := 176 * C_θ * S ^ (1 / (n + 2))
      let ϑ := C_nS / (Real.log r) ^ ((n + 3) / (n + 2))
      let ι := 1 / (2 * Real.log (r / (Real.log r) ^ (n + 3)))
      let A_main := Real.exp ((2 : ℝ) ^ (19 * n) * Real.exp 1 * C *
        max 1 ((setSup (weightedDegree b) (intrinsicBall ρ o r)) ^ ϑ))
      n * max 1 (Real.log (((A_main * r) ^ 2 *
        max 1 (setSup (weightedDegree b) (intrinsicBall ρ o (A_main * r)))) ^ (ι + ϑ))) := by
  unfold mainRemarkVarDim; rfl

private lemma tendsto_rpow_neg_zero' {p : ℝ} (hp : 0 < p) :
    Filter.Tendsto (fun t : ℝ ↦ t ^ (-p)) Filter.atTop (nhds 0) := by
  have hc := (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto.comp
    tendsto_inv_atTop_zero
  rw [Real.zero_rpow hp.ne'] at hc
  refine hc.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
  dsimp only [Function.comp_apply]
  rw [Real.rpow_neg ht, Real.inv_rpow ht]

private lemma tendsto_log_log_div_log_zero :
    Filter.Tendsto (fun r : ℝ ↦ Real.log (Real.log r) / Real.log r) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun t : ℝ ↦ Real.log t / t) Filter.atTop (nhds 0) := by
    have hup : Filter.Tendsto (fun t : ℝ ↦ 2 / Real.sqrt t) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_atTop.mpr fun b ↦
        ⟨(max b 0) ^ 2, fun x hx ↦ (le_max_left b 0).trans
          ((Real.sqrt_sq (le_max_right b 0)).symm.trans_le (Real.sqrt_le_sqrt hx))⟩)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht
      exact div_nonneg (Real.log_nonneg ht) (zero_le_one.trans ht)
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht
      have ht_pos : 0 < t := zero_lt_one.trans_le ht
      have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
      have h2 := Real.log_le_sub_one_of_pos hsqrt_pos
      have hsq : Real.log t = 2 * Real.log (Real.sqrt t) := by
        conv_lhs => rw [← Real.mul_self_sqrt ht_pos.le]
        rw [Real.log_mul hsqrt_pos.ne' hsqrt_pos.ne']; ring
      have hdiv_le : Real.log t / t ≤ (2 * Real.sqrt t) / t :=
        div_le_div_of_nonneg_right (by linarith only [h2, hsq]) ht_pos.le
      refine hdiv_le.trans_eq ?_
      conv_lhs => rhs; rw [← Real.mul_self_sqrt ht_pos.le]
      field_simp [hsqrt_pos.ne']
  exact h1.comp Real.tendsto_log_atTop

private lemma tendsto_log_mul_mainRemark_iota_vartheta {s : ℕ → ℝ}
    (hs : Filter.Tendsto s Filter.atTop Filter.atTop) (C_nS : ℝ) :
    Filter.Tendsto
      (fun k : ℕ ↦ Real.log (s k) *
        (1 / (2 * Real.log (s k / (Real.log (s k)) ^ ((1 : ℝ) + 3))) +
          C_nS / (Real.log (s k)) ^ ((1 + 3 : ℝ) / (1 + 2))))
      Filter.atTop (nhds (1 / 2)) := by
  have hlog_div : Filter.Tendsto (fun k : ℕ ↦ Real.log (Real.log (s k)) / Real.log (s k))
      Filter.atTop (nhds 0) := tendsto_log_log_div_log_zero.comp hs
  have hratio : Filter.Tendsto
      (fun k : ℕ ↦ 1 - (4 : ℝ) * (Real.log (Real.log (s k)) / Real.log (s k)))
      Filter.atTop (nhds 1) := by
    simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub (hlog_div.const_mul 4)
  have hterm1 : Filter.Tendsto
      (fun k : ℕ ↦ Real.log (s k) *
        (1 / (2 * Real.log (s k / (Real.log (s k)) ^ ((1 : ℝ) + 3)))))
      Filter.atTop (nhds (1 / 2)) := by
    have hq : Filter.Tendsto
        (fun k : ℕ ↦ 1 / (2 * (1 - 4 * (Real.log (Real.log (s k)) / Real.log (s k)))))
        Filter.atTop (nhds (1 / 2)) := by
      simpa only [mul_one, one_div] using (hratio.const_mul 2).inv₀ (by norm_num)
    refine hq.congr' ?_
    filter_upwards [hs.eventually_gt_atTop (Real.exp (Real.exp 2)),
      hratio.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with k hr hpos
    have hlog_gt1 : 1 < Real.log (s k) := by
      have h1 := Real.log_lt_log (Real.exp_pos _) hr; rw [Real.log_exp] at h1
      have h2 := Real.add_one_le_exp 2; linarith only [h1, h2]
    have hlog_pos : 0 < Real.log (s k) := zero_lt_one.trans hlog_gt1
    have hr_pos : 0 < s k := (Real.exp_pos _).trans hr
    have h13 : (1 : ℝ) + 3 = 4 := by norm_num
    rw [h13, Real.log_div hr_pos.ne' (Real.rpow_pos_of_pos hlog_pos _).ne',
      Real.log_rpow hlog_pos]
    have hnz : 1 - 4 * (Real.log (Real.log (s k)) / Real.log (s k)) ≠ 0 :=
      (by linarith only [Set.mem_Ioi.mp hpos] :
        0 < 1 - 4 * (Real.log (Real.log (s k)) / Real.log (s k))).ne'
    have hlog_ne : Real.log (s k) ≠ 0 := hlog_pos.ne'
    field_simp [hlog_ne, hnz]
  have hterm2 : Filter.Tendsto
      (fun k : ℕ ↦ Real.log (s k) *
        (C_nS / (Real.log (s k)) ^ ((1 + 3 : ℝ) / (1 + 2))))
      Filter.atTop (nhds 0) := by
    have hneg : Filter.Tendsto (fun t : ℝ ↦ C_nS * t ^ (-(1 / 3 : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using
        (tendsto_rpow_neg_zero' (by norm_num : (0 : ℝ) < 1 / 3)).const_mul C_nS
    refine (hneg.comp (Real.tendsto_log_atTop.comp hs)).congr' ?_
    filter_upwards [hs.eventually_gt_atTop (Real.exp 1)] with k hk
    dsimp only [Function.comp_apply]
    have hlog_pos : 0 < Real.log (s k) := by
      have h1 := Real.log_lt_log (Real.exp_pos 1) hk; rw [Real.log_exp] at h1
      exact zero_lt_one.trans h1
    rw [div_eq_mul_inv C_nS _, mul_left_comm]
    congr 1
    rw [← Real.rpow_neg hlog_pos.le]
    conv_rhs => lhs; rw [← Real.rpow_one (Real.log (s k))]
    rw [← Real.rpow_add hlog_pos]
    congr 1; norm_num
  have hadd := hterm1.add hterm2
  rw [add_zero] at hadd
  refine hadd.congr fun k ↦ ?_
  ring

/-- **Oscillating $O(r^4)$ counterexample to `Remark 1.8` (`main.tex:465`)**: on
$(\mathbb{Z} \times \mathrm{Bool}, b_{W_{\mathrm{osc}}}, 1)$, global $FK(1, 1/576, 1)$, global
$(G), (L), (V)$, unconditional global converse `FaberKrahnFrom` (`countingConvScaleA`), and
uniform degree growth $\|\deg\|_{B_o(r)} \le 2 r^4$ all hold, yet $\lim_{r \to \infty} n'_o(r)$
**fails to exist** (oscillating between $3$ at $R_{2m}$ and $1$ at $R_{2m+1}$) for **both**
the repaired dimension `convVarDim` and the literal `main.tex:434` formula `mainRemarkVarDim`. -/
theorem exists_oscillating_polyDegreeGrowth_no_dim_limit :
    let hW := half_le_oscLeafWeight
    let b := intBoolWeight oscLeafWeight
    let m : ℤ × Bool → ℝ := fun _ ↦ 1
    let ρ := intBoolDist oscLeafWeight hW
    let o : ℤ × Bool := (0, false)
    let C_cnt := countingFwdConst 1 (1 / 576) 1
    let A_cnt := countingConvScaleA b ρ 289 C_cnt 1
    let n'_o : ℝ → ℝ := fun r ↦ convVarDim b m ρ 289 A_cnt (fun _ _ ↦ 1) o r
    let n'_main : ℝ → ℝ := fun r ↦ mainRemarkVarDim b ρ C_cnt 1 o r
    IsIntrinsicPathMetric b m ρ ∧
      jumpSize b ρ = 1 ∧
      intrinsicDiam ρ = ⊤ ∧
      (∀ r : ℝ, 1 ≤ r → setSup (weightedDegree b) (intrinsicBall ρ o r) ≤ 2 * r ^ (4 : ℝ)) ∧
      FaberKrahnFrom b m ρ (8 * varScaleThreshold 289 4)
        (convVarConst ρ 289 A_cnt (fun _ _ ↦ C_cnt) (fun _ _ ↦ 1))
        (convVarDim b m ρ 289 A_cnt (fun _ _ ↦ 1)) Set.univ ∧
      Filter.Tendsto (fun k : ℕ ↦ n'_o (oscRadius (2 * k) : ℝ)) Filter.atTop (nhds 3) ∧
      Filter.Tendsto (fun k : ℕ ↦ n'_o (oscRadius (2 * k + 1) : ℝ)) Filter.atTop (nhds 1) ∧
      (¬ ∃ L : ℝ, Filter.Tendsto n'_o Filter.atTop (nhds L)) ∧
      (¬ ∃ L : ℝ, Filter.Tendsto n'_main Filter.atTop (nhds L)) := by
  intro hW b m ρ o C_cnt A_cnt n'_o n'_main
  obtain ⟨hG, hS, hdiam, ⟨hC_ge, hGB_cnt, hLR_cnt, hVD_cnt⟩, _, _, _⟩ :=
    intBool_counting_and_general_characterization hW
  have hdeg_poly : ∀ r : ℝ, 1 ≤ r →
      setSup (weightedDegree b) (intrinsicBall ρ o r) ≤ 2 * r ^ (4 : ℝ) :=
    fun r hr ↦ setSup_weightedDegree_osc_poly_le hr
  obtain ⟨hFK_conv, ⟨R_star, _, hA_bdd⟩, _, _, _⟩ :=
    faberKrahn_converse_polyDegreeGrowth_counting hG hdiam o
      (by rw [countingFwdThreshold_def, hS]; norm_num) (zero_lt_one.trans_le hC_ge) one_pos
      (by norm_num) hdeg_poly (by rw [hS]; exact hGB_cnt) hLR_cnt (by rw [hS]; exact hVD_cnt)
  rw [show (1 + 3 : ℝ) = 4 by norm_num] at hFK_conv
  let ev_seq : ℕ → ℝ := fun k ↦ (oscRadius (2 * k) : ℝ)
  let od_seq : ℕ → ℝ := fun k ↦ (oscRadius (2 * k + 1) : ℝ)
  have hev_top : Filter.Tendsto ev_seq Filter.atTop Filter.atTop :=
    tendsto_oscRadius_atTop.comp (Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩)
  have hod_top : Filter.Tendsto od_seq Filter.atTop Filter.atTop :=
    tendsto_oscRadius_atTop.comp (Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩)
  have hev_log_deg : Filter.Tendsto
      (fun r : ℝ ↦ Real.log (max 1 (setSup (weightedDegree b) (intrinsicBall ρ o r))) /
        Real.log r)
      (Filter.map ev_seq Filter.atTop) (nhds 4) := by
    rw [Filter.tendsto_map'_iff]
    let up : ℕ → ℝ := fun k ↦ 4 + Real.log 2 / Real.log (ev_seq k)
    have hup : Filter.Tendsto up Filter.atTop (nhds 4) := by
      have h0 : Filter.Tendsto (fun k : ℕ ↦ Real.log 2 / Real.log (ev_seq k)) Filter.atTop
          (nhds 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp hev_top)
      simpa only [up, add_zero] using tendsto_const_nhds.add h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [Filter.eventually_atTop.mpr ⟨0, fun k _ ↦
        (by dsimp only [ev_seq]; exact_mod_cast hundred_le_oscRadius (2 * k) :
          (100 : ℝ) ≤ ev_seq k)⟩] with k hk100
      dsimp only [Function.comp_apply]
      have hlog_pos : 0 < Real.log (ev_seq k) := Real.log_pos (by linarith only [hk100])
      have hmem : ((oscRadius (2 * k) : ℤ), false) ∈ intrinsicBall ρ o (ev_seq k) := by
        rw [mem_intrinsicBall_intBool_false]
        simp [ev_seq, abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ _)]
      have hdeg_ev : (ev_seq k) ^ 4 ≤
          max 1 (setSup (weightedDegree b) (intrinsicBall ρ o (ev_seq k))) := by
        have h1 : weightedDegree b ((oscRadius (2 * k) : ℤ), false) = (ev_seq k) ^ 4 + 1 / 2 := by
          rw [weightedDegree_intBoolWeight_false, oscLeafWeight_at_even]
        have h2 : weightedDegree b ((oscRadius (2 * k) : ℤ), false) ≤
            setSup (weightedDegree b) (intrinsicBall ρ o (ev_seq k)) :=
          (le_abs_self _).trans (abs_le_setSup_of_finite (hG.hballs _ _) hmem)
        exact (by linarith only [h1, h2] :
          (ev_seq k) ^ 4 ≤ setSup (weightedDegree b) (intrinsicBall ρ o (ev_seq k))).trans
          (le_max_right 1 _)
      have hlog_ge : 4 * Real.log (ev_seq k) ≤
          Real.log (max 1 (setSup (weightedDegree b) (intrinsicBall ρ o (ev_seq k)))) := by
        have h1 := Real.log_le_log (pow_pos (by linarith only [hk100]) 4) hdeg_ev
        rwa [Real.log_pow, Nat.cast_ofNat] at h1
      exact (le_div_iff₀ hlog_pos).mpr (by linarith only [hlog_ge])
    · filter_upwards [Filter.eventually_atTop.mpr ⟨0, fun k _ ↦
        (by dsimp only [ev_seq]; exact_mod_cast hundred_le_oscRadius (2 * k) :
          (100 : ℝ) ≤ ev_seq k)⟩] with k hk100
      dsimp only [Function.comp_apply, up]
      have hr1 : 1 ≤ ev_seq k := (by norm_num : (1 : ℝ) ≤ 100).trans hk100
      have hlog_pos : 0 < Real.log (ev_seq k) := Real.log_pos (by linarith only [hk100])
      have hbd := hdeg_poly (ev_seq k) hr1
      have hmax : max 1 (setSup (weightedDegree b) (intrinsicBall ρ o (ev_seq k))) ≤
          2 * (ev_seq k) ^ 4 := by
        have h2r : 1 ≤ 2 * (ev_seq k) ^ 4 := by
          have : 1 ≤ (ev_seq k) ^ 4 := one_le_pow₀ hr1; linarith only [this]
        have hr4 : (ev_seq k) ^ (4 : ℝ) = (ev_seq k) ^ 4 := by
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact max_le h2r (hr4 ▸ hbd)
      have hlog_le := Real.log_le_log (zero_lt_one.trans_le (le_max_left 1 _)) hmax
      rw [Real.log_mul two_ne_zero (pow_pos (by linarith only [hk100]) 4).ne', Real.log_pow,
        Nat.cast_ofNat] at hlog_le
      rw [div_le_iff₀ hlog_pos]
      have hlog_ne : Real.log (ev_seq k) ≠ 0 := hlog_pos.ne'
      calc Real.log (max 1 (setSup (weightedDegree b) (intrinsicBall ρ o (ev_seq k))))
          ≤ Real.log 2 + 4 * Real.log (ev_seq k) := hlog_le
        _ = (4 + Real.log 2 / Real.log (ev_seq k)) * Real.log (ev_seq k) := by
            field_simp [hlog_ne]; ring
  have hodd_ball_deg_le : ∀ (m_idx : ℕ) {R_rad : ℝ},
      R_rad < (oscRadius (2 * m_idx + 2) : ℝ) →
      setSup (weightedDegree b) (intrinsicBall ρ o R_rad) ≤
        (oscRadius (2 * m_idx) : ℝ) ^ 4 + 1 / 2 := by
    intro m_idx R_rad hR_lt
    rw [setSup_def]
    rcases (intrinsicBall ρ o R_rad).eq_empty_or_nonempty with hEmp | ⟨z₀, hz₀⟩
    · rw [hEmp, Set.image_empty, Real.sSup_empty]; positivity
    · refine csSup_le ⟨|weightedDegree b z₀|, z₀, hz₀, rfl⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      dsimp only; rw [abs_of_nonneg (weightedDegree_nonneg hG.hb x)]
      have hfst : |(x.1 : ℝ)| ≤ R_rad := by
        have := abs_fst_le_of_mem_intBool_ball half_le_oscLeafWeight hx
        simpa only [Int.cast_zero, zero_sub, abs_neg] using this
      have hx_lt_r2 : (x.1.natAbs : ℝ) < (oscRadius (2 * m_idx + 2) : ℝ) := by
        calc (x.1.natAbs : ℝ) = |(x.1 : ℝ)| := (Nat.cast_natAbs x.1).trans Int.cast_abs
          _ ≤ R_rad := hfst
          _ < (oscRadius (2 * m_idx + 2) : ℝ) := hR_lt
      have hx_lt_nat : x.1.natAbs < oscRadius (2 * m_idx + 2) := by exact_mod_cast hx_lt_r2
      have hW_le : oscLeafWeight x.1 ≤ (oscRadius (2 * m_idx) : ℝ) ^ 4 := by
        classical
        unfold oscLeafWeight
        split_ifs with hEx
        · obtain ⟨m', hm'⟩ := hEx
          have hlt' : oscRadius (2 * m') < oscRadius (2 * m_idx + 2) := hm' ▸ hx_lt_nat
          have hm'_lt : 2 * m' < 2 * m_idx + 2 := by
            by_contra hnot
            exact absurd ((oscRadius_strictMono.monotone (not_lt.mp hnot)).trans_lt hlt')
              (lt_irrefl _)
          have hm'_le : 2 * m' ≤ 2 * m_idx := by omega
          have hosc_le : (oscRadius (2 * m') : ℝ) ≤ (oscRadius (2 * m_idx) : ℝ) :=
            Nat.cast_le.mpr (oscRadius_strictMono.monotone hm'_le)
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) (hm' ▸ hosc_le) 4
        · have h100 : (100 : ℝ) ≤ (oscRadius (2 * m_idx) : ℝ) :=
            by exact_mod_cast hundred_le_oscRadius (2 * m_idx)
          have h4 : (100 : ℝ) ^ 4 ≤ (oscRadius (2 * m_idx) : ℝ) ^ 4 :=
            pow_le_pow_left₀ (by norm_num) h100 4
          linarith only [h4]
      exact (weightedDegree_intBoolWeight_le (W := oscLeafWeight) x).trans
        (by linarith only [hW_le])
  have hod_log_deg : Filter.Tendsto
      (fun r : ℝ ↦ Real.log (max 1 (setSup (weightedDegree b) (intrinsicBall ρ o r))) /
        Real.log r)
      (Filter.map od_seq Filter.atTop) (nhds 0) := by
    rw [Filter.tendsto_map'_iff]
    let up : ℕ → ℝ := fun k ↦ Real.log 2 / Real.log (od_seq k) + 4 / (2 * (k : ℝ) + 10)
    have hup : Filter.Tendsto up Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun k : ℕ ↦ Real.log 2 / Real.log (od_seq k)) Filter.atTop
          (nhds 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp hod_top)
      have h2 : Filter.Tendsto (fun k : ℕ ↦ (4 : ℝ) / (2 * (k : ℝ) + 10)) Filter.atTop
          (nhds 0) :=
        tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_atTop.mpr fun B ↦
          ⟨Nat.ceil (max B 0), fun k hk ↦ by
            have := (Nat.le_ceil (max B 0)).trans (Nat.cast_le.mpr hk)
            linarith only [le_max_left B 0, le_max_right B 0, this]⟩)
      simpa only [up, add_zero] using h1.add h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [Filter.eventually_atTop.mpr ⟨0, fun k _ ↦
        (by dsimp only [od_seq]; exact_mod_cast hundred_le_oscRadius (2 * k + 1) :
          (100 : ℝ) ≤ od_seq k)⟩] with k hk100
      dsimp only [Function.comp_apply]
      have hlog_pos : 0 < Real.log (od_seq k) := Real.log_pos (by linarith only [hk100])
      exact div_nonneg (Real.log_nonneg (le_max_left 1 _)) hlog_pos.le
    · filter_upwards [Filter.eventually_atTop.mpr ⟨0, fun k _ ↦
        (by dsimp only [od_seq]; exact_mod_cast hundred_le_oscRadius (2 * k + 1) :
          (100 : ℝ) ≤ od_seq k)⟩] with k hk100
      dsimp only [Function.comp_apply, up]
      have hlt_next : od_seq k < (oscRadius (2 * k + 2) : ℝ) := by
        dsimp only [od_seq]; exact_mod_cast oscRadius_strictMono (by omega : 2 * k + 1 < 2 * k + 2)
      have hbd := hodd_ball_deg_le k hlt_next
      have heven_ge : (100 : ℝ) ≤ (oscRadius (2 * k) : ℝ) :=
        by exact_mod_cast hundred_le_oscRadius (2 * k)
      have hmax_le : max 1 (setSup (weightedDegree b) (intrinsicBall ρ o (od_seq k))) ≤
          2 * (oscRadius (2 * k) : ℝ) ^ 4 := by
        have he4 : 1 ≤ (oscRadius (2 * k) : ℝ) ^ 4 :=
          one_le_pow₀ ((by norm_num : (1 : ℝ) ≤ 100).trans heven_ge)
        exact max_le (by linarith only [he4]) (by linarith only [hbd, he4])
      have hod_eq : od_seq k = (oscRadius (2 * k) : ℝ) ^ (2 * k + 10) := by
        dsimp only [od_seq]
        rw [oscRadius_succ]; push_cast; rfl
      have hlog_od : Real.log (od_seq k) =
          (2 * (k : ℝ) + 10) * Real.log (oscRadius (2 * k) : ℝ) := by
        rw [hod_eq, Real.log_pow]; push_cast; ring
      have hlog_od_pos : 0 < Real.log (od_seq k) := Real.log_pos (by linarith only [hk100])
      have hlog_le := Real.log_le_log (zero_lt_one.trans_le (le_max_left 1 _)) hmax_le
      rw [Real.log_mul two_ne_zero (pow_pos (by linarith only [heven_ge]) 4).ne', Real.log_pow,
        Nat.cast_ofNat] at hlog_le
      rw [div_le_iff₀ hlog_od_pos, add_mul, div_mul_cancel₀ _ hlog_od_pos.ne', hlog_od]
      have h4_eq : (4 : ℝ) / (2 * (k : ℝ) + 10) *
          ((2 * (k : ℝ) + 10) * Real.log (oscRadius (2 * k) : ℝ)) =
          4 * Real.log (oscRadius (2 * k) : ℝ) := by
        have hk10 : 2 * (k : ℝ) + 10 ≠ 0 := by positivity
        field_simp [hk10]
      linarith only [hlog_le, h4_eq]
  have hev_tend := tendsto_convVarDim_of_deg_log_tendsto hG.isPseudometric o (R := 289)
    (n := 1) (k₀ := 4) (A := A_cnt) (R_b := R_star)
    (A_max := polyDegConstScaleA (max 1 C_cnt) 1) hev_top (by norm_num) one_pos (by norm_num)
    (fun r _ ↦ one_le_countingConvScaleA b ρ 289 C_cnt 1 o r) (fun r hr ↦ (hA_bdd r hr).2)
    hev_log_deg
  norm_num at hev_tend
  have hod_tend := tendsto_convVarDim_of_deg_log_tendsto hG.isPseudometric o (R := 289)
    (n := 1) (k₀ := 0) (A := A_cnt) (R_b := R_star)
    (A_max := polyDegConstScaleA (max 1 C_cnt) 1) hod_top (by norm_num) one_pos le_rfl
    (fun r _ ↦ one_le_countingConvScaleA b ρ 289 C_cnt 1 o r) (fun r hr ↦ (hA_bdd r hr).2)
    hod_log_deg
  norm_num at hod_tend
  have hno_lim : ¬ ∃ L : ℝ, Filter.Tendsto n'_o Filter.atTop (nhds L) := by
    rintro ⟨L, hL⟩
    have hL3 : L = 3 := tendsto_nhds_unique (hL.comp hev_top) hev_tend
    have hL1 : L = 1 := tendsto_nhds_unique (hL.comp hod_top) hod_tend
    linarith only [hL3, hL1]
  let C_θ := (288 : ℝ) ^ (1 / (1 + 2 : ℝ)) * ((1 + 2 : ℝ) / 1)
  let C_nS := 176 * C_θ * (1 : ℝ) ^ (1 / (1 + 2 : ℝ))
  have hι_lim_ev := tendsto_log_mul_mainRemark_iota_vartheta hev_top C_nS
  have hι_lim_od := tendsto_log_mul_mainRemark_iota_vartheta hod_top C_nS
  have hmain_ev : ∀ᶠ k : ℕ in Filter.atTop, (5 / 2 : ℝ) ≤ n'_main (ev_seq k) := by
    filter_upwards [hev_top.eventually_ge_atTop (Real.exp (Real.exp 2)),
      hι_lim_ev.eventually (Ici_mem_nhds (by norm_num : (5 / 12 : ℝ) < 1 / 2))] with k hk hι_ge
    have hlog_pos : 0 < Real.log (ev_seq k) := by
      have h1 : Real.exp 2 < ev_seq k := lt_of_lt_of_le (Real.exp_lt_exp.mpr (by
        linarith [Real.add_one_le_exp (2 : ℝ)])) hk
      have h2 := Real.log_lt_log (Real.exp_pos 2) h1; rw [Real.log_exp] at h2; linarith only [h2]
    have h1 : 1 ≤ ev_seq k := (by linarith [Real.add_one_le_exp (2 : ℝ)] :
      (1 : ℝ) ≤ Real.exp 2).trans (lt_of_lt_of_le (Real.exp_lt_exp.mpr (by
        linarith [Real.add_one_le_exp (2 : ℝ)])) hk).le
    dsimp only [n'_main]; rw [mainRemarkVarDim_def, hS]
    let ϑ := C_nS / (Real.log (ev_seq k)) ^ (((1 : ℝ) + 3) / (1 + 2))
    let ι := 1 / (2 * Real.log (ev_seq k / (Real.log (ev_seq k)) ^ ((1 : ℝ) + 3)))
    let A_m := Real.exp ((2 : ℝ) ^ (19 * (1 : ℝ)) * Real.exp 1 * C_cnt *
      max 1 ((setSup (weightedDegree b) (intrinsicBall ρ o (ev_seq k))) ^ ϑ))
    have hAm_ge_1 : 1 ≤ A_m := Real.one_le_exp (by positivity)
    have hmem : ((oscRadius (2 * k) : ℤ), false) ∈ intrinsicBall ρ o (A_m * ev_seq k) := by
      rw [mem_intrinsicBall_intBool_false]
      simpa only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ _)] using
        (le_mul_of_one_le_left (zero_le_one.trans h1) hAm_ge_1 : ev_seq k ≤ A_m * ev_seq k)
    have hdeg_ge : (ev_seq k) ^ 4 ≤
        max 1 (setSup (weightedDegree b) (intrinsicBall ρ o (A_m * ev_seq k))) := by
      have hdeg1 : weightedDegree b ((oscRadius (2 * k) : ℤ), false) = (ev_seq k) ^ 4 + 1 / 2 := by
        rw [weightedDegree_intBoolWeight_false, oscLeafWeight_at_even]
      have hdeg2 : weightedDegree b ((oscRadius (2 * k) : ℤ), false) ≤
          setSup (weightedDegree b) (intrinsicBall ρ o (A_m * ev_seq k)) :=
        (le_abs_self _).trans (abs_le_setSup_of_finite (hG.hballs _ _) hmem)
      exact (by linarith only [hdeg1, hdeg2] :
        (ev_seq k) ^ 4 ≤ setSup (weightedDegree b) (intrinsicBall ρ o (A_m * ev_seq k))).trans
        (le_max_right 1 _)
    have hbase_ge : (ev_seq k) ^ 6 ≤ (A_m * ev_seq k) ^ 2 *
        max 1 (setSup (weightedDegree b) (intrinsicBall ρ o (A_m * ev_seq k))) := by
      have hsq : (ev_seq k) ^ 2 ≤ (A_m * ev_seq k) ^ 2 :=
        pow_le_pow_left₀ (zero_le_one.trans h1) (le_mul_of_one_le_left (zero_le_one.trans h1)
          hAm_ge_1) 2
      calc (ev_seq k) ^ 6 = (ev_seq k) ^ 2 * (ev_seq k) ^ 4 := by ring
        _ ≤ (A_m * ev_seq k) ^ 2 *
              max 1 (setSup (weightedDegree b) (intrinsicBall ρ o (A_m * ev_seq k))) :=
            mul_le_mul hsq hdeg_ge (pow_nonneg (zero_le_one.trans h1) 4) (by positivity)
    have hlog_ge : 6 * Real.log (ev_seq k) ≤
        Real.log ((A_m * ev_seq k) ^ 2 *
          max 1 (setSup (weightedDegree b) (intrinsicBall ρ o (A_m * ev_seq k)))) := by
      have h := Real.log_le_log (pow_pos (zero_lt_one.trans_le h1) 6) hbase_ge
      rwa [Real.log_pow, Nat.cast_ofNat] at h
    have hpos_base : 0 < (A_m * ev_seq k) ^ 2 *
        max 1 (setSup (weightedDegree b) (intrinsicBall ρ o (A_m * ev_seq k))) :=
      lt_of_lt_of_le (pow_pos (zero_lt_one.trans_le h1) 6) hbase_ge
    have hprod512 : (5 / 12 : ℝ) ≤ Real.log (ev_seq k) * (ι + ϑ) := by
      dsimp only [ι, ϑ]; exact Set.mem_Ici.mp hι_ge
    have hι_nn : 0 ≤ ι + ϑ :=
      nonneg_of_mul_nonneg_right (by linarith only [hprod512]) hlog_pos
    rw [one_mul, Real.log_rpow hpos_base]
    have hprod_ge : (5 / 2 : ℝ) ≤ (ι + ϑ) *
        Real.log ((A_m * ev_seq k) ^ 2 *
          max 1 (setSup (weightedDegree b) (intrinsicBall ρ o (A_m * ev_seq k)))) := by
      have h1' : 6 * (Real.log (ev_seq k) * (ι + ϑ)) ≤
          (ι + ϑ) * Real.log ((A_m * ev_seq k) ^ 2 *
            max 1 (setSup (weightedDegree b) (intrinsicBall ρ o (A_m * ev_seq k)))) := by
        calc 6 * (Real.log (ev_seq k) * (ι + ϑ))
            = (ι + ϑ) * (6 * Real.log (ev_seq k)) := by ring
          _ ≤ (ι + ϑ) * Real.log ((A_m * ev_seq k) ^ 2 *
                max 1 (setSup (weightedDegree b) (intrinsicBall ρ o (A_m * ev_seq k)))) :=
              mul_le_mul_of_nonneg_left hlog_ge hι_nn
      linarith only [h1', hprod512]
    exact hprod_ge.trans (le_max_right 1 _)
  have hmain_od : ∀ᶠ k : ℕ in Filter.atTop, n'_main (od_seq k) ≤ (3 / 2 : ℝ) := by
    let A_top := Real.exp ((2 : ℝ) ^ (19 * (1 : ℝ)) * Real.exp 1 * C_cnt * 2)
    have hϑ_deg : ∀ᶠ r : ℝ in Filter.atTop,
        max 1 ((setSup (weightedDegree b) (intrinsicBall ρ o r)) ^
          (C_nS / (Real.log r) ^ (((1 : ℝ) + 3) / (1 + 2)))) ≤ 2 := by
      have hlim : Filter.Tendsto
          (fun r : ℝ ↦ (C_nS / (Real.log r) ^ (((1 : ℝ) + 3) / (1 + 2))) *
            (Real.log 2 + 4 * Real.log r))
          Filter.atTop (nhds 0) := by
        have ht1 : Filter.Tendsto (fun t : ℝ ↦ C_nS * Real.log 2 * t ^ (-(4 / 3 : ℝ)))
            Filter.atTop (nhds 0) := by
          simpa only [mul_zero] using
            (tendsto_rpow_neg_zero' (by norm_num : (0 : ℝ) < 4 / 3)).const_mul (C_nS * Real.log 2)
        have ht2 : Filter.Tendsto (fun t : ℝ ↦ 4 * C_nS * t ^ (-(1 / 3 : ℝ)))
            Filter.atTop (nhds 0) := by
          simpa only [mul_zero] using
            (tendsto_rpow_neg_zero' (by norm_num : (0 : ℝ) < 1 / 3)).const_mul (4 * C_nS)
        have hsum : Filter.Tendsto (fun t : ℝ ↦ C_nS * Real.log 2 * t ^ (-(4 / 3 : ℝ)) +
            4 * C_nS * t ^ (-(1 / 3 : ℝ))) Filter.atTop (nhds 0) := by
          simpa only [add_zero] using ht1.add ht2
        refine (hsum.comp Real.tendsto_log_atTop).congr' ?_
        filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with r hr
        dsimp only [Function.comp_apply]
        have hl := Real.log_pos hr
        rw [show (((1 : ℝ) + 3) / (1 + 2)) = (4 / 3 : ℝ) by norm_num, div_eq_mul_inv C_nS _,
          ← Real.rpow_neg hl.le, mul_add]
        have h_add : C_nS * (Real.log r) ^ (-(4 / 3 : ℝ)) * (4 * Real.log r) =
            4 * C_nS * (Real.log r) ^ (-(1 / 3 : ℝ)) := by
          calc C_nS * (Real.log r) ^ (-(4 / 3 : ℝ)) * (4 * Real.log r)
              = 4 * C_nS * ((Real.log r) ^ (-(4 / 3 : ℝ)) * (Real.log r) ^ (1 : ℝ)) := by
                rw [Real.rpow_one]; ring
            _ = 4 * C_nS * (Real.log r) ^ (-(1 / 3 : ℝ)) := by
                rw [← Real.rpow_add hl]; congr 2; norm_num
        rw [h_add]; ring
      have hexp := (Real.continuous_exp.tendsto 0).comp hlim
      simp only [Real.exp_zero] at hexp
      filter_upwards [Filter.eventually_ge_atTop (Real.exp 1),
        hexp.eventually (Iic_mem_nhds (by norm_num : (1 : ℝ) < 2))] with r hr hle2
      have hr1 : 1 ≤ r :=
        (by linarith [Real.add_one_le_exp (1 : ℝ)] : (1 : ℝ) ≤ Real.exp 1).trans hr
      have hsup_nn : 0 ≤ setSup (weightedDegree b) (intrinsicBall ρ o r) := setSup_nonneg _ _
      have hmax_sup_le : max 1 (setSup (weightedDegree b) (intrinsicBall ρ o r)) ≤ 2 * r ^ 4 := by
        have h1 : (1 : ℝ) ≤ 2 * r ^ 4 := by
          have hpow : 1 ≤ r ^ 4 := one_le_pow₀ hr1; linarith only [hpow]
        have hr4 : r ^ (4 : ℝ) = r ^ 4 := by
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact max_le h1 (hr4 ▸ hdeg_poly r hr1)
      have hlog_nn : 0 ≤ Real.log r := Real.log_nonneg hr1
      have hϑ_nn : 0 ≤ C_nS / (Real.log r) ^ (((1 : ℝ) + 3) / (1 + 2)) :=
        div_nonneg (by dsimp only [C_nS, C_θ]; positivity) (by positivity)
      have hrpow_le : (setSup (weightedDegree b) (intrinsicBall ρ o r)) ^
          (C_nS / (Real.log r) ^ (((1 : ℝ) + 3) / (1 + 2))) ≤ 2 := by
        calc (setSup (weightedDegree b) (intrinsicBall ρ o r)) ^
              (C_nS / (Real.log r) ^ (((1 : ℝ) + 3) / (1 + 2)))
            ≤ (2 * r ^ 4) ^ (C_nS / (Real.log r) ^ (((1 : ℝ) + 3) / (1 + 2))) :=
              Real.rpow_le_rpow hsup_nn ((le_max_right 1 _).trans hmax_sup_le) hϑ_nn
          _ = Real.exp ((C_nS / (Real.log r) ^ (((1 : ℝ) + 3) / (1 + 2))) *
                (Real.log 2 + 4 * Real.log r)) := by
              rw [Real.rpow_def_of_pos (by positivity : 0 < 2 * r ^ 4),
                Real.log_mul two_ne_zero (pow_pos (zero_lt_one.trans_le hr1) 4).ne',
                Real.log_pow, Nat.cast_ofNat, mul_comm]
          _ ≤ 2 := hle2
      exact max_le (by norm_num) hrpow_le
    have hprod_od : Filter.Tendsto (fun k : ℕ ↦
        (Real.log (2 * A_top ^ 2) / Real.log (od_seq k) + 2 +
          4 / (2 * (k : ℝ) + 10)) *
        (Real.log (od_seq k) *
          (1 / (2 * Real.log (od_seq k / (Real.log (od_seq k)) ^ ((1 : ℝ) + 3))) +
            C_nS / (Real.log (od_seq k)) ^ ((1 + 3 : ℝ) / (1 + 2)))))
        Filter.atTop (nhds 1) := by
      have h1 : Filter.Tendsto (fun k : ℕ ↦ Real.log (2 * A_top ^ 2) / Real.log (od_seq k) + 2 +
          4 / (2 * (k : ℝ) + 10)) Filter.atTop (nhds (0 + 2 + 0)) := by
        have ht1 : Filter.Tendsto (fun k : ℕ ↦ Real.log (2 * A_top ^ 2) / Real.log (od_seq k))
            Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp hod_top)
        have ht2 : Filter.Tendsto (fun k : ℕ ↦ (4 : ℝ) / (2 * (k : ℝ) + 10)) Filter.atTop
            (nhds 0) :=
          tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_atTop.mpr fun B ↦
            ⟨Nat.ceil (max B 0), fun k hk ↦ by
              have := (Nat.le_ceil (max B 0)).trans (Nat.cast_le.mpr hk)
              linarith only [le_max_left B 0, le_max_right B 0, this]⟩)
        exact (ht1.add tendsto_const_nhds).add ht2
      simpa only [zero_add, add_zero, show (2 : ℝ) * (1 / 2) = 1 by ring] using h1.mul hι_lim_od
    filter_upwards [hod_top.eventually_ge_atTop (max A_top (Real.exp (Real.exp 2))),
      hod_top.eventually hϑ_deg,
      hι_lim_od.eventually (Ici_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      hprod_od.eventually (Iic_mem_nhds (by norm_num : (1 : ℝ) < 3 / 2))]
      with k hk hϑk hι_nn_k hprod_le
    have hk_A : A_top ≤ od_seq k := (le_max_left _ _).trans hk
    have hk_exp : Real.exp (Real.exp 2) ≤ od_seq k := (le_max_right _ _).trans hk
    have hlog_pos : 0 < Real.log (od_seq k) := by
      have h1 : Real.exp 2 < od_seq k := lt_of_lt_of_le (Real.exp_lt_exp.mpr (by
        linarith [Real.add_one_le_exp (2 : ℝ)])) hk_exp
      have h2 := Real.log_lt_log (Real.exp_pos 2) h1; rw [Real.log_exp] at h2; linarith only [h2]
    dsimp only [n'_main]; rw [mainRemarkVarDim_def, hS]
    let ϑ := C_nS / (Real.log (od_seq k)) ^ (((1 : ℝ) + 3) / (1 + 2))
    let ι := 1 / (2 * Real.log (od_seq k / (Real.log (od_seq k)) ^ ((1 : ℝ) + 3)))
    let A_m := Real.exp ((2 : ℝ) ^ (19 * (1 : ℝ)) * Real.exp 1 * C_cnt *
      max 1 ((setSup (weightedDegree b) (intrinsicBall ρ o (od_seq k))) ^ ϑ))
    have hAm_ge_1 : 1 ≤ A_m := Real.one_le_exp (by positivity)
    have hCcnt_nn : 0 ≤ C_cnt := zero_le_one.trans (one_le_countingFwdConst _ _ _)
    have hAm_le_top : A_m ≤ A_top := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hϑk (by positivity))
    have hnext_eq : (oscRadius (2 * k + 2) : ℝ) = (od_seq k) ^ (2 * k + 11) := by
      dsimp only [od_seq]; rw [oscRadius_succ]; push_cast; rfl
    have hod_ge_100 : (100 : ℝ) ≤ od_seq k := by
      dsimp only [od_seq]; exact_mod_cast hundred_le_oscRadius (2 * k + 1)
    have hlt_r2 : A_m * od_seq k < (oscRadius (2 * k + 2) : ℝ) := by
      have hod_gt_1 : 1 < od_seq k := by linarith only [hod_ge_100]
      have hsq : od_seq k * od_seq k < (od_seq k) ^ (2 * k + 11) := by
        rw [← sq]; exact pow_lt_pow_right₀ hod_gt_1 (by omega)
      calc A_m * od_seq k ≤ A_top * od_seq k :=
            mul_le_mul_of_nonneg_right hAm_le_top (by positivity)
        _ ≤ od_seq k * od_seq k := mul_le_mul_of_nonneg_right hk_A (by positivity)
        _ < (oscRadius (2 * k + 2) : ℝ) := hnext_eq ▸ hsq
    have hbd := hodd_ball_deg_le k hlt_r2
    have heven_ge : (100 : ℝ) ≤ (oscRadius (2 * k) : ℝ) :=
      by exact_mod_cast hundred_le_oscRadius (2 * k)
    have hmax_deg : max 1 (setSup (weightedDegree b) (intrinsicBall ρ o (A_m * od_seq k))) ≤
        2 * (oscRadius (2 * k) : ℝ) ^ 4 := by
      have he4 : 1 ≤ (oscRadius (2 * k) : ℝ) ^ 4 :=
        one_le_pow₀ ((by norm_num : (1 : ℝ) ≤ 100).trans heven_ge)
      exact max_le (by linarith only [he4]) (by linarith only [hbd, he4])
    have hbase_le : (A_m * od_seq k) ^ 2 *
        max 1 (setSup (weightedDegree b) (intrinsicBall ρ o (A_m * od_seq k))) ≤
        (2 * A_top ^ 2) * (od_seq k) ^ 2 * (oscRadius (2 * k) : ℝ) ^ 4 := by
      have hsq : (A_m * od_seq k) ^ 2 ≤ A_top ^ 2 * (od_seq k) ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hAm_le_top
          (by positivity)) 2
      have h1 := mul_le_mul hsq hmax_deg (by positivity) (by positivity)
      linarith only [h1]
    have hpos_base : 0 < (A_m * od_seq k) ^ 2 *
        max 1 (setSup (weightedDegree b) (intrinsicBall ρ o (A_m * od_seq k))) :=
      mul_pos (pow_pos (mul_pos (zero_lt_one.trans_le hAm_ge_1) (by linarith only [hod_ge_100])) 2)
        (zero_lt_one.trans_le (le_max_left 1 _))
    have hlog_base_le : Real.log ((A_m * od_seq k) ^ 2 *
          max 1 (setSup (weightedDegree b) (intrinsicBall ρ o (A_m * od_seq k)))) ≤
        Real.log (2 * A_top ^ 2) + 2 * Real.log (od_seq k) +
          4 * Real.log (oscRadius (2 * k) : ℝ) := by
      have h1 := Real.log_le_log hpos_base hbase_le
      have hrhs : Real.log ((2 * A_top ^ 2) * (od_seq k) ^ 2 * (oscRadius (2 * k) : ℝ) ^ 4) =
          Real.log (2 * A_top ^ 2) + 2 * Real.log (od_seq k) +
            4 * Real.log (oscRadius (2 * k) : ℝ) := by
        rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
        push_cast; ring
      exact h1.trans_eq hrhs
    have hod_eq : od_seq k = (oscRadius (2 * k) : ℝ) ^ (2 * k + 10) := by
      dsimp only [od_seq]; rw [oscRadius_succ]; push_cast; rfl
    have hlog_od : Real.log (od_seq k) =
        (2 * (k : ℝ) + 10) * Real.log (oscRadius (2 * k) : ℝ) := by
      rw [hod_eq, Real.log_pow]; push_cast; ring
    have hk10 : (2 * (k : ℝ) + 10) ≠ 0 := by positivity
    have hlog_factor : Real.log (2 * A_top ^ 2) + 2 * Real.log (od_seq k) +
          4 * Real.log (oscRadius (2 * k) : ℝ) =
        (Real.log (2 * A_top ^ 2) / Real.log (od_seq k) + 2 + 4 / (2 * (k : ℝ) + 10)) *
          Real.log (od_seq k) := by
      rw [hlog_od]
      have hlog_ev_ne : Real.log (oscRadius (2 * k) : ℝ) ≠ 0 :=
        (Real.log_pos (by linarith only [heven_ge])).ne'
      field_simp [hk10, hlog_ev_ne]
    rw [one_mul, Real.log_rpow hpos_base]
    have hι_nn : 0 ≤ ι + ϑ :=
      nonneg_of_mul_nonneg_right (Set.mem_Ici.mp hι_nn_k) hlog_pos
    have hstep : (ι + ϑ) * Real.log ((A_m * od_seq k) ^ 2 *
          max 1 (setSup (weightedDegree b) (intrinsicBall ρ o (A_m * od_seq k)))) ≤
        (Real.log (2 * A_top ^ 2) / Real.log (od_seq k) + 2 + 4 / (2 * (k : ℝ) + 10)) *
          (Real.log (od_seq k) * (ι + ϑ)) := by
      calc (ι + ϑ) * Real.log ((A_m * od_seq k) ^ 2 *
              max 1 (setSup (weightedDegree b) (intrinsicBall ρ o (A_m * od_seq k))))
          ≤ (ι + ϑ) * (Real.log (2 * A_top ^ 2) + 2 * Real.log (od_seq k) +
              4 * Real.log (oscRadius (2 * k) : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_base_le hι_nn
        _ = (Real.log (2 * A_top ^ 2) / Real.log (od_seq k) + 2 + 4 / (2 * (k : ℝ) + 10)) *
              (Real.log (od_seq k) * (ι + ϑ)) := by rw [hlog_factor]; ring
    exact max_le (by norm_num) (hstep.trans (Set.mem_Iic.mp hprod_le))
  have hno_main_lim : ¬ ∃ L : ℝ, Filter.Tendsto n'_main Filter.atTop (nhds L) := by
    rintro ⟨L, hL⟩
    have hL_ge : (5 / 2 : ℝ) ≤ L := ge_of_tendsto (hL.comp hev_top) hmain_ev
    have hL_le : L ≤ (3 / 2 : ℝ) := le_of_tendsto (hL.comp hod_top) hmain_od
    linarith only [hL_ge, hL_le]
  exact ⟨hG, hS, hdiam, hdeg_poly, hFK_conv, hev_tend, hod_tend, hno_lim, hno_main_lim⟩

end OscillatingDegreeGrowth

end Papers.arxiv_2410_11715
