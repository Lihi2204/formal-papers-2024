module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Mackenzie, Abdallah Saffidine,
   "Refuting the Direct Sum Conjecture for Total Functions in Deterministic Communication
   Complexity", arXiv:2411.19003, https://arxiv.org/abs/2411.19003. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19003.Bracket
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three-Rung Partition Ladder and Iterated Partition Lemma

This module formalizes Appendix A (`appendix:lower-bound-details`) and the general inductive step
of Section 4.2 (`sec:inductiveLB`) of `arXiv:2411.19003`:

- The three-rung complexity functional `lambdaVal` (`Λ_M(p, x, y)`) and its monotonicity.
- Local partition recurrence (`partition_recurrence`, Lemma `lem:partition-recurrence`).
- Three-rung partition lemma (`three_rung_partition_row`, `three_rung_partition_col`,
  Lemma `lem:partition` / `lem:partition-three-rung`).
- Row and column ladder steps (`lambdaVal_row_step`, `lambdaVal_col_step`,
  Lemmas `lem:lambda-row-step`, `lem:lambda-col-step`).
- Iterated Partition Lemma (`iterated_partition_bundled`, `iterated_partition`,
  Lemma `lem:new-partition`) and its seed corollary (`iterated_partition_seed`,
  Corollary `cor:iterated-partition-seed`).
- Seed collapse (`seed_collapse`, Lemma `lem:seed-collapse`) and the general one-round alternation
  theorem (`induction_step_general`, Theorem `thm:induction-k`).
-/

public section

namespace Papers.arxiv_2411_19003

/-! ### Three-Rung Complexity Functional `Λ_M(p, x, y)` -/

/-- The three-rung complexity functional `Λ_M(p, x, y) = min_{0 ≤ j < 3} (j + D(M[p, x, y / 2^j]))`
introduced in Section 4.2 and Appendix A.2 of `arXiv:2411.19003`. -/
noncomputable def lambdaVal (M : BoolGame) (p : ℕ) (x y : ℝ) : ℕ :=
  min (bracketComplexity M p x y)
    (min (1 + bracketComplexity M p x (y / 2)) (2 + bracketComplexity M p x (y / 4)))

/-- `Λ_M(p, x, y) ≤ D(M[p, x, y])`. -/
theorem lambdaVal_le_zero (M : BoolGame) (p : ℕ) (x y : ℝ) :
    lambdaVal M p x y ≤ bracketComplexity M p x y :=
  min_le_left _ _

/-- `Λ_M(p, x, y) ≤ 1 + D(M[p, x, y / 2])`. -/
theorem lambdaVal_le_one (M : BoolGame) (p : ℕ) (x y : ℝ) :
    lambdaVal M p x y ≤ 1 + bracketComplexity M p x (y / 2) :=
  (min_le_right _ _).trans (min_le_left _ _)

/-- `Λ_M(p, x, y) ≤ 2 + D(M[p, x, y / 4])`. -/
theorem lambdaVal_le_two (M : BoolGame) (p : ℕ) (x y : ℝ) :
    lambdaVal M p x y ≤ 2 + bracketComplexity M p x (y / 4) :=
  (min_le_right _ _).trans (min_le_right _ _)

/-- Lower bound characterization of `lambdaVal`. -/
theorem le_lambdaVal_iff {M : BoolGame} {p h : ℕ} {x y : ℝ} :
    h ≤ lambdaVal M p x y ↔
      h ≤ bracketComplexity M p x y ∧
      h ≤ 1 + bracketComplexity M p x (y / 2) ∧
      h ≤ 2 + bracketComplexity M p x (y / 4) := by
  simp only [lambdaVal, le_min_iff]

/-- Monotonicity of `Λ_M(p, x, y)` in all three parameters. -/
theorem lambdaVal_mono (M : BoolGame) {p' p : ℕ} {x' x y' y : ℝ}
    (hp' : 1 ≤ p') (hpp : p' ≤ p)
    (hx'0 : 0 < x') (hxx : x' ≤ x) (hx1 : x ≤ 1)
    (hy'0 : 0 < y') (hyy : y' ≤ y) (hy1 : y ≤ 1) :
    lambdaVal M p' x' y' ≤ lambdaVal M p x y := by
  have h0 := bracketComplexity_mono M hp' hpp hx'0 hxx hx1 hy'0 hyy hy1
  have h1 := bracketComplexity_mono M hp' hpp hx'0 hxx hx1 (y' := y' / 2) (y := y / 2)
    (by linarith) (by linarith) (by linarith)
  have h2 := bracketComplexity_mono M hp' hpp hx'0 hxx hx1 (y' := y' / 4) (y := y / 4)
    (by linarith) (by linarith) (by linarith)
  rw [le_lambdaVal_iff]
  exact ⟨(lambdaVal_le_zero _ _ _ _).trans h0,
    (lambdaVal_le_one _ _ _ _).trans (by omega),
    (lambdaVal_le_two _ _ _ _).trans (by omega)⟩

/-! ### Local Partition Recurrence (Lemma `lem:partition-recurrence`, `main.tex:4252-4371`) -/

/-- Helper: when `0 < y ≤ 1` and `e₁ ≤ e₂`, we have `y ^ e₂ ≤ y ^ e₁`. -/
private theorem rpow_le_rpow_of_le_one {y e₁ e₂ : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) (he : e₁ ≤ e₂) :
    y ^ e₂ ≤ y ^ e₁ :=
  Real.rpow_le_rpow_of_exponent_ge hy0 hy1 he

/-- Local Partition Recurrence (Lemma `lem:partition-recurrence`, `main.tex:4252-4371`). -/
theorem partition_recurrence (M : BoolGame) {p δ : ℕ} {τ x y : ℝ}
    (hp : 1 ≤ p) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hδ : δ = 0 ∨ δ = 1)
    (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) (hy0 : 0 < y) (hy1 : y ≤ 1)
    (hpos : 1 ≤ bracketComplexity M (2 * p + δ) (2 * x) y) :
    1 + min (bracketComplexity M (p + δ) x
        (y ^ (((p + δ : ℕ) : ℝ) / ((p : ℝ) * (1 + τ) + (δ : ℝ)))))
      (min (bracketComplexity M (⌊(p : ℝ) * (1 - τ)⌋₊ + 1) x (y ^ (τ / (1 + τ))))
        (bracketComplexity M (2 * p + δ) (2 * x) (y / 2))) ≤
      bracketComplexity M (2 * p + δ) (2 * x) y := by
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hx1' : x ≤ 1 := by linarith
  have hden_pos : 0 < (p : ℝ) * (1 + τ) + (δ : ℝ) := by positivity
  have h1τ_pos : 0 < 1 + τ := by linarith
  set eA : ℝ := ((p + δ : ℕ) : ℝ) / ((p : ℝ) * (1 + τ) + (δ : ℝ))
  set eB : ℝ := τ / (1 + τ)
  have heA_nonneg : 0 ≤ eA := by positivity
  have heB_nonneg : 0 ≤ eB := by positivity
  have hyeA_pos : 0 < y ^ eA := Real.rpow_pos_of_pos hy0 eA
  have hyeB_pos : 0 < y ^ eB := Real.rpow_pos_of_pos hy0 eB
  rcases bracketComplexity_one_step_cases M hp hδ hx0 hx1 hy0 hy1 hpos with
    hEnd | ⟨l, a, hl, ha0, ha1, hMid⟩ | hCol
  · -- Endpoint term lowered via Extended Maximum Projection + Monotonicity
    have hmp := bracketComplexity_max_projection M (l := p + δ) (p := 2 * p + δ)
      (by omega) (by omega) hx0 hx1' hy0 hy1
    have hexp_le : ((p + δ : ℕ) : ℝ) / ((2 * p + δ : ℕ) : ℝ) ≤ eA := by
      dsimp [eA]
      have hden2 : (0 : ℝ) < ((2 * p + δ : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * p + δ)
      rw [div_le_div_iff₀ hden2 hden_pos]
      push_cast
      have hden_le : (p : ℝ) * (1 + τ) + (δ : ℝ) ≤ 2 * (p : ℝ) + (δ : ℝ) := by nlinarith
      exact mul_le_mul_of_nonneg_left hden_le (by positivity)
    have hye_le : y ^ eA ≤ y ^ (((p + δ : ℕ) : ℝ) / ((2 * p + δ : ℕ) : ℝ)) :=
      rpow_le_rpow_of_le_one hy0 hy1 hexp_le
    have hy_le1 : y ^ (((p + δ : ℕ) : ℝ) / ((2 * p + δ : ℕ) : ℝ)) ≤ 1 :=
      Real.rpow_le_one hy0.le hy1 (by positivity)
    have hmo := bracketComplexity_mono M (p' := p + δ) (by omega) le_rfl hx0 le_rfl hx1'
      hyeA_pos hye_le hy_le1
    have hcomb : bracketComplexity M (p + δ) x (y ^ eA) ≤
        bracketComplexity M (2 * p + δ) x y := hmo.trans hmp
    omega
  · -- Middle term: split by l ≥ p τ vs l < p τ and a ≤ 1/(1+τ) vs a ≥ 1/(1+τ)
    by_cases hlτ : (p : ℝ) * τ ≤ (l : ℝ)
    · have hya_pos : 0 < y ^ a := Real.rpow_pos_of_pos hy0 a
      have hya_le1 : y ^ a ≤ 1 := Real.rpow_le_one hy0.le hy1 ha0
      have hmp := bracketComplexity_max_projection M (l := p + δ) (p := p + δ + l)
        (by omega) (by omega) hx0 hx1' hya_pos hya_le1
      rw [← Real.rpow_mul hy0.le] at hmp
      have hexp_le : a * (((p + δ : ℕ) : ℝ) / ((p + δ + l : ℕ) : ℝ)) ≤ eA := by
        dsimp [eA]
        have hdenl : (0 : ℝ) < ((p + δ + l : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 0 < p + δ + l)
        have h1 : a * (((p + δ : ℕ) : ℝ) / ((p + δ + l : ℕ) : ℝ)) ≤
            1 * (((p + δ : ℕ) : ℝ) / ((p + δ + l : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right ha1 (by positivity)
        rw [one_mul] at h1
        refine h1.trans ?_
        rw [div_le_div_iff₀ hdenl hden_pos]
        push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) δ]
      have hye_le : y ^ eA ≤ y ^ (a * (((p + δ : ℕ) : ℝ) / ((p + δ + l : ℕ) : ℝ))) :=
        rpow_le_rpow_of_le_one hy0 hy1 hexp_le
      have hye_le1 : y ^ (a * (((p + δ : ℕ) : ℝ) / ((p + δ + l : ℕ) : ℝ))) ≤ 1 :=
        Real.rpow_le_one hy0.le hy1 (by positivity)
      have hmo := bracketComplexity_mono M (p' := p + δ) (by omega) le_rfl hx0 le_rfl hx1'
        hyeA_pos hye_le hye_le1
      have hcomb := hmo.trans hmp
      omega
    · push Not at hlτ
      by_cases haτ : a ≤ 1 / (1 + τ)
      · have hya_pos : 0 < y ^ a := Real.rpow_pos_of_pos hy0 a
        have hya_le1 : y ^ a ≤ 1 := Real.rpow_le_one hy0.le hy1 ha0
        have hmp := bracketComplexity_max_projection M (l := p + δ) (p := p + δ + l)
          (by omega) (by omega) hx0 hx1' hya_pos hya_le1
        rw [← Real.rpow_mul hy0.le] at hmp
        have hexp_le : a * (((p + δ : ℕ) : ℝ) / ((p + δ + l : ℕ) : ℝ)) ≤ eA := by
          have hfrac_le1 : ((p + δ : ℕ) : ℝ) / ((p + δ + l : ℕ) : ℝ) ≤ 1 := by
            have hdenl : (0 : ℝ) < ((p + δ + l : ℕ) : ℝ) := by
              exact_mod_cast (by omega : 0 < p + δ + l)
            rw [div_le_one hdenl]
            exact_mod_cast (by omega : p + δ ≤ p + δ + l)
          have hstep1 : a * (((p + δ : ℕ) : ℝ) / ((p + δ + l : ℕ) : ℝ)) ≤ 1 / (1 + τ) := by
            calc a * (((p + δ : ℕ) : ℝ) / ((p + δ + l : ℕ) : ℝ))
                ≤ a * 1 := mul_le_mul_of_nonneg_left hfrac_le1 ha0
              _ = a := mul_one a
              _ ≤ 1 / (1 + τ) := haτ
          refine hstep1.trans ?_
          dsimp [eA]
          rw [div_le_div_iff₀ h1τ_pos hden_pos]
          push_cast
          nlinarith [Nat.cast_nonneg (α := ℝ) δ]
        have hye_le : y ^ eA ≤ y ^ (a * (((p + δ : ℕ) : ℝ) / ((p + δ + l : ℕ) : ℝ))) :=
          rpow_le_rpow_of_le_one hy0 hy1 hexp_le
        have hye_le1 : y ^ (a * (((p + δ : ℕ) : ℝ) / ((p + δ + l : ℕ) : ℝ))) ≤ 1 :=
          Real.rpow_le_one hy0.le hy1 (by positivity)
        have hmo :=
          bracketComplexity_mono M (p' := p + δ) (by omega) le_rfl hx0 le_rfl hx1'
            hyeA_pos hye_le hye_le1
        have hcomb := hmo.trans hmp
        omega
      · push Not at haτ
        have hpl_ge : ⌊(p : ℝ) * (1 - τ)⌋₊ + 1 ≤ p - l := by
          have hlt : (p : ℝ) * (1 - τ) < ((p - l : ℕ) : ℝ) := by
            rw [Nat.cast_sub hl.le]
            linarith
          have hfl : (⌊(p : ℝ) * (1 - τ)⌋₊ : ℝ) ≤ (p : ℝ) * (1 - τ) :=
            Nat.floor_le (mul_nonneg hpR.le (by linarith))
          have hlt_nat : ⌊(p : ℝ) * (1 - τ)⌋₊ < p - l := by exact_mod_cast (lt_of_le_of_lt hfl hlt)
          omega
        have hexp_le : 1 - a ≤ eB := by
          dsimp [eB]
          have : 1 - 1 / (1 + τ) = τ / (1 + τ) := by field_simp [h1τ_pos.ne']; ring
          linarith
        have hye_le : y ^ eB ≤ y ^ (1 - a) := rpow_le_rpow_of_le_one hy0 hy1 hexp_le
        have hye_le1 : y ^ (1 - a) ≤ 1 := Real.rpow_le_one hy0.le hy1 (by linarith)
        have hmo := bracketComplexity_mono M (by omega) hpl_ge hx0 le_rfl hx1'
          hyeB_pos hye_le hye_le1
        omega
  · -- Column-split branch
    omega

/-! ### Three-Rung Partition Lemma and Ladder Steps (`lem:partition`, `lem:lambda-*-step`) -/

/-- Row-partition cascade helper giving bounds on all three rungs `R_0, R_1, R_2`
(proof of Equation `eq:partition-three-rung-row` and Lemma `lem:lambda-row-step`). -/
private theorem three_rung_row_bounds (M : BoolGame) {p δ : ℕ} {x y : ℝ}
    (hp : 1 ≤ p) (hδ : δ = 0 ∨ δ = 1)
    (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) (hy0 : 0 < y) (hy1 : y ≤ 1)
    (hbot : 1 ≤ bracketComplexity M (2 * p) (2 * x) (y / 4)) :
    1 + bracketComplexity M (p + δ) x (y / 4) ≤
      bracketComplexity M (2 * p + δ) (2 * x) (y / 4) ∧
    1 + min (bracketComplexity M (p + δ) x (y / 2))
            (1 + bracketComplexity M (p + δ) x (y / 4)) ≤
      bracketComplexity M (2 * p + δ) (2 * x) (y / 2) ∧
    1 + lambdaVal M (p + δ) x y ≤
      bracketComplexity M (2 * p + δ) (2 * x) y := by
  have hx1' : x ≤ 1 := by linarith
  have h2x0 : 0 < 2 * x := by linarith
  have h2x1 : 2 * x ≤ 1 := by linarith
  -- One-step helper at any density z with y/4 ≤ z ≤ 1
  have hstep : ∀ z : ℝ, y / 4 ≤ z → z ≤ 1 →
      1 + min (bracketComplexity M (p + δ) x z)
              (bracketComplexity M (2 * p + δ) (2 * x) (z / 2)) ≤
        bracketComplexity M (2 * p + δ) (2 * x) z := by
    intro z hzlo hzhi
    have hz0 : 0 < z := by linarith
    have hpos_z : 1 ≤ bracketComplexity M (2 * p + δ) (2 * x) z :=
      hbot.trans (bracketComplexity_mono M (by omega) (by omega) h2x0 le_rfl h2x1
        (by linarith) hzlo hzhi)
    rcases bracketComplexity_one_step_cases M hp hδ hx0 hx1 hz0 hzhi hpos_z with
      hEnd | ⟨l, a, hl, ha0, ha1, hMid⟩ | hCol
    · have hmo := bracketComplexity_mono M (p' := p + δ) (p := 2 * p + δ)
        (by omega) (by omega) hx0 le_rfl hx1' hz0 le_rfl hzhi
      omega
    · have hza_pos : 0 < z ^ a := Real.rpow_pos_of_pos hz0 a
      have hza_le1 : z ^ a ≤ 1 := Real.rpow_le_one hz0.le hzhi ha0
      have hmp := bracketComplexity_max_projection M (l := p + δ) (p := p + δ + l)
        (by omega) (by omega) hx0 hx1' hza_pos hza_le1
      rw [← Real.rpow_mul hz0.le] at hmp
      have hexp_le1 : a * (((p + δ : ℕ) : ℝ) / ((p + δ + l : ℕ) : ℝ)) ≤ 1 := by
        have hdenl : (0 : ℝ) < ((p + δ + l : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 0 < p + δ + l)
        have hfrac : ((p + δ : ℕ) : ℝ) / ((p + δ + l : ℕ) : ℝ) ≤ 1 := by
          rw [div_le_one hdenl]
          exact_mod_cast (by omega : p + δ ≤ p + δ + l)
        nlinarith [div_nonneg (Nat.cast_nonneg (α := ℝ) (p + δ)) hdenl.le]
      have hz_le : z ≤ z ^ (a * (((p + δ : ℕ) : ℝ) / ((p + δ + l : ℕ) : ℝ))) := by
        simpa [Real.rpow_one] using rpow_le_rpow_of_le_one hz0 hzhi hexp_le1
      have hze_le1 : z ^ (a * (((p + δ : ℕ) : ℝ) / ((p + δ + l : ℕ) : ℝ))) ≤ 1 :=
        Real.rpow_le_one hz0.le hzhi (by positivity)
      have hmo := bracketComplexity_mono M (p' := p + δ) (by omega) le_rfl hx0 le_rfl hx1'
        hz0 hz_le hze_le1
      have hcomb := hmo.trans hmp
      omega
    · omega
  -- Bottom rung R_3 ≥ S_2 via Extended Maximum Projection
  have hR3 : bracketComplexity M (p + δ) x (y / 4) ≤
      bracketComplexity M (2 * p + δ) (2 * x) (y / 8) := by
    have hmp := bracketComplexity_max_projection M (l := p + δ) (p := 2 * p + δ)
      (by omega) (by omega) h2x0 h2x1 (by linarith : 0 < y / 8) (by linarith)
    have hexp : ((p + δ : ℕ) : ℝ) / ((2 * p + δ : ℕ) : ℝ) ≤ (2 : ℝ) / 3 := by
      have hden : (0 : ℝ) < ((2 * p + δ : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * p + δ)
      rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 3)]
      have : (p + δ) * 3 ≤ 2 * (2 * p + δ) := by omega
      exact_mod_cast this
    have hy8_ge : y / 4 ≤ (y / 8) ^ (((p + δ : ℕ) : ℝ) / ((2 * p + δ : ℕ) : ℝ)) := by
      have h1 : (y / 8) ^ ((2 : ℝ) / 3) ≤ (y / 8) ^ (((p + δ : ℕ) : ℝ) / ((2 * p + δ : ℕ) : ℝ)) :=
        rpow_le_rpow_of_le_one (by linarith) (by linarith) hexp
      have h2 : y / 4 ≤ (y / 8) ^ ((2 : ℝ) / 3) := by
        rw [Real.div_rpow hy0.le (by norm_num : (0 : ℝ) ≤ 8)]
        have h8 : (8 : ℝ) ^ ((2 : ℝ) / 3) = 4 := by
          have h8eq : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
          rw [h8eq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num
        rw [h8]
        have hy23 : y ≤ y ^ ((2 : ℝ) / 3) := by
          simpa [Real.rpow_one] using rpow_le_rpow_of_le_one hy0 hy1 (by norm_num : (2 : ℝ) / 3 ≤ 1)
        linarith
      exact h2.trans h1
    have hy8_le1 : (y / 8) ^ (((p + δ : ℕ) : ℝ) / ((2 * p + δ : ℕ) : ℝ)) ≤ 1 :=
      Real.rpow_le_one (by linarith) (by linarith) (by positivity)
    have hmo := bracketComplexity_mono M (p' := p + δ) (by omega) le_rfl hx0 (by linarith) h2x1
      (by linarith) hy8_ge hy8_le1
    exact hmo.trans hmp
  have hR2_raw := hstep (y / 4) le_rfl (by linarith)
  have hdiv2 : y / 4 / 2 = y / 8 := by ring
  rw [hdiv2] at hR2_raw
  have hR2 : 1 + bracketComplexity M (p + δ) x (y / 4) ≤
      bracketComplexity M (2 * p + δ) (2 * x) (y / 4) := by omega
  have hR1_raw := hstep (y / 2) (by linarith) (by linarith)
  have hdiv1 : y / 2 / 2 = y / 4 := by ring
  rw [hdiv1] at hR1_raw
  have hR1 : 1 + min (bracketComplexity M (p + δ) x (y / 2))
      (1 + bracketComplexity M (p + δ) x (y / 4)) ≤
      bracketComplexity M (2 * p + δ) (2 * x) (y / 2) := by omega
  have hR0_raw := hstep y (by linarith) hy1
  have hR0 : 1 + lambdaVal M (p + δ) x y ≤ bracketComplexity M (2 * p + δ) (2 * x) y := by
    dsimp [lambdaVal]
    omega
  exact ⟨hR2, hR1, hR0⟩

/-- Three-Rung Partition Lemma, row part (Equation `eq:partition-three-rung-row`,
Lemma `lem:partition`, `main.tex:4378-4391`). -/
theorem three_rung_partition_row (M : BoolGame) {p δ : ℕ} {x y : ℝ}
    (hp : 1 ≤ p) (hδ : δ = 0 ∨ δ = 1)
    (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) (hy0 : 0 < y) (hy1 : y ≤ 1)
    (hbot : 1 ≤ bracketComplexity M (2 * p) (2 * x) (y / 4)) :
    1 + lambdaVal M (p + δ) x y ≤ bracketComplexity M (2 * p + δ) (2 * x) y :=
  (three_rung_row_bounds M hp hδ hx0 hx1 hy0 hy1 hbot).2.2

/-- Row Ladder Step (Lemma `lem:lambda-row-step`, `main.tex:4592-4631`). -/
theorem lambdaVal_row_step (M : BoolGame) {p δ : ℕ} {x y : ℝ}
    (hp : 1 ≤ p) (hδ : δ = 0 ∨ δ = 1)
    (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) (hy0 : 0 < y) (hy1 : y ≤ 1)
    (hbot : 1 ≤ bracketComplexity M (2 * p) (2 * x) (y / 4)) :
    1 + lambdaVal M (p + δ) x y ≤ lambdaVal M (2 * p + δ) (2 * x) y := by
  obtain ⟨hR2, hR1, hR0⟩ := three_rung_row_bounds M hp hδ hx0 hx1 hy0 hy1 hbot
  rw [le_lambdaVal_iff]
  have h1 := lambdaVal_le_one M (p + δ) x y
  have h2 := lambdaVal_le_two M (p + δ) x y
  omega

/-- Column-partition cascade helper giving bounds on all three rungs `T_0, T_1, T_2`
(proof of Equation `eq:partition-three-rung-col` and Lemma `lem:lambda-col-step`). -/
private theorem three_rung_col_bounds (M : BoolGame) {p : ℕ} {τ x y : ℝ}
    (hp : 1 ≤ p) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) (hy0 : 0 < y) (hy1 : y ≤ 1)
    (hbot : 1 ≤ bracketComplexity M (2 * p) (2 * x) (y / 4)) :
    let u := y ^ (1 / (1 + τ))
    let v := y ^ (τ / (1 + τ))
    let q := ⌊(p : ℝ) * (1 - τ)⌋₊ + 1
    1 + min (bracketComplexity M p x (u / 4)) (bracketComplexity M q x (v / 4)) ≤
      bracketComplexity M (2 * p) (2 * x) (y / 4) ∧
    1 + min (min (bracketComplexity M p x (u / 2)) (bracketComplexity M q x (v / 2)))
            (1 + min (bracketComplexity M p x (u / 4)) (bracketComplexity M q x (v / 4))) ≤
      bracketComplexity M (2 * p) (2 * x) (y / 2) ∧
    1 + min (lambdaVal M p x u) (lambdaVal M q x v) ≤
      bracketComplexity M (2 * p) (2 * x) y := by
  have hx1' : x ≤ 1 := by linarith
  have h2x0 : 0 < 2 * x := by linarith
  have h2x1 : 2 * x ≤ 1 := by linarith
  have h1τ_pos : 0 < 1 + τ := by linarith
  set u : ℝ := y ^ (1 / (1 + τ))
  set v : ℝ := y ^ (τ / (1 + τ))
  set q : ℕ := ⌊(p : ℝ) * (1 - τ)⌋₊ + 1
  have hu0 : 0 < u := Real.rpow_pos_of_pos hy0 _
  have hu1 : u ≤ 1 := Real.rpow_le_one hy0.le hy1 (by positivity)
  have hv0 : 0 < v := Real.rpow_pos_of_pos hy0 _
  have hv1 : v ≤ 1 := Real.rpow_le_one hy0.le hy1 (by positivity)
  -- Local recurrence step at y / c for c ∈ {1, 2, 4}
  have hstep : ∀ c : ℝ, 1 ≤ c → c ≤ 4 →
      1 + min (min (bracketComplexity M p x (u / c)) (bracketComplexity M q x (v / c)))
              (bracketComplexity M (2 * p) (2 * x) (y / (2 * c))) ≤
        bracketComplexity M (2 * p) (2 * x) (y / c) := by
    intro c hc1 hc4
    have hc0 : 0 < c := by linarith
    have hyc0 : 0 < y / c := div_pos hy0 hc0
    have hyc1 : y / c ≤ 1 := by rw [div_le_one hc0]; linarith
    have hyc_ge : y / 4 ≤ y / c := div_le_div_of_nonneg_left hy0.le hc0 hc4
    have hpos_c : 1 ≤ bracketComplexity M (2 * p) (2 * x) (y / c) :=
      hbot.trans (bracketComplexity_mono M (by omega) le_rfl h2x0 le_rfl h2x1
        (by linarith) hyc_ge hyc1)
    have hrec := partition_recurrence M (δ := 0) hp hτ0 hτ1 (Or.inl rfl) hx0 hx1 hyc0 hyc1
      (by simpa using hpos_c)
    simp only [Nat.cast_zero, add_zero] at hrec
    have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
    have hexp_simp : (p : ℝ) / ((p : ℝ) * (1 + τ)) = 1 / (1 + τ) := by field_simp [hpR]
    rw [hexp_simp] at hrec
    have huc_le : u / c ≤ (y / c) ^ (1 / (1 + τ)) := by
      rw [Real.div_rpow hy0.le hc0.le]
      refine div_le_div_of_nonneg_left hu0.le (Real.rpow_pos_of_pos hc0 _) ?_
      have : c ^ (1 / (1 + τ)) ≤ c ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hc1 ((div_le_one h1τ_pos).mpr (by linarith))
      simpa using this
    have hvc_le : v / c ≤ (y / c) ^ (τ / (1 + τ)) := by
      rw [Real.div_rpow hy0.le hc0.le]
      refine div_le_div_of_nonneg_left hv0.le (Real.rpow_pos_of_pos hc0 _) ?_
      have : c ^ (τ / (1 + τ)) ≤ c ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hc1 ((div_le_one h1τ_pos).mpr (by linarith))
      simpa using this
    have hm1 := bracketComplexity_mono M hp le_rfl hx0 le_rfl hx1' (div_pos hu0 hc0) huc_le
      (Real.rpow_le_one hyc0.le hyc1 (by positivity))
    have hm2 := bracketComplexity_mono M (p' := q) (by omega) le_rfl hx0 le_rfl hx1'
      (div_pos hv0 hc0) hvc_le (Real.rpow_le_one hyc0.le hyc1 (by positivity))
    have hdiv_eq : y / c / 2 = y / (2 * c) := by ring
    rw [hdiv_eq] at hrec
    dsimp only [q] at hm2 ⊢
    omega
  -- Bottom rung T_3 ≥ U_2
  have hT3 : bracketComplexity M p x (u / 4) ≤
      bracketComplexity M (2 * p) (2 * x) (y / 8) := by
    have hmp := bracketComplexity_max_projection M (l := p) (p := 2 * p)
      hp (by omega) h2x0 h2x1 (by linarith : 0 < y / 8) (by linarith)
    have hfrac : (p : ℝ) / ((2 * p : ℕ) : ℝ) = (1 : ℝ) / 2 := by
      have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
      push_cast; field_simp [hpR]
    rw [hfrac] at hmp
    have hu4_le : u / 4 ≤ (y / 8) ^ ((1 : ℝ) / 2) := by
      have hu_le_sqrt : u ≤ y ^ ((1 : ℝ) / 2) :=
        rpow_le_rpow_of_le_one hy0 hy1 (by
          rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) h1τ_pos]; linarith)
      have h8_le : (8 : ℝ) ^ ((1 : ℝ) / 2) ≤ 4 := by
        have hsq : ((8 : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 ≤ (4 : ℝ) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 8)]
          norm_num
        nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 8) ((1 : ℝ) / 2)]
      rw [Real.div_rpow hy0.le (by norm_num : (0 : ℝ) ≤ 8)]
      calc u / 4 ≤ y ^ ((1 : ℝ) / 2) / 4 := div_le_div_of_nonneg_right hu_le_sqrt (by norm_num)
        _ ≤ y ^ ((1 : ℝ) / 2) / (8 : ℝ) ^ ((1 : ℝ) / 2) :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg hy0.le _)
            (Real.rpow_pos_of_pos (by norm_num) _) h8_le
    have hy8_le1 : (y / 8) ^ ((1 : ℝ) / 2) ≤ 1 :=
      Real.rpow_le_one (by linarith) (by linarith) (by norm_num)
    have hmo := bracketComplexity_mono M hp le_rfl hx0 (by linarith) h2x1
      (by linarith) hu4_le hy8_le1
    exact hmo.trans hmp
  have hT2_raw := hstep 4 (by norm_num) le_rfl
  have h24 : (2 : ℝ) * 4 = 8 := by norm_num
  rw [h24] at hT2_raw
  have hT2 : 1 + min (bracketComplexity M p x (u / 4)) (bracketComplexity M q x (v / 4)) ≤
      bracketComplexity M (2 * p) (2 * x) (y / 4) := by omega
  have hT1_raw := hstep 2 (by norm_num) (by norm_num)
  have h22 : (2 : ℝ) * 2 = 4 := by norm_num
  rw [h22] at hT1_raw
  have hT1 : 1 + min (min (bracketComplexity M p x (u / 2)) (bracketComplexity M q x (v / 2)))
      (1 + min (bracketComplexity M p x (u / 4)) (bracketComplexity M q x (v / 4))) ≤
      bracketComplexity M (2 * p) (2 * x) (y / 2) := by omega
  have hT0_raw := hstep 1 le_rfl (by norm_num)
  simp only [div_one, mul_one] at hT0_raw
  have hT0 : 1 + min (lambdaVal M p x u) (lambdaVal M q x v) ≤
      bracketComplexity M (2 * p) (2 * x) y := by
    dsimp [lambdaVal]
    omega
  exact ⟨hT2, hT1, hT0⟩

/-- Three-Rung Partition Lemma, column part (Equation `eq:partition-three-rung-col`,
Lemma `lem:partition`, `main.tex:4392-4409`). -/
theorem three_rung_partition_col (M : BoolGame) {p : ℕ} {τ x y : ℝ}
    (hp : 1 ≤ p) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) (hy0 : 0 < y) (hy1 : y ≤ 1)
    (hbot : 1 ≤ bracketComplexity M (2 * p) (2 * x) (y / 4)) :
    1 + min (lambdaVal M p x (y ^ (1 / (1 + τ))))
            (lambdaVal M (⌊(p : ℝ) * (1 - τ)⌋₊ + 1) x (y ^ (τ / (1 + τ)))) ≤
      bracketComplexity M (2 * p) (2 * x) y :=
  (three_rung_col_bounds M hp hτ0 hτ1 hx0 hx1 hy0 hy1 hbot).2.2

/-- Column Ladder Step (Lemma `lem:lambda-col-step`, `main.tex:4633-4694`). -/
theorem lambdaVal_col_step (M : BoolGame) {p : ℕ} {τ x y : ℝ}
    (hp : 1 ≤ p) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) (hy0 : 0 < y) (hy1 : y ≤ 1)
    (hbot : 1 ≤ bracketComplexity M (2 * p) (2 * x) (y / 4)) :
    1 + min (lambdaVal M p x (y ^ (1 / (1 + τ))))
            (lambdaVal M (⌊(p : ℝ) * (1 - τ)⌋₊ + 1) x (y ^ (τ / (1 + τ)))) ≤
      lambdaVal M (2 * p) (2 * x) y := by
  obtain ⟨hT2, hT1, hT0⟩ := three_rung_col_bounds M hp hτ0 hτ1 hx0 hx1 hy0 hy1 hbot
  set u := y ^ (1 / (1 + τ))
  set v := y ^ (τ / (1 + τ))
  set q := ⌊(p : ℝ) * (1 - τ)⌋₊ + 1
  rw [le_lambdaVal_iff]
  have hu1 := lambdaVal_le_one M p x u
  have hu2 := lambdaVal_le_two M p x u
  have hv1 := lambdaVal_le_one M q x v
  have hv2 := lambdaVal_le_two M q x v
  omega

/-! ### Iterated Partition Lemma (Lemma `lem:new-partition`, `main.tex:3110-3135` & `4698-5002`) -/

/-- Grid exponent `E_{t, r}` used in the proof of the Iterated Partition Lemma. -/
private noncomputable def gridExp (ρ : ℝ) (k s t r : ℕ) : ℝ :=
  if t = 0 then 1 else ρ ^ t * ((ρ - 1) / ρ) ^ (k - s + t - r)

/-- Iterated Partition Lemma, bundled form (Equation `eq:iterated-partition-bundled`,
Lemma `lem:new-partition`, `main.tex:3110-3135`). -/
theorem iterated_partition_bundled (M : BoolGame) {ρ x y : ℝ} {s k p : ℕ}
    (hρ : 2 < ρ) (hsk : s ≤ k) (hp : 1 ≤ p)
    (hx0 : 0 < x) (hxk : x ≤ (2 : ℝ) ^ (-(k : ℤ)))
    (hy0 : 0 < y) (hy1 : y ≤ 1)
    (hside : 1 ≤ bracketComplexity M p x (y / 4))
    (hnum : (ρ - 1) ^ k ≤ ρ ^ (k - s)) :
    let β : ℝ := (ρ - 1) / (ρ - 2)
    k + lambdaVal M p x y ≤
      lambdaVal M ⌊(2 : ℝ) ^ k * β ^ s * (p : ℝ)⌋₊ ((2 : ℝ) ^ k * x) (y ^ (ρ ^ s)) := by
  set β : ℝ := (ρ - 1) / (ρ - 2)
  set τ : ℝ := 1 / (ρ - 1)
  have hρpos : 0 < ρ := by linarith
  have hρ1 : 0 < ρ - 1 := by linarith
  have hρ2 : 0 < ρ - 2 := by linarith
  have hβ_gt1 : 1 < β := by
    dsimp [β]
    rw [one_lt_div hρ2]
    linarith
  have hτ0 : 0 < τ := div_pos one_pos hρ1
  have hτ1 : τ ≤ 1 := (div_le_one hρ1).mpr (by linarith)
  have h1mτ : 1 - τ = 1 / β := by
    dsimp [τ, β]
    field_simp [hρ1.ne', hρ2.ne']
    ring
  have h1pτ : 1 + τ = ρ / (ρ - 1) := by
    dsimp [τ]
    field_simp [hρ1.ne']
    ring
  have hdiv1 : 1 / (1 + τ) = (ρ - 1) / ρ := by
    rw [h1pτ]; field_simp [hρpos.ne', hρ1.ne']
  have hdiv2 : τ / (1 + τ) = 1 / ρ := by
    rw [h1pτ]; dsimp [τ]; field_simp [hρpos.ne', hρ1.ne']
  let P : ℕ → ℕ → ℕ := fun t r ↦ ⌊(2 : ℝ) ^ r * β ^ t * (p : ℝ)⌋₊
  let E : ℕ → ℕ → ℝ := gridExp ρ k s
  -- Basic properties of P
  have hP_ge : ∀ t r, 2 ^ r * p ≤ P t r := fun t r ↦ by
    apply Nat.le_floor
    have h1 : (1 : ℝ) ≤ β ^ t := one_le_pow₀ hβ_gt1.le
    push_cast
    calc (2 : ℝ) ^ r * (p : ℝ) = (2 : ℝ) ^ r * 1 * (p : ℝ) := by ring
      _ ≤ (2 : ℝ) ^ r * β ^ t * (p : ℝ) := by gcongr
  have hP_pos : ∀ t r, 1 ≤ P t r := fun t r ↦ by
    have h1 := hP_ge t r
    have h2 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
    nlinarith
  -- Bridge inequality 1: P(t, r + 1) ≥ 2 P(t, r)
  have hbridge1 : ∀ t r, 2 * P t r ≤ P t (r + 1) := fun t r ↦ by
    apply Nat.le_floor
    have hfl : (P t r : ℝ) ≤ (2 : ℝ) ^ r * β ^ t * (p : ℝ) := Nat.floor_le (by positivity)
    push_cast
    rw [pow_succ']
    linarith
  -- Bridge inequality 2: ⌊P(t, r) * (1 - τ)⌋₊ + 1 ≥ P(t - 1, r) for t ≥ 1
  have hbridge2 : ∀ t r, 1 ≤ t → P (t - 1) r ≤ ⌊(P t r : ℝ) * (1 - τ)⌋₊ + 1 := by
    intro t r ht
    have hlt : (2 : ℝ) ^ r * β ^ t * (p : ℝ) - 1 < (P t r : ℝ) := by
      have := Nat.lt_floor_add_one ((2 : ℝ) ^ r * β ^ t * (p : ℝ))
      linarith
    have hdiv_gt : (2 : ℝ) ^ r * β ^ (t - 1) * (p : ℝ) - 1 < (P t r : ℝ) * (1 - τ) := by
      rw [h1mτ]
      have hβ_pow : β ^ t = β ^ (t - 1) * β := by
        conv_lhs => rw [← Nat.sub_add_cancel ht, pow_succ]
      have hstep : ((2 : ℝ) ^ r * β ^ t * (p : ℝ) - 1) * (1 / β) < (P t r : ℝ) * (1 / β) :=
        mul_lt_mul_of_pos_right hlt (div_pos one_pos (by linarith))
      have hsimp : ((2 : ℝ) ^ r * β ^ t * (p : ℝ) - 1) * (1 / β) =
          (2 : ℝ) ^ r * β ^ (t - 1) * (p : ℝ) - 1 / β := by
        rw [hβ_pow]; field_simp [(by linarith : β ≠ 0)]
      have hinv_lt1 : 1 / β < 1 := (div_lt_one (by linarith)).mpr hβ_gt1
      linarith
    have hfl_ge : (P (t - 1) r : ℝ) ≤ (2 : ℝ) ^ r * β ^ (t - 1) * (p : ℝ) :=
      Nat.floor_le (by positivity)
    have hfl_lt : (P t r : ℝ) * (1 - τ) < (⌊(P t r : ℝ) * (1 - τ)⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hnat_lt : (P (t - 1) r : ℝ) < ((⌊(P t r : ℝ) * (1 - τ)⌋₊ + 1 : ℕ) : ℝ) + 1 := by
      push_cast; linarith
    -- Actually simpler: P(t-1, r) - 1 < P(t, r)*(1-τ) < ⌊...⌋ + 1 => P(t-1, r) < ⌊...⌋ + 2
    have hgt : (P (t - 1) r : ℝ) - 1 < (⌊(P t r : ℝ) * (1 - τ)⌋₊ : ℝ) + 1 := by linarith
    have hgt' : (P (t - 1) r : ℝ) < ((⌊(P t r : ℝ) * (1 - τ)⌋₊ + 1 : ℕ) : ℝ) + 1 := by
      push_cast; linarith
    have : P (t - 1) r < ⌊(P t r : ℝ) * (1 - τ)⌋₊ + 2 := by exact_mod_cast hgt'
    omega
  -- Properties of E(t, r)
  have hE_pos : ∀ t r, 0 < E t r := fun t r ↦ by
    dsimp [E, gridExp]
    split_ifs
    · norm_num
    · positivity
  have hE_base : ∀ t, t ≤ s → E t 0 ≤ 1 := by
    intro t hts
    dsimp [E, gridExp]
    split_ifs with ht
    · exact le_rfl
    · rw [div_pow]
      have hpow_eq : ρ ^ t * ((ρ - 1) ^ (k - s + t) / ρ ^ (k - s + t)) =
          (ρ - 1) ^ (k - s + t) / ρ ^ (k - s) := by
        rw [pow_add]
        field_simp [hρpos.ne']
        ring
      rw [hpow_eq, div_le_one (pow_pos hρpos _)]
      have h1 : (ρ - 1) ^ (k - s + t) ≤ (ρ - 1) ^ k :=
        pow_le_pow_right₀ (by linarith) (by omega)
      exact h1.trans hnum
  have hE_step : ∀ t r, 1 ≤ t → r < k - s + t → E t (r + 1) = (ρ / (ρ - 1)) * E t r := by
    intro t r ht hlt
    have htne : t ≠ 0 := by omega
    dsimp [E, gridExp]
    simp only [htne, ↓reduceIte]
    have hsub : k - s + t - r = (k - s + t - (r + 1)) + 1 := by omega
    rw [hsub, pow_succ]
    field_simp [hρpos.ne', hρ1.ne']
  have hE_le_two_pow : ∀ t r, t ≤ s → r ≤ k - s + t → E t r ≤ (2 : ℝ) ^ r := by
    intro t r hts hr
    induction r with
    | zero => simpa using hE_base t hts
    | succ r ih =>
      by_cases ht0 : t = 0
      · subst ht0
        dsimp [E, gridExp]
        exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      · rw [hE_step t r (by omega) (by omega), pow_succ']
        have hfrac : ρ / (ρ - 1) ≤ 2 := by
          rw [div_le_iff₀ hρ1]; linarith
        have ih' := ih (by omega)
        nlinarith [hE_pos t r]
  -- Side-condition propagation (Equation eq:grid-side-condition)
  have hgrid_side : ∀ t r, t ≤ s → r < k - s + t →
      1 ≤ bracketComplexity M (2 * P t r) ((2 : ℝ) ^ (r + 1) * x) (y ^ E t (r + 1) / 4) := by
    intro t r hts hr
    have h2r_x_pos : 0 < (2 : ℝ) ^ (r + 1) * x := by positivity
    have h2r_x_le1 : (2 : ℝ) ^ (r + 1) * x ≤ 1 := by
      have hle : (2 : ℝ) ^ (r + 1) ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
      have hk1 : (2 : ℝ) ^ k * (2 : ℝ) ^ (-(k : ℤ)) = 1 := by
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero]
      calc (2 : ℝ) ^ (r + 1) * x ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ (-(k : ℤ)) := by gcongr
        _ = 1 := hk1
    have hE_pos' : 0 < E t (r + 1) := hE_pos t (r + 1)
    have hyE_pos : 0 < y ^ E t (r + 1) / 4 := by positivity
    have hyE_le1 : y ^ E t (r + 1) / 4 ≤ 1 := by
      have : y ^ E t (r + 1) ≤ 1 := Real.rpow_le_one hy0.le hy1 hE_pos'.le
      linarith
    have h2P_ge : p ≤ 2 * P t r := by
      have := hP_ge t r
      have h1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
      nlinarith
    have hmp := bracketComplexity_max_projection M (l := p) (p := 2 * P t r)
      hp h2P_ge h2r_x_pos h2r_x_le1 hyE_pos hyE_le1
    have hexp_le1 : E t (r + 1) * ((p : ℝ) / ((2 * P t r : ℕ) : ℝ)) ≤ 1 := by
      have hE_le := hE_le_two_pow t (r + 1) hts (by omega)
      have h2P_R : (2 : ℝ) ^ (r + 1) * (p : ℝ) ≤ ((2 * P t r : ℕ) : ℝ) := by
        have h1 : 2 ^ (r + 1) * p ≤ 2 * P t r := by
          rw [pow_succ', mul_assoc]
          exact Nat.mul_le_mul_left 2 (hP_ge t r)
        exact_mod_cast h1
      have h2P_pos : (0 : ℝ) < ((2 * P t r : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < 2 * P t r)
      rw [mul_div_assoc', div_le_one h2P_pos]
      nlinarith [Nat.cast_nonneg (α := ℝ) p]
    have hp_div_le1 : (p : ℝ) / ((2 * P t r : ℕ) : ℝ) ≤ 1 := by
      have h2P_pos : (0 : ℝ) < ((2 * P t r : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < 2 * P t r)
      rw [div_le_one h2P_pos]
      exact_mod_cast h2P_ge
    have hy_ge : y / 4 ≤ (y ^ E t (r + 1) / 4) ^ ((p : ℝ) / ((2 * P t r : ℕ) : ℝ)) := by
      rw [Real.div_rpow (Real.rpow_nonneg hy0.le _) (by norm_num : (0 : ℝ) ≤ 4),
        ← Real.rpow_mul hy0.le]
      have hnum_ge : y ≤ y ^ (E t (r + 1) * ((p : ℝ) / ((2 * P t r : ℕ) : ℝ))) := by
        simpa [Real.rpow_one] using rpow_le_rpow_of_le_one hy0 hy1 hexp_le1
      have hden_le : (4 : ℝ) ^ ((p : ℝ) / ((2 * P t r : ℕ) : ℝ)) ≤ 4 := by
        simpa [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) hp_div_le1
      calc y / 4 ≤ y ^ (E t (r + 1) * ((p : ℝ) / ((2 * P t r : ℕ) : ℝ))) / 4 :=
            div_le_div_of_nonneg_right hnum_ge (by norm_num)
        _ ≤ y ^ (E t (r + 1) * ((p : ℝ) / ((2 * P t r : ℕ) : ℝ))) /
            (4 : ℝ) ^ ((p : ℝ) / ((2 * P t r : ℕ) : ℝ)) :=
            div_le_div_of_nonneg_left (Real.rpow_nonneg hy0.le _)
              (Real.rpow_pos_of_pos (by norm_num) _) hden_le
    have hpow_le1 : (y ^ E t (r + 1) / 4) ^ ((p : ℝ) / ((2 * P t r : ℕ) : ℝ)) ≤ 1 :=
      Real.rpow_le_one hyE_pos.le hyE_le1 (by positivity)
    have hx_le : x ≤ (2 : ℝ) ^ (r + 1) * x := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (r + 1) := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      nlinarith
    have hmo := bracketComplexity_mono M hp le_rfl hx0 hx_le h2r_x_le1 (by linarith) hy_ge hpow_le1
    exact hside.trans (hmo.trans hmp)
  -- Main induction on r
  have hind : ∀ r, r ≤ k → ∀ t, t ≤ s → r ≤ k - s + t →
      r + lambdaVal M p x y ≤ lambdaVal M (P t r) ((2 : ℝ) ^ r * x) (y ^ E t r) := by
    intro r
    induction r with
    | zero =>
      intro _ t hts _
      simp only [zero_add, pow_zero, one_mul]
      have hP0 : p ≤ P t 0 := by simpa using hP_ge t 0
      have hyE : y ≤ y ^ E t 0 := by
        simpa [Real.rpow_one] using rpow_le_rpow_of_le_one hy0 hy1 (hE_base t hts)
      have hx1 : x ≤ 1 := hxk.trans (by
        rw [← zpow_zero (2 : ℝ)]
        exact zpow_le_zpow_right₀ (by norm_num) (by omega))
      exact lambdaVal_mono M hp hP0 hx0 le_rfl hx1 hy0 hyE
        (Real.rpow_le_one hy0.le hy1 (hE_pos t 0).le)
    | succ r ih =>
      intro hrk t hts hrt
      have hrk' : r ≤ k := by omega
      have h2rx_pos : 0 < (2 : ℝ) ^ r * x := by positivity
      have h2rx_le_half : (2 : ℝ) ^ r * x ≤ 1 / 2 := by
        have hle : (2 : ℝ) ^ (r + 1) ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
        have hk1 : (2 : ℝ) ^ k * (2 : ℝ) ^ (-(k : ℤ)) = 1 := by
          rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero]
        have hmul : (2 : ℝ) ^ (r + 1) * x ≤ 1 :=
          (mul_le_mul hle hxk hx0.le (by positivity)).trans_eq hk1
        rw [pow_succ'] at hmul
        linarith
      have h2r1_x : (2 : ℝ) ^ (r + 1) * x = 2 * ((2 : ℝ) ^ r * x) := by rw [pow_succ']; ring
      have hyE1_pos : 0 < y ^ E t (r + 1) := Real.rpow_pos_of_pos hy0 _
      have hyE1_le1 : y ^ E t (r + 1) ≤ 1 := Real.rpow_le_one hy0.le hy1 (hE_pos t (r + 1)).le
      have hside_here : 1 ≤ bracketComplexity M (2 * P t r) (2 * ((2 : ℝ) ^ r * x))
          (y ^ E t (r + 1) / 4) := by
        rw [← h2r1_x]
        exact hgrid_side t r hts (by omega)
      have hmono_P : lambdaVal M (2 * P t r) (2 * ((2 : ℝ) ^ r * x)) (y ^ E t (r + 1)) ≤
          lambdaVal M (P t (r + 1)) ((2 : ℝ) ^ (r + 1) * x) (y ^ E t (r + 1)) := by
        rw [← h2r1_x]
        exact lambdaVal_mono M (by have := hP_pos t r; omega) (hbridge1 t r)
          (by positivity) le_rfl (by linarith) hyE1_pos le_rfl hyE1_le1
      rcases Nat.eq_zero_or_pos t with rfl | ht_pos
      · -- Case t = 0: pure row ladder step
        have hE0 : E 0 (r + 1) = E 0 r := rfl
        have hrow := lambdaVal_row_step M (δ := 0) (hP_pos 0 r) (Or.inl rfl)
          h2rx_pos h2rx_le_half hyE1_pos hyE1_le1 hside_here
        simp only [Nat.add_zero] at hrow
        rw [hE0] at hrow hmono_P ⊢
        have ih0 := ih hrk' 0 hts (by omega)
        omega
      · -- Case 1 ≤ t ≤ s: column ladder step
        have hcol := lambdaVal_col_step M (hP_pos t r) hτ0 hτ1
          h2rx_pos h2rx_le_half hyE1_pos hyE1_le1 hside_here
        rw [hdiv1, hdiv2, ← Real.rpow_mul hy0.le, ← Real.rpow_mul hy0.le] at hcol
        have hE_first : E t (r + 1) * ((ρ - 1) / ρ) = E t r := by
          rw [hE_step t r ht_pos (by omega)]
          field_simp [hρpos.ne', hρ1.ne']
        rw [hE_first] at hcol
        have ih_same := ih hrk' t hts (by omega)
        have ih_prev := ih hrk' (t - 1) (by omega) (by omega)
        have hE_second_le : E t (r + 1) * (1 / ρ) ≤ E (t - 1) r := by
          by_cases ht1 : t = 1
          · subst ht1
            dsimp [E, gridExp]
            rw [pow_one]
            have hsimp : ρ * ((ρ - 1) / ρ) ^ (k - s + 1 - (r + 1)) * (1 / ρ) =
                ((ρ - 1) / ρ) ^ (k - s + 1 - (r + 1)) := by field_simp [hρpos.ne']
            rw [hsimp]
            exact pow_le_one₀ (by positivity) ((div_le_one hρpos).mpr (by linarith))
          · have htm1 : t - 1 ≠ 0 := by omega
            have htne : t ≠ 0 := by omega
            dsimp [E, gridExp]
            simp only [htne, htm1, ↓reduceIte]
            have hexp_eq : k - s + t - (r + 1) = k - s + (t - 1) - r := by omega
            have hpow_t : ρ ^ t = ρ ^ (t - 1) * ρ := by
              conv_lhs => rw [← Nat.sub_add_cancel ht_pos, pow_succ]
            rw [hexp_eq, hpow_t]
            have : ρ ^ (t - 1) * ρ * ((ρ - 1) / ρ) ^ (k - s + (t - 1) - r) * (1 / ρ) =
                ρ ^ (t - 1) * ((ρ - 1) / ρ) ^ (k - s + (t - 1) - r) := by
              field_simp [hρpos.ne']
            exact this.le
        have hy_second : y ^ E (t - 1) r ≤ y ^ (E t (r + 1) * (1 / ρ)) :=
          rpow_le_rpow_of_le_one hy0 hy1 hE_second_le
        have hmo_second := lambdaVal_mono M (hP_pos (t - 1) r) (hbridge2 t r ht_pos)
          h2rx_pos le_rfl (by linarith) (Real.rpow_pos_of_pos hy0 _) hy_second
          (Real.rpow_le_one hy0.le hy1 (mul_nonneg (hE_pos t (r + 1)).le (by positivity)))
        omega
  have hterm := hind k le_rfl s le_rfl (by omega)
  have hE_term : E s k = ρ ^ s := by
    dsimp [E, gridExp]
    split_ifs with hs0
    · simp [hs0]
    · have : k - s + s - k = 0 := by omega
      simp [this]
  rw [hE_term] at hterm
  exact hterm

/-- Iterated Partition Lemma, scalar form (Equation `eq:iterated-partition-scalar`,
Lemma `lem:new-partition`, `main.tex:3131-3134`). -/
theorem iterated_partition (M : BoolGame) {ρ x y : ℝ} {s k p : ℕ}
    (hρ : 2 < ρ) (hsk : s ≤ k) (hp : 1 ≤ p)
    (hx0 : 0 < x) (hxk : x ≤ (2 : ℝ) ^ (-(k : ℤ)))
    (hy0 : 0 < y) (hy1 : y ≤ 1)
    (hside : 1 ≤ bracketComplexity M p x (y / 4))
    (hnum : (ρ - 1) ^ k ≤ ρ ^ (k - s)) :
    let β : ℝ := (ρ - 1) / (ρ - 2)
    k + lambdaVal M p x y ≤
      bracketComplexity M ⌊(2 : ℝ) ^ k * β ^ s * (p : ℝ)⌋₊ ((2 : ℝ) ^ k * x) (y ^ (ρ ^ s)) :=
  (iterated_partition_bundled M hρ hsk hp hx0 hxk hy0 hy1 hside hnum).trans
    (lambdaVal_le_zero _ _ _ _)

/-- Seed Corollary (Corollary `cor:iterated-partition-seed`, `main.tex:3143-3166`). -/
theorem iterated_partition_seed (M : BoolGame) {ρ x y H : ℝ} {s k p : ℕ}
    (hρ : 2 < ρ) (hsk : s ≤ k) (hp : 1 ≤ p)
    (hx0 : 0 < x) (hxk : x ≤ (2 : ℝ) ^ (-(k : ℤ)))
    (hy0 : 0 < y) (hy1 : y ≤ 1)
    (hside : 1 ≤ bracketComplexity M p x (y / 4))
    (hnum : (ρ - 1) ^ k ≤ ρ ^ (k - s))
    (hH0 : H ≤ (bracketComplexity M p x y : ℝ))
    (hH1 : H - 1 ≤ (bracketComplexity M p x (y / 2) : ℝ))
    (hH2 : H - 2 ≤ (bracketComplexity M p x (y / 4) : ℝ)) :
    let β : ℝ := (ρ - 1) / (ρ - 2)
    (k : ℝ) + H ≤
      (bracketComplexity M ⌊(2 : ℝ) ^ k * β ^ s * (p : ℝ)⌋₊
        ((2 : ℝ) ^ k * x) (y ^ (ρ ^ s)) : ℝ) := by
  have hL : H ≤ (lambdaVal M p x y : ℝ) := by
    dsimp [lambdaVal]
    rw [Nat.cast_min, Nat.cast_min, le_min_iff, le_min_iff]
    refine ⟨hH0, ?_, ?_⟩
    · push_cast; linarith
    · push_cast; linarith
  have hmain := iterated_partition M hρ hsk hp hx0 hxk hy0 hy1 hside hnum
  have hmainR : (k : ℝ) + (lambdaVal M p x y : ℝ) ≤
      (bracketComplexity M ⌊(2 : ℝ) ^ k * ((ρ - 1) / (ρ - 2)) ^ s * (p : ℝ)⌋₊
        ((2 : ℝ) ^ k * x) (y ^ (ρ ^ s)) : ℝ) := by exact_mod_cast hmain
  linarith

/-! ### Seed Collapse and General One-Round Alternation Theorem -/

/-- Seed Collapse Lemma (Lemma `lem:seed-collapse`, `main.tex:3172-3213`):
for `3/8 < a` and `k ≥ 5`, if `D(M[1, 2^{-k-a}, 2^{-3}]) ≥ 1`, then
`Λ_M(6, 2^{3-k-a}, 2^{-1}) ≥ 3 + Λ_M(1, 2^{-k-a}, 2^{-3/8})`. -/
theorem seed_collapse (M : BoolGame) {a : ℝ} {k : ℕ}
    (ha : (3 : ℝ) / 8 < a) (hk : 5 ≤ k)
    (hside : 1 ≤ bracketComplexity M 1 ((2 : ℝ) ^ (-(k : ℝ) - a)) ((2 : ℝ) ^ (-3 : ℝ))) :
    3 + lambdaVal M 1 ((2 : ℝ) ^ (-(k : ℝ) - a)) ((2 : ℝ) ^ (-(3 : ℝ) / 8)) ≤
      lambdaVal M 6 ((2 : ℝ) ^ (3 - (k : ℝ) - a)) ((2 : ℝ) ^ (-1 : ℝ)) := by
  have hkR : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h2pos : (0 : ℝ) < 2 := by norm_num
  -- Step 1: Column ladder step with p = 3, τ = 1/3
  have hx1_le : (2 : ℝ) ^ (2 - (k : ℝ) - a) ≤ 1 / 2 := by
    have : (2 : ℝ) ^ (2 - (k : ℝ) - a) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    simpa [Real.rpow_neg_one] using this
  have h2x1 : 2 * (2 : ℝ) ^ (2 - (k : ℝ) - a) = (2 : ℝ) ^ (3 - (k : ℝ) - a) := by
    rw [show (2 : ℝ) * (2 : ℝ) ^ (2 - (k : ℝ) - a) =
        (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (2 - (k : ℝ) - a) by norm_num, ← Real.rpow_add h2pos]
    congr 1; ring
  have hy1_div : (2 : ℝ) ^ (-1 : ℝ) / 4 = (2 : ℝ) ^ (-3 : ℝ) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_sub h2pos]
    congr 1; norm_num
  have hside1 : 1 ≤ bracketComplexity M (2 * 3) (2 * (2 : ℝ) ^ (2 - (k : ℝ) - a))
      ((2 : ℝ) ^ (-1 : ℝ) / 4) := by
    rw [h2x1, hy1_div]
    exact hside.trans (bracketComplexity_mono M le_rfl (by omega)
      (Real.rpow_pos_of_pos h2pos _)
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
      (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith))
      (Real.rpow_pos_of_pos h2pos _) le_rfl
      (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)))
  have hstep1 := lambdaVal_col_step M (p := 3) (τ := 1 / 3) (by omega)
    (by norm_num) (by norm_num) (Real.rpow_pos_of_pos h2pos _) hx1_le
    (Real.rpow_pos_of_pos h2pos _)
    (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)) hside1
  rw [h2x1, show 2 * 3 = 6 by norm_num] at hstep1
  have hfl1 : ⌊((3 : ℕ) : ℝ) * (1 - (1 : ℝ) / 3)⌋₊ + 1 = 3 := by
    have : ((3 : ℕ) : ℝ) * (1 - (1 : ℝ) / 3) = (2 : ℕ) := by norm_num
    rw [this, Nat.floor_natCast]
  have hu1 : ((2 : ℝ) ^ (-1 : ℝ)) ^ (1 / (1 + (1 : ℝ) / 3)) = (2 : ℝ) ^ (-(3 : ℝ) / 4) := by
    rw [← Real.rpow_mul h2pos.le]; congr 1; norm_num
  have hv1 : ((2 : ℝ) ^ (-1 : ℝ)) ^ ((1 / 3 : ℝ) / (1 + (1 : ℝ) / 3)) =
      (2 : ℝ) ^ (-(1 : ℝ) / 4) := by
    rw [← Real.rpow_mul h2pos.le]; congr 1; norm_num
  rw [hfl1, hu1, hv1] at hstep1
  have hmono1 : lambdaVal M 3 ((2 : ℝ) ^ (2 - (k : ℝ) - a)) ((2 : ℝ) ^ (-(3 : ℝ) / 4)) ≤
      lambdaVal M 3 ((2 : ℝ) ^ (2 - (k : ℝ) - a)) ((2 : ℝ) ^ (-(1 : ℝ) / 4)) :=
    lambdaVal_mono M (by omega) le_rfl (Real.rpow_pos_of_pos h2pos _) le_rfl
      (by linarith) (Real.rpow_pos_of_pos h2pos _)
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
      (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num))
  -- Step 2: Row ladder step with p = 1, δ = 1
  have hx2_le : (2 : ℝ) ^ (1 - (k : ℝ) - a) ≤ 1 / 2 := by
    have : (2 : ℝ) ^ (1 - (k : ℝ) - a) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    simpa [Real.rpow_neg_one] using this
  have h2x2 : 2 * (2 : ℝ) ^ (1 - (k : ℝ) - a) = (2 : ℝ) ^ (2 - (k : ℝ) - a) := by
    rw [show (2 : ℝ) * (2 : ℝ) ^ (1 - (k : ℝ) - a) =
        (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (1 - (k : ℝ) - a) by norm_num, ← Real.rpow_add h2pos]
    congr 1; ring
  have hy2_div : (2 : ℝ) ^ (-(3 : ℝ) / 4) / 4 = (2 : ℝ) ^ (-(11 : ℝ) / 4) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_sub h2pos]
    congr 1; norm_num
  have hside2 : 1 ≤ bracketComplexity M (2 * 1) (2 * (2 : ℝ) ^ (1 - (k : ℝ) - a))
      ((2 : ℝ) ^ (-(3 : ℝ) / 4) / 4) := by
    rw [h2x2, hy2_div]
    exact hside.trans (bracketComplexity_mono M le_rfl (by omega)
      (Real.rpow_pos_of_pos h2pos _)
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
      (by linarith)
      (Real.rpow_pos_of_pos h2pos _)
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
      (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)))
  have hstep2 := lambdaVal_row_step M (p := 1) (δ := 1) le_rfl (Or.inr rfl)
    (Real.rpow_pos_of_pos h2pos _) hx2_le (Real.rpow_pos_of_pos h2pos _)
    (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)) hside2
  rw [h2x2] at hstep2
  -- Step 3: Column ladder step with p = 1, τ = 1
  have hx3_le : (2 : ℝ) ^ (-(k : ℝ) - a) ≤ 1 / 2 := by
    have : (2 : ℝ) ^ (-(k : ℝ) - a) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    simpa [Real.rpow_neg_one] using this
  have h2x3 : 2 * (2 : ℝ) ^ (-(k : ℝ) - a) = (2 : ℝ) ^ (1 - (k : ℝ) - a) := by
    rw [show (2 : ℝ) * (2 : ℝ) ^ (-(k : ℝ) - a) =
        (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(k : ℝ) - a) by norm_num, ← Real.rpow_add h2pos]
    congr 1; ring
  have hside3 : 1 ≤ bracketComplexity M (2 * 1) (2 * (2 : ℝ) ^ (-(k : ℝ) - a))
      ((2 : ℝ) ^ (-(3 : ℝ) / 4) / 4) := by
    rw [h2x3, hy2_div]
    exact hside.trans (bracketComplexity_mono M le_rfl (by omega)
      (Real.rpow_pos_of_pos h2pos _)
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
      (by linarith)
      (Real.rpow_pos_of_pos h2pos _)
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
      (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)))
  have hstep3 := lambdaVal_col_step M (p := 1) (τ := 1) le_rfl
    (by norm_num) le_rfl (Real.rpow_pos_of_pos h2pos _) hx3_le (Real.rpow_pos_of_pos h2pos _)
    (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)) hside3
  rw [h2x3] at hstep3
  have hfl3 : ⌊((1 : ℕ) : ℝ) * (1 - (1 : ℝ))⌋₊ + 1 = 1 := by simp
  have hu3 : ((2 : ℝ) ^ (-(3 : ℝ) / 4)) ^ (1 / (1 + (1 : ℝ))) = (2 : ℝ) ^ (-(3 : ℝ) / 8) := by
    rw [← Real.rpow_mul h2pos.le]; congr 1; norm_num
  rw [hfl3, hu3] at hstep3
  rw [show 2 * 1 + 1 = 3 by norm_num, show 1 + 1 = 2 by norm_num] at hstep2
  rw [show 2 * 1 = 2 by norm_num] at hstep3
  omega

/-- Theorem `thm:induction-k` (`main.tex:3225-3327`): general one-round alternation lower bound. -/
theorem induction_step_general (M : BoolGame) {a : ℝ} {k : ℕ}
    (ha : (3 : ℝ) / 8 < a) (hk : 5 ≤ k)
    (hcond : Real.sqrt ((k : ℝ) + a) - 1 ≤
      ((k : ℝ) + a) ^ ((1 : ℝ) / 2 - 1 / ((k : ℝ) - 3)))
    (hside : 1 ≤ bracketComplexity M 1 ((2 : ℝ) ^ (-(k : ℝ) - a)) ((2 : ℝ) ^ (-3 : ℝ))) :
    let Q_k : ℕ :=
      ⌈(2 : ℝ) ^ k * ((3 * (2 : ℝ) ^ a - 3) / ((2 : ℝ) ^ ((13 : ℝ) / 8) * (2 : ℝ) ^ a - 4)) *
        ((Real.sqrt ((k : ℝ) + a) - 1) / (Real.sqrt ((k : ℝ) + a) - 2)) ^ 2⌉₊
    k + lambdaVal M 1 ((2 : ℝ) ^ (-(k : ℝ) - a)) ((2 : ℝ) ^ (-(3 : ℝ) / 8)) ≤
      bracketComplexity (M.interlace Q_k) 1 ((2 : ℝ) ^ (-(3 : ℝ) / 8))
        ((2 : ℝ) ^ (-(k : ℝ) - a)) := by
  intro Q_k
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hkR : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  set ρ : ℝ := Real.sqrt ((k : ℝ) + a)
  set β : ℝ := (ρ - 1) / (ρ - 2)
  set α : ℝ := (2 : ℝ) ^ (a - (3 : ℝ) / 8)
  set x0 : ℝ := (2 : ℝ) ^ (-(k : ℝ) - a)
  have hka_gt4 : 4 < (k : ℝ) + a := by linarith
  have hρ_gt2 : 2 < ρ := by
    dsimp [ρ]
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) hka_gt4
  have hρ_sq : ρ ^ 2 = (k : ℝ) + a := Real.sq_sqrt (by linarith)
  have hβ_gt1 : 1 < β := by
    dsimp [β]; rw [one_lt_div (by linarith)]; linarith
  have hα_gt1 : 1 < α := by
    dsimp [α]
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (by linarith : (0 : ℝ) < a - 3 / 8)
  have h2a_gt1 : 1 < (2 : ℝ) ^ a := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (by linarith : (0 : ℝ) < a)
  have h2na_pos : 0 < (2 : ℝ) ^ (-a) := Real.rpow_pos_of_pos h2pos _
  have h2na_lt1 : (2 : ℝ) ^ (-a) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hα_mul : α * (2 : ℝ) ^ (-a) = (2 : ℝ) ^ (-(3 : ℝ) / 8) := by
    dsimp [α]; rw [← Real.rpow_add h2pos]; congr 1; ring
  -- Relate Q_k's factor to (α - 1) 2^{-a} / (1 - 2^{-a})
  have hden_pos : 0 < (2 : ℝ) ^ ((13 : ℝ) / 8) * (2 : ℝ) ^ a - 4 := by
    have h1 : (2 : ℝ) ^ ((13 : ℝ) / 8) * (2 : ℝ) ^ a = 4 * α := by
      dsimp [α]
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
        ← Real.rpow_add h2pos, ← Real.rpow_add h2pos]
      congr 1; ring
    linarith
  have hfactor : ((α - 1) * (2 : ℝ) ^ (-a) / (1 - (2 : ℝ) ^ (-a))) *
      ((3 * (2 : ℝ) ^ a - 3) / ((2 : ℝ) ^ ((13 : ℝ) / 8) * (2 : ℝ) ^ a - 4)) = 3 / 4 := by
    have h2a_ne : (2 : ℝ) ^ a ≠ 0 := (Real.rpow_pos_of_pos h2pos a).ne'
    have h2a_inv : (2 : ℝ) ^ (-a) = ((2 : ℝ) ^ a)⁻¹ := Real.rpow_neg h2pos.le a
    have h1 : (2 : ℝ) ^ ((13 : ℝ) / 8) * (2 : ℝ) ^ a = 4 * α := by
      dsimp [α]
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
        ← Real.rpow_add h2pos, ← Real.rpow_add h2pos]
      congr 1; ring
    rw [h1, h2a_inv]
    have hne1 : 1 - ((2 : ℝ) ^ a)⁻¹ ≠ 0 := by
      have : ((2 : ℝ) ^ a)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h2a_gt1
      linarith
    have hne2 : 4 * α - 4 ≠ 0 := by linarith
    field_simp [h2a_ne, hne1, hne2]
  set target : ℝ := (2 : ℝ) ^ (k - 3) * β ^ 2 * 6
  set P_k : ℕ := ⌊(Q_k : ℝ) * (α - 1) * (2 : ℝ) ^ (-a) / (1 - (2 : ℝ) ^ (-a))⌋₊
  have htarget_le : target ≤ (Q_k : ℝ) * (α - 1) * (2 : ℝ) ^ (-a) / (1 - (2 : ℝ) ^ (-a)) := by
    have hQ_ge : (2 : ℝ) ^ k *
        ((3 * (2 : ℝ) ^ a - 3) / ((2 : ℝ) ^ ((13 : ℝ) / 8) * (2 : ℝ) ^ a - 4)) * β ^ 2 ≤
        (Q_k : ℝ) := Nat.le_ceil _
    have hcoeff_pos : 0 < (α - 1) * (2 : ℝ) ^ (-a) / (1 - (2 : ℝ) ^ (-a)) := by
      have : 0 < 1 - (2 : ℝ) ^ (-a) := by linarith
      positivity
    have hmul := mul_le_mul_of_nonneg_left hQ_ge hcoeff_pos.le
    have h2k_split : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 3) * 8 := by
      conv_lhs => rw [show k = (k - 3) + 3 by omega, pow_add]
      norm_num
    calc target = (2 : ℝ) ^ (k - 3) * β ^ 2 * 6 := rfl
      _ = ((α - 1) * (2 : ℝ) ^ (-a) / (1 - (2 : ℝ) ^ (-a))) *
          ((2 : ℝ) ^ k * ((3 * (2 : ℝ) ^ a - 3) / ((2 : ℝ) ^ ((13 : ℝ) / 8) * (2 : ℝ) ^ a - 4)) *
            β ^ 2) := by
        rw [h2k_split]
        have := congrArg (fun u ↦ (2 : ℝ) ^ (k - 3) * 8 * β ^ 2 * u) hfactor
        linarith
      _ ≤ ((α - 1) * (2 : ℝ) ^ (-a) / (1 - (2 : ℝ) ^ (-a))) * (Q_k : ℝ) := hmul
      _ = (Q_k : ℝ) * (α - 1) * (2 : ℝ) ^ (-a) / (1 - (2 : ℝ) ^ (-a)) := by ring
  have hPk_ge : ⌊target⌋₊ ≤ P_k := Nat.floor_mono htarget_le
  have htarget_ge1 : 1 ≤ ⌊target⌋₊ := by
    apply Nat.le_floor
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k - 3) := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have h2 : (1 : ℝ) ≤ β ^ 2 := one_le_pow₀ hβ_gt1.le
    dsimp [target]
    have h12 : (1 : ℝ) ≤ (2 : ℝ) ^ (k - 3) * β ^ 2 := by nlinarith
    push_cast; linarith
  have hPk_ge1 : 1 ≤ P_k := htarget_ge1.trans hPk_ge
  have hx0_pos : 0 < x0 := Real.rpow_pos_of_pos h2pos _
  have hx0_le1 : x0 ≤ 1 := by
    dsimp [x0]; exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  -- Apply Extended Balancing Lemma + Monotonicity
  have hbal := bracketComplexity_balancing M (p := Q_k) (y := x0) hα_gt1 h2na_pos h2na_lt1
    (by rw [hα_mul]; exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num))
    hx0_pos hx0_le1 hPk_ge1
  rw [hα_mul] at hbal
  have hmo := bracketComplexity_mono M htarget_ge1 hPk_ge h2na_pos le_rfl h2na_lt1.le
    hx0_pos le_rfl hx0_le1
  -- Apply Iterated Partition Lemma with k' = k - 3, s = 2, p = 6, x = 2^{3-k-a}, y = 2^{-1}
  have hnum_equiv : (ρ - 1) ^ (k - 3) ≤ ρ ^ ((k - 3) - 2) := by
    have hk3_pos : (0 : ℝ) < (k : ℝ) - 3 := by linarith
    have hk3_cast : ((k - 3 : ℕ) : ℝ) = (k : ℝ) - 3 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    have hpow := Real.rpow_le_rpow (by linarith : 0 ≤ ρ - 1) hcond hk3_pos.le
    rw [← Real.rpow_mul (by linarith : 0 ≤ (k : ℝ) + a)] at hpow
    have hexp : ((1 : ℝ) / 2 - 1 / ((k : ℝ) - 3)) * ((k : ℝ) - 3) = ((k : ℝ) - 5) / 2 := by
      field_simp [hk3_pos.ne']; ring
    rw [hexp] at hpow
    rw [← hk3_cast, Real.rpow_natCast] at hpow
    have hrhs : ((k : ℝ) + a) ^ (((k : ℝ) - 5) / 2) = ρ ^ ((k - 3) - 2) := by
      have hk5_cast : (((k - 3) - 2 : ℕ) : ℝ) = (k : ℝ) - 5 := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      rw [← Real.rpow_natCast, hk5_cast, ← hρ_sq, ← Real.rpow_natCast,
        ← Real.rpow_mul (by linarith : 0 ≤ ρ)]
      congr 1; push_cast; ring
    rw [hrhs] at hpow
    exact hpow
  have hx_bound : (2 : ℝ) ^ (3 - (k : ℝ) - a) ≤ (2 : ℝ) ^ (-((k - 3 : ℕ) : ℤ)) := by
    rw [← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast, Nat.cast_sub (by omega : 3 ≤ k)]
    push_cast
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hside6 : 1 ≤ bracketComplexity M 6
      ((2 : ℝ) ^ (3 - (k : ℝ) - a)) ((2 : ℝ) ^ (-1 : ℝ) / 4) := by
    have hdiv4 : (2 : ℝ) ^ (-1 : ℝ) / 4 = (2 : ℝ) ^ (-3 : ℝ) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_sub h2pos]
      congr 1; norm_num
    rw [hdiv4]
    exact hside.trans (bracketComplexity_mono M le_rfl (by omega)
      (Real.rpow_pos_of_pos h2pos _)
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
      (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith))
      (Real.rpow_pos_of_pos h2pos _) le_rfl
      (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)))
  have hiter := iterated_partition M (s := 2) (k := k - 3) (p := 6) hρ_gt2 (by omega) (by omega)
    (Real.rpow_pos_of_pos h2pos _) hx_bound (Real.rpow_pos_of_pos h2pos _)
    (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)) hside6 hnum_equiv
  dsimp only at hiter
  have hx_end : (2 : ℝ) ^ (k - 3) * (2 : ℝ) ^ (3 - (k : ℝ) - a) = (2 : ℝ) ^ (-a) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add h2pos]
    congr 1
    rw [Nat.cast_sub (by omega : 3 ≤ k)]
    push_cast; ring
  have hy_end : ((2 : ℝ) ^ (-1 : ℝ)) ^ (ρ ^ 2) = x0 := by
    rw [hρ_sq, ← Real.rpow_mul h2pos.le]
    dsimp [x0]; congr 1; ring
  have hp_end : (2 : ℝ) ^ (k - 3) * ((ρ - 1) / (ρ - 2)) ^ 2 * ((6 : ℕ) : ℝ) = target := by
    dsimp [target, β]
  rw [hx_end, hy_end, hp_end] at hiter
  have hseed := seed_collapse M ha hk hside
  change 3 + lambdaVal M 1 x0 ((2 : ℝ) ^ (-(3 : ℝ) / 8)) ≤ _ at hseed
  change bracketComplexity M P_k (2 ^ (-a)) x0 ≤ _ at hbal
  omega

end Papers.arxiv_2411_19003
