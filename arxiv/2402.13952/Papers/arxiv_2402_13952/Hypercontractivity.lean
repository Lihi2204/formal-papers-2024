module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreejata Kishor Bhattacharya,
   "Aaronson-Ambainis Conjecture Is True For Random Restrictions", arXiv:2402.13952,
   https://arxiv.org/abs/2402.13952. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13952.Defs
import CslibFrontier.Foundations.BooleanAnalysis.Bonami
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hypercontractive Inequalities for Low-Degree Functions

Proves Lemma 5.6 (`lemma:BGB_biased`, `main.tex:355-364`) and Lemma 5.7
(`lemma:hypercontractivity`, `main.tex:365-375`) unconditionally under standard Lean axioms.

* **Lemma 5.6**: for any degree-`≤ k` function `f` on the Boolean cube,
  `𝔼[f² · 1_{f² ≤ 18^k 𝔼[f²]}] ≥ (1 / 2) 𝔼[f²]`, proved directly from the Bonami lemma
  `Cslib.BitString.expect_pow_four_le`.
* **`p`-biased Bonami `(2, 4)` inequality**: for `p ∈ [1/4, 3/4]` and any degree-`≤ k` function
  `f`, `bernoulliAverage p (f ^ 4) ≤ 81 ^ k * (bernoulliAverage p (f ^ 2)) ^ 2`, proved by
  induction on the number of coordinates using the `p`-biased orthonormal coordinate variable.
* **Lemma 5.7**: for `ρ ∈ [-1/2, 1/2]` and any degree-`≤ k` function `f`,
  `Pr_{z ← N_ρ(x₀)}[f(z) - f(x₀) ≥ μ] ≥ 1 / 324 ^ k` where `μ = E_{z ← N_ρ(x₀)}[f(z) - f(x₀)]`,
  deduced from the `p`-biased fourth-moment bound via repeated Cauchy–Schwarz.

## Main results

* `Papers.arxiv_2402_13952.expect_sq_mul_indicator_le_ge_half`: Lemma 5.6 with explicit
  constant `W = 18`.
* `Papers.arxiv_2402_13952.lemma_BGB_biased`: existential form of Lemma 5.6.
* `Papers.arxiv_2402_13952.bernoulliAverage_pow_four_le`: `p`-biased `(2, 4)` Bonami bound
  for `p ∈ [1/4, 3/4]`.
* `Papers.arxiv_2402_13952.noiseProb_ge_mean_ge_inv_pow`: Lemma 5.7 with explicit constant
  `B = 324`.
* `Papers.arxiv_2402_13952.lemma_hypercontractivity`: existential form of Lemma 5.7.
-/

public section

namespace Papers.arxiv_2402_13952

open Finset Cslib Cslib.BitString
open scoped BigOperators

section BGBBiased

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Lemma 5.6** (explicit constant `W = 18`): a degree-`≤ k` function retains at least half of
its `L²` mass on `{z | f z ^ 2 ≤ 18 ^ k * 𝔼[f²]}`. -/
theorem expect_sq_mul_indicator_le_ge_half {k : ℕ} {f : (ι → Bool) → ℝ}
    (hf : f ∈ lowDegree ℝ ι k) :
    (1 / 2 : ℝ) * 𝔼 z, f z ^ 2 ≤
      𝔼 z, f z ^ 2 * indicatorReal (f z ^ 2 ≤ (18 : ℝ) ^ k * 𝔼 y, f y ^ 2) := by
  set σ2 := 𝔼 y, f y ^ 2 with hσ2
  have hσ2_nonneg : 0 ≤ σ2 := expect_nonneg fun _ _ ↦ sq_nonneg _
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · -- Degree `0`: `f` is constant, so `f z ^ 2 = σ2` everywhere.
    have hdeg0 := mem_lowDegree_iff_fourierCoeff_eq_zero.1 hf
    have hconst (z : ι → Bool) : f z = fourierCoeff f ∅ := by
      rw [← sum_fourierCoeff_mul_chi f z, sum_eq_single ∅]
      · simp
      · intro S _ hS
        rw [hdeg0 S (card_pos.2 (nonempty_iff_ne_empty.2 hS)), zero_mul]
      · simp
    have hsq (z : ι → Bool) : f z ^ 2 = σ2 := by
      rw [hσ2, expect_congr rfl fun y _ ↦ by rw [hconst y], expect_const univ_nonempty, hconst z]
    have hind (z : ι → Bool) :
        f z ^ 2 * indicatorReal (f z ^ 2 ≤ (18 : ℝ) ^ 0 * σ2) = f z ^ 2 := by
      rw [pow_zero, one_mul, indicatorReal_of_true (hsq z).le, mul_one]
    rw [expect_congr rfl fun z _ ↦ hind z]
    linarith
  rcases hσ2_nonneg.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]
    exact expect_nonneg fun z _ ↦ mul_nonneg (sq_nonneg _) (indicatorReal_nonneg _)
  set M := (18 : ℝ) ^ k * σ2
  have hM : 0 < M := mul_pos (by positivity) hpos
  have htail : 𝔼 z, f z ^ 2 * indicatorReal (¬ f z ^ 2 ≤ M) ≤ (1 / 2 : ℝ) * σ2 := by
    have hpt (z : ι → Bool) :
        f z ^ 2 * indicatorReal (¬ f z ^ 2 ≤ M) ≤ f z ^ 4 / M := by
      by_cases h : f z ^ 2 ≤ M
      · rw [indicatorReal_of_false (not_not.2 h), mul_zero]
        positivity
      · rw [indicatorReal_of_true h, mul_one, le_div_iff₀ hM]
        have hlt : M < f z ^ 2 := not_le.1 h
        nlinarith [sq_nonneg (f z)]
    calc 𝔼 z, f z ^ 2 * indicatorReal (¬ f z ^ 2 ≤ M)
        ≤ 𝔼 z, f z ^ 4 / M := expect_le_expect fun z _ ↦ hpt z
      _ = (𝔼 z, f z ^ 4) / M := (expect_div _ _ _).symm
      _ ≤ ((9 : ℝ) ^ k * σ2 ^ 2) / M := by
          gcongr
          exact expect_pow_four_le hf
      _ = (1 / 2 : ℝ) ^ k * σ2 := by
          have h18 : (18 : ℝ) ^ k = 2 ^ k * 9 ^ k := by
            rw [← mul_pow]; norm_num
          simp only [M, h18]
          field_simp
          rw [← mul_pow]
          norm_num
      _ ≤ (1 / 2 : ℝ) * σ2 := by
          gcongr
          calc (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ 1 :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
            _ = 1 / 2 := pow_one _
  have hsplit : 𝔼 z, f z ^ 2 * indicatorReal (f z ^ 2 ≤ M) +
      𝔼 z, f z ^ 2 * indicatorReal (¬ f z ^ 2 ≤ M) = σ2 := by
    rw [← expect_add_distrib]
    exact expect_congr rfl fun z _ ↦ by rw [← mul_add, indicatorReal_add_not, mul_one]
  linarith

/-- **Lemma 5.6** (`lemma:BGB_biased`, `main.tex:355-364`): existential statement. -/
theorem lemma_BGB_biased :
    ∃ W : ℝ, 0 < W ∧ ∀ {n k : ℕ} (f : (Fin n → Bool) → ℝ),
      f ∈ lowDegree ℝ (Fin n) k →
      (1 / 2 : ℝ) * 𝔼 z, f z ^ 2 ≤
        𝔼 z, f z ^ 2 * indicatorReal (f z ^ 2 ≤ W ^ k * 𝔼 y, f y ^ 2) :=
  ⟨18, by norm_num, fun _ hf ↦ expect_sq_mul_indicator_le_ge_half hf⟩

end BGBBiased

/-! ### `p`-biased Bonami `(2, 4)` hypercontractivity -/

section BiasedBonami

/-- Cauchy–Schwarz inequality for `bernoulliAverage p` when `0 ≤ p ≤ 1`. -/
private theorem bernoulliAverage_mul_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f g : (ι → Bool) → ℝ) :
    (bernoulliAverage p fun x ↦ f x * g x) ^ 2 ≤
      bernoulliAverage p (fun x ↦ f x ^ 2) * bernoulliAverage p (fun x ↦ g x ^ 2) := by
  set A := bernoulliAverage p (fun x ↦ f x ^ 2)
  set B := bernoulliAverage p (fun x ↦ f x * g x)
  set C := bernoulliAverage p (fun x ↦ g x ^ 2)
  have hnonneg (t : ℝ) : 0 ≤ A * t ^ 2 + 2 * B * t + C := by
    have hq : A * t ^ 2 + 2 * B * t + C = bernoulliAverage p fun x ↦ (t * f x + g x) ^ 2 := by
      have hexp : (fun x ↦ (t * f x + g x) ^ 2) =
          fun x ↦ t ^ 2 * f x ^ 2 + ((2 * t) * (f x * g x) + g x ^ 2) := by
        funext x; ring
      rw [hexp, bernoulliAverage_add, bernoulliAverage_add, bernoulliAverage_const_mul,
        bernoulliAverage_const_mul]
      ring
    rw [hq]
    simpa only [bernoulliAverage_const] using
      bernoulliAverage_mono hp0 hp1 (f := fun _ ↦ 0) fun x ↦ sq_nonneg _
  have hA : 0 ≤ A := by
    simpa only [bernoulliAverage_const] using
      bernoulliAverage_mono hp0 hp1 (f := fun _ ↦ 0) fun x ↦ sq_nonneg (f x)
  rcases hA.eq_or_lt with hA0 | hApos
  · by_contra hgt
    push Not at hgt
    have hBne : B ≠ 0 := fun hB0 ↦ by
      have hC : 0 ≤ C := by simpa using hnonneg 0
      rw [hB0, zero_pow two_ne_zero, ← hA0, zero_mul] at hgt
      linarith
    have hcontra := hnonneg (-(C + 1) / (2 * B))
    rw [← hA0, zero_mul, zero_add] at hcontra
    have hsimp : 2 * B * (-(C + 1) / (2 * B)) + C = -1 := by field_simp; ring
    linarith
  · have h := hnonneg (-B / A)
    have hsimp : A * (-B / A) ^ 2 + 2 * B * (-B / A) + C = (A * C - B ^ 2) / A := by
      field_simp; ring
    rw [hsimp, div_nonneg_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
    · linarith
    · linarith

/-- Triangle inequality in `L²` for `bernoulliAverage p` on nonnegative functions. -/
private theorem sqrt_bernoulliAverage_add_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (u v : (ι → Bool) → ℝ) :
    √(bernoulliAverage p fun x ↦ (u x + v x) ^ 2) ≤
      √(bernoulliAverage p fun x ↦ u x ^ 2) + √(bernoulliAverage p fun x ↦ v x ^ 2) := by
  have hu : 0 ≤ bernoulliAverage p (fun x ↦ u x ^ 2) := by
    simpa only [bernoulliAverage_const] using
      bernoulliAverage_mono hp0 hp1 (f := fun _ ↦ 0) fun x ↦ sq_nonneg (u x)
  have hv : 0 ≤ bernoulliAverage p (fun x ↦ v x ^ 2) := by
    simpa only [bernoulliAverage_const] using
      bernoulliAverage_mono hp0 hp1 (f := fun _ ↦ 0) fun x ↦ sq_nonneg (v x)
  have hcs := bernoulliAverage_mul_sq_le hp0 hp1 u v
  have hcross : bernoulliAverage p (fun x ↦ u x * v x) ≤
      √(bernoulliAverage p fun x ↦ u x ^ 2) * √(bernoulliAverage p fun x ↦ v x ^ 2) := by
    rw [← Real.sqrt_mul hu]
    exact Real.le_sqrt_of_sq_le hcs
  have hexp : bernoulliAverage p (fun x ↦ (u x + v x) ^ 2) =
      bernoulliAverage p (fun x ↦ u x ^ 2) +
        2 * bernoulliAverage p (fun x ↦ u x * v x) +
        bernoulliAverage p (fun x ↦ v x ^ 2) := by
    have hpt : (fun x ↦ (u x + v x) ^ 2) = fun x ↦ u x ^ 2 + (2 * (u x * v x) + v x ^ 2) := by
      funext x; ring
    rw [hpt, bernoulliAverage_add, bernoulliAverage_add, bernoulliAverage_const_mul]
    ring
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [hexp, add_sq, Real.sq_sqrt hu, Real.sq_sqrt hv]
  linarith

/-- One-bit `p`-biased orthonormal random variable `φ_p`. -/
private noncomputable def biasedChar (p : ℝ) (b : Bool) : ℝ :=
  if b then √((1 - p) / p) else -√(p / (1 - p))

/-- One-bit `(2, 4)` hypercontractivity inequality for `p ∈ [1/4, 3/4]`. -/
private theorem oneBit_biased_pow_four_le {p : ℝ} (hp1 : (1 / 4 : ℝ) ≤ p) (hp2 : p ≤ 3 / 4)
    (a b : ℝ) :
    (1 - p) * (a + b * biasedChar p false) ^ 4 + p * (a + b * biasedChar p true) ^ 4 ≤
      (a ^ 2 + 9 * b ^ 2) ^ 2 := by
  set q := 1 - p with hq
  have hp_pos : 0 < p := by linarith
  have hq_pos : 0 < q := by linarith
  have hpq_ge : (3 / 16 : ℝ) ≤ p * q := by nlinarith
  have hpq_pos : 0 < p * q := by linarith
  set φ0 := biasedChar p false
  set φ1 := biasedChar p true
  have hφ0 : φ0 = -√(p / q) := by simp [φ0, biasedChar, q]
  have hφ1 : φ1 = √(q / p) := by simp [φ1, biasedChar, q]
  have hm1 : q * φ0 + p * φ1 = 0 := by
    rw [hφ0, hφ1, Real.sqrt_div hp_pos.le, Real.sqrt_div hq_pos.le]
    have hsp : 0 < √p := Real.sqrt_pos.2 hp_pos
    have hsq : 0 < √q := Real.sqrt_pos.2 hq_pos
    field_simp
    nlinarith [Real.sq_sqrt hp_pos.le, Real.sq_sqrt hq_pos.le]
  have hφ0_sq : φ0 ^ 2 = p / q := by
    rw [hφ0, neg_sq, Real.sq_sqrt (div_nonneg hp_pos.le hq_pos.le)]
  have hφ1_sq : φ1 ^ 2 = q / p := by
    rw [hφ1, Real.sq_sqrt (div_nonneg hq_pos.le hp_pos.le)]
  have hm2 : q * φ0 ^ 2 + p * φ1 ^ 2 = 1 := by
    rw [hφ0_sq, hφ1_sq]
    have h1 : q * (p / q) = p := mul_div_cancel₀ p hq_pos.ne'
    have h2 : p * (q / p) = q := mul_div_cancel₀ q hp_pos.ne'
    linarith [h1, h2, hq]
  have hm3_abs : |q * φ0 ^ 3 + p * φ1 ^ 3| ≤ 2 := by
    have heq : q * φ0 ^ 3 + p * φ1 ^ 3 = (q - p) / √(p * q) := by
      have h30 : φ0 ^ 3 = -(p / q) * √(p / q) := by
        rw [pow_succ, hφ0_sq, hφ0]; ring
      have h31 : φ1 ^ 3 = (q / p) * √(q / p) := by
        rw [pow_succ, hφ1_sq, hφ1]
      rw [h30, h31, Real.sqrt_div hp_pos.le, Real.sqrt_div hq_pos.le, Real.sqrt_mul hp_pos.le]
      have hsp : 0 < √p := Real.sqrt_pos.2 hp_pos
      have hsq : 0 < √q := Real.sqrt_pos.2 hq_pos
      field_simp
      have hp' : √p ^ 2 = p := Real.sq_sqrt hp_pos.le
      have hq' : √q ^ 2 = q := Real.sq_sqrt hq_pos.le
      nlinarith [hq]
    rw [heq, abs_div, abs_of_pos (Real.sqrt_pos.2 hpq_pos), div_le_iff₀ (Real.sqrt_pos.2 hpq_pos)]
    have hsqrt : (1 / 4 : ℝ) ≤ √(p * q) := by
      have h4 : (1 / 4 : ℝ) = √(1 / 16) := by
        rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h4]
      exact Real.sqrt_le_sqrt (by linarith)
    have hqp : |q - p| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  have hm4 : q * φ0 ^ 4 + p * φ1 ^ 4 ≤ 3 := by
    have heq : q * φ0 ^ 4 + p * φ1 ^ 4 = 1 / (p * q) - 3 := by
      have h40 : φ0 ^ 4 = (p / q) ^ 2 := by rw [show φ0 ^ 4 = (φ0 ^ 2) ^ 2 by ring, hφ0_sq]
      have h41 : φ1 ^ 4 = (q / p) ^ 2 := by rw [show φ1 ^ 4 = (φ1 ^ 2) ^ 2 by ring, hφ1_sq]
      rw [h40, h41]
      field_simp
      have hpq1 : p + q = 1 := by linarith
      have hcub : p ^ 3 + q ^ 3 = (p + q) ^ 3 - 3 * p * q * (p + q) := by ring
      rw [hcub, hpq1]
      ring
    rw [heq]
    have hinv : 1 / (p * q) ≤ 16 / 3 := by
      rw [div_le_div_iff₀ hpq_pos (by norm_num : (0 : ℝ) < 3)]
      linarith
    linarith
  have hexpand :
      q * (a + b * φ0) ^ 4 + p * (a + b * φ1) ^ 4 =
        a ^ 4 * (q + p) + 4 * a ^ 3 * b * (q * φ0 + p * φ1) +
          6 * a ^ 2 * b ^ 2 * (q * φ0 ^ 2 + p * φ1 ^ 2) +
          4 * a * b ^ 3 * (q * φ0 ^ 3 + p * φ1 ^ 3) +
          b ^ 4 * (q * φ0 ^ 4 + p * φ1 ^ 4) := by ring
  rw [hexpand, hm1, hm2]
  have hqp1 : q + p = 1 := by linarith
  rw [hqp1, mul_one, mul_zero, add_zero, mul_one]
  have hab : 4 * a * b ^ 3 * (q * φ0 ^ 3 + p * φ1 ^ 3) ≤ 8 * |a| * |b| ^ 3 := by
    calc 4 * a * b ^ 3 * (q * φ0 ^ 3 + p * φ1 ^ 3)
        ≤ |4 * a * b ^ 3 * (q * φ0 ^ 3 + p * φ1 ^ 3)| := le_abs_self _
      _ = 4 * |a| * |b| ^ 3 * |q * φ0 ^ 3 + p * φ1 ^ 3| := by
          simp only [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      _ ≤ 4 * |a| * |b| ^ 3 * 2 := by gcongr
      _ = 8 * |a| * |b| ^ 3 := by ring
  have hsq_ab : 8 * |a| * |b| ^ 3 ≤ 4 * a ^ 2 * b ^ 2 + 4 * b ^ 4 := by
    have h := sq_nonneg (|a| * |b| - |b| ^ 2)
    have ha2 : |a| ^ 2 = a ^ 2 := sq_abs a
    have hb2 : |b| ^ 2 = b ^ 2 := sq_abs b
    nlinarith [ha2, hb2]
  have hb4 : 0 ≤ b ^ 4 := by positivity
  nlinarith [sq_nonneg (a * b)]

/-- Fixing the first coordinate of a degree-`≤ k` function preserves degree `≤ k`. -/
private theorem comp_cons_mem_lowDegree {n k : ℕ} {f : (Fin (n + 1) → Bool) → ℝ}
    (hf : f ∈ lowDegree ℝ (Fin (n + 1)) k) (b : Bool) :
    (fun x : Fin n → Bool ↦ f (Fin.cons b x)) ∈ lowDegree ℝ (Fin n) k := by
  refine comp_mem_lowDegree (fun i ↦ ?_) hf
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simpa using const_mem_lowDegree (R := ℝ) (ι := Fin n) 1 (bitVal ℝ b)
  · simpa using bitVal_mem_lowDegree (R := ℝ) j

/-- Taking the difference across coordinate `0` drops the degree by `1`. -/
private theorem sub_cons_mem_lowDegree {n k : ℕ} {f : (Fin (n + 1) → Bool) → ℝ}
    (hf : f ∈ lowDegree ℝ (Fin (n + 1)) (k + 1)) :
    (fun x : Fin n → Bool ↦ f (Fin.cons true x) - f (Fin.cons false x)) ∈
      lowDegree ℝ (Fin n) k := by
  have hdeg := mem_lowDegree_iff_fourierCoeff_eq_zero.1 hf
  have hderiv : Cslib.BitString.derivative (0 : Fin (n + 1)) f ∈ lowDegree ℝ (Fin (n + 1)) k := by
    rw [mem_lowDegree_iff_fourierCoeff_eq_zero]
    intro T hT
    rw [fourierCoeff_derivative]
    split_ifs with h0
    · rfl
    · exact hdeg _ (by rw [card_insert_of_notMem h0]; omega)
  have hcomp := comp_cons_mem_lowDegree hderiv false
  have heq : (fun x : Fin n → Bool ↦ f (Fin.cons true x) - f (Fin.cons false x)) =
      (-2 : ℝ) • fun x : Fin n → Bool ↦ Cslib.BitString.derivative 0 f (Fin.cons false x) := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, Cslib.BitString.derivative]
    have huf : Function.update (Fin.cons (α := fun _ ↦ Bool) false x) 0 false =
        Fin.cons (α := fun _ ↦ Bool) false x := by
      funext i; refine Fin.cases (by simp) (fun j ↦ by simp) i
    have hut : Function.update (Fin.cons (α := fun _ ↦ Bool) false x) 0 true =
        Fin.cons (α := fun _ ↦ Bool) true x := by
      funext i; refine Fin.cases (by simp) (fun j ↦ by simp) i
    rw [huf, hut]
    ring
  rw [heq]
  exact Submodule.smul_mem _ _ hcomp

/-- `p`-biased Bonami `(2, 4)` bound on `Fin n → Bool`, proved by induction on `n`. -/
private theorem bernoulliAverage_pow_four_le_fin {p : ℝ} (hp1 : (1 / 4 : ℝ) ≤ p)
    (hp2 : p ≤ 3 / 4) :
    ∀ {n k : ℕ} {f : (Fin n → Bool) → ℝ}, f ∈ lowDegree ℝ (Fin n) k →
      bernoulliAverage p (fun x ↦ f x ^ 4) ≤
        (81 : ℝ) ^ k * (bernoulliAverage p fun x ↦ f x ^ 2) ^ 2 := by
  intro n
  have hp0 : 0 ≤ p := by linarith
  have hp_le1 : p ≤ 1 := by linarith
  have hp_pos : 0 < p := by linarith
  have hq_pos : 0 < 1 - p := by linarith
  induction n with
  | zero =>
    intro k f _
    have hconst (g : (Fin 0 → Bool) → ℝ) : bernoulliAverage p g = g Fin.elim0 := by
      have h : g = fun _ ↦ g Fin.elim0 := funext fun x ↦ congrArg g (Subsingleton.elim _ _)
      rw [h, bernoulliAverage_const]
    rw [hconst, hconst]
    have h1 : (1 : ℝ) ≤ (81 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have hsq : (f Fin.elim0 ^ 2) ^ 2 = f Fin.elim0 ^ 4 := by ring
    rw [hsq]
    exact le_mul_of_one_le_left (by positivity) h1
  | succ n ih =>
    intro k f hf
    rcases k with _ | k
    · -- Degree `0`: `f` is constant.
      have hdeg0 := mem_lowDegree_iff_fourierCoeff_eq_zero.1 hf
      have hconst (z : Fin (n + 1) → Bool) : f z = fourierCoeff f ∅ := by
        rw [← sum_fourierCoeff_mul_chi f z, sum_eq_single ∅]
        · simp
        · intro S _ hS
          rw [hdeg0 S (card_pos.2 (nonempty_iff_ne_empty.2 hS)), zero_mul]
        · simp
      have h4 : bernoulliAverage p (fun x ↦ f x ^ 4) = fourierCoeff f ∅ ^ 4 := by
        rw [show (fun x ↦ f x ^ 4) = fun _ ↦ fourierCoeff f ∅ ^ 4 from
          funext fun x ↦ by rw [hconst x], bernoulliAverage_const]
      have h2 : bernoulliAverage p (fun x ↦ f x ^ 2) = fourierCoeff f ∅ ^ 2 := by
        rw [show (fun x ↦ f x ^ 2) = fun _ ↦ fourierCoeff f ∅ ^ 2 from
          funext fun x ↦ by rw [hconst x], bernoulliAverage_const]
      rw [h4, h2, pow_zero, one_mul]
      ring_nf; rfl
    · set f0 : (Fin n → Bool) → ℝ :=
        fun x ↦ (1 - p) * f (Fin.cons false x) + p * f (Fin.cons true x)
      set f1 : (Fin n → Bool) → ℝ :=
        fun x ↦ √(p * (1 - p)) * (f (Fin.cons true x) - f (Fin.cons false x))
      have hf0 : f0 ∈ lowDegree ℝ (Fin n) (k + 1) :=
        Submodule.add_mem _ (Submodule.smul_mem _ _ (comp_cons_mem_lowDegree hf false))
          (Submodule.smul_mem _ _ (comp_cons_mem_lowDegree hf true))
      have hf1 : f1 ∈ lowDegree ℝ (Fin n) k :=
        Submodule.smul_mem _ _ (sub_cons_mem_lowDegree hf)
      have hdecomp (b : Bool) (x : Fin n → Bool) :
          f (Fin.cons b x) = f0 x + f1 x * biasedChar p b := by
        cases b
        · simp only [f0, f1, biasedChar, Bool.false_eq_true, ↓reduceIte]
          rw [Real.sqrt_mul hp_pos.le, Real.sqrt_div hp_pos.le]
          have hsq : 0 < √(1 - p) := Real.sqrt_pos.2 hq_pos
          have hp_eq : √p ^ 2 = p := Real.sq_sqrt hp_pos.le
          field_simp
          rw [hp_eq]
          ring
        · simp only [f0, f1, biasedChar, ↓reduceIte]
          rw [Real.sqrt_mul hp_pos.le, Real.sqrt_div hq_pos.le]
          have hsp : 0 < √p := Real.sqrt_pos.2 hp_pos
          have hq_eq : √(1 - p) ^ 2 = 1 - p := Real.sq_sqrt hq_pos.le
          field_simp
          rw [hq_eq]
          ring
      have h2_id : bernoulliAverage p (fun y ↦ f y ^ 2) =
          bernoulliAverage p (fun x ↦ f0 x ^ 2) + bernoulliAverage p (fun x ↦ f1 x ^ 2) := by
        rw [bernoulliAverage_cons, ← bernoulliAverage_const_mul, ← bernoulliAverage_const_mul,
          ← bernoulliAverage_add, ← bernoulliAverage_add]
        congr 1; funext x
        have hsq : √(p * (1 - p)) ^ 2 = p * (1 - p) :=
          Real.sq_sqrt (mul_nonneg hp_pos.le hq_pos.le)
        simp only [f0, f1, mul_pow, hsq]
        ring
      have h4_step : bernoulliAverage p (fun y ↦ f y ^ 4) ≤
          bernoulliAverage p (fun x ↦ (f0 x ^ 2 + 9 * f1 x ^ 2) ^ 2) := by
        rw [bernoulliAverage_cons, ← bernoulliAverage_const_mul, ← bernoulliAverage_const_mul,
          ← bernoulliAverage_add]
        refine bernoulliAverage_mono hp0 hp_le1 fun x ↦ ?_
        rw [hdecomp false x, hdecomp true x]
        exact oneBit_biased_pow_four_le hp1 hp2 (f0 x) (f1 x)
      have hsqrt_le : √(bernoulliAverage p fun y ↦ f y ^ 4) ≤
          (9 : ℝ) ^ (k + 1) * bernoulliAverage p (fun y ↦ f y ^ 2) := by
        have htri := sqrt_bernoulliAverage_add_sq_le hp0 hp_le1
          (fun x ↦ f0 x ^ 2) (fun x ↦ 9 * f1 x ^ 2)
        have hih0 := Real.sqrt_le_sqrt (ih hf0)
        have hih1 := Real.sqrt_le_sqrt (ih hf1)
        have h0_nn : 0 ≤ bernoulliAverage p (fun x ↦ f0 x ^ 2) := by
          simpa only [bernoulliAverage_const] using
            bernoulliAverage_mono hp0 hp_le1 (f := fun _ ↦ 0) fun _ ↦ sq_nonneg _
        have h1_nn : 0 ≤ bernoulliAverage p (fun x ↦ f1 x ^ 2) := by
          simpa only [bernoulliAverage_const] using
            bernoulliAverage_mono hp0 hp_le1 (f := fun _ ↦ 0) fun _ ↦ sq_nonneg _
        have h81 (m : ℕ) : √((81 : ℝ) ^ m) = 9 ^ m := by
          rw [show (81 : ℝ) ^ m = (9 ^ m) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
            Real.sqrt_sq (by positivity)]
        rw [Real.sqrt_mul (by positivity), h81, Real.sqrt_sq h0_nn] at hih0
        rw [Real.sqrt_mul (by positivity), h81, Real.sqrt_sq h1_nn] at hih1
        have hpow4_0 : (fun x ↦ (f0 x ^ 2) ^ 2) = fun x ↦ f0 x ^ 4 := funext fun x ↦ by ring
        have hpow4_1 : bernoulliAverage p (fun x ↦ (9 * f1 x ^ 2) ^ 2) =
            81 * bernoulliAverage p (fun x ↦ f1 x ^ 4) := by
          rw [← bernoulliAverage_const_mul]
          congr 1; funext x; ring
        rw [hpow4_0, hpow4_1, Real.sqrt_mul (by norm_num),
          show √(81 : ℝ) = 9 by rw [show (81 : ℝ) = 9 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          at htri
        calc √(bernoulliAverage p fun y ↦ f y ^ 4)
            ≤ √(bernoulliAverage p fun x ↦ (f0 x ^ 2 + 9 * f1 x ^ 2) ^ 2) :=
              Real.sqrt_le_sqrt h4_step
          _ ≤ √(bernoulliAverage p fun x ↦ f0 x ^ 4) +
                9 * √(bernoulliAverage p fun x ↦ f1 x ^ 4) := htri
          _ ≤ 9 ^ (k + 1) * bernoulliAverage p (fun x ↦ f0 x ^ 2) +
                9 * (9 ^ k * bernoulliAverage p (fun x ↦ f1 x ^ 2)) := by gcongr
          _ = 9 ^ (k + 1) * bernoulliAverage p (fun y ↦ f y ^ 2) := by
              rw [h2_id, pow_succ]; ring
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
      have h4_nn : 0 ≤ bernoulliAverage p (fun y ↦ f y ^ 4) := by
        simpa only [bernoulliAverage_const] using
          bernoulliAverage_mono hp0 hp_le1 (f := fun _ ↦ 0) fun _ ↦ by positivity
      rw [Real.sq_sqrt h4_nn, mul_pow, ← pow_mul, show (k + 1) * 2 = 2 * (k + 1) by ring, pow_mul,
        show (9 : ℝ) ^ 2 = 81 by norm_num] at hsq
      exact hsq

/-- **`p`-biased Bonami `(2, 4)` hypercontractivity**: for any `p ∈ [1/4, 3/4]` and any
degree-`≤ k` function `f` on `ι → Bool`, `E_p[f⁴] ≤ 81^k · (E_p[f²])²`. -/
theorem bernoulliAverage_pow_four_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp1 : (1 / 4 : ℝ) ≤ p) (hp2 : p ≤ 3 / 4) {k : ℕ} {f : (ι → Bool) → ℝ}
    (hf : f ∈ lowDegree ℝ ι k) :
    bernoulliAverage p (fun x ↦ f x ^ 4) ≤
      (81 : ℝ) ^ k * (bernoulliAverage p fun x ↦ f x ^ 2) ^ 2 := by
  let e := Fintype.equivFin ι
  set g : (Fin (Fintype.card ι) → Bool) → ℝ := fun x ↦ f (fun i ↦ x (e i))
  have hg : g ∈ lowDegree ℝ (Fin (Fintype.card ι)) k :=
    comp_mem_lowDegree (fun i ↦ bitVal_mem_lowDegree (e i)) hf
  have h4 : bernoulliAverage p (fun x ↦ g x ^ 4) = bernoulliAverage p (fun x ↦ f x ^ 4) := by
    simpa [g] using bernoulliAverage_reindex e.symm p (fun x ↦ f x ^ 4)
  have h2 : bernoulliAverage p (fun x ↦ g x ^ 2) = bernoulliAverage p (fun x ↦ f x ^ 2) := by
    simpa [g] using bernoulliAverage_reindex e.symm p (fun x ↦ f x ^ 2)
  rw [← h4, ← h2]
  exact bernoulliAverage_pow_four_le_fin hp1 hp2 hg

/-- One-sided anticoncentration for any mean-zero `M`-reasonable variable under
`bernoulliAverage p`: `Pr_p[h > 0] ≥ 1 / (4 M)` when `E_p[h²] > 0`. -/
private theorem bernoulliAverage_pos_ge_of_pow_four_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p M : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hM : 0 < M) {h : (ι → Bool) → ℝ}
    (hmean : bernoulliAverage p h = 0)
    (hvar : 0 < bernoulliAverage p (fun x ↦ h x ^ 2))
    (h4 : bernoulliAverage p (fun x ↦ h x ^ 4) ≤ M * (bernoulliAverage p fun x ↦ h x ^ 2) ^ 2) :
    1 / (4 * M) ≤ bernoulliAverage p (fun x ↦ indicatorReal (0 < h x)) := by
  set E2 := bernoulliAverage p (fun x ↦ h x ^ 2)
  set E1 := bernoulliAverage p (fun x ↦ |h x|)
  set E3 := bernoulliAverage p (fun x ↦ |h x| ^ 3)
  set E4 := bernoulliAverage p (fun x ↦ h x ^ 4)
  -- Cauchy-Schwarz 1: `E2² ≤ E1 · E3` via `h² = √|h| · |h|^(3/2)`
  have hcs1 : E2 ^ 2 ≤ E1 * E3 := by
    have hcs := bernoulliAverage_mul_sq_le hp0 hp1
      (fun x ↦ √|h x|) (fun x ↦ |h x| * √|h x|)
    have hL : (fun x ↦ √|h x| * (|h x| * √|h x|)) = fun x ↦ h x ^ 2 := by
      funext x
      rw [show √|h x| * (|h x| * √|h x|) = |h x| * (√|h x| * √|h x|) by ring,
        Real.mul_self_sqrt (abs_nonneg _), ← sq, sq_abs]
    have hR1 : (fun x ↦ √|h x| ^ 2) = fun x ↦ |h x| :=
      funext fun x ↦ Real.sq_sqrt (abs_nonneg _)
    have hR2 : (fun x ↦ (|h x| * √|h x|) ^ 2) = fun x ↦ |h x| ^ 3 := by
      funext x
      rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]
      ring
    rw [hL, hR1, hR2] at hcs
    exact hcs
  -- Cauchy-Schwarz 2: `E3² ≤ E2 · E4` via `|h|³ = |h| · h²`
  have hcs2 : E3 ^ 2 ≤ E2 * E4 := by
    have hcs := bernoulliAverage_mul_sq_le hp0 hp1 (fun x ↦ |h x|) (fun x ↦ h x ^ 2)
    have hL : (fun x ↦ |h x| * h x ^ 2) = fun x ↦ |h x| ^ 3 := by
      funext x; rw [← sq_abs (h x)]; ring
    have hR1 : (fun x ↦ |h x| ^ 2) = fun x ↦ h x ^ 2 := funext fun x ↦ sq_abs _
    have hR2 : (fun x ↦ (h x ^ 2) ^ 2) = fun x ↦ h x ^ 4 := funext fun x ↦ by ring
    rw [hL, hR1, hR2] at hcs
    exact hcs
  -- Combine to get `E2 ≤ M · E1²`
  have hE1_nn : 0 ≤ E1 := by
    simpa only [bernoulliAverage_const] using
      bernoulliAverage_mono hp0 hp1 (f := fun _ ↦ 0) fun _ ↦ abs_nonneg _
  have hE3_nn : 0 ≤ E3 := by
    simpa only [bernoulliAverage_const] using
      bernoulliAverage_mono hp0 hp1 (f := fun _ ↦ 0) fun _ ↦ by positivity
  have hE2_le : E2 ≤ M * E1 ^ 2 := by
    have hpow4 : E2 ^ 4 ≤ E1 ^ 2 * (E2 * E4) := by
      calc E2 ^ 4 = (E2 ^ 2) ^ 2 := by ring
        _ ≤ (E1 * E3) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hcs1 2
        _ = E1 ^ 2 * E3 ^ 2 := mul_pow E1 E3 2
        _ ≤ E1 ^ 2 * (E2 * E4) := mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
    have hpow4' : E2 ^ 4 ≤ (M * E1 ^ 2) * E2 ^ 3 := by
      calc E2 ^ 4 ≤ E1 ^ 2 * (E2 * E4) := hpow4
        _ ≤ E1 ^ 2 * (E2 * (M * E2 ^ 2)) := by
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 hvar.le) (sq_nonneg _)
        _ = (M * E1 ^ 2) * E2 ^ 3 := by ring
    nlinarith [pow_pos hvar 3]
  -- Mean zero gives `E1 = 2 · E_p[1_{h > 0} · h]`, then Cauchy-Schwarz 3
  have hE1_eq : E1 = 2 * bernoulliAverage p (fun x ↦ indicatorReal (0 < h x) * h x) := by
    have hpt : (fun x ↦ |h x|) = fun x ↦ 2 * (indicatorReal (0 < h x) * h x) - h x := by
      funext x
      by_cases hx : 0 < h x
      · rw [indicatorReal_of_true hx, abs_of_pos hx]; ring
      · rw [indicatorReal_of_false hx, abs_of_nonpos (not_lt.1 hx)]; ring
    dsimp only [E1]
    rw [hpt, bernoulliAverage_sub, bernoulliAverage_const_mul, hmean, sub_zero]
  have hcs3 := bernoulliAverage_mul_sq_le hp0 hp1 (fun x ↦ indicatorReal (0 < h x)) h
  have hind_sq : (fun x ↦ indicatorReal (0 < h x) ^ 2) = fun x ↦ indicatorReal (0 < h x) := by
    funext x
    by_cases hx : 0 < h x <;> simp [hx]
  rw [hind_sq] at hcs3
  have hE1_sq : E1 ^ 2 ≤ 4 * bernoulliAverage p (fun x ↦ indicatorReal (0 < h x)) * E2 := by
    rw [hE1_eq, mul_pow]
    linarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith [hE2_le, hE1_sq, hvar, hM]

/-- **Lemma 5.7** (explicit constant `B = 324`): for `ρ ∈ [-1/2, 1/2]` and any degree-`≤ k`
function `f`, `Pr_{z ← N_ρ(x₀)}[f(z) - f(x₀) ≥ μ] ≥ 1 / 324^k`, where
`μ = E_{z ← N_ρ(x₀)}[f(z) - f(x₀)]`. -/
theorem noiseProb_ge_mean_ge_inv_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} {f : (ι → Bool) → ℝ} (hf : f ∈ lowDegree ℝ ι k) {ρ : ℝ}
    (hρ1 : -(1 / 2 : ℝ) ≤ ρ) (hρ2 : ρ ≤ 1 / 2) (x₀ : ι → Bool) :
    (1 : ℝ) / (324 : ℝ) ^ k ≤
      subcubeNoiseProb ρ univ
        (fun z ↦ noiseOp ρ (fun w ↦ f w - f x₀) x₀ ≤ f z - f x₀) x₀ := by
  set p := (1 - ρ) / 2 with hp
  have hp1 : (1 / 4 : ℝ) ≤ p := by linarith [hp]
  have hp2 : p ≤ 3 / 4 := by linarith [hp]
  have hp0 : 0 ≤ p := by linarith
  have hp_le1 : p ≤ 1 := by linarith
  set μ := noiseOp ρ (fun w ↦ f w - f x₀) x₀
  set h : (ι → Bool) → ℝ := fun P ↦ f (x₀ + P) - f x₀ - μ
  have hh_deg : h ∈ lowDegree ℝ ι k := by
    have hshift : (fun P : ι → Bool ↦ f (x₀ + P)) ∈ lowDegree ℝ ι k := by
      refine comp_mem_lowDegree (fun i ↦ ?_) hf
      cases hx : x₀ i
      · have : (fun P : ι → Bool ↦ bitVal ℝ ((x₀ + P) i)) = fun P ↦ bitVal ℝ (P i) :=
          funext fun P ↦ by change bitVal ℝ (Bool.xor (x₀ i) (P i)) = _; simp [hx]
        rw [this]
        exact bitVal_mem_lowDegree i
      · have : (fun P : ι → Bool ↦ bitVal ℝ ((x₀ + P) i)) = 1 - fun P ↦ bitVal ℝ (P i) :=
          funext fun P ↦ by change bitVal ℝ (Bool.xor (x₀ i) (P i)) = _; simp [hx, bitVal_not]
        rw [this]
        exact one_sub_mem_lowDegree (bitVal_mem_lowDegree i)
    exact Submodule.sub_mem _ (Submodule.sub_mem _ hshift (const_mem_lowDegree k _))
      (const_mem_lowDegree k _)
  have hh_mean : bernoulliAverage p h = 0 := by
    have hμ : μ = bernoulliAverage p (fun P ↦ f (x₀ + P) - f x₀) := rfl
    simp only [h, bernoulliAverage_sub, bernoulliAverage_const, ← hμ, sub_self]
  have hprob_eq : subcubeNoiseProb ρ univ (fun z ↦ μ ≤ f z - f x₀) x₀ =
      bernoulliAverage p (fun P ↦ indicatorReal (0 ≤ h P)) := by
    rw [subcubeNoiseProb_univ_eq_bernoulliAverage]
    congr 1; funext P
    simp only [h, sub_nonneg]
  rw [hprob_eq]
  have hvar_nn : 0 ≤ bernoulliAverage p (fun P ↦ h P ^ 2) := by
    simpa only [bernoulliAverage_const] using
      bernoulliAverage_mono hp0 hp_le1 (f := fun _ ↦ 0) fun _ ↦ sq_nonneg _
  rcases hvar_nn.eq_or_lt with hvar0 | hvar_pos
  · -- Zero variance under `p ∈ (0, 1)` means `h ≡ 0`, so `Pr[0 ≤ h] = 1`.
    have hh0 (P : ι → Bool) : h P = 0 := by
      have hw (Q : ι → Bool) : 0 ≤ bernoulliWeight p Q * h Q ^ 2 :=
        mul_nonneg (bernoulliWeight_pos (p := p) (by linarith) (by linarith) Q).le (sq_nonneg _)
      have hsum0 : ∑ Q : ι → Bool, bernoulliWeight p Q * h Q ^ 2 = 0 := hvar0.symm
      have hterm := (sum_eq_zero_iff_of_nonneg fun Q _ ↦ hw Q).1 hsum0 P (mem_univ P)
      have hwp := (bernoulliWeight_pos (p := p) (by linarith) (by linarith) P).ne'
      exact sq_eq_zero_iff.1 ((mul_eq_zero.1 hterm).resolve_left hwp)
    have h1 : bernoulliAverage p (fun P ↦ indicatorReal (0 ≤ h P)) = 1 := by
      rw [show (fun P ↦ indicatorReal (0 ≤ h P)) = fun _ ↦ (1 : ℝ) from
        funext fun P ↦ by rw [hh0 P, indicatorReal_of_true le_rfl], bernoulliAverage_const]
    rw [h1, div_le_one (by positivity)]
    exact one_le_pow₀ (by norm_num)
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · -- Degree `0` implies constant `h`, contradicting `hvar_pos` since `hh_mean = 0`.
      exfalso
      have hdeg0 := mem_lowDegree_iff_fourierCoeff_eq_zero.1 hh_deg
      have hconst (P : ι → Bool) : h P = fourierCoeff h ∅ := by
        rw [← sum_fourierCoeff_mul_chi h P, sum_eq_single ∅]
        · simp
        · intro S _ hS
          rw [hdeg0 S (card_pos.2 (nonempty_iff_ne_empty.2 hS)), zero_mul]
        · simp
      have hc0 : fourierCoeff h ∅ = 0 := by
        have := hh_mean
        rw [show h = fun _ ↦ fourierCoeff h ∅ from funext hconst, bernoulliAverage_const] at this
        exact this
      have hzero : bernoulliAverage p (fun P ↦ h P ^ 2) = 0 := by
        rw [show (fun P ↦ h P ^ 2) = fun _ ↦ (0 : ℝ) from
          funext fun P ↦ by rw [hconst P, hc0, zero_pow two_ne_zero], bernoulliAverage_const]
      linarith
    · have h4 := bernoulliAverage_pow_four_le hp1 hp2 hh_deg
      have hgt := bernoulliAverage_pos_ge_of_pow_four_le hp0 hp_le1 (by positivity)
        hh_mean hvar_pos h4
      have hmono : bernoulliAverage p (fun P ↦ indicatorReal (0 < h P)) ≤
          bernoulliAverage p (fun P ↦ indicatorReal (0 ≤ h P)) :=
        bernoulliAverage_mono hp0 hp_le1 fun P ↦ indicatorReal_mono le_of_lt
      have h324 : (4 : ℝ) * 81 ^ k ≤ 324 ^ k := by
        calc (4 : ℝ) * 81 ^ k ≤ 4 ^ k * 81 ^ k := by
              gcongr
              exact le_self_pow₀ (by norm_num) hk.ne'
          _ = 324 ^ k := by rw [← mul_pow]; norm_num
      calc (1 : ℝ) / 324 ^ k ≤ 1 / (4 * 81 ^ k) :=
            div_le_div_of_nonneg_left zero_le_one (by positivity) h324
        _ ≤ bernoulliAverage p (fun P ↦ indicatorReal (0 < h P)) := hgt
        _ ≤ bernoulliAverage p (fun P ↦ indicatorReal (0 ≤ h P)) := hmono

/-- **Lemma 5.7** (`lemma:hypercontractivity`, `main.tex:365-375`): existential statement. -/
theorem lemma_hypercontractivity :
    ∃ B : ℝ, 0 < B ∧ ∀ {n k : ℕ} (f : (Fin n → Bool) → ℝ),
      f ∈ lowDegree ℝ (Fin n) k → ∀ {ρ : ℝ}, -(1 / 2 : ℝ) ≤ ρ → ρ ≤ 1 / 2 →
      ∀ x₀ : Fin n → Bool, 0 ≤ noiseOp ρ (fun w ↦ f w - f x₀) x₀ →
      1 / B ^ k ≤ subcubeNoiseProb ρ univ
        (fun z ↦ noiseOp ρ (fun w ↦ f w - f x₀) x₀ ≤ f z - f x₀) x₀ :=
  ⟨324, by norm_num, fun _ hf _ hρ1 hρ2 x₀ _ ↦ noiseProb_ge_mean_ge_inv_pow hf hρ1 hρ2 x₀⟩

end BiasedBonami

end Papers.arxiv_2402_13952
