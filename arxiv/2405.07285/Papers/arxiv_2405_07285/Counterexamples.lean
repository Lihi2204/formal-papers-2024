module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganbileg Bat-Ochir, Khongorzul Dorjgotov,
   Uuganbayar Zunderiya, "Solutions of time fractional anomalous diffusion equations with
   coefficients depending on both time and space variables", arXiv:2405.07285 (arXiv:2405.07285v1),
   https://arxiv.org/abs/2405.07285v1, DOI: https://doi.org/10.1007/s13540-026-00565-y. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07285.EulerCauchyWright
public import Papers.arxiv_2405_07285.FoxHIdentities
import PaperLib.Analysis.SpecialFunctions.FoxH.WrightOperators
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.NonIntegrable

/-!
# Genuine-Carrier Discrepancy Counterexamples for `arXiv:2405.07285v1`

Formalizes genuine-carrier counterexamples for the compiled discrepancies in `arXiv:2405.07285v1`
not already covered in `WrightIdentities.lean`, `WrightDivergence.lean`, and
`SimilarityReduction.lean`.
-/

public section

open Filter MeasureTheory Set
open scoped Real Topology

namespace Papers.arxiv_2405_07285

private abbrev pairC {p : ℕ} (A : Fin p → ℝ × ℝ) : Fin p → ℂ × ℝ :=
  fun i ↦ (((A i).1 : ℂ), (A i).2)

private lemma spatialOp_two_const_x (u : ℝ → ℝ → ℂ) (hu : ∀ y s, u y s = u 1 s) (t : ℝ) :
    anomalousSpatialOp 2 1 1 1 u 1 t = u 1 t := by
  rw [anomalousSpatialOp_apply, show (fun y ↦ u y t) = fun _ ↦ u 1 t from funext fun y ↦ hu y t,
    iteratedDeriv_succ, iteratedDeriv_one]; simp [deriv_const]

private lemma inv_Gamma_one_half_gt_half : (1 / 2 : ℝ) < (Real.Gamma (1 / 2))⁻¹ := by
  have hlt : Real.Gamma (1 / 2) < 2 := by
    rw [Real.Gamma_one_half_eq]
    exact (Real.sqrt_lt' (by norm_num)).mpr (by linarith [Real.pi_lt_four])
  simpa [one_div] using (inv_lt_inv₀ two_pos (Real.Gamma_pos_of_pos (by norm_num))).mpr hlt

private lemma real_foxWright_ge_term_zero {p q : ℕ} (A : Fin p → ℝ × ℝ) (B : Fin q → ℝ × ℝ)
    (hA1 : ∀ i, 0 < (A i).1) (hA2 : ∀ i, 0 < (A i).2) (hB1 : ∀ j, 0 < (B j).1)
    (hB2 : ∀ j, 0 < (B j).2) (hΔ : -1 < Real.foxWrightIndex A B) {x : ℝ} (hx : 0 ≤ x) :
    Real.foxWrightCoeff A B 0 ≤ Real.foxWright A B x := by
  have hs := (Real.summable_norm_foxWrightTerm A B hA2 hB2 hΔ x).of_norm
  rw [Real.foxWright_def]; refine le_trans (by simp) (hs.le_tsum 0 fun j _ ↦ ?_)
  rw [Real.foxWrightCoeff_def]
  exact mul_nonneg (div_nonneg (Finset.prod_nonneg fun i _ ↦ (Real.Gamma_pos_of_pos
    (add_pos_of_pos_of_nonneg (hA1 i) (mul_nonneg (hA2 i).le j.cast_nonneg))).le)
    (mul_nonneg (Finset.prod_nonneg fun j' _ ↦ (Real.Gamma_pos_of_pos (add_pos_of_pos_of_nonneg
      (hB1 j') (mul_nonneg (hB2 j').le j.cast_nonneg))).le) (Nat.cast_nonneg _)))
    (pow_nonneg hx j)

private lemma real_foxWright_pos_of_pos {p q : ℕ} (A : Fin p → ℝ × ℝ) (B : Fin q → ℝ × ℝ)
    (hA1 : ∀ i, 0 < (A i).1) (hA2 : ∀ i, 0 < (A i).2) (hB1 : ∀ j, 0 < (B j).1)
    (hB2 : ∀ j, 0 < (B j).2) (hΔ : -1 < Real.foxWrightIndex A B) {x : ℝ} (hx : 0 ≤ x) :
    0 < Real.foxWright A B x := by
  have h0 : 0 < Real.foxWrightCoeff A B 0 := by
    rw [Real.foxWrightCoeff_zero]
    exact div_pos (Finset.prod_pos fun i _ ↦ Real.Gamma_pos_of_pos (hA1 i))
      (Finset.prod_pos fun j _ ↦ Real.Gamma_pos_of_pos (hB1 j))
  exact h0.trans_le (real_foxWright_ge_term_zero A B hA1 hA2 hB1 hB2 hΔ hx)

/-! ### 1. Printed $d = 2$ Formula in Theorem 1(3) (`main.tex:150-153`) -/

/-- The $k$-th mode literally printed in Theorem 1(3) (`main.tex:151-152`). -/
noncomputable def printedDegenerateMode (α : ℝ) (m : ℕ) (A B C a : ℝ) (k : ℕ)
    (x t : ℝ) : ℂ :=
  ((x ^ a * t ^ (α - (k : ℝ)) : ℝ) : ℂ) *
    Complex.foxWright (anomalousDegenerateUpperPairs α m k)
      ![(((α - 1 : ℝ) : ℂ), α + (m : ℝ))]
      (((charConstantK A B C a * t ^ (α + (m : ℝ)) : ℝ) : ℂ))

/-- The $d = 2$ solution formula literally printed in Theorem 1(3) (`main.tex:151-152`). -/
noncomputable def printedDegenerateFormula (α : ℝ) (m : ℕ) (A B C a : ℝ) (c : ℕ → ℂ)
    (x t : ℝ) : ℂ :=
  ((x ^ a : ℝ) : ℂ) * ∑ k ∈ Finset.Icc 1 (⌊α⌋₊ + 1), c k *
    (((t ^ (α - (k : ℝ)) : ℝ) : ℂ) * Complex.foxWright (anomalousDegenerateUpperPairs α m k)
      ![(((α - 1 : ℝ) : ℂ), α + (m : ℝ))]
      (((charConstantK A B C a * t ^ (α + (m : ℝ)) : ℝ) : ℂ)))

lemma printedDegenerateFormula_eq_sum_modes (α : ℝ) (m : ℕ) (A B C a : ℝ) (c : ℕ → ℂ)
    (x t : ℝ) :
    printedDegenerateFormula α m A B C a c x t =
      ∑ k ∈ Finset.Icc 1 (⌊α⌋₊ + 1), c k * printedDegenerateMode α m A B C a k x t := by
  rw [printedDegenerateFormula, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    simp only [printedDegenerateMode, Complex.ofReal_mul]; ring

private lemma foxWright_one_half_le_of_le_one {p : ℕ} (hp : p ≤ 1) (A : Fin p → ℝ × ℝ)
    (hA1 : ∀ i, 0 < (A i).1 ∧ (A i).1 ≤ 1) (hA2 : ∀ i, (A i).2 = 1)
    {β₀ x : ℝ} (hβ : 3 / 2 ≤ β₀) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Real.foxWright (Fin.cons (1, 1) A) ![(1 / 2, β₀)] x ≤
      (∏ i, Real.Gamma (A i).1) * ((Real.Gamma (1 / 2))⁻¹ + x / (1 - x)) := by
  let A' : Fin (p + 1) → ℝ × ℝ := Fin.cons (1, 1) A
  let B' : Fin 1 → ℝ × ℝ := ![(1 / 2, β₀)]
  have hΔ : -1 < Real.foxWrightIndex A' B' := by
    rw [Real.foxWrightIndex_def, Fin.sum_univ_one, Fin.sum_univ_succ]
    simp only [A', B', Matrix.cons_val_zero, Fin.cons_zero, Fin.cons_succ, hA2]
    have : (p : ℝ) ≤ 1 := by exact_mod_cast hp
    simp; linarith
  have hs := (Real.summable_norm_foxWrightTerm A' B' (Fin.cases one_pos fun i ↦ by
    simp [A', hA2 i]) (fun j ↦ by fin_cases j; dsimp [B']; linarith) hΔ x).of_norm
  have hGam_le : ∀ (a : ℝ), 0 < a → a ≤ 1 → ∀ k : ℕ,
      Real.Gamma (a + (k : ℝ)) ≤ (k.factorial : ℝ) * Real.Gamma a := fun a ha0 ha1 k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Real.Gamma_add_one (by positivity),
        Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      exact (mul_le_mul (by linarith : a + (k : ℝ) ≤ (k : ℝ) + 1) ih
        (Real.Gamma_pos_of_pos (by positivity)).le (by positivity)).trans_eq (by ring)
  let P := ∏ i, Real.Gamma (A i).1
  have hP_pos : 0 < P := Finset.prod_pos fun i _ ↦ Real.Gamma_pos_of_pos (hA1 i).1
  have hcoeff_bd : ∀ j : ℕ, Real.foxWrightCoeff A' B' (j + 1) ≤ P := fun j ↦ by
    have hj : ((j + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (j + 1).factorial_ne_zero
    rw [Real.foxWrightCoeff_def, Fin.prod_univ_succ, Fin.prod_univ_one]
    simp only [A', B', Fin.cons_zero, Fin.cons_succ, Matrix.cons_val_zero, one_mul,
      add_comm (1 : ℝ), Real.Gamma_nat_eq_factorial]
    rw [mul_comm (Real.Gamma (1 / 2 + _)) _, mul_div_mul_left _ _ hj,
      div_le_iff₀ (Real.Gamma_pos_of_pos (by positivity))]
    have hprod : (∏ i, Real.Gamma ((A i).1 + (A i).2 * ((j + 1 : ℕ) : ℝ))) ≤
        ((j + 1).factorial : ℝ) ^ p * P := by
      calc (∏ i, Real.Gamma ((A i).1 + (A i).2 * ((j + 1 : ℕ) : ℝ)))
          ≤ ∏ i, (((j + 1).factorial : ℝ) * Real.Gamma (A i).1) :=
            Finset.prod_le_prod₀ (fun i _ ↦ by
              rw [hA2 i]
              exact (Real.Gamma_pos_of_pos (add_pos_of_pos_of_nonneg (hA1 i).1
                (by positivity))).le) fun i _ ↦ by
              rw [hA2 i, one_mul]; exact hGam_le _ (hA1 i).1 (hA1 i).2 (j + 1)
        _ = ((j + 1).factorial : ℝ) ^ p * P := by rw [Finset.prod_mul_distrib]; simp [P]
    have hpow : ((j + 1).factorial : ℝ) ^ p ≤ ((j + 1).factorial : ℝ) := by
      simpa using pow_le_pow_right₀ (by exact_mod_cast Nat.succ_le_of_lt (j + 1).factorial_pos) hp
    have hG_ge : ((j + 1).factorial : ℝ) ≤ Real.Gamma (1 / 2 + β₀ * ((j + 1 : ℕ) : ℝ)) := by
      rw [← Real.Gamma_nat_eq_factorial (j + 1)]
      refine Real.Gamma_strictMonoOn_Ici.monotoneOn (Set.mem_Ici.mpr (by norm_cast; omega))
        (Set.mem_Ici.mpr ?_) ?_
      · have := mul_le_mul_of_nonneg_right hβ (Nat.cast_nonneg (α := ℝ) (j + 1))
        push_cast at this ⊢; nlinarith [Nat.cast_nonneg (α := ℝ) j]
      · have := mul_le_mul_of_nonneg_right hβ (Nat.cast_nonneg (α := ℝ) (j + 1))
        push_cast at this ⊢; nlinarith [Nat.cast_nonneg (α := ℝ) j]
    exact hprod.trans ((mul_le_mul_of_nonneg_right (hpow.trans hG_ge) hP_pos.le).trans_eq
      (mul_comm _ _))
  have hgeom : Summable fun j : ℕ ↦ P * x ^ (j + 1) :=
    ((summable_geometric_of_lt_one hx0 hx1).comp_injective Nat.succ_injective).mul_left P
  have hbd := ((summable_nat_add_iff 1).mpr hs).tsum_le_tsum
    (fun j ↦ mul_le_mul_of_nonneg_right (hcoeff_bd j) (pow_nonneg hx0 _)) hgeom
  have hgv : (∑' j : ℕ, P * x ^ (j + 1)) = P * (x / (1 - x)) := by
    rw [tsum_mul_left, show (∑' j : ℕ, x ^ (j + 1)) = x * ∑' j : ℕ, x ^ j by
      rw [← tsum_mul_left]; exact tsum_congr fun j ↦ by ring,
      tsum_geometric_of_lt_one hx0 hx1]; ring
  have h0 : Real.foxWrightCoeff A' B' 0 * x ^ 0 = P * (Real.Gamma (1 / 2))⁻¹ := by
    simp [Real.foxWrightCoeff_zero, Fin.prod_univ_succ, A', B', P, div_eq_mul_inv]
  rw [Real.foxWright_def, hs.tsum_eq_zero_add, h0]; linarith

private lemma rlDeriv_printed_one_half {p : ℕ} (A : Fin p → ℂ × ℝ) (hA : ∀ i, (A i).2 = 1)
    {β₀ z : ℝ} (hpβ : (p : ℝ) < β₀) (hz : 0 < z) :
    MeasureTheory.riemannLiouvilleDerivOrder 2 (3 / 2) 0
        (fun s : ℝ ↦ (s ^ (1 / 2 : ℝ)) • Complex.foxWright (Fin.cons (1, 1) A)
          ![(((1 / 2 : ℝ) : ℂ), β₀)] ((s ^ β₀ : ℝ) : ℂ)) z =
      ((z ^ (β₀ - 1) : ℝ) : ℂ) * Complex.foxWright (Fin.cons (1, 1)
        (Fin.cons (((3 / 2 + β₀ : ℝ) : ℂ), β₀) (fun i : Fin p ↦ ((A i).1 + 1, (1 : ℝ)))))
        ![(((β₀ : ℝ) : ℂ), β₀), (((1 / 2 + β₀ : ℝ) : ℂ), β₀)] ((z ^ β₀ : ℝ) : ℂ) := by
  have hβ : 0 < β₀ := lt_of_le_of_lt (Nat.cast_nonneg p) hpβ
  let A_aug : Fin (p + 2) → ℂ × ℝ := Fin.cons (1, 1) (Fin.cons (((3 / 2 : ℝ) : ℂ), β₀) A)
  let B_aug : Fin 2 → ℂ × ℝ := ![(((3 / 2 : ℝ) : ℂ), β₀), (((1 / 2 : ℝ) : ℂ), β₀)]
  have hΔ : -1 < Complex.foxWrightIndex A_aug B_aug := by
    rw [Complex.foxWrightIndex_def, Fin.sum_univ_two, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [A_aug, B_aug, Fin.cons_zero, Fin.cons_succ, Matrix.cons_val_zero,
      Matrix.cons_val_one, hA, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]; linarith
  have hcan : ∀ w : ℂ, Complex.foxWright (Fin.cons (1, 1) A) ![(1 / 2, β₀)] w =
      Complex.foxWright A_aug B_aug w := fun w ↦ by
    have hsw : A_aug ∘ Equiv.swap 0 1 = Fin.cons (((3 / 2 : ℝ) : ℂ), β₀) (Fin.cons (1, 1) A) :=
      funext fun i ↦ Fin.cases (by simp [A_aug]) (Fin.cases (by simp [A_aug]) fun j ↦ by
        dsimp [A_aug]
        rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (fun h ↦ by
          apply_fun Fin.val at h; simp [Nat.mod_eq_of_lt (by omega : 1 < p + 2)] at h)]; rfl) i
    have hBc : B_aug = Fin.cons (((3 / 2 : ℝ) : ℂ), β₀) ![(1 / 2, β₀)] := by
      ext j <;> fin_cases j <;> simp [B_aug]
    symm; rw [← Complex.foxWright_comp_equiv_left (Equiv.swap 0 1) A_aug B_aug w, hsw, hBc]
    exact Complex.foxWright_cons_cancel (fun n ↦ Complex.Gamma_ne_zero_of_re_pos (by
      have hre : (((3 / 2 : ℝ) : ℂ) + (β₀ : ℂ) * (n : ℂ)).re = 3 / 2 + β₀ * (n : ℝ) := by simp
      rw [hre]; positivity)) _ _ w
  have hrl := Complex.riemannLiouvilleDerivOrder_rpow_mul_foxWright A_aug B_aug
    (Fin.cases one_pos (Fin.cases hβ fun i ↦ by simp [A_aug, hA i]))
    (fun j ↦ by fin_cases j <;> exact hβ) rfl (b₀ := (3 / 2 : ℝ)) rfl (by norm_num) hΔ
    (N := 2) (α_ord := (3 / 2 : ℝ)) (by norm_num) (1 : ℂ) (m := 1)
    (fun k hk ↦ ⟨0, (by obtain rfl : k = 0 := (by omega); simp)⟩) hz
  have hfun : (fun s : ℝ ↦ (s ^ (1 / 2 : ℝ)) • Complex.foxWright (Fin.cons (1, 1) A)
        ![(((1 / 2 : ℝ) : ℂ), β₀)] ((s ^ β₀ : ℝ) : ℂ)) =
      fun s ↦ (s ^ (3 / 2 - 1 : ℝ)) • Complex.foxWright A_aug B_aug
        (1 * ((s ^ (B_aug 0).2 : ℝ) : ℂ)) := by
    ext s; rw [← hcan, one_mul]; norm_num [B_aug]
  have hA' : Fin.cons ((1 : ℂ), (1 : ℝ)) (fun i : Fin (p + 1) ↦
        ((A_aug i.succ).1 + (1 : ℕ) * ((A_aug i.succ).2 : ℂ), (A_aug i.succ).2)) =
      Fin.cons (α := fun _ ↦ ℂ × ℝ) (1, 1)
        (Fin.cons (α := fun _ ↦ ℂ × ℝ) (((3 / 2 + β₀ : ℝ) : ℂ), β₀)
          (fun i ↦ ((A i).1 + 1, (1 : ℝ)))) := by
    refine funext fun i ↦ Fin.cases rfl (Fin.cases ?_ fun j ↦ ?_) i
    · exact Prod.ext (by simp [A_aug]) (by simp [A_aug])
    · exact Prod.ext (by simp [A_aug, hA j]) (by simp [A_aug, hA j])
  have hB' : Fin.cons (((3 / 2 + (1 : ℕ) * (B_aug 0).2 - 3 / 2 : ℝ) : ℂ), (B_aug 0).2)
        (fun j : Fin 1 ↦ ((B_aug j.succ).1 + (1 : ℕ) * ((B_aug j.succ).2 : ℂ),
          (B_aug j.succ).2)) =
      ![(((β₀ : ℝ) : ℂ), β₀), (((1 / 2 + β₀ : ℝ) : ℂ), β₀)] := by
    ext j <;> fin_cases j <;> simp [B_aug]
  rw [hfun, hrl, hA', hB',
    show 3 / 2 + (1 : ℕ) * (B_aug 0).2 - 1 - 3 / 2 = β₀ - 1 by simp [B_aug]; ring]
  simp [B_aug]

/-- Counterexample for the missing $(\alpha + m)^m$ factor in Theorem 1(3) (`main.tex:151`) at
$\alpha = 3/2, m = 1, A = B = C = 1, a = 0, c = \mathbf{1}_{\{2\}}$. -/
theorem degenerate_printed_missing_factor_counterexample :
    let c : ℕ → ℂ := fun k ↦ if k = 2 then 1 else 0
    printedDegenerateFormula (3 / 2) 1 1 1 1 0 c 1 1 ≠
        anomalousDegenerateSol (3 / 2) 1 1 1 1 0 c 1 1 ∧
      MeasureTheory.riemannLiouvilleDerivOrder 2 (3 / 2) 0
          (fun s ↦ printedDegenerateFormula (3 / 2) 1 1 1 1 0 c 1 s) 1 ≠
        ((1 ^ 1 : ℝ) : ℂ) *
          anomalousSpatialOp 2 1 1 1 (printedDegenerateFormula (3 / 2) 1 1 1 1 0 c) 1 1 := by
  intro c
  have hIcc : Finset.Icc 1 (⌊(3 / 2 : ℝ)⌋₊ + 1) = {1, 2} := by
    rw [show ⌊(3 / 2 : ℝ)⌋₊ = 1 from Nat.floor_eq_iff (by norm_num) |>.mpr (by norm_num)]; decide
  let A₀ : Fin 2 → ℝ × ℝ := ![(1, 1), (1 / 5, 1)]
  let B₀ : Fin 1 → ℝ × ℝ := ![(1 / 2, 5 / 2)]
  have hA₀_sw : anomalousDegenerateUpperPairs (3 / 2) 1 2 ∘ Equiv.swap 0 1 = pairC A₀ := by
    ext i <;> fin_cases i <;> simp [A₀, anomalousDegenerateUpperA_def, Fin.snoc]; norm_num
  have hB_eq : ![(((3 / 2 - 1 : ℝ) : ℂ), (3 / 2 : ℝ) + (1 : ℕ))] = pairC B₀ ∧
      ![(((1 + 3 / 2 - ((2 : ℕ) : ℝ) : ℝ) : ℂ), (3 / 2 : ℝ) + (1 : ℕ))] = pairC B₀ :=
    ⟨by ext j <;> fin_cases j <;> simp [B₀] <;> norm_num,
     by ext j <;> fin_cases j <;> simp [B₀] <;> norm_num⟩
  have hpr_eq : ∀ x s : ℝ, printedDegenerateFormula (3 / 2) 1 1 1 1 0 c x s =
      (s ^ (1 / 2 - 1 : ℝ)) • Complex.foxWright (pairC A₀) (pairC B₀)
        (1 * ((s ^ (5 / 2 : ℝ) : ℝ) : ℂ)) := fun x s ↦ by
    rw [printedDegenerateFormula_eq_sum_modes, hIcc, Finset.sum_pair (by decide)]
    have hsum : c 1 * printedDegenerateMode (3 / 2) 1 1 1 1 0 1 x s +
        c 2 * printedDegenerateMode (3 / 2) 1 1 1 1 0 2 x s =
        printedDegenerateMode (3 / 2) 1 1 1 1 0 2 x s := by simp [c]
    rw [hsum, printedDegenerateMode, charConstantK_apply,
      ← Complex.foxWright_comp_equiv_left (Equiv.swap 0 1), hA₀_sw, hB_eq.1, Complex.real_smul]
    norm_num [Real.rpow_zero]
  have htr_eq : anomalousDegenerateSol (3 / 2) 1 1 1 1 0 c 1 1 =
      Complex.foxWright (pairC A₀) (pairC B₀) (5 / 2 : ℂ) := by
    rw [anomalousDegenerateSol_eq_sum_modes, hIcc, Finset.sum_pair (by decide)]
    have hsum : c 1 * anomalousDegenerateMode (3 / 2) 1 1 1 1 0 1 1 1 +
        c 2 * anomalousDegenerateMode (3 / 2) 1 1 1 1 0 2 1 1 =
        anomalousDegenerateMode (3 / 2) 1 1 1 1 0 2 1 1 := by simp [c]
    rw [hsum, anomalousDegenerateMode_def, charConstantK_apply,
      ← Complex.foxWright_comp_equiv_left (Equiv.swap 0 1), hA₀_sw, hB_eq.2]
    norm_num [Real.rpow_one]
  have hΔ : -1 < Real.foxWrightIndex A₀ B₀ := by
    rw [Real.foxWrightIndex_def, Fin.sum_univ_one, Fin.sum_univ_two]; norm_num [A₀, B₀]
  have hA₀2 : ∀ i, 0 < (A₀ i).2 := fun i ↦ by fin_cases i <;> norm_num [A₀]
  have hB₀2 : ∀ j, 0 < (B₀ j).2 := fun j ↦ by fin_cases j; norm_num [B₀]
  refine ⟨?_, ?_⟩
  · have hs1 := (Real.summable_norm_foxWrightTerm A₀ B₀ hA₀2 hB₀2 hΔ 1).of_norm
    have hs2 := (Real.summable_norm_foxWrightTerm A₀ B₀ hA₀2 hB₀2 hΔ (5 / 2)).of_norm
    have hc_pos : ∀ j, 0 < Real.foxWrightCoeff A₀ B₀ j := fun j ↦ by
      rw [Real.foxWrightCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one]
      simp only [A₀, B₀, Matrix.cons_val_zero, Matrix.cons_val_one]
      positivity [Real.Gamma_pos_of_pos (by positivity : 0 < (1 : ℝ) + 1 * (j : ℝ)),
        Real.Gamma_pos_of_pos (by positivity : 0 < (1 / 5 : ℝ) + 1 * (j : ℝ)),
        Real.Gamma_pos_of_pos (by positivity : 0 < (1 / 2 : ℝ) + (5 / 2 : ℝ) * (j : ℝ))]
    have hlt1 : Real.foxWrightCoeff A₀ B₀ 1 * (1 : ℝ) ^ 1 <
        Real.foxWrightCoeff A₀ B₀ 1 * (5 / 2 : ℝ) ^ 1 := by
      simpa [pow_one] using mul_lt_mul_of_pos_left (by norm_num : (1 : ℝ) < 5 / 2) (hc_pos 1)
    have hlt : Real.foxWright A₀ B₀ 1 < Real.foxWright A₀ B₀ (5 / 2) := by
      rw [Real.foxWright_def, Real.foxWright_def]
      exact hs1.tsum_lt_tsum (fun j ↦ mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by norm_num) (by norm_num) j) (hc_pos j).le) hlt1 hs2
    rw [hpr_eq 1 1, htr_eq, Real.one_rpow, one_smul, one_mul,
      show ((1 ^ (5 / 2 : ℝ) : ℝ) : ℂ) = ((1 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_foxWright A₀ B₀ 1, show (5 / 2 : ℂ) = ((5 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_foxWright A₀ B₀ (5 / 2)]
    exact Complex.ofReal_injective.ne hlt.ne
  · have hlhs := Complex.riemannLiouvilleDerivOrder_rpow_mul_foxWright (pairC A₀) (pairC B₀)
      (fun i ↦ hA₀2 i) (fun j ↦ hB₀2 j) rfl (b₀ := (1 / 2 : ℝ)) (by simp [B₀]) (by norm_num)
      (by simpa [Complex.foxWrightIndex_ofReal] using hΔ) (N := 2) (α_ord := (3 / 2 : ℝ))
      (by norm_num) (1 : ℂ) (m := 1)
      (fun k hk ↦ ⟨1, (by obtain rfl : k = 0 := (by omega); simp [B₀]; norm_num)⟩) one_pos
    let AL : Fin 2 → ℝ × ℝ := ![(1, 1), (6 / 5, 1)]
    let BL : Fin 1 → ℝ × ℝ := ![(3 / 2, 5 / 2)]
    have hA_eq : Fin.cons ((1 : ℂ), (1 : ℝ)) (fun i : Fin 1 ↦
          ((pairC A₀ i.succ).1 + (1 : ℕ) * ((pairC A₀ i.succ).2 : ℂ), (pairC A₀ i.succ).2)) =
        pairC AL := by ext i <;> fin_cases i <;> simp [A₀, AL]; norm_num
    have hB_eq : Fin.cons (((1 / 2 + (1 : ℕ) * (pairC B₀ 0).2 - 3 / 2 : ℝ) : ℂ), (pairC B₀ 0).2)
          (fun j : Fin 0 ↦ ((pairC B₀ j.succ).1 + (1 : ℕ) * ((pairC B₀ j.succ).2 : ℂ),
            (pairC B₀ j.succ).2)) = pairC BL := by
      ext j <;> fin_cases j <;> simp [B₀, BL]; norm_num
    have hratio : Real.foxWright AL BL 1 = (2 / 5 : ℝ) * Real.foxWright A₀ B₀ 1 := by
      rw [Real.foxWright_def, Real.foxWright_def, ← tsum_mul_left]
      refine tsum_congr fun j ↦ ?_
      rw [Real.foxWrightCoeff_def, Real.foxWrightCoeff_def, Fin.prod_univ_two, Fin.prod_univ_two,
        Fin.prod_univ_one, Fin.prod_univ_one]
      simp only [AL, BL, A₀, B₀, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one]
      rw [show (6 / 5 : ℝ) + 1 * (j : ℝ) = (1 / 5 + 1 * (j : ℝ)) + 1 by ring,
        Real.Gamma_add_one (by positivity),
        show (3 / 2 : ℝ) + (5 / 2 : ℝ) * (j : ℝ) = (1 / 2 + (5 / 2 : ℝ) * (j : ℝ)) + 1 by ring,
        Real.Gamma_add_one (by positivity)]
      field_simp [(by positivity : 1 / 2 + (5 / 2 : ℝ) * (j : ℝ) ≠ 0)]
    have hpos1 : 0 < Real.foxWright A₀ B₀ 1 := real_foxWright_pos_of_pos A₀ B₀
      (fun i ↦ by fin_cases i <;> norm_num [A₀]) hA₀2 (fun j ↦ by fin_cases j; norm_num [B₀])
      hB₀2 hΔ zero_le_one
    rw [show (fun s ↦ printedDegenerateFormula (3 / 2) 1 1 1 1 0 c 1 s) =
        fun s ↦ (s ^ (1 / 2 - 1 : ℝ)) • Complex.foxWright (pairC A₀) (pairC B₀)
          (1 * ((s ^ (pairC B₀ 0).2 : ℝ) : ℂ)) from funext (hpr_eq 1), hlhs, hA_eq, hB_eq,
      spatialOp_two_const_x _ (fun y s ↦ by rw [hpr_eq y s, hpr_eq 1 s]), hpr_eq 1 1,
      Complex.real_smul, show (pairC B₀ 0).2 = 5 / 2 from rfl]
    simp only [one_pow, Real.one_rpow, Complex.ofReal_one, one_mul, mul_one]
    rw [← Complex.ofReal_one, ← Complex.ofReal_foxWright AL BL 1,
      ← Complex.ofReal_foxWright A₀ B₀ 1]
    exact Complex.ofReal_injective.ne (by rw [hratio]; linarith)

private lemma degenerate_k1_core (m : ℕ) (hm : m ≤ 1) {t : ℝ} (ht0 : 0 < t)
    (htx : t ^ (3 / 2 + (m : ℝ)) ≤ 1 / 8) :
    let c : ℕ → ℂ := fun k ↦ if k = 1 then 1 else 0
    printedDegenerateFormula (3 / 2) m 1 1 1 0 c 1 t ≠
        anomalousDegenerateSol (3 / 2) m 1 1 1 0 c 1 t ∧
      MeasureTheory.riemannLiouvilleDerivOrder 2 (3 / 2) 0
          (fun s ↦ printedDegenerateFormula (3 / 2) m 1 1 1 0 c 1 s) t ≠
        ((t ^ m : ℝ) : ℂ) *
          anomalousSpatialOp 2 1 1 1 (printedDegenerateFormula (3 / 2) m 1 1 1 0 c) 1 t := by
  intro c
  have hIcc : Finset.Icc 1 (⌊(3 / 2 : ℝ)⌋₊ + 1) = {1, 2} := by
    rw [show ⌊(3 / 2 : ℝ)⌋₊ = 1 from Nat.floor_eq_iff (by norm_num) |>.mpr (by norm_num)]; decide
  let A_tail : Fin m → ℝ × ℝ := fun _ ↦ (3 / 5, 1)
  let A₀ : Fin (m + 1) → ℝ × ℝ := Fin.cons (1, 1) A_tail
  let B₀ : Fin 1 → ℝ × ℝ := ![(1 / 2, 3 / 2 + (m : ℝ))]
  let B₁ : Fin 1 → ℝ × ℝ := ![(3 / 2, 3 / 2 + (m : ℝ))]
  let sw := Equiv.swap (0 : Fin (m + 1)) (Fin.last m)
  have hA₀_sw : anomalousDegenerateUpperPairs (3 / 2) m 1 ∘ sw = pairC A₀ := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
    · ext i <;> fin_cases i <;> simp [A₀, anomalousDegenerateUpperA_def, sw, Fin.snoc]
    · ext i <;> fin_cases i <;> simp [A₀, A_tail, anomalousDegenerateUpperA_def, sw, Fin.snoc];
        norm_num
  have hB0 : ![(((3 / 2 - 1 : ℝ) : ℂ), (3 / 2 : ℝ) + (m : ℝ))] = pairC B₀ := by
    ext j <;> fin_cases j <;> simp [B₀]; norm_num
  have hB1 : ![(((1 + 3 / 2 - ((1 : ℕ) : ℝ) : ℝ) : ℂ), (3 / 2 : ℝ) + (m : ℝ))] = pairC B₁ := by
    ext j <;> fin_cases j <;> simp [B₁]
  have hpr_eq : ∀ x s : ℝ, printedDegenerateFormula (3 / 2) m 1 1 1 0 c x s =
      (s ^ (1 / 2 : ℝ)) • Complex.foxWright (pairC A₀) (pairC B₀)
        (((s ^ (3 / 2 + (m : ℝ)) : ℝ) : ℂ)) := fun x s ↦ by
    rw [printedDegenerateFormula_eq_sum_modes, hIcc, Finset.sum_pair (by decide)]
    have hsum : c 1 * printedDegenerateMode (3 / 2) m 1 1 1 0 1 x s +
        c 2 * printedDegenerateMode (3 / 2) m 1 1 1 0 2 x s =
        printedDegenerateMode (3 / 2) m 1 1 1 0 1 x s := by simp [c]
    rw [hsum, printedDegenerateMode, charConstantK_apply,
      ← Complex.foxWright_comp_equiv_left sw, hA₀_sw, hB0, Complex.real_smul]
    norm_num [Real.rpow_zero]
  have htr_eq : anomalousDegenerateSol (3 / 2) m 1 1 1 0 c 1 t =
      ((t ^ (1 / 2 : ℝ) : ℝ) : ℂ) * Complex.foxWright (pairC A₀) (pairC B₁)
        (((3 / 2 + (m : ℝ)) ^ m * t ^ (3 / 2 + (m : ℝ)) : ℝ) : ℂ) := by
    rw [anomalousDegenerateSol_eq_sum_modes, hIcc, Finset.sum_pair (by decide)]
    have hsum : c 1 * anomalousDegenerateMode (3 / 2) m 1 1 1 0 1 1 t +
        c 2 * anomalousDegenerateMode (3 / 2) m 1 1 1 0 2 1 t =
        anomalousDegenerateMode (3 / 2) m 1 1 1 0 1 1 t := by simp [c]
    rw [hsum, anomalousDegenerateMode_def, charConstantK_apply,
      ← Complex.foxWright_comp_equiv_left sw, hA₀_sw, hB1]
    norm_num [Real.rpow_zero, Real.one_rpow]
  let P : ℝ := ∏ i : Fin m, Real.Gamma (A_tail i).1
  have hP_pos : 0 < P := Finset.prod_pos fun i _ ↦ Real.Gamma_pos_of_pos (by norm_num [A_tail])
  let x : ℝ := t ^ (3 / 2 + (m : ℝ))
  have hx0 : 0 < x := Real.rpow_pos_of_pos ht0 _
  have hup : Real.foxWright A₀ B₀ x ≤ P * ((Real.Gamma (1 / 2))⁻¹ + 1 / 7) := by
    have hfw := foxWright_one_half_le_of_le_one hm A_tail (fun _ ↦ by norm_num [A_tail])
      (fun _ ↦ rfl) (β₀ := 3 / 2 + (m : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) m])
      hx0.le (by linarith)
    have hx_bd : x / (1 - x) ≤ 1 / 7 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    exact hfw.trans (mul_le_mul_of_nonneg_left (by linarith) hP_pos.le)
  have hinv := inv_Gamma_one_half_gt_half
  have hth_pos : 0 < t ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos ht0 _
  refine ⟨?_, ?_⟩
  · let y : ℝ := (3 / 2 + (m : ℝ)) ^ m * x
    have hlow : P * (2 * (Real.Gamma (1 / 2))⁻¹) ≤ Real.foxWright A₀ B₁ y := by
      have h0 := real_foxWright_ge_term_zero A₀ B₁
        (Fin.cases one_pos fun _ ↦ by simp [A₀, A_tail])
        (Fin.cases one_pos fun _ ↦ by simp [A₀, A_tail])
        (fun j ↦ by fin_cases j; norm_num [B₁])
        (fun j ↦ by fin_cases j; dsimp [B₁]; positivity)
        (by rw [Real.foxWrightIndex_def, Fin.sum_univ_one, Fin.sum_univ_succ]
            simp only [A₀, B₁, A_tail, Matrix.cons_val_zero, Fin.cons_zero, Fin.cons_succ,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
            linarith) (x := y) (by positivity)
      have hG : Real.foxWrightCoeff A₀ B₁ 0 = P * (2 * (Real.Gamma (1 / 2))⁻¹) := by
        rw [Real.foxWrightCoeff_zero, Fin.prod_univ_succ, Fin.prod_univ_one]
        dsimp [A₀, B₁]; simp only [Fin.cons_zero, Fin.cons_succ, Real.Gamma_one, one_mul]
        rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
        change P / ((1 / 2 : ℝ) * Real.Gamma (1 / 2)) = _; ring
      linarith
    have hlt_fw : Real.foxWright A₀ B₀ x < Real.foxWright A₀ B₁ y :=
      hup.trans_lt ((mul_lt_mul_of_pos_left (by linarith) hP_pos).trans_le hlow)
    have hlt := mul_lt_mul_of_pos_left hlt_fw hth_pos
    rw [hpr_eq 1 t, htr_eq, Complex.real_smul, ← Complex.ofReal_foxWright A₀ B₀ x,
      ← Complex.ofReal_foxWright A₀ B₁ y, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    exact Complex.ofReal_injective.ne hlt.ne
  · have hlhs := rlDeriv_printed_one_half (pairC A_tail) (fun _ ↦ rfl)
      (β₀ := 3 / 2 + (m : ℝ)) (by linarith) ht0
    let AL : Fin (m + 2) → ℝ × ℝ := Fin.cons (1, 1)
      (Fin.cons (3 + (m : ℝ), 3 / 2 + (m : ℝ)) (fun i : Fin m ↦ ((A_tail i).1 + 1, 1)))
    let BL : Fin 2 → ℝ × ℝ := ![(3 / 2 + (m : ℝ), 3 / 2 + (m : ℝ)), (2 + (m : ℝ), 3 / 2 + (m : ℝ))]
    have hAL : Fin.cons ((1 : ℂ), (1 : ℝ)) (Fin.cons (((3 / 2 + (3 / 2 + (m : ℝ)) : ℝ) : ℂ),
          3 / 2 + (m : ℝ)) (fun i : Fin m ↦ ((pairC A_tail i).1 + 1, (1 : ℝ)))) = pairC AL :=
      funext fun i ↦ Fin.cases (by simp [AL]) (Fin.cases (by simp [AL]; ring) fun j ↦ by
        simp [AL]) i
    have hBL : ![(((3 / 2 + (m : ℝ) : ℝ) : ℂ), 3 / 2 + (m : ℝ)),
          (((1 / 2 + (3 / 2 + (m : ℝ)) : ℝ) : ℂ), 3 / 2 + (m : ℝ))] = pairC BL := by
      ext j <;> fin_cases j <;> simp [BL]; ring
    have hlowL : P * ((12 / 5 : ℝ) * (Real.Gamma (1 / 2))⁻¹) ≤ Real.foxWright AL BL x := by
      have h0 := real_foxWright_ge_term_zero AL BL
        (Fin.cases one_pos (Fin.cases (by
            dsimp [AL]; rw [← Fin.succ_zero_eq_one, Fin.cons_succ, Fin.cons_zero]; positivity)
          fun _ ↦ by dsimp [AL, A_tail]; rw [Fin.cons_succ, Fin.cons_succ]; norm_num))
        (Fin.cases one_pos (Fin.cases (by
            dsimp [AL]; rw [← Fin.succ_zero_eq_one, Fin.cons_succ, Fin.cons_zero]; positivity)
          fun _ ↦ one_pos))
        (fun j ↦ by fin_cases j <;> dsimp [BL] <;> positivity)
        (fun j ↦ by fin_cases j <;> dsimp [BL] <;> positivity)
        (by rw [Real.foxWrightIndex_def, Fin.sum_univ_two, Fin.sum_univ_succ, Fin.sum_univ_succ]
            simp only [AL, BL, Fin.cons_zero, Fin.cons_succ, Matrix.cons_val_zero,
              Matrix.cons_val_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_one]; linarith) hx0.le
      have hG : P * ((12 / 5 : ℝ) * (Real.Gamma (1 / 2))⁻¹) ≤ Real.foxWrightCoeff AL BL 0 := by
        rw [Real.foxWrightCoeff_zero, Fin.prod_univ_two, Fin.prod_univ_succ, Fin.prod_univ_succ]
        have hG2 : Real.Gamma (2 : ℝ) = 1 := Real.Gamma_two
        have hG3 : Real.Gamma (3 : ℝ) = 2 := by
          rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
        have hG32 : Real.Gamma (3 / 2 : ℝ) = 1 / 2 * Real.Gamma (1 / 2) := by
          rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
        · simp only [AL, BL, Fin.cons_zero, Fin.cons_succ, Matrix.cons_val_zero,
            Matrix.cons_val_one, Real.Gamma_one, one_mul, Fin.prod_univ_zero, mul_one, P,
            Nat.cast_zero, add_zero, hG3, hG2, hG32]
          have hg := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
          field_simp; linarith
        · have hG4 : Real.Gamma (4 : ℝ) = 6 := by
            rw [show (4 : ℝ) = ((3 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
          have hG85 : Real.Gamma (3 / 5 + 1 : ℝ) = (3 / 5) * Real.Gamma (3 / 5) :=
            Real.Gamma_add_one (by norm_num)
          have hG52 : Real.Gamma (3 / 2 + 1 : ℝ) = (3 / 2) * Real.Gamma (3 / 2) :=
            Real.Gamma_add_one (by norm_num)
          simp only [AL, BL, A_tail, Fin.cons_zero, Fin.cons_succ, Matrix.cons_val_zero,
            Matrix.cons_val_one, Real.Gamma_one, one_mul, Fin.prod_univ_one, P, Nat.cast_one]
          rw [show (3 : ℝ) + 1 = 4 by norm_num, show (2 : ℝ) + 1 = 3 by norm_num, hG4, hG3, hG85,
            hG52, hG32]; ring_nf; rfl
      exact hG.trans h0
    have hexp : t ^ (3 / 2 + (m : ℝ) - 1) = t ^ (m : ℝ) * t ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add ht0]; congr 1; ring
    have hlt_fw : Real.foxWright A₀ B₀ x < Real.foxWright AL BL x :=
      hup.trans_lt ((mul_lt_mul_of_pos_left (by linarith) hP_pos).trans_le hlowL)
    have hlt := mul_lt_mul_of_pos_left hlt_fw (by positivity : 0 < t ^ (m : ℝ) * t ^ (1 / 2 : ℝ))
    have hA_c : Fin.cons ((1 : ℂ), (1 : ℝ)) (pairC A_tail) = pairC A₀ :=
      funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
    rw [show (fun s ↦ printedDegenerateFormula (3 / 2) m 1 1 1 0 c 1 s) =
        fun s ↦ (s ^ (1 / 2 : ℝ)) • Complex.foxWright (Fin.cons (1, 1) (pairC A_tail))
          ![(((1 / 2 : ℝ) : ℂ), 3 / 2 + (m : ℝ))] (((s ^ (3 / 2 + (m : ℝ)) : ℝ) : ℂ)) from
        funext fun s ↦ by rw [hpr_eq 1 s, hA_c, ← hB0]; norm_num,
      hlhs, hAL, hBL, spatialOp_two_const_x _ (fun y s ↦ by rw [hpr_eq y s, hpr_eq 1 s]),
      hpr_eq 1 t, Complex.real_smul, ← Real.rpow_natCast t m, hexp,
      ← Complex.ofReal_foxWright AL BL x, ← Complex.ofReal_foxWright A₀ B₀ x,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    exact Complex.ofReal_injective.ne (by linarith)

/-- Counterexample for the printed lower parameter $(\alpha - 1, \alpha + m)$ in Theorem 1(3)
(`main.tex:152` vs `417`) at $\alpha = 3/2, m = 0, A = B = C = 1, a = 0, c = \mathbf{1}_{\{1\}}$. -/
theorem degenerate_printed_lower_param_counterexample :
    let c : ℕ → ℂ := fun k ↦ if k = 1 then 1 else 0
    printedDegenerateFormula (3 / 2) 0 1 1 1 0 c 1 (1 / 4) ≠
        anomalousDegenerateSol (3 / 2) 0 1 1 1 0 c 1 (1 / 4) ∧
      MeasureTheory.riemannLiouvilleDerivOrder 2 (3 / 2) 0
          (fun s ↦ printedDegenerateFormula (3 / 2) 0 1 1 1 0 c 1 s) (1 / 4) ≠
        (((1 / 4 : ℝ) ^ 0 : ℝ) : ℂ) *
          anomalousSpatialOp 2 1 1 1 (printedDegenerateFormula (3 / 2) 0 1 1 1 0 c) 1 (1 / 4) :=
  degenerate_k1_core 0 (Nat.zero_le 1) (by norm_num) (by
    rw [Nat.cast_zero, add_zero, show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num)]; norm_num)

/-- Combined counterexample for Theorem 1(3) (`main.tex:151-152`) when both $(\alpha + m)^m$
and $(\alpha - 1, \alpha + m)$ differ at $\alpha = 3/2, m = 1, c = \mathbf{1}_{\{1\}}$. -/
theorem degenerate_printed_missing_factor_and_param_counterexample :
    let c : ℕ → ℂ := fun k ↦ if k = 1 then 1 else 0
    printedDegenerateFormula (3 / 2) 1 1 1 1 0 c 1 (1 / 16) ≠
        anomalousDegenerateSol (3 / 2) 1 1 1 1 0 c 1 (1 / 16) ∧
      MeasureTheory.riemannLiouvilleDerivOrder 2 (3 / 2) 0
          (fun s ↦ printedDegenerateFormula (3 / 2) 1 1 1 1 0 c 1 s) (1 / 16) ≠
        (((1 / 16 : ℝ) ^ 1 : ℝ) : ℂ) *
          anomalousSpatialOp 2 1 1 1 (printedDegenerateFormula (3 / 2) 1 1 1 1 0 c) 1 (1 / 16) :=
  degenerate_k1_core 1 le_rfl (by norm_num) (by
    rw [Nat.cast_one, show (1 / 16 : ℝ) = (1 / 2 : ℝ) ^ (4 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num)]; norm_num)

/-! ### 2. Integer-Order Upper Index `[\alpha] + 1` vs `⌈α⌉₊` (`main.tex:144, 151, 290, 410`) -/

private lemma not_rlIntegrable_inv_one :
    ¬ MeasureTheory.RiemannLiouvilleIntegrable (1 : ℝ) 0 (fun t : ℝ ↦ t ^ (-1 : ℝ)) 1 := by
  rw [MeasureTheory.riemannLiouvilleIntegrable_iff]; intro hInt
  have hI : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr
      (hInt.congr (Eventually.of_forall fun t ↦ by
        simp [sub_self, Real.rpow_zero, Real.Gamma_one, Real.rpow_neg_one]))
  rw [intervalIntegrable_inv_iff] at hI
  rcases hI with h01 | h0mem
  · norm_num at h01
  · exact h0mem Set.left_mem_uIcc

private lemma foxWright_cons_one_zero_shift {r : ℕ} (A : Fin r → ℂ × ℝ) (hA : ∀ i, 0 < (A i).2)
    (b₀ : ℂ) {β₀ : ℝ} (hβ : 0 < β₀)
    (hΔ : -1 < Complex.foxWrightIndex
      (Fin.cons (1, 1) (Fin.cons (0, 1) A) : Fin (r + 2) → ℂ × ℝ) ![(b₀, β₀)]) (w : ℂ) :
    Complex.foxWright (Fin.cons (1, 1) (Fin.cons (0, 1) A) : Fin (r + 2) → ℂ × ℝ)
        ![(b₀, β₀)] w =
      w * Complex.foxWright
        (Fin.cons (1, 1) (Fin.cons (1, 1) (fun i ↦ ((A i).1 + (A i).2, (A i).2))) :
          Fin (r + 2) → ℂ × ℝ) ![(b₀ + (β₀ : ℂ), β₀)] w := by
  let A₀ : Fin (r + 2) → ℂ × ℝ := Fin.cons (1, 1) (Fin.cons (0, 1) A)
  let A₁ : Fin (r + 2) → ℂ × ℝ :=
    Fin.cons (1, 1) (Fin.cons (1, 1) (fun i ↦ ((A i).1 + (A i).2, (A i).2)))
  have hΔ₁ : -1 < Complex.foxWrightIndex A₁ ![(b₀ + (β₀ : ℂ), β₀)] := by
    simpa [A₀, A₁, Complex.foxWrightIndex_def, Fin.sum_univ_succ] using hΔ
  have hcoeff : ∀ j : ℕ, Complex.foxWrightCoeff A₀ ![(b₀, β₀)] (j + 1) =
      Complex.foxWrightCoeff A₁ ![(b₀ + (β₀ : ℂ), β₀)] j := fun j ↦ by
    rw [Complex.foxWrightCoeff_def, Complex.foxWrightCoeff_def, Fin.prod_univ_one,
      Fin.prod_univ_one, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
      Fin.prod_univ_succ]
    simp only [A₀, A₁, Fin.cons_zero, Fin.cons_succ, Matrix.cons_val_zero, Complex.ofReal_one,
      one_mul, zero_add]
    have hj1 : ((j + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (j + 1).factorial_ne_zero
    have hj0 : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    rw [show 1 + ((j + 1 : ℕ) : ℂ) = ((j + 1 : ℕ) : ℂ) + 1 by ring,
      Complex.Gamma_nat_eq_factorial, show 1 + (j : ℂ) = (j : ℂ) + 1 by ring,
      Complex.Gamma_nat_eq_factorial,
      show Complex.Gamma (((j + 1 : ℕ) : ℂ)) = (j.factorial : ℂ) by
        rw [Nat.cast_add, Nat.cast_one, Complex.Gamma_nat_eq_factorial],
      show b₀ + (β₀ : ℂ) * ((j + 1 : ℕ) : ℂ) = b₀ + (β₀ : ℂ) + (β₀ : ℂ) * (j : ℂ) by
        push_cast; ring,
      show (∏ i : Fin r, Complex.Gamma ((A i).1 + ((A i).2 : ℂ) * ((j + 1 : ℕ) : ℂ))) =
        ∏ i : Fin r, Complex.Gamma ((A i).1 + ((A i).2 : ℂ) + (j : ℂ) * ((A i).2 : ℂ)) from
        Finset.prod_congr rfl fun i _ ↦ by congr 1; push_cast; ring]
    field_simp [hj1, hj0]; congr 2; ext i; congr 2; ring
  have hsum : Summable fun j ↦ Complex.foxWrightCoeff A₀ ![(b₀, β₀)] j * w ^ j :=
    Summable.of_norm ((summable_nat_add_iff 1).mp (((Complex.summable_norm_foxWrightTerm A₁
      ![(b₀ + (β₀ : ℂ), β₀)] (Fin.cases one_pos (Fin.cases one_pos hA))
      (fun j ↦ by fin_cases j; exact hβ) hΔ₁ w).mul_right ‖w‖).congr fun j ↦ by
      simp only [hcoeff j, pow_succ, norm_mul]; ring))
  rw [Complex.foxWright_def, hsum.tsum_eq_zero_add,
    show Complex.foxWrightCoeff A₀ ![(b₀, β₀)] 0 * w ^ 0 = 0 by
      simp [Complex.foxWrightCoeff_zero, Fin.prod_univ_succ, A₀], zero_add,
    Complex.foxWright_def, ← tsum_mul_left]
  exact tsum_congr fun j ↦ by rw [hcoeff j, pow_succ']; ring

private lemma foxWright_one_beta_shift {r : ℕ} (A : Fin r → ℂ × ℝ) (hA : ∀ i, 0 < (A i).2)
    {β₀ : ℝ} (hβ : 0 < β₀)
    (hΔ : -1 < Complex.foxWrightIndex
      (Fin.cons (1, 1) (Fin.cons (1, 1) A) : Fin (r + 2) → ℂ × ℝ) ![(1, β₀)]) (w : ℂ) :
    Complex.foxWright (Fin.cons (1, 1) (Fin.cons (1, 1) A) : Fin (r + 2) → ℂ × ℝ)
        ![(1, β₀)] w =
      (∏ i : Fin r, Complex.Gamma (A i).1) + (w / (β₀ : ℂ)) * Complex.foxWright
        (Fin.cons (1, 1) (Fin.cons (1, 1) (fun i ↦ ((A i).1 + (A i).2, (A i).2))) :
          Fin (r + 2) → ℂ × ℝ) ![(β₀, β₀)] w := by
  let A₀ : Fin (r + 2) → ℂ × ℝ := Fin.cons (1, 1) (Fin.cons (1, 1) A)
  have hs := Complex.summable_foxWrightTerm A₀ ![(1, β₀)]
    (Fin.cases one_pos (Fin.cases one_pos hA)) (fun j ↦ by fin_cases j; exact hβ) hΔ w
  have hβ_ne : (β₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  rw [Complex.foxWright_def, hs.tsum_eq_zero_add,
    show Complex.foxWrightCoeff A₀ ![(1, β₀)] 0 * w ^ 0 = ∏ i : Fin r, Complex.Gamma (A i).1 by
      simp [Complex.foxWrightCoeff_zero, Fin.prod_univ_succ, A₀],
    Complex.foxWright_def, ← tsum_mul_left]
  congr 1; refine tsum_congr fun j ↦ ?_
  rw [Complex.foxWrightCoeff_def, Complex.foxWrightCoeff_def, Fin.prod_univ_one, Fin.prod_univ_one,
    Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp only [A₀, Fin.cons_zero, Fin.cons_succ, Matrix.cons_val_zero, Complex.ofReal_one, one_mul]
  have hj1 : ((j : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  have hfac1 : ((j + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (j + 1).factorial_ne_zero
  have hfac0 : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have hnz : (β₀ : ℂ) + (β₀ : ℂ) * (j : ℂ) ≠ 0 := fun h0 ↦ by
    have h := congrArg Complex.re h0; simp at h
    linarith [mul_nonneg hβ.le (j.cast_nonneg (α := ℝ))]
  have hGB : Complex.Gamma (1 + (β₀ : ℂ) * ((j + 1 : ℕ) : ℂ)) =
      ((β₀ : ℂ) * ((j : ℂ) + 1)) * Complex.Gamma ((β₀ : ℂ) + (β₀ : ℂ) * (j : ℂ)) := by
    rw [show 1 + (β₀ : ℂ) * ((j + 1 : ℕ) : ℂ) = ((β₀ : ℂ) + (β₀ : ℂ) * (j : ℂ)) + 1 by
      push_cast; ring, Complex.Gamma_add_one _ hnz]; ring
  rw [show 1 + ((j + 1 : ℕ) : ℂ) = ((j + 1 : ℕ) : ℂ) + 1 by ring,
    Complex.Gamma_nat_eq_factorial, show 1 + (j : ℂ) = (j : ℂ) + 1 by ring,
    Complex.Gamma_nat_eq_factorial,
    show ((j + 1).factorial : ℂ) = ((j : ℂ) + 1) * (j.factorial : ℂ) by
      rw [Nat.factorial_succ]; push_cast; ring, hGB,
    show (∏ i : Fin r, Complex.Gamma ((A i).1 + ((A i).2 : ℂ) * ((j + 1 : ℕ) : ℂ))) =
      ∏ i : Fin r, Complex.Gamma ((A i).1 + ((A i).2 : ℂ) + ((A i).2 : ℂ) * (j : ℂ)) from
      Finset.prod_congr rfl fun i _ ↦ by congr 1; push_cast; ring, pow_succ']
  field_simp [hj1, hβ_ne, hfac1, hfac0]

/-- At integer order ($\alpha = 1, 3$), the terminal summand $k = \lfloor \alpha \rfloor_+ + 1$ in
`[\alpha] + 1` gives $t^{\alpha - k} = t^{-1}$ and $B_1 = 0$, failing Lemma 1(1) (`main.tex:189`).
-/
theorem integer_order_upper_index_nonintegrable_counterexample :
    (1 + (1 : ℝ) - ((⌊(1 : ℝ)⌋₊ + 1 : ℕ) : ℝ) = 0 ∧
      ¬ MeasureTheory.RiemannLiouvilleIntegrable (((⌊(1 : ℝ)⌋₊ + 1 : ℕ) : ℝ) - 1) 0
          (fun t : ℝ ↦ t ^ ((1 : ℝ) - ((⌊(1 : ℝ)⌋₊ + 1 : ℕ) : ℝ))) 1) ∧
    (1 + (3 : ℝ) - ((⌊(3 : ℝ)⌋₊ + 1 : ℕ) : ℝ) = 0 ∧
      ¬ MeasureTheory.RiemannLiouvilleIntegrable (((⌊(3 : ℝ)⌋₊ + 1 : ℕ) : ℝ) - 3) 0
          (fun t : ℝ ↦ t ^ ((3 : ℝ) - ((⌊(3 : ℝ)⌋₊ + 1 : ℕ) : ℝ))) 1) := by
  rw [show ⌊(1 : ℝ)⌋₊ = 1 from Nat.floor_eq_iff (by norm_num) |>.mpr (by norm_num),
    show ⌊(3 : ℝ)⌋₊ = 3 from Nat.floor_eq_iff (by norm_num) |>.mpr (by norm_num)]
  refine ⟨⟨by norm_num, ?_⟩, ⟨by norm_num, ?_⟩⟩ <;>
    (convert not_rlIntegrable_inv_one using 2 <;> norm_num)

/-- At $d = 2$, $\alpha = 1, m = 1, A = B = C = 1, a = 0$, the terminal mode $k = 2$ in
`anomalousDegenerateSol` fails the anomalous diffusion PDE for every $t > 0$: `LHS - RHS = 2`. -/
theorem degenerate_integer_order_last_mode_fails_pde {t : ℝ} (ht : 0 < t) :
    let c : ℕ → ℂ := fun k ↦ if k = 2 then 1 else 0
    MeasureTheory.riemannLiouvilleDerivOrder (⌊(1 : ℝ)⌋₊ + 1) 1 0
        (fun s ↦ anomalousDegenerateSol 1 1 1 1 1 0 c 1 s) t -
      ((t ^ 1 : ℝ) : ℂ) *
        anomalousSpatialOp 2 1 1 1 (anomalousDegenerateSol 1 1 1 1 1 0 c) 1 t = 2 := by
  intro c
  have hfl : ⌊(1 : ℝ)⌋₊ = 1 := Nat.floor_eq_iff (by norm_num) |>.mpr (by norm_num)
  have hIcc : Finset.Icc 1 (⌊(1 : ℝ)⌋₊ + 1) = {1, 2} := by rw [hfl]; decide
  let A_sh : Fin 2 → ℂ × ℝ := Fin.cons (1, 1) (Fin.cons (1, 1) (Fin.elim0 : Fin 0 → ℂ × ℝ))
  let B_sh : Fin 1 → ℂ × ℝ := ![(2, 2)]
  have hmode_eq : ∀ x : ℝ, ∀ {s : ℝ}, 0 < s → anomalousDegenerateSol 1 1 1 1 1 0 c x s =
      2 * (s ^ (2 - 1 : ℝ)) • Complex.foxWright A_sh B_sh
        (2 * ((s ^ (B_sh 0).2 : ℝ) : ℂ)) := by
    intro x s hs; rw [anomalousDegenerateSol_eq_sum_modes, hIcc, Finset.sum_pair (by decide)]
    have hsum : c 1 * anomalousDegenerateMode 1 1 1 1 1 0 1 x s +
        c 2 * anomalousDegenerateMode 1 1 1 1 1 0 2 x s =
        anomalousDegenerateMode 1 1 1 1 1 0 2 x s := by simp [c]
    have hA0 : anomalousDegenerateUpperPairs 1 1 2 ∘ Equiv.swap 0 1 =
        Fin.cons (1, 1) (Fin.cons (0, 1) (Fin.elim0 : Fin 0 → ℂ × ℝ)) := by
      ext i <;> fin_cases i <;> simp [anomalousDegenerateUpperA_def, Fin.snoc]; ring
    have hB0 : ![(((1 + 1 - ((2 : ℕ) : ℝ) : ℝ) : ℂ), (1 : ℝ) + (1 : ℕ))] = ![(0, 2)] := by
      ext j <;> fin_cases j <;> simp <;> norm_num
    have harg : (((charConstantK 1 1 1 0 * (1 + (1 : ℕ) : ℝ) ^ 1 *
        s ^ (1 + (1 : ℕ) : ℝ)) : ℝ) : ℂ) = 2 * ((s ^ (B_sh 0).2 : ℝ) : ℂ) := by
      rw [charConstantK_apply]; norm_num [B_sh]
    rw [hsum, anomalousDegenerateMode_def, ← Complex.foxWright_comp_equiv_left (Equiv.swap 0 1),
      hA0, hB0, harg, foxWright_cons_one_zero_shift Fin.elim0 (fun i ↦ i.elim0) 0 two_pos
        (by rw [Complex.foxWrightIndex_def, Fin.sum_univ_one, Fin.sum_univ_two]; norm_num)]
    have hA1 : Fin.cons ((1 : ℂ), (1 : ℝ)) (Fin.cons (1, 1)
        (fun i : Fin 0 ↦ ((Fin.elim0 i : ℂ × ℝ).1 + (Fin.elim0 i : ℂ × ℝ).2,
          (Fin.elim0 i : ℂ × ℝ).2))) = A_sh := by ext i <;> fin_cases i <;> rfl
    have hB1 : ![((0 : ℂ) + (2 : ℝ), (2 : ℝ))] = B_sh := by ext j <;> fin_cases j <;> simp [B_sh]
    rw [hA1, hB1, Complex.real_smul, show s ^ (2 - 1 : ℝ) =
      s ^ (1 - ((2 : ℕ) : ℝ)) * s ^ (B_sh 0).2 by
        rw [← Real.rpow_add hs]; congr 1; norm_num [B_sh]]
    norm_num [Real.rpow_zero, Complex.ofReal_mul]; ring
  have hev : MeasureTheory.riemannLiouvilleIntegral (((2 : ℕ) : ℝ) - 1) 0
        (fun s ↦ anomalousDegenerateSol 1 1 1 1 1 0 c 1 s) =ᶠ[𝓝 t]
      MeasureTheory.riemannLiouvilleIntegral (((2 : ℕ) : ℝ) - 1) 0
        (fun s ↦ 2 * ((s ^ (2 - 1 : ℝ)) • Complex.foxWright A_sh B_sh
          (2 * ((s ^ (B_sh 0).2 : ℝ) : ℂ)))) := by
    filter_upwards [Ioi_mem_nhds ht] with y _
    exact MeasureTheory.riemannLiouvilleIntegral_congr fun s hs ↦ hmode_eq 1 hs.1
  have hlhs_val := Complex.riemannLiouvilleDerivOrder_rpow_mul_foxWright A_sh B_sh
    (fun i ↦ by fin_cases i <;> simp [A_sh]) (fun j ↦ by fin_cases j; norm_num [B_sh])
    rfl (b₀ := (2 : ℝ)) (by simp [B_sh]) (by norm_num)
    (by rw [Complex.foxWrightIndex_def, Fin.sum_univ_one, Fin.sum_univ_two]; norm_num [A_sh, B_sh])
    (N := 2) (α_ord := 1) (by norm_num) (2 : ℂ) (m := 0) (fun _ h ↦ by omega) ht
  have hA_id : Fin.cons ((1 : ℂ), (1 : ℝ)) (fun i : Fin 1 ↦
      ((A_sh i.succ).1 + (0 : ℕ) * ((A_sh i.succ).2 : ℂ), (A_sh i.succ).2)) = A_sh := by
    ext i <;> fin_cases i <;> simp [A_sh]
  have hB_id : Fin.cons (((2 + (0 : ℕ) * (B_sh 0).2 - 1 : ℝ) : ℂ), (B_sh 0).2) (fun j : Fin 0 ↦
      ((B_sh j.succ).1 + (0 : ℕ) * ((B_sh j.succ).2 : ℂ), (B_sh j.succ).2)) = ![(1, 2)] := by
    ext j <;> fin_cases j <;> simp [B_sh]; norm_num
  rw [hfl, show (1 + 1 : ℕ) = 2 from rfl, MeasureTheory.riemannLiouvilleDerivOrder_def,
    hev.iteratedDeriv_eq 2, ← MeasureTheory.riemannLiouvilleDerivOrder_def,
    riemannLiouvilleDerivOrder_const_mul, hlhs_val, hA_id, hB_id,
    spatialOp_two_const_x _ (fun y s ↦ by simp [anomalousDegenerateSol_def]) t, hmode_eq 1 ht,
    Complex.real_smul, pow_one, show A_sh = Fin.cons (1, 1) (Fin.cons (1, 1) Fin.elim0) from rfl,
    foxWright_one_beta_shift Fin.elim0 (fun i ↦ i.elim0) two_pos
      (by rw [Complex.foxWrightIndex_def, Fin.sum_univ_one, Fin.sum_univ_two]; norm_num)
      (2 * ((t ^ (B_sh 0).2 : ℝ) : ℂ))]
  have hA1 : Fin.cons ((1 : ℂ), (1 : ℝ)) (Fin.cons (1, 1) (fun i : Fin 0 ↦
      ((Fin.elim0 i : ℂ × ℝ).1 + (Fin.elim0 i : ℂ × ℝ).2, (Fin.elim0 i : ℂ × ℝ).2))) = A_sh := by
    ext i <;> fin_cases i <;> rfl
  have hB1 : ![(((2 : ℝ) : ℂ), (2 : ℝ))] = B_sh := by ext j <;> fin_cases j <;> simp [B_sh]
  rw [hA1, hB1]
  dsimp only [B_sh]
  simp only [Matrix.cons_val_zero, Nat.cast_zero, zero_mul, add_zero, Fin.prod_univ_zero,
    pow_zero, one_mul]
  rw [show (2 : ℝ) - 1 - 1 = 0 by norm_num, Real.rpow_zero, Complex.ofReal_one, one_mul,
    show t ^ (2 - 1 : ℝ) = t by rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one],
    show ((t ^ (2 : ℝ) : ℝ) : ℂ) = (t : ℂ) * (t : ℂ) by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; push_cast; ring]
  dsimp only [A_sh]; push_cast; field_simp; ring

/-- At integer order $\alpha = 3 > 2$, $m = 1, n = 2$, and $z^2 y''$
($a = ![0, 0, 1], s = ![0, 1]$), the $k = 4$ summand fails the ODE at $z = 1$. -/
theorem wright_integer_order_last_mode_fails_ode :
    let c : ℕ → ℂ := fun k ↦ if k = 4 then 1 else 0
    MeasureTheory.riemannLiouvilleDerivOrder (⌊(3 : ℝ)⌋₊ + 1) 3 0
        (eulerCauchyWrightSol 3 1 2 1 ![0, 1] c) 1 ≠
      ((1 ^ 1 : ℝ) : ℂ) *
        eulerCauchyOp 2 ![0, 0, 1] (eulerCauchyWrightSol 3 1 2 1 ![0, 1] c) 1 := by
  intro c
  have hfl : ⌊(3 : ℝ)⌋₊ = 3 := Nat.floor_eq_iff (by norm_num) |>.mpr (by norm_num)
  have hIcc : Finset.Icc 1 (⌊(3 : ℝ)⌋₊ + 1) = {1, 2, 3, 4} := by rw [hfl]; decide
  let A_sh : Fin 4 → ℂ × ℝ := ![(1, 1), (1, 1), (((3 / 4 : ℝ) : ℂ), 1), (((1 / 2 : ℝ) : ℂ), 1)]
  let B_sh : Fin 1 → ℂ × ℝ := ![(4, 4)]
  let A_mid : Fin 4 → ℂ × ℝ := ![(1, 1), (1, 1), (((7 / 4 : ℝ) : ℂ), 1), (((1 / 2 : ℝ) : ℂ), 1)]
  let A_rhs : Fin 4 → ℂ × ℝ := ![(1, 1), (1, 1), (((7 / 4 : ℝ) : ℂ), 1), (((3 / 2 : ℝ) : ℂ), 1)]
  have hΔ_sh : -1 < Complex.foxWrightIndex A_sh B_sh := by
    rw [Complex.foxWrightIndex_def, Fin.sum_univ_one, Fin.sum_univ_four]; norm_num [A_sh, B_sh]
  let perm4 : Equiv.Perm (Fin 4) :=
    ⟨![3, 2, 0, 1], ![2, 3, 1, 0], fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
  have hsol_eq : ∀ {z : ℝ}, 0 < z → eulerCauchyWrightSol 3 1 2 1 ![0, 1] c z =
      64 * (z ^ (4 - 1 : ℝ)) • Complex.foxWright A_sh B_sh (64 * ((z ^ (B_sh 0).2 : ℝ) : ℂ)) := by
    intro z hz; rw [eulerCauchyWrightSol_def, hIcc]
    have hsum4 : (∑ k ∈ ({1, 2, 3, 4} : Finset ℕ),
          c k * eulerCauchyWrightMode 3 1 2 1 ![0, 1] k z) =
        eulerCauchyWrightMode 3 1 2 1 ![0, 1] 4 z := by simp [c]
    have hA0 : eulerCauchyWrightUpperPairs 3 1 2 ![0, 1] 4 ∘ perm4 =
        Fin.cons (1, 1) (Fin.cons (0, 1) ![(((-1 / 4 : ℝ) : ℂ), 1), (((-1 / 2 : ℝ) : ℂ), 1)]) := by
      ext i <;> fin_cases i <;>
        simp [perm4, eulerCauchyWrightUpperA_def, Fin.snoc, Fin.append, Fin.addCases] <;> norm_num
    have hB0 : ![(((1 + 3 - ((4 : ℕ) : ℝ) : ℝ) : ℂ), (3 : ℝ) + (1 : ℕ))] = ![(0, 4)] := by
      ext j <;> fin_cases j <;> simp <;> norm_num
    have harg : ((1 * (3 + (1 : ℕ) : ℝ) ^ (1 + 2) * z ^ (3 + (1 : ℕ) : ℝ) : ℝ) : ℂ) =
        64 * ((z ^ (B_sh 0).2 : ℝ) : ℂ) := by norm_num [B_sh]
    rw [hsum4, eulerCauchyWrightMode_def, ← Complex.foxWright_comp_equiv_left perm4, hA0, hB0, harg,
      foxWright_cons_one_zero_shift ![(((-1 / 4 : ℝ) : ℂ), 1), (((-1 / 2 : ℝ) : ℂ), 1)]
        (fun i ↦ by fin_cases i <;> exact one_pos) 0 (by norm_num)
        (by rw [Complex.foxWrightIndex_def, Fin.sum_univ_one, Fin.sum_univ_four]; norm_num)]
    have hA1 : Fin.cons ((1 : ℂ), (1 : ℝ)) (Fin.cons (1, 1) (fun i : Fin 2 ↦
        ((![(((-1 / 4 : ℝ) : ℂ), (1 : ℝ)), (((-1 / 2 : ℝ) : ℂ), 1)] i).1 +
          (![(((-1 / 4 : ℝ) : ℂ), (1 : ℝ)), (((-1 / 2 : ℝ) : ℂ), 1)] i).2,
          (![(((-1 / 4 : ℝ) : ℂ), (1 : ℝ)), (((-1 / 2 : ℝ) : ℂ), 1)] i).2))) = A_sh :=
      funext fun i ↦ Fin.cases rfl (Fin.cases rfl fun j ↦ by
        rw [Fin.cons_succ, Fin.cons_succ]; fin_cases j <;> simp [A_sh] <;> norm_num) i
    have hB1 : ![((0 : ℂ) + (4 : ℝ), (4 : ℝ))] = B_sh := by ext j <;> fin_cases j <;> simp [B_sh]
    rw [hA1, hB1, Complex.real_smul, show z ^ (4 - 1 : ℝ) =
      z ^ (3 - ((4 : ℕ) : ℝ)) * z ^ (B_sh 0).2 by
        rw [← Real.rpow_add hz]; congr 1; norm_num [B_sh], Complex.ofReal_mul]; ring
  have hev : MeasureTheory.riemannLiouvilleIntegral (((4 : ℕ) : ℝ) - 3) 0
        (eulerCauchyWrightSol 3 1 2 1 ![0, 1] c) =ᶠ[𝓝 1]
      MeasureTheory.riemannLiouvilleIntegral (((4 : ℕ) : ℝ) - 3) 0
        (fun z ↦ 64 * ((z ^ (4 - 1 : ℝ)) • Complex.foxWright A_sh B_sh
          (64 * ((z ^ (B_sh 0).2 : ℝ) : ℂ)))) := by
    filter_upwards [Ioi_mem_nhds one_pos] with y _
    exact MeasureTheory.riemannLiouvilleIntegral_congr fun z hz ↦ hsol_eq hz.1
  have hlhs_val := Complex.riemannLiouvilleDerivOrder_rpow_mul_foxWright A_sh B_sh
    (fun i ↦ by fin_cases i <;> simp [A_sh]) (fun j ↦ by fin_cases j; norm_num [B_sh])
    rfl (b₀ := (4 : ℝ)) (by simp [B_sh]) (by norm_num) hΔ_sh (N := 4) (α_ord := 3)
    (by norm_num) (64 : ℂ) (m := 0) (fun _ h ↦ by omega) one_pos
  have hA_id : Fin.cons ((1 : ℂ), (1 : ℝ)) (fun i : Fin 3 ↦
      ((A_sh i.succ).1 + (0 : ℕ) * ((A_sh i.succ).2 : ℂ), (A_sh i.succ).2)) = A_sh := by
    ext i <;> fin_cases i <;> simp [A_sh]
  have hB_id : Fin.cons (((4 + (0 : ℕ) * (B_sh 0).2 - 3 : ℝ) : ℂ), (B_sh 0).2) (fun j : Fin 0 ↦
      ((B_sh j.succ).1 + (0 : ℕ) * ((B_sh j.succ).2 : ℂ), (B_sh j.succ).2)) = ![(1, 4)] := by
    ext j <;> fin_cases j <;> simp [B_sh]; norm_num
  have hlhs_eq : MeasureTheory.riemannLiouvilleDerivOrder (⌊(3 : ℝ)⌋₊ + 1) 3 0
        (eulerCauchyWrightSol 3 1 2 1 ![0, 1] c) 1 = 64 * Complex.foxWright A_sh ![(1, 4)] 64 := by
    rw [hfl, show (3 + 1 : ℕ) = 4 from rfl, MeasureTheory.riemannLiouvilleDerivOrder_def,
      hev.iteratedDeriv_eq 4, ← MeasureTheory.riemannLiouvilleDerivOrder_def,
      riemannLiouvilleDerivOrder_const_mul, hlhs_val, hA_id, hB_id]; simp [B_sh]
  let W : (Fin 4 → ℂ × ℝ) → ℝ → ℂ := fun A z ↦
    (z : ℂ) ^ (3 : ℂ) * Complex.foxWright A B_sh (64 * ((z ^ (4 : ℝ) : ℝ) : ℂ))
  have hW_eq : EqOn (eulerCauchyWrightSol 3 1 2 1 ![0, 1] c) (fun z ↦ 64 * W A_sh z) (Set.Ioi 0) :=
    fun z hz ↦ by
      rw [hsol_eq hz, Complex.real_smul, Complex.ofReal_cpow hz.le]; dsimp only [W]; norm_num [B_sh]
  have hfact : (Polynomial.eulerCauchyCharPoly 2 ![0, 0, 1]).map Complex.ofRealHom =
      Polynomial.C (1 : ℂ) *
        ∏ i : Fin 2, (Polynomial.X - Polynomial.C ((![0, 1] : Fin 2 → ℂ) i)) := by
    rw [Polynomial.eulerCauchyCharPoly_map, Polynomial.eulerCauchyCharPoly_def, Fin.sum_univ_three,
      Fin.prod_univ_two]; simp [Finset.prod_range_succ]
  have hcd : ContDiffOn ℝ 2 (eulerCauchyWrightSol 3 1 2 1 ![0, 1] c) (Set.Ioi 0) :=
    ((contDiffOn_const.mul (Complex.contDiffOn_cpow_mul_foxWright A_sh B_sh
      (fun i ↦ by fin_cases i <;> simp [A_sh]) (fun j ↦ by fin_cases j; norm_num [B_sh])
      hΔ_sh 3 64 4)).of_le (by norm_cast)).congr hW_eq
  have hstep1 : ∀ {z : ℝ}, 0 < z →
      Complex.realEulerLinearChain 1 ![0] (W A_sh) z = 4 * W A_mid z := by
    intro z hz
    have hchain0 : Complex.realEulerLinearChain 0 (Fin.init ![0]) (W A_sh) = W A_sh :=
      funext fun t ↦ Complex.realEulerLinearChain_zero _ _ t
    rw [Complex.realEulerLinearChain_succ, hchain0, Complex.realEulerDeriv_apply]
    have hsh := Complex.eulerShift_cpow_mul_foxWright A_sh B_sh
      (fun i ↦ by fin_cases i <;> simp [A_sh]) (fun j ↦ by fin_cases j; norm_num [B_sh])
      hΔ_sh 2 4 0 64 (α₀ := 4) (by norm_num) (fun k h0 ↦ by
        have hre := congrArg Complex.re h0; simp [A_sh] at hre
        linarith [k.cast_nonneg (α := ℝ)]) hz
    have hA2_val : A_sh 2 = (((3 / 4 : ℝ) : ℂ), 1) := rfl
    rw [show (A_sh 2).1 * ((4 : ℝ) : ℂ) / ((A_sh 2).2 : ℂ) - (4 : ℂ) * 0 = 3 by
        rw [hA2_val]; norm_num,
      show Function.update A_sh 2 ((A_sh 2).1 + 1, (A_sh 2).2) = A_mid by
        ext i <;> fin_cases i <;> simp [A_sh, A_mid]; norm_num] at hsh
    have hA2 : (A_sh 2).2 = 1 := rfl
    have hl0 : (![0] : Fin 1 → ℂ) (Fin.last 0) = 0 := rfl
    rw [hA2, Complex.ofReal_one, one_mul] at hsh
    rw [hl0]; dsimp only [W] at hsh ⊢; push_cast at hsh ⊢; linear_combination 4 * hsh
  have hev1 : Complex.realEulerLinearChain 1 (Fin.init ![0, 1]) (W A_sh) =ᶠ[𝓝 1]
      fun z ↦ 4 * W A_mid z := by
    filter_upwards [Ioi_mem_nhds one_pos] with z hz
    rw [show Fin.init (![0, 1] : Fin 2 → ℂ) = ![0] by ext i; fin_cases i; rfl]; exact hstep1 hz
  have hrhs_eq : ((1 ^ 1 : ℝ) : ℂ) *
        eulerCauchyOp 2 ![0, 0, 1] (eulerCauchyWrightSol 3 1 2 1 ![0, 1] c) 1 =
      64 * 16 * Complex.foxWright A_rhs B_sh 64 := by
    rw [eulerCauchyOp_eq_realEulerLinearChain ![0, 0, 1] 1 ![0, 1] hfact hcd one_pos,
      realEulerLinearChain_congr_Ioi 2 ![0, 1] hW_eq one_pos, realEulerLinearChain_const_mul,
      Complex.realEulerLinearChain_succ, Complex.realEulerDeriv_apply, hev1.deriv_eq,
      deriv_const_mul_field', show Fin.init (![0, 1] : Fin 2 → ℂ) = ![0] by
        ext i; fin_cases i; rfl, hstep1 one_pos]
    have hsh2 := Complex.eulerShift_cpow_mul_foxWright A_mid B_sh
      (fun i ↦ by fin_cases i <;> simp [A_mid]) (fun j ↦ by fin_cases j; norm_num [B_sh])
      (by rw [Complex.foxWrightIndex_def, Fin.sum_univ_one, Fin.sum_univ_four]
          norm_num [A_mid, B_sh]) 3 4 (-1 / 4) 64 (α₀ := 4) (by norm_num) (fun k h0 ↦ by
        have hre := congrArg Complex.re h0; simp [A_mid] at hre
        linarith [k.cast_nonneg (α := ℝ)]) one_pos
    have hA3_val : A_mid 3 = (((1 / 2 : ℝ) : ℂ), 1) := rfl
    rw [show (A_mid 3).1 * ((4 : ℝ) : ℂ) / ((A_mid 3).2 : ℂ) - (4 : ℂ) * (-1 / 4) = 3 by
        rw [hA3_val]; norm_num,
      show Function.update A_mid 3 ((A_mid 3).1 + 1, (A_mid 3).2) = A_rhs by
        ext i <;> fin_cases i <;> simp [A_mid, A_rhs]; norm_num] at hsh2
    have hA3 : (A_mid 3).2 = 1 := rfl
    rw [hA3, Complex.ofReal_one, one_mul] at hsh2
    dsimp only [W] at hsh2 ⊢
    have hstep2 : (1 : ℂ) * (4 * deriv (W A_mid) 1) -
        (![0, 1] : Fin 2 → ℂ) (Fin.last 1) * (4 * W A_mid 1) = 16 * W A_rhs 1 := by
      have hl : (![0, 1] : Fin 2 → ℂ) (Fin.last 1) = 1 := rfl
      rw [hl]; dsimp only [W]; push_cast at hsh2 ⊢; linear_combination 16 * hsh2
    change ((1 ^ 1 : ℝ) : ℂ) * ((1 : ℂ) * (64 * ((1 : ℂ) * (4 * deriv (W A_mid) 1) -
      (![0, 1] : Fin 2 → ℂ) (Fin.last 1) * (4 * W A_mid 1)))) = _
    rw [hstep2]; dsimp only [W]; norm_num; ring
  have hsh := foxWright_one_beta_shift ![(((3 / 4 : ℝ) : ℂ), (1 : ℝ)), (((1 / 2 : ℝ) : ℂ), 1)]
    (fun i ↦ by fin_cases i <;> exact one_pos) (β₀ := 4) (by norm_num)
    (by rw [Complex.foxWrightIndex_def, Fin.sum_univ_one, Fin.sum_univ_four]; norm_num) (64 : ℂ)
  have hA_sh_eq : Fin.cons ((1 : ℂ), (1 : ℝ)) (Fin.cons (1, 1)
      ![(((3 / 4 : ℝ) : ℂ), (1 : ℝ)), (((1 / 2 : ℝ) : ℂ), 1)]) = A_sh :=
    funext fun i ↦ Fin.cases rfl (Fin.cases rfl fun j ↦ by
      rw [Fin.cons_succ, Fin.cons_succ]; fin_cases j <;> simp [A_sh]) i
  have hA_rhs_eq : Fin.cons ((1 : ℂ), (1 : ℝ)) (Fin.cons (1, 1) (fun i : Fin 2 ↦
      ((![(((3 / 4 : ℝ) : ℂ), (1 : ℝ)), (((1 / 2 : ℝ) : ℂ), 1)] i).1 +
        (![(((3 / 4 : ℝ) : ℂ), (1 : ℝ)), (((1 / 2 : ℝ) : ℂ), 1)] i).2,
        (![(((3 / 4 : ℝ) : ℂ), (1 : ℝ)), (((1 / 2 : ℝ) : ℂ), 1)] i).2))) = A_rhs :=
    funext fun i ↦ Fin.cases rfl (Fin.cases rfl fun j ↦ by
      rw [Fin.cons_succ, Fin.cons_succ]; fin_cases j <;> simp [A_rhs] <;> norm_num) i
  have hB_sh_eq : ![(((4 : ℝ) : ℂ), (4 : ℝ))] = B_sh := by ext j <;> fin_cases j <;> simp [B_sh]
  rw [hA_sh_eq, hA_rhs_eq, hB_sh_eq] at hsh
  rw [hlhs_eq, hrhs_eq, hsh]; norm_num; intro h_eq
  have h0_eq : ((64 * (Real.Gamma (3 / 4) * Real.Gamma (1 / 2)) : ℝ) : ℂ) = 0 := by
    rw [Complex.ofReal_mul, Complex.ofReal_mul, ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal]
    push_cast at h_eq ⊢
    linear_combination h_eq
  linarith [Complex.ofReal_injective (by simpa using h0_eq :
    ((64 * (Real.Gamma (3 / 4) * Real.Gamma (1 / 2)) : ℝ) : ℂ) = ((0 : ℝ) : ℂ)),
    mul_pos (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 4))
      (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2))]

/-! ### 3. Proposition 1 Proof Discrepancies (`main.tex:331, 336, 345-357, 366-375`) -/

/-- Counterexample for the $(\alpha + n)^{m + n}$ typo in Proposition 1(1) (`main.tex:331, 336`) at
$\alpha = 1, m = 1, n = 2, a = ![0, 3, 1], s = ![0, -2], c_1 = 1, z = 1$. -/
theorem prop1_part1_alpha_add_n_typo_counterexample :
    let A_p : Fin 1 → ℂ := fun _ ↦ 2
    let α_p : Fin 1 → ℝ := fun _ ↦ 2
    let B_p : Fin 3 → ℂ := ![1, 2, ((3 / 2 : ℝ) : ℂ)]
    let β_p : Fin 3 → ℝ := fun _ ↦ 1
    (MeasureTheory.riemannLiouvilleDerivOrder (⌊(1 : ℝ)⌋₊ + 1) 1 0
        (eulerCauchyFoxHSol 1 1 2 1 ![0, -2] 1) 1 =
      ((1 ^ 1 : ℝ) : ℂ) * eulerCauchyOp 2 ![0, 3, 1] (eulerCauchyFoxHSol 1 1 2 1 ![0, -2] 1) 1) ∧
    (((1 + 2 : ℝ) ^ (1 + 2) : ℝ) : ℂ) * Complex.foxHAuto 3 0 1 3 A_p α_p B_p β_p (1 / 8 : ℂ) ≠
      (((1 + 1 : ℝ) ^ (1 + 2) : ℝ) : ℂ) * Complex.foxHAuto 3 0 1 3 A_p α_p B_p β_p (1 / 8 : ℂ) ∧
    (((1 + 2 : ℝ) ^ (1 + 2) : ℝ) : ℂ) *
        Complex.foxHContour 3 0 1 3 A_p α_p B_p β_p (-1) (1 / 8 : ℂ) ≠
      (((1 + 1 : ℝ) ^ (1 + 2) : ℝ) : ℂ) *
        Complex.foxHContour 3 0 1 3 A_p α_p B_p β_p (-1) (1 / 8 : ℂ) := by
  intro A_p α_p B_p β_p
  have hfact : (Polynomial.eulerCauchyCharPoly 2 ![0, 3, 1]).map Complex.ofRealHom =
      Polynomial.C (1 : ℂ) *
        ∏ i : Fin 2, (Polynomial.X - Polynomial.C ((![0, -2] : Fin 2 → ℂ) i)) := by
    rw [Polynomial.eulerCauchyCharPoly_map, Polynomial.eulerCauchyCharPoly_def, Fin.sum_univ_three,
      Fin.prod_univ_two]; simp [Finset.prod_range_succ, map_ofNat, map_neg]; ring
  have hode := eulerCauchyFoxHSol_solves_ode (α := 1) (m := 1) (n := 2) one_pos (by norm_num)
    ![0, 3, 1] one_pos ![0, -2] hfact 1 one_pos
  have hα : ∀ i : Fin 1, 0 < α_p i := fun _ ↦ by norm_num [α_p]
  have hβ : ∀ j : Fin 3, 0 < β_p j := fun _ ↦ one_pos
  have hω : 0 < Real.foxHOmega 3 0 1 3 α_p β_p := by
    have hlt : Finset.univ.filter (fun j : Fin 3 ↦ j.1 < 3) = Finset.univ := by ext j; simp
    have hge : Finset.univ.filter (fun j : Fin 3 ↦ 3 ≤ j.1) = ∅ := by
      ext j; simp [not_le.mpr j.isLt]
    rw [Real.foxHOmega_zero_left, hlt, hge, Finset.sum_empty]; norm_num [α_p, β_p]
  have hγ : (-1 : ℝ) ∈ Real.foxHStrip 3 0 1 3 A_p α_p B_p β_p := by
    rw [Real.foxHStrip_zero_left]; intro j _; fin_cases j <;> norm_num [B_p, β_p]
  have hcon : Complex.foxHAuto 3 0 1 3 A_p α_p B_p β_p (1 / 8 : ℂ) =
      Complex.foxHContour 3 0 1 3 A_p α_p B_p β_p (-1) (1 / 8 : ℂ) := by
    rw [show (1 / 8 : ℂ) = ((1 / 8 : ℝ) : ℂ) by norm_num]
    exact Complex.foxH_eq_foxHContour hα hβ (by norm_num)
      (by rw [Complex.arg_ofReal_of_nonneg (by norm_num), abs_zero]; positivity) hγ
  have hne0 : Complex.foxHAuto 3 0 1 3 A_p α_p B_p β_p (1 / 8 : ℂ) ≠ 0 := by
    have hsh := Complex.cpow_mul_foxH (a := A_p) (b := B_p) hα hβ hω ⟨-1, hγ⟩ (z := 1 / 8)
      (by norm_num) (-1 / 2 : ℂ)
    have hperm := Complex.foxH_comp_perm (m := 3) (l := 0)
      (fun _ : Fin 1 ↦ (1 : ℂ)) α_p (fun j : Fin 3 ↦ B_p j + (-1 / 2 : ℂ) * (β_p j : ℂ)) β_p
      (σp := Equiv.refl _) (σq := Equiv.swap 1 2) (fun _ ↦ Iff.rfl)
      (fun j ↦ ⟨fun _ ↦ j.isLt, fun _ ↦ (Equiv.swap 1 2 j).isLt⟩) ((1 / 8 : ℝ) : ℂ)
    have hgauss := Complex.foxH_gauss_reduction_zero_left (m := 1) (p := 0) (q := 1) (r := 2)
      (a := Fin.elim0) (α := Fin.elim0) (b := fun _ ↦ ((3 / 2 : ℝ) : ℂ)) (β := fun _ ↦ 1)
      (fun i ↦ i.elim0) (fun _ ↦ one_pos) (by
        have hlt : Finset.univ.filter (fun j : Fin 1 ↦ j.1 < 1) = {0} := by ext j; fin_cases j; simp
        have hge : Finset.univ.filter (fun j : Fin 1 ↦ 1 ≤ j.1) = ∅ := by ext j; fin_cases j; simp
        rw [Real.foxHOmega_zero_left, hlt, hge]; norm_num) (by norm_num) (z := 1 / 8) (by norm_num)
    rw [show ((2 : ℕ) : ℂ) = 2 by norm_num, show ((2 : ℕ) : ℝ) = 2 by norm_num] at hgauss
    have hca : Complex.foxHAuto 3 0 1 3 (Fin.snoc Fin.elim0 (1 : ℂ))
          (Fin.snoc Fin.elim0 (2 : ℝ))
          (Fin.append (fun j : Fin 2 ↦ ((j.1 + 1 : ℕ) : ℂ) / (2 : ℂ))
            (fun _ : Fin 1 ↦ ((3 / 2 : ℝ) : ℂ)))
          (Fin.append (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ : Fin 1 ↦ (1 : ℝ)))
          ((1 / 8 : ℝ) : ℂ) =
        Complex.foxHAuto (1 + 2) 0 (0 + 1) (2 + 1) (Fin.snoc Fin.elim0 (1 : ℂ))
          (Fin.snoc Fin.elim0 (2 : ℝ))
          (Fin.append (fun j : Fin 2 ↦ ((j.1 + 1 : ℕ) : ℂ) / (2 : ℂ))
            (fun _ : Fin 1 ↦ ((3 / 2 : ℝ) : ℂ)))
          (Fin.append (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ : Fin 1 ↦ (1 : ℝ)))
          ((1 / 8 : ℝ) : ℂ) := by
      exact Complex.foxH_cast (m₁ := 3) (m₂ := 1 + 2) (l₁ := 0) (l₂ := 0) (p₁ := 1) (p₂ := 0 + 1)
        (q₁ := 3) (q₂ := 2 + 1) rfl rfl rfl rfl (Fin.snoc Fin.elim0 (1 : ℂ))
        (Fin.snoc Fin.elim0 (2 : ℝ))
        (Fin.append (fun j : Fin 2 ↦ ((j.1 + 1 : ℕ) : ℂ) / (2 : ℂ))
          (fun _ : Fin 1 ↦ ((3 / 2 : ℝ) : ℂ)))
        (Fin.append (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ : Fin 1 ↦ (1 : ℝ))) ((1 / 8 : ℝ) : ℂ)
    have hred : ((1 / 8 : ℝ) : ℂ) ^ (-1 / 2 : ℂ) *
          Complex.foxHAuto 3 0 1 3 A_p α_p B_p β_p (1 / 8 : ℂ) =
        ((2 * Real.pi : ℝ) : ℂ) ^ (((2 : ℂ) - 1) / 2) / ((Real.sqrt 2 : ℝ) : ℂ) *
          (((1 / 2 : ℝ) ^ (3 / 2 : ℝ) * Real.exp (-(1 / 2)) : ℝ) : ℂ) := by
      rw [show (1 / 8 : ℂ) = ((1 / 8 : ℝ) : ℂ) by norm_num, hsh,
        show (fun i : Fin 1 ↦ A_p i + (-1 / 2 : ℂ) * (α_p i : ℂ)) = fun _ ↦ 1 by
          ext i; simp [A_p, α_p]; norm_num, ← hperm,
        show (fun _ : Fin 1 ↦ (1 : ℂ)) ∘ Equiv.refl _ = Fin.snoc Fin.elim0 1 by
          ext i; fin_cases i; simp [Fin.snoc],
        show α_p ∘ Equiv.refl _ = Fin.snoc Fin.elim0 (2 : ℝ) by
          ext i; fin_cases i; simp [α_p, Fin.snoc],
        show (fun j : Fin 3 ↦ B_p j + (-1 / 2 : ℂ) * (β_p j : ℂ)) ∘ Equiv.swap 1 2 =
          Fin.append (fun j : Fin 2 ↦ ((j.1 + 1 : ℕ) : ℂ) / (2 : ℂ))
            (fun _ : Fin 1 ↦ ((3 / 2 : ℝ) : ℂ)) by
          ext j; fin_cases j <;>
            simp [B_p, β_p, Fin.append, Fin.addCases, Equiv.swap_apply_def] <;> norm_num,
        show β_p ∘ Equiv.swap 1 2 =
          Fin.append (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ : Fin 1 ↦ (1 : ℝ)) by
          ext j; fin_cases j <;> simp [β_p, Fin.append, Fin.addCases], hca, hgauss,
        show (((2 : ℝ) ^ 2 * (1 / 8 : ℝ) : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        Complex.foxH_zero_one_ofReal_eq (3 / 2) (by norm_num)]
    intro h0; rw [h0, mul_zero] at hred
    have hne_rhs : ((2 * Real.pi : ℝ) : ℂ) ^ (((2 : ℂ) - 1) / 2) / ((Real.sqrt 2 : ℝ) : ℂ) *
        (((1 / 2 : ℝ) ^ (3 / 2 : ℝ) * Real.exp (-(1 / 2)) : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero (div_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr
        (by positivity)))) (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr two_pos).ne'))
        (Complex.ofReal_ne_zero.mpr (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
          (Real.exp_pos _)).ne')
    exact hne_rhs hred.symm
  refine ⟨hode, ?_, ?_⟩
  · intro h; norm_num at h; exact hne0 h
  · rw [← hcon]; intro h; norm_num at h; exact hne0 h

/-- Counterexample for the undefined prefactor `b_0` in Proposition 1(2)'s proof
(`main.tex:366, 371, 375`) at $\alpha = 5/2, m = 1, n = 2, s = ![0, 1], k = 1$. -/
theorem prop1_part2_spurious_b0_counterexample :
    let A_sh : Fin 4 → ℂ × ℝ := ![((10 / 7 : ℝ), 1), ((8 / 7 : ℝ), 1), ((12 / 7 : ℝ), 1), (1, 1)]
    let B_sh : Fin 1 → ℂ × ℝ := ![((7 / 2 : ℝ), 7 / 2)]
    let A_pr2 : Fin 5 → ℂ × ℝ :=
      ![(1, 1), ((10 / 7 : ℝ), 1), ((8 / 7 : ℝ), 1), ((12 / 7 : ℝ), 1), (2, 1)]
    let B_pr2 : Fin 2 → ℂ × ℝ := ![(2, 1), ((7 / 2 : ℝ), 7 / 2)]
    let w : ℂ := ((1 * (5 / 2 + (1 : ℕ) : ℝ) ^ (1 + 2) * (1 : ℝ) ^ (5 / 2 + (1 : ℕ) : ℝ) : ℝ) : ℂ)
    (MeasureTheory.riemannLiouvilleDerivOrder (⌊(5 / 2 : ℝ)⌋₊ + 1) (5 / 2) 0
        (eulerCauchyWrightMode (5 / 2) 1 2 1 ![0, 1] 1) 1 =
      w * Complex.foxWright A_sh B_sh w ∧
      Complex.foxWright A_pr2 B_pr2 w = Complex.foxWright A_sh B_sh w) ∧
    ∀ b₀ : ℂ, b₀ ≠ 1 →
      b₀ * (w * Complex.foxWright A_pr2 B_pr2 w) ≠
        MeasureTheory.riemannLiouvilleDerivOrder (⌊(5 / 2 : ℝ)⌋₊ + 1) (5 / 2) 0
          (eulerCauchyWrightMode (5 / 2) 1 2 1 ![0, 1] 1) 1 := by
  intro A_sh B_sh A_pr2 B_pr2 w
  have hw_eq : w = (343 / 8 : ℂ) := by dsimp [w]; norm_num [Real.one_rpow]
  let A₀ : Fin 4 → ℂ × ℝ :=
    ![(1, 1), (((3 / 7 : ℝ) : ℂ), 1), (((1 / 7 : ℝ) : ℂ), 1), (((5 / 7 : ℝ) : ℂ), 1)]
  let B₀ : Fin 1 → ℂ × ℝ := ![(((5 / 2 : ℝ) : ℂ), 7 / 2)]
  let perm4 : Equiv.Perm (Fin 4) :=
    ⟨![3, 0, 1, 2], ![1, 2, 3, 0], fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
  have hmode : eulerCauchyWrightMode (5 / 2) 1 2 1 ![0, 1] 1 =
      fun t : ℝ ↦ (t ^ ((5 / 2 : ℝ) - 1)) •
        Complex.foxWright A₀ B₀ (w * ((t ^ (B₀ 0).2 : ℝ) : ℂ)) := by
    ext t
    rw [eulerCauchyWrightMode_def, Complex.real_smul, ← Complex.foxWright_comp_equiv_left perm4]
    have hA : eulerCauchyWrightUpperPairs (5 / 2) 1 2 ![0, 1] 1 ∘ perm4 = A₀ := by
      ext i <;> fin_cases i <;>
        simp [perm4, eulerCauchyWrightUpperA_def, A₀, Fin.snoc, Fin.append, Fin.addCases] <;>
        norm_num
    have hB : ![(((1 + 5 / 2 - ((1 : ℕ) : ℝ) : ℝ) : ℂ), (5 / 2 : ℝ) + (1 : ℕ))] = B₀ := by
      ext j <;> fin_cases j <;> simp [B₀]; norm_num
    rw [hA, hB]; norm_num [w, B₀]
  have hΔ₀ : -1 < Complex.foxWrightIndex A₀ B₀ := by
    rw [Complex.foxWrightIndex_def, Fin.sum_univ_one, Fin.sum_univ_four]; norm_num [A₀, B₀]
  have hfl : ⌊(5 / 2 : ℝ)⌋₊ = 2 := Nat.floor_eq_iff (by norm_num) |>.mpr (by norm_num)
  have hrl := Complex.riemannLiouvilleDerivOrder_rpow_mul_foxWright A₀ B₀
    (fun i ↦ by fin_cases i <;> norm_num [A₀]) (fun j ↦ by fin_cases j; norm_num [B₀])
    rfl (b₀ := (5 / 2 : ℝ)) (by simp [B₀]) (by norm_num) hΔ₀ (N := 3) (α_ord := 5 / 2)
    (by norm_num) w (m := 1) (fun k hk ↦ ⟨0, (by obtain rfl : k = 0 := (by omega); simp)⟩)
    one_pos
  have hA_sh : Fin.cons ((1 : ℂ), (1 : ℝ))
        (fun i : Fin 3 ↦ ((A₀ i.succ).1 + (1 : ℕ) * ((A₀ i.succ).2 : ℂ), (A₀ i.succ).2)) =
      A_sh ∘ perm4 :=
    funext fun i ↦ Fin.cases rfl (fun j : Fin 3 ↦ by
      rw [Fin.cons_succ]; fin_cases j <;> simp [A₀, A_sh, perm4] <;> norm_num) i
  have hB_sh : Fin.cons (((5 / 2 + (1 : ℕ) * (B₀ 0).2 - 5 / 2 : ℝ) : ℂ), (B₀ 0).2)
        (fun j : Fin 0 ↦ ((B₀ j.succ).1 + (1 : ℕ) * ((B₀ j.succ).2 : ℂ), (B₀ j.succ).2)) =
      B_sh := by ext j <;> fin_cases j <;> simp [B₀, B_sh]
  have hrl_eq : MeasureTheory.riemannLiouvilleDerivOrder (⌊(5 / 2 : ℝ)⌋₊ + 1) (5 / 2) 0
        (eulerCauchyWrightMode (5 / 2) 1 2 1 ![0, 1] 1) 1 = w * Complex.foxWright A_sh B_sh w := by
    rw [hmode, hfl, show (2 + 1 : ℕ) = 3 from rfl, hrl, hA_sh, hB_sh,
      Complex.foxWright_comp_equiv_left perm4]; simp [B₀]
  have hpr2_eq : Complex.foxWright A_pr2 B_pr2 w = Complex.foxWright A_sh B_sh w := by
    rw [← Complex.foxWright_comp_equiv_left (Equiv.swap 0 4)]
    have hA : A_pr2 ∘ Equiv.swap 0 4 = Fin.cons (2, 1) A_sh :=
      funext fun i ↦ Fin.cases rfl (fun j : Fin 4 ↦ by
        rw [Fin.cons_succ]; fin_cases j <;> rfl) i
    have hB : B_pr2 = Fin.cons (2, 1) B_sh := by ext j <;> fin_cases j <;> simp [B_pr2, B_sh]
    rw [hA, hB]
    exact Complex.foxWright_cons_cancel (fun n ↦ Complex.Gamma_ne_zero_of_re_pos (by
      simp only [Complex.ofReal_one, one_mul, Complex.add_re, Complex.re_ofNat,
        Complex.natCast_re]
      positivity)) _ _ w
  refine ⟨⟨hrl_eq, hpr2_eq⟩, fun b₀ hb₀ heq ↦ ?_⟩
  let A_shR : Fin 4 → ℝ × ℝ := ![(10 / 7, 1), (8 / 7, 1), (12 / 7, 1), (1, 1)]
  let B_shR : Fin 1 → ℝ × ℝ := ![(7 / 2, 7 / 2)]
  have hpos : 0 < Real.foxWright A_shR B_shR (343 / 8) :=
    real_foxWright_pos_of_pos A_shR B_shR (fun i ↦ by fin_cases i <;> norm_num [A_shR])
      (fun i ↦ by fin_cases i <;> norm_num [A_shR]) (fun j ↦ by fin_cases j; norm_num [B_shR])
      (fun j ↦ by fin_cases j; norm_num [B_shR]) (by
        rw [Real.foxWrightIndex_def, Fin.sum_univ_one, Fin.sum_univ_four]; norm_num [A_shR, B_shR])
      (by norm_num)
  have hA_eq : A_sh = pairC A_shR := by ext i <;> fin_cases i <;> simp [A_sh, A_shR]
  have hB_eq : B_sh = pairC B_shR := by ext j <;> fin_cases j <;> simp [B_sh, B_shR]
  rw [hpr2_eq, hrl_eq, hw_eq, hA_eq, hB_eq, show (343 / 8 : ℂ) = ((343 / 8 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_foxWright A_shR B_shR (343 / 8)] at heq
  exact hb₀ (mul_right_cancel₀ (mul_ne_zero (by norm_num : (343 / 8 : ℂ) ≠ 0)
    (Complex.ofReal_ne_zero.mpr hpos.ne')) (by simpa [mul_assoc] using heq))

/-- Validity of the $\alpha$-rescaled Euler shift (`main.tex:345-349`) away from upper Gamma poles,
paired with its quantitative failure at $\alpha = 3, m = 1, n = 1, s = ![2], k = 1$. -/
theorem prop1_part2_alpha_euler_chain_valid_and_pole_counterexample :
    (∀ {α : ℝ} {m n : ℕ} (_hα : (n : ℝ) < α) (a_top : ℝ) (s : Fin n → ℂ) (k : ℕ) (l : Fin n)
      (_hs_pole : ∀ r : ℕ, (((α - (k : ℝ) : ℝ) : ℂ) - s l) / ((α + (m : ℝ) : ℝ) : ℂ) + (r : ℂ) ≠ 0)
      {z : ℝ} (_hz : 0 < z),
      ((1 / α : ℝ) : ℂ) * (z : ℂ) * deriv (eulerCauchyWrightMode α m n a_top s k) z -
          (s l / (α : ℂ)) * eulerCauchyWrightMode α m n a_top s k z =
        (((α + (m : ℝ)) / α : ℝ) : ℂ) * ((z ^ (α - (k : ℝ)) : ℝ) : ℂ) *
          Complex.foxWright
            (Function.update (eulerCauchyWrightUpperPairs α m n s k)
              (Fin.castSucc (Fin.castAdd m l))
              ((eulerCauchyWrightUpperPairs α m n s k (Fin.castSucc (Fin.castAdd m l))).1 + 1, 1))
            ![(((1 + α - (k : ℝ) : ℝ) : ℂ), α + (m : ℝ))]
            ((a_top * (α + (m : ℝ)) ^ (m + n) * z ^ (α + (m : ℝ)) : ℝ) : ℂ)) ∧
    ((((3 - (1 : ℕ) : ℝ) : ℂ) - (![2] : Fin 1 → ℂ) 0) / ((3 + (1 : ℕ) : ℝ) : ℂ) = 0 ∧
      (((1 / 3 : ℝ) : ℂ) * (1 : ℂ) * deriv (eulerCauchyWrightMode 3 1 1 1 ![2] 1) 1 -
          ((![2] : Fin 1 → ℂ) 0 / (3 : ℂ)) * eulerCauchyWrightMode 3 1 1 1 ![2] 1 1) ≠
        (((3 + (1 : ℕ)) / 3 : ℝ) : ℂ) * ((1 ^ (3 - (1 : ℕ) : ℝ) : ℝ) : ℂ) *
          Complex.foxWright ![(1, 1), ((3 / 4 : ℝ), 1), (1, 1)] ![(3, 4)]
            ((1 * (3 + (1 : ℕ) : ℝ) ^ (1 + 1) * 1 ^ (3 + (1 : ℕ) : ℝ) : ℝ) : ℂ)) := by
  refine ⟨?_, ?_⟩
  · intro α m n hα a_top s k l hs_pole z hz
    have hα_pos : 0 < α := lt_of_le_of_lt (Nat.cast_nonneg n) hα
    have hαm : 0 < α + (m : ℝ) := by positivity
    let A₀ := eulerCauchyWrightUpperPairs α m n s k
    let B₀ : Fin 1 → ℂ × ℝ := ![(((1 + α - (k : ℝ) : ℝ) : ℂ), α + (m : ℝ))]
    let c_w : ℂ := ((a_top * (α + (m : ℝ)) ^ (m + n) : ℝ) : ℂ)
    let idx : Fin ((n + m) + 1) := Fin.castSucc (Fin.castAdd m l)
    have hA_idx : A₀ idx = ((((α - (k : ℝ) : ℝ) : ℂ) - s l) / ((α + (m : ℝ) : ℝ) : ℂ), 1) := by
      simp [A₀, idx, eulerCauchyWrightUpperA_def]
    have hΔ : -1 < Complex.foxWrightIndex A₀ B₀ := by
      rw [Complex.foxWrightIndex_def, Fin.sum_univ_one]
      simp only [Matrix.cons_val_zero, A₀, B₀, eulerCauchyWrightUpperPairs_apply, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
      linarith
    have hsh := Complex.eulerShift_cpow_mul_foxWright A₀ B₀
      (fun i ↦ by dsimp [A₀]; rw [eulerCauchyWrightUpperPairs_apply]; exact one_pos)
      (fun j ↦ by fin_cases j; exact hαm) hΔ idx (α + (m : ℝ)) (-s l / (α : ℂ)) c_w
      (Complex.ofReal_ne_zero.mpr hα_pos.ne') (fun r ↦ by rw [hA_idx]; simpa using hs_pole r) hz
    have hexp : (A₀ idx).1 * ((α + (m : ℝ) : ℝ) : ℂ) / ((A₀ idx).2 : ℂ) -
        (α : ℂ) * (-s l / (α : ℂ)) = ((α - (k : ℝ) : ℝ) : ℂ) := by
      rw [hA_idx]; dsimp only
      rw [Complex.ofReal_one, div_one, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hαm.ne'),
        mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hα_pos.ne')]; ring
    have hfun : eulerCauchyWrightMode α m n a_top s k =ᶠ[𝓝 z]
        fun t ↦ (t : ℂ) ^ ((α - (k : ℝ) : ℝ) : ℂ) *
          Complex.foxWright A₀ B₀ (c_w * ((t ^ (α + (m : ℝ)) : ℝ) : ℂ)) := by
      filter_upwards [Ioi_mem_nhds hz] with t ht
      rw [eulerCauchyWrightMode_def, Complex.ofReal_cpow (mem_Ioi.mp ht).le, Complex.ofReal_mul]
    rw [hexp, Complex.ofReal_cpow hz.le, hA_idx] at hsh
    dsimp only at hsh; rw [Complex.ofReal_one, one_mul] at hsh
    rw [hfun.deriv_eq, hfun.eq_of_nhds,
      show eulerCauchyWrightUpperPairs α m n s k = A₀ from rfl,
      show Fin.castSucc (Fin.castAdd m l) = idx from rfl, hA_idx]
    dsimp only; push_cast [c_w] at hsh ⊢
    rw [Complex.ofReal_cpow hz.le, Complex.ofReal_cpow hz.le]
    dsimp only [B₀] at hsh ⊢; push_cast at hsh ⊢; linear_combination hsh
  · refine ⟨by norm_num, ?_⟩
    let A_sh : Fin 3 → ℂ × ℝ := ![(1, 1), (1, 1), (((7 / 4 : ℝ) : ℂ), 1)]
    let B_sh : Fin 1 → ℂ × ℝ := ![(7, 4)]
    have hΔ_sh : -1 < Complex.foxWrightIndex A_sh B_sh := by
      rw [Complex.foxWrightIndex_def, Fin.sum_univ_one, Fin.sum_univ_three]; norm_num [A_sh, B_sh]
    let perm3 : Equiv.Perm (Fin 3) :=
      ⟨![2, 0, 1], ![1, 2, 0], fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
    have hev : eulerCauchyWrightMode 3 1 1 1 ![2] 1 =ᶠ[𝓝 1] fun t : ℝ ↦
        16 * ((t : ℂ) ^ (6 : ℂ) * Complex.foxWright A_sh B_sh (16 * ((t ^ (4 : ℝ) : ℝ) : ℂ))) := by
      filter_upwards [Ioi_mem_nhds one_pos] with t ht
      have ht_pos : 0 < t := mem_Ioi.mp ht
      have hA : eulerCauchyWrightUpperPairs 3 1 1 ![2] 1 ∘ perm3 =
          Fin.cons (1, 1) (Fin.cons (0, 1) ![(((3 / 4 : ℝ) : ℂ), (1 : ℝ))]) := by
        ext i <;> fin_cases i <;>
          simp [perm3, eulerCauchyWrightUpperA_def, Fin.snoc, Fin.append, Fin.addCases] <;>
          norm_num
      have hB : ![(((1 + 3 - ((1 : ℕ) : ℝ) : ℝ) : ℂ), (3 : ℝ) + (1 : ℕ))] = ![(3, 4)] := by
        ext j <;> fin_cases j <;> simp; norm_num
      have harg : ((1 * (3 + (1 : ℕ) : ℝ) ^ (1 + 1) * t ^ (3 + (1 : ℕ) : ℝ) : ℝ) : ℂ) =
          16 * ((t ^ (4 : ℝ) : ℝ) : ℂ) := by
        rw [show (3 + (1 : ℕ) : ℝ) = (4 : ℝ) by norm_num]; norm_num
      rw [eulerCauchyWrightMode_def, ← Complex.foxWright_comp_equiv_left perm3, hA, hB, harg]
      rw [foxWright_cons_one_zero_shift ![(((3 / 4 : ℝ) : ℂ), (1 : ℝ))]
          (fun i ↦ by fin_cases i; exact one_pos) 3 (by norm_num)
          (by rw [Complex.foxWrightIndex_def, Fin.sum_univ_one, Fin.sum_univ_three]
              simp; norm_num)]
      have hA1 : Fin.cons ((1 : ℂ), (1 : ℝ)) (Fin.cons (1, 1) (fun i : Fin 1 ↦
          ((![(((3 / 4 : ℝ) : ℂ), (1 : ℝ))] i).1 + (![(((3 / 4 : ℝ) : ℂ), (1 : ℝ))] i).2,
            (![(((3 / 4 : ℝ) : ℂ), (1 : ℝ))] i).2))) = A_sh :=
        funext fun i ↦ Fin.cases rfl (Fin.cases rfl fun j ↦ by
          rw [Fin.cons_succ, Fin.cons_succ]; fin_cases j; simp [A_sh]; norm_num) i
      have hB1 : ![((3 : ℂ) + (4 : ℝ), (4 : ℝ))] = B_sh := by
        ext j <;> fin_cases j <;> simp [B_sh]; norm_num
      rw [hA1, hB1, Complex.ofReal_cpow ht_pos.le, Complex.ofReal_cpow ht_pos.le,
        show (6 : ℂ) = (((3 - ((1 : ℕ) : ℝ) : ℝ) : ℂ) + ((4 : ℝ) : ℂ)) by norm_num,
        Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht_pos.ne')]; ring
    have hsh := Complex.eulerShift_cpow_mul_foxWright A_sh B_sh
      (fun i ↦ by fin_cases i <;> simp [A_sh]) (fun j ↦ by fin_cases j; norm_num [B_sh])
      hΔ_sh 0 4 (-2 / 3) 16 (α₀ := 3) (by norm_num)
      (fun k h0 ↦ by have h := congrArg Complex.re h0; simp [A_sh] at h; linarith) one_pos
    let A_upd : Fin 3 → ℂ × ℝ := ![(2, 1), (1, 1), (((7 / 4 : ℝ) : ℂ), 1)]
    have hupd : Function.update A_sh 0 ((A_sh 0).1 + 1, (A_sh 0).2) = A_upd := by
      ext i <;> fin_cases i <;> simp [A_sh, A_upd]; norm_num
    rw [show (A_sh 0).1 * ((4 : ℝ) : ℂ) / ((A_sh 0).2 : ℂ) - (3 : ℂ) * (-2 / 3) = 6 by
      simp [A_sh]; norm_num, hupd] at hsh
    have hlhs : ((1 / 3 : ℝ) : ℂ) * (1 : ℂ) * deriv (eulerCauchyWrightMode 3 1 1 1 ![2] 1) 1 -
          ((![2] : Fin 1 → ℂ) 0 / (3 : ℂ)) * eulerCauchyWrightMode 3 1 1 1 ![2] 1 1 =
        16 * (4 / 3 : ℂ) * Complex.foxWright A_upd B_sh 16 := by
      rw [hev.deriv_eq, hev.eq_of_nhds, deriv_const_mul_field']
      simp only [A_sh, Complex.ofReal_one, one_mul, Real.one_rpow, mul_one, Complex.one_cpow,
        Matrix.cons_val_zero] at hsh ⊢
      push_cast at hsh ⊢; linear_combination 16 * hsh
    have hsumR := Complex.summable_foxWrightTerm ![(1, 1), ((3 / 4 : ℝ), 1), (1, 1)] ![(3, 4)]
      (fun i ↦ by fin_cases i <;> norm_num) (fun j ↦ by fin_cases j; norm_num)
      (by rw [Complex.foxWrightIndex_def, Fin.sum_univ_one, Fin.sum_univ_three]; norm_num) 16
    have hrhs_eq : (((3 + (1 : ℕ)) / 3 : ℝ) : ℂ) * ((1 ^ (3 - (1 : ℕ) : ℝ) : ℝ) : ℂ) *
          Complex.foxWright ![(1, 1), ((3 / 4 : ℝ), 1), (1, 1)] ![(3, 4)]
            ((1 * (3 + (1 : ℕ) : ℝ) ^ (1 + 1) * 1 ^ (3 + (1 : ℕ) : ℝ) : ℝ) : ℂ) =
        ((2 / 3 : ℝ) : ℂ) * ((Real.Gamma (3 / 4) : ℝ) : ℂ) +
          16 * (4 / 3 : ℂ) * Complex.foxWright A_upd B_sh 16 := by
      rw [show ((1 * (3 + (1 : ℕ) : ℝ) ^ (1 + 1) * 1 ^ (3 + (1 : ℕ) : ℝ) : ℝ) : ℂ) = 16 by
          norm_num [Real.one_rpow],
        show (((3 + (1 : ℕ)) / 3 : ℝ) : ℂ) * ((1 ^ (3 - (1 : ℕ) : ℝ) : ℝ) : ℂ) = (4 / 3 : ℂ) by
          norm_num [Real.one_rpow], Complex.foxWright_def, hsumR.tsum_eq_zero_add, mul_add]
      have h0 : (4 / 3 : ℂ) * (Complex.foxWrightCoeff ![(1, 1), ((3 / 4 : ℝ), 1), (1, 1)]
            ![(3, 4)] 0 * (16 : ℂ) ^ 0) =
          ((2 / 3 : ℝ) : ℂ) * ((Real.Gamma (3 / 4) : ℝ) : ℂ) := by
        simp only [Complex.foxWrightCoeff_zero, Fin.prod_univ_three, Fin.prod_univ_one,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.Gamma_one, pow_zero,
          mul_one, one_mul, ← Complex.Gamma_ofReal]
        rw [show (3 : ℂ) = ((2 : ℕ) : ℂ) + 1 by norm_num, Complex.Gamma_nat_eq_factorial]
        push_cast; ring
      have htail : (4 / 3 : ℂ) * (∑' j : ℕ, Complex.foxWrightCoeff
            ![(1, 1), ((3 / 4 : ℝ), 1), (1, 1)] ![(3, 4)] (j + 1) * (16 : ℂ) ^ (j + 1)) =
          16 * (4 / 3 : ℂ) * Complex.foxWright A_upd B_sh 16 := by
        rw [Complex.foxWright_def, ← tsum_mul_left, ← tsum_mul_left]
        refine tsum_congr fun j ↦ ?_
        rw [Complex.foxWrightCoeff_def, Complex.foxWrightCoeff_def, Fin.prod_univ_three,
          Fin.prod_univ_three, Fin.prod_univ_one, Fin.prod_univ_one]
        simp only [A_upd, B_sh, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Complex.ofReal_one, one_mul]
        have hj1 : ((j + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (j + 1).factorial_ne_zero
        have hj0 : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
        rw [show (2 : ℂ) + (j : ℂ) = ((j + 1 : ℕ) : ℂ) + 1 by push_cast; ring,
          Complex.Gamma_nat_eq_factorial,
          show 1 + ((j + 1 : ℕ) : ℂ) = ((j + 1 : ℕ) : ℂ) + 1 by ring,
          Complex.Gamma_nat_eq_factorial,
          show 1 + (j : ℂ) = (j : ℂ) + 1 by ring, Complex.Gamma_nat_eq_factorial, pow_succ',
          show ((3 / 4 : ℝ) : ℂ) + ((j + 1 : ℕ) : ℂ) = ((7 / 4 : ℝ) : ℂ) + (j : ℂ) by
            push_cast; ring,
          show (3 : ℂ) + ((4 : ℝ) : ℂ) * ((j + 1 : ℕ) : ℂ) = 7 + ((4 : ℝ) : ℂ) * (j : ℂ) by
            push_cast; ring]
        field_simp [hj1, hj0]
      rw [h0, htail]
    rw [hlhs, hrhs_eq]; intro h
    have h0 : (((2 / 3 : ℝ) * Real.Gamma (3 / 4) : ℝ) : ℂ) = 0 := by
      rw [Complex.ofReal_mul]; linear_combination -h
    linarith [Complex.ofReal_injective (by simpa using h0 :
      (((2 / 3 : ℝ) * Real.Gamma (3 / 4) : ℝ) : ℂ) = ((0 : ℝ) : ℂ)),
      Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]

end Papers.arxiv_2405_07285
