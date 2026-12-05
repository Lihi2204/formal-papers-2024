module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raul Nina Mollisaca, Mauricio Sepúlveda
   Cortés, Rodfigo Véjar Asém, Octavio Vera Villagrán, "Higher order nonlinear Schrödinger
   equation in domains with moving boundaries", arXiv:2406.18793,
   https://arxiv.org/abs/2406.18793, DOI: https://doi.org/10.1002/mma.11000. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_18793.NumericalInstabilityMode

/-!
# Moving-Mesh Instability Counterexample for `\label{esq_num}` (`arXiv:2406.18793`)

Disproof of mesh-independent discrete `L²` stability for the literal Section 6.2 Crank–Nicolson
matrix step `IsLiteralEsqNumStep` (`\label{esq_num}`) on the moving domain `α(s) = s`,
`β(s) = s + 1` with `Δt = 1/2`, `J = 0`, and arbitrary positive dispersion parameters
`χ > 0, γ > 0` (`not_mesh_independent_bound_literal_esqNum`), verified under standard Lean axioms.
-/

public section
namespace Papers.arxiv_2406_18793
open Set
open scoped Matrix NNReal

section MovingMeshInstability

private lemma one_sub_mul_le_pow_real {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∀ n : ℕ, 1 - (n : ℝ) * t ≤ (1 - t) ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := one_sub_mul_le_pow_real ht0 ht1 n
    have hmul := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 - t)
    rw [← pow_succ] at hmul
    push_cast; nlinarith [mul_nonneg (Nat.cast_nonneg n) (sq_nonneg t)]

private lemma im_discreteInner_testY_litB_testV_ge (K : ℕ) (hK : 3 ≤ K) {χ γ : ℝ}
    (hχ : 0 < χ) (hγ : 0 < γ) (hMc : 4 * (γ / χ) + 4 ≤ ((2 * K : ℕ) : ℝ)) :
    let M : ℕ := 2 * K
    let r : ℝ := -1 + (γ / χ) / (M : ℝ)
    (3 / 4) * min γ χ * (M : ℝ) ^ 3 - (litCb γ χ + litCi γ χ + 288 * γ) * (M : ℝ) ^ 2 ≤
      (discreteInner (fun j ↦ (testYReal M r j : ℂ))
        (litB M χ γ *ᵥ (fun j ↦ (testVReal M j : ℂ)))).im := by
  intro M r
  have hM6 : 6 ≤ M := by omega
  have hMpos : (0 : ℝ) < M := by positivity
  have hc0 : 0 < γ / χ := div_pos hγ hχ
  have hcm : (γ / χ) / (M : ℝ) ≤ 1 / 4 := by
    rw [div_le_iff₀ hMpos]; change 4 * (γ / χ) + 4 ≤ (M : ℝ) at hMc; linarith
  have hr_neg : r < 0 := by dsimp only [r]; linarith
  have hr_ge : -1 < r := by dsimp only [r]; linarith [show 0 < (γ / χ) / (M : ℝ) by positivity]
  have hr_abs : |r| ≤ 1 := abs_le.2 ⟨hr_ge.le, by linarith⟩
  have hrM0 : 0 ≤ r ^ M := by dsimp only [M]; rw [pow_mul]; positivity
  have hrM1 : r ^ M ≤ 1 := by
    calc r ^ M ≤ |r ^ M| := le_abs_self _
      _ = |r| ^ M := abs_pow r M
      _ ≤ 1 ^ M := pow_le_pow_left₀ (abs_nonneg r) hr_abs M
      _ = 1 := one_pow M
  let yR : Fin (M + 1) → ℝ := testYReal M r
  let yC : Fin (M + 1) → ℂ := fun j ↦ (yR j : ℂ)
  let vR : Fin (M + 1) → ℝ := testVReal M
  let vC : Fin (M + 1) → ℂ := fun j ↦ (vR j : ℂ)
  have hinner_eq :
      discreteInner yC (litB M χ γ *ᵥ vC) = discreteInner ((litB M χ γ)ᴴ *ᵥ yC) vC := by
    calc discreteInner yC (litB M χ γ *ᵥ vC)
        = star (discreteInner (litB M χ γ *ᵥ vC) yC) := (star_discreteInner _ _).symm
      _ = star (discreteInner vC ((litB M χ γ)ᴴ *ᵥ yC)) := by rw [discreteInner_mulVec_left]
      _ = discreteInner ((litB M χ γ)ᴴ *ᵥ yC) vC := star_discreteInner _ _
  have him_split : (discreteInner yC (litB M χ γ *ᵥ vC)).im =
      (discreteInner ((litA M χ γ)ᴴ *ᵥ yC) vC).im -
        2 * γ * ∑ j : Fin (M + 1), d2Real M yR j * vR j := by
    have hsplit : (litB M χ γ)ᴴ *ᵥ yC = (litA M χ γ)ᴴ *ᵥ yC -
        ((2 * Complex.I * (γ : ℂ)) • (matD2 M (1 / (M : ℝ))).map Complex.ofReal) *ᵥ yC -
        ((matD M (1 / (M : ℝ))).map Complex.ofReal) *ᵥ yC := by
      rw [litB_conjTranspose, Matrix.sub_mulVec, Matrix.sub_mulVec]
    have hd2 : ∀ j : Fin (M + 1),
        ((matD2 M (1 / (M : ℝ))).map Complex.ofReal *ᵥ yC) j = (d2Real M yR j : ℂ) :=
      fun j ↦ fdSecond_ofReal_one_div M yR j
    have hD2 : discreteInner
          (((2 * Complex.I * (γ : ℂ)) • (matD2 M (1 / (M : ℝ))).map Complex.ofReal) *ᵥ yC) vC =
        2 * Complex.I * (γ : ℂ) * ((∑ j : Fin (M + 1), d2Real M yR j * vR j : ℝ) : ℂ) := by
      simp only [discreteInner_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, hd2, vC,
        Complex.star_def, Complex.conj_ofReal, Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
    have hD1 : (discreteInner ((matD M (1 / (M : ℝ))).map Complex.ofReal *ᵥ yC) vC).im = 0 :=
      discreteInner_matD_ofReal_im_zero M (1 / (M : ℝ)) yR vR
    rw [hinner_eq, hsplit]
    have hsum : discreteInner ((litA M χ γ)ᴴ *ᵥ yC -
          ((2 * Complex.I * (γ : ℂ)) • (matD2 M (1 / (M : ℝ))).map Complex.ofReal) *ᵥ yC -
          (matD M (1 / (M : ℝ))).map Complex.ofReal *ᵥ yC) vC =
        discreteInner ((litA M χ γ)ᴴ *ᵥ yC) vC -
          discreteInner (((2 * Complex.I * (γ : ℂ)) •
            (matD2 M (1 / (M : ℝ))).map Complex.ofReal) *ᵥ yC) vC -
          discreteInner ((matD M (1 / (M : ℝ))).map Complex.ofReal *ᵥ yC) vC := by
      simp only [discreteInner_apply, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    have him2 : (2 * Complex.I * (γ : ℂ) *
        ((∑ j : Fin (M + 1), d2Real M yR j * vR j : ℝ) : ℂ)).im =
        2 * γ * ∑ j : Fin (M + 1), d2Real M yR j * vR j := by
      rw [show 2 * Complex.I * (γ : ℂ) * ((∑ j, d2Real M yR j * vR j : ℝ) : ℂ) =
          Complex.I * ((2 * γ * ∑ j, d2Real M yR j * vR j : ℝ) : ℂ) by push_cast; ring,
        Complex.I_mul_im, Complex.ofReal_re]
    rw [hsum, Complex.sub_im, Complex.sub_im, hD1, sub_zero, hD2, him2]
  have hbd_pair := norm_litA_conjTranspose_testY_bd K hK hχ hγ hMc
  have hCb0 : 0 ≤ litCb γ χ := (litCb_pos hγ hχ).le
  have hCi0 : 0 ≤ litCi γ χ := (litCi_pos hγ hχ).le
  have hA_bd :
      |(discreteInner ((litA M χ γ)ᴴ *ᵥ yC) vC).im| ≤ (litCb γ χ + litCi γ χ) * (M : ℝ) ^ 2 := by
    let j₁ : Fin (M + 1) := ⟨1, by omega⟩
    let S_int : Finset (Fin (M + 1)) :=
      Finset.univ.filter (fun j : Fin (M + 1) ↦ 2 ≤ (j : ℕ) ∧ (j : ℕ) ≤ M - 2)
    have hv_le1 : ∀ j : Fin (M + 1), ‖star (vC j)‖ ≤ 1 := fun j ↦ by
      rw [norm_star]; dsimp only [vC, vR]; rw [testVReal_apply, Complex.norm_real, Real.norm_eq_abs]
      split_ifs <;> simp
    have hpt_bd : ∀ j : Fin (M + 1), ‖((litA M χ γ)ᴴ *ᵥ yC) j * star (vC j)‖ ≤
        (if j = j₁ then litCb γ χ * (M : ℝ) ^ 2 else 0) +
          (if j ∈ S_int then litCi γ χ * (M : ℝ) else 0) := fun j ↦ by
      rw [norm_mul]
      by_cases h0 : (j : ℕ) = 0 ∨ M - 1 ≤ (j : ℕ)
      · have hv0 : vC j = 0 := by
          simp only [vC, vR, testVReal_apply]
          rw [ite_eq_left h0, Complex.ofReal_zero]
        rw [hv0, star_zero, norm_zero, mul_zero]
        split_ifs <;> positivity
      · have hj_leM2 : (j : ℕ) ≤ M - 2 := by omega
        by_cases hj1 : j = j₁
        · subst hj1
          have hj1_le := (mul_le_of_le_one_right (norm_nonneg _) (hv_le1 j₁)).trans hbd_pair.2.2
          simp only [↓reduceIte]; linarith [show 0 ≤ if j₁ ∈ S_int then litCi γ χ * (M : ℝ) else 0
            by split_ifs <;> positivity]
        · have hj2 : 2 ≤ (j : ℕ) := by
            have : (j : ℕ) ≠ 1 := fun h ↦ hj1 (Fin.ext h)
            omega
          have hmem : j ∈ S_int := by simp [S_int, hj2, hj_leM2]
          have hji_le := (mul_le_of_le_one_right (norm_nonneg _) (hv_le1 j)).trans
            (hbd_pair.2.1 j hj2 hj_leM2)
          simp only [hj1, ↓reduceIte, hmem]; linarith
    have hS_card : (S_int.card : ℝ) ≤ (M : ℝ) := by
      have hss : S_int ⊆ Finset.univ.erase 0 := fun j hj ↦
        Finset.mem_erase.2 ⟨fun h ↦ by simp [S_int, h] at hj, Finset.mem_univ j⟩
      have hc : S_int.card ≤ (Finset.univ.erase (0 : Fin (M + 1))).card :=
        Finset.card_le_card hss
      rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin] at hc
      exact_mod_cast (hc.trans_eq (Nat.add_sub_cancel M 1))
    calc |(discreteInner ((litA M χ γ)ᴴ *ᵥ yC) vC).im|
        ≤ ‖discreteInner ((litA M χ γ)ᴴ *ᵥ yC) vC‖ := Complex.abs_im_le_norm _
      _ ≤ ∑ j : Fin (M + 1), ‖((litA M χ γ)ᴴ *ᵥ yC) j * star (vC j)‖ := by
          rw [discreteInner_apply]; exact norm_sum_le _ _
      _ ≤ ∑ j : Fin (M + 1), ((if j = j₁ then litCb γ χ * (M : ℝ) ^ 2 else 0) +
            (if j ∈ S_int then litCi γ χ * (M : ℝ) else 0)) := Finset.sum_le_sum fun j _ ↦ hpt_bd j
      _ = litCb γ χ * (M : ℝ) ^ 2 + (S_int.card : ℝ) * (litCi γ χ * (M : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_mem, Finset.univ_inter,
            Finset.sum_const, nsmul_eq_mul]
          simp only [Finset.mem_univ, ↓reduceIte]
      _ ≤ litCb γ χ * (M : ℝ) ^ 2 + (M : ℝ) * (litCi γ χ * (M : ℝ)) := by gcongr
      _ = (litCb γ χ + litCi γ χ) * (M : ℝ) ^ 2 := by ring
  set a₂ : ℝ := -9 + 9 * r ^ M - 4 * (M : ℝ) + 2 * (M : ℝ) * r ^ M
  set a₃ : ℝ := 6 - 6 * r ^ M + 2 * (M : ℝ) - 2 * (M : ℝ) * r ^ M
  have ha₂ : |a₂| ≤ 6 * (M : ℝ) + 18 := by
    have h1 : |2 * (M : ℝ) * r ^ M - 4 * (M : ℝ)| ≤ 6 * (M : ℝ) :=
      abs_le.2 ⟨by nlinarith, by nlinarith⟩
    have h2 : |9 * r ^ M - 9| ≤ 18 := abs_le.2 ⟨by linarith, by linarith⟩
    calc |a₂| = |(9 * r ^ M - 9) + (2 * (M : ℝ) * r ^ M - 4 * (M : ℝ))| := by
          dsimp only [a₂]; ring_nf
      _ ≤ |9 * r ^ M - 9| + |2 * (M : ℝ) * r ^ M - 4 * (M : ℝ)| := abs_add_le _ _
      _ ≤ 18 + 6 * (M : ℝ) := add_le_add h2 h1
      _ = 6 * (M : ℝ) + 18 := by ring
  have ha₃ : |a₃| ≤ 4 * (M : ℝ) + 12 := by
    have h1 : |2 * (M : ℝ) - 2 * (M : ℝ) * r ^ M| ≤ 4 * (M : ℝ) :=
      abs_le.2 ⟨by nlinarith, by nlinarith⟩
    have h2 : |6 - 6 * r ^ M| ≤ 12 := abs_le.2 ⟨by linarith, by linarith⟩
    calc |a₃| = |(6 - 6 * r ^ M) + (2 * (M : ℝ) - 2 * (M : ℝ) * r ^ M)| := by
          dsimp only [a₃]; ring_nf
      _ ≤ |6 - 6 * r ^ M| + |2 * (M : ℝ) - 2 * (M : ℝ) * r ^ M| := abs_add_le _ _
      _ ≤ 12 + 4 * (M : ℝ) := add_le_add h2 h1
      _ = 4 * (M : ℝ) + 12 := by ring
  let polyTerm : Fin (M + 1) → ℝ := fun j ↦
    if 1 ≤ (j : ℕ) ∧ (j : ℕ) ≤ M - 2 then
      (2 * a₂ + 6 * a₃ * ((j : ℝ) / (M : ℝ))) * vR j else 0
  let geomTerm : Fin (M + 1) → ℝ := fun j ↦
    if 1 ≤ (j : ℕ) ∧ (j : ℕ) ≤ M - 2 then
      (1 - (γ / χ) / (M : ℝ)) ^ ((j : ℕ) - 1) * (r - 1) ^ 2 * (M : ℝ) ^ 2 else 0
  have hdecomp : ∀ j : Fin (M + 1), d2Real M yR j * vR j = polyTerm j - geomTerm j := fun j ↦ by
    by_cases hj : 1 ≤ (j : ℕ) ∧ (j : ℕ) ≤ M - 2
    · have hjMm1 : (j : ℕ) ≤ M - 1 := by omega
      have hy_sum : yR = fun k : Fin (M + 1) ↦ testH M (r ^ M) k + r ^ (k : ℕ) :=
        funext fun k ↦ testYReal_apply M r k
      rw [hy_sum, d2Real_add, d2Real_testH_eq M (by omega) (r ^ M) j hj.1 hjMm1,
        d2Real_geom_eq M r j hj.1 hjMm1]
      have hv_val : vR j = (-1 : ℝ) ^ (j : ℕ) := by
        dsimp only [vR]; rw [testVReal_apply]; split_ifs with hbad
        · omega
        · rfl
      have hr_pow :
          r ^ ((j : ℕ) - 1) * (-1 : ℝ) ^ (j : ℕ) = -((1 - (γ / χ) / (M : ℝ)) ^ ((j : ℕ) - 1)) := by
        have hr_eq : r = (-1 : ℝ) * (1 - (γ / χ) / (M : ℝ)) := by dsimp only [r]; ring
        rw [hr_eq, mul_pow, show (j : ℕ) = ((j : ℕ) - 1) + 1 by omega, pow_succ]
        calc ((-1 : ℝ) ^ ((j : ℕ) - 1) * (1 - (γ / χ) / (M : ℝ)) ^ ((j : ℕ) - 1)) *
              ((-1 : ℝ) ^ ((j : ℕ) - 1) * -1)
            = ((-1 : ℝ) ^ ((j : ℕ) - 1) * (-1 : ℝ) ^ ((j : ℕ) - 1)) *
                (-((1 - (γ / χ) / (M : ℝ)) ^ ((j : ℕ) - 1))) := by ring
          _ = (((-1 : ℝ) * (-1 : ℝ)) ^ ((j : ℕ) - 1)) *
                (-((1 - (γ / χ) / (M : ℝ)) ^ ((j : ℕ) - 1))) := by rw [← mul_pow]
          _ = -((1 - (γ / χ) / (M : ℝ)) ^ ((j : ℕ) - 1)) := by norm_num
      simp only [polyTerm, geomTerm, hj]
      calc ((2 * a₂ + 6 * a₃ * ((j : ℝ) / (M : ℝ))) +
              r ^ ((j : ℕ) - 1) * (r - 1) ^ 2 * (M : ℝ) ^ 2) * vR j
          = (2 * a₂ + 6 * a₃ * ((j : ℝ) / (M : ℝ))) * vR j +
              (r ^ ((j : ℕ) - 1) * vR j) * ((r - 1) ^ 2 * (M : ℝ) ^ 2) := by ring
        _ = (2 * a₂ + 6 * a₃ * ((j : ℝ) / (M : ℝ))) * vR j -
              (1 - (γ / χ) / (M : ℝ)) ^ ((j : ℕ) - 1) * (r - 1) ^ 2 * (M : ℝ) ^ 2 := by
            rw [hv_val, hr_pow]; ring
    · have hv0 : vR j = 0 := by
        dsimp only [vR]; rw [testVReal_apply]; split_ifs with hbad
        · rfl
        · omega
      simp only [polyTerm, geomTerm, hj, ↓reduceIte, hv0, mul_zero, sub_zero]
  have hpoly_bd : |2 * γ * ∑ j : Fin (M + 1), polyTerm j| ≤ 288 * γ * (M : ℝ) ^ 2 := by
    let S_p : Finset (Fin (M + 1)) :=
      Finset.univ.filter (fun j : Fin (M + 1) ↦ 1 ≤ (j : ℕ) ∧ (j : ℕ) ≤ M - 2)
    have hpt_p :
        ∀ j : Fin (M + 1), |polyTerm j| ≤ if j ∈ S_p then 144 * (M : ℝ) else 0 := fun j ↦ by
      by_cases hj : 1 ≤ (j : ℕ) ∧ (j : ℕ) ≤ M - 2
      · have hjM_le : (j : ℝ) / (M : ℝ) ≤ 1 :=
          div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt_succ j.2) hMpos.le
        have hjM_nn : 0 ≤ (j : ℝ) / (M : ℝ) := by positivity
        have hv1 : |vR j| ≤ 1 := by dsimp only [vR]; rw [testVReal_apply]; split_ifs <;> simp
        have hlin : |2 * a₂ + 6 * a₃ * ((j : ℝ) / (M : ℝ))| ≤ 36 * (M : ℝ) + 108 := by
          have t1 := abs_add_le (2 * a₂) (6 * a₃ * ((j : ℝ) / (M : ℝ)))
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_of_nonneg hjM_nn] at t1
          nlinarith [ha₂, ha₃]
        have hmem : j ∈ S_p := by simp [S_p, hj]
        have hp_eq : polyTerm j = (2 * a₂ + 6 * a₃ * ((j : ℝ) / (M : ℝ))) * vR j := by
          dsimp only [polyTerm]; rw [ite_eq_left hj]
        simp only [hmem, ↓reduceIte]; rw [hp_eq, abs_mul]
        calc |2 * a₂ + 6 * a₃ * ((j : ℝ) / (M : ℝ))| * |vR j|
            ≤ (36 * (M : ℝ) + 108) * 1 := mul_le_mul hlin hv1 (abs_nonneg _) (by positivity)
          _ ≤ 144 * (M : ℝ) := by
              have : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
              linarith
      · have hmem : j ∉ S_p := by simp [S_p, hj]
        simp [polyTerm, hj, hmem]
    have hSp_card : (S_p.card : ℝ) ≤ (M : ℝ) := by
      have hss : S_p ⊆ Finset.univ.erase 0 := fun j hj ↦
        Finset.mem_erase.2 ⟨fun h ↦ by simp [S_p, h] at hj, Finset.mem_univ j⟩
      have hc : S_p.card ≤ (Finset.univ.erase (0 : Fin (M + 1))).card :=
        Finset.card_le_card hss
      rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin] at hc
      exact_mod_cast (hc.trans_eq (Nat.add_sub_cancel M 1))
    have hsum_p : |∑ j : Fin (M + 1), polyTerm j| ≤ 144 * (M : ℝ) ^ 2 := by
      calc |∑ j : Fin (M + 1), polyTerm j|
          ≤ ∑ j : Fin (M + 1), |polyTerm j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin (M + 1), (if j ∈ S_p then 144 * (M : ℝ) else 0) :=
            Finset.sum_le_sum fun j _ ↦ hpt_p j
        _ = (S_p.card : ℝ) * (144 * (M : ℝ)) := by
            rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
        _ ≤ (M : ℝ) * (144 * (M : ℝ)) := by gcongr
        _ = 144 * (M : ℝ) ^ 2 := by ring
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hγ]
    nlinarith [hγ, hsum_p]
  have hgeom_lb : (3 / 4) * min γ χ * (M : ℝ) ^ 3 ≤ 2 * γ * ∑ j : Fin (M + 1), geomTerm j := by
    have hgeom_nn : ∀ j : Fin (M + 1), 0 ≤ geomTerm j := fun j ↦ by
      dsimp only [geomTerm]; split_ifs
      · have h1cm : 0 ≤ 1 - (γ / χ) / (M : ℝ) := by linarith
        positivity
      · exact le_rfl
    have hr1_sq : 3 ≤ (r - 1) ^ 2 := by
      have : r - 1 ≤ -(7 / 4 : ℝ) := by dsimp only [r]; linarith
      nlinarith
    let K₀ : ℕ := min (M - 2) (Nat.floor ((M : ℝ) / (2 * (γ / χ))))
    have hK₀_le : K₀ ≤ M - 2 := min_le_left _ _
    have hK₀_fl : K₀ ≤ Nat.floor ((M : ℝ) / (2 * (γ / χ))) := min_le_right _ _
    let f : ℕ → Fin (M + 1) := fun k ↦ ⟨min k M, Nat.lt_succ_of_le (min_le_right _ _)⟩
    have hfk : ∀ k ≤ M, (f k : ℕ) = k := fun k hk ↦ Nat.min_eq_left hk
    have hS_inj : ∀ k ∈ Finset.Icc 1 K₀, ∀ k' ∈ Finset.Icc 1 K₀, f k = f k' → k = k' := by
      intro k hk k' hk' h
      rw [Finset.mem_Icc] at hk hk'
      have hkM : k ≤ M := (hk.2.trans hK₀_le).trans (Nat.sub_le M 2)
      have hk'M : k' ≤ M := (hk'.2.trans hK₀_le).trans (Nat.sub_le M 2)
      exact ((hfk k hkM).symm.trans (congrArg Fin.val h)).trans (hfk k' hk'M)
    have hsum_sub : ∑ k ∈ Finset.Icc 1 K₀, geomTerm (f k) ≤ ∑ j : Fin (M + 1), geomTerm j := by
      rw [← Finset.sum_image hS_inj]
      exact Finset.sum_le_univ_sum_of_nonneg hgeom_nn
    have hterm_ge : ∀ k ∈ Finset.Icc 1 K₀, (3 / 2) * (M : ℝ) ^ 2 ≤ geomTerm (f k) := fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      have hk_le_M2 : k ≤ M - 2 := hk.2.trans hK₀_le
      have hk_fl : (k : ℝ) ≤ (M : ℝ) / (2 * (γ / χ)) :=
        (Nat.cast_le.2 (hk.2.trans hK₀_fl)).trans (Nat.floor_le (by positivity))
      have hkm1 : ((k - 1 : ℕ) : ℝ) * ((γ / χ) / (M : ℝ)) ≤ 1 / 2 := by
        have hk1_le : ((k - 1 : ℕ) : ℝ) ≤ (M : ℝ) / (2 * (γ / χ)) := by
          have : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
          linarith
        calc ((k - 1 : ℕ) : ℝ) * ((γ / χ) / (M : ℝ))
            ≤ ((M : ℝ) / (2 * (γ / χ))) * ((γ / χ) / (M : ℝ)) := by gcongr
          _ = 1 / 2 := by field_simp [hc0.ne', hMpos.ne']
      have hpow_ge : 1 / 2 ≤ (1 - (γ / χ) / (M : ℝ)) ^ (k - 1) := by
        linarith [one_sub_mul_le_pow_real (by positivity : 0 ≤ (γ / χ) / (M : ℝ))
          (by linarith : (γ / χ) / (M : ℝ) ≤ 1) (k - 1)]
      have hfk_eq : (f k : ℕ) = k := hfk k (hk_le_M2.trans (Nat.sub_le M 2))
      have hcond : 1 ≤ (f k : ℕ) ∧ (f k : ℕ) ≤ M - 2 := by rw [hfk_eq]; exact ⟨hk.1, hk_le_M2⟩
      have hgeom_eq : geomTerm (f k) =
          (1 - (γ / χ) / (M : ℝ)) ^ (k - 1) * (r - 1) ^ 2 * (M : ℝ) ^ 2 := by
        dsimp only [geomTerm]; rw [ite_eq_left hcond, hfk_eq]
      rw [hgeom_eq]
      calc (3 / 2) * (M : ℝ) ^ 2 = (1 / 2) * 3 * (M : ℝ) ^ 2 := by ring
        _ ≤ (1 - (γ / χ) / (M : ℝ)) ^ (k - 1) * (r - 1) ^ 2 * (M : ℝ) ^ 2 := by gcongr
    have hK₀_sum : (K₀ : ℝ) * ((3 / 2) * (M : ℝ) ^ 2) ≤ ∑ j : Fin (M + 1), geomTerm j := by
      calc (K₀ : ℝ) * ((3 / 2) * (M : ℝ) ^ 2)
          = ∑ _ ∈ Finset.Icc 1 K₀, (3 / 2) * (M : ℝ) ^ 2 := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Finset.Icc 1 K₀, geomTerm (f k) := Finset.sum_le_sum hterm_ge
        _ ≤ ∑ j : Fin (M + 1), geomTerm j := hsum_sub
    have h4cM : 4 * (γ / χ) ≤ (M : ℝ) := by
      change 4 * (γ / χ) + 4 ≤ (M : ℝ) at hMc; linarith
    have hM2_ge : (M : ℝ) / 2 ≤ ((M - 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]; linarith
    have hfl_ge : (M : ℝ) / (4 * (γ / χ)) ≤ (Nat.floor ((M : ℝ) / (2 * (γ / χ))) : ℝ) := by
      have h2ge : 2 ≤ (M : ℝ) / (2 * (γ / χ)) := by rw [le_div_iff₀ (by positivity)]; linarith
      have hfl := Nat.sub_one_lt_floor ((M : ℝ) / (2 * (γ / χ)))
      have hdiv : (M : ℝ) / (2 * (γ / χ)) - (M : ℝ) / (4 * (γ / χ)) = (M : ℝ) / (4 * (γ / χ)) := by
        field_simp [hc0.ne']; ring
      have hge1 : 1 ≤ (M : ℝ) / (4 * (γ / χ)) := by rw [le_div_iff₀ (by positivity)]; linarith
      linarith
    have hK₀_cases : 3 * γ * (K₀ : ℝ) * (M : ℝ) ^ 2 ≥ (3 / 4) * min γ χ * (M : ℝ) ^ 3 := by
      rcases le_total (M - 2) (Nat.floor ((M : ℝ) / (2 * (γ / χ)))) with hle | hle
      · dsimp only [K₀]; rw [min_eq_left hle]
        calc (3 / 4) * min γ χ * (M : ℝ) ^ 3 ≤ (3 / 4) * γ * (M : ℝ) ^ 3 := by
              gcongr; exact min_le_left _ _
          _ ≤ (3 / 2) * γ * (M : ℝ) ^ 3 := by linarith [mul_pos hγ (pow_pos hMpos 3)]
          _ = 3 * γ * ((M : ℝ) / 2) * (M : ℝ) ^ 2 := by ring
          _ ≤ 3 * γ * ((M - 2 : ℕ) : ℝ) * (M : ℝ) ^ 2 := by gcongr
      · dsimp only [K₀]; rw [min_eq_right hle]
        have hγχ : γ / (γ / χ) = χ := by field_simp [hγ.ne', hχ.ne']
        calc (3 / 4) * min γ χ * (M : ℝ) ^ 3 ≤ (3 / 4) * χ * (M : ℝ) ^ 3 := by
              gcongr; exact min_le_right _ _
          _ = 3 * γ * ((M : ℝ) / (4 * (γ / χ))) * (M : ℝ) ^ 2 := by
              rw [← hγχ]; field_simp [hc0.ne']
          _ ≤ 3 * γ * (Nat.floor ((M : ℝ) / (2 * (γ / χ))) : ℝ) * (M : ℝ) ^ 2 := by gcongr
    calc (3 / 4) * min γ χ * (M : ℝ) ^ 3 ≤ 3 * γ * (K₀ : ℝ) * (M : ℝ) ^ 2 := hK₀_cases
      _ = 2 * γ * ((K₀ : ℝ) * ((3 / 2) * (M : ℝ) ^ 2)) := by ring
      _ ≤ 2 * γ * ∑ j : Fin (M + 1), geomTerm j := mul_le_mul_of_nonneg_left hK₀_sum (by positivity)
  have hsum_d2 : -2 * γ * ∑ j : Fin (M + 1), d2Real M yR j * vR j =
      -(2 * γ * ∑ j : Fin (M + 1), polyTerm j) + 2 * γ * ∑ j : Fin (M + 1), geomTerm j := by
    simp_rw [hdecomp, Finset.sum_sub_distrib]; ring
  rw [him_split]
  have hA_lo : -((litCb γ χ + litCi γ χ) * (M : ℝ) ^ 2) ≤
      (discreteInner ((litA M χ γ)ᴴ *ᵥ yC) vC).im := (abs_le.1 hA_bd).1
  have hp_lo : -(288 * γ * (M : ℝ) ^ 2) ≤ -(2 * γ * ∑ j : Fin (M + 1), polyTerm j) :=
    neg_le_neg (abs_le.1 hpoly_bd).2
  have hexp : (litCb γ χ + litCi γ χ + 288 * γ) * (M : ℝ) ^ 2 =
      (litCb γ χ + litCi γ χ) * (M : ℝ) ^ 2 + 288 * γ * (M : ℝ) ^ 2 := by ring
  linarith [hsum_d2, hexp]

private lemma norm_cubic_sub_le' {a b : ℂ} {B : ℝ} (ha : ‖a‖ ≤ B) (hb : ‖b‖ ≤ B) :
    ‖((‖a‖ ^ 2 : ℝ) : ℂ) * a - ((‖b‖ ^ 2 : ℝ) : ℂ) * b‖ ≤ 3 * B ^ 2 * ‖a - b‖ := by
  have hid : ((‖a‖ ^ 2 : ℝ) : ℂ) * a - ((‖b‖ ^ 2 : ℝ) : ℂ) * b =
      ((‖a‖ ^ 2 : ℝ) : ℂ) * (a - b) + (((‖a‖ + ‖b‖) * (‖a‖ - ‖b‖) : ℝ) : ℂ) * b := by
    push_cast; ring
  rw [hid]
  calc _ ≤ ‖((‖a‖ ^ 2 : ℝ) : ℂ) * (a - b)‖ + ‖(((‖a‖ + ‖b‖) * (‖a‖ - ‖b‖) : ℝ) : ℂ) * b‖ :=
        norm_add_le _ _
    _ = ‖a‖ ^ 2 * ‖a - b‖ + (‖a‖ + ‖b‖) * |‖a‖ - ‖b‖| * ‖b‖ := by
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sq,
          abs_of_nonneg (add_nonneg (norm_nonneg a) (norm_nonneg b))]
    _ ≤ ‖a‖ ^ 2 * ‖a - b‖ + (‖a‖ + ‖b‖) * ‖a - b‖ * ‖b‖ := by
        gcongr; exact abs_norm_sub_norm_le a b
    _ = (‖a‖ ^ 2 + ‖a‖ * ‖b‖ + ‖b‖ ^ 2) * ‖a - b‖ := by ring
    _ ≤ 3 * B ^ 2 * ‖a - b‖ := by gcongr; nlinarith [norm_nonneg a, norm_nonneg b]

private lemma norm_coord_le_euclidean' {M : ℕ} (x : EuclideanSpace ℂ (Fin (M + 1)))
    (j : Fin (M + 1)) : ‖x j‖ ≤ ‖x‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (x j)), EuclideanSpace.norm_eq]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖x i‖) (Finset.mem_univ j))

/-- On the moving domain `α(s) = s`, `β(s) = s + 1` with `Δt = 1/2` and `J = 0`, for any
positive dispersion parameters `χ > 0, γ > 0`, the literal Section 6.2 matrix equation
`\eqref{esq_num}` (`IsLiteralEsqNumStep`) fails to admit any mesh-independent discrete `L²` bound as
`M → ∞`. -/
theorem not_mesh_independent_bound_literal_esqNum (χ γ : ℝ) (hχ : 0 < χ) (hγ : 0 < γ) :
    let α : ℝ → ℝ := fun s ↦ s
    let β : ℝ → ℝ := fun s ↦ s + 1
    IsBoundedMovingWidth α β 1 1 ∧
      ∀ C : ℝ, ∃ M : ℕ, 5 ≤ M ∧ ∃ uCurr uNext : Fin (M + 1) → ℂ,
        IsInXM M uCurr ∧ uCurr ≠ 0 ∧
        IsLiteralEsqNumStep α β M (1 / (M : ℝ)) (1 / 2) χ γ 0 uCurr uNext 0 ∧
        C * discreteL2Sq uCurr < discreteL2Sq uNext := by
  refine ⟨isBoundedMovingWidth_iff.2 ⟨by norm_num, fun _ _ ↦ ⟨by norm_num, by norm_num⟩⟩,
    fun C ↦ ?_⟩
  set C_err : ℝ := litCb γ χ + litCi γ χ + 288 * γ
  set B₁ : ℝ := 4 * litCb γ χ ^ 2 + litCi γ χ ^ 2
  set L : ℝ := max 0 C + 1
  have hm_pos : 0 < min γ χ := lt_min hγ hχ
  have hCb_pos : 0 < litCb γ χ := litCb_pos hγ hχ
  have hCi_pos : 0 < litCi γ χ := litCi_pos hγ hχ
  have hB₁_pos : 0 < B₁ := by positivity
  have hc_le : C < L := lt_of_le_of_lt (le_max_right 0 C) (by linarith)
  have hK_ex : ∃ K : ℕ, 3 ≤ K ∧
      4 * (γ / χ) + 4 ≤ ((2 * K : ℕ) : ℝ) ∧
      C_err ≤ (1 / 4) * min γ χ * ((2 * K : ℕ) : ℝ) ∧
      4 * L * B₁ < (1 / 4) * (min γ χ) ^ 2 * ((2 * K : ℕ) : ℝ) := by
    let K : ℕ := 3 + Nat.ceil (2 * (γ / χ) + 2) + Nat.ceil (2 * C_err / min γ χ) +
      Nat.ceil (8 * L * B₁ / (min γ χ) ^ 2) + 1
    refine ⟨K, by omega, ?_, ?_, ?_⟩
    · have hceil := Nat.le_ceil (2 * (γ / χ) + 2)
      have hK_ge : (Nat.ceil (2 * (γ / χ) + 2) : ℝ) ≤ (K : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (2 * (γ / χ) + 2) ≤ K)
      push_cast; linarith
    · have hceil := Nat.le_ceil (2 * C_err / min γ χ)
      have hK_ge : (Nat.ceil (2 * C_err / min γ χ) : ℝ) ≤ (K : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (2 * C_err / min γ χ) ≤ K)
      have hm2 : 2 * C_err / min γ χ ≤ (K : ℝ) := hceil.trans hK_ge
      rw [div_le_iff₀ hm_pos] at hm2
      push_cast; linarith
    · have hceil := Nat.le_ceil (8 * L * B₁ / (min γ χ) ^ 2)
      have hK_gt : (Nat.ceil (8 * L * B₁ / (min γ χ) ^ 2) : ℝ) + 1 ≤ (K : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (8 * L * B₁ / (min γ χ) ^ 2) + 1 ≤ K)
      have hlt : 8 * L * B₁ / (min γ χ) ^ 2 < (K : ℝ) := by linarith
      rw [div_lt_iff₀ (sq_pos_of_pos hm_pos)] at hlt
      push_cast; linarith
  obtain ⟨K, hK, hMc, hCerr_M, hLM⟩ := hK_ex
  let M : ℕ := 2 * K
  have hM5 : 5 ≤ M := by omega
  have hM6 : 6 ≤ M := by omega
  have hMpos : (0 : ℝ) < M := by positivity
  let r : ℝ := -1 + (γ / χ) / (M : ℝ)
  let yC : Fin (M + 1) → ℂ := fun j ↦ (testYReal M r j : ℂ)
  let vC : Fin (M + 1) → ℂ := fun j ↦ (testVReal M j : ℂ)
  let w : Fin (M + 1) → ℂ := (litA M χ γ)⁻¹ *ᵥ (litB M χ γ *ᵥ vC)
  have hdet := isUnit_det_litA (by omega : 1 ≤ M) hγ χ
  have hAw : litA M χ γ *ᵥ w = litB M χ γ *ᵥ vC := by
    dsimp only [w]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hy_bd : discreteL2Sq ((litA M χ γ)ᴴ *ᵥ yC) ≤ B₁ * (M : ℝ) ^ 4 :=
    (norm_litA_conjTranspose_testY_bd K hK hχ hγ hMc).1
  have him_ge := im_discreteInner_testY_litB_testV_ge K hK hχ hγ hMc
  have him_half : (1 / 2) * min γ χ * (M : ℝ) ^ 3 ≤ (discreteInner yC (litB M χ γ *ᵥ vC)).im := by
    have hM2_nn : 0 ≤ (M : ℝ) ^ 2 := by positivity
    have hCe := mul_le_mul_of_nonneg_right hCerr_M hM2_nn
    change C_err * (M : ℝ) ^ 2 ≤ (1 / 4) * min γ χ * (M : ℝ) * (M : ℝ) ^ 2 at hCe
    linarith only [him_ge, hCe]
  have hinner_eq : discreteInner ((litA M χ γ)ᴴ *ᵥ yC) w = discreteInner yC (litB M χ γ *ᵥ vC) := by
    calc discreteInner ((litA M χ γ)ᴴ *ᵥ yC) w
        = star (discreteInner w ((litA M χ γ)ᴴ *ᵥ yC)) := (star_discreteInner _ _).symm
      _ = star (discreteInner (litA M χ γ *ᵥ w) yC) := by
            congr 1; exact (discreteInner_mulVec_left (litA M χ γ) w yC).symm
      _ = discreteInner yC (litA M χ γ *ᵥ w) := star_discreteInner _ _
      _ = discreteInner yC (litB M χ γ *ᵥ vC) := by rw [hAw]
  have hcs_w : ((1 / 2) * min γ χ * (M : ℝ) ^ 3) ^ 2 ≤ B₁ * (M : ℝ) ^ 4 * discreteL2Sq w := by
    have h1 : ((1 / 2) * min γ χ * (M : ℝ) ^ 3) ^ 2 ≤
        ‖discreteInner ((litA M χ γ)ᴴ *ᵥ yC) w‖ ^ 2 := by
      have hpos : 0 ≤ (1 / 2) * min γ χ * (M : ℝ) ^ 3 := by positivity
      have hle : (1 / 2) * min γ χ * (M : ℝ) ^ 3 ≤ ‖discreteInner ((litA M χ γ)ᴴ *ᵥ yC) w‖ :=
        him_half.trans (by rw [hinner_eq]; exact Complex.im_le_norm _)
      exact pow_le_pow_left₀ hpos hle 2
    have h2 : ‖discreteInner ((litA M χ γ)ᴴ *ᵥ yC) w‖ ^ 2 ≤
        discreteL2Sq ((litA M χ γ)ᴴ *ᵥ yC) * discreteL2Sq w := norm_discreteInner_sq_le _ _
    have h3 : discreteL2Sq ((litA M χ γ)ᴴ *ᵥ yC) * discreteL2Sq w ≤
        B₁ * (M : ℝ) ^ 4 * discreteL2Sq w :=
      mul_le_mul_of_nonneg_right hy_bd (discreteL2Sq_nonneg w)
    exact h1.trans (h2.trans h3)
  have hv_norm_sq : discreteL2Sq vC ≤ (M : ℝ) := by
    have hv_pt : ∀ j : Fin (M + 1), ‖vC j‖ ^ 2 ≤ if (j : ℕ) = 0 then (0 : ℝ) else 1 := fun j ↦ by
      by_cases h0 : (j : ℕ) = 0
      · have hj0 : j = 0 := Fin.ext h0
        simp [vC, testVReal_apply, hj0]
      · simp only [vC, testVReal_apply]; split_ifs <;> norm_num
    have hsum_ind : ∑ j : Fin (M + 1), (if (j : ℕ) = 0 then (0 : ℝ) else 1) = (M : ℝ) := by
      rw [Fin.sum_univ_succ]; simp
    calc discreteL2Sq vC = ∑ j : Fin (M + 1), ‖vC j‖ ^ 2 := discreteL2Sq_apply _
      _ ≤ ∑ j : Fin (M + 1), if (j : ℕ) = 0 then (0 : ℝ) else 1 :=
          Finset.sum_le_sum fun j _ ↦ hv_pt j
      _ = (M : ℝ) := hsum_ind
  have hw_gt : 4 * L * discreteL2Sq vC < discreteL2Sq w := by
    have hBM_pos : 0 < B₁ * (M : ℝ) ^ 4 := by positivity
    have hlt1 : 4 * L * discreteL2Sq vC * (B₁ * (M : ℝ) ^ 4) ≤ 4 * L * B₁ * (M : ℝ) ^ 5 := by
      have hL_nn : 0 ≤ L := by positivity
      calc 4 * L * discreteL2Sq vC * (B₁ * (M : ℝ) ^ 4)
          ≤ 4 * L * (M : ℝ) * (B₁ * (M : ℝ) ^ 4) := by gcongr
        _ = 4 * L * B₁ * (M : ℝ) ^ 5 := by ring
    have hlt2 : 4 * L * B₁ * (M : ℝ) ^ 5 < ((1 / 2) * min γ χ * (M : ℝ) ^ 3) ^ 2 := by
      have h5 : 0 < (M : ℝ) ^ 5 := by positivity
      calc 4 * L * B₁ * (M : ℝ) ^ 5
          < ((1 / 4) * (min γ χ) ^ 2 * (M : ℝ)) * (M : ℝ) ^ 5 := mul_lt_mul_of_pos_right hLM h5
        _ = ((1 / 2) * min γ χ * (M : ℝ) ^ 3) ^ 2 := by ring
    have hcs_w' : ((1 / 2) * min γ χ * (M : ℝ) ^ 3) ^ 2 ≤ discreteL2Sq w * (B₁ * (M : ℝ) ^ 4) := by
      simpa only [mul_comm (B₁ * (M : ℝ) ^ 4)] using hcs_w
    exact lt_of_mul_lt_mul_right ((hlt1.trans_lt hlt2).trans_le hcs_w') hBM_pos.le
  have hw_pos : 0 < discreteL2Sq w := by
    have h0 : 0 ≤ 4 * L * discreteL2Sq vC := mul_nonneg (by positivity) (discreteL2Sq_nonneg vC)
    exact h0.trans_lt hw_gt
  let e := EuclideanSpace.equiv (Fin (M + 1)) ℂ
  let vE := e.symm vC
  let wE := e.symm w
  have hwE_sq : ‖wE‖ ^ 2 = discreteL2Sq w := norm_sq_euclideanSpace_symm_eq w
  have hvE_sq : ‖vE‖ ^ 2 = discreteL2Sq vC := norm_sq_euclideanSpace_symm_eq vC
  have hwE_pos : 0 < ‖wE‖ := by
    by_contra! hle
    have h0 : ‖wE‖ = 0 := le_antisymm hle (norm_nonneg _)
    rw [← hwE_sq, h0, zero_pow two_ne_zero] at hw_pos
    exact lt_irrefl 0 hw_pos
  let B : ℝ := (3 / 4) * ‖wE‖ + (1 / 2) * ‖vE‖
  have hB_pos : 0 < B := by positivity [norm_nonneg vE]
  let δ : ℝ := min 1 (min (γ * ‖wE‖ / (16 * B ^ 3 + 1)) (γ / (24 * B ^ 2 + 1)))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_map : δ ≤ γ * ‖wE‖ / (16 * B ^ 3 + 1) := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_lip : δ ≤ γ / (24 * B ^ 2 + 1) := (min_le_right _ _).trans (min_le_right _ _)
  let uCurr : Fin (M + 1) → ℂ := (δ : ℂ) • vC
  let S : Set (EuclideanSpace ℂ (Fin (M + 1))) := Metric.closedBall ((δ : ℂ) • wE) (δ * ‖wE‖ / 2)
  let T : EuclideanSpace ℂ (Fin (M + 1)) → EuclideanSpace ℂ (Fin (M + 1)) := fun z ↦
    (δ : ℂ) • wE - Complex.I • e.symm ((litA M χ γ)⁻¹ *ᵥ cubicVec (midpointVec (e z) uCurr))
  have hm_bd : ∀ z ∈ S, ‖e.symm (midpointVec (e z) uCurr)‖ ≤ δ * B := fun z hz ↦ by
    have hz_ball : ‖z - (δ : ℂ) • wE‖ ≤ δ * ‖wE‖ / 2 := by simpa [S, dist_eq_norm] using hz
    have hz_norm : ‖z‖ ≤ (3 / 2) * δ * ‖wE‖ := by
      have htri : ‖z‖ ≤ ‖(δ : ℂ) • wE‖ + ‖z - (δ : ℂ) • wE‖ := by
        simpa [add_sub_cancel] using norm_add_le ((δ : ℂ) • wE) (z - (δ : ℂ) • wE)
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ_pos] at htri
      linarith only [htri, hz_ball]
    have hmE : e.symm (midpointVec (e z) uCurr) = ((1 / 2 : ℝ) : ℂ) • (z + (δ : ℂ) • vE) := by
      apply e.injective; rw [e.apply_symm_apply, map_smul, map_add, map_smul, e.apply_symm_apply]
      ext j; simp only [midpointVec_apply, uCurr, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      push_cast; ring
    rw [hmE, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    calc (1 / 2 : ℝ) * ‖z + (δ : ℂ) • vE‖
        ≤ (1 / 2) * (‖z‖ + ‖(δ : ℂ) • vE‖) := by gcongr; exact norm_add_le _ _
      _ = (1 / 2) * (‖z‖ + δ * ‖vE‖) := by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ_pos]
      _ ≤ (1 / 2) * ((3 / 2) * δ * ‖wE‖ + δ * ‖vE‖) := by gcongr
      _ = δ * B := by dsimp only [B]; ring
  have hAinv_norm : ∀ y : Fin (M + 1) → ℂ, ‖e.symm ((litA M χ γ)⁻¹ *ᵥ y)‖ ≤ (8 / γ) * ‖e.symm y‖ :=
    fun y ↦ by
      have hsq := discreteL2Sq_litA_inv_mulVec_le (by omega : 1 ≤ M) hγ χ y
      rw [← norm_sq_euclideanSpace_symm_eq, ← norm_sq_euclideanSpace_symm_eq] at hsq
      have hsq' : ‖e.symm ((litA M χ γ)⁻¹ *ᵥ y)‖ ^ 2 ≤ ((8 / γ) * ‖e.symm y‖) ^ 2 := by
        rw [mul_pow]; exact hsq
      exact le_of_sq_le_sq hsq' (by positivity)
  have hsf : MapsTo T S S := fun z hz ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsub : T z - (δ : ℂ) • wE =
        -(Complex.I • e.symm ((litA M χ γ)⁻¹ *ᵥ cubicVec (midpointVec (e z) uCurr))) := by
      dsimp only [T]; abel
    have hm_coord : ∀ j : Fin (M + 1), ‖midpointVec (e z) uCurr j‖ ≤ δ * B := fun j ↦ by
      have h1 : midpointVec (e z) uCurr j = e (e.symm (midpointVec (e z) uCurr)) j := by
        rw [e.apply_symm_apply]
      rw [h1]; exact (norm_coord_le_euclidean' _ j).trans (hm_bd z hz)
    have hcub_norm : ‖e.symm (cubicVec (midpointVec (e z) uCurr))‖ ≤ (δ * B) ^ 3 := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [norm_sq_euclideanSpace_symm_eq, discreteL2Sq_apply]
      have hsum : ∑ j : Fin (M + 1), ‖cubicVec (midpointVec (e z) uCurr) j‖ ^ 2 ≤
          (δ * B) ^ 4 * ‖e.symm (midpointVec (e z) uCurr)‖ ^ 2 := by
        rw [norm_sq_euclideanSpace_symm_eq, discreteL2Sq_apply, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hj4 := pow_le_pow_left₀ (norm_nonneg _) (hm_coord j) 4
        have hc : ‖cubicVec (midpointVec (e z) uCurr) j‖ ^ 2 =
            ‖midpointVec (e z) uCurr j‖ ^ 4 * ‖midpointVec (e z) uCurr j‖ ^ 2 := by
          rw [cubicVec_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sq]; ring
        rw [hc]; exact mul_le_mul_of_nonneg_right hj4 (sq_nonneg _)
      calc _ ≤ (δ * B) ^ 4 * (δ * B) ^ 2 := hsum.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (hm_bd z hz) 2) (by positivity))
        _ = ((δ * B) ^ 3) ^ 2 := by ring
    have hmul : (8 / γ) * B ^ 3 * δ ^ 2 ≤ ‖wE‖ / 2 := by
      have hδ2 : δ ^ 2 ≤ δ := by
        calc δ ^ 2 = δ * δ := sq δ
          _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hδ_le1 hδ_pos.le
          _ = δ := mul_one δ
      have h1 : (16 * B ^ 3) * δ ^ 2 ≤ (16 * B ^ 3 + 1) * δ :=
        (mul_le_mul_of_nonneg_left hδ2 (by positivity)).trans
          (mul_le_mul_of_nonneg_right (by linarith) hδ_pos.le)
      have h2 : (16 * B ^ 3 + 1) * δ ≤ γ * ‖wE‖ := by
        rw [mul_comm]; exact (le_div_iff₀ (by positivity)).1 hδ_map
      have h3 : (16 * B ^ 3) * δ ^ 2 ≤ γ * ‖wE‖ := h1.trans h2
      rw [show (8 / γ) * B ^ 3 * δ ^ 2 = ((16 * B ^ 3) * δ ^ 2) / (2 * γ) by ring,
        div_le_iff₀ (by positivity), show (‖wE‖ / 2) * (2 * γ) = γ * ‖wE‖ by ring]
      exact h3
    calc ‖T z - (δ : ℂ) • wE‖
        = ‖e.symm ((litA M χ γ)⁻¹ *ᵥ cubicVec (midpointVec (e z) uCurr))‖ := by
          rw [hsub, norm_neg, norm_smul, Complex.norm_I, one_mul]
      _ ≤ (8 / γ) * ‖e.symm (cubicVec (midpointVec (e z) uCurr))‖ := hAinv_norm _
      _ ≤ (8 / γ) * (δ * B) ^ 3 := by gcongr
      _ = δ * ((8 / γ) * B ^ 3 * δ ^ 2) := by ring
      _ ≤ δ * (‖wE‖ / 2) := mul_le_mul_of_nonneg_left hmul hδ_pos.le
      _ = δ * ‖wE‖ / 2 := by ring
  have hcw : ContractingWith (1 / 2 : ℝ≥0) (hsf.restrict T S S) := by
    refine ⟨NNReal.coe_lt_coe.1 (by norm_num), LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, MapsTo.val_restrict_apply, MapsTo.val_restrict_apply,
      dist_eq_norm, dist_eq_norm]
    have hsub : T z₁.1 - T z₂.1 = -(Complex.I • e.symm ((litA M χ γ)⁻¹ *ᵥ
        (cubicVec (midpointVec (e z₁.1) uCurr) - cubicVec (midpointVec (e z₂.1) uCurr)))) := by
      dsimp only [T]; rw [Matrix.mulVec_sub, map_sub, smul_sub]; abel
    have hcoord : ∀ j : Fin (M + 1),
        ‖cubicVec (midpointVec (e z₁.1) uCurr) j - cubicVec (midpointVec (e z₂.1) uCurr) j‖ ≤
          (3 / 2) * (δ * B) ^ 2 * ‖e (z₁.1 - z₂.1) j‖ := fun j ↦ by
      have hc1 : ‖midpointVec (e z₁.1) uCurr j‖ ≤ δ * B := by
        rw [show midpointVec (e z₁.1) uCurr j = e (e.symm (midpointVec (e z₁.1) uCurr)) j by
          rw [e.apply_symm_apply]]
        exact (norm_coord_le_euclidean' _ j).trans (hm_bd z₁.1 z₁.2)
      have hc2 : ‖midpointVec (e z₂.1) uCurr j‖ ≤ δ * B := by
        rw [show midpointVec (e z₂.1) uCurr j = e (e.symm (midpointVec (e z₂.1) uCurr)) j by
          rw [e.apply_symm_apply]]
        exact (norm_coord_le_euclidean' _ j).trans (hm_bd z₂.1 z₂.2)
      have hms : midpointVec (e z₁.1) uCurr j - midpointVec (e z₂.1) uCurr j =
          e (z₁.1 - z₂.1) j / 2 := by
        rw [map_sub]; simp only [midpointVec_apply, Pi.sub_apply]; ring
      calc ‖cubicVec (midpointVec (e z₁.1) uCurr) j - cubicVec (midpointVec (e z₂.1) uCurr) j‖
          ≤ 3 * (δ * B) ^ 2 *
              ‖midpointVec (e z₁.1) uCurr j - midpointVec (e z₂.1) uCurr j‖ := by
            rw [cubicVec_apply, cubicVec_apply]; exact norm_cubic_sub_le' hc1 hc2
        _ = (3 / 2) * (δ * B) ^ 2 * ‖e (z₁.1 - z₂.1) j‖ := by
            rw [hms, norm_div, Complex.norm_ofNat]; ring
    have hdiff_norm : ‖e.symm (cubicVec (midpointVec (e z₁.1) uCurr) -
          cubicVec (midpointVec (e z₂.1) uCurr))‖ ≤ (3 / 2) * (δ * B) ^ 2 * ‖z₁.1 - z₂.1‖ := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [norm_sq_euclideanSpace_symm_eq, discreteL2Sq_apply, mul_pow, mul_pow,
        norm_sq_euclideanSpace_eq, discreteL2Sq_apply, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [Pi.sub_apply]
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hcoord j) 2
    have hmul : (8 / γ) * ((3 / 2) * (δ * B) ^ 2) ≤ 1 / 2 := by
      have hδ2 : δ ^ 2 ≤ δ := by
        calc δ ^ 2 = δ * δ := sq δ
          _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hδ_le1 hδ_pos.le
          _ = δ := mul_one δ
      have h1 : (24 * B ^ 2) * δ ^ 2 ≤ (24 * B ^ 2 + 1) * δ :=
        (mul_le_mul_of_nonneg_left hδ2 (by positivity)).trans
          (mul_le_mul_of_nonneg_right (by linarith) hδ_pos.le)
      have h2 : (24 * B ^ 2 + 1) * δ ≤ γ := by
        rw [mul_comm]; exact (le_div_iff₀ (by positivity)).1 hδ_lip
      have h3 : (24 * B ^ 2) * δ ^ 2 ≤ γ := h1.trans h2
      rw [show (8 / γ) * ((3 / 2) * (δ * B) ^ 2) = ((24 * B ^ 2) * δ ^ 2) / (2 * γ) by ring,
        div_le_iff₀ (by positivity), show (1 / 2 : ℝ) * (2 * γ) = γ by ring]
      exact h3
    calc ‖T z₁.1 - T z₂.1‖
        = ‖e.symm ((litA M χ γ)⁻¹ *ᵥ (cubicVec (midpointVec (e z₁.1) uCurr) -
            cubicVec (midpointVec (e z₂.1) uCurr)))‖ := by
          rw [hsub, norm_neg, norm_smul, Complex.norm_I, one_mul]
      _ ≤ (8 / γ) * ‖e.symm (cubicVec (midpointVec (e z₁.1) uCurr) -
            cubicVec (midpointVec (e z₂.1) uCurr))‖ := hAinv_norm _
      _ ≤ (8 / γ) * ((3 / 2) * (δ * B) ^ 2 * ‖z₁.1 - z₂.1‖) := by gcongr
      _ = ((8 / γ) * ((3 / 2) * (δ * B) ^ 2)) * ‖z₁.1 - z₂.1‖ := by ring
      _ ≤ ((1 / 2 : ℝ≥0) : ℝ) * ‖z₁.1 - z₂.1‖ := by
          gcongr; simpa using hmul
  have hx₀ : (δ : ℂ) • wE ∈ S := Metric.mem_closedBall_self (by positivity)
  obtain ⟨uNextE, huNext_mem, huNext_fp, _, _⟩ :=
    hcw.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hsf hx₀ (edist_ne_top _ _)
  let uNext : Fin (M + 1) → ℂ := e uNextE
  have huCurr_xm : IsInXM M uCurr := by
    have hv_xm : IsInXM M vC := isInXM_iff.2
      ⟨by simp [vC, testVReal_apply], by simp [vC, testVReal_apply],
        fun _ ↦ by simp [vC, testVReal_apply]; omega⟩
    exact mem_discreteSpaceXM_iff.1 ((discreteSpaceXM M).smul_mem (δ : ℂ)
      (mem_discreteSpaceXM_iff.2 hv_xm))
  have huCurr_ne : uCurr ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun f ↦ f ⟨1, by omega⟩) h0
    have hne : ¬ ((1 : ℕ) = 0 ∨ M - 1 ≤ 1) := by omega
    simp only [uCurr, vC, Pi.smul_apply, smul_eq_mul, testVReal_apply, Pi.zero_apply] at h1
    rw [ite_eq_right_iff.2 fun hbad ↦ (hne hbad).elim] at h1
    simp only [pow_one, Complex.ofReal_neg, Complex.ofReal_one, mul_neg, mul_one,
      neg_eq_zero, Complex.ofReal_eq_zero] at h1
    exact hδ_pos.ne' h1
  have hstep : IsLiteralEsqNumStep (fun s ↦ s) (fun s ↦ s + 1) M (1 / (M : ℝ)) (1 / 2)
      χ γ 0 uCurr uNext 0 := by
    rw [isLiteralEsqNumStep_mov_iff]
    have heq : uNext = e (T uNextE) := congrArg e huNext_fp.eq.symm
    dsimp only [T] at heq
    rw [map_sub, map_smul, map_smul, e.apply_symm_apply, e.apply_symm_apply] at heq
    have hAu := congrArg (litA M χ γ *ᵥ ·) heq
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hAw, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec] at hAu
    have hBu : (δ : ℂ) • (litB M χ γ *ᵥ vC) = litB M χ γ *ᵥ uCurr := by
      rw [show uCurr = (δ : ℂ) • vC from rfl, Matrix.mulVec_smul]
    rw [hAu, hBu]
  have huNext_norm_ge : (δ / 2) * ‖wE‖ ≤ ‖uNextE‖ := by
    have hball : ‖uNextE - (δ : ℂ) • wE‖ ≤ δ * ‖wE‖ / 2 := by
      simpa [S, dist_eq_norm] using huNext_mem
    have htri : ‖(δ : ℂ) • wE‖ ≤ ‖uNextE‖ + ‖uNextE - (δ : ℂ) • wE‖ := by
      calc ‖(δ : ℂ) • wE‖ = ‖uNextE - (uNextE - (δ : ℂ) • wE)‖ := by congr 1; abel
        _ ≤ ‖uNextE‖ + ‖uNextE - (δ : ℂ) • wE‖ := norm_sub_le _ _
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ_pos] at htri
    linarith only [htri, hball]
  have hgrowth : C * discreteL2Sq uCurr < discreteL2Sq uNext := by
    have huCurr_sq : discreteL2Sq uCurr = δ ^ 2 * discreteL2Sq vC := by
      simp only [uCurr, discreteL2Sq_apply, Pi.smul_apply, smul_eq_mul, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ_pos, mul_pow, ← Finset.mul_sum]
    have huNext_sq : discreteL2Sq uNext = ‖uNextE‖ ^ 2 :=
      (norm_sq_euclideanSpace_eq uNextE).symm
    have hsq1 : (δ ^ 2 / 4) * discreteL2Sq w ≤ discreteL2Sq uNext := by
      rw [huNext_sq, ← hwE_sq]
      calc (δ ^ 2 / 4) * ‖wE‖ ^ 2 = ((δ / 2) * ‖wE‖) ^ 2 := by ring
        _ ≤ ‖uNextE‖ ^ 2 := pow_le_pow_left₀ (by positivity) huNext_norm_ge 2
    have hlt1 : L * discreteL2Sq uCurr < (δ ^ 2 / 4) * discreteL2Sq w := by
      rw [huCurr_sq]
      calc L * (δ ^ 2 * discreteL2Sq vC) = (δ ^ 2 / 4) * (4 * L * discreteL2Sq vC) := by ring
        _ < (δ ^ 2 / 4) * discreteL2Sq w := mul_lt_mul_of_pos_left hw_gt (by positivity)
    have hle0 : C * discreteL2Sq uCurr ≤ L * discreteL2Sq uCurr :=
      mul_le_mul_of_nonneg_right hc_le.le (discreteL2Sq_nonneg uCurr)
    exact hle0.trans_lt (hlt1.trans_le hsq1)
  exact ⟨M, hM5, uCurr, uNext, huCurr_xm, huCurr_ne, hstep, hgrowth⟩

end MovingMeshInstability

end Papers.arxiv_2406_18793
