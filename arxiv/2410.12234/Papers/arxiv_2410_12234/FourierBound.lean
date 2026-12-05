module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Bernert, Tim Browning, Jared
   Duker Lichtman, Joni Teräväinen, "Bounds on the exceptional set in the $abc$ conjecture",
   arXiv:2410.12234, https://arxiv.org/abs/2410.12234. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12234.AnatomicReduction
public import Papers.arxiv_2410_12234.ExponentialSums

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fourier-Analytic Bound for Monomial Equations

This module formalizes Proposition 3.1 in Section 3
(`\section{Fourier analysis}`) of Bernert, Browning, Lichtman, and Teräväinen (`arXiv:2410.12234`):
combining orthogonality on $[0, 1]$, Cauchy–Schwarz / Hölder interpolation between the second and
fourth moments (`monomialExpSum_second_moment_le` and `monomialExpSum_fourth_moment_le`), and
three-term Hölder / AM–GM to bound $B_d(a_0, b_0, c_0, \mathbf{A}, \mathbf{B}, \mathbf{C})$.

## Main declarations

- `Papers.arxiv_2410_12234.monomialCount_fourier_bound`:
  Proposition 3.1.
-/

@[expose] public section

namespace Papers.arxiv_2410_12234

/-! ### Proposition 3.1: Fourier Bound on $B_d$ -/

private lemma integral_cube_le_sqrt_second_fourth {f : ℝ → ℝ}
    (hf_cont : Continuous f)
    {M₂ M₄ : ℝ} (hM₂_pos : 0 < M₂) (hM₄_pos : 0 < M₄)
    (h2 : (∫ α in (0 : ℝ)..1, f α ^ (2 : ℕ)) ≤ M₂)
    (h4 : (∫ α in (0 : ℝ)..1, f α ^ (4 : ℕ)) ≤ M₄) :
    (∫ α in (0 : ℝ)..1, f α ^ (3 : ℕ)) ≤ (M₂ * M₄) ^ ((1 : ℝ) / 2) := by
  let t : ℝ := (M₄ / M₂) ^ ((1 : ℝ) / 2)
  have ht_pos : 0 < t := by positivity
  have hpointwise : ∀ α : ℝ,
      f α ^ (3 : ℕ) ≤ (t / 2) * f α ^ (2 : ℕ) + (1 / (2 * t)) * f α ^ (4 : ℕ) := by
    intro α
    have hsq : 0 ≤ (t * f α - f α ^ (2 : ℕ)) ^ (2 : ℕ) := sq_nonneg _
    have hexp : f α ^ (3 : ℕ) * (2 * t) ≤ t ^ (2 : ℕ) * f α ^ (2 : ℕ) + f α ^ (4 : ℕ) := by
      nlinarith
    exact ((le_div_iff₀ (by positivity : 0 < 2 * t)).mpr hexp).trans_eq
      (by field_simp [ht_pos.ne'])
  have hint3 : IntervalIntegrable (fun α ↦ f α ^ (3 : ℕ)) MeasureTheory.volume 0 1 :=
    (hf_cont.pow 3).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun α ↦ f α ^ (2 : ℕ)) MeasureTheory.volume 0 1 :=
    (hf_cont.pow 2).intervalIntegrable 0 1
  have hint4 : IntervalIntegrable (fun α ↦ f α ^ (4 : ℕ)) MeasureTheory.volume 0 1 :=
    (hf_cont.pow 4).intervalIntegrable 0 1
  have hint_rhs : IntervalIntegrable
      (fun α ↦ (t / 2) * f α ^ (2 : ℕ) + (1 / (2 * t)) * f α ^ (4 : ℕ))
      MeasureTheory.volume 0 1 :=
    (hint2.const_mul _).add (hint4.const_mul _)
  have hint_mono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    hint3 hint_rhs (fun α _ ↦ hpointwise α)
  rw [intervalIntegral.integral_add (hint2.const_mul _) (hint4.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint_mono
  have ht_sq : t ^ (2 : ℕ) = M₄ / M₂ := by
    dsimp [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hcomb : (t / 2) * M₂ + (1 / (2 * t)) * M₄ = (M₂ * M₄) ^ ((1 : ℝ) / 2) := by
    have h1 : (t / 2) * M₂ + (1 / (2 * t)) * M₄ = (t ^ (2 : ℕ) * M₂ + M₄) / (2 * t) := by
      field_simp [ht_pos.ne']
    rw [h1, ht_sq, div_mul_cancel₀ _ hM₂_pos.ne', show (M₄ + M₄) / (2 * t) = M₄ / t by ring]
    have hlhs_pos : 0 ≤ M₄ / t := by positivity
    have hl_sq : (M₄ / t) ^ (2 : ℕ) = M₂ * M₄ := by
      rw [div_pow, ht_sq]; field_simp [hM₂_pos.ne', hM₄_pos.ne']
    calc M₄ / t = ((M₄ / t) ^ (2 : ℕ)) ^ ((1 : ℝ) / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hlhs_pos]; norm_num
      _ = (M₂ * M₄) ^ ((1 : ℝ) / 2) := by rw [hl_sq]
  calc (∫ α in (0 : ℝ)..1, f α ^ (3 : ℕ))
      ≤ (t / 2) * (∫ α in (0 : ℝ)..1, f α ^ (2 : ℕ)) +
          (1 / (2 * t)) * (∫ α in (0 : ℝ)..1, f α ^ (4 : ℕ)) := hint_mono
    _ ≤ (t / 2) * M₂ + (1 / (2 * t)) * M₄ :=
        add_le_add (mul_le_mul_of_nonneg_left h2 (by positivity))
          (mul_le_mul_of_nonneg_left h4 (by positivity))
    _ = (M₂ * M₄) ^ ((1 : ℝ) / 2) := hcomb

private lemma three_am_gm {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    x * y * z ≤ (x ^ (3 : ℕ) + y ^ (3 : ℕ) + z ^ (3 : ℕ)) / 3 := by
  have hsq : 0 ≤ (x + y + z) * ((x - y) ^ (2 : ℕ) + (y - z) ^ (2 : ℕ) + (z - x) ^ (2 : ℕ)) :=
    mul_nonneg (by linarith) (by positivity)
  linarith

private lemma integral_prod_three_le_rpow_three {f₁ f₂ f₃ : ℝ → ℝ}
    (h1_cont : Continuous f₁) (h2_cont : Continuous f₂) (h3_cont : Continuous f₃)
    (h1_nn : ∀ α, 0 ≤ f₁ α) (h2_nn : ∀ α, 0 ≤ f₂ α) (h3_nn : ∀ α, 0 ≤ f₃ α)
    {B₁ B₂ B₃ : ℝ} (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) (hB₃ : 0 < B₃)
    (hb1 : (∫ α in (0 : ℝ)..1, f₁ α ^ (3 : ℕ)) ≤ B₁)
    (hb2 : (∫ α in (0 : ℝ)..1, f₂ α ^ (3 : ℕ)) ≤ B₂)
    (hb3 : (∫ α in (0 : ℝ)..1, f₃ α ^ (3 : ℕ)) ≤ B₃) :
    (∫ α in (0 : ℝ)..1, f₁ α * f₂ α * f₃ α) ≤ (B₁ * B₂ * B₃) ^ ((1 : ℝ) / 3) := by
  let c₁ : ℝ := B₁ ^ ((1 : ℝ) / 3)
  let c₂ : ℝ := B₂ ^ ((1 : ℝ) / 3)
  let c₃ : ℝ := B₃ ^ ((1 : ℝ) / 3)
  have hc₁_pos : 0 < c₁ := by positivity
  have hc₂_pos : 0 < c₂ := by positivity
  have hc₃_pos : 0 < c₃ := by positivity
  have hc_cube : ∀ {B : ℝ}, 0 < B → (B ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = B := fun hB ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hB.le]; norm_num
  have hpoint : ∀ α : ℝ,
      f₁ α * f₂ α * f₃ α ≤
        (c₁ * c₂ * c₃ / 3) * (f₁ α ^ (3 : ℕ) / B₁ + f₂ α ^ (3 : ℕ) / B₂ + f₃ α ^ (3 : ℕ) / B₃) := by
    intro α
    have ham := three_am_gm (div_nonneg (h1_nn α) hc₁_pos.le)
      (div_nonneg (h2_nn α) hc₂_pos.le) (div_nonneg (h3_nn α) hc₃_pos.le)
    rw [div_pow, div_pow, div_pow, hc_cube hB₁, hc_cube hB₂, hc_cube hB₃,
      div_mul_div_comm, div_mul_div_comm] at ham
    have hmul := mul_le_mul_of_nonneg_left ham (by positivity : 0 ≤ c₁ * c₂ * c₃)
    have hprod_ne : c₁ * c₂ * c₃ ≠ 0 := by positivity
    rw [mul_div_cancel₀ _ hprod_ne] at hmul
    exact hmul.trans_eq (by ring)
  have hint_lhs : IntervalIntegrable (fun α ↦ f₁ α * f₂ α * f₃ α) MeasureTheory.volume 0 1 :=
    ((h1_cont.mul h2_cont).mul h3_cont).intervalIntegrable 0 1
  have hi1 : IntervalIntegrable (fun α ↦ f₁ α ^ (3 : ℕ) / B₁) MeasureTheory.volume 0 1 :=
    ((h1_cont.pow 3).div_const B₁).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun α ↦ f₂ α ^ (3 : ℕ) / B₂) MeasureTheory.volume 0 1 :=
    ((h2_cont.pow 3).div_const B₂).intervalIntegrable 0 1
  have hi3 : IntervalIntegrable (fun α ↦ f₃ α ^ (3 : ℕ) / B₃) MeasureTheory.volume 0 1 :=
    ((h3_cont.pow 3).div_const B₃).intervalIntegrable 0 1
  have hint_rhs : IntervalIntegrable
      (fun α ↦ (c₁ * c₂ * c₃ / 3) *
        (f₁ α ^ (3 : ℕ) / B₁ + f₂ α ^ (3 : ℕ) / B₂ + f₃ α ^ (3 : ℕ) / B₃))
      MeasureTheory.volume 0 1 :=
    ((hi1.add hi2).add hi3).const_mul _
  have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    hint_lhs hint_rhs (fun α _ ↦ hpoint α)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hi1.add hi2) hi3,
    intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_div, intervalIntegral.integral_div,
    intervalIntegral.integral_div] at hmono
  have hsum_le3 : (∫ α in (0 : ℝ)..1, f₁ α ^ (3 : ℕ)) / B₁ +
      (∫ α in (0 : ℝ)..1, f₂ α ^ (3 : ℕ)) / B₂ +
      (∫ α in (0 : ℝ)..1, f₃ α ^ (3 : ℕ)) / B₃ ≤ 3 := by
    have d1 : (∫ α in (0 : ℝ)..1, f₁ α ^ (3 : ℕ)) / B₁ ≤ 1 := (div_le_one hB₁).mpr hb1
    have d2 : (∫ α in (0 : ℝ)..1, f₂ α ^ (3 : ℕ)) / B₂ ≤ 1 := (div_le_one hB₂).mpr hb2
    have d3 : (∫ α in (0 : ℝ)..1, f₃ α ^ (3 : ℕ)) / B₃ ≤ 1 := (div_le_one hB₃).mpr hb3
    linarith
  have hc_prod : c₁ * c₂ * c₃ = (B₁ * B₂ * B₃) ^ ((1 : ℝ) / 3) := by
    dsimp [c₁, c₂, c₃]
    rw [← Real.mul_rpow hB₁.le hB₂.le, ← Real.mul_rpow (by positivity) hB₃.le]
  calc (∫ α in (0 : ℝ)..1, f₁ α * f₂ α * f₃ α)
      ≤ (c₁ * c₂ * c₃ / 3) * 3 :=
        hmono.trans (mul_le_mul_of_nonneg_left hsum_le3 (by positivity))
    _ = (B₁ * B₂ * B₃) ^ ((1 : ℝ) / 3) := by rw [div_mul_cancel₀ _ (by norm_num), hc_prod]

/-- **Proposition 3.1**: For any $\varepsilon_0 > 0$, with
$d = \mathrm{anatomicDegree}(\varepsilon_0 / 4) \ge 6$, there exists $C_{\mathrm{four}} > 0$
depending only on $\varepsilon_0$ such that for all $\lambda \ge 0$, $X \ge 1$, admissible
parameters `IsAdmissibleReductionParams d lam ε₀ X a₀ b₀ c₀ A B C`, and integers
$2 \le j, k, \ell \le d$,
$$B_d(a_0, b_0, c_0, \mathbf{A}, \mathbf{B}, \mathbf{C}) \le C_{\mathrm{four}}
  \frac{X^{2\lambda/3 + 3\varepsilon_0}}{\left(\prod_{j \mid (i.1 + 1)} A_i
  \prod_{k \mid (i.1 + 1)} B_i \prod_{\ell \mid (i.1 + 1)} C_i\right)^{1/6}}.$$ -/
theorem monomialCount_fourier_bound {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    let d := anatomicDegree (ε₀ / 4)
    ∃ C_four > (0 : ℝ), ∀ (lam X : ℝ) (a₀ b₀ c₀ : ℕ) (A B C : Fin d → ℕ) (j k ℓ : ℕ),
      0 ≤ lam → 1 ≤ X →
      IsAdmissibleReductionParams d lam ε₀ X a₀ b₀ c₀ A B C →
      2 ≤ j → j ≤ d → 2 ≤ k → k ≤ d → 2 ≤ ℓ → ℓ ≤ d →
      (monomialCount d a₀ b₀ c₀ A B C : ℝ) ≤
        C_four * (X ^ (2 * lam / 3 + 3 * ε₀) /
          (((∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ j ∣ (i.1 + 1)), (A i : ℝ)) *
            (∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ k ∣ (i.1 + 1)), (B i : ℝ)) *
            (∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ ℓ ∣ (i.1 + 1)), (C i : ℝ))) ^
              ((1 : ℝ) / 6))) := by
  classical
  set d := anatomicDegree (ε₀ / 4)
  obtain ⟨C₂, hC₂_pos, h2_mom⟩ := monomialExpSum_second_moment_le d hε₀
  -- Finite maximum of `C₄(m)` over all `m ∈ Finset.Icc 2 d`:
  have hC₄_uniform : ∃ C₄_max > (0 : ℝ), ∀ m : ℕ, 2 ≤ m → m ≤ d →
      ∀ (X : ℝ) (v₀ : ℕ) (V : Fin d → ℕ),
        1 ≤ X → 1 ≤ v₀ → (∀ i, 1 ≤ V i) → (∏ i : Fin d, (V i : ℝ) ^ (i.1 + 1)) ≤ X →
        (∫ α in (0 : ℝ)..1, ‖monomialExpSum d v₀ V α‖ ^ (4 : ℕ)) ≤
          C₄_max * X ^ ε₀ * ((∏ i : Fin d, (V i : ℝ)) ^ (3 : ℕ) /
            ∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ m ∣ (i.1 + 1)), (V i : ℝ)) := by
    let S_m : Finset ℕ := Finset.Icc 2 d
    have hex : ∀ m : {m : ℕ // m ∈ S_m}, ∃ Cm > (0 : ℝ),
        ∀ (X : ℝ) (v₀ : ℕ) (V : Fin d → ℕ),
          1 ≤ X → 1 ≤ v₀ → (∀ i, 1 ≤ V i) → (∏ i : Fin d, (V i : ℝ) ^ (i.1 + 1)) ≤ X →
          (∫ α in (0 : ℝ)..1, ‖monomialExpSum d v₀ V α‖ ^ (4 : ℕ)) ≤
            Cm * X ^ ε₀ * ((∏ i : Fin d, (V i : ℝ)) ^ (3 : ℕ) /
              ∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ m.1 ∣ (i.1 + 1)), (V i : ℝ)) :=
      fun m ↦ monomialExpSum_fourth_moment_le d (Finset.mem_Icc.mp m.2).1
        (Finset.mem_Icc.mp m.2).2 hε₀
    choose C_fn hC_fn_pos hC_fn_bd using hex
    let C₄_max : ℝ := 1 + ∑ m : {m : ℕ // m ∈ S_m}, C_fn m
    have hC₄_max_pos : 0 < C₄_max :=
      add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun m _ ↦ (hC_fn_pos m).le)
    refine ⟨C₄_max, hC₄_max_pos, fun m hm2 hmd X v₀ V hX1 hv₀ hV1 hVp ↦ ?_⟩
    let m_sub : {x : ℕ // x ∈ S_m} := ⟨m, Finset.mem_Icc.mpr ⟨hm2, hmd⟩⟩
    have hle_max : C_fn m_sub ≤ C₄_max := by
      have hmem : C_fn m_sub ≤ ∑ x : {x : ℕ // x ∈ S_m}, C_fn x :=
        Finset.single_le_sum (fun x _ ↦ (hC_fn_pos x).le) (Finset.mem_univ m_sub)
      change C_fn m_sub ≤ 1 + ∑ x : {x : ℕ // x ∈ S_m}, C_fn x
      linarith
    exact (hC_fn_bd m_sub X v₀ V hX1 hv₀ hV1 hVp).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle_max (by positivity))
        (by positivity))
  obtain ⟨C₄, hC₄_pos, h4_mom⟩ := hC₄_uniform
  let C_four : ℝ := (C₂ * C₄) ^ ((1 : ℝ) / 2)
  have hC_four_pos : 0 < C_four := by positivity
  refine ⟨C_four, hC_four_pos,
    fun lam X a₀ b₀ c₀ A B C j k ℓ hlam0 hX1 hadm hj2 hjd hk2 hkd hℓ2 hℓd ↦ ?_⟩
  have hX_pos : 0 < X := by positivity
  let S₁ : ℝ → ℂ := monomialExpSum d a₀ A
  let S₂ : ℝ → ℂ := monomialExpSum d b₀ B
  let S₃ : ℝ → ℂ := monomialExpSum d c₀ C
  have horth_count : (monomialCount d a₀ b₀ c₀ A B C : ℝ) ≤
      ∫ α in (0 : ℝ)..1, ‖S₁ α‖ * ‖S₂ α‖ * ‖S₃ (-α)‖ := by
    let BoxAll := (Fintype.piFinset fun i : Fin d ↦ dyadicBox (A i)) ×ˢ
      ((Fintype.piFinset fun i : Fin d ↦ dyadicBox (B i)) ×ˢ
        (Fintype.piFinset fun i : Fin d ↦ dyadicBox (C i)))
    let EqBox := BoxAll.filter fun p ↦
      a₀ * (∏ i : Fin d, (p.1 i) ^ (i.1 + 1)) + b₀ * (∏ i : Fin d, (p.2.1 i) ^ (i.1 + 1)) =
        c₀ * (∏ i : Fin d, (p.2.2 i) ^ (i.1 + 1))
    have hmon_sub : monomialFinset d a₀ b₀ c₀ A B C ⊆ EqBox := fun p hp ↦ by
      rw [mem_monomialFinset_iff] at hp
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr hp.1,
          Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr hp.2.1,
            Fintype.mem_piFinset.mpr hp.2.2.1⟩⟩, hp.2.2.2.1⟩
    have hmon_le_eq : (monomialCount d a₀ b₀ c₀ A B C : ℝ) ≤ (EqBox.card : ℝ) := by
      rw [monomialCount_def]; exact_mod_cast Finset.card_le_card hmon_sub
    let phase : ((Fin d → ℕ) × (Fin d → ℕ) × (Fin d → ℕ)) → ℤ := fun p ↦
      ((a₀ * ∏ i : Fin d, (p.1 i) ^ (i.1 + 1) : ℕ) : ℤ) +
        ((b₀ * ∏ i : Fin d, (p.2.1 i) ^ (i.1 + 1) : ℕ) : ℤ) -
        ((c₀ * ∏ i : Fin d, (p.2.2 i) ^ (i.1 + 1) : ℕ) : ℤ)
    have hprod_S : ∀ α : ℝ, S₁ α * S₂ α * S₃ (-α) =
        ∑ p ∈ BoxAll, CircleMethod.stdExp ((phase p : ℝ) * α) := by
      intro α
      rw [show BoxAll = (Fintype.piFinset fun i : Fin d ↦ dyadicBox (A i)) ×ˢ
        ((Fintype.piFinset fun i : Fin d ↦ dyadicBox (B i)) ×ˢ
          (Fintype.piFinset fun i : Fin d ↦ dyadicBox (C i))) from rfl,
        Finset.sum_product]
      simp_rw [Finset.sum_product]
      dsimp only [S₁, S₂, S₃]
      rw [monomialExpSum_def, monomialExpSum_def, monomialExpSum_def]
      rw [mul_assoc, Finset.sum_mul]
      refine Finset.sum_congr rfl fun av _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun bv _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun cv _ ↦ ?_
      rw [← mul_assoc, ← CircleMethod.stdExp_add, ← CircleMethod.stdExp_add]
      congr 1; dsimp [phase]; push_cast; ring
    have hint_re_sum : IntervalIntegrable
        (fun α ↦ Complex.re (S₁ α * S₂ α * S₃ (-α))) MeasureTheory.volume 0 1 :=
      (Complex.continuous_re.comp
        (((continuous_monomialExpSum d a₀ A).mul (continuous_monomialExpSum d b₀ B)).mul
          ((continuous_monomialExpSum d c₀ C).comp continuous_neg))).intervalIntegrable 0 1
    have hint_norm_prod : IntervalIntegrable
        (fun α ↦ ‖S₁ α‖ * ‖S₂ α‖ * ‖S₃ (-α)‖) MeasureTheory.volume 0 1 :=
      (((continuous_monomialExpSum d a₀ A).norm.mul
        (continuous_monomialExpSum d b₀ B).norm).mul
          (((continuous_monomialExpSum d c₀ C).comp continuous_neg).norm)).intervalIntegrable 0 1
    have heq_int : (∫ α in (0 : ℝ)..1, Complex.re (S₁ α * S₂ α * S₃ (-α))) = (EqBox.card : ℝ) := by
      have hfun : (fun α ↦ Complex.re (S₁ α * S₂ α * S₃ (-α))) =
          fun α ↦ ∑ p ∈ BoxAll, Complex.re (CircleMethod.stdExp ((phase p : ℝ) * α)) := by
        ext α; rw [hprod_S α, Complex.re_sum]
      have hint_each : ∀ p ∈ BoxAll, IntervalIntegrable
          (fun α : ℝ ↦ Complex.re (CircleMethod.stdExp ((phase p : ℝ) * α)))
          MeasureTheory.volume 0 1 := fun p _ ↦
        (by fun_prop : Continuous _).intervalIntegrable 0 1
      rw [hfun, intervalIntegral.integral_finsetSum hint_each]
      have hterm : ∀ p ∈ BoxAll,
          (∫ α in (0 : ℝ)..1, Complex.re (CircleMethod.stdExp ((phase p : ℝ) * α))) =
            if a₀ * (∏ i : Fin d, (p.1 i) ^ (i.1 + 1)) +
                b₀ * (∏ i : Fin d, (p.2.1 i) ^ (i.1 + 1)) =
              c₀ * (∏ i : Fin d, (p.2.2 i) ^ (i.1 + 1)) then 1 else 0 := by
        intro p _
        have hc_int : IntervalIntegrable (fun α ↦ CircleMethod.stdExp ((phase p : ℝ) * α))
            MeasureTheory.volume 0 1 :=
          (by fun_prop : Continuous _).intervalIntegrable 0 1
        have hre_c : (∫ α in (0 : ℝ)..1, Complex.re (CircleMethod.stdExp ((phase p : ℝ) * α))) =
            Complex.re (∫ α in (0 : ℝ)..1, CircleMethod.stdExp ((phase p : ℝ) * α)) := by
          simpa using (Complex.reCLM.intervalIntegral_comp_comm hc_int)
        rw [hre_c, integral_stdExp_int_mul (phase p)]
        have hp_iff : phase p = 0 ↔
            a₀ * (∏ i : Fin d, (p.1 i) ^ (i.1 + 1)) +
              b₀ * (∏ i : Fin d, (p.2.1 i) ^ (i.1 + 1)) =
            c₀ * (∏ i : Fin d, (p.2.2 i) ^ (i.1 + 1)) := by
          dsimp [phase]; omega
        by_cases heq : phase p = 0
        · simp [heq, hp_iff.mp heq]
        · simp [heq, mt hp_iff.mpr heq]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero,
        add_zero, nsmul_eq_mul, mul_one]
    have hre_le_norm : ∀ α : ℝ,
        Complex.re (S₁ α * S₂ α * S₃ (-α)) ≤ ‖S₁ α‖ * ‖S₂ α‖ * ‖S₃ (-α)‖ := fun α ↦
      (Complex.re_le_norm _).trans_eq (by rw [norm_mul, norm_mul])
    exact hmon_le_eq.trans (heq_int.symm.le.trans
      (intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
        hint_re_sum hint_norm_prod fun α _ ↦ hre_le_norm α))
  -- Pointwise norm reflection `‖S₃ (-α)‖ = ‖S₃ α‖`:
  have hS₃_neg : ∀ α : ℝ, ‖S₃ (-α)‖ = ‖S₃ α‖ := fun α ↦ by
    have hconj : S₃ (-α) = starRingEnd ℂ (S₃ α) := by
      dsimp only [S₃]
      rw [monomialExpSum_def, monomialExpSum_def]
      rw [map_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      change CircleMethod.stdExp (↑(c₀ * ∏ i, v i ^ (i.1 + 1)) * -α) =
        star (CircleMethod.stdExp (↑(c₀ * ∏ i, v i ^ (i.1 + 1)) * α))
      rw [CircleMethod.star_stdExp, mul_neg]
    rw [hconj, RCLike.norm_conj]
  -- Cube-moment helper for any `(v₀, V, m)` satisfying the admissible bounds:
  have hcube_mom : ∀ (v₀ : ℕ) (V : Fin d → ℕ) (m : ℕ),
      1 ≤ v₀ → (∀ i, 1 ≤ V i) → (∏ i : Fin d, (V i : ℝ) ^ (i.1 + 1)) ≤ X → 2 ≤ m → m ≤ d →
      (∫ α in (0 : ℝ)..1, ‖monomialExpSum d v₀ V α‖ ^ (3 : ℕ)) ≤
        C_four * X ^ ε₀ * (∏ i : Fin d, (V i : ℝ)) ^ (2 : ℕ) /
          ((∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ m ∣ (i.1 + 1)), (V i : ℝ)) ^
            ((1 : ℝ) / 2)) := by
    intro v₀ V m hv₀ hV1 hVp hm2 hmd
    set PV : ℝ := ∏ i : Fin d, (V i : ℝ)
    set PVm : ℝ := ∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ m ∣ (i.1 + 1)), (V i : ℝ)
    have hPV_pos : 0 < PV := Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (hV1 i)
    have hPVm_pos : 0 < PVm := Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (hV1 i)
    have hm2_bd := h2_mom X v₀ V hX1 hv₀ hVp
    have hm4_bd := h4_mom m hm2 hmd X v₀ V hX1 hv₀ hV1 hVp
    have hcs := integral_cube_le_sqrt_second_fourth (continuous_monomialExpSum d v₀ V).norm
      (by positivity) (by positivity) hm2_bd hm4_bd
    refine hcs.trans_eq ?_
    have hprod_eq : (C₂ * X ^ ε₀ * PV) * (C₄ * X ^ ε₀ * (PV ^ (3 : ℕ) / PVm)) =
        ((C₂ * C₄) * (X ^ ε₀) ^ (2 : ℕ) * (PV ^ (2 : ℕ)) ^ (2 : ℕ)) / PVm := by ring
    have hsq_rpow : ∀ {u : ℝ}, 0 ≤ u → (u ^ (2 : ℕ)) ^ ((1 : ℝ) / 2) = u := fun hu ↦ by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu]; norm_num
    rw [hprod_eq, Real.div_rpow (by positivity) hPVm_pos.le,
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      hsq_rpow (by positivity), hsq_rpow (by positivity)]
  have hB₁_le := hcube_mom a₀ A j hadm.a₀_pos (fun i ↦ (hadm.A_bounds i).1) hadm.prod_A_pow hj2 hjd
  have hB₂_le := hcube_mom b₀ B k hadm.b₀_pos (fun i ↦ (hadm.B_bounds i).1) hadm.prod_B_pow hk2 hkd
  have hB₃_le : (∫ α in (0 : ℝ)..1, ‖S₃ (-α)‖ ^ (3 : ℕ)) ≤
      C_four * X ^ ε₀ * (∏ i : Fin d, (C i : ℝ)) ^ (2 : ℕ) /
        ((∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ ℓ ∣ (i.1 + 1)), (C i : ℝ)) ^
          ((1 : ℝ) / 2)) := by
    simp_rw [hS₃_neg]
    exact hcube_mom c₀ C ℓ hadm.c₀_pos (fun i ↦ (hadm.C_bounds i).1) hadm.prod_C_pow_high hℓ2 hℓd
  set PA : ℝ := ∏ i : Fin d, (A i : ℝ)
  set PB : ℝ := ∏ i : Fin d, (B i : ℝ)
  set PC : ℝ := ∏ i : Fin d, (C i : ℝ)
  set PAj : ℝ := ∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ j ∣ (i.1 + 1)), (A i : ℝ)
  set PBk : ℝ := ∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ k ∣ (i.1 + 1)), (B i : ℝ)
  set PCℓ : ℝ := ∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ ℓ ∣ (i.1 + 1)), (C i : ℝ)
  have hPA_pos : 0 < PA := Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (hadm.A_bounds i).1
  have hPB_pos : 0 < PB := Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (hadm.B_bounds i).1
  have hPC_pos : 0 < PC := Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (hadm.C_bounds i).1
  have hPAj_pos : 0 < PAj := Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (hadm.A_bounds i).1
  have hPBk_pos : 0 < PBk := Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (hadm.B_bounds i).1
  have hPCℓ_pos : 0 < PCℓ := Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (hadm.C_bounds i).1
  have hhold := integral_prod_three_le_rpow_three
    (continuous_monomialExpSum d a₀ A).norm
    (continuous_monomialExpSum d b₀ B).norm
    (((continuous_monomialExpSum d c₀ C).comp continuous_neg).norm)
    (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    (by positivity) (by positivity) (by positivity) hB₁_le hB₂_le hB₃_le
  have hcube_rpow : ∀ {u : ℝ}, 0 ≤ u → (u ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) = u := fun hu ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu]; norm_num
  have hABC_prod : PA * PB * PC ≤ X ^ (lam + 3 * ε₀ / 4) := by
    have : PA * PB * PC = ∏ i : Fin d, ((A i : ℝ) * B i * C i) := by
      dsimp [PA, PB, PC]; rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact this ▸ hadm.prod_ABC_high
  have hABC_sq3 : ((PA * PB * PC) ^ (2 : ℕ)) ^ ((1 : ℝ) / 3) ≤ X ^ (2 * lam / 3 + 2 * ε₀) := by
    calc ((PA * PB * PC) ^ (2 : ℕ)) ^ ((1 : ℝ) / 3)
        ≤ ((X ^ (lam + 3 * ε₀ / 4)) ^ (2 : ℕ)) ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow (by positivity)
            (pow_le_pow_left₀ (by positivity) hABC_prod 2) (by norm_num)
      _ = X ^ (2 * lam / 3 + ε₀ / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le, ← Real.rpow_mul hX_pos.le]
          congr 1; ring
      _ ≤ X ^ (2 * lam / 3 + 2 * ε₀) :=
          Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hrhs_simp : ((C_four * X ^ ε₀ * PA ^ (2 : ℕ) / PAj ^ ((1 : ℝ) / 2)) *
      (C_four * X ^ ε₀ * PB ^ (2 : ℕ) / PBk ^ ((1 : ℝ) / 2)) *
      (C_four * X ^ ε₀ * PC ^ (2 : ℕ) / PCℓ ^ ((1 : ℝ) / 2))) ^ ((1 : ℝ) / 3) =
      C_four * (X ^ ε₀ * ((PA * PB * PC) ^ (2 : ℕ)) ^ ((1 : ℝ) / 3) /
        (PAj * PBk * PCℓ) ^ ((1 : ℝ) / 6)) := by
    have hnum_den : (C_four * X ^ ε₀ * PA ^ (2 : ℕ) / PAj ^ ((1 : ℝ) / 2)) *
        (C_four * X ^ ε₀ * PB ^ (2 : ℕ) / PBk ^ ((1 : ℝ) / 2)) *
        (C_four * X ^ ε₀ * PC ^ (2 : ℕ) / PCℓ ^ ((1 : ℝ) / 2)) =
        ((C_four * X ^ ε₀) ^ (3 : ℕ) * (PA * PB * PC) ^ (2 : ℕ)) /
          (PAj ^ ((1 : ℝ) / 2) * PBk ^ ((1 : ℝ) / 2) * PCℓ ^ ((1 : ℝ) / 2)) := by ring
    have hden_eq : (PAj ^ ((1 : ℝ) / 2) * PBk ^ ((1 : ℝ) / 2) * PCℓ ^ ((1 : ℝ) / 2)) ^
        ((1 : ℝ) / 3) = (PAj * PBk * PCℓ) ^ ((1 : ℝ) / 6) := by
      rw [← Real.mul_rpow hPAj_pos.le hPBk_pos.le, ← Real.mul_rpow (by positivity) hPCℓ_pos.le,
        ← Real.rpow_mul (by positivity)]
      norm_num
    rw [hnum_den, Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), hcube_rpow (by positivity), hden_eq]
    ring
  calc (monomialCount d a₀ b₀ c₀ A B C : ℝ)
      ≤ ∫ α in (0 : ℝ)..1, ‖S₁ α‖ * ‖S₂ α‖ * ‖S₃ (-α)‖ := horth_count
    _ ≤ C_four * (X ^ ε₀ * ((PA * PB * PC) ^ (2 : ℕ)) ^ ((1 : ℝ) / 3) /
          (PAj * PBk * PCℓ) ^ ((1 : ℝ) / 6)) := hhold.trans_eq hrhs_simp
    _ ≤ C_four * (X ^ ε₀ * X ^ (2 * lam / 3 + 2 * ε₀) /
          (PAj * PBk * PCℓ) ^ ((1 : ℝ) / 6)) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hABC_sq3 (by positivity)) (by positivity))
          hC_four_pos.le
    _ = C_four * (X ^ (2 * lam / 3 + 3 * ε₀) /
          (PAj * PBk * PCℓ) ^ ((1 : ℝ) / 6)) := by
        rw [← Real.rpow_add hX_pos]
        congr 3; ring

end Papers.arxiv_2410_12234
