module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio J. Fernández, María Medina, Angela
   Pistoia, "Blowing-up solutions to competitive critical systems in dimension 3",
   arXiv:2411.07951, https://arxiv.org/abs/2411.07951, DOI: https://doi.org/10.4171/rmi/1597.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07951.NonlocalLinear

/-!
# Nonlocal Nonlinear Contraction and `C¹` Lyapunov–Schmidt Theory (`P.nonlinear3`)

Proves Lipschitz contraction of `(\tilde{\mathcal{N}}_1^*, \tilde{\mathcal{N}}_2^*)` and
Proposition `\ref{P.nonlinear3}` (`C¹` existence and uniqueness for the projected nonlocal
Lyapunov–Schmidt system `\eqref{E.nonlinearProjected3}`) for Fernández–Medina–Pistoia
(*Blowing-up solutions to competitive critical systems in dimension 3*, `arXiv:2411.07951`).

## Main declarations

* `Papers.arxiv_2411_07951.norm_tildeN1Star_tildeN2Star_sub_le`:
  `O(1 / |log δ_β|)` Lipschitz contraction of `(\tilde{\mathcal{N}}_1^*, \tilde{\mathcal{N}}_2^*)`
  in `\dot{H}^1(ℝ³)`.
* `prop_nonlinear3`:
  Proposition `\ref{P.nonlinear3}` (`arXiv:2411.07951`, L1593–1603).

## Source correspondence

* `FMP-2025-09-17.tex` (`arXiv:2411.07951`):
  * Proposition `\ref{P.nonlinear3}` (L1593–1639):
    `norm_tildeN1Star_tildeN2Star_sub_le`, `prop_nonlinear3`.

## Formalization Notes

None in this module (uses the repaired projection `P_{X_k}(Z_{k,t})` from
`SymmetryAndProjections.lean`; see `README.md` (`## Formalization Notes`)).
-/

public section

noncomputable section

open ContinuousLinearMap EuclideanGeometry Filter InnerProductSpace MeasureTheory Metric Real Set
open TopologicalSpace Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2411_07951

private lemma fact_dual_nn : Fact ((1 : ℝ≥0∞) ≤ Sobolev.sobolevDualExp 3) :=
  ⟨Sobolev.one_le_sobolevDualExp (by omega : 3 ≤ 3)⟩

private def projTildeXk (m k : ℕ) : DotH1 →L[ℝ] DotH1 :=
  (tildeXk m k).starProjection

private lemma projTildeXk_eq_self_iff (m k : ℕ) (u : DotH1) :
    projTildeXk m k u = u ↔ u ∈ tildeXk m k :=
  Submodule.starProjection_eq_self_iff

private lemma projTildeXk_range (m k : ℕ) (u : DotH1) :
    projTildeXk m k u ∈ tildeXk m k :=
  Submodule.starProjection_apply_mem (tildeXk m k) u

private lemma projTildeXk_symm (m k : ℕ) (u v : DotH1) :
    ⟪projTildeXk m k u, v⟫_ℝ = ⟪u, projTildeXk m k v⟫_ℝ :=
  inner_starProjection_left (tildeXk m k) u v

/-! ### 3. Contraction of `\tilde{\mathbf{N}}^*` and Proposition `\ref{P.nonlinear3}` -/

private lemma abs_sq_mul_cube_sub_le_nn {a b x₁ x₂ y₁ y₂ P Q du dv : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hP : 0 ≤ P) (haQ : a ≤ Q) (hbQ : b ≤ Q) (hPQ : P ≤ Q)
    (hx₂ : 0 ≤ x₂) (hy₁ : 0 ≤ y₁) (hdu : 0 ≤ du) (hdv : 0 ≤ dv)
    (hx2_le : x₂ ≤ a + P) (hy1_le : y₁ ≤ b + P)
    (hdx : |x₁ ^ 2 - x₂ ^ 2| ≤ 2 * (a + P) * du)
    (hdy : |y₁ ^ 3 - y₂ ^ 3| ≤ 3 * (b + P) ^ 2 * dv) :
    |x₁ ^ 2 * y₁ ^ 3 - x₂ ^ 2 * y₂ ^ 3| ≤
      2 * a * b ^ 3 * du + 3 * a ^ 2 * b ^ 2 * dv + 45 * (P * Q ^ 3 * (du + dv)) := by
  have hQ : 0 ≤ Q := ha.trans haQ
  have sq_bd {z : ℝ} (hz : z ≤ Q) : (z + P) ^ 2 ≤ z ^ 2 + 3 * P * Q := by nlinarith
  have hy13 : y₁ ^ 3 ≤ b ^ 3 + 7 * P * Q ^ 2 := by
    have : 3 * b ^ 2 + 3 * b * P + P ^ 2 ≤ 7 * Q ^ 2 := by
      nlinarith [pow_le_pow_left₀ hb hbQ 2, pow_le_pow_left₀ hP hPQ 2, mul_le_mul hbQ hPQ hP hQ]
    calc y₁ ^ 3 ≤ (b + P) ^ 3 := pow_le_pow_left₀ hy₁ hy1_le 3
      _ = b ^ 3 + P * (3 * b ^ 2 + 3 * b * P + P ^ 2) := by ring
      _ ≤ b ^ 3 + 7 * P * Q ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left this hP]
  have h1 : |(x₁ ^ 2 - x₂ ^ 2) * y₁ ^ 3| ≤ (2 * a * b ^ 3 + 30 * P * Q ^ 3) * du := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hy₁ 3)]
    have h30 : (14 * a * Q ^ 2 + 2 * b ^ 3 + 14 * P * Q ^ 2) * P ≤ 30 * P * Q ^ 3 := by
      have : 14 * a * Q ^ 2 + 2 * b ^ 3 + 14 * P * Q ^ 2 ≤ 30 * Q ^ 3 := by
        nlinarith [pow_le_pow_left₀ hb hbQ 3, sq_nonneg Q]
      nlinarith [mul_le_mul_of_nonneg_right this hP]
    calc |x₁ ^ 2 - x₂ ^ 2| * y₁ ^ 3 ≤ (2 * (a + P) * du) * (b ^ 3 + 7 * P * Q ^ 2) :=
          mul_le_mul hdx hy13 (pow_nonneg hy₁ 3) (by positivity)
      _ = (2 * a * b ^ 3 + (14 * a * Q ^ 2 + 2 * b ^ 3 + 14 * P * Q ^ 2) * P) * du := by ring
      _ ≤ (2 * a * b ^ 3 + 30 * P * Q ^ 3) * du := by nlinarith
  have h2 : |x₂ ^ 2 * (y₁ ^ 3 - y₂ ^ 3)| ≤ (3 * a ^ 2 * b ^ 2 + 45 * P * Q ^ 3) * dv := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hx₂ 2)]
    have h45 : (9 * a ^ 2 * Q + 9 * b ^ 2 * Q + 27 * P * Q ^ 2) * P ≤ 45 * P * Q ^ 3 := by
      have : 9 * a ^ 2 * Q + 9 * b ^ 2 * Q + 27 * P * Q ^ 2 ≤ 45 * Q ^ 3 := by
        nlinarith [pow_le_pow_left₀ ha haQ 2, pow_le_pow_left₀ hb hbQ 2, sq_nonneg Q]
      nlinarith [mul_le_mul_of_nonneg_right this hP]
    calc x₂ ^ 2 * |y₁ ^ 3 - y₂ ^ 3| ≤ (a ^ 2 + 3 * P * Q) * (3 * (b ^ 2 + 3 * P * Q) * dv) :=
          mul_le_mul ((pow_le_pow_left₀ hx₂ hx2_le 2).trans (sq_bd haQ))
            (hdy.trans (by gcongr; exact sq_bd hbQ)) (abs_nonneg _) (by positivity)
      _ = (3 * a ^ 2 * b ^ 2 + (9 * a ^ 2 * Q + 9 * b ^ 2 * Q + 27 * P * Q ^ 2) * P) * dv := by
          ring
      _ ≤ (3 * a ^ 2 * b ^ 2 + 45 * P * Q ^ 3) * dv := by nlinarith
  rw [show x₁ ^ 2 * y₁ ^ 3 - x₂ ^ 2 * y₂ ^ 3 =
    (x₁ ^ 2 - x₂ ^ 2) * y₁ ^ 3 + x₂ ^ 2 * (y₁ ^ 3 - y₂ ^ 3) by ring]
  have hsum := (abs_add_le _ _).trans (add_le_add h1 h2)
  linarith [mul_nonneg (mul_nonneg hP (pow_nonneg hQ 3)) hdu,
    mul_nonneg (mul_nonneg hP (pow_nonneg hQ 3)) hdv]

private lemma norm_posPartBilinRiesz_add_sub_le {aH bH : DotH1}
    {a b : EuclideanSpace ℝ (Fin 3) → ℝ}
    (ha_ae : embVal aH =ᵐ[volume] a) (hb_ae : embVal bH =ᵐ[volume] b)
    (ha_nn : ∀ x, 0 ≤ a x) (hb_nn : ∀ x, 0 ≤ b x)
    {Ca Cb Cab3 Ca2b2 B : ℝ} (hCa : 0 ≤ Ca) (hCb : 0 ≤ Cb)
    (_hCab3 : 0 ≤ Cab3) (_hCa2b2 : 0 ≤ Ca2b2) (hB : 0 ≤ B)
    (ha_m : MemLp a 6 volume) (ha_n : (eLpNorm a 6 volume).toReal ≤ Ca)
    (hb_m : MemLp b 6 volume) (hb_n : (eLpNorm b 6 volume).toReal ≤ Cb)
    (hab3_m : MemLp (fun x ↦ a x * b x ^ 3) (ENNReal.ofReal (3 / 2 : ℝ)) volume)
    (hab3_n : (eLpNorm (fun x ↦ a x * b x ^ 3) (ENNReal.ofReal (3 / 2 : ℝ)) volume).toReal ≤ Cab3)
    (ha2b2_m : MemLp (fun x ↦ a x ^ 2 * b x ^ 2) (ENNReal.ofReal (3 / 2 : ℝ)) volume)
    (ha2b2_n :
      (eLpNorm (fun x ↦ a x ^ 2 * b x ^ 2) (ENNReal.ofReal (3 / 2 : ℝ)) volume).toReal ≤ Ca2b2)
    {h₁ h₂ w₁ w₂ : DotH1} (h1_bd : ‖h₁‖ + ‖w₁‖ ≤ B) (h2_bd : ‖h₂‖ + ‖w₂‖ ≤ B) :
    let S := TauCeti.sharpSobolevConst 3 2
    ‖posPartBilinRiesz (aH + h₁) (bH + w₁) - posPartBilinRiesz (aH + h₂) (bH + w₂)‖ ≤
      S * (180 * S ^ 2 * B * (Ca + Cb + 4 * S * B) ^ 3 + 2 * S * Cab3 + 3 * S * Ca2b2) *
        (‖h₁ - h₂‖ + ‖w₁ - w₂‖) := by
  let _ := fact_dual_nn
  set S := TauCeti.sharpSobolevConst 3 2
  have hS : 0 < S := TauCeti.sharpSobolevConst_pos (by norm_num : (1 : ℝ) < 2) (by norm_num)
  let abs6 (z : DotH1) : MemLp (fun x ↦ |embVal z x|) 6 volume :=
    (memLp_embVal z).norm.ae_eq (ae_of_all _ fun _ ↦ Real.norm_eq_abs _)
  have eabs6 (z : DotH1) : (eLpNorm (fun x ↦ |embVal z x|) 6 volume).toReal ≤ S * ‖z‖ := by
    simpa only [← Real.norm_eq_abs, eLpNorm_norm _ (memLp_embVal z).aestronglyMeasurable] using
      eLpNorm_six_embVal_toReal_le z
  let P := fun x ↦ |embVal h₁ x| + |embVal h₂ x| + |embVal w₁ x| + |embVal w₂ x|
  let Q := fun x ↦ a x + b x + P x
  let dh := fun x ↦ |embVal h₁ x - embVal h₂ x|
  let dw := fun x ↦ |embVal w₁ x - embVal w₂ x|
  let d := fun x ↦ dh x + dw x
  have hP_m : MemLp P 6 volume := (((abs6 h₁).add (abs6 h₂)).add (abs6 w₁)).add (abs6 w₂)
  have hQ_m : MemLp Q 6 volume := (ha_m.add hb_m).add hP_m
  have hdh_m : MemLp dh 6 volume :=
    ((memLp_embVal h₁).sub (memLp_embVal h₂)).norm.ae_eq (ae_of_all _ fun _ ↦ Real.norm_eq_abs _)
  have hdw_m : MemLp dw 6 volume :=
    ((memLp_embVal w₁).sub (memLp_embVal w₂)).norm.ae_eq (ae_of_all _ fun _ ↦ Real.norm_eq_abs _)
  have hd_m : MemLp d 6 volume := hdh_m.add hdw_m
  have hP_n : (eLpNorm P 6 volume).toReal ≤ 4 * S * B := by
    have h12 := eLpNorm_six_add_toReal_le (abs6 h₁) (abs6 h₂) (eabs6 h₁) (eabs6 h₂)
    have h123 := eLpNorm_six_add_toReal_le ((abs6 h₁).add (abs6 h₂)) (abs6 w₁) h12 (eabs6 w₁)
    have h1234 := eLpNorm_six_add_toReal_le (((abs6 h₁).add (abs6 h₂)).add (abs6 w₁))
      (abs6 w₂) h123 (eabs6 w₂)
    calc (eLpNorm P 6 volume).toReal ≤ S * ‖h₁‖ + S * ‖h₂‖ + S * ‖w₁‖ + S * ‖w₂‖ := h1234
      _ = S * ((‖h₁‖ + ‖w₁‖) + (‖h₂‖ + ‖w₂‖)) := by ring
      _ ≤ S * (B + B) := by gcongr
      _ ≤ 4 * S * B := by nlinarith [hS.le]
  let MQ := Ca + Cb + 4 * S * B
  have hMQ_nn : 0 ≤ MQ := by dsimp only [MQ]; positivity
  have hQ_n : (eLpNorm Q 6 volume).toReal ≤ MQ :=
    eLpNorm_six_add_toReal_le (ha_m.add hb_m) hP_m
      (eLpNorm_six_add_toReal_le ha_m hb_m ha_n hb_n) hP_n
  have hd_n : (eLpNorm d 6 volume).toReal ≤ S * (‖h₁ - h₂‖ + ‖w₁ - w₂‖) :=
    (eLpNorm_six_add_toReal_le hdh_m hdw_m (eLpNorm_six_abs_sub_le h₁ h₂)
      (eLpNorm_six_abs_sub_le w₁ w₂)).trans_eq (by ring)
  let fn1 := fun x ↦ max (embVal (aH + h₁) x) 0 ^ 2 * max (embVal (bH + w₁) x) 0 ^ 3
  let fn2 := fun x ↦ max (embVal (aH + h₂) x) 0 ^ 2 * max (embVal (bH + w₂) x) 0 ^ 3
  have hfn1_m : MemLp fn1 (Sobolev.sobolevDualExp 3) volume :=
    (memLp_dual_of_five_memLp_six (memLp_posPart_six (memLp_embVal (aH + h₁)))
      (memLp_posPart_six (memLp_embVal (aH + h₁)))
      (memLp_posPart_six (memLp_embVal (bH + w₁)))
      (memLp_posPart_six (memLp_embVal (bH + w₁)))
      (memLp_posPart_six (memLp_embVal (bH + w₁)))).ae_eq (ae_of_all _ fun _ ↦ by ring)
  have hfn2_m : MemLp fn2 (Sobolev.sobolevDualExp 3) volume :=
    (memLp_dual_of_five_memLp_six (memLp_posPart_six (memLp_embVal (aH + h₂)))
      (memLp_posPart_six (memLp_embVal (aH + h₂)))
      (memLp_posPart_six (memLp_embVal (bH + w₂)))
      (memLp_posPart_six (memLp_embVal (bH + w₂)))
      (memLp_posPart_six (memLp_embVal (bH + w₂)))).ae_eq (ae_of_all _ fun _ ↦ by ring)
  have hdiff_m : MemLp (fun x ↦ fn1 x - fn2 x) (Sobolev.sobolevDualExp 3) volume :=
    hfn1_m.sub hfn2_m
  have h_riesz : posPartBilinRiesz (aH + h₁) (bH + w₁) - posPartBilinRiesz (aH + h₂) (bH + w₂) =
      rieszInv (hdiff_m.toLp (fun x ↦ fn1 x - fn2 x)) := by
    refine (eq_rieszInv_toLp_iff hdiff_m).mpr fun z ↦ ?_
    rw [inner_sub_left, inner_posPartBilinRiesz, inner_posPartBilinRiesz,
      ← integral_sub (integrable_mul_embVal hfn1_m z) (integrable_mul_embVal hfn2_m z)]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only [fn1, fn2]; ring)
  let g1 := fun x ↦ 45 * (P x * Q x * Q x * Q x * d x)
  let g2 := fun x ↦ 2 * (a x * b x ^ 3 * dh x)
  let g3 := fun x ↦ 3 * (a x ^ 2 * b x ^ 2 * dw x)
  have hg1_m : MemLp g1 (Sobolev.sobolevDualExp 3) volume :=
    (memLp_dual_of_five_memLp_six hP_m hQ_m hQ_m hQ_m hd_m).const_mul 45
  have hg2_m : MemLp g2 (Sobolev.sobolevDualExp 3) volume :=
    ((memLp_dual_of_three_halves_six hab3_m hdh_m).const_mul 2).ae_eq (ae_of_all _ fun _ ↦ rfl)
  have hg3_m : MemLp g3 (Sobolev.sobolevDualExp 3) volume :=
    ((memLp_dual_of_three_halves_six ha2b2_m hdw_m).const_mul 3).ae_eq (ae_of_all _ fun _ ↦ rfl)
  have hP0 (x) : 0 ≤ P x := by dsimp only [P]; positivity
  have hQ0 (x) : 0 ≤ Q x := add_nonneg (add_nonneg (ha_nn x) (hb_nn x)) (hP0 x)
  have hd0 (x) : 0 ≤ d x := by dsimp only [d, dh, dw]; positivity
  have hg1_n : ‖hg1_m.toLp g1‖ ≤ 180 * S ^ 2 * B * MQ ^ 3 * (‖h₁ - h₂‖ + ‖w₁ - w₂‖) := by
    have hb := norm_toLp_dual_le_mul_five_six hg1_m hP_m hQ_m hQ_m hQ_m hd_m (c := 45)
      (by norm_num) (ae_of_all _ fun x ↦ by
        rw [abs_of_nonneg (by
            dsimp only [g1]; have := hP0 x; have := hQ0 x; have := hd0 x; positivity),
          abs_of_nonneg (hP0 x), abs_of_nonneg (hQ0 x), abs_of_nonneg (hd0 x)]
        exact le_of_eq (by dsimp only [g1]; ring))
    calc ‖hg1_m.toLp g1‖
        ≤ 45 * (4 * S * B) * MQ * MQ * MQ * (S * (‖h₁ - h₂‖ + ‖w₁ - w₂‖)) :=
          hb.trans (by gcongr)
      _ = 180 * S ^ 2 * B * MQ ^ 3 * (‖h₁ - h₂‖ + ‖w₁ - w₂‖) := by ring
  have hg2_n : ‖hg2_m.toLp g2‖ ≤ 2 * S * Cab3 * (‖h₁ - h₂‖ + ‖w₁ - w₂‖) := by
    have hb := norm_toLp_dual_le_mul_three_halves_six hg2_m hab3_m hdh_m (c := 2) (by norm_num)
      (ae_of_all _ fun x ↦ by
        have hab0 : 0 ≤ a x * b x ^ 3 := mul_nonneg (ha_nn x) (pow_nonneg (hb_nn x) 3)
        rw [abs_of_nonneg (mul_nonneg two_pos.le (mul_nonneg hab0 (abs_nonneg _))),
          abs_of_nonneg hab0, abs_of_nonneg (abs_nonneg _)]
        exact le_of_eq (by ring))
    have hh_le : ‖h₁ - h₂‖ ≤ ‖h₁ - h₂‖ + ‖w₁ - w₂‖ := le_add_of_nonneg_right (norm_nonneg _)
    calc ‖hg2_m.toLp g2‖
        ≤ 2 * Cab3 * (S * ‖h₁ - h₂‖) :=
          hb.trans (mul_le_mul (mul_le_mul_of_nonneg_left hab3_n two_pos.le)
            (eLpNorm_six_abs_sub_le h₁ h₂) ENNReal.toReal_nonneg (by positivity))
      _ ≤ 2 * Cab3 * (S * (‖h₁ - h₂‖ + ‖w₁ - w₂‖)) := by gcongr
      _ = 2 * S * Cab3 * (‖h₁ - h₂‖ + ‖w₁ - w₂‖) := by ring
  have hg3_n : ‖hg3_m.toLp g3‖ ≤ 3 * S * Ca2b2 * (‖h₁ - h₂‖ + ‖w₁ - w₂‖) := by
    have hb := norm_toLp_dual_le_mul_three_halves_six hg3_m ha2b2_m hdw_m (c := 3) (by norm_num)
      (ae_of_all _ fun x ↦ by
        have hab0 : 0 ≤ a x ^ 2 * b x ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
        rw [abs_of_nonneg (mul_nonneg (by norm_num) (mul_nonneg hab0 (abs_nonneg _))),
          abs_of_nonneg hab0, abs_of_nonneg (abs_nonneg _)]
        exact le_of_eq (by ring))
    have hw_le : ‖w₁ - w₂‖ ≤ ‖h₁ - h₂‖ + ‖w₁ - w₂‖ := le_add_of_nonneg_left (norm_nonneg _)
    calc ‖hg3_m.toLp g3‖
        ≤ 3 * Ca2b2 * (S * ‖w₁ - w₂‖) :=
          hb.trans (mul_le_mul (mul_le_mul_of_nonneg_left ha2b2_n (by norm_num))
            (eLpNorm_six_abs_sub_le w₁ w₂) ENNReal.toReal_nonneg (by positivity))
      _ ≤ 3 * Ca2b2 * (S * (‖h₁ - h₂‖ + ‖w₁ - w₂‖)) := by gcongr
      _ = 3 * S * Ca2b2 * (‖h₁ - h₂‖ + ‖w₁ - w₂‖) := by ring
  have hg12 := hg1_m.add hg2_m
  have hg_all := hg12.add hg3_m
  have hpt : ∀ᵐ x ∂volume, |fn1 x - fn2 x| ≤ |g1 x + g2 x + g3 x| := by
    filter_upwards [ha_ae, hb_ae, embVal_add_ae aH h₁, embVal_add_ae aH h₂,
      embVal_add_ae bH w₁, embVal_add_ae bH w₂] with x hax hbx ha1 ha2 hb1 hb2
    dsimp only [fn1, fn2]
    rw [ha1, ha2, hb1, hb2, hax, hbx]
    have hP_u : |embVal h₁ x| + |embVal h₂ x| ≤ P x := by
      dsimp only [P]
      linarith only [abs_nonneg (embVal w₁ x), abs_nonneg (embVal w₂ x)]
    have hP_v : |embVal w₁ x| + |embVal w₂ x| ≤ P x := by
      dsimp only [P]
      linarith only [abs_nonneg (embVal h₁ x), abs_nonneg (embVal h₂ x)]
    have hdx : |max (a x + embVal h₁ x) 0 ^ 2 - max (a x + embVal h₂ x) 0 ^ 2| ≤
        2 * (a x + P x) * dh x := by
      have h0 := abs_posPart_pow_sub_le (n := 2) (by omega) (ha_nn x)
        (u₁ := embVal h₁ x) (u₂ := embVal h₂ x)
      rw [Nat.cast_ofNat, show 2 - 1 = 1 from rfl, pow_one, add_assoc (a x)] at h0
      dsimp only [dh]
      exact h0.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl hP_u) two_pos.le) (abs_nonneg _))
    have hdy : |max (b x + embVal w₁ x) 0 ^ 3 - max (b x + embVal w₂ x) 0 ^ 3| ≤
        3 * (b x + P x) ^ 2 * dw x := by
      have h0 := abs_posPart_pow_sub_le (n := 3) (by omega) (hb_nn x)
        (u₁ := embVal w₁ x) (u₂ := embVal w₂ x)
      rw [Nat.cast_ofNat, show 3 - 1 = 2 from rfl, add_assoc (b x)] at h0
      dsimp only [dw]
      exact h0.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (add_nonneg (hb_nn x) (by positivity))
            (add_le_add le_rfl hP_v) 2) (by norm_num)) (abs_nonneg _))
    have h23 := abs_sq_mul_cube_sub_le_nn (Q := Q x) (ha_nn x) (hb_nn x) (hP0 x)
      (by dsimp only [Q]; linarith only [hb_nn x, hP0 x])
      (by dsimp only [Q]; linarith only [ha_nn x, hP0 x])
      (by dsimp only [Q]; linarith only [ha_nn x, hb_nn x])
      (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (abs_nonneg _)
      (max_le
        (by linarith only [hP_u, le_abs_self (embVal h₂ x), abs_nonneg (embVal h₁ x)])
        (add_nonneg (ha_nn x) (hP0 x)))
      (max_le
        (by linarith only [hP_v, le_abs_self (embVal w₁ x), abs_nonneg (embVal w₂ x)])
        (add_nonneg (hb_nn x) (hP0 x)))
      hdx hdy
    rw [abs_of_nonneg (show 0 ≤ g1 x + g2 x + g3 x from by
      have := hP0 x; have := hQ0 x; have := hd0 x
      have := ha_nn x; have := hb_nn x
      dsimp only [g1, g2, g3, dh, dw]; positivity)]
    exact h23.trans_eq (by dsimp only [g1, g2, g3, P, Q, d, dh, dw]; ring)
  have h_lp := (norm_toLp_dual_le_of_mono hdiff_m hg_all hpt).trans
    ((norm_toLp_dual_le_add hg_all hg12 hg3_m (ae_of_all _ fun _ ↦ abs_add_le _ _)).trans
      (add_le_add
        (norm_toLp_dual_le_add hg12 hg1_m hg2_m (ae_of_all _ fun _ ↦ abs_add_le _ _)) le_rfl))
  have h_sum := h_lp.trans (add_le_add (add_le_add hg1_n hg2_n) hg3_n)
  rw [h_riesz]
  calc ‖rieszInv (hdiff_m.toLp (fun x ↦ fn1 x - fn2 x))‖
      ≤ S * ‖hdiff_m.toLp (fun x ↦ fn1 x - fn2 x)‖ := norm_rieszInv_le _
    _ ≤ S * (180 * S ^ 2 * B * MQ ^ 3 * (‖h₁ - h₂‖ + ‖w₁ - w₂‖) +
          2 * S * Cab3 * (‖h₁ - h₂‖ + ‖w₁ - w₂‖) +
          3 * S * Ca2b2 * (‖h₁ - h₂‖ + ‖w₁ - w₂‖)) :=
        mul_le_mul_of_nonneg_left h_sum hS.le
    _ = S * (180 * S ^ 2 * B * MQ ^ 3 + 2 * S * Cab3 + 3 * S * Ca2b2) *
          (‖h₁ - h₂‖ + ‖w₁ - w₂‖) := by ring

private lemma cancel_smul_sub_lie_nn (L : DotH1 ≃ₗᵢ[ℝ] DotH1) (β : ℝ)
    {a₁ a₂ x₁ x₂ : DotH1} (y₀ : DotH1) (h1 : a₁ = L x₁) (h2 : a₂ = L x₂) :
    β • (a₁ - y₀) - β • (a₂ - y₀) = L (β • (x₁ - x₂)) := by
  subst h1; subst h2
  rw [lie_d1p0_map_smul, lie_d1p0_map_sub, smul_sub, smul_sub, sub_sub_sub_cancel_right,
    ← smul_sub]

private lemma cancel_smul_sub_same_nn (α : ℝ) {a₁ a₂ b₁ b₂ : DotH1} (y₀ : DotH1)
    (h1 : a₁ = b₁) (h2 : a₂ = b₂) :
    α • (a₁ - y₀) - α • (a₂ - y₀) = α • (b₁ - b₂) := by
  subst h1; subst h2
  rw [smul_sub, smul_sub, sub_sub_sub_cancel_right, ← smul_sub]

private lemma add_sub_add_nn (a₁ a₂ s₁ s₂ : DotH1) :
    (a₁ + s₁) - (a₂ + s₂) = (a₁ - a₂) + (s₁ - s₂) := by abel

private lemma eLpNorm_V_rotPoly_three_halves_le_nn {m k : ℕ} (hm : 3 ≤ m) (hk : 2 ≤ k)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ Cr > 0, ∀ {β : ℝ}, β < -Real.sqrt 2 → ∀ {t : ℝ}, t ∈ Icc a b →
      ∀ (r : Fin (m - 1)), (r : ℕ) ≠ 0 →
        let Vr := fun x ↦ V k t β (rotPoly (m - 1) k r x)
        (eLpNorm (fun x ↦ V k t β x * Vr x ^ 3) (ENNReal.ofReal (3 / 2 : ℝ)) volume).toReal ≤
          Cr / |Real.log (deltaBeta β)| ∧
        (eLpNorm (fun x ↦ V k t β x ^ 2 * Vr x ^ 2) (ENNReal.ofReal (3 / 2 : ℝ)) volume).toReal ≤
          Cr / |Real.log (deltaBeta β)| := by
  set S := TauCeti.sharpSobolevConst 3 2
  have hS : 0 < S := TauCeti.sharpSobolevConst_pos (by norm_num : (1 : ℝ) < 2) (by norm_num)
  obtain ⟨β₁, hβ₁, Cr1, hCr1, h_cr1⟩ := integral_V_rpow_mul_V_rotPoly_rpow_le hm hk
    (p := 3 / 2) (q := 9 / 2) (by norm_num) (by norm_num) (by norm_num) ha hab
  obtain ⟨β₂, hβ₂, Cr2, hCr2, h_cr2⟩ := integral_V_rpow_mul_V_rotPoly_rpow_le hm hk
    (p := 3) (q := 3) (by norm_num) (by norm_num) (by norm_num) ha hab
  let β₀ : ℝ := min β₁ β₂
  have hβ₀ : β₀ < -Real.sqrt 2 := lt_of_le_of_lt (min_le_left _ _) hβ₁
  have hβ₀_pos : 0 < |β₀| := by have := one_lt_abs_of_lt_neg_sqrt_two hβ₀; positivity
  let Cv : ℝ := (k : ℝ) * S ^ (-(1 / 2 : ℝ))
  let Cr_32 : ℝ := max ((2 * Cr1) ^ (2 / 3 : ℝ) + (2 * Cr2) ^ (2 / 3 : ℝ))
    (2 * Cv ^ 4 * (16 * |β₀|))
  refine ⟨Cr_32, by dsimp only [Cr_32, Cv]; positivity, fun {β} hβ {t} ht r hr_ne ↦ ?_⟩
  have ht0 : 0 < t := ha.trans_le ht.1
  have hδ := deltaBeta_pos hβ
  set L := |Real.log (deltaBeta β)|
  have hL : 0 < L := by linarith only [two_lt_abs_log_deltaBeta hβ]
  let Lr := rotPolyOp m k r
  have h_emb_r : embVal (Lr (VD1p0 k t β)) =ᵐ[volume]
      fun x ↦ V k t β (rotPoly (m - 1) k r x) := by
    dsimp only [Lr]
    rw [rotPolyOp_def]
    filter_upwards [embVal_d1p0Comp_nn (rotPoly (m - 1) k r) (VD1p0 k t β),
      (rotPoly (m - 1) k r).measurePreserving.quasiMeasurePreserving.ae_eq_comp
        (embVal_VD1p0_ae ht0 hβ)] with x hx1 hx2
    simp only [Function.comp_apply] at hx2
    exact hx1.trans hx2
  let Vr := fun x ↦ V k t β (rotPoly (m - 1) k r x)
  have hm_v : MemLp (V k t β) 6 volume := memLp_V ht0 hβ
  have hm_vr : MemLp Vr 6 volume := (memLp_embVal (Lr (VD1p0 k t β))).ae_eq h_emb_r
  have hn_vr : (eLpNorm Vr 6 volume).toReal ≤ Cv := by
    have heq : eLpNorm (embVal (Lr (VD1p0 k t β))) 6 volume = eLpNorm Vr 6 volume :=
      eLpNorm_congr_ae h_emb_r
    rw [← heq]
    refine (eLpNorm_six_embVal_toReal_le _).trans ?_
    rw [Lr.norm_map]
    have hV_norm : ‖VD1p0 k t β‖ ≤ (k : ℝ) * ‖U_D1p0‖ := by
      rw [VD1p0_def]
      refine (norm_sum_le _ _).trans ?_
      have h_each_j : ∀ j : Fin k, ‖UtjD1p0 k t β j‖ ≤ ‖U_D1p0‖ := fun j ↦ by
        rw [UtjD1p0_def, norm_bubbleD1p0 (mul_pos ht0 hδ)]
      refine (Finset.sum_le_sum fun j _ ↦ h_each_j j).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hU_norm : S * ‖U_D1p0‖ = S ^ (-(1 / 2 : ℝ)) := by
      have hsq : ‖U_D1p0‖ ^ 2 = S ^ (-3 : ℝ) := by
        rw [← integral_U_pow_six_eq_norm_sq, integral_U_pow_six]
      have hn : ‖U_D1p0‖ = S ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_eq_rpow, ← Real.rpow_mul hS.le]
        norm_num
      rw [hn, ← Real.rpow_one_add' hS.le (by norm_num)]; norm_num
    calc S * ‖VD1p0 k t β‖ ≤ S * ((k : ℝ) * ‖U_D1p0‖) := mul_le_mul_of_nonneg_left hV_norm hS.le
      _ = (k : ℝ) * (S * ‖U_D1p0‖) := by ring
      _ = Cv := by rw [hU_norm]
  have hm_vvr3 : MemLp (fun x ↦ V k t β x * Vr x ^ 3) (ENNReal.ofReal (3 / 2 : ℝ)) volume :=
    (memLp_three_halves_of_four_memLp_six hm_v hm_vr hm_vr hm_vr).ae_eq
      (ae_of_all _ fun _ ↦ by ring)
  have hm_v2vr2 : MemLp (fun x ↦ V k t β x ^ 2 * Vr x ^ 2)
      (ENNReal.ofReal (3 / 2 : ℝ)) volume :=
    (memLp_three_halves_of_four_memLp_six hm_v hm_v hm_vr hm_vr).ae_eq
      (ae_of_all _ fun _ ↦ by ring)
  have hδ_sqrt_le : Real.sqrt (deltaBeta β) ≤ 1 / L := by
    have h1β := one_lt_abs_of_lt_neg_sqrt_two hβ
    have hb := sqrt_deltaBeta_mul_abs_eq hβ
    calc Real.sqrt (deltaBeta β) ≤ Real.sqrt (deltaBeta β) * |β| :=
          le_mul_of_one_le_right (Real.sqrt_nonneg _) h1β.le
      _ = 1 / L := hb
  have hδ1 : deltaBeta β ≤ 1 :=
    (deltaBeta_lt_exp_neg_two hβ).le.trans (Real.exp_le_one_iff.mpr (by norm_num))
  rcases le_or_gt β β₀ with hle | hgt
  · have hle1 : β ≤ β₁ := hle.trans (min_le_left _ _)
    have hle2 : β ≤ β₂ := hle.trans (min_le_right _ _)
    have hi1 : ∫ x, (V k t β x * Vr x ^ 3) ^ (3 / 2 : ℝ) ≤
        2 * Cr1 * deltaBeta β ^ (3 / 4 : ℝ) := by
      have hpt : (fun x ↦ (V k t β x * Vr x ^ 3) ^ (3 / 2 : ℝ)) =
          fun x ↦ V k t β x ^ (3 / 2 : ℝ) * Vr x ^ (9 / 2 : ℝ) :=
        funext fun x ↦ by
          dsimp only [Vr]
          rw [Real.mul_rpow (V_nonneg ht0.le hβ x) (pow_nonneg (V_nonneg ht0.le hβ _) 3),
            ← Real.rpow_natCast (V k t β (rotPoly (m - 1) k r x)) 3,
            ← Real.rpow_mul (V_nonneg ht0.le hβ _)]
          norm_num
      rw [hpt]
      refine (h_cr1 hle1 ht r hr_ne).trans ?_
      have h94 : deltaBeta β ^ ((9 / 2 : ℝ) / 2) ≤ deltaBeta β ^ ((3 / 2 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by norm_num)
      rw [show (3 / 2 : ℝ) / 2 = 3 / 4 by norm_num] at h94 ⊢
      exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl h94) hCr1.le).trans_eq (by ring)
    have hi2 : ∫ x, (V k t β x ^ 2 * Vr x ^ 2) ^ (3 / 2 : ℝ) ≤
        2 * Cr2 * deltaBeta β ^ (3 / 2 : ℝ) := by
      have hpt : (fun x ↦ (V k t β x ^ 2 * Vr x ^ 2) ^ (3 / 2 : ℝ)) =
          fun x ↦ V k t β x ^ (3 : ℝ) * Vr x ^ (3 : ℝ) :=
        funext fun x ↦ by
          dsimp only [Vr]
          rw [Real.mul_rpow (sq_nonneg _) (sq_nonneg _),
            ← Real.rpow_natCast (V k t β x) 2, ← Real.rpow_mul (V_nonneg ht0.le hβ x),
            ← Real.rpow_natCast (V k t β (rotPoly (m - 1) k r x)) 2,
            ← Real.rpow_mul (V_nonneg ht0.le hβ _)]
          norm_num
      rw [hpt]
      exact (h_cr2 hle2 ht r hr_ne).trans_eq (by ring)
    have hlp1 := eLpNorm_toReal_le_of_rpow_integral (by norm_num : (1 : ℝ) ≤ 3 / 2) hm_vvr3
      (fun x ↦ mul_nonneg (V_nonneg ht0.le hβ x) (pow_nonneg (V_nonneg ht0.le hβ _) 3))
      (by positivity) hi1
    have hlp2 := eLpNorm_toReal_le_of_rpow_integral (by norm_num : (1 : ℝ) ≤ 3 / 2) hm_v2vr2
      (fun x ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by positivity) hi2
    have he1 : (2 * Cr1 * deltaBeta β ^ (3 / 4 : ℝ)) ^ (1 / (3 / 2 : ℝ)) =
        (2 * Cr1) ^ (2 / 3 : ℝ) * Real.sqrt (deltaBeta β) := by
      rw [show (1 : ℝ) / (3 / 2 : ℝ) = 2 / 3 by norm_num,
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hδ.le,
        show (3 / 4 : ℝ) * (2 / 3 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    have he2 : (2 * Cr2 * deltaBeta β ^ (3 / 2 : ℝ)) ^ (1 / (3 / 2 : ℝ)) =
        (2 * Cr2) ^ (2 / 3 : ℝ) * deltaBeta β := by
      rw [show (1 : ℝ) / (3 / 2 : ℝ) = 2 / 3 by norm_num,
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hδ.le,
        show (3 / 2 : ℝ) * (2 / 3 : ℝ) = 1 by norm_num, Real.rpow_one]
    have hδ_le_sqrt : deltaBeta β ≤ Real.sqrt (deltaBeta β) :=
      (Real.rpow_one (deltaBeta β)).symm.trans_le
        ((Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq
          (Real.sqrt_eq_rpow _).symm)
    have hc1_cr : (2 * Cr1) ^ (2 / 3 : ℝ) ≤ Cr_32 :=
      (le_add_of_nonneg_right (by positivity)).trans (le_max_left _ _)
    have hc2_cr : (2 * Cr2) ^ (2 / 3 : ℝ) ≤ Cr_32 :=
      (le_add_of_nonneg_left (by positivity)).trans (le_max_left _ _)
    refine ⟨?_, ?_⟩
    · calc _ ≤ (2 * Cr1) ^ (2 / 3 : ℝ) * Real.sqrt (deltaBeta β) := hlp1.trans_eq he1
        _ ≤ Cr_32 * (1 / L) := mul_le_mul hc1_cr hδ_sqrt_le (Real.sqrt_nonneg _)
              (by dsimp only [Cr_32]; positivity)
        _ = Cr_32 / L := by ring
    · calc _ ≤ (2 * Cr2) ^ (2 / 3 : ℝ) * deltaBeta β := hlp2.trans_eq he2
        _ ≤ Cr_32 * (1 / L) := mul_le_mul hc2_cr (hδ_le_sqrt.trans hδ_sqrt_le) hδ.le
              (by dsimp only [Cr_32]; positivity)
        _ = Cr_32 / L := by ring
  · have hL_ub : L ≤ 16 * |β₀| := (deltaBeta_ge_and_log_le_of_gt hβ₀ hgt hβ).2
    have hCv4 : 0 ≤ Cv ^ 4 := by dsimp only [Cv]; positivity
    have hcv_le : Cv ^ 4 ≤ Cr_32 / L := by
      rw [le_div_iff₀ hL]
      have h1 : Cv ^ 4 * L ≤ 2 * Cv ^ 4 * (16 * |β₀|) := by
        have hh := mul_le_mul_of_nonneg_left hL_ub hCv4
        have hnn : 0 ≤ Cv ^ 4 * |β₀| := mul_nonneg hCv4 hβ₀_pos.le
        linarith only [hh, hnn]
      exact h1.trans (le_max_right _ _)
    have h_v_n := eLpNorm_six_V_toReal_le (k := k) ht0 hβ
    refine ⟨?_, ?_⟩
    · have heq : (fun x ↦ V k t β x * Vr x ^ 3) =
          fun x ↦ V k t β x * Vr x * Vr x * Vr x := funext fun _ ↦ by ring
      rw [heq]
      exact (((eLpNorm_three_halves_le_mul_four hm_v hm_vr hm_vr hm_vr).trans
        (by gcongr : _ ≤ Cv * Cv * Cv * Cv)).trans_eq (by ring)).trans hcv_le
    · have heq : (fun x ↦ V k t β x ^ 2 * Vr x ^ 2) =
          fun x ↦ V k t β x * V k t β x * Vr x * Vr x := funext fun _ ↦ by ring
      rw [heq]
      exact (((eLpNorm_three_halves_le_mul_four hm_v hm_v hm_vr hm_vr).trans
        (by gcongr : _ ≤ Cv * Cv * Cv * Cv)).trans_eq (by ring)).trans hcv_le

private lemma norm_tildeN1_each_le_nn {m k : ℕ} (hk : 2 ≤ k) {D a b : ℝ}
    (hD : 0 < D) (ha : 0 < a) (hab : a < b) :
    ∃ K₁ > 0, ∀ {β : ℝ}, β < -Real.sqrt 2 → ∀ {t : ℝ}, t ∈ Icc a b →
      ∀ {φ₁ ψ₁ φ₂ ψ₂ : DotH1},
        ‖φ₁‖ + ‖ψ₁‖ ≤ D * deltaBeta β * (1 + |β|) →
        ‖φ₂‖ + ‖ψ₂‖ ≤ D * deltaBeta β * (1 + |β|) →
        ∀ r : Fin (m - 1),
          ‖β • (posPartBilinRiesz (U_D1p0 + φ₁) (rotPolyOp m k r (VD1p0 k t β + ψ₁)) -
              posPartBilinRiesz U_D1p0 (rotPolyOp m k r (VD1p0 k t β))) -
            β • (posPartBilinRiesz (U_D1p0 + φ₂) (rotPolyOp m k r (VD1p0 k t β + ψ₂)) -
              posPartBilinRiesz U_D1p0 (rotPolyOp m k r (VD1p0 k t β)))‖ ≤
            (K₁ / |Real.log (deltaBeta β)|) * (‖φ₁ - φ₂‖ + ‖ψ₁ - ψ₂‖) := by
  set S := TauCeti.sharpSobolevConst 3 2
  have hS : 0 < S := TauCeti.sharpSobolevConst_pos (by norm_num : (1 : ℝ) < 2) (by norm_num)
  obtain ⟨C₁a, hC1a, huv3_a⟩ := eLpNorm_U_V_cubed_le k hk ha hab
  obtain ⟨C₂a, hC2a, hu2v2_a⟩ := eLpNorm_U_sq_V_sq_le k hk ha hab
  let Cu : ℝ := S ^ (-(1 / 2 : ℝ))
  let Cv : ℝ := (k : ℝ) * S ^ (-(1 / 2 : ℝ))
  let MQ1 : ℝ := Cu + Cv + 4 * S * D
  let K_n1 : ℝ := S * (180 * S ^ 2 * D * MQ1 ^ 3 + 2 * S * C₁a + 24 * S * C₂a)
  refine ⟨K_n1, by dsimp only [K_n1, MQ1, Cu, Cv]; positivity,
    fun {β} hβ {t} ht {φ₁ ψ₁ φ₂ ψ₂} h₁ h₂ r ↦ ?_⟩
  have ht0 : 0 < t := ha.trans_le ht.1
  have hδ := deltaBeta_pos hβ
  set L := |Real.log (deltaBeta β)|
  have hL : 0 < L := by linarith only [two_lt_abs_log_deltaBeta hβ]
  set B := D * deltaBeta β * (1 + |β|)
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  have hB_log : B ≤ D / L :=
    ((by dsimp only [B]; ring : B = D * (deltaBeta β * (1 + |β|))).trans_le
      (mul_le_mul_of_nonneg_left (deltaBeta_mul_one_add_abs_le hβ) hD.le)).trans_eq (by ring)
  have hB_le_D : B ≤ D :=
    hB_log.trans (div_le_self hD.le (by linarith only [two_lt_abs_log_deltaBeta hβ]))
  have hβB_log : |β| * B ≤ D / L := by
    have h1β := one_lt_abs_of_lt_neg_sqrt_two hβ
    have hprod : deltaBeta β * |β| ^ 2 = 1 / L ^ 2 := by
      rw [show deltaBeta β * |β| ^ 2 = (Real.sqrt (deltaBeta β) * |β|) ^ 2 by
        rw [mul_pow, Real.sq_sqrt hδ.le], sqrt_deltaBeta_mul_abs_eq hβ]; ring
    have h2L : 2 / L ^ 2 ≤ 1 / L := by
      rw [div_le_div_iff₀ (pow_pos hL 2) hL]; nlinarith only [two_lt_abs_log_deltaBeta hβ]
    have h_abs_sq : |β| * (1 + |β|) ≤ 2 * |β| ^ 2 := by nlinarith only [h1β]
    calc |β| * B = D * deltaBeta β * (|β| * (1 + |β|)) := by dsimp only [B]; ring
      _ ≤ D * deltaBeta β * (2 * |β| ^ 2) := mul_le_mul_of_nonneg_left h_abs_sq (by positivity)
      _ = D * (2 / L ^ 2) := by
          rw [show D * deltaBeta β * (2 * |β| ^ 2) = 2 * D * (deltaBeta β * |β| ^ 2) by ring,
            hprod]; ring
      _ ≤ D * (1 / L) := by gcongr
      _ = D / L := by ring
  let Lr := rotPolyOp m k r
  have h_norm_eq : ‖β • (posPartBilinRiesz (U_D1p0 + φ₁) (Lr (VD1p0 k t β + ψ₁)) -
          posPartBilinRiesz U_D1p0 (Lr (VD1p0 k t β))) -
        β • (posPartBilinRiesz (U_D1p0 + φ₂) (Lr (VD1p0 k t β + ψ₂)) -
          posPartBilinRiesz U_D1p0 (Lr (VD1p0 k t β)))‖ =
      |β| * ‖posPartBilinRiesz (U_D1p0 + Lr.symm φ₁) (VD1p0 k t β + ψ₁) -
          posPartBilinRiesz (U_D1p0 + Lr.symm φ₂) (VD1p0 k t β + ψ₂)‖ := by
    have heq (φ ψ : DotH1) : posPartBilinRiesz (U_D1p0 + φ) (Lr (VD1p0 k t β + ψ)) =
        Lr (posPartBilinRiesz (U_D1p0 + Lr.symm φ) (VD1p0 k t β + ψ)) := by
      let T : DotH1 ≃ₗᵢ[ℝ] DotH1 := Sobolev.d1p0CompLinearIsometryEquiv (rotPoly (m - 1) k r)
      have hLT : Lr = T := rotPolyOp_def m k r
      have h_core : posPartBilinRiesz (U_D1p0 + φ) (T (VD1p0 k t β + ψ)) =
          T (posPartBilinRiesz (U_D1p0 + T.symm φ) (VD1p0 k t β + ψ)) :=
        ((d1p0Comp_posPartBilinRiesz (rotPoly (m - 1) k r)
            (U_D1p0 + T.symm φ) (VD1p0 k t β + ψ)).trans
          (congrArg₂ posPartBilinRiesz
            ((lie_d1p0_map_add _ _ _).trans
              (congrArg₂ (· + ·) (d1p0Comp_U_D1p0 _)
                (LinearIsometryEquiv.apply_symm_apply _ φ))) rfl)).symm
      exact (congrArg (fun f : DotH1 ≃ₗᵢ[ℝ] DotH1 ↦
          posPartBilinRiesz (U_D1p0 + φ) (f (VD1p0 k t β + ψ))) hLT).trans
        (h_core.trans (congrArg (fun f : DotH1 ≃ₗᵢ[ℝ] DotH1 ↦
          f (posPartBilinRiesz (U_D1p0 + f.symm φ) (VD1p0 k t β + ψ))) hLT.symm))
    exact (congrArg norm (cancel_smul_sub_lie_nn Lr β _ (heq φ₁ ψ₁) (heq φ₂ ψ₂))).trans
      ((Lr.norm_map _).trans
        ((norm_smul β _).trans (congrArg (· * _) (Real.norm_eq_abs β))))
  rw [h_norm_eq]
  have h1' : ‖Lr.symm φ₁‖ + ‖ψ₁‖ ≤ B := by rwa [Lr.symm.norm_map]
  have h2' : ‖Lr.symm φ₂‖ + ‖ψ₂‖ ≤ B := by rwa [Lr.symm.norm_map]
  have h_pb := norm_posPartBilinRiesz_add_sub_le (Ca := Cu) (Cb := Cv)
    embVal_U_D1p0_ae (embVal_VD1p0_ae ht0 hβ)
    U_nonneg (V_nonneg ht0.le hβ) (by dsimp only [Cu]; positivity)
    (by dsimp only [Cv]; positivity)
    (by positivity : 0 ≤ C₁a * Real.sqrt (deltaBeta β))
    (by positivity : 0 ≤ C₂a * deltaBeta β * L ^ (2 / 3 : ℝ)) hB_nn
    memLp_U (le_of_eq eLpNorm_six_U_toReal)
    (memLp_V ht0 hβ) (eLpNorm_six_V_toReal_le ht0 hβ)
    (memLp_U_V_cubed ht0 hβ) (huv3_a hβ ht)
    (memLp_U_sq_V_sq ht0 hβ) (hu2v2_a hβ ht) h1' h2'
  have h_diff_norm : ‖Lr.symm φ₁ - Lr.symm φ₂‖ = ‖φ₁ - φ₂‖ := by
    rw [← lie_d1p0_map_sub, Lr.symm.norm_map]
  rw [h_diff_norm] at h_pb
  have hMQ_le : Cu + Cv + 4 * S * B ≤ MQ1 := by dsimp only [MQ1]; gcongr
  have hβ_sqrt : |β| * Real.sqrt (deltaBeta β) = 1 / L := by
    rw [mul_comm, sqrt_deltaBeta_mul_abs_eq hβ]
  have hβ_log := abs_mul_deltaBeta_mul_rpow_log_le hβ
  have h_coeff : |β| * (S * (180 * S ^ 2 * B * (Cu + Cv + 4 * S * B) ^ 3 +
        2 * S * (C₁a * Real.sqrt (deltaBeta β)) +
        3 * S * (C₂a * deltaBeta β * L ^ (2 / 3 : ℝ)))) ≤ K_n1 / L := by
    have hc1 : |β| * B * (Cu + Cv + 4 * S * B) ^ 3 ≤ (D / L) * MQ1 ^ 3 :=
      mul_le_mul hβB_log (pow_le_pow_left₀ (by dsimp only [Cu, Cv]; positivity) hMQ_le 3)
        (pow_nonneg (by dsimp only [Cu, Cv]; positivity) 3) (by positivity)
    have hc2 : |β| * (C₁a * Real.sqrt (deltaBeta β)) ≤ C₁a / L :=
      le_of_eq (by
        rw [show |β| * (C₁a * Real.sqrt (deltaBeta β)) =
          C₁a * (|β| * Real.sqrt (deltaBeta β)) by ring, hβ_sqrt]; ring)
    have hc3 : |β| * (C₂a * deltaBeta β * L ^ (2 / 3 : ℝ)) ≤ 8 * C₂a / L := by
      calc |β| * (C₂a * deltaBeta β * L ^ (2 / 3 : ℝ))
          = C₂a * (|β| * deltaBeta β * L ^ (2 / 3 : ℝ)) := by ring
        _ ≤ C₂a * (8 / L) := mul_le_mul_of_nonneg_left hβ_log hC2a.le
        _ = 8 * C₂a / L := by ring
    calc |β| * (S * (180 * S ^ 2 * B * (Cu + Cv + 4 * S * B) ^ 3 +
            2 * S * (C₁a * Real.sqrt (deltaBeta β)) +
            3 * S * (C₂a * deltaBeta β * L ^ (2 / 3 : ℝ))))
        = S * (180 * S ^ 2 * (|β| * B * (Cu + Cv + 4 * S * B) ^ 3) +
            2 * S * (|β| * (C₁a * Real.sqrt (deltaBeta β))) +
            3 * S * (|β| * (C₂a * deltaBeta β * L ^ (2 / 3 : ℝ)))) := by ring
      _ ≤ S * (180 * S ^ 2 * ((D / L) * MQ1 ^ 3) +
            2 * S * (C₁a / L) + 3 * S * (8 * C₂a / L)) := by gcongr
      _ = K_n1 / L := by dsimp only [K_n1]; ring
  exact (mul_le_mul_of_nonneg_left h_pb (abs_nonneg β)).trans
    ((by ring : |β| * (S * (180 * S ^ 2 * B * (Cu + Cv + 4 * S * B) ^ 3 +
        2 * S * (C₁a * Real.sqrt (deltaBeta β)) +
        3 * S * (C₂a * deltaBeta β * L ^ (2 / 3 : ℝ))) * (‖φ₁ - φ₂‖ + ‖ψ₁ - ψ₂‖)) =
      (|β| * (S * (180 * S ^ 2 * B * (Cu + Cv + 4 * S * B) ^ 3 +
        2 * S * (C₁a * Real.sqrt (deltaBeta β)) +
        3 * S * (C₂a * deltaBeta β * L ^ (2 / 3 : ℝ))))) *
        (‖φ₁ - φ₂‖ + ‖ψ₁ - ψ₂‖)).trans_le
      (mul_le_mul_of_nonneg_right h_coeff (by positivity)))

private lemma norm_tildeN2_each_le_nn {m k : ℕ} (hm : 3 ≤ m) (hk : 2 ≤ k) (α : ℝ)
    {D a b : ℝ} (hD : 0 < D) (ha : 0 < a) (hab : a < b) :
    ∃ K₂ > 0, ∀ {β : ℝ}, β < -Real.sqrt 2 → ∀ {t : ℝ}, t ∈ Icc a b →
      ∀ {φ₁ ψ₁ φ₂ ψ₂ : DotH1},
        ‖φ₁‖ + ‖ψ₁‖ ≤ D * deltaBeta β * (1 + |β|) →
        ‖φ₂‖ + ‖ψ₂‖ ≤ D * deltaBeta β * (1 + |β|) →
        ∀ r ∈ Finset.univ.filter (fun r : Fin (m - 1) ↦ (r : ℕ) ≠ 0),
          ‖α • (posPartBilinRiesz (VD1p0 k t β + ψ₁) (rotPolyOp m k r (VD1p0 k t β + ψ₁)) -
              posPartBilinRiesz (VD1p0 k t β) (rotPolyOp m k r (VD1p0 k t β))) -
            α • (posPartBilinRiesz (VD1p0 k t β + ψ₂) (rotPolyOp m k r (VD1p0 k t β + ψ₂)) -
              posPartBilinRiesz (VD1p0 k t β) (rotPolyOp m k r (VD1p0 k t β)))‖ ≤
            (|α| * K₂ / |Real.log (deltaBeta β)|) * (‖φ₁ - φ₂‖ + ‖ψ₁ - ψ₂‖) := by
  set S := TauCeti.sharpSobolevConst 3 2
  have hS : 0 < S := TauCeti.sharpSobolevConst_pos (by norm_num : (1 : ℝ) < 2) (by norm_num)
  obtain ⟨Cr_32, hCr_32, h_32_all⟩ := eLpNorm_V_rotPoly_three_halves_le_nn hm hk ha hab
  let Cv : ℝ := (k : ℝ) * S ^ (-(1 / 2 : ℝ))
  let MQ2 : ℝ := Cv + Cv + 8 * S * D
  let K_n2 : ℝ := 2 * S * (360 * S ^ 2 * D * MQ2 ^ 3 + 5 * S * Cr_32)
  refine ⟨K_n2, by dsimp only [K_n2, MQ2, Cv]; positivity,
    fun {β} hβ {t} ht {φ₁ ψ₁ φ₂ ψ₂} h₁ h₂ r hr ↦ ?_⟩
  have ht0 : 0 < t := ha.trans_le ht.1
  have hδ := deltaBeta_pos hβ
  set L := |Real.log (deltaBeta β)|
  have hL : 0 < L := by linarith only [two_lt_abs_log_deltaBeta hβ]
  set B := D * deltaBeta β * (1 + |β|)
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  have hB_log : B ≤ D / L :=
    ((by dsimp only [B]; ring : B = D * (deltaBeta β * (1 + |β|))).trans_le
      (mul_le_mul_of_nonneg_left (deltaBeta_mul_one_add_abs_le hβ) hD.le)).trans_eq (by ring)
  have hB_le_D : B ≤ D :=
    hB_log.trans (div_le_self hD.le (by linarith only [two_lt_abs_log_deltaBeta hβ]))
  have hr_ne : (r : ℕ) ≠ 0 := (Finset.mem_filter.mp hr).2
  let Lr := rotPolyOp m k r
  have h_norm_eq2 : ‖α • (posPartBilinRiesz (VD1p0 k t β + ψ₁) (Lr (VD1p0 k t β + ψ₁)) -
          posPartBilinRiesz (VD1p0 k t β) (Lr (VD1p0 k t β))) -
        α • (posPartBilinRiesz (VD1p0 k t β + ψ₂) (Lr (VD1p0 k t β + ψ₂)) -
          posPartBilinRiesz (VD1p0 k t β) (Lr (VD1p0 k t β)))‖ =
      |α| * ‖posPartBilinRiesz (VD1p0 k t β + ψ₁) (Lr (VD1p0 k t β) + Lr ψ₁) -
          posPartBilinRiesz (VD1p0 k t β + ψ₂) (Lr (VD1p0 k t β) + Lr ψ₂)‖ :=
    (congrArg norm
      (cancel_smul_sub_same_nn α _
        (congrArg (posPartBilinRiesz _) (lie_d1p0_map_add _ _ _))
        (congrArg (posPartBilinRiesz _) (lie_d1p0_map_add _ _ _)))).trans
      ((norm_smul α _).trans (congrArg (· * _) (Real.norm_eq_abs α)))
  rw [h_norm_eq2]
  have h_emb_r : embVal (Lr (VD1p0 k t β)) =ᵐ[volume]
      fun x ↦ V k t β (rotPoly (m - 1) k r x) := by
    dsimp only [Lr]
    rw [rotPolyOp_def]
    filter_upwards [embVal_d1p0Comp_nn (rotPoly (m - 1) k r) (VD1p0 k t β),
      (rotPoly (m - 1) k r).measurePreserving.quasiMeasurePreserving.ae_eq_comp
        (embVal_VD1p0_ae ht0 hβ)] with x hx1 hx2
    simp only [Function.comp_apply] at hx2
    exact hx1.trans hx2
  let Vr := fun x ↦ V k t β (rotPoly (m - 1) k r x)
  have hm_v : MemLp (V k t β) 6 volume := memLp_V ht0 hβ
  have hm_vr : MemLp Vr 6 volume := (memLp_embVal (Lr (VD1p0 k t β))).ae_eq h_emb_r
  have hn_vr : (eLpNorm Vr 6 volume).toReal ≤ Cv := by
    have heq : eLpNorm (embVal (Lr (VD1p0 k t β))) 6 volume = eLpNorm Vr 6 volume :=
      eLpNorm_congr_ae h_emb_r
    rw [← heq]
    refine (eLpNorm_six_embVal_toReal_le _).trans ?_
    rw [Lr.norm_map]
    have hV_norm : ‖VD1p0 k t β‖ ≤ (k : ℝ) * ‖U_D1p0‖ := by
      rw [VD1p0_def]
      refine (norm_sum_le _ _).trans ?_
      have h_each_j : ∀ j : Fin k, ‖UtjD1p0 k t β j‖ ≤ ‖U_D1p0‖ := fun j ↦ by
        rw [UtjD1p0_def, norm_bubbleD1p0 (mul_pos ht0 hδ)]
      refine (Finset.sum_le_sum fun j _ ↦ h_each_j j).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hU_norm : S * ‖U_D1p0‖ = S ^ (-(1 / 2 : ℝ)) := by
      have hsq : ‖U_D1p0‖ ^ 2 = S ^ (-3 : ℝ) := by
        rw [← integral_U_pow_six_eq_norm_sq, integral_U_pow_six]
      have hn : ‖U_D1p0‖ = S ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_eq_rpow, ← Real.rpow_mul hS.le]
        norm_num
      rw [hn, ← Real.rpow_one_add' hS.le (by norm_num)]; norm_num
    calc S * ‖VD1p0 k t β‖ ≤ S * ((k : ℝ) * ‖U_D1p0‖) := mul_le_mul_of_nonneg_left hV_norm hS.le
      _ = (k : ℝ) * (S * ‖U_D1p0‖) := by ring
      _ = Cv := by rw [hU_norm]
  have hm_vvr3 : MemLp (fun x ↦ V k t β x * Vr x ^ 3) (ENNReal.ofReal (3 / 2 : ℝ)) volume :=
    (memLp_three_halves_of_four_memLp_six hm_v hm_vr hm_vr hm_vr).ae_eq
      (ae_of_all _ fun _ ↦ by ring)
  have hm_v2vr2 : MemLp (fun x ↦ V k t β x ^ 2 * Vr x ^ 2)
      (ENNReal.ofReal (3 / 2 : ℝ)) volume :=
    (memLp_three_halves_of_four_memLp_six hm_v hm_v hm_vr hm_vr).ae_eq
      (ae_of_all _ fun _ ↦ by ring)
  have h_32_both := h_32_all hβ ht r hr_ne
  have hψ1_B : ‖ψ₁‖ + ‖Lr ψ₁‖ ≤ 2 * B := by
    rw [Lr.norm_map]; linarith only [h₁, norm_nonneg φ₁, norm_nonneg ψ₁]
  have hψ2_B : ‖ψ₂‖ + ‖Lr ψ₂‖ ≤ 2 * B := by
    rw [Lr.norm_map]; linarith only [h₂, norm_nonneg φ₂, norm_nonneg ψ₂]
  have h_pb := norm_posPartBilinRiesz_add_sub_le (Ca := Cv) (Cb := Cv)
    (Cab3 := Cr_32 / L) (Ca2b2 := Cr_32 / L)
    (embVal_VD1p0_ae ht0 hβ) h_emb_r
    (V_nonneg ht0.le hβ) (fun x ↦ V_nonneg ht0.le hβ _)
    (by dsimp only [Cv]; positivity) (by dsimp only [Cv]; positivity)
    (by positivity) (by positivity)
    (by positivity : 0 ≤ 2 * B)
    hm_v (eLpNorm_six_V_toReal_le ht0 hβ) hm_vr hn_vr
    hm_vvr3 h_32_both.1 hm_v2vr2 h_32_both.2 hψ1_B hψ2_B
  have h_lr_diff : ‖ψ₁ - ψ₂‖ + ‖Lr ψ₁ - Lr ψ₂‖ = 2 * ‖ψ₁ - ψ₂‖ := by
    rw [← lie_d1p0_map_sub, Lr.norm_map]; ring
  rw [h_lr_diff] at h_pb
  have hMQ2_le : Cv + Cv + 4 * S * (2 * B) ≤ MQ2 := by
    dsimp only [MQ2]
    have h8 := mul_le_mul_of_nonneg_left hB_le_D (by positivity : 0 ≤ 8 * S)
    linarith only [h8]
  have h_coeff2 : S * (180 * S ^ 2 * (2 * B) * (Cv + Cv + 4 * S * (2 * B)) ^ 3 +
        2 * S * (Cr_32 / L) + 3 * S * (Cr_32 / L)) * 2 ≤ K_n2 / L := by
    have hc1 : (2 * B) * (Cv + Cv + 4 * S * (2 * B)) ^ 3 ≤ (2 * D / L) * MQ2 ^ 3 := by
      have h2B : 2 * B ≤ 2 * D / L :=
        (mul_le_mul_of_nonneg_left hB_log two_pos.le).trans_eq (by ring)
      exact mul_le_mul h2B (pow_le_pow_left₀ (by dsimp only [Cv]; positivity) hMQ2_le 3)
        (pow_nonneg (by dsimp only [Cv]; positivity) 3) (by positivity)
    calc S * (180 * S ^ 2 * (2 * B) * (Cv + Cv + 4 * S * (2 * B)) ^ 3 +
            2 * S * (Cr_32 / L) + 3 * S * (Cr_32 / L)) * 2
        = 2 * S * (180 * S ^ 2 * ((2 * B) * (Cv + Cv + 4 * S * (2 * B)) ^ 3) +
            5 * S * (Cr_32 / L)) := by ring
      _ ≤ 2 * S * (180 * S ^ 2 * ((2 * D / L) * MQ2 ^ 3) + 5 * S * (Cr_32 / L)) := by gcongr
      _ = K_n2 / L := by dsimp only [K_n2]; ring
  have hψ_le_tot : ‖ψ₁ - ψ₂‖ ≤ ‖φ₁ - φ₂‖ + ‖ψ₁ - ψ₂‖ :=
    le_add_of_nonneg_left (norm_nonneg _)
  have h_pb' : ‖posPartBilinRiesz (VD1p0 k t β + ψ₁) (Lr (VD1p0 k t β) + Lr ψ₁) -
        posPartBilinRiesz (VD1p0 k t β + ψ₂) (Lr (VD1p0 k t β) + Lr ψ₂)‖ ≤
      (K_n2 / L) * (‖φ₁ - φ₂‖ + ‖ψ₁ - ψ₂‖) := by
    calc _ ≤ (S * (180 * S ^ 2 * (2 * B) * (Cv + Cv + 4 * S * (2 * B)) ^ 3 +
              2 * S * (Cr_32 / L) + 3 * S * (Cr_32 / L)) * 2) * ‖ψ₁ - ψ₂‖ :=
            h_pb.trans_eq (by ring)
      _ ≤ (K_n2 / L) * (‖φ₁ - φ₂‖ + ‖ψ₁ - ψ₂‖) :=
          mul_le_mul h_coeff2 hψ_le_tot (norm_nonneg _)
            (by dsimp only [K_n2, MQ2, Cv]; positivity)
  calc |α| * ‖posPartBilinRiesz (VD1p0 k t β + ψ₁) (Lr (VD1p0 k t β) + Lr ψ₁) -
          posPartBilinRiesz (VD1p0 k t β + ψ₂) (Lr (VD1p0 k t β) + Lr ψ₂)‖
      ≤ |α| * ((K_n2 / L) * (‖φ₁ - φ₂‖ + ‖ψ₁ - ψ₂‖)) :=
        mul_le_mul_of_nonneg_left h_pb' (abs_nonneg α)
    _ = (|α| * K_n2 / L) * (‖φ₁ - φ₂‖ + ‖ψ₁ - ψ₂‖) := by ring

/-- Unprojected Lipschitz contraction estimate for `(tildeN1Star, tildeN2Star)` in `\dot{H}^1(ℝ³)`
(Proposition `\ref{P.nonlinear3}`, L1607). -/
theorem norm_tildeN1Star_tildeN2Star_sub_le {m k : ℕ} (hm : 3 ≤ m) (hk : 2 ≤ k) (α : ℝ)
    {D a b : ℝ} (hD : 0 < D) (ha : 0 < a) (hab : a < b) :
    ∃ C > 0, ∀ {β : ℝ}, β < -Real.sqrt 2 → ∀ {t : ℝ}, t ∈ Icc a b →
      ∀ {φ₁ ψ₁ φ₂ ψ₂ : DotH1},
        ‖φ₁‖ + ‖ψ₁‖ ≤ D * deltaBeta β * (1 + |β|) →
        ‖φ₂‖ + ‖ψ₂‖ ≤ D * deltaBeta β * (1 + |β|) →
        ‖tildeN1Star m k t β φ₁ ψ₁ - tildeN1Star m k t β φ₂ ψ₂‖ +
          ‖tildeN2Star m k α t β φ₁ ψ₁ - tildeN2Star m k α t β φ₂ ψ₂‖ ≤
          (C / |Real.log (deltaBeta β)|) * (‖φ₁ - φ₂‖ + ‖ψ₁ - ψ₂‖) := by
  obtain ⟨C_base, hC_base, hN_base⟩ := norm_N1Star_N2Star_sub_le k hk hD ha hab
  obtain ⟨K_n1, hKn1, h_n1⟩ := norm_tildeN1_each_le_nn (m := m) hk hD ha hab
  obtain ⟨K_n2, hKn2, h_n2⟩ := norm_tildeN2_each_le_nn hm hk α hD ha hab
  let C_tot : ℝ := C_base + ((m - 1 : ℕ) : ℝ) * K_n1 + ((m - 1 : ℕ) : ℝ) * |α| * K_n2 + 1
  refine ⟨C_tot, by dsimp only [C_tot]; positivity,
    fun {β} hβ {t} ht {φ₁ ψ₁ φ₂ ψ₂} h₁ h₂ ↦ ?_⟩
  set L := |Real.log (deltaBeta β)|
  have hL : 0 < L := by linarith only [two_lt_abs_log_deltaBeta hβ]
  let S_r := Finset.univ.filter (fun r : Fin (m - 1) ↦ (r : ℕ) ≠ 0)
  have hcard : (S_r.card : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by
    exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin (m - 1))
  have h_sum1 : ‖∑ r ∈ S_r,
        (β • (posPartBilinRiesz (U_D1p0 + φ₁) (rotPolyOp m k r (VD1p0 k t β + ψ₁)) -
            posPartBilinRiesz U_D1p0 (rotPolyOp m k r (VD1p0 k t β))) -
          β • (posPartBilinRiesz (U_D1p0 + φ₂) (rotPolyOp m k r (VD1p0 k t β + ψ₂)) -
            posPartBilinRiesz U_D1p0 (rotPolyOp m k r (VD1p0 k t β))))‖ ≤
      (((m - 1 : ℕ) : ℝ) * K_n1 / L) * (‖φ₁ - φ₂‖ + ‖ψ₁ - ψ₂‖) := by
    refine (norm_sum_le _ _).trans
      ((Finset.sum_le_sum fun r _ ↦ h_n1 hβ ht h₁ h₂ r).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    calc (S_r.card : ℝ) * ((K_n1 / L) * (‖φ₁ - φ₂‖ + ‖ψ₁ - ψ₂‖))
        ≤ ((m - 1 : ℕ) : ℝ) * ((K_n1 / L) * (‖φ₁ - φ₂‖ + ‖ψ₁ - ψ₂‖)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (((m - 1 : ℕ) : ℝ) * K_n1 / L) * (‖φ₁ - φ₂‖ + ‖ψ₁ - ψ₂‖) := by ring
  have h_sum2 : ‖∑ r ∈ S_r,
        (α • (posPartBilinRiesz (VD1p0 k t β + ψ₁) (rotPolyOp m k r (VD1p0 k t β + ψ₁)) -
            posPartBilinRiesz (VD1p0 k t β) (rotPolyOp m k r (VD1p0 k t β))) -
          α • (posPartBilinRiesz (VD1p0 k t β + ψ₂) (rotPolyOp m k r (VD1p0 k t β + ψ₂)) -
            posPartBilinRiesz (VD1p0 k t β) (rotPolyOp m k r (VD1p0 k t β))))‖ ≤
      (((m - 1 : ℕ) : ℝ) * |α| * K_n2 / L) * (‖φ₁ - φ₂‖ + ‖ψ₁ - ψ₂‖) := by
    refine (norm_sum_le _ _).trans
      ((Finset.sum_le_sum fun r hr ↦ h_n2 hβ ht h₁ h₂ r hr).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    calc (S_r.card : ℝ) * ((|α| * K_n2 / L) * (‖φ₁ - φ₂‖ + ‖ψ₁ - ψ₂‖))
        ≤ ((m - 1 : ℕ) : ℝ) * ((|α| * K_n2 / L) * (‖φ₁ - φ₂‖ + ‖ψ₁ - ψ₂‖)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (((m - 1 : ℕ) : ℝ) * |α| * K_n2 / L) * (‖φ₁ - φ₂‖ + ‖ψ₁ - ψ₂‖) := by ring
  have h_id1 : tildeN1Star m k t β φ₁ ψ₁ - tildeN1Star m k t β φ₂ ψ₂ =
      (N1Star k t β φ₁ ψ₁ - N1Star k t β φ₂ ψ₂) +
        ∑ r ∈ S_r,
          (β • (posPartBilinRiesz (U_D1p0 + φ₁) (rotPolyOp m k r (VD1p0 k t β + ψ₁)) -
              posPartBilinRiesz U_D1p0 (rotPolyOp m k r (VD1p0 k t β))) -
            β • (posPartBilinRiesz (U_D1p0 + φ₂) (rotPolyOp m k r (VD1p0 k t β + ψ₂)) -
              posPartBilinRiesz U_D1p0 (rotPolyOp m k r (VD1p0 k t β)))) :=
    (congrArg₂ (· - ·) (tildeN1Star_def m k t β φ₁ ψ₁) (tildeN1Star_def m k t β φ₂ ψ₂)).trans
      ((add_sub_add_nn _ _ _ _).trans
        (congrArg (_ + ·) (Finset.sum_sub_distrib _ _).symm))
  have h_id2 : tildeN2Star m k α t β φ₁ ψ₁ - tildeN2Star m k α t β φ₂ ψ₂ =
      (N2Star k t β φ₁ ψ₁ - N2Star k t β φ₂ ψ₂) +
        ∑ r ∈ S_r,
          (α • (posPartBilinRiesz (VD1p0 k t β + ψ₁) (rotPolyOp m k r (VD1p0 k t β + ψ₁)) -
              posPartBilinRiesz (VD1p0 k t β) (rotPolyOp m k r (VD1p0 k t β))) -
            α • (posPartBilinRiesz (VD1p0 k t β + ψ₂) (rotPolyOp m k r (VD1p0 k t β + ψ₂)) -
              posPartBilinRiesz (VD1p0 k t β) (rotPolyOp m k r (VD1p0 k t β)))) :=
    (congrArg₂ (· - ·)
        (tildeN2Star_def m k α t β φ₁ ψ₁) (tildeN2Star_def m k α t β φ₂ ψ₂)).trans
      ((add_sub_add_nn _ _ _ _).trans
        (congrArg (_ + ·) (Finset.sum_sub_distrib _ _).symm))
  have hb0 := hN_base hβ ht h₁ h₂
  have ht1 := (congrArg norm h_id1).trans_le
    (norm_add_le (N1Star k t β φ₁ ψ₁ - N1Star k t β φ₂ ψ₂) _)
  have ht2 := (congrArg norm h_id2).trans_le
    (norm_add_le (N2Star k t β φ₁ ψ₁ - N2Star k t β φ₂ ψ₂) _)
  have h_one_div_pos : 0 ≤ (1 / L) * (‖φ₁ - φ₂‖ + ‖ψ₁ - ψ₂‖) := by positivity
  calc ‖tildeN1Star m k t β φ₁ ψ₁ - tildeN1Star m k t β φ₂ ψ₂‖ +
          ‖tildeN2Star m k α t β φ₁ ψ₁ - tildeN2Star m k α t β φ₂ ψ₂‖
      ≤ (‖N1Star k t β φ₁ ψ₁ - N1Star k t β φ₂ ψ₂‖ +
          ‖N2Star k t β φ₁ ψ₁ - N2Star k t β φ₂ ψ₂‖) +
          (((m - 1 : ℕ) : ℝ) * K_n1 / L) * (‖φ₁ - φ₂‖ + ‖ψ₁ - ψ₂‖) +
          (((m - 1 : ℕ) : ℝ) * |α| * K_n2 / L) * (‖φ₁ - φ₂‖ + ‖ψ₁ - ψ₂‖) := by
          linarith only [ht1, ht2, h_sum1, h_sum2]
    _ ≤ (C_base / L) * (‖φ₁ - φ₂‖ + ‖ψ₁ - ψ₂‖) +
          (((m - 1 : ℕ) : ℝ) * K_n1 / L) * (‖φ₁ - φ₂‖ + ‖ψ₁ - ψ₂‖) +
          (((m - 1 : ℕ) : ℝ) * |α| * K_n2 / L) * (‖φ₁ - φ₂‖ + ‖ψ₁ - ψ₂‖) :=
        add_le_add (add_le_add hb0 le_rfl) le_rfl
    _ ≤ (C_tot / L) * (‖φ₁ - φ₂‖ + ‖ψ₁ - ψ₂‖) := by
        dsimp only [C_tot]
        have h_eq : (C_base + ((m - 1 : ℕ) : ℝ) * K_n1 + ((m - 1 : ℕ) : ℝ) * |α| * K_n2 + 1) / L *
            (‖φ₁ - φ₂‖ + ‖ψ₁ - ψ₂‖) =
          (C_base / L) * (‖φ₁ - φ₂‖ + ‖ψ₁ - ψ₂‖) +
            (((m - 1 : ℕ) : ℝ) * K_n1 / L) * (‖φ₁ - φ₂‖ + ‖ψ₁ - ψ₂‖) +
            (((m - 1 : ℕ) : ℝ) * |α| * K_n2 / L) * (‖φ₁ - φ₂‖ + ‖ψ₁ - ψ₂‖) +
            (1 / L) * (‖φ₁ - φ₂‖ + ‖ψ₁ - ψ₂‖) := by ring
        linarith only [h_eq, h_one_div_pos]

private def nonlocalFullResidual (m k : ℕ) (α β : ℝ) (tw : ℝ × (DotH1 × DotH1)) :
    DotH1 × DotH1 :=
  let u := U_D1p0 + tw.2.1
  let v := VD1p0 k tw.1 β + tw.2.2
  (u - posPartBilinRiesz u u -
      ∑ r : Fin (m - 1), β • posPartBilinRiesz u (rotPolyOp m k r v),
    v - posPartBilinRiesz v v - β • posPartBilinRiesz v u -
      ∑ r ∈ Finset.univ.filter (fun r : Fin (m - 1) ↦ (r : ℕ) ≠ 0),
        α • posPartBilinRiesz v (rotPolyOp m k r v))

private lemma contDiffOn_nonlocalFullResidual (m k : ℕ) (α : ℝ) {β : ℝ}
    (hβ : β < -Real.sqrt 2) :
    ContDiffOn ℝ 1 (nonlocalFullResidual m k α β)
      (Ioo 0 (1 / (2 * deltaBeta β)) ×ˢ (Set.univ : Set (DotH1 × DotH1))) := by
  let dom := Ioo (0 : ℝ) (1 / (2 * deltaBeta β)) ×ˢ (Set.univ : Set (DotH1 × DotH1))
  have hU_map : ContDiffOn ℝ 1 (fun tw : ℝ × (DotH1 × DotH1) ↦ U_D1p0 + tw.2.1) dom :=
    contDiffOn_const.add
      ((ContinuousLinearMap.fst ℝ DotH1 DotH1).comp
        (ContinuousLinearMap.snd ℝ ℝ (DotH1 × DotH1))).contDiff.contDiffOn
  have hV_base : ContDiffOn ℝ 1 (fun tw : ℝ × (DotH1 × DotH1) ↦ VD1p0 k tw.1 β) dom :=
    (contDiffOn_VD1p0 k hβ).comp contDiffOn_fst fun _ h ↦ h.1
  have hV_map : ContDiffOn ℝ 1 (fun tw : ℝ × (DotH1 × DotH1) ↦ VD1p0 k tw.1 β + tw.2.2) dom :=
    hV_base.add
      ((ContinuousLinearMap.snd ℝ DotH1 DotH1).comp
        (ContinuousLinearMap.snd ℝ ℝ (DotH1 × DotH1))).contDiff.contDiffOn
  have hVr_map (r : Fin (m - 1)) : ContDiffOn ℝ 1
      (fun tw : ℝ × (DotH1 × DotH1) ↦ rotPolyOp m k r (VD1p0 k tw.1 β + tw.2.2)) dom :=
    (rotPolyOp m k r).toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn hV_map
  have hPB := contDiff_posPartBilinRiesz
  have h_uu : ContDiffOn ℝ 1
      (fun tw : ℝ × (DotH1 × DotH1) ↦ posPartBilinRiesz (U_D1p0 + tw.2.1) (U_D1p0 + tw.2.1))
      dom := hPB.comp_contDiffOn (hU_map.prodMk hU_map)
  have h_vv : ContDiffOn ℝ 1
      (fun tw : ℝ × (DotH1 × DotH1) ↦
        posPartBilinRiesz (VD1p0 k tw.1 β + tw.2.2) (VD1p0 k tw.1 β + tw.2.2))
      dom := hPB.comp_contDiffOn (hV_map.prodMk hV_map)
  have h_vu : ContDiffOn ℝ 1
      (fun tw : ℝ × (DotH1 × DotH1) ↦
        posPartBilinRiesz (VD1p0 k tw.1 β + tw.2.2) (U_D1p0 + tw.2.1))
      dom := hPB.comp_contDiffOn (hV_map.prodMk hU_map)
  have h_ur (r : Fin (m - 1)) : ContDiffOn ℝ 1
      (fun tw : ℝ × (DotH1 × DotH1) ↦
        posPartBilinRiesz (U_D1p0 + tw.2.1) (rotPolyOp m k r (VD1p0 k tw.1 β + tw.2.2)))
      dom := hPB.comp_contDiffOn (hU_map.prodMk (hVr_map r))
  have h_vr (r : Fin (m - 1)) : ContDiffOn ℝ 1
      (fun tw : ℝ × (DotH1 × DotH1) ↦
        posPartBilinRiesz (VD1p0 k tw.1 β + tw.2.2) (rotPolyOp m k r (VD1p0 k tw.1 β + tw.2.2)))
      dom := hPB.comp_contDiffOn (hV_map.prodMk (hVr_map r))
  have h_sum1 : ContDiffOn ℝ 1
      (fun tw : ℝ × (DotH1 × DotH1) ↦
        ∑ r : Fin (m - 1),
          β • posPartBilinRiesz (U_D1p0 + tw.2.1)
            (rotPolyOp m k r (VD1p0 k tw.1 β + tw.2.2))) dom :=
    ContDiffOn.sum fun r _ ↦ (contDiffOn_const (c := β)).smul (h_ur r)
  have h_sum2 : ContDiffOn ℝ 1
      (fun tw : ℝ × (DotH1 × DotH1) ↦
        ∑ r ∈ Finset.univ.filter (fun r : Fin (m - 1) ↦ (r : ℕ) ≠ 0),
          α • posPartBilinRiesz (VD1p0 k tw.1 β + tw.2.2)
            (rotPolyOp m k r (VD1p0 k tw.1 β + tw.2.2))) dom :=
    ContDiffOn.sum fun r _ ↦ (contDiffOn_const (c := α)).smul (h_vr r)
  exact ((hU_map.sub h_uu).sub h_sum1).prodMk
    (((hV_map.sub h_vv).sub ((contDiffOn_const (c := β)).smul h_vu)).sub h_sum2)

/-- Proposition `\ref{P.nonlinear3}` (`arXiv:2411.07951`, L1593–1603): for fixed `m ≥ 3`,
`k ≥ 2`, `α ∈ ℝ`, and `0 < a < b`, there exist `βstar < -√2`, `C > 0`, and `C¹` solution maps
`(φSol, ψSol, cSol)` solving the projected nonlocal Lyapunov–Schmidt system
`\eqref{E.nonlinearProjected3}` uniquely in `\tilde{X}_k × \mathcal{K}_{k,t}^\perp` inside the
`C δ_β (1 + |β|)` ball on `[a, b]`. -/
theorem prop_nonlinear3 {m k : ℕ} (hm : 3 ≤ m) (hk : 2 ≤ k) (α : ℝ) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) :
    ∃ βstar < -Real.sqrt 2, ∃ C > 0,
      ∃ (φSol ψSol : ℝ → ℝ → DotH1) (cSol : ℝ → ℝ → ℝ),
        ∀ {β : ℝ}, β ≤ βstar →
          (∀ t ∈ Icc a b,
            φSol β t ∈ tildeXk m k ∧
            ψSol β t ∈ KktPerp k t β ∧
            ‖φSol β t‖ + ‖ψSol β t‖ ≤ C * deltaBeta β * (1 + |β|) ∧
            L1StarDotH1 (φSol β t) =
              tildeE1Star m k t β + tildeN1Star m k t β (φSol β t) (ψSol β t) ∧
            L2StarDotH1 k t β (ψSol β t) - tildeE2Star m k α t β -
              tildeN2Star m k α t β (φSol β t) (ψSol β t) =
              cSol β t • (Xk k).starProjection (ZktD1p0 k t β) ∧
            (KktPerp k t β).starProjection (L2StarDotH1 k t β (ψSol β t)) =
              (KktPerp k t β).starProjection
                (tildeE2Star m k α t β + tildeN2Star m k α t β (φSol β t) (ψSol β t)) ∧
            ∀ φ' ψ' : DotH1,
              φ' ∈ tildeXk m k → ψ' ∈ KktPerp k t β →
              ‖φ'‖ + ‖ψ'‖ ≤ C * deltaBeta β * (1 + |β|) →
              L1StarDotH1 φ' = tildeE1Star m k t β + tildeN1Star m k t β φ' ψ' →
              (KktPerp k t β).starProjection (L2StarDotH1 k t β ψ') =
                (KktPerp k t β).starProjection
                  (tildeE2Star m k α t β + tildeN2Star m k α t β φ' ψ') →
              φ' = φSol β t ∧ ψ' = ψSol β t) ∧
          (∀ t ∈ Icc a b,
            ContDiffAt ℝ 1 (fun s ↦ (φSol β s, ψSol β s)) t ∧
            ContDiffAt ℝ 1 (cSol β) t) ∧
          ContDiffOn ℝ 1 (fun s ↦ (φSol β s, ψSol β s)) (Icc a b) ∧
          ContDiffOn ℝ 1 (cSol β) (Icc a b) := by
  have ha2 : 0 < a / 2 := by positivity
  have hab2 : a / 2 < 2 * b := by linarith
  obtain ⟨C₁, hC₁, hbd₁⟩ := exists_norm_le_mul_tildeL1Star m k hm hk
  obtain ⟨C_E, hCE, hE_bd⟩ := prop_error3 hm hk α ha2 hab2
  have hbd₁' : ∀ φ ∈ tildeXk m k, ‖φ‖ ≤ C₁ * ‖L1StarDotH1 φ‖ := fun φ hφ ↦ by
    let u : tildeXk m k := ⟨φ, hφ⟩
    have h := hbd₁ u
    rwa [← Submodule.norm_coe u, ← Submodule.norm_coe (tildeL1Star m k hm (by omega) u),
      tildeL1Star_apply_coe] at h
  exact lyapunov_schmidt_nonlinear_c1 k hk ha hab (tildeXk m k) (projTildeXk m k)
    (projTildeXk_eq_self_iff m k) (projTildeXk_range m k) (projTildeXk_symm m k)
    (tildeXk_le_Xk m k) (fun _ hφ ↦ L1StarDotH1_mem_tildeXk hm (by omega) hφ) hC₁ hbd₁'
    (fun t β ↦ tildeE1Star m k t β) (fun t β ↦ tildeE2Star m k α t β)
    (tildeE1Star_mem_tildeXk hm hk)
    (tildeE2Star_mem_Xk hm hk α)
    hCE hE_bd
    (fun t β φ ψ ↦ tildeN1Star m k t β φ ψ)
    (fun t β φ ψ ↦ tildeN2Star m k α t β φ ψ)
    (fun t β ↦ tildeN1Star_zero m k t β)
    (fun t β ↦ tildeN2Star_zero m k α t β)
    (tildeN1Star_mem_tildeXk hm hk)
    (tildeN2Star_mem_Xk hm hk α)
    (fun D hD ↦ norm_tildeN1Star_tildeN2Star_sub_le hm hk α hD ha2 hab2)
    (nonlocalFullResidual m k α)
    (fun hβ ↦ contDiffOn_nonlocalFullResidual m k α hβ)
    (fun ht hβ _ φ ψ ↦ Prod.ext (L1StarDotH1_sub_tildeE1Star_sub_tildeN1Star hm k ht hβ φ ψ).symm
      (L2StarDotH1_sub_tildeE2Star_sub_tildeN2Star m k α ht hβ φ ψ).symm)

end Papers.arxiv_2411_07951
