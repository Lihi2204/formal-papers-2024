module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Estevão F. Borel, Aldo Procacci, Rémy
   Sanchis, Roger W. C. Silva, "Anisotropic Ising model in d+s dimensions", arXiv:2404.07079
   (v1), https://arxiv.org/abs/2404.07079v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07079.PathDecomposition

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Dimensional Crossover Susceptibility Theorem and Critical Vertical Coupling Bound

Main theorem establishing finiteness of the $(d+s)$-dimensional anisotropic Ising
susceptibility $\chi_{d+s}(J_d, J_s) < +\infty$ and the explicit geometric-series bound whenever
$\chi_d(J_d) < +\infty$ and $\tanh(J_s) < \frac{1}{2s \chi_d(J_d)}$, together with the critical
vertical coupling $J_s^c(J_d)$, its lower bound
$\mathrm{artanh}\!\left(\frac{1}{2s \chi_d(J_d)}\right) \le J_s^c(J_d)$, and a concrete
non-degenerate $(d = 1, s = 1)$ witness.

## Main declarations
- `Papers.arxiv_2404_07079.anisoSusceptibility_le_geometric`,
- `Papers.arxiv_2404_07079.anisoSusceptibility_lt_top` (Theorem 1),
- `Papers.arxiv_2404_07079.criticalVerticalCoupling`,
- `Papers.arxiv_2404_07079.artanh`,
- `Papers.arxiv_2404_07079.artanh_inv_le_criticalVerticalCoupling`,
- `Papers.arxiv_2404_07079.exists_nondegenerate_subcritical_anisoIsing`.

## Source correspondence
In `BPSS-07-04-2024.tex` (`arXiv:2404.07079v1`):
- Section 2: main theorem on finiteness of $\chi_{d+s}(J_d,
  J_s)$ and critical vertical coupling $J_s^c(J_d)$.
- Section 4: geometric-series bound $\chi_{d+s}(J_d, J_s) \le \sum_{n \ge 0}
  (2s \tanh J_s)^n [\chi_d(J_d)]^{n+1}$ concluding the proof of Theorem 1.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2404_07079

open Combinatorics.Grid Finset ProbabilityTheory SimpleGraph
open scoped ENNReal

section CrossoverTheorem

private lemma tanh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  have hsinh : 0 ≤ Real.sinh x := by
    rw [Real.sinh_eq]
    have := Real.exp_le_exp.mpr (show -x ≤ x by linarith)
    linarith
  exact div_nonneg hsinh (Real.cosh_pos x).le

/-- **Geometric-series susceptibility bound** (Section 4, concluding `\label{th1}`):
whenever $0 \le J_d, J_s$, $\chi_d(J_d) < +\infty$, and
$\tanh(J_s) < \frac{1}{2s \chi_d(J_d)}$,
$$\chi_{d+s}(J_d, J_s) \le \frac{\chi_d(J_d)}{1 - 2s \tanh(J_s) \chi_d(J_d)}.$$ -/
theorem anisoSusceptibility_le_geometric (d s : ℕ) {J_d J_s : ℝ}
    (hJd : 0 ≤ J_d) (hJs : 0 ≤ J_s)
    (hfin : planarSusceptibility d s J_d < ⊤)
    (hsub : Real.tanh J_s < 1 / (2 * (s : ℝ) * (planarSusceptibility d s J_d).toReal)) :
    anisoSusceptibility d s J_d J_s ≤
      ENNReal.ofReal ((planarSusceptibility d s J_d).toReal /
        (1 - 2 * (s : ℝ) * Real.tanh J_s * (planarSusceptibility d s J_d).toReal)) := by
  let χd : ℝ := (planarSusceptibility d s J_d).toReal
  have hχd_ge_one : 1 ≤ χd := one_le_toReal_planarSusceptibility d s hJd hfin
  have hχd_pos : 0 < χd := zero_lt_one.trans_le hχd_ge_one
  have htanh_nn : 0 ≤ Real.tanh J_s := tanh_nonneg_of_nonneg hJs
  have hs_pos : (0 : ℝ) < (s : ℝ) := by
    by_contra hle
    have hs0 : (s : ℝ) = 0 := le_antisymm (not_lt.mp hle) (Nat.cast_nonneg s)
    simp only [hs0, mul_zero, zero_mul, div_zero] at hsub
    exact not_lt_of_ge htanh_nn hsub
  have h2sχ_pos : 0 < 2 * (s : ℝ) * χd := by positivity
  let r : ℝ := 2 * (s : ℝ) * Real.tanh J_s * χd
  have hr_nn : 0 ≤ r := by positivity
  have hr_lt_one : r < 1 := by
    rw [lt_div_iff₀ h2sχ_pos] at hsub
    dsimp only [r]
    linarith
  have h1mr_pos : 0 < 1 - r := sub_pos.mpr hr_lt_one
  rw [anisoSusceptibility_def]
  refine iSup_le fun N ↦ ENNReal.ofReal_le_ofReal ?_
  let χN : ℝ := sliceFiniteSusceptibility d s N ⟨0, self_mem_intLInfBall 0 N⟩ J_d
  have hχN_nn : 0 ≤ χN := zero_le_one.trans (one_le_sliceFiniteSusceptibility d s N _ hJd)
  have hχN_le : χN ≤ χd := sliceFiniteSusceptibility_le_toReal_planarSusceptibility d s N _ hfin
  have hgeom : (∑ n ∈ Finset.range (Fintype.card (Edge d s N) + 1), r ^ n) ≤ (1 - r)⁻¹ := by
    calc (∑ n ∈ Finset.range (Fintype.card (Edge d s N) + 1), r ^ n)
        ≤ ∑' n : ℕ, r ^ n :=
          Summable.sum_le_tsum (Finset.range _) (fun _ _ ↦ pow_nonneg hr_nn _)
            (summable_geometric_of_lt_one hr_nn hr_lt_one)
      _ = (1 - r)⁻¹ := tsum_geometric_of_lt_one hr_nn hr_lt_one
  calc finiteSusceptibility d s N J_d J_s
      ≤ ∑ n ∈ Finset.range (Fintype.card (Edge d s N) + 1),
          (2 * (s : ℝ) * Real.tanh J_s) ^ n * χN ^ (n + 1) :=
        finiteSusceptibility_le_sum d s N hJd hJs
    _ ≤ ∑ n ∈ Finset.range (Fintype.card (Edge d s N) + 1),
          (2 * (s : ℝ) * Real.tanh J_s) ^ n * χd ^ (n + 1) := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hχN_nn hχN_le (n + 1)) (by positivity)
    _ = χd * ∑ n ∈ Finset.range (Fintype.card (Edge d s N) + 1), r ^ n := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        dsimp only [r]
        rw [pow_succ', mul_pow, mul_pow]
        ring
    _ ≤ χd * (1 - r)⁻¹ := mul_le_mul_of_nonneg_left hgeom hχd_pos.le
    _ = χd / (1 - r) := (div_eq_mul_inv χd (1 - r)).symm

/-- **Main Theorem (Theorem 1)**:
for any $J_d \ge 0$ such that $\chi_d(J_d) < +\infty$ and any $J_s \ge 0$ such that
$$\tanh(J_s) < \frac{1}{2s \chi_d(J_d)},$$
the anisotropic $(d+s)$-dimensional Ising susceptibility is finite:
$$\chi_{d+s}(J_d, J_s) < +\infty.$$ -/
theorem anisoSusceptibility_lt_top (d s : ℕ) {J_d J_s : ℝ}
    (hJd : 0 ≤ J_d) (hJs : 0 ≤ J_s)
    (hfin : planarSusceptibility d s J_d < ⊤)
    (hsub : Real.tanh J_s < 1 / (2 * (s : ℝ) * (planarSusceptibility d s J_d).toReal)) :
    anisoSusceptibility d s J_d J_s < ⊤ :=
  (anisoSusceptibility_le_geometric d s hJd hJs hfin hsub).trans_lt ENNReal.ofReal_lt_top

/-- Inverse hyperbolic tangent $\mathrm{artanh}(x) = \frac{1}{2} \ln\left(\frac{1 + x}
{1 - x}\right)$ for $x \in (-1, 1)$. -/
noncomputable def artanh (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log ((1 + x) / (1 - x))

/-- Left-inverse identity $\tanh(\mathrm{artanh}(x)) = x$ for $-1 < x < 1$. -/
lemma tanh_artanh {x : ℝ} (hx1 : -1 < x) (hx2 : x < 1) : Real.tanh (artanh x) = x := by
  have h1mx : 0 < 1 - x := sub_pos.mpr hx2
  have h1px : 0 < 1 + x := by linarith
  have hquot : 0 < (1 + x) / (1 - x) := div_pos h1px h1mx
  let L := artanh x
  have h2L : 2 * L = Real.log ((1 + x) / (1 - x)) := by dsimp only [L, artanh]; ring
  have hexp2 : Real.exp L * Real.exp L = (1 + x) / (1 - x) := by
    rw [← Real.exp_add, ← two_mul, h2L, Real.exp_log hquot]
  have hprod : Real.exp L * Real.exp (-L) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hpos_den : Real.exp L + Real.exp (-L) ≠ 0 := by positivity
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, div_div_div_cancel_right₀ two_ne_zero]
  have hmul : (Real.exp L - Real.exp (-L)) * Real.exp L =
      ((1 + x) / (1 - x) - 1) := by
    linear_combination hexp2 - hprod
  have hmul2 : (Real.exp L + Real.exp (-L)) * Real.exp L =
      ((1 + x) / (1 - x) + 1) := by
    linear_combination hexp2 + hprod
  have hexpL_ne : Real.exp L ≠ 0 := (Real.exp_pos L).ne'
  rw [← mul_div_mul_right _ _ hexpL_ne, hmul, hmul2]
  field_simp [h1mx.ne']
  ring

/-- Critical vertical inverse temperature $J_s^c(J_d) = \sup \{J_s \ge 0 : \chi_{d+s}(J_d, J_s) <
+\infty\}$ taking values in $[0, +\infty]$. -/
noncomputable def criticalVerticalCoupling (d s : ℕ) (J_d : ℝ) : ℝ≥0∞ :=
  ⨆ (J_s : ℝ) (_ : 0 ≤ J_s ∧ anisoSusceptibility d s J_d J_s < ⊤), ENNReal.ofReal J_s

/-- Definitional unfolding of `criticalVerticalCoupling`. -/
lemma criticalVerticalCoupling_def (d s : ℕ) (J_d : ℝ) :
    criticalVerticalCoupling d s J_d =
      ⨆ (J_s : ℝ) (_ : 0 ≤ J_s ∧ anisoSusceptibility d s J_d J_s < ⊤), ENNReal.ofReal J_s := rfl

/-- **Critical curve lower bound** (Remark following Theorem 1):
for $s \ge 1$ and $J_d \ge 0$ with $\chi_d(J_d) < +\infty$,
$$\mathrm{artanh}\!\left(\frac{1}{2s \chi_d(J_d)}\right) \le J_s^c(J_d).$$ -/
theorem artanh_inv_le_criticalVerticalCoupling {d s : ℕ} (hs : 1 ≤ s) {J_d : ℝ}
    (hJd : 0 ≤ J_d) (hfin : planarSusceptibility d s J_d < ⊤) :
    ENNReal.ofReal
        (artanh (1 / (2 * (s : ℝ) * (planarSusceptibility d s J_d).toReal))) ≤
      criticalVerticalCoupling d s J_d := by
  let χd : ℝ := (planarSusceptibility d s J_d).toReal
  have hχd_ge_one : 1 ≤ χd := one_le_toReal_planarSusceptibility d s hJd hfin
  have hs_ge_one : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  let α : ℝ := 1 / (2 * (s : ℝ) * χd)
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hα_lt_one : α < 1 := by
    dsimp only [α]
    rw [div_lt_one (by positivity)]
    nlinarith
  let J_star : ℝ := artanh α
  have hJ_star_pos : 0 < J_star := by
    dsimp only [J_star, artanh]
    have hgt1 : 1 < (1 + α) / (1 - α) := by
      rw [one_lt_div (sub_pos.mpr hα_lt_one)]
      linarith
    exact mul_pos (by norm_num) (Real.log_pos hgt1)
  have htanh_J_star : Real.tanh J_star = α := tanh_artanh (by linarith) hα_lt_one
  have htanh_lt_of_lt : ∀ {x y : ℝ}, x < y → Real.tanh x < Real.tanh y := by
    intro x y hxy
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.sinh_eq,
      Real.cosh_eq, Real.cosh_eq, div_div_div_cancel_right₀ two_ne_zero,
      div_div_div_cancel_right₀ two_ne_zero]
    have hdx : 0 < Real.exp x + Real.exp (-x) := by positivity
    have hdy : 0 < Real.exp y + Real.exp (-y) := by positivity
    rw [div_lt_div_iff₀ hdx hdy]
    have hexp_lt : Real.exp x < Real.exp y := Real.exp_lt_exp.mpr hxy
    have hprod_x : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hprod_y : Real.exp y * Real.exp (-y) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos (-x), Real.exp_pos (-y)]
  have hbelow : ∀ J_s : ℝ, 0 ≤ J_s → J_s < J_star →
      ENNReal.ofReal J_s ≤ criticalVerticalCoupling d s J_d := by
    intro J_s hJs hlt
    have htanh_lt : Real.tanh J_s < α := htanh_J_star ▸ htanh_lt_of_lt hlt
    have hchi_fin : anisoSusceptibility d s J_d J_s < ⊤ :=
      anisoSusceptibility_lt_top d s hJd hJs hfin htanh_lt
    rw [criticalVerticalCoupling_def]
    exact le_iSup₂_of_le J_s ⟨hJs, hchi_fin⟩ le_rfl
  by_cases htop : criticalVerticalCoupling d s J_d = ⊤
  · simp [htop]
  · rw [ENNReal.ofReal_le_iff_le_toReal htop]
    by_contra hnot
    push Not at hnot
    let δ : ℝ := J_star - (criticalVerticalCoupling d s J_d).toReal
    have hδ_pos : 0 < δ := sub_pos.mpr hnot
    obtain ⟨n, hn⟩ := exists_nat_gt (J_star / δ)
    have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    let J_n : ℝ := J_star * (1 - ((n : ℝ) + 2)⁻¹)
    have hJn_nn : 0 ≤ J_n := by
      have h1 : ((n : ℝ) + 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      exact mul_nonneg hJ_star_pos.le (sub_nonneg.mpr h1)
    have hJn_lt : J_n < J_star := by
      have hpos : 0 < J_star * ((n : ℝ) + 2)⁻¹ := by positivity
      dsimp only [J_n]; linarith
    have hle_real : J_n ≤ (criticalVerticalCoupling d s J_d).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal htop).mp (hbelow J_n hJn_nn hJn_lt)
    have hbound : J_star < δ * ((n : ℝ) + 2) := by
      have h1 : J_star / δ < (n : ℝ) + 2 := hn.trans (by linarith)
      rw [div_lt_iff₀ hδ_pos] at h1
      linarith
    dsimp only [J_n, δ] at hle_real hbound
    have hmul := (mul_lt_mul_iff_of_pos_right (inv_pos.mpr hn2_pos)).mpr hbound
    rw [mul_assoc, mul_inv_cancel₀ hn2_pos.ne', mul_one] at hmul
    linarith

/-- **Intended-domain non-vacuity witness**: on the $(1 + 1)$-dimensional anisotropic lattice
$\mathbb{Z}^1 \times \mathbb{Z}^1$ with $J_d = 0$ and vertical coupling $J_s = 1/4 > 0$,
$\chi_1(0) = 1 < +\infty$, $\tanh(1/4) < \frac{1}{2 \cdot 1 \cdot \chi_1(0)}$, and
$\chi_{1+1}(0, 1/4) < +\infty$. -/
theorem exists_nondegenerate_subcritical_anisoIsing :
    ∃ (d s : ℕ) (J_d J_s : ℝ),
      1 ≤ d ∧ 1 ≤ s ∧ 0 ≤ J_d ∧ 0 < J_s ∧
      planarSusceptibility d s J_d < ⊤ ∧
      Real.tanh J_s < 1 / (2 * (s : ℝ) * (planarSusceptibility d s J_d).toReal) ∧
      anisoSusceptibility d s J_d J_s < ⊤ := by
  have hchi0 : planarSusceptibility 1 1 0 = 1 := by
    have hslice : ∀ N : ℕ,
        sliceFiniteSusceptibility 1 1 N ⟨0, self_mem_intLInfBall 0 N⟩ 0 = 1 := by
      intro N
      let t₀ : intLInfBall (0 : Fin 1 → ℤ) N := ⟨0, self_mem_intLInfBall 0 N⟩
      have hcorr0 : ∀ x y : BoxSite 1 1 N,
          sliceTwoPointCorr t₀ 0 x y = if x = y then 1 else 0 := by
        intro x y
        by_cases hxy : x = y
        · subst hxy; simp [sliceTwoPointCorr_def]
        · rw [ite_eq_right_iff.mpr fun h ↦ (hxy h).elim, sliceTwoPointCorr_def,
            subTwoPointCorr_eq_div_subCurrentPartition]
          have hnum : subCurrentPartition (sliceEdges 1 1 N t₀) 0 0 (symmDiff {x} {y}) = 0 := by
            rw [subCurrentPartition_def, currentPartition_def, tsum_congr fun η ↦ ?_, tsum_zero]
            split_ifs with hsrc
            · by_cases hη0 : η = 0
              · subst hη0
                simp only [currentSources_zero] at hsrc
                exfalso
                have hxmem : x ∈ symmDiff ({x} : Finset (BoxSite 1 1 N)) {y} := by
                  simp [Finset.mem_symmDiff, hxy]
                rw [← hsrc] at hxmem
                exact Finset.notMem_empty x hxmem
              · have hex : ∃ e : Edge 1 1 N, η e ≠ 0 := by
                  by_contra hall; push Not at hall; exact hη0 (funext hall)
                obtain ⟨e, he⟩ := hex
                rw [currentWeight_def]
                exact Finset.prod_eq_zero (Finset.mem_univ e)
                  (by simp [restrictCoupling_def, anisoCoupling_def, he])
            · rfl
          rw [hnum, zero_div]
      rw [sliceFiniteSusceptibility_def]
      have hsum : ∀ x ∈ sliceVertices 1 1 N t₀,
          (∑ y ∈ sliceVertices 1 1 N t₀, sliceTwoPointCorr t₀ 0 x y) = 1 := by
        intro x hx
        simp_rw [hcorr0]
        simp [hx]
      refine le_antisymm ?_ (one_le_sliceFiniteSusceptibility 1 1 N t₀ le_rfl)
      rw [Finset.sup'_le_iff]
      intro x hx
      rw [hsum x hx]
    rw [planarSusceptibility_def]
    simp_rw [hslice, ENNReal.ofReal_one, iSup_const]
  have hfin : planarSusceptibility 1 1 0 < ⊤ := by rw [hchi0]; exact ENNReal.one_lt_top
  have htoReal : (planarSusceptibility 1 1 0).toReal = 1 := by simp [hchi0]
  have htanh_lt : Real.tanh (1 / 4 : ℝ) <
      1 / (2 * ((1 : ℕ) : ℝ) * (planarSusceptibility 1 1 0).toReal) := by
    rw [htoReal, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq,
      div_div_div_cancel_right₀ two_ne_zero]
    have hpos_den : 0 < Real.exp (1 / 4 : ℝ) + Real.exp (-(1 / 4 : ℝ)) := by positivity
    rw [div_lt_div_iff₀ hpos_den (by norm_num)]
    have hexp_pos : 0 < Real.exp (-(1 / 4 : ℝ)) := Real.exp_pos _
    have hsq : Real.exp (1 / 4 : ℝ) ^ 2 < 3 := by
      rw [← Real.exp_nat_mul]
      have h1 : (2 : ℕ) * (1 / 4 : ℝ) < 1 := by norm_num
      calc Real.exp ((2 : ℕ) * (1 / 4 : ℝ)) < Real.exp 1 := Real.exp_lt_exp.mpr h1
        _ < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hprod : Real.exp (1 / 4 : ℝ) * Real.exp (-(1 / 4 : ℝ)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [sq_nonneg (Real.exp (1 / 4 : ℝ) - Real.exp (-(1 / 4 : ℝ)))]
  exact ⟨1, 1, 0, 1 / 4, le_rfl, le_rfl, le_rfl, by norm_num, hfin, htanh_lt,
    anisoSusceptibility_lt_top 1 1 le_rfl (by norm_num) hfin htanh_lt⟩

end CrossoverTheorem

end Papers.arxiv_2404_07079
