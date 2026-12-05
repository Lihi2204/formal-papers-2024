module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dávid Tóth, "On an estimate on Götzky's
   domain", arXiv:2403.00469, https://arxiv.org/abs/2403.00469. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_00469.ParallelogramAndReduction

import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints

/-!
# Case of Equality and Main Height Theorem on Götzky's Domain

This file completes the formalization of Dávid Tóth's paper *"On an estimate on Götzky's domain"*
(`arXiv:2403.00469`, Sections 2.1 and 2.6), establishing the sharp lower bound
$y_1 y_2 \ge \sqrt{5}/4$ on $\mathcal{S}_5 \cap \mathcal{T}$ and on Götzky's domain
$\mathcal{F}_5$, the characterization of equality in $\mathcal{F}_5$ via totally elliptic
elements of $\Gamma_{\mathbb{Q}(\sqrt{5})}$ represented by matrices of trace
$\varepsilon_5^{\pm 1}$, and the finiteness of the set of points in $\mathcal{F}_5$ attaining
equality. All proofs are unconditional under standard Lean axioms.

## Main declarations

- `squarefree_five`: proof that $5 \in \mathbb{Z}$ is squarefree, used to instantiate the
  fundamental unit $\varepsilon_5 \in (\mathcal{O}_{\mathbb{Q}(\sqrt{5})})^\times$.
- `gotzkyS5_inter_domainT_height_ge`: sharp lower bound $\sqrt{5}/4 \le y_1 y_2$ for every
  $z \in \mathcal{S}_5 \cap \mathcal{T}$.
- `gotzkyF5_height_ge`: sharp lower bound $\sqrt{5}/4 \le y_1 y_2$ for every $z \in \mathcal{F}_5$.
- `eqPointRight`, `eqPointLeft`, `eqMatRight`, `eqMatLeft`: the canonical equality representatives
  in $\mathbb{H}^2$ and the matrices in $\mathrm{SL}(2, \mathcal{O}_{\mathbb{Q}(\sqrt{5})})$ of
  trace $\varepsilon_5$ and $\varepsilon_5^{-1}$ fixing them.
- `gotzkyF5_height_eq_iff`: for $z \in \mathcal{F}_5$, $y_1 y_2 = \sqrt{5}/4$ holds if and only
  if $z$ is fixed by a totally elliptic element of $\Gamma_{\mathbb{Q}(\sqrt{5})}$ represented by
  a matrix of trace $\varepsilon_5^{\pm 1}$.
- `finite_gotzkyF5_height_eq`, `finite_gotzkyF5_fixed_by_trace_unit`: finiteness of the set of
  points in $\mathcal{F}_5$ attaining equality $y_1 y_2 = \sqrt{5}/4$.
- `main_result`: combined statement of Theorem `\ref{result}`.

## Source correspondence

- Section 2.1 (`2_1_main_result.tex`): Theorem `\ref{result}`.
- Section 2.6 (`2_6_case_of_equality.tex`): analysis of equality $y_1 y_2 = \sqrt{5}/4$ on
  $\mathcal{F}_5$, explicit elliptic fixed points and matrices, and finiteness.
-/

@[expose] public section

noncomputable section

open scoped MatrixGroups
open Set UpperHalfPlane Matrix.SpecialLinearGroup NumberField

namespace Papers.arxiv_2403_00469

/-- The integer `5` is squarefree. -/
theorem squarefree_five : Squarefree (5 : ℤ) :=
  Int.squarefree_natCast.mpr (by decide : Nat.Prime 5).squarefree

/-! ### Sharp lower bound $y_1 y_2 \ge \sqrt{5}/4$ on $\mathcal{S}_5 \cap \mathcal{T}$
and $\mathcal{F}_5$ -/

/-- Sharp lower bound on $\mathcal{S}_5 \cap \mathcal{T}$ (Theorem `\ref{result}`, first claim):
every $z \in \mathcal{S}_5 \cap \mathcal{T}$ satisfies $y_1 y_2 \ge \sqrt{5}/4$. -/
theorem gotzkyS5_inter_domainT_height_ge {z : Fin 2 → ℍ}
    (hzS : z ∈ gotzkyS 5) (hzT : z ∈ domainT) :
    √5 / 4 ≤ pointHeight z := by
  obtain ⟨_, hb54⟩ := gotzky_lemma_five hzS hzT
  obtain ⟨k, hy₁', hy₂', hprod, hratio, hpar⟩ :=
    reduction_to_fundamental_ratio_strip (d := 5) (by norm_num) squarefree_five hzS hzT
  set y₁ := fundUnitReal 5 ^ k * (z 0).im
  set y₂ := fundUnitReal 5 ^ (-k) * (z 1).im
  rw [fundUnitReal_five] at hratio
  have hdisc5 : fieldDiscrReal 5 = 5 := by simp [fieldDiscrReal_def]
  rw [hdisc5] at hpar
  rw [← hprod] at hb54 ⊢
  by_cases hc_left : y₂ / y₁ ≤ 68 / 100
  · exact (endpoint_left_bound hy₁' hy₂' hb54 ⟨hratio.1, hc_left⟩ (hpar _)).1
  · by_cases hc_mid : y₂ / y₁ ≤ 148 / 100
    · exact (middle_interval_bound hy₁' hy₂' hb54 ⟨by linarith, hc_mid⟩ (hpar _)).le
    · exact (endpoint_right_bound hy₁' hy₂' hb54 ⟨by linarith, hratio.2⟩ (hpar _)).1

/-- Sharp lower bound on Götzky's domain $\mathcal{F}_5$ (Theorem `\ref{result}`, second claim):
every $z \in \mathcal{F}_5$ satisfies $y_1 y_2 \ge \sqrt{5}/4$. -/
theorem gotzkyF5_height_ge {z : Fin 2 → ℍ} (hz : z ∈ gotzkyF 5) :
    √5 / 4 ≤ pointHeight z :=
  gotzkyS5_inter_domainT_height_ge hz.2 hz.1.2

/-! ### Ratio restriction and strict vertex maximization at equality -/

private lemma imRatio_eq_goldenRatio_or_inv_of_height_eq {z : Fin 2 → ℍ}
    (hz : z ∈ gotzkyF 5) (heq : pointHeight z = √5 / 4) :
    imRatio z = Real.goldenRatio ∨ imRatio z = Real.goldenRatio⁻¹ := by
  obtain ⟨⟨hzU, hzT⟩, hzS⟩ := hz
  obtain ⟨_, hb54⟩ := gotzky_lemma_five hzS hzT
  obtain ⟨k, hy₁', hy₂', hprod, hratio, hpar⟩ :=
    reduction_to_fundamental_ratio_strip (d := 5) (by norm_num) squarefree_five hzS hzT
  set y₁ := fundUnitReal 5 ^ k * (z 0).im
  set y₂ := fundUnitReal 5 ^ (-k) * (z 1).im
  rw [fundUnitReal_five] at hratio
  have hdisc5 : fieldDiscrReal 5 = 5 := by simp [fieldDiscrReal_def]
  rw [hdisc5] at hpar
  have hprod_eq : y₁ * y₂ = √5 / 4 := hprod.trans heq
  rw [← hprod] at hb54
  have hφ : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hφ_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hU : Real.goldenRatio ^ (-2 : ℤ) ≤ imRatio z ∧ imRatio z < Real.goldenRatio ^ (2 : ℤ) := by
    have hU' := (mem_gotzkyU_iff 5 z).mp hzU
    rwa [fundUnitReal_five] at hU'
  have hratio_rel : y₂ / y₁ = Real.goldenRatio ^ (-(2 * k)) * imRatio z := by
    have hrat := imRatio_scaleMapT 5 k z
    rw [imRatio_def, im_scaleMapT_zero, im_scaleMapT_one] at hrat
    change y₂ / y₁ = fundUnitReal 5 ^ (-(2 * k)) * imRatio z at hrat
    rwa [fundUnitReal_five] at hrat
  have hk_bound : ∀ m : ℤ, imRatio z = Real.goldenRatio ^ m →
      -2 ≤ m ∧ m < 2 := by
    intro m hm
    rw [hm] at hU
    refine ⟨?_, ?_⟩
    · by_contra hlt; push Not at hlt
      exact not_lt.mpr hU.1 (zpow_lt_zpow_right₀ hφ (by omega))
    · by_contra hle; push Not at hle
      exact not_le.mpr hU.2 (zpow_le_zpow_right₀ hφ.le (by omega))
  by_cases hc_left : y₂ / y₁ ≤ 68 / 100
  · have hc_inv : y₂ / y₁ = Real.goldenRatio⁻¹ :=
      (endpoint_left_bound hy₁' hy₂' hb54 ⟨hratio.1, hc_left⟩ (hpar _)).2 hprod_eq
    have him : imRatio z = Real.goldenRatio ^ (2 * k - 1) := by
      rw [hratio_rel, ← zpow_neg_one] at hc_inv
      have hmul := congrArg (fun x : ℝ ↦ Real.goldenRatio ^ (2 * k) * x) hc_inv
      rw [← mul_assoc, ← zpow_add₀ hφ_pos.ne', add_neg_cancel, zpow_zero, one_mul,
        ← zpow_add₀ hφ_pos.ne', show 2 * k + (-1) = 2 * k - 1 by ring] at hmul
      exact hmul
    obtain ⟨hm1, hm2⟩ := hk_bound (2 * k - 1) him
    have hk_cases : k = 0 ∨ k = 1 := by omega
    rcases hk_cases with rfl | rfl
    · right; simpa using him
    · left; simpa using him
  · by_cases hc_mid : y₂ / y₁ ≤ 148 / 100
    · exfalso
      have hlt := middle_interval_bound hy₁' hy₂' hb54 ⟨by linarith, hc_mid⟩ (hpar _)
      linarith
    · have hc_phi : y₂ / y₁ = Real.goldenRatio :=
        (endpoint_right_bound hy₁' hy₂' hb54 ⟨by linarith, hratio.2⟩ (hpar _)).2 hprod_eq
      have him : imRatio z = Real.goldenRatio ^ (2 * k + 1) := by
        rw [hratio_rel] at hc_phi
        have hmul := congrArg (fun x : ℝ ↦ Real.goldenRatio ^ (2 * k) * x) hc_phi
        rw [← mul_assoc, ← zpow_add₀ hφ_pos.ne', add_neg_cancel, zpow_zero, one_mul] at hmul
        exact hmul.trans (zpow_add_one₀ hφ_pos.ne' (2 * k)).symm
      obtain ⟨hm1, hm2⟩ := hk_bound (2 * k + 1) him
      have hk_cases : k = -1 ∨ k = 0 := by omega
      rcases hk_cases with rfl | rfl
      · right; simpa using him
      · left; simpa using him

private lemma eq_vertex_of_normSqFunc_eq_vertexMax {y₁ y₂ a x₁ x₂ : ℝ}
    (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hb : (54 / 100 : ℝ) < y₁ * y₂)
    (ha : a ∈ Ioo (-1 : ℝ) 1) (hH : 0 ≤ auxH a (y₂ / y₁))
    (hp : (x₁, x₂) ∈ parallelogramPlane a 5)
    (heq : normSqFunc y₁ y₂ x₁ x₂ - y₁ ^ 2 * y₂ ^ 2 =
      max (shiftedG 5 (y₁ * y₂) (y₂ / y₁) ((a * √5 + 2) / 4))
        (shiftedG 5 (y₁ * y₂) (y₂ / y₁) ((a * √5 - 2) / 4))) :
    (x₁ = (√5 * (1 + a) - 2) / 4 - √5 / 2 ∧ x₂ = (√5 * (1 + a) - 2) / 4) ∨
    (x₁ = (√5 * (1 + a) + 2) / 4 - √5 / 2 ∧ x₂ = (√5 * (1 + a) + 2) / 4) ∨
    (x₁ = -((√5 * (1 + a) - 2) / 4 - √5 / 2) ∧ x₂ = -((√5 * (1 + a) - 2) / 4)) ∨
    (x₁ = -((√5 * (1 + a) + 2) / 4 - √5 / 2) ∧ x₂ = -((√5 * (1 + a) + 2) / 4)) := by
  set b := y₁ * y₂
  set c := y₂ / y₁
  set M := max (shiftedG 5 b c ((a * √5 + 2) / 4)) (shiftedG 5 b c ((a * √5 - 2) / 4))
  have h1a : 0 < 1 + a := by linarith [ha.1]
  have h5_pos : (0 : ℝ) < √5 := Real.sqrt_pos.mpr (by norm_num)
  obtain ⟨xg, hxg0, hxg_le, hxg_lt⟩ := edgeFuncG_max_at_endpoint a hy₁ hy₂ hb
  obtain ⟨xh, hxh0, hxh_le, hxh_lt⟩ := edgeFuncH_max_at_endpoint hy₁ hy₂ hb ha hH
  have hg_val₁ :
      edgeFuncG y₁ y₂ 5 ((√5 * (1 + a) - 2) / 4) = shiftedG 5 b c ((a * √5 - 2) / 4) := by
    rw [edgeFuncG_eq_shiftedG hy₁.ne' hy₂.ne' (by norm_num)]
    congr 1; ring
  have hg_val₂ :
      edgeFuncG y₁ y₂ 5 ((√5 * (1 + a) + 2) / 4) = shiftedG 5 b c ((a * √5 + 2) / 4) := by
    rw [edgeFuncG_eq_shiftedG hy₁.ne' hy₂.ne' (by norm_num)]
    congr 1; ring
  have hh_val₁ :
      edgeFuncH y₁ y₂ a ((-√5 * (1 + a) - 2) / 4) = shiftedG 5 b c ((a * √5 + 2) / 4) := by
    rw [← hg_val₂, edgeFuncH_def, edgeFuncG_def]
    have h1 : -1 / (1 + a) - ((1 - a) / (1 + a)) * ((-√5 * (1 + a) - 2) / 4) =
        -((√5 * (1 + a) + 2) / 4 - √5 / 2) := by field_simp; ring
    have h2 : (-√5 * (1 + a) - 2) / 4 = -((√5 * (1 + a) + 2) / 4) := by ring
    rw [h1, h2, normSqFunc_neg]
  have hh_val₂ :
      edgeFuncH y₁ y₂ a ((√5 * (1 + a) - 2) / 4) = shiftedG 5 b c ((a * √5 - 2) / 4) := by
    rw [← hg_val₁, edgeFuncH_def, edgeFuncG_def]
    have h1 : -1 / (1 + a) - ((1 - a) / (1 + a)) * ((√5 * (1 + a) - 2) / 4) =
        (√5 * (1 + a) - 2) / 4 - √5 / 2 := by field_simp; ring
    rw [h1]
  have hxg_le_M : edgeFuncG y₁ y₂ 5 xg ≤ M := by
    rcases hxg0 with rfl | hxg0
    · rw [hg_val₁]; exact le_max_right _ _
    · have : xg = (√5 * (1 + a) + 2) / 4 := hxg0
      rw [this, hg_val₂]; exact le_max_left _ _
  have hxh_le_M : edgeFuncH y₁ y₂ a xh ≤ M := by
    rcases hxh0 with rfl | hxh0
    · rw [hh_val₁]; exact le_max_left _ _
    · have : xh = (√5 * (1 + a) - 2) / 4 := hxh0
      rw [this, hh_val₂]; exact le_max_right _ _
  have hsegG : ∀ u v : ℝ, (u, v) ∈ parallelogramPlane a 5 → u - v = -√5 / 2 →
      normSqFunc y₁ y₂ u v - y₁ ^ 2 * y₂ ^ 2 = M →
      (u = (√5 * (1 + a) - 2) / 4 - √5 / 2 ∧ v = (√5 * (1 + a) - 2) / 4) ∨
      (u = (√5 * (1 + a) + 2) / 4 - √5 / 2 ∧ v = (√5 * (1 + a) + 2) / 4) := by
    intro u v hp' huv heq'
    have hu : u = v - √5 / 2 := by linarith
    have hv_lo : (√5 * (1 + a) - 2) / 4 ≤ v := by have h3 := hp'.2.2.1; rw [hu] at h3; linarith
    have hv_hi : v ≤ (√5 * (1 + a) + 2) / 4 := by have h4 := hp'.2.2.2; rw [hu] at h4; linarith
    have hval : edgeFuncG y₁ y₂ 5 v = M := by simpa [edgeFuncG_def, hu] using heq'
    rcases hv_lo.eq_or_lt with h1 | h1
    · left; exact ⟨by linarith, h1.symm⟩
    · rcases hv_hi.eq_or_lt with h2 | h2
      · right; exact ⟨by linarith, h2⟩
      · exfalso
        have hlt := (hxg_lt v ⟨h1, h2⟩).trans_le hxg_le_M
        linarith
  have hsegH : ∀ u v : ℝ, (u, v) ∈ parallelogramPlane a 5 →
      (1 + a) * u + (1 - a) * v = -1 →
      normSqFunc y₁ y₂ u v - y₁ ^ 2 * y₂ ^ 2 = M →
      (u = (√5 * (1 + a) - 2) / 4 - √5 / 2 ∧ v = (√5 * (1 + a) - 2) / 4) ∨
      (u = -((√5 * (1 + a) + 2) / 4 - √5 / 2) ∧ v = -((√5 * (1 + a) + 2) / 4)) := by
    intro u v hp' huv heq'
    have hu : u = -1 / (1 + a) - ((1 - a) / (1 + a)) * v := by field_simp; linarith
    have hv_lo : (-√5 * (1 + a) - 2) / 4 ≤ v := by
      have hmul := mul_le_mul_of_nonneg_left hp'.2.1 h1a.le; nlinarith
    have hv_hi : v ≤ (√5 * (1 + a) - 2) / 4 := by
      have hmul := mul_le_mul_of_nonneg_left hp'.1 h1a.le; nlinarith
    have hval : edgeFuncH y₁ y₂ a v = M := by simpa [edgeFuncH_def, hu] using heq'
    rcases hv_lo.eq_or_lt with h1 | h1
    · right
      have hv_eq : v = -((√5 * (1 + a) + 2) / 4) := by linarith
      refine ⟨?_, hv_eq⟩
      rw [hu, hv_eq]; field_simp; ring
    · rcases hv_hi.eq_or_lt with h2 | h2
      · left
        refine ⟨?_, h2⟩
        rw [hu, h2]; field_simp; ring
      · exfalso
        have hlt := (hxh_lt v ⟨h1, h2⟩).trans_le hxh_le_M
        linarith
  let L := max (x₂ - √5 / 2) ((-1 - (1 - a) * x₂) / (1 + a))
  let U := min (x₂ + √5 / 2) ((1 - (1 - a) * x₂) / (1 + a))
  have hL_le : L ≤ x₁ :=
    max_le (by linarith [hp.1]) ((div_le_iff₀ h1a).mpr (by linarith [hp.2.2.1]))
  have hx_le_U : x₁ ≤ U :=
    le_min (by linarith [hp.2.1]) ((le_div_iff₀ h1a).mpr (by linarith [hp.2.2.2]))
  have hL_mem : (L, x₂) ∈ parallelogramPlane a 5 := by
    have h1 : x₂ - √5 / 2 ≤ L := le_max_left _ _
    have h2 : L ≤ x₂ + √5 / 2 := hL_le.trans (by linarith [hp.2.1])
    have h3 : (-1 - (1 - a) * x₂) / (1 + a) ≤ L := le_max_right _ _
    have h4 : L ≤ (1 - (1 - a) * x₂) / (1 + a) :=
      hL_le.trans ((le_div_iff₀ h1a).mpr (by linarith [hp.2.2.2]))
    rw [div_le_iff₀ h1a] at h3
    rw [le_div_iff₀ h1a] at h4
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hU_mem : (U, x₂) ∈ parallelogramPlane a 5 := by
    have h1 : x₂ - √5 / 2 ≤ U := (by linarith [hp.1] : x₂ - √5 / 2 ≤ x₁).trans hx_le_U
    have h2 : U ≤ x₂ + √5 / 2 := min_le_left _ _
    have h3 : (-1 - (1 - a) * x₂) / (1 + a) ≤ U :=
      ((div_le_iff₀ h1a).mpr (by linarith [hp.2.2.1])).trans hx_le_U
    have h4 : U ≤ (1 - (1 - a) * x₂) / (1 + a) := min_le_right _ _
    rw [div_le_iff₀ h1a] at h3
    rw [le_div_iff₀ h1a] at h4
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hL_le_M : normSqFunc y₁ y₂ L x₂ - y₁ ^ 2 * y₂ ^ 2 ≤ M :=
    parallelogram_max_le_vertices hy₁ hy₂ (by norm_num) ha ⟨xg, hxg0, hxg_le⟩
      ⟨xh, hxh0, hxh_le⟩ hL_mem
  have hU_le_M : normSqFunc y₁ y₂ U x₂ - y₁ ^ 2 * y₂ ^ 2 ≤ M :=
    parallelogram_max_le_vertices hy₁ hy₂ (by norm_num) ha ⟨xg, hxg0, hxg_le⟩
      ⟨xh, hxh0, hxh_le⟩ hU_mem
  have hx_edge : x₁ = L ∨ x₁ = U := by
    rcases hL_le.eq_or_lt with rfl | hltL
    · exact Or.inl rfl
    · rcases hx_le_U.eq_or_lt with rfl | hltU
      · exact Or.inr rfl
      · exfalso
        have hcoeff : 0 < x₂ ^ 2 + y₂ ^ 2 := by positivity
        have hsq : x₁ ^ 2 < max (L ^ 2) (U ^ 2) := by
          rcases le_total 0 x₁ with h0 | h0
          · exact lt_of_lt_of_le (by nlinarith) (le_max_right _ _)
          · exact lt_of_lt_of_le (by nlinarith) (le_max_left _ _)
        rcases le_total (L ^ 2) (U ^ 2) with hLU | hUL
        · rw [max_eq_right hLU] at hsq
          have hlt_n : normSqFunc y₁ y₂ x₁ x₂ < normSqFunc y₁ y₂ U x₂ := by
            rw [normSqFunc_def, normSqFunc_def]; nlinarith
          linarith
        · rw [max_eq_left hUL] at hsq
          have hlt_n : normSqFunc y₁ y₂ x₁ x₂ < normSqFunc y₁ y₂ L x₂ := by
            rw [normSqFunc_def, normSqFunc_def]; nlinarith
          linarith
  rcases hx_edge with rfl | rfl
  · rcases max_choice (x₂ - √5 / 2) ((-1 - (1 - a) * x₂) / (1 + a)) with hL1 | hL2
    · rcases hsegG L x₂ hL_mem (by linarith) heq with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · have hL_eq : L = (-1 - (1 - a) * x₂) / (1 + a) := hL2
      rcases hsegH L x₂ hL_mem (by rw [hL_eq]; field_simp; ring) heq with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr h))
  · have hneg_mem : (-U, -x₂) ∈ parallelogramPlane a 5 := neg_mem_parallelogramPlane.mpr hU_mem
    have hneg_eq : normSqFunc y₁ y₂ (-U) (-x₂) - y₁ ^ 2 * y₂ ^ 2 = M := by
      rw [normSqFunc_neg]; exact heq
    rcases min_choice (x₂ + √5 / 2) ((1 - (1 - a) * x₂) / (1 + a)) with hU1 | hU2
    · rcases hsegG (-U) (-x₂) hneg_mem (by linarith) hneg_eq with ⟨hu1, hu2⟩ | ⟨hu1, hu2⟩
      · exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith⟩))
    · have hU_eq : U = (1 - (1 - a) * x₂) / (1 + a) := hU2
      rcases hsegH (-U) (-x₂) hneg_mem (by rw [hU_eq]; field_simp; ring) hneg_eq with
        ⟨hu1, hu2⟩ | ⟨hu1, hu2⟩
      · exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith⟩))
      · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)

/-! ### Explicit equality representatives and totally elliptic matrices (Section 2.6) -/

/-- The canonical equality point in $\mathbb{H}^2$ for $y_2 / y_1 = \varphi$:
$z_+ = (\frac{\varphi^{-2}}{2} + \frac{i}{2}\sqrt{1 + \varphi^{-2}},
\frac{\varphi^2}{2} + \frac{i}{2}\sqrt{1 + \varphi^2})$. -/
def eqPointRight : Fin 2 → ℍ :=
  ![⟨⟨Real.goldenRatio⁻¹ ^ 2 / 2, √(1 + Real.goldenRatio⁻¹ ^ 2) / 2⟩, by positivity⟩,
    ⟨⟨Real.goldenRatio ^ 2 / 2, √(1 + Real.goldenRatio ^ 2) / 2⟩, by positivity⟩]

/-- The canonical equality point in $\mathbb{H}^2$ for $y_2 / y_1 = \varphi^{-1}$:
$z_- = (\frac{\varphi^{-1}}{2} + \frac{i}{2}\sqrt{1 + \varphi^2},
-\frac{\varphi}{2} + \frac{i}{2}\sqrt{1 + \varphi^{-2}})$. -/
def eqPointLeft : Fin 2 → ℍ :=
  ![⟨⟨Real.goldenRatio⁻¹ / 2, √(1 + Real.goldenRatio ^ 2) / 2⟩, by positivity⟩,
    ⟨⟨-Real.goldenRatio / 2, √(1 + Real.goldenRatio⁻¹ ^ 2) / 2⟩, by positivity⟩]

/-- The matrix $A = \begin{pmatrix} \varepsilon_5^{-1} & 1 - \varepsilon_5^{-1} \\ -1 & 1
\end{pmatrix} \in \mathrm{SL}(2, \mathcal{O}_{\mathbb{Q}(\sqrt{5})})$ of trace $\varepsilon_5$
fixing `eqPointRight`. -/
def eqMatRight : SL(2, 𝓞 (QuadField 5)) :=
  let ε := fundUnitInt (d := 5) (by norm_num) squarefree_five
  ⟨!![((ε⁻¹ : (𝓞 (QuadField 5))ˣ) : 𝓞 (QuadField 5)),
       1 - ((ε⁻¹ : (𝓞 (QuadField 5))ˣ) : 𝓞 (QuadField 5));
       -1, 1], by
    rw [Matrix.det_fin_two]; simp⟩

/-- The matrix $B = \begin{pmatrix} 0 & 1 \\ -1 & \varepsilon_5^{-1} \end{pmatrix}
\in \mathrm{SL}(2, \mathcal{O}_{\mathbb{Q}(\sqrt{5})})$ of trace $\varepsilon_5^{-1}$ fixing
`eqPointLeft`. -/
def eqMatLeft : SL(2, 𝓞 (QuadField 5)) :=
  let ε := fundUnitInt (d := 5) (by norm_num) squarefree_five
  ⟨!![0, 1; -1, ((ε⁻¹ : (𝓞 (QuadField 5))ˣ) : 𝓞 (QuadField 5))], by
    rw [Matrix.det_fin_two]; simp⟩

private lemma quadEmb₁_inv_fundUnitInt_five :
    quadEmb₁ 5 (by norm_num)
      (((fundUnitInt (d := 5) (by norm_num) squarefree_five)⁻¹ : (𝓞 (QuadField 5))ˣ) :
        QuadField 5) = Real.goldenRatio⁻¹ := by
  let ε := fundUnitInt (d := 5) (by norm_num) squarefree_five
  have h1 : quadEmb₁ 5 (by norm_num) (ε : QuadField 5) = Real.goldenRatio := by
    rw [quadEmb₁_fundUnitInt, fundUnitReal_five]
  have hmul : quadEmb₁ 5 (by norm_num) (ε : QuadField 5) *
      quadEmb₁ 5 (by norm_num) (((ε⁻¹ : (𝓞 (QuadField 5))ˣ) : QuadField 5)) = 1 := by
    rw [← map_mul, ← NumberField.Units.coe_mul, mul_inv_cancel, NumberField.Units.coe_one, map_one]
  rw [h1] at hmul
  exact eq_inv_of_mul_eq_one_right hmul

private lemma quadEmb₂_inv_fundUnitInt_five :
    quadEmb₂ 5 (by norm_num)
      (((fundUnitInt (d := 5) (by norm_num) squarefree_five)⁻¹ : (𝓞 (QuadField 5))ˣ) :
        QuadField 5) = -Real.goldenRatio := by
  let ε := fundUnitInt (d := 5) (by norm_num) squarefree_five
  have h2 : quadEmb₂ 5 (by norm_num) (ε : QuadField 5) = Real.goldenConj :=
    quadEmb₂_fundUnitInt_five
  have hmul : quadEmb₂ 5 (by norm_num) (ε : QuadField 5) *
      quadEmb₂ 5 (by norm_num) (((ε⁻¹ : (𝓞 (QuadField 5))ˣ) : QuadField 5)) = 1 := by
    rw [← map_mul, ← NumberField.Units.coe_mul, mul_inv_cancel, NumberField.Units.coe_one, map_one]
  rw [h2] at hmul
  have hinv : Real.goldenConj * (-Real.goldenRatio) = 1 := by
    rw [Real.goldenConj, Real.goldenRatio]; ring_nf; norm_num
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hinv) (hmul.trans hinv.symm)

theorem eqMatRight_trace :
    eqMatRight.1.trace =
      (fundUnitInt (d := 5) (by norm_num) squarefree_five : 𝓞 (QuadField 5)) := by
  let ε := fundUnitInt (d := 5) (by norm_num) squarefree_five
  have htr : eqMatRight.1.trace =
      ((ε⁻¹ : (𝓞 (QuadField 5))ˣ) : 𝓞 (QuadField 5)) + 1 := by
    rw [Matrix.trace_fin_two]; rfl
  rw [htr]
  apply RingOfIntegers.coe_injective
  apply quadEmb₁_injective (d := 5) (by norm_num)
  dsimp [ε]
  rw [RingHom.map_add, RingHom.map_add, RingHom.map_one, RingHom.map_one,
    quadEmb₁_inv_fundUnitInt_five, quadEmb₁_fundUnitInt,
    fundUnitReal_five, Real.inv_goldenRatio, Real.goldenConj, Real.goldenRatio]
  ring

theorem eqMatLeft_trace :
    eqMatLeft.1.trace =
      ((fundUnitInt (d := 5) (by norm_num) squarefree_five)⁻¹ : (𝓞 (QuadField 5))ˣ) := by
  rw [Matrix.trace_fin_two]; simp [eqMatLeft]

theorem isTotallyElliptic_eqMatRight :
    IsTotallyElliptic (hilbertEmbed (quadEmbPair 5 (by norm_num))
      (↑eqMatRight : PSL(2, 𝓞 (QuadField 5)))) := by
  rw [isTotallyElliptic_def]
  intro i
  refine ⟨Matrix.SpecialLinearGroup.map
    ((quadEmbPair 5 (by norm_num) i).comp (algebraMap (𝓞 (QuadField 5)) (QuadField 5))) eqMatRight,
    by rw [hilbertEmbed_apply, pslMap_mk], ?_⟩
  rw [Matrix.trace_fin_two]
  simp only [Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply, RingHom.comp_apply]
  rw [← map_add (quadEmbPair 5 (by norm_num) i),
    ← map_add (algebraMap (𝓞 (QuadField 5)) (QuadField 5)), ← Matrix.trace_fin_two,
    eqMatRight_trace, ← RingOfIntegers.coe_eq_algebraMap]
  have hφ_gt : (1 : ℝ) < Real.goldenRatio := Real.one_lt_goldenRatio
  have hφ_lt : Real.goldenRatio < 2 := Real.goldenRatio_lt_two
  fin_cases i
  · change |(quadEmbPair 5 (by norm_num) 0)
      (fundUnitInt (d := 5) (by norm_num) squarefree_five : 𝓞 (QuadField 5))| < 2
    rw [quadEmbPair_zero, quadEmb₁_fundUnitInt (d := 5), fundUnitReal_five,
      abs_of_pos (lt_trans zero_lt_one hφ_gt)]
    exact hφ_lt
  · change |(quadEmbPair 5 (by norm_num) 1)
      (fundUnitInt (d := 5) (by norm_num) squarefree_five : 𝓞 (QuadField 5))| < 2
    rw [quadEmbPair_one, quadEmb₂_fundUnitInt_five, Real.goldenConj, abs_lt]
    have hs5 : (2 : ℝ) < √5 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have hs5' : √5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    constructor <;> linarith

theorem isTotallyElliptic_eqMatLeft :
    IsTotallyElliptic (hilbertEmbed (quadEmbPair 5 (by norm_num))
      (↑eqMatLeft : PSL(2, 𝓞 (QuadField 5)))) := by
  rw [isTotallyElliptic_def]
  intro i
  refine ⟨Matrix.SpecialLinearGroup.map
    ((quadEmbPair 5 (by norm_num) i).comp (algebraMap (𝓞 (QuadField 5)) (QuadField 5))) eqMatLeft,
    by rw [hilbertEmbed_apply, pslMap_mk], ?_⟩
  rw [Matrix.trace_fin_two]
  simp only [Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply, RingHom.comp_apply]
  rw [← map_add (quadEmbPair 5 (by norm_num) i),
    ← map_add (algebraMap (𝓞 (QuadField 5)) (QuadField 5)), ← Matrix.trace_fin_two,
    eqMatLeft_trace, ← RingOfIntegers.coe_eq_algebraMap]
  have hφ_gt : (1 : ℝ) < Real.goldenRatio := Real.one_lt_goldenRatio
  have hφ_lt : Real.goldenRatio < 2 := Real.goldenRatio_lt_two
  fin_cases i
  · change |(quadEmbPair 5 (by norm_num) 0)
      (((fundUnitInt (d := 5) (by norm_num) squarefree_five)⁻¹ : (𝓞 (QuadField 5))ˣ) :
        𝓞 (QuadField 5))| < 2
    rw [quadEmbPair_zero, quadEmb₁_inv_fundUnitInt_five,
      abs_of_pos (inv_pos.mpr (lt_trans zero_lt_one hφ_gt))]
    exact lt_trans (inv_lt_one_of_one_lt₀ hφ_gt) (by norm_num)
  · change |(quadEmbPair 5 (by norm_num) 1)
      (((fundUnitInt (d := 5) (by norm_num) squarefree_five)⁻¹ : (𝓞 (QuadField 5))ˣ) :
        𝓞 (QuadField 5))| < 2
    rw [quadEmbPair_one, quadEmb₂_inv_fundUnitInt_five, abs_neg,
      abs_of_pos (lt_trans zero_lt_one hφ_gt)]
    exact hφ_lt

private lemma upperHalfPlane_smul_eq_self_of_quad {A : SL(2, ℝ)} {τ : ℍ}
    (h10 : A 1 0 ≠ 0)
    (hre : τ.re = (A 0 0 - A 1 1) / (2 * A 1 0))
    (him : τ.im ^ 2 = (4 - A.1.trace ^ 2) / (4 * A 1 0 ^ 2)) :
    A • τ = τ := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  have htr : A.1.trace = A 0 0 + A 1 1 := Matrix.trace_fin_two A.1
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    rw [← Matrix.det_fin_two, A.det_coe]
  have hz :
      (A 1 0 : ℂ) * (τ : ℂ) ^ 2 + ((A 1 1 : ℂ) - (A 0 0 : ℂ)) * (τ : ℂ) - (A 0 1 : ℂ) = 0 := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, sq, Complex.ofReal_re,
        Complex.ofReal_im, Complex.sub_im, zero_mul, sub_zero, Complex.zero_re]
      change A 1 0 * (τ.re * τ.re - τ.im * τ.im) + (A 1 1 - A 0 0) * τ.re - A 0 1 = 0
      have him' : τ.im * τ.im = (4 - (A 0 0 + A 1 1) ^ 2) / (4 * A 1 0 ^ 2) := by
        rw [← sq, him, htr]
      rw [hre, him']
      field_simp
      linear_combination 16 * hdet
    · simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, sq, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, sub_zero, Complex.zero_im]
      change A 1 0 * (τ.re * τ.im + τ.im * τ.re) + (A 1 1 - A 0 0) * τ.im = 0
      rw [hre]; field_simp; ring
  have hden_ne : (A 1 0 : ℂ) * (τ : ℂ) + (A 1 1 : ℂ) ≠ 0 := by
    intro h0
    have him0 := congrArg Complex.im h0
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, Complex.zero_im] at him0
    exact mul_ne_zero h10 τ.im_ne_zero him0
  rw [div_eq_iff hden_ne]
  linear_combination -hz

theorem eqMatRight_smul_eqPointRight :
    hilbertEmbed (quadEmbPair 5 (by norm_num))
      (↑eqMatRight : PSL(2, 𝓞 (QuadField 5))) • eqPointRight = eqPointRight := by
  funext i
  rw [hilbertEmbed_mk_smul_apply]
  have h5_sq : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hφ_def : Real.goldenRatio = (1 + √5) / 2 := rfl
  have hφ_inv : Real.goldenRatio⁻¹ = Real.goldenRatio - 1 := by
    rw [Real.inv_goldenRatio, Real.goldenConj]; ring
  have h1_emb1 : quadEmb₁ 5 (by norm_num) 1 = 1 := map_one _
  have h1_emb2 : quadEmb₂ 5 (by norm_num) 1 = 1 := map_one _
  have h0_emb1 : quadEmb₁ 5 (by norm_num) 0 = 0 := map_zero _
  have h0_emb2 : quadEmb₂ 5 (by norm_num) 0 = 0 := map_zero _
  fin_cases i
  · change Matrix.SpecialLinearGroup.map
        ((quadEmbPair 5 (by norm_num) 0).comp (algebraMap (𝓞 (QuadField 5)) (QuadField 5)))
        eqMatRight • eqPointRight 0 = eqPointRight 0
    refine upperHalfPlane_smul_eq_self_of_quad ?_ ?_ ?_
    · change quadEmbPair 5 (by norm_num) 0 (-1 : QuadField 5) ≠ 0
      rw [map_neg, map_one]; norm_num
    · change Real.goldenRatio⁻¹ ^ 2 / 2 =
        (quadEmbPair 5 (by norm_num) 0
          ((fundUnitInt (d := 5) (by norm_num) squarefree_five)⁻¹ :
            (𝓞 (QuadField 5))ˣ) -
         quadEmbPair 5 (by norm_num) 0 (1 : QuadField 5)) /
        (2 * quadEmbPair 5 (by norm_num) 0 (-1 : QuadField 5))
      rw [quadEmbPair_zero, ← RingOfIntegers.coe_eq_algebraMap, NumberField.Units.coe_coe,
        quadEmb₁_inv_fundUnitInt_five, map_neg, h1_emb1, hφ_inv, hφ_def]
      linear_combination (1 / 8 : ℝ) * h5_sq
    · rw [Matrix.trace_fin_two]
      change (√(1 + Real.goldenRatio⁻¹ ^ 2) / 2) ^ 2 =
        (4 - (quadEmbPair 5 (by norm_num) 0
          ((fundUnitInt (d := 5) (by norm_num) squarefree_five)⁻¹ :
            (𝓞 (QuadField 5))ˣ) +
         quadEmbPair 5 (by norm_num) 0 (1 : QuadField 5)) ^ 2) /
        (4 * (quadEmbPair 5 (by norm_num) 0 (-1 : QuadField 5)) ^ 2)
      rw [quadEmbPair_zero, ← RingOfIntegers.coe_eq_algebraMap, NumberField.Units.coe_coe,
        quadEmb₁_inv_fundUnitInt_five, map_neg, h1_emb1, div_pow, Real.sq_sqrt (by positivity),
        hφ_inv, hφ_def]
      linear_combination (1 / 8 : ℝ) * h5_sq
  · change Matrix.SpecialLinearGroup.map
        ((quadEmbPair 5 (by norm_num) 1).comp (algebraMap (𝓞 (QuadField 5)) (QuadField 5)))
        eqMatRight • eqPointRight 1 = eqPointRight 1
    refine upperHalfPlane_smul_eq_self_of_quad ?_ ?_ ?_
    · change quadEmbPair 5 (by norm_num) 1 (-1 : QuadField 5) ≠ 0
      rw [map_neg, map_one]; norm_num
    · change Real.goldenRatio ^ 2 / 2 =
        (quadEmbPair 5 (by norm_num) 1
          ((fundUnitInt (d := 5) (by norm_num) squarefree_five)⁻¹ :
            (𝓞 (QuadField 5))ˣ) -
         quadEmbPair 5 (by norm_num) 1 (1 : QuadField 5)) /
        (2 * quadEmbPair 5 (by norm_num) 1 (-1 : QuadField 5))
      rw [quadEmbPair_one, ← RingOfIntegers.coe_eq_algebraMap, NumberField.Units.coe_coe,
        quadEmb₂_inv_fundUnitInt_five, map_neg, h1_emb2, hφ_def]
      linear_combination (1 / 8 : ℝ) * h5_sq
    · rw [Matrix.trace_fin_two]
      change (√(1 + Real.goldenRatio ^ 2) / 2) ^ 2 =
        (4 - (quadEmbPair 5 (by norm_num) 1
          ((fundUnitInt (d := 5) (by norm_num) squarefree_five)⁻¹ :
            (𝓞 (QuadField 5))ˣ) +
         quadEmbPair 5 (by norm_num) 1 (1 : QuadField 5)) ^ 2) /
        (4 * (quadEmbPair 5 (by norm_num) 1 (-1 : QuadField 5)) ^ 2)
      rw [quadEmbPair_one, ← RingOfIntegers.coe_eq_algebraMap, NumberField.Units.coe_coe,
        quadEmb₂_inv_fundUnitInt_five, map_neg, h1_emb2, div_pow, Real.sq_sqrt (by positivity),
        hφ_def]
      linear_combination (1 / 8 : ℝ) * h5_sq

theorem eqMatLeft_smul_eqPointLeft :
    hilbertEmbed (quadEmbPair 5 (by norm_num))
      (↑eqMatLeft : PSL(2, 𝓞 (QuadField 5))) • eqPointLeft = eqPointLeft := by
  funext i
  rw [hilbertEmbed_mk_smul_apply]
  have h5_sq : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hφ_def : Real.goldenRatio = (1 + √5) / 2 := rfl
  have hφ_inv : Real.goldenRatio⁻¹ = Real.goldenRatio - 1 := by
    rw [Real.inv_goldenRatio, Real.goldenConj]; ring
  have h1_emb1 : quadEmb₁ 5 (by norm_num) 1 = 1 := map_one _
  have h1_emb2 : quadEmb₂ 5 (by norm_num) 1 = 1 := map_one _
  have h0_emb1 : quadEmb₁ 5 (by norm_num) 0 = 0 := map_zero _
  have h0_emb2 : quadEmb₂ 5 (by norm_num) 0 = 0 := map_zero _
  fin_cases i
  · change Matrix.SpecialLinearGroup.map
        ((quadEmbPair 5 (by norm_num) 0).comp (algebraMap (𝓞 (QuadField 5)) (QuadField 5)))
        eqMatLeft • eqPointLeft 0 = eqPointLeft 0
    refine upperHalfPlane_smul_eq_self_of_quad ?_ ?_ ?_
    · change quadEmbPair 5 (by norm_num) 0 (-1 : QuadField 5) ≠ 0
      rw [map_neg, map_one]; norm_num
    · change Real.goldenRatio⁻¹ / 2 =
        (quadEmbPair 5 (by norm_num) 0 (0 : QuadField 5) -
         quadEmbPair 5 (by norm_num) 0
          ((fundUnitInt (d := 5) (by norm_num) squarefree_five)⁻¹ :
            (𝓞 (QuadField 5))ˣ)) /
        (2 * quadEmbPair 5 (by norm_num) 0 (-1 : QuadField 5))
      rw [quadEmbPair_zero, ← RingOfIntegers.coe_eq_algebraMap, NumberField.Units.coe_coe,
        quadEmb₁_inv_fundUnitInt_five, map_neg, h1_emb1, h0_emb1]
      ring
    · rw [Matrix.trace_fin_two]
      change (√(1 + Real.goldenRatio ^ 2) / 2) ^ 2 =
        (4 - (quadEmbPair 5 (by norm_num) 0 (0 : QuadField 5) +
         quadEmbPair 5 (by norm_num) 0
          ((fundUnitInt (d := 5) (by norm_num) squarefree_five)⁻¹ :
            (𝓞 (QuadField 5))ˣ)) ^ 2) /
        (4 * (quadEmbPair 5 (by norm_num) 0 (-1 : QuadField 5)) ^ 2)
      rw [quadEmbPair_zero, ← RingOfIntegers.coe_eq_algebraMap, NumberField.Units.coe_coe,
        quadEmb₁_inv_fundUnitInt_five, map_neg, h1_emb1, h0_emb1, div_pow,
        Real.sq_sqrt (by positivity), hφ_inv, hφ_def]
      linear_combination (1 / 8 : ℝ) * h5_sq
  · change Matrix.SpecialLinearGroup.map
        ((quadEmbPair 5 (by norm_num) 1).comp (algebraMap (𝓞 (QuadField 5)) (QuadField 5)))
        eqMatLeft • eqPointLeft 1 = eqPointLeft 1
    refine upperHalfPlane_smul_eq_self_of_quad ?_ ?_ ?_
    · change quadEmbPair 5 (by norm_num) 1 (-1 : QuadField 5) ≠ 0
      rw [map_neg, map_one]; norm_num
    · change -Real.goldenRatio / 2 =
        (quadEmbPair 5 (by norm_num) 1 (0 : QuadField 5) -
         quadEmbPair 5 (by norm_num) 1
          ((fundUnitInt (d := 5) (by norm_num) squarefree_five)⁻¹ :
            (𝓞 (QuadField 5))ˣ)) /
        (2 * quadEmbPair 5 (by norm_num) 1 (-1 : QuadField 5))
      rw [quadEmbPair_one, ← RingOfIntegers.coe_eq_algebraMap, NumberField.Units.coe_coe,
        quadEmb₂_inv_fundUnitInt_five, map_neg, h1_emb2, h0_emb2]
      ring
    · rw [Matrix.trace_fin_two]
      change (√(1 + Real.goldenRatio⁻¹ ^ 2) / 2) ^ 2 =
        (4 - (quadEmbPair 5 (by norm_num) 1 (0 : QuadField 5) +
         quadEmbPair 5 (by norm_num) 1
          ((fundUnitInt (d := 5) (by norm_num) squarefree_five)⁻¹ :
            (𝓞 (QuadField 5))ˣ)) ^ 2) /
        (4 * (quadEmbPair 5 (by norm_num) 1 (-1 : QuadField 5)) ^ 2)
      rw [quadEmbPair_one, ← RingOfIntegers.coe_eq_algebraMap, NumberField.Units.coe_coe,
        quadEmb₂_inv_fundUnitInt_five, map_neg, h1_emb2, h0_emb2, div_pow,
        Real.sq_sqrt (by positivity), hφ_inv, hφ_def]
      linear_combination (1 / 8 : ℝ) * h5_sq

/-! ### Orbit reduction of equality points and reverse trace-to-height proof -/

private theorem sl2R_eq_or_eq_neg_of_mk_eq {A B : SL(2, ℝ)}
    (h : (↑A : PSL(2, ℝ)) = (↑B : PSL(2, ℝ))) : A = B ∨ A = -B := by
  rcases Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp (QuotientGroup.eq.mp h)
    with h1 | h1
  · exact Or.inl (eq_of_inv_mul_eq_one h1)
  · right; have hB : B = -A := calc
      B = A * (A⁻¹ * B) := (mul_inv_cancel_left A B).symm
      _ = A * (-1) := by rw [h1]
      _ = -A := by simp
    exact neg_eq_iff_eq_neg.mp hB.symm

private lemma exists_pslTransInt_eq_eqPointRight {z : Fin 2 → ℍ}
    (hz : z ∈ gotzkyF 5) (heq : pointHeight z = √5 / 4) (hrat : imRatio z = Real.goldenRatio) :
    ∃ n m : ℤ, pslTransInt 5 n m • z = eqPointRight := by
  have hφ_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hφ_sq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  have hφ_inv : Real.goldenRatio⁻¹ = Real.goldenRatio - 1 := by
    rw [Real.inv_goldenRatio, Real.goldenConj]; ring
  have h5_pos : (0 : ℝ) < √5 := Real.sqrt_pos.mpr (by norm_num)
  have h5_sq : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hφ_def : Real.goldenRatio = (1 + √5) / 2 := rfl
  have h1lt5 : (1 : ℝ) < √5 := by
    linarith [show (2 : ℝ) < √5 from Real.lt_sqrt_of_sq_lt (by norm_num)]
  have hy0_sq : (z 0).im ^ 2 = (1 + Real.goldenRatio⁻¹ ^ 2) / 4 := by
    have h1 : (z 1).im = Real.goldenRatio * (z 0).im := (div_eq_iff (z 0).im_ne_zero).mp hrat
    have h2 : (z 0).im * (z 1).im = √5 / 4 := heq
    rw [h1] at h2
    have hmul : (z 0).im ^ 2 * Real.goldenRatio = √5 / 4 := by linear_combination h2
    have hmul' : (z 0).im ^ 2 = (√5 / 4) * Real.goldenRatio⁻¹ := calc
      (z 0).im ^ 2 = (z 0).im ^ 2 * Real.goldenRatio * Real.goldenRatio⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ hφ_pos.ne', mul_one]
      _ = (√5 / 4) * Real.goldenRatio⁻¹ := by rw [hmul]
    rw [hmul', hφ_inv, hφ_def]
    linear_combination (1 / 16 : ℝ) * h5_sq
  have hy1_sq : (z 1).im ^ 2 = (1 + Real.goldenRatio ^ 2) / 4 := by
    have h1 : (z 1).im = Real.goldenRatio * (z 0).im := (div_eq_iff (z 0).im_ne_zero).mp hrat
    rw [h1, mul_pow, hy0_sq]
    calc Real.goldenRatio ^ 2 * ((1 + Real.goldenRatio⁻¹ ^ 2) / 4) =
          (Real.goldenRatio ^ 2 + (Real.goldenRatio * Real.goldenRatio⁻¹) ^ 2) / 4 := by ring
      _ = (Real.goldenRatio ^ 2 + 1) / 4 := by rw [mul_inv_cancel₀ hφ_pos.ne', one_pow]
      _ = (1 + Real.goldenRatio ^ 2) / 4 := by ring
  have hy0 : (z 0).im = √(1 + Real.goldenRatio⁻¹ ^ 2) / 2 := by
    have h := congrArg Real.sqrt hy0_sq
    rw [Real.sqrt_sq (z 0).im_pos.le, Real.sqrt_div (by positivity),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
    exact h
  have hy1 : (z 1).im = √(1 + Real.goldenRatio ^ 2) / 2 := by
    have h := congrArg Real.sqrt hy1_sq
    rw [Real.sqrt_sq (z 1).im_pos.le, Real.sqrt_div (by positivity),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
    exact h
  set a := 1 / √5
  obtain ⟨p, q, hpq⟩ := exists_pslTransInt_mem_gotzkyParallelogram (d := 5) (by norm_num) a z
  rcases hpq with ⟨_, _, hpar⟩
  have hdisc5 : fieldDiscrReal 5 = 5 := by simp [fieldDiscrReal_def]
  rw [hdisc5] at hpar
  set w := pslTransInt 5 p q • z
  have hw0 : (w 0).im = (z 0).im := im_pslTransInt_smul 5 p q z 0
  have hw1 : (w 1).im = (z 1).im := im_pslTransInt_smul 5 p q z 1
  have hb_gt : (54 / 100 : ℝ) < (w 0).im * (w 1).im := by
    rw [hw0, hw1]; change 54 / 100 < pointHeight z; rw [heq]
    linarith [show (223 / 100 : ℝ) < √5 from Real.lt_sqrt_of_sq_lt (by norm_num)]
  have hb_half : (1 / 2 : ℝ) ≤ (w 0).im * (w 1).im := by linarith [hb_gt]
  have hnorm1 : 1 ≤ prodNormSq w := by
    have hmin := (isTranslationMinimal_iff_prodNormSq 5 z).mp
      (gotzkyS_subset_isTranslationMinimal 5 z hz.2) p q
    exact ((mem_domainT_iff_prodNormSq z).mp hz.1.2).trans hmin
  have hnorm_le : normSqFunc (w 0).im (w 1).im (w 0).re (w 1).re ≤ 1 := by
    have ha_mem : a ∈ Ioo (-1 : ℝ) 1 := by
      dsimp [a]; constructor
      · linarith [div_pos zero_lt_one h5_pos]
      · exact (div_lt_one h5_pos).mpr h1lt5
    have hH : 0 ≤ auxH a ((w 1).im / (w 0).im) := by
      rw [hw0, hw1]
      change 0 ≤ auxH a (imRatio z)
      rw [hrat]
      exact (rightParamA_mem_Ioo_and_auxH_nonneg ⟨Real.one_lt_goldenRatio.le, le_rfl⟩
        nine_tenths_div_sqrt_five_mem_Icc).2 |> fun h ↦ by simpa [a] using h
    have hg : ∃ x₀ ∈ ({(√5 * (1 + a) - 2) / 4, (√5 * (1 + a) + 2) / 4} : Set ℝ),
        ∀ x ∈ Icc ((√5 * (1 + a) - 2) / 4) ((√5 * (1 + a) + 2) / 4),
          edgeFuncG (w 0).im (w 1).im 5 x ≤ edgeFuncG (w 0).im (w 1).im 5 x₀ := by
      obtain ⟨x₀, hx₀, h1, _⟩ := edgeFuncG_max_at_endpoint a (w 0).im_pos (w 1).im_pos hb_gt
      exact ⟨x₀, hx₀, h1⟩
    have hh : ∃ x₀ ∈ ({(-√5 * (1 + a) - 2) / 4, (√5 * (1 + a) - 2) / 4} : Set ℝ),
        ∀ x ∈ Icc ((-√5 * (1 + a) - 2) / 4) ((√5 * (1 + a) - 2) / 4),
          edgeFuncH (w 0).im (w 1).im a x ≤ edgeFuncH (w 0).im (w 1).im a x₀ := by
      obtain ⟨x₀, hx₀, h1, _⟩ :=
        edgeFuncH_max_at_endpoint (w 0).im_pos (w 1).im_pos hb_gt ha_mem hH
      exact ⟨x₀, hx₀, h1⟩
    have hmax := parallelogram_max_le_vertices (w 0).im_pos (w 1).im_pos (by norm_num) ha_mem
      hg hh hpar
    have hprod_w : (w 0).im * (w 1).im = √5 / 4 := by
      rw [hw0, hw1]; exact heq
    have hrat_w : (w 1).im / (w 0).im = Real.goldenRatio := by
      rw [hw0, hw1]; exact hrat
    have hdelta : 0 ≤ vertexDelta a ((w 0).im * (w 1).im) ((w 1).im / (w 0).im) := by
      have hd := vertexDelta_right_nonneg hb_half ⟨Real.one_lt_goldenRatio.le, le_rfl⟩
      simpa [a, hprod_w, hrat_w] using hd
    have hle_v : shiftedG 5 ((w 0).im * (w 1).im) ((w 1).im / (w 0).im) ((a * √5 - 2) / 4) ≤
        shiftedG 5 ((w 0).im * (w 1).im) ((w 1).im / (w 0).im) ((a * √5 + 2) / 4) := by
      rw [vertexDelta_def, vertexG₁_def, vertexG₂_def] at hdelta; linarith
    rw [max_eq_left hle_v, hprod_w, hrat_w] at hmax
    have hval1 : shiftedG 5 (√5 / 4) Real.goldenRatio ((a * √5 + 2) / 4) = 11 / 16 := by
      have hr := rightEndpointG₁_goldenRatio (9 / 10) (√5 / 4)
      rw [rightEndpointG₁_def] at hr
      have ha_eq : a * √5 + 2 = (9 / 10 : ℝ) * (Real.goldenRatio - Real.goldenRatio) + 3 := by
        dsimp [a]; field_simp; ring
      rw [shiftedG_def, ha_eq]
      linarith
    have hb2 : (w 0).im ^ 2 * (w 1).im ^ 2 = 5 / 16 := by
      calc (w 0).im ^ 2 * (w 1).im ^ 2 = ((w 0).im * (w 1).im) ^ 2 := by ring
        _ = (√5 / 4) ^ 2 := by rw [hprod_w]
        _ = 5 / 16 := by rw [div_pow, h5_sq]; norm_num
    linarith
  rw [prodNormSq_eq_re_im] at hnorm1
  have hnorm_eq : normSqFunc (w 0).im (w 1).im (w 0).re (w 1).re - (w 0).im ^ 2 * (w 1).im ^ 2 =
      max (shiftedG 5 ((w 0).im * (w 1).im) ((w 1).im / (w 0).im) ((a * √5 + 2) / 4))
        (shiftedG 5 ((w 0).im * (w 1).im) ((w 1).im / (w 0).im) ((a * √5 - 2) / 4)) := by
    have hprod_w : (w 0).im * (w 1).im = √5 / 4 := by rw [hw0, hw1]; exact heq
    have hrat_w : (w 1).im / (w 0).im = Real.goldenRatio := by rw [hw0, hw1]; exact hrat
    have hdelta : 0 ≤ vertexDelta a ((w 0).im * (w 1).im) ((w 1).im / (w 0).im) := by
      have hd := vertexDelta_right_nonneg hb_half ⟨Real.one_lt_goldenRatio.le, le_rfl⟩
      simpa [a, hprod_w, hrat_w] using hd
    have hle_v : shiftedG 5 ((w 0).im * (w 1).im) ((w 1).im / (w 0).im) ((a * √5 - 2) / 4) ≤
        shiftedG 5 ((w 0).im * (w 1).im) ((w 1).im / (w 0).im) ((a * √5 + 2) / 4) := by
      rw [vertexDelta_def, vertexG₁_def, vertexG₂_def] at hdelta; linarith
    rw [max_eq_left hle_v, hprod_w, hrat_w]
    have hval1 : shiftedG 5 (√5 / 4) Real.goldenRatio ((a * √5 + 2) / 4) = 11 / 16 := by
      have hr := rightEndpointG₁_goldenRatio (9 / 10) (√5 / 4)
      rw [rightEndpointG₁_def] at hr
      have ha_eq : a * √5 + 2 = (9 / 10 : ℝ) * (Real.goldenRatio - Real.goldenRatio) + 3 := by
        dsimp [a]; field_simp; ring
      rw [shiftedG_def, ha_eq]
      linarith
    rw [hval1]
    rw [normSqFunc_def] at ⊢ hnorm_le
    have hb2 : (w 0).im ^ 2 * (w 1).im ^ 2 = 5 / 16 := by
      calc (w 0).im ^ 2 * (w 1).im ^ 2 = ((w 0).im * (w 1).im) ^ 2 := by ring
        _ = (√5 / 4) ^ 2 := by rw [hprod_w]
        _ = 5 / 16 := by rw [div_pow, h5_sq]; norm_num
    linarith
  have ha_mem : a ∈ Ioo (-1 : ℝ) 1 := by
    dsimp [a]; constructor
    · linarith [div_pos zero_lt_one h5_pos]
    · exact (div_lt_one h5_pos).mpr h1lt5
  have hH : 0 ≤ auxH a ((w 1).im / (w 0).im) := by
    rw [hw0, hw1]
    change 0 ≤ auxH a (imRatio z)
    rw [hrat]
    exact (rightParamA_mem_Ioo_and_auxH_nonneg ⟨Real.one_lt_goldenRatio.le, le_rfl⟩
      nine_tenths_div_sqrt_five_mem_Icc).2 |> fun h ↦ by simpa [a] using h
  have hver := eq_vertex_of_normSqFunc_eq_vertexMax (w 0).im_pos (w 1).im_pos hb_gt
    ha_mem hH hpar hnorm_eq
  have ha_mul : √5 * (1 + a) = 1 + √5 := by dsimp [a]; field_simp; ring
  have hv1_x : (√5 * (1 + a) - 2) / 4 - √5 / 2 = -Real.goldenRatio / 2 := by
    rw [ha_mul, hφ_def]; ring
  have hv1_y : (√5 * (1 + a) - 2) / 4 = Real.goldenRatio⁻¹ / 2 := by
    rw [ha_mul, hφ_inv, hφ_def]; ring
  have hv2_x : (√5 * (1 + a) + 2) / 4 - √5 / 2 = Real.goldenRatio⁻¹ ^ 2 / 2 := by
    rw [ha_mul, hφ_inv, hφ_def]; linear_combination -(1 / 8 : ℝ) * h5_sq
  have hv2_y : (√5 * (1 + a) + 2) / 4 = Real.goldenRatio ^ 2 / 2 := by
    rw [ha_mul, hφ_sq, hφ_def]; ring
  have finish_shift : ∀ (dn dm : ℤ),
      (w 0).re + (dn : ℝ) + (dm : ℝ) * alphaReal 5 = Real.goldenRatio⁻¹ ^ 2 / 2 →
      (w 1).re + (dn : ℝ) + (dm : ℝ) * alphaConjReal 5 = Real.goldenRatio ^ 2 / 2 →
      ∃ n m : ℤ, pslTransInt 5 n m • z = eqPointRight := by
    intro dn dm hre0 hre1
    refine ⟨dn + p, dm + q, ?_⟩
    rw [pslTransInt_add, mul_smul]
    change pslTransInt 5 dn dm • w = eqPointRight
    ext i
    fin_cases i
    · change ((pslTransInt 5 dn dm • w) 0 : ℂ) = (eqPointRight 0 : ℂ)
      refine Complex.ext ?_ ?_
      · change ((pslTransInt 5 dn dm • w) 0).re = (eqPointRight 0).re
        rw [re_pslTransInt_smul_zero]
        dsimp [eqPointRight]
        exact hre0
      · change ((pslTransInt 5 dn dm • w) 0).im = (eqPointRight 0).im
        rw [im_pslTransInt_smul]
        dsimp [eqPointRight]
        exact hw0.trans hy0
    · change ((pslTransInt 5 dn dm • w) 1 : ℂ) = (eqPointRight 1 : ℂ)
      refine Complex.ext ?_ ?_
      · change ((pslTransInt 5 dn dm • w) 1).re = (eqPointRight 1).re
        rw [re_pslTransInt_smul_one]
        dsimp [eqPointRight]
        exact hre1
      · change ((pslTransInt 5 dn dm • w) 1).im = (eqPointRight 1).im
        rw [im_pslTransInt_smul]
        dsimp [eqPointRight]
        exact hw1.trans hy1
  have hφ_conj : Real.goldenConj = 1 - Real.goldenRatio := by
    rw [Real.goldenConj, hφ_def]; ring
  rcases hver with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
  · rw [hv1_x] at hx1; rw [hv1_y] at hx2
    refine finish_shift 1 0 ?_ ?_
    · rw [hx1, hφ_inv]; simp only [Int.cast_one, Int.cast_zero, zero_mul, add_zero]
      linear_combination -(1 / 2 : ℝ) * hφ_sq
    · rw [hx2, hφ_inv]; simp only [Int.cast_one, Int.cast_zero, zero_mul, add_zero]
      linear_combination -(1 / 2 : ℝ) * hφ_sq
  · rw [hv2_x] at hx1; rw [hv2_y] at hx2
    exact finish_shift 0 0 (by simpa using hx1) (by simpa using hx2)
  · rw [hv1_x] at hx1; rw [hv1_y] at hx2
    refine finish_shift 1 (-1) ?_ ?_
    · rw [hx1, alphaReal_five, hφ_inv]; simp only [Int.cast_one, Int.cast_neg, neg_one_mul]
      linear_combination -(1 / 2 : ℝ) * hφ_sq
    · rw [hx2, alphaConjReal_five, hφ_conj, hφ_inv]
      simp only [Int.cast_one, Int.cast_neg, neg_one_mul]
      linear_combination -(1 / 2 : ℝ) * hφ_sq
  · rw [hv2_x] at hx1; rw [hv2_y] at hx2
    refine finish_shift 2 (-1) ?_ ?_
    · rw [hx1, alphaReal_five, hφ_inv]; simp only [Int.cast_ofNat, Int.cast_neg]
      linear_combination -hφ_sq
    · rw [hx2, alphaConjReal_five, hφ_conj]; simp only [Int.cast_ofNat, Int.cast_neg]
      linear_combination -hφ_sq

private lemma exists_pslTransInt_eq_eqPointLeft {z : Fin 2 → ℍ}
    (hz : z ∈ gotzkyF 5) (heq : pointHeight z = √5 / 4) (hrat : imRatio z = Real.goldenRatio⁻¹) :
    ∃ n m : ℤ, pslTransInt 5 n m • z = eqPointLeft := by
  have hφ_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hφ_sq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  have hφ_inv : Real.goldenRatio⁻¹ = Real.goldenRatio - 1 := by
    rw [Real.inv_goldenRatio, Real.goldenConj]; ring
  have h5_pos : (0 : ℝ) < √5 := Real.sqrt_pos.mpr (by norm_num)
  have h5_sq : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hφ_def : Real.goldenRatio = (1 + √5) / 2 := rfl
  have h1lt5 : (1 : ℝ) < √5 := by
    linarith [show (2 : ℝ) < √5 from Real.lt_sqrt_of_sq_lt (by norm_num)]
  have hy0_sq : (z 0).im ^ 2 = (1 + Real.goldenRatio ^ 2) / 4 := by
    have h1 : (z 1).im = Real.goldenRatio⁻¹ * (z 0).im := (div_eq_iff (z 0).im_ne_zero).mp hrat
    have h2 : (z 0).im * (z 1).im = √5 / 4 := heq
    rw [h1] at h2
    have hmul : (z 0).im ^ 2 * Real.goldenRatio⁻¹ = √5 / 4 := by linear_combination h2
    have hmul' : (z 0).im ^ 2 = (√5 / 4) * Real.goldenRatio := by
      calc (z 0).im ^ 2 = (z 0).im ^ 2 * Real.goldenRatio⁻¹ * Real.goldenRatio := by
            rw [mul_assoc, inv_mul_cancel₀ hφ_pos.ne', mul_one]
        _ = (√5 / 4) * Real.goldenRatio := by rw [hmul]
    rw [hmul', hφ_sq, hφ_def]
    linear_combination (1 / 8 : ℝ) * h5_sq
  have hy1_sq : (z 1).im ^ 2 = (1 + Real.goldenRatio⁻¹ ^ 2) / 4 := by
    have h1 : (z 1).im = Real.goldenRatio⁻¹ * (z 0).im := (div_eq_iff (z 0).im_ne_zero).mp hrat
    rw [h1, mul_pow, hy0_sq]
    calc Real.goldenRatio⁻¹ ^ 2 * ((1 + Real.goldenRatio ^ 2) / 4) =
          ((Real.goldenRatio⁻¹ * Real.goldenRatio) ^ 2 + Real.goldenRatio⁻¹ ^ 2) / 4 := by ring
      _ = (1 + Real.goldenRatio⁻¹ ^ 2) / 4 := by rw [inv_mul_cancel₀ hφ_pos.ne', one_pow]
  have hy0 : (z 0).im = √(1 + Real.goldenRatio ^ 2) / 2 := by
    have h := congrArg Real.sqrt hy0_sq
    rw [Real.sqrt_sq (z 0).im_pos.le, Real.sqrt_div (by positivity),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
    exact h
  have hy1 : (z 1).im = √(1 + Real.goldenRatio⁻¹ ^ 2) / 2 := by
    have h := congrArg Real.sqrt hy1_sq
    rw [Real.sqrt_sq (z 1).im_pos.le, Real.sqrt_div (by positivity),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
    exact h
  set a := -1 / √5
  have ha_sub : Real.goldenRatio⁻¹ - Real.goldenRatio⁻¹ - 1 / √5 = a := by dsimp [a]; ring
  obtain ⟨p, q, hpq⟩ := exists_pslTransInt_mem_gotzkyParallelogram (d := 5) (by norm_num) a z
  rcases hpq with ⟨_, _, hpar⟩
  have hdisc5 : fieldDiscrReal 5 = 5 := by simp [fieldDiscrReal_def]
  rw [hdisc5] at hpar
  set w := pslTransInt 5 p q • z
  have hw0 : (w 0).im = (z 0).im := im_pslTransInt_smul 5 p q z 0
  have hw1 : (w 1).im = (z 1).im := im_pslTransInt_smul 5 p q z 1
  have hb_gt : (54 / 100 : ℝ) < (w 0).im * (w 1).im := by
    rw [hw0, hw1]; change 54 / 100 < pointHeight z; rw [heq]
    linarith [show (223 / 100 : ℝ) < √5 from Real.lt_sqrt_of_sq_lt (by norm_num)]
  have hb_half : (1 / 2 : ℝ) ≤ (w 0).im * (w 1).im := by linarith [hb_gt]
  have hnorm1 : 1 ≤ prodNormSq w := by
    have hmin := (isTranslationMinimal_iff_prodNormSq 5 z).mp
      (gotzkyS_subset_isTranslationMinimal 5 z hz.2) p q
    exact ((mem_domainT_iff_prodNormSq z).mp hz.1.2).trans hmin
  have hnorm_le : normSqFunc (w 0).im (w 1).im (w 0).re (w 1).re ≤ 1 := by
    have ha_mem : a ∈ Ioo (-1 : ℝ) 1 := by
      have hinv_lt1 : 1 / √5 < 1 := (div_lt_one h5_pos).mpr h1lt5
      have hinv_pos : 0 < 1 / √5 := div_pos zero_lt_one h5_pos
      dsimp [a]; constructor <;> linarith [show (-1 : ℝ) / √5 = -(1 / √5) by ring]
    have hH : 0 ≤ auxH a ((w 1).im / (w 0).im) := by
      rw [hw0, hw1]
      change 0 ≤ auxH a (imRatio z)
      rw [hrat]
      have hd := (leftParamA_mem_Ioo_and_auxH_nonneg
        ⟨le_rfl, (inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio).le⟩).2
      rw [ha_sub] at hd
      exact hd
    have hg : ∃ x₀ ∈ ({(√5 * (1 + a) - 2) / 4, (√5 * (1 + a) + 2) / 4} : Set ℝ),
        ∀ x ∈ Icc ((√5 * (1 + a) - 2) / 4) ((√5 * (1 + a) + 2) / 4),
          edgeFuncG (w 0).im (w 1).im 5 x ≤ edgeFuncG (w 0).im (w 1).im 5 x₀ := by
      obtain ⟨x₀, hx₀, h1, _⟩ := edgeFuncG_max_at_endpoint a (w 0).im_pos (w 1).im_pos hb_gt
      exact ⟨x₀, hx₀, h1⟩
    have hh : ∃ x₀ ∈ ({(-√5 * (1 + a) - 2) / 4, (√5 * (1 + a) - 2) / 4} : Set ℝ),
        ∀ x ∈ Icc ((-√5 * (1 + a) - 2) / 4) ((√5 * (1 + a) - 2) / 4),
          edgeFuncH (w 0).im (w 1).im a x ≤ edgeFuncH (w 0).im (w 1).im a x₀ := by
      obtain ⟨x₀, hx₀, h1, _⟩ :=
        edgeFuncH_max_at_endpoint (w 0).im_pos (w 1).im_pos hb_gt ha_mem hH
      exact ⟨x₀, hx₀, h1⟩
    have hmax := parallelogram_max_le_vertices (w 0).im_pos (w 1).im_pos (by norm_num) ha_mem
      hg hh hpar
    have hprod_w : (w 0).im * (w 1).im = √5 / 4 := by rw [hw0, hw1]; exact heq
    have hrat_w : (w 1).im / (w 0).im = Real.goldenRatio⁻¹ := by rw [hw0, hw1]; exact hrat
    have hdelta : vertexDelta a ((w 0).im * (w 1).im) ((w 1).im / (w 0).im) ≤ 0 := by
      have hd := vertexDelta_left_nonpos hb_half
        ⟨le_rfl, (inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio).le⟩
      rw [ha_sub, ← hrat_w] at hd
      exact hd
    have hle_v : shiftedG 5 ((w 0).im * (w 1).im) ((w 1).im / (w 0).im) ((a * √5 + 2) / 4) ≤
        shiftedG 5 ((w 0).im * (w 1).im) ((w 1).im / (w 0).im) ((a * √5 - 2) / 4) := by
      rw [vertexDelta_def, vertexG₁_def, vertexG₂_def] at hdelta; linarith
    rw [max_eq_right hle_v, hprod_w, hrat_w] at hmax
    have hval2 : shiftedG 5 (√5 / 4) Real.goldenRatio⁻¹ ((a * √5 - 2) / 4) = 11 / 16 := by
      have hl := leftEndpointG₂_inv_goldenRatio (√5 / 4)
      rw [leftEndpointG₂_def] at hl
      have ha_eq : a * √5 - 2 = √5 * (Real.goldenRatio⁻¹ - Real.goldenRatio⁻¹) - 3 := by
        dsimp [a]; field_simp; ring
      rw [shiftedG_def, ha_eq]
      linarith
    have hb2 : (w 0).im ^ 2 * (w 1).im ^ 2 = 5 / 16 := by
      calc (w 0).im ^ 2 * (w 1).im ^ 2 = ((w 0).im * (w 1).im) ^ 2 := by ring
        _ = (√5 / 4) ^ 2 := by rw [hprod_w]
        _ = 5 / 16 := by rw [div_pow, h5_sq]; norm_num
    linarith
  rw [prodNormSq_eq_re_im] at hnorm1
  have hnorm_eq : normSqFunc (w 0).im (w 1).im (w 0).re (w 1).re - (w 0).im ^ 2 * (w 1).im ^ 2 =
      max (shiftedG 5 ((w 0).im * (w 1).im) ((w 1).im / (w 0).im) ((a * √5 + 2) / 4))
        (shiftedG 5 ((w 0).im * (w 1).im) ((w 1).im / (w 0).im) ((a * √5 - 2) / 4)) := by
    have hprod_w : (w 0).im * (w 1).im = √5 / 4 := by rw [hw0, hw1]; exact heq
    have hrat_w : (w 1).im / (w 0).im = Real.goldenRatio⁻¹ := by rw [hw0, hw1]; exact hrat
    have hdelta : vertexDelta a ((w 0).im * (w 1).im) ((w 1).im / (w 0).im) ≤ 0 := by
      have hd := vertexDelta_left_nonpos hb_half
        ⟨le_rfl, (inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio).le⟩
      rw [ha_sub, ← hrat_w] at hd
      exact hd
    have hle_v : shiftedG 5 ((w 0).im * (w 1).im) ((w 1).im / (w 0).im) ((a * √5 + 2) / 4) ≤
        shiftedG 5 ((w 0).im * (w 1).im) ((w 1).im / (w 0).im) ((a * √5 - 2) / 4) := by
      rw [vertexDelta_def, vertexG₁_def, vertexG₂_def] at hdelta; linarith
    rw [max_eq_right hle_v, hprod_w, hrat_w]
    have hval2 : shiftedG 5 (√5 / 4) Real.goldenRatio⁻¹ ((a * √5 - 2) / 4) = 11 / 16 := by
      have hl := leftEndpointG₂_inv_goldenRatio (√5 / 4)
      rw [leftEndpointG₂_def] at hl
      have ha_eq : a * √5 - 2 = √5 * (Real.goldenRatio⁻¹ - Real.goldenRatio⁻¹) - 3 := by
        dsimp [a]; field_simp; ring
      rw [shiftedG_def, ha_eq]
      linarith
    rw [hval2]
    rw [normSqFunc_def] at ⊢ hnorm_le
    have hb2 : (w 0).im ^ 2 * (w 1).im ^ 2 = 5 / 16 := by
      calc (w 0).im ^ 2 * (w 1).im ^ 2 = ((w 0).im * (w 1).im) ^ 2 := by ring
        _ = (√5 / 4) ^ 2 := by rw [hprod_w]
        _ = 5 / 16 := by rw [div_pow, h5_sq]; norm_num
    linarith
  have ha_mem : a ∈ Ioo (-1 : ℝ) 1 := by
    have hinv_lt1 : 1 / √5 < 1 := (div_lt_one h5_pos).mpr h1lt5
    have hinv_pos : 0 < 1 / √5 := div_pos zero_lt_one h5_pos
    dsimp [a]; constructor <;> linarith [show (-1 : ℝ) / √5 = -(1 / √5) by ring]
  have hH : 0 ≤ auxH a ((w 1).im / (w 0).im) := by
    rw [hw0, hw1]
    change 0 ≤ auxH a (imRatio z)
    rw [hrat]
    have hd := (leftParamA_mem_Ioo_and_auxH_nonneg
      ⟨le_rfl, (inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio).le⟩).2
    rw [ha_sub] at hd
    exact hd
  have hver := eq_vertex_of_normSqFunc_eq_vertexMax (w 0).im_pos (w 1).im_pos hb_gt
    ha_mem hH hpar hnorm_eq
  have ha_mul : √5 * (1 + a) = √5 - 1 := by dsimp [a]; field_simp; ring
  have hw1_x : (√5 * (1 + a) - 2) / 4 - √5 / 2 = -Real.goldenRatio ^ 2 / 2 := by
    rw [ha_mul, hφ_sq, hφ_def]; ring
  have hw1_y : (√5 * (1 + a) - 2) / 4 = -Real.goldenRatio⁻¹ ^ 2 / 2 := by
    rw [ha_mul, hφ_inv, hφ_def]; linear_combination (1 / 8 : ℝ) * h5_sq
  have hw2_x : (√5 * (1 + a) + 2) / 4 - √5 / 2 = -Real.goldenRatio⁻¹ / 2 := by
    rw [ha_mul, hφ_inv, hφ_def]; ring
  have hw2_y : (√5 * (1 + a) + 2) / 4 = Real.goldenRatio / 2 := by
    rw [ha_mul, hφ_def]; ring
  have finish_shift : ∀ (dn dm : ℤ),
      (w 0).re + (dn : ℝ) + (dm : ℝ) * alphaReal 5 = Real.goldenRatio⁻¹ / 2 →
      (w 1).re + (dn : ℝ) + (dm : ℝ) * alphaConjReal 5 = -Real.goldenRatio / 2 →
      ∃ n m : ℤ, pslTransInt 5 n m • z = eqPointLeft := by
    intro dn dm hre0 hre1
    refine ⟨dn + p, dm + q, ?_⟩
    rw [pslTransInt_add, mul_smul]
    change pslTransInt 5 dn dm • w = eqPointLeft
    ext i
    fin_cases i
    · change ((pslTransInt 5 dn dm • w) 0 : ℂ) = (eqPointLeft 0 : ℂ)
      refine Complex.ext ?_ ?_
      · change ((pslTransInt 5 dn dm • w) 0).re = (eqPointLeft 0).re
        rw [re_pslTransInt_smul_zero]
        dsimp [eqPointLeft]
        exact hre0
      · change ((pslTransInt 5 dn dm • w) 0).im = (eqPointLeft 0).im
        rw [im_pslTransInt_smul]
        dsimp [eqPointLeft]
        exact hw0.trans hy0
    · change ((pslTransInt 5 dn dm • w) 1 : ℂ) = (eqPointLeft 1 : ℂ)
      refine Complex.ext ?_ ?_
      · change ((pslTransInt 5 dn dm • w) 1).re = (eqPointLeft 1).re
        rw [re_pslTransInt_smul_one]
        dsimp [eqPointLeft]
        exact hre1
      · change ((pslTransInt 5 dn dm • w) 1).im = (eqPointLeft 1).im
        rw [im_pslTransInt_smul]
        dsimp [eqPointLeft]
        exact hw1.trans hy1
  have hφ_conj : Real.goldenConj = 1 - Real.goldenRatio := by
    rw [Real.goldenConj, hφ_def]; ring
  rcases hver with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
  · rw [hw1_x] at hx1; rw [hw1_y] at hx2
    refine finish_shift 0 1 ?_ ?_
    · rw [hx1, alphaReal_five, hφ_inv]; simp only [Int.cast_zero, Int.cast_one, one_mul]
      linear_combination -(1 / 2 : ℝ) * hφ_sq
    · rw [hx2, alphaConjReal_five, hφ_conj, hφ_inv]
      simp only [Int.cast_zero, Int.cast_one, one_mul]
      linear_combination -(1 / 2 : ℝ) * hφ_sq
  · rw [hw2_x] at hx1; rw [hw2_y] at hx2
    refine finish_shift (-1) 1 ?_ ?_
    · rw [hx1, alphaReal_five, hφ_inv]; simp only [Int.cast_neg, Int.cast_one]; ring
    · rw [hx2, alphaConjReal_five, hφ_conj]; simp only [Int.cast_neg, Int.cast_one]; ring
  · rw [hw1_x] at hx1; rw [hw1_y] at hx2
    refine finish_shift (-1) 0 ?_ ?_
    · rw [hx1, hφ_inv]; simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, zero_mul, add_zero]
      linear_combination (1 / 2 : ℝ) * hφ_sq
    · rw [hx2, hφ_inv]; simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, zero_mul, add_zero]
      linear_combination (1 / 2 : ℝ) * hφ_sq
  · rw [hw2_x] at hx1; rw [hw2_y] at hx2
    exact finish_shift 0 0 (by rw [hx1]; simp; ring) (by rw [hx2]; simp; ring)

private lemma pointHeight_eq_of_fixed_by_trace_unit {z : Fin 2 → ℍ} (hz : z ∈ gotzkyF 5)
    {γ : Fin 2 → PSL(2, ℝ)} {M : SL(2, 𝓞 (QuadField 5))}
    (hγ : hilbertEmbed (quadEmbPair 5 (by norm_num)) (↑M : PSL(2, 𝓞 (QuadField 5))) = γ)
    (hell : IsTotallyElliptic γ) (hfix : γ • z = z)
    (htr : M.1.trace = (fundUnitInt (d := 5) (by norm_num) squarefree_five : 𝓞 (QuadField 5)) ∨
      M.1.trace = ((fundUnitInt (d := 5) (by norm_num) squarefree_five)⁻¹ : (𝓞 (QuadField 5))ˣ)) :
    pointHeight z = √5 / 4 := by
  have hge : √5 / 4 ≤ pointHeight z := gotzkyF5_height_ge hz
  let emb := quadEmbPair 5 (by norm_num)
  let φ₀ := (emb 0).comp (algebraMap (𝓞 (QuadField 5)) (QuadField 5))
  let φ₁ := (emb 1).comp (algebraMap (𝓞 (QuadField 5)) (QuadField 5))
  let A₀ : SL(2, ℝ) := Matrix.SpecialLinearGroup.map φ₀ M
  let A₁ : SL(2, ℝ) := Matrix.SpecialLinearGroup.map φ₁ M
  have hA₀_fix : A₀ • (z 0) = z 0 := by
    have h0 := congrArg (fun w : Fin 2 → ℍ ↦ w 0) hfix
    rw [← hγ, hilbertEmbed_mk_smul_apply] at h0
    exact h0
  have hA₁_fix : A₁ • (z 1) = z 1 := by
    have h1 := congrArg (fun w : Fin 2 → ℍ ↦ w 1) hfix
    rw [← hγ, hilbertEmbed_mk_smul_apply] at h1
    exact h1
  have htr_abs : ∀ (A : SL(2, ℝ)) (i : Fin 2), (↑A : PSL(2, ℝ)) = γ i → |A.1.trace| < 2 :=
    fun A i hA ↦ (isTotallyElliptic_iff_forall_rep γ).mp hell i A hA
  have htr₀_lt : |A₀.1.trace| < 2 := htr_abs A₀ 0 (by rw [← hγ, hilbertEmbed_apply, pslMap_mk])
  have htr₁_lt : |A₁.1.trace| < 2 := htr_abs A₁ 1 (by rw [← hγ, hilbertEmbed_apply, pslMap_mk])
  have fixed_im_sq : ∀ (A : SL(2, ℝ)) (τ : ℍ), A • τ = τ → |A.1.trace| < 2 →
      A 1 0 ≠ 0 ∧ τ.im ^ 2 * (4 * A 1 0 ^ 2) = 4 - A.1.trace ^ 2 := by
    intro A τ hA hlt2
    have htrA : A.1.trace = A 0 0 + A 1 1 := Matrix.trace_fin_two A.1
    have hdetA : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
      rw [← Matrix.det_fin_two, A.det_coe]
    have hcoe := congrArg (fun w : ℍ ↦ (w : ℂ)) hA
    rw [UpperHalfPlane.coe_specialLinearGroup_apply] at hcoe
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at hcoe
    have hden_ne : (A 1 0 : ℂ) * (τ : ℂ) + (A 1 1 : ℂ) ≠ 0 := by
      intro h0
      rw [h0, div_zero] at hcoe
      exact τ.ne_zero hcoe.symm
    rw [div_eq_iff hden_ne] at hcoe
    have hre_eq := congrArg Complex.re hcoe
    have him_eq := congrArg Complex.im hcoe
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.add_im, Complex.mul_im, add_zero] at hre_eq him_eq
    change A 0 0 * τ.re + A 0 1 =
      τ.re * (A 1 0 * τ.re + A 1 1) - τ.im * (A 1 0 * τ.im) at hre_eq
    change A 0 0 * τ.im =
      τ.re * (A 1 0 * τ.im) + τ.im * (A 1 0 * τ.re + A 1 1) at him_eq
    have hc_ne : A 1 0 ≠ 0 := by
      intro hc0
      rw [hc0] at him_eq hdetA
      simp only [zero_mul, zero_add, mul_zero, sub_zero] at him_eq hdetA
      have had : A 0 0 = A 1 1 :=
        mul_right_cancel₀ τ.im_ne_zero (him_eq.trans (mul_comm τ.im (A 1 1)))
      rw [htrA, had, ← two_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hlt2
      have ha_sq : A 1 1 ^ 2 = 1 := by
        calc A 1 1 ^ 2 = A 0 0 * A 1 1 := by rw [had, sq]
          _ = 1 := hdetA
      have hge1 : 1 ≤ |A 1 1| := by nlinarith [sq_abs (A 1 1), abs_nonneg (A 1 1)]
      linarith
    refine ⟨hc_ne, ?_⟩
    have hre_val : 2 * A 1 0 * τ.re = A 0 0 - A 1 1 := by
      have hlin : (2 * A 1 0 * τ.re - (A 0 0 - A 1 1)) * τ.im = 0 := by linear_combination -him_eq
      exact sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_right τ.im_ne_zero)
    have h1 : 4 * A 1 0 ^ 2 * τ.im ^ 2 =
        4 * A 1 0 * (A 1 0 * τ.re ^ 2 + (A 1 1 - A 0 0) * τ.re - A 0 1) := by
      linear_combination 4 * A 1 0 * hre_eq
    have h2 : 4 * A 1 0 * (A 1 0 * τ.re ^ 2 + (A 1 1 - A 0 0) * τ.re - A 0 1) =
        (2 * A 1 0 * τ.re) ^ 2 + 2 * (A 1 1 - A 0 0) * (2 * A 1 0 * τ.re) -
          4 * (A 0 1 * A 1 0) := by ring
    rw [hre_val] at h2
    rw [mul_comm (τ.im ^ 2), h1, h2, htrA]
    linear_combination 4 * hdetA
  obtain ⟨hc₀_ne, him₀⟩ := fixed_im_sq A₀ (z 0) hA₀_fix htr₀_lt
  obtain ⟨hc₁_ne, him₁⟩ := fixed_im_sq A₁ (z 1) hA₁_fix htr₁_lt
  have htr_prod : (4 - A₀.1.trace ^ 2) * (4 - A₁.1.trace ^ 2) = 5 := by
    have htr₀_eq : A₀.1.trace = φ₀ M.1.trace := by
      rw [Matrix.trace_fin_two]; simp [A₀, Matrix.trace_fin_two]
    have htr₁_eq : A₁.1.trace = φ₁ M.1.trace := by
      rw [Matrix.trace_fin_two]; simp [A₁, Matrix.trace_fin_two]
    have hφ_inv : Real.goldenRatio⁻¹ = Real.goldenRatio - 1 := by
      rw [Real.inv_goldenRatio, Real.goldenConj]; ring
    have h5_sq : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hφ_def : Real.goldenRatio = (1 + √5) / 2 := rfl
    rcases htr with htr_pos | htr_neg
    · rw [htr₀_eq, htr₁_eq, htr_pos]
      have h0 : φ₀ (fundUnitInt (d := 5) (by norm_num) squarefree_five : 𝓞 (QuadField 5)) =
          Real.goldenRatio := by
        dsimp [φ₀, emb]; rw [← RingOfIntegers.coe_eq_algebraMap,
          quadEmb₁_fundUnitInt, fundUnitReal_five]
      have h1 : φ₁ (fundUnitInt (d := 5) (by norm_num) squarefree_five : 𝓞 (QuadField 5)) =
          Real.goldenConj := by
        dsimp [φ₁, emb]; rw [← RingOfIntegers.coe_eq_algebraMap, quadEmb₂_fundUnitInt_five]
      rw [h0, h1, Real.goldenConj, hφ_def]
      linear_combination ((1 / 16 : ℝ) * √5 ^ 2 - 29 / 16) * h5_sq
    · rw [htr₀_eq, htr₁_eq, htr_neg]
      have h0 : φ₀ (((fundUnitInt (d := 5) (by norm_num) squarefree_five)⁻¹ :
          (𝓞 (QuadField 5))ˣ) : 𝓞 (QuadField 5)) = Real.goldenRatio⁻¹ := by
        dsimp [φ₀, emb]; rw [← RingOfIntegers.coe_eq_algebraMap, quadEmb₁_inv_fundUnitInt_five]
      have h1 : φ₁ (((fundUnitInt (d := 5) (by norm_num) squarefree_five)⁻¹ :
          (𝓞 (QuadField 5))ˣ) : 𝓞 (QuadField 5)) = -Real.goldenRatio := by
        dsimp [φ₁, emb]; rw [← RingOfIntegers.coe_eq_algebraMap, quadEmb₂_inv_fundUnitInt_five]
      rw [h0, h1, hφ_inv, hφ_def]
      linear_combination ((1 / 16 : ℝ) * √5 ^ 2 - 29 / 16) * h5_sq
  have hnorm_c : (1 : ℝ) ≤ |A₀ 1 0 * A₁ 1 0| := by
    have hc₀_eq : A₀ 1 0 = φ₀ (M 1 0) := rfl
    have hc₁_eq : A₁ 1 0 = φ₁ (M 1 0) := rfl
    rw [hc₀_eq, hc₁_eq]
    have hmul : φ₀ (M 1 0) * φ₁ (M 1 0) =
        ((QuadraticAlgebra.norm ((M 1 0 : 𝓞 (QuadField 5)) : QuadField 5) : ℚ) : ℝ) := by
      dsimp [φ₀, φ₁, emb]
      rw [← RingOfIntegers.coe_eq_algebraMap, quadEmb₁_mul_quadEmb₂]
    have hint_norm : QuadraticAlgebra.norm ((M 1 0 : 𝓞 (QuadField 5)) : QuadField 5) =
        (Algebra.norm ℤ (M 1 0) : ℚ) := by
      rw [Algebra.coe_norm_int, Algebra.norm_apply, ← QuadraticAlgebra.det_toLinearMap_eq_norm]
      rfl
    rw [hmul, hint_norm, Rat.cast_intCast, ← Int.cast_abs]
    have hne0 : Algebra.norm ℤ (M 1 0) ≠ 0 := by
      intro h0
      have h0R : φ₀ (M 1 0) * φ₁ (M 1 0) = 0 := by
        rw [hmul, hint_norm, h0, Int.cast_zero, Rat.cast_zero]
      rcases mul_eq_zero.mp h0R with h | h
      · exact hc₀_ne h
      · exact hc₁_ne h
    have hge1Z : (1 : ℤ) ≤ |Algebra.norm ℤ (M 1 0)| := Int.one_le_abs hne0
    exact_mod_cast hge1Z
  have hsq_bound : (pointHeight z) ^ 2 ≤ (√5 / 4) ^ 2 := by
    have hmul_im :
        ((z 0).im ^ 2 * (4 * A₀ 1 0 ^ 2)) * ((z 1).im ^ 2 * (4 * A₁ 1 0 ^ 2)) = 5 := by
      rw [him₀, him₁, htr_prod]
    have hrearr :
        ((z 0).im ^ 2 * (4 * A₀ 1 0 ^ 2)) * ((z 1).im ^ 2 * (4 * A₁ 1 0 ^ 2)) =
          16 * (pointHeight z) ^ 2 * |A₀ 1 0 * A₁ 1 0| ^ 2 := by
      rw [pointHeight_def, sq_abs]; ring
    rw [hrearr] at hmul_im
    have h1le : 1 ≤ |A₀ 1 0 * A₁ 1 0| ^ 2 := by nlinarith
    have hph_nonneg : 0 ≤ (pointHeight z) ^ 2 := sq_nonneg _
    have h16 : 16 * (pointHeight z) ^ 2 ≤ 5 := by nlinarith
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    linarith
  have hle : pointHeight z ≤ √5 / 4 := by
    nlinarith [pointHeight_pos z, Real.sqrt_nonneg 5]
  exact le_antisymm hle hge

/-! ### Main Theorem (`Theorem \ref{result}`) -/

/-- Characterization of equality in Götzky's domain $\mathcal{F}_5$ (Theorem `\ref{result}`,
third claim): for $z \in \mathcal{F}_5$, $y_1 y_2 = \sqrt{5}/4$ holds if and only if $z$ is
fixed by a totally elliptic element of $\Gamma_{\mathbb{Q}(\sqrt{5})}$ represented by a matrix of
trace $\varepsilon_5^{\pm 1}$. -/
theorem gotzkyF5_height_eq_iff {z : Fin 2 → ℍ} (hz : z ∈ gotzkyF 5) :
    pointHeight z = √5 / 4 ↔
      ∃ (γ : Fin 2 → PSL(2, ℝ)) (M : SL(2, 𝓞 (QuadField 5))),
        hilbertEmbed (quadEmbPair 5 (by norm_num)) (↑M : PSL(2, 𝓞 (QuadField 5))) = γ ∧
        IsTotallyElliptic γ ∧
        γ • z = z ∧
        (M.1.trace = (fundUnitInt (d := 5) (by norm_num) squarefree_five : 𝓞 (QuadField 5)) ∨
          M.1.trace = ((fundUnitInt (d := 5) (by norm_num) squarefree_five)⁻¹ :
            (𝓞 (QuadField 5))ˣ)) := by
  constructor
  · intro heq
    rcases imRatio_eq_goldenRatio_or_inv_of_height_eq hz heq with hrat | hrat
    · obtain ⟨n, m, hshift⟩ := exists_pslTransInt_eq_eqPointRight hz heq hrat
      let S : SL(2, 𝓞 (QuadField 5)) :=
        matTrans ((n : 𝓞 (QuadField 5)) + (m : 𝓞 (QuadField 5)) * alphaInt)
      let M : SL(2, 𝓞 (QuadField 5)) := S⁻¹ * eqMatRight * S
      let γ := hilbertEmbed (quadEmbPair 5 (by norm_num)) (↑M : PSL(2, 𝓞 (QuadField 5)))
      have hS_emb : hilbertEmbed (quadEmbPair 5 (by norm_num)) (↑S : PSL(2, 𝓞 (QuadField 5))) =
          pslTransInt 5 n m :=
        (pslTransInt_eq_hilbertEmbed (d := 5) (by norm_num) n m).symm
      have hγ_conj : γ = (pslTransInt 5 n m)⁻¹ *
          hilbertEmbed (quadEmbPair 5 (by norm_num)) (↑eqMatRight : PSL(2, 𝓞 (QuadField 5))) *
          pslTransInt 5 n m := by
        dsimp [γ, M]
        rw [map_mul, map_mul, map_inv, hS_emb]
      refine ⟨γ, M, rfl, ?_, ?_, Or.inl ?_⟩
      · rw [isTotallyElliptic_iff_forall_rep]
        intro i A hA
        have hAi : (↑A : PSL(2, ℝ)) =
            (pslTransInt 5 n m i)⁻¹ *
              hilbertEmbed (quadEmbPair 5 (by norm_num))
                (↑eqMatRight : PSL(2, 𝓞 (QuadField 5))) i *
              pslTransInt 5 n m i := by
          rw [hA, hγ_conj]; rfl
        obtain ⟨B, hB, htrB⟩ := (isTotallyElliptic_def _).mp isTotallyElliptic_eqMatRight i
        obtain ⟨gS, hgS⟩ := QuotientGroup.mk_surjective (pslTransInt 5 n m i)
        have hconj_mk : (↑(gS⁻¹ * B * gS) : PSL(2, ℝ)) = (↑A : PSL(2, ℝ)) := by
          rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hgS, hB, hAi]
        have htr_conj : (gS⁻¹ * B * gS).1.trace = B.1.trace := by
          rw [mul_assoc]
          change ((gS⁻¹ * (B * gS) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace = B.1.trace
          rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
            ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel_right]
        rcases sl2R_eq_or_eq_neg_of_mk_eq hconj_mk with hAB | hAB
        · rw [← hAB, htr_conj]; exact htrB
        · have hneg : A = -(gS⁻¹ * B * gS) := neg_eq_iff_eq_neg.mp hAB.symm
          have htr_neg : A.1.trace = -B.1.trace := by
            rw [hneg, Matrix.SpecialLinearGroup.coe_neg, Matrix.trace_neg, htr_conj]
          rw [htr_neg, abs_neg]
          exact htrB
      · rw [hγ_conj, mul_smul, mul_smul, hshift, eqMatRight_smul_eqPointRight,
          ← hshift, inv_smul_smul]
      · dsimp [M]
        rw [mul_assoc]
        change ((S⁻¹ * (eqMatRight * S) : SL(2, 𝓞 (QuadField 5))) :
            Matrix (Fin 2) (Fin 2) (𝓞 (QuadField 5))).trace = _
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
          ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel_right]
        exact eqMatRight_trace
    · obtain ⟨n, m, hshift⟩ := exists_pslTransInt_eq_eqPointLeft hz heq hrat
      let S : SL(2, 𝓞 (QuadField 5)) :=
        matTrans ((n : 𝓞 (QuadField 5)) + (m : 𝓞 (QuadField 5)) * alphaInt)
      let M : SL(2, 𝓞 (QuadField 5)) := S⁻¹ * eqMatLeft * S
      let γ := hilbertEmbed (quadEmbPair 5 (by norm_num)) (↑M : PSL(2, 𝓞 (QuadField 5)))
      have hS_emb : hilbertEmbed (quadEmbPair 5 (by norm_num)) (↑S : PSL(2, 𝓞 (QuadField 5))) =
          pslTransInt 5 n m :=
        (pslTransInt_eq_hilbertEmbed (d := 5) (by norm_num) n m).symm
      have hγ_conj : γ = (pslTransInt 5 n m)⁻¹ *
          hilbertEmbed (quadEmbPair 5 (by norm_num)) (↑eqMatLeft : PSL(2, 𝓞 (QuadField 5))) *
          pslTransInt 5 n m := by
        dsimp [γ, M]
        rw [map_mul, map_mul, map_inv, hS_emb]
      refine ⟨γ, M, rfl, ?_, ?_, Or.inr ?_⟩
      · rw [isTotallyElliptic_iff_forall_rep]
        intro i A hA
        have hAi : (↑A : PSL(2, ℝ)) =
            (pslTransInt 5 n m i)⁻¹ *
              hilbertEmbed (quadEmbPair 5 (by norm_num))
                (↑eqMatLeft : PSL(2, 𝓞 (QuadField 5))) i *
              pslTransInt 5 n m i := by
          rw [hA, hγ_conj]; rfl
        obtain ⟨B, hB, htrB⟩ := (isTotallyElliptic_def _).mp isTotallyElliptic_eqMatLeft i
        obtain ⟨gS, hgS⟩ := QuotientGroup.mk_surjective (pslTransInt 5 n m i)
        have hconj_mk : (↑(gS⁻¹ * B * gS) : PSL(2, ℝ)) = (↑A : PSL(2, ℝ)) := by
          rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hgS, hB, hAi]
        have htr_conj : (gS⁻¹ * B * gS).1.trace = B.1.trace := by
          rw [mul_assoc]
          change ((gS⁻¹ * (B * gS) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace = B.1.trace
          rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
            ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel_right]
        rcases sl2R_eq_or_eq_neg_of_mk_eq hconj_mk with hAB | hAB
        · rw [← hAB, htr_conj]; exact htrB
        · have hneg : A = -(gS⁻¹ * B * gS) := neg_eq_iff_eq_neg.mp hAB.symm
          have htr_neg : A.1.trace = -B.1.trace := by
            rw [hneg, Matrix.SpecialLinearGroup.coe_neg, Matrix.trace_neg, htr_conj]
          rw [htr_neg, abs_neg]
          exact htrB
      · rw [hγ_conj, mul_smul, mul_smul, hshift, eqMatLeft_smul_eqPointLeft,
          ← hshift, inv_smul_smul]
      · dsimp [M]
        rw [mul_assoc]
        change ((S⁻¹ * (eqMatLeft * S) : SL(2, 𝓞 (QuadField 5))) :
            Matrix (Fin 2) (Fin 2) (𝓞 (QuadField 5))).trace = _
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
          ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel_right]
        exact eqMatLeft_trace
  · rintro ⟨γ, M, hγ, hell, hfix, htr⟩
    exact pointHeight_eq_of_fixed_by_trace_unit hz hγ hell hfix htr

/-- Finiteness of the equality locus in Götzky's domain $\mathcal{F}_5$ (Theorem `\ref{result}`,
fourth claim): only finitely many points $z \in \mathcal{F}_5$ satisfy $y_1 y_2 = \sqrt{5}/4$. -/
theorem finite_gotzkyF5_height_eq :
    {z ∈ gotzkyF 5 | pointHeight z = √5 / 4}.Finite := by
  have hunion :
      {z ∈ gotzkyF 5 | pointHeight z = √5 / 4} ⊆
        {z ∈ gotzkyF 5 | ∃ n m : ℤ, pslTransInt 5 n m • z = eqPointRight} ∪
        {z ∈ gotzkyF 5 | ∃ n m : ℤ, pslTransInt 5 n m • z = eqPointLeft} := by
    rintro z ⟨hz, heq⟩
    rcases imRatio_eq_goldenRatio_or_inv_of_height_eq hz heq with hrat | hrat
    · exact Or.inl ⟨hz, exists_pslTransInt_eq_eqPointRight hz heq hrat⟩
    · exact Or.inr ⟨hz, exists_pslTransInt_eq_eqPointLeft hz heq hrat⟩
  have hsub_single : ∀ w : Fin 2 → ℍ,
      {z ∈ gotzkyF 5 | ∃ n m : ℤ, pslTransInt 5 n m • z = w}.Subsingleton := by
    intro w z₁ ⟨hz₁, n₁, m₁, h1⟩ z₂ ⟨hz₂, n₂, m₂, h2⟩
    have horb : pslTransInt 5 (n₁ - n₂) (m₁ - m₂) • z₁ = z₂ := by
      rw [sub_eq_add_neg, sub_eq_add_neg, add_comm n₁, add_comm m₁, pslTransInt_add, mul_smul,
        h1, ← h2, ← pslTransInt_inv, inv_smul_smul]
    have hg_eq :
        (⟨pslTransInt 5 (n₁ - n₂) (m₁ - m₂),
          pslTransInt_mem_translationSubgroup 5 (n₁ - n₂) (m₁ - m₂)⟩ : translationSubgroup 5) =
        (⟨1, (translationSubgroup 5).one_mem⟩ : translationSubgroup 5) :=
      (existsUnique_mem_gotzkyS_orbit (d := 5) (by norm_num) z₁).unique
        (by change pslTransInt 5 (n₁ - n₂) (m₁ - m₂) • z₁ ∈ gotzkyS 5; rw [horb]; exact hz₂.2)
        (by change (1 : Fin 2 → PSL(2, ℝ)) • z₁ ∈ gotzkyS 5; rw [one_smul]; exact hz₁.2)
    have hp_eq : pslTransInt 5 (n₁ - n₂) (m₁ - m₂) = 1 := congrArg Subtype.val hg_eq
    rw [hp_eq, one_smul] at horb
    exact horb
  exact ((hsub_single eqPointRight).finite.union (hsub_single eqPointLeft).finite).subset hunion

/-- Finiteness of fixed points in $\mathcal{F}_5$ of totally elliptic elements of
$\Gamma_{\mathbb{Q}(\sqrt{5})}$ represented by matrices of trace $\varepsilon_5^{\pm 1}$
(Theorem `\ref{result}`). -/
theorem finite_gotzkyF5_fixed_by_trace_unit :
    {z ∈ gotzkyF 5 |
      ∃ (γ : Fin 2 → PSL(2, ℝ)) (M : SL(2, 𝓞 (QuadField 5))),
        hilbertEmbed (quadEmbPair 5 (by norm_num)) (↑M : PSL(2, 𝓞 (QuadField 5))) = γ ∧
        IsTotallyElliptic γ ∧
        γ • z = z ∧
        (M.1.trace = (fundUnitInt (d := 5) (by norm_num) squarefree_five : 𝓞 (QuadField 5)) ∨
          M.1.trace = ((fundUnitInt (d := 5) (by norm_num) squarefree_five)⁻¹ :
            (𝓞 (QuadField 5))ˣ))}.Finite := by
  have heq_set :
      {z ∈ gotzkyF 5 |
        ∃ (γ : Fin 2 → PSL(2, ℝ)) (M : SL(2, 𝓞 (QuadField 5))),
          hilbertEmbed (quadEmbPair 5 (by norm_num)) (↑M : PSL(2, 𝓞 (QuadField 5))) = γ ∧
          IsTotallyElliptic γ ∧
          γ • z = z ∧
          (M.1.trace = (fundUnitInt (d := 5) (by norm_num) squarefree_five : 𝓞 (QuadField 5)) ∨
            M.1.trace = ((fundUnitInt (d := 5) (by norm_num) squarefree_five)⁻¹ :
              (𝓞 (QuadField 5))ˣ))} =
      {z ∈ gotzkyF 5 | pointHeight z = √5 / 4} := by
    ext z
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun ⟨hz, hex⟩ ↦ ⟨hz, (gotzkyF5_height_eq_iff hz).mpr hex⟩,
      fun ⟨hz, heq⟩ ↦ ⟨hz, (gotzkyF5_height_eq_iff hz).mp heq⟩⟩
  rw [heq_set]
  exact finite_gotzkyF5_height_eq

/-- Main theorem of Dávid Tóth (`arXiv:2403.00469`, Theorem `\ref{result}`):
1. For every $z \in \mathcal{S}_5 \cap \mathcal{T}$, $y_1 y_2 \ge \sqrt{5}/4$.
2. For every $z \in \mathcal{F}_5$, $y_1 y_2 \ge \sqrt{5}/4$.
3. For $z \in \mathcal{F}_5$, $y_1 y_2 = \sqrt{5}/4$ holds if and only if $z$ is fixed by a
   totally elliptic element of $\Gamma_{\mathbb{Q}(\sqrt{5})}$ represented by a matrix of trace
   $\varepsilon_5^{\pm 1}$.
4. Only finitely many points in $\mathcal{F}_5$ satisfy this condition. -/
theorem main_result :
    (∀ z ∈ gotzkyS 5 ∩ domainT, √5 / 4 ≤ pointHeight z) ∧
    (∀ z ∈ gotzkyF 5, √5 / 4 ≤ pointHeight z) ∧
    (∀ z ∈ gotzkyF 5,
      (pointHeight z = √5 / 4 ↔
        ∃ (γ : Fin 2 → PSL(2, ℝ)) (M : SL(2, 𝓞 (QuadField 5))),
          hilbertEmbed (quadEmbPair 5 (by norm_num)) (↑M : PSL(2, 𝓞 (QuadField 5))) = γ ∧
          IsTotallyElliptic γ ∧
          γ • z = z ∧
          (M.1.trace = (fundUnitInt (d := 5) (by norm_num) squarefree_five : 𝓞 (QuadField 5)) ∨
            M.1.trace = ((fundUnitInt (d := 5) (by norm_num) squarefree_five)⁻¹ :
              (𝓞 (QuadField 5))ˣ)))) ∧
    {z ∈ gotzkyF 5 | pointHeight z = √5 / 4}.Finite :=
  ⟨fun _ hz ↦ gotzkyS5_inter_domainT_height_ge hz.1 hz.2,
    fun _ hz ↦ gotzkyF5_height_ge hz,
    fun _ hz ↦ gotzkyF5_height_eq_iff hz,
    finite_gotzkyF5_height_eq⟩

end Papers.arxiv_2403_00469

end
