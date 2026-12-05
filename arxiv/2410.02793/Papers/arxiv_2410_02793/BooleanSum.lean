module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaqib Ayoub Bhat, Asif Khan, "Boundary
   Interpolation on Triangles via Neural Network Operators", arXiv:2410.02793,
   https://arxiv.org/abs/2410.02793. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2410_02793.BogelContinuity
public import Papers.arxiv_2410_02793.ParametricOperators

/-!
# Bivariate Product and Generalized Boolean Sum Neural Network Operators

This module formalizes under standard Lean axioms the bivariate product neural network operator
`𝒫_{n₁,n₂,ξ}`, the Generalized Boolean Sum (GBS) neural network operator `ℬ_{n₁,n₂,ξ}`, boundary
interpolation across all edges of the right triangle `Δ`, quantitative approximation bounds in
terms of the bivariate and mixed moduli of continuity, uniform convergence as `n₁, n₂ → ∞`,
domain-hull sharpness counterexamples, and the concrete trigonometric and Gaussian target function
instantiations from Sections 4–7 of Aaqib Ayoub Bhat and Asif Khan, *Boundary Interpolation on
Triangles via Neural Network Operators* (`arXiv:2410.02793v1`, `Triangle_arXiv_1.tex`).

## Main declarations

* `Papers.arxiv_2410_02793.bivariateOp`: bivariate product neural network operator
  `𝒫_{n₁,n₂,ξ} F` on `triangle a`, with explicit vertex values at `(0, a)` and `(a, 0)`,
  boundary relations `bivariateOp_eq_on_gamma3`, `bivariateOp_eq_paramOpX_on_gamma1`, and
  `bivariateOp_eq_paramOpY_on_gamma2`, bivariate partition of unity `sum_mul_psiKernel_eq_one`,
  and constant reproduction `bivariateOp_const_one`.
* `Papers.arxiv_2410_02793.abs_sub_bivariateOp_le`,
  `Papers.arxiv_2410_02793.supNormOn_sub_bivariateOp_le`,
  `Papers.arxiv_2410_02793.tendsto_supNormOn_sub_bivariateOp_zero`:
  pointwise and uniform approximation bounds for `bivariateOp` in terms of `bivariateModulus` on
  `boundingSquare a` and uniform convergence to `0`.
* `Papers.arxiv_2410_02793.gbsOp`: Generalized Boolean Sum neural network operator
  `ℬ_{n₁,n₂,ξ} F = 𝒮_{n₁,ξ}^x F + 𝒮_{n₂,ξ}^y F - 𝒫_{n₁,n₂,ξ} F`, exact boundary interpolation
  `gbsOp_eq_on_frontier` across `frontier (triangle a)`, double-sum mixed-difference representation
  `gbsOp_sub_eq_sum`, exact reproduction of additive-separable functions `gbsOp_add_sep_eq`,
  mixed-modulus error bounds `abs_gbsOp_sub_le` and `supNormOn_gbsOp_sub_le`, and uniform
  convergence `tendsto_supNormOn_gbsOp_sub_zero`.
* `Papers.arxiv_2410_02793.top_right_node_not_mem_triangle`,
  `Papers.arxiv_2410_02793.exists_continuousOn_triangle_bivariateOp_gt_modulus`,
  `Papers.arxiv_2410_02793.exists_bogelContinuousOn_triangle_gbsOp_gt_mixedModulus`:
  node-hull sharpness and counterexample witnesses showing why `bivariateOp` and `gbsOp` require
  regularity and moduli of continuity on `boundingSquare a = [0, a] × [0, a]`.
* `Papers.arxiv_2410_02793.targetTrig`, `Papers.arxiv_2410_02793.targetGauss`,
  `Papers.arxiv_2410_02793.mixedDiff_targetGauss_ne_zero`,
  `Papers.arxiv_2410_02793.mixedModulus_targetGauss_pos`,
  `Papers.arxiv_2410_02793.targetGauss_rhoR_summary`:
  concrete trigonometric and Gaussian target functions from Sections 6 and 7, exact GBS
  reproduction on `targetTrig`, non-additivity of `targetGauss`, and joint main-theorem
  instantiation on `(targetGauss, rhoR)`.

## Source correspondence

* `Triangle_arXiv_1.tex`, Section 4, Eq. (4.1) (lines 305–308):
  `bivariateOp`, `bivariateOp_def`, `bivariateOp_top_vertex`, `bivariateOp_right_vertex`,
  `bivariateOp_of_ne`.
* `Triangle_arXiv_1.tex`, Section 4, Theorem 5 (`\label{t5}`, items `\label{51}`, lines
  309–346): `bivariateOp_eq_on_gamma3`, `bivariateOp_eq_paramOpX_on_gamma1`,
  `bivariateOp_snd_zero_eq_paramOpX`, `bivariateOp_eq_paramOpY_on_gamma2`,
  `bivariateOp_fst_zero_eq_paramOpY`.
* `Triangle_arXiv_1.tex`, Section 4, Lemma 3 (`\label{Lemma3}`, Eq. (4.2), lines 348–354):
  `sum_mul_psiKernel_eq_one`, `bivariateOp_const_one`.
* `Triangle_arXiv_1.tex`, Section 4, Theorem 6 (`\label{3}`, lines 363–384):
  `abs_sub_bivariateOp_le`, `bddAbove_triangle_sub_bivariateOp`, `supNormOn_sub_bivariateOp_le`,
  `tendsto_supNormOn_sub_bivariateOp_zero`.
* `Triangle_arXiv_1.tex`, Section 5, lines 399–429 (GBS definition and Theorem 7):
  `gbsOp`, `gbsOp_def`, `gbsOp_const_one`, `gbsOp_eq_on_gamma1`, `gbsOp_eq_on_gamma2`,
  `gbsOp_eq_on_gamma3`, `gbsOp_eq_on_frontier`.
* `Triangle_arXiv_1.tex`, Section 5, Theorem 8 (lines 437–455): `gbsOp_sub_eq_sum`,
  `abs_gbsOp_sub_le`, `bddAbove_triangle_gbsOp_sub`, `supNormOn_gbsOp_sub_le`,
  `gbsOp_add_sep_eq`, `tendsto_supNormOn_gbsOp_sub_zero`.
* `Triangle_arXiv_1.tex`, Section 6 (`\label{s6}`, line 457, Tables `\label{T1}`–`\label{T2}`):
  `targetTrig`, `continuous_targetTrig`, `targetTrig_isBogelContinuousOn`,
  `mixedModulus_targetTrig_eq_zero`, `gbsOp_targetTrig_eq`, `gbsOp_rhoR_targetTrig_eq`,
  `gbsOp_sigmaR_targetTrig_eq`, `gbsOp_sigmaUnit_targetTrig_eq`.
* `Triangle_arXiv_1.tex`, Section 7 (`\label{s7}`, line 561, Figures `\label{fig:1}`–
  `\label{fig:5}`): `targetGauss`, `continuous_targetGauss`, `targetGauss_isBogelContinuousOn`,
  `mixedDiff_targetGauss_ne_zero`, `mixedModulus_targetGauss_pos`, `targetGauss_rhoR_summary`.

## Formalization Notes

* In `arXiv:2410.02793v1`, Section 4, Theorem 6 (`\label{3}`, lines 363–384) states
  `‖F - 𝒫_{n₁,n₂,ξ} F‖ ≤ ω(F, h₁, h₂)` for `F ∈ C(Δ)`, where Definition 4 (lines 355–360) defines
  `ω(f, δ₁, δ₂)` on the compact domain `X = Δ`; likewise Section 5, Theorem 8 (lines 437–455)
  states `‖ℬ_{n₁,n₂,ξ} F - F‖ ≤ ω_{mixed}(F, h₁, h₂)` for `F ∈ C_B(Δ)` (with minor typographical
  slips writing `ℬ_{n₁,n₂,ξ}^x F` on line 436, `f` for `F` on line 440, and `mn₂/(a - y)` and a
  repeated `x_i` factor in the proof display on lines 449–451). Because the cross-chord sample pair
  `(x_k, y_l) = ((k/n₁)(a - y), (l/n₂)(a - x))` in `𝒫_{n₁,n₂,ξ} F` and `ℬ_{n₁,n₂,ξ} F` ranges
  over the enclosing square `[0, a] × [0, a]` rather than staying inside `Δ` (for instance, at
  `(x, y) = (0, 0)`, `(x_{n₁}, y_{n₂}) = (a, a) ∉ Δ` by `top_right_node_not_mem_triangle`), a
  continuous function vanishing on `Δ` such as `F(x, y) = max(0, x + y - 1)` on `Δ` (`a = 1`) has
  `ω(F, 1, 1) = 0` and `ω_{mixed}(F, 1, 1) = 0` on `Δ`, whereas at `(2/5, 2/5) ∈ Δ` the node
  `(x₁, y₁) = (3/5, 3/5)` gives `|(F - 𝒫_{1,1,σ_R} F)(2/5, 2/5)| = 4/45` and
  `|(ℬ_{1,1,σ_R} F - F)(2/5, 2/5)| = 4/45` (`exists_continuousOn_triangle_bivariateOp_gt_modulus`,
  `exists_bogelContinuousOn_triangle_gbsOp_gt_mixedModulus`). Assuming `ContinuousOn F`
  (respectively `IsBogelContinuousOn`) on `boundingSquare a = [0, a] × [0, a]` and evaluating
  `bivariateModulus` (respectively `mixedModulus`) on `boundingSquare a` yields the sharp repaired
  estimates `supNormOn_sub_bivariateOp_le` and `supNormOn_gbsOp_sub_le`.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2410_02793

/-! ### Private kernel-scaling and localization helpers -/

private theorem isCompact_boundingSquare (a : ℝ) : IsCompact (boundingSquare a) := by
  rw [boundingSquare_def]
  exact isCompact_Icc.prod isCompact_Icc

private theorem kernelArgX_eq {a : ℝ} {p : ℝ × ℝ} (hp : p ∈ triangle a) (hne : p ≠ (0, a))
    {n₁ : ℕ} (hn₁ : 1 ≤ n₁) (m : ℝ) (k : ℕ) :
    (2 * m * (n₁ : ℝ) / (a - p.2)) * (p.1 - nodeX a p.2 n₁ k) =
      2 * m * ((n₁ : ℝ) * p.1 / (a - p.2) - (k : ℝ)) := by
  have hay : a - p.2 ≠ 0 := (sub_snd_pos_of_mem_triangle_of_ne hp hne).ne'
  have hn₁0 : (n₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [nodeX_def]
  field_simp [hay, hn₁0]

private theorem kernelArgY_eq {a : ℝ} {p : ℝ × ℝ} (hp : p ∈ triangle a) (hne : p ≠ (a, 0))
    {n₂ : ℕ} (hn₂ : 1 ≤ n₂) (m : ℝ) (l : ℕ) :
    (2 * m * (n₂ : ℝ) / (a - p.1)) * (p.2 - nodeY a p.1 n₂ l) =
      2 * m * ((n₂ : ℝ) * p.2 / (a - p.1) - (l : ℝ)) := by
  have hax : a - p.1 ≠ 0 := (sub_fst_pos_of_mem_triangle_of_ne hp hne).ne'
  have hn₂0 : (n₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [nodeY_def]
  field_simp [hax, hn₂0]

private theorem scaledCoordX_mem_Icc {a : ℝ} {p : ℝ × ℝ} (hp : p ∈ triangle a)
    (hne : p ≠ (0, a)) (n₁ : ℕ) :
    (n₁ : ℝ) * p.1 / (a - p.2) ∈ Icc (0 : ℝ) (n₁ : ℝ) := by
  have hay : 0 < a - p.2 := sub_snd_pos_of_mem_triangle_of_ne hp hne
  rw [mem_triangle_iff] at hp
  refine ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg n₁) hp.1) hay.le, ?_⟩
  rw [div_le_iff₀ hay]
  exact mul_le_mul_of_nonneg_left (by linarith [hp.2.2]) (Nat.cast_nonneg n₁)

private theorem scaledCoordY_mem_Icc {a : ℝ} {p : ℝ × ℝ} (hp : p ∈ triangle a)
    (hne : p ≠ (a, 0)) (n₂ : ℕ) :
    (n₂ : ℝ) * p.2 / (a - p.1) ∈ Icc (0 : ℝ) (n₂ : ℝ) := by
  have hax : 0 < a - p.1 := sub_fst_pos_of_mem_triangle_of_ne hp hne
  rw [mem_triangle_iff] at hp
  refine ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg n₂) hp.2.1) hax.le, ?_⟩
  rw [div_le_iff₀ hax]
  exact mul_le_mul_of_nonneg_left (by linarith [hp.2.2]) (Nat.cast_nonneg n₂)

private theorem sum_psiKernel_nodeX_eq_one {a m : ℝ} {ξ : ℝ → ℝ} (hξ : InActivationClass m ξ)
    {n₁ : ℕ} (hn₁ : 1 ≤ n₁) {p : ℝ × ℝ} (hp : p ∈ triangle a) (hne : p ≠ (0, a)) :
    ∑ k ∈ Finset.range (n₁ + 1),
      psiKernel m ξ ((2 * m * (n₁ : ℝ) / (a - p.2)) * (p.1 - nodeX a p.2 n₁ k)) = 1 := by
  simp_rw [kernelArgX_eq hp hne hn₁ m]
  exact sum_psiKernel_sub_natCast hξ hn₁ (scaledCoordX_mem_Icc hp hne n₁)

private theorem sum_psiKernel_nodeY_eq_one {a m : ℝ} {ξ : ℝ → ℝ} (hξ : InActivationClass m ξ)
    {n₂ : ℕ} (hn₂ : 1 ≤ n₂) {p : ℝ × ℝ} (hp : p ∈ triangle a) (hne : p ≠ (a, 0)) :
    ∑ l ∈ Finset.range (n₂ + 1),
      psiKernel m ξ ((2 * m * (n₂ : ℝ) / (a - p.1)) * (p.2 - nodeY a p.1 n₂ l)) = 1 := by
  simp_rw [kernelArgY_eq hp hne hn₂ m]
  exact sum_psiKernel_sub_natCast hξ hn₂ (scaledCoordY_mem_Icc hp hne n₂)

private theorem abs_sub_le_div_of_psiKernel_ne_zero {a c m : ℝ} {ξ : ℝ → ℝ}
    (hξ : InActivationClass m ξ) {n : ℕ} (hn : 1 ≤ n) (hc : 0 ≤ c) (hac : 0 < a - c) {u v : ℝ}
    (hw : psiKernel m ξ ((2 * m * (n : ℝ) / (a - c)) * (u - v)) ≠ 0) :
    |v - u| ≤ a / (n : ℝ) := by
  have hm : 0 < m := hξ.pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have habs := abs_le.mpr (support_psiKernel_subset hξ (Function.mem_support.mpr hw))
  have hscale : 0 < 2 * m * (n : ℝ) / (a - c) := by positivity
  rw [abs_mul, abs_of_pos hscale, div_mul_eq_mul_div, div_le_iff₀ hac] at habs
  have h2m : 0 < 2 * m := by linarith
  have hmul : 2 * m * ((n : ℝ) * |u - v|) ≤ 2 * m * a := by nlinarith
  rw [abs_sub_comm, le_div_iff₀ hn_pos]
  linarith [le_of_mul_le_mul_left hmul h2m]

private theorem abs_nodeX_sub_le_of_psiKernel_ne_zero {a m : ℝ} {ξ : ℝ → ℝ}
    (hξ : InActivationClass m ξ) {n₁ : ℕ} (hn₁ : 1 ≤ n₁) {p : ℝ × ℝ} (hp : p ∈ triangle a)
    (hne : p ≠ (0, a)) {k : ℕ}
    (hw : psiKernel m ξ ((2 * m * (n₁ : ℝ) / (a - p.2)) * (p.1 - nodeX a p.2 n₁ k)) ≠ 0) :
    |nodeX a p.2 n₁ k - p.1| ≤ a / (n₁ : ℝ) :=
  abs_sub_le_div_of_psiKernel_ne_zero hξ hn₁ (mem_triangle_iff.mp hp).2.1
    (sub_snd_pos_of_mem_triangle_of_ne hp hne) hw

private theorem abs_nodeY_sub_le_of_psiKernel_ne_zero {a m : ℝ} {ξ : ℝ → ℝ}
    (hξ : InActivationClass m ξ) {n₂ : ℕ} (hn₂ : 1 ≤ n₂) {p : ℝ × ℝ} (hp : p ∈ triangle a)
    (hne : p ≠ (a, 0)) {l : ℕ}
    (hw : psiKernel m ξ ((2 * m * (n₂ : ℝ) / (a - p.1)) * (p.2 - nodeY a p.1 n₂ l)) ≠ 0) :
    |nodeY a p.1 n₂ l - p.2| ≤ a / (n₂ : ℝ) :=
  abs_sub_le_div_of_psiKernel_ne_zero hξ hn₂ (mem_triangle_iff.mp hp).1
    (sub_fst_pos_of_mem_triangle_of_ne hp hne) hw

private theorem tendsto_div_add_one_zero (a : ℝ) :
    Tendsto (fun n : ℕ ↦ a / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
  have heq : (fun n : ℕ ↦ a / ((n + 1 : ℕ) : ℝ)) =
      fun n : ℕ ↦ a * (1 / ((n : ℝ) + 1)) := by
    ext n
    push_cast
    ring
  rw [heq, show (0 : ℝ) = a * 0 by ring]
  exact tendsto_one_div_add_atTop_nhds_zero_nat.const_mul a

/-! ### Bivariate product neural network operator -/

/-- Bivariate product neural network operator `𝒫_{n₁,n₂,ξ} F` on `triangle a`, taking continuous
vertex values `F (0, a)` and `F (a, 0)` at the degenerate chord endpoints `(0, a)` and `(a, 0)`. -/
noncomputable def bivariateOp (a m : ℝ) (ξ : ℝ → ℝ) (n₁ n₂ : ℕ) (F : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ :=
  if p = (0, a) then F (0, a)
  else if p = (a, 0) then F (a, 0)
  else
    ∑ k ∈ Finset.range (n₁ + 1), ∑ l ∈ Finset.range (n₂ + 1),
      F (nodeX a p.2 n₁ k, nodeY a p.1 n₂ l) *
        psiKernel m ξ ((2 * m * (n₁ : ℝ) / (a - p.2)) * (p.1 - nodeX a p.2 n₁ k)) *
        psiKernel m ξ ((2 * m * (n₂ : ℝ) / (a - p.1)) * (p.2 - nodeY a p.1 n₂ l))

/-- Unfolding identity for `bivariateOp`. -/
theorem bivariateOp_def (a m : ℝ) (ξ : ℝ → ℝ) (n₁ n₂ : ℕ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    bivariateOp a m ξ n₁ n₂ F p =
      if p = (0, a) then F (0, a)
      else if p = (a, 0) then F (a, 0)
      else
        ∑ k ∈ Finset.range (n₁ + 1), ∑ l ∈ Finset.range (n₂ + 1),
          F (nodeX a p.2 n₁ k, nodeY a p.1 n₂ l) *
            psiKernel m ξ ((2 * m * (n₁ : ℝ) / (a - p.2)) * (p.1 - nodeX a p.2 n₁ k)) *
            psiKernel m ξ ((2 * m * (n₂ : ℝ) / (a - p.1)) * (p.2 - nodeY a p.1 n₂ l)) := by
  rfl

/-- At the top vertex `(0, a)`, `bivariateOp` evaluates to `F (0, a)`. -/
@[simp, grind =]
theorem bivariateOp_top_vertex (a m : ℝ) (ξ : ℝ → ℝ) (n₁ n₂ : ℕ) (F : ℝ × ℝ → ℝ) :
    bivariateOp a m ξ n₁ n₂ F (0, a) = F (0, a) := by
  simp [bivariateOp]

/-- At the right vertex `(a, 0)`, `bivariateOp` evaluates to `F (a, 0)`. -/
@[simp, grind =]
theorem bivariateOp_right_vertex (a m : ℝ) (ξ : ℝ → ℝ) (n₁ n₂ : ℕ) (F : ℝ × ℝ → ℝ) :
    bivariateOp a m ξ n₁ n₂ F (a, 0) = F (a, 0) := by
  unfold bivariateOp
  split_ifs with h1 h2
  · rw [h1]
  · rfl
  · exact absurd rfl h2

/-- Away from `(0, a)` and `(a, 0)`, `bivariateOp` evaluates to its double product-kernel sum. -/
theorem bivariateOp_of_ne {a m : ℝ} {ξ : ℝ → ℝ} {n₁ n₂ : ℕ} {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hne1 : p ≠ (0, a)) (hne2 : p ≠ (a, 0)) :
    bivariateOp a m ξ n₁ n₂ F p =
      ∑ k ∈ Finset.range (n₁ + 1), ∑ l ∈ Finset.range (n₂ + 1),
        F (nodeX a p.2 n₁ k, nodeY a p.1 n₂ l) *
          psiKernel m ξ ((2 * m * (n₁ : ℝ) / (a - p.2)) * (p.1 - nodeX a p.2 n₁ k)) *
          psiKernel m ξ ((2 * m * (n₂ : ℝ) / (a - p.1)) * (p.2 - nodeY a p.1 n₂ l)) := by
  simp [bivariateOp, hne1, hne2]

/-- The bivariate product operator `bivariateOp` interpolates `F` identically on the hypotenuse
`gamma3 a`. -/
theorem bivariateOp_eq_on_gamma3 {a m : ℝ} {ξ : ℝ → ℝ} (hξ : InActivationClass m ξ)
    {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (F : ℝ × ℝ → ℝ) {p : ℝ × ℝ}
    (hp : p ∈ gamma3 a) :
    bivariateOp a m ξ n₁ n₂ F p = F p := by
  by_cases hne1 : p = (0, a)
  · subst hne1
    exact bivariateOp_top_vertex a m ξ n₁ n₂ F
  · by_cases hne2 : p = (a, 0)
    · subst hne2
      exact bivariateOp_right_vertex a m ξ n₁ n₂ F
    · rw [mem_gamma3_iff] at hp
      obtain ⟨hp_tri, hsum⟩ := hp
      have hay : a - p.2 ≠ 0 := (sub_snd_pos_of_mem_triangle_of_ne hp_tri hne1).ne'
      have hax : a - p.1 ≠ 0 := (sub_fst_pos_of_mem_triangle_of_ne hp_tri hne2).ne'
      have hx_eq : p.1 = a - p.2 := by linarith
      have hy_eq : p.2 = a - p.1 := by linarith
      have hdiv₁ : (n₁ : ℝ) * p.1 / (a - p.2) = (n₁ : ℝ) := by
        rw [hx_eq, mul_div_cancel_right₀ _ hay]
      have hdiv₂ : (n₂ : ℝ) * p.2 / (a - p.1) = (n₂ : ℝ) := by
        rw [hy_eq, mul_div_cancel_right₀ _ hax]
      rw [bivariateOp_of_ne hne1 hne2]
      simp_rw [kernelArgX_eq hp_tri hne1 hn₁ m, kernelArgY_eq hp_tri hne2 hn₂ m, hdiv₁, hdiv₂]
      rw [Finset.sum_eq_single n₁]
      · rw [Finset.sum_eq_single n₂]
        · simp [nodeX_self a p.2 hn₁, nodeY_self a p.1 hn₂, ← hx_eq, ← hy_eq, psiKernel_zero hξ]
        · intro l hl hln
          have hlt : l < n₂ := by rw [Finset.mem_range] at hl; omega
          have h1 : (1 : ℝ) ≤ (n₂ : ℝ) - (l : ℝ) := by
            have : (l : ℝ) + 1 ≤ (n₂ : ℝ) := by exact_mod_cast hlt
            linarith
          have hz : psiKernel m ξ (2 * m * ((n₂ : ℝ) - (l : ℝ))) = 0 :=
            psiKernel_eq_zero_of_two_mul_le hξ (by nlinarith [hξ.pos])
          rw [hz, mul_zero]
        · simp
      · intro k hk hkn
        have hlt : k < n₁ := by rw [Finset.mem_range] at hk; omega
        have h1 : (1 : ℝ) ≤ (n₁ : ℝ) - (k : ℝ) := by
          have : (k : ℝ) + 1 ≤ (n₁ : ℝ) := by exact_mod_cast hlt
          linarith
        have hz : psiKernel m ξ (2 * m * ((n₁ : ℝ) - (k : ℝ))) = 0 :=
          psiKernel_eq_zero_of_two_mul_le hξ (by nlinarith [hξ.pos])
        exact Finset.sum_eq_zero fun l _ ↦ by rw [hz, mul_zero, zero_mul]
      · simp

/-- Along the horizontal edge `gamma1 a`, `bivariateOp` agrees with `paramOpX`. -/
theorem bivariateOp_eq_paramOpX_on_gamma1 {a m : ℝ} {ξ : ℝ → ℝ} (hξ : InActivationClass m ξ)
    {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (F : ℝ × ℝ → ℝ) {p : ℝ × ℝ}
    (hp : p ∈ gamma1 a) :
    bivariateOp a m ξ n₁ n₂ F p = paramOpX a m ξ n₁ F p := by
  rw [mem_gamma1_iff] at hp
  obtain ⟨hp_tri, hy0⟩ := hp
  by_cases hne1 : p = (0, a)
  · subst hne1
    rw [bivariateOp_top_vertex, paramOpX_top_vertex]
  · by_cases hne2 : p = (a, 0)
    · subst hne2
      have hp_g3 : ((a, (0 : ℝ)) : ℝ × ℝ) ∈ gamma3 a :=
        mem_gamma3_iff.mpr ⟨hp_tri, by ring⟩
      rw [bivariateOp_right_vertex, paramOpX_eq_on_gamma3 hξ hn₁ F hp_g3]
    · rw [bivariateOp_of_ne hne1 hne2, paramOpX_of_ne hne1]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp_rw [kernelArgY_eq hp_tri hne2 hn₂ m, hy0, mul_zero, zero_div, zero_sub]
      rw [Finset.sum_eq_single 0]
      · simp [psiKernel_zero hξ]
      · intro l _ hl0
        have hl1 : (1 : ℝ) ≤ (l : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hl0)
        have hz : psiKernel m ξ (2 * m * -(l : ℝ)) = 0 :=
          psiKernel_eq_zero_of_le_neg_two_mul hξ (by nlinarith [hξ.pos])
        rw [hz, mul_zero]
      · simp

/-- Coordinate form of `bivariateOp_eq_paramOpX_on_gamma1` at `(x, 0)` for `x ∈ [0, a]`. -/
theorem bivariateOp_snd_zero_eq_paramOpX {a m : ℝ} {ξ : ℝ → ℝ} (hξ : InActivationClass m ξ)
    {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (F : ℝ × ℝ → ℝ) {x : ℝ}
    (hx : x ∈ Icc 0 a) :
    bivariateOp a m ξ n₁ n₂ F (x, 0) = paramOpX a m ξ n₁ F (x, 0) := by
  have hp : (x, 0) ∈ gamma1 a := by
    rw [← ptCx_def]
    exact ptCx_mem_gamma1 hx
  exact bivariateOp_eq_paramOpX_on_gamma1 hξ hn₁ hn₂ F hp

/-- Along the vertical edge `gamma2 a`, `bivariateOp` agrees with `paramOpY`. -/
theorem bivariateOp_eq_paramOpY_on_gamma2 {a m : ℝ} {ξ : ℝ → ℝ} (hξ : InActivationClass m ξ)
    {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (F : ℝ × ℝ → ℝ) {p : ℝ × ℝ}
    (hp : p ∈ gamma2 a) :
    bivariateOp a m ξ n₁ n₂ F p = paramOpY a m ξ n₂ F p := by
  rw [mem_gamma2_iff] at hp
  obtain ⟨hp_tri, hx0⟩ := hp
  by_cases hne1 : p = (0, a)
  · subst hne1
    have hp_g3 : (((0 : ℝ), a) : ℝ × ℝ) ∈ gamma3 a :=
      mem_gamma3_iff.mpr ⟨hp_tri, by ring⟩
    rw [bivariateOp_top_vertex, paramOpY_eq_on_gamma3 hξ hn₂ F hp_g3]
  · by_cases hne2 : p = (a, 0)
    · subst hne2
      rw [bivariateOp_right_vertex, paramOpY_right_vertex]
    · rw [bivariateOp_of_ne hne1 hne2, paramOpY_of_ne hne2]
      rw [Finset.sum_eq_single 0]
      · simp_rw [kernelArgX_eq hp_tri hne1 hn₁ m, hx0, mul_zero, zero_div, zero_sub]
        simp [psiKernel_zero hξ]
      · intro k _ hk0
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hk0)
        have hz : psiKernel m ξ
            ((2 * m * (n₁ : ℝ) / (a - p.2)) * (p.1 - nodeX a p.2 n₁ k)) = 0 := by
          rw [kernelArgX_eq hp_tri hne1 hn₁ m, hx0, mul_zero, zero_div, zero_sub]
          exact psiKernel_eq_zero_of_le_neg_two_mul hξ (by nlinarith [hξ.pos])
        exact Finset.sum_eq_zero fun l _ ↦ by rw [hz, mul_zero, zero_mul]
      · simp

/-- Coordinate form of `bivariateOp_eq_paramOpY_on_gamma2` at `(0, y)` for `y ∈ [0, a]`. -/
theorem bivariateOp_fst_zero_eq_paramOpY {a m : ℝ} {ξ : ℝ → ℝ} (hξ : InActivationClass m ξ)
    {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (F : ℝ × ℝ → ℝ) {y : ℝ}
    (hy : y ∈ Icc 0 a) :
    bivariateOp a m ξ n₁ n₂ F (0, y) = paramOpY a m ξ n₂ F (0, y) := by
  have hp : (0, y) ∈ gamma2 a := by
    rw [← ptAy_def]
    exact ptAy_mem_gamma2 hy
  exact bivariateOp_eq_paramOpY_on_gamma2 hξ hn₁ hn₂ F hp

/-- Bivariate product partition-of-unity identity on `triangle a` away from `(0, a)` and
`(a, 0)`. -/
theorem sum_mul_psiKernel_eq_one {a m : ℝ} {ξ : ℝ → ℝ} (hξ : InActivationClass m ξ)
    {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) {p : ℝ × ℝ} (hp : p ∈ triangle a)
    (hne1 : p ≠ (0, a)) (hne2 : p ≠ (a, 0)) :
    ∑ k ∈ Finset.range (n₁ + 1), ∑ l ∈ Finset.range (n₂ + 1),
      psiKernel m ξ ((2 * m * (n₁ : ℝ) / (a - p.2)) * (p.1 - nodeX a p.2 n₁ k)) *
        psiKernel m ξ ((2 * m * (n₂ : ℝ) / (a - p.1)) * (p.2 - nodeY a p.1 n₂ l)) = 1 := by
  rw [← Finset.sum_mul_sum, sum_psiKernel_nodeX_eq_one hξ hn₁ hp hne1,
    sum_psiKernel_nodeY_eq_one hξ hn₂ hp hne2, one_mul]

/-- Constant-one reproduction for `bivariateOp` on `triangle a`. -/
theorem bivariateOp_const_one {a m : ℝ} {ξ : ℝ → ℝ} (hξ : InActivationClass m ξ) {n₁ n₂ : ℕ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) {p : ℝ × ℝ} (hp : p ∈ triangle a) :
    bivariateOp a m ξ n₁ n₂ (fun _ ↦ 1) p = 1 := by
  by_cases hne1 : p = (0, a)
  · subst hne1
    exact bivariateOp_top_vertex a m ξ n₁ n₂ (fun _ ↦ 1)
  · by_cases hne2 : p = (a, 0)
    · subst hne2
      exact bivariateOp_right_vertex a m ξ n₁ n₂ (fun _ ↦ 1)
    · rw [bivariateOp_of_ne hne1 hne2]
      simp only [one_mul]
      exact sum_mul_psiKernel_eq_one hξ hn₁ hn₂ hp hne1 hne2

/-! ### Bivariate modulus error estimate and node-hull sharpness -/

/-- At `(0, 0) ∈ triangle a` for `0 < a`, the top-right cross-chord sample node
`(nodeX a 0 n₁ n₁, nodeY a 0 n₂ n₂)` equals `(a, a)`, which lies outside `triangle a`. -/
theorem top_right_node_not_mem_triangle {a : ℝ} (ha : 0 < a) {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁)
    (hn₂ : 1 ≤ n₂) :
    (nodeX a 0 n₁ n₁, nodeY a 0 n₂ n₂) = (a, a) ∧
      (nodeX a 0 n₁ n₁, nodeY a 0 n₂ n₂) ∉ triangle a := by
  have hx : nodeX a 0 n₁ n₁ = a := by simpa using nodeX_self a 0 hn₁
  have hy : nodeY a 0 n₂ n₂ = a := by simpa using nodeY_self a 0 hn₂
  refine ⟨Prod.ext hx hy, ?_⟩
  rw [hx, hy, mem_triangle_iff]
  rintro ⟨_, _, hsum⟩
  linarith

private theorem abs_double_sum_psiKernel_le {a m M : ℝ} {ξ : ℝ → ℝ}
    (hξ : InActivationClass m ξ) {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) {p : ℝ × ℝ}
    (hp : p ∈ triangle a) (hne1 : p ≠ (0, a)) (hne2 : p ≠ (a, 0)) (g : ℕ → ℕ → ℝ)
    (hbd : ∀ k ≤ n₁, ∀ l ≤ n₂,
      |nodeX a p.2 n₁ k - p.1| ≤ a / (n₁ : ℝ) →
      |nodeY a p.1 n₂ l - p.2| ≤ a / (n₂ : ℝ) → |g k l| ≤ M) :
    |∑ k ∈ Finset.range (n₁ + 1), ∑ l ∈ Finset.range (n₂ + 1),
      g k l *
        psiKernel m ξ ((2 * m * (n₁ : ℝ) / (a - p.2)) * (p.1 - nodeX a p.2 n₁ k)) *
        psiKernel m ξ ((2 * m * (n₂ : ℝ) / (a - p.1)) * (p.2 - nodeY a p.1 n₂ l))| ≤ M := by
  let w₁ : ℕ → ℝ := fun k ↦
    psiKernel m ξ ((2 * m * (n₁ : ℝ) / (a - p.2)) * (p.1 - nodeX a p.2 n₁ k))
  let w₂ : ℕ → ℝ := fun l ↦
    psiKernel m ξ ((2 * m * (n₂ : ℝ) / (a - p.1)) * (p.2 - nodeY a p.1 n₂ l))
  have hw_sum : ∑ k ∈ Finset.range (n₁ + 1), ∑ l ∈ Finset.range (n₂ + 1), w₁ k * w₂ l = 1 :=
    sum_mul_psiKernel_eq_one hξ hn₁ hn₂ hp hne1 hne2
  have hterm : ∀ k ∈ Finset.range (n₁ + 1), ∀ l ∈ Finset.range (n₂ + 1),
      |g k l * w₁ k * w₂ l| ≤ M * (w₁ k * w₂ l) := by
    intro k hk l hl
    have hw_nn : 0 ≤ w₁ k * w₂ l := mul_nonneg (psiKernel_nonneg hξ _) (psiKernel_nonneg hξ _)
    by_cases hw₁0 : w₁ k = 0
    · simp [hw₁0]
    · by_cases hw₂0 : w₂ l = 0
      · simp [hw₂0]
      · rw [mul_assoc, abs_mul, abs_of_nonneg hw_nn]
        refine mul_le_mul_of_nonneg_right ?_ hw_nn
        exact hbd k (by rw [Finset.mem_range] at hk; omega)
          l (by rw [Finset.mem_range] at hl; omega)
          (abs_nodeX_sub_le_of_psiKernel_ne_zero hξ hn₁ hp hne1 hw₁0)
          (abs_nodeY_sub_le_of_psiKernel_ne_zero hξ hn₂ hp hne2 hw₂0)
  calc
    |∑ k ∈ Finset.range (n₁ + 1), ∑ l ∈ Finset.range (n₂ + 1), g k l * w₁ k * w₂ l|
        ≤ ∑ k ∈ Finset.range (n₁ + 1),
            |∑ l ∈ Finset.range (n₂ + 1), g k l * w₁ k * w₂ l| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (n₁ + 1), ∑ l ∈ Finset.range (n₂ + 1), |g k l * w₁ k * w₂ l| :=
          Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (n₁ + 1), ∑ l ∈ Finset.range (n₂ + 1), M * (w₁ k * w₂ l) :=
          Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum fun l hl ↦ hterm k hk l hl
    _ = M * ∑ k ∈ Finset.range (n₁ + 1), ∑ l ∈ Finset.range (n₂ + 1), w₁ k * w₂ l := by
          simp_rw [← Finset.mul_sum]
    _ = M := by rw [hw_sum, mul_one]

/-- Pointwise approximation bound for `bivariateOp` on `triangle a` in terms of
`bivariateModulus` on `boundingSquare a`. -/
theorem abs_sub_bivariateOp_le {a m : ℝ} {ξ : ℝ → ℝ} (hξ : InActivationClass m ξ) {n₁ n₂ : ℕ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F (boundingSquare a))
    {p : ℝ × ℝ} (hp : p ∈ triangle a) :
    |F p - bivariateOp a m ξ n₁ n₂ F p| ≤
      bivariateModulus (boundingSquare a) F (a / (n₁ : ℝ)) (a / (n₂ : ℝ)) := by
  by_cases hne1 : p = (0, a)
  · subst hne1
    simpa [bivariateOp_top_vertex] using
      bivariateModulus_nonneg (boundingSquare a) F (a / (n₁ : ℝ)) (a / (n₂ : ℝ))
  · by_cases hne2 : p = (a, 0)
    · subst hne2
      simpa [bivariateOp_right_vertex] using
        bivariateModulus_nonneg (boundingSquare a) F (a / (n₁ : ℝ)) (a / (n₂ : ℝ))
    · have hw_sum := sum_mul_psiKernel_eq_one hξ hn₁ hn₂ hp hne1 hne2
      have hdiff : F p - bivariateOp a m ξ n₁ n₂ F p =
          ∑ k ∈ Finset.range (n₁ + 1), ∑ l ∈ Finset.range (n₂ + 1),
            (F p - F (nodeX a p.2 n₁ k, nodeY a p.1 n₂ l)) *
              psiKernel m ξ ((2 * m * (n₁ : ℝ) / (a - p.2)) * (p.1 - nodeX a p.2 n₁ k)) *
              psiKernel m ξ ((2 * m * (n₂ : ℝ) / (a - p.1)) * (p.2 - nodeY a p.1 n₂ l)) := by
        rw [bivariateOp_of_ne hne1 hne2]
        conv_lhs => rw [← mul_one (F p), ← hw_sum, Finset.mul_sum]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hdiff]
      exact abs_double_sum_psiKernel_le hξ hn₁ hn₂ hp hne1 hne2 _ fun k hk l hl hx hy ↦
        abs_sub_le_bivariateModulus_symm (isCompact_boundingSquare a) hF
          (triangle_subset_boundingSquare a hp)
          (nodeX_nodeY_mem_boundingSquare hp hn₁ hn₂ hk hl) hx hy

/-- Upper boundedness of `|F p - bivariateOp a m ξ n₁ n₂ F p|` across `triangle a` when `F` is
continuous on `boundingSquare a`. -/
theorem bddAbove_triangle_sub_bivariateOp {a m : ℝ} {ξ : ℝ → ℝ} (hξ : InActivationClass m ξ)
    {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) {F : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F (boundingSquare a)) :
    BddAbove ((fun p ↦ |F p - bivariateOp a m ξ n₁ n₂ F p|) '' triangle a) := by
  refine ⟨bivariateModulus (boundingSquare a) F (a / (n₁ : ℝ)) (a / (n₂ : ℝ)), ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact abs_sub_bivariateOp_le hξ hn₁ hn₂ hF hp

/-- Uniform-norm approximation bound for `bivariateOp` on `triangle a` in terms of
`bivariateModulus` on `boundingSquare a`. -/
theorem supNormOn_sub_bivariateOp_le {a m : ℝ} (ha : 0 ≤ a) {ξ : ℝ → ℝ}
    (hξ : InActivationClass m ξ) {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) {F : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F (boundingSquare a)) :
    supNormOn (triangle a) (fun p ↦ F p - bivariateOp a m ξ n₁ n₂ F p) ≤
      bivariateModulus (boundingSquare a) F (a / (n₁ : ℝ)) (a / (n₂ : ℝ)) :=
  supNormOn_le (triangle_nonempty ha) fun _ hp ↦ abs_sub_bivariateOp_le hξ hn₁ hn₂ hF hp

/-- Uniform convergence of `bivariateOp a m ξ (n + 1) (n + 1) F` to `F` on `triangle a` as
`n → ∞` for `F` continuous on `boundingSquare a`. -/
theorem tendsto_supNormOn_sub_bivariateOp_zero {a m : ℝ} (ha : 0 ≤ a) {ξ : ℝ → ℝ}
    (hξ : InActivationClass m ξ) {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F (boundingSquare a)) :
    Tendsto (fun n : ℕ ↦
      supNormOn (triangle a) (fun p ↦ F p - bivariateOp a m ξ (n + 1) (n + 1) F p))
      atTop (𝓝 0) := by
  have hd : Tendsto (fun n : ℕ ↦ a / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_div_add_one_zero a
  have hmod : Tendsto (fun n : ℕ ↦
      bivariateModulus (boundingSquare a) F
        (a / ((n + 1 : ℕ) : ℝ)) (a / ((n + 1 : ℕ) : ℝ))) atTop (𝓝 0) :=
    tendsto_bivariateModulus_zero (isCompact_boundingSquare a) hF hd hd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmod
    (fun n ↦ supNormOn_nonneg (triangle a) _)
    (fun n ↦ supNormOn_sub_bivariateOp_le ha hξ (Nat.le_add_left 1 n) (Nat.le_add_left 1 n) hF)

private def counterexampleFn (p : ℝ × ℝ) : ℝ :=
  max 0 (p.1 + p.2 - 1)

private theorem continuous_counterexampleFn : Continuous counterexampleFn := by
  unfold counterexampleFn
  exact continuous_const.max ((continuous_fst.add continuous_snd).sub continuous_const)

private theorem counterexampleFn_eq_zero_on_triangle {p : ℝ × ℝ} (hp : p ∈ triangle 1) :
    counterexampleFn p = 0 := by
  rw [mem_triangle_iff] at hp
  unfold counterexampleFn
  exact max_eq_left (by linarith [hp.2.2])

private theorem psiR_neg_one_third : psiKernel (1 / 2) sigmaR (-(1 / 3)) = 2 / 3 := by
  rw [← psiR_def, (psiR_eq_piecewise (-(1 / 3))).2.1 ⟨by norm_num, by norm_num⟩]
  norm_num

private theorem bivariateOp_counterexampleFn_eval :
    bivariateOp 1 (1 / 2) sigmaR 1 1 counterexampleFn (2 / 5, 2 / 5) = 4 / 45 := by
  have hne1 : (((2 / 5 : ℝ), (2 / 5 : ℝ)) : ℝ × ℝ) ≠ (0, 1) := by
    intro h; have := congrArg Prod.fst h; norm_num at this
  have hne2 : (((2 / 5 : ℝ), (2 / 5 : ℝ)) : ℝ × ℝ) ≠ (1, 0) := by
    intro h; have := congrArg Prod.snd h; norm_num at this
  have hn1 : nodeX 1 (2 / 5) 1 1 = 3 / 5 := by rw [nodeX_self 1 (2 / 5) le_rfl]; norm_num
  have hy1 : nodeY 1 (2 / 5) 1 1 = 3 / 5 := by rw [nodeY_self 1 (2 / 5) le_rfl]; norm_num
  have hf00 : counterexampleFn (0, 0) = 0 := by unfold counterexampleFn; norm_num
  have hf01 : counterexampleFn (0, 3 / 5) = 0 := by unfold counterexampleFn; norm_num
  have hf10 : counterexampleFn (3 / 5, 0) = 0 := by unfold counterexampleFn; norm_num
  have hf11 : counterexampleFn (3 / 5, 3 / 5) = 1 / 5 := by unfold counterexampleFn; norm_num
  have harg : (2 * (1 / 2 : ℝ) * ((1 : ℕ) : ℝ) / (1 - 2 / 5)) * (2 / 5 - 3 / 5) = -(1 / 3) := by
    norm_num
  rw [bivariateOp_of_ne hne1 hne2, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Finset.sum_range_succ, nodeX_zero, nodeY_zero, hn1, hy1, hf00, hf01, hf10, hf11,
    zero_mul, add_zero, harg, psiR_neg_one_third]
  norm_num

/-- Counterexample showing that `ContinuousOn F (triangle 1)` and `bivariateModulus` restricted to
`triangle 1` do not bound `supNormOn (triangle 1) (F - bivariateOp 1 (1 / 2) sigmaR 1 1 F)`:
for `F(x, y) = max(0, x + y - 1)`, `F` vanishes identically on `triangle 1` so its modulus on
`triangle 1` is `0`, while at `(2 / 5, 2 / 5) ∈ triangle 1` the off-triangle node `(3 / 5, 3 / 5)`
produces an error of `4 / 45`. -/
theorem exists_continuousOn_triangle_bivariateOp_gt_modulus :
    ∃ F : ℝ × ℝ → ℝ,
      Continuous F ∧ ContinuousOn F (triangle 1) ∧
      (∀ p ∈ triangle 1, F p = 0) ∧
      bivariateModulus (triangle 1) F (1 / (1 : ℝ)) (1 / (1 : ℝ)) = 0 ∧
      ((2 / 5 : ℝ), (2 / 5 : ℝ)) ∈ triangle 1 ∧
      |F (2 / 5, 2 / 5) - bivariateOp 1 (1 / 2) sigmaR 1 1 F (2 / 5, 2 / 5)| = 4 / 45 ∧
      bivariateModulus (triangle 1) F (1 / (1 : ℝ)) (1 / (1 : ℝ)) <
        supNormOn (triangle 1) (fun p ↦ F p - bivariateOp 1 (1 / 2) sigmaR 1 1 F p) := by
  have hp₀ : ((2 / 5 : ℝ), (2 / 5 : ℝ)) ∈ triangle 1 := by rw [mem_triangle_iff]; norm_num
  have hmod0 : bivariateModulus (triangle 1) counterexampleFn (1 / (1 : ℝ)) (1 / (1 : ℝ)) = 0 :=
    bivariateModulus_eq_zero_of_eq_on_zero
      (fun _ hp ↦ counterexampleFn_eq_zero_on_triangle hp) _ _
  have herr : |counterexampleFn (2 / 5, 2 / 5) -
      bivariateOp 1 (1 / 2) sigmaR 1 1 counterexampleFn (2 / 5, 2 / 5)| = 4 / 45 := by
    rw [counterexampleFn_eq_zero_on_triangle hp₀, bivariateOp_counterexampleFn_eval]
    norm_num
  have hbdd : BddAbove
      ((fun p ↦ |counterexampleFn p - bivariateOp 1 (1 / 2) sigmaR 1 1 counterexampleFn p|) ''
        triangle 1) :=
    bddAbove_triangle_sub_bivariateOp sigmaR_inActivationClass le_rfl le_rfl
      continuous_counterexampleFn.continuousOn
  refine ⟨counterexampleFn, continuous_counterexampleFn,
    continuous_counterexampleFn.continuousOn,
    fun _ hp ↦ counterexampleFn_eq_zero_on_triangle hp, hmod0, hp₀, herr, ?_⟩
  rw [hmod0]
  calc
    (0 : ℝ) < 4 / 45 := by norm_num
    _ = |counterexampleFn (2 / 5, 2 / 5) -
          bivariateOp 1 (1 / 2) sigmaR 1 1 counterexampleFn (2 / 5, 2 / 5)| := herr.symm
    _ ≤ supNormOn (triangle 1)
          (fun p ↦ counterexampleFn p - bivariateOp 1 (1 / 2) sigmaR 1 1 counterexampleFn p) :=
        le_supNormOn hp₀ hbdd

/-! ### Generalized Boolean Sum neural network operator -/

/-- Generalized Boolean Sum (GBS) neural network operator
`ℬ_{n₁,n₂,ξ} F = 𝒮_{n₁,ξ}^x F + 𝒮_{n₂,ξ}^y F - 𝒫_{n₁,n₂,ξ} F`. -/
noncomputable def gbsOp (a m : ℝ) (ξ : ℝ → ℝ) (n₁ n₂ : ℕ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  paramOpX a m ξ n₁ F p + paramOpY a m ξ n₂ F p - bivariateOp a m ξ n₁ n₂ F p

/-- Unfolding identity for `gbsOp`. -/
theorem gbsOp_def (a m : ℝ) (ξ : ℝ → ℝ) (n₁ n₂ : ℕ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    gbsOp a m ξ n₁ n₂ F p =
      paramOpX a m ξ n₁ F p + paramOpY a m ξ n₂ F p - bivariateOp a m ξ n₁ n₂ F p := by
  rfl

private theorem sum_chord_at_end {a m : ℝ} (ha0 : a ≠ 0) {ξ : ℝ → ℝ}
    (hξ : InActivationClass m ξ) {n : ℕ} (hn : 1 ≤ n) (g : ℝ → ℝ) :
    ∑ k ∈ Finset.range (n + 1),
      g (nodeX a 0 n k) * psiKernel m ξ ((2 * m * (n : ℝ) / (a - 0)) * (a - nodeX a 0 n k)) =
      g a := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Finset.sum_eq_single n]
  · have harg : (2 * m * (n : ℝ) / (a - 0)) * (a - nodeX a 0 n n) = 0 := by
      rw [nodeX_self a 0 hn]
      ring
    rw [harg, psiKernel_zero hξ, nodeX_self a 0 hn, sub_zero, mul_one]
  · intro k hk hkn
    have hlt : k < n := by rw [Finset.mem_range] at hk; omega
    have h1 : (1 : ℝ) ≤ (n : ℝ) - (k : ℝ) := by
      have : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hlt
      linarith
    have harg : (2 * m * (n : ℝ) / (a - 0)) * (a - nodeX a 0 n k) =
        2 * m * ((n : ℝ) - (k : ℝ)) := by
      rw [nodeX_def]
      field_simp [ha0, hn0]
      ring
    rw [harg, psiKernel_eq_zero_of_two_mul_le hξ (by nlinarith [hξ.pos]), mul_zero]
  · simp

private theorem paramOpY_at_top_vertex {a m : ℝ} {ξ : ℝ → ℝ} (hξ : InActivationClass m ξ)
    {n₂ : ℕ} (hn₂ : 1 ≤ n₂) (F : ℝ × ℝ → ℝ) :
    paramOpY a m ξ n₂ F (0, a) = F (0, a) := by
  by_cases ha0 : a = 0
  · subst ha0
    exact paramOpY_right_vertex 0 m ξ n₂ F
  · have hne : (((0 : ℝ), a) : ℝ × ℝ) ≠ (a, 0) := fun h ↦ ha0 (congrArg Prod.fst h).symm
    rw [paramOpY_of_ne hne]
    have hnode : ∀ l, nodeY a 0 n₂ l = nodeX a 0 n₂ l := fun l ↦ by rw [nodeY_def, nodeX_def]
    simp_rw [hnode]
    exact sum_chord_at_end ha0 hξ hn₂ (fun y ↦ F (0, y))

private theorem paramOpX_at_right_vertex {a m : ℝ} {ξ : ℝ → ℝ} (hξ : InActivationClass m ξ)
    {n₁ : ℕ} (hn₁ : 1 ≤ n₁) (F : ℝ × ℝ → ℝ) :
    paramOpX a m ξ n₁ F (a, 0) = F (a, 0) := by
  by_cases ha0 : a = 0
  · subst ha0
    exact paramOpX_top_vertex 0 m ξ n₁ F
  · have hne : ((a, (0 : ℝ)) : ℝ × ℝ) ≠ (0, a) := fun h ↦ ha0 (congrArg Prod.fst h)
    rw [paramOpX_of_ne hne]
    exact sum_chord_at_end ha0 hξ hn₁ (fun x ↦ F (x, 0))

/-- At the top vertex `(0, a)`, `gbsOp` evaluates to `F (0, a)` whenever `1 ≤ n₂`. -/
@[simp, grind =]
theorem gbsOp_top_vertex {a m : ℝ} {ξ : ℝ → ℝ} (hξ : InActivationClass m ξ) (n₁ : ℕ)
    {n₂ : ℕ} (hn₂ : 1 ≤ n₂) (F : ℝ × ℝ → ℝ) :
    gbsOp a m ξ n₁ n₂ F (0, a) = F (0, a) := by
  rw [gbsOp_def, paramOpX_top_vertex, paramOpY_at_top_vertex hξ hn₂ F, bivariateOp_top_vertex]
  ring

/-- At the right vertex `(a, 0)`, `gbsOp` evaluates to `F (a, 0)` whenever `1 ≤ n₁`. -/
@[simp, grind =]
theorem gbsOp_right_vertex {a m : ℝ} {ξ : ℝ → ℝ} (hξ : InActivationClass m ξ) {n₁ : ℕ}
    (hn₁ : 1 ≤ n₁) (n₂ : ℕ) (F : ℝ × ℝ → ℝ) :
    gbsOp a m ξ n₁ n₂ F (a, 0) = F (a, 0) := by
  rw [gbsOp_def, paramOpX_at_right_vertex hξ hn₁ F, paramOpY_right_vertex,
    bivariateOp_right_vertex]
  ring

/-- Constant-one reproduction for `gbsOp` on `triangle a`. -/
theorem gbsOp_const_one {a m : ℝ} {ξ : ℝ → ℝ} (hξ : InActivationClass m ξ) {n₁ n₂ : ℕ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) {p : ℝ × ℝ} (hp : p ∈ triangle a) :
    gbsOp a m ξ n₁ n₂ (fun _ ↦ 1) p = 1 := by
  rw [gbsOp_def, paramOpX_const_one hξ hn₁ hp, paramOpY_const_one hξ hn₂ hp,
    bivariateOp_const_one hξ hn₁ hn₂ hp]
  ring

/-- Double-sum mixed-difference representation of `gbsOp a m ξ n₁ n₂ F p - F p` on `triangle a`
away from the vertices `(0, a)` and `(a, 0)`. -/
theorem gbsOp_sub_eq_sum {a m : ℝ} {ξ : ℝ → ℝ} (hξ : InActivationClass m ξ) {n₁ n₂ : ℕ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (F : ℝ × ℝ → ℝ) {p : ℝ × ℝ} (hp : p ∈ triangle a)
    (hne1 : p ≠ (0, a)) (hne2 : p ≠ (a, 0)) :
    gbsOp a m ξ n₁ n₂ F p - F p =
      ∑ k ∈ Finset.range (n₁ + 1), ∑ l ∈ Finset.range (n₂ + 1),
        (F (nodeX a p.2 n₁ k, p.2) + F (p.1, nodeY a p.1 n₂ l) -
          F (nodeX a p.2 n₁ k, nodeY a p.1 n₂ l) - F p) *
          psiKernel m ξ ((2 * m * (n₁ : ℝ) / (a - p.2)) * (p.1 - nodeX a p.2 n₁ k)) *
          psiKernel m ξ ((2 * m * (n₂ : ℝ) / (a - p.1)) * (p.2 - nodeY a p.1 n₂ l)) := by
  let w₁ : ℕ → ℝ := fun k ↦
    psiKernel m ξ ((2 * m * (n₁ : ℝ) / (a - p.2)) * (p.1 - nodeX a p.2 n₁ k))
  let w₂ : ℕ → ℝ := fun l ↦
    psiKernel m ξ ((2 * m * (n₂ : ℝ) / (a - p.1)) * (p.2 - nodeY a p.1 n₂ l))
  have hw₁ : ∑ k ∈ Finset.range (n₁ + 1), w₁ k = 1 := sum_psiKernel_nodeX_eq_one hξ hn₁ hp hne1
  have hw₂ : ∑ l ∈ Finset.range (n₂ + 1), w₂ l = 1 := sum_psiKernel_nodeY_eq_one hξ hn₂ hp hne2
  have hx_sum : paramOpX a m ξ n₁ F p =
      ∑ k ∈ Finset.range (n₁ + 1), ∑ l ∈ Finset.range (n₂ + 1),
        F (nodeX a p.2 n₁ k, p.2) * w₁ k * w₂ l := by
    rw [paramOpX_of_ne hne1]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.mul_sum, hw₂, mul_one]
  have hy_sum : paramOpY a m ξ n₂ F p =
      ∑ k ∈ Finset.range (n₁ + 1), ∑ l ∈ Finset.range (n₂ + 1),
        F (p.1, nodeY a p.1 n₂ l) * w₁ k * w₂ l := by
    rw [paramOpY_of_ne hne2, ← one_mul (∑ l ∈ Finset.range (n₂ + 1), _), ← hw₁, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hf_sum : F p =
      ∑ k ∈ Finset.range (n₁ + 1), ∑ l ∈ Finset.range (n₂ + 1), F p * w₁ k * w₂ l := by
    have hw_sum : ∑ k ∈ Finset.range (n₁ + 1), ∑ l ∈ Finset.range (n₂ + 1), w₁ k * w₂ l = 1 :=
      sum_mul_psiKernel_eq_one hξ hn₁ hn₂ hp hne1 hne2
    conv_lhs => rw [← mul_one (F p), ← hw_sum]
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm
  rw [gbsOp_def, hx_sum, hy_sum, bivariateOp_of_ne hne1 hne2]
  conv_lhs => rhs; rw [hf_sum]
  simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-! ### Exact boundary interpolation for `gbsOp` -/

/-- Exact interpolation of `F` by `gbsOp` on the horizontal edge `gamma1 a`. -/
theorem gbsOp_eq_on_gamma1 {a m : ℝ} {ξ : ℝ → ℝ} (hξ : InActivationClass m ξ) {n₁ n₂ : ℕ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (F : ℝ × ℝ → ℝ) {p : ℝ × ℝ} (hp : p ∈ gamma1 a) :
    gbsOp a m ξ n₁ n₂ F p = F p := by
  rw [gbsOp_def, bivariateOp_eq_paramOpX_on_gamma1 hξ hn₁ hn₂ F hp,
    paramOpY_eq_on_gamma1 hξ hn₂ F hp]
  ring

/-- Exact interpolation of `F` by `gbsOp` on the vertical edge `gamma2 a`. -/
theorem gbsOp_eq_on_gamma2 {a m : ℝ} {ξ : ℝ → ℝ} (hξ : InActivationClass m ξ) {n₁ n₂ : ℕ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (F : ℝ × ℝ → ℝ) {p : ℝ × ℝ} (hp : p ∈ gamma2 a) :
    gbsOp a m ξ n₁ n₂ F p = F p := by
  rw [gbsOp_def, bivariateOp_eq_paramOpY_on_gamma2 hξ hn₁ hn₂ F hp,
    paramOpX_eq_on_gamma2 hξ hn₁ F hp]
  ring

/-- Exact interpolation of `F` by `gbsOp` on the hypotenuse `gamma3 a`. -/
theorem gbsOp_eq_on_gamma3 {a m : ℝ} {ξ : ℝ → ℝ} (hξ : InActivationClass m ξ) {n₁ n₂ : ℕ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (F : ℝ × ℝ → ℝ) {p : ℝ × ℝ} (hp : p ∈ gamma3 a) :
    gbsOp a m ξ n₁ n₂ F p = F p := by
  rw [gbsOp_def, paramOpX_eq_on_gamma3 hξ hn₁ F hp, paramOpY_eq_on_gamma3 hξ hn₂ F hp,
    bivariateOp_eq_on_gamma3 hξ hn₁ hn₂ F hp]
  ring

/-- Exact boundary interpolation: `gbsOp` agrees with `F` at every point of the topological
boundary `frontier (triangle a)`. -/
theorem gbsOp_eq_on_frontier {a m : ℝ} {ξ : ℝ → ℝ} (hξ : InActivationClass m ξ) {n₁ n₂ : ℕ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (F : ℝ × ℝ → ℝ) {p : ℝ × ℝ}
    (hp : p ∈ frontier (triangle a)) :
    gbsOp a m ξ n₁ n₂ F p = F p := by
  rw [frontier_triangle] at hp
  rcases hp with (hp | hp) | hp
  · exact gbsOp_eq_on_gamma1 hξ hn₁ hn₂ F hp
  · exact gbsOp_eq_on_gamma2 hξ hn₁ hn₂ F hp
  · exact gbsOp_eq_on_gamma3 hξ hn₁ hn₂ F hp

/-! ### Mixed-modulus error bound, additive-separable exactness, and counterexample -/

/-- Exact reproduction of arbitrary additive-separable functions `q ↦ g q.1 + h q.2` on
`triangle a` by `gbsOp` (without continuity or boundedness assumptions on `g` or `h`). -/
theorem gbsOp_add_sep_eq {a m : ℝ} {ξ : ℝ → ℝ} (hξ : InActivationClass m ξ) {n₁ n₂ : ℕ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (g h : ℝ → ℝ) {p : ℝ × ℝ} (hp : p ∈ triangle a) :
    gbsOp a m ξ n₁ n₂ (fun q ↦ g q.1 + h q.2) p = g p.1 + h p.2 := by
  by_cases hne1 : p = (0, a)
  · subst hne1
    exact gbsOp_top_vertex hξ n₁ hn₂ (fun q ↦ g q.1 + h q.2)
  · by_cases hne2 : p = (a, 0)
    · subst hne2
      exact gbsOp_right_vertex hξ hn₁ n₂ (fun q ↦ g q.1 + h q.2)
    · have hsub := gbsOp_sub_eq_sum hξ hn₁ hn₂ (fun q : ℝ × ℝ ↦ g q.1 + h q.2) hp hne1 hne2
      have hzero :
          ∑ k ∈ Finset.range (n₁ + 1), ∑ l ∈ Finset.range (n₂ + 1),
            ((g (nodeX a p.2 n₁ k) + h p.2) + (g p.1 + h (nodeY a p.1 n₂ l)) -
              (g (nodeX a p.2 n₁ k) + h (nodeY a p.1 n₂ l)) - (g p.1 + h p.2)) *
              psiKernel m ξ ((2 * m * (n₁ : ℝ) / (a - p.2)) * (p.1 - nodeX a p.2 n₁ k)) *
              psiKernel m ξ ((2 * m * (n₂ : ℝ) / (a - p.1)) * (p.2 - nodeY a p.1 n₂ l)) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by ring
      dsimp only at hsub
      rw [hzero] at hsub
      linarith

/-- Pointwise mixed-modulus error bound for `gbsOp` on `triangle a` under Bögel continuity on
`boundingSquare a` (without assuming ordinary continuity or boundedness of `F`). -/
theorem abs_gbsOp_sub_le {a m : ℝ} {ξ : ℝ → ℝ} (hξ : InActivationClass m ξ) {n₁ n₂ : ℕ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) {F : ℝ × ℝ → ℝ}
    (hF : IsBogelContinuousOn (boundingSquare a) F) {p : ℝ × ℝ} (hp : p ∈ triangle a) :
    |gbsOp a m ξ n₁ n₂ F p - F p| ≤
      mixedModulus (boundingSquare a) F (a / (n₁ : ℝ)) (a / (n₂ : ℝ)) := by
  by_cases hne1 : p = (0, a)
  · subst hne1
    rw [gbsOp_top_vertex hξ n₁ hn₂ F, sub_self, abs_zero]
    exact mixedModulus_nonneg (boundingSquare a) F (a / (n₁ : ℝ)) (a / (n₂ : ℝ))
  · by_cases hne2 : p = (a, 0)
    · subst hne2
      rw [gbsOp_right_vertex hξ hn₁ n₂ F, sub_self, abs_zero]
      exact mixedModulus_nonneg (boundingSquare a) F (a / (n₁ : ℝ)) (a / (n₂ : ℝ))
    · have hF_rect : IsBogelContinuousOn (Icc 0 a ×ˢ Icc 0 a) F := by rwa [← boundingSquare_def]
      have hp_rect : p ∈ Icc 0 a ×ˢ Icc 0 a := by
        rw [← boundingSquare_def]
        exact triangle_subset_boundingSquare a hp
      rw [gbsOp_sub_eq_sum hξ hn₁ hn₂ F hp hne1 hne2]
      refine abs_double_sum_psiKernel_le hξ hn₁ hn₂ hp hne1 hne2 _ fun k hk l hl hx hy ↦ ?_
      have hq_rect : (nodeX a p.2 n₁ k, nodeY a p.1 n₂ l) ∈ Icc 0 a ×ˢ Icc 0 a := by
        rw [← boundingSquare_def]
        exact nodeX_nodeY_mem_boundingSquare hp hn₁ hn₂ hk hl
      change |F ((nodeX a p.2 n₁ k, nodeY a p.1 n₂ l).1, p.2) +
          F (p.1, (nodeX a p.2 n₁ k, nodeY a p.1 n₂ l).2) -
          F (nodeX a p.2 n₁ k, nodeY a p.1 n₂ l) - F p| ≤
        mixedModulus (boundingSquare a) F (a / (n₁ : ℝ)) (a / (n₂ : ℝ))
      rw [boundingSquare_def]
      exact abs_mixed_swap_le_mixedModulus_rect hF_rect hp_rect hq_rect hx hy

/-- Upper boundedness of `|gbsOp a m ξ n₁ n₂ F p - F p|` across `triangle a` when `F` is Bögel
continuous on `boundingSquare a`. -/
theorem bddAbove_triangle_gbsOp_sub {a m : ℝ} {ξ : ℝ → ℝ} (hξ : InActivationClass m ξ)
    {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) {F : ℝ × ℝ → ℝ}
    (hF : IsBogelContinuousOn (boundingSquare a) F) :
    BddAbove ((fun p ↦ |gbsOp a m ξ n₁ n₂ F p - F p|) '' triangle a) := by
  refine ⟨mixedModulus (boundingSquare a) F (a / (n₁ : ℝ)) (a / (n₂ : ℝ)), ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact abs_gbsOp_sub_le hξ hn₁ hn₂ hF hp

/-- Uniform-norm mixed-modulus approximation bound for `gbsOp` on `triangle a` under Bögel
continuity on `boundingSquare a`. -/
theorem supNormOn_gbsOp_sub_le {a m : ℝ} (ha : 0 ≤ a) {ξ : ℝ → ℝ} (hξ : InActivationClass m ξ)
    {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) {F : ℝ × ℝ → ℝ}
    (hF : IsBogelContinuousOn (boundingSquare a) F) :
    supNormOn (triangle a) (fun p ↦ gbsOp a m ξ n₁ n₂ F p - F p) ≤
      mixedModulus (boundingSquare a) F (a / (n₁ : ℝ)) (a / (n₂ : ℝ)) :=
  supNormOn_le (triangle_nonempty ha) fun _ hp ↦ abs_gbsOp_sub_le hξ hn₁ hn₂ hF hp

/-- Uniform convergence of `gbsOp a m ξ (n + 1) (n + 1) F` to `F` on `triangle a` as `n → ∞`
for `F` Bögel continuous on `boundingSquare a`. -/
theorem tendsto_supNormOn_gbsOp_sub_zero {a m : ℝ} (ha : 0 ≤ a) {ξ : ℝ → ℝ}
    (hξ : InActivationClass m ξ) {F : ℝ × ℝ → ℝ}
    (hF : IsBogelContinuousOn (boundingSquare a) F) :
    Tendsto (fun n : ℕ ↦
      supNormOn (triangle a) (fun p ↦ gbsOp a m ξ (n + 1) (n + 1) F p - F p))
      atTop (𝓝 0) := by
  have hd : Tendsto (fun n : ℕ ↦ a / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_div_add_one_zero a
  have hF_rect : IsBogelContinuousOn (Icc 0 a ×ˢ Icc 0 a) F := by rwa [← boundingSquare_def]
  have hmod : Tendsto (fun n : ℕ ↦
      mixedModulus (boundingSquare a) F
        (a / ((n + 1 : ℕ) : ℝ)) (a / ((n + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
    rw [boundingSquare_def]
    exact tendsto_mixedModulus_rect_zero hF_rect hd hd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmod
    (fun n ↦ supNormOn_nonneg (triangle a) _)
    (fun n ↦ supNormOn_gbsOp_sub_le ha hξ (Nat.le_add_left 1 n) (Nat.le_add_left 1 n) hF)

private theorem paramOpX_counterexampleFn_eval :
    paramOpX 1 (1 / 2) sigmaR 1 counterexampleFn (2 / 5, 2 / 5) = 0 := by
  have hp₀ : ((2 / 5 : ℝ), (2 / 5 : ℝ)) ∈ triangle 1 := by rw [mem_triangle_iff]; norm_num
  have hne1 : (((2 / 5 : ℝ), (2 / 5 : ℝ)) : ℝ × ℝ) ≠ (0, 1) := by
    intro h; have := congrArg Prod.fst h; norm_num at this
  rw [paramOpX_of_ne hne1]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk_le : k ≤ 1 := by rw [Finset.mem_range] at hk; omega
  rw [counterexampleFn_eq_zero_on_triangle (nodeX_pair_mem_triangle hp₀ le_rfl hk_le), zero_mul]

private theorem paramOpY_counterexampleFn_eval :
    paramOpY 1 (1 / 2) sigmaR 1 counterexampleFn (2 / 5, 2 / 5) = 0 := by
  have hp₀ : ((2 / 5 : ℝ), (2 / 5 : ℝ)) ∈ triangle 1 := by rw [mem_triangle_iff]; norm_num
  have hne2 : (((2 / 5 : ℝ), (2 / 5 : ℝ)) : ℝ × ℝ) ≠ (1, 0) := by
    intro h; have := congrArg Prod.snd h; norm_num at this
  rw [paramOpY_of_ne hne2]
  refine Finset.sum_eq_zero fun l hl ↦ ?_
  have hl_le : l ≤ 1 := by rw [Finset.mem_range] at hl; omega
  rw [counterexampleFn_eq_zero_on_triangle (nodeY_pair_mem_triangle hp₀ le_rfl hl_le), zero_mul]

/-- Counterexample showing that `IsBogelContinuousOn (triangle 1) F` and `mixedModulus` restricted
to `triangle 1` do not bound `supNormOn (triangle 1) (gbsOp 1 (1 / 2) sigmaR 1 1 F - F)`:
for `F(x, y) = max(0, x + y - 1)`, `F` is globally continuous (hence Bögel continuous on
`triangle 1`) and vanishes identically on `triangle 1` so `mixedModulus (triangle 1) F 1 1 = 0`,
while `|gbsOp 1 (1 / 2) sigmaR 1 1 F (2 / 5, 2 / 5) - F (2 / 5, 2 / 5)| = 4 / 45`. -/
theorem exists_bogelContinuousOn_triangle_gbsOp_gt_mixedModulus :
    ∃ F : ℝ × ℝ → ℝ,
      Continuous F ∧ IsBogelContinuousOn (triangle 1) F ∧
      (∀ p ∈ triangle 1, F p = 0) ∧
      mixedModulus (triangle 1) F (1 / (1 : ℝ)) (1 / (1 : ℝ)) = 0 ∧
      ((2 / 5 : ℝ), (2 / 5 : ℝ)) ∈ triangle 1 ∧
      |gbsOp 1 (1 / 2) sigmaR 1 1 F (2 / 5, 2 / 5) - F (2 / 5, 2 / 5)| = 4 / 45 ∧
      mixedModulus (triangle 1) F (1 / (1 : ℝ)) (1 / (1 : ℝ)) <
        supNormOn (triangle 1) (fun p ↦ gbsOp 1 (1 / 2) sigmaR 1 1 F p - F p) := by
  have hp₀ : ((2 / 5 : ℝ), (2 / 5 : ℝ)) ∈ triangle 1 := by rw [mem_triangle_iff]; norm_num
  have hmod0 : mixedModulus (triangle 1) counterexampleFn (1 / (1 : ℝ)) (1 / (1 : ℝ)) = 0 :=
    mixedModulus_eq_zero_of_eq_on_zero
      (fun _ hp ↦ counterexampleFn_eq_zero_on_triangle hp) _ _
  have herr : |gbsOp 1 (1 / 2) sigmaR 1 1 counterexampleFn (2 / 5, 2 / 5) -
      counterexampleFn (2 / 5, 2 / 5)| = 4 / 45 := by
    rw [gbsOp_def, paramOpX_counterexampleFn_eval, paramOpY_counterexampleFn_eval,
      bivariateOp_counterexampleFn_eval, counterexampleFn_eq_zero_on_triangle hp₀]
    norm_num
  have hbdd : BddAbove
      ((fun p ↦ |gbsOp 1 (1 / 2) sigmaR 1 1 counterexampleFn p - counterexampleFn p|) ''
        triangle 1) :=
    bddAbove_triangle_gbsOp_sub sigmaR_inActivationClass le_rfl le_rfl
      (Continuous.isBogelContinuousOn continuous_counterexampleFn)
  refine ⟨counterexampleFn, continuous_counterexampleFn,
    Continuous.isBogelContinuousOn continuous_counterexampleFn,
    fun _ hp ↦ counterexampleFn_eq_zero_on_triangle hp, hmod0, hp₀, herr, ?_⟩
  rw [hmod0]
  calc
    (0 : ℝ) < 4 / 45 := by norm_num
    _ = |gbsOp 1 (1 / 2) sigmaR 1 1 counterexampleFn (2 / 5, 2 / 5) -
          counterexampleFn (2 / 5, 2 / 5)| := herr.symm
    _ ≤ supNormOn (triangle 1)
          (fun p ↦ gbsOp 1 (1 / 2) sigmaR 1 1 counterexampleFn p - counterexampleFn p) :=
        le_supNormOn hp₀ hbdd

/-! ### Trigonometric and Gaussian target function instantiations -/

/-- Additive-separable trigonometric target function `F(x, y) = sin(10x) + cos(5y)`. -/
noncomputable def targetTrig (p : ℝ × ℝ) : ℝ :=
  Real.sin (10 * p.1) + Real.cos (5 * p.2)

/-- Unfolding identity for `targetTrig`. -/
theorem targetTrig_def (p : ℝ × ℝ) :
    targetTrig p = Real.sin (10 * p.1) + Real.cos (5 * p.2) := by
  rfl

/-- Global continuity of `targetTrig`. -/
theorem continuous_targetTrig : Continuous targetTrig := by
  unfold targetTrig
  exact (Real.continuous_sin.comp (continuous_const.mul continuous_fst)).add
    (Real.continuous_cos.comp (continuous_const.mul continuous_snd))

/-- Bögel continuity of `targetTrig` on every subset `X ⊆ ℝ × ℝ`. -/
theorem targetTrig_isBogelContinuousOn (X : Set (ℝ × ℝ)) :
    IsBogelContinuousOn X targetTrig :=
  isBogelContinuousOn_add_sep X (fun x ↦ Real.sin (10 * x)) (fun y ↦ Real.cos (5 * y))

/-- Vanishing of `mixedModulus` for the additive-separable target `targetTrig` on every domain `X`
and at all scales `(δ₁, δ₂)`. -/
@[simp]
theorem mixedModulus_targetTrig_eq_zero (X : Set (ℝ × ℝ)) (δ₁ δ₂ : ℝ) :
    mixedModulus X targetTrig δ₁ δ₂ = 0 :=
  mixedModulus_add_sep_eq_zero X (fun x ↦ Real.sin (10 * x)) (fun y ↦ Real.cos (5 * y)) δ₁ δ₂

/-- Exact reproduction of `targetTrig` across `triangle a` by `gbsOp` for any activation
`ξ ∈ 𝒜(m)` and `1 ≤ n₁, n₂`. -/
theorem gbsOp_targetTrig_eq {a m : ℝ} {ξ : ℝ → ℝ} (hξ : InActivationClass m ξ) {n₁ n₂ : ℕ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) {p : ℝ × ℝ} (hp : p ∈ triangle a) :
    gbsOp a m ξ n₁ n₂ targetTrig p = targetTrig p :=
  gbsOp_add_sep_eq hξ hn₁ hn₂ (fun x ↦ Real.sin (10 * x)) (fun y ↦ Real.cos (5 * y)) hp

/-- Specialization of `gbsOp_targetTrig_eq` to Yu's smooth quintic ramp activation `rhoR`. -/
theorem gbsOp_rhoR_targetTrig_eq {a : ℝ} {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    {p : ℝ × ℝ} (hp : p ∈ triangle a) :
    gbsOp a (1 / 2) rhoR n₁ n₂ targetTrig p = targetTrig p :=
  gbsOp_targetTrig_eq rhoR_inActivationClass hn₁ hn₂ hp

/-- Specialization of `gbsOp_targetTrig_eq` to Costarelli's piecewise-linear ramp `sigmaR`. -/
theorem gbsOp_sigmaR_targetTrig_eq {a : ℝ} {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    {p : ℝ × ℝ} (hp : p ∈ triangle a) :
    gbsOp a (1 / 2) sigmaR n₁ n₂ targetTrig p = targetTrig p :=
  gbsOp_targetTrig_eq sigmaR_inActivationClass hn₁ hn₂ hp

/-- Specialization of `gbsOp_targetTrig_eq` to the unit-width ramp activation `sigmaUnit`. -/
theorem gbsOp_sigmaUnit_targetTrig_eq {a : ℝ} {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    {p : ℝ × ℝ} (hp : p ∈ triangle a) :
    gbsOp a 1 sigmaUnit n₁ n₂ targetTrig p = targetTrig p :=
  gbsOp_targetTrig_eq sigmaUnit_inActivationClass hn₁ hn₂ hp

/-- Non-separable Gaussian target function
`F(x, y) = -(1/7) exp(-(81/16) ((x - 1/5)^2 + (y - 3/10)^2))`. -/
noncomputable def targetGauss (p : ℝ × ℝ) : ℝ :=
  -(1 / 7) * Real.exp (-(81 / 16) * ((p.1 - 1 / 5) ^ 2 + (p.2 - 3 / 10) ^ 2))

/-- Unfolding identity for `targetGauss`. -/
theorem targetGauss_def (p : ℝ × ℝ) :
    targetGauss p =
      -(1 / 7) * Real.exp (-(81 / 16) * ((p.1 - 1 / 5) ^ 2 + (p.2 - 3 / 10) ^ 2)) := by
  rfl

/-- Global continuity of `targetGauss`. -/
theorem continuous_targetGauss : Continuous targetGauss := by
  unfold targetGauss
  exact continuous_const.mul (Real.continuous_exp.comp
    (continuous_const.mul (((continuous_fst.sub continuous_const).pow 2).add
      ((continuous_snd.sub continuous_const).pow 2))))

/-- Bögel continuity of `targetGauss` on `boundingSquare a`. -/
theorem targetGauss_isBogelContinuousOn (a : ℝ) :
    IsBogelContinuousOn (boundingSquare a) targetGauss :=
  Continuous.isBogelContinuousOn continuous_targetGauss

/-- Strict non-additivity witness for `targetGauss`: its Bögel mixed difference between `(0, 0)`
and its peak center `(1 / 5, 3 / 10)` is nonzero (strictly negative). -/
theorem mixedDiff_targetGauss_ne_zero :
    mixedDiff targetGauss (0, 0) (1 / 5, 3 / 10) ≠ 0 := by
  let u : ℝ := Real.exp (-(81 / 400))
  let v : ℝ := Real.exp (-(729 / 1600))
  have hu_lt : u < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hv_lt : v < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have h11 : targetGauss (1 / 5, 3 / 10) = -(1 / 7) := by rw [targetGauss_def]; norm_num
  have h01 : targetGauss (0, 3 / 10) = -(1 / 7) * u := by rw [targetGauss_def]; congr 2; norm_num
  have h10 : targetGauss (1 / 5, 0) = -(1 / 7) * v := by rw [targetGauss_def]; congr 2; norm_num
  have h00 : targetGauss (0, 0) = -(1 / 7) * (u * v) := by
    rw [targetGauss_def]
    have hexp : (-(81 / 16 : ℝ)) * (((0 : ℝ) - 1 / 5) ^ 2 + ((0 : ℝ) - 3 / 10) ^ 2) =
        (-(81 / 400 : ℝ)) + (-(729 / 1600 : ℝ)) := by norm_num
    rw [hexp, Real.exp_add]
  have hfac : mixedDiff targetGauss (0, 0) (1 / 5, 3 / 10) =
      -(1 / 7) * ((1 - u) * (1 - v)) := by
    rw [mixedDiff_def]
    dsimp only
    rw [h11, h01, h10, h00]
    ring
  have hpos : 0 < (1 - u) * (1 - v) := mul_pos (by linarith) (by linarith)
  rw [hfac]
  linarith

/-- Strict positivity of `mixedModulus (boundingSquare 1) targetGauss 1 1`, confirming that
`targetGauss` is genuinely non-additive on the unit domain. -/
theorem mixedModulus_targetGauss_pos :
    0 < mixedModulus (boundingSquare 1) targetGauss 1 1 := by
  have hp : ((0 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have hq : ((1 / 5 : ℝ), (3 / 10 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have hle : |mixedDiff targetGauss (0, 0) (1 / 5, 3 / 10)| ≤
      mixedModulus (boundingSquare 1) targetGauss 1 1 := by
    rw [boundingSquare_def]
    exact abs_mixedDiff_le_mixedModulus_rect
      (Continuous.isBogelContinuousOn continuous_targetGauss) hp hq (by norm_num) (by norm_num)
  exact (abs_pos.mpr mixedDiff_targetGauss_ne_zero).trans_le hle

/-- Comprehensive intended-domain specialization on `(targetGauss, rhoR)` for `0 < a`, proving
nonempty interior `(a / 3, a / 3) ∈ interior (triangle a)`, exact boundary interpolation,
bivariate-modulus and mixed-modulus error bounds both at `n₁ = n₂ = 15` and for arbitrary
`1 ≤ n₁, n₂`, and uniform convergence of `bivariateOp` and `gbsOp` on `triangle a`. -/
theorem targetGauss_rhoR_summary {a : ℝ} (ha : 0 < a) :
    (a / 3, a / 3) ∈ interior (triangle a) ∧
    (∀ p ∈ frontier (triangle a), gbsOp a (1 / 2) rhoR 15 15 targetGauss p = targetGauss p) ∧
    supNormOn (triangle a) (fun p ↦ targetGauss p - bivariateOp a (1 / 2) rhoR 15 15 targetGauss p)
      ≤ bivariateModulus (boundingSquare a) targetGauss (a / 15) (a / 15) ∧
    supNormOn (triangle a) (fun p ↦ gbsOp a (1 / 2) rhoR 15 15 targetGauss p - targetGauss p)
      ≤ mixedModulus (boundingSquare a) targetGauss (a / 15) (a / 15) ∧
    (∀ ⦃n₁ n₂ : ℕ⦄, 1 ≤ n₁ → 1 ≤ n₂ →
      (∀ p ∈ frontier (triangle a),
        gbsOp a (1 / 2) rhoR n₁ n₂ targetGauss p = targetGauss p) ∧
      supNormOn (triangle a)
        (fun p ↦ targetGauss p - bivariateOp a (1 / 2) rhoR n₁ n₂ targetGauss p) ≤
        bivariateModulus (boundingSquare a) targetGauss (a / (n₁ : ℝ)) (a / (n₂ : ℝ)) ∧
      supNormOn (triangle a)
        (fun p ↦ gbsOp a (1 / 2) rhoR n₁ n₂ targetGauss p - targetGauss p) ≤
        mixedModulus (boundingSquare a) targetGauss (a / (n₁ : ℝ)) (a / (n₂ : ℝ))) ∧
    Tendsto (fun n : ℕ ↦
      supNormOn (triangle a)
        (fun p ↦ targetGauss p - bivariateOp a (1 / 2) rhoR (n + 1) (n + 1) targetGauss p))
      atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦
      supNormOn (triangle a)
        (fun p ↦ gbsOp a (1 / 2) rhoR (n + 1) (n + 1) targetGauss p - targetGauss p))
      atTop (𝓝 0) := by
  have hint : (a / 3, a / 3) ∈ interior (triangle a) := by
    rw [interior_triangle]
    exact ⟨by linarith, by linarith, by linarith⟩
  have h15 : 1 ≤ (15 : ℕ) := by decide
  have hcont_sq : ContinuousOn targetGauss (boundingSquare a) :=
    continuous_targetGauss.continuousOn
  have hbogel_sq : IsBogelContinuousOn (boundingSquare a) targetGauss :=
    targetGauss_isBogelContinuousOn a
  refine ⟨hint,
    fun p hp ↦ gbsOp_eq_on_frontier rhoR_inActivationClass h15 h15 targetGauss hp,
    by simpa using supNormOn_sub_bivariateOp_le ha.le rhoR_inActivationClass h15 h15 hcont_sq,
    by simpa using supNormOn_gbsOp_sub_le ha.le rhoR_inActivationClass h15 h15 hbogel_sq,
    fun n₁ n₂ hn₁ hn₂ ↦ ⟨
      fun p hp ↦ gbsOp_eq_on_frontier rhoR_inActivationClass hn₁ hn₂ targetGauss hp,
      supNormOn_sub_bivariateOp_le ha.le rhoR_inActivationClass hn₁ hn₂ hcont_sq,
      supNormOn_gbsOp_sub_le ha.le rhoR_inActivationClass hn₁ hn₂ hbogel_sq⟩,
    tendsto_supNormOn_sub_bivariateOp_zero ha.le rhoR_inActivationClass hcont_sq,
    tendsto_supNormOn_gbsOp_sub_zero ha.le rhoR_inActivationClass hbogel_sq⟩

end Papers.arxiv_2410_02793
