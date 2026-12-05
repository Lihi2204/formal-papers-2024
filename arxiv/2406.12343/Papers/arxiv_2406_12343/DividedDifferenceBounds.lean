module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gobinda Rakshit, Shashank K. Shukla, Akshay
   S. Rane, "A note on improvement by iteration for the approximate solutions of second kind
   Fredholm integral equations with Green's kernels", arXiv:2406.12343v1,
   https://arxiv.org/abs/2406.12343, DOI: https://doi.org/10.1007/s41478-025-00882-0. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12343.ConfluentDividedDiff
public import Papers.arxiv_2406_12343.GreenLeibnizTwo
public import Papers.arxiv_2406_12343.PiecewiseInterpolation

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Divided-Difference Bounds and Iterated-Collocation Smoothing on `[0, 1]`

This module establishes the confluent divided-difference estimates for `K x` and the sharp
smoothing estimate for `K (I - P_n) x` associated with a Green's function type kernel `(κ₁, κ₂)`
and the `(2r + 1)`-point piecewise polynomial interpolatory projection `P_n` on `[0, 1]`:

1. **Domain compatibility**: subinterval-to-unit-interval agreement of `confluentDivDiff` at single
   and double trailing coalescences.
2. **Confluent divided-difference bounds on $K x$**: explicit constants
   `Papers.arxiv_2406_12343.greenDivDiffConstOne` ($C_4$) and
   `Papers.arxiv_2406_12343.greenDivDiffConstTwo`
   ($C_8$) yielding uniform $O(h^{-2r})$ bounds on $[\tau_j^0, \dots, \tau_j^{2r}, s] K x$
   (`1 ≤ α`) and $[\tau_j^0, \dots, \tau_j^{2r}, s, s] K x$ (`2 ≤ α`) across all $r \ge 0$.
3. **Cellwise mean-value nodal-orthogonality engine and $K(I - P_n)x$ smoothing**: general
   $O(h^{2r+2})$ bound
   `Papers.arxiv_2406_12343.norm_greenFredholmFromLpCLM_sub_le_of_confluentDivDiff`
   for $C^2([0, 1])$ inputs with bounded confluent divided differences, specialized to prove
   $\lVert K(I - P_n)x \rVert_\infty \le 2 C_1 \lVert x \rVert_{2r+2, \infty} h^{2r+2}$ for
   $x \in C^{2r+2}([0, 1])$.

## Main declarations

* `Papers.arxiv_2406_12343.confluentDivDiff_uniformSubinterval_append_singleton_eq`,
  `Papers.arxiv_2406_12343.confluentDivDiff_uniformSubinterval_append_pair_self_eq`.
* `Papers.arxiv_2406_12343.greenDivDiffConstOne`,
  `Papers.arxiv_2406_12343.greenDivDiffConstTwo`,
  `Papers.arxiv_2406_12343.abs_confluentDivDiff_greenFredholmCLM_singleton_le`,
  `Papers.arxiv_2406_12343.exists_abs_confluentDivDiff_greenFredholmCLM_singleton_le`,
  `Papers.arxiv_2406_12343.sSup_abs_confluentDivDiff_greenFredholmCLM_singleton_le`,
  `Papers.arxiv_2406_12343.exists_sSup_abs_confluentDivDiff_greenFredholmCLM_singleton_le`,
  `Papers.arxiv_2406_12343.abs_confluentDivDiff_greenFredholmCLM_pair_self_le`,
  `Papers.arxiv_2406_12343.exists_abs_confluentDivDiff_greenFredholmCLM_pair_self_le`,
  `Papers.arxiv_2406_12343.sSup_abs_confluentDivDiff_greenFredholmCLM_pair_self_le`,
  `Papers.arxiv_2406_12343.exists_sSup_abs_confluentDivDiff_greenFredholmCLM_pair_self_le`.
* `Papers.arxiv_2406_12343.norm_greenFredholmFromLpCLM_sub_le_of_confluentDivDiff`,
  `Papers.arxiv_2406_12343.norm_greenFredholmFromLpCLM_sub_piecewiseInterpProj_le`,
  `Papers.arxiv_2406_12343.isBigO_norm_greenFredholmFromLpCLM_sub_piecewiseInterpProj`,
  `Papers.arxiv_2406_12343.isBigO_greenFredholmFromLpCLM_sub_piecewiseInterpProj`.

## Source correspondence

* `GR-AR-SS_F.tex` (`arXiv:2406.12343v1`):
  - Subsection 2.2 (`\label{le1}`, lines 288–545): divided-difference bounds on
    $[\tau_j^0, \dots, \tau_j^{2r}, s] K x$ and $[\tau_j^0, \dots, \tau_j^{2r}, s, s] K x$.
  - Section 3 (`\label{p1}`, lines 572–659): sharp smoothing estimate
    $\lVert K(I - P_n)x \rVert_\infty \le 2 C_1 \lVert x \rVert_{2r+2, \infty} h^{2r+2}$.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter MeasureTheory Polynomial Set Topology
open scoped ENNReal Polynomial

namespace Papers.arxiv_2406_12343

open Lagrange

/-! ### 1. Domain compatibility and confluent divided-difference bounds on $K x$ -/
private lemma sSup_abs_derivWithin_eq_derivSupNormIcc_one (F : ℝ → ℝ) :
    sSup ((fun t ↦ |derivWithin F (Set.Icc (0 : ℝ) 1) t|) '' Set.Icc (0 : ℝ) 1) =
      derivSupNormIcc 1 F := by
  rw [derivSupNormIcc_def]
  simp only [iteratedDerivWithin_one]

private lemma uniqueDiffOn_uniformSubinterval (n : ℕ) (j : Fin n) :
    UniqueDiffOn ℝ (uniformSubinterval n j) := by
  rw [uniformSubinterval_def]
  exact uniqueDiffOn_Icc (uniformGridNode_lt_succ j.pos j.val)

private lemma derivWithin_uniformSubinterval_eq {n : ℕ} (j : Fin n) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F (Set.Icc (0 : ℝ) 1)) {y : ℝ} (hy : y ∈ uniformSubinterval n j) :
    derivWithin F (uniformSubinterval n j) y = derivWithin F (Set.Icc (0 : ℝ) 1) y := by
  have hsub := uniformSubinterval_subset_Icc n j
  exact ((hF.differentiableOn one_ne_zero y (hsub hy)).hasDerivWithinAt.mono hsub).derivWithin
    (uniqueDiffOn_uniformSubinterval n j y hy)

private lemma iteratedDerivWithin_two_uniformSubinterval_eq {n : ℕ} (j : Fin n) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 2 F (Set.Icc (0 : ℝ) 1)) {y : ℝ} (hy : y ∈ uniformSubinterval n j) :
    iteratedDerivWithin 2 F (uniformSubinterval n j) y =
      iteratedDerivWithin 2 F (Set.Icc (0 : ℝ) 1) y := by
  have h2 : (2 : WithTop ℕ∞) = ((1 + 1 : ℕ) : WithTop ℕ∞) := rfl
  obtain ⟨hF1, hF1'⟩ :=
    (contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin
      (uniqueDiffOn_Icc zero_lt_one)).mp (h2 ▸ hF)
  rw [iteratedDerivWithin_one] at hF1'
  have hcongr : Set.EqOn (derivWithin F (uniformSubinterval n j))
      (derivWithin F (Set.Icc (0 : ℝ) 1)) (uniformSubinterval n j) :=
    fun _ hz ↦ derivWithin_uniformSubinterval_eq j hF1 hz
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one,
    iteratedDerivWithin_succ, iteratedDerivWithin_one, derivWithin_congr hcongr (hcongr hy)]
  exact derivWithin_uniformSubinterval_eq j hF1' hy

/-- For any `F` of class $C^1([0, 1])$, the single-coalescence confluent divided difference at the
collocation nodes of `uniformSubinterval n j` plus `s` agrees between `uniformSubinterval n j` and
`Set.Icc (0 : ℝ) 1`. -/
theorem confluentDivDiff_uniformSubinterval_append_singleton_eq (n r : ℕ) (j : Fin n)
    {F : ℝ → ℝ} (hF : ContDiffOn ℝ 1 F (Set.Icc (0 : ℝ) 1)) (s : ℝ) :
    confluentDivDiff (uniformSubinterval n j) F
        (List.ofFn (collocationNode n r j) ++ [s]) =
      confluentDivDiff (Set.Icc (0 : ℝ) 1) F
        (List.ofFn (collocationNode n r j) ++ [s]) := by
  have hinj := injective_collocationNode n r j
  rw [confluentDivDiff_ofFn_append_singleton _ F hinj s,
    confluentDivDiff_ofFn_append_singleton _ F hinj s]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [confluentDivDiff_pair, confluentDivDiff_pair]
  split_ifs with hks
  · rw [derivWithin_uniformSubinterval_eq j hF (collocationNode_mem_uniformSubinterval n r j k)]
  · rfl

/-- For any `F` of class $C^2([0, 1])$ and `s ∈ uniformSubinterval n j`, the double-coalescence
confluent divided difference at the collocation nodes of `uniformSubinterval n j` plus `[s, s]`
agrees between `uniformSubinterval n j` and `Set.Icc (0 : ℝ) 1`. -/
theorem confluentDivDiff_uniformSubinterval_append_pair_self_eq (n r : ℕ) (j : Fin n)
    {F : ℝ → ℝ} (hF : ContDiffOn ℝ 2 F (Set.Icc (0 : ℝ) 1))
    {s : ℝ} (hs : s ∈ uniformSubinterval n j) :
    confluentDivDiff (uniformSubinterval n j) F
        (List.ofFn (collocationNode n r j) ++ [s, s]) =
      confluentDivDiff (Set.Icc (0 : ℝ) 1) F
        (List.ofFn (collocationNode n r j) ++ [s, s]) := by
  have hinj := injective_collocationNode n r j
  have hF1 : ContDiffOn ℝ 1 F (Set.Icc (0 : ℝ) 1) := hF.of_le (by norm_num)
  rw [confluentDivDiff_ofFn_append_pair_self _ F hinj s,
    confluentDivDiff_ofFn_append_pair_self _ F hinj s]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [confluentDivDiff_triple_self, confluentDivDiff_triple_self]
  split_ifs with hks
  · rw [iteratedDerivWithin_two_uniformSubinterval_eq j hF hs]
  · rw [derivWithin_uniformSubinterval_eq j hF1 hs]

private lemma abs_confluentDivDiff_collocationNode_append_le (n r : ℕ) (j : Fin n)
    (F : ℝ → ℝ) (ws : List ℝ) {M : ℝ} (hM_nn : 0 ≤ M)
    (hM : ∀ k : Fin (2 * r + 1),
      |confluentDivDiff (Set.Icc (0 : ℝ) 1) F (collocationNode n r j k :: ws)| ≤ M) :
    |confluentDivDiff (Set.Icc (0 : ℝ) 1) F
        (List.ofFn (collocationNode n r j) ++ ws)| ≤
      ((2 * r + 1 : ℕ) : ℝ) * ((2 * r : ℕ) : ℝ) ^ (2 * r) * M *
        ((meshStep n) ^ (2 * r))⁻¹ := by
  have hsum := abs_confluentDivDiff_ofFn_append_le (Set.Icc (0 : ℝ) 1) F
    (injective_collocationNode n r j) ws hM
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · refine hsum.trans ?_
    have huniv : (Finset.univ : Finset (Fin (2 * 0 + 1))) = {0} := rfl
    rw [huniv, Finset.sum_singleton]
    have hemp : ({0} : Finset (Fin 1)).erase 0 = ∅ := by simp
    change M / ∏ l ∈ ({0} : Finset (Fin 1)).erase 0, _ ≤ _
    rw [hemp]
    simp
  · have hh_pos : 0 < meshStep n := meshStep_pos j.pos
    have hr_pos : (0 : ℝ) < ((2 * r : ℕ) : ℝ) := by positivity
    let d : ℝ := meshStep n / ((2 * r : ℕ) : ℝ)
    have hd_pos : 0 < d := div_pos hh_pos hr_pos
    have hterm : ∀ k : Fin (2 * r + 1),
        M / ∏ l ∈ Finset.univ.erase k, |collocationNode n r j k - collocationNode n r j l| ≤
          ((2 * r : ℕ) : ℝ) ^ (2 * r) * M * ((meshStep n) ^ (2 * r))⁻¹ := fun k ↦ by
      have hcard : (Finset.univ.erase k).card = 2 * r := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
        omega
      have hprod_ge : d ^ (2 * r) ≤
          ∏ l ∈ Finset.univ.erase k, |collocationNode n r j k - collocationNode n r j l| := by
        calc d ^ (2 * r) = d ^ (Finset.univ.erase k).card := by rw [hcard]
          _ = ∏ _l ∈ Finset.univ.erase k, d := (Finset.prod_const d).symm
          _ ≤ ∏ l ∈ Finset.univ.erase k, |collocationNode n r j k - collocationNode n r j l| := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ hd_pos.le) fun l hl ↦ ?_
            have hkl : k ≠ l := (Finset.mem_erase.mp hl).1.symm
            simpa [d] using div_le_abs_collocationNode_sub hr j hkl
      have hdiv : M / ∏ l ∈ Finset.univ.erase k,
            |collocationNode n r j k - collocationNode n r j l| ≤ M / d ^ (2 * r) :=
        div_le_div_of_nonneg_left hM_nn (pow_pos hd_pos _) hprod_ge
      refine hdiv.trans_eq ?_
      have hh_ne : (meshStep n) ^ (2 * r) ≠ 0 := (pow_pos hh_pos _).ne'
      have hr_ne : ((2 * r : ℕ) : ℝ) ^ (2 * r) ≠ 0 := (pow_pos hr_pos _).ne'
      dsimp [d]
      rw [div_pow]
      field_simp [hh_ne, hr_ne]
    calc |confluentDivDiff (Set.Icc (0 : ℝ) 1) F
            (List.ofFn (collocationNode n r j) ++ ws)|
        ≤ ∑ _k : Fin (2 * r + 1),
            ((2 * r : ℕ) : ℝ) ^ (2 * r) * M * ((meshStep n) ^ (2 * r))⁻¹ :=
          hsum.trans (Finset.sum_le_sum fun k _ ↦ hterm k)
      _ = ((2 * r + 1 : ℕ) : ℝ) * ((2 * r : ℕ) : ℝ) ^ (2 * r) * M *
            ((meshStep n) ^ (2 * r))⁻¹ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring

/-- Explicit constant `(2r + 1) (2r)^{2r} C₁` governing the single-coalescence divided-difference
bound on `K x` over `[t_{j-1}, t_j]`. -/
def greenDivDiffConstOne (κ₁ κ₂ : ℝ × ℝ → ℝ) (r : ℕ) : ℝ :=
  ((2 * r + 1 : ℕ) : ℝ) * ((2 * r : ℕ) : ℝ) ^ (2 * r) * greenConstC1 κ₁ κ₂

/-- Definitional formula for `Papers.arxiv_2406_12343.greenDivDiffConstOne`. -/
theorem greenDivDiffConstOne_def (κ₁ κ₂ : ℝ × ℝ → ℝ) (r : ℕ) :
    greenDivDiffConstOne κ₁ κ₂ r =
      ((2 * r + 1 : ℕ) : ℝ) * ((2 * r : ℕ) : ℝ) ^ (2 * r) * greenConstC1 κ₁ κ₂ :=
  rfl

/-- `greenDivDiffConstOne κ₁ κ₂ r` is always nonnegative. -/
theorem greenDivDiffConstOne_nonneg (κ₁ κ₂ : ℝ × ℝ → ℝ) (r : ℕ) :
    0 ≤ greenDivDiffConstOne κ₁ κ₂ r := by
  rw [greenDivDiffConstOne_def]
  exact mul_nonneg (by positivity) (greenConstC1_nonneg κ₁ κ₂)

/-- Pointwise single-coalescence divided-difference bound on `K x`: for any `C^α` Green kernel with
`1 ≤ α`, any `r : ℕ`, any cell `j : Fin n`, any `x ∈ C([0, 1], ℝ)`, and any `s ∈ [0, 1]`,
`|[τ_j^0, …, τ_j^{2r}, s] (K x)| ≤ greenDivDiffConstOne κ₁ κ₂ r * ‖x‖ * (h^{2r})⁻¹`. -/
theorem abs_confluentDivDiff_greenFredholmCLM_singleton_le {α : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreenKernel α κ₁ κ₂) (hα : 1 ≤ α) (n r : ℕ) (j : Fin n)
    (x : C(Set.Icc (0 : ℝ) 1, ℝ)) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    |confluentDivDiff (Set.Icc (0 : ℝ) 1)
        (Set.IccExtend zero_le_one (greenFredholmCLM κ₁ κ₂ hκ.of_ge x))
        (List.ofFn (collocationNode n r j) ++ [s])| ≤
      greenDivDiffConstOne κ₁ κ₂ r * ‖x‖ * ((meshStep n) ^ (2 * r))⁻¹ := by
  let F := Set.IccExtend zero_le_one (greenFredholmCLM κ₁ κ₂ hκ.of_ge x)
  have hF : ContDiffOn ℝ 1 F (Set.Icc (0 : ℝ) 1) := contDiffOn_one_greenFredholmCLM hκ hα x
  have hM_nn : 0 ≤ greenConstC1 κ₁ κ₂ * ‖x‖ :=
    mul_nonneg (greenConstC1_nonneg κ₁ κ₂) (norm_nonneg x)
  have hpair : ∀ k : Fin (2 * r + 1),
      |confluentDivDiff (Set.Icc (0 : ℝ) 1) F [collocationNode n r j k, s]| ≤
        greenConstC1 κ₁ κ₂ * ‖x‖ := fun k ↦ by
    refine (abs_confluentDivDiff_pair_le zero_lt_one hF
      (collocationNode_mem_Icc n r j k) hs).trans ?_
    rw [sSup_abs_derivWithin_eq_derivSupNormIcc_one]
    exact derivSupNormIcc_one_greenFredholmCLM_le hκ hα x
  refine (abs_confluentDivDiff_collocationNode_append_le n r j F [s] hM_nn hpair).trans_eq ?_
  rw [greenDivDiffConstOne_def]
  ring

/-- Supremum single-coalescence divided-difference bound over `s ∈ uniformSubinterval n j` with
explicit constant `greenDivDiffConstOne κ₁ κ₂ r`. -/
theorem sSup_abs_confluentDivDiff_greenFredholmCLM_singleton_le {α : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreenKernel α κ₁ κ₂) (hα : 1 ≤ α) (n r : ℕ) (j : Fin n)
    (x : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    sSup ((fun s ↦ |confluentDivDiff (Set.Icc (0 : ℝ) 1)
          (Set.IccExtend zero_le_one (greenFredholmCLM κ₁ κ₂ hκ.of_ge x))
          (List.ofFn (collocationNode n r j) ++ [s])|) '' uniformSubinterval n j) ≤
      greenDivDiffConstOne κ₁ κ₂ r * ‖x‖ * ((meshStep n) ^ (2 * r))⁻¹ := by
  refine csSup_le ⟨_, uniformMidpoint n j, uniformMidpoint_mem_uniformSubinterval n j, rfl⟩ ?_
  rintro _ ⟨s, hs, rfl⟩
  exact abs_confluentDivDiff_greenFredholmCLM_singleton_le hκ hα n r j x
    (uniformSubinterval_subset_Icc n j hs)

/-- Uniform pointwise $O(h^{-2r})$ bound on $[\tau_j^0, \dots, \tau_j^{2r}, s] K x$ for all
`0 < n`, `j : Fin n`, `x ∈ C([0, 1], ℝ)`, and `s ∈ uniformSubinterval n j`. -/
theorem exists_abs_confluentDivDiff_greenFredholmCLM_singleton_le {α : ℕ}
    {κ₁ κ₂ : ℝ × ℝ → ℝ} (hκ : IsGreenKernel α κ₁ κ₂) (hα : 1 ≤ α) (r : ℕ) :
    ∃ C₄ ≥ 0, ∀ {n : ℕ}, 0 < n → ∀ (j : Fin n) (x : C(Set.Icc (0 : ℝ) 1, ℝ)),
      ∀ s ∈ uniformSubinterval n j,
        |confluentDivDiff (Set.Icc (0 : ℝ) 1)
            (Set.IccExtend zero_le_one (greenFredholmCLM κ₁ κ₂ hκ.of_ge x))
            (List.ofFn (collocationNode n r j) ++ [s])| ≤
          C₄ * ‖x‖ * ((meshStep n) ^ (2 * r))⁻¹ :=
  ⟨greenDivDiffConstOne κ₁ κ₂ r, greenDivDiffConstOne_nonneg κ₁ κ₂ r, fun _ j x _ hs ↦
    abs_confluentDivDiff_greenFredholmCLM_singleton_le hκ hα _ r j x
      (uniformSubinterval_subset_Icc _ j hs)⟩

/-- Uniform $O(h^{-2r})$ supremum bound on $[\tau_j^0, \dots, \tau_j^{2r}, s] K x$ across
`s ∈ uniformSubinterval n j`, with constant independent of `n`, `j`, and `x`. -/
theorem exists_sSup_abs_confluentDivDiff_greenFredholmCLM_singleton_le {α : ℕ}
    {κ₁ κ₂ : ℝ × ℝ → ℝ} (hκ : IsGreenKernel α κ₁ κ₂) (hα : 1 ≤ α) (r : ℕ) :
    ∃ C₄ ≥ 0, ∀ (n : ℕ) (j : Fin n) (x : C(Set.Icc (0 : ℝ) 1, ℝ)),
      sSup ((fun s ↦ |confluentDivDiff (Set.Icc (0 : ℝ) 1)
            (Set.IccExtend zero_le_one (greenFredholmCLM κ₁ κ₂ hκ.of_ge x))
            (List.ofFn (collocationNode n r j) ++ [s])|) '' uniformSubinterval n j) ≤
        C₄ * ‖x‖ * ((meshStep n) ^ (2 * r))⁻¹ :=
  ⟨greenDivDiffConstOne κ₁ κ₂ r, greenDivDiffConstOne_nonneg κ₁ κ₂ r, fun n j x ↦
    sSup_abs_confluentDivDiff_greenFredholmCLM_singleton_le hκ hα n r j x⟩

/-- Explicit constant `(3 / 2) (2r + 1) (2r)^{2r} C₁` governing the double-coalescence
divided-difference bound on `K x` over `[t_{j-1}, t_j]`. -/
def greenDivDiffConstTwo (κ₁ κ₂ : ℝ × ℝ → ℝ) (r : ℕ) : ℝ :=
  (3 / 2 : ℝ) * ((2 * r + 1 : ℕ) : ℝ) * ((2 * r : ℕ) : ℝ) ^ (2 * r) * greenConstC1 κ₁ κ₂

/-- Definitional formula for `Papers.arxiv_2406_12343.greenDivDiffConstTwo`. -/
theorem greenDivDiffConstTwo_def (κ₁ κ₂ : ℝ × ℝ → ℝ) (r : ℕ) :
    greenDivDiffConstTwo κ₁ κ₂ r =
      (3 / 2 : ℝ) * ((2 * r + 1 : ℕ) : ℝ) * ((2 * r : ℕ) : ℝ) ^ (2 * r) * greenConstC1 κ₁ κ₂ :=
  rfl

/-- `greenDivDiffConstTwo κ₁ κ₂ r` is always nonnegative. -/
theorem greenDivDiffConstTwo_nonneg (κ₁ κ₂ : ℝ × ℝ → ℝ) (r : ℕ) :
    0 ≤ greenDivDiffConstTwo κ₁ κ₂ r := by
  rw [greenDivDiffConstTwo_def]
  exact mul_nonneg (by positivity) (greenConstC1_nonneg κ₁ κ₂)

/-- Pointwise double-coalescence divided-difference bound on `K x`: for any `C^α` Green kernel with
`2 ≤ α`, any `r : ℕ`, any cell `j : Fin n`, any `x ∈ C([0, 1], ℝ)`, and any `s ∈ [0, 1]`,
`|[τ_j^0, …, τ_j^{2r}, s, s] (K x)| ≤ greenDivDiffConstTwo κ₁ κ₂ r * ‖x‖ * (h^{2r})⁻¹`. -/
theorem abs_confluentDivDiff_greenFredholmCLM_pair_self_le {α : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreenKernel α κ₁ κ₂) (hα : 2 ≤ α) (n r : ℕ) (j : Fin n)
    (x : C(Set.Icc (0 : ℝ) 1, ℝ)) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    |confluentDivDiff (Set.Icc (0 : ℝ) 1)
        (Set.IccExtend zero_le_one (greenFredholmCLM κ₁ κ₂ hκ.of_ge x))
        (List.ofFn (collocationNode n r j) ++ [s, s])| ≤
      greenDivDiffConstTwo κ₁ κ₂ r * ‖x‖ * ((meshStep n) ^ (2 * r))⁻¹ := by
  let F := Set.IccExtend zero_le_one (greenFredholmCLM κ₁ κ₂ hκ.of_ge x)
  have hF : ContDiffOn ℝ 2 F (Set.Icc (0 : ℝ) 1) := contDiffOn_two_greenFredholmCLM hκ hα x
  have hM_nn : 0 ≤ (3 / 2 : ℝ) * greenConstC1 κ₁ κ₂ * ‖x‖ :=
    mul_nonneg (mul_nonneg (by norm_num) (greenConstC1_nonneg κ₁ κ₂)) (norm_nonneg x)
  have htriple : ∀ k : Fin (2 * r + 1),
      |confluentDivDiff (Set.Icc (0 : ℝ) 1) F [collocationNode n r j k, s, s]| ≤
        (3 / 2 : ℝ) * greenConstC1 κ₁ κ₂ * ‖x‖ := fun k ↦ by
    have h1 := abs_confluentDivDiff_triple_self_le zero_lt_one hF
      (collocationNode_mem_Icc n r j k) hs
    rw [← derivSupNormIcc_def 2 F] at h1
    have h2 := derivSupNormIcc_two_greenFredholmCLM_le hκ hα x
    linarith
  refine (abs_confluentDivDiff_collocationNode_append_le n r j F [s, s] hM_nn htriple).trans_eq ?_
  rw [greenDivDiffConstTwo_def]
  ring

/-- Supremum double-coalescence divided-difference bound over `s ∈ uniformSubinterval n j` with
explicit constant `greenDivDiffConstTwo κ₁ κ₂ r`. -/
theorem sSup_abs_confluentDivDiff_greenFredholmCLM_pair_self_le {α : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreenKernel α κ₁ κ₂) (hα : 2 ≤ α) (n r : ℕ) (j : Fin n)
    (x : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    sSup ((fun s ↦ |confluentDivDiff (Set.Icc (0 : ℝ) 1)
          (Set.IccExtend zero_le_one (greenFredholmCLM κ₁ κ₂ hκ.of_ge x))
          (List.ofFn (collocationNode n r j) ++ [s, s])|) '' uniformSubinterval n j) ≤
      greenDivDiffConstTwo κ₁ κ₂ r * ‖x‖ * ((meshStep n) ^ (2 * r))⁻¹ := by
  refine csSup_le ⟨_, uniformMidpoint n j, uniformMidpoint_mem_uniformSubinterval n j, rfl⟩ ?_
  rintro _ ⟨s, hs, rfl⟩
  exact abs_confluentDivDiff_greenFredholmCLM_pair_self_le hκ hα n r j x
    (uniformSubinterval_subset_Icc n j hs)

/-- Uniform pointwise $O(h^{-2r})$ bound on $[\tau_j^0, \dots, \tau_j^{2r}, s, s] K x$ for all
`0 < n`, `j : Fin n`, `x ∈ C([0, 1], ℝ)`, and `s ∈ uniformSubinterval n j`. -/
theorem exists_abs_confluentDivDiff_greenFredholmCLM_pair_self_le {α : ℕ}
    {κ₁ κ₂ : ℝ × ℝ → ℝ} (hκ : IsGreenKernel α κ₁ κ₂) (hα : 2 ≤ α) (r : ℕ) :
    ∃ C₈ ≥ 0, ∀ {n : ℕ}, 0 < n → ∀ (j : Fin n) (x : C(Set.Icc (0 : ℝ) 1, ℝ)),
      ∀ s ∈ uniformSubinterval n j,
        |confluentDivDiff (Set.Icc (0 : ℝ) 1)
            (Set.IccExtend zero_le_one (greenFredholmCLM κ₁ κ₂ hκ.of_ge x))
            (List.ofFn (collocationNode n r j) ++ [s, s])| ≤
          C₈ * ‖x‖ * ((meshStep n) ^ (2 * r))⁻¹ :=
  ⟨greenDivDiffConstTwo κ₁ κ₂ r, greenDivDiffConstTwo_nonneg κ₁ κ₂ r, fun _ j x _ hs ↦
    abs_confluentDivDiff_greenFredholmCLM_pair_self_le hκ hα _ r j x
      (uniformSubinterval_subset_Icc _ j hs)⟩

/-- Uniform $O(h^{-2r})$ supremum bound on $[\tau_j^0, \dots, \tau_j^{2r}, s, s] K x$ across
`s ∈ uniformSubinterval n j`, with constant independent of `n`, `j`, and `x`. -/
theorem exists_sSup_abs_confluentDivDiff_greenFredholmCLM_pair_self_le {α : ℕ}
    {κ₁ κ₂ : ℝ × ℝ → ℝ} (hκ : IsGreenKernel α κ₁ κ₂) (hα : 2 ≤ α) (r : ℕ) :
    ∃ C₈ ≥ 0, ∀ (n : ℕ) (j : Fin n) (x : C(Set.Icc (0 : ℝ) 1, ℝ)),
      sSup ((fun s ↦ |confluentDivDiff (Set.Icc (0 : ℝ) 1)
            (Set.IccExtend zero_le_one (greenFredholmCLM κ₁ κ₂ hκ.of_ge x))
            (List.ofFn (collocationNode n r j) ++ [s, s])|) '' uniformSubinterval n j) ≤
        C₈ * ‖x‖ * ((meshStep n) ^ (2 * r))⁻¹ :=
  ⟨greenDivDiffConstTwo κ₁ κ₂ r, greenDivDiffConstTwo_nonneg κ₁ κ₂ r, fun n j x ↦
    sSup_abs_confluentDivDiff_greenFredholmCLM_pair_self_le hκ hα n r j x⟩

/-! ### 2. Cellwise mean-value nodal-orthogonality engine and smoothing bound for $K(I - P_n)x$ -/

/-- Almost-everywhere cellwise Newton remainder expansion of
`continuousToLpInftyIcc y - piecewiseInterpProj n r (continuousToLpInftyIcc y)` on
`uniformSubinterval n j`. -/
theorem ae_eq_sub_piecewiseInterpProj_nodalPoly_mul {n r : ℕ} (j : Fin n)
    (y : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    ∀ᵐ t ∂(volume.restrict (uniformSubinterval n j)),
      (continuousToLpInftyIcc y - piecewiseInterpProj n r (continuousToLpInftyIcc y)) t =
        nodalPoly n r j t *
          confluentDivDiff (Set.Icc (0 : ℝ) 1) (Set.IccExtend zero_le_one y)
            (List.ofFn (collocationNode n r j) ++ [t]) := by
  let yExt := Set.IccExtend zero_le_one y
  have hsub := uniformSubinterval_subset_Icc n j
  have hy_ae : ∀ᵐ t ∂(volume.restrict (uniformSubinterval n j)),
      continuousToLpInftyIcc y t = yExt t :=
    (coeFn_continuousToLpInftyIcc y).filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
  have hproj_ae := ae_eq_piecewiseInterpProj_of_continuousOn (r := r) j
    y.continuous.Icc_extend'.continuousOn hy_ae
  have hdiff_ae := (Lp.coeFn_sub (continuousToLpInftyIcc y)
    (piecewiseInterpProj n r (continuousToLpInftyIcc y))).filter_mono
      (ae_mono (Measure.restrict_mono hsub le_rfl))
  filter_upwards [hdiff_ae, hy_ae, hproj_ae] with t hdiff hy_t hp_t
  rw [hdiff, Pi.sub_apply, hy_t, hp_t, cellInterpPoly_def, nodalPoly_def]
  exact eval_sub_interpolate_eq_prod_mul_confluentDivDiff (Set.Icc (0 : ℝ) 1)
    (injective_collocationNode n r j) yExt t

/-- Mean-value increment bound on `[min u v, max u v]` from a within-interval derivative bound. -/
theorem abs_sub_of_hasDerivWithinAt_Icc_le {g g' : ℝ → ℝ} {M u v : ℝ}
    (hderiv : ∀ w ∈ Set.Icc (min u v) (max u v),
      HasDerivWithinAt g (g' w) (Set.Icc (min u v) (max u v)) w)
    (hbnd : ∀ w ∈ Set.Icc (min u v) (max u v), |g' w| ≤ M) :
    |g u - g v| ≤ M * |u - v| := by
  rcases eq_or_ne u v with rfl | hne
  · simp
  · have hlt : min u v < max u v := min_lt_max.mpr hne
    have hdiff : DifferentiableOn ℝ g (Set.Icc (min u v) (max u v)) :=
      fun w hw ↦ (hderiv w hw).differentiableWithinAt
    have hd_le : ∀ w ∈ Set.Icc (min u v) (max u v),
        ‖derivWithin g (Set.Icc (min u v) (max u v)) w‖ ≤ M := fun w hw ↦ by
      rw [(hderiv w hw).derivWithin (uniqueDiffOn_Icc hlt w hw), Real.norm_eq_abs]
      exact hbnd w hw
    have hu : u ∈ Set.Icc (min u v) (max u v) := ⟨min_le_left u v, le_max_left u v⟩
    have hv : v ∈ Set.Icc (min u v) (max u v) := ⟨min_le_right u v, le_max_right u v⟩
    simpa only [Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_derivWithin_le hdiff hd_le (convex_Icc _ _) hv hu

private lemma abs_greenGlue_mul_confluentDivDiff_sub_le_lower {α n r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreenKernel α κ₁ κ₂) (hα : 1 ≤ α) (j : Fin n) {y : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hy : ContDiffOn ℝ 2 (Set.IccExtend zero_le_one y) (Set.Icc (0 : ℝ) 1))
    {B₀ B₁ : ℝ}
    (hD₀ : ∀ t ∈ uniformSubinterval n j,
      |confluentDivDiff (Set.Icc (0 : ℝ) 1) (Set.IccExtend zero_le_one y)
        (List.ofFn (collocationNode n r j) ++ [t])| ≤ B₀)
    (hD₁ : ∀ t ∈ uniformSubinterval n j,
      |confluentDivDiff (Set.Icc (0 : ℝ) 1) (Set.IccExtend zero_le_one y)
        (List.ofFn (collocationNode n r j) ++ [t, t])| ≤ B₁)
    {s u v : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hu_cell : u ∈ Set.Icc (uniformGridNode n j.val) (uniformGridNode n (j.val + 1)))
    (hv_cell : v ∈ Set.Icc (uniformGridNode n j.val) (uniformGridNode n (j.val + 1)))
    (hu_s : u ≤ s) (hv_s : v ≤ s) :
    |greenGlue κ₁ κ₂ (s, u) *
        confluentDivDiff (Set.Icc (0 : ℝ) 1) (Set.IccExtend zero_le_one y)
          (List.ofFn (collocationNode n r j) ++ [u]) -
      greenGlue κ₁ κ₂ (s, v) *
        confluentDivDiff (Set.Icc (0 : ℝ) 1) (Set.IccExtend zero_le_one y)
          (List.ofFn (collocationNode n r j) ++ [v])| ≤
      greenConstC1 κ₁ κ₂ * (B₀ + B₁) * |u - v| := by
  let yExt := Set.IccExtend zero_le_one y
  let D : ℝ → ℝ := fun t ↦
    confluentDivDiff (Set.Icc (0 : ℝ) 1) yExt (List.ofFn (collocationNode n r j) ++ [t])
  let D' : ℝ → ℝ := fun t ↦
    confluentDivDiff (Set.Icc (0 : ℝ) 1) yExt
      (List.ofFn (collocationNode n r j) ++ [t, t])
  rw [greenGlue_of_snd_le_fst hu_s, greenGlue_of_snd_le_fst hv_s]
  have hC1 : 0 ≤ greenConstC1 κ₁ κ₂ := greenConstC1_nonneg κ₁ κ₂
  refine abs_sub_of_hasDerivWithinAt_Icc_le
    (g := fun t ↦ κ₁ (s, t) * D t)
    (g' := fun t ↦ partialDeriv2D 0 1 κ₁ lowerTriangle (s, t) * D t + κ₁ (s, t) * D' t)
    (fun w hw ↦ ?_) (fun w hw ↦ ?_)
  · have hw_cell : w ∈ uniformSubinterval n j :=
      mem_uniformSubinterval_iff.mpr
        ⟨(le_min hu_cell.1 hv_cell.1).trans hw.1, hw.2.trans (max_le hu_cell.2 hv_cell.2)⟩
    have hw_Icc : w ∈ Set.Icc (0 : ℝ) 1 := uniformSubinterval_subset_Icc n j hw_cell
    have hw_0s : w ∈ Set.Icc (0 : ℝ) s := ⟨hw_Icc.1, hw.2.trans (max_le hu_s hv_s)⟩
    have hsub_0s : Set.Icc (min u v) (max u v) ⊆ Set.Icc (0 : ℝ) s := fun z hz ↦
      ⟨(uniformGridNode_nonneg n j.val).trans ((le_min hu_cell.1 hv_cell.1).trans hz.1),
        hz.2.trans (max_le hu_s hv_s)⟩
    have hsub_01 : Set.Icc (min u v) (max u v) ⊆ Set.Icc (0 : ℝ) 1 :=
      hsub_0s.trans (Set.Icc_subset_Icc_right hs.2)
    have hk := (hasDerivWithinAt_partialDeriv2D_lowerTriangle_snd hκ.1 (j := 0) (k := 0) hα hs
      hw_0s).mono hsub_0s
    simp only [partialDeriv2D_zero_zero] at hk
    have hd := (hasDerivWithinAt_confluentDivDiff_ofFn_append_singleton zero_lt_one
      (injective_collocationNode n r j) (collocationNode_mem_Icc n r j) hy hw_Icc).mono hsub_01
    exact hk.mul hd
  · have hw_cell : w ∈ uniformSubinterval n j :=
      mem_uniformSubinterval_iff.mpr
        ⟨(le_min hu_cell.1 hv_cell.1).trans hw.1, hw.2.trans (max_le hu_cell.2 hv_cell.2)⟩
    have hw_Icc : w ∈ Set.Icc (0 : ℝ) 1 := uniformSubinterval_subset_Icc n j hw_cell
    have hw_lt : (s, w) ∈ lowerTriangle := ⟨hw_Icc.1, hw.2.trans (max_le hu_s hv_s), hs.2⟩
    have hk1 := abs_partialDeriv2D_lowerTriangle_le_greenConstC1 κ₁ κ₂ hκ.1
      (j := 0) (k := 1) (p := (s, w)) (by norm_num) (by norm_num) hα hw_lt
    have hk0 := abs_partialDeriv2D_lowerTriangle_le_greenConstC1 κ₁ κ₂ hκ.1
      (j := 0) (k := 0) (p := (s, w)) (by norm_num) (by norm_num) (Nat.zero_le α) hw_lt
    rw [partialDeriv2D_zero_zero] at hk0
    calc |partialDeriv2D 0 1 κ₁ lowerTriangle (s, w) * D w + κ₁ (s, w) * D' w|
        ≤ |partialDeriv2D 0 1 κ₁ lowerTriangle (s, w) * D w| + |κ₁ (s, w) * D' w| :=
          abs_add_le _ _
      _ = |partialDeriv2D 0 1 κ₁ lowerTriangle (s, w)| * |D w| + |κ₁ (s, w)| * |D' w| := by
          rw [abs_mul, abs_mul]
      _ ≤ greenConstC1 κ₁ κ₂ * B₀ + greenConstC1 κ₁ κ₂ * B₁ :=
          add_le_add (mul_le_mul hk1 (hD₀ w hw_cell) (abs_nonneg _) hC1)
            (mul_le_mul hk0 (hD₁ w hw_cell) (abs_nonneg _) hC1)
      _ = greenConstC1 κ₁ κ₂ * (B₀ + B₁) := by ring

private lemma abs_greenGlue_mul_confluentDivDiff_sub_le_upper {α n r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreenKernel α κ₁ κ₂) (hα : 1 ≤ α) (j : Fin n) {y : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hy : ContDiffOn ℝ 2 (Set.IccExtend zero_le_one y) (Set.Icc (0 : ℝ) 1))
    {B₀ B₁ : ℝ}
    (hD₀ : ∀ t ∈ uniformSubinterval n j,
      |confluentDivDiff (Set.Icc (0 : ℝ) 1) (Set.IccExtend zero_le_one y)
        (List.ofFn (collocationNode n r j) ++ [t])| ≤ B₀)
    (hD₁ : ∀ t ∈ uniformSubinterval n j,
      |confluentDivDiff (Set.Icc (0 : ℝ) 1) (Set.IccExtend zero_le_one y)
        (List.ofFn (collocationNode n r j) ++ [t, t])| ≤ B₁)
    {s u v : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hu_cell : u ∈ Set.Icc (uniformGridNode n j.val) (uniformGridNode n (j.val + 1)))
    (hv_cell : v ∈ Set.Icc (uniformGridNode n j.val) (uniformGridNode n (j.val + 1)))
    (hs_u : s ≤ u) (hs_v : s ≤ v) :
    |greenGlue κ₁ κ₂ (s, u) *
        confluentDivDiff (Set.Icc (0 : ℝ) 1) (Set.IccExtend zero_le_one y)
          (List.ofFn (collocationNode n r j) ++ [u]) -
      greenGlue κ₁ κ₂ (s, v) *
        confluentDivDiff (Set.Icc (0 : ℝ) 1) (Set.IccExtend zero_le_one y)
          (List.ofFn (collocationNode n r j) ++ [v])| ≤
      greenConstC1 κ₁ κ₂ * (B₀ + B₁) * |u - v| := by
  let yExt := Set.IccExtend zero_le_one y
  let D : ℝ → ℝ := fun t ↦
    confluentDivDiff (Set.Icc (0 : ℝ) 1) yExt (List.ofFn (collocationNode n r j) ++ [t])
  let D' : ℝ → ℝ := fun t ↦
    confluentDivDiff (Set.Icc (0 : ℝ) 1) yExt
      (List.ofFn (collocationNode n r j) ++ [t, t])
  have hu_Icc := uniformSubinterval_subset_Icc n j (mem_uniformSubinterval_iff.mpr hu_cell)
  have hv_Icc := uniformSubinterval_subset_Icc n j (mem_uniformSubinterval_iff.mpr hv_cell)
  rw [hκ.of_ge.greenGlue_of_mem_upperTriangle ⟨hs.1, hs_u, hu_Icc.2⟩,
    hκ.of_ge.greenGlue_of_mem_upperTriangle ⟨hs.1, hs_v, hv_Icc.2⟩]
  have hC1 : 0 ≤ greenConstC1 κ₁ κ₂ := greenConstC1_nonneg κ₁ κ₂
  refine abs_sub_of_hasDerivWithinAt_Icc_le
    (g := fun t ↦ κ₂ (s, t) * D t)
    (g' := fun t ↦ partialDeriv2D 0 1 κ₂ upperTriangle (s, t) * D t + κ₂ (s, t) * D' t)
    (fun w hw ↦ ?_) (fun w hw ↦ ?_)
  · have hw_cell : w ∈ uniformSubinterval n j :=
      mem_uniformSubinterval_iff.mpr
        ⟨(le_min hu_cell.1 hv_cell.1).trans hw.1, hw.2.trans (max_le hu_cell.2 hv_cell.2)⟩
    have hw_Icc : w ∈ Set.Icc (0 : ℝ) 1 := uniformSubinterval_subset_Icc n j hw_cell
    have hw_s1 : w ∈ Set.Icc s 1 := ⟨(le_min hs_u hs_v).trans hw.1, hw_Icc.2⟩
    have hsub_s1 : Set.Icc (min u v) (max u v) ⊆ Set.Icc s 1 := fun z hz ↦
      ⟨(le_min hs_u hs_v).trans hz.1, hz.2.trans (max_le hu_Icc.2 hv_Icc.2)⟩
    have hsub_01 : Set.Icc (min u v) (max u v) ⊆ Set.Icc (0 : ℝ) 1 :=
      hsub_s1.trans (Set.Icc_subset_Icc_left hs.1)
    have hk := (hasDerivWithinAt_partialDeriv2D_upperTriangle_snd hκ.2.1 (j := 0) (k := 0) hα hs
      hw_s1).mono hsub_s1
    simp only [partialDeriv2D_zero_zero] at hk
    have hd := (hasDerivWithinAt_confluentDivDiff_ofFn_append_singleton zero_lt_one
      (injective_collocationNode n r j) (collocationNode_mem_Icc n r j) hy hw_Icc).mono hsub_01
    exact hk.mul hd
  · have hw_cell : w ∈ uniformSubinterval n j :=
      mem_uniformSubinterval_iff.mpr
        ⟨(le_min hu_cell.1 hv_cell.1).trans hw.1, hw.2.trans (max_le hu_cell.2 hv_cell.2)⟩
    have hw_Icc : w ∈ Set.Icc (0 : ℝ) 1 := uniformSubinterval_subset_Icc n j hw_cell
    have hw_ut : (s, w) ∈ upperTriangle := ⟨hs.1, (le_min hs_u hs_v).trans hw.1, hw_Icc.2⟩
    have hk1 := abs_partialDeriv2D_upperTriangle_le_greenConstC1 κ₁ κ₂ hκ.2.1
      (j := 0) (k := 1) (p := (s, w)) (by norm_num) (by norm_num) hα hw_ut
    have hk0 := abs_partialDeriv2D_upperTriangle_le_greenConstC1 κ₁ κ₂ hκ.2.1
      (j := 0) (k := 0) (p := (s, w)) (by norm_num) (by norm_num) (Nat.zero_le α) hw_ut
    rw [partialDeriv2D_zero_zero] at hk0
    calc |partialDeriv2D 0 1 κ₂ upperTriangle (s, w) * D w + κ₂ (s, w) * D' w|
        ≤ |partialDeriv2D 0 1 κ₂ upperTriangle (s, w) * D w| + |κ₂ (s, w) * D' w| :=
          abs_add_le _ _
      _ = |partialDeriv2D 0 1 κ₂ upperTriangle (s, w)| * |D w| + |κ₂ (s, w)| * |D' w| := by
          rw [abs_mul, abs_mul]
      _ ≤ greenConstC1 κ₁ κ₂ * B₀ + greenConstC1 κ₁ κ₂ * B₁ :=
          add_le_add (mul_le_mul hk1 (hD₀ w hw_cell) (abs_nonneg _) hC1)
            (mul_le_mul hk0 (hD₁ w hw_cell) (abs_nonneg _) hC1)
      _ = greenConstC1 κ₁ κ₂ * (B₀ + B₁) := by ring

/-- General cellwise mean-value and nodal-orthogonality bound on `‖K (I - P_n) y‖_∞` for any
`y ∈ C([0, 1], ℝ)` whose `Set.IccExtend` is $C^2$ on `[0, 1]` with single- and double-coalescence
divided differences bounded by `B₀` and `B₁` on every subinterval. -/
theorem norm_greenFredholmFromLpCLM_sub_le_of_confluentDivDiff
    {α n r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ} (hκ : IsGreenKernel α κ₁ κ₂) (hα : 1 ≤ α) (hn : 0 < n)
    {y : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hy : ContDiffOn ℝ 2 (Set.IccExtend zero_le_one y) (Set.Icc (0 : ℝ) 1))
    {B₀ B₁ : ℝ} (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁)
    (hD₀ : ∀ (j : Fin n), ∀ t ∈ uniformSubinterval n j,
      |confluentDivDiff (Set.Icc (0 : ℝ) 1) (Set.IccExtend zero_le_one y)
        (List.ofFn (collocationNode n r j) ++ [t])| ≤ B₀)
    (hD₁ : ∀ (j : Fin n), ∀ t ∈ uniformSubinterval n j,
      |confluentDivDiff (Set.Icc (0 : ℝ) 1) (Set.IccExtend zero_le_one y)
        (List.ofFn (collocationNode n r j) ++ [t, t])| ≤ B₁) :
    ‖greenFredholmFromLpCLM κ₁ κ₂ hκ.of_ge
        (continuousToLpInftyIcc y - piecewiseInterpProj n r (continuousToLpInftyIcc y))‖ ≤
      greenConstC1 κ₁ κ₂ * (B₀ + B₁) * (meshStep n) ^ (2 * r + 2) := by
  let u := continuousToLpInftyIcc y - piecewiseInterpProj n r (continuousToLpInftyIcc y)
  let yExt := Set.IccExtend zero_le_one y
  have hC1 : 0 ≤ greenConstC1 κ₁ κ₂ := greenConstC1_nonneg κ₁ κ₂
  have hM : 0 ≤ greenConstC1 κ₁ κ₂ * (B₀ + B₁) := mul_nonneg hC1 (add_nonneg hB₀ hB₁)
  have hh : 0 ≤ meshStep n := meshStep_nonneg n
  refine (ContinuousMap.norm_le _ (mul_nonneg hM (pow_nonneg hh _))).mpr fun s ↦ ?_
  rw [greenFredholmFromLpCLM_apply, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hint_u : IntervalIntegrable (fun t ↦ greenGlue κ₁ κ₂ (s.1, t) * u t) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
      (integrableOn_greenGlue_mul_lp hκ.of_ge u s.2)
  rw [intervalIntegral_eq_sum_uniformGridNode hn hint_u]
  have hcell_le : ∀ j : Fin n,
      ‖∫ t in (uniformGridNode n j.val)..(uniformGridNode n (j.val + 1)),
          greenGlue κ₁ κ₂ (s.1, t) * u t‖ ≤
        greenConstC1 κ₁ κ₂ * (B₀ + B₁) * (meshStep n) ^ (2 * r + 2) * meshStep n := fun j ↦ by
    let a := uniformGridNode n j.val
    let b := uniformGridNode n (j.val + 1)
    have hab : a ≤ b := (uniformGridNode_lt_succ hn j.val).le
    have hba : b - a = meshStep n := uniformGridNode_succ_sub hn j.val
    have hsub_ab : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 := by
      rw [← uniformSubinterval_def]
      exact uniformSubinterval_subset_Icc n j
    let D : ℝ → ℝ := fun t ↦ confluentDivDiff (Set.Icc (0 : ℝ) 1) yExt
      (List.ofFn (collocationNode n r j) ++ [t])
    let f : ℝ → ℝ := fun t ↦ greenGlue κ₁ κ₂ (s.1, t) * D t
    let c : ℝ := max a (min b s.1)
    have hc_ab : c ∈ Set.Icc a b := ⟨le_max_left a _, max_le hab (min_le_left b s.1)⟩
    have hf_cont : ContinuousOn f (Set.Icc a b) := by
      have hg_cont : ContinuousOn (fun t ↦ greenGlue κ₁ κ₂ (s.1, t)) (Set.Icc (0 : ℝ) 1) :=
        hκ.of_ge.continuousOn_greenGlue.comp (continuous_const.prodMk continuous_id).continuousOn
          fun t ht ↦ ⟨s.2, ht⟩
      have hd_cont : ContinuousOn D (Set.Icc (0 : ℝ) 1) :=
        continuousOn_confluentDivDiff_ofFn_append_singleton zero_lt_one
          (injective_collocationNode n r j) (collocationNode_mem_Icc n r j) (hy.of_le (by norm_num))
      exact (hg_cont.mul hd_cont).mono hsub_ab
    have hae_eq : (∫ t in a..b, greenGlue κ₁ κ₂ (s.1, t) * u t) =
        ∫ t in a..b, f t * nodalPoly n r j t := by
      rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
        ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc, ← uniformSubinterval_def]
      refine integral_congr_ae ?_
      filter_upwards [ae_eq_sub_piecewiseInterpProj_nodalPoly_mul (r := r) j y] with t ht
      rw [ht]
      ring
    have hzero : ∫ t in a..b, f c * nodalPoly n r j t = 0 := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral_nodalPoly_eq_zero, mul_zero]
    have hint1 : IntervalIntegrable (fun t ↦ f t * nodalPoly n r j t) volume a b :=
      (hf_cont.mul (continuous_nodalPoly n r j).continuousOn).intervalIntegrable_of_Icc hab
    have hint2 : IntervalIntegrable (fun t ↦ f c * nodalPoly n r j t) volume a b :=
      (continuous_const.mul (continuous_nodalPoly n r j)).intervalIntegrable a b
    have hsub_int : (∫ t in a..b, f t * nodalPoly n r j t) =
        ∫ t in a..b, (f t - f c) * nodalPoly n r j t := by
      calc (∫ t in a..b, f t * nodalPoly n r j t)
          = (∫ t in a..b, f t * nodalPoly n r j t) - ∫ t in a..b, f c * nodalPoly n r j t := by
            rw [hzero, sub_zero]
        _ = ∫ t in a..b, (f t - f c) * nodalPoly n r j t := by
            rw [← intervalIntegral.integral_sub hint1 hint2]
            exact intervalIntegral.integral_congr fun t _ ↦ (sub_mul _ _ _).symm
    rw [hae_eq, hsub_int]
    have hpt : ∀ t ∈ Set.uIoc a b,
        ‖(f t - f c) * nodalPoly n r j t‖ ≤
          greenConstC1 κ₁ κ₂ * (B₀ + B₁) * (meshStep n) ^ (2 * r + 2) := fun t ht ↦ by
      rw [Set.uIoc_of_le hab] at ht
      have ht_ab : t ∈ Set.Icc a b := ⟨ht.1.le, ht.2⟩
      have htc_le : |t - c| ≤ meshStep n :=
        abs_le.mpr ⟨by linarith [ht_ab.1, hc_ab.2], by linarith [ht_ab.2, hc_ab.1]⟩
      have hfc_le : |f t - f c| ≤ greenConstC1 κ₁ κ₂ * (B₀ + B₁) * |t - c| := by
        by_cases hbs : b ≤ s.1
        · exact abs_greenGlue_mul_confluentDivDiff_sub_le_lower hκ hα j hy
            (hD₀ j) (hD₁ j) s.2 ht_ab hc_ab (ht_ab.2.trans hbs) (hc_ab.2.trans hbs)
        · by_cases hsa : s.1 ≤ a
          · exact abs_greenGlue_mul_confluentDivDiff_sub_le_upper hκ hα j hy
              (hD₀ j) (hD₁ j) s.2 ht_ab hc_ab (hsa.trans ht_ab.1) (hsa.trans hc_ab.1)
          · push Not at hbs hsa
            have hc_eq : c = s.1 := by
              dsimp [c]
              rw [min_eq_right hbs.le, max_eq_right hsa.le]
            rcases le_total t s.1 with hts | hst
            · exact abs_greenGlue_mul_confluentDivDiff_sub_le_lower hκ hα j hy
                (hD₀ j) (hD₁ j) s.2 ht_ab hc_ab hts hc_eq.le
            · exact abs_greenGlue_mul_confluentDivDiff_sub_le_upper hκ hα j hy
                (hD₀ j) (hD₁ j) s.2 ht_ab hc_ab hst hc_eq.symm.le
      have hf_mesh : |f t - f c| ≤ greenConstC1 κ₁ κ₂ * (B₀ + B₁) * meshStep n :=
        hfc_le.trans (mul_le_mul_of_nonneg_left htc_le hM)
      have hnod := abs_nodalPoly_le n r j (mem_uniformSubinterval_iff.mpr ht_ab)
      rw [Real.norm_eq_abs, abs_mul]
      calc |f t - f c| * |nodalPoly n r j t|
          ≤ (greenConstC1 κ₁ κ₂ * (B₀ + B₁) * meshStep n) * (meshStep n) ^ (2 * r + 1) :=
            mul_le_mul hf_mesh hnod (abs_nonneg _) (mul_nonneg hM hh)
        _ = greenConstC1 κ₁ κ₂ * (B₀ + B₁) * (meshStep n) ^ (2 * r + 2) := by
            rw [pow_succ']; ring
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rwa [abs_of_nonneg (sub_nonneg.mpr hab), hba] at hint_le
  calc ‖∑ j : Fin n, ∫ t in (uniformGridNode n j.val)..(uniformGridNode n (j.val + 1)),
          greenGlue κ₁ κ₂ (s.1, t) * u t‖
      ≤ ∑ j : Fin n, ‖∫ t in (uniformGridNode n j.val)..(uniformGridNode n (j.val + 1)),
          greenGlue κ₁ κ₂ (s.1, t) * u t‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin n,
          greenConstC1 κ₁ κ₂ * (B₀ + B₁) * (meshStep n) ^ (2 * r + 2) * meshStep n :=
        Finset.sum_le_sum fun j _ ↦ hcell_le j
    _ = greenConstC1 κ₁ κ₂ * (B₀ + B₁) * (meshStep n) ^ (2 * r + 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, meshStep_def]
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        field_simp [hn_ne]

/-- **Iterated-collocation smoothing estimate:** for any `C^α` Green kernel with `1 ≤ α`, any
`r : ℕ`, any `0 < n`, and any `x ∈ C([0, 1], ℝ)` whose extension to `ℝ` via `Set.IccExtend` is of
class $C^{2r+2}([0, 1])$,
`‖K (I - P_n) x‖_∞ ≤ 2 * C₁ * ‖x‖_{2r+2, ∞} * h^{2r+2}`. -/
theorem norm_greenFredholmFromLpCLM_sub_piecewiseInterpProj_le {α n r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreenKernel α κ₁ κ₂) (hα : 1 ≤ α) (hn : 0 < n) {x : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hx : ContDiffOn ℝ (2 * r + 2) (Set.IccExtend zero_le_one x) (Set.Icc (0 : ℝ) 1)) :
    ‖greenFredholmFromLpCLM κ₁ κ₂ hκ.of_ge
        (continuousToLpInftyIcc x - piecewiseInterpProj n r (continuousToLpInftyIcc x))‖ ≤
      2 * greenConstC1 κ₁ κ₂ * cNormIcc (2 * r + 2) (Set.IccExtend zero_le_one x) *
        (meshStep n) ^ (2 * r + 2) := by
  let xExt := Set.IccExtend zero_le_one x
  let C := cNormIcc (2 * r + 2) xExt
  have hC : 0 ≤ C := cNormIcc_nonneg (2 * r + 2) xExt
  have hx2 : ContDiffOn ℝ 2 xExt (Set.Icc (0 : ℝ) 1) :=
    hx.of_le (by exact_mod_cast (by omega : 2 ≤ 2 * r + 2))
  have hx2r1 : ContDiffOn ℝ (2 * r + 1 : ℕ) xExt (Set.Icc (0 : ℝ) 1) :=
    hx.of_le (by exact_mod_cast (Nat.le_succ (2 * r + 1)))
  have hD₀ : ∀ (j : Fin n), ∀ t ∈ uniformSubinterval n j,
      |confluentDivDiff (Set.Icc (0 : ℝ) 1) xExt
        (List.ofFn (collocationNode n r j) ++ [t])| ≤ C := fun j t ht ↦ by
    have hb := abs_confluentDivDiff_ofFn_append_singleton_le_of_contDiffOn zero_lt_one
      (collocationNode_mem_Icc n r j) hx2r1 (uniformSubinterval_subset_Icc n j ht)
    rw [← derivSupNormIcc_def (2 * r + 1) xExt] at hb
    have hfac : ((2 * r + 1).factorial : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos (2 * r + 1))
    calc |confluentDivDiff (Set.Icc (0 : ℝ) 1) xExt
            (List.ofFn (collocationNode n r j) ++ [t])|
        ≤ 1 * derivSupNormIcc (2 * r + 1) xExt :=
          hb.trans (mul_le_mul_of_nonneg_right hfac (derivSupNormIcc_nonneg _ _))
      _ ≤ C := by rw [one_mul]; exact derivSupNormIcc_le_cNormIcc (Nat.le_succ _) xExt
  have hD₁ : ∀ (j : Fin n), ∀ t ∈ uniformSubinterval n j,
      |confluentDivDiff (Set.Icc (0 : ℝ) 1) xExt
        (List.ofFn (collocationNode n r j) ++ [t, t])| ≤ C := fun j t ht ↦ by
    have hb := abs_confluentDivDiff_ofFn_append_pair_self_le_of_contDiffOn zero_lt_one
      (collocationNode_mem_Icc n r j) hx (uniformSubinterval_subset_Icc n j ht)
    rw [← derivSupNormIcc_def (2 * r + 2) xExt] at hb
    have hfac : ((2 * r + 2).factorial : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos (2 * r + 2))
    calc |confluentDivDiff (Set.Icc (0 : ℝ) 1) xExt
            (List.ofFn (collocationNode n r j) ++ [t, t])|
        ≤ 1 * derivSupNormIcc (2 * r + 2) xExt :=
          hb.trans (mul_le_mul_of_nonneg_right hfac (derivSupNormIcc_nonneg _ _))
      _ ≤ C := by rw [one_mul]; exact derivSupNormIcc_le_cNormIcc le_rfl xExt
  refine (norm_greenFredholmFromLpCLM_sub_le_of_confluentDivDiff hκ hα hn
    hx2 hC hC hD₀ hD₁).trans_eq ?_
  ring

/-- Asymptotic $O(h^{2r+2})$ form of
`Papers.arxiv_2406_12343.norm_greenFredholmFromLpCLM_sub_piecewiseInterpProj_le` as `n → ∞`. -/
theorem isBigO_norm_greenFredholmFromLpCLM_sub_piecewiseInterpProj {α r : ℕ}
    {κ₁ κ₂ : ℝ × ℝ → ℝ} (hκ : IsGreenKernel α κ₁ κ₂) (hα : 1 ≤ α) {x : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hx : ContDiffOn ℝ (2 * r + 2) (Set.IccExtend zero_le_one x) (Set.Icc (0 : ℝ) 1)) :
    (fun n ↦ ‖greenFredholmFromLpCLM κ₁ κ₂ hκ.of_ge
        (continuousToLpInftyIcc x - piecewiseInterpProj n r (continuousToLpInftyIcc x))‖) =O[atTop]
      fun n ↦ (meshStep n) ^ (2 * r + 2) := by
  refine IsBigO.of_bound
    (2 * greenConstC1 κ₁ κ₂ * cNormIcc (2 * r + 2) (Set.IccExtend zero_le_one x)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.norm_of_nonneg (norm_nonneg _),
    Real.norm_of_nonneg (pow_nonneg (meshStep_nonneg n) _)]
  exact norm_greenFredholmFromLpCLM_sub_piecewiseInterpProj_le hκ hα hn hx

/-- Banach-space $O(h^{2r+2})$ form of
`Papers.arxiv_2406_12343.norm_greenFredholmFromLpCLM_sub_piecewiseInterpProj_le` in `C([0, 1],
ℝ)`. -/
theorem isBigO_greenFredholmFromLpCLM_sub_piecewiseInterpProj {α r : ℕ}
    {κ₁ κ₂ : ℝ × ℝ → ℝ} (hκ : IsGreenKernel α κ₁ κ₂) (hα : 1 ≤ α) {x : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hx : ContDiffOn ℝ (2 * r + 2) (Set.IccExtend zero_le_one x) (Set.Icc (0 : ℝ) 1)) :
    (fun n ↦ greenFredholmFromLpCLM κ₁ κ₂ hκ.of_ge
        (continuousToLpInftyIcc x - piecewiseInterpProj n r (continuousToLpInftyIcc x))) =O[atTop]
      fun n ↦ (meshStep n) ^ (2 * r + 2) :=
  isBigO_norm_left.mp (isBigO_norm_greenFredholmFromLpCLM_sub_piecewiseInterpProj hκ hα hx)

end Papers.arxiv_2406_12343
