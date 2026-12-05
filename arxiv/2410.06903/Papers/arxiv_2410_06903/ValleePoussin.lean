module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Jawecki, "On the restriction to
   unitarity for rational approximations to the exponential function", arXiv:2410.06903v1,
   https://arxiv.org/abs/2410.06903v1. Original paper copyright (c) 2024 Tobias Jawecki, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2410_06903.Existence

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# De la Vallée Poussin-Type Lower Bound, Large-Frequency Regime, and Degree-Zero Analysis

Non-uniform rational interpolation and local-extrema lower bound of de la Vallée Poussin type on
$[-1, 1]$ and $\mathrm{i}[-1, 1]$, exact Chebyshev and unitary approximation errors in the large
frequency regime $\omega \ge (n + 1)\pi$, and complete degree-$0$ analysis of Chebyshev and
unitary best rational approximations to $z \mapsto \mathrm{e}^{\omega z}$, formalized under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_06903.IsNonuniformInterpExtrema`,
  `Papers.arxiv_2410_06903.le_realRatBestError_of_nonuniformInterpExtrema`,
  `Papers.arxiv_2410_06903.le_chebyshevError_of_imag_nonuniformInterpExtrema`,
  `Papers.arxiv_2410_06903.half_mul_le_chebyshevError_of_imag_equioscillation`: non-uniform
  interpolation/extrema configuration and factor-$1/2$ lower bound on `realRatBestError` and
  `chebyshevError`.
* `Papers.arxiv_2410_06903.imagUniformNorm_sub_expScaled_eq_two_of_ge`,
  `Papers.arxiv_2410_06903.unitaryError_eq_two_of_ge`,
  `Papers.arxiv_2410_06903.isUnitaryBestApproximant_iff_mem_of_ge`,
  `Papers.arxiv_2410_06903.chebyshevError_eq_one_of_ge`,
  `Papers.arxiv_2410_06903.isChebyshevApproximant_zero_of_ge`: exact errors $E_{n,\omega}^u = 2$
  and $E_{n,\omega}^c = 1$ and best approximants for $\omega \ge (n + 1)\pi$.
* `Papers.arxiv_2410_06903.norm_cos_sub_exp_I_mul_le_sin`,
  `Papers.arxiv_2410_06903.chebyshevError_zero_deg`,
  `Papers.arxiv_2410_06903.isChebyshevApproximant_zero_deg_cos`,
  `Papers.arxiv_2410_06903.isChebyshevApproximant_zero_deg_cos_iff`,
  `Papers.arxiv_2410_06903.isChebyshevApproximant_zero_deg_zero`,
  `Papers.arxiv_2410_06903.isChebyshevApproximant_zero_deg_zero_iff`,
  `Papers.arxiv_2410_06903.unitaryError_zero_deg_of_lt_pi`,
  `Papers.arxiv_2410_06903.unitaryError_zero_deg`,
  `Papers.arxiv_2410_06903.isUnitaryBestApproximant_zero_deg_one`,
  `Papers.arxiv_2410_06903.isUnitaryBestApproximant_zero_deg_one_iff`,
  `Papers.arxiv_2410_06903.unitaryError_div_two_le_chebyshevError_lt_zero_deg`,
  `Papers.arxiv_2410_06903.chebyshevError_zero_deg_sub_isBigO`,
  `Papers.arxiv_2410_06903.unitaryError_zero_deg_sub_isBigO`: complete degree-$0$ formulas,
  uniqueness of best approximants, error inequalities, and $\mathcal{O}(\omega^2)$ asymptotics.

## Source correspondence

`unitarityrestriction.tex`:
* Section 4, Proposition 6 (`\label{prop:valleepoissontype}`, `\label{eq:nonuniforminterpsetting}`,
  `\label{eq:lowerboundonehalf}`, lines 288–355): `IsNonuniformInterpExtrema`,
  `le_realRatBestError_of_nonuniformInterpExtrema`,
  `le_chebyshevError_of_imag_nonuniformInterpExtrema`,
  `half_mul_le_chebyshevError_of_imag_equioscillation`.
* Sections 1, 2, and 4 (`[JS23u, Proposition 4.5]`, lines 73, 95, 369–372):
  `imagUniformNorm_sub_expScaled_eq_two_of_ge`, `unitaryError_eq_two_of_ge`,
  `isUnitaryBestApproximant_iff_mem_of_ge`, `chebyshevError_eq_one_of_ge`,
  `isChebyshevApproximant_zero_of_ge`.
* Section 2, Example 4 (`\label{eq:Echebn0lowerbound}`–`\label{eq:Eun0}`, lines 130–204):
  `norm_cos_sub_exp_I_mul_le_sin`, `chebyshevError_zero_deg`,
  `isChebyshevApproximant_zero_deg_cos_iff`, `isChebyshevApproximant_zero_deg_zero_iff`,
  `unitaryError_zero_deg`, `isUnitaryBestApproximant_zero_deg_one_iff`,
  `unitaryError_div_two_le_chebyshevError_lt_zero_deg`, `chebyshevError_zero_deg_sub_isBigO`,
  `unitaryError_zero_deg_sub_isBigO`.
-/

public section

open scoped Polynomial Topology Asymptotics

namespace Papers.arxiv_2410_06903

/-! ### De la Vallée Poussin-type lower bound under non-uniform interpolation and extrema -/

/-- Configuration predicate for a defect-`d` rational function `ζ ∈ ratApproxClass (n - d)`
pole-free on `realUnitIcc` that interpolates `f : ℝ → ℂ` at `2 * n - d + 1` nodes `x` interlaced
with `2 * n - d + 2` local error-maximum points `η` in `[-1, 1]`. -/
def IsNonuniformInterpExtrema (n d : ℕ) (f : ℝ → ℂ) (ζ : RatFunc ℂ)
    (x : Fin (2 * n - d + 1) → ℝ) (η : Fin (2 * n - d + 2) → ℝ) : Prop :=
  ζ ∈ ratApproxClass (n - d) ∧
    IsPoleFreeOn ζ realUnitIcc ∧
    (∀ j : Fin (2 * n - d + 1), ratEval ζ (x j : ℂ) = f (x j)) ∧
    (-1 ≤ η 0 ∧ η (Fin.last (2 * n - d + 1)) ≤ 1 ∧
      ∀ j : Fin (2 * n - d + 1), η j.castSucc < x j ∧ x j < η j.succ) ∧
    (∀ t ∈ Set.Ico (-1 : ℝ) (x ⟨0, Nat.succ_pos _⟩),
      ‖ratEval ζ (t : ℂ) - f t‖ ≤ ‖ratEval ζ (η 0 : ℂ) - f (η 0)‖) ∧
    (∀ j : Fin (2 * n - d), ∀ t ∈ Set.Ioo (x ⟨j, by omega⟩) (x ⟨j + 1, by omega⟩),
      ‖ratEval ζ (t : ℂ) - f t‖ ≤
        ‖ratEval ζ (η ⟨j + 1, by omega⟩ : ℂ) - f (η ⟨j + 1, by omega⟩)‖) ∧
    (∀ t ∈ Set.Ioc (x (Fin.last (2 * n - d))) 1,
      ‖ratEval ζ (t : ℂ) - f t‖ ≤
        ‖ratEval ζ (η (Fin.last (2 * n - d + 1)) : ℂ) - f (η (Fin.last (2 * n - d + 1)))‖)

theorem isNonuniformInterpExtrema_def (n d : ℕ) (f : ℝ → ℂ) (ζ : RatFunc ℂ)
    (x : Fin (2 * n - d + 1) → ℝ) (η : Fin (2 * n - d + 2) → ℝ) :
    IsNonuniformInterpExtrema n d f ζ x η =
      (ζ ∈ ratApproxClass (n - d) ∧
        IsPoleFreeOn ζ realUnitIcc ∧
        (∀ j : Fin (2 * n - d + 1), ratEval ζ (x j : ℂ) = f (x j)) ∧
        (-1 ≤ η 0 ∧ η (Fin.last (2 * n - d + 1)) ≤ 1 ∧
          ∀ j : Fin (2 * n - d + 1), η j.castSucc < x j ∧ x j < η j.succ) ∧
        (∀ t ∈ Set.Ico (-1 : ℝ) (x ⟨0, Nat.succ_pos _⟩),
          ‖ratEval ζ (t : ℂ) - f t‖ ≤ ‖ratEval ζ (η 0 : ℂ) - f (η 0)‖) ∧
        (∀ j : Fin (2 * n - d), ∀ t ∈ Set.Ioo (x ⟨j, by omega⟩) (x ⟨j + 1, by omega⟩),
          ‖ratEval ζ (t : ℂ) - f t‖ ≤
            ‖ratEval ζ (η ⟨j + 1, by omega⟩ : ℂ) - f (η ⟨j + 1, by omega⟩)‖) ∧
        (∀ t ∈ Set.Ioc (x (Fin.last (2 * n - d))) 1,
          ‖ratEval ζ (t : ℂ) - f t‖ ≤
            ‖ratEval ζ (η (Fin.last (2 * n - d + 1)) : ℂ) -
              f (η (Fin.last (2 * n - d + 1)))‖)) := by rfl

@[simp, grind =]
theorem isNonuniformInterpExtrema_iff {n d : ℕ} {f : ℝ → ℂ} {ζ : RatFunc ℂ}
    {x : Fin (2 * n - d + 1) → ℝ} {η : Fin (2 * n - d + 2) → ℝ} :
    IsNonuniformInterpExtrema n d f ζ x η ↔
      ζ ∈ ratApproxClass (n - d) ∧
        IsPoleFreeOn ζ realUnitIcc ∧
        (∀ j : Fin (2 * n - d + 1), ratEval ζ (x j : ℂ) = f (x j)) ∧
        (-1 ≤ η 0 ∧ η (Fin.last (2 * n - d + 1)) ≤ 1 ∧
          ∀ j : Fin (2 * n - d + 1), η j.castSucc < x j ∧ x j < η j.succ) ∧
        (∀ t ∈ Set.Ico (-1 : ℝ) (x ⟨0, Nat.succ_pos _⟩),
          ‖ratEval ζ (t : ℂ) - f t‖ ≤ ‖ratEval ζ (η 0 : ℂ) - f (η 0)‖) ∧
        (∀ j : Fin (2 * n - d), ∀ t ∈ Set.Ioo (x ⟨j, by omega⟩) (x ⟨j + 1, by omega⟩),
          ‖ratEval ζ (t : ℂ) - f t‖ ≤
            ‖ratEval ζ (η ⟨j + 1, by omega⟩ : ℂ) - f (η ⟨j + 1, by omega⟩)‖) ∧
        (∀ t ∈ Set.Ioc (x (Fin.last (2 * n - d))) 1,
          ‖ratEval ζ (t : ℂ) - f t‖ ≤
            ‖ratEval ζ (η (Fin.last (2 * n - d + 1)) : ℂ) -
              f (η (Fin.last (2 * n - d + 1)))‖) := Iff.rfl

private noncomputable def conjPoly (P : ℂ[X]) : ℂ[X] :=
  P.map (starRingEnd ℂ)

private lemma natDegree_conjPoly (P : ℂ[X]) : (conjPoly P).natDegree = P.natDegree :=
  Polynomial.natDegree_map_eq_of_injective (starRingEnd ℂ).injective P

private lemma eval_conjPoly_ofReal (P : ℂ[X]) (t : ℝ) :
    (conjPoly P).eval (t : ℂ) = star (P.eval (t : ℂ)) := by
  rw [conjPoly, Polynomial.eval_map]
  conv_lhs => rw [← Complex.conj_ofReal t]
  rw [Polynomial.eval₂_hom]; rfl

private lemma mul_star_eq_norm_sq (w : ℂ) : w * star w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
  rw [RCLike.star_def, Complex.mul_conj, ← Complex.normSq_eq_norm_sq]

/-- De la Vallée Poussin-type lower bound on $[-1, 1]$: if `ζ ∈ ratApproxClass (n - d)` (`d ≤ n`)
satisfies `IsNonuniformInterpExtrema n d f ζ x η` for continuous `f : ℝ → ℂ` on `[-1, 1]`, then
`realRatBestError n f` is at least half the minimum error of `ζ` across the points `η j`. -/
theorem le_realRatBestError_of_nonuniformInterpExtrema {n d : ℕ} (hd : d ≤ n) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1)) {ζ : RatFunc ℂ}
    {x : Fin (2 * n - d + 1) → ℝ} {η : Fin (2 * n - d + 2) → ℝ}
    (h : IsNonuniformInterpExtrema n d f ζ x η) :
    (1 / 2 : ℝ) *
        (Finset.univ.image fun j : Fin (2 * n - d + 2) ↦
          ‖ratEval ζ (η j : ℂ) - f (η j)‖).min' (Finset.univ_nonempty.image _) ≤
      realRatBestError n f := by
  obtain ⟨hζ_mem, hζ_pf, hinterp, ⟨hη0, hηlast, hord⟩, -, -, -⟩ :=
    isNonuniformInterpExtrema_iff.mp h
  set ε : ℝ := (Finset.univ.image fun j : Fin (2 * n - d + 2) ↦
    ‖ratEval ζ (η j : ℂ) - f (η j)‖).min' (Finset.univ_nonempty.image _)
  rw [le_realRatBestError_iff hf]
  intro r hr_mem hr_pf
  by_contra! hlt
  have hη_mono : StrictMono η :=
    Fin.strictMono_iff_lt_succ.mpr fun j ↦ (hord j).1.trans (hord j).2
  have hη_Icc : ∀ k : Fin (2 * n - d + 2), η k ∈ Set.Icc (-1 : ℝ) 1 := fun k ↦
    ⟨hη0.trans (hη_mono.monotone (Fin.zero_le k)),
      (hη_mono.monotone (Fin.le_last k)).trans hηlast⟩
  have hx_Icc : ∀ j : Fin (2 * n - d + 1), x j ∈ Set.Icc (-1 : ℝ) 1 := fun j ↦
    ⟨(hη_Icc j.castSucc).1.trans (hord j).1.le, (hord j).2.le.trans (hη_Icc j.succ).2⟩
  have hcont_rf : ContinuousOn (fun t : ℝ ↦ ratEval r (t : ℂ) - f t) (Set.Icc (-1 : ℝ) 1) :=
    (hr_pf.continuousOn_ratEval.comp Complex.continuous_ofReal.continuousOn
      (fun t ht ↦ mem_realUnitIcc_iff.mpr ⟨t, ht, rfl⟩)).sub hf
  have hbdd_rf : BddAbove ((fun t : ℝ ↦ ‖ratEval r (t : ℂ) - f t‖) '' Set.Icc (-1 : ℝ) 1) :=
    isCompact_Icc.bddAbove_image hcont_rf.norm
  have hr_lt : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ‖ratEval r (t : ℂ) - f t‖ < ε / 2 := fun t ht ↦ by
    have hle : ‖ratEval r (t : ℂ) - f t‖ ≤
        sSup ((fun u : ℝ ↦ ‖ratEval r (u : ℂ) - f u‖) '' Set.Icc (-1 : ℝ) 1) :=
      le_csSup hbdd_rf ⟨t, ht, rfl⟩
    linarith
  set φ : ℝ → ℝ := fun t ↦ ‖ratEval ζ (t : ℂ) - ratEval r (t : ℂ)‖
  have hcont_φ : ContinuousOn φ (Set.Icc (-1 : ℝ) 1) :=
    (((hζ_pf.continuousOn_ratEval.sub hr_pf.continuousOn_ratEval).comp
      Complex.continuous_ofReal.continuousOn
      (fun t ht ↦ mem_realUnitIcc_iff.mpr ⟨t, ht, rfl⟩))).norm
  have hφ_x : ∀ j : Fin (2 * n - d + 1), φ (x j) < ε / 2 := fun j ↦ by
    dsimp [φ]
    rw [hinterp j, norm_sub_rev]
    exact hr_lt (x j) (hx_Icc j)
  have hφ_η : ∀ k : Fin (2 * n - d + 2), ε / 2 < φ (η k) := fun k ↦ by
    have hε_le : ε ≤ ‖ratEval ζ (η k : ℂ) - f (η k)‖ :=
      Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
    have hr_η := hr_lt (η k) (hη_Icc k)
    have htri : ‖ratEval ζ (η k : ℂ) - f (η k)‖ ≤
        φ (η k) + ‖ratEval r (η k : ℂ) - f (η k)‖ := by
      dsimp [φ]
      calc ‖ratEval ζ (η k : ℂ) - f (η k)‖
          = ‖(ratEval ζ (η k : ℂ) - ratEval r (η k : ℂ)) +
              (ratEval r (η k : ℂ) - f (η k))‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    linarith
  have hex_left : ∀ j : Fin (2 * n - d + 1),
      ∃ y ∈ Set.Ioo (η j.castSucc) (x j), φ y = ε / 2 := fun j ↦ by
    have hsub : Set.Icc (η j.castSucc) (x j) ⊆ Set.Icc (-1 : ℝ) 1 :=
      Set.Icc_subset_Icc (hη_Icc j.castSucc).1 (hx_Icc j).2
    obtain ⟨y, hy_Icc, hy_eq⟩ := intermediate_value_Icc' (hord j).1.le (hcont_φ.mono hsub)
      ⟨(hφ_x j).le, (hφ_η j.castSucc).le⟩
    refine ⟨y, ⟨lt_of_le_of_ne hy_Icc.1 ?_, lt_of_le_of_ne hy_Icc.2 ?_⟩, hy_eq⟩
    · intro heq; subst heq; linarith [hφ_η j.castSucc]
    · intro heq; subst heq; linarith [hφ_x j]
  have hex_right : ∀ j : Fin (2 * n - d + 1),
      ∃ y ∈ Set.Ioo (x j) (η j.succ), φ y = ε / 2 := fun j ↦ by
    have hsub : Set.Icc (x j) (η j.succ) ⊆ Set.Icc (-1 : ℝ) 1 :=
      Set.Icc_subset_Icc (hx_Icc j).1 (hη_Icc j.succ).2
    obtain ⟨y, hy_Icc, hy_eq⟩ := intermediate_value_Icc (hord j).2.le (hcont_φ.mono hsub)
      ⟨(hφ_x j).le, (hφ_η j.succ).le⟩
    refine ⟨y, ⟨lt_of_le_of_ne hy_Icc.1 ?_, lt_of_le_of_ne hy_Icc.2 ?_⟩, hy_eq⟩
    · intro heq; subst heq; linarith [hφ_x j]
    · intro heq; subst heq; linarith [hφ_η j.succ]
  choose yL hyL_mem hyL_eq using hex_left
  choose yR hyR_mem hyR_eq using hex_right
  let y : Fin (2 * n - d + 1) × Bool → ℝ := fun p ↦ if p.2 then yR p.1 else yL p.1
  have hy_bounds : ∀ p : Fin (2 * n - d + 1) × Bool,
      η p.1.castSucc < y p ∧ y p < η p.1.succ := by
    rintro ⟨j, b⟩
    cases b
    · exact ⟨(hyL_mem j).1, (hyL_mem j).2.trans (hord j).2⟩
    · exact ⟨(hord j).1.trans (hyR_mem j).1, (hyR_mem j).2⟩
  have hy_Icc : ∀ p : Fin (2 * n - d + 1) × Bool, y p ∈ Set.Icc (-1 : ℝ) 1 := fun p ↦
    ⟨(hη_Icc p.1.castSucc).1.trans (hy_bounds p).1.le,
      (hy_bounds p).2.le.trans (hη_Icc p.1.succ).2⟩
  have hy_φ : ∀ p : Fin (2 * n - d + 1) × Bool, φ (y p) = ε / 2 := by
    rintro ⟨j, b⟩; cases b <;> [exact hyL_eq j; exact hyR_eq j]
  have hy_inj : Function.Injective y := by
    rintro ⟨j₁, b₁⟩ ⟨j₂, b₂⟩ heq
    rcases lt_trichotomy j₁ j₂ with hlt_j | rfl | hgt_j
    · have hle_η : η j₁.succ ≤ η j₂.castSucc :=
        hη_mono.monotone (Fin.succ_le_castSucc_iff.mpr hlt_j)
      linarith [(hy_bounds (j₁, b₁)).2, (hy_bounds (j₂, b₂)).1]
    · cases b₁ <;> cases b₂
      · rfl
      · exfalso; dsimp [y] at heq; linarith [(hyL_mem j₁).2, (hyR_mem j₁).1]
      · exfalso; dsimp [y] at heq; linarith [(hyL_mem j₁).2, (hyR_mem j₁).1]
      · rfl
    · have hle_η : η j₂.succ ≤ η j₁.castSucc :=
        hη_mono.monotone (Fin.succ_le_castSucc_iff.mpr hgt_j)
      linarith [(hy_bounds (j₂, b₂)).2, (hy_bounds (j₁, b₁)).1]
  obtain ⟨hζ_num, hζ_den⟩ := mem_ratApproxClass_iff.mp hζ_mem
  obtain ⟨hr_num, hr_den⟩ := mem_ratApproxClass_iff.mp hr_mem
  set A : ℂ[X] := ζ.num * r.denom - r.num * ζ.denom
  set B : ℂ[X] := ζ.denom * r.denom
  have hdeg_A : A.natDegree ≤ 2 * n - d := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact Polynomial.natDegree_mul_le.trans (by omega)
    · exact Polynomial.natDegree_mul_le.trans (by omega)
  have hdeg_B : B.natDegree ≤ 2 * n - d :=
    Polynomial.natDegree_mul_le.trans (by omega)
  set M : ℂ[X] := A * conjPoly A - Polynomial.C (((ε / 2) ^ 2 : ℝ) : ℂ) * (B * conjPoly B)
  have hdeg_M : M.natDegree ≤ 2 * (2 * n - d) := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine Polynomial.natDegree_mul_le.trans ?_
      rw [natDegree_conjPoly]; omega
    · refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_mul_le.trans ?_)
      rw [natDegree_conjPoly]; omega
  have heval_M : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      M.eval (t : ℂ) = (((φ t ^ 2 - (ε / 2) ^ 2) * ‖B.eval (t : ℂ)‖ ^ 2 : ℝ) : ℂ) ∧
        B.eval (t : ℂ) ≠ 0 := fun t ht ↦ by
    have hζ_ne : ζ.denom.eval (t : ℂ) ≠ 0 :=
      isPoleFreeOn_iff.mp hζ_pf (t : ℂ) (mem_realUnitIcc_iff.mpr ⟨t, ht, rfl⟩)
    have hr_ne : r.denom.eval (t : ℂ) ≠ 0 :=
      isPoleFreeOn_iff.mp hr_pf (t : ℂ) (mem_realUnitIcc_iff.mpr ⟨t, ht, rfl⟩)
    have hB_ne : B.eval (t : ℂ) ≠ 0 := by
      rw [Polynomial.eval_mul]; exact mul_ne_zero hζ_ne hr_ne
    have hA_eq : A.eval (t : ℂ) =
        (ratEval ζ (t : ℂ) - ratEval r (t : ℂ)) * B.eval (t : ℂ) := by
      simp only [A, B, Polynomial.eval_sub, Polynomial.eval_mul, ratEval_eq_eval_div]
      field_simp [hζ_ne, hr_ne]
    have hnorm_A : ‖A.eval (t : ℂ)‖ = φ t * ‖B.eval (t : ℂ)‖ := by
      rw [hA_eq, norm_mul]
    refine ⟨?_, hB_ne⟩
    simp only [M, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      eval_conjPoly_ofReal, mul_star_eq_norm_sq, hnorm_A]
    push_cast; ring
  have hM_zero : M = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero M
      (f := fun p : Fin (2 * n - d + 1) × Bool ↦ (y p : ℂ))
      (Complex.ofReal_injective.comp hy_inj) (fun p ↦ ?_) ?_
    · rw [(heval_M (y p) (hy_Icc p)).1, hy_φ p, sub_self, zero_mul, Complex.ofReal_zero]
    · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      omega
  obtain ⟨hM_x0, hB_x0⟩ := heval_M (x 0) (hx_Icc 0)
  rw [hM_zero, Polynomial.eval_zero] at hM_x0
  have hreal_zero : (φ (x 0) ^ 2 - (ε / 2) ^ 2) * ‖B.eval (x 0 : ℂ)‖ ^ 2 = 0 :=
    Complex.ofReal_eq_zero.mp hM_x0.symm
  have hB_pos : 0 < ‖B.eval (x 0 : ℂ)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hB_x0)
  have hφ_nonneg : 0 ≤ φ (x 0) := norm_nonneg _
  have hφ_lt : φ (x 0) < ε / 2 := hφ_x 0
  have hsq_lt : φ (x 0) ^ 2 < (ε / 2) ^ 2 := by nlinarith
  nlinarith

/-- Imaginary-axis transfer of the de la Vallée Poussin-type lower bound: if
`r ∈ ratApproxClass (n - d)` (`d ≤ n`) is pole-free on `imagUnitIcc` and interpolates
`expScaled ω` at `Complex.I * x j` with interlaced local extrema `η j` in `[-1, 1]`, then
`chebyshevError n ω` is at least half the minimum error of `r` across `Complex.I * η j`. -/
theorem le_chebyshevError_of_imag_nonuniformInterpExtrema {n d : ℕ} (hd : d ≤ n) {ω : ℝ}
    {r : RatFunc ℂ} {x : Fin (2 * n - d + 1) → ℝ} {η : Fin (2 * n - d + 2) → ℝ}
    (hr : r ∈ ratApproxClass (n - d)) (hpf : IsPoleFreeOn r imagUnitIcc)
    (hinterp : ∀ j : Fin (2 * n - d + 1),
      ratEval r (Complex.I * (x j : ℂ)) = expScaled ω (Complex.I * (x j : ℂ)))
    (hη0 : -1 ≤ η 0) (hηlast : η (Fin.last (2 * n - d + 1)) ≤ 1)
    (hord : ∀ j : Fin (2 * n - d + 1), η j.castSucc < x j ∧ x j < η j.succ)
    (hmax_left : ∀ t ∈ Set.Ico (-1 : ℝ) (x ⟨0, Nat.succ_pos _⟩),
      ‖ratEval r (Complex.I * (t : ℂ)) - expScaled ω (Complex.I * (t : ℂ))‖ ≤
        ‖ratEval r (Complex.I * (η 0 : ℂ)) - expScaled ω (Complex.I * (η 0 : ℂ))‖)
    (hmax_mid : ∀ j : Fin (2 * n - d),
      ∀ t ∈ Set.Ioo (x ⟨j, by omega⟩) (x ⟨j + 1, by omega⟩),
        ‖ratEval r (Complex.I * (t : ℂ)) - expScaled ω (Complex.I * (t : ℂ))‖ ≤
          ‖ratEval r (Complex.I * (η ⟨j + 1, by omega⟩ : ℂ)) -
            expScaled ω (Complex.I * (η ⟨j + 1, by omega⟩ : ℂ))‖)
    (hmax_right : ∀ t ∈ Set.Ioc (x (Fin.last (2 * n - d))) 1,
      ‖ratEval r (Complex.I * (t : ℂ)) - expScaled ω (Complex.I * (t : ℂ))‖ ≤
        ‖ratEval r (Complex.I * (η (Fin.last (2 * n - d + 1)) : ℂ)) -
          expScaled ω (Complex.I * (η (Fin.last (2 * n - d + 1)) : ℂ))‖) :
    (1 / 2 : ℝ) *
        (Finset.univ.image fun j : Fin (2 * n - d + 2) ↦
          ‖ratEval r (Complex.I * (η j : ℂ)) -
            expScaled ω (Complex.I * (η j : ℂ))‖).min' (Finset.univ_nonempty.image _) ≤
      chebyshevError n ω := by
  set f : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))
  set ζ : RatFunc ℂ := ratScale Complex.I r
  have hf_cont : ContinuousOn f (Set.Icc (-1 : ℝ) 1) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn
  have hζ_mem : ζ ∈ ratApproxClass (n - d) := ratScale_mem_ratApproxClass Complex.I hr
  have hζ_pf : IsPoleFreeOn ζ realUnitIcc := by
    rw [isPoleFreeOn_iff]
    intro z hz h0
    obtain ⟨t, ht, rfl⟩ := mem_realUnitIcc_iff.mp hz
    rw [denom_ratScale_eval_eq_zero_iff Complex.I_ne_zero] at h0
    exact isPoleFreeOn_iff.mp hpf (Complex.I * (t : ℂ)) (mem_imagUnitIcc_iff.mpr ⟨t, ht, rfl⟩) h0
  have heval_eq : ∀ t : ℝ,
      ratEval ζ (t : ℂ) - f t =
        ratEval r (Complex.I * (t : ℂ)) - expScaled ω (Complex.I * (t : ℂ)) := fun t ↦ by
    dsimp [ζ, f]
    rw [ratEval_ratScale Complex.I_ne_zero, expScaled_imag]
  have hcfg : IsNonuniformInterpExtrema n d f ζ x η := by
    refine isNonuniformInterpExtrema_iff.mpr ⟨hζ_mem, hζ_pf, fun j ↦ ?_,
      ⟨hη0, hηlast, hord⟩, fun t ht ↦ ?_, fun j t ht ↦ ?_, fun t ht ↦ ?_⟩
    · dsimp [ζ, f]
      rw [ratEval_ratScale Complex.I_ne_zero, hinterp j, expScaled_imag]
    · rw [heval_eq t, heval_eq (η 0)]; exact hmax_left t ht
    · rw [heval_eq t, heval_eq (η ⟨j + 1, by omega⟩)]; exact hmax_mid j t ht
    · rw [heval_eq t, heval_eq (η (Fin.last (2 * n - d + 1)))]; exact hmax_right t ht
  have hbound := le_realRatBestError_of_nonuniformInterpExtrema hd hf_cont hcfg
  rw [realRatBestError_exp_eq_chebyshevError n ω] at hbound
  simp_rw [heval_eq] at hbound
  exact hbound

/-- Uniform-equioscillation specialization on `imagUnitIcc`: when `r ∈ ratApproxClass (n - d)`
(`d ≤ n`) is pole-free on `imagUnitIcc`, interpolates `expScaled ω` at `x j`, and attains its
global uniform error norm at every `η j`, half of that uniform error bounds `chebyshevError n ω`
from below. -/
theorem half_mul_le_chebyshevError_of_imag_equioscillation {n d : ℕ} (hd : d ≤ n) {ω : ℝ}
    {r : RatFunc ℂ} {x : Fin (2 * n - d + 1) → ℝ} {η : Fin (2 * n - d + 2) → ℝ}
    (hr : r ∈ ratApproxClass (n - d)) (hpf : IsPoleFreeOn r imagUnitIcc)
    (hinterp : ∀ j : Fin (2 * n - d + 1),
      ratEval r (Complex.I * (x j : ℂ)) = expScaled ω (Complex.I * (x j : ℂ)))
    (hη0 : -1 ≤ η 0) (hηlast : η (Fin.last (2 * n - d + 1)) ≤ 1)
    (hord : ∀ j : Fin (2 * n - d + 1), η j.castSucc < x j ∧ x j < η j.succ)
    (hequi : ∀ j : Fin (2 * n - d + 2),
      ‖ratEval r (Complex.I * (η j : ℂ)) - expScaled ω (Complex.I * (η j : ℂ))‖ =
        imagUniformNorm (fun z ↦ ratEval r z - expScaled ω z)) :
    (1 / 2 : ℝ) * imagUniformNorm (fun z ↦ ratEval r z - expScaled ω z) ≤
      chebyshevError n ω := by
  have hcont : ContinuousOn
      (fun t : ℝ ↦ ratEval r (Complex.I * (t : ℂ)) - expScaled ω (Complex.I * (t : ℂ)))
      (Set.Icc (-1 : ℝ) 1) := by
    have hexp : ContinuousOn (expScaled ω) imagUnitIcc := by
      have hfun : expScaled ω = fun z : ℂ ↦ Complex.exp ((ω : ℂ) * z) := funext (expScaled_apply ω)
      rw [hfun]
      exact (Complex.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    exact (hpf.continuousOn_ratEval.sub hexp).comp
      (continuous_const.mul Complex.continuous_ofReal).continuousOn
      (fun t ht ↦ mem_imagUnitIcc_iff.mpr ⟨t, ht, rfl⟩)
  have hη_mono : StrictMono η :=
    Fin.strictMono_iff_lt_succ.mpr fun j ↦ (hord j).1.trans (hord j).2
  have hx_le_one : ∀ j : Fin (2 * n - d + 1), x j ≤ 1 := fun j ↦
    (hord j).2.le.trans ((hη_mono.monotone (Fin.le_last j.succ)).trans hηlast)
  have hneg_one_le_x : ∀ j : Fin (2 * n - d + 1), -1 ≤ x j := fun j ↦
    (hη0.trans (hη_mono.monotone (Fin.zero_le j.castSucc))).trans (hord j).1.le
  have hbound := le_chebyshevError_of_imag_nonuniformInterpExtrema hd hr hpf hinterp hη0 hηlast
    hord
    (fun t ht ↦ by
      rw [hequi 0]
      exact norm_le_imagUniformNorm (g := fun z ↦ ratEval r z - expScaled ω z) hcont
        ⟨ht.1, ht.2.le.trans (hx_le_one _)⟩)
    (fun j t ht ↦ by
      rw [hequi ⟨j + 1, by omega⟩]
      exact norm_le_imagUniformNorm (g := fun z ↦ ratEval r z - expScaled ω z) hcont
        ⟨(hneg_one_le_x ⟨j, by omega⟩).trans ht.1.le, ht.2.le.trans (hx_le_one ⟨j + 1, by omega⟩)⟩)
    (fun t ht ↦ by
      rw [hequi (Fin.last (2 * n - d + 1))]
      exact norm_le_imagUniformNorm (g := fun z ↦ ratEval r z - expScaled ω z) hcont
        ⟨(hneg_one_le_x _).trans ht.1.le, ht.2⟩)
  have hmin : (Finset.univ.image fun j : Fin (2 * n - d + 2) ↦
      ‖ratEval r (Complex.I * (η j : ℂ)) - expScaled ω (Complex.I * (η j : ℂ))‖).min'
        (Finset.univ_nonempty.image _) =
      imagUniformNorm (fun z ↦ ratEval r z - expScaled ω z) := by
    apply le_antisymm
    · rw [← hequi 0]
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ (0 : Fin _)))
    · refine Finset.le_min' _ _ _ fun v hv ↦ ?_
      rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
      exact (hequi j).ge
  rwa [hmin] at hbound

/-! ### Large-frequency regime $\omega \ge (n + 1)\pi$ -/

private lemma star_linear_div_eq_exp_two_arctan {z₀ : ℂ} {x : ℝ} (ha : z₀.re ≠ 0) :
    star (Complex.I * (x : ℂ) - z₀) / (Complex.I * (x : ℂ) - z₀) =
      Complex.exp (Complex.I * ((2 * Real.arctan ((x - z₀.im) / z₀.re) : ℝ) : ℂ)) := by
  set a : ℝ := z₀.re
  set b : ℝ := z₀.im
  set t : ℝ := (x - b) / a
  set θ : ℝ := Real.arctan t
  have hz₀ : z₀ = (a : ℂ) + (b : ℂ) * Complex.I := (Complex.re_add_im z₀).symm
  have hxb : x - b = a * t := by dsimp [t]; field_simp [ha]
  have hcos_pos : 0 < Real.cos θ := Real.cos_arctan_pos t
  have hcos_ne : (Real.cos θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos_pos.ne'
  have htan : t = Real.sin θ / Real.cos θ := by
    rw [← Real.tan_eq_sin_div_cos, Real.tan_arctan]
  have hden_factor : Complex.I * (x : ℂ) - z₀ = (-a : ℂ) * (1 - Complex.I * (t : ℂ)) := by
    rw [hz₀]
    have h1 : (x : ℂ) - (b : ℂ) = ((a * t : ℝ) : ℂ) := by exact_mod_cast hxb
    calc Complex.I * (x : ℂ) - ((a : ℂ) + (b : ℂ) * Complex.I)
        = -(a : ℂ) + Complex.I * ((x : ℂ) - (b : ℂ)) := by ring
      _ = -(a : ℂ) + Complex.I * ((a * t : ℝ) : ℂ) := by rw [h1]
      _ = (-a : ℂ) * (1 - Complex.I * (t : ℂ)) := by push_cast; ring
  have hnum_factor : star (Complex.I * (x : ℂ) - z₀) =
      (-a : ℂ) * (1 + Complex.I * (t : ℂ)) := by
    rw [hden_factor, star_mul', RCLike.star_def]
    simp [Complex.conj_ofReal, Complex.conj_I]
  have ha_neg_ne : (-a : ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr ha)
  have hexp_pos : (1 + Complex.I * (t : ℂ)) * (Real.cos θ : ℂ) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [htan, Complex.ofReal_div]
    calc (1 + Complex.I * ((Real.sin θ : ℂ) / (Real.cos θ : ℂ))) * (Real.cos θ : ℂ)
        = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by field_simp [hcos_ne]
      _ = Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I := by
        rw [Complex.ofReal_cos, Complex.ofReal_sin]
      _ = Complex.exp ((θ : ℂ) * Complex.I) := Complex.cos_add_sin_I (θ : ℂ)
  have hexp_neg : (1 - Complex.I * (t : ℂ)) * (Real.cos θ : ℂ) =
      Complex.exp (-((θ : ℂ) * Complex.I)) := by
    rw [htan, Complex.ofReal_div]
    calc (1 - Complex.I * ((Real.sin θ : ℂ) / (Real.cos θ : ℂ))) * (Real.cos θ : ℂ)
        = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by field_simp [hcos_ne]
      _ = Complex.cos (-(θ : ℂ)) + Complex.sin (-(θ : ℂ)) * Complex.I := by
        rw [Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos, Complex.ofReal_sin]; ring
      _ = Complex.exp (-((θ : ℂ) * Complex.I)) := by
        simpa [neg_mul] using Complex.cos_add_sin_I (-(θ : ℂ))
  rw [hnum_factor, hden_factor, mul_div_mul_left _ _ ha_neg_ne,
    ← mul_div_mul_right _ _ hcos_ne, hexp_pos, hexp_neg, ← Complex.exp_sub]
  congr 1; push_cast; ring

private lemma exists_phase_of_zero_free_imag :
    ∀ (m : ℕ) (p : ℂ[X]), p.natDegree = m → p ≠ 0 →
      (∀ x : ℝ, p.eval (Complex.I * (x : ℂ)) ≠ 0) →
      ∃ g : ℝ → ℝ, Continuous g ∧
        (∀ x : ℝ, (paraConj p).eval (Complex.I * (x : ℂ)) / p.eval (Complex.I * (x : ℂ)) =
          Complex.exp (Complex.I * (g x : ℂ))) ∧
        g 1 - g (-1) ≤ 2 * (m : ℝ) * Real.pi
  | 0, p, hdeg, hp0, _ => by
    have hpC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
    set c : ℂ := p.coeff 0
    have hc0 : c ≠ 0 := fun h0 ↦ hp0 (by rw [hpC, h0, map_zero])
    set u : ℂ := star c / c
    have hu_norm : ‖u‖ = 1 := by
      dsimp [u]; rw [norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hc0)]
    refine ⟨fun _ ↦ Complex.arg u, continuous_const, fun x ↦ ?_, by simp⟩
    rw [hpC, paraConj_C, Polynomial.eval_C, Polynomial.eval_C]
    have hexp := Complex.norm_mul_exp_arg_mul_I u
    rw [hu_norm, Complex.ofReal_one, one_mul, mul_comm] at hexp
    exact hexp.symm
  | m + 1, p, hdeg, hp0, hp_imag => by
    have hdeg_ne : p.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree hp0, hdeg]; exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    obtain ⟨z₀, hz₀⟩ := (IsAlgClosed.splits p).exists_eval_eq_zero hdeg_ne
    obtain ⟨q, hq_eq⟩ := Polynomial.dvd_iff_isRoot.mpr hz₀
    have hL0 : (Polynomial.X - Polynomial.C z₀ : ℂ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero z₀
    have hq0 : q ≠ 0 := fun h0 ↦ hp0 (by rw [hq_eq, h0, mul_zero])
    have hq_deg : q.natDegree = m := by
      have hmul := Polynomial.natDegree_mul hL0 hq0
      rw [← hq_eq, hdeg, Polynomial.natDegree_X_sub_C] at hmul; omega
    have hq_imag : ∀ x : ℝ, q.eval (Complex.I * (x : ℂ)) ≠ 0 := fun x h0 ↦
      hp_imag x (by rw [hq_eq, Polynomial.eval_mul, h0, mul_zero])
    have ha : z₀.re ≠ 0 := fun ha0 ↦ by
      have hz_im : z₀ = Complex.I * (z₀.im : ℂ) := by
        conv_lhs => rw [← Complex.re_add_im z₀, ha0]
        simp [mul_comm]
      exact hp_imag z₀.im (hz_im ▸ hz₀)
    obtain ⟨gq, hgq_cont, hgq_exp, hgq_var⟩ :=
      exists_phase_of_zero_free_imag m q hq_deg hq0 hq_imag
    let g : ℝ → ℝ := fun x ↦ 2 * Real.arctan ((x - z₀.im) / z₀.re) + gq x
    have hg_cont : Continuous g := by
      refine (continuous_const.mul (Real.continuous_arctan.comp ?_)).add hgq_cont
      exact (continuous_id.sub continuous_const).div_const z₀.re
    refine ⟨g, hg_cont, fun x ↦ ?_, ?_⟩
    · rw [hq_eq, paraConj_mul, Polynomial.eval_mul, Polynomial.eval_mul, mul_div_mul_comm,
        eval_paraConj_imag (Polynomial.X - Polynomial.C z₀) x, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, star_linear_div_eq_exp_two_arctan ha, hgq_exp x,
        ← Complex.exp_add]
      dsimp [g]; push_cast; ring_nf
    · have hlt1 := Real.arctan_lt_pi_div_two ((1 - z₀.im) / z₀.re)
      have hlt2 := Real.neg_pi_div_two_lt_arctan ((-1 - z₀.im) / z₀.re)
      dsimp [g]; push_cast; linarith

private lemma continuousOn_imag_sub_expScaled {r : RatFunc ℂ} (hpf : IsPoleFreeOn r imagUnitIcc)
    (ω : ℝ) :
    ContinuousOn (fun x : ℝ ↦ ratEval r (Complex.I * (x : ℂ)) - expScaled ω (Complex.I * (x : ℂ)))
      (Set.Icc (-1 : ℝ) 1) := by
  have hexp : ContinuousOn (expScaled ω) imagUnitIcc := by
    have hfun : expScaled ω = fun z : ℂ ↦ Complex.exp ((ω : ℂ) * z) := funext (expScaled_apply ω)
    rw [hfun]; exact (Complex.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  exact (hpf.continuousOn_ratEval.sub hexp).comp
    (continuous_const.mul Complex.continuous_ofReal).continuousOn
    (fun x hx ↦ mem_imagUnitIcc_iff.mpr ⟨x, hx, rfl⟩)

private lemma imagUniformNorm_sub_expScaled_le_two {n : ℕ} {r : RatFunc ℂ}
    (hr : r ∈ unitaryApproxClass n) (ω : ℝ) :
    imagUniformNorm (fun z ↦ ratEval r z - expScaled ω z) ≤ 2 := by
  have hpf := isPoleFreeOn_imagUnitIcc_of_mem_unitaryApproxClass hr
  rw [imagUniformNorm_le_iff (g := fun z ↦ ratEval r z - expScaled ω z)
    (continuousOn_imag_sub_expScaled hpf ω)]
  intro x _
  calc ‖ratEval r (Complex.I * (x : ℂ)) - expScaled ω (Complex.I * (x : ℂ))‖
      ≤ ‖ratEval r (Complex.I * (x : ℂ))‖ + ‖expScaled ω (Complex.I * (x : ℂ))‖ := norm_sub_le _ _
    _ = 1 + 1 := by rw [(mem_unitaryApproxClass_iff.mp hr).2 x, norm_expScaled_imag]
    _ = 2 := by norm_num

/-- In the large-frequency regime $\omega \ge (n + 1)\pi$, every unitary rational function
`r ∈ unitaryApproxClass n` has uniform error `2` to `expScaled ω` on `imagUnitIcc`. -/
theorem imagUniformNorm_sub_expScaled_eq_two_of_ge {n : ℕ} {ω : ℝ}
    (hω : ((n : ℝ) + 1) * Real.pi ≤ ω) {r : RatFunc ℂ} (hr : r ∈ unitaryApproxClass n) :
    imagUniformNorm (fun z ↦ ratEval r z - expScaled ω z) = 2 := by
  apply le_antisymm (imagUniformNorm_sub_expScaled_le_two hr ω)
  obtain ⟨p, hp_deg, hp0, hp_imag, -, hr_eq⟩ :=
    mem_unitaryApproxClass_iff_exists_paraConj.mp hr
  obtain ⟨g, hg_cont, hg_exp, hg_var⟩ :=
    exists_phase_of_zero_free_imag p.natDegree p rfl hp0 hp_imag
  have hdeg_le : (p.natDegree : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hp_deg
  have hg_var_n : g 1 - g (-1) ≤ 2 * (n : ℝ) * Real.pi :=
    hg_var.trans (by nlinarith [Real.pi_pos])
  let h : ℝ → ℝ := fun x ↦ ω * x - g x
  have hh_cont : Continuous h := (continuous_const.mul continuous_id).sub hg_cont
  have hh_diff : 2 * Real.pi ≤ h 1 - h (-1) := by
    dsimp [h]; nlinarith [Real.pi_pos]
  set ℓ : ℤ := ⌊(h (-1) / Real.pi + 1) / 2⌋
  have hℓ_le : (ℓ : ℝ) ≤ (h (-1) / Real.pi + 1) / 2 := Int.floor_le _
  have hℓ_gt : (h (-1) / Real.pi + 1) / 2 < (ℓ : ℝ) + 1 := Int.lt_floor_add_one _
  have htarget_mem : (2 * (ℓ : ℝ) + 1) * Real.pi ∈ Set.Icc (h (-1)) (h 1) := by
    constructor
    · have h1 : h (-1) / Real.pi < 2 * (ℓ : ℝ) + 1 := by linarith
      exact ((div_lt_iff₀ Real.pi_pos).mp h1).le
    · have h2 : 2 * (ℓ : ℝ) + 1 ≤ h (-1) / Real.pi + 2 := by linarith
      have h3 : (2 * (ℓ : ℝ) + 1) * Real.pi ≤ h (-1) + 2 * Real.pi := by
        have := (le_div_iff₀ Real.pi_pos).mp (by linarith : 2 * (ℓ : ℝ) - 1 ≤ h (-1) / Real.pi)
        nlinarith [Real.pi_pos]
      linarith
  obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ :=
    intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hh_cont.continuousOn htarget_mem
  have hr_eval : ratEval r (Complex.I * (x₀ : ℂ)) = Complex.exp (Complex.I * (g x₀ : ℂ)) := by
    rw [hr_eq, ratEval_div_algebraMap_of_eval_ne_zero (hp_imag x₀), hg_exp x₀]
  have hexp_opp : expScaled ω (Complex.I * (x₀ : ℂ)) = -ratEval r (Complex.I * (x₀ : ℂ)) := by
    have hωx : ω * x₀ = g x₀ + (2 * (ℓ : ℝ) + 1) * Real.pi := by
      dsimp [h] at hx₀_eq; linarith
    have hexp_arg : (ω : ℂ) * (Complex.I * (x₀ : ℂ)) =
        (Complex.I * (g x₀ : ℂ) + (Real.pi : ℂ) * Complex.I) +
          (ℓ : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      calc (ω : ℂ) * (Complex.I * (x₀ : ℂ))
          = Complex.I * ((ω * x₀ : ℝ) : ℂ) := by push_cast; ring
        _ = Complex.I * ((g x₀ + (2 * (ℓ : ℝ) + 1) * Real.pi : ℝ) : ℂ) := by rw [hωx]
        _ = _ := by push_cast; ring
    rw [expScaled_apply, hexp_arg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
      Complex.exp_add_pi_mul_I, hr_eval]
  have hnorm_two : ‖ratEval r (Complex.I * (x₀ : ℂ)) - expScaled ω (Complex.I * (x₀ : ℂ))‖ = 2 := by
    rw [hexp_opp, sub_neg_eq_add, ← two_mul, norm_mul, (mem_unitaryApproxClass_iff.mp hr).2 x₀,
      mul_one]
    norm_num
  have hpf := isPoleFreeOn_imagUnitIcc_of_mem_unitaryApproxClass hr
  rw [← hnorm_two]
  exact norm_le_imagUniformNorm (g := fun z ↦ ratEval r z - expScaled ω z)
    (continuousOn_imag_sub_expScaled hpf ω) hx₀_mem

/-- For $\omega \ge (n + 1)\pi$, the unitary best approximation error equals `2`. -/
theorem unitaryError_eq_two_of_ge (n : ℕ) {ω : ℝ} (hω : ((n : ℝ) + 1) * Real.pi ≤ ω) :
    unitaryError n ω = 2 :=
  le_antisymm (unitaryError_le_two n ω)
    (le_unitaryError_iff.mpr fun _ hr ↦ (imagUniformNorm_sub_expScaled_eq_two_of_ge hω hr).ge)

/-- For $\omega \ge (n + 1)\pi$, a rational function is a unitary best approximant of degree at
most `n` if and only if it belongs to `unitaryApproxClass n`. -/
theorem isUnitaryBestApproximant_iff_mem_of_ge {n : ℕ} {ω : ℝ}
    (hω : ((n : ℝ) + 1) * Real.pi ≤ ω) {r : RatFunc ℂ} :
    IsUnitaryBestApproximant n ω r ↔ r ∈ unitaryApproxClass n :=
  ⟨fun h ↦ (isUnitaryBestApproximant_iff.mp h).1, fun hr ↦
    isUnitaryBestApproximant_iff.mpr
      ⟨hr, (imagUniformNorm_sub_expScaled_eq_two_of_ge hω hr).trans
        (unitaryError_eq_two_of_ge n hω).symm⟩⟩

private lemma ratEval_neg_one_pow (n : ℕ) (z : ℂ) :
    ratEval ((-1 : RatFunc ℂ) ^ n) z = (-1 : ℂ) ^ n := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h1 : (-1 : RatFunc ℂ) ^ (k + k) = 1 := by rw [← two_mul, pow_mul]; norm_num
    have h2 : (-1 : ℂ) ^ (k + k) = 1 := by rw [← two_mul, pow_mul]; norm_num
    rw [h1, h2, ratEval_one]
  · have h1 : (-1 : RatFunc ℂ) ^ (2 * k + 1) = -1 := by rw [pow_add, pow_one, pow_mul]; norm_num
    have h2 : (-1 : ℂ) ^ (2 * k + 1) = -1 := by rw [pow_add, pow_one, pow_mul]; norm_num
    rw [h1, h2, ratEval_neg, ratEval_one]

private lemma exp_I_mul_two_sub_nat_pi (j n : ℕ) :
    Complex.exp (Complex.I * (((2 * (j : ℝ) - (n : ℝ)) * Real.pi : ℝ) : ℂ)) = (-1 : ℂ) ^ n := by
  have harg : Complex.I * (((2 * (j : ℝ) - (n : ℝ)) * Real.pi : ℝ) : ℂ) =
      -((n : ℂ) * ((Real.pi : ℂ) * Complex.I)) + (j : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast; ring
  have hinv : ((-1 : ℂ) ^ n)⁻¹ = (-1 : ℂ) ^ n := by
    rw [← inv_pow, show (-1 : ℂ)⁻¹ = -1 by norm_num]
  rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one, Complex.exp_neg,
    Complex.exp_nat_mul, Complex.exp_pi_mul_I, hinv]

private lemma exp_I_mul_two_sub_nat_sub_one_pi (j n : ℕ) :
    Complex.exp (Complex.I * (((2 * (j : ℝ) - (n : ℝ) - 1) * Real.pi : ℝ) : ℂ)) =
      -((-1 : ℂ) ^ n) := by
  have harg : Complex.I * (((2 * (j : ℝ) - (n : ℝ) - 1) * Real.pi : ℝ) : ℂ) =
      Complex.I * (((2 * (j : ℝ) - (n : ℝ)) * Real.pi : ℝ) : ℂ) -
        (Real.pi : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.exp_sub_pi_mul_I, exp_I_mul_two_sub_nat_pi]

/-- For $\omega \ge (n + 1)\pi$, the Chebyshev rational approximation error equals `1`. -/
theorem chebyshevError_eq_one_of_ge (n : ℕ) {ω : ℝ} (hω : ((n : ℝ) + 1) * Real.pi ≤ ω) :
    chebyshevError n ω = 1 := by
  apply le_antisymm (chebyshevError_le_one n ω)
  have hω_pos : 0 < ω := lt_of_lt_of_le (by positivity) hω
  have hω_ne : ω ≠ 0 := hω_pos.ne'
  set ζ : RatFunc ℂ := (-1 : RatFunc ℂ) ^ n
  have hζ_u : ζ ∈ unitaryApproxClass 0 := neg_one_pow_mem_unitaryApproxClass 0 n
  have hζ_mem : ζ ∈ ratApproxClass (n - n) := by
    rw [Nat.sub_self]; exact unitaryApproxClass_subset_ratApproxClass 0 hζ_u
  have hζ_pf : IsPoleFreeOn ζ imagUnitIcc :=
    isPoleFreeOn_imagUnitIcc_of_mem_unitaryApproxClass hζ_u
  let x : Fin (2 * n - n + 1) → ℝ := fun j ↦ ((2 * (j : ℝ) - (n : ℝ)) * Real.pi) / ω
  let η : Fin (2 * n - n + 2) → ℝ := fun j ↦ ((2 * (j : ℝ) - (n : ℝ) - 1) * Real.pi) / ω
  have hinterp : ∀ j : Fin (2 * n - n + 1),
      ratEval ζ (Complex.I * (x j : ℂ)) = expScaled ω (Complex.I * (x j : ℂ)) := fun j ↦ by
    have hmul : ω * x j = (2 * (j : ℝ) - (n : ℝ)) * Real.pi := by dsimp [x]; field_simp [hω_ne]
    have hexp : expScaled ω (Complex.I * (x j : ℂ)) =
        Complex.exp (Complex.I * ((ω * x j : ℝ) : ℂ)) := by
      rw [expScaled_imag]; congr 1; push_cast; ring
    rw [ratEval_neg_one_pow, hexp, hmul, exp_I_mul_two_sub_nat_pi]
  have hη0 : -1 ≤ η 0 := by
    dsimp [η]
    rw [le_div_iff₀ hω_pos]
    simp only [Nat.cast_zero]
    linarith
  have hηlast : η (Fin.last (2 * n - n + 1)) ≤ 1 := by
    change ((2 * (((Fin.last (2 * n - n + 1) : ℕ) : ℝ)) - (n : ℝ) - 1) * Real.pi) / ω ≤ 1
    rw [div_le_iff₀ hω_pos, Fin.val_last]
    have hn : 2 * n - n + 1 = n + 1 := by omega
    rw [hn]; push_cast; linarith
  have hord : ∀ j : Fin (2 * n - n + 1), η j.castSucc < x j ∧ x j < η j.succ := fun j ↦ by
    change ((2 * ((j.castSucc : ℕ) : ℝ) - (n : ℝ) - 1) * Real.pi) / ω <
        ((2 * ((j : ℕ) : ℝ) - (n : ℝ)) * Real.pi) / ω ∧
      ((2 * ((j : ℕ) : ℝ) - (n : ℝ)) * Real.pi) / ω <
        ((2 * ((j.succ : ℕ) : ℝ) - (n : ℝ) - 1) * Real.pi) / ω
    rw [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    exact ⟨div_lt_div_of_pos_right (by nlinarith [Real.pi_pos]) hω_pos,
      div_lt_div_of_pos_right (by nlinarith [Real.pi_pos]) hω_pos⟩
  have hnorm_two : imagUniformNorm (fun z ↦ ratEval ζ z - expScaled ω z) = 2 := by
    have h0le : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hω0 : (((0 : ℕ) : ℝ) + 1) * Real.pi ≤ ω := by
      have : (((0 : ℕ) : ℝ) + 1) * Real.pi ≤ ((n : ℝ) + 1) * Real.pi := by
        simp only [Nat.cast_zero, zero_add]
        nlinarith [Real.pi_pos, h0le]
      exact this.trans hω
    exact imagUniformNorm_sub_expScaled_eq_two_of_ge (n := 0) hω0 hζ_u
  have hequi : ∀ j : Fin (2 * n - n + 2),
      ‖ratEval ζ (Complex.I * (η j : ℂ)) - expScaled ω (Complex.I * (η j : ℂ))‖ =
        imagUniformNorm (fun z ↦ ratEval ζ z - expScaled ω z) := fun j ↦ by
    have hmul : ω * η j = (2 * (j : ℝ) - (n : ℝ) - 1) * Real.pi := by
      dsimp [η]; field_simp [hω_ne]
    have hexp : expScaled ω (Complex.I * (η j : ℂ)) =
        Complex.exp (Complex.I * ((ω * η j : ℝ) : ℂ)) := by
      rw [expScaled_imag]; congr 1; push_cast; ring
    rw [hnorm_two, ratEval_neg_one_pow, hexp, hmul, exp_I_mul_two_sub_nat_sub_one_pi,
      sub_neg_eq_add, ← two_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one]
    norm_num
  have hle := half_mul_le_chebyshevError_of_imag_equioscillation (le_refl n) hζ_mem hζ_pf hinterp
    hη0 hηlast hord hequi
  rw [hnorm_two] at hle
  linarith

/-- For $\omega \ge (n + 1)\pi$, the zero rational function `0` is a Chebyshev best approximant of
degree at most `n`. -/
theorem isChebyshevApproximant_zero_of_ge (n : ℕ) {ω : ℝ} (hω : ((n : ℝ) + 1) * Real.pi ≤ ω) :
    IsChebyshevApproximant n ω 0 := by
  refine isChebyshevApproximant_iff.mpr
    ⟨zero_mem_ratApproxClass n, isPoleFreeOn_zero imagUnitIcc, ?_⟩
  rw [chebyshevError_eq_one_of_ge n hω]
  apply le_antisymm
  · rw [imagUniformNorm_le_iff (g := fun z ↦ ratEval 0 z - expScaled ω z)
      (continuousOn_imag_sub_expScaled (isPoleFreeOn_zero imagUnitIcc) ω)]
    intro x _; rw [ratEval_zero, zero_sub, norm_neg, norm_expScaled_imag]
  · have h0 : ‖ratEval (0 : RatFunc ℂ) (Complex.I * ((0 : ℝ) : ℂ)) -
        expScaled ω (Complex.I * ((0 : ℝ) : ℂ))‖ = 1 := by
      rw [ratEval_zero, zero_sub, norm_neg, norm_expScaled_imag]
    rw [← h0]
    exact norm_le_imagUniformNorm (g := fun z ↦ ratEval 0 z - expScaled ω z)
      (continuousOn_imag_sub_expScaled (isPoleFreeOn_zero imagUnitIcc) ω) ⟨by norm_num, by norm_num⟩

/-! ### Complete degree $n = 0$ exact analysis -/

/-- Degree-`0` rational functions in `ratApproxClass 0` are precisely the constant rational
functions `RatFunc.C c`. -/
theorem mem_ratApproxClass_zero_iff {r : RatFunc ℂ} :
    r ∈ ratApproxClass 0 ↔ ∃ c : ℂ, r = RatFunc.C c := by
  constructor
  · intro hr
    obtain ⟨hnum, hden⟩ := mem_ratApproxClass_iff.mp hr
    set c : ℂ := r.num.coeff 0
    have hnum_eq : r.num = Polynomial.C c :=
      Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hnum)
    have hden_deg : r.denom.natDegree = 0 := Nat.eq_zero_of_le_zero hden
    have hden_eq : r.denom = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hden_deg]
      have hlc : r.denom.coeff 0 = 1 := by
        rw [← hden_deg, ← Polynomial.leadingCoeff, r.monic_denom.leadingCoeff]
      rw [hlc, map_one]
    refine ⟨c, ?_⟩
    conv_lhs => rw [← RatFunc.num_div_denom r, hnum_eq, hden_eq, map_one, div_one]
    rw [RatFunc.algebraMap_C]
  · rintro ⟨c, rfl⟩; exact C_mem_ratApproxClass 0 c

/-- Degree-`0` unitary rational functions in `unitaryApproxClass 0` are precisely the unimodular
constant rational functions `RatFunc.C c` with `‖c‖ = 1`. -/
theorem mem_unitaryApproxClass_zero_iff {r : RatFunc ℂ} :
    r ∈ unitaryApproxClass 0 ↔ ∃ c : ℂ, ‖c‖ = 1 ∧ r = RatFunc.C c := by
  constructor
  · intro hr
    obtain ⟨hmem, hunit⟩ := mem_unitaryApproxClass_iff.mp hr
    obtain ⟨c, rfl⟩ := mem_ratApproxClass_zero_iff.mp hmem
    refine ⟨c, ?_, rfl⟩
    have h0 := hunit 0
    rwa [ratEval_C] at h0
  · rintro ⟨c, hc, rfl⟩
    exact mem_unitaryApproxClass_iff.mpr ⟨C_mem_ratApproxClass 0 c, fun x ↦ by rw [ratEval_C, hc]⟩

private lemma norm_sub_exp_I_mul_sq (c : ℂ) (θ : ℝ) :
    ‖c - Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 =
      (c.re - Real.cos θ) ^ 2 + (c.im - Real.sin θ) ^ 2 := by
  have hexp : Complex.exp (Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [mul_comm, ← Complex.cos_add_sin_I, Complex.ofReal_cos, Complex.ofReal_sin]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hexp]
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.sub_im,
    Complex.add_im, Complex.mul_im, zero_add]
  ring

/-- Pointwise upper bound $|\cos \omega - \mathrm{e}^{\mathrm{i}\omega x}| \le \sin \omega$ for
$\omega \in (0, \pi / 2]$ and $x \in [-1, 1]$. -/
theorem norm_cos_sub_exp_I_mul_le_sin {ω x : ℝ} (hω : ω ∈ Set.Ioc 0 (Real.pi / 2))
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ‖(Real.cos ω : ℂ) - Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ))‖ ≤ Real.sin ω := by
  have harg : Complex.I * (ω : ℂ) * (x : ℂ) = Complex.I * ((ω * x : ℝ) : ℂ) := by
    push_cast; ring
  rw [harg]
  have hsin_nonneg : 0 ≤ Real.sin ω :=
    Real.sin_nonneg_of_nonneg_of_le_pi hω.1.le (by linarith [hω.2, Real.pi_pos])
  have hcos_nonneg : 0 ≤ Real.cos ω :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hω.1, Real.pi_pos], hω.2⟩
  have habs_le : |ω * x| ≤ ω := by
    rw [abs_mul, abs_of_pos hω.1]
    exact mul_le_of_le_one_right hω.1.le (abs_le.mpr hx)
  have hcos_le : Real.cos ω ≤ Real.cos (ω * x) := by
    rw [← Real.cos_abs (ω * x)]
    exact Real.antitoneOn_cos ⟨abs_nonneg _, habs_le.trans (by linarith [hω.2, Real.pi_pos])⟩
      ⟨hω.1.le, by linarith [hω.2, Real.pi_pos]⟩ habs_le
  have hsq : ‖(Real.cos ω : ℂ) - Complex.exp (Complex.I * ((ω * x : ℝ) : ℂ))‖ ^ 2 ≤
      Real.sin ω ^ 2 := by
    rw [norm_sub_exp_I_mul_sq, Complex.ofReal_re, Complex.ofReal_im]
    have hcs1 := Real.sin_sq_add_cos_sq (ω * x)
    have hcs2 := Real.sin_sq_add_cos_sq ω
    nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) hsin_nonneg).mp hsq

private lemma imagUniformNorm_C_cos_eq_sin {ω : ℝ} (hω : ω ∈ Set.Ioc 0 (Real.pi / 2)) :
    imagUniformNorm (fun z ↦ ratEval (RatFunc.C (Real.cos ω : ℂ)) z - expScaled ω z) =
      Real.sin ω := by
  have hpf := isPoleFreeOn_C (Real.cos ω : ℂ) imagUnitIcc
  apply le_antisymm
  · rw [imagUniformNorm_le_iff (g := fun z ↦ ratEval (RatFunc.C (Real.cos ω : ℂ)) z - expScaled ω z)
      (continuousOn_imag_sub_expScaled hpf ω)]
    intro x hx
    rw [ratEval_C, expScaled_imag]
    exact norm_cos_sub_exp_I_mul_le_sin hω hx
  · have hsin_nonneg : 0 ≤ Real.sin ω :=
      Real.sin_nonneg_of_nonneg_of_le_pi hω.1.le (by linarith [hω.2, Real.pi_pos])
    have h1 : ‖ratEval (RatFunc.C (Real.cos ω : ℂ)) (Complex.I * ((1 : ℝ) : ℂ)) -
        expScaled ω (Complex.I * ((1 : ℝ) : ℂ))‖ = Real.sin ω := by
      have hsq : ‖ratEval (RatFunc.C (Real.cos ω : ℂ)) (Complex.I * ((1 : ℝ) : ℂ)) -
          expScaled ω (Complex.I * ((1 : ℝ) : ℂ))‖ ^ 2 = Real.sin ω ^ 2 := by
        rw [ratEval_C, expScaled_imag, Complex.ofReal_one, mul_one, norm_sub_exp_I_mul_sq,
          Complex.ofReal_re, Complex.ofReal_im]
        ring
      exact (sq_eq_sq₀ (norm_nonneg _) hsin_nonneg).mp hsq
    rw [← h1]
    exact norm_le_imagUniformNorm
      (g := fun z ↦ ratEval (RatFunc.C (Real.cos ω : ℂ)) z - expScaled ω z)
      (continuousOn_imag_sub_expScaled hpf ω) ⟨by norm_num, by norm_num⟩

private lemma sin_sq_add_dist_le_max_norm_sq (c : ℂ) (ω : ℝ) :
    (c.re - Real.cos ω) ^ 2 + c.im ^ 2 + Real.sin ω ^ 2 ≤
      imagUniformNorm (fun z ↦ ratEval (RatFunc.C c) z - expScaled ω z) ^ 2 := by
  have hpf := isPoleFreeOn_C c imagUnitIcc
  set M := imagUniformNorm (fun z ↦ ratEval (RatFunc.C c) z - expScaled ω z)
  have hpos1 : ‖ratEval (RatFunc.C c) (Complex.I * ((1 : ℝ) : ℂ)) -
      expScaled ω (Complex.I * ((1 : ℝ) : ℂ))‖ ≤ M :=
    norm_le_imagUniformNorm (g := fun z ↦ ratEval (RatFunc.C c) z - expScaled ω z)
      (continuousOn_imag_sub_expScaled hpf ω) ⟨by norm_num, by norm_num⟩
  have hneg1 : ‖ratEval (RatFunc.C c) (Complex.I * ((-1 : ℝ) : ℂ)) -
      expScaled ω (Complex.I * ((-1 : ℝ) : ℂ))‖ ≤ M :=
    norm_le_imagUniformNorm (g := fun z ↦ ratEval (RatFunc.C c) z - expScaled ω z)
      (continuousOn_imag_sub_expScaled hpf ω) ⟨by norm_num, by norm_num⟩
  have hsq1 : (c.re - Real.cos ω) ^ 2 + (c.im - Real.sin ω) ^ 2 ≤ M ^ 2 := by
    have h := sq_le_sq₀ (norm_nonneg _) (imagUniformNorm_nonneg _) |>.mpr hpos1
    rwa [ratEval_C, expScaled_imag, Complex.ofReal_one, mul_one, norm_sub_exp_I_mul_sq] at h
  have hsq2 : (c.re - Real.cos ω) ^ 2 + (c.im + Real.sin ω) ^ 2 ≤ M ^ 2 := by
    have h := sq_le_sq₀ (norm_nonneg _) (imagUniformNorm_nonneg _) |>.mpr hneg1
    have harg : Complex.I * (ω : ℂ) * ((-1 : ℝ) : ℂ) = Complex.I * ((-ω : ℝ) : ℂ) := by
      push_cast; ring
    rw [ratEval_C, expScaled_imag, harg, norm_sub_exp_I_mul_sq, Real.cos_neg, Real.sin_neg,
      sub_neg_eq_add] at h
    exact h
  linarith

private lemma one_add_norm_sq_le_max_norm_sq_of_pi_div_two_le (c : ℂ) {ω : ℝ}
    (hω : Real.pi / 2 ≤ ω) :
    ‖c‖ ^ 2 + 1 ≤
      imagUniformNorm (fun z ↦ ratEval (RatFunc.C c) z - expScaled ω z) ^ 2 := by
  have hω_pos : 0 < ω := lt_of_lt_of_le Real.pi_div_two_pos hω
  have hω_ne : ω ≠ 0 := hω_pos.ne'
  have hpf := isPoleFreeOn_C c imagUnitIcc
  set M := imagUniformNorm (fun z ↦ ratEval (RatFunc.C c) z - expScaled ω z)
  set x₁ : ℝ := (Real.pi / 2) / ω
  have hx₁ : x₁ ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by linarith [div_pos Real.pi_div_two_pos hω_pos], (div_le_one hω_pos).mpr hω⟩
  have hx₂ : -x₁ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx₁.2], by linarith [hx₁.1]⟩
  have hle1 : ‖ratEval (RatFunc.C c) (Complex.I * (x₁ : ℂ)) -
      expScaled ω (Complex.I * (x₁ : ℂ))‖ ≤ M :=
    norm_le_imagUniformNorm (g := fun z ↦ ratEval (RatFunc.C c) z - expScaled ω z)
      (continuousOn_imag_sub_expScaled hpf ω) hx₁
  have hle2 : ‖ratEval (RatFunc.C c) (Complex.I * ((-x₁ : ℝ) : ℂ)) -
      expScaled ω (Complex.I * ((-x₁ : ℝ) : ℂ))‖ ≤ M :=
    norm_le_imagUniformNorm (g := fun z ↦ ratEval (RatFunc.C c) z - expScaled ω z)
      (continuousOn_imag_sub_expScaled hpf ω) hx₂
  have hsq1 : c.re ^ 2 + (c.im - 1) ^ 2 ≤ M ^ 2 := by
    have h := (sq_le_sq₀ (norm_nonneg _) (imagUniformNorm_nonneg _)).mpr hle1
    have harg : Complex.I * (ω : ℂ) * (x₁ : ℂ) = Complex.I * ((Real.pi / 2 : ℝ) : ℂ) := by
      have hm : ω * x₁ = Real.pi / 2 := by dsimp [x₁]; field_simp [hω_ne]
      calc Complex.I * (ω : ℂ) * (x₁ : ℂ) = Complex.I * ((ω * x₁ : ℝ) : ℂ) := by push_cast; ring
        _ = _ := by rw [hm]
    rw [ratEval_C, expScaled_imag, harg, norm_sub_exp_I_mul_sq, Real.cos_pi_div_two,
      Real.sin_pi_div_two, sub_zero] at h
    exact h
  have hsq2 : c.re ^ 2 + (c.im + 1) ^ 2 ≤ M ^ 2 := by
    have h := (sq_le_sq₀ (norm_nonneg _) (imagUniformNorm_nonneg _)).mpr hle2
    have harg : Complex.I * (ω : ℂ) * ((-x₁ : ℝ) : ℂ) =
        Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ) := by
      have hm : ω * (-x₁) = -(Real.pi / 2) := by dsimp [x₁]; field_simp [hω_ne]
      calc Complex.I * (ω : ℂ) * ((-x₁ : ℝ) : ℂ)
          = Complex.I * ((ω * (-x₁) : ℝ) : ℂ) := by push_cast; ring
        _ = _ := by rw [hm]
    rw [ratEval_C, expScaled_imag, harg, norm_sub_exp_I_mul_sq, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_two, Real.sin_pi_div_two, sub_zero, sub_neg_eq_add] at h
    exact h
  have hnorm_c : ‖c‖ ^ 2 = c.re ^ 2 + c.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  linarith

/-- Exact degree-`0` Chebyshev rational approximation error for all $\omega > 0$:
$E_{0,\omega}^c = \sin \omega$ for $\omega \in (0, \pi / 2]$ and $E_{0,\omega}^c = 1$ for
$\omega > \pi / 2$. -/
theorem chebyshevError_zero_deg {ω : ℝ} (hω : 0 < ω) :
    chebyshevError 0 ω = if ω ≤ Real.pi / 2 then Real.sin ω else 1 := by
  split_ifs with hle
  · apply le_antisymm
    · rw [← imagUniformNorm_C_cos_eq_sin ⟨hω, hle⟩]
      exact chebyshevError_le_of_isPoleFreeOn (C_mem_ratApproxClass 0 _)
        (isPoleFreeOn_C _ imagUnitIcc)
    · rw [le_chebyshevError_iff]
      intro r hr _
      obtain ⟨c, rfl⟩ := mem_ratApproxClass_zero_iff.mp hr
      have hsin_nonneg : 0 ≤ Real.sin ω :=
        Real.sin_nonneg_of_nonneg_of_le_pi hω.le (by linarith [hle, Real.pi_pos])
      have hsq : Real.sin ω ^ 2 ≤
          imagUniformNorm (fun z ↦ ratEval (RatFunc.C c) z - expScaled ω z) ^ 2 := by
        linarith [sin_sq_add_dist_le_max_norm_sq c ω, sq_nonneg (c.re - Real.cos ω), sq_nonneg c.im]
      exact (sq_le_sq₀ hsin_nonneg (imagUniformNorm_nonneg _)).mp hsq
  · push Not at hle
    apply le_antisymm (chebyshevError_le_one 0 ω)
    rw [le_chebyshevError_iff]
    intro r hr _
    obtain ⟨c, rfl⟩ := mem_ratApproxClass_zero_iff.mp hr
    have hsq : (1 : ℝ) ^ 2 ≤
        imagUniformNorm (fun z ↦ ratEval (RatFunc.C c) z - expScaled ω z) ^ 2 := by
      linarith [one_add_norm_sq_le_max_norm_sq_of_pi_div_two_le c hle.le, sq_nonneg ‖c‖]
    exact (sq_le_sq₀ zero_le_one (imagUniformNorm_nonneg _)).mp hsq

/-- For $\omega \in (0, \pi / 2]$, the constant rational function $\cos \omega$ is a degree-`0`
Chebyshev best approximant. -/
theorem isChebyshevApproximant_zero_deg_cos {ω : ℝ} (hω : ω ∈ Set.Ioc 0 (Real.pi / 2)) :
    IsChebyshevApproximant 0 ω (RatFunc.C (Real.cos ω : ℂ)) := by
  refine isChebyshevApproximant_iff.mpr
    ⟨C_mem_ratApproxClass 0 _, isPoleFreeOn_C _ imagUnitIcc, ?_⟩
  rw [imagUniformNorm_C_cos_eq_sin hω, chebyshevError_zero_deg hω.1, ite_eq_left hω.2]

/-- For $\omega \in (0, \pi / 2]$, $\cos \omega$ is the unique degree-`0` Chebyshev best
approximant. -/
theorem isChebyshevApproximant_zero_deg_cos_iff {ω : ℝ} (hω : ω ∈ Set.Ioc 0 (Real.pi / 2))
    {r : RatFunc ℂ} :
    IsChebyshevApproximant 0 ω r ↔ r = RatFunc.C (Real.cos ω : ℂ) := by
  refine ⟨fun hr ↦ ?_, fun h ↦ h ▸ isChebyshevApproximant_zero_deg_cos hω⟩
  obtain ⟨hmem, -, hnorm⟩ := isChebyshevApproximant_iff.mp hr
  obtain ⟨c, rfl⟩ := mem_ratApproxClass_zero_iff.mp hmem
  rw [chebyshevError_zero_deg hω.1, ite_eq_left hω.2] at hnorm
  have hsq := sin_sq_add_dist_le_max_norm_sq c ω
  rw [hnorm] at hsq
  have hre : c.re = Real.cos ω := by nlinarith [sq_nonneg (c.re - Real.cos ω), sq_nonneg c.im]
  have him : c.im = 0 := by nlinarith [sq_nonneg (c.re - Real.cos ω), sq_nonneg c.im]
  have hc : c = (Real.cos ω : ℂ) := Complex.ext hre (by simpa using him)
  rw [hc]

/-- For $\omega > \pi / 2$, the constant rational function `0` is a degree-`0` Chebyshev best
approximant. -/
theorem isChebyshevApproximant_zero_deg_zero {ω : ℝ} (hω : Real.pi / 2 < ω) :
    IsChebyshevApproximant 0 ω 0 := by
  have hω_pos : 0 < ω := Real.pi_div_two_pos.trans hω
  refine isChebyshevApproximant_iff.mpr
    ⟨zero_mem_ratApproxClass 0, isPoleFreeOn_zero imagUnitIcc, ?_⟩
  rw [chebyshevError_zero_deg hω_pos, ite_eq_right (not_le.mpr hω)]
  apply le_antisymm
  · rw [imagUniformNorm_le_iff (g := fun z ↦ ratEval 0 z - expScaled ω z)
      (continuousOn_imag_sub_expScaled (isPoleFreeOn_zero imagUnitIcc) ω)]
    intro x _; rw [ratEval_zero, zero_sub, norm_neg, norm_expScaled_imag]
  · have h0 : ‖ratEval (0 : RatFunc ℂ) (Complex.I * ((0 : ℝ) : ℂ)) -
        expScaled ω (Complex.I * ((0 : ℝ) : ℂ))‖ = 1 := by
      rw [ratEval_zero, zero_sub, norm_neg, norm_expScaled_imag]
    rw [← h0]
    exact norm_le_imagUniformNorm (g := fun z ↦ ratEval 0 z - expScaled ω z)
      (continuousOn_imag_sub_expScaled (isPoleFreeOn_zero imagUnitIcc) ω) ⟨by norm_num, by norm_num⟩

/-- For $\omega > \pi / 2$, `0` is the unique degree-`0` Chebyshev best approximant. -/
theorem isChebyshevApproximant_zero_deg_zero_iff {ω : ℝ} (hω : Real.pi / 2 < ω)
    {r : RatFunc ℂ} :
    IsChebyshevApproximant 0 ω r ↔ r = 0 := by
  refine ⟨fun hr ↦ ?_, fun h ↦ h ▸ isChebyshevApproximant_zero_deg_zero hω⟩
  have hω_pos : 0 < ω := Real.pi_div_two_pos.trans hω
  obtain ⟨hmem, -, hnorm⟩ := isChebyshevApproximant_iff.mp hr
  obtain ⟨c, rfl⟩ := mem_ratApproxClass_zero_iff.mp hmem
  rw [chebyshevError_zero_deg hω_pos, ite_eq_right (not_le.mpr hω)] at hnorm
  have hsq := one_add_norm_sq_le_max_norm_sq_of_pi_div_two_le c hω.le
  rw [hnorm] at hsq
  have hc0 : c = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg c])
  rw [hc0, map_zero]

private lemma norm_one_sub_exp_I_mul (θ : ℝ) :
    ‖(1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ))‖ = 2 * |Real.sin (θ / 2)| := by
  have hsq : ‖(1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 =
      (2 * |Real.sin (θ / 2)|) ^ 2 := by
    rw [norm_sub_exp_I_mul_sq, Complex.one_re, Complex.one_im, mul_pow, sq_abs]
    have hcs := Real.sin_sq_add_cos_sq θ
    have hcos2 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h := Real.cos_two_mul (θ / 2)
      have hhalf : 2 * (θ / 2) = θ := by ring
      have hcs_half := Real.sin_sq_add_cos_sq (θ / 2)
      rw [hhalf] at h
      linarith
    nlinarith
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private lemma norm_exp_I_sub_exp_I (α β : ℝ) :
    ‖Complex.exp (Complex.I * (α : ℂ)) - Complex.exp (Complex.I * (β : ℂ))‖ =
      2 * |Real.sin ((β - α) / 2)| := by
  have hfac : Complex.exp (Complex.I * (α : ℂ)) - Complex.exp (Complex.I * (β : ℂ)) =
      Complex.exp (Complex.I * (α : ℂ)) *
        (1 - Complex.exp (Complex.I * ((β - α : ℝ) : ℂ))) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hnorm1 : ‖Complex.exp (Complex.I * (α : ℂ))‖ = 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  rw [hfac, norm_mul, hnorm1, one_mul, norm_one_sub_exp_I_mul]

private lemma imagUniformNorm_one_sub_expScaled_of_lt_pi {ω : ℝ} (hω0 : 0 < ω)
    (hωπ : ω < Real.pi) :
    imagUniformNorm (fun z ↦ ratEval 1 z - expScaled ω z) = 2 * Real.sin (ω / 2) := by
  have hpf := isPoleFreeOn_one imagUnitIcc
  apply le_antisymm
  · rw [imagUniformNorm_le_iff (g := fun z ↦ ratEval 1 z - expScaled ω z)
      (continuousOn_imag_sub_expScaled hpf ω)]
    intro x hx
    have harg : Complex.I * (ω : ℂ) * (x : ℂ) = Complex.I * ((ω * x : ℝ) : ℂ) := by
      push_cast; ring
    rw [ratEval_one, expScaled_imag, harg, norm_one_sub_exp_I_mul]
    have habs_le : |ω * x / 2| ≤ ω / 2 := by
      have h2abs : |(2 : ℝ)| = 2 := by norm_num
      rw [abs_div, h2abs, abs_mul, abs_of_pos hω0]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hω0.le (abs_le.mpr hx)) zero_le_two
    have hsin_le : |Real.sin (ω * x / 2)| ≤ Real.sin (ω / 2) := by
      have h1 : Real.sin |ω * x / 2| ≤ Real.sin (ω / 2) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [abs_nonneg (ω * x / 2), Real.pi_pos])
          (by linarith) habs_le
      have hsin_abs_nn : 0 ≤ Real.sin |ω * x / 2| :=
        Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [habs_le])
      rcases le_total 0 (ω * x / 2) with hnn | hnp
      · have hsin_nn : 0 ≤ Real.sin (ω * x / 2) := by rwa [abs_of_nonneg hnn] at hsin_abs_nn
        rw [abs_of_nonneg hsin_nn]
        rwa [abs_of_nonneg hnn] at h1
      · have hneg : ω * x / 2 = -|ω * x / 2| := by rw [abs_of_nonpos hnp, neg_neg]
        rw [hneg, Real.sin_neg, abs_neg, abs_of_nonneg hsin_abs_nn]
        exact h1
    linarith
  · have hsin_pos : 0 ≤ Real.sin (ω / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have h1 : ‖ratEval (1 : RatFunc ℂ) (Complex.I * ((1 : ℝ) : ℂ)) -
        expScaled ω (Complex.I * ((1 : ℝ) : ℂ))‖ = 2 * Real.sin (ω / 2) := by
      rw [ratEval_one, expScaled_imag, Complex.ofReal_one, mul_one, norm_one_sub_exp_I_mul,
        abs_of_nonneg hsin_pos]
    rw [← h1]
    exact norm_le_imagUniformNorm (g := fun z ↦ ratEval 1 z - expScaled ω z)
      (continuousOn_imag_sub_expScaled hpf ω) ⟨by norm_num, by norm_num⟩

private lemma two_mul_sin_lt_imagUniformNorm_C_of_ne_one {ω : ℝ} (hω0 : 0 < ω)
    (hωπ : ω < Real.pi) {c : ℂ} (hc_norm : ‖c‖ = 1) (hc_ne : c ≠ 1) :
    2 * Real.sin (ω / 2) <
      imagUniformNorm (fun z ↦ ratEval (RatFunc.C c) z - expScaled ω z) := by
  have hpf := isPoleFreeOn_C c imagUnitIcc
  set φ : ℝ := Complex.arg c
  have hφ_mem : φ ∈ Set.Ioc (-Real.pi) Real.pi := Complex.arg_mem_Ioc c
  have hc_exp : c = Complex.exp (Complex.I * (φ : ℂ)) := by
    have h := Complex.norm_mul_exp_arg_mul_I c
    rw [hc_norm, Complex.ofReal_one, one_mul, mul_comm] at h
    exact h.symm
  have hφ_ne : φ ≠ 0 := fun h0 ↦ hc_ne (by rw [hc_exp, h0, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero])
  rcases lt_or_gt_of_ne hφ_ne with hφ_neg | hφ_pos
  · set x₀ : ℝ := min 1 ((Real.pi + φ) / ω)
    have hx₀_mem : x₀ ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨le_trans (by norm_num) (le_min zero_le_one (div_nonneg (by linarith [hφ_mem.1]) hω0.le)),
        min_le_left _ _⟩
    have hωx : ω * x₀ - φ = min (ω - φ) Real.pi := by
      dsimp [x₀]
      rcases le_total 1 ((Real.pi + φ) / ω) with hle | hle
      · rw [min_eq_left hle, mul_one,
          min_eq_left (by have := (le_div_iff₀ hω0).mp hle; linarith)]
      · rw [min_eq_right hle, mul_div_cancel₀ _ hω0.ne',
          min_eq_right (by have := (div_le_iff₀ hω0).mp hle; linarith)]
        ring
    set δ : ℝ := min (ω - φ) Real.pi
    have hδ_gt : ω < δ := lt_min (by linarith) hωπ
    have hδ_le : δ ≤ Real.pi := min_le_right _ _
    have hsin_lt : Real.sin (ω / 2) < Real.sin (δ / 2) :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith)
        (by linarith)
    have hsin_pos : 0 < Real.sin (δ / 2) :=
      lt_of_lt_of_le (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)) hsin_lt.le
    have hval : ‖ratEval (RatFunc.C c) (Complex.I * (x₀ : ℂ)) -
        expScaled ω (Complex.I * (x₀ : ℂ))‖ = 2 * Real.sin (δ / 2) := by
      have harg : Complex.I * (ω : ℂ) * (x₀ : ℂ) = Complex.I * ((ω * x₀ : ℝ) : ℂ) := by
        push_cast; ring
      rw [ratEval_C, hc_exp, expScaled_imag, harg, norm_exp_I_sub_exp_I, hωx,
        abs_of_pos hsin_pos]
    exact lt_of_lt_of_le (by linarith) (hval ▸ norm_le_imagUniformNorm
      (g := fun z ↦ ratEval (RatFunc.C c) z - expScaled ω z)
      (continuousOn_imag_sub_expScaled hpf ω) hx₀_mem)
  · set x₀ : ℝ := -min 1 ((Real.pi - φ) / ω)
    have hx₀_mem : x₀ ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨neg_le_neg (min_le_left _ _),
        neg_nonpos.mpr (le_min zero_le_one (div_nonneg (by linarith [hφ_mem.2]) hω0.le)) |>.trans
          zero_le_one⟩
    have hωx : φ - ω * x₀ = min (φ + ω) Real.pi := by
      dsimp [x₀]
      rcases le_total 1 ((Real.pi - φ) / ω) with hle | hle
      · rw [min_eq_left hle, mul_neg, mul_one, sub_neg_eq_add,
          min_eq_left (by have := (le_div_iff₀ hω0).mp hle; linarith)]
      · rw [min_eq_right hle, mul_neg, mul_div_cancel₀ _ hω0.ne', sub_neg_eq_add,
          min_eq_right (by have := (div_le_iff₀ hω0).mp hle; linarith)]
        ring
    set δ : ℝ := min (φ + ω) Real.pi
    have hδ_gt : ω < δ := lt_min (by linarith) hωπ
    have hδ_le : δ ≤ Real.pi := min_le_right _ _
    have hsin_lt : Real.sin (ω / 2) < Real.sin (δ / 2) :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith)
        (by linarith)
    have hsin_pos : 0 < Real.sin (δ / 2) :=
      lt_of_lt_of_le (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)) hsin_lt.le
    have hval : ‖ratEval (RatFunc.C c) (Complex.I * (x₀ : ℂ)) -
        expScaled ω (Complex.I * (x₀ : ℂ))‖ = 2 * Real.sin (δ / 2) := by
      have harg : Complex.I * (ω : ℂ) * (x₀ : ℂ) = Complex.I * ((ω * x₀ : ℝ) : ℂ) := by
        push_cast; ring
      have hneg_δ : (ω * x₀ - φ) / 2 = -(δ / 2) := by linarith [hωx]
      rw [ratEval_C, hc_exp, expScaled_imag, harg, norm_exp_I_sub_exp_I, hneg_δ, Real.sin_neg,
        abs_neg, abs_of_pos hsin_pos]
    exact lt_of_lt_of_le (by linarith) (hval ▸ norm_le_imagUniformNorm
      (g := fun z ↦ ratEval (RatFunc.C c) z - expScaled ω z)
      (continuousOn_imag_sub_expScaled hpf ω) hx₀_mem)

/-- For $\omega \in (0, \pi)$, the degree-`0` unitary best approximation error equals
$2 \sin(\omega / 2)$. -/
theorem unitaryError_zero_deg_of_lt_pi {ω : ℝ} (hω0 : 0 < ω) (hωπ : ω < Real.pi) :
    unitaryError 0 ω = 2 * Real.sin (ω / 2) := by
  apply le_antisymm
  · rw [← imagUniformNorm_one_sub_expScaled_of_lt_pi hω0 hωπ]
    exact unitaryError_le_of_mem (one_mem_unitaryApproxClass 0)
  · rw [le_unitaryError_iff]
    intro r hr
    obtain ⟨c, hc_norm, rfl⟩ := mem_unitaryApproxClass_zero_iff.mp hr
    rcases eq_or_ne c 1 with rfl | hc_ne
    · rw [map_one, imagUniformNorm_one_sub_expScaled_of_lt_pi hω0 hωπ]
    · exact (two_mul_sin_lt_imagUniformNorm_C_of_ne_one hω0 hωπ hc_norm hc_ne).le

/-- Exact degree-`0` unitary best approximation error for all $\omega > 0$:
$E_{0,\omega}^u = 2 \sin(\omega / 2)$ for $\omega \in (0, \pi)$ and $E_{0,\omega}^u = 2$ for
$\omega \ge \pi$. -/
theorem unitaryError_zero_deg {ω : ℝ} (hω : 0 < ω) :
    unitaryError 0 ω = if ω < Real.pi then 2 * Real.sin (ω / 2) else 2 := by
  split_ifs with hlt
  · exact unitaryError_zero_deg_of_lt_pi hω hlt
  · exact unitaryError_eq_two_of_ge 0 (by simp; linarith)

/-- For $\omega \in (0, \pi)$, the constant rational function `1` is a degree-`0` unitary best
approximant. -/
theorem isUnitaryBestApproximant_zero_deg_one {ω : ℝ} (hω : ω ∈ Set.Ioo 0 Real.pi) :
    IsUnitaryBestApproximant 0 ω 1 :=
  isUnitaryBestApproximant_iff.mpr
    ⟨one_mem_unitaryApproxClass 0,
      (imagUniformNorm_one_sub_expScaled_of_lt_pi hω.1 hω.2).trans
        (unitaryError_zero_deg_of_lt_pi hω.1 hω.2).symm⟩

/-- For $\omega \in (0, \pi)$, `1` is the unique degree-`0` unitary best approximant. -/
theorem isUnitaryBestApproximant_zero_deg_one_iff {ω : ℝ} (hω : ω ∈ Set.Ioo 0 Real.pi)
    {r : RatFunc ℂ} :
    IsUnitaryBestApproximant 0 ω r ↔ r = 1 := by
  refine ⟨fun hr ↦ ?_, fun h ↦ h ▸ isUnitaryBestApproximant_zero_deg_one hω⟩
  obtain ⟨hmem, hnorm⟩ := isUnitaryBestApproximant_iff.mp hr
  obtain ⟨c, hc_norm, rfl⟩ := mem_unitaryApproxClass_zero_iff.mp hmem
  by_contra hc1
  have hc_ne : c ≠ 1 := fun h0 ↦ hc1 (by rw [h0, map_one])
  have hlt := two_mul_sin_lt_imagUniformNorm_C_of_ne_one hω.1 hω.2 hc_norm hc_ne
  rw [hnorm, unitaryError_zero_deg_of_lt_pi hω.1 hω.2] at hlt
  exact lt_irrefl _ hlt

/-- Direct verification of the two-sided error inequality
$E_{0,\omega}^u / 2 \le E_{0,\omega}^c < E_{0,\omega}^u$ at degree `0` for all $\omega > 0$. -/
theorem unitaryError_div_two_le_chebyshevError_lt_zero_deg {ω : ℝ} (hω : 0 < ω) :
    unitaryError 0 ω / 2 ≤ chebyshevError 0 ω ∧ chebyshevError 0 ω < unitaryError 0 ω := by
  rw [chebyshevError_zero_deg hω, unitaryError_zero_deg hω]
  by_cases hle : ω ≤ Real.pi / 2
  · have hlt_pi : ω < Real.pi := by linarith [Real.pi_pos]
    rw [ite_eq_left hle, ite_eq_left hlt_pi]
    constructor
    · have hsin_le : Real.sin (ω / 2) ≤ Real.sin ω :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hle (by linarith)
      linarith
    · have htwo : Real.sin ω = 2 * Real.sin (ω / 2) * Real.cos (ω / 2) := by
        have h := Real.sin_two_mul (ω / 2)
        have hhalf : 2 * (ω / 2) = ω := by ring
        rwa [hhalf] at h
      have hsin_pos : 0 < Real.sin (ω / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have hcos_lt_one : Real.cos (ω / 2) < 1 := by
        have hsin_q : 0 < Real.sin (ω / 4) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        have hcos2 : Real.cos (ω / 2) = 1 - 2 * Real.sin (ω / 4) ^ 2 := by
          have h := Real.cos_two_mul (ω / 4)
          have hq : 2 * (ω / 4) = ω / 2 := by ring
          have hcs := Real.sin_sq_add_cos_sq (ω / 4)
          rw [hq] at h; linarith
        nlinarith [sq_pos_of_pos hsin_q]
      nlinarith
  · rw [ite_eq_right hle]
    push Not at hle
    by_cases hlt_pi : ω < Real.pi
    · rw [ite_eq_left hlt_pi]
      constructor
      · linarith [Real.sin_le_one (ω / 2)]
      · have hsin_gt : Real.sin (Real.pi / 4) < Real.sin (ω / 2) :=
          Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith)
            (by linarith)
        rw [Real.sin_pi_div_four] at hsin_gt
        have hsqrt2 : (1 : ℝ) < Real.sqrt 2 := by
          rw [← Real.sqrt_one]
          exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
        linarith
    · rw [ite_eq_right hlt_pi]; norm_num

/-- Small-frequency asymptotic $E_{0,\omega}^c - \omega = \mathcal{O}(\omega^2)$ as
$\omega \to 0^+$. -/
theorem chebyshevError_zero_deg_sub_isBigO :
    (fun ω ↦ chebyshevError 0 ω - ω) =O[𝓝[≥] 0] (fun ω ↦ ω ^ 2) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds one_pos), self_mem_nhdsWithin] with ω hω1 hω0
  change 0 ≤ ω at hω0
  change ω < 1 at hω1
  rcases eq_or_lt_of_le hω0 with rfl | hω_pos
  · simp [chebyshevError_zero]
  · have hle_pi2 : ω ≤ Real.pi / 2 := by linarith [Real.two_le_pi]
    rw [chebyshevError_zero_deg hω_pos, ite_eq_left hle_pi2, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_sub_comm, abs_of_nonneg (sq_nonneg ω), one_mul]
    have hbound := Real.abs_sub_sin_le ω
    rw [abs_of_pos hω_pos] at hbound
    nlinarith

/-- Small-frequency asymptotic $E_{0,\omega}^u - \omega = \mathcal{O}(\omega^2)$ as
$\omega \to 0^+$. -/
theorem unitaryError_zero_deg_sub_isBigO :
    (fun ω ↦ unitaryError 0 ω - ω) =O[𝓝[≥] 0] (fun ω ↦ ω ^ 2) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds one_pos), self_mem_nhdsWithin] with ω hω1 hω0
  change 0 ≤ ω at hω0
  change ω < 1 at hω1
  rcases eq_or_lt_of_le hω0 with rfl | hω_pos
  · simp [unitaryError_zero]
  · have hlt_pi : ω < Real.pi := by linarith [Real.two_le_pi]
    rw [unitaryError_zero_deg hω_pos, ite_eq_left hlt_pi, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg ω), one_mul]
    have hdiff : |2 * Real.sin (ω / 2) - ω| = 2 * |ω / 2 - Real.sin (ω / 2)| := by
      have h2 : 2 * Real.sin (ω / 2) - ω = -(2 * (ω / 2 - Real.sin (ω / 2))) := by ring
      rw [h2, abs_neg, abs_mul, abs_of_pos two_pos]
    have hbound := Real.abs_sub_sin_le (ω / 2)
    rw [abs_of_pos (half_pos hω_pos)] at hbound
    rw [hdiff]
    nlinarith

end Papers.arxiv_2410_06903
