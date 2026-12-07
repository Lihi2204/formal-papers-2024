module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaïs Ammari, Eric Bonnetier, Alessandro
   Duca, "Networks of sign-changing metamaterials: existence and spectral properties",
   arXiv:2407.06661 (v2), https://arxiv.org/abs/2407.06661. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06661.StarMixedSpectralIrrational

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.NumberTheory.Real.Irrational

/-!
# Concrete `(2, 2, 2, 2)` Irrational-Length Mixed Star Witnesses and L1309--1317 Counterexample

This module provides concrete non-degenerate `(NdPos, NnPos, NdNeg, NnNeg) = (2, 2, 2, 2)`
witnesses and literal-formula counterexamples complementing Section 6.2 (`\label{weird_neumann}`,
`\eqref{eqeq}`, `ammari_bonnetier_duca.tex:1298--1322`) of Ammari--Bonnetier--Duca
(`arXiv:2407.06661v2`) under standard Lean axioms.

## Main declarations

* Concrete pairwise-irrational `(2, 2, 2, 2)` length profile:
  `Papers.arxiv_2407_06661.starMixedIrr2222Lengths`,
  `Papers.arxiv_2407_06661.starMixedIrr2222Lengths_pos`,
  `Papers.arxiv_2407_06661.starMixedIrr2222Lengths_irr`, and
  `Papers.arxiv_2407_06661.starMixedIrr2222ResonantKMinus`.
* Concrete negative- and zero-branch counterexamples to positive-only completeness:
  `Papers.arxiv_2407_06661.counterexample_2222_neg_branch_irr` and
  `Papers.arxiv_2407_06661.counterexample_2222_zero_branch_irr`.
* Literal Section 6.2 `L1309--1317` formula counterexample:
  `Papers.arxiv_2407_06661.paperSection62LiteralH2` and
  `Papers.arxiv_2407_06661.counterexample_2222_literal_L1309_fails`.

## Source correspondence & errata

* Section 6.2 (`\label{weird_neumann}`, `\eqref{eqeq}`, `L1298--1322`): instantiates the
  pairwise-irrational length hypothesis on `(2, 2, 2, 2)` at `kMinus = -1` (negative branch) and
  at `starMixedIrr2222ResonantKMinus < 0` (harmonic `λ = 0` resonance), and refutes the literal
  `L1309--1317` formula (which omits `L_1`, `L_j` in `sin`/`cos`/`sinh`/`cosh` and includes an
  extra `x` in the `sinh`/`cosh` denominators) at an actual positive root of `\eqref{eqeq}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_06661

open MeasureTheory Set Filter TopologicalSpace
open scoped InnerProductSpace RealInnerProductSpace Topology

/-! ### 1. Concrete `(2, 2, 2, 2)` pairwise-irrational edge lengths -/

/-- Concrete `(2, 2, 2, 2)` edge-length profile `L j = 1 + (j + 1) √2` on `Fin 8`. -/
def starMixedIrr2222Lengths : Fin 8 → ℝ :=
  fun j ↦ 1 + ((j.val + 1 : ℕ) : ℝ) * Real.sqrt 2

@[simp]
theorem starMixedIrr2222Lengths_apply (j : Fin 8) :
    starMixedIrr2222Lengths j = 1 + ((j.val + 1 : ℕ) : ℝ) * Real.sqrt 2 := (rfl)

/-- Every edge length in `starMixedIrr2222Lengths` is strictly positive. -/
theorem starMixedIrr2222Lengths_pos (j : Fin 8) : 0 < starMixedIrr2222Lengths j := by
  rw [starMixedIrr2222Lengths_apply]
  positivity [Real.sqrt_pos.mpr zero_lt_two]

/-- Any two distinct edges of `starMixedIrr2222Lengths` have an irrational length ratio. -/
theorem starMixedIrr2222Lengths_irr :
    ∀ ⦃i j : Fin 8⦄, i ≠ j →
      starMixedIrr2222Lengths i / starMixedIrr2222Lengths j ∉ Set.range ((↑) : ℚ → ℝ) := by
  intro i j hij ⟨q, hq⟩
  have hLj : 0 < starMixedIrr2222Lengths j := starMixedIrr2222Lengths_pos j
  have hmul : starMixedIrr2222Lengths i = (q : ℝ) * starMixedIrr2222Lengths j :=
    (div_eq_iff hLj.ne').mp hq.symm
  simp only [starMixedIrr2222Lengths_apply] at hmul
  let a : ℚ := 1 - q
  let b : ℚ := ((i.val + 1 : ℕ) : ℚ) - q * ((j.val + 1 : ℕ) : ℚ)
  have hlin : (a : ℝ) + (b : ℝ) * Real.sqrt 2 = 0 := by
    dsimp [a, b]; push_cast at hmul ⊢; linarith
  by_cases hb : b = 0
  · have ha0 : ((1 - q : ℚ) : ℝ) = ((0 : ℚ) : ℝ) := by simpa [a, hb] using hlin
    have hq1 : q = 1 := sub_eq_zero.mp (Rat.cast_injective ha0) |>.symm
    have hb0 : ((i.val + 1 : ℕ) : ℚ) - 1 * ((j.val + 1 : ℕ) : ℚ) = 0 := hq1 ▸ hb
    push_cast at hb0
    have hij_val : i.val = j.val := by exact_mod_cast (by linarith : (i.val : ℚ) = j.val)
    exact hij (Fin.ext hij_val)
  · have hsqrt : (( -a / b : ℚ) : ℝ) = Real.sqrt 2 := by
      push_cast
      have hbR : (b : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hb
      field_simp [hbR]; linarith
    exact irrational_sqrt_two ⟨-a / b, hsqrt⟩

/-! ### 2. Concrete negative- and zero-branch counterexamples on `(2, 2, 2, 2)` -/

/-- **Concrete `(2, 2, 2, 2)` negative-branch witness** (`ammari_bonnetier_duca.tex:1298--1322`):
on `L = starMixedIrr2222Lengths` and `kMinus = -1`, `starMixedStdOperator` has infinitely many
strictly increasing negative eigenvalues `-(κ m)^2 < 0`, and the span of positive-eigenvalue
eigenvectors is not dense in `StarL2 starMixedIrr2222Lengths`. -/
theorem counterexample_2222_neg_branch_irr :
    let L := starMixedIrr2222Lengths
    let hL := starMixedIrr2222Lengths_pos
    let isDir := isStarMixedDirEdge 2 2 2
    let k := starMixedConductivity 2 2 (-1)
    (∃ (κ : ℕ → ℝ) (ψ : ℕ → (starMixedStdOperator L hL isDir k).domain), ∀ m : ℕ,
      0 < κ m ∧ κ m < κ (m + 1) ∧ (ψ m : StarL2 L) ≠ 0 ∧
      starMixedStdOperator L hL isDir k (ψ m) = (-(κ m ^ 2)) • (ψ m : StarL2 L)) ∧
    (Submodule.span ℝ {φ : StarL2 L | ∃ (hφ : φ ∈ (starMixedStdOperator L hL isDir k).domain)
      (lam : ℝ), 0 < lam ∧ starMixedStdOperator L hL isDir k ⟨φ, hφ⟩ = lam • φ})ᗮ ≠ ⊥ :=
  ⟨exists_infinite_neg_eigenvalues_starMixedStdOperator_irrational
      (N := 8) (NdPos := 2) (NnPos := 2) (NdNeg := 2) (NnNeg := 2) rfl (by decide)
      starMixedIrr2222Lengths starMixedIrr2222Lengths_pos
      (fun _ _ h ↦ starMixedIrr2222Lengths_irr h) (by norm_num),
    not_dense_span_pos_eigenvectors_starMixedStdOperator_irrational
      (N := 8) (NdPos := 2) (NnPos := 2) (NdNeg := 2) (NnNeg := 2) rfl (by decide)
      starMixedIrr2222Lengths starMixedIrr2222Lengths_pos
      (fun _ _ h ↦ starMixedIrr2222Lengths_irr h) (by norm_num)⟩

/-- Explicit negative harmonic-resonance conductivity on `(2, 2, 2, 2)` for
`starMixedIrr2222Lengths`: `kMinus = -((1/L₀ + 1/L₁) / (1/L₄ + 1/L₅)) < 0`. -/
def starMixedIrr2222ResonantKMinus : ℝ :=
  -((1 / starMixedIrr2222Lengths 0 + 1 / starMixedIrr2222Lengths 1) /
    (1 / starMixedIrr2222Lengths 4 + 1 / starMixedIrr2222Lengths 5))

theorem starMixedIrr2222ResonantKMinus_neg : starMixedIrr2222ResonantKMinus < 0 := by
  have h0 := starMixedIrr2222Lengths_pos 0
  have h1 := starMixedIrr2222Lengths_pos 1
  have h4 := starMixedIrr2222Lengths_pos 4
  have h5 := starMixedIrr2222Lengths_pos 5
  rw [starMixedIrr2222ResonantKMinus, neg_lt_zero]
  positivity

/-- **Concrete `(2, 2, 2, 2)` zero-branch resonance witness**
(`ammari_bonnetier_duca.tex:1298--1322`): at `L = starMixedIrr2222Lengths` and
`kMinus = starMixedIrr2222ResonantKMinus < 0`, harmonic resonance holds
(`starMixedIrrHarmonicResonance`), yielding a nonzero `λ = 0` harmonic eigenfunction orthogonal to
every `λ > 0` eigenfunction of `starMixedStdOperator`. -/
theorem counterexample_2222_zero_branch_irr :
    let L := starMixedIrr2222Lengths
    let hL := starMixedIrr2222Lengths_pos
    let isDir := isStarMixedDirEdge 2 2 2
    let kMinus := starMixedIrr2222ResonantKMinus
    let k := starMixedConductivity 2 2 kMinus
    kMinus < 0 ∧
      starMixedIrrHarmonicResonance L 2 2 2 kMinus ∧
      ∃ ψ₀ : (starMixedStdOperator L hL isDir k).domain,
        (ψ₀ : StarL2 L) ≠ 0 ∧
        starMixedStdOperator L hL isDir k ψ₀ = 0 ∧
        (∀ (φ : (starMixedStdOperator L hL isDir k).domain) (lam : ℝ),
          0 < lam → starMixedStdOperator L hL isDir k φ = lam • (φ : StarL2 L) →
          ⟪(ψ₀ : StarL2 L), (φ : StarL2 L)⟫_ℝ = 0) ∧
        (Submodule.span ℝ {φ : StarL2 L | ∃ (hφ : φ ∈ (starMixedStdOperator L hL isDir k).domain)
          (lam : ℝ), 0 < lam ∧ starMixedStdOperator L hL isDir k ⟨φ, hφ⟩ = lam • φ})ᗮ ≠ ⊥ := by
  intro L hL isDir kMinus k
  have hkneg : kMinus < 0 := starMixedIrr2222ResonantKMinus_neg
  have h4 := hL 4; have h5 := hL 5
  have hden : (L 4)⁻¹ + (L 5)⁻¹ ≠ 0 := by positivity
  have hres : starMixedIrrHarmonicResonance L 2 2 2 kMinus := by
    rw [starMixedIrrHarmonicResonance_iff_sum_dir, Fin.sum_univ_eight]
    simp only [isStarMixedDirEdge_iff, starMixedConductivity_apply, Fin.val_zero, Fin.val_one,
      Fin.val_two, Fin.isValue, show (3 : Fin 8).val = 3 from rfl,
      show (4 : Fin 8).val = 4 from rfl, show (5 : Fin 8).val = 5 from rfl,
      show (6 : Fin 8).val = 6 from rfl, show (7 : Fin 8).val = 7 from rfl,
      Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceAdd, and_self, and_false, false_and, or_false,
      or_true, ↓reduceIte, add_zero, one_div]
    dsimp only [kMinus, starMixedIrr2222ResonantKMinus, L]
    have hden' : 1 / starMixedIrr2222Lengths 4 + 1 / starMixedIrr2222Lengths 5 ≠ 0 := by positivity
    field_simp [hden', (hL 0).ne', (hL 1).ne', h4.ne', h5.ne']
    ring
  have hmem := starMixedIrrHarmonicH2_mem_domain hL hres 1
  let ψ₀ : (starMixedStdOperator L hL isDir k).domain := ⟨_, hmem⟩
  have hψ₀_ne : (ψ₀ : StarL2 L) ≠ 0 := fun h0 ↦
    starMixedIrrHarmonicH2_component_ne_zero hL 2 2 2 one_ne_zero 0
      (congrArg (fun x : StarL2 L ↦ x 0) h0)
  have heig := starMixedIrrHarmonicH2_eigenvector hL 1 hmem
  have horth_eig : ∀ (φ : (starMixedStdOperator L hL isDir k).domain) (lam : ℝ),
      0 < lam → starMixedStdOperator L hL isDir k φ = lam • (φ : StarL2 L) →
      ⟪(ψ₀ : StarL2 L), (φ : StarL2 L)⟫_ℝ = 0 := fun φ lam hlam hAφ ↦ by
    have hsym := isFormalAdjoint_starMixedStdOperator L hL isDir k ψ₀ φ
    rw [heig, hAφ, inner_zero_left, inner_smul_right] at hsym
    exact (mul_eq_zero.mp hsym.symm).resolve_left hlam.ne'
  refine ⟨hkneg, hres, ψ₀, hψ₀_ne, heig, horth_eig, fun hbot ↦ hψ₀_ne ?_⟩
  have hmem_orth : (ψ₀ : StarL2 L) ∈
      (Submodule.span ℝ {φ : StarL2 L | ∃ (hφ : φ ∈ (starMixedStdOperator L hL isDir k).domain)
        (lam : ℝ), 0 < lam ∧ starMixedStdOperator L hL isDir k ⟨φ, hφ⟩ = lam • φ})ᗮ := by
    rw [Submodule.mem_orthogonal]; intro u hu
    have hle : Submodule.span ℝ {φ : StarL2 L |
          ∃ (hφ : φ ∈ (starMixedStdOperator L hL isDir k).domain) (lam : ℝ),
            0 < lam ∧ starMixedStdOperator L hL isDir k ⟨φ, hφ⟩ = lam • φ} ≤
        LinearMap.ker (innerSL ℝ (ψ₀ : StarL2 L)).toLinearMap := by
      rw [Submodule.span_le]; rintro φ ⟨hφ, lam, hlam, hAφ⟩
      exact horth_eig ⟨φ, hφ⟩ lam hlam hAφ
    have hu0 : ⟪(ψ₀ : StarL2 L), u⟫_ℝ = 0 := hle hu
    rwa [real_inner_comm]
  rwa [hbot, Submodule.mem_bot] at hmem_orth

/-! ### 3. Refutation of the literal `L1309--1317` formula in Section 6.2 -/

/-- Literal `H²` profile printed at `ammari_bonnetier_duca.tex:1309--1317` on `(2, 2, 2, 2)`:
for `0 ≤ j < 2`, `sin(ω x)`; for `2 ≤ j < 4`, `(sin ω / cos ω) cos(ω x)`; for `4 ≤ j < 8`,
the `x`-cancellation in `(sin ω / sinh(... x)) sinh(... x)` and
`(sin ω / cosh(... x)) cosh(... x)` evaluates on `(0, L j)` to the constant `sin ω`. -/
def paperSection62LiteralH2 {L : Fin 8 → ℝ} (hL : ∀ j, 0 < L j) (ω : ℝ) : StarH2Hat L :=
  fun j ↦
    if isStarMixedPosDir 2 j then w22Sin (hL j) ω
    else if isStarMixedPosNeu 2 2 j then (Real.sin ω / Real.cos ω) • w22CosSub (hL j) ω 0
    else w22Affine (hL j) 0 (Real.sin ω)

@[simp]
theorem paperSection62LiteralH2_apply {L : Fin 8 → ℝ} (hL : ∀ j, 0 < L j) (ω : ℝ) (j : Fin 8) :
    paperSection62LiteralH2 hL ω j =
      if isStarMixedPosDir 2 j then w22Sin (hL j) ω
      else if isStarMixedPosNeu 2 2 j then (Real.sin ω / Real.cos ω) • w22CosSub (hL j) ω 0
      else w22Affine (hL j) 0 (Real.sin ω) := (rfl)

/-- **Refutation of the literal Section 6.2 eigenfunction formula (`L1309--1317`)**: on
`(2, 2, 2, 2)` with `L = starMixedIrr2222Lengths` and `kMinus = -1`, there exists an actual
positive eigenvalue `lam = ω ^ 2 > 0` (`ω > 0`) solving `\eqref{eqeq}` (`starMixedIrrPosDispersion`)
for which `paperSection62LiteralH2 hL ω`:
1. has `sinh`/`cosh` literal formulas cancelling pointwise on `(0, L j)` to `sin ω`;
2. equals `fun _ ↦ sin ω` almost everywhere on `Ioo 0 (L j)` for `4 ≤ j.val`;
3. fails membership in `D(A_mix)` (and hence is not an eigenfunction of `starMixedStdOperator`);
4. either (`sin ω ≠ 0`) fails the Dirichlet BC at `x = 0` on `j = 4, 5` and fails
   `-k⁻ U_j'' = ω^2 U_j` on `4 ≤ j.val`, or (`sin ω = 0`) fails vertex continuity between edges
   `0` and `2` at `x = L_j`. -/
theorem counterexample_2222_literal_L1309_fails :
    let L := starMixedIrr2222Lengths
    let hL := starMixedIrr2222Lengths_pos
    let isDir := isStarMixedDirEdge 2 2 2
    let k := starMixedConductivity 2 2 (-1)
    ∃ ω : ℝ, 0 < ω ∧ starMixedIrrPosDispersion L 2 2 2 (-1) ω ∧
      (∃ ψ : (starMixedStdOperator L hL isDir k).domain, (ψ : StarL2 L) ≠ 0 ∧
        starMixedStdOperator L hL isDir k ψ = (ω ^ 2) • (ψ : StarL2 L)) ∧
      (∀ j : Fin 8, 4 ≤ j.val → ∀ x ∈ Ioo (0 : ℝ) (L j),
        (Real.sin ω / Real.sinh (ω / Real.sqrt (-(-1 : ℝ)) * x)) *
            Real.sinh (ω / Real.sqrt (-(-1 : ℝ)) * x) = Real.sin ω ∧
        (Real.sin ω / Real.cosh (ω / Real.sqrt (-(-1 : ℝ)) * x)) *
            Real.cosh (ω / Real.sqrt (-(-1 : ℝ)) * x) = Real.sin ω) ∧
      (∀ j : Fin 8, 4 ≤ j.val →
        edgeValueL2 (L j) (edgeH2ToH1 (L j) (paperSection62LiteralH2 hL ω j)) =ᵐ[
          volume.restrict (Ioo 0 (L j))] fun _ ↦ Real.sin ω) ∧
      starMixedH2HatToL2 L (paperSection62LiteralH2 hL ω) ∉
        (starMixedStdOperator L hL isDir k).domain ∧
      ((Real.sin ω ≠ 0 ∧
          (∀ j : Fin 8, isStarMixedNegDir 2 2 2 j →
            edgeTrace0 (hL j) (edgeH2ToH1 (L j) (paperSection62LiteralH2 hL ω j)) ≠ 0) ∧
          (∀ j : Fin 8, 4 ≤ j.val →
            -((-1 : ℝ) • edgeSecondDerivL2 (L j) (paperSection62LiteralH2 hL ω j)) ≠
              (ω ^ 2) • edgeValueL2 (L j)
                (edgeH2ToH1 (L j) (paperSection62LiteralH2 hL ω j)))) ∨
        (Real.sin ω = 0 ∧
          edgeTraceL (hL 0) (edgeH2ToH1 (L 0) (paperSection62LiteralH2 hL ω 0)) ≠
            edgeTraceL (hL 2) (edgeH2ToH1 (L 2) (paperSection62LiteralH2 hL ω 2)))) := by
  intro L hL isDir k
  obtain ⟨ωs, ψs, hspec⟩ := exists_infinite_pos_eigenvalues_starMixedStdOperator_irrational
    (N := 8) (NdPos := 2) (NnPos := 2) (NdNeg := 2) (NnNeg := 2) rfl (by decide)
    L hL (fun _ _ h ↦ starMixedIrr2222Lengths_irr h) (kMinus := -1) (by norm_num)
  obtain ⟨hω0_pos, _, hψ_ne, heig⟩ := hspec 0
  let ω : ℝ := ωs 0
  have hω_pos : 0 < ω := hω0_pos
  have hlam_pos : 0 < ω ^ 2 := sq_pos_of_pos hω_pos
  obtain ⟨hsin_pos, _, hdisp, _, _⟩ := starMixedIrr_pos_eigenpair hL
    (fun _ _ h ↦ starMixedIrr2222Lengths_irr h) (kMinus := -1) (by norm_num)
    (ψs 0) hψ_ne hlam_pos heig
  rw [Real.sqrt_sq hω_pos.le] at hsin_pos hdisp
  have hge4 : ∀ j : Fin 8, 4 ≤ j.val →
      paperSection62LiteralH2 hL ω j = w22Affine (hL j) 0 (Real.sin ω) := fun j hj ↦ by
    simp only [paperSection62LiteralH2_apply, isStarMixedPosDir_iff, isStarMixedPosNeu_iff,
      show ¬ j.val < 2 by omega, show ¬ (2 ≤ j.val ∧ j.val < 2 + 2) by omega, ↓reduceIte]
  have hae4 : ∀ j : Fin 8, 4 ≤ j.val →
      edgeValueL2 (L j) (edgeH2ToH1 (L j) (paperSection62LiteralH2 hL ω j)) =ᵐ[
        volume.restrict (Ioo 0 (L j))] fun _ ↦ Real.sin ω := fun j hj ↦ by
    rw [hge4 j hj, edgeH2ToH1_w22Affine]
    filter_upwards [edgeValueL2_w1pAffine_ae (hL j) 0 (Real.sin ω)] with x hx
    simpa using hx
  have hpt4 : ∀ j : Fin 8, 4 ≤ j.val → ∀ x ∈ Ioo (0 : ℝ) (L j),
      (Real.sin ω / Real.sinh (ω / Real.sqrt (-(-1 : ℝ)) * x)) *
          Real.sinh (ω / Real.sqrt (-(-1 : ℝ)) * x) = Real.sin ω ∧
      (Real.sin ω / Real.cosh (ω / Real.sqrt (-(-1 : ℝ)) * x)) *
          Real.cosh (ω / Real.sqrt (-(-1 : ℝ)) * x) = Real.sin ω := fun j _ x hx ↦
    ⟨div_mul_cancel₀ _ (Real.sinh_pos_iff.mpr
        (mul_pos (div_pos hω_pos (Real.sqrt_pos.mpr (by norm_num))) hx.1)).ne',
      div_mul_cancel₀ _ (Real.cosh_pos _).ne'⟩
  have hnot_dom :
      starMixedH2HatToL2 L (paperSection62LiteralH2 hL ω) ∉
        (starMixedStdOperator L hL isDir k).domain := by
    intro hmem
    let ψ' : starMixedOperatorDomainSubmodule L hL isDir k :=
      ⟨starMixedH2HatToL2 L (paperSection62LiteralH2 hL ω),
        le_of_eq (starMixedStdOperator_domain L hL isDir k) hmem⟩
    have hlift : starMixedOperatorLift ψ' = paperSection62LiteralH2 hL ω :=
      starMixedOperatorLift_eq_of_eq rfl
    have hH1 := mem_starH1MixedSubmodule_iff.mp (starMixedOperatorLift_mem_starH1Mixed ψ')
    by_cases hsin : Real.sin ω = 0
    · have h02 := hH1.1 0 2
      rw [starMixedH2HatToH1Hat_apply, starMixedH2HatToH1Hat_apply, hlift] at h02
      simp only [paperSection62LiteralH2_apply, isStarMixedPosDir_iff, isStarMixedPosNeu_iff,
        show (0 : Fin 8).val < 2 by decide, ↓reduceIte, show ¬ (2 : Fin 8).val < 2 by decide,
        show 2 ≤ (2 : Fin 8).val ∧ (2 : Fin 8).val < 2 + 2 by decide, and_self] at h02
      have hL0 : Real.sin (ω * L 0) ≠ 0 := hsin_pos 0 (by rw [isStarMixedPosDir_iff]; decide)
      rw [edgeH2ToH1_w22Sin, edgeTraceL_w1pSin, hsin, zero_div, zero_smul, map_zero,
        map_zero] at h02
      exact hL0 h02
    · have h4_0 := hH1.2 4 (isStarMixedDirEdge_iff.mpr (Or.inr ⟨by decide, by decide⟩))
      rw [starMixedH2HatToH1Hat_apply, hlift, hge4 4 (by decide), edgeH2ToH1_w22Affine,
        edgeTrace0_w1pAffine] at h4_0
      exact hsin h4_0
  refine ⟨ω, hω_pos, hdisp, ⟨ψs 0, hψ_ne, heig⟩, hpt4, hae4, hnot_dom, ?_⟩
  by_cases hsin : Real.sin ω = 0
  · refine Or.inr ⟨hsin, fun heq ↦ ?_⟩
    have hL0 : Real.sin (ω * L 0) ≠ 0 := hsin_pos 0 (by rw [isStarMixedPosDir_iff]; decide)
    simp only [paperSection62LiteralH2_apply, isStarMixedPosDir_iff, isStarMixedPosNeu_iff,
      show (0 : Fin 8).val < 2 by decide, ↓reduceIte, show ¬ (2 : Fin 8).val < 2 by decide,
      show 2 ≤ (2 : Fin 8).val ∧ (2 : Fin 8).val < 2 + 2 by decide, and_self] at heq
    rw [edgeH2ToH1_w22Sin, edgeTraceL_w1pSin, hsin, zero_div, zero_smul, map_zero, map_zero] at heq
    exact hL0 heq
  · refine Or.inl ⟨hsin, fun j hj ↦ ?_, fun j hj heq ↦ ?_⟩
    · rw [hge4 j (by rw [isStarMixedNegDir_iff] at hj; omega), edgeH2ToH1_w22Affine,
        edgeTrace0_w1pAffine]
      exact hsin
    · rw [hge4 j hj, edgeSecondDerivL2_w22Affine, smul_zero, neg_zero] at heq
      have h0 : edgeValueL2 (L j) (edgeH2ToH1 (L j) (w22Affine (hL j) 0 (Real.sin ω))) = 0 :=
        (smul_eq_zero.mp heq.symm).resolve_left (pow_ne_zero 2 hω_pos.ne')
      have htr := congrArg (edgeTrace0 (hL j)) (ext_edgeValueL2 (h0.trans (map_zero _).symm))
      rw [edgeH2ToH1_w22Affine, edgeTrace0_w1pAffine, map_zero] at htr
      exact hsin htr

end Papers.arxiv_2407_06661
