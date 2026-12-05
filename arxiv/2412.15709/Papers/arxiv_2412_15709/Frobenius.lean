module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Arati, P. Devaraj, Shankhadeep Mondal,
   "Optimal dual pairs of frames for erasures", arXiv:2412.15709,
   https://arxiv.org/abs/2412.15709. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2412_15709.Basic

import Mathlib.Analysis.RCLike.Lemmas

/-!
# Frobenius-Norm Optimality Analysis of Dual Frame Pairs

Formalization of Section 3 (Frobenius-norm optimality) of `main.tex`
(lines 97–273), studying dual pairs of finite frames minimizing the worst-case Frobenius norm of
the erasure error operator over all `m`-element erasure subsets.

Note on inner-product convention: Lean's `⟪x, y⟫_ℂ` is conjugate-linear in `x` and linear in `y`,
whereas the source preprint writes `\langle y, x \rangle` linearly in the first argument and
conjugate-linearly in the second. All formulas below respect Lean's convention faithfully.

## Main declarations

* `frobMaxError`, `frobOptInf`, `FrobOptimalDualPairs`: worst-case Frobenius erasure error,
  nested optimal error infima, and nested sets of `m`-erasure optimal dual pairs.
* `frobOptimalDualPairs_card_eq_pred`: stabilization `FrobOptimalDualPairs H N N =
  FrobOptimalDualPairs H N (N - 1)`.
* `frobOptInf_one_eq_finrank_div`, `mem_frobOptimalOne_iff`,
  `canonicalDual_mem_frobOptimalOne_iff_isEqualNorm`: exact characterization of `1`-erasure
  Frobenius optimality and equal-norm tight frames.
* `norm_eq_sqrt_of_isEqualNorm_isTight`: norm formula for equal-norm tight frames.
* `frobOptimalOne_nonempty`, `isOneUniform_of_mem_frobOptimalOne`,
  `dual_eq_canonicalDual_of_isEqualNorm_isTight`: nonemptiness, `1`-uniformity, and uniqueness of
  optimal duals for equal-norm tight frames.
* `exists_orderedPair_sum_ge`, `le_sSup_orderedPair_sum`: combinatorial double-counting lower bound.
* `frobOptimalDualPairs_nonempty`: nonemptiness of `FrobOptimalDualPairs H N m` for all `m` via
  compactness of equal-norm Parseval frames.
* `frobMaxError_of_mem_frobOptimalOne`, `le_frobOptInf`,
  `frobOptInf_eq_and_mem_iff_of_exists_const_re`: multi-erasure optimality lower bound and exact
  characterization under existence of a `1`-optimal dual pair with constant off-diagonal real
  overlap.
* `canonicalDual_mem_frobOptimal_tfae_of_isTight`: equivalence of all-`m` Frobenius optimality,
  `2`-uniformity, and equiangularity for tight frames with their canonical dual.
* `mem_frobOptimalDualPairs_unitary_iff`: unitary invariance of `FrobOptimalDualPairs H N m`.

## Source correspondence

Corresponds to Section 3 of `main.tex` (lines 97–273):
* Lines 98–101: `frobMaxError`, `frobOptInf`, `FrobOptimalDualPairs`.
* Line 102: `frobOptimalDualPairs_card_eq_pred`.
* `prop3point2` (and `e1fg formula`): `frobMaxError_one_eq_sup'`, `frobOptInf_one_eq_finrank_div`,
  `mem_frobOptimalOne_iff`, `canonicalDual_mem_frobOptimalOne_iff_isEqualNorm`.
* `equal norm PF exist`: `exists_equalNormParsevalFrame` (in `Basic`) and
  `norm_eq_sqrt_of_isEqualNorm_isTight`.
* Line 144: `frobOptimalOne_nonempty`.
* `thm5point4`: `isOneUniform_of_mem_frobOptimalOne`.
* Lines 161–171 (`equation9`): `dual_eq_canonicalDual_of_isEqualNorm_isTight`.
* `lemma3point4`: `exists_orderedPair_sum_ge`, `le_sSup_orderedPair_sum`.
* `thm3point5` (`eqn3point7`, `equation3point8`, `eqn11`): `frobMaxError_of_mem_frobOptimalOne`,
  `le_frobOptInf`, `frobOptInf_eq_and_mem_iff_of_exists_const_re`.
* Lines 253–255: `canonicalDual_mem_frobOptimal_tfae_of_isTight`.
* Lines 258–272: `mem_frobOptimalDualPairs_unitary_iff`.
-/

public section
noncomputable section

open Module (finrank)
open scoped InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2412_15709

section WorstCaseAndOptimalSets

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Worst-case Frobenius norm error `\epsilon_{F,G}^{(m)}` of `(F, G)` over all `m`-element
erasure subsets of `Fin N`. -/
@[expose]
def frobMaxError {N : ℕ} (F G : Fin N → H) (m : ℕ) : ℝ :=
  sSup ((fun Λ ↦ frobeniusNorm (erasureErrorOp F G Λ)) ''
    (erasureSubsets N m : Set (Finset (Fin N))))

/-- Definitional equation for `frobMaxError`. -/
theorem frobMaxError_def {N : ℕ} (F G : Fin N → H) (m : ℕ) :
    frobMaxError F G m =
      sSup ((fun Λ ↦ frobeniusNorm (erasureErrorOp F G Λ)) ''
        (erasureSubsets N m : Set (Finset (Fin N)))) :=
  rfl

/-- Nonnegativity of `frobMaxError`. -/
theorem frobMaxError_nonneg {N : ℕ} (F G : Fin N → H) (m : ℕ) :
    0 ≤ frobMaxError F G m := by
  rw [frobMaxError_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨Λ, -, rfl⟩
  exact frobeniusNorm_nonneg _

/-- For `m ≤ N`, `frobMaxError F G m` equals the finite supremum over `erasureSubsets N m`. -/
theorem frobMaxError_eq_sup' {N m : ℕ} (F G : Fin N → H) (hm : m ≤ N) :
    frobMaxError F G m =
      (erasureSubsets N m).sup' (erasureSubsets_nonempty hm)
        (fun Λ ↦ frobeniusNorm (erasureErrorOp F G Λ)) := by
  rw [frobMaxError_def, ← Finset.coe_image, Finset.sup'_eq_csSup_image]
  simp [Finset.coe_image]

/-- Any `m`-element erasure subset gives a lower bound on `frobMaxError F G m`. -/
theorem frobeniusNorm_le_frobMaxError {N m : ℕ} (F G : Fin N → H) {Λ : Finset (Fin N)}
    (hΛ : Λ ∈ erasureSubsets N m) :
    frobeniusNorm (erasureErrorOp F G Λ) ≤ frobMaxError F G m := by
  have hm : m ≤ N := by
    rw [mem_erasureSubsets_iff] at hΛ
    simpa [← hΛ] using Finset.card_le_univ Λ
  rw [frobMaxError_eq_sup' F G hm]
  exact Finset.le_sup' (fun Λ ↦ frobeniusNorm (erasureErrorOp F G Λ)) hΛ

/-- When `m ≤ N`, `frobMaxError F G m ≤ c` iff every `Λ ∈ erasureSubsets N m` satisfies
`frobeniusNorm (erasureErrorOp F G Λ) ≤ c`. -/
theorem frobMaxError_le_iff {N m : ℕ} (F G : Fin N → H) (hm : m ≤ N) {c : ℝ} :
    frobMaxError F G m ≤ c ↔
      ∀ Λ ∈ erasureSubsets N m, frobeniusNorm (erasureErrorOp F G Λ) ≤ c := by
  rw [frobMaxError_eq_sup' F G hm, Finset.sup'_le_iff]

/-- Zero-erasure worst-case Frobenius error is always `0`. -/
@[simp]
theorem frobMaxError_zero {N : ℕ} (F G : Fin N → H) : frobMaxError F G 0 = 0 := by
  have hsub : erasureSubsets N 0 = {∅} := by
    ext Λ
    simp [Finset.card_eq_zero]
  rw [frobMaxError_def, hsub, Finset.coe_singleton, Set.image_singleton,
    erasureErrorOp_empty, frobeniusNorm_def, ContinuousLinearMap.toLinearMap_zero, map_zero,
    csSup_singleton]

/-- Single-erasure worst-case Frobenius error expressed as `⨆ i : Fin N, ‖F i‖ * ‖G i‖`. -/
theorem frobMaxError_singleton_eq {N : ℕ} (F G : Fin N → H) :
    frobMaxError F G 1 = ⨆ i : Fin N, ‖F i‖ * ‖G i‖ := by
  have himg :
      (fun Λ ↦ frobeniusNorm (erasureErrorOp F G Λ)) ''
          (erasureSubsets N 1 : Set (Finset (Fin N))) =
        Set.range (fun i : Fin N ↦ ‖F i‖ * ‖G i‖) := by
    ext y
    simp only [Set.mem_image, Finset.mem_coe, mem_erasureSubsets_iff, Set.mem_range]
    constructor
    · rintro ⟨Λ, hΛ, rfl⟩
      rw [Finset.card_eq_one] at hΛ
      rcases hΛ with ⟨i, rfl⟩
      exact ⟨i, (frobeniusNorm_erasureErrorOp_singleton F G i).symm⟩
    · rintro ⟨i, rfl⟩
      refine ⟨{i}, Finset.card_singleton i, ?_⟩
      exact frobeniusNorm_erasureErrorOp_singleton F G i
  rw [frobMaxError_def, himg, iSup]

/-- Single-erasure worst-case Frobenius error as a finite `sup'` over `Fin N` for `0 < N`. -/
theorem frobMaxError_one_eq_sup' {N : ℕ} (hN : 0 < N) (F G : Fin N → H) :
    frobMaxError F G 1 =
      (Finset.univ : Finset (Fin N)).sup'
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN))
        (fun i ↦ ‖F i‖ * ‖G i‖) := by
  have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN)
  have h1 : 1 ≤ N := hN
  rw [frobMaxError_eq_sup' F G h1]
  refine le_antisymm ?_ ?_
  · rw [Finset.sup'_le_iff]
    intro Λ hΛ
    rw [mem_erasureSubsets_iff, Finset.card_eq_one] at hΛ
    rcases hΛ with ⟨i, rfl⟩
    rw [frobeniusNorm_erasureErrorOp_singleton]
    exact Finset.le_sup' (fun j : Fin N ↦ ‖F j‖ * ‖G j‖) (Finset.mem_univ i)
  · rw [Finset.sup'_le_iff]
    intro i _
    rw [← frobeniusNorm_erasureErrorOp_singleton F G i]
    exact Finset.le_sup' (fun Λ ↦ frobeniusNorm (erasureErrorOp F G Λ))
      (mem_erasureSubsets_iff.mpr (Finset.card_singleton i))

/-- Full-erasure worst-case Frobenius error equals `frobeniusNorm (erasureErrorOp F G univ)`. -/
theorem frobMaxError_card {N : ℕ} (F G : Fin N → H) :
    frobMaxError F G N = frobeniusNorm (erasureErrorOp F G Finset.univ) := by
  have hsub : erasureSubsets N N = {Finset.univ} := by
    ext Λ
    simp only [mem_erasureSubsets_iff, Finset.mem_singleton]
    constructor
    · intro hcard
      exact Finset.eq_univ_of_card Λ (by simpa using hcard)
    · rintro rfl
      exact Fintype.card_fin N
  rw [frobMaxError_def, hsub, Finset.coe_singleton, Set.image_singleton, csSup_singleton]

/-- For a dual pair `(F, G)`, erasing all coefficients yields the identity operator `1`. -/
theorem erasureErrorOp_univ_of_isDualPair {N : ℕ} {F G : Fin N → H} (h : IsDualPair F G) :
    erasureErrorOp F G Finset.univ = 1 := by
  have : CompleteSpace H := FiniteDimensional.completeSpace ℂ H
  ext f
  simp only [erasureErrorOp_apply, one_apply_eq_self]
  exact h.sum_left_smul_right f

end WorstCaseAndOptimalSets

section OptimalDefinitions

universe u

mutual

private def frobOptInfAux (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (N : ℕ) : ℕ → ULift.{u} ℝ
  | 0 => ⟨0⟩
  | k + 1 =>
      ⟨sInf ((fun p ↦ frobMaxError p.1 p.2 (k + 1)) '' FrobOptimalDualPairsAux H N k)⟩
termination_by m => (m, 0)

private def FrobOptimalDualPairsAux (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (N : ℕ) : ℕ → Set ((Fin N → H) × (Fin N → H))
  | 0 => {p | IsDualPair p.1 p.2}
  | k + 1 =>
      {p ∈ FrobOptimalDualPairsAux H N k |
        frobMaxError p.1 p.2 (k + 1) = (frobOptInfAux H N (k + 1)).down}
termination_by m => (m, 1)

end

/-- Nested infimum `\epsilon^{(m)}` of worst-case Frobenius erasure errors over `m - 1`-optimal
dual pairs, with base `\epsilon^{(0)} = 0`. -/
def frobOptInf (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (N m : ℕ) : ℝ :=
  (frobOptInfAux H N m).down

/-- Nested set `\mathcal{F}^{(m)}` of `m`-erasure optimal dual pairs under the Frobenius norm,
with base `\mathcal{F}^{(0)} = \{p \mid \mathrm{IsDualPair}\ p.1\ p.2\}`. -/
def FrobOptimalDualPairs (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (N m : ℕ) : Set ((Fin N → H) × (Fin N → H)) :=
  FrobOptimalDualPairsAux H N m

/-- Base value `frobOptInf H N 0 = 0`. -/
@[simp]
theorem frobOptInf_zero (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (N : ℕ) : frobOptInf H N 0 = 0 := by
  rw [frobOptInf, frobOptInfAux]

/-- Recursive equation for `frobOptInf H N (m + 1)`. -/
theorem frobOptInf_succ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (N m : ℕ) :
    frobOptInf H N (m + 1) =
      sInf ((fun p ↦ frobMaxError p.1 p.2 (m + 1)) '' FrobOptimalDualPairs H N m) := by
  rw [frobOptInf, frobOptInfAux]
  rfl

/-- Base set `FrobOptimalDualPairs H N 0 = {p | IsDualPair p.1 p.2}`. -/
theorem frobOptimalDualPairs_zero (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (N : ℕ) :
    FrobOptimalDualPairs H N 0 = {p | IsDualPair p.1 p.2} := by
  rw [FrobOptimalDualPairs, FrobOptimalDualPairsAux]

/-- Recursive equation for `FrobOptimalDualPairs H N (m + 1)`. -/
theorem frobOptimalDualPairs_succ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (N m : ℕ) :
    FrobOptimalDualPairs H N (m + 1) =
      {p ∈ FrobOptimalDualPairs H N m |
        frobMaxError p.1 p.2 (m + 1) = frobOptInf H N (m + 1)} := by
  rw [FrobOptimalDualPairs, FrobOptimalDualPairsAux]
  rfl

end OptimalDefinitions

section OptimalAPI

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Membership characterization for `FrobOptimalDualPairs H N 0`. -/
theorem mem_frobOptimalDualPairs_zero {N : ℕ} {p : (Fin N → H) × (Fin N → H)} :
    p ∈ FrobOptimalDualPairs H N 0 ↔ IsDualPair p.1 p.2 := by
  rw [frobOptimalDualPairs_zero]
  rfl

/-- Membership characterization for `FrobOptimalDualPairs H N (m + 1)`. -/
theorem mem_frobOptimalDualPairs_succ {N m : ℕ} {p : (Fin N → H) × (Fin N → H)} :
    p ∈ FrobOptimalDualPairs H N (m + 1) ↔
      p ∈ FrobOptimalDualPairs H N m ∧ frobMaxError p.1 p.2 (m + 1) = frobOptInf H N (m + 1) := by
  rw [frobOptimalDualPairs_succ]
  rfl

end OptimalAPI

section OptimalProperties

/-- Antitonicity of `FrobOptimalDualPairs H N` in the erasure count. -/
theorem frobOptimalDualPairs_antitone (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (N : ℕ) : Antitone (FrobOptimalDualPairs H N) := by
  intro m k hmk
  induction hmk with
  | refl => exact Set.Subset.rfl
  | @step k _ ih =>
      refine Set.Subset.trans (fun p hp ↦ ?_) ih
      exact (mem_frobOptimalDualPairs_succ.mp hp).1

end OptimalProperties

section OptimalAPI2

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Every element of `FrobOptimalDualPairs H N m` is a dual pair. -/
theorem isDualPair_of_mem_frobOptimalDualPairs {N m : ℕ} {p : (Fin N → H) × (Fin N → H)}
    (hp : p ∈ FrobOptimalDualPairs H N m) : IsDualPair p.1 p.2 :=
  mem_frobOptimalDualPairs_zero.mp (frobOptimalDualPairs_antitone H N (Nat.zero_le m) hp)

end OptimalAPI2

section ExplicitHProps

/-- Nonnegativity of `frobOptInf H N m`. -/
theorem frobOptInf_nonneg (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (N m : ℕ) : 0 ≤ frobOptInf H N m := by
  cases m with
  | zero => simp
  | succ k =>
      rw [frobOptInf_succ]
      refine Real.sInf_nonneg ?_
      rintro _ ⟨p, -, rfl⟩
      exact frobMaxError_nonneg p.1 p.2 (k + 1)

/-- Full-erasure optimal dual pairs coincide with `(N - 1)`-erasure optimal dual pairs. -/
theorem frobOptimalDualPairs_card_eq_pred (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (N : ℕ) :
    FrobOptimalDualPairs H N N = FrobOptimalDualPairs H N (N - 1) := by
  cases N with
  | zero => rfl
  | succ k =>
      rw [Nat.add_sub_cancel]
      have hconst : ∀ p ∈ FrobOptimalDualPairs H (k + 1) k,
          frobMaxError p.1 p.2 (k + 1) = frobeniusNorm (1 : H →L[ℂ] H) := by
        intro p hp
        rw [frobMaxError_card, erasureErrorOp_univ_of_isDualPair
          (isDualPair_of_mem_frobOptimalDualPairs hp)]
      ext p
      rw [mem_frobOptimalDualPairs_succ]
      constructor
      · intro hp
        exact hp.1
      · intro hp
        refine ⟨hp, ?_⟩
        have himg :
            (fun q ↦ frobMaxError q.1 q.2 (k + 1)) '' FrobOptimalDualPairs H (k + 1) k =
              {frobeniusNorm (1 : H →L[ℂ] H)} := by
          ext y
          simp only [Set.mem_image, Set.mem_singleton_iff]
          constructor
          · rintro ⟨q, hq, rfl⟩
            exact hconst q hq
          · rintro rfl
            exact ⟨p, hp, hconst p hp⟩
        rw [hconst p hp, frobOptInf_succ, himg, csInf_singleton]

end ExplicitHProps

section OneErasure

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

local instance instCompleteFrobOne : CompleteSpace H := FiniteDimensional.completeSpace ℂ H

private lemma finrank_le_sum_norm_mul {N : ℕ} {F G : Fin N → H} (hFG : IsDualPair F G) :
    (finrank ℂ H : ℝ) ≤ ∑ i : Fin N, ‖F i‖ * ‖G i‖ := by
  have htr_re := congrArg Complex.re (trace_dualPair_inner_symm_eq_finrank hFG).symm
  simp only [Complex.natCast_re, Complex.re_sum] at htr_re
  rw [htr_re]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc
    (⟪G i, F i⟫_ℂ).re ≤ ‖⟪G i, F i⟫_ℂ‖ := Complex.re_le_norm _
    _ ≤ ‖G i‖ * ‖F i‖ := norm_inner_le_norm (G i) (F i)
    _ = ‖F i‖ * ‖G i‖ := mul_comm _ _

private lemma finrank_div_le_frobMaxError_one {N : ℕ} (hN : 0 < N) {F G : Fin N → H}
    (hFG : IsDualPair F G) :
    (finrank ℂ H : ℝ) / N ≤ frobMaxError F G 1 := by
  have hle_max : ∑ i : Fin N, ‖F i‖ * ‖G i‖ ≤ (N : ℝ) * frobMaxError F G 1 := by
    calc
      ∑ i : Fin N, ‖F i‖ * ‖G i‖
          ≤ ∑ _i : Fin N, frobMaxError F G 1 := Finset.sum_le_sum fun i _ ↦ by
              rw [frobMaxError_one_eq_sup' hN]
              exact Finset.le_sup' (fun j : Fin N ↦ ‖F j‖ * ‖G j‖) (Finset.mem_univ i)
      _ = (N : ℝ) * frobMaxError F G 1 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [div_le_iff₀ (Nat.cast_pos.mpr hN), mul_comm]
  exact (finrank_le_sum_norm_mul hFG).trans hle_max

/-- Exact `1`-erasure infimal Frobenius error `frobOptInf H N 1 = finrank ℂ H / N`. -/
theorem frobOptInf_one_eq_finrank_div {N : ℕ} (hN : 0 < N) (hle : finrank ℂ H ≤ N) :
    frobOptInf H N 1 = (finrank ℂ H : ℝ) / N := by
  have : CompleteSpace H := FiniteDimensional.completeSpace ℂ H
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  obtain ⟨F', hF'⟩ := exists_equalNormParsevalFrame (H := H) hle
  have hdual : IsDualPair F' F' := isDualPair_self_of_isParseval hF'.isParseval
  have hF'err : frobMaxError F' F' 1 = (finrank ℂ H : ℝ) / N := by
    rw [frobMaxError_one_eq_sup' hN]
    have hconst : ∀ i : Fin N, ‖F' i‖ * ‖F' i‖ = (finrank ℂ H : ℝ) / N := fun i ↦ by
      rw [← sq]; simpa using hF'.norm_sq_eq_finrank_div_card i
    simp_rw [hconst]; exact Finset.sup'_const _ _
  rw [frobOptInf_succ]
  refine le_antisymm ?_ ?_
  · rw [← hF'err]
    exact csInf_le ⟨0, fun _ ⟨p, _, h⟩ ↦ h ▸ frobMaxError_nonneg p.1 p.2 1⟩
      ⟨(F', F'), mem_frobOptimalDualPairs_zero.mpr hdual, rfl⟩
  · refine le_csInf ⟨_, ⟨(F', F'), mem_frobOptimalDualPairs_zero.mpr hdual, rfl⟩⟩ ?_
    rintro _ ⟨p, hp, rfl⟩
    exact finrank_div_le_frobMaxError_one hN (mem_frobOptimalDualPairs_zero.mp hp)

/-- Characterization of `1`-erasure Frobenius optimal dual pairs. -/
theorem mem_frobOptimalOne_iff {N : ℕ} (hN : 0 < N) {F G : Fin N → H} :
    (F, G) ∈ FrobOptimalDualPairs H N 1 ↔
      IsDualPair F G ∧ ∀ i : Fin N, ‖F i‖ * ‖G i‖ = (finrank ℂ H : ℝ) / N := by
  have : CompleteSpace H := FiniteDimensional.completeSpace ℂ H
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  rw [mem_frobOptimalDualPairs_succ, mem_frobOptimalDualPairs_zero]
  constructor
  · rintro ⟨hdual, herr⟩
    have hle : finrank ℂ H ≤ N := finrank_le_card_of_isDualPair hdual
    rw [frobOptInf_one_eq_finrank_div (H := H) hN hle] at herr
    have hmax_le : ∀ i : Fin N, ‖F i‖ * ‖G i‖ ≤ (finrank ℂ H : ℝ) / N := fun i ↦ by
      rw [← herr, frobMaxError_one_eq_sup' hN]
      exact Finset.le_sup' (fun j : Fin N ↦ ‖F j‖ * ‖G j‖) (Finset.mem_univ i)
    have hsum_eq : ∑ i : Fin N, ‖F i‖ * ‖G i‖ = ∑ _i : Fin N, (finrank ℂ H : ℝ) / N := by
      refine le_antisymm (Finset.sum_le_sum fun i _ ↦ hmax_le i) ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')]
      exact finrank_le_sum_norm_mul hdual
    have hdiff_zero : ∑ i : Fin N, ((finrank ℂ H : ℝ) / N - ‖F i‖ * ‖G i‖) = 0 := by
      rw [Finset.sum_sub_distrib, ← hsum_eq, sub_self]
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      sub_nonneg.mpr (hmax_le i)).mp hdiff_zero
    exact ⟨hdual, fun i ↦ (sub_eq_zero.mp (hzero i (Finset.mem_univ i))).symm⟩
  · rintro ⟨hdual, hnorm⟩
    have hle : finrank ℂ H ≤ N := finrank_le_card_of_isDualPair hdual
    refine ⟨hdual, ?_⟩
    rw [frobOptInf_one_eq_finrank_div (H := H) hN hle, frobMaxError_one_eq_sup' hN]
    simp_rw [hnorm]; exact Finset.sup'_const _ _

/-- For an `A`-tight frame `F`, `(F, canonicalDual ℂ F)` is `1`-erasure Frobenius optimal iff `F`
is equal-norm. -/
theorem canonicalDual_mem_frobOptimalOne_iff_isEqualNorm {N : ℕ} (hN : 0 < N)
    {A : ℝ} {F : Fin N → H} (hF : FiniteFrame.IsTight ℂ A F) :
    (F, FiniteFrame.canonicalDual ℂ F) ∈ FrobOptimalDualPairs H N 1 ↔
      FiniteFrame.IsEqualNorm F := by
  have : CompleteSpace H := FiniteDimensional.completeSpace ℂ H
  have hdual : IsDualPair F (FiniteFrame.canonicalDual ℂ F) := isDualPair_canonicalDual hF.isFrame
  have hcd : ∀ i : Fin N, ‖F i‖ * ‖FiniteFrame.canonicalDual ℂ F i‖ = ‖F i‖ ^ 2 / A :=
    fun i ↦ by
      rw [canonicalDual_eq_inv_smul_of_isTight hF i, norm_smul, norm_inv,
        Complex.norm_real, Real.norm_of_nonneg hF.pos.le]
      ring
  rw [mem_frobOptimalOne_iff hN]
  refine ⟨fun ⟨_, hnorm⟩ ↦ ?_, fun heq ↦ ⟨hdual, fun i ↦ ?_⟩⟩
  · rw [FiniteFrame.isEqualNorm_iff_norm_sq]
    intro i j
    have hi := hnorm i
    have hj := hnorm j
    rw [hcd i] at hi
    rw [hcd j] at hj
    have hsq_eq : ‖F i‖ ^ 2 / A = ‖F j‖ ^ 2 / A := hi.trans hj.symm
    exact (div_left_inj₀ hF.pos.ne').mp hsq_eq
  · rw [hcd i]
    have htr := trace_dualPair_inner_eq_finrank hdual
    have htr_re := congrArg Complex.re htr
    simp only [Complex.re_sum, Complex.natCast_re] at htr_re
    have hterm : ∀ j : Fin N,
        (⟪F j, FiniteFrame.canonicalDual ℂ F j⟫_ℂ).re = ‖F i‖ ^ 2 / A := fun j ↦ by
      rw [canonicalDual_eq_inv_smul_of_isTight hF j, inner_smul_right, inner_self_eq_norm_sq_to_K,
        RCLike.ofReal_eq_complex_ofReal]
      rw [heq.norm_eq j i, ← Complex.ofReal_pow, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
        Complex.ofReal_re]
      ring
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htr_re
    exact eq_div_of_mul_eq (Nat.cast_ne_zero.mpr hN.ne') (by simpa [mul_comm] using htr_re)

/-- Norm of every vector in an equal-norm `A`-tight frame. -/
theorem norm_eq_sqrt_of_isEqualNorm_isTight {N : ℕ} {A : ℝ} {F : Fin N → H}
    (hF : FiniteFrame.IsTight ℂ A F) (heq : FiniteFrame.IsEqualNorm F) (i : Fin N) :
    ‖F i‖ = Real.sqrt (A * (finrank ℂ H : ℝ) / N) := by
  have : CompleteSpace H := FiniteDimensional.completeSpace ℂ H
  have hN : 0 < N := Fin.pos i
  have hopt := (canonicalDual_mem_frobOptimalOne_iff_isEqualNorm hN hF).mpr heq
  have hnorm := ((mem_frobOptimalOne_iff hN).mp hopt).2 i
  rw [canonicalDual_eq_inv_smul_of_isTight hF i, norm_smul, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg hF.pos.le] at hnorm
  have hsq : ‖F i‖ ^ 2 = A * (finrank ℂ H : ℝ) / N := by
    have hA : A ≠ 0 := hF.pos.ne'
    field_simp [hA] at hnorm ⊢
    linarith
  calc
    ‖F i‖ = Real.sqrt (‖F i‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ = Real.sqrt (A * (finrank ℂ H : ℝ) / N) := by rw [hsq]

/-- Nonemptiness of `FrobOptimalDualPairs H N 1` whenever `0 < N` and `finrank ℂ H ≤ N`. -/
theorem frobOptimalOne_nonempty {N : ℕ} (hN : 0 < N) (hle : finrank ℂ H ≤ N) :
    (FrobOptimalDualPairs H N 1).Nonempty := by
  have : CompleteSpace H := FiniteDimensional.completeSpace ℂ H
  obtain ⟨F, hF⟩ := exists_equalNormParsevalFrame (H := H) hle
  refine ⟨(F, FiniteFrame.canonicalDual ℂ F), ?_⟩
  exact (canonicalDual_mem_frobOptimalOne_iff_isEqualNorm hN hF.isParseval.isTight).mpr
    hF.isEqualNorm

/-- Every `1`-erasure Frobenius optimal dual pair is `1`-uniform. -/
theorem isOneUniform_of_mem_frobOptimalOne {N : ℕ} (hN : 0 < N) {F G : Fin N → H}
    (h : (F, G) ∈ FrobOptimalDualPairs H N 1) : IsOneUniform F G := by
  have : CompleteSpace H := FiniteDimensional.completeSpace ℂ H
  rw [isOneUniform_iff_eq_div hN]
  obtain ⟨hdual, hnorm⟩ := (mem_frobOptimalOne_iff hN).mp h
  refine ⟨hdual, fun i ↦ ?_⟩
  have htr : ∑ j : Fin N, ⟪G j, F j⟫_ℂ = (finrank ℂ H : ℂ) :=
    trace_dualPair_inner_symm_eq_finrank hdual
  have htr_re := congrArg Complex.re htr
  simp only [Complex.re_sum, Complex.natCast_re] at htr_re
  have hle : ∀ j : Fin N, (⟪G j, F j⟫_ℂ).re ≤ (finrank ℂ H : ℝ) / N := fun j ↦ by
    calc
      (⟪G j, F j⟫_ℂ).re ≤ ‖⟪G j, F j⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖G j‖ * ‖F j‖ := norm_inner_le_norm (G j) (F j)
      _ = ‖F j‖ * ‖G j‖ := mul_comm _ _
      _ = (finrank ℂ H : ℝ) / N := hnorm j
  have hdiff_zero : ∑ j : Fin N, ((finrank ℂ H : ℝ) / N - (⟪G j, F j⟫_ℂ).re) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne'), htr_re, sub_self]
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    sub_nonneg.mpr (hle j)).mp hdiff_zero
  have hre : (⟪G i, F i⟫_ℂ).re = (finrank ℂ H : ℝ) / N :=
    (sub_eq_zero.mp (hzero i (Finset.mem_univ i))).symm
  have him_sq : (⟪G i, F i⟫_ℂ).im ^ 2 ≤ 0 := by
    have hns : (⟪G i, F i⟫_ℂ).re ^ 2 + (⟪G i, F i⟫_ℂ).im ^ 2 = ‖⟪G i, F i⟫_ℂ‖ ^ 2 := by
      have hn := Complex.normSq_eq_norm_sq (⟪G i, F i⟫_ℂ)
      rw [Complex.normSq_apply, ← sq, ← sq] at hn
      exact hn
    have hbd : ‖⟪G i, F i⟫_ℂ‖ ^ 2 ≤ ((finrank ℂ H : ℝ) / N) ^ 2 := by
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      calc
        ‖⟪G i, F i⟫_ℂ‖ ≤ ‖G i‖ * ‖F i‖ := norm_inner_le_norm (G i) (F i)
        _ = ‖F i‖ * ‖G i‖ := mul_comm _ _
        _ = (finrank ℂ H : ℝ) / N := hnorm i
    rw [hre] at hns
    linarith
  have him : (⟪G i, F i⟫_ℂ).im = 0 := by
    nlinarith [sq_nonneg (⟪G i, F i⟫_ℂ).im, him_sq]
  apply Complex.ext
  · simpa using hre
  · simpa using him

/-- For an equal-norm tight frame `F`, the canonical dual is the unique dual forming a `1`-erasure
Frobenius optimal dual pair with `F`. -/
theorem dual_eq_canonicalDual_of_isEqualNorm_isTight {N : ℕ} (hN : 0 < N)
    {A : ℝ} {F G : Fin N → H} (hF : FiniteFrame.IsTight ℂ A F) (heq : FiniteFrame.IsEqualNorm F)
    (hFG : (F, G) ∈ FrobOptimalDualPairs H N 1) :
    G = FiniteFrame.canonicalDual ℂ F := by
  have : CompleteSpace H := FiniteDimensional.completeSpace ℂ H
  rcases Nat.eq_zero_or_pos (finrank ℂ H) with hd0 | hdpos
  · have : Subsingleton H := Module.finrank_zero_iff.mp hd0
    funext i
    exact Subsingleton.elim _ _
  · obtain ⟨hdual, hnorm⟩ := (mem_frobOptimalOne_iff hN).mp hFG
    have hcd_opt := (canonicalDual_mem_frobOptimalOne_iff_isEqualNorm hN hF).mpr heq
    have hcd_norm := ((mem_frobOptimalOne_iff hN).mp hcd_opt).2
    have hF_pos : ∀ i : Fin N, 0 < ‖F i‖ := fun i ↦ by
      rw [norm_eq_sqrt_of_isEqualNorm_isTight hF heq i]
      exact Real.sqrt_pos.mpr (div_pos (mul_pos hF.pos (Nat.cast_pos.mpr hdpos))
        (Nat.cast_pos.mpr hN))
    have hnorm_G : ∀ i : Fin N, ‖G i‖ = ‖FiniteFrame.canonicalDual ℂ F i‖ := fun i ↦ by
      have hi1 := hnorm i
      have hi2 := hcd_norm i
      exact mul_left_cancel₀ (hF_pos i).ne' (hi1.trans hi2.symm)
    let U : Fin N → H := fun i ↦ G i - FiniteFrame.canonicalDual ℂ F i
    have htr_U : ∑ i : Fin N, ⟪F i, U i⟫_ℂ = 0 := by
      have h1 := trace_dualPair_inner_eq_finrank hdual
      have h2 := trace_dualPair_inner_eq_finrank (isDualPair_canonicalDual hF.isFrame)
      simp only [U, inner_sub_right, Finset.sum_sub_distrib, h1, h2]
      exact sub_self _
    have hnorm_sq : ∀ i : Fin N,
        ‖G i‖ ^ 2 = ‖FiniteFrame.canonicalDual ℂ F i‖ ^ 2 +
          2 * A⁻¹ * (⟪F i, U i⟫_ℂ).re + ‖U i‖ ^ 2 := fun i ↦ by
      have hdecomp : G i = FiniteFrame.canonicalDual ℂ F i + U i := (add_sub_cancel _ _).symm
      rw [hdecomp, @norm_add_sq ℂ, canonicalDual_eq_inv_smul_of_isTight hF i, inner_smul_left]
      simp only [Complex.conj_inv, Complex.conj_ofReal, RCLike.re_eq_complex_re]
      have hre_mul : (((A : ℂ)⁻¹ * ⟪F i, U i⟫_ℂ)).re = A⁻¹ * (⟪F i, U i⟫_ℂ).re := by
        rw [← Complex.ofReal_inv]
        simp [Complex.mul_re]
      rw [hre_mul]
      ring
    have hsum_U : ∑ i : Fin N, ‖U i‖ ^ 2 = 0 := by
      have hsum_norm : ∑ i : Fin N, ‖G i‖ ^ 2 =
          ∑ i : Fin N, ‖FiniteFrame.canonicalDual ℂ F i‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ congrArg (· ^ 2) (hnorm_G i)
      have hsum_exp : ∑ i : Fin N, ‖G i‖ ^ 2 =
          ∑ i : Fin N, ‖FiniteFrame.canonicalDual ℂ F i‖ ^ 2 +
            2 * A⁻¹ * (∑ i : Fin N, ⟪F i, U i⟫_ℂ).re + ∑ i : Fin N, ‖U i‖ ^ 2 := by
        simp_rw [hnorm_sq, Finset.sum_add_distrib, ← Finset.mul_sum, Complex.re_sum]
      rw [htr_U, Complex.zero_re, mul_zero, add_zero] at hsum_exp
      linarith
    have hU_zero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg ‖U i‖).mp hsum_U
    funext i
    have hUi : ‖U i‖ = 0 := sq_eq_zero_iff.mp (hU_zero i (Finset.mem_univ i))
    exact sub_eq_zero.mp (norm_eq_zero.mp hUi)

end OneErasure

section CombinatorialHelpers

private lemma card_filter_mem_pair_erasureSubsets {N m : ℕ} (hm2 : 2 ≤ m)
    {i j : Fin N} (hij : i ≠ j) :
    ((erasureSubsets N m).filter (fun Λ ↦ i ∈ Λ ∧ j ∈ Λ)).card =
      (N - 2).choose (m - 2) := by
  classical
  let rest : Finset (Fin N) := (Finset.univ : Finset (Fin N)) \ {i, j}
  have hrest_card : rest.card = N - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hij]
  rw [← hrest_card, ← Finset.card_powersetCard (m - 2) rest]
  refine Finset.card_bij (fun Λ _ ↦ Λ \ {i, j}) ?_ ?_ ?_
  · intro Λ hΛ
    simp only [Finset.mem_filter, mem_erasureSubsets_iff] at hΛ
    rw [Finset.mem_powersetCard]
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · simp only [rest, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
        Finset.mem_singleton, true_and]
      simpa using (Finset.mem_sdiff.mp hx).2
    · have hsub : {i, j} ⊆ Λ := fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hΛ.2.1
        · exact (Finset.mem_singleton.mp hx') ▸ hΛ.2.2
      rw [Finset.card_sdiff_of_subset hsub, hΛ.1, Finset.card_pair hij]
  · intro Λ₁ hΛ₁ Λ₂ hΛ₂ heq
    simp only [Finset.mem_filter] at hΛ₁ hΛ₂
    ext x
    by_cases hx : x = i ∨ x = j
    · rcases hx with rfl | rfl <;> simp [hΛ₁.2.1, hΛ₂.2.1, hΛ₁.2.2, hΛ₂.2.2]
    · push Not at hx
      have hx1 : x ∈ Λ₁ ↔ x ∈ Λ₁ \ {i, j} := by simp [Finset.mem_sdiff, hx.1, hx.2]
      have hx2 : x ∈ Λ₂ ↔ x ∈ Λ₂ \ {i, j} := by simp [Finset.mem_sdiff, hx.1, hx.2]
      rw [hx1, hx2, heq]
  · intro Γ hΓ
    rw [Finset.mem_powersetCard] at hΓ
    have hiΓ : i ∉ insert j Γ := fun hm ↦ by
      rcases Finset.mem_insert.mp hm with rfl | hm'
      · exact hij rfl
      · simpa [rest] using hΓ.1 hm'
    have hjΓ : j ∉ Γ := fun hm ↦ by simpa [rest] using hΓ.1 hm
    refine ⟨insert i (insert j Γ), ?_, ?_⟩
    · simp only [Finset.mem_filter, mem_erasureSubsets_iff, Finset.mem_insert, true_or,
        or_true, and_true]
      rw [Finset.card_insert_of_notMem hiΓ, Finset.card_insert_of_notMem hjΓ, hΓ.2]; omega
    · ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | hxΓ, hne⟩
        · exact (hne (Or.inl rfl)).elim
        · exact (hne (Or.inr rfl)).elim
        · exact hxΓ
      · intro hxΓ
        have hxrest := hΓ.1 hxΓ
        simp only [rest, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
          Finset.mem_singleton, true_and] at hxrest
        exact ⟨Or.inr (Or.inr hxΓ), hxrest⟩

/-- Double-counting identity for ordered-pair sums over `erasureSubsets N m` (`2 ≤ m`). -/
theorem sum_erasureSubsets_orderedPair_sum {N m : ℕ} (hm2 : 2 ≤ m)
    (a : Fin N → Fin N → ℝ) :
    ∑ Λ ∈ erasureSubsets N m,
        ∑ p ∈ (Λ ×ˢ Λ).filter (fun p : Fin N × Fin N ↦ p.2 < p.1), a p.1 p.2 =
      ((N - 2).choose (m - 2) : ℝ) *
        ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin N × Fin N ↦ p.2 < p.1),
          a p.1 p.2 := by
  let pairs := (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin N × Fin N ↦ p.2 < p.1)
  have hrewrite : ∀ Λ : Finset (Fin N),
      ∑ p ∈ (Λ ×ˢ Λ).filter (fun p : Fin N × Fin N ↦ p.2 < p.1), a p.1 p.2 =
        ∑ p ∈ pairs, if p.1 ∈ Λ ∧ p.2 ∈ Λ then a p.1 p.2 else 0 := fun Λ ↦ by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext p; simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    tauto
  conv_lhs => arg 2; ext Λ; rw [hrewrite Λ]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hij : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2.ne'
  rw [← Finset.sum_filter (s := erasureSubsets N m) (p := fun Λ ↦ p.1 ∈ Λ ∧ p.2 ∈ Λ),
    Finset.sum_const, card_filter_mem_pair_erasureSubsets hm2 hij, nsmul_eq_mul]

private lemma mul_choose_two_sub_eq {N m : ℕ} (hm2 : 2 ≤ m) (hmN : m ≤ N) :
    m * (m - 1) * N.choose m = N * (N - 1) * (N - 2).choose (m - 2) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, (Nat.sub_add_cancel hm2).symm⟩
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 2 := ⟨N - 2, (Nat.sub_add_cancel (hm2.trans hmN)).symm⟩
  have h1 : (m' + 2) * (N' + 2).choose (m' + 2) = (N' + 2) * (N' + 1).choose (m' + 1) := by
    nlinarith [Nat.add_one_mul_choose_eq (N' + 1) (m' + 1)]
  have h2 : (m' + 1) * (N' + 1).choose (m' + 1) = (N' + 1) * N'.choose m' := by
    nlinarith [Nat.add_one_mul_choose_eq N' m']
  simp only [Nat.add_sub_cancel, Nat.add_one_sub_one]
  calc
    (m' + 2) * (m' + 1) * (N' + 2).choose (m' + 2)
        = (m' + 1) * ((m' + 2) * (N' + 2).choose (m' + 2)) := by ring
    _ = (N' + 2) * ((m' + 1) * (N' + 1).choose (m' + 1)) := by rw [h1]; ring
    _ = (N' + 2) * (N' + 1) * N'.choose m' := by rw [h2]; ring

/-- Combinatorial average lower bound: there exists an `m`-element subset whose ordered-pair sum
is at least `m * (m - 1) / (N * (N - 1))` times the full ordered-pair sum. -/
theorem exists_orderedPair_sum_ge {N m : ℕ} (hN : 1 < N) (hm1 : 1 ≤ m) (hmN : m ≤ N)
    (a : Fin N → Fin N → ℝ) :
    ∃ Λ ∈ erasureSubsets N m,
      (m : ℝ) * ((m : ℝ) - 1) *
          (∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin N × Fin N ↦ p.2 < p.1),
            a p.1 p.2) /
          ((N : ℝ) * ((N : ℝ) - 1)) ≤
        ∑ p ∈ (Λ ×ˢ Λ).filter (fun p : Fin N × Fin N ↦ p.2 < p.1), a p.1 p.2 := by
  let S : ℝ :=
    ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin N × Fin N ↦ p.2 < p.1), a p.1 p.2
  let g : Finset (Fin N) → ℝ := fun Λ ↦
    ∑ p ∈ (Λ ×ˢ Λ).filter (fun p : Fin N × Fin N ↦ p.2 < p.1), a p.1 p.2
  rcases eq_or_lt_of_le hm1 with rfl | hm2
  · obtain ⟨Λ, hΛ⟩ := erasureSubsets_nonempty hmN
    refine ⟨Λ, hΛ, ?_⟩
    have hempty : (Λ ×ˢ Λ).filter (fun p : Fin N × Fin N ↦ p.2 < p.1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p hp hlt
      rcases Finset.card_eq_one.mp (mem_erasureSubsets_iff.mp hΛ) with ⟨i, rfl⟩
      simp only [Finset.mem_product, Finset.mem_singleton] at hp
      rw [hp.1, hp.2] at hlt; exact lt_irrefl i hlt
    change _ ≤ ∑ p ∈ (Λ ×ˢ Λ).filter (fun p : Fin N × Fin N ↦ p.2 < p.1), a p.1 p.2
    rw [hempty, Finset.sum_empty]; simp
  · let C : ℝ := (m : ℝ) * ((m : ℝ) - 1) * S / ((N : ℝ) * ((N : ℝ) - 1))
    by_contra hcon; push Not at hcon
    have hsum_lt : ∑ Λ ∈ erasureSubsets N m, g Λ < ∑ _Λ ∈ erasureSubsets N m, C :=
      Finset.sum_lt_sum_of_nonempty (erasureSubsets_nonempty hmN) hcon
    rw [Finset.sum_const, card_erasureSubsets, nsmul_eq_mul] at hsum_lt
    have hsum_eq := sum_erasureSubsets_orderedPair_sum hm2 a
    change ∑ Λ ∈ erasureSubsets N m, g Λ = ((N - 2).choose (m - 2) : ℝ) * S at hsum_eq
    have hratio : (N.choose m : ℝ) * C = ((N - 2).choose (m - 2) : ℝ) * S := by
      have hmul := congrArg (fun k : ℕ ↦ (k : ℝ)) (mul_choose_two_sub_eq hm2 hmN)
      push_cast [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_sub (by omega : 1 ≤ N)] at hmul
      have hden : (N : ℝ) * ((N : ℝ) - 1) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (sub_ne_zero.mpr (by exact_mod_cast hN.ne'))
      dsimp [C]; rw [mul_div_assoc', div_eq_iff hden]; linear_combination S * hmul
    rw [hsum_eq, hratio] at hsum_lt; exact lt_irrefl _ hsum_lt

/-- Supremum version of the combinatorial average lower bound. -/
theorem le_sSup_orderedPair_sum {N m : ℕ} (hN : 1 < N) (hm1 : 1 ≤ m) (hmN : m ≤ N)
    (a : Fin N → Fin N → ℝ) :
    (m : ℝ) * ((m : ℝ) - 1) *
        (∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin N × Fin N ↦ p.2 < p.1),
          a p.1 p.2) /
        ((N : ℝ) * ((N : ℝ) - 1)) ≤
      sSup ((fun Λ ↦
        ∑ p ∈ (Λ ×ˢ Λ).filter (fun p : Fin N × Fin N ↦ p.2 < p.1), a p.1 p.2) ''
          (erasureSubsets N m : Set (Finset (Fin N)))) := by
  obtain ⟨Λ, hΛ, hle⟩ := exists_orderedPair_sum_ge hN hm1 hmN a
  exact hle.trans (le_csSup (Set.Finite.bddAbove ((erasureSubsets N m).finite_toSet.image _))
    ⟨Λ, hΛ, rfl⟩)

end CombinatorialHelpers

section Nonemptiness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

private lemma continuous_sum {α β ι : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t hat ih =>
      simp_rw [Finset.sum_insert hat]
      exact (hf a (Finset.mem_insert_self a t)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

omit [FiniteDimensional ℂ H] in
private lemma isClosed_equalNormParsevalSet (N : ℕ) :
    IsClosed {h : Fin N → H | FiniteFrame.IsEqualNormParseval ℂ h} := by
  have heq_set :
      {h : Fin N → H | FiniteFrame.IsEqualNormParseval ℂ h} =
        (⋂ x : H, {h : Fin N → H | ∑ i : Fin N, ‖⟪h i, x⟫_ℂ‖ ^ 2 = ‖x‖ ^ 2}) ∩
          (⋂ (i : Fin N) (j : Fin N), {h : Fin N → H | ‖h i‖ = ‖h j‖}) := by
    ext h
    simp only [Set.mem_ofPred_eq, FiniteFrame.isEqualNormParseval_iff, FiniteFrame.isParseval_iff,
      FiniteFrame.isEqualNorm_iff, Set.mem_inter_iff, Set.mem_iInter]
  rw [heq_set]
  refine IsClosed.inter (isClosed_iInter fun x ↦ isClosed_eq
    (continuous_sum Finset.univ fun i _ ↦
      ((continuous_apply i).inner continuous_const).norm.pow 2) continuous_const)
    (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_eq (continuous_apply i).norm (continuous_apply j).norm)

private lemma isCompact_equalNormParsevalSet {N : ℕ} (hN : 0 < N) :
    IsCompact {h : Fin N → H | FiniteFrame.IsEqualNormParseval ℂ h} := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have : ProperSpace (Fin N → H) := FiniteDimensional.proper_rclike ℂ (Fin N → H)
  let R : ℝ := Real.sqrt ((finrank ℂ H : ℝ) / N)
  have hsub : {h : Fin N → H | FiniteFrame.IsEqualNormParseval ℂ h} ⊆
      Metric.closedBall (0 : Fin N → H) R := by
    intro h hh
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    have hsq : ‖h i‖ ^ 2 = (finrank ℂ H : ℝ) / N := by
      simpa using hh.norm_sq_eq_finrank_div_card i
    rw [← Real.sqrt_sq (norm_nonneg (h i)), hsq]
  exact (isCompact_closedBall (0 : Fin N → H) R).of_isClosed_subset
    (isClosed_equalNormParsevalSet N) hsub

private lemma continuous_finset_sup' {α β ι : Type*} [TopologicalSpace α] [LinearOrder β]
    [TopologicalSpace β] [OrderTopology β] {s : Finset ι} (hs : s.Nonempty)
    {f : ι → α → β} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.sup' hs (fun i ↦ f i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert a t _ ih =>
      rcases t.eq_empty_or_nonempty with rfl | ht
      · simpa using hf a (Finset.mem_singleton_self a)
      · have hfn : (fun x ↦ (insert a t).sup' hs (fun i ↦ f i x)) =
            fun x ↦ f a x ⊔ t.sup' ht (fun i ↦ f i x) := by
          ext x
          exact Finset.sup'_insert ht (fun i ↦ f i x)
        rw [hfn]
        exact (hf a (Finset.mem_insert_self a t)).sup
          (ih ht fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_frobMaxError_diag (N m : ℕ) :
    Continuous (fun h : Fin N → H ↦ frobMaxError h h m) := by
  by_cases hm : m ≤ N
  · have hfn : (fun h : Fin N → H ↦ frobMaxError h h m) =
        fun h ↦ (erasureSubsets N m).sup' (erasureSubsets_nonempty hm)
          (fun Λ ↦ frobeniusNorm (erasureErrorOp h h Λ)) := by
      ext h; exact frobMaxError_eq_sup' h h hm
    rw [hfn]
    refine continuous_finset_sup' (erasureSubsets_nonempty hm) fun Λ _ ↦ ?_
    have hsqrt : (fun h : Fin N → H ↦ frobeniusNorm (erasureErrorOp h h Λ)) =
        fun h ↦ Real.sqrt (∑ j ∈ Λ, ∑ k ∈ Λ, (⟪h k, h j⟫_ℂ * ⟪h j, h k⟫_ℂ).re) := by
      ext h; rw [← Real.sqrt_sq (frobeniusNorm_nonneg _), frobeniusNorm_erasureErrorOp_sq]
    rw [hsqrt]
    refine Real.continuous_sqrt.comp (continuous_sum Λ fun j _ ↦ continuous_sum Λ fun k _ ↦ ?_)
    exact Complex.continuous_re.comp
      (((continuous_apply k).inner (continuous_apply j)).mul
        ((continuous_apply j).inner (continuous_apply k)))
  · have hemp : erasureSubsets N m = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro Λ hΛ; rw [mem_erasureSubsets_iff] at hΛ
      exact hm (hΛ ▸ (Finset.card_le_univ Λ).trans_eq (Fintype.card_fin N))
    have hconst : (fun h : Fin N → H ↦ frobMaxError h h m) = fun _ ↦ 0 := by
      ext h; simp [frobMaxError_def, hemp]
    rw [hconst]; exact continuous_const

private lemma exists_equalNormParseval_eq_erasureErrorOp_of_mem_frobOptimalOne
    {N : ℕ} (hN : 0 < N) (hd : 0 < finrank ℂ H) {F G : Fin N → H}
    (hFG : (F, G) ∈ FrobOptimalDualPairs H N 1) :
    ∃ h : Fin N → H, FiniteFrame.IsEqualNormParseval ℂ h ∧
      ∀ Λ : Finset (Fin N), erasureErrorOp h h Λ = erasureErrorOp F G Λ := by
  have : CompleteSpace H := FiniteDimensional.completeSpace ℂ H
  have h1u : IsOneUniform F G := isOneUniform_of_mem_frobOptimalOne hN hFG
  have hdual : IsDualPair F G := h1u.isDualPair
  have hnorm : ∀ i : Fin N, ‖F i‖ * ‖G i‖ = (finrank ℂ H : ℝ) / N :=
    ((mem_frobOptimalOne_iff hN).mp hFG).2
  let r : ℝ := (finrank ℂ H : ℝ) / N
  have hr_pos : 0 < r := div_pos (Nat.cast_pos.mpr hd) (Nat.cast_pos.mpr hN)
  have hF_pos : ∀ i : Fin N, 0 < ‖F i‖ := fun i ↦ by
    by_contra hle
    have h0 : ‖F i‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
    linarith [hnorm i, hr_pos, show ‖F i‖ * ‖G i‖ = 0 by rw [h0, zero_mul]]
  have hcollinear : ∀ i : Fin N, (‖F i‖ : ℂ) • G i = (‖G i‖ : ℂ) • F i := fun i ↦ by
    have hsq : ‖(‖F i‖ : ℂ) • G i - (‖G i‖ : ℂ) • F i‖ ^ 2 = 0 := by
      rw [@norm_sub_sq ℂ]
      have h1 : ‖(‖F i‖ : ℂ) • G i‖ ^ 2 = r ^ 2 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), hnorm i]
      have h2 : ‖(‖G i‖ : ℂ) • F i‖ ^ 2 = r ^ 2 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), mul_comm, hnorm i]
      have h3 : RCLike.re ⟪(‖F i‖ : ℂ) • G i, (‖G i‖ : ℂ) • F i⟫_ℂ = r ^ 2 := by
        rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, h1u.inner_eq_div hN i]
        change ((‖F i‖ : ℂ) * ((‖G i‖ : ℂ) * (r : ℂ))).re = r ^ 2
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
        nlinarith [hnorm i]
      rw [h1, h2, h3]; ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  have hG_eq : ∀ i : Fin N, G i = ((‖G i‖ / ‖F i‖ : ℝ) : ℂ) • F i := fun i ↦ by
    have hFi_ne : (‖F i‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hF_pos i).ne'
    calc
      G i = (‖F i‖ : ℂ)⁻¹ • ((‖F i‖ : ℂ) • G i) := by
            rw [smul_smul, inv_mul_cancel₀ hFi_ne, one_smul]
      _ = (‖F i‖ : ℂ)⁻¹ • ((‖G i‖ : ℂ) • F i) := by rw [hcollinear i]
      _ = ((‖G i‖ / ‖F i‖ : ℝ) : ℂ) • F i := by rw [smul_smul]; congr 1; push_cast; ring
  let c : Fin N → ℝ := fun i ↦ Real.sqrt (‖G i‖ / ‖F i‖)
  let h : Fin N → H := fun i ↦ (c i : ℂ) • F i
  have hc_sq : ∀ i : Fin N, c i ^ 2 = ‖G i‖ / ‖F i‖ := fun i ↦
    Real.sq_sqrt (div_nonneg (norm_nonneg _) (norm_nonneg _))
  have hpoint : ∀ (i : Fin N) (x : H), ⟪h i, x⟫_ℂ • h i = ⟪F i, x⟫_ℂ • G i := fun i x ↦ by
    have hc_mul : (c i : ℂ) * (c i : ℂ) = ((‖G i‖ / ‖F i‖ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← sq, hc_sq i]
    calc
      ⟪h i, x⟫_ℂ • h i = ((c i : ℂ) * ⟪F i, x⟫_ℂ) • ((c i : ℂ) • F i) := by
          simp only [h, inner_smul_left, Complex.conj_ofReal]
      _ = (⟪F i, x⟫_ℂ * ((c i : ℂ) * (c i : ℂ))) • F i := by rw [smul_smul]; congr 1; ring
      _ = ⟪F i, x⟫_ℂ • G i := by rw [hc_mul, ← smul_smul, ← hG_eq i]
  have hparseval : FiniteFrame.IsParseval ℂ h := fun x ↦ by
    have hrec : ∑ i : Fin N, ⟪h i, x⟫_ℂ • h i = x := by
      simp_rw [hpoint]; exact hdual.sum_left_smul_right x
    have hre := FiniteFrame.re_inner_frameOp_self (𝕜 := ℂ) h x
    rw [FiniteFrame.frameOp_apply, hrec] at hre
    rw [← hre, inner_self_eq_norm_sq]
  have heq : FiniteFrame.IsEqualNorm h := by
    rw [FiniteFrame.isEqualNorm_iff_norm_sq]
    have hnorm_h : ∀ i : Fin N, ‖h i‖ ^ 2 = r := fun i ↦ by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        hc_sq i]
      field_simp [(hF_pos i).ne']; rw [mul_comm, hnorm i]
    intro i j; rw [hnorm_h i, hnorm_h j]
  refine ⟨h, ⟨hparseval, heq⟩, fun Λ ↦ ?_⟩
  ext x; simp only [erasureErrorOp_apply]
  exact Finset.sum_congr rfl fun i _ ↦ hpoint i x

private lemma self_mem_frobOptimalDualPairs_of_eq_err {N m : ℕ}
    {h : Fin N → H} (hh : FiniteFrame.IsEqualNormParseval ℂ h)
    {F G : Fin N → H} (hp : (F, G) ∈ FrobOptimalDualPairs H N m)
    (herr : ∀ k : ℕ, frobMaxError h h k = frobMaxError F G k) :
    (h, h) ∈ FrobOptimalDualPairs H N m := by
  have : CompleteSpace H := FiniteDimensional.completeSpace ℂ H
  induction m with
  | zero => exact mem_frobOptimalDualPairs_zero.mpr (isDualPair_self_of_isParseval hh.isParseval)
  | succ k ih =>
      rw [mem_frobOptimalDualPairs_succ] at hp ⊢
      exact ⟨ih hp.1, (herr (k + 1)).trans hp.2⟩

/-- Nonemptiness of `FrobOptimalDualPairs H N m` for all `m : ℕ` whenever `0 < N` and
`finrank ℂ H ≤ N`. -/
theorem frobOptimalDualPairs_nonempty {N : ℕ} (hN : 0 < N) (hle : finrank ℂ H ≤ N) (m : ℕ) :
    (FrobOptimalDualPairs H N m).Nonempty := by
  have : CompleteSpace H := FiniteDimensional.completeSpace ℂ H
  rcases Nat.eq_zero_or_pos (finrank ℂ H) with hd0 | hdpos
  · have : Subsingleton H := Module.finrank_zero_iff.mp hd0
    have hzero : ∀ k : ℕ, ((0 : Fin N → H), (0 : Fin N → H)) ∈ FrobOptimalDualPairs H N k := by
      intro k; induction k with
      | zero =>
          rw [mem_frobOptimalDualPairs_zero]
          refine ⟨⟨1, 1, zero_lt_one, le_rfl, fun x ↦ ?_⟩, fun f ↦ ?_⟩
          · rw [Subsingleton.elim x 0]; simp
          · rw [Subsingleton.elim f 0]; simp
      | succ j ih =>
          rw [mem_frobOptimalDualPairs_succ]
          refine ⟨ih, ?_⟩
          have himg :
              (fun p ↦ frobMaxError p.1 p.2 (j + 1)) '' FrobOptimalDualPairs H N j =
                {frobMaxError (0 : Fin N → H) (0 : Fin N → H) (j + 1)} := by
            ext y; simp only [Set.mem_image, Set.mem_singleton_iff]
            refine ⟨?_, fun h ↦ h ▸ ⟨_, ih, rfl⟩⟩
            rintro ⟨p, -, rfl⟩
            have hp0 : p = ((0 : Fin N → H), (0 : Fin N → H)) := by
              ext i <;> exact Subsingleton.elim _ _
            rw [hp0]
          rw [frobOptInf_succ, himg, csInf_singleton]
    exact ⟨_, hzero m⟩
  · let K₀ : Set (Fin N → H) := {h | FiniteFrame.IsEqualNormParseval ℂ h}
    let K : ℕ → Set (Fin N → H) := fun k ↦ {h ∈ K₀ | (h, h) ∈ FrobOptimalDualPairs H N (k + 1)}
    have hK_step : ∀ k : ℕ, IsCompact (K k) ∧ (K k).Nonempty := by
      intro k; induction k with
      | zero =>
          have hK0_eq : K 0 = K₀ := by
            ext h; simp only [K, K₀, Set.mem_ofPred_eq, Nat.zero_add, and_iff_left_iff_imp]
            intro hh
            have hopt := (canonicalDual_mem_frobOptimalOne_iff_isEqualNorm hN
              hh.isParseval.isTight).mpr hh.isEqualNorm
            rwa [canonicalDual_eq_self_of_isParseval hh.isParseval] at hopt
          obtain ⟨h₀, hh₀⟩ := exists_equalNormParsevalFrame (H := H) hle
          rw [hK0_eq]; exact ⟨isCompact_equalNormParsevalSet hN, ⟨h₀, hh₀⟩⟩
      | succ k ih =>
          obtain ⟨hK_comp, hK_ne⟩ := ih
          let Φ : (Fin N → H) → ℝ := fun h ↦ frobMaxError h h (k + 2)
          have hΦ_cont : Continuous Φ := continuous_frobMaxError_diag N (k + 2)
          obtain ⟨h_star, hh_star, hmin⟩ := hK_comp.exists_isMinOn hK_ne hΦ_cont.continuousOn
          have hh_star_opt : (h_star, h_star) ∈ FrobOptimalDualPairs H N (k + 1) := hh_star.2
          have hinf_eq : frobOptInf H N (k + 2) = Φ h_star := by
            rw [frobOptInf_succ]; refine le_antisymm ?_ ?_
            · exact csInf_le ⟨0, fun _ ⟨p, _, h⟩ ↦ h ▸ frobMaxError_nonneg p.1 p.2 (k + 2)⟩
                ⟨_, hh_star_opt, rfl⟩
            · refine le_csInf ⟨Φ h_star, ⟨_, hh_star_opt, rfl⟩⟩ ?_
              rintro _ ⟨⟨F, G⟩, hFG, rfl⟩
              have hFG1 := frobOptimalDualPairs_antitone H N (by omega : 1 ≤ k + 1) hFG
              obtain ⟨h, hh, herrOp⟩ :=
                exists_equalNormParseval_eq_erasureErrorOp_of_mem_frobOptimalOne hN hdpos hFG1
              have herr : ∀ j : ℕ, frobMaxError h h j = frobMaxError F G j := fun j ↦ by
                simp only [frobMaxError_def, herrOp]
              have hh_opt := self_mem_frobOptimalDualPairs_of_eq_err hh hFG herr
              exact (hmin ⟨hh, hh_opt⟩).trans_eq (herr (k + 2))
          have hK_eq : K (k + 1) = K k ∩ Φ ⁻¹' {frobOptInf H N (k + 2)} := by
            ext h; simp only [K, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
              Set.mem_singleton_iff]
            rw [show k + 1 + 1 = k + 2 from rfl, mem_frobOptimalDualPairs_succ]; tauto
          refine ⟨?_, ⟨h_star, hh_star.1, mem_frobOptimalDualPairs_succ.mpr
            ⟨hh_star_opt, hinf_eq.symm⟩⟩⟩
          rw [hK_eq]; exact hK_comp.inter_right (isClosed_singleton.preimage hΦ_cont)
    cases m with
    | zero =>
        obtain ⟨h₀, hh₀⟩ := exists_equalNormParsevalFrame (H := H) hle
        exact ⟨(h₀, h₀),
          mem_frobOptimalDualPairs_zero.mpr (isDualPair_self_of_isParseval hh₀.isParseval)⟩
    | succ k => obtain ⟨h, hh⟩ := (hK_step k).2; exact ⟨(h, h), hh.2⟩

end Nonemptiness

section MultiErasure

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Worst-case Frobenius error formula for any `1`-erasure Frobenius optimal dual pair `(F, G)`
and `m ≤ N`. -/
theorem frobMaxError_of_mem_frobOptimalOne {N m : ℕ} (hm : m ≤ N) {F G : Fin N → H}
    (h : (F, G) ∈ FrobOptimalDualPairs H N 1) :
    frobMaxError F G m =
      Real.sqrt ((m : ℝ) * ((finrank ℂ H : ℝ) / N) ^ 2 +
        2 * sSup ((fun Λ ↦
          ∑ p ∈ (Λ ×ˢ Λ).filter (fun p : Fin N × Fin N ↦ p.2 < p.1),
            (⟪G p.2, G p.1⟫_ℂ * ⟪F p.1, F p.2⟫_ℂ).re) ''
          (erasureSubsets N m : Set (Finset (Fin N))))) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
    have hsub : erasureSubsets 0 0 = {∅} := by ext Λ; simp [Finset.card_eq_zero]
    simp [hsub]
  · have hnorm : ∀ i : Fin N, ‖F i‖ * ‖G i‖ = (finrank ℂ H : ℝ) / N :=
      ((mem_frobOptimalOne_iff hN).mp h).2
    let c : ℝ := (m : ℝ) * ((finrank ℂ H : ℝ) / N) ^ 2
    let g : Finset (Fin N) → ℝ := fun Λ ↦
      ∑ p ∈ (Λ ×ˢ Λ).filter (fun p : Fin N × Fin N ↦ p.2 < p.1),
        (⟪G p.2, G p.1⟫_ℂ * ⟪F p.1, F p.2⟫_ℂ).re
    have hΛ_eq : ∀ Λ ∈ erasureSubsets N m,
        frobeniusNorm (erasureErrorOp F G Λ) = Real.sqrt (c + 2 * g Λ) := fun Λ hΛ ↦ by
      have hcard : Λ.card = m := mem_erasureSubsets_iff.mp hΛ
      have hsq := frobeniusNorm_erasureErrorOp_sq_pairs F G Λ
      have hdiag : ∑ j ∈ Λ, ‖F j‖ ^ 2 * ‖G j‖ ^ 2 = c := by
        have hterm : ∀ j ∈ Λ, ‖F j‖ ^ 2 * ‖G j‖ ^ 2 = ((finrank ℂ H : ℝ) / N) ^ 2 :=
          fun j _ ↦ by rw [← mul_pow, hnorm j]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard, nsmul_eq_mul]
      rw [← Real.sqrt_sq (frobeniusNorm_nonneg _), hsq, hdiag]
    have hne := erasureSubsets_nonempty hm
    have hsup_eq :
        sSup (g '' (erasureSubsets N m : Set (Finset (Fin N)))) =
          (erasureSubsets N m).sup' hne g := by
      rw [← Finset.coe_image, Finset.sup'_eq_csSup_image]
      simp [Finset.coe_image]
    rw [frobMaxError_eq_sup' F G hm, hsup_eq]
    refine le_antisymm ?_ ?_
    · rw [Finset.sup'_le_iff]
      intro Λ hΛ
      rw [hΛ_eq Λ hΛ]
      exact Real.sqrt_le_sqrt (by linarith [Finset.le_sup' g hΛ])
    · obtain ⟨Λ₀, hΛ₀, hΛ₀_eq⟩ := (erasureSubsets N m).exists_mem_eq_sup' hne g
      rw [hΛ₀_eq, ← hΛ_eq Λ₀ hΛ₀]
      exact Finset.le_sup' (fun Λ ↦ frobeniusNorm (erasureErrorOp F G Λ)) hΛ₀

private lemma frobeniusNorm_univ_sq_of_isDualPair {N : ℕ} {F G : Fin N → H}
    (h : IsDualPair F G) :
    frobeniusNorm (erasureErrorOp F G Finset.univ) ^ 2 = (finrank ℂ H : ℝ) := by
  have : CompleteSpace H := FiniteDimensional.completeSpace ℂ H
  have hc := frobeniusNorm_erasureErrorOp_sq_complex F G Finset.univ
  rw [sum_inner_dualPair_double_eq_finrank h] at hc
  have hre := congrArg Complex.re hc
  simpa [← Complex.ofReal_pow] using hre

private lemma two_mul_orderedPair_sum_univ_of_mem_frobOptimalOne {N : ℕ} (hN : 0 < N)
    {F G : Fin N → H} (h : (F, G) ∈ FrobOptimalDualPairs H N 1) :
    2 * ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin N × Fin N ↦ p.2 < p.1),
        (⟪G p.2, G p.1⟫_ℂ * ⟪F p.1, F p.2⟫_ℂ).re =
      (finrank ℂ H : ℝ) * ((N : ℝ) - finrank ℂ H) / N := by
  obtain ⟨hdual, hnorm⟩ := (mem_frobOptimalOne_iff hN).mp h
  have hsq := frobeniusNorm_erasureErrorOp_sq_pairs F G Finset.univ
  rw [frobeniusNorm_univ_sq_of_isDualPair hdual] at hsq
  have hdiag : ∑ j : Fin N, ‖F j‖ ^ 2 * ‖G j‖ ^ 2 =
      (N : ℝ) * ((finrank ℂ H : ℝ) / N) ^ 2 := by
    have hterm : ∀ j : Fin N, ‖F j‖ ^ 2 * ‖G j‖ ^ 2 = ((finrank ℂ H : ℝ) / N) ^ 2 :=
      fun j ↦ by rw [← mul_pow, hnorm j]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hdiag] at hsq
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp [hN0] at hsq ⊢
  linarith

/-- Lower bound on `frobOptInf H N m` for `1 < m ≤ N`. -/
theorem le_frobOptInf {N : ℕ} (hle : finrank ℂ H ≤ N) {m : ℕ} (hm1 : 1 < m) (hmN : m ≤ N) :
    Real.sqrt ((m : ℝ) * ((finrank ℂ H : ℝ) / N) ^ 2 +
        (finrank ℂ H : ℝ) * m * (m - 1) * (N - finrank ℂ H) / (N ^ 2 * (N - 1))) ≤
      frobOptInf H N m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  have hN : 0 < N := by omega
  have hN1 : 1 < N := by omega
  rw [frobOptInf_succ]
  obtain ⟨p₀, hp₀⟩ := frobOptimalDualPairs_nonempty (H := H) hN hle k
  refine le_csInf ⟨frobMaxError p₀.1 p₀.2 (k + 1), ⟨p₀, hp₀, rfl⟩⟩ ?_
  rintro _ ⟨⟨F, G⟩, hFG, rfl⟩
  dsimp only
  have hFG1 : (F, G) ∈ FrobOptimalDualPairs H N 1 :=
    frobOptimalDualPairs_antitone H N (by omega : 1 ≤ k) hFG
  rw [frobMaxError_of_mem_frobOptimalOne hmN hFG1]
  refine Real.sqrt_le_sqrt ?_
  have hcomb := le_sSup_orderedPair_sum hN1 (by omega : 1 ≤ k + 1) hmN
    (fun i j ↦ (⟪G j, G i⟫_ℂ * ⟪F i, F j⟫_ℂ).re)
  have hfull := two_mul_orderedPair_sum_univ_of_mem_frobOptimalOne hN hFG1
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hN1_ne : (N : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hN1.ne')
  have h2 := mul_le_mul_of_nonneg_left hcomb (by norm_num : (0 : ℝ) ≤ 2)
  have hfull' : ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter
        (fun p : Fin N × Fin N ↦ p.2 < p.1),
        (⟪G p.2, G p.1⟫_ℂ * ⟪F p.1, F p.2⟫_ℂ).re =
      (finrank ℂ H : ℝ) * ((N : ℝ) - finrank ℂ H) / (2 * N) := by
    field_simp [hN0] at hfull ⊢; linarith
  have halg : 2 * (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) *
      (∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin N × Fin N ↦ p.2 < p.1),
        (⟪G p.2, G p.1⟫_ℂ * ⟪F p.1, F p.2⟫_ℂ).re) / ((N : ℝ) * ((N : ℝ) - 1))) =
      (finrank ℂ H : ℝ) * ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) *
        ((N : ℝ) - finrank ℂ H) / ((N : ℝ) ^ 2 * ((N : ℝ) - 1)) := by
    rw [hfull']; field_simp [hN0, hN1_ne]
  linarith

private lemma frobMaxError_eq_of_const_re {N k : ℕ} (hk : k ≤ N) (hN1 : 1 < N)
    {F' G' : Fin N → H} (hFG' : (F', G') ∈ FrobOptimalDualPairs H N 1) {c : ℝ}
    (hc : ∀ i j : Fin N, i ≠ j → (⟪G' j, G' i⟫_ℂ * ⟪F' i, F' j⟫_ℂ).re = c) :
    c = (finrank ℂ H : ℝ) * (N - finrank ℂ H) / (N ^ 2 * (N - 1)) ∧
      frobMaxError F' G' k =
        Real.sqrt ((k : ℝ) * ((finrank ℂ H : ℝ) / N) ^ 2 +
          (finrank ℂ H : ℝ) * k * (k - 1) * (N - finrank ℂ H) / (N ^ 2 * (N - 1))) := by
  have : CompleteSpace H := FiniteDimensional.completeSpace ℂ H
  have hN : 0 < N := by omega
  obtain ⟨hdual, hnorm⟩ := (mem_frobOptimalOne_iff hN).mp hFG'
  have hsq_univ := frobeniusNorm_erasureErrorOp_sq_offDiag F' G' Finset.univ
  rw [frobeniusNorm_univ_sq_of_isDualPair hdual] at hsq_univ
  have hdiag_univ : ∑ j : Fin N, ‖F' j‖ ^ 2 * ‖G' j‖ ^ 2 =
      (N : ℝ) * ((finrank ℂ H : ℝ) / N) ^ 2 := by
    have hterm : ∀ j : Fin N, ‖F' j‖ ^ 2 * ‖G' j‖ ^ 2 = ((finrank ℂ H : ℝ) / N) ^ 2 :=
      fun j ↦ by rw [← mul_pow, hnorm j]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hoff_univ : ∑ p ∈ (Finset.univ : Finset (Fin N)).offDiag,
      (⟪G' p.2, G' p.1⟫_ℂ * ⟪F' p.1, F' p.2⟫_ℂ).re = (N : ℝ) * ((N : ℝ) - 1) * c := by
    have hterm : ∀ p ∈ (Finset.univ : Finset (Fin N)).offDiag,
        (⟪G' p.2, G' p.1⟫_ℂ * ⟪F' p.1, F' p.2⟫_ℂ).re = c := fun p hp ↦
      hc p.1 p.2 (Finset.mem_offDiag.mp hp).2.2
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.offDiag_card, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hNN : (N * N - N : ℕ) = N * (N - 1) := by
      cases N with
      | zero => simp
      | succ m => rw [Nat.add_sub_cancel, Nat.mul_add, mul_one, Nat.add_sub_cancel]
    rw [hNN, Nat.cast_mul, Nat.cast_sub hN]; simp [mul_assoc]
  rw [hdiag_univ, hoff_univ] at hsq_univ
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hN1_ne : (N : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hN1.ne')
  have hden : (N : ℝ) ^ 2 * ((N : ℝ) - 1) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hN0) hN1_ne
  have hc_val :
      c = (finrank ℂ H : ℝ) * ((N : ℝ) - finrank ℂ H) / ((N : ℝ) ^ 2 * ((N : ℝ) - 1)) := by
    field_simp [hN0] at hsq_univ
    apply eq_div_of_mul_eq hden; linear_combination -hsq_univ
  refine ⟨hc_val, ?_⟩
  let val : ℝ := (k : ℝ) * ((finrank ℂ H : ℝ) / N) ^ 2 +
    (finrank ℂ H : ℝ) * k * (k - 1) * (N - finrank ℂ H) / (N ^ 2 * (N - 1))
  have hconst_err : ∀ Λ ∈ erasureSubsets N k,
      frobeniusNorm (erasureErrorOp F' G' Λ) = Real.sqrt val := fun Λ hΛ ↦ by
    have hcard : Λ.card = k := mem_erasureSubsets_iff.mp hΛ
    have hsq := frobeniusNorm_erasureErrorOp_sq_offDiag F' G' Λ
    have hdiag : ∑ j ∈ Λ, ‖F' j‖ ^ 2 * ‖G' j‖ ^ 2 = (k : ℝ) * ((finrank ℂ H : ℝ) / N) ^ 2 := by
      have hterm : ∀ j ∈ Λ, ‖F' j‖ ^ 2 * ‖G' j‖ ^ 2 = ((finrank ℂ H : ℝ) / N) ^ 2 :=
        fun j _ ↦ by rw [← mul_pow, hnorm j]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard, nsmul_eq_mul]
    have hoff : ∑ p ∈ Λ.offDiag, (⟪G' p.2, G' p.1⟫_ℂ * ⟪F' p.1, F' p.2⟫_ℂ).re =
        (k : ℝ) * ((k : ℝ) - 1) * c := by
      have hterm : ∀ p ∈ Λ.offDiag,
          (⟪G' p.2, G' p.1⟫_ℂ * ⟪F' p.1, F' p.2⟫_ℂ).re = c := fun p hp ↦
        hc p.1 p.2 (Finset.mem_offDiag.mp hp).2.2
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.offDiag_card, hcard, nsmul_eq_mul]
      cases k with
      | zero => simp
      | succ j =>
          have hkk : ((j + 1) * (j + 1) - (j + 1) : ℕ) = (j + 1) * j := by
            rw [Nat.mul_add, mul_one, Nat.add_sub_cancel]
          rw [hkk]; push_cast; ring
    rw [← Real.sqrt_sq (frobeniusNorm_nonneg _), hsq, hdiag, hoff, hc_val]
    congr 1; dsimp [val]; ring
  rw [frobMaxError_eq_sup' F' G' hk]
  refine le_antisymm (Finset.sup'_le _ _ fun Λ hΛ ↦ (hconst_err Λ hΛ).le) ?_
  obtain ⟨Λ₀, hΛ₀⟩ := erasureSubsets_nonempty hk
  rw [← hconst_err Λ₀ hΛ₀]
  exact Finset.le_sup' (fun Λ ↦ frobeniusNorm (erasureErrorOp F' G' Λ)) hΛ₀

/-- For every `1 < ℓ ≤ N`, under existence of a `1`-optimal dual pair with constant off-diagonal
real overlap, `frobOptInf H N ℓ` attains the lower bound and `FrobOptimalDualPairs H N ℓ` contains
all `1`-optimal dual pairs with constant off-diagonal real overlap. -/
theorem frobOptInf_eq_and_const_subset_of_exists_const_re {N : ℕ} (hle : finrank ℂ H ≤ N)
    (hex : ∃ p ∈ FrobOptimalDualPairs H N 1,
      ∃ c : ℝ, ∀ i j : Fin N, i ≠ j →
        (⟪p.2 j, p.2 i⟫_ℂ * ⟪p.1 i, p.1 j⟫_ℂ).re = c)
    {ℓ : ℕ} (hℓ1 : 1 < ℓ) (hℓN : ℓ ≤ N) :
    frobOptInf H N ℓ =
        Real.sqrt ((ℓ : ℝ) * ((finrank ℂ H : ℝ) / N) ^ 2 +
          (finrank ℂ H : ℝ) * ℓ * (ℓ - 1) * (N - finrank ℂ H) / (N ^ 2 * (N - 1))) ∧
      {p ∈ FrobOptimalDualPairs H N 1 |
        ∃ c : ℝ, ∀ i j : Fin N, i ≠ j →
          (⟪p.2 j, p.2 i⟫_ℂ * ⟪p.1 i, p.1 j⟫_ℂ).re = c} ⊆
        FrobOptimalDualPairs H N ℓ := by
  have hN1 : 1 < N := by omega
  let ConstSet : Set ((Fin N → H) × (Fin N → H)) :=
    {p ∈ FrobOptimalDualPairs H N 1 |
      ∃ c : ℝ, ∀ i j : Fin N, i ≠ j → (⟪p.2 j, p.2 i⟫_ℂ * ⟪p.1 i, p.1 j⟫_ℂ).re = c}
  have hind : ∀ k : ℕ, 1 ≤ k → k ≤ N →
      ConstSet ⊆ FrobOptimalDualPairs H N k ∧
        (1 < k → frobOptInf H N k =
          Real.sqrt ((k : ℝ) * ((finrank ℂ H : ℝ) / N) ^ 2 +
            (finrank ℂ H : ℝ) * k * (k - 1) * (N - finrank ℂ H) / (N ^ 2 * (N - 1)))) := by
    intro k hk1 hkN
    induction k with
    | zero => omega
    | succ j ih =>
        rcases eq_or_lt_of_le hk1 with h1 | hj1
        · have hj0 : j = 0 := by omega
          subst hj0; exact ⟨fun p hp ↦ hp.1, fun hlt ↦ (lt_irrefl 1 hlt).elim⟩
        · obtain ⟨hsub_j, _⟩ := ih (by omega) (by omega)
          obtain ⟨p', hp'1, c', hc'⟩ := hex
          have hp'_err := (frobMaxError_eq_of_const_re hkN hN1 hp'1 hc').2
          have hinf_eq :
              frobOptInf H N (j + 1) =
                Real.sqrt (((j + 1 : ℕ) : ℝ) * ((finrank ℂ H : ℝ) / N) ^ 2 +
                  (finrank ℂ H : ℝ) * (j + 1 : ℕ) * ((j + 1 : ℕ) - 1) *
                    (N - finrank ℂ H) / (N ^ 2 * (N - 1))) := by
            refine le_antisymm ?_ (le_frobOptInf hle (by omega) hkN)
            rw [← hp'_err, frobOptInf_succ]
            refine csInf_le ⟨0, fun _ ⟨q, _, h⟩ ↦ h ▸ frobMaxError_nonneg q.1 q.2 (j + 1)⟩
              ⟨p', hsub_j ⟨hp'1, c', hc'⟩, rfl⟩
          refine ⟨fun q hq ↦ ?_, fun _ ↦ hinf_eq⟩
          rw [mem_frobOptimalDualPairs_succ]
          refine ⟨hsub_j hq, ?_⟩
          obtain ⟨hq1, cq, hcq⟩ := hq
          rw [(frobMaxError_eq_of_const_re hkN hN1 hq1 hcq).2, hinf_eq]
  exact ⟨(hind ℓ (by omega) hℓN).2 hℓ1, (hind ℓ (by omega) hℓN).1⟩

private lemma filter_pair_lt_eq {N : ℕ} {a b : Fin N} (hab : a < b) :
    (({a, b} : Finset (Fin N)) ×ˢ {a, b}).filter
      (fun q : Fin N × Fin N ↦ q.2 < q.1) = {(b, a)} := by
  ext ⟨x, y⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
    Prod.mk.injEq]
  refine ⟨?_, fun ⟨h1, h2⟩ ↦ ⟨⟨Or.inr h1, Or.inl h2⟩, h1 ▸ h2 ▸ hab⟩⟩
  rintro ⟨⟨rfl | rfl, rfl | rfl⟩, hxy⟩
  · exact (lt_irrefl _ hxy).elim
  · exact (not_lt_of_gt hab hxy).elim
  · exact ⟨rfl, rfl⟩
  · exact (lt_irrefl _ hxy).elim

/-- Full characterization of `frobOptInf H N m` and `FrobOptimalDualPairs H N m` for `1 < m ≤ N`
when a `1`-optimal dual pair with constant off-diagonal real overlap exists. -/
theorem frobOptInf_eq_and_mem_iff_of_exists_const_re {N m : ℕ} (hle : finrank ℂ H ≤ N)
    (hm1 : 1 < m) (hmN : m ≤ N)
    (hex : ∃ p ∈ FrobOptimalDualPairs H N 1,
      ∃ c : ℝ, ∀ i j : Fin N, i ≠ j →
        (⟪p.2 j, p.2 i⟫_ℂ * ⟪p.1 i, p.1 j⟫_ℂ).re = c) :
    frobOptInf H N m =
        Real.sqrt ((m : ℝ) * ((finrank ℂ H : ℝ) / N) ^ 2 +
          (finrank ℂ H : ℝ) * m * (m - 1) * (N - finrank ℂ H) / (N ^ 2 * (N - 1))) ∧
      FrobOptimalDualPairs H N m =
        {p ∈ FrobOptimalDualPairs H N 1 |
          ∃ c : ℝ, ∀ i j : Fin N, i ≠ j →
            (⟪p.2 j, p.2 i⟫_ℂ * ⟪p.1 i, p.1 j⟫_ℂ).re = c} := by
  obtain ⟨hinf_m, hsub_m⟩ :=
    frobOptInf_eq_and_const_subset_of_exists_const_re hle hex hm1 hmN
  refine ⟨hinf_m, le_antisymm ?_ hsub_m⟩
  intro p hp
  have hp1 := frobOptimalDualPairs_antitone H N (by omega : 1 ≤ m) hp
  have hp2 := frobOptimalDualPairs_antitone H N (by omega : 2 ≤ m) hp
  obtain ⟨hinf2, _⟩ :=
    frobOptInf_eq_and_const_subset_of_exists_const_re hle hex (ℓ := 2) (by norm_num) (by omega)
  have hN : 0 < N := by omega
  have hN1 : 1 < N := by omega
  have herr2 : frobMaxError p.1 p.2 2 = frobOptInf H N 2 :=
    (mem_frobOptimalDualPairs_succ.mp hp2).2
  rw [hinf2] at herr2
  let c₀ : ℝ := (finrank ℂ H : ℝ) * ((N : ℝ) - finrank ℂ H) / ((N : ℝ) ^ 2 * ((N : ℝ) - 1))
  let a : Fin N → Fin N → ℝ := fun i j ↦ (⟪p.2 j, p.2 i⟫_ℂ * ⟪p.1 i, p.1 j⟫_ℂ).re
  let g : Finset (Fin N) → ℝ := fun Λ ↦
    ∑ q ∈ (Λ ×ˢ Λ).filter (fun q : Fin N × Fin N ↦ q.2 < q.1), a q.1 q.2
  have hle_c₀ : ∀ Λ ∈ erasureSubsets N 2, g Λ ≤ c₀ := fun Λ hΛ ↦ by
    have hnorm := frobeniusNorm_le_frobMaxError p.1 p.2 hΛ; rw [herr2] at hnorm
    have harg_nn : 0 ≤ (2 : ℝ) * ((finrank ℂ H : ℝ) / N) ^ 2 + 2 * c₀ := by
      have : 0 ≤ (N : ℝ) - finrank ℂ H := by
        linarith [show (finrank ℂ H : ℝ) ≤ N by exact_mod_cast hle]
      have : 0 ≤ (N : ℝ) - 1 := by linarith [show (1 : ℝ) ≤ N by exact_mod_cast hN]
      dsimp [c₀]; positivity
    have harg_eq : ((2 : ℕ) : ℝ) * ((finrank ℂ H : ℝ) / N) ^ 2 +
        (finrank ℂ H : ℝ) * (2 : ℕ) * ((2 : ℕ) - 1) * (N - finrank ℂ H) / (N ^ 2 * (N - 1)) =
        (2 : ℝ) * ((finrank ℂ H : ℝ) / N) ^ 2 + 2 * c₀ := by dsimp [c₀]; norm_num; ring
    have hsq_le : frobeniusNorm (erasureErrorOp p.1 p.2 Λ) ^ 2 ≤
        (2 : ℝ) * ((finrank ℂ H : ℝ) / N) ^ 2 + 2 * c₀ := by
      have h1 := pow_le_pow_left₀ (frobeniusNorm_nonneg _) hnorm 2
      rwa [harg_eq, Real.sq_sqrt harg_nn] at h1
    have hsq := frobeniusNorm_erasureErrorOp_sq_pairs p.1 p.2 Λ
    have hdiag : ∑ j ∈ Λ, ‖p.1 j‖ ^ 2 * ‖p.2 j‖ ^ 2 = 2 * ((finrank ℂ H : ℝ) / N) ^ 2 := by
      have hnorm1 := ((mem_frobOptimalOne_iff hN).mp hp1).2
      have hterm : ∀ j ∈ Λ, ‖p.1 j‖ ^ 2 * ‖p.2 j‖ ^ 2 = ((finrank ℂ H : ℝ) / N) ^ 2 :=
        fun j _ ↦ by rw [← mul_pow, hnorm1 j]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, mem_erasureSubsets_iff.mp hΛ, nsmul_eq_mul]
      norm_num
    rw [hsq, hdiag] at hsq_le
    change 2 * ((finrank ℂ H : ℝ) / N) ^ 2 + 2 * g Λ ≤ _ at hsq_le; linarith
  have hsum_eq_c₀ : ∑ Λ ∈ erasureSubsets N 2, g Λ = ∑ _Λ ∈ erasureSubsets N 2, c₀ := by
    have hdc := sum_erasureSubsets_orderedPair_sum (N := N) (m := 2) le_rfl a
    have hfull := two_mul_orderedPair_sum_univ_of_mem_frobOptimalOne hN hp1
    have hN2 : ((N - 2).choose (2 - 2) : ℝ) = 1 := by simp
    change ∑ Λ ∈ erasureSubsets N 2, g Λ = ((N - 2).choose (2 - 2) : ℝ) * _ at hdc
    rw [hdc, hN2, one_mul, Finset.sum_const, card_erasureSubsets, nsmul_eq_mul]
    have hch2 : (N.choose 2 : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
      have hdiv : 2 ∣ N * (N - 1) := Nat.even_mul_pred_self N |>.two_dvd
      have hcast := congrArg (fun t : ℕ ↦ (t : ℝ)) (Nat.choose_two_right N)
      rw [Nat.cast_div hdiv (by norm_num), Nat.cast_mul, Nat.cast_sub (hN : 1 ≤ N)] at hcast
      simpa using hcast
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hN1_ne : (N : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hN1.ne')
    have hfull' : ∑ q ∈ (Finset.univ ×ˢ Finset.univ).filter
          (fun q : Fin N × Fin N ↦ q.2 < q.1), a q.1 q.2 =
        (finrank ℂ H : ℝ) * ((N : ℝ) - finrank ℂ H) / (2 * N) := by
      change ∑ q ∈ (Finset.univ ×ˢ Finset.univ).filter (fun q : Fin N × Fin N ↦ q.2 < q.1),
        (⟪p.2 q.2, p.2 q.1⟫_ℂ * ⟪p.1 q.1, p.1 q.2⟫_ℂ).re = _
      field_simp [hN0] at hfull ⊢; linarith
    rw [hch2, hfull']; dsimp [c₀]; field_simp [hN0, hN1_ne]
  have hdiff_zero : ∑ Λ ∈ erasureSubsets N 2, (c₀ - g Λ) = 0 := by
    rw [Finset.sum_sub_distrib, ← hsum_eq_c₀, sub_self]
  have heq_c₀ : ∀ Λ ∈ erasureSubsets N 2, g Λ = c₀ := fun Λ hΛ ↦
    (sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun Λ' hΛ' ↦
      sub_nonneg.mpr (hle_c₀ Λ' hΛ')).mp hdiff_zero Λ hΛ)).symm
  refine ⟨hp1, c₀, fun i j hij ↦ ?_⟩
  change a i j = c₀
  have hpair_eq := heq_c₀ {i, j} (mem_erasureSubsets_iff.mpr (Finset.card_pair hij))
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have ha_symm : a i j = a j i := by
      dsimp [a]; rw [← Complex.conj_re, map_mul, inner_conj_symm, inner_conj_symm]
    rw [ha_symm, ← hpair_eq]; dsimp [g]; rw [filter_pair_lt_eq hlt, Finset.sum_singleton]
  · rw [← hpair_eq]; dsimp [g]
    rw [Finset.pair_comm i j, filter_pair_lt_eq hgt, Finset.sum_singleton]

end MultiErasure

section TightTFAE

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

local instance instCompleteFrobTwo : CompleteSpace H := FiniteDimensional.completeSpace ℂ H

/-- For an `A`-tight frame `F`, assuming a `1`-optimal dual pair with constant off-diagonal real
overlap exists, all-`m` Frobenius optimality of `(F, canonicalDual ℂ F)`, `2`-uniformity of
`(F, canonicalDual ℂ F)`, and equiangularity of `F` are equivalent. -/
theorem canonicalDual_mem_frobOptimal_tfae_of_isTight {N : ℕ} (hN : 0 < N)
    {A : ℝ} {F : Fin N → H} (hF : FiniteFrame.IsTight ℂ A F)
    (hex : ∃ p ∈ FrobOptimalDualPairs H N 1,
      ∃ c : ℝ, ∀ i j : Fin N, i ≠ j →
        (⟪p.2 j, p.2 i⟫_ℂ * ⟪p.1 i, p.1 j⟫_ℂ).re = c) :
    List.TFAE
      [ (∀ m : ℕ, 1 ≤ m → m ≤ N →
          (F, FiniteFrame.canonicalDual ℂ F) ∈ FrobOptimalDualPairs H N m),
        IsTwoUniform F (FiniteFrame.canonicalDual ℂ F),
        IsEquiangular F ] := by
  let G := FiniteFrame.canonicalDual ℂ F
  have hdual : IsDualPair F G := isDualPair_canonicalDual hF.isFrame
  have hle : finrank ℂ H ≤ N := finrank_le_card_of_isDualPair hdual
  have hconj : ∀ i j : Fin N, ⟪F j, F i⟫_ℂ * ⟪F i, F j⟫_ℂ = ((‖⟪F i, F j⟫_ℂ‖ ^ 2 : ℝ) : ℂ) :=
    fun i j ↦ by
      rw [(inner_conj_symm (F j) (F i)).symm, Complex.conj_mul', ← Complex.ofReal_pow]
  have hcross_eq : ∀ i j : Fin N,
      ⟪G j, F i⟫_ℂ * ⟪G i, F j⟫_ℂ = (((A⁻¹ ^ 2 * ‖⟪F i, F j⟫_ℂ‖ ^ 2 : ℝ) : ℝ) : ℂ) :=
    fun i j ↦ by
      dsimp only [G]
      rw [canonicalDual_eq_inv_smul_of_isTight hF i, canonicalDual_eq_inv_smul_of_isTight hF j,
        inner_smul_left, inner_smul_left, Complex.conj_inv, Complex.conj_ofReal]
      calc
        ((A : ℂ)⁻¹ * ⟪F j, F i⟫_ℂ) * ((A : ℂ)⁻¹ * ⟪F i, F j⟫_ℂ)
            = (A : ℂ)⁻¹ ^ 2 * (⟪F j, F i⟫_ℂ * ⟪F i, F j⟫_ℂ) := by ring
        _ = (A : ℂ)⁻¹ ^ 2 * ((‖⟪F i, F j⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by rw [hconj]
        _ = (((A⁻¹ ^ 2 * ‖⟪F i, F j⟫_ℂ‖ ^ 2 : ℝ) : ℝ) : ℂ) := by push_cast; ring
  have hre_eq : ∀ i j : Fin N,
      ⟪G j, G i⟫_ℂ * ⟪F i, F j⟫_ℂ = (((A⁻¹ ^ 2 * ‖⟪F i, F j⟫_ℂ‖ ^ 2 : ℝ) : ℝ) : ℂ) :=
    fun i j ↦ by
      dsimp only [G]
      rw [canonicalDual_eq_inv_smul_of_isTight hF i, canonicalDual_eq_inv_smul_of_isTight hF j,
        inner_smul_left, inner_smul_right, Complex.conj_inv, Complex.conj_ofReal]
      calc
        ((A : ℂ)⁻¹ * ((A : ℂ)⁻¹ * ⟪F j, F i⟫_ℂ)) * ⟪F i, F j⟫_ℂ
            = (A : ℂ)⁻¹ ^ 2 * (⟪F j, F i⟫_ℂ * ⟪F i, F j⟫_ℂ) := by ring
        _ = (A : ℂ)⁻¹ ^ 2 * ((‖⟪F i, F j⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by rw [hconj]
        _ = (((A⁻¹ ^ 2 * ‖⟪F i, F j⟫_ℂ‖ ^ 2 : ℝ) : ℝ) : ℂ) := by push_cast; ring
  tfae_have 1 → 2 := by
    intro h1
    have h1u := isOneUniform_of_mem_frobOptimalOne hN (h1 1 le_rfl hN)
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hN) with hN_eq | hN1
    · have : Subsingleton (Fin N) := by rw [← hN_eq]; infer_instance
      exact ⟨h1u, 0, fun i j hij ↦ False.elim (hij (Subsingleton.elim i j))⟩
    · have hopt2 : (F, G) ∈ FrobOptimalDualPairs H N 2 := h1 2 (by norm_num) hN1
      obtain ⟨_, hmem2⟩ := frobOptInf_eq_and_mem_iff_of_exists_const_re hle
        (by norm_num : 1 < 2) hN1 hex
      rw [hmem2] at hopt2
      obtain ⟨_, c, hc⟩ := hopt2
      refine ⟨h1u, (c : ℂ), fun i j hij ↦ ?_⟩
      rw [hcross_eq i j, ← hc i j hij, hre_eq i j, Complex.ofReal_re]
  tfae_have 2 → 3 := by
    intro h2
    have h1u := h2.isOneUniform
    have heq_norm : FiniteFrame.IsEqualNorm F := by
      rw [FiniteFrame.isEqualNorm_iff_norm_sq]
      have hsq_eq : ∀ i : Fin N, ‖F i‖ ^ 2 = A * (finrank ℂ H : ℝ) / N := fun i ↦ by
        have hi := h1u.inner_eq_div hN i
        rw [canonicalDual_eq_inv_smul_of_isTight hF i, inner_smul_left,
          Complex.conj_inv, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K,
          RCLike.ofReal_eq_complex_ofReal] at hi
        have hre := congrArg Complex.re hi
        rw [← Complex.ofReal_pow, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re,
          Complex.ofReal_re] at hre
        field_simp [hF.pos.ne'] at hre ⊢; linarith
      intro i j; rw [hsq_eq i, hsq_eq j]
    obtain ⟨c, hc⟩ := h2.2
    refine ⟨heq_norm, A * Real.sqrt ‖c‖, fun i j hij ↦ ?_⟩
    have hcij := hc i j hij; rw [hcross_eq i j] at hcij
    have hnorm_c : ‖c‖ = A⁻¹ ^ 2 * ‖⟪F i, F j⟫_ℂ‖ ^ 2 := by
      rw [← hcij, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hsq_inner : ‖⟪F i, F j⟫_ℂ‖ ^ 2 = (A * Real.sqrt ‖c‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (norm_nonneg c), hnorm_c]; field_simp [hF.pos.ne']
    exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hF.pos.le (Real.sqrt_nonneg _))).mp hsq_inner
  tfae_have 3 → 1 := by
    rintro ⟨heq_norm, d, hd⟩ m hm1 hmN
    have hopt1 := (canonicalDual_mem_frobOptimalOne_iff_isEqualNorm hN hF).mpr heq_norm
    rcases eq_or_lt_of_le hm1 with rfl | hm2
    · exact hopt1
    · obtain ⟨_, hmem⟩ := frobOptInf_eq_and_mem_iff_of_exists_const_re hle hm2 hmN hex
      rw [hmem]; refine ⟨hopt1, A⁻¹ ^ 2 * d ^ 2, fun i j hij ↦ ?_⟩
      rw [hre_eq i j, Complex.ofReal_re, hd i j hij]
  tfae_finish

end TightTFAE

section UnitaryInvariance

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

local instance instCompleteFrobThree : CompleteSpace H := FiniteDimensional.completeSpace ℂ H

/-- Unitary invariance of `frobMaxError`. -/
theorem frobMaxError_comp_unitary {N : ℕ} (U : unitary (H →L[ℂ] H))
    (F G : Fin N → H) (m : ℕ) :
    frobMaxError (fun i ↦ (U : H →L[ℂ] H) (F i)) (fun i ↦ (U : H →L[ℂ] H) (G i)) m =
      frobMaxError F G m := by
  simp only [frobMaxError_def]
  congr 1
  ext y
  simp only [Set.mem_image, Finset.mem_coe]
  refine exists_congr fun Λ ↦ and_congr_right fun _ ↦ ?_
  rw [erasureErrorOp_comp_unitary U F G Λ, frobeniusNorm_unitary_conj U (erasureErrorOp F G Λ)]

/-- Unitary invariance of `FrobOptimalDualPairs H N m` for all `m : ℕ`. -/
theorem mem_frobOptimalDualPairs_unitary_iff {N : ℕ}
    (U : unitary (H →L[ℂ] H)) (F G : Fin N → H) (m : ℕ) :
    (fun i ↦ (U : H →L[ℂ] H) (F i), fun i ↦ (U : H →L[ℂ] H) (G i)) ∈
        FrobOptimalDualPairs H N m ↔
      (F, G) ∈ FrobOptimalDualPairs H N m := by
  induction m with
  | zero =>
      rw [mem_frobOptimalDualPairs_zero, mem_frobOptimalDualPairs_zero]
      exact isDualPair_comp_unitary_iff U F G
  | succ k ih =>
      rw [mem_frobOptimalDualPairs_succ, mem_frobOptimalDualPairs_succ, ih,
        frobMaxError_comp_unitary U F G (k + 1)]

end UnitaryInvariance

end Papers.arxiv_2412_15709
