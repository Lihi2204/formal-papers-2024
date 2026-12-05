module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepak Gothwal, "More on the (uniform)
   Mazur intersection property", arXiv:2404.11970, https://arxiv.org/abs/2404.11970, DOI:
   https://doi.org/10.4064/sm231207-19-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.NormedSpace.MazurIntersection.Characterizations
public import PaperLib.Analysis.NormedSpace.MazurIntersection.Properties
public import PaperLib.Analysis.NormedSpace.MazurIntersection.Slices
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Papers.arxiv_2404_11970.PrimalDentingModulus

import TauCeti.Analysis.Normed.Module.Dual.Basic

/-!
# Dual Denting and Semidenting Moduli (`arXiv:2404.11970`, Section 3)

This module formalizes Section 3 (Modulus of w*-Semidenting Points) of Deepak Gothwal,
*More on the (Uniform) Mazur Intersection Property* (`arXiv:2404.11970`).

## Main declarations

* `Papers.arxiv_2404_11970.dualDentingModulusAtVec`,
  `Papers.arxiv_2404_11970.dualDentingModulusAt`,
  `Papers.arxiv_2404_11970.dualDentingModulus`,
  `Papers.arxiv_2404_11970.IsUniformlyWeakStarDenting`: dual denting moduli $s^*(f, x, t)$,
  $d^*(f, t)$, $d^*(t)$ and uniform weak-star denting.
* `Papers.arxiv_2404_11970.diam_weakStarUnitBallSlice_lt_of_dualDentingModulusAtVec_pos`,
  `Papers.arxiv_2404_11970.le_dualDentingModulusAtVec_of_diam_weakStarUnitBallSlice_lt`,
  `Papers.arxiv_2404_11970.isWeakStarDentingPoint_iff_forall_dualDentingModulusAt_pos`:
  dual slice-diameter estimates and weak-star denting point characterization.
* `Papers.arxiv_2404_11970.le_one_sub_of_diam_weakStarUnitBallSlice_lt'`,
  `Papers.arxiv_2404_11970.diam_weakStarUnitBallSlice_le_ratio'`,
  `Papers.arxiv_2404_11970.diam_weakStarUnitBallSlice_le_two_mul_of_nat`: Dantas–Hájek–Russo
  slice-diameter ratio bounds and natural-multiple widening.
* `Papers.arxiv_2404_11970.isUniformlyWeakStarDenting_tfae`: three-way TFAE characterizing
  uniform weak-star denting with repaired multiplicative depth condition `0 < δ ∧ δ < 1`.
* `Papers.arxiv_2404_11970.exists_delta_pos_diam_weakStarUnitBallSlice_lt_pi_fin_two`:
  compiling genuine-slice counterexample on `Fin 2 → ℝ` showing the unguarded `0 < δ` literal form
  of condition `(b)` (even with `0 < f x * (1 - δ) < 1`) holds despite failing MIP, additive `(a)`,
  and uniform weak-star denting.
* `Papers.arxiv_2404_11970.semidentingModulusAt`,
  `Papers.arxiv_2404_11970.semidentingModulus`,
  `Papers.arxiv_2404_11970.semidentingModulusAt_eq_sSup_dualDentingModulusAt`,
  `Papers.arxiv_2404_11970.isWeakStarSemidentingPoint_iff_forall_semidentingModulusAt_pos`,
  `Papers.arxiv_2404_11970.hasMazurIntersectionProperty_iff_forall_semidentingModulusAt_pos`,
  `Papers.arxiv_2404_11970.hasUniformMazurIntersectionProperty_iff_forall_semidentingModulus_pos`:
  semidenting moduli $d_0^*(f, t)$, $d_0^*(t)$ and characterizations of MIP and UMIP.

## Source correspondence

- `main.tex`, Section 3 (lines 304–314, 328–330):
  `dualDentingModulusAtVec`, `dualDentingModulusAt`, `dualDentingModulus`,
  `IsUniformlyWeakStarDenting`.
- `\label{lem7}` (lines 317–326): `diam_weakStarUnitBallSlice_lt_of_dualDentingModulusAtVec_pos`,
  `isWeakStarDentingPoint_iff_forall_dualDentingModulusAt_pos`.
- `\label{lem8}` (lines 334–339): `le_one_sub_of_diam_weakStarUnitBallSlice_lt'`,
  `diam_weakStarUnitBallSlice_le_ratio'`.
- `\label{cor2}` (lines 360–365): `diam_weakStarUnitBallSlice_le_two_mul_of_nat`.
- `\label{thm}` (lines 367–379): `isUniformlyWeakStarDenting_tfae`,
  `exists_delta_pos_diam_weakStarUnitBallSlice_lt_pi_fin_two`.
- Lines 424–431: `semidentingModulusAt`, `semidentingModulus`,
  `semidentingModulusAt_eq_sSup_dualDentingModulusAt`.
- `\label{thm4}` (lines 433–440):
  `isWeakStarSemidentingPoint_iff_forall_semidentingModulusAt_pos`,
  `hasMazurIntersectionProperty_iff_forall_semidentingModulusAt_pos`,
  `hasUniformMazurIntersectionProperty_iff_forall_semidentingModulus_pos`.
- Remark (lines 473–475): `dualDentingModulus_eq_sInf_of_dense`.

## Formalization Notes

- `main.tex:373-376` (`\label{thm}` (b)) omits `δ < 1` in `∃ δ > 0`. With `δ = 3` (`1 - δ = -2`),
  every `f` in `S((Fin 2 → ℝ)*)` admits a unit vector `x` in `S(Fin 2 → ℝ)` near a corner of the
  `ℓ_∞` square such that `f x * (1 - δ) ∈ (0, 1)` defines a genuine nonempty weak-star slice of
  diameter `< t` around an extreme point `±e_i*`, whereas `Fin 2 → ℝ` fails MIP, additive `(a)`,
  and uniform weak-star denting (`exists_delta_pos_diam_weakStarUnitBallSlice_lt_pi_fin_two`).
  Adding `δ < 1` repairs the three-way equivalence (`isUniformlyWeakStarDenting_tfae`).
-/

public section

noncomputable section

open Metric Set Bornology NormedSpace

namespace Papers.arxiv_2404_11970

/-! ### Definitions of Dual Denting and Semidenting Moduli -/

section Definitions

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The dual directional denting modulus `s*(f, x, t)`, defined as the infimum of `‖f + h‖ - 1`
over functionals `h : StrongDual ℝ E` vanishing at `x` with `t / 4 ≤ ‖h‖`. -/
def dualDentingModulusAtVec (f : StrongDual ℝ E) (x : E) (t : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ h : StrongDual ℝ E, h x = 0 ∧ t / 4 ≤ ‖h‖ ∧ r = ‖f + h‖ - 1}

/-- Definitional unfolding of `dualDentingModulusAtVec`. -/
theorem dualDentingModulusAtVec_def (f : StrongDual ℝ E) (x : E) (t : ℝ) :
    dualDentingModulusAtVec f x t =
      sInf {r : ℝ | ∃ h : StrongDual ℝ E, h x = 0 ∧ t / 4 ≤ ‖h‖ ∧ r = ‖f + h‖ - 1} := by
  rfl

/-- Negating the direction vector preserves `dualDentingModulusAtVec`. -/
@[simp]
theorem dualDentingModulusAtVec_neg (f : StrongDual ℝ E) (x : E) (t : ℝ) :
    dualDentingModulusAtVec f (-x) t = dualDentingModulusAtVec f x t := by
  simp only [dualDentingModulusAtVec_def, map_neg, neg_eq_zero]

/-- Identification of `dualDentingModulusAtVec f x t` with `primalDentingModulusAtVec` evaluated at
`f` and the canonical double-dual image of `x`. -/
theorem dualDentingModulusAtVec_eq_primal (f : StrongDual ℝ E) (x : E) (t : ℝ) :
    dualDentingModulusAtVec f x t =
      primalDentingModulusAtVec f (inclusionInDoubleDual ℝ E x) t := by
  rw [dualDentingModulusAtVec_def, primalDentingModulusAtVec_def]
  rfl

/-- The dual denting modulus `d*(f, t)` at `f : StrongDual ℝ E`, defined as the supremum of
`dualDentingModulusAtVec f x t` over unit vectors `‖x‖ = 1`. -/
def dualDentingModulusAt (f : StrongDual ℝ E) (t : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x : E, ‖x‖ = 1 ∧ r = dualDentingModulusAtVec f x t}

/-- Definitional unfolding of `dualDentingModulusAt`. -/
theorem dualDentingModulusAt_def (f : StrongDual ℝ E) (t : ℝ) :
    dualDentingModulusAt f t =
      sSup {r : ℝ | ∃ x : E, ‖x‖ = 1 ∧ r = dualDentingModulusAtVec f x t} := by
  rfl

/-- The pointwise semidenting modulus `d₀*(f, t)` at `f : StrongDual ℝ E`, defined as the
supremum of `dualDentingModulusAtVec g x t` over `‖x‖ = 1`, `‖g‖ = 1`, and `‖f - g‖ < t`. -/
def semidentingModulusAt (f : StrongDual ℝ E) (t : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x : E, ∃ g : StrongDual ℝ E,
    ‖x‖ = 1 ∧ ‖g‖ = 1 ∧ ‖f - g‖ < t ∧ r = dualDentingModulusAtVec g x t}

/-- Definitional unfolding of `semidentingModulusAt`. -/
theorem semidentingModulusAt_def (f : StrongDual ℝ E) (t : ℝ) :
    semidentingModulusAt f t =
      sSup {r : ℝ | ∃ x : E, ∃ g : StrongDual ℝ E,
        ‖x‖ = 1 ∧ ‖g‖ = 1 ∧ ‖f - g‖ < t ∧ r = dualDentingModulusAtVec g x t} := by
  rfl

end Definitions

section GlobalDefinitions

variable (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The global dual denting modulus `d*(t)` of `E` over unit functionals `‖f‖ = 1`. -/
def dualDentingModulus (t : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ f : StrongDual ℝ E, ‖f‖ = 1 ∧ r = dualDentingModulusAt f t}

/-- Definitional unfolding of `dualDentingModulus`. -/
theorem dualDentingModulus_def (t : ℝ) :
    dualDentingModulus E t =
      sInf {r : ℝ | ∃ f : StrongDual ℝ E, ‖f‖ = 1 ∧ r = dualDentingModulusAt f t} := by
  rfl

/-- The dual of `E` is **uniformly weak-star denting** if `0 < dualDentingModulus E t` on
`(0, 2)`. -/
def IsUniformlyWeakStarDenting : Prop :=
  ∀ t : ℝ, 0 < t → t < 2 → 0 < dualDentingModulus E t

/-- Definitional unfolding of `IsUniformlyWeakStarDenting`. -/
theorem isUniformlyWeakStarDenting_def :
    IsUniformlyWeakStarDenting E = (∀ t : ℝ, 0 < t → t < 2 → 0 < dualDentingModulus E t) := by
  rfl

/-- The global semidenting modulus `d₀*(t)` of `E` over unit functionals `‖f‖ = 1`. -/
def semidentingModulus (t : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ f : StrongDual ℝ E, ‖f‖ = 1 ∧ r = semidentingModulusAt f t}

/-- Definitional unfolding of `semidentingModulus`. -/
theorem semidentingModulus_def (t : ℝ) :
    semidentingModulus E t =
      sInf {r : ℝ | ∃ f : StrongDual ℝ E, ‖f‖ = 1 ∧ r = semidentingModulusAt f t} := by
  rfl

end GlobalDefinitions

/-! ### Boundedness, Subsingleton, Rank, and Monotonicity API -/

section Helpers

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

private lemma weakStarUnitBallSlice_eq_unitBallSlice (x : E) (α : ℝ) :
    weakStarUnitBallSlice E x α =
      unitBallSlice (StrongDual ℝ E) (inclusionInDoubleDual ℝ E x) α := by
  rw [weakStarUnitBallSlice_def, unitBallSlice_def]
  rfl

private lemma dualDentingModulusAtVec_bddBelow (f : StrongDual ℝ E) (x : E) (t : ℝ) :
    BddBelow {r : ℝ | ∃ h : StrongDual ℝ E, h x = 0 ∧ t / 4 ≤ ‖h‖ ∧ r = ‖f + h‖ - 1} :=
  ⟨-1, fun _ ⟨h, _, _, hr⟩ ↦ by rw [hr]; linarith [norm_nonneg (f + h)]⟩

private lemma neg_one_le_dualDentingModulusAtVec (f : StrongDual ℝ E) (x : E) (t : ℝ) :
    -1 ≤ dualDentingModulusAtVec f x t := by
  rw [dualDentingModulusAtVec_def]
  set S : Set ℝ := {r : ℝ | ∃ h : StrongDual ℝ E, h x = 0 ∧ t / 4 ≤ ‖h‖ ∧ r = ‖f + h‖ - 1}
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, Real.sInf_empty]; norm_num
  · exact le_csInf hS fun _ ⟨h, _, _, hr⟩ ↦ by rw [hr]; linarith [norm_nonneg (f + h)]

private lemma dualDentingModulusAtVec_le_max_norm (f : StrongDual ℝ E) (x : E) (t : ℝ) :
    dualDentingModulusAtVec f x t ≤ max (‖f‖ + max (t / 4) 0 - 1) 0 := by
  rw [dualDentingModulusAtVec_def]
  set S : Set ℝ := {r : ℝ | ∃ h : StrongDual ℝ E, h x = 0 ∧ t / 4 ≤ ‖h‖ ∧ r = ‖f + h‖ - 1}
  rcases S.eq_empty_or_nonempty with hS | ⟨_, h₀, hh₀x, hh₀n, rfl⟩
  · rw [hS, Real.sInf_empty]; exact le_max_right _ _
  · by_cases ht : t ≤ 0
    · refine (csInf_le (dualDentingModulusAtVec_bddBelow f x t)
        ⟨0, rfl, by rw [norm_zero]; linarith, rfl⟩).trans ?_
      rw [add_zero]
      exact (show ‖f‖ - 1 ≤ ‖f‖ + max (t / 4) 0 - 1 by linarith [le_max_right (t / 4) 0]).trans
        (le_max_left _ _)
    · push Not at ht
      have hh₀_pos : 0 < ‖h₀‖ := lt_of_lt_of_le (by positivity) hh₀n
      set h : StrongDual ℝ E := ((t / 4) / ‖h₀‖) • h₀
      have hhn : ‖h‖ = t / 4 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hh₀_pos.ne']
      refine (csInf_le (dualDentingModulusAtVec_bddBelow f x t)
        ⟨h, by simp [h, hh₀x], hhn.ge, rfl⟩).trans ?_
      exact (show ‖f + h‖ - 1 ≤ ‖f‖ + max (t / 4) 0 - 1 by
        linarith [norm_add_le f h, hhn, le_max_left (t / 4) 0]).trans (le_max_left _ _)

private lemma dualDentingModulusAt_bddAbove (f : StrongDual ℝ E) (t : ℝ) :
    BddAbove {r : ℝ | ∃ x : E, ‖x‖ = 1 ∧ r = dualDentingModulusAtVec f x t} :=
  ⟨max (‖f‖ + max (t / 4) 0 - 1) 0,
    fun _ ⟨x, _, hr⟩ ↦ hr ▸ dualDentingModulusAtVec_le_max_norm f x t⟩

private lemma semidentingModulusAt_bddAbove (f : StrongDual ℝ E) (t : ℝ) :
    BddAbove {r : ℝ | ∃ x : E, ∃ g : StrongDual ℝ E,
      ‖x‖ = 1 ∧ ‖g‖ = 1 ∧ ‖f - g‖ < t ∧ r = dualDentingModulusAtVec g x t} :=
  ⟨max (t / 4) 0, fun _ ⟨x, g, _, hg, _, hr⟩ ↦ hr ▸
    (dualDentingModulusAtVec_le_max_norm g x t).trans
      (max_le (by rw [hg]; linarith [le_max_right (t / 4) 0]) (by positivity))⟩

private lemma neg_one_le_sSup_of_bddAbove {S : Set ℝ} (hbdd : BddAbove S)
    (hS : ∀ r ∈ S, -1 ≤ r) : -1 ≤ sSup S := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨r, hr⟩
  · rw [Real.sSup_empty]; norm_num
  · exact (hS r hr).trans (le_csSup hbdd hr)

private lemma csInf_le_of_forall_ge (S : Set ℝ) {b x : ℝ} (hb : ∀ r ∈ S, b ≤ r) (hx : x ∈ S) :
    sInf S ≤ x := csInf_le ⟨b, hb⟩ hx

private lemma sSup_eq_zero_of_forall_zero (S : Set ℝ) (h : ∀ r ∈ S, r = 0) : sSup S = 0 :=
  le_antisymm (Real.sSup_le (fun r hr ↦ (h r hr).le) le_rfl)
    (Real.sSup_nonneg fun r hr ↦ (h r hr).ge)

private lemma sInf_eq_zero_of_forall_zero (S : Set ℝ) (h : ∀ r ∈ S, r = 0) : sInf S = 0 := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨r, hr⟩
  · exact Real.sInf_empty
  · exact le_antisymm ((csInf_le ⟨0, fun s hs ↦ (h s hs).ge⟩ hr).trans_eq (h r hr))
      (Real.sInf_nonneg fun s hs ↦ (h s hs).ge)

private lemma exists_norm_one_of_strongDual_norm_one {g : StrongDual ℝ E} (hg : ‖g‖ = 1) :
    ∃ x : E, ‖x‖ = 1 := by
  obtain ⟨v, hv⟩ := g.exists_mul_lt_of_lt_opNorm (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by rw [hg]; norm_num)
  have hv_pos : 0 < ‖v‖ := by
    by_contra! hv0
    have hgv := g.le_opNorm v
    rw [le_antisymm hv0 (norm_nonneg v), mul_zero] at hgv hv
    linarith [norm_nonneg (g v)]
  refine ⟨‖v‖⁻¹ • v, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']

private lemma dual_eq_zero_of_subsingleton [Subsingleton E] (f : StrongDual ℝ E) : f = 0 := by
  ext y; simp [Subsingleton.elim y 0]

/-- Upper bound `dualDentingModulusAtVec f x t ≤ t / 4` for `‖f‖ ≤ 1` and `0 ≤ t`. -/
theorem dualDentingModulusAtVec_le_div_four {f : StrongDual ℝ E} (hf : ‖f‖ ≤ 1) (x : E)
    {t : ℝ} (ht : 0 ≤ t) : dualDentingModulusAtVec f x t ≤ t / 4 := by
  rw [dualDentingModulusAtVec_eq_primal]
  exact primalDentingModulusAtVec_le_div_four hf (inclusionInDoubleDual ℝ E x) ht

/-- Upper bound `dualDentingModulusAt f t ≤ t / 4` for `‖f‖ ≤ 1` and `0 ≤ t`. -/
theorem dualDentingModulusAt_le_div_four {f : StrongDual ℝ E} (hf : ‖f‖ ≤ 1) {t : ℝ}
    (ht : 0 ≤ t) : dualDentingModulusAt f t ≤ t / 4 := by
  rw [dualDentingModulusAt_def]
  exact Real.sSup_le (fun _ ⟨x, _, hr⟩ ↦ hr ▸ dualDentingModulusAtVec_le_div_four hf x ht)
    (by positivity)

/-- Upper bound `dualDentingModulus E t ≤ t / 4` for `0 ≤ t`. -/
theorem dualDentingModulus_le_div_four {t : ℝ} (ht : 0 ≤ t) :
    dualDentingModulus E t ≤ t / 4 := by
  rw [dualDentingModulus_def]
  set S : Set ℝ := {r : ℝ | ∃ f : StrongDual ℝ E, ‖f‖ = 1 ∧ r = dualDentingModulusAt f t}
  rcases S.eq_empty_or_nonempty with hS | ⟨_, f₀, hf₀, rfl⟩
  · rw [hS, Real.sInf_empty]; positivity
  · refine (csInf_le_of_forall_ge S (fun _ ⟨f, _, hr⟩ ↦ hr ▸ dualDentingModulusAt_def f t ▸
      neg_one_le_sSup_of_bddAbove (dualDentingModulusAt_bddAbove f t)
        fun _ ⟨x, _, hrx⟩ ↦ hrx ▸ neg_one_le_dualDentingModulusAtVec f x t)
      ⟨f₀, hf₀, rfl⟩).trans (dualDentingModulusAt_le_div_four hf₀.le ht)

/-- Upper bound `semidentingModulusAt f t ≤ t / 4` for `0 ≤ t`. -/
theorem semidentingModulusAt_le_div_four (f : StrongDual ℝ E) {t : ℝ} (ht : 0 ≤ t) :
    semidentingModulusAt f t ≤ t / 4 := by
  rw [semidentingModulusAt_def]
  exact Real.sSup_le
    (fun _ ⟨x, _, _, hg, _, hr⟩ ↦ hr ▸ dualDentingModulusAtVec_le_div_four hg.le x ht)
    (by positivity)

/-- Upper bound `semidentingModulus E t ≤ t / 4` for `0 ≤ t`. -/
theorem semidentingModulus_le_div_four {t : ℝ} (ht : 0 ≤ t) :
    semidentingModulus E t ≤ t / 4 := by
  rw [semidentingModulus_def]
  set S : Set ℝ := {r : ℝ | ∃ f : StrongDual ℝ E, ‖f‖ = 1 ∧ r = semidentingModulusAt f t}
  rcases S.eq_empty_or_nonempty with hS | ⟨_, f₀, hf₀, rfl⟩
  · rw [hS, Real.sInf_empty]; positivity
  · refine (csInf_le_of_forall_ge S (fun _ ⟨f, _, hr⟩ ↦ hr ▸ semidentingModulusAt_def f t ▸
      neg_one_le_sSup_of_bddAbove (semidentingModulusAt_bddAbove f t)
        fun _ ⟨x, g, _, _, _, hrg⟩ ↦ hrg ▸ neg_one_le_dualDentingModulusAtVec g x t)
      ⟨f₀, hf₀, rfl⟩).trans (semidentingModulusAt_le_div_four f₀ ht)

/-- `semidentingModulusAt f t` equals the supremum of `dualDentingModulusAt g t` over unit
functionals `g ∈ S(E*)` satisfying `‖f - g‖ < t`. -/
theorem semidentingModulusAt_eq_sSup_dualDentingModulusAt (f : StrongDual ℝ E) (t : ℝ) :
    semidentingModulusAt f t =
      sSup {r : ℝ | ∃ g : StrongDual ℝ E, ‖g‖ = 1 ∧ ‖f - g‖ < t ∧
        r = dualDentingModulusAt g t} := by
  rw [semidentingModulusAt_def]
  set G : Set (StrongDual ℝ E) := {g | ‖g‖ = 1 ∧ ‖f - g‖ < t}
  rcases G.eq_empty_or_nonempty with hG | ⟨g₀, hg₀, hfg₀⟩
  · have hA : sSup {r : ℝ | ∃ x : E, ∃ g : StrongDual ℝ E,
        ‖x‖ = 1 ∧ ‖g‖ = 1 ∧ ‖f - g‖ < t ∧ r = dualDentingModulusAtVec g x t} = 0 :=
      sSup_eq_zero_of_forall_zero _ fun _ ⟨_, g, _, hg, hfg, _⟩ ↦
        False.elim (Set.eq_empty_iff_forall_notMem.mp hG g ⟨hg, hfg⟩)
    have hB : sSup {r : ℝ | ∃ g : StrongDual ℝ E,
        ‖g‖ = 1 ∧ ‖f - g‖ < t ∧ r = dualDentingModulusAt g t} = 0 :=
      sSup_eq_zero_of_forall_zero _ fun _ ⟨g, hg, hfg, _⟩ ↦
        False.elim (Set.eq_empty_iff_forall_notMem.mp hG g ⟨hg, hfg⟩)
    rw [hA, hB]
  · obtain ⟨x₀, hx₀⟩ := exists_norm_one_of_strongDual_norm_one hg₀
    have hB_bdd : BddAbove {r : ℝ | ∃ g : StrongDual ℝ E,
        ‖g‖ = 1 ∧ ‖f - g‖ < t ∧ r = dualDentingModulusAt g t} :=
      ⟨max (t / 4) 0, fun _ ⟨g, hg, _, hr⟩ ↦ hr ▸ by
        rw [dualDentingModulusAt_def]
        exact Real.sSup_le (fun _ ⟨x, _, hrx⟩ ↦ hrx ▸ by
          by_cases ht0 : 0 ≤ t
          · exact (dualDentingModulusAtVec_le_div_four hg.le x ht0).trans (le_max_left _ _)
          · exact (dualDentingModulusAtVec_le_max_norm g x t).trans
              (max_le (by rw [hg]; linarith [le_max_right (t / 4) 0]) (le_max_right _ _)))
          (le_max_right _ _)⟩
    refine le_antisymm
      (csSup_le ⟨_, x₀, g₀, hx₀, hg₀, hfg₀, rfl⟩ fun _ ⟨x, g, hx, hg, hfg, hr⟩ ↦ hr ▸
        (le_csSup (dualDentingModulusAt_bddAbove g t) ⟨x, hx, rfl⟩).trans
          (dualDentingModulusAt_def g t ▸ le_csSup hB_bdd ⟨g, hg, hfg, rfl⟩))
      (csSup_le ⟨_, g₀, hg₀, hfg₀, rfl⟩ fun _ ⟨g, hg, hfg, hr⟩ ↦ hr ▸ by
        rw [dualDentingModulusAt_def]
        exact csSup_le ⟨_, x₀, hx₀, rfl⟩ fun _ ⟨x, hx, hrx⟩ ↦
          hrx ▸ le_csSup (semidentingModulusAt_bddAbove f t) ⟨x, g, hx, hg, hfg, rfl⟩)

/-- On a subsingleton space, `dualDentingModulusAtVec f x t = 0` for `0 < t`. -/
theorem dualDentingModulusAtVec_of_subsingleton [Subsingleton E] (f : StrongDual ℝ E) (x : E)
    {t : ℝ} (ht : 0 < t) : dualDentingModulusAtVec f x t = 0 := by
  rw [dualDentingModulusAtVec_def]
  exact sInf_eq_zero_of_forall_zero _ fun _ ⟨h, _, hh, _⟩ ↦ by
    rw [dual_eq_zero_of_subsingleton h, norm_zero] at hh; linarith

@[simp]
theorem dualDentingModulusAt_of_subsingleton [Subsingleton E] (f : StrongDual ℝ E) (t : ℝ) :
    dualDentingModulusAt f t = 0 := by
  rw [dualDentingModulusAt_def]
  exact sSup_eq_zero_of_forall_zero _ fun _ ⟨x, hx, _⟩ ↦ by simp [Subsingleton.elim x 0] at hx

@[simp]
theorem dualDentingModulus_of_subsingleton [Subsingleton E] (t : ℝ) :
    dualDentingModulus E t = 0 := by
  rw [dualDentingModulus_def]
  exact sInf_eq_zero_of_forall_zero _ fun _ ⟨f, hf, _⟩ ↦ by
    simp [dual_eq_zero_of_subsingleton f] at hf

@[simp]
theorem semidentingModulusAt_of_subsingleton [Subsingleton E] (f : StrongDual ℝ E) (t : ℝ) :
    semidentingModulusAt f t = 0 := by
  rw [semidentingModulusAt_def]
  exact sSup_eq_zero_of_forall_zero _ fun _ ⟨x, _, hx, _⟩ ↦ by simp [Subsingleton.elim x 0] at hx

@[simp]
theorem semidentingModulus_of_subsingleton [Subsingleton E] (t : ℝ) :
    semidentingModulus E t = 0 := by
  rw [semidentingModulus_def]
  exact sInf_eq_zero_of_forall_zero _ fun _ ⟨f, hf, _⟩ ↦ by
    simp [dual_eq_zero_of_subsingleton f] at hf

@[simp]
theorem not_isUniformlyWeakStarDenting_of_subsingleton [Subsingleton E] :
    ¬ IsUniformlyWeakStarDenting E :=
  fun h ↦ by simpa [isUniformlyWeakStarDenting_def] using h 1 zero_lt_one one_lt_two

end Helpers

section NormedBoundsAndRank

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma exists_norm_eq_one_lt_of_lt_one {f : StrongDual ℝ E} (hf : ‖f‖ = 1) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) : ∃ x : E, ‖x‖ = 1 ∧ α < f x := by
  obtain ⟨v, hv⟩ := f.exists_mul_norm_lt_re_apply hα0 (hf ▸ hα1)
  simp only [RCLike.re_to_real] at hv
  have hvne : v ≠ 0 := by rintro rfl; simp only [norm_zero, mul_zero, map_zero] at hv; linarith
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hvne
  refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvpos.le), inv_mul_cancel₀ hvpos.ne']
  · rw [map_smul, smul_eq_mul, inv_mul_eq_div, lt_div_iff₀ hvpos]; linarith

private lemma exists_strongDual_norm_eq_one [Nontrivial E] : ∃ f : StrongDual ℝ E, ‖f‖ = 1 := by
  obtain ⟨x, hx⟩ := exists_norm_eq E zero_le_one
  obtain ⟨f, hf⟩ := unitSupportSet_nonempty hx
  exact ⟨f, (mem_unitSupportSet_iff.mp hf).1⟩

private lemma nontrivial_of_two_le_rank {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hrank : 2 ≤ Module.rank ℝ F) : Nontrivial F := by
  rw [nontrivial_iff_exists_ne 0]
  by_contra! hsub
  have hss : Subsingleton F := ⟨fun a b ↦ by rw [hsub a, hsub b]⟩
  have hrank0 : Module.rank ℝ F = 0 := by let _ := hss; exact rank_subsingleton' ℝ F
  rw [hrank0] at hrank; norm_num at hrank

private lemma two_le_rank_of_ne_zero_notMem_span {F : Type*} [AddCommGroup F] [Module ℝ F]
    {u v : F} (hu : u ≠ 0) (hv : v ∉ Submodule.span ℝ {u}) : 2 ≤ Module.rank ℝ F := by
  have hli : LinearIndependent ℝ ![u, v] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero] at hc
    have hc1 : c 1 = 0 := by
      by_contra hc1_ne
      refine hv (Submodule.mem_span_singleton.mpr ⟨-(c 1)⁻¹ * c 0, ?_⟩)
      calc (-(c 1)⁻¹ * c 0) • u = -(c 1)⁻¹ • (c 0 • u + c 1 • v) + v := by
            rw [smul_add, smul_smul, smul_smul, neg_mul, neg_mul, inv_mul_cancel₀ hc1_ne,
              neg_one_smul]; abel
        _ = v := by rw [hc, smul_zero, zero_add]
    rw [hc1, zero_smul, add_zero] at hc
    have hc0 : c 0 = 0 := (smul_eq_zero.mp hc).resolve_right hu
    fin_cases i <;> assumption
  simpa using hli.cardinal_lift_le_rank

private lemma exists_norm_one_ker_eq_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hrank : 2 ≤ Module.rank ℝ F) (f : StrongDual ℝ F) : ∃ y : F, ‖y‖ = 1 ∧ f y = 0 := by
  have : Nontrivial F := nontrivial_of_two_le_rank hrank
  by_cases hf0 : f = 0
  · obtain ⟨y, hy⟩ := exists_norm_eq F zero_le_one
    exact ⟨y, hy, by simp [hf0]⟩
  · obtain ⟨u, hfu⟩ := ContinuousLinearMap.exists_ne_zero hf0
    have hu_ne : u ≠ 0 := fun h ↦ hfu (by simp [h])
    have hnot_top : ∃ w : F, w ∉ Submodule.span ℝ {u} := by
      by_contra! hall
      have hle1 : Module.rank ℝ F ≤ 1 :=
        (rank_top ℝ F).symm.trans_le <| (Submodule.rank_mono fun w _ ↦ hall w).trans <|
          (rank_span_le ({u} : Set F)).trans_eq (by simp)
      have h21 : (2 : Cardinal) ≤ 1 := hrank.trans hle1
      norm_num at h21
    obtain ⟨w, hw⟩ := hnot_top
    set z : F := w - (f w / f u) • u
    have hfz : f z = 0 := by
      simp only [z, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hfu, sub_self]
    have hzne : z ≠ 0 := fun hz ↦ hw <| Submodule.mem_span_singleton.mpr
      ⟨f w / f u, (sub_eq_zero.mp hz).symm⟩
    have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hzne
    refine ⟨‖z‖⁻¹ • z, ?_, by rw [map_smul, smul_eq_mul, hfz, mul_zero]⟩
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hzpos.le), inv_mul_cancel₀ hzpos.ne']

/-- For a unit functional `f : StrongDual ℝ E`, `dualDentingModulusAt f t` is nonnegative. -/
theorem dualDentingModulusAt_nonneg {f : StrongDual ℝ E} (hf : ‖f‖ = 1) (t : ℝ) :
    0 ≤ dualDentingModulusAt f t := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set ε₁ : ℝ := min ε (1 / 2)
  have hε₁_pos : 0 < ε₁ := lt_min hε (by norm_num)
  have hε₁_le : ε₁ ≤ ε := min_le_left _ _
  have hε₁_half : ε₁ ≤ 1 / 2 := min_le_right _ _
  obtain ⟨x, hx1, hfx⟩ :=
    exists_norm_eq_one_lt_of_lt_one hf (by linarith) (by linarith : 1 - ε₁ < 1)
  have hvec : -ε ≤ dualDentingModulusAtVec f x t := by
    rw [dualDentingModulusAtVec_def]
    set S : Set ℝ := {r : ℝ | ∃ h : StrongDual ℝ E, h x = 0 ∧ t / 4 ≤ ‖h‖ ∧ r = ‖f + h‖ - 1}
    rcases S.eq_empty_or_nonempty with hS | hS
    · rw [hS, Real.sInf_empty]; linarith
    · refine le_csInf hS fun _ ⟨h, hhx, _, hr⟩ ↦ ?_
      have hnorm : f x ≤ ‖f + h‖ :=
        (by simp [hhx] : f x = (f + h) x).trans_le <|
          (le_abs_self _).trans (((f + h).le_opNorm x).trans_eq (by rw [hx1, mul_one]))
      linarith
  rw [dualDentingModulusAt_def]
  have hsup : dualDentingModulusAtVec f x t ≤
      sSup {r : ℝ | ∃ x : E, ‖x‖ = 1 ∧ r = dualDentingModulusAtVec f x t} :=
    le_csSup (dualDentingModulusAt_bddAbove f t) ⟨x, hx1, rfl⟩
  linarith

/-- The global dual denting modulus `dualDentingModulus E t` is nonnegative. -/
theorem dualDentingModulus_nonneg (t : ℝ) : 0 ≤ dualDentingModulus E t := by
  rw [dualDentingModulus_def]
  exact Real.sInf_nonneg fun _ ⟨_, hf, hr⟩ ↦ hr ▸ dualDentingModulusAt_nonneg hf t

/-- The pointwise semidenting modulus `semidentingModulusAt f t` is nonnegative. -/
theorem semidentingModulusAt_nonneg (f : StrongDual ℝ E) (t : ℝ) :
    0 ≤ semidentingModulusAt f t := by
  rw [semidentingModulusAt_eq_sSup_dualDentingModulusAt]
  exact Real.sSup_nonneg fun _ ⟨_, hg, _, hr⟩ ↦ hr ▸ dualDentingModulusAt_nonneg hg t

/-- The global semidenting modulus `semidentingModulus E t` is nonnegative. -/
theorem semidentingModulus_nonneg (t : ℝ) : 0 ≤ semidentingModulus E t := by
  rw [semidentingModulus_def]
  exact Real.sInf_nonneg fun _ ⟨f, _, hr⟩ ↦ hr ▸ semidentingModulusAt_nonneg f t

private lemma dualDentingModulusAtVec_eq_zero_of_not_two_le_rank (hnot : ¬ 2 ≤ Module.rank ℝ E)
    (f : StrongDual ℝ E) {x : E} (hx : ‖x‖ = 1) {t : ℝ} (ht : 0 < t) :
    dualDentingModulusAtVec f x t = 0 := by
  have hx_ne : x ≠ 0 := by rintro rfl; simp at hx
  rw [dualDentingModulusAtVec_def]
  refine sInf_eq_zero_of_forall_zero _ fun _ ⟨h, hhx, hhn, _⟩ ↦ False.elim ?_
  obtain ⟨v, hhv⟩ := ContinuousLinearMap.exists_ne_zero
    (by rintro rfl; rw [norm_zero] at hhn; linarith : h ≠ 0)
  have hv_not : v ∉ Submodule.span ℝ {x} := fun hv_mem ↦ by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv_mem
    rw [map_smul, smul_eq_mul, hhx, mul_zero] at hhv; exact hhv rfl
  exact hnot (two_le_rank_of_ne_zero_notMem_span hx_ne hv_not)

/-- When `Module.rank ℝ E ≤ 1`, `dualDentingModulusAtVec f x t = 0` for `‖x‖ = 1` and `0 < t`. -/
theorem dualDentingModulusAtVec_eq_zero_of_rank_le_one (hrank : Module.rank ℝ E ≤ 1)
    (f : StrongDual ℝ E) {x : E} (hx : ‖x‖ = 1) {t : ℝ} (ht : 0 < t) :
    dualDentingModulusAtVec f x t = 0 :=
  dualDentingModulusAtVec_eq_zero_of_not_two_le_rank
    (fun h ↦ by have := h.trans hrank; norm_num at this) f hx ht

/-- When `Module.rank ℝ E ≤ 1`, `dualDentingModulusAt f t = 0` for `0 < t`. -/
theorem dualDentingModulusAt_eq_zero_of_rank_le_one (hrank : Module.rank ℝ E ≤ 1)
    (f : StrongDual ℝ E) {t : ℝ} (ht : 0 < t) : dualDentingModulusAt f t = 0 := by
  rw [dualDentingModulusAt_def]
  exact sSup_eq_zero_of_forall_zero _ fun _ ⟨_, hx, hr⟩ ↦
    hr.trans (dualDentingModulusAtVec_eq_zero_of_rank_le_one hrank f hx ht)

/-- When `Module.rank ℝ E ≤ 1`, `dualDentingModulus E t = 0` for `0 < t`. -/
theorem dualDentingModulus_eq_zero_of_rank_le_one (hrank : Module.rank ℝ E ≤ 1) {t : ℝ}
    (ht : 0 < t) : dualDentingModulus E t = 0 := by
  rw [dualDentingModulus_def]
  exact sInf_eq_zero_of_forall_zero _ fun _ ⟨f, _, hr⟩ ↦
    hr.trans (dualDentingModulusAt_eq_zero_of_rank_le_one hrank f ht)

/-- When `Module.rank ℝ E ≤ 1`, `semidentingModulusAt f t = 0` for `0 < t`. -/
theorem semidentingModulusAt_eq_zero_of_rank_le_one (hrank : Module.rank ℝ E ≤ 1)
    (f : StrongDual ℝ E) {t : ℝ} (ht : 0 < t) : semidentingModulusAt f t = 0 := by
  rw [semidentingModulusAt_eq_sSup_dualDentingModulusAt]
  exact sSup_eq_zero_of_forall_zero _ fun _ ⟨g, _, _, hr⟩ ↦
    hr.trans (dualDentingModulusAt_eq_zero_of_rank_le_one hrank g ht)

/-- When `Module.rank ℝ E ≤ 1`, `semidentingModulus E t = 0` for `0 < t`. -/
theorem semidentingModulus_eq_zero_of_rank_le_one (hrank : Module.rank ℝ E ≤ 1) {t : ℝ}
    (ht : 0 < t) : semidentingModulus E t = 0 := by
  rw [semidentingModulus_def]
  exact sInf_eq_zero_of_forall_zero _ fun _ ⟨f, _, hr⟩ ↦
    hr.trans (semidentingModulusAt_eq_zero_of_rank_le_one hrank f ht)

/-- If `¬ 2 ≤ Module.rank ℝ E`, then `dualDentingModulus E t = 0` for `0 < t`. -/
theorem dualDentingModulus_eq_zero_of_not_two_le_rank (hnot : ¬ 2 ≤ Module.rank ℝ E)
    {t : ℝ} (ht : 0 < t) : dualDentingModulus E t = 0 := by
  rw [dualDentingModulus_def]
  refine sInf_eq_zero_of_forall_zero _ fun _ ⟨f, _, hr⟩ ↦ hr.trans ?_
  rw [dualDentingModulusAt_def]
  exact sSup_eq_zero_of_forall_zero _ fun _ ⟨_, hx, hrx⟩ ↦
    hrx.trans (dualDentingModulusAtVec_eq_zero_of_not_two_le_rank hnot f hx ht)

/-- If the continuous dual of `E` is uniformly weak-star denting, then `2 ≤ Module.rank ℝ E`. -/
theorem two_le_rank_of_isUniformlyWeakStarDenting (h : IsUniformlyWeakStarDenting E) :
    2 ≤ Module.rank ℝ E := by
  by_contra hnot
  rw [isUniformlyWeakStarDenting_def] at h
  exact lt_irrefl 0 (dualDentingModulus_eq_zero_of_not_two_le_rank hnot zero_lt_one ▸
    h 1 zero_lt_one one_lt_two)

/-- If `2 ≤ Module.rank ℝ E`, then `2 ≤ Module.rank ℝ (StrongDual ℝ E)`. -/
theorem two_le_rank_strongDual_of_two_le_rank (hrank : 2 ≤ Module.rank ℝ E) :
    2 ≤ Module.rank ℝ (StrongDual ℝ E) := by
  have : Nontrivial E := nontrivial_of_two_le_rank hrank
  obtain ⟨u, hu⟩ := exists_norm_eq E zero_le_one
  obtain ⟨f₀, hf₀⟩ := unitSupportSet_nonempty hu
  rw [mem_unitSupportSet_iff] at hf₀
  obtain ⟨v, hv, hf₀v⟩ := exists_norm_one_ker_eq_zero hrank f₀
  obtain ⟨f₁, hf₁⟩ := unitSupportSet_nonempty hv
  rw [mem_unitSupportSet_iff] at hf₁
  have hf₀_ne : f₀ ≠ 0 := by intro h0; simp [h0] at hf₀
  have hf₁_not_span : f₁ ∉ Submodule.span ℝ {f₀} := fun hmem ↦ by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have hev := congrArg (fun g : StrongDual ℝ E ↦ g v) hc
    simp only [smul_apply, smul_eq_mul, hf₀v, mul_zero, hf₁.2] at hev
    norm_num at hev
  exact two_le_rank_of_ne_zero_notMem_span hf₀_ne hf₁_not_span

/-- Monotonicity of `dualDentingModulusAtVec f x` when `2 ≤ Module.rank ℝ E`. -/
theorem dualDentingModulusAtVec_mono (hrank : 2 ≤ Module.rank ℝ E) (f : StrongDual ℝ E) (x : E) :
    Monotone (dualDentingModulusAtVec f x) := by
  intro t₁ t₂ ht
  rw [dualDentingModulusAtVec_eq_primal, dualDentingModulusAtVec_eq_primal]
  exact primalDentingModulusAtVec_mono (two_le_rank_strongDual_of_two_le_rank hrank) f
    (inclusionInDoubleDual ℝ E x) ht

/-- Monotonicity of `dualDentingModulusAt f` when `2 ≤ Module.rank ℝ E`. -/
theorem dualDentingModulusAt_mono (hrank : 2 ≤ Module.rank ℝ E) (f : StrongDual ℝ E) :
    Monotone (dualDentingModulusAt f) := by
  have : Nontrivial E := nontrivial_of_two_le_rank hrank
  obtain ⟨x₀, hx₀⟩ := exists_norm_eq E zero_le_one
  intro t₁ t₂ ht
  rw [dualDentingModulusAt_def, dualDentingModulusAt_def]
  exact csSup_le ⟨_, x₀, hx₀, rfl⟩ fun _ ⟨x, hx, hr⟩ ↦ hr ▸
    (dualDentingModulusAtVec_mono hrank f x ht).trans
      (le_csSup (dualDentingModulusAt_bddAbove f t₂) ⟨x, hx, rfl⟩)

/-- Monotonicity of `dualDentingModulus E` when `2 ≤ Module.rank ℝ E`. -/
theorem dualDentingModulus_mono (hrank : 2 ≤ Module.rank ℝ E) :
    Monotone (dualDentingModulus E) := by
  have : Nontrivial E := nontrivial_of_two_le_rank hrank
  obtain ⟨f₀, hf₀⟩ := exists_strongDual_norm_eq_one (E := E)
  intro t₁ t₂ ht
  rw [dualDentingModulus_def, dualDentingModulus_def]
  refine le_csInf ⟨_, f₀, hf₀, rfl⟩ ?_
  rintro _ ⟨f, hf, rfl⟩
  exact (csInf_le_of_forall_ge
    {r : ℝ | ∃ g : StrongDual ℝ E, ‖g‖ = 1 ∧ r = dualDentingModulusAt g t₁}
    (fun _ ⟨_, hg, hrg⟩ ↦ hrg ▸ dualDentingModulusAt_nonneg hg t₁) ⟨f, hf, rfl⟩).trans
    (dualDentingModulusAt_mono hrank f ht)

/-- Monotonicity of `semidentingModulusAt f` when `2 ≤ Module.rank ℝ E`. -/
theorem semidentingModulusAt_mono (hrank : 2 ≤ Module.rank ℝ E) (f : StrongDual ℝ E) :
    Monotone (semidentingModulusAt f) := by
  intro t₁ t₂ ht
  rw [semidentingModulusAt_eq_sSup_dualDentingModulusAt,
    semidentingModulusAt_eq_sSup_dualDentingModulusAt]
  set S₁ : Set ℝ :=
    {r : ℝ | ∃ g : StrongDual ℝ E, ‖g‖ = 1 ∧ ‖f - g‖ < t₁ ∧ r = dualDentingModulusAt g t₁}
  rcases S₁.eq_empty_or_nonempty with hS₁ | hS₁
  · rw [hS₁, Real.sSup_empty]
    exact Real.sSup_nonneg fun _ ⟨_, hg, _, hr⟩ ↦ hr ▸ dualDentingModulusAt_nonneg hg t₂
  · have hbdd₂ : BddAbove {r : ℝ | ∃ g : StrongDual ℝ E,
        ‖g‖ = 1 ∧ ‖f - g‖ < t₂ ∧ r = dualDentingModulusAt g t₂} :=
      ⟨max (t₂ / 4) 0, fun _ ⟨g, hg, _, hr⟩ ↦ hr ▸ by
        rw [dualDentingModulusAt_def]
        exact Real.sSup_le (fun _ ⟨x, _, hrx⟩ ↦ hrx ▸ by
          by_cases ht2 : 0 ≤ t₂
          · exact (dualDentingModulusAtVec_le_div_four hg.le x ht2).trans (le_max_left _ _)
          · exact (dualDentingModulusAtVec_le_max_norm g x t₂).trans
              (max_le (by rw [hg]; linarith [le_max_right (t₂ / 4) 0]) (le_max_right _ _)))
          (le_max_right _ _)⟩
    exact csSup_le hS₁ fun _ ⟨g, hg, hfg, hr⟩ ↦ hr ▸
      (dualDentingModulusAt_mono hrank g ht).trans (le_csSup hbdd₂ ⟨g, hg, hfg.trans_le ht, rfl⟩)

/-- Monotonicity of `semidentingModulus E` when `2 ≤ Module.rank ℝ E`. -/
theorem semidentingModulus_mono (hrank : 2 ≤ Module.rank ℝ E) :
    Monotone (semidentingModulus E) := by
  have : Nontrivial E := nontrivial_of_two_le_rank hrank
  obtain ⟨f₀, hf₀⟩ := exists_strongDual_norm_eq_one (E := E)
  intro t₁ t₂ ht
  rw [semidentingModulus_def, semidentingModulus_def]
  refine le_csInf ⟨_, f₀, hf₀, rfl⟩ ?_
  rintro _ ⟨f, hf, rfl⟩
  exact (csInf_le_of_forall_ge
    {r : ℝ | ∃ g : StrongDual ℝ E, ‖g‖ = 1 ∧ r = semidentingModulusAt g t₁}
    (fun _ ⟨g, _, hrg⟩ ↦ hrg ▸ semidentingModulusAt_nonneg g t₁) ⟨f, hf, rfl⟩).trans
    (semidentingModulusAt_mono hrank f ht)

private lemma dualDentingModulusAt_le_add_norm_sub (f g : StrongDual ℝ E) (t : ℝ) :
    dualDentingModulusAt g t ≤ dualDentingModulusAt f t + ‖g - f‖ := by
  have hvec : ∀ x : E,
      dualDentingModulusAtVec g x t ≤ dualDentingModulusAtVec f x t + ‖g - f‖ := fun x ↦ by
    rw [dualDentingModulusAtVec_def, dualDentingModulusAtVec_def]
    set Sx : Set ℝ := {r : ℝ | ∃ h : StrongDual ℝ E, h x = 0 ∧ t / 4 ≤ ‖h‖ ∧ r = ‖f + h‖ - 1}
    set Sz : Set ℝ := {r : ℝ | ∃ h : StrongDual ℝ E, h x = 0 ∧ t / 4 ≤ ‖h‖ ∧ r = ‖g + h‖ - 1}
    rcases Sx.eq_empty_or_nonempty with hSx | hSx
    · rw [hSx, sInf_eq_zero_of_forall_zero Sz fun _ ⟨h, hhx, hhn, _⟩ ↦
        False.elim (Set.eq_empty_iff_forall_notMem.mp hSx (‖f + h‖ - 1) ⟨h, hhx, hhn, rfl⟩),
        Real.sInf_empty]; positivity
    · rw [← sub_le_iff_le_add]
      refine le_csInf hSx fun _ ⟨h, hhx, hhn, hr⟩ ↦ hr ▸ ?_
      have hg_le := csInf_le (dualDentingModulusAtVec_bddBelow g x t) ⟨h, hhx, hhn, rfl⟩
      have htri : ‖g + h‖ ≤ ‖f + h‖ + ‖g - f‖ := by
        simpa [show (f + h) + (g - f) = g + h by abel] using norm_add_le (f + h) (g - f)
      linarith
  rw [dualDentingModulusAt_def, dualDentingModulusAt_def]
  set Xg : Set ℝ := {r : ℝ | ∃ x : E, ‖x‖ = 1 ∧ r = dualDentingModulusAtVec g x t}
  rcases Xg.eq_empty_or_nonempty with hXg | hXg
  · have hXf0 : sSup {r : ℝ | ∃ x : E,
        ‖x‖ = 1 ∧ r = dualDentingModulusAtVec f x t} = 0 :=
      sSup_eq_zero_of_forall_zero _ fun _ ⟨x, hx, _⟩ ↦
        False.elim (Set.eq_empty_iff_forall_notMem.mp hXg _ ⟨x, hx, rfl⟩)
    rw [hXg, hXf0, Real.sSup_empty]
    positivity
  · exact csSup_le hXg fun _ ⟨x, hx, hr⟩ ↦ hr ▸ (hvec x).trans
      (add_le_add_left (le_csSup (dualDentingModulusAt_bddAbove f t) ⟨x, hx, rfl⟩) _)

/-- For any subset `D` dense in the dual unit sphere `{f : StrongDual ℝ E | ‖f‖ = 1}`,
`dualDentingModulus E t` equals the infimum of `dualDentingModulusAt f t` over `f ∈ D`. -/
theorem dualDentingModulus_eq_sInf_of_dense {D : Set (StrongDual ℝ E)}
    (hD : ∀ f ∈ D, ‖f‖ = 1)
    (hdense : {f : StrongDual ℝ E | ‖f‖ = 1} ⊆ closure D) (t : ℝ) :
    dualDentingModulus E t = sInf {r : ℝ | ∃ f ∈ D, r = dualDentingModulusAt f t} := by
  rw [dualDentingModulus_def]
  set S : Set (StrongDual ℝ E) := {f | ‖f‖ = 1}
  rcases S.eq_empty_or_nonempty with hS | ⟨f₀, hf₀⟩
  · have hDeq : D = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun f hf ↦
      Set.eq_empty_iff_forall_notMem.mp hS f (hD f hf)
    have hL : sInf {r : ℝ | ∃ f : StrongDual ℝ E, ‖f‖ = 1 ∧ r = dualDentingModulusAt f t} = 0 :=
      sInf_eq_zero_of_forall_zero _ fun _ ⟨f, hf, _⟩ ↦
        False.elim (Set.eq_empty_iff_forall_notMem.mp hS f hf)
    rw [hL, hDeq]
    simp
  · obtain ⟨g₀, hg₀D, -⟩ := Metric.mem_closure_iff.mp (hdense hf₀) 1 zero_lt_one
    refine le_antisymm
      (le_csInf ⟨_, g₀, hg₀D, rfl⟩ fun _ ⟨g, hgD, hr⟩ ↦ hr ▸
        csInf_le_of_forall_ge {r : ℝ | ∃ f : StrongDual ℝ E, ‖f‖ = 1 ∧ r = dualDentingModulusAt f t}
          (fun _ ⟨_, hf, hrf⟩ ↦ hrf ▸ dualDentingModulusAt_nonneg hf t) ⟨g, hD g hgD, rfl⟩)
      (le_csInf ⟨_, f₀, hf₀, rfl⟩ fun _ ⟨f, hf, hr⟩ ↦ hr ▸
        le_of_forall_pos_le_add fun ε hε ↦ ?_)
    obtain ⟨g, hgD, hfg⟩ := Metric.mem_closure_iff.mp (hdense hf) ε hε
    have h1 := csInf_le_of_forall_ge {r : ℝ | ∃ f ∈ D, r = dualDentingModulusAt f t}
      (fun _ ⟨w, hwD, hrw⟩ ↦ hrw ▸ dualDentingModulusAt_nonneg (hD w hwD) t) ⟨g, hgD, rfl⟩
    have h2 := dualDentingModulusAt_le_add_norm_sub f g t
    rw [dist_eq_norm, norm_sub_rev] at hfg
    linarith

end NormedBoundsAndRank

/-! ### Dual Slice Estimates, Uniform Weak-Star Denting, and Erratum Counterexample -/

section DualEstimates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Dual weak-star slice diameter bound.** If `‖x‖ = 1`, `‖f‖ = 1`, `0 < t < 2`, `0 < f x`, and
`0 < dualDentingModulusAtVec f x t`, then `dualDentingModulusAtVec f x t ≤ t / 4`,
`1 - t / 4 ≤ f x`, and `weakStarUnitBallSlice E x (f x * (1 - dualDentingModulusAtVec f x t))` has
diameter strictly less than `2 * t`. -/
theorem diam_weakStarUnitBallSlice_lt_of_dualDentingModulusAtVec_pos
    {f : StrongDual ℝ E} {x : E} {t : ℝ} (hx : ‖x‖ = 1) (hf : ‖f‖ = 1)
    (ht0 : 0 < t) (ht2 : t < 2) (hfx : 0 < f x) (hs : 0 < dualDentingModulusAtVec f x t) :
    dualDentingModulusAtVec f x t ≤ t / 4 ∧
      1 - t / 4 ≤ f x ∧
      diam (weakStarUnitBallSlice E x (f x * (1 - dualDentingModulusAtVec f x t))) < 2 * t := by
  have hev : ‖inclusionInDoubleDual ℝ E x‖ = 1 :=
    ((inclusionInDoubleDualLi ℝ (E := E)).norm_map x).trans hx
  rw [dualDentingModulusAtVec_eq_primal] at hs ⊢
  rw [weakStarUnitBallSlice_eq_unitBallSlice]
  exact diam_unitBallSlice_lt_of_primalDentingModulusAtVec_pos hf hev ht0 ht2 hfx hs

/-- **Dual weak-star slice lower bound on directional modulus.** In dimension at least `2`, if
`0 < α`, `f ∈ weakStarUnitBallSlice E x α`, and `diam (weakStarUnitBallSlice E x α) < t / 5`, then
`0 < min ((f x - α) / α) (t / 20) ≤ dualDentingModulusAtVec f x t`. -/
theorem le_dualDentingModulusAtVec_of_diam_weakStarUnitBallSlice_lt (hrank : 2 ≤ Module.rank ℝ E)
    {f : StrongDual ℝ E} {x : E} {α t : ℝ} (hα0 : 0 < α)
    (hfS : f ∈ weakStarUnitBallSlice E x α)
    (hdiam : diam (weakStarUnitBallSlice E x α) < t / 5) :
    0 < min ((f x - α) / α) (t / 20) ∧
      min ((f x - α) / α) (t / 20) ≤ dualDentingModulusAtVec f x t := by
  rw [weakStarUnitBallSlice_eq_unitBallSlice] at hfS hdiam
  rw [dualDentingModulusAtVec_eq_primal]
  exact le_primalDentingModulusAtVec_of_diam_unitBallSlice_lt
    (two_le_rank_strongDual_of_two_le_rank hrank) hα0 hfS hdiam

private lemma exists_norm_one_pos_of_lt_dualDentingModulusAt [Nontrivial E] {f : StrongDual ℝ E}
    (hf : ‖f‖ = 1) {t r : ℝ} (ht0 : 0 < t) (ht2 : t < 2) (hr0 : 0 ≤ r)
    (hr : r < dualDentingModulusAt f t) :
    ∃ x : E, ‖x‖ = 1 ∧ 0 < f x ∧ r < dualDentingModulusAtVec f x t := by
  obtain ⟨x₀, hx₀⟩ := exists_norm_eq E zero_le_one
  rw [dualDentingModulusAt_def] at hr
  have hne : {r : ℝ | ∃ x : E, ‖x‖ = 1 ∧ r = dualDentingModulusAtVec f x t}.Nonempty :=
    ⟨_, x₀, hx₀, rfl⟩
  obtain ⟨_, ⟨x₁, hx₁, rfl⟩, hs₁⟩ := exists_lt_of_lt_csSup hne hr
  have hs₁_pos : 0 < dualDentingModulusAtVec f x₁ t := hr0.trans_lt hs₁
  have hfx₁_ne : f x₁ ≠ 0 := fun h0 ↦ by
    have hker : ((-(t / 4)) • f) x₁ = 0 := by rw [smul_apply, smul_eq_mul, h0, mul_zero]
    have hnorm_h : t / 4 ≤ ‖(-(t / 4)) • f‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity), hf, mul_one]
    have hle : dualDentingModulusAtVec f x₁ t ≤ ‖f + (-(t / 4)) • f‖ - 1 := by
      rw [dualDentingModulusAtVec_def]
      exact csInf_le (dualDentingModulusAtVec_bddBelow f x₁ t)
        ⟨(-(t / 4)) • f, hker, hnorm_h, rfl⟩
    rw [show f + (-(t / 4)) • f = (1 - t / 4) • f by module,
      norm_smul, Real.norm_of_nonneg (by linarith), hf, mul_one] at hle
    linarith
  set x : E := if 0 < f x₁ then x₁ else -x₁
  have hx : ‖x‖ = 1 := by dsimp [x]; split_ifs <;> simp [hx₁]
  have hfx : 0 < f x := by
    dsimp [x]; split_ifs with h
    · exact h
    · simp only [map_neg, Left.neg_pos_iff]; exact lt_of_le_of_ne (not_lt.mp h) hfx₁_ne
  exact ⟨x, hx, hfx, by dsimp [x]; split_ifs <;> simpa using hs₁⟩

/-- **Weak-star denting point characterization.** In dimension at least `2`, a unit functional `f`
is a weak-star denting point of the dual closed unit ball if and only if
`0 < dualDentingModulusAt f t` for all `0 < t < 2`. -/
theorem isWeakStarDentingPoint_iff_forall_dualDentingModulusAt_pos (hrank : 2 ≤ Module.rank ℝ E)
    {f : StrongDual ℝ E} (hf : ‖f‖ = 1) :
    IsWeakStarDentingPoint f ↔ ∀ t : ℝ, 0 < t → t < 2 → 0 < dualDentingModulusAt f t := by
  have : Nontrivial E := nontrivial_of_two_le_rank hrank
  rw [isWeakStarDentingPoint_def]
  refine ⟨fun ⟨_, hdent⟩ t ht0 _ ↦ ?_, fun hmod ↦ ⟨hf, fun ε hε ↦ ?_⟩⟩
  · obtain ⟨x, α, hx, hα0, _, hfS, hdiam⟩ := hdent (t / 5) (by positivity)
    have hlem := le_dualDentingModulusAtVec_of_diam_weakStarUnitBallSlice_lt hrank hα0 hfS hdiam
    rw [dualDentingModulusAt_def]
    exact hlem.1.trans_le
      (hlem.2.trans (le_csSup (dualDentingModulusAt_bddAbove f t) ⟨x, hx, rfl⟩))
  · set t : ℝ := min (ε / 2) 1
    have ht0 : 0 < t := lt_min (half_pos hε) zero_lt_one
    have ht2 : t < 2 := (min_le_right _ _).trans_lt one_lt_two
    obtain ⟨x, hx, hfx, hs⟩ :=
      exists_norm_one_pos_of_lt_dualDentingModulusAt hf ht0 ht2 le_rfl (hmod t ht0 ht2)
    obtain ⟨hs_le, _, hdiam⟩ :=
      diam_weakStarUnitBallSlice_lt_of_dualDentingModulusAtVec_pos hx hf ht0 ht2 hfx hs
    set s : ℝ := dualDentingModulusAtVec f x t
    have hfx_le1 : f x ≤ 1 :=
      (le_abs_self _).trans ((f.le_opNorm x).trans_eq (by rw [hf, hx, mul_one]))
    have hs_lt1 : s < 1 := hs_le.trans_lt (by linarith)
    exact ⟨x, f x * (1 - s), hx, mul_pos hfx (by linarith), by nlinarith,
      mem_weakStarUnitBallSlice_iff.mpr ⟨hf.le, by nlinarith⟩,
      hdiam.trans_le (by linarith [min_le_left (ε / 2) 1])⟩

/-- Dantas–Hájek–Russo slice-depth lower bound for weak-star slices with `0 < α < 1`. -/
theorem le_one_sub_of_diam_weakStarUnitBallSlice_lt' {x : E} (hx : ‖x‖ = 1)
    {ε α : ℝ} (hε : 0 < ε) (hα0 : 0 < α) (hα1 : α < 1)
    (hdiam : diam (weakStarUnitBallSlice E x α) < ε) : 1 - ε ≤ α :=
  le_one_sub_of_diam_weakStarUnitBallSlice_lt hx hε hα0.le hα1 hdiam

/-- Dantas–Hájek–Russo diameter ratio bound for weak-star slices with `β < α < 1`. -/
theorem diam_weakStarUnitBallSlice_le_ratio' {x : E} (hx : ‖x‖ = 1)
    {α β : ℝ} (hβα : β < α) (hα1 : α < 1) :
    diam (weakStarUnitBallSlice E x β) ≤
      ((1 - β) / (1 - α)) * diam (weakStarUnitBallSlice E x α) :=
  diam_weakStarUnitBallSlice_le_ratio hx hβα.le hα1

/-- Diameter bound for widened weak-star slices at threshold `1 - 2 * k * (1 - γ)` for all
`γ : ℝ` and `k : ℕ`. -/
theorem diam_weakStarUnitBallSlice_le_two_mul_of_nat {x : E} (hx : ‖x‖ = 1)
    (γ : ℝ) (k : ℕ) :
    diam (weakStarUnitBallSlice E x (1 - 2 * (k : ℝ) * (1 - γ))) ≤
      2 * (k : ℝ) * diam (weakStarUnitBallSlice E x γ) := by
  by_cases hγ1 : γ < 1
  · rcases eq_or_ne k 0 with rfl | hk0
    · have hempty : weakStarUnitBallSlice E x (1 - 2 * ((0 : ℕ) : ℝ) * (1 - γ)) = ∅ := by
        ext g
        simp only [Nat.cast_zero, mul_zero, zero_mul, sub_zero, mem_weakStarUnitBallSlice_iff,
          mem_empty_iff_false, iff_false, not_and, not_lt]
        intro hg
        exact (le_abs_self _).trans ((g.le_opNorm x).trans_eq (by rw [hx, mul_one]) |>.trans hg)
      rw [hempty, diam_empty, Nat.cast_zero, mul_zero, zero_mul]
    · have hc : (1 : ℝ) ≤ 2 * (k : ℝ) := by
        have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hk0)
        linarith
      exact diam_weakStarUnitBallSlice_le_mul_of_one_sub hx hγ1 hc
  · push Not at hγ1
    have hge1 : 1 ≤ 1 - 2 * (k : ℝ) * (1 - γ) := by
      have : 0 ≤ 2 * (k : ℝ) * (γ - 1) := mul_nonneg (by positivity) (sub_nonneg.mpr hγ1)
      linarith
    have hempty : weakStarUnitBallSlice E x (1 - 2 * (k : ℝ) * (1 - γ)) = ∅ := by
      ext g
      simp only [mem_weakStarUnitBallSlice_iff, mem_empty_iff_false, iff_false, not_and, not_lt]
      intro hg
      have hgx : g x ≤ 1 :=
        (le_abs_self _).trans ((g.le_opNorm x).trans (by rw [hx, mul_one]; exact hg))
      exact hgx.trans hge1
    rw [hempty, diam_empty]
    exact mul_nonneg (by positivity) diam_nonneg

private lemma not_diam_weakStarUnitBallSlice_lt_of_nonpos {x : E} (hx : ‖x‖ = 1) {α ε : ℝ}
    (hα : α ≤ 0) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ¬ diam (weakStarUnitBallSlice E x α) < ε := fun hdiam ↦ by
  have hdiam0 := (diam_mono (weakStarUnitBallSlice_mono x hα)
    (isBounded_weakStarUnitBallSlice x α)).trans_lt hdiam
  linarith [le_one_sub_of_diam_weakStarUnitBallSlice_lt hx hε0 le_rfl zero_lt_one hdiam0]

/-- **Equivalent formulations of uniform weak-star denting** in dimension at least `2`:
additive slice-depth uniformity, multiplicative slice-depth uniformity (`0 < δ ∧ δ < 1`), and
`IsUniformlyWeakStarDenting E`. -/
theorem isUniformlyWeakStarDenting_tfae (hrank : 2 ≤ Module.rank ℝ E) :
    [ ∀ t : ℝ, 0 < t → ∃ δ : ℝ, 0 < δ ∧ ∀ f : StrongDual ℝ E, ‖f‖ = 1 →
        ∃ x : E, ‖x‖ = 1 ∧ diam (weakStarUnitBallSlice E x (f x - δ)) < t,
      ∀ t : ℝ, 0 < t → ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ f : StrongDual ℝ E, ‖f‖ = 1 →
        ∃ x : E, ‖x‖ = 1 ∧ diam (weakStarUnitBallSlice E x (f x * (1 - δ))) < t,
      IsUniformlyWeakStarDenting E ].TFAE := by
  have : Nontrivial E := nontrivial_of_two_le_rank hrank
  tfae_have 1 → 2 := by
    intro h1 t ht
    set t₁ : ℝ := min t (1 / 2)
    have ht₁_pos : 0 < t₁ := lt_min ht (by norm_num)
    obtain ⟨δ₀, hδ₀, hslice⟩ := h1 t₁ ht₁_pos
    set δ : ℝ := min δ₀ (1 / 2)
    refine ⟨δ, lt_min hδ₀ (by norm_num), (min_le_right _ _).trans_lt (by norm_num), fun f hf ↦ ?_⟩
    obtain ⟨x, hx, hdiam⟩ := hslice f hf
    have hfx_nonneg : 0 ≤ f x - δ₀ := by
      by_contra! hneg
      exact not_diam_weakStarUnitBallSlice_lt_of_nonpos hx hneg.le ht₁_pos (min_le_right _ _) hdiam
    have hfx_le1 : f x ≤ 1 :=
      (le_abs_self _).trans ((f.le_opNorm x).trans_eq (by rw [hf, hx, mul_one]))
    have hthr : f x - δ₀ ≤ f x * (1 - δ) := by nlinarith [min_le_left δ₀ (1 / 2)]
    exact ⟨x, hx, (diam_mono (weakStarUnitBallSlice_mono x hthr)
      (isBounded_weakStarUnitBallSlice x (f x - δ₀))).trans_lt (hdiam.trans_le (min_le_left _ _))⟩
  tfae_have 2 → 3 := by
    intro h2 t ht0 _
    set t₁ : ℝ := min (t / 5) (1 / 2)
    have ht₁_pos : 0 < t₁ := lt_min (by positivity) (by norm_num)
    obtain ⟨δ, hδ0, hδ1, hslice⟩ := h2 t₁ ht₁_pos
    obtain ⟨f₀, hf₀⟩ := exists_strongDual_norm_eq_one (E := E)
    rw [dualDentingModulus_def]
    refine (lt_min (div_pos hδ0 (sub_pos.mpr hδ1)) (by positivity : 0 < t / 20)).trans_le ?_
    refine le_csInf ⟨_, f₀, hf₀, rfl⟩ ?_
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨x, hx, hdiam⟩ := hslice f hf
    have hfx_pos : 0 < f x := by
      by_contra! hnonpos
      exact not_diam_weakStarUnitBallSlice_lt_of_nonpos hx
        (mul_nonpos_of_nonpos_of_nonneg hnonpos (sub_pos.mpr hδ1).le)
        ht₁_pos (min_le_right _ _) hdiam
    set α : ℝ := f x * (1 - δ)
    have hle := (le_dualDentingModulusAtVec_of_diam_weakStarUnitBallSlice_lt hrank
      (mul_pos hfx_pos (sub_pos.mpr hδ1))
      (mem_weakStarUnitBallSlice_iff.mpr ⟨hf.le, by nlinarith⟩)
      (hdiam.trans_le (min_le_left _ _))).2
    rw [show (f x - α) / α = δ / (1 - δ) by
      dsimp [α]; field_simp [hfx_pos.ne', (sub_pos.mpr hδ1).ne']; ring] at hle
    rw [dualDentingModulusAt_def]
    exact hle.trans (le_csSup (dualDentingModulusAt_bddAbove f t) ⟨x, hx, rfl⟩)
  tfae_have 3 → 1 := by
    intro h3 t ht
    set s₀ : ℝ := min (t / 2) 1
    have hs₀_pos : 0 < s₀ := lt_min (half_pos ht) zero_lt_one
    have hs₀_lt2 : s₀ < 2 := (min_le_right _ _).trans_lt one_lt_two
    set d : ℝ := dualDentingModulus E s₀
    have hd_pos : 0 < d := h3 s₀ hs₀_pos hs₀_lt2
    refine ⟨d / 4, by positivity, fun f hf ↦ ?_⟩
    have hd_le : d ≤ dualDentingModulusAt f s₀ := by
      dsimp only [d]
      rw [dualDentingModulus_def]
      exact csInf_le_of_forall_ge
        {r : ℝ | ∃ g : StrongDual ℝ E, ‖g‖ = 1 ∧ r = dualDentingModulusAt g s₀}
        (fun _ ⟨_, hg, hr⟩ ↦ hr ▸ dualDentingModulusAt_nonneg hg s₀) ⟨f, hf, rfl⟩
    obtain ⟨x, hx, hfx, hs⟩ := exists_norm_one_pos_of_lt_dualDentingModulusAt hf hs₀_pos hs₀_lt2
      (by positivity) ((half_lt_self hd_pos).trans_le hd_le)
    obtain ⟨_, hfx_ge, hdiam⟩ := diam_weakStarUnitBallSlice_lt_of_dualDentingModulusAtVec_pos hx hf
      hs₀_pos hs₀_lt2 hfx ((by positivity : 0 ≤ d / 2).trans_lt hs)
    have hfx_34 : 3 / 4 ≤ f x := by linarith [min_le_right (t / 2) 1]
    have hthr : f x * (1 - dualDentingModulusAtVec f x s₀) ≤ f x - d / 4 := by nlinarith
    exact ⟨x, hx, (diam_mono (weakStarUnitBallSlice_mono x hthr)
      (isBounded_weakStarUnitBallSlice x _)).trans_lt
      (hdiam.trans_le (by linarith [min_le_left (t / 2) 1]))⟩
  tfae_finish

private lemma strongDual_pi_fin_two_apply (h : StrongDual ℝ (Fin 2 → ℝ)) (v : Fin 2 → ℝ) :
    h v = v 0 * h (Pi.single 0 1) + v 1 * h (Pi.single 1 1) := by
  have hv : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 := by
    ext k; fin_cases k <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

private lemma strongDual_pi_fin_two_norm_eq (h : StrongDual ℝ (Fin 2 → ℝ)) :
    ‖h‖ = |h (Pi.single 0 1)| + |h (Pi.single 1 1)| := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [Real.norm_eq_abs, strongDual_pi_fin_two_apply]
    have h0 : |v 0| ≤ ‖v‖ := norm_le_pi_norm v 0
    have h1 : |v 1| ≤ ‖v‖ := norm_le_pi_norm v 1
    calc |v 0 * h (Pi.single 0 1) + v 1 * h (Pi.single 1 1)|
        ≤ |v 0 * h (Pi.single 0 1)| + |v 1 * h (Pi.single 1 1)| := abs_add_le _ _
      _ = |v 0| * |h (Pi.single 0 1)| + |v 1| * |h (Pi.single 1 1)| := by rw [abs_mul, abs_mul]
      _ ≤ ‖v‖ * |h (Pi.single 0 1)| + ‖v‖ * |h (Pi.single 1 1)| :=
          add_le_add (mul_le_mul_of_nonneg_right h0 (abs_nonneg _))
            (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
      _ = (|h (Pi.single 0 1)| + |h (Pi.single 1 1)|) * ‖v‖ := by ring
  · set s₀ : ℝ := if 0 ≤ h (Pi.single 0 1) then 1 else -1
    set s₁ : ℝ := if 0 ≤ h (Pi.single 1 1) then 1 else -1
    let u : Fin 2 → ℝ := fun k ↦ if k = 0 then s₀ else s₁
    have hu1 : ‖u‖ ≤ 1 := pi_norm_le_iff_of_nonneg zero_le_one |>.mpr fun k ↦ by
      dsimp [u, s₀, s₁]; split_ifs <;> norm_num
    have h0 : u 0 * h (Pi.single 0 1) = |h (Pi.single 0 1)| := by
      change s₀ * _ = _; dsimp [s₀]; split_ifs with hge
      · rw [one_mul, abs_of_nonneg hge]
      · rw [neg_one_mul, abs_of_neg (not_le.mp hge)]
    have h1 : u 1 * h (Pi.single 1 1) = |h (Pi.single 1 1)| := by
      change s₁ * _ = _; dsimp [s₁]; split_ifs with hge
      · rw [one_mul, abs_of_nonneg hge]
      · rw [neg_one_mul, abs_of_neg (not_le.mp hge)]
    calc |h (Pi.single 0 1)| + |h (Pi.single 1 1)|
        = h u := by rw [strongDual_pi_fin_two_apply h u, h0, h1]
      _ ≤ |h u| := le_abs_self _
      _ ≤ ‖h‖ * ‖u‖ := h.le_opNorm u
      _ ≤ ‖h‖ * 1 := mul_le_mul_of_nonneg_left hu1 (norm_nonneg _)
      _ = ‖h‖ := mul_one _

private lemma exists_genuine_slice_pi_fin_two_of_le {t : ℝ} (ht : 0 < t)
    {f : StrongDual ℝ (Fin 2 → ℝ)} (hf : ‖f‖ = 1) (i j : Fin 2) (hij : i ≠ j)
    (hle : |f (Pi.single i 1)| ≤ |f (Pi.single j 1)|) :
    ∃ x : Fin 2 → ℝ, ‖x‖ = 1 ∧ 0 < f x * (1 - 3) ∧ f x * (1 - 3) < 1 ∧
      diam (weakStarUnitBallSlice (Fin 2 → ℝ) x (f x * (1 - 3))) < t := by
  have hnorm_ij : ∀ h : StrongDual ℝ (Fin 2 → ℝ),
      ‖h‖ = |h (Pi.single i 1)| + |h (Pi.single j 1)| := fun h ↦ by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact strongDual_pi_fin_two_norm_eq h
    · exact (strongDual_pi_fin_two_norm_eq h).trans (add_comm _ _)
    · exact absurd rfl hij
  have happly_ij : ∀ (h : StrongDual ℝ (Fin 2 → ℝ)) (v : Fin 2 → ℝ),
      h v = v i * h (Pi.single i 1) + v j * h (Pi.single j 1) := fun h v ↦ by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact strongDual_pi_fin_two_apply h v
    · exact (strongDual_pi_fin_two_apply h v).trans (add_comm _ _)
    · exact absurd rfl hij
  set a : ℝ := f (Pi.single i 1)
  set b : ℝ := f (Pi.single j 1)
  have hab : |a| + |b| = 1 := (hnorm_ij f).symm.trans hf
  have ha_nonneg : 0 ≤ |a| := abs_nonneg a
  have hb_pos : 0 < |b| := by linarith
  have hb_ne : b ≠ 0 := abs_pos.mp hb_pos
  set η : ℝ := min (1 / 4) (t / 9)
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le : η ≤ 1 / 4 := min_le_left _ _
  have hη_t : 4 * η < t := by linarith [min_le_right (1 / 4) (t / 9)]
  set r : ℝ := (1 - η / 2) / 2
  have hr_lo : 7 / 16 ≤ r := by dsimp [r]; linarith
  have hr_hi : r < 1 / 2 := by dsimp [r]; linarith
  set s : ℝ := if 0 ≤ a then -1 else 1
  have hs_abs : |s| = 1 := by dsimp [s]; split_ifs <;> norm_num
  have hs_a : s * a = -|a| := by
    dsimp [s]; split_ifs with ha0
    · rw [neg_one_mul, abs_of_nonneg ha0]
    · rw [one_mul, abs_of_neg (not_le.mp ha0), neg_neg]
  set c : ℝ := (|a| - r) / b
  have hc_abs : |c| ≤ 1 / 2 := by
    dsimp [c]
    rw [abs_div, div_le_iff₀ hb_pos, abs_le]
    constructor <;> linarith
  let x : Fin 2 → ℝ := fun k ↦ if k = i then s else c
  have hxi : x i = s := by simp [x]
  have hxj : x j = c := by simp [x, hij.symm]
  have hx_norm : ‖x‖ = 1 := by
    refine le_antisymm ?_ ?_
    · refine pi_norm_le_iff_of_nonneg zero_le_one |>.mpr fun k ↦ ?_
      dsimp [x]; split_ifs
      · exact hs_abs.le
      · exact hc_abs.trans (by norm_num)
    · have hle_i := norm_le_pi_norm x i
      simpa [hxi, Real.norm_eq_abs, hs_abs] using hle_i
  have hfx_thr : f x * (1 - 3) = 1 - η / 2 := by
    rw [happly_ij f x, hxi, hxj]
    have hfx : s * a + c * b = -r := by
      dsimp [c]; rw [hs_a, div_mul_cancel₀ _ hb_ne]; ring
    rw [hfx]; dsimp [r]; ring
  let p : StrongDual ℝ (Fin 2 → ℝ) :=
    s • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i
  have hgp_le : ∀ g ∈ weakStarUnitBallSlice (Fin 2 → ℝ) x (1 - η / 2), ‖g - p‖ ≤ 2 * η := by
    intro g hg
    rw [mem_weakStarUnitBallSlice_iff] at hg
    set gᵢ : ℝ := g (Pi.single i 1)
    set gⱼ : ℝ := g (Pi.single j 1)
    have hgn : |gᵢ| + |gⱼ| ≤ 1 := (hnorm_ij g).symm.trans_le hg.1
    have hgx : 1 - η / 2 < s * gᵢ + c * gⱼ := by
      simpa only [happly_ij g x, hxi, hxj] using hg.2
    have hsg_le : s * gᵢ ≤ |gᵢ| :=
      (le_abs_self _).trans_eq (by rw [abs_mul, hs_abs, one_mul])
    have hcg_le : c * gⱼ ≤ (1 / 2) * |gⱼ| :=
      (le_abs_self _).trans (by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hc_abs (abs_nonneg _))
    have hgj_le : |gⱼ| ≤ η := by linarith
    have h1_sgi : 1 - s * gᵢ ≤ η := by linarith
    have hgi_abs : |gᵢ| ≤ 1 := by linarith [abs_nonneg gⱼ]
    have hgi_sub : |gᵢ - s| = 1 - s * gᵢ := by
      dsimp [s]; split_ifs with ha0
      · have hge : -1 ≤ gᵢ := (abs_le.mp hgi_abs).1
        rw [sub_neg_eq_add, abs_of_nonneg (by linarith)]; ring
      · have hle1 : gᵢ ≤ 1 := (abs_le.mp hgi_abs).2
        rw [abs_of_nonpos (by linarith)]; ring
    have hpi : (g - p) (Pi.single i 1) = gᵢ - s := by simp [p, gᵢ]
    have hpj : (g - p) (Pi.single j 1) = gⱼ := by simp [p, gⱼ, hij.symm]
    rw [hnorm_ij (g - p), hpi, hpj, hgi_sub]
    linarith
  refine ⟨x, hx_norm, by rw [hfx_thr]; linarith, by rw [hfx_thr]; linarith, ?_⟩
  rw [hfx_thr]
  refine (diam_le_of_forall_dist_le (by positivity : 0 ≤ 4 * η) fun g₁ hg₁ g₂ hg₂ ↦ ?_).trans_lt
    hη_t
  rw [dist_eq_norm, show g₁ - g₂ = (g₁ - p) - (g₂ - p) by abel]
  exact (norm_sub_le _ _).trans (by linarith [hgp_le g₁ hg₁, hgp_le g₂ hg₂])

/-- **Genuine-slice counterexample to unguarded multiplicative slice uniformity (`∃ δ > 0`,
omitting `δ < 1`).** On the two-dimensional Banach space `Fin 2 → ℝ` (`‖·‖_∞`), choosing `δ = 3`
produces for every `t > 0` and every unit functional `f` a unit vector `x` such that
`0 < f x * (1 - δ) < 1` and the genuine nonempty weak-star slice at threshold `f x * (1 - δ)` has
diameter strictly less than `t`, whereas both `IsUniformlyWeakStarDenting (Fin 2 → ℝ)` and additive
slice-depth uniformity (`f x - δ`) fail. -/
theorem exists_delta_pos_diam_weakStarUnitBallSlice_lt_pi_fin_two :
    2 ≤ Module.rank ℝ (Fin 2 → ℝ) ∧
    (∀ t : ℝ, 0 < t → ∃ δ : ℝ, 0 < δ ∧ ∀ f : StrongDual ℝ (Fin 2 → ℝ), ‖f‖ = 1 →
      ∃ x : Fin 2 → ℝ, ‖x‖ = 1 ∧ 0 < f x * (1 - δ) ∧ f x * (1 - δ) < 1 ∧
        diam (weakStarUnitBallSlice (Fin 2 → ℝ) x (f x * (1 - δ))) < t) ∧
    ¬ IsUniformlyWeakStarDenting (Fin 2 → ℝ) ∧
    ¬ (∀ t : ℝ, 0 < t → ∃ δ : ℝ, 0 < δ ∧ ∀ f : StrongDual ℝ (Fin 2 → ℝ), ‖f‖ = 1 →
      ∃ x : Fin 2 → ℝ, ‖x‖ = 1 ∧
        diam (weakStarUnitBallSlice (Fin 2 → ℝ) x (f x - δ)) < t) := by
  have hrank : 2 ≤ Module.rank ℝ (Fin 2 → ℝ) := by
    rw [rank_fun']
    norm_num
  have hnot_dent : ¬ IsUniformlyWeakStarDenting (Fin 2 → ℝ) := by
    intro hdent
    have hMIP : HasMazurIntersectionProperty (Fin 2 → ℝ) := by
      rw [hasMazurIntersectionProperty_iff_weakStarSemidenting]
      intro f hf
      rw [isWeakStarSemidentingPoint_def]
      refine ⟨hf, fun ε hε ↦ ?_⟩
      set t : ℝ := min (ε / 2) 1
      have ht0 : 0 < t := lt_min (half_pos hε) zero_lt_one
      have ht2 : t < 2 := (min_le_right _ _).trans_lt one_lt_two
      have hd_pos : 0 < dualDentingModulus (Fin 2 → ℝ) t := hdent t ht0 ht2
      have hd_le : dualDentingModulus (Fin 2 → ℝ) t ≤ dualDentingModulusAt f t := by
        rw [dualDentingModulus_def]
        exact csInf_le_of_forall_ge
          {r : ℝ | ∃ g : StrongDual ℝ (Fin 2 → ℝ), ‖g‖ = 1 ∧ r = dualDentingModulusAt g t}
          (fun _ ⟨_, hg, hr⟩ ↦ hr ▸ dualDentingModulusAt_nonneg hg t) ⟨f, hf, rfl⟩
      obtain ⟨x, hx, hfx, hs⟩ := exists_norm_one_pos_of_lt_dualDentingModulusAt hf ht0 ht2
        le_rfl (hd_pos.trans_le hd_le)
      obtain ⟨hs_le, _, hdiam⟩ :=
        diam_weakStarUnitBallSlice_lt_of_dualDentingModulusAtVec_pos hx hf ht0 ht2 hfx hs
      set s : ℝ := dualDentingModulusAtVec f x t
      have hfx_le1 : f x ≤ 1 :=
        (le_abs_self _).trans ((f.le_opNorm x).trans_eq (by rw [hf, hx, mul_one]))
      have hs_lt1 : s < 1 := hs_le.trans_lt (by linarith)
      refine ⟨x, f x * (1 - s), hx, mul_pos hfx (by linarith), by nlinarith, fun g hg ↦ ?_⟩
      rw [mem_ball]
      have hfS : f ∈ weakStarUnitBallSlice (Fin 2 → ℝ) x (f x * (1 - s)) :=
        mem_weakStarUnitBallSlice_iff.mpr ⟨hf.le, by nlinarith⟩
      exact (dist_le_diam_of_mem (isBounded_weakStarUnitBallSlice x _) hg hfS).trans_lt
        (hdiam.trans_le (show 2 * t ≤ ε by linarith [min_le_left (ε / 2) 1]))
    exact not_hasMazurIntersectionProperty_pi_fin_two hMIP
  refine ⟨hrank, fun t ht ↦ ⟨3, by norm_num, fun f hf ↦ ?_⟩, hnot_dent, fun hadd ↦ ?_⟩
  · rcases le_total |f (Pi.single 0 1)| |f (Pi.single 1 1)| with hle | hle
    · exact exists_genuine_slice_pi_fin_two_of_le ht hf 0 1 (by decide) hle
    · exact exists_genuine_slice_pi_fin_two_of_le ht hf 1 0 (by decide) hle
  · exact hnot_dent (((isUniformlyWeakStarDenting_tfae hrank).out 1 3).mp hadd)

end DualEstimates

/-! ### Semidenting Modulus Characterizations of MIP and UMIP -/

section SemidentingCharacterizations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma le_semidentingModulusAt_of_slice_subset_ball (hrank : 2 ≤ Module.rank ℝ E)
    {f : StrongDual ℝ E} {x : E} (hx : ‖x‖ = 1) {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ht0 : 0 < t) (hsub : weakStarUnitBallSlice E x α ⊆ ball f (t / 11)) :
    min ((1 - α) / α) (t / 20) ≤ semidentingModulusAt f t := by
  obtain ⟨g, hg⟩ := unitSupportSet_nonempty hx
  rw [mem_unitSupportSet_iff] at hg
  have hgS : g ∈ weakStarUnitBallSlice E x α :=
    mem_weakStarUnitBallSlice_iff.mpr ⟨hg.1.le, hg.2 ▸ hα1⟩
  have hfg : ‖f - g‖ < t := by
    have hmem := hsub hgS
    rw [mem_ball, dist_eq_norm, norm_sub_rev] at hmem
    exact hmem.trans_le (by linarith)
  have hdiam : diam (weakStarUnitBallSlice E x α) < t / 5 := by
    refine (diam_le_of_forall_dist_le (by positivity : 0 ≤ 2 * (t / 11)) fun h₁ hh₁ h₂ hh₂ ↦ ?_
      ).trans_lt (by linarith)
    calc dist h₁ h₂ ≤ dist h₁ f + dist f h₂ := dist_triangle h₁ f h₂
      _ = dist h₁ f + dist h₂ f := by rw [dist_comm f h₂]
      _ ≤ t / 11 + t / 11 := add_le_add (mem_ball.mp (hsub hh₁)).le (mem_ball.mp (hsub hh₂)).le
      _ = 2 * (t / 11) := (two_mul _).symm
  have hle := (le_dualDentingModulusAtVec_of_diam_weakStarUnitBallSlice_lt hrank hα0 hgS hdiam).2
  rw [hg.2] at hle
  rw [semidentingModulusAt_def]
  exact hle.trans (le_csSup (semidentingModulusAt_bddAbove f t) ⟨x, g, hx, hg.1, hfg, rfl⟩)

/-- **Semidenting modulus characterization of weak-star semidenting points.** In dimension at
least `2`, a unit functional `f` is a weak-star semidenting point of the dual closed unit ball if
and only if `0 < semidentingModulusAt f t` for all `0 < t < 2`. -/
theorem isWeakStarSemidentingPoint_iff_forall_semidentingModulusAt_pos
    (hrank : 2 ≤ Module.rank ℝ E) {f : StrongDual ℝ E} (hf : ‖f‖ = 1) :
    IsWeakStarSemidentingPoint f ↔ ∀ t : ℝ, 0 < t → t < 2 → 0 < semidentingModulusAt f t := by
  rw [isWeakStarSemidentingPoint_def]
  refine ⟨fun ⟨_, hsem⟩ t ht0 _ ↦ ?_, fun hmod ↦ ⟨hf, fun ε hε ↦ ?_⟩⟩
  · obtain ⟨x, α, hx, hα0, hα1, hsub⟩ := hsem (t / 11) (by positivity)
    exact (lt_min (div_pos (sub_pos.mpr hα1) hα0) (by positivity)).trans_le
      (le_semidentingModulusAt_of_slice_subset_ball hrank hx hα0 hα1 ht0 hsub)
  · have : Nontrivial E := nontrivial_of_two_le_rank hrank
    set t : ℝ := min (ε / 3) 1
    have ht0 : 0 < t := lt_min (by positivity) zero_lt_one
    have ht2 : t < 2 := (min_le_right _ _).trans_lt one_lt_two
    have hpos := hmod t ht0 ht2
    rw [semidentingModulusAt_eq_sSup_dualDentingModulusAt] at hpos
    have hne : {r : ℝ | ∃ g : StrongDual ℝ E,
        ‖g‖ = 1 ∧ ‖f - g‖ < t ∧ r = dualDentingModulusAt g t}.Nonempty :=
      ⟨_, f, hf, by simpa using ht0, rfl⟩
    obtain ⟨_, ⟨g, hg, hfg, rfl⟩, hdg⟩ := exists_lt_of_lt_csSup hne hpos
    obtain ⟨x, hx, hgx, hs⟩ := exists_norm_one_pos_of_lt_dualDentingModulusAt hg ht0 ht2 le_rfl hdg
    obtain ⟨hs_le, _, hdiam⟩ :=
      diam_weakStarUnitBallSlice_lt_of_dualDentingModulusAtVec_pos hx hg ht0 ht2 hgx hs
    set s : ℝ := dualDentingModulusAtVec g x t
    have hgx_le1 : g x ≤ 1 :=
      (le_abs_self _).trans ((g.le_opNorm x).trans_eq (by rw [hg, hx, mul_one]))
    have hs_lt1 : s < 1 := hs_le.trans_lt (by linarith)
    set α : ℝ := g x * (1 - s)
    have hgS : g ∈ weakStarUnitBallSlice E x α :=
      mem_weakStarUnitBallSlice_iff.mpr ⟨hg.le, by nlinarith⟩
    refine ⟨x, α, hx, mul_pos hgx (by linarith), by dsimp [α]; nlinarith, fun h hh ↦ ?_⟩
    rw [mem_ball]
    calc dist h f ≤ dist h g + dist g f := dist_triangle h g f
      _ ≤ diam (weakStarUnitBallSlice E x α) + ‖f - g‖ :=
          add_le_add (dist_le_diam_of_mem (isBounded_weakStarUnitBallSlice x α) hh hgS)
            (by rw [dist_eq_norm, norm_sub_rev])
      _ < 2 * t + t := add_lt_add hdiam hfg
      _ ≤ ε := by linarith [min_le_left (ε / 3) 1]

/-- **Semidenting modulus characterization of MIP.** In dimension at least `2`, `E` has the Mazur
intersection property if and only if `0 < semidentingModulusAt f t` for every `‖f‖ = 1` and
every `0 < t < 2`. -/
theorem hasMazurIntersectionProperty_iff_forall_semidentingModulusAt_pos
    (hrank : 2 ≤ Module.rank ℝ E) :
    HasMazurIntersectionProperty E ↔
      ∀ f : StrongDual ℝ E, ‖f‖ = 1 → ∀ t : ℝ, 0 < t → t < 2 → 0 < semidentingModulusAt f t := by
  rw [hasMazurIntersectionProperty_iff_weakStarSemidenting]
  exact forall₂_congr fun _ hf ↦ isWeakStarSemidentingPoint_iff_forall_semidentingModulusAt_pos
    hrank hf

/-- **Semidenting modulus characterization of UMIP.** In dimension at least `2`, `E` has the
uniform Mazur intersection property if and only if `0 < semidentingModulus E t` for all
`0 < t < 2`. -/
theorem hasUniformMazurIntersectionProperty_iff_forall_semidentingModulus_pos
    (hrank : 2 ≤ Module.rank ℝ E) :
    HasUniformMazurIntersectionProperty E ↔
      ∀ t : ℝ, 0 < t → t < 2 → 0 < semidentingModulus E t := by
  have : Nontrivial E := nontrivial_of_two_le_rank hrank
  obtain ⟨f₀, hf₀⟩ := exists_strongDual_norm_eq_one (E := E)
  rw [hasUniformMazurIntersectionProperty_iff_uniformlyWeakStarSemidenting,
    isUniformlyWeakStarSemidenting_def]
  refine ⟨fun hsem t ht0 _ ↦ ?_, fun hmod ε hε ↦ ?_⟩
  · obtain ⟨α, hα0, hα1, hslice⟩ := hsem (t / 11) (by positivity)
    rw [semidentingModulus_def]
    refine (lt_min (div_pos (sub_pos.mpr hα1) hα0) (by positivity : 0 < t / 20)).trans_le ?_
    refine le_csInf ⟨_, f₀, hf₀, rfl⟩ ?_
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨x, hx, hsub⟩ := hslice f hf
    exact le_semidentingModulusAt_of_slice_subset_ball hrank hx hα0 hα1 ht0 hsub
  · set t : ℝ := min (ε / 3) 1
    have ht0 : 0 < t := lt_min (by positivity) zero_lt_one
    have ht2 : t < 2 := (min_le_right _ _).trans_lt one_lt_two
    set d₀ : ℝ := semidentingModulus E t
    have hd₀_pos : 0 < d₀ := hmod t ht0 ht2
    have hd₀_le : d₀ ≤ 1 / 4 := (semidentingModulus_le_div_four ht0.le).trans
      (by linarith [min_le_right (ε / 3) 1])
    set α : ℝ := 1 - d₀ / 2
    refine ⟨α, by dsimp [α]; linarith, by dsimp [α]; linarith, fun f hf ↦ ?_⟩
    have hdf : d₀ / 2 < semidentingModulusAt f t := by
      have hle : d₀ ≤ semidentingModulusAt f t := by
        rw [show d₀ = semidentingModulus E t from rfl, semidentingModulus_def]
        exact csInf_le_of_forall_ge
          {r : ℝ | ∃ g : StrongDual ℝ E, ‖g‖ = 1 ∧ r = semidentingModulusAt g t}
          (fun _ ⟨g, _, hr⟩ ↦ hr ▸ semidentingModulusAt_nonneg g t) ⟨f, hf, rfl⟩
      linarith [half_lt_self hd₀_pos]
    rw [semidentingModulusAt_eq_sSup_dualDentingModulusAt] at hdf
    have hne : {r : ℝ | ∃ g : StrongDual ℝ E,
        ‖g‖ = 1 ∧ ‖f - g‖ < t ∧ r = dualDentingModulusAt g t}.Nonempty :=
      ⟨_, f, hf, by simpa using ht0, rfl⟩
    obtain ⟨_, ⟨g, hg, hfg, rfl⟩, hdg⟩ := exists_lt_of_lt_csSup hne hdf
    obtain ⟨x, hx, hgx, hs⟩ :=
      exists_norm_one_pos_of_lt_dualDentingModulusAt hg ht0 ht2 (by positivity) hdg
    obtain ⟨_, _, hdiam⟩ := diam_weakStarUnitBallSlice_lt_of_dualDentingModulusAtVec_pos hx hg
      ht0 ht2 hgx ((by positivity : 0 ≤ d₀ / 2).trans_lt hs)
    set s : ℝ := dualDentingModulusAtVec g x t
    have hgx_le1 : g x ≤ 1 :=
      (le_abs_self _).trans ((g.le_opNorm x).trans_eq (by rw [hg, hx, mul_one]))
    have hthr : g x * (1 - s) ≤ α := by dsimp [α]; nlinarith
    have hgS : g ∈ weakStarUnitBallSlice E x (g x * (1 - s)) :=
      mem_weakStarUnitBallSlice_iff.mpr ⟨hg.le, by nlinarith [show 0 < s by linarith]⟩
    refine ⟨x, hx, fun h hh ↦ ?_⟩
    have hh' := weakStarUnitBallSlice_mono x hthr hh
    rw [mem_ball]
    calc dist h f ≤ dist h g + dist g f := dist_triangle h g f
      _ ≤ diam (weakStarUnitBallSlice E x (g x * (1 - s))) + ‖f - g‖ :=
          add_le_add (dist_le_diam_of_mem (isBounded_weakStarUnitBallSlice x _) hh' hgS)
            (by rw [dist_eq_norm, norm_sub_rev])
      _ < 2 * t + t := add_lt_add hdiam hfg
      _ ≤ ε := by linarith [min_le_left (ε / 3) 1]

end SemidentingCharacterizations

end Papers.arxiv_2404_11970

end
