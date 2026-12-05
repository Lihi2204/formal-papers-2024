module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, David A. Ross, "Linear
   equations and multiplicative polynomial equations in infinitely many variables",
   arXiv:2405.01766, https://arxiv.org/abs/2405.01766, DOI:
   https://doi.org/10.1080/00927872.2024.2438729. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2405_01766.Defs

import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Normed.Lp.Dual

/-!
# The Riesz–Abian–Eslami Theorem and Sharpness Counterexamples

This module formalizes the linear-equation equivalence theorem of Appendix A and the two Section 1
sharpness counterexamples of Melvyn B. Nathanson and David A. Ross, *Linear equations and
multiplicative polynomial equations in infinitely many variables* (`arxiv-2405.01766`).

## Main declarations

* `lp.riesz_abian_eslami_norm_tfae`, `lp.riesz_abian_eslami_tfae`: the Riesz–Abian–Eslami
  three-way equivalence over any `[RCLike 𝕜]` for a conjugate pair `(p, q)` and bound `M > 0`,
  in both `ℓ^p`-norm form and explicit `(∑' j, ‖∑ i, h i * a i j‖ ^ p.toReal) ^ (1 / p.toReal)`
  series form.
* `lp.riesz_abian_eslami_real_tfae`: the verbatim real-scalar specialization (`𝕜 = ℝ`,
  `h : ℕ+ → ℝ`) of the Riesz–Abian–Eslami equivalence.
* `lp.riesz_real_scalars_counterexample_complex`, `lp.not_riesz_real_scalars_tfae_complex`:
  compiling disproofs showing that over `ℂ`, restricting scalar multipliers `h` in condition `(b)`
  to `ℝ` breaks both `(b) → (a)` and `(b) → (c)` at `(p, q) = (2, 2)` and `M = 1`.
* `lp.hellyRow`, `lp.hellyRow_def`, `lp.hellyRow_apply`, `lp.hellyWitness`, `lp.hellyWitness_def`,
  `lp.hellyWitness_apply`: the upper-triangular coefficient rows `a_{i, j} = a_j` (`j ≥ i`) and
  single-coordinate finite-subsystem witnesses `x_r = a_r⁻¹ e_r` of Helly's counterexample.
* `lp.pairing_hellyRow_hellyWitness`, `lp.norm_hellyWitness`,
  `lp.tendsto_norm_hellyWitness_atTop`, `lp.helly_finite_solvable`, `lp.helly_norm_ge_inv_tail`,
  `lp.tendsto_norm_hellyRow_zero`, `lp.helly_solutions_unbounded`,
  `lp.apply_eq_zero_of_hellyRow_eq`, `lp.helly_no_global_solution`,
  `lp.exists_forall_ne_zero`: complete analysis of Helly's triangular system showing finite
  solvability, norm blow-up of all finite-prefix solution sequences, nonexistence of a global
  solution in `ℓ^q(ℕ+, 𝕜)`, and existence of genuine all-nonzero witnesses in `ℓ^p(ℕ+, 𝕜)`.
* `rational_approx_solvable`, `rational_approx_solvable_abs_le`,
  `rational_no_exact_solution_nonempty`, `rational_no_exact_solution_finset`,
  `rational_no_exact_solution_univ`, `lp.rational_lp_counterexample`,
  `lp.exists_forall_irrational`: failure of the "finitely many implies infinitely many"
  approximate-to-exact paradigm over `ℚ` for systems `x_i = b_i` with irrational right-hand sides
  `b_i`, both for index-family maps `I → ℚ` and for rational-coordinate sequences in `ℓ^q(ℕ+, ℝ)`.

## Source correspondence

* Appendix A, lines 1194–1325 (Riesz–Abian–Eslami Theorem): `lp.riesz_abian_eslami_norm_tfae`,
  `lp.riesz_abian_eslami_tfae`, `lp.riesz_abian_eslami_real_tfae`.
* Appendix A complex-scalar real-multiplier counterexample (line 1210):
  `lp.riesz_real_scalars_counterexample_complex`, `lp.not_riesz_real_scalars_tfae_complex`.
* Section 1, lines 301–356 (Helly's counterexample): `lp.hellyRow`, `lp.hellyWitness`,
  `lp.pairing_hellyRow_hellyWitness`, `lp.norm_hellyWitness`,
  `lp.tendsto_norm_hellyWitness_atTop`, `lp.helly_finite_solvable`, `lp.helly_norm_ge_inv_tail`,
  `lp.tendsto_norm_hellyRow_zero`, `lp.helly_solutions_unbounded`,
  `lp.apply_eq_zero_of_hellyRow_eq`, `lp.helly_no_global_solution`, `lp.exists_forall_ne_zero`.
* Section 1, lines 405–410 (rational field counterexample): `rational_approx_solvable`,
  `rational_approx_solvable_abs_le`, `rational_no_exact_solution_nonempty`,
  `rational_no_exact_solution_finset`, `rational_no_exact_solution_univ`,
  `lp.rational_lp_counterexample`, `lp.exists_forall_irrational`.

## Implementation notes

* On line 306 of `main.tex`, the piecewise display for `a_{i, j}` writes `a_i` for `j ≥ i`, which
  is a minor display typo for `a_j`: the immediately following lines 311–322 (`L_i(x) = ∑_{j=i}^∞
  a_j x_j`) and lines 347–354 use `a_j` (`(lp.hellyRow a i) j = if i ≤ j then a j else 0`).
* In `(b) → (c)` of `lp.riesz_abian_eslami_norm_tfae`, we factor `Finsupp.linearCombination 𝕜 b`
  through the range of `Finsupp.linearCombination 𝕜 a` via `Submodule.liftQ` and
  `LinearMap.quotKerEquivRange`, extend the resulting bounded linear functional from the span to
  `StrongDual 𝕜 (lp (fun _ ↦ 𝕜) p)` via Hahn–Banach (`exists_extension_norm_eq`), and represent
  that continuous dual element in `ℓ^q(ℕ+, 𝕜)` via `(lp.dualEquiv 𝕜 ℕ+ q p hpq.ne_top).symm`.
* In Appendix A (line 1210 of `main.tex`), condition `(b)` writes real multipliers `h_1, …, h_r ∈ ℝ`
  while Section 1 (line 292) and Appendix A's setup and proof (lines 1197, 1288) apply to complex
  scalars as well. Over `𝕜 = ℂ`, restricting `h` to `ℝ` breaks `(b) → (a)` and `(b) → (c)`
  (`lp.riesz_real_scalars_counterexample_complex`, `lp.not_riesz_real_scalars_tfae_complex`); over
  general `[RCLike 𝕜]` we quantify `h : ℕ+ → 𝕜` (`lp.riesz_abian_eslami_tfae`,
  `lp.riesz_abian_eslami_norm_tfae`), while preserving the verbatim real case in
  `lp.riesz_abian_eslami_real_tfae`.
-/

public section

open scoped ENNReal NNReal

namespace Papers.arxiv_2405_01766

/-! ### Appendix A: The Riesz–Abian–Eslami equivalence and complex-scalar counterexample -/

namespace lp

section RieszAbianEslami

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma norm_sum_smul_eq_tsum_rpow {p q : ℝ≥0∞} (hpq : ENNReal.IsConjugatePair p q)
    (a : ℕ+ → lp (α := ℕ+) (fun _ ↦ 𝕜) p) (r : ℕ+) (h : ℕ+ → 𝕜) :
    ‖∑ i ∈ Finset.Icc 1 r, h i • a i‖ =
      (∑' j : ℕ+, ‖∑ i ∈ Finset.Icc 1 r, h i * a i j‖ ^ p.toReal) ^ (1 / p.toReal) := by
  have hp_pos : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le hpq.one_le_left).ne' hpq.ne_top
  rw [lp.norm_eq_tsum_rpow hp_pos]
  have happly : ∀ (s : Finset ℕ+) (j : ℕ+),
      (∑ i ∈ s, h i • a i) j = ∑ i ∈ s, h i * a i j := by
    intro s j
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, lp.coeFn_add, Pi.add_apply, ih,
        lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  simp_rw [happly]

private lemma norm_linearCombination_le_of_prefix {p : ℝ≥0∞} {M : ℝ}
    {a : ℕ+ → lp (α := ℕ+) (fun _ ↦ 𝕜) p} {b : ℕ+ → 𝕜}
    (hb : ∀ (r : ℕ+) (h : ℕ+ → 𝕜),
      ‖∑ i ∈ Finset.Icc 1 r, h i * b i‖ ≤ M * ‖∑ i ∈ Finset.Icc 1 r, h i • a i‖)
    (c : ℕ+ →₀ 𝕜) :
    ‖Finsupp.linearCombination 𝕜 b c‖ ≤ M * ‖Finsupp.linearCombination 𝕜 a c‖ := by
  obtain ⟨r, hr⟩ : ∃ r : ℕ+, c.support ⊆ Finset.Icc 1 r := by
    by_cases hne : c.support.Nonempty
    · refine ⟨c.support.max' hne, fun i hi ↦ ?_⟩
      exact Finset.mem_Icc.mpr ⟨one_le, c.support.le_max' i hi⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, by simp [hne]⟩
  have hsum_b : Finsupp.linearCombination 𝕜 b c = ∑ i ∈ Finset.Icc 1 r, c i * b i := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    simp_rw [smul_eq_mul]
    exact Finset.sum_subset hr fun i _ hi ↦ by simp [Finsupp.notMem_support_iff.mp hi]
  have hsum_a : Finsupp.linearCombination 𝕜 a c = ∑ i ∈ Finset.Icc 1 r, c i • a i := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    exact Finset.sum_subset hr fun i _ hi ↦ by simp [Finsupp.notMem_support_iff.mp hi]
  rw [hsum_b, hsum_a]
  exact hb r c

/-- **Riesz–Abian–Eslami theorem** (`ℓ^p`-norm form): for a conjugate pair `(p, q)`, `M > 0`,
coefficient rows `a : ℕ+ → ℓ^p(ℕ+, 𝕜)`, and target values `b : ℕ+ → 𝕜`, uniform `M`-bounded
solvability of every finite prefix `{1, …, r}` is equivalent both to the Riesz linear-combination
inequality `‖∑_{i=1}^r h_i b_i‖ ≤ M ‖∑_{i=1}^r h_i • a_i‖` for all `h : ℕ+ → 𝕜` and to existence
of a global solution `x ∈ ℓ^q(ℕ+, 𝕜)` with `‖x‖ ≤ M`. -/
theorem riesz_abian_eslami_norm_tfae {p q : ℝ≥0∞} (hpq : ENNReal.IsConjugatePair p q) {M : ℝ}
    (hM : 0 < M) (a : ℕ+ → lp (α := ℕ+) (fun _ ↦ 𝕜) p) (b : ℕ+ → 𝕜) :
    List.TFAE
      [∀ r : ℕ+, ∃ x : lp (α := ℕ+) (fun _ ↦ 𝕜) q,
          ‖x‖ ≤ M ∧ ∀ i ∈ Finset.Icc 1 r, lp.pairing (a i) x = b i,
       ∀ (r : ℕ+) (h : ℕ+ → 𝕜),
          ‖∑ i ∈ Finset.Icc 1 r, h i * b i‖ ≤ M * ‖∑ i ∈ Finset.Icc 1 r, h i • a i‖,
       ∃ x : lp (α := ℕ+) (fun _ ↦ 𝕜) q,
          ‖x‖ ≤ M ∧ ∀ i : ℕ+, lp.pairing (a i) x = b i] := by
  have : Fact (1 ≤ p) := ⟨hpq.one_le_left⟩
  tfae_have 1 → 2 := by
    intro ha r h
    obtain ⟨x, hx_norm, hx_eq⟩ := ha r
    have hcomb : ∑ i ∈ Finset.Icc 1 r, h i * b i =
        lp.pairing (∑ i ∈ Finset.Icc 1 r, h i • a i) x := by
      rw [lp.pairing_sum_left hpq]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [lp.pairing_smul_left, hx_eq i hi]
    calc
      ‖∑ i ∈ Finset.Icc 1 r, h i * b i‖
          = ‖lp.pairing (∑ i ∈ Finset.Icc 1 r, h i • a i) x‖ := congrArg norm hcomb
      _ ≤ ‖∑ i ∈ Finset.Icc 1 r, h i • a i‖ * ‖x‖ := lp.norm_pairing_le hpq _ x
      _ ≤ ‖∑ i ∈ Finset.Icc 1 r, h i • a i‖ * M := by gcongr
      _ = M * ‖∑ i ∈ Finset.Icc 1 r, h i • a i‖ := mul_comm _ _
  tfae_have 2 → 3 := by
    intro hb
    have : Fact (1 ≤ q) := ⟨hpq.one_le_right⟩
    have : q.HolderConjugate p := hpq.holderConjugate.symm
    let La : (ℕ+ →₀ 𝕜) →ₗ[𝕜] lp (α := ℕ+) (fun _ ↦ 𝕜) p := Finsupp.linearCombination 𝕜 a
    let Lb : (ℕ+ →₀ 𝕜) →ₗ[𝕜] 𝕜 := Finsupp.linearCombination 𝕜 b
    have hbound : ∀ c : ℕ+ →₀ 𝕜, ‖Lb c‖ ≤ M * ‖La c‖ :=
      norm_linearCombination_le_of_prefix hb
    have hker : LinearMap.ker La ≤ LinearMap.ker Lb := by
      intro c hc
      rw [LinearMap.mem_ker] at hc ⊢
      have hc0 : ‖Lb c‖ ≤ 0 := by simpa [hc] using hbound c
      exact norm_le_zero_iff.mp hc0
    let W := LinearMap.range La
    let fLin : W →ₗ[𝕜] 𝕜 :=
      (Submodule.liftQ (LinearMap.ker La) Lb hker).comp La.quotKerEquivRange.symm.toLinearMap
    have hfLin_apply : ∀ c : ℕ+ →₀ 𝕜, fLin (La.rangeRestrict c) = Lb c := by
      intro c
      have hmk : La.rangeRestrict c = La.quotKerEquivRange (Submodule.Quotient.mk c) :=
        Subtype.ext (La.quotKerEquivRange_apply_mk c).symm
      have hsymm : La.quotKerEquivRange.symm (La.rangeRestrict c) = Submodule.Quotient.mk c :=
        La.quotKerEquivRange.symm_apply_eq.mpr hmk
      simp [fLin, hsymm]
    have hfLin_bound : ∀ w : W, ‖fLin w‖ ≤ M * ‖w‖ := by
      rintro ⟨y, c, rfl⟩
      have hrc : (⟨La c, ⟨c, rfl⟩⟩ : W) = La.rangeRestrict c := rfl
      rw [hrc, hfLin_apply]
      exact hbound c
    let f₀ : StrongDual 𝕜 W := fLin.mkContinuous M hfLin_bound
    have hf₀_norm : ‖f₀‖ ≤ M := fLin.mkContinuous_norm_le hM.le hfLin_bound
    obtain ⟨F, hF_ext, hF_norm⟩ := exists_extension_norm_eq W f₀
    let x : lp (α := ℕ+) (fun _ ↦ 𝕜) q := (lp.dualEquiv 𝕜 ℕ+ q p hpq.ne_top).symm F
    refine ⟨x, ?_, fun i ↦ ?_⟩
    · rw [LinearIsometryEquiv.norm_map, hF_norm]
      exact hf₀_norm
    · have hFx : F (a i) = b i := by
        let ci : ℕ+ →₀ 𝕜 := Finsupp.single i 1
        have hLa : La ci = a i := by simp [La, ci]
        have hLb : Lb ci = b i := by simp [Lb, ci]
        have hw : (⟨a i, ⟨ci, hLa⟩⟩ : W) = La.rangeRestrict ci := Subtype.ext hLa.symm
        calc
          F (a i) = F (⟨a i, ⟨ci, hLa⟩⟩ : W) := rfl
          _ = f₀ (⟨a i, ⟨ci, hLa⟩⟩ : W) := hF_ext _
          _ = fLin (La.rangeRestrict ci) := by rw [hw]; rfl
          _ = Lb ci := hfLin_apply ci
          _ = b i := hLb
      have hdual : lp.dualEquiv 𝕜 ℕ+ q p hpq.ne_top x (a i) = F (a i) :=
        DFunLike.congr_fun ((lp.dualEquiv 𝕜 ℕ+ q p hpq.ne_top).apply_symm_apply F) (a i)
      rw [lp.dualEquiv_apply] at hdual
      rw [lp.pairing_def, ← hFx, ← hdual]
      exact tsum_congr fun j ↦ mul_comm (a i j) (x j)
  tfae_have 3 → 1 := fun ⟨x, hx_norm, hx⟩ r ↦ ⟨x, hx_norm, fun i _ ↦ hx i⟩
  tfae_finish

/-- **Riesz–Abian–Eslami theorem** (explicit series form): for any conjugate pair `(p, q)` (which
satisfies `1 ≤ p < ∞`), `M > 0`, `a : ℕ+ → ℓ^p(ℕ+, 𝕜)`, and `b : ℕ+ → 𝕜`, the following are
equivalent:
1. every finite prefix `{1, …, r}` has a solution `x ∈ ℓ^q(ℕ+, 𝕜)` with `‖x‖ ≤ M`;
2. `‖∑_{i=1}^r h_i b_i‖ ≤ M (∑'_{j=1}^∞ ‖∑_{i=1}^r h_i a_{i, j}‖^p)^{1/p}` for all `r : ℕ+` and
   `h : ℕ+ → 𝕜`;
3. the full infinite system has a solution `x ∈ ℓ^q(ℕ+, 𝕜)` with `‖x‖ ≤ M`. -/
theorem riesz_abian_eslami_tfae {p q : ℝ≥0∞} (hpq : ENNReal.IsConjugatePair p q) {M : ℝ}
    (hM : 0 < M) (a : ℕ+ → lp (α := ℕ+) (fun _ ↦ 𝕜) p) (b : ℕ+ → 𝕜) :
    List.TFAE
      [∀ r : ℕ+, ∃ x : lp (α := ℕ+) (fun _ ↦ 𝕜) q,
          ‖x‖ ≤ M ∧ ∀ i ∈ Finset.Icc 1 r, lp.pairing (a i) x = b i,
       ∀ (r : ℕ+) (h : ℕ+ → 𝕜),
          ‖∑ i ∈ Finset.Icc 1 r, h i * b i‖ ≤
            M * (∑' j : ℕ+, ‖∑ i ∈ Finset.Icc 1 r, h i * a i j‖ ^ p.toReal) ^ (1 / p.toReal),
       ∃ x : lp (α := ℕ+) (fun _ ↦ 𝕜) q,
          ‖x‖ ≤ M ∧ ∀ i : ℕ+, lp.pairing (a i) x = b i] := by
  simp_rw [← norm_sum_smul_eq_tsum_rpow hpq a]
  exact riesz_abian_eslami_norm_tfae hpq hM a b

end RieszAbianEslami

/-- Real-scalar specialization of the Riesz–Abian–Eslami theorem: for a conjugate pair `(p, q)`,
`M > 0`, real coefficient rows `a : ℕ+ → ℓ^p(ℕ+, ℝ)`, and real constants `b : ℕ+ → ℝ`, uniform
`M`-bounded finite-prefix solvability, the real scalar inequality
`|∑_{i=1}^r h_i b_i| ≤ M (∑'_{j=1}^∞ |∑_{i=1}^r h_i a_{i, j}|^p)^{1/p}` for `h : ℕ+ → ℝ`, and
`M`-bounded global solvability in `ℓ^q(ℕ+, ℝ)` are equivalent. -/
theorem riesz_abian_eslami_real_tfae {p q : ℝ≥0∞} (hpq : ENNReal.IsConjugatePair p q) {M : ℝ}
    (hM : 0 < M) (a : ℕ+ → lp (α := ℕ+) (fun _ ↦ ℝ) p) (b : ℕ+ → ℝ) :
    List.TFAE
      [∀ r : ℕ+, ∃ x : lp (α := ℕ+) (fun _ ↦ ℝ) q,
          ‖x‖ ≤ M ∧ ∀ i ∈ Finset.Icc 1 r, lp.pairing (a i) x = b i,
       ∀ (r : ℕ+) (h : ℕ+ → ℝ),
          |∑ i ∈ Finset.Icc 1 r, h i * b i| ≤
            M * (∑' j : ℕ+, |∑ i ∈ Finset.Icc 1 r, h i * a i j| ^ p.toReal) ^ (1 / p.toReal),
       ∃ x : lp (α := ℕ+) (fun _ ↦ ℝ) q,
          ‖x‖ ≤ M ∧ ∀ i : ℕ+, lp.pairing (a i) x = b i] := by
  simpa only [Real.norm_eq_abs] using riesz_abian_eslami_tfae hpq hM a b

/-- Counterexample over `ℂ` to restricting Riesz's scalar multipliers `h` to `ℝ`: for the
conjugate pair `(2, 2)` and bound `M = 1`, setting `a 1 = e_1`, `b 1 = 1`, `a 2 = i e_1`,
`b 2 = -i`, and `0` for `i ≥ 3` satisfies the real-scalar inequality for all `r : ℕ+` and
`h : ℕ+ → ℝ`, yet admits neither finite-prefix solutions (already at `r = 2`) nor a global
solution in `ℓ^2(ℕ+, ℂ)`. -/
theorem riesz_real_scalars_counterexample_complex :
    ∃ (a : ℕ+ → lp (α := ℕ+) (fun _ ↦ ℂ) 2) (b : ℕ+ → ℂ),
      (∀ (r : ℕ+) (h : ℕ+ → ℝ),
        ‖∑ i ∈ Finset.Icc 1 r, (h i : ℂ) * b i‖ ≤
          (1 : ℝ) * (∑' j : ℕ+, ‖∑ i ∈ Finset.Icc 1 r, (h i : ℂ) * a i j‖ ^
            (2 : ℝ≥0∞).toReal) ^ (1 / (2 : ℝ≥0∞).toReal)) ∧
      ¬ (∀ r : ℕ+, ∃ x : lp (α := ℕ+) (fun _ ↦ ℂ) 2,
          ‖x‖ ≤ 1 ∧ ∀ i ∈ Finset.Icc 1 r, lp.pairing (a i) x = b i) ∧
      ¬ (∃ x : lp (α := ℕ+) (fun _ ↦ ℂ) 2,
          ‖x‖ ≤ 1 ∧ ∀ i : ℕ+, lp.pairing (a i) x = b i) := by
  let a : ℕ+ → lp (α := ℕ+) (fun _ ↦ ℂ) 2 := fun i ↦
    if i = 1 then lp.single 2 1 1 else if i = 2 then lp.single 2 1 Complex.I else 0
  let b : ℕ+ → ℂ := fun i ↦
    if i = 1 then 1 else if i = 2 then -Complex.I else 0
  have hb_conj : ∀ i : ℕ+, b i = starRingEnd ℂ (a i 1) := by
    intro i
    by_cases h1 : i = 1
    · simp [a, b, h1]
    · by_cases h2 : i = 2
      · simp [a, b, h2]
      · simp [a, b, h1, h2]
  have ha_zero : ∀ (i j : ℕ+), j ≠ 1 → a i j = 0 := by
    intro i j hj
    by_cases h1 : i = 1
    · simp [a, h1, Pi.single_eq_of_ne hj]
    · by_cases h2 : i = 2
      · simp [a, h2, Pi.single_eq_of_ne hj]
      · simp [a, h1, h2]
  have hno2 : ¬ ∃ x : lp (α := ℕ+) (fun _ ↦ ℂ) 2,
      lp.pairing (a 1) x = b 1 ∧ lp.pairing (a 2) x = b 2 := by
    rintro ⟨x, hx1, hx2⟩
    have h1 : x 1 = 1 := by simpa [a, b] using hx1
    have h2 : Complex.I * x 1 = -Complex.I := by
      have hne : (2 : ℕ+) ≠ 1 := by decide
      simpa [a, b, hne] using hx2
    rw [h1, mul_one] at h2
    have him := congrArg Complex.im h2
    norm_num at him
  refine ⟨a, b, ?_, ?_, ?_⟩
  · intro r h
    have htwo : (2 : ℝ≥0∞).toReal = 2 := rfl
    rw [htwo, one_mul, tsum_eq_single (1 : ℕ+)]
    · rw [← Real.rpow_mul (norm_nonneg _), show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
      have hsum : ∑ i ∈ Finset.Icc 1 r, (h i : ℂ) * b i =
          starRingEnd ℂ (∑ i ∈ Finset.Icc 1 r, (h i : ℂ) * a i 1) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_mul, Complex.conj_ofReal, hb_conj i]
      rw [hsum, RCLike.norm_conj]
    · intro j hj
      have hsum0 : ∑ i ∈ Finset.Icc 1 r, (h i : ℂ) * a i j = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp [ha_zero i j hj]
      simp [hsum0]
  · intro hall
    obtain ⟨x, _, hx⟩ := hall 2
    exact hno2 ⟨x, hx 1 (by decide), hx 2 (by decide)⟩
  · rintro ⟨x, _, hx⟩
    exact hno2 ⟨x, hx 1, hx 2⟩

/-- Over `ℂ`, the literal real-multiplier statement of the Riesz–Abian–Eslami equivalence fails
even when all remaining hypotheses (`ENNReal.IsConjugatePair p q` and `0 < M`) hold. -/
theorem not_riesz_real_scalars_tfae_complex :
    ¬ ∀ (p q : ℝ≥0∞), ENNReal.IsConjugatePair p q → ∀ {M : ℝ}, 0 < M →
      ∀ (a : ℕ+ → lp (α := ℕ+) (fun _ ↦ ℂ) p) (b : ℕ+ → ℂ),
        List.TFAE
          [∀ r : ℕ+, ∃ x : lp (α := ℕ+) (fun _ ↦ ℂ) q,
              ‖x‖ ≤ M ∧ ∀ i ∈ Finset.Icc 1 r, lp.pairing (a i) x = b i,
           ∀ (r : ℕ+) (h : ℕ+ → ℝ),
              ‖∑ i ∈ Finset.Icc 1 r, (h i : ℂ) * b i‖ ≤
                M * (∑' j : ℕ+, ‖∑ i ∈ Finset.Icc 1 r, (h i : ℂ) * a i j‖ ^ p.toReal) ^
                  (1 / p.toReal),
           ∃ x : lp (α := ℕ+) (fun _ ↦ ℂ) q,
              ‖x‖ ≤ M ∧ ∀ i : ℕ+, lp.pairing (a i) x = b i] := by
  intro hall
  obtain ⟨a, b, hb_ineq, _, hno_global⟩ := riesz_real_scalars_counterexample_complex
  have htfae := hall 2 2 ENNReal.isConjugatePair_two_two zero_lt_one a b
  exact hno_global ((htfae.out 2 3).mp hb_ineq)

/-! ### Section 1: Helly's unbounded-norm sharpness counterexample -/

section Helly

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The `i`-th upper-triangular coefficient row of Helly's linear system associated to
`a ∈ ℓ^p(ℕ+, 𝕜)`, with `j`-th coordinate equal to `a j` for `i ≤ j` and `0` for `j < i`,
representing the linear functional `L_i(x) = ∑'_{j ≥ i} a_j x_j`. -/
def hellyRow {p : ℝ≥0∞}
    (a : lp (α := ℕ+) (fun _ ↦ 𝕜) p) (i : ℕ+) : lp (α := ℕ+) (fun _ ↦ 𝕜) p :=
  ⟨fun j ↦ if i ≤ j then a j else 0, (lp.memℓp a).mono' fun j ↦ by split_ifs <;> simp⟩

/-- Definitional unfolding of `lp.hellyRow`. -/
theorem hellyRow_def {p : ℝ≥0∞} (a : lp (α := ℕ+) (fun _ ↦ 𝕜) p) (i : ℕ+) :
    lp.hellyRow a i =
      ⟨fun j ↦ if i ≤ j then a j else 0,
        (lp.memℓp a).mono' fun j ↦ by split_ifs <;> simp⟩ := by
  rfl

@[simp, grind =]
theorem hellyRow_apply {p : ℝ≥0∞} (a : lp (α := ℕ+) (fun _ ↦ 𝕜) p) (i j : ℕ+) :
    lp.hellyRow a i j = if i ≤ j then a j else 0 := by rfl

/-- Helly's explicit single-coordinate solution `x_r = (a r)⁻¹ e_r ∈ ℓ^q(ℕ+, 𝕜)` to the first `r`
equations `{L_i(x) = 1 : 1 ≤ i ≤ r}` of the triangular system. -/
noncomputable def hellyWitness {p : ℝ≥0∞} (q : ℝ≥0∞)
    (a : lp (α := ℕ+) (fun _ ↦ 𝕜) p) (r : ℕ+) : lp (α := ℕ+) (fun _ ↦ 𝕜) q :=
  lp.single q r (a r)⁻¹

/-- Definitional unfolding of `lp.hellyWitness`. -/
theorem hellyWitness_def {p : ℝ≥0∞} (q : ℝ≥0∞) (a : lp (α := ℕ+) (fun _ ↦ 𝕜) p) (r : ℕ+) :
    lp.hellyWitness q a r = lp.single q r (a r)⁻¹ := by rfl

@[simp, grind =]
theorem hellyWitness_apply {p : ℝ≥0∞} (q : ℝ≥0∞) (a : lp (α := ℕ+) (fun _ ↦ 𝕜) p) (r j : ℕ+) :
    lp.hellyWitness q a r j = if j = r then (a r)⁻¹ else 0 := by
  rw [hellyWitness_def, lp.single_apply, Pi.single_apply]

/-- For `i ≤ r` and `a r ≠ 0`, `lp.hellyWitness q a r` solves `(hellyRow a i, x_r) = 1`. -/
theorem pairing_hellyRow_hellyWitness {p q : ℝ≥0∞} {a : lp (α := ℕ+) (fun _ ↦ 𝕜) p}
    {i r : ℕ+} (ha : a r ≠ 0) (hir : i ≤ r) :
    lp.pairing (lp.hellyRow a i) (lp.hellyWitness q a r) = 1 := by
  rw [hellyWitness_def, lp.pairing_single_right, hellyRow_apply, ite_eq_left hir,
    mul_inv_cancel₀ ha]

/-- For any conjugate pair `(p, q)`, the `ℓ^q` norm of `lp.hellyWitness q a r` equals `‖a r‖⁻¹`. -/
@[simp]
theorem norm_hellyWitness {p q : ℝ≥0∞} (hpq : ENNReal.IsConjugatePair p q)
    (a : lp (α := ℕ+) (fun _ ↦ 𝕜) p) (r : ℕ+) :
    ‖lp.hellyWitness q a r‖ = ‖a r‖⁻¹ := by
  rw [hellyWitness_def, lp.norm_single (zero_lt_one.trans hpq.one_lt_right), norm_inv]

private lemma pnat_lt_add_one (m : ℕ+) : m < m + 1 :=
  show (m : ℕ) < (m : ℕ) + 1 from Nat.lt_succ_self _

private lemma tendsto_Ico_one_atTop :
    Filter.Tendsto (fun r : ℕ+ ↦ Finset.Ico 1 r) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro s
  rw [Filter.eventually_atTop]
  by_cases hs : s.Nonempty
  · refine ⟨s.max' hs + 1, fun r hr j hj ↦ Finset.mem_Ico.mpr ⟨one_le, ?_⟩⟩
    have hj_le : j ≤ s.max' hs := s.le_max' j hj
    exact lt_of_le_of_lt hj_le (lt_of_lt_of_le (pnat_lt_add_one _) hr)
  · rw [Finset.not_nonempty_iff_eq_empty] at hs
    exact ⟨1, fun r _ ↦ by simp [hs]⟩

private lemma pnat_atTop_le_cofinite : (Filter.atTop : Filter ℕ+) ≤ Filter.cofinite := by
  intro s hs
  rw [Filter.mem_cofinite] at hs
  rw [Filter.mem_atTop_sets]
  classical
  let fs := hs.toFinset
  by_cases hne : fs.Nonempty
  · refine ⟨fs.max' hne + 1, fun r hr ↦ ?_⟩
    by_contra hnot
    have hmem : r ∈ fs := hs.mem_toFinset.mpr hnot
    have hle : r ≤ fs.max' hne := fs.le_max' r hmem
    exact (not_lt_of_ge hle) (lt_of_lt_of_le (pnat_lt_add_one _) hr)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, fun r _ ↦ ?_⟩
    by_contra hnot
    have hmem : r ∈ fs := hs.mem_toFinset.mpr hnot
    simp [hne] at hmem

/-- When `(p, q)` is a conjugate pair and `a ∈ ℓ^p(ℕ+, 𝕜)` has `a j ≠ 0` for all `j`, the norms
`‖lp.hellyWitness q a r‖ = ‖a r‖⁻¹` tend to `+∞` as `r → ∞`. -/
theorem tendsto_norm_hellyWitness_atTop {p q : ℝ≥0∞} (hpq : ENNReal.IsConjugatePair p q)
    {a : lp (α := ℕ+) (fun _ ↦ 𝕜) p} (ha : ∀ j : ℕ+, a j ≠ 0) :
    Filter.Tendsto (fun r : ℕ+ ↦ ‖lp.hellyWitness q a r‖) Filter.atTop Filter.atTop := by
  have : Fact (1 ≤ p) := ⟨hpq.one_le_left⟩
  have hsingle_zero :
      Filter.Tendsto (fun r : ℕ+ ↦ lp.single p r (a r)) Filter.atTop (nhds 0) :=
    (lp.hasSum_single hpq.ne_top a).summable.tendsto_cofinite_zero.mono_left pnat_atTop_le_cofinite
  have hnorm_zero : Filter.Tendsto (fun r : ℕ+ ↦ ‖a r‖) Filter.atTop (nhds 0) := by
    have h := Filter.Tendsto.norm hsingle_zero
    simp_rw [lp.norm_single (zero_lt_one.trans_le hpq.one_le_left), norm_zero] at h
    exact h
  have hnhdsGT :
      Filter.Tendsto (fun r : ℕ+ ↦ ‖a r‖) Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hnorm_zero, Filter.Eventually.of_forall fun r ↦ norm_pos_iff.mpr (ha r)⟩
  simpa only [Function.comp_def, norm_hellyWitness hpq a] using
    tendsto_inv_nhdsGT_zero.comp hnhdsGT

/-- Every finite subset `S` of equations in Helly's triangular system `{L_i(x) = 1 : i ∈ S}` has
an exact solution in `ℓ^q(ℕ+, 𝕜)` whenever `a j ≠ 0` for all `j : ℕ+`. -/
theorem helly_finite_solvable {p : ℝ≥0∞} (q : ℝ≥0∞) {a : lp (α := ℕ+) (fun _ ↦ 𝕜) p}
    (ha : ∀ j : ℕ+, a j ≠ 0) (S : Finset ℕ+) :
    ∃ x : lp (α := ℕ+) (fun _ ↦ 𝕜) q, ∀ i ∈ S, lp.pairing (lp.hellyRow a i) x = 1 := by
  by_cases hS : S.Nonempty
  · refine ⟨lp.hellyWitness q a (S.max' hS), fun i hi ↦ ?_⟩
    exact pairing_hellyRow_hellyWitness (ha (S.max' hS)) (S.le_max' i hi)
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    exact ⟨0, by simp [hS]⟩

/-- Lower norm bound for any solution of the `r`-th Helly equation: if `(hellyRow a r, x) = 1` for
a conjugate pair `(p, q)`, then `(‖hellyRow a r‖)⁻¹ ≤ ‖x‖`. -/
theorem helly_norm_ge_inv_tail {p q : ℝ≥0∞} (hpq : ENNReal.IsConjugatePair p q)
    {a : lp (α := ℕ+) (fun _ ↦ 𝕜) p} {r : ℕ+} {x : lp (α := ℕ+) (fun _ ↦ 𝕜) q}
    (hx : lp.pairing (lp.hellyRow a r) x = 1) :
    (‖lp.hellyRow a r‖)⁻¹ ≤ ‖x‖ := by
  have h1 : 1 ≤ ‖lp.hellyRow a r‖ * ‖x‖ := by
    have hle := lp.norm_pairing_le hpq (lp.hellyRow a r) x
    rwa [hx, norm_one] at hle
  have hrow_pos : 0 < ‖lp.hellyRow a r‖ := by
    rcases (lp.norm_nonneg' (lp.hellyRow a r)).eq_or_lt with h0 | hpos
    · exfalso
      rw [← h0, zero_mul] at h1
      linarith
    · exact hpos
  exact (inv_le_iff_one_le_mul₀' hrow_pos).mpr h1

/-- Because `a ∈ ℓ^p(ℕ+, 𝕜)` and `p < ∞` for any conjugate pair `(p, q)`, the tail norms
`‖lp.hellyRow a r‖` converge to `0` as `r → ∞`. -/
theorem tendsto_norm_hellyRow_zero {p q : ℝ≥0∞} (hpq : ENNReal.IsConjugatePair p q)
    (a : lp (α := ℕ+) (fun _ ↦ 𝕜) p) :
    Filter.Tendsto (fun r : ℕ+ ↦ ‖lp.hellyRow a r‖) Filter.atTop (nhds 0) := by
  have : Fact (1 ≤ p) := ⟨hpq.one_le_left⟩
  have hrow_eq : ∀ r : ℕ+,
      lp.hellyRow a r = a - ∑ i ∈ Finset.Ico 1 r, lp.single p i (a i) := by
    intro r
    ext j
    have hsum_j : (∑ i ∈ Finset.Ico 1 r, lp.single p i (a i)) j =
        if j < r then a j else 0 := by
      have hsub : ∀ s : Finset ℕ+,
          (∑ i ∈ s, lp.single p i (a i)) j = if j ∈ s then a j else 0 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert i s hi ih =>
          rw [Finset.sum_insert hi, lp.coeFn_add, Pi.add_apply, ih, lp.coeFn_single,
            Pi.single_apply]
          by_cases hji : j = i
          · subst hji
            simp [hi]
          · simp [hji]
      rw [hsub]
      simp [Finset.mem_Ico, one_le]
    rw [hellyRow_apply, lp.coeFn_sub, Pi.sub_apply, hsum_j]
    by_cases hrj : r ≤ j
    · rw [ite_eq_left hrj, ite_eq_right (not_lt_of_ge hrj), sub_zero]
    · rw [ite_eq_right hrj, ite_eq_left (lt_of_not_ge hrj), sub_self]
  have hsum_tendsto :
      Filter.Tendsto (fun r : ℕ+ ↦ ∑ i ∈ Finset.Ico 1 r, lp.single p i (a i))
        Filter.atTop (nhds a) :=
    (lp.hasSum_single hpq.ne_top a).comp tendsto_Ico_one_atTop
  have hdiff_tendsto :
      Filter.Tendsto (fun r : ℕ+ ↦ lp.hellyRow a r) Filter.atTop (nhds 0) := by
    have hsub := (tendsto_const_nhds (x := a)).sub hsum_tendsto
    rw [sub_self] at hsub
    exact hsub.congr fun r ↦ (hrow_eq r).symm
  simpa using hdiff_tendsto.norm

/-- Any sequence `x : ℕ+ → ℓ^q(ℕ+, 𝕜)` such that `x r` solves the first `r` equations
`{L_i(x r) = 1 : 1 ≤ i ≤ r}` of Helly's triangular system satisfies `‖x r‖ → +∞` as `r → ∞`. -/
theorem helly_solutions_unbounded {p q : ℝ≥0∞} (hpq : ENNReal.IsConjugatePair p q)
    {a : lp (α := ℕ+) (fun _ ↦ 𝕜) p} {x : ℕ+ → lp (α := ℕ+) (fun _ ↦ 𝕜) q}
    (hx : ∀ r : ℕ+, ∀ i ∈ Finset.Icc 1 r, lp.pairing (lp.hellyRow a i) (x r) = 1) :
    Filter.Tendsto (fun r : ℕ+ ↦ ‖x r‖) Filter.atTop Filter.atTop := by
  have hxr : ∀ r : ℕ+, lp.pairing (lp.hellyRow a r) (x r) = 1 := fun r ↦
    hx r r (Finset.mem_Icc.mpr ⟨one_le, le_rfl⟩)
  have hpos : ∀ r : ℕ+, 0 < ‖lp.hellyRow a r‖ := by
    intro r
    have h1 : 1 ≤ ‖lp.hellyRow a r‖ * ‖x r‖ := by
      have hle := lp.norm_pairing_le hpq (lp.hellyRow a r) (x r)
      rwa [hxr r, norm_one] at hle
    rcases (lp.norm_nonneg' (lp.hellyRow a r)).eq_or_lt with h0 | hp'
    · exfalso
      rw [← h0, zero_mul] at h1
      linarith
    · exact hp'
  have hinv_top :
      Filter.Tendsto (fun r : ℕ+ ↦ (‖lp.hellyRow a r‖)⁻¹) Filter.atTop Filter.atTop := by
    simpa only [Function.comp_def] using
      tendsto_inv_nhdsGT_zero.comp
        (tendsto_nhdsWithin_iff.mpr
          ⟨tendsto_norm_hellyRow_zero hpq a, Filter.Eventually.of_forall hpos⟩)
  exact Filter.tendsto_atTop_mono (fun r ↦ helly_norm_ge_inv_tail hpq (hxr r)) hinv_top

/-- Subtracting consecutive Helly equations `(hellyRow a i, x) = (hellyRow a (i + 1), x)` forces
`x i = 0` whenever `a i ≠ 0`. -/
theorem apply_eq_zero_of_hellyRow_eq {p q : ℝ≥0∞} (hpq : ENNReal.IsConjugatePair p q)
    {a : lp (α := ℕ+) (fun _ ↦ 𝕜) p} {x : lp (α := ℕ+) (fun _ ↦ 𝕜) q} {i : ℕ+}
    (ha : a i ≠ 0) (heq : lp.pairing (lp.hellyRow a i) x = lp.pairing (lp.hellyRow a (i + 1)) x) :
    x i = 0 := by
  have : Fact (1 ≤ p) := ⟨hpq.one_le_left⟩
  have hdiff_row : lp.hellyRow a i - lp.hellyRow a (i + 1) = lp.single p i (a i) := by
    ext j
    simp only [lp.coeFn_sub, Pi.sub_apply, hellyRow_apply, lp.coeFn_single, Pi.single_apply]
    rcases lt_trichotomy j i with hlt | hji | hgt
    · have h1 : ¬ i ≤ j := not_le_of_gt hlt
      have h2 : ¬ i + 1 ≤ j := not_le_of_gt (lt_trans hlt (pnat_lt_add_one i))
      simp [h1, h2, hlt.ne]
    · subst hji
      have h2 : ¬ j + 1 ≤ j := not_le_of_gt (pnat_lt_add_one j)
      simp [h2]
    · have h1 : i ≤ j := hgt.le
      have h2 : i + 1 ≤ j := PNat.add_one_le_iff.mpr hgt
      simp [h1, h2, hgt.ne']
  have hmul : a i * x i = 0 := by
    rw [← lp.pairing_single_left i (a i) x, ← hdiff_row, lp.pairing_sub_left hpq, heq, sub_self]
  exact (mul_eq_zero.mp hmul).resolve_left ha

/-- Helly's infinite triangular system `{L_i(x) = 1 : i ∈ ℕ+}` has no solution in `ℓ^q(ℕ+, 𝕜)` when
`(p, q)` is a conjugate pair and `a j ≠ 0` for all `j : ℕ+`. -/
theorem helly_no_global_solution {p q : ℝ≥0∞} (hpq : ENNReal.IsConjugatePair p q)
    {a : lp (α := ℕ+) (fun _ ↦ 𝕜) p} (ha : ∀ j : ℕ+, a j ≠ 0) :
    ¬ ∃ x : lp (α := ℕ+) (fun _ ↦ 𝕜) q, ∀ i : ℕ+, lp.pairing (lp.hellyRow a i) x = 1 := by
  rintro ⟨x, hx⟩
  have hx_zero : x = 0 := by
    ext i
    exact apply_eq_zero_of_hellyRow_eq hpq (ha i) ((hx i).trans (hx (i + 1)).symm)
  have h1 := hx 1
  rw [hx_zero, lp.pairing_zero_right] at h1
  exact zero_ne_one h1

/-- For every `1 ≤ p`, `ℓ^p(ℕ+, 𝕜)` contains a sequence `a` with `a j ≠ 0` for all `j : ℕ+`
(namely `a j = (2 : 𝕜)⁻¹ ^ (j : ℕ)`), witnessing that Helly's hypotheses are non-vacuous. -/
theorem exists_forall_ne_zero {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ∃ a : lp (α := ℕ+) (fun _ ↦ 𝕜) p, ∀ j : ℕ+, a j ≠ 0 := by
  have hmem1 : Memℓp (fun j : ℕ+ ↦ (2 : 𝕜)⁻¹ ^ (j : ℕ)) 1 := by
    apply memℓp_gen
    have hnorm : (fun j : ℕ+ ↦ ‖(2 : 𝕜)⁻¹ ^ (j : ℕ)‖ ^ (1 : ℝ≥0∞).toReal) =
        fun j : ℕ+ ↦ ((1 : ℝ) / 2) ^ (j : ℕ) := by
      ext j
      simp [one_div]
    rw [hnorm]
    exact summable_geometric_two.comp_injective PNat.coe_injective
  refine ⟨⟨fun j ↦ (2 : 𝕜)⁻¹ ^ (j : ℕ), hmem1.of_exponent_ge hp⟩, fun j ↦ ?_⟩
  exact pow_ne_zero _ (inv_ne_zero two_ne_zero)

end Helly

end lp

/-! ### Section 1: Failure of the approximate-to-exact paradigm over `ℚ` -/

/-- For any family `b : I → ℝ` and any `ε > 0`, the system `{x i = b i : i ∈ I}` admits a uniform
`ε`-approximate rational solution `x : I → ℚ` with `|(x i : ℝ) - b i| ≤ ε` for all `i : I`. -/
theorem rational_approx_solvable {I : Type*} (b : I → ℝ) :
    ∀ ε : ℝ, 0 < ε → ∃ x : I → ℚ, ∀ i : I, |(x i : ℝ) - b i| ≤ ε := by
  intro ε hε
  have hex : ∀ i : I, ∃ q : ℚ, |(q : ℝ) - b i| ≤ ε := fun i ↦ by
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (by linarith : b i - ε < b i + ε)
    exact ⟨q, abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩⟩
  exact ⟨fun i ↦ (hex i).choose, fun i ↦ (hex i).choose_spec⟩

/-- If `|b i| ≤ M` for all `i : I`, then for every `ε > 0` there exists a rational family
`x : I → ℚ` satisfying both `|(x i : ℝ)| ≤ M` and `|(x i : ℝ) - b i| ≤ ε` for all `i : I`. -/
theorem rational_approx_solvable_abs_le {I : Type*} (b : I → ℝ) {M : ℝ}
    (hbM : ∀ i : I, |b i| ≤ M) :
    ∀ ε : ℝ, 0 < ε → ∃ x : I → ℚ, (∀ i : I, |(x i : ℝ)| ≤ M) ∧
      ∀ i : I, |(x i : ℝ) - b i| ≤ ε := by
  intro ε hε
  have hex : ∀ i : I, ∃ q : ℚ, |(q : ℝ)| ≤ M ∧ |(q : ℝ) - b i| ≤ ε := fun i ↦ by
    have hM_nonneg : 0 ≤ M := (abs_nonneg (b i)).trans (hbM i)
    rcases hM_nonneg.eq_or_lt with rfl | hM_pos
    · have hbi0 : b i = 0 := abs_nonpos_iff.mp (hbM i)
      exact ⟨0, by simp, by simp [hbi0, hε.le]⟩
    · have hbi := abs_le.mp (hbM i)
      have hlt : max (-M) (b i - ε) < min M (b i + ε) :=
        max_lt (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
      rw [max_lt_iff] at hq1
      rw [lt_min_iff] at hq2
      exact ⟨q, abs_le.mpr ⟨hq1.1.le, hq2.1.le⟩,
        abs_sub_le_iff.mpr ⟨by linarith [hq1.2], by linarith [hq2.2]⟩⟩
  exact ⟨fun i ↦ (hex i).choose, fun i ↦ (hex i).choose_spec.1, fun i ↦ (hex i).choose_spec.2⟩

/-- If every `b i` (`i : I`) is irrational, then for any nonempty subset `S : Set I`, the subsystem
`{x i = b i : i ∈ S}` has no exact solution `x : I → ℚ`. -/
theorem rational_no_exact_solution_nonempty {I : Type*} {b : I → ℝ}
    (hb : ∀ i : I, Irrational (b i)) {S : Set I} (hS : S.Nonempty) :
    ¬ ∃ x : I → ℚ, ∀ i ∈ S, (x i : ℝ) = b i := by
  rintro ⟨x, hx⟩
  obtain ⟨i, hi⟩ := hS
  exact hb i ⟨x i, hx i hi⟩

/-- If every `b i` (`i : I`) is irrational, then no nonempty finite subset `S : Finset I` of the
equations `{x i = b i : i ∈ S}` has an exact solution `x : I → ℚ`. -/
theorem rational_no_exact_solution_finset {I : Type*} {b : I → ℝ}
    (hb : ∀ i : I, Irrational (b i)) {S : Finset I} (hS : S.Nonempty) :
    ¬ ∃ x : I → ℚ, ∀ i ∈ S, (x i : ℝ) = b i := by
  rintro ⟨x, hx⟩
  obtain ⟨i, hi⟩ := hS
  exact hb i ⟨x i, hx i hi⟩

/-- On any infinite index type `I`, if every `b i` (`i : I`) is irrational, the infinite system
`{x i = b i : i ∈ I}` has no exact rational solution `x : I → ℚ`. -/
theorem rational_no_exact_solution_univ {I : Type*} [Infinite I] {b : I → ℝ}
    (hb : ∀ i : I, Irrational (b i)) :
    ¬ ∃ x : I → ℚ, ∀ i : I, (x i : ℝ) = b i := by
  rintro ⟨x, hx⟩
  exact rational_no_exact_solution_nonempty hb Set.univ_nonempty ⟨x, fun i _ ↦ hx i⟩

namespace lp

/-- `ℓ^q(ℕ+, ℝ)` formulation of the rational-subfield counterexample: for a conjugate pair `(p, q)`
and `b ∈ ℓ^q(ℕ+, ℝ)` with irrational coordinates, `0 < ‖b‖`, every `ε > 0` admits a
rational-coordinate sequence `x ∈ ℓ^q(ℕ+, ℝ)` with `‖x‖ ≤ ‖b‖` solving all coordinate equations
`|(e_i, x) - b_i| ≤ ε` simultaneously, yet no nonempty subset `S ⊆ ℕ+` admits an exact
rational-coordinate solution `(e_i, x) = b_i` (`i ∈ S`) in `ℓ^q(ℕ+, ℝ)`. -/
theorem rational_lp_counterexample {p q : ℝ≥0∞} (hpq : ENNReal.IsConjugatePair p q)
    (b : lp (α := ℕ+) (fun _ ↦ ℝ) q) (hb : ∀ i : ℕ+, Irrational (b i)) :
    0 < ‖b‖ ∧
    (∀ ε : ℝ, 0 < ε → ∃ x : lp (α := ℕ+) (fun _ ↦ ℝ) q,
      (∀ j : ℕ+, ∃ r : ℚ, x j = r) ∧ ‖x‖ ≤ ‖b‖ ∧
        ∀ i : ℕ+, |lp.pairing (lp.single p i 1) x - b i| ≤ ε) ∧
    (∀ {S : Set ℕ+}, S.Nonempty → ¬ ∃ x : lp (α := ℕ+) (fun _ ↦ ℝ) q,
      (∀ j : ℕ+, ∃ r : ℚ, x j = r) ∧
        ∀ i ∈ S, lp.pairing (lp.single p i 1) x = b i) := by
  have : Fact (1 ≤ q) := ⟨hpq.one_le_right⟩
  have hq0 : q ≠ 0 := (zero_lt_one.trans hpq.one_lt_right).ne'
  refine ⟨?_, ?_, ?_⟩
  · have hb1_ne : b 1 ≠ 0 := fun h0 ↦ hb 1 ⟨0, by simp [h0]⟩
    exact (norm_pos_iff.mpr hb1_ne).trans_le (lp.norm_apply_le_norm hq0 b 1)
  · intro ε hε
    have hex : ∀ j : ℕ+, ∃ r : ℚ, |(r : ℝ)| ≤ |b j| ∧ |(r : ℝ) - b j| ≤ ε := fun j ↦ by
      have hbj_pos : 0 < |b j| := abs_pos.mpr fun h0 ↦ hb j ⟨0, by simp [h0]⟩
      have hbj_le : -|b j| ≤ b j ∧ b j ≤ |b j| := abs_le.mp le_rfl
      have hlt : max (-|b j|) (b j - ε) < min |b j| (b j + ε) :=
        max_lt (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hlt
      rw [max_lt_iff] at hr1
      rw [lt_min_iff] at hr2
      exact ⟨r, abs_le.mpr ⟨hr1.1.le, hr2.1.le⟩,
        abs_sub_le_iff.mpr ⟨by linarith [hr1.2], by linarith [hr2.2]⟩⟩
    let r : ℕ+ → ℚ := fun j ↦ (hex j).choose
    have hr_abs : ∀ j : ℕ+, ‖(r j : ℝ)‖ ≤ ‖b j‖ := fun j ↦ by
      simpa only [Real.norm_eq_abs] using (hex j).choose_spec.1
    let x : lp (α := ℕ+) (fun _ ↦ ℝ) q := ⟨fun j ↦ (r j : ℝ), (lp.memℓp b).mono' hr_abs⟩
    refine ⟨x, fun j ↦ ⟨r j, rfl⟩, lp.norm_mono hq0 hr_abs, fun i ↦ ?_⟩
    rw [lp.pairing_single_left, one_mul]
    exact (hex i).choose_spec.2
  · intro S hS ⟨x, hx_rat, hx_eq⟩
    obtain ⟨i, hi⟩ := hS
    obtain ⟨r, hr⟩ := hx_rat i
    have hxi : x i = b i := by simpa using hx_eq i hi
    exact hb i ⟨r, hr.symm.trans hxi⟩

/-- For every `1 ≤ q`, `ℓ^q(ℕ+, ℝ)` contains a sequence `b` whose coordinates `b i` are all
irrational (namely `b i = ((2 : ℚ)⁻¹ ^ (i : ℕ) : ℝ) * √2`), witnessing non-vacuity of
`lp.rational_lp_counterexample`. -/
theorem exists_forall_irrational {q : ℝ≥0∞} (hq : 1 ≤ q) :
    ∃ b : lp (α := ℕ+) (fun _ ↦ ℝ) q, ∀ i : ℕ+, Irrational (b i) := by
  let c : ℕ+ → ℚ := fun i ↦ (2 : ℚ)⁻¹ ^ (i : ℕ)
  have hmem1 : Memℓp (fun i : ℕ+ ↦ (c i : ℝ) * Real.sqrt 2) 1 := by
    apply memℓp_gen
    have hnorm : (fun i : ℕ+ ↦ ‖(c i : ℝ) * Real.sqrt 2‖ ^ (1 : ℝ≥0∞).toReal) =
        fun i : ℕ+ ↦ Real.sqrt 2 * ((1 : ℝ) / 2) ^ (i : ℕ) := by
      ext i
      simp [c, one_div, abs_of_nonneg (Real.sqrt_nonneg 2), mul_comm]
    rw [hnorm]
    exact (summable_geometric_two.comp_injective PNat.coe_injective).mul_left (Real.sqrt 2)
  refine ⟨⟨fun i ↦ (c i : ℝ) * Real.sqrt 2, hmem1.of_exponent_ge hq⟩, fun i ↦ ?_⟩
  exact irrational_sqrt_two.ratCast_mul (pow_ne_zero _ (inv_ne_zero two_ne_zero))

end lp

end Papers.arxiv_2405_01766
