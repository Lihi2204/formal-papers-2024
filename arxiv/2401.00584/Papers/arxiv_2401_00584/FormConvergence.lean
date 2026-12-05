/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Hassi, H. S. V. de Snoo, "Representing
   maps for semibounded forms and their Lebesgue‐type decompositions", arXiv:2401.00584,
   https://arxiv.org/abs/2401.00584, DOI: https://doi.org/10.1112/jlms.70368. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_00584.LowerBound
public import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-!
# Form Convergence, Closability, Singularity, and Representing Maps

Topological and operator-theoretic notions for semibounded forms in a Hilbert space `H`:
form convergence `TendstoInForm` (`φ_n →_t x`), closable and closed forms (`IsClosableForm`,
`IsClosedForm`), singular nonnegative forms (`IsSingularForm`), representing maps
`IsRepresentingMap` (`Q : H →ₗ.[ℂ] K`), minimality (`IsMinimalRepresentingMap`), contractive
domination (`IsContractivelyDominated`), and equivalence `t₁ ≤ t₂ ↔ Q₁ ≺_c Q₂`.

## Main declarations

* `Papers.arxiv_2401_00584.TendstoInForm`: form convergence `φ_n →_t x`.
* `Papers.arxiv_2401_00584.IsClosableForm`, `IsClosedForm`, `IsSingularForm`: closability,
  closedness, and singularity.
* `Papers.arxiv_2401_00584.IsRepresentingMap`, `IsMinimalRepresentingMap`: representing maps
  for `t - c` and minimality.
* `Papers.arxiv_2401_00584.IsContractivelyDominated`, `formLe_iff_isContractivelyDominated`:
  contractive domination `Q₁ ≺_c Q₂` and order equivalence.

## Source correspondence

Corresponds to Section 2 of `arXiv:2401.00584`:
- Representing maps (`\label{grepq0}`, `main.tex:460-470`, `main.tex:489-492`)
- Form convergence, closable, and closed forms (`main.tex:528-559`)
- Singular nonnegative forms (`\label{nula2}`, `main.tex:674-688`)
- Contractive domination (`\label{prec}`, `main.tex:736-760`)

## Formalization Notes

None in these foundational definitions.
-/

public section

noncomputable section

open Complex Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2401_00584

section FormConvergenceDef

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ### Form convergence, closability, closedness, and singularity -/

/-- Convergence `φ_n →_t x` in the sense of the form `t`: `(φ n : H) → x` in `H` and
`t[φ m - φ n] → 0` as `m, n → ∞` (`main.tex:528-536`). -/
def TendstoInForm (t : SesquilinearForm H) (φ : ℕ → t.domain) (x : H) : Prop :=
  Tendsto (fun n ↦ (φ n : H)) atTop (𝓝 x) ∧
    Tendsto (fun p : ℕ × ℕ ↦ t.diag (φ p.1 - φ p.2)) atTop (𝓝 0)

theorem tendstoInForm_def (t : SesquilinearForm H) (φ : ℕ → t.domain) (x : H) :
    TendstoInForm t φ x ↔
      Tendsto (fun n ↦ (φ n : H)) atTop (𝓝 x) ∧
        Tendsto (fun p : ℕ × ℕ ↦ t.diag (φ p.1 - φ p.2)) atTop (𝓝 0) := Iff.rfl

theorem TendstoInForm.tendsto {t : SesquilinearForm H} {φ : ℕ → t.domain} {x : H}
    (h : TendstoInForm t φ x) : Tendsto (fun n ↦ (φ n : H)) atTop (𝓝 x) := h.1

theorem TendstoInForm.tendsto_diag_sub {t : SesquilinearForm H} {φ : ℕ → t.domain} {x : H}
    (h : TendstoInForm t φ x) :
    Tendsto (fun p : ℕ × ℕ ↦ t.diag (φ p.1 - φ p.2)) atTop (𝓝 0) := h.2

private lemma tendsto_ofReal_norm_sub_sq_zero {E : Type*} [NormedAddCommGroup E]
    {u : ℕ → E} {x : E} (hu : Tendsto u atTop (𝓝 x)) (c : ℝ) :
    Tendsto (fun p : ℕ × ℕ ↦ ((c * ‖u p.1 - u p.2‖ ^ 2 : ℝ) : ℂ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun p : ℕ × ℕ ↦ u p.1) atTop (𝓝 x) := by
    rw [← Filter.prod_atTop_atTop_eq]; exact hu.comp Filter.tendsto_fst
  have h2 : Tendsto (fun p : ℕ × ℕ ↦ u p.2) atTop (𝓝 x) := by
    rw [← Filter.prod_atTop_atTop_eq]; exact hu.comp Filter.tendsto_snd
  have hsub : Tendsto (fun p : ℕ × ℕ ↦ u p.1 - u p.2) atTop (𝓝 (x - x)) := h1.sub h2
  rw [sub_self] at hsub
  have hnorm : Tendsto (fun p : ℕ × ℕ ↦ ‖u p.1 - u p.2‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using hsub.norm
  have hsq : Tendsto (fun p : ℕ × ℕ ↦ ((c * ‖u p.1 - u p.2‖ ^ 2 : ℝ) : ℂ)) atTop
      (𝓝 ((c * (0 : ℝ) ^ 2 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_const_nhds.mul (hnorm.pow 2)))
  simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    Complex.ofReal_zero] using hsq

theorem tendstoInForm_shiftSub_iff (t : SesquilinearForm H) (c : ℝ)
    (φ : ℕ → t.domain) (x : H) :
    TendstoInForm (t.shiftSub c) φ x ↔ TendstoInForm t φ x := by
  constructor
  · rintro ⟨hlim, hdiag⟩
    refine ⟨hlim, ?_⟩
    have hadd := hdiag.add (tendsto_ofReal_norm_sub_sq_zero hlim c)
    simp only [add_zero] at hadd
    refine hadd.congr fun p ↦ ?_
    exact add_eq_of_eq_sub (SesquilinearForm.shiftSub_diag t c (φ p.1 - φ p.2))
  · rintro ⟨hlim, hdiag⟩
    refine ⟨hlim, ?_⟩
    have hsub := hdiag.sub (tendsto_ofReal_norm_sub_sq_zero hlim c)
    simp only [sub_zero] at hsub
    refine hsub.congr fun p ↦ ?_
    exact (SesquilinearForm.shiftSub_diag t c (φ p.1 - φ p.2)).symm

theorem tendstoInForm_shiftAdd_iff (t : SesquilinearForm H) (c : ℝ)
    (φ : ℕ → t.domain) (x : H) :
    TendstoInForm (t.shiftAdd c) φ x ↔ TendstoInForm t φ x :=
  tendstoInForm_shiftSub_iff t (-c) φ x

/-- A form `t` is closable if `φ_n →_t 0` implies `t[φ_n] → 0` (`main.tex:542-546`). -/
def IsClosableForm (t : SesquilinearForm H) : Prop :=
  ∀ φ : ℕ → t.domain, TendstoInForm t φ 0 →
    Tendsto (fun n ↦ t.diag (φ n)) atTop (𝓝 0)

theorem isClosableForm_def (t : SesquilinearForm H) :
    IsClosableForm t ↔
      ∀ φ : ℕ → t.domain, TendstoInForm t φ 0 →
        Tendsto (fun n ↦ t.diag (φ n)) atTop (𝓝 0) := Iff.rfl

/-- A form `t` is closed if `φ_n →_t φ` implies `φ ∈ dom t` and `t[φ_n - φ] → 0`
(`main.tex:547-552`). -/
def IsClosedForm (t : SesquilinearForm H) : Prop :=
  ∀ (φ : ℕ → t.domain) (x : H), TendstoInForm t φ x →
    ∃ hx : x ∈ t.domain, Tendsto (fun n ↦ t.diag (φ n - ⟨x, hx⟩)) atTop (𝓝 0)

theorem isClosedForm_def (t : SesquilinearForm H) :
    IsClosedForm t ↔
      ∀ (φ : ℕ → t.domain) (x : H), TendstoInForm t φ x →
        ∃ hx : x ∈ t.domain, Tendsto (fun n ↦ t.diag (φ n - ⟨x, hx⟩)) atTop (𝓝 0) := Iff.rfl

theorem IsClosedForm.isClosableForm {t : SesquilinearForm H} (hcl : IsClosedForm t) :
    IsClosableForm t := fun φ hφ ↦ by
  obtain ⟨hx, hlim⟩ := hcl φ 0 hφ
  exact hlim.congr fun n ↦ congrArg t.diag (sub_zero (φ n))

private lemma tendsto_ofReal_mul_norm_sq_zero {E : Type*} [NormedAddCommGroup E]
    {u : ℕ → E} (hu : Tendsto u atTop (𝓝 0)) (c : ℝ) :
    Tendsto (fun n ↦ ((c * ‖u n‖ ^ 2 : ℝ) : ℂ)) atTop (𝓝 0) := by
  have hnorm : Tendsto (fun n ↦ ‖u n‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using hu.norm
  have hsq : Tendsto (fun n ↦ ((c * ‖u n‖ ^ 2 : ℝ) : ℂ)) atTop
      (𝓝 ((c * (0 : ℝ) ^ 2 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := c)).mul (hnorm.pow 2))
  simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    Complex.ofReal_zero] using hsq

theorem isClosableForm_shiftSub_iff (t : SesquilinearForm H) (c : ℝ) :
    IsClosableForm (t.shiftSub c) ↔ IsClosableForm t := by
  rw [isClosableForm_def, isClosableForm_def]
  constructor
  · intro h φ hφ
    have hzero := tendsto_ofReal_mul_norm_sq_zero hφ.tendsto c
    have hadd := (h φ ((tendstoInForm_shiftSub_iff t c φ 0).mpr hφ)).add hzero
    simp only [add_zero] at hadd
    refine hadd.congr fun n ↦ ?_
    exact add_eq_of_eq_sub (SesquilinearForm.shiftSub_diag t c ⟨(φ n).1, (φ n).2⟩)
  · intro h φ hφ
    have hφ' := (tendstoInForm_shiftSub_iff t c φ 0).mp hφ
    have hzero := tendsto_ofReal_mul_norm_sq_zero hφ'.tendsto c
    have hsub := (h φ hφ').sub hzero
    simp only [sub_zero] at hsub
    refine hsub.congr fun n ↦ ?_
    exact (SesquilinearForm.shiftSub_diag t c ⟨(φ n).1, (φ n).2⟩).symm

theorem isClosableForm_shiftAdd_iff (t : SesquilinearForm H) (c : ℝ) :
    IsClosableForm (t.shiftAdd c) ↔ IsClosableForm t :=
  isClosableForm_shiftSub_iff t (-c)

theorem isClosedForm_shiftSub_iff (t : SesquilinearForm H) (c : ℝ) :
    IsClosedForm (t.shiftSub c) ↔ IsClosedForm t := by
  rw [isClosedForm_def, isClosedForm_def]
  constructor
  · intro h φ x hφ
    obtain ⟨hx, hlim⟩ := h φ x ((tendstoInForm_shiftSub_iff t c φ x).mpr hφ)
    refine ⟨hx, ?_⟩
    have hsub : Tendsto (fun n ↦ (φ n : H) - x) atTop (𝓝 0) := by
      simpa only [sub_self] using hφ.tendsto.sub (tendsto_const_nhds (x := x))
    have hadd := hlim.add (tendsto_ofReal_mul_norm_sq_zero hsub c)
    simp only [add_zero] at hadd
    refine hadd.congr fun n ↦ ?_
    let x' : t.domain := ⟨x, hx⟩
    exact add_eq_of_eq_sub (SesquilinearForm.shiftSub_diag t c (φ n - x'))
  · intro h φ x hφ
    have hφ' := (tendstoInForm_shiftSub_iff t c φ x).mp hφ
    obtain ⟨hx, hlim⟩ := h φ x hφ'
    refine ⟨hx, ?_⟩
    have hsub : Tendsto (fun n ↦ (φ n : H) - x) atTop (𝓝 0) := by
      simpa only [sub_self] using hφ'.tendsto.sub (tendsto_const_nhds (x := x))
    have hsub_lim := hlim.sub (tendsto_ofReal_mul_norm_sq_zero hsub c)
    simp only [sub_zero] at hsub_lim
    refine hsub_lim.congr fun n ↦ ?_
    let x' : (t.shiftSub c).domain := ⟨x, hx⟩
    exact (SesquilinearForm.shiftSub_diag t c (φ n - x')).symm

theorem isClosedForm_shiftAdd_iff (t : SesquilinearForm H) (c : ℝ) :
    IsClosedForm (t.shiftAdd c) ↔ IsClosedForm t :=
  isClosedForm_shiftSub_iff t (-c)

/-- A nonnegative form `t` is singular if for every `φ ∈ t.domain` there exists a sequence
`φ_n ∈ t.domain` such that `φ_n → φ` in `H` and `t[φ_n] → 0`. -/
def IsSingularForm (t : SesquilinearForm H) : Prop :=
  t.IsNonnegative ∧
    ∀ φ : t.domain, ∃ ψ : ℕ → t.domain,
      Tendsto (fun n ↦ (ψ n : H)) atTop (𝓝 (φ : H)) ∧
      Tendsto (fun n ↦ t.diag (ψ n)) atTop (𝓝 0)

theorem isSingularForm_def (t : SesquilinearForm H) :
    IsSingularForm t ↔
      t.IsNonnegative ∧
        ∀ φ : t.domain, ∃ ψ : ℕ → t.domain,
          Tendsto (fun n ↦ (ψ n : H)) atTop (𝓝 (φ : H)) ∧
          Tendsto (fun n ↦ t.diag (ψ n)) atTop (𝓝 0) := Iff.rfl

theorem IsSingularForm.isNonnegative {t : SesquilinearForm H} (h : IsSingularForm t) :
    t.IsNonnegative := h.1

/-- Alternative characterization `\label{nula22}` of singularity: for every `φ ∈ dom t` there
exists `χ_n ∈ dom t` with `χ_n → 0` and `t[χ_n - φ] → 0`. -/
theorem isSingularForm_iff_tendsto_zero {t : SesquilinearForm H} (ht : t.IsNonnegative) :
    IsSingularForm t ↔
      ∀ φ : t.domain, ∃ χ : ℕ → t.domain,
        Tendsto (fun n ↦ (χ n : H)) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ t.diag (χ n - φ)) atTop (𝓝 0) := by
  rw [isSingularForm_def]
  refine ⟨fun ⟨_, h⟩ φ ↦ ?_, fun h ↦ ⟨ht, fun φ ↦ ?_⟩⟩
  · obtain ⟨ψ, hψ1, hψ2⟩ := h φ
    refine ⟨fun n ↦ φ - ψ n, ?_, ?_⟩
    · have hsub := (tendsto_const_nhds (x := (φ : H))).sub hψ1
      simpa only [sub_self, Submodule.coe_sub] using hsub
    · exact hψ2.congr fun n ↦ by
        rw [show (φ - ψ n) - φ = (-1 : ℂ) • ψ n by module, SesquilinearForm.diag_smul]
        simp
  · obtain ⟨χ, hχ1, hχ2⟩ := h φ
    refine ⟨fun n ↦ φ - χ n, ?_, ?_⟩
    · have hsub := (tendsto_const_nhds (x := (φ : H))).sub hχ1
      simpa only [sub_zero, Submodule.coe_sub] using hsub
    · refine hχ2.congr fun n ↦ ?_
      change t.diag (χ n - φ) = t.diag (φ - χ n)
      rw [show χ n - φ = (-1 : ℂ) • (φ - χ n) by module, SesquilinearForm.diag_smul]
      simp

/-- A nonnegative form is simultaneously closable and singular iff it vanishes identically on its
domain (`main.tex:728-732`). -/
theorem isSingularForm_and_isClosableForm_iff {t : SesquilinearForm H} (ht : t.IsNonnegative) :
    (IsSingularForm t ∧ IsClosableForm t) ↔ ∀ φ : t.domain, t.diag φ = 0 := by
  constructor
  · rintro ⟨hsing, hclos⟩ φ
    obtain ⟨χ, hχ0, hχd⟩ := (isSingularForm_iff_tendsto_zero ht).mp hsing φ
    have hdiag_norm : Tendsto (fun n ↦ ‖t.diag (χ n - φ)‖) atTop (𝓝 0) := by
      simpa only [norm_zero] using hχd.norm
    have hpair : Tendsto (fun p : ℕ × ℕ ↦
        t.diag ((χ p.1 - φ) - (χ p.2 - φ))) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have he4 : 0 < ε / 4 := by linarith
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hdiag_norm (ε / 4) he4
      simp only [dist_zero_right] at hN
      refine ⟨(N, N), fun p ⟨hp1, hp2⟩ ↦ ?_⟩
      rw [dist_zero_right]
      have hm := hN p.1 hp1
      have hn := hN p.2 hp2
      rw [Real.norm_of_nonneg (norm_nonneg _)] at hm hn
      set a := χ p.1 - φ
      set b := χ p.2 - φ
      have hcs : ‖t.form a b‖ ≤ √((t.diag a).re * (t.diag b).re) := by
        rw [← Real.sqrt_sq (norm_nonneg _)]
        exact Real.sqrt_le_sqrt (ht.norm_form_sq_le a b)
      have hre_a : (t.diag a).re < ε / 4 := (Complex.abs_re_le_norm _).trans_lt hm |>.trans_le'
        (le_abs_self _)
      have hre_b : (t.diag b).re < ε / 4 := (Complex.abs_re_le_norm _).trans_lt hn |>.trans_le'
        (le_abs_self _)
      have hna : 0 ≤ (t.diag a).re := ((SesquilinearForm.isNonnegative_iff t).mp ht a).2
      have hnb : 0 ≤ (t.diag b).re := ((SesquilinearForm.isNonnegative_iff t).mp ht b).2
      have hcs' : ‖t.form a b‖ < ε / 4 := by
        refine hcs.trans_lt (Real.sqrt_lt' (by linarith) |>.mpr ?_)
        nlinarith
      have hcs'' : ‖t.form b a‖ < ε / 4 := by
        rw [(SesquilinearForm.isSymmetric_def t).mp ht.isSymmetric b a, Complex.star_def,
          Complex.norm_conj]
        exact hcs'
      rw [t.diag_sub]
      calc ‖t.diag a - t.form a b - t.form b a + t.diag b‖
          ≤ ‖t.diag a - t.form a b - t.form b a‖ + ‖t.diag b‖ := norm_add_le _ _
        _ ≤ ‖t.diag a - t.form a b‖ + ‖t.form b a‖ + ‖t.diag b‖ := by
          gcongr; exact norm_sub_le _ _
        _ ≤ ‖t.diag a‖ + ‖t.form a b‖ + ‖t.form b a‖ + ‖t.diag b‖ := by
          gcongr; exact norm_sub_le _ _
        _ < ε / 4 + ε / 4 + ε / 4 + ε / 4 := by linarith
        _ = ε := by ring
    have htf : TendstoInForm t (fun n ↦ χ n) 0 := by
      refine ⟨hχ0, hpair.congr fun p ↦ ?_⟩
      congr 1
      abel
    have hdiag_χ : Tendsto (fun n ↦ t.diag (χ n)) atTop (𝓝 0) := hclos χ htf
    have hre_sub : Tendsto (fun n ↦ t.form (χ n) φ) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hre_φ_nn : 0 ≤ (t.diag φ).re := ((SesquilinearForm.isNonnegative_iff t).mp ht φ).2
      set M : ℝ := (t.diag φ).re + 1
      have hM : 0 < M := by linarith
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hdiag_χ (ε ^ 2 / M) (div_pos (sq_pos_of_pos hε) hM)
      simp only [dist_zero_right] at hN
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [dist_zero_right]
      have hn' := hN n hn
      have hre_χ : (t.diag (χ n)).re ≤ ‖t.diag (χ n)‖ :=
        (le_abs_self _).trans (Complex.abs_re_le_norm _)
      have hsq : ‖t.form (χ n) φ‖ ^ 2 < ε ^ 2 := by
        calc ‖t.form (χ n) φ‖ ^ 2
            ≤ (t.diag (χ n)).re * (t.diag φ).re := ht.norm_form_sq_le (χ n) φ
          _ ≤ ‖t.diag (χ n)‖ * (t.diag φ).re :=
            mul_le_mul_of_nonneg_right hre_χ hre_φ_nn
          _ < (ε ^ 2 / M) * M := by
            by_cases h0 : (t.diag φ).re = 0
            · rw [h0, mul_zero]; exact mul_pos (div_pos (sq_pos_of_pos hε) hM) hM
            · have hpos : 0 < (t.diag φ).re := lt_of_le_of_ne hre_φ_nn (Ne.symm h0)
              exact (mul_lt_mul_of_pos_right hn' hpos).trans_le
                (mul_le_mul_of_nonneg_left (by linarith) (div_pos (sq_pos_of_pos hε) hM).le)
          _ = ε ^ 2 := div_mul_cancel₀ _ hM.ne'
      nlinarith [norm_nonneg (t.form (χ n) φ)]
    have hre_sub' : Tendsto (fun n ↦ t.form φ (χ n)) atTop (𝓝 0) := by
      have hstar := continuous_star.continuousAt.tendsto.comp hre_sub
      rw [star_zero] at hstar
      exact hstar.congr fun n ↦
        ((SesquilinearForm.isSymmetric_def t).mp ht.isSymmetric φ (χ n)).symm
    have hlim_const : Tendsto (fun _ : ℕ ↦ t.diag φ) atTop (𝓝 0) := by
      have hsum := ((hχd.sub hdiag_χ).add hre_sub).add hre_sub'
      simp only [sub_zero, add_zero] at hsum
      refine hsum.congr fun n ↦ ?_
      rw [t.diag_sub]
      ring
    exact tendsto_const_nhds_iff.mp hlim_const
  · intro h0
    refine ⟨⟨ht, fun φ ↦ ⟨fun _ ↦ φ, tendsto_const_nhds, by simp [h0]⟩⟩,
      fun φ _ ↦ by simp [h0]⟩

/-! ### Representing maps, minimality, and contractive domination -/

/-- A partial linear map `Q : H →ₗ.[ℂ] K` into an inner product space `K` is a representing map
for the shifted form `t - c` if `Q.domain = t.domain` and
`(t - c)[φ, ψ] = ⟪Q ψ, Q φ⟫_ℂ` for all `φ, ψ ∈ t.domain`. -/
def IsRepresentingMap (t : SesquilinearForm H) (c : ℝ) {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (Q : H →ₗ.[ℂ] K) : Prop :=
  ∃ hdom : Q.domain = t.domain,
    ∀ φ ψ : Q.domain,
      t.form ⟨φ.1, hdom ▸ φ.2⟩ ⟨ψ.1, hdom ▸ ψ.2⟩ - (c : ℂ) * ⟪(ψ : H), (φ : H)⟫_ℂ =
        ⟪Q ψ, Q φ⟫_ℂ

theorem isRepresentingMap_def (t : SesquilinearForm H) (c : ℝ) {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (Q : H →ₗ.[ℂ] K) :
    IsRepresentingMap t c Q ↔
      ∃ hdom : Q.domain = t.domain,
        ∀ φ ψ : Q.domain,
          t.form ⟨φ.1, hdom ▸ φ.2⟩ ⟨ψ.1, hdom ▸ ψ.2⟩ - (c : ℂ) * ⟪(ψ : H), (φ : H)⟫_ℂ =
            ⟪Q ψ, Q φ⟫_ℂ := Iff.rfl

theorem IsRepresentingMap.domain_eq {t : SesquilinearForm H} {c : ℝ} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] {Q : H →ₗ.[ℂ] K}
    (hQ : IsRepresentingMap t c Q) : Q.domain = t.domain := hQ.1

theorem IsRepresentingMap.shiftSub_form_eq {t : SesquilinearForm H} {c : ℝ} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] {Q : H →ₗ.[ℂ] K}
    (hQ : IsRepresentingMap t c Q) (φ ψ : Q.domain) :
    (t.shiftSub c).form ⟨φ.1, hQ.domain_eq ▸ φ.2⟩ ⟨ψ.1, hQ.domain_eq ▸ ψ.2⟩ = ⟪Q ψ, Q φ⟫_ℂ :=
  hQ.2 φ ψ

theorem IsRepresentingMap.form_eq {t : SesquilinearForm H} {c : ℝ} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] {Q : H →ₗ.[ℂ] K}
    (hQ : IsRepresentingMap t c Q) (φ ψ : Q.domain) :
    t.form ⟨φ.1, hQ.domain_eq ▸ φ.2⟩ ⟨ψ.1, hQ.domain_eq ▸ ψ.2⟩ =
      (c : ℂ) * ⟪(ψ : H), (φ : H)⟫_ℂ + ⟪Q ψ, Q φ⟫_ℂ := by
  have h := hQ.2 φ ψ
  linear_combination h

theorem IsRepresentingMap.shiftSub_diag_eq {t : SesquilinearForm H} {c : ℝ} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] {Q : H →ₗ.[ℂ] K}
    (hQ : IsRepresentingMap t c Q) (φ : Q.domain) :
    (t.shiftSub c).diag ⟨φ.1, hQ.domain_eq ▸ φ.2⟩ = ((‖Q φ‖ ^ 2 : ℝ) : ℂ) := by
  rw [SesquilinearForm.diag_def, hQ.shiftSub_form_eq φ φ, inner_self_eq_norm_sq_to_K,
    Complex.ofReal_pow]
  rfl

theorem IsRepresentingMap.diag_eq {t : SesquilinearForm H} {c : ℝ} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] {Q : H →ₗ.[ℂ] K}
    (hQ : IsRepresentingMap t c Q) (φ : Q.domain) :
    t.diag ⟨φ.1, hQ.domain_eq ▸ φ.2⟩ =
      ((c * ‖(φ : H)‖ ^ 2 + ‖Q φ‖ ^ 2 : ℝ) : ℂ) := by
  have h := hQ.shiftSub_diag_eq φ
  rw [SesquilinearForm.shiftSub_diag] at h
  dsimp only at h
  have hc : ((c * ‖(φ : H)‖ ^ 2 : ℝ) : ℂ) + ((‖Q φ‖ ^ 2 : ℝ) : ℂ) =
      ((c * ‖(φ : H)‖ ^ 2 + ‖Q φ‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [← hc]
  change t.diag ⟨φ.1, hQ.domain_eq ▸ φ.2⟩ - ((c * ‖(φ : H)‖ ^ 2 : ℝ) : ℂ) = _ at h
  linear_combination h

theorem IsRepresentingMap.hasLowerBound {t : SesquilinearForm H} {c : ℝ} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] {Q : H →ₗ.[ℂ] K}
    (hQ : IsRepresentingMap t c Q) : t.HasLowerBound c := by
  rw [SesquilinearForm.hasLowerBound_def]
  intro φ
  have hmem : (φ : H) ∈ Q.domain := (SetLike.ext_iff.mp hQ.domain_eq _).mpr φ.2
  have hdiag := hQ.diag_eq ⟨φ.1, hmem⟩
  have hsub : (⟨φ.1, (SetLike.ext_iff.mp hQ.domain_eq _).mp hmem⟩ : t.domain) = φ := Subtype.ext rfl
  change t.diag ⟨φ.1, _⟩ = _ at hdiag
  rw [hsub] at hdiag
  rw [hdiag, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, le_add_of_nonneg_right (sq_nonneg _)⟩

theorem IsRepresentingMap.isSymmetric {t : SesquilinearForm H} {c : ℝ} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] {Q : H →ₗ.[ℂ] K}
    (hQ : IsRepresentingMap t c Q) : t.IsSymmetric :=
  hQ.hasLowerBound.isSymmetric

theorem IsRepresentingMap.isSemibounded {t : SesquilinearForm H} {c : ℝ} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] {Q : H →ₗ.[ℂ] K}
    (hQ : IsRepresentingMap t c Q) : t.IsSemibounded := by
  rw [SesquilinearForm.isSemibounded_def]
  exact ⟨c, hQ.hasLowerBound⟩

/-- Construction of `IsRepresentingMap` from equality on the diagonal (via polarization). -/
theorem isRepresentingMap_of_diag_eq {t : SesquilinearForm H} {c : ℝ} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] {Q : H →ₗ.[ℂ] K}
    (hdom : Q.domain = t.domain)
    (hdiag : ∀ φ : Q.domain,
      (t.shiftSub c).diag ⟨φ.1, hdom ▸ φ.2⟩ = ((‖Q φ‖ ^ 2 : ℝ) : ℂ)) :
    IsRepresentingMap t c Q := by
  refine ⟨hdom, fun φ ψ ↦ ?_⟩
  let Qform : SesquilinearForm H :=
    { domain := Q.domain
      form :=
        { toFun := fun x ↦
            { toFun := fun y ↦ ⟪Q y, Q x⟫_ℂ
              map_add' := fun y₁ y₂ ↦ by rw [Q.map_add, inner_add_left]
              map_smul' := fun a y ↦ by rw [Q.map_smul, inner_smul_left]; rfl }
          map_add' := fun x₁ x₂ ↦ by ext y; simp [Q.map_add, inner_add_right]
          map_smul' := fun a x ↦ by ext y; simp [Q.map_smul, inner_smul_right] } }
  have hQdiag (x : Q.domain) : Qform.diag x = ((‖Q x‖ ^ 2 : ℝ) : ℂ) := by
    change ⟪Q x, Q x⟫_ℂ = _
    rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  have hdom' : Q.domain = (t.shiftSub c).domain := hdom
  have hpol_t := SesquilinearForm.four_mul_form_eq_polarization (t.shiftSub c)
    ⟨φ.1, hdom' ▸ φ.2⟩ ⟨ψ.1, hdom' ▸ ψ.2⟩
  have hpol_Q := SesquilinearForm.four_mul_form_eq_polarization Qform φ ψ
  have heq (x : Q.domain) :
      (t.shiftSub c).diag ⟨x.1, hdom' ▸ x.2⟩ = Qform.diag x := by
    rw [hdiag x, hQdiag x]
  have h4 : (4 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ h4
  change 4 * (t.shiftSub c).form ⟨φ.1, hdom' ▸ φ.2⟩ ⟨ψ.1, hdom' ▸ ψ.2⟩ = 4 * Qform.form φ ψ
  rw [hpol_t, hpol_Q]
  have hp1 : (⟨φ.1, hdom' ▸ φ.2⟩ + ⟨ψ.1, hdom' ▸ ψ.2⟩ : (t.shiftSub c).domain) =
      ⟨(φ + ψ).1, hdom' ▸ (φ + ψ).2⟩ := rfl
  have hp2 : (⟨φ.1, hdom' ▸ φ.2⟩ - ⟨ψ.1, hdom' ▸ ψ.2⟩ : (t.shiftSub c).domain) =
      ⟨(φ - ψ).1, hdom' ▸ (φ - ψ).2⟩ := rfl
  have hp3 : (⟨φ.1, hdom' ▸ φ.2⟩ + Complex.I • ⟨ψ.1, hdom' ▸ ψ.2⟩ : (t.shiftSub c).domain) =
      ⟨(φ + Complex.I • ψ).1, hdom' ▸ (φ + Complex.I • ψ).2⟩ := rfl
  have hp4 : (⟨φ.1, hdom' ▸ φ.2⟩ - Complex.I • ⟨ψ.1, hdom' ▸ ψ.2⟩ : (t.shiftSub c).domain) =
      ⟨(φ - Complex.I • ψ).1, hdom' ▸ (φ - Complex.I • ψ).2⟩ := rfl
  rw [hp1, hp2, hp3, hp4, heq (φ + ψ), heq (φ - ψ), heq (φ + Complex.I • ψ),
    heq (φ - Complex.I • ψ)]

/-- A representing map `Q : H →ₗ.[ℂ] K` is minimal (`main.tex:489-492`) when `Q` has dense
range in `K`. -/
def IsMinimalRepresentingMap (t : SesquilinearForm H) (c : ℝ) {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (Q : H →ₗ.[ℂ] K) : Prop :=
  IsRepresentingMap t c Q ∧ Dense (LinearMap.range Q.toFun : Set K)

theorem isMinimalRepresentingMap_def (t : SesquilinearForm H) (c : ℝ) {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (Q : H →ₗ.[ℂ] K) :
    IsMinimalRepresentingMap t c Q ↔
      IsRepresentingMap t c Q ∧ Dense (LinearMap.range Q.toFun : Set K) := Iff.rfl

theorem IsMinimalRepresentingMap.isRepresentingMap {t : SesquilinearForm H} {c : ℝ} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] {Q : H →ₗ.[ℂ] K}
    (h : IsMinimalRepresentingMap t c Q) : IsRepresentingMap t c Q := h.1

theorem IsMinimalRepresentingMap.denseRange {t : SesquilinearForm H} {c : ℝ} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] {Q : H →ₗ.[ℂ] K}
    (h : IsMinimalRepresentingMap t c Q) : Dense (LinearMap.range Q.toFun : Set K) := h.2

/-- Contractive domination `Q₁ ≺_c Q₂`: `Q₂.domain ≤ Q₁.domain` and
`‖Q₁ φ‖ ≤ ‖Q₂ φ‖` for all `φ ∈ Q₂.domain`. -/
def IsContractivelyDominated {K₁ K₂ : Type*}
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂]
    (Q₁ : H →ₗ.[ℂ] K₁) (Q₂ : H →ₗ.[ℂ] K₂) : Prop :=
  ∃ hdom : Q₂.domain ≤ Q₁.domain,
    ∀ φ : Q₂.domain, ‖Q₁ ⟨φ.1, hdom φ.2⟩‖ ≤ ‖Q₂ φ‖

theorem isContractivelyDominated_def {K₁ K₂ : Type*}
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂]
    (Q₁ : H →ₗ.[ℂ] K₁) (Q₂ : H →ₗ.[ℂ] K₂) :
    IsContractivelyDominated Q₁ Q₂ ↔
      ∃ hdom : Q₂.domain ≤ Q₁.domain,
        ∀ φ : Q₂.domain, ‖Q₁ ⟨φ.1, hdom φ.2⟩‖ ≤ ‖Q₂ φ‖ := Iff.rfl

theorem isContractivelyDominated_refl {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (Q : H →ₗ.[ℂ] K) :
    IsContractivelyDominated Q Q :=
  ⟨le_rfl, fun _ ↦ le_rfl⟩

theorem isContractivelyDominated_trans {K₁ K₂ K₃ : Type*}
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂]
    [NormedAddCommGroup K₃] [InnerProductSpace ℂ K₃]
    {Q₁ : H →ₗ.[ℂ] K₁} {Q₂ : H →ₗ.[ℂ] K₂} {Q₃ : H →ₗ.[ℂ] K₃}
    (h₁₂ : IsContractivelyDominated Q₁ Q₂) (h₂₃ : IsContractivelyDominated Q₂ Q₃) :
    IsContractivelyDominated Q₁ Q₃ := by
  obtain ⟨d₁₂, h12⟩ := h₁₂
  obtain ⟨d₂₃, h23⟩ := h₂₃
  refine ⟨d₂₃.trans d₁₂, fun φ ↦ ?_⟩
  exact (h12 ⟨φ.1, d₂₃ φ.2⟩).trans (h23 φ)

/-- Equivalence `\label{prec1}`: for forms represented at lower bound `c`, `t₁ ≤ t₂` iff
`Q₁ ≺_c Q₂`. -/
theorem formLe_iff_isContractivelyDominated {t₁ t₂ : SesquilinearForm H} {c : ℝ}
    {K₁ K₂ : Type*}
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂]
    {Q₁ : H →ₗ.[ℂ] K₁} {Q₂ : H →ₗ.[ℂ] K₂}
    (hQ₁ : IsRepresentingMap t₁ c Q₁) (hQ₂ : IsRepresentingMap t₂ c Q₂) :
    FormLe t₁ t₂ ↔ IsContractivelyDominated Q₁ Q₂ := by
  rw [← formLe_shiftSub_iff t₁ t₂ c, formLe_def, isContractivelyDominated_def]
  have hd1 : Q₁.domain = (t₁.shiftSub c).domain := hQ₁.domain_eq
  have hd2 : Q₂.domain = (t₂.shiftSub c).domain := hQ₂.domain_eq
  constructor
  · rintro ⟨hdom, hle⟩
    have hdom' : Q₂.domain ≤ Q₁.domain := by rw [hd1, hd2]; exact hdom
    refine ⟨hdom', fun φ ↦ ?_⟩
    have hmem2 : (φ : H) ∈ (t₂.shiftSub c).domain := (SetLike.ext_iff.mp hd2 _).mp φ.2
    obtain ⟨_, _, hre⟩ := hle ⟨φ.1, hmem2⟩
    have hs1 := congrArg Complex.re (hQ₁.shiftSub_diag_eq ⟨φ.1, hdom' φ.2⟩)
    have hs2 := congrArg Complex.re (hQ₂.shiftSub_diag_eq φ)
    rw [Complex.ofReal_re] at hs1 hs2
    have hre1 : ((t₁.shiftSub c).diag ⟨φ.1, hdom hmem2⟩).re = ‖Q₁ ⟨φ.1, hdom' φ.2⟩‖ ^ 2 := by
      convert hs1
    have hre2 : ((t₂.shiftSub c).diag ⟨φ.1, hmem2⟩).re = ‖Q₂ φ‖ ^ 2 := by
      convert hs2
    rw [hre1, hre2] at hre
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hre
  · rintro ⟨hdom', hnorm⟩
    have hdom : (t₂.shiftSub c).domain ≤ (t₁.shiftSub c).domain := by
      rw [← hd1, ← hd2]; exact hdom'
    refine ⟨hdom, fun φ ↦ ?_⟩
    have hmem2 : (φ : H) ∈ Q₂.domain := (SetLike.ext_iff.mp hd2 _).mpr φ.2
    have h1 := hQ₁.shiftSub_diag_eq ⟨φ.1, hdom' hmem2⟩
    have h2 := hQ₂.shiftSub_diag_eq ⟨φ.1, hmem2⟩
    have h1' : (t₁.shiftSub c).diag ⟨φ.1, hdom φ.2⟩ = ((‖Q₁ ⟨φ.1, hdom' hmem2⟩‖ ^ 2 : ℝ) : ℂ) := by
      convert h1
    have h2' : (t₂.shiftSub c).diag φ = ((‖Q₂ ⟨φ.1, hmem2⟩‖ ^ 2 : ℝ) : ℂ) := by
      convert h2
    refine ⟨by rw [h1', Complex.ofReal_im], by rw [h2', Complex.ofReal_im], ?_⟩
    rw [h1', h2', Complex.ofReal_re, Complex.ofReal_re]
    exact pow_le_pow_left₀ (norm_nonneg _) (hnorm ⟨φ.1, hmem2⟩) 2


end FormConvergenceDef

end Papers.arxiv_2401_00584
