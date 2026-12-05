/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elias Zikkos, Gajath Gunatillake,
   "Hereditary completeness of Exponential systems $\{e^{\lambda_n t}\}_{n=1}^{\infty}$ in their
   closed span in $L^2 (a, b)$ and Spectral Synthesis", arXiv:2401.01132,
   https://arxiv.org/abs/2401.01132. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.SpectralSynthesis
public import Papers.arxiv_2401_01132.Defs

import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Hereditary Completeness of Exponential Systems in $\mathcal{H}_\Lambda(a, b)$

This module formalizes Section 3 and Theorem 1.1 / Remark 1.1 of Elias Zikkos and Gajath
Gunatillake, *"Hereditary completeness of Exponential systems $\{e^{\lambda_n t}\}_{n=1}^{\infty}$
in their closed span in $L^2 (a, b)$ and Spectral Synthesis"* (`arXiv:2401.01132`):
1. The unique biorthogonal dual family $r_\Lambda = \{r_n\}_{n \in \mathbb{N}} \subset
   \mathcal{H}_\Lambda(a, b)$ (`expDualVec`, `expClosedSpanDualVec`) and the exponential norm
   estimate $\|r_n\|_{L^2(a, b)} \le M_\varepsilon e^{(-b + \varepsilon)\lambda_n}$
   (`expDualVec_norm_le`).
2. The Fourier-type half-plane Dirichlet series representation (`fourierTypeDirichletRep`): every
   $f \in \mathcal{H}_\Lambda(a, b)$ extends to an analytic function on $\{\mathrm{Re}\,z < b\}$
   given by $\sum_{n=0}^\infty \langle f, r_n\rangle e^{\lambda_n z}$, converging uniformly on
   compacta.
3. Hereditary completeness (`isHereditarilyComplete_expClosedSpanVec`,
   `mixedSpan_eq_expClosedSpan`): for every partition $\mathbb{N} = N_1 \sqcup N_2$, the mixed
   system $\{e_n : n \in N_1\} \cup \{r_n : n \in N_2\}$ spans a dense subspace of
   $\mathcal{H}_\Lambda(a, b)$, while $E_\Lambda$ is not complete in $L^2(a, b)$
   (`remark_not_complete_hereditarilyComplete`).

## Main declarations

* `Papers.arxiv_2401_01132.expDualVec`, `Papers.arxiv_2401_01132.expDualVec_mem_expClosedSpan`,
  `Papers.arxiv_2401_01132.expClosedSpanDualVec`
* `Papers.arxiv_2401_01132.isBiorthogonal_expClosedSpanVec_expClosedSpanDualVec`,
  `Papers.arxiv_2401_01132.existsUnique_biorthogonal_in_expClosedSpan`,
  `Papers.arxiv_2401_01132.eq_expClosedSpanDualVec_of_isBiorthogonal`,
  `Papers.arxiv_2401_01132.expDualVec_norm_le`
* `Papers.arxiv_2401_01132.fourierTypeDirichletRep`,
  `Papers.arxiv_2401_01132.isHereditarilyComplete_expClosedSpanVec`,
  `Papers.arxiv_2401_01132.mixedSpan_eq_expClosedSpan`,
  `Papers.arxiv_2401_01132.remark_not_complete_hereditarilyComplete`

## Source correspondence (`main.tex`, `arXiv:2401.01132`)

* Section 3, `\label{hereditarylemma}` (I) & `\label{rnkbound}`:
  `expDualVec`, `expClosedSpanDualVec`, `isBiorthogonal_expClosedSpanVec_expClosedSpanDualVec`,
  `existsUnique_biorthogonal_in_expClosedSpan`, `expDualVec_norm_le`
* Section 3, `\label{hereditarylemma}` (II) & `\label{representationf}`:
  `fourierTypeDirichletRep`
* Section 1 & Subsection 3.1, Theorem `\label{hereditary}` and Remark:
  `isHereditarilyComplete_expClosedSpanVec`, `mixedSpan_eq_expClosedSpan`,
  `remark_not_complete_hereditarilyComplete`

## Formalization Notes

None for Section 3 (`||f||_{L^2(\gamma,\beta)}` in `main.tex` line 378 is an obvious typographic
slip for `(a, b)`).
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2401_01132

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace

/-! ### 1. Unique Biorthogonal Dual Family and Norm Decay -/

section BiorthogonalDual

/-- The `n`-th canonical biorthogonal dual vector `r_n` in `L²((a, b), ℂ)`. -/
def expDualVec (a b : ℝ) (Λ : ℕ → ℝ) (n : ℕ) : Lp ℂ 2 (volume.restrict (Set.Ioo a b)) :=
  expIntervalDual a b Λ n

/-- Definitional unfolding of `expDualVec`. -/
theorem expDualVec_def (a b : ℝ) (Λ : ℕ → ℝ) (n : ℕ) :
    expDualVec a b Λ n = expIntervalDual a b Λ n := rfl

/-- Evaluation lemma for `expDualVec`. -/
@[simp, grind =]
theorem expDualVec_apply (a b : ℝ) (Λ : ℕ → ℝ) (n : ℕ) :
    expDualVec a b Λ n = expIntervalDual a b Λ n := rfl

/-- Every `expDualVec a b Λ n` belongs to the closed span `expClosedSpan a b Λ`. -/
theorem expDualVec_mem_expClosedSpan (a b : ℝ) (Λ : ℕ → ℝ) (n : ℕ) :
    expDualVec a b Λ n ∈ expClosedSpan a b Λ :=
  expIntervalDual_mem_expIntervalSpanClosure a b Λ n

/-- The `n`-th biorthogonal dual vector viewed inside the Hilbert subspace `expClosedSpan a b Λ`. -/
def expClosedSpanDualVec (a b : ℝ) (Λ : ℕ → ℝ) (n : ℕ) : expClosedSpan a b Λ :=
  ⟨expDualVec a b Λ n, expDualVec_mem_expClosedSpan a b Λ n⟩

/-- Definitional unfolding of `expClosedSpanDualVec`. -/
theorem expClosedSpanDualVec_def (a b : ℝ) (Λ : ℕ → ℝ) (n : ℕ) :
    expClosedSpanDualVec a b Λ n =
      ⟨expDualVec a b Λ n, expDualVec_mem_expClosedSpan a b Λ n⟩ := rfl

/-- Coercion of `expClosedSpanDualVec a b Λ n` back to `L²((a, b), ℂ)`. -/
@[simp, grind =]
theorem coe_expClosedSpanDualVec (a b : ℝ) (Λ : ℕ → ℝ) (n : ℕ) :
    (expClosedSpanDualVec a b Λ n : Lp ℂ 2 (volume.restrict (Set.Ioo a b))) =
      expDualVec a b Λ n := rfl

/-- Biorthogonality in `L²((a, b), ℂ)` under the paper pairing
`paperInner (expVec m) (expDualVec n)`. -/
theorem paperInner_expVec_expDualVec {a b : ℝ} (hab : a < b) {Λ : ℕ → ℝ} (hΛ : lkCondition Λ)
    (n m : ℕ) :
    paperInner (expVec a b Λ m) (expDualVec a b Λ n) =
      @ite ℂ (m = n) (Classical.propDecidable _) 1 0 := by
  rw [paperInner_apply, expVec_apply, expDualVec_apply,
    expIntervalDual_inner_expIntervalLp hab hΛ n m]
  split_ifs <;> rfl

/-- Biorthogonality of `expClosedSpanVec a b Λ` and `expClosedSpanDualVec a b Λ` in the Hilbert
subspace `expClosedSpan a b Λ`. -/
theorem isBiorthogonal_expClosedSpanVec_expClosedSpanDualVec {a b : ℝ} (hab : a < b)
    {Λ : ℕ → ℝ} (hΛ : lkCondition Λ) :
    InnerProductSpace.IsBiorthogonal ℂ (expClosedSpanVec a b Λ) (expClosedSpanDualVec a b Λ) := by
  rw [InnerProductSpace.isBiorthogonal_iff_ite]
  intro m n
  change ⟪(expClosedSpanVec a b Λ m : Lp ℂ 2 (volume.restrict (Set.Ioo a b))),
    (expClosedSpanDualVec a b Λ n : Lp ℂ 2 (volume.restrict (Set.Ioo a b)))⟫_ℂ = _
  rw [coe_expClosedSpanVec, coe_expClosedSpanDualVec, expVec_apply, expDualVec_apply]
  exact expIntervalLp_inner_expIntervalDual hab hΛ m n

/-- Uniqueness of the biorthogonal partner inside `expClosedSpan a b Λ`. -/
theorem eq_expClosedSpanDualVec_of_isBiorthogonal {a b : ℝ} (hab : a < b) {Λ : ℕ → ℝ}
    (hΛ : lkCondition Λ) {r : ℕ → expClosedSpan a b Λ}
    (hr : InnerProductSpace.IsBiorthogonal ℂ (expClosedSpanVec a b Λ) r) :
    r = expClosedSpanDualVec a b Λ :=
  (isCompleteFamily_expClosedSpanVec a b Λ).eq_of_isBiorthogonal hr
    (isBiorthogonal_expClosedSpanVec_expClosedSpanDualVec hab hΛ)

/-- Existence and uniqueness of the biorthogonal dual sequence to `expClosedSpanVec` inside the
Hilbert subspace `expClosedSpan a b Λ`. -/
theorem existsUnique_biorthogonal_in_expClosedSpan {a b : ℝ} (hab : a < b) {Λ : ℕ → ℝ}
    (hΛ : lkCondition Λ) :
    ∃! r : ℕ → expClosedSpan a b Λ,
      InnerProductSpace.IsBiorthogonal ℂ (expClosedSpanVec a b Λ) r :=
  ⟨expClosedSpanDualVec a b Λ,
    isBiorthogonal_expClosedSpanVec_expClosedSpanDualVec hab hΛ,
    fun _ hr ↦ eq_expClosedSpanDualVec_of_isBiorthogonal hab hΛ hr⟩

/-- Exponential norm decay of the biorthogonal dual vectors: for every `ε > 0`, there exists
`M > 0` independent of `n` such that `‖expDualVec a b Λ n‖ ≤ M * exp ((-b + ε) * Λ n)`. -/
theorem expDualVec_norm_le {a b : ℝ} (hab : a < b) {Λ : ℕ → ℝ} (hΛ : lkCondition Λ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M > 0, ∀ n : ℕ, ‖expDualVec a b Λ n‖ ≤ M * Real.exp ((-b + ε) * Λ n) :=
  norm_expIntervalDual_le hab hΛ hε

end BiorthogonalDual

/-! ### 2. Fourier-Type Dirichlet Series Representation -/

section FourierDirichletRepresentation

private lemma coeFn_finset_sum_expVec (a b : ℝ) (Λ : ℕ → ℝ) (N : ℕ) (c : ℕ → ℂ) :
    ((∑ m ∈ Finset.range N, c m • expVec a b Λ m :
        Lp ℂ 2 (volume.restrict (Set.Ioo a b))) : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo a b)]
      fun t : ℝ ↦ ∑ m ∈ Finset.range N, c m * Complex.exp ((Λ m : ℂ) * (t : ℂ)) := by
  induction N with
  | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      filter_upwards [Lp.coeFn_zero ℂ 2 (volume.restrict (Set.Ioo a b))] with t ht
      rw [ht]; rfl
  | succ N ih =>
      rw [Finset.sum_range_succ]
      filter_upwards [Lp.coeFn_add (∑ m ∈ Finset.range N, c m • expVec a b Λ m)
          (c N • expVec a b Λ N),
        Lp.coeFn_smul (c N) (expVec a b Λ N),
        coeFn_expIntervalLp_ae a b (Λ N), ih] with t hadd hsmul hexp hih
      rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, expVec_apply, hexp,
        expIntervalFun_eq_cexp, hih, Finset.sum_range_succ]

/-- Fourier-type half-plane Dirichlet series representation: for `a < b`, `Λ` satisfying
`lkCondition Λ`, and `f ∈ expClosedSpan a b Λ`, there exists an analytic function `g` on
`{z | z.re < b}` agreeing a.e. with `f` on `(a, b)` and admitting the compactly-uniformly
convergent Dirichlet series `∑' n, paperInner f (expDualVec a b Λ n) * exp (Λ n * z)`. -/
theorem fourierTypeDirichletRep {a b : ℝ} (hab : a < b) {Λ : ℕ → ℝ} (hΛ : lkCondition Λ)
    {f : Lp ℂ 2 (volume.restrict (Set.Ioo a b))} (hf : f ∈ expClosedSpan a b Λ) :
    ∃ g : ℂ → ℂ,
      IsHalfPlaneDirichletSeries b Λ (fun n : ℕ ↦ paperInner f (expDualVec a b Λ n)) g ∧
      (f : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo a b)] fun t : ℝ ↦ g (t : ℂ) := by
  have hf_dir : f ∈ dirichletL2Space a b Λ := by
    rwa [← expClosedSpan_eq_dirichletL2Space hab hΛ]
  obtain ⟨c, g, hg_series, hfg⟩ := hf_dir
  have hc_eq : ∀ n : ℕ, c n = paperInner f (expDualVec a b Λ n) := fun n ↦ by
    let P_n : Lp ℂ 2 (volume.restrict (Set.Ioo a b)) :=
      ∑ m ∈ Finset.range (n + 1), c m • expVec a b Λ m
    let Q_n : Lp ℂ 2 (volume.restrict (Set.Ioo a b)) := f - P_n
    have hP_inner : paperInner P_n (expDualVec a b Λ n) = c n := by
      rw [paperInner_apply, inner_sum]
      have hterm : ∀ m ∈ Finset.range (n + 1),
          ⟪expDualVec a b Λ n, c m • expVec a b Λ m⟫_ℂ = if m = n then c n else 0 :=
        fun m _ ↦ by
        rw [inner_smul_right, expDualVec_apply, expVec_apply,
          expIntervalDual_inner_expIntervalLp hab hΛ n m]
        by_cases hmn : m = n
        · subst hmn; simp
        · simp [hmn]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp
    have hdecomp : paperInner f (expDualVec a b Λ n) =
        paperInner Q_n (expDualVec a b Λ n) + c n := by
      have hf_eq : f = Q_n + P_n := by dsimp only [Q_n]; abel
      rw [hf_eq, paperInner_apply, inner_add_right, ← paperInner_apply Q_n,
        ← paperInner_apply P_n, hP_inner]
    let cTail : ℕ → ℂ := fun m ↦ if n + 1 ≤ m then c m else 0
    let gTail : ℂ → ℂ := fun z ↦
      g z - ∑ m ∈ Finset.range (n + 1), c m * Complex.exp ((Λ m : ℂ) * z)
    have hP_diffOn : DifferentiableOn ℂ
        (fun z : ℂ ↦ ∑ m ∈ Finset.range (n + 1), c m * Complex.exp ((Λ m : ℂ) * z))
        {z : ℂ | z.re < b} :=
      (Differentiable.fun_sum fun m _ ↦
        ((Complex.differentiable_exp.comp
          (differentiable_id.const_mul _)).const_mul _)).differentiableOn
    have hgTail_series : IsHalfPlaneDirichletSeries b Λ cTail gTail := by
      refine ⟨hg_series.1.sub (hP_diffOn.analyticOnNhd
        (isOpen_lt Complex.continuous_re continuous_const)), fun K hK hKb ↦ ?_⟩
      have hunif := Metric.tendstoUniformlyOn_iff.mp (hg_series.2 K hK hKb)
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := (hunif ε hε).exists_forall_of_atTop
      refine eventually_atTop.mpr ⟨max N₀ (n + 1), fun N hN z hz ↦ ?_⟩
      have hN₀' : N₀ ≤ N := (le_max_left _ _).trans hN
      have hN1' : n + 1 ≤ N := (le_max_right _ _).trans hN
      have hsplit : (∑ m ∈ Finset.range N, cTail m * Complex.exp ((Λ m : ℂ) * z)) =
          (∑ m ∈ Finset.range N, c m * Complex.exp ((Λ m : ℂ) * z)) -
            ∑ m ∈ Finset.range (n + 1), c m * Complex.exp ((Λ m : ℂ) * z) := by
        let fTerm : ℕ → ℂ := fun m ↦ c m * Complex.exp ((Λ m : ℂ) * z)
        let fTail : ℕ → ℂ := fun m ↦ cTail m * Complex.exp ((Λ m : ℂ) * z)
        have hsum_all : (∑ m ∈ Finset.range (n + 1), fTerm m) +
            ∑ m ∈ Finset.Ico (n + 1) N, fTerm m = ∑ m ∈ Finset.range N, fTerm m :=
          Finset.sum_range_add_sum_Ico fTerm hN1'
        have hsum_tail : (∑ m ∈ Finset.range (n + 1), fTail m) +
            ∑ m ∈ Finset.Ico (n + 1) N, fTail m = ∑ m ∈ Finset.range N, fTail m :=
          Finset.sum_range_add_sum_Ico fTail hN1'
        have hhead : (∑ m ∈ Finset.range (n + 1), fTail m) = 0 :=
          Finset.sum_eq_zero fun m hm ↦ by
            have hlt : ¬ n + 1 ≤ m := not_le.mpr (Finset.mem_range.mp hm)
            dsimp only [fTail, cTail]
            split_ifs
            exact zero_mul _
        have htail : ∑ m ∈ Finset.Ico (n + 1) N, fTail m =
            ∑ m ∈ Finset.Ico (n + 1) N, fTerm m :=
          Finset.sum_congr rfl fun m hm ↦ by
            have hge : n + 1 ≤ m := (Finset.mem_Ico.mp hm).1
            dsimp only [fTail, fTerm, cTail]
            split_ifs
            rfl
        change ∑ m ∈ Finset.range N, fTail m =
          (∑ m ∈ Finset.range N, fTerm m) - ∑ m ∈ Finset.range (n + 1), fTerm m
        rw [← hsum_tail, hhead, zero_add, htail, ← hsum_all]
        ring
      have hdist := hN₀ N hN₀' z hz
      rw [hsplit]
      simpa [gTail, Complex.dist_eq] using hdist
    have hQ_ae : (Q_n : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo a b)] fun t : ℝ ↦ gTail (t : ℂ) := by
      filter_upwards [Lp.coeFn_sub f P_n, hfg, coeFn_finset_sum_expVec a b Λ (n + 1) c]
        with t hsub hft hPt
      rw [hsub, Pi.sub_apply, hft, hPt]
    have hQ_mem : Q_n ∈ expSubClosedSpan a b Λ {m : ℕ | n + 1 ≤ m} := by
      rw [expSubClosedSpan_def, mem_expIntervalSubSpanClosure_iff hab hΛ]
      refine ⟨cTail, gTail, fun m hm ↦ ?_, hgTail_series, hQ_ae⟩
      have hnot : ¬ n + 1 ≤ m := hm
      dsimp only [cTail]
      split_ifs
      rfl
    have hQ_inner0 : paperInner Q_n (expDualVec a b Λ n) = 0 := by
      have hn_nmem : n ∉ {m : ℕ | n + 1 ≤ m} := by simp
      exact expIntervalDual_inner_eq_zero_of_notMem hn_nmem hQ_mem
    exact (by rw [hdecomp, hQ_inner0, zero_add] : paperInner f (expDualVec a b Λ n) = c n).symm
  have hc_fun : c = fun n : ℕ ↦ paperInner f (expDualVec a b Λ n) := funext hc_eq
  exact ⟨g, hc_fun ▸ hg_series, hfg⟩

end FourierDirichletRepresentation

/-! ### 3. Hereditary Completeness of $E_\Lambda$ in $\mathcal{H}_\Lambda(a, b)$ -/

section HereditaryCompleteness

/-- **Main Theorem (Hereditary completeness)**: if `a < b` and `Λ : ℕ → ℝ` satisfies
`lkCondition Λ`, then `{expClosedSpanVec a b Λ n}` is hereditarily complete (a strong
Markushevich basis) in the Hilbert subspace `expClosedSpan a b Λ`. -/
theorem isHereditarilyComplete_expClosedSpanVec {a b : ℝ} (hab : a < b) {Λ : ℕ → ℝ}
    (hΛ : lkCondition Λ) :
    InnerProductSpace.IsHereditarilyComplete ℂ (expClosedSpanVec a b Λ) := by
  have hexact : InnerProductSpace.IsExactFamily ℂ (expClosedSpanVec a b Λ) :=
    isExactFamily_expClosedSpanVec hab hΛ
  have hbio := isBiorthogonal_expClosedSpanVec_expClosedSpanDualVec hab hΛ
  have hdual_eq : hexact.biorthogonalDual = expClosedSpanDualVec a b Λ :=
    (hexact.eq_biorthogonalDual_of_isBiorthogonal hbio).symm
  rw [hexact.isHereditarilyComplete_iff_forall_inner_eq_zero, hdual_eq]
  intro N₁ f hf₁ hf₂
  have hf_rep := fourierTypeDirichletRep hab hΛ f.2
  obtain ⟨g, hg_series, hfg⟩ := hf_rep
  let c : ℕ → ℂ := fun n ↦ paperInner (f : Lp ℂ 2 (volume.restrict (Set.Ioo a b)))
    (expDualVec a b Λ n)
  have hc_zero : ∀ n ∉ N₁, c n = 0 := fun n hn ↦ by
    dsimp only [c]
    rw [paperInner_apply]
    exact hf₂ n hn
  have hf_N₁ : (f : Lp ℂ 2 (volume.restrict (Set.Ioo a b))) ∈ expSubClosedSpan a b Λ N₁ := by
    rw [expSubClosedSpan_def, mem_expIntervalSubSpanClosure_iff hab hΛ N₁]
    exact ⟨c, g, hc_zero, hg_series, hfg⟩
  have horth_N₁ : (f : Lp ℂ 2 (volume.restrict (Set.Ioo a b))) ∈
      (expSubClosedSpan a b Λ N₁ :
        Submodule ℂ (Lp ℂ 2 (volume.restrict (Set.Ioo a b))))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro y hy
    have hclosed : IsClosed
        {z : Lp ℂ 2 (volume.restrict (Set.Ioo a b)) |
          ⟪z, (f : Lp ℂ 2 (volume.restrict (Set.Ioo a b)))⟫_ℂ = 0} :=
      isClosed_eq (continuous_id.inner continuous_const) continuous_const
    have hsub : (Submodule.span ℂ (expVec a b Λ '' N₁) :
          Set (Lp ℂ 2 (volume.restrict (Set.Ioo a b)))) ⊆
        {z : Lp ℂ 2 (volume.restrict (Set.Ioo a b)) |
          ⟪z, (f : Lp ℂ 2 (volume.restrict (Set.Ioo a b)))⟫_ℂ = 0} := by
      intro z hz
      change ⟪z, (f : Lp ℂ 2 (volume.restrict (Set.Ioo a b)))⟫_ℂ = 0
      refine Submodule.span_induction ?_ (by simp)
        (fun u v _ _ hu hv ↦ by
          change ⟪u, (f : Lp _ _ _)⟫_ℂ = 0 at hu
          change ⟪v, (f : Lp _ _ _)⟫_ℂ = 0 at hv
          change ⟪u + v, (f : Lp _ _ _)⟫_ℂ = 0
          rw [inner_add_left, hu, hv, add_zero])
        (fun a₀ u _ hu ↦ by
          change ⟪u, (f : Lp _ _ _)⟫_ℂ = 0 at hu
          change ⟪a₀ • u, (f : Lp _ _ _)⟫_ℂ = 0
          rw [inner_smul_left, hu, mul_zero]) hz
      rintro _ ⟨n, hn, rfl⟩
      exact hf₁ n hn
    exact closure_minimal hsub hclosed hy
  have hf0 : (f : Lp ℂ 2 (volume.restrict (Set.Ioo a b))) = 0 :=
    inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp horth_N₁ _ hf_N₁)
  exact Subtype.ext hf0

/-- Mixed-system closed-span formulation of hereditary completeness in `L²((a, b), ℂ)`: for any
disjoint partition `N₁ ∪ N₂ = Set.univ`, the closed complex span of
`(expVec a b Λ '' N₁) ∪ (expDualVec a b Λ '' N₂)` in `L²((a, b), ℂ)` equals
`expClosedSpan a b Λ`. -/
theorem mixedSpan_eq_expClosedSpan {a b : ℝ} (hab : a < b) {Λ : ℕ → ℝ} (hΛ : lkCondition Λ)
    {N₁ N₂ : Set ℕ} (hdisj : Disjoint N₁ N₂) (huniv : N₁ ∪ N₂ = Set.univ) :
    (Submodule.span ℂ ((expVec a b Λ '' N₁) ∪ (expDualVec a b Λ '' N₂))).topologicalClosure =
      expClosedSpan a b Λ := by
  have hhc := isHereditarilyComplete_expClosedSpanVec hab hΛ
  rw [InnerProductSpace.isHereditarilyComplete_iff] at hhc
  obtain ⟨_, g, hbio, hpart⟩ := hhc
  have hg_eq : g = expClosedSpanDualVec a b Λ :=
    eq_expClosedSpanDualVec_of_isBiorthogonal hab hΛ hbio
  have htop := hpart N₁ N₂ hdisj huniv
  rw [hg_eq] at htop
  have hmap_sub :
      Submodule.map (expClosedSpan a b Λ).subtype
        (Submodule.span ℂ ((expClosedSpanVec a b Λ '' N₁) ∪ (expClosedSpanDualVec a b Λ '' N₂))) =
        Submodule.span ℂ ((expVec a b Λ '' N₁) ∪ (expDualVec a b Λ '' N₂)) := by
    rw [Submodule.map_span, Set.image_union, ← Set.image_comp, ← Set.image_comp]
    rfl
  refine le_antisymm ?_ ?_
  · refine (isClosed_expClosedSpan a b Λ).submodule_topologicalClosure_eq ▸
      Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)
    rintro _ (⟨n, _, rfl⟩ | ⟨n, _, rfl⟩)
    · exact expVec_mem_expClosedSpan a b Λ n
    · exact expDualVec_mem_expClosedSpan a b Λ n
  · intro x hx
    let x' : expClosedSpan a b Λ := ⟨x, hx⟩
    have hx'_mem : x' ∈ (Submodule.span ℂ ((expClosedSpanVec a b Λ '' N₁) ∪
        (expClosedSpanDualVec a b Λ '' N₂))).topologicalClosure := by
      rw [htop]
      trivial
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hx'_mem ⊢
    obtain ⟨seq, hseq_mem, hseq_tend⟩ := mem_closure_iff_seq_limit.mp hx'_mem
    refine mem_closure_iff_seq_limit.mpr
      ⟨fun k ↦ (seq k : Lp ℂ 2 (volume.restrict (Set.Ioo a b))), fun k ↦ ?_,
        (continuous_subtype_val.tendsto _).comp hseq_tend⟩
    have hmem := Submodule.mem_map_of_mem (f := (expClosedSpan a b Λ).subtype) (hseq_mem k)
    rwa [hmap_sub] at hmem

/-- The exponential system `expVec a b Λ` is not complete in `L²((a, b), ℂ)` under `a < b` and
`lkCondition Λ`, yet `expClosedSpanVec a b Λ` is hereditarily complete in `expClosedSpan a b Λ`. -/
theorem remark_not_complete_hereditarilyComplete {a b : ℝ} (hab : a < b) {Λ : ℕ → ℝ}
    (hΛ : lkCondition Λ) :
    ¬ InnerProductSpace.IsCompleteFamily ℂ (expVec a b Λ) ∧
      InnerProductSpace.IsHereditarilyComplete ℂ (expClosedSpanVec a b Λ) :=
  ⟨not_isCompleteFamily_expVec hab hΛ, isHereditarilyComplete_expClosedSpanVec hab hΛ⟩

end HereditaryCompleteness

end Papers.arxiv_2401_01132
