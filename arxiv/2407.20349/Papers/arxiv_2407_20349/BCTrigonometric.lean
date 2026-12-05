module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Misha Feigin, Leo Kaminski, Ian A. B.
   Strachan, "Legendre transforms for type $A_{n}$ and $B_{n}$ $\vee$-systems",
   arXiv:2407.20349v1, https://arxiv.org/abs/2407.20349, DOI:
   https://doi.org/10.1088/1751-8121/ad8cb3. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_20349.TypeBRationalTransform

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Type $BC_{n-1}$ Trigonometric Prepotential, Domain, and Quadratic Helpers

Formalization of the Alkadhem--Feigin type $BC_d$ ($BC_{n-1}$) trigonometric WDVV prepotential
setup in Section 5.2 of Feigin--Kaminski--Strachan (`arXiv:2407.20349v1`),
together with quadratic-polynomial and `Fin.succAbove` summation helpers for the type
$B_n \leftrightarrow BC_{n-1}$ comparison theorems:
* reflected potential `fTilde`, parameter sum `bcTrigParamSum`, constant `bcTrigH`, prepotential
  `bcTrigPotential` (`\eqref{eqn: AFBCn}`), open regularity domain `bcTrigDomain`, witness
  `bcTrigWitness`, and smoothness `contDiffOn_bcTrigPotential`;
* quadratic polynomial algebra (`quadPoly_smul`, `quadPoly_add`, `quadPoly_sum`,
  `quadPoly_comp_linear`), slit-plane reflection bridge `cothDiff_quadPoly_of_linear`, and
  `Fin.succAbove` index-summation identities.

## Main declarations

* `Papers.arxiv_2407_20349.fTilde`, `Papers.arxiv_2407_20349.bcTrigParamSum`,
  `Papers.arxiv_2407_20349.bcTrigH`, `Papers.arxiv_2407_20349.bcTrigPotential`,
  `Papers.arxiv_2407_20349.bcTrigDomain`, `Papers.arxiv_2407_20349.isOpen_bcTrigDomain`,
  `Papers.arxiv_2407_20349.bcTrigWitness`,
  `Papers.arxiv_2407_20349.bcTrigWitness_slit_both`,
  `Papers.arxiv_2407_20349.bcTrigWitness_mem_bcTrigDomain`,
  `Papers.arxiv_2407_20349.bcTrigDomain_nonempty`,
  `Papers.arxiv_2407_20349.contDiffOn_bcTrigPotential`
* `Papers.arxiv_2407_20349.quadPoly_smul`, `Papers.arxiv_2407_20349.quadPoly_add`,
  `Papers.arxiv_2407_20349.quadPoly_sum`, `Papers.arxiv_2407_20349.quadPoly_comp_linear`,
  `Papers.arxiv_2407_20349.sum_ne_succAbove`, `Papers.arxiv_2407_20349.sum_pair_succAbove`,
  `Papers.arxiv_2407_20349.cothDiff_quadPoly_of_linear`

## Source correspondence

Corresponds to `main.tex` Section 5.2 (`\label{sn.Bnr2t}`,
lines 1089--1110): `\eqref{eqn: AFBCn}`, `\eqref{eqn.BCn.h}`, `\eqref{eqn.BCn.M}`, and
`\eqref{eqn: ftilde def}`.

## Formalization notes

None in the $BC_{n-1}$ prepotential setup; see `ComparisonTypeB.lean`,
`ComparisonTypeBInverse.lean`, `SourceCounterexamples.lean`, and
`Papers/arxiv_2407_20349/README.md` (`## Formalization Notes`) for Theorems 5.2 and 5.3.
-/

public section

namespace Papers.arxiv_2407_20349

open Filter Matrix Set
open scoped ContDiff Topology

/-! ### Type $BC_d$ Trigonometric Prepotential and Regularity Domain -/

section BCTrigPotential

variable {d : ℕ}

/-- Reflected trigonometric potential $\tilde{f}(z) = -f(-i z)$ (`\eqref{eqn: ftilde def}`). -/
noncomputable def fTilde (z : ℂ) : ℂ :=
  -Complex.cothPotential (-Complex.I * z)

/-- Definitional unfolding of `fTilde`. -/
theorem fTilde_def (z : ℂ) : fTilde z = -Complex.cothPotential (-Complex.I * z) := by rfl

/-- Sum of type $BC_d$ multiplicity parameters $M = \sum_{i=1}^d m_i$ (`\eqref{eqn.BCn.M}`). -/
def bcTrigParamSum (m : Fin d → ℂ) : ℂ :=
  ∑ i : Fin d, m i

/-- Definitional unfolding of `bcTrigParamSum`. -/
theorem bcTrigParamSum_def (m : Fin d → ℂ) : bcTrigParamSum m = ∑ i : Fin d, m i := by rfl

/-- Constant $h = r + 4s + 2q(M - 1)$ for the type $BC_d$ trigonometric prepotential
(`\eqref{eqn.BCn.h}`). -/
def bcTrigH (q r s : ℂ) (m : Fin d → ℂ) : ℂ :=
  r + 4 * s + 2 * q * (bcTrigParamSum m - 1)

/-- Definitional unfolding of `bcTrigH`. -/
theorem bcTrigH_def (q r s : ℂ) (m : Fin d → ℂ) :
    bcTrigH q r s m = r + 4 * s + 2 * q * (bcTrigParamSum m - 1) := by rfl

/-- The Alkadhem--Feigin type $BC_d$ ($BC_{n-1}$) trigonometric WDVV prepotential
$\widetilde{F}(\xi)$ (`\eqref{eqn: AFBCn}`). -/
noncomputable def bcTrigPotential (q r s lam : ℂ) (m : Fin d → ℂ)
    (ξ : Fin (d + 1) → ℂ) : ℂ :=
  (1 / 3 : ℂ) * ξ 0 ^ 3 +
    bcTrigH q r s m * ξ 0 * (∑ i : Fin d, m i * ξ i.succ ^ 2) +
    lam * r * (∑ i : Fin d, m i * fTilde (ξ i.succ)) +
    lam * (∑ i : Fin d, (s * m i + (1 / 2 : ℂ) * q * m i * (m i - 1)) * fTilde (2 * ξ i.succ)) +
    lam * q * ∑ i : Fin d, ∑ j : Fin d,
      if i < j then m i * m j * (fTilde (ξ i.succ + ξ j.succ) + fTilde (ξ i.succ - ξ j.succ))
      else 0

/-- Definitional unfolding of `bcTrigPotential`. -/
theorem bcTrigPotential_def (q r s lam : ℂ) (m : Fin d → ℂ) (ξ : Fin (d + 1) → ℂ) :
    bcTrigPotential q r s lam m ξ =
      (1 / 3 : ℂ) * ξ 0 ^ 3 +
        bcTrigH q r s m * ξ 0 * (∑ i : Fin d, m i * ξ i.succ ^ 2) +
        lam * r * (∑ i : Fin d, m i * fTilde (ξ i.succ)) +
        lam * (∑ i : Fin d,
          (s * m i + (1 / 2 : ℂ) * q * m i * (m i - 1)) * fTilde (2 * ξ i.succ)) +
        lam * q * ∑ i : Fin d, ∑ j : Fin d,
          if i < j then
            m i * m j * (fTilde (ξ i.succ + ξ j.succ) + fTilde (ξ i.succ - ξ j.succ))
          else 0 := by
  rfl

/-- Regularity domain for `bcTrigPotential` in `Fin (d + 1) → ℂ`, where every argument of
`fTilde` avoids the branch cut of `Complex.cothPotential`. -/
def bcTrigDomain (d : ℕ) : Set (Fin (d + 1) → ℂ) :=
  {ξ | (∀ i : Fin d,
      1 - Complex.exp (2 * Complex.I * ξ i.succ) ∈ Complex.slitPlane ∧
      1 - Complex.exp (4 * Complex.I * ξ i.succ) ∈ Complex.slitPlane) ∧
    (∀ i j : Fin d, i < j →
      1 - Complex.exp (2 * Complex.I * (ξ i.succ + ξ j.succ)) ∈ Complex.slitPlane ∧
      1 - Complex.exp (2 * Complex.I * (ξ i.succ - ξ j.succ)) ∈ Complex.slitPlane)}

/-- Membership characterization of `bcTrigDomain`. -/
theorem bcTrigDomain_def (d : ℕ) (ξ : Fin (d + 1) → ℂ) :
    ξ ∈ bcTrigDomain d ↔
      (∀ i : Fin d,
        1 - Complex.exp (2 * Complex.I * ξ i.succ) ∈ Complex.slitPlane ∧
        1 - Complex.exp (4 * Complex.I * ξ i.succ) ∈ Complex.slitPlane) ∧
      (∀ i j : Fin d, i < j →
        1 - Complex.exp (2 * Complex.I * (ξ i.succ + ξ j.succ)) ∈ Complex.slitPlane ∧
        1 - Complex.exp (2 * Complex.I * (ξ i.succ - ξ j.succ)) ∈ Complex.slitPlane) := by
  rfl

/-- `bcTrigDomain d` is open in `Fin (d + 1) → ℂ`. -/
theorem isOpen_bcTrigDomain (d : ℕ) : IsOpen (bcTrigDomain d) := by
  have hopen : ∀ (a : ℂ) (L : (Fin (d + 1) → ℂ) → ℂ), Continuous L →
      IsOpen {ξ : Fin (d + 1) → ℂ | 1 - Complex.exp (a * L ξ) ∈ Complex.slitPlane} :=
    fun a L hL ↦ Complex.isOpen_slitPlane.preimage
      (continuous_const.sub (Complex.continuous_exp.comp (continuous_const.mul hL)))
  have h1 : IsOpen {ξ : Fin (d + 1) → ℂ | ∀ i : Fin d,
      1 - Complex.exp (2 * Complex.I * ξ i.succ) ∈ Complex.slitPlane ∧
      1 - Complex.exp (4 * Complex.I * ξ i.succ) ∈ Complex.slitPlane} := by
    rw [show {ξ : Fin (d + 1) → ℂ | ∀ i : Fin d,
        1 - Complex.exp (2 * Complex.I * ξ i.succ) ∈ Complex.slitPlane ∧
        1 - Complex.exp (4 * Complex.I * ξ i.succ) ∈ Complex.slitPlane} =
        ⋂ i : Fin d,
          {ξ : Fin (d + 1) → ℂ |
            1 - Complex.exp (2 * Complex.I * ξ i.succ) ∈ Complex.slitPlane ∧
            1 - Complex.exp (4 * Complex.I * ξ i.succ) ∈ Complex.slitPlane} by ext; simp]
    exact isOpen_iInter_of_finite fun i ↦
      (hopen _ _ (continuous_apply i.succ)).inter (hopen _ _ (continuous_apply i.succ))
  have h2 : IsOpen {ξ : Fin (d + 1) → ℂ | ∀ i j : Fin d, i < j →
      1 - Complex.exp (2 * Complex.I * (ξ i.succ + ξ j.succ)) ∈ Complex.slitPlane ∧
      1 - Complex.exp (2 * Complex.I * (ξ i.succ - ξ j.succ)) ∈ Complex.slitPlane} := by
    rw [show {ξ : Fin (d + 1) → ℂ | ∀ i j : Fin d, i < j →
        1 - Complex.exp (2 * Complex.I * (ξ i.succ + ξ j.succ)) ∈ Complex.slitPlane ∧
        1 - Complex.exp (2 * Complex.I * (ξ i.succ - ξ j.succ)) ∈ Complex.slitPlane} =
        ⋂ i : Fin d, ⋂ j : Fin d, ⋂ (_ : i < j),
          {ξ : Fin (d + 1) → ℂ |
            1 - Complex.exp (2 * Complex.I * (ξ i.succ + ξ j.succ)) ∈ Complex.slitPlane ∧
            1 - Complex.exp (2 * Complex.I * (ξ i.succ - ξ j.succ)) ∈ Complex.slitPlane} by
      ext; simp]
    refine isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
      isOpen_iInter_of_finite fun _ ↦ ?_
    exact (hopen _ _ ((continuous_apply i.succ).add (continuous_apply j.succ))).inter
      (hopen _ _ ((continuous_apply i.succ).sub (continuous_apply j.succ)))
  rw [show bcTrigDomain d =
      {ξ | ∀ i : Fin d,
        1 - Complex.exp (2 * Complex.I * ξ i.succ) ∈ Complex.slitPlane ∧
        1 - Complex.exp (4 * Complex.I * ξ i.succ) ∈ Complex.slitPlane} ∩
      {ξ | ∀ i j : Fin d, i < j →
        1 - Complex.exp (2 * Complex.I * (ξ i.succ + ξ j.succ)) ∈ Complex.slitPlane ∧
        1 - Complex.exp (2 * Complex.I * (ξ i.succ - ξ j.succ)) ∈ Complex.slitPlane} from rfl]
  exact h1.inter h2

/-- Canonical real witness point inside `bcTrigDomain d`: $\xi_0 = 0$ and
$\xi_{\alpha + 1} = \frac{\alpha + 1}{8(d + 1)}$. -/
noncomputable def bcTrigWitness (d : ℕ) : Fin (d + 1) → ℂ :=
  Fin.cases 0 (fun α : Fin d ↦ ((((α : ℕ) + 1 : ℝ) / (8 * ((d : ℝ) + 1)) : ℝ) : ℂ))

/-- Definitional unfolding of `bcTrigWitness`. -/
theorem bcTrigWitness_def (d : ℕ) :
    bcTrigWitness d =
      Fin.cases 0 (fun α : Fin d ↦ ((((α : ℕ) + 1 : ℝ) / (8 * ((d : ℝ) + 1)) : ℝ) : ℂ)) := by
  rfl

/-- Zero-coordinate evaluation of `bcTrigWitness`. -/
@[simp, grind =]
theorem bcTrigWitness_zero (d : ℕ) : bcTrigWitness d 0 = 0 := by rfl

/-- Successor-coordinate evaluation of `bcTrigWitness`. -/
@[simp, grind =]
theorem bcTrigWitness_succ (d : ℕ) (α : Fin d) :
    bcTrigWitness d α.succ = ((((α : ℕ) + 1 : ℝ) / (8 * ((d : ℝ) + 1)) : ℝ) : ℂ) := by
  rfl

private lemma one_sub_exp_real_mul_I_slit {θ : ℝ} (h0 : 0 < θ) (hpi : θ < Real.pi) :
    1 - Complex.exp ((θ : ℂ) * Complex.I) ∈ Complex.slitPlane ∧
      1 - Complex.exp (-((θ : ℂ) * Complex.I)) ∈ Complex.slitPlane := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 hpi
  have hcos : Real.cos θ < 1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
  refine ⟨Or.inl ?_, Or.inl ?_⟩
  · rw [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re]; linarith
  · rw [show -((θ : ℂ) * Complex.I) = (((-θ : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg]; linarith

private lemma bcTrigWitness_val_bounds {d : ℕ} (i : Fin d) :
    0 < ((i : ℕ) + 1 : ℝ) / (8 * ((d : ℝ) + 1)) ∧
      ((i : ℕ) + 1 : ℝ) / (8 * ((d : ℝ) + 1)) < 1 / 8 := by
  have hpos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hi : ((i : ℕ) : ℝ) + 1 < (d : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ i.isLt
  refine ⟨div_pos (by positivity) (by positivity), ?_⟩
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith

/-- Two-sided slit-plane bounds at `bcTrigWitness d` for both $+2\mathrm{i}\xi$ and
$-2\mathrm{i}\xi$ arguments. -/
theorem bcTrigWitness_slit_both (d : ℕ) :
    (∀ i : Fin d,
      (1 - Complex.exp (2 * Complex.I * bcTrigWitness d i.succ) ∈ Complex.slitPlane ∧
        1 - Complex.exp (-(2 * Complex.I * bcTrigWitness d i.succ)) ∈ Complex.slitPlane) ∧
      (1 - Complex.exp (4 * Complex.I * bcTrigWitness d i.succ) ∈ Complex.slitPlane ∧
        1 - Complex.exp (-(4 * Complex.I * bcTrigWitness d i.succ)) ∈ Complex.slitPlane)) ∧
    (∀ i j : Fin d, i < j →
      (1 - Complex.exp (2 * Complex.I * (bcTrigWitness d i.succ + bcTrigWitness d j.succ)) ∈
          Complex.slitPlane ∧
        1 - Complex.exp (-(2 * Complex.I * (bcTrigWitness d i.succ + bcTrigWitness d j.succ))) ∈
          Complex.slitPlane) ∧
      (1 - Complex.exp (2 * Complex.I * (bcTrigWitness d i.succ - bcTrigWitness d j.succ)) ∈
          Complex.slitPlane ∧
        1 - Complex.exp (-(2 * Complex.I * (bcTrigWitness d i.succ - bcTrigWitness d j.succ))) ∈
          Complex.slitPlane)) := by
  have hpi := Real.two_le_pi
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · obtain ⟨h0, h1⟩ := bcTrigWitness_val_bounds i
    set t : ℝ := ((i : ℕ) + 1 : ℝ) / (8 * ((d : ℝ) + 1))
    have h2 := one_sub_exp_real_mul_I_slit (θ := 2 * t) (by linarith) (by linarith)
    have h4 := one_sub_exp_real_mul_I_slit (θ := 4 * t) (by linarith) (by linarith)
    rw [show 2 * Complex.I * bcTrigWitness d i.succ = ((2 * t : ℝ) : ℂ) * Complex.I by
        simp only [bcTrigWitness_succ, t]; push_cast; ring,
      show 4 * Complex.I * bcTrigWitness d i.succ = ((4 * t : ℝ) : ℂ) * Complex.I by
        simp only [bcTrigWitness_succ, t]; push_cast; ring]
    exact ⟨h2, h4⟩
  · obtain ⟨hi0, hi1⟩ := bcTrigWitness_val_bounds i
    obtain ⟨hj0, hj1⟩ := bcTrigWitness_val_bounds j
    set ti : ℝ := ((i : ℕ) + 1 : ℝ) / (8 * ((d : ℝ) + 1))
    set tj : ℝ := ((j : ℕ) + 1 : ℝ) / (8 * ((d : ℝ) + 1))
    have hlt : ti < tj :=
      div_lt_div_of_pos_right (by exact_mod_cast Nat.succ_lt_succ hij) (by positivity)
    have ha := one_sub_exp_real_mul_I_slit (θ := 2 * (ti + tj)) (by linarith) (by linarith)
    have hs := one_sub_exp_real_mul_I_slit (θ := 2 * (tj - ti)) (by linarith) (by linarith)
    rw [show 2 * Complex.I * (bcTrigWitness d i.succ + bcTrigWitness d j.succ) =
        ((2 * (ti + tj) : ℝ) : ℂ) * Complex.I by
        simp only [bcTrigWitness_succ, ti, tj]; push_cast; ring,
      show 2 * Complex.I * (bcTrigWitness d i.succ - bcTrigWitness d j.succ) =
        -(((2 * (tj - ti) : ℝ) : ℂ) * Complex.I) by
        simp only [bcTrigWitness_succ, ti, tj]; push_cast; ring, neg_neg]
    exact ⟨ha, ⟨hs.2, hs.1⟩⟩

/-- `bcTrigWitness d` lies in `bcTrigDomain d`. -/
theorem bcTrigWitness_mem_bcTrigDomain (d : ℕ) : bcTrigWitness d ∈ bcTrigDomain d := by
  have h := bcTrigWitness_slit_both d
  exact (bcTrigDomain_def d _).mpr
    ⟨fun i ↦ ⟨(h.1 i).1.1, (h.1 i).2.1⟩, fun i j hij ↦ ⟨(h.2 i j hij).1.1, (h.2 i j hij).2.1⟩⟩

/-- `bcTrigDomain d` is nonempty for every `d : ℕ`. -/
theorem bcTrigDomain_nonempty (d : ℕ) : (bcTrigDomain d).Nonempty :=
  ⟨bcTrigWitness d, bcTrigWitness_mem_bcTrigDomain d⟩

private lemma contDiffAt_fTilde {z : ℂ}
    (hz : 1 - Complex.exp (2 * Complex.I * z) ∈ Complex.slitPlane) {r_ord : ℕ∞ω} :
    ContDiffAt ℂ r_ord fTilde z := by
  rw [show fTilde = fun w ↦ -Complex.cothPotential (-Complex.I * w) from funext fTilde_def]
  have hz' : 1 - Complex.exp (-2 * (-Complex.I * z)) ∈ Complex.slitPlane := by
    rwa [show -2 * (-Complex.I * z) = 2 * Complex.I * z by ring]
  exact ((Complex.contDiffAt_cothPotential hz').comp z
    (contDiffAt_const.mul contDiffAt_id)).neg

/-- `bcTrigPotential q r s lam m` is $C^r$ (for any $r$) on `bcTrigDomain d`. -/
theorem contDiffOn_bcTrigPotential (q r s lam : ℂ) (m : Fin d → ℂ) {r_ord : ℕ∞ω} :
    ContDiffOn ℂ r_ord (bcTrigPotential q r s lam m) (bcTrigDomain d) := fun ξ hξ ↦ by
  rw [show bcTrigPotential q r s lam m = fun y ↦
      (1 / 3 : ℂ) * y 0 ^ 3 +
        bcTrigH q r s m * y 0 * (∑ i : Fin d, m i * y i.succ ^ 2) +
        lam * r * (∑ i : Fin d, m i * fTilde (y i.succ)) +
        lam * (∑ i : Fin d,
          (s * m i + (1 / 2 : ℂ) * q * m i * (m i - 1)) * fTilde (2 * y i.succ)) +
        lam * q * ∑ i : Fin d, ∑ j : Fin d,
          if i < j then
            m i * m j * (fTilde (y i.succ + y j.succ) + fTilde (y i.succ - y j.succ))
          else 0 from funext (bcTrigPotential_def q r s lam m)]
  rcases (bcTrigDomain_def d ξ).mp hξ with ⟨h1, h2⟩
  have hc1 : ContDiffAt ℂ r_ord (fun y : Fin (d + 1) → ℂ ↦ (1 / 3 : ℂ) * y 0 ^ 3) ξ :=
    contDiffAt_const.mul ((contDiffAt_apply ℂ _ 0 ξ).pow 3)
  have hc2 : ContDiffAt ℂ r_ord (fun y : Fin (d + 1) → ℂ ↦
      bcTrigH q r s m * y 0 * (∑ i : Fin d, m i * y i.succ ^ 2)) ξ :=
    (contDiffAt_const.mul (contDiffAt_apply ℂ _ 0 ξ)).mul
      (ContDiffAt.sum fun i _ ↦ contDiffAt_const.mul ((contDiffAt_apply ℂ _ i.succ ξ).pow 2))
  have hc3 : ContDiffAt ℂ r_ord (fun y : Fin (d + 1) → ℂ ↦
      lam * r * (∑ i : Fin d, m i * fTilde (y i.succ))) ξ :=
    contDiffAt_const.mul (ContDiffAt.sum fun i _ ↦
      contDiffAt_const.mul
        ((contDiffAt_fTilde (h1 i).1).comp (g := fTilde) ξ (contDiffAt_apply ℂ _ i.succ ξ)))
  have hc4 : ContDiffAt ℂ r_ord (fun y : Fin (d + 1) → ℂ ↦
      lam * (∑ i : Fin d,
        (s * m i + (1 / 2 : ℂ) * q * m i * (m i - 1)) * fTilde (2 * y i.succ))) ξ :=
    contDiffAt_const.mul (ContDiffAt.sum fun i _ ↦ contDiffAt_const.mul
      ((contDiffAt_fTilde (by rw [show 2 * Complex.I * (2 * ξ i.succ) =
          4 * Complex.I * ξ i.succ by ring]; exact (h1 i).2)).comp (g := fTilde) ξ
        (contDiffAt_const.mul (contDiffAt_apply ℂ _ i.succ ξ))))
  have hc5 : ContDiffAt ℂ r_ord (fun y : Fin (d + 1) → ℂ ↦
      lam * q * ∑ i : Fin d, ∑ j : Fin d,
        if i < j then
          m i * m j * (fTilde (y i.succ + y j.succ) + fTilde (y i.succ - y j.succ))
        else 0) ξ := by
    refine contDiffAt_const.mul (ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦ ?_)
    by_cases hij : i < j
    · have hterm := (contDiffAt_const (c := m i * m j)).mul
        (((contDiffAt_fTilde (h2 i j hij).1 (r_ord := r_ord)).comp (g := fTilde) ξ
            ((contDiffAt_apply ℂ _ i.succ ξ).add (contDiffAt_apply ℂ _ j.succ ξ))).add
          ((contDiffAt_fTilde (h2 i j hij).2 (r_ord := r_ord)).comp (g := fTilde) ξ
            ((contDiffAt_apply ℂ _ i.succ ξ).sub (contDiffAt_apply ℂ _ j.succ ξ))))
      exact hterm.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd hij h)
    · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hij)
  exact ((((hc1.add hc2).add hc3).add hc4).add hc5).contDiffWithinAt

end BCTrigPotential

/-! ### Auxiliary Linear and Quadratic Helpers -/

section QuadLinearHelpers

variable {m : ℕ}

private lemma linear_eq_sum_single (L : (Fin m → ℂ) →ₗ[ℂ] ℂ) (x : Fin m → ℂ) :
    L x = ∑ i : Fin m, L (Pi.single i 1) * x i := by
  have hx : x = ∑ i : Fin m, x i • Pi.single i (1 : ℂ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

private lemma isOpen_image_linear_of_ne_zero (L : (Fin m → ℂ) →ₗ[ℂ] ℂ) {r : Fin m}
    (hr : L (Pi.single r 1) ≠ 0) {U : Set (Fin m → ℂ)} (hU : IsOpen U) :
    IsOpen (L '' U) := by
  set c := L (Pi.single r 1)
  rw [Metric.isOpen_iff]; rintro _ ⟨x₀, hx₀, rfl⟩
  obtain ⟨ε, hε0, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  refine ⟨‖c‖ * ε, mul_pos (norm_pos_iff.mpr hr) hε0, fun z hz ↦ ?_⟩
  let t : ℂ := c⁻¹ * (z - L x₀)
  refine ⟨x₀ + t • Pi.single r 1, hball ?_, ?_⟩
  · rw [Metric.mem_ball, dist_pi_lt_iff hε0]; intro j; by_cases hj : j = r
    · subst hj; simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
        dist_eq_norm, add_sub_cancel_left, t, norm_mul, norm_inv]
      rw [Metric.mem_ball, dist_eq_norm] at hz
      calc ‖c‖⁻¹ * ‖z - L x₀‖ < ‖c‖⁻¹ * (‖c‖ * ε) :=
            mul_lt_mul_of_pos_left hz (inv_pos.mpr (norm_pos_iff.mpr hr))
        _ = ε := inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hr) ε
    · simp [hj, hε0]
  · rw [map_add, map_smul, smul_eq_mul, show L (Pi.single r 1) = c from rfl,
      show t * c = z - L x₀ by dsimp only [t]; field_simp [hr]]; ring

private lemma quadPoly_of_linear (a b c : ℂ) (L : (Fin m → ℂ) →ₗ[ℂ] ℂ) (x : Fin m → ℂ) :
    a * L x ^ 2 + b * L x + c =
      quadPoly c (fun p ↦ b * L (Pi.single p 1))
        (Matrix.of fun p q ↦ a * L (Pi.single p 1) * L (Pi.single q 1)) x := by
  rw [quadPoly_def, linear_eq_sum_single L x, Finset.mul_sum, sq, Finset.sum_mul, Finset.mul_sum]
  have h1 : (∑ p : Fin m, b * (L (Pi.single p 1) * x p)) =
      ∑ p : Fin m, b * L (Pi.single p 1) * x p := Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : (∑ p : Fin m, a * (L (Pi.single p 1) * x p * ∑ q : Fin m, L (Pi.single q 1) * x q)) =
      ∑ p : Fin m, ∑ q : Fin m, a * L (Pi.single p 1) * L (Pi.single q 1) * x p * x q :=
    Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp only [Matrix.of_apply]; rw [h1, h2]; ring

/-- Scalar multiplication distributes over `quadPoly`. -/
theorem quadPoly_smul (w c0 : ℂ) (c1 : Fin m → ℂ) (q2 : Matrix (Fin m) (Fin m) ℂ)
    (x : Fin m → ℂ) :
    w * quadPoly c0 c1 q2 x =
      quadPoly (w * c0) (fun p ↦ w * c1 p) (Matrix.of fun p q ↦ w * q2 p q) x := by
  rw [quadPoly_def, quadPoly_def, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp; ring

/-- Addition of two `quadPoly` values combines their coefficients pointwise. -/
theorem quadPoly_add (c0 c0' : ℂ) (c1 c1' : Fin m → ℂ)
    (q2 q2' : Matrix (Fin m) (Fin m) ℂ) (x : Fin m → ℂ) :
    quadPoly c0 c1 q2 x + quadPoly c0' c1' q2' x =
      quadPoly (c0 + c0') (fun p ↦ c1 p + c1' p) (Matrix.of fun p q ↦ q2 p q + q2' p q) x := by
  rw [quadPoly_def, quadPoly_def, quadPoly_def]
  have h1 : (∑ i : Fin m, (c1 i + c1' i) * x i) =
      (∑ i : Fin m, c1 i * x i) + ∑ i : Fin m, c1' i * x i := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : (∑ i : Fin m, ∑ j : Fin m, (q2 i j + q2' i j) * x i * x j) =
      (∑ i : Fin m, ∑ j : Fin m, q2 i j * x i * x j) +
        ∑ i : Fin m, ∑ j : Fin m, q2' i j * x i * x j := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp only [Matrix.of_apply]; rw [h1, h2]; ring

/-- Finite sums of `quadPoly` polynomials form a `quadPoly`. -/
theorem quadPoly_sum {ι : Type*} (s : Finset ι) (c0 : ι → ℂ) (c1 : ι → Fin m → ℂ)
    (q2 : ι → Matrix (Fin m) (Fin m) ℂ) (x : Fin m → ℂ) :
    (∑ a ∈ s, quadPoly (c0 a) (c1 a) (q2 a) x) =
      quadPoly (∑ a ∈ s, c0 a) (fun p ↦ ∑ a ∈ s, c1 a p)
        (Matrix.of fun p q ↦ ∑ a ∈ s, q2 a p q) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [quadPoly_def]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih, quadPoly_add]; simp only [Finset.sum_insert ha, Matrix.of_apply]

/-- Precomposing `quadPoly` with a `ℂ`-linear map yields another `quadPoly`. -/
theorem quadPoly_comp_linear (c0 : ℂ) (c1 : Fin m → ℂ) (q2 : Matrix (Fin m) (Fin m) ℂ)
    (L : (Fin m → ℂ) →ₗ[ℂ] (Fin m → ℂ)) (x : Fin m → ℂ) :
    quadPoly c0 c1 q2 (L x) =
      quadPoly c0 (fun p ↦ ∑ i : Fin m, c1 i * L (Pi.single p 1) i)
        (Matrix.of fun p q ↦ ∑ i : Fin m, ∑ j : Fin m,
          q2 i j * L (Pi.single p 1) i * L (Pi.single q 1) j) x := by
  have hL : ∀ i : Fin m, L x i = ∑ p : Fin m, L (Pi.single p 1) i * x p := fun i ↦
    linear_eq_sum_single ((LinearMap.proj i).comp L) x
  rw [quadPoly_def, quadPoly_def]
  have h1 : (∑ i : Fin m, c1 i * L x i) =
      ∑ p : Fin m, (∑ i : Fin m, c1 i * L (Pi.single p 1) i) * x p := by
    simp_rw [hL, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : (∑ i : Fin m, ∑ j : Fin m, q2 i j * L x i * L x j) =
      ∑ p : Fin m, ∑ q : Fin m,
        (∑ i : Fin m, ∑ j : Fin m, q2 i j * L (Pi.single p 1) i * L (Pi.single q 1) j) *
          x p * x q := by
    simp_rw [hL, Finset.mul_sum, Finset.sum_mul]
    calc (∑ i : Fin m, ∑ j : Fin m, ∑ q : Fin m, ∑ p : Fin m,
            q2 i j * (L (Pi.single p 1) i * x p) * (L (Pi.single q 1) j * x q))
        = ∑ i : Fin m, ∑ j : Fin m, ∑ p : Fin m, ∑ q : Fin m,
            q2 i j * L (Pi.single p 1) i * L (Pi.single q 1) j * x p * x q :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ p : Fin m, ∑ q : Fin m, ∑ i : Fin m, ∑ j : Fin m,
            q2 i j * L (Pi.single p 1) i * L (Pi.single q 1) j * x p * x q := by
          conv_lhs => enter [2, i]; rw [Finset.sum_comm]; enter [2, p]; rw [Finset.sum_comm]
          rw [Finset.sum_comm]; conv_lhs => enter [2, p]; rw [Finset.sum_comm]
      _ = _ := by rfl
  simp only [Matrix.of_apply]; rw [h1, h2]

/-- Reindexing a punctured `Fin (d + 1)` sum via `γ.succAbove`. -/
theorem sum_ne_succAbove {d : ℕ} (γ : Fin (d + 1)) (F : Fin (d + 1) → ℂ) :
    (∑ a : Fin (d + 1), if a = γ then 0 else F a) = ∑ i : Fin d, F (γ.succAbove i) := by
  rw [Fin.sum_univ_succAbove _ γ]; simp [Fin.succAbove_ne]

/-- Reindexing a punctured upper-triangular `Fin (d + 1)` pair sum via `γ.succAbove`. -/
theorem sum_pair_succAbove {d : ℕ} (γ : Fin (d + 1)) (F : Fin (d + 1) → Fin (d + 1) → ℂ) :
    (∑ a : Fin (d + 1), ∑ b : Fin (d + 1), if a < b ∧ a ≠ γ ∧ b ≠ γ then F a b else 0) =
      ∑ i : Fin d, ∑ j : Fin d, if i < j then F (γ.succAbove i) (γ.succAbove j) else 0 := by
  rw [Fin.sum_univ_succAbove _ γ]
  simp only [ne_eq, not_true_eq_false, false_and, and_false, ↓reduceIte, Finset.sum_const_zero,
    zero_add]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_succAbove _ γ]
  simp only [not_true_eq_false, and_false, ↓reduceIte, zero_add]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp [Fin.succAbove_ne, γ.succAbove_lt_succAbove_iff]

/-- On an open preconnected set where $\pm 2 L(x)$ stay off the branch cut $(-\infty, 0]$,
`cothPotential (L x) - cothPotential (-L x)` is a quadratic polynomial in `x`. -/
theorem cothDiff_quadPoly_of_linear (L : (Fin m → ℂ) →ₗ[ℂ] ℂ) {r : Fin m}
    (hr : L (Pi.single r 1) ≠ 0) {U : Set (Fin m → ℂ)} (hU_open : IsOpen U)
    (hU_conn : IsPreconnected U)
    (hneg : ∀ x ∈ U, 1 - Complex.exp (-2 * L x) ∈ Complex.slitPlane)
    (hpos : ∀ x ∈ U, 1 - Complex.exp (2 * L x) ∈ Complex.slitPlane) :
    ∃ (c0 : ℂ) (c1 : Fin m → ℂ) (q2 : Matrix (Fin m) (Fin m) ℂ),
      ∀ x ∈ U, Complex.cothPotential (L x) - Complex.cothPotential (-L x) =
        quadPoly c0 c1 q2 x := by
  obtain ⟨a, b, c, habc⟩ := Complex.cothPotential_sub_cothPotential_neg_of_slit
    (isOpen_image_linear_of_ne_zero L hr hU_open)
    (hU_conn.image L L.continuous_of_finiteDimensional.continuousOn)
    (by rintro _ ⟨x, hx, rfl⟩; exact hneg x hx) (by rintro _ ⟨x, hx, rfl⟩; exact hpos x hx)
  exact ⟨c, fun p ↦ b * L (Pi.single p 1),
    Matrix.of fun p q ↦ a * L (Pi.single p 1) * L (Pi.single q 1), fun x hx ↦
    (habc (L x) ⟨x, hx, rfl⟩).trans (quadPoly_of_linear a b c L x)⟩

end QuadLinearHelpers

end Papers.arxiv_2407_20349
