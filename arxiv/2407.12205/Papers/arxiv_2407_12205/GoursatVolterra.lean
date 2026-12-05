module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Imanuvilov, Masahiro Yamamoto,
   "One-dimensional coefficient inverse problems by transformation operators", arXiv:2407.12205,
   https://arxiv.org/abs/2407.12205, DOI: https://doi.org/10.1088/1361-6420/adcf13. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2407_12205.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Goursat Domains, Matrix Norm Bridges, and Characteristic Volterra Estimates

Develops the triangular physical and characteristic domains (`omegaClosed`, `omegaOpen`,
`charDomain`, `charDomainOpen`), `Matrix.Norms.Operator` continuity/differentiability/integral
bridges, interval supremum norms (`supNormIcc`), and the weighted Gronwall estimate
(`volterra_char_bound`) for the characteristic Volterra operator.

## Main declarations

* `Papers.«arxiv-2407.12205».omegaClosed`, `omegaOpen`, `omegaSub`, `charDomain`,
  `charDomainOpen`, `toChar`, `fromChar`: closed/open triangular Goursat domains and
  characteristic coordinate maps.
* `Papers.«arxiv-2407.12205».continuousOn_matrix_iff`, `isC0MatrixOn_iff_continuousOn`,
  `contDiffOn_matrix_iff`, `contDiff_matrix_iff`, `isC1MatrixOn_iff_contDiffOn`,
  `intervalIntegral_matrix_apply`: bridges between entrywise regularity and `Matrix.Norms.Operator`.
* `Papers.«arxiv-2407.12205».supNormIcc`: supremum norm over `[0, x]`.
* `Papers.«arxiv-2407.12205».termJ1`, `termJ2`, `termJ1_add_termJ2_eq`,
  `volterra_char_bound`: characteristic Volterra double integrals and weighted Gronwall bound.

## Source correspondence

* `main.tex` (`arXiv:2407.12205v1`):
  - Section 2, lines 724–744: domain `Ω` and `Ω_x` (`omegaOpen`, `omegaClosed`, `omegaSub`).
  - Section 2, lines 1032–1052: truncated domain `Ω_x` and Volterra estimate structure.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_12205

open Filter Matrix MeasureTheory Set Topology
open scoped ContDiff Interval NNReal

/-! ### 1. Goursat Domains and Characteristic Coordinates -/

section Domains

/-- Closed triangular domain `Ω̄ = { (x, y) : 0 ≤ y ≤ x ≤ ℓ }`. -/
def omegaClosed (ℓ : ℝ) : Set (ℝ × ℝ) :=
  { p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ ℓ }

/-- Open triangular domain `Ω = { (x, y) : 0 < y < x < ℓ }`. -/
def omegaOpen (ℓ : ℝ) : Set (ℝ × ℝ) :=
  { p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < ℓ }

/-- Truncated closed triangular domain `Ω_x = { (ξ, η) : 0 ≤ η ≤ ξ ≤ x }`. -/
def omegaSub (x : ℝ) : Set (ℝ × ℝ) :=
  omegaClosed x

/-- Closed characteristic domain `{ (ξ, η) : 0 ≤ η ≤ ξ, ξ + η ≤ ℓ }`. -/
def charDomain (ℓ : ℝ) : Set (ℝ × ℝ) :=
  { q : ℝ × ℝ | 0 ≤ q.2 ∧ q.2 ≤ q.1 ∧ q.1 + q.2 ≤ ℓ }

/-- Open characteristic domain `{ (ξ, η) : 0 < η < ξ, ξ + η < ℓ }`. -/
def charDomainOpen (ℓ : ℝ) : Set (ℝ × ℝ) :=
  { q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1 ∧ q.1 + q.2 < ℓ }

/-- Change from physical coordinates `(x, y)` to characteristic coordinates
`(ξ, η) = ((x + y)/2, (x - y)/2)`. -/
def toChar (p : ℝ × ℝ) : ℝ × ℝ :=
  ((p.1 + p.2) / 2, (p.1 - p.2) / 2)

/-- Inverse change from characteristic coordinates `(ξ, η)` to physical coordinates
`(x, y) = (ξ + η, ξ - η)`. -/
def fromChar (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.1 + q.2, q.1 - q.2)

@[simp]
theorem mem_omegaClosed_iff {ℓ : ℝ} {p : ℝ × ℝ} :
    p ∈ omegaClosed ℓ ↔ 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ ℓ := by rfl

@[simp]
theorem mem_omegaOpen_iff {ℓ : ℝ} {p : ℝ × ℝ} :
    p ∈ omegaOpen ℓ ↔ 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < ℓ := by rfl

theorem omegaSub_def (x : ℝ) : omegaSub x = omegaClosed x := by rfl

@[simp]
theorem mem_omegaSub_iff {x : ℝ} {p : ℝ × ℝ} :
    p ∈ omegaSub x ↔ 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ x := by rfl

@[simp]
theorem mem_charDomain_iff {ℓ : ℝ} {q : ℝ × ℝ} :
    q ∈ charDomain ℓ ↔ 0 ≤ q.2 ∧ q.2 ≤ q.1 ∧ q.1 + q.2 ≤ ℓ := by rfl

@[simp]
theorem mem_charDomainOpen_iff {ℓ : ℝ} {q : ℝ × ℝ} :
    q ∈ charDomainOpen ℓ ↔ 0 < q.2 ∧ q.2 < q.1 ∧ q.1 + q.2 < ℓ := by rfl

@[simp]
theorem toChar_apply (x y : ℝ) : toChar (x, y) = ((x + y) / 2, (x - y) / 2) := by rfl

@[simp]
theorem fromChar_apply (ξ η : ℝ) : fromChar (ξ, η) = (ξ + η, ξ - η) := by rfl

@[simp]
theorem fromChar_toChar (p : ℝ × ℝ) : fromChar (toChar p) = p := by
  ext <;> dsimp [fromChar, toChar] <;> ring

@[simp]
theorem toChar_fromChar (q : ℝ × ℝ) : toChar (fromChar q) = q := by
  ext <;> dsimp [fromChar, toChar] <;> ring

theorem continuous_toChar : Continuous toChar :=
  ((continuous_fst.add continuous_snd).div_const 2).prodMk
    ((continuous_fst.sub continuous_snd).div_const 2)

theorem continuous_fromChar : Continuous fromChar :=
  (continuous_fst.add continuous_snd).prodMk (continuous_fst.sub continuous_snd)

theorem toChar_mem_charDomain_iff {ℓ : ℝ} {p : ℝ × ℝ} :
    toChar p ∈ charDomain ℓ ↔ p ∈ omegaClosed ℓ := by
  simp only [mem_charDomain_iff, mem_omegaClosed_iff, toChar]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨by linarith, by linarith, by linarith⟩

theorem fromChar_mem_omegaClosed_iff {ℓ : ℝ} {q : ℝ × ℝ} :
    fromChar q ∈ omegaClosed ℓ ↔ q ∈ charDomain ℓ := by
  simp only [mem_omegaClosed_iff, mem_charDomain_iff, fromChar]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨by linarith, by linarith, by linarith⟩

theorem toChar_mem_charDomainOpen_iff {ℓ : ℝ} {p : ℝ × ℝ} :
    toChar p ∈ charDomainOpen ℓ ↔ p ∈ omegaOpen ℓ := by
  simp only [mem_charDomainOpen_iff, mem_omegaOpen_iff, toChar]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨by linarith, by linarith, by linarith⟩

theorem fromChar_mem_omegaOpen_iff {ℓ : ℝ} {q : ℝ × ℝ} :
    fromChar q ∈ omegaOpen ℓ ↔ q ∈ charDomainOpen ℓ := by
  simp only [mem_omegaOpen_iff, mem_charDomainOpen_iff, fromChar]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨by linarith, by linarith, by linarith⟩

theorem omegaOpen_subset_omegaClosed (ℓ : ℝ) : omegaOpen ℓ ⊆ omegaClosed ℓ :=
  fun _ h ↦ ⟨h.1.le, h.2.1.le, h.2.2.le⟩

theorem charDomainOpen_subset_charDomain (ℓ : ℝ) : charDomainOpen ℓ ⊆ charDomain ℓ :=
  fun _ h ↦ ⟨h.1.le, h.2.1.le, h.2.2.le⟩

theorem omegaClosed_mono {x ℓ : ℝ} (h : x ≤ ℓ) : omegaClosed x ⊆ omegaClosed ℓ :=
  fun _ hp ↦ ⟨hp.1, hp.2.1, hp.2.2.trans h⟩

theorem charDomain_mono {x ℓ : ℝ} (h : x ≤ ℓ) : charDomain x ⊆ charDomain ℓ :=
  fun _ hq ↦ ⟨hq.1, hq.2.1, hq.2.2.trans h⟩

theorem isOpen_omegaOpen (ℓ : ℝ) : IsOpen (omegaOpen ℓ) := by
  have h : omegaOpen ℓ =
      { p : ℝ × ℝ | 0 < p.2 } ∩ { p : ℝ × ℝ | p.2 < p.1 } ∩ { p : ℝ × ℝ | p.1 < ℓ } := by
    ext p; simp [and_assoc]
  rw [h]
  exact ((isOpen_lt continuous_const continuous_snd).inter
    (isOpen_lt continuous_snd continuous_fst)).inter (isOpen_lt continuous_fst continuous_const)

theorem isOpen_charDomainOpen (ℓ : ℝ) : IsOpen (charDomainOpen ℓ) := by
  have h : charDomainOpen ℓ =
      { q : ℝ × ℝ | 0 < q.2 } ∩ { q : ℝ × ℝ | q.2 < q.1 } ∩
      { q : ℝ × ℝ | q.1 + q.2 < ℓ } := by
    ext q; simp [and_assoc]
  rw [h]
  exact ((isOpen_lt continuous_const continuous_snd).inter
    (isOpen_lt continuous_snd continuous_fst)).inter
    (isOpen_lt (continuous_fst.add continuous_snd) continuous_const)

theorem isClosed_omegaClosed (ℓ : ℝ) : IsClosed (omegaClosed ℓ) := by
  have h : omegaClosed ℓ =
      { p : ℝ × ℝ | 0 ≤ p.2 } ∩ { p : ℝ × ℝ | p.2 ≤ p.1 } ∩ { p : ℝ × ℝ | p.1 ≤ ℓ } := by
    ext p; simp [and_assoc]
  rw [h]
  exact ((isClosed_le continuous_const continuous_snd).inter
    (isClosed_le continuous_snd continuous_fst)).inter (isClosed_le continuous_fst continuous_const)

theorem isClosed_charDomain (ℓ : ℝ) : IsClosed (charDomain ℓ) := by
  have h : charDomain ℓ =
      { q : ℝ × ℝ | 0 ≤ q.2 } ∩ { q : ℝ × ℝ | q.2 ≤ q.1 } ∩
      { q : ℝ × ℝ | q.1 + q.2 ≤ ℓ } := by
    ext q; simp [and_assoc]
  rw [h]
  exact ((isClosed_le continuous_const continuous_snd).inter
    (isClosed_le continuous_snd continuous_fst)).inter
    (isClosed_le (continuous_fst.add continuous_snd) continuous_const)

theorem isCompact_omegaClosed (ℓ : ℝ) : IsCompact (omegaClosed ℓ) := by
  refine ((isCompact_Icc (a := 0) (b := ℓ)).prod
    (isCompact_Icc (a := 0) (b := ℓ))).of_isClosed_subset (isClosed_omegaClosed ℓ) fun p hp ↦ ?_
  exact ⟨⟨hp.1.trans hp.2.1, hp.2.2⟩, ⟨hp.1, hp.2.1.trans hp.2.2⟩⟩

theorem isCompact_charDomain (ℓ : ℝ) : IsCompact (charDomain ℓ) := by
  refine ((isCompact_Icc (a := 0) (b := ℓ)).prod
    (isCompact_Icc (a := 0) (b := ℓ))).of_isClosed_subset (isClosed_charDomain ℓ) fun q hq ↦ ?_
  exact ⟨⟨hq.1.trans hq.2.1, by linarith [hq.1, hq.2.2]⟩,
    ⟨hq.1, by linarith [hq.1, hq.2.1, hq.2.2]⟩⟩

theorem convex_omegaClosed (ℓ : ℝ) : Convex ℝ (omegaClosed ℓ) := by
  intro p hp q hq a b ha hb hab
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul]
  · nlinarith [hp.1, hq.1]
  · nlinarith [hp.2.1, hq.2.1]
  · rw [← mul_one ℓ, ← hab]; nlinarith [hp.2.2, hq.2.2]

theorem convex_charDomain (ℓ : ℝ) : Convex ℝ (charDomain ℓ) := by
  intro p hp q hq a b ha hb hab
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul]
  · nlinarith [hp.1, hq.1]
  · nlinarith [hp.2.1, hq.2.1]
  · rw [← mul_one ℓ, ← hab]; nlinarith [hp.2.2, hq.2.2]

theorem omegaOpen_nonempty {ℓ : ℝ} (hℓ : 0 < ℓ) : (omegaOpen ℓ).Nonempty :=
  ⟨(ℓ / 2, ℓ / 4), by linarith, by linarith, by linarith⟩

theorem charDomainOpen_nonempty {ℓ : ℝ} (hℓ : 0 < ℓ) : (charDomainOpen ℓ).Nonempty :=
  ⟨(ℓ / 3, ℓ / 6), by linarith, by linarith, by linarith⟩

theorem uniqueDiffOn_omegaClosed {ℓ : ℝ} (hℓ : 0 < ℓ) : UniqueDiffOn ℝ (omegaClosed ℓ) := by
  obtain ⟨p, hp⟩ := omegaOpen_nonempty hℓ
  have hsub : omegaOpen ℓ ⊆ interior (omegaClosed ℓ) :=
    interior_maximal (omegaOpen_subset_omegaClosed ℓ) (isOpen_omegaOpen ℓ)
  exact uniqueDiffOn_convex (convex_omegaClosed ℓ) ⟨p, hsub hp⟩

theorem uniqueDiffOn_charDomain {ℓ : ℝ} (hℓ : 0 < ℓ) : UniqueDiffOn ℝ (charDomain ℓ) := by
  obtain ⟨q, hq⟩ := charDomainOpen_nonempty hℓ
  have hsub : charDomainOpen ℓ ⊆ interior (charDomain ℓ) :=
    interior_maximal (charDomainOpen_subset_charDomain ℓ) (isOpen_charDomainOpen ℓ)
  exact uniqueDiffOn_convex (convex_charDomain ℓ) ⟨q, hsub hq⟩

theorem closure_omegaOpen {ℓ : ℝ} (hℓ : 0 < ℓ) : closure (omegaOpen ℓ) = omegaClosed ℓ := by
  refine subset_antisymm
    ((isClosed_omegaClosed ℓ).closure_subset_iff.mpr (omegaOpen_subset_omegaClosed ℓ)) ?_
  obtain ⟨p₀, hp₀⟩ := omegaOpen_nonempty hℓ
  have hsub : omegaOpen ℓ ⊆ interior (omegaClosed ℓ) :=
    interior_maximal (omegaOpen_subset_omegaClosed ℓ) (isOpen_omegaOpen ℓ)
  calc
    omegaClosed ℓ ⊆ closure (interior (omegaClosed ℓ)) :=
      (convex_omegaClosed ℓ).closure_interior_eq_closure_of_nonempty_interior
        ⟨p₀, hsub hp₀⟩ ▸ subset_closure
    _ ⊆ closure (omegaOpen ℓ) := by
      refine closure_mono fun p hp ↦ ?_
      rcases Metric.isOpen_iff.mp isOpen_interior p hp with ⟨r, hr, hball⟩
      have hbox : ∀ dx dy : ℝ, |dx| < r → |dy| < r → (p.1 + dx, p.2 + dy) ∈ omegaClosed ℓ := by
        intro dx dy hdx hdy
        refine interior_subset (hball ?_)
        simp [Prod.dist_eq, max_lt_iff, hdx, hdy]
      have hhr : |r / 2| < r := by rw [abs_of_pos (half_pos hr)]; linarith
      have hz : |(0 : ℝ)| < r := by simpa using hr
      have hnr : |-(r / 2)| < r := by simpa [abs_neg] using hhr
      have h1 := hbox (-(r / 2)) 0 hnr hz
      have h2 := hbox 0 (r / 2) hz hhr
      have h3 := hbox (r / 2) 0 hhr hz
      have h4 := hbox 0 (-(r / 2)) hz hnr
      simp only [mem_omegaClosed_iff, add_zero] at h1 h2 h3 h4
      exact ⟨by linarith [h4.1], by linarith [h1.2.1], by linarith [h3.2.2]⟩

theorem closure_charDomainOpen {ℓ : ℝ} (hℓ : 0 < ℓ) :
    closure (charDomainOpen ℓ) = charDomain ℓ := by
  have h1 : closure (omegaOpen ℓ) = omegaClosed ℓ := closure_omegaOpen hℓ
  have hcont_to : Continuous toChar :=
    ((continuous_fst.add continuous_snd).div_const 2).prodMk
      ((continuous_fst.sub continuous_snd).div_const 2)
  have himg : toChar '' omegaOpen ℓ = charDomainOpen ℓ := by
    ext q
    exact ⟨by rintro ⟨p, hp, rfl⟩; exact toChar_mem_charDomainOpen_iff.mpr hp,
      fun hq ↦ ⟨fromChar q, fromChar_mem_omegaOpen_iff.mpr hq, toChar_fromChar q⟩⟩
  have himg_cl : toChar '' omegaClosed ℓ = charDomain ℓ := by
    ext q
    exact ⟨by rintro ⟨p, hp, rfl⟩; exact toChar_mem_charDomain_iff.mpr hp,
      fun hq ↦ ⟨fromChar q, fromChar_mem_omegaClosed_iff.mpr hq, toChar_fromChar q⟩⟩
  refine subset_antisymm
    ((isClosed_charDomain ℓ).closure_subset_iff.mpr (charDomainOpen_subset_charDomain ℓ)) ?_
  rw [← himg_cl, ← h1, ← himg]
  intro q hq
  rcases hq with ⟨p, hp, rfl⟩
  exact image_closure_subset_closure_image hcont_to (mem_image_of_mem toChar hp)

end Domains

/-! ### 2. Matrix Norm Bridge and Interval Sup-Norms -/

section MatrixNormBridge

open scoped Matrix.Norms.Operator

private def matrixToPiCLE (N : ℕ) :
    Matrix (Fin N) (Fin N) ℂ ≃L[ℝ] (Fin N → Fin N → ℂ) where
  toFun A i j := A i j
  invFun A := Matrix.of A
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    refine Metric.continuous_iff.mpr fun A ε hε ↦ ⟨ε, hε, fun {B} hB ↦ ?_⟩
    rw [dist_eq_norm] at hB ⊢
    exact (Matrix.norm_apply_le_linfty_opNorm (B - A) i j).trans_lt hB
  continuous_invFun := by
    refine Metric.continuous_iff.mpr fun A ε hε ↦
      ⟨ε / ((N : ℝ) + 1), by positivity, fun {B} hB ↦ ?_⟩
    rw [dist_eq_norm] at hB ⊢
    change ‖(Matrix.of B - Matrix.of A : Matrix (Fin N) (Fin N) ℂ)‖ < ε
    rw [Matrix.linfty_opNorm_def]
    have hle : ∀ i j : Fin N, ‖B i j - A i j‖ < ε / ((N : ℝ) + 1) := fun i j ↦
      ((norm_le_pi_norm (B - A) i).trans' (norm_le_pi_norm (B i - A i) j)).trans_lt hB
    have hsup : ((Finset.univ : Finset (Fin N)).sup fun i ↦
        ∑ j : Fin N, ‖(Matrix.of B - Matrix.of A) i j‖₊) ≤
        ⟨(N : ℝ) * (ε / ((N : ℝ) + 1)), by positivity⟩ := by
      refine Finset.sup_le fun i _ ↦ ?_
      have hsum : (∑ j : Fin N, (‖(Matrix.of B - Matrix.of A) i j‖₊ : ℝ)) ≤
          (N : ℝ) * (ε / ((N : ℝ) + 1)) := by
        calc (∑ j : Fin N, (‖(Matrix.of B - Matrix.of A) i j‖₊ : ℝ))
            ≤ ∑ _j : Fin N, (ε / ((N : ℝ) + 1)) :=
              Finset.sum_le_sum fun j _ ↦ (hle i j).le
          _ = (N : ℝ) * (ε / ((N : ℝ) + 1)) := by simp
      exact_mod_cast hsum
    have hreal : (((Finset.univ : Finset (Fin N)).sup fun i ↦
        ∑ j : Fin N, ‖(Matrix.of B - Matrix.of A) i j‖₊ : ℝ≥0) : ℝ) ≤
        (N : ℝ) * (ε / ((N : ℝ) + 1)) := hsup
    refine hreal.trans_lt ?_
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith

/-- Continuity of a matrix-valued map under `Matrix.Norms.Operator` is equivalent to entrywise
continuity. -/
theorem continuousOn_matrix_iff {α : Type*} [TopologicalSpace α] {N : ℕ} {s : Set α}
    {f : α → Matrix (Fin N) (Fin N) ℂ} :
    ContinuousOn f s ↔ ∀ i j : Fin N, ContinuousOn (fun x ↦ f x i j) s := by
  have heq : ContinuousOn f s ↔ ContinuousOn (fun x ↦ matrixToPiCLE N (f x)) s :=
    ⟨fun h ↦ (matrixToPiCLE N).continuous.comp_continuousOn h,
      fun h ↦ ((matrixToPiCLE N).symm.continuous.comp_continuousOn h).congr (fun _ _ ↦ rfl)⟩
  rw [heq]
  simp only [continuousOn_pi]
  rfl

/-- `IsC0MatrixOn ℓ P` is equivalent to `ContinuousOn P (Icc 0 ℓ)` under
`Matrix.Norms.Operator`. -/
theorem isC0MatrixOn_iff_continuousOn {N : ℕ} {ℓ : ℝ}
    {P : ℝ → Matrix (Fin N) (Fin N) ℂ} :
    IsC0MatrixOn ℓ P ↔ ContinuousOn P (Icc 0 ℓ) := by
  rw [isC0MatrixOn_def, continuousOn_matrix_iff]

/-- Joint `C^n` regularity of a matrix-valued map under `Matrix.Norms.Operator` is equivalent to
entrywise `ContDiffOn ℝ n`. -/
theorem contDiffOn_matrix_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {n : ℕ∞ω} {s : Set E} {f : E → Matrix (Fin N) (Fin N) ℂ} :
    ContDiffOn ℝ n f s ↔ ∀ i j : Fin N, ContDiffOn ℝ n (fun x ↦ f x i j) s := by
  constructor
  · intro hf i j
    exact (((matrixToPiCLE N).toContinuousLinearMap.contDiff.comp_contDiffOn hf |> fun h ↦
      contDiffOn_pi.mp h i) |> fun h ↦ contDiffOn_pi.mp h j)
  · intro hf
    have hpi : ContDiffOn ℝ n (fun x ↦ matrixToPiCLE N (f x)) s :=
      contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun j ↦ hf i j
    exact ((matrixToPiCLE N).symm.toContinuousLinearMap.contDiff.comp_contDiffOn hpi).congr
      fun _ _ ↦ rfl

/-- `ContDiff ℝ n` of a matrix-valued map under `Matrix.Norms.Operator` is equivalent to entrywise
`ContDiff ℝ n`. -/
theorem contDiff_matrix_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {n : ℕ∞ω} {f : E → Matrix (Fin N) (Fin N) ℂ} :
    ContDiff ℝ n f ↔ ∀ i j : Fin N, ContDiff ℝ n (fun x ↦ f x i j) := by
  simp only [← contDiffOn_univ, contDiffOn_matrix_iff]

/-- `IsC1MatrixOn ℓ P` is equivalent to `ContDiffOn ℝ 1 P (Icc 0 ℓ)` under
`Matrix.Norms.Operator`. -/
theorem isC1MatrixOn_iff_contDiffOn {N : ℕ} {ℓ : ℝ}
    {P : ℝ → Matrix (Fin N) (Fin N) ℂ} :
    IsC1MatrixOn ℓ P ↔ ContDiffOn ℝ 1 P (Icc 0 ℓ) := by
  rw [isC1MatrixOn_def, contDiffOn_matrix_iff]

private lemma hasDerivAt_pi_iff {ι : Type*} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → ι → E} {f' : ι → E} {x : ℝ} :
    HasDerivAt f f' x ↔ ∀ i, HasDerivAt (fun t ↦ f t i) (f' i) x := by
  simp only [hasDerivAt_iff_hasFDerivAt]
  have heq : ContinuousLinearMap.toSpanSingleton ℝ f' =
      ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.toSpanSingleton ℝ (f' i) := by
    ext i; simp
  rw [heq]
  exact hasFDerivAt_pi (φ := fun i y ↦ f y i)

private lemma hasDerivWithinAt_pi_iff {ι : Type*} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → ι → E} {f' : ι → E}
    {s : Set ℝ} {x : ℝ} :
    HasDerivWithinAt f f' s x ↔ ∀ i, HasDerivWithinAt (fun t ↦ f t i) (f' i) s x := by
  simp only [hasDerivWithinAt_iff_hasFDerivWithinAt]
  have heq : ContinuousLinearMap.toSpanSingleton ℝ f' =
      ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.toSpanSingleton ℝ (f' i) := by
    ext i; simp
  rw [heq]
  exact hasFDerivWithinAt_pi (φ := fun i y ↦ f y i)

/-- Two-sided derivative of a matrix-valued map is equivalent to entrywise derivatives. -/
theorem hasDerivAt_matrix_iff {N : ℕ} {f : ℝ → Matrix (Fin N) (Fin N) ℂ}
    {f' : Matrix (Fin N) (Fin N) ℂ} {x : ℝ} :
    HasDerivAt f f' x ↔ ∀ i j : Fin N, HasDerivAt (fun t ↦ f t i j) (f' i j) x := by
  constructor
  · intro h i j
    have hpi := (matrixToPiCLE N).hasFDerivAt.comp_hasDerivAt x h
    exact (hasDerivAt_pi_iff.mp hpi i |> hasDerivAt_pi_iff.mp) j
  · intro h
    have hpi : HasDerivAt (fun t ↦ matrixToPiCLE N (f t)) (matrixToPiCLE N f') x :=
      hasDerivAt_pi_iff.mpr fun i ↦ hasDerivAt_pi_iff.mpr fun j ↦ h i j
    exact ((matrixToPiCLE N).symm.hasFDerivAt.comp_hasDerivAt x hpi).congr_deriv rfl

/-- Within-set derivative of a matrix-valued map is equivalent to entrywise derivatives. -/
theorem hasDerivWithinAt_matrix_iff {N : ℕ} {f : ℝ → Matrix (Fin N) (Fin N) ℂ}
    {f' : Matrix (Fin N) (Fin N) ℂ} {s : Set ℝ} {x : ℝ} :
    HasDerivWithinAt f f' s x ↔
      ∀ i j : Fin N, HasDerivWithinAt (fun t ↦ f t i j) (f' i j) s x := by
  constructor
  · intro h i j
    have hpi := (matrixToPiCLE N).hasFDerivAt.comp_hasDerivWithinAt x h
    exact (hasDerivWithinAt_pi_iff.mp hpi i |> hasDerivWithinAt_pi_iff.mp) j
  · intro h
    have hpi : HasDerivWithinAt (fun t ↦ matrixToPiCLE N (f t)) (matrixToPiCLE N f') s x :=
      hasDerivWithinAt_pi_iff.mpr fun i ↦ hasDerivWithinAt_pi_iff.mpr fun j ↦ h i j
    exact ((matrixToPiCLE N).symm.hasFDerivAt.comp_hasDerivWithinAt x hpi).congr_deriv rfl

/-- Interval integrals of continuous matrix-valued maps commute with taking `(i, j)` entries. -/
theorem intervalIntegral_matrix_apply {N : ℕ} {f : ℝ → Matrix (Fin N) (Fin N) ℂ} {a b : ℝ}
    (hf : ContinuousOn f (uIcc a b)) (i j : Fin N) :
    (∫ t in a..b, f t) i j = ∫ t in a..b, f t i j := by
  let proj : Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℂ :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ ℂ) j).comp
      ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ Fin N → ℂ) i).comp
        (matrixToPiCLE N).toContinuousLinearMap)
  exact (proj.intervalIntegral_comp_comm (hf.intervalIntegrable (μ := volume))).symm

/-- Converts continuity into the `Matrix.Norms.Operator` topology to product-topology
continuity. -/
theorem continuous_of_linftyOp {α : Type*} [TopologicalSpace α] {N : ℕ}
    {f : α → Matrix (Fin N) (Fin N) ℂ}
    (hf : @Continuous α (Matrix (Fin N) (Fin N) ℂ) _
      (@UniformSpace.toTopologicalSpace _
        (@PseudoMetricSpace.toUniformSpace _
          Matrix.linftyOpNormedAddCommGroup.toPseudoMetricSpace)) f) :
    Continuous f := by
  let _inst : PseudoMetricSpace (Matrix (Fin N) (Fin N) ℂ) :=
    Matrix.linftyOpNormedAddCommGroup.toPseudoMetricSpace
  rw [continuous_iff_continuousAt] at hf
  rw [← continuousOn_univ, continuousOn_matrix_iff]
  intro i j
  rw [continuousOn_univ, continuous_iff_continuousAt]
  intro a
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hfa := (@Metric.tendsto_nhds (Matrix (Fin N) (Fin N) ℂ) α _inst (𝓝 a) f (f a)).mp
    (hf a) ε hε
  filter_upwards [hfa] with b hb
  rw [dist_eq_norm] at hb ⊢
  exact (Matrix.norm_apply_le_linfty_opNorm (f b - f a) i j).trans_lt hb

/-- Converts product-topology continuity of a matrix map into `Matrix.Norms.Operator`
continuity. -/
theorem continuous_linftyOp_of_continuous {α : Type*} [TopologicalSpace α] {N : ℕ}
    {f : α → Matrix (Fin N) (Fin N) ℂ} (hf : Continuous f) :
    @Continuous α (Matrix (Fin N) (Fin N) ℂ) _
      (@UniformSpace.toTopologicalSpace _
        (@PseudoMetricSpace.toUniformSpace _
          Matrix.linftyOpNormedAddCommGroup.toPseudoMetricSpace)) f := by
  let _inst : PseudoMetricSpace (Matrix (Fin N) (Fin N) ℂ) :=
    Matrix.linftyOpNormedAddCommGroup.toPseudoMetricSpace
  rw [continuous_iff_continuousAt]
  intro x
  change Tendsto f (𝓝 x) (@nhds _ _inst.toUniformSpace.toTopologicalSpace (f x))
  rw [@Metric.tendsto_nhds (Matrix (Fin N) (Fin N) ℂ) α _inst (𝓝 x) f (f x)]
  intro ε hε
  have hpi := continuousOn_matrix_iff.mp (hf.continuousOn (s := univ))
  have hentry : ∀ i j : Fin N, ∀ᶠ y in 𝓝 x, ‖f y i j - f x i j‖ < ε / ((N : ℝ) + 1) :=
    fun i j ↦ by
      have hc : ContinuousAt (fun y ↦ f y i j) x :=
        (hpi i j x (mem_univ x)).continuousAt Filter.univ_mem
      simpa only [dist_eq_norm] using (Metric.tendsto_nhds.mp hc.tendsto) (ε / ((N : ℝ) + 1))
        (by positivity)
  have hall : ∀ᶠ y in 𝓝 x, ∀ i j : Fin N, ‖f y i j - f x i j‖ < ε / ((N : ℝ) + 1) := by
    rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; exact hentry i
  filter_upwards [hall] with y hy
  rw [dist_eq_norm, Matrix.linfty_opNorm_def]
  have hsup : (Finset.univ.sup fun i : Fin N ↦ ∑ j : Fin N, ‖(f y - f x) i j‖₊) ≤
      ⟨(N : ℝ) * (ε / ((N : ℝ) + 1)), by positivity⟩ := by
    refine Finset.sup_le fun i _ ↦ ?_
    have hsum : (∑ j : Fin N, (‖(f y - f x) i j‖₊ : ℝ)) ≤ (N : ℝ) * (ε / ((N : ℝ) + 1)) := by
      have hle : ∀ j : Fin N, (‖(f y - f x) i j‖₊ : ℝ) ≤ ε / ((N : ℝ) + 1) := fun j ↦ by
        change ‖f y i j - f x i j‖ ≤ ε / ((N : ℝ) + 1); exact (hy i j).le
      calc (∑ j : Fin N, (‖(f y - f x) i j‖₊ : ℝ))
          ≤ ∑ _j : Fin N, (ε / ((N : ℝ) + 1)) := Finset.sum_le_sum fun j _ ↦ hle j
        _ = (N : ℝ) * (ε / ((N : ℝ) + 1)) := by simp
    exact_mod_cast hsum
  have hreal : (((Finset.univ : Finset (Fin N)).sup fun i ↦
      ∑ j : Fin N, ‖(f y - f x) i j‖₊ : ℝ≥0) : ℝ) ≤ (N : ℝ) * (ε / ((N : ℝ) + 1)) := hsup
  refine hreal.trans_lt ?_
  rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
  nlinarith

/-- Real scalar multiplication by a continuous scalar function preserves matrix continuity. -/
theorem continuous_smul_matrix {α : Type*} [TopologicalSpace α] {N : ℕ}
    {c : α → ℝ} {f : α → Matrix (Fin N) (Fin N) ℂ}
    (hc : Continuous c) (hf : Continuous f) :
    Continuous (fun x ↦ c x • f x) := by
  rw [← continuousOn_univ, continuousOn_matrix_iff]
  intro i j
  rw [continuousOn_univ]
  have hfij : Continuous (fun x ↦ f x i j) := by
    have h := (continuousOn_matrix_iff.mp (hf.continuousOn (s := univ))) i j
    rwa [continuousOn_univ] at h
  have heq : (fun x ↦ (c x • f x) i j) = fun x ↦ (c x : ℂ) * f x i j := by
    ext x; simp [Complex.real_smul]
  rw [heq]
  exact (Complex.continuous_ofReal.comp hc).mul hfij

/-- Subtraction of two interval integrals of continuous matrix-valued maps. -/
theorem intervalIntegral_sub_matrix {N : ℕ} {f g : ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hf : Continuous f) (hg : Continuous g) (a b : ℝ) :
    (∫ t in a..b, f t) - (∫ t in a..b, g t) = ∫ t in a..b, (f t - g t) :=
  (intervalIntegral.integral_sub
    ((continuous_linftyOp_of_continuous hf).intervalIntegrable a b)
    ((continuous_linftyOp_of_continuous hg).intervalIntegrable a b)).symm

end MatrixNormBridge

section IntervalSupNorm

/-- Interval supremum norm `sup_{r ∈ [0, x]} ‖f r‖` for a map into a normed group. -/
def supNormIcc {E : Type*} [NormedAddCommGroup E] (x : ℝ) (f : ℝ → E) : ℝ :=
  sSup ((fun r ↦ ‖f r‖) '' Icc 0 x)

theorem supNormIcc_def {E : Type*} [NormedAddCommGroup E] (x : ℝ) (f : ℝ → E) :
    supNormIcc x f = sSup ((fun r ↦ ‖f r‖) '' Icc 0 x) := by rfl

theorem supNormIcc_nonneg {E : Type*} [NormedAddCommGroup E] (x : ℝ) (f : ℝ → E) :
    0 ≤ supNormIcc x f := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨r, _, rfl⟩
  exact norm_nonneg _

theorem norm_le_supNormIcc {E : Type*} [NormedAddCommGroup E] {x r : ℝ} {f : ℝ → E}
    (hf : ContinuousOn f (Icc 0 x)) (hr : r ∈ Icc 0 x) :
    ‖f r‖ ≤ supNormIcc x f := by
  refine le_csSup ?_ (mem_image_of_mem _ hr)
  exact (isCompact_Icc.image_of_continuousOn hf.norm).bddAbove

theorem supNormIcc_le {E : Type*} [NormedAddCommGroup E] {x M : ℝ} {f : ℝ → E}
    (hx : 0 ≤ x) (hf : ∀ r ∈ Icc 0 x, ‖f r‖ ≤ M) :
    supNormIcc x f ≤ M := by
  refine csSup_le ((nonempty_Icc.mpr hx).image _) ?_
  rintro _ ⟨r, hr, rfl⟩
  exact hf r hr

theorem supNormIcc_mono {E : Type*} [NormedAddCommGroup E] {x y : ℝ} {f : ℝ → E}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hf : ContinuousOn f (Icc 0 y)) :
    supNormIcc x f ≤ supNormIcc y f :=
  supNormIcc_le hx fun _ hr ↦ norm_le_supNormIcc hf (Icc_subset_Icc_right hxy hr)

theorem supNormIcc_sub_comm {E : Type*} [NormedAddCommGroup E] (x : ℝ) (f g : ℝ → E) :
    supNormIcc x (f - g) = supNormIcc x (g - f) := by
  simp only [supNormIcc_def, Pi.sub_apply, norm_sub_rev]

end IntervalSupNorm

/-! ### 3. Retractions, Characteristic Volterra Integrals, and Gronwall Estimate -/

section VolterraEstimates

open scoped Matrix.Norms.Operator

/-- Continuous retraction of `ℝ × ℝ` onto the physical Goursat triangle `omegaClosed ℓ`. -/
def retractOmega (ℓ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (max 0 (min p.1 ℓ), max 0 (min p.2 (max 0 (min p.1 ℓ))))

theorem continuous_retractOmega (ℓ : ℝ) : Continuous (retractOmega ℓ) :=
  (continuous_const.max (continuous_fst.min continuous_const)).prodMk
    (continuous_const.max (continuous_snd.min
      (continuous_const.max (continuous_fst.min continuous_const))))

theorem retractOmega_mem {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (p : ℝ × ℝ) :
    retractOmega ℓ p ∈ omegaClosed ℓ :=
  ⟨le_max_left 0 _, max_le (le_max_left 0 _) (min_le_right _ _), max_le hℓ (min_le_right _ _)⟩

theorem retractOmega_of_mem {ℓ : ℝ} {p : ℝ × ℝ} (hp : p ∈ omegaClosed ℓ) :
    retractOmega ℓ p = p := by
  have hx0 : 0 ≤ p.1 := hp.1.trans hp.2.1
  ext <;> simp [retractOmega, min_eq_left hp.2.2, max_eq_right hx0,
    min_eq_left hp.2.1, max_eq_right hp.1]

/-- Continuous retraction of `ℝ × ℝ` onto the characteristic triangle `charDomain ℓ`. -/
def retractChar (ℓ : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  toChar (retractOmega ℓ (fromChar q))

theorem continuous_retractChar (ℓ : ℝ) : Continuous (retractChar ℓ) := by
  have hto : Continuous toChar :=
    ((continuous_fst.add continuous_snd).div_const 2).prodMk
      ((continuous_fst.sub continuous_snd).div_const 2)
  have hfrom : Continuous fromChar :=
    (continuous_fst.add continuous_snd).prodMk (continuous_fst.sub continuous_snd)
  exact hto.comp ((continuous_retractOmega ℓ).comp hfrom)

theorem retractChar_mem {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (q : ℝ × ℝ) :
    retractChar ℓ q ∈ charDomain ℓ :=
  toChar_mem_charDomain_iff.mpr (retractOmega_mem hℓ (fromChar q))

theorem retractChar_of_mem {ℓ : ℝ} {q : ℝ × ℝ} (hq : q ∈ charDomain ℓ) :
    retractChar ℓ q = q := by
  rw [retractChar, retractOmega_of_mem (fromChar_mem_omegaClosed_iff.mpr hq), toChar_fromChar]

/-- Continuous clamping extension of a function on `[0, ℓ]` to `ℝ`. -/
def extendC0 {M : Type*} (ℓ : ℝ) (P : ℝ → M) (x : ℝ) : M :=
  P (max 0 (min x ℓ))

theorem extendC0_def {M : Type*} (ℓ : ℝ) (P : ℝ → M) (x : ℝ) :
    extendC0 ℓ P x = P (max 0 (min x ℓ)) := by rfl

theorem extendC0_mem_Icc {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (x : ℝ) :
    max 0 (min x ℓ) ∈ Icc 0 ℓ :=
  ⟨le_max_left _ _, max_le hℓ (min_le_right _ _)⟩

theorem extendC0_of_mem {M : Type*} {ℓ : ℝ} (P : ℝ → M) {x : ℝ} (hx : x ∈ Icc 0 ℓ) :
    extendC0 ℓ P x = P x := by
  simp [extendC0, min_eq_left hx.2, max_eq_right hx.1]

theorem continuous_extendC0 {M : Type*} [TopologicalSpace M] {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    {P : ℝ → M} (hP : ContinuousOn P (Icc 0 ℓ)) : Continuous (extendC0 ℓ P) := by
  have hclamp : Continuous (fun x : ℝ ↦ max 0 (min x ℓ)) :=
    continuous_const.max (continuous_id.min continuous_const)
  exact hP.comp_continuous hclamp (extendC0_mem_Icc hℓ)

/-- Nonlinear characteristic integrand `(F B)(r, τ) = Q(r + τ) B(r, τ) - B(r, τ) P(r - τ)`. -/
def goursatF {N : ℕ} (P Q : ℝ → Matrix (Fin N) (Fin N) ℂ)
    (B : ℝ → ℝ → Matrix (Fin N) (Fin N) ℂ) (r τ : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Q (r + τ) * B r τ - B r τ * P (r - τ)

theorem goursatF_def {N : ℕ} (P Q : ℝ → Matrix (Fin N) (Fin N) ℂ)
    (B : ℝ → ℝ → Matrix (Fin N) (Fin N) ℂ) (r τ : ℝ) :
    goursatF P Q B r τ = Q (r + τ) * B r τ - B r τ * P (r - τ) := by rfl

theorem continuous_goursatF {N : ℕ} {P Q : ℝ → Matrix (Fin N) (Fin N) ℂ}
    {B : ℝ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hP : Continuous P) (hQ : Continuous Q) (hB : Continuous (Function.uncurry B)) :
    Continuous (Function.uncurry (goursatF P Q B)) := by
  have hadd : Continuous (fun q : ℝ × ℝ ↦ Q (q.1 + q.2)) :=
    hQ.comp (continuous_fst.add continuous_snd)
  have hsub : Continuous (fun q : ℝ × ℝ ↦ P (q.1 - q.2)) :=
    hP.comp (continuous_fst.sub continuous_snd)
  exact (hadd.mul hB).sub (hB.mul hsub)

theorem continuousOn_goursatF {N : ℕ} {ℓ : ℝ} {P Q : ℝ → Matrix (Fin N) (Fin N) ℂ}
    {B : ℝ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hP : ContinuousOn P (Icc 0 ℓ)) (hQ : ContinuousOn Q (Icc 0 ℓ))
    (hB : ContinuousOn (Function.uncurry B) (charDomain ℓ)) :
    ContinuousOn (Function.uncurry (goursatF P Q B)) (charDomain ℓ) := by
  have h1 : ContinuousOn (fun q : ℝ × ℝ ↦ Q (q.1 + q.2)) (charDomain ℓ) :=
    hQ.comp (continuous_fst.add continuous_snd).continuousOn fun q hq ↦
      ⟨by linarith [hq.1, hq.2.1], hq.2.2⟩
  have h2 : ContinuousOn (fun q : ℝ × ℝ ↦ P (q.1 - q.2)) (charDomain ℓ) :=
    hP.comp (continuous_fst.sub continuous_snd).continuousOn fun q hq ↦
      ⟨by linarith [hq.2.1], by linarith [hq.1, hq.2.2]⟩
  exact (h1.mul hB).sub (hB.mul h2)

/-- Characteristic triangular integral `J₁(G)(η) = ∫_0^η ∫_0^r G(r, τ) dτ dr`. -/
def termJ1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : ℝ → ℝ → E) (η : ℝ) : E :=
  ∫ r in 0..η, ∫ τ in 0..r, G r τ

theorem termJ1_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : ℝ → ℝ → E) (η : ℝ) :
    termJ1 G η = ∫ r in 0..η, ∫ τ in 0..r, G r τ := by rfl

/-- Characteristic rectangular integral `J₂(G)(ξ, η) = ∫_0^η ∫_τ^ξ G(r, τ) dr dτ`. -/
def termJ2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : ℝ → ℝ → E) (ξ η : ℝ) : E :=
  ∫ τ in 0..η, ∫ r in τ..ξ, G r τ

theorem termJ2_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : ℝ → ℝ → E) (ξ η : ℝ) :
    termJ2 G ξ η = ∫ τ in 0..η, ∫ r in τ..ξ, G r τ := by rfl

/-- Linear rescaling of `∫_a^b f(t) dt` to `(b - a) • ∫_0^1 f(a + s (b - a)) ds`. -/
theorem intervalIntegral_eq_sub_smul_zero_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ → E) (a b : ℝ) :
    ∫ t in a..b, f t = (b - a) • ∫ s in (0 : ℝ)..1, f (a + s * (b - a)) := by
  have h := intervalIntegral.smul_integral_comp_add_mul f (b - a) a (a := 0) (b := 1)
  simp only [mul_zero, add_zero, mul_one, add_sub_cancel] at h
  rw [← h]
  congr 2
  ext s
  rw [mul_comm s (b - a)]

/-- Joint continuity of parametric interval integrals with continuous limits. -/
theorem continuous_parametric_intervalIntegral {X E : Type*} [NormedAddCommGroup X]
    [ProperSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : X → ℝ → E} (hG : Continuous (Function.uncurry G))
    {a b : X → ℝ} (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun x ↦ ∫ t in a x..b x, G x t) := by
  have heq : (fun x ↦ ∫ t in a x..b x, G x t) =
      fun x ↦ (b x - a x) • ∫ s in Ioc (0 : ℝ) 1, G x (a x + s * (b x - a x)) := by
    ext x
    rw [intervalIntegral_eq_sub_smul_zero_one, intervalIntegral.integral_of_le zero_le_one]
  rw [heq]
  refine (hb.sub ha).smul ?_
  rw [continuous_iff_continuousAt]
  intro x₀
  have hK : IsCompact (Metric.closedBall x₀ 1 ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_closedBall x₀ 1).prod isCompact_Icc
  let H : X → ℝ → E := fun x s ↦ G x (a x + s * (b x - a x))
  have hH : Continuous (Function.uncurry H) :=
    hG.comp (continuous_fst.prodMk
      ((ha.comp continuous_fst).add (continuous_snd.mul ((hb.sub ha).comp continuous_fst))))
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hH.continuousOn
  refine continuousAt_of_dominated (F := H) (bound := fun _ ↦ M)
    (eventually_of_mem (Metric.closedBall_mem_nhds x₀ one_pos) fun x _ ↦
      (hH.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.restrict)
    (eventually_of_mem (Metric.closedBall_mem_nhds x₀ one_pos) fun x hx ↦
      ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦
        hM (x, s) ⟨hx, Ioc_subset_Icc_self hs⟩)
    (integrableOn_const (by simp))
    (ae_of_all _ fun s ↦ (hH.comp (continuous_id.prodMk continuous_const)).continuousAt)

/-- Matrix-valued version of `continuous_parametric_intervalIntegral`. -/
theorem continuous_matrix_parametric_intervalIntegral {X : Type*} [NormedAddCommGroup X]
    [ProperSpace X] {N : ℕ} {G : X → ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hG : Continuous (Function.uncurry G)) {a b : X → ℝ} (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun x ↦ ∫ t in a x..b x, G x t) := by
  let _inst : NormedAddCommGroup (Matrix (Fin N) (Fin N) ℂ) := Matrix.linftyOpNormedAddCommGroup
  let _instS : NormedSpace ℝ (Matrix (Fin N) (Fin N) ℂ) := Matrix.linftyOpNormedSpace
  exact continuous_of_linftyOp
    (continuous_parametric_intervalIntegral (continuous_linftyOp_of_continuous hG) ha hb)

/-- Continuity of `x ↦ ∫ t in a..x, f t` for a continuous matrix-valued integrand. -/
theorem continuous_matrix_intervalIntegral_right {N : ℕ}
    {f : ℝ → Matrix (Fin N) (Fin N) ℂ} (hf : Continuous f) (a : ℝ) :
    Continuous (fun x ↦ ∫ t in a..x, f t) :=
  continuous_matrix_parametric_intervalIntegral (G := fun _ t ↦ f t) (hf.comp continuous_snd)
    continuous_const continuous_id

/-- Fubini identity rewriting `J₁(G)(η) + J₂(G)(ξ, η)` as the characteristic Volterra form
`2 J₁(G)(η) + ∫_η^ξ ∫_0^η G(r, τ) dτ dr`. -/
theorem termJ1_add_termJ2_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : ℝ → ℝ → E} (hG : Continuous (Function.uncurry G)) (ξ : ℝ) {η : ℝ} (hη : 0 ≤ η) :
    termJ1 G η + termJ2 G ξ η =
      (2 : ℝ) • termJ1 G η + ∫ r in η..ξ, ∫ τ in 0..η, G r τ := by
  have hGswap : Continuous (fun p : ℝ × ℝ ↦ G p.2 p.1) := hG.comp continuous_swap
  have hswap1 : ∫ τ in 0..η, ∫ r in τ..η, G r τ = termJ1 G η := by
    let S : Set (ℝ × ℝ) := { p : ℝ × ℝ | p.1 ≤ p.2 }
    have hS : MeasurableSet S := (isClosed_le continuous_fst continuous_snd).measurableSet
    let H : ℝ → ℝ → E := fun τ r ↦ Set.indicator S (fun p ↦ G p.2 p.1) (τ, r)
    have hInt : IntegrableOn (Function.uncurry H) (uIoc 0 η ×ˢ uIoc 0 η) := by
      refine (hGswap.continuousOn.integrableOn_compact
        ((isCompact_Icc (a := 0) (b := η)).prod (isCompact_Icc (a := 0) (b := η)))
        |>.mono ?_ le_rfl).indicator hS
      exact prod_mono (uIoc_subset_uIcc.trans (by simp [uIcc_of_le hη]))
        (uIoc_subset_uIcc.trans (by simp [uIcc_of_le hη]))
    have hfub := MeasureTheory.intervalIntegral_intervalIntegral_swap hInt
    have hint_row : ∀ τ : ℝ, IntervalIntegrable (H τ) volume 0 η := fun τ ↦ by
      have hi : IntegrableOn (fun r ↦ G r τ) (uIoc 0 η) :=
        ((hG.comp (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_compact
          (isCompact_uIcc (a := 0) (b := η))).mono_set uIoc_subset_uIcc
      have hSτ : MeasurableSet { r : ℝ | τ ≤ r } :=
        (isClosed_le continuous_const continuous_id).measurableSet
      refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hη).mpr ?_
      rw [← uIoc_of_le hη]
      refine (hi.indicator hSτ).congr_fun (fun r _ ↦ ?_) measurableSet_uIoc
      by_cases hle : τ ≤ r <;> simp [H, S, hle]
    have hint_col : ∀ r : ℝ, IntervalIntegrable (fun τ ↦ H τ r) volume 0 η := fun r ↦ by
      have hi : IntegrableOn (fun τ ↦ G r τ) (uIoc 0 η) :=
        ((hG.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
          (isCompact_uIcc (a := 0) (b := η))).mono_set uIoc_subset_uIcc
      have hSr : MeasurableSet { τ : ℝ | τ ≤ r } :=
        (isClosed_le continuous_id continuous_const).measurableSet
      refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hη).mpr ?_
      rw [← uIoc_of_le hη]
      refine (hi.indicator hSr).congr_fun (fun τ _ ↦ ?_) measurableSet_uIoc
      by_cases hle : τ ≤ r <;> simp [H, S, hle]
    have hL : ∫ τ in 0..η, ∫ r in 0..η, H τ r = ∫ τ in 0..η, ∫ r in τ..η, G r τ := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le hη] at hτ
      have hH1 : IntervalIntegrable (H τ) volume 0 τ :=
        (hint_row τ).mono_set (uIcc_subset_uIcc_left (by simp [uIcc_of_le hη, hτ]))
      have hH2 : IntervalIntegrable (H τ) volume τ η :=
        (hint_row τ).mono_set (uIcc_subset_uIcc_right (by simp [uIcc_of_le hη, hτ]))
      rw [← intervalIntegral.integral_add_adjacent_intervals hH1 hH2]
      have h1 : ∫ r in 0..τ, H τ r = 0 := by
        rw [intervalIntegral.integral_of_le hτ.1]
        refine integral_eq_zero_of_ae ?_
        have hne : ∀ᵐ r ∂volume, r ≠ τ := ae_iff.mpr (by simp [measure_singleton])
        filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with r hr hne'
        have hlt : ¬ τ ≤ r := not_le.mpr (lt_of_le_of_ne hr.2 hne')
        simp [H, S, hlt]
      have h2 : ∫ r in τ..η, H τ r = ∫ r in τ..η, G r τ := by
        rw [intervalIntegral.integral_of_le hτ.2, intervalIntegral.integral_of_le hτ.2]
        exact setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by simp [H, S, hr.1.le]
      rw [h1, zero_add, h2]
    have hR : ∫ r in 0..η, ∫ τ in 0..η, H τ r = termJ1 G η := by
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le hη] at hr
      have hH1 : IntervalIntegrable (fun τ ↦ H τ r) volume 0 r :=
        (hint_col r).mono_set (uIcc_subset_uIcc_left (by simp [uIcc_of_le hη, hr]))
      have hH2 : IntervalIntegrable (fun τ ↦ H τ r) volume r η :=
        (hint_col r).mono_set (uIcc_subset_uIcc_right (by simp [uIcc_of_le hη, hr]))
      rw [← intervalIntegral.integral_add_adjacent_intervals hH1 hH2]
      have h1 : ∫ τ in 0..r, H τ r = ∫ τ in 0..r, G r τ := by
        rw [intervalIntegral.integral_of_le hr.1, intervalIntegral.integral_of_le hr.1]
        exact setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ by simp [H, S, hτ.2]
      have h2 : ∫ τ in r..η, H τ r = 0 := by
        rw [intervalIntegral.integral_of_le hr.2]
        refine setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ ?_
        have hlt : ¬ τ ≤ r := not_le.mpr hτ.1
        simp [H, S, hlt]
      rw [h1, h2, add_zero]
    rw [← hL, ← hR, hfub]
  have hsplit : termJ2 G ξ η =
      (∫ τ in 0..η, ∫ r in τ..η, G r τ) + ∫ τ in 0..η, ∫ r in η..ξ, G r τ := by
    have h1 : IntervalIntegrable (fun τ ↦ ∫ r in τ..η, G r τ) volume 0 η :=
      (continuous_parametric_intervalIntegral hGswap continuous_id
        continuous_const).intervalIntegrable 0 η
    have h2 : IntervalIntegrable (fun τ ↦ ∫ r in η..ξ, G r τ) volume 0 η :=
      (continuous_parametric_intervalIntegral hGswap continuous_const
        continuous_const).intervalIntegrable 0 η
    rw [← intervalIntegral.integral_add h1 h2]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    exact (intervalIntegral.integral_add_adjacent_intervals
      ((hG.comp (continuous_id.prodMk continuous_const)).intervalIntegrable τ η)
      ((hG.comp (continuous_id.prodMk continuous_const)).intervalIntegrable η ξ)).symm
  have hswap2 : ∫ τ in 0..η, ∫ r in η..ξ, G r τ = ∫ r in η..ξ, ∫ τ in 0..η, G r τ := by
    have hInt : IntegrableOn (Function.uncurry fun τ r ↦ G r τ) (uIoc 0 η ×ˢ uIoc η ξ) := by
      refine (hGswap.continuousOn.integrableOn_compact
        ((isCompact_uIcc (a := 0) (b := η)).prod (isCompact_uIcc (a := η) (b := ξ)))).mono
        ?_ le_rfl
      exact prod_mono uIoc_subset_uIcc uIoc_subset_uIcc
    exact MeasureTheory.intervalIntegral_intervalIntegral_swap hInt
  rw [hsplit, hswap1, hswap2, two_smul]
  abel

private lemma integral_exp_mul_le {lam a b : ℝ} (hlam : 0 < lam) :
    ∫ t in a..b, Real.exp (lam * t) ≤ Real.exp (lam * b) / lam := by
  have hderiv : ∀ t ∈ uIcc a b,
      HasDerivAt (fun s ↦ Real.exp (lam * s) / lam) (Real.exp (lam * t)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s ↦ Real.exp (lam * s)) (Real.exp (lam * t) * lam) t := by
      simpa using ((hasDerivAt_id t).const_mul lam).exp
    simpa [mul_div_cancel_right₀ _ hlam.ne'] using h1.div_const lam
  have hint : IntervalIntegrable (fun t ↦ Real.exp (lam * t)) volume a b :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  linarith [div_nonneg (Real.exp_pos (lam * a)).le hlam.le]

/-- Exponential-weighted estimate for `J₁(G)(η) + J₂(G)(ξ, η)`. -/
theorem norm_termJ1_add_termJ2_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : ℝ → ℝ → E} {C lam ξ η : ℝ} (hC : 0 ≤ C) (hlam : 0 < lam) (hη : 0 ≤ η) (hηξ : η ≤ ξ)
    (hbound : ∀ r τ, 0 ≤ τ → τ ≤ r → r + τ ≤ ξ + η → ‖G r τ‖ ≤ C * Real.exp (lam * (r + τ))) :
    ‖termJ1 G η + termJ2 G ξ η‖ ≤ (3 / 2 : ℝ) * C * Real.exp (lam * (ξ + η)) / lam ^ 2 := by
  have hj1 : ‖termJ1 G η‖ ≤ C * Real.exp (lam * (ξ + η)) / (2 * lam ^ 2) := by
    have hinner : ∀ r ∈ Ioc 0 η, ‖∫ τ in 0..r, G r τ‖ ≤
        (C / lam) * Real.exp ((2 * lam) * r) := fun r hr ↦ by
      have hb : IntervalIntegrable (fun τ ↦ C * Real.exp (lam * r) * Real.exp (lam * τ))
          volume 0 r :=
        (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).intervalIntegrable 0 r
      have hnorm : ∀ τ ∈ Ioc 0 r, ‖G r τ‖ ≤ C * Real.exp (lam * r) * Real.exp (lam * τ) :=
        fun τ hτ ↦ by
          have hrτ : r + τ ≤ ξ + η := by linarith [hr.2, hτ.2, hηξ]
          calc ‖G r τ‖ ≤ C * Real.exp (lam * (r + τ)) := hbound r τ hτ.1.le hτ.2 hrτ
            _ = C * Real.exp (lam * r) * Real.exp (lam * τ) := by
              rw [mul_add, Real.exp_add, mul_assoc]
      calc ‖∫ τ in 0..r, G r τ‖
          ≤ ∫ τ in 0..r, C * Real.exp (lam * r) * Real.exp (lam * τ) :=
            intervalIntegral.norm_integral_le_of_norm_le hr.1.le (ae_of_all _ hnorm) hb
        _ = C * Real.exp (lam * r) * ∫ τ in 0..r, Real.exp (lam * τ) :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ C * Real.exp (lam * r) * (Real.exp (lam * r) / lam) := by
            gcongr
            exact integral_exp_mul_le hlam
        _ = (C / lam) * Real.exp ((2 * lam) * r) := by
            rw [show (2 * lam) * r = lam * r + lam * r by ring, Real.exp_add]
            ring
    have hb2 : IntervalIntegrable (fun r ↦ (C / lam) * Real.exp ((2 * lam) * r)) volume 0 η :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).intervalIntegrable 0 η
    calc ‖termJ1 G η‖
        ≤ ∫ r in 0..η, (C / lam) * Real.exp ((2 * lam) * r) :=
          intervalIntegral.norm_integral_le_of_norm_le hη (ae_of_all _ hinner) hb2
      _ = (C / lam) * ∫ r in 0..η, Real.exp ((2 * lam) * r) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ (C / lam) * (Real.exp ((2 * lam) * η) / (2 * lam)) := by
          gcongr
          exact integral_exp_mul_le (by positivity)
      _ = C * Real.exp (lam * (2 * η)) / (2 * lam ^ 2) := by
          rw [show (2 * lam) * η = lam * (2 * η) by ring]
          ring
      _ ≤ C * Real.exp (lam * (ξ + η)) / (2 * lam ^ 2) := by
          gcongr
          linarith
  have hj2 : ‖termJ2 G ξ η‖ ≤ C * Real.exp (lam * (ξ + η)) / lam ^ 2 := by
    have hinner : ∀ τ ∈ Ioc 0 η, ‖∫ r in τ..ξ, G r τ‖ ≤
        (C * Real.exp (lam * ξ) / lam) * Real.exp (lam * τ) := fun τ hτ ↦ by
      have hτξ : τ ≤ ξ := hτ.2.trans hηξ
      have hb : IntervalIntegrable (fun r ↦ (C * Real.exp (lam * τ)) * Real.exp (lam * r))
          volume τ ξ :=
        (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).intervalIntegrable τ ξ
      have hnorm : ∀ r ∈ Ioc τ ξ, ‖G r τ‖ ≤ (C * Real.exp (lam * τ)) * Real.exp (lam * r) :=
        fun r hr ↦ by
          have hrτ : r + τ ≤ ξ + η := by linarith [hr.2, hτ.2]
          calc ‖G r τ‖ ≤ C * Real.exp (lam * (r + τ)) := hbound r τ hτ.1.le hr.1.le hrτ
            _ = (C * Real.exp (lam * τ)) * Real.exp (lam * r) := by
              rw [mul_add, Real.exp_add]
              ring
      calc ‖∫ r in τ..ξ, G r τ‖
          ≤ ∫ r in τ..ξ, (C * Real.exp (lam * τ)) * Real.exp (lam * r) :=
            intervalIntegral.norm_integral_le_of_norm_le hτξ (ae_of_all _ hnorm) hb
        _ = (C * Real.exp (lam * τ)) * ∫ r in τ..ξ, Real.exp (lam * r) :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ (C * Real.exp (lam * τ)) * (Real.exp (lam * ξ) / lam) := by
            gcongr
            exact integral_exp_mul_le hlam
        _ = (C * Real.exp (lam * ξ) / lam) * Real.exp (lam * τ) := by ring
    have hb2 : IntervalIntegrable
        (fun τ ↦ (C * Real.exp (lam * ξ) / lam) * Real.exp (lam * τ)) volume 0 η :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).intervalIntegrable 0 η
    calc ‖termJ2 G ξ η‖
        ≤ ∫ τ in 0..η, (C * Real.exp (lam * ξ) / lam) * Real.exp (lam * τ) :=
          intervalIntegral.norm_integral_le_of_norm_le hη (ae_of_all _ hinner) hb2
      _ = (C * Real.exp (lam * ξ) / lam) * ∫ τ in 0..η, Real.exp (lam * τ) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ (C * Real.exp (lam * ξ) / lam) * (Real.exp (lam * η) / lam) := by
          gcongr
          exact integral_exp_mul_le hlam
      _ = C * Real.exp (lam * (ξ + η)) / lam ^ 2 := by
          rw [mul_add, Real.exp_add]
          ring
  calc ‖termJ1 G η + termJ2 G ξ η‖
      ≤ ‖termJ1 G η‖ + ‖termJ2 G ξ η‖ := norm_add_le _ _
    _ ≤ C * Real.exp (lam * (ξ + η)) / (2 * lam ^ 2) +
          C * Real.exp (lam * (ξ + η)) / lam ^ 2 := add_le_add hj1 hj2
    _ = (3 / 2 : ℝ) * C * Real.exp (lam * (ξ + η)) / lam ^ 2 := by ring

/-- Weighted Gronwall bound for solutions to inhomogeneous characteristic Volterra equations on
`charDomain x` (`0 ≤ x ≤ ℓ`). -/
theorem volterra_char_bound {N : ℕ} {x ℓ A₀ : ℝ} (hx : 0 ≤ x) (hxℓ : x ≤ ℓ)
    {P Q : ℝ → Matrix (Fin N) (Fin N) ℂ} (hP : IsC0MatrixOn ℓ P) (hQ : IsC0MatrixOn ℓ Q)
    {D H : ℝ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hD : ContinuousOn (Function.uncurry D) (charDomain x))
    (hH : ∀ q ∈ charDomain x, ‖H q.1 q.2‖ ≤ A₀)
    (heq : ∀ q ∈ charDomain x, D q.1 q.2 = H q.1 q.2 +
      (2 : ℝ) • (∫ r in 0..q.2, ∫ τ in 0..r, (Q (r + τ) * D r τ - D r τ * P (r - τ))) +
      ∫ r in q.2..q.1, ∫ τ in 0..q.2, (Q (r + τ) * D r τ - D r τ * P (r - τ))) :
    let lam := 3 * (supNormIcc ℓ Q + supNormIcc ℓ P) + 1
    ∀ q ∈ charDomain x, ‖D q.1 q.2‖ ≤ 2 * A₀ * Real.exp (lam * x) := by
  intro lam
  have hℓ : 0 ≤ ℓ := hx.trans hxℓ
  have hPcont : ContinuousOn P (Icc 0 ℓ) := isC0MatrixOn_iff_continuousOn.mp hP
  have hQcont : ContinuousOn Q (Icc 0 ℓ) := isC0MatrixOn_iff_continuousOn.mp hQ
  have hP₀ := continuous_extendC0 hℓ hPcont
  have hQ₀ := continuous_extendC0 hℓ hQcont
  let D₀ : ℝ → ℝ → Matrix (Fin N) (Fin N) ℂ := fun r τ ↦
    let q' := retractChar x (r, τ)
    D q'.1 q'.2
  have hD₀ : Continuous (Function.uncurry D₀) :=
    hD.comp_continuous (continuous_retractChar x) (retractChar_mem hx)
  let G₀ := goursatF (extendC0 ℓ P) (extendC0 ℓ Q) D₀
  have hG₀ : Continuous (Function.uncurry G₀) := continuous_goursatF hP₀ hQ₀ hD₀
  let M := supNormIcc ℓ Q + supNormIcc ℓ P
  have hM : 0 ≤ M := add_nonneg (supNormIcc_nonneg _ _) (supNormIcc_nonneg _ _)
  have hlam : 0 < lam := by linarith
  let W : ℝ × ℝ → ℝ := fun q ↦ Real.exp (-lam * (q.1 + q.2)) * ‖D q.1 q.2‖
  have hDnorm : ContinuousOn (fun q : ℝ × ℝ ↦ ‖D q.1 q.2‖) (charDomain x) :=
    ((continuous_linftyOp_of_continuous hD₀).continuousOn.norm).congr fun q hq ↦ by
      change ‖D q.1 q.2‖ = ‖D (retractChar x (q.1, q.2)).1 (retractChar x (q.1, q.2)).2‖
      rw [Prod.mk.eta, retractChar_of_mem hq]
  have hWcont : ContinuousOn W (charDomain x) :=
    ((Real.continuous_exp.comp (continuous_const.mul
      (continuous_fst.add continuous_snd))).continuousOn).mul hDnorm
  have hne : (W '' charDomain x).Nonempty := ⟨W (0, 0), (0, 0), ⟨le_rfl, le_rfl, by simpa⟩, rfl⟩
  have hbdd : BddAbove (W '' charDomain x) :=
    ((isCompact_charDomain x).image_of_continuousOn hWcont).bddAbove
  let S := sSup (W '' charDomain x)
  have hS_nonneg : 0 ≤ S := by
    refine le_csSup_of_le hbdd ⟨(0, 0), ⟨le_rfl, le_rfl, by simpa⟩, rfl⟩ ?_
    exact mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have hD_le_S : ∀ q ∈ charDomain x, ‖D q.1 q.2‖ ≤ S * Real.exp (lam * (q.1 + q.2)) := by
    intro q hq
    have hWq : W q ≤ S := le_csSup hbdd (mem_image_of_mem _ hq)
    calc ‖D q.1 q.2‖ = Real.exp (lam * (q.1 + q.2)) * W q := by
          simp only [W, ← mul_assoc, ← Real.exp_add]
          simp
      _ ≤ Real.exp (lam * (q.1 + q.2)) * S := mul_le_mul_of_nonneg_left hWq (Real.exp_pos _).le
      _ = S * Real.exp (lam * (q.1 + q.2)) := mul_comm _ _
  have hS_step : ∀ q ∈ charDomain x, W q ≤ A₀ + (1 / 2 : ℝ) * S := by
    intro q hq
    have hvol : D q.1 q.2 = H q.1 q.2 + (termJ1 G₀ q.2 + termJ2 G₀ q.1 q.2) := by
      rw [heq q hq, add_assoc,
        termJ1_add_termJ2_eq (continuous_linftyOp_of_continuous hG₀) q.1 hq.1]
      congr 2
      · congr 1
        refine intervalIntegral.integral_congr fun r hr ↦
          intervalIntegral.integral_congr fun τ hτ ↦ ?_
        rw [uIcc_of_le hq.1] at hr; rw [uIcc_of_le hr.1] at hτ
        have hmem : (r, τ) ∈ charDomain x := ⟨hτ.1, hτ.2, by linarith [hr.2, hτ.2, hq.2.1, hq.2.2]⟩
        have hadd : r + τ ∈ Icc 0 ℓ := ⟨by linarith [hτ.1, hτ.2], hmem.2.2.trans hxℓ⟩
        have hsub : r - τ ∈ Icc 0 ℓ := ⟨by linarith [hτ.2], by linarith [hτ.1, hmem.2.2, hxℓ]⟩
        have hret : retractChar x (r, τ) = (r, τ) := retractChar_of_mem hmem
        simp [G₀, goursatF, D₀, hret, extendC0_of_mem Q hadd, extendC0_of_mem P hsub]
      · refine intervalIntegral.integral_congr fun r hr ↦
          intervalIntegral.integral_congr fun τ hτ ↦ ?_
        rw [uIcc_of_le hq.2.1] at hr; rw [uIcc_of_le hq.1] at hτ
        have hmem : (r, τ) ∈ charDomain x :=
          ⟨hτ.1, hτ.2.trans hr.1, by linarith [hr.2, hτ.2, hq.2.2]⟩
        have hadd : r + τ ∈ Icc 0 ℓ := ⟨by linarith [hτ.1, hmem.2.1], hmem.2.2.trans hxℓ⟩
        have hsub : r - τ ∈ Icc 0 ℓ := ⟨by linarith [hmem.2.1], by linarith [hτ.1, hmem.2.2, hxℓ]⟩
        have hret : retractChar x (r, τ) = (r, τ) := retractChar_of_mem hmem
        simp [G₀, goursatF, D₀, hret, extendC0_of_mem Q hadd, extendC0_of_mem P hsub]
    have hGb : ∀ r τ, 0 ≤ τ → τ ≤ r → r + τ ≤ q.1 + q.2 →
        ‖G₀ r τ‖ ≤ (M * S) * Real.exp (lam * (r + τ)) := by
      intro r τ hτ hτr hrτ
      have hmem : (r, τ) ∈ charDomain x := ⟨hτ, hτr, hrτ.trans hq.2.2⟩
      have hadd : r + τ ∈ Icc 0 ℓ := ⟨by linarith, hmem.2.2.trans hxℓ⟩
      have hsub : r - τ ∈ Icc 0 ℓ := ⟨by linarith, by linarith [hmem.2.2, hxℓ]⟩
      have hret : retractChar x (r, τ) = (r, τ) := retractChar_of_mem hmem
      have hQle : ‖extendC0 ℓ Q (r + τ)‖ ≤ supNormIcc ℓ Q := by
        simpa [extendC0_of_mem Q hadd] using norm_le_supNormIcc hQcont hadd
      have hPle : ‖extendC0 ℓ P (r - τ)‖ ≤ supNormIcc ℓ P := by
        simpa [extendC0_of_mem P hsub] using norm_le_supNormIcc hPcont hsub
      have hDle : ‖D₀ r τ‖ ≤ S * Real.exp (lam * (r + τ)) := by
        simpa [D₀, hret] using hD_le_S (r, τ) hmem
      have hQnn : 0 ≤ supNormIcc ℓ Q := supNormIcc_nonneg _ _
      have hSexp : 0 ≤ S * Real.exp (lam * (r + τ)) := mul_nonneg hS_nonneg (Real.exp_pos _).le
      calc ‖G₀ r τ‖
          ≤ ‖extendC0 ℓ Q (r + τ)‖ * ‖D₀ r τ‖ + ‖D₀ r τ‖ * ‖extendC0 ℓ P (r - τ)‖ :=
            (norm_sub_le _ _).trans (add_le_add (Matrix.linfty_opNorm_mul _ _)
              (Matrix.linfty_opNorm_mul _ _))
        _ ≤ supNormIcc ℓ Q * (S * Real.exp (lam * (r + τ))) +
              (S * Real.exp (lam * (r + τ))) * supNormIcc ℓ P := by gcongr
        _ = (M * S) * Real.exp (lam * (r + τ)) := by simp only [M]; ring
    have hJ := norm_termJ1_add_termJ2_le (G := G₀)
      (mul_nonneg hM hS_nonneg) hlam hq.1 hq.2.1 hGb
    have hexp_le : Real.exp (-lam * (q.1 + q.2)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ q.1 + q.2 := by linarith [hq.1, hq.2.1]
      nlinarith
    have hA₀ : 0 ≤ A₀ := (norm_nonneg _).trans (hH q hq)
    calc W q = Real.exp (-lam * (q.1 + q.2)) * ‖D q.1 q.2‖ := rfl
      _ ≤ Real.exp (-lam * (q.1 + q.2)) * (‖H q.1 q.2‖ + ‖termJ1 G₀ q.2 + termJ2 G₀ q.1 q.2‖) := by
          gcongr; rw [hvol]; exact norm_add_le _ _
      _ ≤ 1 * A₀ + Real.exp (-lam * (q.1 + q.2)) *
            ((3 / 2 : ℝ) * (M * S) * Real.exp (lam * (q.1 + q.2)) / lam ^ 2) := by
          rw [mul_add]
          exact add_le_add (mul_le_mul hexp_le (hH q hq) (norm_nonneg _) zero_le_one)
            (mul_le_mul_of_nonneg_left hJ (Real.exp_pos _).le)
      _ = A₀ + ((3 / 2 : ℝ) * M / lam ^ 2) * S := by
          have hmul : Real.exp (-lam * (q.1 + q.2)) * Real.exp (lam * (q.1 + q.2)) = 1 := by
            rw [← Real.exp_add]; simp
          calc 1 * A₀ + Real.exp (-lam * (q.1 + q.2)) *
                ((3 / 2 : ℝ) * (M * S) * Real.exp (lam * (q.1 + q.2)) / lam ^ 2)
              = A₀ + (Real.exp (-lam * (q.1 + q.2)) * Real.exp (lam * (q.1 + q.2))) *
                  ((3 / 2 : ℝ) * M / lam ^ 2) * S := by ring
            _ = A₀ + ((3 / 2 : ℝ) * M / lam ^ 2) * S := by rw [hmul, one_mul]
      _ ≤ A₀ + (1 / 2 : ℝ) * S := by
          refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ hS_nonneg)
          have hlam1 : 1 ≤ lam := by linarith
          have hsq : lam ≤ lam ^ 2 := by nlinarith
          have h3M : (3 / 2 : ℝ) * M ≤ (1 / 2 : ℝ) * lam ^ 2 := by
            have : (3 : ℝ) * M ≤ lam := by simp only [lam, M]; linarith
            linarith
          calc (3 / 2 : ℝ) * M / lam ^ 2
              ≤ ((1 / 2 : ℝ) * lam ^ 2) / lam ^ 2 := div_le_div_of_nonneg_right h3M (sq_nonneg _)
            _ = 1 / 2 := by field_simp
  have hS_le : S ≤ 2 * A₀ := by
    have hS' : S ≤ A₀ + (1 / 2 : ℝ) * S := by
      refine csSup_le hne ?_
      rintro _ ⟨q, hq, rfl⟩
      exact hS_step q hq
    linarith
  intro q hq
  calc ‖D q.1 q.2‖ ≤ S * Real.exp (lam * (q.1 + q.2)) := hD_le_S q hq
    _ ≤ (2 * A₀) * Real.exp (lam * x) := by
        gcongr
        · linarith
        · exact hq.2.2

end VolterraEstimates

end Papers.arxiv_2407_12205
