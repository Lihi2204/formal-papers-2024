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

public import Papers.arxiv_2407_20349.LegendreWDVV

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Type $A_n$ Rational Prepotential, Metric, and Legendre Coordinate Change

Formalization of the rational $A_n$ $\vee$-system prepotential, constant metric $\eta$, inverse
metric $\eta^{-1}$, open regularity domain `anRatDomain`, contravariant Legendre coordinates
`anRatTransform`, Lemma 2.1, covariant coordinate identity, and
invertibility of the Jacobian matrix from Section 2 of
Feigin--Kaminski--Strachan (`arXiv:2407.20349v1`).

## Main declarations

* `Papers.arxiv_2407_20349.anRatParamSum`, `Papers.arxiv_2407_20349.anRatPotential`,
  `Papers.arxiv_2407_20349.anRatMetric`, `Papers.arxiv_2407_20349.anRatInvMetric`,
  `Papers.arxiv_2407_20349.anRatMetric_mul_anRatInvMetric`,
  `Papers.arxiv_2407_20349.anRatInvMetric_mul_anRatMetric`,
  `Papers.arxiv_2407_20349.isUnit_anRatMetric_det`,
  `Papers.arxiv_2407_20349.anRatMetric_inv_eq`
* `Papers.arxiv_2407_20349.anRatDomain`, `Papers.arxiv_2407_20349.isOpen_anRatDomain`,
  `Papers.arxiv_2407_20349.anRatWitness`,
  `Papers.arxiv_2407_20349.anRatWitness_mem_anRatDomain`,
  `Papers.arxiv_2407_20349.anRatDomain_nonempty`
* `Papers.arxiv_2407_20349.contDiffOn_anRatPotential`,
  `Papers.arxiv_2407_20349.anRatPotential_secondPartial_diag`,
  `Papers.arxiv_2407_20349.anRatPotential_secondPartial_offdiag`,
  `Papers.arxiv_2407_20349.anRatPotential_thirdPartial_eq`,
  `Papers.arxiv_2407_20349.anRatMetric_eq_sum_mul_thirdDerivMatrix`
* `Papers.arxiv_2407_20349.anRatTransform`, `Papers.arxiv_2407_20349.anRat_coord_inv`,
  `Papers.arxiv_2407_20349.anRat_log_coord_gamma`,
  `Papers.arxiv_2407_20349.anRatHessianShift`,
  `Papers.arxiv_2407_20349.anRatMetric_mulVec_anRatTransform_eq_cov`,
  `Papers.arxiv_2407_20349.anRatMetric_mulVec_anRatTransform`,
  `Papers.arxiv_2407_20349.hasFDerivAt_anRatTransform`,
  `Papers.arxiv_2407_20349.differentiableOn_anRatTransform`,
  `Papers.arxiv_2407_20349.isUnit_fderiv_anRatTransform_det`

## Source correspondence

Corresponds to `main.tex` Section 2,
equations `\eqref{eqn: An rat sol}`, `\eqref{eqn: Vmetric}`, `\eqref{eqn.Anrat.invmetric}`,
`\eqref{eqn: An rat hat cov}`, `\eqref{eqn: hat cont}`, and Lemma 2.1 (`\label{thm: An cont coord}`,
lines 163–244).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2407_20349

open Filter Matrix Set TauCeti
open scoped ContDiff Topology

section TypeARationalCoords

variable {n : ℕ}

/-! ### Parameters, Potential, and Metric -/

/-- Sum of deformation parameters $K = \sum_{i=1}^n k_i$. -/
def anRatParamSum (k : Fin n → ℂ) : ℂ :=
  ∑ i : Fin n, k i

/-- Definitional unfolding of `anRatParamSum`. -/
theorem anRatParamSum_def (k : Fin n → ℂ) : anRatParamSum k = ∑ i : Fin n, k i := by
  rfl

/-- Type $A_n$ rational WDVV prepotential (`\eqref{eqn: An rat sol}`):
$F(x) = \sum_i k_i (x^i)^2 \log(x^i) + \sum_{i < j} k_i k_j (x^i - x^j)^2 \log(x^i - x^j)$. -/
noncomputable def anRatPotential (k : Fin n → ℂ) (x : Fin n → ℂ) : ℂ :=
  ∑ i : Fin n, k i * sqMulLog (x i) +
    ∑ i : Fin n, ∑ j : Fin n, if i < j then k i * k j * sqMulLog (x i - x j) else 0

/-- Definitional unfolding of `anRatPotential`. -/
theorem anRatPotential_def (k : Fin n → ℂ) (x : Fin n → ℂ) :
    anRatPotential k x = ∑ i : Fin n, k i * sqMulLog (x i) +
      ∑ i : Fin n, ∑ j : Fin n, if i < j then k i * k j * sqMulLog (x i - x j) else 0 := by
  rfl

/-- Constant metric $\eta$ for the type $A_n$ rational $\vee$-system (`main.tex` lines 176–181). -/
def anRatMetric (k : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun α β ↦
    if α = β then 2 * k α * (anRatParamSum k - k α + 1) else -2 * k α * k β

/-- Definitional unfolding of `anRatMetric`. -/
theorem anRatMetric_def (k : Fin n → ℂ) :
    anRatMetric k = Matrix.of fun α β ↦
      if α = β then 2 * k α * (anRatParamSum k - k α + 1) else -2 * k α * k β := by
  rfl

/-- Entry evaluation of `anRatMetric`. -/
@[simp, grind =]
theorem anRatMetric_apply (k : Fin n → ℂ) (α β : Fin n) :
    anRatMetric k α β =
      if α = β then 2 * k α * (anRatParamSum k - k α + 1) else -2 * k α * k β := by
  rfl

/-- Symmetry of `anRatMetric`. -/
theorem anRatMetric_transpose (k : Fin n → ℂ) : (anRatMetric k)ᵀ = anRatMetric k := by
  ext α β; simp only [Matrix.transpose_apply, anRatMetric_apply]
  by_cases h : α = β
  · subst h; simp
  · simp [h, Ne.symm h]; ring

/-- Inverse metric $\eta^{-1}$ for the type $A_n$ rational $\vee$-system
(`\eqref{eqn.Anrat.invmetric}`). -/
noncomputable def anRatInvMetric (k : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun α β ↦
    if α = β then (k α + 1) / (2 * k α * (anRatParamSum k + 1))
    else 1 / (2 * (anRatParamSum k + 1))

/-- Definitional unfolding of `anRatInvMetric`. -/
theorem anRatInvMetric_def (k : Fin n → ℂ) :
    anRatInvMetric k = Matrix.of fun α β ↦
      if α = β then (k α + 1) / (2 * k α * (anRatParamSum k + 1))
      else 1 / (2 * (anRatParamSum k + 1)) := by
  rfl

/-- Entry evaluation of `anRatInvMetric`. -/
@[simp, grind =]
theorem anRatInvMetric_apply (k : Fin n → ℂ) (α β : Fin n) :
    anRatInvMetric k α β =
      if α = β then (k α + 1) / (2 * k α * (anRatParamSum k + 1))
      else 1 / (2 * (anRatParamSum k + 1)) := by
  rfl

/-- Right-inverse relation $\eta \eta^{-1} = I$ whenever $k_i \ne 0$ and $K + 1 \ne 0$. -/
theorem anRatMetric_mul_anRatInvMetric {k : Fin n → ℂ} (hk : ∀ i, k i ≠ 0)
    (hK : anRatParamSum k + 1 ≠ 0) :
    anRatMetric k * anRatInvMetric k = 1 := by
  ext α β; rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum_erase : ∀ a : Fin n, ∑ l ∈ Finset.univ.erase a, k l = anRatParamSum k - k a :=
    fun a ↦ by
      rw [anRatParamSum_def, ← Finset.add_sum_erase Finset.univ k (Finset.mem_univ a)]; ring
  by_cases hαβ : α = β
  · subst hαβ; simp only [↓reduceIte, anRatMetric_apply, anRatInvMetric_apply]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ α)]
    have hrest : ∑ l ∈ Finset.univ.erase α,
        (if α = l then 2 * k α * (anRatParamSum k - k α + 1) else -2 * k α * k l) *
          (if l = α then (k l + 1) / (2 * k l * (anRatParamSum k + 1))
            else 1 / (2 * (anRatParamSum k + 1))) =
        (-2 * k α * (1 / (2 * (anRatParamSum k + 1)))) *
          ∑ l ∈ Finset.univ.erase α, k l := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hlα : l ≠ α := (Finset.mem_erase.mp hl).1
      simp only [Ne.symm hlα, hlα, ↓reduceIte]; ring
    rw [hrest, hsum_erase α]; simp only [↓reduceIte]; field_simp [hk α, hK]; ring
  · simp only [hαβ, ↓reduceIte, anRatMetric_apply, anRatInvMetric_apply]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ α)]
    have hβmem : β ∈ Finset.univ.erase α :=
      Finset.mem_erase.mpr ⟨Ne.symm hαβ, Finset.mem_univ β⟩
    rw [← Finset.add_sum_erase (Finset.univ.erase α) _ hβmem]
    have hother : ∑ l ∈ (Finset.univ.erase α).erase β,
        (if α = l then 2 * k α * (anRatParamSum k - k α + 1) else -2 * k α * k l) *
          (if l = β then (k l + 1) / (2 * k l * (anRatParamSum k + 1))
            else 1 / (2 * (anRatParamSum k + 1))) =
        (-2 * k α * (1 / (2 * (anRatParamSum k + 1)))) *
          ∑ l ∈ (Finset.univ.erase α).erase β, k l := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hlβ : l ≠ β := (Finset.mem_erase.mp hl).1
      have hlα : l ≠ α := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
      simp only [Ne.symm hlα, hlβ, ↓reduceIte]; ring
    have hsum2 : ∑ l ∈ (Finset.univ.erase α).erase β, k l = anRatParamSum k - k α - k β := by
      have h1 := Finset.add_sum_erase (Finset.univ.erase α) k hβmem
      rw [hsum_erase α] at h1; linear_combination h1
    rw [hother, hsum2]; simp only [hαβ, ↓reduceIte]; field_simp [hk β, hK]; ring

/-- Left-inverse relation $\eta^{-1} \eta = I$ whenever $k_i \ne 0$ and $K + 1 \ne 0$. -/
theorem anRatInvMetric_mul_anRatMetric {k : Fin n → ℂ} (hk : ∀ i, k i ≠ 0)
    (hK : anRatParamSum k + 1 ≠ 0) :
    anRatInvMetric k * anRatMetric k = 1 := by
  have hsym : (anRatInvMetric k)ᵀ = anRatInvMetric k := by
    ext α β; simp only [Matrix.transpose_apply, anRatInvMetric_apply]
    by_cases h : α = β
    · subst h; simp
    · simp [h, Ne.symm h]
  have hmul := congrArg Matrix.transpose (anRatMetric_mul_anRatInvMetric hk hK)
  rwa [Matrix.transpose_mul, hsym, anRatMetric_transpose, Matrix.transpose_one] at hmul

/-- Non-degeneracy $\det \eta \in \mathbb{C}^\times$ whenever $k_i \ne 0$ and $K + 1 \ne 0$. -/
theorem isUnit_anRatMetric_det {k : Fin n → ℂ} (hk : ∀ i, k i ≠ 0)
    (hK : anRatParamSum k + 1 ≠ 0) :
    IsUnit (anRatMetric k).det := by
  have h := congrArg Matrix.det (anRatMetric_mul_anRatInvMetric hk hK)
  rw [Matrix.det_mul, Matrix.det_one] at h
  exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one h)

/-- Matrix inverse equality $(\eta)^{-1} = \eta^{-1}$ whenever $k_i \ne 0$ and $K + 1 \ne 0$. -/
theorem anRatMetric_inv_eq {k : Fin n → ℂ} (hk : ∀ i, k i ≠ 0)
    (hK : anRatParamSum k + 1 ≠ 0) :
    (anRatMetric k)⁻¹ = anRatInvMetric k :=
  Matrix.inv_eq_right_inv (anRatMetric_mul_anRatInvMetric hk hK)

/-! ### Regularity Domain and Branch-Cut Lemmas -/

/-- Open regularity domain for the type $A_n$ rational prepotential and its Legendre
transformation $S_\gamma$. -/
def anRatDomain (γ : Fin n) : Set (Fin n → ℂ) :=
  {x | (∀ i : Fin n, |(x i).im| < (x i).re) ∧
    (∀ i : Fin n, i ≠ γ → (x γ - x i).im < 0 ∧ -(x γ - x i).im < (x γ - x i).re) ∧
    (∀ i j : Fin n, i < j → i ≠ γ → j ≠ γ → |(x i - x j).re| < (x i - x j).im)}

/-- Membership characterization of `anRatDomain`. -/
theorem anRatDomain_def (γ : Fin n) (x : Fin n → ℂ) :
    x ∈ anRatDomain γ ↔
      (∀ i : Fin n, |(x i).im| < (x i).re) ∧
      (∀ i : Fin n, i ≠ γ → (x γ - x i).im < 0 ∧ -(x γ - x i).im < (x γ - x i).re) ∧
      (∀ i j : Fin n, i < j → i ≠ γ → j ≠ γ → |(x i - x j).re| < (x i - x j).im) := by
  rfl

/-- `anRatDomain γ` is open in `Fin n → ℂ`. -/
theorem isOpen_anRatDomain (γ : Fin n) : IsOpen (anRatDomain γ) := by
  let app : Fin n → C(Fin n → ℂ, ℂ) := fun i ↦ ⟨fun x ↦ x i, continuous_apply i⟩
  have h1 : IsOpen {x : Fin n → ℂ | ∀ i : Fin n, |(x i).im| < (x i).re} := by
    rw [show {x : Fin n → ℂ | ∀ i : Fin n, |(x i).im| < (x i).re} =
        ⋂ i : Fin n, {x : Fin n → ℂ | |(x i).im| < (x i).re} by ext; simp]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt
      (Complex.continuous_im.comp (app i).continuous).abs
      (Complex.continuous_re.comp (app i).continuous)
  have h2 : IsOpen {x : Fin n → ℂ |
      ∀ i : Fin n, i ≠ γ → (x γ - x i).im < 0 ∧ -(x γ - x i).im < (x γ - x i).re} := by
    rw [show {x : Fin n → ℂ |
        ∀ i : Fin n, i ≠ γ → (x γ - x i).im < 0 ∧ -(x γ - x i).im < (x γ - x i).re} =
        ⋂ i : Fin n, ⋂ (_ : i ≠ γ),
          {x : Fin n → ℂ | (x γ - x i).im < 0 ∧ -(x γ - x i).im < (x γ - x i).re} by
      ext; simp]
    refine isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun _ ↦ ?_
    have hsub : Continuous fun x : Fin n → ℂ ↦ x γ - x i :=
      (app γ).continuous.sub (app i).continuous
    exact (isOpen_lt (Complex.continuous_im.comp hsub) continuous_const).inter
      (isOpen_lt (Complex.continuous_im.comp hsub).neg (Complex.continuous_re.comp hsub))
  have h3 : IsOpen {x : Fin n → ℂ |
      ∀ i j : Fin n, i < j → i ≠ γ → j ≠ γ → |(x i - x j).re| < (x i - x j).im} := by
    rw [show {x : Fin n → ℂ |
        ∀ i j : Fin n, i < j → i ≠ γ → j ≠ γ → |(x i - x j).re| < (x i - x j).im} =
        ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i < j), ⋂ (_ : i ≠ γ), ⋂ (_ : j ≠ γ),
          {x : Fin n → ℂ | |(x i - x j).re| < (x i - x j).im} by ext; simp]
    refine isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
      isOpen_iInter_of_finite fun _ ↦ isOpen_iInter_of_finite fun _ ↦
        isOpen_iInter_of_finite fun _ ↦ ?_
    have hsub : Continuous fun x : Fin n → ℂ ↦ x i - x j :=
      (app i).continuous.sub (app j).continuous
    exact isOpen_lt (Complex.continuous_re.comp hsub).abs (Complex.continuous_im.comp hsub)
  rw [show anRatDomain γ =
      {x | ∀ i : Fin n, |(x i).im| < (x i).re} ∩
        ({x | ∀ i : Fin n, i ≠ γ → (x γ - x i).im < 0 ∧ -(x γ - x i).im < (x γ - x i).re} ∩
          {x | ∀ i j : Fin n, i < j → i ≠ γ → j ≠ γ → |(x i - x j).re| < (x i - x j).im})
      from Set.ext fun x ↦ by simp [anRatDomain_def]]
  exact h1.inter (h2.inter h3)

/-- Explicit witness point in `anRatDomain γ`. -/
noncomputable def anRatWitness (γ : Fin n) : Fin n → ℂ :=
  fun i ↦ if i = γ then 2 else 1 + (((n : ℝ) - (i : ℝ)) / (4 * (n : ℝ)) : ℝ) * Complex.I

/-- Definitional unfolding of `anRatWitness`. -/
theorem anRatWitness_def (γ : Fin n) (i : Fin n) :
    anRatWitness γ i =
      if i = γ then 2 else 1 + (((n : ℝ) - (i : ℝ)) / (4 * (n : ℝ)) : ℝ) * Complex.I := by
  rfl

/-- `anRatWitness γ` lies in `anRatDomain γ`. -/
theorem anRatWitness_mem_anRatDomain (γ : Fin n) : anRatWitness γ ∈ anRatDomain γ := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Fin.pos γ)
  have him_bounds : ∀ i : Fin n,
      0 < ((n : ℝ) - (i : ℝ)) / (4 * (n : ℝ)) ∧
        ((n : ℝ) - (i : ℝ)) / (4 * (n : ℝ)) ≤ 1 / 4 := fun i ↦ by
    have hi_lt : (i : ℝ) < n := Nat.cast_lt.mpr i.isLt
    refine ⟨div_pos (by linarith) (by linarith), ?_⟩
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  rw [anRatDomain_def]; refine ⟨fun i ↦ ?_, fun i hi ↦ ?_, fun i j hij hi hj ↦ ?_⟩
  · by_cases hig : i = γ
    · simp [anRatWitness_def, hig]
    · obtain ⟨h0, h14⟩ := him_bounds i
      simp only [anRatWitness_def, hig, ↓reduceIte, Complex.add_re, Complex.one_re,
        Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
        Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.one_im,
        Complex.mul_im, zero_add]
      rw [abs_of_pos h0]; linarith
  · obtain ⟨h0, h14⟩ := him_bounds i
    simp only [anRatWitness_def, ↓reduceIte, hi, Complex.sub_re, Complex.add_re,
      Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.sub_im,
      Complex.add_im, Complex.one_im, Complex.mul_im, zero_add]
    have h2re : ((2 : ℂ)).re = 2 := by norm_num
    have h2im : ((2 : ℂ)).im = 0 := by norm_num
    rw [h2re, h2im]; constructor <;> linarith
  · have hij_lt : (i : ℝ) < j := Nat.cast_lt.mpr hij
    simp only [anRatWitness_def, hi, hj, ↓reduceIte, Complex.sub_re, Complex.add_re,
      Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.sub_im,
      Complex.add_im, Complex.one_im, Complex.mul_im, zero_add, abs_zero, ← sub_div]
    exact div_pos (by linarith) (by linarith)

/-- `anRatDomain γ` is nonempty whenever `γ : Fin n` exists. -/
theorem anRatDomain_nonempty (γ : Fin n) : (anRatDomain γ).Nonempty :=
  ⟨anRatWitness γ, anRatWitness_mem_anRatDomain γ⟩

/-- Every coordinate on `anRatDomain γ` has strictly positive real part. -/
theorem anRatDomain_re_pos {γ : Fin n} {x : Fin n → ℂ} (hx : x ∈ anRatDomain γ) (i : Fin n) :
    0 < (x i).re := by
  have hi := ((anRatDomain_def γ x).mp hx).1 i; linarith [abs_nonneg (x i).im]

/-- Every coordinate on `anRatDomain γ` lies in `Complex.slitPlane`. -/
theorem anRatDomain_slit_coord {γ : Fin n} {x : Fin n → ℂ} (hx : x ∈ anRatDomain γ) (i : Fin n) :
    x i ∈ Complex.slitPlane :=
  Or.inl (anRatDomain_re_pos hx i)

/-- Every difference $x^\gamma - x^i$ ($i \ne \gamma$) on `anRatDomain γ` lies in
`Complex.slitPlane`. -/
theorem anRatDomain_slit_gamma_sub {γ : Fin n} {x : Fin n → ℂ} (hx : x ∈ anRatDomain γ)
    {i : Fin n} (hi : i ≠ γ) :
    x γ - x i ∈ Complex.slitPlane :=
  Or.inr (((anRatDomain_def γ x).mp hx).2.1 i hi).1.ne

/-- Every difference $x^i - x^\gamma$ ($i \ne \gamma$) on `anRatDomain γ` lies in
`Complex.slitPlane`. -/
theorem anRatDomain_slit_sub_gamma {γ : Fin n} {x : Fin n → ℂ} (hx : x ∈ anRatDomain γ)
    {i : Fin n} (hi : i ≠ γ) :
    x i - x γ ∈ Complex.slitPlane := by
  have him : 0 < (x i - x γ).im := by
    have h := (((anRatDomain_def γ x).mp hx).2.1 i hi).1
    rw [show x i - x γ = -(x γ - x i) by ring, Complex.neg_im]; linarith
  exact Or.inr him.ne'

/-- Every ordered difference $x^i - x^j$ ($i < j$) on `anRatDomain γ` lies in
`Complex.slitPlane`. -/
theorem anRatDomain_slit_sub {γ : Fin n} {x : Fin n → ℂ} (hx : x ∈ anRatDomain γ)
    {i j : Fin n} (hij : i < j) :
    x i - x j ∈ Complex.slitPlane := by
  by_cases hi : i = γ
  · subst hi; exact anRatDomain_slit_gamma_sub hx hij.ne'
  · by_cases hj : j = γ
    · subst hj; exact anRatDomain_slit_sub_gamma hx hi
    · have h := ((anRatDomain_def γ x).mp hx).2.2 i j hij hi hj
      exact Or.inr (by linarith [abs_nonneg (x i - x j).re] : 0 < (x i - x j).im).ne'

/-- The ratio $x^i / x^\gamma$ lies in `Complex.slitPlane` on `anRatDomain γ`. -/
theorem anRatDomain_slit_div_gamma {γ : Fin n} {x : Fin n → ℂ} (hx : x ∈ anRatDomain γ)
    (i : Fin n) :
    x i / x γ ∈ Complex.slitPlane := by
  have hi := abs_lt.mp (((anRatDomain_def γ x).mp hx).1 i)
  have hg := abs_lt.mp (((anRatDomain_def γ x).mp hx).1 γ)
  have hnsq : 0 < Complex.normSq (x γ) :=
    Complex.normSq_pos.mpr (Complex.slitPlane_ne_zero (anRatDomain_slit_coord hx γ))
  have hp1 : 0 < ((x i).re + (x i).im) * ((x γ).re + (x γ).im) :=
    mul_pos (by linarith) (by linarith)
  have hp2 : 0 < ((x i).re - (x i).im) * ((x γ).re - (x γ).im) :=
    mul_pos (by linarith) (by linarith)
  exact Or.inl (by rw [Complex.div_re, ← add_div]; exact div_pos (by linarith) hnsq)

private lemma anRatDomain_div_gamma_sub_im_pos {γ : Fin n} {x : Fin n → ℂ} (hx : x ∈ anRatDomain γ)
    {i j : Fin n} (hij : i < j) (hi : i ≠ γ) (hj : j ≠ γ) :
    0 < ((x i - x j) / (x γ - x j)).im := by
  have h1 := abs_lt.mp (((anRatDomain_def γ x).mp hx).2.2 i j hij hi hj)
  have h2 := (((anRatDomain_def γ x).mp hx).2.1 j hj)
  have hnsq : 0 < Complex.normSq (x γ - x j) :=
    Complex.normSq_pos.mpr (Complex.slitPlane_ne_zero (anRatDomain_slit_gamma_sub hx hj))
  have hp1 : 0 < ((x i - x j).im + (x i - x j).re) * ((x γ - x j).re - (x γ - x j).im) :=
    mul_pos (by linarith) (by linarith)
  have hp2 : 0 < ((x i - x j).im - (x i - x j).re) * ((x γ - x j).re + (x γ - x j).im) :=
    mul_pos (by linarith) (by linarith)
  rw [Complex.div_im, ← sub_div]; exact div_pos (by linarith) hnsq

private lemma anRatDomain_div_gamma_sub_rev_im_neg {γ : Fin n} {x : Fin n → ℂ}
    (hx : x ∈ anRatDomain γ) {i j : Fin n} (hij : i < j) (hi : i ≠ γ) (hj : j ≠ γ) :
    ((x j - x i) / (x γ - x i)).im < 0 := by
  have h1 := abs_lt.mp (((anRatDomain_def γ x).mp hx).2.2 i j hij hi hj)
  have h2 := (((anRatDomain_def γ x).mp hx).2.1 i hi)
  have hnsq : 0 < Complex.normSq (x γ - x i) :=
    Complex.normSq_pos.mpr (Complex.slitPlane_ne_zero (anRatDomain_slit_gamma_sub hx hi))
  have hp1 : 0 < ((x i - x j).im + (x i - x j).re) * ((x γ - x i).re - (x γ - x i).im) :=
    mul_pos (by linarith) (by linarith)
  have hp2 : 0 < ((x i - x j).im - (x i - x j).re) * ((x γ - x i).re + (x γ - x i).im) :=
    mul_pos (by linarith) (by linarith)
  rw [Complex.div_im, ← sub_div, show x j - x i = -(x i - x j) by ring, Complex.neg_re,
    Complex.neg_im]
  exact div_neg_of_neg_of_pos (by linarith) hnsq

/-- The ratio $(x^i - x^j) / (x^\gamma - x^j)$ lies in `Complex.slitPlane` for $i < j$,
$i, j \ne \gamma$. -/
theorem anRatDomain_slit_sub_div_gamma_sub {γ : Fin n} {x : Fin n → ℂ} (hx : x ∈ anRatDomain γ)
    {i j : Fin n} (hij : i < j) (hi : i ≠ γ) (hj : j ≠ γ) :
    (x i - x j) / (x γ - x j) ∈ Complex.slitPlane :=
  Or.inr (anRatDomain_div_gamma_sub_im_pos hx hij hi hj).ne'

/-- The ratio $(x^j - x^i) / (x^\gamma - x^i)$ lies in `Complex.slitPlane` for $i < j$,
$i, j \ne \gamma$. -/
theorem anRatDomain_slit_sub_div_gamma_sub_rev {γ : Fin n} {x : Fin n → ℂ}
    (hx : x ∈ anRatDomain γ) {i j : Fin n} (hij : i < j) (hi : i ≠ γ) (hj : j ≠ γ) :
    (x j - x i) / (x γ - x i) ∈ Complex.slitPlane :=
  Or.inr (anRatDomain_div_gamma_sub_rev_im_neg hx hij hi hj).ne

private lemma log_neg_of_im_neg {w : ℂ} (hw : w.im < 0) :
    Complex.log (-w) = Complex.log w + Real.pi * Complex.I := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  have harg0 : -Real.pi < w.arg := Complex.neg_pi_lt_arg w
  have harg1 : w.arg < 0 := Complex.arg_neg_iff.mpr hw
  rw [← show Complex.exp (Complex.log w + Real.pi * Complex.I) = -w by
    rw [Complex.exp_add, Complex.exp_log hw0, Complex.exp_pi_mul_I, mul_neg_one]]
  exact Complex.log_exp (by simp [Complex.log_im]; linarith)
    (by simp [Complex.log_im]; linarith)

private lemma log_neg_of_im_pos {w : ℂ} (hw : 0 < w.im) :
    Complex.log (-w) = Complex.log w - Real.pi * Complex.I := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  have harg0 : 0 < w.arg := lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hw.le) fun h ↦ by
    have := Complex.arg_eq_zero_iff.mp h.symm; linarith
  have harg1 : w.arg < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr hw.ne')
  rw [← show Complex.exp (Complex.log w - Real.pi * Complex.I) = -w by
    rw [Complex.exp_sub, Complex.exp_log hw0, Complex.exp_pi_mul_I, div_neg, div_one]]
  exact Complex.log_exp (by simp [Complex.log_im]; linarith)
    (by simp [Complex.log_im]; linarith)

/-- Branch identity $\log(x^i - x^\gamma) = \log(x^\gamma - x^i) + i\pi$ on `anRatDomain γ`. -/
theorem anRatDomain_log_sub_gamma {γ : Fin n} {x : Fin n → ℂ} (hx : x ∈ anRatDomain γ)
    {i : Fin n} (hi : i ≠ γ) :
    Complex.log (x i - x γ) = Complex.log (x γ - x i) + Real.pi * Complex.I := by
  rw [show x i - x γ = -(x γ - x i) by ring]
  exact log_neg_of_im_neg (((anRatDomain_def γ x).mp hx).2.1 i hi).1

/-- Branch identity $\log(x^j - x^i) = \log(x^i - x^j) - i\pi$ for $i < j$, $i, j \ne \gamma$
on `anRatDomain γ`. -/
theorem anRatDomain_log_sub_rev {γ : Fin n} {x : Fin n → ℂ} (hx : x ∈ anRatDomain γ)
    {i j : Fin n} (hij : i < j) (hi : i ≠ γ) (hj : j ≠ γ) :
    Complex.log (x j - x i) = Complex.log (x i - x j) - Real.pi * Complex.I := by
  have him : 0 < (x i - x j).im := by
    have h := ((anRatDomain_def γ x).mp hx).2.2 i j hij hi hj
    linarith [abs_nonneg (x i - x j).re]
  rw [show x j - x i = -(x i - x j) by ring]
  exact log_neg_of_im_pos him

/-- Quotient logarithm splitting $\log(x^i / x^\gamma) = \log(x^i) - \log(x^\gamma)$ on
`anRatDomain γ`. -/
theorem anRatDomain_log_div_gamma {γ : Fin n} {x : Fin n → ℂ} (hx : x ∈ anRatDomain γ)
    (i : Fin n) :
    Complex.log (x i / x γ) = Complex.log (x i) - Complex.log (x γ) := by
  have hi0 := Complex.slitPlane_ne_zero (anRatDomain_slit_coord hx i)
  have hg0 := Complex.slitPlane_ne_zero (anRatDomain_slit_coord hx γ)
  have hai : |(x i).arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (anRatDomain_re_pos hx i))
  have hag : |(x γ).arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (anRatDomain_re_pos hx γ))
  rw [← show Complex.exp (Complex.log (x i) - Complex.log (x γ)) = x i / x γ by
    rw [Complex.exp_sub, Complex.exp_log hi0, Complex.exp_log hg0]]
  exact Complex.log_exp
    (by simp [Complex.log_im]; linarith [(abs_lt.mp hai).1, (abs_lt.mp hag).2])
    (by simp [Complex.log_im]; linarith [(abs_lt.mp hai).2, (abs_lt.mp hag).1])

/-- Quotient logarithm splitting for $(x^i - x^j) / (x^\gamma - x^j)$ when $i < j$,
$i, j \ne \gamma$ on `anRatDomain γ`. -/
theorem anRatDomain_log_sub_div_gamma_sub {γ : Fin n} {x : Fin n → ℂ} (hx : x ∈ anRatDomain γ)
    {i j : Fin n} (hij : i < j) (hi : i ≠ γ) (hj : j ≠ γ) :
    Complex.log ((x i - x j) / (x γ - x j)) =
      Complex.log (x i - x j) - Complex.log (x γ - x j) := by
  have hz0 := Complex.slitPlane_ne_zero (anRatDomain_slit_sub hx hij)
  have hw0 := Complex.slitPlane_ne_zero (anRatDomain_slit_gamma_sub hx hj)
  have hzim : 0 < (x i - x j).im := by
    have h := ((anRatDomain_def γ x).mp hx).2.2 i j hij hi hj
    linarith [abs_nonneg (x i - x j).re]
  have hw2 := ((anRatDomain_def γ x).mp hx).2.1 j hj
  have hza0 : 0 < (x i - x j).arg := lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hzim.le)
    fun h ↦ by have := Complex.arg_eq_zero_iff.mp h.symm; linarith
  have hza1 : (x i - x j).arg < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr hzim.ne')
  have hwa0 : -(Real.pi / 2) < (x γ - x j).arg :=
    (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by linarith)))).1
  have hwa1 : (x γ - x j).arg < 0 := Complex.arg_neg_iff.mpr hw2.1
  have hsin : 0 < Real.sin ((x i - x j).arg - (x γ - x j).arg) := by
    rw [Real.sin_sub, Complex.sin_arg, Complex.cos_arg hw0, Complex.cos_arg hz0, Complex.sin_arg]
    have h1 := abs_lt.mp (((anRatDomain_def γ x).mp hx).2.2 i j hij hi hj)
    have hp1 : 0 < ((x i - x j).im + (x i - x j).re) * ((x γ - x j).re - (x γ - x j).im) :=
      mul_pos (by linarith) (by linarith)
    have hp2 : 0 < ((x i - x j).im - (x i - x j).re) * ((x γ - x j).re + (x γ - x j).im) :=
      mul_pos (by linarith) (by linarith)
    have hden : 0 < ‖x i - x j‖ * ‖x γ - x j‖ :=
      mul_pos (norm_pos_iff.mpr hz0) (norm_pos_iff.mpr hw0)
    rw [div_mul_div_comm, div_mul_div_comm, ← sub_div]; exact div_pos (by linarith) hden
  have hlt : (x i - x j).arg - (x γ - x j).arg < Real.pi := by
    by_contra hge; push Not at hge
    have hsn := Real.sin_nonneg_of_nonneg_of_le_pi
      (x := (x i - x j).arg - (x γ - x j).arg - Real.pi) (by linarith) (by linarith)
    rw [Real.sin_sub_pi] at hsn; linarith
  rw [← show Complex.exp (Complex.log (x i - x j) - Complex.log (x γ - x j)) =
      (x i - x j) / (x γ - x j) by
    rw [Complex.exp_sub, Complex.exp_log hz0, Complex.exp_log hw0]]
  exact Complex.log_exp (by simp [Complex.log_im]; linarith)
    (by simp [Complex.log_im]; linarith)

/-- Quotient logarithm splitting for $(x^j - x^i) / (x^\gamma - x^i)$ when $i < j$,
$i, j \ne \gamma$ on `anRatDomain γ`. -/
theorem anRatDomain_log_sub_div_gamma_sub_rev {γ : Fin n} {x : Fin n → ℂ}
    (hx : x ∈ anRatDomain γ) {i j : Fin n} (hij : i < j) (hi : i ≠ γ) (hj : j ≠ γ) :
    Complex.log ((x j - x i) / (x γ - x i)) =
      Complex.log (x j - x i) - Complex.log (x γ - x i) := by
  have hz0 : x j - x i ≠ 0 := fun h ↦ Complex.slitPlane_ne_zero (anRatDomain_slit_sub hx hij)
    (by linear_combination -h)
  have hw0 := Complex.slitPlane_ne_zero (anRatDomain_slit_gamma_sub hx hi)
  have hzim : (x j - x i).im < 0 := by
    have h := ((anRatDomain_def γ x).mp hx).2.2 i j hij hi hj
    rw [show x j - x i = -(x i - x j) by ring, Complex.neg_im]
    linarith [abs_nonneg (x i - x j).re]
  have hw2 := ((anRatDomain_def γ x).mp hx).2.1 i hi
  have hza0 : -Real.pi < (x j - x i).arg := Complex.neg_pi_lt_arg _
  have hza1 : (x j - x i).arg < 0 := Complex.arg_neg_iff.mpr hzim
  have hwa0 : -(Real.pi / 2) < (x γ - x i).arg :=
    (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by linarith)))).1
  have hwa1 : (x γ - x i).arg < 0 := Complex.arg_neg_iff.mpr hw2.1
  rw [← show Complex.exp (Complex.log (x j - x i) - Complex.log (x γ - x i)) =
      (x j - x i) / (x γ - x i) by
    rw [Complex.exp_sub, Complex.exp_log hz0, Complex.exp_log hw0]]
  exact Complex.log_exp (by simp [Complex.log_im]; linarith)
    (by simp [Complex.log_im]; linarith [Real.pi_pos])

/-! ### Regularity and Derivatives of `anRatPotential` -/

private noncomputable def coordLin (i : Fin n) : (Fin n → ℂ) →ₗ[ℂ] ℂ :=
  (LinearMap.proj i : (Fin n → ℂ) →ₗ[ℂ] ℂ)

private noncomputable def diffLin (i j : Fin n) : (Fin n → ℂ) →ₗ[ℂ] ℂ :=
  (LinearMap.proj i : (Fin n → ℂ) →ₗ[ℂ] ℂ) - (LinearMap.proj j : (Fin n → ℂ) →ₗ[ℂ] ℂ)

private lemma anRatPotential_eq_linear_sum (k : Fin n → ℂ) :
    anRatPotential k = fun x ↦
      ∑ i : Fin n, k i * sqMulLog (coordLin i x + 0) +
        ∑ i : Fin n, ∑ j : Fin n,
          if i < j then k i * k j * sqMulLog (diffLin i j x + 0) else 0 := by
  funext x; simp [anRatPotential_def, coordLin, diffLin]

private lemma coord_term_contDiffAt (k : Fin n → ℂ) {γ : Fin n} {x : Fin n → ℂ}
    (hx : x ∈ anRatDomain γ) (m : ℕ∞ω) (i : Fin n) :
    ContDiffAt ℂ m (fun y ↦ k i * sqMulLog (coordLin i y + 0)) x :=
  contDiffAt_const.mul (contDiffAt_comp_linear (coordLin i) 0
    (contDiffAt_sqMulLog (by simpa [coordLin] using anRatDomain_slit_coord hx i)))

private lemma diff_term_contDiffAt (k : Fin n → ℂ) {γ : Fin n} {x : Fin n → ℂ}
    (hx : x ∈ anRatDomain γ) (m : ℕ∞ω) (i j : Fin n) :
    ContDiffAt ℂ m
      (fun y ↦ if i < j then k i * k j * sqMulLog (diffLin i j y + 0) else 0) x := by
  by_cases hij : i < j
  · simp only [hij, ↓reduceIte]
    exact contDiffAt_const.mul (contDiffAt_comp_linear (diffLin i j) 0
      (contDiffAt_sqMulLog (by simpa [diffLin] using anRatDomain_slit_sub hx hij)))
  · simp only [hij, ↓reduceIte]; exact contDiffAt_const

/-- `anRatPotential k` is $C^m$ (for any $m : \mathbb{N}\infty\omega$) on `anRatDomain γ`. -/
theorem contDiffOn_anRatPotential (k : Fin n → ℂ) (γ : Fin n) {m : ℕ∞ω} :
    ContDiffOn ℂ m (anRatPotential k) (anRatDomain γ) := fun x hx ↦ by
  rw [anRatPotential_eq_linear_sum k]
  exact ((ContDiffAt.sum fun i _ ↦ coord_term_contDiffAt k hx m i).add
    (ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦
      diff_term_contDiffAt k hx m i j)).contDiffWithinAt

private lemma sum_lt_indicator_diag (r : Fin n) (f : Fin n → Fin n → ℂ) :
    (∑ i : Fin n, ∑ j : Fin n,
      if i < j then f i j *
        ((if i = r then (1 : ℂ) else 0) - (if j = r then 1 else 0)) *
        ((if i = r then (1 : ℂ) else 0) - (if j = r then 1 else 0)) else 0) =
      ∑ i : Fin n, if r < i then f r i else if i < r then f i r else 0 := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
  have h1 : (∑ j : Fin n, if r < j then f r j *
      ((if r = r then (1 : ℂ) else 0) - (if j = r then 1 else 0)) *
      ((if r = r then (1 : ℂ) else 0) - (if j = r then 1 else 0)) else 0) =
      ∑ j : Fin n, if r < j then f r j else 0 :=
    Finset.sum_congr rfl fun j _ ↦ by
      by_cases hrj : r < j
      · simp only [hrj, hrj.ne', ↓reduceIte, sub_zero, mul_one]
      · simp only [hrj, ↓reduceIte]
  have h2 : (∑ i ∈ Finset.univ.erase r, ∑ j : Fin n, if i < j then f i j *
      ((if i = r then (1 : ℂ) else 0) - (if j = r then 1 else 0)) *
      ((if i = r then (1 : ℂ) else 0) - (if j = r then 1 else 0)) else 0) =
      ∑ i : Fin n, if i < r then f i r else 0 := by
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ if i < r then f i r else 0)
      (Finset.mem_univ r)]
    simp only [lt_self_iff_false, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hir : i ≠ r := (Finset.mem_erase.mp hi).1
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
    have hrest : ∑ j ∈ Finset.univ.erase r, (if i < j then f i j *
        ((if i = r then (1 : ℂ) else 0) - (if j = r then 1 else 0)) *
        ((if i = r then (1 : ℂ) else 0) - (if j = r then 1 else 0)) else 0) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        by_cases hij : i < j <;> simp [hij, hir, (Finset.mem_erase.mp hj).1]
    rw [hrest, add_zero]; by_cases hir_lt : i < r <;> simp [hir_lt, hir]
  rw [h1, h2, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hri : r < i
  · simp [hri, hri.not_gt]
  · by_cases hir : i < r <;> simp [hri, hir]

private lemma sum_lt_indicator_offdiag {r s : Fin n} (hrs : r ≠ s) (f : Fin n → Fin n → ℂ) :
    (∑ i : Fin n, ∑ j : Fin n,
      if i < j then f i j *
        ((if i = r then (1 : ℂ) else 0) - (if j = r then 1 else 0)) *
        ((if i = s then (1 : ℂ) else 0) - (if j = s then 1 else 0)) else 0) =
      -(if r < s then f r s else f s r) := by
  have hsingle : ∀ a b : Fin n, a < b →
      (∑ i : Fin n, ∑ j : Fin n,
        if i < j then f i j *
          ((if i = a then (1 : ℂ) else 0) - (if j = a then 1 else 0)) *
          ((if i = b then (1 : ℂ) else 0) - (if j = b then 1 else 0)) else 0) = -f a b := by
    intro a b hab
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
    have hrest : ∑ i ∈ Finset.univ.erase a, ∑ j : Fin n, (if i < j then f i j *
        ((if i = a then (1 : ℂ) else 0) - (if j = a then 1 else 0)) *
        ((if i = b then (1 : ℂ) else 0) - (if j = b then 1 else 0)) else 0) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j _ ↦ by
        have hia : i ≠ a := (Finset.mem_erase.mp hi).1
        by_cases hij : i < j
        · by_cases hja : j = a
          · subst hja; simp [hij, hia, (hij.trans hab).ne, hab.ne]
          · simp [hij, hia, hja]
        · simp [hij]
    rw [hrest, add_zero, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b)]
    have hrest2 : ∑ j ∈ Finset.univ.erase b, (if a < j then f a j *
        ((if a = a then (1 : ℂ) else 0) - (if j = a then 1 else 0)) *
        ((if a = b then (1 : ℂ) else 0) - (if j = b then 1 else 0)) else 0) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        by_cases haj : a < j <;> simp [haj, hab.ne, (Finset.mem_erase.mp hj).1]
    rw [hrest2, add_zero]; simp [hab, hab.ne, hab.ne.symm]
  rcases lt_or_gt_of_ne hrs with hlt | hgt
  · simp only [hlt, ↓reduceIte]; exact hsingle r s hlt
  · simp only [hgt.not_gt, ↓reduceIte]
    have h := hsingle s r hgt
    rw [← h]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i < j <;> simp only [hij, ↓reduceIte]; ring

private lemma anRatPotential_secondPartial_raw {k : Fin n → ℂ} {γ : Fin n} {x : Fin n → ℂ}
    (hx : x ∈ anRatDomain γ) (r s : Fin n) :
    secondPartial r s (anRatPotential k) x =
      (∑ i : Fin n, k i * (if i = r then 1 else 0) * (if i = s then 1 else 0) *
          (2 * Complex.log (x i) + 3)) +
        ∑ i : Fin n, ∑ j : Fin n,
          if i < j then
            k i * k j * (2 * Complex.log (x i - x j) + 3) *
              ((if i = r then (1 : ℂ) else 0) - (if j = r then 1 else 0)) *
              ((if i = s then (1 : ℂ) else 0) - (if j = s then 1 else 0))
          else 0 := by
  rw [anRatPotential_eq_linear_sum k,
    secondPartial_add (ContDiffAt.sum fun i _ ↦ coord_term_contDiffAt k hx 2 i)
      (ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦ diff_term_contDiffAt k hx 2 i j),
    secondPartial_sum Finset.univ _ (fun i _ ↦ coord_term_contDiffAt k hx 2 i),
    secondPartial_sum Finset.univ _ (fun i _ ↦ ContDiffAt.sum fun j _ ↦
      diff_term_contDiffAt k hx 2 i j)]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcd : ContDiffAt ℂ 2 sqMulLog (coordLin i x + 0) := by
      simpa [coordLin] using contDiffAt_sqMulLog (anRatDomain_slit_coord hx i)
    rw [secondPartial_const_mul, secondPartial_comp_linear (coordLin i) 0 hcd]
    simp only [coordLin, LinearMap.proj_apply, add_zero, Pi.single_apply,
      (hasDerivAt_sqMulLog_deriv (anRatDomain_slit_coord hx i)).deriv]; ring
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [secondPartial_sum Finset.univ _ (fun j _ ↦ diff_term_contDiffAt k hx 2 i j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte]
      have hcd : ContDiffAt ℂ 2 sqMulLog (diffLin i j x + 0) := by
        simpa [diffLin] using contDiffAt_sqMulLog (anRatDomain_slit_sub hx hij)
      rw [secondPartial_const_mul, secondPartial_comp_linear (diffLin i j) 0 hcd]
      simp only [diffLin, LinearMap.sub_apply, LinearMap.proj_apply, add_zero, Pi.single_apply,
        (hasDerivAt_sqMulLog_deriv (anRatDomain_slit_sub hx hij)).deriv]; ring
    · simp only [hij, ↓reduceIte, secondPartial_const]

/-- Diagonal second partial derivative $\partial_r \partial_r F(x)$ of `anRatPotential k` on
`anRatDomain γ`. -/
theorem anRatPotential_secondPartial_diag {k : Fin n → ℂ} {γ : Fin n} {x : Fin n → ℂ}
    (hx : x ∈ anRatDomain γ) (r : Fin n) :
    secondPartial r r (anRatPotential k) x =
      k r * (2 * Complex.log (x r) + 3) +
        ∑ i : Fin n,
          if r < i then k r * k i * (2 * Complex.log (x r - x i) + 3)
          else if i < r then k i * k r * (2 * Complex.log (x i - x r) + 3)
          else 0 := by
  rw [anRatPotential_secondPartial_raw hx r r, sum_lt_indicator_diag]
  congr 1
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

/-- Off-diagonal second partial derivative $\partial_r \partial_s F(x)$ ($r \ne s$) of
`anRatPotential k` on `anRatDomain γ`. -/
theorem anRatPotential_secondPartial_offdiag {k : Fin n → ℂ} {γ : Fin n} {x : Fin n → ℂ}
    (hx : x ∈ anRatDomain γ) {r s : Fin n} (hrs : r ≠ s) :
    secondPartial r s (anRatPotential k) x =
      -k r * k s *
        (if r < s then 2 * Complex.log (x r - x s) + 3 else 2 * Complex.log (x s - x r) + 3) := by
  rw [anRatPotential_secondPartial_raw hx r s, sum_lt_indicator_offdiag hrs]
  have h1 : (∑ i : Fin n, k i * (if i = r then (1 : ℂ) else 0) *
      (if i = s then (1 : ℂ) else 0) * (2 * Complex.log (x i) + 3)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      by_cases hir : i = r
      · subst hir; simp [hrs]
      · simp [hir]
  rw [h1, zero_add]; by_cases hlt : r < s
  · simp only [hlt, ↓reduceIte]; ring
  · simp only [hlt, ↓reduceIte]; ring

/-- Third partial derivative $\partial_m \partial_r \partial_s F(x)$ of `anRatPotential k` on
`anRatDomain γ`. -/
theorem anRatPotential_thirdPartial_eq {k : Fin n → ℂ} {γ : Fin n} {x : Fin n → ℂ}
    (hx : x ∈ anRatDomain γ) (m r s : Fin n) :
    thirdPartial m r s (anRatPotential k) x =
      (∑ i : Fin n, k i * (if i = m then 1 else 0) * (if i = r then 1 else 0) *
          (if i = s then 1 else 0) * (2 / x i)) +
        ∑ i : Fin n, ∑ j : Fin n,
          if i < j then
            k i * k j *
              ((if i = m then (1 : ℂ) else 0) - (if j = m then 1 else 0)) *
              ((if i = r then (1 : ℂ) else 0) - (if j = r then 1 else 0)) *
              ((if i = s then (1 : ℂ) else 0) - (if j = s then 1 else 0)) *
              (2 / (x i - x j))
          else 0 := by
  rw [anRatPotential_eq_linear_sum k,
    thirdPartial_add (ContDiffAt.sum fun i _ ↦ coord_term_contDiffAt k hx 3 i)
      (ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦ diff_term_contDiffAt k hx 3 i j),
    thirdPartial_sum Finset.univ _ (fun i _ ↦ coord_term_contDiffAt k hx 3 i),
    thirdPartial_sum Finset.univ _ (fun i _ ↦ ContDiffAt.sum fun j _ ↦
      diff_term_contDiffAt k hx 3 i j)]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcd : ContDiffAt ℂ 3 sqMulLog (coordLin i x + 0) := by
      simpa [coordLin] using contDiffAt_sqMulLog (anRatDomain_slit_coord hx i)
    rw [thirdPartial_const_mul, thirdPartial_comp_linear (coordLin i) 0 hcd]
    simp only [coordLin, LinearMap.proj_apply, add_zero, Pi.single_apply,
      iteratedDeriv_three_sqMulLog (anRatDomain_slit_coord hx i)]; ring
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [thirdPartial_sum Finset.univ _ (fun j _ ↦ diff_term_contDiffAt k hx 3 i j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte]
      have hcd : ContDiffAt ℂ 3 sqMulLog (diffLin i j x + 0) := by
        simpa [diffLin] using contDiffAt_sqMulLog (anRatDomain_slit_sub hx hij)
      rw [thirdPartial_const_mul, thirdPartial_comp_linear (diffLin i j) 0 hcd]
      simp only [diffLin, LinearMap.sub_apply, LinearMap.proj_apply, add_zero, Pi.single_apply,
        iteratedDeriv_three_sqMulLog (anRatDomain_slit_sub hx hij)]; ring
    · simp only [hij, ↓reduceIte, thirdPartial_const]

/-- Metric identity (`\eqref{eqn: Vmetric}`): $\eta = \sum_{m=1}^n x^m F_m(x)$ on
`anRatDomain γ`. -/
theorem anRatMetric_eq_sum_mul_thirdDerivMatrix (k : Fin n → ℂ) {γ : Fin n}
    {x : Fin n → ℂ} (hx : x ∈ anRatDomain γ) :
    anRatMetric k = ∑ m : Fin n, x m • thirdDerivMatrix (anRatPotential k) m x := by
  ext r s
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, thirdDerivMatrix_apply,
    anRatPotential_thirdPartial_eq hx]
  simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  have h1 : (∑ m : Fin n, ∑ i : Fin n, x m * (k i * (if i = m then (1 : ℂ) else 0) *
      (if i = r then 1 else 0) * (if i = s then 1 else 0) * (2 / x i))) =
      if r = s then 2 * k r else 0 := by
    rw [Finset.sum_comm]
    have hterm : ∀ i : Fin n, (∑ m : Fin n, x m * (k i * (if i = m then (1 : ℂ) else 0) *
        (if i = r then 1 else 0) * (if i = s then 1 else 0) * (2 / x i))) =
        2 * k i * (if i = r then 1 else 0) * (if i = s then 1 else 0) := fun i ↦ by
      have hi0 := Complex.slitPlane_ne_zero (anRatDomain_slit_coord hx i)
      have hsel : (∑ m : Fin n, if i = m then x m else 0) = x i := by simp
      calc ∑ m : Fin n, x m * (k i * (if i = m then (1 : ℂ) else 0) *
            (if i = r then 1 else 0) * (if i = s then 1 else 0) * (2 / x i))
          = (∑ m : Fin n, if i = m then x m else 0) *
              (k i * (if i = r then 1 else 0) * (if i = s then 1 else 0) * (2 / x i)) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ ↦ ?_
            by_cases him : i = m
            · simp [him]
            · simp [him]
        _ = 2 * k i * (if i = r then 1 else 0) * (if i = s then 1 else 0) := by
            rw [hsel]; field_simp [hi0]
    simp_rw [hterm]
    by_cases hrs : r = s
    · subst hrs; simp [mul_ite]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hrs h).elim]
      exact Finset.sum_eq_zero fun i _ ↦ by
        by_cases hir : i = r <;> simp [hir, hrs]
  have h2 : (∑ m : Fin n, ∑ i : Fin n, ∑ j : Fin n,
      x m * (if i < j then k i * k j *
          ((if i = m then (1 : ℂ) else 0) - (if j = m then 1 else 0)) *
          ((if i = r then (1 : ℂ) else 0) - (if j = r then 1 else 0)) *
          ((if i = s then (1 : ℂ) else 0) - (if j = s then 1 else 0)) *
          (2 / (x i - x j)) else 0)) =
      ∑ i : Fin n, ∑ j : Fin n,
        if i < j then (2 * k i * k j) *
          ((if i = r then (1 : ℂ) else 0) - (if j = r then 1 else 0)) *
          ((if i = s then (1 : ℂ) else 0) - (if j = s then 1 else 0)) else 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte]
      have hij0 := Complex.slitPlane_ne_zero (anRatDomain_slit_sub hx hij)
      have hsum_d : ∀ a : Fin n, (∑ m : Fin n, x m * (if a = m then (1 : ℂ) else 0)) = x a :=
        fun a ↦ by simp [mul_ite]
      have hxm : (∑ m : Fin n, x m * (k i * k j *
          ((if i = m then (1 : ℂ) else 0) - (if j = m then 1 else 0)) *
          ((if i = r then (1 : ℂ) else 0) - (if j = r then 1 else 0)) *
          ((if i = s then (1 : ℂ) else 0) - (if j = s then 1 else 0)) *
          (2 / (x i - x j)))) =
          (x i - x j) * (k i * k j *
            ((if i = r then (1 : ℂ) else 0) - (if j = r then 1 else 0)) *
            ((if i = s then (1 : ℂ) else 0) - (if j = s then 1 else 0)) *
            (2 / (x i - x j))) := by
        calc ∑ m : Fin n, x m * _
            = ∑ m : Fin n, ((x m * (if i = m then 1 else 0) - x m * (if j = m then 1 else 0)) *
                (k i * k j * ((if i = r then (1 : ℂ) else 0) - (if j = r then 1 else 0)) *
                  ((if i = s then (1 : ℂ) else 0) - (if j = s then 1 else 0)) *
                  (2 / (x i - x j)))) := Finset.sum_congr rfl fun m _ ↦ by ring
          _ = (x i - x j) * _ := by
              rw [← Finset.sum_mul, Finset.sum_sub_distrib, hsum_d i, hsum_d j]
      rw [hxm]; field_simp [hij0]
    · simp [hij]
  rw [h1, h2]
  by_cases hrs : r = s
  · subst hrs; rw [sum_lt_indicator_diag]; simp only [anRatMetric_apply, ↓reduceIte]
    have hsum_erase : ∑ i ∈ Finset.univ.erase r, k i = anRatParamSum k - k r := by
      rw [anRatParamSum_def, ← Finset.add_sum_erase Finset.univ k (Finset.mem_univ r)]; ring
    have hdiag : (∑ i : Fin n, if r < i then 2 * k r * k i
        else if i < r then 2 * k i * k r else 0) =
        2 * k r * ∑ i ∈ Finset.univ.erase r, k i := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r), Finset.mul_sum]
      simp only [lt_self_iff_false, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rcases lt_or_gt_of_ne (Finset.mem_erase.mp hi).1 with hlt | hgt
      · simp [hlt, hlt.not_gt]; ring
      · simp [hgt]
    rw [hdiag, hsum_erase]; ring
  · rw [sum_lt_indicator_offdiag hrs]
    simp only [anRatMetric_apply, hrs, ↓reduceIte, zero_add]
    by_cases hlt : r < s
    · simp only [hlt, ↓reduceIte]; ring
    · simp only [hlt, ↓reduceIte]; ring

/-! ### Contravariant Coordinates, Lemma 2.1, Covariant Identity, and Jacobian -/

/-- Contravariant coordinates $\hat{x}^\alpha$ of the Legendre transformation $S_\gamma$
(`\eqref{eqn: hat cont}`). -/
noncomputable def anRatTransform (k : Fin n → ℂ) (γ : Fin n) (x : Fin n → ℂ) : Fin n → ℂ :=
  fun α ↦ if α = γ then
    (k γ + 1) / (anRatParamSum k + 1) * Complex.log (x γ) +
      (1 / (anRatParamSum k + 1)) *
        ∑ i : Fin n, if i = γ then 0 else k i * Complex.log (x γ - x i)
  else
    (k γ / (anRatParamSum k + 1)) * (Complex.log (x γ) - Complex.log (x γ - x α))

/-- Definitional unfolding of `anRatTransform`. -/
theorem anRatTransform_def (k : Fin n → ℂ) (γ : Fin n) (x : Fin n → ℂ) (α : Fin n) :
    anRatTransform k γ x α =
      if α = γ then
        (k γ + 1) / (anRatParamSum k + 1) * Complex.log (x γ) +
          (1 / (anRatParamSum k + 1)) *
            ∑ i : Fin n, if i = γ then 0 else k i * Complex.log (x γ - x i)
      else
        (k γ / (anRatParamSum k + 1)) * (Complex.log (x γ) - Complex.log (x γ - x α)) := by
  rfl

/-- Evaluation of `anRatTransform` at the Legendre direction $\gamma$. -/
@[simp, grind =]
theorem anRatTransform_apply_gamma (k : Fin n → ℂ) (γ : Fin n) (x : Fin n → ℂ) :
    anRatTransform k γ x γ =
      (k γ + 1) / (anRatParamSum k + 1) * Complex.log (x γ) +
        (1 / (anRatParamSum k + 1)) *
          ∑ i : Fin n, if i = γ then 0 else k i * Complex.log (x γ - x i) := by
  simp [anRatTransform_def]

/-- Evaluation of `anRatTransform` away from the Legendre direction $\gamma$. -/
theorem anRatTransform_apply_ne (k : Fin n → ℂ) {γ α : Fin n} (hα : α ≠ γ) (x : Fin n → ℂ) :
    anRatTransform k γ x α =
      (k γ / (anRatParamSum k + 1)) * (Complex.log (x γ) - Complex.log (x γ - x α)) := by
  simp [anRatTransform_def, hα]

/-- Coordinate inversion on `anRatDomain γ`:
$x^\alpha = (1 - \exp(-\frac{K+1}{k_\gamma}\hat{x}^\alpha)) x^\gamma$ for $\alpha \ne \gamma$. -/
theorem anRat_coord_inv {k : Fin n → ℂ} (hk : ∀ i, k i ≠ 0)
    (hK : anRatParamSum k + 1 ≠ 0) {γ : Fin n} {x : Fin n → ℂ} (hx : x ∈ anRatDomain γ)
    {α : Fin n} (hα : α ≠ γ) :
    x α = (1 - Complex.exp (-((anRatParamSum k + 1) / k γ) *
      anRatTransform k γ x α)) * x γ := by
  have hg0 := Complex.slitPlane_ne_zero (anRatDomain_slit_coord hx γ)
  have hga0 := Complex.slitPlane_ne_zero (anRatDomain_slit_gamma_sub hx hα)
  have hexp : -((anRatParamSum k + 1) / k γ) * anRatTransform k γ x α =
      Complex.log (x γ - x α) - Complex.log (x γ) := by
    rw [anRatTransform_apply_ne k hα]; field_simp [hk γ, hK]; ring
  rw [hexp, Complex.exp_sub, Complex.exp_log hga0, Complex.exp_log hg0]
  field_simp [hg0]; ring

/-- Logarithmic formula for the distinguished coordinate:
$\log(x^\gamma) = \sum_{i=1}^n \frac{k_i}{k_\gamma} \hat{x}^i$. -/
theorem anRat_log_coord_gamma {k : Fin n → ℂ} (hk : ∀ i, k i ≠ 0)
    (hK : anRatParamSum k + 1 ≠ 0) (γ : Fin n) (x : Fin n → ℂ) :
    Complex.log (x γ) = ∑ i : Fin n, (k i / k γ) * anRatTransform k γ x i := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ γ),
    div_self (hk γ), one_mul, anRatTransform_apply_gamma]
  have htail : (∑ i ∈ Finset.univ.erase γ, (k i / k γ) * anRatTransform k γ x i) =
      ((∑ i ∈ Finset.univ.erase γ, k i) / (anRatParamSum k + 1)) * Complex.log (x γ) -
        (1 / (anRatParamSum k + 1)) *
          ∑ i ∈ Finset.univ.erase γ, k i * Complex.log (x γ - x i) := by
    have hsplit : ∀ i ∈ Finset.univ.erase γ,
        (k i / k γ) * anRatTransform k γ x i =
          k i * (Complex.log (x γ) * (anRatParamSum k + 1)⁻¹) -
            (1 / (anRatParamSum k + 1)) * (k i * Complex.log (x γ - x i)) := fun i hi ↦ by
      rw [anRatTransform_apply_ne k (Finset.mem_erase.mp hi).1]; field_simp [hk γ, hK]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, div_eq_mul_inv]; ring
  have hsum_log : (∑ i : Fin n, if i = γ then 0 else k i * Complex.log (x γ - x i)) =
      ∑ i ∈ Finset.univ.erase γ, k i * Complex.log (x γ - x i) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ γ)]
    simp only [↓reduceIte, zero_add]
    exact Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1]
  have hsum_k : ∑ i ∈ Finset.univ.erase γ, k i = anRatParamSum k - k γ := by
    rw [anRatParamSum_def, ← Finset.add_sum_erase Finset.univ k (Finset.mem_univ γ)]; ring
  rw [htail, hsum_log, hsum_k]; field_simp [hK]; ring

/-- Constant Hessian shift matrix appearing between `anRatLegendrePotential` (and covariant
coordinates) and `anRatPotential` on `anRatDomain γ`. -/
noncomputable def anRatHessianShift (k : Fin n → ℂ) (γ α β : Fin n) : ℂ :=
  if α = γ then
    if β = γ then
      -3 * k γ * (anRatParamSum k - k γ + 1) -
        2 * Real.pi * Complex.I * k γ * ∑ i : Fin n, if i < γ then k i else 0
    else
      3 * k β * k γ + (if β < γ then 2 * Real.pi * Complex.I * k β * k γ else 0)
  else if β = γ then
    3 * k α * k γ + (if α < γ then 2 * Real.pi * Complex.I * k α * k γ else 0)
  else if α = β then
    -3 * k α * (anRatParamSum k - k α + 1) -
      (if α < γ then 2 * Real.pi * Complex.I * k α * k γ else 0)
  else
    3 * k α * k β

/-- Definitional unfolding of `anRatHessianShift`. -/
theorem anRatHessianShift_def (k : Fin n → ℂ) (γ α β : Fin n) :
    anRatHessianShift k γ α β =
      if α = γ then
        if β = γ then
          -3 * k γ * (anRatParamSum k - k γ + 1) -
            2 * Real.pi * Complex.I * k γ * ∑ i : Fin n, if i < γ then k i else 0
        else
          3 * k β * k γ + (if β < γ then 2 * Real.pi * Complex.I * k β * k γ else 0)
      else if β = γ then
        3 * k α * k γ + (if α < γ then 2 * Real.pi * Complex.I * k α * k γ else 0)
      else if α = β then
        -3 * k α * (anRatParamSum k - k α + 1) -
          (if α < γ then 2 * Real.pi * Complex.I * k α * k γ else 0)
      else
        3 * k α * k β := by
  rfl

/-- Covariant coordinate formula (`\eqref{eqn: An rat hat cov}`): raising/lowering
`anRatTransform` by `anRatMetric` yields the shifted logarithmic expressions. -/
theorem anRatMetric_mulVec_anRatTransform_eq_cov {k : Fin n → ℂ} (hk : ∀ i, k i ≠ 0)
    (hK : anRatParamSum k + 1 ≠ 0) (γ : Fin n) (x : Fin n → ℂ) (α : Fin n) :
    (anRatMetric k *ᵥ anRatTransform k γ x) α =
      if α = γ then
        2 * k γ * Complex.log (x γ) +
          2 * k γ * ∑ i : Fin n, if i = γ then 0 else k i * Complex.log (x γ - x i)
      else
        -2 * k γ * k α * Complex.log (x γ - x α) := by
  let v : Fin n → ℂ := fun β ↦
    if β = γ then
      2 * k γ * Complex.log (x γ) +
        2 * k γ * ∑ i : Fin n, if i = γ then 0 else k i * Complex.log (x γ - x i)
    else
      -2 * k γ * k β * Complex.log (x γ - x β)
  have hlog_sum : (∑ i : Fin n, if i = γ then 0 else k i * Complex.log (x γ - x i)) =
      ∑ i ∈ Finset.univ.erase γ, k i * Complex.log (x γ - x i) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ γ)]
    simp only [↓reduceIte, zero_add]
    exact Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1]
  have hinv : anRatTransform k γ x = anRatInvMetric k *ᵥ v := by
    ext a; rw [Matrix.mulVec, dotProduct]
    by_cases hag : a = γ
    · subst hag
      rw [anRatTransform_apply_gamma, hlog_sum, ← Finset.add_sum_erase Finset.univ
        (fun j ↦ anRatInvMetric k a j * v j) (Finset.mem_univ a)]
      have hrest : ∑ j ∈ Finset.univ.erase a, anRatInvMetric k a j * v j =
          -(k a / (anRatParamSum k + 1)) *
            ∑ j ∈ Finset.univ.erase a, k j * Complex.log (x a - x j) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hja : j ≠ a := (Finset.mem_erase.mp hj).1
        simp only [anRatInvMetric_apply, Ne.symm hja, hja, ↓reduceIte, v]; field_simp [hK]
      rw [hrest]; simp only [anRatInvMetric_apply, ↓reduceIte, v, hlog_sum]
      field_simp [hk a, hK]; ring
    · rw [anRatTransform_apply_ne k hag, ← Finset.add_sum_erase Finset.univ
        (fun j ↦ anRatInvMetric k a j * v j) (Finset.mem_univ γ)]
      have hamem : a ∈ Finset.univ.erase γ := Finset.mem_erase.mpr ⟨hag, Finset.mem_univ a⟩
      rw [← Finset.add_sum_erase (Finset.univ.erase γ)
        (fun j ↦ anRatInvMetric k a j * v j) hamem]
      have hrest : ∑ j ∈ (Finset.univ.erase γ).erase a, anRatInvMetric k a j * v j =
          -(k γ / (anRatParamSum k + 1)) *
            ∑ j ∈ (Finset.univ.erase γ).erase a, k j * Complex.log (x γ - x j) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hja : j ≠ a := (Finset.mem_erase.mp hj).1
        have hjg : j ≠ γ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        simp only [anRatInvMetric_apply, Ne.symm hja, hjg, ↓reduceIte, v]; field_simp [hK]
      have hlog_split : (∑ i : Fin n, if i = γ then 0 else k i * Complex.log (x γ - x i)) =
          k a * Complex.log (x γ - x a) +
            ∑ j ∈ (Finset.univ.erase γ).erase a, k j * Complex.log (x γ - x j) := by
        rw [hlog_sum, ← Finset.add_sum_erase (Finset.univ.erase γ) _ hamem]
      rw [hrest]; simp only [anRatInvMetric_apply, hag, ↓reduceIte, v, hlog_split]
      field_simp [hk a, hK]; ring
  rw [hinv, Matrix.mulVec_mulVec, anRatMetric_mul_anRatInvMetric hk hK, Matrix.one_mulVec]

/-- Covariant coordinate relation with the second partial derivative of `anRatPotential k`:
$(\eta *ᵥ \hat{x})_\alpha = \partial_\alpha \partial_\gamma F(x) + \text{shift}_{\alpha\gamma}$.
-/
theorem anRatMetric_mulVec_anRatTransform {k : Fin n → ℂ} (hk : ∀ i, k i ≠ 0)
    (hK : anRatParamSum k + 1 ≠ 0) {γ : Fin n} {x : Fin n → ℂ} (hx : x ∈ anRatDomain γ)
    (α : Fin n) :
    (anRatMetric k *ᵥ anRatTransform k γ x) α =
      secondPartial α γ (anRatPotential k) x + anRatHessianShift k γ α γ := by
  rw [anRatMetric_mulVec_anRatTransform_eq_cov hk hK]
  by_cases hαγ : α = γ
  · subst hαγ; rw [anRatPotential_secondPartial_diag hx α, anRatHessianShift_def]
    simp only [↓reduceIte]
    have hsum1 : (∑ i : Fin n, if i = α then 0 else k i * Complex.log (x α - x i)) =
        ∑ i : Fin n, if α < i then k i * Complex.log (x α - x i)
          else if i < α then k i * Complex.log (x α - x i) else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by
        by_cases hia : i = α
        · subst hia; simp
        · rcases lt_or_gt_of_ne hia with h1 | h2
          · simp [hia, h1, h1.not_gt]
          · simp [hia, h2]
    have hsum2 : (∑ i : Fin n,
        if α < i then k α * k i * (2 * Complex.log (x α - x i) + 3)
        else if i < α then k i * k α * (2 * Complex.log (x i - x α) + 3) else 0) =
        2 * k α * (∑ i : Fin n, if α < i then k i * Complex.log (x α - x i)
          else if i < α then k i * Complex.log (x α - x i) else 0) +
          3 * k α * (anRatParamSum k - k α) +
          2 * Real.pi * Complex.I * k α * ∑ i : Fin n, if i < α then k i else 0 := by
      have hterm : ∀ i : Fin n,
          (if α < i then k α * k i * (2 * Complex.log (x α - x i) + 3)
            else if i < α then k i * k α * (2 * Complex.log (x i - x α) + 3) else 0) =
          2 * k α * (if α < i then k i * Complex.log (x α - x i)
            else if i < α then k i * Complex.log (x α - x i) else 0) +
            3 * k α * (if i = α then 0 else k i) +
            2 * Real.pi * Complex.I * k α * (if i < α then k i else 0) := fun i ↦ by
        by_cases hia : i = α
        · subst hia; simp
        · rcases lt_or_gt_of_ne hia with h1 | h2
          · simp only [h1.not_gt, h1, hia, ↓reduceIte, anRatDomain_log_sub_gamma hx hia]; ring
          · simp only [h2, h2.not_gt, hia, ↓reduceIte]; ring
      have hsum_k : (∑ i : Fin n, if i = α then 0 else k i) = anRatParamSum k - k α := by
        rw [anRatParamSum_def, ← Finset.add_sum_erase Finset.univ k (Finset.mem_univ α),
          ← Finset.add_sum_erase Finset.univ (fun i ↦ if i = α then 0 else k i)
            (Finset.mem_univ α)]
        simp only [↓reduceIte, zero_add]
        have heq : ∑ i ∈ Finset.univ.erase α, (if i = α then (0 : ℂ) else k i) =
            ∑ i ∈ Finset.univ.erase α, k i :=
          Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1]
        rw [heq]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_k]
    rw [hsum1, hsum2]; ring
  · rw [anRatPotential_secondPartial_offdiag hx hαγ, anRatHessianShift_def]
    simp only [hαγ, ↓reduceIte]
    rcases lt_or_gt_of_ne hαγ with h1 | h2
    · simp only [h1, ↓reduceIte, anRatDomain_log_sub_gamma hx hαγ]; ring
    · simp only [h2.not_gt, ↓reduceIte]; ring

/-- Explicit Fréchet derivative linear map of `anRatTransform k γ` at `x`. -/
noncomputable def anRatTransformFDeriv (k : Fin n → ℂ) (γ : Fin n) (x : Fin n → ℂ) :
    (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) :=
  let p : Fin n → (Fin n → ℂ) →L[ℂ] ℂ := fun i ↦ ContinuousLinearMap.proj i
  ContinuousLinearMap.pi fun α ↦
    if α = γ then
      ((k γ + 1) / (anRatParamSum k + 1) / x γ) • p γ +
        (1 / (anRatParamSum k + 1)) •
          ∑ i : Fin n, if i = γ then 0 else (k i / (x γ - x i)) • (p γ - p i)
    else
      (k γ / (anRatParamSum k + 1)) •
        ((1 / x γ) • p γ - (1 / (x γ - x α)) • (p γ - p α))

/-- Fréchet differentiability of `anRatTransform k γ` on `anRatDomain γ`. -/
theorem hasFDerivAt_anRatTransform (k : Fin n → ℂ) {γ : Fin n} {x : Fin n → ℂ}
    (hx : x ∈ anRatDomain γ) :
    HasFDerivAt (anRatTransform k γ) (anRatTransformFDeriv k γ x) x := by
  let p : Fin n → (Fin n → ℂ) →L[ℂ] ℂ := fun i ↦ ContinuousLinearMap.proj i
  have hlog_g : HasFDerivAt (fun y : Fin n → ℂ ↦ Complex.log (y γ)) ((1 / x γ) • p γ) x := by
    have h := ((Complex.hasStrictDerivAt_log (anRatDomain_slit_coord hx γ)).hasDerivAt
      |>.comp_hasFDerivAt x ((p γ).hasFDerivAt (x := x)))
    exact (h.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ rfl)).congr_fderiv
      (by ext v; simp [p])
  have hlog_sub : ∀ {i : Fin n}, i ≠ γ →
      HasFDerivAt (fun y : Fin n → ℂ ↦ Complex.log (y γ - y i))
        ((1 / (x γ - x i)) • (p γ - p i)) x := fun {i} hi ↦ by
    have h := ((Complex.hasStrictDerivAt_log (anRatDomain_slit_gamma_sub hx hi)).hasDerivAt
      |>.comp_hasFDerivAt x (((p γ).hasFDerivAt (x := x)).sub ((p i).hasFDerivAt (x := x))))
    exact (h.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ rfl)).congr_fderiv
      (by ext v; simp [p])
  rw [anRatTransformFDeriv, hasFDerivAt_pi]; intro α
  by_cases hαγ : α = γ
  · subst hαγ; simp only [↓reduceIte]
    have hsum : HasFDerivAt
        (fun y : Fin n → ℂ ↦ ∑ i : Fin n, if i = α then 0 else k i * Complex.log (y α - y i))
        (∑ i : Fin n, if i = α then 0 else (k i / (x α - x i)) • (p α - p i)) x := by
      refine HasFDerivAt.fun_sum fun i _ ↦ ?_
      by_cases hiα : i = α
      · simp only [hiα, ↓reduceIte]; exact hasFDerivAt_const 0 x
      · simp only [hiα, ↓reduceIte]
        exact ((hlog_sub hiα).const_mul (k i)).congr_fderiv
          (by ext v; simp [p, div_eq_mul_inv]; ring)
    have htot := (hlog_g.const_mul ((k α + 1) / (anRatParamSum k + 1))).add
      (hsum.const_mul (1 / (anRatParamSum k + 1)))
    refine (htot.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_fderiv ?_
    · simp [anRatTransform_apply_gamma]
    · ext v; simp [p, div_eq_mul_inv]; ring
  · simp only [hαγ, ↓reduceIte]
    have htot := (hlog_g.sub (hlog_sub hαγ)).const_mul (k γ / (anRatParamSum k + 1))
    refine (htot.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_fderiv ?_
    · simp [anRatTransform_apply_ne k hαγ]
    · ext v; simp [p]

/-- `anRatTransform k γ` is differentiable on `anRatDomain γ`. -/
theorem differentiableOn_anRatTransform (k : Fin n → ℂ) (γ : Fin n) :
    DifferentiableOn ℂ (anRatTransform k γ) (anRatDomain γ) := fun _ hx ↦
  (hasFDerivAt_anRatTransform k hx).differentiableAt.differentiableWithinAt

/-- Non-degeneracy of the Jacobian determinant of `anRatTransform k γ` on `anRatDomain γ`. -/
theorem isUnit_fderiv_anRatTransform_det {k : Fin n → ℂ} (hk : ∀ i, k i ≠ 0)
    (hK : anRatParamSum k + 1 ≠ 0) {γ : Fin n} {x : Fin n → ℂ} (hx : x ∈ anRatDomain γ) :
    IsUnit (LinearMap.toMatrix' (fderiv ℂ (anRatTransform k γ) x).toLinearMap).det := by
  rw [isUnit_iff_ne_zero]; by_contra h0
  rw [← Matrix.exists_mulVec_eq_zero_iff] at h0; rcases h0 with ⟨v, hv0, hv⟩
  rw [LinearMap.toMatrix'_mulVec, ContinuousLinearMap.coe_coe,
    (hasFDerivAt_anRatTransform k hx).fderiv] at hv
  have hcoord : ∀ α : Fin n, anRatTransformFDeriv k γ x v α = 0 := fun α ↦ congrFun hv α
  have hv_gamma_div : v γ / x γ = ∑ i : Fin n, (k i / k γ) * anRatTransformFDeriv k γ x v i := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ γ), div_self (hk γ), one_mul]
    have hrest : (∑ i ∈ Finset.univ.erase γ, (k i / k γ) * anRatTransformFDeriv k γ x v i) =
        ((∑ i ∈ Finset.univ.erase γ, k i) / (anRatParamSum k + 1)) * (v γ / x γ) -
          (1 / (anRatParamSum k + 1)) *
            ∑ i ∈ Finset.univ.erase γ, k i * ((v γ - v i) / (x γ - x i)) := by
      have hsplit : ∀ i ∈ Finset.univ.erase γ,
          (k i / k γ) * anRatTransformFDeriv k γ x v i =
            k i * ((v γ / x γ) * (anRatParamSum k + 1)⁻¹) -
              (1 / (anRatParamSum k + 1)) * (k i * ((v γ - v i) / (x γ - x i))) := fun i hi ↦ by
        have hiγ : i ≠ γ := (Finset.mem_erase.mp hi).1
        simp only [anRatTransformFDeriv, ContinuousLinearMap.pi_apply, hiγ, ↓reduceIte,
          smul_apply, sub_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
        field_simp [hk γ, hK]
      rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum, div_eq_mul_inv]; ring
    have hsum_k : ∑ i ∈ Finset.univ.erase γ, k i = anRatParamSum k - k γ := by
      rw [anRatParamSum_def, ← Finset.add_sum_erase Finset.univ k (Finset.mem_univ γ)]; ring
    have hgamma_val : anRatTransformFDeriv k γ x v γ =
        (k γ + 1) / (anRatParamSum k + 1) * (v γ / x γ) +
          (1 / (anRatParamSum k + 1)) *
            ∑ i ∈ Finset.univ.erase γ, k i * ((v γ - v i) / (x γ - x i)) := by
      simp only [anRatTransformFDeriv, ContinuousLinearMap.pi_apply, ↓reduceIte,
        add_apply, smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ γ)]
      simp only [↓reduceIte, zero_apply, zero_add]
      congr 1
      · ring
      · congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp only [(Finset.mem_erase.mp hi).1, ↓reduceIte, smul_apply, sub_apply,
          ContinuousLinearMap.proj_apply, smul_eq_mul]
        ring
    rw [hgamma_val, hrest, hsum_k]; field_simp [hK]; ring
  have hv_gamma : v γ = 0 := by
    have hz : v γ / x γ = 0 := by
      rw [hv_gamma_div]; exact Finset.sum_eq_zero fun i _ ↦ by rw [hcoord i, mul_zero]
    exact (div_eq_zero_iff.mp hz).resolve_right
      (Complex.slitPlane_ne_zero (anRatDomain_slit_coord hx γ))
  have hv_all : v = 0 := by
    ext α
    by_cases hαγ : α = γ
    · subst hαγ; exact hv_gamma
    · have h0 := hcoord α
      simp only [anRatTransformFDeriv, ContinuousLinearMap.pi_apply, hαγ, ↓reduceIte,
        smul_apply, sub_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
        hv_gamma, zero_sub] at h0
      have hk0 : k γ / (anRatParamSum k + 1) ≠ 0 := div_ne_zero (hk γ) hK
      have hx0 : x γ - x α ≠ 0 :=
        Complex.slitPlane_ne_zero (anRatDomain_slit_gamma_sub hx hαγ)
      have hdiv : 1 / x γ * 0 - 1 / (x γ - x α) * -v α = 0 :=
        (mul_eq_zero.mp h0).resolve_left hk0
      have hv_div : v α / (x γ - x α) = 0 := by linear_combination hdiv
      exact (div_eq_zero_iff.mp hv_div).resolve_right hx0
  exact hv0 hv_all

end TypeARationalCoords

end Papers.arxiv_2407_20349
