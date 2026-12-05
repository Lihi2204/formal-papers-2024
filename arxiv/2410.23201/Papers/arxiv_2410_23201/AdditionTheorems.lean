module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Monteverdi, Elizabeth
   Winstanley, "Some addition theorems for spin-weighted spherical harmonics", arXiv:2410.23201
   (v1), https://arxiv.org/abs/2410.23201v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_23201.RaisingLowering
public import Papers.arxiv_2410_23201.WignerAddition

/-!
# Further Addition Theorems for Spin-Weighted Spherical Harmonics

Formalizes the generalized addition theorems for spin-weighted spherical harmonics (`swsh`,
${}_s Y_\ell^m(\theta, \phi)$) involving $\partial_\theta$ derivatives and azimuthal $m$-weights
(Proposition 9, eqs. `(4.1a)`–`(4.1e)` of `arXiv:2410.23201v1`), under standard Lean axioms.

## Main declarations

* Proposition 9:
  - `Papers.arxiv_2410_23201.swsh_addition_deriv_theta`,
  - `Papers.arxiv_2410_23201.swsh_addition_mul_m`,
  - `Papers.arxiv_2410_23201.swsh_addition_deriv_theta_both`,
  - `Papers.arxiv_2410_23201.swsh_addition_mul_m_sq`,
  - `Papers.arxiv_2410_23201.swsh_addition_mul_m_deriv_theta`.

## Source correspondence

* `swsh.tex` (`arXiv:2410.23201v1`, Sections IV–V):
  - `\label{results}` (Proposition 9, `\label{eq:addition1}`–`\label{eq:addition5}`,
    eqs. `(4.1a)`–`(4.1e)`): proved directly via the global ladder identities
    `deriv_theta_swsh_eq_ladder` and `mul_swsh_eq_ladder` and the addition theorem
    `swsh_addition_theorem`.

## Formalization Notes

* Because `swsh_addition_theorem` carries the phase `(-1)^{s'}` rather than `(-1)^s`, shifting
  $s \mapsto s \pm 1$ leaves `(-1)^{s'}` unchanged whereas shifting $s' \mapsto s' \pm 1$ negates
  `(-1)^{s'}` (and in eq. `(4.1e)`, multiplying $-\frac{\mathrm{i}}{2}$ by the conjugated
  $m$-ladder identity gives $-\frac{1}{4}$ before shifting $s' \mapsto s' \pm 1$):
  - `swsh_addition_deriv_theta` (eq. `(4.1a)`) has `(-1)^{s'}` on the left and `-(1/2)` on the
    right (`erratum_eq_addition1_counterexample` in `Errata.lean`);
  - `swsh_addition_mul_m` (eq. `(4.1b)`) has `(-1)^{s'}` on the left and `+(1/2)` with
    `-2 s ... cos θ` (`erratum_eq_addition2_counterexample` in `Errata.lean`);
  - `swsh_addition_deriv_theta_both` (eq. `(4.1c)`) has `(-1)^{s'}` on the left and the printed
    `-(1/4)` right-hand side (`erratum_eq_addition3_counterexample` in `Errata.lean`);
  - `swsh_addition_mul_m_sq` (eq. `(4.1d)`) has `(-1)^{s'}` on the left and `+(s'/2) sin θ cos θ'`,
    `-(s/2) cos θ sin θ'` inside `-C_ℓ {...}` (`erratum_eq_addition4_counterexample` in
    `Errata.lean`);
  - `swsh_addition_mul_m_deriv_theta` (eq. `(4.1e)`) has `(-1)^{s'}` on the left and
    `+(1/4) C_ℓ ([+-+-] sin θ' + 2 s' [+-] cos θ')` (`erratum_eq_addition5_counterexample` in
    `Errata.lean`).
-/

noncomputable section

open scoped Real

namespace Papers.arxiv_2410_23201

public section

-- ## Private algebraic and ladder helpers

private lemma raise_rad_nonneg {ℓ s : SpinHalfInt} (hs : SpinHalfInt.Admissible ℓ s) :
    0 ≤ ((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1) := by
  have h := abs_le.mp hs.le_ofReal
  exact mul_nonneg (by linarith) (by linarith)

private lemma lower_rad_nonneg {ℓ s : SpinHalfInt} (hs : SpinHalfInt.Admissible ℓ s) :
    0 ≤ ((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1) := by
  have h := abs_le.mp hs.le_ofReal
  exact mul_nonneg (by linarith) (by linarith)

private lemma raise_zero_or_adm {ℓ s : SpinHalfInt} (hs : SpinHalfInt.Admissible ℓ s) :
    (Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1)) : ℂ) = 0 ∨
      SpinHalfInt.Admissible ℓ (s + 1) := by
  by_cases hsl : s < ℓ
  · exact Or.inr (hs.add_one_of_lt hsl)
  · left
    have hle : s ≤ ℓ := (SpinHalfInt.abs_le_iff.mp hs.abs_le).2
    have hseq : s = ℓ := le_antisymm hle (not_lt.mp hsl)
    subst hseq
    simp

private lemma lower_zero_or_adm {ℓ s : SpinHalfInt} (hs : SpinHalfInt.Admissible ℓ s) :
    (Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1)) : ℂ) = 0 ∨
      SpinHalfInt.Admissible ℓ (s - 1) := by
  by_cases hsl : -ℓ < s
  · exact Or.inr (hs.sub_one_of_neg_lt hsl)
  · left
    have hle : -ℓ ≤ s := (SpinHalfInt.abs_le_iff.mp hs.abs_le).1
    have hseq : s = -ℓ := le_antisymm (not_lt.mp hsl) hle
    subst hseq
    simp

private lemma prod_zero_or_adm {ℓ u v : SpinHalfInt} {a b : ℂ}
    (ha : a = 0 ∨ SpinHalfInt.Admissible ℓ u) (hb : b = 0 ∨ SpinHalfInt.Admissible ℓ v) :
    a * b = 0 ∨ (SpinHalfInt.Admissible ℓ u ∧ SpinHalfInt.Admissible ℓ v) := by
  rcases ha with rfl | hau
  · exact Or.inl (zero_mul b)
  · rcases hb with rfl | hbv
    · exact Or.inl (mul_zero a)
    · exact Or.inr ⟨hau, hbv⟩

private lemma pair_zero_or_adm {ℓ u v : SpinHalfInt} {a : ℂ}
    (ha : a = 0 ∨ SpinHalfInt.Admissible ℓ u) (hv : SpinHalfInt.Admissible ℓ v) :
    a = 0 ∨ (SpinHalfInt.Admissible ℓ u ∧ SpinHalfInt.Admissible ℓ v) := by
  rcases ha with rfl | hau
  · exact Or.inl rfl
  · exact Or.inr ⟨hau, hv⟩

private lemma pair_adm_zero_or {ℓ u v : SpinHalfInt} {b : ℂ}
    (hu : SpinHalfInt.Admissible ℓ u) (hb : b = 0 ∨ SpinHalfInt.Admissible ℓ v) :
    b = 0 ∨ (SpinHalfInt.Admissible ℓ u ∧ SpinHalfInt.Admissible ℓ v) := by
  rcases hb with rfl | hbv
  · exact Or.inl rfl
  · exact Or.inr ⟨hu, hbv⟩

private lemma sqrt_raise_mul_raise {ℓ s s' : SpinHalfInt} (hs : SpinHalfInt.Admissible ℓ s) :
    (Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1)) : ℂ) *
        (Real.sqrt (((ℓ : ℝ) - (s' : ℝ)) * ((ℓ : ℝ) + (s' : ℝ) + 1)) : ℂ) =
      (Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1) *
        ((ℓ : ℝ) - (s' : ℝ)) * ((ℓ : ℝ) + (s' : ℝ) + 1)) : ℂ) := by
  rw [← Complex.ofReal_mul, ← Real.sqrt_mul (raise_rad_nonneg hs)]
  congr 2
  ring

private lemma sqrt_raise_mul_lower {ℓ s s' : SpinHalfInt} (hs : SpinHalfInt.Admissible ℓ s) :
    (Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1)) : ℂ) *
        (Real.sqrt (((ℓ : ℝ) + (s' : ℝ)) * ((ℓ : ℝ) - (s' : ℝ) + 1)) : ℂ) =
      (Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1) *
        ((ℓ : ℝ) + (s' : ℝ)) * ((ℓ : ℝ) - (s' : ℝ) + 1)) : ℂ) := by
  rw [← Complex.ofReal_mul, ← Real.sqrt_mul (raise_rad_nonneg hs)]
  congr 2
  ring

private lemma sqrt_lower_mul_raise {ℓ s s' : SpinHalfInt} (hs : SpinHalfInt.Admissible ℓ s) :
    (Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1)) : ℂ) *
        (Real.sqrt (((ℓ : ℝ) - (s' : ℝ)) * ((ℓ : ℝ) + (s' : ℝ) + 1)) : ℂ) =
      (Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1) *
        ((ℓ : ℝ) - (s' : ℝ)) * ((ℓ : ℝ) + (s' : ℝ) + 1)) : ℂ) := by
  rw [← Complex.ofReal_mul, ← Real.sqrt_mul (lower_rad_nonneg hs)]
  congr 2
  ring

private lemma sqrt_lower_mul_lower {ℓ s s' : SpinHalfInt} (hs : SpinHalfInt.Admissible ℓ s) :
    (Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1)) : ℂ) *
        (Real.sqrt (((ℓ : ℝ) + (s' : ℝ)) * ((ℓ : ℝ) - (s' : ℝ) + 1)) : ℂ) =
      (Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1) *
        ((ℓ : ℝ) + (s' : ℝ)) * ((ℓ : ℝ) - (s' : ℝ) + 1)) : ℂ) := by
  rw [← Complex.ofReal_mul, ← Real.sqrt_mul (lower_rad_nonneg hs)]
  congr 2
  ring

private lemma mul_negOnePow_addition {ℓ u v : SpinHalfInt} {c : ℂ}
    (hc : c = 0 ∨ (SpinHalfInt.Admissible ℓ u ∧ SpinHalfInt.Admissible ℓ v))
    (θ φ θ' φ' : ℝ) :
    let (α, β, γ) := eulerAngles θ φ θ' φ'
    c * (negOnePow v *
        ∑ m ∈ azimRange ℓ, swsh u ℓ m θ φ * star (swsh v ℓ m θ' φ')) =
      c * ((Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
        Complex.exp (-Complex.I * (u : ℝ) * α) * swsh u ℓ (-v) β γ) := by
  rcases hc with rfl | ⟨hu, hv⟩
  · simp
  · exact congrArg (c * ·) (swsh_addition_theorem hu hv θ φ θ' φ')

private lemma deriv_star_swsh_theta_eq_ladder {s' ℓ m : SpinHalfInt}
    (hs' : SpinHalfInt.Admissible ℓ s') (hm : SpinHalfInt.Admissible ℓ m) (θ' φ' : ℝ) :
    deriv (fun t' ↦ star (swsh s' ℓ m t' φ')) θ' =
      -(1 / 2 : ℂ) *
        ((Real.sqrt (((ℓ : ℝ) - (s' : ℝ)) * ((ℓ : ℝ) + (s' : ℝ) + 1)) : ℂ) *
            star (swsh (s' + 1) ℓ m θ' φ') -
          (Real.sqrt (((ℓ : ℝ) + (s' : ℝ)) * ((ℓ : ℝ) - (s' : ℝ) + 1)) : ℂ) *
            star (swsh (s' - 1) ℓ m θ' φ')) := by
  rw [deriv_star_swsh_theta, deriv_theta_swsh_eq_ladder hs' hm]
  simp only [Complex.star_def, map_neg, map_mul, map_sub, map_div₀, map_one, map_ofNat,
    Complex.conj_ofReal]

private lemma mul_star_swsh_eq_ladder {s' ℓ m : SpinHalfInt}
    (hs' : SpinHalfInt.Admissible ℓ s') (hm : SpinHalfInt.Admissible ℓ m) (θ' φ' : ℝ) :
    (m : ℂ) * star (swsh s' ℓ m θ' φ') =
      (1 / 2 : ℂ) * (Real.sin θ' : ℂ) *
          ((Real.sqrt (((ℓ : ℝ) - (s' : ℝ)) * ((ℓ : ℝ) + (s' : ℝ) + 1)) : ℂ) *
              star (swsh (s' + 1) ℓ m θ' φ') +
            (Real.sqrt (((ℓ : ℝ) + (s' : ℝ)) * ((ℓ : ℝ) - (s' : ℝ) + 1)) : ℂ) *
              star (swsh (s' - 1) ℓ m θ' φ')) -
        (s' : ℂ) * (Real.cos θ' : ℂ) * star (swsh s' ℓ m θ' φ') := by
  have h := congrArg star (mul_swsh_eq_ladder hs' hm θ' φ')
  simp only [Complex.star_def, map_sub, map_mul, map_add, map_div₀, map_one, map_ofNat,
    Complex.conj_ofReal] at h
  exact h

private lemma neg_sub_one_eq_neg_add (s' : SpinHalfInt) : -s' - 1 = -(s' + 1) := by
  ext; simp; ring

private lemma neg_add_one_eq_neg_sub (s' : SpinHalfInt) : -s' + 1 = -(s' - 1) := by
  ext; simp; ring

-- ## Proposition 9: Addition theorems with polar derivatives and m-weights

/-- Two-point addition theorem for spin-weighted spherical harmonics with a polar derivative
$\partial_\theta$ acting on the first factor ${}_s Y_\ell^m(\theta, \phi)$, expressed in terms of
the relative $\mathrm{SU}(2)$ Euler angles $(\alpha, \beta, \gamma)$. -/
theorem swsh_addition_deriv_theta {s s' ℓ : SpinHalfInt}
    (hs : SpinHalfInt.Admissible ℓ s) (hs' : SpinHalfInt.Admissible ℓ s')
    (θ φ θ' φ' : ℝ) :
    let (α, β, γ) := eulerAngles θ φ θ' φ'
    negOnePow s' *
        ∑ m ∈ azimRange ℓ,
          deriv (fun t ↦ swsh s ℓ m t φ) θ * star (swsh s' ℓ m θ' φ') =
      -(1 / 2 : ℂ) * (Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
        ((Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1)) : ℂ) *
            Complex.exp (-Complex.I * ((s + 1 : SpinHalfInt) : ℝ) * α) *
            swsh (s + 1) ℓ (-s') β γ -
          (Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1)) : ℂ) *
            Complex.exp (-Complex.I * ((s - 1 : SpinHalfInt) : ℝ) * α) *
            swsh (s - 1) ℓ (-s') β γ) := by
  set cp : ℂ := (Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1)) : ℂ)
  set cm : ℂ := (Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1)) : ℂ)
  have hsum :
      ∑ m ∈ azimRange ℓ, deriv (fun t ↦ swsh s ℓ m t φ) θ * star (swsh s' ℓ m θ' φ') =
        -(1 / 2 : ℂ) *
          (cp * ∑ m ∈ azimRange ℓ, swsh (s + 1) ℓ m θ φ * star (swsh s' ℓ m θ' φ') -
            cm * ∑ m ∈ azimRange ℓ, swsh (s - 1) ℓ m θ φ * star (swsh s' ℓ m θ' φ')) := by
    calc ∑ m ∈ azimRange ℓ,
            deriv (fun t ↦ swsh s ℓ m t φ) θ * star (swsh s' ℓ m θ' φ')
        = ∑ m ∈ azimRange ℓ,
            -(1 / 2 : ℂ) *
              (cp * (swsh (s + 1) ℓ m θ φ * star (swsh s' ℓ m θ' φ')) -
                cm * (swsh (s - 1) ℓ m θ φ * star (swsh s' ℓ m θ' φ'))) := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hadm : SpinHalfInt.Admissible ℓ m := (mem_azimRange_iff hs.nonneg).mp hm
          rw [deriv_theta_swsh_eq_ladder hs hadm θ φ]
          dsimp only [cp, cm]
          ring
      _ = _ := by
          simp only [← Finset.mul_sum, Finset.sum_sub_distrib]
  have h1 := mul_negOnePow_addition (pair_zero_or_adm (raise_zero_or_adm hs) hs') θ φ θ' φ'
  have h2 := mul_negOnePow_addition (pair_zero_or_adm (lower_zero_or_adm hs) hs') θ φ θ' φ'
  dsimp only at h1 h2 ⊢
  rw [hsum]
  calc negOnePow s' *
        (-(1 / 2 : ℂ) *
          (cp * ∑ m ∈ azimRange ℓ, swsh (s + 1) ℓ m θ φ * star (swsh s' ℓ m θ' φ') -
            cm * ∑ m ∈ azimRange ℓ, swsh (s - 1) ℓ m θ φ * star (swsh s' ℓ m θ' φ')))
      = -(1 / 2 : ℂ) *
          (cp * (negOnePow s' *
              ∑ m ∈ azimRange ℓ, swsh (s + 1) ℓ m θ φ * star (swsh s' ℓ m θ' φ')) -
            cm * (negOnePow s' *
              ∑ m ∈ azimRange ℓ, swsh (s - 1) ℓ m θ φ * star (swsh s' ℓ m θ' φ'))) := by ring
    _ = _ := by
          rw [h1, h2]
          dsimp only [cp, cm]
          ring

/-- Two-point addition theorem for spin-weighted spherical harmonics weighted linearly by the
azimuthal quantum number $m$, expressed in terms of the relative $\mathrm{SU}(2)$ Euler angles
$(\alpha, \beta, \gamma)$. -/
theorem swsh_addition_mul_m {s s' ℓ : SpinHalfInt}
    (hs : SpinHalfInt.Admissible ℓ s) (hs' : SpinHalfInt.Admissible ℓ s')
    (θ φ θ' φ' : ℝ) :
    let (α, β, γ) := eulerAngles θ φ θ' φ'
    negOnePow s' *
        ∑ m ∈ azimRange ℓ, (m : ℂ) * swsh s ℓ m θ φ * star (swsh s' ℓ m θ' φ') =
      (1 / 2 : ℂ) * (Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
        ((Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1)) : ℂ) *
            Complex.exp (-Complex.I * ((s + 1 : SpinHalfInt) : ℝ) * α) *
            swsh (s + 1) ℓ (-s') β γ * (Real.sin θ : ℂ) +
          (Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1)) : ℂ) *
            Complex.exp (-Complex.I * ((s - 1 : SpinHalfInt) : ℝ) * α) *
            swsh (s - 1) ℓ (-s') β γ * (Real.sin θ : ℂ) -
          2 * (s : ℂ) * Complex.exp (-Complex.I * (s : ℝ) * α) *
            swsh s ℓ (-s') β γ * (Real.cos θ : ℂ)) := by
  set cp : ℂ := (Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1)) : ℂ)
  set cm : ℂ := (Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1)) : ℂ)
  have hsum :
      ∑ m ∈ azimRange ℓ, (m : ℂ) * swsh s ℓ m θ φ * star (swsh s' ℓ m θ' φ') =
        (1 / 2 : ℂ) * (Real.sin θ : ℂ) *
            (cp * ∑ m ∈ azimRange ℓ, swsh (s + 1) ℓ m θ φ * star (swsh s' ℓ m θ' φ') +
              cm * ∑ m ∈ azimRange ℓ, swsh (s - 1) ℓ m θ φ * star (swsh s' ℓ m θ' φ')) -
          (s : ℂ) * (Real.cos θ : ℂ) *
            ∑ m ∈ azimRange ℓ, swsh s ℓ m θ φ * star (swsh s' ℓ m θ' φ') := by
    calc ∑ m ∈ azimRange ℓ, (m : ℂ) * swsh s ℓ m θ φ * star (swsh s' ℓ m θ' φ')
        = ∑ m ∈ azimRange ℓ,
            ((1 / 2 : ℂ) * (Real.sin θ : ℂ) *
                (cp * (swsh (s + 1) ℓ m θ φ * star (swsh s' ℓ m θ' φ')) +
                  cm * (swsh (s - 1) ℓ m θ φ * star (swsh s' ℓ m θ' φ'))) -
              (s : ℂ) * (Real.cos θ : ℂ) *
                (swsh s ℓ m θ φ * star (swsh s' ℓ m θ' φ'))) := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hadm : SpinHalfInt.Admissible ℓ m := (mem_azimRange_iff hs.nonneg).mp hm
          have hl := mul_swsh_eq_ladder hs hadm θ φ
          calc (m : ℂ) * swsh s ℓ m θ φ * star (swsh s' ℓ m θ' φ')
              = ((m : ℂ) * swsh s ℓ m θ φ) * star (swsh s' ℓ m θ' φ') := by ring
            _ = _ := by rw [hl]; dsimp only [cp, cm]; ring
      _ = _ := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 := mul_negOnePow_addition (pair_zero_or_adm (raise_zero_or_adm hs) hs') θ φ θ' φ'
  have h2 := mul_negOnePow_addition (pair_zero_or_adm (lower_zero_or_adm hs) hs') θ φ θ' φ'
  have h0 := swsh_addition_theorem hs hs' θ φ θ' φ'
  dsimp only at h1 h2 h0 ⊢
  rw [hsum]
  calc negOnePow s' *
        ((1 / 2 : ℂ) * (Real.sin θ : ℂ) *
            (cp * ∑ m ∈ azimRange ℓ, swsh (s + 1) ℓ m θ φ * star (swsh s' ℓ m θ' φ') +
              cm * ∑ m ∈ azimRange ℓ, swsh (s - 1) ℓ m θ φ * star (swsh s' ℓ m θ' φ')) -
          (s : ℂ) * (Real.cos θ : ℂ) *
            ∑ m ∈ azimRange ℓ, swsh s ℓ m θ φ * star (swsh s' ℓ m θ' φ'))
      = (1 / 2 : ℂ) * (Real.sin θ : ℂ) *
            (cp * (negOnePow s' *
                ∑ m ∈ azimRange ℓ, swsh (s + 1) ℓ m θ φ * star (swsh s' ℓ m θ' φ')) +
              cm * (negOnePow s' *
                ∑ m ∈ azimRange ℓ, swsh (s - 1) ℓ m θ φ * star (swsh s' ℓ m θ' φ'))) -
          (s : ℂ) * (Real.cos θ : ℂ) *
            (negOnePow s' *
              ∑ m ∈ azimRange ℓ, swsh s ℓ m θ φ * star (swsh s' ℓ m θ' φ')) := by ring
    _ = _ := by
          rw [h1, h2, h0]
          dsimp only [cp, cm]
          ring

private lemma shifted_four_additions {s s' ℓ : SpinHalfInt}
    (hs : SpinHalfInt.Admissible ℓ s) (hs' : SpinHalfInt.Admissible ℓ s')
    (θ φ θ' φ' : ℝ) :
    let (α, β, γ) := eulerAngles θ φ θ' φ'
    ((Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1)) : ℂ) *
        (Real.sqrt (((ℓ : ℝ) - (s' : ℝ)) * ((ℓ : ℝ) + (s' : ℝ) + 1)) : ℂ) *
        (negOnePow (s' + 1) *
          ∑ m ∈ azimRange ℓ, swsh (s + 1) ℓ m θ φ * star (swsh (s' + 1) ℓ m θ' φ')) =
      (Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1)) : ℂ) *
        (Real.sqrt (((ℓ : ℝ) - (s' : ℝ)) * ((ℓ : ℝ) + (s' : ℝ) + 1)) : ℂ) *
        ((Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
          Complex.exp (-Complex.I * ((s + 1 : SpinHalfInt) : ℝ) * α) *
          swsh (s + 1) ℓ (-(s' + 1)) β γ)) ∧
    ((Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1)) : ℂ) *
        (Real.sqrt (((ℓ : ℝ) + (s' : ℝ)) * ((ℓ : ℝ) - (s' : ℝ) + 1)) : ℂ) *
        (negOnePow (s' + 1) *
          ∑ m ∈ azimRange ℓ, swsh (s + 1) ℓ m θ φ * star (swsh (s' - 1) ℓ m θ' φ')) =
      (Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1)) : ℂ) *
        (Real.sqrt (((ℓ : ℝ) + (s' : ℝ)) * ((ℓ : ℝ) - (s' : ℝ) + 1)) : ℂ) *
        ((Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
          Complex.exp (-Complex.I * ((s + 1 : SpinHalfInt) : ℝ) * α) *
          swsh (s + 1) ℓ (-(s' - 1)) β γ)) ∧
    ((Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1)) : ℂ) *
        (Real.sqrt (((ℓ : ℝ) - (s' : ℝ)) * ((ℓ : ℝ) + (s' : ℝ) + 1)) : ℂ) *
        (negOnePow (s' + 1) *
          ∑ m ∈ azimRange ℓ, swsh (s - 1) ℓ m θ φ * star (swsh (s' + 1) ℓ m θ' φ')) =
      (Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1)) : ℂ) *
        (Real.sqrt (((ℓ : ℝ) - (s' : ℝ)) * ((ℓ : ℝ) + (s' : ℝ) + 1)) : ℂ) *
        ((Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
          Complex.exp (-Complex.I * ((s - 1 : SpinHalfInt) : ℝ) * α) *
          swsh (s - 1) ℓ (-(s' + 1)) β γ)) ∧
    ((Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1)) : ℂ) *
        (Real.sqrt (((ℓ : ℝ) + (s' : ℝ)) * ((ℓ : ℝ) - (s' : ℝ) + 1)) : ℂ) *
        (negOnePow (s' + 1) *
          ∑ m ∈ azimRange ℓ, swsh (s - 1) ℓ m θ φ * star (swsh (s' - 1) ℓ m θ' φ')) =
      (Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1)) : ℂ) *
        (Real.sqrt (((ℓ : ℝ) + (s' : ℝ)) * ((ℓ : ℝ) - (s' : ℝ) + 1)) : ℂ) *
        ((Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
          Complex.exp (-Complex.I * ((s - 1 : SpinHalfInt) : ℝ) * α) *
          swsh (s - 1) ℓ (-(s' - 1)) β γ)) := by
  have hpp := mul_negOnePow_addition
    (prod_zero_or_adm (raise_zero_or_adm hs) (raise_zero_or_adm hs')) θ φ θ' φ'
  have hpm := mul_negOnePow_addition
    (prod_zero_or_adm (raise_zero_or_adm hs) (lower_zero_or_adm hs')) θ φ θ' φ'
  have hmp := mul_negOnePow_addition
    (prod_zero_or_adm (lower_zero_or_adm hs) (raise_zero_or_adm hs')) θ φ θ' φ'
  have hmm := mul_negOnePow_addition
    (prod_zero_or_adm (lower_zero_or_adm hs) (lower_zero_or_adm hs')) θ φ θ' φ'
  have hp1 : negOnePow s' = -negOnePow (s' + 1) := by rw [negOnePow_add_one, neg_neg]
  have hm1 : negOnePow s' = -negOnePow (s' - 1) := by rw [negOnePow_sub_one, neg_neg]
  have heq12 : negOnePow (s' + 1) = negOnePow (s' - 1) := neg_inj.mp (hp1.symm.trans hm1)
  dsimp only at hpp hpm hmp hmm ⊢
  rw [← heq12] at hpm hmm
  exact ⟨hpp, hpm, hmp, hmm⟩

/-- Two-point addition theorem for spin-weighted spherical harmonics with polar derivatives
$\partial_\theta$ and $\partial_{\theta'}$ acting on both factors, expressed in terms of the
relative $\mathrm{SU}(2)$ Euler angles $(\alpha, \beta, \gamma)$. -/
theorem swsh_addition_deriv_theta_both {s s' ℓ : SpinHalfInt}
    (hs : SpinHalfInt.Admissible ℓ s) (hs' : SpinHalfInt.Admissible ℓ s')
    (θ φ θ' φ' : ℝ) :
    let (α, β, γ) := eulerAngles θ φ θ' φ'
    negOnePow s' *
        ∑ m ∈ azimRange ℓ,
          deriv (fun t ↦ swsh s ℓ m t φ) θ * deriv (fun t' ↦ star (swsh s' ℓ m t' φ')) θ' =
      -(1 / 4 : ℂ) * (Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
        ((Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1) *
            ((ℓ : ℝ) - (s' : ℝ)) * ((ℓ : ℝ) + (s' : ℝ) + 1)) : ℂ) *
            Complex.exp (-Complex.I * ((s + 1 : SpinHalfInt) : ℝ) * α) *
            swsh (s + 1) ℓ (-s' - 1) β γ -
          (Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1) *
            ((ℓ : ℝ) + (s' : ℝ)) * ((ℓ : ℝ) - (s' : ℝ) + 1)) : ℂ) *
            Complex.exp (-Complex.I * ((s + 1 : SpinHalfInt) : ℝ) * α) *
            swsh (s + 1) ℓ (-s' + 1) β γ -
          (Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1) *
            ((ℓ : ℝ) - (s' : ℝ)) * ((ℓ : ℝ) + (s' : ℝ) + 1)) : ℂ) *
            Complex.exp (-Complex.I * ((s - 1 : SpinHalfInt) : ℝ) * α) *
            swsh (s - 1) ℓ (-s' - 1) β γ +
          (Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1) *
            ((ℓ : ℝ) + (s' : ℝ)) * ((ℓ : ℝ) - (s' : ℝ) + 1)) : ℂ) *
            Complex.exp (-Complex.I * ((s - 1 : SpinHalfInt) : ℝ) * α) *
            swsh (s - 1) ℓ (-s' + 1) β γ) := by
  set cp : ℂ := (Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1)) : ℂ)
  set cm : ℂ := (Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1)) : ℂ)
  set dp : ℂ := (Real.sqrt (((ℓ : ℝ) - (s' : ℝ)) * ((ℓ : ℝ) + (s' : ℝ) + 1)) : ℂ)
  set dm : ℂ := (Real.sqrt (((ℓ : ℝ) + (s' : ℝ)) * ((ℓ : ℝ) - (s' : ℝ) + 1)) : ℂ)
  have hsum :
      ∑ m ∈ azimRange ℓ,
          deriv (fun t ↦ swsh s ℓ m t φ) θ * deriv (fun t' ↦ star (swsh s' ℓ m t' φ')) θ' =
        (1 / 4 : ℂ) *
          (cp * dp * ∑ m ∈ azimRange ℓ, swsh (s + 1) ℓ m θ φ * star (swsh (s' + 1) ℓ m θ' φ') -
            cp * dm * ∑ m ∈ azimRange ℓ, swsh (s + 1) ℓ m θ φ * star (swsh (s' - 1) ℓ m θ' φ') -
            cm * dp * ∑ m ∈ azimRange ℓ, swsh (s - 1) ℓ m θ φ * star (swsh (s' + 1) ℓ m θ' φ') +
            cm * dm * ∑ m ∈ azimRange ℓ,
              swsh (s - 1) ℓ m θ φ * star (swsh (s' - 1) ℓ m θ' φ')) := by
    calc ∑ m ∈ azimRange ℓ,
            deriv (fun t ↦ swsh s ℓ m t φ) θ * deriv (fun t' ↦ star (swsh s' ℓ m t' φ')) θ'
        = ∑ m ∈ azimRange ℓ,
            (1 / 4 : ℂ) *
              (cp * dp * (swsh (s + 1) ℓ m θ φ * star (swsh (s' + 1) ℓ m θ' φ')) -
                cp * dm * (swsh (s + 1) ℓ m θ φ * star (swsh (s' - 1) ℓ m θ' φ')) -
                cm * dp * (swsh (s - 1) ℓ m θ φ * star (swsh (s' + 1) ℓ m θ' φ')) +
                cm * dm * (swsh (s - 1) ℓ m θ φ * star (swsh (s' - 1) ℓ m θ' φ'))) := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hadm : SpinHalfInt.Admissible ℓ m := (mem_azimRange_iff hs.nonneg).mp hm
          rw [deriv_theta_swsh_eq_ladder hs hadm θ φ,
            deriv_star_swsh_theta_eq_ladder hs' hadm θ' φ']
          dsimp only [cp, cm, dp, dm]
          ring
      _ = _ := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  obtain ⟨hpp, hpm, hmp, hmm⟩ := shifted_four_additions hs hs' θ φ θ' φ'
  have hp1 : negOnePow s' = -negOnePow (s' + 1) := by rw [negOnePow_add_one, neg_neg]
  dsimp only at hpp hpm hmp hmm ⊢
  rw [hsum]
  calc negOnePow s' *
        ((1 / 4 : ℂ) *
          (cp * dp * ∑ m ∈ azimRange ℓ, swsh (s + 1) ℓ m θ φ * star (swsh (s' + 1) ℓ m θ' φ') -
            cp * dm * ∑ m ∈ azimRange ℓ, swsh (s + 1) ℓ m θ φ * star (swsh (s' - 1) ℓ m θ' φ') -
            cm * dp * ∑ m ∈ azimRange ℓ, swsh (s - 1) ℓ m θ φ * star (swsh (s' + 1) ℓ m θ' φ') +
            cm * dm * ∑ m ∈ azimRange ℓ, swsh (s - 1) ℓ m θ φ * star (swsh (s' - 1) ℓ m θ' φ')))
      = -(1 / 4 : ℂ) *
          (cp * dp * (negOnePow (s' + 1) *
              ∑ m ∈ azimRange ℓ, swsh (s + 1) ℓ m θ φ * star (swsh (s' + 1) ℓ m θ' φ')) -
            cp * dm * (negOnePow (s' + 1) *
              ∑ m ∈ azimRange ℓ, swsh (s + 1) ℓ m θ φ * star (swsh (s' - 1) ℓ m θ' φ')) -
            cm * dp * (negOnePow (s' + 1) *
              ∑ m ∈ azimRange ℓ, swsh (s - 1) ℓ m θ φ * star (swsh (s' + 1) ℓ m θ' φ')) +
            cm * dm * (negOnePow (s' + 1) *
              ∑ m ∈ azimRange ℓ, swsh (s - 1) ℓ m θ φ * star (swsh (s' - 1) ℓ m θ' φ'))) := by
          conv_lhs => rw [hp1]
          ring
    _ = _ := by
          rw [hpp, hpm, hmp, hmm, neg_sub_one_eq_neg_add, neg_add_one_eq_neg_sub]
          rw [sqrt_raise_mul_raise hs, sqrt_raise_mul_lower hs,
            sqrt_lower_mul_raise hs, sqrt_lower_mul_lower hs]
          ring

/-- Two-point addition theorem for spin-weighted spherical harmonics weighted quadratically by
$m^2$, expressed in terms of the relative $\mathrm{SU}(2)$ Euler angles $(\alpha, \beta, \gamma)$.
-/
theorem swsh_addition_mul_m_sq {s s' ℓ : SpinHalfInt}
    (hs : SpinHalfInt.Admissible ℓ s) (hs' : SpinHalfInt.Admissible ℓ s')
    (θ φ θ' φ' : ℝ) :
    let (α, β, γ) := eulerAngles θ φ θ' φ'
    negOnePow s' *
        ∑ m ∈ azimRange ℓ, ((m : ℂ) ^ 2) * swsh s ℓ m θ φ * star (swsh s' ℓ m θ' φ') =
      -(Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
        ((1 / 4 : ℂ) * (Real.sin θ : ℂ) * (Real.sin θ' : ℂ) *
            ((Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1) *
                ((ℓ : ℝ) - (s' : ℝ)) * ((ℓ : ℝ) + (s' : ℝ) + 1)) : ℂ) *
                Complex.exp (-Complex.I * ((s + 1 : SpinHalfInt) : ℝ) * α) *
                swsh (s + 1) ℓ (-s' - 1) β γ +
              (Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1) *
                ((ℓ : ℝ) + (s' : ℝ)) * ((ℓ : ℝ) - (s' : ℝ) + 1)) : ℂ) *
                Complex.exp (-Complex.I * ((s + 1 : SpinHalfInt) : ℝ) * α) *
                swsh (s + 1) ℓ (-s' + 1) β γ +
              (Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1) *
                ((ℓ : ℝ) - (s' : ℝ)) * ((ℓ : ℝ) + (s' : ℝ) + 1)) : ℂ) *
                Complex.exp (-Complex.I * ((s - 1 : SpinHalfInt) : ℝ) * α) *
                swsh (s - 1) ℓ (-s' - 1) β γ +
              (Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1) *
                ((ℓ : ℝ) + (s' : ℝ)) * ((ℓ : ℝ) - (s' : ℝ) + 1)) : ℂ) *
                Complex.exp (-Complex.I * ((s - 1 : SpinHalfInt) : ℝ) * α) *
                swsh (s - 1) ℓ (-s' + 1) β γ) +
          ((s' : ℂ) / 2) * (Real.sin θ : ℂ) * (Real.cos θ' : ℂ) *
            ((Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1)) : ℂ) *
                Complex.exp (-Complex.I * ((s + 1 : SpinHalfInt) : ℝ) * α) *
                swsh (s + 1) ℓ (-s') β γ +
              (Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1)) : ℂ) *
                Complex.exp (-Complex.I * ((s - 1 : SpinHalfInt) : ℝ) * α) *
                swsh (s - 1) ℓ (-s') β γ) -
          ((s : ℂ) / 2) * (Real.cos θ : ℂ) * (Real.sin θ' : ℂ) *
            ((Real.sqrt (((ℓ : ℝ) - (s' : ℝ)) * ((ℓ : ℝ) + (s' : ℝ) + 1)) : ℂ) *
                Complex.exp (-Complex.I * (s : ℝ) * α) *
                swsh s ℓ (-s' - 1) β γ +
              (Real.sqrt (((ℓ : ℝ) + (s' : ℝ)) * ((ℓ : ℝ) - (s' : ℝ) + 1)) : ℂ) *
                Complex.exp (-Complex.I * (s : ℝ) * α) *
                swsh s ℓ (-s' + 1) β γ) -
          (s : ℂ) * (s' : ℂ) * Complex.exp (-Complex.I * (s : ℝ) * α) *
            swsh s ℓ (-s') β γ * (Real.cos θ : ℂ) * (Real.cos θ' : ℂ)) := by
  set cp : ℂ := (Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1)) : ℂ)
  set cm : ℂ := (Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1)) : ℂ)
  set dp : ℂ := (Real.sqrt (((ℓ : ℝ) - (s' : ℝ)) * ((ℓ : ℝ) + (s' : ℝ) + 1)) : ℂ)
  set dm : ℂ := (Real.sqrt (((ℓ : ℝ) + (s' : ℝ)) * ((ℓ : ℝ) - (s' : ℝ) + 1)) : ℂ)
  have hsum :
      ∑ m ∈ azimRange ℓ, ((m : ℂ) ^ 2) * swsh s ℓ m θ φ * star (swsh s' ℓ m θ' φ') =
        (1 / 4 : ℂ) * (Real.sin θ : ℂ) * (Real.sin θ' : ℂ) *
            (cp * dp * ∑ m ∈ azimRange ℓ, swsh (s + 1) ℓ m θ φ * star (swsh (s' + 1) ℓ m θ' φ') +
              cp * dm * ∑ m ∈ azimRange ℓ, swsh (s + 1) ℓ m θ φ * star (swsh (s' - 1) ℓ m θ' φ') +
              cm * dp * ∑ m ∈ azimRange ℓ, swsh (s - 1) ℓ m θ φ * star (swsh (s' + 1) ℓ m θ' φ') +
              cm * dm * ∑ m ∈ azimRange ℓ, swsh (s - 1) ℓ m θ φ * star (swsh (s' - 1) ℓ m θ' φ')) -
          ((s' : ℂ) / 2) * (Real.sin θ : ℂ) * (Real.cos θ' : ℂ) *
            (cp * ∑ m ∈ azimRange ℓ, swsh (s + 1) ℓ m θ φ * star (swsh s' ℓ m θ' φ') +
              cm * ∑ m ∈ azimRange ℓ, swsh (s - 1) ℓ m θ φ * star (swsh s' ℓ m θ' φ')) -
          ((s : ℂ) / 2) * (Real.cos θ : ℂ) * (Real.sin θ' : ℂ) *
            (dp * ∑ m ∈ azimRange ℓ, swsh s ℓ m θ φ * star (swsh (s' + 1) ℓ m θ' φ') +
              dm * ∑ m ∈ azimRange ℓ, swsh s ℓ m θ φ * star (swsh (s' - 1) ℓ m θ' φ')) +
          (s : ℂ) * (s' : ℂ) * (Real.cos θ : ℂ) * (Real.cos θ' : ℂ) *
            ∑ m ∈ azimRange ℓ, swsh s ℓ m θ φ * star (swsh s' ℓ m θ' φ') := by
    calc ∑ m ∈ azimRange ℓ, ((m : ℂ) ^ 2) * swsh s ℓ m θ φ * star (swsh s' ℓ m θ' φ')
        = ∑ m ∈ azimRange ℓ,
            ((1 / 4 : ℂ) * (Real.sin θ : ℂ) * (Real.sin θ' : ℂ) *
                (cp * dp * (swsh (s + 1) ℓ m θ φ * star (swsh (s' + 1) ℓ m θ' φ')) +
                  cp * dm * (swsh (s + 1) ℓ m θ φ * star (swsh (s' - 1) ℓ m θ' φ')) +
                  cm * dp * (swsh (s - 1) ℓ m θ φ * star (swsh (s' + 1) ℓ m θ' φ')) +
                  cm * dm * (swsh (s - 1) ℓ m θ φ * star (swsh (s' - 1) ℓ m θ' φ'))) -
              ((s' : ℂ) / 2) * (Real.sin θ : ℂ) * (Real.cos θ' : ℂ) *
                (cp * (swsh (s + 1) ℓ m θ φ * star (swsh s' ℓ m θ' φ')) +
                  cm * (swsh (s - 1) ℓ m θ φ * star (swsh s' ℓ m θ' φ'))) -
              ((s : ℂ) / 2) * (Real.cos θ : ℂ) * (Real.sin θ' : ℂ) *
                (dp * (swsh s ℓ m θ φ * star (swsh (s' + 1) ℓ m θ' φ')) +
                  dm * (swsh s ℓ m θ φ * star (swsh (s' - 1) ℓ m θ' φ'))) +
              (s : ℂ) * (s' : ℂ) * (Real.cos θ : ℂ) * (Real.cos θ' : ℂ) *
                (swsh s ℓ m θ φ * star (swsh s' ℓ m θ' φ'))) := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hadm : SpinHalfInt.Admissible ℓ m := (mem_azimRange_iff hs.nonneg).mp hm
          have h1 := mul_swsh_eq_ladder hs hadm θ φ
          have h2 := mul_star_swsh_eq_ladder hs' hadm θ' φ'
          calc ((m : ℂ) ^ 2) * swsh s ℓ m θ φ * star (swsh s' ℓ m θ' φ')
              = ((m : ℂ) * swsh s ℓ m θ φ) * ((m : ℂ) * star (swsh s' ℓ m θ' φ')) := by ring
            _ = _ := by rw [h1, h2]; dsimp only [cp, cm, dp, dm]; ring
      _ = _ := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  obtain ⟨hpp, hpm, hmp, hmm⟩ := shifted_four_additions hs hs' θ φ θ' φ'
  have hp0 := mul_negOnePow_addition (pair_zero_or_adm (raise_zero_or_adm hs) hs') θ φ θ' φ'
  have hm0 := mul_negOnePow_addition (pair_zero_or_adm (lower_zero_or_adm hs) hs') θ φ θ' φ'
  have h0p := mul_negOnePow_addition (pair_adm_zero_or hs (raise_zero_or_adm hs')) θ φ θ' φ'
  have h0m := mul_negOnePow_addition (pair_adm_zero_or hs (lower_zero_or_adm hs')) θ φ θ' φ'
  have h00 := swsh_addition_theorem hs hs' θ φ θ' φ'
  have hp1 : negOnePow s' = -negOnePow (s' + 1) := by rw [negOnePow_add_one, neg_neg]
  have hm1 : negOnePow s' = -negOnePow (s' - 1) := by rw [negOnePow_sub_one, neg_neg]
  have heq12 : negOnePow (s' + 1) = negOnePow (s' - 1) := neg_inj.mp (hp1.symm.trans hm1)
  dsimp only at hpp hpm hmp hmm hp0 hm0 h0p h0m h00 ⊢
  rw [← heq12] at h0m
  rw [hsum]
  calc negOnePow s' * _
      = -(1 / 4 : ℂ) * (Real.sin θ : ℂ) * (Real.sin θ' : ℂ) *
            (cp * dp * (negOnePow (s' + 1) *
                ∑ m ∈ azimRange ℓ, swsh (s + 1) ℓ m θ φ * star (swsh (s' + 1) ℓ m θ' φ')) +
              cp * dm * (negOnePow (s' + 1) *
                ∑ m ∈ azimRange ℓ, swsh (s + 1) ℓ m θ φ * star (swsh (s' - 1) ℓ m θ' φ')) +
              cm * dp * (negOnePow (s' + 1) *
                ∑ m ∈ azimRange ℓ, swsh (s - 1) ℓ m θ φ * star (swsh (s' + 1) ℓ m θ' φ')) +
              cm * dm * (negOnePow (s' + 1) *
                ∑ m ∈ azimRange ℓ, swsh (s - 1) ℓ m θ φ * star (swsh (s' - 1) ℓ m θ' φ'))) -
          ((s' : ℂ) / 2) * (Real.sin θ : ℂ) * (Real.cos θ' : ℂ) *
            (cp * (negOnePow s' *
                ∑ m ∈ azimRange ℓ, swsh (s + 1) ℓ m θ φ * star (swsh s' ℓ m θ' φ')) +
              cm * (negOnePow s' *
                ∑ m ∈ azimRange ℓ, swsh (s - 1) ℓ m θ φ * star (swsh s' ℓ m θ' φ'))) +
          ((s : ℂ) / 2) * (Real.cos θ : ℂ) * (Real.sin θ' : ℂ) *
            (dp * (negOnePow (s' + 1) *
                ∑ m ∈ azimRange ℓ, swsh s ℓ m θ φ * star (swsh (s' + 1) ℓ m θ' φ')) +
              dm * (negOnePow (s' + 1) *
                ∑ m ∈ azimRange ℓ, swsh s ℓ m θ φ * star (swsh (s' - 1) ℓ m θ' φ'))) +
          (s : ℂ) * (s' : ℂ) * (Real.cos θ : ℂ) * (Real.cos θ' : ℂ) *
            (negOnePow s' *
              ∑ m ∈ azimRange ℓ, swsh s ℓ m θ φ * star (swsh s' ℓ m θ' φ')) := by
          conv_lhs => rw [hp1]
          rw [hp1]
          ring
    _ = _ := by
          rw [hpp, hpm, hmp, hmm, hp0, hm0, h0p, h0m, h00,
            neg_sub_one_eq_neg_add, neg_add_one_eq_neg_sub]
          rw [sqrt_raise_mul_raise hs, sqrt_raise_mul_lower hs,
            sqrt_lower_mul_raise hs, sqrt_lower_mul_lower hs]
          ring

/-- Two-point addition theorem for spin-weighted spherical harmonics weighted by
$m\,\partial_\theta$ on the first factor, expressed in terms of the relative $\mathrm{SU}(2)$ Euler
angles $(\alpha, \beta, \gamma)$. -/
theorem swsh_addition_mul_m_deriv_theta {s s' ℓ : SpinHalfInt}
    (hs : SpinHalfInt.Admissible ℓ s) (hs' : SpinHalfInt.Admissible ℓ s')
    (θ φ θ' φ' : ℝ) :
    let (α, β, γ) := eulerAngles θ φ θ' φ'
    negOnePow s' *
        ∑ m ∈ azimRange ℓ,
          (m : ℂ) * deriv (fun t ↦ swsh s ℓ m t φ) θ * star (swsh s' ℓ m θ' φ') =
      (1 / 4 : ℂ) * (Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
        (((Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1) *
              ((ℓ : ℝ) - (s' : ℝ)) * ((ℓ : ℝ) + (s' : ℝ) + 1)) : ℂ) *
              Complex.exp (-Complex.I * ((s + 1 : SpinHalfInt) : ℝ) * α) *
              swsh (s + 1) ℓ (-s' - 1) β γ -
            (Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1) *
              ((ℓ : ℝ) - (s' : ℝ)) * ((ℓ : ℝ) + (s' : ℝ) + 1)) : ℂ) *
              Complex.exp (-Complex.I * ((s - 1 : SpinHalfInt) : ℝ) * α) *
              swsh (s - 1) ℓ (-s' - 1) β γ +
            (Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1) *
              ((ℓ : ℝ) + (s' : ℝ)) * ((ℓ : ℝ) - (s' : ℝ) + 1)) : ℂ) *
              Complex.exp (-Complex.I * ((s + 1 : SpinHalfInt) : ℝ) * α) *
              swsh (s + 1) ℓ (-s' + 1) β γ -
            (Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1) *
              ((ℓ : ℝ) + (s' : ℝ)) * ((ℓ : ℝ) - (s' : ℝ) + 1)) : ℂ) *
              Complex.exp (-Complex.I * ((s - 1 : SpinHalfInt) : ℝ) * α) *
              swsh (s - 1) ℓ (-s' + 1) β γ) * (Real.sin θ' : ℂ) +
          2 * (s' : ℂ) *
            ((Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1)) : ℂ) *
                Complex.exp (-Complex.I * ((s + 1 : SpinHalfInt) : ℝ) * α) *
                swsh (s + 1) ℓ (-s') β γ -
              (Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1)) : ℂ) *
                Complex.exp (-Complex.I * ((s - 1 : SpinHalfInt) : ℝ) * α) *
                swsh (s - 1) ℓ (-s') β γ) * (Real.cos θ' : ℂ)) := by
  set cp : ℂ := (Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1)) : ℂ)
  set cm : ℂ := (Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1)) : ℂ)
  set dp : ℂ := (Real.sqrt (((ℓ : ℝ) - (s' : ℝ)) * ((ℓ : ℝ) + (s' : ℝ) + 1)) : ℂ)
  set dm : ℂ := (Real.sqrt (((ℓ : ℝ) + (s' : ℝ)) * ((ℓ : ℝ) - (s' : ℝ) + 1)) : ℂ)
  have hsum :
      ∑ m ∈ azimRange ℓ,
          (m : ℂ) * deriv (fun t ↦ swsh s ℓ m t φ) θ * star (swsh s' ℓ m θ' φ') =
        -(1 / 4 : ℂ) * (Real.sin θ' : ℂ) *
            (cp * dp * ∑ m ∈ azimRange ℓ, swsh (s + 1) ℓ m θ φ * star (swsh (s' + 1) ℓ m θ' φ') -
              cm * dp * ∑ m ∈ azimRange ℓ, swsh (s - 1) ℓ m θ φ * star (swsh (s' + 1) ℓ m θ' φ') +
              cp * dm * ∑ m ∈ azimRange ℓ, swsh (s + 1) ℓ m θ φ * star (swsh (s' - 1) ℓ m θ' φ') -
              cm * dm * ∑ m ∈ azimRange ℓ, swsh (s - 1) ℓ m θ φ * star (swsh (s' - 1) ℓ m θ' φ')) +
          ((s' : ℂ) / 2) * (Real.cos θ' : ℂ) *
            (cp * ∑ m ∈ azimRange ℓ, swsh (s + 1) ℓ m θ φ * star (swsh s' ℓ m θ' φ') -
              cm * ∑ m ∈ azimRange ℓ, swsh (s - 1) ℓ m θ φ * star (swsh s' ℓ m θ' φ')) := by
    calc ∑ m ∈ azimRange ℓ,
            (m : ℂ) * deriv (fun t ↦ swsh s ℓ m t φ) θ * star (swsh s' ℓ m θ' φ')
        = ∑ m ∈ azimRange ℓ,
            (-(1 / 4 : ℂ) * (Real.sin θ' : ℂ) *
                (cp * dp * (swsh (s + 1) ℓ m θ φ * star (swsh (s' + 1) ℓ m θ' φ')) -
                  cm * dp * (swsh (s - 1) ℓ m θ φ * star (swsh (s' + 1) ℓ m θ' φ')) +
                  cp * dm * (swsh (s + 1) ℓ m θ φ * star (swsh (s' - 1) ℓ m θ' φ')) -
                  cm * dm * (swsh (s - 1) ℓ m θ φ * star (swsh (s' - 1) ℓ m θ' φ'))) +
              ((s' : ℂ) / 2) * (Real.cos θ' : ℂ) *
                (cp * (swsh (s + 1) ℓ m θ φ * star (swsh s' ℓ m θ' φ')) -
                  cm * (swsh (s - 1) ℓ m θ φ * star (swsh s' ℓ m θ' φ')))) := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hadm : SpinHalfInt.Admissible ℓ m := (mem_azimRange_iff hs.nonneg).mp hm
          have h1 := deriv_theta_swsh_eq_ladder hs hadm θ φ
          have h2 := mul_star_swsh_eq_ladder hs' hadm θ' φ'
          calc (m : ℂ) * deriv (fun t ↦ swsh s ℓ m t φ) θ * star (swsh s' ℓ m θ' φ')
              = deriv (fun t ↦ swsh s ℓ m t φ) θ * ((m : ℂ) * star (swsh s' ℓ m θ' φ')) := by
                ring
            _ = _ := by rw [h1, h2]; dsimp only [cp, cm, dp, dm]; ring
      _ = _ := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  obtain ⟨hpp, hpm, hmp, hmm⟩ := shifted_four_additions hs hs' θ φ θ' φ'
  have hp0 := mul_negOnePow_addition (pair_zero_or_adm (raise_zero_or_adm hs) hs') θ φ θ' φ'
  have hm0 := mul_negOnePow_addition (pair_zero_or_adm (lower_zero_or_adm hs) hs') θ φ θ' φ'
  have hp1 : negOnePow s' = -negOnePow (s' + 1) := by rw [negOnePow_add_one, neg_neg]
  dsimp only at hpp hpm hmp hmm hp0 hm0 ⊢
  rw [hsum]
  calc negOnePow s' * _
      = (1 / 4 : ℂ) * (Real.sin θ' : ℂ) *
            (cp * dp * (negOnePow (s' + 1) *
                ∑ m ∈ azimRange ℓ, swsh (s + 1) ℓ m θ φ * star (swsh (s' + 1) ℓ m θ' φ')) -
              cm * dp * (negOnePow (s' + 1) *
                ∑ m ∈ azimRange ℓ, swsh (s - 1) ℓ m θ φ * star (swsh (s' + 1) ℓ m θ' φ')) +
              cp * dm * (negOnePow (s' + 1) *
                ∑ m ∈ azimRange ℓ, swsh (s + 1) ℓ m θ φ * star (swsh (s' - 1) ℓ m θ' φ')) -
              cm * dm * (negOnePow (s' + 1) *
                ∑ m ∈ azimRange ℓ, swsh (s - 1) ℓ m θ φ * star (swsh (s' - 1) ℓ m θ' φ'))) +
          ((s' : ℂ) / 2) * (Real.cos θ' : ℂ) *
            (cp * (negOnePow s' *
                ∑ m ∈ azimRange ℓ, swsh (s + 1) ℓ m θ φ * star (swsh s' ℓ m θ' φ')) -
              cm * (negOnePow s' *
                ∑ m ∈ azimRange ℓ, swsh (s - 1) ℓ m θ φ * star (swsh s' ℓ m θ' φ'))) := by
          conv_lhs => rw [hp1]
          rw [hp1]
          ring
    _ = _ := by
          rw [hpp, hpm, hmp, hmm, hp0, hm0, neg_sub_one_eq_neg_add, neg_add_one_eq_neg_sub]
          rw [sqrt_raise_mul_raise hs, sqrt_raise_mul_lower hs,
            sqrt_lower_mul_raise hs, sqrt_lower_mul_lower hs]
          ring

end

end Papers.arxiv_2410_23201
