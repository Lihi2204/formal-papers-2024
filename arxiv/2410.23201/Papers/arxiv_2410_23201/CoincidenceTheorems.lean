module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Monteverdi, Elizabeth
   Winstanley, "Some addition theorems for spin-weighted spherical harmonics", arXiv:2410.23201
   (v2), https://arxiv.org/abs/2410.23201v2. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_23201.AdditionTheorems

/-!
# Coincidence and Equal-Spin Addition Theorems for Spin-Weighted Spherical Harmonics

Formalizes the coincidence limits (`(θ', φ') = (θ, φ)`) and equal-spin reductions (`s' = s`) of
the generalized addition theorems for spin-weighted spherical harmonics (`swsh`,
${}_s Y_\ell^m(\theta, \phi)$) in Corollaries 10 and 11 of `arXiv:2410.23201v2`, together with
concrete integer-spin and half-integer-spin non-vacuity witnesses, under standard Lean axioms.

## Main declarations

* Corollary 10:
  - `Papers.arxiv_2410_23201.swsh_coincidence_deriv_theta`,
  - `Papers.arxiv_2410_23201.swsh_coincidence_mul_m`,
  - `Papers.arxiv_2410_23201.swsh_coincidence_deriv_theta_both`,
  - `Papers.arxiv_2410_23201.swsh_coincidence_mul_m_sq`,
  - `Papers.arxiv_2410_23201.swsh_coincidence_mul_m_deriv_theta`.
* Corollary 11:
  - `Papers.arxiv_2410_23201.swsh_same_spin_deriv_theta`,
  - `Papers.arxiv_2410_23201.swsh_same_spin_mul_m_complex` and
    `Papers.arxiv_2410_23201.swsh_same_spin_mul_m`,
  - `Papers.arxiv_2410_23201.swsh_same_spin_deriv_theta_sq`,
  - `Papers.arxiv_2410_23201.swsh_same_spin_mul_m_sq`,
  - `Papers.arxiv_2410_23201.swsh_same_spin_mul_m_deriv_theta`.
* Intended-domain non-vacuity witnesses:
  - `Papers.arxiv_2410_23201.witness_int_spin_admissible`,
  - `Papers.arxiv_2410_23201.witness_halfInt_spin_admissible`.

## Source correspondence

* `swsh.tex` (`arXiv:2410.23201v2`, Section IV, lines 431–554):
  - `\label{coincidence}` (Corollary 10, `\label{eq:coincidence1}`–`\label{eq:coincidence5}`,
    eqs. `(4.3a)`–`(4.3e)`): obtained by setting $(\theta', \phi') = (\theta, \phi)$ in
    Proposition 9 via `eulerAngles_self` and `swsh_zero_zero`.
  - `\label{QFTresults}` (Corollary 11, `\label{eq:spin1}`–`\label{eq:spin5}`,
    eqs. `(4.4a)`–`(4.4e)`): obtained by setting $s' = s$ in Corollary 10.

## Formalization Notes

* In Corollary 10(e) (`\label{coincidence}`, eq. `(4.3e)`), the entire
  right-hand side is negated relative to the printed formula: all four terms carry opposite signs
  (`+2s δ_{s,s'} + √... δ_{s,s'+2} - √... δ_{s+2,s'}` on `sin θ` and `+2s' [...]` on `cos θ`),
  proved in `swsh_coincidence_mul_m_deriv_theta` and refuted as printed by
  `erratum_eq_coincidence5_sin_counterexample` and `erratum_eq_coincidence5_cos_counterexample`
  (`Errata.lean`).
* In Corollary 11(e) (`\label{QFTresults}`, eq. `(4.4e)`), the right-hand side
  carries `+(2ℓ + 1)s/(8π) sin θ` rather than `-(2ℓ + 1)s/(8π) sin θ`, proved in
  `swsh_same_spin_mul_m_deriv_theta` and refuted as printed by `erratum_eq_spin5_counterexample`
  (`Errata.lean`).
-/

noncomputable section

open scoped Real

namespace Papers.arxiv_2410_23201

public section

-- ## Private coincidence-evaluation helpers

private lemma negOnePow_neg_add_one (s : SpinHalfInt) :
    negOnePow (-(s + 1)) = -negOnePow (-s) := by
  rw [show -(s + 1) = -s - 1 by ext; simp; ring, negOnePow_sub_one]

private lemma negOnePow_neg_sub_one (s : SpinHalfInt) :
    negOnePow (-(s - 1)) = -negOnePow (-s) := by
  rw [show -(s - 1) = -s + 1 by ext; simp; ring, negOnePow_add_one]

private lemma coinc_swsh_term {ℓ u v : SpinHalfInt} (hv : SpinHalfInt.Admissible ℓ v) :
    negOnePow (-v) * swsh u ℓ (-v) 0 0 =
      (Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
        (if u = v then (1 : ℂ) else 0) := by
  by_cases hu : SpinHalfInt.Admissible ℓ u
  · rw [swsh_zero_zero hu hv.neg, neg_neg]
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte, mul_one]
      calc negOnePow (-u) *
            (negOnePow u * (Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ))
          = (negOnePow (-u) * negOnePow u) *
              (Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) := by ring
        _ = _ := by rw [negOnePow_neg_mul_self, one_mul]
    · simp [huv]
  · rw [swsh_of_not_admissible (s := u) (ℓ := ℓ) (m := -v) (fun h ↦ hu (neg_neg u ▸ h.2.neg))]
    have huv : u ≠ v := fun h ↦ hu (h ▸ hv)
    simp [huv]

private lemma c_ell_mul_self (ℓ : SpinHalfInt) (hℓ : 0 ≤ ℓ) :
    (Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
      (Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) =
    (((2 * (ℓ : ℝ) + 1) / (4 * Real.pi) : ℝ) : ℂ) := by
  have hnonneg : 0 ≤ (2 * (ℓ : ℝ) + 1) / (4 * Real.pi) := by
    have hℓr : (0 : ℝ) ≤ (ℓ : ℝ) := by
      change (0 : ℤ) ≤ ℓ.twice at hℓ
      rw [SpinHalfInt.toReal_def]
      positivity
    positivity
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt hnonneg]

private lemma sub_one_eq_iff_eq_add_one (s s' : SpinHalfInt) : s - 1 = s' ↔ s = s' + 1 :=
  sub_eq_iff_eq_add

private lemma add_one_eq_sub_one_iff (s s' : SpinHalfInt) :
    s + 1 = s' - 1 ↔ s + SpinHalfInt.ofInt 2 = s' := by
  constructor
  · intro h
    ext
    have h2 : (s + 1).twice = (s' - 1).twice := congrArg SpinHalfInt.twice h
    change s.twice + 2 = s'.twice - 2 at h2
    change s.twice + 4 = s'.twice
    omega
  · intro h
    ext
    have h2 : (s + SpinHalfInt.ofInt 2).twice = s'.twice := congrArg SpinHalfInt.twice h
    change s.twice + 4 = s'.twice at h2
    change s.twice + 2 = s'.twice - 2
    omega

private lemma sub_one_eq_add_one_iff (s s' : SpinHalfInt) :
    s - 1 = s' + 1 ↔ s = s' + SpinHalfInt.ofInt 2 := by
  constructor
  · intro h
    ext
    have h2 : (s - 1).twice = (s' + 1).twice := congrArg SpinHalfInt.twice h
    change s.twice - 2 = s'.twice + 2 at h2
    change s.twice = s'.twice + 4
    omega
  · intro h
    ext
    have h2 : s.twice = (s' + SpinHalfInt.ofInt 2).twice := congrArg SpinHalfInt.twice h
    change s.twice = s'.twice + 4 at h2
    change s.twice - 2 = s'.twice + 2
    omega

private lemma add_one_eq_add_one_iff (s s' : SpinHalfInt) : s + 1 = s' + 1 ↔ s = s' :=
  add_left_inj 1

private lemma sub_one_eq_sub_one_iff (s s' : SpinHalfInt) : s - 1 = s' - 1 ↔ s = s' :=
  sub_left_inj

private lemma rad_lower_eq_of_eq_add_one {ℓ s s' : SpinHalfInt} (h : s = s' + 1) :
    ((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1) =
      ((ℓ : ℝ) - (s' : ℝ)) * ((ℓ : ℝ) + (s' : ℝ) + 1) := by
  subst h
  rw [SpinHalfInt.coe_add, SpinHalfInt.coe_one]
  ring

private lemma rad_raise_lower_eq_of_add_two {ℓ s s' : SpinHalfInt}
    (h : s + SpinHalfInt.ofInt 2 = s') :
    ((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1) *
        ((ℓ : ℝ) + (s' : ℝ)) * ((ℓ : ℝ) - (s' : ℝ) + 1) =
      ((ℓ : ℝ) - (s : ℝ) - 1) * ((ℓ : ℝ) - (s : ℝ)) *
        ((ℓ : ℝ) + (s : ℝ) + 1) * ((ℓ : ℝ) + (s : ℝ) + 2) := by
  subst h
  rw [SpinHalfInt.coe_add, SpinHalfInt.coe_ofInt]
  push_cast
  ring

private lemma rad_lower_raise_eq_of_eq_add_two {ℓ s s' : SpinHalfInt}
    (h : s = s' + SpinHalfInt.ofInt 2) :
    ((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1) *
        ((ℓ : ℝ) - (s' : ℝ)) * ((ℓ : ℝ) + (s' : ℝ) + 1) =
      ((ℓ : ℝ) - (s' : ℝ) - 1) * ((ℓ : ℝ) - (s' : ℝ)) *
        ((ℓ : ℝ) + (s' : ℝ) + 1) * ((ℓ : ℝ) + (s' : ℝ) + 2) := by
  subst h
  rw [SpinHalfInt.coe_add, SpinHalfInt.coe_ofInt]
  push_cast
  ring

-- ## Corollary 10: Coincidence limits (`θ' = θ`, `φ' = φ`)

private lemma coinc_cancel_phase (s' : SpinHalfInt) {lhs rhs : ℂ}
    (h : negOnePow s' * lhs = rhs) :
    lhs = negOnePow (-s') * rhs := by
  have h1 := congrArg (negOnePow (-s') * ·) h
  rw [← mul_assoc, negOnePow_neg_mul_self, one_mul] at h1
  exact h1

/-- Coincidence sum of spin-weighted spherical harmonics with a polar derivative $\partial_\theta$
acting on the first factor ${}_s Y_\ell^m(\theta, \phi)$, yielding Kronecker-delta selection rules
at $s' = s \pm 1$. -/
theorem swsh_coincidence_deriv_theta {s s' ℓ : SpinHalfInt}
    (hs : SpinHalfInt.Admissible ℓ s) (hs' : SpinHalfInt.Admissible ℓ s')
    (θ φ : ℝ) :
    ∑ m ∈ azimRange ℓ,
        deriv (fun t ↦ swsh s ℓ m t φ) θ * star (swsh s' ℓ m θ φ) =
      -(((2 * (ℓ : ℝ) + 1) / (8 * Real.pi) : ℝ) : ℂ) *
        ((Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1)) : ℂ) *
            (if s + 1 = s' then (1 : ℂ) else 0) -
          (Real.sqrt (((ℓ : ℝ) - (s' : ℝ)) * ((ℓ : ℝ) + (s' : ℝ) + 1)) : ℂ) *
            (if s = s' + 1 then (1 : ℂ) else 0)) := by
  have h0 := swsh_addition_deriv_theta hs hs' θ φ θ φ
  rw [eulerAngles_self] at h0
  have h := coinc_cancel_phase s' h0
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
  rw [h,
    show negOnePow (-s') *
        (-(1 / 2 : ℂ) * (Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
          ((Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1)) : ℂ) *
              swsh (s + 1) ℓ (-s') 0 0 -
            (Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1)) : ℂ) *
              swsh (s - 1) ℓ (-s') 0 0)) =
      -(1 / 2 : ℂ) * (Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
        ((Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1)) : ℂ) *
            (negOnePow (-s') * swsh (s + 1) ℓ (-s') 0 0) -
          (Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1)) : ℂ) *
            (negOnePow (-s') * swsh (s - 1) ℓ (-s') 0 0)) by ring]
  rw [coinc_swsh_term hs', coinc_swsh_term hs']
  simp only [sub_one_eq_iff_eq_add_one]
  by_cases heq : s = s' + 1
  · rw [rad_lower_eq_of_eq_add_one heq]
    simp only [heq, ↓reduceIte, mul_one]
    have hneq : ¬(s' + 1 + 1 = s') := by
      intro h2
      have ht := congrArg SpinHalfInt.twice h2
      change s'.twice + 2 + 2 = s'.twice at ht
      omega
    simp only [hneq, ↓reduceIte, mul_zero]
    rw [show -(1 / 2 : ℂ) * (Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
        (0 - (Real.sqrt (((ℓ : ℝ) - (s' : ℝ)) * ((ℓ : ℝ) + (s' : ℝ) + 1)) : ℂ) *
          (Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ)) =
      -(1 / 2 : ℂ) *
        ((Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
          (Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ)) *
        (0 - (Real.sqrt (((ℓ : ℝ) - (s' : ℝ)) * ((ℓ : ℝ) + (s' : ℝ) + 1)) : ℂ)) by ring]
    rw [c_ell_mul_self ℓ hs.nonneg]
    simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_one]
    ring
  · simp only [heq, ↓reduceIte, mul_zero]
    rw [show -(1 / 2 : ℂ) * (Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
        ((Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1)) : ℂ) *
          ((Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
            (if s + 1 = s' then (1 : ℂ) else 0)) - 0) =
      -(1 / 2 : ℂ) *
        ((Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
          (Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ)) *
        ((Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1)) : ℂ) *
          (if s + 1 = s' then (1 : ℂ) else 0) - 0) by ring]
    rw [c_ell_mul_self ℓ hs.nonneg]
    simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_one]
    ring

/-- Coincidence sum of spin-weighted spherical harmonics weighted linearly by the azimuthal
quantum number $m$, yielding Kronecker-delta contributions at $s' = s$ and $s' = s \pm 1$. -/
theorem swsh_coincidence_mul_m {s s' ℓ : SpinHalfInt}
    (hs : SpinHalfInt.Admissible ℓ s) (hs' : SpinHalfInt.Admissible ℓ s')
    (θ φ : ℝ) :
    ∑ m ∈ azimRange ℓ,
        (m : ℂ) * swsh s ℓ m θ φ * star (swsh s' ℓ m θ φ) =
      (((2 * (ℓ : ℝ) + 1) / (8 * Real.pi) : ℝ) : ℂ) *
          ((Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1)) : ℂ) *
              (if s + 1 = s' then (1 : ℂ) else 0) +
            (Real.sqrt (((ℓ : ℝ) - (s' : ℝ)) * ((ℓ : ℝ) + (s' : ℝ) + 1)) : ℂ) *
              (if s = s' + 1 then (1 : ℂ) else 0)) * (Real.sin θ : ℂ) -
        (((2 * (ℓ : ℝ) + 1) / (4 * Real.pi) : ℝ) : ℂ) * (s : ℂ) *
          (if s = s' then (1 : ℂ) else 0) * (Real.cos θ : ℂ) := by
  have h0 := swsh_addition_mul_m hs hs' θ φ θ φ
  rw [eulerAngles_self] at h0
  have h := coinc_cancel_phase s' h0
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
  rw [h,
    show negOnePow (-s') *
        ((1 / 2 : ℂ) * (Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
          ((Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1)) : ℂ) *
              swsh (s + 1) ℓ (-s') 0 0 * (Real.sin θ : ℂ) +
            (Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1)) : ℂ) *
              swsh (s - 1) ℓ (-s') 0 0 * (Real.sin θ : ℂ) -
            2 * (s : ℂ) * swsh s ℓ (-s') 0 0 * (Real.cos θ : ℂ))) =
      (1 / 2 : ℂ) * (Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
        ((Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1)) : ℂ) *
            (negOnePow (-s') * swsh (s + 1) ℓ (-s') 0 0) * (Real.sin θ : ℂ) +
          (Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1)) : ℂ) *
            (negOnePow (-s') * swsh (s - 1) ℓ (-s') 0 0) * (Real.sin θ : ℂ) -
          2 * (s : ℂ) * (negOnePow (-s') * swsh s ℓ (-s') 0 0) * (Real.cos θ : ℂ)) by ring]
  rw [coinc_swsh_term hs', coinc_swsh_term hs', coinc_swsh_term hs']
  simp only [sub_one_eq_iff_eq_add_one]
  by_cases heq : s = s' + 1
  · rw [rad_lower_eq_of_eq_add_one heq]
    simp only [heq, ↓reduceIte, mul_one]
    have hneq1 : ¬(s' + 1 + 1 = s') := by
      intro h2; have ht := congrArg SpinHalfInt.twice h2
      change s'.twice + 2 + 2 = s'.twice at ht; omega
    have hneq0 : ¬(s' + 1 = s') := by
      intro h1; have ht := congrArg SpinHalfInt.twice h1
      change s'.twice + 2 = s'.twice at ht; omega
    simp only [hneq1, hneq0, ↓reduceIte, mul_zero]
    rw [show (1 / 2 : ℂ) * (Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
        (0 * (Real.sin θ : ℂ) +
          (Real.sqrt (((ℓ : ℝ) - (s' : ℝ)) * ((ℓ : ℝ) + (s' : ℝ) + 1)) : ℂ) *
            (Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) * (Real.sin θ : ℂ) -
          0 * (Real.cos θ : ℂ)) =
      (1 / 2 : ℂ) *
        ((Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
          (Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ)) *
        ((Real.sqrt (((ℓ : ℝ) - (s' : ℝ)) * ((ℓ : ℝ) + (s' : ℝ) + 1)) : ℂ) *
          (Real.sin θ : ℂ)) by ring]
    rw [c_ell_mul_self ℓ hs.nonneg]
    simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_one]
    ring
  · simp only [heq, ↓reduceIte, mul_zero]
    rw [show (1 / 2 : ℂ) * (Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
        ((Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1)) : ℂ) *
            ((Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
              (if s + 1 = s' then (1 : ℂ) else 0)) * (Real.sin θ : ℂ) +
          0 * (Real.sin θ : ℂ) -
          2 * (s : ℂ) *
            ((Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
              (if s = s' then (1 : ℂ) else 0)) * (Real.cos θ : ℂ)) =
      ((Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
        (Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ)) *
      ((1 / 2 : ℂ) * (Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1)) : ℂ) *
          (if s + 1 = s' then (1 : ℂ) else 0) * (Real.sin θ : ℂ) -
        (s : ℂ) * (if s = s' then (1 : ℂ) else 0) * (Real.cos θ : ℂ)) by ring]
    rw [c_ell_mul_self ℓ hs.nonneg]
    simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_one]
    ring

private lemma raise_rad_nonneg_c {ℓ s : SpinHalfInt} (hs : SpinHalfInt.Admissible ℓ s) :
    0 ≤ ((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1) := by
  have h := abs_le.mp hs.le_ofReal
  exact mul_nonneg (by linarith) (by linarith)

private lemma lower_rad_nonneg_c {ℓ s : SpinHalfInt} (hs : SpinHalfInt.Admissible ℓ s) :
    0 ≤ ((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1) := by
  have h := abs_le.mp hs.le_ofReal
  exact mul_nonneg (by linarith) (by linarith)

private lemma raise_zero_or_adm_c {ℓ s : SpinHalfInt} (hs : SpinHalfInt.Admissible ℓ s) :
    (Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1)) : ℂ) = 0 ∨
      SpinHalfInt.Admissible ℓ (s + 1) := by
  by_cases hsl : s < ℓ
  · exact Or.inr (hs.add_one_of_lt hsl)
  · left
    have hseq : s = ℓ := le_antisymm (SpinHalfInt.abs_le_iff.mp hs.abs_le).2 (not_lt.mp hsl)
    subst hseq; simp

private lemma lower_zero_or_adm_c {ℓ s : SpinHalfInt} (hs : SpinHalfInt.Admissible ℓ s) :
    (Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1)) : ℂ) = 0 ∨
      SpinHalfInt.Admissible ℓ (s - 1) := by
  by_cases hsl : -ℓ < s
  · exact Or.inr (hs.sub_one_of_neg_lt hsl)
  · left
    have hseq : s = -ℓ := le_antisymm (not_lt.mp hsl) (SpinHalfInt.abs_le_iff.mp hs.abs_le).1
    subst hseq; simp

private lemma prod_zero_or_adm_c {ℓ u v : SpinHalfInt} {a b : ℂ}
    (ha : a = 0 ∨ SpinHalfInt.Admissible ℓ u) (hb : b = 0 ∨ SpinHalfInt.Admissible ℓ v) :
    a * b = 0 ∨ (SpinHalfInt.Admissible ℓ u ∧ SpinHalfInt.Admissible ℓ v) := by
  rcases ha with rfl | hau
  · exact Or.inl (zero_mul b)
  · rcases hb with rfl | hbv
    · exact Or.inl (mul_zero a)
    · exact Or.inr ⟨hau, hbv⟩

private lemma pair_zero_or_adm_c {ℓ u v : SpinHalfInt} {a : ℂ}
    (ha : a = 0 ∨ SpinHalfInt.Admissible ℓ u) (hv : SpinHalfInt.Admissible ℓ v) :
    a = 0 ∨ (SpinHalfInt.Admissible ℓ u ∧ SpinHalfInt.Admissible ℓ v) := by
  rcases ha with rfl | hau
  · exact Or.inl rfl
  · exact Or.inr ⟨hau, hv⟩

private lemma pair_adm_zero_or_c {ℓ u v : SpinHalfInt} {b : ℂ}
    (hu : SpinHalfInt.Admissible ℓ u) (hb : b = 0 ∨ SpinHalfInt.Admissible ℓ v) :
    b = 0 ∨ (SpinHalfInt.Admissible ℓ u ∧ SpinHalfInt.Admissible ℓ v) := by
  rcases hb with rfl | hbv
  · exact Or.inl rfl
  · exact Or.inr ⟨hu, hbv⟩

private lemma coinc_mul_swsh_same {ℓ u v : SpinHalfInt} {c : ℂ}
    (hc : c = 0 ∨ (SpinHalfInt.Admissible ℓ u ∧ SpinHalfInt.Admissible ℓ v)) :
    c * (negOnePow (-v) * swsh u ℓ (-v) 0 0) =
      c * ((Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
        (if u = v then (1 : ℂ) else 0)) := by
  rcases hc with rfl | ⟨hu, hv⟩
  · simp
  · rw [swsh_zero_zero hu hv.neg, neg_neg]
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte, mul_one]
      calc c * (negOnePow (-u) * (negOnePow u *
            (Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ)))
          = c * ((negOnePow (-u) * negOnePow u) *
              (Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ)) := by ring
        _ = _ := by rw [negOnePow_neg_mul_self, one_mul]
    · simp [huv]

private lemma coinc_mul_swsh_shift {ℓ u v s' : SpinHalfInt} {c : ℂ}
    (hc : c = 0 ∨ (SpinHalfInt.Admissible ℓ u ∧ SpinHalfInt.Admissible ℓ v))
    (hsig : negOnePow (-v) = -negOnePow (-s')) :
    c * (negOnePow (-s') * swsh u ℓ (-v) 0 0) =
      c * (-(Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
        (if u = v then (1 : ℂ) else 0)) := by
  have h := coinc_mul_swsh_same hc
  rw [hsig] at h
  linear_combination -h

private lemma coinc_mul_swsh_shift4 {ℓ u v s' : SpinHalfInt} {a b : ℝ}
    (ha : 0 ≤ a)
    (hc : (Real.sqrt a : ℂ) * (Real.sqrt b : ℂ) = 0 ∨
      (SpinHalfInt.Admissible ℓ u ∧ SpinHalfInt.Admissible ℓ v))
    (hsig : negOnePow (-v) = -negOnePow (-s')) :
    (Real.sqrt (a * b) : ℂ) * (negOnePow (-s') * swsh u ℓ (-v) 0 0) =
      (Real.sqrt (a * b) : ℂ) * (-(Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
        (if u = v then (1 : ℂ) else 0)) := by
  have h := coinc_mul_swsh_shift hc hsig
  rw [← Complex.ofReal_mul, ← Real.sqrt_mul ha] at h
  exact h

private lemma coinc_diag_raise {ℓ s s' : SpinHalfInt} (hs : SpinHalfInt.Admissible ℓ s) :
    (Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1) *
        ((ℓ : ℝ) - (s' : ℝ)) * ((ℓ : ℝ) + (s' : ℝ) + 1)) : ℂ) *
      (if s + 1 = s' + 1 then (1 : ℂ) else 0) =
    (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1) : ℂ) *
      (if s = s' then (1 : ℂ) else 0) := by
  simp only [add_one_eq_add_one_iff]
  by_cases h : s = s'
  · subst h
    simp only [↓reduceIte, mul_one]
    have hprod :
        ((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1) *
            ((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1) =
          (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1)) *
            (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1)) := by ring
    rw [hprod, Real.sqrt_mul_self (raise_rad_nonneg_c hs)]
    simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_one]
  · simp [h]

private lemma coinc_diag_lower {ℓ s s' : SpinHalfInt} (hs : SpinHalfInt.Admissible ℓ s) :
    (Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1) *
        ((ℓ : ℝ) + (s' : ℝ)) * ((ℓ : ℝ) - (s' : ℝ) + 1)) : ℂ) *
      (if s - 1 = s' - 1 then (1 : ℂ) else 0) =
    (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1) : ℂ) *
      (if s = s' then (1 : ℂ) else 0) := by
  simp only [sub_one_eq_sub_one_iff]
  by_cases h : s = s'
  · subst h
    simp only [↓reduceIte, mul_one]
    have hprod :
        ((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1) *
            ((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1) =
          (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1)) *
            (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1)) := by ring
    rw [hprod, Real.sqrt_mul_self (lower_rad_nonneg_c hs)]
    simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_one]
  · simp [h]

private lemma coinc_off_add_two {ℓ s s' : SpinHalfInt} :
    (Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1) *
        ((ℓ : ℝ) + (s' : ℝ)) * ((ℓ : ℝ) - (s' : ℝ) + 1)) : ℂ) *
      (if s + 1 = s' - 1 then (1 : ℂ) else 0) =
    (Real.sqrt (((ℓ : ℝ) - (s : ℝ) - 1) * ((ℓ : ℝ) - (s : ℝ)) *
        ((ℓ : ℝ) + (s : ℝ) + 1) * ((ℓ : ℝ) + (s : ℝ) + 2)) : ℂ) *
      (if s + SpinHalfInt.ofInt 2 = s' then (1 : ℂ) else 0) := by
  simp only [add_one_eq_sub_one_iff]
  by_cases h : s + SpinHalfInt.ofInt 2 = s'
  · simp only [h, ↓reduceIte, mul_one, rad_raise_lower_eq_of_add_two h]
  · simp [h]

private lemma coinc_off_sub_two {ℓ s s' : SpinHalfInt} :
    (Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1) *
        ((ℓ : ℝ) - (s' : ℝ)) * ((ℓ : ℝ) + (s' : ℝ) + 1)) : ℂ) *
      (if s - 1 = s' + 1 then (1 : ℂ) else 0) =
    (Real.sqrt (((ℓ : ℝ) - (s' : ℝ) - 1) * ((ℓ : ℝ) - (s' : ℝ)) *
        ((ℓ : ℝ) + (s' : ℝ) + 1) * ((ℓ : ℝ) + (s' : ℝ) + 2)) : ℂ) *
      (if s = s' + SpinHalfInt.ofInt 2 then (1 : ℂ) else 0) := by
  simp only [sub_one_eq_add_one_iff]
  by_cases h : s = s' + SpinHalfInt.ofInt 2
  · rw [rad_lower_raise_eq_of_eq_add_two h]
  · simp [h]

private lemma coinc_off_add_one {ℓ s s' : SpinHalfInt} :
    (Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1)) : ℂ) *
      (if s - 1 = s' then (1 : ℂ) else 0) =
    (Real.sqrt (((ℓ : ℝ) - (s' : ℝ)) * ((ℓ : ℝ) + (s' : ℝ) + 1)) : ℂ) *
      (if s = s' + 1 then (1 : ℂ) else 0) := by
  simp only [sub_one_eq_iff_eq_add_one]
  by_cases h : s = s' + 1
  · rw [rad_lower_eq_of_eq_add_one h]
  · simp [h]

private lemma coinc_shifted_four {s s' ℓ : SpinHalfInt}
    (hs : SpinHalfInt.Admissible ℓ s) (hs' : SpinHalfInt.Admissible ℓ s') :
    ((Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1) *
        ((ℓ : ℝ) - (s' : ℝ)) * ((ℓ : ℝ) + (s' : ℝ) + 1)) : ℂ) *
      (negOnePow (-s') * swsh (s + 1) ℓ (-(s' + 1)) 0 0) =
    (Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1) *
        ((ℓ : ℝ) - (s' : ℝ)) * ((ℓ : ℝ) + (s' : ℝ) + 1)) : ℂ) *
      (-(Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
        (if s + 1 = s' + 1 then (1 : ℂ) else 0))) ∧
    ((Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1) *
        ((ℓ : ℝ) + (s' : ℝ)) * ((ℓ : ℝ) - (s' : ℝ) + 1)) : ℂ) *
      (negOnePow (-s') * swsh (s + 1) ℓ (-(s' - 1)) 0 0) =
    (Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1) *
        ((ℓ : ℝ) + (s' : ℝ)) * ((ℓ : ℝ) - (s' : ℝ) + 1)) : ℂ) *
      (-(Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
        (if s + 1 = s' - 1 then (1 : ℂ) else 0))) ∧
    ((Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1) *
        ((ℓ : ℝ) - (s' : ℝ)) * ((ℓ : ℝ) + (s' : ℝ) + 1)) : ℂ) *
      (negOnePow (-s') * swsh (s - 1) ℓ (-(s' + 1)) 0 0) =
    (Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1) *
        ((ℓ : ℝ) - (s' : ℝ)) * ((ℓ : ℝ) + (s' : ℝ) + 1)) : ℂ) *
      (-(Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
        (if s - 1 = s' + 1 then (1 : ℂ) else 0))) ∧
    ((Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1) *
        ((ℓ : ℝ) + (s' : ℝ)) * ((ℓ : ℝ) - (s' : ℝ) + 1)) : ℂ) *
      (negOnePow (-s') * swsh (s - 1) ℓ (-(s' - 1)) 0 0) =
    (Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1) *
        ((ℓ : ℝ) + (s' : ℝ)) * ((ℓ : ℝ) - (s' : ℝ) + 1)) : ℂ) *
      (-(Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
        (if s - 1 = s' - 1 then (1 : ℂ) else 0))) := by
  have hpp := coinc_mul_swsh_shift4 (raise_rad_nonneg_c hs)
    (prod_zero_or_adm_c (raise_zero_or_adm_c hs) (raise_zero_or_adm_c hs'))
    (negOnePow_neg_add_one s')
  have hpm := coinc_mul_swsh_shift4 (raise_rad_nonneg_c hs)
    (prod_zero_or_adm_c (raise_zero_or_adm_c hs) (lower_zero_or_adm_c hs'))
    (negOnePow_neg_sub_one s')
  have hmp := coinc_mul_swsh_shift4 (lower_rad_nonneg_c hs)
    (prod_zero_or_adm_c (lower_zero_or_adm_c hs) (raise_zero_or_adm_c hs'))
    (negOnePow_neg_add_one s')
  have hmm := coinc_mul_swsh_shift4 (lower_rad_nonneg_c hs)
    (prod_zero_or_adm_c (lower_zero_or_adm_c hs) (lower_zero_or_adm_c hs'))
    (negOnePow_neg_sub_one s')
  simp only [← mul_assoc] at hpp hpm hmp hmm
  rw [mul_assoc (Real.sqrt _ : ℂ),
    mul_assoc _ (-(Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ))] at hpp hpm hmp hmm
  exact ⟨hpp, hpm, hmp, hmm⟩

/-- Coincidence sum of spin-weighted spherical harmonics with polar derivatives $\partial_\theta$
acting on both factors, yielding Kronecker-delta contributions at $s' = s$ and $s' = s \pm 2$. -/
theorem swsh_coincidence_deriv_theta_both {s s' ℓ : SpinHalfInt}
    (hs : SpinHalfInt.Admissible ℓ s) (hs' : SpinHalfInt.Admissible ℓ s')
    (θ φ : ℝ) :
    ∑ m ∈ azimRange ℓ,
        deriv (fun t ↦ swsh s ℓ m t φ) θ * deriv (fun t' ↦ star (swsh s' ℓ m t' φ)) θ =
      (((2 * (ℓ : ℝ) + 1) / (16 * Real.pi) : ℝ) : ℂ) *
        (2 * (((ℓ : ℝ) ^ 2) + (ℓ : ℝ) - ((s : ℝ) ^ 2)) *
            (if s = s' then (1 : ℂ) else 0) -
          (Real.sqrt (((ℓ : ℝ) - (s : ℝ) - 1) * ((ℓ : ℝ) - (s : ℝ)) *
              ((ℓ : ℝ) + (s : ℝ) + 1) * ((ℓ : ℝ) + (s : ℝ) + 2)) : ℂ) *
            (if s + SpinHalfInt.ofInt 2 = s' then (1 : ℂ) else 0) -
          (Real.sqrt (((ℓ : ℝ) - (s' : ℝ) - 1) * ((ℓ : ℝ) - (s' : ℝ)) *
              ((ℓ : ℝ) + (s' : ℝ) + 1) * ((ℓ : ℝ) + (s' : ℝ) + 2)) : ℂ) *
            (if s = s' + SpinHalfInt.ofInt 2 then (1 : ℂ) else 0)) := by
  have h0 := swsh_addition_deriv_theta_both hs hs' θ φ θ φ
  rw [eulerAngles_self] at h0
  have h := coinc_cancel_phase s' h0
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
  obtain ⟨hpp, hpm, hmp, hmm⟩ := coinc_shifted_four hs hs'
  rw [show -s' - 1 = -(s' + 1) by ext; simp; ring,
    show -s' + 1 = -(s' - 1) by ext; simp; ring] at h
  rw [h,
    show negOnePow (-s') *
        (-(1 / 4 : ℂ) * (Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
          ((Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1) *
              ((ℓ : ℝ) - (s' : ℝ)) * ((ℓ : ℝ) + (s' : ℝ) + 1)) : ℂ) *
              swsh (s + 1) ℓ (-(s' + 1)) 0 0 -
            (Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1) *
              ((ℓ : ℝ) + (s' : ℝ)) * ((ℓ : ℝ) - (s' : ℝ) + 1)) : ℂ) *
              swsh (s + 1) ℓ (-(s' - 1)) 0 0 -
            (Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1) *
              ((ℓ : ℝ) - (s' : ℝ)) * ((ℓ : ℝ) + (s' : ℝ) + 1)) : ℂ) *
              swsh (s - 1) ℓ (-(s' + 1)) 0 0 +
            (Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1) *
              ((ℓ : ℝ) + (s' : ℝ)) * ((ℓ : ℝ) - (s' : ℝ) + 1)) : ℂ) *
              swsh (s - 1) ℓ (-(s' - 1)) 0 0)) =
      -(1 / 4 : ℂ) * (Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
        ((Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1) *
            ((ℓ : ℝ) - (s' : ℝ)) * ((ℓ : ℝ) + (s' : ℝ) + 1)) : ℂ) *
            (negOnePow (-s') * swsh (s + 1) ℓ (-(s' + 1)) 0 0) -
          (Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1) *
            ((ℓ : ℝ) + (s' : ℝ)) * ((ℓ : ℝ) - (s' : ℝ) + 1)) : ℂ) *
            (negOnePow (-s') * swsh (s + 1) ℓ (-(s' - 1)) 0 0) -
          (Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1) *
            ((ℓ : ℝ) - (s' : ℝ)) * ((ℓ : ℝ) + (s' : ℝ) + 1)) : ℂ) *
            (negOnePow (-s') * swsh (s - 1) ℓ (-(s' + 1)) 0 0) +
          (Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1) *
            ((ℓ : ℝ) + (s' : ℝ)) * ((ℓ : ℝ) - (s' : ℝ) + 1)) : ℂ) *
            (negOnePow (-s') * swsh (s - 1) ℓ (-(s' - 1)) 0 0)) by ring]
  rw [hpp, hpm, hmp, hmm]
  rw [show -(1 / 4 : ℂ) * (Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
      ((Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1) *
          ((ℓ : ℝ) - (s' : ℝ)) * ((ℓ : ℝ) + (s' : ℝ) + 1)) : ℂ) *
          (-(Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
            (if s + 1 = s' + 1 then (1 : ℂ) else 0)) -
        (Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1) *
          ((ℓ : ℝ) + (s' : ℝ)) * ((ℓ : ℝ) - (s' : ℝ) + 1)) : ℂ) *
          (-(Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
            (if s + 1 = s' - 1 then (1 : ℂ) else 0)) -
        (Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1) *
          ((ℓ : ℝ) - (s' : ℝ)) * ((ℓ : ℝ) + (s' : ℝ) + 1)) : ℂ) *
          (-(Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
            (if s - 1 = s' + 1 then (1 : ℂ) else 0)) +
        (Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1) *
          ((ℓ : ℝ) + (s' : ℝ)) * ((ℓ : ℝ) - (s' : ℝ) + 1)) : ℂ) *
          (-(Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
            (if s - 1 = s' - 1 then (1 : ℂ) else 0))) =
    (1 / 4 : ℂ) *
      ((Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
        (Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ)) *
      ((Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1) *
          ((ℓ : ℝ) - (s' : ℝ)) * ((ℓ : ℝ) + (s' : ℝ) + 1)) : ℂ) *
          (if s + 1 = s' + 1 then (1 : ℂ) else 0) +
        (Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1) *
          ((ℓ : ℝ) + (s' : ℝ)) * ((ℓ : ℝ) - (s' : ℝ) + 1)) : ℂ) *
          (if s - 1 = s' - 1 then (1 : ℂ) else 0) -
        (Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1) *
          ((ℓ : ℝ) + (s' : ℝ)) * ((ℓ : ℝ) - (s' : ℝ) + 1)) : ℂ) *
          (if s + 1 = s' - 1 then (1 : ℂ) else 0) -
        (Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1) *
          ((ℓ : ℝ) - (s' : ℝ)) * ((ℓ : ℝ) + (s' : ℝ) + 1)) : ℂ) *
          (if s - 1 = s' + 1 then (1 : ℂ) else 0)) by ring]
  rw [c_ell_mul_self ℓ hs.nonneg, coinc_diag_raise hs, coinc_diag_lower hs,
    coinc_off_add_two, coinc_off_sub_two]
  simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_one]
  ring

/-- Coincidence sum of spin-weighted spherical harmonics weighted quadratically by $m^2$,
yielding Kronecker-delta contributions at $s' = s$, $s' = s \pm 1$, and $s' = s \pm 2$. -/
theorem swsh_coincidence_mul_m_sq {s s' ℓ : SpinHalfInt}
    (hs : SpinHalfInt.Admissible ℓ s) (hs' : SpinHalfInt.Admissible ℓ s')
    (θ φ : ℝ) :
    ∑ m ∈ azimRange ℓ,
        ((m : ℂ) ^ 2) * swsh s ℓ m θ φ * star (swsh s' ℓ m θ φ) =
      (((2 * (ℓ : ℝ) + 1) / (4 * Real.pi) : ℝ) : ℂ) *
        ((((1 / 2 : ℂ) * (((ℓ : ℝ) ^ 2) + (ℓ : ℝ) - ((s : ℝ) ^ 2)) *
              ((Real.sin θ : ℂ) ^ 2) +
            ((s : ℂ) ^ 2) * ((Real.cos θ : ℂ) ^ 2)) *
            (if s = s' then (1 : ℂ) else 0)) +
          (1 / 4 : ℂ) * ((Real.sin θ : ℂ) ^ 2) *
            ((Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1) *
                ((ℓ : ℝ) + (s' : ℝ)) * ((ℓ : ℝ) - (s' : ℝ) + 1)) : ℂ) *
                (if s + 1 = s' - 1 then (1 : ℂ) else 0) +
              (Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1) *
                ((ℓ : ℝ) - (s' : ℝ)) * ((ℓ : ℝ) + (s' : ℝ) + 1)) : ℂ) *
                (if s - 1 = s' + 1 then (1 : ℂ) else 0)) -
          (1 / 2 : ℂ) * (Real.sin θ : ℂ) * (Real.cos θ : ℂ) *
            ((2 * (s' : ℂ) + 1) *
                (Real.sqrt (((ℓ : ℝ) - (s' : ℝ)) * ((ℓ : ℝ) + (s' : ℝ) + 1)) : ℂ) *
                (if s = s' + 1 then (1 : ℂ) else 0) +
              (2 * (s : ℂ) + 1) *
                (Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1)) : ℂ) *
                (if s + 1 = s' then (1 : ℂ) else 0))) := by
  have h0 := swsh_addition_mul_m_sq hs hs' θ φ θ φ
  rw [eulerAngles_self] at h0
  have h := coinc_cancel_phase s' h0
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
  obtain ⟨hpp, hpm, hmp, hmm⟩ := coinc_shifted_four hs hs'
  have hp0 := coinc_mul_swsh_same (pair_zero_or_adm_c (raise_zero_or_adm_c hs) hs')
  have hm0 := coinc_mul_swsh_same (pair_zero_or_adm_c (lower_zero_or_adm_c hs) hs')
  have h0p := coinc_mul_swsh_shift (pair_adm_zero_or_c hs (raise_zero_or_adm_c hs'))
    (negOnePow_neg_add_one s')
  have h0m := coinc_mul_swsh_shift (pair_adm_zero_or_c hs (lower_zero_or_adm_c hs'))
    (negOnePow_neg_sub_one s')
  have h00 := coinc_swsh_term (u := s) hs'
  rw [show -s' - 1 = -(s' + 1) by ext; simp; ring,
    show -s' + 1 = -(s' - 1) by ext; simp; ring] at h
  rw [h,
    show negOnePow (-s') *
        (-(Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
          ((1 / 4 : ℂ) * (Real.sin θ : ℂ) * (Real.sin θ : ℂ) *
              ((Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1) *
                  ((ℓ : ℝ) - (s' : ℝ)) * ((ℓ : ℝ) + (s' : ℝ) + 1)) : ℂ) *
                  swsh (s + 1) ℓ (-(s' + 1)) 0 0 +
                (Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1) *
                  ((ℓ : ℝ) + (s' : ℝ)) * ((ℓ : ℝ) - (s' : ℝ) + 1)) : ℂ) *
                  swsh (s + 1) ℓ (-(s' - 1)) 0 0 +
                (Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1) *
                  ((ℓ : ℝ) - (s' : ℝ)) * ((ℓ : ℝ) + (s' : ℝ) + 1)) : ℂ) *
                  swsh (s - 1) ℓ (-(s' + 1)) 0 0 +
                (Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1) *
                  ((ℓ : ℝ) + (s' : ℝ)) * ((ℓ : ℝ) - (s' : ℝ) + 1)) : ℂ) *
                  swsh (s - 1) ℓ (-(s' - 1)) 0 0) +
            ((s' : ℂ) / 2) * (Real.sin θ : ℂ) * (Real.cos θ : ℂ) *
              ((Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1)) : ℂ) *
                  swsh (s + 1) ℓ (-s') 0 0 +
                (Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1)) : ℂ) *
                  swsh (s - 1) ℓ (-s') 0 0) -
            ((s : ℂ) / 2) * (Real.cos θ : ℂ) * (Real.sin θ : ℂ) *
              ((Real.sqrt (((ℓ : ℝ) - (s' : ℝ)) * ((ℓ : ℝ) + (s' : ℝ) + 1)) : ℂ) *
                  swsh s ℓ (-(s' + 1)) 0 0 +
                (Real.sqrt (((ℓ : ℝ) + (s' : ℝ)) * ((ℓ : ℝ) - (s' : ℝ) + 1)) : ℂ) *
                  swsh s ℓ (-(s' - 1)) 0 0) -
            (s : ℂ) * (s' : ℂ) * swsh s ℓ (-s') 0 0 * (Real.cos θ : ℂ) * (Real.cos θ : ℂ))) =
      -(Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
        ((1 / 4 : ℂ) * (Real.sin θ : ℂ) * (Real.sin θ : ℂ) *
            ((Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1) *
                ((ℓ : ℝ) - (s' : ℝ)) * ((ℓ : ℝ) + (s' : ℝ) + 1)) : ℂ) *
                (negOnePow (-s') * swsh (s + 1) ℓ (-(s' + 1)) 0 0) +
              (Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1) *
                ((ℓ : ℝ) + (s' : ℝ)) * ((ℓ : ℝ) - (s' : ℝ) + 1)) : ℂ) *
                (negOnePow (-s') * swsh (s + 1) ℓ (-(s' - 1)) 0 0) +
              (Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1) *
                ((ℓ : ℝ) - (s' : ℝ)) * ((ℓ : ℝ) + (s' : ℝ) + 1)) : ℂ) *
                (negOnePow (-s') * swsh (s - 1) ℓ (-(s' + 1)) 0 0) +
              (Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1) *
                ((ℓ : ℝ) + (s' : ℝ)) * ((ℓ : ℝ) - (s' : ℝ) + 1)) : ℂ) *
                (negOnePow (-s') * swsh (s - 1) ℓ (-(s' - 1)) 0 0)) +
          ((s' : ℂ) / 2) * (Real.sin θ : ℂ) * (Real.cos θ : ℂ) *
            ((Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1)) : ℂ) *
                (negOnePow (-s') * swsh (s + 1) ℓ (-s') 0 0) +
              (Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1)) : ℂ) *
                (negOnePow (-s') * swsh (s - 1) ℓ (-s') 0 0)) -
          ((s : ℂ) / 2) * (Real.cos θ : ℂ) * (Real.sin θ : ℂ) *
            ((Real.sqrt (((ℓ : ℝ) - (s' : ℝ)) * ((ℓ : ℝ) + (s' : ℝ) + 1)) : ℂ) *
                (negOnePow (-s') * swsh s ℓ (-(s' + 1)) 0 0) +
              (Real.sqrt (((ℓ : ℝ) + (s' : ℝ)) * ((ℓ : ℝ) - (s' : ℝ) + 1)) : ℂ) *
                (negOnePow (-s') * swsh s ℓ (-(s' - 1)) 0 0)) -
          (s : ℂ) * (s' : ℂ) * (negOnePow (-s') * swsh s ℓ (-s') 0 0) *
            (Real.cos θ : ℂ) * (Real.cos θ : ℂ)) by ring]
  rw [hpp, hpm, hmp, hmm, hp0, hm0, h0p, h0m, h00]
  have hc1 :
      (Real.sqrt (((ℓ : ℝ) + (s' : ℝ)) * ((ℓ : ℝ) - (s' : ℝ) + 1)) : ℂ) *
        (if s = s' - 1 then (1 : ℂ) else 0) =
      (Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1)) : ℂ) *
        (if s + 1 = s' then (1 : ℂ) else 0) := by
    simp only [eq_sub_iff_add_eq]
    by_cases h1 : s + 1 = s'
    · subst h1
      simp only [↓reduceIte, mul_one, SpinHalfInt.coe_add, SpinHalfInt.coe_one]
      congr 2; ring
    · simp [h1]
  have hs0 : (s : ℂ) * (s' : ℂ) * (if s = s' then (1 : ℂ) else 0) =
      ((s : ℂ) ^ 2) * (if s = s' then (1 : ℂ) else 0) := by
    by_cases h0 : s = s'
    · subst h0; simp; ring
    · simp [h0]
  have hs1a : (s' : ℂ) * (if s + 1 = s' then (1 : ℂ) else 0) =
      ((s : ℂ) + 1) * (if s + 1 = s' then (1 : ℂ) else 0) := by
    by_cases h1 : s + 1 = s'
    · subst h1; simp [SpinHalfInt.coe_add, SpinHalfInt.coe_one]
    · simp [h1]
  have hs1b : (s : ℂ) * (if s = s' + 1 then (1 : ℂ) else 0) =
      ((s' : ℂ) + 1) * (if s = s' + 1 then (1 : ℂ) else 0) := by
    by_cases h1 : s = s' + 1
    · subst h1; simp [SpinHalfInt.coe_add, SpinHalfInt.coe_one]
    · simp [h1]
  rw [show -(Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
      ((1 / 4 : ℂ) * (Real.sin θ : ℂ) * (Real.sin θ : ℂ) *
          ((Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1) *
              ((ℓ : ℝ) - (s' : ℝ)) * ((ℓ : ℝ) + (s' : ℝ) + 1)) : ℂ) *
              (-(Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
                (if s + 1 = s' + 1 then (1 : ℂ) else 0)) +
            (Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1) *
              ((ℓ : ℝ) + (s' : ℝ)) * ((ℓ : ℝ) - (s' : ℝ) + 1)) : ℂ) *
              (-(Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
                (if s + 1 = s' - 1 then (1 : ℂ) else 0)) +
            (Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1) *
              ((ℓ : ℝ) - (s' : ℝ)) * ((ℓ : ℝ) + (s' : ℝ) + 1)) : ℂ) *
              (-(Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
                (if s - 1 = s' + 1 then (1 : ℂ) else 0)) +
            (Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1) *
              ((ℓ : ℝ) + (s' : ℝ)) * ((ℓ : ℝ) - (s' : ℝ) + 1)) : ℂ) *
              (-(Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
                (if s - 1 = s' - 1 then (1 : ℂ) else 0))) +
        ((s' : ℂ) / 2) * (Real.sin θ : ℂ) * (Real.cos θ : ℂ) *
          ((Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1)) : ℂ) *
              ((Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
                (if s + 1 = s' then (1 : ℂ) else 0)) +
            (Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1)) : ℂ) *
              ((Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
                (if s - 1 = s' then (1 : ℂ) else 0))) -
        ((s : ℂ) / 2) * (Real.cos θ : ℂ) * (Real.sin θ : ℂ) *
          ((Real.sqrt (((ℓ : ℝ) - (s' : ℝ)) * ((ℓ : ℝ) + (s' : ℝ) + 1)) : ℂ) *
              (-(Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
                (if s = s' + 1 then (1 : ℂ) else 0)) +
            (Real.sqrt (((ℓ : ℝ) + (s' : ℝ)) * ((ℓ : ℝ) - (s' : ℝ) + 1)) : ℂ) *
              (-(Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
                (if s = s' - 1 then (1 : ℂ) else 0))) -
        (s : ℂ) * (s' : ℂ) *
          ((Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
            (if s = s' then (1 : ℂ) else 0)) * (Real.cos θ : ℂ) * (Real.cos θ : ℂ)) =
    ((Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
      (Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ)) *
    ((1 / 4 : ℂ) * ((Real.sin θ : ℂ) ^ 2) *
        ((Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1) *
            ((ℓ : ℝ) - (s' : ℝ)) * ((ℓ : ℝ) + (s' : ℝ) + 1)) : ℂ) *
            (if s + 1 = s' + 1 then (1 : ℂ) else 0) +
          (Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1) *
            ((ℓ : ℝ) + (s' : ℝ)) * ((ℓ : ℝ) - (s' : ℝ) + 1)) : ℂ) *
            (if s - 1 = s' - 1 then (1 : ℂ) else 0) +
          (Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1) *
            ((ℓ : ℝ) + (s' : ℝ)) * ((ℓ : ℝ) - (s' : ℝ) + 1)) : ℂ) *
            (if s + 1 = s' - 1 then (1 : ℂ) else 0) +
          (Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1) *
            ((ℓ : ℝ) - (s' : ℝ)) * ((ℓ : ℝ) + (s' : ℝ) + 1)) : ℂ) *
            (if s - 1 = s' + 1 then (1 : ℂ) else 0)) -
      (1 / 2 : ℂ) * (Real.sin θ : ℂ) * (Real.cos θ : ℂ) *
        ((s' : ℂ) * (Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1)) : ℂ) *
            (if s + 1 = s' then (1 : ℂ) else 0) +
          (s' : ℂ) * ((Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1)) : ℂ) *
            (if s - 1 = s' then (1 : ℂ) else 0)) +
          (s : ℂ) * (Real.sqrt (((ℓ : ℝ) - (s' : ℝ)) * ((ℓ : ℝ) + (s' : ℝ) + 1)) : ℂ) *
            (if s = s' + 1 then (1 : ℂ) else 0) +
          (s : ℂ) * ((Real.sqrt (((ℓ : ℝ) + (s' : ℝ)) * ((ℓ : ℝ) - (s' : ℝ) + 1)) : ℂ) *
            (if s = s' - 1 then (1 : ℂ) else 0))) +
      (s : ℂ) * (s' : ℂ) * (if s = s' then (1 : ℂ) else 0) * ((Real.cos θ : ℂ) ^ 2)) by ring]
  rw [c_ell_mul_self ℓ hs.nonneg, coinc_diag_raise hs, coinc_diag_lower hs,
    coinc_off_add_two, coinc_off_sub_two, coinc_off_add_one, hc1]
  simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_one]
  linear_combination
    (((2 * (ℓ : ℂ) + 1) / (4 * (Real.pi : ℂ))) * ((Real.cos θ : ℂ) ^ 2)) * hs0 -
    ((1 / 2 : ℂ) * ((2 * (ℓ : ℂ) + 1) / (4 * (Real.pi : ℂ))) * (Real.sin θ : ℂ) *
      (Real.cos θ : ℂ) * (Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1)) : ℂ)) *
      hs1a -
    ((1 / 2 : ℂ) * ((2 * (ℓ : ℂ) + 1) / (4 * (Real.pi : ℂ))) * (Real.sin θ : ℂ) *
      (Real.cos θ : ℂ) * (Real.sqrt (((ℓ : ℝ) - (s' : ℝ)) * ((ℓ : ℝ) + (s' : ℝ) + 1)) : ℂ)) *
      hs1b

/-- Coincidence sum of spin-weighted spherical harmonics weighted by $m\,\partial_\theta$ on the
first factor, yielding Kronecker-delta contributions at $s' = s$, $s' = s \pm 1$, and
$s' = s \pm 2$. -/
theorem swsh_coincidence_mul_m_deriv_theta {s s' ℓ : SpinHalfInt}
    (hs : SpinHalfInt.Admissible ℓ s) (hs' : SpinHalfInt.Admissible ℓ s')
    (θ φ : ℝ) :
    ∑ m ∈ azimRange ℓ,
        (m : ℂ) * deriv (fun t ↦ swsh s ℓ m t φ) θ * star (swsh s' ℓ m θ φ) =
      (((2 * (ℓ : ℝ) + 1) / (16 * Real.pi) : ℝ) : ℂ) *
        ((2 * (s : ℂ) * (if s = s' then (1 : ℂ) else 0) +
            (Real.sqrt (((ℓ : ℝ) - (s' : ℝ) - 1) * ((ℓ : ℝ) - (s' : ℝ)) *
                ((ℓ : ℝ) + (s' : ℝ) + 1) * ((ℓ : ℝ) + (s' : ℝ) + 2)) : ℂ) *
              (if s = s' + SpinHalfInt.ofInt 2 then (1 : ℂ) else 0) -
            (Real.sqrt (((ℓ : ℝ) - (s : ℝ) - 1) * ((ℓ : ℝ) - (s : ℝ)) *
                ((ℓ : ℝ) + (s : ℝ) + 1) * ((ℓ : ℝ) + (s : ℝ) + 2)) : ℂ) *
              (if s + SpinHalfInt.ofInt 2 = s' then (1 : ℂ) else 0)) * (Real.sin θ : ℂ) +
          2 * (s' : ℂ) *
            ((Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1)) : ℂ) *
                (if s + 1 = s' then (1 : ℂ) else 0) -
              (Real.sqrt (((ℓ : ℝ) - (s' : ℝ)) * ((ℓ : ℝ) + (s' : ℝ) + 1)) : ℂ) *
                (if s = s' + 1 then (1 : ℂ) else 0)) * (Real.cos θ : ℂ)) := by
  have h0 := swsh_addition_mul_m_deriv_theta hs hs' θ φ θ φ
  rw [eulerAngles_self] at h0
  have h := coinc_cancel_phase s' h0
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
  obtain ⟨hpp, hpm, hmp, hmm⟩ := coinc_shifted_four hs hs'
  have hp0 := coinc_mul_swsh_same (pair_zero_or_adm_c (raise_zero_or_adm_c hs) hs')
  have hm0 := coinc_mul_swsh_same (pair_zero_or_adm_c (lower_zero_or_adm_c hs) hs')
  rw [show -s' - 1 = -(s' + 1) by ext; simp; ring,
    show -s' + 1 = -(s' - 1) by ext; simp; ring] at h
  rw [h,
    show negOnePow (-s') *
        ((1 / 4 : ℂ) * (Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
          (((Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1) *
                ((ℓ : ℝ) - (s' : ℝ)) * ((ℓ : ℝ) + (s' : ℝ) + 1)) : ℂ) *
                swsh (s + 1) ℓ (-(s' + 1)) 0 0 -
              (Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1) *
                ((ℓ : ℝ) - (s' : ℝ)) * ((ℓ : ℝ) + (s' : ℝ) + 1)) : ℂ) *
                swsh (s - 1) ℓ (-(s' + 1)) 0 0 +
              (Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1) *
                ((ℓ : ℝ) + (s' : ℝ)) * ((ℓ : ℝ) - (s' : ℝ) + 1)) : ℂ) *
                swsh (s + 1) ℓ (-(s' - 1)) 0 0 -
              (Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1) *
                ((ℓ : ℝ) + (s' : ℝ)) * ((ℓ : ℝ) - (s' : ℝ) + 1)) : ℂ) *
                swsh (s - 1) ℓ (-(s' - 1)) 0 0) * (Real.sin θ : ℂ) +
            2 * (s' : ℂ) *
              ((Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1)) : ℂ) *
                  swsh (s + 1) ℓ (-s') 0 0 -
                (Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1)) : ℂ) *
                  swsh (s - 1) ℓ (-s') 0 0) * (Real.cos θ : ℂ))) =
      (1 / 4 : ℂ) * (Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
        (((Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1) *
              ((ℓ : ℝ) - (s' : ℝ)) * ((ℓ : ℝ) + (s' : ℝ) + 1)) : ℂ) *
              (negOnePow (-s') * swsh (s + 1) ℓ (-(s' + 1)) 0 0) -
            (Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1) *
              ((ℓ : ℝ) - (s' : ℝ)) * ((ℓ : ℝ) + (s' : ℝ) + 1)) : ℂ) *
              (negOnePow (-s') * swsh (s - 1) ℓ (-(s' + 1)) 0 0) +
            (Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1) *
              ((ℓ : ℝ) + (s' : ℝ)) * ((ℓ : ℝ) - (s' : ℝ) + 1)) : ℂ) *
              (negOnePow (-s') * swsh (s + 1) ℓ (-(s' - 1)) 0 0) -
            (Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1) *
              ((ℓ : ℝ) + (s' : ℝ)) * ((ℓ : ℝ) - (s' : ℝ) + 1)) : ℂ) *
              (negOnePow (-s') * swsh (s - 1) ℓ (-(s' - 1)) 0 0)) * (Real.sin θ : ℂ) +
          2 * (s' : ℂ) *
            ((Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1)) : ℂ) *
                (negOnePow (-s') * swsh (s + 1) ℓ (-s') 0 0) -
              (Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1)) : ℂ) *
                (negOnePow (-s') * swsh (s - 1) ℓ (-s') 0 0)) * (Real.cos θ : ℂ)) by ring]
  rw [hpp, hmp, hpm, hmm, hp0, hm0]
  rw [show (1 / 4 : ℂ) * (Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
      (((Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1) *
            ((ℓ : ℝ) - (s' : ℝ)) * ((ℓ : ℝ) + (s' : ℝ) + 1)) : ℂ) *
            (-(Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
              (if s + 1 = s' + 1 then (1 : ℂ) else 0)) -
          (Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1) *
            ((ℓ : ℝ) - (s' : ℝ)) * ((ℓ : ℝ) + (s' : ℝ) + 1)) : ℂ) *
            (-(Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
              (if s - 1 = s' + 1 then (1 : ℂ) else 0)) +
          (Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1) *
            ((ℓ : ℝ) + (s' : ℝ)) * ((ℓ : ℝ) - (s' : ℝ) + 1)) : ℂ) *
            (-(Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
              (if s + 1 = s' - 1 then (1 : ℂ) else 0)) -
          (Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1) *
            ((ℓ : ℝ) + (s' : ℝ)) * ((ℓ : ℝ) - (s' : ℝ) + 1)) : ℂ) *
            (-(Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
              (if s - 1 = s' - 1 then (1 : ℂ) else 0))) * (Real.sin θ : ℂ) +
        2 * (s' : ℂ) *
          ((Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1)) : ℂ) *
              ((Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
                (if s + 1 = s' then (1 : ℂ) else 0)) -
            (Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1)) : ℂ) *
              ((Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
                (if s - 1 = s' then (1 : ℂ) else 0))) * (Real.cos θ : ℂ)) =
    (1 / 4 : ℂ) *
      ((Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
        (Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ)) *
      (((Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1) *
            ((ℓ : ℝ) + (s' : ℝ)) * ((ℓ : ℝ) - (s' : ℝ) + 1)) : ℂ) *
            (if s - 1 = s' - 1 then (1 : ℂ) else 0) -
          (Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1) *
            ((ℓ : ℝ) - (s' : ℝ)) * ((ℓ : ℝ) + (s' : ℝ) + 1)) : ℂ) *
            (if s + 1 = s' + 1 then (1 : ℂ) else 0) +
          (Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1) *
            ((ℓ : ℝ) - (s' : ℝ)) * ((ℓ : ℝ) + (s' : ℝ) + 1)) : ℂ) *
            (if s - 1 = s' + 1 then (1 : ℂ) else 0) -
          (Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1) *
            ((ℓ : ℝ) + (s' : ℝ)) * ((ℓ : ℝ) - (s' : ℝ) + 1)) : ℂ) *
            (if s + 1 = s' - 1 then (1 : ℂ) else 0)) * (Real.sin θ : ℂ) +
        2 * (s' : ℂ) *
          ((Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1)) : ℂ) *
              (if s + 1 = s' then (1 : ℂ) else 0) -
            (Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1)) : ℂ) *
              (if s - 1 = s' then (1 : ℂ) else 0)) * (Real.cos θ : ℂ)) by ring]
  rw [c_ell_mul_self ℓ hs.nonneg, coinc_diag_raise hs, coinc_diag_lower hs,
    coinc_off_add_two, coinc_off_sub_two, coinc_off_add_one]
  simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_one]
  ring

-- ## Corollary 11: Equal-spin coincidence theorems (`s' = s`)

/-- Equal-spin coincidence sum $\sum_{m=-\ell}^\ell (\partial_\theta\,{}_s Y_\ell^m(\theta,\phi))
\,{}_s Y_\ell^{m*}(\theta,\phi) = 0$. -/
theorem swsh_same_spin_deriv_theta {s ℓ : SpinHalfInt}
    (hs : SpinHalfInt.Admissible ℓ s) (θ φ : ℝ) :
    ∑ m ∈ azimRange ℓ,
        deriv (fun t ↦ swsh s ℓ m t φ) θ * star (swsh s ℓ m θ φ) = 0 := by
  rw [swsh_coincidence_deriv_theta hs hs θ φ]
  have h1 : ¬(s + 1 = s) := by
    intro h; have ht := congrArg SpinHalfInt.twice h; change s.twice + 2 = s.twice at ht; omega
  have h2 : ¬(s = s + 1) := fun h ↦ h1 h.symm
  simp [h1, h2]

/-- Complex form of the equal-spin azimuthal-weighted coincidence sum
$\sum_{m=-\ell}^\ell m\,{}_s Y_\ell^m(\theta,\phi)\,{}_s Y_\ell^{m*}(\theta,\phi) =
-\frac{(2\ell+1)s}{4\pi}\cos\theta$. -/
theorem swsh_same_spin_mul_m_complex {s ℓ : SpinHalfInt}
    (hs : SpinHalfInt.Admissible ℓ s) (θ φ : ℝ) :
    ∑ m ∈ azimRange ℓ,
        (m : ℂ) * (swsh s ℓ m θ φ * star (swsh s ℓ m θ φ)) =
      -((((2 * (ℓ : ℝ) + 1) * (s : ℝ)) / (4 * Real.pi) : ℝ) : ℂ) * (Real.cos θ : ℂ) := by
  have h := swsh_coincidence_mul_m hs hs θ φ
  have h1 : ¬(s + 1 = s) := by
    intro h; have ht := congrArg SpinHalfInt.twice h; change s.twice + 2 = s.twice at ht; omega
  have h2 : ¬(s = s + 1) := fun h ↦ h1 h.symm
  simp only [h1, h2, ↓reduceIte, mul_zero, add_zero, zero_mul, zero_sub, mul_one] at h
  calc ∑ m ∈ azimRange ℓ, (m : ℂ) * (swsh s ℓ m θ φ * star (swsh s ℓ m θ φ))
      = ∑ m ∈ azimRange ℓ, (m : ℂ) * swsh s ℓ m θ φ * star (swsh s ℓ m θ φ) := by
          refine Finset.sum_congr rfl fun m _ ↦ by ring
    _ = _ := by
          rw [h]
          simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add,
            Complex.ofReal_ofNat, Complex.ofReal_one]
          ring

/-- Real squared-modulus form of the equal-spin azimuthal-weighted coincidence sum
$\sum_{m=-\ell}^\ell m\,\lvert{}_s Y_\ell^m(\theta,\phi)\rvert^2 =
-\frac{(2\ell+1)s}{4\pi}\cos\theta$. -/
theorem swsh_same_spin_mul_m {s ℓ : SpinHalfInt}
    (hs : SpinHalfInt.Admissible ℓ s) (θ φ : ℝ) :
    ∑ m ∈ azimRange ℓ, (m : ℝ) * Complex.normSq (swsh s ℓ m θ φ) =
      -((2 * (ℓ : ℝ) + 1) * (s : ℝ)) / (4 * Real.pi) * Real.cos θ := by
  have h := swsh_same_spin_mul_m_complex hs θ φ
  have hmul : ∀ z : ℂ, z * star z = ((Complex.normSq z : ℝ) : ℂ) := fun z ↦ by
    rw [Complex.star_def, Complex.mul_conj]
  simp only [hmul, ← Complex.ofReal_mul, ← Complex.ofReal_sum, ← Complex.ofReal_neg] at h
  rw [Complex.ofReal_injective h]
  ring

/-- Equal-spin polar-derivative squared-modulus sum
$\sum_{m=-\ell}^\ell \lvert\partial_\theta\,{}_s Y_\ell^m(\theta,\phi)\rvert^2 =
\frac{2\ell+1}{8\pi}(\ell^2 + \ell - s^2)$. -/
theorem swsh_same_spin_deriv_theta_sq {s ℓ : SpinHalfInt}
    (hs : SpinHalfInt.Admissible ℓ s) (θ φ : ℝ) :
    ∑ m ∈ azimRange ℓ, Complex.normSq (deriv (fun t ↦ swsh s ℓ m t φ) θ) =
      ((2 * (ℓ : ℝ) + 1) / (8 * Real.pi)) * (((ℓ : ℝ) ^ 2) + (ℓ : ℝ) - ((s : ℝ) ^ 2)) := by
  have h := swsh_coincidence_deriv_theta_both hs hs θ φ
  have h1 : ¬(s + SpinHalfInt.ofInt 2 = s) := by
    intro h; have ht := congrArg SpinHalfInt.twice h; change s.twice + 4 = s.twice at ht; omega
  have h2 : ¬(s = s + SpinHalfInt.ofInt 2) := fun h ↦ h1 h.symm
  simp only [h1, h2, ↓reduceIte, mul_one, mul_zero, sub_zero] at h
  have hd : ∀ m : SpinHalfInt,
      deriv (fun t ↦ star (swsh s ℓ m t φ)) θ = star (deriv (fun t ↦ swsh s ℓ m t φ) θ) :=
    fun m ↦ deriv_star_swsh_theta s ℓ m θ φ
  have hmul : ∀ z : ℂ, z * star z = ((Complex.normSq z : ℝ) : ℂ) := fun z ↦ by
    rw [Complex.star_def, Complex.mul_conj]
  simp only [hd, hmul, ← Complex.ofReal_sum, ← Complex.ofReal_pow, ← Complex.ofReal_add,
    ← Complex.ofReal_sub, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul] at h
  rw [Complex.ofReal_injective h]
  ring

/-- Equal-spin quadratic azimuthal-weighted coincidence sum
$\sum_{m=-\ell}^\ell m^2\,\lvert{}_s Y_\ell^m(\theta,\phi)\rvert^2 =
\frac{2\ell+1}{8\pi}[(\ell^2 + \ell - s^2)\sin^2\theta + 2s^2\cos^2\theta]$. -/
theorem swsh_same_spin_mul_m_sq {s ℓ : SpinHalfInt}
    (hs : SpinHalfInt.Admissible ℓ s) (θ φ : ℝ) :
    ∑ m ∈ azimRange ℓ, ((m : ℝ) ^ 2) * Complex.normSq (swsh s ℓ m θ φ) =
      ((2 * (ℓ : ℝ) + 1) / (8 * Real.pi)) *
        ((((ℓ : ℝ) ^ 2) + (ℓ : ℝ) - ((s : ℝ) ^ 2)) * (Real.sin θ ^ 2) +
          2 * ((s : ℝ) ^ 2) * (Real.cos θ ^ 2)) := by
  have h := swsh_coincidence_mul_m_sq hs hs θ φ
  have h1 : ¬(s + 1 = s - 1) := by
    intro h; have ht := congrArg SpinHalfInt.twice h
    change s.twice + 2 = s.twice - 2 at ht; omega
  have h2 : ¬(s - 1 = s + 1) := fun h ↦ h1 h.symm
  have h3 : ¬(s = s + 1) := by
    intro h; have ht := congrArg SpinHalfInt.twice h; change s.twice = s.twice + 2 at ht; omega
  have h4 : ¬(s + 1 = s) := fun h ↦ h3 h.symm
  simp only [h1, h2, h3, h4, ↓reduceIte, mul_one, mul_zero, add_zero, sub_zero] at h
  have hmul : ∀ z : ℂ, z * star z = ((Complex.normSq z : ℝ) : ℂ) := fun z ↦ by
    rw [Complex.star_def, Complex.mul_conj]
  have hL :
      ∑ m ∈ azimRange ℓ, ((m : ℂ) ^ 2) * swsh s ℓ m θ φ * star (swsh s ℓ m θ φ) =
        ((∑ m ∈ azimRange ℓ, ((m : ℝ) ^ 2) * Complex.normSq (swsh s ℓ m θ φ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    calc ((m : ℂ) ^ 2) * swsh s ℓ m θ φ * star (swsh s ℓ m θ φ)
        = ((m : ℂ) ^ 2) * (swsh s ℓ m θ φ * star (swsh s ℓ m θ φ)) := by ring
      _ = (((m : ℝ) ^ 2 * Complex.normSq (swsh s ℓ m θ φ) : ℝ) : ℂ) := by
          rw [hmul, Complex.ofReal_mul, Complex.ofReal_pow]
  rw [hL] at h
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_add, ← Complex.ofReal_sub,
    ← Complex.ofReal_ofNat, ← Complex.ofReal_one, ← Complex.ofReal_div, ← Complex.ofReal_mul] at h
  rw [Complex.ofReal_injective h]
  ring

/-- Equal-spin mixed $m\,\partial_\theta$ coincidence sum
$\sum_{m=-\ell}^\ell m\,(\partial_\theta\,{}_s Y_\ell^m(\theta,\phi))\,{}_s Y_\ell^{m*}(\theta,\phi)
= \frac{(2\ell+1)s}{8\pi}\sin\theta$. -/
theorem swsh_same_spin_mul_m_deriv_theta {s ℓ : SpinHalfInt}
    (hs : SpinHalfInt.Admissible ℓ s) (θ φ : ℝ) :
    ∑ m ∈ azimRange ℓ,
        (m : ℂ) * deriv (fun t ↦ swsh s ℓ m t φ) θ * star (swsh s ℓ m θ φ) =
      ((((2 * (ℓ : ℝ) + 1) * (s : ℝ)) / (8 * Real.pi) : ℝ) : ℂ) * (Real.sin θ : ℂ) := by
  have h := swsh_coincidence_mul_m_deriv_theta hs hs θ φ
  have h1 : ¬(s = s + SpinHalfInt.ofInt 2) := by
    intro h; have ht := congrArg SpinHalfInt.twice h; change s.twice = s.twice + 4 at ht; omega
  have h2 : ¬(s + SpinHalfInt.ofInt 2 = s) := fun h ↦ h1 h.symm
  have h3 : ¬(s + 1 = s) := by
    intro h; have ht := congrArg SpinHalfInt.twice h; change s.twice + 2 = s.twice at ht; omega
  have h4 : ¬(s = s + 1) := fun h ↦ h3 h.symm
  simp only [h1, h2, h3, h4, ↓reduceIte, mul_one, mul_zero, add_zero, sub_zero, zero_mul] at h
  rw [h]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_ofNat,
    Complex.ofReal_one]
  ring

-- ## Non-vacuity witnesses on integer and half-integer spins

/-- Intended-domain non-vacuity witness for integer spins (`ℓ = 1`, `s = 1`, `s' = 0`). -/
theorem witness_int_spin_admissible :
    let ℓ : SpinHalfInt := 1
    let s : SpinHalfInt := 1
    let s' : SpinHalfInt := 0
    let θ : ℝ := Real.pi / 4
    let φ : ℝ := Real.pi / 2
    let θ' : ℝ := Real.pi / 4
    let φ' : ℝ := 0
    SpinHalfInt.Admissible ℓ s ∧ SpinHalfInt.Admissible ℓ s' ∧
      0 < ℓ ∧ ℓ.IsInt ∧ s.IsInt ∧ s'.IsInt ∧ SpinHalfInt.IsInt (s - s') ∧
      θ ∈ Set.Ioo 0 Real.pi ∧ θ' ∈ Set.Ioo 0 Real.pi ∧
      φ ∈ Set.Ico 0 (2 * Real.pi) ∧ φ' ∈ Set.Ico 0 (2 * Real.pi) ∧
      Real.sin θ ≠ 0 ∧ Real.sin θ' ≠ 0 ∧ Real.sin (φ - φ') ≠ 0 := by
  dsimp only
  have h11 : SpinHalfInt.Admissible 1 1 := by
    rw [SpinHalfInt.admissible_iff]; exact ⟨by decide, by simp, by decide, by decide⟩
  have h10 : SpinHalfInt.Admissible 1 0 := by
    rw [SpinHalfInt.admissible_iff]; exact ⟨by decide, by simp, by decide, by decide⟩
  refine ⟨h11, h10, by decide, SpinHalfInt.isInt_one, SpinHalfInt.isInt_one,
    SpinHalfInt.isInt_zero, SpinHalfInt.isInt_sub SpinHalfInt.isInt_one SpinHalfInt.isInt_zero,
    ⟨by positivity, by linarith [Real.pi_pos]⟩, ⟨by positivity, by linarith [Real.pi_pos]⟩,
    ⟨by positivity, by linarith [Real.pi_pos]⟩, ⟨le_rfl, by positivity⟩,
    by rw [Real.sin_pi_div_four]; positivity, by rw [Real.sin_pi_div_four]; positivity, ?_⟩
  rw [sub_zero, Real.sin_pi_div_two]
  norm_num

/-- Intended-domain non-vacuity witness for half-integer spins
(`ℓ = 3/2`, `s = 1/2`, `s' = -1/2`). -/
theorem witness_halfInt_spin_admissible :
    let ℓ : SpinHalfInt := ⟨3⟩
    let s : SpinHalfInt := SpinHalfInt.half
    let s' : SpinHalfInt := -SpinHalfInt.half
    let θ : ℝ := Real.pi / 4
    let φ : ℝ := Real.pi / 2
    let θ' : ℝ := Real.pi / 4
    let φ' : ℝ := 0
    SpinHalfInt.Admissible ℓ s ∧ SpinHalfInt.Admissible ℓ s' ∧
      0 < ℓ ∧ ℓ.IsHalfInt ∧ s.IsHalfInt ∧ s'.IsHalfInt ∧ SpinHalfInt.IsInt (s - s') ∧
      θ ∈ Set.Ioo 0 Real.pi ∧ θ' ∈ Set.Ioo 0 Real.pi ∧
      φ ∈ Set.Ico 0 (2 * Real.pi) ∧ φ' ∈ Set.Ico 0 (2 * Real.pi) ∧
      Real.sin θ ≠ 0 ∧ Real.sin θ' ≠ 0 ∧ Real.sin (φ - φ') ≠ 0 := by
  dsimp only
  have hl : SpinHalfInt.Admissible ⟨3⟩ SpinHalfInt.half := by
    rw [SpinHalfInt.admissible_iff]
    exact ⟨by decide, ⟨1, by decide⟩, by decide, by decide⟩
  refine ⟨hl, hl.neg, by decide, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨-1, by decide⟩,
    ⟨1, by decide⟩,
    ⟨by positivity, by linarith [Real.pi_pos]⟩, ⟨by positivity, by linarith [Real.pi_pos]⟩,
    ⟨by positivity, by linarith [Real.pi_pos]⟩, ⟨le_rfl, by positivity⟩,
    by rw [Real.sin_pi_div_four]; positivity, by rw [Real.sin_pi_div_four]; positivity, ?_⟩
  rw [sub_zero, Real.sin_pi_div_two]
  norm_num

end

end Papers.arxiv_2410_23201
