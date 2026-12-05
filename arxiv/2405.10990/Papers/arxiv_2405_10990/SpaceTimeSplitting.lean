module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi-Qiao Xu, Bing-Zhao Li, "Linear canonical
   space-time transform and convolution theorems", arXiv:2405.10990 (v1),
   https://arxiv.org/abs/2405.10990. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2405_10990.SpaceTimeAlgebra
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Orthogonal $\pm$-Splitting and Exponential Shifting in $C\ell_{3,1}$

This module formalizes the orthogonal $\pm$-splitting $h = h_+ + h_-$, circular exponentials
$\exp(\alpha e_t)$ and $\exp(\alpha' i_3)$, shifting identities, norm invariances, trace
orthogonality, and commutant conditions in $C\ell_{3,1}$.

## Main definitions

* `Papers.arxiv_2405_10990.splitPlus` and `splitMinus`: the orthogonal projections
  $h_{\pm} = \frac{1}{2}(h \pm e_t h i_3)$.
* `Papers.arxiv_2405_10990.expEt` and `expI3`: the circular exponentials $\exp(\alpha e_t)$ and
  $\exp(\alpha' i_3)$.

## Source correspondence

* Section 2.1: equations (`\ref{eq5}`), (`\ref{eq8}`), (`\ref{eq7}`),
  (`\ref{eq18}`), and (`\ref{eq19}`) of `arXiv:2405.10990v1`.
* Section 3.2: Theorem 4(1) commutant expansions.
-/

public section

namespace Papers.arxiv_2405_10990

/-- Positive space-time projection $h_+ = \frac{1}{2}(h + e_t h i_3)$ (eq. `\ref{eq5}`). -/
noncomputable def splitPlus : STA →ₗ[ℝ] STA where
  toFun h := (1 / 2 : ℝ) • (h + eₜ * h * i₃)
  map_add' x y := by
    simp only [mul_add, add_mul, smul_add]
    abel
  map_smul' r x := by
    simp only [RingHom.id_apply, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_add,
      smul_smul, mul_comm]

theorem splitPlus_apply (h : STA) : splitPlus h = (1 / 2 : ℝ) • (h + eₜ * h * i₃) := by rfl

/-- Negative space-time projection $h_- = \frac{1}{2}(h - e_t h i_3)$ (eq. `\ref{eq5}`). -/
noncomputable def splitMinus : STA →ₗ[ℝ] STA where
  toFun h := (1 / 2 : ℝ) • (h - eₜ * h * i₃)
  map_add' x y := by
    simp only [mul_add, add_mul, smul_sub]
    module
  map_smul' r x := by
    simp only [RingHom.id_apply, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_sub,
      smul_smul, mul_comm]

theorem splitMinus_apply (h : STA) : splitMinus h = (1 / 2 : ℝ) • (h - eₜ * h * i₃) := by rfl

/-- Orthogonal decomposition $h = h_+ + h_-$ (eq. `\ref{eq5}`). -/
theorem splitPlus_add_splitMinus (h : STA) : splitPlus h + splitMinus h = h := by
  simp only [splitPlus, splitMinus, LinearMap.coe_mk, AddHom.coe_mk, ← smul_add,
    add_add_sub_cancel, ← two_smul ℝ, smul_smul]
  norm_num

/-- Fundamental eigen-relation $e_t h_+ i_3 = h_+$. -/
theorem eₜ_mul_splitPlus_mul_i₃ (h : STA) : eₜ * splitPlus h * i₃ = splitPlus h := by
  simp only [splitPlus, LinearMap.coe_mk, AddHom.coe_mk, Algebra.mul_smul_comm,
    Algebra.smul_mul_assoc, mul_add, add_mul]
  congr 1
  calc eₜ * h * i₃ + eₜ * (eₜ * h * i₃) * i₃
      = eₜ * h * i₃ + (eₜ * eₜ) * h * (i₃ * i₃) := by noncomm_ring
    _ = h + eₜ * h * i₃ := by rw [eₜ_mul_eₜ, i₃_mul_i₃]; noncomm_ring

/-- Fundamental eigen-relation $e_t h_- i_3 = -h_-$. -/
theorem eₜ_mul_splitMinus_mul_i₃ (h : STA) : eₜ * splitMinus h * i₃ = -splitMinus h := by
  simp only [splitMinus, LinearMap.coe_mk, AddHom.coe_mk, Algebra.mul_smul_comm,
    Algebra.smul_mul_assoc, mul_sub, sub_mul, ← smul_neg]
  congr 1
  calc eₜ * h * i₃ - eₜ * (eₜ * h * i₃) * i₃
      = eₜ * h * i₃ - (eₜ * eₜ) * h * (i₃ * i₃) := by noncomm_ring
    _ = -(h - eₜ * h * i₃) := by rw [eₜ_mul_eₜ, i₃_mul_i₃]; noncomm_ring

theorem eₜ_mul_splitPlus (h : STA) : eₜ * splitPlus h = -(splitPlus h * i₃) := by
  calc eₜ * splitPlus h = -(eₜ * splitPlus h * (i₃ * i₃)) := by rw [i₃_mul_i₃]; noncomm_ring
    _ = -((eₜ * splitPlus h * i₃) * i₃) := by noncomm_ring
    _ = -(splitPlus h * i₃) := by rw [eₜ_mul_splitPlus_mul_i₃]

theorem eₜ_mul_splitMinus (h : STA) : eₜ * splitMinus h = splitMinus h * i₃ := by
  calc eₜ * splitMinus h = -(eₜ * splitMinus h * (i₃ * i₃)) := by rw [i₃_mul_i₃]; noncomm_ring
    _ = -((eₜ * splitMinus h * i₃) * i₃) := by noncomm_ring
    _ = splitMinus h * i₃ := by rw [eₜ_mul_splitMinus_mul_i₃]; noncomm_ring

theorem splitPlus_mul_i₃ (h : STA) : splitPlus h * i₃ = -(eₜ * splitPlus h) := by
  rw [eₜ_mul_splitPlus, neg_neg]

theorem splitMinus_mul_i₃ (h : STA) : splitMinus h * i₃ = eₜ * splitMinus h :=
  (eₜ_mul_splitMinus h).symm

/-- Orthogonal norm identity $|h|^2 = |h_+|^2 + |h_-|^2$ (eq. `\ref{eq8}`). -/
theorem staNormSq_eq_splitPlus_add_splitMinus (h : STA) :
    staNormSq h = staNormSq (splitPlus h) + staNormSq (splitMinus h) := by
  have horth : staTrace (splitPlus h * principalReverse (splitMinus h)) = 0 := by
    have hrev : principalReverse (eₜ * h * i₃) = i₃ * principalReverse h * eₜ := by
      simp only [principalReverse_mul, principalReverse_eₜ, principalReverse_i₃]
      noncomm_ring
    have ht1 : staTrace (h * (i₃ * principalReverse h * eₜ)) =
        staTrace (eₜ * h * i₃ * principalReverse h) := by
      calc staTrace (h * (i₃ * principalReverse h * eₜ))
          = staTrace ((h * i₃ * principalReverse h) * eₜ) := by noncomm_ring
        _ = staTrace (eₜ * (h * i₃ * principalReverse h)) := staTrace_mul_comm _ _
        _ = staTrace (eₜ * h * i₃ * principalReverse h) := by noncomm_ring
    have ht2 : staTrace (eₜ * h * i₃ * (i₃ * principalReverse h * eₜ)) =
        staTrace (h * principalReverse h) := by
      calc staTrace (eₜ * h * i₃ * (i₃ * principalReverse h * eₜ))
          = staTrace ((eₜ * h * (i₃ * i₃) * principalReverse h) * eₜ) := by noncomm_ring
        _ = staTrace (eₜ * (eₜ * h * (i₃ * i₃) * principalReverse h)) := staTrace_mul_comm _ _
        _ = staTrace ((eₜ * eₜ) * h * (i₃ * i₃) * principalReverse h) := by noncomm_ring
        _ = staTrace (h * principalReverse h) := by rw [eₜ_mul_eₜ, i₃_mul_i₃]; noncomm_ring
    simp only [splitPlus, splitMinus, LinearMap.coe_mk, AddHom.coe_mk, smul_mul_assoc,
      mul_smul_comm, map_smul, smul_eq_mul, map_sub]
    rw [hrev]
    simp only [mul_sub, add_mul, map_sub, map_add, ht1, ht2]
    ring
  have horth2 : staTrace (splitMinus h * principalReverse (splitPlus h)) = 0 := by
    calc staTrace (splitMinus h * principalReverse (splitPlus h))
        = staTrace (principalReverse (splitMinus h * principalReverse (splitPlus h))) :=
            (staTrace_principalReverse _).symm
      _ = staTrace (splitPlus h * principalReverse (splitMinus h)) := by
            simp only [principalReverse_mul, principalReverse_involutive]
      _ = 0 := horth
  have h1 : staInner h h = staInner (splitPlus h + splitMinus h) (splitPlus h + splitMinus h) := by
    rw [splitPlus_add_splitMinus]
  simpa only [staNormSq_def, staInner_def, add_mul, mul_add, map_add, horth, horth2, add_zero,
    zero_add] using h1

/-- Circular exponential $\exp(\alpha e_t) = \cos\alpha + \sin\alpha\, e_t$ in `STA`. -/
noncomputable def expEt (α : ℝ) : STA :=
  Real.cos α • 1 + Real.sin α • eₜ

theorem expEt_def (α : ℝ) : expEt α = Real.cos α • 1 + Real.sin α • eₜ := by rfl

/-- Circular exponential $\exp(\alpha' i_3) = \cos\alpha' + \sin\alpha'\, i_3$ in `STA`. -/
noncomputable def expI3 (α' : ℝ) : STA :=
  Real.cos α' • 1 + Real.sin α' • i₃

theorem expI3_def (α' : ℝ) : expI3 α' = Real.cos α' • 1 + Real.sin α' • i₃ := by rfl

@[simp]
theorem expEt_zero : expEt 0 = 1 := by
  simp [expEt]

@[simp]
theorem expI3_zero : expI3 0 = 1 := by
  simp [expI3]

theorem expEt_add (α β : ℝ) : expEt (α + β) = expEt α * expEt β := by
  simp only [expEt, Real.cos_add, Real.sin_add, add_mul, mul_add, smul_mul_assoc,
    mul_smul_comm, one_mul, mul_one, eₜ_mul_eₜ]
  module

theorem expI3_add (α β : ℝ) : expI3 (α + β) = expI3 α * expI3 β := by
  simp only [expI3, Real.cos_add, Real.sin_add, add_mul, mul_add, smul_mul_assoc,
    mul_smul_comm, one_mul, mul_one, i₃_mul_i₃]
  module

@[simp]
theorem expEt_mul_neg (α : ℝ) : expEt α * expEt (-α) = 1 := by
  rw [← expEt_add, add_neg_cancel, expEt_zero]

@[simp]
theorem expEt_neg_mul (α : ℝ) : expEt (-α) * expEt α = 1 := by
  rw [← expEt_add, neg_add_cancel, expEt_zero]

@[simp]
theorem expI3_mul_neg (α : ℝ) : expI3 α * expI3 (-α) = 1 := by
  rw [← expI3_add, add_neg_cancel, expI3_zero]

@[simp]
theorem expI3_neg_mul (α : ℝ) : expI3 (-α) * expI3 α = 1 := by
  rw [← expI3_add, neg_add_cancel, expI3_zero]

@[simp]
theorem principalReverse_expEt (α : ℝ) : principalReverse (expEt α) = expEt (-α) := by
  simp [expEt, principalReverse_add, Real.cos_neg, Real.sin_neg, smul_neg]

@[simp]
theorem principalReverse_expI3 (α : ℝ) : principalReverse (expI3 α) = expI3 (-α) := by
  simp [expI3, principalReverse_add, Real.cos_neg, Real.sin_neg, smul_neg]

/-- Shifting identity $\exp(\alpha e_t) h_+ = h_+ \exp(-\alpha i_3)$ (eq. `\ref{eq7}`). -/
theorem expEt_mul_splitPlus (α : ℝ) (h : STA) :
    expEt α * splitPlus h = splitPlus h * expI3 (-α) := by
  simp only [expEt, expI3, Real.cos_neg, Real.sin_neg, add_mul, mul_add, smul_mul_assoc,
    mul_smul_comm, one_mul, mul_one, eₜ_mul_splitPlus]
  module

/-- Shifting identity $\exp(\alpha e_t) h_- = h_- \exp(\alpha i_3)$ (eq. `\ref{eq7}`). -/
theorem expEt_mul_splitMinus (α : ℝ) (h : STA) :
    expEt α * splitMinus h = splitMinus h * expI3 α := by
  simp only [expEt, expI3, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    eₜ_mul_splitMinus]

/-- Shifting identity $h_+ \exp(\alpha' i_3) = \exp(-\alpha' e_t) h_+$ (eq. `\ref{eq7}`). -/
theorem splitPlus_mul_expI3 (α' : ℝ) (h : STA) :
    splitPlus h * expI3 α' = expEt (-α') * splitPlus h := by
  simpa using (expEt_mul_splitPlus (-α') h).symm

/-- Shifting identity $h_- \exp(\alpha' i_3) = \exp(\alpha' e_t) h_-$ (eq. `\ref{eq7}`). -/
theorem splitMinus_mul_expI3 (α' : ℝ) (h : STA) :
    splitMinus h * expI3 α' = expEt α' * splitMinus h :=
  (expEt_mul_splitMinus α' h).symm

/-- Two-sided shifting identity for $h_+$ (eq. `\ref{eq7}`):
$\exp(\alpha e_t) h_+ \exp(\alpha' i_3) = h_+ \exp((\alpha' - \alpha) i_3)
= \exp((\alpha - \alpha') e_t) h_+$. -/
theorem expEt_mul_splitPlus_mul_expI3 (α α' : ℝ) (h : STA) :
    expEt α * splitPlus h * expI3 α' = splitPlus h * expI3 (α' - α) ∧
      splitPlus h * expI3 (α' - α) = expEt (α - α') * splitPlus h := by
  refine ⟨?_, ?_⟩
  · rw [expEt_mul_splitPlus, mul_assoc, ← expI3_add]
    congr 1; ring_nf
  · rw [splitPlus_mul_expI3]
    congr 1; ring_nf

/-- Two-sided shifting identity for $h_-$ (eq. `\ref{eq7}`):
$\exp(\alpha e_t) h_- \exp(\alpha' i_3) = h_- \exp((\alpha' + \alpha) i_3)
= \exp((\alpha + \alpha') e_t) h_-$. -/
theorem expEt_mul_splitMinus_mul_expI3 (α α' : ℝ) (h : STA) :
    expEt α * splitMinus h * expI3 α' = splitMinus h * expI3 (α' + α) ∧
      splitMinus h * expI3 (α' + α) = expEt (α + α') * splitMinus h := by
  refine ⟨?_, ?_⟩
  · rw [expEt_mul_splitMinus, mul_assoc, ← expI3_add]
    congr 1; ring_nf
  · rw [splitMinus_mul_expI3]
    congr 1; ring_nf

/-- Norm invariance $|e_t h i_3| = |h|$ (eq. `\ref{eq18}`). -/
@[simp]
theorem staNorm_eₜ_mul_mul_i₃ (h : STA) : staNorm (eₜ * h * i₃) = staNorm h := by
  simp only [staNorm_def]
  congr 1
  simp only [staNormSq_def, staInner_def, principalReverse_mul, principalReverse_eₜ,
    principalReverse_i₃]
  calc staTrace (eₜ * h * i₃ * (-i₃ * (principalReverse h * -eₜ)))
      = staTrace ((eₜ * h * (i₃ * i₃) * principalReverse h) * eₜ) := by noncomm_ring
    _ = staTrace (eₜ * (eₜ * h * (i₃ * i₃) * principalReverse h)) := staTrace_mul_comm _ _
    _ = staTrace ((eₜ * eₜ) * h * (i₃ * i₃) * principalReverse h) := by noncomm_ring
    _ = staTrace (h * principalReverse h) := by rw [eₜ_mul_eₜ, i₃_mul_i₃]; noncomm_ring

/-- Phase-rotation norm invariance $|\exp(\alpha e_t) h \exp(\alpha' i_3)| = |h|$
(eq. `\ref{eq18}`). -/
@[simp]
theorem staNorm_expEt_mul_mul_expI3 (α α' : ℝ) (h : STA) :
    staNorm (expEt α * h * expI3 α') = staNorm h := by
  simp only [staNorm_def]
  congr 1
  simp only [staNormSq_def, staInner_def, principalReverse_mul, principalReverse_expEt,
    principalReverse_expI3]
  calc staTrace (expEt α * h * expI3 α' * (expI3 (-α') * (principalReverse h * expEt (-α))))
      = staTrace (expEt α * h * (expI3 α' * expI3 (-α')) * principalReverse h * expEt (-α)) := by
          noncomm_ring
    _ = staTrace ((expEt α * h * principalReverse h) * expEt (-α)) := by
          rw [expI3_mul_neg]; noncomm_ring
    _ = staTrace (expEt (-α) * (expEt α * h * principalReverse h)) := staTrace_mul_comm _ _
    _ = staTrace ((expEt (-α) * expEt α) * h * principalReverse h) := by noncomm_ring
    _ = staTrace (h * principalReverse h) := by rw [expEt_neg_mul, one_mul]

/-- Orthogonality of the $\pm$-components under $\exp(\alpha i_3)$ (eq. `\ref{eq19}`):
$\mathrm{Tr}(\exp(\alpha i_3) \widetilde{f_+} g_-) = 0$. -/
theorem staTrace_expI3_mul_principalReverse_splitPlus_mul_splitMinus
    (α : ℝ) (f g : STA) :
    staTrace (expI3 α * principalReverse (splitPlus f) * splitMinus g) = 0 := by
  have h1 : i₃ * principalReverse (splitPlus f) * eₜ = principalReverse (splitPlus f) := by
    have h := congrArg principalReverse (eₜ_mul_splitPlus_mul_i₃ f)
    simp only [principalReverse_mul, principalReverse_eₜ, principalReverse_i₃] at h
    calc i₃ * principalReverse (splitPlus f) * eₜ
        = -i₃ * (principalReverse (splitPlus f) * -eₜ) := by noncomm_ring
      _ = principalReverse (splitPlus f) := h
  have h2 : eₜ * splitMinus g = splitMinus g * i₃ := eₜ_mul_splitMinus g
  have hkey : ∀ x : STA, Commute i₃ x →
      staTrace (x * principalReverse (splitPlus f) * splitMinus g) =
        staTrace (x * (i₃ * i₃) * principalReverse (splitPlus f) * splitMinus g) := by
    intro x hx
    calc staTrace (x * principalReverse (splitPlus f) * splitMinus g)
        = staTrace (x * (i₃ * principalReverse (splitPlus f) * eₜ) * splitMinus g) := by rw [h1]
      _ = staTrace (x * i₃ * principalReverse (splitPlus f) * (splitMinus g * i₃)) := by
            have h3 : x * (i₃ * principalReverse (splitPlus f) * eₜ) * splitMinus g =
                x * i₃ * principalReverse (splitPlus f) * (eₜ * splitMinus g) := by noncomm_ring
            rw [h3, h2]
      _ = staTrace ((x * i₃ * principalReverse (splitPlus f) * splitMinus g) * i₃) := by
            noncomm_ring
      _ = staTrace (i₃ * (x * i₃ * principalReverse (splitPlus f) * splitMinus g)) :=
            staTrace_mul_comm _ _
      _ = staTrace ((i₃ * x) * i₃ * principalReverse (splitPlus f) * splitMinus g) := by
            noncomm_ring
      _ = staTrace (x * (i₃ * i₃) * principalReverse (splitPlus f) * splitMinus g) := by
            rw [hx.eq]; noncomm_ring
  have h1' : staTrace (principalReverse (splitPlus f) * splitMinus g) =
      -staTrace (principalReverse (splitPlus f) * splitMinus g) := by
    have h0 := hkey 1 (Commute.one_right i₃)
    rw [i₃_mul_i₃] at h0
    simpa [neg_mul, map_neg] using h0
  have hi3' : staTrace (i₃ * principalReverse (splitPlus f) * splitMinus g) =
      -staTrace (i₃ * principalReverse (splitPlus f) * splitMinus g) := by
    have h0 := hkey i₃ (Commute.refl i₃)
    rw [i₃_mul_i₃] at h0
    simpa [neg_mul, map_neg] using h0
  have hz1 : staTrace (principalReverse (splitPlus f) * splitMinus g) = 0 := by linarith
  have hz2 : staTrace (i₃ * principalReverse (splitPlus f) * splitMinus g) = 0 := by linarith
  simp only [expI3, add_mul, smul_mul_assoc, one_mul, map_add, map_smul, smul_eq_mul, hz1, hz2,
    mul_zero, add_zero]

/-- Orthogonality of the $\pm$-components under $\exp(\alpha i_3)$ (eq. `\ref{eq19}`):
$\mathrm{Tr}(\exp(\alpha i_3) \widetilde{f_-} g_+) = 0$. -/
theorem staTrace_expI3_mul_principalReverse_splitMinus_mul_splitPlus
    (α : ℝ) (f g : STA) :
    staTrace (expI3 α * principalReverse (splitMinus f) * splitPlus g) = 0 := by
  have h1 : i₃ * principalReverse (splitMinus f) * eₜ = -principalReverse (splitMinus f) := by
    have h := congrArg principalReverse (eₜ_mul_splitMinus_mul_i₃ f)
    simp only [principalReverse_mul, principalReverse_eₜ, principalReverse_i₃, map_neg] at h
    calc i₃ * principalReverse (splitMinus f) * eₜ
        = -i₃ * (principalReverse (splitMinus f) * -eₜ) := by noncomm_ring
      _ = -principalReverse (splitMinus f) := h
  have h2 : eₜ * splitPlus g = -(splitPlus g * i₃) := eₜ_mul_splitPlus g
  have hkey : ∀ x : STA, Commute i₃ x →
      staTrace (x * principalReverse (splitMinus f) * splitPlus g) =
        staTrace (x * (i₃ * i₃) * principalReverse (splitMinus f) * splitPlus g) := by
    intro x hx
    calc staTrace (x * principalReverse (splitMinus f) * splitPlus g)
        = staTrace (x * (-(i₃ * principalReverse (splitMinus f) * eₜ)) * splitPlus g) := by
            rw [h1, neg_neg]
      _ = staTrace (x * i₃ * principalReverse (splitMinus f) * (splitPlus g * i₃)) := by
            have h3 : -(x * i₃ * principalReverse (splitMinus f) * (eₜ * splitPlus g)) =
                x * i₃ * principalReverse (splitMinus f) * (splitPlus g * i₃) := by
              rw [h2]; noncomm_ring
            calc staTrace (x * -(i₃ * principalReverse (splitMinus f) * eₜ) * splitPlus g)
                = staTrace (-(x * i₃ * principalReverse (splitMinus f) * (eₜ * splitPlus g))) := by
                    noncomm_ring
              _ = staTrace (x * i₃ * principalReverse (splitMinus f) * (splitPlus g * i₃)) := by
                    rw [h3]
      _ = staTrace ((x * i₃ * principalReverse (splitMinus f) * splitPlus g) * i₃) := by
            noncomm_ring
      _ = staTrace (i₃ * (x * i₃ * principalReverse (splitMinus f) * splitPlus g)) :=
            staTrace_mul_comm _ _
      _ = staTrace ((i₃ * x) * i₃ * principalReverse (splitMinus f) * splitPlus g) := by
            noncomm_ring
      _ = staTrace (x * (i₃ * i₃) * principalReverse (splitMinus f) * splitPlus g) := by
            rw [hx.eq]; noncomm_ring
  have h1' : staTrace (principalReverse (splitMinus f) * splitPlus g) =
      -staTrace (principalReverse (splitMinus f) * splitPlus g) := by
    have h0 := hkey 1 (Commute.one_right i₃)
    rw [i₃_mul_i₃] at h0
    simpa [neg_mul, map_neg] using h0
  have hi3' : staTrace (i₃ * principalReverse (splitMinus f) * splitPlus g) =
      -staTrace (i₃ * principalReverse (splitMinus f) * splitPlus g) := by
    have h0 := hkey i₃ (Commute.refl i₃)
    rw [i₃_mul_i₃] at h0
    simpa [neg_mul, map_neg] using h0
  have hz1 : staTrace (principalReverse (splitMinus f) * splitPlus g) = 0 := by linarith
  have hz2 : staTrace (i₃ * principalReverse (splitMinus f) * splitPlus g) = 0 := by linarith
  simp only [expI3, add_mul, smul_mul_assoc, one_mul, map_add, map_smul, smul_eq_mul, hz1, hz2,
    mul_zero, add_zero]

/-! ### Commutant conditions for Theorem 4(1) -/

/-- Elements commuting with $e_t$ commute with $\exp(\alpha e_t)$ for every
$\alpha \in \mathbb{R}$. -/
theorem commute_expEt_of_commute_eₜ {M : STA} (hM : Commute M eₜ) (α : ℝ) :
    Commute M (expEt α) := by
  simp only [Commute, SemiconjBy, expEt, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
    mul_one, one_mul]
  rw [hM.eq]

/-- Elements commuting with $i_3$ commute with $\exp(\alpha' i_3)$ for every
$\alpha' \in \mathbb{R}$. -/
theorem commute_expI3_of_commute_i₃ {N : STA} (hN : Commute N i₃) (α' : ℝ) :
    Commute N (expI3 α') := by
  simp only [Commute, SemiconjBy, expI3, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
    mul_one, one_mul]
  rw [hN.eq]

/-- Explicit 8-term combination commuting with $e_t$ (Theorem 4(1)). -/
theorem commute_eₜ_of_expansion (M₀ Mₜ M₁₂ M₂₃ M₁₃ Mₜ₁₂ Mₜ₂₃ Mₜ₁₃ : ℝ) :
    Commute (M₀ • 1 + Mₜ • eₜ + M₁₂ • e₁₂ + M₂₃ • e₂₃ + M₁₃ • e₁₃ +
      Mₜ₁₂ • eₜ₁₂ + Mₜ₂₃ • eₜ₂₃ + Mₜ₁₃ • eₜ₁₃) eₜ := by
  have hc12 : e₁₂ * eₜ = eₜ * e₁₂ := by
    calc e₁₂ * eₜ = e₁ * (e₂ * eₜ) := by simp [e₁₂_def, mul_assoc]
      _ = -(e₁ * eₜ) * e₂ := by rw [e₂_mul_eₜ]; noncomm_ring
      _ = eₜ * e₁₂ := by rw [e₁_mul_eₜ]; simp only [e₁₂_def]; noncomm_ring
  have hc23 : e₂₃ * eₜ = eₜ * e₂₃ := by
    calc e₂₃ * eₜ = e₂ * (e₃ * eₜ) := by simp [e₂₃_def, mul_assoc]
      _ = -(e₂ * eₜ) * e₃ := by rw [e₃_mul_eₜ]; noncomm_ring
      _ = eₜ * e₂₃ := by rw [e₂_mul_eₜ]; simp only [e₂₃_def]; noncomm_ring
  have hc13 : e₁₃ * eₜ = eₜ * e₁₃ := by
    calc e₁₃ * eₜ = e₁ * (e₃ * eₜ) := by simp [e₁₃_def, mul_assoc]
      _ = -(e₁ * eₜ) * e₃ := by rw [e₃_mul_eₜ]; noncomm_ring
      _ = eₜ * e₁₃ := by rw [e₁_mul_eₜ]; simp only [e₁₃_def]; noncomm_ring
  simp only [Commute, SemiconjBy, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one, eₜ₁₂_def, eₜ₂₃_def, eₜ₁₃_def, mul_assoc, hc12, hc23, hc13]

/-- Explicit 8-term combination commuting with $i_3$ (Theorem 4(1)). -/
theorem commute_i₃_of_expansion (N₀ N₁ N₂ N₃ N₁₂ N₂₃ N₁₃ N₁₂₃ : ℝ) :
    Commute (N₀ • 1 + N₁ • e₁ + N₂ • e₂ + N₃ • e₃ +
      N₁₂ • e₁₂ + N₂₃ • e₂₃ + N₁₃ • e₁₃ + N₁₂₃ • i₃) i₃ := by
  have hc1 : e₁ * i₃ = i₃ * e₁ := by
    have h12 : e₁ * e₂ = -(e₂ * e₁) := e₁_mul_e₂
    have h13 : e₁ * e₃ = -(e₃ * e₁) := e₁_mul_e₃
    simp only [i₃_def]
    calc e₁ * (e₁ * e₂ * e₃) = e₁ * (e₁ * e₂) * e₃ := by noncomm_ring
      _ = -(e₁ * (e₂ * e₁) * e₃) := by rw [h12]; noncomm_ring
      _ = -(e₁ * e₂ * (e₁ * e₃)) := by noncomm_ring
      _ = e₁ * e₂ * e₃ * e₁ := by rw [h13]; noncomm_ring
  have hc2 : e₂ * i₃ = i₃ * e₂ := by
    have h21 : e₂ * e₁ = -(e₁ * e₂) := e₂_mul_e₁
    have h32 : e₃ * e₂ = -(e₂ * e₃) := e₃_mul_e₂
    simp only [i₃_def]
    calc e₂ * (e₁ * e₂ * e₃) = (e₂ * e₁) * e₂ * e₃ := by noncomm_ring
      _ = -(e₁ * (e₂ * e₂) * e₃) := by rw [h21]; noncomm_ring
      _ = -(e₁ * e₂ * (e₂ * e₃)) := by noncomm_ring
      _ = e₁ * e₂ * (e₃ * e₂) := by rw [h32]; noncomm_ring
      _ = e₁ * e₂ * e₃ * e₂ := by noncomm_ring
  have hc3 : e₃ * i₃ = i₃ * e₃ := by
    have h31 : e₃ * e₁ = -(e₁ * e₃) := e₃_mul_e₁
    have h32 : e₃ * e₂ = -(e₂ * e₃) := e₃_mul_e₂
    simp only [i₃_def]
    calc e₃ * (e₁ * e₂ * e₃) = (e₃ * e₁) * e₂ * e₃ := by noncomm_ring
      _ = -(e₁ * (e₃ * e₂) * e₃) := by rw [h31]; noncomm_ring
      _ = e₁ * e₂ * (e₃ * e₃) := by rw [h32]; noncomm_ring
      _ = e₁ * e₂ * e₃ * e₃ := by noncomm_ring
  have hc12 : e₁ * e₂ * i₃ = i₃ * (e₁ * e₂) := by
    calc e₁ * e₂ * i₃ = e₁ * (e₂ * i₃) := mul_assoc _ _ _
      _ = (e₁ * i₃) * e₂ := by rw [hc2, mul_assoc]
      _ = i₃ * (e₁ * e₂) := by rw [hc1, mul_assoc]
  have hc23 : e₂ * e₃ * i₃ = i₃ * (e₂ * e₃) := by
    calc e₂ * e₃ * i₃ = e₂ * (e₃ * i₃) := mul_assoc _ _ _
      _ = (e₂ * i₃) * e₃ := by rw [hc3, mul_assoc]
      _ = i₃ * (e₂ * e₃) := by rw [hc2, mul_assoc]
  have hc13 : e₁ * e₃ * i₃ = i₃ * (e₁ * e₃) := by
    calc e₁ * e₃ * i₃ = e₁ * (e₃ * i₃) := mul_assoc _ _ _
      _ = (e₁ * i₃) * e₃ := by rw [hc3, mul_assoc]
      _ = i₃ * (e₁ * e₃) := by rw [hc1, mul_assoc]
  simp only [Commute, SemiconjBy, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one, e₁₂_def, e₂₃_def, e₁₃_def, hc1, hc2, hc3, hc12, hc23, hc13]

end Papers.arxiv_2405_10990
