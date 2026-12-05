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

public import Mathlib.Basic.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2407_12205.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# One-Dimensional Carleman `L²` Estimate for `σ ∂_t - ∂_x^2`

Defines the finite-dimensional `ℂ^N` Euclidean inner product (`l2Inner`, `l2NormSq`), the
pseudoconvex Carleman weight `carlemanPhi`, and proves the decoupled `L²` Carleman estimate
`carleman_l2_estimate` for the operator `σ ∂_t - ∂_x^2` (`σ ∈ ℂ`) on `[a, b] × [0, ℓ]`.

## Main declarations

* `Papers.«arxiv-2407.12205».l2Inner`, `l2NormSq`: `ℂ^N` Euclidean inner product and squared norm.
* `Papers.«arxiv-2407.12205».carlemanPhi`, `phiT`, `phiX`: strictly pseudoconvex Carleman weight
  and its partial derivatives.
* `Papers.«arxiv-2407.12205».carlemanS`, `carlemanA`: symmetric and antisymmetric parts of the
  conjugated operator.
* `Papers.«arxiv-2407.12205».carleman_l2_estimate`: decoupled `L²` Carleman estimate on
  `[a, b] × [0, ℓ]`.

## Source correspondence

* `main.tex` (Section 1, lines 393–396; Section 2, lines
  957–962; Section 3, lines 1303–1305): 1D Carleman estimate supporting unique continuation for
  `L_Q`.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_12205

open Filter Matrix MeasureTheory Set Topology

/-! ### 1. Finite-Dimensional `L²` Inner Product, Norm, and Matrix Bounds -/

section L2Algebra

/-- Standard Euclidean inner product `∑ i, u i * star (v i)` on `Fin N → ℂ`. -/
def l2Inner {N : ℕ} (u v : Fin N → ℂ) : ℂ :=
  ∑ i : Fin N, u i * star (v i)

/-- Squared Euclidean norm `∑ i, Complex.normSq (u i)` on `Fin N → ℂ`. -/
def l2NormSq {N : ℕ} (u : Fin N → ℂ) : ℝ :=
  ∑ i : Fin N, Complex.normSq (u i)

theorem l2NormSq_eq_l2Inner_re {N : ℕ} (u : Fin N → ℂ) :
    l2NormSq u = (l2Inner u u).re := by
  simp only [l2NormSq, l2Inner, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h : (u i * star (u i)).re = Complex.normSq (u i) := by simp [Complex.mul_conj]
  exact h.symm

theorem l2NormSq_nonneg {N : ℕ} (u : Fin N → ℂ) : 0 ≤ l2NormSq u :=
  Finset.sum_nonneg fun i _ ↦ Complex.normSq_nonneg (u i)

theorem l2NormSq_eq_zero_iff {N : ℕ} (u : Fin N → ℂ) :
    l2NormSq u = 0 ↔ u = 0 := by
  rw [l2NormSq, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Complex.normSq_nonneg (u i)]
  simp only [Finset.mem_univ, true_implies, Complex.normSq_eq_zero, funext_iff, Pi.zero_apply]

@[simp]
theorem l2NormSq_zero {N : ℕ} : l2NormSq (0 : Fin N → ℂ) = 0 :=
  (l2NormSq_eq_zero_iff 0).mpr rfl

theorem l2Inner_continuous {N : ℕ} :
    Continuous (fun p : (Fin N → ℂ) × (Fin N → ℂ) ↦ l2Inner p.1 p.2) := by
  unfold l2Inner
  refine Finset.induction_on Finset.univ (by simpa using continuous_const) fun i s hi ih ↦ ?_
  simp only [Finset.sum_insert hi]
  exact (((continuous_apply i).comp continuous_fst).mul
    (((continuous_apply i).comp continuous_snd).star)).add ih

theorem l2NormSq_continuous {N : ℕ} : Continuous (l2NormSq (N := N)) := by
  convert Complex.continuous_re.comp
    (l2Inner_continuous.comp (continuous_id.prodMk continuous_id)) using 1
  ext u; exact l2NormSq_eq_l2Inner_re u

theorem l2NormSq_smul {N : ℕ} (r : ℝ) (u : Fin N → ℂ) :
    l2NormSq (r • u) = r ^ 2 * l2NormSq u := by
  simp only [l2NormSq, Pi.smul_apply, Complex.real_smul, map_mul, Complex.normSq_ofReal, ← sq,
    Finset.mul_sum]

theorem l2NormSq_neg {N : ℕ} (u : Fin N → ℂ) : l2NormSq (-u) = l2NormSq u := by
  simp only [l2NormSq, Pi.neg_apply, Complex.normSq_neg]

theorem l2NormSq_add_le {N : ℕ} (u v : Fin N → ℂ) :
    l2NormSq (u + v) ≤ 2 * l2NormSq u + 2 * l2NormSq v := by
  simp only [l2NormSq, Pi.add_apply, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  nlinarith [sq_nonneg ((u i).re - (v i).re), sq_nonneg ((u i).im - (v i).im)]

private lemma reInner_symm {N : ℕ} (u v : Fin N → ℂ) :
    (l2Inner u v).re = (l2Inner v u).re := by
  simp only [l2Inner, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Complex.conj_re (v i * star (u i))]; simp [mul_comm]

private lemma reInner_add_left {N : ℕ} (u₁ u₂ v : Fin N → ℂ) :
    (l2Inner (u₁ + u₂) v).re = (l2Inner u₁ v).re + (l2Inner u₂ v).re := by
  simp only [l2Inner, Pi.add_apply, add_mul, Finset.sum_add_distrib, Complex.add_re]

private lemma reInner_add_right {N : ℕ} (u v₁ v₂ : Fin N → ℂ) :
    (l2Inner u (v₁ + v₂)).re = (l2Inner u v₁).re + (l2Inner u v₂).re := by
  simp only [l2Inner, Pi.add_apply, star_add, mul_add, Finset.sum_add_distrib, Complex.add_re]

private lemma reInner_sub_left {N : ℕ} (u₁ u₂ v : Fin N → ℂ) :
    (l2Inner (u₁ - u₂) v).re = (l2Inner u₁ v).re - (l2Inner u₂ v).re := by
  simp only [l2Inner, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Complex.sub_re]

private lemma reInner_sub_right {N : ℕ} (u v₁ v₂ : Fin N → ℂ) :
    (l2Inner u (v₁ - v₂)).re = (l2Inner u v₁).re - (l2Inner u v₂).re := by
  simp only [l2Inner, Pi.sub_apply, star_sub, mul_sub, Finset.sum_sub_distrib, Complex.sub_re]

private lemma reInner_neg_left {N : ℕ} (u v : Fin N → ℂ) :
    (l2Inner (-u) v).re = -(l2Inner u v).re := by
  simp only [l2Inner, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, Complex.neg_re]

private lemma reInner_neg_right {N : ℕ} (u v : Fin N → ℂ) :
    (l2Inner u (-v)).re = -(l2Inner u v).re := by
  simp only [l2Inner, Pi.neg_apply, star_neg, mul_neg, Finset.sum_neg_distrib, Complex.neg_re]

private lemma reInner_smul_left {N : ℕ} (r : ℝ) (u v : Fin N → ℂ) :
    (l2Inner (r • u) v).re = r * (l2Inner u v).re := by
  simp only [l2Inner, Pi.smul_apply, Complex.real_smul, mul_assoc, ← Finset.mul_sum,
    Complex.re_ofReal_mul]

private lemma reInner_smul_right {N : ℕ} (r : ℝ) (u v : Fin N → ℂ) :
    (l2Inner u (r • v)).re = r * (l2Inner u v).re := by
  rw [reInner_symm, reInner_smul_left, reInner_symm]

private lemma reInner_I_left_self {N : ℕ} (u : Fin N → ℂ) :
    (l2Inner (Complex.I • u) u).re = 0 := by
  simp only [l2Inner, Pi.smul_apply, smul_eq_mul, Complex.re_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have h : Complex.I * u i * star (u i) = Complex.I * (Complex.normSq (u i) : ℂ) := by
    rw [mul_assoc, show u i * star (u i) = (Complex.normSq (u i) : ℂ) by
      simpa [Complex.star_def] using Complex.mul_conj (u i)]
  rw [h, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring

private lemma reInner_I_right_self {N : ℕ} (u : Fin N → ℂ) :
    (l2Inner u (Complex.I • u)).re = 0 := by
  rw [reInner_symm, reInner_I_left_self]

private lemma reInner_I_symm {N : ℕ} (u v : Fin N → ℂ) :
    (l2Inner (Complex.I • u) v).re = -(l2Inner (Complex.I • v) u).re := by
  simp only [l2Inner, Pi.smul_apply, smul_eq_mul, Complex.re_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hst : star (Complex.I * v i * star (u i)) = -(Complex.I * u i * star (v i)) := by
    rw [star_mul, star_mul, star_star]; simp only [Complex.star_def, Complex.conj_I]; ring
  rw [← Complex.conj_re (Complex.I * v i * star (u i)), ← Complex.star_def, hst,
    Complex.neg_re, neg_neg]

private lemma reInner_I_right {N : ℕ} (u v : Fin N → ℂ) :
    (l2Inner u (Complex.I • v)).re = -(l2Inner (Complex.I • u) v).re := by
  rw [reInner_symm, reInner_I_symm]

private lemma reInner_I_I {N : ℕ} (u v : Fin N → ℂ) :
    (l2Inner (Complex.I • u) (Complex.I • v)).re = (l2Inner u v).re := by
  simp only [l2Inner, Pi.smul_apply, smul_eq_mul, star_mul, Complex.star_def, Complex.conj_I]
  refine congrArg Complex.re (Finset.sum_congr rfl fun i _ ↦ ?_)
  calc Complex.I * u i * ((starRingEnd ℂ) (v i) * -Complex.I)
      = -(Complex.I * Complex.I) * (u i * (starRingEnd ℂ) (v i)) := by ring
    _ = u i * (starRingEnd ℂ) (v i) := by simp

private lemma two_mul_reInner_le_l2NormSq_add {N : ℕ} (S A : Fin N → ℂ) :
    2 * (l2Inner S A).re ≤ l2NormSq (S + A) := by
  have hexp : l2NormSq (S + A) = l2NormSq S + l2NormSq A + 2 * (l2Inner S A).re := by
    rw [l2NormSq_eq_l2Inner_re, reInner_add_left, reInner_add_right, reInner_add_right,
      ← l2NormSq_eq_l2Inner_re, ← l2NormSq_eq_l2Inner_re, reInner_symm A S]; ring
  linarith [l2NormSq_nonneg S, l2NormSq_nonneg A]

private lemma hasDerivWithinAt_l2Inner_re {N : ℕ} {s : Set ℝ} {t : ℝ}
    {u v : ℝ → (Fin N → ℂ)} {u' v' : Fin N → ℂ}
    (hu : HasDerivWithinAt u u' s t) (hv : HasDerivWithinAt v v' s t) :
    HasDerivWithinAt (fun y ↦ (l2Inner (u y) (v y)).re)
      ((l2Inner u' (v t)).re + (l2Inner (u t) v').re) s t := by
  have hsum : HasDerivWithinAt (fun y ↦ l2Inner (u y) (v y))
      (∑ i : Fin N, (u' i * star (v t i) + u t i * star (v' i))) s t := by
    unfold l2Inner
    refine HasDerivWithinAt.fun_sum fun i _ ↦ ?_
    have hui := (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ ℂ) i).hasFDerivAt
      |>.comp_hasDerivWithinAt t hu
    have hvi := (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ ℂ) i).hasFDerivAt
      |>.comp_hasDerivWithinAt t hv
    exact hui.mul hvi.star
  convert Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t hsum using 1
  · rfl
  · change (l2Inner u' (v t)).re + (l2Inner (u t) v').re =
      (∑ i : Fin N, (u' i * star (v t i) + u t i * star (v' i))).re
    simp only [l2Inner, Finset.sum_add_distrib, Complex.add_re, Complex.re_sum]

private lemma hasDerivWithinAt_l2NormSq {N : ℕ} {s : Set ℝ} {t : ℝ}
    {u : ℝ → (Fin N → ℂ)} {u' : Fin N → ℂ} (hu : HasDerivWithinAt u u' s t) :
    HasDerivWithinAt (fun y ↦ l2NormSq (u y)) (2 * (l2Inner u' (u t)).re) s t := by
  have h := hasDerivWithinAt_l2Inner_re hu hu
  simp only [← l2NormSq_eq_l2Inner_re, reInner_symm (u t) u', ← two_mul] at h; exact h

private lemma hasDerivWithinAt_mul_l2Inner_re {N : ℕ} {s : Set ℝ} {t : ℝ}
    {c : ℝ → ℝ} {c' : ℝ} {u v : ℝ → (Fin N → ℂ)} {u' v' : Fin N → ℂ}
    (hc : HasDerivWithinAt c c' s t) (hu : HasDerivWithinAt u u' s t)
    (hv : HasDerivWithinAt v v' s t) :
    HasDerivWithinAt (fun y ↦ c y * (l2Inner (u y) (v y)).re)
      (c' * (l2Inner (u t) (v t)).re + c t * ((l2Inner u' (v t)).re + (l2Inner (u t) v').re))
      s t :=
  hc.mul (hasDerivWithinAt_l2Inner_re hu hv)

private lemma hasDerivWithinAt_mul_l2NormSq {N : ℕ} {s : Set ℝ} {t : ℝ}
    {c : ℝ → ℝ} {c' : ℝ} {u : ℝ → (Fin N → ℂ)} {u' : Fin N → ℂ}
    (hc : HasDerivWithinAt c c' s t) (hu : HasDerivWithinAt u u' s t) :
    HasDerivWithinAt (fun y ↦ c y * l2NormSq (u y))
      (c' * l2NormSq (u t) + c t * (2 * (l2Inner u' (u t)).re)) s t :=
  hc.mul (hasDerivWithinAt_l2NormSq hu)

/-- Uniform Euclidean operator bound `‖Q(x) v‖² ≤ C_Q ‖v‖²` on `[0, ℓ]` for `C⁰` matrix
potentials. -/
theorem exists_l2NormSq_mulVec_le {N : ℕ} {ℓ : ℝ}
    {Q : ℝ → Matrix (Fin N) (Fin N) ℂ} (hQ : IsC0MatrixOn ℓ Q) :
    ∃ C_Q ≥ 0, ∀ x ∈ Icc 0 ℓ, ∀ v : Fin N → ℂ, l2NormSq (Q x *ᵥ v) ≤ C_Q * l2NormSq v := by
  rw [isC0MatrixOn_def] at hQ
  let qNorm : ℝ → ℝ := fun x ↦ ∑ i : Fin N, ∑ j : Fin N, Complex.normSq (Q x i j)
  have hqNorm_cont : ContinuousOn qNorm (Icc 0 ℓ) := by
    have hrow : ∀ i : Fin N, ContinuousOn (fun x ↦ ∑ j : Fin N, Complex.normSq (Q x i j))
        (Icc 0 ℓ) := fun i ↦ by
      have hgen : ∀ s : Finset (Fin N),
          ContinuousOn (fun x ↦ ∑ j ∈ s, Complex.normSq (Q x i j)) (Icc 0 ℓ) := fun s ↦
        Finset.induction_on s continuousOn_const fun j t hj iht ↦ by
          have hjc : ContinuousOn (fun x ↦ Complex.normSq (Q x i j)) (Icc 0 ℓ) :=
            Complex.continuous_normSq.comp_continuousOn (hQ i j)
          simp only [Finset.sum_insert hj]
          exact hjc.fun_add iht
      exact hgen Finset.univ
    have houter : ∀ s : Finset (Fin N),
        ContinuousOn (fun x ↦ ∑ i ∈ s, ∑ j : Fin N, Complex.normSq (Q x i j)) (Icc 0 ℓ) :=
      fun s ↦ Finset.induction_on s continuousOn_const fun i t hi ih ↦ by
        simp only [Finset.sum_insert hi]
        exact (hrow i).fun_add ih
    exact houter Finset.univ
  rcases isCompact_Icc.bddAbove_image hqNorm_cont with ⟨M, hM⟩
  refine ⟨max M 0, le_max_right M 0, fun x hx v ↦ ?_⟩
  have hqx : qNorm x ≤ max M 0 := le_trans (hM ⟨x, hx, rfl⟩) (le_max_left M 0)
  have hcs : l2NormSq (Q x *ᵥ v) ≤ qNorm x * l2NormSq v := by
    simp only [l2NormSq, Matrix.mulVec, dotProduct, qNorm]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Complex.normSq_eq_norm_sq]
    have hnorm : ‖∑ j : Fin N, Q x i j * v j‖ ≤ ∑ j : Fin N, ‖Q x i j‖ * ‖v j‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ (norm_mul _ _).le)
    calc ‖∑ j : Fin N, Q x i j * v j‖ ^ 2
        ≤ (∑ j : Fin N, ‖Q x i j‖ * ‖v j‖) ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (∑ j : Fin N, Q x i j * v j)]) hnorm
      _ ≤ (∑ j : Fin N, ‖Q x i j‖ ^ 2) * (∑ j : Fin N, ‖v j‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖Q x i j‖) (fun j ↦ ‖v j‖)
      _ = (∑ j : Fin N, Complex.normSq (Q x i j)) * ∑ j : Fin N, Complex.normSq (v j) := by
          simp_rw [Complex.normSq_eq_norm_sq]
  exact hcs.trans (mul_le_mul_of_nonneg_right hqx (l2NormSq_nonneg v))

end L2Algebra

/-! ### 2. Decoupled `L²` Carleman Estimate for `σ ∂_t - ∂_x^2` -/

section CarlemanEstimate

/-- Carleman weight function `φ(t, x) = (ℓ - x + 1)² - ε (t - t₀)²`. -/
def carlemanPhi (t₀ ℓ ε t x : ℝ) : ℝ :=
  (ℓ - x + 1) ^ 2 - ε * (t - t₀) ^ 2

/-- Time derivative `∂_t φ(t, x) = -2 ε (t - t₀)` of `carlemanPhi`. -/
def phiT (ε t₀ t : ℝ) : ℝ :=
  -2 * ε * (t - t₀)

/-- Spatial derivative `∂_x φ(t, x) = -2 (ℓ - x + 1)` of `carlemanPhi`. -/
def phiX (ℓ x : ℝ) : ℝ :=
  -2 * (ℓ - x + 1)

theorem carlemanPhi_def (t₀ ℓ ε t x : ℝ) :
    carlemanPhi t₀ ℓ ε t x = (ℓ - x + 1) ^ 2 - ε * (t - t₀) ^ 2 := by rfl

@[simp]
theorem phiT_apply (ε t₀ t : ℝ) : phiT ε t₀ t = -2 * ε * (t - t₀) := by rfl

@[simp]
theorem phiX_apply (ℓ x : ℝ) : phiX ℓ x = -2 * (ℓ - x + 1) := by rfl

theorem carlemanPhi_hasDerivAt_t (t₀ ℓ ε t x : ℝ) :
    HasDerivAt (fun τ ↦ carlemanPhi t₀ ℓ ε τ x) (phiT ε t₀ t) t := by
  have hd := (((hasDerivAt_id' t).sub_const t₀).fun_pow 2).const_mul ε
    |>.const_sub ((ℓ - x + 1) ^ 2)
  change HasDerivAt (fun τ ↦ carlemanPhi t₀ ℓ ε τ x) (phiT ε t₀ t) t
  convert hd using 1
  · rfl
  · simp only [phiT_apply]; ring

theorem carlemanPhi_hasDerivAt_x (t₀ ℓ ε t x : ℝ) :
    HasDerivAt (fun y ↦ carlemanPhi t₀ ℓ ε t y) (phiX ℓ x) x := by
  have hd := (((hasDerivAt_id' x).const_sub ℓ).add_const 1).fun_pow 2
    |>.sub_const (ε * (t - t₀) ^ 2)
  change HasDerivAt (fun y ↦ carlemanPhi t₀ ℓ ε t y) (phiX ℓ x) x
  convert hd using 1
  · rfl
  · simp only [phiX_apply]; ring

theorem phiT_hasDerivAt (ε t₀ t : ℝ) :
    HasDerivAt (phiT ε t₀) (-2 * ε) t := by
  have hd := ((hasDerivAt_id' t).sub_const t₀).const_mul (-2 * ε)
  change HasDerivAt (fun τ ↦ -2 * ε * (τ - t₀)) (-2 * ε) t
  convert hd using 1
  ring

theorem phiX_hasDerivAt (ℓ x : ℝ) :
    HasDerivAt (phiX ℓ) 2 x := by
  have hd := (((hasDerivAt_id' x).const_sub ℓ).add_const 1).const_mul (-2 : ℝ)
  change HasDerivAt (fun y ↦ -2 * (ℓ - y + 1)) 2 x
  convert hd using 1
  ring

private lemma phiX_sq_ge_four {ℓ x : ℝ} (hx : x ∈ Icc 0 ℓ) : 4 ≤ phiX ℓ x ^ 2 := by
  have h1 : 1 ≤ ℓ - x + 1 := by linarith [hx.2]
  have h2 : phiX ℓ x ^ 2 = 4 * (ℓ - x + 1) ^ 2 := by simp only [phiX_apply]; ring
  nlinarith

/-- Symmetric part `S z = -z_{xx} - s² φ_x² z + i b z_t - a s φ_t z` of the conjugated
operator `e^{s φ} (σ ∂_t - ∂_x^2) (e^{-s φ} z)`. -/
def carlemanS {N : ℕ} (σ : ℂ) (ℓ ε t₀ s : ℝ)
    (z zt zxx : ℝ → ℝ → (Fin N → ℂ)) (t x : ℝ) : Fin N → ℂ :=
  -zxx t x - (s ^ 2 * phiX ℓ x ^ 2) • z t x + σ.im • (Complex.I • zt t x) -
    (σ.re * s * phiT ε t₀ t) • z t x

/-- Antisymmetric part `A z = 2 s φ_x z_x + 2 s z + a z_t - i b s φ_t z` of the conjugated
operator `e^{s φ} (σ ∂_t - ∂_x^2) (e^{-s φ} z)`. -/
def carlemanA {N : ℕ} (σ : ℂ) (ℓ ε t₀ s : ℝ)
    (z zt zx : ℝ → ℝ → (Fin N → ℂ)) (t x : ℝ) : Fin N → ℂ :=
  (2 * s * phiX ℓ x) • zx t x + (2 * s) • z t x + σ.re • zt t x -
    (σ.im * s * phiT ε t₀ t) • (Complex.I • z t x)

theorem carlemanS_apply {N : ℕ} (σ : ℂ) (ℓ ε t₀ s : ℝ)
    (z zt zxx : ℝ → ℝ → (Fin N → ℂ)) (t x : ℝ) :
    carlemanS σ ℓ ε t₀ s z zt zxx t x =
      -zxx t x - (s ^ 2 * phiX ℓ x ^ 2) • z t x + σ.im • (Complex.I • zt t x) -
        (σ.re * s * phiT ε t₀ t) • z t x := by rfl

theorem carlemanA_apply {N : ℕ} (σ : ℂ) (ℓ ε t₀ s : ℝ)
    (z zt zx : ℝ → ℝ → (Fin N → ℂ)) (t x : ℝ) :
    carlemanA σ ℓ ε t₀ s z zt zx t x =
      (2 * s * phiX ℓ x) • zx t x + (2 * s) • z t x + σ.re • zt t x -
        (σ.im * s * phiT ε t₀ t) • (Complex.I • z t x) := by rfl

private def fluxP {N : ℕ} (σ : ℂ) (ℓ ε t₀ s : ℝ)
    (z zx : ℝ → ℝ → (Fin N → ℂ)) (t x : ℝ) : ℝ :=
  σ.re * l2NormSq (zx t x) + (-σ.re * s ^ 2 * phiX ℓ x ^ 2) * l2NormSq (z t x) +
    (2 * σ.im * s * phiX ℓ x) * (l2Inner (Complex.I • z t x) (zx t x)).re +
    (-Complex.normSq σ * s * phiT ε t₀ t) * l2NormSq (z t x)

private def fluxPt {N : ℕ} (σ : ℂ) (ℓ ε t₀ s : ℝ)
    (z zt zx ztx : ℝ → ℝ → (Fin N → ℂ)) (t x : ℝ) : ℝ :=
  σ.re * (2 * (l2Inner (ztx t x) (zx t x)).re) +
    (-σ.re * s ^ 2 * phiX ℓ x ^ 2) * (2 * (l2Inner (zt t x) (z t x)).re) +
    (2 * σ.im * s * phiX ℓ x) *
      ((l2Inner (Complex.I • zt t x) (zx t x)).re + (l2Inner (Complex.I • z t x) (ztx t x)).re) +
    (2 * ε * Complex.normSq σ * s * l2NormSq (z t x) +
      (-Complex.normSq σ * s * phiT ε t₀ t) * (2 * (l2Inner (zt t x) (z t x)).re))

private def fluxQ {N : ℕ} (σ : ℂ) (ℓ ε t₀ s : ℝ)
    (z zt zx : ℝ → ℝ → (Fin N → ℂ)) (t x : ℝ) : ℝ :=
  (-2 * s * phiX ℓ x) * l2NormSq (zx t x) +
    (-4 * s) * (l2Inner (zx t x) (z t x)).re +
    (-2 * σ.re) * (l2Inner (zx t x) (zt t x)).re +
    (2 * σ.im * s * phiT ε t₀ t) * (l2Inner (zx t x) (Complex.I • z t x)).re +
    (-2 * s ^ 3 * phiX ℓ x ^ 3) * l2NormSq (z t x) +
    (-2 * σ.im * s * phiX ℓ x) * (l2Inner (Complex.I • z t x) (zt t x)).re +
    (-2 * σ.re * s ^ 2 * phiT ε t₀ t * phiX ℓ x) * l2NormSq (z t x)

private def fluxQx {N : ℕ} (σ : ℂ) (ℓ ε t₀ s : ℝ)
    (z zt zx zxx ztx : ℝ → ℝ → (Fin N → ℂ)) (t x : ℝ) : ℝ :=
  (-4 * s * l2NormSq (zx t x) +
      (-2 * s * phiX ℓ x) * (2 * (l2Inner (zxx t x) (zx t x)).re)) +
    (-4 * s) * ((l2Inner (zxx t x) (z t x)).re + (l2Inner (zx t x) (zx t x)).re) +
    (-2 * σ.re) * ((l2Inner (zxx t x) (zt t x)).re + (l2Inner (zx t x) (ztx t x)).re) +
    (2 * σ.im * s * phiT ε t₀ t) *
      ((l2Inner (zxx t x) (Complex.I • z t x)).re + (l2Inner (zx t x) (Complex.I • zx t x)).re) +
    (-12 * s ^ 3 * phiX ℓ x ^ 2 * l2NormSq (z t x) +
      (-2 * s ^ 3 * phiX ℓ x ^ 3) * (2 * (l2Inner (zx t x) (z t x)).re)) +
    ((-4 * σ.im * s) * (l2Inner (Complex.I • z t x) (zt t x)).re +
      (-2 * σ.im * s * phiX ℓ x) *
        ((l2Inner (Complex.I • zx t x) (zt t x)).re + (l2Inner (Complex.I • z t x) (ztx t x)).re)) +
    ((-4 * σ.re * s ^ 2 * phiT ε t₀ t) * l2NormSq (z t x) +
      (-2 * σ.re * s ^ 2 * phiT ε t₀ t * phiX ℓ x) * (2 * (l2Inner (zx t x) (z t x)).re))

private lemma fluxP_hasDerivWithinAt_t {N : ℕ} {σ : ℂ} {a b ℓ ε t₀ s : ℝ}
    {z zt zx ztx : ℝ → ℝ → (Fin N → ℂ)} {t x : ℝ}
    (hz : HasDerivWithinAt (fun τ ↦ z τ x) (zt t x) (Icc a b) t)
    (hzx : HasDerivWithinAt (fun τ ↦ zx τ x) (ztx t x) (Icc a b) t) :
    HasDerivWithinAt (fun τ ↦ fluxP σ ℓ ε t₀ s z zx τ x)
      (fluxPt σ ℓ ε t₀ s z zt zx ztx t x) (Icc a b) t := by
  have h1 := hasDerivWithinAt_mul_l2NormSq (hasDerivWithinAt_const t (Icc a b) σ.re) hzx
  have h2 := hasDerivWithinAt_mul_l2NormSq
    (hasDerivWithinAt_const t (Icc a b) (-σ.re * s ^ 2 * phiX ℓ x ^ 2)) hz
  have hIz : HasDerivWithinAt (fun τ ↦ Complex.I • z τ x) (Complex.I • zt t x) (Icc a b) t :=
    hz.const_smul Complex.I
  have h3 := hasDerivWithinAt_mul_l2Inner_re
    (hasDerivWithinAt_const t (Icc a b) (2 * σ.im * s * phiX ℓ x)) hIz hzx
  have h4c : HasDerivWithinAt (fun τ ↦ -Complex.normSq σ * s * phiT ε t₀ τ)
      (2 * ε * Complex.normSq σ * s) (Icc a b) t := by
    have hd := ((phiT_hasDerivAt ε t₀ t).hasDerivWithinAt (s := Icc a b)).const_mul
      (-Complex.normSq σ * s)
    convert hd using 1
    ring
  have h4 := hasDerivWithinAt_mul_l2NormSq h4c hz
  convert ((h1.add h2).add h3).add h4 using 1
  · rfl
  · simp only [fluxPt, zero_mul, zero_add]

private lemma fluxQ_hasDerivWithinAt_x {N : ℕ} {σ : ℂ} {ℓ ε t₀ s : ℝ}
    {z zt zx zxx ztx : ℝ → ℝ → (Fin N → ℂ)} {t x : ℝ}
    (hz : HasDerivWithinAt (fun y ↦ z t y) (zx t x) (Icc 0 ℓ) x)
    (hzx : HasDerivWithinAt (fun y ↦ zx t y) (zxx t x) (Icc 0 ℓ) x)
    (hzt : HasDerivWithinAt (fun y ↦ zt t y) (ztx t x) (Icc 0 ℓ) x) :
    HasDerivWithinAt (fun y ↦ fluxQ σ ℓ ε t₀ s z zt zx t y)
      (fluxQx σ ℓ ε t₀ s z zt zx zxx ztx t x) (Icc 0 ℓ) x := by
  have hIz : HasDerivWithinAt (fun y ↦ Complex.I • z t y) (Complex.I • zx t x) (Icc 0 ℓ) x :=
    hz.const_smul Complex.I
  have h1c : HasDerivWithinAt (fun y ↦ -2 * s * phiX ℓ y) (-4 * s) (Icc 0 ℓ) x := by
    have hd := ((phiX_hasDerivAt ℓ x).hasDerivWithinAt (s := Icc 0 ℓ)).const_mul (-2 * s)
    convert hd using 1; ring
  have h1 := hasDerivWithinAt_mul_l2NormSq h1c hzx
  have h2 := hasDerivWithinAt_mul_l2Inner_re (hasDerivWithinAt_const x (Icc 0 ℓ) (-4 * s)) hzx hz
  have h3 := hasDerivWithinAt_mul_l2Inner_re
    (hasDerivWithinAt_const x (Icc 0 ℓ) (-2 * σ.re)) hzx hzt
  have h4 := hasDerivWithinAt_mul_l2Inner_re
    (hasDerivWithinAt_const x (Icc 0 ℓ) (2 * σ.im * s * phiT ε t₀ t)) hzx hIz
  have h5c : HasDerivWithinAt (fun y ↦ -2 * s ^ 3 * phiX ℓ y ^ 3)
      (-12 * s ^ 3 * phiX ℓ x ^ 2) (Icc 0 ℓ) x := by
    have hd := (((phiX_hasDerivAt ℓ x).hasDerivWithinAt (s := Icc 0 ℓ)).fun_pow 3).const_mul
      (-2 * s ^ 3)
    convert hd using 1; ring
  have h5 := hasDerivWithinAt_mul_l2NormSq h5c hz
  have h6c : HasDerivWithinAt (fun y ↦ -2 * σ.im * s * phiX ℓ y) (-4 * σ.im * s) (Icc 0 ℓ) x := by
    have hd := ((phiX_hasDerivAt ℓ x).hasDerivWithinAt (s := Icc 0 ℓ)).const_mul (-2 * σ.im * s)
    convert hd using 1; ring
  have h6 := hasDerivWithinAt_mul_l2Inner_re h6c hIz hzt
  have h7c : HasDerivWithinAt (fun y ↦ -2 * σ.re * s ^ 2 * phiT ε t₀ t * phiX ℓ y)
      (-4 * σ.re * s ^ 2 * phiT ε t₀ t) (Icc 0 ℓ) x := by
    have hd := ((phiX_hasDerivAt ℓ x).hasDerivWithinAt (s := Icc 0 ℓ)).const_mul
      (-2 * σ.re * s ^ 2 * phiT ε t₀ t)
    convert hd using 1; ring
  have h7 := hasDerivWithinAt_mul_l2NormSq h7c hz
  convert (((((h1.add h2).add h3).add h4).add h5).add h6).add h7 using 1
  · rfl
  · simp only [fluxQx, zero_mul, zero_add]

private lemma carleman_pointwise_identity {N : ℕ} (σ : ℂ) (ℓ ε t₀ s : ℝ)
    (z zt zx zxx ztx : ℝ → ℝ → (Fin N → ℂ)) (t x : ℝ) :
    2 * (l2Inner (carlemanS σ ℓ ε t₀ s z zt zxx t x)
      (carlemanA σ ℓ ε t₀ s z zt zx t x)).re =
      fluxPt σ ℓ ε t₀ s z zt zx ztx t x + fluxQx σ ℓ ε t₀ s z zt zx zxx ztx t x +
      8 * s * l2NormSq (zx t x) +
      (8 * s ^ 3 * phiX ℓ x ^ 2 - 2 * ε * Complex.normSq σ * s) * l2NormSq (z t x) := by
  simp only [carlemanS, carlemanA, fluxPt, fluxQx]
  simp only [reInner_add_left, reInner_sub_left, reInner_neg_left, reInner_smul_left,
    reInner_add_right, reInner_sub_right, reInner_smul_right]
  rw [reInner_I_I, reInner_I_left_self, reInner_I_right_self]
  simp only [reInner_I_right, reInner_symm (z t x) (zx t x), reInner_symm (z t x) (zt t x),
    reInner_symm (zx t x) (ztx t x), reInner_I_symm (zx t x) (zt t x),
    reInner_I_symm (z t x) (zt t x)]
  simp only [← l2NormSq_eq_l2Inner_re, reInner_I_left_self]
  have hns : Complex.normSq σ = σ.re ^ 2 + σ.im ^ 2 := by rw [Complex.normSq_apply]; ring
  rw [hns]
  ring

private lemma integral_eq_sub_of_hasDerivWithinAt_Icc {c d : ℝ} (hcd : c ≤ d) {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ Icc c d, HasDerivWithinAt f (f' x) (Icc c d) x)
    (hf' : ContinuousOn f' (Icc c d)) :
    ∫ x in c..d, f' x = f d - f c :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hcd
    (fun x hx ↦ (hf x hx).continuousWithinAt)
    (fun x hx ↦ (hf x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2))
    (hf'.intervalIntegrable_of_Icc hcd)

private lemma phiT_continuousOn_prod {K : Set (ℝ × ℝ)} (ε t₀ : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ phiT ε t₀ p.1) K :=
  (continuous_const.mul (continuous_fst.sub continuous_const)).continuousOn

private lemma phiX_continuousOn_prod {K : Set (ℝ × ℝ)} (ℓ : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ phiX ℓ p.2) K :=
  (continuous_const.mul ((continuous_const.sub continuous_snd).add continuous_const)).continuousOn

theorem continuous_exp_mul_carlemanPhi (t₀ ℓ ε c : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ Real.exp (c * carlemanPhi t₀ ℓ ε p.1 p.2)) := by
  unfold carlemanPhi
  exact Real.continuous_exp.comp (continuous_const.mul
    ((((continuous_const.sub continuous_snd).add continuous_const).pow 2).sub
      (continuous_const.mul ((continuous_fst.sub continuous_const).pow 2))))

private lemma continuousOn_reInner_prod {N : ℕ} {K : Set (ℝ × ℝ)} {u v : ℝ × ℝ → (Fin N → ℂ)}
    (hu : ContinuousOn u K) (hv : ContinuousOn v K) :
    ContinuousOn (fun p : ℝ × ℝ ↦ (l2Inner (u p) (v p)).re) K :=
  Complex.continuous_re.comp_continuousOn (l2Inner_continuous.comp_continuousOn (hu.prodMk hv))

private lemma fluxP_continuousOn {N : ℕ} {σ : ℂ} {a b ℓ ε t₀ s : ℝ}
    {z zt zx ztx : ℝ → ℝ → (Fin N → ℂ)}
    (hz : ContinuousOn (fun p : ℝ × ℝ ↦ z p.1 p.2) (Icc a b ×ˢ Icc 0 ℓ))
    (hzt : ContinuousOn (fun p : ℝ × ℝ ↦ zt p.1 p.2) (Icc a b ×ˢ Icc 0 ℓ))
    (hzx : ContinuousOn (fun p : ℝ × ℝ ↦ zx p.1 p.2) (Icc a b ×ˢ Icc 0 ℓ))
    (hztx : ContinuousOn (fun p : ℝ × ℝ ↦ ztx p.1 p.2) (Icc a b ×ˢ Icc 0 ℓ)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ fluxPt σ ℓ ε t₀ s z zt zx ztx p.1 p.2)
      (Icc a b ×ˢ Icc 0 ℓ) := by
  let K := Icc a b ×ˢ Icc 0 ℓ
  have hns : ∀ u : ℝ × ℝ → (Fin N → ℂ), ContinuousOn u K →
      ContinuousOn (fun p ↦ l2NormSq (u p)) K := fun _ hu ↦ l2NormSq_continuous.comp_continuousOn hu
  have hphiT := phiT_continuousOn_prod (K := K) ε t₀
  have hphiX := phiX_continuousOn_prod (K := K) ℓ
  have hIz : ContinuousOn (fun p : ℝ × ℝ ↦ Complex.I • z p.1 p.2) K :=
    (continuousOn_const (c := Complex.I)).smul hz
  have hIzt : ContinuousOn (fun p : ℝ × ℝ ↦ Complex.I • zt p.1 p.2) K :=
    (continuousOn_const (c := Complex.I)).smul hzt
  unfold fluxPt
  have ht1 : ContinuousOn (fun p : ℝ × ℝ ↦
      σ.re * (2 * (l2Inner (ztx p.1 p.2) (zx p.1 p.2)).re)) K :=
    (continuousOn_const (c := σ.re)).mul
      ((continuousOn_const (c := (2 : ℝ))).mul (continuousOn_reInner_prod hztx hzx))
  have ht2 : ContinuousOn (fun p : ℝ × ℝ ↦
      (-σ.re * s ^ 2 * phiX ℓ p.2 ^ 2) * (2 * (l2Inner (zt p.1 p.2) (z p.1 p.2)).re)) K :=
    ((continuousOn_const (c := -σ.re * s ^ 2)).mul (hphiX.pow 2)).mul
      ((continuousOn_const (c := (2 : ℝ))).mul (continuousOn_reInner_prod hzt hz))
  have ht3 : ContinuousOn (fun p : ℝ × ℝ ↦
      (2 * σ.im * s * phiX ℓ p.2) * ((l2Inner (Complex.I • zt p.1 p.2) (zx p.1 p.2)).re +
        (l2Inner (Complex.I • z p.1 p.2) (ztx p.1 p.2)).re)) K :=
    ((continuousOn_const (c := 2 * σ.im * s)).mul hphiX).mul
      ((continuousOn_reInner_prod hIzt hzx).add (continuousOn_reInner_prod hIz hztx))
  have ht4 : ContinuousOn (fun p : ℝ × ℝ ↦
      2 * ε * Complex.normSq σ * s * l2NormSq (z p.1 p.2) +
        (-Complex.normSq σ * s * phiT ε t₀ p.1) * (2 * (l2Inner (zt p.1 p.2) (z p.1 p.2)).re))
      K :=
    ((continuousOn_const (c := 2 * ε * Complex.normSq σ * s)).mul (hns _ hz)).add
      (((continuousOn_const (c := -Complex.normSq σ * s)).mul hphiT).mul
        ((continuousOn_const (c := (2 : ℝ))).mul (continuousOn_reInner_prod hzt hz)))
  exact ((ht1.add ht2).add ht3).add ht4

private lemma fluxQ_continuousOn {N : ℕ} {σ : ℂ} {a b ℓ ε t₀ s : ℝ}
    {z zt zx zxx ztx : ℝ → ℝ → (Fin N → ℂ)}
    (hz : ContinuousOn (fun p : ℝ × ℝ ↦ z p.1 p.2) (Icc a b ×ˢ Icc 0 ℓ))
    (hzt : ContinuousOn (fun p : ℝ × ℝ ↦ zt p.1 p.2) (Icc a b ×ˢ Icc 0 ℓ))
    (hzx : ContinuousOn (fun p : ℝ × ℝ ↦ zx p.1 p.2) (Icc a b ×ˢ Icc 0 ℓ))
    (hzxx : ContinuousOn (fun p : ℝ × ℝ ↦ zxx p.1 p.2) (Icc a b ×ˢ Icc 0 ℓ))
    (hztx : ContinuousOn (fun p : ℝ × ℝ ↦ ztx p.1 p.2) (Icc a b ×ˢ Icc 0 ℓ)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ fluxQx σ ℓ ε t₀ s z zt zx zxx ztx p.1 p.2)
      (Icc a b ×ˢ Icc 0 ℓ) := by
  let K := Icc a b ×ˢ Icc 0 ℓ
  have hns : ∀ u : ℝ × ℝ → (Fin N → ℂ), ContinuousOn u K →
      ContinuousOn (fun p ↦ l2NormSq (u p)) K := fun _ hu ↦ l2NormSq_continuous.comp_continuousOn hu
  have hphiT := phiT_continuousOn_prod (K := K) ε t₀
  have hphiX := phiX_continuousOn_prod (K := K) ℓ
  have hIz : ContinuousOn (fun p : ℝ × ℝ ↦ Complex.I • z p.1 p.2) K :=
    (continuousOn_const (c := Complex.I)).smul hz
  have hIzx : ContinuousOn (fun p : ℝ × ℝ ↦ Complex.I • zx p.1 p.2) K :=
    (continuousOn_const (c := Complex.I)).smul hzx
  unfold fluxQx
  have hq1 : ContinuousOn (fun p : ℝ × ℝ ↦ -4 * s * l2NormSq (zx p.1 p.2) +
      (-2 * s * phiX ℓ p.2) * (2 * (l2Inner (zxx p.1 p.2) (zx p.1 p.2)).re)) K :=
    ((continuousOn_const (c := -4 * s)).mul (hns _ hzx)).add
      (((continuousOn_const (c := -2 * s)).mul hphiX).mul
        ((continuousOn_const (c := (2 : ℝ))).mul (continuousOn_reInner_prod hzxx hzx)))
  have hq2 : ContinuousOn (fun p : ℝ × ℝ ↦
      (-4 * s) * ((l2Inner (zxx p.1 p.2) (z p.1 p.2)).re +
        (l2Inner (zx p.1 p.2) (zx p.1 p.2)).re)) K :=
    (continuousOn_const (c := -4 * s)).mul
      ((continuousOn_reInner_prod hzxx hz).add (continuousOn_reInner_prod hzx hzx))
  have hq3 : ContinuousOn (fun p : ℝ × ℝ ↦
      (-2 * σ.re) * ((l2Inner (zxx p.1 p.2) (zt p.1 p.2)).re +
        (l2Inner (zx p.1 p.2) (ztx p.1 p.2)).re)) K :=
    (continuousOn_const (c := -2 * σ.re)).mul
      ((continuousOn_reInner_prod hzxx hzt).add (continuousOn_reInner_prod hzx hztx))
  have hq4 : ContinuousOn (fun p : ℝ × ℝ ↦
      (2 * σ.im * s * phiT ε t₀ p.1) * ((l2Inner (zxx p.1 p.2) (Complex.I • z p.1 p.2)).re +
        (l2Inner (zx p.1 p.2) (Complex.I • zx p.1 p.2)).re)) K :=
    ((continuousOn_const (c := 2 * σ.im * s)).mul hphiT).mul
      ((continuousOn_reInner_prod hzxx hIz).add (continuousOn_reInner_prod hzx hIzx))
  have hq5 : ContinuousOn (fun p : ℝ × ℝ ↦
      -12 * s ^ 3 * phiX ℓ p.2 ^ 2 * l2NormSq (z p.1 p.2) +
        (-2 * s ^ 3 * phiX ℓ p.2 ^ 3) * (2 * (l2Inner (zx p.1 p.2) (z p.1 p.2)).re)) K :=
    (((continuousOn_const (c := -12 * s ^ 3)).mul (hphiX.pow 2)).mul (hns _ hz)).add
      (((continuousOn_const (c := -2 * s ^ 3)).mul (hphiX.pow 3)).mul
        ((continuousOn_const (c := (2 : ℝ))).mul (continuousOn_reInner_prod hzx hz)))
  have hq6 : ContinuousOn (fun p : ℝ × ℝ ↦
      (-4 * σ.im * s) * (l2Inner (Complex.I • z p.1 p.2) (zt p.1 p.2)).re +
        (-2 * σ.im * s * phiX ℓ p.2) * ((l2Inner (Complex.I • zx p.1 p.2) (zt p.1 p.2)).re +
          (l2Inner (Complex.I • z p.1 p.2) (ztx p.1 p.2)).re)) K :=
    ((continuousOn_const (c := -4 * σ.im * s)).mul (continuousOn_reInner_prod hIz hzt)).add
      (((continuousOn_const (c := -2 * σ.im * s)).mul hphiX).mul
        ((continuousOn_reInner_prod hIzx hzt).add (continuousOn_reInner_prod hIz hztx)))
  have hq7 : ContinuousOn (fun p : ℝ × ℝ ↦
      (-4 * σ.re * s ^ 2 * phiT ε t₀ p.1) * l2NormSq (z p.1 p.2) +
        (-2 * σ.re * s ^ 2 * phiT ε t₀ p.1 * phiX ℓ p.2) *
          (2 * (l2Inner (zx p.1 p.2) (z p.1 p.2)).re)) K :=
    (((continuousOn_const (c := -4 * σ.re * s ^ 2)).mul hphiT).mul (hns _ hz)).add
      ((((continuousOn_const (c := -2 * σ.re * s ^ 2)).mul hphiT).mul hphiX).mul
        ((continuousOn_const (c := (2 : ℝ))).mul (continuousOn_reInner_prod hzx hz)))
  exact (((((hq1.add hq2).add hq3).add hq4).add hq5).add hq6).add hq7

theorem continuousOn_intervalIntegral_box {a b c d : ℝ} (hcd : c ≤ d) {F : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ Icc c d)) :
    ContinuousOn (fun t ↦ ∫ x in c..d, F t x) (Icc a b) := by
  intro t₀ ht₀
  rcases (isCompact_Icc.prod isCompact_Icc).bddAbove_image hF.norm with ⟨M, hM⟩
  refine intervalIntegral.continuousWithinAt_of_dominated_interval (bound := fun _ ↦ M) ?_ ?_
    intervalIntegrable_const ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [uIoc_of_le hcd]
    exact (hF.comp (Continuous.prodMk continuous_const continuous_id).continuousOn
      (fun x hx ↦ ⟨ht, Ioc_subset_Icc_self hx⟩)).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [self_mem_nhdsWithin] with t ht
    filter_upwards with x hx
    rw [uIoc_of_le hcd] at hx
    exact hM ⟨(t, x), ⟨ht, Ioc_subset_Icc_self hx⟩, rfl⟩
  · filter_upwards with x hx
    rw [uIoc_of_le hcd] at hx
    exact (hF.comp (Continuous.prodMk continuous_id continuous_const).continuousOn
      (fun t ht ↦ ⟨ht, Ioc_subset_Icc_self hx⟩)) t₀ ht₀

private lemma carlemanS_continuousOn {N : ℕ} {σ : ℂ} {a b ℓ ε t₀ s : ℝ}
    {z zt zxx : ℝ → ℝ → (Fin N → ℂ)}
    (hz : ContinuousOn (Function.uncurry z) (Icc a b ×ˢ Icc 0 ℓ))
    (hzt : ContinuousOn (Function.uncurry zt) (Icc a b ×ˢ Icc 0 ℓ))
    (hzxx : ContinuousOn (Function.uncurry zxx) (Icc a b ×ˢ Icc 0 ℓ)) :
    ContinuousOn (Function.uncurry (carlemanS σ ℓ ε t₀ s z zt zxx)) (Icc a b ×ˢ Icc 0 ℓ) := by
  have hphiT := phiT_continuousOn_prod (K := Icc a b ×ˢ Icc 0 ℓ) ε t₀
  have hphiX := phiX_continuousOn_prod (K := Icc a b ×ˢ Icc 0 ℓ) ℓ
  have hIzt : ContinuousOn (fun p : ℝ × ℝ ↦ σ.im • (Complex.I • zt p.1 p.2))
      (Icc a b ×ˢ Icc 0 ℓ) :=
    (continuousOn_const (c := σ.im)).smul ((continuousOn_const (c := Complex.I)).smul hzt)
  exact ((hzxx.neg.sub (((continuousOn_const (c := s ^ 2)).mul (hphiX.pow 2)).smul hz)).add
    hIzt).sub (((continuousOn_const (c := σ.re * s)).mul hphiT).smul hz)

private lemma carlemanA_continuousOn {N : ℕ} {σ : ℂ} {a b ℓ ε t₀ s : ℝ}
    {z zt zx : ℝ → ℝ → (Fin N → ℂ)}
    (hz : ContinuousOn (Function.uncurry z) (Icc a b ×ˢ Icc 0 ℓ))
    (hzt : ContinuousOn (Function.uncurry zt) (Icc a b ×ˢ Icc 0 ℓ))
    (hzx : ContinuousOn (Function.uncurry zx) (Icc a b ×ˢ Icc 0 ℓ)) :
    ContinuousOn (Function.uncurry (carlemanA σ ℓ ε t₀ s z zt zx)) (Icc a b ×ˢ Icc 0 ℓ) := by
  have hphiT := phiT_continuousOn_prod (K := Icc a b ×ˢ Icc 0 ℓ) ε t₀
  have hphiX := phiX_continuousOn_prod (K := Icc a b ×ˢ Icc 0 ℓ) ℓ
  have hIz : ContinuousOn (fun p : ℝ × ℝ ↦ (σ.im * s * phiT ε t₀ p.1) • (Complex.I • z p.1 p.2))
      (Icc a b ×ˢ Icc 0 ℓ) :=
    ((continuousOn_const (c := σ.im * s)).mul hphiT).smul
      ((continuousOn_const (c := Complex.I)).smul hz)
  exact (((((continuousOn_const (c := 2 * s)).mul hphiX).smul hzx).add
    ((continuousOn_const (c := 2 * s)).smul hz)).add
    ((continuousOn_const (c := σ.re)).smul hzt)).sub hIz

theorem continuousOn_slice_t {α : Type*} [TopologicalSpace α] {a b c d : ℝ}
    {F : ℝ → ℝ → α} (hF : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ Icc c d))
    {x : ℝ} (hx : x ∈ Icc c d) :
    ContinuousOn (fun t ↦ F t x) (Icc a b) :=
  hF.comp (Continuous.prodMk continuous_id continuous_const).continuousOn fun _ ht ↦ ⟨ht, hx⟩

theorem continuousOn_slice_x {α : Type*} [TopologicalSpace α] {a b c d : ℝ}
    {F : ℝ → ℝ → α} (hF : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ Icc c d))
    {t : ℝ} (ht : t ∈ Icc a b) :
    ContinuousOn (fun x ↦ F t x) (Icc c d) :=
  hF.comp (Continuous.prodMk continuous_const continuous_id).continuousOn fun _ hx ↦ ⟨ht, hx⟩

theorem doubleIntegral_mono_on {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) {f g : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ Icc c d))
    (hg : ContinuousOn (Function.uncurry g) (Icc a b ×ˢ Icc c d))
    (hle : ∀ t ∈ Icc a b, ∀ x ∈ Icc c d, f t x ≤ g t x) :
    ∫ t in a..b, ∫ x in c..d, f t x ≤ ∫ t in a..b, ∫ x in c..d, g t x := by
  refine intervalIntegral.integral_mono_on hab
    ((continuousOn_intervalIntegral_box hcd hf).intervalIntegrable_of_Icc hab)
    ((continuousOn_intervalIntegral_box hcd hg).intervalIntegrable_of_Icc hab) fun t ht ↦ ?_
  refine intervalIntegral.integral_mono_on hcd
    ((continuousOn_slice_x hf ht).intervalIntegrable_of_Icc hcd)
    ((continuousOn_slice_x hg ht).intervalIntegrable_of_Icc hcd)
    (hle t ht)

theorem doubleIntegral_add {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) {f g : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ Icc c d))
    (hg : ContinuousOn (Function.uncurry g) (Icc a b ×ˢ Icc c d)) :
    ∫ t in a..b, ∫ x in c..d, (f t x + g t x) =
      (∫ t in a..b, ∫ x in c..d, f t x) + ∫ t in a..b, ∫ x in c..d, g t x := by
  have hinner : ∀ t ∈ Icc a b,
      ∫ x in c..d, (f t x + g t x) = (∫ x in c..d, f t x) + ∫ x in c..d, g t x := fun t ht ↦
    intervalIntegral.integral_add
      ((continuousOn_slice_x hf ht).intervalIntegrable_of_Icc hcd)
      ((continuousOn_slice_x hg ht).intervalIntegrable_of_Icc hcd)
  rw [intervalIntegral.integral_congr fun t ht ↦ hinner t (by simpa [uIcc_of_le hab] using ht)]
  exact intervalIntegral.integral_add
    ((continuousOn_intervalIntegral_box hcd hf).intervalIntegrable_of_Icc hab)
    ((continuousOn_intervalIntegral_box hcd hg).intervalIntegrable_of_Icc hab)

/-- Decoupled `L²` Carleman estimate for `σ ∂_t - ∂_x^2` on `[a, b] × [0, ℓ]` for any `σ : ℂ`
and any `z` with continuous space-time derivatives up to `z_{xx}` and `z_{tx} = z_{xt}` vanishing
along `{a, b} × [0, ℓ]` and `[a, b] × {0, ℓ}`. -/
theorem carleman_l2_estimate {N : ℕ} {σ : ℂ} {a b ℓ ε t₀ s : ℝ}
    (hab : a ≤ b) (hℓ : 0 ≤ ℓ) (hs : 0 ≤ s)
    {z zt zx zxx ztx : ℝ → ℝ → (Fin N → ℂ)}
    (hz_cont : ContinuousOn (Function.uncurry z) (Icc a b ×ˢ Icc 0 ℓ))
    (hzt_cont : ContinuousOn (Function.uncurry zt) (Icc a b ×ˢ Icc 0 ℓ))
    (hzx_cont : ContinuousOn (Function.uncurry zx) (Icc a b ×ˢ Icc 0 ℓ))
    (hzxx_cont : ContinuousOn (Function.uncurry zxx) (Icc a b ×ˢ Icc 0 ℓ))
    (hztx_cont : ContinuousOn (Function.uncurry ztx) (Icc a b ×ˢ Icc 0 ℓ))
    (hz_t : ∀ x ∈ Icc 0 ℓ, ∀ t ∈ Icc a b, HasDerivWithinAt (fun τ ↦ z τ x) (zt t x) (Icc a b) t)
    (hzx_t : ∀ x ∈ Icc 0 ℓ, ∀ t ∈ Icc a b, HasDerivWithinAt (fun τ ↦ zx τ x) (ztx t x) (Icc a b) t)
    (hz_x : ∀ t ∈ Icc a b, ∀ x ∈ Icc 0 ℓ, HasDerivWithinAt (fun y ↦ z t y) (zx t x) (Icc 0 ℓ) x)
    (hzx_x : ∀ t ∈ Icc a b, ∀ x ∈ Icc 0 ℓ, HasDerivWithinAt (fun y ↦ zx t y) (zxx t x) (Icc 0 ℓ) x)
    (hzt_x : ∀ t ∈ Icc a b, ∀ x ∈ Icc 0 ℓ, HasDerivWithinAt (fun y ↦ zt t y) (ztx t x) (Icc 0 ℓ) x)
    (hb_t : ∀ x ∈ Icc 0 ℓ, z a x = 0 ∧ zx a x = 0 ∧ z b x = 0 ∧ zx b x = 0)
    (hb_x : ∀ t ∈ Icc a b,
      z t 0 = 0 ∧ zx t 0 = 0 ∧ zt t 0 = 0 ∧ z t ℓ = 0 ∧ zx t ℓ = 0 ∧ zt t ℓ = 0) :
    (32 * s ^ 3 - 2 * ε * Complex.normSq σ * s) *
        ∫ t in a..b, ∫ x in 0..ℓ, l2NormSq (z t x) ≤
      ∫ t in a..b, ∫ x in 0..ℓ,
        l2NormSq (carlemanS σ ℓ ε t₀ s z zt zxx t x + carlemanA σ ℓ ε t₀ s z zt zx t x) := by
  let Pt := fluxPt σ ℓ ε t₀ s z zt zx ztx
  let Qx := fluxQx σ ℓ ε t₀ s z zt zx zxx ztx
  have hPt_cont : ContinuousOn (Function.uncurry Pt) (Icc a b ×ˢ Icc 0 ℓ) :=
    fluxP_continuousOn hz_cont hzt_cont hzx_cont hztx_cont
  have hQx_cont : ContinuousOn (Function.uncurry Qx) (Icc a b ×ˢ Icc 0 ℓ) :=
    fluxQ_continuousOn hz_cont hzt_cont hzx_cont hzxx_cont hztx_cont
  have hPt_zero : ∫ t in a..b, ∫ x in 0..ℓ, Pt t x = 0 := by
    have hint : IntegrableOn (Function.uncurry Pt) (uIoc a b ×ˢ uIoc 0 ℓ) volume := by
      refine (hPt_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set ?_
      exact prod_mono (by rw [uIoc_of_le hab]; exact Ioc_subset_Icc_self)
        (by rw [uIoc_of_le hℓ]; exact Ioc_subset_Icc_self)
    rw [MeasureTheory.intervalIntegral_intervalIntegral_swap hint]
    have hzero : EqOn (fun x ↦ ∫ t in a..b, Pt t x) (fun _ ↦ (0 : ℝ)) (uIcc 0 ℓ) := by
      intro x hx
      have hx' : x ∈ Icc 0 ℓ := by simpa [uIcc_of_le hℓ] using hx
      have hsub := integral_eq_sub_of_hasDerivWithinAt_Icc hab
        (fun t ht ↦ fluxP_hasDerivWithinAt_t (hz_t x hx' t ht) (hzx_t x hx' t ht))
        (continuousOn_slice_t hPt_cont hx')
      rcases hb_t x hx' with ⟨hza, hzxa, hzb, hzxb⟩
      have hPa : fluxP σ ℓ ε t₀ s z zx a x = 0 := by simp [fluxP, hza, hzxa, l2NormSq, l2Inner]
      have hPb : fluxP σ ℓ ε t₀ s z zx b x = 0 := by simp [fluxP, hzb, hzxb, l2NormSq, l2Inner]
      dsimp only [Pt]; rw [hsub, hPb, hPa, sub_zero]
    rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]
  have hQx_zero : ∫ t in a..b, ∫ x in 0..ℓ, Qx t x = 0 := by
    have hzero : EqOn (fun t ↦ ∫ x in 0..ℓ, Qx t x) (fun _ ↦ (0 : ℝ)) (uIcc a b) := by
      intro t ht
      have ht' : t ∈ Icc a b := by simpa [uIcc_of_le hab] using ht
      have hsub := integral_eq_sub_of_hasDerivWithinAt_Icc hℓ
        (fun x hx ↦ fluxQ_hasDerivWithinAt_x (hz_x t ht' x hx) (hzx_x t ht' x hx)
          (hzt_x t ht' x hx)) (continuousOn_slice_x hQx_cont ht')
      rcases hb_x t ht' with ⟨hz0, hzx0, hzt0, hzL, hzxL, hztL⟩
      have hQ0 : fluxQ σ ℓ ε t₀ s z zt zx t 0 = 0 := by
        simp [fluxQ, hz0, hzx0, hzt0, l2NormSq, l2Inner]
      have hQL : fluxQ σ ℓ ε t₀ s z zt zx t ℓ = 0 := by
        simp [fluxQ, hzL, hzxL, hztL, l2NormSq, l2Inner]
      dsimp only [Qx]; rw [hsub, hQL, hQ0, sub_zero]
    rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]
  let lhs0 : ℝ → ℝ → ℝ :=
    fun t x ↦ (32 * s ^ 3 - 2 * ε * Complex.normSq σ * s) * l2NormSq (z t x)
  let lhsFn : ℝ → ℝ → ℝ := fun t x ↦ Pt t x + Qx t x + lhs0 t x
  let rhsFn : ℝ → ℝ → ℝ :=
    fun t x ↦ l2NormSq (carlemanS σ ℓ ε t₀ s z zt zxx t x + carlemanA σ ℓ ε t₀ s z zt zx t x)
  have hlhs0_cont : ContinuousOn (Function.uncurry lhs0) (Icc a b ×ˢ Icc 0 ℓ) :=
    (continuousOn_const (c := 32 * s ^ 3 - 2 * ε * Complex.normSq σ * s)).mul
      (l2NormSq_continuous.comp_continuousOn hz_cont)
  have hlhs_cont : ContinuousOn (Function.uncurry lhsFn) (Icc a b ×ˢ Icc 0 ℓ) :=
    (hPt_cont.add hQx_cont).add hlhs0_cont
  have hrhs_cont : ContinuousOn (Function.uncurry rhsFn) (Icc a b ×ˢ Icc 0 ℓ) :=
    l2NormSq_continuous.comp_continuousOn
      ((carlemanS_continuousOn hz_cont hzt_cont hzxx_cont).add
        (carlemanA_continuousOn hz_cont hzt_cont hzx_cont))
  have hmono := doubleIntegral_mono_on hab hℓ hlhs_cont hrhs_cont fun t _ x hx ↦ by
    have hzx0 : 0 ≤ 8 * s * l2NormSq (zx t x) :=
      mul_nonneg (mul_nonneg (by norm_num) hs) (l2NormSq_nonneg _)
    have hphi := mul_le_mul_of_nonneg_left (phiX_sq_ge_four hx)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (pow_nonneg hs 3))
    have hcmp := mul_le_mul_of_nonneg_right (show 32 * s ^ 3 - 2 * ε * Complex.normSq σ * s ≤
      8 * s ^ 3 * phiX ℓ x ^ 2 - 2 * ε * Complex.normSq σ * s by linarith only [hphi])
      (l2NormSq_nonneg (z t x))
    have hpt := (carleman_pointwise_identity σ ℓ ε t₀ s z zt zx zxx ztx t x).symm.le.trans
      (two_mul_reInner_le_l2NormSq_add _ _)
    dsimp only [lhsFn, lhs0, rhsFn, Pt, Qx]
    linarith only [hzx0, hcmp, hpt]
  have hsplit : ∫ t in a..b, ∫ x in 0..ℓ, lhsFn t x =
      (32 * s ^ 3 - 2 * ε * Complex.normSq σ * s) *
        ∫ t in a..b, ∫ x in 0..ℓ, l2NormSq (z t x) := by
    have hinner : ∀ t ∈ Icc a b, ∫ x in 0..ℓ, lhsFn t x =
        (∫ x in 0..ℓ, Pt t x) + (∫ x in 0..ℓ, Qx t x) + (∫ x in 0..ℓ, lhs0 t x) := fun t ht ↦ by
      have hi1 := (continuousOn_slice_x hPt_cont ht).intervalIntegrable_of_Icc (μ := volume) hℓ
      have hi2 := (continuousOn_slice_x hQx_cont ht).intervalIntegrable_of_Icc (μ := volume) hℓ
      have hi3 := (continuousOn_slice_x hlhs0_cont ht).intervalIntegrable_of_Icc (μ := volume) hℓ
      dsimp only [lhsFn]
      rw [intervalIntegral.integral_add (f := fun x ↦ Pt t x + Qx t x) (g := fun x ↦ lhs0 t x)
        (hi1.add hi2) hi3,
        intervalIntegral.integral_add (f := fun x ↦ Pt t x) (g := fun x ↦ Qx t x) hi1 hi2]
    have hcongr : ∫ t in a..b, ∫ x in 0..ℓ, lhsFn t x =
        ∫ t in a..b, ((∫ x in 0..ℓ, Pt t x) + (∫ x in 0..ℓ, Qx t x) +
          (∫ x in 0..ℓ, lhs0 t x)) :=
      intervalIntegral.integral_congr fun t ht ↦ hinner t (by simpa [uIcc_of_le hab] using ht)
    have ho1 := (continuousOn_intervalIntegral_box hℓ hPt_cont).intervalIntegrable_of_Icc
      (μ := volume) hab
    have ho2 := (continuousOn_intervalIntegral_box hℓ hQx_cont).intervalIntegrable_of_Icc
      (μ := volume) hab
    have ho3 := (continuousOn_intervalIntegral_box hℓ hlhs0_cont).intervalIntegrable_of_Icc
      (μ := volume) hab
    rw [hcongr, intervalIntegral.integral_add
      (f := fun t ↦ (∫ x in 0..ℓ, Pt t x) + (∫ x in 0..ℓ, Qx t x))
      (g := fun t ↦ ∫ x in 0..ℓ, lhs0 t x) (ho1.add ho2) ho3,
      intervalIntegral.integral_add (f := fun t ↦ ∫ x in 0..ℓ, Pt t x)
      (g := fun t ↦ ∫ x in 0..ℓ, Qx t x) ho1 ho2, hPt_zero, hQx_zero, zero_add, zero_add]
    simp_rw [lhs0, intervalIntegral.integral_const_mul]
  exact hsplit ▸ hmono

end CarlemanEstimate

end Papers.arxiv_2407_12205
