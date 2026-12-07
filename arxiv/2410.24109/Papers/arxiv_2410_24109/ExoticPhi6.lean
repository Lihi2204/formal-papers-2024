module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Blaschke, T. Romańczukiewicz, K.
   Sławińska, A. Wereszczyński, "Oscillons from $Q$-balls through renormalization",
   arXiv:2410.24109 (v2), https://arxiv.org/abs/2410.24109v2. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_24109.DressedOscillon
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Exotic $\phi^6$ Order-5 Perturbative Hierarchy and Renormalization Group Equations

Formalization of the exotic $\phi^6$ universality class ($a_3 = a_4 = 0$,
$V(\phi) = \phi^2/2 - a_6\phi^6/6$) from Section III of F. Blaschke, T. Romańczukiewicz, K.
Sławińska, and A. Wereszczyński, *Oscillons from $Q$-balls through renormalization*
(`arXiv:2410.24109v2`), under standard Lean axioms.

## Main declarations

* `exoticPhi6PhiFive`, `contDiff_exoticPhi6PhiFive`, `kleinGordonOp_exoticPhi6PhiFive`: fifth-order
  perturbative correction solving $(\partial^2 + 1)\phi_5 = a_6\phi_1^5$.
* `exoticPhi6BareSolution`, `exoticPhi6BareSolution_eq`, `exoticPhi6BareSolution_residual_eq`,
  `exoticPhi6BareSolution_residual_isBigO`: bare expansion $\phi_B = \varepsilon\phi_1 +
  \varepsilon^5\phi_5$ and its $\mathcal{O}(\varepsilon^9)$ PDE residual bound.
* `exoticPhi6RenormBareAmp`, `exoticPhi6RenormBareTrunc`,
  `exoticPhi6BareSolution_renorm_sub_isBigO`, `exoticPhi6RenormBareTrunc_minimal_subtraction`:
  quintic amplitude renormalization $A_0 = A(1 - 10 a_6\varepsilon^4 S_0 |A|^4)$ and minimal
  subtraction.
* `exoticPhi6RGFirstOrder_eq_zero_residual`, `exoticPhi6RGSecondOrderElimination`,
  `exoticPhi6RGSecondOrderElimination_isBigO`: first-order RG consistency and second-order secular
  elimination yielding $(2\mathrm{i}\partial_\theta + \partial^2)A = 10 a_6\varepsilon^4 A|A|^4
  + \mathcal{O}(\varepsilon^8)$.

## Source correspondence

* `RG_oscillon_short_v8.tex` Section III (`\label{sec:III}`,
  line 334): exotic $\phi^6$ universality class ($V = \phi^2/2 - \phi^6/6$, $\Psi|\Psi|^4$ leading
  nonlinearity).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_24109

open Complex Filter Function Set Topology
open scoped ContDiff

/-! ### Helper Lemmas -/

section Helpers

private lemma hasDerivAt_fst_of_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} {θ : ℝ × ℝ} (hf : ContDiffAt ℝ 1 f θ) :
    HasDerivAt (fun t ↦ f (t, θ.2)) (partialFst f θ) θ.1 := by
  have h := (hf.differentiableAt one_ne_zero).hasFDerivAt
  rw [h.partialFst_eq]
  exact h.hasDerivAt_fst

private lemma hasDerivAt_snd_of_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} {θ : ℝ × ℝ} (hf : ContDiffAt ℝ 1 f θ) :
    HasDerivAt (fun y ↦ f (θ.1, y)) (partialSnd f θ) θ.2 := by
  have h := (hf.differentiableAt one_ne_zero).hasFDerivAt
  rw [h.partialSnd_eq]
  exact h.hasDerivAt_snd

private lemma normSq_eq_mul_conj (z : ℂ) :
    ((Complex.normSq z : ℝ) : ℂ) = z * starRingEnd ℂ z := by
  rw [Complex.mul_conj]

private lemma sq_norm_eq_mul_conj (z : ℂ) :
    ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := by
  rw [Complex.sq_norm, normSq_eq_mul_conj]

private lemma pow4_norm_eq_mul_conj (z : ℂ) :
    ((‖z‖ ^ 4 : ℝ) : ℂ) = (z * starRingEnd ℂ z) ^ 2 := by
  have h4 : (‖z‖ ^ 4 : ℝ) = (‖z‖ ^ 2) ^ 2 := by ring
  rw [h4, Complex.ofReal_pow, sq_norm_eq_mul_conj]

private lemma contDiff_charPhase (Q m : ℝ) :
    ContDiff ℝ ⊤ (fun q : ℝ × ℝ ↦
      Complex.exp (Complex.I * (m : ℂ) * ((charCoord Q q).1 : ℂ))) :=
  (contDiff_const.mul
    (Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp (contDiff_charCoord Q)))).cexp

private lemma contDiff_twoRe {n : WithTop ℕ∞} {ψ : ℝ × ℝ → ℂ} (hψ : ContDiff ℝ n ψ) :
    ContDiff ℝ n (twoRe ψ) := by
  have hfun : twoRe ψ = fun q ↦ 2 * (ψ q).re := funext (twoRe_def ψ)
  rw [hfun]
  exact contDiff_const.mul (Complex.reCLM.contDiff.comp hψ)

private lemma contDiffAt_sq_norm {Ψ : ℝ × ℝ → ℂ} {p : ℝ × ℝ} {n : WithTop ℕ∞}
    (hΨ : ContDiffAt ℝ n Ψ p) : ContDiffAt ℝ n (fun q ↦ ‖Ψ q‖ ^ 2) p := by
  have hre : ContDiffAt ℝ n (fun q ↦ (Ψ q).re) p := Complex.reCLM.contDiff.contDiffAt.comp p hΨ
  have him : ContDiffAt ℝ n (fun q ↦ (Ψ q).im) p := Complex.imCLM.contDiff.contDiffAt.comp p hΨ
  rw [show (fun q ↦ ‖Ψ q‖ ^ 2) = fun q ↦ (Ψ q).re ^ 2 + (Ψ q).im ^ 2 from
    funext fun q ↦ by rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]]
  exact (hre.pow 2).add (him.pow 2)

private lemma partialFst_conj {A : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hA : DifferentiableAt ℝ (fun t ↦ A (t, p.2)) p.1) :
    partialFst (fun q ↦ starRingEnd ℂ (A q)) p = starRingEnd ℂ (partialFst A p) :=
  partialFst_clm_comp Complex.conjCLE.toContinuousLinearMap hA

private lemma partialSnd_conj {A : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hA : DifferentiableAt ℝ (fun y ↦ A (p.1, y)) p.2) :
    partialSnd (fun q ↦ starRingEnd ℂ (A q)) p = starRingEnd ℂ (partialSnd A p) :=
  partialSnd_clm_comp Complex.conjCLE.toContinuousLinearMap hA

private lemma partialFst_sq_norm_cast {A : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hA : DifferentiableAt ℝ (fun t ↦ A (t, p.2)) p.1) :
    partialFst (fun q ↦ ((‖A q‖ ^ 2 : ℝ) : ℂ)) p =
      partialFst A p * starRingEnd ℂ (A p) + A p * starRingEnd ℂ (partialFst A p) := by
  rw [show (fun q ↦ ((‖A q‖ ^ 2 : ℝ) : ℂ)) = fun q ↦ A q * starRingEnd ℂ (A q) from
      funext fun q ↦ sq_norm_eq_mul_conj (A q),
    partialFst_cmul hA (Complex.conjCLE.differentiableAt.comp p.1 hA), partialFst_conj hA]

private lemma partialSnd_sq_norm_cast {A : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hA : DifferentiableAt ℝ (fun y ↦ A (p.1, y)) p.2) :
    partialSnd (fun q ↦ ((‖A q‖ ^ 2 : ℝ) : ℂ)) p =
      partialSnd A p * starRingEnd ℂ (A p) + A p * starRingEnd ℂ (partialSnd A p) := by
  rw [show (fun q ↦ ((‖A q‖ ^ 2 : ℝ) : ℂ)) = fun q ↦ A q * starRingEnd ℂ (A q) from
      funext fun q ↦ sq_norm_eq_mul_conj (A q),
    partialSnd_cmul hA (Complex.conjCLE.differentiableAt.comp p.2 hA), partialSnd_conj hA]

private lemma partialFst_pow4_norm_cast {A : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hA : DifferentiableAt ℝ (fun t ↦ A (t, p.2)) p.1) :
    partialFst (fun q ↦ ((‖A q‖ ^ 4 : ℝ) : ℂ)) p =
      2 * ((‖A p‖ ^ 2 : ℝ) : ℂ) *
        (partialFst A p * starRingEnd ℂ (A p) + A p * starRingEnd ℂ (partialFst A p)) := by
  have hnorm : DifferentiableAt ℝ (fun t ↦ ((‖A (t, p.2)‖ ^ 2 : ℝ) : ℂ)) p.1 := by
    have hfn : (fun t ↦ ((‖A (t, p.2)‖ ^ 2 : ℝ) : ℂ)) =
        fun t ↦ A (t, p.2) * starRingEnd ℂ (A (t, p.2)) :=
      funext fun t ↦ sq_norm_eq_mul_conj (A (t, p.2))
    rw [hfn]
    exact hA.mul (Complex.conjCLE.differentiableAt.comp p.1 hA)
  rw [show (fun q ↦ ((‖A q‖ ^ 4 : ℝ) : ℂ)) =
      fun q ↦ ((‖A q‖ ^ 2 : ℝ) : ℂ) * ((‖A q‖ ^ 2 : ℝ) : ℂ) from
      funext fun q ↦ by push_cast; ring,
    partialFst_cmul hnorm hnorm, partialFst_sq_norm_cast hA]
  ring

private lemma partialSnd_pow4_norm_cast {A : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hA : DifferentiableAt ℝ (fun y ↦ A (p.1, y)) p.2) :
    partialSnd (fun q ↦ ((‖A q‖ ^ 4 : ℝ) : ℂ)) p =
      2 * ((‖A p‖ ^ 2 : ℝ) : ℂ) *
        (partialSnd A p * starRingEnd ℂ (A p) + A p * starRingEnd ℂ (partialSnd A p)) := by
  have hnorm : DifferentiableAt ℝ (fun y ↦ ((‖A (p.1, y)‖ ^ 2 : ℝ) : ℂ)) p.2 := by
    have hfn : (fun y ↦ ((‖A (p.1, y)‖ ^ 2 : ℝ) : ℂ)) =
        fun y ↦ A (p.1, y) * starRingEnd ℂ (A (p.1, y)) :=
      funext fun y ↦ sq_norm_eq_mul_conj (A (p.1, y))
    rw [hfn]
    exact hA.mul (Complex.conjCLE.differentiableAt.comp p.2 hA)
  rw [show (fun q ↦ ((‖A q‖ ^ 4 : ℝ) : ℂ)) =
      fun q ↦ ((‖A q‖ ^ 2 : ℝ) : ℂ) * ((‖A q‖ ^ 2 : ℝ) : ℂ) from
      funext fun q ↦ by push_cast; ring,
    partialSnd_cmul hnorm hnorm, partialSnd_sq_norm_cast hA]
  ring

private lemma isBigO_const_one {E : Type*} [NormedAddCommGroup E] {α : Type*} {l : Filter α}
    (c : E) : (fun _ : α ↦ c) =O[l] fun _ : α ↦ (1 : ℝ) :=
  Asymptotics.isBigO_const_const c one_ne_zero l

private lemma isBigO_ofReal_pow (n : ℕ) :
    (fun ε : ℝ ↦ (ε : ℂ) ^ n) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ n :=
  Asymptotics.isBigO_of_le (𝓝 0) fun ε ↦ by simp

private lemma isBigO_re {α : Type*} {l : Filter α} {f : α → ℂ} {g : α → ℝ}
    (h : f =O[l] g) : (fun x ↦ (f x).re) =O[l] g :=
  (Asymptotics.isBigO_of_le l fun x ↦ by
    simpa [Real.norm_eq_abs] using Complex.abs_re_le_norm (f x)).trans h

private lemma isBigO_conj {α : Type*} {l : Filter α} {f : α → ℂ} {g : α → ℝ}
    (h : f =O[l] g) : (fun x ↦ starRingEnd ℂ (f x)) =O[l] g :=
  (Asymptotics.isBigO_of_le l fun x ↦ by simp).trans h

private lemma isBigO_eps_to_one :
    (fun ε : ℝ ↦ ε) =O[𝓝 (0 : ℝ)] fun _ : ℝ ↦ (1 : ℝ) :=
  continuous_id.continuousAt.isBigO

private lemma isBigO_pow_ge {k n : ℕ} (hkn : n ≤ k) :
    (fun ε : ℝ ↦ ε ^ k) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkn
  clear hkn
  induction m with
  | zero => simpa using Asymptotics.isBigO_refl (fun ε : ℝ ↦ ε ^ n) (𝓝 (0 : ℝ))
  | succ m ih =>
    have h1 : (fun ε : ℝ ↦ ε ^ (n + m + 1)) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ (n + m) := by
      simpa [pow_succ] using
        (Asymptotics.isBigO_refl (fun ε : ℝ ↦ ε ^ (n + m)) (𝓝 0)).mul isBigO_eps_to_one
    exact h1.trans ih

end Helpers

/-! ### 1. Exotic $\phi^6$ Order-5 Expansion and Renormalization Group Equations -/

section ExoticPhi6RGPE

/-- Fifth-order perturbative correction in the exotic $\phi^6$ class
($V(\phi) = \phi^2 / 2 - a_6 \phi^6 / 6$):
`φ₅ = -(a₆/24) A₀⁵ e^{5iθ} - (5 a₆/8) A₀⁴ A₀* e^{3iθ} + 10 a₆ A₀ |A₀|⁴ S(θ, θ̄) e^{iθ} + c.c.` -/
def exoticPhi6PhiFive (Q a₆ : ℝ) (S : ℝ × ℝ → ℂ) (A₀ : ℂ) (p : ℝ × ℝ) : ℝ :=
  twoRe (fun q ↦
    -((a₆ : ℂ) / 24) * A₀ ^ 5 * Complex.exp (5 * Complex.I * ((charCoord Q q).1 : ℂ)) -
      5 * (a₆ : ℂ) / 8 * A₀ ^ 4 * starRingEnd ℂ A₀ *
        Complex.exp (3 * Complex.I * ((charCoord Q q).1 : ℂ)) +
      10 * (a₆ : ℂ) * A₀ * ((Complex.normSq A₀ : ℝ) : ℂ) ^ 2 * S (charCoord Q q) *
        Complex.exp (Complex.I * ((charCoord Q q).1 : ℂ))) p

/-- Definitional unfolding of `exoticPhi6PhiFive`. -/
theorem exoticPhi6PhiFive_def (Q a₆ : ℝ) (S : ℝ × ℝ → ℂ) (A₀ : ℂ) :
    exoticPhi6PhiFive Q a₆ S A₀ = twoRe (fun q ↦
      -((a₆ : ℂ) / 24) * A₀ ^ 5 * Complex.exp (5 * Complex.I * ((charCoord Q q).1 : ℂ)) -
        5 * (a₆ : ℂ) / 8 * A₀ ^ 4 * starRingEnd ℂ A₀ *
          Complex.exp (3 * Complex.I * ((charCoord Q q).1 : ℂ)) +
        10 * (a₆ : ℂ) * A₀ * ((Complex.normSq A₀ : ℝ) : ℂ) ^ 2 * S (charCoord Q q) *
          Complex.exp (Complex.I * ((charCoord Q q).1 : ℂ))) := by rfl

/-- Pointwise evaluation formula for `exoticPhi6PhiFive`. -/
@[simp]
theorem exoticPhi6PhiFive_apply (Q a₆ : ℝ) (S : ℝ × ℝ → ℂ) (A₀ : ℂ) (p : ℝ × ℝ) :
    exoticPhi6PhiFive Q a₆ S A₀ p = twoRe (fun q ↦
      -((a₆ : ℂ) / 24) * A₀ ^ 5 * Complex.exp (5 * Complex.I * ((charCoord Q q).1 : ℂ)) -
        5 * (a₆ : ℂ) / 8 * A₀ ^ 4 * starRingEnd ℂ A₀ *
          Complex.exp (3 * Complex.I * ((charCoord Q q).1 : ℂ)) +
        10 * (a₆ : ℂ) * A₀ * ((Complex.normSq A₀ : ℝ) : ℂ) ^ 2 * S (charCoord Q q) *
          Complex.exp (Complex.I * ((charCoord Q q).1 : ℂ))) p := by rfl

/-- `exoticPhi6PhiFive Q a₆ S A₀` inherits `C^n` regularity from `S`. -/
theorem contDiff_exoticPhi6PhiFive {n : WithTop ℕ∞} (Q a₆ : ℝ) {S : ℝ × ℝ → ℂ}
    (hS : ContDiff ℝ n S) (A₀ : ℂ) : ContDiff ℝ n (exoticPhi6PhiFive Q a₆ S A₀) := by
  rw [exoticPhi6PhiFive_def]
  have h5 : ContDiff ℝ n (fun q : ℝ × ℝ ↦
      -((a₆ : ℂ) / 24) * A₀ ^ 5 * Complex.exp (5 * Complex.I * ((charCoord Q q).1 : ℂ))) :=
    contDiff_const.mul (by simpa [mul_assoc, mul_left_comm, mul_comm] using
      (contDiff_charPhase Q 5).of_le le_top)
  have h3 : ContDiff ℝ n (fun q : ℝ × ℝ ↦
      5 * (a₆ : ℂ) / 8 * A₀ ^ 4 * starRingEnd ℂ A₀ *
        Complex.exp (3 * Complex.I * ((charCoord Q q).1 : ℂ))) :=
    contDiff_const.mul (by simpa [mul_assoc, mul_left_comm, mul_comm] using
      (contDiff_charPhase Q 3).of_le le_top)
  have hScomp : ContDiff ℝ n (fun q : ℝ × ℝ ↦ S (charCoord Q q)) :=
    hS.comp ((contDiff_charCoord Q).of_le le_top)
  have h1 : ContDiff ℝ n (fun q : ℝ × ℝ ↦
      10 * (a₆ : ℂ) * A₀ * ((Complex.normSq A₀ : ℝ) : ℂ) ^ 2 * S (charCoord Q q) *
        Complex.exp (Complex.I * ((charCoord Q q).1 : ℂ))) :=
    (contDiff_const.mul hScomp).mul (by simpa using (contDiff_charPhase Q 1).of_le le_top)
  exact contDiff_twoRe ((h5.sub h3).add h1)

/-- Whenever `S` is a `C^2` secular term, `exoticPhi6PhiFive` solves the fifth-order Klein–Gordon
equation `(∂^2 + 1) φ₅ = a₆ * φ₁ ^ 5` identically. -/
theorem kleinGordonOp_exoticPhi6PhiFive (Q a₆ : ℝ) {S : ℝ × ℝ → ℂ} (hS : ContDiff ℝ 2 S)
    (hsec : IsSecularTerm Q S) (A₀ : ℂ) (p : ℝ × ℝ) :
    kleinGordonOp (exoticPhi6PhiFive Q a₆ S A₀) p = a₆ * phiOne Q A₀ p ^ 5 := by
  let E : ℂ := Complex.exp (Complex.I * ((charCoord Q p).1 : ℂ))
  let ψ₅ : ℝ × ℝ → ℂ := fun q ↦
    -((a₆ : ℂ) / 24) * A₀ ^ 5 * Complex.exp (5 * Complex.I * ((charCoord Q q).1 : ℂ))
  let ψ₃ : ℝ × ℝ → ℂ := fun q ↦
    5 * (a₆ : ℂ) / 8 * A₀ ^ 4 * starRingEnd ℂ A₀ *
      Complex.exp (3 * Complex.I * ((charCoord Q q).1 : ℂ))
  let Sphase : ℝ × ℝ → ℂ :=
    fun q ↦ S (charCoord Q q) * Complex.exp (Complex.I * ((charCoord Q q).1 : ℂ))
  let c₁ : ℂ := 10 * (a₆ : ℂ) * A₀ * ((Complex.normSq A₀ : ℝ) : ℂ) ^ 2
  let ψ₁ : ℝ × ℝ → ℂ := fun q ↦ c₁ * Sphase q
  have hψ₅ : ContDiffOn ℝ 2 ψ₅ univ :=
    (contDiff_const.mul (by simpa [mul_assoc, mul_left_comm, mul_comm] using
      (contDiff_charPhase Q 5).of_le le_top)).contDiffOn
  have hψ₃ : ContDiffOn ℝ 2 ψ₃ univ :=
    (contDiff_const.mul (by simpa [mul_assoc, mul_left_comm, mul_comm] using
      (contDiff_charPhase Q 3).of_le le_top)).contDiffOn
  have hSphase_cd : ContDiffOn ℝ 2 Sphase univ :=
    ((hS.comp ((contDiff_charCoord Q).of_le le_top)).mul
      (by simpa using (contDiff_charPhase Q 1).of_le le_top)).contDiffOn
  have hψ₁ : ContDiffOn ℝ 2 ψ₁ univ := contDiffOn_const.mul hSphase_cd
  have hkg₅ : kleinGordonOp ψ₅ p = (a₆ : ℂ) * A₀ ^ 5 * E ^ 5 := by
    have h := kleinGordonOp_cexp_planePhase Q 5 (-((a₆ : ℂ) / 24) * A₀ ^ 5) p
    have heq : (fun q ↦ (-((a₆ : ℂ) / 24) * A₀ ^ 5) *
        Complex.exp (Complex.I * ((5 : ℝ) : ℂ) * ((charCoord Q q).1 : ℂ))) = ψ₅ := by
      ext q; simp only [ψ₅]; congr 2; push_cast; ring
    have hexp : Complex.exp (Complex.I * ((5 : ℝ) : ℂ) * ((charCoord Q p).1 : ℂ)) = E ^ 5 := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [heq] at h; rw [h, hexp]; push_cast; ring
  have hkg₃ : kleinGordonOp ψ₃ p = -5 * (a₆ : ℂ) * A₀ ^ 4 * starRingEnd ℂ A₀ * E ^ 3 := by
    have h := kleinGordonOp_cexp_planePhase Q 3 (5 * (a₆ : ℂ) / 8 * A₀ ^ 4 * starRingEnd ℂ A₀) p
    have heq : (fun q ↦ (5 * (a₆ : ℂ) / 8 * A₀ ^ 4 * starRingEnd ℂ A₀) *
        Complex.exp (Complex.I * ((3 : ℝ) : ℂ) * ((charCoord Q q).1 : ℂ))) = ψ₃ := by
      ext q; simp only [ψ₃]; congr 2; push_cast; ring
    have hexp : Complex.exp (Complex.I * ((3 : ℝ) : ℂ) * ((charCoord Q p).1 : ℂ)) = E ^ 3 := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [heq] at h; rw [h, hexp]; push_cast; ring
  have hkg₁ : kleinGordonOp ψ₁ p = c₁ * E := by
    rw [kleinGordonOp_const_mul isOpen_univ c₁ hSphase_cd (mem_univ p)]
    rw [isSecularTerm_def] at hsec; rw [hsec p]
  have hlhs : kleinGordonOp (exoticPhi6PhiFive Q a₆ S A₀) p =
      2 * ((a₆ : ℂ) * A₀ ^ 5 * E ^ 5 + 5 * (a₆ : ℂ) * A₀ ^ 4 * starRingEnd ℂ A₀ * E ^ 3 +
        c₁ * E).re := by
    rw [exoticPhi6PhiFive_def]
    have hfun : (fun q ↦ -((a₆ : ℂ) / 24) * A₀ ^ 5 *
          Complex.exp (5 * Complex.I * ((charCoord Q q).1 : ℂ)) -
          5 * (a₆ : ℂ) / 8 * A₀ ^ 4 * starRingEnd ℂ A₀ *
            Complex.exp (3 * Complex.I * ((charCoord Q q).1 : ℂ)) +
          10 * (a₆ : ℂ) * A₀ * ((Complex.normSq A₀ : ℝ) : ℂ) ^ 2 * S (charCoord Q q) *
            Complex.exp (Complex.I * ((charCoord Q q).1 : ℂ))) =
        fun q ↦ (ψ₅ q - ψ₃ q) + ψ₁ q := funext fun q ↦ by
      simp only [ψ₅, ψ₃, ψ₁, c₁, Sphase]; ring
    rw [hfun, kleinGordonOp_twoRe isOpen_univ ((hψ₅.sub hψ₃).add hψ₁) (mem_univ p),
      kleinGordonOp_add isOpen_univ (hψ₅.sub hψ₃) hψ₁ (mem_univ p),
      kleinGordonOp_sub isOpen_univ hψ₅ hψ₃ (mem_univ p), hkg₅, hkg₃, hkg₁]
    congr 2; ring
  have hEE : E * starRingEnd ℂ E = 1 := by
    have hEc : starRingEnd ℂ E = Complex.exp (-Complex.I * ((charCoord Q p).1 : ℂ)) := by
      simp [E, ← Complex.exp_conj]
    rw [hEc, ← Complex.exp_add]; simp
  have hc : ((kleinGordonOp (exoticPhi6PhiFive Q a₆ S A₀) p : ℝ) : ℂ) =
      ((a₆ * phiOne Q A₀ p ^ 5 : ℝ) : ℂ) := by
    rw [hlhs, ← Complex.add_conj]
    push_cast
    simp only [phiOne_apply, twoRe_eq_add_conj, c₁, normSq_eq_mul_conj, map_add, map_mul,
      map_pow, map_ofNat, Complex.conj_ofReal, Complex.conj_conj]
    change (a₆ : ℂ) * A₀ ^ 5 * E ^ 5 + 5 * (a₆ : ℂ) * A₀ ^ 4 * starRingEnd ℂ A₀ * E ^ 3 +
        10 * (a₆ : ℂ) * A₀ * (A₀ * starRingEnd ℂ A₀) ^ 2 * E +
        ((a₆ : ℂ) * starRingEnd ℂ A₀ ^ 5 * starRingEnd ℂ E ^ 5 +
          5 * (a₆ : ℂ) * starRingEnd ℂ A₀ ^ 4 * A₀ * starRingEnd ℂ E ^ 3 +
          10 * (a₆ : ℂ) * starRingEnd ℂ A₀ * (starRingEnd ℂ A₀ * A₀) ^ 2 * starRingEnd ℂ E) =
      (a₆ : ℂ) * (A₀ * E + starRingEnd ℂ A₀ * starRingEnd ℂ E) ^ 5
    set b₀ := starRingEnd ℂ A₀
    set E₀ := starRingEnd ℂ E
    linear_combination
      -(5 * (a₆ : ℂ) * A₀ * b₀ * (A₀ ^ 3 * E ^ 3 + b₀ ^ 3 * E₀ ^ 3) +
        10 * (a₆ : ℂ) * A₀ ^ 2 * b₀ ^ 2 * (A₀ * E + b₀ * E₀) * (E * E₀ + 1)) * hEE
  exact Complex.ofReal_injective hc

/-- Bare fifth-order perturbative solution `φ_B = ε * φ₁ + ε ^ 5 * φ₅` for the exotic $\phi^6$
potential. -/
def exoticPhi6BareSolution (Q a₆ : ℝ) (S : ℝ × ℝ → ℂ) (A₀ : ℂ) (ε : ℝ) (p : ℝ × ℝ) : ℝ :=
  ε * phiOne Q A₀ p + ε ^ 5 * exoticPhi6PhiFive Q a₆ S A₀ p

/-- Definitional unfolding of `exoticPhi6BareSolution`. -/
theorem exoticPhi6BareSolution_def (Q a₆ : ℝ) (S : ℝ × ℝ → ℂ) (A₀ : ℂ) (ε : ℝ) :
    exoticPhi6BareSolution Q a₆ S A₀ ε = fun p ↦
      ε * phiOne Q A₀ p + ε ^ 5 * exoticPhi6PhiFive Q a₆ S A₀ p := by rfl

/-- Pointwise evaluation formula for `exoticPhi6BareSolution`. -/
@[simp]
theorem exoticPhi6BareSolution_apply (Q a₆ : ℝ) (S : ℝ × ℝ → ℂ) (A₀ : ℂ) (ε : ℝ) (p : ℝ × ℝ) :
    exoticPhi6BareSolution Q a₆ S A₀ ε p =
      ε * phiOne Q A₀ p + ε ^ 5 * exoticPhi6PhiFive Q a₆ S A₀ p := by rfl

/-- Explicit complex pairing expansion of `exoticPhi6BareSolution`. -/
theorem exoticPhi6BareSolution_eq (Q a₆ : ℝ) (S : ℝ × ℝ → ℂ) (A₀ : ℂ) (ε : ℝ) (p : ℝ × ℝ) :
    exoticPhi6BareSolution Q a₆ S A₀ ε p = twoRe (fun q ↦
      (ε : ℂ) * A₀ * Complex.exp (Complex.I * ((charCoord Q q).1 : ℂ)) -
        (ε : ℂ) ^ 5 * ((a₆ : ℂ) / 24) * A₀ ^ 5 *
          Complex.exp (5 * Complex.I * ((charCoord Q q).1 : ℂ)) -
        5 * (ε : ℂ) ^ 5 * (a₆ : ℂ) / 8 * A₀ ^ 4 * starRingEnd ℂ A₀ *
          Complex.exp (3 * Complex.I * ((charCoord Q q).1 : ℂ)) +
        10 * (ε : ℂ) ^ 5 * (a₆ : ℂ) * A₀ * ((Complex.normSq A₀ : ℝ) : ℂ) ^ 2 *
          S (charCoord Q q) * Complex.exp (Complex.I * ((charCoord Q q).1 : ℂ))) p := by
  apply Complex.ofReal_injective
  simp only [exoticPhi6BareSolution_apply, phiOne_apply, exoticPhi6PhiFive_apply,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow, twoRe_eq_add_conj, map_add,
    map_mul, map_sub, map_div₀, map_neg, map_pow, Complex.conj_ofReal,
    RingHomCompTriple.comp_apply, RingHom.id_apply]
  ring

/-- Exact order-9 polynomial PDE residual of `exoticPhi6BareSolution` for `exoticPhi6Potential a₆`
whenever `S` is a `C^2` secular term. -/
theorem exoticPhi6BareSolution_residual_eq (Q a₆ : ℝ) {S : ℝ × ℝ → ℂ} (hS : ContDiff ℝ 2 S)
    (hsec : IsSecularTerm Q S) (A₀ : ℂ) (p : ℝ × ℝ) (ε : ℝ) :
    waveOp (exoticPhi6BareSolution Q a₆ S A₀ ε) p +
        deriv (exoticPhi6Potential a₆) (exoticPhi6BareSolution Q a₆ S A₀ ε p) =
      ε ^ 9 * (-a₆ * (5 * phiOne Q A₀ p ^ 4 * exoticPhi6PhiFive Q a₆ S A₀ p +
        10 * ε ^ 4 * phiOne Q A₀ p ^ 3 * exoticPhi6PhiFive Q a₆ S A₀ p ^ 2 +
        10 * ε ^ 8 * phiOne Q A₀ p ^ 2 * exoticPhi6PhiFive Q a₆ S A₀ p ^ 3 +
        5 * ε ^ 12 * phiOne Q A₀ p * exoticPhi6PhiFive Q a₆ S A₀ p ^ 4 +
        ε ^ 16 * exoticPhi6PhiFive Q a₆ S A₀ p ^ 5)) := by
  have h1 : ContDiffOn ℝ 2 (phiOne Q A₀) univ := (contDiff_phiOne Q A₀).of_le le_top |>.contDiffOn
  have h5 : ContDiffOn ℝ 2 (exoticPhi6PhiFive Q a₆ S A₀) univ :=
    (contDiff_exoticPhi6PhiFive Q a₆ hS A₀).contDiffOn
  have hkg : kleinGordonOp (exoticPhi6BareSolution Q a₆ S A₀ ε) p =
      ε * kleinGordonOp (phiOne Q A₀) p +
        ε ^ 5 * kleinGordonOp (exoticPhi6PhiFive Q a₆ S A₀) p := by
    rw [exoticPhi6BareSolution_def,
      kleinGordonOp_add isOpen_univ (contDiffOn_const.mul h1) (contDiffOn_const.mul h5)
        (mem_univ p),
      show (fun q ↦ ε * phiOne Q A₀ q) = fun q ↦ ε • phiOne Q A₀ q from
        funext fun q ↦ (smul_eq_mul _ _).symm,
      show (fun q ↦ ε ^ 5 * exoticPhi6PhiFive Q a₆ S A₀ q) =
        fun q ↦ (ε ^ 5) • exoticPhi6PhiFive Q a₆ S A₀ q from
        funext fun q ↦ (smul_eq_mul _ _).symm,
      kleinGordonOp_const_smul, kleinGordonOp_const_smul]
    simp only [smul_eq_mul]
  rw [kleinGordonOp_phiOne Q A₀ p, kleinGordonOp_exoticPhi6PhiFive Q a₆ hS hsec A₀ p] at hkg
  rw [show waveOp (exoticPhi6BareSolution Q a₆ S A₀ ε) p +
      deriv (exoticPhi6Potential a₆) (exoticPhi6BareSolution Q a₆ S A₀ ε p) =
      kleinGordonOp (exoticPhi6BareSolution Q a₆ S A₀ ε) p -
        a₆ * exoticPhi6BareSolution Q a₆ S A₀ ε p ^ 5 by
    rw [kleinGordonOp_def, deriv_exoticPhi6Potential]; ring]
  rw [hkg, exoticPhi6BareSolution_apply]
  ring

/-- `O(ε ^ 9)` PDE residual bound for `exoticPhi6BareSolution` on `exoticPhi6Potential a₆`. -/
theorem exoticPhi6BareSolution_residual_isBigO (Q a₆ : ℝ) {S : ℝ × ℝ → ℂ} (hS : ContDiff ℝ 2 S)
    (hsec : IsSecularTerm Q S) (A₀ : ℂ) (p : ℝ × ℝ) :
    (fun ε ↦ waveOp (exoticPhi6BareSolution Q a₆ S A₀ ε) p +
      deriv (exoticPhi6Potential a₆) (exoticPhi6BareSolution Q a₆ S A₀ ε p)) =O[𝓝 (0 : ℝ)]
      fun ε ↦ ε ^ 9 := by
  have hcongr : (fun ε ↦ waveOp (exoticPhi6BareSolution Q a₆ S A₀ ε) p +
      deriv (exoticPhi6Potential a₆) (exoticPhi6BareSolution Q a₆ S A₀ ε p)) =
      fun ε ↦ ε ^ 9 * (-a₆ * (5 * phiOne Q A₀ p ^ 4 * exoticPhi6PhiFive Q a₆ S A₀ p +
        10 * ε ^ 4 * phiOne Q A₀ p ^ 3 * exoticPhi6PhiFive Q a₆ S A₀ p ^ 2 +
        10 * ε ^ 8 * phiOne Q A₀ p ^ 2 * exoticPhi6PhiFive Q a₆ S A₀ p ^ 3 +
        5 * ε ^ 12 * phiOne Q A₀ p * exoticPhi6PhiFive Q a₆ S A₀ p ^ 4 +
        ε ^ 16 * exoticPhi6PhiFive Q a₆ S A₀ p ^ 5)) :=
    funext (exoticPhi6BareSolution_residual_eq Q a₆ hS hsec A₀ p)
  rw [hcongr]
  have hcont : Continuous (fun ε : ℝ ↦
      -a₆ * (5 * phiOne Q A₀ p ^ 4 * exoticPhi6PhiFive Q a₆ S A₀ p +
        10 * ε ^ 4 * phiOne Q A₀ p ^ 3 * exoticPhi6PhiFive Q a₆ S A₀ p ^ 2 +
        10 * ε ^ 8 * phiOne Q A₀ p ^ 2 * exoticPhi6PhiFive Q a₆ S A₀ p ^ 3 +
        5 * ε ^ 12 * phiOne Q A₀ p * exoticPhi6PhiFive Q a₆ S A₀ p ^ 4 +
        ε ^ 16 * exoticPhi6PhiFive Q a₆ S A₀ p ^ 5)) := by fun_prop
  simpa using (Asymptotics.isBigO_refl (fun ε : ℝ ↦ ε ^ 9) (𝓝 (0 : ℝ))).mul
    hcont.continuousAt.isBigO

/-- Dressed-to-bare amplitude renormalization map in the exotic $\phi^6$ class:
`A₀(θ₀) = A(θ₀) * (1 - 10 * a₆ * ε ^ 4 * S₀(θ₀) * |A(θ₀)| ^ 4)`. -/
def exoticPhi6RenormBareAmp (a₆ ε : ℝ) (S₀ A : ℝ × ℝ → ℂ) (θ₀ : ℝ × ℝ) : ℂ :=
  A θ₀ * (1 - 10 * (a₆ : ℂ) * (ε : ℂ) ^ 4 * S₀ θ₀ * ((Complex.normSq (A θ₀) : ℝ) : ℂ) ^ 2)

/-- Definitional unfolding of `exoticPhi6RenormBareAmp`. -/
theorem exoticPhi6RenormBareAmp_def (a₆ ε : ℝ) (S₀ A : ℝ × ℝ → ℂ) :
    exoticPhi6RenormBareAmp a₆ ε S₀ A = fun θ₀ ↦
      A θ₀ * (1 - 10 * (a₆ : ℂ) * (ε : ℂ) ^ 4 * S₀ θ₀ *
        ((Complex.normSq (A θ₀) : ℝ) : ℂ) ^ 2) := by rfl

/-- Pointwise evaluation formula for `exoticPhi6RenormBareAmp`. -/
@[simp]
theorem exoticPhi6RenormBareAmp_apply (a₆ ε : ℝ) (S₀ A : ℝ × ℝ → ℂ) (θ₀ : ℝ × ℝ) :
    exoticPhi6RenormBareAmp a₆ ε S₀ A θ₀ =
      A θ₀ * (1 - 10 * (a₆ : ℂ) * (ε : ℂ) ^ 4 * S₀ θ₀ *
        ((Complex.normSq (A θ₀) : ℝ) : ℂ) ^ 2) := by rfl

/-- Renormalized truncated fifth-order expansion in the exotic $\phi^6$ class with subtracted
secular factor `S(θ, θ̄) - S₀(θ₀, θ̄₀)`. -/
def exoticPhi6RenormBareTrunc (Q a₆ ε : ℝ) (S S₀ A : ℝ × ℝ → ℂ) (θ₀ p : ℝ × ℝ) : ℝ :=
  twoRe (fun q ↦
    (ε : ℂ) * A θ₀ * Complex.exp (Complex.I * ((charCoord Q q).1 : ℂ)) -
      (ε : ℂ) ^ 5 * ((a₆ : ℂ) / 24) * A θ₀ ^ 5 *
        Complex.exp (5 * Complex.I * ((charCoord Q q).1 : ℂ)) -
      5 * (ε : ℂ) ^ 5 * (a₆ : ℂ) / 8 * A θ₀ ^ 4 * starRingEnd ℂ (A θ₀) *
        Complex.exp (3 * Complex.I * ((charCoord Q q).1 : ℂ)) +
      10 * (ε : ℂ) ^ 5 * (a₆ : ℂ) * A θ₀ * ((Complex.normSq (A θ₀) : ℝ) : ℂ) ^ 2 *
        (S (charCoord Q q) - S₀ θ₀) *
        Complex.exp (Complex.I * ((charCoord Q q).1 : ℂ))) p

/-- Definitional unfolding of `exoticPhi6RenormBareTrunc`. -/
theorem exoticPhi6RenormBareTrunc_def (Q a₆ ε : ℝ) (S S₀ A : ℝ × ℝ → ℂ) (θ₀ : ℝ × ℝ) :
    exoticPhi6RenormBareTrunc Q a₆ ε S S₀ A θ₀ = twoRe (fun q ↦
      (ε : ℂ) * A θ₀ * Complex.exp (Complex.I * ((charCoord Q q).1 : ℂ)) -
        (ε : ℂ) ^ 5 * ((a₆ : ℂ) / 24) * A θ₀ ^ 5 *
          Complex.exp (5 * Complex.I * ((charCoord Q q).1 : ℂ)) -
        5 * (ε : ℂ) ^ 5 * (a₆ : ℂ) / 8 * A θ₀ ^ 4 * starRingEnd ℂ (A θ₀) *
          Complex.exp (3 * Complex.I * ((charCoord Q q).1 : ℂ)) +
        10 * (ε : ℂ) ^ 5 * (a₆ : ℂ) * A θ₀ * ((Complex.normSq (A θ₀) : ℝ) : ℂ) ^ 2 *
          (S (charCoord Q q) - S₀ θ₀) *
          Complex.exp (Complex.I * ((charCoord Q q).1 : ℂ))) := by rfl

/-- Pointwise evaluation formula for `exoticPhi6RenormBareTrunc`. -/
@[simp]
theorem exoticPhi6RenormBareTrunc_apply (Q a₆ ε : ℝ) (S S₀ A : ℝ × ℝ → ℂ) (θ₀ p : ℝ × ℝ) :
    exoticPhi6RenormBareTrunc Q a₆ ε S S₀ A θ₀ p = twoRe (fun q ↦
      (ε : ℂ) * A θ₀ * Complex.exp (Complex.I * ((charCoord Q q).1 : ℂ)) -
        (ε : ℂ) ^ 5 * ((a₆ : ℂ) / 24) * A θ₀ ^ 5 *
          Complex.exp (5 * Complex.I * ((charCoord Q q).1 : ℂ)) -
        5 * (ε : ℂ) ^ 5 * (a₆ : ℂ) / 8 * A θ₀ ^ 4 * starRingEnd ℂ (A θ₀) *
          Complex.exp (3 * Complex.I * ((charCoord Q q).1 : ℂ)) +
        10 * (ε : ℂ) ^ 5 * (a₆ : ℂ) * A θ₀ * ((Complex.normSq (A θ₀) : ℝ) : ℂ) ^ 2 *
          (S (charCoord Q q) - S₀ θ₀) *
          Complex.exp (Complex.I * ((charCoord Q q).1 : ℂ))) p := by rfl

/-- Substituting `exoticPhi6RenormBareAmp` into `exoticPhi6BareSolution` reproduces
`exoticPhi6RenormBareTrunc` up to `O(ε ^ 9)` as `ε → 0`. -/
theorem exoticPhi6BareSolution_renorm_sub_isBigO (Q a₆ : ℝ) (S S₀ A : ℝ × ℝ → ℂ)
    (θ₀ p : ℝ × ℝ) :
    (fun ε ↦
      exoticPhi6BareSolution Q a₆ S (exoticPhi6RenormBareAmp a₆ ε S₀ A θ₀) ε p -
        exoticPhi6RenormBareTrunc Q a₆ ε S S₀ A θ₀ p) =O[𝓝 (0 : ℝ)] fun ε ↦ ε ^ 9 := by
  let a : ℂ := A θ₀
  let s₀ : ℂ := S₀ θ₀
  let s : ℂ := S (charCoord Q p)
  let E₁ : ℂ := Complex.exp (Complex.I * ((charCoord Q p).1 : ℂ))
  let E₃ : ℂ := Complex.exp (3 * Complex.I * ((charCoord Q p).1 : ℂ))
  let E₅ : ℂ := Complex.exp (5 * Complex.I * ((charCoord Q p).1 : ℂ))
  let k : ℂ := -10 * (a₆ : ℂ) * s₀ * a * (a * starRingEnd ℂ a) ^ 2
  let F : ℂ → ℂ := fun z ↦
    -((a₆ : ℂ) / 24) * z ^ 5 * E₅ - 5 * (a₆ : ℂ) / 8 * z ^ 4 * starRingEnd ℂ z * E₃ +
      10 * (a₆ : ℂ) * z * (z * starRingEnd ℂ z) ^ 2 * s * E₁
  let P : ℝ → ℂ := fun u ↦ F (a + (u : ℂ) * k)
  have hz : DifferentiableAt ℝ (fun u : ℝ ↦ a + (u : ℂ) * k) 0 :=
    (differentiableAt_const a).add ((Complex.ofRealCLM.differentiableAt).mul_const k)
  have hzc : DifferentiableAt ℝ (fun u : ℝ ↦ starRingEnd ℂ (a + (u : ℂ) * k)) 0 :=
    Complex.conjCLE.differentiableAt.comp 0 hz
  have h5 : DifferentiableAt ℝ
      (fun u : ℝ ↦ -((a₆ : ℂ) / 24) * (a + (u : ℂ) * k) ^ 5 * E₅) 0 :=
    ((hz.fun_pow 5).const_mul (-((a₆ : ℂ) / 24))).mul_const E₅
  have h3 : DifferentiableAt ℝ
      (fun u : ℝ ↦ 5 * (a₆ : ℂ) / 8 * (a + (u : ℂ) * k) ^ 4 *
        starRingEnd ℂ (a + (u : ℂ) * k) * E₃) 0 :=
    (((hz.fun_pow 4).const_mul (5 * (a₆ : ℂ) / 8)).fun_mul hzc).mul_const E₃
  have h1 : DifferentiableAt ℝ
      (fun u : ℝ ↦ 10 * (a₆ : ℂ) * (a + (u : ℂ) * k) *
        ((a + (u : ℂ) * k) * starRingEnd ℂ (a + (u : ℂ) * k)) ^ 2 * s * E₁) 0 :=
    (((hz.const_mul (10 * (a₆ : ℂ))).fun_mul ((hz.fun_mul hzc).fun_pow 2)).mul_const s).mul_const
      E₁
  have hP_diff : DifferentiableAt ℝ P 0 := (h5.fun_sub h3).fun_add h1
  have hP_bigO : (fun ε : ℝ ↦ P (ε ^ 4) - P 0) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ 4 := by
    simpa [Function.comp_def] using hP_diff.isBigO_sub.comp_tendsto (by
      simpa using (continuous_pow 4 : Continuous fun ε : ℝ ↦ ε ^ 4).continuousAt
        (x := (0 : ℝ)).tendsto)
  have hmain : (fun ε : ℝ ↦ 2 * ((ε : ℂ) ^ 5 * (P (ε ^ 4) - P 0)).re) =O[𝓝 (0 : ℝ)]
      fun ε : ℝ ↦ ε ^ 9 := by
    have hmul : (fun ε : ℝ ↦ (ε : ℂ) ^ 5 * (P (ε ^ 4) - P 0)) =O[𝓝 (0 : ℝ)]
        fun ε : ℝ ↦ ε ^ 9 :=
      ((isBigO_ofReal_pow 5).mul hP_bigO).congr_right fun ε ↦ by ring
    exact (isBigO_re hmul).const_mul_left 2
  refine hmain.congr_left fun ε ↦ ?_
  have hA0 : exoticPhi6RenormBareAmp a₆ ε S₀ A θ₀ = a + ((ε ^ 4 : ℝ) : ℂ) * k := by
    simp only [exoticPhi6RenormBareAmp_apply, normSq_eq_mul_conj, a, s₀, k]
    push_cast; ring
  have heq :
      exoticPhi6BareSolution Q a₆ S (exoticPhi6RenormBareAmp a₆ ε S₀ A θ₀) ε p -
        exoticPhi6RenormBareTrunc Q a₆ ε S S₀ A θ₀ p =
      2 * ((ε : ℂ) ^ 5 * (P (ε ^ 4) - P 0)).re := by
    rw [exoticPhi6BareSolution_eq, exoticPhi6RenormBareTrunc_apply, hA0, twoRe_def, twoRe_def]
    have hsub : ∀ u v : ℂ, 2 * u.re - 2 * v.re = 2 * (u - v).re := fun u v ↦ by
      rw [Complex.sub_re]; ring
    rw [hsub]; congr 2
    simp only [P, F, a, s, s₀, E₁, E₃, E₅, k, normSq_eq_mul_conj]
    push_cast; ring
  exact heq.symm

/-- Minimal subtraction (`S₀ = S`, `θ₀ = charCoord Q p`) cancels the exotic $\phi^6$ secular factor
`S - S₀` identically. -/
theorem exoticPhi6RenormBareTrunc_minimal_subtraction (Q a₆ ε : ℝ) (S A : ℝ × ℝ → ℂ)
    (p : ℝ × ℝ) :
    exoticPhi6RenormBareTrunc Q a₆ ε S S A (charCoord Q p) p = twoRe (fun q ↦
      (ε : ℂ) * A (charCoord Q p) * Complex.exp (Complex.I * ((charCoord Q q).1 : ℂ)) -
        (ε : ℂ) ^ 5 * ((a₆ : ℂ) / 24) * A (charCoord Q p) ^ 5 *
          Complex.exp (5 * Complex.I * ((charCoord Q q).1 : ℂ)) -
        5 * (ε : ℂ) ^ 5 * (a₆ : ℂ) / 8 * A (charCoord Q p) ^ 4 *
          starRingEnd ℂ (A (charCoord Q p)) *
          Complex.exp (3 * Complex.I * ((charCoord Q q).1 : ℂ))) p := by
  simp [exoticPhi6RenormBareTrunc_apply, twoRe_def]

private def exoticPhi6SliceVal (Q a₆ ε : ℝ) (S : ℝ × ℝ → ℂ) (p : ℝ × ℝ) (a s₀ : ℂ) : ℝ :=
  2 * ((ε : ℂ) * a * Complex.exp (Complex.I * ((charCoord Q p).1 : ℂ)) -
    (ε : ℂ) ^ 5 * ((a₆ : ℂ) / 24) * a ^ 5 *
      Complex.exp (5 * Complex.I * ((charCoord Q p).1 : ℂ)) -
    5 * (ε : ℂ) ^ 5 * (a₆ : ℂ) / 8 * a ^ 4 * starRingEnd ℂ a *
      Complex.exp (3 * Complex.I * ((charCoord Q p).1 : ℂ)) +
    10 * (ε : ℂ) ^ 5 * (a₆ : ℂ) * a * ((Complex.normSq a : ℝ) : ℂ) ^ 2 *
      (S (charCoord Q p) - s₀) * Complex.exp (Complex.I * ((charCoord Q p).1 : ℂ))).re

private def exoticPhi6SliceDerivRem (Q a₆ ε : ℝ) (S : ℝ × ℝ → ℂ) (p : ℝ × ℝ)
    (a s₀ a' r : ℂ) : ℝ :=
  2 * ((ε : ℂ) * r * Complex.exp (Complex.I * ((charCoord Q p).1 : ℂ)) -
    (ε : ℂ) ^ 5 * ((a₆ : ℂ) / 24) * (5 * a ^ 4 * a') *
      Complex.exp (5 * Complex.I * ((charCoord Q p).1 : ℂ)) -
    5 * (ε : ℂ) ^ 5 * (a₆ : ℂ) / 8 *
      (4 * a ^ 3 * a' * starRingEnd ℂ a + a ^ 4 * starRingEnd ℂ a') *
      Complex.exp (3 * Complex.I * ((charCoord Q p).1 : ℂ)) +
    10 * (ε : ℂ) ^ 5 * (a₆ : ℂ) *
      (3 * a ^ 2 * a' * starRingEnd ℂ a ^ 2 + 2 * a ^ 3 * starRingEnd ℂ a * starRingEnd ℂ a') *
      (S (charCoord Q p) - s₀) * Complex.exp (Complex.I * ((charCoord Q p).1 : ℂ))).re

private lemma hasDerivAt_exoticPhi6SliceVal (Q a₆ ε : ℝ) (S : ℝ × ℝ → ℂ) (p : ℝ × ℝ)
    {a s₀ : ℝ → ℂ} {t₀ : ℝ} {a' s₀' r : ℂ} (ha : HasDerivAt a a' t₀)
    (hs₀ : HasDerivAt s₀ s₀' t₀)
    (hRG : a' = 10 * (a₆ : ℂ) * (ε : ℂ) ^ 4 * a t₀ * ((‖a t₀‖ ^ 4 : ℝ) : ℂ) * s₀' + r) :
    HasDerivAt (fun t ↦ exoticPhi6SliceVal Q a₆ ε S p (a t) (s₀ t))
      (exoticPhi6SliceDerivRem Q a₆ ε S p (a t₀) (s₀ t₀) a' r) t₀ := by
  let E₁ := Complex.exp (Complex.I * ((charCoord Q p).1 : ℂ))
  let E₃ := Complex.exp (3 * Complex.I * ((charCoord Q p).1 : ℂ))
  let E₅ := Complex.exp (5 * Complex.I * ((charCoord Q p).1 : ℂ))
  let s := S (charCoord Q p)
  have hac : HasDerivAt (fun t ↦ starRingEnd ℂ (a t)) (starRingEnd ℂ a') t₀ :=
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t₀ ha
  have hnorm : HasDerivAt (fun t ↦ ((Complex.normSq (a t) : ℝ) : ℂ))
      (a' * starRingEnd ℂ (a t₀) + a t₀ * starRingEnd ℂ a') t₀ := by
    rw [show (fun t ↦ ((Complex.normSq (a t) : ℝ) : ℂ)) = fun t ↦ a t * starRingEnd ℂ (a t) from
      funext fun t ↦ normSq_eq_mul_conj (a t)]
    exact ha.mul hac
  have hnorm2 : HasDerivAt (fun t ↦ ((Complex.normSq (a t) : ℝ) : ℂ) ^ 2)
      (2 * ((Complex.normSq (a t₀) : ℝ) : ℂ) *
        (a' * starRingEnd ℂ (a t₀) + a t₀ * starRingEnd ℂ a')) t₀ := by
    simpa [mul_assoc] using hnorm.fun_pow 2
  have h1 := (ha.const_mul (ε : ℂ)).mul_const E₁
  have h5 := ((by simpa [mul_assoc] using ha.fun_pow 5 :
    HasDerivAt (fun t ↦ a t ^ 5) (5 * a t₀ ^ 4 * a') t₀).const_mul
    ((ε : ℂ) ^ 5 * ((a₆ : ℂ) / 24))).mul_const E₅
  have h3 := (((ha.fun_pow 4).mul hac).const_mul (5 * (ε : ℂ) ^ 5 * (a₆ : ℂ) / 8)).mul_const E₃
  have hs_sub : HasDerivAt (fun t ↦ s - s₀ t) (-s₀') t₀ := by
    simpa using (hasDerivAt_const t₀ s).fun_sub hs₀
  have hsec := (((ha.mul hnorm2).mul hs_sub).const_mul (10 * (ε : ℂ) ^ 5 * (a₆ : ℂ))).mul_const E₁
  have hGre := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t₀
    (((h1.sub h5).sub h3).add hsec)).const_mul 2
  refine (hGre.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · simp only [exoticPhi6SliceVal, Function.comp_apply, Complex.reCLM_apply, Pi.add_apply,
      Pi.sub_apply, Pi.mul_apply, E₁, E₃, E₅, s]
    congr 2; ring
  · simp only [exoticPhi6SliceDerivRem, Complex.reCLM_apply, Pi.mul_apply, E₁, E₃, E₅, s]
    congr 2
    rw [hRG, Complex.normSq_eq_norm_sq, pow4_norm_eq_mul_conj, sq_norm_eq_mul_conj]
    ring

private lemma exoticPhi6SliceDerivRem_isBigO (Q a₆ : ℝ) (S : ℝ × ℝ → ℂ) (p : ℝ × ℝ)
    (s₀ s₀' : ℂ) {a_fn a'_fn r_fn : ℝ → ℂ}
    (ha : a_fn =O[𝓝 (0 : ℝ)] fun _ : ℝ ↦ (1 : ℝ))
    (hr : r_fn =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ 8)
    (hRG : ∀ᶠ ε in 𝓝 (0 : ℝ),
      a'_fn ε = 10 * (a₆ : ℂ) * (ε : ℂ) ^ 4 * a_fn ε *
        ((‖a_fn ε‖ ^ 4 : ℝ) : ℂ) * s₀' + r_fn ε) :
    (fun ε ↦ exoticPhi6SliceDerivRem Q a₆ ε S p (a_fn ε) s₀ (a'_fn ε) (r_fn ε)) =O[𝓝 (0 : ℝ)]
      fun ε ↦ ε ^ 9 := by
  let E₁ := Complex.exp (Complex.I * ((charCoord Q p).1 : ℂ))
  let E₃ := Complex.exp (3 * Complex.I * ((charCoord Q p).1 : ℂ))
  let E₅ := Complex.exp (5 * Complex.I * ((charCoord Q p).1 : ℂ))
  have heps : (fun ε : ℝ ↦ (ε : ℂ)) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε := by
    simpa using isBigO_ofReal_pow 1
  have heps4 := isBigO_ofReal_pow 4
  have heps5 := isBigO_ofReal_pow 5
  have hnorm4 : (fun ε ↦ ((‖a_fn ε‖ ^ 4 : ℝ) : ℂ)) =O[𝓝 (0 : ℝ)] fun _ : ℝ ↦ (1 : ℝ) := by
    simpa using (ha.norm_left).pow 4
  have hr4 : r_fn =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ 4 :=
    hr.trans (isBigO_pow_ge (show 4 ≤ 8 by norm_num))
  have hlead : (fun ε ↦ 10 * (a₆ : ℂ) * (ε : ℂ) ^ 4 * a_fn ε *
      ((‖a_fn ε‖ ^ 4 : ℝ) : ℂ) * s₀') =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ 4 :=
    (((((isBigO_const_one (10 * (a₆ : ℂ))).mul heps4).mul ha).mul hnorm4).mul
      (isBigO_const_one s₀')).congr_right fun ε ↦ by ring
  have ha' : a'_fn =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ 4 :=
    (hlead.add hr4).congr' (hRG.mono fun _ h ↦ h.symm) EventuallyEq.rfl
  have hac : (fun ε ↦ starRingEnd ℂ (a_fn ε)) =O[𝓝 (0 : ℝ)] fun _ ↦ (1 : ℝ) := isBigO_conj ha
  have ha'c : (fun ε ↦ starRingEnd ℂ (a'_fn ε)) =O[𝓝 (0 : ℝ)] fun ε ↦ ε ^ 4 := isBigO_conj ha'
  have ha2 : (fun ε ↦ a_fn ε ^ 2) =O[𝓝 (0 : ℝ)] fun _ : ℝ ↦ (1 : ℝ) := by simpa using ha.pow 2
  have ha3 : (fun ε ↦ a_fn ε ^ 3) =O[𝓝 (0 : ℝ)] fun _ : ℝ ↦ (1 : ℝ) := by simpa using ha.pow 3
  have ha4 : (fun ε ↦ a_fn ε ^ 4) =O[𝓝 (0 : ℝ)] fun _ : ℝ ↦ (1 : ℝ) := by simpa using ha.pow 4
  have hac2 : (fun ε ↦ starRingEnd ℂ (a_fn ε) ^ 2) =O[𝓝 (0 : ℝ)] fun _ : ℝ ↦ (1 : ℝ) := by
    simpa using hac.pow 2
  have ht1 : (fun ε ↦ (ε : ℂ) * r_fn ε * E₁) =O[𝓝 (0 : ℝ)] fun ε ↦ ε ^ 9 :=
    ((heps.mul hr).mul (isBigO_const_one E₁)).congr_right fun ε ↦ by ring
  have ht5 : (fun ε : ℝ ↦ (ε : ℂ) ^ 5 * ((a₆ : ℂ) / 24) * (5 * a_fn ε ^ 4 * a'_fn ε) * E₅)
      =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ 9 :=
    ((((heps5.mul (isBigO_const_one ((a₆ : ℂ) / 24))).mul
      (((isBigO_const_one (5 : ℂ)).mul ha4).mul ha')).mul (isBigO_const_one E₅))).congr
      (fun ε ↦ by ring) (fun ε ↦ by ring)
  have ht3 : (fun ε ↦ 5 * (ε : ℂ) ^ 5 * (a₆ : ℂ) / 8 *
      (4 * a_fn ε ^ 3 * a'_fn ε * starRingEnd ℂ (a_fn ε) +
        a_fn ε ^ 4 * starRingEnd ℂ (a'_fn ε)) * E₃) =O[𝓝 (0 : ℝ)] fun ε ↦ ε ^ 9 := by
    have m1 : (fun ε ↦ 4 * a_fn ε ^ 3 * a'_fn ε * starRingEnd ℂ (a_fn ε)) =O[𝓝 (0 : ℝ)]
        fun ε ↦ ε ^ 4 :=
      ((((isBigO_const_one (4 : ℂ)).mul ha3).mul ha').mul hac).congr
        (fun ε ↦ by ring) (fun ε ↦ by ring)
    have m2 : (fun ε ↦ a_fn ε ^ 4 * starRingEnd ℂ (a'_fn ε)) =O[𝓝 (0 : ℝ)] fun ε ↦ ε ^ 4 :=
      (ha4.mul ha'c).congr_right fun ε ↦ by ring
    exact (((((heps5.mul (isBigO_const_one (5 * (a₆ : ℂ) / 8))).mul (m1.add m2)).mul
      (isBigO_const_one E₃))).congr (fun ε ↦ by ring) (fun ε ↦ by ring))
  have htsec : (fun ε ↦ 10 * (ε : ℂ) ^ 5 * (a₆ : ℂ) *
      (3 * a_fn ε ^ 2 * a'_fn ε * starRingEnd ℂ (a_fn ε) ^ 2 +
        2 * a_fn ε ^ 3 * starRingEnd ℂ (a_fn ε) * starRingEnd ℂ (a'_fn ε)) *
      (S (charCoord Q p) - s₀) * E₁) =O[𝓝 (0 : ℝ)] fun ε ↦ ε ^ 9 := by
    have m1 : (fun ε ↦ 3 * a_fn ε ^ 2 * a'_fn ε * starRingEnd ℂ (a_fn ε) ^ 2) =O[𝓝 (0 : ℝ)]
        fun ε ↦ ε ^ 4 :=
      ((((isBigO_const_one (3 : ℂ)).mul ha2).mul ha').mul hac2).congr
        (fun ε ↦ by ring) (fun ε ↦ by ring)
    have m2 : (fun ε ↦ 2 * a_fn ε ^ 3 * starRingEnd ℂ (a_fn ε) * starRingEnd ℂ (a'_fn ε))
        =O[𝓝 (0 : ℝ)] fun ε ↦ ε ^ 4 :=
      ((((isBigO_const_one (2 : ℂ)).mul ha3).mul hac).mul ha'c).congr
        (fun ε ↦ by ring) (fun ε ↦ by ring)
    exact (((((heps5.mul (isBigO_const_one (10 * (a₆ : ℂ)))).mul (m1.add m2)).mul
      (isBigO_const_one (S (charCoord Q p) - s₀))).mul (isBigO_const_one E₁))).congr
      (fun ε ↦ by ring) (fun ε ↦ by ring)
  simpa [exoticPhi6SliceDerivRem] using
    (isBigO_re (((ht1.sub ht5).sub ht3).add htsec)).const_mul_left 2

/-- **First-order exotic $\phi^6$ RG consistency theorem**: differentiating
`θ₀ ↦ exoticPhi6RenormBareTrunc Q a₆ ε S S₀ (A ε) θ₀ p` with respect to the renormalization scales
cancels the `ε` and `ε ^ 5 * ∂ S₀` terms identically whenever `A` solves the quintic first-order
RG equations up to `O(ε ^ 8)`, leaving an `O(ε ^ 9)` residual. -/
theorem exoticPhi6RGFirstOrder_eq_zero_residual (Q a₆ : ℝ) (S S₀ : ℝ × ℝ → ℂ) (θ₀ p : ℝ × ℝ)
    (A : ℝ → ℝ × ℝ → ℂ) (r₁ r₂ : ℝ → ℂ)
    (hA_cd : ∀ᶠ ε in 𝓝 (0 : ℝ), ContDiffAt ℝ 1 (A ε) θ₀) (hS₀ : ContDiffAt ℝ 1 S₀ θ₀)
    (hRG₁ : ∀ᶠ ε in 𝓝 (0 : ℝ),
      partialFst (A ε) θ₀ =
        10 * (a₆ : ℂ) * (ε : ℂ) ^ 4 * A ε θ₀ * ((‖A ε θ₀‖ ^ 4 : ℝ) : ℂ) *
          partialFst S₀ θ₀ + r₁ ε)
    (hRG₂ : ∀ᶠ ε in 𝓝 (0 : ℝ),
      partialSnd (A ε) θ₀ =
        10 * (a₆ : ℂ) * (ε : ℂ) ^ 4 * A ε θ₀ * ((‖A ε θ₀‖ ^ 4 : ℝ) : ℂ) *
          partialSnd S₀ θ₀ + r₂ ε)
    (hA_bound : (fun ε ↦ A ε θ₀) =O[𝓝 (0 : ℝ)] fun _ ↦ (1 : ℝ))
    (hr₁ : r₁ =O[𝓝 (0 : ℝ)] fun ε ↦ ε ^ 8) (hr₂ : r₂ =O[𝓝 (0 : ℝ)] fun ε ↦ ε ^ 8) :
    (fun ε ↦ partialFst (fun θ ↦ exoticPhi6RenormBareTrunc Q a₆ ε S S₀ (A ε) θ p) θ₀) =O[𝓝 0]
        (fun ε ↦ ε ^ 9) ∧
      (fun ε ↦ partialSnd (fun θ ↦ exoticPhi6RenormBareTrunc Q a₆ ε S S₀ (A ε) θ p) θ₀) =O[𝓝 0]
        (fun ε ↦ ε ^ 9) := by
  have hS₀_fst : HasDerivAt (fun t ↦ S₀ (t, θ₀.2)) (partialFst S₀ θ₀) θ₀.1 :=
    hasDerivAt_fst_of_contDiffAt hS₀
  have hS₀_snd : HasDerivAt (fun y ↦ S₀ (θ₀.1, y)) (partialSnd S₀ θ₀) θ₀.2 :=
    hasDerivAt_snd_of_contDiffAt hS₀
  have h_fst_eq : ∀ᶠ ε in 𝓝 (0 : ℝ),
      partialFst (fun θ ↦ exoticPhi6RenormBareTrunc Q a₆ ε S S₀ (A ε) θ p) θ₀ =
        exoticPhi6SliceDerivRem Q a₆ ε S p (A ε θ₀) (S₀ θ₀) (partialFst (A ε) θ₀) (r₁ ε) := by
    filter_upwards [hA_cd, hRG₁] with ε hA h1
    have hA_fst : HasDerivAt (fun t ↦ A ε (t, θ₀.2)) (partialFst (A ε) θ₀) θ₀.1 :=
      hasDerivAt_fst_of_contDiffAt hA
    rw [partialFst_def, show (fun t ↦ exoticPhi6RenormBareTrunc Q a₆ ε S S₀ (A ε) (t, θ₀.2) p) =
      fun t ↦ exoticPhi6SliceVal Q a₆ ε S p (A ε (t, θ₀.2)) (S₀ (t, θ₀.2)) from
      funext fun t ↦ by simp [exoticPhi6RenormBareTrunc_apply, exoticPhi6SliceVal, twoRe_def]]
    exact (hasDerivAt_exoticPhi6SliceVal Q a₆ ε S p hA_fst hS₀_fst h1).deriv
  have h_snd_eq : ∀ᶠ ε in 𝓝 (0 : ℝ),
      partialSnd (fun θ ↦ exoticPhi6RenormBareTrunc Q a₆ ε S S₀ (A ε) θ p) θ₀ =
        exoticPhi6SliceDerivRem Q a₆ ε S p (A ε θ₀) (S₀ θ₀) (partialSnd (A ε) θ₀) (r₂ ε) := by
    filter_upwards [hA_cd, hRG₂] with ε hA h2
    have hA_snd : HasDerivAt (fun y ↦ A ε (θ₀.1, y)) (partialSnd (A ε) θ₀) θ₀.2 :=
      hasDerivAt_snd_of_contDiffAt hA
    rw [partialSnd_def, show (fun y ↦ exoticPhi6RenormBareTrunc Q a₆ ε S S₀ (A ε) (θ₀.1, y) p) =
      fun y ↦ exoticPhi6SliceVal Q a₆ ε S p (A ε (θ₀.1, y)) (S₀ (θ₀.1, y)) from
      funext fun y ↦ by simp [exoticPhi6RenormBareTrunc_apply, exoticPhi6SliceVal, twoRe_def]]
    exact (hasDerivAt_exoticPhi6SliceVal Q a₆ ε S p hA_snd hS₀_snd h2).deriv
  exact ⟨(exoticPhi6SliceDerivRem_isBigO Q a₆ S p (S₀ θ₀) (partialFst S₀ θ₀) hA_bound hr₁
      hRG₁).congr' (h_fst_eq.mono fun _ h ↦ h.symm) EventuallyEq.rfl,
    (exoticPhi6SliceDerivRem_isBigO Q a₆ S p (S₀ θ₀) (partialSnd S₀ θ₀) hA_bound hr₂
      hRG₂).congr' (h_snd_eq.mono fun _ h ↦ h.symm) EventuallyEq.rfl⟩

/-- **Exotic $\phi^6$ secular elimination at second order**: if `A` satisfies the exact quintic
first-order RG PDEs on `ℝ × ℝ` for a `C^2` secular term `S`, then `2 * I * ∂_{θ₀} A + waveOp A`
eliminates `S` from the `O(ε ^ 4)` leading term, yielding `10 * a₆ * ε ^ 4 * A * |A| ^ 4` up to
an explicit `O(ε ^ 8)` correction. -/
theorem exoticPhi6RGSecondOrderElimination (Q a₆ ε : ℝ) {A S : ℝ × ℝ → ℂ}
    (hA : ContDiff ℝ 2 A) (hS : ContDiff ℝ 2 S) (hsec : IsSecularTerm Q S)
    (hRG₁ : ∀ θ : ℝ × ℝ,
      partialFst A θ = 10 * (a₆ : ℂ) * (ε : ℂ) ^ 4 * A θ * ((‖A θ‖ ^ 4 : ℝ) : ℂ) * partialFst S θ)
    (hRG₂ : ∀ θ : ℝ × ℝ,
      partialSnd A θ = 10 * (a₆ : ℂ) * (ε : ℂ) ^ 4 * A θ * ((‖A θ‖ ^ 4 : ℝ) : ℂ) * partialSnd S θ)
    (θ₀ : ℝ × ℝ) :
    2 * Complex.I * partialFst A θ₀ + waveOp A θ₀ =
      10 * (a₆ : ℂ) * (ε : ℂ) ^ 4 * A θ₀ * ((‖A θ₀‖ ^ 4 : ℝ) : ℂ) +
        (10 * (a₆ : ℂ)) ^ 2 * (ε : ℂ) ^ 8 * A θ₀ * ((‖A θ₀‖ ^ 8 : ℝ) : ℂ) *
          ((3 * partialFst S θ₀ + 2 * starRingEnd ℂ (partialFst S θ₀)) * partialFst S θ₀ -
            (3 * partialSnd S θ₀ + 2 * starRingEnd ℂ (partialSnd S θ₀)) * partialSnd S θ₀) := by
  let c : ℂ := 10 * (a₆ : ℂ) * (ε : ℂ) ^ 4
  let M : ℝ × ℝ → ℂ := fun θ ↦ A θ * ((‖A θ‖ ^ 4 : ℝ) : ℂ)
  have hA1 : ContDiffOn ℝ 1 A univ := (hA.of_le (by norm_num)).contDiffOn
  have hnorm_cd : ContDiffOn ℝ 1 (fun θ ↦ ((‖A θ‖ ^ 4 : ℝ) : ℂ)) univ := by
    have hsq : ContDiffOn ℝ 1 (fun θ ↦ ((‖A θ‖ ^ 2 : ℝ) : ℂ)) univ := fun θ _ ↦
      (Complex.ofRealCLM.contDiff.contDiffAt.comp θ
        (contDiffAt_sq_norm (hA1.contDiffAt univ_mem))).contDiffWithinAt
    exact (hsq.mul hsq).congr fun q _ ↦ by push_cast; ring
  have hM_cd : ContDiffOn ℝ 1 M univ := hA1.mul hnorm_cd
  have h2 : (2 : WithTop ℕ∞) = 1 + 1 := by norm_num
  have hS1 : ContDiffOn ℝ 1 (partialFst S) univ := (h2 ▸ hS.contDiffOn).partialFst isOpen_univ
  have hS2 : ContDiffOn ℝ 1 (partialSnd S) univ := (h2 ▸ hS.contDiffOn).partialSnd isOpen_univ
  have hFst_eq : EqOn (partialFst A) (fun θ ↦ c * M θ * partialFst S θ) univ := fun θ _ ↦ by
    rw [hRG₁ θ]; simp only [c, M]; ring
  have hSnd_eq : EqOn (partialSnd A) (fun θ ↦ c * M θ * partialSnd S θ) univ := fun θ _ ↦ by
    rw [hRG₂ θ]; simp only [c, M]; ring
  have hAA₁ : partialFst (partialFst A) θ₀ =
      c * partialFst M θ₀ * partialFst S θ₀ + c * M θ₀ * partialFst (partialFst S) θ₀ := by
    rw [partialFst_congrOn isOpen_univ (mem_univ θ₀) hFst_eq]
    have dM0 := hM_cd.differentiableAt_fst isOpen_univ le_rfl (mem_univ θ₀)
    have hcM : partialFst (fun θ ↦ c * M θ) θ₀ = c * partialFst M θ₀ := by
      rw [partialFst_def, partialFst_def]; exact (dM0.hasDerivAt.const_mul c).deriv
    rw [show (fun q ↦ c * M q * partialFst S q) = fun q ↦ (c * M q) * partialFst S q from rfl,
      partialFst_cmul (dM0.const_mul c)
        (hS1.differentiableAt_fst isOpen_univ le_rfl (mem_univ θ₀)), hcM]
  have hAA₂ : partialSnd (partialSnd A) θ₀ =
      c * partialSnd M θ₀ * partialSnd S θ₀ + c * M θ₀ * partialSnd (partialSnd S) θ₀ := by
    rw [partialSnd_congrOn isOpen_univ (mem_univ θ₀) hSnd_eq]
    have dM0 := hM_cd.differentiableAt_snd isOpen_univ le_rfl (mem_univ θ₀)
    have hcM : partialSnd (fun θ ↦ c * M θ) θ₀ = c * partialSnd M θ₀ := by
      rw [partialSnd_def, partialSnd_def]; exact (dM0.hasDerivAt.const_mul c).deriv
    rw [show (fun q ↦ c * M q * partialSnd S q) = fun q ↦ (c * M q) * partialSnd S q from rfl,
      partialSnd_cmul (dM0.const_mul c)
        (hS2.differentiableAt_snd isOpen_univ le_rfl (mem_univ θ₀)), hcM]
  have hnorm_at : ContDiffAt ℝ 1 (fun θ ↦ ((‖A θ‖ ^ 4 : ℝ) : ℂ)) θ₀ :=
    hnorm_cd.contDiffAt univ_mem
  have hM_fst : partialFst M θ₀ =
      3 * ((‖A θ₀‖ ^ 4 : ℝ) : ℂ) * partialFst A θ₀ +
        2 * A θ₀ ^ 2 * ((‖A θ₀‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (partialFst A θ₀) := by
    have dA := hA1.differentiableAt_fst isOpen_univ le_rfl (mem_univ θ₀)
    rw [show M = fun q ↦ A q * ((‖A q‖ ^ 4 : ℝ) : ℂ) from rfl,
      partialFst_cmul dA (hasDerivAt_fst_of_contDiffAt hnorm_at).differentiableAt,
      partialFst_pow4_norm_cast dA, pow4_norm_eq_mul_conj, sq_norm_eq_mul_conj]
    ring
  have hM_snd : partialSnd M θ₀ =
      3 * ((‖A θ₀‖ ^ 4 : ℝ) : ℂ) * partialSnd A θ₀ +
        2 * A θ₀ ^ 2 * ((‖A θ₀‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (partialSnd A θ₀) := by
    have dA := hA1.differentiableAt_snd isOpen_univ le_rfl (mem_univ θ₀)
    rw [show M = fun q ↦ A q * ((‖A q‖ ^ 4 : ℝ) : ℂ) from rfl,
      partialSnd_cmul dA (hasDerivAt_snd_of_contDiffAt hnorm_at).differentiableAt,
      partialSnd_pow4_norm_cast dA, pow4_norm_eq_mul_conj, sq_norm_eq_mul_conj]
    ring
  have hS_eq := (isSecularTerm_iff Q hS).mp hsec θ₀
  have hS_wave := waveOp_def S θ₀
  rw [waveOp_def, hAA₁, hAA₂, hM_fst, hM_snd, hRG₁ θ₀, hRG₂ θ₀]
  dsimp only [c, M]
  have h8 : ((‖A θ₀‖ ^ 8 : ℝ) : ℂ) = ((‖A θ₀‖ ^ 4 : ℝ) : ℂ) ^ 2 := by push_cast; ring
  rw [h8, pow4_norm_eq_mul_conj, sq_norm_eq_mul_conj]
  simp only [map_mul, map_pow, map_ofNat, Complex.conj_ofReal, Complex.conj_conj]
  linear_combination 10 * (a₆ : ℂ) * (ε : ℂ) ^ 4 *
    (A θ₀ * (A θ₀ * starRingEnd ℂ (A θ₀)) ^ 2) * (hS_eq - hS_wave)

/-- Asymptotic `O(ε ^ 8)` error bound in `exoticPhi6RGSecondOrderElimination` when `A ε θ₀ = O(1)`
and `A ε` solves the exact quintic first-order RG equations for each small `ε`. -/
theorem exoticPhi6RGSecondOrderElimination_isBigO (Q a₆ : ℝ) (S : ℝ × ℝ → ℂ)
    (hS : ContDiff ℝ 2 S) (hsec : IsSecularTerm Q S) (A : ℝ → ℝ × ℝ → ℂ) (θ₀ : ℝ × ℝ)
    (hA : ∀ᶠ ε in 𝓝 (0 : ℝ), ContDiff ℝ 2 (A ε))
    (hRG₁ : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ θ : ℝ × ℝ,
      partialFst (A ε) θ =
        10 * (a₆ : ℂ) * (ε : ℂ) ^ 4 * A ε θ * ((‖A ε θ‖ ^ 4 : ℝ) : ℂ) * partialFst S θ)
    (hRG₂ : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ θ : ℝ × ℝ,
      partialSnd (A ε) θ =
        10 * (a₆ : ℂ) * (ε : ℂ) ^ 4 * A ε θ * ((‖A ε θ‖ ^ 4 : ℝ) : ℂ) * partialSnd S θ)
    (hA_bound : (fun ε ↦ A ε θ₀) =O[𝓝 (0 : ℝ)] fun _ ↦ (1 : ℝ)) :
    (fun ε ↦ 2 * Complex.I * partialFst (A ε) θ₀ + waveOp (A ε) θ₀ -
      10 * (a₆ : ℂ) * (ε : ℂ) ^ 4 * A ε θ₀ * ((‖A ε θ₀‖ ^ 4 : ℝ) : ℂ)) =O[𝓝 (0 : ℝ)]
      fun ε ↦ ε ^ 8 := by
  let C : ℂ := (3 * partialFst S θ₀ + 2 * starRingEnd ℂ (partialFst S θ₀)) * partialFst S θ₀ -
    (3 * partialSnd S θ₀ + 2 * starRingEnd ℂ (partialSnd S θ₀)) * partialSnd S θ₀
  have heq : ∀ᶠ ε in 𝓝 (0 : ℝ),
      2 * Complex.I * partialFst (A ε) θ₀ + waveOp (A ε) θ₀ -
        10 * (a₆ : ℂ) * (ε : ℂ) ^ 4 * A ε θ₀ * ((‖A ε θ₀‖ ^ 4 : ℝ) : ℂ) =
      (10 * (a₆ : ℂ)) ^ 2 * (ε : ℂ) ^ 8 * A ε θ₀ * ((‖A ε θ₀‖ ^ 8 : ℝ) : ℂ) * C := by
    filter_upwards [hA, hRG₁, hRG₂] with ε hAε h1 h2
    rw [exoticPhi6RGSecondOrderElimination Q a₆ ε hAε hS hsec h1 h2 θ₀]; simp only [C]; ring
  have hnorm8 : (fun ε ↦ ((‖A ε θ₀‖ ^ 8 : ℝ) : ℂ)) =O[𝓝 (0 : ℝ)] fun _ : ℝ ↦ (1 : ℝ) := by
    simpa using (hA_bound.norm_left).pow 8
  have hbound : (fun ε ↦ (10 * (a₆ : ℂ)) ^ 2 * (ε : ℂ) ^ 8 * A ε θ₀ *
      ((‖A ε θ₀‖ ^ 8 : ℝ) : ℂ) * C) =O[𝓝 (0 : ℝ)] fun ε ↦ ε ^ 8 :=
    (((((isBigO_const_one ((10 * (a₆ : ℂ)) ^ 2)).mul (isBigO_ofReal_pow 8)).mul hA_bound).mul
      hnorm8).mul (isBigO_const_one C)).congr_right fun ε ↦ by ring
  exact hbound.congr' (heq.mono fun _ h ↦ h.symm) EventuallyEq.rfl

end ExoticPhi6RGPE

end Papers.arxiv_2410_24109
