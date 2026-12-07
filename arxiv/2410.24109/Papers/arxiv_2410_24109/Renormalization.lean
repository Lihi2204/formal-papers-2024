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

public import Papers.arxiv_2410_24109.PerturbativeHierarchy
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Amplitude Renormalization, Secular Elimination, and Universal RG $Q$-Ball PDE

Formalization of amplitude renormalization, minimal subtraction, first- and second-order RG
consistency, secular elimination, and the equivalence with the universal relativistic $Q$-ball PDE
from F. Blaschke, T. Romańczukiewicz, K. Sławińska, and A. Wereszczyński, *Oscillons from
$Q$-balls through renormalization* (`arXiv:2410.24109v2`), under standard Lean axioms.

## Main declarations

* `renormBareAmp`, `renormBareTrunc`, `bareSolution_renorm_sub_eq`,
  `bareSolution_renorm_sub_isBigO`, `renormBareTrunc_minimal_subtraction`: dressed-to-bare
  amplitude renormalization map, renormalized truncated expansion, $\mathcal{O}(\varepsilon^4)$
  equivalence with the bare expansion, and minimal subtraction canceling $S - S_0$.
* `rgFirstOrder_eq_zero_residual`, `rgSecondOrderElimination_with_remainder`,
  `rgSecondOrderElimination`, `rgSecondOrderElimination_isBigO`: first-order RG consistency
  and second-order elimination of the secular function $\mathcal{S}$.
* `rgEnvelopeToField`, `kleinGordonOp_rgEnvelopeToField_sub`,
  `kleinGordonOp_rgEnvelopeToField_eq_iff`: mapping from slow envelopes to the complex field
  $\Psi$ and exact equivalence with the universal relativistic $Q$-ball PDE
  $(\partial^2 + 1)\Psi = 2\Psi|\Psi|^2$.

## Source correspondence

* `RG_oscillon_short_v8.tex` Section III (`\label{sec:III}`,
  lines 286–325): Eqs. (9)–(15), amplitude renormalization, RG equations, and $Q$-ball PDE.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_24109

open Complex Filter Function Set Topology
open scoped ContDiff

/-! ### Helper Lemmas -/

private lemma exists_isOpen_contDiffOn_of_contDiffAt {X E : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → E} {x : X} {n : ℕ}
    (hf : ContDiffAt ℝ n f x) :
    ∃ U : Set X, x ∈ U ∧ IsOpen U ∧ ContDiffOn ℝ n f U := by
  have h := (contDiffWithinAt_iff_contDiffOn_nhds (s := Set.univ)
    (by simp : (n : WithTop ℕ∞) ≠ ∞)).mp hf.contDiffWithinAt
  rcases h with ⟨u, hu_mem, hu_cd⟩
  rw [insert_eq_of_mem (mem_univ x), nhdsWithin_univ, mem_nhds_iff] at hu_mem
  rcases hu_mem with ⟨U, hU_sub, hU_open, hxU⟩
  exact ⟨U, hxU, hU_open, hu_cd.mono hU_sub⟩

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

private lemma contDiff_charPhase (Q m : ℝ) :
    ContDiff ℝ ⊤ (fun q : ℝ × ℝ ↦
      Complex.exp (Complex.I * (m : ℂ) * ((charCoord Q q).1 : ℂ))) :=
  (contDiff_const.mul
    (Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp (contDiff_charCoord Q)))).cexp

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

/-! ### 1. Amplitude Renormalization and RG Equations -/

section Renormalization

/-- Dressed-to-bare amplitude renormalization map
`A₀(θ₀) = A(θ₀) * (1 - β * ε ^ 2 * S₀(θ₀) * |A(θ₀)| ^ 2)`. -/
def renormBareAmp (β ε : ℝ) (S₀ : ℝ × ℝ → ℂ) (A : ℝ × ℝ → ℂ) (θ₀ : ℝ × ℝ) : ℂ :=
  A θ₀ * (1 - (β : ℂ) * (ε : ℂ) ^ 2 * S₀ θ₀ * ((Complex.normSq (A θ₀) : ℝ) : ℂ))

/-- Definitional unfolding of `renormBareAmp`. -/
theorem renormBareAmp_def (β ε : ℝ) (S₀ : ℝ × ℝ → ℂ) (A : ℝ × ℝ → ℂ) :
    renormBareAmp β ε S₀ A = fun θ₀ ↦
      A θ₀ * (1 - (β : ℂ) * (ε : ℂ) ^ 2 * S₀ θ₀ * ((Complex.normSq (A θ₀) : ℝ) : ℂ)) := by rfl

/-- Pointwise evaluation formula for `renormBareAmp`. -/
@[simp]
theorem renormBareAmp_apply (β ε : ℝ) (S₀ : ℝ × ℝ → ℂ) (A : ℝ × ℝ → ℂ) (θ₀ : ℝ × ℝ) :
    renormBareAmp β ε S₀ A θ₀ =
      A θ₀ * (1 - (β : ℂ) * (ε : ℂ) ^ 2 * S₀ θ₀ * ((Complex.normSq (A θ₀) : ℝ) : ℂ)) := by rfl

/-- Renormalized truncated third-order expansion containing the subtracted secular factor
`S(θ, θ̄) - S₀(θ₀, θ̄₀)`. -/
def renormBareTrunc (Q a₃ a₄ ε : ℝ) (S S₀ A : ℝ × ℝ → ℂ) (θ₀ p : ℝ × ℝ) : ℝ :=
  twoRe (fun q ↦
    (ε : ℂ) * A θ₀ * Complex.exp (Complex.I * ((charCoord Q q).1 : ℂ)) -
      (ε : ℂ) ^ 2 * (a₃ : ℂ) / 3 * A θ₀ ^ 2 *
        Complex.exp (2 * Complex.I * ((charCoord Q q).1 : ℂ)) +
      (ε : ℂ) ^ 2 * (a₃ : ℂ) * ((Complex.normSq (A θ₀) : ℝ) : ℂ) +
      (ε : ℂ) ^ 3 * (alphaCoeff a₃ a₄ : ℂ) * A θ₀ ^ 3 *
        Complex.exp (3 * Complex.I * ((charCoord Q q).1 : ℂ)) +
      (ε : ℂ) ^ 3 * (betaCoeff a₃ a₄ : ℂ) * A θ₀ * ((Complex.normSq (A θ₀) : ℝ) : ℂ) *
        (S (charCoord Q q) - S₀ θ₀) * Complex.exp (Complex.I * ((charCoord Q q).1 : ℂ))) p

/-- Definitional unfolding of `renormBareTrunc`. -/
theorem renormBareTrunc_def (Q a₃ a₄ ε : ℝ) (S S₀ A : ℝ × ℝ → ℂ) (θ₀ : ℝ × ℝ) :
    renormBareTrunc Q a₃ a₄ ε S S₀ A θ₀ = twoRe (fun q ↦
      (ε : ℂ) * A θ₀ * Complex.exp (Complex.I * ((charCoord Q q).1 : ℂ)) -
        (ε : ℂ) ^ 2 * (a₃ : ℂ) / 3 * A θ₀ ^ 2 *
          Complex.exp (2 * Complex.I * ((charCoord Q q).1 : ℂ)) +
        (ε : ℂ) ^ 2 * (a₃ : ℂ) * ((Complex.normSq (A θ₀) : ℝ) : ℂ) +
        (ε : ℂ) ^ 3 * (alphaCoeff a₃ a₄ : ℂ) * A θ₀ ^ 3 *
          Complex.exp (3 * Complex.I * ((charCoord Q q).1 : ℂ)) +
        (ε : ℂ) ^ 3 * (betaCoeff a₃ a₄ : ℂ) * A θ₀ * ((Complex.normSq (A θ₀) : ℝ) : ℂ) *
          (S (charCoord Q q) - S₀ θ₀) * Complex.exp (Complex.I * ((charCoord Q q).1 : ℂ))) :=
  by rfl

/-- Pointwise evaluation formula for `renormBareTrunc`. -/
@[simp]
theorem renormBareTrunc_apply (Q a₃ a₄ ε : ℝ) (S S₀ A : ℝ × ℝ → ℂ) (θ₀ p : ℝ × ℝ) :
    renormBareTrunc Q a₃ a₄ ε S S₀ A θ₀ p = twoRe (fun q ↦
      (ε : ℂ) * A θ₀ * Complex.exp (Complex.I * ((charCoord Q q).1 : ℂ)) -
        (ε : ℂ) ^ 2 * (a₃ : ℂ) / 3 * A θ₀ ^ 2 *
          Complex.exp (2 * Complex.I * ((charCoord Q q).1 : ℂ)) +
        (ε : ℂ) ^ 2 * (a₃ : ℂ) * ((Complex.normSq (A θ₀) : ℝ) : ℂ) +
        (ε : ℂ) ^ 3 * (alphaCoeff a₃ a₄ : ℂ) * A θ₀ ^ 3 *
          Complex.exp (3 * Complex.I * ((charCoord Q q).1 : ℂ)) +
        (ε : ℂ) ^ 3 * (betaCoeff a₃ a₄ : ℂ) * A θ₀ * ((Complex.normSq (A θ₀) : ℝ) : ℂ) *
          (S (charCoord Q q) - S₀ θ₀) * Complex.exp (Complex.I * ((charCoord Q q).1 : ℂ))) p :=
  by rfl

/-- Exact polynomial remainder when substituting `renormBareAmp` into `bareSolution`. -/
theorem bareSolution_renorm_sub_eq (Q a₃ a₄ : ℝ) (S S₀ A : ℝ × ℝ → ℂ) (θ₀ p : ℝ × ℝ) :
    ∃ c₀ c₁ c₂ c₃ c₅ : ℝ, ∀ ε : ℝ,
      bareSolution Q a₃ a₄ S (renormBareAmp (betaCoeff a₃ a₄) ε S₀ A θ₀) ε p -
          renormBareTrunc Q a₃ a₄ ε S S₀ A θ₀ p =
        ε ^ 4 * (c₀ + ε * c₁ + ε ^ 2 * c₂ + ε ^ 3 * c₃ + ε ^ 5 * c₅) := by
  let β := betaCoeff a₃ a₄
  let α := alphaCoeff a₃ a₄
  let a := A θ₀
  let s₀ := S₀ θ₀
  let s := S (charCoord Q p)
  let E₁ := Complex.exp (Complex.I * ((charCoord Q p).1 : ℂ))
  let E₂ := Complex.exp (2 * Complex.I * ((charCoord Q p).1 : ℂ))
  let E₃ := Complex.exp (3 * Complex.I * ((charCoord Q p).1 : ℂ))
  let k : ℂ := -(β : ℂ) * s₀ * a * (a * starRingEnd ℂ a)
  let kc : ℂ := starRingEnd ℂ k
  let z₄ : ℂ := -(a₃ : ℂ) / 3 * (2 * a * k) * E₂ + (a₃ : ℂ) * (k * starRingEnd ℂ a + a * kc)
  let z₅ : ℂ := (α : ℂ) * (3 * a ^ 2 * k) * E₃ +
    (β : ℂ) * (2 * a * k * starRingEnd ℂ a + a ^ 2 * kc) * s * E₁
  let z₆ : ℂ := -(a₃ : ℂ) / 3 * k ^ 2 * E₂ + (a₃ : ℂ) * (k * kc)
  let z₇ : ℂ := (α : ℂ) * (3 * a * k ^ 2) * E₃ +
    (β : ℂ) * (2 * a * k * kc + k ^ 2 * starRingEnd ℂ a) * s * E₁
  let z₉ : ℂ := (α : ℂ) * k ^ 3 * E₃ + (β : ℂ) * (k ^ 2 * kc) * s * E₁
  refine ⟨2 * z₄.re, 2 * z₅.re, 2 * z₆.re, 2 * z₇.re, 2 * z₉.re, fun ε ↦ ?_⟩
  have hA0 : renormBareAmp β ε S₀ A θ₀ = a + (ε : ℂ) ^ 2 * k := by
    simp only [renormBareAmp_apply, normSq_eq_mul_conj, a, β, s₀, k]; ring
  have hnormA0 : ((Complex.normSq (a + (ε : ℂ) ^ 2 * k) : ℝ) : ℂ) =
      (a + (ε : ℂ) ^ 2 * k) * (starRingEnd ℂ a + (ε : ℂ) ^ 2 * kc) := by
    rw [normSq_eq_mul_conj, map_add, map_mul, map_pow, Complex.conj_ofReal]
  have h_re_diff :
      bareSolution Q a₃ a₄ S (renormBareAmp β ε S₀ A θ₀) ε p -
          renormBareTrunc Q a₃ a₄ ε S S₀ A θ₀ p =
        2 * ((ε : ℂ) ^ 4 * z₄ + (ε : ℂ) ^ 5 * z₅ + (ε : ℂ) ^ 6 * z₆ +
          (ε : ℂ) ^ 7 * z₇ + (ε : ℂ) ^ 9 * z₉).re := by
    rw [bareSolution_eq, renormBareTrunc_apply, hA0, twoRe_def, twoRe_def]
    simp only [hnormA0, normSq_eq_mul_conj]
    have hsub : ∀ u v : ℂ, 2 * u.re - 2 * v.re = 2 * (u - v).re := fun u v ↦ by
      rw [Complex.sub_re]; ring
    rw [hsub]; congr 2
    simp only [a, s, E₁, E₂, E₃, β, α, z₄, z₅, z₆, z₇, z₉, k, s₀]; ring
  rw [h_re_diff]
  have hpow : ∀ n : ℕ, ((ε : ℂ) ^ n).re = ε ^ n ∧ ((ε : ℂ) ^ n).im = 0 := fun n ↦ by
    rw [← Complex.ofReal_pow]; exact ⟨rfl, rfl⟩
  simp only [Complex.add_re, Complex.mul_re, (hpow 4).1, (hpow 4).2, (hpow 5).1, (hpow 5).2,
    (hpow 6).1, (hpow 6).2, (hpow 7).1, (hpow 7).2, (hpow 9).1, (hpow 9).2, zero_mul, sub_zero]
  ring

/-- Substituting `renormBareAmp` into `bareSolution` reproduces `renormBareTrunc` up to
`O(ε ^ 4)` as `ε → 0`. -/
theorem bareSolution_renorm_sub_isBigO (Q a₃ a₄ : ℝ) (S S₀ A : ℝ × ℝ → ℂ) (θ₀ p : ℝ × ℝ) :
    (fun ε ↦ bareSolution Q a₃ a₄ S (renormBareAmp (betaCoeff a₃ a₄) ε S₀ A θ₀) ε p -
      renormBareTrunc Q a₃ a₄ ε S S₀ A θ₀ p) =O[𝓝 (0 : ℝ)] fun ε ↦ ε ^ 4 := by
  obtain ⟨c₀, c₁, c₂, c₃, c₅, h⟩ := bareSolution_renorm_sub_eq Q a₃ a₄ S S₀ A θ₀ p
  rw [funext h]
  have hcont : Continuous (fun ε : ℝ ↦ c₀ + ε * c₁ + ε ^ 2 * c₂ + ε ^ 3 * c₃ + ε ^ 5 * c₅) := by
    fun_prop
  simpa using (Asymptotics.isBigO_refl (fun ε : ℝ ↦ ε ^ 4) (𝓝 (0 : ℝ))).mul
    hcont.continuousAt.isBigO

/-- Minimal subtraction (`S₀ = S`, `θ₀ = charCoord Q p`): the `(S - S₀)` secular term cancels
identically. -/
theorem renormBareTrunc_minimal_subtraction (Q a₃ a₄ ε : ℝ) (S A : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    renormBareTrunc Q a₃ a₄ ε S S A (charCoord Q p) p = twoRe (fun q ↦
      (ε : ℂ) * A (charCoord Q p) * Complex.exp (Complex.I * ((charCoord Q q).1 : ℂ)) -
        (ε : ℂ) ^ 2 * (a₃ : ℂ) / 3 * A (charCoord Q p) ^ 2 *
          Complex.exp (2 * Complex.I * ((charCoord Q q).1 : ℂ)) +
        (ε : ℂ) ^ 2 * (a₃ : ℂ) * ((Complex.normSq (A (charCoord Q p)) : ℝ) : ℂ) +
        (ε : ℂ) ^ 3 * (alphaCoeff a₃ a₄ : ℂ) * A (charCoord Q p) ^ 3 *
          Complex.exp (3 * Complex.I * ((charCoord Q q).1 : ℂ))) p := by
  simp [renormBareTrunc_apply, twoRe_def]

private def renormSliceVal (Q a₃ a₄ ε : ℝ) (S : ℝ × ℝ → ℂ) (p : ℝ × ℝ) (a s₀ : ℂ) : ℝ :=
  2 * ((ε : ℂ) * a * Complex.exp (Complex.I * ((charCoord Q p).1 : ℂ)) -
    (ε : ℂ) ^ 2 * (a₃ : ℂ) / 3 * a ^ 2 *
      Complex.exp (2 * Complex.I * ((charCoord Q p).1 : ℂ)) +
    (ε : ℂ) ^ 2 * (a₃ : ℂ) * ((Complex.normSq a : ℝ) : ℂ) +
    (ε : ℂ) ^ 3 * (alphaCoeff a₃ a₄ : ℂ) * a ^ 3 *
      Complex.exp (3 * Complex.I * ((charCoord Q p).1 : ℂ)) +
    (ε : ℂ) ^ 3 * (betaCoeff a₃ a₄ : ℂ) * a * ((Complex.normSq a : ℝ) : ℂ) *
      (S (charCoord Q p) - s₀) * Complex.exp (Complex.I * ((charCoord Q p).1 : ℂ))).re

private def renormSliceDerivRem (Q a₃ a₄ ε : ℝ) (S : ℝ × ℝ → ℂ) (p : ℝ × ℝ)
    (a s₀ a' r : ℂ) : ℝ :=
  2 * ((ε : ℂ) * r * Complex.exp (Complex.I * ((charCoord Q p).1 : ℂ)) -
    (ε : ℂ) ^ 2 * (a₃ : ℂ) / 3 * (2 * a * a') *
      Complex.exp (2 * Complex.I * ((charCoord Q p).1 : ℂ)) +
    (ε : ℂ) ^ 2 * (a₃ : ℂ) * (a' * starRingEnd ℂ a + a * starRingEnd ℂ a') +
    (ε : ℂ) ^ 3 * (alphaCoeff a₃ a₄ : ℂ) * (3 * a ^ 2 * a') *
      Complex.exp (3 * Complex.I * ((charCoord Q p).1 : ℂ)) +
    (ε : ℂ) ^ 3 * (betaCoeff a₃ a₄ : ℂ) *
      (2 * a * a' * starRingEnd ℂ a + a ^ 2 * starRingEnd ℂ a') *
      (S (charCoord Q p) - s₀) * Complex.exp (Complex.I * ((charCoord Q p).1 : ℂ))).re

private lemma hasDerivAt_renormSliceVal (Q a₃ a₄ ε : ℝ) (S : ℝ × ℝ → ℂ) (p : ℝ × ℝ)
    {a s₀ : ℝ → ℂ} {t₀ : ℝ} {a' s₀' r : ℂ} (ha : HasDerivAt a a' t₀)
    (hs₀ : HasDerivAt s₀ s₀' t₀)
    (hRG : a' = (betaCoeff a₃ a₄ : ℂ) * (ε : ℂ) ^ 2 * a t₀ * ((‖a t₀‖ ^ 2 : ℝ) : ℂ) * s₀' + r) :
    HasDerivAt (fun t ↦ renormSliceVal Q a₃ a₄ ε S p (a t) (s₀ t))
      (renormSliceDerivRem Q a₃ a₄ ε S p (a t₀) (s₀ t₀) a' r) t₀ := by
  let E₁ := Complex.exp (Complex.I * ((charCoord Q p).1 : ℂ))
  let E₂ := Complex.exp (2 * Complex.I * ((charCoord Q p).1 : ℂ))
  let E₃ := Complex.exp (3 * Complex.I * ((charCoord Q p).1 : ℂ))
  let β := betaCoeff a₃ a₄
  let α := alphaCoeff a₃ a₄
  let s := S (charCoord Q p)
  have hnorm : HasDerivAt (fun t ↦ ((Complex.normSq (a t) : ℝ) : ℂ))
      (a' * starRingEnd ℂ (a t₀) + a t₀ * starRingEnd ℂ a') t₀ := by
    rw [show (fun t ↦ ((Complex.normSq (a t) : ℝ) : ℂ)) = fun t ↦ a t * starRingEnd ℂ (a t) from
      funext fun t ↦ normSq_eq_mul_conj (a t)]
    exact ha.mul (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t₀ ha)
  have h1 := (ha.const_mul (ε : ℂ)).mul_const E₁
  have h2 := ((by simpa [mul_assoc] using ha.fun_pow 2 :
    HasDerivAt (fun t ↦ a t ^ 2) (2 * a t₀ * a') t₀).const_mul
    ((ε : ℂ) ^ 2 * (a₃ : ℂ) / 3)).mul_const E₂
  have h3 := hnorm.const_mul ((ε : ℂ) ^ 2 * (a₃ : ℂ))
  have h4 := ((by simpa [mul_assoc] using ha.fun_pow 3 :
    HasDerivAt (fun t ↦ a t ^ 3) (3 * a t₀ ^ 2 * a') t₀).const_mul
    ((ε : ℂ) ^ 3 * (α : ℂ))).mul_const E₃
  have h5_sub : HasDerivAt (fun t ↦ s - s₀ t) (-s₀') t₀ := by
    simpa using (hasDerivAt_const t₀ s).fun_sub hs₀
  have h5 := (((ha.mul hnorm).mul h5_sub).const_mul ((ε : ℂ) ^ 3 * (β : ℂ))).mul_const E₁
  have hGre := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t₀
    ((((h1.sub h2).add h3).add h4).add h5)).const_mul 2
  refine (hGre.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · simp only [renormSliceVal, Function.comp_apply, Complex.reCLM_apply, Pi.add_apply,
      Pi.sub_apply, Pi.mul_apply, E₁, E₂, E₃, β, α, s]
    congr 2; ring
  · simp only [renormSliceDerivRem, Complex.reCLM_apply, Pi.mul_apply, E₁, E₂, E₃, β, α, s]
    congr 2
    rw [hRG, Complex.normSq_eq_norm_sq, sq_norm_eq_mul_conj]
    ring

private lemma renormSliceDerivRem_isBigO (Q a₃ a₄ : ℝ) (S : ℝ × ℝ → ℂ) (p : ℝ × ℝ) (s₀ s₀' : ℂ)
    {a_fn a'_fn r_fn : ℝ → ℂ} (ha : a_fn =O[𝓝 (0 : ℝ)] fun _ : ℝ ↦ (1 : ℝ))
    (hr : r_fn =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ 3)
    (hRG : ∀ᶠ ε in 𝓝 (0 : ℝ),
      a'_fn ε = (betaCoeff a₃ a₄ : ℂ) * (ε : ℂ) ^ 2 * a_fn ε *
        ((‖a_fn ε‖ ^ 2 : ℝ) : ℂ) * s₀' + r_fn ε) :
    (fun ε ↦ renormSliceDerivRem Q a₃ a₄ ε S p (a_fn ε) s₀ (a'_fn ε) (r_fn ε)) =O[𝓝 (0 : ℝ)]
      fun ε ↦ ε ^ 4 := by
  let E₁ := Complex.exp (Complex.I * ((charCoord Q p).1 : ℂ))
  let E₂ := Complex.exp (2 * Complex.I * ((charCoord Q p).1 : ℂ))
  let E₃ := Complex.exp (3 * Complex.I * ((charCoord Q p).1 : ℂ))
  have heps : (fun ε : ℝ ↦ (ε : ℂ)) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε := by
    simpa using isBigO_ofReal_pow 1
  have heps2 := isBigO_ofReal_pow 2
  have heps3 := isBigO_ofReal_pow 3
  have hnorm2 : (fun ε ↦ ((‖a_fn ε‖ ^ 2 : ℝ) : ℂ)) =O[𝓝 (0 : ℝ)] fun _ : ℝ ↦ (1 : ℝ) := by
    simpa using (ha.norm_left).pow 2
  have hr2 : r_fn =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ 2 :=
    hr.trans (isBigO_pow_ge (show 2 ≤ 3 by norm_num))
  have hlead : (fun ε ↦ (betaCoeff a₃ a₄ : ℂ) * (ε : ℂ) ^ 2 * a_fn ε *
      ((‖a_fn ε‖ ^ 2 : ℝ) : ℂ) * s₀') =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ 2 :=
    (((((isBigO_const_one (betaCoeff a₃ a₄ : ℂ)).mul heps2).mul ha).mul hnorm2).mul
      (isBigO_const_one s₀')).congr_right fun ε ↦ by ring
  have ha' : a'_fn =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ 2 :=
    (hlead.add hr2).congr' (hRG.mono fun _ h ↦ h.symm) EventuallyEq.rfl
  have ha2 : (fun ε ↦ a_fn ε ^ 2) =O[𝓝 (0 : ℝ)] fun _ : ℝ ↦ (1 : ℝ) := by simpa using ha.pow 2
  have ht1 : (fun ε ↦ (ε : ℂ) * r_fn ε * E₁) =O[𝓝 (0 : ℝ)] fun ε ↦ ε ^ 4 :=
    ((heps.mul hr).mul (isBigO_const_one E₁)).congr_right fun ε ↦ by ring
  have ht2 : (fun ε ↦ (ε : ℂ) ^ 2 * (a₃ : ℂ) / 3 * (2 * a_fn ε * a'_fn ε) * E₂) =O[𝓝 (0 : ℝ)]
      fun ε ↦ ε ^ 4 :=
    (((heps2.mul (isBigO_const_one ((a₃ : ℂ) / 3))).mul
      ((isBigO_const_one (2 : ℂ)).mul (ha.mul ha'))).mul (isBigO_const_one E₂)).congr
      (fun ε ↦ by ring) (fun ε ↦ by ring)
  have ht3 : (fun ε ↦ (ε : ℂ) ^ 2 * (a₃ : ℂ) *
      (a'_fn ε * starRingEnd ℂ (a_fn ε) + a_fn ε * starRingEnd ℂ (a'_fn ε))) =O[𝓝 (0 : ℝ)]
      fun ε ↦ ε ^ 4 := by
    have hsum := ((ha'.mul (isBigO_conj ha)).congr_right fun ε ↦ by ring :
        (fun ε ↦ a'_fn ε * starRingEnd ℂ (a_fn ε)) =O[𝓝 0] fun ε : ℝ ↦ ε ^ 2).add
      ((ha.mul (isBigO_conj ha')).congr_right fun ε ↦ by ring :
        (fun ε ↦ a_fn ε * starRingEnd ℂ (a'_fn ε)) =O[𝓝 0] fun ε : ℝ ↦ ε ^ 2)
    exact ((heps2.mul (isBigO_const_one (a₃ : ℂ))).mul hsum).congr_right fun ε ↦ by ring
  have ht4 : (fun ε ↦ (ε : ℂ) ^ 3 * (alphaCoeff a₃ a₄ : ℂ) *
      (3 * a_fn ε ^ 2 * a'_fn ε) * E₃) =O[𝓝 (0 : ℝ)] fun ε ↦ ε ^ 4 :=
    ((((heps3.mul (isBigO_const_one (alphaCoeff a₃ a₄ : ℂ))).mul
      (((isBigO_const_one (3 : ℂ)).mul ha2).mul ha')).mul (isBigO_const_one E₃)).congr_right
      fun ε ↦ by ring).trans (isBigO_pow_ge (show 4 ≤ 5 by norm_num))
  have ht5 : (fun ε ↦ (ε : ℂ) ^ 3 * (betaCoeff a₃ a₄ : ℂ) *
      (2 * a_fn ε * a'_fn ε * starRingEnd ℂ (a_fn ε) + a_fn ε ^ 2 * starRingEnd ℂ (a'_fn ε)) *
      (S (charCoord Q p) - s₀) * E₁) =O[𝓝 (0 : ℝ)] fun ε ↦ ε ^ 4 := by
    have hm1 : (fun ε ↦ 2 * a_fn ε * a'_fn ε * starRingEnd ℂ (a_fn ε)) =O[𝓝 (0 : ℝ)]
        fun ε ↦ ε ^ 2 :=
      (((isBigO_const_one (2 : ℂ)).mul (ha.mul ha')).mul (isBigO_conj ha)).congr
        (fun ε ↦ by ring) (fun ε ↦ by ring)
    have hm2 : (fun ε ↦ a_fn ε ^ 2 * starRingEnd ℂ (a'_fn ε)) =O[𝓝 (0 : ℝ)] fun ε ↦ ε ^ 2 :=
      (ha2.mul (isBigO_conj ha')).congr_right fun ε ↦ by ring
    exact (((((heps3.mul (isBigO_const_one (betaCoeff a₃ a₄ : ℂ))).mul (hm1.add hm2)).mul
      (isBigO_const_one (S (charCoord Q p) - s₀))).mul (isBigO_const_one E₁)).congr_right
      fun ε ↦ by ring).trans (isBigO_pow_ge (show 4 ≤ 5 by norm_num))
  simpa [renormSliceDerivRem] using
    (isBigO_re ((((ht1.sub ht2).add ht3).add ht4).add ht5)).const_mul_left 2

/-- **First-order RG consistency theorem**: differentiating `θ₀ ↦ renormBareTrunc ... θ₀ p`
with respect to the renormalization scales cancels the `ε ^ 1` and `ε ^ 3 * ∂ S₀` terms
identically whenever `A` solves the first-order RG equations, leaving an `O(ε ^ 4)` residual. -/
theorem rgFirstOrder_eq_zero_residual (Q a₃ a₄ : ℝ) (S S₀ : ℝ × ℝ → ℂ) (θ₀ p : ℝ × ℝ)
    (A : ℝ → ℝ × ℝ → ℂ) (r₁ r₂ : ℝ → ℂ)
    (hA_cd : ∀ᶠ ε in 𝓝 (0 : ℝ), ContDiffAt ℝ 1 (A ε) θ₀) (hS₀ : ContDiffAt ℝ 1 S₀ θ₀)
    (hRG₁ : ∀ᶠ ε in 𝓝 (0 : ℝ),
      partialFst (A ε) θ₀ =
        (betaCoeff a₃ a₄ : ℂ) * (ε : ℂ) ^ 2 * A ε θ₀ * ((‖A ε θ₀‖ ^ 2 : ℝ) : ℂ) *
          partialFst S₀ θ₀ + r₁ ε)
    (hRG₂ : ∀ᶠ ε in 𝓝 (0 : ℝ),
      partialSnd (A ε) θ₀ =
        (betaCoeff a₃ a₄ : ℂ) * (ε : ℂ) ^ 2 * A ε θ₀ * ((‖A ε θ₀‖ ^ 2 : ℝ) : ℂ) *
          partialSnd S₀ θ₀ + r₂ ε)
    (hA_bound : (fun ε ↦ A ε θ₀) =O[𝓝 (0 : ℝ)] fun _ ↦ (1 : ℝ))
    (hr₁ : r₁ =O[𝓝 (0 : ℝ)] fun ε ↦ ε ^ 3) (hr₂ : r₂ =O[𝓝 (0 : ℝ)] fun ε ↦ ε ^ 3) :
    (fun ε ↦ partialFst (fun θ ↦ renormBareTrunc Q a₃ a₄ ε S S₀ (A ε) θ p) θ₀) =O[𝓝 (0 : ℝ)]
        (fun ε ↦ ε ^ 4) ∧
      (fun ε ↦ partialSnd (fun θ ↦ renormBareTrunc Q a₃ a₄ ε S S₀ (A ε) θ p) θ₀) =O[𝓝 (0 : ℝ)]
        (fun ε ↦ ε ^ 4) := by
  have hS₀_fst : HasDerivAt (fun t ↦ S₀ (t, θ₀.2)) (partialFst S₀ θ₀) θ₀.1 :=
    hasDerivAt_fst_of_contDiffAt hS₀
  have hS₀_snd : HasDerivAt (fun y ↦ S₀ (θ₀.1, y)) (partialSnd S₀ θ₀) θ₀.2 :=
    hasDerivAt_snd_of_contDiffAt hS₀
  have h_fst_eq : ∀ᶠ ε in 𝓝 (0 : ℝ),
      partialFst (fun θ ↦ renormBareTrunc Q a₃ a₄ ε S S₀ (A ε) θ p) θ₀ =
        renormSliceDerivRem Q a₃ a₄ ε S p (A ε θ₀) (S₀ θ₀) (partialFst (A ε) θ₀) (r₁ ε) := by
    filter_upwards [hA_cd, hRG₁] with ε hA h1
    have hA_fst : HasDerivAt (fun t ↦ A ε (t, θ₀.2)) (partialFst (A ε) θ₀) θ₀.1 :=
      hasDerivAt_fst_of_contDiffAt hA
    rw [partialFst_def, show (fun t ↦ renormBareTrunc Q a₃ a₄ ε S S₀ (A ε) (t, θ₀.2) p) =
      fun t ↦ renormSliceVal Q a₃ a₄ ε S p (A ε (t, θ₀.2)) (S₀ (t, θ₀.2)) from
      funext fun t ↦ by simp [renormBareTrunc_apply, renormSliceVal, twoRe_def]]
    exact (hasDerivAt_renormSliceVal Q a₃ a₄ ε S p hA_fst hS₀_fst h1).deriv
  have h_snd_eq : ∀ᶠ ε in 𝓝 (0 : ℝ),
      partialSnd (fun θ ↦ renormBareTrunc Q a₃ a₄ ε S S₀ (A ε) θ p) θ₀ =
        renormSliceDerivRem Q a₃ a₄ ε S p (A ε θ₀) (S₀ θ₀) (partialSnd (A ε) θ₀) (r₂ ε) := by
    filter_upwards [hA_cd, hRG₂] with ε hA h2
    have hA_snd : HasDerivAt (fun y ↦ A ε (θ₀.1, y)) (partialSnd (A ε) θ₀) θ₀.2 :=
      hasDerivAt_snd_of_contDiffAt hA
    rw [partialSnd_def, show (fun y ↦ renormBareTrunc Q a₃ a₄ ε S S₀ (A ε) (θ₀.1, y) p) =
      fun y ↦ renormSliceVal Q a₃ a₄ ε S p (A ε (θ₀.1, y)) (S₀ (θ₀.1, y)) from
      funext fun y ↦ by simp [renormBareTrunc_apply, renormSliceVal, twoRe_def]]
    exact (hasDerivAt_renormSliceVal Q a₃ a₄ ε S p hA_snd hS₀_snd h2).deriv
  exact ⟨(renormSliceDerivRem_isBigO Q a₃ a₄ S p (S₀ θ₀) (partialFst S₀ θ₀) hA_bound hr₁
      hRG₁).congr' (h_fst_eq.mono fun _ h ↦ h.symm) EventuallyEq.rfl,
    (renormSliceDerivRem_isBigO Q a₃ a₄ S p (S₀ θ₀) (partialSnd S₀ θ₀) hA_bound hr₂
      hRG₂).congr' (h_snd_eq.mono fun _ h ↦ h.symm) EventuallyEq.rfl⟩

/-- **Secular elimination at second order (general form with remainders)**: taking the
characteristic wave combination `2 * I * ∂_{θ₀} A + waveOp A` cancels the secular function
`S` via `2 * I * ∂_{θ₀} S + waveOp S = 1`. -/
theorem rgSecondOrderElimination_with_remainder (Q β ε : ℝ) {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {θ₀ : ℝ × ℝ} (hθ₀ : θ₀ ∈ Ω) {A S R₁ R₂ : ℝ × ℝ → ℂ} (hA : ContDiffOn ℝ 2 A Ω)
    (hS : ContDiff ℝ 2 S) (hsec : IsSecularTerm Q S) (hR₁ : ContDiffOn ℝ 1 R₁ Ω)
    (hR₂ : ContDiffOn ℝ 1 R₂ Ω)
    (hRG₁ : ∀ θ ∈ Ω,
      partialFst A θ = (β : ℂ) * (ε : ℂ) ^ 2 * A θ * ((‖A θ‖ ^ 2 : ℝ) : ℂ) *
        partialFst S θ + R₁ θ)
    (hRG₂ : ∀ θ ∈ Ω,
      partialSnd A θ = (β : ℂ) * (ε : ℂ) ^ 2 * A θ * ((‖A θ‖ ^ 2 : ℝ) : ℂ) *
        partialSnd S θ + R₂ θ) :
    2 * Complex.I * partialFst A θ₀ + waveOp A θ₀ =
      (β : ℂ) * (ε : ℂ) ^ 2 * A θ₀ * ((‖A θ₀‖ ^ 2 : ℝ) : ℂ) +
        (β : ℂ) * (ε : ℂ) ^ 2 *
          ((2 * ((‖A θ₀‖ ^ 2 : ℝ) : ℂ) * partialFst A θ₀ +
              A θ₀ ^ 2 * starRingEnd ℂ (partialFst A θ₀)) * partialFst S θ₀ -
            (2 * ((‖A θ₀‖ ^ 2 : ℝ) : ℂ) * partialSnd A θ₀ +
              A θ₀ ^ 2 * starRingEnd ℂ (partialSnd A θ₀)) * partialSnd S θ₀) +
        2 * Complex.I * R₁ θ₀ + partialFst R₁ θ₀ - partialSnd R₂ θ₀ := by
  let c : ℂ := (β : ℂ) * (ε : ℂ) ^ 2
  let M : ℝ × ℝ → ℂ := fun θ ↦ A θ * ((‖A θ‖ ^ 2 : ℝ) : ℂ)
  have hA1 : ContDiffOn ℝ 1 A Ω := hA.of_le (by norm_num)
  have hnorm_cd : ContDiffOn ℝ 1 (fun θ ↦ ((‖A θ‖ ^ 2 : ℝ) : ℂ)) Ω := fun θ hθ ↦
    (Complex.ofRealCLM.contDiff.contDiffAt.comp θ
      (contDiffAt_sq_norm (hA1.contDiffAt (hΩ.mem_nhds hθ)))).contDiffWithinAt
  have hM_cd : ContDiffOn ℝ 1 M Ω := hA1.mul hnorm_cd
  have h2 : (2 : WithTop ℕ∞) = 1 + 1 := by norm_num
  have hS1 : ContDiffOn ℝ 1 (partialFst S) univ := (h2 ▸ hS.contDiffOn).partialFst isOpen_univ
  have hS2 : ContDiffOn ℝ 1 (partialSnd S) univ := (h2 ▸ hS.contDiffOn).partialSnd isOpen_univ
  have hFst_eq : EqOn (partialFst A) (fun θ ↦ c * M θ * partialFst S θ + R₁ θ) Ω := fun θ hθ ↦ by
    rw [hRG₁ θ hθ]; simp only [c, M]; ring
  have hSnd_eq : EqOn (partialSnd A) (fun θ ↦ c * M θ * partialSnd S θ + R₂ θ) Ω := fun θ hθ ↦ by
    rw [hRG₂ θ hθ]; simp only [c, M]; ring
  have hAA₁ : partialFst (partialFst A) θ₀ =
      c * partialFst M θ₀ * partialFst S θ₀ + c * M θ₀ * partialFst (partialFst S) θ₀ +
        partialFst R₁ θ₀ := by
    rw [partialFst_congrOn hΩ hθ₀ hFst_eq]
    have dM0 := hM_cd.differentiableAt_fst hΩ le_rfl hθ₀
    have hcM : partialFst (fun θ ↦ c * M θ) θ₀ = c * partialFst M θ₀ := by
      rw [partialFst_def, partialFst_def]; exact (dM0.hasDerivAt.const_mul c).deriv
    rw [partialFst_add ((dM0.const_mul c).mul
        (hS1.differentiableAt_fst isOpen_univ le_rfl (mem_univ θ₀)))
        (hR₁.differentiableAt_fst hΩ le_rfl hθ₀),
      show (fun q ↦ c * M q * partialFst S q) = fun q ↦ (c * M q) * partialFst S q from rfl,
      partialFst_cmul (dM0.const_mul c)
        (hS1.differentiableAt_fst isOpen_univ le_rfl (mem_univ θ₀)), hcM]
  have hAA₂ : partialSnd (partialSnd A) θ₀ =
      c * partialSnd M θ₀ * partialSnd S θ₀ + c * M θ₀ * partialSnd (partialSnd S) θ₀ +
        partialSnd R₂ θ₀ := by
    rw [partialSnd_congrOn hΩ hθ₀ hSnd_eq]
    have dM0 := hM_cd.differentiableAt_snd hΩ le_rfl hθ₀
    have hcM : partialSnd (fun θ ↦ c * M θ) θ₀ = c * partialSnd M θ₀ := by
      rw [partialSnd_def, partialSnd_def]; exact (dM0.hasDerivAt.const_mul c).deriv
    rw [partialSnd_add ((dM0.const_mul c).mul
        (hS2.differentiableAt_snd isOpen_univ le_rfl (mem_univ θ₀)))
        (hR₂.differentiableAt_snd hΩ le_rfl hθ₀),
      show (fun q ↦ c * M q * partialSnd S q) = fun q ↦ (c * M q) * partialSnd S q from rfl,
      partialSnd_cmul (dM0.const_mul c)
        (hS2.differentiableAt_snd isOpen_univ le_rfl (mem_univ θ₀)), hcM]
  have hnorm_at := hnorm_cd.contDiffAt (hΩ.mem_nhds hθ₀)
  have hM_fst : partialFst M θ₀ =
      2 * ((‖A θ₀‖ ^ 2 : ℝ) : ℂ) * partialFst A θ₀ +
        A θ₀ ^ 2 * starRingEnd ℂ (partialFst A θ₀) := by
    have dA := hA1.differentiableAt_fst hΩ le_rfl hθ₀
    rw [show M = fun q ↦ A q * ((‖A q‖ ^ 2 : ℝ) : ℂ) from rfl,
      partialFst_cmul dA (hasDerivAt_fst_of_contDiffAt hnorm_at).differentiableAt,
      partialFst_sq_norm_cast dA, sq_norm_eq_mul_conj]
    ring
  have hM_snd : partialSnd M θ₀ =
      2 * ((‖A θ₀‖ ^ 2 : ℝ) : ℂ) * partialSnd A θ₀ +
        A θ₀ ^ 2 * starRingEnd ℂ (partialSnd A θ₀) := by
    have dA := hA1.differentiableAt_snd hΩ le_rfl hθ₀
    rw [show M = fun q ↦ A q * ((‖A q‖ ^ 2 : ℝ) : ℂ) from rfl,
      partialSnd_cmul dA (hasDerivAt_snd_of_contDiffAt hnorm_at).differentiableAt,
      partialSnd_sq_norm_cast dA, sq_norm_eq_mul_conj]
    ring
  have hS_eq := (isSecularTerm_iff Q hS).mp hsec θ₀
  have hS_wave := waveOp_def S θ₀
  rw [waveOp_def, hAA₁, hAA₂, hM_fst, hM_snd]
  nth_rw 1 [hRG₁ θ₀ hθ₀]
  linear_combination c * M θ₀ * (hS_eq - hS_wave)

/-- **Secular elimination at second order**: if `A` satisfies the exact first-order RG PDEs on
`ℝ × ℝ` for a `C^2` secular term `S`, then `2 * I * ∂_{θ₀} A + waveOp A` eliminates `S` from
the `O(ε ^ 2)` leading term, yielding `β * ε ^ 2 * A * |A| ^ 2` up to an explicit `O(ε ^ 4)`
correction. -/
theorem rgSecondOrderElimination (Q β ε : ℝ) {A S : ℝ × ℝ → ℂ} (hA : ContDiff ℝ 2 A)
    (hS : ContDiff ℝ 2 S) (hsec : IsSecularTerm Q S)
    (hRG₁ : ∀ θ : ℝ × ℝ,
      partialFst A θ = (β : ℂ) * (ε : ℂ) ^ 2 * A θ * ((‖A θ‖ ^ 2 : ℝ) : ℂ) * partialFst S θ)
    (hRG₂ : ∀ θ : ℝ × ℝ,
      partialSnd A θ = (β : ℂ) * (ε : ℂ) ^ 2 * A θ * ((‖A θ‖ ^ 2 : ℝ) : ℂ) * partialSnd S θ)
    (θ₀ : ℝ × ℝ) :
    2 * Complex.I * partialFst A θ₀ + waveOp A θ₀ =
      (β : ℂ) * (ε : ℂ) ^ 2 * A θ₀ * ((‖A θ₀‖ ^ 2 : ℝ) : ℂ) +
        (β : ℂ) ^ 2 * (ε : ℂ) ^ 4 * A θ₀ * ((‖A θ₀‖ ^ 4 : ℝ) : ℂ) *
          ((2 * partialFst S θ₀ + starRingEnd ℂ (partialFst S θ₀)) * partialFst S θ₀ -
            (2 * partialSnd S θ₀ + starRingEnd ℂ (partialSnd S θ₀)) * partialSnd S θ₀) := by
  have h := rgSecondOrderElimination_with_remainder Q β ε isOpen_univ (mem_univ θ₀)
    hA.contDiffOn hS hsec (contDiffOn_const (c := (0 : ℂ))) (contDiffOn_const (c := (0 : ℂ)))
    (fun θ _ ↦ by simpa using hRG₁ θ) (fun θ _ ↦ by simpa using hRG₂ θ)
  rw [h, hRG₁ θ₀, hRG₂ θ₀]
  simp only [partialFst_const, partialSnd_const, add_zero, sub_zero, map_mul,
    map_pow, Complex.conj_ofReal]
  have h4 : ((‖A θ₀‖ ^ 4 : ℝ) : ℂ) = ((‖A θ₀‖ ^ 2 : ℝ) : ℂ) ^ 2 := by push_cast; ring
  rw [h4, sq_norm_eq_mul_conj]; ring

/-- Asymptotic `O(ε ^ 4)` error bound in `rgSecondOrderElimination` when `A ε θ₀ = O(1)` and `A ε`
solves the exact first-order RG equations for each small `ε`. -/
theorem rgSecondOrderElimination_isBigO (Q β : ℝ) (S : ℝ × ℝ → ℂ) (hS : ContDiff ℝ 2 S)
    (hsec : IsSecularTerm Q S) (A : ℝ → ℝ × ℝ → ℂ) (θ₀ : ℝ × ℝ)
    (hA : ∀ᶠ ε in 𝓝 (0 : ℝ), ContDiff ℝ 2 (A ε))
    (hRG₁ : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ θ : ℝ × ℝ,
      partialFst (A ε) θ =
        (β : ℂ) * (ε : ℂ) ^ 2 * A ε θ * ((‖A ε θ‖ ^ 2 : ℝ) : ℂ) * partialFst S θ)
    (hRG₂ : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ θ : ℝ × ℝ,
      partialSnd (A ε) θ =
        (β : ℂ) * (ε : ℂ) ^ 2 * A ε θ * ((‖A ε θ‖ ^ 2 : ℝ) : ℂ) * partialSnd S θ)
    (hA_bound : (fun ε ↦ A ε θ₀) =O[𝓝 (0 : ℝ)] fun _ ↦ (1 : ℝ)) :
    (fun ε ↦ 2 * Complex.I * partialFst (A ε) θ₀ + waveOp (A ε) θ₀ -
      (β : ℂ) * (ε : ℂ) ^ 2 * A ε θ₀ * ((‖A ε θ₀‖ ^ 2 : ℝ) : ℂ)) =O[𝓝 (0 : ℝ)]
      fun ε ↦ ε ^ 4 := by
  let C : ℂ := (2 * partialFst S θ₀ + starRingEnd ℂ (partialFst S θ₀)) * partialFst S θ₀ -
    (2 * partialSnd S θ₀ + starRingEnd ℂ (partialSnd S θ₀)) * partialSnd S θ₀
  have heq : ∀ᶠ ε in 𝓝 (0 : ℝ),
      2 * Complex.I * partialFst (A ε) θ₀ + waveOp (A ε) θ₀ -
        (β : ℂ) * (ε : ℂ) ^ 2 * A ε θ₀ * ((‖A ε θ₀‖ ^ 2 : ℝ) : ℂ) =
      (β : ℂ) ^ 2 * (ε : ℂ) ^ 4 * A ε θ₀ * ((‖A ε θ₀‖ ^ 4 : ℝ) : ℂ) * C := by
    filter_upwards [hA, hRG₁, hRG₂] with ε hAε h1 h2
    rw [rgSecondOrderElimination Q β ε hAε hS hsec h1 h2 θ₀]; simp only [C]; ring
  have hnorm4 : (fun ε ↦ ((‖A ε θ₀‖ ^ 4 : ℝ) : ℂ)) =O[𝓝 (0 : ℝ)] fun _ : ℝ ↦ (1 : ℝ) := by
    simpa using (hA_bound.norm_left).pow 4
  have hbound : (fun ε ↦ (β : ℂ) ^ 2 * (ε : ℂ) ^ 4 * A ε θ₀ * ((‖A ε θ₀‖ ^ 4 : ℝ) : ℂ) * C)
      =O[𝓝 (0 : ℝ)] fun ε ↦ ε ^ 4 :=
    (((((isBigO_const_one ((β : ℂ) ^ 2)).mul (isBigO_ofReal_pow 4)).mul hA_bound).mul
      hnorm4).mul (isBigO_const_one C)).congr_right fun ε ↦ by ring
  exact hbound.congr' (heq.mono fun _ h ↦ h.symm) EventuallyEq.rfl

end Renormalization

/-! ### 2. Universal RG Q-Ball PDE -/

section UniversalQBall

/-- Map from the slow envelope `A(θ, θ̄)` to the relativistic complex field
`Ψ(t, x) = √(β / 2) * ε * A(θ, θ̄) * exp (I * θ)`. -/
def rgEnvelopeToField (Q β ε : ℝ) (A : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  ((Real.sqrt (β / 2) * ε : ℝ) : ℂ) * A (charCoord Q p) *
    Complex.exp (Complex.I * ((charCoord Q p).1 : ℂ))

/-- Definitional unfolding of `rgEnvelopeToField`. -/
theorem rgEnvelopeToField_def (Q β ε : ℝ) (A : ℝ × ℝ → ℂ) :
    rgEnvelopeToField Q β ε A = fun p ↦
      ((Real.sqrt (β / 2) * ε : ℝ) : ℂ) * A (charCoord Q p) *
        Complex.exp (Complex.I * ((charCoord Q p).1 : ℂ)) := by rfl

/-- Pointwise evaluation formula for `rgEnvelopeToField`. -/
@[simp]
theorem rgEnvelopeToField_apply (Q β ε : ℝ) (A : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    rgEnvelopeToField Q β ε A p =
      ((Real.sqrt (β / 2) * ε : ℝ) : ℂ) * A (charCoord Q p) *
        Complex.exp (Complex.I * ((charCoord Q p).1 : ℂ)) := by rfl

/-- Exact algebraic equivalence between the universal relativistic `Q`-ball PDE residual
`(∂^2 + 1) Ψ - 2 Ψ |Ψ|^2` and the characteristic envelope PDE residual
`2 * I * ∂_θ A + ∂_θ^2 A - ∂_{θ̄}^2 A - β * ε ^ 2 * A |A|^2` whenever `0 ≤ β`. -/
theorem kleinGordonOp_rgEnvelopeToField_sub (Q β ε : ℝ) (hβ : 0 ≤ β) {A : ℝ × ℝ → ℂ}
    {p : ℝ × ℝ} (hA : ContDiffAt ℝ 2 A (charCoord Q p)) :
    kleinGordonOp (rgEnvelopeToField Q β ε A) p -
        2 * rgEnvelopeToField Q β ε A p * ((‖rgEnvelopeToField Q β ε A p‖ ^ 2 : ℝ) : ℂ) =
      ((Real.sqrt (β / 2) * ε : ℝ) : ℂ) * Complex.exp (Complex.I * ((charCoord Q p).1 : ℂ)) *
        (2 * Complex.I * partialFst A (charCoord Q p) + waveOp A (charCoord Q p) -
          (β : ℂ) * (ε : ℂ) ^ 2 * A (charCoord Q p) * ((‖A (charCoord Q p)‖ ^ 2 : ℝ) : ℂ)) := by
  obtain ⟨U, hU_mem, hU_open, hU_cd⟩ := exists_isOpen_contDiffOn_of_contDiffAt hA
  let V := charCoord Q ⁻¹' U
  have hV_open : IsOpen V := hU_open.preimage (contDiff_charCoord Q (n := 0)).continuous
  let φ : ℝ × ℝ → ℂ := fun q ↦
    A (charCoord Q q) * Complex.exp (Complex.I * ((charCoord Q q).1 : ℂ))
  have hφ_cd : ContDiffOn ℝ 2 φ V :=
    (hU_cd.comp (contDiff_charCoord Q).contDiffOn fun _ hq ↦ hq).mul
      (by simpa using (contDiff_charPhase Q 1).of_le le_top |>.contDiffOn)
  have h_env : rgEnvelopeToField Q β ε A = fun q ↦ ((Real.sqrt (β / 2) * ε : ℝ) : ℂ) * φ q :=
    funext fun q ↦ by simp [rgEnvelopeToField_apply, φ, mul_assoc]
  have hkg : kleinGordonOp (rgEnvelopeToField Q β ε A) p =
      ((Real.sqrt (β / 2) * ε : ℝ) : ℂ) *
        (Complex.exp (Complex.I * ((charCoord Q p).1 : ℂ)) *
          (2 * Complex.I * partialFst A (charCoord Q p) + waveOp A (charCoord Q p))) := by
    rw [h_env, kleinGordonOp_const_mul hV_open _ hφ_cd hU_mem,
      kleinGordonOp_comp_charCoord_mul_cexp Q hA]
  have hnorm_exp : ‖Complex.exp (Complex.I * ((charCoord Q p).1 : ℂ))‖ = 1 := by simp
  have hnorm_sq : ‖rgEnvelopeToField Q β ε A p‖ ^ 2 =
      (β / 2) * ε ^ 2 * ‖A (charCoord Q p)‖ ^ 2 := by
    rw [rgEnvelopeToField_apply, norm_mul, norm_mul, hnorm_exp, mul_one, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs, mul_pow, Real.sq_sqrt (by positivity)]
  rw [hkg, hnorm_sq, rgEnvelopeToField_apply]; push_cast; ring

/-- Equivalence of PDE solutions: when `0 < β` and `ε ≠ 0`, `Ψ = rgEnvelopeToField Q β ε A` solves
`(∂^2 + 1) Ψ = 2 Ψ |Ψ|^2` at `p` iff `A` solves the universal RG equation at `charCoord Q p`. -/
theorem kleinGordonOp_rgEnvelopeToField_eq_iff {Q β ε : ℝ} (hβ : 0 < β) (hε : ε ≠ 0)
    {A : ℝ × ℝ → ℂ} {p : ℝ × ℝ} (hA : ContDiffAt ℝ 2 A (charCoord Q p)) :
    kleinGordonOp (rgEnvelopeToField Q β ε A) p =
        2 * rgEnvelopeToField Q β ε A p * ((‖rgEnvelopeToField Q β ε A p‖ ^ 2 : ℝ) : ℂ) ↔
      2 * Complex.I * partialFst A (charCoord Q p) + waveOp A (charCoord Q p) =
        (β : ℂ) * (ε : ℂ) ^ 2 * A (charCoord Q p) * ((‖A (charCoord Q p)‖ ^ 2 : ℝ) : ℂ) := by
  have hc_ne : ((Real.sqrt (β / 2) * ε : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((charCoord Q p).1 : ℂ)) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast mul_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne' hε)
      (Complex.exp_ne_zero _)
  rw [← sub_eq_zero, kleinGordonOp_rgEnvelopeToField_sub Q β ε hβ.le hA, mul_eq_zero,
    or_iff_right hc_ne, sub_eq_zero]

end UniversalQBall

end Papers.arxiv_2410_24109
