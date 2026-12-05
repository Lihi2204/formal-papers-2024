module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Blaschke, T. Romańczukiewicz, K.
   Sławińska, A. Wereszczyński, "Oscillons from $Q$-balls through renormalization",
   arXiv:2410.24109 (v1), https://arxiv.org/abs/2410.24109v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_24109.Renormalization
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Dressed Oscillon Formula, Asymptotic Residual Theorem, and Exotic $\phi^6$ Degeneracy

Formalization of the dressed oscillon reconstruction map, the exact cancellation identity and
$\mathcal{O}(\varepsilon^4)$ PDE residual theorems for both cubic-quartic and general $C^5$
potentials, and the order-5 degeneracy at $a_3 = a_4 = 0$ (exotic $\phi^6$ class) from F.
Blaschke, T. Romańczukiewicz, K. Sławińska, and A. Wereszczyński, *Oscillons from $Q$-balls
through renormalization* (`arXiv:2410.24109v1`), under standard Lean axioms.

## Main declarations

* `dressedOscillon`, `dressedOscillon_eq_renormBareTrunc`: the dressing formula mapping a complex
  $Q$-ball field $\Psi$ to a real oscillon field $\phi_R$ and its exact agreement with
  minimal-subtraction `renormBareTrunc`.
* `dressedOscillon_cubicQuad_residual_identity`, `dressedOscillon_pde_residual_isBigO`,
  `dressedOscillon_general_potential_residual_isBigO`: exact degree 1–3 cancellation identity and
  $\mathcal{O}(\varepsilon^4)$ asymptotic oscillon theorems for cubic-quartic and general $C^5$
  potentials.
* `phiTwo_zero_coeff`, `phiThree_zero_coeff`, `hasDerivAt_exoticPhi6Potential`,
  `deriv_exoticPhi6Potential`, `perturbative_exoticPhi6_hierarchy_vanishes`,
  `perturbative_exoticPhi6_residual_eq`, `perturbative_exoticPhi6_residual_isBigO`: degeneracy at
  $a_3 = a_4 = 0$ (exotic $\phi^6$ class, where the leading nonlinearity enters at
  $\mathcal{O}(\varepsilon^5)$).

## Source correspondence

* `RG_oscillon_short_v8.tex` Section III (`\label{sec:III}`,
  lines 325–336): Eq. (18) dressing formula and the $a_3 = a_4 = 0$ ($\phi^6$) discussion.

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

private lemma sq_norm_eq_mul_conj (z : ℂ) :
    ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := by
  rw [Complex.sq_norm, Complex.mul_conj]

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

private lemma isBigO_const_one {E : Type*} [NormedAddCommGroup E] {α : Type*} {l : Filter α}
    (c : E) : (fun _ : α ↦ c) =O[l] fun _ : α ↦ (1 : ℝ) :=
  Asymptotics.isBigO_const_const c one_ne_zero l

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

private lemma isBigO_pow_of_isBigO {E : Type*} [NormedField E] {u : ℝ → E} {k : ℕ}
    (hu : u =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε) :
    (fun ε ↦ u ε ^ k) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ k := by
  simpa using hu.pow k

private lemma isBigO_sq_norm_of_isBigO {u : ℝ → ℂ}
    (hu : u =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε) :
    (fun ε ↦ ‖u ε‖ ^ 2) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ 2 := by
  simpa using (hu.norm_left).pow 2

/-! ### 1. Dressed Oscillon Formula and Asymptotic Residual Theorems -/

section DressedOscillon

/-- Dressing formula mapping a complex field `Ψ` of the universal `Q`-ball equation to a real
oscillon field `φ_R` for the scalar potential with parameters `(a₃, a₄)`. -/
def dressedOscillon (a₃ a₄ : ℝ) (Ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℝ :=
  twoRe (fun q ↦
    (Real.sqrt (2 / betaCoeff a₃ a₄) : ℂ) * Ψ q -
      ((2 * a₃ / (3 * betaCoeff a₃ a₄) : ℝ) : ℂ) * Ψ q ^ 2 +
      ((2 * a₃ / betaCoeff a₃ a₄ : ℝ) : ℂ) * ((‖Ψ q‖ ^ 2 : ℝ) : ℂ) +
      ((alphaCoeff a₃ a₄ * Real.sqrt (2 / betaCoeff a₃ a₄) ^ 3 : ℝ) : ℂ) * Ψ q ^ 3) p

/-- Definitional unfolding of `dressedOscillon`. -/
theorem dressedOscillon_def (a₃ a₄ : ℝ) (Ψ : ℝ × ℝ → ℂ) :
    dressedOscillon a₃ a₄ Ψ = twoRe (fun q ↦
      (Real.sqrt (2 / betaCoeff a₃ a₄) : ℂ) * Ψ q -
        ((2 * a₃ / (3 * betaCoeff a₃ a₄) : ℝ) : ℂ) * Ψ q ^ 2 +
        ((2 * a₃ / betaCoeff a₃ a₄ : ℝ) : ℂ) * ((‖Ψ q‖ ^ 2 : ℝ) : ℂ) +
        ((alphaCoeff a₃ a₄ * Real.sqrt (2 / betaCoeff a₃ a₄) ^ 3 : ℝ) : ℂ) * Ψ q ^ 3) := by rfl

/-- Pointwise evaluation formula for `dressedOscillon`. -/
@[simp]
theorem dressedOscillon_apply (a₃ a₄ : ℝ) (Ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    dressedOscillon a₃ a₄ Ψ p = twoRe (fun q ↦
      (Real.sqrt (2 / betaCoeff a₃ a₄) : ℂ) * Ψ q -
        ((2 * a₃ / (3 * betaCoeff a₃ a₄) : ℝ) : ℂ) * Ψ q ^ 2 +
        ((2 * a₃ / betaCoeff a₃ a₄ : ℝ) : ℂ) * ((‖Ψ q‖ ^ 2 : ℝ) : ℂ) +
        ((alphaCoeff a₃ a₄ * Real.sqrt (2 / betaCoeff a₃ a₄) ^ 3 : ℝ) : ℂ) * Ψ q ^ 3) p := by rfl

/-- `dressedOscillon` applied to `rgEnvelopeToField` reproduces the minimal-subtraction
renormalized truncated expansion `renormBareTrunc` whenever `0 < betaCoeff a₃ a₄`. -/
theorem dressedOscillon_eq_renormBareTrunc (Q a₃ a₄ ε : ℝ) (hβ : 0 < betaCoeff a₃ a₄)
    (S A : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    dressedOscillon a₃ a₄ (rgEnvelopeToField Q (betaCoeff a₃ a₄) ε A) p =
      renormBareTrunc Q a₃ a₄ ε S S A (charCoord Q p) p := by
  let β := betaCoeff a₃ a₄
  let E := Complex.exp (Complex.I * ((charCoord Q p).1 : ℂ))
  have hβ_ne : β ≠ 0 := hβ.ne'
  have hsqrt : Real.sqrt (2 / β) * Real.sqrt (β / 2) = 1 := by
    rw [← Real.sqrt_mul (by positivity),
      show (2 / β) * (β / 2) = 1 by field_simp [hβ_ne], Real.sqrt_one]
  have hnorm_exp : ‖E‖ = 1 := by simp [E]
  have hnorm_sq : ‖rgEnvelopeToField Q β ε A p‖ ^ 2 =
      (β / 2) * ε ^ 2 * Complex.normSq (A (charCoord Q p)) := by
    rw [rgEnvelopeToField_apply, norm_mul, norm_mul, hnorm_exp, mul_one, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs, mul_pow, Real.sq_sqrt (by positivity), Complex.sq_norm]
  have hE2 : Complex.exp (2 * Complex.I * ((charCoord Q p).1 : ℂ)) = E ^ 2 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hE3 : Complex.exp (3 * Complex.I * ((charCoord Q p).1 : ℂ)) = E ^ 3 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [dressedOscillon_apply, renormBareTrunc_minimal_subtraction, twoRe_def, twoRe_def]
  congr 2
  rw [hnorm_sq, rgEnvelopeToField_apply, hE2, hE3]
  have hsqrt_c : (Real.sqrt (2 / β) : ℂ) * (Real.sqrt (β / 2) : ℂ) = 1 := by exact_mod_cast hsqrt
  have hsq_b : (Real.sqrt (β / 2) : ℂ) ^ 2 = (β : ℂ) / 2 := by
    exact_mod_cast Real.sq_sqrt (by positivity)
  have hcub : (Real.sqrt (2 / β) : ℂ) ^ 3 * (Real.sqrt (β / 2) : ℂ) ^ 3 = 1 := by
    rw [← mul_pow, hsqrt_c, one_pow]
  have hβc : (β : ℂ) ≠ 0 := by exact_mod_cast hβ_ne
  push_cast
  calc
    (Real.sqrt (2 / β) : ℂ) * ((Real.sqrt (β / 2) : ℂ) * (ε : ℂ) * A (charCoord Q p) * E) -
        2 * (a₃ : ℂ) / (3 * (β : ℂ)) *
          ((Real.sqrt (β / 2) : ℂ) * (ε : ℂ) * A (charCoord Q p) * E) ^ 2 +
        2 * (a₃ : ℂ) / (β : ℂ) * ((β : ℂ) / 2 * (ε : ℂ) ^ 2 *
          ((Complex.normSq (A (charCoord Q p)) : ℝ) : ℂ)) +
        (alphaCoeff a₃ a₄ : ℂ) * (Real.sqrt (2 / β) : ℂ) ^ 3 *
          ((Real.sqrt (β / 2) : ℂ) * (ε : ℂ) * A (charCoord Q p) * E) ^ 3
      = ((Real.sqrt (2 / β) : ℂ) * (Real.sqrt (β / 2) : ℂ)) * (ε : ℂ) * A (charCoord Q p) * E -
          2 * (a₃ : ℂ) / (3 * (β : ℂ)) * (Real.sqrt (β / 2) : ℂ) ^ 2 * (ε : ℂ) ^ 2 *
            A (charCoord Q p) ^ 2 * E ^ 2 +
          (2 * (a₃ : ℂ) / (β : ℂ) * ((β : ℂ) / 2)) * (ε : ℂ) ^ 2 *
            ((Complex.normSq (A (charCoord Q p)) : ℝ) : ℂ) +
          (alphaCoeff a₃ a₄ : ℂ) *
            ((Real.sqrt (2 / β) : ℂ) ^ 3 * (Real.sqrt (β / 2) : ℂ) ^ 3) *
            (ε : ℂ) ^ 3 * A (charCoord Q p) ^ 3 * E ^ 3 := by ring
    _ = _ := by rw [hsqrt_c, hsq_b, hcub]; field_simp [hβc]; ring

private lemma kleinGordonOp_pieces_of_contDiffAt {Ψ : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hΨ : ContDiffAt ℝ 2 Ψ p) :
    let R_pde := kleinGordonOp Ψ p - 2 * Ψ p * ((‖Ψ p‖ ^ 2 : ℝ) : ℂ)
    let Δ₂ := minkowskiGradSq Ψ p + Ψ p ^ 2
    let Δ₀ := minkowskiNormGradSq Ψ p - ‖Ψ p‖ ^ 2
    kleinGordonOp (fun q ↦ Ψ q ^ 2) p =
        -3 * Ψ p ^ 2 + 4 * Ψ p ^ 2 * ((‖Ψ p‖ ^ 2 : ℝ) : ℂ) + 2 * Ψ p * R_pde + 2 * Δ₂ ∧
      kleinGordonOp (fun q ↦ ((‖Ψ q‖ ^ 2 : ℝ) : ℂ)) p =
        ((‖Ψ p‖ ^ 2 : ℝ) : ℂ) + 4 * ((‖Ψ p‖ ^ 4 : ℝ) : ℂ) +
          (starRingEnd ℂ (Ψ p) * R_pde + Ψ p * starRingEnd ℂ R_pde) + 2 * (Δ₀ : ℂ) ∧
      kleinGordonOp (fun q ↦ Ψ q ^ 3) p =
        -8 * Ψ p ^ 3 + 6 * Ψ p ^ 3 * ((‖Ψ p‖ ^ 2 : ℝ) : ℂ) + 3 * Ψ p ^ 2 * R_pde +
          6 * Ψ p * Δ₂ := by
  intro R_pde Δ₂ Δ₀
  obtain ⟨U, hpU, hU_open, hU_cd⟩ := exists_isOpen_contDiffOn_of_contDiffAt hΨ
  have hU_cd1 : ContDiffOn ℝ 1 Ψ U := hU_cd.of_le (by norm_num)
  have hΨ_conj_cd : ContDiffOn ℝ 2 (fun q ↦ starRingEnd ℂ (Ψ q)) U :=
    Complex.conjCLE.contDiff.comp_contDiffOn hU_cd
  have hwave_Ψ : waveOp Ψ p = -Ψ p + 2 * Ψ p * ((‖Ψ p‖ ^ 2 : ℝ) : ℂ) + R_pde := by
    simp only [R_pde, kleinGordonOp_def]; ring
  have hwave_conj : waveOp (fun q ↦ starRingEnd ℂ (Ψ q)) p =
      -starRingEnd ℂ (Ψ p) + 2 * starRingEnd ℂ (Ψ p) * ((‖Ψ p‖ ^ 2 : ℝ) : ℂ) +
        starRingEnd ℂ R_pde := by
    rw [waveOp_conj hU_open hU_cd hpU, hwave_Ψ]
    simp only [map_add, map_neg, map_mul, Complex.conj_ofReal, map_ofNat]
  have hsq_eq : (fun q ↦ Ψ q ^ 2) = fun q ↦ Ψ q * Ψ q := funext fun q ↦ sq (Ψ q)
  have hwave_sq : waveOp (fun q ↦ Ψ q ^ 2) p =
      -4 * Ψ p ^ 2 + 4 * Ψ p ^ 2 * ((‖Ψ p‖ ^ 2 : ℝ) : ℂ) + 2 * Ψ p * R_pde + 2 * Δ₂ := by
    rw [hsq_eq, waveOp_cmul hU_open hU_cd hU_cd hpU,
      show minkowskiBilinear Ψ Ψ p = -Ψ p ^ 2 + Δ₂ by
        simp only [Δ₂, minkowskiBilinear_def, minkowskiGradSq_def]; ring, hwave_Ψ]
    ring
  have hkg_sq : kleinGordonOp (fun q ↦ Ψ q ^ 2) p =
      -3 * Ψ p ^ 2 + 4 * Ψ p ^ 2 * ((‖Ψ p‖ ^ 2 : ℝ) : ℂ) + 2 * Ψ p * R_pde + 2 * Δ₂ := by
    rw [kleinGordonOp_def, hwave_sq]; ring
  have hkg_norm : kleinGordonOp (fun q ↦ ((‖Ψ q‖ ^ 2 : ℝ) : ℂ)) p =
      ((‖Ψ p‖ ^ 2 : ℝ) : ℂ) + 4 * ((‖Ψ p‖ ^ 4 : ℝ) : ℂ) +
        (starRingEnd ℂ (Ψ p) * R_pde + Ψ p * starRingEnd ℂ R_pde) + 2 * (Δ₀ : ℂ) := by
    rw [kleinGordonOp_def, show (fun q ↦ ((‖Ψ q‖ ^ 2 : ℝ) : ℂ)) =
          fun q ↦ Ψ q * starRingEnd ℂ (Ψ q)
        from funext fun q ↦ sq_norm_eq_mul_conj (Ψ q),
      waveOp_cmul hU_open hU_cd hΨ_conj_cd hpU]
    have hmb : minkowskiBilinear Ψ (fun q ↦ starRingEnd ℂ (Ψ q)) p =
        ((‖Ψ p‖ ^ 2 : ℝ) : ℂ) + (Δ₀ : ℂ) := by
      rw [minkowskiBilinear_def, partialFst_conj (hU_cd1.differentiableAt_fst hU_open le_rfl hpU),
        partialSnd_conj (hU_cd1.differentiableAt_snd hU_open le_rfl hpU)]
      simp only [Δ₀, minkowskiNormGradSq_def, ← sq_norm_eq_mul_conj]; push_cast; ring
    rw [hmb, hwave_Ψ, hwave_conj,
      show ((‖Ψ p‖ ^ 4 : ℝ) : ℂ) = ((‖Ψ p‖ ^ 2 : ℝ) : ℂ) ^ 2 by push_cast; ring,
      sq_norm_eq_mul_conj]
    ring
  have hkg_cube : kleinGordonOp (fun q ↦ Ψ q ^ 3) p =
      -8 * Ψ p ^ 3 + 6 * Ψ p ^ 3 * ((‖Ψ p‖ ^ 2 : ℝ) : ℂ) + 3 * Ψ p ^ 2 * R_pde +
        6 * Ψ p * Δ₂ := by
    rw [kleinGordonOp_def,
      show (fun q ↦ Ψ q ^ 3) = fun q ↦ Ψ q * Ψ q ^ 2 from funext fun q ↦ by ring,
      waveOp_cmul hU_open hU_cd (hU_cd.pow 2) hpU]
    have d1 := hU_cd1.differentiableAt_fst hU_open le_rfl hpU
    have d2 := hU_cd1.differentiableAt_snd hU_open le_rfl hpU
    have hf2 : partialFst (fun q ↦ Ψ q ^ 2) p = 2 * Ψ p * partialFst Ψ p := by
      rw [hsq_eq, partialFst_cmul d1 d1]; ring
    have hs2 : partialSnd (fun q ↦ Ψ q ^ 2) p = 2 * Ψ p * partialSnd Ψ p := by
      rw [hsq_eq, partialSnd_cmul d2 d2]; ring
    rw [show minkowskiBilinear Ψ (fun q ↦ Ψ q ^ 2) p = 2 * Ψ p * (-Ψ p ^ 2 + Δ₂) by
      rw [minkowskiBilinear_def, hf2, hs2]; simp only [Δ₂, minkowskiGradSq_def]; ring,
      hwave_Ψ, hwave_sq]
    ring
  exact ⟨hkg_sq, hkg_norm, hkg_cube⟩

/-- **Exact dressed-oscillon residual identity**: for `0 < betaCoeff a₃ a₄` and any `C^2`
complex field `Ψ` at `p`, all terms of degree `1`, `2`, and `3` in `(Ψ p, conj (Ψ p))` cancel
identically in `(∂^2 + 1) φ_R - a₃ φ_R^2 - a₄ φ_R^3`, leaving an explicit combination of the
universal `Q`-ball PDE residual `R_pde`, the Lorentzian gradient defects `Δ₂` and `Δ₀`, and
monomials of degree `≥ 4`. -/
theorem dressedOscillon_cubicQuad_residual_identity (a₃ a₄ : ℝ) (hβ : 0 < betaCoeff a₃ a₄)
    {Ψ : ℝ × ℝ → ℂ} {p : ℝ × ℝ} (hΨ : ContDiffAt ℝ 2 Ψ p) :
    let R_pde := kleinGordonOp Ψ p - 2 * Ψ p * ((‖Ψ p‖ ^ 2 : ℝ) : ℂ)
    let Δ₂ := minkowskiGradSq Ψ p + Ψ p ^ 2
    let Δ₀ := minkowskiNormGradSq Ψ p - ‖Ψ p‖ ^ 2
    let s := Real.sqrt (2 / betaCoeff a₃ a₄)
    let α := alphaCoeff a₃ a₄
    let β := betaCoeff a₃ a₄
    let u₁ := 2 * s * (Ψ p).re
    let u₂ := 2 * (-(2 * a₃ / (3 * β)) * (Ψ p ^ 2).re + (2 * a₃ / β) * ‖Ψ p‖ ^ 2)
    let u₃ := 2 * (α * s ^ 3) * (Ψ p ^ 3).re
    kleinGordonOp (dressedOscillon a₃ a₄ Ψ) p - a₃ * dressedOscillon a₃ a₄ Ψ p ^ 2 -
        a₄ * dressedOscillon a₃ a₄ Ψ p ^ 3 =
      2 * (((s : ℂ) - ((4 * a₃ / (3 * β) : ℝ) : ℂ) * Ψ p +
          ((4 * a₃ / β : ℝ) : ℂ) * starRingEnd ℂ (Ψ p) +
          ((3 * α * s ^ 3 : ℝ) : ℂ) * Ψ p ^ 2) * R_pde).re +
        2 * ((-((4 * a₃ / (3 * β) : ℝ) : ℂ) + ((6 * α * s ^ 3 : ℝ) : ℂ) * Ψ p) * Δ₂).re +
        (8 * a₃ / β) * Δ₀ - (16 * a₃ / (3 * β)) * ‖Ψ p‖ ^ 2 * (Ψ p ^ 2).re +
        (16 * a₃ / β) * ‖Ψ p‖ ^ 4 + (12 * α * s ^ 3) * ‖Ψ p‖ ^ 2 * (Ψ p ^ 3).re -
        a₃ * (u₂ ^ 2 + 2 * u₁ * u₃ + 2 * u₂ * u₃ + u₃ ^ 2) -
        a₄ * (3 * u₁ ^ 2 * (u₂ + u₃) + 3 * u₁ * (u₂ + u₃) ^ 2 + (u₂ + u₃) ^ 3) := by
  intro R_pde Δ₂ Δ₀ s α β u₁ u₂ u₃
  have hβ_ne : β ≠ 0 := hβ.ne'
  obtain ⟨U, hpU, hU_open, hU_cd⟩ := exists_isOpen_contDiffOn_of_contDiffAt hΨ
  have hnorm_cd : ContDiffOn ℝ 2 (fun q ↦ ((‖Ψ q‖ ^ 2 : ℝ) : ℂ)) U := fun q hq ↦
    (Complex.ofRealCLM.contDiff.contDiffAt.comp q
      (contDiffAt_sq_norm (hU_cd.contDiffAt (hU_open.mem_nhds hq)))).contDiffWithinAt
  have h1_cd : ContDiffOn ℝ 2 (fun q ↦ (s : ℂ) * Ψ q) U := contDiffOn_const.mul hU_cd
  have h2_cd := contDiffOn_const (c := ((2 * a₃ / (3 * β) : ℝ) : ℂ)) |>.mul (hU_cd.pow 2)
  have h0_cd := contDiffOn_const (c := ((2 * a₃ / β : ℝ) : ℂ)) |>.mul hnorm_cd
  have h3_cd := contDiffOn_const (c := ((α * s ^ 3 : ℝ) : ℂ)) |>.mul (hU_cd.pow 3)
  let φ_c : ℝ × ℝ → ℂ := fun q ↦ (s : ℂ) * Ψ q - ((2 * a₃ / (3 * β) : ℝ) : ℂ) * Ψ q ^ 2 +
    ((2 * a₃ / β : ℝ) : ℂ) * ((‖Ψ q‖ ^ 2 : ℝ) : ℂ) + ((α * s ^ 3 : ℝ) : ℂ) * Ψ q ^ 3
  have hφ_cd : ContDiffOn ℝ 2 φ_c U := ((h1_cd.sub h2_cd).add h0_cd).add h3_cd
  obtain ⟨hk2, hkn, hk3⟩ := kleinGordonOp_pieces_of_contDiffAt hΨ
  have hk1 : kleinGordonOp Ψ p = 2 * Ψ p * ((‖Ψ p‖ ^ 2 : ℝ) : ℂ) + R_pde := by
    simp only [R_pde]; ring
  have hkg_φ : kleinGordonOp φ_c p =
      (s : ℂ) * (2 * Ψ p * ((‖Ψ p‖ ^ 2 : ℝ) : ℂ) + R_pde) -
        ((2 * a₃ / (3 * β) : ℝ) : ℂ) *
          (-3 * Ψ p ^ 2 + 4 * Ψ p ^ 2 * ((‖Ψ p‖ ^ 2 : ℝ) : ℂ) + 2 * Ψ p * R_pde + 2 * Δ₂) +
        ((2 * a₃ / β : ℝ) : ℂ) *
          (((‖Ψ p‖ ^ 2 : ℝ) : ℂ) + 4 * ((‖Ψ p‖ ^ 4 : ℝ) : ℂ) +
            (starRingEnd ℂ (Ψ p) * R_pde + Ψ p * starRingEnd ℂ R_pde) + 2 * (Δ₀ : ℂ)) +
        ((α * s ^ 3 : ℝ) : ℂ) *
          (-8 * Ψ p ^ 3 + 6 * Ψ p ^ 3 * ((‖Ψ p‖ ^ 2 : ℝ) : ℂ) + 3 * Ψ p ^ 2 * R_pde +
            6 * Ψ p * Δ₂) := by
    rw [show φ_c = fun q ↦ ((s : ℂ) * Ψ q - ((2 * a₃ / (3 * β) : ℝ) : ℂ) * Ψ q ^ 2 +
        ((2 * a₃ / β : ℝ) : ℂ) * ((‖Ψ q‖ ^ 2 : ℝ) : ℂ)) +
        ((α * s ^ 3 : ℝ) : ℂ) * Ψ q ^ 3 from rfl,
      kleinGordonOp_add hU_open ((h1_cd.sub h2_cd).add h0_cd) h3_cd hpU,
      kleinGordonOp_add hU_open (h1_cd.sub h2_cd) h0_cd hpU,
      kleinGordonOp_sub hU_open h1_cd h2_cd hpU,
      kleinGordonOp_const_mul hU_open _ hU_cd hpU,
      kleinGordonOp_const_mul hU_open _ (hU_cd.pow 2) hpU,
      kleinGordonOp_const_mul hU_open _ hnorm_cd hpU,
      kleinGordonOp_const_mul hU_open _ (hU_cd.pow 3) hpU, hk1, hk2, hkn, hk3]
  have hkg_dressed :
      kleinGordonOp (dressedOscillon a₃ a₄ Ψ) p = 2 * (kleinGordonOp φ_c p).re := by
    rw [show dressedOscillon a₃ a₄ Ψ = twoRe φ_c from funext fun q ↦ by
      simp only [dressedOscillon_apply, φ_c, α, β, s], kleinGordonOp_twoRe hU_open hφ_cd hpU]
  have hdressed_split : dressedOscillon a₃ a₄ Ψ p = u₁ + u₂ + u₃ := by
    simp only [dressedOscillon_apply, twoRe_def, u₁, u₂, u₃, s, α, β, Complex.add_re,
      Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re]
    ring
  have hs2 : s ^ 2 = 2 / β := Real.sq_sqrt (by positivity)
  have hre2 : (Ψ p ^ 2).re = (Ψ p).re ^ 2 - (Ψ p).im ^ 2 := by rw [sq, Complex.mul_re]; ring
  have hre3 : (Ψ p ^ 3).re = (Ψ p).re ^ 3 - 3 * (Ψ p).re * (Ψ p).im ^ 2 := by
    rw [pow_succ, Complex.mul_re, sq, Complex.mul_re, Complex.mul_im]; ring
  have hnorm_re : ‖Ψ p‖ ^ 2 = (Ψ p).re ^ 2 + (Ψ p).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  have hdeg2 : 2 * (((2 * a₃ / (3 * β) : ℝ) : ℂ) * (3 * Ψ p ^ 2) +
      ((2 * a₃ / β : ℝ) : ℂ) * ((‖Ψ p‖ ^ 2 : ℝ) : ℂ)).re = a₃ * u₁ ^ 2 := by
    have hu1_sq : u₁ ^ 2 = (4 / β) * (2 * (Ψ p).re ^ 2) := by
      rw [show u₁ ^ 2 = 4 * s ^ 2 * (Ψ p).re ^ 2 by simp only [u₁]; ring, hs2]; ring
    rw [show ((2 * a₃ / (3 * β) : ℝ) : ℂ) * (3 * Ψ p ^ 2) +
        ((2 * a₃ / β : ℝ) : ℂ) * ((‖Ψ p‖ ^ 2 : ℝ) : ℂ) =
        ((2 * a₃ / β : ℝ) : ℂ) * Ψ p ^ 2 + ((2 * a₃ / β * ‖Ψ p‖ ^ 2 : ℝ) : ℂ) by
      push_cast; ring]
    rw [Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re, hre2, hnorm_re, hu1_sq]
    field_simp [hβ_ne]; ring
  have hdeg3 : 2 * ((s : ℂ) * (2 * Ψ p * ((‖Ψ p‖ ^ 2 : ℝ) : ℂ)) +
      ((α * s ^ 3 : ℝ) : ℂ) * (-8 * Ψ p ^ 3)).re = 2 * a₃ * u₁ * u₂ + a₄ * u₁ ^ 3 := by
    have hα_rel : -8 * α = -(2 * a₃ ^ 2 / 3) + a₄ := by simp only [α, alphaCoeff_def]; ring
    have hβ_rel : β = 10 * a₃ ^ 2 / 3 + 3 * a₄ := betaCoeff_def a₃ a₄
    have hlhs3 : 2 * ((s : ℂ) * (2 * Ψ p * ((‖Ψ p‖ ^ 2 : ℝ) : ℂ)) +
        ((α * s ^ 3 : ℝ) : ℂ) * (-8 * Ψ p ^ 3)).re =
        4 * s * (Ψ p).re * ((Ψ p).re ^ 2 + (Ψ p).im ^ 2) +
          2 * s ^ 3 * (-8 * α) * ((Ψ p).re ^ 3 - 3 * (Ψ p).re * (Ψ p).im ^ 2) := by
      rw [show (s : ℂ) * (2 * Ψ p * ((‖Ψ p‖ ^ 2 : ℝ) : ℂ)) +
          ((α * s ^ 3 : ℝ) : ℂ) * (-8 * Ψ p ^ 3) =
          ((2 * s * ‖Ψ p‖ ^ 2 : ℝ) : ℂ) * Ψ p + ((-8 * α * s ^ 3 : ℝ) : ℂ) * Ψ p ^ 3 by
        push_cast; ring]
      rw [Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, hre3, hnorm_re]; ring
    have hrhs3 : 2 * a₃ * u₁ * u₂ + a₄ * u₁ ^ 3 =
        8 * a₃ ^ 2 * s * (2 / β) * (Ψ p).re *
            (-(1 / 3) * ((Ψ p).re ^ 2 - (Ψ p).im ^ 2) + ((Ψ p).re ^ 2 + (Ψ p).im ^ 2)) +
          8 * a₄ * s ^ 3 * (Ψ p).re ^ 3 := by
      simp only [u₁, u₂]; rw [hre2, hnorm_re]; ring
    have hs3 : s ^ 3 = s * (2 / β) := by rw [show s ^ 3 = s * s ^ 2 by ring, hs2]
    have hβ_clear : 4 * s = 2 * s * (2 / β) * β := by field_simp [hβ_ne]; ring
    rw [hlhs3, hrhs3, hα_rel, hs3, hβ_clear, hβ_rel]; field_simp [hβ_ne]; ring
  let D₂ := ((2 * a₃ / (3 * β) : ℝ) : ℂ) * (3 * Ψ p ^ 2) +
    ((2 * a₃ / β : ℝ) : ℂ) * ((‖Ψ p‖ ^ 2 : ℝ) : ℂ)
  let D₃ := (s : ℂ) * (2 * Ψ p * ((‖Ψ p‖ ^ 2 : ℝ) : ℂ)) +
    ((α * s ^ 3 : ℝ) : ℂ) * (-8 * Ψ p ^ 3)
  let E_pde := ((s : ℂ) - ((4 * a₃ / (3 * β) : ℝ) : ℂ) * Ψ p +
    ((4 * a₃ / β : ℝ) : ℂ) * starRingEnd ℂ (Ψ p) + ((3 * α * s ^ 3 : ℝ) : ℂ) * Ψ p ^ 2) * R_pde
  let E_Δ₂ := (-((4 * a₃ / (3 * β) : ℝ) : ℂ) + ((6 * α * s ^ 3 : ℝ) : ℂ) * Ψ p) * Δ₂
  let E_deg4 : ℂ := ((4 * a₃ / β : ℝ) : ℂ) * (Δ₀ : ℂ) -
    ((8 * a₃ / (3 * β) : ℝ) : ℂ) * ((‖Ψ p‖ ^ 2 : ℝ) : ℂ) * Ψ p ^ 2 +
    ((8 * a₃ / β : ℝ) : ℂ) * ((‖Ψ p‖ ^ 4 : ℝ) : ℂ) +
    ((6 * α * s ^ 3 : ℝ) : ℂ) * ((‖Ψ p‖ ^ 2 : ℝ) : ℂ) * Ψ p ^ 3
  have hsplit_c : kleinGordonOp φ_c p = (D₂ + D₃ + E_pde + E_Δ₂ + E_deg4) +
      ((2 * a₃ / β : ℝ) : ℂ) * (Ψ p * starRingEnd ℂ R_pde - starRingEnd ℂ (Ψ p) * R_pde) := by
    rw [hkg_φ]; simp only [D₂, D₃, E_pde, E_Δ₂, E_deg4]; push_cast; ring
  have hconj_zero : (((2 * a₃ / β : ℝ) : ℂ) *
      (Ψ p * starRingEnd ℂ R_pde - starRingEnd ℂ (Ψ p) * R_pde)).re = 0 := by
    have hc : (Ψ p * starRingEnd ℂ R_pde).re = (starRingEnd ℂ (Ψ p) * R_pde).re := by
      calc (Ψ p * starRingEnd ℂ R_pde).re = (starRingEnd ℂ (Ψ p * starRingEnd ℂ R_pde)).re := by
            rw [Complex.conj_re]
        _ = (starRingEnd ℂ (Ψ p) * R_pde).re := by simp
    simp only [Complex.re_ofReal_mul, Complex.sub_re, hc, sub_self, mul_zero]
  have hE_deg4_re : 2 * E_deg4.re =
      (8 * a₃ / β) * Δ₀ - (16 * a₃ / (3 * β)) * ‖Ψ p‖ ^ 2 * (Ψ p ^ 2).re +
        (16 * a₃ / β) * ‖Ψ p‖ ^ 4 + (12 * α * s ^ 3) * ‖Ψ p‖ ^ 2 * (Ψ p ^ 3).re := by
    rw [show E_deg4 = ((4 * a₃ / β * Δ₀ + 8 * a₃ / β * ‖Ψ p‖ ^ 4 : ℝ) : ℂ) -
        ((8 * a₃ / (3 * β) * ‖Ψ p‖ ^ 2 : ℝ) : ℂ) * Ψ p ^ 2 +
        ((6 * α * s ^ 3 * ‖Ψ p‖ ^ 2 : ℝ) : ℂ) * Ψ p ^ 3 by
      simp only [E_deg4]; push_cast; ring]
    simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul]; ring
  have hre_total : 2 * (kleinGordonOp φ_c p).re =
      2 * D₂.re + 2 * D₃.re + 2 * E_pde.re + 2 * E_Δ₂.re + 2 * E_deg4.re := by
    rw [hsplit_c, Complex.add_re, hconj_zero, add_zero]; simp only [Complex.add_re]; ring
  have hpoly : a₃ * (u₁ + u₂ + u₃) ^ 2 + a₄ * (u₁ + u₂ + u₃) ^ 3 =
      a₃ * u₁ ^ 2 + (2 * a₃ * u₁ * u₂ + a₄ * u₁ ^ 3) +
        a₃ * (u₂ ^ 2 + 2 * u₁ * u₃ + 2 * u₂ * u₃ + u₃ ^ 2) +
        a₄ * (3 * u₁ ^ 2 * (u₂ + u₃) + 3 * u₁ * (u₂ + u₃) ^ 2 + (u₂ + u₃) ^ 3) := by ring
  rw [hkg_dressed, hdressed_split, hre_total, hdeg2, hdeg3, hE_deg4_re]; linarith [hpoly]

private lemma dressedOscillon_isBigO_eps (a₃ a₄ : ℝ) (p : ℝ × ℝ) (Ψ : ℝ → ℝ × ℝ → ℂ)
    (hΨ_amp : (fun ε ↦ Ψ ε p) =O[𝓝 (0 : ℝ)] fun ε ↦ ε) :
    (fun ε ↦ dressedOscillon a₃ a₄ (Ψ ε) p) =O[𝓝 (0 : ℝ)] fun ε ↦ ε := by
  let s := Real.sqrt (2 / betaCoeff a₃ a₄)
  let α := alphaCoeff a₃ a₄
  let β := betaCoeff a₃ a₄
  rw [show (fun ε ↦ dressedOscillon a₃ a₄ (Ψ ε) p) = fun ε ↦ 2 * s * (Ψ ε p).re +
      2 * (-(2 * a₃ / (3 * β)) * (Ψ ε p ^ 2).re + (2 * a₃ / β) * ‖Ψ ε p‖ ^ 2) +
      2 * (α * s ^ 3) * (Ψ ε p ^ 3).re from funext fun ε ↦ by
    simp only [dressedOscillon_apply, twoRe_def, Complex.add_re, Complex.sub_re,
      Complex.re_ofReal_mul, Complex.ofReal_re]; ring]
  have hu1 := (isBigO_re hΨ_amp).const_mul_left (2 * s)
  have hu2 := ((((isBigO_re (isBigO_pow_of_isBigO hΨ_amp)).const_mul_left
      (-(2 * a₃ / (3 * β)))).add ((isBigO_sq_norm_of_isBigO hΨ_amp).const_mul_left
      (2 * a₃ / β))).const_mul_left 2).trans (isBigO_pow_ge (show 1 ≤ 2 by norm_num))
  have hu3 := ((isBigO_re (isBigO_pow_of_isBigO hΨ_amp)).const_mul_left
    (2 * (α * s ^ 3))).trans (isBigO_pow_ge (show 1 ≤ 3 by norm_num))
  simp only [pow_one] at hu2 hu3
  exact (hu1.add hu2).add hu3

/-- **Main asymptotic oscillon theorem**: for `0 < betaCoeff a₃ a₄`, if a `C^2` family `Ψ ε`
satisfies `Ψ ε p = O(ε)` and solves the universal `Q`-ball PDE and Lorentzian gradient relations
at `p` up to `O(ε ^ 4)`, then `dressedOscillon a₃ a₄ (Ψ ε)` solves the scalar nonlinear wave
equation `∂^2 φ + φ - a₃ φ^2 - a₄ φ^3 = O(ε ^ 4)` as `ε → 0`. -/
theorem dressedOscillon_pde_residual_isBigO (a₃ a₄ : ℝ) (hβ : 0 < betaCoeff a₃ a₄) (p : ℝ × ℝ)
    (Ψ : ℝ → ℝ × ℝ → ℂ)
    (hΨ_cd : ∀ᶠ ε in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 (Ψ ε) p)
    (hΨ_amp : (fun ε ↦ Ψ ε p) =O[𝓝 (0 : ℝ)] fun ε ↦ ε)
    (hΨ_pde :
      (fun ε ↦ kleinGordonOp (Ψ ε) p - 2 * Ψ ε p * ((‖Ψ ε p‖ ^ 2 : ℝ) : ℂ)) =O[𝓝 (0 : ℝ)]
        fun ε ↦ ε ^ 4)
    (hΨ_grad :
      (fun ε ↦ minkowskiGradSq (Ψ ε) p + Ψ ε p ^ 2) =O[𝓝 (0 : ℝ)] fun ε ↦ ε ^ 4)
    (hΨ_norm :
      (fun ε ↦ minkowskiNormGradSq (Ψ ε) p - ‖Ψ ε p‖ ^ 2) =O[𝓝 (0 : ℝ)] fun ε ↦ ε ^ 4) :
    (fun ε ↦ waveOp (dressedOscillon a₃ a₄ (Ψ ε)) p +
      cubicQuadPotentialDeriv a₃ a₄ (dressedOscillon a₃ a₄ (Ψ ε) p)) =O[𝓝 (0 : ℝ)]
      fun ε ↦ ε ^ 4 := by
  let s := Real.sqrt (2 / betaCoeff a₃ a₄)
  let α := alphaCoeff a₃ a₄
  let β := betaCoeff a₃ a₄
  let u₁ : ℝ → ℝ := fun ε ↦ 2 * s * (Ψ ε p).re
  let u₂ : ℝ → ℝ :=
    fun ε ↦ 2 * (-(2 * a₃ / (3 * β)) * (Ψ ε p ^ 2).re + (2 * a₃ / β) * ‖Ψ ε p‖ ^ 2)
  let u₃ : ℝ → ℝ := fun ε ↦ 2 * (α * s ^ 3) * (Ψ ε p ^ 3).re
  have hΨ1 := hΨ_amp.trans isBigO_eps_to_one
  have hΨ2 := isBigO_pow_of_isBigO (k := 2) hΨ_amp
  have hΨ3 := isBigO_pow_of_isBigO (k := 3) hΨ_amp
  have hΨ2_1 : (fun ε ↦ Ψ ε p ^ 2) =O[𝓝 (0 : ℝ)] fun _ : ℝ ↦ (1 : ℝ) := by
    simpa using hΨ1.pow 2
  have hn2 := isBigO_sq_norm_of_isBigO hΨ_amp
  have hn4 : (fun ε ↦ ‖Ψ ε p‖ ^ 4) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ 4 := by
    simpa using (hΨ_amp.norm_left).pow 4
  have hu1 : u₁ =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε := (isBigO_re hΨ_amp).const_mul_left (2 * s)
  have hu2 : u₂ =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ 2 :=
    (((isBigO_re hΨ2).const_mul_left (-(2 * a₃ / (3 * β)))).add
      (hn2.const_mul_left (2 * a₃ / β))).const_mul_left 2
  have hu3 : u₃ =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ 3 :=
    (isBigO_re hΨ3).const_mul_left (2 * (α * s ^ 3))
  have hpde_coeff : (fun ε ↦ (s : ℂ) - ((4 * a₃ / (3 * β) : ℝ) : ℂ) * Ψ ε p +
      ((4 * a₃ / β : ℝ) : ℂ) * starRingEnd ℂ (Ψ ε p) +
      ((3 * α * s ^ 3 : ℝ) : ℂ) * Ψ ε p ^ 2) =O[𝓝 (0 : ℝ)] fun _ ↦ (1 : ℝ) :=
    (((isBigO_const_one (s : ℂ)).sub (hΨ1.const_mul_left _)).add
      ((isBigO_conj hΨ1).const_mul_left _)).add (hΨ2_1.const_mul_left _)
  have hpde_term :
      (fun ε ↦ 2 * (((s : ℂ) - ((4 * a₃ / (3 * β) : ℝ) : ℂ) * Ψ ε p +
        ((4 * a₃ / β : ℝ) : ℂ) * starRingEnd ℂ (Ψ ε p) +
        ((3 * α * s ^ 3 : ℝ) : ℂ) * Ψ ε p ^ 2) *
          (kleinGordonOp (Ψ ε) p - 2 * Ψ ε p * ((‖Ψ ε p‖ ^ 2 : ℝ) : ℂ))).re) =O[𝓝 (0 : ℝ)]
        fun ε ↦ ε ^ 4 :=
    (isBigO_re ((hpde_coeff.mul hΨ_pde).congr
      (fun ε ↦ by ring) (fun ε ↦ by ring))).const_mul_left 2
  have hgrad_coeff : (fun ε ↦ -((4 * a₃ / (3 * β) : ℝ) : ℂ) +
      ((6 * α * s ^ 3 : ℝ) : ℂ) * Ψ ε p) =O[𝓝 (0 : ℝ)] fun _ ↦ (1 : ℝ) :=
    (isBigO_const_one _).add (hΨ1.const_mul_left _)
  have hgrad_term :
      (fun ε ↦ 2 * ((-((4 * a₃ / (3 * β) : ℝ) : ℂ) +
        ((6 * α * s ^ 3 : ℝ) : ℂ) * Ψ ε p) *
          (minkowskiGradSq (Ψ ε) p + Ψ ε p ^ 2)).re) =O[𝓝 (0 : ℝ)] fun ε ↦ ε ^ 4 :=
    (isBigO_re ((hgrad_coeff.mul hΨ_grad).congr
      (fun ε ↦ by ring) (fun ε ↦ by ring))).const_mul_left 2
  have hnorm_term := hΨ_norm.const_mul_left (8 * a₃ / β)
  have hm1 : (fun ε ↦ (16 * a₃ / (3 * β)) * ‖Ψ ε p‖ ^ 2 * (Ψ ε p ^ 2).re) =O[𝓝 (0 : ℝ)]
      fun ε ↦ ε ^ 4 :=
    (((hn2.const_mul_left (16 * a₃ / (3 * β))).mul (isBigO_re hΨ2)).congr_right
      fun ε ↦ by ring).congr_left fun ε ↦ by ring
  have hm2 := hn4.const_mul_left (16 * a₃ / β)
  have hm3 : (fun ε ↦ (12 * α * s ^ 3) * ‖Ψ ε p‖ ^ 2 * (Ψ ε p ^ 3).re) =O[𝓝 (0 : ℝ)]
      fun ε ↦ ε ^ 4 :=
    ((((hn2.const_mul_left (12 * α * s ^ 3)).mul (isBigO_re hΨ3)).congr_right
      fun ε ↦ by ring).congr_left fun ε ↦ by ring).trans (isBigO_pow_ge (show 4 ≤ 5 by norm_num))
  have ha3_rem : (fun ε ↦ a₃ * (u₂ ε ^ 2 + 2 * u₁ ε * u₃ ε + 2 * u₂ ε * u₃ ε + u₃ ε ^ 2))
      =O[𝓝 (0 : ℝ)] fun ε ↦ ε ^ 4 := by
    have h22 : (fun ε ↦ u₂ ε ^ 2) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ 4 :=
      (hu2.pow 2).congr_right fun ε ↦ by ring
    have h13 : (fun ε ↦ 2 * u₁ ε * u₃ ε) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ 4 :=
      (((hu1.const_mul_left 2).mul hu3).congr_left fun ε ↦ by ring).congr_right fun ε ↦ by ring
    have h23 : (fun ε ↦ 2 * u₂ ε * u₃ ε) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ 4 :=
      ((((hu2.const_mul_left 2).mul hu3).congr_left fun ε ↦ by ring).congr_right
        fun ε ↦ by ring).trans (isBigO_pow_ge (show 4 ≤ 5 by norm_num))
    have h33 : (fun ε ↦ u₃ ε ^ 2) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ 4 :=
      ((hu3.pow 2).congr_right fun ε ↦ by ring).trans (isBigO_pow_ge (show 4 ≤ 6 by norm_num))
    exact (((h22.add h13).add h23).add h33).const_mul_left a₃
  have ha4_rem :
      (fun ε ↦ a₄ * (3 * u₁ ε ^ 2 * (u₂ ε + u₃ ε) + 3 * u₁ ε * (u₂ ε + u₃ ε) ^ 2 +
        (u₂ ε + u₃ ε) ^ 3)) =O[𝓝 (0 : ℝ)] fun ε ↦ ε ^ 4 := by
    have hu23 : (fun ε ↦ u₂ ε + u₃ ε) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ 2 :=
      hu2.add (hu3.trans (isBigO_pow_ge (show 2 ≤ 3 by norm_num)))
    have ha : (fun ε ↦ 3 * u₁ ε ^ 2 * (u₂ ε + u₃ ε)) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ 4 :=
      ((((hu1.pow 2).const_mul_left 3).mul hu23).congr_left fun ε ↦ by ring).congr_right
        fun ε ↦ by ring
    have hb : (fun ε ↦ 3 * u₁ ε * (u₂ ε + u₃ ε) ^ 2) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ 4 :=
      ((((hu1.const_mul_left 3).mul (hu23.pow 2)).congr_left fun ε ↦ by ring).congr_right
        fun ε ↦ by ring).trans (isBigO_pow_ge (show 4 ≤ 5 by norm_num))
    have hc : (fun ε ↦ (u₂ ε + u₃ ε) ^ 3) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ 4 :=
      ((hu23.pow 3).congr_right fun ε ↦ by ring).trans (isBigO_pow_ge (show 4 ≤ 6 by norm_num))
    exact ((ha.add hb).add hc).const_mul_left a₄
  have htot :=
    ((((((hpde_term.add hgrad_term).add hnorm_term).sub hm1).add hm2).add hm3).sub ha3_rem).sub
      ha4_rem
  refine htot.congr' ?_ EventuallyEq.rfl
  filter_upwards [hΨ_cd] with ε hε
  have hid := dressedOscillon_cubicQuad_residual_identity a₃ a₄ hβ hε
  dsimp only at hid
  dsimp only [s, α, β, u₁, u₂, u₃]
  simp_rw [kleinGordonOp_def] at hid ⊢
  rw [cubicQuadPotentialDeriv_def]
  linarith

/-- **Main asymptotic oscillon theorem for general `C^5` potentials**: under the same `O(ε ^ 4)`
universal `Q`-ball PDE and Lorentzian gradient hypotheses as
`dressedOscillon_pde_residual_isBigO`, `dressedOscillon a₃ a₄ (Ψ ε)` solves
`∂^2 φ + V'(φ) = O(ε ^ 4)` for any `C^5` potential `V` with `V'(0) = 0`, `V''(0) = 1`,
`V'''(0) = -2 * a₃`, `V''''(0) = -6 * a₄`. -/
theorem dressedOscillon_general_potential_residual_isBigO (a₃ a₄ : ℝ) (hβ : 0 < betaCoeff a₃ a₄)
    (p : ℝ × ℝ) (Ψ : ℝ → ℝ × ℝ → ℂ)
    (hΨ_cd : ∀ᶠ ε in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 (Ψ ε) p)
    (hΨ_amp : (fun ε ↦ Ψ ε p) =O[𝓝 (0 : ℝ)] fun ε ↦ ε)
    (hΨ_pde :
      (fun ε ↦ kleinGordonOp (Ψ ε) p - 2 * Ψ ε p * ((‖Ψ ε p‖ ^ 2 : ℝ) : ℂ)) =O[𝓝 (0 : ℝ)]
        fun ε ↦ ε ^ 4)
    (hΨ_grad :
      (fun ε ↦ minkowskiGradSq (Ψ ε) p + Ψ ε p ^ 2) =O[𝓝 (0 : ℝ)] fun ε ↦ ε ^ 4)
    (hΨ_norm :
      (fun ε ↦ minkowskiNormGradSq (Ψ ε) p - ‖Ψ ε p‖ ^ 2) =O[𝓝 (0 : ℝ)] fun ε ↦ ε ^ 4)
    {V : ℝ → ℝ} (hV : ContDiffAt ℝ 5 V 0) (hV1 : deriv V 0 = 0)
    (hV2 : iteratedDeriv 2 V 0 = 1) (hV3 : iteratedDeriv 3 V 0 = -2 * a₃)
    (hV4 : iteratedDeriv 4 V 0 = -6 * a₄) :
    (fun ε ↦ waveOp (dressedOscillon a₃ a₄ (Ψ ε)) p +
      deriv V (dressedOscillon a₃ a₄ (Ψ ε) p)) =O[𝓝 (0 : ℝ)] fun ε ↦ ε ^ 4 := by
  have hmain := dressedOscillon_pde_residual_isBigO a₃ a₄ hβ p Ψ hΨ_cd hΨ_amp hΨ_pde hΨ_grad
    hΨ_norm
  have htay := deriv_sub_cubicQuadPotentialDeriv_isBigO hV hV1 hV2 hV3 hV4
  have hu_bigO := dressedOscillon_isBigO_eps a₃ a₄ p Ψ hΨ_amp
  have hu_zero : Tendsto (fun ε ↦ dressedOscillon a₃ a₄ (Ψ ε) p) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa using hu_bigO.trans_tendsto tendsto_id
  have hcomp : (fun ε ↦ deriv V (dressedOscillon a₃ a₄ (Ψ ε) p) -
      cubicQuadPotentialDeriv a₃ a₄ (dressedOscillon a₃ a₄ (Ψ ε) p)) =O[𝓝 (0 : ℝ)]
      fun ε ↦ ε ^ 4 :=
    (htay.comp_tendsto hu_zero).trans (isBigO_pow_of_isBigO hu_bigO)
  refine (hmain.add hcomp).congr_left fun ε ↦ ?_
  ring

end DressedOscillon

/-! ### 2. Exotic `φ⁶` Degeneracy at `a₃ = a₄ = 0` -/

section ExoticPhi6Degeneracy

/-- At `a₃ = 0`, the second-order perturbative correction `phiTwo` vanishes identically. -/
theorem phiTwo_zero_coeff (Q : ℝ) (A₀ : ℂ) : phiTwo Q 0 A₀ = 0 := by
  ext p; simp [phiTwo_apply, twoRe_def]

/-- Pointwise vanishing of `phiTwo` at `a₃ = 0`. -/
theorem phiTwo_zero_coeff_apply (Q : ℝ) (A₀ : ℂ) (p : ℝ × ℝ) : phiTwo Q 0 A₀ p = 0 := by
  simp [phiTwo_apply, twoRe_def]

/-- At `a₃ = 0` and `a₄ = 0`, the third-order perturbative correction `phiThree` vanishes
identically for any secular function `S`. -/
theorem phiThree_zero_coeff (Q : ℝ) (S : ℝ × ℝ → ℂ) (A₀ : ℂ) : phiThree Q 0 0 S A₀ = 0 := by
  ext p; simp [phiThree_apply, twoRe_def, alpha_beta_zero.1, alpha_beta_zero.2]

/-- Pointwise vanishing of `phiThree` at `a₃ = 0` and `a₄ = 0`. -/
theorem phiThree_zero_coeff_apply (Q : ℝ) (S : ℝ × ℝ → ℂ) (A₀ : ℂ) (p : ℝ × ℝ) :
    phiThree Q 0 0 S A₀ p = 0 := by
  simp [phiThree_apply, twoRe_def, alpha_beta_zero.1, alpha_beta_zero.2]

/-- Exact derivative of the exotic `φ⁶` potential `V(φ) = φ ^ 2 / 2 - a₆ * φ ^ 6 / 6`. -/
theorem hasDerivAt_exoticPhi6Potential (a₆ φ : ℝ) :
    HasDerivAt (exoticPhi6Potential a₆) (φ - a₆ * φ ^ 5) φ := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) φ φ := by
    simpa using (hasDerivAt_pow 2 φ).div_const 2
  have h2 : HasDerivAt (fun x : ℝ ↦ a₆ * x ^ 6 / 6) (a₆ * φ ^ 5) φ := by
    convert ((hasDerivAt_pow 6 φ).const_mul a₆).div_const 6 using 1; ring
  rw [show exoticPhi6Potential a₆ = fun x : ℝ ↦ x ^ 2 / 2 - a₆ * x ^ 6 / 6 from
    funext (exoticPhi6Potential_def a₆)]
  exact h1.sub h2

/-- Pointwise derivative of `exoticPhi6Potential a₆`. -/
@[simp]
theorem deriv_exoticPhi6Potential (a₆ φ : ℝ) :
    deriv (exoticPhi6Potential a₆) φ = φ - a₆ * φ ^ 5 :=
  (hasDerivAt_exoticPhi6Potential a₆ φ).deriv

/-- When `a₃ = a₄ = 0`, the second- and third-order Klein–Gordon equations in the perturbative
hierarchy become homogeneous (both right-hand sides vanish identically). -/
theorem perturbative_exoticPhi6_hierarchy_vanishes (Q : ℝ) (S : ℝ × ℝ → ℂ) (A₀ : ℂ) (p : ℝ × ℝ) :
    kleinGordonOp (phiOne Q A₀) p = 0 ∧ kleinGordonOp (phiTwo Q 0 A₀) p = 0 ∧
      kleinGordonOp (phiThree Q 0 0 S A₀) p = 0 ∧
      2 * (0 : ℝ) * phiOne Q A₀ p * phiTwo Q 0 A₀ p + (0 : ℝ) * phiOne Q A₀ p ^ 3 = 0 := by
  refine ⟨kleinGordonOp_phiOne Q A₀ p, ?_, ?_, by ring⟩
  · rw [phiTwo_zero_coeff]; exact kleinGordonOp_zero p
  · rw [phiThree_zero_coeff]; exact kleinGordonOp_zero p

/-- Exact order-5 residual for `exoticPhi6Potential a₆`: for any `C^2` solutions `φ₁, φ₂, φ₃`
of the homogeneous `a₃ = a₄ = 0` hierarchy, the perturbative residual equals `-a₆ * φ ^ 5`. -/
theorem perturbative_exoticPhi6_residual_eq (a₆ : ℝ) {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {p : ℝ × ℝ} (hp : p ∈ Ω) {φ₁ φ₂ φ₃ : ℝ × ℝ → ℝ} (hφ₁ : ContDiffOn ℝ 2 φ₁ Ω)
    (hφ₂ : ContDiffOn ℝ 2 φ₂ Ω) (hφ₃ : ContDiffOn ℝ 2 φ₃ Ω)
    (h1 : kleinGordonOp φ₁ p = 0) (h2 : kleinGordonOp φ₂ p = 0)
    (h3 : kleinGordonOp φ₃ p = 0) (ε : ℝ) :
    waveOp (perturbativeAnsatz φ₁ φ₂ φ₃ ε) p +
        deriv (exoticPhi6Potential a₆) (perturbativeAnsatz φ₁ φ₂ φ₃ ε p) =
      -a₆ * perturbativeAnsatz φ₁ φ₂ φ₃ ε p ^ 5 := by
  have hkg := kleinGordonOp_perturbativeAnsatz hΩ hφ₁ hφ₂ hφ₃ ε hp
  rw [h1, h2, h3, mul_zero, mul_zero, mul_zero, add_zero, add_zero, kleinGordonOp_def] at hkg
  rw [deriv_exoticPhi6Potential]
  linear_combination hkg

/-- For `exoticPhi6Potential a₆`, the leading nonlinearity enters only at `O(ε ^ 5)`: the order-3
ansatz `perturbativeAnsatz (phiOne Q A₀) (phiTwo Q 0 A₀) (phiThree Q 0 0 S A₀) ε` has residual
`-a₆ * ε ^ 5 * phiOne Q A₀ p ^ 5` and is `O(ε ^ 5)` as `ε → 0`. -/
theorem perturbative_exoticPhi6_residual_isBigO (Q a₆ : ℝ) (S : ℝ × ℝ → ℂ) (A₀ : ℂ)
    (p : ℝ × ℝ) :
    (∀ ε : ℝ,
      waveOp (perturbativeAnsatz (phiOne Q A₀) (phiTwo Q 0 A₀) (phiThree Q 0 0 S A₀) ε) p +
          deriv (exoticPhi6Potential a₆)
            (perturbativeAnsatz (phiOne Q A₀) (phiTwo Q 0 A₀) (phiThree Q 0 0 S A₀) ε p) =
        -a₆ * ε ^ 5 * phiOne Q A₀ p ^ 5) ∧
      (fun ε ↦
        waveOp (perturbativeAnsatz (phiOne Q A₀) (phiTwo Q 0 A₀) (phiThree Q 0 0 S A₀) ε) p +
          deriv (exoticPhi6Potential a₆)
            (perturbativeAnsatz (phiOne Q A₀) (phiTwo Q 0 A₀) (phiThree Q 0 0 S A₀) ε p)) =O[𝓝 0]
        fun ε : ℝ ↦ ε ^ 5 := by
  have h1 : ContDiffOn ℝ 2 (phiOne Q A₀) univ := (contDiff_phiOne Q A₀).of_le le_top |>.contDiffOn
  have h2 : ContDiffOn ℝ 2 (phiTwo Q 0 A₀) univ :=
    (contDiff_phiTwo Q 0 A₀).of_le le_top |>.contDiffOn
  have h3 : ContDiffOn ℝ 2 (phiThree Q 0 0 S A₀) univ := by
    rw [phiThree_zero_coeff]; exact contDiffOn_const
  have heq : ∀ ε : ℝ,
      waveOp (perturbativeAnsatz (phiOne Q A₀) (phiTwo Q 0 A₀) (phiThree Q 0 0 S A₀) ε) p +
          deriv (exoticPhi6Potential a₆)
            (perturbativeAnsatz (phiOne Q A₀) (phiTwo Q 0 A₀) (phiThree Q 0 0 S A₀) ε p) =
        -a₆ * ε ^ 5 * phiOne Q A₀ p ^ 5 := by
    intro ε
    have hkg2 : kleinGordonOp (phiTwo Q 0 A₀) p = 0 := by
      rw [phiTwo_zero_coeff]; exact kleinGordonOp_zero p
    have hkg3 : kleinGordonOp (phiThree Q 0 0 S A₀) p = 0 := by
      rw [phiThree_zero_coeff]; exact kleinGordonOp_zero p
    rw [perturbative_exoticPhi6_residual_eq a₆ isOpen_univ (mem_univ p) h1 h2 h3
      (kleinGordonOp_phiOne Q A₀ p) hkg2 hkg3 ε, perturbativeAnsatz_apply,
      phiTwo_zero_coeff_apply, phiThree_zero_coeff_apply]
    ring
  refine ⟨heq, ?_⟩
  rw [show (fun ε ↦
      waveOp (perturbativeAnsatz (phiOne Q A₀) (phiTwo Q 0 A₀) (phiThree Q 0 0 S A₀) ε) p +
        deriv (exoticPhi6Potential a₆)
          (perturbativeAnsatz (phiOne Q A₀) (phiTwo Q 0 A₀) (phiThree Q 0 0 S A₀) ε p)) =
      fun ε ↦ (-a₆ * phiOne Q A₀ p ^ 5) * ε ^ 5 from funext fun ε ↦ by rw [heq ε]; ring]
  exact ((isBigO_const_one (-a₆ * phiOne Q A₀ p ^ 5)).mul
    (Asymptotics.isBigO_refl (fun ε : ℝ ↦ ε ^ 5) (𝓝 (0 : ℝ)))).congr_right fun _ ↦ by simp

end ExoticPhi6Degeneracy

end Papers.arxiv_2410_24109
