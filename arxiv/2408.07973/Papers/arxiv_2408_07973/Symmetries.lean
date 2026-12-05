module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Willy Hereman, Ünal Göktaş, "Using
   Symmetries to Investigate the Complete Integrability, Solitary Wave Solutions and Solitons of
   the Gardner Equation", arXiv:2408.07973 (v1), https://arxiv.org/abs/2408.07973v1, DOI:
   https://doi.org/10.3390/mca29050091. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Papers.arxiv_2408_07973.DiffOp

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Generalized Symmetries of the Gardner, KdV, and mKdV Equations

This module formalizes Section 6 (together with the KdV and mKdV symmetry specializations in
Sections 11 and 12) of Hereman and Göktaş (*Using Symmetries to Investigate the Complete
Integrability, Solitary Wave Solutions and Solitons of the Gardner Equation*, `arXiv:2408.07973v1`).

## Main declarations

- `Papers.arxiv_2408_07973.IsGeneralizedSymmetry`: linearized symmetry condition
  $D_F G = F'[G]$ with symmetry, linearity, and self-symmetry properties.
- `Papers.arxiv_2408_07973.hasDerivAt_jetEval_perturb`, `deriv_jetEval_perturb`,
  `deriv_evolution_perturb`: analytic Fréchet directional derivative and $O(\varepsilon)$
  invariance characterization along smooth PDE solutions.
- `Papers.arxiv_2408_07973.gardnerSym1`, `gardnerSym2`, `gardnerSym3`: the first three
  generalized symmetries $G^{(1)}, G^{(2)}, G^{(3)}$ of ranks 2, 4, and 6, their weighted
  homogeneity under `gardnerJetWeight`, verification of `IsGeneralizedSymmetry`, and reciprocity
  with the fifth-order flow $u_t + G^{(3)} = 0$.
- `Papers.arxiv_2408_07973.candidateSym3`, the four displayed linear-system equations
  (`coeff_symResidual_candidateSym3_*`), `isGeneralizedSymmetry_candidateSym3_iff`, and
  `candidateSym3_eq_gardnerSym3`: complete derivation of $G^{(3)}$ from the 27-parameter rank-6
  ansatz.
- `Papers.arxiv_2408_07973.kdv_generalizedSymmetries`, `mkdv_generalizedSymmetries`: KdV
  ($\beta = 0$) and mKdV ($\alpha = 0$) specializations.
- `Papers.arxiv_2408_07973.symmetry_kdv_soliton_perturb_witness`: concrete non-degenerate
  witness instantiating `hasDerivAt_jetEval_perturb`, `deriv_jetEval_perturb`, and
  `deriv_evolution_perturb` on the KdV $1$-soliton $u(t, x) = 2\,\mathrm{sech}^2(x - 4t)$.

## Source correspondence

- `arXiv:2408.07973v1`, Section 6 (`\ref{invariance}`–`\ref{gardnersym3computed}`, reciprocity
  of $u_t + G^{(3)} = 0$), Section 7 (`\ref{gardnerFx}`), Section 11 ($\beta = 0$),
  Section 12 ($\alpha = 0$).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2408_07973

open MvPolynomial PaperLib.MvPolynomial

/-! ### Private jet-space computation utilities -/

private structure Jet7 where
  x0 : ℕ
  x1 : ℕ
  x2 : ℕ
  x3 : ℕ
  x4 : ℕ
  x5 : ℕ
  x6 : ℕ
deriving DecidableEq

private noncomputable def Jet7.toFinsupp (v : Jet7) : ℕ →₀ ℕ :=
  Finsupp.single 0 v.x0 + Finsupp.single 1 v.x1 + Finsupp.single 2 v.x2 +
    Finsupp.single 3 v.x3 + Finsupp.single 4 v.x4 + Finsupp.single 5 v.x5 +
    Finsupp.single 6 v.x6

private lemma Jet7.toFinsupp_injective : Function.Injective Jet7.toFinsupp := by
  intro a b h
  have h0 := congr_arg (fun f : ℕ →₀ ℕ ↦ f 0) h
  have h1 := congr_arg (fun f : ℕ →₀ ℕ ↦ f 1) h
  have h2 := congr_arg (fun f : ℕ →₀ ℕ ↦ f 2) h
  have h3 := congr_arg (fun f : ℕ →₀ ℕ ↦ f 3) h
  have h4 := congr_arg (fun f : ℕ →₀ ℕ ↦ f 4) h
  have h5 := congr_arg (fun f : ℕ →₀ ℕ ↦ f 5) h
  have h6 := congr_arg (fun f : ℕ →₀ ℕ ↦ f 6) h
  simp [Jet7.toFinsupp] at h0 h1 h2 h3 h4 h5 h6
  cases a; cases b
  congr

private lemma monomial_jet7 {R : Type*} [CommRing R] (v : Jet7) (a : R) :
    monomial v.toFinsupp a =
      C a * X 0 ^ v.x0 * X 1 ^ v.x1 * X 2 ^ v.x2 * X 3 ^ v.x3 *
        X 4 ^ v.x4 * X 5 ^ v.x5 * X 6 ^ v.x6 := by
  have hxpow : ∀ (k n : ℕ), (X k : MvPolynomial ℕ R) ^ n = monomial (Finsupp.single k n) 1 :=
    fun _ _ ↦ X_pow_eq_monomial
  rw [hxpow, hxpow, hxpow, hxpow, hxpow, hxpow, hxpow, C_apply]
  simp only [monomial_mul_monomial, mul_one, zero_add, Jet7.toFinsupp]

private noncomputable def evalJetList {R : Type*} [CommRing R]
    (l : List (Jet7 × R)) : MvPolynomial ℕ R :=
  (l.map fun p ↦ monomial p.1.toFinsupp p.2).sum

private lemma coeff_evalJetList {R : Type*} [CommRing R] (w : Jet7) (l : List (Jet7 × R)) :
    (evalJetList l).coeff w.toFinsupp =
      ((l.filter fun p ↦ decide (p.1 = w)).map Prod.snd).sum := by
  induction l with
  | nil => simp [evalJetList]
  | cons p tl ih =>
    simp only [evalJetList, List.map_cons, List.sum_cons] at ih ⊢
    change (monomial p.1.toFinsupp p.2).coeff w.toFinsupp +
      (List.map (fun p ↦ monomial p.1.toFinsupp p.2) tl).sum.coeff w.toFinsupp = _
    rw [ih, coeff_monomial]
    by_cases h : p.1 = w
    · subst h; simp
    · have hne : p.1.toFinsupp ≠ w.toFinsupp := fun he ↦ h (Jet7.toFinsupp_injective he)
      simp [h, hne]

private lemma natShift_C {R : Type*} [CommRing R] (c : R) :
    natShiftDerivation R (C c) = 0 := by
  rw [← algebraMap_eq, Derivation.map_algebraMap]

private lemma natShift_one {R : Type*} [CommRing R] :
    natShiftDerivation R (1 : MvPolynomial ℕ R) = 0 := by
  rw [← Nat.cast_one, Derivation.map_natCast]

private lemma natShift_ofNat {R : Type*} [CommRing R] (n : ℕ) [n.AtLeastTwo] :
    natShiftDerivation R (ofNat(n) : MvPolynomial ℕ R) = 0 := by
  rw [← Nat.cast_ofNat, Derivation.map_natCast]

private lemma natShift_C_mul {R : Type*} [CommRing R] (c : R) (P : MvPolynomial ℕ R) :
    natShiftDerivation R (C c * P) = C c * natShiftDerivation R P := by
  rw [Derivation.leibniz, natShift_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]

private lemma evo_C {R : Type*} [CommRing R] (F : MvPolynomial ℕ R) (c : R) :
    evolutionDeriv F (C c) = 0 := by
  rw [← algebraMap_eq, Derivation.map_algebraMap]

private lemma evo_ofNat {R : Type*} [CommRing R] (F : MvPolynomial ℕ R) (n : ℕ) [n.AtLeastTwo] :
    evolutionDeriv F (ofNat(n) : MvPolynomial ℕ R) = 0 := by
  rw [← Nat.cast_ofNat, Derivation.map_natCast]

private lemma evo_C_mul {R : Type*} [CommRing R] (F : MvPolynomial ℕ R) (c : R)
    (P : MvPolynomial ℕ R) :
    evolutionDeriv F (C c * P) = C c * evolutionDeriv F P := by
  rw [Derivation.leibniz, evo_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]

private lemma iterate_natShift_zero {R : Type*} [CommRing R] (k : ℕ) :
    (⇑(natShiftDerivation R))^[k] (0 : MvPolynomial ℕ R) = 0 := by
  induction k with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, map_zero]

private lemma iterate_natShift_add {R : Type*} [CommRing R] (k : ℕ) (a b : MvPolynomial ℕ R) :
    (⇑(natShiftDerivation R))^[k] (a + b) =
      (⇑(natShiftDerivation R))^[k] a + (⇑(natShiftDerivation R))^[k] b := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, map_add]

private lemma iterate_natShift_smul {R : Type*} [CommRing R] (k : ℕ) (c : R)
    (a : MvPolynomial ℕ R) :
    (⇑(natShiftDerivation R))^[k] (c • a) = c • (⇑(natShiftDerivation R))^[k] a := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact (natShiftDerivation R).toLinearMap.map_smul c _

private lemma ratCast_C_mul_six {R : Type*} [CommRing R] [Algebra ℚ R] :
    (6 : MvPolynomial ℕ R) * C (algebraMap ℚ R (1 / 6)) = 1 := by
  rw [show (6 : MvPolynomial ℕ R) = C 6 from (map_ofNat C 6).symm, ← map_mul]
  have h6 : (6 : R) * algebraMap ℚ R (1 / 6) = 1 := by
    rw [show (6 : R) = algebraMap ℚ R 6 from (map_ofNat (algebraMap ℚ R) 6).symm, ← map_mul]
    norm_num
  rw [h6, map_one]

/-- Explicit first spatial derivative of the Gardner evolution polynomial:
$D_x F = -(\alpha u_x^2 + \alpha u u_{xx} + 2\beta u u_x^2 + \beta u^2 u_{xx} + u_{4x})$. -/
theorem natShiftDerivation_gardnerF {R : Type*} [CommRing R] (α β : R) :
    natShiftDerivation R (gardnerF α β) =
      -(C α * X 1 ^ 2 + C α * X 0 * X 2 + 2 * C β * X 0 * X 1 ^ 2 +
        C β * X 0 ^ 2 * X 2 + X 4) := by
  simp only [gardnerF_def, map_neg, map_add, Derivation.leibniz, Derivation.leibniz_pow,
    natShiftDerivation_X, natShift_C, smul_eq_mul]
  ring

private lemma iterate_natShift_gardnerF_2 {R : Type*} [CommRing R] (α β : R) :
    (⇑(natShiftDerivation R))^[2] (gardnerF α β) =
      -(3 * C α * X 1 * X 2 + C α * X 0 * X 3 + 2 * C β * X 1 ^ 3 +
        6 * C β * X 0 * X 1 * X 2 + C β * X 0 ^ 2 * X 3 + X 5) := by
  rw [Function.iterate_succ_apply', Function.iterate_one, natShiftDerivation_gardnerF]
  simp only [map_neg, map_add, Derivation.leibniz, Derivation.leibniz_pow, natShiftDerivation_X,
    natShift_C, natShift_ofNat, smul_eq_mul]
  ring

private lemma iterate_natShift_gardnerF_3 {R : Type*} [CommRing R] (α β : R) :
    (⇑(natShiftDerivation R))^[3] (gardnerF α β) =
      -(3 * C α * X 2 ^ 2 + 4 * C α * X 1 * X 3 + C α * X 0 * X 4 +
        12 * C β * X 1 ^ 2 * X 2 + 6 * C β * X 0 * X 2 ^ 2 +
        8 * C β * X 0 * X 1 * X 3 + C β * X 0 ^ 2 * X 4 + X 6) := by
  rw [Function.iterate_succ_apply', iterate_natShift_gardnerF_2]
  simp only [map_neg, map_add, Derivation.leibniz, Derivation.leibniz_pow, natShiftDerivation_X,
    natShift_C, natShift_ofNat, smul_eq_mul]
  ring

private lemma iterate_natShift_gardnerF_4 {R : Type*} [CommRing R] (α β : R) :
    (⇑(natShiftDerivation R))^[4] (gardnerF α β) =
      -(10 * C α * X 2 * X 3 + 5 * C α * X 1 * X 4 + C α * X 0 * X 5 +
        30 * C β * X 1 * X 2 ^ 2 + 20 * C β * X 1 ^ 2 * X 3 +
        20 * C β * X 0 * X 2 * X 3 + 10 * C β * X 0 * X 1 * X 4 +
        C β * X 0 ^ 2 * X 5 + X 7) := by
  rw [Function.iterate_succ_apply', iterate_natShift_gardnerF_3]
  simp only [map_neg, map_add, Derivation.leibniz, Derivation.leibniz_pow, natShiftDerivation_X,
    natShift_C, natShift_ofNat, smul_eq_mul]
  ring

private lemma iterate_natShift_gardnerF_5 {R : Type*} [CommRing R] (α β : R) :
    (⇑(natShiftDerivation R))^[5] (gardnerF α β) =
      -(10 * C α * X 3 ^ 2 + 15 * C α * X 2 * X 4 + 6 * C α * X 1 * X 5 + C α * X 0 * X 6 +
        30 * C β * X 2 ^ 3 + 120 * C β * X 1 * X 2 * X 3 + 30 * C β * X 1 ^ 2 * X 4 +
        20 * C β * X 0 * X 3 ^ 2 + 30 * C β * X 0 * X 2 * X 4 +
        12 * C β * X 0 * X 1 * X 5 + C β * X 0 ^ 2 * X 6 + X 8) := by
  rw [Function.iterate_succ_apply', iterate_natShift_gardnerF_4]
  simp only [map_neg, map_add, Derivation.leibniz, Derivation.leibniz_pow, natShiftDerivation_X,
    natShift_C, natShift_ofNat, smul_eq_mul]
  ring

/-! ### 1. Generalized symmetries and infinitesimal invariance (Section 6) -/

section GeneralizedSymmetries

variable {R : Type*} [CommRing R]

/-- A differential polynomial $G$ is a generalized symmetry of the evolution PDE $u_t = F$ iff
$D_F G = F'[G]$, equivalently $D_F G - D_G F = 0$. -/
def IsGeneralizedSymmetry (F G : MvPolynomial ℕ R) : Prop :=
  evolutionDeriv F G = frechetDeriv F G

/-- Definitional characterization of `IsGeneralizedSymmetry`. -/
lemma isGeneralizedSymmetry_def (F G : MvPolynomial ℕ R) :
    IsGeneralizedSymmetry F G = (evolutionDeriv F G = frechetDeriv F G) := by
  rfl

/-- Logical characterization of `IsGeneralizedSymmetry`. -/
@[simp, grind =]
lemma isGeneralizedSymmetry_iff {F G : MvPolynomial ℕ R} :
    IsGeneralizedSymmetry F G ↔ evolutionDeriv F G = frechetDeriv F G := by
  rfl

/-- Difference form of `IsGeneralizedSymmetry`: $D_F G - D_G F = 0$. -/
lemma isGeneralizedSymmetry_iff_sub {F G : MvPolynomial ℕ R} :
    IsGeneralizedSymmetry F G ↔ evolutionDeriv F G - evolutionDeriv G F = 0 := by
  rw [isGeneralizedSymmetry_iff, frechetDeriv_def, sub_eq_zero]

/-- Symmetry reciprocity: $G$ is a generalized symmetry of $F$ iff $F$ is a generalized symmetry
of $G$. -/
theorem IsGeneralizedSymmetry.symm {F G : MvPolynomial ℕ R}
    (h : IsGeneralizedSymmetry F G) : IsGeneralizedSymmetry G F := by
  rw [isGeneralizedSymmetry_iff, frechetDeriv_def] at h ⊢
  exact h.symm

/-- Reciprocity equivalence for `IsGeneralizedSymmetry`. -/
theorem isGeneralizedSymmetry_comm {F G : MvPolynomial ℕ R} :
    IsGeneralizedSymmetry F G ↔ IsGeneralizedSymmetry G F :=
  ⟨IsGeneralizedSymmetry.symm, IsGeneralizedSymmetry.symm⟩

/-- Zero is a generalized symmetry of every evolution PDE. -/
theorem isGeneralizedSymmetry_zero (F : MvPolynomial ℕ R) :
    IsGeneralizedSymmetry F 0 := by
  rw [isGeneralizedSymmetry_iff, map_zero, frechetDeriv_eq_sum_vars]
  refine (Finset.sum_eq_zero fun k _ ↦ ?_).symm
  rw [iterate_natShift_zero, mul_zero]

/-- Sum of two generalized symmetries of $F$ is a generalized symmetry of $F$. -/
theorem IsGeneralizedSymmetry.add {F G₁ G₂ : MvPolynomial ℕ R}
    (h₁ : IsGeneralizedSymmetry F G₁) (h₂ : IsGeneralizedSymmetry F G₂) :
    IsGeneralizedSymmetry F (G₁ + G₂) := by
  rw [isGeneralizedSymmetry_iff, frechetDeriv_eq_sum_vars] at h₁ h₂ ⊢
  rw [map_add, h₁, h₂, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [iterate_natShift_add, mul_add]

/-- Scalar multiple of a generalized symmetry of $F$ is a generalized symmetry of $F$. -/
theorem IsGeneralizedSymmetry.smul {F G : MvPolynomial ℕ R} (c : R)
    (h : IsGeneralizedSymmetry F G) : IsGeneralizedSymmetry F (c • G) := by
  rw [isGeneralizedSymmetry_iff, frechetDeriv_eq_sum_vars] at h ⊢
  have hmap : evolutionDeriv F (c • G) = c • evolutionDeriv F G :=
    (evolutionDeriv F).toLinearMap.map_smul c G
  rw [hmap, h, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [iterate_natShift_smul, mul_smul_comm]

/-- Constant-polynomial multiple of a generalized symmetry is a generalized symmetry. -/
theorem IsGeneralizedSymmetry.C_mul {F G : MvPolynomial ℕ R} (c : R)
    (h : IsGeneralizedSymmetry F G) : IsGeneralizedSymmetry F (C c * G) := by
  simpa [smul_eq_C_mul] using h.smul c

/-- Negation of a generalized symmetry is a generalized symmetry. -/
theorem IsGeneralizedSymmetry.neg {F G : MvPolynomial ℕ R}
    (h : IsGeneralizedSymmetry F G) : IsGeneralizedSymmetry F (-G) := by
  simpa using h.smul (-1 : R)

/-- Difference of two generalized symmetries is a generalized symmetry. -/
theorem IsGeneralizedSymmetry.sub {F G₁ G₂ : MvPolynomial ℕ R}
    (h₁ : IsGeneralizedSymmetry F G₁) (h₂ : IsGeneralizedSymmetry F G₂) :
    IsGeneralizedSymmetry F (G₁ - G₂) := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

/-- Every autonomous flow $F$ is a generalized symmetry of itself. -/
theorem isGeneralizedSymmetry_self (F : MvPolynomial ℕ R) :
    IsGeneralizedSymmetry F F := by
  rw [isGeneralizedSymmetry_iff, frechetDeriv_def]

/-- Every autonomous flow $F$ admits $-F$ as a generalized symmetry. -/
theorem isGeneralizedSymmetry_neg_self (F : MvPolynomial ℕ R) :
    IsGeneralizedSymmetry F (-F) :=
  (isGeneralizedSymmetry_self F).neg

end GeneralizedSymmetries

section InfinitesimalInvariance

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]

private lemma iteratedDeriv_jetEval_x {u : ℝ → ℝ → 𝕜} {t : ℝ} (hu : ContDiff ℝ ⊤ (u t))
    (G : MvPolynomial ℕ 𝕜) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun y ↦ jetEval u t y G) x =
      jetEval u t x ((⇑(natShiftDerivation 𝕜))^[k] G) := by
  induction k generalizing x with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, Function.iterate_succ_apply']
    have hfun : iteratedDeriv m (fun y ↦ jetEval u t y G) =
        fun y ↦ jetEval u t y ((⇑(natShiftDerivation 𝕜))^[m] G) := funext ih
    rw [hfun, (hasDerivAt_jetEval_x hu _ x).deriv]

/-- Analytic directional-derivative characterization of the formal Fréchet derivative:
$\left.\frac{d}{d\varepsilon}\right|_{\varepsilon=0} P[u + \varepsilon G[u]] = P'[G][u]$. -/
theorem hasDerivAt_jetEval_perturb {u : ℝ → ℝ → 𝕜} {t : ℝ} (hu : ContDiff ℝ ⊤ (u t))
    (P G : MvPolynomial ℕ 𝕜) (x : ℝ) :
    HasDerivAt
      (fun ε : ℝ ↦ jetEval (fun s y ↦ u s y + ε • jetEval u s y G) t x P)
      (jetEval u t x (frechetDeriv P G)) 0 := by
  have hg : ContDiff ℝ ⊤ (fun y ↦ jetEval u t y G) := contDiff_jetEval_x hu G
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp only [jetEval_C, frechetDeriv_C, map_zero]
    exact hasDerivAt_const 0 c
  | add p q hp hq =>
    simp only [map_add, frechetDeriv_add]
    exact hp.add hq
  | mul_X p k hp =>
    simp only [map_mul, jetEval_X, frechetDeriv_mul, frechetDeriv_X, map_add]
    have hxk : HasDerivAt
        (fun ε : ℝ ↦ iteratedDeriv k (fun y ↦ u t y + ε • jetEval u t y G) x)
        (jetEval u t x ((⇑(natShiftDerivation 𝕜))^[k] G)) 0 := by
      have hfun : (fun ε : ℝ ↦ iteratedDeriv k (fun y ↦ u t y + ε • jetEval u t y G) x) =
          fun ε : ℝ ↦ iteratedDeriv k (u t) x +
            ε • jetEval u t x ((⇑(natShiftDerivation 𝕜))^[k] G) := by
        funext ε
        have hadd : (fun y ↦ u t y + ε • jetEval u t y G) =
            u t + (fun y ↦ ε • jetEval u t y G) := rfl
        have hsmul : (fun y ↦ ε • jetEval u t y G) = ε • (fun y ↦ jetEval u t y G) := rfl
        rw [hadd, iteratedDeriv_add (hu.contDiffAt.of_le le_top)
            ((hg.const_smul ε).contDiffAt.of_le le_top),
          hsmul, iteratedDeriv_const_smul_field, iteratedDeriv_jetEval_x hu G k x]
      rw [hfun]
      have hd : HasDerivAt (fun ε : ℝ ↦ ε • jetEval u t x ((⇑(natShiftDerivation 𝕜))^[k] G))
          ((1 : ℝ) • jetEval u t x ((⇑(natShiftDerivation 𝕜))^[k] G)) 0 :=
        (hasDerivAt_id (0 : ℝ)).smul_const _
      simpa using hd.const_add (iteratedDeriv k (u t) x)
    have h0 : jetEval (fun s y ↦ u s y + (0 : ℝ) • jetEval u s y G) t x p = jetEval u t x p := by
      simp [jetEval_def]
    have h1 : iteratedDeriv k (fun y ↦ u t y + (0 : ℝ) • jetEval u t y G) x =
        iteratedDeriv k (u t) x := by
      simp
    convert hp.mul hxk using 1
    rw [h0, h1]
    ring

/-- Derivative-value form of `hasDerivAt_jetEval_perturb`. -/
theorem deriv_jetEval_perturb {u : ℝ → ℝ → 𝕜} {t : ℝ} (hu : ContDiff ℝ ⊤ (u t))
    (P G : MvPolynomial ℕ 𝕜) (x : ℝ) :
    deriv (fun ε : ℝ ↦ jetEval (fun s y ↦ u s y + ε • jetEval u s y G) t x P) 0 =
      jetEval u t x (frechetDeriv P G) :=
  (hasDerivAt_jetEval_perturb hu P G x).deriv

/-- Infinitesimal invariance characterization: along any jointly smooth solution $u$ of
$u_t = F[u]$, the $O(\varepsilon)$ residual of the perturbed field
$u_\varepsilon = u + \varepsilon G[u]$ equals $\mathrm{jetEval}(u, t, x)(D_F G - F'[G])$, which
vanishes whenever `IsGeneralizedSymmetry F G`. -/
theorem deriv_evolution_perturb
    {u : ℝ → ℝ → 𝕜} (hu : ContDiff ℝ ⊤ (Function.uncurry u))
    {F : MvPolynomial ℕ 𝕜}
    (hevo : ∀ s y, deriv (fun τ ↦ u τ y) s = jetEval u s y F)
    (G : MvPolynomial ℕ 𝕜) (t x : ℝ) :
    deriv (fun ε : ℝ ↦
      deriv (fun τ ↦ u τ x + ε • jetEval u τ x G) t -
        jetEval (fun s y ↦ u s y + ε • jetEval u s y G) t x F) 0 =
      jetEval u t x (evolutionDeriv F G - frechetDeriv F G) := by
  have hu_t : DifferentiableAt ℝ (fun τ ↦ u τ x) t :=
    (hu.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num) t
  have hG_t : HasDerivAt (fun τ ↦ jetEval u τ x G) (jetEval u t x (evolutionDeriv F G)) t :=
    hasDerivAt_jetEval_t hu hevo G t x
  have hdt : HasDerivAt (fun ε : ℝ ↦ deriv (fun τ ↦ u τ x + ε • jetEval u τ x G) t)
      (jetEval u t x (evolutionDeriv F G)) 0 := by
    have hfun : (fun ε : ℝ ↦ deriv (fun τ ↦ u τ x + ε • jetEval u τ x G) t) =
        fun ε : ℝ ↦ deriv (fun τ ↦ u τ x) t + ε • jetEval u t x (evolutionDeriv F G) := by
      funext ε
      exact (hu_t.hasDerivAt.add (hG_t.const_smul ε)).deriv
    rw [hfun]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (jetEval u t x (evolutionDeriv F G))).const_add (deriv (fun τ ↦ u τ x) t)
  have hspatial : ContDiff ℝ ⊤ (u t) := hu.comp (contDiff_const.prodMk contDiff_id)
  have hF := hasDerivAt_jetEval_perturb hspatial F G x
  have hsub : HasDerivAt
      (fun ε : ℝ ↦ deriv (fun τ ↦ u τ x + ε • jetEval u τ x G) t -
        jetEval (fun s y ↦ u s y + ε • jetEval u s y G) t x F)
      (jetEval u t x (evolutionDeriv F G) - jetEval u t x (frechetDeriv F G)) 0 :=
    hdt.sub hF
  rw [hsub.deriv, map_sub]

end InfinitesimalInvariance

/-! ### 2. Explicit generalized symmetries $G^{(1)}, G^{(2)}, G^{(3)}$ (Section 6) -/

section ExplicitSymmetries

/-- First generalized symmetry $G^{(1)} = u_x$ of the Gardner equation. -/
noncomputable def gardnerSym1 {R : Type*} [CommRing R] : MvPolynomial ℕ R :=
  X 1

/-- Definitional characterization of `gardnerSym1`. -/
lemma gardnerSym1_def {R : Type*} [CommRing R] :
    (gardnerSym1 : MvPolynomial ℕ R) = X 1 := by
  rfl

/-- Second generalized symmetry $G^{(2)} = \alpha u u_x + \beta u^2 u_x + u_{3x}$ of the Gardner
equation. -/
noncomputable def gardnerSym2 {R : Type*} [CommRing R] (α β : R) : MvPolynomial ℕ R :=
  C α * X 0 * X 1 + C β * X 0 ^ 2 * X 1 + X 3

/-- Definitional characterization of `gardnerSym2`. -/
lemma gardnerSym2_def {R : Type*} [CommRing R] (α β : R) :
    gardnerSym2 α β = C α * X 0 * X 1 + C β * X 0 ^ 2 * X 1 + X 3 := by
  rfl

/-- The Gardner evolution polynomial $F$ equals $-G^{(2)}$. -/
lemma gardnerF_eq_neg_gardnerSym2 {R : Type*} [CommRing R] (α β : R) :
    gardnerF α β = -gardnerSym2 α β := by
  rw [gardnerF_def, gardnerSym2_def]

/-- Third generalized symmetry $G^{(3)}$ of rank 6 for the Gardner equation:
$\frac{5}{6}\alpha^2 u^2 u_x + \frac{5}{3}\alpha\beta u^3 u_x + \frac{5}{6}\beta^2 u^4 u_x +
\frac{5}{3}\beta u_x^3 + \frac{10}{3}\alpha u_x u_{xx} + \frac{20}{3}\beta u u_x u_{xx} +
\frac{5}{3}\alpha u u_{3x} + \frac{5}{3}\beta u^2 u_{3x} + u_{5x}$. -/
noncomputable def gardnerSym3 {R : Type*} [CommRing R] [Algebra ℚ R] (α β : R) :
    MvPolynomial ℕ R :=
  C (algebraMap ℚ R (5 / 6) * α ^ 2) * X 0 ^ 2 * X 1 +
    C (algebraMap ℚ R (5 / 3) * α * β) * X 0 ^ 3 * X 1 +
    C (algebraMap ℚ R (5 / 6) * β ^ 2) * X 0 ^ 4 * X 1 +
    C (algebraMap ℚ R (5 / 3) * β) * X 1 ^ 3 +
    C (algebraMap ℚ R (10 / 3) * α) * X 1 * X 2 +
    C (algebraMap ℚ R (20 / 3) * β) * X 0 * X 1 * X 2 +
    C (algebraMap ℚ R (5 / 3) * α) * X 0 * X 3 +
    C (algebraMap ℚ R (5 / 3) * β) * X 0 ^ 2 * X 3 +
    X 5

/-- Definitional characterization of `gardnerSym3`. -/
lemma gardnerSym3_def {R : Type*} [CommRing R] [Algebra ℚ R] (α β : R) :
    gardnerSym3 α β =
      C (algebraMap ℚ R (5 / 6) * α ^ 2) * X 0 ^ 2 * X 1 +
        C (algebraMap ℚ R (5 / 3) * α * β) * X 0 ^ 3 * X 1 +
        C (algebraMap ℚ R (5 / 6) * β ^ 2) * X 0 ^ 4 * X 1 +
        C (algebraMap ℚ R (5 / 3) * β) * X 1 ^ 3 +
        C (algebraMap ℚ R (10 / 3) * α) * X 1 * X 2 +
        C (algebraMap ℚ R (20 / 3) * β) * X 0 * X 1 * X 2 +
        C (algebraMap ℚ R (5 / 3) * α) * X 0 * X 3 +
        C (algebraMap ℚ R (5 / 3) * β) * X 0 ^ 2 * X 3 +
        X 5 := by
  rfl

/-- $G^{(1)}$ has scaling rank 2 under `gardnerJetWeight`. -/
theorem isWeightedHomogeneous_gardnerSym1 {R : Type*} [CommRing R] :
    IsWeightedHomogeneous gardnerJetWeight (X (some 1) : MvPolynomial (Option ℕ) R) 2 := by
  simpa using isWeightedHomogeneous_X R gardnerJetWeight (some 1)

/-- $G^{(2)}$ has scaling rank 4 under `gardnerJetWeight`. -/
theorem isWeightedHomogeneous_gardnerSym2 {R : Type*} [CommRing R] (β : R) :
    IsWeightedHomogeneous gardnerJetWeight
      (X none * X (some 0) * X (some 1) + C β * X (some 0) ^ 2 * X (some 1) +
        X (some 3) : MvPolynomial (Option ℕ) R) 4 :=
  isWeightedHomogeneous_gardner_rhs β

/-- $G^{(3)}$ has scaling rank 6 under `gardnerJetWeight`. -/
theorem isWeightedHomogeneous_gardnerSym3 {R : Type*} [CommRing R] [Algebra ℚ R] (β : R) :
    IsWeightedHomogeneous gardnerJetWeight
      (C (algebraMap ℚ R (5 / 6)) * X none ^ 2 * X (some 0) ^ 2 * X (some 1) +
        C (algebraMap ℚ R (5 / 3) * β) * X none * X (some 0) ^ 3 * X (some 1) +
        C (algebraMap ℚ R (5 / 6) * β ^ 2) * X (some 0) ^ 4 * X (some 1) +
        C (algebraMap ℚ R (5 / 3) * β) * X (some 1) ^ 3 +
        C (algebraMap ℚ R (10 / 3)) * X none * X (some 1) * X (some 2) +
        C (algebraMap ℚ R (20 / 3) * β) * X (some 0) * X (some 1) * X (some 2) +
        C (algebraMap ℚ R (5 / 3)) * X none * X (some 0) * X (some 3) +
        C (algebraMap ℚ R (5 / 3) * β) * X (some 0) ^ 2 * X (some 3) +
        X (some 5) : MvPolynomial (Option ℕ) R) 6 := by
  have ha : IsWeightedHomogeneous gardnerJetWeight (X none : MvPolynomial (Option ℕ) R) 1 := by
    simpa using isWeightedHomogeneous_X R gardnerJetWeight none
  have h0 : IsWeightedHomogeneous gardnerJetWeight (X (some 0) : MvPolynomial (Option ℕ) R) 1 := by
    simpa using isWeightedHomogeneous_X R gardnerJetWeight (some 0)
  have h1 : IsWeightedHomogeneous gardnerJetWeight (X (some 1) : MvPolynomial (Option ℕ) R) 2 := by
    simpa using isWeightedHomogeneous_X R gardnerJetWeight (some 1)
  have h2 : IsWeightedHomogeneous gardnerJetWeight (X (some 2) : MvPolynomial (Option ℕ) R) 3 := by
    simpa using isWeightedHomogeneous_X R gardnerJetWeight (some 2)
  have h3 : IsWeightedHomogeneous gardnerJetWeight (X (some 3) : MvPolynomial (Option ℕ) R) 4 := by
    simpa using isWeightedHomogeneous_X R gardnerJetWeight (some 3)
  have h5 : IsWeightedHomogeneous gardnerJetWeight (X (some 5) : MvPolynomial (Option ℕ) R) 6 := by
    simpa using isWeightedHomogeneous_X R gardnerJetWeight (some 5)
  have hc : ∀ r : R, IsWeightedHomogeneous gardnerJetWeight (C r : MvPolynomial (Option ℕ) R) 0 :=
    fun r ↦ isWeightedHomogeneous_C _ _
  refine (((((((IsWeightedHomogeneous.add ?_ ?_).add ?_).add ?_).add ?_).add ?_).add ?_).add
    ?_).add h5
  · convert (((hc _).mul (ha.pow 2)).mul (h0.pow 2)).mul h1 using 1
  · convert (((hc _).mul ha).mul (h0.pow 3)).mul h1 using 1
  · convert ((hc _).mul (h0.pow 4)).mul h1 using 1
  · convert (hc _).mul (h1.pow 3) using 1
  · convert (((hc _).mul ha).mul h1).mul h2 using 1
  · convert (((hc _).mul h0).mul h1).mul h2 using 1
  · convert (((hc _).mul ha).mul h0).mul h3 using 1
  · convert ((hc _).mul (h0.pow 2)).mul h3 using 1

/-- $G^{(1)} = u_x$ is a generalized symmetry of the Gardner equation. -/
theorem isGeneralizedSymmetry_gardnerSym1 {R : Type*} [CommRing R] (α β : R) :
    IsGeneralizedSymmetry (gardnerF α β) gardnerSym1 := by
  rw [isGeneralizedSymmetry_iff, frechetDeriv_def, gardnerSym1_def, evolutionDeriv_X,
    Function.iterate_one, natShiftDerivation_gardnerF]
  simp only [gardnerF_def, map_neg, map_add, Derivation.leibniz, Derivation.leibniz_pow,
    evolutionDeriv_X, evo_C, Function.iterate_zero, Function.iterate_succ_apply',
    natShiftDerivation_X, id_eq, smul_eq_mul]
  ring

/-- $G^{(2)} = \alpha u u_x + \beta u^2 u_x + u_{3x}$ is a generalized symmetry of the Gardner
equation. -/
theorem isGeneralizedSymmetry_gardnerSym2 {R : Type*} [CommRing R] (α β : R) :
    IsGeneralizedSymmetry (gardnerF α β) (gardnerSym2 α β) := by
  rw [gardnerF_eq_neg_gardnerSym2]
  exact (isGeneralizedSymmetry_self (gardnerSym2 α β)).symm.neg.symm

private noncomputable def gardnerSym3P0 {R : Type*} [CommRing R] (α β : R) : MvPolynomial ℕ R :=
  5 * C α ^ 2 * X 0 ^ 2 * X 1 + 10 * C α * C β * X 0 ^ 3 * X 1 +
    5 * C β ^ 2 * X 0 ^ 4 * X 1 + 10 * C β * X 1 ^ 3 + 20 * C α * X 1 * X 2 +
    40 * C β * X 0 * X 1 * X 2 + 10 * C α * X 0 * X 3 + 10 * C β * X 0 ^ 2 * X 3

private noncomputable def gardnerSym3P1 {R : Type*} [CommRing R] (α β : R) : MvPolynomial ℕ R :=
  10 * C α ^ 2 * X 0 * X 1 ^ 2 + 5 * C α ^ 2 * X 0 ^ 2 * X 2 +
    30 * C α * C β * X 0 ^ 2 * X 1 ^ 2 + 10 * C α * C β * X 0 ^ 3 * X 2 +
    20 * C β ^ 2 * X 0 ^ 3 * X 1 ^ 2 + 5 * C β ^ 2 * X 0 ^ 4 * X 2 +
    70 * C β * X 1 ^ 2 * X 2 + 20 * C α * X 2 ^ 2 + 30 * C α * X 1 * X 3 +
    40 * C β * X 0 * X 2 ^ 2 + 60 * C β * X 0 * X 1 * X 3 +
    10 * C α * X 0 * X 4 + 10 * C β * X 0 ^ 2 * X 4

private noncomputable def gardnerSym3Q3 {R : Type*} [CommRing R] (α β : R) : MvPolynomial ℕ R :=
  (60 * C α ^ 2 * X 1 ^ 2 * X 2 + 30 * C α ^ 2 * X 0 * X 2 ^ 2 +
      40 * C α ^ 2 * X 0 * X 1 * X 3 + 5 * C α ^ 2 * X 0 ^ 2 * X 4 +
      60 * C α * C β * X 1 ^ 4 + 360 * C α * C β * X 0 * X 1 ^ 2 * X 2 +
      90 * C α * C β * X 0 ^ 2 * X 2 ^ 2 + 120 * C α * C β * X 0 ^ 2 * X 1 * X 3 +
      10 * C α * C β * X 0 ^ 3 * X 4 + 120 * C β ^ 2 * X 0 * X 1 ^ 4 +
      360 * C β ^ 2 * X 0 ^ 2 * X 1 ^ 2 * X 2 + 60 * C β ^ 2 * X 0 ^ 3 * X 2 ^ 2 +
      80 * C β ^ 2 * X 0 ^ 3 * X 1 * X 3 + 5 * C β ^ 2 * X 0 ^ 4 * X 4) +
    (180 * C β * X 2 ^ 3 + 760 * C β * X 1 * X 2 * X 3 + 210 * C β * X 1 ^ 2 * X 4 +
      70 * C α * X 3 ^ 2 + 110 * C α * X 2 * X 4 + 50 * C α * X 1 * X 5 +
      140 * C β * X 0 * X 3 ^ 2 + 220 * C β * X 0 * X 2 * X 4 +
      100 * C β * X 0 * X 1 * X 5 + 10 * C α * X 0 * X 6 + 10 * C β * X 0 ^ 2 * X 6)

private lemma natShift_gardnerSym3P0 {R : Type*} [CommRing R] (α β : R) :
    natShiftDerivation R (gardnerSym3P0 α β) = gardnerSym3P1 α β := by
  simp only [gardnerSym3P0, gardnerSym3P1, map_add, Derivation.leibniz, Derivation.leibniz_pow,
    natShiftDerivation_X, natShift_C, natShift_ofNat, smul_eq_mul]
  ring

private lemma iterate_natShift_gardnerSym3P0_3 {R : Type*} [CommRing R] (α β : R) :
    (⇑(natShiftDerivation R))^[3] (gardnerSym3P0 α β) = gardnerSym3Q3 α β := by
  let P2a : MvPolynomial ℕ R :=
    10 * C α ^ 2 * X 0 * X 1 ^ 2 + 5 * C α ^ 2 * X 0 ^ 2 * X 2 +
      30 * C α * C β * X 0 ^ 2 * X 1 ^ 2 + 10 * C α * C β * X 0 ^ 3 * X 2 +
      20 * C β ^ 2 * X 0 ^ 3 * X 1 ^ 2 + 5 * C β ^ 2 * X 0 ^ 4 * X 2
  let P2b : MvPolynomial ℕ R :=
    70 * C β * X 1 ^ 2 * X 2 + 20 * C α * X 2 ^ 2 + 30 * C α * X 1 * X 3 +
      40 * C β * X 0 * X 2 ^ 2 + 60 * C β * X 0 * X 1 * X 3 +
      10 * C α * X 0 * X 4 + 10 * C β * X 0 ^ 2 * X 4
  have hP1_split : gardnerSym3P1 α β = P2a + P2b := by dsimp [gardnerSym3P1, P2a, P2b]; ring
  let Q2a : MvPolynomial ℕ R :=
    10 * C α ^ 2 * X 1 ^ 3 + 30 * C α ^ 2 * X 0 * X 1 * X 2 +
      5 * C α ^ 2 * X 0 ^ 2 * X 3 + 60 * C α * C β * X 0 * X 1 ^ 3 +
      90 * C α * C β * X 0 ^ 2 * X 1 * X 2 + 10 * C α * C β * X 0 ^ 3 * X 3 +
      60 * C β ^ 2 * X 0 ^ 2 * X 1 ^ 3 + 60 * C β ^ 2 * X 0 ^ 3 * X 1 * X 2 +
      5 * C β ^ 2 * X 0 ^ 4 * X 3
  let Q2b : MvPolynomial ℕ R :=
    180 * C β * X 1 * X 2 ^ 2 + 130 * C β * X 1 ^ 2 * X 3 + 70 * C α * X 2 * X 3 +
      40 * C α * X 1 * X 4 + 140 * C β * X 0 * X 2 * X 3 + 80 * C β * X 0 * X 1 * X 4 +
      10 * C α * X 0 * X 5 + 10 * C β * X 0 ^ 2 * X 5
  have hdP2a : natShiftDerivation R P2a = Q2a := by
    simp only [P2a, Q2a, map_add, Derivation.leibniz, Derivation.leibniz_pow, natShiftDerivation_X,
      natShift_C, natShift_ofNat, smul_eq_mul]
    ring
  have hdP2b : natShiftDerivation R P2b = Q2b := by
    simp only [P2b, Q2b, map_add, Derivation.leibniz, Derivation.leibniz_pow, natShiftDerivation_X,
      natShift_C, natShift_ofNat, smul_eq_mul]
    ring
  have hdQ2 : natShiftDerivation R (Q2a + Q2b) = gardnerSym3Q3 α β := by
    simp only [Q2a, Q2b, gardnerSym3Q3, map_add, Derivation.leibniz, Derivation.leibniz_pow,
      natShiftDerivation_X, natShift_C, natShift_ofNat, smul_eq_mul]
    ring
  change natShiftDerivation R (natShiftDerivation R (natShiftDerivation R (gardnerSym3P0 α β))) = _
  rw [natShift_gardnerSym3P0, hP1_split, map_add, hdP2a, hdP2b, hdQ2]

private lemma gardnerSym3_int_identity {R : Type*} [CommRing R] (α β : R) :
    evolutionDeriv (gardnerF α β) (gardnerSym3P0 α β) +
      6 * (⇑(natShiftDerivation R))^[5] (gardnerF α β) +
      ((C α + 2 * C β * X 0) * X 1 * (gardnerSym3P0 α β + 6 * X 5) +
        (C α * X 0 + C β * X 0 ^ 2) * (gardnerSym3P1 α β + 6 * X 6) +
        (gardnerSym3Q3 α β + 6 * X 8)) = 0 := by
  have hev : evolutionDeriv (gardnerF α β) (gardnerSym3P0 α β) =
      (10 * C α ^ 2 * X 0 * X 1 + 30 * C α * C β * X 0 ^ 2 * X 1 +
          20 * C β ^ 2 * X 0 ^ 3 * X 1 + 40 * C β * X 1 * X 2 +
          10 * C α * X 3 + 20 * C β * X 0 * X 3) * gardnerF α β +
        (5 * C α ^ 2 * X 0 ^ 2 + 10 * C α * C β * X 0 ^ 3 + 5 * C β ^ 2 * X 0 ^ 4 +
          30 * C β * X 1 ^ 2 + 20 * C α * X 2 + 40 * C β * X 0 * X 2) *
            natShiftDerivation R (gardnerF α β) +
        (20 * C α * X 1 + 40 * C β * X 0 * X 1) * (⇑(natShiftDerivation R))^[2] (gardnerF α β) +
        (10 * C α * X 0 + 10 * C β * X 0 ^ 2) * (⇑(natShiftDerivation R))^[3] (gardnerF α β) := by
    simp only [gardnerSym3P0, map_add, Derivation.leibniz, Derivation.leibniz_pow, evolutionDeriv_X,
      evo_C, evo_ofNat, Function.iterate_zero, Function.iterate_one, id_eq, smul_eq_mul]
    ring
  rw [hev, iterate_natShift_gardnerF_5, iterate_natShift_gardnerF_3, iterate_natShift_gardnerF_2,
    natShiftDerivation_gardnerF, gardnerF_def]
  dsimp only [gardnerSym3P0, gardnerSym3P1, gardnerSym3Q3]
  ring

/-- $G^{(3)}$ is a generalized symmetry of the Gardner equation. -/
theorem isGeneralizedSymmetry_gardnerSym3 {R : Type*} [CommRing R] [Algebra ℚ R] (α β : R) :
    IsGeneralizedSymmetry (gardnerF α β) (gardnerSym3 α β) := by
  rw [isGeneralizedSymmetry_iff, frechetDeriv_def]
  set s6 : MvPolynomial ℕ R := C (algebraMap ℚ R (1 / 6))
  have hs6 : (6 : MvPolynomial ℕ R) * s6 = 1 := ratCast_C_mul_six
  have h56 : C (algebraMap ℚ R (5 / 6)) = 5 * s6 := by
    rw [show (5 / 6 : ℚ) = 5 * (1 / 6) by norm_num, map_mul, map_ofNat, map_mul, map_ofNat]
  have h53 : C (algebraMap ℚ R (5 / 3)) = 10 * s6 := by
    rw [show (5 / 3 : ℚ) = 10 * (1 / 6) by norm_num, map_mul, map_ofNat, map_mul, map_ofNat]
  have h103 : C (algebraMap ℚ R (10 / 3)) = 20 * s6 := by
    rw [show (10 / 3 : ℚ) = 20 * (1 / 6) by norm_num, map_mul, map_ofNat, map_mul, map_ofNat]
  have h203 : C (algebraMap ℚ R (20 / 3)) = 40 * s6 := by
    rw [show (20 / 3 : ℚ) = 40 * (1 / 6) by norm_num, map_mul, map_ofNat, map_mul, map_ofNat]
  have hG3_eq : gardnerSym3 α β = s6 * gardnerSym3P0 α β + X 5 := by
    rw [gardnerSym3_def]
    simp only [gardnerSym3P0, map_mul, map_pow, h56, h53, h103, h203]
    ring
  have hdG3_1 : natShiftDerivation R (gardnerSym3 α β) = s6 * gardnerSym3P1 α β + X 6 := by
    rw [hG3_eq, map_add, natShift_C_mul, natShift_gardnerSym3P0, natShiftDerivation_X]
  have hdG3_3 : (⇑(natShiftDerivation R))^[3] (gardnerSym3 α β) = s6 * gardnerSym3Q3 α β + X 8 := by
    rw [hG3_eq, iterate_natShift_add]
    have hsm : (⇑(natShiftDerivation R))^[3] (s6 * gardnerSym3P0 α β) =
        s6 * (⇑(natShiftDerivation R))^[3] (gardnerSym3P0 α β) := by
      change natShiftDerivation R (natShiftDerivation R
        (natShiftDerivation R (s6 * gardnerSym3P0 α β))) = _
      rw [natShift_C_mul, natShift_C_mul, natShift_C_mul]
      rfl
    have hx5 : (⇑(natShiftDerivation R))^[3] (X 5 : MvPolynomial ℕ R) = X 8 := by
      change natShiftDerivation R (natShiftDerivation R (natShiftDerivation R (X 5))) = _
      rw [natShiftDerivation_X, natShiftDerivation_X, natShiftDerivation_X]
    rw [hsm, iterate_natShift_gardnerSym3P0_3, hx5]
  have hLHS : evolutionDeriv (gardnerF α β) (gardnerSym3 α β) =
      s6 * evolutionDeriv (gardnerF α β) (gardnerSym3P0 α β) +
        (⇑(natShiftDerivation R))^[5] (gardnerF α β) := by
    rw [hG3_eq, map_add, evo_C_mul, evolutionDeriv_X]
  have hRHS : evolutionDeriv (gardnerSym3 α β) (gardnerF α β) =
      -((C α + 2 * C β * X 0) * X 1 * gardnerSym3 α β +
        (C α * X 0 + C β * X 0 ^ 2) * natShiftDerivation R (gardnerSym3 α β) +
        (⇑(natShiftDerivation R))^[3] (gardnerSym3 α β)) := by
    simp only [gardnerF_def, map_neg, map_add, Derivation.leibniz, Derivation.leibniz_pow,
      evolutionDeriv_X, evo_C, Function.iterate_zero, Function.iterate_one, id_eq, smul_eq_mul]
    ring
  rw [hLHS, hRHS, hdG3_1, hdG3_3, hG3_eq]
  set E0 := evolutionDeriv (gardnerF α β) (gardnerSym3P0 α β)
  set F5 := (⇑(natShiftDerivation R))^[5] (gardnerF α β)
  set P0 := gardnerSym3P0 α β
  set P1 := gardnerSym3P1 α β
  set Q3 := gardnerSym3Q3 α β
  have hpoly : E0 + 6 * F5 + ((C α + 2 * C β * X 0) * X 1 * (P0 + 6 * X 5) +
      (C α * X 0 + C β * X 0 ^ 2) * (P1 + 6 * X 6) + (Q3 + 6 * X 8)) = 0 :=
    gardnerSym3_int_identity α β
  have h6diff : (6 : MvPolynomial ℕ R) *
      (s6 * E0 + F5 - -((C α + 2 * C β * X 0) * X 1 * (s6 * P0 + X 5) +
        (C α * X 0 + C β * X 0 ^ 2) * (s6 * P1 + X 6) + (s6 * Q3 + X 8))) = 0 := by
    linear_combination hpoly +
      (E0 + (C α + 2 * C β * X 0) * X 1 * P0 + (C α * X 0 + C β * X 0 ^ 2) * P1 + Q3) * hs6
  exact sub_eq_zero.mp (by
    calc _ = (s6 * 6) * _ := by rw [mul_comm s6 6, hs6, one_mul]
      _ = s6 * (6 * _) := by rw [mul_assoc]
      _ = 0 := by rw [h6diff, mul_zero])

/-- Reciprocity of the fifth-order symmetry flow: $G^{(2)}$ is a generalized symmetry of the
fifth-order evolution equation $u_t + G^{(3)} = 0$. -/
theorem isGeneralizedSymmetry_neg_gardnerSym3_gardnerSym2 {R : Type*} [CommRing R] [Algebra ℚ R]
    (α β : R) :
    IsGeneralizedSymmetry (-gardnerSym3 α β) (gardnerSym2 α β) := by
  have h := (isGeneralizedSymmetry_gardnerSym3 α β).symm
  rw [gardnerF_eq_neg_gardnerSym2] at h
  have h2 := ((h.neg).symm).neg.symm
  rwa [neg_neg] at h2

end ExplicitSymmetries

/-! ### 3. Derivation of $G^{(3)}$ from the 27-parameter candidate ansatz (Section 6) -/

section CandidateSym3

/-- The 27-parameter rank-6 candidate symmetry, where `c 0` corresponds to $c_1$ through
`c 26` corresponding to $c_{27}$. -/
noncomputable def candidateSym3 {R : Type*} [CommRing R] (α : R) (c : Fin 27 → R) :
    MvPolynomial ℕ R :=
  C (c 0) * X 0 ^ 6 + C (α * c 1) * X 0 ^ 5 + C (α ^ 2 * c 2) * X 0 ^ 4 +
    C (α ^ 3 * c 3) * X 0 ^ 3 + C (α ^ 4 * c 4) * X 0 ^ 2 + C (α ^ 5 * c 5) * X 0 +
    C (c 6) * X 0 ^ 4 * X 1 + C (α * c 7) * X 0 ^ 3 * X 1 +
    C (α ^ 2 * c 8) * X 0 ^ 2 * X 1 + C (α ^ 3 * c 9) * X 0 * X 1 +
    C (c 10) * X 0 ^ 2 * X 1 ^ 2 + C (c 11) * X 0 ^ 3 * X 2 +
    C (α * c 12) * X 0 * X 1 ^ 2 + C (α * c 13) * X 0 ^ 2 * X 2 +
    C (α ^ 2 * c 14) * X 1 ^ 2 + C (α ^ 2 * c 15) * X 0 * X 2 +
    C (α ^ 3 * c 16) * X 2 + C (c 17) * X 1 ^ 3 + C (c 18) * X 0 * X 1 * X 2 +
    C (c 19) * X 0 ^ 2 * X 3 + C (α * c 20) * X 1 * X 2 + C (α * c 21) * X 0 * X 3 +
    C (c 22) * X 2 ^ 2 + C (c 23) * X 1 * X 3 + C (c 24) * X 0 * X 4 +
    C (α * c 25) * X 4 + C (c 26) * X 5

/-- Definitional characterization of `candidateSym3`. -/
lemma candidateSym3_def {R : Type*} [CommRing R] (α : R) (c : Fin 27 → R) :
    candidateSym3 α c =
      C (c 0) * X 0 ^ 6 + C (α * c 1) * X 0 ^ 5 + C (α ^ 2 * c 2) * X 0 ^ 4 +
        C (α ^ 3 * c 3) * X 0 ^ 3 + C (α ^ 4 * c 4) * X 0 ^ 2 + C (α ^ 5 * c 5) * X 0 +
        C (c 6) * X 0 ^ 4 * X 1 + C (α * c 7) * X 0 ^ 3 * X 1 +
        C (α ^ 2 * c 8) * X 0 ^ 2 * X 1 + C (α ^ 3 * c 9) * X 0 * X 1 +
        C (c 10) * X 0 ^ 2 * X 1 ^ 2 + C (c 11) * X 0 ^ 3 * X 2 +
        C (α * c 12) * X 0 * X 1 ^ 2 + C (α * c 13) * X 0 ^ 2 * X 2 +
        C (α ^ 2 * c 14) * X 1 ^ 2 + C (α ^ 2 * c 15) * X 0 * X 2 +
        C (α ^ 3 * c 16) * X 2 + C (c 17) * X 1 ^ 3 + C (c 18) * X 0 * X 1 * X 2 +
        C (c 19) * X 0 ^ 2 * X 3 + C (α * c 20) * X 1 * X 2 + C (α * c 21) * X 0 * X 3 +
        C (c 22) * X 2 ^ 2 + C (c 23) * X 1 * X 3 + C (c 24) * X 0 * X 4 +
        C (α * c 25) * X 4 + C (c 26) * X 5 := by
  rfl

private noncomputable def symRes {R : Type*} [CommRing R] (F G : MvPolynomial ℕ R) :
    MvPolynomial ℕ R :=
  evolutionDeriv F G - frechetDeriv F G

private lemma symRes_add {R : Type*} [CommRing R] (F G₁ G₂ : MvPolynomial ℕ R) :
    symRes F (G₁ + G₂) = symRes F G₁ + symRes F G₂ := by
  simp only [symRes, map_add, frechetDeriv_eq_sum_vars]
  have hsum : (∑ k ∈ F.vars, pderiv k F * (⇑(natShiftDerivation R))^[k] (G₁ + G₂)) =
      (∑ k ∈ F.vars, pderiv k F * (⇑(natShiftDerivation R))^[k] G₁) +
        (∑ k ∈ F.vars, pderiv k F * (⇑(natShiftDerivation R))^[k] G₂) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [iterate_natShift_add, mul_add]
  rw [hsum]
  ring

private lemma symRes_gardnerF_eq {R : Type*} [CommRing R] (α β : R) (G : MvPolynomial ℕ R) :
    symRes (gardnerF α β) G =
      evolutionDeriv (gardnerF α β) G +
        ((C α + 2 * C β * X 0) * X 1 * G +
          (C α * X 0 + C β * X 0 ^ 2) * natShiftDerivation R G +
          (⇑(natShiftDerivation R))^[3] G) := by
  rw [symRes, frechetDeriv_def]
  have hRHS : evolutionDeriv G (gardnerF α β) =
      -((C α + 2 * C β * X 0) * X 1 * G +
        (C α * X 0 + C β * X 0 ^ 2) * natShiftDerivation R G +
        (⇑(natShiftDerivation R))^[3] G) := by
    simp only [gardnerF_def, map_neg, map_add, Derivation.leibniz, Derivation.leibniz_pow,
      evolutionDeriv_X, evo_C, Function.iterate_zero, Function.iterate_one, id_eq, smul_eq_mul]
    ring
  rw [hRHS, sub_neg_eq_add]

private def candidateSym3ResList {R : Type*} [CommRing R] (α β : R) (c : Fin 27 → R) :
    List (Jet7 × R) :=
  [ (⟨1, 1, 0, 0, 0, 0, 0⟩, α ^ 6 * c 5),
    (⟨1, 1, 1, 0, 0, 0, 0⟩, -4 * α ^ 3 * β * c 16 - 2 * α ^ 3 * c 15 + 18 * α ^ 3 * c 3),
    (⟨1, 1, 2, 0, 0, 0, 0⟩, -10 * β * c 22 - 6 * β * c 23 - 30 * β * c 24 +
      24 * c 10 + 18 * c 11),
    (⟨1, 1, 0, 1, 0, 0, 0⟩, -3 * α ^ 2 * c 21 + 6 * α ^ 2 * c 8),
    (⟨1, 1, 0, 0, 1, 0, 0⟩, -8 * α * β * c 25 + 6 * α * c 13 - 4 * α * c 24),
    (⟨1, 1, 0, 0, 0, 1, 0⟩, -10 * β * c 26 + 6 * c 19),
    (⟨1, 2, 1, 0, 0, 0, 0⟩, -6 * α * β * c 20 - 12 * α * β * c 21 - 3 * α * c 18 +
      36 * α * c 7),
    (⟨1, 2, 0, 1, 0, 0, 0⟩, -8 * β * c 23 - 20 * β * c 24 + 12 * c 10 + 18 * c 11),
    (⟨1, 3, 0, 0, 0, 0, 0⟩, -2 * α ^ 2 * β * c 14 - 2 * α ^ 2 * β * c 15 - α ^ 2 * c 12 +
      24 * α ^ 2 * c 2),
    (⟨1, 4, 0, 0, 0, 0, 0⟩, -4 * β * c 17 - 2 * β * c 18 + 24 * c 6),
    (⟨1, 0, 1, 1, 0, 0, 0⟩, -20 * α * β * c 25 + 6 * α * c 12 + 6 * α * c 13 - 10 * α * c 24),
    (⟨1, 0, 1, 0, 1, 0, 0⟩, -30 * β * c 26 + 3 * c 18 + 6 * c 19),
    (⟨1, 0, 2, 0, 0, 0, 0⟩, -3 * α ^ 2 * c 21 + 6 * α ^ 2 * c 8),
    (⟨1, 0, 0, 2, 0, 0, 0⟩, -20 * β * c 26 + 3 * c 18),
    (⟨2, 1, 0, 0, 0, 0, 0⟩, 2 * α ^ 5 * β * c 5 + α ^ 5 * c 4),
    (⟨2, 1, 1, 0, 0, 0, 0⟩, -4 * α ^ 2 * β * c 15 - 2 * α ^ 2 * c 13 + 36 * α ^ 2 * c 2),
    (⟨2, 1, 0, 1, 0, 0, 0⟩, -6 * α * β * c 21 - 3 * α * c 19 + 9 * α * c 7),
    (⟨2, 1, 0, 0, 1, 0, 0⟩, -8 * β * c 24 + 9 * c 11),
    (⟨2, 2, 1, 0, 0, 0, 0⟩, -6 * β * c 18 - 12 * β * c 19 + 72 * c 6),
    (⟨2, 3, 0, 0, 0, 0, 0⟩, -2 * α * β * c 12 - 2 * α * β * c 13 + 60 * α * c 1 - α * c 10),
    (⟨2, 0, 1, 1, 0, 0, 0⟩, -20 * β * c 24 + 6 * c 10 + 9 * c 11),
    (⟨2, 0, 2, 0, 0, 0, 0⟩, -6 * α * β * c 21 - 3 * α * c 19 + 9 * α * c 7),
    (⟨3, 1, 0, 0, 0, 0, 0⟩, 2 * α ^ 4 * β * c 4 + α ^ 4 * c 3),
    (⟨3, 1, 1, 0, 0, 0, 0⟩, -4 * α * β * c 13 + 60 * α * c 1 - 2 * α * c 11),
    (⟨3, 1, 0, 1, 0, 0, 0⟩, -6 * β * c 19 + 12 * c 6),
    (⟨3, 3, 0, 0, 0, 0, 0⟩, -2 * β * c 10 - 2 * β * c 11 + 120 * c 0),
    (⟨3, 0, 2, 0, 0, 0, 0⟩, -6 * β * c 19 + 12 * c 6),
    (⟨4, 1, 0, 0, 0, 0, 0⟩, 2 * α ^ 3 * β * c 3 + α ^ 3 * c 2),
    (⟨4, 1, 1, 0, 0, 0, 0⟩, -4 * β * c 11 + 90 * c 0),
    (⟨5, 1, 0, 0, 0, 0, 0⟩, 2 * α ^ 2 * β * c 2 + α ^ 2 * c 1),
    (⟨6, 1, 0, 0, 0, 0, 0⟩, 2 * α * β * c 1 + α * c 0),
    (⟨7, 1, 0, 0, 0, 0, 0⟩, 2 * β * c 0),
    (⟨0, 1, 1, 0, 0, 0, 0⟩, -2 * α ^ 4 * c 16 + 6 * α ^ 4 * c 4),
    (⟨0, 1, 1, 1, 0, 0, 0⟩, -120 * β * c 26 + 18 * c 17 + 12 * c 18 + 6 * c 19),
    (⟨0, 1, 2, 0, 0, 0, 0⟩, -30 * α * β * c 25 + 12 * α * c 12 + 6 * α * c 13 -
      5 * α * c 22 - 3 * α * c 23),
    (⟨0, 1, 0, 1, 0, 0, 0⟩, 3 * α ^ 3 * c 9),
    (⟨0, 1, 0, 0, 1, 0, 0⟩, 3 * α ^ 2 * c 15 - 4 * α ^ 2 * c 25),
    (⟨0, 1, 0, 0, 0, 1, 0⟩, 3 * α * c 21 - 5 * α * c 26),
    (⟨0, 1, 0, 0, 0, 0, 1⟩, 3 * c 24),
    (⟨0, 2, 1, 0, 0, 0, 0⟩, -3 * α ^ 2 * c 20 + 12 * α ^ 2 * c 8),
    (⟨0, 2, 0, 1, 0, 0, 0⟩, -20 * α * β * c 25 + 6 * α * c 12 + 6 * α * c 13 - 4 * α * c 23),
    (⟨0, 2, 0, 0, 1, 0, 0⟩, -30 * β * c 26 + 3 * c 18 + 6 * c 19),
    (⟨0, 3, 0, 0, 0, 0, 0⟩, -2 * α ^ 3 * β * c 16 - α ^ 3 * c 14 + 6 * α ^ 3 * c 3),
    (⟨0, 3, 1, 0, 0, 0, 0⟩, -4 * β * c 22 - 12 * β * c 23 + 18 * c 10 + 6 * c 11),
    (⟨0, 4, 0, 0, 0, 0, 0⟩, -2 * α * β * c 20 - 2 * α * c 17 + 6 * α * c 7),
    (⟨0, 0, 1, 1, 0, 0, 0⟩, 6 * α ^ 2 * c 14 + 3 * α ^ 2 * c 15 - 10 * α ^ 2 * c 25),
    (⟨0, 0, 1, 0, 1, 0, 0⟩, 3 * α * c 20 + 3 * α * c 21 - 15 * α * c 26),
    (⟨0, 0, 1, 0, 0, 1, 0⟩, 3 * c 23 + 3 * c 24),
    (⟨0, 0, 2, 0, 0, 0, 0⟩, 3 * α ^ 3 * c 9),
    (⟨0, 0, 3, 0, 0, 0, 0⟩, -30 * β * c 26 + 6 * c 17 + 3 * c 18),
    (⟨0, 0, 0, 1, 1, 0, 0⟩, 6 * c 22 + 3 * c 23),
    (⟨0, 0, 0, 2, 0, 0, 0⟩, 3 * α * c 20 - 10 * α * c 26) ]

private lemma symRes_C_mul {R : Type*} [CommRing R] (α β c : R) (P : MvPolynomial ℕ R) :
    symRes (gardnerF α β) (C c * P) = C c * symRes (gardnerF α β) P := by
  have hd3 : (⇑(natShiftDerivation R))^[3] (C c * P) =
      C c * (⇑(natShiftDerivation R))^[3] P := by
    change natShiftDerivation R (natShiftDerivation R (natShiftDerivation R (C c * P))) =
      C c * natShiftDerivation R (natShiftDerivation R (natShiftDerivation R P))
    rw [natShift_C_mul, natShift_C_mul, natShift_C_mul]
  rw [symRes_gardnerF_eq, symRes_gardnerF_eq, evo_C_mul, natShift_C_mul, hd3]
  ring

private lemma symRes_monom {R : Type*} [CommRing R] (α β : R) (P : MvPolynomial ℕ R) :
    symRes (gardnerF α β) P =
      evolutionDeriv (gardnerF α β) P +
        ((C α + 2 * C β * X 0) * X 1 * P +
          (C α * X 0 + C β * X 0 ^ 2) * natShiftDerivation R P +
          natShiftDerivation R (natShiftDerivation R (natShiftDerivation R P))) := by
  rw [symRes_gardnerF_eq]
  rfl

private lemma symRes_candidateSym3_g1 {R : Type*} [CommRing R] (α β : R) (c : Fin 27 → R) :
    symRes (gardnerF α β)
      (C (c 0) * X 0 ^ 6 + C (α * c 1) * X 0 ^ 5 + C (α ^ 2 * c 2) * X 0 ^ 4 +
        C (α ^ 3 * c 3) * X 0 ^ 3 + C (α ^ 4 * c 4) * X 0 ^ 2 + C (α ^ 5 * c 5) * X 0) =
      C (α ^ 6 * c 5) * X 0 * X 1 + C (2 * α ^ 5 * β * c 5 + α ^ 5 * c 4) * X 0 ^ 2 * X 1 +
        C (2 * α ^ 4 * β * c 4 + α ^ 4 * c 3) * X 0 ^ 3 * X 1 +
        C (2 * α ^ 3 * β * c 3 + α ^ 3 * c 2) * X 0 ^ 4 * X 1 +
        C (2 * α ^ 2 * β * c 2 + α ^ 2 * c 1) * X 0 ^ 5 * X 1 +
        C (2 * α * β * c 1 + α * c 0) * X 0 ^ 6 * X 1 + C (2 * β * c 0) * X 0 ^ 7 * X 1 +
        C (6 * α ^ 4 * c 4) * X 1 * X 2 + C (18 * α ^ 3 * c 3) * X 0 * X 1 * X 2 +
        C (36 * α ^ 2 * c 2) * X 0 ^ 2 * X 1 * X 2 + C (60 * α * c 1) * X 0 ^ 3 * X 1 * X 2 +
        C (90 * c 0) * X 0 ^ 4 * X 1 * X 2 + C (6 * α ^ 3 * c 3) * X 1 ^ 3 +
        C (24 * α ^ 2 * c 2) * X 0 * X 1 ^ 3 + C (60 * α * c 1) * X 0 ^ 2 * X 1 ^ 3 +
        C (120 * c 0) * X 0 ^ 3 * X 1 ^ 3 := by
  simp only [symRes_add, symRes_C_mul]
  simp only [symRes_monom, Derivation.leibniz_pow, Derivation.leibniz, evolutionDeriv_X,
    natShiftDerivation_X, map_add, map_nsmul, smul_eq_mul, Function.iterate_zero, id_eq]
  rw [gardnerF_def]
  simp only [map_mul, map_pow, map_ofNat]
  ring

private lemma symRes_candidateSym3_g2 {R : Type*} [CommRing R] (α β : R) (c : Fin 27 → R) :
    symRes (gardnerF α β)
      (C (c 6) * X 0 ^ 4 * X 1 + C (α * c 7) * X 0 ^ 3 * X 1 +
        C (α ^ 2 * c 8) * X 0 ^ 2 * X 1 + C (α ^ 3 * c 9) * X 0 * X 1) =
      C (3 * α ^ 3 * c 9) * (X 1 * X 3 + X 2 ^ 2) +
        C (α ^ 2 * c 8) * (12 * X 1 ^ 2 * X 2 + 6 * X 0 * X 1 * X 3 + 6 * X 0 * X 2 ^ 2) +
        C (α * c 7) * (6 * X 1 ^ 4 + 36 * X 0 * X 1 ^ 2 * X 2 +
          9 * X 0 ^ 2 * X 1 * X 3 + 9 * X 0 ^ 2 * X 2 ^ 2) +
        C (c 6) * (24 * X 0 * X 1 ^ 4 + 72 * X 0 ^ 2 * X 1 ^ 2 * X 2 +
          12 * X 0 ^ 3 * X 1 * X 3 + 12 * X 0 ^ 3 * X 2 ^ 2) := by
  simp only [symRes_add, mul_assoc, symRes_C_mul]
  simp only [symRes_monom, Derivation.leibniz_pow, Derivation.leibniz, evolutionDeriv_X,
    natShiftDerivation_X, map_add, map_nsmul, smul_eq_mul, Function.iterate_zero,
    Function.iterate_one, id_eq]
  rw [natShiftDerivation_gardnerF, gardnerF_def]
  simp only [map_mul, map_pow, map_ofNat]
  ring

private lemma symRes_candidateSym3_g3a {R : Type*} [CommRing R] (α β : R) (c : Fin 27 → R) :
    symRes (gardnerF α β)
      (C (c 10) * X 0 ^ 2 * X 1 ^ 2 + C (c 11) * X 0 ^ 3 * X 2 +
        C (α * c 12) * X 0 * X 1 ^ 2 + C (α * c 13) * X 0 ^ 2 * X 2) =
      C (c 10) * (-2 * C β * X 0 ^ 3 * X 1 ^ 3 - C α * X 0 ^ 2 * X 1 ^ 3 +
          18 * X 1 ^ 3 * X 2 + 24 * X 0 * X 1 * X 2 ^ 2 + 12 * X 0 * X 1 ^ 2 * X 3 +
          6 * X 0 ^ 2 * X 2 * X 3) +
        C (c 11) * (-2 * C β * X 0 ^ 3 * X 1 ^ 3 - 4 * C β * X 0 ^ 4 * X 1 * X 2 -
          2 * C α * X 0 ^ 3 * X 1 * X 2 + 6 * X 1 ^ 3 * X 2 + 18 * X 0 * X 1 * X 2 ^ 2 +
          18 * X 0 * X 1 ^ 2 * X 3 + 9 * X 0 ^ 2 * X 2 * X 3 + 9 * X 0 ^ 2 * X 1 * X 4) +
        C (α * c 12) * (-2 * C β * X 0 ^ 2 * X 1 ^ 3 - C α * X 0 * X 1 ^ 3 +
          12 * X 1 * X 2 ^ 2 + 6 * X 1 ^ 2 * X 3 + 6 * X 0 * X 2 * X 3) +
        C (α * c 13) * (-2 * C β * X 0 ^ 2 * X 1 ^ 3 - 4 * C β * X 0 ^ 3 * X 1 * X 2 -
          2 * C α * X 0 ^ 2 * X 1 * X 2 + 6 * X 1 * X 2 ^ 2 + 6 * X 1 ^ 2 * X 3 +
          6 * X 0 * X 2 * X 3 + 6 * X 0 * X 1 * X 4) := by
  simp only [symRes_add, mul_assoc, symRes_C_mul]
  simp only [symRes_monom, Derivation.leibniz_pow, Derivation.leibniz, evolutionDeriv_X,
    natShiftDerivation_X, map_add, map_nsmul, smul_eq_mul, Function.iterate_zero,
    Function.iterate_one, id_eq]
  rw [iterate_natShift_gardnerF_2, natShiftDerivation_gardnerF, gardnerF_def]
  simp only [map_mul]
  ring

private lemma symRes_candidateSym3_g3b {R : Type*} [CommRing R] (α β : R) (c : Fin 27 → R) :
    symRes (gardnerF α β)
      (C (α ^ 2 * c 14) * X 1 ^ 2 + C (α ^ 2 * c 15) * X 0 * X 2 + C (α ^ 3 * c 16) * X 2) =
      C (α ^ 2 * c 14) * (-2 * C β * X 0 * X 1 ^ 3 - C α * X 1 ^ 3 + 6 * X 2 * X 3) +
        C (α ^ 2 * c 15) * (-2 * C β * X 0 * X 1 ^ 3 - 4 * C β * X 0 ^ 2 * X 1 * X 2 -
          2 * C α * X 0 * X 1 * X 2 + 3 * X 2 * X 3 + 3 * X 1 * X 4) +
        C (α ^ 3 * c 16) * (-2 * C β * X 1 ^ 3 - 4 * C β * X 0 * X 1 * X 2 -
          2 * C α * X 1 * X 2) := by
  simp only [symRes_add, mul_assoc, symRes_C_mul]
  simp only [symRes_monom, Derivation.leibniz_pow, Derivation.leibniz, evolutionDeriv_X,
    natShiftDerivation_X, map_add, map_nsmul, smul_eq_mul, Function.iterate_zero,
    Function.iterate_one, id_eq]
  rw [iterate_natShift_gardnerF_2, natShiftDerivation_gardnerF, gardnerF_def]
  simp only [map_mul, map_pow]
  ring

private lemma symRes_candidateSym3_g4 {R : Type*} [CommRing R] (α β : R) (c : Fin 27 → R) :
    symRes (gardnerF α β)
      (C (c 17) * X 1 ^ 3 + C (c 18) * X 0 * X 1 * X 2 + C (c 19) * X 0 ^ 2 * X 3 +
        C (α * c 20) * X 1 * X 2 + C (α * c 21) * X 0 * X 3) =
      C (c 17) * (-4 * C β * X 0 * X 1 ^ 4 - 2 * C α * X 1 ^ 4 + 6 * X 2 ^ 3 +
          18 * X 1 * X 2 * X 3) +
        C (c 18) * (-2 * C β * X 0 * X 1 ^ 4 - 6 * C β * X 0 ^ 2 * X 1 ^ 2 * X 2 -
          3 * C α * X 0 * X 1 ^ 2 * X 2 + 3 * X 2 ^ 3 + 12 * X 1 * X 2 * X 3 +
          3 * X 1 ^ 2 * X 4 + 3 * X 0 * X 3 ^ 2 + 3 * X 0 * X 2 * X 4) +
        C (c 19) * (-12 * C β * X 0 ^ 2 * X 1 ^ 2 * X 2 - 6 * C β * X 0 ^ 3 * X 2 ^ 2 -
          6 * C β * X 0 ^ 3 * X 1 * X 3 - 3 * C α * X 0 ^ 2 * X 2 ^ 2 -
          3 * C α * X 0 ^ 2 * X 1 * X 3 + 6 * X 1 * X 2 * X 3 + 6 * X 1 ^ 2 * X 4 +
          6 * X 0 * X 2 * X 4 + 6 * X 0 * X 1 * X 5) +
        C (α * c 20) * (-2 * C β * X 1 ^ 4 - 6 * C β * X 0 * X 1 ^ 2 * X 2 -
          3 * C α * X 1 ^ 2 * X 2 + 3 * X 3 ^ 2 + 3 * X 2 * X 4) +
        C (α * c 21) * (-12 * C β * X 0 * X 1 ^ 2 * X 2 - 6 * C β * X 0 ^ 2 * X 2 ^ 2 -
          6 * C β * X 0 ^ 2 * X 1 * X 3 - 3 * C α * X 0 * X 2 ^ 2 -
          3 * C α * X 0 * X 1 * X 3 + 3 * X 2 * X 4 + 3 * X 1 * X 5) := by
  simp only [symRes_add, mul_assoc, symRes_C_mul]
  simp only [symRes_monom, Derivation.leibniz_pow, Derivation.leibniz, evolutionDeriv_X,
    natShiftDerivation_X, map_add, map_nsmul, smul_eq_mul, Function.iterate_zero,
    Function.iterate_one, id_eq]
  rw [iterate_natShift_gardnerF_3, iterate_natShift_gardnerF_2, natShiftDerivation_gardnerF,
    gardnerF_def]
  simp only [map_mul]
  ring

private lemma symRes_candidateSym3_g5 {R : Type*} [CommRing R] (α β : R) (c : Fin 27 → R) :
    symRes (gardnerF α β)
      (C (c 22) * X 2 ^ 2 + C (c 23) * X 1 * X 3 + C (c 24) * X 0 * X 4 +
        C (α * c 25) * X 4 + C (c 26) * X 5) =
      C (c 22) * (-4 * C β * X 1 ^ 3 * X 2 - 10 * C β * X 0 * X 1 * X 2 ^ 2 -
          5 * C α * X 1 * X 2 ^ 2 + 6 * X 3 * X 4) +
        C (c 23) * (-12 * C β * X 1 ^ 3 * X 2 - 6 * C β * X 0 * X 1 * X 2 ^ 2 -
          8 * C β * X 0 * X 1 ^ 2 * X 3 - 3 * C α * X 1 * X 2 ^ 2 -
          4 * C α * X 1 ^ 2 * X 3 + 3 * X 3 * X 4 + 3 * X 2 * X 5) +
        C (c 24) * (-30 * C β * X 0 * X 1 * X 2 ^ 2 - 20 * C β * X 0 * X 1 ^ 2 * X 3 -
          20 * C β * X 0 ^ 2 * X 2 * X 3 - 8 * C β * X 0 ^ 2 * X 1 * X 4 -
          10 * C α * X 0 * X 2 * X 3 - 4 * C α * X 0 * X 1 * X 4 + 3 * X 2 * X 5 +
          3 * X 1 * X 6) +
        C (α * c 25) * (-30 * C β * X 1 * X 2 ^ 2 - 20 * C β * X 1 ^ 2 * X 3 -
          20 * C β * X 0 * X 2 * X 3 - 8 * C β * X 0 * X 1 * X 4 -
          10 * C α * X 2 * X 3 - 4 * C α * X 1 * X 4) +
        C (c 26) * (-30 * C β * X 2 ^ 3 - 120 * C β * X 1 * X 2 * X 3 -
          30 * C β * X 1 ^ 2 * X 4 - 20 * C β * X 0 * X 3 ^ 2 -
          30 * C β * X 0 * X 2 * X 4 - 10 * C β * X 0 * X 1 * X 5 -
          10 * C α * X 3 ^ 2 - 15 * C α * X 2 * X 4 - 5 * C α * X 1 * X 5) := by
  simp only [symRes_add, mul_assoc, symRes_C_mul]
  simp only [symRes_monom, Derivation.leibniz_pow, Derivation.leibniz, evolutionDeriv_X,
    natShiftDerivation_X, map_add, map_nsmul, smul_eq_mul, Function.iterate_zero,
    Function.iterate_one, id_eq]
  rw [iterate_natShift_gardnerF_5, iterate_natShift_gardnerF_4, iterate_natShift_gardnerF_3,
    iterate_natShift_gardnerF_2, natShiftDerivation_gardnerF, gardnerF_def]
  simp only [map_mul]
  ring

private lemma symRes_candidateSym3_eq {R : Type*} [CommRing R] (α β : R) (c : Fin 27 → R) :
    symRes (gardnerF α β) (candidateSym3 α c) = evalJetList (candidateSym3ResList α β c) := by
  have hsplit : candidateSym3 α c =
      (C (c 0) * X 0 ^ 6 + C (α * c 1) * X 0 ^ 5 + C (α ^ 2 * c 2) * X 0 ^ 4 +
          C (α ^ 3 * c 3) * X 0 ^ 3 + C (α ^ 4 * c 4) * X 0 ^ 2 + C (α ^ 5 * c 5) * X 0) +
        (C (c 6) * X 0 ^ 4 * X 1 + C (α * c 7) * X 0 ^ 3 * X 1 +
          C (α ^ 2 * c 8) * X 0 ^ 2 * X 1 + C (α ^ 3 * c 9) * X 0 * X 1) +
        (C (c 10) * X 0 ^ 2 * X 1 ^ 2 + C (c 11) * X 0 ^ 3 * X 2 +
          C (α * c 12) * X 0 * X 1 ^ 2 + C (α * c 13) * X 0 ^ 2 * X 2) +
        (C (α ^ 2 * c 14) * X 1 ^ 2 + C (α ^ 2 * c 15) * X 0 * X 2 + C (α ^ 3 * c 16) * X 2) +
        (C (c 17) * X 1 ^ 3 + C (c 18) * X 0 * X 1 * X 2 + C (c 19) * X 0 ^ 2 * X 3 +
          C (α * c 20) * X 1 * X 2 + C (α * c 21) * X 0 * X 3) +
        (C (c 22) * X 2 ^ 2 + C (c 23) * X 1 * X 3 + C (c 24) * X 0 * X 4 +
          C (α * c 25) * X 4 + C (c 26) * X 5) := by
    rw [candidateSym3_def]; ring
  rw [hsplit, symRes_add, symRes_add, symRes_add, symRes_add, symRes_add,
    symRes_candidateSym3_g1, symRes_candidateSym3_g2, symRes_candidateSym3_g3a,
    symRes_candidateSym3_g3b, symRes_candidateSym3_g4, symRes_candidateSym3_g5]
  simp only [evalJetList, candidateSym3ResList, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, monomial_jet7, map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat]
  ring

private lemma coeff_symRes_candidateSym3 {R : Type*} [CommRing R] (α β : R) (c : Fin 27 → R)
    (w : Jet7) :
    (evolutionDeriv (gardnerF α β) (candidateSym3 α c) -
      frechetDeriv (gardnerF α β) (candidateSym3 α c)).coeff w.toFinsupp =
      (((candidateSym3ResList α β c).filter fun p ↦ decide (p.1 = w)).map Prod.snd).sum := by
  change (symRes (gardnerF α β) (candidateSym3 α c)).coeff w.toFinsupp = _
  rw [symRes_candidateSym3_eq, coeff_evalJetList]

/-- Coefficient of $u u_x u_{5x}$ in the symmetry residual $D_t G - F'[G]$ for the
27-parameter rank-6 candidate symmetry, yielding $2(3 c_{20} - 5 \beta c_{27})$. -/
theorem coeff_symResidual_candidateSym3_u_ux_u5x {R : Type*} [CommRing R] (α β : R)
    (c : Fin 27 → R) :
    (evolutionDeriv (gardnerF α β) (candidateSym3 α c) -
      frechetDeriv (gardnerF α β) (candidateSym3 α c)).coeff
        (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 5 1) =
      2 * (3 * c 19 - 5 * β * c 26) := by
  have h := coeff_symRes_candidateSym3 α β c ⟨1, 1, 0, 0, 0, 1, 0⟩
  have hm : (⟨1, 1, 0, 0, 0, 1, 0⟩ : Jet7).toFinsupp =
      Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 5 1 := by
    simp [Jet7.toFinsupp]
  have hrhs :
      (((candidateSym3ResList α β c).filter fun p ↦
        decide (p.1 = ⟨1, 1, 0, 0, 0, 1, 0⟩)).map Prod.snd).sum =
        (-10 * β * c 26 + 6 * c 19) + 0 := rfl
  rw [hm, hrhs] at h; rw [h]; ring

/-- Coefficient of $u_x u_{5x}$ in the symmetry residual $D_t G - F'[G]$ for the 27-parameter
rank-6 candidate symmetry, yielding $\alpha(3 c_{22} - 5 c_{27})$. -/
theorem coeff_symResidual_candidateSym3_ux_u5x {R : Type*} [CommRing R] (α β : R)
    (c : Fin 27 → R) :
    (evolutionDeriv (gardnerF α β) (candidateSym3 α c) -
      frechetDeriv (gardnerF α β) (candidateSym3 α c)).coeff
        (Finsupp.single 1 1 + Finsupp.single 5 1) =
      α * (3 * c 21 - 5 * c 26) := by
  have h := coeff_symRes_candidateSym3 α β c ⟨0, 1, 0, 0, 0, 1, 0⟩
  have hm : (⟨0, 1, 0, 0, 0, 1, 0⟩ : Jet7).toFinsupp =
      Finsupp.single 1 1 + Finsupp.single 5 1 := by
    simp [Jet7.toFinsupp]
  have hrhs :
      (((candidateSym3ResList α β c).filter fun p ↦
        decide (p.1 = ⟨0, 1, 0, 0, 0, 1, 0⟩)).map Prod.snd).sum =
        (3 * α * c 21 - 5 * α * c 26) + 0 := rfl
  rw [hm, hrhs] at h; rw [h]; ring

/-- Coefficient of $u u_x^2 u_{xx}$ in the symmetry residual $D_t G - F'[G]$ for the
27-parameter rank-6 candidate symmetry, yielding
$3\alpha(12 c_8 - c_{19} - 2\beta c_{21} - 4\beta c_{22})$. -/
theorem coeff_symResidual_candidateSym3_u_ux2_uxx {R : Type*} [CommRing R] (α β : R)
    (c : Fin 27 → R) :
    (evolutionDeriv (gardnerF α β) (candidateSym3 α c) -
      frechetDeriv (gardnerF α β) (candidateSym3 α c)).coeff
        (Finsupp.single 0 1 + Finsupp.single 1 2 + Finsupp.single 2 1) =
      3 * α * (12 * c 7 - c 18 - 2 * β * c 20 - 4 * β * c 21) := by
  have h := coeff_symRes_candidateSym3 α β c ⟨1, 2, 1, 0, 0, 0, 0⟩
  have hm : (⟨1, 2, 1, 0, 0, 0, 0⟩ : Jet7).toFinsupp =
      Finsupp.single 0 1 + Finsupp.single 1 2 + Finsupp.single 2 1 := by
    simp [Jet7.toFinsupp]
  have hrhs :
      (((candidateSym3ResList α β c).filter fun p ↦
        decide (p.1 = ⟨1, 2, 1, 0, 0, 0, 0⟩)).map Prod.snd).sum =
        (-6 * α * β * c 20 - 12 * α * β * c 21 - 3 * α * c 18 + 36 * α * c 7) + 0 := rfl
  rw [hm, hrhs] at h; rw [h]; ring

/-- Coefficient of $u_x u_{xx} u_{3x}$ in the symmetry residual $D_t G - F'[G]$ for the
27-parameter rank-6 candidate symmetry, yielding
$6(3 c_{18} + 2 c_{19} + c_{20} - 20 \beta c_{27})$. -/
theorem coeff_symResidual_candidateSym3_ux_uxx_u3x {R : Type*} [CommRing R] (α β : R)
    (c : Fin 27 → R) :
    (evolutionDeriv (gardnerF α β) (candidateSym3 α c) -
      frechetDeriv (gardnerF α β) (candidateSym3 α c)).coeff
        (Finsupp.single 1 1 + Finsupp.single 2 1 + Finsupp.single 3 1) =
      6 * (3 * c 17 + 2 * c 18 + c 19 - 20 * β * c 26) := by
  have h := coeff_symRes_candidateSym3 α β c ⟨0, 1, 1, 1, 0, 0, 0⟩
  have hm : (⟨0, 1, 1, 1, 0, 0, 0⟩ : Jet7).toFinsupp =
      Finsupp.single 1 1 + Finsupp.single 2 1 + Finsupp.single 3 1 := by
    simp [Jet7.toFinsupp]
  have hrhs :
      (((candidateSym3ResList α β c).filter fun p ↦
        decide (p.1 = ⟨0, 1, 1, 1, 0, 0, 0⟩)).map Prod.snd).sum =
        (-120 * β * c 26 + 18 * c 17 + 12 * c 18 + 6 * c 19) + 0 := rfl
  rw [hm, hrhs] at h; rw [h]; ring

/-- Complete characterization of the 27-parameter rank-6 candidate symmetry: for $\alpha \ne 0$
over a field of characteristic zero, `candidateSym3 α c` is a generalized symmetry of the
Gardner equation iff the 18 coefficients $c_1, \dots, c_6, c_{10}, \dots, c_{17}, c_{23}, \dots,
c_{26}$ vanish and the remaining 8 are uniquely determined as rational multiples of $c_{27}$
($c_7 = \frac{5}{6}\beta^2 c_{27}$, $c_8 = c_{18} = c_{20} = \frac{5}{3}\beta c_{27}$,
$c_9 = \frac{5}{6}c_{27}$, $c_{19} = \frac{20}{3}\beta c_{27}$,
$c_{21} = \frac{10}{3}c_{27}$, $c_{22} = \frac{5}{3}c_{27}$). -/
theorem isGeneralizedSymmetry_candidateSym3_iff {K : Type*} [Field K] [CharZero K]
    {α β : K} (hα : α ≠ 0) (c : Fin 27 → K) :
    IsGeneralizedSymmetry (gardnerF α β) (candidateSym3 α c) ↔
      (c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0 ∧ c 3 = 0 ∧ c 4 = 0 ∧ c 5 = 0) ∧
      (c 9 = 0 ∧ c 10 = 0 ∧ c 11 = 0 ∧ c 12 = 0 ∧ c 13 = 0 ∧ c 14 = 0 ∧ c 15 = 0 ∧ c 16 = 0) ∧
      (c 22 = 0 ∧ c 23 = 0 ∧ c 24 = 0 ∧ c 25 = 0) ∧
      (c 6 = (5 / 6 : K) * β ^ 2 * c 26 ∧ c 7 = (5 / 3 : K) * β * c 26 ∧
        c 8 = (5 / 6 : K) * c 26 ∧ c 17 = (5 / 3 : K) * β * c 26 ∧
        c 18 = (20 / 3 : K) * β * c 26 ∧ c 19 = (5 / 3 : K) * β * c 26 ∧
        c 20 = (10 / 3 : K) * c 26 ∧ c 21 = (5 / 3 : K) * c 26) := by
  constructor
  · intro hsym
    have hres : evolutionDeriv (gardnerF α β) (candidateSym3 α c) -
        frechetDeriv (gardnerF α β) (candidateSym3 α c) = 0 :=
      sub_eq_zero.mpr (isGeneralizedSymmetry_iff.mp hsym)
    have hcoeff : ∀ w : Jet7,
        (((candidateSym3ResList α β c).filter fun p ↦ decide (p.1 = w)).map Prod.snd).sum = 0 := by
      intro w
      rw [← coeff_symRes_candidateSym3 α β c w, hres]
      rfl
    have h_u_ux : (α ^ 6 * c 5) + 0 = 0 := hcoeff ⟨1, 1, 0, 0, 0, 0, 0⟩
    have h_u2_ux : (2 * α ^ 5 * β * c 5 + α ^ 5 * c 4) + 0 = 0 := hcoeff ⟨2, 1, 0, 0, 0, 0, 0⟩
    have h_u3_ux : (2 * α ^ 4 * β * c 4 + α ^ 4 * c 3) + 0 = 0 := hcoeff ⟨3, 1, 0, 0, 0, 0, 0⟩
    have h_u4_ux : (2 * α ^ 3 * β * c 3 + α ^ 3 * c 2) + 0 = 0 := hcoeff ⟨4, 1, 0, 0, 0, 0, 0⟩
    have h_u5_ux : (2 * α ^ 2 * β * c 2 + α ^ 2 * c 1) + 0 = 0 := hcoeff ⟨5, 1, 0, 0, 0, 0, 0⟩
    have h_u6_ux : (2 * α * β * c 1 + α * c 0) + 0 = 0 := hcoeff ⟨6, 1, 0, 0, 0, 0, 0⟩
    have h_ux_u3x : (3 * α ^ 3 * c 9) + 0 = 0 := hcoeff ⟨0, 1, 0, 1, 0, 0, 0⟩
    have h_ux_u6x : (3 * c 24) + 0 = 0 := hcoeff ⟨0, 1, 0, 0, 0, 0, 1⟩
    have h_uxx_u5x : (3 * c 23 + 3 * c 24) + 0 = 0 := hcoeff ⟨0, 0, 1, 0, 0, 1, 0⟩
    have h_u3x_u4x : (6 * c 22 + 3 * c 23) + 0 = 0 := hcoeff ⟨0, 0, 0, 1, 1, 0, 0⟩
    have h_u2_ux_u4x : (-8 * β * c 24 + 9 * c 11) + 0 = 0 := hcoeff ⟨2, 1, 0, 0, 1, 0, 0⟩
    have h_u2_uxx_u3x : (-20 * β * c 24 + 6 * c 10 + 9 * c 11) + 0 = 0 :=
      hcoeff ⟨2, 0, 1, 1, 0, 0, 0⟩
    have h_ux_uxx : (-2 * α ^ 4 * c 16 + 6 * α ^ 4 * c 4) + 0 = 0 :=
      hcoeff ⟨0, 1, 1, 0, 0, 0, 0⟩
    have h_u_ux_uxx : (-4 * α ^ 3 * β * c 16 - 2 * α ^ 3 * c 15 + 18 * α ^ 3 * c 3) + 0 = 0 :=
      hcoeff ⟨1, 1, 1, 0, 0, 0, 0⟩
    have h_ux_u4x : (3 * α ^ 2 * c 15 - 4 * α ^ 2 * c 25) + 0 = 0 :=
      hcoeff ⟨0, 1, 0, 0, 1, 0, 0⟩
    have h_ux3 : (-2 * α ^ 3 * β * c 16 - α ^ 3 * c 14 + 6 * α ^ 3 * c 3) + 0 = 0 :=
      hcoeff ⟨0, 3, 0, 0, 0, 0, 0⟩
    have h_u2_ux_uxx : (-4 * α ^ 2 * β * c 15 - 2 * α ^ 2 * c 13 + 36 * α ^ 2 * c 2) + 0 = 0 :=
      hcoeff ⟨2, 1, 1, 0, 0, 0, 0⟩
    have h_u_ux3 : (-2 * α ^ 2 * β * c 14 - 2 * α ^ 2 * β * c 15 - α ^ 2 * c 12 +
        24 * α ^ 2 * c 2) + 0 = 0 := hcoeff ⟨1, 3, 0, 0, 0, 0, 0⟩
    have h_u_ux_u5x : (-10 * β * c 26 + 6 * c 19) + 0 = 0 := hcoeff ⟨1, 1, 0, 0, 0, 1, 0⟩
    have h_ux_u5x : (3 * α * c 21 - 5 * α * c 26) + 0 = 0 := hcoeff ⟨0, 1, 0, 0, 0, 1, 0⟩
    have h_u3x2 : (3 * α * c 20 - 10 * α * c 26) + 0 = 0 := hcoeff ⟨0, 0, 0, 2, 0, 0, 0⟩
    have h_u_u3x2 : (-20 * β * c 26 + 3 * c 18) + 0 = 0 := hcoeff ⟨1, 0, 0, 2, 0, 0, 0⟩
    have h_uxx3 : (-30 * β * c 26 + 6 * c 17 + 3 * c 18) + 0 = 0 := hcoeff ⟨0, 0, 3, 0, 0, 0, 0⟩
    have h_u3_ux_u3x : (-6 * β * c 19 + 12 * c 6) + 0 = 0 := hcoeff ⟨3, 1, 0, 1, 0, 0, 0⟩
    have h_u2_ux_u3x : (-6 * α * β * c 21 - 3 * α * c 19 + 9 * α * c 7) + 0 = 0 :=
      hcoeff ⟨2, 1, 0, 1, 0, 0, 0⟩
    have h_u_ux_u3x : (-3 * α ^ 2 * c 21 + 6 * α ^ 2 * c 8) + 0 = 0 :=
      hcoeff ⟨1, 1, 0, 1, 0, 0, 0⟩
    rw [add_zero] at h_u_ux h_u2_ux h_u3_ux h_u4_ux h_u5_ux h_u6_ux h_ux_u3x
    have hc5 : c 5 = 0 := (mul_eq_zero.mp h_u_ux).resolve_left (pow_ne_zero 6 hα)
    have hc4 : c 4 = 0 := by
      rw [hc5, mul_zero, zero_add] at h_u2_ux
      exact (mul_eq_zero.mp h_u2_ux).resolve_left (pow_ne_zero 5 hα)
    have hc3 : c 3 = 0 := by
      rw [hc4, mul_zero, zero_add] at h_u3_ux
      exact (mul_eq_zero.mp h_u3_ux).resolve_left (pow_ne_zero 4 hα)
    have hc2 : c 2 = 0 := by
      rw [hc3, mul_zero, zero_add] at h_u4_ux
      exact (mul_eq_zero.mp h_u4_ux).resolve_left (pow_ne_zero 3 hα)
    have hc1 : c 1 = 0 := by
      rw [hc2, mul_zero, zero_add] at h_u5_ux
      exact (mul_eq_zero.mp h_u5_ux).resolve_left (pow_ne_zero 2 hα)
    have hc0 : c 0 = 0 := by
      rw [hc1, mul_zero, zero_add] at h_u6_ux
      exact (mul_eq_zero.mp h_u6_ux).resolve_left hα
    have hc9 : c 9 = 0 :=
      (mul_eq_zero.mp h_ux_u3x).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 3 hα))
    have hc24 : c 24 = 0 := by linear_combination h_ux_u6x / 3
    have hc23 : c 23 = 0 := by linear_combination h_uxx_u5x / 3 - hc24
    have hc22 : c 22 = 0 := by linear_combination h_u3x_u4x / 6 - hc23 / 2
    have hc11 : c 11 = 0 := by linear_combination h_u2_ux_u4x / 9 + 8 * β * hc24 / 9
    have hc10 : c 10 = 0 := by
      linear_combination h_u2_uxx_u3x / 6 + 20 * β * hc24 / 6 - 3 * hc11 / 2
    have hc16 : c 16 = 0 := by
      rw [hc4] at h_ux_uxx
      have h2 := (mul_eq_zero.mp (show α ^ 4 * (-2 * c 16) = 0 by
        linear_combination h_ux_uxx)).resolve_left (pow_ne_zero 4 hα)
      linear_combination -h2 / 2
    have hc15 : c 15 = 0 := by
      rw [hc16, hc3] at h_u_ux_uxx
      have h2 := (mul_eq_zero.mp (show α ^ 3 * (-2 * c 15) = 0 by
        linear_combination h_u_ux_uxx)).resolve_left (pow_ne_zero 3 hα)
      linear_combination -h2 / 2
    have hc25 : c 25 = 0 := by
      rw [hc15] at h_ux_u4x
      have h2 := (mul_eq_zero.mp (show α ^ 2 * (-4 * c 25) = 0 by
        linear_combination h_ux_u4x)).resolve_left (pow_ne_zero 2 hα)
      linear_combination -h2 / 4
    have hc14 : c 14 = 0 := by
      rw [hc16, hc3] at h_ux3
      have h2 := (mul_eq_zero.mp (show α ^ 3 * (-c 14) = 0 by
        linear_combination h_ux3)).resolve_left (pow_ne_zero 3 hα)
      linear_combination -h2
    have hc13 : c 13 = 0 := by
      rw [hc15, hc2] at h_u2_ux_uxx
      have h2 := (mul_eq_zero.mp (show α ^ 2 * (-2 * c 13) = 0 by
        linear_combination h_u2_ux_uxx)).resolve_left (pow_ne_zero 2 hα)
      linear_combination -h2 / 2
    have hc12 : c 12 = 0 := by
      rw [hc14, hc15, hc2] at h_u_ux3
      have h2 := (mul_eq_zero.mp (show α ^ 2 * (-c 12) = 0 by
        linear_combination h_u_ux3)).resolve_left (pow_ne_zero 2 hα)
      linear_combination -h2
    have hc19 : c 19 = (5 / 3 : K) * β * c 26 := by linear_combination h_u_ux_u5x / 6
    have hc21 : c 21 = (5 / 3 : K) * c 26 := by
      have h2 := (mul_eq_zero.mp (show α * (3 * c 21 - 5 * c 26) = 0 by
        linear_combination h_ux_u5x)).resolve_left hα
      linear_combination h2 / 3
    have hc20 : c 20 = (10 / 3 : K) * c 26 := by
      have h2 := (mul_eq_zero.mp (show α * (3 * c 20 - 10 * c 26) = 0 by
        linear_combination h_u3x2)).resolve_left hα
      linear_combination h2 / 3
    have hc18 : c 18 = (20 / 3 : K) * β * c 26 := by linear_combination h_u_u3x2 / 3
    have hc17 : c 17 = (5 / 3 : K) * β * c 26 := by linear_combination h_uxx3 / 6 - hc18 / 2
    have hc6 : c 6 = (5 / 6 : K) * β ^ 2 * c 26 := by
      linear_combination h_u3_ux_u3x / 12 + β * hc19 / 2
    have hc7 : c 7 = (5 / 3 : K) * β * c 26 := by
      have h2 := (mul_eq_zero.mp (show α * (9 * c 7 - 3 * c 19 - 6 * β * c 21) = 0 by
        linear_combination h_u2_ux_u3x)).resolve_left hα
      linear_combination h2 / 9 + hc19 / 3 + 2 * β * hc21 / 3
    have hc8 : c 8 = (5 / 6 : K) * c 26 := by
      have h2 := (mul_eq_zero.mp (show α ^ 2 * (6 * c 8 - 3 * c 21) = 0 by
        linear_combination h_u_ux_u3x)).resolve_left (pow_ne_zero 2 hα)
      linear_combination h2 / 6 + hc21 / 2
    exact ⟨⟨hc0, hc1, hc2, hc3, hc4, hc5⟩, ⟨hc9, hc10, hc11, hc12, hc13, hc14, hc15, hc16⟩,
      ⟨hc22, hc23, hc24, hc25⟩, ⟨hc6, hc7, hc8, hc17, hc18, hc19, hc20, hc21⟩⟩
  · rintro ⟨⟨hc0, hc1, hc2, hc3, hc4, hc5⟩, ⟨hc9, hc10, hc11, hc12, hc13, hc14, hc15, hc16⟩,
      ⟨hc22, hc23, hc24, hc25⟩, ⟨hc6, hc7, hc8, hc17, hc18, hc19, hc20, hc21⟩⟩
    have hcand : candidateSym3 α c = C (c 26) * gardnerSym3 α β := by
      rw [candidateSym3_def, gardnerSym3_def, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9,
        hc10, hc11, hc12, hc13, hc14, hc15, hc16, hc17, hc18, hc19, hc20, hc21, hc22, hc23, hc24,
        hc25]
      have hq : ∀ (a b : ℚ), algebraMap ℚ K (a / b) = algebraMap ℚ K a / algebraMap ℚ K b :=
        fun a b ↦ map_div₀ _ a b
      simp only [hq, map_ofNat, map_mul, map_pow, map_zero, zero_mul, mul_zero, zero_add,
        add_zero]
      ring
    rw [hcand]
    exact (isGeneralizedSymmetry_gardnerSym3 α β).C_mul (c 26)

/-- Substituting the solved rank-6 symmetry coefficients with $c_{27} = 1$ recovers
$G^{(3)}$. -/
theorem candidateSym3_eq_gardnerSym3 {K : Type*} [Field K] [CharZero K] (α β : K)
    {c : Fin 27 → K}
    (h0 : c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0 ∧ c 3 = 0 ∧ c 4 = 0 ∧ c 5 = 0)
    (h1 : c 9 = 0 ∧ c 10 = 0 ∧ c 11 = 0 ∧ c 12 = 0 ∧ c 13 = 0 ∧ c 14 = 0 ∧ c 15 = 0 ∧ c 16 = 0)
    (h2 : c 22 = 0 ∧ c 23 = 0 ∧ c 24 = 0 ∧ c 25 = 0)
    (h3 : c 6 = (5 / 6 : K) * β ^ 2 * c 26 ∧ c 7 = (5 / 3 : K) * β * c 26 ∧
      c 8 = (5 / 6 : K) * c 26 ∧ c 17 = (5 / 3 : K) * β * c 26 ∧
      c 18 = (20 / 3 : K) * β * c 26 ∧ c 19 = (5 / 3 : K) * β * c 26 ∧
      c 20 = (10 / 3 : K) * c 26 ∧ c 21 = (5 / 3 : K) * c 26)
    (hc26 : c 26 = 1) :
    candidateSym3 α c = gardnerSym3 α β := by
  rcases h0 with ⟨hc0, hc1, hc2, hc3, hc4, hc5⟩
  rcases h1 with ⟨hc9, hc10, hc11, hc12, hc13, hc14, hc15, hc16⟩
  rcases h2 with ⟨hc22, hc23, hc24, hc25⟩
  rcases h3 with ⟨hc6, hc7, hc8, hc17, hc18, hc19, hc20, hc21⟩
  rw [candidateSym3_def, gardnerSym3_def, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9,
    hc10, hc11, hc12, hc13, hc14, hc15, hc16, hc17, hc18, hc19, hc20, hc21, hc22, hc23, hc24,
    hc25, hc26]
  have hq : ∀ (a b : ℚ), algebraMap ℚ K (a / b) = algebraMap ℚ K a / algebraMap ℚ K b :=
    fun a b ↦ map_div₀ _ a b
  simp only [hq, map_ofNat, map_mul, map_pow, map_zero, zero_mul, mul_zero, zero_add, add_zero,
    mul_one, map_one, one_mul]
  ring

end CandidateSym3

/-! ### 4. KdV ($\beta = 0$, Section 11) and mKdV ($\alpha = 0$, Section 12) specializations -/

section KdVAndMKdVSymmetries

/-- Explicit KdV generalized symmetries obtained by specializing $\beta = 0$. -/
theorem kdv_generalizedSymmetries {R : Type*} [CommRing R] [Algebra ℚ R] (α : R) :
    IsGeneralizedSymmetry (gardnerF α 0) gardnerSym1 ∧
      IsGeneralizedSymmetry (gardnerF α 0) (gardnerSym2 α 0) ∧
      IsGeneralizedSymmetry (gardnerF α 0) (gardnerSym3 α 0) :=
  ⟨isGeneralizedSymmetry_gardnerSym1 α 0, isGeneralizedSymmetry_gardnerSym2 α 0,
    isGeneralizedSymmetry_gardnerSym3 α 0⟩

/-- Explicit mKdV generalized symmetries obtained by specializing $\alpha = 0$. -/
theorem mkdv_generalizedSymmetries {R : Type*} [CommRing R] [Algebra ℚ R] (β : R) :
    IsGeneralizedSymmetry (gardnerF 0 β) gardnerSym1 ∧
      IsGeneralizedSymmetry (gardnerF 0 β) (gardnerSym2 0 β) ∧
      IsGeneralizedSymmetry (gardnerF 0 β) (gardnerSym3 0 β) :=
  ⟨isGeneralizedSymmetry_gardnerSym1 0 β, isGeneralizedSymmetry_gardnerSym2 0 β,
    isGeneralizedSymmetry_gardnerSym3 0 β⟩

end KdVAndMKdVSymmetries

section NonVacuityWitness

private lemma kdvSolitonWitness_contDiff :
    ContDiff ℝ ⊤ (Function.uncurry fun t x : ℝ ↦ 2 / Real.cosh (x - 4 * t) ^ 2) := by
  have harg : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ p.2 - 4 * p.1) :=
    contDiff_snd.sub (contDiff_const.mul contDiff_fst)
  exact contDiff_const.div ((Real.contDiff_cosh.comp harg).pow 2)
    fun p ↦ pow_ne_zero 2 (Real.cosh_pos _).ne'

private lemma kdvSolitonWitness_evo :
    ∀ s y : ℝ, deriv (fun τ ↦ (fun t x : ℝ ↦ 2 / Real.cosh (x - 4 * t) ^ 2) τ y) s =
      jetEval (fun t x : ℝ ↦ 2 / Real.cosh (x - 4 * t) ^ 2) s y (gardnerF 6 0) := by
  intro s y
  set θ := y - 4 * s
  have hc : ∀ z : ℝ, Real.cosh z ≠ 0 := fun z ↦ (Real.cosh_pos z).ne'
  have hdt : HasDerivAt (fun τ : ℝ ↦ 2 / Real.cosh (y - 4 * τ) ^ 2)
      (16 * Real.sinh θ / Real.cosh θ ^ 3) s := by
    have hlin : HasDerivAt (fun τ : ℝ ↦ y - 4 * τ) (0 - 4 * 1) s :=
      (hasDerivAt_const s y).sub ((hasDerivAt_id s).const_mul (4 : ℝ))
    have hdiv : HasDerivAt (fun τ : ℝ ↦ (2 : ℝ) / Real.cosh (y - 4 * τ) ^ 2) _ s :=
      (hasDerivAt_const s (2 : ℝ)).div (hlin.cosh.pow 2) (pow_ne_zero 2 (hc θ))
    exact hdiv.congr_deriv (by field_simp [hc θ]; ring)
  have hx1 : ∀ z : ℝ, deriv (fun w : ℝ ↦ 2 / Real.cosh (w - 4 * s) ^ 2) z =
      -4 * Real.sinh (z - 4 * s) / Real.cosh (z - 4 * s) ^ 3 := fun z ↦ by
    have hlin : HasDerivAt (fun w : ℝ ↦ w - 4 * s) 1 z := (hasDerivAt_id z).sub_const (4 * s)
    have hdiv : HasDerivAt (fun w : ℝ ↦ (2 : ℝ) / Real.cosh (w - 4 * s) ^ 2) _ z :=
      (hasDerivAt_const z (2 : ℝ)).div (hlin.cosh.pow 2) (pow_ne_zero 2 (hc (z - 4 * s)))
    rw [hdiv.deriv]; field_simp [hc (z - 4 * s)]; ring
  have hx2 : ∀ z : ℝ, iteratedDeriv 2 (fun w : ℝ ↦ 2 / Real.cosh (w - 4 * s) ^ 2) z =
      8 / Real.cosh (z - 4 * s) ^ 2 - 12 / Real.cosh (z - 4 * s) ^ 4 := fun z ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext hx1]
    have hlin : HasDerivAt (fun w : ℝ ↦ w - 4 * s) 1 z := (hasDerivAt_id z).sub_const (4 * s)
    have hdiv : HasDerivAt (fun w : ℝ ↦ -4 * Real.sinh (w - 4 * s) / Real.cosh (w - 4 * s) ^ 3)
        _ z := (hlin.sinh.const_mul (-4)).div (hlin.cosh.pow 3) (pow_ne_zero 3 (hc (z - 4 * s)))
    rw [hdiv.deriv]; field_simp [hc (z - 4 * s)]
    linear_combination -12 * Real.cosh (z - 4 * s) ^ 2 * Real.cosh_sq_sub_sinh_sq (z - 4 * s)
  have hx3 : iteratedDeriv 3 (fun w : ℝ ↦ 2 / Real.cosh (w - 4 * s) ^ 2) y =
      -16 * Real.sinh θ / Real.cosh θ ^ 3 + 48 * Real.sinh θ / Real.cosh θ ^ 5 := by
    rw [iteratedDeriv_succ, funext hx2]
    have hlin : HasDerivAt (fun w : ℝ ↦ w - 4 * s) 1 y := (hasDerivAt_id y).sub_const (4 * s)
    have h1 : HasDerivAt (fun w : ℝ ↦ (8 : ℝ) / Real.cosh (w - 4 * s) ^ 2) _ y :=
      (hasDerivAt_const y (8 : ℝ)).div (hlin.cosh.pow 2) (pow_ne_zero 2 (hc θ))
    have h2 : HasDerivAt (fun w : ℝ ↦ (12 : ℝ) / Real.cosh (w - 4 * s) ^ 4) _ y :=
      (hasDerivAt_const y (12 : ℝ)).div (hlin.cosh.pow 4) (pow_ne_zero 4 (hc θ))
    have hsub : HasDerivAt (fun w : ℝ ↦ 8 / Real.cosh (w - 4 * s) ^ 2 -
        12 / Real.cosh (w - 4 * s) ^ 4) _ y := h1.sub h2
    rw [hsub.deriv]; field_simp [hc θ]; ring
  rw [jetEval_gardnerF, hdt.deriv, hx1 y, hx3]
  field_simp [hc θ]; ring

private lemma kdvSolitonWitness_ne :
    (2 : ℝ) / Real.cosh ((1 : ℝ) - 4 * 0) ^ 2 ≠ 2 := by
  have hc : 1 < Real.cosh 1 := by
    rw [Real.cosh_eq]
    linarith [Real.add_one_le_exp 1, Real.exp_pos (-1)]
  rw [mul_zero, sub_zero]
  intro heq
  rw [div_eq_iff (by positivity)] at heq
  nlinarith

private lemma kdvSolitonWitness_perturb_hd (t x : ℝ) :
    HasDerivAt
      (fun ε : ℝ ↦ jetEval (fun s y ↦ 2 / Real.cosh (y - 4 * s) ^ 2 +
        ε • jetEval (fun s y ↦ 2 / Real.cosh (y - 4 * s) ^ 2) s y gardnerSym1) t x (gardnerF 6 0))
      (jetEval (fun s y ↦ 2 / Real.cosh (y - 4 * s) ^ 2) t x
        (frechetDeriv (gardnerF 6 0) gardnerSym1)) 0 :=
  hasDerivAt_jetEval_perturb
    (kdvSolitonWitness_contDiff.comp (contDiff_const.prodMk contDiff_id))
    (gardnerF 6 0) gardnerSym1 x

private lemma kdvSolitonWitness_perturb_res (t x : ℝ) :
    deriv (fun ε : ℝ ↦
      deriv (fun τ ↦ 2 / Real.cosh (x - 4 * τ) ^ 2 +
        ε • jetEval (fun s y ↦ 2 / Real.cosh (y - 4 * s) ^ 2) τ x gardnerSym1) t -
        jetEval (fun s y ↦ 2 / Real.cosh (y - 4 * s) ^ 2 +
          ε • jetEval (fun s y ↦ 2 / Real.cosh (y - 4 * s) ^ 2) s y gardnerSym1) t x
          (gardnerF 6 0)) 0 =
      jetEval (fun s y ↦ 2 / Real.cosh (y - 4 * s) ^ 2) t x
        (evolutionDeriv (gardnerF 6 0) gardnerSym1 - frechetDeriv (gardnerF 6 0) gardnerSym1) :=
  deriv_evolution_perturb kdvSolitonWitness_contDiff kdvSolitonWitness_evo gardnerSym1 t x

/-- Non-vacuity witness for `hasDerivAt_jetEval_perturb`, `deriv_jetEval_perturb`, and
`deriv_evolution_perturb`: the smooth non-constant KdV $1$-soliton
$u(t, x) = 2\,\mathrm{sech}^2(x - 4t)$ solves $u_t = F[u]$ (`F = gardnerF 6 0`), admits
$G^{(1)} = u_x$ (`G = gardnerSym1`) as a generalized symmetry, and satisfies the Fréchet
perturbation derivative and vanishing $O(\varepsilon)$ residual identities at all
$(t, x) \in \mathbb{R}^2$. -/
theorem symmetry_kdv_soliton_perturb_witness :
    let u : ℝ → ℝ → ℝ := fun t x ↦ 2 / Real.cosh (x - 4 * t) ^ 2
    let F : MvPolynomial ℕ ℝ := gardnerF 6 0
    let G : MvPolynomial ℕ ℝ := gardnerSym1
    ContDiff ℝ ⊤ (Function.uncurry u) ∧
      (∀ s y : ℝ, deriv (fun τ ↦ u τ y) s = jetEval u s y F) ∧
      IsGeneralizedSymmetry F G ∧
      (∀ t x : ℝ, HasDerivAt
        (fun ε : ℝ ↦ jetEval (fun s y ↦ u s y + ε • jetEval u s y G) t x F)
        (jetEval u t x (frechetDeriv F G)) 0) ∧
      (∀ t x : ℝ, deriv (fun ε : ℝ ↦ jetEval (fun s y ↦ u s y + ε • jetEval u s y G) t x F) 0 =
        jetEval u t x (frechetDeriv F G)) ∧
      (∀ t x : ℝ, deriv (fun ε : ℝ ↦
        deriv (fun τ ↦ u τ x + ε • jetEval u τ x G) t -
          jetEval (fun s y ↦ u s y + ε • jetEval u s y G) t x F) 0 =
        jetEval u t x (evolutionDeriv F G - frechetDeriv F G)) ∧
      (∀ t x : ℝ, deriv (fun ε : ℝ ↦
        deriv (fun τ ↦ u τ x + ε • jetEval u τ x G) t -
          jetEval (fun s y ↦ u s y + ε • jetEval u s y G) t x F) 0 = 0) ∧
      u 0 0 = 2 ∧ u 0 1 ≠ 2 := by
  have hsym : IsGeneralizedSymmetry (gardnerF (6 : ℝ) 0) gardnerSym1 :=
    isGeneralizedSymmetry_gardnerSym1 6 0
  refine ⟨kdvSolitonWitness_contDiff, kdvSolitonWitness_evo, hsym,
    kdvSolitonWitness_perturb_hd,
    fun t x ↦ (kdvSolitonWitness_perturb_hd t x).deriv,
    kdvSolitonWitness_perturb_res,
    fun t x ↦ ?_, ?_, kdvSolitonWitness_ne⟩
  · rw [kdvSolitonWitness_perturb_res t x, isGeneralizedSymmetry_iff.mp hsym, sub_self, map_zero]
  · simp only [mul_zero, sub_zero, Real.cosh_zero, one_pow, div_one]

end NonVacuityWitness

end Papers.arxiv_2408_07973
