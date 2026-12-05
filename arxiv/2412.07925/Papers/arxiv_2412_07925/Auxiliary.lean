module

/- Source paper attribution (adapted work):
   Adapted from: Ali Hasan Ali and Zsolt Páles, "Hermite-type interpolation in terms of
   exponential polynomials", arXiv:2412.07925 (v1, 2024-12-10), https://arxiv.org/abs/2412.07925.
   Copyright (c) 2024 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import PaperLib.Analysis.ODE.ConstCoeffODE.Companion
public import PaperLib.Analysis.ODE.ConstCoeffODE.ExponentialBasis
public import Papers.arxiv_2412_07925.HermiteInterpolation

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Auxiliary Results on Constant-Coefficient Linear Differential Equations

This module formalizes Section 2 (`\Lem{P}`, `\Lem{PP}`, `\Thm{AF}`, `\Exa{AFH}`, `\Exa{AFT}`,
`\Exa{AFP}`) and Example 4+ (`\Exa{4+}`) of Section 3 from Ali and Páles,
"Hermite-type interpolation in terms of exponential polynomials" (`arXiv:2412.07925v1`).

## Main declarations

* Partial characteristic polynomials and explicit characteristic solution formula (`\Lem{P}`):
  `HermiteInterp.partialCharPoly` (`_def`, `_eval`, `_eval_self_ne_zero`, `_natDegree`),
  `HermiteInterp.lem_P`, `HermiteInterp.lem_P_exp`.
* Characteristic solution derivative identity (`\Lem{PP}`): `HermiteInterp.lem_PP`.
* Addition formula for kernel elements (`\Thm{AF}`): `HermiteInterp.thm_AF`,
  `HermiteInterp.thm_AF_on`.
* Addition-formula examples (`\Exa{AFH}`, `\Exa{AFT}`, `\Exa{AFP}`):
  `HermiteInterp.exa_AFH`, `HermiteInterp.exa_AFT`, `HermiteInterp.exa_AFP`.
* Generalized Taylor standard Hermite base (`\Exa{4+}`):
  `HermiteInterp.generalizedTaylorHermiteBase` (`_def`, `_apply`),
  `HermiteInterp.exa_4_plus`, `HermiteInterp.exa_4_plus_linearIndependent`,
  `HermiteInterp.exa_4_plus_span_eq`.

## Source correspondence

* Compiled source `main.tex` (`arXiv:2412.07925v1`):
  - Section 2: `\Lem{P}` (lines 208–216), `\Lem{PP}` (lines 220–224),
    `\Thm{AF}` with `\eqref{Euv}` (lines 228–252), `\Exa{AFH}` (lines 254–273),
    `\Exa{AFT}` (lines 275–294), `\Exa{AFP}` (lines 296–308).
  - Section 3: `\Exa{4+}` with `\eqref{E4SB+}` (lines 448–458).
-/

@[expose] public section

open Filter Set PaperLib
open scoped Topology

namespace Papers.arxiv_2412_07925.HermiteInterp

/-! ### 1. Partial Characteristic Polynomials and Explicit Characteristic Solution (`\Lem{P}`) -/

section LemP

/-- The **partial characteristic polynomial**
`P_i(z) = ∏ l ≠ i, (z - lam l) ^ (m l)` associated with roots `lam` and multiplicities `m`. -/
noncomputable def partialCharPoly {k : ℕ} (lam : Fin k → ℂ) (m : Fin k → ℕ) (i : Fin k) :
    Polynomial ℂ :=
  ∏ l ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (lam l)) ^ (m l)

/-- Explicit defining formula for `HermiteInterp.partialCharPoly`. -/
theorem partialCharPoly_def {k : ℕ} (lam : Fin k → ℂ) (m : Fin k → ℕ) (i : Fin k) :
    partialCharPoly lam m i =
      ∏ l ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (lam l)) ^ (m l) := rfl

/-- Evaluation formula for `HermiteInterp.partialCharPoly`. -/
@[simp, grind =]
theorem partialCharPoly_eval {k : ℕ} (lam : Fin k → ℂ) (m : Fin k → ℕ) (i : Fin k) (z : ℂ) :
    (partialCharPoly lam m i).eval z =
      ∏ l ∈ Finset.univ.erase i, (z - lam l) ^ (m l) := by
  rw [partialCharPoly_def, Polynomial.eval_prod]
  exact Finset.prod_congr rfl fun l _ ↦ by simp

/-- When `lam` is injective, `partialCharPoly lam m i` does not vanish at `lam i`. -/
theorem partialCharPoly_eval_self_ne_zero {k : ℕ} {lam : Fin k → ℂ}
    (hlam : Function.Injective lam) (m : Fin k → ℕ) (i : Fin k) :
    (partialCharPoly lam m i).eval (lam i) ≠ 0 := by
  rw [partialCharPoly_eval, Finset.prod_ne_zero_iff]
  exact fun l hl ↦ pow_ne_zero _ (sub_ne_zero.mpr fun h ↦ (Finset.mem_erase.mp hl).1 (hlam h).symm)

private lemma partialCharPoly_monic {k : ℕ} (lam : Fin k → ℂ) (m : Fin k → ℕ) (i : Fin k) :
    (partialCharPoly lam m i).Monic := by
  rw [partialCharPoly_def]
  exact Polynomial.monic_prod_of_monic _ _ fun l _ ↦ (Polynomial.monic_X_sub_C (lam l)).pow (m l)

/-- Degree formula `(partialCharPoly lam m i).natDegree = n - m i` when `∑ l, m l = n`. -/
theorem partialCharPoly_natDegree {k n : ℕ} (lam : Fin k → ℂ) {m : Fin k → ℕ}
    (hm : ∑ l, m l = n) (i : Fin k) : (partialCharPoly lam m i).natDegree = n - m i := by
  rw [partialCharPoly_def, Polynomial.natDegree_prod_of_monic _ _ fun l _ ↦
    (Polynomial.monic_X_sub_C (lam l)).pow (m l)]
  have hsum_erase : m i + ∑ l ∈ Finset.univ.erase i, m l = n := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ i), hm]
  have hdeg_sum : ∑ l ∈ Finset.univ.erase i,
      ((Polynomial.X - Polynomial.C (lam l)) ^ (m l)).natDegree =
      ∑ l ∈ Finset.univ.erase i, m l :=
    Finset.sum_congr rfl fun l _ ↦ by
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  omega

private lemma contDiffAt_eval_poly_complex (p : Polynomial ℂ) (r : ℕ) (w : ℂ) :
    ContDiffAt ℂ r (fun z : ℂ ↦ p.eval z) w := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => simpa only [Polynomial.eval_add] using hf.add hg
  | monomial d a => simp only [Polynomial.eval_monomial]; fun_prop

private lemma iteratedDeriv_eval_poly_complex (p : Polynomial ℂ) (r : ℕ) (w : ℂ) :
    iteratedDeriv r (fun z : ℂ ↦ p.eval z) w = (Polynomial.derivative^[r] p).eval w := by
  induction r generalizing w with
  | zero => simp
  | succ r ih =>
    rw [iteratedDeriv_succ, Function.iterate_succ_apply',
      show iteratedDeriv r (fun z : ℂ ↦ p.eval z) =
        fun z ↦ (Polynomial.derivative^[r] p).eval z from funext ih,
      (Polynomial.derivative^[r] p).hasDerivAt w |>.deriv]

private lemma iteratedDeriv_sub_const_pow_complex (a : ℂ) (j q : ℕ) :
    iteratedDeriv q (fun z : ℂ ↦ (z - a) ^ j) a = if q = j then (j.factorial : ℂ) else 0 := by
  rw [congrFun (iteratedDeriv_comp_sub_const q (fun z : ℂ ↦ z ^ j) a) a, sub_self,
    iteratedDeriv_fun_pow_zero]
  split_ifs <;> simp

private lemma complex_sub_pow_dvd_of_iteratedDeriv_eq_zero {a : ℂ} {M : ℕ} {D : Polynomial ℂ}
    (hderiv : ∀ r < M, iteratedDeriv r (fun z : ℂ ↦ D.eval z) a = 0) :
    (Polynomial.X - Polynomial.C a) ^ M ∣ D := by
  have hcoeff : ∀ r < M, (Polynomial.taylor a D).coeff r = 0 := fun r hr ↦ by
    rw [Polynomial.taylor_coeff]
    have hsmul : ((r.factorial : ℂ) * (Polynomial.hasseDeriv r D).eval a) =
        (Polynomial.derivative^[r] D).eval a := by
      rw [← Polynomial.eval_natCast, ← Polynomial.eval_mul, ← nsmul_eq_mul,
        ← Polynomial.factorial_smul_hasseDeriv]
      rfl
    rw [← iteratedDeriv_eval_poly_complex, hderiv r hr] at hsmul
    exact (mul_eq_zero.mp hsmul).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))
  rw [← Polynomial.sum_taylor_eq D a, Polynomial.sum]
  refine Finset.dvd_sum fun r hr ↦ dvd_mul_of_dvd_right (pow_dvd_pow _ ?_) _
  by_contra hlt
  exact Polynomial.mem_support_iff.mp hr (hcoeff r (not_le.mp hlt))

private lemma lem_P_poly_identity {n k : ℕ} (hn : 1 ≤ n) {c : Fin (n + 1) → ℂ}
    (hlast : c (Fin.last n) = 1) {lam : Fin k → ℂ} (hlam : Function.Injective lam)
    {m : Fin k → ℕ} (hm : ∀ i, 1 ≤ m i) (hm_sum : ∑ i, m i = n)
    (hsplit : ODE.constCoeffCharPoly n c =
      ∏ i : Fin k, (Polynomial.X - Polynomial.C (lam i)) ^ (m i))
    {ℓ : ℕ} (hℓ : ℓ < n) :
    Polynomial.X ^ ℓ =
      ∑ i : Fin k, partialCharPoly lam m i *
        ∑ r ∈ Finset.range (m i),
          Polynomial.C ((r.factorial : ℂ)⁻¹ *
            iteratedDeriv r (fun z : ℂ ↦ z ^ ℓ * ((partialCharPoly lam m i).eval z)⁻¹) (lam i)) *
            (Polynomial.X - Polynomial.C (lam i)) ^ r := by
  let T : Fin k → Polynomial ℂ := fun i ↦
    ∑ r ∈ Finset.range (m i),
      Polynomial.C ((r.factorial : ℂ)⁻¹ *
        iteratedDeriv r (fun z : ℂ ↦ z ^ ℓ * ((partialCharPoly lam m i).eval z)⁻¹) (lam i)) *
        (Polynomial.X - Polynomial.C (lam i)) ^ r
  let R : Polynomial ℂ := Polynomial.X ^ ℓ - ∑ i : Fin k, partialCharPoly lam m i * T i
  suffices hR0 : R = 0 from sub_eq_zero.mp hR0
  have hdeg_term : ∀ i : Fin k, (partialCharPoly lam m i * T i).natDegree ≤ n - 1 := fun i ↦ by
    have hT_deg : (T i).natDegree ≤ m i - 1 := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      omega
    have hmi_le : m i ≤ n :=
      hm_sum ▸ Finset.single_le_sum (fun l _ ↦ Nat.zero_le (m l)) (Finset.mem_univ i)
    have hmi_pos : 1 ≤ m i := hm i
    refine (Polynomial.natDegree_mul_le).trans ?_
    rw [partialCharPoly_natDegree lam hm_sum i]
    omega
  have hR_deg : R.natDegree ≤ n - 1 := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_X_pow_le (R := ℂ) ℓ).trans (by omega)
    · exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦ hdeg_term i
  have hdvd_i : ∀ i : Fin k, (Polynomial.X - Polynomial.C (lam i)) ^ (m i) ∣ R := fun i ↦ by
    have hrest : (Polynomial.X - Polynomial.C (lam i)) ^ (m i) ∣
        ∑ l ∈ Finset.univ.erase i, partialCharPoly lam m l * T l := by
      refine Finset.dvd_sum fun l hl ↦ dvd_mul_of_dvd_left ?_ (T l)
      rw [partialCharPoly_def]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr
        ⟨(Finset.mem_erase.mp hl).1.symm, Finset.mem_univ i⟩)
    have hR_split : R = (Polynomial.X ^ ℓ - partialCharPoly lam m i * T i) -
        ∑ l ∈ Finset.univ.erase i, partialCharPoly lam m l * T l := by
      simp only [R]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      ring
    rw [hR_split]
    refine dvd_sub ?_ hrest
    refine complex_sub_pow_dvd_of_iteratedDeriv_eq_zero fun r hr ↦ ?_
    let P := partialCharPoly lam m i
    let g : ℂ → ℂ := fun z ↦ (P.eval z)⁻¹
    let h : ℂ → ℂ := fun z ↦ z ^ ℓ * g z
    have hP_ne : P.eval (lam i) ≠ 0 := partialCharPoly_eval_self_ne_zero hlam m i
    have hP_cd : ∀ s : ℕ, ContDiffAt ℂ s (fun z : ℂ ↦ P.eval z) (lam i) :=
      fun s ↦ contDiffAt_eval_poly_complex P s (lam i)
    have hg_cd : ∀ s : ℕ, ContDiffAt ℂ s g (lam i) := fun s ↦ (hP_cd s).inv hP_ne
    have hh_cd : ∀ s : ℕ, ContDiffAt ℂ s h (lam i) := fun s ↦
      (show ContDiffAt ℂ s (fun z : ℂ ↦ z ^ ℓ) (lam i) by fun_prop).mul (hg_cd s)
    have hT_deriv : ∀ q < m i,
        iteratedDeriv q (fun z : ℂ ↦ (T i).eval z) (lam i) = iteratedDeriv q h (lam i) := by
      intro q hq
      have hTfun : (fun z : ℂ ↦ (T i).eval z) = ∑ s ∈ Finset.range (m i),
          fun z : ℂ ↦ ((s.factorial : ℂ)⁻¹ * iteratedDeriv s h (lam i)) * (z - lam i) ^ s := by
        ext z
        simp [T, Polynomial.eval_finsetSum, h, g, P]
      rw [hTfun, iteratedDeriv_sum (fun s _ ↦ contDiffAt_const.mul
        ((contDiffAt_id.sub contDiffAt_const).pow s))]
      simp_rw [iteratedDeriv_const_mul_field, iteratedDeriv_sub_const_pow_complex]
      rw [Finset.sum_eq_single_of_mem q (Finset.mem_range.mpr hq)]
      · have hq0 : (q.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
        simp only [↓reduceIte]
        field_simp
      · intro s _ hsq
        simp [Ne.symm hsq]
    have hprod_PT : iteratedDeriv r (fun z : ℂ ↦ (P * T i).eval z) (lam i) =
        iteratedDeriv r (fun z : ℂ ↦ P.eval z * h z) (lam i) := by
      rw [show (fun z : ℂ ↦ (P * T i).eval z) = (fun z ↦ P.eval z) * (fun z ↦ (T i).eval z) from
          by ext z; simp,
        show (fun z : ℂ ↦ P.eval z * h z) = (fun z ↦ P.eval z) * h from rfl,
        iteratedDeriv_mul (hP_cd r) (contDiffAt_eval_poly_complex (T i) r (lam i)),
        iteratedDeriv_mul (hP_cd r) (hh_cd r)]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [Finset.mem_range] at hs
      rw [hT_deriv (r - s) (by omega)]
    have hprod_ev : (fun z : ℂ ↦ P.eval z * h z) =ᶠ[𝓝 (lam i)] (fun z : ℂ ↦ z ^ ℓ) := by
      filter_upwards [(hP_cd 0).continuousAt.eventually_ne hP_ne] with z hz
      simp only [h, g]
      field_simp [hz]
    have hPT_eq : iteratedDeriv r (fun z : ℂ ↦ (P * T i).eval z) (lam i) =
        iteratedDeriv r (fun z : ℂ ↦ z ^ ℓ) (lam i) := by
      rw [hprod_PT, hprod_ev.iteratedDeriv_eq r]
    have hDfun : (fun z : ℂ ↦ (Polynomial.X ^ ℓ - P * T i).eval z) =
        (fun z : ℂ ↦ z ^ ℓ) - (fun z : ℂ ↦ (P * T i).eval z) := by
      ext z; simp
    rw [hDfun, iteratedDeriv_sub (show ContDiffAt ℂ r (fun z : ℂ ↦ z ^ ℓ) (lam i) by fun_prop)
      (contDiffAt_eval_poly_complex (P * T i) r (lam i)), hPT_eq, sub_self]
  have hcop : Set.Pairwise (Finset.univ : Finset (Fin k))
      fun i l ↦ IsCoprime ((Polynomial.X - Polynomial.C (lam i)) ^ (m i))
        ((Polynomial.X - Polynomial.C (lam l)) ^ (m l)) := fun i _ l _ hil ↦ by
    have hne : lam i - lam l ≠ 0 := sub_ne_zero.mpr fun h ↦ hil (hlam h)
    refine IsCoprime.pow ⟨-Polynomial.C (lam i - lam l)⁻¹, Polynomial.C (lam i - lam l)⁻¹, ?_⟩
    calc -Polynomial.C (lam i - lam l)⁻¹ * (Polynomial.X - Polynomial.C (lam i)) +
          Polynomial.C (lam i - lam l)⁻¹ * (Polynomial.X - Polynomial.C (lam l))
        = Polynomial.C (lam i - lam l)⁻¹ * (Polynomial.C (lam i) - Polynomial.C (lam l)) := by
            ring
      _ = 1 := by rw [← Polynomial.C_sub, ← Polynomial.C_mul, inv_mul_cancel₀ hne, Polynomial.C_1]
  have hprod_dvd : ODE.constCoeffCharPoly n c ∣ R := by
    rw [hsplit]
    exact Finset.prod_dvd_of_coprime hcop fun i _ ↦ hdvd_i i
  by_contra hR_ne
  have hle := Polynomial.natDegree_le_of_dvd hprod_dvd hR_ne
  rw [ODE.natDegree_constCoeffCharPoly n c hlast] at hle
  omega

private lemma coeff_partialCharPoly_mul_sum {k n : ℕ} (hn : 1 ≤ n) (lam : Fin k → ℂ)
    {m : Fin k → ℕ} (hm : ∀ i, 1 ≤ m i) (hm_sum : ∑ i, m i = n)
    (a : Fin k → ℕ → ℂ) :
    (∑ i : Fin k, partialCharPoly lam m i *
        ∑ r ∈ Finset.range (m i), Polynomial.C (a i r) * (Polynomial.X - Polynomial.C (lam i)) ^ r
      ).coeff (n - 1) =
      ∑ i : Fin k, a i (m i - 1) := by
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Polynomial.finsetSum_coeff]
  have hmi_pos : 1 ≤ m i := hm i
  have hmi_le : m i ≤ n :=
    hm_sum ▸ Finset.single_le_sum (fun l _ ↦ Nat.zero_le (m l)) (Finset.mem_univ i)
  rw [Finset.sum_eq_single_of_mem (m i - 1) (Finset.mem_range.mpr (by omega))]
  · rw [← mul_assoc, mul_comm (partialCharPoly lam m i) (Polynomial.C (a i (m i - 1))),
      mul_assoc, Polynomial.coeff_C_mul]
    have hmonic : (partialCharPoly lam m i *
        (Polynomial.X - Polynomial.C (lam i)) ^ (m i - 1)).Monic :=
      (partialCharPoly_monic lam m i).mul ((Polynomial.monic_X_sub_C (lam i)).pow _)
    have hdeg : (partialCharPoly lam m i *
        (Polynomial.X - Polynomial.C (lam i)) ^ (m i - 1)).natDegree = n - 1 := by
      rw [Polynomial.natDegree_mul (partialCharPoly_monic lam m i).ne_zero
          ((Polynomial.monic_X_sub_C (lam i)).pow _).ne_zero,
        partialCharPoly_natDegree lam hm_sum i, Polynomial.natDegree_pow,
        Polynomial.natDegree_X_sub_C, mul_one]
      omega
    rw [← hdeg, hmonic.coeff_natDegree, mul_one]
  · intro r hr _
    rw [Finset.mem_range] at hr
    rw [← mul_assoc, mul_comm (partialCharPoly lam m i) (Polynomial.C (a i r)),
      mul_assoc, Polynomial.coeff_C_mul]
    have hdeg_lt : (partialCharPoly lam m i * (Polynomial.X - Polynomial.C (lam i)) ^ r).natDegree <
        n - 1 := by
      refine (Polynomial.natDegree_mul_le).trans_lt ?_
      rw [partialCharPoly_natDegree lam hm_sum i, Polynomial.natDegree_pow,
        Polynomial.natDegree_X_sub_C, mul_one]
      omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_lt, mul_zero]

private lemma inv_factorial_mul_iteratedDeriv_mul_pow {M : ℕ} {g : ℂ → ℂ} {lam₀ : ℂ}
    (hg : ContDiffAt ℂ M g lam₀) (ℓ : ℕ) :
    (M.factorial : ℂ)⁻¹ * iteratedDeriv M (fun z : ℂ ↦ z ^ ℓ * g z) lam₀ =
      ∑ j ∈ Finset.range (M + 1),
        (if j ≤ ℓ then (ℓ.choose j : ℂ) * lam₀ ^ (ℓ - j) else 0) *
          (iteratedDeriv (M - j) g lam₀ / ((M - j).factorial : ℂ)) := by
  have hpow_cd : ContDiffAt ℂ M (fun z : ℂ ↦ z ^ ℓ) lam₀ := by fun_prop
  rw [show (fun z : ℂ ↦ z ^ ℓ * g z) = (fun z : ℂ ↦ z ^ ℓ) * g from rfl,
    iteratedDeriv_mul hpow_cd hg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have hjM : j ≤ M := Nat.lt_succ_iff.mp hj
  rw [iteratedDeriv_pow]
  have hM0 : (M.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)
  have hMj0 : ((M - j).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (M - j))
  have hchoose_M : (M.choose j * j.factorial * (M - j).factorial : ℂ) = (M.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjM
  by_cases hjℓ : j ≤ ℓ
  · simp only [hjℓ, ↓reduceIte]
    have hdesc : (ℓ.descFactorial j : ℂ) = (ℓ.choose j : ℂ) * (j.factorial : ℂ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose ℓ j |>.trans (mul_comm _ _)
    rw [hdesc]
    calc (M.factorial : ℂ)⁻¹ *
          ((M.choose j : ℂ) * ((ℓ.choose j : ℂ) * (j.factorial : ℂ) * lam₀ ^ (ℓ - j)) *
            iteratedDeriv (M - j) g lam₀)
        = ((M.choose j : ℂ) * (j.factorial : ℂ) / (M.factorial : ℂ)) *
            ((ℓ.choose j : ℂ) * lam₀ ^ (ℓ - j) * iteratedDeriv (M - j) g lam₀) := by ring
      _ = ((M - j).factorial : ℂ)⁻¹ *
            ((ℓ.choose j : ℂ) * lam₀ ^ (ℓ - j) * iteratedDeriv (M - j) g lam₀) := by
          congr 1
          rw [div_eq_iff hM0, ← hchoose_M]
          field_simp [hMj0]
      _ = (ℓ.choose j : ℂ) * lam₀ ^ (ℓ - j) *
            (iteratedDeriv (M - j) g lam₀ / ((M - j).factorial : ℂ)) := by ring
  · simp [hjℓ, Nat.descFactorial_eq_zero_iff_lt.mpr (not_le.mp hjℓ)]

/-- **Lemma P** (`\Lem{P}`): explicit exponential-polynomial formula for the characteristic solution
`ODE.characteristicSol n c` when `ODE.constCoeffCharPoly n c` splits into distinct complex roots
`lam : Fin k → ℂ` with multiplicities `m : Fin k → ℕ` (`1 ≤ m i`). -/
theorem lem_P {n k : ℕ} (hn : 1 ≤ n) {c : Fin (n + 1) → ℂ} (hlast : c (Fin.last n) = 1)
    {lam : Fin k → ℂ} (hlam : Function.Injective lam) {m : Fin k → ℕ} (hm : ∀ i, 1 ≤ m i)
    (hsplit : ODE.constCoeffCharPoly n c =
      ∏ i : Fin k, (Polynomial.X - Polynomial.C (lam i)) ^ (m i)) (t : ℝ) :
    ODE.characteristicSol n c t =
      ∑ i : Fin k, ∑ j : Fin (m i),
        (iteratedDeriv (m i - 1 - j.1)
            (fun z : ℂ ↦ ((partialCharPoly lam m i).eval z)⁻¹) (lam i) /
          (((m i - 1 - j.1).factorial : ℂ) * (j.1.factorial : ℂ))) *
          ODE.expMonomial (lam i) j.1 t := by
  let coeff : (i : Fin k) → Fin (m i) → ℂ := fun i j ↦
    iteratedDeriv (m i - 1 - j.1) (fun z : ℂ ↦ ((partialCharPoly lam m i).eval z)⁻¹) (lam i) /
      (((m i - 1 - j.1).factorial : ℂ) * (j.1.factorial : ℂ))
  let ψ : ℝ → ℂ := fun s ↦ ∑ i : Fin k, ∑ j : Fin (m i), coeff i j * ODE.expMonomial (lam i) j.1 s
  have hψ_sol : ODE.IsConstCoeffSol n c ψ := by
    rw [← ODE.mem_constCoeffSolSpace_iff]
    have hψ_eq : ψ = ∑ i : Fin k, ∑ j : Fin (m i), coeff i j • ODE.expMonomial (lam i) j.1 := by
      ext s
      simp only [ψ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hψ_eq]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
    exact ODE.expMonomial_mem_constCoeffSolSpace
      (hsplit ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) j.isLt
  have hhc : c (Fin.last n) ≠ 0 := by rw [hlast]; exact one_ne_zero
  have hm_sum : ∑ i : Fin k, m i = n := ODE.sum_natDegree_of_constCoeffCharPoly_split hhc
    (by rw [hlast, Polynomial.C_1, one_mul, hsplit])
  have hψ_init : ∀ ℓ : ℕ, ℓ < n → iteratedDeriv ℓ ψ 0 = if ℓ = n - 1 then 1 else 0 := fun ℓ hℓ ↦ by
    have hψ_sum : ψ = ∑ p : (Σ i : Fin k, Fin (m i)),
        fun s ↦ coeff p.1 p.2 * ODE.expMonomial (lam p.1) p.2.1 s := by
      ext s
      simp only [ψ, Finset.sum_apply]
      exact (Fintype.sum_sigma' _).symm
    have hcd : ∀ p ∈ (Finset.univ : Finset (Σ i : Fin k, Fin (m i))),
        ContDiffAt ℝ ℓ (fun s ↦ coeff p.1 p.2 * ODE.expMonomial (lam p.1) p.2.1 s) 0 :=
      fun p _ ↦ (contDiff_const.mul (ODE.contDiff_expMonomial (lam p.1) p.2.1)).contDiffAt.of_le
        le_top
    rw [hψ_sum, iteratedDeriv_sum hcd, Fintype.sum_sigma]
    have hderiv_ψ : (∑ i : Fin k, ∑ j : Fin (m i),
          iteratedDeriv ℓ (fun s ↦ coeff i j * ODE.expMonomial (lam i) j.1 s) 0) =
        ∑ i : Fin k, ∑ j : Fin (m i),
          (if j.1 ≤ ℓ then (ℓ.choose j.1 : ℂ) * lam i ^ (ℓ - j.1) else 0) *
            (iteratedDeriv (m i - 1 - j.1)
              (fun z : ℂ ↦ ((partialCharPoly lam m i).eval z)⁻¹) (lam i) /
              (((m i - 1 - j.1).factorial : ℂ))) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [iteratedDeriv_const_mul_field, ODE.iteratedDeriv_expMonomial_zero]
      have hj0 : (j.1.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j.1)
      by_cases hjℓ : j.1 ≤ ℓ
      · simp only [hjℓ, ↓reduceIte, coeff]
        field_simp [hj0]
      · simp [hjℓ]
    rw [hderiv_ψ]
    have hpoly := lem_P_poly_identity hn hlast hlam hm hm_sum hsplit hℓ
    have hcoeff_eq := congrArg (fun p : Polynomial ℂ ↦ p.coeff (n - 1)) hpoly
    rw [Polynomial.coeff_X_pow, coeff_partialCharPoly_mul_sum hn lam hm hm_sum] at hcoeff_eq
    have hLHS : (if n - 1 = ℓ then (1 : ℂ) else 0) = if ℓ = n - 1 then 1 else 0 := by
      simp only [eq_comm]
    rw [hLHS] at hcoeff_eq
    rw [hcoeff_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmi_pos : 1 ≤ m i := hm i
    have hg_cd : ContDiffAt ℂ (m i - 1) (fun z : ℂ ↦ ((partialCharPoly lam m i).eval z)⁻¹)
        (lam i) :=
      (contDiffAt_eval_poly_complex _ (m i - 1) (lam i)).inv
        (partialCharPoly_eval_self_ne_zero hlam m i)
    rw [inv_factorial_mul_iteratedDeriv_mul_pow hg_cd ℓ,
      show m i - 1 + 1 = m i by omega, ← Fin.sum_univ_eq_sum_range]
  exact (congrFun (ODE.characteristicSol_unique hn hlast hψ_sol hψ_init) t).symm

/-- **Lemma P** (`\Lem{P}`), written explicitly with `Complex.exp`. -/
theorem lem_P_exp {n k : ℕ} (hn : 1 ≤ n) {c : Fin (n + 1) → ℂ} (hlast : c (Fin.last n) = 1)
    {lam : Fin k → ℂ} (hlam : Function.Injective lam) {m : Fin k → ℕ} (hm : ∀ i, 1 ≤ m i)
    (hsplit : ODE.constCoeffCharPoly n c =
      ∏ i : Fin k, (Polynomial.X - Polynomial.C (lam i)) ^ (m i)) (t : ℝ) :
    ODE.characteristicSol n c t =
      ∑ i : Fin k, ∑ j : Fin (m i),
        (iteratedDeriv (m i - 1 - j.1)
            (fun z : ℂ ↦ ((partialCharPoly lam m i).eval z)⁻¹) (lam i) /
          (((m i - 1 - j.1).factorial : ℂ) * (j.1.factorial : ℂ))) *
          ((t : ℂ) ^ j.1 * Complex.exp (lam i * (t : ℂ))) := by
  simpa only [ODE.expMonomial_complex] using lem_P hn hlast hlam hm hsplit t

end LemP

/-! ### 2. Characteristic Solution Identity (`\Lem{PP}`) and Addition Formula (`\Thm{AF}`) -/

section LemPPAndThmAF

private lemma contDiffAt_iteratedDeriv_real {𝕜 : Type*} [RCLike 𝕜] {k m : ℕ} {f : ℝ → 𝕜} {t : ℝ}
    (hf : ContDiffAt ℝ (k + m) f t) : ContDiffAt ℝ m (iteratedDeriv k f) t := by
  have h1 : ContDiffAt ℝ m (iteratedFDeriv ℝ k f) t :=
    hf.iteratedFDeriv_right (by exact_mod_cast (by omega : m + k ≤ k + m))
  rw [iteratedDeriv_eq_equiv_comp]
  exact ((ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) 𝕜).symm.toContinuousLinearEquiv
    ).toContinuousLinearMap.contDiff.contDiffAt.comp t h1

private lemma iteratedDeriv_iteratedDeriv {𝕜 : Type*} [RCLike 𝕜] (a b : ℕ) (f : ℝ → 𝕜) (t : ℝ) :
    iteratedDeriv a (iteratedDeriv b f) t = iteratedDeriv (a + b) f t := by
  simp only [iteratedDeriv_eq_iterate, ← Function.iterate_add_apply]

/-- **Lemma PP** (`\Lem{PP}`): for `1 ≤ n`, monic `c`, and `j, β < n`,
`δ_{j, β} = ∑_{i : Fin (n - j)} c_{i+j+1} ω_c^{(β+i)}(0)`. -/
theorem lem_PP {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 1 ≤ n) {c : Fin (n + 1) → 𝕜}
    (hlast : c (Fin.last n) = 1) {j β : ℕ} (hj : j < n) (hβ : β < n) :
    (if j = β then (1 : 𝕜) else 0) =
      ∑ i : Fin (n - j),
        c ⟨i.1 + j + 1, by omega⟩ * iteratedDeriv (β + i.1) (ODE.characteristicSol n c) 0 := by
  by_cases hβj : β ≤ j
  · by_cases hjb : j = β
    · subst hjb
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single_of_mem ⟨n - j - 1, by omega⟩ (Finset.mem_univ _)]
      · have hidx : (⟨n - j - 1 + j + 1, by omega⟩ : Fin (n + 1)) = Fin.last n :=
          Fin.ext (by simp; omega)
        rw [hidx, hlast, one_mul,
          ODE.iteratedDeriv_characteristicSol_zero hn hlast (by omega : j + (n - j - 1) < n)]
        simp [show j + (n - j - 1) = n - 1 by omega]
      · intro i _ hine
        have hne : i.1 ≠ n - j - 1 := fun h ↦ hine (Fin.ext h)
        rw [ODE.iteratedDeriv_characteristicSol_zero hn hlast (by omega : j + i.1 < n)]
        simp [show j + i.1 ≠ n - 1 by omega]
    · simp only [hjb, ↓reduceIte]
      refine (Finset.sum_eq_zero fun i _ ↦ ?_).symm
      rw [ODE.iteratedDeriv_characteristicSol_zero hn hlast (by omega : β + i.1 < n)]
      simp [show β + i.1 ≠ n - 1 by omega]
  · have hjβ : j < β := not_le.mp hβj
    simp only [hjβ.ne, ↓reduceIte]
    let m : ℕ := β - j - 1
    have hsol := ODE.isConstCoeffSol_characteristicSol hn hlast
    have hcd : ContDiffAt ℝ (n + m) (ODE.characteristicSol n c) 0 :=
      (ODE.contDiff_characteristicSol n c).contDiffAt.of_le le_top
    have hdiff0 : iteratedDeriv m (ODE.constCoeffDiffOp n c (ODE.characteristicSol n c)) 0 = 0 := by
      have hfun : ODE.constCoeffDiffOp n c (ODE.characteristicSol n c) = 0 :=
        funext fun t ↦ hsol.2 t
      rw [hfun]
      exact iteratedDeriv_const_zero
    rw [ODE.iteratedDeriv_constCoeffDiffOp c hcd, ODE.constCoeffDiffOp_apply] at hdiff0
    rw [show (∑ k : Fin (n + 1),
          c k * iteratedDeriv (k : ℕ) (iteratedDeriv m (ODE.characteristicSol n c)) 0) =
        ∑ k ∈ Finset.range (n + 1),
          if hk : k < n + 1 then
            c ⟨k, hk⟩ * iteratedDeriv k (iteratedDeriv m (ODE.characteristicSol n c)) 0
          else 0 from by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ by simp [k.isLt]] at hdiff0
    have hlow_eq : ∑ k ∈ Finset.range (n + 1),
        (if hk : k < n + 1 then
          c ⟨k, hk⟩ * iteratedDeriv k (iteratedDeriv m (ODE.characteristicSol n c)) 0
        else 0) =
        ∑ i : Fin (n - j),
          c ⟨i.1 + j + 1, by omega⟩ * iteratedDeriv (β + i.1) (ODE.characteristicSol n c) 0 := by
      have hle_sum : j + 1 ≤ n + 1 := by omega
      rw [← Finset.sum_range_add_sum_Ico _ hle_sum]
      have hzero : (∑ k ∈ Finset.range (j + 1),
          if hk : k < n + 1 then
            c ⟨k, hk⟩ * iteratedDeriv k (iteratedDeriv m (ODE.characteristicSol n c)) 0
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        simp only [show k < n + 1 by omega, ↓reduceDIte]
        rw [iteratedDeriv_iteratedDeriv,
          ODE.iteratedDeriv_characteristicSol_zero hn hlast (by omega : k + m < n)]
        simp [show k + m ≠ n - 1 by omega]
      rw [hzero, zero_add, Finset.sum_Ico_eq_sum_range, show n + 1 - (j + 1) = n - j by omega,
        ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [show j + 1 + i.1 < n + 1 by omega, ↓reduceDIte]
      have hidx : (⟨j + 1 + i.1, by omega⟩ : Fin (n + 1)) = ⟨i.1 + j + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx, iteratedDeriv_iteratedDeriv]
      congr 2
      omega
    rw [hlow_eq] at hdiff0
    exact hdiff0.symm

/-- **Addition theorem** (`\Thm{AF}`, `\eqref{Euv}`): every global homogeneous solution
`ω ∈ ODE.constCoeffSolSpace n c` (`1 ≤ n`, `c (Fin.last n) = 1`) satisfies the
Levi-Civita-type addition formula for all `u, v : ℝ`. -/
theorem thm_AF {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 1 ≤ n) {c : Fin (n + 1) → 𝕜}
    (hlast : c (Fin.last n) = 1) {ω : ℝ → 𝕜} (hω : ω ∈ ODE.constCoeffSolSpace n c)
    (u v : ℝ) :
    ω (u + v) = ∑ j : Fin n, ∑ i : Fin (n - j.1),
      c ⟨i.1 + j.1 + 1, by omega⟩ * iteratedDeriv i.1 (ODE.characteristicSol n c) u *
        iteratedDeriv j.1 ω v := by
  have hω_sol : ODE.IsConstCoeffSol n c ω := (ODE.mem_constCoeffSolSpace_iff n c ω).mp hω
  let φ : ℝ → 𝕜 := fun s ↦ ω (s + v)
  let ψ : ℝ → 𝕜 := fun s ↦ ∑ j : Fin n, ∑ i : Fin (n - j.1),
    c ⟨i.1 + j.1 + 1, by omega⟩ * iteratedDeriv i.1 (ODE.characteristicSol n c) s *
      iteratedDeriv j.1 ω v
  have hφ : ODE.IsConstCoeffSol n c φ := hω_sol.comp_add_const v
  have hψ : ODE.IsConstCoeffSol n c ψ := by
    have hψ_eq : ψ = ∑ j : Fin n, ∑ i : Fin (n - j.1),
        (c ⟨i.1 + j.1 + 1, by omega⟩ * iteratedDeriv j.1 ω v) •
          iteratedDeriv i.1 (ODE.characteristicSol n c) := by
      ext s
      simp only [ψ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hψ_eq]
    refine ODE.IsConstCoeffSol.sum _ fun j _ ↦ ODE.IsConstCoeffSol.sum _ fun i _ ↦ ?_
    exact ((ODE.isConstCoeffSol_characteristicSol hn hlast).iteratedDeriv
      ((ODE.contDiff_characteristicSol n c).of_le le_top)).smul _
  have hjet : ODE.jetVec n φ 0 = ODE.jetVec n ψ 0 := by
    ext β
    rw [ODE.jetVec_apply, ODE.jetVec_apply]
    have hφ_β : iteratedDeriv β.1 φ 0 = iteratedDeriv β.1 ω v := by
      simpa [φ] using congrFun (iteratedDeriv_comp_add_const β.1 ω v) 0
    have hψ_fun : ψ = ∑ j : Fin n, ∑ i : Fin (n - j.1),
        fun s ↦ (c ⟨i.1 + j.1 + 1, by omega⟩ * iteratedDeriv j.1 ω v) *
          iteratedDeriv i.1 (ODE.characteristicSol n c) s := by
      ext s
      simp only [ψ, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hcd_term : ∀ (j : Fin n) (i : Fin (n - j.1)), ContDiffAt ℝ β.1
        (fun s ↦ (c ⟨i.1 + j.1 + 1, by omega⟩ * iteratedDeriv j.1 ω v) *
          iteratedDeriv i.1 (ODE.characteristicSol n c) s) 0 := fun j i ↦
      contDiffAt_const.mul (contDiffAt_iteratedDeriv_real
        ((ODE.contDiff_characteristicSol n c).contDiffAt.of_le le_top))
    have hcd_inner : ∀ j : Fin n, ContDiffAt ℝ β.1
        (∑ i : Fin (n - j.1), fun s ↦ (c ⟨i.1 + j.1 + 1, by omega⟩ * iteratedDeriv j.1 ω v) *
          iteratedDeriv i.1 (ODE.characteristicSol n c) s) 0 := fun j ↦ by
      rw [show (∑ i : Fin (n - j.1), fun s ↦ (c ⟨i.1 + j.1 + 1, by omega⟩ *
            iteratedDeriv j.1 ω v) * iteratedDeriv i.1 (ODE.characteristicSol n c) s) =
          fun s ↦ ∑ i : Fin (n - j.1), (c ⟨i.1 + j.1 + 1, by omega⟩ *
            iteratedDeriv j.1 ω v) * iteratedDeriv i.1 (ODE.characteristicSol n c) s from
        by ext s; simp]
      exact ContDiffAt.sum fun i _ ↦ hcd_term j i
    have hψ_β : iteratedDeriv β.1 ψ 0 = iteratedDeriv β.1 ω v := by
      rw [hψ_fun, iteratedDeriv_sum (fun j _ ↦ hcd_inner j)]
      have hinner : (∑ j : Fin n, iteratedDeriv β.1 (∑ i : Fin (n - j.1),
            fun s ↦ (c ⟨i.1 + j.1 + 1, by omega⟩ * iteratedDeriv j.1 ω v) *
              iteratedDeriv i.1 (ODE.characteristicSol n c) s) 0) =
          ∑ j : Fin n, (∑ i : Fin (n - j.1), c ⟨i.1 + j.1 + 1, by omega⟩ *
            iteratedDeriv (β.1 + i.1) (ODE.characteristicSol n c) 0) * iteratedDeriv j.1 ω v := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [iteratedDeriv_sum (fun i _ ↦ hcd_term j i), Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [iteratedDeriv_const_mul_field, iteratedDeriv_iteratedDeriv]
        ring
      have hpp : ∀ j : Fin n,
          (∑ i : Fin (n - j.1), c ⟨i.1 + j.1 + 1, by omega⟩ *
            iteratedDeriv (β.1 + i.1) (ODE.characteristicSol n c) 0) =
          if j.1 = β.1 then (1 : 𝕜) else 0 := fun j ↦ (lem_PP hn hlast j.isLt β.isLt).symm
      rw [hinner]
      simp_rw [hpp]
      rw [Finset.sum_eq_single_of_mem β (Finset.mem_univ β)]
      · simp
      · intro j _ hjb
        have hne : j.1 ≠ β.1 := fun h ↦ hjb (Fin.ext h)
        simp [hne]
    rw [hφ_β, hψ_β]
  exact ODE.eqOn_of_isConstCoeffSolOn_of_jetVec_eq hn hlast convex_univ (Set.mem_univ 0)
    (hφ.on Set.univ) (hψ.on Set.univ) hjet (Set.mem_univ u)

/-- Local version of `\Thm{AF}` on any open convex set `I ⊆ ℝ` containing `v` and `u + v`,
proved via the restriction equivalence `ODE.constCoeffSolRestrictEquiv`. -/
theorem thm_AF_on {𝕜 : Type*} [RCLike 𝕜] {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    {n : ℕ} (hn : 1 ≤ n) {c : Fin (n + 1) → 𝕜} (hlast : c (Fin.last n) = 1) {ω : ℝ → 𝕜}
    (hω : ODE.IsConstCoeffSolOn n c I ω) {u v : ℝ} (huv : u + v ∈ I) (hv : v ∈ I) :
    ω (u + v) = ∑ j : Fin n, ∑ i : Fin (n - j.1),
      c ⟨i.1 + j.1 + 1, by omega⟩ * iteratedDeriv i.1 (ODE.characteristicSol n c) u *
        iteratedDeriv j.1 ω v := by
  let e := ODE.constCoeffSolRestrictEquiv hn hlast hI_open hI_conv ⟨v, hv⟩
  let ω_res : ODE.constCoeffSolSpaceOn n c I :=
    ⟨I.domRestrict ω, (ODE.mem_constCoeffSolSpaceOn_restrict_iff n c hI_open ω).mpr hω⟩
  let ωExt : ODE.constCoeffSolSpace n c := e.symm ω_res
  have heqOn : Set.EqOn (ωExt : ℝ → 𝕜) ω I := fun t ht ↦ by
    simpa [ω_res] using ODE.constCoeffSolRestrictEquiv_symm_apply_mem hn hlast hI_open hI_conv
      ⟨v, hv⟩ ω_res ht
  have hev_v : (ωExt : ℝ → 𝕜) =ᶠ[𝓝 v] ω :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨I, hI_open.mem_nhds hv, heqOn⟩
  have hadd := thm_AF hn hlast ωExt.2 u v
  rw [heqOn huv] at hadd
  rw [hadd]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hev_v.iteratedDeriv_eq j.1]

end LemPPAndThmAF

/-! ### 3. Addition-Formula Examples (`\Exa{AFH}`, `\Exa{AFT}`, `\Exa{AFP}`) -/

section Section2Examples

private lemma isConstCoeffSol_real_two {c₀ : ℝ} {f : ℝ → ℝ} (hcd : ContDiff ℝ ⊤ f)
    (h2 : ∀ t, iteratedDeriv 2 f t = -c₀ * f t) :
    f ∈ ODE.constCoeffSolSpace 2 ![c₀, 0, (1 : ℝ)] := by
  rw [ODE.mem_constCoeffSolSpace_iff]
  refine ⟨hcd.of_le le_top, fun t ↦ ?_⟩
  rw [ODE.constCoeffDiffOp_apply, Fin.sum_univ_three]
  simp [h2 t]

/-- **Example AFH** (`\Exa{AFH}`): applying `thm_AF` to `y'' - y = 0` (`c = ![-1, 0, 1]`)
with `ω = Real.cosh` and `ω = Real.sinh` (where `ODE.characteristicSol 2 c = Real.sinh`) yields
the standard hyperbolic addition formulas. -/
theorem exa_AFH (u v : ℝ) :
    let c : Fin 3 → ℝ := ![-1, 0, 1]
    (Real.cosh (u + v) = ∑ j : Fin 2, ∑ i : Fin (2 - j.1),
        c ⟨i.1 + j.1 + 1, by omega⟩ * iteratedDeriv i.1 (ODE.characteristicSol 2 c) u *
          iteratedDeriv j.1 Real.cosh v ∧
      Real.cosh (u + v) = Real.cosh u * Real.cosh v + Real.sinh u * Real.sinh v) ∧
    (Real.sinh (u + v) = ∑ j : Fin 2, ∑ i : Fin (2 - j.1),
        c ⟨i.1 + j.1 + 1, by omega⟩ * iteratedDeriv i.1 (ODE.characteristicSol 2 c) u *
          iteratedDeriv j.1 Real.sinh v ∧
      Real.sinh (u + v) = Real.cosh u * Real.sinh v + Real.sinh u * Real.cosh v) := by
  intro c
  have hlast : c (Fin.last 2) = 1 := rfl
  have hcosh_sol : Real.cosh ∈ ODE.constCoeffSolSpace 2 c :=
    isConstCoeffSol_real_two Real.contDiff_cosh fun t ↦ by
      rw [show (2 : ℕ) = 2 * 1 by rfl, Real.iteratedDeriv_even_cosh 1]; simp
  have hsinh_sol : Real.sinh ∈ ODE.constCoeffSolSpace 2 c :=
    isConstCoeffSol_real_two Real.contDiff_sinh fun t ↦ by
      rw [show (2 : ℕ) = 2 * 1 by rfl, Real.iteratedDeriv_even_sinh 1]; simp
  have hcosh_af := thm_AF (by decide : 1 ≤ 2) hlast hcosh_sol u v
  have hsinh_af := thm_AF (by decide : 1 ≤ 2) hlast hsinh_sol u v
  have hchar : ODE.characteristicSol 2 c = Real.sinh :=
    funext fun s ↦ ODE.characteristicSol_hyperbolic s
  have hc1 : ∀ h, c ⟨1, h⟩ = 0 := fun _ ↦ rfl
  have hc2 : ∀ h, c ⟨2, h⟩ = 1 := fun _ ↦ rfl
  have hs0 : iteratedDeriv 0 Real.sinh u = Real.sinh u := rfl
  have hs1 : iteratedDeriv 1 Real.sinh u = Real.cosh u := by
    rw [iteratedDeriv_one, Real.deriv_sinh]
  have hc0' : iteratedDeriv 0 Real.cosh v = Real.cosh v := rfl
  have hc1' : iteratedDeriv 1 Real.cosh v = Real.sinh v := by
    rw [iteratedDeriv_one, Real.deriv_cosh]
  have hs0' : iteratedDeriv 0 Real.sinh v = Real.sinh v := rfl
  have hs1' : iteratedDeriv 1 Real.sinh v = Real.cosh v := by
    rw [iteratedDeriv_one, Real.deriv_sinh]
  refine ⟨⟨hcosh_af, ?_⟩, ⟨hsinh_af, ?_⟩⟩
  · rw [hcosh_af, hchar, Fin.sum_univ_two]
    dsimp only [Fin.val_zero, Nat.sub_zero, Fin.val_one, Nat.reduceSub]
    rw [Fin.sum_univ_two, Fin.sum_univ_one]
    simp only [Fin.val_zero, Fin.val_one, zero_add, Nat.reduceAdd, add_zero]
    rw [hc1, hc2, hs0, hs1, hc0', hc1']
    ring
  · rw [hsinh_af, hchar, Fin.sum_univ_two]
    dsimp only [Fin.val_zero, Nat.sub_zero, Fin.val_one, Nat.reduceSub]
    rw [Fin.sum_univ_two, Fin.sum_univ_one]
    simp only [Fin.val_zero, Fin.val_one, zero_add, Nat.reduceAdd, add_zero]
    rw [hc1, hc2, hs0, hs1, hs0', hs1']
    ring

/-- **Example AFT** (`\Exa{AFT}`): applying `thm_AF` to `y'' + y = 0` (`c = ![1, 0, 1]`)
with `ω = Real.cos` and `ω = Real.sin` (where `ODE.characteristicSol 2 c = Real.sin`) yields
the standard trigonometric addition formulas. -/
theorem exa_AFT (u v : ℝ) :
    let c : Fin 3 → ℝ := ![1, 0, 1]
    (Real.cos (u + v) = ∑ j : Fin 2, ∑ i : Fin (2 - j.1),
        c ⟨i.1 + j.1 + 1, by omega⟩ * iteratedDeriv i.1 (ODE.characteristicSol 2 c) u *
          iteratedDeriv j.1 Real.cos v ∧
      Real.cos (u + v) = Real.cos u * Real.cos v - Real.sin u * Real.sin v) ∧
    (Real.sin (u + v) = ∑ j : Fin 2, ∑ i : Fin (2 - j.1),
        c ⟨i.1 + j.1 + 1, by omega⟩ * iteratedDeriv i.1 (ODE.characteristicSol 2 c) u *
          iteratedDeriv j.1 Real.sin v ∧
      Real.sin (u + v) = Real.cos u * Real.sin v + Real.sin u * Real.cos v) := by
  intro c
  have hlast : c (Fin.last 2) = 1 := rfl
  have hcos_sol : Real.cos ∈ ODE.constCoeffSolSpace 2 c :=
    isConstCoeffSol_real_two Real.contDiff_cos fun t ↦ by
      rw [show (2 : ℕ) = 2 * 1 by rfl, Real.iteratedDeriv_even_cos 1]; simp
  have hsin_sol : Real.sin ∈ ODE.constCoeffSolSpace 2 c :=
    isConstCoeffSol_real_two Real.contDiff_sin fun t ↦ by
      rw [show (2 : ℕ) = 2 * 1 by rfl, Real.iteratedDeriv_even_sin 1]; simp
  have hcos_af := thm_AF (by decide : 1 ≤ 2) hlast hcos_sol u v
  have hsin_af := thm_AF (by decide : 1 ≤ 2) hlast hsin_sol u v
  have hchar : ODE.characteristicSol 2 c = Real.sin :=
    funext fun s ↦ ODE.characteristicSol_trig s
  have hc1 : ∀ h, c ⟨1, h⟩ = 0 := fun _ ↦ rfl
  have hc2 : ∀ h, c ⟨2, h⟩ = 1 := fun _ ↦ rfl
  have hs0 : iteratedDeriv 0 Real.sin u = Real.sin u := rfl
  have hs1 : iteratedDeriv 1 Real.sin u = Real.cos u := by
    rw [iteratedDeriv_one, Real.deriv_sin]
  have hc0' : iteratedDeriv 0 Real.cos v = Real.cos v := rfl
  have hc1' : iteratedDeriv 1 Real.cos v = -Real.sin v := by
    rw [iteratedDeriv_one, Real.deriv_cos]
  have hs0' : iteratedDeriv 0 Real.sin v = Real.sin v := rfl
  have hs1' : iteratedDeriv 1 Real.sin v = Real.cos v := by
    rw [iteratedDeriv_one, Real.deriv_sin]
  refine ⟨⟨hcos_af, ?_⟩, ⟨hsin_af, ?_⟩⟩
  · rw [hcos_af, hchar, Fin.sum_univ_two]
    dsimp only [Fin.val_zero, Nat.sub_zero, Fin.val_one, Nat.reduceSub]
    rw [Fin.sum_univ_two, Fin.sum_univ_one]
    simp only [Fin.val_zero, Fin.val_one, zero_add, Nat.reduceAdd, add_zero]
    rw [hc1, hc2, hs0, hs1, hc0', hc1']
    ring
  · rw [hsin_af, hchar, Fin.sum_univ_two]
    dsimp only [Fin.val_zero, Nat.sub_zero, Fin.val_one, Nat.reduceSub]
    rw [Fin.sum_univ_two, Fin.sum_univ_one]
    simp only [Fin.val_zero, Fin.val_one, zero_add, Nat.reduceAdd, add_zero]
    rw [hc1, hc2, hs0, hs1, hs0', hs1']
    ring

/-- **Example AFP** (`\Exa{AFP}`): applying `thm_AF` to `y^{(n)} = 0` with `ω(t) = t ^ k`
(`k < n`) and `ω_c(t) = t ^ (n - 1) / (n - 1)!` recovers the paper's double sum and the binomial
theorem `(u + v) ^ k = ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * u ^ (k - i) * v ^ i`. -/
theorem exa_AFP {n : ℕ} (hn : 1 ≤ n) {k : ℕ} (hk : k < n) (u v : ℝ) :
    let c : Fin (n + 1) → ℝ := fun m ↦ if m = Fin.last n then 1 else 0
    ((u + v) ^ k = ∑ j : Fin n, ∑ i : Fin (n - j.1),
        c ⟨i.1 + j.1 + 1, by omega⟩ * iteratedDeriv i.1 (ODE.characteristicSol n c) u *
          iteratedDeriv j.1 (fun t : ℝ ↦ t ^ k) v) ∧
    ((u + v) ^ k = ∑ j : Fin n, ∑ i : Fin (min k (n - 1 - j.1) + 1),
        c ⟨i.1 + j.1 + 1, by omega⟩ *
          ((k.factorial : ℝ) * u ^ (k - i.1) / ((k - i.1).factorial : ℝ)) *
          (v ^ (n - j.1 - 1) / ((n - j.1 - 1).factorial : ℝ))) ∧
    ((u + v) ^ k = ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * u ^ (k - i) * v ^ i) := by
  intro c
  have hlast : c (Fin.last n) = 1 := by simp [c]
  have hω : (fun t : ℝ ↦ t ^ k) ∈ ODE.constCoeffSolSpace n c := by
    rw [ODE.mem_constCoeffSolSpace_iff]
    refine ⟨(contDiff_id.pow k).of_le le_top, fun t ↦ ?_⟩
    rw [ODE.constCoeffDiffOp_apply, Finset.sum_eq_single_of_mem (Fin.last n) (Finset.mem_univ _)]
    · rw [hlast, one_mul]
      change iteratedDeriv n (· ^ k) t = 0
      rw [iteratedDeriv_pow, Nat.descFactorial_eq_zero_iff_lt.mpr hk]
      simp
    · intro m _ hm
      simp [c, hm]
  have hAF := thm_AF hn hlast hω u v
  have hchar : ODE.characteristicSol n c = fun t : ℝ ↦ t ^ (n - 1) / ((n - 1).factorial : ℝ) :=
    funext fun t ↦ ODE.characteristicSol_pureDeriv hn t
  have hderiv_char : ∀ (i : ℕ), i < n →
      iteratedDeriv i (ODE.characteristicSol n c) u =
        u ^ (n - 1 - i) / ((n - 1 - i).factorial : ℝ) := fun i hi ↦ by
    rw [hchar, show (fun t : ℝ ↦ t ^ (n - 1) / ((n - 1).factorial : ℝ)) =
        (((n - 1).factorial : ℝ)⁻¹) • (fun t : ℝ ↦ t ^ (n - 1)) from
      funext fun t ↦ by simp [div_eq_inv_mul]]
    rw [iteratedDeriv_const_smul_field]
    change (((n - 1).factorial : ℝ)⁻¹) * iteratedDeriv i (· ^ (n - 1)) u = _
    rw [iteratedDeriv_pow]
    have hin : i ≤ n - 1 := by omega
    have hfac1 : ((n - 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 1))
    have hfac2 : ((n - 1 - i).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 1 - i))
    have hdesc : (n - 1).descFactorial i = (n - 1).choose i * i.factorial :=
      (Nat.descFactorial_eq_factorial_mul_choose (n - 1) i).trans (mul_comm _ _)
    have hmul : ((n - 1).descFactorial i * (n - 1 - i).factorial : ℝ) =
        ((n - 1).factorial : ℝ) := by
      exact_mod_cast (by rw [hdesc]; exact Nat.choose_mul_factorial_mul_factorial hin)
    calc ((n - 1).factorial : ℝ)⁻¹ * (((n - 1).descFactorial i : ℝ) * u ^ (n - 1 - i))
        = (((n - 1).descFactorial i : ℝ) / ((n - 1).factorial : ℝ)) * u ^ (n - 1 - i) := by ring
      _ = ((n - 1 - i).factorial : ℝ)⁻¹ * u ^ (n - 1 - i) := by
          congr 1
          rw [div_eq_iff hfac1, ← hmul]
          field_simp [hfac2]
      _ = u ^ (n - 1 - i) / ((n - 1 - i).factorial : ℝ) := by ring
  have hbinom_mid : (u + v) ^ k =
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * u ^ j * v ^ (k - j) := by
    rw [hAF]
    have h1 : (∑ j : Fin n, ∑ i : Fin (n - j.1),
          c ⟨i.1 + j.1 + 1, by omega⟩ * iteratedDeriv i.1 (ODE.characteristicSol n c) u *
            iteratedDeriv j.1 (fun t : ℝ ↦ t ^ k) v) =
        ∑ j : Fin n, iteratedDeriv (n - 1 - j.1) (ODE.characteristicSol n c) u *
          iteratedDeriv j.1 (fun t : ℝ ↦ t ^ k) v := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single_of_mem ⟨n - 1 - j.1, by omega⟩ (Finset.mem_univ _)]
      · have hidx : (⟨n - 1 - j.1 + j.1 + 1, by omega⟩ : Fin (n + 1)) = Fin.last n :=
          Fin.ext (by simp; omega)
        rw [hidx, hlast, one_mul]
      · intro i _ hine
        have hne : i.1 ≠ n - 1 - j.1 := fun h ↦ hine (Fin.ext h)
        have hc0 : c ⟨i.1 + j.1 + 1, by omega⟩ = 0 := by
          simp only [c, Fin.ext_iff, Fin.val_last]
          split_ifs with h
          · exact absurd (by omega) hne
          · rfl
        rw [hc0, zero_mul, zero_mul]
    rw [h1, show (∑ j : Fin n, iteratedDeriv (n - 1 - j.1) (ODE.characteristicSol n c) u *
          iteratedDeriv j.1 (fun t : ℝ ↦ t ^ k) v) =
        ∑ j ∈ Finset.range n, if hj : j < n then
          iteratedDeriv (n - 1 - j) (ODE.characteristicSol n c) u *
            iteratedDeriv j (fun t : ℝ ↦ t ^ k) v
        else 0 from by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ by simp]
    have hsplit : k + 1 ≤ n := hk
    rw [← Finset.sum_range_add_sum_Ico _ hsplit]
    have htail : ∑ j ∈ Finset.Ico (k + 1) n,
        (if hj : j < n then
          iteratedDeriv (n - 1 - j) (ODE.characteristicSol n c) u *
            iteratedDeriv j (fun t : ℝ ↦ t ^ k) v
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_Ico] at hj
      split_ifs
      · change _ * iteratedDeriv j (· ^ k) v = 0
        rw [iteratedDeriv_pow, Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
        simp
      · rfl
    rw [htail, add_zero]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [dite_eq_left (by omega)]
    rw [hderiv_char (n - 1 - j) (by omega), show n - 1 - (n - 1 - j) = j by omega]
    change (u ^ j / (j.factorial : ℝ)) * iteratedDeriv j (· ^ k) v = _
    rw [iteratedDeriv_pow]
    have hdesc : (k.descFactorial j : ℝ) = (k.choose j : ℝ) * (j.factorial : ℝ) := by
      exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose k j).trans (mul_comm _ _)
    have hj0 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    rw [hdesc]
    field_simp [hj0]
  have hbinom : (u + v) ^ k =
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * u ^ (k - i) * v ^ i := by
    rw [hbinom_mid]
    rw [← Finset.sum_range_reflect (fun i ↦ (k.choose i : ℝ) * u ^ (k - i) * v ^ i) (k + 1)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [Nat.succ_sub_succ_eq_sub, tsub_zero, Nat.choose_symm (by omega),
      Nat.sub_sub_self (by omega)]
  have hpaper : (u + v) ^ k = ∑ j : Fin n, ∑ i : Fin (min k (n - 1 - j.1) + 1),
      c ⟨i.1 + j.1 + 1, by omega⟩ *
        ((k.factorial : ℝ) * u ^ (k - i.1) / ((k - i.1).factorial : ℝ)) *
        (v ^ (n - j.1 - 1) / ((n - j.1 - 1).factorial : ℝ)) := by
    rw [hbinom]
    have hcollapse : (∑ j : Fin n, ∑ i : Fin (min k (n - 1 - j.1) + 1),
          c ⟨i.1 + j.1 + 1, by omega⟩ *
            ((k.factorial : ℝ) * u ^ (k - i.1) / ((k - i.1).factorial : ℝ)) *
            (v ^ (n - j.1 - 1) / ((n - j.1 - 1).factorial : ℝ))) =
        ∑ j ∈ Finset.Ico (n - 1 - k) n,
          (k.choose (n - 1 - j) : ℝ) * u ^ (k - (n - 1 - j)) * v ^ (n - j - 1) := by
      have hterm : ∀ j : Fin n, (∑ i : Fin (min k (n - 1 - j.1) + 1),
            c ⟨i.1 + j.1 + 1, by omega⟩ *
              ((k.factorial : ℝ) * u ^ (k - i.1) / ((k - i.1).factorial : ℝ)) *
              (v ^ (n - j.1 - 1) / ((n - j.1 - 1).factorial : ℝ))) =
          if n - 1 - k ≤ j.1 then
            (k.choose (n - 1 - j.1) : ℝ) * u ^ (k - (n - 1 - j.1)) * v ^ (n - j.1 - 1)
          else 0 := fun j ↦ by
        by_cases hj_lo : n - 1 - k ≤ j.1
        · simp only [hj_lo, ↓reduceIte]
          have hi_lt : n - 1 - j.1 < min k (n - 1 - j.1) + 1 := by omega
          rw [Finset.sum_eq_single_of_mem ⟨n - 1 - j.1, hi_lt⟩ (Finset.mem_univ _)]
          · have hidx : (⟨n - 1 - j.1 + j.1 + 1, by omega⟩ : Fin (n + 1)) = Fin.last n :=
              Fin.ext (by simp; omega)
            rw [hidx, hlast, one_mul]
            dsimp only
            have hchoose : (k.choose (n - 1 - j.1) * (n - 1 - j.1).factorial *
                (k - (n - 1 - j.1)).factorial : ℝ) = (k.factorial : ℝ) := by
              exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : n - 1 - j.1 ≤ k)
            have hf1 : ((k - (n - 1 - j.1)).factorial : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            have hf2 : ((n - j.1 - 1).factorial : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            have hsub : n - 1 - j.1 = n - j.1 - 1 := by omega
            field_simp [hf1, hf2]
            rw [← hchoose, hsub]
            ring
          · intro i _ hine
            have hne : i.1 ≠ n - 1 - j.1 := fun h ↦ hine (Fin.ext h)
            have hc0 : c ⟨i.1 + j.1 + 1, by omega⟩ = 0 := by
              simp only [c, Fin.ext_iff, Fin.val_last]
              split_ifs with h
              · exact absurd (by omega) hne
              · rfl
            rw [hc0, zero_mul, zero_mul]
        · simp only [hj_lo, ↓reduceIte]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hc0 : c ⟨i.1 + j.1 + 1, by omega⟩ = 0 := by
            simp only [c, Fin.ext_iff, Fin.val_last]
            split_ifs with h
            · have hi_lt := i.isLt
              omega
            · rfl
          rw [hc0, zero_mul, zero_mul]
      simp_rw [hterm]
      rw [Fin.sum_univ_eq_sum_range (fun j ↦
        if n - 1 - k ≤ j then
          (k.choose (n - 1 - j) : ℝ) * u ^ (k - (n - 1 - j)) * v ^ (n - j - 1)
        else 0)]
      have hsplit2 : n - 1 - k ≤ n := by omega
      rw [← Finset.sum_range_add_sum_Ico _ hsplit2]
      have hzero_lo : ∑ j ∈ Finset.range (n - 1 - k),
          (if n - 1 - k ≤ j then
            (k.choose (n - 1 - j) : ℝ) * u ^ (k - (n - 1 - j)) * v ^ (n - j - 1)
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        simp [show ¬ n - 1 - k ≤ j by omega]
      rw [hzero_lo, zero_add]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Ico] at hj
      simp [hj.1]
    rw [hcollapse, Finset.sum_Ico_eq_sum_range, show n - (n - 1 - k) = k + 1 by omega]
    rw [← Finset.sum_range_reflect (fun i ↦ (k.choose i : ℝ) * u ^ (k - i) * v ^ i) (k + 1)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hidx : n - 1 - (n - 1 - k + j) = k + 1 - 1 - j := by omega
    have hidx2 : n - (n - 1 - k + j) - 1 = k + 1 - 1 - j := by omega
    rw [hidx, hidx2]
  exact ⟨hAF, hpaper, hbinom⟩

end Section2Examples

/-! ### 4. Generalized Taylor Standard Hermite Base (`\Exa{4+}`) -/

section Example4Plus

/-- The **generalized Taylor standard Hermite base** at node `a` for
`ODE.constCoeffSolSpaceOn n c I`:
`χ 0 j t = ∑ i : Fin (n - j.1), c ⟨i.1 + j.1 + 1, _⟩ * ω_c^{(i)}(t - a)`. -/
noncomputable def generalizedTaylorHermiteBase (I : Set ℝ) {n : ℕ} (c : Fin (n + 1) → ℂ)
    (a : ℝ) : Fin 1 → Fin n → (I → ℂ) :=
  fun _ j t ↦ ∑ i : Fin (n - j.1),
    c ⟨i.1 + j.1 + 1, by omega⟩ * iteratedDeriv i.1 (ODE.characteristicSol n c) (t.1 - a)

/-- Explicit defining formula for `HermiteInterp.generalizedTaylorHermiteBase`. -/
theorem generalizedTaylorHermiteBase_def (I : Set ℝ) {n : ℕ} (c : Fin (n + 1) → ℂ) (a : ℝ) :
    generalizedTaylorHermiteBase I c a = fun _ j t ↦ ∑ i : Fin (n - j.1),
      c ⟨i.1 + j.1 + 1, by omega⟩ * iteratedDeriv i.1 (ODE.characteristicSol n c) (t.1 - a) :=
  rfl

/-- Evaluation formula for `HermiteInterp.generalizedTaylorHermiteBase`. -/
@[simp, grind =]
theorem generalizedTaylorHermiteBase_apply (I : Set ℝ) {n : ℕ} (c : Fin (n + 1) → ℂ) (a : ℝ)
    (α : Fin 1) (j : Fin n) (t : I) :
    generalizedTaylorHermiteBase I c a α j t = ∑ i : Fin (n - j.1),
      c ⟨i.1 + j.1 + 1, by omega⟩ * iteratedDeriv i.1 (ODE.characteristicSol n c) (t.1 - a) :=
  rfl

/-- **Example 4+** (`\Exa{4+}`): for `1 ≤ n`, monic `c`, and a single node `a` in an open set
`I`, `generalizedTaylorHermiteBase I c a` forms the standard Hermite base of
`ODE.constCoeffSolSpaceOn n c I` with respect to `(fun _ ↦ a, fun _ ↦ n)`. -/
theorem exa_4_plus {I : Set ℝ} (hI : IsOpen I) {n : ℕ} (hn : 1 ≤ n)
    {c : Fin (n + 1) → ℂ} (hlast : c (Fin.last n) = 1) {a : ℝ} (ha : a ∈ I) :
    IsStandardHermiteBase I (fun _ ↦ a) (fun _ ↦ n)
      (ODE.constCoeffSolSpaceOn n c I) (generalizedTaylorHermiteBase I c a) := by
  let f : Fin n → ℝ → ℂ := fun j t ↦ ∑ i : Fin (n - j.1),
    c ⟨i.1 + j.1 + 1, by omega⟩ * iteratedDeriv i.1 (ODE.characteristicSol n c) (t - a)
  have hf_eq : ∀ (α : Fin 1) (j : Fin n),
      generalizedTaylorHermiteBase I c a α j = I.domRestrict (f j) := fun _ _ ↦ rfl
  refine ⟨fun α j ↦ ?_, fun k l α j ↦ ?_⟩
  · rw [hf_eq α j, ODE.mem_constCoeffSolSpaceOn_restrict_iff n c hI (f j)]
    refine ODE.IsConstCoeffSol.on ?_ I
    have hf_sum : f j = ∑ i : Fin (n - j.1),
        c ⟨i.1 + j.1 + 1, by omega⟩ •
          fun t : ℝ ↦ iteratedDeriv i.1 (ODE.characteristicSol n c) (t - a) := by
      ext t
      simp only [f, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hf_sum]
    refine ODE.IsConstCoeffSol.sum _ fun i _ ↦ ?_
    have hsol_i : ODE.IsConstCoeffSol n c (iteratedDeriv i.1 (ODE.characteristicSol n c)) :=
      (ODE.isConstCoeffSol_characteristicSol hn hlast).iteratedDeriv
        ((ODE.contDiff_characteristicSol n c).of_le le_top)
    have hshift : ODE.IsConstCoeffSol n c
        (fun t : ℝ ↦ iteratedDeriv i.1 (ODE.characteristicSol n c) (t - a)) := by
      simpa only [sub_eq_add_neg] using hsol_i.comp_add_const (-a)
    exact hshift.smul _
  · rw [Fin.eq_zero k, Fin.eq_zero α, hf_eq 0 j, ODE.iteratedDerivOn_restrict hI l.1 (f j) ha]
    have hf_fun : f j = ∑ i : Fin (n - j.1),
        fun t : ℝ ↦ c ⟨i.1 + j.1 + 1, by omega⟩ *
          iteratedDeriv i.1 (ODE.characteristicSol n c) (t - a) := by
      ext t
      simp only [f, Finset.sum_apply]
    have hcd : ∀ i ∈ (Finset.univ : Finset (Fin (n - j.1))), ContDiffAt ℝ l.1
        (fun t : ℝ ↦ c ⟨i.1 + j.1 + 1, by omega⟩ *
          iteratedDeriv i.1 (ODE.characteristicSol n c) (t - a)) a := fun i _ ↦ by
      refine contDiffAt_const.mul ?_
      have hcomp : ContDiff ℝ l.1
          (fun t : ℝ ↦ iteratedDeriv i.1 (ODE.characteristicSol n c) (t - a)) := by
        have hcd_i : ContDiff ℝ l.1 (iteratedDeriv i.1 (ODE.characteristicSol n c)) :=
          contDiff_iff_contDiffAt.mpr fun t ↦ contDiffAt_iteratedDeriv_real
            ((ODE.contDiff_characteristicSol n c).contDiffAt.of_le le_top)
        exact hcd_i.comp (contDiff_id.sub contDiff_const)
      exact hcomp.contDiffAt
    rw [hf_fun, iteratedDeriv_sum hcd]
    have hterm : (∑ i : Fin (n - j.1), iteratedDeriv l.1 (fun t : ℝ ↦
          c ⟨i.1 + j.1 + 1, by omega⟩ *
            iteratedDeriv i.1 (ODE.characteristicSol n c) (t - a)) a) =
        ∑ i : Fin (n - j.1),
          c ⟨i.1 + j.1 + 1, by omega⟩ *
            iteratedDeriv (l.1 + i.1) (ODE.characteristicSol n c) 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [iteratedDeriv_const_mul_field]
      congr 1
      rw [congrFun (iteratedDeriv_comp_sub_const l.1
          (iteratedDeriv i.1 (ODE.characteristicSol n c)) a) a, sub_self,
        iteratedDeriv_iteratedDeriv]
    rw [hterm, ← lem_PP hn hlast j.isLt l.isLt]
    simp only [true_and, eq_comm]

/-- **Linear independence** of `generalizedTaylorHermiteBase I c a` on any open set `I` containing
`a`. -/
theorem exa_4_plus_linearIndependent {I : Set ℝ} (hI : IsOpen I) {n : ℕ} (hn : 1 ≤ n)
    {c : Fin (n + 1) → ℂ} (hlast : c (Fin.last n) = 1) {a : ℝ} (ha : a ∈ I) :
    LinearIndependent ℂ
      (fun p : Σ _ : Fin 1, Fin n ↦ generalizedTaylorHermiteBase I c a p.1 p.2) :=
  (exa_4_plus hI hn hlast ha).linearIndependent hI (fun _ ↦ ha) (fun _ ↦ by omega)
    (ODE.constCoeffSolSpaceOn_le_contDiffOnSpace n c I)

/-- **Spanning property** of `generalizedTaylorHermiteBase I c a` on any open order-connected set
`I` containing `a`. -/
theorem exa_4_plus_span_eq {I : Set ℝ} (hI : IsOpen I) (hIc : I.OrdConnected) {n : ℕ} (hn : 1 ≤ n)
    {c : Fin (n + 1) → ℂ} (hlast : c (Fin.last n) = 1) {a : ℝ} (ha : a ∈ I) :
    Submodule.span ℂ
        (Set.range fun p : Σ _ : Fin 1, Fin n ↦ generalizedTaylorHermiteBase I c a p.1 p.2) =
      ODE.constCoeffSolSpaceOn n c I :=
  (exa_4_plus hI hn hlast ha).span_eq hI (fun _ ↦ ha) (fun _ ↦ by omega)
    (ODE.constCoeffSolSpaceOn_le_contDiffOnSpace n c I) hn (by simp)
    (ODE.finrank_constCoeffSolSpaceOn hn hlast hI (convex_iff_ordConnected.mpr hIc) ⟨a, ha⟩)

end Example4Plus

end Papers.arxiv_2412_07925.HermiteInterp
