module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Taekyun Kim and Dae San Kim, "Generalization of Spivey's
recurrence relation", arXiv:2404.02413v1 (2024-04-02),
https://arxiv.org/abs/2404.02413v1. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2404.02413/README.md. -/

public import PaperLib.Combinatorics.Enumerative.RBell
public import Papers.arxiv_2404_02413.ProbabilisticRBell

import Mathlib.Probability.HasLawExists
import Mathlib.Probability.Independence.Integration
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Generalization of Spivey's Recurrence Relation for Probabilistic $r$-Bell Polynomials

This module establishes the generalized Spivey recurrence relation for the probabilistic
$r$-Bell polynomials $\phi_{n,r}^{Y}(y)$ associated with a real-valued random variable $Y$ whose
moment-generating function exists in a neighborhood of the origin, together with its specializations
to probabilistic Bell polynomials $\phi_{n}^{Y}(y)$, probabilistic Bell numbers $\phi_{n}^{Y}$,
classical $r$-Bell and Touchard polynomials ($Y \equiv 1$), classical Bell numbers (Spivey's
recurrence), and the $n = 1$ binomial recurrence.

## Main declarations

- **Classical constant-$1$ bridges**:
  `Papers.arxiv_2404_02413.probRBellPoly_const_one_eq_rBellPoly`,
  `Papers.arxiv_2404_02413.probRBell_const_one_eq_rBell`,
  `Papers.arxiv_2404_02413.probBell_const_one_eq_bell`.
- **Positive-tuple multinomial and i.i.d. joint-moment identities**:
  `Papers.arxiv_2404_02413.sum_posCompositionsOfLength_eq_sum_finAntidiagonal_pos`,
  `Papers.arxiv_2404_02413.sum_finAntidiagonal_pos_multinomial`,
  `Papers.arxiv_2404_02413.integral_partialSum_pow_mul_prod_pow`.
- **Probabilistic generalizations of Spivey's recurrence relation**:
  `Papers.arxiv_2404_02413.probRBellPoly_add`,
  `Papers.arxiv_2404_02413.probRBellPoly_add_posCompositions`,
  `Papers.arxiv_2404_02413.probBellPoly_add`,
  `Papers.arxiv_2404_02413.probBell_add`.
- **Classical and $n = 1$ specializations and non-constant witness**:
  `Papers.arxiv_2404_02413.probRBellPoly_const_one_add`,
  `Papers.arxiv_2404_02413.probBellPoly_const_one_add`,
  `Papers.arxiv_2404_02413.probBell_const_one_add`,
  `Papers.arxiv_2404_02413.probRBellPoly_add_one_right`,
  `Papers.arxiv_2404_02413.exists_probRBellPoly_spivey_nonconstant_witness`.

## Source correspondence

In `main.tex` (`arXiv:2404.02413v1`):
- Abstract and Section 1–2 bridges (lines 60, 77, 198):
  `probRBellPoly_const_one_eq_rBellPoly`, `probRBell_const_one_eq_rBell`,
  `probBell_const_one_eq_bell`.
- Section 2, Theorem 2.5 and $Y = 1$ reduction to `\eqref{9}` (lines 239–281,
  `\eqref{27}`–`\eqref{29}`): `probBell_add`, `probBell_const_one_add`,
  `sum_finAntidiagonal_pos_multinomial`, `integral_partialSum_pow_mul_prod_pow`.
- Section 2, Theorem 2.6 and $Y = 1$ reduction `\eqref{34-1}` (lines 282–326,
  `\eqref{30}`–`\eqref{34}`): `probBellPoly_add`, `probBellPoly_const_one_add`.
- Section 1 `\eqref{0}` and Section 2, Theorem 2.7, $Y = 1$ reduction, and $n = 1$ reduction
  (lines 73–76, 327–360, `\eqref{35}`–`\eqref{36}`): `probRBellPoly_add`,
  `probRBellPoly_add_posCompositions`, `probRBellPoly_const_one_add`,
  `probRBellPoly_add_one_right`.
-/

@[expose] public section

open MeasureTheory Finset ProbabilityTheory
open scoped ProbabilityTheory

namespace Papers.arxiv_2404_02413

/-! ### 1. Constant-$1$ bridges to classical $r$-Bell polynomials and numbers -/

/-- When $Y \equiv 1$ on a probability space $(\Omega, \mu)$, the probabilistic $r$-Bell polynomial
`probRBellPoly r (fun _ ↦ 1) μ n x` coincides with the classical $r$-Bell polynomial
`Combinatorics.rBellPoly r n x`. -/
theorem probRBellPoly_const_one_eq_rBellPoly {Ω : Type*} [MeasurableSpace Ω] (r : ℕ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) (x : ℝ) :
    probRBellPoly r (fun _ : Ω ↦ (1 : ℝ)) μ n x = Combinatorics.rBellPoly r n x := by
  rw [probRBellPoly_const_one, Combinatorics.rBellPoly_def]

/-- When $Y \equiv 1$ on a probability space $(\Omega, \mu)$, the probabilistic $r$-Bell number
`probRBell r (fun _ ↦ 1) μ n` coincides with `(Nat.rBell r n : ℝ)`. -/
theorem probRBell_const_one_eq_rBell {Ω : Type*} [MeasurableSpace Ω] (r : ℕ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (n : ℕ) :
    probRBell r (fun _ : Ω ↦ (1 : ℝ)) μ n = (Nat.rBell r n : ℝ) := by
  rw [probRBell_def, probRBellPoly_const_one_eq_rBellPoly, Combinatorics.rBellPoly_one]

/-- When $Y \equiv 1$ on a probability space $(\Omega, \mu)$, the probabilistic Bell number
`probBell (fun _ ↦ 1) μ n` coincides with the classical Bell number `(Nat.bell n : ℝ)`. -/
theorem probBell_const_one_eq_bell {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (n : ℕ) :
    probBell (fun _ : Ω ↦ (1 : ℝ)) μ n = (Nat.bell n : ℝ) := by
  rw [← probRBell_zero_left, probRBell_const_one_eq_rBell, Nat.rBell_zero_left]

/-! ### 2. Positive-tuple multinomial and i.i.d. joint-moment identities -/

/-- Reindexing any sum over `Combinatorics.posCompositionsOfLength k l` along `List.ofFn` as a sum
over strictly positive $k$-tuples in `Finset.finAntidiagonal k l`. -/
theorem sum_posCompositionsOfLength_eq_sum_finAntidiagonal_pos {α : Type*} [AddCommMonoid α]
    (k l : ℕ) (F : List ℕ → α) :
    ∑ L ∈ Combinatorics.posCompositionsOfLength k l, F L =
      ∑ c ∈ (Finset.finAntidiagonal k l).filter (fun c ↦ ∀ i, 0 < c i), F (List.ofFn c) := by
  refine Finset.sum_nbij' (fun L (i : Fin k) ↦ L.getD i.1 0) List.ofFn ?_ ?_ ?_ ?_ ?_
  · intro L hL
    rcases Combinatorics.mem_posCompositionsOfLength_iff.mp hL with ⟨hlen, hpos, hsum⟩
    have hofFn : List.ofFn (fun i : Fin k ↦ L.getD i.1 0) = L := by
      refine List.ext_getElem (by rw [List.length_ofFn, hlen]) fun m hm₁ hm₂ ↦ ?_
      rw [List.getElem_ofFn, List.getD_eq_getElem _ _ hm₂]
    rw [Finset.mem_filter, Finset.mem_finAntidiagonal]
    refine ⟨?_, fun i ↦ ?_⟩
    · have hs := congrArg List.sum hofFn
      rwa [List.sum_ofFn, hsum] at hs
    · have hi : i.1 < L.length := by omega
      dsimp only
      rw [List.getD_eq_getElem _ _ hi]
      exact hpos _ (List.getElem_mem hi)
  · intro c hc
    rcases Finset.mem_filter.mp hc with ⟨hsum, hpos⟩
    rw [Finset.mem_finAntidiagonal] at hsum
    rw [Combinatorics.mem_posCompositionsOfLength_iff]
    refine ⟨List.length_ofFn, fun x hx ↦ ?_, by rw [List.sum_ofFn, hsum]⟩
    rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩
    exact hpos i
  · intro L hL
    have hlen : L.length = k := (Combinatorics.mem_posCompositionsOfLength_iff.mp hL).1
    refine List.ext_getElem (by rw [List.length_ofFn, hlen]) fun m hm₁ hm₂ ↦ ?_
    rw [List.getElem_ofFn, List.getD_eq_getElem _ _ hm₂]
  · intro c _
    ext i
    have hi : i.1 < (List.ofFn c).length := by simp
    rw [List.getD_eq_getElem _ _ hi, List.getElem_ofFn]
  · intro L hL
    have hlen : L.length = k := (Combinatorics.mem_posCompositionsOfLength_iff.mp hL).1
    congr 1
    refine List.ext_getElem (by rw [hlen, List.length_ofFn]) fun m hm₁ hm₂ ↦ ?_
    rw [List.getElem_ofFn, List.getD_eq_getElem _ _ hm₁]

private lemma listMultinomial_ofFn {k : ℕ} (c : Fin k → ℕ) :
    Nat.listMultinomial (List.ofFn c) = Nat.multinomial Finset.univ c := by
  have hpos : 0 < ∏ i : Fin k, (c i).factorial :=
    Finset.prod_pos fun i _ ↦ Nat.factorial_pos (c i)
  apply Nat.eq_of_mul_eq_mul_right hpos
  have hprod : ((List.ofFn c).map Nat.factorial).prod = ∏ i : Fin k, (c i).factorial := by
    rw [List.map_ofFn, List.prod_ofFn]
    rfl
  calc
    Nat.listMultinomial (List.ofFn c) * ∏ i : Fin k, (c i).factorial
      = Nat.listMultinomial (List.ofFn c) * ((List.ofFn c).map Nat.factorial).prod := by
        rw [hprod]
    _ = (List.ofFn c).sum.factorial := Nat.listMultinomial_mul_prod_factorial (List.ofFn c)
    _ = (∑ i : Fin k, c i).factorial := by rw [List.sum_ofFn]
    _ = (∏ i : Fin k, (c i).factorial) * Nat.multinomial Finset.univ c :=
        (Nat.multinomial_spec Finset.univ c).symm
    _ = Nat.multinomial Finset.univ c * ∏ i : Fin k, (c i).factorial := mul_comm _ _

/-- Summing multinomial coefficients over all strictly positive $k$-tuples of natural numbers with
sum $l$ yields $k! \genfrac{\{}{\}}{0pt}{}{l}{k}$. -/
theorem sum_finAntidiagonal_pos_multinomial (k l : ℕ) :
    ∑ c ∈ (Finset.finAntidiagonal k l).filter (fun c ↦ ∀ i, 0 < c i),
      Nat.multinomial Finset.univ c = k.factorial * l.stirlingSecond k := by
  rw [← Nat.sum_posCompositionsOfLength_listMultinomial k l,
    sum_posCompositionsOfLength_eq_sum_finAntidiagonal_pos]
  exact Finset.sum_congr rfl fun c _ ↦ (listMultinomial_ofFn c).symm

private lemma integrable_and_integral_prod_range_pow {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ} {Y_seq : ℕ → Ω → ℝ}
    (hY : 0 ∈ interior (integrableExpSet Y μ)) (h_indep : iIndepFun Y_seq μ)
    (h_ident : ∀ i, IdentDistrib (Y_seq i) Y μ μ) (e : ℕ → ℕ) :
    ∀ k : ℕ, Integrable (fun ω ↦ ∏ i ∈ Finset.range k, Y_seq i ω ^ e i) μ ∧
      (∫ ω, (∏ i ∈ Finset.range k, Y_seq i ω ^ e i) ∂μ) =
        ∏ i ∈ Finset.range k, μ[Y ^ e i] := by
  let Z : ℕ → Ω → ℝ := fun i ω ↦ Y_seq i ω ^ e i
  have hZ_indep : iIndepFun Z μ :=
    h_indep.comp (fun i x ↦ x ^ e i) (fun i ↦ measurable_id.pow_const (e i))
  have hZ_meas : ∀ i, AEMeasurable (Z i) μ :=
    fun i ↦ ((h_ident i).aemeasurable_fst).pow_const (e i)
  have hZ_int : ∀ i, Integrable (Z i) μ := fun i ↦
    ((h_ident i).pow).symm.integrable_snd
      (integrable_pow_of_mem_interior_integrableExpSet hY (e i))
  have hZ_exp : ∀ i, μ[Z i] = μ[Y ^ e i] := fun i ↦ ((h_ident i).pow).integral_eq
  intro k
  induction k with
  | zero =>
    simp only [Finset.prod_range_zero, integral_const, probReal_univ, smul_eq_mul, one_mul]
    exact ⟨integrable_const 1, trivial⟩
  | succ k ih =>
    have hind : IndepFun (∏ i ∈ Finset.range k, Z i) (Z k) μ :=
      hZ_indep.indepFun_prod_range_succ₀ hZ_meas k
    have hprod_eq : (∏ i ∈ Finset.range k, Z i) = fun ω ↦ ∏ i ∈ Finset.range k, Z i ω := by
      ext ω
      exact Finset.prod_apply ω (Finset.range k) Z
    have hint_k : Integrable (∏ i ∈ Finset.range k, Z i) μ := by
      rw [hprod_eq]
      exact ih.1
    have hint_succ : Integrable (fun ω ↦ ∏ i ∈ Finset.range (k + 1), Z i ω) μ := by
      have hm := hind.integrable_mul hint_k (hZ_int k)
      refine hm.congr (ae_of_all _ fun ω ↦ ?_)
      simp only [Pi.mul_apply, hprod_eq, Finset.prod_range_succ]
    have hexp_succ :
        (∫ ω, (∏ i ∈ Finset.range (k + 1), Z i ω) ∂μ) =
          ∏ i ∈ Finset.range (k + 1), μ[Y ^ e i] := by
      have hfun : (fun ω ↦ ∏ i ∈ Finset.range (k + 1), Z i ω) =
          fun ω ↦ (∏ i ∈ Finset.range k, Z i) ω * Z k ω := by
        ext ω
        rw [hprod_eq, Finset.prod_range_succ]
      rw [hfun,
        hind.integral_fun_mul_eq_mul_integral hint_k.aestronglyMeasurable
          (hZ_int k).aestronglyMeasurable,
        hprod_eq, ih.2, hZ_exp k, Finset.prod_range_succ]
    exact ⟨hint_succ, hexp_succ⟩

private lemma integrable_and_integral_prod_fin_pow {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ} {Y_seq : ℕ → Ω → ℝ}
    (hY : 0 ∈ interior (integrableExpSet Y μ)) (h_indep : iIndepFun Y_seq μ)
    (h_ident : ∀ i, IdentDistrib (Y_seq i) Y μ μ) {k : ℕ} (f : Fin k → ℕ) :
    Integrable (fun ω ↦ ∏ i : Fin k, Y_seq i ω ^ f i) μ ∧
      μ[fun ω ↦ ∏ i : Fin k, Y_seq i ω ^ f i] = ∏ i : Fin k, μ[Y ^ f i] := by
  let e : ℕ → ℕ := fun i ↦ if h : i < k then f ⟨i, h⟩ else 0
  have he : ∀ i : Fin k, e i = f i := fun i ↦ by simp [e]
  have hfun : (fun ω ↦ ∏ i : Fin k, Y_seq i ω ^ f i) =
      fun ω ↦ ∏ i ∈ Finset.range k, Y_seq i ω ^ e i := by
    ext ω
    rw [← Fin.prod_univ_eq_prod_range (fun i ↦ Y_seq i ω ^ e i) k]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [he i]
  have hrhs : (∏ i : Fin k, μ[Y ^ f i]) = ∏ i ∈ Finset.range k, μ[Y ^ e i] :=
    (Finset.prod_congr rfl fun i _ ↦ by rw [he i]).symm.trans
      (Fin.prod_univ_eq_prod_range (fun i ↦ μ[Y ^ e i]) k)
  rw [hfun, hrhs]
  exact integrable_and_integral_prod_range_pow hY h_indep h_ident e k

private lemma piAntidiag_univ_eq_finAntidiagonal (k q : ℕ) :
    Finset.piAntidiag (Finset.univ : Finset (Fin k)) q = Finset.finAntidiagonal k q := by
  ext d
  simp

/-- Joint moment expansion for $S_k^q \prod_{i=0}^{k-1} Y_i^{c_i}$ when $Y_{\mathrm{seq}}$ is a
mutually independent sequence of copies of $Y$ with $0 \in \mathrm{int}(\mathrm{integrableExpSet})$:
$$\mathbb{E}\!\left[S_k^q \prod_{i=0}^{k-1} Y_i^{c_i}\right] =
  \sum_{d_1 + \cdots + d_k = q} \binom{q}{d_1, \dots, d_k}
  \prod_{i=0}^{k-1} \mathbb{E}\bigl[Y^{d_i + c_i}\bigr].$$ -/
theorem integral_partialSum_pow_mul_prod_pow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} {Y_seq : ℕ → Ω → ℝ}
    (hY : 0 ∈ interior (integrableExpSet Y μ))
    (h_indep : iIndepFun Y_seq μ)
    (h_ident : ∀ i, IdentDistrib (Y_seq i) Y μ μ)
    (k q : ℕ) (c : Fin k → ℕ) :
    μ[fun ω ↦ partialSum Y_seq k ω ^ q * ∏ i : Fin k, Y_seq i ω ^ c i] =
      ∑ d ∈ Finset.finAntidiagonal k q,
        (Nat.multinomial Finset.univ d : ℝ) * ∏ i : Fin k, μ[Y ^ (d i + c i)] := by
  have hexpand :
      (fun ω ↦ partialSum Y_seq k ω ^ q * ∏ i : Fin k, Y_seq i ω ^ c i) =
        fun ω ↦ ∑ d ∈ Finset.finAntidiagonal k q,
          (Nat.multinomial Finset.univ d : ℝ) * ∏ i : Fin k, Y_seq i ω ^ (d i + c i) := by
    ext ω
    rw [partialSum_eq_sum_fin, Finset.sum_pow_eq_sum_piAntidiag,
      piAntidiag_univ_eq_finAntidiagonal, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl fun i _ ↦ (pow_add (Y_seq i ω) (d i) (c i)).symm
  have hsum_int :
      (∫ ω, (∑ d ∈ Finset.finAntidiagonal k q,
          (Nat.multinomial Finset.univ d : ℝ) * ∏ i : Fin k, Y_seq i ω ^ (d i + c i)) ∂μ) =
        ∑ d ∈ Finset.finAntidiagonal k q,
          ∫ ω, (Nat.multinomial Finset.univ d : ℝ) *
            (∏ i : Fin k, Y_seq i ω ^ (d i + c i)) ∂μ :=
    integral_finsetSum (Finset.finAntidiagonal k q) fun d _ ↦
      (integrable_and_integral_prod_fin_pow hY h_indep h_ident (fun i ↦ d i + c i)).1.const_mul _
  change (∫ ω, (partialSum Y_seq k ω ^ q * ∏ i : Fin k, Y_seq i ω ^ c i) ∂μ) = _
  rw [congrArg (fun g ↦ ∫ ω, g ω ∂μ) hexpand, hsum_int]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [integral_const_mul,
    (integrable_and_integral_prod_fin_pow hY h_indep h_ident (fun i ↦ d i + c i)).2]

/-! ### 3. Formal differential shift operator and generalized Spivey recurrence -/

section FormalTaylorShift

private noncomputable def taylorShift (F : PowerSeries ℝ) : PowerSeries (PowerSeries ℝ) :=
  PowerSeries.mk fun n ↦ ((n.factorial : ℝ)⁻¹) • (PowerSeries.derivative^[n] F)

private lemma coeff_taylorShift (F : PowerSeries ℝ) (n : ℕ) :
    PowerSeries.coeff n (taylorShift F) = ((n.factorial : ℝ)⁻¹) • (PowerSeries.derivative^[n] F) :=
  PowerSeries.coeff_mk _ _

private lemma constantCoeff_taylorShift (F : PowerSeries ℝ) :
    PowerSeries.constantCoeff (taylorShift F) = F := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_taylorShift]
  simp

private lemma coeff_coeff_taylorShift_mk_div_factorial (φ : ℕ → ℝ) (n j : ℕ) :
    PowerSeries.coeff j
        (PowerSeries.coeff n (taylorShift (PowerSeries.mk fun p ↦ φ p / (p.factorial : ℝ)))) =
      φ (j + n) / ((j.factorial : ℝ) * (n.factorial : ℝ)) := by
  rw [coeff_taylorShift, PowerSeries.coeff_smul, PowerSeries.coeff_iterate_derivative,
    PowerSeries.coeff_mk, smul_eq_mul]
  have hasc : (j.factorial : ℝ) * ((j + 1).ascFactorial n : ℝ) = ((j + n).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_mul_ascFactorial j n
  have hj0 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hjn0 : ((j + n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j + n))
  field_simp [hj0, hn0, hjn0]
  linear_combination φ (j + n) * hasc

private lemma derivative_mul_powerSeries {R : Type*} [CommSemiring R] (f g : PowerSeries R) :
    PowerSeries.derivative (f * g) =
      f * PowerSeries.derivative g + g * PowerSeries.derivative f :=
  PowerSeries.derivative.leibniz f g

private lemma taylorShift_add (F G : PowerSeries ℝ) :
    taylorShift (F + G) = taylorShift F + taylorShift G := by
  ext n
  rw [coeff_taylorShift, map_add, coeff_taylorShift, coeff_taylorShift]
  have hiter : ∀ m : ℕ, PowerSeries.derivative^[m] (F + G) =
      PowerSeries.derivative^[m] F + PowerSeries.derivative^[m] G := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih, map_add, Function.iterate_succ_apply',
        Function.iterate_succ_apply']
  rw [hiter n, smul_add]

private lemma derivative_taylorShift (F : PowerSeries ℝ) :
    PowerSeries.derivative (taylorShift F) = taylorShift (PowerSeries.derivative F) := by
  ext n j
  rw [PowerSeries.coeff_derivative, coeff_taylorShift, coeff_taylorShift,
    Function.iterate_succ_apply]
  have hnat : ((n : PowerSeries ℝ) + 1) = PowerSeries.C ((n : ℝ) + 1) := by
    rw [← map_natCast PowerSeries.C, ← map_one PowerSeries.C, ← map_add]
  rw [hnat, PowerSeries.coeff_mul_C, PowerSeries.coeff_smul, PowerSeries.coeff_smul, smul_eq_mul,
    smul_eq_mul]
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hfac : (((n + 1).factorial : ℝ)⁻¹) * ((n : ℝ) + 1) = (n.factorial : ℝ)⁻¹ := by
    have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [Nat.factorial_succ]
    push_cast
    field_simp [hn0, hn1]
  calc
    (((n + 1).factorial : ℝ)⁻¹ * PowerSeries.coeff j (PowerSeries.derivative^[n]
        (PowerSeries.derivative F))) * ((n : ℝ) + 1)
      = ((((n + 1).factorial : ℝ)⁻¹) * ((n : ℝ) + 1)) *
          PowerSeries.coeff j (PowerSeries.derivative^[n] (PowerSeries.derivative F)) := by ring
    _ = (n.factorial : ℝ)⁻¹ *
          PowerSeries.coeff j (PowerSeries.derivative^[n] (PowerSeries.derivative F)) := by
          rw [hfac]

private lemma eq_of_mul_nat_succ_powerSeries {P Q : PowerSeries ℝ} {n : ℕ}
    (h : P * ((n : PowerSeries ℝ) + 1) = Q * ((n : PowerSeries ℝ) + 1)) : P = Q := by
  have hnat : ((n : PowerSeries ℝ) + 1) = PowerSeries.C ((n : ℝ) + 1) := by
    rw [← map_natCast PowerSeries.C, ← map_one PowerSeries.C, ← map_add]
  rw [hnat] at h
  ext j
  have hj := congrArg (PowerSeries.coeff j) h
  rw [PowerSeries.coeff_mul_C, PowerSeries.coeff_mul_C] at hj
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  exact mul_right_cancel₀ hn1 hj

private lemma taylorShift_mul (F G : PowerSeries ℝ) :
    taylorShift (F * G) = taylorShift F * taylorShift G := by
  suffices h : ∀ (n : ℕ) (A B : PowerSeries ℝ),
      PowerSeries.coeff n (taylorShift (A * B)) =
        PowerSeries.coeff n (taylorShift A * taylorShift B) by
    ext n j
    rw [h n F G]
  intro n
  induction n with
  | zero =>
    intro A B
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_taylorShift,
      constantCoeff_taylorShift, constantCoeff_taylorShift]
  | succ n ih =>
    intro A B
    apply eq_of_mul_nat_succ_powerSeries (n := n)
    rw [← PowerSeries.coeff_derivative, ← PowerSeries.coeff_derivative, derivative_taylorShift,
      derivative_mul_powerSeries, taylorShift_add, map_add,
      ih A (PowerSeries.derivative B), ih B (PowerSeries.derivative A),
      ← derivative_taylorShift A, ← derivative_taylorShift B, ← map_add,
      ← derivative_mul_powerSeries]

private lemma taylorShift_subst_exp {H : PowerSeries ℝ} (hH : PowerSeries.constantCoeff H = 0) :
    taylorShift ((PowerSeries.exp ℝ).subst H) =
      (PowerSeries.exp (PowerSeries ℝ)).subst (taylorShift H - PowerSeries.C H) *
        PowerSeries.C ((PowerSeries.exp ℝ).subst H) := by
  let Δ : PowerSeries (PowerSeries ℝ) := taylorShift H - PowerSeries.C H
  have hΔ0 : PowerSeries.constantCoeff Δ = 0 := by
    simp [Δ, constantCoeff_taylorShift]
  have hΔ_sub : PowerSeries.HasSubst Δ := PowerSeries.HasSubst.of_constantCoeff_zero' hΔ0
  have hH_sub : PowerSeries.HasSubst H := PowerSeries.HasSubst.of_constantCoeff_zero' hH
  let U : PowerSeries (PowerSeries ℝ) := taylorShift ((PowerSeries.exp ℝ).subst H)
  let V : PowerSeries (PowerSeries ℝ) :=
    (PowerSeries.exp (PowerSeries ℝ)).subst Δ * PowerSeries.C ((PowerSeries.exp ℝ).subst H)
  have hdΔ : PowerSeries.derivative Δ = taylorShift (PowerSeries.derivative H) := by
    dsimp only [Δ]
    rw [map_sub, derivative_taylorShift, PowerSeries.derivative_C, sub_zero]
  have hdU : PowerSeries.derivative U = U * PowerSeries.derivative Δ := by
    dsimp only [U]
    rw [derivative_taylorShift, PowerSeries.derivative_subst hH_sub, PowerSeries.derivative_exp,
      taylorShift_mul, hdΔ]
  have hdV : PowerSeries.derivative V = V * PowerSeries.derivative Δ := by
    dsimp only [V]
    rw [derivative_mul_powerSeries, PowerSeries.derivative_C, mul_zero, zero_add,
      PowerSeries.derivative_subst hΔ_sub, PowerSeries.derivative_exp]
    ring
  have hc0 : PowerSeries.coeff 0 U = PowerSeries.coeff 0 V := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    dsimp only [U, V]
    rw [constantCoeff_taylorShift, map_mul, PowerSeries.constantCoeff_C,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_subst_eq_sum_range _ hΔ0 0, Finset.sum_range_one]
    simp
  suffices hcoeff : ∀ m : ℕ, PowerSeries.coeff m U = PowerSeries.coeff m V by
    ext m j
    rw [hcoeff m]
  intro m
  refine Nat.strong_induction_on m fun m ih ↦ ?_
  cases m with
  | zero => exact hc0
  | succ m =>
    apply eq_of_mul_nat_succ_powerSeries (n := m)
    rw [← PowerSeries.coeff_derivative, ← PowerSeries.coeff_derivative, hdU, hdV,
      PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_eq : p.1 + p.2 = m := Finset.mem_antidiagonal.mp hp
    rw [ih p.1 (by omega)]

private lemma iterate_derivative_rescale_exp (c : ℝ) (n : ℕ) :
    PowerSeries.derivative^[n] (PowerSeries.rescale c (PowerSeries.exp ℝ)) =
      (c ^ n) • PowerSeries.rescale c (PowerSeries.exp ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Derivation.map_smul]
    ext j
    rw [PowerSeries.coeff_smul, PowerSeries.coeff_derivative, PowerSeries.coeff_rescale,
      PowerSeries.coeff_exp, PowerSeries.coeff_smul, PowerSeries.coeff_rescale,
      PowerSeries.coeff_exp, eq_ratCast, eq_ratCast, smul_eq_mul, smul_eq_mul]
    have hj0 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
    rw [Nat.factorial_succ, pow_succ, pow_succ]
    push_cast
    field_simp [hj0, hj1]

private lemma taylorShift_rescale_exp (c : ℝ) :
    taylorShift (PowerSeries.rescale c (PowerSeries.exp ℝ)) =
      (PowerSeries.mk fun n ↦ PowerSeries.C (c ^ n / (n.factorial : ℝ))) *
        PowerSeries.C (PowerSeries.rescale c (PowerSeries.exp ℝ)) := by
  ext n j
  rw [PowerSeries.coeff_mul_C, PowerSeries.coeff_mk, coeff_taylorShift,
    iterate_derivative_rescale_exp, PowerSeries.coeff_C_mul, PowerSeries.coeff_smul,
    PowerSeries.coeff_smul, smul_eq_mul, smul_eq_mul, div_eq_mul_inv]
  ring

private lemma coeff_prod_fin {k : ℕ} (G : Fin k → PowerSeries ℝ) (q : ℕ) :
    PowerSeries.coeff q (∏ i : Fin k, G i) =
      ∑ d ∈ Finset.finAntidiagonal k q, ∏ i : Fin k, PowerSeries.coeff (d i) (G i) := by
  induction k generalizing q with
  | zero =>
    rw [Fin.prod_univ_zero, PowerSeries.coeff_one]
    by_cases hq : q = 0
    · subst hq
      have h0 : Finset.finAntidiagonal 0 0 = {Fin.elim0} := by
        ext d
        simp [Subsingleton.elim d Fin.elim0]
      rw [h0, Finset.sum_singleton, Fin.prod_univ_zero]
      simp
    · have hempty : Finset.finAntidiagonal 0 q = ∅ := by
        ext d
        simp [Ne.symm hq]
      rw [hempty, Finset.sum_empty, ite_eq_right hq]
  | succ k ih =>
    rw [Fin.prod_univ_succ, PowerSeries.coeff_mul]
    simp_rw [ih (fun i ↦ G i.succ), Finset.mul_sum]
    rw [Finset.sum_sigma']
    symm
    refine Finset.sum_nbij'
      (fun d ↦ ⟨(d 0, ∑ i : Fin k, d i.succ), fun i ↦ d i.succ⟩)
      (fun p ↦ Fin.cons p.1.1 p.2) ?_ ?_ ?_ ?_ ?_
    · intro d hd
      rw [Finset.mem_finAntidiagonal, Fin.sum_univ_succ] at hd
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_finAntidiagonal]
      exact ⟨hd, trivial⟩
    · rintro ⟨⟨a, b⟩, g⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_finAntidiagonal] at hp
      rw [Finset.mem_finAntidiagonal, Fin.sum_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]
      omega
    · intro d _
      exact Fin.cons_self_tail d
    · rintro ⟨⟨a, b⟩, g⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_finAntidiagonal] at hp
      ext
      · simp
      · simp [hp.2]
      · exact heq_of_eq (funext fun i ↦ by simp)
    · intro d _
      rw [Fin.prod_univ_succ]

private lemma probRBellPoly_egf_eq_subst_mul_rescale {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ}
    (hY : 0 ∈ interior (integrableExpSet Y μ)) (r : ℕ) (y : ℝ) :
    (PowerSeries.exp ℝ).subst (PowerSeries.expGenSeries (fun p ↦ y * μ[Y ^ p])) *
        PowerSeries.rescale (r : ℝ) (PowerSeries.exp ℝ) =
      PowerSeries.mk fun m ↦ probRBellPoly r Y μ m y / (m.factorial : ℝ) := by
  rw [PowerSeries.subst_exp_expGenSeries_eq_completeBellSeries]
  ext m
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    PowerSeries.coeff_mk, probRBellPoly_eq_sum_completeBellPoly hY r m y, Finset.sum_div]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hlm : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  rw [PowerSeries.coeff_completeBellSeries, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    eq_ratCast, eq_ratCast]
  push_cast
  have hch : (m.choose l : ℝ) * (l.factorial : ℝ) * ((m - l).factorial : ℝ) =
      (m.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hlm
  have hl0 : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  have hml0 : ((m - l).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - l))
  have hm0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp [hl0, hml0, hm0]
  linear_combination
    (Combinatorics.completeBellPoly l (fun n ↦ y * μ[Y ^ n]) * (r : ℝ) ^ (m - l)) * hch.symm

private lemma coeff_pos_taylorShift_sub_expGenSeries (φ : ℕ → ℝ) {p : ℕ} (hp : 0 < p) (y : ℝ) :
    PowerSeries.coeff p
        (taylorShift (PowerSeries.expGenSeries (fun m ↦ y * φ m)) -
          PowerSeries.C (PowerSeries.expGenSeries (fun m ↦ y * φ m))) =
      PowerSeries.C (y / (p.factorial : ℝ)) *
        PowerSeries.mk (fun q ↦ φ (q + p) / (q.factorial : ℝ)) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hp
  ext q
  rw [map_sub, PowerSeries.coeff_C, ite_eq_right (Nat.succ_ne_zero s), sub_zero,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
  have hmk : PowerSeries.expGenSeries (fun m ↦ y * φ m) =
      PowerSeries.mk (fun m ↦ (if m = 0 then 0 else y * φ m) / (m.factorial : ℝ)) := by
    ext m
    cases m with
    | zero => simp
    | succ m =>
      rw [PowerSeries.coeff_expGenSeries_succ, PowerSeries.coeff_mk, eq_ratCast]
      push_cast
      ring
  rw [hmk, coeff_coeff_taylorShift_mk_div_factorial, ite_eq_right (by omega : q + (s + 1) ≠ 0)]
  ring

private lemma prod_factorial_inv_eq_multinomial_div {k q : ℕ} {d : Fin k → ℕ}
    (hd : ∑ i : Fin k, d i = q) :
    (∏ i : Fin k, ((d i).factorial : ℝ)⁻¹) =
      (Nat.multinomial Finset.univ d : ℝ) / (q.factorial : ℝ) := by
  have hspec : (∏ i : Fin k, ((d i).factorial : ℝ)) * (Nat.multinomial Finset.univ d : ℝ) =
      (q.factorial : ℝ) := by
    exact_mod_cast (by rw [Nat.multinomial_spec, hd] :
      (∏ i : Fin k, (d i).factorial) * Nat.multinomial Finset.univ d = q.factorial)
  have hq0 : (q.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
  have hp0 : (∏ i : Fin k, ((d i).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d i))
  have hinv_mul :
      (∏ i : Fin k, ((d i).factorial : ℝ)⁻¹) * (∏ i : Fin k, ((d i).factorial : ℝ)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d i)))
  apply mul_right_cancel₀ hp0
  rw [hinv_mul, div_mul_eq_mul_div, mul_comm, hspec, div_self hq0]

private lemma prod_ofFn_coeff_taylorShift_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} {Y_seq : ℕ → Ω → ℝ}
    (hY : 0 ∈ interior (integrableExpSet Y μ))
    (h_indep : iIndepFun Y_seq μ)
    (h_ident : ∀ i, IdentDistrib (Y_seq i) Y μ μ)
    (y : ℝ) {k l : ℕ} {c : Fin k → ℕ}
    (hc : c ∈ (Finset.finAntidiagonal k l).filter (fun c ↦ ∀ i, 0 < c i)) (q : ℕ) :
    PowerSeries.coeff q
        (((List.ofFn c).map fun p ↦
          PowerSeries.coeff p
            (taylorShift (PowerSeries.expGenSeries (fun m ↦ y * μ[Y ^ m])) -
              PowerSeries.C (PowerSeries.expGenSeries (fun m ↦ y * μ[Y ^ m])))).prod) =
      y ^ k * (Nat.multinomial Finset.univ c : ℝ) /
        ((l.factorial : ℝ) * (q.factorial : ℝ)) *
          μ[fun ω ↦ partialSum Y_seq k ω ^ q * ∏ i : Fin k, Y_seq i ω ^ c i] := by
  rcases Finset.mem_filter.mp hc with ⟨hsum, hpos⟩
  rw [Finset.mem_finAntidiagonal] at hsum
  let G : ℕ → PowerSeries ℝ := fun p ↦ PowerSeries.mk fun m ↦ μ[Y ^ (m + p)] / (m.factorial : ℝ)
  have hprod_eq :
      (((List.ofFn c).map fun p ↦
          PowerSeries.coeff p
            (taylorShift (PowerSeries.expGenSeries (fun m ↦ y * μ[Y ^ m])) -
              PowerSeries.C (PowerSeries.expGenSeries (fun m ↦ y * μ[Y ^ m])))).prod) =
        PowerSeries.C (y ^ k * ∏ i : Fin k, ((c i).factorial : ℝ)⁻¹) *
          ∏ i : Fin k, G (c i) := by
    rw [List.map_ofFn, List.prod_ofFn]
    have hcongr :
        (∏ i : Fin k,
            (Function.comp
              (fun p ↦ PowerSeries.coeff p
                (taylorShift (PowerSeries.expGenSeries (fun m ↦ y * μ[Y ^ m])) -
                  PowerSeries.C (PowerSeries.expGenSeries (fun m ↦ y * μ[Y ^ m])))) c) i) =
          ∏ i : Fin k, PowerSeries.C (y * ((c i).factorial : ℝ)⁻¹) * G (c i) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      dsimp only [Function.comp_apply]
      rw [coeff_pos_taylorShift_sub_expGenSeries _ (hpos i) y, div_eq_mul_inv]
    rw [hcongr, Finset.prod_mul_distrib, ← map_prod PowerSeries.C, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hcoeff_G :
      PowerSeries.coeff q (∏ i : Fin k, G (c i)) =
        ((q.factorial : ℝ)⁻¹) *
          μ[fun ω ↦ partialSum Y_seq k ω ^ q * ∏ i : Fin k, Y_seq i ω ^ c i] := by
    rw [coeff_prod_fin, integral_partialSum_pow_mul_prod_pow hY h_indep h_ident k q c,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [Finset.mem_finAntidiagonal] at hd
    have hprod_d :
        (∏ i : Fin k, PowerSeries.coeff (d i) (G (c i))) =
          (∏ i : Fin k, ((d i).factorial : ℝ)⁻¹) * ∏ i : Fin k, μ[Y ^ (d i + c i)] := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      dsimp only [G]
      rw [PowerSeries.coeff_mk, div_eq_inv_mul]
    rw [hprod_d, prod_factorial_inv_eq_multinomial_div hd]
    ring
  rw [hprod_eq, PowerSeries.coeff_C_mul, prod_factorial_inv_eq_multinomial_div hsum, hcoeff_G]
  ring

/-- Probabilistic $r$-Bell polynomial generalization of Spivey's recurrence relation: for a
random variable $Y$ whose moment-generating function exists in a neighborhood of $0$ and a mutually
independent sequence $Y_{\mathrm{seq}}$ of copies of $Y$,
$$\phi_{j+n,r}^{Y}(y) =
  \sum_{l=0}^{n} \binom{n}{l} r^{n-l}
  \sum_{k=0}^{l} \sum_{m=0}^{j} \frac{y^k}{k!} \binom{j}{m}
  \left(\sum_{\substack{c_1 + \cdots + c_k = l \\ c_i \ge 1}}
    \binom{l}{c_1, \dots, c_k}
    \mathbb{E}\!\left[S_k^{j-m} \prod_{i=0}^{k-1} Y_i^{c_i}\right]\right)
  \phi_{m,r}^{Y}(y).$$ -/
theorem probRBellPoly_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} {Y_seq : ℕ → Ω → ℝ}
    (hY : 0 ∈ interior (integrableExpSet Y μ))
    (h_indep : iIndepFun Y_seq μ)
    (h_ident : ∀ i, IdentDistrib (Y_seq i) Y μ μ)
    (r n j : ℕ) (y : ℝ) :
    probRBellPoly r Y μ (j + n) y =
      ∑ l ∈ Finset.range (n + 1),
        (n.choose l : ℝ) * (r : ℝ) ^ (n - l) *
          ∑ k ∈ Finset.range (l + 1), ∑ m ∈ Finset.range (j + 1),
            y ^ k / (k.factorial : ℝ) * (j.choose m : ℝ) *
              (∑ c ∈ (Finset.finAntidiagonal k l).filter (fun c ↦ ∀ i, 0 < c i),
                (Nat.multinomial Finset.univ c : ℝ) *
                  μ[fun ω ↦ partialSum Y_seq k ω ^ (j - m) *
                    ∏ i : Fin k, Y_seq i ω ^ c i]) *
              probRBellPoly r Y μ m y := by
  let H : PowerSeries ℝ := PowerSeries.expGenSeries (fun p ↦ y * μ[Y ^ p])
  let E_r : PowerSeries ℝ := PowerSeries.rescale (r : ℝ) (PowerSeries.exp ℝ)
  let B_r : PowerSeries ℝ := PowerSeries.mk fun m ↦ probRBellPoly r Y μ m y / (m.factorial : ℝ)
  let Δ : PowerSeries (PowerSeries ℝ) := taylorShift H - PowerSeries.C H
  let expR_T : PowerSeries (PowerSeries ℝ) :=
    PowerSeries.mk fun q ↦ PowerSeries.C ((r : ℝ) ^ q / (q.factorial : ℝ))
  have hB_r : (PowerSeries.exp ℝ).subst H * E_r = B_r :=
    probRBellPoly_egf_eq_subst_mul_rescale hY r y
  have hH0 : PowerSeries.constantCoeff H = 0 := PowerSeries.constantCoeff_expGenSeries _
  have hΔ0 : PowerSeries.constantCoeff Δ = 0 := by
    simp [Δ, constantCoeff_taylorShift]
  have hshift : taylorShift B_r =
      ((PowerSeries.exp (PowerSeries ℝ)).subst Δ * expR_T) * PowerSeries.C B_r := by
    conv_lhs => rw [← hB_r]
    rw [taylorShift_mul, taylorShift_subst_exp hH0, taylorShift_rescale_exp]
    have hCB : PowerSeries.C ((PowerSeries.exp ℝ).subst H) * PowerSeries.C E_r =
        PowerSeries.C B_r := by
      rw [← map_mul, hB_r]
    calc
      (PowerSeries.exp (PowerSeries ℝ)).subst Δ * PowerSeries.C ((PowerSeries.exp ℝ).subst H) *
          (expR_T * PowerSeries.C E_r)
        = ((PowerSeries.exp (PowerSeries ℝ)).subst Δ * expR_T) *
            (PowerSeries.C ((PowerSeries.exp ℝ).subst H) * PowerSeries.C E_r) := by ring
      _ = ((PowerSeries.exp (PowerSeries ℝ)).subst Δ * expR_T) * PowerSeries.C B_r := by rw [hCB]
  have hcoeff := congrArg (fun S ↦ PowerSeries.coeff j (PowerSeries.coeff n S)) hshift
  dsimp only [B_r] at hcoeff
  rw [coeff_coeff_taylorShift_mk_div_factorial, PowerSeries.coeff_mul_C] at hcoeff
  rw [PowerSeries.coeff_mul (n := n), Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_mul, map_sum] at hcoeff
  have hj0 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hjn0 : (j.factorial : ℝ) * (n.factorial : ℝ) ≠ 0 := mul_ne_zero hj0 hn0
  have hmul := congrArg (fun a : ℝ ↦ ((j.factorial : ℝ) * (n.factorial : ℝ)) * a) hcoeff
  rw [mul_div_cancel₀ _ hjn0, Finset.mul_sum] at hmul
  rw [hmul]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  dsimp only [expR_T]
  rw [PowerSeries.coeff_mk, Combinatorics.coeff_subst_eq_sum_posCompositionsOfLength _ hΔ0 l,
    Finset.sum_mul, Finset.sum_mul, map_sum, Finset.mul_sum]
  conv_rhs => rw [Finset.mul_sum]
  -- Swap the antidiagonal `p` in `j` with `k ∈ Finset.range (l + 1)`
  have hanti_j : ∀ (P : PowerSeries ℝ),
      ∑ p ∈ Finset.antidiagonal j,
          PowerSeries.coeff p.1 P *
            PowerSeries.coeff p.2
              (PowerSeries.mk fun m ↦ probRBellPoly r Y μ m y / (m.factorial : ℝ)) =
        ∑ m ∈ Finset.range (j + 1),
          PowerSeries.coeff (j - m) P * (probRBellPoly r Y μ m y / (m.factorial : ℝ)) := by
    intro P
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ PowerSeries.coeff a P *
        PowerSeries.coeff b (PowerSeries.mk fun m ↦ probRBellPoly r Y μ m y / (m.factorial : ℝ))),
      ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmj : m ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [Nat.succ_sub_one, PowerSeries.coeff_mk, Nat.sub_sub_self hmj]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PowerSeries.coeff_mul, hanti_j, Finset.mul_sum]
  conv_rhs => rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [PowerSeries.coeff_mul_C]
  have hmj : m ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hexp_k : PowerSeries.coeff k (PowerSeries.exp (PowerSeries ℝ)) =
      PowerSeries.C ((k.factorial : ℝ)⁻¹) := by
    rw [PowerSeries.coeff_exp, one_div, IsScalarTower.algebraMap_apply ℚ ℝ (PowerSeries ℝ),
      PowerSeries.algebraMap_eq, eq_ratCast]
    push_cast
    rfl
  rw [hexp_k, PowerSeries.coeff_C_mul, map_sum,
    sum_posCompositionsOfLength_eq_sum_finAntidiagonal_pos]
  have hinner :
      ∑ c ∈ (Finset.finAntidiagonal k l).filter (fun c ↦ ∀ i, 0 < c i),
          PowerSeries.coeff (j - m)
            (((List.ofFn c).map fun p ↦ PowerSeries.coeff p Δ).prod) =
        y ^ k / ((l.factorial : ℝ) * ((j - m).factorial : ℝ)) *
          ∑ c ∈ (Finset.finAntidiagonal k l).filter (fun c ↦ ∀ i, 0 < c i),
            (Nat.multinomial Finset.univ c : ℝ) *
              μ[fun ω ↦ partialSum Y_seq k ω ^ (j - m) * ∏ i : Fin k, Y_seq i ω ^ c i] := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    rw [prod_ofFn_coeff_taylorShift_sub hY h_indep h_ident y hc (j - m)]
    ring
  rw [hinner]
  have hch_n : (n.choose l : ℝ) * (l.factorial : ℝ) * ((n - l).factorial : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hln
  have hch_j : (j.choose m : ℝ) * (m.factorial : ℝ) * ((j - m).factorial : ℝ) =
      (j.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmj
  have hl0 : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  have hnl0 : ((n - l).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - l))
  have hm0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hjm0 : ((j - m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j - m))
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  set S := ∑ c ∈ (Finset.finAntidiagonal k l).filter (fun c ↦ ∀ i, 0 < c i),
    (Nat.multinomial Finset.univ c : ℝ) *
      μ[fun ω ↦ partialSum Y_seq k ω ^ (j - m) * ∏ i : Fin k, Y_seq i ω ^ c i]
  set P_m := probRBellPoly r Y μ m y
  rw [← hch_j, ← hch_n]
  field_simp [hl0, hnl0, hm0, hjm0, hk0]

end FormalTaylorShift

/-- Equivalent formulation of `probRBellPoly_add` indexing the positive composition sum over
`Combinatorics.posCompositionsOfLength k l` with `Nat.listMultinomial`. -/
theorem probRBellPoly_add_posCompositions {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} {Y_seq : ℕ → Ω → ℝ}
    (hY : 0 ∈ interior (integrableExpSet Y μ))
    (h_indep : iIndepFun Y_seq μ)
    (h_ident : ∀ i, IdentDistrib (Y_seq i) Y μ μ)
    (r n j : ℕ) (y : ℝ) :
    probRBellPoly r Y μ (j + n) y =
      ∑ l ∈ Finset.range (n + 1),
        (n.choose l : ℝ) * (r : ℝ) ^ (n - l) *
          ∑ k ∈ Finset.range (l + 1), ∑ m ∈ Finset.range (j + 1),
            y ^ k / (k.factorial : ℝ) * (j.choose m : ℝ) *
              (∑ c ∈ Combinatorics.posCompositionsOfLength k l,
                (Nat.listMultinomial c : ℝ) *
                  μ[fun ω ↦ partialSum Y_seq k ω ^ (j - m) *
                    ∏ i : Fin c.length, Y_seq i.1 ω ^ c[i]]) *
              probRBellPoly r Y μ m y := by
  rw [probRBellPoly_add hY h_indep h_ident r n j y]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  congr 2
  rw [sum_posCompositionsOfLength_eq_sum_finAntidiagonal_pos]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [listMultinomial_ofFn]
  congr 1
  have hfun :
      (fun ω : Ω ↦ partialSum Y_seq k ω ^ (j - m) * ∏ i : Fin k, Y_seq i ω ^ c i) =
        fun ω ↦ partialSum Y_seq k ω ^ (j - m) *
          ∏ i : Fin (List.ofFn c).length, Y_seq i.1 ω ^ (List.ofFn c)[i] := by
    ext ω
    congr 1
    refine Fintype.prod_equiv (finCongr List.length_ofFn.symm)
      (fun i : Fin k ↦ Y_seq i ω ^ c i)
      (fun i : Fin (List.ofFn c).length ↦ Y_seq i.1 ω ^ (List.ofFn c)[i])
      fun i ↦ ?_
    simp
  rw [hfun]

/-! ### 4. Probabilistic Bell polynomial and number recurrences ($r = 0$ and $y = 1$) -/

/-- Probabilistic Bell polynomial generalization of Spivey's recurrence relation ($r = 0$):
$$\phi_{l+n}^{Y}(y) =
  \sum_{k=0}^{n} \sum_{m=0}^{l} \binom{l}{m} \frac{y^k}{k!}
  \left(\sum_{\substack{c_1 + \cdots + c_k = n \\ c_i \ge 1}}
    \binom{n}{c_1, \dots, c_k}
    \mathbb{E}\!\left[S_k^{l-m} \prod_{i=0}^{k-1} Y_i^{c_i}\right]\right)
  \phi_{m}^{Y}(y).$$ -/
theorem probBellPoly_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} {Y_seq : ℕ → Ω → ℝ}
    (hY : 0 ∈ interior (integrableExpSet Y μ))
    (h_indep : iIndepFun Y_seq μ)
    (h_ident : ∀ i, IdentDistrib (Y_seq i) Y μ μ)
    (n l : ℕ) (y : ℝ) :
    probBellPoly Y μ (l + n) y =
      ∑ k ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (l + 1),
        (l.choose m : ℝ) * (y ^ k / (k.factorial : ℝ)) *
          (∑ c ∈ (Finset.finAntidiagonal k n).filter (fun c ↦ ∀ i, 0 < c i),
            (Nat.multinomial Finset.univ c : ℝ) *
              μ[fun ω ↦ partialSum Y_seq k ω ^ (l - m) *
                ∏ i : Fin k, Y_seq i ω ^ c i]) *
          probBellPoly Y μ m y := by
  rw [← probRBellPoly_zero_left, probRBellPoly_add hY h_indep h_ident 0 n l y,
    Finset.sum_range_succ, Finset.sum_eq_zero]
  · simp only [zero_add, Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, mul_one,
      one_mul, probRBellPoly_zero_left]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
  · intro q hq
    have hlt : q < n := Finset.mem_range.mp hq
    simp [zero_pow (Nat.sub_ne_zero_of_lt hlt)]

/-- Probabilistic Bell number generalization of Spivey's recurrence relation ($r = 0, y = 1$):
$$\phi_{l+n}^{Y} =
  \sum_{k=0}^{n} \sum_{m=0}^{l} \binom{l}{m} \frac{1}{k!}
  \left(\sum_{\substack{c_1 + \cdots + c_k = n \\ c_i \ge 1}}
    \binom{n}{c_1, \dots, c_k}
    \mathbb{E}\!\left[S_k^{l-m} \prod_{i=0}^{k-1} Y_i^{c_i}\right]\right)
  \phi_{m}^{Y}.$$ -/
theorem probBell_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} {Y_seq : ℕ → Ω → ℝ}
    (hY : 0 ∈ interior (integrableExpSet Y μ))
    (h_indep : iIndepFun Y_seq μ)
    (h_ident : ∀ i, IdentDistrib (Y_seq i) Y μ μ)
    (n l : ℕ) :
    probBell Y μ (l + n) =
      ∑ k ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (l + 1),
        (l.choose m : ℝ) * ((k.factorial : ℝ)⁻¹) *
          (∑ c ∈ (Finset.finAntidiagonal k n).filter (fun c ↦ ∀ i, 0 < c i),
            (Nat.multinomial Finset.univ c : ℝ) *
              μ[fun ω ↦ partialSum Y_seq k ω ^ (l - m) *
                ∏ i : Fin k, Y_seq i ω ^ c i]) *
          probBell Y μ m := by
  rw [probBell_def, probBellPoly_add hY h_indep h_ident n l 1]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ by
    rw [one_pow, one_div, probBell_def]

/-! ### 5. Constant-$1$ and $n = 1$ specializations and non-constant witness -/

private lemma mem_interior_integrableExpSet_const_one {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    0 ∈ interior (integrableExpSet (fun _ : Ω ↦ (1 : ℝ)) μ) := by
  have huniv : integrableExpSet (fun _ : Ω ↦ (1 : ℝ)) μ = Set.univ := by
    ext t
    simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact integrable_const (Real.exp (t * 1))
  rw [huniv, interior_univ]
  trivial

private lemma iIndepFun_const_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] :
    iIndepFun (fun (_ : ℕ) (_ : Ω) ↦ (1 : ℝ)) μ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  by_cases hall : ∀ i ∈ S, (1 : ℝ) ∈ sets i
  · have hpre : ∀ i ∈ S, (fun _ : Ω ↦ (1 : ℝ)) ⁻¹' sets i = Set.univ := fun i hi ↦ by
      ext ω
      simp [hall i hi]
    have hinter : (⋂ i ∈ S, (fun _ : Ω ↦ (1 : ℝ)) ⁻¹' sets i) = Set.univ := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_univ, iff_true]
      exact hall
    rw [hinter, measure_univ]
    symm
    exact Finset.prod_eq_one fun i hi ↦ by rw [hpre i hi, measure_univ]
  · push Not at hall
    rcases hall with ⟨i₀, hi₀S, hi₀⟩
    have hpre₀ : (fun _ : Ω ↦ (1 : ℝ)) ⁻¹' sets i₀ = ∅ := by
      ext ω
      simp [hi₀]
    have hinter : (⋂ i ∈ S, (fun _ : Ω ↦ (1 : ℝ)) ⁻¹' sets i) = ∅ := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      intro h
      exact hi₀ (h i₀ hi₀S)
    rw [hinter, measure_empty]
    symm
    exact Finset.prod_eq_zero hi₀S (by rw [hpre₀, measure_empty])

/-- Specialization of `probRBellPoly_add` at $Y \equiv 1$, reducing via
`sum_finAntidiagonal_pos_multinomial` to the generalized Spivey recurrence for classical $r$-Bell
polynomials:
$$\phi_{j+n,r}^{1}(y) =
  \sum_{l=0}^{n} \sum_{m=0}^{j} \sum_{k=0}^{l}
    \binom{n}{l} \binom{j}{m} r^{n-l} \phi_{m,r}^{1}(y)\, y^k k^{j-m}
    \genfrac{\{}{\}}{0pt}{}{l}{k}.$$ -/
theorem probRBellPoly_const_one_add {Ω : Type*} [MeasurableSpace Ω] (r : ℕ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (n j : ℕ) (y : ℝ) :
    probRBellPoly r (fun _ : Ω ↦ (1 : ℝ)) μ (j + n) y =
      ∑ l ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (j + 1), ∑ k ∈ Finset.range (l + 1),
        (n.choose l : ℝ) * (j.choose m : ℝ) * (r : ℝ) ^ (n - l) *
          probRBellPoly r (fun _ : Ω ↦ (1 : ℝ)) μ m y * y ^ k * (k : ℝ) ^ (j - m) *
            (l.stirlingSecond k : ℝ) := by
  have h := probRBellPoly_add (mem_interior_integrableExpSet_const_one μ)
    (iIndepFun_const_one μ) (fun _ ↦ IdentDistrib.refl aemeasurable_const) r n j y
  rw [h]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hexp : ∀ c : Fin k → ℕ,
      μ[fun ω ↦ partialSum (fun (_ : ℕ) (_ : Ω) ↦ (1 : ℝ)) k ω ^ (j - m) *
          ∏ i : Fin k, (1 : ℝ) ^ c i] = (k : ℝ) ^ (j - m) := by
    intro c
    have hfun : (fun ω : Ω ↦ partialSum (fun (_ : ℕ) (_ : Ω) ↦ (1 : ℝ)) k ω ^ (j - m) *
        ∏ i : Fin k, (1 : ℝ) ^ c i) = fun _ ↦ (k : ℝ) ^ (j - m) := by
      ext ω
      simp [partialSum_def]
    rw [hfun, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hsum_c :
      (∑ c ∈ (Finset.finAntidiagonal k l).filter (fun c ↦ ∀ i, 0 < c i),
          (Nat.multinomial Finset.univ c : ℝ) *
            μ[fun ω ↦ partialSum (fun (_ : ℕ) (_ : Ω) ↦ (1 : ℝ)) k ω ^ (j - m) *
              ∏ i : Fin k, (1 : ℝ) ^ c i]) =
        (k.factorial : ℝ) * (l.stirlingSecond k : ℝ) * (k : ℝ) ^ (j - m) := by
    simp_rw [hexp, ← Finset.sum_mul, ← Nat.cast_sum, sum_finAntidiagonal_pos_multinomial,
      Nat.cast_mul]
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [hsum_c]
  field_simp [hk0]

/-- Specialization of `probBellPoly_add` at $Y \equiv 1$, recovering the generalized Spivey
addition formula for Touchard (Bell) polynomials:
$$\phi_{l+n}^{1}(y) =
  \sum_{k=0}^{n} \sum_{m=0}^{l} \binom{l}{m} y^k
  \genfrac{\{}{\}}{0pt}{}{n}{k} k^{l-m} \phi_{m}^{1}(y).$$ -/
theorem probBellPoly_const_one_add {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (n l : ℕ) (y : ℝ) :
    probBellPoly (fun _ : Ω ↦ (1 : ℝ)) μ (l + n) y =
      ∑ k ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (l + 1),
        (l.choose m : ℝ) * y ^ k * (n.stirlingSecond k : ℝ) * (k : ℝ) ^ (l - m) *
          probBellPoly (fun _ : Ω ↦ (1 : ℝ)) μ m y := by
  rw [← probRBellPoly_zero_left, probRBellPoly_const_one_add 0 μ n l y, Finset.sum_range_succ,
    Finset.sum_eq_zero]
  · simp only [zero_add, Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero,
      probRBellPoly_zero_left]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
  · intro q hq
    have hlt : q < n := Finset.mem_range.mp hq
    refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    simp [zero_pow (Nat.sub_ne_zero_of_lt hlt)]

/-- Specialization of `probBell_add` at $Y \equiv 1$, recovering Spivey's recurrence relation for
the Bell numbers:
$$\phi_{l+n}^{1} =
  \sum_{k=0}^{n} \sum_{m=0}^{l} \binom{l}{m}
  \genfrac{\{}{\}}{0pt}{}{n}{k} k^{l-m} \phi_{m}^{1}.$$ -/
theorem probBell_const_one_add {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (n l : ℕ) :
    probBell (fun _ : Ω ↦ (1 : ℝ)) μ (l + n) =
      ∑ k ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (l + 1),
        (l.choose m : ℝ) * (n.stirlingSecond k : ℝ) * (k : ℝ) ^ (l - m) *
          probBell (fun _ : Ω ↦ (1 : ℝ)) μ m := by
  rw [probBell_def, probBellPoly_const_one_add μ n l 1]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ by
    rw [one_pow, mul_one, probBell_def]

private lemma probRBellPoly_congr_identDistrib {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {Y₁ : Ω₁ → ℝ} {Y₂ : Ω₂ → ℝ}
    (h : IdentDistrib Y₁ Y₂ μ₁ μ₂) (r m : ℕ) (y : ℝ) :
    probRBellPoly r Y₁ μ₁ m y = probRBellPoly r Y₂ μ₂ m y := by
  rw [probRBellPoly_def, probRBellPoly_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [probRStirlingSecond_def, probRStirlingSecond_def, mgf_congr_identDistrib h]

/-- Specialization of `probRBellPoly_add` at $n = 1$, recovering the binomial recurrence
$$\phi_{j+1,r}^{Y}(y) =
  y \left(\sum_{k=0}^{j} \binom{j}{k} \mathbb{E}[Y^{k+1}] \phi_{j-k,r}^{Y}(y)\right) +
  r \phi_{j,r}^{Y}(y)$$
directly from the generalized Spivey recurrence. -/
theorem probRBellPoly_add_one_right {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : 0 ∈ interior (integrableExpSet Y μ))
    (r j : ℕ) (y : ℝ) :
    probRBellPoly r Y μ (j + 1) y =
      y * (∑ k ∈ Finset.range (j + 1),
        (j.choose k : ℝ) * μ[Y ^ (k + 1)] * probRBellPoly r Y μ (j - k) y) +
        (r : ℝ) * probRBellPoly r Y μ j y := by
  have hY_meas : AEMeasurable Y μ := aemeasurable_of_mem_interior_integrableExpSet hY
  obtain ⟨Ω', mΩ', P, Y_seq, _, hlaw, hindep, hP⟩ := exists_iid ℕ (μ.map Y)
  let Y' : Ω' → ℝ := Y_seq 0
  have hident_Y : IdentDistrib Y' Y P μ := (hlaw 0).identDistrib ⟨hY_meas, rfl⟩
  have hident_seq : ∀ i, IdentDistrib (Y_seq i) Y' P P :=
    fun i ↦ (hlaw i).identDistrib (hlaw 0)
  have hY'_int : 0 ∈ interior (integrableExpSet Y' P) := by
    have heq_set : integrableExpSet Y' P = integrableExpSet Y μ := by
      ext t
      simp only [integrableExpSet, Set.mem_ofPred_eq]
      exact ((hident_Y.const_mul t).comp Real.measurable_exp).integrable_iff
    rw [heq_set]
    exact hY
  have hspivey := probRBellPoly_add hY'_int hindep hident_seq r 1 j y
  rw [probRBellPoly_congr_identDistrib hident_Y r (j + 1) y] at hspivey
  rw [hspivey, Finset.sum_range_succ, Finset.sum_range_one]
  -- Evaluate the `l = 0` term
  have hl0 :
      ((Nat.choose 1 0 : ℝ) * (r : ℝ) ^ (1 - 0)) *
          ∑ k ∈ Finset.range (0 + 1), ∑ m ∈ Finset.range (j + 1),
            y ^ k / (k.factorial : ℝ) * (j.choose m : ℝ) *
              (∑ c ∈ (Finset.finAntidiagonal k 0).filter (fun c ↦ ∀ i, 0 < c i),
                (Nat.multinomial Finset.univ c : ℝ) *
                  P[fun ω ↦ partialSum Y_seq k ω ^ (j - m) * ∏ i : Fin k, Y_seq i ω ^ c i]) *
              probRBellPoly r Y' P m y =
        (r : ℝ) * probRBellPoly r Y μ j y := by
    have hfin00 : (Finset.finAntidiagonal 0 0).filter (fun c ↦ ∀ i, 0 < c i) = {Fin.elim0} := by
      ext c
      simp [Subsingleton.elim c Fin.elim0]
    rw [Finset.sum_range_one, hfin00, Finset.sum_range_succ]
    simp_rw [Finset.sum_singleton]
    have hlow :
        ∑ m ∈ Finset.range j,
            y ^ 0 / (Nat.factorial 0 : ℝ) * (j.choose m : ℝ) *
              ((Nat.multinomial Finset.univ Fin.elim0 : ℝ) *
                P[fun ω ↦ partialSum Y_seq 0 ω ^ (j - m) * ∏ i : Fin 0, Y_seq i ω ^ Fin.elim0 i]) *
              probRBellPoly r Y' P m y = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hlt : m < j := Finset.mem_range.mp hm
      simp [zero_pow (Nat.sub_ne_zero_of_lt hlt)]
    rw [hlow, zero_add, probRBellPoly_congr_identDistrib hident_Y r j y]
    simp [integral_const]
  -- Evaluate the `l = 1` term
  have hl1 :
      ((Nat.choose 1 1 : ℝ) * (r : ℝ) ^ (1 - 1)) *
          ∑ k ∈ Finset.range (1 + 1), ∑ m ∈ Finset.range (j + 1),
            y ^ k / (k.factorial : ℝ) * (j.choose m : ℝ) *
              (∑ c ∈ (Finset.finAntidiagonal k 1).filter (fun c ↦ ∀ i, 0 < c i),
                (Nat.multinomial Finset.univ c : ℝ) *
                  P[fun ω ↦ partialSum Y_seq k ω ^ (j - m) * ∏ i : Fin k, Y_seq i ω ^ c i]) *
              probRBellPoly r Y' P m y =
        y * ∑ k ∈ Finset.range (j + 1),
          (j.choose k : ℝ) * μ[Y ^ (k + 1)] * probRBellPoly r Y μ (j - k) y := by
    have hfin01 : (Finset.finAntidiagonal 0 1).filter (fun c ↦ ∀ i, 0 < c i) = ∅ := by
      ext c
      simp
    have hfin11 :
        (Finset.finAntidiagonal 1 1).filter (fun c ↦ ∀ i, 0 < c i) = {fun _ : Fin 1 ↦ 1} := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_finAntidiagonal, Fin.sum_univ_one,
        Finset.mem_singleton]
      constructor
      · intro hc
        ext i
        rw [Subsingleton.elim i 0, hc.1]
      · rintro rfl
        exact ⟨rfl, fun _ ↦ Nat.one_pos⟩
    have hmult11 : Nat.multinomial (Finset.univ : Finset (Fin 1)) (fun _ ↦ 1) = 1 := by
      have hu : (Finset.univ : Finset (Fin 1)) = {0} := by ext i; simp [Subsingleton.elim i 0]
      rw [hu, Nat.multinomial_singleton]
    rw [Finset.sum_range_succ, Finset.sum_range_one, hfin01, hfin11]
    simp_rw [Finset.sum_empty, Finset.sum_singleton, hmult11]
    have hk0_zero :
        (∑ m ∈ Finset.range (j + 1),
            y ^ 0 / (Nat.factorial 0 : ℝ) * (j.choose m : ℝ) * 0 * probRBellPoly r Y' P m y) =
          0 := Finset.sum_eq_zero fun _ _ ↦ by ring
    rw [hk0_zero, zero_add]
    simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, one_mul, pow_one,
      Nat.factorial_one, div_one]
    rw [← Finset.sum_range_reflect, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Nat.add_sub_cancel]
    have hint_k :
        (∫ x : Ω', partialSum Y_seq 1 x ^ (j - (j - k)) * ∏ i : Fin 1, Y_seq i x ∂P) =
          μ[Y ^ (k + 1)] := by
      have hprod_omega :
          (fun x : Ω' ↦ partialSum Y_seq 1 x ^ (j - (j - k)) * ∏ i : Fin 1, Y_seq i x) =
            Y' ^ (k + 1) := by
        ext ω
        rw [partialSum_def, Finset.sum_range_one, Fin.prod_univ_one, Nat.sub_sub_self hkj,
          Pi.pow_apply, pow_succ]
        rfl
      rw [congrArg (fun g ↦ ∫ x, g x ∂P) hprod_omega]
      exact hident_Y.pow.integral_eq
    rw [hint_k, probRBellPoly_congr_identDistrib hident_Y r (j - k) y, Nat.choose_symm hkj]
    ring
  rw [hl0, hl1, add_comm]

/-- Concrete non-constant witness for the probabilistic Spivey recurrence: on a probability space
$(\Omega, P)$ carrying an i.i.d. sequence of $\{0, 2\}$-valued random variables with
$\mathbb{E}[Y] = 1$ and $\mathbb{E}[Y^2] = 2$, all hypotheses of `probRBellPoly_add` hold jointly
and the Spivey recurrence evaluates at $(r, n, j, y) = (1, 1, 1, 1)$ to
`probRBell 1 Y P 2 = 6` (strictly separating it from `probRBell 1 (fun _ ↦ 1) P 2 = 5` and
`probBell Y P 2 = 3`). -/
theorem exists_probRBellPoly_spivey_nonconstant_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Y : Ω → ℝ) (Y_seq : ℕ → Ω → ℝ),
      0 ∈ interior (integrableExpSet Y P) ∧
      iIndepFun Y_seq P ∧
      (∀ i, IdentDistrib (Y_seq i) Y P P) ∧
      P[Y] = 1 ∧
      P[Y ^ 2] = 2 ∧
      probRBellPoly 1 Y P (1 + 1) 1 = 6 ∧
      probBell Y P (1 + 1) = 3 ∧
      probRBell 1 (fun _ : Ω ↦ (1 : ℝ)) P (1 + 1) = 5 ∧
      (∑ l ∈ Finset.range (1 + 1),
        ((Nat.choose 1 l : ℝ) * ((1 : ℕ) : ℝ) ^ (1 - l)) *
          ∑ k ∈ Finset.range (l + 1), ∑ m ∈ Finset.range (1 + 1),
            (1 : ℝ) ^ k / (k.factorial : ℝ) * (Nat.choose 1 m : ℝ) *
              (∑ c ∈ (Finset.finAntidiagonal k l).filter (fun c ↦ ∀ i, 0 < c i),
                (Nat.multinomial Finset.univ c : ℝ) *
                  P[fun ω ↦ partialSum Y_seq k ω ^ (1 - m) * ∏ i : Fin k, Y_seq i ω ^ c i]) *
              probRBellPoly 1 Y P m 1) = 6 := by
  obtain ⟨Ω, mΩ, P, hP, Y, Y_seq, hY, hindep, hident, hEY1, hEY2, _, _, hRB, hRB1⟩ :=
    exists_probRBellPoly_nonconstant_witness
  have hB2 : probBell Y P 2 = 3 := by
    rw [probBell_def, probBellPoly_eq_completeBellPoly hY 2 1, Combinatorics.completeBellPoly_two,
      one_mul, one_mul, pow_one, hEY1, hEY2]
    norm_num
  have hRB_poly : probRBellPoly 1 Y P 2 1 = 6 := by
    rw [probRBellPoly_one]
    exact hRB
  have hsp := (probRBellPoly_add hY hindep hident 1 1 1 1).symm.trans hRB_poly
  exact ⟨Ω, mΩ, P, hP, Y, Y_seq, hY, hindep, hident, hEY1, hEY2, hRB_poly, hB2, hRB1, hsp⟩

end Papers.arxiv_2404_02413
