module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gamaliel Cerda-Morales, "On some Properties
   of Generalized Tribonacci Spinors", arXiv:2404.11620 (v1), https://arxiv.org/abs/2404.11620v1,
   DOI: https://doi.org/10.32513/asetmj/1932200825016. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2404_11620.SpinorQuaternion
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Generating Functions, Spinor Matrices, Determinant, and Summation Identities

Formalizes the remaining results of Section 2 of Gamaliel Cerda-Morales, *On some Properties of
Generalized Tribonacci Spinors* (`arXiv:2404.11620v1`): formal and convergent ordinary generating
functions for generalized and classic Tribonacci spinors, the generalized and classic Tribonacci
spinor matrices $\mathcal{Q}_v$ and $\mathcal{T}$ via Vivarelli's product identity, the
constant-determinant formula for classic Tribonacci spinors, and finite summation identities for
generalized and classic Tribonacci spinors.

## Main declarations

- `Papers.arxiv_2404_11620.genTribonacciSpinorSeries_mul_charPoly_zero`,
  `genTribonacciSpinorSeries_mul_charPoly_one`, `genTribonacciGenFun_eq_sum_of_hasSum`: formal
  and convergent generating function identities for $\mathrm{A}_{v,n}$ (`teo:3`, `eq:12`).
- `Papers.arxiv_2404_11620.tribonacciSpinorSeries_mul_charPoly_zero`,
  `tribonacciSpinorSeries_mul_charPoly_one`, `tribonacciGenFun_eq_mkSpinor`: generating
  function for classic Tribonacci spinors $\mathrm{T}_n$ (`main.tex:245-250`).
- `Papers.arxiv_2404_11620.vivarelliMap_genTribonacciQuatMatDetTerm`,
  `vivarelliMap_tribonacciQuatMatDetTerm`: Vivarelli spinor-matrix representations of
  $\frac{1}{t}\det(\mathbf{Q}_v)$ and $\det(\mathbf{T}_v)$ (`teo:4`, `main.tex:254-286`).
- `Papers.arxiv_2404_11620.tribonacciSpinor_det_formula`: determinant identity for classic
  Tribonacci spinors (`main.tex:300-304`).
- `Papers.arxiv_2404_11620.genTribonacciSpinor_sum`, `tribonacciSpinor_sum`: finite summation
  formulas for $\mathrm{A}_{v,n}$ and $\mathrm{T}_n$ (`teo:5`, `main.tex:307-323`).

## Source correspondence

- `main.tex`, lines 221–324 (`teo:3`, `eq:12`, `teo:4`, `teo:5`,
  and corollaries).

## Formalization Notes

- `erratum_tribonacciSpinor_det_index_counterexample`: in `main.tex:303`, the fifth term prints
  $\mathrm{T}_4$ instead of $\mathrm{T}_{n+4}$, which fails at $n = 1$.
- `erratum_genTribonacciSpinor_sum_counterexample`: in `main.tex:311`, the constant numerator prints
  $(r + s)$ instead of $(r + s - 1)$, omitting $-\mathrm{A}_{v,0}$.
- `erratum_tribonacciSpinor_sum_counterexample`: in `main.tex:320`, the constant spinor prints
  $[-3 - i, -2i]^T$ instead of $[-5 - i, -1 - 3i]^T$.
-/

namespace Papers.arxiv_2404_11620

public section

open Complex Matrix

/-! ### Generating functions for generalized and classic Tribonacci spinors -/

/-- Characteristic denominator polynomial $\rho(X) = 1 - r X - s X^2 - t X^3$ in `PowerSeries ℂ`
(`main.tex:227`). -/
noncomputable def genTribonacciCharPolySeries (r s t : ℝ) : PowerSeries ℂ :=
  1 - (r : ℂ) • PowerSeries.X - (s : ℂ) • PowerSeries.X ^ 2 - (t : ℂ) • PowerSeries.X ^ 3

theorem genTribonacciCharPolySeries_def (r s t : ℝ) :
    genTribonacciCharPolySeries r s t =
      1 - (r : ℂ) • PowerSeries.X - (s : ℂ) • PowerSeries.X ^ 2 - (t : ℂ) • PowerSeries.X ^ 3 := by
  unfold genTribonacciCharPolySeries; rfl

/-- Formal ordinary generating function $\sum_{n \ge 0} (\mathrm{A}_{v,n})_j X^n$ of the $j$-th
coordinate of the generalized Tribonacci spinor sequence (`main.tex:230`). -/
noncomputable def genTribonacciSpinorSeries (V₀ V₁ V₂ r s t : ℝ) (j : Fin 2) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ genTribonacciSpinor V₀ V₁ V₂ r s t n j

@[simp]
theorem genTribonacciSpinorSeries_coeff (V₀ V₁ V₂ r s t : ℝ) (j : Fin 2) (n : ℕ) :
    PowerSeries.coeff n (genTribonacciSpinorSeries V₀ V₁ V₂ r s t j) =
      genTribonacciSpinor V₀ V₁ V₂ r s t n j := by
  unfold genTribonacciSpinorSeries; exact PowerSeries.coeff_mk n _

private theorem genTribonacciSpinorSeries_mul_charPoly (V₀ V₁ V₂ r s t : ℝ) (j : Fin 2) :
    genTribonacciSpinorSeries V₀ V₁ V₂ r s t j * genTribonacciCharPolySeries r s t =
      (1 - (r : ℂ) • PowerSeries.X - (s : ℂ) • PowerSeries.X ^ 2) *
          PowerSeries.C (genTribonacciSpinor V₀ V₁ V₂ r s t 0 j) +
        (PowerSeries.X - (r : ℂ) • PowerSeries.X ^ 2) *
          PowerSeries.C (genTribonacciSpinor V₀ V₁ V₂ r s t 1 j) +
        PowerSeries.X ^ 2 * PowerSeries.C (genTribonacciSpinor V₀ V₁ V₂ r s t 2 j) := by
  ext n
  have hmul :
      genTribonacciSpinorSeries V₀ V₁ V₂ r s t j * genTribonacciCharPolySeries r s t =
        genTribonacciSpinorSeries V₀ V₁ V₂ r s t j -
          (r : ℂ) • (genTribonacciSpinorSeries V₀ V₁ V₂ r s t j * PowerSeries.X) -
          (s : ℂ) • (genTribonacciSpinorSeries V₀ V₁ V₂ r s t j * PowerSeries.X * PowerSeries.X) -
          (t : ℂ) • (genTribonacciSpinorSeries V₀ V₁ V₂ r s t j *
            PowerSeries.X * PowerSeries.X * PowerSeries.X) := by
    rw [genTribonacciCharPolySeries_def]
    simp only [PowerSeries.smul_eq_C_mul, pow_succ', ← mul_assoc]
    ring
  rw [hmul]
  rcases n with _ | _ | _ | n
  · simp [-PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mul,
      PowerSeries.coeff_zero_X, sq]
  · simp [PowerSeries.coeff_X, PowerSeries.coeff_succ_mul_X, sq]
    ring
  · simp [PowerSeries.coeff_X, PowerSeries.coeff_succ_mul_X, sq]
    ring
  · simp only [map_sub, PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_succ_mul_X,
      genTribonacciSpinorSeries_coeff, genTribonacciSpinor_add_three, Pi.add_apply,
      Pi.smul_apply, Complex.real_smul, map_add, PowerSeries.coeff_mul_C]
    simp [PowerSeries.coeff_X, sq]
    ring

/-- Formal power series identity for the first spinor coordinate of $g_{\mathrm{A}_{v,n}}(X)$
(`teo:3`, `eq:12`). -/
theorem genTribonacciSpinorSeries_mul_charPoly_zero (V₀ V₁ V₂ r s t : ℝ) :
    genTribonacciSpinorSeries V₀ V₁ V₂ r s t 0 * genTribonacciCharPolySeries r s t =
      (1 - (r : ℂ) • PowerSeries.X - (s : ℂ) • PowerSeries.X ^ 2) *
          PowerSeries.C ((genTribonacci V₀ V₁ V₂ r s t 3 : ℂ) + I * (V₀ : ℂ)) +
        (PowerSeries.X - (r : ℂ) • PowerSeries.X ^ 2) *
          PowerSeries.C ((genTribonacci V₀ V₁ V₂ r s t 4 : ℂ) + I * (V₁ : ℂ)) +
        PowerSeries.X ^ 2 *
          PowerSeries.C ((genTribonacci V₀ V₁ V₂ r s t 5 : ℂ) + I * (V₂ : ℂ)) := by
  simpa using genTribonacciSpinorSeries_mul_charPoly V₀ V₁ V₂ r s t 0

/-- Formal power series identity for the second spinor coordinate of $g_{\mathrm{A}_{v,n}}(X)$
(`teo:3`, `eq:12`). -/
theorem genTribonacciSpinorSeries_mul_charPoly_one (V₀ V₁ V₂ r s t : ℝ) :
    genTribonacciSpinorSeries V₀ V₁ V₂ r s t 1 * genTribonacciCharPolySeries r s t =
      (1 - (r : ℂ) • PowerSeries.X - (s : ℂ) • PowerSeries.X ^ 2) *
          PowerSeries.C ((V₁ : ℂ) + I * (V₂ : ℂ)) +
        (PowerSeries.X - (r : ℂ) • PowerSeries.X ^ 2) *
          PowerSeries.C ((V₂ : ℂ) + I * (genTribonacci V₀ V₁ V₂ r s t 3 : ℂ)) +
        PowerSeries.X ^ 2 *
          PowerSeries.C ((genTribonacci V₀ V₁ V₂ r s t 3 : ℂ) +
            I * (genTribonacci V₀ V₁ V₂ r s t 4 : ℂ)) := by
  simpa using genTribonacciSpinorSeries_mul_charPoly V₀ V₁ V₂ r s t 1

/-- Rational generating function $g_{\mathrm{A}_{v,n}}(x)$ on the right-hand side of `eq:12`
(`main.tex:225-227`). -/
noncomputable def genTribonacciGenFun (V₀ V₁ V₂ r s t : ℝ) (x : ℂ) : Spinor :=
  let ρ : ℂ := 1 - (r : ℂ) * x - (s : ℂ) * x ^ 2 - (t : ℂ) * x ^ 3
  let ρ₁ : ℂ := 1 - (r : ℂ) * x - (s : ℂ) * x ^ 2
  let ρ₂ : ℂ := x - (r : ℂ) * x ^ 2
  let V := genTribonacci V₀ V₁ V₂ r s t
  ρ⁻¹ • mkSpinor
    (ρ₁ * (V 3 : ℂ) + ρ₂ * (V 4 : ℂ) + x ^ 2 * (V 5 : ℂ) +
      I * (ρ₁ * (V 0 : ℂ) + ρ₂ * (V 1 : ℂ) + x ^ 2 * (V 2 : ℂ)))
    (ρ₁ * (V 1 : ℂ) + ρ₂ * (V 2 : ℂ) + x ^ 2 * (V 3 : ℂ) +
      I * (ρ₁ * (V 2 : ℂ) + ρ₂ * (V 3 : ℂ) + x ^ 2 * (V 4 : ℂ)))

theorem genTribonacciGenFun_def (V₀ V₁ V₂ r s t : ℝ) (x : ℂ) :
    genTribonacciGenFun V₀ V₁ V₂ r s t x =
      (1 - (r : ℂ) * x - (s : ℂ) * x ^ 2 - (t : ℂ) * x ^ 3)⁻¹ • mkSpinor
        ((1 - (r : ℂ) * x - (s : ℂ) * x ^ 2) * (genTribonacci V₀ V₁ V₂ r s t 3 : ℂ) +
          (x - (r : ℂ) * x ^ 2) * (genTribonacci V₀ V₁ V₂ r s t 4 : ℂ) +
          x ^ 2 * (genTribonacci V₀ V₁ V₂ r s t 5 : ℂ) +
          I * ((1 - (r : ℂ) * x - (s : ℂ) * x ^ 2) * (V₀ : ℂ) +
            (x - (r : ℂ) * x ^ 2) * (V₁ : ℂ) + x ^ 2 * (V₂ : ℂ)))
        ((1 - (r : ℂ) * x - (s : ℂ) * x ^ 2) * (V₁ : ℂ) +
          (x - (r : ℂ) * x ^ 2) * (V₂ : ℂ) +
          x ^ 2 * (genTribonacci V₀ V₁ V₂ r s t 3 : ℂ) +
          I * ((1 - (r : ℂ) * x - (s : ℂ) * x ^ 2) * (V₂ : ℂ) +
            (x - (r : ℂ) * x ^ 2) * (genTribonacci V₀ V₁ V₂ r s t 3 : ℂ) +
            x ^ 2 * (genTribonacci V₀ V₁ V₂ r s t 4 : ℂ))) := by
  unfold genTribonacciGenFun
  dsimp only
  rw [genTribonacci_zero, genTribonacci_one, genTribonacci_two]

/-- Convergent series form of Theorem 3 (`teo:3`, `eq:12`): wherever $\sum_{n \ge 0} x^n
\mathrm{A}_{v,n}$ converges to $g$ and $\rho(x) = 1 - r x - s x^2 - t x^3 \ne 0$, $g$ equals
`genTribonacciGenFun V₀ V₁ V₂ r s t x`. -/
theorem genTribonacciGenFun_eq_sum_of_hasSum (V₀ V₁ V₂ r s t : ℝ) (x : ℂ) (g : Spinor)
    (hg : HasSum (fun n ↦ x ^ n • genTribonacciSpinor V₀ V₁ V₂ r s t n) g)
    (hρ : 1 - (r : ℂ) * x - (s : ℂ) * x ^ 2 - (t : ℂ) * x ^ 3 ≠ 0) :
    g = genTribonacciGenFun V₀ V₁ V₂ r s t x := by
  set A := genTribonacciSpinor V₀ V₁ V₂ r s t
  set f : ℕ → Spinor := fun n ↦ x ^ n • A n
  have h1 : HasSum (fun n ↦ f (n + 1)) (g - f 0) := by
    have h1' := (hasSum_nat_add_iff' (f := f) 1).mpr hg
    simpa [Finset.sum_range_one] using h1'
  have h2 : HasSum (fun n ↦ f (n + 2)) (g - (f 0 + f 1)) := by
    have h2' := (hasSum_nat_add_iff' (f := f) 2).mpr hg
    simpa [Finset.sum_range_succ, Finset.sum_range_one, add_assoc] using h2'
  have h3 : HasSum (fun n ↦ f (n + 3)) (g - (f 0 + f 1 + f 2)) := by
    have h3' := (hasSum_nat_add_iff' (f := f) 3).mpr hg
    simpa [Finset.sum_range_succ, Finset.sum_range_one, add_assoc] using h3'
  have hcomb :
      HasSum (fun n ↦ f (n + 3) + (-((r : ℂ) * x)) • f (n + 2) +
          (-((s : ℂ) * x ^ 2)) • f (n + 1) + (-((t : ℂ) * x ^ 3)) • f n)
        ((g - (f 0 + f 1 + f 2)) + (-((r : ℂ) * x)) • (g - (f 0 + f 1)) +
          (-((s : ℂ) * x ^ 2)) • (g - f 0) + (-((t : ℂ) * x ^ 3)) • g) :=
    ((h3.add (h2.const_smul _)).add (h1.const_smul _)).add (hg.const_smul _)
  have hterm :
      (fun n ↦ f (n + 3) + (-((r : ℂ) * x)) • f (n + 2) +
        (-((s : ℂ) * x ^ 2)) • f (n + 1) + (-((t : ℂ) * x ^ 3)) • f n) = fun _ ↦ 0 := by
    ext n j
    simp only [f, A, Pi.add_apply, Pi.smul_apply, smul_eq_mul, genTribonacciSpinor_add_three,
      Complex.real_smul, Pi.zero_apply]
    ring
  rw [hterm] at hcomb
  have hzero :
      (g - (f 0 + f 1 + f 2)) + (-((r : ℂ) * x)) • (g - (f 0 + f 1)) +
        (-((s : ℂ) * x ^ 2)) • (g - f 0) + (-((t : ℂ) * x ^ 3)) • g = 0 :=
    hcomb.unique hasSum_zero
  set ρ : ℂ := 1 - (r : ℂ) * x - (s : ℂ) * x ^ 2 - (t : ℂ) * x ^ 3
  have hρg :
      ρ • g = f 0 + (f 1 - ((r : ℂ) * x) • f 0) +
        (f 2 - ((r : ℂ) * x) • f 1 - ((s : ℂ) * x ^ 2) • f 0) := by
    ext j
    have hj := congr_fun hzero j
    simp only [ρ, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hj ⊢
    linear_combination hj
  have hg_eq :
      g = ρ⁻¹ • (f 0 + (f 1 - ((r : ℂ) * x) • f 0) +
        (f 2 - ((r : ℂ) * x) • f 1 - ((s : ℂ) * x ^ 2) • f 0)) := by
    rw [← hρg, inv_smul_smul₀ hρ]
  rw [hg_eq, genTribonacciGenFun_def]
  congr 1
  apply spinor_ext
  · simp [f, A, pow_zero, pow_one]
    ring
  · simp [f, A, pow_zero, pow_one]
    ring

private theorem classic_genTribonacci_three : genTribonacci 0 1 1 1 1 1 3 = 2 := by
  simpa [tribonacciSeq_def] using tribonacciSeq_three

private theorem classic_genTribonacci_four : genTribonacci 0 1 1 1 1 1 4 = 4 := by
  simpa [tribonacciSeq_def] using tribonacciSeq_four

private theorem classic_genTribonacci_five : genTribonacci 0 1 1 1 1 1 5 = 7 := by
  simpa [tribonacciSeq_def] using tribonacciSeq_five

private theorem classic_genTribonacci_six : genTribonacci 0 1 1 1 1 1 6 = 13 := by
  rw [genTribonacci_add_three, classic_genTribonacci_five, classic_genTribonacci_four,
    classic_genTribonacci_three]
  norm_num

private theorem classic_genTribonacci_seven : genTribonacci 0 1 1 1 1 1 7 = 24 := by
  rw [genTribonacci_add_three, classic_genTribonacci_six, classic_genTribonacci_five,
    classic_genTribonacci_four]
  norm_num

private theorem classic_genTribonacci_eight : genTribonacci 0 1 1 1 1 1 8 = 44 := by
  rw [genTribonacci_add_three, classic_genTribonacci_seven, classic_genTribonacci_six,
    classic_genTribonacci_five]
  norm_num

/-- Formal ordinary generating function $\sum_{n \ge 0} (\mathrm{T}_n)_j X^n$ of the $j$-th
coordinate of the classic Tribonacci spinor sequence (`main.tex:246`). -/
noncomputable def tribonacciSpinorSeries (j : Fin 2) : PowerSeries ℂ :=
  genTribonacciSpinorSeries 0 1 1 1 1 1 j

theorem tribonacciSpinorSeries_def (j : Fin 2) :
    tribonacciSpinorSeries j = genTribonacciSpinorSeries 0 1 1 1 1 1 j := by
  unfold tribonacciSpinorSeries; rfl

/-- Formal power series identity for the first spinor coordinate of classic Tribonacci spinors
$\mathrm{T}_n$ (`main.tex:248`). -/
theorem tribonacciSpinorSeries_mul_charPoly_zero :
    tribonacciSpinorSeries 0 * genTribonacciCharPolySeries 1 1 1 =
      PowerSeries.C 2 + PowerSeries.C (2 + I) * PowerSeries.X + PowerSeries.X ^ 2 := by
  rw [tribonacciSpinorSeries_def, genTribonacciSpinorSeries_mul_charPoly_zero,
    classic_genTribonacci_three, classic_genTribonacci_four, classic_genTribonacci_five]
  simp only [Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_ofNat, one_smul, mul_zero,
    add_zero, mul_one, map_add, map_ofNat]
  ring

/-- Formal power series identity for the second spinor coordinate of classic Tribonacci spinors
$\mathrm{T}_n$ (`main.tex:248`). -/
theorem tribonacciSpinorSeries_mul_charPoly_one :
    tribonacciSpinorSeries 1 * genTribonacciCharPolySeries 1 1 1 =
      PowerSeries.C (1 + I) + PowerSeries.C I * PowerSeries.X +
        PowerSeries.C I * PowerSeries.X ^ 2 := by
  rw [tribonacciSpinorSeries_def, genTribonacciSpinorSeries_mul_charPoly_one,
    classic_genTribonacci_three, classic_genTribonacci_four]
  simp only [Complex.ofReal_one, Complex.ofReal_ofNat, one_smul, mul_one, map_add, map_mul,
    map_one, map_ofNat]
  ring

/-- Closed-form rational generating function $g_{\mathrm{T}_n}(x)$ for classic Tribonacci spinors
(`main.tex:245-250`). -/
theorem tribonacciGenFun_eq_mkSpinor (x : ℂ) :
    genTribonacciGenFun 0 1 1 1 1 1 x =
      (1 - x - x ^ 2 - x ^ 3)⁻¹ •
        mkSpinor (2 + 2 * x + x ^ 2 + I * x) (1 + I * (1 + x + x ^ 2)) := by
  rw [genTribonacciGenFun_def, classic_genTribonacci_three, classic_genTribonacci_four,
    classic_genTribonacci_five]
  congr 1
  · simp
  · apply spinor_ext <;> simp <;> ring

/-! ### Generalized and classic Tribonacci spinor matrices -/

/-- The $2 \times 2$ complex matrix $\breve{\mathrm{A}}_{v,n}$ associated to the $n$-th
generalized Tribonacci quaternion $Q_{v,n}$ via Vivarelli's product identity (`teo:4`). -/
def genTribonacciSpinorMatEntry (V₀ V₁ V₂ r s t : ℝ) (n : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  vivarelliMat (genTribonacciQuat V₀ V₁ V₂ r s t n)

theorem genTribonacciSpinorMatEntry_def (V₀ V₁ V₂ r s t : ℝ) (n : ℕ) :
    genTribonacciSpinorMatEntry V₀ V₁ V₂ r s t n =
      vivarelliMat (genTribonacciQuat V₀ V₁ V₂ r s t n) := by
  unfold genTribonacciSpinorMatEntry; rfl

/-- Auxiliary quaternion $K_{v,n} = s Q_{v,n+1} + t Q_{v,n}$ appearing in the middle column of
$\mathbf{Q}_v$ (`main.tex:265`, `main.tex:298`). -/
def genTribonacciKQuat (V₀ V₁ V₂ r s t : ℝ) (n : ℕ) : Quaternion ℝ :=
  s • genTribonacciQuat V₀ V₁ V₂ r s t (n + 1) + t • genTribonacciQuat V₀ V₁ V₂ r s t n

theorem genTribonacciKQuat_def (V₀ V₁ V₂ r s t : ℝ) (n : ℕ) :
    genTribonacciKQuat V₀ V₁ V₂ r s t n =
      s • genTribonacciQuat V₀ V₁ V₂ r s t (n + 1) + t • genTribonacciQuat V₀ V₁ V₂ r s t n := by
  unfold genTribonacciKQuat; rfl

/-- Auxiliary spinor matrix $\breve{\mathrm{K}}_{v,n} = s \breve{\mathrm{A}}_{v,n+1} +
t \breve{\mathrm{A}}_{v,n}$ appearing in $\mathcal{Q}_v$ (`teo:4`, `main.tex:259`). -/
def genTribonacciKMat (V₀ V₁ V₂ r s t : ℝ) (n : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (s : ℂ) • genTribonacciSpinorMatEntry V₀ V₁ V₂ r s t (n + 1) +
    (t : ℂ) • genTribonacciSpinorMatEntry V₀ V₁ V₂ r s t n

theorem genTribonacciKMat_def (V₀ V₁ V₂ r s t : ℝ) (n : ℕ) :
    genTribonacciKMat V₀ V₁ V₂ r s t n =
      (s : ℂ) • genTribonacciSpinorMatEntry V₀ V₁ V₂ r s t (n + 1) +
        (t : ℂ) • genTribonacciSpinorMatEntry V₀ V₁ V₂ r s t n := by
  unfold genTribonacciKMat; rfl

private theorem vivarelliMat_genTribonacciKQuat (V₀ V₁ V₂ r s t : ℝ) (n : ℕ) :
    vivarelliMat (genTribonacciKQuat V₀ V₁ V₂ r s t n) = genTribonacciKMat V₀ V₁ V₂ r s t n := by
  rw [genTribonacciKQuat_def, genTribonacciKMat_def, vivarelliMat_add, vivarelliMat_smul,
    vivarelliMat_smul, genTribonacciSpinorMatEntry_def, genTribonacciSpinorMatEntry_def]

/-- Explicit matrix entries of $\breve{\mathrm{A}}_{v,0}$ (`teo:4`, `main.tex:260`). -/
theorem genTribonacciSpinorMatEntry_zero (V₀ V₁ V₂ r s t : ℝ) :
    genTribonacciSpinorMatEntry V₀ V₁ V₂ r s t 0 =
      mkMat2 ((genTribonacci V₀ V₁ V₂ r s t 3 : ℂ) + I * (V₀ : ℂ))
        ((V₁ : ℂ) - I * (V₂ : ℂ))
        ((V₁ : ℂ) + I * (V₂ : ℂ))
        (-(genTribonacci V₀ V₁ V₂ r s t 3 : ℂ) + I * (V₀ : ℂ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [genTribonacciSpinorMatEntry_def]

/-- Explicit matrix entries of $\breve{\mathrm{A}}_{v,1}$ (`teo:4`, `main.tex:260`). -/
theorem genTribonacciSpinorMatEntry_one (V₀ V₁ V₂ r s t : ℝ) :
    genTribonacciSpinorMatEntry V₀ V₁ V₂ r s t 1 =
      mkMat2 ((genTribonacci V₀ V₁ V₂ r s t 4 : ℂ) + I * (V₁ : ℂ))
        ((V₂ : ℂ) - I * (genTribonacci V₀ V₁ V₂ r s t 3 : ℂ))
        ((V₂ : ℂ) + I * (genTribonacci V₀ V₁ V₂ r s t 3 : ℂ))
        (-(genTribonacci V₀ V₁ V₂ r s t 4 : ℂ) + I * (V₁ : ℂ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [genTribonacciSpinorMatEntry_def]

/-- Explicit matrix entries of $\breve{\mathrm{A}}_{v,2}$ (`teo:4`, `main.tex:260`). -/
theorem genTribonacciSpinorMatEntry_two (V₀ V₁ V₂ r s t : ℝ) :
    genTribonacciSpinorMatEntry V₀ V₁ V₂ r s t 2 =
      mkMat2 ((genTribonacci V₀ V₁ V₂ r s t 5 : ℂ) + I * (V₂ : ℂ))
        ((genTribonacci V₀ V₁ V₂ r s t 3 : ℂ) - I * (genTribonacci V₀ V₁ V₂ r s t 4 : ℂ))
        ((genTribonacci V₀ V₁ V₂ r s t 3 : ℂ) + I * (genTribonacci V₀ V₁ V₂ r s t 4 : ℂ))
        (-(genTribonacci V₀ V₁ V₂ r s t 5 : ℂ) + I * (V₂ : ℂ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [genTribonacciSpinorMatEntry_def]

/-- Quaternion determinant expansion $\frac{1}{t}\det(\mathbf{Q}_v)$ (`teo:4`,
`main.tex:266-267`). -/
def genTribonacciQuatMatDetTerm (V₀ V₁ V₂ r s t : ℝ) : Quaternion ℝ :=
  let Q := genTribonacciQuat V₀ V₁ V₂ r s t;
  let K := genTribonacciKQuat V₀ V₁ V₂ r s t;
  Q 1 * K 1 * Q 4 + Q 2 * K 2 * Q 2 + Q 3 * K 0 * Q 3 -
    Q 1 * K 2 * Q 3 - Q 2 * K 0 * Q 4 - Q 3 * K 1 * Q 2

/-- Spinor-matrix expansion corresponding to $\sigma(\frac{1}{t}\det(\mathbf{Q}_v))$
(`teo:4`, `main.tex:268-269`). -/
def genTribonacciSpinorMatDetTerm (V₀ V₁ V₂ r s t : ℝ) : Spinor :=
  let A := genTribonacciSpinor V₀ V₁ V₂ r s t;
  let Amat := genTribonacciSpinorMatEntry V₀ V₁ V₂ r s t;
  let Kmat := genTribonacciKMat V₀ V₁ V₂ r s t;
  -((Amat 1 * Kmat 1) *ᵥ A 4) - ((Amat 2 * Kmat 2) *ᵥ A 2) - ((Amat 3 * Kmat 0) *ᵥ A 3) +
    ((Amat 1 * Kmat 2) *ᵥ A 3) + ((Amat 2 * Kmat 0) *ᵥ A 4) + ((Amat 3 * Kmat 1) *ᵥ A 2)

/-- Theorem 4 (`teo:4`, `main.tex:266-269`): Vivarelli's correspondence maps the quaternion
determinant expansion $\frac{1}{t}\det(\mathbf{Q}_v)$ to the six-term spinor matrix expansion
from $\mathcal{Q}_v$. -/
theorem vivarelliMap_genTribonacciQuatMatDetTerm (V₀ V₁ V₂ r s t : ℝ) :
    vivarelliMap (genTribonacciQuatMatDetTerm V₀ V₁ V₂ r s t) =
      genTribonacciSpinorMatDetTerm V₀ V₁ V₂ r s t := by
  unfold genTribonacciQuatMatDetTerm genTribonacciSpinorMatDetTerm
  have hA (k : ℕ) :
      vivarelliMap (genTribonacciQuat V₀ V₁ V₂ r s t k) =
        genTribonacciSpinor V₀ V₁ V₂ r s t k := by
    apply spinor_ext <;> simp
  simp only [map_add, map_sub, vivarelliMap_mul_mul, vivarelliMat_genTribonacciKQuat,
    ← genTribonacciSpinorMatEntry_def, hA]
  apply spinor_ext <;> simp <;> ring

/-- The $2 \times 2$ complex matrix $\breve{\mathrm{T}}_n$ associated to the $n$-th classic
Tribonacci quaternion $Q_n$ (`main.tex:280`). -/
def tribonacciSpinorMatEntry (n : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  genTribonacciSpinorMatEntry 0 1 1 1 1 1 n

theorem tribonacciSpinorMatEntry_def (n : ℕ) :
    tribonacciSpinorMatEntry n = genTribonacciSpinorMatEntry 0 1 1 1 1 1 n := by
  unfold tribonacciSpinorMatEntry; rfl

/-- Explicit matrix $\breve{\mathrm{T}}_0$ (`main.tex:285`). -/
theorem tribonacciSpinorMatEntry_zero :
    tribonacciSpinorMatEntry 0 = mkMat2 2 (1 - I) (1 + I) (-2) := by
  rw [tribonacciSpinorMatEntry_def, genTribonacciSpinorMatEntry_zero,
    classic_genTribonacci_three]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Explicit matrix $\breve{\mathrm{T}}_1$ (`main.tex:285`). -/
theorem tribonacciSpinorMatEntry_one :
    tribonacciSpinorMatEntry 1 = mkMat2 (4 + I) (1 - 2 * I) (1 + 2 * I) (-4 + I) := by
  rw [tribonacciSpinorMatEntry_def, genTribonacciSpinorMatEntry_one,
    classic_genTribonacci_three, classic_genTribonacci_four]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Explicit matrix $\breve{\mathrm{T}}_2$ (`main.tex:285`). -/
theorem tribonacciSpinorMatEntry_two :
    tribonacciSpinorMatEntry 2 = mkMat2 (7 + I) (2 - 4 * I) (2 + 4 * I) (-7 + I) := by
  rw [tribonacciSpinorMatEntry_def, genTribonacciSpinorMatEntry_two,
    classic_genTribonacci_three, classic_genTribonacci_four, classic_genTribonacci_five]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Specialization of Theorem 4 (`main.tex:279-286`) to the classic Tribonacci matrix
$\mathcal{T}$. -/
theorem vivarelliMap_tribonacciQuatMatDetTerm :
    vivarelliMap (genTribonacciQuatMatDetTerm 0 1 1 1 1 1) =
      genTribonacciSpinorMatDetTerm 0 1 1 1 1 1 :=
  vivarelliMap_genTribonacciQuatMatDetTerm 0 1 1 1 1 1

/-! ### Determinant formula for classic Tribonacci spinors -/

/-- The auxiliary matrix $\breve{\mathrm{L}}_n = \breve{\mathrm{T}}_{n+1} +
\breve{\mathrm{T}}_n$ (`main.tex:303`). -/
def tribonacciLMat (n : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  tribonacciSpinorMatEntry (n + 1) + tribonacciSpinorMatEntry n

theorem tribonacciLMat_def (n : ℕ) :
    tribonacciLMat n = tribonacciSpinorMatEntry (n + 1) + tribonacciSpinorMatEntry n := by
  unfold tribonacciLMat; rfl

private def tribonacciQuatDetTerm (n : ℕ) : Quaternion ℝ :=
  let Q := tribonacciQuat;
  let L (k : ℕ) : Quaternion ℝ := Q (k + 1) + Q k;
  -(Q (n + 1) * L (n + 1) * Q (n + 4)) - Q (n + 2) * L (n + 2) * Q (n + 2) -
    Q (n + 3) * L n * Q (n + 3) + Q (n + 1) * L (n + 2) * Q (n + 3) +
    Q (n + 2) * L n * Q (n + 4) + Q (n + 3) * L (n + 1) * Q (n + 2)

private theorem tribonacciQuat_add_three (n : ℕ) :
    tribonacciQuat (n + 3) =
      tribonacciQuat (n + 2) + tribonacciQuat (n + 1) + tribonacciQuat n := by
  simpa [tribonacciQuat_def] using genTribonacciQuat_add_three 0 1 1 1 1 1 n

private theorem tribonacciQuatDetTerm_succ (n : ℕ) :
    tribonacciQuatDetTerm (n + 1) = tribonacciQuatDetTerm n := by
  dsimp only [tribonacciQuatDetTerm]
  simp only [Nat.add_assoc, Nat.reduceAdd]
  have h5 : tribonacciQuat (n + 5) =
      tribonacciQuat (n + 4) + tribonacciQuat (n + 3) + tribonacciQuat (n + 2) :=
    tribonacciQuat_add_three (n + 2)
  have h4 : tribonacciQuat (n + 4) =
      tribonacciQuat (n + 3) + tribonacciQuat (n + 2) + tribonacciQuat (n + 1) :=
    tribonacciQuat_add_three (n + 1)
  have h3 : tribonacciQuat (n + 3) =
      tribonacciQuat (n + 2) + tribonacciQuat (n + 1) + tribonacciQuat n :=
    tribonacciQuat_add_three n
  rw [h5, h4, h3]
  ext <;> (simp; ring)

private theorem tribonacciQuatDetTerm_eq_zero (n : ℕ) :
    tribonacciQuatDetTerm n = tribonacciQuatDetTerm 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tribonacciQuatDetTerm_succ, ih]

private theorem tribonacciQuatDetTerm_zero_eq :
    tribonacciQuatDetTerm 0 = ⟨4, 4, -4, -4⟩ := by
  dsimp only [tribonacciQuatDetTerm]
  ext <;>
    (simp [tribonacciQuat_def, classic_genTribonacci_three, classic_genTribonacci_four,
      classic_genTribonacci_five, classic_genTribonacci_six, classic_genTribonacci_seven];
     norm_num)

/-- Determinant formula for classic Tribonacci spinors (`main.tex:300-304`, corrected index
$\mathrm{T}_{n+4}$ in the fifth term): for all $n \ge 0$, the alternating spinor matrix
expansion equals $4 [-1 + i, 1 - i]^T$. -/
theorem tribonacciSpinor_det_formula (n : ℕ) :
    (tribonacciSpinorMatEntry (n + 1) * tribonacciLMat (n + 1)) *ᵥ tribonacciSpinor (n + 4) +
      (tribonacciSpinorMatEntry (n + 2) * tribonacciLMat (n + 2)) *ᵥ tribonacciSpinor (n + 2) +
      (tribonacciSpinorMatEntry (n + 3) * tribonacciLMat n) *ᵥ tribonacciSpinor (n + 3) -
      (tribonacciSpinorMatEntry (n + 1) * tribonacciLMat (n + 2)) *ᵥ tribonacciSpinor (n + 3) -
      (tribonacciSpinorMatEntry (n + 2) * tribonacciLMat n) *ᵥ tribonacciSpinor (n + 4) -
      (tribonacciSpinorMatEntry (n + 3) * tribonacciLMat (n + 1)) *ᵥ tribonacciSpinor (n + 2) =
      (4 : ℂ) • mkSpinor (-1 + I) (1 - I) := by
  have h := congr_arg vivarelliMap
    ((tribonacciQuatDetTerm_eq_zero n).trans tribonacciQuatDetTerm_zero_eq)
  have hL (k : ℕ) :
      vivarelliMat (tribonacciQuat (k + 1) + tribonacciQuat k) = tribonacciLMat k := by
    rw [vivarelliMat_add, tribonacciLMat_def, tribonacciSpinorMatEntry_def,
      tribonacciSpinorMatEntry_def, genTribonacciSpinorMatEntry_def,
      genTribonacciSpinorMatEntry_def, tribonacciQuat_def, tribonacciQuat_def]
  dsimp only [tribonacciQuatDetTerm] at h
  simp only [Nat.add_assoc, Nat.reduceAdd, map_add, map_sub, map_neg, neg_neg,
    sub_neg_eq_add, ← sub_eq_add_neg, vivarelliMap_mul_mul, hL] at h
  have hmat (k : ℕ) : vivarelliMat (tribonacciQuat k) = tribonacciSpinorMatEntry k := by
    rw [tribonacciSpinorMatEntry_def, genTribonacciSpinorMatEntry_def, tribonacciQuat_def]
  have hsp (k : ℕ) : vivarelliMap (tribonacciQuat k) = tribonacciSpinor k := by
    apply spinor_ext <;> simp [tribonacciSpinor_def, tribonacciQuat_def]
  simp only [hmat, hsp] at h
  rw [h]
  apply spinor_ext <;> simp <;> ring

/-- Counterexample to the printed index $\mathrm{T}_4$ (instead of $\mathrm{T}_{n+4}$) in the
fifth term of `main.tex:303` at $n = 1$. -/
theorem erratum_tribonacciSpinor_det_index_counterexample :
    (tribonacciSpinorMatEntry 2 * tribonacciLMat 2) *ᵥ tribonacciSpinor 5 +
      (tribonacciSpinorMatEntry 3 * tribonacciLMat 3) *ᵥ tribonacciSpinor 3 +
      (tribonacciSpinorMatEntry 4 * tribonacciLMat 1) *ᵥ tribonacciSpinor 4 -
      (tribonacciSpinorMatEntry 2 * tribonacciLMat 3) *ᵥ tribonacciSpinor 4 -
      (tribonacciSpinorMatEntry 3 * tribonacciLMat 1) *ᵥ tribonacciSpinor 4 -
      (tribonacciSpinorMatEntry 4 * tribonacciLMat 2) *ᵥ tribonacciSpinor 3 ≠
      (4 : ℂ) • mkSpinor (-1 + I) (1 - I) := by
  intro hprinted
  have htrue := tribonacciSpinor_det_formula 1
  have hdiff :
      (tribonacciSpinorMatEntry 3 * tribonacciLMat 1) *ᵥ
        (tribonacciSpinor 5 - tribonacciSpinor 4) = 0 := by
    have hsub := congr_arg (fun v ↦ v - (4 : ℂ) • mkSpinor (-1 + I) (1 - I)) hprinted
    rw [← htrue] at hsub
    ext j
    have hj := congr_fun hsub j
    simp only [Pi.sub_apply, Pi.zero_apply, mulVec, dotProduct, Fin.sum_univ_two] at hj ⊢
    linear_combination hj
  have h0 := congr_fun hdiff 0
  have h0_re := congr_arg Complex.re h0
  simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply, tribonacciLMat_def,
    tribonacciSpinorMatEntry_def, genTribonacciSpinorMatEntry_def, tribonacciSpinor_def,
    vivarelliMat_zero_zero, vivarelliMat_zero_one, vivarelliMat_one_zero, vivarelliMat_one_one,
    genTribonacciQuat_re, genTribonacciQuat_imI, genTribonacciQuat_imJ, genTribonacciQuat_imK,
    Pi.sub_apply, genTribonacciSpinor_zero_coord, genTribonacciSpinor_one_coord,
    Matrix.add_apply, Pi.zero_apply, Complex.zero_re, Complex.add_re, Complex.sub_re,
    Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Nat.reduceAdd, genTribonacci_one, classic_genTribonacci_three, classic_genTribonacci_four,
    classic_genTribonacci_five, classic_genTribonacci_six, classic_genTribonacci_seven,
    classic_genTribonacci_eight] at h0_re
  norm_num at h0_re

/-! ### Summation formulas for generalized and classic Tribonacci spinors -/

/-- Theorem 5 (`teo:5`, `main.tex:307-315`, corrected coefficient $r + s - 1$): finite sum of the
first $n + 1$ generalized Tribonacci spinors scaled by $\delta = r + s + t - 1$. -/
theorem genTribonacciSpinor_sum (V₀ V₁ V₂ r s t : ℝ) (n : ℕ) :
    ((r + s + t - 1 : ℝ) : ℂ) •
        ∑ l ∈ Finset.range (n + 1), genTribonacciSpinor V₀ V₁ V₂ r s t l =
      genTribonacciSpinor V₀ V₁ V₂ r s t (n + 2) +
        ((1 - r : ℝ) : ℂ) • genTribonacciSpinor V₀ V₁ V₂ r s t (n + 1) +
        (t : ℂ) • genTribonacciSpinor V₀ V₁ V₂ r s t n +
        mkSpinor
          (((r + s - 1) * genTribonacci V₀ V₁ V₂ r s t 3 +
              (r - 1) * genTribonacci V₀ V₁ V₂ r s t 4 -
              genTribonacci V₀ V₁ V₂ r s t 5 : ℝ) +
            I * (((r + s - 1) * V₀ + (r - 1) * V₁ - V₂ : ℝ) : ℂ))
          (((r + s - 1) * V₁ + (r - 1) * V₂ - genTribonacci V₀ V₁ V₂ r s t 3 : ℝ) +
            I * (((r + s - 1) * V₂ + (r - 1) * genTribonacci V₀ V₁ V₂ r s t 3 -
              genTribonacci V₀ V₁ V₂ r s t 4 : ℝ) : ℂ)) := by
  set A := genTribonacciSpinor V₀ V₁ V₂ r s t
  set C : Spinor :=
    mkSpinor
      (((r + s - 1) * genTribonacci V₀ V₁ V₂ r s t 3 +
          (r - 1) * genTribonacci V₀ V₁ V₂ r s t 4 -
          genTribonacci V₀ V₁ V₂ r s t 5 : ℝ) +
        I * (((r + s - 1) * V₀ + (r - 1) * V₁ - V₂ : ℝ) : ℂ))
      (((r + s - 1) * V₁ + (r - 1) * V₂ - genTribonacci V₀ V₁ V₂ r s t 3 : ℝ) +
        I * (((r + s - 1) * V₂ + (r - 1) * genTribonacci V₀ V₁ V₂ r s t 3 -
          genTribonacci V₀ V₁ V₂ r s t 4 : ℝ) : ℂ))
  have hC : C = ((r + s - 1 : ℝ) : ℂ) • A 0 + ((r - 1 : ℝ) : ℂ) • A 1 - A 2 := by
    apply spinor_ext <;> simp [C, A] <;> ring
  rw [hC]
  induction n with
  | zero =>
    rw [Finset.sum_range_one]
    apply spinor_ext <;> simp [A] <;> ring
  | succ n ih =>
    rw [Finset.sum_range_succ, smul_add, ih]
    have hrec : A (n + 3) = (r : ℂ) • A (n + 2) + (s : ℂ) • A (n + 1) + (t : ℂ) • A n := by
      simpa [A, Complex.real_smul] using genTribonacciSpinor_add_three V₀ V₁ V₂ r s t n
    rw [show n + 1 + 2 = n + 3 by omega, show n + 1 + 1 = n + 2 by omega, hrec]
    apply spinor_ext <;> simp [A] <;> ring

/-- Counterexample to the printed $(r + s)$ numerator in `main.tex:311` at $n = 0$ for the
classic Tribonacci parameters $(V_0, V_1, V_2; r, s, t) = (0, 1, 1; 1, 1, 1)$. -/
theorem erratum_genTribonacciSpinor_sum_counterexample :
    ((1 + 1 + 1 - 1 : ℝ) : ℂ) •
        ∑ l ∈ Finset.range 1, genTribonacciSpinor 0 1 1 1 1 1 l ≠
      genTribonacciSpinor 0 1 1 1 1 1 2 +
        ((1 - 1 : ℝ) : ℂ) • genTribonacciSpinor 0 1 1 1 1 1 1 +
        (1 : ℂ) • genTribonacciSpinor 0 1 1 1 1 1 0 +
        mkSpinor
          (((1 + 1) * genTribonacci 0 1 1 1 1 1 3 +
              (1 - 1) * genTribonacci 0 1 1 1 1 1 4 -
              genTribonacci 0 1 1 1 1 1 5 : ℝ) +
            I * (((1 + 1) * 0 + (1 - 1) * 1 - 1 : ℝ) : ℂ))
          (((1 + 1) * 1 + (1 - 1) * 1 - genTribonacci 0 1 1 1 1 1 3 : ℝ) +
            I * (((1 + 1) * 1 + (1 - 1) * genTribonacci 0 1 1 1 1 1 3 -
              genTribonacci 0 1 1 1 1 1 4 : ℝ) : ℂ)) := by
  intro h
  have h0 := congr_fun h 0
  have h0_re := congr_arg Complex.re h0
  simp only [Finset.sum_range_one, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    genTribonacciSpinor_zero_coord, mkSpinor_zero, Nat.reduceAdd, genTribonacci_zero,
    genTribonacci_one, genTribonacci_two, classic_genTribonacci_three, classic_genTribonacci_four,
    classic_genTribonacci_five, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im] at h0_re
  norm_num at h0_re

/-- Summation formula for classic Tribonacci spinors (`main.tex:317-323`, corrected constant
spinor $[-5 - i, -1 - 3i]^T$). -/
theorem tribonacciSpinor_sum (n : ℕ) :
    ∑ l ∈ Finset.range (n + 1), tribonacciSpinor l =
      ((1 / 2 : ℝ) : ℂ) •
        (tribonacciSpinor (n + 2) + tribonacciSpinor n + mkSpinor (-5 - I) (-1 - 3 * I)) := by
  have h := genTribonacciSpinor_sum 0 1 1 1 1 1 n
  rw [classic_genTribonacci_three, classic_genTribonacci_four, classic_genTribonacci_five] at h
  have h2 : (2 : ℂ) • ∑ l ∈ Finset.range (n + 1), tribonacciSpinor l =
      tribonacciSpinor (n + 2) + tribonacciSpinor n + mkSpinor (-5 - I) (-1 - 3 * I) := by
    ext j
    have hj := congr_fun h j
    simp only [tribonacciSpinor_def, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hj ⊢
    fin_cases j <;> (simp at hj ⊢; linear_combination hj)
  calc
    ∑ l ∈ Finset.range (n + 1), tribonacciSpinor l
      = ((1 / 2 : ℝ) : ℂ) • ((2 : ℂ) • ∑ l ∈ Finset.range (n + 1), tribonacciSpinor l) := by
          ext j
          simp
    _ = ((1 / 2 : ℝ) : ℂ) •
          (tribonacciSpinor (n + 2) + tribonacciSpinor n + mkSpinor (-5 - I) (-1 - 3 * I)) := by
          rw [h2]

/-- Counterexample to the printed constant spinor $[-3 - i, -2i]^T$ in `main.tex:320` at
$n = 0$. -/
theorem erratum_tribonacciSpinor_sum_counterexample :
    ∑ l ∈ Finset.range 1, tribonacciSpinor l ≠
      ((1 / 2 : ℝ) : ℂ) •
        (tribonacciSpinor 2 + tribonacciSpinor 0 + mkSpinor (-3 - I) (-2 * I)) := by
  intro h
  have h0 := congr_fun h 0
  have h0_re := congr_arg Complex.re h0
  simp [tribonacciSpinor_def, classic_genTribonacci_three, classic_genTribonacci_five] at h0_re
  norm_num at h0_re

end

end Papers.arxiv_2404_11620
