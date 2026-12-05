module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Slapar, "Polynomial convexity with
   degree bounds", arXiv:2403.14529, https://arxiv.org/abs/2403.14529. Original paper copyright
   (c) 2024 the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.ConfigurationSpace.Unordered
public import PaperLib.Topology.Constructions.Sym.Configuration
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Papers.arxiv_2403_14529.ConfigurationCounterexamples
public import Papers.arxiv_2403_14529.ConfigurationOrdered
public import TauCeti.Geometry.Manifold.PullbackGroupoid
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Dimension.Basic

import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Dimension.Manifold
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.QuantifierElimination

/-!
# Section 3 (Part 6C): Ordered Semialgebraicity, Dimension $n + 4$, and Vieta Manifolds

Formalization of the nonemptiness, ordered semialgebraicity, $(n + 4)$-dimensionality, and
canonical Vieta algebraic manifold and local-diffeomorphism results in Section 3 of Marko Slapar,
*"Polynomial convexity with degree bounds"* (`arXiv:2403.14529v1`, lines 492–513):
* **Regular $(n + 1)$-gon nonemptiness witness (`regPoly`)**:
  `nonempty_nonConvexOrderedSet`, `nonempty_nonConvexConfigSet`.
* **Ordered semialgebraicity and dimension (`main.tex:496–498`, repaired)**:
  `isSemialgebraic_nonConvexOrderedRealSet`, `semialgebraicDim_nonConvexOrderedRealSet`
  showing `TauCeti.semialgebraicDim (nonConvexOrderedRealSet n) = (n + 4 : ℕ)`.
* **Vieta map and canonical algebraic manifold structure (`main.tex:494–495`)**:
  `vietaMap`, `contDiff_vietaMap`, `isInvertible_fderiv_vietaMap`, `vietaSymChartedSpace`,
  `vietaConfigChartedSpace`, `vietaUnorderedConfigChartedSpace`, and
  `isLocalDiffeomorph_complex_configOfFn` / `isLocalDiffeomorph_real_configOfFn`.

Vieta semialgebraicity, embedded submanifold structures on `Sym ℂ (n + 1)`, `Sym.configSet`, and
`UnorderedConfigurationSpace`, and Vieta real-algebraic refutations are finalized in
`Papers/arxiv_2403_14529/ConfigurationVieta.lean`.

## Source correspondence

In `main.tex` (Section 3, `arXiv:2403.14529v1`):
* Semialgebraicity and dimension in ordered coordinates (`main.tex:496–498`, repaired):
  `Papers.arxiv_2403_14529.nonConvexOrderedRealSet`,
  `Papers.arxiv_2403_14529.isSemialgebraic_nonConvexOrderedRealSet`,
  `Papers.arxiv_2403_14529.semialgebraicDim_nonConvexOrderedRealSet`,
  `Papers.arxiv_2403_14529.nonConvexConfigSet`.
* Vieta algebraic manifold and local diffeomorphism (`main.tex:494–495`):
  `Papers.arxiv_2403_14529.vietaMap`, `Papers.arxiv_2403_14529.isInvertible_fderiv_vietaMap`,
  `Papers.arxiv_2403_14529.vietaSymChartedSpace`,
  `Papers.arxiv_2403_14529.vietaConfigChartedSpace`,
  `Papers.arxiv_2403_14529.vietaUnorderedConfigChartedSpace`,
  `Papers.arxiv_2403_14529.isLocalDiffeomorph_complex_configOfFn`,
  `Papers.arxiv_2403_14529.isLocalDiffeomorph_real_configOfFn`.

## Formalization Notes

In `arXiv:2403.14529v1`, the proposition at `main.tex:496–497` states without qualification that
the non-$n$-convex locus in $C_{n+1}$ (resp. $\mathrm{UConf}_{n+1}(\mathbb{C})$) is a real
algebraic subset (resp. closed/real algebraic submanifold). As counterexamples for $n = 2, 3$ show
(`Papers/arxiv_2403_14529/ConfigurationCounterexamples.lean` and
`Papers/arxiv_2403_14529/ConfigurationVieta.lean`), the locus is instead semialgebraic, locally
closed, and an $(n + 4)$-dimensional $C^\infty$ embedded submanifold in the canonical Vieta
manifold structure. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2403_14529

open Complex Manifold PaperLib Set Topology
open scoped Manifold Polynomial Real

attribute [local instance] Complex.finrank_real_complex_fact

/-! ### Section 3.10D: Nonemptiness, Semialgebraicity, and Dimension $n + 4$ -/

/-- Regular $(n + 1)$-gon vertices `regPoly n k = exp(2π i k / (n + 1))` witnessing nonemptiness of
the non-$n$-convex locus. -/
@[expose] noncomputable def regPoly (n : ℕ) (k : Fin (n + 1)) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k : ℕ) / (n + 1 : ℕ))

theorem regPoly_def (n : ℕ) :
    regPoly n = fun k : Fin (n + 1) ↦
      Complex.exp (2 * Real.pi * Complex.I * (k : ℕ) / (n + 1 : ℕ)) :=
  rfl

@[simp]
theorem regPoly_apply (n : ℕ) (k : Fin (n + 1)) :
    regPoly n k = Complex.exp (2 * Real.pi * Complex.I * (k : ℕ) / (n + 1 : ℕ)) :=
  rfl

theorem regPoly_injective (n : ℕ) : Function.Injective (regPoly n) := by
  intro j k hjk
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hjk
  have h2pi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hC : ((j : ℕ) : ℂ) / ((n + 1 : ℕ) : ℂ) = ((k : ℕ) : ℂ) / ((n + 1 : ℕ) : ℂ) + (m : ℂ) := by
    apply mul_left_cancel₀ h2pi
    calc (2 : ℂ) * Real.pi * Complex.I * (((j : ℕ) : ℂ) / ((n + 1 : ℕ) : ℂ))
        = 2 * Real.pi * Complex.I * (j : ℕ) / (n + 1 : ℕ) := by ring
      _ = 2 * Real.pi * Complex.I * (k : ℕ) / (n + 1 : ℕ) + m * (2 * Real.pi * Complex.I) := hm
      _ = 2 * Real.pi * Complex.I * (((k : ℕ) : ℂ) / ((n + 1 : ℕ) : ℂ) + m) := by ring
  have hC' : ((j : ℕ) : ℂ) = ((k : ℕ) : ℂ) + (m : ℂ) * ((n + 1 : ℕ) : ℂ) := by
    have := congrArg (· * ((n + 1 : ℕ) : ℂ)) hC
    field_simp [hn1] at this; linear_combination this
  have hre := congrArg Complex.re hC'
  simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    Complex.intCast_re, Complex.intCast_im, mul_zero, sub_zero] at hre
  have hZ : (j : ℤ) = (k : ℤ) + m * ((n + 1 : ℕ) : ℤ) := by exact_mod_cast hre
  have hj_lt : (j : ℤ) < (n + 1 : ℤ) := by omega
  have hk_lt : (k : ℤ) < (n + 1 : ℤ) := by omega
  have hm0 : m = 0 := by
    have hZ' : (j : ℤ) - (k : ℤ) = m * ((n + 1 : ℕ) : ℤ) := by omega
    have hlt1 : -((n + 1 : ℕ) : ℤ) < (j : ℤ) - (k : ℤ) := by omega
    have hlt2 : (j : ℤ) - (k : ℤ) < ((n + 1 : ℕ) : ℤ) := by omega
    rw [hZ'] at hlt1 hlt2
    have hpos : (0 : ℤ) < ((n + 1 : ℕ) : ℤ) := by positivity
    have hm_gt : -1 < m := by nlinarith
    have hm_lt : m < 1 := by nlinarith
    omega
  exact Fin.ext (by
    have hj_eq_k : (j : ℤ) = (k : ℤ) := by rw [hZ, hm0, zero_mul, add_zero]
    exact_mod_cast hj_eq_k)

theorem zero_notMem_range_regPoly (n : ℕ) : (0 : ℂ) ∉ Set.range (regPoly n) := by
  rintro ⟨k, hk⟩
  exact Complex.exp_ne_zero _ hk

theorem sum_eval_regPoly {n : ℕ} (P : ℂ[X]) (hP : P.natDegree ≤ n) :
    ∑ k : Fin (n + 1), P.eval (regPoly n k) = (n + 1 : ℂ) * P.eval 0 := by
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (n + 1 : ℕ))
  have hreg_pow : ∀ k : Fin (n + 1), regPoly n k = ω ^ (k : ℕ) := fun k ↦ by
    rw [regPoly_apply, ← Complex.exp_nat_mul]; congr 1; ring
  have hω_pow : ω ^ (n + 1) = 1 := by
    rw [← Complex.exp_nat_mul]
    have harg : ((n + 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (n + 1 : ℕ)) =
        2 * Real.pi * Complex.I := by
      have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      field_simp [hn1]
    rw [harg, Complex.exp_two_pi_mul_I]
  have hpow_sum : ∀ m : ℕ, 1 ≤ m → m ≤ n → ∑ k : Fin (n + 1), (regPoly n k) ^ m = 0 := by
    intro m hm1 hmn
    have hζ_pow : (ω ^ m) ^ (n + 1) = 1 := by
      rw [← pow_mul, mul_comm m, pow_mul, hω_pow, one_pow]
    have hζ_ne : ω ^ m ≠ 1 := by
      rw [← Complex.exp_nat_mul]
      intro h1
      obtain ⟨r, hr⟩ := Complex.exp_eq_one_iff.mp h1
      have h2pi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      have hC : ((m : ℕ) : ℂ) / ((n + 1 : ℕ) : ℂ) = (r : ℂ) := by
        apply mul_left_cancel₀ h2pi
        calc 2 * Real.pi * Complex.I * (((m : ℕ) : ℂ) / ((n + 1 : ℕ) : ℂ))
            = (m : ℕ) * (2 * Real.pi * Complex.I / (n + 1 : ℕ)) := by ring
          _ = r * (2 * Real.pi * Complex.I) := hr
          _ = 2 * Real.pi * Complex.I * r := by ring
      have hre := congrArg Complex.re (by
        have := congrArg (· * ((n + 1 : ℕ) : ℂ)) hC
        field_simp [hn1] at this; exact this)
      simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
        Complex.intCast_re, Complex.intCast_im, mul_zero, sub_zero] at hre
      have hZ : (m : ℤ) = ((n + 1 : ℕ) : ℤ) * r := by exact_mod_cast hre
      have hn1_pos : (0 : ℤ) < ((n + 1 : ℕ) : ℤ) := by positivity
      rcases le_or_gt r 0 with hr0 | hr1
      · nlinarith
      · have hge : ((n + 1 : ℕ) : ℤ) * 1 ≤ ((n + 1 : ℕ) : ℤ) * r := by nlinarith
        omega
    have hsum_eq : ∑ k : Fin (n + 1), (regPoly n k) ^ m =
        ∑ k ∈ Finset.range (n + 1), (ω ^ m) ^ k := by
      rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (ω ^ m) ^ k)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hreg_pow k, ← pow_mul, ← pow_mul, mul_comm (k : ℕ) m]
    rw [hsum_eq]
    exact mul_right_cancel₀ (sub_ne_zero.mpr hζ_ne) (by
      rw [geom_sum_mul, hζ_pow, sub_self, zero_mul])
  have hP_eq : P = ∑ m ∈ Finset.range (n + 1), Polynomial.C (P.coeff m) * Polynomial.X ^ m := by
    conv_lhs => rw [Polynomial.as_sum_range' P (n + 1) (by omega)]
    exact Finset.sum_congr rfl fun m _ ↦ Polynomial.C_mul_X_pow_eq_monomial.symm
  conv_lhs =>
    arg 2; ext k
    rw [hP_eq, Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [Finset.sum_comm]
  have hsplit : ∑ m ∈ Finset.range (n + 1), ∑ k : Fin (n + 1), P.coeff m * (regPoly n k) ^ m =
      (∑ k : Fin (n + 1), P.coeff 0 * (regPoly n k) ^ 0) +
        ∑ m ∈ Finset.Ico 1 (n + 1), ∑ k : Fin (n + 1), P.coeff m * (regPoly n k) ^ m := by
    rw [← Nat.Ico_zero_eq_range]
    exact Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n + 1)
      (fun m ↦ ∑ k : Fin (n + 1), P.coeff m * (regPoly n k) ^ m)
  rw [hsplit]
  have hrest0 : ∑ m ∈ Finset.Ico 1 (n + 1), ∑ k : Fin (n + 1), P.coeff m * (regPoly n k) ^ m = 0 :=
    Finset.sum_eq_zero fun m hm ↦ by
      rw [← Finset.mul_sum, hpow_sum m (Finset.mem_Ico.mp hm).1 (by
        have := (Finset.mem_Ico.mp hm).2; omega), mul_zero]
  rw [hrest0, add_zero]
  simp only [pow_zero, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Polynomial.coeff_zero_eq_eval_zero]
  push_cast; ring

theorem zero_mem_polyHullDeg₁_regPoly (n : ℕ) :
    (0 : ℂ) ∈ polyHullDeg₁ (n : ℕ∞) (Set.range (regPoly n)) := by
  rw [mem_polyHullDeg₁_iff]
  intro P hP c hc
  have hPn : P.natDegree ≤ n := Nat.cast_le.mp hP
  have hsum := sum_eval_regPoly P hPn
  have hnorm_sum : (n + 1 : ℝ) * ‖P.eval 0‖ = ‖∑ k : Fin (n + 1), P.eval (regPoly n k)‖ := by
    rw [hsum, norm_mul]
    have hnn : (0 : ℝ) ≤ (n + 1 : ℝ) := by positivity
    rw [show (n + 1 : ℂ) = ((n + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg hnn]
  have hle : ‖∑ k : Fin (n + 1), P.eval (regPoly n k)‖ ≤ (n + 1 : ℝ) * c := by
    calc ‖∑ k : Fin (n + 1), P.eval (regPoly n k)‖
        ≤ ∑ k : Fin (n + 1), ‖P.eval (regPoly n k)‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin (n + 1), c := Finset.sum_le_sum fun k _ ↦ hc _ ⟨k, rfl⟩
      _ = (n + 1 : ℝ) * c := by simp
  nlinarith [show (0 : ℝ) < (n + 1 : ℝ) by positivity]

/-- For every $n$, `nonConvexOrderedSet n` is nonempty (witnessed by the regular $(n + 1)$-gon
`regPoly n`). -/
theorem nonempty_nonConvexOrderedSet (n : ℕ) : (nonConvexOrderedSet n).Nonempty :=
  ⟨regPoly n, regPoly_injective n,
    fun h ↦ zero_notMem_range_regPoly n (h (zero_mem_polyHullDeg₁_regPoly n))⟩

/-- Realification equivalence $\mathbb{C}^m \simeq_L \mathbb{R}^{2m}$ splitting real and
imaginary parts into the first and second $m$-tuples. -/
@[expose] noncomputable def complexToRealEquiv (m : ℕ) : (Fin m → ℂ) ≃L[ℝ] (Fin (2 * m) → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun Z i ↦ if h : (i : ℕ) < m then (Z ⟨i, h⟩).re else (Z ⟨i - m, by omega⟩).im
      invFun := fun x k ↦ ⟨x ⟨k.1, by omega⟩, x ⟨m + k.1, by omega⟩⟩
      map_add' := fun Z₁ Z₂ ↦ funext fun i ↦ by
        by_cases h : (i : ℕ) < m <;> simp [h]
      map_smul' := fun c Z ↦ funext fun i ↦ by
        by_cases h : (i : ℕ) < m <;> simp [h, Complex.real_smul]
      left_inv := fun Z ↦ funext fun k ↦ Complex.ext
        (by dsimp; simp [k.isLt])
        (by
          dsimp
          have hnot : ¬ m + k.1 < m := by omega
          simp [hnot])
      right_inv := fun x ↦ funext fun i ↦ by
        by_cases hi : (i : ℕ) < m
        · simp [hi]
        · have hsub : m + ((i : ℕ) - m) = (i : ℕ) := by omega
          dsimp only
          rw [dite_eq_right_of_eq_false (eq_false hi)]
          congr 1; exact Fin.ext hsub }

@[simp]
theorem complexToRealEquiv_apply (m : ℕ) (Z : Fin m → ℂ) (i : Fin (2 * m)) :
    complexToRealEquiv m Z i =
      if h : (i : ℕ) < m then (Z ⟨i, h⟩).re else (Z ⟨i - m, by omega⟩).im :=
  rfl

@[simp]
theorem complexToRealEquiv_symm_apply (m : ℕ) (x : Fin (2 * m) → ℝ) (k : Fin m) :
    (complexToRealEquiv m).symm x k = ⟨x ⟨k.1, by omega⟩, x ⟨m + k.1, by omega⟩⟩ :=
  rfl

/-- The ordered non-$n$-convex locus in real coordinates $\mathbb{R}^{2(n+1)}$. -/
@[expose] noncomputable def nonConvexOrderedRealSet (n : ℕ) : Set (Fin (2 * (n + 1)) → ℝ) :=
  complexToRealEquiv (n + 1) '' nonConvexOrderedSet n

theorem nonConvexOrderedRealSet_def (n : ℕ) :
    nonConvexOrderedRealSet n = complexToRealEquiv (n + 1) '' nonConvexOrderedSet n :=
  rfl

@[simp]
theorem mem_nonConvexOrderedRealSet_iff {n : ℕ} {x : Fin (2 * (n + 1)) → ℝ} :
    x ∈ nonConvexOrderedRealSet n ↔
      (complexToRealEquiv (n + 1)).symm x ∈ nonConvexOrderedSet n := by
  rw [nonConvexOrderedRealSet_def,
    (complexToRealEquiv (n + 1)).image_eq_preimage_symm (nonConvexOrderedSet n)]
  rfl

section Semialgebraic

private noncomputable def cMul {V : Type*} (a b : MvPolynomial V ℝ × MvPolynomial V ℝ) :
    MvPolynomial V ℝ × MvPolynomial V ℝ :=
  (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

private noncomputable def evalPair {V : Type*} (y : V → ℝ)
    (p : MvPolynomial V ℝ × MvPolynomial V ℝ) : ℂ :=
  ⟨MvPolynomial.eval y p.1, MvPolynomial.eval y p.2⟩

private lemma evalPair_cMul {V : Type*} (y : V → ℝ)
    (a b : MvPolynomial V ℝ × MvPolynomial V ℝ) :
    evalPair y (cMul a b) = evalPair y a * evalPair y b := by
  apply Complex.ext <;> simp [evalPair, cMul]

private lemma evalPair_listFold {V ι : Type*} (y : V → ℝ)
    (f : ι → MvPolynomial V ℝ × MvPolynomial V ℝ) (l : List ι) :
    evalPair y (l.foldr (fun i acc ↦ cMul (f i) acc) (1, 0)) =
      (l.map fun i ↦ evalPair y (f i)).prod := by
  induction l with
  | nil => apply Complex.ext <;> simp [evalPair]
  | cons a t ih =>
    simp only [List.foldr_cons, List.map_cons, List.prod_cons]
    rw [evalPair_cMul, ih]

end Semialgebraic

/-- **Semialgebraicity of $S_{\mathrm{ord}}$ (`main.tex:496–497`, repaired)**: in
$\mathbb{R}^{2(n+1)}$, `nonConvexOrderedRealSet n` is a semialgebraic subset. -/
theorem isSemialgebraic_nonConvexOrderedRealSet (n : ℕ) :
    TauCeti.IsSemialgebraic (nonConvexOrderedRealSet n) := by
  let V := Option (Option (Fin (2 * (n + 1))))
  let zPoly : Fin (n + 1) → MvPolynomial V ℝ × MvPolynomial V ℝ := fun k ↦
    (MvPolynomial.X (some (some ⟨k.1, by omega⟩)),
      MvPolynomial.X (some (some ⟨(n + 1) + k.1, by omega⟩)))
  let wPoly : MvPolynomial V ℝ × MvPolynomial V ℝ :=
    (MvPolynomial.X (some none), MvPolynomial.X none)
  let cSub (a b : MvPolynomial V ℝ × MvPolynomial V ℝ) := (a.1 - b.1, a.2 - b.2)
  let cConj (a : MvPolynomial V ℝ × MvPolynomial V ℝ) := (a.1, -a.2)
  let nodalList (k : Fin (n + 1)) : List (Fin (n + 1)) :=
    (List.finRange (n + 1)).filter (· ≠ k)
  let dPoly (k : Fin (n + 1)) : MvPolynomial V ℝ × MvPolynomial V ℝ :=
    cMul (cSub (zPoly k) wPoly)
      ((nodalList k).foldr (fun j acc ↦ cMul (cSub (zPoly k) (zPoly j)) acc) (1, 0))
  let rayPoly (k : Fin (n + 1)) : MvPolynomial V ℝ × MvPolynomial V ℝ :=
    cMul (dPoly k) (cConj (dPoly 0))
  let normSqPoly (a : MvPolynomial V ℝ × MvPolynomial V ℝ) : MvPolynomial V ℝ :=
    a.1 ^ 2 + a.2 ^ 2
  let S_lift : Set (V → ℝ) :=
    (⋂ i : Fin (n + 1), ⋂ j : Fin (n + 1),
      if i = j then Set.univ
      else {y : V → ℝ | MvPolynomial.eval y (normSqPoly (cSub (zPoly i) (zPoly j))) ≠ 0}) ∩
    ((⋂ i : Fin (n + 1),
      {y : V → ℝ | MvPolynomial.eval y (normSqPoly (cSub (zPoly i) wPoly)) ≠ 0}) ∩
    (⋂ k : Fin (n + 1),
      {y : V → ℝ | MvPolynomial.eval y (rayPoly k).2 = 0} ∩
      {y : V → ℝ | 0 < MvPolynomial.eval y (rayPoly k).1}))
  have hS_semi : TauCeti.IsSemialgebraic S_lift := by
    refine (TauCeti.IsSemialgebraic.iInter fun i ↦ TauCeti.IsSemialgebraic.iInter fun j ↦ ?_).inter
      ((TauCeti.IsSemialgebraic.iInter fun i ↦ TauCeti.isSemialgebraic_eval_ne_zero _).inter
        (TauCeti.IsSemialgebraic.iInter fun k ↦
          (TauCeti.isSemialgebraic_eval_eq_zero _).inter (TauCeti.isSemialgebraic_eval_pos _)))
    by_cases hij : i = j
    · simp only [hij, ite_true]; exact TauCeti.isSemialgebraic_univ
    · simp only [hij, ite_false]; exact TauCeti.isSemialgebraic_eval_ne_zero _
  have heval_d : ∀ (y : V → ℝ) (k : Fin (n + 1)),
      evalPair y (dPoly k) =
        nodalProd ((complexToRealEquiv (n + 1)).symm (fun i ↦ y (some (some i))))
          ⟨y (some none), y none⟩ k := fun y k ↦ by
    let Z := (complexToRealEquiv (n + 1)).symm (fun i ↦ y (some (some i)))
    let w : ℂ := ⟨y (some none), y none⟩
    have hz_eq : ∀ j : Fin (n + 1), evalPair y (zPoly j) = Z j := fun j ↦
      Complex.ext (by simp [evalPair, zPoly, Z]) (by simp [evalPair, zPoly, Z])
    have hw_eq : evalPair y wPoly = w := Complex.ext (by simp [evalPair, wPoly, w])
      (by simp [evalPair, wPoly, w])
    have hsub : ∀ a b, evalPair y (cSub a b) = evalPair y a - evalPair y b := fun a b ↦
      Complex.ext (by simp [evalPair, cSub]) (by simp [evalPair, cSub])
    have hlist_nodup : (nodalList k).Nodup := (List.nodup_finRange (n + 1)).filter _
    have hlist_toFinset : (nodalList k).toFinset = Finset.univ.erase k := by
      ext j; simp [nodalList]
    have hprod_eq : ((nodalList k).map fun j ↦ Z k - Z j).prod =
        ∏ j ∈ Finset.univ.erase k, (Z k - Z j) := by
      rw [← hlist_toFinset, List.prod_toFinset _ hlist_nodup]
    simp only [dPoly, evalPair_cMul, evalPair_listFold, hsub, hz_eq, hw_eq, nodalProd_apply]
    congr 1
  have heval_ray : ∀ (y : V → ℝ) (k : Fin (n + 1)),
      evalPair y (rayPoly k) =
        nodalProd ((complexToRealEquiv (n + 1)).symm (fun i ↦ y (some (some i))))
          ⟨y (some none), y none⟩ k *
        star (nodalProd ((complexToRealEquiv (n + 1)).symm (fun i ↦ y (some (some i))))
          ⟨y (some none), y none⟩ 0) := fun y k ↦ by
    have hconj : ∀ a, evalPair y (cConj a) = star (evalPair y a) := fun a ↦
      Complex.ext (by simp [evalPair, cConj]) (by simp [evalPair, cConj])
    simp only [rayPoly, evalPair_cMul, hconj, heval_d]
  have him_eq : (fun x : Option (Fin (2 * (n + 1))) → ℝ ↦ x ∘ some) ''
      ((fun y : V → ℝ ↦ y ∘ some) '' S_lift) = nonConvexOrderedRealSet n := by
    rw [Set.image_image]
    ext x
    simp only [Set.mem_image, mem_nonConvexOrderedRealSet_iff, mem_nonConvexOrderedSet_iff]
    constructor
    · rintro ⟨y, hy, rfl⟩
      let x' : Fin (2 * (n + 1)) → ℝ := (y ∘ some) ∘ some
      let Z : Fin (n + 1) → ℂ := (complexToRealEquiv (n + 1)).symm x'
      let w : ℂ := ⟨y (some none), y none⟩
      have hy1 : ∀ i j : Fin (n + 1), y ∈
          if i = j then Set.univ
          else {y : V → ℝ | MvPolynomial.eval y (normSqPoly (cSub (zPoly i) (zPoly j))) ≠ 0} :=
        fun i j ↦ (Set.mem_iInter.mp ((Set.mem_iInter.mp hy.1) i)) j
      have hy2 : ∀ i : Fin (n + 1),
          MvPolynomial.eval y (normSqPoly (cSub (zPoly i) wPoly)) ≠ 0 :=
        fun i ↦ Set.mem_iInter.mp hy.2.1 i
      have hy3 : ∀ k : Fin (n + 1),
          MvPolynomial.eval y (rayPoly k).2 = 0 ∧ 0 < MvPolynomial.eval y (rayPoly k).1 :=
        fun k ↦ Set.mem_iInter.mp hy.2.2 k
      have hZ_inj : Function.Injective Z := fun i j hij ↦ by
        by_contra hne
        have hy_ij := hy1 i j
        simp only [hne, ite_false, Set.mem_ofPred_eq] at hy_ij
        apply hy_ij
        have h1 : evalPair y (cSub (zPoly i) (zPoly j)) = Z i - Z j :=
          Complex.ext (by simp [evalPair, cSub, zPoly, Z, x'])
            (by simp [evalPair, cSub, zPoly, Z, x'])
        have hnsq : MvPolynomial.eval y (normSqPoly (cSub (zPoly i) (zPoly j))) =
            Complex.normSq (Z i - Z j) := by
          have hre : MvPolynomial.eval y (cSub (zPoly i) (zPoly j)).1 = (Z i - Z j).re :=
            congrArg Complex.re h1
          have him : MvPolynomial.eval y (cSub (zPoly i) (zPoly j)).2 = (Z i - Z j).im :=
            congrArg Complex.im h1
          dsimp only [normSqPoly]
          rw [MvPolynomial.eval_add, MvPolynomial.eval_pow, MvPolynomial.eval_pow,
            hre, him, Complex.normSq_apply]; ring
        rw [hnsq, hij, sub_self, Complex.normSq_zero]
      have hw_not : w ∉ Set.range Z := by
        rintro ⟨i, hi⟩
        apply hy2 i
        have h1 : evalPair y (cSub (zPoly i) wPoly) = Z i - w :=
          Complex.ext (by simp [evalPair, cSub, zPoly, wPoly, Z, x', w])
            (by simp [evalPair, cSub, zPoly, wPoly, Z, x', w])
        have hnsq : MvPolynomial.eval y (normSqPoly (cSub (zPoly i) wPoly)) =
            Complex.normSq (Z i - w) := by
          have hre : MvPolynomial.eval y (cSub (zPoly i) wPoly).1 = (Z i - w).re :=
            congrArg Complex.re h1
          have him : MvPolynomial.eval y (cSub (zPoly i) wPoly).2 = (Z i - w).im :=
            congrArg Complex.im h1
          dsimp only [normSqPoly]
          rw [MvPolynomial.eval_add, MvPolynomial.eval_pow, MvPolynomial.eval_pow,
            hre, him, Complex.normSq_apply]; ring
        rw [hnsq, hi, sub_self, Complex.normSq_zero]
      refine ⟨hZ_inj, fun hconv ↦ hw_not (hconv ?_)⟩
      change w ∈ polyHullDeg₁ (n : ℕ∞) (Set.range Z)
      rw [mem_polyHullDeg₁_range_iff_sameRay hZ_inj hw_not]
      have hray0 : ∀ k : Fin (n + 1),
          SameRay ℝ (nodalProd Z w k) (nodalProd Z w 0) := fun k ↦ by
        rw [sameRay_iff_div_pos_real (nodalProd_ne_zero hZ_inj hw_not k)
          (nodalProd_ne_zero hZ_inj hw_not 0)]
        have hD0_pos : 0 < Complex.normSq (nodalProd Z w 0) :=
          Complex.normSq_pos.mpr (nodalProd_ne_zero hZ_inj hw_not 0)
        have hdiv : nodalProd Z w k / nodalProd Z w 0 =
            (nodalProd Z w k * star (nodalProd Z w 0)) /
              (Complex.normSq (nodalProd Z w 0) : ℂ) := by
          have hnsq : nodalProd Z w 0 * star (nodalProd Z w 0) =
              (Complex.normSq (nodalProd Z w 0) : ℂ) := by
            rw [Complex.star_def, Complex.mul_conj]
          have hne0 := nodalProd_ne_zero hZ_inj hw_not 0
          rw [← hnsq, mul_div_mul_right _ _ (star_ne_zero.mpr hne0)]
        have hre_k : 0 < (evalPair y (rayPoly k)).re := (hy3 k).2
        have him_k : (evalPair y (rayPoly k)).im = 0 := (hy3 k).1
        rw [heval_ray] at hre_k him_k
        rw [hdiv, Complex.div_ofReal_im, Complex.div_ofReal_re]
        exact ⟨div_eq_zero_iff.mpr (Or.inl him_k), div_pos hre_k hD0_pos⟩
      exact fun i j ↦ (hray0 i).trans (hray0 j).symm fun h ↦
        absurd h (nodalProd_ne_zero hZ_inj hw_not 0)
    · rintro ⟨hZ_inj, hnconv⟩
      let Z := (complexToRealEquiv (n + 1)).symm x
      obtain ⟨w, hw_hull, hw_not⟩ := Set.not_subset.mp hnconv
      let y : V → ℝ := fun v ↦ match v with
        | none => w.im
        | some none => w.re
        | some (some i) => x i
      refine ⟨y, ?_, rfl⟩
      refine ⟨Set.mem_iInter.mpr fun i ↦ Set.mem_iInter.mpr fun j ↦ ?_,
        Set.mem_iInter.mpr fun i ↦ ?_, Set.mem_iInter.mpr fun k ↦ ?_⟩
      · by_cases hij : i = j
        · simp [hij]
        · simp only [hij, ite_false, Set.mem_ofPred_eq]
          have h1 : evalPair y (cSub (zPoly i) (zPoly j)) = Z i - Z j :=
            Complex.ext (by simp [evalPair, cSub, zPoly, Z, y])
              (by simp [evalPair, cSub, zPoly, Z, y])
          have hnsq : MvPolynomial.eval y (normSqPoly (cSub (zPoly i) (zPoly j))) =
              Complex.normSq (Z i - Z j) := by
            have hre : MvPolynomial.eval y (cSub (zPoly i) (zPoly j)).1 = (Z i - Z j).re :=
              congrArg Complex.re h1
            have him : MvPolynomial.eval y (cSub (zPoly i) (zPoly j)).2 = (Z i - Z j).im :=
              congrArg Complex.im h1
            dsimp only [normSqPoly]
            rw [MvPolynomial.eval_add, MvPolynomial.eval_pow, MvPolynomial.eval_pow,
              hre, him, Complex.normSq_apply]; ring
          rw [hnsq]
          exact (Complex.normSq_pos.mpr (sub_ne_zero.mpr (hZ_inj.ne hij))).ne'
      · simp only [Set.mem_ofPred_eq]
        have h1 : evalPair y (cSub (zPoly i) wPoly) = Z i - w :=
          Complex.ext (by simp [evalPair, cSub, zPoly, wPoly, Z, y])
            (by simp [evalPair, cSub, zPoly, wPoly, Z, y])
        have hnsq : MvPolynomial.eval y (normSqPoly (cSub (zPoly i) wPoly)) =
            Complex.normSq (Z i - w) := by
          have hre : MvPolynomial.eval y (cSub (zPoly i) wPoly).1 = (Z i - w).re :=
            congrArg Complex.re h1
          have him : MvPolynomial.eval y (cSub (zPoly i) wPoly).2 = (Z i - w).im :=
            congrArg Complex.im h1
          dsimp only [normSqPoly]
          rw [MvPolynomial.eval_add, MvPolynomial.eval_pow, MvPolynomial.eval_pow,
            hre, him, Complex.normSq_apply]; ring
        rw [hnsq]
        exact (Complex.normSq_pos.mpr (sub_ne_zero.mpr fun h ↦ hw_not ⟨i, h⟩)).ne'
      · have hray := (mem_polyHullDeg₁_range_iff_sameRay hZ_inj hw_not).mp hw_hull k 0
        have hpos := (sameRay_iff_div_pos_real (nodalProd_ne_zero hZ_inj hw_not k)
          (nodalProd_ne_zero hZ_inj hw_not 0)).mp hray
        have hD0_pos : 0 < Complex.normSq (nodalProd Z w 0) :=
          Complex.normSq_pos.mpr (nodalProd_ne_zero hZ_inj hw_not 0)
        have hmul : nodalProd Z w k * star (nodalProd Z w 0) =
            (nodalProd Z w k / nodalProd Z w 0) * (Complex.normSq (nodalProd Z w 0) : ℂ) := by
          have hnsq : nodalProd Z w 0 * star (nodalProd Z w 0) =
              (Complex.normSq (nodalProd Z w 0) : ℂ) := by
            rw [Complex.star_def, Complex.mul_conj]
          have hne0 : nodalProd Z w 0 ≠ 0 := nodalProd_ne_zero hZ_inj hw_not 0
          rw [← hnsq]
          calc nodalProd Z w k * star (nodalProd Z w 0)
              = (nodalProd Z w k / nodalProd Z w 0 * nodalProd Z w 0) *
                  star (nodalProd Z w 0) := by rw [div_mul_cancel₀ _ hne0]
            _ = (nodalProd Z w k / nodalProd Z w 0) *
                  (nodalProd Z w 0 * star (nodalProd Z w 0)) := by ring
        have heval' : evalPair y (rayPoly k) = nodalProd Z w k * star (nodalProd Z w 0) :=
          heval_ray y k
        have him0 : MvPolynomial.eval y (rayPoly k).2 = 0 := by
          change (evalPair y (rayPoly k)).im = 0
          rw [heval', hmul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hpos.1, mul_zero,
            zero_mul, add_zero]
        have hre_pos : 0 < MvPolynomial.eval y (rayPoly k).1 := by
          change 0 < (evalPair y (rayPoly k)).re
          rw [heval', hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
            sub_zero]
          exact mul_pos hpos.2 hD0_pos
        exact ⟨him0, hre_pos⟩
  rw [← him_eq]
  exact (TauCeti.IsSemialgebraic.image_comp_some hS_semi).image_comp_some

/-- **Semialgebraic dimension of $S_{\mathrm{ord}}$ (`main.tex:496–497`, repaired)**: for every
$n > 1$, `TauCeti.semialgebraicDim (nonConvexOrderedRealSet n) = (n + 4 : ℕ)`. -/
theorem semialgebraicDim_nonConvexOrderedRealSet {n : ℕ} (hn : 1 < n) :
    TauCeti.semialgebraicDim (nonConvexOrderedRealSet n) = (n + 4 : ℕ) := by
  let A := complexToRealEquiv (n + 1)
  have hS_real : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Fin (2 * (n + 1)) → ℝ) ⊤ (n + 4)
      (nonConvexOrderedRealSet n) := by
    have hfin_E : Module.finrank ℝ (Fin (2 * (n + 1)) → ℝ) = 2 * (n + 1) := by simp
    have hfin_C : Module.finrank ℝ (Fin (n + 1) → ℂ) = 2 * (n + 1) := by
      rw [Module.finrank_pi_fintype]; simp [Complex.finrank_real_complex, mul_comm]
    have hd_le : n + 4 ≤ Module.finrank ℝ (Fin (2 * (n + 1)) → ℝ) := by omega
    refine (Manifold.isEmbeddedSubmanifold_def _ _ _ _).mpr ⟨hd_le, fun y hy ↦ ?_⟩
    have hy' : A.symm y ∈ nonConvexOrderedSet n :=
      mem_nonConvexOrderedRealSet_iff.mp hy
    obtain ⟨e, hsrc, hslice, he_cd, he_symm_cd⟩ :=
      ((Manifold.isEmbeddedSubmanifold_def _ _ _ _).mp
        (isEmbeddedSubmanifold_nonConvexOrderedSet hn)).2 _ hy'
    let D := Fin (Module.finrank ℝ (Fin (2 * (n + 1)) → ℝ) - (n + 4)) → ℝ
    let D' := Fin (Module.finrank ℝ (Fin (n + 1) → ℂ) - (n + 4)) → ℝ
    have hD_eq : Module.finrank ℝ (Fin (n + 1) → ℂ) - (n + 4) =
        Module.finrank ℝ (Fin (2 * (n + 1)) → ℝ) - (n + 4) := by rw [hfin_C, hfin_E]
    let ΦD : D' ≃L[ℝ] D :=
      (LinearEquiv.ofFinrankEq D' D (by
        dsimp only [D', D]
        rw [Module.finrank_fin_fun, Module.finrank_fin_fun, hD_eq])).toContinuousLinearEquiv
    let L : ((Fin (n + 4) → ℝ) × D') ≃L[ℝ] ((Fin (n + 4) → ℝ) × D) :=
      (ContinuousLinearEquiv.refl ℝ _).prodCongr ΦD
    let e' := (A.symm.toHomeomorph.transOpenPartialHomeomorph e).transHomeomorph L.toHomeomorph
    refine ⟨e', ?_, ?_, ?_, ?_⟩
    · simpa [e', OpenPartialHomeomorph.transHomeomorph_source] using hsrc
    · refine TauCeti.isSliceChart_iff.2 fun z hz ↦ ?_
      rw [OpenPartialHomeomorph.transHomeomorph_source,
        Homeomorph.transOpenPartialHomeomorph_source] at hz
      have hz' : A.symm z ∈ e.source := hz
      have hmem : z ∈ nonConvexOrderedRealSet n ↔ A.symm z ∈ nonConvexOrderedSet n :=
        mem_nonConvexOrderedRealSet_iff
      rw [hmem, hslice.mem_iff hz']
      simp [e', L, map_eq_zero_iff ΦD ΦD.injective]
    · rw [contMDiffOn_iff_contDiffOn] at he_cd ⊢
      have hfun : (⇑e' : (Fin (2 * (n + 1)) → ℝ) → (Fin (n + 4) → ℝ) × D) =
          L ∘ e ∘ A.symm := rfl
      rw [hfun]
      refine L.contDiff.contDiffOn.comp (he_cd.comp A.symm.contDiff.contDiffOn fun z hz ↦ ?_)
        fun _ _ ↦ Set.mem_univ _
      simpa [e', OpenPartialHomeomorph.transHomeomorph_source] using hz
    · rw [contMDiffOn_iff_contDiffOn] at he_symm_cd ⊢
      have hfun : (⇑e'.symm : (Fin (n + 4) → ℝ) × D → Fin (2 * (n + 1)) → ℝ) =
          A ∘ e.symm ∘ L.symm := rfl
      rw [hfun]
      refine A.contDiff.contDiffOn.comp (he_symm_cd.comp L.symm.contDiff.contDiffOn fun w hw ↦ ?_)
        fun _ _ ↦ Set.mem_univ _
      simpa [e', OpenPartialHomeomorph.transHomeomorph_target] using hw
  obtain ⟨C, _⟩ := hS_real.exists_inducedManifold
  let _ := C
  have hne : (nonConvexOrderedRealSet n).Nonempty := (nonempty_nonConvexOrderedSet n).image A
  rw [TauCeti.semialgebraicDim_eq_finrank_of_chartedSpace (Fin (n + 4) → ℝ) hne,
    Module.finrank_fin_fun]

/-- The unordered non-$n$-convex locus in `↥(Sym.configSet ℂ (n + 1))`. -/
@[expose] def nonConvexConfigSet (n : ℕ) : Set ↥(Sym.configSet ℂ (n + 1)) :=
  {c : ↥(Sym.configSet ℂ (n + 1)) |
    ¬ IsPolynomiallyConvexDeg₁ (n : ℕ∞) {z : ℂ | z ∈ (c : Sym ℂ (n + 1))}}

theorem nonConvexConfigSet_def (n : ℕ) :
    nonConvexConfigSet n = {c : ↥(Sym.configSet ℂ (n + 1)) |
      ¬ IsPolynomiallyConvexDeg₁ (n : ℕ∞) {z : ℂ | z ∈ (c : Sym ℂ (n + 1))}} :=
  rfl

@[simp]
theorem mem_nonConvexConfigSet_iff {n : ℕ} {c : ↥(Sym.configSet ℂ (n + 1))} :
    c ∈ nonConvexConfigSet n ↔
      ¬ IsPolynomiallyConvexDeg₁ (n : ℕ∞) {z : ℂ | z ∈ (c : Sym ℂ (n + 1))} :=
  Iff.rfl

theorem mem_nonConvexConfigSet_iff_configOfFn {n : ℕ} (p : ↥(Sym.orderedConfigSet ℂ (n + 1))) :
    Sym.configOfFn p ∈ nonConvexConfigSet n ↔ p.1 ∈ nonConvexOrderedSet n := by
  have hsupp : {z : ℂ | z ∈ (Sym.configOfFn p : Sym ℂ (n + 1))} = Set.range p.1 := by
    ext z
    rw [Sym.coe_configOfFn, Set.mem_ofPred_eq, Sym.mem_ofFn, Set.mem_range]
  simp only [mem_nonConvexConfigSet_iff, mem_nonConvexOrderedSet_iff,
    Sym.mem_orderedConfigSet.mp p.2, true_and, hsupp]

theorem nonempty_nonConvexConfigSet (n : ℕ) : (nonConvexConfigSet n).Nonempty := by
  let p : ↥(Sym.orderedConfigSet ℂ (n + 1)) :=
    ⟨regPoly n, Sym.mem_orderedConfigSet.mpr (regPoly_injective n)⟩
  exact ⟨Sym.configOfFn p, (mem_nonConvexConfigSet_iff_configOfFn p).mpr
    ⟨regPoly_injective n,
      fun h ↦ zero_notMem_range_regPoly n (h (zero_mem_polyHullDeg₁_regPoly n))⟩⟩

/-! ### Section 3.10E: Vieta Algebraic Manifold and Quotient Local Diffeomorphism -/

/-- The Vieta polynomial coefficient map $\mathbb{C}^{n+1} \to \mathbb{C}^{n+1}$ sending
$(Z_0, \dots, Z_n)$ to the non-leading coefficients of $\prod_{j=0}^n (X - Z_j)$
(`main.tex:494–495`). -/
@[expose] noncomputable def vietaMap (n : ℕ) (Z : Fin (n + 1) → ℂ) : Fin (n + 1) → ℂ :=
  symHomeomorphFin n (Sym.ofFn Z)

theorem vietaMap_def (n : ℕ) (Z : Fin (n + 1) → ℂ) :
    vietaMap n Z = symHomeomorphFin n (Sym.ofFn Z) :=
  rfl

@[simp, grind =]
theorem vietaMap_apply (n : ℕ) (Z : Fin (n + 1) → ℂ) (k : Fin (n + 1)) :
    vietaMap n Z k = (∏ j : Fin (n + 1), (Polynomial.X - Polynomial.C (Z j))).coeff k := by
  rw [vietaMap_def, symHomeomorphFin_apply, symPolyCoeff_apply, symToPoly_ofFn]

theorem vietaMap_eq_symHomeomorphFin_configOfFn {n : ℕ}
    (p : ↥(Sym.orderedConfigSet ℂ (n + 1))) :
    vietaMap n p.1 = symHomeomorphFin n (Sym.configOfFn p : Sym ℂ (n + 1)) := by
  rw [Sym.coe_configOfFn]; rfl

private lemma contDiff_prod_X_sub_C_coeff (n : ℕ) (S : Finset (Fin (n + 1))) :
    ∀ m : ℕ, ContDiff ℂ ⊤ (fun Z : Fin (n + 1) → ℂ ↦
      (∏ i ∈ S, (Polynomial.X - Polynomial.C (Z i))).coeff m) := by
  classical
  refine Finset.induction_on S ?_ ?_
  · intro m; simp only [Finset.prod_empty]; exact contDiff_const
  · intro a S ha ih m
    have hstep : (fun Z : Fin (n + 1) → ℂ ↦
        (∏ i ∈ insert a S, (Polynomial.X - Polynomial.C (Z i))).coeff m) =
        fun Z ↦ ((Polynomial.X - Polynomial.C (Z a)) *
          ∏ i ∈ S, (Polynomial.X - Polynomial.C (Z i))).coeff m := by
      funext Z; rw [Finset.prod_insert ha]
    rw [hstep]
    cases m with
    | zero =>
      have h0 : (fun Z : Fin (n + 1) → ℂ ↦
          ((Polynomial.X - Polynomial.C (Z a)) *
            ∏ i ∈ S, (Polynomial.X - Polynomial.C (Z i))).coeff 0) =
          fun Z ↦ -(Z a * (∏ i ∈ S, (Polynomial.X - Polynomial.C (Z i))).coeff 0) := by
        funext Z
        rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero, zero_sub,
          Polynomial.coeff_C_mul]
      rw [h0]
      exact ((ContinuousLinearMap.proj (R := ℂ) a).contDiff.mul (ih 0)).neg
    | succ m =>
      have hs : (fun Z : Fin (n + 1) → ℂ ↦
          ((Polynomial.X - Polynomial.C (Z a)) *
            ∏ i ∈ S, (Polynomial.X - Polynomial.C (Z i))).coeff (m + 1)) =
          fun Z ↦ (∏ i ∈ S, (Polynomial.X - Polynomial.C (Z i))).coeff m -
            Z a * (∏ i ∈ S, (Polynomial.X - Polynomial.C (Z i))).coeff (m + 1) := by
        funext Z
        rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
      rw [hs]
      exact (ih m).sub ((ContinuousLinearMap.proj (R := ℂ) a).contDiff.mul (ih (m + 1)))

theorem contDiff_vietaMap (n : ℕ) : ContDiff ℂ ⊤ (vietaMap n) := by
  rw [contDiff_pi]
  intro k
  have heq : (fun Z : Fin (n + 1) → ℂ ↦ vietaMap n Z k) =
      fun Z ↦ (∏ j : Fin (n + 1), (Polynomial.X - Polynomial.C (Z j))).coeff k :=
    funext fun Z ↦ vietaMap_apply n Z k
  rw [heq]
  exact contDiff_prod_X_sub_C_coeff n Finset.univ k

theorem contDiff_real_vietaMap (n : ℕ) : ContDiff ℝ ⊤ (vietaMap n) :=
  (contDiff_vietaMap n).restrict_scalars ℝ

private lemma prod_X_sub_C_eq_X_pow_add {n : ℕ} (f : Fin (n + 1) → ℂ) :
    (∏ j : Fin (n + 1), (Polynomial.X - Polynomial.C (f j))) =
      Polynomial.X ^ (n + 1) +
        ∑ k : Fin (n + 1), Polynomial.C (vietaMap n f k) * Polynomial.X ^ (k : ℕ) := by
  let P : ℂ[X] := symToPoly (Sym.ofFn f)
  have hP_eq : P = ∏ j : Fin (n + 1), (Polynomial.X - Polynomial.C (f j)) := symToPoly_ofFn f
  rw [← hP_eq]
  ext m
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow]
  have hsum_coeff : (∑ k : Fin (n + 1),
      Polynomial.C (vietaMap n f k) * Polynomial.X ^ (k : ℕ)).coeff m =
      if h : m < n + 1 then P.coeff m else 0 := by
    change (Polynomial.lcoeff ℂ m) _ = _
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, vietaMap_apply, ← hP_eq]
    split_ifs with hm
    · rw [Finset.sum_eq_single ⟨m, hm⟩]
      · simp
      · intro k _ hkm
        simp [show m ≠ (k : ℕ) from fun h ↦ hkm (Fin.ext h.symm)]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · exact Finset.sum_eq_zero fun k _ ↦ by simp [show m ≠ (k : ℕ) by omega]
  rw [hsum_coeff]
  rcases lt_trichotomy m (n + 1) with hm | rfl | hm
  · simp [hm, hm.ne]
  · have hlead := (symToPoly_monic (Sym.ofFn f)).leadingCoeff
    rw [Polynomial.leadingCoeff, symToPoly_natDegree] at hlead
    change P.coeff (n + 1) = 1 at hlead
    simp [hlead]
  · have hzero := Polynomial.coeff_eq_zero_of_natDegree_lt
      (by rw [symToPoly_natDegree]; exact hm : P.natDegree < m)
    change P.coeff m = 0 at hzero
    simp [hzero, hm.ne', show ¬ m < n + 1 by omega]

/-- At every collision-free tuple `Z ∈ Sym.orderedConfigSet ℂ (n + 1)`, the complex differential
`fderiv ℂ (vietaMap n) Z` is a continuous linear equivalence (`main.tex:494–495`). -/
theorem isInvertible_fderiv_vietaMap {n : ℕ} {Z : Fin (n + 1) → ℂ}
    (hZ : Z ∈ Sym.orderedConfigSet ℂ (n + 1)) :
    ∃ e : (Fin (n + 1) → ℂ) ≃L[ℂ] (Fin (n + 1) → ℂ),
      (e : (Fin (n + 1) → ℂ) →L[ℂ] (Fin (n + 1) → ℂ)) = fderiv ℂ (vietaMap n) Z := by
  have hZ_inj : Function.Injective Z := Sym.mem_orderedConfigSet.mp hZ
  let L : (Fin (n + 1) → ℂ) →L[ℂ] (Fin (n + 1) → ℂ) := fderiv ℂ (vietaMap n) Z
  have hV_diff : HasFDerivAt (vietaMap n) L Z :=
    ((contDiff_vietaMap n).differentiable (by simp) Z).hasFDerivAt
  let proj : Fin (n + 1) → (Fin (n + 1) → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hpt : ∀ x : ℂ,
        ∑ j : Fin (n + 1), (∏ l ∈ Finset.univ.erase j, (x - Z l)) * (-v j) =
          ∑ k : Fin (n + 1), L v k * x ^ (k : ℕ) := fun x ↦ by
      let g : (Fin (n + 1) → ℂ) → ℂ := fun f ↦ ∏ j : Fin (n + 1), (x - f j)
      have hg_eq : g = fun f ↦ x ^ (n + 1) + ∑ k : Fin (n + 1), vietaMap n f k * x ^ (k : ℕ) := by
        funext f
        have hev := congrArg (Polynomial.eval x) (prod_X_sub_C_eq_X_pow_add f)
        simpa [g, Polynomial.eval_prod, Polynomial.eval_finsetSum] using hev
      let D₁ : (Fin (n + 1) → ℂ) →L[ℂ] ℂ :=
        ∑ j : Fin (n + 1), (∏ l ∈ Finset.univ.erase j, (x - Z l)) • (-proj j)
      have hD₁ : HasFDerivAt g D₁ Z := HasFDerivAt.finsetProd fun j _ ↦
        ((hasFDerivAt_const x Z).sub (proj j).hasFDerivAt).congr_fderiv (zero_sub (proj j))
      let D₂ : (Fin (n + 1) → ℂ) →L[ℂ] ℂ :=
        ∑ k : Fin (n + 1), (x ^ (k : ℕ)) • ((proj k).comp L)
      have hsum_diff : HasFDerivAt
          (fun f ↦ ∑ k : Fin (n + 1), vietaMap n f k * x ^ (k : ℕ)) D₂ Z :=
        HasFDerivAt.fun_sum
          (A' := fun k : Fin (n + 1) ↦ (x ^ (k : ℕ)) • ((proj k).comp L))
          fun k _ ↦ (((proj k).hasFDerivAt.comp Z hV_diff).mul_const (x ^ (k : ℕ))).congr_fderiv
            (ContinuousLinearMap.ext fun u ↦ by simp)
      have hD₂ : HasFDerivAt
          (fun f ↦ x ^ (n + 1) + ∑ k : Fin (n + 1), vietaMap n f k * x ^ (k : ℕ)) D₂ Z :=
        ((hasFDerivAt_const (x ^ (n + 1)) Z).add hsum_diff).congr_fderiv (zero_add D₂)
      have hD_eq : D₁ = D₂ := hD₁.unique (hg_eq ▸ hD₂)
      have hval := congrArg (fun T : (Fin (n + 1) → ℂ) →L[ℂ] ℂ ↦ T v) hD_eq
      simpa [D₁, D₂, proj, mul_comm] using hval
    ext i
    have hi := hpt (Z i)
    rw [hv] at hi
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero] at hi
    have hsingle : ∑ j : Fin (n + 1), (∏ l ∈ Finset.univ.erase j, (Z i - Z l)) * (-v j) =
        (∏ l ∈ Finset.univ.erase i, (Z i - Z l)) * (-v i) := by
      refine Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun h ↦ (h (Finset.mem_univ i)).elim)
      have himem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩
      rw [Finset.prod_eq_zero himem (sub_self (Z i)), zero_mul]
    rw [hsingle, mul_eq_zero] at hi
    have hprod_ne : ∏ l ∈ Finset.univ.erase i, (Z i - Z l) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun l hl ↦
        sub_ne_zero.mpr (hZ_inj.ne (Finset.mem_erase.mp hl).1.symm)
    exact neg_eq_zero.mp (hi.resolve_left hprod_ne)
  have hsurj : Function.Surjective L := LinearMap.injective_iff_surjective.mp hinj
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv, rfl⟩

theorem isInvertible_fderiv_real_vietaMap {n : ℕ} {Z : Fin (n + 1) → ℂ}
    (hZ : Z ∈ Sym.orderedConfigSet ℂ (n + 1)) :
    ∃ e : (Fin (n + 1) → ℂ) ≃L[ℝ] (Fin (n + 1) → ℂ),
      (e : (Fin (n + 1) → ℂ) →L[ℝ] (Fin (n + 1) → ℂ)) = fderiv ℝ (vietaMap n) Z := by
  obtain ⟨e, he⟩ := isInvertible_fderiv_vietaMap hZ
  have hC : HasFDerivAt (vietaMap n) (e : (Fin (n + 1) → ℂ) →L[ℂ] (Fin (n + 1) → ℂ)) Z := by
    rw [he]; exact ((contDiff_vietaMap n).differentiable (by simp) Z).hasFDerivAt
  let eR : (Fin (n + 1) → ℂ) ≃L[ℝ] (Fin (n + 1) → ℂ) :=
    { toFun := e
      invFun := e.symm
      map_add' := e.map_add
      map_smul' := fun r x ↦ e.map_smul (r : ℂ) x
      left_inv := e.left_inv
      right_inv := e.right_inv
      continuous_toFun := e.continuous
      continuous_invFun := e.symm.continuous }
  refine ⟨eR, ?_⟩
  rw [(hC.restrictScalars ℝ).fderiv]
  rfl

/-- Open image `(symHomeomorphFin n) '' Sym.configSet ℂ (n + 1)` in $\mathbb{C}^{n+1}$ of simple
monic degree-$(n + 1)$ polynomials (`main.tex:494–495`). -/
@[expose] noncomputable def vietaConfigOpen (n : ℕ) : Set (Fin (n + 1) → ℂ) :=
  symHomeomorphFin n '' Sym.configSet ℂ (n + 1)

theorem vietaConfigOpen_def (n : ℕ) :
    vietaConfigOpen n = symHomeomorphFin n '' Sym.configSet ℂ (n + 1) :=
  rfl

theorem isOpen_vietaConfigOpen (n : ℕ) : IsOpen (vietaConfigOpen n) :=
  (symHomeomorphFin n).isOpenMap _ Sym.isOpen_configSet

/-- Vieta coordinate embedding of `↥(Sym.configSet ℂ (n + 1))` into $\mathbb{C}^{n+1}$. -/
@[expose] noncomputable def vietaConfigMap (n : ℕ)
    (c : ↥(Sym.configSet ℂ (n + 1))) : Fin (n + 1) → ℂ :=
  symHomeomorphFin n c.1

theorem vietaConfigMap_def (n : ℕ) :
    vietaConfigMap n = (symHomeomorphFin n) ∘ Subtype.val :=
  rfl

theorem vietaConfigMap_apply (n : ℕ) (c : ↥(Sym.configSet ℂ (n + 1))) :
    vietaConfigMap n c = symHomeomorphFin n c.1 :=
  rfl

theorem range_vietaConfigMap (n : ℕ) :
    Set.range (vietaConfigMap n) = vietaConfigOpen n := by
  ext w
  simp [vietaConfigMap_apply, vietaConfigOpen_def]

theorem isOpenEmbedding_vietaConfigMap (n : ℕ) :
    Topology.IsOpenEmbedding (vietaConfigMap n) :=
  (symHomeomorphFin n).isOpenEmbedding.comp Sym.isOpen_configSet.isOpenEmbedding_subtypeVal

/-- Canonical Vieta `ChartedSpace` on `Sym ℂ (n + 1)` pulled back along `symHomeomorphFin n`
(`main.tex:494–495`). -/
@[expose, instance_reducible] noncomputable def vietaSymChartedSpace (n : ℕ) :
    ChartedSpace (Fin (n + 1) → ℂ) (Sym ℂ (n + 1)) :=
  (symHomeomorphFin n).pullbackChartedSpace

/-- Canonical Vieta `ChartedSpace` on `↥(Sym.configSet ℂ (n + 1))` induced by the open embedding
`vietaConfigMap n : Sym.configSet ℂ (n + 1) → Fin (n + 1) → ℂ` (`main.tex:494–495`). -/
@[expose, instance_reducible] noncomputable def vietaConfigChartedSpace (n : ℕ) :
    ChartedSpace (Fin (n + 1) → ℂ) ↥(Sym.configSet ℂ (n + 1)) :=
  have : Nonempty ↥(Sym.configSet ℂ (n + 1)) :=
    ⟨Sym.configOfFn ⟨regPoly n, Sym.mem_orderedConfigSet.mpr (regPoly_injective n)⟩⟩
  (isOpenEmbedding_vietaConfigMap n).singletonChartedSpace

/-- Canonical Vieta `ChartedSpace` on `Topology.UnorderedConfigurationSpace ℂ (Fin (n + 1))`
pulled back along `finHomeomorphSymConfigSet ℂ (n + 1)` using `vietaConfigChartedSpace n`
(`main.tex:494–495`). -/
@[expose, instance_reducible] noncomputable def vietaUnorderedConfigChartedSpace (n : ℕ) :
    ChartedSpace (Fin (n + 1) → ℂ) (Topology.UnorderedConfigurationSpace ℂ (Fin (n + 1))) :=
  (Topology.UnorderedConfigurationSpace.finHomeomorphSymConfigSet ℂ (n + 1)).pullbackChartedSpace
    (cM := vietaConfigChartedSpace n)

/-- Standard open-subset `ChartedSpace` on `↥(Sym.orderedConfigSet ℂ (n + 1))`. -/
@[expose, instance_reducible] noncomputable def orderedConfigChartedSpace (n : ℕ) :
    ChartedSpace (Fin (n + 1) → ℂ) ↥(Sym.orderedConfigSet ℂ (n + 1)) :=
  have : Nonempty ↥(Sym.orderedConfigSet ℂ (n + 1)) :=
    ⟨⟨regPoly n, Sym.mem_orderedConfigSet.mpr (regPoly_injective n)⟩⟩
  let hEmb := (Sym.isOpen_orderedConfigSet (α := ℂ) (n := n + 1)).isOpenEmbedding_subtypeVal
  hEmb.singletonChartedSpace

namespace VietaManifold

/-- Scoped Vieta `ChartedSpace` instance on `Sym ℂ (n + 1)`. -/
noncomputable scoped instance instVietaSymChartedSpace (n : ℕ) :
    ChartedSpace (Fin (n + 1) → ℂ) (Sym ℂ (n + 1)) :=
  vietaSymChartedSpace n

/-- Scoped Vieta `ChartedSpace` instance on `↥(Sym.configSet ℂ (n + 1))`. -/
noncomputable scoped instance instVietaConfigChartedSpace (n : ℕ) :
    ChartedSpace (Fin (n + 1) → ℂ) ↥(Sym.configSet ℂ (n + 1)) :=
  vietaConfigChartedSpace n

/-- Scoped Vieta `ChartedSpace` instance on `Topology.UnorderedConfigurationSpace ℂ (Fin (n + 1))`.
-/
noncomputable scoped instance instVietaUnorderedConfigChartedSpace (n : ℕ) :
    ChartedSpace (Fin (n + 1) → ℂ) (Topology.UnorderedConfigurationSpace ℂ (Fin (n + 1))) :=
  vietaUnorderedConfigChartedSpace n

/-- Scoped open-subset `ChartedSpace` instance on `↥(Sym.orderedConfigSet ℂ (n + 1))`. -/
noncomputable scoped instance instOrderedConfigChartedSpace (n : ℕ) :
    ChartedSpace (Fin (n + 1) → ℂ) ↥(Sym.orderedConfigSet ℂ (n + 1)) :=
  orderedConfigChartedSpace n

end VietaManifold

section VietaChartedSpaces

open scoped VietaManifold

/-- With the canonical Vieta chart structure `vietaSymChartedSpace n`, `Sym ℂ (n + 1)` is a
smooth complex and real manifold (`main.tex:494–495`). -/
theorem isManifold_vietaSymChartedSpace (n : ℕ) :
    IsManifold 𝓘(ℂ, Fin (n + 1) → ℂ) ⊤ (Sym ℂ (n + 1)) ∧
    IsManifold 𝓘(ℝ, Fin (n + 1) → ℂ) ⊤ (Sym ℂ (n + 1)) :=
  ⟨(symHomeomorphFin n).pullback_isManifold 𝓘(ℂ, Fin (n + 1) → ℂ) ⊤,
    (symHomeomorphFin n).pullback_isManifold 𝓘(ℝ, Fin (n + 1) → ℂ) ⊤⟩

/-- With the canonical Vieta chart structure `vietaConfigChartedSpace n`,
`↥(Sym.configSet ℂ (n + 1))` is a smooth complex and real manifold (`main.tex:494–495`). -/
theorem isManifold_vietaConfigChartedSpace (n : ℕ) :
    IsManifold 𝓘(ℂ, Fin (n + 1) → ℂ) ⊤ ↥(Sym.configSet ℂ (n + 1)) ∧
    IsManifold 𝓘(ℝ, Fin (n + 1) → ℂ) ⊤ ↥(Sym.configSet ℂ (n + 1)) := by
  have : Nonempty ↥(Sym.configSet ℂ (n + 1)) :=
    ⟨Sym.configOfFn ⟨regPoly n, Sym.mem_orderedConfigSet.mpr (regPoly_injective n)⟩⟩
  exact ⟨@IsManifold.mk (I := 𝓘(ℂ, Fin (n + 1) → ℂ)) (n := ⊤)
      (toHasGroupoid := (isOpenEmbedding_vietaConfigMap n).singleton_hasGroupoid _),
    @IsManifold.mk (I := 𝓘(ℝ, Fin (n + 1) → ℂ)) (n := ⊤)
      (toHasGroupoid := (isOpenEmbedding_vietaConfigMap n).singleton_hasGroupoid _)⟩

/-- With the canonical Vieta chart structure `vietaUnorderedConfigChartedSpace n`,
`Topology.UnorderedConfigurationSpace ℂ (Fin (n + 1))` is a smooth complex and real manifold
(`main.tex:494–495`). -/
theorem isManifold_vietaUnorderedConfigChartedSpace (n : ℕ) :
    IsManifold 𝓘(ℂ, Fin (n + 1) → ℂ) ⊤
      (Topology.UnorderedConfigurationSpace ℂ (Fin (n + 1))) ∧
    IsManifold 𝓘(ℝ, Fin (n + 1) → ℂ) ⊤
      (Topology.UnorderedConfigurationSpace ℂ (Fin (n + 1))) := by
  have hC := (isManifold_vietaConfigChartedSpace n).1
  have hR := (isManifold_vietaConfigChartedSpace n).2
  let f := Topology.UnorderedConfigurationSpace.finHomeomorphSymConfigSet ℂ (n + 1)
  exact ⟨f.pullback_isManifold 𝓘(ℂ, Fin (n + 1) → ℂ) ⊤,
    f.pullback_isManifold 𝓘(ℝ, Fin (n + 1) → ℂ) ⊤⟩

/-- In the canonical Vieta manifold structure `vietaConfigChartedSpace n` (paired with
`orderedConfigChartedSpace n`), the quotient covering map `Sym.configOfFn` is a complex
$C^\infty$ local diffeomorphism (`main.tex:494–495`). -/
theorem isLocalDiffeomorph_complex_configOfFn (n : ℕ) :
    IsLocalDiffeomorph 𝓘(ℂ, Fin (n + 1) → ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) ⊤
      (Sym.configOfFn : ↥(Sym.orderedConfigSet ℂ (n + 1)) → ↥(Sym.configSet ℂ (n + 1))) := by
  have : Nonempty ↥(Sym.orderedConfigSet ℂ (n + 1)) :=
    ⟨⟨regPoly n, Sym.mem_orderedConfigSet.mpr (regPoly_injective n)⟩⟩
  have : Nonempty ↥(Sym.configSet ℂ (n + 1)) :=
    ⟨Sym.configOfFn ⟨regPoly n, Sym.mem_orderedConfigSet.mpr (regPoly_injective n)⟩⟩
  let E := Fin (n + 1) → ℂ
  let hEmb := (Sym.isOpen_orderedConfigSet (α := ℂ) (n := n + 1)).isOpenEmbedding_subtypeVal
  have hOrd : IsManifold 𝓘(ℂ, E) ⊤ ↥(Sym.orderedConfigSet ℂ (n + 1)) :=
    @IsManifold.mk (I := 𝓘(ℂ, E)) (n := ⊤) (toHasGroupoid := hEmb.singleton_hasGroupoid _)
  have hCfg : IsManifold 𝓘(ℂ, E) ⊤ ↥(Sym.configSet ℂ (n + 1)) :=
    (isManifold_vietaConfigChartedSpace n).1
  intro p
  have hcomp_eq : vietaConfigMap n ∘
      (Sym.configOfFn : ↥(Sym.orderedConfigSet ℂ (n + 1)) → ↥(Sym.configSet ℂ (n + 1))) =
      vietaMap n ∘ Subtype.val := by
    funext q; exact (vietaMap_eq_symHomeomorphFin_configOfFn q).symm
  have hval_ld : IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, E) ⊤
      (Subtype.val : ↥(Sym.orderedConfigSet ℂ (n + 1)) → E) p := by
    have hch : ⇑(chartAt E p) = Subtype.val := hEmb.singletonChartedSpace_chartAt_eq
    rw [← hch]
    exact (chartAt E p).isLocalDiffeomorphAt_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas p) (mem_chart_source E p)
  have hvieta_ld : IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, E) ⊤ (vietaMap n) p.1 := by
    obtain ⟨e, he⟩ := isInvertible_fderiv_vietaMap p.2
    let eT : TangentSpace 𝓘(ℂ, E) p.1 ≃L[ℂ] TangentSpace 𝓘(ℂ, E) (vietaMap n p.1) :=
      (NormedSpace.fromTangentSpace p.1).trans
        (e.trans (NormedSpace.fromTangentSpace (vietaMap n p.1)).symm)
    refine TauCeti.isLocalDiffeomorphAt_of_mfderiv_eq
      (contMDiffOn_iff_contDiffOn.mpr (contDiff_vietaMap n).contDiffOn)
      isOpen_univ (Set.mem_univ p.1) BoundarylessManifold.isInteriorPoint (by simp) (e := eT) ?_
    rw [mfderiv_eq_fderiv]
    refine ContinuousLinearMap.ext fun v ↦ ?_
    change (NormedSpace.fromTangentSpace (vietaMap n p.1)).symm
        ((e : E →L[ℂ] E) ((NormedSpace.fromTangentSpace p.1) v)) =
      (NormedSpace.fromTangentSpace (vietaMap n p.1)).symm
        ((fderiv ℂ (vietaMap n) p.1) ((NormedSpace.fromTangentSpace p.1) v))
    rw [he]
  have hcfg_ld : IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, E) ⊤
      (vietaConfigMap n) (Sym.configOfFn p) := by
    have hch : ⇑(chartAt E (Sym.configOfFn p)) = vietaConfigMap n :=
      (isOpenEmbedding_vietaConfigMap n).singletonChartedSpace_chartAt_eq
    rw [← hch]
    exact (chartAt E (Sym.configOfFn p)).isLocalDiffeomorphAt_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (Sym.configOfFn p))
      (mem_chart_source E (Sym.configOfFn p))
  have hcomp_ld : IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, E) ⊤
      (vietaConfigMap n ∘
        (Sym.configOfFn : ↥(Sym.orderedConfigSet ℂ (n + 1)) → ↥(Sym.configSet ℂ (n + 1)))) p := by
    rw [hcomp_eq]
    exact hval_ld.comp (hg := hvieta_ld)
  exact hcomp_ld.of_comp_left hcfg_ld Sym.continuous_configOfFn.continuousAt

/-- In the canonical Vieta manifold structure `vietaConfigChartedSpace n` (paired with
`orderedConfigChartedSpace n`), `Sym.configOfFn` is also a real $C^\infty$ local diffeomorphism
(`main.tex:494–495`). -/
theorem isLocalDiffeomorph_real_configOfFn (n : ℕ) :
    IsLocalDiffeomorph 𝓘(ℝ, Fin (n + 1) → ℂ) 𝓘(ℝ, Fin (n + 1) → ℂ) ⊤
      (Sym.configOfFn : ↥(Sym.orderedConfigSet ℂ (n + 1)) → ↥(Sym.configSet ℂ (n + 1))) := by
  have : Nonempty ↥(Sym.orderedConfigSet ℂ (n + 1)) :=
    ⟨⟨regPoly n, Sym.mem_orderedConfigSet.mpr (regPoly_injective n)⟩⟩
  have : Nonempty ↥(Sym.configSet ℂ (n + 1)) :=
    ⟨Sym.configOfFn ⟨regPoly n, Sym.mem_orderedConfigSet.mpr (regPoly_injective n)⟩⟩
  let E := Fin (n + 1) → ℂ
  let hEmb := (Sym.isOpen_orderedConfigSet (α := ℂ) (n := n + 1)).isOpenEmbedding_subtypeVal
  have hOrd : IsManifold 𝓘(ℝ, E) ⊤ ↥(Sym.orderedConfigSet ℂ (n + 1)) :=
    @IsManifold.mk (I := 𝓘(ℝ, E)) (n := ⊤) (toHasGroupoid := hEmb.singleton_hasGroupoid _)
  have hCfg : IsManifold 𝓘(ℝ, E) ⊤ ↥(Sym.configSet ℂ (n + 1)) :=
    (isManifold_vietaConfigChartedSpace n).2
  intro p
  have hcomp_eq : vietaConfigMap n ∘
      (Sym.configOfFn : ↥(Sym.orderedConfigSet ℂ (n + 1)) → ↥(Sym.configSet ℂ (n + 1))) =
      vietaMap n ∘ Subtype.val := by
    funext q; exact (vietaMap_eq_symHomeomorphFin_configOfFn q).symm
  have hval_ld : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ⊤
      (Subtype.val : ↥(Sym.orderedConfigSet ℂ (n + 1)) → E) p := by
    have hch : ⇑(chartAt E p) = Subtype.val := hEmb.singletonChartedSpace_chartAt_eq
    rw [← hch]
    exact (chartAt E p).isLocalDiffeomorphAt_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas p) (mem_chart_source E p)
  have hvieta_ld : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ⊤ (vietaMap n) p.1 := by
    obtain ⟨e, he⟩ := isInvertible_fderiv_real_vietaMap p.2
    let eT : TangentSpace 𝓘(ℝ, E) p.1 ≃L[ℝ] TangentSpace 𝓘(ℝ, E) (vietaMap n p.1) :=
      (NormedSpace.fromTangentSpace p.1).trans
        (e.trans (NormedSpace.fromTangentSpace (vietaMap n p.1)).symm)
    refine TauCeti.isLocalDiffeomorphAt_of_mfderiv_eq
      (contMDiffOn_iff_contDiffOn.mpr (contDiff_real_vietaMap n).contDiffOn)
      isOpen_univ (Set.mem_univ p.1) BoundarylessManifold.isInteriorPoint (by simp) (e := eT) ?_
    rw [mfderiv_eq_fderiv]
    refine ContinuousLinearMap.ext fun v ↦ ?_
    change (NormedSpace.fromTangentSpace (vietaMap n p.1)).symm
        ((e : E →L[ℝ] E) ((NormedSpace.fromTangentSpace p.1) v)) =
      (NormedSpace.fromTangentSpace (vietaMap n p.1)).symm
        ((fderiv ℝ (vietaMap n) p.1) ((NormedSpace.fromTangentSpace p.1) v))
    rw [he]
  have hcfg_ld : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ⊤
      (vietaConfigMap n) (Sym.configOfFn p) := by
    have hch : ⇑(chartAt E (Sym.configOfFn p)) = vietaConfigMap n :=
      (isOpenEmbedding_vietaConfigMap n).singletonChartedSpace_chartAt_eq
    rw [← hch]
    exact (chartAt E (Sym.configOfFn p)).isLocalDiffeomorphAt_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (Sym.configOfFn p))
      (mem_chart_source E (Sym.configOfFn p))
  have hcomp_ld : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ⊤
      (vietaConfigMap n ∘
        (Sym.configOfFn : ↥(Sym.orderedConfigSet ℂ (n + 1)) → ↥(Sym.configSet ℂ (n + 1)))) p := by
    rw [hcomp_eq]
    exact hval_ld.comp (hg := hvieta_ld)
  exact hcomp_ld.of_comp_left hcfg_ld Sym.continuous_configOfFn.continuousAt

end VietaChartedSpaces

end Papers.arxiv_2403_14529
