module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Rarovskii, "Non-invertible
   quasihomogeneous singularities and their Landau-Ginzburg orbifolds", arXiv:2405.17091,
   https://arxiv.org/abs/2405.17091v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Singularity.InvertiblePolynomial
public import PaperLib.AlgebraicGeometry.Singularity.QuasihomogeneousNonDegeneracy
public import PaperLib.AlgebraicGeometry.SingularityTheory.MilnorAlgebra
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.RingTheory.Nullstellensatz
public import TauCeti.RingTheory.MvPolynomial.Rescale

import PaperLib.AlgebraicGeometry.SingularityTheory.WeightedJacobian
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Tactic.FinCases

/-!
# Quasihomogeneous Singularities, Milnor Finiteness, Symmetries, and Combinatorial Criteria

Foundational definitions and theorems for non-degenerate quasihomogeneous polynomials, reduced
weights, Milnor number finiteness, invertible singularities, maximal diagonal symmetry groups,
fixed-locus non-degeneracy, and the Hertling--Kurbel combinatorial support criteria under standard
Lean axioms, formalizing Sections 2 and 3.1 of `arXiv:2405.17091` (updated 2025-07-18).

## Main declarations and source correspondence

- Standing condition and quasihomogeneity equivalence (Section 2, Definition 1):
  `NoMixedQuadraticTerm`, `reducedWeights`, `coeff_rescale_pow`,
  `rescale_weights_of_isWeightedHomogeneous`, `eval_rescale_weights`,
  `isWeightedHomogeneous_iff_forall_rescale`, `isWeightedHomogeneous_iff_forall_eval`.
- Reduced weight upper bound $q_i \le 1/2$ (Section 2, Remark 2; Hertling--Kurbel Theorem 3.7):
  `weight_pos_of_isNonDegenerateAtOrigin`, `reducedWeight_pos_of_isNonDegenerateAtOrigin`,
  `two_mul_weight_le_degree_of_isNonDegenerateAtOrigin`,
  `reducedWeight_le_half_of_isNonDegenerateAtOrigin`.
- Milnor number finiteness versus origin non-degeneracy (Section 2, Definition 2; Arnold--Gusein-
  Zade--Varchenko): `zeroLocus_jacobianIdeal_eq_singleton_zero`,
  `exists_X_pow_mem_jacobianIdeal_of_isNonDegenerateAtOrigin`,
  `IsNonDegenerateAtOrigin.hasFiniteMilnorNumber`,
  `hasFiniteMilnorNumber_iff_isNonDegenerateAtOrigin`.
- Invertible singularities (Section 2, Definition 3): `IsInvertibleSingularity`,
  `isInvertibleSingularity_invertiblePoly_of_hasPositiveRationalWeights`,
  `support_card_eq_of_isInvertibleSingularity`,
  `reducedWeights_eq_rationalWeight_of_isInvertibleSingularity`.
- Maximal diagonal symmetry group and fixed-locus non-degeneracy (Section 2, Definition 4 and
  Ebeling--Takahashi Proposition 5): `maximalDiagSymmetryGroup`,
  `mem_maximalDiagSymmetryGroup_iff`, `eval_smul_eq_self_of_mem_maximalDiagSymmetryGroup`,
  `mem_maximalDiagSymmetryGroup_iff_forall_eval`,
  `nonDegenerate_fixedLocus_of_mem_maximalDiagSymmetryGroup`,
  `nonDegenerate_fixedLocus_of_le_maximalDiagSymmetryGroup`.
- Combinatorial non-degeneracy criteria (Section 3.1, Lemma 7 and Theorem 8):
  `support_subset_weightedLattice_of_isWeightedHomogeneous`, `hk_lemma_tfae`,
  `hk_thm_NDcy_necessity`, `hk_thm_NDcy_equivalence`, `hk_thm_NDcy_fullSupport`,
  `hk_thm_NDcy_exists_support_subset_iff`.
- Non-vacuity witness on the planar cusp $x_1^3 + x_2^2$:
  `cuspPoly`, `cuspDiagSymm`, `witness_cusp_and_diagSymm`, `witness_cusp_and_diagSymm_complex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_17091

open MvPolynomial

/-! ### 1. Standing Condition, Reduced Weights, and Quasihomogeneity Equivalence -/

section Quasihomogeneity
variable {σ K : Type*}

/-- A polynomial has no mixed quadratic summands if no monomial $x_i x_j$ with $i \neq j$ appears
in its support. -/
def NoMixedQuadraticTerm [CommSemiring K] (f : MvPolynomial σ K) : Prop :=
  ∀ i j : σ, i ≠ j → Finsupp.single i 1 + Finsupp.single j 1 ∉ f.support
/-- Definitional expansion of `NoMixedQuadraticTerm`. -/
theorem noMixedQuadraticTerm_def [CommSemiring K] (f : MvPolynomial σ K) :
    NoMixedQuadraticTerm f =
      (∀ i j : σ, i ≠ j → Finsupp.single i 1 + Finsupp.single j 1 ∉ f.support) := by rfl
/-- Support membership characterization of `NoMixedQuadraticTerm`. -/
@[grind =] theorem noMixedQuadraticTerm_iff [CommSemiring K] {f : MvPolynomial σ K} :
    NoMixedQuadraticTerm f ↔
      ∀ i j : σ, i ≠ j → Finsupp.single i 1 + Finsupp.single j 1 ∉ f.support := by rfl
/-- Coefficient vanishing characterization of `NoMixedQuadraticTerm`. -/
theorem noMixedQuadraticTerm_iff_coeff [CommSemiring K] {f : MvPolynomial σ K} :
    NoMixedQuadraticTerm f ↔
      ∀ i j : σ, i ≠ j → f.coeff (Finsupp.single i 1 + Finsupp.single j 1) = 0 := by
  simp only [noMixedQuadraticTerm_iff, mem_support_iff, not_not]

/-- The reduced weight tuple $q_i = v_i / d \in \mathbb{Q}$ for integer weights $(v_i)$ and
weighted degree $d$. -/
def reducedWeights (v : σ → ℕ) (d : ℕ) : σ → ℚ := fun i ↦ (v i : ℚ) / (d : ℚ)
/-- Definitional expansion of `reducedWeights`. -/
theorem reducedWeights_def (v : σ → ℕ) (d : ℕ) :
    reducedWeights v d = fun i ↦ (v i : ℚ) / (d : ℚ) := by rfl
/-- Coordinate evaluation of `reducedWeights`. -/
@[simp, grind =] theorem reducedWeights_apply (v : σ → ℕ) (d : ℕ) (i : σ) :
    reducedWeights v d i = (v i : ℚ) / (d : ℚ) := by rfl

private lemma finsupp_prod_pow_weights [CommSemiring K] (v : σ → ℕ) (lam : K) (α : σ →₀ ℕ) :
    (α.prod fun i k ↦ (lam ^ v i) ^ k) = lam ^ Finsupp.weight v α := by
  rw [Finsupp.prod, Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [← pow_mul, smul_eq_mul, mul_comm]

/-- Coefficient formula for weighted diagonal rescaling $x_i \mapsto \lambda^{v_i} x_i$. -/
theorem coeff_rescale_pow [CommSemiring K] (v : σ → ℕ) (lam : K) (f : MvPolynomial σ K)
    (α : σ →₀ ℕ) :
    (rescale (fun i ↦ lam ^ v i) f).coeff α = lam ^ Finsupp.weight v α * f.coeff α := by
  rw [coeff_rescale, finsupp_prod_pow_weights]

/-- Weighted homogeneity implies polynomial rescaling invariance
$f(\lambda^{v_1} x_1, \dots) = \lambda^d f(x_1, \dots)$ in $K[x]$. -/
theorem rescale_weights_of_isWeightedHomogeneous [CommSemiring K] (v : σ → ℕ) (d : ℕ)
    {f : MvPolynomial σ K} (hf : f.IsWeightedHomogeneous v d) (lam : K) :
    rescale (fun i ↦ lam ^ v i) f = C (lam ^ d) * f := by
  ext α; rw [coeff_rescale_pow, coeff_C_mul]
  by_cases hα : f.coeff α = 0
  · simp [hα]
  · rw [hf hα]

/-- Evaluation identity for weighted-homogeneous polynomials under weighted scalar multiplication
$x_i \mapsto \lambda^{v_i} x_i$. -/
theorem eval_rescale_weights [CommSemiring K] (v : σ → ℕ) (d : ℕ) {f : MvPolynomial σ K}
    (hf : f.IsWeightedHomogeneous v d) (lam : K) (x : σ → K) :
    f.eval (fun i ↦ lam ^ v i * x i) = lam ^ d * f.eval x := by
  have hres := congrArg (eval x) (rescale_weights_of_isWeightedHomogeneous v d hf lam)
  have haev := aeval_rescale (fun i ↦ lam ^ v i) x f
  simp only [aeval_eq_eval, smul_eq_mul] at haev
  rw [← haev, hres, map_mul, eval_C]

/-- Over an infinite integral domain, weighted homogeneity is equivalent to polynomial rescaling
invariance for all nonzero scalars $\lambda \neq 0$. -/
theorem isWeightedHomogeneous_iff_forall_rescale [CommRing K] [IsDomain K] [Infinite K]
    (v : σ → ℕ) (d : ℕ) (f : MvPolynomial σ K) :
    f.IsWeightedHomogeneous v d ↔
      ∀ lam : K, lam ≠ 0 → rescale (fun i ↦ lam ^ v i) f = C (lam ^ d) * f := by
  refine ⟨fun hf lam _ ↦ rescale_weights_of_isWeightedHomogeneous v d hf lam, fun h α hα ↦ ?_⟩
  by_contra hne
  let P : Polynomial K := Polynomial.X ^ Finsupp.weight v α - Polynomial.X ^ d
  have hP_ne : P ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun q : Polynomial K ↦ q.coeff d) h0
    simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_zero, ↓reduceIte,
      ite_eq_right_iff.mpr (fun heq : d = Finsupp.weight v α ↦ (hne heq.symm).elim)] at hc
    simp at hc
  have hroot : ∀ lam : K, lam ≠ 0 → P.IsRoot lam := fun lam hlam ↦ by
    have hc := congrArg (fun p : MvPolynomial σ K ↦ p.coeff α) (h lam hlam)
    rw [coeff_rescale_pow, coeff_C_mul] at hc
    simp [P, Polynomial.IsRoot, mul_right_cancel₀ hα hc]
  have hinf : Set.Infinite {lam : K | P.IsRoot lam} :=
    (Set.infinite_univ.sdiff (Set.finite_singleton (0 : K))).mono fun lam hlam ↦
      hroot lam (Set.mem_sdiff_singleton.mp hlam).2
  exact hP_ne (Polynomial.eq_zero_of_infinite_isRoot P hinf)

/-- Over an infinite integral domain, weighted homogeneity is equivalent to the functional
quasihomogeneity identity $f(\lambda^{v_1} x_1, \dots) = \lambda^d f(x_1, \dots)$ for all
$\lambda \neq 0$ and all $x \in K^\sigma$. -/
theorem isWeightedHomogeneous_iff_forall_eval [CommRing K] [IsDomain K] [Infinite K]
    (v : σ → ℕ) (d : ℕ) (f : MvPolynomial σ K) :
    f.IsWeightedHomogeneous v d ↔
      ∀ lam : K, lam ≠ 0 → ∀ x : σ → K,
        f.eval (fun i ↦ lam ^ v i * x i) = lam ^ d * f.eval x := by
  rw [isWeightedHomogeneous_iff_forall_rescale]
  refine ⟨fun h lam hlam x ↦ ?_, fun h lam hlam ↦ MvPolynomial.funext fun x ↦ ?_⟩
  · have haev := aeval_rescale (fun i ↦ lam ^ v i) x f
    simp only [aeval_eq_eval, smul_eq_mul] at haev
    rw [← haev, h lam hlam, map_mul, eval_C]
  · have haev := aeval_rescale (fun i ↦ lam ^ v i) x f
    simp only [aeval_eq_eval, smul_eq_mul] at haev
    rw [haev, h lam hlam x, map_mul, eval_C]

end Quasihomogeneity

/-! ### 2. Positivity and Upper Bound $q_i \le 1/2$ for Reduced Weights -/

section ReducedWeightBounds
variable {σ K : Type*} [Finite σ] [Field K] [IsAlgClosed K]

/-- Origin non-degeneracy of a weighted-homogeneous polynomial with $v_i < d$ forces strict
positivity $0 < v_i$ of every variable weight. -/
theorem weight_pos_of_isNonDegenerateAtOrigin {v : σ → ℕ} {d : ℕ} {f : MvPolynomial σ K}
    (hv_lt : ∀ i, v i < d) (hf_wh : f.IsWeightedHomogeneous v d)
    (hf_nd : f.IsNonDegenerateAtOrigin) (i : σ) : 0 < v i :=
  weight_pos_of_satisfiesC1 hv_lt (fun _ hα ↦ hf_wh (mem_support_iff.mp hα))
    (satisfiesC1_of_isNonDegenerateAtOrigin hf_nd) i

/-- Origin non-degeneracy of a weighted-homogeneous polynomial with $v_i < d$ forces strict
positivity $0 < q_i$ of every reduced weight. -/
theorem reducedWeight_pos_of_isNonDegenerateAtOrigin {v : σ → ℕ} {d : ℕ} {f : MvPolynomial σ K}
    (hv_lt : ∀ i, v i < d) (hf_wh : f.IsWeightedHomogeneous v d)
    (hf_nd : f.IsNonDegenerateAtOrigin) (i : σ) : 0 < reducedWeights v d i := by
  have hvi := weight_pos_of_isNonDegenerateAtOrigin hv_lt hf_wh hf_nd i
  rw [reducedWeights_apply]
  exact div_pos (Nat.cast_pos.mpr hvi) (Nat.cast_pos.mpr (lt_trans hvi (hv_lt i)))

/-- For a non-degenerate weighted-homogeneous polynomial with $v_i < d$ and no mixed quadratic
terms $x_i x_j$ ($i \neq j$), every weight satisfies $2 v_i \le d$. -/
theorem two_mul_weight_le_degree_of_isNonDegenerateAtOrigin {v : σ → ℕ} {d : ℕ}
    {f : MvPolynomial σ K} (hv_lt : ∀ i, v i < d) (hf_wh : f.IsWeightedHomogeneous v d)
    (hf_nd : f.IsNonDegenerateAtOrigin) (hf_nomix : NoMixedQuadraticTerm f) (i : σ) :
    2 * v i ≤ d := by
  classical
  have hC2 := satisfiesC2_iff.mp (satisfiesC2_of_isNonDegenerateAtOrigin hv_lt hf_wh hf_nd)
  obtain ⟨K_set, hcard, hK⟩ := satisfiesC2At_iff.mp (hC2 {i} (Finset.singleton_nonempty i))
  obtain ⟨k, hk⟩ := Finset.card_pos.mp (by rw [hcard]; simp)
  obtain ⟨α, hα_shift, hα_supp⟩ := hK k hk
  have hα_eq : α = Finsupp.single i (α i) := Finsupp.ext fun j ↦ by
    by_cases hij : j = i
    · subst hij; simp
    · simp [mem_supportedIn_iff.mp hα_supp j (Finset.notMem_singleton.mpr hij),
        Finsupp.single_eq_of_ne hij]
  have hmem : Finsupp.single i (α i) + Finsupp.single k 1 ∈ f.support := by
    rw [← hα_eq]; exact mem_shiftSupport_iff.mp hα_shift
  have hwt : α i * v i + v k = d := by
    simpa [map_add, Finsupp.weight_single, smul_eq_mul] using hf_wh (mem_support_iff.mp hmem)
  have hvk : v k < d := hv_lt k
  have hc_pos : 1 ≤ α i := by
    by_contra hc0; have h0 : α i = 0 := by omega
    rw [h0, zero_mul, zero_add] at hwt; omega
  by_cases hki : k = i
  · subst hki
    have hge : 2 * v k ≤ (α k + 1) * v k := Nat.mul_le_mul_right (v k) (by omega)
    linarith
  · have hc_ge_two : 2 ≤ α i := by
      by_contra hlt; have hc1 : α i = 1 := by omega
      rw [hc1] at hmem; exact hf_nomix i k (Ne.symm hki) hmem
    have hge : 2 * v i ≤ α i * v i := Nat.mul_le_mul_right (v i) hc_ge_two
    omega

/-- Every reduced weight $q_i = v_i / d$ of a non-degenerate weighted-homogeneous polynomial with
$v_i < d$ and no mixed quadratic terms satisfies $q_i \le 1/2$. -/
theorem reducedWeight_le_half_of_isNonDegenerateAtOrigin {v : σ → ℕ} {d : ℕ}
    {f : MvPolynomial σ K} (hv_lt : ∀ i, v i < d) (hf_wh : f.IsWeightedHomogeneous v d)
    (hf_nd : f.IsNonDegenerateAtOrigin) (hf_nomix : NoMixedQuadraticTerm f) :
    ∀ i : σ, reducedWeights v d i ≤ 1 / 2 := fun i ↦ by
  have h2le := two_mul_weight_le_degree_of_isNonDegenerateAtOrigin hv_lt hf_wh hf_nd hf_nomix i
  have hd_pos : (0 : ℚ) < (d : ℚ) :=
    Nat.cast_pos.mpr (Nat.lt_of_le_of_lt (Nat.zero_le _) (hv_lt i))
  rw [reducedWeights_apply, div_le_div_iff₀ hd_pos (by norm_num : (0 : ℚ) < 2)]
  have h2leQ : (2 : ℚ) * (v i : ℚ) ≤ (d : ℚ) := by exact_mod_cast h2le
  linarith

end ReducedWeightBounds

/-! ### 3. Milnor Number Finiteness and Origin Non-Degeneracy -/

section MilnorFiniteness
variable {σ K : Type*}

/-- The affine zero locus of the Jacobian ideal of an origin-non-degenerate polynomial is the
singleton $\{0\}$. -/
theorem zeroLocus_jacobianIdeal_eq_singleton_zero [Field K] {f : MvPolynomial σ K}
    (hf : f.IsNonDegenerateAtOrigin) : zeroLocus K (jacobianIdeal f) = {(0 : σ → K)} := by
  ext x; simp only [Set.mem_singleton_iff]; rw [← isNonDegenerateAtOrigin_iff.mp hf x]
  refine ⟨fun hx i ↦ ?_, fun hx p hp ↦ ?_⟩
  · have hmem : pderiv i f ∈ jacobianIdeal f :=
      RingTheory.derivation_mem_jacobianIdeal (pderiv (R := K)) f i
    simpa [aeval_eq_eval] using hx (pderiv i f) hmem
  · have hle : jacobianIdeal f ≤ RingHom.ker (aeval x).toRingHom :=
      RingTheory.jacobianIdeal_le_iff.mpr fun i ↦ by
        simpa [RingHom.mem_ker, aeval_eq_eval] using hx i
    exact hle hp

/-- Over an algebraically closed field, origin non-degeneracy implies that some power of every
coordinate variable $X_i$ belongs to the Jacobian ideal. -/
theorem exists_X_pow_mem_jacobianIdeal_of_isNonDegenerateAtOrigin [Finite σ] [Field K]
    [IsAlgClosed K] {f : MvPolynomial σ K} (hf : f.IsNonDegenerateAtOrigin) :
    ∃ N : σ → ℕ, ∀ i : σ, (X i : MvPolynomial σ K) ^ N i ∈ jacobianIdeal f := by
  have hrad : (jacobianIdeal f).radical = vanishingIdeal K {(0 : σ → K)} := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := K),
      zeroLocus_jacobianIdeal_eq_singleton_zero hf]
  have hmem : ∀ i : σ, ∃ n : ℕ, (X i : MvPolynomial σ K) ^ n ∈ jacobianIdeal f := fun i ↦ by
    change (X i : MvPolynomial σ K) ∈ (jacobianIdeal f).radical
    rw [hrad, mem_vanishingIdeal_singleton_iff, aeval_X, Pi.zero_apply]
  choose N hN using hmem; exact ⟨N, hN⟩

/-- Over an algebraically closed field, every polynomial that is non-degenerate at the origin has
finite Milnor number $\mu_f < \infty$. -/
theorem IsNonDegenerateAtOrigin.hasFiniteMilnorNumber [Finite σ] [Field K] [IsAlgClosed K]
    {f : MvPolynomial σ K} (hf : f.IsNonDegenerateAtOrigin) : HasFiniteMilnorNumber f := by
  classical
  have := Fintype.ofFinite σ
  obtain ⟨N, hN⟩ := exists_X_pow_mem_jacobianIdeal_of_isNonDegenerateAtOrigin hf
  let gen : (∀ i : σ, Fin (N i)) → MilnorAlgebra f := fun m ↦
    mkMilnor f (monomial (Finsupp.equivFunOnFinite.symm fun i ↦ (m i : ℕ)) 1)
  have htop : Submodule.span K (Set.range gen) = ⊤ := by
    rw [eq_top_iff]; intro y _
    obtain ⟨p, rfl⟩ := RingTheory.mkMilnor_surjective (pderiv (R := K)) f y
    rw [p.as_sum, map_sum]; refine Submodule.sum_mem _ fun α _ ↦ ?_
    have hmon : monomial α (p.coeff α) = p.coeff α • monomial α (1 : K) := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [hmon, map_smul]; refine Submodule.smul_mem _ _ ?_
    by_cases hbound : ∀ i : σ, α i < N i
    · let m : ∀ i : σ, Fin (N i) := fun i ↦ ⟨α i, hbound i⟩
      have hα_eq : Finsupp.equivFunOnFinite.symm (fun i ↦ (m i : ℕ)) = α :=
        Finsupp.ext fun i ↦ Finsupp.equivFunOnFinite_symm_apply_apply _ i
      exact Submodule.subset_span ⟨m, by simp only [gen, hα_eq]⟩
    · push Not at hbound; obtain ⟨j, hj⟩ := hbound
      have hzero : mkMilnor f (monomial α (1 : K)) = 0 :=
        RingTheory.mkMilnor_eq_zero_iff.mpr (monomial_mem_jacobianIdeal_of_X_pow_mem (hN j) hj 1)
      rw [hzero]; exact Submodule.zero_mem _
  have hfin : Module.Finite K (MilnorAlgebra f) :=
    Module.Finite.of_fg_top (htop ▸ Submodule.fg_span (Set.finite_range gen))
  exact (RingTheory.hasFiniteMilnorNumber_iff_finite _ f).mpr hfin

private lemma eval_zero_eq_zero_of_isWeightedHomogeneous [CommSemiring K] {v : σ → ℕ} {m : ℕ}
    {g : MvPolynomial σ K} (hg : g.IsWeightedHomogeneous v m) (hm : 0 < m) : g.eval 0 = 0 := by
  have hc0 : g.coeff 0 = 0 := by by_contra hne; have hw := hg hne; rw [map_zero] at hw; omega
  rw [eval_zero, constantCoeff_eq, hc0]

/-- Over an algebraically closed field, a weighted-homogeneous polynomial with $0 < v_i < d$ has
finite Milnor number if and only if it is non-degenerate at the origin. -/
theorem hasFiniteMilnorNumber_iff_isNonDegenerateAtOrigin [Finite σ] [Field K] [IsAlgClosed K]
    {v : σ → ℕ} {d : ℕ} {f : MvPolynomial σ K} (hv_pos : ∀ i, 0 < v i) (hv_lt : ∀ i, v i < d)
    (hf_wh : f.IsWeightedHomogeneous v d) :
    HasFiniteMilnorNumber f ↔ f.IsNonDegenerateAtOrigin := by
  refine ⟨fun hfin ↦ isNonDegenerateAtOrigin_iff.mpr fun x ↦ ⟨fun hx ↦ ?_, fun hx0 i ↦ ?_⟩,
    IsNonDegenerateAtOrigin.hasFiniteMilnorNumber⟩
  · have _ : Module.Finite K (MilnorAlgebra f) :=
      (RingTheory.hasFiniteMilnorNumber_iff_finite _ f).mp hfin
    by_contra hx_ne
    obtain ⟨j, hxj⟩ : ∃ j : σ, x j ≠ 0 := by
      by_contra h; push Not at h; exact hx_ne (funext h)
    let y : MilnorAlgebra f := mkMilnor f (X j)
    let P : Polynomial K := minpoly K y
    have hP_ne : P ≠ 0 := minpoly.ne_zero_of_finite (A := K) y
    have hP_eval : ∀ t : K, P.eval (t ^ v j * x j) = 0 := fun t ↦ by
      let xt : σ → K := fun i ↦ t ^ v i * x i
      have hxt_crit : ∀ i : σ, aeval xt (pderiv i f) = 0 := fun i ↦ by
        rw [aeval_eq_eval, eval_rescale_weights v (d - v i) (hf_wh.pderiv_nat i) t x,
          hx i, mul_zero]
      let φ : MilnorAlgebra f →ₐ[K] K :=
        RingTheory.liftMilnor (pderiv (R := K)) f (aeval xt) hxt_crit
      have h0 : Polynomial.aeval (φ y) P = 0 := by
        rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
      have hφy : φ y = t ^ v j * x j := by simp [φ, y, xt]
      rw [hφy, Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id] at h0; exact h0
    let q : Polynomial K := Polynomial.C (x j) * Polynomial.X ^ v j
    have hq_deg : q.natDegree = v j := Polynomial.natDegree_C_mul_X_pow (v j) (x j) hxj
    have hq_lc : q.leadingCoeff = x j := by simp [q]
    have hQ_ne : P.comp q ≠ 0 := fun h0 ↦ by
      have hlc : (P.comp q).leadingCoeff = 0 := by rw [h0]; simp
      rw [Polynomial.leadingCoeff_comp (by rw [hq_deg]; exact (hv_pos j).ne'), hq_lc] at hlc
      exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hP_ne) (pow_ne_zero _ hxj) hlc
    have hQ_roots : Set.Infinite {t : K | (P.comp q).IsRoot t} :=
      Set.infinite_univ.mono fun t _ ↦ by
        change (P.comp q).IsRoot t
        simp only [Polynomial.IsRoot, Polynomial.eval_comp, q, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        rw [mul_comm]; exact hP_eval t
    exact hQ_ne (Polynomial.eq_zero_of_infinite_isRoot (P.comp q) hQ_roots)
  · subst hx0
    exact eval_zero_eq_zero_of_isWeightedHomogeneous (hf_wh.pderiv_nat i)
      (Nat.sub_pos_of_lt (hv_lt i))

end MilnorFiniteness

/-! ### 4. Invertible Singularities and Exponent-Matrix Bridges -/

section InvertibleSingularities
variable {σ K : Type*} [Fintype σ] [DecidableEq σ]

/-- A polynomial $f \in K[x_\sigma]$ is an invertible singularity if it is non-degenerate at the
origin, quasihomogeneous, and equals $\sum_{i \in \sigma} c_i \prod_{j \in \sigma} x_j^{E_{i, j}}$
with nonzero coefficients $c_i \in K^\times$ and a nonsingular exponent matrix
$E \in M_\sigma(\mathbb{N})$. -/
def IsInvertibleSingularity [Field K] (f : MvPolynomial σ K) : Prop :=
  f.IsNonDegenerateAtOrigin ∧
    (∃ (v : σ → ℕ) (d : ℕ), 0 < d ∧ (∀ i, 0 < v i) ∧ f.IsWeightedHomogeneous v d) ∧
    ∃ (c : σ → K) (E : Matrix σ σ ℕ),
      (∀ i, c i ≠ 0) ∧ Matrix.IsNonsingularExponent E ∧
        f = ∑ i : σ, C (c i) * ∏ j : σ, X j ^ E i j
/-- Definitional expansion of `IsInvertibleSingularity`. -/
theorem isInvertibleSingularity_def [Field K] (f : MvPolynomial σ K) :
    IsInvertibleSingularity f =
      (f.IsNonDegenerateAtOrigin ∧
        (∃ (v : σ → ℕ) (d : ℕ), 0 < d ∧ (∀ i, 0 < v i) ∧ f.IsWeightedHomogeneous v d) ∧
        ∃ (c : σ → K) (E : Matrix σ σ ℕ),
          (∀ i, c i ≠ 0) ∧ Matrix.IsNonsingularExponent E ∧
            f = ∑ i : σ, C (c i) * ∏ j : σ, X j ^ E i j) := by rfl
/-- Unfolding equivalence for `IsInvertibleSingularity`. -/
@[grind =] theorem isInvertibleSingularity_iff [Field K] {f : MvPolynomial σ K} :
    IsInvertibleSingularity f ↔
      f.IsNonDegenerateAtOrigin ∧
        (∃ (v : σ → ℕ) (d : ℕ), 0 < d ∧ (∀ i, 0 < v i) ∧ f.IsWeightedHomogeneous v d) ∧
        ∃ (c : σ → K) (E : Matrix σ σ ℕ),
          (∀ i, c i ≠ 0) ∧ Matrix.IsNonsingularExponent E ∧
            f = ∑ i : σ, C (c i) * ∏ j : σ, X j ^ E i j := by rfl

/-- An origin-non-degenerate canonical polynomial `MvPolynomial.invertiblePoly K A` whose exponent
matrix has positive rational weights is an invertible singularity. -/
theorem isInvertibleSingularity_invertiblePoly_of_hasPositiveRationalWeights [Field K]
    {A : Matrix σ σ ℕ} (hA : A.HasPositiveRationalWeights)
    (hnd : (invertiblePoly K A).IsNonDegenerateAtOrigin) :
    IsInvertibleSingularity (invertiblePoly K A) := by
  refine ⟨hnd, ⟨A.clearedWeight, A.clearedWeightDegree, Matrix.clearedWeightDegree_pos A,
    hA.clearedWeight_pos, hA.isWeightedHomogeneous_invertiblePoly K⟩,
    fun _ ↦ 1, A, fun _ ↦ one_ne_zero, hA.isNonsingularExponent, ?_⟩
  rw [invertiblePoly_def]; simp

omit [DecidableEq σ] in
private lemma prod_X_pow_eq_monomial_fun [CommSemiring K] (a : σ → ℕ) :
    (∏ j : σ, (X j : MvPolynomial σ K) ^ a j) = monomial (Finsupp.equivFunOnFinite.symm a) 1 := by
  rw [monomial_eq, map_one, one_mul,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [Finsupp.equivFunOnFinite_symm_apply_apply]

private lemma row_injective_of_isNonsingularExponent {E : Matrix σ σ ℕ}
    (hE : E.IsNonsingularExponent) :
    Function.Injective fun i : σ ↦ Finsupp.equivFunOnFinite.symm (fun j ↦ E i j) := by
  intro i₁ i₂ h; by_contra hne
  have hrow : (E.map (Nat.cast : ℕ → ℤ)) i₁ = (E.map (Nat.cast : ℕ → ℤ)) i₂ := by
    funext j
    simpa [Matrix.map_apply] using congrArg (Nat.cast : ℕ → ℤ) (congrArg (fun f : σ →₀ ℕ ↦ f j) h)
  exact (Matrix.isNonsingularExponent_iff E).mp hE (Matrix.det_zero_of_row_eq hne hrow)

private lemma support_eq_image_rows_of_form [Field K] {f : MvPolynomial σ K} {c : σ → K}
    {E : Matrix σ σ ℕ} (hc : ∀ i, c i ≠ 0) (hE : E.IsNonsingularExponent)
    (hf : f = ∑ i : σ, C (c i) * ∏ j : σ, X j ^ E i j) :
    f.support = Finset.univ.image (fun i : σ ↦ Finsupp.equivFunOnFinite.symm (fun j ↦ E i j)) := by
  let rowExp : σ → (σ →₀ ℕ) := fun i ↦ Finsupp.equivFunOnFinite.symm (fun j ↦ E i j)
  have hinj : Function.Injective rowExp := row_injective_of_isNonsingularExponent hE
  have hf_mon : f = ∑ i : σ, monomial (rowExp i) (c i) := by
    rw [hf]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [prod_X_pow_eq_monomial_fun, C_mul_monomial, mul_one]
  ext α; rw [mem_support_iff, hf_mon, coeff_sum, Finset.mem_image]
  constructor
  · intro hne; by_contra hnot
    refine hne (Finset.sum_eq_zero fun i _ ↦ ?_)
    rw [coeff_monomial]
    exact ite_eq_right_iff.mpr fun heq ↦ (hnot ⟨i, Finset.mem_univ i, heq⟩).elim
  · rintro ⟨i, -, rfl⟩
    rw [Finset.sum_eq_single i (fun k _ hki ↦ by
      rw [coeff_monomial]; exact ite_eq_right_iff.mpr fun heq ↦ (hki (hinj heq)).elim)
      (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
    simp [rowExp, hc i]

/-- An invertible singularity in $|\sigma|$ variables has exactly $|\sigma|$ monomials in its
support. -/
theorem support_card_eq_of_isInvertibleSingularity [Field K] {f : MvPolynomial σ K}
    (hf : IsInvertibleSingularity f) : f.support.card = Fintype.card σ := by
  obtain ⟨-, -, c, E, hc, hE, hform⟩ := hf
  rw [support_eq_image_rows_of_form hc hE hform,
    Finset.card_image_of_injective _ (row_injective_of_isNonsingularExponent hE), Finset.card_univ]

/-- For a weighted-homogeneous polynomial of positive degree $d$ presented by a nonsingular
exponent matrix $E$ with nonzero coefficients, the reduced weights $q_i = v_i / d$ coincide with
`Matrix.rationalWeight E`. -/
theorem reducedWeights_eq_rationalWeight_of_isInvertibleSingularity [Field K] {v : σ → ℕ} {d : ℕ}
    {f : MvPolynomial σ K} {c : σ → K} {E : Matrix σ σ ℕ} (hd : 0 < d)
    (hf_wh : f.IsWeightedHomogeneous v d) (hc : ∀ i, c i ≠ 0) (hE : E.IsNonsingularExponent)
    (hform : f = ∑ i : σ, C (c i) * ∏ j : σ, X j ^ E i j) :
    reducedWeights v d = Matrix.rationalWeight E := by
  have hsupp := support_eq_image_rows_of_form hc hE hform
  refine hE.eq_rationalWeight_of_sum_mul_eq_one fun i ↦ ?_
  let α : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j ↦ E i j)
  have hmem : α ∈ f.support := hsupp ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hwt : ∑ j : σ, E i j * v j = d := by
    have h := hf_wh (mem_support_iff.mp hmem)
    rw [Finsupp.weight_apply, Finsupp.sum] at h
    have hsub : ∑ j ∈ α.support, α j • v j = ∑ j : σ, α j * v j :=
      Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by
        simp [Finsupp.notMem_support_iff.mp hj]
    have heq : ∑ j : σ, α j * v j = ∑ j : σ, E i j * v j :=
      Finset.sum_congr rfl fun j _ ↦ by simp [α]
    rw [← heq, ← hsub]; exact h
  have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  calc
    ∑ j : σ, (E i j : ℚ) * reducedWeights v d j
      = (∑ j : σ, (E i j : ℚ) * (v j : ℚ)) / (d : ℚ) := by
          simp only [reducedWeights_apply, Finset.sum_div, mul_div_assoc]
    _ = (d : ℚ) / (d : ℚ) := by congr 1; exact_mod_cast hwt
    _ = 1 := div_self hdQ

end InvertibleSingularities

/-! ### 5. Maximal Diagonal Symmetry Group and Fixed-Locus Non-Degeneracy -/

section MaximalDiagonalSymmetries
variable {σ K : Type*}

/-- The maximal diagonal symmetry group $G_f \le (K^\times)^\sigma$ consisting of diagonal
scalings leaving $f \in K[x_\sigma]$ invariant under `MvPolynomial.rescale`. -/
def maximalDiagSymmetryGroup [CommSemiring K] (f : MvPolynomial σ K) : Subgroup (σ → Kˣ) where
  carrier := {g : σ → Kˣ | rescale (fun i ↦ (g i : K)) f = f}
  one_mem' := by
    change rescale (fun i ↦ ((1 : σ → Kˣ) i : K)) f = f
    have h1 : (fun i : σ ↦ ((1 : σ → Kˣ) i : K)) = 1 := funext fun _ ↦ rfl
    rw [h1, rescale_one, AlgHom.id_apply]
  mul_mem' {a b} ha hb := by
    change rescale (fun i ↦ ((a * b) i : K)) f = f
    have hmul : (fun i : σ ↦ ((a * b) i : K)) =
        (fun i ↦ (a i : K)) * (fun i ↦ (b i : K)) := funext fun i ↦ Units.val_mul (a i) (b i)
    rw [hmul, ← rescale_rescale, ha, hb]
  inv_mem' {a} ha := by
    change rescale (fun i ↦ ((a⁻¹) i : K)) f = f
    calc
      rescale (fun i ↦ ((a⁻¹) i : K)) f
        = rescale (fun i ↦ ((a⁻¹) i : K)) (rescale (fun i ↦ (a i : K)) f) := by rw [ha]
      _ = f := rescale_rescale_of_mul_eq_one (fun i ↦ Units.mul_inv (a i)) f

/-- Membership characterization for `maximalDiagSymmetryGroup`. -/
@[simp, grind =] theorem mem_maximalDiagSymmetryGroup_iff [CommSemiring K]
    {f : MvPolynomial σ K} {g : σ → Kˣ} :
    g ∈ maximalDiagSymmetryGroup f ↔ rescale (fun i ↦ (g i : K)) f = f := by rfl

/-- Every element $g \in G_f$ preserves evaluations of $f$ under diagonal coordinate scaling. -/
theorem eval_smul_eq_self_of_mem_maximalDiagSymmetryGroup [CommSemiring K]
    {f : MvPolynomial σ K} {g : σ → Kˣ} (hg : g ∈ maximalDiagSymmetryGroup f) (x : σ → K) :
    f.eval (fun i ↦ (g i : K) * x i) = f.eval x := by
  have haev := aeval_rescale (fun i ↦ (g i : K)) x f
  simp only [aeval_eq_eval, smul_eq_mul] at haev
  rw [← haev, mem_maximalDiagSymmetryGroup_iff.mp hg]

/-- Over an infinite integral domain, membership in `maximalDiagSymmetryGroup f` is equivalent to
invariance of all point evaluations $f(g_1 x_1, \dots) = f(x_1, \dots)$. -/
theorem mem_maximalDiagSymmetryGroup_iff_forall_eval [CommRing K] [IsDomain K] [Infinite K]
    {f : MvPolynomial σ K} {g : σ → Kˣ} :
    g ∈ maximalDiagSymmetryGroup f ↔ ∀ x : σ → K, f.eval (fun i ↦ (g i : K) * x i) = f.eval x := by
  refine ⟨eval_smul_eq_self_of_mem_maximalDiagSymmetryGroup, fun h ↦ ?_⟩
  rw [mem_maximalDiagSymmetryGroup_iff]
  refine MvPolynomial.funext fun x ↦ ?_
  have haev := aeval_rescale (fun i ↦ (g i : K)) x f
  simp only [aeval_eq_eval, smul_eq_mul] at haev; rw [haev, h x]

/-- Restriction of a non-degenerate polynomial $f$ to the fixed coordinate subspace of any diagonal
symmetry $g \in G_f$ remains non-degenerate at the origin. -/
theorem nonDegenerate_fixedLocus_of_mem_maximalDiagSymmetryGroup [Field K] {f : MvPolynomial σ K}
    (hf : f.IsNonDegenerateAtOrigin) {g : σ → Kˣ} (hg : g ∈ maximalDiagSymmetryGroup f) :
    (fixedLocusRestrict (fun i ↦ (g i : K)) f).IsNonDegenerateAtOrigin :=
  hf.fixedLocusRestrict (fun i ↦ (g i).ne_zero) (mem_maximalDiagSymmetryGroup_iff.mp hg)

/-- For any diagonal symmetry subgroup $G \le G_f$ of a non-degenerate polynomial $f$, the fixed
locus restriction $f^g$ is non-degenerate at the origin for every $g \in G$. -/
theorem nonDegenerate_fixedLocus_of_le_maximalDiagSymmetryGroup [Field K] {f : MvPolynomial σ K}
    (hf : f.IsNonDegenerateAtOrigin) {G : Subgroup (σ → Kˣ)}
    (hG : G ≤ maximalDiagSymmetryGroup f) {g : σ → Kˣ} (hg : g ∈ G) :
    (fixedLocusRestrict (fun i ↦ (g i : K)) f).IsNonDegenerateAtOrigin :=
  nonDegenerate_fixedLocus_of_mem_maximalDiagSymmetryGroup hf (hG hg)

end MaximalDiagonalSymmetries

/-! ### 6. Combinatorial Non-Degeneracy Criteria -/

section CombinatorialCriteria
variable {ι K : Type*}

/-- The monomial support of a weighted-homogeneous polynomial of degree $d$ lies in the weight-$d$
lattice slice. -/
theorem support_subset_weightedLattice_of_isWeightedHomogeneous [CommSemiring K] {v : ι → ℕ}
    {d : ℕ} {f : MvPolynomial ι K} (hf : f.IsWeightedHomogeneous v d) :
    (f.support : Set (ι →₀ ℕ)) ⊆ weightedLattice v d :=
  fun _ hα ↦ mem_weightedLattice_iff.mpr (hf (mem_support_iff.mp hα))

/-- Four-way equivalence of the combinatorial conditions `(C1)`, `(C1)'`, `(C2)`, and `(C2)'` for
any subset $R$ of the weight-$d$ lattice slice with $v_i < d$. -/
theorem hk_lemma_tfae [Fintype ι] {v : ι → ℕ} {d : ℕ} {R : Set (ι →₀ ℕ)}
    (hv : ∀ i, v i < d) (hR : R ⊆ weightedLattice v d) :
    List.TFAE [SatisfiesC1 R, SatisfiesC1Prime R, SatisfiesC2 R, SatisfiesC2Prime R] :=
  tfae_combinatorialConditions hv fun _ hα ↦ mem_weightedLattice_iff.mp (hR hα)

/-- Necessity of the combinatorial support conditions `(C1)`--`(C2)'` for any origin-non-degenerate
weighted-homogeneous polynomial with $v_i < d$ over an algebraically closed field. -/
theorem hk_thm_NDcy_necessity [Fintype ι] [Field K] [IsAlgClosed K] {v : ι → ℕ} {d : ℕ}
    {f : MvPolynomial ι K} (hv : ∀ i, v i < d) (hf_wh : f.IsWeightedHomogeneous v d)
    (hf_nd : f.IsNonDegenerateAtOrigin) :
    SatisfiesC1 (f.support : Set (ι →₀ ℕ)) ∧ SatisfiesC1Prime (f.support : Set (ι →₀ ℕ)) ∧
      SatisfiesC2 (f.support : Set (ι →₀ ℕ)) ∧ SatisfiesC2Prime (f.support : Set (ι →₀ ℕ)) := by
  have htfae := hk_lemma_tfae hv (support_subset_weightedLattice_of_isWeightedHomogeneous hf_wh)
  have hC1 := satisfiesC1_of_isNonDegenerateAtOrigin hf_nd
  have hC2 := satisfiesC2_of_isNonDegenerateAtOrigin hv hf_wh hf_nd
  exact ⟨hC1, (htfae.out 1 2).mp hC1, hC2, (htfae.out 1 4).mp hC1⟩

/-- Six-way equivalence between existence of a non-degenerate polynomial supported in $R$, generic
principal-Zariski-open non-degeneracy, and the four combinatorial conditions `(C1)`--`(C2)'`. -/
theorem hk_thm_NDcy_equivalence [Fintype ι] [Field K] [IsAlgClosed K] [CharZero K] {v : ι → ℕ}
    {d : ℕ} (hv : ∀ i, v i < d) {R : Finset (ι →₀ ℕ)}
    (hR : (R : Set (ι →₀ ℕ)) ⊆ weightedLattice v d) :
    List.TFAE
      [∃ c : R → K, (polyOfCoeff R c).IsNonDegenerateAtOrigin,
       ∃ H : MvPolynomial R K, H ≠ 0 ∧
         ∀ c : R → K, eval c H ≠ 0 → (polyOfCoeff R c).IsNonDegenerateAtOrigin,
       SatisfiesC1 (R : Set (ι →₀ ℕ)),
       SatisfiesC1Prime (R : Set (ι →₀ ℕ)),
       SatisfiesC2 (R : Set (ι →₀ ℕ)),
       SatisfiesC2Prime (R : Set (ι →₀ ℕ))] :=
  tfae_isNonDegenerateAtOrigin_polyOfCoeff hv fun _ hα ↦ mem_weightedLattice_iff.mp (hR hα)

/-- Under `(C1)` on a finite weight-$d$ exponent set $R$ with $v_i < d$ over a characteristic-zero
field, there exists a non-degenerate weighted-homogeneous polynomial whose support equals $R$. -/
theorem hk_thm_NDcy_fullSupport [Finite ι] [Field K] [CharZero K] {v : ι → ℕ} {d : ℕ}
    (hv : ∀ i, v i < d) {R : Finset (ι →₀ ℕ)} (hR : (R : Set (ι →₀ ℕ)) ⊆ weightedLattice v d)
    (hC1 : SatisfiesC1 (R : Set (ι →₀ ℕ))) :
    ∃ f : MvPolynomial ι K,
      f.IsWeightedHomogeneous v d ∧ f.support = R ∧ f.IsNonDegenerateAtOrigin := by
  have hR' : ∀ α ∈ R, Finsupp.weight v α = d := fun _ hα ↦ mem_weightedLattice_iff.mp (hR hα)
  obtain ⟨c, hc_ne, hc_nd⟩ :=
    exists_forall_ne_zero_isNonDegenerateAtOrigin_of_satisfiesC1 (K := K) hv hR' hC1
  exact ⟨polyOfCoeff R c, isWeightedHomogeneous_polyOfCoeff hR' c,
    support_polyOfCoeff_eq_of_forall_ne_zero hc_ne, hc_nd⟩

/-- Direct polynomial-existence form of the combinatorial criterion: a non-degenerate
weighted-homogeneous polynomial with support contained in $R$ exists iff $R$ satisfies `(C1)`. -/
theorem hk_thm_NDcy_exists_support_subset_iff [Finite ι] [Field K] [IsAlgClosed K] [CharZero K]
    {v : ι → ℕ} {d : ℕ} (hv : ∀ i, v i < d) {R : Finset (ι →₀ ℕ)}
    (hR : (R : Set (ι →₀ ℕ)) ⊆ weightedLattice v d) :
    (∃ f : MvPolynomial ι K,
      f.IsWeightedHomogeneous v d ∧ f.support ⊆ R ∧ f.IsNonDegenerateAtOrigin) ↔
      SatisfiesC1 (R : Set (ι →₀ ℕ)) := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨fun ⟨f, _, hsub, hnd⟩ ↦ ?_, fun hC1 ↦ ?_⟩
  · have hf_eq : polyOfCoeff R (fun α ↦ f.coeff α.1) = f := by
      ext β; rw [coeff_polyOfCoeff]
      by_cases hβ : β ∈ R
      · simp [hβ]
      · simp only [hβ, ↓reduceDIte]
        exact (notMem_support_iff.mp fun hfβ ↦ hβ (hsub hfβ)).symm
    have h13 : (∃ c : R → K, (polyOfCoeff R c).IsNonDegenerateAtOrigin) ↔
        SatisfiesC1 (R : Set (ι →₀ ℕ)) := (hk_thm_NDcy_equivalence (K := K) hv hR).out 1 3
    exact h13.mp ⟨fun α ↦ f.coeff α.1, hf_eq.symm ▸ hnd⟩
  · obtain ⟨f, hf_wh, hf_supp, hf_nd⟩ := hk_thm_NDcy_fullSupport (K := K) hv hR hC1
    exact ⟨f, hf_wh, hf_supp.subset, hf_nd⟩

end CombinatorialCriteria

/-! ### 7. Concrete Non-Vacuity Witness on the Planar Cusp $x_1^3 + x_2^2$ -/

section ConcreteWitness

/-- The planar cusp polynomial $x_0^3 + x_1^2 \in K[x_0, x_1]$. -/
noncomputable def cuspPoly (K : Type*) [CommSemiring K] : MvPolynomial (Fin 2) K :=
  cuspWitnessPoly K
/-- Definitional expansion of `cuspPoly`. -/
theorem cuspPoly_def (K : Type*) [CommSemiring K] : cuspPoly K = X 0 ^ 3 + X 1 ^ 2 := by
  rw [cuspPoly, cuspWitnessPoly_def]

/-- The diagonal involution $(x_0, x_1) \mapsto (x_0, -x_1)$ in $(K^\times)^2$. -/
def cuspDiagSymm (K : Type*) [CommRing K] : Fin 2 → Kˣ := ![1, -1]
/-- First coordinate of `cuspDiagSymm`. -/
@[simp, grind =] theorem cuspDiagSymm_apply_zero (K : Type*) [CommRing K] :
    cuspDiagSymm K 0 = 1 := by rfl
/-- Second coordinate of `cuspDiagSymm`. -/
@[simp, grind =] theorem cuspDiagSymm_apply_one (K : Type*) [CommRing K] :
    cuspDiagSymm K 1 = -1 := by rfl

private lemma noMixedQuadraticTerm_cuspPoly (K : Type*) [CommSemiring K] :
    NoMixedQuadraticTerm (cuspPoly K) := by
  intro i j hij hmem
  rw [cuspPoly_def, mem_support_iff] at hmem
  have h0 : Finsupp.single (0 : Fin 2) 3 ≠ Finsupp.single i 1 + Finsupp.single j 1 := fun h ↦ by
    have hv := congrArg (fun α : Fin 2 →₀ ℕ ↦ α 0) h
    fin_cases i <;> fin_cases j <;> simp at hij hv
  have h1 : Finsupp.single (1 : Fin 2) 2 ≠ Finsupp.single i 1 + Finsupp.single j 1 := fun h ↦ by
    have hv := congrArg (fun α : Fin 2 →₀ ℕ ↦ α 1) h
    fin_cases i <;> fin_cases j <;> simp at hij hv
  simp [coeff_X_pow, h0, h1] at hmem

private lemma isInvertibleSingularity_cuspPoly (K : Type*) [Field K] [CharZero K] :
    IsInvertibleSingularity (cuspPoly K) := by
  refine ⟨isNonDegenerateAtOrigin_cuspWitnessPoly K,
    ⟨![2, 3], 6, by decide, fun i ↦ by fin_cases i <;> decide,
      isWeightedHomogeneous_cuspWitnessPoly K⟩,
    fun _ ↦ 1, Matrix.diagonal ![3, 2], fun _ ↦ one_ne_zero, ?_, ?_⟩
  · rw [Matrix.isNonsingularExponent_diagonal_iff]; intro i; fin_cases i <;> decide
  · rw [cuspPoly_def, Fin.sum_univ_two]; simp [Fin.prod_univ_two]

private lemma cuspDiagSymm_mem_maximalDiagSymmetryGroup (K : Type*) [CommRing K] :
    cuspDiagSymm K ∈ maximalDiagSymmetryGroup (cuspPoly K) := by
  rw [mem_maximalDiagSymmetryGroup_iff, cuspPoly_def, map_add, map_pow, map_pow,
    rescale_X, rescale_X, cuspDiagSymm_apply_zero, cuspDiagSymm_apply_one]
  simp

/-- Joint non-vacuity witness on `cuspPoly K` over any algebraically closed field of characteristic
zero: weighted homogeneity, absence of mixed quadratic terms, origin non-degeneracy, finite Milnor
number, invertibility, reduced weight bound $q_i \le 1/2$, and a nontrivial diagonal symmetry
preserving non-degeneracy on its fixed locus. -/
theorem witness_cusp_and_diagSymm (K : Type*) [Field K] [IsAlgClosed K] [CharZero K] :
    (cuspPoly K).IsWeightedHomogeneous ![2, 3] 6 ∧
      NoMixedQuadraticTerm (cuspPoly K) ∧
      (cuspPoly K).IsNonDegenerateAtOrigin ∧
      HasFiniteMilnorNumber (cuspPoly K) ∧
      IsInvertibleSingularity (cuspPoly K) ∧
      (∀ i : Fin 2, reducedWeights ![2, 3] 6 i ≤ 1 / 2) ∧
      cuspDiagSymm K ≠ 1 ∧
      cuspDiagSymm K ∈ maximalDiagSymmetryGroup (cuspPoly K) ∧
      (fixedLocusRestrict
        (fun i ↦ (cuspDiagSymm K i : K)) (cuspPoly K)).IsNonDegenerateAtOrigin := by
  have hwh := isWeightedHomogeneous_cuspWitnessPoly K
  have hnomix := noMixedQuadraticTerm_cuspPoly K
  have hnd := isNonDegenerateAtOrigin_cuspWitnessPoly K
  have hv_lt : ∀ i : Fin 2, (![2, 3] : Fin 2 → ℕ) i < 6 := fun i ↦ by fin_cases i <;> decide
  have hne : cuspDiagSymm K ≠ 1 := fun h ↦ by
    have h1 : ((-1 : Kˣ) : K) = ((1 : Kˣ) : K) := congrArg (fun g : Fin 2 → Kˣ ↦ (g 1 : K)) h
    norm_num at h1
  have hmem := cuspDiagSymm_mem_maximalDiagSymmetryGroup K
  exact ⟨hwh, hnomix, hnd, IsNonDegenerateAtOrigin.hasFiniteMilnorNumber hnd,
    isInvertibleSingularity_cuspPoly K,
    reducedWeight_le_half_of_isNonDegenerateAtOrigin hv_lt hwh hnd hnomix,
    hne, hmem, nonDegenerate_fixedLocus_of_mem_maximalDiagSymmetryGroup hnd hmem⟩

/-- Specialization of `witness_cusp_and_diagSymm` to $\mathbb{C}$. -/
theorem witness_cusp_and_diagSymm_complex :
    (cuspPoly ℂ).IsWeightedHomogeneous ![2, 3] 6 ∧
      NoMixedQuadraticTerm (cuspPoly ℂ) ∧
      (cuspPoly ℂ).IsNonDegenerateAtOrigin ∧
      HasFiniteMilnorNumber (cuspPoly ℂ) ∧
      IsInvertibleSingularity (cuspPoly ℂ) ∧
      (∀ i : Fin 2, reducedWeights ![2, 3] 6 i ≤ 1 / 2) ∧
      cuspDiagSymm ℂ ≠ 1 ∧
      cuspDiagSymm ℂ ∈ maximalDiagSymmetryGroup (cuspPoly ℂ) ∧
      (fixedLocusRestrict
        (fun i ↦ (cuspDiagSymm ℂ i : ℂ)) (cuspPoly ℂ)).IsNonDegenerateAtOrigin :=
  witness_cusp_and_diagSymm ℂ

end ConcreteWitness

end Papers.arxiv_2405_17091
