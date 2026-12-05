module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Slapar, "Polynomial convexity with
   degree bounds", arXiv:2403.14529, https://arxiv.org/abs/2403.14529. Original paper copyright
   (c) 2024 the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Geometry.RealAlgebraic.AlgebraicSet
public import PaperLib.AlgebraicTopology.ConfigurationSpace.Unordered
public import PaperLib.Topology.Constructions.Sym.Configuration
public import Papers.arxiv_2403_14529.PointsTriangles
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Dimension.Basic

import PaperLib.Geometry.Polygon.SignedArea
import PaperLib.Topology.Constructions.Sym.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Section 3 (Part 5): Configuration Spaces and Erratum 3 Counterexamples

Formalization of the configuration-space setup and Erratum 3 counterexamples in Section 3 of
Marko Slapar, *"Polynomial convexity with degree bounds"* (`arXiv:2403.14529v1`, lines 492–497):
* **Symmetric powers, configuration spaces, and the Vieta homeomorphism (`main.tex:492–495`)**:
  - `Papers.arxiv_2403_14529.symToPoly`: Vieta polynomial
    $s \mapsto \prod_{a \in s} (X - a)$ on `Sym ℂ (n + 1)`.
  - `Papers.arxiv_2403_14529.symHomeomorphFin`: the coefficient homeomorphism
    `Sym ℂ (n + 1) ≃ₜ (Fin (n + 1) → ℂ)` proved via complex splitting and Cauchy's root bound
    (`IsProperMap`).
  - `Papers.arxiv_2403_14529.symSupport`, `nonConvexSymSet`, and
    `nonConvexSymSet_subset_configSet`: non-collision-free tuples have at most $n$ distinct points
    and are $n$-polynomially convex, so `nonConvexSymSet n ⊆ Sym.configSet ℂ (n + 1)`.
* **Erratum 3a (`n = 2`) and Erratum 3b (`n = 3`) counterexamples (`main.tex:496–497`)**:
  - `not_isOpen_isPolynomiallyConvexDeg₁_two_configSet`,
    `not_isClosed_not_isPolynomiallyConvexDeg₁_two_configSet`, and `nonConvexSymSet 2` /
    `UnorderedConfigurationSpace` variants: the right triangle $\{0, 1, i\}$ is $2$-convex, yet
    arbitrarily close acute triangles $\{0, 1, \delta + i\}$ ($\delta > 0$) are not.
  - `semialgebraicDim_nonConvex_three`: in $\mathbb{R}^6$, the non-$2$-convex $3$-point locus is
    an open, full-dimensional semialgebraic subset of dimension $6$, not a closed real algebraic
    subset.
  - `not_isOpen_isPolynomiallyConvexDeg₁_three_configSet`,
    `not_isClosed_not_isPolynomiallyConvexDeg₁_three_configSet`, and
    `not_isClosed_nonConvexSymSet_three`: $\{1, i, -1, -t i\}$ fails $3$-convexity for
    $t \in (\sqrt{2}-1, 1)$ while converging to the $3$-convex limit $t = \sqrt{2} - 1$.
  - `not_isAlgebraicSet_vieta_nonConvexSymSet_two`,
    `not_isAlgebraicSet_vieta_nonConvexSymSet_three`, and `refute_realAlgebraic_nonConvexSymSet`:
    via `symHomeomorphFin`, `nonConvexSymSet n` is not `MvPolynomial.IsAlgebraicSet ℝ` for
    $n = 2, 3$.

## Source correspondence

In `main.tex` (Section 3, `arXiv:2403.14529v1`):
* Configuration space and Vieta isomorphism (`main.tex:492–495`):
  `Papers.arxiv_2403_14529.symToPoly`, `symPolyCoeff`, `symHomeomorphFin`, `symSupport`,
  `nonConvexSymSet`, `nonConvexSymSet_subset_configSet`.
* Openness, closed-complement, and real-algebraic refutations (`main.tex:496–497`):
  `not_isOpen_isPolynomiallyConvexDeg₁_two_configSet`,
  `not_isClosed_not_isPolynomiallyConvexDeg₁_two_configSet`,
  `not_isOpen_isPolynomiallyConvexDeg₁_two_unorderedConfig`,
  `not_isClosed_not_isPolynomiallyConvexDeg₁_two_unorderedConfig`,
  `semialgebraicDim_nonConvex_three`,
  `not_isOpen_isPolynomiallyConvexDeg₁_three_configSet`,
  `not_isClosed_not_isPolynomiallyConvexDeg₁_three_configSet`,
  `not_isOpen_isPolynomiallyConvexDeg₁_three_unorderedConfig`,
  `not_isClosed_not_isPolynomiallyConvexDeg₁_three_unorderedConfig`,
  `not_isClosed_nonConvexSymSet_two`, `not_isClosed_nonConvexSymSet_three`,
  `not_isAlgebraicSet_vieta_nonConvexSymSet_two`,
  `not_isAlgebraicSet_vieta_nonConvexSymSet_three`,
  `refute_openness_isPolynomiallyConvexDegOne_configSet`,
  `refute_closedness_not_isPolynomiallyConvexDegOne_configSet`,
  `refute_closedness_nonConvexSymSet`, `refute_realAlgebraic_nonConvexSymSet`.

## Formalization Notes

In `arXiv:2403.14529v1`, the proposition at `main.tex:496–497` states without qualification that
for every $n > 1$, the set of $n$-polynomially convex configurations in $C_{n+1}$ (respectively
$\mathrm{UConf}_{n+1}(\mathbb{C})$) is the complement of an $(n + 4)$-dimensional real algebraic
subset (respectively open, and the complement of an $(n + 4)$-dimensional real algebraic
submanifold). In fact, the non-$n$-polynomially convex locus is defined by *both* the equations
$\mathrm{Im}(D_k / D_0) = 0$ and the strict inequalities $\mathrm{Re}(D_k / D_0) > 0$, so it is
semialgebraic and locally closed (an embedded submanifold of dimension $n + 4$) rather than a
closed real algebraic subset:
* For $n = 2$, $n$-polynomial convexity of $3$ points holds iff the triangle is degenerate, right,
  or obtuse (`Papers.arxiv_2403_14529.isPolynomiallyConvexDeg₁_two_three_points_iff`), so the
  non-$2$-convex locus is an *open* $6$-dimensional semialgebraic subset of $\mathbb{R}^6$, and
  the right-triangle boundary point $\{0, 1, i\}$ shows the $2$-convex locus is not open and its
  complement is neither closed nor a real algebraic subset.
* For $n = 3$, the family $\{1, i, -1, -t i\}$ fails to be $3$-polynomially convex for
  $t \in (\sqrt{2} - 1, 1)$ (with extra hull point $\frac{t - 1}{t + 1} i$), while at
  $t = \sqrt{2} - 1$ the extra point hits $-t i$ and the configuration becomes $3$-polynomially
  convex, so the $3$-convex locus is again not open and its complement is neither closed nor a
  real algebraic subset.
See `README.md#formalization-notes` and `ConfigurationSemialgebraic.lean` for the repaired
positive theorem.
-/

public section

namespace Papers.arxiv_2403_14529

open Complex EuclideanGeometry InnerProductGeometry PaperLib Polynomial Set Topology
open scoped EuclideanGeometry Polynomial Real RealInnerProductSpace Topology

attribute [local instance] Complex.finrank_real_complex_fact

/-! ### Section 3.8: Configuration Spaces and the Vieta Homeomorphism -/

/-- The monic complex polynomial of degree $n + 1$ whose multiset of roots is $s : \mathrm{Sym}\,
\mathbb{C}\,(n + 1)$ (`main.tex:494–495`). -/
@[expose] noncomputable def symToPoly {n : ℕ} (s : Sym ℂ (n + 1)) : ℂ[X] :=
  ((s : Multiset ℂ).map fun a ↦ Polynomial.X - Polynomial.C a).prod

theorem symToPoly_def {n : ℕ} (s : Sym ℂ (n + 1)) :
    symToPoly s = ((s : Multiset ℂ).map fun a ↦ Polynomial.X - Polynomial.C a).prod :=
  rfl

private lemma list_ofFn_map_prod {M : Type*} [CommMonoid M] :
    ∀ {m : ℕ} (f : ℂ → M) (h : Fin m → ℂ),
      ((List.ofFn h).map f).prod = ∏ i : Fin m, f (h i)
  | 0, _, _ => by simp
  | _ + 1, f, h => by
    rw [List.ofFn_succ, List.map_cons, List.prod_cons, Fin.prod_univ_succ,
      list_ofFn_map_prod f (fun i ↦ h i.succ)]

theorem symToPoly_ofFn {n : ℕ} (f : Fin (n + 1) → ℂ) :
    symToPoly (Sym.ofFn f) = ∏ i : Fin (n + 1), (Polynomial.X - Polynomial.C (f i)) := by
  rw [symToPoly_def, Sym.coe_ofFn, Multiset.map_coe, Multiset.prod_coe]
  exact list_ofFn_map_prod (fun a ↦ Polynomial.X - Polynomial.C a) f

theorem symToPoly_monic {n : ℕ} (s : Sym ℂ (n + 1)) : (symToPoly s).Monic := by
  rw [symToPoly_def]
  exact Polynomial.monic_multisetProd_X_sub_C _

theorem symToPoly_ne_zero {n : ℕ} (s : Sym ℂ (n + 1)) : symToPoly s ≠ 0 :=
  (symToPoly_monic s).ne_zero

theorem symToPoly_roots {n : ℕ} (s : Sym ℂ (n + 1)) :
    (symToPoly s).roots = (s : Multiset ℂ) := by
  rw [symToPoly_def]
  exact Polynomial.roots_multiset_prod_X_sub_C _

theorem symToPoly_natDegree {n : ℕ} (s : Sym ℂ (n + 1)) :
    (symToPoly s).natDegree = n + 1 := by
  have hsp : (symToPoly s).Splits := by
    rw [Polynomial.splits_iff_exists_multiset]
    refine ⟨(s : Multiset ℂ), ?_⟩
    rw [(symToPoly_monic s).leadingCoeff, map_one, one_mul, symToPoly_def]
  rw [hsp.natDegree_eq_card_roots, symToPoly_roots]
  exact s.2

theorem symToPoly_injective (n : ℕ) : Function.Injective (symToPoly (n := n)) := by
  intro s t hst
  apply Sym.coe_injective
  rw [← symToPoly_roots s, ← symToPoly_roots t, hst]

/-- The $k$-th Vieta coefficient ($0 \le k \le n$) of the monic polynomial `symToPoly s`. -/
@[expose] noncomputable def symPolyCoeff (n : ℕ) (s : Sym ℂ (n + 1)) (k : Fin (n + 1)) : ℂ :=
  (symToPoly s).coeff k

theorem symPolyCoeff_def (n : ℕ) (s : Sym ℂ (n + 1)) (k : Fin (n + 1)) :
    symPolyCoeff n s k = (symToPoly s).coeff k :=
  rfl

@[simp, grind =]
theorem symPolyCoeff_apply (n : ℕ) (s : Sym ℂ (n + 1)) (k : Fin (n + 1)) :
    symPolyCoeff n s k = (symToPoly s).coeff k :=
  rfl

theorem symPolyCoeff_bijective (n : ℕ) : Function.Bijective (symPolyCoeff n) := by
  constructor
  · intro s t hst
    apply symToPoly_injective n
    ext m
    rcases lt_trichotomy m (n + 1) with hm | rfl | hm
    · exact congrFun hst ⟨m, hm⟩
    · have hs := (symToPoly_monic s).leadingCoeff
      have ht := (symToPoly_monic t).leadingCoeff
      rw [Polynomial.leadingCoeff, symToPoly_natDegree] at hs ht
      exact hs.trans ht.symm
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [symToPoly_natDegree]; exact hm),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [symToPoly_natDegree]; exact hm)]
  · intro c
    let Q : ℂ[X] := ∑ k : Fin (n + 1), Polynomial.C (c k) * Polynomial.X ^ (k : ℕ)
    have hQ_deg : Q.degree < ((n + 1 : ℕ) : WithBot ℕ) := by
      refine (Polynomial.degree_sum_le _ _).trans_lt ?_
      exact (Finset.sup_lt_iff (WithBot.bot_lt_coe (n + 1))).mpr fun k _ ↦
        (Polynomial.degree_C_mul_X_pow_le (k : ℕ) (c k)).trans_lt
          (WithBot.coe_lt_coe.mpr k.isLt)
    let P : ℂ[X] := Polynomial.X ^ (n + 1) + Q
    have hP_monic : P.Monic := Polynomial.monic_X_pow_add hQ_deg
    have hP_deg : P.natDegree = n + 1 := by
      have hX : (Polynomial.X ^ (n + 1) : ℂ[X]).degree = ((n + 1 : ℕ) : WithBot ℕ) :=
        Polynomial.degree_X_pow (n + 1)
      have hdeg : P.degree = ((n + 1 : ℕ) : WithBot ℕ) := by
        rw [← hX]
        exact Polynomial.degree_add_eq_left_of_degree_lt (hX.symm ▸ hQ_deg)
      rw [Polynomial.degree_eq_natDegree hP_monic.ne_zero] at hdeg
      exact WithBot.coe_injective hdeg
    have hP_splits : P.Splits := IsAlgClosed.splits P
    have hcard : P.roots.card = n + 1 := by
      rw [← hP_deg]
      exact hP_splits.natDegree_eq_card_roots.symm
    refine ⟨Sym.mk P.roots hcard, funext fun k ↦ ?_⟩
    have hpoly_eq : symToPoly (Sym.mk P.roots hcard) = P := by
      rw [symToPoly_def]
      exact (hP_splits.eq_prod_roots_of_monic hP_monic).symm
    rw [symPolyCoeff_apply, hpoly_eq]
    have hX_coeff : (Polynomial.X ^ (n + 1) : ℂ[X]).coeff (k : ℕ) = 0 := by
      rw [Polynomial.coeff_X_pow]
      exact ite_eq_right_iff.mpr fun hk ↦ (k.isLt.ne hk).elim
    rw [Polynomial.coeff_add, hX_coeff, zero_add]
    have hQ_coeff : Q.coeff (k : ℕ) =
        ∑ j : Fin (n + 1), (Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)).coeff (k : ℕ) := by
      change (Polynomial.lcoeff ℂ (k : ℕ)) Q = _
      simp only [Q, map_sum, Polynomial.lcoeff_apply]
    rw [hQ_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      have hne : (j : ℕ) ≠ (k : ℕ) := fun h ↦ hjk (Fin.ext h)
      split_ifs with h
      · exfalso; exact hne (by omega)
      · rfl
    · intro hk
      exact (hk (Finset.mem_univ k)).elim

private lemma continuous_prod_X_sub_C_coeff (n : ℕ) (S : Finset (Fin (n + 1))) :
    ∀ m : ℕ, Continuous (fun f : Fin (n + 1) → ℂ ↦
      (∏ i ∈ S, (Polynomial.X - Polynomial.C (f i))).coeff m) := by
  classical
  refine Finset.induction_on S ?_ ?_
  · intro m
    simp only [Finset.prod_empty]
    exact continuous_const
  · intro a S ha ih m
    have hstep : (fun f : Fin (n + 1) → ℂ ↦
        (∏ i ∈ insert a S, (Polynomial.X - Polynomial.C (f i))).coeff m) =
        fun f ↦ ((Polynomial.X - Polynomial.C (f a)) *
          ∏ i ∈ S, (Polynomial.X - Polynomial.C (f i))).coeff m := by
      funext f
      rw [Finset.prod_insert ha]
    rw [hstep]
    cases m with
    | zero =>
      have h0 : (fun f : Fin (n + 1) → ℂ ↦
          ((Polynomial.X - Polynomial.C (f a)) *
            ∏ i ∈ S, (Polynomial.X - Polynomial.C (f i))).coeff 0) =
          fun f ↦ -(f a * (∏ i ∈ S, (Polynomial.X - Polynomial.C (f i))).coeff 0) := by
        funext f
        rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero, zero_sub,
          Polynomial.coeff_C_mul]
      rw [h0]
      exact ((continuous_apply a).mul (ih 0)).neg
    | succ m =>
      have hs : (fun f : Fin (n + 1) → ℂ ↦
          ((Polynomial.X - Polynomial.C (f a)) *
            ∏ i ∈ S, (Polynomial.X - Polynomial.C (f i))).coeff (m + 1)) =
          fun f ↦ (∏ i ∈ S, (Polynomial.X - Polynomial.C (f i))).coeff m -
            f a * (∏ i ∈ S, (Polynomial.X - Polynomial.C (f i))).coeff (m + 1) := by
        funext f
        rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
      rw [hs]
      exact (ih m).sub ((continuous_apply a).mul (ih (m + 1)))

theorem continuous_symPolyCoeff (n : ℕ) : Continuous (symPolyCoeff n) := by
  rw [Sym.continuous_iff_comp_ofFn]
  refine continuous_pi fun k ↦ ?_
  have heq : (fun f : Fin (n + 1) → ℂ ↦ symPolyCoeff n (Sym.ofFn f) k) =
      fun f ↦ (∏ i : Fin (n + 1), (Polynomial.X - Polynomial.C (f i))).coeff k := by
    funext f
    rw [symPolyCoeff_apply, symToPoly_ofFn]
  change Continuous fun f ↦ symPolyCoeff n (Sym.ofFn f) k
  rw [heq]
  exact continuous_prod_X_sub_C_coeff n Finset.univ k

theorem isProperMap_symPolyCoeff (n : ℕ) : IsProperMap (symPolyCoeff n) := by
  have hcomp_proper : IsProperMap (symPolyCoeff n ∘ Sym.ofFn) := by
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨(continuous_symPolyCoeff n).comp Sym.continuous_ofFn, fun K hK ↦ ?_⟩
    obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall (0 : Fin (n + 1) → ℂ)
    let B : ℝ := max R 0
    have hB_nn : 0 ≤ B := le_max_right R 0
    refine Metric.isCompact_of_isClosed_isBounded
      (hK.isClosed.preimage ((continuous_symPolyCoeff n).comp Sym.continuous_ofFn)) ?_
    rw [isBounded_iff_forall_norm_le]
    refine ⟨B + 1, fun f hf ↦ ?_⟩
    have hc_norm : ‖symPolyCoeff n (Sym.ofFn f)‖ ≤ B := by
      have hmem : symPolyCoeff n (Sym.ofFn f) ∈ Metric.closedBall (0 : Fin (n + 1) → ℂ) R :=
        hKR hf
      rw [mem_closedBall_zero_iff] at hmem
      exact hmem.trans (le_max_left R 0)
    let P : ℂ[X] := symToPoly (Sym.ofFn f)
    have hP_monic : P.Monic := symToPoly_monic _
    have hP_deg : P.natDegree = n + 1 := symToPoly_natDegree _
    have hcauchy : P.cauchyBound ≤ B.toNNReal + 1 := by
      rw [Polynomial.cauchyBound, hP_monic.leadingCoeff, nnNorm_one, div_one]
      refine add_le_add_left (Finset.sup_le fun m hm ↦ ?_) 1
      rw [Finset.mem_range, hP_deg] at hm
      have hk : ‖P.coeff m‖ ≤ B :=
        (norm_le_pi_norm (symPolyCoeff n (Sym.ofFn f)) ⟨m, hm⟩).trans hc_norm
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal B hB_nn]
      exact hk
    rw [pi_norm_le_iff_of_nonneg (by linarith)]
    intro i
    have hroot : P.IsRoot (f i) := by
      rw [← Polynomial.mem_roots (symToPoly_ne_zero _), symToPoly_roots]
      exact Sym.mem_ofFn.mpr ⟨i, rfl⟩
    have hlt : ‖f i‖₊ < P.cauchyBound :=
      hroot.norm_lt_cauchyBound (symToPoly_ne_zero _)
    have hle_nn : ‖f i‖₊ ≤ B.toNNReal + 1 := hlt.le.trans hcauchy
    have hle_r : (‖f i‖₊ : ℝ) ≤ ((B.toNNReal + 1 : NNReal) : ℝ) := hle_nn
    rw [coe_nnNorm, NNReal.coe_add, NNReal.coe_one, Real.coe_toNNReal B hB_nn] at hle_r
    exact hle_r
  exact isProperMap_of_comp_of_surj Sym.continuous_ofFn (continuous_symPolyCoeff n)
    hcomp_proper Sym.ofFn_surjective

/-- The Vieta homeomorphism $\mathrm{Sym}^{n+1}(\mathbb{C}) \simeq_t \mathbb{C}^{n+1}$ sending an
unordered $(n + 1)$-tuple to the $n + 1$ non-leading coefficients of $\prod_{j=0}^n (X - z_j)$
(`main.tex:494–495`). -/
@[expose] noncomputable def symHomeomorphFin (n : ℕ) : Sym ℂ (n + 1) ≃ₜ (Fin (n + 1) → ℂ) :=
  let e : Sym ℂ (n + 1) ≃ (Fin (n + 1) → ℂ) :=
    Equiv.ofBijective (symPolyCoeff n) (symPolyCoeff_bijective n)
  have he_coe : (e : Sym ℂ (n + 1) → (Fin (n + 1) → ℂ)) = symPolyCoeff n := rfl
  have hopen : IsOpenMap e := fun U hU ↦ by
    rw [← isClosed_compl_iff, ← e.image_compl, he_coe]
    exact (isProperMap_symPolyCoeff n).isClosedMap _ hU.isClosed_compl
  e.toHomeomorphOfContinuousOpen (by rw [he_coe]; exact continuous_symPolyCoeff n) hopen

theorem symHomeomorphFin_def (n : ℕ) :
    (symHomeomorphFin n : Sym ℂ (n + 1) → (Fin (n + 1) → ℂ)) = symPolyCoeff n :=
  rfl

@[simp, grind =]
theorem symHomeomorphFin_apply (n : ℕ) (s : Sym ℂ (n + 1)) :
    symHomeomorphFin n s = symPolyCoeff n s :=
  rfl

/-- Underlying finite set of points in $\mathbb{C}$ of an unordered tuple `s : Sym ℂ (n + 1)`. -/
@[expose] def symSupport {n : ℕ} (s : Sym ℂ (n + 1)) : Set ℂ :=
  {z : ℂ | z ∈ s}

theorem symSupport_def {n : ℕ} (s : Sym ℂ (n + 1)) :
    symSupport s = {z : ℂ | z ∈ s} :=
  rfl

@[simp, grind =]
theorem mem_symSupport {n : ℕ} {s : Sym ℂ (n + 1)} {z : ℂ} :
    z ∈ symSupport s ↔ z ∈ s :=
  Iff.rfl

@[simp, grind =]
theorem symSupport_ofFn {n : ℕ} (f : Fin (n + 1) → ℂ) :
    symSupport (Sym.ofFn f) = Set.range f := by
  ext z
  simp [symSupport_def, Sym.mem_ofFn]

@[simp, grind =]
theorem symSupport_finHomeomorphSymConfigSet {n : ℕ}
    (c : Topology.UnorderedConfigurationSpace ℂ (Fin (n + 1))) :
    symSupport
        ((Topology.UnorderedConfigurationSpace.finHomeomorphSymConfigSet ℂ (n + 1) c :
          Sym.configSet ℂ (n + 1)) : Sym ℂ (n + 1)) =
      c.support := by
  ext z
  rw [mem_symSupport,
    Topology.UnorderedConfigurationSpace.mem_coe_finHomeomorphSymConfigSet_iff]

/-- The non-$n$-polynomially convex locus in $C_{n+1} = \mathrm{Sym}^{n+1}(\mathbb{C})$
(`main.tex:492–497`). -/
@[expose] def nonConvexSymSet (n : ℕ) : Set (Sym ℂ (n + 1)) :=
  {c : Sym ℂ (n + 1) | ¬ IsPolynomiallyConvexDeg₁ (n : ℕ∞) (symSupport c)}

theorem nonConvexSymSet_def (n : ℕ) :
    nonConvexSymSet n =
      {c : Sym ℂ (n + 1) | ¬ IsPolynomiallyConvexDeg₁ (n : ℕ∞) (symSupport c)} :=
  rfl

@[simp, grind =]
theorem mem_nonConvexSymSet_iff {n : ℕ} {c : Sym ℂ (n + 1)} :
    c ∈ nonConvexSymSet n ↔ ¬ IsPolynomiallyConvexDeg₁ (n : ℕ∞) (symSupport c) :=
  Iff.rfl

theorem finite_symSupport {n : ℕ} (c : Sym ℂ (n + 1)) : (symSupport c).Finite := by
  obtain ⟨f, rfl⟩ := Sym.ofFn_surjective c
  rw [symSupport_ofFn]
  exact Set.finite_range f

theorem ncard_symSupport_eq_distinctCard {n : ℕ} (c : Sym ℂ (n + 1)) :
    (symSupport c).ncard = c.distinctCard := by
  rw [Set.ncard_def, Sym.distinctCard_def]
  rfl

/-- Any non-collision-free unordered $(n + 1)$-tuple in $\mathrm{Sym}^{n+1}(\mathbb{C})$ has at
most $n$ distinct points and is therefore $n$-polynomially convex (`main.tex:303–306`). -/
theorem isPolynomiallyConvexDeg₁_of_not_mem_configSet {n : ℕ} {c : Sym ℂ (n + 1)}
    (hc : c ∉ Sym.configSet ℂ (n + 1)) :
    IsPolynomiallyConvexDeg₁ (n : ℕ∞) (symSupport c) := by
  rw [Sym.mem_configSet, Sym.isCollisionFree_iff_distinctCard_eq] at hc
  have hle : c.distinctCard ≤ n := by
    have h := Sym.distinctCard_le c
    omega
  rw [← ncard_symSupport_eq_distinctCard] at hle
  exact isPolynomiallyConvexDeg₁_of_finite_ncard_le (finite_symSupport c) hle

/-- Every non-$n$-polynomially convex unordered $(n + 1)$-tuple lies in the collision-free
configuration locus `Sym.configSet ℂ (n + 1)`. -/
theorem nonConvexSymSet_subset_configSet (n : ℕ) :
    nonConvexSymSet n ⊆ Sym.configSet ℂ (n + 1) := by
  intro c hc
  by_contra hnot
  exact hc (isPolynomiallyConvexDeg₁_of_not_mem_configSet hnot)

theorem preimage_val_nonConvexSymSet (n : ℕ) :
    (Subtype.val : ↥(Sym.configSet ℂ (n + 1)) → Sym ℂ (n + 1)) ⁻¹' nonConvexSymSet n =
      {c : ↥(Sym.configSet ℂ (n + 1)) |
        ¬ IsPolynomiallyConvexDeg₁ (n : ℕ∞) (symSupport (c : Sym ℂ (n + 1)))} :=
  rfl

theorem image_val_nonConvexConfig_eq (n : ℕ) :
    (Subtype.val : ↥(Sym.configSet ℂ (n + 1)) → Sym ℂ (n + 1)) ''
        {c : ↥(Sym.configSet ℂ (n + 1)) |
          ¬ IsPolynomiallyConvexDeg₁ (n : ℕ∞) (symSupport (c : Sym ℂ (n + 1)))} =
      nonConvexSymSet n := by
  ext c
  simp only [Set.mem_image, Set.mem_ofPred_eq, mem_nonConvexSymSet_iff, Subtype.exists,
    exists_and_right, exists_eq_right]
  exact ⟨fun ⟨_, hc⟩ ↦ hc, fun hc ↦ ⟨nonConvexSymSet_subset_configSet n hc, hc⟩⟩

theorem isPolynomiallyConvexDeg₁_sym_iff {n : ℕ} {c : Sym ℂ (n + 1)} :
    IsPolynomiallyConvexDeg₁ (n : ℕ∞) (symSupport c) ↔
      ∀ p : Fin (n + 1) → ℂ, Sym.ofFn p = c → Function.Injective p →
        IsPolynomiallyConvexDeg₁ (n : ℕ∞) (Set.range p) := by
  constructor
  · intro hc p hp _
    rwa [← symSupport_ofFn, hp]
  · intro hp
    by_contra hnot
    have hcfg : c ∈ Sym.configSet ℂ (n + 1) := nonConvexSymSet_subset_configSet n hnot
    obtain ⟨q, hq⟩ := Sym.configOfFn_surjective ⟨c, hcfg⟩
    have hq_val : Sym.ofFn q.1 = c := by
      rw [← Sym.coe_configOfFn, hq]
    have hq_conv := hp q.1 hq_val (Sym.mem_orderedConfigSet.mp q.2)
    rw [← symSupport_ofFn, hq_val] at hq_conv
    exact hnot hq_conv

/-! ### Section 3.9: Erratum 3 — Non-Openness of Polynomial Convexity Loci (`n = 2, 3`) -/

/-- The right triangle $(0, 1, i)$ in $\mathbb{C}^3$. -/
@[expose] def rightTriPoints : Fin 3 → ℂ := ![0, 1, Complex.I]

theorem rightTriPoints_def : rightTriPoints = ![0, 1, Complex.I] := rfl

@[simp, grind =]
theorem rightTriPoints_apply (i : Fin 3) :
    rightTriPoints i = (![0, 1, Complex.I] : Fin 3 → ℂ) i :=
  rfl

private lemma rightTriPoints_re_im (i : Fin 3) :
    (rightTriPoints i).re = ![0, 1, 0] i ∧
    (rightTriPoints i).im = ![0, 0, 1] i := by
  fin_cases i <;> refine ⟨?_, ?_⟩ <;> simp [rightTriPoints_apply]

theorem rightTriPoints_injective : Function.Injective rightTriPoints := by
  intro i j hij
  have hre := congrArg Complex.re hij
  have him := congrArg Complex.im hij
  rw [(rightTriPoints_re_im i).1, (rightTriPoints_re_im j).1] at hre
  rw [(rightTriPoints_re_im i).2, (rightTriPoints_re_im j).2] at him
  fin_cases i <;> fin_cases j <;> dsimp at hre him
  all_goals first | rfl | (exfalso; linarith)

/-- The right triangle $\{0, 1, i\}$ as a point of `Sym.configSet ℂ 3`. -/
@[expose] def rightTriConfig : ↥(Sym.configSet ℂ 3) :=
  Sym.configOfFn ⟨rightTriPoints, Sym.mem_orderedConfigSet.mpr rightTriPoints_injective⟩

theorem rightTriConfig_def :
    rightTriConfig =
      Sym.configOfFn ⟨rightTriPoints, Sym.mem_orderedConfigSet.mpr rightTriPoints_injective⟩ :=
  rfl

/-- The right triangle $\{0, 1, i\}$ is $2$-polynomially convex. -/
theorem isPolynomiallyConvexDeg₁_rightTriConfig :
    IsPolynomiallyConvexDeg₁ (2 : ℕ∞) (symSupport (rightTriConfig : Sym ℂ 3)) := by
  rw [rightTriConfig_def, Sym.coe_configOfFn, symSupport_ofFn,
    isPolynomiallyConvexDeg₁_two_three_points_iff]
  right
  refine ⟨0, ?_⟩
  have hr0 : finRotate 3 0 = 1 ∧ (finRotate 3).symm 0 = 2 :=
    ⟨by decide, (finRotate 3).symm_apply_eq.mpr (by decide)⟩
  rw [hr0.1, hr0.2, EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub]
  refine InnerProductGeometry.inner_nonpos_iff_pi_div_two_le_angle.mp ?_
  rw [Complex.inner]
  simp [rightTriPoints_apply]

/-- Perturbed triangle $(0, 1, \delta + i)$ ($\delta \in \mathbb{R}$), strictly acute for
$\delta \in (0, 1)$. -/
@[expose] def acutePerturbPoints (δ : ℝ) : Fin 3 → ℂ := ![0, 1, (δ : ℂ) + Complex.I]

theorem acutePerturbPoints_def (δ : ℝ) :
    acutePerturbPoints δ = ![0, 1, (δ : ℂ) + Complex.I] :=
  rfl

@[simp, grind =]
theorem acutePerturbPoints_apply (δ : ℝ) (i : Fin 3) :
    acutePerturbPoints δ i = (![0, 1, (δ : ℂ) + Complex.I] : Fin 3 → ℂ) i :=
  rfl

private lemma acutePerturbPoints_re_im (δ : ℝ) (i : Fin 3) :
    (acutePerturbPoints δ i).re = ![0, 1, δ] i ∧
    (acutePerturbPoints δ i).im = ![0, 0, 1] i := by
  fin_cases i <;> refine ⟨?_, ?_⟩ <;> simp [acutePerturbPoints_apply]

theorem acutePerturbPoints_injective (δ : ℝ) : Function.Injective (acutePerturbPoints δ) := by
  intro i j hij
  have hre := congrArg Complex.re hij
  have him := congrArg Complex.im hij
  rw [(acutePerturbPoints_re_im δ i).1, (acutePerturbPoints_re_im δ j).1] at hre
  rw [(acutePerturbPoints_re_im δ i).2, (acutePerturbPoints_re_im δ j).2] at him
  fin_cases i <;> fin_cases j <;> dsimp at hre him
  all_goals first | rfl | (exfalso; linarith)

private lemma complex_inner_pos_iff_angle_lt_pi_div_two {u v : ℂ} :
    0 < ⟪u, v⟫ ↔ InnerProductGeometry.angle u v < π / 2 := by
  constructor
  · intro h
    by_contra hge
    linarith [InnerProductGeometry.inner_nonpos_iff_pi_div_two_le_angle.mpr (not_lt.mp hge)]
  · intro h
    by_contra hle
    linarith [InnerProductGeometry.inner_nonpos_iff_pi_div_two_le_angle.mp (not_lt.mp hle)]

/-- For $0 < \delta < 1$, $(0, 1, \delta + i)$ forms a strictly acute triangle and is therefore not
$2$-polynomially convex. -/
theorem not_isPolynomiallyConvexDeg₁_acutePerturbPoints {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ¬ IsPolynomiallyConvexDeg₁ (2 : ℕ∞) (Set.range (acutePerturbPoints δ)) := by
  rw [isPolynomiallyConvexDeg₁_two_three_points_iff, not_or]
  refine ⟨?_, ?_⟩
  · intro hcol
    have hind : ¬ AffineIndependent ℝ (acutePerturbPoints δ) := fun hi ↦
      (affineIndependent_iff_not_collinear.mp hi) hcol
    have hA : Complex.orientation.areaForm (acutePerturbPoints δ 1 - acutePerturbPoints δ 0)
        (acutePerturbPoints δ 2 - acutePerturbPoints δ 0) = 0 := by
      have hz_eq : acutePerturbPoints δ =
          ![acutePerturbPoints δ 0, acutePerturbPoints δ 1, acutePerturbPoints δ 2] :=
        funext fun j ↦ by fin_cases j <;> rfl
      have h0 : ¬ AffineIndependent ℝ ![acutePerturbPoints δ 0, acutePerturbPoints δ 1,
          acutePerturbPoints δ 2] := by
        rwa [← hz_eq]
      exact not_ne_iff.mp
        ((Complex.orientation.areaForm_ne_zero_iff_affineIndependent _ _ _).not.mpr h0)
    rw [Complex.areaForm, starRingEnd_apply] at hA
    simp only [acutePerturbPoints_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, sub_zero, Complex.mul_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im, Complex.one_re, Complex.one_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] at hA
    linarith
  · push Not
    intro i
    have hr0 : finRotate 3 0 = 1 ∧ (finRotate 3).symm 0 = 2 :=
      ⟨by decide, (finRotate 3).symm_apply_eq.mpr (by decide)⟩
    have hr1 : finRotate 3 1 = 2 ∧ (finRotate 3).symm 1 = 0 :=
      ⟨by decide, (finRotate 3).symm_apply_eq.mpr (by decide)⟩
    have hr2 : finRotate 3 2 = 0 ∧ (finRotate 3).symm 2 = 1 :=
      ⟨by decide, (finRotate 3).symm_apply_eq.mpr (by decide)⟩
    fin_cases i <;> dsimp
    · rw [hr0.1, hr0.2, EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub]
      refine complex_inner_pos_iff_angle_lt_pi_div_two.mp ?_
      rw [Complex.inner, starRingEnd_apply]
      simp [hδ0]
    · rw [hr1.1, hr1.2, EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub,
        InnerProductGeometry.angle_comm]
      refine complex_inner_pos_iff_angle_lt_pi_div_two.mp ?_
      rw [Complex.inner, starRingEnd_apply]
      simp
      linarith
    · rw [hr2.1, hr2.2, EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub]
      refine complex_inner_pos_iff_angle_lt_pi_div_two.mp ?_
      rw [Complex.inner, starRingEnd_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.mul_re, Complex.star_def,
        Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im, Complex.zero_re,
        Complex.zero_im, Complex.one_re, Complex.one_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      nlinarith

private noncomputable def acutePerturbConfig (δ : ℝ) : ↥(Sym.configSet ℂ 3) :=
  Sym.configOfFn
    ⟨acutePerturbPoints δ, Sym.mem_orderedConfigSet.mpr (acutePerturbPoints_injective δ)⟩

private lemma tendsto_acutePerturbConfig :
    Filter.Tendsto acutePerturbConfig (𝓝 (0 : ℝ)) (𝓝 rightTriConfig) := by
  have hpts_cont : Continuous (fun δ : ℝ ↦
      (⟨acutePerturbPoints δ, Sym.mem_orderedConfigSet.mpr (acutePerturbPoints_injective δ)⟩ :
        ↥(Sym.orderedConfigSet ℂ 3))) := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    fin_cases i
    · exact continuous_const
    · exact continuous_const
    · exact Complex.continuous_ofReal.add continuous_const
  have h0 : (⟨acutePerturbPoints 0,
      Sym.mem_orderedConfigSet.mpr (acutePerturbPoints_injective 0)⟩ :
      ↥(Sym.orderedConfigSet ℂ 3)) =
      ⟨rightTriPoints, Sym.mem_orderedConfigSet.mpr rightTriPoints_injective⟩ := by
    ext i
    fin_cases i <;> simp [acutePerturbPoints_apply, rightTriPoints_apply]
  have hcomp : Continuous (fun δ : ℝ ↦ acutePerturbConfig δ) :=
    Sym.continuous_configOfFn.comp hpts_cont
  have hval : acutePerturbConfig 0 = rightTriConfig := by
    simp only [acutePerturbConfig, rightTriConfig_def, h0]
  rw [← hval]
  exact hcomp.continuousAt

/-- **Erratum 3a (`n = 2`)**: the locus of $2$-polynomially convex configurations in
`Sym.configSet ℂ 3` is **not open** (`main.tex:496–497`, `arXiv:2403.14529v1`). -/
theorem not_isOpen_isPolynomiallyConvexDeg₁_two_configSet :
    ¬ IsOpen {c : ↥(Sym.configSet ℂ 3) |
      IsPolynomiallyConvexDeg₁ (2 : ℕ∞) (symSupport (c : Sym ℂ 3))} := by
  intro hopen
  have hnhds : {c : ↥(Sym.configSet ℂ 3) |
      IsPolynomiallyConvexDeg₁ (2 : ℕ∞) (symSupport (c : Sym ℂ 3))} ∈ 𝓝 rightTriConfig :=
    hopen.mem_nhds isPolynomiallyConvexDeg₁_rightTriConfig
  have hev := tendsto_acutePerturbConfig.eventually hnhds
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  let δ : ℝ := min (1 / 2) (ε / 2)
  have hδ0 : 0 < δ := lt_min (by norm_num) (half_pos hε)
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hdist : dist δ 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ0]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε)
  have hconv : IsPolynomiallyConvexDeg₁ (2 : ℕ∞) (symSupport (acutePerturbConfig δ : Sym ℂ 3)) :=
    hball hdist
  have hval_δ : (acutePerturbConfig δ : Sym ℂ 3) = Sym.ofFn (acutePerturbPoints δ) :=
    Sym.coe_configOfFn _
  rw [hval_δ, symSupport_ofFn] at hconv
  exact not_isPolynomiallyConvexDeg₁_acutePerturbPoints hδ0 hδ1 hconv

/-- **Erratum 3a (`n = 2`, unordered configuration space form)**: the locus of $2$-polynomially
convex configurations in `Topology.UnorderedConfigurationSpace ℂ (Fin 3)` is **not open**. -/
theorem not_isOpen_isPolynomiallyConvexDeg₁_two_unorderedConfig :
    ¬ IsOpen {c : Topology.UnorderedConfigurationSpace ℂ (Fin 3) |
      IsPolynomiallyConvexDeg₁ (2 : ℕ∞) c.support} := by
  intro hopen
  let e := Topology.UnorderedConfigurationSpace.finHomeomorphSymConfigSet ℂ 3
  have him : e '' {c : Topology.UnorderedConfigurationSpace ℂ (Fin 3) |
      IsPolynomiallyConvexDeg₁ (2 : ℕ∞) c.support} =
      {c : ↥(Sym.configSet ℂ 3) |
        IsPolynomiallyConvexDeg₁ (2 : ℕ∞) (symSupport (c : Sym ℂ 3))} := by
    ext c
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, hu, rfl⟩
      rwa [symSupport_finHomeomorphSymConfigSet]
    · intro hc
      refine ⟨e.symm c, ?_, e.apply_symm_apply c⟩
      rwa [← symSupport_finHomeomorphSymConfigSet, e.apply_symm_apply]
  have h := not_isOpen_isPolynomiallyConvexDeg₁_two_configSet
  rw [← him] at h
  exact h (e.isOpenMap _ hopen)

/-- **Erratum 3a (`n = 2`, complement form)**: the locus of non-$2$-polynomially convex
configurations in `Sym.configSet ℂ 3` is **not closed**. -/
theorem not_isClosed_not_isPolynomiallyConvexDeg₁_two_configSet :
    ¬ IsClosed {c : ↥(Sym.configSet ℂ 3) |
      ¬ IsPolynomiallyConvexDeg₁ (2 : ℕ∞) (symSupport (c : Sym ℂ 3))} := by
  intro hclosed
  apply not_isOpen_isPolynomiallyConvexDeg₁_two_configSet
  rw [← isClosed_compl_iff]
  convert hclosed using 1

/-- **Erratum 3a (`n = 2`, unordered configuration space complement form)**: the locus of
non-$2$-polynomially convex configurations in
`Topology.UnorderedConfigurationSpace ℂ (Fin 3)` is **not closed**. -/
theorem not_isClosed_not_isPolynomiallyConvexDeg₁_two_unorderedConfig :
    ¬ IsClosed {c : Topology.UnorderedConfigurationSpace ℂ (Fin 3) |
      ¬ IsPolynomiallyConvexDeg₁ (2 : ℕ∞) c.support} := by
  intro hclosed
  apply not_isOpen_isPolynomiallyConvexDeg₁_two_unorderedConfig
  rw [← isClosed_compl_iff]
  convert hclosed using 1

/-- **Erratum 3a (`n = 2`, `Sym ℂ 3`)**: `nonConvexSymSet 2` is **not closed** in `Sym ℂ 3`. -/
theorem not_isClosed_nonConvexSymSet_two : ¬ IsClosed (nonConvexSymSet 2) := fun hclosed ↦
  not_isClosed_not_isPolynomiallyConvexDeg₁_two_configSet
    (by simpa [nonConvexSymSet_def] using hclosed.preimage continuous_subtype_val)

/-- **Erratum 3a (`n = 2`, `Sym ℂ 3` openness)**: the $2$-polynomially convex locus in
`Sym ℂ 3` is **not open**. -/
theorem not_isOpen_isPolynomiallyConvexDeg₁_two_sym :
    ¬ IsOpen {c : Sym ℂ 3 | IsPolynomiallyConvexDeg₁ (2 : ℕ∞) (symSupport c)} := by
  intro hopen
  apply not_isClosed_nonConvexSymSet_two
  rw [show nonConvexSymSet 2 =
      {c : Sym ℂ 3 | IsPolynomiallyConvexDeg₁ (2 : ℕ∞) (symSupport c)}ᶜ from by ext c; simp]
  exact hopen.isClosed_compl

/-- Real coordinate map $(\mathbb{R}^6) \to (\mathrm{Fin}\,3 \to \mathbb{C})$ identifying
$3$ complex points with $6$ real coordinates. -/
@[expose] def realSixToComplexThree (x : Fin 6 → ℝ) : Fin 3 → ℂ :=
  ![⟨x 0, x 1⟩, ⟨x 2, x 3⟩, ⟨x 4, x 5⟩]

theorem realSixToComplexThree_def (x : Fin 6 → ℝ) :
    realSixToComplexThree x = ![⟨x 0, x 1⟩, ⟨x 2, x 3⟩, ⟨x 4, x 5⟩] :=
  rfl

private lemma nonConvex_three_iff_acute_polys (z : Fin 3 → ℂ) :
    (Function.Injective z ∧ ¬ IsPolynomiallyConvexDeg₁ (2 : ℕ∞) (Set.range z)) ↔
      (Complex.orientation.areaForm (z 1 - z 0) (z 2 - z 0) ≠ 0 ∧
        0 < ⟪z 1 - z 0, z 2 - z 0⟫ ∧
        0 < ⟪z 0 - z 1, z 2 - z 1⟫ ∧
        0 < ⟪z 0 - z 2, z 1 - z 2⟫) := by
  have hr0 : finRotate 3 0 = 1 ∧ (finRotate 3).symm 0 = 2 :=
    ⟨by decide, (finRotate 3).symm_apply_eq.mpr (by decide)⟩
  have hr1 : finRotate 3 1 = 2 ∧ (finRotate 3).symm 1 = 0 :=
    ⟨by decide, (finRotate 3).symm_apply_eq.mpr (by decide)⟩
  have hr2 : finRotate 3 2 = 0 ∧ (finRotate 3).symm 2 = 1 :=
    ⟨by decide, (finRotate 3).symm_apply_eq.mpr (by decide)⟩
  have hz_eq : z = ![z 0, z 1, z 2] := funext fun j ↦ by fin_cases j <;> rfl
  constructor
  · rintro ⟨_, hnot⟩
    rw [isPolynomiallyConvexDeg₁_two_three_points_iff, not_or] at hnot
    obtain ⟨hnoncol, hlt⟩ := hnot
    push Not at hlt
    have hind : AffineIndependent ℝ z := affineIndependent_iff_not_collinear.mpr hnoncol
    have hA : Complex.orientation.areaForm (z 1 - z 0) (z 2 - z 0) ≠ 0 := by
      have hind' : AffineIndependent ℝ ![z 0, z 1, z 2] := by rwa [← hz_eq]
      exact (Complex.orientation.areaForm_ne_zero_iff_affineIndependent _ _ _).mpr hind'
    have h0 := hlt 0; rw [hr0.1, hr0.2, EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub] at h0
    have h1 := hlt 1
    rw [hr1.1, hr1.2, EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub,
      InnerProductGeometry.angle_comm] at h1
    have h2 := hlt 2; rw [hr2.1, hr2.2, EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub] at h2
    exact ⟨hA,
      complex_inner_pos_iff_angle_lt_pi_div_two.mpr h0,
      complex_inner_pos_iff_angle_lt_pi_div_two.mpr h1,
      complex_inner_pos_iff_angle_lt_pi_div_two.mpr h2⟩
  · rintro ⟨hA, hp0, hp1, hp2⟩
    have hind' : AffineIndependent ℝ ![z 0, z 1, z 2] :=
      (Complex.orientation.areaForm_ne_zero_iff_affineIndependent _ _ _).mp hA
    have hind : AffineIndependent ℝ z := by rwa [hz_eq]
    have hnoncol : ¬ Collinear ℝ (Set.range z) := affineIndependent_iff_not_collinear.mp hind
    refine ⟨hind.injective, ?_⟩
    rw [isPolynomiallyConvexDeg₁_two_three_points_iff, not_or]
    refine ⟨hnoncol, ?_⟩
    push Not
    intro i
    fin_cases i <;> dsimp
    · rw [hr0.1, hr0.2, EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub]
      exact complex_inner_pos_iff_angle_lt_pi_div_two.mp hp0
    · rw [hr1.1, hr1.2, EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub,
        InnerProductGeometry.angle_comm]
      exact complex_inner_pos_iff_angle_lt_pi_div_two.mp hp1
    · rw [hr2.1, hr2.2, EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub]
      exact complex_inner_pos_iff_angle_lt_pi_div_two.mp hp2

private noncomputable def pAreaSix : MvPolynomial (Fin 6) ℝ :=
  (MvPolynomial.X 2 - MvPolynomial.X 0) * (MvPolynomial.X 5 - MvPolynomial.X 1) -
    (MvPolynomial.X 3 - MvPolynomial.X 1) * (MvPolynomial.X 4 - MvPolynomial.X 0)

private noncomputable def pInner0Six : MvPolynomial (Fin 6) ℝ :=
  (MvPolynomial.X 2 - MvPolynomial.X 0) * (MvPolynomial.X 4 - MvPolynomial.X 0) +
    (MvPolynomial.X 3 - MvPolynomial.X 1) * (MvPolynomial.X 5 - MvPolynomial.X 1)

private noncomputable def pInner1Six : MvPolynomial (Fin 6) ℝ :=
  (MvPolynomial.X 0 - MvPolynomial.X 2) * (MvPolynomial.X 4 - MvPolynomial.X 2) +
    (MvPolynomial.X 1 - MvPolynomial.X 3) * (MvPolynomial.X 5 - MvPolynomial.X 3)

private noncomputable def pInner2Six : MvPolynomial (Fin 6) ℝ :=
  (MvPolynomial.X 0 - MvPolynomial.X 4) * (MvPolynomial.X 2 - MvPolynomial.X 4) +
    (MvPolynomial.X 1 - MvPolynomial.X 5) * (MvPolynomial.X 3 - MvPolynomial.X 5)

private lemma nonConvex_three_realSix_eq :
    {x : Fin 6 → ℝ | let z := realSixToComplexThree x;
      Function.Injective z ∧ ¬ IsPolynomiallyConvexDeg₁ (2 : ℕ∞) (Set.range z)} =
    {x : Fin 6 → ℝ | MvPolynomial.eval x pAreaSix ≠ 0} ∩
      {x : Fin 6 → ℝ | 0 < MvPolynomial.eval x pInner0Six} ∩
      {x : Fin 6 → ℝ | 0 < MvPolynomial.eval x pInner1Six} ∩
      {x : Fin 6 → ℝ | 0 < MvPolynomial.eval x pInner2Six} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
  rw [nonConvex_three_iff_acute_polys]
  have hA : Complex.orientation.areaForm
      (realSixToComplexThree x 1 - realSixToComplexThree x 0)
      (realSixToComplexThree x 2 - realSixToComplexThree x 0) =
      MvPolynomial.eval x pAreaSix := by
    rw [Complex.areaForm, starRingEnd_apply]
    simp [realSixToComplexThree_def, pAreaSix]; ring
  have h0 : ⟪realSixToComplexThree x 1 - realSixToComplexThree x 0,
      realSixToComplexThree x 2 - realSixToComplexThree x 0⟫ =
      MvPolynomial.eval x pInner0Six := by
    rw [Complex.inner, starRingEnd_apply]
    simp [realSixToComplexThree_def, pInner0Six]; ring
  have h1 : ⟪realSixToComplexThree x 0 - realSixToComplexThree x 1,
      realSixToComplexThree x 2 - realSixToComplexThree x 1⟫ =
      MvPolynomial.eval x pInner1Six := by
    rw [Complex.inner, starRingEnd_apply]
    simp [realSixToComplexThree_def, pInner1Six]; ring
  have h2 : ⟪realSixToComplexThree x 0 - realSixToComplexThree x 2,
      realSixToComplexThree x 1 - realSixToComplexThree x 2⟫ =
      MvPolynomial.eval x pInner2Six := by
    rw [Complex.inner, starRingEnd_apply]
    simp [realSixToComplexThree_def, pInner2Six]; ring
  rw [hA, h0, h1, h2, ← and_assoc, ← and_assoc]

/-- In $\mathbb{R}^6$, the set of distinct $3$-point configurations that fail to be $2$-polynomially
convex is an open, full-dimensional (0-codimensional) semialgebraic subset, not a closed real
algebraic subset as claimed at `main.tex:496–497` for $n = 2$. -/
theorem isSemialgebraic_nonConvex_three :
    TauCeti.IsSemialgebraic {x : Fin 6 → ℝ | let z := realSixToComplexThree x;
      Function.Injective z ∧ ¬ IsPolynomiallyConvexDeg₁ (2 : ℕ∞) (Set.range z)} := by
  rw [nonConvex_three_realSix_eq]
  exact (((TauCeti.isSemialgebraic_eval_ne_zero pAreaSix).inter
    (TauCeti.isSemialgebraic_eval_pos pInner0Six)).inter
    (TauCeti.isSemialgebraic_eval_pos pInner1Six)).inter
    (TauCeti.isSemialgebraic_eval_pos pInner2Six)

theorem semialgebraicDim_nonConvex_three :
    TauCeti.semialgebraicDim {x : Fin 6 → ℝ | let z := realSixToComplexThree x;
      Function.Injective z ∧ ¬ IsPolynomiallyConvexDeg₁ (2 : ℕ∞) (Set.range z)} = (6 : ℕ) := by
  rw [nonConvex_three_realSix_eq]
  have hopen : IsOpen ({x : Fin 6 → ℝ | MvPolynomial.eval x pAreaSix ≠ 0} ∩
      {x : Fin 6 → ℝ | 0 < MvPolynomial.eval x pInner0Six} ∩
      {x : Fin 6 → ℝ | 0 < MvPolynomial.eval x pInner1Six} ∩
      {x : Fin 6 → ℝ | 0 < MvPolynomial.eval x pInner2Six}) := by
    refine (((isOpen_ne.preimage (MvPolynomial.continuous_eval pAreaSix)).inter
      (isOpen_lt continuous_const (MvPolynomial.continuous_eval pInner0Six))).inter
      (isOpen_lt continuous_const (MvPolynomial.continuous_eval pInner1Six))).inter
      (isOpen_lt continuous_const (MvPolynomial.continuous_eval pInner2Six))
  have hne : ({x : Fin 6 → ℝ | MvPolynomial.eval x pAreaSix ≠ 0} ∩
      {x : Fin 6 → ℝ | 0 < MvPolynomial.eval x pInner0Six} ∩
      {x : Fin 6 → ℝ | 0 < MvPolynomial.eval x pInner1Six} ∩
      {x : Fin 6 → ℝ | 0 < MvPolynomial.eval x pInner2Six}).Nonempty := by
    rw [← nonConvex_three_realSix_eq]
    refine ⟨![0, 0, 1, 0, 1 / 2, 1], ?_⟩
    have hz : realSixToComplexThree ![0, 0, 1, 0, 1 / 2, 1] = acutePerturbPoints (1 / 2) := by
      ext i
      fin_cases i <;> apply Complex.ext <;>
        simp [realSixToComplexThree_def, acutePerturbPoints_apply]
    change Function.Injective (realSixToComplexThree ![0, 0, 1, 0, 1 / 2, 1]) ∧
      ¬ IsPolynomiallyConvexDeg₁ (2 : ℕ∞)
        (Set.range (realSixToComplexThree ![0, 0, 1, 0, 1 / 2, 1]))
    rw [hz]
    exact ⟨acutePerturbPoints_injective (1 / 2),
      not_isPolynomiallyConvexDeg₁_acutePerturbPoints (by norm_num) (by norm_num)⟩
  exact hopen.semialgebraicDim_eq hne

/-- Threshold parameter $t_* = \sqrt{2} - 1$ for Erratum 3b (`n = 3`). -/
@[expose] noncomputable def tStar : ℝ := Real.sqrt 2 - 1

theorem tStar_def : tStar = Real.sqrt 2 - 1 := rfl

theorem tStar_pos : 0 < tStar := by
  rw [tStar_def]
  have h1 : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt zero_le_one).mpr (by norm_num)
  linarith

theorem tStar_lt_one : tStar < 1 := by
  rw [tStar_def]
  have h2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  linarith

theorem tStar_sq_eq : tStar ^ 2 + 2 * tStar - 1 = 0 := by
  rw [tStar_def]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- One-parameter $4$-point family $(1, i, -1, -t i)$ ($t > 0$) disproving openness of
$3$-polynomial convexity at $t = t_* = \sqrt{2} - 1$. -/
@[expose] def zFamily (t : ℝ) : Fin 4 → ℂ := ![1, Complex.I, -1, -((t : ℂ) * Complex.I)]

theorem zFamily_def (t : ℝ) :
    zFamily t = ![1, Complex.I, -1, -((t : ℂ) * Complex.I)] :=
  rfl

@[simp, grind =]
theorem zFamily_apply (t : ℝ) (i : Fin 4) :
    zFamily t i = (![1, Complex.I, -1, -((t : ℂ) * Complex.I)] : Fin 4 → ℂ) i :=
  rfl

private lemma zFamily_re_im (t : ℝ) (i : Fin 4) :
    (zFamily t i).re = ![1, 0, -1, 0] i ∧
    (zFamily t i).im = ![0, 1, 0, -t] i := by
  fin_cases i <;> refine ⟨?_, ?_⟩ <;> simp [zFamily_apply]

theorem zFamily_injective {t : ℝ} (ht : 0 < t) : Function.Injective (zFamily t) := by
  intro i j hij
  have hre := congrArg Complex.re hij
  have him := congrArg Complex.im hij
  rw [(zFamily_re_im t i).1, (zFamily_re_im t j).1] at hre
  rw [(zFamily_re_im t i).2, (zFamily_re_im t j).2] at him
  fin_cases i <;> fin_cases j <;> dsimp at hre him
  all_goals first | rfl | (exfalso; linarith)

private noncomputable def wFamily (t : ℝ) : ℂ := (((t - 1) / (t + 1) : ℝ) : ℂ) * Complex.I

private lemma lagrangeEval_four_formula (z : Fin 4 → ℂ) (w : ℂ) (i : Fin 4) :
    lagrangeEval z w i =
      (∏ j ∈ Finset.univ.erase i, (w - z j)) / (∏ j ∈ Finset.univ.erase i, (z i - z j)) := by
  rw [lagrangeEval_apply, Lagrange.basis, Polynomial.eval_prod]
  simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X, div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_inv_distrib, mul_comm]

private lemma wAxis_notMem_zFamily {t y : ℝ} (_ht : 0 < t) (hy_gt : -t < y) (hy_lt : y < 1) :
    ((y : ℂ) * Complex.I) ∉ Set.range (zFamily t) := by
  rintro ⟨i, hi⟩
  have hre := congrArg Complex.re hi
  have him := congrArg Complex.im hi
  rw [(zFamily_re_im t i).1] at hre
  rw [(zFamily_re_im t i).2] at him
  have h0re : ((y : ℂ) * Complex.I).re = 0 := by simp
  have h0im : ((y : ℂ) * Complex.I).im = y := by simp
  rw [h0re] at hre
  rw [h0im] at him
  fin_cases i <;> dsimp at hre him <;> linarith

private lemma complex_div_eq_of_mul_eq {a b c d : ℂ} (hb : b ≠ 0) (hd : d ≠ 0)
    (h : a * d = c * b) : a / b = c / d :=
  (div_eq_div_iff hb hd).mpr h

private lemma lagrangeEval_zFamily_wAxis {t y : ℝ} (ht : 0 < t) :
    let w : ℂ := (y : ℂ) * Complex.I
    lagrangeEval (zFamily t) w 1 =
      ((((y ^ 2 + 1) * (y + t)) / (2 * (1 + t)) : ℝ) : ℂ) ∧
    lagrangeEval (zFamily t) w 3 =
      ((((y ^ 2 + 1) * (1 - y)) / ((t ^ 2 + 1) * (t + 1)) : ℝ) : ℂ) ∧
    lagrangeEval (zFamily t) w 0 =
      (((-(y - 1) * (y + t) / 2 : ℝ) : ℂ) *
        (((1 + (y : ℂ) * Complex.I)) / ((1 - Complex.I) * (1 + (t : ℂ) * Complex.I)))) := by
  intro w
  have hinj := zFamily_injective ht
  have hden_ne : ∀ k : Fin 4, ∏ j ∈ Finset.univ.erase k, (zFamily t k - zFamily t j) ≠ 0 :=
    fun k ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦
      sub_ne_zero.mpr (hinj.ne (Finset.mem_erase.mp hj).1.symm)
  have h1I : (1 : ℂ) - Complex.I ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp at him
  have h1tI : (1 : ℂ) + (t : ℂ) * Complex.I ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp at hre
  refine ⟨?_, ?_, ?_⟩
  · rw [lagrangeEval_four_formula, Complex.ofReal_div]
    have he1 : Finset.univ.erase (1 : Fin 4) = {0, 2, 3} := by decide
    have hden1 : (zFamily t 1 - zFamily t 0) * ((zFamily t 1 - zFamily t 2) *
        (zFamily t 1 - zFamily t 3)) ≠ 0 := by
      have h := hden_ne 1
      rwa [he1, Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
        Finset.prod_pair (by decide : (2 : Fin 4) ≠ 3)] at h
    rw [he1, Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
      Finset.prod_pair (by decide : (2 : Fin 4) ≠ 3)]
    rw [Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
      Finset.prod_pair (by decide : (2 : Fin 4) ≠ 3)]
    refine complex_div_eq_of_mul_eq hden1 (Complex.ofReal_ne_zero.mpr (by linarith)) ?_
    simp only [w, zFamily_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    apply Complex.ext <;> simp [sq]; ring
  · rw [lagrangeEval_four_formula, Complex.ofReal_div]
    have he3 : Finset.univ.erase (3 : Fin 4) = {0, 1, 2} := by decide
    have hden3 : (zFamily t 3 - zFamily t 0) * ((zFamily t 3 - zFamily t 1) *
        (zFamily t 3 - zFamily t 2)) ≠ 0 := by
      have h := hden_ne 3
      rwa [he3, Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))),
        Finset.prod_pair (by decide : (1 : Fin 4) ≠ 2)] at h
    rw [he3, Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))),
      Finset.prod_pair (by decide : (1 : Fin 4) ≠ 2)]
    rw [Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))),
      Finset.prod_pair (by decide : (1 : Fin 4) ≠ 2)]
    refine complex_div_eq_of_mul_eq hden3 (Complex.ofReal_ne_zero.mpr (by positivity)) ?_
    simp only [w, zFamily_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    apply Complex.ext <;> simp [sq] <;> ring
  · rw [lagrangeEval_four_formula, mul_div_assoc']
    have he0 : Finset.univ.erase (0 : Fin 4) = {1, 2, 3} := by decide
    have hden0 : (zFamily t 0 - zFamily t 1) * ((zFamily t 0 - zFamily t 2) *
        (zFamily t 0 - zFamily t 3)) ≠ 0 := by
      have h := hden_ne 0
      rwa [he0, Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
        Finset.prod_pair (by decide : (2 : Fin 4) ≠ 3)] at h
    rw [he0, Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
      Finset.prod_pair (by decide : (2 : Fin 4) ≠ 3)]
    rw [Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
      Finset.prod_pair (by decide : (2 : Fin 4) ≠ 3)]
    refine complex_div_eq_of_mul_eq hden0 (mul_ne_zero h1I h1tI) ?_
    simp only [w, zFamily_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    apply Complex.ext <;> simp <;> ring

private lemma zFamily_reflection_symm (t : ℝ) (z : ℂ) :
    z ∈ polyHullDeg₁ (3 : ℕ∞) (Set.range (zFamily t)) →
    -(starRingEnd ℂ z) ∈ polyHullDeg₁ (3 : ℕ∞) (Set.range (zFamily t)) := by
  intro hz P hP c hc
  let Q : ℂ[X] := (P.map (starRingEnd ℂ)).comp (-Polynomial.X)
  have hQ_deg : (Q.natDegree : ℕ∞) ≤ (3 : ℕ∞) := by
    have h1 : Q.natDegree ≤ (P.map (starRingEnd ℂ)).natDegree * (-Polynomial.X : ℂ[X]).natDegree :=
      Polynomial.natDegree_comp_le
    have h2 : (-Polynomial.X : ℂ[X]).natDegree = 1 := by simp
    have h3 : (P.map (starRingEnd ℂ)).natDegree = P.natDegree :=
      Polynomial.natDegree_map_eq_of_injective (starRingEnd ℂ).injective P
    rw [h2, mul_one, h3] at h1
    exact (Nat.cast_le.mpr h1).trans hP
  have hconj_eval : ∀ (R : ℂ[X]) (u : ℂ),
      (R.map (starRingEnd ℂ)).eval u = starRingEnd ℂ (R.eval (starRingEnd ℂ u)) := by
    intro R u
    induction R using Polynomial.induction_on' with
    | add p q hp hq => simp [hp, hq]
    | monomial m a => simp [Polynomial.eval_monomial]
  have hQ_eval : ∀ ζ : ℂ, Q.eval ζ = starRingEnd ℂ (P.eval (-(starRingEnd ℂ ζ))) := by
    intro ζ
    simp only [Q, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X]
    rw [hconj_eval P (-ζ), map_neg]
  have hQ_bound : ∀ u ∈ Set.range (zFamily t), ‖Q.eval u‖ ≤ c := by
    rintro _ ⟨i, rfl⟩
    rw [hQ_eval, Complex.norm_conj]
    refine hc _ ?_
    fin_cases i
    · exact ⟨2, by simp [zFamily_apply]⟩
    · exact ⟨1, by simp [zFamily_apply]⟩
    · exact ⟨0, by simp [zFamily_apply]⟩
    · exact ⟨3, by simp [zFamily_apply]⟩
  have hres := hz Q hQ_deg c hQ_bound
  have hev : Q.eval z = starRingEnd ℂ (P.eval (-(starRingEnd ℂ z))) := hQ_eval z
  rwa [hev, Complex.norm_conj] at hres

/-- For every $t \in (\sqrt{2} - 1, 1)$, the $4$-point configuration `zFamily t` fails to be
$3$-polynomially convex, with `wFamily t = ((t - 1)/(t + 1)) * I` lying in
$\mathcal{P}_3(\mathrm{range}\,z_t) \setminus \mathrm{range}\,z_t$. -/
theorem not_isPolynomiallyConvexDeg₁_zFamily_Ioo {t : ℝ} (ht : t ∈ Set.Ioo tStar 1) :
    ¬ IsPolynomiallyConvexDeg₁ (3 : ℕ∞) (Set.range (zFamily t)) := by
  have ht0 : 0 < t := tStar_pos.trans ht.1
  have ht_quad : 0 < t ^ 2 + 2 * t - 1 := by
    have h0 := tStar_sq_eq
    nlinarith [ht.1, tStar_pos]
  let y : ℝ := (t - 1) / (t + 1)
  have hy_gt : -t < y := by
    dsimp [y]
    rw [lt_div_iff₀ (by linarith)]
    nlinarith
  have hy_lt : y < 1 := by
    dsimp [y]
    rw [div_lt_one (by linarith)]
    linarith
  have hw_not : wFamily t ∉ Set.range (zFamily t) :=
    wAxis_notMem_zFamily ht0 hy_gt hy_lt
  have hw_mem : wFamily t ∈ polyHullDeg₁ (3 : ℕ∞) (Set.range (zFamily t)) := by
    rw [show (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) from rfl,
      mem_polyHullDeg₁_range_iff_lagrange_pos (zFamily_injective ht0) hw_not]
    obtain ⟨hL1, hL3, hL0⟩ := lagrangeEval_zFamily_wAxis (y := y) ht0
    have h0_val : lagrangeEval (zFamily t) (wFamily t) 0 =
        ((((1 - y) * (y + t)) / (2 * (t + 1)) : ℝ) : ℂ) := by
      change lagrangeEval (zFamily t) ((y : ℂ) * Complex.I) 0 = _
      rw [hL0]
      have h1I : (1 : ℂ) - Complex.I ≠ 0 := fun h0 ↦ by
        have him := congrArg Complex.im h0; simp at him
      have h1tI : (1 : ℂ) + (t : ℂ) * Complex.I ≠ 0 := fun h0 ↦ by
        have hre := congrArg Complex.re h0; simp at hre
      have ht1 : (t : ℂ) + 1 ≠ 0 := by
        have : t + 1 ≠ 0 := by linarith
        exact_mod_cast this
      have hratio : (1 + (y : ℂ) * Complex.I) / ((1 - Complex.I) * (1 + (t : ℂ) * Complex.I)) =
          1 / ((t : ℂ) + 1) := by
        refine complex_div_eq_of_mul_eq (mul_ne_zero h1I h1tI) ht1 ?_
        apply Complex.ext <;> simp
        · ring
        · dsimp [y]; field_simp [show t + 1 ≠ 0 by linarith]; ring
      rw [hratio]
      have hcast : ((t : ℂ) + 1) = (((t + 1 : ℝ) : ℂ)) := by push_cast; rfl
      rw [hcast, ← Complex.ofReal_one, ← Complex.ofReal_div, ← Complex.ofReal_mul]
      exact congrArg Complex.ofReal (by field_simp [show t + 1 ≠ 0 by linarith]; ring)
    have h0_eq_2 : lagrangeEval (zFamily t) (wFamily t) 0 =
        lagrangeEval (zFamily t) (wFamily t) 2 := by
      have hinj := zFamily_injective ht0
      have hden_ne : ∀ k : Fin 4, ∏ j ∈ Finset.univ.erase k, (zFamily t k - zFamily t j) ≠ 0 :=
        fun k ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦
          sub_ne_zero.mpr (hinj.ne (Finset.mem_erase.mp hj).1.symm)
      rw [lagrangeEval_four_formula, lagrangeEval_four_formula]
      have he0 : Finset.univ.erase (0 : Fin 4) = {1, 2, 3} := by decide
      have he2 : Finset.univ.erase (2 : Fin 4) = {0, 1, 3} := by decide
      have hden0 : (zFamily t 0 - zFamily t 1) * ((zFamily t 0 - zFamily t 2) *
          (zFamily t 0 - zFamily t 3)) ≠ 0 := by
        have h := hden_ne 0
        rwa [he0, Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
          Finset.prod_pair (by decide : (2 : Fin 4) ≠ 3)] at h
      have hden2 : (zFamily t 2 - zFamily t 0) * ((zFamily t 2 - zFamily t 1) *
          (zFamily t 2 - zFamily t 3)) ≠ 0 := by
        have h := hden_ne 2
        rwa [he2, Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({1, 3} : Finset (Fin 4))),
          Finset.prod_pair (by decide : (1 : Fin 4) ≠ 3)] at h
      rw [he0, Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
        Finset.prod_pair (by decide : (2 : Fin 4) ≠ 3)]
      rw [Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
        Finset.prod_pair (by decide : (2 : Fin 4) ≠ 3)]
      rw [he2, Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({1, 3} : Finset (Fin 4))),
        Finset.prod_pair (by decide : (1 : Fin 4) ≠ 3)]
      rw [Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({1, 3} : Finset (Fin 4))),
        Finset.prod_pair (by decide : (1 : Fin 4) ≠ 3)]
      refine complex_div_eq_of_mul_eq hden0 hden2 ?_
      change (((y : ℂ) * Complex.I - zFamily t 1) * (((y : ℂ) * Complex.I - zFamily t 2) *
          ((y : ℂ) * Complex.I - zFamily t 3))) *
          ((zFamily t 2 - zFamily t 0) * ((zFamily t 2 - zFamily t 1) *
            (zFamily t 2 - zFamily t 3))) =
        (((y : ℂ) * Complex.I - zFamily t 0) * (((y : ℂ) * Complex.I - zFamily t 1) *
          ((y : ℂ) * Complex.I - zFamily t 3))) *
          ((zFamily t 0 - zFamily t 1) * ((zFamily t 0 - zFamily t 2) *
            (zFamily t 0 - zFamily t 3)))
      simp only [zFamily_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      dsimp [y]
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
          Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im]
        field_simp [show t + 1 ≠ 0 by linarith]
        ring
      · simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
          Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im]
        field_simp [show t + 1 ≠ 0 by linarith]
        ring
    have h2_val : lagrangeEval (zFamily t) (wFamily t) 2 =
        ((((1 - y) * (y + t)) / (2 * (t + 1)) : ℝ) : ℂ) := by
      rw [← h0_eq_2, h0_val]
    intro i
    fin_cases i
    · change (lagrangeEval (zFamily t) (wFamily t) 0).im = 0 ∧
        0 < (lagrangeEval (zFamily t) (wFamily t) 0).re
      rw [h0_val, Complex.ofReal_im, Complex.ofReal_re]
      exact ⟨rfl, div_pos (mul_pos (by linarith) (by linarith)) (by linarith)⟩
    · change (lagrangeEval (zFamily t) ((y : ℂ) * Complex.I) 1).im = 0 ∧
        0 < (lagrangeEval (zFamily t) ((y : ℂ) * Complex.I) 1).re
      rw [hL1, Complex.ofReal_im, Complex.ofReal_re]
      exact ⟨rfl, div_pos (mul_pos (by nlinarith) (by linarith)) (by linarith)⟩
    · change (lagrangeEval (zFamily t) (wFamily t) 2).im = 0 ∧
        0 < (lagrangeEval (zFamily t) (wFamily t) 2).re
      rw [h2_val, Complex.ofReal_im, Complex.ofReal_re]
      exact ⟨rfl, div_pos (mul_pos (by linarith) (by linarith)) (by linarith)⟩
    · change (lagrangeEval (zFamily t) ((y : ℂ) * Complex.I) 3).im = 0 ∧
        0 < (lagrangeEval (zFamily t) ((y : ℂ) * Complex.I) 3).re
      rw [hL3, Complex.ofReal_im, Complex.ofReal_re]
      exact ⟨rfl, div_pos (mul_pos (by nlinarith) (by linarith)) (by positivity)⟩
  intro hconv
  exact hw_not (hconv hw_mem)

/-- At $t = t_* = \sqrt{2} - 1$, `zFamily tStar` is $3$-polynomially convex. -/
theorem isPolynomiallyConvexDeg₁_zFamily_tStar :
    IsPolynomiallyConvexDeg₁ (3 : ℕ∞) (Set.range (zFamily tStar)) := by
  intro w hw_hull
  by_contra hw_not
  have hsub := subsingleton_polyHullDeg₁_sdiff_range (n := 3) (by omega : 1 < 3)
    (zFamily_injective tStar_pos)
  have hsym_mem : -(starRingEnd ℂ w) ∈ polyHullDeg₁ (3 : ℕ∞) (Set.range (zFamily tStar)) :=
    zFamily_reflection_symm tStar w hw_hull
  have hsym_not : -(starRingEnd ℂ w) ∉ Set.range (zFamily tStar) := by
    rintro ⟨i, hi⟩
    apply hw_not
    have hi' : w = -(starRingEnd ℂ (zFamily tStar i)) := by
      have := congrArg (fun ζ ↦ -(starRingEnd ℂ ζ)) hi
      simpa [map_neg, Complex.conj_conj] using this.symm
    rw [hi']
    fin_cases i
    · exact ⟨2, by simp [zFamily_apply]⟩
    · exact ⟨1, by simp [zFamily_apply]⟩
    · exact ⟨0, by simp [zFamily_apply]⟩
    · exact ⟨3, by simp [zFamily_apply]⟩
  have hw_eq_sym : -(starRingEnd ℂ w) = w :=
    hsub ⟨hsym_mem, hsym_not⟩ ⟨hw_hull, hw_not⟩
  have hw_re0 : w.re = 0 := by
    have hre := congrArg Complex.re hw_eq_sym
    simp only [Complex.neg_re, Complex.conj_re] at hre
    linarith
  let y : ℝ := w.im
  have hw_axis : w = (y : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [y, hw_re0]
  rw [hw_axis] at hw_hull hw_not
  have hlag := (mem_polyHullDeg₁_range_iff_lagrange_pos (zFamily_injective tStar_pos) hw_not).mp
    hw_hull
  obtain ⟨hL1, hL3, hL0⟩ := lagrangeEval_zFamily_wAxis (y := y) tStar_pos
  have h1_pos : 0 < ((y ^ 2 + 1) * (y + tStar)) / (2 * (1 + tStar)) := by
    have h1 := (hlag 1).2
    rw [hL1, Complex.ofReal_re] at h1
    exact h1
  have h3_pos : 0 < ((y ^ 2 + 1) * (1 - y)) / ((tStar ^ 2 + 1) * (tStar + 1)) := by
    have h3 := (hlag 3).2
    rw [hL3, Complex.ofReal_re] at h3
    exact h3
  have hy_gt : -tStar < y := by
    have hden : 0 < 2 * (1 + tStar) := by linarith [tStar_pos]
    have hnum : 0 < (y ^ 2 + 1) * (y + tStar) := (div_pos_iff_of_pos_right hden).mp h1_pos
    have hsq : 0 < y ^ 2 + 1 := by positivity
    linarith [pos_of_mul_pos_right hnum hsq.le]
  have hy_lt : y < 1 := by
    have hden : 0 < (tStar ^ 2 + 1) * (tStar + 1) :=
      mul_pos (by positivity) (by linarith [tStar_pos])
    have hnum : 0 < (y ^ 2 + 1) * (1 - y) := (div_pos_iff_of_pos_right hden).mp h3_pos
    have hsq : 0 < y ^ 2 + 1 := by positivity
    linarith [pos_of_mul_pos_right hnum hsq.le]
  have h0_im : (lagrangeEval (zFamily tStar) ((y : ℂ) * Complex.I) 0).im = 0 := (hlag 0).1
  rw [hL0] at h0_im
  have hcoef_ne : (-(y - 1) * (y + tStar) / 2 : ℝ) ≠ 0 := by
    have h1 : 0 < -(y - 1) := by linarith
    have h2 : 0 < y + tStar := by linarith
    positivity
  have hratio_im : (((1 + (y : ℂ) * Complex.I) /
      ((1 - Complex.I) * (1 + (tStar : ℂ) * Complex.I)))).im = 0 := by
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at h0_im
    exact (mul_eq_zero.mp h0_im).resolve_left hcoef_ne
  have hden_ne : (1 - Complex.I) * (1 + (tStar : ℂ) * Complex.I) ≠ 0 := by
    refine mul_ne_zero ?_ ?_
    · intro h0; have := congrArg Complex.im h0; simp at this
    · intro h0; have := congrArg Complex.re h0; simp at this
  have hnum_im : (1 + (y : ℂ) * Complex.I).im *
      ((1 - Complex.I) * (1 + (tStar : ℂ) * Complex.I)).re -
      (1 + (y : ℂ) * Complex.I).re *
      ((1 - Complex.I) * (1 + (tStar : ℂ) * Complex.I)).im = 0 := by
    rw [Complex.div_im, ← sub_div, div_eq_zero_iff] at hratio_im
    exact hratio_im.resolve_right (Complex.normSq_pos.mpr hden_ne).ne'
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im] at hnum_im
  have hy_lin : y * (tStar + 1) = tStar - 1 := by linarith
  have hquad := tStar_sq_eq
  nlinarith

private noncomputable def zFamilyConfig (t : ℝ) (ht : 0 < t) : ↥(Sym.configSet ℂ 4) :=
  Sym.configOfFn ⟨zFamily t, Sym.mem_orderedConfigSet.mpr (zFamily_injective ht)⟩

/-- **Erratum 3b (`n = 3`)**: the locus of $3$-polynomially convex configurations in
`Sym.configSet ℂ 4` is **not open** (`main.tex:496–497`, `arXiv:2403.14529v1`). -/
theorem not_isOpen_isPolynomiallyConvexDeg₁_three_configSet :
    ¬ IsOpen {c : ↥(Sym.configSet ℂ 4) |
      IsPolynomiallyConvexDeg₁ (3 : ℕ∞) (symSupport (c : Sym ℂ 4))} := by
  intro hopen
  let cStar : ↥(Sym.configSet ℂ 4) := zFamilyConfig tStar tStar_pos
  have hcStar : IsPolynomiallyConvexDeg₁ (3 : ℕ∞) (symSupport (cStar : Sym ℂ 4)) := by
    have hval : (cStar : Sym ℂ 4) = Sym.ofFn (zFamily tStar) := Sym.coe_configOfFn _
    rw [hval, symSupport_ofFn]
    exact isPolynomiallyConvexDeg₁_zFamily_tStar
  have hnhds : {c : ↥(Sym.configSet ℂ 4) |
      IsPolynomiallyConvexDeg₁ (3 : ℕ∞) (symSupport (c : Sym ℂ 4))} ∈ 𝓝 cStar :=
    hopen.mem_nhds hcStar
  let clamp : ℝ → ℝ := fun t ↦ max t (tStar / 2)
  have hclamp_pos : ∀ t : ℝ, 0 < clamp t := fun t ↦
    lt_of_lt_of_le (half_pos tStar_pos) (le_max_right t (tStar / 2))
  let f : ℝ → ↥(Sym.configSet ℂ 4) := fun t ↦ zFamilyConfig (clamp t) (hclamp_pos t)
  have hf_cont : Continuous f := by
    refine Sym.continuous_configOfFn.comp (Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _)
    have hclamp_cont : Continuous clamp := continuous_id.max continuous_const
    fin_cases i
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact ((Complex.continuous_ofReal.comp hclamp_cont).mul continuous_const).neg
  have hf_star : f tStar = cStar := by
    apply Subtype.ext
    simp only [f, cStar, zFamilyConfig, Sym.coe_configOfFn, clamp]
    rw [max_eq_left (by linarith [tStar_pos])]
  have htend : Filter.Tendsto f (𝓝 tStar) (𝓝 cStar) := by
    rw [← hf_star]
    exact hf_cont.continuousAt
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (htend.eventually hnhds)
  let t : ℝ := min ((tStar + 1) / 2) (tStar + ε / 2)
  have ht_gt : tStar < t := lt_min (by linarith [tStar_lt_one]) (by linarith)
  have ht_lt : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith [tStar_lt_one])
  have hdist : dist t tStar < ε := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht_gt)]
    have hle : t ≤ tStar + ε / 2 := min_le_right _ _
    linarith
  have hconv : IsPolynomiallyConvexDeg₁ (3 : ℕ∞) (symSupport (f t : Sym ℂ 4)) := hball hdist
  have hclamp_t : clamp t = t := max_eq_left (by linarith [tStar_pos])
  have hval_t : (f t : Sym ℂ 4) = Sym.ofFn (zFamily (clamp t)) := Sym.coe_configOfFn _
  rw [hval_t, hclamp_t, symSupport_ofFn] at hconv
  exact not_isPolynomiallyConvexDeg₁_zFamily_Ioo ⟨ht_gt, ht_lt⟩ hconv

/-- **Erratum 3b (`n = 3`, complement form)**: the locus of non-$3$-polynomially convex
configurations in `Sym.configSet ℂ 4` is **not closed**. -/
theorem not_isClosed_not_isPolynomiallyConvexDeg₁_three_configSet :
    ¬ IsClosed {c : ↥(Sym.configSet ℂ 4) |
      ¬ IsPolynomiallyConvexDeg₁ (3 : ℕ∞) (symSupport (c : Sym ℂ 4))} := by
  intro hclosed
  apply not_isOpen_isPolynomiallyConvexDeg₁_three_configSet
  rw [← isClosed_compl_iff]
  convert hclosed using 1

/-- **Erratum 3b (`n = 3`, unordered configuration space form)**: the locus of $3$-polynomially
convex configurations in `Topology.UnorderedConfigurationSpace ℂ (Fin 4)` is **not open**. -/
theorem not_isOpen_isPolynomiallyConvexDeg₁_three_unorderedConfig :
    ¬ IsOpen {c : Topology.UnorderedConfigurationSpace ℂ (Fin 4) |
      IsPolynomiallyConvexDeg₁ (3 : ℕ∞) c.support} := by
  intro hopen
  let e := Topology.UnorderedConfigurationSpace.finHomeomorphSymConfigSet ℂ 4
  have him : e '' {c : Topology.UnorderedConfigurationSpace ℂ (Fin 4) |
      IsPolynomiallyConvexDeg₁ (3 : ℕ∞) c.support} =
      {c : ↥(Sym.configSet ℂ 4) |
        IsPolynomiallyConvexDeg₁ (3 : ℕ∞) (symSupport (c : Sym ℂ 4))} := by
    ext c
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, hu, rfl⟩
      rwa [symSupport_finHomeomorphSymConfigSet]
    · intro hc
      refine ⟨e.symm c, ?_, e.apply_symm_apply c⟩
      rwa [← symSupport_finHomeomorphSymConfigSet, e.apply_symm_apply]
  have h := not_isOpen_isPolynomiallyConvexDeg₁_three_configSet
  rw [← him] at h
  exact h (e.isOpenMap _ hopen)

/-- **Erratum 3b (`n = 3`, unordered configuration space complement form)**: the locus of
non-$3$-polynomially convex configurations in `Topology.UnorderedConfigurationSpace ℂ (Fin 4)` is
**not closed**. -/
theorem not_isClosed_not_isPolynomiallyConvexDeg₁_three_unorderedConfig :
    ¬ IsClosed {c : Topology.UnorderedConfigurationSpace ℂ (Fin 4) |
      ¬ IsPolynomiallyConvexDeg₁ (3 : ℕ∞) c.support} := by
  intro hclosed
  apply not_isOpen_isPolynomiallyConvexDeg₁_three_unorderedConfig
  rw [← isClosed_compl_iff]
  convert hclosed using 1

/-- **Erratum 3b (`n = 3`, `Sym ℂ 4`)**: `nonConvexSymSet 3` is **not closed** in `Sym ℂ 4`. -/
theorem not_isClosed_nonConvexSymSet_three : ¬ IsClosed (nonConvexSymSet 3) := fun hclosed ↦
  not_isClosed_not_isPolynomiallyConvexDeg₁_three_configSet
    (by simpa [nonConvexSymSet_def] using hclosed.preimage continuous_subtype_val)

/-- **Erratum 3b (`n = 3`, `Sym ℂ 4` openness)**: the $3$-polynomially convex locus in
`Sym ℂ 4` is **not open**. -/
theorem not_isOpen_isPolynomiallyConvexDeg₁_three_sym :
    ¬ IsOpen {c : Sym ℂ 4 | IsPolynomiallyConvexDeg₁ (3 : ℕ∞) (symSupport c)} := by
  intro hopen
  apply not_isClosed_nonConvexSymSet_three
  rw [show nonConvexSymSet 3 =
      {c : Sym ℂ 4 | IsPolynomiallyConvexDeg₁ (3 : ℕ∞) (symSupport c)}ᶜ from by ext c; simp]
  exact hopen.isClosed_compl

/-- Under any `Φ : Sym ℂ 3 ≃ₜ (σ → ℝ)`, `Φ '' nonConvexSymSet 2` is not real algebraic. -/
theorem not_isAlgebraicSet_homeomorph_nonConvexSymSet_two {σ : Type*}
    (Φ : Sym ℂ 3 ≃ₜ (σ → ℝ)) :
    ¬ MvPolynomial.IsAlgebraicSet ℝ (Φ '' nonConvexSymSet 2) := fun halg ↦
  not_isClosed_nonConvexSymSet_two
    (by rw [← Φ.preimage_image (nonConvexSymSet 2)]; exact halg.isClosed.preimage Φ.continuous)

/-- Under the Vieta homeomorphism `symHomeomorphFin 2` and any `e : (Fin 3 → ℂ) ≃ₜ (Fin 6 → ℝ)`,
`(e ∘ symHomeomorphFin 2) '' nonConvexSymSet 2` is not real algebraic (`main.tex:496–497`). -/
theorem not_isAlgebraicSet_vieta_nonConvexSymSet_two (e : (Fin 3 → ℂ) ≃ₜ (Fin 6 → ℝ)) :
    ¬ MvPolynomial.IsAlgebraicSet ℝ ((e ∘ symHomeomorphFin 2) '' nonConvexSymSet 2) :=
  not_isAlgebraicSet_homeomorph_nonConvexSymSet_two ((symHomeomorphFin 2).trans e)

/-- Under any `Φ : Sym ℂ 4 ≃ₜ (σ → ℝ)`, `Φ '' nonConvexSymSet 3` is not real algebraic. -/
theorem not_isAlgebraicSet_homeomorph_nonConvexSymSet_three {σ : Type*}
    (Φ : Sym ℂ 4 ≃ₜ (σ → ℝ)) :
    ¬ MvPolynomial.IsAlgebraicSet ℝ (Φ '' nonConvexSymSet 3) := fun halg ↦
  not_isClosed_nonConvexSymSet_three
    (by rw [← Φ.preimage_image (nonConvexSymSet 3)]; exact halg.isClosed.preimage Φ.continuous)

/-- Under the Vieta homeomorphism `symHomeomorphFin 3` and any `e : (Fin 4 → ℂ) ≃ₜ (Fin 8 → ℝ)`,
`(e ∘ symHomeomorphFin 3) '' nonConvexSymSet 3` is not real algebraic (`main.tex:496–497`). -/
theorem not_isAlgebraicSet_vieta_nonConvexSymSet_three (e : (Fin 4 → ℂ) ≃ₜ (Fin 8 → ℝ)) :
    ¬ MvPolynomial.IsAlgebraicSet ℝ ((e ∘ symHomeomorphFin 3) '' nonConvexSymSet 3) :=
  not_isAlgebraicSet_homeomorph_nonConvexSymSet_three ((symHomeomorphFin 3).trans e)

/-- For $n = 2$, the non-$2$-convex locus in `Sym.configSet ℂ 3` is not `(Φ ∘ Subtype.val) ⁻¹' V`
for any `Φ : Sym ℂ 3 ≃ₜ (σ → ℝ)` and real algebraic set `V`. -/
theorem not_eq_preimage_isAlgebraicSet_configSet_two {σ : Type*}
    (Φ : Sym ℂ 3 ≃ₜ (σ → ℝ)) (V : Set (σ → ℝ)) (hV : MvPolynomial.IsAlgebraicSet ℝ V) :
    {c : ↥(Sym.configSet ℂ 3) |
      ¬ IsPolynomiallyConvexDeg₁ (2 : ℕ∞) (symSupport (c : Sym ℂ 3))} ≠
      (Φ ∘ Subtype.val) ⁻¹' V := fun heq ↦
  not_isClosed_not_isPolynomiallyConvexDeg₁_two_configSet
    (heq ▸ hV.isClosed.preimage (Φ.continuous.comp continuous_subtype_val))

/-- For $n = 3$, the non-$3$-convex locus in `Sym.configSet ℂ 4` is not `(Φ ∘ Subtype.val) ⁻¹' V`
for any `Φ : Sym ℂ 4 ≃ₜ (σ → ℝ)` and real algebraic set `V`. -/
theorem not_eq_preimage_isAlgebraicSet_configSet_three {σ : Type*}
    (Φ : Sym ℂ 4 ≃ₜ (σ → ℝ)) (V : Set (σ → ℝ)) (hV : MvPolynomial.IsAlgebraicSet ℝ V) :
    {c : ↥(Sym.configSet ℂ 4) |
      ¬ IsPolynomiallyConvexDeg₁ (3 : ℕ∞) (symSupport (c : Sym ℂ 4))} ≠
      (Φ ∘ Subtype.val) ⁻¹' V := fun heq ↦
  not_isClosed_not_isPolynomiallyConvexDeg₁_three_configSet
    (heq ▸ hV.isClosed.preimage (Φ.continuous.comp continuous_subtype_val))

/-- **Universal openness refutation in `Sym.configSet` (`main.tex:496–497`)**: it is false that
for all $n > 1$ the $n$-polynomially convex locus in `Sym.configSet ℂ (n + 1)` is open. -/
theorem refute_openness_isPolynomiallyConvexDegOne_configSet :
    ¬ ∀ (n : ℕ) (_hn : 1 < n), IsOpen {c : ↥(Sym.configSet ℂ (n + 1)) |
      IsPolynomiallyConvexDeg₁ (n : ℕ∞) (symSupport (c : Sym ℂ (n + 1)))} :=
  fun h ↦ not_isOpen_isPolynomiallyConvexDeg₁_two_configSet (h 2 (by decide))

/-- **Universal closed-complement refutation in `Sym.configSet` (`main.tex:496–497`)**:
it is false that for all $n > 1$ the non-$n$-convex locus in `Sym.configSet ℂ (n + 1)` is closed. -/
theorem refute_closedness_not_isPolynomiallyConvexDegOne_configSet :
    ¬ ∀ (n : ℕ) (_hn : 1 < n), IsClosed {c : ↥(Sym.configSet ℂ (n + 1)) |
      ¬ IsPolynomiallyConvexDeg₁ (n : ℕ∞) (symSupport (c : Sym ℂ (n + 1)))} :=
  fun h ↦ not_isClosed_not_isPolynomiallyConvexDeg₁_two_configSet (h 2 (by decide))

/-- **Universal openness refutation in `UnorderedConfigurationSpace` (`main.tex:496–497`)**:
it is false that for all $n > 1$ the $n$-polynomially convex locus is open. -/
theorem refute_openness_isPolynomiallyConvexDegOne_unorderedConfig :
    ¬ ∀ (n : ℕ) (_hn : 1 < n), IsOpen {c : Topology.UnorderedConfigurationSpace ℂ (Fin (n + 1)) |
      IsPolynomiallyConvexDeg₁ (n : ℕ∞) c.support} :=
  fun h ↦ not_isOpen_isPolynomiallyConvexDeg₁_two_unorderedConfig (h 2 (by decide))

/-- **Universal closed-complement refutation in `UnorderedConfigurationSpace`
(`main.tex:496–497`)**: it is false that for all $n > 1$ the non-$n$-convex locus is closed. -/
theorem refute_closedness_not_isPolynomiallyConvexDegOne_unorderedConfig :
    ¬ ∀ (n : ℕ) (_hn : 1 < n),
      IsClosed {c : Topology.UnorderedConfigurationSpace ℂ (Fin (n + 1)) |
        ¬ IsPolynomiallyConvexDeg₁ (n : ℕ∞) c.support} :=
  fun h ↦ not_isClosed_not_isPolynomiallyConvexDeg₁_two_unorderedConfig (h 2 (by decide))

/-- **Universal openness refutation in `Sym ℂ` (`main.tex:496–497`)**: it is false that for all
$n > 1$ the $n$-polynomially convex locus in `Sym ℂ (n + 1)` is open. -/
theorem refute_openness_isPolynomiallyConvexDegOne_sym :
    ¬ ∀ (n : ℕ) (_hn : 1 < n), IsOpen {c : Sym ℂ (n + 1) |
      IsPolynomiallyConvexDeg₁ (n : ℕ∞) (symSupport c)} :=
  fun h ↦ not_isOpen_isPolynomiallyConvexDeg₁_two_sym (h 2 (by decide))

/-- **Universal closed-complement refutation in `Sym ℂ` (`main.tex:496–497`)**: it is false that
for all $n > 1$ `nonConvexSymSet n` is closed in `Sym ℂ (n + 1)`. -/
theorem refute_closedness_nonConvexSymSet :
    ¬ ∀ (n : ℕ) (_hn : 1 < n), IsClosed {c : Sym ℂ (n + 1) |
      ¬ IsPolynomiallyConvexDeg₁ (n : ℕ∞) (symSupport c)} :=
  fun h ↦ not_isClosed_nonConvexSymSet_two (h 2 (by decide))

/-- **Universal real-algebraic refutation in `Sym ℂ` (`main.tex:496–497`)**: there is no
`e : (Fin (n + 1) → ℂ) ≃ₜ (Fin (2 * (n + 1)) → ℝ)` making the Vieta image of `nonConvexSymSet n`
a real algebraic set (`MvPolynomial.IsAlgebraicSet ℝ`) for all $n > 1$. -/
theorem refute_realAlgebraic_nonConvexSymSet :
    ¬ ∀ (n : ℕ) (_hn : 1 < n),
      ∃ e : (Fin (n + 1) → ℂ) ≃ₜ (Fin (2 * (n + 1)) → ℝ),
        MvPolynomial.IsAlgebraicSet ℝ ((e ∘ symHomeomorphFin n) '' nonConvexSymSet n) :=
  fun h ↦ let ⟨e, he⟩ := h 2 (by decide); not_isAlgebraicSet_vieta_nonConvexSymSet_two e he

/-- **Universal real-algebraic refutation for any Vieta coordinate family**: for every
`e : ∀ n, (Fin (n + 1) → ℂ) ≃ₜ (Fin (2 * (n + 1)) → ℝ)`, it is false that
`(e n ∘ symHomeomorphFin n) '' nonConvexSymSet n` is real algebraic for all $n > 1$. -/
theorem refute_realAlgebraic_vieta_nonConvexSymSet
    (e : ∀ n : ℕ, (Fin (n + 1) → ℂ) ≃ₜ (Fin (2 * (n + 1)) → ℝ)) :
    ¬ ∀ (n : ℕ) (_hn : 1 < n),
      MvPolynomial.IsAlgebraicSet ℝ ((e n ∘ symHomeomorphFin n) '' nonConvexSymSet n) :=
  fun h ↦ refute_realAlgebraic_nonConvexSymSet fun n hn ↦ ⟨e n, h n hn⟩

end Papers.arxiv_2403_14529
