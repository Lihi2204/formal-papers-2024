module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaikishan, Sneh Lata, Dinesh Singh, "A
   several variables Kowalski-S\lodkowski theorem for topological spaces", arXiv:2410.04131,
   https://arxiv.org/abs/2410.04131. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2410_04131.PolydiscHardyDensity
public import Papers.arxiv_2410_04131.TopologicalKS

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Ring.Basic

/-!
# Polydisc Hardy-Space Kowalski–Słodkowski Theorem and Weighted Composition Operators

This module formalizes Corollary 3.6 (`\label{5.3}`, `KS-several-variables-3.tex`, lines 431–441)
and Theorem 3.8 (`\label{w-comp}`, `KS-several-variables-3.tex`, lines 461–473) of Jaikishan,
Sneh Lata, and Dinesh Singh, *"A several variables Kowalski-Słodkowski theorem for topological
spaces"* (`arXiv:2410.04131`), strictly under standard Lean axioms:

1. **Characters of $\mathbb{C}^m$** (`algHom_pi_complex_eq_eval`,
   `inner_euclideanSpace_single_eq_apply`): every unital complex algebra homomorphism
   $\phi : \mathbb{C}^m \to \mathbb{C}$ is coordinate evaluation $v \mapsto v_k =
   \langle e_k, v \rangle$ (matching the paper's first-argument-linear notation
   $\langle v, e_k \rangle_{\mathbb{C}^m}$).
2. **Corollary 3.6**: Characterization of continuous (weak-* continuous for
   $p = \infty$) Kowalski–Słodkowski functionals on vector-valued polydisc Hardy spaces
   $H^p(\mathbb{D}^n, \mathbb{C}^m)$ for all $0 < p \le \infty$
   (`corollary_3_6_vector_polydiscHardy`, `corollary_3_6_vector_polydiscHInfty`), together with
   their scalar specializations (`scalar_polydiscHardy_ks`, `scalar_polydiscHInfty_ks`).
3. **Theorem 3.8**: Characterization of weighted composition operators
   $T : H^p(\mathbb{D}^n) \to H^q(\mathbb{D}^m)$ among continuous maps (weak-* topology on
   $H^\infty(\mathbb{D}^n)$ when $p = \infty$) for all four combinations of $0 < p, q \le \infty$
   (`weighted_composition_polydiscHardy_to_polydiscHardy`,
   `weighted_composition_polydiscHInfty_to_polydiscHardy`,
   `weighted_composition_polydiscHardy_to_polydiscHInfty`,
   `weighted_composition_polydiscHInfty_to_polydiscHInfty`).
-/

public section

open Filter Function Metric Set Topology

namespace Papers.arxiv_2410_04131

/-! ### 1. Algebra Characters of $\mathbb{C}^m$ and Vector-Valued Polynomial Embeddings -/

/-- Every unital $\mathbb{C}$-algebra homomorphism on `Fin m → ℂ` is evaluation at some
coordinate `k : Fin m`. -/
theorem algHom_pi_complex_eq_eval {m : ℕ} (φ : (Fin m → ℂ) →ₐ[ℂ] ℂ) :
    ∃ k : Fin m, ∀ v : Fin m → ℂ, φ v = v k := by
  let e : Fin m → (Fin m → ℂ) := fun j ↦ Pi.single j (1 : ℂ)
  have hsum_one : (∑ k : Fin m, e k) = 1 := by
    ext i
    simp [e, Finset.sum_apply, Pi.single_apply]
  have hsum_φ : ∑ k : Fin m, φ (e k) = 1 := by
    rw [← map_sum, hsum_one, map_one]
  have hex : ∃ k : Fin m, φ (e k) ≠ 0 := by
    by_contra! hzero
    rw [Finset.sum_eq_zero fun k _ ↦ hzero k] at hsum_φ
    exact zero_ne_one hsum_φ
  obtain ⟨k, hk_ne⟩ := hex
  have hidem : ∀ j : Fin m, e j * e j = e j := by
    intro j
    ext i
    by_cases h : i = j <;> simp [e, h]
  have hk_one : φ (e k) = 1 := by
    have hsq : φ (e k) * φ (e k) = φ (e k) := by
      rw [← map_mul, hidem k]
    exact mul_right_cancel₀ hk_ne (by rw [hsq, one_mul])
  have hne_zero : ∀ j : Fin m, j ≠ k → φ (e j) = 0 := by
    intro j hjk
    have hmul0 : e j * e k = 0 := by
      ext i
      by_cases hij : i = j
      · subst hij; simp [e, hjk]
      · simp [e, Pi.single_apply, hij]
    have hφ0 : φ (e j) * φ (e k) = 0 := by
      rw [← map_mul, hmul0, map_zero]
    rwa [hk_one, mul_one] at hφ0
  refine ⟨k, fun v ↦ ?_⟩
  have hv : v = ∑ j : Fin m, v j • e j := by
    ext i
    simp [e, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  rw [Finset.sum_eq_single k]
  · rw [map_smul, smul_eq_mul, hk_one, mul_one]
  · intro j _ hjk
    rw [map_smul, smul_eq_mul, hne_zero j hjk, mul_zero]
  · intro hk_abs
    exact absurd (Finset.mem_univ k) hk_abs

/-- In `EuclideanSpace ℂ (Fin m)`, the inner product with the standard basis vector
`EuclideanSpace.single k 1` extracts the `k`-th coordinate (Mathlib's `inner` is conjugate-linear
in the first slot and linear in the second, matching the paper's first-argument-linear notation
`⟨v, e_k⟩`). -/
theorem inner_euclideanSpace_single_eq_apply {m : ℕ} (k : Fin m) (v : Fin m → ℂ) :
    inner ℂ (EuclideanSpace.single k (1 : ℂ)) (WithLp.toLp 2 v) = v k := by
  rw [EuclideanSpace.inner_single_left, map_one, one_mul]

/-- Extract the `j`-th scalar complex polynomial from a `Fin m → ℂ`-valued multivariate
polynomial. -/
noncomputable def coordScalarPoly {n m : ℕ} (P : AMvPoly n (Fin m → ℂ)) (j : Fin m) :
    MvPolynomial (Fin n) ℂ :=
  P.coeff.sum fun α a ↦ MvPolynomial.monomial α (a j)

theorem coordScalarPoly_def {n m : ℕ} (P : AMvPoly n (Fin m → ℂ)) (j : Fin m) :
    coordScalarPoly P j = P.coeff.sum fun α a ↦ MvPolynomial.monomial α (a j) := by
  rfl

@[simp]
theorem coordScalarPoly_zero {n m : ℕ} (j : Fin m) :
    coordScalarPoly (0 : AMvPoly n (Fin m → ℂ)) j = 0 := by
  simp [coordScalarPoly]

@[simp]
theorem eval_coordScalarPoly {n m : ℕ} (z : Fin n → ℂ) (P : AMvPoly n (Fin m → ℂ)) (j : Fin m) :
    MvPolynomial.eval z (coordScalarPoly P j) = evalAMvPoly z P j := by
  rw [coordScalarPoly_def, Finsupp.sum, map_sum, evalAMvPoly_def, Finsupp.sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [MvPolynomial.eval_monomial, Pi.smul_apply, smul_eq_mul, multiPow_def, mul_comm,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]

private noncomputable def ofCoordScalarPoly {n m : ℕ} (q : Fin m → MvPolynomial (Fin n) ℂ) :
    AMvPoly n (Fin m → ℂ) :=
  ∑ j : Fin m, ∑ β ∈ (q j).support,
    AddMonoidAlgebra.single β (Pi.single j ((q j).coeff β))

private lemma coeff_finset_sum_amv {n m : ℕ} {ι : Type} (s : Finset ι)
    (f : ι → AMvPoly n (Fin m → ℂ)) (α : Fin n →₀ ℕ) :
    (∑ i ∈ s, f i).coeff α = ∑ i ∈ s, (f i).coeff α := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

private lemma coeff_ofCoordScalarPoly {n m : ℕ} (q : Fin m → MvPolynomial (Fin n) ℂ)
    (α : Fin n →₀ ℕ) (j : Fin m) :
    (ofCoordScalarPoly q).coeff α j = (q j).coeff α := by
  classical
  rw [ofCoordScalarPoly, coeff_finset_sum_amv, Finset.sum_apply]
  simp_rw [coeff_finset_sum_amv, Finset.sum_apply]
  rw [Finset.sum_eq_single j]
  · by_cases hα : α ∈ (q j).support
    · rw [Finset.sum_eq_single α]
      · simp [AddMonoidAlgebra.coeff_single]
      · intro β _ hβα
        simp [AddMonoidAlgebra.coeff_single, hβα]
      · intro hnot; exact absurd hα hnot
    · rw [Finset.sum_eq_zero]
      · exact (MvPolynomial.notMem_support_iff.mp hα).symm
      · intro β hβ
        have hβα : β ≠ α := fun h ↦ hα (h ▸ hβ)
        simp [AddMonoidAlgebra.coeff_single, hβα]
  · intro i _ hij
    exact Finset.sum_eq_zero fun β _ ↦ by
      by_cases hβα : β = α
      · subst hβα; simp [AddMonoidAlgebra.coeff_single, hij.symm]
      · simp [AddMonoidAlgebra.coeff_single, hβα]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma coordScalarPoly_ofCoordScalarPoly {n m : ℕ}
    (q : Fin m → MvPolynomial (Fin n) ℂ) (j : Fin m) :
    coordScalarPoly (ofCoordScalarPoly q) j = q j := by
  classical
  ext α
  rw [coordScalarPoly_def, Finsupp.sum, MvPolynomial.coeff_sum]
  by_cases hα : α ∈ (ofCoordScalarPoly q).coeff.support
  · rw [Finset.sum_eq_single α]
    · simp [MvPolynomial.coeff_monomial, coeff_ofCoordScalarPoly]
    · intro β _ hβα
      simp [MvPolynomial.coeff_monomial, hβα]
    · intro hnot; exact absurd hα hnot
  · rw [Finset.sum_eq_zero]
    · have h0 : (ofCoordScalarPoly q).coeff α = 0 := Finsupp.notMem_support_iff.mp hα
      have h0j : (ofCoordScalarPoly q).coeff α j = 0 := congrFun h0 j
      rw [coeff_ofCoordScalarPoly] at h0j
      exact h0j.symm
    · intro β hβ
      have hβα : β ≠ α := fun h ↦ hα (h ▸ hβ)
      simp [MvPolynomial.coeff_monomial, hβα]

/-- Embedding of $\mathbb{C}^m$-valued multivariate polynomials into the vector-valued polydisc
Hardy space `Fin m → PolydiscHardy p n` ($0 < p < \infty$). -/
noncomputable def polyToVectorPolydiscHardy (p : ℝ) (n m : ℕ) [Fact (0 < p)]
    (P : AMvPoly n (Fin m → ℂ)) : Fin m → PolydiscHardy p n :=
  fun j ↦ mvPolyToPolydiscHardy p n (coordScalarPoly P j)

theorem polyToVectorPolydiscHardy_def (p : ℝ) (n m : ℕ) [Fact (0 < p)]
    (P : AMvPoly n (Fin m → ℂ)) :
    polyToVectorPolydiscHardy p n m P =
      fun j ↦ mvPolyToPolydiscHardy p n (coordScalarPoly P j) := by
  rfl

@[simp]
theorem polyToVectorPolydiscHardy_zero (p : ℝ) (n m : ℕ) [Fact (0 < p)] :
    polyToVectorPolydiscHardy p n m 0 = 0 := by
  ext j z
  simp [polyToVectorPolydiscHardy]

@[simp]
theorem polyToVectorPolydiscHardy_apply_of_mem (p : ℝ) (n m : ℕ) [Fact (0 < p)]
    (P : AMvPoly n (Fin m → ℂ)) (j : Fin m) {z : Fin n → ℂ} (hz : z ∈ unitPolydisc n) :
    polyToVectorPolydiscHardy p n m P j z = evalAMvPoly z P j := by
  rw [polyToVectorPolydiscHardy_def, mvPolyToPolydiscHardy_apply_of_mem p n _ hz,
    eval_coordScalarPoly]

/-- Embedding of $\mathbb{C}^m$-valued multivariate polynomials into the weak-* vector-valued
polydisc Hardy space `Fin m → PolydiscHInfty n` ($p = \infty$). -/
noncomputable def polyToVectorPolydiscHInfty (n m : ℕ)
    (P : AMvPoly n (Fin m → ℂ)) : Fin m → PolydiscHInfty n :=
  fun j ↦ mvPolyToPolydiscHInfty n (coordScalarPoly P j)

theorem polyToVectorPolydiscHInfty_def (n m : ℕ) (P : AMvPoly n (Fin m → ℂ)) :
    polyToVectorPolydiscHInfty n m P =
      fun j ↦ mvPolyToPolydiscHInfty n (coordScalarPoly P j) := by
  rfl

@[simp]
theorem polyToVectorPolydiscHInfty_zero (n m : ℕ) :
    polyToVectorPolydiscHInfty n m 0 = 0 := by
  ext j z
  simp [polyToVectorPolydiscHInfty]

@[simp]
theorem polyToVectorPolydiscHInfty_apply_of_mem (n m : ℕ)
    (P : AMvPoly n (Fin m → ℂ)) (j : Fin m) {z : Fin n → ℂ} (hz : z ∈ unitPolydisc n) :
    polyToVectorPolydiscHInfty n m P j z = evalAMvPoly z P j := by
  rw [polyToVectorPolydiscHInfty_def, mvPolyToPolydiscHInfty_apply_of_mem n _ hz,
    eval_coordScalarPoly]

private lemma dense_range_polyToVectorPolydiscHardy (p : ℝ) (n m : ℕ) [Fact (0 < p)] :
    Dense (Set.range (polyToVectorPolydiscHardy p n m)) := by
  have hrange : Set.range (polyToVectorPolydiscHardy p n m) =
      Set.univ.pi (fun _ : Fin m ↦ Set.range (mvPolyToPolydiscHardy p n)) := by
    ext f
    simp only [Set.mem_range, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · rintro ⟨P, rfl⟩ j
      exact ⟨coordScalarPoly P j, rfl⟩
    · intro h
      choose q hq using h
      refine ⟨ofCoordScalarPoly q, funext fun j ↦ ?_⟩
      change mvPolyToPolydiscHardy p n (coordScalarPoly (ofCoordScalarPoly q) j) = f j
      rw [coordScalarPoly_ofCoordScalarPoly, hq j]
  rw [hrange, dense_iff_closure_eq, closure_pi_set]
  simp [(dense_range_mvPolyToPolydiscHardy p n).closure_eq]

private lemma dense_range_polyToVectorPolydiscHInfty (n m : ℕ) :
    Dense (Set.range (polyToVectorPolydiscHInfty n m)) := by
  have hrange : Set.range (polyToVectorPolydiscHInfty n m) =
      Set.univ.pi (fun _ : Fin m ↦ Set.range (mvPolyToPolydiscHInfty n)) := by
    ext f
    simp only [Set.mem_range, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · rintro ⟨P, rfl⟩ j
      exact ⟨coordScalarPoly P j, rfl⟩
    · intro h
      choose q hq using h
      refine ⟨ofCoordScalarPoly q, funext fun j ↦ ?_⟩
      change mvPolyToPolydiscHInfty n (coordScalarPoly (ofCoordScalarPoly q) j) = f j
      rw [coordScalarPoly_ofCoordScalarPoly, hq j]
  rw [hrange, dense_iff_closure_eq, closure_pi_set]
  simp [(dense_range_mvPolyToPolydiscHInfty n).closure_eq]

private lemma unitPolydisc_eq_pi (n : ℕ) :
    unitPolydisc n = Set.univ.pi (fun _ : Fin n ↦ Metric.ball (0 : ℂ) 1) := by
  ext z
  simp [mem_unitPolydisc_iff, Metric.mem_ball]

/-! ### 2. Corollary 3.6: Vector-Valued Polydisc Hardy Spaces -/

/-- Sharp spectral form of **Corollary 3.6** for $0 < p < \infty$: replacing
literal vanishing `HasZeroIn` by point non-invertibility `HasNonUnitIn` yields the non-vacuous
vector-valued result for all $n, m \ge 1$. -/
theorem corollary_3_6_vector_polydiscHardy_spectral {p : ℝ} {n m : ℕ} [Fact (0 < p)]
    (Λ : (Fin m → PolydiscHardy p n) → ℂ)
    (hcont : Continuous Λ)
    (hne : ∃ f : Fin m → PolydiscHardy p n, Λ f ≠ 0)
    (h0 : Λ 0 = 0)
    (hnonunit : ∀ P Q : AMvPoly n (Fin m → ℂ),
      HasNonUnitIn (unitPolydisc n)
        (algebraMap ℂ (AMvPoly n (Fin m → ℂ))
          (Λ (polyToVectorPolydiscHardy p n m P) - Λ (polyToVectorPolydiscHardy p n m Q)) -
          (P - Q))) :
    ∃ (w : Fin n → ℂ) (_ : w ∈ unitPolydisc n) (k : Fin m),
      ∀ f : Fin m → PolydiscHardy p n,
        Λ f = f k w ∧
          Λ f = inner ℂ (EuclideanSpace.single k (1 : ℂ)) (WithLp.toLp 2 (fun j ↦ f j w)) := by
  have heval_poly : ∀ (P : AMvPoly n (Fin m → ℂ)) (z : unitPolydisc n),
      (fun j ↦ polyToVectorPolydiscHardy p n m P j z.1) = evalAMvPoly z.1 P := fun P z ↦
    funext fun j ↦ polyToVectorPolydiscHardy_apply_of_mem p n m P j z.2
  have heval_cont : ∀ z : unitPolydisc n,
      Continuous (fun f : Fin m → PolydiscHardy p n ↦ fun j ↦ f j z.1) := fun z ↦
    continuous_pi fun j ↦
      ((PolydiscHardy.evalCLM p n z.1).continuous.comp (continuous_apply j)).congr fun f ↦
        PolydiscHardy.evalCLM_apply p n z.1 (f j)
  have h0_poly : Λ (polyToVectorPolydiscHardy p n m 0) = 0 := by
    rw [polyToVectorPolydiscHardy_zero, h0]
  obtain ⟨w, hw, φ, hrepr⟩ := topological_ks_spectral_pi
    (Ds := fun _ : Fin n ↦ Metric.ball (0 : ℂ) 1)
    (fun _ ↦ Metric.isBounded_ball)
    (X := Fin m → PolydiscHardy p n)
    (evalX := fun f z j ↦ f j z.1)
    (polyX := polyToVectorPolydiscHardy p n m)
    (fun P z ↦ heval_poly P ⟨z.1, (unitPolydisc_eq_pi n).symm ▸ z.2⟩)
    (fun z ↦ heval_cont ⟨z.1, (unitPolydisc_eq_pi n).symm ▸ z.2⟩)
    (dense_range_polyToVectorPolydiscHardy p n m)
    Λ hcont hne h0_poly
    (fun P Q ↦ by rw [← unitPolydisc_eq_pi]; exact hnonunit P Q)
  obtain ⟨k, hk⟩ := algHom_pi_complex_eq_eval φ
  refine ⟨w, (unitPolydisc_eq_pi n).symm ▸ hw, k, fun f ↦ ?_⟩
  have hval : Λ f = f k w := by
    rw [hrepr f, hk]
  exact ⟨hval, hval.trans (inner_euclideanSpace_single_eq_apply k (fun j ↦ f j w)).symm⟩

/-- **Corollary 3.6 for $0 < p < \infty$**: every non-zero continuous map
$\Lambda : H^p(\mathbb{D}^n, \mathbb{C}^m) \to \mathbb{C}$ with $\Lambda(0) = 0$ such that
$(\Lambda(P) - \Lambda(Q)) \mathbf{1} - (P - Q)$ always has a zero in $\mathbb{D}^n$ for
$P, Q \in \mathcal{P}_n^{\mathbb{C}^m}$ has the form
$\Lambda(f) = f_k(w) = \langle e_k, f(w) \rangle$ for some $w \in \mathbb{D}^n$ and
$k \in \mathrm{Fin}\,m$. -/
theorem corollary_3_6_vector_polydiscHardy {p : ℝ} {n m : ℕ} [Fact (0 < p)]
    (Λ : (Fin m → PolydiscHardy p n) → ℂ)
    (hcont : Continuous Λ)
    (hne : ∃ f : Fin m → PolydiscHardy p n, Λ f ≠ 0)
    (h0 : Λ 0 = 0)
    (hzero : ∀ P Q : AMvPoly n (Fin m → ℂ),
      HasZeroIn (unitPolydisc n)
        (algebraMap ℂ (AMvPoly n (Fin m → ℂ))
          (Λ (polyToVectorPolydiscHardy p n m P) - Λ (polyToVectorPolydiscHardy p n m Q)) -
          (P - Q))) :
    ∃ (w : Fin n → ℂ) (_ : w ∈ unitPolydisc n) (k : Fin m),
      ∀ f : Fin m → PolydiscHardy p n,
        Λ f = f k w ∧
          Λ f = inner ℂ (EuclideanSpace.single k (1 : ℂ)) (WithLp.toLp 2 (fun j ↦ f j w)) := by
  have hne_m : Nonempty (Fin m) := by
    by_contra hm
    have : IsEmpty (Fin m) := not_nonempty_iff.mp hm
    obtain ⟨f, hf⟩ := hne
    exact hf ((Subsingleton.elim f 0).symm ▸ h0)
  exact corollary_3_6_vector_polydiscHardy_spectral Λ hcont hne h0 fun P Q ↦
    (hzero P Q).hasNonUnitIn

/-- Sharp spectral form of **Corollary 3.6** for $p = \infty$ (weak-* topology):
replacing literal vanishing `HasZeroIn` by `HasNonUnitIn` yields the non-vacuous vector-valued
result for all $n, m \ge 1$. -/
theorem corollary_3_6_vector_polydiscHInfty_spectral {n m : ℕ}
    (Λ : (Fin m → PolydiscHInfty n) → ℂ)
    (hcont : Continuous Λ)
    (hne : ∃ f : Fin m → PolydiscHInfty n, Λ f ≠ 0)
    (h0 : Λ 0 = 0)
    (hnonunit : ∀ P Q : AMvPoly n (Fin m → ℂ),
      HasNonUnitIn (unitPolydisc n)
        (algebraMap ℂ (AMvPoly n (Fin m → ℂ))
          (Λ (polyToVectorPolydiscHInfty n m P) - Λ (polyToVectorPolydiscHInfty n m Q)) -
          (P - Q))) :
    ∃ (w : Fin n → ℂ) (_ : w ∈ unitPolydisc n) (k : Fin m),
      ∀ f : Fin m → PolydiscHInfty n,
        Λ f = f k w ∧
          Λ f = inner ℂ (EuclideanSpace.single k (1 : ℂ)) (WithLp.toLp 2 (fun j ↦ f j w)) := by
  have heval_poly : ∀ (P : AMvPoly n (Fin m → ℂ)) (z : unitPolydisc n),
      (fun j ↦ polyToVectorPolydiscHInfty n m P j z.1) = evalAMvPoly z.1 P := fun P z ↦
    funext fun j ↦ polyToVectorPolydiscHInfty_apply_of_mem n m P j z.2
  have heval_cont : ∀ z : unitPolydisc n,
      Continuous (fun f : Fin m → PolydiscHInfty n ↦ fun j ↦ f j z.1) := fun z ↦
    continuous_pi fun j ↦ (PolydiscHInfty.continuous_eval z.1 z.2).comp (continuous_apply j)
  have h0_poly : Λ (polyToVectorPolydiscHInfty n m 0) = 0 := by
    rw [polyToVectorPolydiscHInfty_zero, h0]
  obtain ⟨w, hw, φ, hrepr⟩ := topological_ks_spectral_pi
    (Ds := fun _ : Fin n ↦ Metric.ball (0 : ℂ) 1)
    (fun _ ↦ Metric.isBounded_ball)
    (X := Fin m → PolydiscHInfty n)
    (evalX := fun f z j ↦ f j z.1)
    (polyX := polyToVectorPolydiscHInfty n m)
    (fun P z ↦ heval_poly P ⟨z.1, (unitPolydisc_eq_pi n).symm ▸ z.2⟩)
    (fun z ↦ heval_cont ⟨z.1, (unitPolydisc_eq_pi n).symm ▸ z.2⟩)
    (dense_range_polyToVectorPolydiscHInfty n m)
    Λ hcont hne h0_poly
    (fun P Q ↦ by rw [← unitPolydisc_eq_pi]; exact hnonunit P Q)
  obtain ⟨k, hk⟩ := algHom_pi_complex_eq_eval φ
  refine ⟨w, (unitPolydisc_eq_pi n).symm ▸ hw, k, fun f ↦ ?_⟩
  have hval : Λ f = f k w := by
    rw [hrepr f, hk]
  exact ⟨hval, hval.trans (inner_euclideanSpace_single_eq_apply k (fun j ↦ f j w)).symm⟩

/-- **Corollary 3.6 for $p = \infty$ (weak-* topology)**: every non-zero
weak-* continuous map $\Lambda : H^\infty(\mathbb{D}^n, \mathbb{C}^m) \to \mathbb{C}$ with
$\Lambda(0) = 0$ such that $(\Lambda(P) - \Lambda(Q)) \mathbf{1} - (P - Q)$ always has a zero in
$\mathbb{D}^n$ for $P, Q \in \mathcal{P}_n^{\mathbb{C}^m}$ has the form
$\Lambda(f) = f_k(w) = \langle e_k, f(w) \rangle$ for some $w \in \mathbb{D}^n$ and
$k \in \mathrm{Fin}\,m$. -/
theorem corollary_3_6_vector_polydiscHInfty {n m : ℕ}
    (Λ : (Fin m → PolydiscHInfty n) → ℂ)
    (hcont : Continuous Λ)
    (hne : ∃ f : Fin m → PolydiscHInfty n, Λ f ≠ 0)
    (h0 : Λ 0 = 0)
    (hzero : ∀ P Q : AMvPoly n (Fin m → ℂ),
      HasZeroIn (unitPolydisc n)
        (algebraMap ℂ (AMvPoly n (Fin m → ℂ))
          (Λ (polyToVectorPolydiscHInfty n m P) - Λ (polyToVectorPolydiscHInfty n m Q)) -
          (P - Q))) :
    ∃ (w : Fin n → ℂ) (_ : w ∈ unitPolydisc n) (k : Fin m),
      ∀ f : Fin m → PolydiscHInfty n,
        Λ f = f k w ∧
          Λ f = inner ℂ (EuclideanSpace.single k (1 : ℂ)) (WithLp.toLp 2 (fun j ↦ f j w)) := by
  have hne_m : Nonempty (Fin m) := by
    by_contra hm
    have : IsEmpty (Fin m) := not_nonempty_iff.mp hm
    obtain ⟨f, hf⟩ := hne
    exact hf ((Subsingleton.elim f 0).symm ▸ h0)
  exact corollary_3_6_vector_polydiscHInfty_spectral Λ hcont hne h0 fun P Q ↦
    (hzero P Q).hasNonUnitIn

/-- Scalar ($m = 1$) specialization of Corollary 3.6 for `PolydiscHardy p n` ($0 < p < \infty$). -/
theorem scalar_polydiscHardy_ks {p : ℝ} {n : ℕ} [Fact (0 < p)]
    (Λ : PolydiscHardy p n → ℂ)
    (hcont : Continuous Λ)
    (hne : ∃ f : PolydiscHardy p n, Λ f ≠ 0)
    (h0 : Λ 0 = 0)
    (hzero : ∀ P Q : MvPolynomial (Fin n) ℂ,
      ∃ z ∈ unitPolydisc n,
        MvPolynomial.eval z
          (MvPolynomial.C (Λ (mvPolyToPolydiscHardy p n P) - Λ (mvPolyToPolydiscHardy p n Q)) -
            (P - Q)) = 0) :
    ∃ w ∈ unitPolydisc n, ∀ f : PolydiscHardy p n, Λ f = f w := by
  let Λ₁ : (Fin 1 → PolydiscHardy p n) → ℂ := fun f ↦ Λ (f 0)
  have hcont₁ : Continuous Λ₁ := hcont.comp (continuous_apply 0)
  have hne₁ : ∃ f : Fin 1 → PolydiscHardy p n, Λ₁ f ≠ 0 := by
    obtain ⟨f, hf⟩ := hne
    exact ⟨fun _ ↦ f, hf⟩
  have h0₁ : Λ₁ 0 = 0 := h0
  have hzero₁ : ∀ P Q : AMvPoly n (Fin 1 → ℂ),
      HasZeroIn (unitPolydisc n)
        (algebraMap ℂ (AMvPoly n (Fin 1 → ℂ))
          (Λ₁ (polyToVectorPolydiscHardy p n 1 P) - Λ₁ (polyToVectorPolydiscHardy p n 1 Q)) -
          (P - Q)) := by
    intro P Q
    obtain ⟨z, hz, hzeq⟩ := hzero (coordScalarPoly P 0) (coordScalarPoly Q 0)
    rw [hasZeroIn_iff]
    refine ⟨z, hz, funext fun j ↦ ?_⟩
    fin_cases j
    simp only [map_sub, AlgHom.commutes, Pi.sub_apply, Pi.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply, Pi.zero_apply]
    simp only [map_sub, MvPolynomial.eval_C, eval_coordScalarPoly] at hzeq
    exact hzeq
  obtain ⟨w, hw, k, hk⟩ := corollary_3_6_vector_polydiscHardy Λ₁ hcont₁ hne₁ h0₁ hzero₁
  refine ⟨w, hw, fun f ↦ ?_⟩
  exact (hk (fun _ ↦ f)).1

/-- Scalar ($m = 1$) specialization of Corollary 3.6 for `PolydiscHInfty n`
($p = \infty$, weak-* topology). -/
theorem scalar_polydiscHInfty_ks {n : ℕ}
    (Λ : PolydiscHInfty n → ℂ)
    (hcont : Continuous Λ)
    (hne : ∃ f : PolydiscHInfty n, Λ f ≠ 0)
    (h0 : Λ 0 = 0)
    (hzero : ∀ P Q : MvPolynomial (Fin n) ℂ,
      ∃ z ∈ unitPolydisc n,
        MvPolynomial.eval z
          (MvPolynomial.C (Λ (mvPolyToPolydiscHInfty n P) - Λ (mvPolyToPolydiscHInfty n Q)) -
            (P - Q)) = 0) :
    ∃ w ∈ unitPolydisc n, ∀ f : PolydiscHInfty n, Λ f = f w := by
  let Λ₁ : (Fin 1 → PolydiscHInfty n) → ℂ := fun f ↦ Λ (f 0)
  have hcont₁ : Continuous Λ₁ := hcont.comp (continuous_apply 0)
  have hne₁ : ∃ f : Fin 1 → PolydiscHInfty n, Λ₁ f ≠ 0 := by
    obtain ⟨f, hf⟩ := hne
    exact ⟨fun _ ↦ f, hf⟩
  have h0₁ : Λ₁ 0 = 0 := h0
  have hzero₁ : ∀ P Q : AMvPoly n (Fin 1 → ℂ),
      HasZeroIn (unitPolydisc n)
        (algebraMap ℂ (AMvPoly n (Fin 1 → ℂ))
          (Λ₁ (polyToVectorPolydiscHInfty n 1 P) - Λ₁ (polyToVectorPolydiscHInfty n 1 Q)) -
          (P - Q)) := by
    intro P Q
    obtain ⟨z, hz, hzeq⟩ := hzero (coordScalarPoly P 0) (coordScalarPoly Q 0)
    rw [hasZeroIn_iff]
    refine ⟨z, hz, funext fun j ↦ ?_⟩
    fin_cases j
    simp only [map_sub, AlgHom.commutes, Pi.sub_apply, Pi.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply, Pi.zero_apply]
    simp only [map_sub, MvPolynomial.eval_C, eval_coordScalarPoly] at hzeq
    exact hzeq
  obtain ⟨w, hw, k, hk⟩ := corollary_3_6_vector_polydiscHInfty Λ₁ hcont₁ hne₁ h0₁ hzero₁
  refine ⟨w, hw, fun f ↦ ?_⟩
  exact (hk (fun _ ↦ f)).1

/-! ### 3. Theorem 3.8: Weighted Composition Operators Between Hardy Spaces -/

private lemma weighted_composition_of_scalar_ks {n m : ℕ} {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    (x0 : X) (y0 : Y)
    (evalX : X → (Fin n → ℂ) → ℂ)
    (evalY : Y → (Fin m → ℂ) → ℂ)
    (polyX : MvPolynomial (Fin n) ℂ → X)
    (hevalX_poly : ∀ (P : MvPolynomial (Fin n) ℂ) {z : Fin n → ℂ},
      z ∈ unitPolydisc n → evalX (polyX P) z = MvPolynomial.eval z P)
    (hevalY_cont : ∀ w ∈ unitPolydisc m, Continuous (fun g : Y ↦ evalY g w))
    (hevalY_diff : ∀ g : Y, DifferentiableOn ℂ (evalY g) (unitPolydisc m))
    (hKS : ∀ Λ : X → ℂ, Continuous Λ → (∃ f : X, Λ f ≠ 0) → Λ x0 = 0 →
      (∀ P Q : MvPolynomial (Fin n) ℂ,
        ∃ z ∈ unitPolydisc n,
          MvPolynomial.eval z (MvPolynomial.C (Λ (polyX P) - Λ (polyX Q)) - (P - Q)) = 0) →
      ∃ ζ ∈ unitPolydisc n, ∀ f : X, Λ f = evalX f ζ)
    (T : X → Y) (hcont : Continuous T) (h0 : T x0 = y0)
    (h0_evalY : ∀ w ∈ unitPolydisc m, evalY y0 w = 0)
    (h1_ne : ∀ w ∈ unitPolydisc m, evalY (T (polyX 1)) w ≠ 0)
    (hzero : ∀ (P Q : MvPolynomial (Fin n) ℂ) (w : Fin m → ℂ), w ∈ unitPolydisc m →
      ∃ z ∈ unitPolydisc n,
        MvPolynomial.eval z
          (MvPolynomial.C (evalY (T (polyX P)) w - evalY (T (polyX Q)) w) -
            MvPolynomial.C (evalY (T (polyX 1)) w) * (P - Q)) = 0) :
    ∃ (ψ : Y) (φ : (Fin m → ℂ) → (Fin n → ℂ)),
      DifferentiableOn ℂ φ (unitPolydisc m) ∧
        (∀ w ∈ unitPolydisc m, φ w ∈ unitPolydisc n) ∧
        (∀ (f : X) (w : Fin m → ℂ), w ∈ unitPolydisc m →
          evalY (T f) w = evalY ψ w * evalX f (φ w)) := by
  let ψ : Y := T (polyX 1)
  let φ : (Fin m → ℂ) → (Fin n → ℂ) :=
    fun w i ↦ evalY (T (polyX (MvPolynomial.X i))) w / evalY ψ w
  have hφ_diff : DifferentiableOn ℂ φ (unitPolydisc m) := by
    refine differentiableOn_pi.mpr fun i ↦ ?_
    have hmul : DifferentiableOn ℂ
        (fun w ↦ evalY (T (polyX (MvPolynomial.X i))) w * (evalY ψ w)⁻¹) (unitPolydisc m) :=
      (hevalY_diff (T (polyX (MvPolynomial.X i)))).mul
        ((hevalY_diff ψ).inv (fun w hw ↦ h1_ne w hw))
    exact hmul.congr fun w _ ↦ div_eq_mul_inv _ _
  have hpoint : ∀ w ∈ unitPolydisc m,
      φ w ∈ unitPolydisc n ∧ ∀ f : X, evalY (T f) w = evalY ψ w * evalX f (φ w) := by
    intro w hw
    have hψw : evalY ψ w ≠ 0 := h1_ne w hw
    let Λw : X → ℂ := fun f ↦ evalY (T f) w / evalY ψ w
    have hΛ_cont : Continuous Λw :=
      ((hevalY_cont w hw).comp hcont).div_const (evalY ψ w)
    have hΛ_ne : ∃ f : X, Λw f ≠ 0 :=
      ⟨polyX 1, by simp [Λw, ψ, div_self hψw]⟩
    have hΛ_0 : Λw x0 = 0 := by
      simp [Λw, h0, h0_evalY w hw]
    have hΛ_zero : ∀ P Q : MvPolynomial (Fin n) ℂ,
        ∃ z ∈ unitPolydisc n,
          MvPolynomial.eval z
            (MvPolynomial.C (Λw (polyX P) - Λw (polyX Q)) - (P - Q)) = 0 := by
      intro P Q
      obtain ⟨z, hz, hzeq⟩ := hzero P Q w hw
      refine ⟨z, hz, ?_⟩
      simp only [map_sub, map_mul, MvPolynomial.eval_C] at hzeq ⊢
      have hdiv : evalY (T (polyX P)) w - evalY (T (polyX Q)) w =
          evalY ψ w * (MvPolynomial.eval z P - MvPolynomial.eval z Q) :=
        sub_eq_zero.mp hzeq
      change evalY (T (polyX P)) w / evalY ψ w - evalY (T (polyX Q)) w / evalY ψ w -
        (MvPolynomial.eval z P - MvPolynomial.eval z Q) = 0
      rw [← sub_div, hdiv, mul_div_cancel_left₀ _ hψw, sub_self]
    obtain ⟨ζ, hζ, hrepr⟩ := hKS Λw hΛ_cont hΛ_ne hΛ_0 hΛ_zero
    have hφ_eq : φ w = ζ := by
      ext i
      have hi := hrepr (polyX (MvPolynomial.X i))
      rw [hevalX_poly (MvPolynomial.X i) hζ, MvPolynomial.eval_X] at hi
      exact hi
    rw [hφ_eq]
    refine ⟨hζ, fun f ↦ ?_⟩
    have hf := hrepr f
    change evalY (T f) w / evalY ψ w = evalX f ζ at hf
    exact ((div_eq_iff hψw).mp hf).trans (mul_comm _ _)
  exact ⟨ψ, φ, hφ_diff, fun w hw ↦ (hpoint w hw).1, fun f w hw ↦ (hpoint w hw).2 f⟩

/-- **Theorem 3.8** for $0 < p < \infty$, $0 < q < \infty$:
every continuous map $T : H^p(\mathbb{D}^n) \to H^q(\mathbb{D}^m)$ with $T(0) = 0$,
$T(1)(w) \ne 0$ for all $w \in \mathbb{D}^m$, and such that
$(Tp(w) - Tq(w)) \cdot 1 - T(1)(w) \cdot (p - q)$ always has a zero in $\mathbb{D}^n$, is a
weighted composition operator $T(f)(w) = \psi(w) f(\phi(w))$ with $\psi \in H^q(\mathbb{D}^m)$
and $\phi : \mathbb{D}^m \to \mathbb{D}^n$ holomorphic. -/
theorem weighted_composition_polydiscHardy_to_polydiscHardy {p q : ℝ} {n m : ℕ}
    [Fact (0 < p)] [Fact (0 < q)]
    (T : PolydiscHardy p n → PolydiscHardy q m)
    (hcont : Continuous T)
    (h0 : T 0 = 0)
    (h1_ne : ∀ w ∈ unitPolydisc m, T (mvPolyToPolydiscHardy p n 1) w ≠ 0)
    (hzero : ∀ (P Q : MvPolynomial (Fin n) ℂ) (w : Fin m → ℂ), w ∈ unitPolydisc m →
      ∃ z ∈ unitPolydisc n,
        MvPolynomial.eval z
          (MvPolynomial.C (T (mvPolyToPolydiscHardy p n P) w -
              T (mvPolyToPolydiscHardy p n Q) w) -
            MvPolynomial.C (T (mvPolyToPolydiscHardy p n 1) w) * (P - Q)) = 0) :
    ∃ (ψ : PolydiscHardy q m) (φ : (Fin m → ℂ) → (Fin n → ℂ)),
      DifferentiableOn ℂ φ (unitPolydisc m) ∧
        (∀ w ∈ unitPolydisc m, φ w ∈ unitPolydisc n) ∧
        (∀ (f : PolydiscHardy p n) (w : Fin m → ℂ), w ∈ unitPolydisc m →
          T f w = ψ w * f (φ w)) :=
  weighted_composition_of_scalar_ks (0 : PolydiscHardy p n) (0 : PolydiscHardy q m)
    (fun f z ↦ f z) (fun g w ↦ g w) (mvPolyToPolydiscHardy p n)
    (fun P _ hz ↦ mvPolyToPolydiscHardy_apply_of_mem p n P hz)
    (fun w _ ↦ (PolydiscHardy.evalCLM q m w).continuous.congr fun g ↦
      PolydiscHardy.evalCLM_apply q m w g)
    (fun g ↦ g.differentiableOn)
    (fun Λ hc hn h0' hz' ↦ scalar_polydiscHardy_ks Λ hc hn h0' hz')
    T hcont h0 (fun _ _ ↦ PolydiscHardy.zero_apply _) h1_ne hzero

/-- **Theorem 3.8** for $p = \infty$ (weak-* topology), $0 < q < \infty$. -/
theorem weighted_composition_polydiscHInfty_to_polydiscHardy {q : ℝ} {n m : ℕ}
    [Fact (0 < q)]
    (T : PolydiscHInfty n → PolydiscHardy q m)
    (hcont : Continuous T)
    (h0 : T 0 = 0)
    (h1_ne : ∀ w ∈ unitPolydisc m, T (mvPolyToPolydiscHInfty n 1) w ≠ 0)
    (hzero : ∀ (P Q : MvPolynomial (Fin n) ℂ) (w : Fin m → ℂ), w ∈ unitPolydisc m →
      ∃ z ∈ unitPolydisc n,
        MvPolynomial.eval z
          (MvPolynomial.C (T (mvPolyToPolydiscHInfty n P) w -
              T (mvPolyToPolydiscHInfty n Q) w) -
            MvPolynomial.C (T (mvPolyToPolydiscHInfty n 1) w) * (P - Q)) = 0) :
    ∃ (ψ : PolydiscHardy q m) (φ : (Fin m → ℂ) → (Fin n → ℂ)),
      DifferentiableOn ℂ φ (unitPolydisc m) ∧
        (∀ w ∈ unitPolydisc m, φ w ∈ unitPolydisc n) ∧
        (∀ (f : PolydiscHInfty n) (w : Fin m → ℂ), w ∈ unitPolydisc m →
          T f w = ψ w * f (φ w)) :=
  weighted_composition_of_scalar_ks (0 : PolydiscHInfty n) (0 : PolydiscHardy q m)
    (fun f z ↦ f z) (fun g w ↦ g w) (mvPolyToPolydiscHInfty n)
    (fun P _ hz ↦ mvPolyToPolydiscHInfty_apply_of_mem n P hz)
    (fun w _ ↦ (PolydiscHardy.evalCLM q m w).continuous.congr fun g ↦
      PolydiscHardy.evalCLM_apply q m w g)
    (fun g ↦ g.differentiableOn)
    (fun Λ hc hn h0' hz' ↦ scalar_polydiscHInfty_ks Λ hc hn h0' hz')
    T hcont h0 (fun _ _ ↦ PolydiscHardy.zero_apply _) h1_ne hzero

/-- **Theorem 3.8** for $0 < p < \infty$, $q = \infty$ (weak-* topology). -/
theorem weighted_composition_polydiscHardy_to_polydiscHInfty {p : ℝ} {n m : ℕ}
    [Fact (0 < p)]
    (T : PolydiscHardy p n → PolydiscHInfty m)
    (hcont : Continuous T)
    (h0 : T 0 = 0)
    (h1_ne : ∀ w ∈ unitPolydisc m, T (mvPolyToPolydiscHardy p n 1) w ≠ 0)
    (hzero : ∀ (P Q : MvPolynomial (Fin n) ℂ) (w : Fin m → ℂ), w ∈ unitPolydisc m →
      ∃ z ∈ unitPolydisc n,
        MvPolynomial.eval z
          (MvPolynomial.C (T (mvPolyToPolydiscHardy p n P) w -
              T (mvPolyToPolydiscHardy p n Q) w) -
            MvPolynomial.C (T (mvPolyToPolydiscHardy p n 1) w) * (P - Q)) = 0) :
    ∃ (ψ : PolydiscHInfty m) (φ : (Fin m → ℂ) → (Fin n → ℂ)),
      DifferentiableOn ℂ φ (unitPolydisc m) ∧
        (∀ w ∈ unitPolydisc m, φ w ∈ unitPolydisc n) ∧
        (∀ (f : PolydiscHardy p n) (w : Fin m → ℂ), w ∈ unitPolydisc m →
          T f w = ψ w * f (φ w)) :=
  weighted_composition_of_scalar_ks (0 : PolydiscHardy p n) (0 : PolydiscHInfty m)
    (fun f z ↦ f z) (fun g w ↦ g w) (mvPolyToPolydiscHardy p n)
    (fun P _ hz ↦ mvPolyToPolydiscHardy_apply_of_mem p n P hz)
    (fun w hw ↦ PolydiscHInfty.continuous_eval w hw)
    (fun g ↦ g.differentiableOn)
    (fun Λ hc hn h0' hz' ↦ scalar_polydiscHardy_ks Λ hc hn h0' hz')
    T hcont h0 (fun _ _ ↦ PolydiscHInfty.zero_apply _) h1_ne hzero

/-- **Theorem 3.8** for $p = \infty$ (weak-* topology),
$q = \infty$ (weak-* topology). -/
theorem weighted_composition_polydiscHInfty_to_polydiscHInfty {n m : ℕ}
    (T : PolydiscHInfty n → PolydiscHInfty m)
    (hcont : Continuous T)
    (h0 : T 0 = 0)
    (h1_ne : ∀ w ∈ unitPolydisc m, T (mvPolyToPolydiscHInfty n 1) w ≠ 0)
    (hzero : ∀ (P Q : MvPolynomial (Fin n) ℂ) (w : Fin m → ℂ), w ∈ unitPolydisc m →
      ∃ z ∈ unitPolydisc n,
        MvPolynomial.eval z
          (MvPolynomial.C (T (mvPolyToPolydiscHInfty n P) w -
              T (mvPolyToPolydiscHInfty n Q) w) -
            MvPolynomial.C (T (mvPolyToPolydiscHInfty n 1) w) * (P - Q)) = 0) :
    ∃ (ψ : PolydiscHInfty m) (φ : (Fin m → ℂ) → (Fin n → ℂ)),
      DifferentiableOn ℂ φ (unitPolydisc m) ∧
        (∀ w ∈ unitPolydisc m, φ w ∈ unitPolydisc n) ∧
        (∀ (f : PolydiscHInfty n) (w : Fin m → ℂ), w ∈ unitPolydisc m →
          T f w = ψ w * f (φ w)) :=
  weighted_composition_of_scalar_ks (0 : PolydiscHInfty n) (0 : PolydiscHInfty m)
    (fun f z ↦ f z) (fun g w ↦ g w) (mvPolyToPolydiscHInfty n)
    (fun P _ hz ↦ mvPolyToPolydiscHInfty_apply_of_mem n P hz)
    (fun w hw ↦ PolydiscHInfty.continuous_eval w hw)
    (fun g ↦ g.differentiableOn)
    (fun Λ hc hn h0' hz' ↦ scalar_polydiscHInfty_ks Λ hc hn h0' hz')
    T hcont h0 (fun _ _ ↦ PolydiscHInfty.zero_apply _) h1_ne hzero

/-! ### 5. Vacuity Obstruction (`m ≥ 2`) and Non-Vacuity Witnesses -/

/-- For `2 ≤ m`, no functional on `Fin m → PolydiscHardy p n` satisfies the literal `HasZeroIn`
hypothesis of Corollary 3.6 (`KS-several-variables-3.tex:436`). -/
theorem corollary_3_6_literal_vacuous_polydiscHardy_of_two_le {p : ℝ} {n m : ℕ} [Fact (0 < p)]
    (hm : 2 ≤ m) :
    ¬ ∃ Λ : (Fin m → PolydiscHardy p n) → ℂ,
      Λ 0 = 0 ∧
      ∀ P Q : AMvPoly n (Fin m → ℂ),
        HasZeroIn (unitPolydisc n)
          (algebraMap ℂ (AMvPoly n (Fin m → ℂ))
            (Λ (polyToVectorPolydiscHardy p n m P) - Λ (polyToVectorPolydiscHardy p n m Q)) -
            (P - Q)) := by
  rintro ⟨Λ, h0, hzero⟩
  exact not_exists_literal_ks_pi_complex_of_two_le (n := n) hm (D := unitPolydisc n)
    ⟨fun P ↦ Λ (polyToVectorPolydiscHardy p n m P), by simp [h0], hzero⟩

/-- For `2 ≤ m`, no functional on `Fin m → PolydiscHInfty n` satisfies the literal `HasZeroIn`
hypothesis of Corollary 3.6 (`KS-several-variables-3.tex:436`). -/
theorem corollary_3_6_literal_vacuous_polydiscHInfty_of_two_le {n m : ℕ} (hm : 2 ≤ m) :
    ¬ ∃ Λ : (Fin m → PolydiscHInfty n) → ℂ,
      Λ 0 = 0 ∧
      ∀ P Q : AMvPoly n (Fin m → ℂ),
        HasZeroIn (unitPolydisc n)
          (algebraMap ℂ (AMvPoly n (Fin m → ℂ))
            (Λ (polyToVectorPolydiscHInfty n m P) - Λ (polyToVectorPolydiscHInfty n m Q)) -
            (P - Q)) := by
  rintro ⟨Λ, h0, hzero⟩
  exact not_exists_literal_ks_pi_complex_of_two_le (n := n) hm (D := unitPolydisc n)
    ⟨fun P ↦ Λ (polyToVectorPolydiscHInfty n m P), by simp [h0], hzero⟩

/-- Unconditional non-degenerate joint-hypothesis witness for
`corollary_3_6_vector_polydiscHInfty_spectral` with `n = 2`, `m = 2`, and `Λ f = f 0 (1/2, 1/2)`. -/
theorem nonvacuity_corollary_3_6_vector_polydiscHInfty_spectral :
    let w₀ : Fin 2 → ℂ := fun _ ↦ (1 / 2 : ℂ)
    let Λ : (Fin 2 → PolydiscHInfty 2) → ℂ := fun f ↦ f 0 w₀
    Continuous Λ ∧
      (∃ f : Fin 2 → PolydiscHInfty 2, Λ f ≠ 0) ∧
      Λ 0 = 0 ∧
      (∀ P Q : AMvPoly 2 (Fin 2 → ℂ),
        HasNonUnitIn (unitPolydisc 2)
          (algebraMap ℂ (AMvPoly 2 (Fin 2 → ℂ))
            (Λ (polyToVectorPolydiscHInfty 2 2 P) - Λ (polyToVectorPolydiscHInfty 2 2 Q)) -
            (P - Q))) := by
  have hw₀ : (fun _ : Fin 2 ↦ (1 / 2 : ℂ)) ∈ unitPolydisc 2 := by
    rw [mem_unitPolydisc_iff]
    intro _
    norm_num
  refine ⟨(PolydiscHInfty.continuous_eval _ hw₀).comp (continuous_apply 0),
    ⟨fun _ ↦ mvPolyToPolydiscHInfty 2 1, by
      dsimp only
      rw [mvPolyToPolydiscHInfty_apply_of_mem 2 1 hw₀]
      simp⟩,
    by simp, fun P Q ↦ ?_⟩
  rw [hasNonUnitIn_iff]
  refine ⟨fun _ ↦ (1 / 2 : ℂ), hw₀, fun hu ↦ ?_⟩
  have h0 : IsUnit (evalAMvPoly (fun _ : Fin 2 ↦ (1 / 2 : ℂ))
      (algebraMap ℂ (AMvPoly 2 (Fin 2 → ℂ))
        (polyToVectorPolydiscHInfty 2 2 P 0 (fun _ ↦ (1 / 2 : ℂ)) -
          polyToVectorPolydiscHInfty 2 2 Q 0 (fun _ ↦ (1 / 2 : ℂ))) - (P - Q)) 0) :=
    (Pi.isUnit_iff.mp hu) 0
  have hzero : evalAMvPoly (fun _ : Fin 2 ↦ (1 / 2 : ℂ))
      (algebraMap ℂ (AMvPoly 2 (Fin 2 → ℂ))
        (polyToVectorPolydiscHInfty 2 2 P 0 (fun _ ↦ (1 / 2 : ℂ)) -
          polyToVectorPolydiscHInfty 2 2 Q 0 (fun _ ↦ (1 / 2 : ℂ))) - (P - Q)) 0 = 0 := by
    rw [map_sub, AlgHom.commutes, map_sub,
      polyToVectorPolydiscHInfty_apply_of_mem 2 2 P 0 hw₀,
      polyToVectorPolydiscHInfty_apply_of_mem 2 2 Q 0 hw₀]
    simp
  rw [hzero] at h0
  exact not_isUnit_zero h0

/-- Unconditional non-degenerate joint-hypothesis witness for
`weighted_composition_polydiscHInfty_to_polydiscHInfty` with `n = 2`, `m = 2`, and `T = id`. -/
theorem nonvacuity_weighted_composition_polydiscHInfty :
    let T : PolydiscHInfty 2 → PolydiscHInfty 2 := id
    Continuous T ∧
      T 0 = 0 ∧
      (∀ w ∈ unitPolydisc 2, T (mvPolyToPolydiscHInfty 2 1) w ≠ 0) ∧
      (∀ (P Q : MvPolynomial (Fin 2) ℂ) (w : Fin 2 → ℂ), w ∈ unitPolydisc 2 →
        ∃ z ∈ unitPolydisc 2,
          MvPolynomial.eval z
            (MvPolynomial.C (T (mvPolyToPolydiscHInfty 2 P) w -
                T (mvPolyToPolydiscHInfty 2 Q) w) -
              MvPolynomial.C (T (mvPolyToPolydiscHInfty 2 1) w) * (P - Q)) = 0) := by
  refine ⟨continuous_id, rfl, fun w hw ↦ by
      simp [mvPolyToPolydiscHInfty_apply_of_mem 2 1 hw],
    fun P Q w hw ↦ ⟨w, hw, by
      simp [mvPolyToPolydiscHInfty_apply_of_mem 2 _ hw]⟩⟩

end Papers.arxiv_2410_04131
