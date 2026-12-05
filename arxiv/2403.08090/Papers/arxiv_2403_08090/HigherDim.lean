module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erlend Grong, Sylvie Vega-Molino,
   "Controllability on landmark manifolds for shapes and neural ODEs", arXiv:2403.08090,
   https://arxiv.org/abs/2403.08090, DOI: https://doi.org/10.1007/s00498-026-00435-1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Papers.arxiv_2403_08090.Landmark

/-!
# Higher-Dimensional Controllability (`d ≥ 3`)

Formalization of Section 4 (*Higher Dimensional Cases*, lines 402–550) of Grong–Vega-Molino
(`arXiv:2403.08090`), establishing polynomial bracket-generation and complete landmark
controllability on `LM^n(ℝ^d)` for every dimension `d ≥ 3` and every landmark count `n`, using
the constant field `∂_1` and the homogeneous cubic field `Y = ‖x‖² ∑_k x^k ∂_{k+1}`.

## Main declarations

- `Papers.arxiv_2403_08090.polyCoordVF`, `Papers.arxiv_2403_08090.polyBracket_polyCoordVF`,
  `Papers.arxiv_2403_08090.isBracketGeneratingFamily_of_poly_degree_eq`,
  `Papers.arxiv_2403_08090.isBracketGenerating_of_poly_degree_eq`.
- `Papers.arxiv_2403_08090.cycSucc`, `Papers.arxiv_2403_08090.cycPred`,
  `Papers.arxiv_2403_08090.polyHigherX`, `Papers.arxiv_2403_08090.polyHigherY`,
  `Papers.arxiv_2403_08090.vfHigherX`, `Papers.arxiv_2403_08090.vfHigherY`,
  `Papers.arxiv_2403_08090.isHomogeneous_polyHigherY`,
  `Papers.arxiv_2403_08090.InPolyBracketClosure`,
  `Papers.arxiv_2403_08090.polyBracket_ad3_higherY`,
  `Papers.arxiv_2403_08090.inPolyBracketClosure_polyCoordVF`.
- `Papers.arxiv_2403_08090.isBracketGeneratingFamily_higherDim`,
  `Papers.arxiv_2403_08090.isBracketGenerating_higherDim`,
  `Papers.arxiv_2403_08090.controllability_higherDim`,
  `Papers.arxiv_2403_08090.flowOrbit_higherDim`,
  `Papers.arxiv_2403_08090.alternatingFlow_higherDim`.

## Source correspondence

- `main.tex` (`arXiv:2403.08090`, Section 4):
  - Lemma 4.2 (`\label{lemma:polynomials}`, lines 436–468):
    `isBracketGeneratingFamily_of_poly_degree_eq`, `isBracketGenerating_of_poly_degree_eq`.
  - Theorem 4.1 (`\label{th:Higher}`, lines 406–413, proof lines 472–549): `polyHigherX`,
    `polyHigherY`, `vfHigherX`, `vfHigherY`, `polyBracket_ad3_higherY`,
    `inPolyBracketClosure_polyCoordVF`, `isBracketGeneratingFamily_higherDim`,
    `isBracketGenerating_higherDim`, `controllability_higherDim`, `flowOrbit_higherDim`,
    `alternatingFlow_higherDim`.

## Formalization Notes

All statements in Section 4 hold verbatim. Three intermediate proof steps contain discrepancies
documented with compiling counterexamples in `README.md#formalization-notes` and
`MainTheorem.lean`: (1) the proof of Lemma 4.2 (`main.tex`, lines 463–464) describes an
inhomogeneous separating product as homogeneous and writes vector factors; (2) the degree-one
bracket identity in `main.tex`, line 489 acquires an extra `-x^j ∂_{j+2}` term when `d = 3`;
and (3) the triple adjoint computation in `main.tex`, lines 531 and 535 has exact coefficients
`-18` and `+9` rather than `-16` and `+8` (`polyBracket_ad3_higherY`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2403_08090

open Manifold Set
open MvPolynomial (X C pderiv monomial)
open scoped ContDiff Manifold

section CoordinatePolyVF

/-- Coordinate polynomial vector field `p ∂_j` on `ℝ^d`, represented as `Pi.single j p`. -/
def polyCoordVF {d : ℕ} (p : MvPolynomial (Fin d) ℝ) (j : Fin d) :
    Fin d → MvPolynomial (Fin d) ℝ := Pi.single j p

/-- Definitional unfolding of `polyCoordVF`. -/
lemma polyCoordVF_def {d : ℕ} (p : MvPolynomial (Fin d) ℝ) (j : Fin d) :
    polyCoordVF p j = Pi.single j p := rfl

/-- Component evaluation of `polyCoordVF`. -/
@[simp, grind =] lemma polyCoordVF_apply {d : ℕ} (p : MvPolynomial (Fin d) ℝ) (j k : Fin d) :
    polyCoordVF p j k = if k = j then p else 0 := Pi.single_apply j p k

/-- Evaluation of `polyCoordVF p j` on its own coordinate `j`. -/
lemma polyCoordVF_apply_self {d : ℕ} (p : MvPolynomial (Fin d) ℝ) (j : Fin d) :
    polyCoordVF p j j = p := by simp

/-- Evaluation of `polyCoordVF p j` on a distinct coordinate `k ≠ j`. -/
lemma polyCoordVF_apply_ne {d : ℕ} (p : MvPolynomial (Fin d) ℝ) {j k : Fin d} (h : k ≠ j) :
    polyCoordVF p j k = 0 := by simp [h]

/-- `polyCoordVF` maps `0` to `0`. -/
@[simp] lemma polyCoordVF_zero {d : ℕ} (j : Fin d) :
    polyCoordVF (0 : MvPolynomial (Fin d) ℝ) j = 0 := by simp [polyCoordVF]

/-- `polyCoordVF` preserves addition. -/
@[simp] lemma polyCoordVF_add {d : ℕ} (p q : MvPolynomial (Fin d) ℝ) (j : Fin d) :
    polyCoordVF (p + q) j = polyCoordVF p j + polyCoordVF q j := by
  funext k; by_cases h : k = j <;> simp [h]

/-- `polyCoordVF` preserves subtraction. -/
@[simp] lemma polyCoordVF_sub {d : ℕ} (p q : MvPolynomial (Fin d) ℝ) (j : Fin d) :
    polyCoordVF (p - q) j = polyCoordVF p j - polyCoordVF q j := by
  funext k; by_cases h : k = j <;> simp [h]

/-- `polyCoordVF` preserves negation. -/
@[simp] lemma polyCoordVF_neg {d : ℕ} (p : MvPolynomial (Fin d) ℝ) (j : Fin d) :
    polyCoordVF (-p) j = -polyCoordVF p j := by funext k; by_cases h : k = j <;> simp [h]

/-- `polyCoordVF` preserves real scalar multiplication. -/
@[simp] lemma polyCoordVF_smul {d : ℕ} (c : ℝ) (p : MvPolynomial (Fin d) ℝ) (j : Fin d) :
    polyCoordVF (c • p) j = c • polyCoordVF p j := by funext k; by_cases h : k = j <;> simp [h]

/-- Lie bracket of two coordinate polynomial vector fields:
`[p ∂_j, q ∂_k] = (p · ∂_j q) ∂_k - (q · ∂_k p) ∂_j`. -/
lemma polyBracket_polyCoordVF {d : ℕ} (p q : MvPolynomial (Fin d) ℝ) (j k : Fin d) :
    polyBracket d (polyCoordVF p j) (polyCoordVF q k) =
      polyCoordVF (p * pderiv j q) k - polyCoordVF (q * pderiv k p) j := by
  funext m
  simp only [polyBracket_apply, Pi.sub_apply, polyCoordVF_apply, Finset.sum_sub_distrib,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  split_ifs <;> simp

private lemma polyBracket_polyCoordVF_same {d : ℕ} (p q : MvPolynomial (Fin d) ℝ) (j : Fin d) :
    polyBracket d (polyCoordVF p j) (polyCoordVF q j) =
      polyCoordVF (p * pderiv j q - q * pderiv j p) j := by
  rw [polyBracket_polyCoordVF, polyCoordVF_sub]

private lemma polyBracket_polyCoordVF_one_left {d : ℕ} (j : Fin d)
    (Q : Fin d → MvPolynomial (Fin d) ℝ) (k : Fin d) :
    polyBracket d (polyCoordVF 1 j) Q k = pderiv j (Q k) := by
  simp only [polyBracket_apply, polyCoordVF_apply, Finset.sum_sub_distrib, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_eq_zero (fun r _ ↦ by split_ifs <;> simp), sub_zero]

private lemma polyBracket_polyCoordVF_X_left {d : ℕ} (r j : Fin d)
    (Q : Fin d → MvPolynomial (Fin d) ℝ) (k : Fin d) :
    polyBracket d (polyCoordVF (X r) j) Q k =
      X r * pderiv j (Q k) - (if k = j then Q r else 0) := by
  simp only [polyBracket_apply, polyCoordVF_apply, Finset.sum_sub_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  congr 1; by_cases hk : k = j
  · simp only [hk, ↓reduceIte]; rw [Finset.sum_eq_single r]
    · simp
    · intro s _ hs; simp [MvPolynomial.pderiv_X_of_ne (Ne.symm hs)]
    · intro hr; exact (hr (Finset.mem_univ r)).elim
  · simp [hk]

end CoordinatePolyVF

section PolynomialLemma

private lemma totalDegree_and_topCoeff_prod_linear {ι : Type*} {d : ℕ}
    (s : Finset ι) (f : ι → Fin d) (c : ι → ℝ) :
    (∏ a ∈ s, (X (f a) - C (c a))).totalDegree ≤ s.card ∧
    (∏ a ∈ s, (X (f a) - C (c a))).coeff (∑ a ∈ s, Finsupp.single (f a) 1) = 1 ∧
    ((∑ a ∈ s, Finsupp.single (f a) 1).sum fun _ e ↦ e) = s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rcases ih with ⟨hdeg, hcoeff, hsum⟩
    have hdeg_lin : (X (f a) - C (c a) : MvPolynomial (Fin d) ℝ).totalDegree ≤ 1 := by
      rw [sub_eq_add_neg, ← map_neg C]
      exact (MvPolynomial.totalDegree_add _ _).trans
        (by rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]; decide)
    have hsum_add : ((Finsupp.single (f a) 1 + ∑ b ∈ t, Finsupp.single (f b) 1).sum fun _ e ↦ e) =
        t.card + 1 := by
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        Finsupp.sum_single_index rfl, hsum, add_comm]
    have hzero : (∏ b ∈ t, (X (f b) - C (c b))).coeff
        (Finsupp.single (f a) 1 + ∑ b ∈ t, Finsupp.single (f b) 1) = 0 :=
      MvPolynomial.coeff_eq_zero_of_totalDegree_lt
        (show _ < ((Finsupp.single (f a) 1 + ∑ b ∈ t, Finsupp.single (f b) 1).sum fun _ e ↦ e) by
          rw [hsum_add]; omega)
    refine ⟨?_, ?_, by rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, hsum_add]⟩
    · rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
    · rw [Finset.prod_insert ha, Finset.sum_insert ha, sub_mul]
      change (X (f a) * _).coeff _ - (C (c a) * _).coeff _ = 1
      rw [MvPolynomial.coeff_X_mul, MvPolynomial.coeff_C_mul, hcoeff, hzero, mul_zero, sub_zero]

/-- **Polynomial Spanning Criterion for Vector-Field Families**:
On `LM^n(ℝ^d)` (`n ≥ 1`), if the Lie bracket closure of `ℱ` contains `ℓ(p ∂_j)` for every
coordinate `j : Fin d` and every polynomial `p` of exact total degree `n - 1`, then `ℱ` is
bracket-generating. -/
theorem isBracketGeneratingFamily_of_poly_degree_eq {n d : ℕ} (hn : 1 ≤ n)
    {ℱ : Set (Π p : ↥(LandmarkManifold n (EuclideanSpace ℝ (Fin d))),
      TangentSpace 𝓘(ℝ, Fin n → EuclideanSpace ℝ (Fin d)) p)}
    (hpoly : ∀ (j : Fin d) (p : MvPolynomial (Fin d) ℝ), p.totalDegree = n - 1 →
      Manifold.InBracketClosure 𝓘(ℝ, Fin n → EuclideanSpace ℝ (Fin d)) ℱ
        (liftVectorField n (evalPolyVF d (polyCoordVF p j)))) :
    Manifold.IsBracketGeneratingFamily 𝓘(ℝ, Fin n → EuclideanSpace ℝ (Fin d)) ℱ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  intro x; refine top_unique ?_
  rw [← span_landmarkPartial_eq_top x, Submodule.span_le]
  rintro v ⟨i, j, rfl⟩
  have hsep : ∀ i₂ : Fin (m + 1), ∃ k : Fin d, i₂ ≠ i → (x.1 i).ofLp k ≠ (x.1 i₂).ofLp k :=
    fun i₂ ↦ if hne : i₂ = i then ⟨j, fun h ↦ (h hne).elim⟩ else by
      by_contra hall; push Not at hall
      exact hne ((landmarkManifold_injective x) (PiLp.ext fun k ↦ (hall k).2)).symm
  choose k hk using hsep
  let s : Finset (Fin (m + 1)) := Finset.univ.erase i
  let p : MvPolynomial (Fin d) ℝ := ∏ i₂ ∈ s, (X (k i₂) - C ((x.1 i₂).ofLp (k i₂)))
  have hcard : s.card = m := by simp [s]
  have hp_deg : p.totalDegree = m := by
    obtain ⟨hle, hcoeff, hsum⟩ :=
      totalDegree_and_topCoeff_prod_linear s k (fun i₂ ↦ (x.1 i₂).ofLp (k i₂))
    have hge : s.card ≤ p.totalDegree := hsum ▸ MvPolynomial.le_totalDegree
      (MvPolynomial.mem_support_iff.mpr (hcoeff.symm ▸ one_ne_zero))
    change p.totalDegree ≤ s.card at hle; omega
  have hval_ne : MvPolynomial.eval (fun r ↦ (x.1 i).ofLp r) p ≠ 0 := by
    simp only [p, map_prod, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
    exact Finset.prod_ne_zero_iff.mpr fun i₂ hi₂ ↦
      sub_ne_zero.mpr (hk i₂ (Finset.mem_erase.mp hi₂).1)
  have hval_zero : ∀ i₂ : Fin (m + 1), i₂ ≠ i →
      MvPolynomial.eval (fun r ↦ (x.1 i₂).ofLp r) p = 0 := fun i₂ hi₂ ↦ by
    simp only [p, map_prod, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hi₂, Finset.mem_univ i₂⟩) (sub_self _)
  have heq : (MvPolynomial.eval (fun r ↦ (x.1 i).ofLp r) p)⁻¹ •
      liftVectorField (m + 1) (evalPolyVF d (polyCoordVF p j)) x = landmarkPartial i j x := by
    funext i'; apply PiLp.ext; intro j'
    change (MvPolynomial.eval (fun r ↦ (x.1 i).ofLp r) p)⁻¹ *
        WithLp.ofLp (evalPolyVF d (polyCoordVF p j) (x.1 i')) j' =
      WithLp.ofLp ((Pi.single i (EuclideanSpace.single j (1 : ℝ)) :
        Fin (m + 1) → EuclideanSpace ℝ (Fin d)) i') j'
    rw [evalPolyVF_apply, polyCoordVF_apply]
    by_cases hi' : i' = i
    · subst hi'; by_cases hj' : j' = j <;> simp [hj', inv_mul_cancel₀ hval_ne]
    · by_cases hj' : j' = j <;> simp [hi', hj', hval_zero i' hi']
  exact heq ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hpoly j p hp_deg, rfl⟩)

/-- **Polynomial Spanning Criterion for Tangent Distributions**:
On `LM^n(ℝ^d)` (`n ≥ 1`), if the Lie bracket closure of smooth sections of a distribution `D`
contains `ℓ(p ∂_j)` for every `j : Fin d` and every polynomial `p` of exact total degree `n - 1`,
then `D` is bracket-generating. -/
theorem isBracketGenerating_of_poly_degree_eq {n d : ℕ} (hn : 1 ≤ n)
    {D : Π p : ↥(LandmarkManifold n (EuclideanSpace ℝ (Fin d))),
      Submodule ℝ (TangentSpace 𝓘(ℝ, Fin n → EuclideanSpace ℝ (Fin d)) p)}
    (hpoly : ∀ (j : Fin d) (p : MvPolynomial (Fin d) ℝ), p.totalDegree = n - 1 →
      Manifold.InBracketClosure 𝓘(ℝ, Fin n → EuclideanSpace ℝ (Fin d))
        (Manifold.smoothSections 𝓘(ℝ, Fin n → EuclideanSpace ℝ (Fin d)) D)
        (liftVectorField n (evalPolyVF d (polyCoordVF p j)))) :
    Manifold.IsBracketGenerating 𝓘(ℝ, Fin n → EuclideanSpace ℝ (Fin d)) D :=
  isBracketGeneratingFamily_of_poly_degree_eq hn hpoly

end PolynomialLemma

section CyclicIndices

/-- Cyclic successor `j + 1 mod d` on `Fin d` (`0 < d`). -/
def cycSucc {d : ℕ} (hd : 0 < d) (j : Fin d) : Fin d := ⟨(j.1 + 1) % d, Nat.mod_lt _ hd⟩

/-- Cyclic predecessor `j - 1 mod d` on `Fin d` (`0 < d`). -/
def cycPred {d : ℕ} (hd : 0 < d) (j : Fin d) : Fin d := ⟨(j.1 + d - 1) % d, Nat.mod_lt _ hd⟩

/-- `cycSucc` is a left inverse to `cycPred`. -/
@[simp] lemma cycSucc_cycPred {d : ℕ} (hd : 0 < d) (j : Fin d) : cycSucc hd (cycPred hd j) = j := by
  ext; simp only [cycSucc, cycPred]
  have h1 : (j.1 + d - 1) % d + 1 ≡ j.1 + d - 1 + 1 [MOD d] := (Nat.mod_modEq _ _).add_right 1
  rwa [Nat.ModEq, show j.1 + d - 1 + 1 = j.1 + d by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt j.2] at h1

/-- `cycPred` is a left inverse to `cycSucc`. -/
@[simp] lemma cycPred_cycSucc {d : ℕ} (hd : 0 < d) (j : Fin d) : cycPred hd (cycSucc hd j) = j := by
  ext; simp only [cycSucc, cycPred]
  have h2 : (j.1 + 1) % d + (d - 1) ≡ (j.1 + 1) + (d - 1) [MOD d] :=
    (Nat.mod_modEq _ _).add_right (d - 1)
  rw [show (j.1 + 1) % d + d - 1 = (j.1 + 1) % d + (d - 1) by omega]
  rwa [Nat.ModEq, show j.1 + 1 + (d - 1) = j.1 + d by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt j.2] at h2

/-- Injectivity of `cycSucc`. -/
lemma cycSucc_injective {d : ℕ} (hd : 0 < d) : Function.Injective (cycSucc hd) :=
  Function.LeftInverse.injective (cycPred_cycSucc hd)

/-- Injectivity of `cycPred`. -/
lemma cycPred_injective {d : ℕ} (hd : 0 < d) : Function.Injective (cycPred hd) :=
  Function.LeftInverse.injective (cycSucc_cycPred hd)

/-- Equivalence `cycSucc hd i = j ↔ i = cycPred hd j`. -/
lemma cycSucc_eq_iff {d : ℕ} (hd : 0 < d) (i j : Fin d) : cycSucc hd i = j ↔ i = cycPred hd j :=
  ⟨fun h ↦ by rw [← h, cycPred_cycSucc], fun h ↦ by rw [h, cycSucc_cycPred]⟩

/-- Equivalence `cycPred hd i = j ↔ i = cycSucc hd j`. -/
lemma cycPred_eq_iff {d : ℕ} (hd : 0 < d) (i j : Fin d) : cycPred hd i = j ↔ i = cycSucc hd j :=
  ⟨fun h ↦ by rw [← h, cycSucc_cycPred], fun h ↦ by rw [h, cycPred_cycSucc]⟩

private lemma cycSucc_iterate_val {d : ℕ} (hd : 0 < d) (j : Fin d) (m : ℕ) :
    ((cycSucc hd)^[m] j).1 = (j.1 + m) % d := by
  induction m with
  | zero => simp [Nat.mod_eq_of_lt j.2]
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    change (((cycSucc hd)^[m] j).1 + 1) % d = (j.1 + (m + 1)) % d
    rw [ih]; exact (Nat.mod_modEq _ _).add_right 1

private lemma cycSucc_iterate_ne_of_lt {d : ℕ} (hd : 0 < d) (j : Fin d) {m : ℕ}
    (hm1 : 1 ≤ m) (hmd : m < d) : (cycSucc hd)^[m] j ≠ j := by
  intro h; have hv : (j.1 + m) % d = j.1 := by rw [← cycSucc_iterate_val hd j m, h]
  by_cases hlt : j.1 + m < d
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega

/-- For `d ≥ 2`, `cycSucc` has no fixed points. -/
lemma cycSucc_ne_self {d : ℕ} (hd : 2 ≤ d) (j : Fin d) : cycSucc (by omega) j ≠ j := by
  simpa using cycSucc_iterate_ne_of_lt (by omega) j le_rfl (by omega)

/-- For `d ≥ 2`, `cycPred` has no fixed points. -/
lemma cycPred_ne_self {d : ℕ} (hd : 2 ≤ d) (j : Fin d) : cycPred (by omega) j ≠ j :=
  fun h ↦ cycSucc_ne_self hd j ((cycPred_eq_iff (by omega) j j).mp h).symm

/-- For `d ≥ 3`, applying `cycSucc` twice has no fixed points (`j + 2 ≠ j mod d`). -/
lemma cycSucc_cycSucc_ne_self {d : ℕ} (hd : 3 ≤ d) (j : Fin d) :
    cycSucc (by omega) (cycSucc (by omega) j) ≠ j := by
  simpa [Function.iterate_succ_apply'] using
    cycSucc_iterate_ne_of_lt (by omega) j (m := 2) (by decide) (by omega)

/-- For `d ≥ 3`, `cycSucc` and `cycPred` are everywhere distinct (`j + 1 ≠ j - 1 mod d`). -/
lemma cycSucc_ne_cycPred {d : ℕ} (hd : 3 ≤ d) (j : Fin d) :
    cycSucc (by omega) j ≠ cycPred (by omega) j :=
  fun h ↦ cycSucc_cycSucc_ne_self hd (cycPred (by omega) j) (by rw [cycSucc_cycPred, h])

/-- For `d ≥ 3`, any two indices `j, k : Fin d` admit a third index distinct from both. -/
lemma exists_ne_two {d : ℕ} (hd : 3 ≤ d) (j k : Fin d) : ∃ l : Fin d, l ≠ j ∧ l ≠ k := by
  by_cases h : cycSucc (by omega) j = k
  · exact ⟨cycSucc (by omega) k, h ▸ cycSucc_cycSucc_ne_self hd j, cycSucc_ne_self (by omega) k⟩
  · exact ⟨cycSucc (by omega) j, cycSucc_ne_self (by omega) j, h⟩

end CyclicIndices

section HigherDimGenerators

/-- Constant polynomial generator `∂_1` (`polyCoordVF 1 0`) on `ℝ^d` (`d ≥ 3`). -/
def polyHigherX (d : ℕ) (hd : 3 ≤ d) : Fin d → MvPolynomial (Fin d) ℝ :=
  polyCoordVF 1 ⟨0, by omega⟩

/-- Homogeneous cubic polynomial generator `Y = ‖x‖² ∑_k x^k ∂_{k+1}` on `ℝ^d` (`d ≥ 3`). -/
def polyHigherY (d : ℕ) (hd : 3 ≤ d) : Fin d → MvPolynomial (Fin d) ℝ :=
  fun k ↦ (∑ r : Fin d, (X r) ^ 2) * X (cycPred (by omega) k)

/-- Smooth vector field `∂_1` on `EuclideanSpace ℝ (Fin d)` (`d ≥ 3`). -/
def vfHigherX (d : ℕ) (hd : 3 ≤ d) :
    Π x : EuclideanSpace ℝ (Fin d), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x :=
  evalPolyVF d (polyHigherX d hd)

/-- Smooth vector field `Y = ‖x‖² ∑_k x^k ∂_{k+1}` on `EuclideanSpace ℝ (Fin d)` (`d ≥ 3`). -/
def vfHigherY (d : ℕ) (hd : 3 ≤ d) :
    Π x : EuclideanSpace ℝ (Fin d), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x :=
  evalPolyVF d (polyHigherY d hd)

/-- Coordinate evaluation of `vfHigherX`. -/
lemma vfHigherX_apply (d : ℕ) (hd : 3 ≤ d) (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    WithLp.ofLp (vfHigherX d hd x) k = if k = ⟨0, by omega⟩ then 1 else 0 := by
  rw [vfHigherX, evalPolyVF_apply, polyHigherX, polyCoordVF_apply]; split_ifs <;> simp

/-- Coordinate evaluation of `vfHigherY`: `Y(x)_k = ‖x‖² · x_{k-1}`. -/
lemma vfHigherY_apply (d : ℕ) (hd : 3 ≤ d) (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    WithLp.ofLp (vfHigherY d hd x) k = ‖x‖ ^ 2 * x (cycPred (by omega) k) := by
  rw [vfHigherY, evalPolyVF_apply, polyHigherY, map_mul, map_sum, MvPolynomial.eval_X,
    EuclideanSpace.norm_sq_eq]
  congr 1; exact Finset.sum_congr rfl fun r _ ↦ by simp [Real.norm_eq_abs, sq_abs]

/-- Every component of `polyHigherY` is a homogeneous polynomial of degree `3`. -/
lemma isHomogeneous_polyHigherY (d : ℕ) (hd : 3 ≤ d) (k : Fin d) :
    (polyHigherY d hd k).IsHomogeneous 3 :=
  (Finset.sum_induction _ (fun p : MvPolynomial (Fin d) ℝ ↦ p.IsHomogeneous 2)
    (fun _ _ ha hb ↦ ha.add hb) (MvPolynomial.isHomogeneous_zero _ _ 2)
    fun r _ ↦ MvPolynomial.isHomogeneous_X_pow r 2).mul
    (MvPolynomial.isHomogeneous_X ℝ (cycPred (by omega) k))

end HigherDimGenerators

section PolyBracketClosure

/-- Inductive closure of a set `S` of polynomial vector fields on `ℝ^d` under `0`, `+`,
real scalar multiplication, and the algebraic Lie bracket `polyBracket d`. -/
inductive InPolyBracketClosure (d : ℕ) (S : Set (Fin d → MvPolynomial (Fin d) ℝ)) :
    (Fin d → MvPolynomial (Fin d) ℝ) → Prop where
  | of_mem {P : Fin d → MvPolynomial (Fin d) ℝ} (hP : P ∈ S) : InPolyBracketClosure d S P
  | zero : InPolyBracketClosure d S 0
  | add {P Q : Fin d → MvPolynomial (Fin d) ℝ} :
      InPolyBracketClosure d S P → InPolyBracketClosure d S Q →
        InPolyBracketClosure d S (P + Q)
  | smul (c : ℝ) {P : Fin d → MvPolynomial (Fin d) ℝ} :
      InPolyBracketClosure d S P → InPolyBracketClosure d S (c • P)
  | bracket {P Q : Fin d → MvPolynomial (Fin d) ℝ} :
      InPolyBracketClosure d S P → InPolyBracketClosure d S Q →
        InPolyBracketClosure d S (polyBracket d P Q)

/-- Difference closure of `InPolyBracketClosure`. -/
lemma InPolyBracketClosure.sub {d : ℕ} {S : Set (Fin d → MvPolynomial (Fin d) ℝ)}
    {P Q : Fin d → MvPolynomial (Fin d) ℝ}
    (hP : InPolyBracketClosure d S P) (hQ : InPolyBracketClosure d S Q) :
    InPolyBracketClosure d S (P - Q) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ Q]; exact hP.add (hQ.smul (-1))

/-- Finite-sum closure of `InPolyBracketClosure`. -/
lemma InPolyBracketClosure.sum {d : ℕ} {S : Set (Fin d → MvPolynomial (Fin d) ℝ)}
    {ι : Type*} (s : Finset ι) {f : ι → Fin d → MvPolynomial (Fin d) ℝ}
    (hf : ∀ i ∈ s, InPolyBracketClosure d S (f i)) :
    InPolyBracketClosure d S (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using InPolyBracketClosure.zero
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma InPolyBracketClosure.of_smul {d : ℕ} {S : Set (Fin d → MvPolynomial (Fin d) ℝ)}
    {c : ℝ} (hc : c ≠ 0) {P : Fin d → MvPolynomial (Fin d) ℝ}
    (hP : InPolyBracketClosure d S (c • P)) : InPolyBracketClosure d S P := by
  have h := hP.smul c⁻¹; rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h

/-- Polynomial-bracket closure maps into manifold Lie-bracket closure via `evalPolyVF`. -/
lemma InPolyBracketClosure.toManifold {d : ℕ} {S : Set (Fin d → MvPolynomial (Fin d) ℝ)}
    {P : Fin d → MvPolynomial (Fin d) ℝ} (hP : InPolyBracketClosure d S P) :
    Manifold.InBracketClosure 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (evalPolyVF d '' S) (evalPolyVF d P) := by
  induction hP with
  | of_mem h => exact .of_mem ⟨_, h, rfl⟩
  | zero => rw [evalPolyVF_zero]; exact .zero
  | add _ _ ihP ihQ => rw [evalPolyVF_add]; exact ihP.add ihQ
  | smul c _ ihP => rw [evalPolyVF_smul]; exact ihP.smul c
  | bracket _ _ ihP ihQ => rw [← mlieBracket_evalPolyVF]; exact ihP.bracket ihQ

private abbrev InAlg (d : ℕ) (hd : 3 ≤ d) :=
  InPolyBracketClosure d {polyHigherX d hd, polyHigherY d hd}

private lemma mem_higherGen_Y (d : ℕ) (hd : 3 ≤ d) : InAlg d hd (polyHigherY d hd) :=
  .of_mem (mem_insert_of_mem _ (mem_singleton _))

private lemma pderiv_two {d : ℕ} (j : Fin d) : pderiv j (2 : MvPolynomial (Fin d) ℝ) = 0 := by
  rw [← map_ofNat (C (σ := Fin d) (R := ℝ)) 2, MvPolynomial.pderiv_C]
private lemma pderiv_four {d : ℕ} (j : Fin d) : pderiv j (4 : MvPolynomial (Fin d) ℝ) = 0 := by
  rw [← map_ofNat (C (σ := Fin d) (R := ℝ)) 4, MvPolynomial.pderiv_C]
private lemma pderiv_six {d : ℕ} (j : Fin d) : pderiv j (6 : MvPolynomial (Fin d) ℝ) = 0 := by
  rw [← map_ofNat (C (σ := Fin d) (R := ℝ)) 6, MvPolynomial.pderiv_C]
private lemma pderiv_X_sq_self {d : ℕ} (j : Fin d) :
    pderiv j ((X j : MvPolynomial (Fin d) ℝ) ^ 2) = 2 * X j := by simp
private lemma pderiv_X_sq_ne {d : ℕ} {j r : Fin d} (h : r ≠ j) :
    pderiv j ((X r : MvPolynomial (Fin d) ℝ) ^ 2) = 0 := by simp [h]

private lemma pderiv_normSq {d : ℕ} (j : Fin d) :
    pderiv j (∑ r : Fin d, (X r : MvPolynomial (Fin d) ℝ) ^ 2) = 2 * X j := by
  rw [map_sum, Finset.sum_eq_single j]
  · simp
  · intro r _ hr; simp [hr]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

private lemma pderiv_higherY (d : ℕ) (hd : 3 ≤ d) (j k : Fin d) :
    pderiv j (polyHigherY d hd k) = 2 * X j * X (cycPred (by omega) k) +
      (if k = cycSucc (by omega) j then
        ∑ r : Fin d, (X r : MvPolynomial (Fin d) ℝ) ^ 2 else 0) := by
  rw [polyHigherY, MvPolynomial.pderiv_mul, pderiv_normSq]
  by_cases hk : k = cycSucc (by omega) j
  · subst k; simp
  · simp [hk, MvPolynomial.pderiv_X_of_ne (mt (cycPred_eq_iff (by omega) k j).mp hk)]

private lemma pderiv2_higherY (d : ℕ) (hd : 3 ≤ d) (j k : Fin d) :
    pderiv j (pderiv j (polyHigherY d hd k)) =
      2 * X (cycPred (by omega) k) + (if k = cycSucc (by omega) j then 4 * X j else 0) := by
  rw [pderiv_higherY, map_add, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, pderiv_two]
  by_cases hk : k = cycSucc (by omega) j
  · subst k
    simp only [↓reduceIte, cycPred_cycSucc, MvPolynomial.pderiv_X_self, pderiv_normSq]; ring
  · simp [hk, MvPolynomial.pderiv_X_of_ne (mt (cycPred_eq_iff (by omega) k j).mp hk)]

private lemma inAlg_deg0 (d : ℕ) (hd : 3 ≤ d) (j : Fin d) : InAlg d hd (polyCoordVF 1 j) := by
  have hstep : ∀ i : Fin d, InAlg d hd (polyCoordVF 1 i) →
      InAlg d hd (polyCoordVF 1 (cycSucc (by omega) i)) := fun i hi ↦ by
    have h3 : polyBracket d (polyCoordVF 1 i) (polyBracket d (polyCoordVF 1 i)
        (polyBracket d (polyCoordVF 1 i) (polyHigherY d hd))) =
        (6 : ℝ) • polyCoordVF 1 (cycSucc (by omega) i) := by
      funext k
      rw [polyBracket_polyCoordVF_one_left, polyBracket_polyCoordVF_one_left,
        polyBracket_polyCoordVF_one_left, pderiv2_higherY, map_add, MvPolynomial.pderiv_mul,
        pderiv_two]
      by_cases hk : k = cycSucc (by omega) i
      · subst k
        simp only [↓reduceIte, cycPred_cycSucc, MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_mul,
          pderiv_four, Pi.smul_apply, polyCoordVF_apply, MvPolynomial.smul_eq_C_mul, map_ofNat]
        ring
      · simp [hk, MvPolynomial.pderiv_X_of_ne (mt (cycPred_eq_iff (by omega) k i).mp hk)]
    exact InPolyBracketClosure.of_smul (c := (6 : ℝ)) (by norm_num)
      (h3 ▸ hi.bracket (hi.bracket (hi.bracket (mem_higherGen_Y d hd))))
  have hiter : ∀ m : ℕ, InAlg d hd (polyCoordVF 1 ((cycSucc (by omega))^[m] ⟨0, by omega⟩)) := by
    intro m; induction m with
    | zero => exact .of_mem (mem_insert _ _)
    | succ m ih => rw [Function.iterate_succ_apply']; exact hstep _ ih
  exact (show (cycSucc (by omega))^[j.1] ⟨0, by omega⟩ = j by
    ext; rw [cycSucc_iterate_val]; simp [Nat.mod_eq_of_lt j.2]) ▸ hiter j.1

private lemma inAlg_deg1_succ (d : ℕ) (hd : 3 ≤ d) (j : Fin d) :
    InAlg d hd (polyCoordVF (X j) (cycSucc (by omega) j)) := by
  let T : Fin d → Fin d → MvPolynomial (Fin d) ℝ :=
    fun r ↦ polyBracket d (polyCoordVF 1 r) (polyBracket d (polyCoordVF 1 r) (polyHigherY d hd))
  have hT : ∀ r : Fin d, InAlg d hd (T r) :=
    fun r ↦ (inAlg_deg0 d hd r).bracket ((inAlg_deg0 d hd r).bracket (mem_higherGen_Y d hd))
  let c : ℝ := 2 / (2 * (d : ℝ) + 4)
  have hden : (2 * (d : ℝ) + 4 : ℝ) ≠ 0 := by positivity
  have hcomb : T j - c • (∑ r : Fin d, T r) =
      (4 : ℝ) • polyCoordVF (X j) (cycSucc (by omega) j) := by
    funext k
    have hTev : ∀ r : Fin d, T r k =
        2 * X (cycPred (by omega) k) + (if k = cycSucc (by omega) r then 4 * X r else 0) :=
      fun r ↦ by simp only [T, polyBracket_polyCoordVF_one_left]; exact pderiv2_higherY d hd r k
    simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, hTev, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, polyCoordVF_apply]
    have hite : (∑ r : Fin d, if k = cycSucc (by omega) r then 4 * X r else
        (0 : MvPolynomial (Fin d) ℝ)) = 4 * X (cycPred (by omega) k) := by
      rw [Finset.sum_eq_single (cycPred (by omega) k)]
      · simp
      · intro r _ hr
        simp [show k ≠ cycSucc (by omega) r from fun h ↦ hr ((cycPred_eq_iff _ k r).mpr h).symm]
      · intro hp; exact (hp (Finset.mem_univ _)).elim
    have hsc : c • ((d : MvPolynomial (Fin d) ℝ) * (2 * X (cycPred (by omega) k)) +
        4 * X (cycPred (by omega) k)) = 2 * X (cycPred (by omega) k) := by
      rw [MvPolynomial.smul_eq_C_mul,
        show (d : MvPolynomial (Fin d) ℝ) * (2 * X (cycPred (by omega) k)) +
          4 * X (cycPred (by omega) k) = C (2 * (d : ℝ) + 4) * X (cycPred (by omega) k) by
          simp only [map_add, map_mul, map_ofNat, map_natCast]; ring,
        ← mul_assoc, ← map_mul, div_mul_cancel₀ 2 hden, map_ofNat]
    rw [hite, hsc]; by_cases hk : k = cycSucc (by omega) j
    · simp only [hk, ↓reduceIte, MvPolynomial.smul_eq_C_mul, map_ofNat]; ring
    · simp [hk]
  exact InPolyBracketClosure.of_smul (c := (4 : ℝ)) (by norm_num)
    (hcomb ▸ (hT j).sub ((InPolyBracketClosure.sum Finset.univ fun r _ ↦ hT r).smul c))

private lemma inAlg_deg1_ne (d : ℕ) (hd : 3 ≤ d) {j l : Fin d} (hjl : l ≠ j) :
    InAlg d hd (polyCoordVF (X j) l) := by
  have hiter : ∀ t : ℕ, 1 ≤ t → t < d →
      InAlg d hd (polyCoordVF (X j) ((cycSucc (by omega))^[t] j)) := by
    intro t; induction t with
    | zero => intro h1; omega
    | succ t ih =>
      intro _ htd; by_cases ht0 : t = 0
      · subst ht0; simpa using inAlg_deg1_succ d hd j
      · set r : Fin d := (cycSucc (by omega))^[t] j
        have hsr_ne : cycSucc (by omega) r ≠ j := by
          rw [show cycSucc (by omega) r = (cycSucc (by omega))^[t + 1] j from
            (Function.iterate_succ_apply' _ _ _).symm]
          exact cycSucc_iterate_ne_of_lt (by omega) j (by omega) htd
        have hbr : polyBracket d (polyCoordVF (X j) r)
            (polyCoordVF (X r) (cycSucc (by omega) r)) =
            polyCoordVF (X j) (cycSucc (by omega) r) := by
          rw [polyBracket_polyCoordVF, MvPolynomial.pderiv_X_self, mul_one,
            MvPolynomial.pderiv_X_of_ne hsr_ne.symm, mul_zero, polyCoordVF_zero, sub_zero]
        rw [Function.iterate_succ_apply', ← hbr]
        exact (ih (by omega) (by omega)).bracket (inAlg_deg1_succ d hd r)
  let t : ℕ := (l.1 + d - j.1) % d
  have htarget : (cycSucc (by omega))^[t] j = l := by
    ext; rw [cycSucc_iterate_val]
    have h1 : j.1 + t ≡ j.1 + (l.1 + d - j.1) [MOD d] := (Nat.mod_modEq _ _).add_left j.1
    rwa [Nat.ModEq, show j.1 + (l.1 + d - j.1) = l.1 + d by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt l.2] at h1
  have ht_pos : 1 ≤ t := by
    by_contra hle; rw [show t = 0 by omega, Function.iterate_zero_apply] at htarget
    exact hjl htarget.symm
  exact htarget ▸ hiter t ht_pos (Nat.mod_lt _ (by omega))

private lemma inAlg_deg1 (d : ℕ) (hd : 3 ≤ d) (j l : Fin d) : InAlg d hd (polyCoordVF (X j) l) := by
  by_cases hjl : l = j
  · subst l
    have hbr_eq : polyBracket d (polyCoordVF 1 (cycPred (by omega) j))
        (polyBracket d (polyCoordVF 1 j) (polyHigherY d hd)) =
        (2 : ℝ) • polyCoordVF (X j) j +
        (2 : ℝ) • polyCoordVF (X (cycPred (by omega) j)) (cycSucc (by omega) j) := by
      funext k
      rw [polyBracket_polyCoordVF_one_left, polyBracket_polyCoordVF_one_left, pderiv_higherY,
        map_add, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, pderiv_two,
        MvPolynomial.pderiv_X_of_ne (cycPred_ne_self (by omega) j).symm]
      have hjs : j ≠ cycSucc (by omega) j := (cycSucc_ne_self (by omega) j).symm
      by_cases hkj : k = j
      · subst k
        simp only [zero_mul, zero_add, MvPolynomial.pderiv_X_self, mul_one, hjs, ↓reduceIte,
          map_zero, add_zero, Pi.add_apply, Pi.smul_apply, polyCoordVF_apply,
          MvPolynomial.smul_eq_C_mul, map_ofNat, smul_zero]; ring
      · have hpk : cycPred (by omega) k ≠ cycPred (by omega) j :=
          fun h ↦ hkj (cycPred_injective (by omega) h)
        by_cases hks : k = cycSucc (by omega) j
        · subst k
          simp only [zero_mul, zero_add, MvPolynomial.pderiv_X_of_ne hpk, mul_zero, ↓reduceIte,
            pderiv_normSq, Pi.add_apply, Pi.smul_apply, polyCoordVF_apply, hjs.symm, smul_zero,
            MvPolynomial.smul_eq_C_mul, map_ofNat]
        · simp [hks, hkj, MvPolynomial.pderiv_X_of_ne hpk]
    exact InPolyBracketClosure.of_smul (c := (2 : ℝ)) (by norm_num)
      ((eq_sub_of_add_eq hbr_eq.symm).symm ▸
        ((inAlg_deg0 d hd (cycPred (by omega) j)).bracket
          ((inAlg_deg0 d hd j).bracket (mem_higherGen_Y d hd))).sub
          ((inAlg_deg1_ne d hd (cycSucc_ne_cycPred hd j)).smul 2))
  · exact inAlg_deg1_ne d hd hjl

private lemma inAlg_deg2_succ (d : ℕ) (hd : 3 ≤ d) (j : Fin d) :
    InAlg d hd (polyCoordVF ((X j) ^ 2) (cycSucc (by omega) j)) := by
  let V₁ := polyBracket d (polyCoordVF 1 j) (polyHigherY d hd)
  let U₁ := polyBracket d (polyCoordVF (X j) j) V₁
  have hU₁ : InAlg d hd U₁ :=
    (inAlg_deg1 d hd j j).bracket ((inAlg_deg0 d hd j).bracket (mem_higherGen_Y d hd))
  have hjs : j ≠ cycSucc (by omega) j := (cycSucc_ne_self (by omega) j).symm
  have hU₁_eq : ∀ k : Fin d, U₁ k = if k = j then 0
      else if k = cycSucc (by omega) j then 6 * (X j) ^ 2
      else 2 * X j * X (cycPred (by omega) k) := fun k ↦ by
    dsimp only [U₁]
    rw [polyBracket_polyCoordVF_X_left, show V₁ k = pderiv j (polyHigherY d hd k) from
      polyBracket_polyCoordVF_one_left j _ k, pderiv2_higherY]
    by_cases hkj : k = j
    · subst k
      rw [show V₁ j = pderiv j (polyHigherY d hd j) from polyBracket_polyCoordVF_one_left j _ j,
        pderiv_higherY]; simp only [↓reduceIte, hjs]; ring
    · by_cases hks : k = cycSucc (by omega) j
      · subst k; simp only [hjs.symm, ↓reduceIte, cycPred_cycSucc]; ring
      · simp only [hkj, hks, ↓reduceIte]; ring
  have hdiff : polyBracket d (polyCoordVF (X j) j) U₁ - U₁ =
      (6 : ℝ) • polyCoordVF ((X j) ^ 2) (cycSucc (by omega) j) := by
    funext k; rw [Pi.sub_apply, Pi.smul_apply, polyCoordVF_apply, polyBracket_polyCoordVF_X_left,
      hU₁_eq j]; simp only [↓reduceIte]; rw [hU₁_eq k]
    by_cases hkj : k = j
    · subst k; simp [hjs]
    · by_cases hks : k = cycSucc (by omega) j
      · subst k
        simp only [hjs.symm, ↓reduceIte, MvPolynomial.pderiv_mul, pderiv_six, pderiv_X_sq_self,
          MvPolynomial.smul_eq_C_mul, map_ofNat]; ring
      · have hp : cycPred (by omega) k ≠ j := mt (cycPred_eq_iff (by omega) k j).mp hks
        simp only [hkj, hks, ↓reduceIte, MvPolynomial.pderiv_mul, pderiv_two,
          MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne hp, smul_zero]; ring
  exact InPolyBracketClosure.of_smul (c := (6 : ℝ)) (by norm_num)
    (hdiff ▸ ((inAlg_deg1 d hd j j).bracket hU₁).sub hU₁)

private lemma inAlg_deg2_mixed (d : ℕ) (hd : 3 ≤ d) {j k : Fin d}
    (hjk : j ≠ cycSucc (by omega) k) :
    InAlg d hd (polyCoordVF (X k * X j) (cycSucc (by omega) k)) := by
  have hbr : polyBracket d (polyCoordVF (X j) k)
      (polyCoordVF ((X k) ^ 2) (cycSucc (by omega) k)) =
      (2 : ℝ) • polyCoordVF (X k * X j) (cycSucc (by omega) k) := by
    rw [polyBracket_polyCoordVF, pderiv_X_sq_self, MvPolynomial.pderiv_X_of_ne hjk,
      mul_zero, polyCoordVF_zero, sub_zero, ← polyCoordVF_smul]
    congr 1; rw [MvPolynomial.smul_eq_C_mul, map_ofNat]; ring
  exact InPolyBracketClosure.of_smul (c := (2 : ℝ)) (by norm_num)
    (hbr ▸ (inAlg_deg1 d hd j k).bracket (inAlg_deg2_succ d hd k))

private lemma inAlg_deg2_ne (d : ℕ) (hd : 3 ≤ d) {j m : Fin d} (hjm : j ≠ m) :
    InAlg d hd (polyCoordVF ((X j) ^ 2) m) := by
  let k : Fin d := cycPred (by omega) m
  have hsk : cycSucc (by omega) k = m := cycSucc_cycPred (by omega) m
  by_cases hjk : j = k
  · rw [hjk, ← hsk]; exact inAlg_deg2_succ d hd k
  · have hbr : polyBracket d (polyCoordVF (X j) k) (polyCoordVF (X k * X j) m) =
        polyCoordVF ((X j) ^ 2) m := by
      rw [polyBracket_polyCoordVF, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, one_mul,
        MvPolynomial.pderiv_X_of_ne hjk, mul_zero, add_zero, MvPolynomial.pderiv_X_of_ne hjm,
        mul_zero, polyCoordVF_zero, sub_zero, sq]
    exact hbr ▸ (inAlg_deg1 d hd j k).bracket (hsk ▸ inAlg_deg2_mixed d hd (hsk.symm ▸ hjm))

private lemma inAlg_deg2 (d : ℕ) (hd : 3 ≤ d) (j m : Fin d) :
    InAlg d hd (polyCoordVF ((X j) ^ 2) m) := by
  by_cases hjm : j = m
  · subst m
    set i : Fin d := cycPred (by omega) j with hi_def
    have hsi : cycSucc (by omega) i = j := cycSucc_cycPred (by omega) j
    have hij : i ≠ j := cycPred_ne_self (by omega) j
    have hjs : j ≠ cycSucc (by omega) j := (cycSucc_ne_self (by omega) j).symm
    let W := polyBracket d (polyCoordVF (X j) j)
      (polyBracket d (polyCoordVF 1 i) (polyHigherY d hd))
    have hW_eq : W = polyCoordVF ((X j) ^ 2) j +
        (2 : ℝ) • polyCoordVF (X j * X i) (cycSucc (by omega) j) -
        (2 : ℝ) • polyCoordVF ((X i) ^ 2) j -
        ∑ r ∈ Finset.univ.erase j, polyCoordVF ((X r) ^ 2) j := by
      funext k; dsimp only [W]
      rw [polyBracket_polyCoordVF_X_left, polyBracket_polyCoordVF_one_left,
        polyBracket_polyCoordVF_one_left, pderiv_higherY, pderiv_higherY, hsi, map_add,
        MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, pderiv_two,
        MvPolynomial.pderiv_X_of_ne hij]
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, polyCoordVF_apply]
      by_cases hkj : k = j
      · subst k
        simp only [↓reduceIte, hjs, ← hi_def, MvPolynomial.pderiv_X_of_ne hij, pderiv_normSq,
          MvPolynomial.smul_eq_C_mul, map_ofNat, smul_zero]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]; ring
      · by_cases hks : k = cycSucc (by omega) j
        · subst k
          simp only [hjs.symm, ↓reduceIte, cycPred_cycSucc, MvPolynomial.pderiv_X_self,
            MvPolynomial.smul_eq_C_mul, map_ofNat, map_zero, smul_zero, Finset.sum_const_zero]; ring
        · simp [hkj, hks, MvPolynomial.pderiv_X_of_ne (mt (cycPred_eq_iff (by omega) k j).mp hks)]
    have hsolve : polyCoordVF ((X j) ^ 2) j =
        W - (2 : ℝ) • polyCoordVF (X j * X i) (cycSucc (by omega) j) +
        (2 : ℝ) • polyCoordVF ((X i) ^ 2) j +
        ∑ r ∈ Finset.univ.erase j, polyCoordVF ((X r) ^ 2) j := by rw [hW_eq]; abel
    exact hsolve ▸
      ((((inAlg_deg1 d hd j j).bracket ((inAlg_deg0 d hd i).bracket (mem_higherGen_Y d hd))).sub
        ((inAlg_deg2_mixed d hd (j := i) (k := j)
          (by rw [← hsi]; exact (cycSucc_cycSucc_ne_self hd i).symm)).smul 2)).add
        ((inAlg_deg2_ne d hd hij).smul 2)).add
      (InPolyBracketClosure.sum (Finset.univ.erase j) fun r hr ↦
        inAlg_deg2_ne d hd (Finset.mem_erase.mp hr).1)
  · exact inAlg_deg2_ne d hd hjm

private lemma inAlg_deg3_ne (d : ℕ) (hd : 3 ≤ d) {k j : Fin d} (hkj : k ≠ j) :
    InAlg d hd (polyCoordVF ((X k) ^ 3) j) := by
  obtain ⟨l, hlk, _⟩ := exists_ne_two hd k j
  have h1_eq : polyBracket d (polyCoordVF ((X k) ^ 2) l) (polyCoordVF ((X l) ^ 2) j) =
      (2 : ℝ) • polyCoordVF ((X k) ^ 2 * X l) j := by
    rw [polyBracket_polyCoordVF, pderiv_X_sq_self, pderiv_X_sq_ne hkj,
      mul_zero, polyCoordVF_zero, sub_zero, ← polyCoordVF_smul]
    congr 1; rw [MvPolynomial.smul_eq_C_mul, map_ofNat]; ring
  have h1 := InPolyBracketClosure.of_smul (c := (2 : ℝ)) (by norm_num)
    (h1_eq ▸ (inAlg_deg2 d hd k l).bracket (inAlg_deg2 d hd l j))
  have h2_eq : polyBracket d (polyCoordVF (X k) l) (polyCoordVF ((X k) ^ 2 * X l) j) =
      polyCoordVF ((X k) ^ 3) j := by
    rw [polyBracket_polyCoordVF, MvPolynomial.pderiv_mul, pderiv_X_sq_ne hlk.symm,
      zero_mul, zero_add, MvPolynomial.pderiv_X_self, mul_one,
      MvPolynomial.pderiv_X_of_ne hkj, mul_zero, polyCoordVF_zero, sub_zero]
    congr 1; ring
  exact h2_eq ▸ (inAlg_deg1 d hd k l).bracket h1

/-- Exact triple adjoint identity for `ad(x^{j+1} ∂_j)^3(Y)` in dimension `d ≥ 3`:
`[x^{j+1} ∂_j, [x^{j+1} ∂_j, [x^{j+1} ∂_j, Y]]] = 6 (x^{j+1})³ ∂_{j+1} - 18 (x^{j+1})² x^j ∂_j`. -/
lemma polyBracket_ad3_higherY (d : ℕ) (hd : 3 ≤ d) (j : Fin d) :
    polyBracket d (polyCoordVF (X (cycSucc (by omega) j)) j)
      (polyBracket d (polyCoordVF (X (cycSucc (by omega) j)) j)
        (polyBracket d (polyCoordVF (X (cycSucc (by omega) j)) j) (polyHigherY d hd))) =
      (6 : ℝ) • polyCoordVF ((X (cycSucc (by omega) j)) ^ 3) (cycSucc (by omega) j) -
      (18 : ℝ) • polyCoordVF ((X (cycSucc (by omega) j)) ^ 2 * X j) j := by
  set a : Fin d := cycSucc (by omega) j with ha_def
  set S₂ : MvPolynomial (Fin d) ℝ := ∑ r : Fin d, (X r) ^ 2
  have haj : a ≠ j := cycSucc_ne_self (by omega) j
  have hpa : cycPred (by omega) a = j := cycPred_cycSucc (by omega) j
  have hpS₂ : pderiv j S₂ = 2 * X j := pderiv_normSq j
  let A := polyCoordVF (X a) j; let B₁ := polyBracket d A (polyHigherY d hd)
  let B₂ := polyBracket d A B₁
  have hB₁ : ∀ m : Fin d, B₁ m = 2 * X a * X j * X (cycPred (by omega) m) +
      (if m = a then X a * S₂ else 0) - (if m = j then X j * S₂ else 0) := fun m ↦ by
    dsimp only [B₁, A]
    rw [polyBracket_polyCoordVF_X_left, pderiv_higherY, ← ha_def, polyHigherY, hpa]
    by_cases hma : m = a
    · subst m; simp only [↓reduceIte, haj]; ring
    · by_cases hmj : m = j
      · subst m; simp only [↓reduceIte, haj.symm]; ring
      · simp only [hma, hmj, ↓reduceIte]; ring
  have hB₂ : ∀ m : Fin d, B₂ m = 2 * (X a) ^ 2 * X (cycPred (by omega) m) +
      (if m = a then 4 * (X a) ^ 2 * X j else 0) -
      (if m = j then 2 * X a * S₂ + 4 * X a * (X j) ^ 2 else 0) := fun m ↦ by
    dsimp only [B₂, A]; rw [polyBracket_polyCoordVF_X_left, hB₁ m, hB₁ a, hpa]
    by_cases hma : m = a
    · subst m
      simp only [↓reduceIte, haj, hpa, sub_zero, map_add, MvPolynomial.pderiv_mul, pderiv_two,
        MvPolynomial.pderiv_X_of_ne haj, MvPolynomial.pderiv_X_self, hpS₂]; ring
    · have hpm : cycPred (by omega) m ≠ j := mt (cycPred_eq_iff (by omega) m j).mp hma
      by_cases hmj : m = j
      · subst m
        simp only [hma, ↓reduceIte, haj, add_zero, map_sub, MvPolynomial.pderiv_mul, pderiv_two,
          MvPolynomial.pderiv_X_of_ne haj, MvPolynomial.pderiv_X_self,
          MvPolynomial.pderiv_X_of_ne hpm, hpS₂]; ring
      · simp only [hma, hmj, ↓reduceIte, add_zero, sub_zero, MvPolynomial.pderiv_mul, pderiv_two,
          MvPolynomial.pderiv_X_of_ne haj, MvPolynomial.pderiv_X_self,
          MvPolynomial.pderiv_X_of_ne hpm]; ring
  funext m; change polyBracket d A B₂ m = _
  rw [polyBracket_polyCoordVF_X_left, hB₂ m, hB₂ a, hpa,
    Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, polyCoordVF_apply, polyCoordVF_apply]
  by_cases hma : m = a
  · subst m
    simp only [↓reduceIte, haj, hpa, sub_zero, map_add, MvPolynomial.pderiv_mul, pderiv_two,
      pderiv_four, pderiv_X_sq_ne haj, MvPolynomial.pderiv_X_self, MvPolynomial.smul_eq_C_mul,
      map_ofNat, smul_zero]; ring
  · have hpm : cycPred (by omega) m ≠ j := mt (cycPred_eq_iff (by omega) m j).mp hma
    by_cases hmj : m = j
    · subst m
      simp only [hma, ↓reduceIte, haj, add_zero, map_sub, map_add, MvPolynomial.pderiv_mul,
        pderiv_two, pderiv_four, pderiv_X_sq_ne haj, pderiv_X_sq_self,
        MvPolynomial.pderiv_X_of_ne haj, MvPolynomial.pderiv_X_of_ne hpm, hpS₂,
        MvPolynomial.smul_eq_C_mul, map_ofNat]; ring
    · simp only [hma, hmj, ↓reduceIte, add_zero, sub_zero, MvPolynomial.pderiv_mul, pderiv_two,
        pderiv_X_sq_ne haj, MvPolynomial.pderiv_X_of_ne hpm, smul_zero]; ring

private lemma inAlg_deg3 (d : ℕ) (hd : 3 ≤ d) (j k : Fin d) :
    InAlg d hd (polyCoordVF ((X j) ^ 3) k) := by
  by_cases hjk : j = k
  · subst k
    let i : Fin d := cycPred (by omega) j; let A := polyCoordVF (X j) i
    have hA := inAlg_deg1 d hd j i
    have had3_eq : polyBracket d A (polyBracket d A (polyBracket d A (polyHigherY d hd))) =
        (6 : ℝ) • polyCoordVF ((X j) ^ 3) j - (18 : ℝ) • polyCoordVF ((X j) ^ 2 * X i) i := by
      have h := polyBracket_ad3_higherY d hd i; rwa [cycSucc_cycPred] at h
    have hcorr_eq : polyBracket d (polyCoordVF ((X j) ^ 2) i) (polyCoordVF ((X i) ^ 2) i) =
        (2 : ℝ) • polyCoordVF ((X j) ^ 2 * X i) i := by
      rw [polyBracket_polyCoordVF_same, pderiv_X_sq_self,
        pderiv_X_sq_ne (cycPred_ne_self (by omega) j).symm, mul_zero, sub_zero, ← polyCoordVF_smul]
      congr 1; rw [MvPolynomial.smul_eq_C_mul, map_ofNat]; ring
    have heq : (6 : ℝ) • polyCoordVF ((X j) ^ 3) j =
        polyBracket d A (polyBracket d A (polyBracket d A (polyHigherY d hd))) +
        (9 : ℝ) • polyBracket d (polyCoordVF ((X j) ^ 2) i) (polyCoordVF ((X i) ^ 2) i) := by
      rw [had3_eq, hcorr_eq, smul_smul]; norm_num
    exact InPolyBracketClosure.of_smul (c := (6 : ℝ)) (by norm_num) (heq ▸
      (hA.bracket (hA.bracket (hA.bracket (mem_higherGen_Y d hd)))).add
        (((inAlg_deg2 d hd j i).bracket (inAlg_deg2 d hd i i)).smul 9))
  · exact inAlg_deg3_ne d hd hjk

private lemma inAlg_X_pow (d : ℕ) (hd : 3 ≤ d) (i j : Fin d) (α : ℕ) :
    InAlg d hd (polyCoordVF ((X i) ^ α) j) := by
  induction α with
  | zero => simpa using inAlg_deg0 d hd j
  | succ α ih =>
    rcases α with _ | _ | _ | α
    · simpa using inAlg_deg1 d hd i j
    · exact inAlg_deg2 d hd i j
    · exact inAlg_deg3 d hd i j
    · set m : ℕ := α + 3
      have hpow : (X i : MvPolynomial (Fin d) ℝ) ^ 2 * (X i) ^ (m - 1) = (X i) ^ (m + 1) := by
        rw [← pow_add]; congr 1; omega
      have hpd : pderiv i ((X i : MvPolynomial (Fin d) ℝ) ^ m) =
          (m : MvPolynomial (Fin d) ℝ) * X i ^ (m - 1) := by
        rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self, mul_one]
      by_cases hij : i = j
      · subst j
        have hbr : polyBracket d (polyCoordVF ((X i) ^ 2) i) (polyCoordVF ((X i) ^ m) i) =
            ((m : ℝ) - 2) • polyCoordVF ((X i) ^ (m + 1)) i := by
          rw [polyBracket_polyCoordVF_same, hpd, pderiv_X_sq_self, ← polyCoordVF_smul]
          congr 1; rw [MvPolynomial.smul_eq_C_mul, map_sub, map_natCast, map_ofNat]
          linear_combination (m : MvPolynomial (Fin d) ℝ) * hpow -
            2 * (pow_succ (X i : MvPolynomial (Fin d) ℝ) m).symm
        have hne : ((m : ℝ) - 2) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : m ≠ 2))
        exact InPolyBracketClosure.of_smul hne (hbr ▸ (inAlg_deg2 d hd i i).bracket ih)
      · have hbr : polyBracket d (polyCoordVF ((X i) ^ 2) i) (polyCoordVF ((X i) ^ m) j) =
            (m : ℝ) • polyCoordVF ((X i) ^ (m + 1)) j := by
          rw [polyBracket_polyCoordVF, hpd, pderiv_X_sq_ne hij,
            mul_zero, polyCoordVF_zero, sub_zero, ← polyCoordVF_smul]
          congr 1; rw [MvPolynomial.smul_eq_C_mul, map_natCast]
          linear_combination (m : MvPolynomial (Fin d) ℝ) * hpow
        exact InPolyBracketClosure.of_smul (Nat.cast_ne_zero.mpr (by omega))
          (hbr ▸ (inAlg_deg2 d hd i i).bracket ih)

private lemma inAlg_monomial (d : ℕ) (hd : 3 ≤ d) (m : Fin d →₀ ℕ) (j : Fin d) :
    InAlg d hd (polyCoordVF (monomial m 1) j) := by
  suffices H : ∀ N : ℕ, ∀ u : Fin d →₀ ℕ, (u.support.erase j).card = N →
      InAlg d hd (polyCoordVF (monomial u 1) j) from H (m.support.erase j).card m rfl
  intro N; induction N with
  | zero =>
    intro u hu
    have hu_eq : u = Finsupp.single j (u j) := by
      ext r; by_cases hr : r = j
      · subst hr; simp
      · rw [Finsupp.single_eq_of_ne hr]; by_contra hne
        exact Finset.notMem_empty r
          (Finset.card_eq_zero.mp hu ▸ Finset.mem_erase.mpr ⟨hr, Finsupp.mem_support_iff.mpr hne⟩)
    rw [hu_eq, ← MvPolynomial.X_pow_eq_monomial]; exact inAlg_X_pow d hd j j (u j)
  | succ N ih =>
    intro u hu
    obtain ⟨r, hr_mem⟩ := Finset.card_pos.mp (by omega : 0 < (u.support.erase j).card)
    have hrj : r ≠ j := (Finset.mem_erase.mp hr_mem).1
    let u' : Fin d →₀ ℕ := u - Finsupp.single r (u r) + Finsupp.single j 1
    have hu'_erase : u'.support.erase j = (u.support.erase j).erase r := by
      ext s; simp only [Finset.mem_erase, Finsupp.mem_support_iff, u', Finsupp.add_apply,
        Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hsj : s = j <;> by_cases hsr : s = r <;> simp_all [hrj.symm, Ne.symm]
    have hu'_card : (u'.support.erase j).card = N := by
      rw [hu'_erase, Finset.card_erase_of_mem hr_mem, hu]; omega
    have hu'_sub : u' - Finsupp.single j 1 = u - Finsupp.single r (u r) := by
      ext s; simp only [u', Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]
      split_ifs <;> subst_vars <;> omega
    have hu'_add : Finsupp.single r (u r) + (u - Finsupp.single r (u r)) = u := by
      ext s; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs <;> subst_vars <;> omega
    have hbr : polyBracket d (polyCoordVF ((X r) ^ (u r)) j) (polyCoordVF (monomial u' 1) j) =
        ((u j + 1 : ℕ) : ℝ) • polyCoordVF (monomial u 1) j := by
      rw [polyBracket_polyCoordVF_same, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_of_ne hrj,
        mul_zero, mul_zero, sub_zero, MvPolynomial.pderiv_monomial, hu'_sub,
        show u' j = u j + 1 by simp [u', hrj], one_mul, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, one_mul, hu'_add, ← polyCoordVF_smul]
      congr 1; rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    exact InPolyBracketClosure.of_smul (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (u j)))
      (hbr ▸ (inAlg_X_pow d hd r j (u r)).bracket (ih u' hu'_card))

/-- **Full polynomial Lie-algebra generation (`d ≥ 3`)**:
Every coordinate polynomial vector field `p ∂_j` on `ℝ^d` lies in the algebraic Lie bracket
closure of `{∂_1, Y}`. -/
theorem inPolyBracketClosure_polyCoordVF (d : ℕ) (hd : 3 ≤ d)
    (p : MvPolynomial (Fin d) ℝ) (j : Fin d) :
    InPolyBracketClosure d {polyHigherX d hd, polyHigherY d hd} (polyCoordVF p j) := by
  have hdecomp : polyCoordVF p j =
      ∑ m ∈ p.support, (p.coeff m) • polyCoordVF (monomial m 1) j := by
    funext k; simp only [Finset.sum_apply, Pi.smul_apply, polyCoordVF_apply]
    by_cases hk : k = j
    · simp only [hk, ↓reduceIte, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]; exact p.as_sum
    · simp [hk]
  exact hdecomp ▸ InPolyBracketClosure.sum p.support fun m _ ↦
    (inAlg_monomial d hd m j).smul (p.coeff m)

end PolyBracketClosure

section HigherDimControllability

private lemma contMDiff_mem_higherPair {d : ℕ} (hd : 3 ≤ d)
    {V : Π x : EuclideanSpace ℝ (Fin d), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x}
    (hV : V ∈ ({vfHigherX d hd, vfHigherY d hd} : Set _)) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)).tangent ∞ (T% V) := by
  rcases hV with rfl | rfl
  · exact contMDiff_evalPolyVF d (polyHigherX d hd)
  · exact contMDiff_evalPolyVF d (polyHigherY d hd)

/-- **Higher-Dimensional Bracket-Generating Family (`d ≥ 3`)**:
For every `d ≥ 3` and every landmark count `n : ℕ`, the lifted pair `{ℓ ∂_1, ℓ Y}` is
bracket-generating on `LM^n(ℝ^d)`. -/
theorem isBracketGeneratingFamily_higherDim (n d : ℕ) (hd : 3 ≤ d) :
    Manifold.IsBracketGeneratingFamily 𝓘(ℝ, Fin n → EuclideanSpace ℝ (Fin d))
      {liftVectorField n (vfHigherX d hd), liftVectorField n (vfHigherY d hd)} := by
  rcases n with _ | n
  · intro q; rw [eq_top_iff]; intro v _
    rw [show v = 0 from funext fun i ↦ i.elim0]; exact Submodule.zero_mem _
  · refine isBracketGeneratingFamily_of_poly_degree_eq (Nat.succ_pos n) fun j p _ ↦ ?_
    have hpoly : Manifold.InBracketClosure 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
        {vfHigherX d hd, vfHigherY d hd} (evalPolyVF d (polyCoordVF p j)) := by
      simpa only [Set.image_pair, vfHigherX, vfHigherY] using
        (inPolyBracketClosure_polyCoordVF d hd p j).toManifold
    simpa only [Set.image_pair, liftVectorField_def] using
      inBracketClosure_liftVectorFieldOn (LandmarkManifold (n + 1) (EuclideanSpace ℝ (Fin d)))
        (fun _ hV ↦ contMDiff_mem_higherPair hd hV) hpoly

/-- **Higher-Dimensional Bracket-Generating Distribution (`d ≥ 3`)**:
For every `d ≥ 3` and every `n : ℕ`, the lifted distribution `E = span {ℓ ∂_1, ℓ Y}` is
bracket-generating on `LM^n(ℝ^d)`. -/
theorem isBracketGenerating_higherDim (n d : ℕ) (hd : 3 ≤ d) :
    Manifold.IsBracketGenerating 𝓘(ℝ, Fin n → EuclideanSpace ℝ (Fin d))
      (liftDistribution n {vfHigherX d hd, vfHigherY d hd}) := by
  refine Manifold.isBracketGenerating_of_subset ?_ (isBracketGeneratingFamily_higherDim n d hd)
  rintro V (rfl | rfl) <;>
    exact ⟨contMDiff_liftVectorField (contMDiff_mem_higherPair hd (by simp)),
      fun _ ↦ Submodule.subset_span ⟨_, by simp, rfl⟩⟩

/-- **Higher-Dimensional Horizontal Controllability (`d ≥ 3`)**:
For every `d ≥ 3` and every `n : ℕ`, the horizontal orbit of every configuration under
`E = span {ℓ ∂_1, ℓ Y}` is all of `LM^n(ℝ^d)`. -/
theorem controllability_higherDim (n d : ℕ) (hd : 3 ≤ d)
    (q : ↥(LandmarkManifold n (EuclideanSpace ℝ (Fin d)))) :
    Manifold.horizontalOrbit 𝓘(ℝ, Fin n → EuclideanSpace ℝ (Fin d))
      (liftDistribution n {vfHigherX d hd, vfHigherY d hd}) q = Set.univ := by
  have : ConnectedSpace ↥(LandmarkManifold n (EuclideanSpace ℝ (Fin d))) :=
    connectedSpace_landmarkManifold (by rw [finrank_euclideanSpace_fin]; omega)
  exact Manifold.chow_rashevsky (isBracketGenerating_higherDim n d hd) q

/-- **Higher-Dimensional Flow-Orbit Accessibility (`d ≥ 3`)**:
For every `d ≥ 3` and every `n : ℕ`, the flow orbit of `{ℓ ∂_1, ℓ Y}` on `LM^n(ℝ^d)` from any
base configuration `q` is all of `LM^n(ℝ^d)`. -/
theorem flowOrbit_higherDim (n d : ℕ) (hd : 3 ≤ d)
    (q : ↥(LandmarkManifold n (EuclideanSpace ℝ (Fin d)))) :
    Manifold.flowOrbit 𝓘(ℝ, Fin n → EuclideanSpace ℝ (Fin d))
      {liftVectorField n (vfHigherX d hd), liftVectorField n (vfHigherY d hd)} q = Set.univ := by
  have : ConnectedSpace ↥(LandmarkManifold n (EuclideanSpace ℝ (Fin d))) :=
    connectedSpace_landmarkManifold (by rw [finrank_euclideanSpace_fin]; omega)
  refine Manifold.flowOrbit_eq_univ ?_ (isBracketGeneratingFamily_higherDim n d hd) q
  rintro V (rfl | rfl) <;> exact contMDiff_liftVectorField (contMDiff_mem_higherPair hd (by simp))

/-- **Higher-Dimensional Simultaneous Alternating-Flow Steering (`d ≥ 3`)**:
For any `d ≥ 3` and any two configurations `x, y` of `n` distinct landmarks in `ℝ^d`, there exist
`l ≥ 1` and times `s, t : Fin l → ℝ` such that `e^{s_0 ∂_1} ∘ e^{t_0 Y} ∘ ⋯ ∘ e^{s_{l-1} ∂_1}
∘ e^{t_{l-1} Y}` is valid at every `x i` and maps `x i` to `y i` simultaneously for all `i`. -/
theorem alternatingFlow_higherDim {n d : ℕ} (hd : 3 ≤ d)
    {x y : Fin n → EuclideanSpace ℝ (Fin d)}
    (hx : Function.Injective x) (hy : Function.Injective y) :
    ∃ l : ℕ, 1 ≤ l ∧ ∃ s t : Fin l → ℝ, ∀ i : Fin n,
      PaperAlternatingFlowValid 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
        (vfHigherX d hd) (vfHigherY d hd) s t (x i) ∧
      evalPaperAlternatingFlow 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
        (vfHigherX d hd) (vfHigherY d hd) s t (x i) = y i := by
  have hpq : Manifold.FlowReachable 𝓘(ℝ, Fin n → EuclideanSpace ℝ (Fin d))
      {liftVectorField n (vfHigherX d hd), liftVectorField n (vfHigherY d hd)}
      ⟨x, mem_landmarkManifold.mpr hx⟩ ⟨y, mem_landmarkManifold.mpr hy⟩ := by
    rw [← Manifold.mem_flowOrbit, flowOrbit_higherDim n d hd ⟨x, mem_landmarkManifold.mpr hx⟩]
    exact Set.mem_univ _
  exact exists_paperAlternatingFlow_of_flowReachable (LandmarkManifold n (EuclideanSpace ℝ (Fin d)))
    ((contMDiff_evalPolyVF d (polyHigherX d hd)).of_le (by simp))
    ((contMDiff_evalPolyVF d (polyHigherY d hd)).of_le (by simp)) hpq

end HigherDimControllability

end Papers.arxiv_2403_08090
