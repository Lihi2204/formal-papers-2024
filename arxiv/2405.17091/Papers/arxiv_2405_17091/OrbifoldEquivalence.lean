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

public import PaperLib.RingTheory.MatrixFactorization.EquivariantOrbifold
public import Papers.arxiv_2405_17091.ChoiceGraphs
public import Papers.arxiv_2405_17091.ChoicePolynomials
public import Papers.arxiv_2405_17091.QuasihomogeneousBasics

import Mathlib.Tactic.FinCases
import TauCeti.Algebra.MvPolynomial.PDeriv

/-!
# Crepant Resolutions and Orbifold Equivalence for Loops with Branches

Formalization of Sections 6 and 7 of Anton Rarovskii, *Non-invertible quasihomogeneous singularities
and their Landau--Ginzburg orbifolds* (`arXiv:2405.17091v2`, updated 2025-07-18), establishing the
crepant orbifold equivalence between a $\mathbb{Z}/2\mathbb{Z}$-Landau--Ginzburg orbifold obtained
by adjoining an isolated quadratic term $x_{N+1}^2$ to a loop-with-branches potential with an even
leaf exponent and the non-equivariant potential obtained by gluing the isolated vertex to that leaf.

## Main declarations and source correspondence

- Section 6.1 (Theorem `\label{equiv}`): `crepant_orbifold_equivalence`,
  `a1_crepant_orbifold_equivalence`.
- Section 6.2 & Section 7 setup and chart pullbacks (Equation `\label{exform}`, lines 840–906):
  `halveCoord`, `isolatedQuadGraph`, `preGluedExponents`, `preGluedPoly`, `gluedPoly`,
  `leafQuadSignAction`, `leafQuadFan`, `chartPullback_zero_preGluedPoly`,
  `chartPullback_one_preGluedPoly`.
- Section 7 weights and graph correspondence (Proposition L907, Corollary L918):
  `rationalWeight_leaf_lt_half`, `preGlued_reducedWeights`, `glued_reducedWeights`,
  `isWeightedHomogeneous_gluedPoly`, `gluedPoly_graph_correspondence`.
- Section 7 critical-locus analysis and Theorem `\label{main}` (Proposition L924, lines 856–965):
  `chartPullback_one_no_critical_points`, `isNonDegenerateAtOrigin_chartPullback_zero`,
  `isNonDegenerateAtOrigin_gluedPoly`, `orbifold_equivalence_gluedPoly`.

## Axioms and external dependencies

The categorical equivalence theorems (`crepant_orbifold_equivalence`,
`a1_crepant_orbifold_equivalence`, `orbifold_equivalence_gluedPoly`) invoke the allowlisted
published theorem
`RingTheory.MatrixFactorization.baranovskyPecharich_ionov_crepant_orbifold_equivalence` (Kawamata
2005; Baranovsky--Pecharich 2010; Orlov 2012; Ionov 2023). All chart-pullback identities, weight
transformations, smoothness of chart `1`, and origin non-degeneracy of $\bar{f}$ are proved under
standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_17091

open MvPolynomial RingTheory.MatrixFactorization CategoryTheory CategoryTheory.Idempotents

/-! ### 1. Section 6.1: Background and Crepant Orbifold Equivalence (Theorem `\label{equiv}`) -/

section BackgroundEquivalence

/-- **Theorem `\label{equiv}`** (Baranovsky--Pecharich, Ionov): if a faithful diagonal
$\mathrm{SL}_n(\mathbb{C})$ action $\chi : G \to (\mathbb{C}^\times)^n$ of a finite abelian group
admits a projective crepant toric fan $F$, and a $G$-invariant polynomial
$f \in \mathbb{C}[X_1, \dots, X_n]$ with $f(0) = 0$ is non-degenerate at the origin, such that
chart $\alpha_0$ pulls $f$ back to an origin-non-degenerate polynomial while every other chart
$\alpha \neq \alpha_0$ has no critical points on $\mathbb{C}^n$, then
`Karoubi (HMF(F.chartPullback α₀ f))` is equivalent to `Karoubi (HMF^G(f))`. -/
theorem crepant_orbifold_equivalence
    {n : ℕ} {G : Type*} [CommGroup G] [Finite G]
    (χ : G →* (Fin n → ℂˣ)) (hχ_inj : Function.Injective χ)
    (hχ_sl : ∀ g : G, ∏ i : Fin n, (χ g i : ℂ) = 1)
    (F : CrepantToricFan χ) (f : MvPolynomial (Fin n) ℂ)
    (hf_inv : ∀ g : G, rescale (fun i ↦ (χ g i : ℂ)) f = f)
    (hf_zero : eval 0 f = 0) (hf_nd : f.IsNonDegenerateAtOrigin)
    (α₀ : Fin F.numCharts)
    (hα₀_nd : (F.chartPullback α₀ f).IsNonDegenerateAtOrigin)
    (hother_smooth : ∀ α : Fin F.numCharts, α ≠ α₀ →
      ∀ x : Fin n → ℂ, ∃ i, eval x (pderiv i (F.chartPullback α f)) ≠ 0) :
    Nonempty (CategoryTheory.Equivalence
      (Karoubi (TauCeti.MatrixFactorization.HomotopyCategory
        (S := MvPolynomial (Fin n) ℂ) (w := F.chartPullback α₀ f)))
      (Karoubi (EquivariantMatrixFactorization.HomotopyCategory
        (diagRescaleAction χ) f))) := by
  have : Fintype G := Fintype.ofFinite G
  exact baranovskyPecharich_ionov_crepant_orbifold_equivalence χ hχ_inj hχ_sl F f hf_inv hf_zero
    (isNonDegenerateAtOrigin_iff.mp hf_nd) α₀ (isNonDegenerateAtOrigin_iff.mp hα₀_nd) hother_smooth

/-- Specialization of Theorem `\label{equiv}` to the two-chart $A_1$ crepant toric fan resolving
$\mathbb{C}^n / (\mathbb{Z}/2\mathbb{Z})$ with sign flips on distinct coordinates `i₀ ≠ i₁`. -/
theorem a1_crepant_orbifold_equivalence
    {n : ℕ} {i₀ i₁ : Fin n} (hne : i₀ ≠ i₁) (f : MvPolynomial (Fin n) ℂ)
    (hf_inv : ∀ g : Multiplicative (ZMod 2),
      rescale (fun i ↦ (a1SignAction i₀ i₁ g i : ℂ)) f = f)
    (hf_zero : eval 0 f = 0) (hf_nd : f.IsNonDegenerateAtOrigin)
    (h0_nd : ((a1CrepantToricFan hne).chartPullback 0 f).IsNonDegenerateAtOrigin)
    (h1_smooth : ∀ x : Fin n → ℂ,
      ∃ i, eval x (pderiv i ((a1CrepantToricFan hne).chartPullback 1 f)) ≠ 0) :
    Nonempty (CategoryTheory.Equivalence
      (Karoubi (TauCeti.MatrixFactorization.HomotopyCategory
        (S := MvPolynomial (Fin n) ℂ) (w := (a1CrepantToricFan hne).chartPullback 0 f)))
      (Karoubi (EquivariantMatrixFactorization.HomotopyCategory
        (diagRescaleAction (a1SignAction i₀ i₁)) f))) :=
  crepant_orbifold_equivalence_a1 hne f hf_inv hf_zero
    (isNonDegenerateAtOrigin_iff.mp hf_nd) (isNonDegenerateAtOrigin_iff.mp h0_nd) h1_smooth

end BackgroundEquivalence

/-! ### 2. Coordinate Halving and Even-Exponent Symmetries -/

section CoordinateHalving

private lemma eval_aeval_eq {σ τ R : Type*} [CommSemiring R] (f : σ → MvPolynomial τ R)
    (x : τ → R) (p : MvPolynomial σ R) :
    eval x (aeval f p) = eval (fun i ↦ eval x (f i)) p := by
  simpa [aeval_eq_eval] using comp_aeval_apply (f := f) (aeval x) p

/-- Halves the exponent of coordinate `i` in every monomial of `p`, mapping `X_i ^ (2 k)` to
`X_i ^ k`. -/
noncomputable def halveCoord {R : Type*} [CommSemiring R] {m : ℕ} (i : Fin m)
    (p : MvPolynomial (Fin m) R) : MvPolynomial (Fin m) R :=
  ∑ d ∈ p.support, monomial (d.update i (d i / 2)) (p.coeff d)

theorem halveCoord_def {R : Type*} [CommSemiring R] {m : ℕ} (i : Fin m)
    (p : MvPolynomial (Fin m) R) :
    halveCoord i p = ∑ d ∈ p.support, monomial (d.update i (d i / 2)) (p.coeff d) := by rfl

private lemma halveCoord_eq_sum_superset {R : Type*} [CommSemiring R] {m : ℕ} (i : Fin m)
    (p : MvPolynomial (Fin m) R) {s : Finset (Fin m →₀ ℕ)} (hs : p.support ⊆ s) :
    halveCoord i p = ∑ d ∈ s, monomial (d.update i (d i / 2)) (p.coeff d) :=
  (halveCoord_def i p).trans <| Finset.sum_subset hs fun d _ hd ↦ by
    rw [notMem_support_iff.mp hd, monomial_zero]

@[simp] theorem halveCoord_zero {R : Type*} [CommSemiring R] {m : ℕ} (i : Fin m) :
    halveCoord i (0 : MvPolynomial (Fin m) R) = 0 := by simp [halveCoord_def]

theorem halveCoord_add {R : Type*} [CommSemiring R] {m : ℕ} (i : Fin m)
    (p q : MvPolynomial (Fin m) R) :
    halveCoord i (p + q) = halveCoord i p + halveCoord i q := by
  rw [halveCoord_eq_sum_superset i (p + q) support_add,
    halveCoord_eq_sum_superset i p Finset.subset_union_left,
    halveCoord_eq_sum_superset i q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun d _ ↦ by
    rw [show (p + q).coeff d = p.coeff d + q.coeff d from rfl, map_add]

theorem halveCoord_monomial {R : Type*} [CommSemiring R] {m : ℕ} (i : Fin m)
    (d : Fin m →₀ ℕ) (c : R) :
    halveCoord i (monomial d c) = monomial (d.update i (d i / 2)) c := by
  rw [halveCoord_eq_sum_superset i (monomial d c) support_monomial_subset, Finset.sum_singleton]
  simp

theorem halveCoord_sum {R : Type*} [CommSemiring R] {m : ℕ} {α : Type*} (i : Fin m)
    (s : Finset α) (g : α → MvPolynomial (Fin m) R) :
    halveCoord i (∑ a ∈ s, g a) = ∑ a ∈ s, halveCoord i (g a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, halveCoord_add, ih, Finset.sum_insert ha]

/-- Re-evaluating `halveCoord i p` at `X_i ↦ X_i ^ 2` recovers `p` when all `i`-exponents in
`p.support` are even. -/
theorem aeval_sq_halveCoord {R : Type*} [CommSemiring R] {m : ℕ} {i : Fin m}
    {p : MvPolynomial (Fin m) R} (heven : ∀ d ∈ p.support, Even (d i)) :
    aeval (fun j : Fin m ↦ if j = i then (X i : MvPolynomial (Fin m) R) ^ 2 else X j)
      (halveCoord i p) = p := by
  rw [halveCoord_def, map_sum]; conv_rhs => rw [p.as_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [aeval_monomial, algebraMap_eq, monomial_eq, Finsupp.prod_of_support_subset (d.update i _)
    (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
    Finsupp.prod_of_support_subset d (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
  congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
  by_cases hji : j = i
  · subst hji; obtain ⟨k, hk⟩ := heven d hd
    rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), Finsupp.update_apply,
      ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), ← pow_mul]; congr 1; omega
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hji h).elim), Finsupp.update_apply,
      ite_eq_right_iff.mpr (fun h ↦ (hji h).elim)]

/-- For `p` with even `i`-exponents, `eval 0 (pderiv i (halveCoord i p))` equals the pure
quadratic coefficient `p.coeff (Finsupp.single i 2)`. -/
theorem eval_zero_pderiv_halveCoord {R : Type*} [CommSemiring R] {m : ℕ} {i : Fin m}
    {p : MvPolynomial (Fin m) R} (heven : ∀ d ∈ p.support, Even (d i)) :
    eval 0 (pderiv i (halveCoord i p)) = p.coeff (Finsupp.single i 2) := by
  have hterm : ∀ d ∈ p.support,
      eval 0 (pderiv i (monomial (d.update i (d i / 2)) (p.coeff d))) =
        if d = Finsupp.single i 2 then p.coeff d else 0 := fun d hd ↦ by
    rw [pderiv_monomial, eval_monomial]
    by_cases heq : d = Finsupp.single i 2
    · subst heq
      have hupd : (Finsupp.single i 2).update i ((Finsupp.single i 2) i / 2) =
          Finsupp.single i 1 := by
        ext j; rw [Finsupp.update_apply]; by_cases hji : j = i <;> simp [hji]
      rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), hupd, Finsupp.single_eq_same,
        Nat.cast_one, mul_one, tsub_self]; simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ (heq h).elim)]
      let diff : Fin m →₀ ℕ := d.update i (d i / 2) - Finsupp.single i 1
      by_cases hsub0 : diff = 0
      · by_cases hdi : d.update i (d i / 2) i = 0
        · simp [hdi]
        · exfalso; apply heq; ext j
          have hj := DFunLike.congr_fun hsub0 j
          simp only [diff, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.coe_zero, Pi.zero_apply,
            tsub_eq_zero_iff_le, Finsupp.update_apply] at hdi hj
          by_cases hji : j = i
          · subst hji; obtain ⟨k, hk⟩ := heven d hd
            simp only [↓reduceIte, Finsupp.single_eq_same] at hdi hj ⊢; omega
          · simp only [hji, ↓reduceIte, Finsupp.single_eq_of_ne hji] at hj ⊢; omega
      · obtain ⟨j, hj⟩ : ∃ j, diff j ≠ 0 := by
          by_contra hall; push Not at hall; exact hsub0 (Finsupp.ext hall)
        have hp0 : (diff.prod fun _ e ↦ (0 : R) ^ e) = 0 :=
          Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hj) (zero_pow hj)
        exact mul_eq_zero_of_right _ hp0
  rw [halveCoord_def, map_sum, eval_sum, Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hmem : Finsupp.single i 2 ∈ p.support
  · simp [hmem]
  · simp [hmem, notMem_support_iff.mp hmem]

/-- Monomial-level support inclusion for `halveCoord`. -/
theorem support_halveCoord_subset {R : Type*} [CommSemiring R] {m : ℕ} (i : Fin m)
    (p : MvPolynomial (Fin m) R) :
    (halveCoord i p).support ⊆ p.support.image (fun d ↦ d.update i (d i / 2)) := by
  classical
  intro e he
  obtain ⟨d, hd, hde⟩ := Finset.mem_biUnion.mp (support_sum (halveCoord_def i p ▸ he))
  exact Finset.mem_image.mpr ⟨d, hd, (Finset.mem_singleton.mp (support_monomial_subset hde)).symm⟩

/-- Halving coordinate `t` of a leaf-doubled `unitChoicePoly` restores the base `unitChoicePoly`. -/
theorem halveCoord_unitChoicePoly_leaf {R : Type*} [CommSemiring R] {n : ℕ}
    {κ₀ : Fin n → Fin n} {t : Fin n} (ht : t ∈ leaves κ₀) (a₀ : Fin n → ℕ) :
    halveCoord t (unitChoicePoly R κ₀ (Function.update a₀ t (2 * a₀ t))) =
      unitChoicePoly R κ₀ a₀ := by
  rw [unitChoicePoly_def, choicePoly_eq_sum_monomial, halveCoord_sum,
    unitChoicePoly_def, choicePoly_eq_sum_monomial]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [halveCoord_monomial]
  refine congrArg (fun d ↦ monomial d (1 : R)) (Finsupp.ext fun i ↦ ?_)
  have hkt : κ₀ j ≠ t := (mem_leaves_iff κ₀ t).mp ht j
  rw [Finsupp.update_apply]
  by_cases hit : i = t
  · subst hit; simp only [↓reduceIte, choiceExponent_apply, hkt, add_zero]
    by_cases hji : j = i
    · subst hji; simp [Function.update_self]
    · simp [hji]
  · simp only [hit, ↓reduceIte, choiceExponent_apply]
    by_cases hji : j = i
    · subst hji; simp [Function.update_of_ne hit]
    · simp [hji]

/-- Every monomial in `unitChoicePoly R κ₀ (Function.update a₀ t (2 * a₀ t))` has even `t`-exponent
when `t ∈ leaves κ₀`. -/
theorem even_leaf_support_unitChoicePoly {R : Type*} [CommSemiring R] {n : ℕ}
    {κ₀ : Fin n → Fin n} {t : Fin n} (ht : t ∈ leaves κ₀) (a₀ : Fin n → ℕ)
    {d : Fin n →₀ ℕ}
    (hd : d ∈ (unitChoicePoly R κ₀ (Function.update a₀ t (2 * a₀ t))).support) :
    Even (d t) := by
  rw [unitChoicePoly_def] at hd
  obtain ⟨j, rfl⟩ := (mem_choiceSupport_iff _ _ _).mp
    (support_choicePoly_subset κ₀ (Function.update a₀ t (2 * a₀ t)) (fun _ : Fin n ↦ (1 : R)) hd)
  have hkt : κ₀ j ≠ t := (mem_leaves_iff κ₀ t).mp ht j
  rw [choiceExponent_apply, ite_eq_right_iff.mpr (fun h ↦ (hkt h).elim), add_zero]
  by_cases hjt : j = t
  · subst hjt; simp [Function.update_self]
  · simp [hjt]

/-- `Even (d i)` for all `d ∈ p.support` is equivalent to invariance under flipping coordinate `i`
over `ℂ`. -/
theorem forall_even_support_iff_rescale_neg_one {m : ℕ} (i : Fin m) (p : MvPolynomial (Fin m) ℂ) :
    (∀ d ∈ p.support, Even (d i)) ↔
      rescale (Function.update (1 : Fin m → ℂ) i (-1)) p = p := by
  have hprod : ∀ d : Fin m →₀ ℕ,
      (d.prod fun j k ↦ (Function.update (1 : Fin m → ℂ) i (-1) j) ^ k) = (-1 : ℂ) ^ d i := by
    intro d
    rw [Finsupp.prod_of_support_subset d (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
      Finset.prod_eq_single i]
    · simp [Function.update_self]
    · intro j _ hji; simp [Function.update_of_ne hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  constructor
  · intro heven; ext d; rw [coeff_rescale, hprod]
    by_cases hd : d ∈ p.support
    · rw [(heven d hd).neg_one_pow, one_mul]
    · rw [notMem_support_iff.mp hd, mul_zero]
  · intro hres d hd
    have hc := congrArg (fun q : MvPolynomial (Fin m) ℂ ↦ q.coeff d) hres
    rw [coeff_rescale, hprod] at hc
    have hpow : (-1 : ℂ) ^ d i = 1 :=
      mul_right_cancel₀ (mem_support_iff.mp hd) (hc.trans (one_mul _).symm)
    rcases Nat.even_or_odd (d i) with h | h
    · exact h
    · rw [h.neg_one_pow] at hpow; norm_num at hpow

end CoordinateHalving

/-! ### 3. Section 6.2 & Section 7 Gluing Setup and Explicit Chart Pullbacks -/

section GluingSetup

/-- Choice map $\Gamma_\kappa = \Gamma_{\kappa_0} \sqcup \{\bullet_{n+1}\}$ adjoining one isolated
fixed vertex `Fin.last n` to $\kappa_0 : \mathrm{Fin}\,n \to \mathrm{Fin}\,n$. -/
def isolatedQuadGraph {n : ℕ} (κ₀ : Fin n → Fin n) : Fin (n + 1) → Fin (n + 1) :=
  Fin.lastCases (Fin.last n) fun j ↦ (κ₀ j).castSucc

theorem isolatedQuadGraph_def {n : ℕ} (κ₀ : Fin n → Fin n) :
    isolatedQuadGraph κ₀ = Fin.lastCases (Fin.last n) fun j ↦ (κ₀ j).castSucc := by rfl

@[simp, grind =] theorem isolatedQuadGraph_castSucc {n : ℕ} (κ₀ : Fin n → Fin n) (j : Fin n) :
    isolatedQuadGraph κ₀ j.castSucc = (κ₀ j).castSucc := Fin.lastCases_castSucc j

@[simp, grind =] theorem isolatedQuadGraph_last {n : ℕ} (κ₀ : Fin n → Fin n) :
    isolatedQuadGraph κ₀ (Fin.last n) = Fin.last n := Fin.lastCases_last

/-- Pre-glued exponent vector $(a_0[t \mapsto 2 a_0(t)], 1)$ on `Fin (n + 1)`. -/
def preGluedExponents {n : ℕ} (a₀ : Fin n → ℕ) (t : Fin n) : Fin (n + 1) → ℕ :=
  Fin.lastCases 1 (Function.update a₀ t (2 * a₀ t))

theorem preGluedExponents_def {n : ℕ} (a₀ : Fin n → ℕ) (t : Fin n) :
    preGluedExponents a₀ t = Fin.lastCases 1 (Function.update a₀ t (2 * a₀ t)) := by rfl

@[simp, grind =] theorem preGluedExponents_castSucc {n : ℕ} (a₀ : Fin n → ℕ) (t j : Fin n) :
    preGluedExponents a₀ t j.castSucc = Function.update a₀ t (2 * a₀ t) j :=
  Fin.lastCases_castSucc j

@[simp, grind =] theorem preGluedExponents_last {n : ℕ} (a₀ : Fin n → ℕ) (t : Fin n) :
    preGluedExponents a₀ t (Fin.last n) = 1 := Fin.lastCases_last

/-- Pre-glued potential $f = f_\kappa + f_{\mathrm{add}}$ in $\mathbb{C}[X_0, \dots, X_n]$. -/
noncomputable def preGluedPoly {n : ℕ} (κ₀ : Fin n → Fin n) (a₀ : Fin n → ℕ) (t : Fin n)
    (fAdd₀ : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin (n + 1)) ℂ :=
  unitChoicePoly ℂ (isolatedQuadGraph κ₀) (preGluedExponents a₀ t) + rename Fin.castSucc fAdd₀

theorem preGluedPoly_def {n : ℕ} (κ₀ : Fin n → Fin n) (a₀ : Fin n → ℕ) (t : Fin n)
    (fAdd₀ : MvPolynomial (Fin n) ℂ) :
    preGluedPoly κ₀ a₀ t fAdd₀ =
      unitChoicePoly ℂ (isolatedQuadGraph κ₀) (preGluedExponents a₀ t) +
        rename Fin.castSucc fAdd₀ := by rfl

/-- Decomposition $f = \mathrm{rename}(f_0) + X_n^2$ of `preGluedPoly`. -/
theorem preGluedPoly_eq_rename_add_sq {n : ℕ} (κ₀ : Fin n → Fin n) (a₀ : Fin n → ℕ) (t : Fin n)
    (fAdd₀ : MvPolynomial (Fin n) ℂ) :
    preGluedPoly κ₀ a₀ t fAdd₀ =
      rename Fin.castSucc (unitChoicePoly ℂ κ₀ (Function.update a₀ t (2 * a₀ t)) + fAdd₀) +
        X (Fin.last n) ^ 2 := by
  rw [preGluedPoly_def, isolatedQuadGraph_def, preGluedExponents_def,
    unitChoicePoly_addIsolatedQuadratic, map_add]; ring

/-- Glued potential $\bar{f} = f_{\bar{\kappa}} + \bar{f}_{\mathrm{add}}$ on `Fin (n + 1)`
(Theorem `\label{main}` (2)). -/
noncomputable def gluedPoly {n : ℕ} (κ₀ : Fin n → Fin n) (a₀ : Fin n → ℕ) (t : Fin n)
    (fAdd₀ : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin (n + 1)) ℂ :=
  unitChoicePoly ℂ (gluePoint κ₀ t) (Fin.lastCases 2 a₀) +
    rename Fin.castSucc (halveCoord t fAdd₀)

theorem gluedPoly_def {n : ℕ} (κ₀ : Fin n → Fin n) (a₀ : Fin n → ℕ) (t : Fin n)
    (fAdd₀ : MvPolynomial (Fin n) ℂ) :
    gluedPoly κ₀ a₀ t fAdd₀ =
      unitChoicePoly ℂ (gluePoint κ₀ t) (Fin.lastCases 2 a₀) +
        rename Fin.castSucc (halveCoord t fAdd₀) := by rfl

/-- Decomposition $\bar{f} = \mathrm{rename}(f_{\kappa_0} + \bar{f}_{\mathrm{add}}) + X_n^2 X_t$
of `gluedPoly` (Equation `\label{exform}`). -/
theorem gluedPoly_eq_rename_add_mul {n : ℕ} (κ₀ : Fin n → Fin n) (a₀ : Fin n → ℕ) (t : Fin n)
    (fAdd₀ : MvPolynomial (Fin n) ℂ) :
    gluedPoly κ₀ a₀ t fAdd₀ =
      rename Fin.castSucc (unitChoicePoly ℂ κ₀ a₀ + halveCoord t fAdd₀) +
        X (Fin.last n) ^ 2 * X t.castSucc := by
  rw [gluedPoly_def, unitChoicePoly_eq_sum, Fin.sum_univ_castSucc, gluePoint_last,
    Fin.lastCases_last, map_add, unitChoicePoly_eq_sum, map_sum]
  have hsum :
      (∑ j : Fin n,
        (X j.castSucc : MvPolynomial (Fin (n + 1)) ℂ) ^ Fin.lastCases 2 a₀ j.castSucc *
          X (gluePoint κ₀ t j.castSucc)) =
      ∑ j : Fin n, rename Fin.castSucc ((X j : MvPolynomial (Fin n) ℂ) ^ a₀ j * X (κ₀ j)) :=
    Finset.sum_congr rfl fun j _ ↦ by simp [Fin.lastCases_castSucc, gluePoint_castSucc]
  rw [hsum]; ring

/-- The $\mathbb{Z}/2\mathbb{Z}$ sign action on `Fin (n + 1)` flipping `t.castSucc` and
`Fin.last n`. -/
abbrev leafQuadSignAction {n : ℕ} (t : Fin n) :
    Multiplicative (ZMod 2) →* (Fin (n + 1) → ℂˣ) :=
  a1SignAction t.castSucc (Fin.last n)

/-- The two-chart $A_1$ crepant toric fan resolving `ℂ^(n+1) // leafQuadSignAction t`. -/
abbrev leafQuadFan {n : ℕ} (t : Fin n) : CrepantToricFan (leafQuadSignAction t) :=
  a1CrepantToricFan (Fin.castSucc_ne_last t)

/-- Any potential `rename Fin.castSucc f₀ + X (Fin.last n) ^ 2` where every monomial of `f₀` has
even `t`-exponent is invariant under `leafQuadSignAction t`. -/
theorem rescale_leafQuadSignAction_rename_add_sq {n : ℕ} (t : Fin n)
    {f₀ : MvPolynomial (Fin n) ℂ} (heven : ∀ d ∈ f₀.support, Even (d t))
    (g : Multiplicative (ZMod 2)) :
    rescale (fun i ↦ (leafQuadSignAction t g i : ℂ))
        (rename Fin.castSucc f₀ + X (Fin.last n) ^ 2) =
      rename Fin.castSucc f₀ + X (Fin.last n) ^ 2 := by
  revert g
  rw [forall_rescale_a1SignAction_eq_iff, map_add, map_pow, rescale_X]
  have hlast : (if Fin.last n = t.castSucc ∨ Fin.last n = Fin.last n then (-1 : ℂ) else 1) = -1 :=
    by simp
  rw [hlast, mul_pow, ← map_pow, show (-1 : ℂ) ^ 2 = 1 by norm_num, map_one, one_mul]
  congr 1
  have hcomp : rescale (fun i : Fin (n + 1) ↦
        if i = t.castSucc ∨ i = Fin.last n then (-1 : ℂ) else 1) (rename Fin.castSucc f₀) =
      rename Fin.castSucc (rescale (Function.update (1 : Fin n → ℂ) t (-1)) f₀) := by
    rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
    refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun j ↦ ?_) f₀
    simp only [AlgHom.comp_apply, rename_X, rescale_X, map_mul, rename_C]
    by_cases hjt : j = t
    · subst hjt; simp [Function.update_self]
    · simp [hjt, Fin.castSucc_ne_last j]
  rw [hcomp, (forall_even_support_iff_rescale_neg_one t f₀).mp heven]

/-- `preGluedPoly κ₀ a₀ t fAdd₀` is invariant under `leafQuadSignAction t`. -/
theorem rescale_leafQuadSignAction_preGluedPoly {n : ℕ} {κ₀ : Fin n → Fin n} {t : Fin n}
    (ht : t ∈ leaves κ₀) (a₀ : Fin n → ℕ) {fAdd₀ : MvPolynomial (Fin n) ℂ}
    (hAdd_even : ∀ d ∈ fAdd₀.support, Even (d t)) (g : Multiplicative (ZMod 2)) :
    rescale (fun i ↦ (leafQuadSignAction t g i : ℂ)) (preGluedPoly κ₀ a₀ t fAdd₀) =
      preGluedPoly κ₀ a₀ t fAdd₀ := by
  rw [preGluedPoly_eq_rename_add_sq]
  refine rescale_leafQuadSignAction_rename_add_sq t (fun d hd ↦ ?_) g
  rcases Finset.mem_union.mp (support_add hd) with h1 | h2
  · exact even_leaf_support_unitChoicePoly ht a₀ h1
  · exact hAdd_even d h2

/-- Additivity of `CrepantToricFan.chartPullback` over finite sums. -/
theorem chartPullback_sum_general {n : ℕ} {G : Type*} [Group G] {χ : G →* (Fin n → ℂˣ)}
    (F : CrepantToricFan χ) (α : Fin F.numCharts) {ι : Type*} (s : Finset ι)
    (g : ι → MvPolynomial (Fin n) ℂ) :
    F.chartPullback α (∑ x ∈ s, g x) = ∑ x ∈ s, F.chartPullback α (g x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, F.chartPullback_add, ih, Finset.sum_insert ha]

private lemma inv_X_other_leafQuad {n : ℕ} (t j : Fin n) (hjt : j ≠ t)
    (g : Multiplicative (ZMod 2)) :
    rescale (fun i ↦ (leafQuadSignAction t g i : ℂ)) (X j.castSucc) = X j.castSucc := by
  revert g; rw [forall_rescale_a1SignAction_eq_iff, rescale_X]; simp [hjt, Fin.castSucc_ne_last j]

private lemma inv_X_pow_even_leafQuad {n : ℕ} (t : Fin n) (k : ℕ)
    (g : Multiplicative (ZMod 2)) :
    rescale (fun i ↦ (leafQuadSignAction t g i : ℂ)) (X t.castSucc ^ (2 * k)) =
      X t.castSucc ^ (2 * k) := by
  revert g; rw [forall_rescale_a1SignAction_eq_iff, map_pow, rescale_X]
  simp only [true_or, ↓reduceIte, mul_pow, pow_mul, ← map_pow,
    show (-1 : ℂ) ^ 2 = 1 by norm_num, map_one, one_mul]

private lemma inv_prod_other_leafQuad {n : ℕ} (t : Fin n) (s : Finset (Fin n)) (ht : t ∉ s)
    (d : Fin n →₀ ℕ) (g : Multiplicative (ZMod 2)) :
    rescale (fun i ↦ (leafQuadSignAction t g i : ℂ))
        (∏ j ∈ s, (X j.castSucc : MvPolynomial (Fin (n + 1)) ℂ) ^ d j) =
      ∏ j ∈ s, (X j.castSucc : MvPolynomial (Fin (n + 1)) ℂ) ^ d j := by
  rw [map_prod]
  exact Finset.prod_congr rfl fun j hj ↦ by
    rw [map_pow, inv_X_other_leafQuad t j (fun h ↦ ht (h ▸ hj)) g]

private lemma chartPullback_prod_other_leafQuad {n : ℕ} (t : Fin n)
    (α : Fin (leafQuadFan t).numCharts)
    (hX : ∀ j : Fin n, j ≠ t → (leafQuadFan t).chartPullback α (X j.castSucc) = X j.castSucc)
    (s : Finset (Fin n)) (ht : t ∉ s) (d : Fin n →₀ ℕ) :
    (leafQuadFan t).chartPullback α
        (∏ j ∈ s, (X j.castSucc : MvPolynomial (Fin (n + 1)) ℂ) ^ d j) =
      ∏ j ∈ s, (X j.castSucc : MvPolynomial (Fin (n + 1)) ℂ) ^ d j := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, ← C_1, CrepantToricFan.chartPullback_C, C_1]
  | insert a s ha ih =>
    have hat : a ≠ t := fun h ↦ ht (h ▸ Finset.mem_insert_self a s)
    have hts : t ∉ s := fun h ↦ ht (Finset.mem_insert_of_mem h)
    rw [Finset.prod_insert ha,
      (leafQuadFan t).chartPullback_mul_of_invariant α
        (fun g ↦ by rw [map_pow, inv_X_other_leafQuad t a hat g])
        (inv_prod_other_leafQuad t s hts d),
      (leafQuadFan t).chartPullback_pow_of_invariant α (inv_X_other_leafQuad t a hat) (d a),
      hX a hat, ih hts]

private lemma chartPullback_rename_of_even {n : ℕ} (t : Fin n)
    (α : Fin (leafQuadFan t).numCharts) (P : MvPolynomial (Fin (n + 1)) ℂ)
    (hXt : ∀ k : ℕ, (leafQuadFan t).chartPullback α (X t.castSucc ^ (2 * k)) = P ^ k)
    (hXo : ∀ j : Fin n, j ≠ t → (leafQuadFan t).chartPullback α (X j.castSucc) = X j.castSucc)
    {f₀ : MvPolynomial (Fin n) ℂ} (heven : ∀ d ∈ f₀.support, Even (d t)) :
    (leafQuadFan t).chartPullback α (rename Fin.castSucc f₀) =
      aeval (fun j : Fin n ↦ if j = t then P else X j.castSucc) (halveCoord t f₀) := by
  conv_lhs => rw [f₀.as_sum, map_sum, chartPullback_sum_general]
  rw [halveCoord_def, map_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  obtain ⟨k, hk⟩ := heven d hd
  have hdt : d t = 2 * k := by omega
  have hdt2 : d t / 2 = k := by omega
  have hmon_lhs :
      rename Fin.castSucc (monomial d (f₀.coeff d)) =
        f₀.coeff d • ((X t.castSucc : MvPolynomial (Fin (n + 1)) ℂ) ^ (2 * k) *
          ∏ j ∈ Finset.univ.erase t, (X j.castSucc : MvPolynomial (Fin (n + 1)) ℂ) ^ d j) := by
    rw [monomial_eq, map_mul, rename_C, ← smul_eq_C_mul, Finsupp.prod_of_support_subset d
      (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _), map_prod,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t), map_pow, rename_X, hdt]
    congr 2; exact Finset.prod_congr rfl fun j _ ↦ by rw [map_pow, rename_X]
  rw [hmon_lhs, (leafQuadFan t).chartPullback_smul,
    (leafQuadFan t).chartPullback_mul_of_invariant α (inv_X_pow_even_leafQuad t k)
      (inv_prod_other_leafQuad t (Finset.univ.erase t) (Finset.notMem_erase t _) d),
    hXt k, chartPullback_prod_other_leafQuad t α hXo (Finset.univ.erase t)
      (Finset.notMem_erase t _) d,
    aeval_monomial, algebraMap_eq, ← smul_eq_C_mul,
    Finsupp.prod_of_support_subset (d.update t (d t / 2)) (Finset.subset_univ _) _
      (fun _ _ ↦ pow_zero _),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t)]
  congr 1; simp only [↓reduceIte, Finsupp.update_apply, hdt2]; congr 1
  exact Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]

/-- Closed-form chart `0` pullback for `rename Fin.castSucc f₀ + X (Fin.last n) ^ 2`. -/
theorem chartPullback_zero_rename_add_sq {n : ℕ} (t : Fin n) {f₀ : MvPolynomial (Fin n) ℂ}
    (heven : ∀ d ∈ f₀.support, Even (d t)) :
    (leafQuadFan t).chartPullback 0 (rename Fin.castSucc f₀ + X (Fin.last n) ^ 2) =
      rename Fin.castSucc (halveCoord t f₀) + X (Fin.last n) ^ 2 * X t.castSucc := by
  have hne : t.castSucc ≠ Fin.last n := Fin.castSucc_ne_last t
  rw [CrepantToricFan.chartPullback_add,
    chartPullback_rename_of_even t 0 (X t.castSucc)
      (fun k ↦ a1CrepantToricFan_chartPullback_zero_X_pow_two_mul_left hne k)
      (fun j hjt ↦ a1CrepantToricFan_chartPullback_zero_X_other hne
        (fun h ↦ hjt (Fin.castSucc_inj.mp h)) (Fin.castSucc_ne_last j)) heven,
    a1CrepantToricFan_chartPullback_zero_X_sq_right hne, mul_comm (X t.castSucc)]
  congr 1
  have hfun : (fun j : Fin n ↦ if j = t then (X t.castSucc : MvPolynomial (Fin (n + 1)) ℂ)
      else X j.castSucc) = X ∘ Fin.castSucc := funext fun j ↦ by split_ifs with h <;> simp [h]
  rw [hfun, ← rename_eq_aeval]

/-- Closed-form chart `1` pullback for `rename Fin.castSucc f₀ + X (Fin.last n) ^ 2`. -/
theorem chartPullback_one_rename_add_sq {n : ℕ} (t : Fin n) {f₀ : MvPolynomial (Fin n) ℂ}
    (heven : ∀ d ∈ f₀.support, Even (d t)) :
    (leafQuadFan t).chartPullback 1 (rename Fin.castSucc f₀ + X (Fin.last n) ^ 2) =
      aeval (fun j : Fin n ↦
          if j = t then (X t.castSucc : MvPolynomial (Fin (n + 1)) ℂ) ^ 2 * X (Fin.last n)
          else X j.castSucc) (halveCoord t f₀) + X (Fin.last n) := by
  have hne : t.castSucc ≠ Fin.last n := Fin.castSucc_ne_last t
  rw [CrepantToricFan.chartPullback_add,
    chartPullback_rename_of_even t 1 (X t.castSucc ^ 2 * X (Fin.last n))
      (fun k ↦ by
        rw [a1CrepantToricFan_chartPullback_one_X_pow_two_mul_left hne k, mul_pow, ← pow_mul])
      (fun j hjt ↦ a1CrepantToricFan_chartPullback_one_X_other hne
        (fun h ↦ hjt (Fin.castSucc_inj.mp h)) (Fin.castSucc_ne_last j)) heven]
  congr 1; exact a1CrepantToricFan_chartPullback_one_X_sq_right hne

/-- **Equation `\label{exform}`** (chart `0` pullback): pulling `preGluedPoly κ₀ a₀ t fAdd₀` back to
chart `0` of `leafQuadFan t` yields `gluedPoly κ₀ a₀ t fAdd₀` ($\hat{f}_1 = \bar{f}$). -/
theorem chartPullback_zero_preGluedPoly {n : ℕ} {κ₀ : Fin n → Fin n} {t : Fin n}
    (ht : t ∈ leaves κ₀) (a₀ : Fin n → ℕ) {fAdd₀ : MvPolynomial (Fin n) ℂ}
    (hAdd_even : ∀ d ∈ fAdd₀.support, Even (d t)) :
    (leafQuadFan t).chartPullback 0 (preGluedPoly κ₀ a₀ t fAdd₀) =
      gluedPoly κ₀ a₀ t fAdd₀ := by
  rw [preGluedPoly_eq_rename_add_sq, gluedPoly_eq_rename_add_mul,
    chartPullback_zero_rename_add_sq t (fun d hd ↦ by
      rcases Finset.mem_union.mp (support_add hd) with h1 | h2
      · exact even_leaf_support_unitChoicePoly ht a₀ h1
      · exact hAdd_even d h2),
    halveCoord_add, halveCoord_unitChoicePoly_leaf ht a₀]

/-- Explicit chart `1` pullback $\hat{f}_2$ of `preGluedPoly κ₀ a₀ t fAdd₀`. -/
theorem chartPullback_one_preGluedPoly {n : ℕ} {κ₀ : Fin n → Fin n} {t : Fin n}
    (ht : t ∈ leaves κ₀) (a₀ : Fin n → ℕ) {fAdd₀ : MvPolynomial (Fin n) ℂ}
    (hAdd_even : ∀ d ∈ fAdd₀.support, Even (d t)) :
    (leafQuadFan t).chartPullback 1 (preGluedPoly κ₀ a₀ t fAdd₀) =
      aeval (fun j : Fin n ↦
          if j = t then (X t.castSucc : MvPolynomial (Fin (n + 1)) ℂ) ^ 2 * X (Fin.last n)
          else X j.castSucc) (unitChoicePoly ℂ κ₀ a₀ + halveCoord t fAdd₀) + X (Fin.last n) := by
  rw [preGluedPoly_eq_rename_add_sq,
    chartPullback_one_rename_add_sq t (fun d hd ↦ by
      rcases Finset.mem_union.mp (support_add hd) with h1 | h2
      · exact even_leaf_support_unitChoicePoly ht a₀ h1
      · exact hAdd_even d h2),
    halveCoord_add, halveCoord_unitChoicePoly_leaf ht a₀]

end GluingSetup

/-! ### 4. Section 7: Reduced Weights, Quasihomogeneity, and Graph Correspondence -/

section WeightsAndGraph

/-- Doubling the exponent at leaf `t` preserves `ValidChoiceExponents`. -/
theorem validChoiceExponents_leafDouble {n : ℕ} {κ₀ : Fin n → Fin n} {a₀ : Fin n → ℕ}
    (ha₀ : ValidChoiceExponents κ₀ a₀) (t : Fin n) :
    ValidChoiceExponents κ₀ (Function.update a₀ t (2 * a₀ t)) :=
  validChoiceExponents_iff.mpr fun j ↦ by
    by_cases hjt : j = t
    · subst hjt; have := ha₀.one_le j; simp; omega
    · rw [Function.update_of_ne hjt]; exact validChoiceExponents_iff.mp ha₀ j

private lemma validChoiceExponents_gluePoint {n : ℕ} {κ₀ : Fin n → Fin n} {a₀ : Fin n → ℕ}
    (ha₀ : ValidChoiceExponents κ₀ a₀) (t : Fin n) :
    ValidChoiceExponents (gluePoint κ₀ t) (Fin.lastCases 2 a₀) :=
  validChoiceExponents_iff.mpr fun x ↦
    Fin.lastCases (by simp) (fun j ↦ by
      simp only [gluePoint_castSucc, Fin.lastCases_castSucc]
      exact ⟨ha₀.one_le j, fun h ↦ ha₀.two_le_of_ne fun heq ↦ h (congrArg Fin.castSucc heq)⟩) x

/-- Doubling `a₀ t` yields rational weight `q t < 1 / 2`, so `1 / 2 - q t > 0`. -/
theorem rationalWeight_leaf_lt_half {n : ℕ} {κ₀ : Fin n → Fin n} (t : Fin n) {a₀ : Fin n → ℕ}
    (ha₀ : ValidChoiceExponents κ₀ a₀) :
    Matrix.rationalWeight (choiceExponentMatrix κ₀ (Function.update a₀ t (2 * a₀ t))) t < 1 / 2 :=
  rationalWeight_choiceExponentMatrix_lt_half κ₀ (validChoiceExponents_leafDouble ha₀ t)
    (by have := ha₀.one_le t; simp; omega)

/-- Reduced weights of `preGluedPoly`: appends weight `1 / 2` to `Fin.last n`. -/
theorem preGlued_reducedWeights {n : ℕ} {κ₀ : Fin n → Fin n} (t : Fin n) {a₀ : Fin n → ℕ}
    (ha₀ : ValidChoiceExponents κ₀ a₀) :
    let q := Matrix.rationalWeight (choiceExponentMatrix κ₀ (Function.update a₀ t (2 * a₀ t)))
    Matrix.rationalWeight
        (choiceExponentMatrix (isolatedQuadGraph κ₀) (preGluedExponents a₀ t)) =
      Fin.lastCases (1 / 2) q :=
  rationalWeight_choiceExponentMatrix_addIsolatedQuadratic (validChoiceExponents_leafDouble ha₀ t)

/-- **Proposition L907** (rational weight formula): the glued choice exponent matrix has reduced
weights `(2 q_t, (q_s)_{s ≠ t}, 1/2 - q_t)`, all strictly positive. -/
theorem glued_reducedWeights {n : ℕ} {κ₀ : Fin n → Fin n} {t : Fin n}
    (ht : t ∈ leaves κ₀) {a₀ : Fin n → ℕ} (ha₀ : ValidChoiceExponents κ₀ a₀) :
    let q := Matrix.rationalWeight (choiceExponentMatrix κ₀ (Function.update a₀ t (2 * a₀ t)))
    Matrix.rationalWeight (choiceExponentMatrix (gluePoint κ₀ t) (Fin.lastCases 2 a₀)) =
      Fin.lastCases (1 / 2 - q t) (Function.update q t (2 * q t)) ∧
    ∀ i : Fin (n + 1),
      0 < Matrix.rationalWeight (choiceExponentMatrix (gluePoint κ₀ t) (Fin.lastCases 2 a₀)) i :=
  ⟨rationalWeight_choiceExponentMatrix_gluePoint ht ha₀,
    rationalWeight_choiceExponentMatrix_pos (gluePoint κ₀ t) (validChoiceExponents_gluePoint ha₀ t)⟩

/-- **Proposition L907** (quasihomogeneity of $\hat{f}_1 = \bar{f}$): `gluedPoly κ₀ a₀ t fAdd₀` is
weighted homogeneous with respect to the positive cleared integer weights of
`choiceExponentMatrix (gluePoint κ₀ t) (Fin.lastCases 2 a₀)`. -/
theorem isWeightedHomogeneous_gluedPoly {n : ℕ} {κ₀ : Fin n → Fin n} {t : Fin n}
    (ht : t ∈ leaves κ₀) {a₀ : Fin n → ℕ} (ha₀ : ValidChoiceExponents κ₀ a₀)
    {fAdd₀ : MvPolynomial (Fin n) ℂ} (hAdd_even : ∀ d ∈ fAdd₀.support, Even (d t))
    (hAdd_wt :
      let q := Matrix.rationalWeight (choiceExponentMatrix κ₀ (Function.update a₀ t (2 * a₀ t)))
      ∀ d ∈ fAdd₀.support, ∑ j : Fin n, (d j : ℚ) * q j = 1) :
    let A := choiceExponentMatrix (gluePoint κ₀ t) (Fin.lastCases 2 a₀)
    (gluedPoly κ₀ a₀ t fAdd₀).IsWeightedHomogeneous (Matrix.clearedWeight A)
      (Matrix.clearedWeightDegree A) := by
  intro A
  have haG := validChoiceExponents_gluePoint ha₀ t
  let q := Matrix.rationalWeight (choiceExponentMatrix κ₀ (Function.update a₀ t (2 * a₀ t)))
  have hqG := rationalWeight_choiceExponentMatrix_gluePoint ht ha₀
  rw [gluedPoly_def]
  refine (isWeightedHomogeneous_unitChoicePoly ℂ (gluePoint κ₀ t) haG).add fun e he ↦ ?_
  have hmem : e ∈ (rename Fin.castSucc (halveCoord t fAdd₀)).support := mem_support_iff.mpr he
  rw [support_rename_of_injective (Fin.castSucc_injective n), Finset.mem_image] at hmem
  obtain ⟨e₀, he₀, rfl⟩ := hmem
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp (support_halveCoord_subset t fAdd₀ he₀)
  obtain ⟨k, hk⟩ := hAdd_even d hd
  have hdt : d t = 2 * k := by omega
  have hdt2 : d t / 2 = k := by omega
  have hrat : ∑ i : Fin (n + 1),
      ((Finsupp.mapDomain Fin.castSucc (d.update t (d t / 2)) i : ℕ) : ℚ) *
        Matrix.rationalWeight A i = 1 := by
    rw [Fin.sum_univ_castSucc]
    have hlast : Finsupp.mapDomain Fin.castSucc (d.update t (d t / 2)) (Fin.last n) = 0 := by
      rw [Finsupp.mapDomain_of_notMem_range]; rintro ⟨j, hj⟩; exact Fin.castSucc_ne_last j hj
    rw [hlast, Nat.cast_zero, zero_mul, add_zero]
    calc ∑ j : Fin n,
          ((Finsupp.mapDomain Fin.castSucc (d.update t (d t / 2)) j.castSucc : ℕ) : ℚ) *
            Matrix.rationalWeight A j.castSucc
        = ∑ j : Fin n, ((d.update t (d t / 2) j : ℕ) : ℚ) * Function.update q t (2 * q t) j :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective n),
              congrFun hqG j.castSucc, Fin.lastCases_castSucc]
      _ = ∑ j : Fin n, (d j : ℚ) * q j := Finset.sum_congr rfl fun j _ ↦ by
          rw [Finsupp.update_apply]
          by_cases hjt : j = t
          · subst hjt; rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), Function.update_self,
              hdt2, hdt]; push_cast; ring
          · simp [hjt]
      _ = 1 := hAdd_wt d hd
  have hwtQ : (Finsupp.weight (Matrix.clearedWeight A)
      (Finsupp.mapDomain Fin.castSucc (d.update t (d t / 2))) : ℚ) =
      (Matrix.clearedWeightDegree A : ℚ) := by
    rw [Finsupp.weight_apply, Finsupp.sum]
    have hsum_univ :
        ∑ i ∈ (Finsupp.mapDomain Fin.castSucc (d.update t (d t / 2))).support,
          Finsupp.mapDomain Fin.castSucc (d.update t (d t / 2)) i • Matrix.clearedWeight A i =
        ∑ i : Fin (n + 1),
          Finsupp.mapDomain Fin.castSucc (d.update t (d t / 2)) i * Matrix.clearedWeight A i :=
      Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
        simp [Finsupp.notMem_support_iff.mp hi]
    rw [hsum_univ, Nat.cast_sum]
    calc ∑ i : Fin (n + 1),
          ((Finsupp.mapDomain Fin.castSucc (d.update t (d t / 2)) i *
            Matrix.clearedWeight A i : ℕ) : ℚ)
        = (Matrix.clearedWeightDegree A : ℚ) *
            ∑ i : Fin (n + 1),
              ((Finsupp.mapDomain Fin.castSucc (d.update t (d t / 2)) i : ℕ) : ℚ) *
                Matrix.rationalWeight A i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Nat.cast_mul,
            Matrix.clearedWeight_cast_eq (rationalWeight_choiceExponentMatrix_pos _ haG i).le]; ring
      _ = (Matrix.clearedWeightDegree A : ℚ) := by rw [hrat, mul_one]
  exact_mod_cast hwtQ

/-- **Corollary L918**: the choice graph corresponding to $\hat{f}_1 = \bar{f}$ is the glued graph
`gluePoint κ₀ t` ($\circ_{\Gamma_\kappa}(N+1, t)$), which remains a loop-with-branches graph. -/
theorem gluedPoly_graph_correspondence {n : ℕ} {κ₀ : Fin n → Fin n} {t : Fin n}
    (ht : t ∈ leaves κ₀) (hloop : IsLoopWithBranches κ₀) (a₀ : Fin n → ℕ)
    {fAdd₀ : MvPolynomial (Fin n) ℂ} (hAdd_even : ∀ d ∈ fAdd₀.support, Even (d t)) :
    (leafQuadFan t).chartPullback 0 (preGluedPoly κ₀ a₀ t fAdd₀) =
      unitChoicePoly ℂ (gluePoint κ₀ t) (Fin.lastCases 2 a₀) +
        rename Fin.castSucc (halveCoord t fAdd₀) ∧
    IsLoopWithBranches (gluePoint κ₀ t) :=
  ⟨(chartPullback_zero_preGluedPoly ht a₀ hAdd_even).trans (gluedPoly_def κ₀ a₀ t fAdd₀),
    isLoopWithBranches_gluePoint hloop t⟩

end WeightsAndGraph

/-! ### 5. Section 7: Critical-Point Analysis (Proposition L924) and Theorem `\label{main}` -/

section CriticalLocusAndMainTheorem

private lemma eval_pderiv_rename_add_sq {n : ℕ} (t : Fin n) {f₀ : MvPolynomial (Fin n) ℂ}
    (heven : ∀ d ∈ f₀.support, Even (d t)) (x : Fin (n + 1) → ℂ) :
    let f : MvPolynomial (Fin (n + 1)) ℂ := rename Fin.castSucc f₀ + X (Fin.last n) ^ 2
    let fBar₀ := halveCoord t f₀
    let u : Fin n → ℂ := fun j ↦ if j = t then x t.castSucc ^ 2 else x j.castSucc
    eval x (pderiv (Fin.last n) f) = 2 * x (Fin.last n) ∧
    eval x (pderiv t.castSucc f) = eval u (pderiv t fBar₀) * (2 * x t.castSucc) ∧
    ∀ j : Fin n, j ≠ t → eval x (pderiv j.castSucc f) = eval u (pderiv j fBar₀) := by
  intro f fBar₀ u
  let φ₀ : Fin n → MvPolynomial (Fin (n + 1)) ℂ :=
    fun j ↦ if j = t then (X t.castSucc : MvPolynomial (Fin (n + 1)) ℂ) ^ 2 else X j.castSucc
  have hf_eq : f = aeval φ₀ fBar₀ + X (Fin.last n) ^ 2 := by
    change rename Fin.castSucc f₀ + X (Fin.last n) ^ 2 = _
    congr 1; rw [← aeval_sq_halveCoord heven, comp_aeval_apply]
    refine congrArg (fun g ↦ aeval g fBar₀) (funext fun j ↦ ?_)
    dsimp only [φ₀]; split_ifs <;> simp
  have hev_φ₀ : (fun j : Fin n ↦ eval x (φ₀ j)) = u :=
    funext fun j ↦ by dsimp only [φ₀, u]; split_ifs <;> simp
  have hpd_φ₀ : ∀ k : Fin (n + 1),
      pderiv k f =
        (∑ j : Fin n, aeval φ₀ (pderiv j fBar₀) * pderiv k (φ₀ j)) +
          pderiv k ((X (Fin.last n) : MvPolynomial (Fin (n + 1)) ℂ) ^ 2) := fun k ↦ by
    rw [hf_eq, map_add, pderiv_aeval]
  refine ⟨?_, ?_, ?_⟩
  · rw [hpd_φ₀ (Fin.last n)]
    have hsum0 : (∑ j : Fin n, aeval φ₀ (pderiv j fBar₀) * pderiv (Fin.last n) (φ₀ j)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        dsimp only [φ₀]; split_ifs
        · rw [Derivation.leibniz_pow, pderiv_X_of_ne (Fin.castSucc_ne_last t)]; simp
        · rw [pderiv_X_of_ne (Fin.castSucc_ne_last j)]; simp
    rw [hsum0, zero_add, Derivation.leibniz_pow, pderiv_X_self]; simp [nsmul_eq_mul]
  · rw [hpd_φ₀ t.castSucc, Derivation.leibniz_pow,
      pderiv_X_of_ne (Fin.castSucc_ne_last t).symm, smul_zero, smul_zero, add_zero,
      Finset.sum_eq_single t]
    · rw [map_mul, eval_aeval_eq, hev_φ₀]; congr 1
      dsimp only [φ₀]; rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
        Derivation.leibniz_pow, pderiv_X_self]
      simp [nsmul_eq_mul, smul_eq_mul]
    · intro j _ hjt; dsimp only [φ₀]
      rw [ite_eq_right_iff.mpr (fun h ↦ (hjt h).elim),
        pderiv_X_of_ne (fun h ↦ hjt (Fin.castSucc_inj.mp h))]; simp
    · intro h; exact absurd (Finset.mem_univ t) h
  · intro j hjt
    rw [hpd_φ₀ j.castSucc, Derivation.leibniz_pow,
      pderiv_X_of_ne (Fin.castSucc_ne_last j).symm, smul_zero, smul_zero, add_zero,
      Finset.sum_eq_single j]
    · dsimp only [φ₀]; rw [ite_eq_right_iff.mpr (fun h ↦ (hjt h).elim), pderiv_X_self,
        mul_one, eval_aeval_eq, hev_φ₀]
    · intro i _ hij; dsimp only [φ₀]; split_ifs with hit
      · subst hit; rw [Derivation.leibniz_pow,
          pderiv_X_of_ne (fun h ↦ hjt (Fin.castSucc_inj.mp h).symm)]; simp
      · rw [pderiv_X_of_ne (fun h ↦ hij (Fin.castSucc_inj.mp h))]; simp
    · intro h; exact absurd (Finset.mem_univ j) h

private lemma eval_pderiv_chartPullback_one {n : ℕ} (t : Fin n) {f₀ : MvPolynomial (Fin n) ℂ}
    (heven : ∀ d ∈ f₀.support, Even (d t)) (x : Fin (n + 1) → ℂ) :
    let f₂ := (leafQuadFan t).chartPullback 1 (rename Fin.castSucc f₀ + X (Fin.last n) ^ 2)
    let fBar₀ := halveCoord t f₀
    let u : Fin n → ℂ :=
      fun j ↦ if j = t then x t.castSucc ^ 2 * x (Fin.last n) else x j.castSucc
    eval x (pderiv t.castSucc f₂) =
      eval u (pderiv t fBar₀) * (2 * x t.castSucc * x (Fin.last n)) ∧
    eval x (pderiv (Fin.last n) f₂) =
      eval u (pderiv t fBar₀) * x t.castSucc ^ 2 + 1 ∧
    ∀ j : Fin n, j ≠ t → eval x (pderiv j.castSucc f₂) = eval u (pderiv j fBar₀) := by
  intro f₂ fBar₀ u
  let φ₂ : Fin n → MvPolynomial (Fin (n + 1)) ℂ :=
    fun j ↦ if j = t then (X t.castSucc : MvPolynomial (Fin (n + 1)) ℂ) ^ 2 * X (Fin.last n)
      else X j.castSucc
  have hf₂_eq : f₂ = aeval φ₂ fBar₀ + X (Fin.last n) := chartPullback_one_rename_add_sq t heven
  have hev_φ₂ : (fun j : Fin n ↦ eval x (φ₂ j)) = u :=
    funext fun j ↦ by dsimp only [φ₂, u]; split_ifs <;> simp
  have hpd_φ₂ : ∀ k : Fin (n + 1),
      pderiv k f₂ =
        (∑ j : Fin n, aeval φ₂ (pderiv j fBar₀) * pderiv k (φ₂ j)) +
          pderiv k (X (Fin.last n) : MvPolynomial (Fin (n + 1)) ℂ) := fun k ↦ by
    rw [hf₂_eq, map_add, pderiv_aeval]
  refine ⟨?_, ?_, ?_⟩
  · rw [hpd_φ₂ t.castSucc, pderiv_X_of_ne (Fin.castSucc_ne_last t).symm, add_zero,
      Finset.sum_eq_single t]
    · rw [map_mul, eval_aeval_eq, hev_φ₂]; congr 1
      dsimp only [φ₂]; rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
        Derivation.leibniz, Derivation.leibniz_pow, pderiv_X_self,
        pderiv_X_of_ne (Fin.castSucc_ne_last t).symm]
      simp [nsmul_eq_mul, smul_eq_mul]; ring
    · intro j _ hjt; dsimp only [φ₂]
      rw [ite_eq_right_iff.mpr (fun h ↦ (hjt h).elim),
        pderiv_X_of_ne (fun h ↦ hjt (Fin.castSucc_inj.mp h))]; simp
    · intro h; exact absurd (Finset.mem_univ t) h
  · rw [hpd_φ₂ (Fin.last n), pderiv_X_self, Finset.sum_eq_single t]
    · dsimp only [φ₂]; rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
        Derivation.leibniz, Derivation.leibniz_pow, pderiv_X_self,
        pderiv_X_of_ne (Fin.castSucc_ne_last t), map_add, map_mul, eval_aeval_eq, hev_φ₂]
      simp
    · intro j _ hjt; dsimp only [φ₂]
      rw [ite_eq_right_iff.mpr (fun h ↦ (hjt h).elim),
        pderiv_X_of_ne (Fin.castSucc_ne_last j)]; simp
    · intro h; exact absurd (Finset.mem_univ t) h
  · intro j hjt
    rw [hpd_φ₂ j.castSucc, pderiv_X_of_ne (Fin.castSucc_ne_last j).symm, add_zero,
      Finset.sum_eq_single j]
    · dsimp only [φ₂]; rw [ite_eq_right_iff.mpr (fun h ↦ (hjt h).elim),
        pderiv_X_self, mul_one, eval_aeval_eq, hev_φ₂]
    · intro i _ hij; dsimp only [φ₂]; split_ifs with hit
      · subst hit; rw [Derivation.leibniz, Derivation.leibniz_pow,
          pderiv_X_of_ne (fun h ↦ hjt (Fin.castSucc_inj.mp h).symm),
          pderiv_X_of_ne (Fin.castSucc_ne_last j).symm]; simp
      · rw [pderiv_X_of_ne (fun h ↦ hij (Fin.castSucc_inj.mp h))]; simp
    · intro h; exact absurd (Finset.mem_univ j) h

private lemma eval_pderiv_chartPullback_zero {n : ℕ} (t : Fin n) {f₀ : MvPolynomial (Fin n) ℂ}
    (heven : ∀ d ∈ f₀.support, Even (d t)) (x : Fin (n + 1) → ℂ) :
    let f₁ := (leafQuadFan t).chartPullback 0 (rename Fin.castSucc f₀ + X (Fin.last n) ^ 2)
    let fBar₀ := halveCoord t f₀
    eval x (pderiv (Fin.last n) f₁) = 2 * x (Fin.last n) * x t.castSucc ∧
    eval x (pderiv t.castSucc f₁) =
      eval (x ∘ Fin.castSucc) (pderiv t fBar₀) + x (Fin.last n) ^ 2 ∧
    ∀ j : Fin n, j ≠ t →
      eval x (pderiv j.castSucc f₁) = eval (x ∘ Fin.castSucc) (pderiv j fBar₀) := by
  intro f₁ fBar₀
  have hf₁_eq : f₁ = rename Fin.castSucc fBar₀ + X (Fin.last n) ^ 2 * X t.castSucc :=
    chartPullback_zero_rename_add_sq t heven
  have hpderiv_ren : ∀ j : Fin n,
      pderiv j.castSucc (rename Fin.castSucc fBar₀) = rename Fin.castSucc (pderiv j fBar₀) :=
    fun j ↦ pderiv_rename (Fin.castSucc_injective n) j fBar₀
  have hpderiv_ren_last : pderiv (Fin.last n) (rename Fin.castSucc fBar₀) = 0 := by
    rw [rename_eq_aeval, pderiv_aeval]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [Function.comp_apply, pderiv_X_of_ne (Fin.castSucc_ne_last j), mul_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [hf₁_eq, map_add, hpderiv_ren_last, zero_add, Derivation.leibniz, Derivation.leibniz_pow,
      pderiv_X_self, pderiv_X_of_ne (Fin.castSucc_ne_last t)]
    simp [nsmul_eq_mul]; ring
  · rw [hf₁_eq, map_add, hpderiv_ren t, Derivation.leibniz, Derivation.leibniz_pow,
      pderiv_X_self, pderiv_X_of_ne (Fin.castSucc_ne_last t).symm]; simp [eval_rename]
  · intro j hjt
    rw [hf₁_eq, map_add, hpderiv_ren j, Derivation.leibniz, Derivation.leibniz_pow,
      pderiv_X_of_ne (Fin.castSucc_ne_last j).symm,
      pderiv_X_of_ne (fun h ↦ hjt (Fin.castSucc_inj.mp h).symm)]; simp [eval_rename]

/-- **Proposition L924 (Part A — smoothness of chart `1`)**: for any `f₀` with even `t`-exponents
and no pure quadratic term `X_t ^ 2` such that `rename Fin.castSucc f₀ + X (Fin.last n) ^ 2` is
non-degenerate at the origin, the chart `1` pullback $\hat{f}_2$ has no critical points on
$\mathbb{C}^{n+1}$. -/
theorem chartPullback_one_no_critical_points {n : ℕ} (t : Fin n) {f₀ : MvPolynomial (Fin n) ℂ}
    (heven : ∀ d ∈ f₀.support, Even (d t))
    (hno_sq : f₀.coeff (Finsupp.single t 2) = 0)
    (hnd : (rename Fin.castSucc f₀ + X (Fin.last n) ^ 2).IsNonDegenerateAtOrigin)
    (x : Fin (n + 1) → ℂ) :
    ∃ k : Fin (n + 1),
      eval x (pderiv k
        ((leafQuadFan t).chartPullback 1 (rename Fin.castSucc f₀ + X (Fin.last n) ^ 2))) ≠ 0 := by
  by_contra hall; push Not at hall
  obtain ⟨hpd_t, hpd_last, hpd_other⟩ := eval_pderiv_chartPullback_one t heven x
  have ht0 := hall t.castSucc; rw [hpd_t] at ht0
  have hlast0 := hall (Fin.last n); rw [hpd_last] at hlast0
  have hx_last : x (Fin.last n) = 0 := by
    have hcomb : 2 * x (Fin.last n) = 0 := by
      linear_combination 2 * x (Fin.last n) * hlast0 - x t.castSucc * ht0
    exact (mul_eq_zero.mp hcomb).resolve_left two_ne_zero
  let u : Fin n → ℂ := fun j ↦ if j = t then 0 else x j.castSucc
  let y : Fin (n + 1) → ℂ := Fin.lastCases 0 u
  have hu_eq : (fun j : Fin n ↦ if j = t then x t.castSucc ^ 2 * x (Fin.last n) else x j.castSucc) =
      u := funext fun j ↦ by dsimp only [u]; split_ifs <;> simp [hx_last]
  have hy_u : (fun j : Fin n ↦ if j = t then y t.castSucc ^ 2 else y j.castSucc) = u :=
    funext fun j ↦ by dsimp only [y, u]; simp only [Fin.lastCases_castSucc]; split_ifs <;> simp
  obtain ⟨hy_last, hy_t, hy_other⟩ := eval_pderiv_rename_add_sq t heven y
  have hy_crit : ∀ k : Fin (n + 1),
      eval y (pderiv k (rename Fin.castSucc f₀ + X (Fin.last n) ^ 2)) = 0 := fun k ↦
    Fin.lastCases (by rw [hy_last]; simp [y]) (fun j ↦ by
      by_cases hjt : j = t
      · subst hjt; rw [hy_t]; simp [y, u]
      · rw [hy_other j hjt, hy_u, ← hu_eq, ← hpd_other j hjt]; exact hall j.castSucc) k
  have hy0 : y = 0 := hnd.eq_zero_of_pderiv hy_crit
  have hu0 : u = 0 := funext fun j ↦ by simpa [y] using congrFun hy0 j.castSucc
  rw [hu_eq, hu0, eval_zero_pderiv_halveCoord heven, hno_sq, zero_mul, zero_add] at hlast0
  exact one_ne_zero hlast0

/-- **Proposition L924 (Part B — origin non-degeneracy of $\hat{f}_1 = \bar{f}$)**: under the same
hypotheses, the chart `0` pullback $\hat{f}_1$ is non-degenerate at the origin. -/
theorem isNonDegenerateAtOrigin_chartPullback_zero {n : ℕ} (t : Fin n)
    {f₀ : MvPolynomial (Fin n) ℂ}
    (heven : ∀ d ∈ f₀.support, Even (d t))
    (hno_sq : f₀.coeff (Finsupp.single t 2) = 0)
    (hnd : (rename Fin.castSucc f₀ + X (Fin.last n) ^ 2).IsNonDegenerateAtOrigin) :
    ((leafQuadFan t).chartPullback 0
      (rename Fin.castSucc f₀ + X (Fin.last n) ^ 2)).IsNonDegenerateAtOrigin := by
  rw [isNonDegenerateAtOrigin_iff]; intro x
  obtain ⟨hpd_last, hpd_t, hpd_other⟩ := eval_pderiv_chartPullback_zero t heven x
  constructor
  · intro hx
    have hlast0 := hx (Fin.last n); rw [hpd_last] at hlast0
    have ht0 := hx t.castSucc; rw [hpd_t] at ht0
    have hmul0 : x (Fin.last n) = 0 ∨ x t.castSucc = 0 :=
      mul_eq_zero.mp ((mul_eq_zero.mp (by rwa [mul_assoc] at hlast0)).resolve_left two_ne_zero)
    by_cases hxt : x t.castSucc = 0
    · let y : Fin (n + 1) → ℂ := Fin.lastCases 0 (x ∘ Fin.castSucc)
      have hy_u : (fun j : Fin n ↦ if j = t then y t.castSucc ^ 2 else y j.castSucc) =
          x ∘ Fin.castSucc := funext fun j ↦ by
        dsimp only [y]; simp only [Fin.lastCases_castSucc, Function.comp_apply]
        split_ifs with h
        · subst h; simp [hxt]
        · rfl
      obtain ⟨hy_last, hy_t, hy_other⟩ := eval_pderiv_rename_add_sq t heven y
      have hy_crit : ∀ k : Fin (n + 1),
          eval y (pderiv k (rename Fin.castSucc f₀ + X (Fin.last n) ^ 2)) = 0 := fun k ↦
        Fin.lastCases (by rw [hy_last]; simp [y]) (fun j ↦ by
          by_cases hjt : j = t
          · subst hjt; rw [hy_t]; simp [y, hxt]
          · rw [hy_other j hjt, hy_u, ← hpd_other j hjt]; exact hx j.castSucc) k
      have hy0 : y = 0 := hnd.eq_zero_of_pderiv hy_crit
      have hxc0 : x ∘ Fin.castSucc = 0 := funext fun j ↦ by simpa [y] using congrFun hy0 j.castSucc
      rw [hxc0, eval_zero_pderiv_halveCoord heven, hno_sq, zero_add] at ht0
      have hxlast0 : x (Fin.last n) = 0 := eq_zero_of_pow_eq_zero ht0
      funext k; exact Fin.lastCases hxlast0 (fun j ↦ congrFun hxc0 j) k
    · have hxlast0 : x (Fin.last n) = 0 := hmul0.resolve_right hxt
      obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (x t.castSucc) (n := 2) (by decide)
      have hw_ne : w ≠ 0 := fun h0 ↦ hxt (by rw [← hw, h0]; norm_num)
      let y : Fin (n + 1) → ℂ := Fin.lastCases 0 (Function.update (x ∘ Fin.castSucc) t w)
      have hy_u : (fun j : Fin n ↦ if j = t then y t.castSucc ^ 2 else y j.castSucc) =
          x ∘ Fin.castSucc := funext fun j ↦ by
        dsimp only [y]; simp only [Fin.lastCases_castSucc, Function.comp_apply]
        split_ifs with h
        · subst h; simp [Function.update_self, hw]
        · simp [Function.update_of_ne h]
      obtain ⟨hy_last, hy_t, hy_other⟩ := eval_pderiv_rename_add_sq t heven y
      have hy_crit : ∀ k : Fin (n + 1),
          eval y (pderiv k (rename Fin.castSucc f₀ + X (Fin.last n) ^ 2)) = 0 := fun k ↦
        Fin.lastCases (by rw [hy_last]; simp [y]) (fun j ↦ by
          by_cases hjt : j = t
          · subst hjt; rw [hy_t, hy_u]
            have h0 : eval (x ∘ Fin.castSucc) (pderiv j (halveCoord j f₀)) = 0 := by
              simpa [hxlast0] using ht0
            rw [h0, zero_mul]
          · rw [hy_other j hjt, hy_u, ← hpd_other j hjt]; exact hx j.castSucc) k
      have hy0 : y = 0 := hnd.eq_zero_of_pderiv hy_crit
      exact absurd (by simpa [y, Function.update_self] using congrFun hy0 t.castSucc) hw_ne
  · rintro rfl k
    refine Fin.lastCases (by rw [hpd_last]; simp) (fun j ↦ ?_) k
    by_cases hjt : j = t
    · subst hjt
      rw [hpd_t, show ((0 : Fin (n + 1) → ℂ) ∘ Fin.castSucc) = 0 from rfl,
        eval_zero_pderiv_halveCoord heven, hno_sq]; simp
    · rw [hpd_other j hjt, show ((0 : Fin (n + 1) → ℂ) ∘ Fin.castSucc) = 0 from rfl]
      obtain ⟨_, _, hy_other⟩ := eval_pderiv_rename_add_sq t heven 0
      have h0 := hnd.eval_zero_pderiv j.castSucc; rw [hy_other j hjt] at h0
      have h0u : (fun i : Fin n ↦ if i = t then (0 : ℂ) ^ 2 else 0) = 0 :=
        funext fun i ↦ by split_ifs <;> simp
      simpa [h0u] using h0

/-- Automatic vanishing of `f₀.coeff (Finsupp.single t 2)` when `f₀` has weighted sum `1` under
`q` with `q t < 1 / 2`. -/
theorem coeff_single_two_eq_zero_of_weighted_sum_eq_one {n : ℕ} {t : Fin n}
    {f₀ : MvPolynomial (Fin n) ℂ} {q : Fin n → ℚ}
    (hwt : ∀ d ∈ f₀.support, ∑ j : Fin n, (d j : ℚ) * q j = 1) (hqt : q t < 1 / 2) :
    f₀.coeff (Finsupp.single t 2) = 0 := by
  by_contra hne
  have h1 := hwt (Finsupp.single t 2) (mem_support_iff.mpr hne)
  rw [Finset.sum_eq_single t (fun j _ hjt ↦ by simp [Finsupp.single_eq_of_ne hjt])
    (fun ht ↦ absurd (Finset.mem_univ t) ht), Finsupp.single_eq_same] at h1
  push_cast at h1; linarith

/-- Automatic vanishing of `eval 0 f₀` when every monomial in `f₀.support` has weighted sum `1`. -/
theorem eval_zero_eq_zero_of_weighted_sum_eq_one {n : ℕ} {f₀ : MvPolynomial (Fin n) ℂ}
    {q : Fin n → ℚ} (hwt : ∀ d ∈ f₀.support, ∑ j : Fin n, (d j : ℚ) * q j = 1) :
    eval 0 f₀ = 0 := by
  rw [eval_zero, constantCoeff_eq]
  by_contra hne; have h1 := hwt 0 (mem_support_iff.mpr hne); simp at h1

private lemma preGlued_base_weighted_sum_eq_one {n : ℕ} {κ₀ : Fin n → Fin n} (t : Fin n)
    {a₀ : Fin n → ℕ} (ha₀ : ValidChoiceExponents κ₀ a₀) {fAdd₀ : MvPolynomial (Fin n) ℂ}
    (hAdd_wt :
      let q := Matrix.rationalWeight (choiceExponentMatrix κ₀ (Function.update a₀ t (2 * a₀ t)))
      ∀ d ∈ fAdd₀.support, ∑ j : Fin n, (d j : ℚ) * q j = 1) :
    let q := Matrix.rationalWeight (choiceExponentMatrix κ₀ (Function.update a₀ t (2 * a₀ t)))
    ∀ d ∈ (unitChoicePoly ℂ κ₀ (Function.update a₀ t (2 * a₀ t)) + fAdd₀).support,
      ∑ j : Fin n, (d j : ℚ) * q j = 1 := fun d hd ↦ by
  rcases Finset.mem_union.mp (support_add hd) with h1 | h2
  · rw [unitChoicePoly_def] at h1
    obtain ⟨i, rfl⟩ := (mem_choiceSupport_iff _ _ _).mp
      (support_choicePoly_subset κ₀ (Function.update a₀ t (2 * a₀ t)) (fun _ : Fin n ↦ (1 : ℂ)) h1)
    simpa [choiceExponentMatrix_apply] using (isNonsingularExponent_choiceExponentMatrix κ₀
      (validChoiceExponents_leafDouble ha₀ t)).sum_mul_rationalWeight i
  · exact hAdd_wt d h2

/-- **Proposition L924 for `gluedPoly`**: if `preGluedPoly κ₀ a₀ t fAdd₀` is non-degenerate at the
origin, then `gluedPoly κ₀ a₀ t fAdd₀` is non-degenerate at the origin and chart `1` has no
critical points. -/
theorem isNonDegenerateAtOrigin_gluedPoly {n : ℕ} {κ₀ : Fin n → Fin n} {t : Fin n}
    (ht : t ∈ leaves κ₀) {a₀ : Fin n → ℕ} (ha₀ : ValidChoiceExponents κ₀ a₀)
    {fAdd₀ : MvPolynomial (Fin n) ℂ} (hAdd_even : ∀ d ∈ fAdd₀.support, Even (d t))
    (hAdd_wt :
      let q := Matrix.rationalWeight (choiceExponentMatrix κ₀ (Function.update a₀ t (2 * a₀ t)))
      ∀ d ∈ fAdd₀.support, ∑ j : Fin n, (d j : ℚ) * q j = 1)
    (hnd : (preGluedPoly κ₀ a₀ t fAdd₀).IsNonDegenerateAtOrigin) :
    (gluedPoly κ₀ a₀ t fAdd₀).IsNonDegenerateAtOrigin ∧
    ∀ x : Fin (n + 1) → ℂ,
      ∃ k : Fin (n + 1),
        eval x (pderiv k ((leafQuadFan t).chartPullback 1 (preGluedPoly κ₀ a₀ t fAdd₀))) ≠ 0 := by
  have heven : ∀ d ∈ (unitChoicePoly ℂ κ₀ (Function.update a₀ t (2 * a₀ t)) + fAdd₀).support,
      Even (d t) := fun d hd ↦ by
    rcases Finset.mem_union.mp (support_add hd) with h1 | h2
    · exact even_leaf_support_unitChoicePoly ht a₀ h1
    · exact hAdd_even d h2
  have hno_sq := coeff_single_two_eq_zero_of_weighted_sum_eq_one
    (preGlued_base_weighted_sum_eq_one t ha₀ hAdd_wt) (rationalWeight_leaf_lt_half t ha₀)
  rw [preGluedPoly_eq_rename_add_sq] at hnd
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [← chartPullback_zero_preGluedPoly ht a₀ hAdd_even, preGluedPoly_eq_rename_add_sq]
    exact isNonDegenerateAtOrigin_chartPullback_zero t heven hno_sq hnd
  · rw [preGluedPoly_eq_rename_add_sq]
    exact chartPullback_one_no_critical_points t heven hno_sq hnd x

/-- **Theorem `\label{main}`**: for a loop-with-branches choice map $\kappa_0$, a leaf
$t \in T_{\kappa_0}$ with even exponent $2 a_t$, and a remainder $f_{\mathrm{add}}$ with even
$t$-exponents and pre-glued weighted sum $1$, if $f = f_\kappa + f_{\mathrm{add}}$ is
non-degenerate at the origin, then
$\bar{f} = \mathrm{gluedPoly}\,\kappa_0\,a_0\,t\,f_{\mathrm{add}}$ is non-degenerate at the
origin, quasihomogeneous with reduced weights $(2 q_t, (q_s)_{s \neq t}, 1/2 - q_t)$ and graph
`gluePoint κ₀ t`, and $\mathrm{Karoubi}(\mathrm{HMF}(\bar{f})) \simeq
\mathrm{Karoubi}(\mathrm{HMF}^G(f))$. -/
theorem orbifold_equivalence_gluedPoly {n : ℕ} {κ₀ : Fin n → Fin n} {t : Fin n}
    (ht : t ∈ leaves κ₀) (hloop : IsLoopWithBranches κ₀)
    {a₀ : Fin n → ℕ} (ha₀ : ValidChoiceExponents κ₀ a₀)
    {fAdd₀ : MvPolynomial (Fin n) ℂ} (hAdd_even : ∀ d ∈ fAdd₀.support, Even (d t))
    (hAdd_wt :
      let q := Matrix.rationalWeight (choiceExponentMatrix κ₀ (Function.update a₀ t (2 * a₀ t)))
      ∀ d ∈ fAdd₀.support, ∑ j : Fin n, (d j : ℚ) * q j = 1)
    (hnd : (preGluedPoly κ₀ a₀ t fAdd₀).IsNonDegenerateAtOrigin) :
    let A := choiceExponentMatrix (gluePoint κ₀ t) (Fin.lastCases 2 a₀)
    let q := Matrix.rationalWeight (choiceExponentMatrix κ₀ (Function.update a₀ t (2 * a₀ t)))
    (gluedPoly κ₀ a₀ t fAdd₀).IsNonDegenerateAtOrigin ∧
    IsLoopWithBranches (gluePoint κ₀ t) ∧
    Matrix.rationalWeight A = Fin.lastCases (1 / 2 - q t) (Function.update q t (2 * q t)) ∧
    (gluedPoly κ₀ a₀ t fAdd₀).IsWeightedHomogeneous (Matrix.clearedWeight A)
      (Matrix.clearedWeightDegree A) ∧
    Nonempty (CategoryTheory.Equivalence
      (Karoubi (TauCeti.MatrixFactorization.HomotopyCategory
        (S := MvPolynomial (Fin (n + 1)) ℂ) (w := gluedPoly κ₀ a₀ t fAdd₀)))
      (Karoubi (EquivariantMatrixFactorization.HomotopyCategory
        (diagRescaleAction (leafQuadSignAction t)) (preGluedPoly κ₀ a₀ t fAdd₀)))) := by
  intro A q
  obtain ⟨hnd_glued, h1_smooth⟩ := isNonDegenerateAtOrigin_gluedPoly ht ha₀ hAdd_even hAdd_wt hnd
  have hf_zero : eval 0 (preGluedPoly κ₀ a₀ t fAdd₀) = 0 := by
    rw [preGluedPoly_eq_rename_add_sq, map_add, eval_rename, map_pow, eval_X]
    simpa [show ((0 : Fin (n + 1) → ℂ) ∘ Fin.castSucc) = 0 from rfl] using
      eval_zero_eq_zero_of_weighted_sum_eq_one (preGlued_base_weighted_sum_eq_one t ha₀ hAdd_wt)
  have heq_chart := chartPullback_zero_preGluedPoly ht a₀ hAdd_even
  have hequiv := a1_crepant_orbifold_equivalence (Fin.castSucc_ne_last t)
    (preGluedPoly κ₀ a₀ t fAdd₀) (rescale_leafQuadSignAction_preGluedPoly ht a₀ hAdd_even)
    hf_zero hnd (by rwa [heq_chart]) h1_smooth
  refine ⟨hnd_glued, isLoopWithBranches_gluePoint hloop t,
    rationalWeight_choiceExponentMatrix_gluePoint ht ha₀,
    isWeightedHomogeneous_gluedPoly ht ha₀ hAdd_even hAdd_wt, ?_⟩
  rw [heq_chart] at hequiv; exact hequiv

end CriticalLocusAndMainTheorem

end Papers.arxiv_2405_17091
