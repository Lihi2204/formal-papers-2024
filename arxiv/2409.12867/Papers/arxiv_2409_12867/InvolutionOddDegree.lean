module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahagn Aslanyan, "Complex solutions of
   polynomial equations on the unit circle", arXiv:2409.12867, https://arxiv.org/abs/2409.12867v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_12867.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.Analysis.Calculus.Sard.LowDimension

/-!
# Involution Invariance, Odd-Degree Projections, and Exercises (`arXiv:2409.12867v1`)

This module formalizes Proposition 1.5 (the sharp statements on `(ℂˣ)^n` together with the
counterexample to unrepaired Part 1 and the sharpness witness for the nonempty-torus-trace guard),
Remark 3.6, and Exercises 5.2, 5.4, and 5.5 from Vahagn Aslanyan, *Complex solutions of polynomial
equations on the unit circle* (`arXiv:2409.12867v1`, CC BY 4.0).

## Main results
- `proposition_1_5_part1`, `proposition_1_5_part2`: sharp necessary and sufficient criteria
  (`V* = V ∩ (ℂˣ)^n` and odd projection degree) for Zariski density of `V ∩ 𝕊₁^n`.
- `prop_1_5_part1_unrepaired_counterexample`, `prop_1_5_part2_unrepaired_counterexample`:
  irreducible curve `(2 - z₀)z₁ = 2z₀ - 1` disproving unrepaired Part 1, and coordinate line
  `z₁ = 0` witnessing sharpness of `(V ∩ (ℂˣ)^n).Nonempty` in the torus-trace version of Part 2.
- `odd_natDegree_exists_real_root`, `even_natDegree_no_real_root_witness`,
  `even_deg_star_invariant_empty_unitTorus_witness`: Remark 3.6 real-root and even-degree analogs.
- `exercise_5_2`, `exercise_5_4`, `exercise_5_5`.
-/

public section

namespace Papers.arxiv_2409_12867

open AlgebraicGeometry

/-! ### Auxiliary Lemmas for Proposition 1.5 -/

private noncomputable def recipPoly (n N : ℕ) (q : MvPolynomial (Fin n) ℂ) :
    MvPolynomial (Fin n) ℂ :=
  ∑ m ∈ q.support, MvPolynomial.C (q.coeff m) * ∏ i : Fin n, MvPolynomial.X i ^ (N - m i)

private lemma eval_recipPoly {n N : ℕ} {q : MvPolynomial (Fin n) ℂ}
    (hN : q.totalDegree ≤ N) {z : Fin n → ℂ} (hz : z ∈ nonzeroTorus n) :
    MvPolynomial.eval z (recipPoly n N q) =
      (∏ i : Fin n, z i ^ N) * MvPolynomial.eval (invTuple z) q := by
  rw [recipPoly, map_sum, MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_le : ∀ i : Fin n, m i ≤ N := fun i ↦ by
    have h1 : m i ≤ m.sum fun _ k ↦ k :=
      if hi : i ∈ m.support then Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
      else by simp [Finsupp.notMem_support_iff.1 hi]
    exact le_trans (le_trans h1
      (Finset.le_sup (f := fun s : Fin n →₀ ℕ ↦ s.sum fun _ k ↦ k) hm)) hN
  simp only [map_mul, MvPolynomial.eval_C, map_prod, map_pow, MvPolynomial.eval_X, invTuple_apply]
  have hprod : (∏ i : Fin n, z i ^ (N - m i)) =
      (∏ i : Fin n, z i ^ N) * ∏ i : Fin n, (z i)⁻¹ ^ m i := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [pow_sub₀ _ (mem_nonzeroTorus_iff.1 hz i) (hm_le i), inv_pow]
  rw [hprod]; ring

private lemma exists_clear_denom_poly_domain {R K₀ : Type*} [CommRing R] [IsDomain R]
    [Field K₀] [Algebra R K₀] [IsFractionRing R K₀] (f : Polynomial K₀) :
    ∃ (c : R) (F : Polynomial R), c ≠ 0 ∧
      F.map (algebraMap R K₀) = Polynomial.C (algebraMap R K₀ c) * f := by
  refine Polynomial.induction_on' f ?_ ?_
  · rintro p q ⟨c₁, F₁, hc₁, hF₁⟩ ⟨c₂, F₂, hc₂, hF₂⟩
    refine ⟨c₁ * c₂, Polynomial.C c₂ * F₁ + Polynomial.C c₁ * F₂, mul_ne_zero hc₁ hc₂, ?_⟩
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hF₁, hF₂, map_mul]; ring
  · intro m k
    obtain ⟨r, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := R) k
    refine ⟨s, Polynomial.monomial m r, mem_nonZeroDivisors_iff_ne_zero.1 hs, ?_⟩
    rw [Polynomial.map_monomial, Polynomial.C_mul_monomial,
      mul_div_cancel₀ _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hs)]

private lemma exists_annihilating_poly_of_dominant {n d : ℕ} {V : Set (Fin n → ℂ)}
    {κ : Fin d → Fin n} (hV_closed : IsAlgebraicVariety V)
    (hV_irr : IsIrreducibleVariety V) (hV_dim : complexDim V = (d : WithBot ℕ∞))
    (hdom : IsDominantProj V κ) {g : MvPolynomial (Fin n) ℂ}
    (hg : g ∉ MvPolynomial.vanishingIdeal ℂ V) :
    ∃ c₀ : MvPolynomial (Fin d) ℂ, c₀ ≠ 0 ∧
      ∀ x ∈ V, MvPolynomial.eval x g = 0 → MvPolynomial.eval (coordProj κ x) c₀ = 0 := by
  rw [isAlgebraicVariety_def] at hV_closed; rw [isIrreducibleVariety_def] at hV_irr
  rw [complexDim_def] at hV_dim
  rw [isDominantProj_def, show coordProj κ = fun x i ↦ x (κ i) from
    funext fun x ↦ coordProj_def κ x] at hdom
  let R := MvPolynomial (Fin d) ℂ; let I := MvPolynomial.vanishingIdeal ℂ V
  let A := MvPolynomial (Fin n) ℂ ⧸ I
  have hI_prime : I.IsPrime := isIrreducible_affineZariski_iff_isPrime_vanishingIdeal.1 hV_irr
  let _ : IsDomain A := (Ideal.Quotient.isDomain_iff_prime I).2 hI_prime
  have hinj := affineProjPullback_injective_iff.2 hdom
  let K₀ := FractionRing R; let L := FractionRing A
  let _ : Algebra R A := (affineProjPullback V κ).toRingHom.toAlgebra
  let mapKL : K₀ →+* L := IsFractionRing.map (j := (affineProjPullback V κ).toRingHom) hinj
  let _ : Algebra K₀ L := mapKL.toAlgebra
  have _ : FiniteDimensional K₀ L :=
    finiteDimensional_fractionRing_of_dominant hV_closed hV_irr hV_dim hinj
  let _ : Algebra.IsAlgebraic K₀ L := Algebra.IsAlgebraic.of_finite K₀ L
  let b : A := Ideal.Quotient.mk I g
  have hb0 : b ≠ 0 := fun h0 ↦ hg ((Ideal.Quotient.eq_zero_iff_mem).1 h0)
  let y : L := algebraMap A L b
  have hy0 : y ≠ 0 := fun h0 ↦ hb0 ((IsFractionRing.injective A L) (h0.trans (map_zero _).symm))
  let μ := minpoly K₀ y
  have hμ0 : μ.coeff 0 ≠ 0 := fun h0 ↦ by
    obtain ⟨h, hμ⟩ := Polynomial.X_dvd_iff.2 h0
    rcases (minpoly.irreducible (Algebra.IsAlgebraic.isAlgebraic y).isIntegral).isUnit_or_isUnit hμ
      with hX | hh
    · exact Polynomial.not_isUnit_X hX
    · obtain ⟨u, hu⟩ := Polynomial.isUnit_iff.1 hh
      have hrt : Polynomial.aeval y μ = 0 := minpoly.aeval K₀ y
      rw [hμ, ← hu.2, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, mul_eq_zero] at hrt
      rcases hrt with h1 | h2
      · exact hy0 h1
      · exact hu.1.ne_zero ((algebraMap K₀ L).injective (h2.trans (map_zero _).symm))
  obtain ⟨c, F, hc0, hF⟩ := exists_clear_denom_poly_domain (R := R) (K₀ := K₀) μ
  have hFc0 : F.coeff 0 ≠ 0 := fun h0 ↦ by
    have hcf := congrArg (fun p : Polynomial K₀ ↦ p.coeff 0) hF
    rw [Polynomial.coeff_map, h0, map_zero, Polynomial.coeff_C_mul] at hcf
    exact mul_ne_zero (mt ((injective_iff_map_eq_zero _).1 (IsFractionRing.injective R K₀) c) hc0)
      hμ0 hcf.symm
  have hFeval_A : F.eval₂ (affineProjPullback V κ).toRingHom b = 0 := by
    apply IsFractionRing.injective A L; rw [map_zero]
    have hcomp : (algebraMap A L).comp (affineProjPullback V κ).toRingHom =
        mapKL.comp (algebraMap R K₀) := RingHom.ext fun r ↦ by
      change algebraMap A L (algebraMap R A r) = mapKL (algebraMap R K₀ r)
      exact (IsLocalization.map_eq _ r).symm
    rw [Polynomial.hom_eval₂, hcomp, ← Polynomial.eval₂_map, hF, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, show Polynomial.eval₂ mapKL y μ = 0 from minpoly.aeval K₀ y, mul_zero]
  have hmem_I : F.eval₂ (MvPolynomial.rename κ).toRingHom g ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have hringA : (affineProjPullback V κ).toRingHom =
        (Ideal.Quotient.mkₐ ℂ I).toRingHom.comp (MvPolynomial.rename κ).toRingHom := by
      rw [affineProjPullback_def]; rfl
    change (Ideal.Quotient.mkₐ ℂ I).toRingHom (F.eval₂ (MvPolynomial.rename κ).toRingHom g) = 0
    rw [Polynomial.hom_eval₂, ← hringA]; exact hFeval_A
  refine ⟨F.coeff 0, hFc0, fun x hxV hxg ↦ ?_⟩
  have hev0 : (MvPolynomial.eval x : MvPolynomial (Fin n) ℂ →+* ℂ)
      (F.eval₂ (MvPolynomial.rename κ).toRingHom g) = 0 := by
    simpa [MvPolynomial.aeval_def] using hmem_I x hxV
  have hring : (MvPolynomial.eval x : MvPolynomial (Fin n) ℂ →+* ℂ).comp
      (MvPolynomial.rename κ).toRingHom = MvPolynomial.eval (coordProj κ x) :=
    MvPolynomial.ringHom_ext (fun _ ↦ by simp) (fun _ ↦ by simp)
  rw [Polynomial.hom_eval₂, hring, ← Polynomial.eval_map, hxg,
    ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at hev0
  exact hev0

private lemma exists_fixedPoint_of_invol_of_odd_card {α : Type*} [Fintype α]
    (σ : α → α) (hσ : ∀ x, σ (σ x) = x) (hodd : Odd (Fintype.card α)) :
    ∃ x : α, σ x = x := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact Equiv.Perm.exists_fixed_point_of_prime (p := 2) (n := 1) (σ := ⟨σ, σ, hσ, hσ⟩)
    (fun hdvd ↦ Nat.not_odd_iff_even.2 (even_iff_two_dvd.2 hdvd) hodd)
    (by ext x; simp [sq, hσ x])

private lemma infinite_ball_inter_unitCircle {z₀ : ℂ} (hz₀ : z₀ ∈ unitCircle) {r : ℝ}
    (hr : 0 < r) : (Metric.ball z₀ r ∩ unitCircle).Infinite := by
  let f : ℝ → ℂ := fun t ↦ z₀ * Complex.exp ((t : ℂ) * Complex.I)
  have hcont : ContinuousAt f 0 := (continuous_const.mul (Complex.continuous_exp.comp
    (Complex.continuous_ofReal.mul continuous_const))).continuousAt
  have hmem0 : f 0 ∈ Metric.ball z₀ r := by simp [f, hr]
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.mem_nhds_iff.1 (hcont.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hmem0))
  have hinj : Set.InjOn f (Set.Ioo 0 (min δ 1)) := fun t₁ ht₁ t₂ ht₂ heq ↦ by
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1
      (mul_left_cancel₀ (ne_zero_of_mem_unitCircle hz₀) heq)
    have hdiff : ((t₁ - t₂ : ℝ) : ℂ) * Complex.I =
        (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by push_cast; linear_combination hk
    have hdiff_real : t₁ - t₂ = (k : ℝ) * (2 * Real.pi) :=
      Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero hdiff)
    have hk0 : k = 0 := by
      by_contra hkne
      have h1le : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hkne
      have habs : |t₁ - t₂| < 1 := abs_lt.2
        ⟨by linarith [ht₁.1, lt_of_lt_of_le ht₂.2 (min_le_right _ _)],
         by linarith [ht₂.1, lt_of_lt_of_le ht₁.2 (min_le_right _ _)]⟩
      have h2pi : 2 * Real.pi ≤ |t₁ - t₂| := by
        rw [hdiff_real, abs_mul, abs_of_pos Real.two_pi_pos]; nlinarith [Real.two_pi_pos]
      linarith [Real.two_le_pi]
    subst hk0; simp at hdiff_real; linarith
  refine ((Set.Ioo_infinite (lt_min hδ zero_lt_one)).image hinj).mono ?_
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨hball ?_, mul_mem_unitCircle hz₀ (exp_I_mul_mem_unitCircle t)⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
  exact lt_of_lt_of_le ht.2 (min_le_left _ _)

private lemma ball_inter_unitTorus_zariskiClosure {d : ℕ} {z₀ : Fin d → ℂ}
    (hz₀ : z₀ ∈ unitTorus d) {r : ℝ} (hr : 0 < r) :
    MvPolynomial.zariskiClosure ℂ (Metric.ball z₀ r ∩ unitTorus d) = Set.univ := by
  have hpi : Metric.ball z₀ r ∩ unitTorus d =
      Set.pi Set.univ fun i : Fin d ↦ Metric.ball (z₀ i) r ∩ unitCircle := by
    ext z; simp only [Set.mem_inter_iff, Metric.mem_ball, dist_pi_lt_iff hr, mem_unitTorus_iff,
      Set.mem_pi, Set.mem_univ, forall_true_left]; exact forall_and.symm
  rw [MvPolynomial.zariskiClosure_apply]
  refine eq_top_iff.2 fun x _ p hp ↦ ?_
  have hp0 := eval_eq_zero_of_pi_infinite (fun i ↦ infinite_ball_inter_unitCircle
    ((mem_unitTorus_iff.1 hz₀) i) hr) p fun z hz ↦ by
      simpa [MvPolynomial.aeval_def] using hp z (hpi.symm ▸ hz)
  simp [hp0]

private lemma proper_zariskiClosed_ne_univ {d : ℕ} {W : Set (Fin d → ℂ)}
    (hW_dim : @topologicalKrullDim {z // z ∈ W}
      (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ (Fin d))) < (d : WithBot ℕ∞)) :
    W ≠ Set.univ := fun hWu ↦ by
  have heq := @topologicalKrullDim_affineZariski_eq ℂ (Fin d) _ _ _
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at heq
  let _ : TopologicalSpace (Fin d → ℂ) := affineZariskiTopology ℂ (Fin d)
  let e : {z // z ∈ W} ≃ₜ (Fin d → ℂ) :=
    { toFun := Subtype.val, invFun := fun z ↦ ⟨z, hWu ▸ Set.mem_univ z⟩,
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl,
      continuous_toFun := continuous_subtype_val, continuous_invFun := continuous_id.subtype_mk _ }
  rw [(e.isHomeomorph.topologicalKrullDim_eq).trans heq] at hW_dim
  exact lt_irrefl _ hW_dim

/-! ### Proposition 1.5 -/

/-- Proposition 1.5 (Part 1, sharp repaired form on `(ℂˣ)^n`): if `V ∩ 𝕊₁^n` is Zariski dense in
an algebraic variety `V ⊆ ℂ^n`, then `V* = V ∩ (ℂˣ)^n` and `conjSet (V ∩ (ℂˣ)^n) = V⁻¹`
(`tori.tex`, Proposition 1.5). -/
theorem proposition_1_5_part1 {n : ℕ} {V : Set (Fin n → ℂ)}
    (hV : IsAlgebraicVariety V) (hd : ZariskiDenseIn (V ∩ unitTorus n) V) :
    starSet V = V ∩ nonzeroTorus n ∧ conjSet (V ∩ nonzeroTorus n) = invSet V := by
  rw [isAlgebraicVariety_def] at hV
  have hstar_mem : ∀ z ∈ V ∩ nonzeroTorus n, starTuple z ∈ V := by
    rintro z ⟨hzV, hz0⟩
    have hcl : MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ V) = V := by
      rw [← MvPolynomial.zariskiClosure_apply]; exact isClosed_affineZariski_iff_zariskiClosure.1 hV
    rw [← hcl, MvPolynomial.mem_zeroLocus_iff]
    intro p hp
    let q := conjMvPoly p; let r := recipPoly n q.totalDegree q
    have hr_van : ∀ w ∈ V ∩ unitTorus n, MvPolynomial.eval w r = 0 := fun w ⟨hwV, hwT⟩ ↦ by
      rw [eval_recipPoly le_rfl (unitTorus_subset_nonzeroTorus n hwT)]
      have hpw : MvPolynomial.eval w p = 0 := by simpa [MvPolynomial.aeval_def] using hp w hwV
      rw [eval_conjMvPoly, ← starTuple_eq_conjTuple_invTuple,
        starTuple_eq_self_of_mem_unitTorus hwT, hpw, map_zero, mul_zero]
    have hrz := (zariskiDenseIn_iff.1 hd).2 r hr_van z hzV
    rw [eval_recipPoly le_rfl hz0, mul_eq_zero] at hrz
    rcases hrz with hprod | hq
    · exact False.elim (Finset.prod_ne_zero_iff.2
        (fun i _ ↦ pow_ne_zero q.totalDegree (mem_nonzeroTorus_iff.1 hz0 i)) hprod)
    · rw [eval_conjMvPoly, ← starTuple_eq_conjTuple_invTuple] at hq
      simpa [MvPolynomial.aeval_def] using (map_eq_zero (starRingEnd ℂ)).1 hq
  have hstar_eq : starSet V = V ∩ nonzeroTorus n := by
    ext z; rw [mem_starSet_iff, Set.mem_inter_iff]
    refine ⟨fun ⟨hz0, hzS⟩ ↦ ⟨?_, hz0⟩, fun ⟨hzV, hz0⟩ ↦ ⟨hz0, hstar_mem z ⟨hzV, hz0⟩⟩⟩
    simpa [starTuple_starTuple] using hstar_mem (starTuple z)
      ⟨hzS, starTuple_mem_nonzeroTorus_iff.2 hz0⟩
  exact ⟨hstar_eq, (conjSet_eq_invSet_iff_starSet_eq V).2 hstar_eq⟩

/-- Proposition 1.5 (Part 2, sharp repaired form on `(ℂˣ)^n`): if `V ⊆ ℂ^n` is an irreducible
algebraic variety of complex dimension `d` with `(V ∩ (ℂˣ)^n).Nonempty`, `V* = V ∩ (ℂˣ)^n`, and a
dominant `d`-coordinate projection `pr_κ` of odd degree, then `V ∩ 𝕊₁^n` is Zariski dense in `V`
(`tori.tex`, Proposition 1.5). -/
theorem proposition_1_5_part2 {n d : ℕ} {V : Set (Fin n → ℂ)} {κ : Fin d → Fin n}
    (hV_closed : IsAlgebraicVariety V) (hV_irr : IsIrreducibleVariety V)
    (hV_dim : complexDim V = (d : WithBot ℕ∞)) (hdom : IsDominantProj V κ)
    (hstar : starSet V = V ∩ nonzeroTorus n) (hne : (V ∩ nonzeroTorus n).Nonempty)
    (hodd : Odd (projDegree V κ)) :
    ZariskiDenseIn (V ∩ unitTorus n) V := by
  have hV_closed' := hV_closed; rw [isAlgebraicVariety_def] at hV_closed'
  have hV_irr' := hV_irr; rw [isIrreducibleVariety_def] at hV_irr'
  have hV_dim' := hV_dim; rw [complexDim_def] at hV_dim'
  have hdom' := hdom; rw [isDominantProj_def,
    show coordProj κ = fun x i ↦ x (κ i) from funext fun x ↦ coordProj_def κ x] at hdom'
  obtain ⟨W, hW_closed, hW_dim, hW_fib⟩ :=
    exists_zariskiClosed_card_fiber_eq_affineProjDegree hV_closed' hV_irr' hV_dim' hdom'
  have hW_van_ne : MvPolynomial.vanishingIdeal ℂ W ≠ ⊥ := fun hbot ↦
    proper_zariskiClosed_ne_univ hW_dim <| by
      rw [← isClosed_affineZariski_iff_zariskiClosure.1 hW_closed,
        MvPolynomial.zariskiClosure_apply, hbot, MvPolynomial.zeroLocus_bot, Set.top_eq_univ]
  obtain ⟨D₁, hD₁_mem, hD₁_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_van_ne
  let P_prod : MvPolynomial (Fin n) ℂ := ∏ j : Fin n, MvPolynomial.X j
  have hP_not_mem : P_prod ∉ MvPolynomial.vanishingIdeal ℂ V := fun hmem ↦ by
    obtain ⟨x₀, hx₀V, hx₀0⟩ := hne
    have hev : MvPolynomial.eval x₀ P_prod = 0 := by
      simpa [MvPolynomial.aeval_def] using hmem x₀ hx₀V
    simp only [P_prod, map_prod, MvPolynomial.eval_X] at hev
    exact Finset.prod_ne_zero_iff.2 (fun j _ ↦ mem_nonzeroTorus_iff.1 hx₀0 j) hev
  obtain ⟨c₀, hc₀_ne, hc₀_spec⟩ :=
    exists_annihilating_poly_of_dominant hV_closed hV_irr hV_dim hdom hP_not_mem
  let D : MvPolynomial (Fin d) ℂ := D₁ * c₀
  have hD_exists : ∃ z₀ ∈ unitTorus d, MvPolynomial.eval z₀ D ≠ 0 := by
    by_contra hnone; push Not at hnone
    have hD_van : D ∈ MvPolynomial.vanishingIdeal ℂ (Set.univ : Set (Fin d → ℂ)) := fun x _ ↦ by
      simpa [MvPolynomial.aeval_def] using
        (zariskiDenseIn_iff.1 (unitTorus_zariskiDense_univ d)).2 D hnone x (Set.mem_univ x)
    rw [MvPolynomial.vanishingIdeal_univ, Ideal.mem_bot] at hD_van
    exact mul_ne_zero hD₁_ne hc₀_ne hD_van
  obtain ⟨z₀, hz₀T, hz₀D⟩ := hD_exists
  obtain ⟨r, hr, hball⟩ :=
    Metric.isOpen_iff.1 (isOpen_ne.preimage (MvPolynomial.continuous_eval D)) z₀ hz₀D
  have hproj_sub : Metric.ball z₀ r ∩ unitTorus d ⊆ coordProj κ '' (V ∩ unitTorus n) := by
    rintro z ⟨hz_ball, hzT⟩
    have hzD : MvPolynomial.eval z D ≠ 0 := hball hz_ball
    have hzW : z ∈ Wᶜ := fun hzW ↦ hzD (by
      have hev : MvPolynomial.eval z D₁ = 0 := by simpa [MvPolynomial.aeval_def] using hD₁_mem z hzW
      simp [D, hev])
    have hzc₀ : MvPolynomial.eval z c₀ ≠ 0 := fun h0 ↦ hzD (by simp [D, h0])
    obtain ⟨hfib_fin, hfib_card⟩ := hW_fib z hzW
    let _ : Fintype {x : Fin n → ℂ // x ∈ V ∧ (fun i ↦ x (κ i)) = z} := hfib_fin.fintype
    have hcard_odd : Odd (Fintype.card {x : Fin n → ℂ // x ∈ V ∧ (fun i ↦ x (κ i)) = z}) := by
      rw [← Nat.card_eq_fintype_card]; exact hfib_card ▸ (projDegree_def V κ ▸ hodd)
    have hfib_nz : ∀ x ∈ V, (fun i ↦ x (κ i)) = z → x ∈ nonzeroTorus n := fun x hxV hxκ ↦ by
      by_contra hnot; rw [mem_nonzeroTorus_iff] at hnot; push Not at hnot
      obtain ⟨j₀, hj₀⟩ := hnot
      have hevP : MvPolynomial.eval x P_prod = 0 := by
        simp only [P_prod, map_prod, MvPolynomial.eval_X]
        exact Finset.prod_eq_zero (Finset.mem_univ j₀) hj₀
      exact hzc₀ ((show coordProj κ x = z from funext fun i ↦ by
        rw [coordProj_apply, congrFun hxκ i]) ▸ hc₀_spec x hxV hevP)
    let σ : {x : Fin n → ℂ // x ∈ V ∧ (fun i ↦ x (κ i)) = z} →
        {x : Fin n → ℂ // x ∈ V ∧ (fun i ↦ x (κ i)) = z} :=
      fun x ↦ ⟨starTuple x.1, ⟨(mem_starSet_iff.1 (hstar.symm ▸
        ⟨x.2.1, hfib_nz x.1 x.2.1 x.2.2⟩)).2, funext fun i ↦ by
          rw [starTuple_apply, congrFun x.2.2 i, ← starTuple_apply,
            starTuple_eq_self_of_mem_unitTorus hzT]⟩⟩
    obtain ⟨⟨x, hxV, hxκ⟩, hfix⟩ := exists_fixedPoint_of_invol_of_odd_card σ
      (fun x ↦ Subtype.ext (starTuple_starTuple x.1)) hcard_odd
    have hxT : x ∈ unitTorus n := by
      rw [mem_unitTorus_iff]; intro j; rw [mem_unitCircle_iff_mul_star_eq_one]
      have hxj : (starRingEnd ℂ (x j))⁻¹ = x j := by
        have h1 := congrFun (congrArg Subtype.val hfix) j
        dsimp only [σ] at h1; rwa [starTuple_apply] at h1
      calc x j * starRingEnd ℂ (x j)
          = (starRingEnd ℂ (x j))⁻¹ * starRingEnd ℂ (x j) := by rw [hxj]
        _ = 1 := inv_mul_cancel₀ (star_ne_zero.2 (mem_nonzeroTorus_iff.1 (hfib_nz x hxV hxκ) j))
    exact ⟨x, ⟨hxV, hxT⟩, funext fun i ↦ by rw [coordProj_apply, congrFun hxκ i]⟩
  have hproj_dense : MvPolynomial.zariskiClosure ℂ (coordProj κ '' (V ∩ unitTorus n)) = Set.univ :=
    eq_top_iff.2 fun x _ ↦ (MvPolynomial.zariskiClosure ℂ).monotone hproj_sub
      (ball_inter_unitTorus_zariskiClosure hz₀T hr ▸ Set.mem_univ x)
  rw [zariskiDenseIn_iff]
  refine ⟨Set.inter_subset_left, fun g hg ↦ ?_⟩
  by_contra hnot; push Not at hnot
  obtain ⟨x_bad, hx_bad_V, hx_bad_g⟩ := hnot
  obtain ⟨c₁, hc₁_ne, hc₁_spec⟩ := exists_annihilating_poly_of_dominant hV_closed hV_irr hV_dim
    hdom fun hmem ↦ hx_bad_g (by simpa [MvPolynomial.aeval_def] using hmem x_bad hx_bad_V)
  have hc₁_van : c₁ ∈ MvPolynomial.vanishingIdeal ℂ (coordProj κ '' (V ∩ unitTorus n)) := by
    rintro _ ⟨x, hx, rfl⟩; simpa [MvPolynomial.aeval_def] using hc₁_spec x hx.1 (hg x hx)
  rw [dense_affineZariski_iff_vanishingIdeal_eq_bot.1
    (dense_affineZariski_iff_zariskiClosure_eq_univ.2 hproj_dense), Ideal.mem_bot] at hc₁_van
  exact hc₁_ne hc₁_van

/-! ### Private Helpers for Bivariate Irreducible Curves -/

private lemma degree_ne_zero_of_natDegree_pos {R : Type*} [Semiring R] {p : Polynomial R}
    (h : 0 < p.natDegree) : p.degree ≠ 0 := fun h0 ↦ by
  have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.2 h0.le; omega

private noncomputable def bivariateEquiv :
    MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] Polynomial (Polynomial ℂ) :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval (![Polynomial.C Polynomial.X, Polynomial.X] :
      Fin 2 → Polynomial (Polynomial ℂ)))
    (Polynomial.eval₂AlgHom
      (Polynomial.aeval (MvPolynomial.X 0) : Polynomial ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ)
      (MvPolynomial.X 1) fun _ ↦ Commute.all _ _)
    (by
      apply Polynomial.algHom_ext'
      · apply Polynomial.algHom_ext; simp
      · change MvPolynomial.aeval _ (Polynomial.eval₂
          ((Polynomial.aeval (MvPolynomial.X 0) : Polynomial ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ) :
            Polynomial ℂ →+* MvPolynomial (Fin 2) ℂ)
          (MvPolynomial.X 1) (Polynomial.X : Polynomial (Polynomial ℂ))) = Polynomial.X
        simp [Polynomial.eval₂_X])
    (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp)

private lemma bivariateEquiv_X_zero :
    bivariateEquiv (MvPolynomial.X 0) = Polynomial.C Polynomial.X := by
  change MvPolynomial.aeval (![Polynomial.C Polynomial.X, Polynomial.X] :
    Fin 2 → Polynomial (Polynomial ℂ)) (MvPolynomial.X 0) = _; simp

private lemma bivariateEquiv_X_one :
    bivariateEquiv (MvPolynomial.X 1) = Polynomial.X := by
  change MvPolynomial.aeval (![Polynomial.C Polynomial.X, Polynomial.X] :
    Fin 2 → Polynomial (Polynomial ℂ)) (MvPolynomial.X 1) = _; simp

private lemma bivariateEquiv_C (c : ℂ) :
    bivariateEquiv (MvPolynomial.C c) = Polynomial.C (Polynomial.C c) := by
  change MvPolynomial.aeval (![Polynomial.C Polynomial.X, Polynomial.X] :
    Fin 2 → Polynomial (Polynomial ℂ)) (MvPolynomial.C c) = _; simp

private lemma eval_bivariateEquiv (p : MvPolynomial (Fin 2) ℂ) (z : Fin 2 → ℂ) :
    MvPolynomial.eval z p =
      ((bivariateEquiv p).map (Polynomial.evalRingHom (z 0))).eval (z 1) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [bivariateEquiv_C]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    fin_cases i
    · simp [map_mul, hp, bivariateEquiv_X_zero]
    · simp [map_mul, hp, bivariateEquiv_X_one]

private lemma isPrimitive_of_irreducible_natDegree_pos {R : Type*} [CommRing R] [IsDomain R]
    {P : Polynomial R} (hP_irr : Irreducible P) (hP_deg : 0 < P.natDegree) : P.IsPrimitive := by
  rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
  rintro r ⟨Q, hQ⟩
  rcases hP_irr.isUnit_or_isUnit hQ with hC | hQu
  · exact Polynomial.isUnit_C.1 hC
  · obtain ⟨u, hu⟩ := Polynomial.isUnit_iff.1 hQu
    have h0 : P.natDegree = 0 := by rw [hQ, ← hu.2, ← map_mul, Polynomial.natDegree_C]
    omega

private lemma bivariate_irreducible_curve_props {p : MvPolynomial (Fin 2) ℂ}
    (hP_irr : Irreducible (bivariateEquiv p)) (hP_deg : 0 < (bivariateEquiv p).natDegree) :
    let V : Set (Fin 2 → ℂ) := {z | MvPolynomial.eval z p = 0}
    IsAlgebraicVariety V ∧ IsIrreducibleVariety V ∧ complexDim V = 1 ∧
      IsDominantProj V ![0] := by
  intro V
  let P := bivariateEquiv p
  have hV_zl : V = MvPolynomial.zeroLocus ℂ (Ideal.span {p}) := by
    ext z
    simp only [V, Set.mem_ofPred_eq, MvPolynomial.mem_zeroLocus_iff, Ideal.mem_span_singleton,
      MvPolynomial.aeval_eq_eval]
    exact ⟨fun h q ⟨r, hr⟩ ↦ by rw [hr, map_mul, h, zero_mul], fun h ↦ h p ⟨1, (mul_one p).symm⟩⟩
  have hV_closed : IsAlgebraicVariety V := by
    rw [isAlgebraicVariety_def, hV_zl]; exact isClosed_affineZariski_zeroLocus _
  have hp_prime : Prime p := (MulEquiv.prime_iff bivariateEquiv.toMulEquiv).1
    (UniqueFactorizationMonoid.irreducible_iff_prime.1 hP_irr)
  have hI_prime : (Ideal.span {p}).IsPrime :=
    (Ideal.span_singleton_prime hp_prime.ne_zero).2 hp_prime
  have hvan : MvPolynomial.vanishingIdeal ℂ V = Ideal.span {p} := by
    rw [hV_zl]; exact MvPolynomial.IsPrime.vanishingIdeal_zeroLocus _
  have hV_irr : IsIrreducibleVariety V := by
    rw [isIrreducibleVariety_def, hV_zl]
    exact isIrreducible_affineZariski_of_zeroLocus_isPrime hI_prime (by rw [← hV_zl]; exact hvan)
  let κ : Fin 1 → Fin 2 := ![0]
  have hdeg0_ren : ∀ q : MvPolynomial (Fin 1) ℂ,
      (bivariateEquiv (MvPolynomial.rename κ q)).natDegree = 0 := fun q ↦ by
    induction q using MvPolynomial.induction_on with
    | C c => simp [bivariateEquiv_C]
    | add q₁ q₂ h₁ h₂ =>
      rw [map_add, map_add]
      exact Nat.le_zero.1 (le_trans (Polynomial.natDegree_add_le _ _) (max_le h₁.le h₂.le))
    | mul_X q₁ i h₁ =>
      have hk0 : κ i = 0 := by fin_cases i; rfl
      rw [map_mul, map_mul, MvPolynomial.rename_X, hk0, bivariateEquiv_X_zero]
      exact Nat.le_zero.1 (le_trans Polynomial.natDegree_mul_le (by simp [h₁]))
  have hinj : Function.Injective (affineProjPullback V κ) := by
    rw [injective_iff_map_eq_zero]; intro q hq
    rw [affineProjPullback_def, AlgHom.coe_comp, Function.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem, hvan, Ideal.mem_span_singleton] at hq
    obtain ⟨r, hr⟩ := hq
    have hbr := congrArg bivariateEquiv hr; rw [map_mul] at hbr
    have hr0 : bivariateEquiv r = 0 := by
      by_contra hr_ne
      have := Polynomial.natDegree_mul hP_irr.ne_zero hr_ne
      rw [← hbr, hdeg0_ren q] at this; omega
    exact (MvPolynomial.rename_injective κ (fun a b _ ↦ Subsingleton.elim a b))
      ((bivariateEquiv.injective (by rw [hbr, hr0, mul_zero, map_zero])).trans (map_zero _).symm)
  have hdom : IsDominantProj V κ := by
    rw [isDominantProj_def,
      show coordProj κ = fun x i ↦ x (κ i) from funext fun x ↦ coordProj_def κ x]
    exact affineProjPullback_injective_iff.1 hinj
  have hdim_lt : complexDim V < (2 : WithBot ℕ∞) := by
    rw [complexDim_def, hV_zl]; exact topologicalKrullDim_zeroLocus_singleton_lt hp_prime.ne_zero
  have htwo_pts : ∃ a b : Fin 2 → ℂ, a ∈ V ∧ b ∈ V ∧ a ≠ b := by
    have hfin :=
      Polynomial.finite_setOfPred_isRoot (Polynomial.leadingCoeff_ne_zero.2 hP_irr.ne_zero)
    obtain ⟨z₁, hz₁⟩ := (Set.infinite_univ.sdiff hfin).nonempty
    obtain ⟨z₂, hz₂⟩ := ((Set.infinite_univ.sdiff hfin).sdiff (Set.finite_singleton z₁)).nonempty
    have hdeg_pos (z : ℂ) (hz : P.leadingCoeff.eval z ≠ 0) :
        (P.map (Polynomial.evalRingHom z)).degree ≠ 0 := degree_ne_zero_of_natDegree_pos (by
      rw [Polynomial.natDegree_map_of_leadingCoeff_ne_zero (Polynomial.evalRingHom z) hz]
      exact hP_deg)
    obtain ⟨w₁, hw₁⟩ := IsAlgClosed.exists_root _ (hdeg_pos z₁ hz₁.2)
    obtain ⟨w₂, hw₂⟩ := IsAlgClosed.exists_root _ (hdeg_pos z₂ hz₂.1.2)
    refine ⟨![z₁, w₁], ![z₂, w₂], ?_, ?_, fun heq ↦ hz₂.2 (congrFun heq 0).symm⟩ <;>
      · dsimp only [V]; simpa [eval_bivariateEquiv]
  have hdim_ge : (1 : WithBot ℕ∞) ≤ complexDim V := by
    obtain ⟨a, b, haV, hbV, hab⟩ := htwo_pts
    let _ : TopologicalSpace (Fin 2 → ℂ) := affineZariskiTopology ℂ (Fin 2)
    have _ : T1Space (Fin 2 → ℂ) := t1Space_affineZariski
    let C₀ : TopologicalSpace.IrreducibleCloseds {x // x ∈ V} :=
      ⟨{⟨a, haV⟩}, isIrreducible_singleton, isClosed_singleton⟩
    have huniv_irr : IsIrreducible (Set.univ : Set {x // x ∈ V}) := by
      refine ⟨⟨⟨a, haV⟩, Set.mem_univ _⟩, fun u₁ u₂ hu₁ hu₂ ⟨x₁, _, hx₁⟩ ⟨x₂, _, hx₂⟩ ↦ ?_⟩
      obtain ⟨U₁, hU₁, rfl⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.1 hu₁
      obtain ⟨U₂, hU₂, rfl⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.1 hu₂
      obtain ⟨z, hzV, hz1, hz2⟩ :=
        (isIrreducibleVariety_def V ▸ hV_irr).isPreirreducible U₁ U₂ hU₁ hU₂
          ⟨x₁.1, x₁.2, hx₁⟩ ⟨x₂.1, x₂.2, hx₂⟩
      exact ⟨⟨z, hzV⟩, Set.mem_univ _, hz1, hz2⟩
    let C₁ : TopologicalSpace.IrreducibleCloseds {x // x ∈ V} :=
      ⟨Set.univ, huniv_irr, isClosed_univ⟩
    have hlt : C₀ < C₁ := lt_of_le_of_ne (Set.subset_univ _) fun heq ↦ by
      have hmem : (⟨b, hbV⟩ : {x // x ∈ V}) ∈ (C₀ : Set {x // x ∈ V}) := by
        rw [heq]; exact Set.mem_univ _
      exact hab (congrArg Subtype.val hmem).symm
    rw [complexDim_def, topologicalKrullDim]
    exact Order.le_krullDim_iff.2 ⟨⟨1, ![C₀, C₁], fun i ↦ by fin_cases i; exact hlt⟩, rfl⟩
  have hdim_eq : complexDim V = 1 := by
    have hne_bot : complexDim V ≠ ⊥ := fun h0 ↦ by
      rw [h0] at hdim_ge
      exact not_le_of_gt (WithBot.bot_lt_coe (1 : ℕ∞)) hdim_ge
    obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.1 hne_bot
    rw [← hd] at hdim_ge hdim_lt
    have hdt : d ≠ ⊤ := by
      rintro rfl; exact not_lt_of_ge (le_top : (2 : ℕ∞) ≤ ⊤) (WithBot.coe_lt_coe.1 hdim_lt)
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 hdt
    rw [← hm] at hdim_ge hdim_lt
    have hm1 : (1 : ℕ) ≤ m := Nat.cast_le.1 (WithBot.coe_le_coe.1 hdim_ge)
    have hm2 : m < 2 := Nat.cast_lt.1 (WithBot.coe_lt_coe.1 hdim_lt)
    have hm_eq : m = 1 := by omega
    rw [← hd, ← hm, hm_eq]; rfl
  exact ⟨hV_closed, hV_irr, hdim_eq, hdom⟩

private lemma bivariate_irreducible_zariskiDenseIn_of_infinite {p : MvPolynomial (Fin 2) ℂ}
    (hP_irr : Irreducible (bivariateEquiv p)) (hP_deg : 0 < (bivariateEquiv p).natDegree)
    {S : Set (Fin 2 → ℂ)} (hSV : S ⊆ {z | MvPolynomial.eval z p = 0}) (hS_inf : S.Infinite) :
    ZariskiDenseIn S {z | MvPolynomial.eval z p = 0} := by
  let P := bivariateEquiv p; let R := Polynomial ℂ; let K₀ := FractionRing R
  have hP_prim : P.IsPrimitive := isPrimitive_of_irreducible_natDegree_pos hP_irr hP_deg
  have hP_prime : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.1 hP_irr
  have hP_K_irr : Irreducible (P.map (algebraMap R K₀)) :=
    (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hP_prim).1 hP_irr
  rw [zariskiDenseIn_iff]
  refine ⟨hSV, fun q hq x hx ↦ ?_⟩
  by_contra hqx_ne
  let Q := bivariateEquiv q
  have hnot_dvd : ¬ P ∣ Q := fun ⟨r, hr⟩ ↦ by
    have hqr : q = p * bivariateEquiv.symm r := bivariateEquiv.injective (by simpa [Q, P] using hr)
    exact hqx_ne (by rw [hqr, map_mul, hx, zero_mul])
  have hnot_dvd_K : ¬ P.map (algebraMap R K₀) ∣ Q.map (algebraMap R K₀) := by
    rintro ⟨G, hG⟩
    obtain ⟨c, H, hc0, hH⟩ := exists_clear_denom_poly_domain (R := R) (K₀ := K₀) G
    have hmul : Polynomial.C c * Q = P * H :=
      Polynomial.map_injective _ (IsFractionRing.injective R K₀)
        (by simp only [Polynomial.map_mul, Polynomial.map_C, hH]; rw [hG]; ring)
    have hnot_C : ¬ P ∣ Polynomial.C c := fun hd ↦ by
      have hdeg := Polynomial.natDegree_le_of_dvd hd (Polynomial.C_ne_zero.2 hc0)
      rw [Polynomial.natDegree_C] at hdeg; exact absurd hdeg (not_le_of_gt hP_deg)
    rcases hP_prime.dvd_or_dvd ⟨H, hmul⟩ with h1 | h2
    · exact hnot_C h1
    · exact hnot_dvd h2
  have : IsBezout (Polynomial K₀) :=
    @IsBezout.of_isPrincipalIdealRing _ _
      (@EuclideanDomain.instIsPrincipalIdealRing _ Polynomial.instEuclideanDomain)
  obtain ⟨A_K, B_K, hAB⟩ := hP_K_irr.coprime_iff_not_dvd.2 hnot_dvd_K
  obtain ⟨c₁, A, hc₁0, hA⟩ := exists_clear_denom_poly_domain (R := R) (K₀ := K₀) A_K
  obtain ⟨c₂, B, hc₂0, hB⟩ := exists_clear_denom_poly_domain (R := R) (K₀ := K₀) B_K
  have hbez : (Polynomial.C c₂ * A) * P + (Polynomial.C c₁ * B) * Q = Polynomial.C (c₁ * c₂) := by
    apply Polynomial.map_injective _ (IsFractionRing.injective R K₀)
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hA, hB]
    rw [map_mul (algebraMap R K₀), Polynomial.C_mul]
    linear_combination Polynomial.C (algebraMap R K₀ c₁) * Polynomial.C (algebraMap R K₀ c₂) * hAB
  let d : Polynomial ℂ := c₁ * c₂
  have hS_d0 : ∀ z ∈ S, d.IsRoot (z 0) := fun z hz ↦ by
    have hmap := congrArg (fun f : Polynomial (Polynomial ℂ) ↦
      (f.map (Polynomial.evalRingHom (z 0))).eval (z 1)) hbez
    have hpz : ((P.map (Polynomial.evalRingHom (z 0))).eval (z 1)) = 0 := by
      simpa [P, eval_bivariateEquiv] using hSV hz
    have hqz : ((Q.map (Polynomial.evalRingHom (z 0))).eval (z 1)) = 0 := by
      simpa [Q, eval_bivariateEquiv] using hq z hz
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, hpz, hqz, mul_zero, add_zero] at hmap
    exact hmap.symm
  have hfib_fin : ∀ z₀ : ℂ, {z : Fin 2 → ℂ | z ∈ S ∧ z 0 = z₀}.Finite := fun z₀ ↦ by
    have hPz₀ : P.map (Polynomial.evalRingHom z₀) ≠ 0 := fun hzero ↦ by
      have hdvd : ∀ i : ℕ, Polynomial.X - Polynomial.C z₀ ∣ P.coeff i := fun i ↦
        Polynomial.dvd_iff_isRoot.2 (by
          simpa using congrArg (fun f : Polynomial ℂ ↦ f.coeff i) hzero)
      have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit
        (hP_prim _ ((Polynomial.C_dvd_iff_dvd_coeff _ _).2 hdvd))
      rw [Polynomial.natDegree_X_sub_C] at hdeg0; omega
    refine ((Polynomial.finite_setOfPred_isRoot hPz₀).image fun w : ℂ ↦ ![z₀, w]).subset
      fun z ⟨hzS, hz0⟩ ↦ ⟨z 1, ?_, by ext i; fin_cases i <;> simp [hz0]⟩
    have hpz : MvPolynomial.eval z p = 0 := hSV hzS
    rw [eval_bivariateEquiv, hz0] at hpz; exact hpz
  have hS_eq : S = ⋃ z₀ ∈ {z₀ : ℂ | d.IsRoot z₀}, {z : Fin 2 → ℂ | z ∈ S ∧ z 0 = z₀} := by
    ext z; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨fun hz ↦ ⟨z 0, hS_d0 z hz, hz, rfl⟩, fun ⟨_, _, hz, _⟩ ↦ hz⟩
  exact hS_inf (hS_eq ▸ (Polynomial.finite_setOfPred_isRoot (mul_ne_zero hc₁0 hc₂0)).biUnion
    fun z₀ _ ↦ hfib_fin z₀)

private lemma bivariate_projDegree_eq_two {p : MvPolynomial (Fin 2) ℂ}
    {A B C : Polynomial ℂ} (hp : bivariateEquiv p =
      Polynomial.C A * Polynomial.X ^ 2 + Polynomial.C B * Polynomial.X + Polynomial.C C)
    (hA : A ≠ 0) (hD : B ^ 2 - 4 * A * C ≠ 0)
    (hV_closed : IsAlgebraicVariety {z | MvPolynomial.eval z p = 0})
    (hV_irr : IsIrreducibleVariety {z | MvPolynomial.eval z p = 0})
    (hV_dim : complexDim {z | MvPolynomial.eval z p = 0} = 1)
    (hdom : IsDominantProj {z | MvPolynomial.eval z p = 0} ![0]) :
    projDegree {z | MvPolynomial.eval z p = 0} ![0] = 2 := by
  let V : Set (Fin 2 → ℂ) := {z | MvPolynomial.eval z p = 0}
  rw [isAlgebraicVariety_def] at hV_closed; rw [isIrreducibleVariety_def] at hV_irr
  rw [complexDim_def] at hV_dim; rw [isDominantProj_def,
    show coordProj (![0] : Fin 1 → Fin 2) = fun x i ↦ x ((![0] : Fin 1 → Fin 2) i) from
      funext fun x ↦ coordProj_def _ x] at hdom
  obtain ⟨W, hW_closed, hW_dim, hW_fib⟩ :=
    exists_zariskiClosed_card_fiber_eq_affineProjDegree hV_closed hV_irr hV_dim hdom
  have hW_van_ne : MvPolynomial.vanishingIdeal ℂ W ≠ ⊥ := fun hbot ↦
    proper_zariskiClosed_ne_univ hW_dim <| by
      rw [← isClosed_affineZariski_iff_zariskiClosure.1 hW_closed,
        MvPolynomial.zariskiClosure_apply, hbot, MvPolynomial.zeroLocus_bot, Set.top_eq_univ]
  obtain ⟨D₁, hD₁_mem, hD₁_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_van_ne
  let d₁ : Polynomial ℂ := MvPolynomial.uniqueAlgEquiv ℂ (Fin 1) D₁
  have hd₁_ne : d₁ ≠ 0 := (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).map_ne_zero_iff.2 hD₁_ne
  have hW_sub : ∀ w : ℂ, ![w] ∈ W → d₁.IsRoot w := fun w hw ↦ by
    have hev : MvPolynomial.eval (fun _ : Fin 1 ↦ w) D₁ = 0 := by
      have hev0 : MvPolynomial.eval ![w] D₁ = 0 := by
        simpa [MvPolynomial.aeval_def] using hD₁_mem ![w] hw
      rwa [show (fun _ : Fin 1 ↦ w) = ![w] from funext fun i ↦ by fin_cases i; rfl]
    exact (MvPolynomial.eval₂_const_uniqueAlgEquiv (R := ℂ) (σ := Fin 1) (f := D₁)
      (φ := RingHom.id ℂ) (a := w)).trans hev
  obtain ⟨w₀, hw₀⟩ := (Set.infinite_univ.sdiff
    (Polynomial.finite_setOfPred_isRoot (mul_ne_zero (mul_ne_zero hd₁_ne hA) hD))).nonempty
  have hw₀_bad : d₁.eval w₀ ≠ 0 ∧ A.eval w₀ ≠ 0 ∧ (B ^ 2 - 4 * A * C).eval w₀ ≠ 0 := by
    have h := hw₀.2
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, Polynomial.eval_mul, mul_eq_zero, not_or] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  obtain ⟨_, hfib_card⟩ := hW_fib ![w₀] fun hw ↦ hw₀_bad.1 (hW_sub w₀ hw)
  let a := A.eval w₀; let b := B.eval w₀; let c := C.eval w₀
  have ha0 : a ≠ 0 := hw₀_bad.2.1
  have hdisc : b ^ 2 - 4 * a * c ≠ 0 := by simpa [a, b, c] using hw₀_bad.2.2
  have hquad_deg : (Polynomial.X ^ 2 - Polynomial.C (b ^ 2 - 4 * a * c)).degree ≠ 0 :=
    degree_ne_zero_of_natDegree_pos (by rw [Polynomial.natDegree_X_pow_sub_C]; norm_num)
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_root _ hquad_deg
  have hs2 : s ^ 2 = b ^ 2 - 4 * a * c := by simpa [sub_eq_zero] using hs
  have hs0 : s ≠ 0 := fun h0 ↦ hdisc (by rw [← hs2, h0, zero_pow two_ne_zero])
  let r₁ := (-b + s) / (2 * a); let r₂ := (-b - s) / (2 * a)
  have hr_ne : r₁ ≠ r₂ := fun heq ↦
    hs0 (by linear_combination ((div_left_inj₀ (mul_ne_zero two_ne_zero ha0)).1 heq) / 2)
  have hev_eq : ∀ w : ℂ, ![w₀, w] ∈ V ↔ a * w ^ 2 + b * w + c = 0 := fun w ↦ by
    simp [V, eval_bivariateEquiv, hp, a, b, c]
  have hquad_iff : ∀ w : ℂ, a * w ^ 2 + b * w + c = 0 ↔ w = r₁ ∨ w = r₂ := fun w ↦ by
    have hid : 4 * a * (a * w ^ 2 + b * w + c) = (2 * a * w + b - s) * (2 * a * w + b + s) := by
      linear_combination hs2
    constructor
    · intro hw
      rcases mul_eq_zero.1 (by rw [← hid, hw, mul_zero]) with h | h
      · left; exact (eq_div_iff (mul_ne_zero two_ne_zero ha0)).2 (by linear_combination h)
      · right; exact (eq_div_iff (mul_ne_zero two_ne_zero ha0)).2 (by linear_combination h)
    · rintro (rfl | rfl)
      · apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) ha0)
        rw [mul_zero, hid]; simp only [r₁]; field_simp; ring
      · apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) ha0)
        rw [mul_zero, hid]; simp only [r₂]; field_simp; ring
  let φ : Bool ≃ {x : Fin 2 → ℂ // x ∈ V ∧ (fun i ↦ x ((![0] : Fin 1 → Fin 2) i)) = ![w₀]} :=
    { toFun := fun t ↦ ⟨![w₀, if t then r₁ else r₂],
        (hev_eq _).2 ((hquad_iff _).2 (by cases t <;> simp)),
        funext fun i ↦ by fin_cases i; simp⟩
      invFun := fun x ↦ decide (x.1 1 = r₁)
      left_inv := fun t ↦ by cases t <;> simp [hr_ne.symm]
      right_inv := fun ⟨x, hxV, hx0⟩ ↦ Subtype.ext <| by
        have hx0' : x 0 = w₀ := congrFun hx0 0
        have hx_vec : x = ![w₀, x 1] := funext fun i ↦ by fin_cases i <;> simp [hx0']
        rcases (hquad_iff (x 1)).1 ((hev_eq (x 1)).1 (hx_vec ▸ hxV)) with hr | hr
        · ext i; fin_cases i <;> simp [hx0', hr]
        · ext i; fin_cases i <;> simp [hx0', hr, hr_ne.symm] }
  rw [projDegree_def, ← hfib_card]
  exact (Nat.card_congr φ.symm).trans (by rw [Nat.card_eq_fintype_card, Fintype.card_bool])

private lemma irreducible_linear_bivariate {A B : Polynomial ℂ} (hA : A ≠ 0)
    (hcop : ∀ q : Polynomial ℂ, q ∣ A → q ∣ B → IsUnit q) :
    Irreducible (Polynomial.C A * Polynomial.X + Polynomial.C B) := by
  let P := Polynomial.C A * Polynomial.X + Polynomial.C B
  have hdeg1 : P.natDegree = 1 := by
    have hlt : (Polynomial.C B).natDegree < (Polynomial.C A * Polynomial.X).natDegree := by
      rw [Polynomial.natDegree_C, Polynomial.natDegree_C_mul_X _ hA]; exact zero_lt_one
    rw [show P = Polynomial.C A * Polynomial.X + Polynomial.C B from rfl,
      Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_C_mul_X _ hA]
  have hP0 : P ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hdeg1; omega
  have hPu : ¬ IsUnit P := fun hu ↦ by
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu; rw [hdeg1] at h0; exact one_ne_zero h0
  refine ⟨hPu, fun U V hUV ↦ ?_⟩
  have hU0 : U ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hUV; exact hP0 hUV
  have hV0 : V ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hUV; exact hP0 hUV
  have hdeg_sum := Polynomial.natDegree_mul hU0 hV0; rw [← hUV, hdeg1] at hdeg_sum
  have hdvd : ∀ c : Polynomial ℂ, Polynomial.C c ∣ P → IsUnit c := fun c ⟨G, hG⟩ ↦
    hcop c ⟨G.coeff 1, by simpa [P] using congrArg (fun f : Polynomial _ ↦ f.coeff 1) hG⟩
      ⟨G.coeff 0, by simpa [P] using congrArg (fun f : Polynomial _ ↦ f.coeff 0) hG⟩
  rcases (by omega : U.natDegree = 0 ∨ V.natDegree = 0) with hU | hV
  · left; rw [Polynomial.eq_C_of_natDegree_eq_zero hU]
    exact (hdvd (U.coeff 0) ⟨V, by rw [← Polynomial.eq_C_of_natDegree_eq_zero hU]; exact hUV⟩).map _
  · right; rw [Polynomial.eq_C_of_natDegree_eq_zero hV]
    exact (hdvd (V.coeff 0) ⟨U, by
      rw [← Polynomial.eq_C_of_natDegree_eq_zero hV, mul_comm]; exact hUV⟩).map _

private lemma irreducible_quadratic_bivariate {A B C : Polynomial ℂ} (hA : A ≠ 0)
    (hcop : ∀ q : Polynomial ℂ, q ∣ A → q ∣ B → q ∣ C → IsUnit q)
    (hdisc : ¬ ∃ h : Polynomial ℂ, B ^ 2 - 4 * A * C = h ^ 2) :
    Irreducible (Polynomial.C A * Polynomial.X ^ 2 + Polynomial.C B * Polynomial.X +
      Polynomial.C C) := by
  let P := Polynomial.C A * Polynomial.X ^ 2 + Polynomial.C B * Polynomial.X + Polynomial.C C
  have hP_deg2 : P.natDegree = 2 := by
    have h1 : (Polynomial.C A * Polynomial.X ^ 2).natDegree = 2 :=
      Polynomial.natDegree_C_mul_X_pow 2 A hA
    have h2 : (Polynomial.C B * Polynomial.X + Polynomial.C C).natDegree ≤ 1 := by compute_degree!
    rw [show P =
        Polynomial.C A * Polynomial.X ^ 2 + (Polynomial.C B * Polynomial.X + Polynomial.C C)
      from add_assoc _ _ _, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), h1]
  have hP0 : P ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hP_deg2; omega
  have hPu : ¬ IsUnit P := fun hu ↦ by
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu; rw [hP_deg2] at h0; norm_num at h0
  refine ⟨hPu, fun U V hUV ↦ ?_⟩
  have hU0 : U ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hUV; exact hP0 hUV
  have hV0 : V ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hUV; exact hP0 hUV
  have hdeg_sum := Polynomial.natDegree_mul hU0 hV0; rw [← hUV, hP_deg2] at hdeg_sum
  have hdvd : ∀ c : Polynomial ℂ, Polynomial.C c ∣ P → IsUnit c := fun c ⟨G, hG⟩ ↦
    hcop c ⟨G.coeff 2, by simpa [P] using congrArg (fun f : Polynomial _ ↦ f.coeff 2) hG⟩
      ⟨G.coeff 1, by simpa [P] using congrArg (fun f : Polynomial _ ↦ f.coeff 1) hG⟩
      ⟨G.coeff 0, by simpa [P] using congrArg (fun f : Polynomial _ ↦ f.coeff 0) hG⟩
  rcases (by omega : U.natDegree = 0 ∨ V.natDegree = 0 ∨ (U.natDegree = 1 ∧ V.natDegree = 1)) with
    hU | hV | ⟨hU1, hV1⟩
  · left; rw [Polynomial.eq_C_of_natDegree_eq_zero hU]
    exact (hdvd (U.coeff 0) ⟨V, by rw [← Polynomial.eq_C_of_natDegree_eq_zero hU]; exact hUV⟩).map _
  · right; rw [Polynomial.eq_C_of_natDegree_eq_zero hV]
    exact (hdvd (V.coeff 0) ⟨U, by
      rw [← Polynomial.eq_C_of_natDegree_eq_zero hV, mul_comm]; exact hUV⟩).map _
  · exfalso
    have hU_eq := Polynomial.eq_X_add_C_of_natDegree_le_one (p := U) (by omega)
    have hV_eq := Polynomial.eq_X_add_C_of_natDegree_le_one (p := V) (by omega)
    have hP_std : P = Polynomial.C (U.coeff 1 * V.coeff 1) * Polynomial.X ^ 2 +
        Polynomial.C (U.coeff 1 * V.coeff 0 + U.coeff 0 * V.coeff 1) * Polynomial.X +
        Polynomial.C (U.coeff 0 * V.coeff 0) := by
      calc P = U * V := hUV
        _ = (Polynomial.C (U.coeff 1) * Polynomial.X + Polynomial.C (U.coeff 0)) *
              (Polynomial.C (V.coeff 1) * Polynomial.X + Polynomial.C (V.coeff 0)) := by
            rw [← hU_eq, ← hV_eq]
        _ = _ := by simp only [map_mul, map_add]; ring
    have hA_eq : A = U.coeff 1 * V.coeff 1 := by
      simpa [P, mul_assoc] using congrArg (fun f : Polynomial (Polynomial ℂ) ↦ f.coeff 2) hP_std
    have hB_eq : B = U.coeff 1 * V.coeff 0 + U.coeff 0 * V.coeff 1 := by
      simpa [P, mul_assoc] using congrArg (fun f : Polynomial (Polynomial ℂ) ↦ f.coeff 1) hP_std
    have hC_eq : C = U.coeff 0 * V.coeff 0 := by
      simpa [P, mul_assoc] using congrArg (fun f : Polynomial (Polynomial ℂ) ↦ f.coeff 0) hP_std
    refine hdisc ⟨U.coeff 1 * V.coeff 0 - U.coeff 0 * V.coeff 1, ?_⟩
    rw [hA_eq, hB_eq, hC_eq]; ring

private lemma coprime_of_monomial_eval_zero_ne {c : ℂ} (hc : c ≠ 0) (k : ℕ)
    {B : Polynomial ℂ} (hB0 : B.eval 0 ≠ 0) :
    ∀ q : Polynomial ℂ, q ∣ Polynomial.C c * Polynomial.X ^ k → q ∣ B → IsUnit q := by
  intro q hqA hqB; by_contra hnu
  have hq0 : q ≠ 0 := fun h0 ↦ by
    rw [h0, zero_dvd_iff] at hqB; exact hB0 (by rw [hqB, Polynomial.eval_zero])
  have hq_deg : q.degree ≠ 0 := fun hd0 ↦ by
    have hd := Polynomial.natDegree_eq_zero_iff_degree_le_zero.2 hd0.le
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd] at hnu
    have hq0' : q.coeff 0 ≠ 0 := fun h0 ↦
      hq0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hd, h0, map_zero])
    exact hnu (IsUnit.map Polynomial.C (Ne.isUnit hq0'))
  obtain ⟨z₀, hz₀⟩ := IsAlgClosed.exists_root q hq_deg
  obtain ⟨g₁, hg₁⟩ := hqA
  have hzA : (Polynomial.C c * Polynomial.X ^ k).eval z₀ = 0 := by
    rw [hg₁, Polynomial.eval_mul, hz₀, zero_mul]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    mul_eq_zero, pow_eq_zero_iff'] at hzA
  rcases hzA with hc0 | ⟨rfl, _⟩
  · exact hc hc0
  · obtain ⟨g₂, hg₂⟩ := hqB; exact hB0 (by rw [hg₂, Polynomial.eval_mul, hz₀, zero_mul])

private lemma not_isSquare_of_exists_simple_root {P : Polynomial ℂ}
    (hr : ∃ r : ℂ, P.eval r = 0 ∧ (Polynomial.derivative P).eval r ≠ 0) :
    ¬ ∃ h : Polynomial ℂ, P = h ^ 2 := by
  rintro ⟨h, rfl⟩; obtain ⟨r, hr0, hrd⟩ := hr
  have hh : h.eval r = 0 := sq_eq_zero_iff.1 (by simpa using hr0)
  have hd : Polynomial.derivative (h ^ 2) = 2 * h * Polynomial.derivative h := by
    rw [pow_two, Polynomial.derivative_mul]; ring
  exact hrd (by simp [hd, hh])

private lemma not_isSquare_symm_quad_prod {a b : ℂ} (hab : a ≠ b) (ha4 : a ^ 2 ≠ 4) :
    ¬ ∃ h : Polynomial ℂ, (Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + 1) *
      (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + 1) = h ^ 2 := by
  let Q : Polynomial ℂ := Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + 1
  have hQ2 : Q.coeff 2 = 1 := by simp [Q, Polynomial.coeff_one]
  have hQ_pos : 0 < Q.natDegree := lt_of_lt_of_le (by norm_num : 0 < 2)
    (Polynomial.le_natDegree_of_ne_zero (by rw [hQ2]; exact one_ne_zero))
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root Q (degree_ne_zero_of_natDegree_pos hQ_pos)
  have hr_eq : r ^ 2 + a * r + 1 = 0 := by simpa [Q] using hr
  refine not_isSquare_of_exists_simple_root ⟨r, by simp [hr_eq], ?_⟩
  rw [Polynomial.derivative_mul]
  have hRr : (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + 1 : Polynomial ℂ).eval r =
      (b - a) * r := by
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_one]
    linear_combination hr_eq
  have hdQ : (Polynomial.derivative Q).eval r = 2 * r + a := by
    dsimp only [Q]
    rw [Polynomial.derivative_add, Polynomial.derivative_add, Polynomial.derivative_X_pow,
      Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.derivative_X, mul_one, Polynomial.derivative_one, add_zero]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X]
    ring
  have hQ0 : Q.eval r = 0 := hr
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, hQ0, zero_mul, add_zero,
    hdQ, hRr]
  intro hprod
  rcases mul_eq_zero.1 hprod with h2 | hrest
  · exact ha4 (by linear_combination -4 * hr_eq + (2 * r + a) * h2)
  · rcases mul_eq_zero.1 hrest with hba | hr0
    · exact hab (sub_eq_zero.1 hba).symm
    · simp [hr0] at hr_eq

private lemma add_inv_eq_two_re_of_mem_unitCircle {z : ℂ} (hz : z ∈ unitCircle) :
    z + z⁻¹ = ((2 * z.re : ℝ) : ℂ) := by
  rw [← star_eq_inv_of_mem_unitCircle hz, Complex.add_conj]

private lemma abs_re_le_one_of_mem_unitCircle {z : ℂ} (hz : z ∈ unitCircle) : |z.re| ≤ 1 := by
  simpa [mem_unitCircle_iff.1 hz] using Complex.abs_re_le_norm z

private noncomputable def symmQuadPoly (s c : ℂ) : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 +
    MvPolynomial.C s * (MvPolynomial.X 0 ^ 2 + MvPolynomial.C c * MvPolynomial.X 0 + 1) *
      MvPolynomial.X 1 + MvPolynomial.X 0

private lemma symmQuadCurve_props {s c : ℝ} (hs : s = 1 ∨ s = -1) (hc2 : (c - 2) ^ 2 ≠ 4) :
    let p := symmQuadPoly (s : ℂ) (c : ℂ)
    let V : Set (Fin 2 → ℂ) := {z | MvPolynomial.eval z p = 0}
    Irreducible (bivariateEquiv p) ∧ 0 < (bivariateEquiv p).natDegree ∧
      IsAlgebraicVariety V ∧ IsIrreducibleVariety V ∧ complexDim V = 1 ∧
      IsDominantProj V ![0] ∧ projDegree V ![0] = 2 ∧
      starSet V = V ∩ nonzeroTorus 2 ∧ (V ∩ nonzeroTorus 2).Nonempty ∧
      (∀ z ∈ V ∩ unitTorus 2, 2 * (z 1).re + s * (2 * (z 0).re + c) = 0) := by
  intro p V
  let A : Polynomial ℂ := Polynomial.C 1 * Polynomial.X ^ 1
  let B : Polynomial ℂ := Polynomial.C (s : ℂ) * (Polynomial.X ^ 2 + Polynomial.C (c : ℂ) *
    Polynomial.X + 1)
  let C : Polynomial ℂ := Polynomial.X
  have hp_bi : bivariateEquiv p =
      Polynomial.C A * Polynomial.X ^ 2 + Polynomial.C B * Polynomial.X + Polynomial.C C := by
    simp only [p, symmQuadPoly, A, B, C, map_add, map_mul, map_pow, map_one,
      bivariateEquiv_X_zero, bivariateEquiv_X_one, bivariateEquiv_C]
    ring
  have hs_ne : (s : ℂ) ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hs2 : (s : ℂ) ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hdisc_eq : B ^ 2 - 4 * A * C =
      (Polynomial.X ^ 2 + Polynomial.C ((c : ℂ) - 2) * Polynomial.X + 1) *
        (Polynomial.X ^ 2 + Polynomial.C ((c : ℂ) + 2) * Polynomial.X + 1) := by
    simp only [A, B, C, map_sub, map_add, map_ofNat, map_one]
    calc (Polynomial.C (s : ℂ) * (Polynomial.X ^ 2 + Polynomial.C (c : ℂ) * Polynomial.X + 1)) ^ 2 -
          4 * (Polynomial.C 1 * Polynomial.X ^ 1) * Polynomial.X
        = Polynomial.C ((s : ℂ) ^ 2) * (Polynomial.X ^ 2 + Polynomial.C (c : ℂ) *
            Polynomial.X + 1) ^ 2 - 4 * Polynomial.X ^ 2 := by
            rw [map_pow, Polynomial.C_1, one_mul]; ring
      _ = _ := by rw [hs2, map_one]; ring
  have hndisc : ¬ ∃ h : Polynomial ℂ, B ^ 2 - 4 * A * C = h ^ 2 := by
    rw [hdisc_eq]
    refine not_isSquare_symm_quad_prod (fun h ↦ by
      have : (2 : ℂ) = -2 := by linear_combination -h
      norm_num at this) (by
      intro h4; exact hc2 (Complex.ofReal_injective (by push_cast; exact h4)))
  have hp_irr : Irreducible (bivariateEquiv p) := by
    rw [hp_bi]
    refine irreducible_quadratic_bivariate (by simp [A])
      (fun q hqA hqB _ ↦ coprime_of_monomial_eval_zero_ne one_ne_zero 1
        (by simp [B, hs_ne]) q hqA hqB) hndisc
  have hp_deg : 0 < (bivariateEquiv p).natDegree := by
    rw [hp_bi]
    have h1 : (Polynomial.C A * Polynomial.X ^ 2).natDegree = 2 :=
      Polynomial.natDegree_C_mul_X_pow 2 A (by simp [A])
    have h2 : (Polynomial.C B * Polynomial.X + Polynomial.C C).natDegree ≤ 1 := by compute_degree!
    rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), h1]; omega
  obtain ⟨hV_cl, hV_irr, hV_dim, hV_dom⟩ := bivariate_irreducible_curve_props hp_irr hp_deg
  have hdisc_ne : B ^ 2 - 4 * A * C ≠ 0 := fun h0 ↦ by
    have := congrArg (Polynomial.eval 0) (h0.symm.trans hdisc_eq); simp at this
  have hdeg2 : projDegree V ![0] = 2 :=
    bivariate_projDegree_eq_two hp_bi (by simp [A]) hdisc_ne hV_cl hV_irr hV_dim hV_dom
  have hstar_eq : starSet V = V ∩ nonzeroTorus 2 := by
    ext z; rw [mem_starSet_iff, Set.mem_inter_iff]
    suffices h : ∀ w ∈ nonzeroTorus 2, starTuple w ∈ V ↔ w ∈ V from
      ⟨fun ⟨hz0, hzS⟩ ↦ ⟨(h z hz0).1 hzS, hz0⟩, fun ⟨hzV, hz0⟩ ↦ ⟨hz0, (h z hz0).2 hzV⟩⟩
    intro w hw
    have hw0 := mem_nonzeroTorus_iff.1 hw 0; have hw1 := mem_nonzeroTorus_iff.1 hw 1
    have hcs : starRingEnd ℂ (s : ℂ) = s := by simp
    have hcc : starRingEnd ℂ (c : ℂ) = c := by simp
    have hrel : starRingEnd ℂ (w 0 ^ 2 * w 1 ^ 2) * MvPolynomial.eval (starTuple w) p =
        starRingEnd ℂ (MvPolynomial.eval w p) := by
      simp only [p, symmQuadPoly, map_add, map_mul, map_pow, map_one, MvPolynomial.eval_X,
        MvPolynomial.eval_C, starTuple_apply, hcs, hcc]
      field_simp [(map_ne_zero (starRingEnd ℂ)).2 hw0, (map_ne_zero (starRingEnd ℂ)).2 hw1]; ring
    have hmul0 := (map_ne_zero (starRingEnd ℂ)).2
      (mul_ne_zero (pow_ne_zero 2 hw0) (pow_ne_zero 2 hw1))
    have hiff := map_eq_zero (starRingEnd ℂ) (a := MvPolynomial.eval w p)
    change MvPolynomial.eval (starTuple w) p = 0 ↔ MvPolynomial.eval w p = 0
    rw [← hiff, ← hrel, mul_eq_zero, or_iff_right hmul0]
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_root
    (Polynomial.X ^ 2 + Polynomial.C ((s : ℂ) * ((c : ℂ) + 2)) * Polynomial.X + 1 : Polynomial ℂ)
    (degree_ne_zero_of_natDegree_pos (by
      have hd : (Polynomial.X ^ 2 + Polynomial.C ((s : ℂ) * ((c : ℂ) + 2)) *
        Polynomial.X + 1 : Polynomial ℂ).natDegree = 2 := by compute_degree!
      omega))
  have hw0 : w ≠ 0 := fun h0 ↦ by simp [h0] at hw
  have hne : (V ∩ nonzeroTorus 2).Nonempty := ⟨![1, w], by
    refine ⟨?_, ?_⟩
    · dsimp only [V, p, symmQuadPoly]
      simp only [map_add, map_mul, map_pow, map_one, MvPolynomial.eval_X, MvPolynomial.eval_C]
      have hw' : w ^ 2 + (s : ℂ) * ((c : ℂ) + 2) * w + 1 = 0 := by simpa using hw
      change (1 : ℂ) * w ^ 2 + (s : ℂ) * ((1 : ℂ) ^ 2 + (c : ℂ) * 1 + 1) * w + 1 = 0
      linear_combination hw'
    · rw [mem_nonzeroTorus_iff]; intro i; fin_cases i <;> simp [hw0]⟩
  have hre : ∀ z ∈ V ∩ unitTorus 2, 2 * (z 1).re + s * (2 * (z 0).re + c) = 0 := by
    rintro z ⟨hzV, hzT⟩
    have hzT' := mem_unitTorus_iff.1 hzT
    have hz0 := ne_zero_of_mem_unitCircle (hzT' 0); have hz1 := ne_zero_of_mem_unitCircle (hzT' 1)
    have hsum : (z 1 + (z 1)⁻¹) + (s : ℂ) * ((z 0 + (z 0)⁻¹) + c) = 0 := by
      apply mul_left_cancel₀ (mul_ne_zero hz0 hz1)
      have hzv : MvPolynomial.eval z p = 0 := hzV
      simp only [p, symmQuadPoly, map_add, map_mul, map_pow, map_one, MvPolynomial.eval_X,
        MvPolynomial.eval_C] at hzv
      calc z 0 * z 1 * ((z 1 + (z 1)⁻¹) + (s : ℂ) * ((z 0 + (z 0)⁻¹) + c))
          = z 0 * z 1 ^ 2 + (s : ℂ) * (z 0 ^ 2 + c * z 0 + 1) * z 1 + z 0 := by
            field_simp [hz0, hz1]; ring
        _ = 0 := hzv
        _ = z 0 * z 1 * 0 := (mul_zero _).symm
    rw [add_inv_eq_two_re_of_mem_unitCircle (hzT' 1),
      add_inv_eq_two_re_of_mem_unitCircle (hzT' 0)] at hsum
    have hre' := congrArg Complex.re hsum; simpa using hre'
  exact ⟨hp_irr, hp_deg, hV_cl, hV_irr, hV_dim, hV_dom, hdeg2, hstar_eq, hne, hre⟩

/-! ### Counterexample to Unrepaired Proposition 1.5(1) and Sharpness Witness for Part 2 -/

/-- Counterexample to the unrepaired `V̄ = V⁻¹` / `V = V*` claim in Proposition 1.5 (Part 1):
`V = {(z₀, z₁) ∈ ℂ² | (2 - z₀) z₁ = 2 z₀ - 1}` is an irreducible curve with `V ∩ 𝕊₁²` Zariski
dense in `V`, yet `(1/2, 0) ∈ V ∩ V̄` has `z₁ = 0`, so `V̄ ≠ V⁻¹` and `V* ≠ V`
(`tori.tex`, Proposition 1.5). -/
theorem prop_1_5_part1_unrepaired_counterexample :
    let V : Set (Fin 2 → ℂ) := {z | (2 - z 0) * z 1 = 2 * z 0 - 1}
    IsAlgebraicVariety V ∧ IsIrreducibleVariety V ∧ complexDim V = 1 ∧
      ZariskiDenseIn (V ∩ unitTorus 2) V ∧ conjSet V ≠ invSet V ∧ starSet V ≠ V := by
  intro V
  let p : MvPolynomial (Fin 2) ℂ :=
    (2 - MvPolynomial.X 0) * MvPolynomial.X 1 - (2 * MvPolynomial.X 0 - 1)
  have hV_eq : V = {z | MvPolynomial.eval z p = 0} := by ext z; simp [V, p, sub_eq_zero]
  have hp_bi : bivariateEquiv p =
      Polynomial.C (2 - Polynomial.X) * Polynomial.X + Polynomial.C (1 - 2 * Polynomial.X) := by
    simp only [p, map_sub, map_mul, map_ofNat, map_one, bivariateEquiv_X_zero, bivariateEquiv_X_one,
      map_sub (Polynomial.C), map_mul (Polynomial.C), map_one (Polynomial.C)]
    ring
  have hA_ne : (2 - Polynomial.X : Polynomial ℂ) ≠ 0 := fun h0 ↦ by
    have := congrArg (Polynomial.eval 0) h0; simp at this
  have hp_irr : Irreducible (bivariateEquiv p) := by
    rw [hp_bi]
    refine irreducible_linear_bivariate hA_ne fun q hqA hqB ↦ ?_
    have h3 : q ∣ Polynomial.C (3 : ℂ) := by
      have hcomb : Polynomial.C (3 : ℂ) = 2 * (2 - Polynomial.X) - (1 - 2 * Polynomial.X) := by
        simp only [map_ofNat]; ring
      rw [hcomb]; exact dvd_sub (dvd_mul_of_dvd_right hqA 2) hqB
    exact isUnit_of_dvd_unit h3 (IsUnit.map Polynomial.C (Ne.isUnit (by norm_num)))
  have hp_deg : 0 < (bivariateEquiv p).natDegree := by
    rw [hp_bi]
    have hlt : (Polynomial.C (1 - 2 * Polynomial.X : Polynomial ℂ)).natDegree <
        (Polynomial.C (2 - Polynomial.X : Polynomial ℂ) * Polynomial.X).natDegree := by
      rw [Polynomial.natDegree_C, Polynomial.natDegree_C_mul_X _ hA_ne]; exact zero_lt_one
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt,
      Polynomial.natDegree_C_mul_X _ hA_ne]; exact zero_lt_one
  obtain ⟨hV_cl, hV_irr, hV_dim, _⟩ := bivariate_irreducible_curve_props hp_irr hp_deg
  rw [← hV_eq] at hV_cl hV_irr hV_dim
  let f : ℂ → (Fin 2 → ℂ) := fun z₀ ↦ ![z₀, (2 * z₀ - 1) / (2 - z₀)]
  have hsub : f '' unitCircle ⊆ V ∩ unitTorus 2 := by
    rintro _ ⟨z₀, hz₀, rfl⟩
    have h2nz : 2 - z₀ ≠ 0 := fun h0 ↦ by
      have h1 : ‖z₀‖ = 1 := mem_unitCircle_iff.1 hz₀
      rw [show z₀ = 2 by linear_combination -h0] at h1; norm_num at h1
    refine ⟨by dsimp only [V, f]; simp [mul_div_cancel₀ _ h2nz], ?_⟩
    rw [mem_unitTorus_iff]; intro i; fin_cases i
    · exact hz₀
    · change (2 * z₀ - 1) / (2 - z₀) ∈ unitCircle
      rw [mem_unitCircle_iff, norm_div]
      have hid : z₀ * starRingEnd ℂ (2 - z₀) = 2 * z₀ - 1 := by
        rw [map_sub, map_ofNat, star_eq_inv_of_mem_unitCircle hz₀]
        field_simp [ne_zero_of_mem_unitCircle hz₀]
      have hnorm : ‖2 * z₀ - 1‖ = ‖2 - z₀‖ := by
        calc ‖2 * z₀ - 1‖ = ‖z₀ * starRingEnd ℂ (2 - z₀)‖ := by rw [hid]
          _ = ‖2 - z₀‖ := by rw [norm_mul, mem_unitCircle_iff.1 hz₀, one_mul, Complex.norm_conj]
      rw [hnorm, div_self (norm_ne_zero_iff.2 h2nz)]
  have hzd : ZariskiDenseIn (V ∩ unitTorus 2) V := by
    rw [hV_eq]; refine bivariate_irreducible_zariskiDenseIn_of_infinite hp_irr hp_deg
      (hV_eq ▸ Set.inter_subset_left) ?_
    exact (infinite_unitCircle.image (f := f) (fun z₁ _ z₂ _ heq ↦ congrFun heq 0)).mono
      (hV_eq ▸ hsub)
  let w : Fin 2 → ℂ := ![1 / 2, 0]
  have hwV : w ∈ V := by simp [V, w]
  have hw_conj : w ∈ conjSet V := by
    rw [mem_conjSet_iff]
    have hcw : conjTuple w = w := by ext i; fin_cases i <;> simp [w, map_ofNat]
    rwa [hcw]
  have hw_nzt : w ∉ nonzeroTorus 2 := fun h ↦ by simpa [w] using mem_nonzeroTorus_iff.1 h 1
  refine ⟨hV_cl, hV_irr, hV_dim, hzd, fun h ↦ hw_nzt ?_, fun h ↦ hw_nzt ?_⟩
  · exact (mem_invSet_iff.1 (h ▸ hw_conj)).1
  · exact (mem_starSet_iff.1 (h.symm ▸ hwV)).1

/-- Sharpness witness for the `(V ∩ (ℂˣ)^n).Nonempty` guard in the torus-trace formulation
`proposition_1_5_part2`: the coordinate line `V = {(z₀, z₁) ∈ ℂ² | z₁ = 0}` is irreducible of
dimension `1` with dominant degree-`1` first projection and `V* = V ∩ (ℂˣ)²` (note `V* = ∅ ≠ V`),
yet `V ∩ 𝕊₁² = ∅` (`tori.tex`, Proposition 1.5). -/
theorem prop_1_5_part2_unrepaired_counterexample :
    let V : Set (Fin 2 → ℂ) := {z | z 1 = 0}
    IsAlgebraicVariety V ∧ IsIrreducibleVariety V ∧ complexDim V = 1 ∧
      IsDominantProj V ![0] ∧ projDegree V ![0] = 1 ∧
      starSet V = V ∩ nonzeroTorus 2 ∧ conjSet (V ∩ nonzeroTorus 2) = invSet V ∧
      V ∩ unitTorus 2 = ∅ ∧ ¬ ZariskiDenseIn (V ∩ unitTorus 2) V := by
  intro V
  let p : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 1
  have hV_eq : V = {z | MvPolynomial.eval z p = 0} := by ext z; simp [V, p]
  have hp_bi : bivariateEquiv p = Polynomial.C 1 * Polynomial.X + Polynomial.C 0 := by
    simp [p, bivariateEquiv_X_one]
  have hp_irr : Irreducible (bivariateEquiv p) := by
    rw [hp_bi]
    exact irreducible_linear_bivariate one_ne_zero fun q hq _ ↦ isUnit_of_dvd_unit hq isUnit_one
  have hp_deg : 0 < (bivariateEquiv p).natDegree := by
    rw [hp_bi, map_zero, add_zero, map_one, one_mul, Polynomial.natDegree_X]; exact zero_lt_one
  obtain ⟨hV_cl, hV_irr, hV_dim, hV_dom⟩ := bivariate_irreducible_curve_props hp_irr hp_deg
  rw [← hV_eq] at hV_cl hV_irr hV_dim hV_dom
  have hdeg1 : projDegree V ![0] = 1 := by
    have hV_cl' := hV_cl; rw [isAlgebraicVariety_def] at hV_cl'
    have hV_irr' := hV_irr; rw [isIrreducibleVariety_def] at hV_irr'
    have hV_dim' := hV_dim; rw [complexDim_def] at hV_dim'
    have hdom' := hV_dom; rw [isDominantProj_def,
      show coordProj (![0] : Fin 1 → Fin 2) = fun x i ↦ x ((![0] : Fin 1 → Fin 2) i) from
        funext fun x ↦ coordProj_def _ x] at hdom'
    obtain ⟨W, _, hW_dim, hW_fib⟩ :=
      exists_zariskiClosed_card_fiber_eq_affineProjDegree hV_cl' hV_irr' hV_dim' hdom'
    obtain ⟨w, hw⟩ := Set.nonempty_compl.2 (proper_zariskiClosed_ne_univ hW_dim)
    obtain ⟨_, hfib_card⟩ := hW_fib w hw
    let _ : Unique {x : Fin 2 → ℂ // x ∈ V ∧ (fun i ↦ x ((![0] : Fin 1 → Fin 2) i)) = w} :=
      { default := ⟨![w 0, 0], rfl, funext fun i ↦ by fin_cases i; simp⟩
        uniq := fun ⟨x, hxV, hx0⟩ ↦ Subtype.ext <| funext fun i ↦ by
          fin_cases i
          · exact congrFun hx0 0
          · exact hxV }
    rw [projDegree_def, ← hfib_card, Nat.card_unique]
  have hV_nz : V ∩ nonzeroTorus 2 = ∅ := Set.eq_empty_of_forall_notMem fun z ⟨hzV, hz0⟩ ↦
    mem_nonzeroTorus_iff.1 hz0 1 hzV
  have hstar_eq : starSet V = V ∩ nonzeroTorus 2 := by
    rw [hV_nz, starSet_def, hV_nz, Set.image_empty]
  have hV_ut : V ∩ unitTorus 2 = ∅ := Set.eq_empty_of_forall_notMem fun z ⟨hzV, hzT⟩ ↦
    mem_nonzeroTorus_iff.1 (unitTorus_subset_nonzeroTorus 2 hzT) 1 hzV
  have hnot_zd : ¬ ZariskiDenseIn (V ∩ unitTorus 2) V := fun hzd ↦ by
    have h1 := (zariskiDenseIn_iff.1 hzd).2 (1 : MvPolynomial (Fin 2) ℂ)
      (fun z hz ↦ by exfalso; rw [hV_ut] at hz; exact hz) ![0, 0] rfl
    simp at h1
  exact ⟨hV_cl, hV_irr, hV_dim, hV_dom, hdeg1, hstar_eq,
    (conjSet_eq_invSet_iff_starSet_eq V).2 hstar_eq, hV_ut, hnot_zd⟩

/-! ### Remark 3.6 -/

/-- Remark 3.6: every real polynomial of odd degree has a real root (`tori.tex`, Remark 3.6). -/
theorem odd_natDegree_exists_real_root (p : Polynomial ℝ) (hodd : Odd p.natDegree) :
    ∃ x : ℝ, p.IsRoot x := by
  let q : Polynomial ℝ := if 0 ≤ p.leadingCoeff then p else -p
  have hq_deg_nat : q.natDegree = p.natDegree := by dsimp only [q]; split_ifs <;> simp
  have hq_deg_pos : 0 < q.degree :=
    Polynomial.natDegree_pos_iff_degree_pos.1 (hq_deg_nat ▸ hodd.pos)
  have hq_lead : 0 ≤ q.leadingCoeff := by
    dsimp only [q]; split_ifs with h
    · exact h
    · rw [Polynomial.leadingCoeff_neg]; linarith
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.1
    ((q.tendsto_atTop_of_leadingCoeff_nonneg hq_deg_pos hq_lead).eventually_ge_atTop 0)
  let qneg := q.comp (-Polynomial.X)
  have hqneg_deg : 0 < qneg.degree := by simpa [qneg] using hq_deg_pos
  have hqneg_lead : qneg.leadingCoeff ≤ 0 := by
    rw [Polynomial.comp_neg_X_leadingCoeff_eq, hq_deg_nat, hodd.neg_one_pow]; linarith
  obtain ⟨A, hA⟩ := Filter.eventually_atTop.1
    ((qneg.tendsto_atBot_of_leadingCoeff_nonpos hqneg_deg hqneg_lead).eventually_le_atBot 0)
  let b : ℝ := max B 1; let a : ℝ := max A 1
  have hb : 0 ≤ q.eval b := hB b (le_max_left _ _)
  have ha : q.eval (-a) ≤ 0 := by simpa [qneg] using hA a (le_max_left _ _)
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc (by linarith [le_max_right B 1, le_max_right A 1] :
    -a ≤ b) q.continuous.continuousOn ⟨ha, hb⟩
  refine ⟨x, ?_⟩
  dsimp only [q] at hx; split_ifs at hx
  · exact hx
  · simpa using hx

/-- Remark 3.6: even-degree real polynomials need not have a real root, witnessed by `X^2 + 1`
(`tori.tex`, Remark 3.6). -/
theorem even_natDegree_no_real_root_witness :
    let p : Polynomial ℝ := Polynomial.X ^ 2 + 1
    Even p.natDegree ∧ ∀ x : ℝ, ¬ p.IsRoot x := by
  intro p
  have hdeg : p.natDegree = 2 := by simp [p]
  refine ⟨by simp [hdeg], fun x hx ↦ ?_⟩
  simp only [p, Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one] at hx
  nlinarith [sq_nonneg x]

/-- Remark 3.6: the even-degree analog of Proposition 1.5 fails, witnessed by the irreducible
curve `z w^2 - (z^2 + 5 z + 1) w + z = 0` (`w + w⁻¹ - (z + z⁻¹) = 5`), which satisfies
`V* = V ∩ (ℂˣ)²`, `(V ∩ (ℂˣ)²).Nonempty`, and dominant degree-`2` first projection, yet
`V ∩ 𝕊₁² = ∅` (`tori.tex`, Remark 3.6). -/
theorem even_deg_star_invariant_empty_unitTorus_witness :
    let V : Set (Fin 2 → ℂ) :=
      {z | z 0 * z 1 ^ 2 - (z 0 ^ 2 + 5 * z 0 + 1) * z 1 + z 0 = 0}
    IsAlgebraicVariety V ∧ IsIrreducibleVariety V ∧ complexDim V = 1 ∧
      IsDominantProj V ![0] ∧ projDegree V ![0] = 2 ∧
      starSet V = V ∩ nonzeroTorus 2 ∧ conjSet (V ∩ nonzeroTorus 2) = invSet V ∧
      (V ∩ nonzeroTorus 2).Nonempty ∧
      V ∩ unitTorus 2 = ∅ ∧ ¬ ZariskiDenseIn (V ∩ unitTorus 2) V := by
  intro V
  have hV_eq : V = {z | MvPolynomial.eval z (symmQuadPoly (-1 : ℝ) (5 : ℝ)) = 0} := by
    ext z; simp [V, symmQuadPoly]; ring_nf
  obtain ⟨_, _, hcl, hirr, hdim, hdom, hdeg, hstar, hne, hre⟩ :=
    symmQuadCurve_props (s := -1) (c := 5) (Or.inr rfl) (by norm_num)
  rw [← hV_eq] at hcl hirr hdim hdom hdeg hstar hne hre
  have hut : V ∩ unitTorus 2 = ∅ := Set.eq_empty_of_forall_notMem fun z hz ↦ by
    have hzT := mem_unitTorus_iff.1 hz.2
    linarith [hre z hz, (abs_le.1 (abs_re_le_one_of_mem_unitCircle (hzT 0))).1,
      (abs_le.1 (abs_re_le_one_of_mem_unitCircle (hzT 1))).2]
  have hnot_zd : ¬ ZariskiDenseIn (V ∩ unitTorus 2) V := fun hzd ↦ by
    have h1 := (zariskiDenseIn_iff.1 hzd).2 (1 : MvPolynomial (Fin 2) ℂ)
      (fun z hz ↦ by exfalso; rw [hut] at hz; exact hz) ![0, 0] (by simp [V])
    simp at h1
  exact ⟨hcl, hirr, hdim, hdom, hdeg, hstar,
    (conjSet_eq_invSet_iff_starSet_eq V).2 hstar, hne, hut, hnot_zd⟩

/-! ### Section 5 Exercises -/

/-- Exercise 5.2: the plane curve `C = {(z, w) ∈ ℂ² | z w² + z² w - 5 z w + z + w = 0}`
(clearing denominators in `z + z⁻¹ + w + w⁻¹ = 5`) is irreducible with `C* = C ∩ (ℂˣ)²` and
`(C ∩ (ℂˣ)²).Nonempty`, yet `C ∩ 𝕊₁² = ∅` (`tori.tex`, Exercise 5.2). -/
theorem exercise_5_2 :
    let C : Set (Fin 2 → ℂ) :=
      {z | z 0 * z 1 ^ 2 + z 0 ^ 2 * z 1 - 5 * z 0 * z 1 + z 0 + z 1 = 0}
    IsAlgebraicVariety C ∧ IsIrreducibleVariety C ∧ complexDim C = 1 ∧
      starSet C = C ∩ nonzeroTorus 2 ∧ (C ∩ nonzeroTorus 2).Nonempty ∧
      C ∩ unitTorus 2 = ∅ := by
  intro C
  have hC_eq : C = {z | MvPolynomial.eval z (symmQuadPoly (1 : ℝ) (-5 : ℝ)) = 0} := by
    ext z; simp [C, symmQuadPoly]; ring_nf
  obtain ⟨_, _, hcl, hirr, hdim, _, _, hstar, hne, hre⟩ :=
    symmQuadCurve_props (s := 1) (c := -5) (Or.inl rfl) (by norm_num)
  rw [← hC_eq] at hcl hirr hdim hstar hne hre
  have hut : C ∩ unitTorus 2 = ∅ := Set.eq_empty_of_forall_notMem fun z hz ↦ by
    have hzT := mem_unitTorus_iff.1 hz.2
    linarith [hre z hz, (abs_le.1 (abs_re_le_one_of_mem_unitCircle (hzT 0))).2,
      (abs_le.1 (abs_re_le_one_of_mem_unitCircle (hzT 1))).2]
  exact ⟨hcl, hirr, hdim, hstar, hne, hut⟩

/-- Exercise 5.4: the irreducible plane curve `z w² + z² w - 3 z w + z + w = 0`
(`z + z⁻¹ + w + w⁻¹ = 3`) has Zariski dense intersection with `𝕊₁²`, and both coordinate
projections of `C ∩ 𝕊₁²` equal the closed proper arc `{w ∈ 𝕊₁ | 1/2 ≤ Re(w)}` (in particular
they are disjoint from the nonempty open arc `{w ∈ 𝕊₁ | Re(w) < 1/2}` and neither equals `𝕊₁`)
(`tori.tex`, Exercise 5.4). -/
theorem exercise_5_4 :
    let C : Set (Fin 2 → ℂ) :=
      {z | z 0 ^ 2 * z 1 + z 0 * z 1 ^ 2 - 3 * z 0 * z 1 + z 0 + z 1 = 0}
    let arc : Set ℂ := {w ∈ unitCircle | w.re < 1 / 2}
    IsAlgebraicVariety C ∧ IsIrreducibleVariety C ∧ complexDim C = 1 ∧
      ZariskiDenseIn (C ∩ unitTorus 2) C ∧
      arc.Nonempty ∧
      Disjoint ((fun z : Fin 2 → ℂ ↦ z 0) '' (C ∩ unitTorus 2)) arc ∧
      Disjoint ((fun z : Fin 2 → ℂ ↦ z 1) '' (C ∩ unitTorus 2)) arc ∧
      (fun z : Fin 2 → ℂ ↦ z 0) '' (C ∩ unitTorus 2) ≠ unitCircle ∧
      (fun z : Fin 2 → ℂ ↦ z 1) '' (C ∩ unitTorus 2) ≠ unitCircle ∧
      (fun z : Fin 2 → ℂ ↦ z 0) '' (C ∩ unitTorus 2) = {w ∈ unitCircle | 1 / 2 ≤ w.re} ∧
      (fun z : Fin 2 → ℂ ↦ z 1) '' (C ∩ unitTorus 2) = {w ∈ unitCircle | 1 / 2 ≤ w.re} := by
  intro C arc
  have hC_eq : C = {z | MvPolynomial.eval z (symmQuadPoly (1 : ℝ) (-3 : ℝ)) = 0} := by
    ext z; simp [C, symmQuadPoly]; ring_nf
  obtain ⟨hp_irr, hp_deg, hcl, hirr, hdim, _, _, _, _, hre⟩ :=
    symmQuadCurve_props (s := 1) (c := -3) (Or.inl rfl) (by norm_num)
  rw [← hC_eq] at hcl hirr hdim hre
  let pt : ℝ → ℂ := fun x ↦ (x : ℂ) + (√(1 - x ^ 2) : ℂ) * Complex.I
  have hpt_mem : ∀ x ∈ Set.Icc (-1 : ℝ) 1, pt x ∈ unitCircle := fun x hx ↦ by
    rw [mem_unitCircle_iff, Complex.norm_def, Complex.normSq_apply]
    have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hre' : (pt x).re = x := by simp [pt]
    have him' : (pt x).im = √(1 - x ^ 2) := by simp [pt]
    rw [hre', him', ← sq, ← sq, Real.sq_sqrt h1x]; norm_num
  have hpair : ∀ w ∈ unitCircle, 1 / 2 ≤ w.re →
      ![w, pt (3 / 2 - w.re)] ∈ C ∩ unitTorus 2 ∧
      ![pt (3 / 2 - w.re), w] ∈ C ∩ unitTorus 2 := fun w hwT hw_re ↦ by
    have hw_le : w.re ≤ 1 := (abs_le.1 (abs_re_le_one_of_mem_unitCircle hwT)).2
    have hw'T : pt (3 / 2 - w.re) ∈ unitCircle :=
      hpt_mem (3 / 2 - w.re) ⟨by linarith, by linarith⟩
    have hsum : (w + w⁻¹) + (pt (3 / 2 - w.re) + (pt (3 / 2 - w.re))⁻¹) = 3 := by
      rw [add_inv_eq_two_re_of_mem_unitCircle hwT, add_inv_eq_two_re_of_mem_unitCircle hw'T]
      have hre' : (pt (3 / 2 - w.re)).re = 3 / 2 - w.re := by simp [pt]
      rw [hre']; push_cast; ring
    have h0 := ne_zero_of_mem_unitCircle hwT
    have h1 := ne_zero_of_mem_unitCircle hw'T
    have hw_inv : w * w⁻¹ = 1 := mul_inv_cancel₀ h0
    have hw'_inv : pt (3 / 2 - w.re) * (pt (3 / 2 - w.re))⁻¹ = 1 := mul_inv_cancel₀ h1
    have hmul := congrArg (fun u : ℂ ↦ w * pt (3 / 2 - w.re) * u) hsum
    have hC0 : ![w, pt (3 / 2 - w.re)] ∈ C := by
      dsimp only [C]
      change w ^ 2 * pt (3 / 2 - w.re) + w * pt (3 / 2 - w.re) ^ 2 -
        3 * w * pt (3 / 2 - w.re) + w + pt (3 / 2 - w.re) = 0
      linear_combination hmul - pt (3 / 2 - w.re) * hw_inv - w * hw'_inv
    have hC1 : ![pt (3 / 2 - w.re), w] ∈ C := by
      dsimp only [C]
      change pt (3 / 2 - w.re) ^ 2 * w + pt (3 / 2 - w.re) * w ^ 2 -
        3 * pt (3 / 2 - w.re) * w + pt (3 / 2 - w.re) + w = 0
      linear_combination hmul - pt (3 / 2 - w.re) * hw_inv - w * hw'_inv
    have hT0 : ![w, pt (3 / 2 - w.re)] ∈ unitTorus 2 := by
      rw [mem_unitTorus_iff]; intro i; fin_cases i <;> assumption
    have hT1 : ![pt (3 / 2 - w.re), w] ∈ unitTorus 2 := by
      rw [mem_unitTorus_iff]; intro i; fin_cases i <;> assumption
    exact ⟨⟨hC0, hT0⟩, ⟨hC1, hT1⟩⟩
  have hpt_pair : ∀ x ∈ Set.Icc (1 / 2 : ℝ) 1,
      ![pt x, pt (3 / 2 - x)] ∈ C ∩ unitTorus 2 := fun x hx ↦ by
    have hxT := hpt_mem x ⟨by linarith [hx.1], hx.2⟩
    simpa [pt] using (hpair (pt x) hxT (by simpa [pt] using hx.1)).1
  have hinf : ({z | MvPolynomial.eval z (symmQuadPoly (1 : ℝ) (-3 : ℝ)) = 0} ∩
      unitTorus 2).Infinite := by
    refine ((Set.Icc_infinite (by norm_num : (1 / 2 : ℝ) < 1)).image
      (f := fun x ↦ ![pt x, pt (3 / 2 - x)])
      (fun x₁ _ x₂ _ heq ↦ by simpa [pt] using congrArg Complex.re (congrFun heq 0))).mono ?_
    rintro _ ⟨x, hx, rfl⟩; rw [← hC_eq]; exact hpt_pair x hx
  have hzd : ZariskiDenseIn (C ∩ unitTorus 2) C := by
    rw [hC_eq]; exact bivariate_irreducible_zariskiDenseIn_of_infinite hp_irr hp_deg
      (hC_eq ▸ Set.inter_subset_left) hinf
  have hre_ge : ∀ z ∈ C ∩ unitTorus 2, 1 / 2 ≤ (z 0).re ∧ 1 / 2 ≤ (z 1).re := fun z hz ↦ by
    have hzT := mem_unitTorus_iff.1 hz.2
    exact ⟨by linarith [hre z hz, (abs_le.1 (abs_re_le_one_of_mem_unitCircle (hzT 1))).2],
      by linarith [hre z hz, (abs_le.1 (abs_re_le_one_of_mem_unitCircle (hzT 0))).2]⟩
  have harc_ne : (-1 : ℂ) ∈ arc := ⟨by simp, by norm_num⟩
  have hdisj0 : Disjoint ((fun z : Fin 2 → ℂ ↦ z 0) '' (C ∩ unitTorus 2)) arc :=
    Set.disjoint_left.2 fun _ ⟨z, hz, heq⟩ hwa ↦ by subst heq; linarith [(hre_ge z hz).1, hwa.2]
  have hdisj1 : Disjoint ((fun z : Fin 2 → ℂ ↦ z 1) '' (C ∩ unitTorus 2)) arc :=
    Set.disjoint_left.2 fun _ ⟨z, hz, heq⟩ hwa ↦ by subst heq; linarith [(hre_ge z hz).2, hwa.2]
  have heq0 : (fun z : Fin 2 → ℂ ↦ z 0) '' (C ∩ unitTorus 2) =
      {w ∈ unitCircle | 1 / 2 ≤ w.re} := by
    ext w; constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨(mem_unitTorus_iff.1 hz.2) 0, (hre_ge z hz).1⟩
    · rintro ⟨hwT, hw_re⟩; exact ⟨![w, pt (3 / 2 - w.re)], (hpair w hwT hw_re).1, rfl⟩
  have heq1 : (fun z : Fin 2 → ℂ ↦ z 1) '' (C ∩ unitTorus 2) =
      {w ∈ unitCircle | 1 / 2 ≤ w.re} := by
    ext w; constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨(mem_unitTorus_iff.1 hz.2) 1, (hre_ge z hz).2⟩
    · rintro ⟨hwT, hw_re⟩; exact ⟨![pt (3 / 2 - w.re), w], (hpair w hwT hw_re).2, rfl⟩
  exact ⟨hcl, hirr, hdim, hzd, ⟨-1, harc_ne⟩, hdisj0, hdisj1,
    fun heq ↦ Set.disjoint_left.1 hdisj0 (heq.symm ▸ harc_ne.1) harc_ne,
    fun heq ↦ Set.disjoint_left.1 hdisj1 (heq.symm ▸ harc_ne.1) harc_ne, heq0, heq1⟩

/-- Exercise 5.5: the set `A = {(x + i√(1-x²), x² + i√(1-x⁴)) | x ∈ [0, 1]} ⊆ 𝕊₁²` is not
Zariski dense in `ℂ²`, its Zariski closure is the irreducible curve
`C = {(z₀, z₁) ∈ ℂ² | 2 z₀² z₁² - (z₀⁴ + 2 z₀² + 1) z₁ + 2 z₀² = 0}`, and `A ⊂ C ∩ 𝕊₁²`
strictly (`(-1, 1) ∈ C ∩ 𝕊₁² \ A`) (`tori.tex`, Exercise 5.5). -/
theorem exercise_5_5 :
    let A : Set (Fin 2 → ℂ) :=
      {z | ∃ x ∈ Set.Icc (0 : ℝ) 1,
        z = fun i : Fin 2 ↦
          if i = 0 then (x : ℂ) + √(1 - x ^ 2) * Complex.I
          else (x ^ 2 : ℂ) + √(1 - x ^ 4) * Complex.I}
    let C : Set (Fin 2 → ℂ) :=
      {z | 2 * z 0 ^ 2 * z 1 ^ 2 - (z 0 ^ 4 + 2 * z 0 ^ 2 + 1) * z 1 + 2 * z 0 ^ 2 = 0}
    A ⊆ unitTorus 2 ∧ ¬ ZariskiDenseIn A Set.univ ∧
      IsAlgebraicVariety C ∧ IsIrreducibleVariety C ∧ complexDim C = 1 ∧
      MvPolynomial.zariskiClosure ℂ A = C ∧ A ⊂ C ∩ unitTorus 2 := by
  intro A C
  let p : MvPolynomial (Fin 2) ℂ :=
    2 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 -
      (MvPolynomial.X 0 ^ 4 + 2 * MvPolynomial.X 0 ^ 2 + 1) * MvPolynomial.X 1 +
      2 * MvPolynomial.X 0 ^ 2
  have hC_eq : C = {z | MvPolynomial.eval z p = 0} := by ext z; simp [C, p]
  let A₀ : Polynomial ℂ := Polynomial.C 2 * Polynomial.X ^ 2
  let B₀ : Polynomial ℂ := -(Polynomial.X ^ 4 + 2 * Polynomial.X ^ 2 + 1)
  let C₀ : Polynomial ℂ := Polynomial.C 2 * Polynomial.X ^ 2
  have hp_bi : bivariateEquiv p =
      Polynomial.C A₀ * Polynomial.X ^ 2 + Polynomial.C B₀ * Polynomial.X + Polynomial.C C₀ := by
    simp only [p, A₀, B₀, C₀, map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat, map_one,
      bivariateEquiv_X_zero, bivariateEquiv_X_one]; ring
  have hA₀_ne : A₀ ≠ 0 := fun h0 ↦ by
    have := congrArg (Polynomial.eval 1) h0; simp [A₀] at this
  have hdisc_eq : B₀ ^ 2 - 4 * A₀ * C₀ =
      (Polynomial.X ^ 2 - 1) ^ 2 * (Polynomial.X ^ 4 + Polynomial.C 6 * Polynomial.X ^ 2 + 1) := by
    simp only [A₀, B₀, C₀, map_ofNat]; ring
  have hndisc : ¬ ∃ h : Polynomial ℂ, B₀ ^ 2 - 4 * A₀ * C₀ = h ^ 2 := by
    rw [hdisc_eq]
    let Q : Polynomial ℂ := Polynomial.X ^ 4 + Polynomial.C 6 * Polynomial.X ^ 2 + 1
    have hQ4 : Q.coeff 4 = 1 := by simp [Q, Polynomial.coeff_one]
    have hQpos : 0 < Q.natDegree := lt_of_lt_of_le (by norm_num : 0 < 4)
      (Polynomial.le_natDegree_of_ne_zero (by rw [hQ4]; exact one_ne_zero))
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root Q (degree_ne_zero_of_natDegree_pos hQpos)
    have hr_eq : r ^ 4 + 6 * r ^ 2 + 1 = 0 := by simpa [Q] using hr
    refine not_isSquare_of_exists_simple_root ⟨r, by simp [hr_eq], ?_⟩
    rw [Polynomial.derivative_mul]
    have hdQ : (Polynomial.derivative Q).eval r = 4 * r ^ 3 + 12 * r := by
      dsimp only [Q]
      rw [Polynomial.derivative_add, Polynomial.derivative_add, Polynomial.derivative_X_pow,
        Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
        Polynomial.derivative_X_pow, Polynomial.derivative_one, add_zero]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C]
      ring
    have hQ0 : Q.eval r = 0 := hr
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, hQ0, mul_zero, zero_add, hdQ]
    intro hprod
    rcases mul_eq_zero.1 hprod with hp0 | hd0
    · have h1 : r ^ 2 = 1 := sub_eq_zero.1 (sq_eq_zero_iff.1 (by simpa using hp0))
      have h4 : r ^ 4 = 1 := by linear_combination (r ^ 2 + 1) * h1
      rw [h4, h1] at hr_eq; norm_num at hr_eq
    · have hfac : r * (r ^ 2 + 3) = 0 := by linear_combination hd0 / 4
      rcases mul_eq_zero.1 hfac with rfl | h3
      · norm_num at hr_eq
      · have h2 : r ^ 2 = -3 := by linear_combination h3
        have h4 : r ^ 4 = 9 := by linear_combination (r ^ 2 - 3) * h2
        rw [h4, h2] at hr_eq; norm_num at hr_eq
  have hp_irr : Irreducible (bivariateEquiv p) := by
    rw [hp_bi]
    refine irreducible_quadratic_bivariate hA₀_ne
      (fun q hqA hqB _ ↦ coprime_of_monomial_eval_zero_ne two_ne_zero 2 (by simp [B₀]) q hqA hqB)
      hndisc
  have hp_deg : 0 < (bivariateEquiv p).natDegree := by
    rw [hp_bi]
    have h1 : (Polynomial.C A₀ * Polynomial.X ^ 2).natDegree = 2 :=
      Polynomial.natDegree_C_mul_X_pow 2 A₀ hA₀_ne
    have h2 : (Polynomial.C B₀ * Polynomial.X + Polynomial.C C₀).natDegree ≤ 1 := by compute_degree!
    rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), h1]; omega
  obtain ⟨hC_cl, hC_irr, hC_dim, _⟩ := bivariate_irreducible_curve_props hp_irr hp_deg
  rw [← hC_eq] at hC_cl hC_irr hC_dim
  have hA_ut : A ⊆ unitTorus 2 := by
    rintro _ ⟨x, hx, rfl⟩; rw [mem_unitTorus_iff]; intro i
    have h1 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have h2 : 0 ≤ 1 - x ^ 4 := by nlinarith [hx.1, hx.2, sq_nonneg x]
    fin_cases i
    · change (x : ℂ) + √(1 - x ^ 2) * Complex.I ∈ unitCircle
      rw [mem_unitCircle_iff, Complex.norm_def, Complex.normSq_apply]
      have hre' : ((x : ℂ) + √(1 - x ^ 2) * Complex.I).re = x := by simp
      have him' : ((x : ℂ) + √(1 - x ^ 2) * Complex.I).im = √(1 - x ^ 2) := by simp
      rw [hre', him', ← sq, ← sq, Real.sq_sqrt h1]; norm_num
    · change (x ^ 2 : ℂ) + √(1 - x ^ 4) * Complex.I ∈ unitCircle
      rw [mem_unitCircle_iff, Complex.norm_def, Complex.normSq_apply, ← Complex.ofReal_pow]
      have hre' : (((x ^ 2 : ℝ) : ℂ) + √(1 - x ^ 4) * Complex.I).re = x ^ 2 := by
        rw [Complex.add_re, Complex.ofReal_re]; simp
      have him' : (((x ^ 2 : ℝ) : ℂ) + √(1 - x ^ 4) * Complex.I).im = √(1 - x ^ 4) := by
        rw [Complex.add_im, Complex.ofReal_im]; simp
      rw [hre', him', ← sq, ← sq, Real.sq_sqrt h2]
      ring_nf; norm_num
  have hAC : A ⊆ C := by
    rintro _ ⟨x, hx, rfl⟩
    let z₀ : ℂ := (x : ℂ) + √(1 - x ^ 2) * Complex.I
    let z₁ : ℂ := (x ^ 2 : ℂ) + √(1 - x ^ 4) * Complex.I
    have hz₀T : z₀ ∈ unitCircle := (mem_unitTorus_iff.1 (hA_ut ⟨x, hx, rfl⟩)) 0
    have hz₁T : z₁ ∈ unitCircle := (mem_unitTorus_iff.1 (hA_ut ⟨x, hx, rfl⟩)) 1
    have hsum0 : z₀ + z₀⁻¹ = 2 * (x : ℂ) := by
      rw [add_inv_eq_two_re_of_mem_unitCircle hz₀T]; simp [z₀]
    have hsum1 : z₁ + z₁⁻¹ = 2 * (x : ℂ) ^ 2 := by
      rw [add_inv_eq_two_re_of_mem_unitCircle hz₁T]; simp [z₁, ← Complex.ofReal_pow]
    have hrel : (z₀ + z₀⁻¹) ^ 2 = 2 * (z₁ + z₁⁻¹) := by rw [hsum0, hsum1]; ring
    have h0 := ne_zero_of_mem_unitCircle hz₀T; have h1 := ne_zero_of_mem_unitCircle hz₁T
    dsimp only [C]
    calc 2 * z₀ ^ 2 * z₁ ^ 2 - (z₀ ^ 4 + 2 * z₀ ^ 2 + 1) * z₁ + 2 * z₀ ^ 2
        = z₀ ^ 2 * z₁ * (2 * (z₁ + z₁⁻¹) - (z₀ + z₀⁻¹) ^ 2) := by field_simp [h0, h1]; ring
      _ = 0 := by rw [hrel, sub_self, mul_zero]
  have hA_inf : A.Infinite := by
    let g : ℝ → (Fin 2 → ℂ) := fun x i ↦
      if i = 0 then (x : ℂ) + √(1 - x ^ 2) * Complex.I else (x ^ 2 : ℂ) + √(1 - x ^ 4) * Complex.I
    refine ((Set.Icc_infinite zero_lt_one).image (f := g)
      (fun x₁ _ x₂ _ heq ↦ by simpa [g] using congrArg Complex.re (congrFun heq 0))).mono ?_
    rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
  have hzd : ZariskiDenseIn A C := by
    rw [hC_eq]
    exact bivariate_irreducible_zariskiDenseIn_of_infinite hp_irr hp_deg (hC_eq ▸ hAC) hA_inf
  have hcl : MvPolynomial.zariskiClosure ℂ A = C := zariskiClosure_eq_of_zariskiDenseIn hC_cl hzd
  have hnot_zd_univ : ¬ ZariskiDenseIn A Set.univ := fun hzd' ↦ by
    have h01 : (![0, 1] : Fin 2 → ℂ) ∈ C :=
      hcl ▸ (zariskiDenseIn_def A Set.univ ▸ hzd').2 (Set.mem_univ _)
    dsimp only [C] at h01; norm_num at h01
  have hstrict : A ⊂ C ∩ unitTorus 2 := by
    refine ⟨Set.subset_inter hAC hA_ut, fun hsub ↦ ?_⟩
    have hmem : (![-1, 1] : Fin 2 → ℂ) ∈ C ∩ unitTorus 2 :=
      ⟨by dsimp only [C]; norm_num, by rw [mem_unitTorus_iff]; intro i; fin_cases i <;> simp⟩
    obtain ⟨x, hx, heq⟩ := hsub hmem
    have hre : (-1 : ℝ) = x := by simpa using congrArg Complex.re (congrFun heq 0)
    linarith [hx.1]
  exact ⟨hA_ut, hnot_zd_univ, hC_cl, hC_irr, hC_dim, hcl, hstrict⟩

end Papers.arxiv_2409_12867

end
