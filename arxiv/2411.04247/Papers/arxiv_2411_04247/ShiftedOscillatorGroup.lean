module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Bagarello, Sergiusz Kuzel, "On
   Positive Vectors in Indefinite Inner Product Spaces", arXiv:2411.04247,
   https://arxiv.org/abs/2411.04247. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2411_04247/README.md.
-/

public import Papers.arxiv_2411_04247.Defs
public import Papers.arxiv_2411_04247.PositiveOperators
public import Papers.arxiv_2411_04247.Decompositions
public import Papers.arxiv_2411_04247.UnitaryGroups
public import Papers.arxiv_2411_04247.ExamplesSchwartz
public import Papers.arxiv_2411_04247.ExamplesOscillator
public import Papers.arxiv_2411_04247.ShiftedOscillator
public import TauCeti.Analysis.Semigroups.Group.Stone.Unbounded
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.HilbertBasis
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint
import TauCeti.Analysis.Normed.Operator.Completion

/-!
# Shifted Oscillator Group, Non-L² Symmetry, and Stone Generator (Section 4.3a)

Formalization of the unitary group, non-even/odd and non-`L²` symmetry obstructions,
orthogonal fundamental decomposition `\mathcal{L}_+ \dot{+} \mathcal{L}_-`, and Stone-generator
eigenvalue realization of `H = -d^2/dx^2 + x^2 + 2iax` in Subsection `\ref{4.3a}`
(`main.tex:1095-1130`) of Bagarello--Kużel, *"On Positive Vectors in Indefinite Inner Product
Spaces"* (`arXiv:2411.04247v1`), under standard Lean axioms.

## Main declarations

- `shiftedSemigroup`, `shiftedUnitaryGroup`, `shiftedUnitaryGroup_isFormUnitary`: diagonal
  semigroup and `\mathcal{PT}`-unitary group on `shiftedSpace a`.
- `paritySchwartz_shiftedHermite_not_mem`, `no_evenOdd_fundamentalDecomp`,
  `shiftedSpace_denseRange_toLp`, `no_fundamentalDecomp_l2_inner`: impossibility of even/odd
  decomposition and of realizing the `L²(ℝ)` inner product via a fundamental decomposition of
  `ptShiftedForm` when `a ≠ 0`.
- `shiftedBasisEquiv`, `shiftedDecomp`, `shiftedEvolvedDecomp_eq`,
  `shiftedDecompExtEquiv`, `shiftedDecompBasis`, `shiftedUnitaryGroupExt`, `shiftedEigen`,
  `isSelfAdjoint_stoneGenerator_shiftedUnitaryGroupExt`,
  `shiftedDecompBasis_stoneGenerator_shiftedEigen`: fundamental decomposition
  `\mathcal{L}_+ = \mathrm{span}\{\phi_{2k}\}`, `\mathcal{L}_- = \mathrm{span}\{\phi_{2k+1}\}`,
  invariant evolution `J_t = J_{\mathcal{L}}`, and unitary group on `\mathcal{H}_{ext}` generated
  by the shifted oscillator eigenvalues `2n + 1 + a^2`.
-/

public section

noncomputable section

open Complex InnerProductSpace MeasureTheory Filter
open scoped ComplexConjugate InnerProductSpace SchwartzMap Topology Real

namespace Papers.arxiv_2411_04247

section GroupAndNonL2Symmetry

/-- Diagonal semigroup `W(t) \phi_n = exp(\lambda_n t) \phi_n` on `shiftedSpace a`. -/
def shiftedSemigroup (a : ℝ) (lam : ℕ → ℂ) (t : ℝ) : shiftedSpace a →ₗ[ℂ] shiftedSpace a :=
  diagExpSemigroup (ptShiftedForm a) (shiftedHermiteVec a) (ptShiftedForm_orth a)
    (ptShiftedForm_unit_norm a) (span_range_shiftedHermiteVec_eq_top a) lam t

@[simp]
theorem shiftedSemigroup_hermite (a : ℝ) (lam : ℕ → ℂ) (t : ℝ) (n : ℕ) :
    shiftedSemigroup a lam t (shiftedHermiteVec a n) =
      Complex.exp (lam n * (t : ℂ)) • shiftedHermiteVec a n :=
  diagExpSemigroup_apply_basis (ptShiftedForm a) (shiftedHermiteVec a) (ptShiftedForm_orth a)
    (ptShiftedForm_unit_norm a) (span_range_shiftedHermiteVec_eq_top a) lam t n

theorem shiftedSemigroup_bijOn_posVecSet_iff (a : ℝ) (lam : ℕ → ℂ) (t : ℝ) :
    Set.BijOn (shiftedSemigroup a lam t) (posVecSet (ptShiftedForm a))
        (posVecSet (ptShiftedForm a)) ↔
      ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, Real.exp ((lam n).re * t) = c :=
  uman63_bijOn_posVecSet_iff (ptShiftedForm a) (ptShiftedForm_isSymm a)
    (ptShiftedForm_isIndefinite a) (ptShiftedForm_orth a) (ptShiftedForm_unit_norm a)
    (span_range_shiftedHermiteVec_eq_top a) lam t

/-- Unitary group `U(t) \phi_n = exp(i * Im(\lambda_n) * t) \phi_n` on `shiftedSpace a` with
respect to `ptShiftedForm a` (`main.tex:1095-1099`). -/
def shiftedUnitaryGroup (a : ℝ) (lam : ℕ → ℂ) (t : ℝ) : shiftedSpace a ≃ₗ[ℂ] shiftedSpace a :=
  diagUnitaryGroup (ptShiftedForm a) (shiftedHermiteVec a) (ptShiftedForm_orth a)
    (ptShiftedForm_unit_norm a) (span_range_shiftedHermiteVec_eq_top a) lam t

@[simp]
theorem shiftedUnitaryGroup_hermite (a : ℝ) (lam : ℕ → ℂ) (t : ℝ) (n : ℕ) :
    shiftedUnitaryGroup a lam t (shiftedHermiteVec a n) =
      Complex.exp (Complex.I * ((lam n).im : ℂ) * (t : ℂ)) • shiftedHermiteVec a n :=
  diagUnitaryGroup_apply_basis (ptShiftedForm a) (shiftedHermiteVec a) (ptShiftedForm_orth a)
    (ptShiftedForm_unit_norm a) (span_range_shiftedHermiteVec_eq_top a) lam t n

theorem shiftedUnitaryGroup_isFormUnitary (a : ℝ) (lam : ℕ → ℂ) (t : ℝ) :
    IsFormUnitary (ptShiftedForm a)
      (shiftedUnitaryGroup a lam t : shiftedSpace a →ₗ[ℂ] shiftedSpace a) :=
  diagUnitaryGroup_isFormUnitary (ptShiftedForm a) (ptShiftedForm_orth a)
    (ptShiftedForm_unit_norm a) (span_range_shiftedHermiteVec_eq_top a) lam t

theorem paritySchwartz_shiftedHermite_not_mem {a : ℝ} (ha : a ≠ 0) (n : ℕ) :
    paritySchwartz (shiftedHermiteSchwartz a n) ∉ shiftedSpace a := by
  intro hmem
  have hmod : modulateSchwartz a (paritySchwartz (shiftedHermiteSchwartz a n)) ∈
      polyGaussianSpace := by
    have hcomp := DFunLike.congr_fun (modulateSchwartz_add (-a) a)
      (paritySchwartz (shiftedHermiteSchwartz a n))
    rw [ContinuousLinearMap.comp_apply, neg_add_cancel, modulateSchwartz_zero,
      ContinuousLinearMap.id_apply] at hcomp
    rw [hcomp] at hmem
    exact (modulateSchwartz_mem_shiftedSpace_iff a _).mp hmem
  obtain ⟨Q, hQ⟩ := (mem_polyGaussianSpace_iff_poly_mul_gaussian _).mp hmod
  obtain ⟨P, hP_ne, _, hP_eq⟩ := hermiteEntire_polyFactor n
  let R : Polynomial ℂ := Polynomial.C ((-1 : ℂ) ^ n * Complex.exp ((a ^ 2 / 2 : ℝ) : ℂ)) *
    P.comp (Polynomial.X - Polynomial.C ((a : ℂ) * Complex.I))
  have hR_ne : R ≠ 0 := by
    have hc : (-1 : ℂ) ^ n * Complex.exp ((a ^ 2 / 2 : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) (Complex.exp_ne_zero _)
    refine mul_ne_zero (Polynomial.C_ne_zero.mpr hc) ?_
    intro h0
    have hcomp := congrArg (·.comp (Polynomial.X + Polynomial.C ((a : ℂ) * Complex.I))) h0
    rw [Polynomial.zero_comp, Polynomial.comp_assoc, Polynomial.sub_comp, Polynomial.X_comp,
      Polynomial.C_comp, add_sub_cancel_right, Polynomial.comp_X] at hcomp
    exact hP_ne hcomp
  have heq_all : ∀ x : ℝ, Complex.exp (2 * Complex.I * (a : ℂ) * (x : ℂ)) * R.eval (x : ℂ) =
      Q.eval (x : ℂ) := fun x ↦ by
    have hx := hQ x
    rw [modulateSchwartz_apply, paritySchwartz_apply, shiftedHermiteSchwartz_apply] at hx
    have hneg : ((-x : ℝ) : ℂ) + (a : ℂ) * Complex.I = -((x : ℂ) - (a : ℂ) * Complex.I) := by
      push_cast; ring
    rw [hneg, hermiteEntire_neg, hP_eq] at hx
    have hexp_l :
        Complex.exp ((a : ℂ) * (x : ℂ) * Complex.I) *
            Complex.exp (-(((x : ℂ) - (a : ℂ) * Complex.I) ^ 2 / 2)) =
          Complex.exp (2 * Complex.I * (a : ℂ) * (x : ℂ)) *
            Complex.exp ((a ^ 2 / 2 : ℝ) : ℂ) * Complex.exp (-(x ^ 2 / 2 : ℝ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    have hexp_ne : Complex.exp (-(x ^ 2 / 2 : ℝ)) ≠ 0 := Complex.exp_ne_zero _
    have hcalc :
        (Complex.exp (2 * Complex.I * (a : ℂ) * (x : ℂ)) * R.eval (x : ℂ)) *
            Complex.exp (-(x ^ 2 / 2 : ℝ)) =
          Q.eval (x : ℂ) * Complex.exp (-(x ^ 2 / 2 : ℝ)) := by
      simp only [R, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
        Polynomial.eval_sub, Polynomial.eval_X]
      calc
        Complex.exp (2 * Complex.I * (a : ℂ) * (x : ℂ)) *
            ((-1 : ℂ) ^ n * Complex.exp ((a ^ 2 / 2 : ℝ) : ℂ) *
              P.eval ((x : ℂ) - (a : ℂ) * Complex.I)) *
            Complex.exp (-(x ^ 2 / 2 : ℝ)) =
            (-1 : ℂ) ^ n * P.eval ((x : ℂ) - (a : ℂ) * Complex.I) *
              (Complex.exp (2 * Complex.I * (a : ℂ) * (x : ℂ)) *
                Complex.exp ((a ^ 2 / 2 : ℝ) : ℂ) * Complex.exp (-(x ^ 2 / 2 : ℝ))) := by ring
        _ = (-1 : ℂ) ^ n * P.eval ((x : ℂ) - (a : ℂ) * Complex.I) *
              (Complex.exp ((a : ℂ) * (x : ℂ) * Complex.I) *
                Complex.exp (-(((x : ℂ) - (a : ℂ) * Complex.I) ^ 2 / 2))) := by rw [hexp_l]
        _ = Complex.exp ((a : ℂ) * (x : ℂ) * Complex.I) *
              ((-1 : ℂ) ^ n * (P.eval ((x : ℂ) - (a : ℂ) * Complex.I) *
                Complex.exp (-(((x : ℂ) - (a : ℂ) * Complex.I) ^ 2 / 2)))) := by ring
        _ = Q.eval (x : ℂ) * Complex.exp (-(x ^ 2 / 2 : ℝ)) := hx
    exact mul_right_cancel₀ hexp_ne hcalc
  have hRQ_pos : R - Q = 0 := by
    by_contra hne
    let N := (R - Q).natDegree + 1
    let pts : Finset ℂ := (Finset.range N).image fun k : ℕ ↦ ((k * Real.pi / a : ℝ) : ℂ)
    have hinj : Set.InjOn (fun k : ℕ ↦ ((k * Real.pi / a : ℝ) : ℂ)) (Finset.range N) := by
      intro i _ j _ hij
      have hreal : (i : ℝ) * Real.pi / a = (j : ℝ) * Real.pi / a := Complex.ofReal_injective hij
      have hpi : (i : ℝ) = (j : ℝ) :=
        mul_right_cancel₀ Real.pi_ne_zero ((div_left_inj₀ ha).mp hreal)
      exact Nat.cast_injective hpi
    have hcard : pts.card = N := (Finset.card_image_of_injOn hinj).trans (Finset.card_range N)
    have hsub : pts ⊆ (R - Q).roots.toFinset := by
      intro z hz
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot]
      rcases Finset.mem_image.mp hz with ⟨k, _, rfl⟩
      have hexp : Complex.exp (2 * Complex.I * (a : ℂ) * (((k * Real.pi / a : ℝ) : ℂ))) = 1 := by
        have harg : 2 * Complex.I * (a : ℂ) * (((k * Real.pi / a : ℝ) : ℂ)) =
            (k : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast
          field_simp [Complex.ofReal_ne_zero.mpr ha]
        rw [harg, Complex.exp_nat_mul_two_pi_mul_I]
      have hx := heq_all (k * Real.pi / a)
      rw [hexp, one_mul] at hx
      rw [Polynomial.eval_sub, hx, sub_self]
    have hle := (Finset.card_le_card hsub).trans
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' (R - Q)))
    omega
  have hRQ_neg : -R - Q = 0 := by
    by_contra hne
    let N := (-R - Q).natDegree + 1
    let pts : Finset ℂ :=
      (Finset.range N).image fun k : ℕ ↦ (((k + 1 / 2) * Real.pi / a : ℝ) : ℂ)
    have hinj : Set.InjOn (fun k : ℕ ↦ (((k + 1 / 2) * Real.pi / a : ℝ) : ℂ))
        (Finset.range N) := by
      intro i _ j _ hij
      have hreal : ((i : ℝ) + 1 / 2) * Real.pi / a = ((j : ℝ) + 1 / 2) * Real.pi / a :=
        Complex.ofReal_injective hij
      have hpi : (i : ℝ) + 1 / 2 = (j : ℝ) + 1 / 2 :=
        mul_right_cancel₀ Real.pi_ne_zero ((div_left_inj₀ ha).mp hreal)
      exact Nat.cast_injective (by linarith : (i : ℝ) = j)
    have hcard : pts.card = N := (Finset.card_image_of_injOn hinj).trans (Finset.card_range N)
    have hsub : pts ⊆ (-R - Q).roots.toFinset := by
      intro z hz
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot]
      rcases Finset.mem_image.mp hz with ⟨k, _, rfl⟩
      have hexp :
          Complex.exp (2 * Complex.I * (a : ℂ) * ((((k + 1 / 2) * Real.pi / a : ℝ) : ℂ))) =
            -1 := by
        have harg : 2 * Complex.I * (a : ℂ) * ((((k + 1 / 2) * Real.pi / a : ℝ) : ℂ)) =
            (k : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I := by
          push_cast
          field_simp [Complex.ofReal_ne_zero.mpr ha]
        rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul,
          Complex.exp_pi_mul_I]
      have hx := heq_all ((k + 1 / 2) * Real.pi / a)
      rw [hexp, neg_one_mul] at hx
      rw [Polynomial.eval_sub, Polynomial.eval_neg, hx, sub_self]
    have hle := (Finset.card_le_card hsub).trans
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' (-R - Q)))
    omega
  have h2R : (2 : ℂ) • R = 0 := by
    have h1 := sub_eq_zero.mp hRQ_pos
    have h2 := sub_eq_zero.mp hRQ_neg
    rw [two_smul]
    calc
      R + R = Q + R := by rw [h1]
      _ = -R + R := by rw [h2]
      _ = 0 := neg_add_cancel R
  exact hR_ne ((smul_eq_zero.mp h2R).resolve_left two_ne_zero)

theorem evenPart_shiftedHermite_not_mem {a : ℝ} (ha : a ≠ 0) (n : ℕ) :
    (2 : ℂ)⁻¹ • (shiftedHermiteSchwartz a n + paritySchwartz (shiftedHermiteSchwartz a n)) ∉
      shiftedSpace a := by
  intro hev
  have h1 : shiftedHermiteSchwartz a n + paritySchwartz (shiftedHermiteSchwartz a n) ∈
      shiftedSpace a := by
    have hs := Submodule.smul_mem (shiftedSpace a) (2 : ℂ) hev
    rwa [smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul] at hs
  have h2 : shiftedHermiteSchwartz a n ∈ shiftedSpace a :=
    shiftedHermiteVec_coe a n ▸ (shiftedHermiteVec a n).2
  have hsub := Submodule.sub_mem (shiftedSpace a) h1 h2
  rw [add_sub_cancel_left] at hsub
  exact paritySchwartz_shiftedHermite_not_mem ha n hsub

theorem oddPart_shiftedHermite_not_mem {a : ℝ} (ha : a ≠ 0) (n : ℕ) :
    (2 : ℂ)⁻¹ • (shiftedHermiteSchwartz a n - paritySchwartz (shiftedHermiteSchwartz a n)) ∉
      shiftedSpace a := by
  intro hodd
  have h1 : shiftedHermiteSchwartz a n - paritySchwartz (shiftedHermiteSchwartz a n) ∈
      shiftedSpace a := by
    have hs := Submodule.smul_mem (shiftedSpace a) (2 : ℂ) hodd
    rwa [smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul] at hs
  have h2 : shiftedHermiteSchwartz a n ∈ shiftedSpace a :=
    shiftedHermiteVec_coe a n ▸ (shiftedHermiteVec a n).2
  have hsub := Submodule.sub_mem (shiftedSpace a) h2 h1
  rw [sub_sub_cancel] at hsub
  exact paritySchwartz_shiftedHermite_not_mem ha n hsub

/-- No fundamental decomposition of `shiftedSpace a` (`a ≠ 0`) consists of even and odd
functions (`main.tex:1106-1110`). -/
theorem no_evenOdd_fundamentalDecomp {a : ℝ} (ha : a ≠ 0) :
    ¬ ∃ L : FundamentalDecomp (ptShiftedForm a),
      (∀ f ∈ L.posSub, ∀ x : ℝ, f.1 (-x) = f.1 x) ∧
      (∀ f ∈ L.negSub, ∀ x : ℝ, f.1 (-x) = -f.1 x) := by
  rintro ⟨L, hpos, hneg⟩
  let φ₀ := shiftedHermiteVec a 0
  have hsum : L.posProj φ₀ + L.negProj φ₀ = φ₀ := L.posProj_add_negProj φ₀
  have hpar : paritySchwartz φ₀.1 = (L.posProj φ₀ - L.negProj φ₀).1 := by
    ext x
    rw [paritySchwartz_apply]
    nth_rw 1 [← hsum]
    rw [Submodule.coe_add, Submodule.coe_sub, add_apply, sub_apply,
      hpos (L.posProj φ₀) (L.posProj_mem φ₀) x, hneg (L.negProj φ₀) (L.negProj_mem φ₀) x]
    ring
  have hmem : paritySchwartz (shiftedHermiteSchwartz a 0) ∈ shiftedSpace a := by
    rw [← shiftedHermiteVec_coe a 0]
    change paritySchwartz φ₀.1 ∈ shiftedSpace a
    rw [hpar]
    exact (L.posProj φ₀ - L.negProj φ₀).2
  exact paritySchwartz_shiftedHermite_not_mem ha 0 hmem

private lemma norm_modulateSchwartz_toLp (c : ℝ) (f : 𝓢(ℝ, ℂ)) :
    ‖(modulateSchwartz c f).toLp 2 (volume : Measure ℝ)‖ = ‖f.toLp 2 (volume : Measure ℝ)‖ := by
  have hsq : ‖(modulateSchwartz c f).toLp 2 (volume : Measure ℝ)‖ ^ 2 =
      ‖f.toLp 2 (volume : Measure ℝ)‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
      SchwartzMap.inner_toL2_toL2_eq (modulateSchwartz c f) _ (volume : Measure ℝ),
      SchwartzMap.inner_toL2_toL2_eq f f (volume : Measure ℝ)]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, RCLike.inner_apply, modulateSchwartz_apply, map_mul]
    have hunit : starRingEnd ℂ (Complex.exp ((c : ℂ) * (x : ℂ) * Complex.I)) *
        Complex.exp ((c : ℂ) * (x : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_conj, ← Complex.exp_add]
      simp [mul_comm]
    calc
      (Complex.exp ((c : ℂ) * (x : ℂ) * Complex.I) * f x) *
          (starRingEnd ℂ (Complex.exp ((c : ℂ) * (x : ℂ) * Complex.I)) * starRingEnd ℂ (f x)) =
          (starRingEnd ℂ (Complex.exp ((c : ℂ) * (x : ℂ) * Complex.I)) *
            Complex.exp ((c : ℂ) * (x : ℂ) * Complex.I)) *
            (f x * starRingEnd ℂ (f x)) := by ring
      _ = f x * starRingEnd ℂ (f x) := by rw [hunit, one_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private noncomputable def modulateL2Iso (c : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  ((SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure ℝ)).toLinearMap.comp
      (modulateSchwartz c).toLinearMap).extendOfIsometry
    denseRange_schwartzToLp
    (fun f ↦ by
      simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, SchwartzMap.toLpCLM_apply]
      exact norm_modulateSchwartz_toLp c f)

private lemma modulateL2Iso_toLp (c : ℝ) (f : 𝓢(ℝ, ℂ)) :
    modulateL2Iso c (f.toLp 2 (volume : Measure ℝ)) =
      (modulateSchwartz c f).toLp 2 (volume : Measure ℝ) := by
  rw [modulateL2Iso]
  have h := LinearMap.extendOfIsometry_eq
    ((SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure ℝ)).toLinearMap.comp
      (modulateSchwartz c).toLinearMap)
    denseRange_schwartzToLp
    (fun g ↦ by
      simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, SchwartzMap.toLpCLM_apply]
      exact norm_modulateSchwartz_toLp c g)
    f
  simpa only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, SchwartzMap.toLpCLM_apply] using h

private noncomputable def modulateL2 (c : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  LinearIsometryEquiv.ofSurjective (modulateL2Iso c) (fun u ↦ by
    refine ⟨modulateL2Iso (-c) u, ?_⟩
    refine denseRange_schwartzToLp.induction ?_
      (isClosed_eq ((modulateL2Iso c).continuous.comp (modulateL2Iso (-c)).continuous)
        continuous_id) u
    rintro _ ⟨f, rfl⟩
    simp only [SchwartzMap.toLpCLM_apply, modulateL2Iso_toLp]
    have hcomp := DFunLike.congr_fun (modulateSchwartz_add c (-c)) f
    rw [ContinuousLinearMap.comp_apply, add_neg_cancel, modulateSchwartz_zero,
      ContinuousLinearMap.id_apply] at hcomp
    exact congrArg (fun g : 𝓢(ℝ, ℂ) ↦ g.toLp 2 (volume : Measure ℝ)) hcomp.symm)

/-- The subspace `shiftedSpace a` maps onto a dense subset of `L²(ℝ; ℂ)`. -/
theorem shiftedSpace_denseRange_toLp (a : ℝ) :
    DenseRange (fun f : shiftedSpace a ↦ f.1.toLp 2 (volume : Measure ℝ)) := by
  rw [Metric.denseRange_iff]
  intro u r hr
  have hmem : (modulateL2 (-a)).symm u ∈
      closure ((Submodule.span ℂ (Set.range fun n : ℕ ↦
        (hermiteComplexSchwartz n).toLp 2 (volume : Measure ℝ)) :
        Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ))) : Set (Lp ℂ 2 (volume : Measure ℝ))) :=
    dense_span_hermiteComplexSchwartz_toLp.closure_eq.symm ▸ Set.mem_univ _
  obtain ⟨v, hv_mem, hv_dist⟩ := Metric.mem_closure_iff.mp hmem r hr
  rw [SetLike.mem_coe, Finsupp.mem_span_range_iff_exists_finsupp] at hv_mem
  obtain ⟨c, rfl⟩ := hv_mem
  let g : 𝓢(ℝ, ℂ) := ∑ n ∈ c.support, c n • hermiteComplexSchwartz n
  have hg_poly : g ∈ polyGaussianSpace := by
    rw [polyGaussianSpace_def]
    refine Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨n, hermiteSchwartzMapC_def n ▸ hermiteComplexSchwartz_def n ▸ rfl⟩
  have hg_toLp : g.toLp 2 (volume : Measure ℝ) =
      c.sum fun n cn ↦ cn • (hermiteComplexSchwartz n).toLp 2 (volume : Measure ℝ) := by
    simp only [g, Finsupp.sum, ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ), map_sum, map_smul]
  refine ⟨⟨modulateSchwartz (-a) g, (modulateSchwartz_mem_shiftedSpace_iff a g).mpr hg_poly⟩, ?_⟩
  rw [dist_comm]
  dsimp only
  rw [← modulateL2Iso_toLp (-a) g, hg_toLp]
  have hmod :
      modulateL2Iso (-a) (c.sum fun n cn ↦
          cn • (hermiteComplexSchwartz n).toLp 2 (volume : Measure ℝ)) =
        modulateL2 (-a) (c.sum fun n cn ↦
          cn • (hermiteComplexSchwartz n).toLp 2 (volume : Measure ℝ)) := by
    rw [modulateL2]; rfl
  rw [hmod]
  calc
    dist (modulateL2 (-a) (c.sum fun n cn ↦
          cn • (hermiteComplexSchwartz n).toLp 2 (volume : Measure ℝ))) u
        = dist (modulateL2 (-a) (c.sum fun n cn ↦
            cn • (hermiteComplexSchwartz n).toLp 2 (volume : Measure ℝ)))
            (modulateL2 (-a) ((modulateL2 (-a)).symm u)) := by
          rw [LinearIsometryEquiv.apply_symm_apply]
    _ = dist (c.sum fun n cn ↦ cn • (hermiteComplexSchwartz n).toLp 2 (volume : Measure ℝ))
          ((modulateL2 (-a)).symm u) := (modulateL2 (-a)).isometry.dist_eq _ _
    _ < r := by simpa only [dist_comm] using hv_dist

/-- Non-`L²` symmetry theorem (`main.tex:1110-1114`): when `a ≠ 0`, no fundamental decomposition
`M` of `(shiftedSpace a, ptShiftedForm a)` has `M.decompInner` equal to the `L²(ℝ)` inner
product on `shiftedSpace a`. -/
theorem no_fundamentalDecomp_l2_inner {a : ℝ} (ha : a ≠ 0) :
    ¬ ∃ M : FundamentalDecomp (ptShiftedForm a),
      ∀ f g : shiftedSpace a,
        M.decompInner f g =
          ⟪f.1.toLp 2 (volume : Measure ℝ), g.1.toLp 2 (volume : Measure ℝ)⟫_ℂ := by
  rintro ⟨M, hM⟩
  let φ₀ := shiftedHermiteVec a 0
  let u₀ := M.toSymm φ₀
  have horth : ∀ g : shiftedSpace a,
      ⟪u₀.1.toLp 2 (volume : Measure ℝ) -
          (paritySchwartz φ₀.1).toLp 2 (volume : Measure ℝ),
        g.1.toLp 2 (volume : Measure ℝ)⟫_ℂ = 0 := fun g ↦ by
    rw [inner_sub_left, ← hM u₀ g]
    have h1 : M.decompInner u₀ g = ptShiftedForm a φ₀ g := by
      rw [M.decompInner_def, M.toSymm_involutive]
    have h2 : ptShiftedForm a φ₀ g =
        ⟪(paritySchwartz φ₀.1).toLp 2 (volume : Measure ℝ),
          g.1.toLp 2 (volume : Measure ℝ)⟫_ℂ := by
      rw [ptShiftedForm_apply, ptSchwartzForm_eq_l2_inner_parity]
    rw [h1, h2, sub_self]
  let diff : Lp ℂ 2 (volume : Measure ℝ) :=
    u₀.1.toLp 2 (volume : Measure ℝ) - (paritySchwartz φ₀.1).toLp 2 (volume : Measure ℝ)
  have hzero : ∀ v : Lp ℂ 2 (volume : Measure ℝ), ⟪diff, v⟫_ℂ = 0 := fun v ↦
    (shiftedSpace_denseRange_toLp a).induction
      (by rintro _ ⟨g, rfl⟩; exact horth g)
      (isClosed_eq (Continuous.inner continuous_const continuous_id) continuous_const) v
  have hdiff0 : diff = 0 := by
    have hself := hzero diff
    rw [inner_self_eq_zero] at hself
    exact hself
  have heq_lp : (paritySchwartz φ₀.1).toLp 2 (volume : Measure ℝ) =
      u₀.1.toLp 2 (volume : Measure ℝ) := (sub_eq_zero.mp hdiff0).symm
  have heq : paritySchwartz φ₀.1 = u₀.1 :=
    SchwartzMap.injective_toLp 2 (volume : Measure ℝ) heq_lp
  have hmem : paritySchwartz (shiftedHermiteSchwartz a 0) ∈ shiftedSpace a := by
    rw [← shiftedHermiteVec_coe a 0]
    change paritySchwartz φ₀.1 ∈ shiftedSpace a
    rw [heq]
    exact u₀.2
  exact paritySchwartz_shiftedHermite_not_mem ha 0 hmem

end GroupAndNonL2Symmetry

section ShiftedDecompAndOscillator

private noncomputable def shiftedBasis (a : ℝ) : Module.Basis ℕ ℂ (shiftedSpace a) :=
  orthogonalSpanBasis (ptShiftedForm a) (shiftedHermiteVec a) (ptShiftedForm_orth a)
    (ptShiftedForm_unit_norm a) (span_range_shiftedHermiteVec_eq_top a)

private lemma shiftedBasis_apply (a : ℝ) (n : ℕ) : shiftedBasis a n = shiftedHermiteVec a n :=
  orthogonalSpanBasis_apply _ _ _ _ _ n

private noncomputable def polyBasis : Module.Basis ℕ ℂ polyGaussianSpace :=
  orthogonalSpanBasis ptPolyForm hermitePolyVec
    (fun n m hnm ↦ by rw [ptPolyForm_hermite]; simp [hnm])
    (fun n ↦ by
      rw [ptPolyForm_hermite]
      simp only [↓reduceIte]
      have hre : ((-1 : ℂ) ^ n).re = (-1 : ℝ) ^ n := by norm_cast
      rw [hre, abs_pow, abs_neg, abs_one, one_pow])
    span_range_hermitePolyVec_eq_top

private lemma polyBasis_apply (n : ℕ) : polyBasis n = hermitePolyVec n :=
  orthogonalSpanBasis_apply _ _ _ _ _ n

/-- Canonical `ℂ`-linear isomorphism `polyGaussianSpace ≃ₗ[ℂ] shiftedSpace a` matching bases
`f_n ↦ \phi_n`. -/
def shiftedBasisEquiv (a : ℝ) : polyGaussianSpace ≃ₗ[ℂ] shiftedSpace a :=
  polyBasis.equiv (shiftedBasis a) (Equiv.refl ℕ)

@[simp]
theorem shiftedBasisEquiv_hermite (a : ℝ) (n : ℕ) :
    shiftedBasisEquiv a (hermitePolyVec n) = shiftedHermiteVec a n := by
  rw [← polyBasis_apply n, shiftedBasisEquiv, Module.Basis.equiv_apply, Equiv.refl_apply,
    shiftedBasis_apply]

@[simp]
theorem shiftedBasisEquiv_symm_hermite (a : ℝ) (n : ℕ) :
    (shiftedBasisEquiv a).symm (shiftedHermiteVec a n) = hermitePolyVec n := by
  exact (shiftedBasisEquiv a).symm_apply_eq.mpr (shiftedBasisEquiv_hermite a n).symm

theorem ptShiftedForm_shiftedBasisEquiv (a : ℝ) (f g : polyGaussianSpace) :
    ptShiftedForm a (shiftedBasisEquiv a f) (shiftedBasisEquiv a g) = ptPolyForm f g := by
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
    (span_range_hermitePolyVec_eq_top ▸ Submodule.mem_top :
      f ∈ Submodule.span ℂ (Set.range hermitePolyVec))
  obtain ⟨d, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
    (span_range_hermitePolyVec_eq_top ▸ Submodule.mem_top :
      g ∈ Submodule.span ℂ (Set.range hermitePolyVec))
  simp only [Finsupp.sum, map_sum, map_smul, map_smulₛₗ, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, shiftedBasisEquiv_hermite, ptShiftedForm_hermite,
    ptPolyForm_hermite]

/-- Positive subspace `\mathcal{L}_+ = \mathrm{span}\{\phi_{2k}\}` (`main.tex:1118`). -/
def shiftedPosSub (a : ℝ) : Submodule ℂ (shiftedSpace a) :=
  Submodule.span ℂ (Set.range fun k : ℕ ↦ shiftedHermiteVec a (2 * k))

/-- Negative subspace `\mathcal{L}_- = \mathrm{span}\{\phi_{2k+1}\}` (`main.tex:1118`). -/
def shiftedNegSub (a : ℝ) : Submodule ℂ (shiftedSpace a) :=
  Submodule.span ℂ (Set.range fun k : ℕ ↦ shiftedHermiteVec a (2 * k + 1))

theorem shiftedPosSub_def (a : ℝ) :
    shiftedPosSub a = Submodule.span ℂ (Set.range fun k : ℕ ↦ shiftedHermiteVec a (2 * k)) := by
  rw [shiftedPosSub]

theorem shiftedNegSub_def (a : ℝ) :
    shiftedNegSub a =
      Submodule.span ℂ (Set.range fun k : ℕ ↦ shiftedHermiteVec a (2 * k + 1)) := by
  rw [shiftedNegSub]

private lemma map_evenOdd_posSub (a : ℝ) :
    Submodule.map (shiftedBasisEquiv a : polyGaussianSpace →ₗ[ℂ] shiftedSpace a)
        evenOddDecomp.posSub =
      shiftedPosSub a := by
  rw [evenOddDecomp_posSub_eq_span, Submodule.map_span, shiftedPosSub_def]
  congr 1
  ext y
  simp

private lemma map_evenOdd_negSub (a : ℝ) :
    Submodule.map (shiftedBasisEquiv a : polyGaussianSpace →ₗ[ℂ] shiftedSpace a)
        evenOddDecomp.negSub =
      shiftedNegSub a := by
  rw [evenOddDecomp_negSub_eq_span, Submodule.map_span, shiftedNegSub_def]
  congr 1
  ext y
  simp

/-- The orthogonal fundamental decomposition `\mathcal{H} = \mathcal{L}_+ [\dot{+}] \mathcal{L}_-`
of `shiftedSpace a` with `\mathcal{L}_+ = \mathrm{span}\{\phi_{2k}\}` and
`\mathcal{L}_- = \mathrm{span}\{\phi_{2k+1}\}` (`main.tex:1115-1119`). -/
def shiftedDecomp (a : ℝ) : FundamentalDecomp (ptShiftedForm a) where
  posSub := shiftedPosSub a
  negSub := shiftedNegSub a
  pos_pos := by
    rw [← map_evenOdd_posSub a, isPositiveSubspace_iff]
    rintro _ ⟨f, hf, rfl⟩ hne
    have hf0 : f ≠ 0 := fun h0 ↦ hne (by simp [h0])
    change 0 < (ptShiftedForm a (shiftedBasisEquiv a f) (shiftedBasisEquiv a f)).re
    rw [ptShiftedForm_shiftedBasisEquiv]
    exact (isPositiveSubspace_iff.mp evenOddDecomp.pos_pos) f hf hf0
  neg_neg := by
    rw [← map_evenOdd_negSub a, isNegativeSubspace_iff]
    rintro _ ⟨f, hf, rfl⟩ hne
    have hf0 : f ≠ 0 := fun h0 ↦ hne (by simp [h0])
    change (ptShiftedForm a (shiftedBasisEquiv a f) (shiftedBasisEquiv a f)).re < 0
    rw [ptShiftedForm_shiftedBasisEquiv]
    exact (isNegativeSubspace_iff.mp evenOddDecomp.neg_neg) f hf hf0
  ortho := by
    rw [← map_evenOdd_posSub a, ← map_evenOdd_negSub a]
    rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩
    change ptShiftedForm a (shiftedBasisEquiv a f) (shiftedBasisEquiv a g) = 0
    rw [ptShiftedForm_shiftedBasisEquiv]
    exact evenOddDecomp.ortho f hf g hg
  compl := by
    rw [← map_evenOdd_posSub a, ← map_evenOdd_negSub a, isCompl_iff, disjoint_iff, codisjoint_iff]
    constructor
    · rw [eq_bot_iff]
      rintro _ ⟨⟨f, hf, rfl⟩, ⟨g, hg, hfg⟩⟩
      have heq : g = f := (shiftedBasisEquiv a).injective hfg
      have hf0 : f ∈ evenOddDecomp.posSub ⊓ evenOddDecomp.negSub := ⟨hf, heq ▸ hg⟩
      rw [evenOddDecomp.compl.disjoint.eq_bot, Submodule.mem_bot] at hf0
      simp [hf0]
    · rw [eq_top_iff]
      intro y _
      rw [Submodule.mem_sup]
      let f := (shiftedBasisEquiv a).symm y
      refine ⟨shiftedBasisEquiv a (evenOddDecomp.posProj f),
          ⟨evenOddDecomp.posProj f, evenOddDecomp.posProj_mem f, rfl⟩,
        shiftedBasisEquiv a (evenOddDecomp.negProj f),
          ⟨evenOddDecomp.negProj f, evenOddDecomp.negProj_mem f, rfl⟩, ?_⟩
      rw [← map_add, evenOddDecomp.posProj_add_negProj, LinearEquiv.apply_symm_apply]

theorem shiftedDecomp_posSub (a : ℝ) : (shiftedDecomp a).posSub = shiftedPosSub a := by
  rw [shiftedDecomp]

theorem shiftedDecomp_negSub (a : ℝ) : (shiftedDecomp a).negSub = shiftedNegSub a := by
  rw [shiftedDecomp]

@[simp]
theorem shiftedDecomp_toSymm_hermite (a : ℝ) (n : ℕ) :
    (shiftedDecomp a).toSymm (shiftedHermiteVec a n) = (-1 : ℂ) ^ n • shiftedHermiteVec a n := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hmem : shiftedHermiteVec a (2 * k) ∈ (shiftedDecomp a).posSub := by
      rw [shiftedDecomp_posSub, shiftedPosSub_def]
      exact Submodule.subset_span ⟨k, rfl⟩
    rw [← two_mul, (shiftedDecomp a).toSymm_apply, (shiftedDecomp a).posProj_eq_self_of_mem hmem,
      (shiftedDecomp a).negProj_eq_zero_of_mem_pos hmem, sub_zero, pow_mul, neg_one_sq,
      one_pow, one_smul]
  · have hmem : shiftedHermiteVec a (2 * k + 1) ∈ (shiftedDecomp a).negSub := by
      rw [shiftedDecomp_negSub, shiftedNegSub_def]
      exact Submodule.subset_span ⟨k, rfl⟩
    rw [(shiftedDecomp a).toSymm_apply, (shiftedDecomp a).posProj_eq_zero_of_mem_neg hmem,
      (shiftedDecomp a).negProj_eq_self_of_mem hmem, zero_sub, pow_add, pow_mul, neg_one_sq,
      one_pow, pow_one, one_mul, neg_one_smul]

theorem shiftedDecomp_toSymm_shiftedBasisEquiv (a : ℝ) (f : polyGaussianSpace) :
    (shiftedDecomp a).toSymm (shiftedBasisEquiv a f) =
      shiftedBasisEquiv a (evenOddDecomp.toSymm f) := by
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
    (span_range_hermitePolyVec_eq_top ▸ Submodule.mem_top :
      f ∈ Submodule.span ℂ (Set.range hermitePolyVec))
  simp only [Finsupp.sum, map_sum, map_smul, shiftedBasisEquiv_hermite,
    shiftedDecomp_toSymm_hermite, evenOddDecomp_toSymm_eq, parityPoly_hermitePolyVec]

@[simp]
theorem shiftedDecomp_decompInner_shiftedBasisEquiv (a : ℝ) (f g : polyGaussianSpace) :
    (shiftedDecomp a).decompInner (shiftedBasisEquiv a f) (shiftedBasisEquiv a g) =
      evenOddDecomp.decompInner f g := by
  rw [(shiftedDecomp a).decompInner_def, shiftedDecomp_toSymm_shiftedBasisEquiv,
    ptShiftedForm_shiftedBasisEquiv, ← evenOddDecomp.decompInner_def]

@[simp]
theorem shiftedDecomp_decompNorm_shiftedBasisEquiv (a : ℝ) (f : polyGaussianSpace) :
    (shiftedDecomp a).decompNorm (shiftedBasisEquiv a f) = evenOddDecomp.decompNorm f := by
  rw [(shiftedDecomp a).decompNorm_def, evenOddDecomp.decompNorm_def,
    shiftedDecomp_decompInner_shiftedBasisEquiv]

@[simp]
theorem shiftedDecomp_decompInner_hermite (a : ℝ) (n m : ℕ) :
    (shiftedDecomp a).decompInner (shiftedHermiteVec a n) (shiftedHermiteVec a m) =
      if n = m then 1 else 0 := by
  rw [(shiftedDecomp a).decompInner_def, shiftedDecomp_toSymm_hermite, map_smulₛₗ,
    LinearMap.smul_apply, smul_eq_mul, ptShiftedForm_hermite]
  have hconj : starRingEnd ℂ ((-1 : ℂ) ^ n) = (-1 : ℂ) ^ n := by
    rw [map_pow, map_neg, map_one]
  rw [hconj]
  by_cases hnm : n = m
  · subst hnm
    simp only [↓reduceIte, ← mul_pow, neg_mul, neg_neg, one_mul, one_pow]
  · simp [hnm]

private lemma shiftedUnitaryGroup_map_span (a : ℝ) (lam : ℕ → ℂ) (t : ℝ) (idx : ℕ → ℕ) :
    Submodule.map (shiftedUnitaryGroup a lam t : shiftedSpace a →ₗ[ℂ] shiftedSpace a)
        (Submodule.span ℂ (Set.range fun k ↦ shiftedHermiteVec a (idx k))) =
      Submodule.span ℂ (Set.range fun k ↦ shiftedHermiteVec a (idx k)) := by
  rw [Submodule.map_span]
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    simp only [LinearEquiv.coe_coe, shiftedUnitaryGroup_hermite]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    dsimp only
    let z := Complex.exp (-(Complex.I * ((lam (idx k)).im : ℂ) * (t : ℂ)))
    have hmem : (shiftedUnitaryGroup a lam t : shiftedSpace a →ₗ[ℂ] shiftedSpace a)
        (shiftedHermiteVec a (idx k)) ∈
        Submodule.span ℂ
          ((shiftedUnitaryGroup a lam t : shiftedSpace a →ₗ[ℂ] shiftedSpace a) ''
            Set.range fun j ↦ shiftedHermiteVec a (idx j)) :=
      Submodule.subset_span ⟨shiftedHermiteVec a (idx k), ⟨k, rfl⟩, rfl⟩
    have hz := Submodule.smul_mem _ z hmem
    have hmap : z • (shiftedUnitaryGroup a lam t : shiftedSpace a →ₗ[ℂ] shiftedSpace a)
        (shiftedHermiteVec a (idx k)) = shiftedHermiteVec a (idx k) := by
      simp [z, smul_smul, ← Complex.exp_add]
    exact hmap ▸ hz

theorem shiftedUnitaryGroup_preserves_posSub (a : ℝ) (lam : ℕ → ℂ) (t : ℝ) :
    Submodule.map (shiftedUnitaryGroup a lam t : shiftedSpace a →ₗ[ℂ] shiftedSpace a)
        (shiftedDecomp a).posSub =
      (shiftedDecomp a).posSub := by
  rw [shiftedDecomp_posSub, shiftedPosSub_def]
  exact shiftedUnitaryGroup_map_span a lam t (fun k ↦ 2 * k)

theorem shiftedUnitaryGroup_preserves_negSub (a : ℝ) (lam : ℕ → ℂ) (t : ℝ) :
    Submodule.map (shiftedUnitaryGroup a lam t : shiftedSpace a →ₗ[ℂ] shiftedSpace a)
        (shiftedDecomp a).negSub =
      (shiftedDecomp a).negSub := by
  rw [shiftedDecomp_negSub, shiftedNegSub_def]
  exact shiftedUnitaryGroup_map_span a lam t (fun k ↦ 2 * k + 1)

/-- Time-evolved fundamental decomposition of `shiftedSpace a` under `shiftedUnitaryGroup`. -/
def shiftedEvolvedDecomp (a : ℝ) (lam : ℕ → ℂ) (t : ℝ) : FundamentalDecomp (ptShiftedForm a) :=
  evolvedDecomp (shiftedDecomp a) (shiftedUnitaryGroup a lam)
    (shiftedUnitaryGroup_isFormUnitary a lam) t

theorem shiftedEvolvedDecomp_eq (a : ℝ) (lam : ℕ → ℂ) (t : ℝ) :
    shiftedEvolvedDecomp a lam t = shiftedDecomp a := by
  apply FundamentalDecomp.ext
  · rw [shiftedEvolvedDecomp, evolvedDecomp_posSub]
    exact shiftedUnitaryGroup_preserves_posSub a lam t
  · rw [shiftedEvolvedDecomp, evolvedDecomp_negSub]
    exact shiftedUnitaryGroup_preserves_negSub a lam t

theorem shiftedEvolvedDecomp_toSymm_uniformBound (a : ℝ) (lam : ℕ → ℂ) (t : ℝ)
    (f : shiftedSpace a) :
    (shiftedDecomp a).decompNorm ((shiftedEvolvedDecomp a lam t).toSymm f) ≤
      1 * (shiftedDecomp a).decompNorm f := by
  rw [shiftedEvolvedDecomp_eq, (shiftedDecomp a).decompNorm_toSymm (ptShiftedForm_isSymm a),
    one_mul]

private noncomputable def shiftedDecompSpaceEquiv (a : ℝ) :
    DecompSpace ptPolyForm_isSymm evenOddDecomp ≃ₗᵢ[ℂ]
      DecompSpace (ptShiftedForm_isSymm a) (shiftedDecomp a) where
  toFun u := ⟨shiftedBasisEquiv a u.val⟩
  invFun v := ⟨(shiftedBasisEquiv a).symm v.val⟩
  left_inv u := DecompSpace.ext ((shiftedBasisEquiv a).symm_apply_apply u.val)
  right_inv v := DecompSpace.ext ((shiftedBasisEquiv a).apply_symm_apply v.val)
  map_add' u v := by ext; simp [map_add]
  map_smul' c u := by ext; simp [map_smul]
  norm_map' u := by
    change ‖(⟨shiftedBasisEquiv a u.val⟩ :
      DecompSpace (ptShiftedForm_isSymm a) (shiftedDecomp a))‖ = ‖u‖
    simp only [DecompSpace.norm_eq]
    exact shiftedDecomp_decompNorm_shiftedBasisEquiv a u.val

/-- Isometric linear equivalence `DecompExt ptPolyForm_isSymm evenOddDecomp ≃ₗᵢ[ℂ]
DecompExt (ptShiftedForm_isSymm a) (shiftedDecomp a)`. -/
def shiftedDecompExtEquiv (a : ℝ) :
    DecompExt ptPolyForm_isSymm evenOddDecomp ≃ₗᵢ[ℂ]
      DecompExt (ptShiftedForm_isSymm a) (shiftedDecomp a) :=
  (shiftedDecompSpaceEquiv a).completion

@[simp]
theorem shiftedDecompExtEquiv_decompEmbed (a : ℝ) (f : polyGaussianSpace) :
    shiftedDecompExtEquiv a (decompEmbed ptPolyForm_isSymm evenOddDecomp f) =
      decompEmbed (ptShiftedForm_isSymm a) (shiftedDecomp a) (shiftedBasisEquiv a f) := by
  rw [shiftedDecompExtEquiv, decompEmbed_apply, decompEmbed_apply,
    LinearIsometryEquiv.completion_apply_coe]
  rfl

/-- Orthonormal Hilbert basis of `DecompExt (ptShiftedForm_isSymm a) (shiftedDecomp a)` formed by
`decompEmbed (ptShiftedForm_isSymm a) (shiftedDecomp a) (shiftedHermiteVec a n)`. -/
def shiftedDecompBasis (a : ℝ) :
    HilbertBasis ℕ ℂ (DecompExt (ptShiftedForm_isSymm a) (shiftedDecomp a)) :=
  (TauCeti.hermiteHilbertBasis ℂ).mapₗᵢ
    (qhoDecompExtEquivL2.symm.trans (shiftedDecompExtEquiv a))

@[simp]
theorem shiftedDecompBasis_apply (a : ℝ) (n : ℕ) :
    shiftedDecompBasis a n =
      decompEmbed (ptShiftedForm_isSymm a) (shiftedDecomp a) (shiftedHermiteVec a n) := by
  rw [shiftedDecompBasis, HilbertBasis.mapₗᵢ_apply, LinearIsometryEquiv.trans_apply,
    TauCeti.coe_hermiteHilbertBasis, ← hermiteSchwartzMapC_toLp, ← hermitePolyVec_coe,
    ← qhoDecompExtEquivL2_decompEmbed, LinearIsometryEquiv.symm_apply_apply,
    shiftedDecompExtEquiv_decompEmbed, shiftedBasisEquiv_hermite]

/-- The unitary strongly continuous one-parameter group on
`DecompExt (ptShiftedForm_isSymm a) (shiftedDecomp a)` extending `shiftedUnitaryGroup a lam`
(`main.tex:1125-1129`). -/
def shiftedUnitaryGroupExt (a : ℝ) (lam : ℕ → ℂ) :
    TauCeti.Semigroups.StronglyContinuousGroup
      (DecompExt (ptShiftedForm_isSymm a) (shiftedDecomp a)) :=
  TauCeti.ProjValMeasure.pvmUnitaryGroup
    (TauCeti.ProjValMeasure.eigenbasisPVM (shiftedDecompBasis a) fun n : ℕ ↦ (lam n).im)

theorem shiftedUnitaryGroupExt_isUnitary (a : ℝ) (lam : ℕ → ℂ) :
    (shiftedUnitaryGroupExt a lam).IsUnitary :=
  TauCeti.ProjValMeasure.isUnitary_pvmUnitaryGroup _

theorem shiftedUnitaryGroupExt_apply_basis (a : ℝ) (lam : ℕ → ℂ) (t : ℝ) (n : ℕ) :
    shiftedUnitaryGroupExt a lam t (shiftedDecompBasis a n) =
      Complex.exp (Complex.I * (t : ℂ) * ((lam n).im : ℂ)) • shiftedDecompBasis a n := by
  rw [shiftedUnitaryGroupExt, TauCeti.ProjValMeasure.pvmUnitaryGroup_apply]
  have h := TauCeti.ProjValMeasure.integral_eigenbasisPVM_basis (shiftedDecompBasis a)
    (fun k : ℕ ↦ (lam k).im) (TauCeti.ProjValMeasure.expISymbol t) n
  simpa only [TauCeti.ProjValMeasure.expISymbol_apply] using h

theorem shiftedUnitaryGroupExt_extends (a : ℝ) (lam : ℕ → ℂ) (t : ℝ) (f : shiftedSpace a) :
    shiftedUnitaryGroupExt a lam t
        (decompEmbed (ptShiftedForm_isSymm a) (shiftedDecomp a) f) =
      decompEmbed (ptShiftedForm_isSymm a) (shiftedDecomp a) (shiftedUnitaryGroup a lam t f) := by
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
    (span_range_shiftedHermiteVec_eq_top a ▸ Submodule.mem_top :
      f ∈ Submodule.span ℂ (Set.range (shiftedHermiteVec a)))
  simp only [Finsupp.sum, map_sum, map_smul, shiftedUnitaryGroup_hermite]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hsmul :
      shiftedUnitaryGroupExt a lam t
          (c n • decompEmbed (ptShiftedForm_isSymm a) (shiftedDecomp a) (shiftedHermiteVec a n)) =
        c n • shiftedUnitaryGroupExt a lam t
          (decompEmbed (ptShiftedForm_isSymm a) (shiftedDecomp a) (shiftedHermiteVec a n)) :=
    (shiftedUnitaryGroupExt_isUnitary a lam).map_smul t (c n) _
  rw [hsmul, ← shiftedDecompBasis_apply a n, shiftedUnitaryGroupExt_apply_basis,
    shiftedDecompBasis_apply, smul_smul, smul_smul]
  congr 1
  ring

theorem shiftedUnitaryGroupExt_unique (a : ℝ) (lam : ℕ → ℂ) (t : ℝ)
    {T : DecompExt (ptShiftedForm_isSymm a) (shiftedDecomp a) →L[ℝ]
      DecompExt (ptShiftedForm_isSymm a) (shiftedDecomp a)}
    (hT : ∀ f : shiftedSpace a,
      T (decompEmbed (ptShiftedForm_isSymm a) (shiftedDecomp a) f) =
        decompEmbed (ptShiftedForm_isSymm a) (shiftedDecomp a) (shiftedUnitaryGroup a lam t f)) :
    T = shiftedUnitaryGroupExt a lam t := by
  apply ContinuousLinearMap.ext
  intro u
  refine (denseRange_decompEmbed (ptShiftedForm_isSymm a) (shiftedDecomp a)).induction ?_
    (isClosed_eq T.continuous (shiftedUnitaryGroupExt a lam t).continuous) u
  rintro _ ⟨f, rfl⟩
  rw [hT f, shiftedUnitaryGroupExt_extends]

/-- Shifted harmonic oscillator eigenvalues `\lambda_n = i(2n + 1 + a^2)` (`main.tex:1129`). -/
def shiftedEigen (a : ℝ) (n : ℕ) : ℂ :=
  Complex.I * ((2 * n + 1 + a ^ 2 : ℝ) : ℂ)

theorem shiftedEigen_im (a : ℝ) (n : ℕ) : (shiftedEigen a n).im = (2 * n + 1 + a ^ 2 : ℝ) := by
  rw [shiftedEigen, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add]
  norm_cast

theorem isSelfAdjoint_stoneGenerator_shiftedUnitaryGroupExt (a : ℝ) (lam : ℕ → ℂ) :
    IsSelfAdjoint
      ((shiftedUnitaryGroupExt a lam).stoneGenerator (shiftedUnitaryGroupExt_isUnitary a lam)) :=
  TauCeti.Semigroups.StronglyContinuousGroup.isSelfAdjoint_stoneGenerator _ _

theorem shiftedDecompBasis_stoneGenerator_shiftedEigen (a : ℝ) (n : ℕ) :
    ∃ hmem : shiftedDecompBasis a n ∈
        ((shiftedUnitaryGroupExt a (shiftedEigen a)).stoneGenerator
          (shiftedUnitaryGroupExt_isUnitary a (shiftedEigen a))).domain,
      (shiftedUnitaryGroupExt a (shiftedEigen a)).stoneGenerator
          (shiftedUnitaryGroupExt_isUnitary a (shiftedEigen a))
          ⟨shiftedDecompBasis a n, hmem⟩ =
        ((2 * n + 1 + a ^ 2 : ℝ) : ℂ) • shiftedDecompBasis a n := by
  let U := shiftedUnitaryGroupExt a (shiftedEigen a)
  have hd : HasDerivAt (fun t : ℝ ↦ U t (shiftedDecompBasis a n))
      ((Complex.I * ((2 * n + 1 + a ^ 2 : ℝ) : ℂ)) • shiftedDecompBasis a n) 0 := by
    have hfun : (fun t : ℝ ↦ U t (shiftedDecompBasis a n)) =
        fun t : ℝ ↦
          Complex.exp (Complex.I * (t : ℂ) * ((2 * n + 1 + a ^ 2 : ℝ) : ℂ)) •
            shiftedDecompBasis a n := by
      ext1 t
      rw [shiftedUnitaryGroupExt_apply_basis, shiftedEigen_im]
    rw [hfun]
    have hexp : HasDerivAt
        (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * ((2 * n + 1 + a ^ 2 : ℝ) : ℂ)))
        (Complex.I * ((2 * n + 1 + a ^ 2 : ℝ) : ℂ)) 0 := by
      have harg : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ) * ((2 * n + 1 + a ^ 2 : ℝ) : ℂ))
          (Complex.I * ((2 * n + 1 + a ^ 2 : ℝ) : ℂ)) 0 := by
        have ht : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
        have hm := (ht.const_mul Complex.I).mul_const ((2 * n + 1 + a ^ 2 : ℝ) : ℂ)
        simpa only [mul_one] using hm
      simpa only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul, mul_one] using
        harg.cexp
    simpa only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_smul] using
      hexp.smul_const (shiftedDecompBasis a n)
  have hdom := U.mem_domain_of_hasDerivAt_zero hd
  have hsdom : shiftedDecompBasis a n ∈
      (U.stoneGenerator (shiftedUnitaryGroupExt_isUnitary a (shiftedEigen a))).domain := by
    rw [U.stoneGenerator_domain, U.mem_complexDomain_iff]
    exact hdom
  refine ⟨hsdom, ?_⟩
  rw [U.stoneGenerator_apply, U.complexGenerator_apply, U.generator_eq_of_hasDerivAt_zero hd,
    smul_smul, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]

end ShiftedDecompAndOscillator

end Papers.arxiv_2411_04247

end
