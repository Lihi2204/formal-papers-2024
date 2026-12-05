module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruy Coimbra Charão, Ryo Ikehata, "Fast
   energy decay for damped wave equations with a potential and rotational inertia terms",
   arXiv:2412.03091, https://arxiv.org/abs/2412.03091, DOI:
   https://doi.org/10.1016/j.jmaa.2025.129939. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PseudoParabolic.Resolvent1D
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.LinearAlgebra.LinearPMap
public import Papers.arxiv_2412_03091.EnergyConstants
public import TauCeti.Analysis.Normed.Lp.ProdLp
public import TauCeti.Analysis.Semigroups.Basic
public import TauCeti.Analysis.Semigroups.BoundedGenerator.Basic
public import TauCeti.Analysis.Semigroups.CauchyProblem.Basic
public import TauCeti.Analysis.Semigroups.Dissipative.Basic
public import TauCeti.Analysis.Semigroups.GrowthBound

import TauCeti.Analysis.Semigroups.CauchyProblem.Uniqueness
import TauCeti.Analysis.Semigroups.Generation.BoundedPerturbation
import TauCeti.Analysis.Semigroups.Generation.LumerPhillips
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Semigroup Well-Posedness, Regularity, Uniqueness, and Order Compatibility

First-order semigroup formulation on `WithLp 2 (W^{k,2}(ℝ) × W^{k,2}(ℝ))` via the
Lumer–Phillips theorem and the bounded perturbation theorem, yielding unique `C²([0, ∞); H^{m+2})`
classical solutions `waveSol`, `waveSolDt`, and `waveSolDtt` to the damped wave equation with
potential and rotational inertia `(1 - ∂_x²) u_{tt} - ∂_x² u + V u + u_t = 0`.

## Main declarations

* `PhaseSpace`, `waveSkewOp`, `waveSkewOpPMap`, `isDissipative_waveSkewOpPMap`,
  `isMDissipative_waveSkewOpPMap`, `waveSkewContractionSemigroup`.
* `wavePotOp`, `waveDampOp`, `waveTotalOp`, `norm_wavePotOp_le`, `norm_waveDampOp_le`.
* `waveSemigroup`, `waveSemigroup_generator_eq`, `waveSemigroup_domain_eq_top`,
  `waveSemigroup_eq_ofBounded`, `waveSemigroup_hasGrowthBound`.
* `waveOrbit`, `waveSol`, `waveSolDt`, `waveSolDtt`, `hasDerivWithinAt_waveSol`,
  `hasDerivWithinAt_waveSolDt`, `continuousOn_waveSol`, `continuousOn_waveSolDt`,
  `continuousOn_waveSolDtt`, `helmholtzOp1D_waveSolDtt`, `waveSol_unique`, `waveSol_lowerOrder`.

## Source correspondence

* Section 1 (`main.tex:100–111`) and Section 4 Appendix (`main.tex:733–802`): operator matrix
  `A`, bounded perturbations `L_V` and `F`, Lumer–Phillips contraction semigroup, bounded
  perturbation `C₀`-semigroup, `C²([0, ∞); H^k)` regularity for `k = 2, 3, 4`, and uniqueness.

## Formalization Notes

* `wavePotOp` repairs the missing minus sign in `L_V(u, v) = (0, J(V u))` at `main.tex:773`,
  using `(0, -J(V u))` so `U_t = A U + L_V U + F U` matches `(1.1)` (`main.tex:84, 782`).
-/

public section
noncomputable section
namespace Papers.arxiv_2412_03091

open Filter MeasureTheory Set TauCeti TauCeti.Semigroups
open scoped ENNReal NNReal Topology

/-! ### 1. Phase Space `WithLp 2 (H^k × H^k)` and Skew Operator `A` -/

/-- Hilbert-product phase space `H^k(ℝ) × H^k(ℝ)` equipped with the `L²`-product norm. -/
abbrev PhaseSpace (k : ℕ) : Type :=
  WithLp 2 (Wkp (volume : Measure ℝ) ⊤ 2 k × Wkp (volume : Measure ℝ) ⊤ 2 k)

private lemma norm_mkPhasePair_zero_snd_le (k : ℕ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : E →L[ℝ] Wkp (volume : Measure ℝ) ⊤ 2 k) :
    ‖(WithLp.prodContinuousLinearEquiv 2 ℝ (Wkp (volume : Measure ℝ) ⊤ 2 k)
      (Wkp (volume : Measure ℝ) ⊤ 2 k)).symm.toContinuousLinearMap.comp
      ((0 : E →L[ℝ] Wkp (volume : Measure ℝ) ⊤ 2 k).prod g)‖ ≤ ‖g‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg g) fun x ↦ ?_
  change ‖WithLp.toLp 2 ((0 : Wkp (volume : Measure ℝ) ⊤ 2 k), g x)‖ ≤ _
  rw [WithLp.norm_toLp_snd]
  exact g.le_opNorm x

/-- Skew-adjoint principal operator `(u, v) ↦ (v, -u)` on `PhaseSpace k`. -/
def waveSkewOp (k : ℕ) : PhaseSpace k →L[ℝ] PhaseSpace k :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (Wkp (volume : Measure ℝ) ⊤ 2 k)
    (Wkp (volume : Measure ℝ) ⊤ 2 k)).symm.toContinuousLinearMap.comp
    ((WithLp.sndL 2 ℝ _ _).prod (-WithLp.fstL 2 ℝ _ _))

theorem waveSkewOp_apply (k : ℕ) (U : PhaseSpace k) :
    waveSkewOp k U = WithLp.toLp 2 (U.snd, -U.fst) := by
  rw [waveSkewOp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearEquiv.coe_coe, WithLp.prodContinuousLinearEquiv_symm_apply]
  rfl

@[simp, grind =] theorem waveSkewOp_fst (k : ℕ) (U : PhaseSpace k) :
    (waveSkewOp k U).fst = U.snd := by rw [waveSkewOp_apply, WithLp.toLp_fst]

@[simp, grind =] theorem waveSkewOp_snd (k : ℕ) (U : PhaseSpace k) :
    (waveSkewOp k U).snd = -U.fst := by rw [waveSkewOp_apply, WithLp.toLp_snd]

/-- Identification of the second component of `waveSkewOp` with `-J(I - ∂_x²) u` on `H^{m+2}`. -/
theorem waveSkewOp_eq_helmholtz (m : ℕ) (U : PhaseSpace (m + 2)) :
    waveSkewOp (m + 2) U =
      WithLp.toLp 2 (U.snd, -helmholtzResolvent1D 1 one_pos m (helmholtzOp1D 1 m U.fst)) := by
  rw [waveSkewOp_apply, helmholtzResolvent1D_helmholtzOp1D]

/-- Total partial linear operator associated with `waveSkewOp k`. -/
def waveSkewOpPMap (k : ℕ) : PhaseSpace k →ₗ.[ℝ] PhaseSpace k :=
  (waveSkewOp k : PhaseSpace k →ₗ[ℝ] PhaseSpace k).toPMap ⊤

@[simp] theorem waveSkewOpPMap_domain (k : ℕ) : (waveSkewOpPMap k).domain = ⊤ :=
  LinearMap.toPMap_domain _ ⊤

@[simp, grind =] theorem waveSkewOpPMap_apply (k : ℕ) (U : (waveSkewOpPMap k).domain) :
    waveSkewOpPMap k U = waveSkewOp k U.1 :=
  LinearMap.toPMap_apply (waveSkewOp k : PhaseSpace k →ₗ[ℝ] PhaseSpace k) ⊤ U

/-- Exact Pythagorean norm identity `‖λ U - A U‖² = (λ² + 1) ‖U‖²` for `waveSkewOp k`. -/
theorem norm_sq_smul_sub_waveSkewOp (k : ℕ) (l : ℝ) (U : PhaseSpace k) :
    ‖l • U - waveSkewOp k U‖ ^ 2 = (l ^ 2 + 1) * ‖U‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2 U,
    WithLp.sub_fst, WithLp.sub_snd, WithLp.smul_fst, WithLp.smul_snd,
    waveSkewOp_fst, waveSkewOp_snd, sub_neg_eq_add,
    norm_sq_wkp_eq_sum_iterDeriv1D, norm_sq_wkp_eq_sum_iterDeriv1D,
    norm_sq_wkp_eq_sum_iterDeriv1D k U.fst, norm_sq_wkp_eq_sum_iterDeriv1D k U.snd,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : j.1 ≤ k := Nat.lt_succ_iff.mp j.2
  change ‖wkpIterDeriv1D j.1 k hj (l • U.fst - U.snd)‖ ^ 2 +
      ‖wkpIterDeriv1D j.1 k hj (l • U.snd + U.fst)‖ ^ 2 =
    (l ^ 2 + 1) * (‖wkpIterDeriv1D j.1 k hj U.fst‖ ^ 2 + ‖wkpIterDeriv1D j.1 k hj U.snd‖ ^ 2)
  rw [map_sub, map_add, map_smul, map_smul, norm_sub_sq_real, norm_add_sq_real,
    norm_smul, norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs,
    real_inner_smul_left, real_inner_smul_left,
    real_inner_comm (wkpIterDeriv1D j.1 k hj U.snd) (wkpIterDeriv1D j.1 k hj U.fst)]
  ring

/-- Dissipativity of `waveSkewOpPMap k`. -/
theorem isDissipative_waveSkewOpPMap (k : ℕ) : IsDissipative (waveSkewOpPMap k) := by
  rw [isDissipative_iff]
  intro l hl ⟨U, _⟩
  rw [waveSkewOpPMap_apply]
  have hsq : (l * ‖U‖) ^ 2 ≤ ‖l • U - waveSkewOp k U‖ ^ 2 := by
    rw [norm_sq_smul_sub_waveSkewOp]; nlinarith [sq_nonneg ‖U‖]
  nlinarith [mul_nonneg hl.le (norm_nonneg U), norm_nonneg (l • U - waveSkewOp k U)]

/-- Maximal dissipativity of `waveSkewOpPMap k` via explicit inversion of `I - A`. -/
theorem isMDissipative_waveSkewOpPMap (k : ℕ) : IsMDissipative (waveSkewOpPMap k) := by
  refine (isDissipative_waveSkewOpPMap k).isMDissipative zero_lt_one fun G ↦ ?_
  let U : (waveSkewOpPMap k).domain :=
    ⟨WithLp.toLp 2 ((1 / 2 : ℝ) • (G.fst + G.snd), (1 / 2 : ℝ) • (G.snd - G.fst)), trivial⟩
  refine ⟨U, ?_⟩
  dsimp only
  rw [waveSkewOpPMap_apply, WithLp.ext_iff, Prod.ext_iff, WithLp.ofLp_fst, WithLp.ofLp_snd,
    WithLp.ofLp_fst, WithLp.ofLp_snd, WithLp.sub_fst, WithLp.sub_snd, WithLp.smul_fst,
    WithLp.smul_snd, one_smul, one_smul, waveSkewOp_fst, waveSkewOp_snd]
  simp only [U, WithLp.toLp_fst, WithLp.toLp_snd]
  exact ⟨by module, by module⟩

private lemma exists_contractionSemigroup_waveSkewOp (k : ℕ) :
    ∃ S : ContractionSemigroup (PhaseSpace k),
      S.toStronglyContinuousSemigroup.generator = waveSkewOpPMap k :=
  (isMDissipative_waveSkewOpPMap k).exists_contractionSemigroup_generator_eq (by
    rw [waveSkewOpPMap_domain, Submodule.top_coe]; exact dense_univ)

/-- Lumer–Phillips contraction semigroup generated by `waveSkewOpPMap k`. -/
def waveSkewContractionSemigroup (k : ℕ) : ContractionSemigroup (PhaseSpace k) :=
  (exists_contractionSemigroup_waveSkewOp k).choose

/-- Identification of the generator of `waveSkewContractionSemigroup k`. -/
theorem waveSkewContractionSemigroup_generator (k : ℕ) :
    (waveSkewContractionSemigroup k).toStronglyContinuousSemigroup.generator = waveSkewOpPMap k :=
  (exists_contractionSemigroup_waveSkewOp k).choose_spec

/-! ### 2. Bounded Perturbations `L_V`, `F`, and the Solution Semigroup -/

section Perturbations
variable (m : ℕ) (P : Wkp (volume : Measure ℝ) ⊤ 2 m →L[ℝ] Wkp (volume : Measure ℝ) ⊤ 2 m)

/-- Repaired potential perturbation operator `(u, v) ↦ (0, -J(P u))` on `PhaseSpace (m + 2)`. -/
def wavePotOp : PhaseSpace (m + 2) →L[ℝ] PhaseSpace (m + 2) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (Wkp (volume : Measure ℝ) ⊤ 2 (m + 2))
    (Wkp (volume : Measure ℝ) ⊤ 2 (m + 2))).symm.toContinuousLinearMap.comp
    ((0 : PhaseSpace (m + 2) →L[ℝ] Wkp (volume : Measure ℝ) ⊤ 2 (m + 2)).prod
      (-((helmholtzResolvent1D 1 one_pos m).comp
        (P.comp (wkpLowerOrder1D m (m + 2) (by omega)))).comp (WithLp.fstL 2 ℝ _ _)))

@[grind =] theorem wavePotOp_fst (U : PhaseSpace (m + 2)) :
    (wavePotOp m P U).fst = 0 := by
  change (WithLp.toLp 2 ((0 : Wkp (volume : Measure ℝ) ⊤ 2 (m + 2)),
    -helmholtzResolvent1D 1 one_pos m (P (wkpLowerOrder1D m (m + 2) (by omega) U.fst)))).fst = 0
  rw [WithLp.toLp_fst]

@[grind =] theorem wavePotOp_snd (U : PhaseSpace (m + 2)) :
    (wavePotOp m P U).snd =
      -helmholtzResolvent1D 1 one_pos m (P (wkpLowerOrder1D m (m + 2) (by omega) U.fst)) := by
  change (WithLp.toLp 2 ((0 : Wkp (volume : Measure ℝ) ⊤ 2 (m + 2)),
    -helmholtzResolvent1D 1 one_pos m (P (wkpLowerOrder1D m (m + 2) (by omega) U.fst)))).snd = _
  rw [WithLp.toLp_snd]

/-- Damping perturbation operator `(u, v) ↦ (0, -J(v - u))` on `PhaseSpace (m + 2)`. -/
def waveDampOp : PhaseSpace (m + 2) →L[ℝ] PhaseSpace (m + 2) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (Wkp (volume : Measure ℝ) ⊤ 2 (m + 2))
    (Wkp (volume : Measure ℝ) ⊤ 2 (m + 2))).symm.toContinuousLinearMap.comp
    ((0 : PhaseSpace (m + 2) →L[ℝ] Wkp (volume : Measure ℝ) ⊤ 2 (m + 2)).prod
      (-((helmholtzResolvent1D 1 one_pos m).comp (wkpLowerOrder1D m (m + 2) (by omega))).comp
        (WithLp.sndL 2 ℝ _ _ - WithLp.fstL 2 ℝ _ _)))

@[grind =] theorem waveDampOp_fst (U : PhaseSpace (m + 2)) :
    (waveDampOp m U).fst = 0 := by
  change (WithLp.toLp 2 ((0 : Wkp (volume : Measure ℝ) ⊤ 2 (m + 2)),
    -helmholtzResolvent1D 1 one_pos m (wkpLowerOrder1D m (m + 2) (by omega) (U.snd - U.fst)))).fst =
    0
  rw [WithLp.toLp_fst]

@[grind =] theorem waveDampOp_snd (U : PhaseSpace (m + 2)) :
    (waveDampOp m U).snd =
      -helmholtzResolvent1D 1 one_pos m (wkpLowerOrder1D m (m + 2) (by omega) (U.snd - U.fst)) := by
  change (WithLp.toLp 2 ((0 : Wkp (volume : Measure ℝ) ⊤ 2 (m + 2)),
    -helmholtzResolvent1D 1 one_pos m (wkpLowerOrder1D m (m + 2) (by omega) (U.snd - U.fst)))).snd =
    _
  rw [WithLp.toLp_snd]

/-- Total bounded generator `A + L_V + F` on `PhaseSpace (m + 2)`. -/
def waveTotalOp : PhaseSpace (m + 2) →L[ℝ] PhaseSpace (m + 2) :=
  waveSkewOp (m + 2) + wavePotOp m P + waveDampOp m

@[grind =] theorem waveTotalOp_fst (U : PhaseSpace (m + 2)) :
    (waveTotalOp m P U).fst = U.snd := by
  change (waveSkewOp (m + 2) U + wavePotOp m P U + waveDampOp m U).fst = U.snd
  rw [WithLp.add_fst, WithLp.add_fst, waveSkewOp_fst, wavePotOp_fst, waveDampOp_fst,
    add_zero, add_zero]

@[grind =] theorem waveTotalOp_snd (U : PhaseSpace (m + 2)) :
    (waveTotalOp m P U).snd = -U.fst -
      helmholtzResolvent1D 1 one_pos m (P (wkpLowerOrder1D m (m + 2) (by omega) U.fst)) -
      helmholtzResolvent1D 1 one_pos m (wkpLowerOrder1D m (m + 2) (by omega) (U.snd - U.fst)) := by
  change (waveSkewOp (m + 2) U + wavePotOp m P U + waveDampOp m U).snd = _
  rw [WithLp.add_snd, WithLp.add_snd, waveSkewOp_snd, wavePotOp_snd, waveDampOp_snd]
  module

private lemma opNorm_wkpLowerOrder1D_le {a b : ℕ} (hab : a ≤ b) :
    ‖wkpLowerOrder1D a b hab‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
  have hsq : ‖wkpLowerOrder1D a b hab u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [norm_sq_wkp_eq_sum_iterDeriv1D, norm_sq_wkp_eq_sum_iterDeriv1D]
    let f : Fin (b + 1) → ℝ := fun j ↦ ‖wkpIterDeriv1D j.1 b (Nat.lt_succ_iff.mp j.2) u‖ ^ 2
    calc ∑ i : Fin (a + 1), ‖wkpIterDeriv1D i.1 a (Nat.lt_succ_iff.mp i.2)
            (wkpLowerOrder1D a b hab u)‖ ^ 2
        = ∑ i : Fin (a + 1), f ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_succ hab)⟩ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [f]; rw [wkpIterDeriv1D_wkpLowerOrder1D]
      _ = ∑ j ∈ Finset.univ.image (fun i : Fin (a + 1) ↦
            (⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_succ hab)⟩ : Fin (b + 1))), f j := by
          symm; exact Finset.sum_image fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)
      _ ≤ ∑ j : Fin (b + 1), f j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
  nlinarith [norm_nonneg (wkpLowerOrder1D a b hab u), norm_nonneg u]

/-- Operator-norm bound `‖wavePotOp m P‖ ≤ ‖R₁‖ · ‖P‖` on `PhaseSpace (m + 2)`. -/
theorem norm_wavePotOp_le : ‖wavePotOp m P‖ ≤ ‖helmholtzResolvent1D 1 one_pos m‖ * ‖P‖ := by
  refine (norm_mkPhasePair_zero_snd_le (m + 2) _).trans ?_
  rw [norm_neg]
  have hlow := opNorm_wkpLowerOrder1D_le (a := m) (b := m + 2) (by omega)
  let W := Wkp (volume : Measure ℝ) ⊤ 2 (m + 2)
  have hfst : ‖WithLp.fstL 2 ℝ W W‖ ≤ 1 := WithLp.norm_fstL_le_one 2 ℝ W W
  calc ‖((helmholtzResolvent1D 1 one_pos m).comp
          (P.comp (wkpLowerOrder1D m (m + 2) (by omega)))).comp (WithLp.fstL 2 ℝ W W)‖
      ≤ ‖(helmholtzResolvent1D 1 one_pos m).comp
          (P.comp (wkpLowerOrder1D m (m + 2) (by omega)))‖ * ‖WithLp.fstL 2 ℝ W W‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖(helmholtzResolvent1D 1 one_pos m).comp
          (P.comp (wkpLowerOrder1D m (m + 2) (by omega)))‖ * 1 :=
        mul_le_mul_of_nonneg_left hfst (norm_nonneg _)
    _ = ‖(helmholtzResolvent1D 1 one_pos m).comp
          (P.comp (wkpLowerOrder1D m (m + 2) (by omega)))‖ := mul_one _
    _ ≤ ‖helmholtzResolvent1D 1 one_pos m‖ * ‖P.comp (wkpLowerOrder1D m (m + 2) (by omega))‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖helmholtzResolvent1D 1 one_pos m‖ * (‖P‖ * ‖wkpLowerOrder1D m (m + 2) (by omega)‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ ‖helmholtzResolvent1D 1 one_pos m‖ * (‖P‖ * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlow (norm_nonneg P)) (norm_nonneg _)
    _ = ‖helmholtzResolvent1D 1 one_pos m‖ * ‖P‖ := by rw [mul_one]

/-- Concrete norm bound for `wavePotOp 0 (mulWkp0L V hV)` in terms of `‖V‖_∞`. -/
theorem norm_wavePotOp_zero_le (V : ℝ → ℝ) (hV : IsBC V) :
    ‖wavePotOp 0 (mulWkp0L V hV)‖ ≤ Real.sqrt 3 * realSupNorm V := by
  have hres : ‖helmholtzResolvent1D 1 one_pos 0‖ ≤ Real.sqrt 3 := by
    simpa [one_div, inv_one] using opNorm_helmholtzResolvent1D_le 1 one_pos 0
  have hmul := opNorm_mulWkp0L_le V hV
  exact (norm_wavePotOp_le 0 (mulWkp0L V hV)).trans
    (mul_le_mul hres hmul (norm_nonneg _) (Real.sqrt_nonneg 3))

/-- Operator-norm bound `‖waveDampOp m‖ ≤ 2 ‖R₁‖` on `PhaseSpace (m + 2)`. -/
theorem norm_waveDampOp_le : ‖waveDampOp m‖ ≤ 2 * ‖helmholtzResolvent1D 1 one_pos m‖ := by
  refine (norm_mkPhasePair_zero_snd_le (m + 2) _).trans ?_
  rw [norm_neg]
  let W := Wkp (volume : Measure ℝ) ⊤ 2 (m + 2)
  have hcomp := ContinuousLinearMap.opNorm_comp_le
    ((helmholtzResolvent1D 1 one_pos m).comp (wkpLowerOrder1D m (m + 2) (by omega)))
    (WithLp.sndL 2 ℝ W W - WithLp.fstL 2 ℝ W W)
  have hRL : ‖(helmholtzResolvent1D 1 one_pos m).comp
      (wkpLowerOrder1D m (m + 2) (by omega))‖ ≤ ‖helmholtzResolvent1D 1 one_pos m‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_right
      (norm_nonneg _) (opNorm_wkpLowerOrder1D_le (by omega)))
  have hsnd : ‖WithLp.sndL 2 ℝ W W‖ ≤ 1 := WithLp.norm_sndL_le_one 2 ℝ W W
  have hfst : ‖WithLp.fstL 2 ℝ W W‖ ≤ 1 := WithLp.norm_fstL_le_one 2 ℝ W W
  have hdiff : ‖WithLp.sndL 2 ℝ W W - WithLp.fstL 2 ℝ W W‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by linarith)
  calc _ ≤ ‖(helmholtzResolvent1D 1 one_pos m).comp
          (wkpLowerOrder1D m (m + 2) (by omega))‖ *
        ‖WithLp.sndL 2 ℝ W W - WithLp.fstL 2 ℝ W W‖ := hcomp
    _ ≤ ‖helmholtzResolvent1D 1 one_pos m‖ * 2 :=
        mul_le_mul hRL hdiff (norm_nonneg _) (norm_nonneg _)
    _ = 2 * ‖helmholtzResolvent1D 1 one_pos m‖ := mul_comm _ _

private lemma exists_waveSemigroup : ∃ S : StronglyContinuousSemigroup (PhaseSpace (m + 2)),
    S.generator = (waveTotalOp m P : PhaseSpace (m + 2) →ₗ[ℝ] PhaseSpace (m + 2)).toPMap ⊤ := by
  obtain ⟨S, hgen, _⟩ := (waveSkewContractionSemigroup (m + 2)).exists_generator_eq_vadd
    (wavePotOp m P + waveDampOp m)
  refine ⟨S, hgen.trans ?_⟩
  rw [waveSkewContractionSemigroup_generator]
  refine LinearPMap.ext (by simp [LinearPMap.vadd_domain]) fun U hU hU' ↦ ?_
  rw [LinearPMap.vadd_apply]
  change (wavePotOp m P U + waveDampOp m U) + waveSkewOp (m + 2) U =
    waveSkewOp (m + 2) U + wavePotOp m P U + waveDampOp m U
  abel

/-- Strongly continuous solution semigroup on `PhaseSpace (m + 2)` via bounded perturbation. -/
def waveSemigroup : StronglyContinuousSemigroup (PhaseSpace (m + 2)) :=
  (exists_waveSemigroup m P).choose

/-- Generator characterization `(waveSemigroup m P).generator = (waveTotalOp m P).toPMap ⊤`. -/
theorem waveSemigroup_generator_eq : (waveSemigroup m P).generator =
    (waveTotalOp m P : PhaseSpace (m + 2) →ₗ[ℝ] PhaseSpace (m + 2)).toPMap ⊤ :=
  (exists_waveSemigroup m P).choose_spec

/-- Identification `waveSemigroup m P = StronglyContinuousSemigroup.ofBounded (waveTotalOp m P)`. -/
theorem waveSemigroup_eq_ofBounded :
    waveSemigroup m P = StronglyContinuousSemigroup.ofBounded (waveTotalOp m P) :=
  StronglyContinuousSemigroup.eq_ofBounded_of_generator_eq (waveTotalOp m P)
    (waveSemigroup_generator_eq m P)

/-- Domain of the generator of `waveSemigroup m P` is the whole space `⊤`. -/
theorem waveSemigroup_domain_eq_top : (waveSemigroup m P).domain = ⊤ := by
  rw [waveSemigroup_eq_ofBounded, StronglyContinuousSemigroup.ofBounded_domain_eq_top]

/-- Growth bound `(‖waveTotalOp m P‖, 1)` for `waveSemigroup m P`. -/
theorem waveSemigroup_hasGrowthBound :
    (waveSemigroup m P).HasGrowthBound ‖waveTotalOp m P‖ 1 := by
  rw [waveSemigroup_eq_ofBounded]; exact StronglyContinuousSemigroup.ofBounded_hasGrowthBound _

/-! ### 3. Classical Strong Solution `waveSol`, PDE, Uniqueness, and Compatibility -/

variable (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 (m + 2))

/-- First-order semigroup orbit `t ↦ (u(t), u_t(t))` in `PhaseSpace (m + 2)`. -/
def waveOrbit (t : ℝ) : PhaseSpace (m + 2) :=
  (waveSemigroup m P).realOperator t (WithLp.toLp 2 (u₀, u₁))

/-- Strong solution `u(t)` in `W^{m+2,2}(ℝ)` extracted from `waveOrbit`. -/
def waveSol (t : ℝ) : Wkp (volume : Measure ℝ) ⊤ 2 (m + 2) := (waveOrbit m P u₀ u₁ t).fst

/-- Time derivative `u_t(t)` in `W^{m+2,2}(ℝ)` extracted from `waveOrbit`. -/
def waveSolDt (t : ℝ) : Wkp (volume : Measure ℝ) ⊤ 2 (m + 2) := (waveOrbit m P u₀ u₁ t).snd

/-- Second time derivative `u_{tt}(t)` in `W^{m+2,2}(ℝ)`. -/
def waveSolDtt (t : ℝ) : Wkp (volume : Measure ℝ) ⊤ 2 (m + 2) :=
  (waveTotalOp m P (waveOrbit m P u₀ u₁ t)).snd

theorem waveOrbit_def (t : ℝ) :
    waveOrbit m P u₀ u₁ t = (waveSemigroup m P).realOperator t (WithLp.toLp 2 (u₀, u₁)) := by
  unfold waveOrbit; rfl

theorem waveSol_def (t : ℝ) : waveSol m P u₀ u₁ t = (waveOrbit m P u₀ u₁ t).fst := by
  unfold waveSol; rfl

theorem waveSolDt_def (t : ℝ) : waveSolDt m P u₀ u₁ t = (waveOrbit m P u₀ u₁ t).snd := by
  unfold waveSolDt; rfl

theorem waveSolDtt_def (t : ℝ) :
    waveSolDtt m P u₀ u₁ t = (waveTotalOp m P (waveOrbit m P u₀ u₁ t)).snd := by
  unfold waveSolDtt; rfl

@[simp, grind =] theorem waveOrbit_zero : waveOrbit m P u₀ u₁ 0 = WithLp.toLp 2 (u₀, u₁) := by
  rw [waveOrbit_def, StronglyContinuousSemigroup.realOperator_zero_apply]

@[simp, grind =] theorem waveSol_zero : waveSol m P u₀ u₁ 0 = u₀ := by
  rw [waveSol_def, waveOrbit_zero, WithLp.toLp_fst]

@[simp, grind =] theorem waveSolDt_zero : waveSolDt m P u₀ u₁ 0 = u₁ := by
  rw [waveSolDt_def, waveOrbit_zero, WithLp.toLp_snd]

/-- Formula for `waveSolDtt` in terms of `waveSol`, `waveSolDt`, and the Helmholtz resolvent. -/
theorem waveSolDtt_eq (t : ℝ) : waveSolDtt m P u₀ u₁ t = -waveSol m P u₀ u₁ t -
    helmholtzResolvent1D 1 one_pos m
      (P (wkpLowerOrder1D m (m + 2) (by omega) (waveSol m P u₀ u₁ t))) -
    helmholtzResolvent1D 1 one_pos m
      (wkpLowerOrder1D m (m + 2) (by omega) (waveSolDt m P u₀ u₁ t - waveSol m P u₀ u₁ t)) := by
  rw [waveSolDtt_def, waveTotalOp_snd, waveSol_def, waveSolDt_def]

/-- Classical solution predicate of the orbit `waveOrbit m P u₀ u₁` on `[0, ∞)`. -/
theorem isClassicalSolution_waveOrbit : IsClassicalSolution (waveSemigroup m P).generator
    (WithLp.toLp 2 (u₀, u₁)) (waveOrbit m P u₀ u₁) := by
  have hfun : waveOrbit m P u₀ u₁ =
      fun t ↦ (waveSemigroup m P).realOperator t (WithLp.toLp 2 (u₀, u₁)) := rfl
  rw [hfun]
  exact (waveSemigroup m P).isClassicalSolution_realOperator
    ⟨WithLp.toLp 2 (u₀, u₁), by rw [waveSemigroup_domain_eq_top]; trivial⟩

/-- Right differentiability of `waveOrbit` within `[0, ∞)`. -/
theorem hasDerivWithinAt_waveOrbit {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (waveOrbit m P u₀ u₁) (waveTotalOp m P (waveOrbit m P u₀ u₁ t))
      (Set.Ici 0) t := by
  have hd := (isClassicalSolution_waveOrbit m P u₀ u₁).hasDerivWithinAt ht
  let f : PhaseSpace (m + 2) →ₗ[ℝ] PhaseSpace (m + 2) := waveTotalOp m P
  have hut' : waveOrbit m P u₀ u₁ t ∈ (f.toPMap ⊤).domain := trivial
  have hgen := LinearPMap.congr_fun (waveSemigroup_generator_eq m P)
    ((isClassicalSolution_waveOrbit m P u₀ u₁).mem_domain ht) hut'
  have htop : (f.toPMap ⊤) ⟨waveOrbit m P u₀ u₁ t, hut'⟩ =
      waveTotalOp m P (waveOrbit m P u₀ u₁ t) :=
    LinearMap.toPMap_apply f ⊤ ⟨waveOrbit m P u₀ u₁ t, trivial⟩
  rwa [hgen, htop] at hd

/-- Continuity of `waveOrbit` on `[0, ∞)`. -/
theorem continuousOn_waveOrbit : ContinuousOn (waveOrbit m P u₀ u₁) (Set.Ici 0) :=
  (isClassicalSolution_waveOrbit m P u₀ u₁).continuousOn

/-- Continuity of `waveSol` on `[0, ∞)`. -/
theorem continuousOn_waveSol : ContinuousOn (waveSol m P u₀ u₁) (Set.Ici 0) :=
  (WithLp.fstL 2 ℝ (Wkp (volume : Measure ℝ) ⊤ 2 (m + 2))
    (Wkp (volume : Measure ℝ) ⊤ 2 (m + 2))).continuous.comp_continuousOn
    (continuousOn_waveOrbit m P u₀ u₁)

/-- Continuity of `waveSolDt` on `[0, ∞)`. -/
theorem continuousOn_waveSolDt : ContinuousOn (waveSolDt m P u₀ u₁) (Set.Ici 0) :=
  (WithLp.sndL 2 ℝ (Wkp (volume : Measure ℝ) ⊤ 2 (m + 2))
    (Wkp (volume : Measure ℝ) ⊤ 2 (m + 2))).continuous.comp_continuousOn
    (continuousOn_waveOrbit m P u₀ u₁)

/-- Continuity of `waveSolDtt` on `[0, ∞)`. -/
theorem continuousOn_waveSolDtt : ContinuousOn (waveSolDtt m P u₀ u₁) (Set.Ici 0) :=
  ((WithLp.sndL 2 ℝ (Wkp (volume : Measure ℝ) ⊤ 2 (m + 2))
    (Wkp (volume : Measure ℝ) ⊤ 2 (m + 2))).comp (waveTotalOp m P)).continuous.comp_continuousOn
    (continuousOn_waveOrbit m P u₀ u₁)

/-- Time derivative of `waveSol` within `[0, ∞)` is `waveSolDt`. -/
theorem hasDerivWithinAt_waveSol {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (waveSol m P u₀ u₁) (waveSolDt m P u₀ u₁ t) (Set.Ici 0) t := by
  have hfst := (WithLp.fstL 2 ℝ (Wkp (volume : Measure ℝ) ⊤ 2 (m + 2))
    (Wkp (volume : Measure ℝ) ⊤ 2 (m + 2))).hasFDerivAt.comp_hasDerivWithinAt t
    (hasDerivWithinAt_waveOrbit m P u₀ u₁ ht)
  change HasDerivWithinAt (fun s ↦ (waveOrbit m P u₀ u₁ s).fst)
    ((waveTotalOp m P (waveOrbit m P u₀ u₁ t)).fst) (Set.Ici 0) t at hfst
  have hfun : (fun s ↦ (waveOrbit m P u₀ u₁ s).fst) = waveSol m P u₀ u₁ := rfl
  rwa [hfun, waveTotalOp_fst, ← waveSolDt_def] at hfst

/-- Time derivative of `waveSolDt` within `[0, ∞)` is `waveSolDtt`. -/
theorem hasDerivWithinAt_waveSolDt {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (waveSolDt m P u₀ u₁) (waveSolDtt m P u₀ u₁ t) (Set.Ici 0) t := by
  have hsnd := (WithLp.sndL 2 ℝ (Wkp (volume : Measure ℝ) ⊤ 2 (m + 2))
    (Wkp (volume : Measure ℝ) ⊤ 2 (m + 2))).hasFDerivAt.comp_hasDerivWithinAt t
    (hasDerivWithinAt_waveOrbit m P u₀ u₁ ht)
  change HasDerivWithinAt (fun s ↦ (waveOrbit m P u₀ u₁ s).snd)
    ((waveTotalOp m P (waveOrbit m P u₀ u₁ t)).snd) (Set.Ici 0) t at hsnd
  have hfun : (fun s ↦ (waveOrbit m P u₀ u₁ s).snd) = waveSolDt m P u₀ u₁ := rfl
  rwa [hfun, ← waveSolDtt_def] at hsnd

/-- Growth bound for the difference of two `waveOrbit` trajectories. -/
theorem norm_waveOrbit_sub_le (v₀ v₁ : Wkp (volume : Measure ℝ) ⊤ 2 (m + 2)) {t T : ℝ}
    (ht : 0 ≤ t) (htT : t ≤ T) : ‖waveOrbit m P u₀ u₁ t - waveOrbit m P v₀ v₁ t‖ ≤
      Real.exp (‖waveTotalOp m P‖ * T) * ‖WithLp.toLp 2 (u₀ - v₀, u₁ - v₁)‖ := by
  rw [waveOrbit_def, waveOrbit_def, ← map_sub, ← WithLp.toLp_sub, Prod.mk_sub_mk]
  refine ((waveSemigroup m P).realOperator t).le_opNorm _ |>.trans ?_
  have hb := (waveSemigroup_hasGrowthBound m P).norm_le_mul_exp_max_zero_mul_of_le ht htT
  rw [one_mul, max_eq_left (norm_nonneg (waveTotalOp m P))] at hb
  exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)

/-- Growth bound for `‖waveSol_u(t) - waveSol_v(t)‖` and `‖waveSolDt_u(t) - waveSolDt_v(t)‖`. -/
theorem norm_waveSol_sub_le (v₀ v₁ : Wkp (volume : Measure ℝ) ⊤ 2 (m + 2)) {t T : ℝ}
    (ht : 0 ≤ t) (htT : t ≤ T) :
    ‖waveSol m P u₀ u₁ t - waveSol m P v₀ v₁ t‖ ≤
      Real.exp (‖waveTotalOp m P‖ * T) * (‖u₀ - v₀‖ + ‖u₁ - v₁‖) ∧
    ‖waveSolDt m P u₀ u₁ t - waveSolDt m P v₀ v₁ t‖ ≤
      Real.exp (‖waveTotalOp m P‖ * T) * (‖u₀ - v₀‖ + ‖u₁ - v₁‖) := by
  have h0 := norm_waveOrbit_sub_le m P u₀ u₁ v₀ v₁ ht htT
  have hnorm : ‖WithLp.toLp 2 (u₀ - v₀, u₁ - v₁)‖ ≤ ‖u₀ - v₀‖ + ‖u₁ - v₁‖ := by
    have h1 := WithLp.prod_norm_le_norm_fst_add_norm_snd (WithLp.toLp 2 (u₀ - v₀, u₁ - v₁))
    simpa [WithLp.toLp_fst, WithLp.toLp_snd] using h1
  have horb := h0.trans (mul_le_mul_of_nonneg_left hnorm (Real.exp_pos _).le)
  refine ⟨?_, ?_⟩
  · rw [waveSol_def, waveSol_def, ← WithLp.sub_fst]
    exact le_trans (WithLp.norm_fst_le _ (waveOrbit m P u₀ u₁ t - waveOrbit m P v₀ v₁ t)) horb
  · rw [waveSolDt_def, waveSolDt_def, ← WithLp.sub_snd]
    exact le_trans (WithLp.norm_snd_le _ (waveOrbit m P u₀ u₁ t - waveOrbit m P v₀ v₁ t)) horb

private lemma lowerOrder_lowerOrder_eq (m : ℕ) (w : Wkp (volume : Measure ℝ) ⊤ 2 (m + 2)) :
    Wkp.lowerOrder m (Wkp.lowerOrder (m + 1) w) = wkpLowerOrder1D m (m + 2) (by omega) w :=
  wkpValue1D_injective m (by
    rw [wkpValue1D_lowerOrder, wkpValue1D_lowerOrder, wkpValue1D_wkpLowerOrder1D])

/-- Exact Sobolev PDE `(1 - ∂_x²) u_{tt} - ∂_x² u + P u + u_t = 0` in `W^{m,2}(ℝ)`. -/
theorem helmholtzOp1D_waveSolDtt (t : ℝ) : helmholtzOp1D 1 m (waveSolDtt m P u₀ u₁ t) -
    wkpDeriv1D m (wkpDeriv1D (m + 1) (waveSol m P u₀ u₁ t)) +
    P (wkpLowerOrder1D m (m + 2) (by omega) (waveSol m P u₀ u₁ t)) +
    wkpLowerOrder1D m (m + 2) (by omega) (waveSolDt m P u₀ u₁ t) = 0 := by
  rw [waveSolDtt_eq, map_sub, map_sub, map_neg, helmholtzOp1D_helmholtzResolvent1D,
    helmholtzOp1D_helmholtzResolvent1D, helmholtzOp1D_apply, lowerOrder_lowerOrder_eq,
    one_smul, map_sub]
  abel

/-- Almost-everywhere pointwise PDE identity `u_{tt} - Δu_{tt} - Δu + V u + u_t = 0` in `L²(ℝ)`
when `P` represents multiplication by `V`. -/
theorem waveSol_pde_ae (V : ℝ → ℝ) (hV : IsBC V)
    (hP : ∀ w : Wkp (volume : Measure ℝ) ⊤ 2 m,
      wkpValue1D m (P w) = mulLp0L V hV (wkpValue1D m w)) (t : ℝ) :
    (fun x : ℝ ↦ wkpValue1D (m + 2) (waveSolDtt m P u₀ u₁ t) x -
      wkpIterDeriv1D 2 (m + 2) (by omega) (waveSolDtt m P u₀ u₁ t) x -
      wkpIterDeriv1D 2 (m + 2) (by omega) (waveSol m P u₀ u₁ t) x +
      V x * wkpValue1D (m + 2) (waveSol m P u₀ u₁ t) x +
      wkpValue1D (m + 2) (waveSolDt m P u₀ u₁ t) x) =ᵐ[volume] 0 := by
  have hpde := congrArg (fun z ↦ (wkpValue1D m z : ℝ → ℝ)) (helmholtzOp1D_waveSolDtt m P u₀ u₁ t)
  rw [map_add, map_add, map_sub, helmholtzOp1D_apply, map_sub, lowerOrder_lowerOrder_eq,
    wkpValue1D_wkpLowerOrder1D, one_smul, hP, wkpValue1D_wkpLowerOrder1D,
    wkpValue1D_wkpLowerOrder1D, map_zero] at hpde
  have hd2 (w : Wkp (volume : Measure ℝ) ⊤ 2 (m + 2)) :
      wkpValue1D m (wkpDeriv1D m (wkpDeriv1D (m + 1) w)) = wkpIterDeriv1D 2 (m + 2) (by omega) w :=
    by rw [wkpIterDeriv1D_succ_apply, wkpIterDeriv1D_succ_apply, wkpIterDeriv1D_zero]
  rw [hd2, hd2] at hpde
  filter_upwards [EventuallyEq.of_eq hpde, Lp.coeFn_add
      (wkpValue1D (m + 2) (waveSolDtt m P u₀ u₁ t) -
        wkpIterDeriv1D 2 (m + 2) (by omega) (waveSolDtt m P u₀ u₁ t) -
        wkpIterDeriv1D 2 (m + 2) (by omega) (waveSol m P u₀ u₁ t) +
        mulLp0L V hV (wkpValue1D (m + 2) (waveSol m P u₀ u₁ t)))
      (wkpValue1D (m + 2) (waveSolDt m P u₀ u₁ t)),
    Lp.coeFn_add
      (wkpValue1D (m + 2) (waveSolDtt m P u₀ u₁ t) -
        wkpIterDeriv1D 2 (m + 2) (by omega) (waveSolDtt m P u₀ u₁ t) -
        wkpIterDeriv1D 2 (m + 2) (by omega) (waveSol m P u₀ u₁ t))
      (mulLp0L V hV (wkpValue1D (m + 2) (waveSol m P u₀ u₁ t))),
    Lp.coeFn_sub
      (wkpValue1D (m + 2) (waveSolDtt m P u₀ u₁ t) -
        wkpIterDeriv1D 2 (m + 2) (by omega) (waveSolDtt m P u₀ u₁ t))
      (wkpIterDeriv1D 2 (m + 2) (by omega) (waveSol m P u₀ u₁ t)),
    Lp.coeFn_sub (wkpValue1D (m + 2) (waveSolDtt m P u₀ u₁ t))
      (wkpIterDeriv1D 2 (m + 2) (by omega) (waveSolDtt m P u₀ u₁ t)),
    mulLp0L_ae V hV (wkpValue1D (m + 2) (waveSol m P u₀ u₁ t)),
    Lp.coeFn_zero ℝ 2 volume] with x h0 h1 h2 h3 h4 h5 h6
  rw [← h6, ← h0, h1, Pi.add_apply, h2, Pi.add_apply, h3, Pi.sub_apply, h4, Pi.sub_apply, h5]

/-- Uniqueness of classical `C²([0, ∞); H^{m+2})` solutions to
`(1 - ∂_x²) u_{tt} - ∂_x² u + P u + u_t = 0`. -/
theorem waveSol_unique {u v w : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 (m + 2)}
    (hu0 : u 0 = u₀) (hv0 : v 0 = u₁) (hw_cont : ContinuousOn w (Set.Ici 0))
    (hu_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt u (v t) (Set.Ici 0) t)
    (hv_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt v (w t) (Set.Ici 0) t)
    (hpde : ∀ t : ℝ, 0 ≤ t → helmholtzOp1D 1 m (w t) -
      wkpDeriv1D m (wkpDeriv1D (m + 1) (u t)) + P (wkpLowerOrder1D m (m + 2) (by omega) (u t)) +
      wkpLowerOrder1D m (m + 2) (by omega) (v t) = 0) :
    ∀ t : ℝ, 0 ≤ t → u t = waveSol m P u₀ u₁ t ∧ v t = waveSolDt m P u₀ u₁ t := by
  let z : ℝ → PhaseSpace (m + 2) := fun t ↦ WithLp.toLp 2 (u t, v t)
  let z' : ℝ → PhaseSpace (m + 2) := fun t ↦ WithLp.toLp 2 (v t, w t)
  have hz' : ContinuousOn z' (Set.Ici 0) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (Wkp (volume : Measure ℝ) ⊤ 2 (m + 2))
      (Wkp (volume : Measure ℝ) ⊤ 2 (m + 2))).symm.continuous.comp_continuousOn
      (ContinuousOn.prodMk (fun t ht ↦ (hv_deriv t ht).continuousWithinAt) hw_cont)
  have hcl : IsClassicalSolution (waveSemigroup m P).generator (WithLp.toLp 2 (u₀, u₁)) z := by
    rw [isClassicalSolution_iff]
    refine ⟨by simp [z, hu0, hv0], z', hz', fun t ht ↦ ?_⟩
    have hut : z t ∈ (waveSemigroup m P).generator.domain := by
      rw [StronglyContinuousSemigroup.generator_domain, waveSemigroup_domain_eq_top]; trivial
    refine ⟨hut, ?_, ?_⟩
    · have hpair : HasDerivWithinAt (fun s ↦ (u s, v s)) (v t, w t) (Set.Ici 0) t :=
        (hu_deriv t ht).prodMk (hv_deriv t ht)
      exact (WithLp.prodContinuousLinearEquiv 2 ℝ (Wkp (volume : Measure ℝ) ⊤ 2 (m + 2))
        (Wkp (volume : Measure ℝ) ⊤ 2 (m + 2))).symm.toContinuousLinearMap.hasFDerivAt
        |>.comp_hasDerivWithinAt t hpair
    · let f : PhaseSpace (m + 2) →ₗ[ℝ] PhaseSpace (m + 2) := waveTotalOp m P
      have hut' : z t ∈ (f.toPMap ⊤).domain := trivial
      have hgen := LinearPMap.congr_fun (waveSemigroup_generator_eq m P) hut hut'
      have htop : (f.toPMap ⊤) ⟨z t, hut'⟩ = waveTotalOp m P (z t) :=
        LinearMap.toPMap_apply f ⊤ ⟨z t, trivial⟩
      rw [hgen, htop, WithLp.ext_iff, Prod.ext_iff, WithLp.ofLp_fst, WithLp.ofLp_snd,
        WithLp.ofLp_fst, WithLp.ofLp_snd]
      refine ⟨?_, ?_⟩
      · dsimp only [z, z']
        rw [waveTotalOp_fst, WithLp.toLp_fst, WithLp.toLp_snd]
      · dsimp only [z, z']
        rw [waveTotalOp_snd, WithLp.toLp_fst, WithLp.toLp_snd, WithLp.toLp_snd]
        have heq := congrArg (helmholtzResolvent1D 1 one_pos m) (hpde t ht)
        rw [map_add, map_add, map_sub, map_zero, helmholtzResolvent1D_helmholtzOp1D] at heq
        have h1 := congrArg (helmholtzResolvent1D 1 one_pos m) (helmholtzOp1D_apply 1 m (u t))
        rw [helmholtzResolvent1D_helmholtzOp1D, lowerOrder_lowerOrder_eq, one_smul, map_sub] at h1
        have hR : -helmholtzResolvent1D 1 one_pos m (wkpDeriv1D m (wkpDeriv1D (m + 1) (u t))) +
            helmholtzResolvent1D 1 one_pos m (wkpLowerOrder1D m (m + 2) (by omega) (u t)) =
            u t := by
          rw [neg_add_eq_sub]; exact h1.symm
        have hv_sub : wkpLowerOrder1D m (m + 2) (by omega) (v t) =
            wkpLowerOrder1D m (m + 2) (by omega) (u t) +
              wkpLowerOrder1D m (m + 2) (by omega) (v t - u t) := by
          rw [map_sub]; abel
        rw [hv_sub, map_add] at heq
        have hsum : w t + (u t +
            helmholtzResolvent1D 1 one_pos m (P (wkpLowerOrder1D m (m + 2) (by omega) (u t))) +
            helmholtzResolvent1D 1 one_pos m
              (wkpLowerOrder1D m (m + 2) (by omega) (v t - u t))) = 0 := by
          calc w t + (u t +
                helmholtzResolvent1D 1 one_pos m (P (wkpLowerOrder1D m (m + 2) (by omega) (u t))) +
                helmholtzResolvent1D 1 one_pos m
                  (wkpLowerOrder1D m (m + 2) (by omega) (v t - u t)))
              = w t + ((-helmholtzResolvent1D 1 one_pos m
                    (wkpDeriv1D m (wkpDeriv1D (m + 1) (u t))) +
                  helmholtzResolvent1D 1 one_pos m (wkpLowerOrder1D m (m + 2) (by omega) (u t))) +
                  helmholtzResolvent1D 1 one_pos m
                    (P (wkpLowerOrder1D m (m + 2) (by omega) (u t))) +
                  helmholtzResolvent1D 1 one_pos m
                    (wkpLowerOrder1D m (m + 2) (by omega) (v t - u t))) := by rw [hR]
            _ = w t - helmholtzResolvent1D 1 one_pos m (wkpDeriv1D m (wkpDeriv1D (m + 1) (u t))) +
                  helmholtzResolvent1D 1 one_pos m
                    (P (wkpLowerOrder1D m (m + 2) (by omega) (u t))) +
                  (helmholtzResolvent1D 1 one_pos m (wkpLowerOrder1D m (m + 2) (by omega) (u t)) +
                    helmholtzResolvent1D 1 one_pos m
                      (wkpLowerOrder1D m (m + 2) (by omega) (v t - u t))) := by abel
            _ = 0 := heq
        have hneg := eq_neg_of_add_eq_zero_left hsum
        rw [hneg]; abel_nf
  intro t ht
  have heq := (hcl.unique ((isClassicalSolution_waveOrbit m P u₀ u₁))) ht
  exact ⟨congrArg WithLp.fst heq, congrArg WithLp.snd heq⟩

end Perturbations

private lemma wkpValue1D_helmholtzOp1D (α : ℝ) (k : ℕ)
    (w : Wkp (volume : Measure ℝ) ⊤ 2 (k + 2)) :
    wkpValue1D k (helmholtzOp1D α k w) =
      wkpValue1D (k + 2) w - α • wkpIterDeriv1D 2 (k + 2) (by omega) w := by
  rw [helmholtzOp1D_apply, map_sub, map_smul, wkpValue1D_lowerOrder, wkpValue1D_lowerOrder,
    ← wkpIterDeriv1D_zero k (Nat.zero_le k), ← wkpIterDeriv1D_succ_apply 0 k (by omega),
    ← wkpIterDeriv1D_succ_apply 1 (k + 1) (by omega)]

private lemma wkpLowerOrder1D_helmholtzOp1D (α : ℝ) {m' m : ℕ} (hmm : m' ≤ m)
    (w : Wkp (volume : Measure ℝ) ⊤ 2 (m + 2)) :
    wkpLowerOrder1D m' m hmm (helmholtzOp1D α m w) =
      helmholtzOp1D α m' (wkpLowerOrder1D (m' + 2) (m + 2) (by omega) w) := by
  apply wkpValue1D_injective m'
  rw [wkpValue1D_wkpLowerOrder1D, wkpValue1D_helmholtzOp1D, wkpValue1D_helmholtzOp1D,
    wkpValue1D_wkpLowerOrder1D, wkpIterDeriv1D_wkpLowerOrder1D]

/-- Lower-order compatibility of `waveSol` and `waveSolDt` whenever `P'` intertwines `P` along
`wkpLowerOrder1D m' m h`. -/
theorem waveSol_lowerOrder {m' m : ℕ} (hmm : m' ≤ m)
    {P' : Wkp (volume : Measure ℝ) ⊤ 2 m' →L[ℝ] Wkp (volume : Measure ℝ) ⊤ 2 m'}
    {P : Wkp (volume : Measure ℝ) ⊤ 2 m →L[ℝ] Wkp (volume : Measure ℝ) ⊤ 2 m}
    (hP : ∀ w : Wkp (volume : Measure ℝ) ⊤ 2 m,
      wkpLowerOrder1D m' m hmm (P w) = P' (wkpLowerOrder1D m' m hmm w))
    (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 (m + 2)) {t : ℝ} (ht : 0 ≤ t) :
    wkpLowerOrder1D (m' + 2) (m + 2) (by omega) (waveSol m P u₀ u₁ t) =
      waveSol m' P' (wkpLowerOrder1D (m' + 2) (m + 2) (by omega) u₀)
        (wkpLowerOrder1D (m' + 2) (m + 2) (by omega) u₁) t ∧
    wkpLowerOrder1D (m' + 2) (m + 2) (by omega) (waveSolDt m P u₀ u₁ t) =
      waveSolDt m' P' (wkpLowerOrder1D (m' + 2) (m + 2) (by omega) u₀)
        (wkpLowerOrder1D (m' + 2) (m + 2) (by omega) u₁) t := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmm
  let L := wkpLowerOrder1D (m' + 2) (m' + d + 2) (by omega)
  let L' := wkpLowerOrder1D m' (m' + d) (by omega)
  have hpde : ∀ s : ℝ, 0 ≤ s → helmholtzOp1D 1 m' (L (waveSolDtt (m' + d) P u₀ u₁ s)) -
      wkpDeriv1D m' (wkpDeriv1D (m' + 1) (L (waveSol (m' + d) P u₀ u₁ s))) +
      P' (wkpLowerOrder1D m' (m' + 2) (by omega) (L (waveSol (m' + d) P u₀ u₁ s))) +
      wkpLowerOrder1D m' (m' + 2) (by omega) (L (waveSolDt (m' + d) P u₀ u₁ s)) = 0 := fun s _ ↦ by
    have h0 := congrArg L' (helmholtzOp1D_waveSolDtt (m' + d) P u₀ u₁ s)
    rw [map_add, map_add, map_sub, map_zero, wkpLowerOrder1D_helmholtzOp1D 1 hmm, hP] at h0
    have hd2 : L' (wkpDeriv1D (m' + d) (wkpDeriv1D (m' + d + 1) (waveSol (m' + d) P u₀ u₁ s))) =
        wkpDeriv1D m' (wkpDeriv1D (m' + 1) (L (waveSol (m' + d) P u₀ u₁ s))) := by
      apply wkpValue1D_injective m'
      have hL2 := wkpIterDeriv1D_wkpLowerOrder1D (j := 2) (m := m' + 2) (k := m' + d + 2)
        (by omega) (by omega) (waveSol (m' + d) P u₀ u₁ s)
      rw [← wkpIterDeriv1D_zero m' (Nat.zero_le m'), wkpIterDeriv1D_wkpLowerOrder1D,
        ← wkpIterDeriv1D_succ_apply 0 (m' + d) (by omega),
        ← wkpIterDeriv1D_succ_apply 1 (m' + d + 1) (by omega),
        ← wkpIterDeriv1D_succ_apply 0 m' (by omega),
        ← wkpIterDeriv1D_succ_apply 1 (m' + 1) (by omega)]
      exact hL2.symm
    dsimp only [L, L'] at h0 ⊢
    rw [hd2, wkpLowerOrder1D_comp, wkpLowerOrder1D_comp] at h0
    rw [wkpLowerOrder1D_comp, wkpLowerOrder1D_comp]
    exact h0
  exact waveSol_unique m' P' (L u₀) (L u₁)
    (by simp [L]) (by simp [L])
    (L.continuous.comp_continuousOn (continuousOn_waveSolDtt (m' + d) P u₀ u₁))
    (fun s hs ↦
      L.hasFDerivAt.comp_hasDerivWithinAt s (hasDerivWithinAt_waveSol (m' + d) P u₀ u₁ hs))
    (fun s hs ↦ L.hasFDerivAt.comp_hasDerivWithinAt s
      (hasDerivWithinAt_waveSolDt (m' + d) P u₀ u₁ hs))
    hpde t ht

/-- Lower-order compatibility between `H³` (`mulWkp1L`) and `H²` (`mulWkp0L`) solutions. -/
theorem waveSol_three_lowerOrder_two (V : ℝ → ℝ) (hV : IsBC1 V)
    (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 3) {t : ℝ} (ht : 0 ≤ t) :
    wkpLowerOrder1D 2 3 (by omega) (waveSol 1 (mulWkp1L V hV) u₀ u₁ t) =
      waveSol 0 (mulWkp0L V hV.isBC) (wkpLowerOrder1D 2 3 (by omega) u₀)
        (wkpLowerOrder1D 2 3 (by omega) u₁) t ∧
    wkpLowerOrder1D 2 3 (by omega) (waveSolDt 1 (mulWkp1L V hV) u₀ u₁ t) =
      waveSolDt 0 (mulWkp0L V hV.isBC) (wkpLowerOrder1D 2 3 (by omega) u₀)
        (wkpLowerOrder1D 2 3 (by omega) u₁) t :=
  waveSol_lowerOrder (m' := 0) (m := 1) (by omega) (fun w ↦ wkpLowerOrder1D_mulWkp1L V hV w)
    u₀ u₁ ht

/-- Lower-order compatibility between `H⁴` (`mulWkp2L`) and `H³` (`mulWkp1L`) solutions. -/
theorem waveSol_four_lowerOrder_three (V : ℝ → ℝ) (hV : IsBC2 V)
    (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 4) {t : ℝ} (ht : 0 ≤ t) :
    wkpLowerOrder1D 3 4 (by omega) (waveSol 2 (mulWkp2L V hV) u₀ u₁ t) =
      waveSol 1 (mulWkp1L V hV.isBC1) (wkpLowerOrder1D 3 4 (by omega) u₀)
        (wkpLowerOrder1D 3 4 (by omega) u₁) t ∧
    wkpLowerOrder1D 3 4 (by omega) (waveSolDt 2 (mulWkp2L V hV) u₀ u₁ t) =
      waveSolDt 1 (mulWkp1L V hV.isBC1) (wkpLowerOrder1D 3 4 (by omega) u₀)
        (wkpLowerOrder1D 3 4 (by omega) u₁) t :=
  waveSol_lowerOrder (m' := 1) (m := 2) (by omega) (fun w ↦ wkpLowerOrder1D_mulWkp2L V hV w)
    u₀ u₁ ht

end Papers.arxiv_2412_03091
