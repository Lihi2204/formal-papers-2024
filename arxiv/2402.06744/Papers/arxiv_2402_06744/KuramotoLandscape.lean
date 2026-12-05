module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cecilia De Vita, Julián Fernández Bonder,
   Pablo Groisman, "The energy landscape of the Kuramoto model in random geometric graphs in a
   circle", arXiv:2402.06744, https://arxiv.org/abs/2402.06744, DOI:
   https://doi.org/10.1137/24m1642111. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Order.LocalExtr
public import Papers.arxiv_2402_06744.TorusIndex

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Kuramoto Energy Landscape, Common-Neighbor Lower Bounds, and Variational Stability

Deterministic energy-landscape calculus, common-neighbor lower bounds, variational local-minimum
attainment, Hessian coercivity, nonlinear asymptotic stability, and positive coupling-scale
invariance for the Kuramoto model on `SimpleGraph (Fin n)` from De Vita, Fernández Bonder, and
Groisman, *The energy landscape of the Kuramoto model in random geometric graphs in a circle*
(`arXiv:2402.06744`), under standard Lean axioms.

## Main declarations

* `re_mul_inv_eq_cos_signedGeodesicAngle`, `re_mul_inv_eq_cos_geodesicDist`,
  `re_exp_mul_inv_exp`, `pos_re_mul_inv_iff_geodesicDist_lt_pi_div_two`.
* `kuramotoScale`, `one_div_mul_expectedDegree_eq_kuramotoScale`, `kuramotoConstVec`,
  `phaseToTorus`, `kuramotoTorusEnergy`, `kuramotoEnergy`, `kuramotoVectorField`,
  `hasFDerivAt_kuramotoEnergy`, `gradient_kuramotoEnergy`.
* `kuramotoZeroSumSubspace`, `kuramotoSumSlice`,
  `existsUnique_kuramoto_forward_trajectory`, `antitoneOn_kuramotoEnergy`,
  `kuramotoHessian`, `hasFDerivAt_kuramotoVectorField`, `inner_kuramotoHessian_self`,
  `exists_pos_kuramotoHessian_coercive`.
* `two_mul_ncard_commonNeighbors_le_kuramotoTorusEnergy_of_eq_neg`,
  `exists_two_mul_ncard_commonNeighbors_le_of_notMem_torusIndexDomain`,
  `two_sub_sqrt_two_mul_ncard_commonNeighbors_le_kuramotoTorusEnergy`,
  `half_mul_ncard_commonNeighbors_le_kuramotoTorusEnergy`,
  `exists_geodesicDist_ge_pi_div_two_kuramotoTorusEnergy_lt_mul_ncard`.
* `IsLocalMinKuramotoEq`, `IsAsymptoticallyStableKuramotoEq`,
  `exists_localMinKuramotoEq_of_lt_frontier`,
  `isAsymptoticallyStableKuramotoEq_of_geodesicDist_lt_pi_div_two`,
  `isAsymptoticallyStableKuramotoEq_zero`,
  `exists_asymptoticallyStableKuramotoEq_of_sector_bounds`,
  `isLocalMinKuramotoEq_iff_of_pos`, `isAsymptoticallyStableKuramotoEq_iff_of_pos`.

## Source correspondence

- `main_arxiv.tex`:
  - Lines 244–272: `kuramotoScale`,
    `one_div_mul_expectedDegree_eq_kuramotoScale`, `phaseToTorus`,
    `kuramotoTorusEnergy`, `kuramotoEnergy`, `kuramotoVectorField`,
    `hasFDerivAt_kuramotoEnergy`, `gradient_kuramotoEnergy`,
    `kuramotoZeroSumSubspace`, `kuramotoSumSlice`,
    `existsUnique_kuramoto_forward_trajectory`, `antitoneOn_kuramotoEnergy`.
  - Lines 584–593:
    `two_mul_ncard_commonNeighbors_le_kuramotoTorusEnergy_of_eq_neg`,
    `exists_two_mul_ncard_commonNeighbors_le_of_notMem_torusIndexDomain`,
    `exists_half_mul_ncard_commonNeighbors_le_of_notMem_torusIndexDomain`.
  - Lines 627–659: `kuramotoHessian`,
    `inner_kuramotoHessian_self`, `exists_pos_kuramotoHessian_coercive`,
    `two_sub_sqrt_two_mul_ncard_commonNeighbors_le_kuramotoTorusEnergy`,
    `half_mul_ncard_commonNeighbors_le_kuramotoTorusEnergy`, `IsLocalMinKuramotoEq`,
    `IsAsymptoticallyStableKuramotoEq`, `exists_localMinKuramotoEq_of_lt_frontier`,
    `isAsymptoticallyStableKuramotoEq_of_geodesicDist_lt_pi_div_two`,
    `isAsymptoticallyStableKuramotoEq_zero`,
    `exists_asymptoticallyStableKuramotoEq_of_sector_bounds`.
  - Lines 738–739 (positive coupling-scale invariance):
    `isLocalMinKuramotoEq_iff_of_pos`, `isAsymptoticallyStableKuramotoEq_iff_of_pos`.

## Formalization Notes

- Proof-internal constant at line 642: when `G.Adj k ℓ` and `|u_k - u_ℓ| ≥ π / 2`, a common
  neighbor `r` at midpoint angle `π / 4` between `1` and `i` contributes
  `(1 - cos(π / 4)) + (1 - cos(π / 4)) = 2 - √2 ≈ 0.5858` rather than `1`, giving the sharp bound
  `(2 - √2) * κ * N_{k, ℓ}` (and `(κ / 2) * N_{k, ℓ}`) rather than `κ * N_{k, ℓ}` (disproved in
  `exists_geodesicDist_ge_pi_div_two_kuramotoTorusEnergy_lt_mul_ncard`). Since
  `2 - √2 > 1 / 2 > 0`, the tail bound at lines 646–650 and all paper theorems are unaffected.
-/

public section

open Filter Function InnerProductSpace Set Topology
open scoped RealInnerProductSpace

/-! ## Circle Cosine-Quotient and Geodesic Bridges -/

namespace Papers.arxiv_2402_06744

section CircleCosine

open Circle

/-- No element of `Circle` equals its own antipode. -/
theorem circle_ne_neg_self (z : Circle) : z ≠ -z := fun h ↦ by
  have hc : (z : ℂ) = -(z : ℂ) := congrArg Subtype.val h
  exact z.coe_ne_zero (by linear_combination hc / 2)

/-- Reversing `w * z⁻¹` to `z * w⁻¹` preserves its complex real part. -/
theorem re_mul_inv_comm (z w : Circle) :
    ((w * z⁻¹ : Circle) : ℂ).re = ((z * w⁻¹ : Circle) : ℂ).re := by
  have hinv : ((w * z⁻¹)⁻¹ : Circle) = z * w⁻¹ := by rw [mul_inv_rev, inv_inv]
  rw [← hinv, coe_inv_eq_conj, Complex.conj_re]

/-- The real part of `w * z⁻¹` equals `cos (signedGeodesicAngle z w)`. -/
theorem re_mul_inv_eq_cos_signedGeodesicAngle (z w : Circle) :
    ((w * z⁻¹ : Circle) : ℂ).re = Real.cos (signedGeodesicAngle z w) := by
  rw [← exp_signedGeodesicAngle z w, coe_exp, Complex.exp_ofReal_mul_I_re]

/-- The real part of `w * z⁻¹` equals `cos (geodesicDist z w)`. -/
theorem re_mul_inv_eq_cos_geodesicDist (z w : Circle) :
    ((w * z⁻¹ : Circle) : ℂ).re = Real.cos (geodesicDist z w) := by
  rw [← abs_signedGeodesicAngle_eq_geodesicDist, Real.cos_abs,
    re_mul_inv_eq_cos_signedGeodesicAngle]

/-- For phase angles `a, b : ℝ`, the real part of `exp b * (exp a)⁻¹` equals `cos (b - a)`. -/
theorem re_exp_mul_inv_exp (a b : ℝ) :
    ((exp b * (exp a)⁻¹ : Circle) : ℂ).re = Real.cos (b - a) := by
  rw [← div_eq_mul_inv, ← exp_sub, coe_exp, Complex.exp_ofReal_mul_I_re]

private theorem re_mul_inv_le_one (z w : Circle) : ((w * z⁻¹ : Circle) : ℂ).re ≤ 1 := by
  rw [re_mul_inv_eq_cos_geodesicDist]; exact Real.cos_le_one _

/-- For every `z, w : Circle`, `0 ≤ 1 - ((w * z⁻¹ : Circle) : ℂ).re`. -/
theorem sub_re_mul_inv_nonneg (z w : Circle) : 0 ≤ 1 - ((w * z⁻¹ : Circle) : ℂ).re :=
  sub_nonneg.mpr (re_mul_inv_le_one z w)

/-- The real part of `w * z⁻¹` is strictly positive if and only if `geodesicDist z w < π / 2`. -/
theorem pos_re_mul_inv_iff_geodesicDist_lt_pi_div_two {z w : Circle} :
    0 < ((w * z⁻¹ : Circle) : ℂ).re ↔ geodesicDist z w < Real.pi / 2 := by
  rw [re_mul_inv_eq_cos_geodesicDist]
  have h0 := geodesicDist_nonneg z w; have hpi := geodesicDist_le_pi z w
  refine ⟨fun hcos ↦ by_contra fun hge ↦ ?_, fun hlt ↦ ?_⟩
  · linarith [Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.mp hge) (by linarith [Real.pi_pos])]
  · exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩
theorem re_mul_inv_nonpos_iff_pi_div_two_le_geodesicDist {z w : Circle} :
    ((w * z⁻¹ : Circle) : ℂ).re ≤ 0 ↔ Real.pi / 2 ≤ geodesicDist z w := by
  rw [← not_lt, pos_re_mul_inv_iff_geodesicDist_lt_pi_div_two, not_lt]
end CircleCosine

/-! ## Part 1: Torus & Euclidean Kuramoto Energies, Gradient Flow, and Hessian Coercivity -/

section KuramotoODE

open ODE

private lemma sum_adj_swap {n : ℕ} (G : SimpleGraph (Fin n)) (f : Fin n → Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, @ite ℝ (G.Adj i j) (Classical.propDecidable _) (f i j) 0) =
      ∑ i : Fin n, ∑ j : Fin n, @ite ℝ (G.Adj i j) (Classical.propDecidable _) (f j i) 0 := by
  classical
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [G.adj_comm]

/-- Cyclic predecessor on `Fin n` coincides with modular subtraction `k - 1`. -/
theorem cyclicPrev_eq_sub_one {n : ℕ} [NeZero n] (k : Fin n) : cyclicPrev k = k - 1 := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (NeZero.pos n)) with hn1 | hn2
  · subst hn1; exact Subsingleton.elim _ _
  · have : Fact (1 < n) := ⟨hn2⟩
    refine eq_sub_iff_add_eq.mpr (Fin.ext ?_)
    have hone : ((1 : Fin n) : ℕ) = 1 := Nat.mod_eq_of_lt hn2
    rw [Fin.val_add, cyclicPrev_val, hone, Nat.mod_add_mod,
      show k.val + n - 1 + 1 = k.val + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]

/-- Normalized Kuramoto coupling prefactor `π / (n ^ 2 * r ^ 3)` for the circle RGG. -/
noncomputable def kuramotoScale (n : ℕ) (r : ℝ) : ℝ := Real.pi / ((n : ℝ) ^ 2 * r ^ 3)
theorem kuramotoScale_def (n : ℕ) (r : ℝ) :
    kuramotoScale n r = Real.pi / ((n : ℝ) ^ 2 * r ^ 3) := by
  rfl
theorem kuramotoScale_pos {n : ℕ} (hn : n ≠ 0) {r : ℝ} (hr : 0 < r) : 0 < kuramotoScale n r := by
  rw [kuramotoScale_def]
  have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  positivity
theorem kuramotoScale_nonneg (n : ℕ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ kuramotoScale n r := by
  rw [kuramotoScale_def]; positivity

/-- Expected-degree normalization identity `1 / (n * r ^ 2 * (n * r / π)) = kuramotoScale n r`. -/
theorem one_div_mul_expectedDegree_eq_kuramotoScale {n : ℕ} (hn : n ≠ 0) {r : ℝ} (hr : r ≠ 0) :
    1 / ((n : ℝ) * r ^ 2 * ((n : ℝ) * r / Real.pi)) = kuramotoScale n r := by
  rw [kuramotoScale_def]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  field_simp [hn', hr, Real.pi_ne_zero]

/-- Constant phase vector `(c, c, …, c)` in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def kuramotoConstVec (n : ℕ) (c : ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun _ : Fin n ↦ c
theorem kuramotoConstVec_def (n : ℕ) (c : ℝ) :
    kuramotoConstVec n c = WithLp.toLp 2 fun _ : Fin n ↦ c := by rfl
@[simp, grind =]
theorem kuramotoConstVec_apply (n : ℕ) (c : ℝ) (i : Fin n) : kuramotoConstVec n c i = c := by rfl
@[simp]
theorem kuramotoConstVec_zero (n : ℕ) : kuramotoConstVec n 0 = 0 := by ext i; simp
theorem kuramotoConstVec_add (n : ℕ) (a b : ℝ) :
    kuramotoConstVec n (a + b) = kuramotoConstVec n a + kuramotoConstVec n b := by ext i; simp

/-- Coordinatewise exponential projection `u ↦ (i ↦ Circle.exp (u i))` onto `Fin n → Circle`. -/
noncomputable def phaseToTorus {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) : Fin n → Circle :=
  fun i ↦ Circle.exp (u i)
theorem phaseToTorus_def {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    phaseToTorus u = fun i ↦ Circle.exp (u i) := by rfl
@[simp, grind =]
theorem phaseToTorus_apply {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    phaseToTorus u i = Circle.exp (u i) := by rfl
@[simp]
theorem phaseToTorus_zero (n : ℕ) : phaseToTorus (0 : EuclideanSpace ℝ (Fin n)) = fun _ ↦ 1 := by
  ext i; simp
theorem phaseToTorus_add_kuramotoConstVec {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    phaseToTorus (u + kuramotoConstVec n c) = fun i ↦ Circle.exp c * phaseToTorus u i := by
  ext i; simp [add_comm, Circle.exp_add]
@[continuity, fun_prop]
theorem continuous_phaseToTorus (n : ℕ) :
    Continuous (phaseToTorus : EuclideanSpace ℝ (Fin n) → Fin n → Circle) :=
  continuous_pi fun i ↦
    Circle.exp.continuous.comp (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous

/-- Cosine-positivity characterization of `< π / 2` geodesic phase differences. -/
theorem cos_sub_pos_iff_geodesicDist_phaseToTorus_lt_pi_div_two
    {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    0 < Real.cos (u j - u i) ↔
      Circle.geodesicDist (phaseToTorus u i) (phaseToTorus u j) < Real.pi / 2 := by
  rw [← re_exp_mul_inv_exp (u i) (u j), ← phaseToTorus_apply, ← phaseToTorus_apply,
    pos_re_mul_inv_iff_geodesicDist_lt_pi_div_two]

/-- Well-defined Kuramoto potential energy on the `n`-torus `Fin n → Circle`. -/
noncomputable def kuramotoTorusEnergy {n : ℕ} (G : SimpleGraph (Fin n)) (κ : ℝ)
    (z : Fin n → Circle) : ℝ :=
  (κ / 2) * ∑ i : Fin n, ∑ j : Fin n,
    @ite ℝ (G.Adj i j) (Classical.propDecidable _) (1 - ((z j * (z i)⁻¹ : Circle) : ℂ).re) 0
theorem kuramotoTorusEnergy_def {n : ℕ} (G : SimpleGraph (Fin n)) (κ : ℝ) (z : Fin n → Circle) :
    kuramotoTorusEnergy G κ z = (κ / 2) * ∑ i : Fin n, ∑ j : Fin n,
      @ite ℝ (G.Adj i j) (Classical.propDecidable _)
        (1 - ((z j * (z i)⁻¹ : Circle) : ℂ).re) 0 := by rfl
@[simp]
theorem kuramotoTorusEnergy_zero_scale {n : ℕ} (G : SimpleGraph (Fin n)) (z : Fin n → Circle) :
    kuramotoTorusEnergy G 0 z = 0 := by simp [kuramotoTorusEnergy_def]
theorem kuramotoTorusEnergy_mul_scale {n : ℕ} (G : SimpleGraph (Fin n)) (a κ : ℝ)
    (z : Fin n → Circle) : kuramotoTorusEnergy G (a * κ) z = a * kuramotoTorusEnergy G κ z := by
  rw [kuramotoTorusEnergy_def, kuramotoTorusEnergy_def]; ring

/-- Continuity of `kuramotoTorusEnergy G κ` on the compact torus `Fin n → Circle`. -/
@[continuity, fun_prop]
theorem continuous_kuramotoTorusEnergy {n : ℕ} (G : SimpleGraph (Fin n)) (κ : ℝ) :
    Continuous (kuramotoTorusEnergy G κ) := by
  classical
  have hterm : ∀ i j : Fin n, Continuous (fun z : Fin n → Circle ↦
      if G.Adj i j then 1 - ((z j * (z i)⁻¹ : Circle) : ℂ).re else 0) := fun i j ↦ by
    by_cases hadj : G.Adj i j
    · simp only [hadj, ↓reduceIte]
      have hmul : Continuous (fun z : Fin n → Circle ↦ z j * (z i)⁻¹) :=
        (continuous_apply j).mul (continuous_apply i).inv
      exact continuous_const.sub (Complex.continuous_re.comp (continuous_subtype_val.comp hmul))
    · simp only [hadj, ↓reduceIte]; exact continuous_const
  have hsum : Continuous (fun z : Fin n → Circle ↦ ∑ i : Fin n, ∑ j : Fin n,
      if G.Adj i j then 1 - ((z j * (z i)⁻¹ : Circle) : ℂ).re else 0) := by fun_prop
  exact continuous_const.mul hsum

/-- `kuramotoTorusEnergy G κ z` is nonnegative whenever `0 ≤ κ`. -/
theorem kuramotoTorusEnergy_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) {κ : ℝ} (hκ : 0 ≤ κ)
    (z : Fin n → Circle) : 0 ≤ kuramotoTorusEnergy G κ z := by
  classical
  rw [kuramotoTorusEnergy_def]
  refine mul_nonneg (by linarith) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
  split_ifs; exacts [sub_re_mul_inv_nonneg (z i) (z j), le_rfl]

/-- Diagonal `Circle` rotation invariance of `kuramotoTorusEnergy`. -/
theorem kuramotoTorusEnergy_mul_const {n : ℕ} (G : SimpleGraph (Fin n)) (κ : ℝ) (c : Circle)
    (z : Fin n → Circle) :
    kuramotoTorusEnergy G κ (fun i ↦ c * z i) = kuramotoTorusEnergy G κ z := by
  classical
  simp only [kuramotoTorusEnergy_def]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hquot : ∀ a b : Circle, (c * b) * (c * a)⁻¹ = b * a⁻¹ := fun a b ↦
    calc (c * b) * (c * a)⁻¹ = (b * a⁻¹) * (c * c⁻¹) := by rw [mul_inv_rev]; ac_rfl
      _ = b * a⁻¹ := by rw [mul_inv_cancel, mul_one]
  rw [hquot]

/-- Euclidean Kuramoto potential energy on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def kuramotoEnergy {n : ℕ} (G : SimpleGraph (Fin n)) (κ : ℝ)
    (u : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (κ / 2) * ∑ i : Fin n, ∑ j : Fin n,
    @ite ℝ (G.Adj i j) (Classical.propDecidable _) (1 - Real.cos (u j - u i)) 0
theorem kuramotoEnergy_def {n : ℕ} (G : SimpleGraph (Fin n)) (κ : ℝ)
    (u : EuclideanSpace ℝ (Fin n)) : kuramotoEnergy G κ u = (κ / 2) * ∑ i : Fin n, ∑ j : Fin n,
      @ite ℝ (G.Adj i j) (Classical.propDecidable _) (1 - Real.cos (u j - u i)) 0 := by rfl
@[simp, grind =]
theorem kuramotoTorusEnergy_phaseToTorus {n : ℕ} (G : SimpleGraph (Fin n)) (κ : ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    kuramotoTorusEnergy G κ (phaseToTorus u) = kuramotoEnergy G κ u := by
  simp only [kuramotoTorusEnergy_def, kuramotoEnergy_def, phaseToTorus_apply,
    re_exp_mul_inv_exp]
@[simp]
theorem kuramotoEnergy_zero_scale {n : ℕ} (G : SimpleGraph (Fin n))
    (u : EuclideanSpace ℝ (Fin n)) : kuramotoEnergy G 0 u = 0 := by simp [kuramotoEnergy_def]
@[simp]
theorem kuramotoEnergy_zero_state {n : ℕ} (G : SimpleGraph (Fin n)) (κ : ℝ) :
    kuramotoEnergy G κ 0 = 0 := by simp [kuramotoEnergy_def]
theorem kuramotoEnergy_mul_scale {n : ℕ} (G : SimpleGraph (Fin n)) (a κ : ℝ)
    (u : EuclideanSpace ℝ (Fin n)) : kuramotoEnergy G (a * κ) u = a * kuramotoEnergy G κ u := by
  rw [← kuramotoTorusEnergy_phaseToTorus, ← kuramotoTorusEnergy_phaseToTorus,
    kuramotoTorusEnergy_mul_scale]
theorem kuramotoEnergy_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) {κ : ℝ} (hκ : 0 ≤ κ)
    (u : EuclideanSpace ℝ (Fin n)) : 0 ≤ kuramotoEnergy G κ u :=
  kuramotoTorusEnergy_phaseToTorus G κ u ▸ kuramotoTorusEnergy_nonneg G hκ (phaseToTorus u)
theorem kuramotoEnergy_add_const {n : ℕ} (G : SimpleGraph (Fin n)) (κ : ℝ)
    (u : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    kuramotoEnergy G κ (u + kuramotoConstVec n c) = kuramotoEnergy G κ u := by
  rw [← kuramotoTorusEnergy_phaseToTorus, phaseToTorus_add_kuramotoConstVec,
    kuramotoTorusEnergy_mul_const, kuramotoTorusEnergy_phaseToTorus]
theorem kuramotoEnergy_eq_of_phaseToTorus_eq {n : ℕ} (G : SimpleGraph (Fin n)) (κ : ℝ)
    {u₁ u₂ : EuclideanSpace ℝ (Fin n)} (h : phaseToTorus u₁ = phaseToTorus u₂) :
    kuramotoEnergy G κ u₁ = kuramotoEnergy G κ u₂ := by
  rw [← kuramotoTorusEnergy_phaseToTorus, ← kuramotoTorusEnergy_phaseToTorus, h]

/-- Right-hand side vector field `u_i' = κ * ∑_{j ~ i} sin (u_j - u_i)` of the Kuramoto ODE. -/
noncomputable def kuramotoVectorField {n : ℕ} (G : SimpleGraph (Fin n)) (κ : ℝ)
    (u : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦
    κ * ∑ j : Fin n, @ite ℝ (G.Adj i j) (Classical.propDecidable _) (Real.sin (u j - u i)) 0
theorem kuramotoVectorField_def {n : ℕ} (G : SimpleGraph (Fin n)) (κ : ℝ)
    (u : EuclideanSpace ℝ (Fin n)) : kuramotoVectorField G κ u = WithLp.toLp 2 fun i : Fin n ↦
      κ * ∑ j : Fin n,
        @ite ℝ (G.Adj i j) (Classical.propDecidable _) (Real.sin (u j - u i)) 0 := by rfl
@[simp, grind =]
theorem kuramotoVectorField_apply {n : ℕ} (G : SimpleGraph (Fin n)) (κ : ℝ)
    (u : EuclideanSpace ℝ (Fin n)) (i : Fin n) : kuramotoVectorField G κ u i =
      κ * ∑ j : Fin n,
        @ite ℝ (G.Adj i j) (Classical.propDecidable _) (Real.sin (u j - u i)) 0 := by rfl
@[simp]
theorem kuramotoVectorField_zero {n : ℕ} (G : SimpleGraph (Fin n)) (κ : ℝ) :
    kuramotoVectorField G κ 0 = 0 := by ext i; simp
@[simp]
theorem kuramotoVectorField_zero_scale {n : ℕ} (G : SimpleGraph (Fin n))
    (u : EuclideanSpace ℝ (Fin n)) : kuramotoVectorField G 0 u = 0 := by ext i; simp
theorem kuramotoVectorField_mul_scale {n : ℕ} (G : SimpleGraph (Fin n)) (a κ : ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    kuramotoVectorField G (a * κ) u = a • kuramotoVectorField G κ u := by
  ext i; simp only [kuramotoVectorField_apply, PiLp.smul_apply, smul_eq_mul, mul_assoc]
theorem kuramotoVectorField_add_const {n : ℕ} (G : SimpleGraph (Fin n)) (κ : ℝ)
    (u : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    kuramotoVectorField G κ (u + kuramotoConstVec n c) = kuramotoVectorField G κ u := by
  ext i; simp only [kuramotoVectorField_apply, PiLp.add_apply, kuramotoConstVec_apply]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by rw [show u j + c - (u i + c) = u j - u i by ring]

/-- Uniform global norm bound on `kuramotoVectorField G κ` across `EuclideanSpace ℝ (Fin n)`. -/
theorem norm_kuramotoVectorField_le {n : ℕ} (G : SimpleGraph (Fin n)) (κ : ℝ)
    (u : EuclideanSpace ℝ (Fin n)) : ‖kuramotoVectorField G κ u‖ ≤ |κ| * (n : ℝ) ^ 2 := by
  classical
  have hcoord : ∀ i : Fin n, |kuramotoVectorField G κ u i| ≤ |κ| * (n : ℝ) := fun i ↦ by
    rw [kuramotoVectorField_apply, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg κ)
    calc |∑ j : Fin n, if G.Adj i j then Real.sin (u j - u i) else 0|
        ≤ ∑ j : Fin n, |if G.Adj i j then Real.sin (u j - u i) else 0| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
            split_ifs; exacts [Real.abs_sin_le_one _, by simp]
      _ = (n : ℝ) := by simp
  have hsq : ‖kuramotoVectorField G κ u‖ ^ 2 ≤ (|κ| * (n : ℝ) ^ 2) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ i : Fin n, (kuramotoVectorField G κ u i) ^ 2
        ≤ ∑ _i : Fin n, (|κ| * (n : ℝ)) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [← sq_abs (kuramotoVectorField G κ u i)]
            exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
      _ = (n : ℝ) * (|κ| * (n : ℝ)) ^ 2 := by simp [nsmul_eq_mul]
      _ ≤ (n : ℝ) ^ 2 * (|κ| * (n : ℝ)) ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            rcases Nat.eq_zero_or_pos n with rfl | hn
            · simp
            · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
              nlinarith
      _ = (|κ| * (n : ℝ) ^ 2) ^ 2 := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- `kuramotoEnergy G κ` is smooth (`C^∞`) on `EuclideanSpace ℝ (Fin n)`. -/
theorem contDiff_kuramotoEnergy {n : ℕ} (G : SimpleGraph (Fin n)) (κ : ℝ) :
    ContDiff ℝ ⊤ (kuramotoEnergy G κ) := by
  classical
  let P (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i
  refine contDiff_const.mul (ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ?_)
  by_cases hadj : G.Adj i j
  · simp only [hadj, ↓reduceIte]
    exact contDiff_const.sub (Real.contDiff_cos.comp ((P j).contDiff.sub (P i).contDiff))
  · simp only [hadj, ↓reduceIte]; exact contDiff_const

/-- `kuramotoVectorField G κ` is smooth (`C^∞`) on `EuclideanSpace ℝ (Fin n)`. -/
theorem contDiff_kuramotoVectorField {n : ℕ} (G : SimpleGraph (Fin n)) (κ : ℝ) :
    ContDiff ℝ ⊤ (kuramotoVectorField G κ) := by
  classical
  let P (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i
  refine (EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
  refine contDiff_const.mul (ContDiff.sum fun j _ ↦ ?_)
  by_cases hadj : G.Adj i j
  · simp only [hadj, ↓reduceIte]
    exact Real.contDiff_sin.comp ((P j).contDiff.sub (P i).contDiff)
  · simp only [hadj, ↓reduceIte]; exact contDiff_const

/-- Fréchet derivative of `kuramotoEnergy`, expressing `u' = -∇ E_n(u)`. -/
theorem hasFDerivAt_kuramotoEnergy {n : ℕ} (G : SimpleGraph (Fin n)) (κ : ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (kuramotoEnergy G κ) (innerSL ℝ (-kuramotoVectorField G κ u)) u := by
  classical
  let P (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hterm : ∀ i j : Fin n, HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin n) ↦ if G.Adj i j then 1 - Real.cos (x j - x i) else 0)
      (if G.Adj i j then Real.sin (u j - u i) • (P j - P i) else 0) u := fun i j ↦ by
    by_cases hadj : G.Adj i j
    · simp only [hadj, ↓reduceIte]
      have hsub : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ x j - x i) (P j - P i) u :=
        (P j).hasFDerivAt.sub (P i).hasFDerivAt
      have hcos := (Real.hasDerivAt_cos (u j - u i)).comp_hasFDerivAt u hsub
      exact (hcos.const_sub (1 : ℝ)).congr_fderiv (by ext h; simp [P])
    · simp only [hadj, ↓reduceIte]; exact hasFDerivAt_const (0 : ℝ) u
  have hsum : HasFDerivAt (kuramotoEnergy G κ) ((κ / 2) • ∑ i : Fin n, ∑ j : Fin n,
      if G.Adj i j then Real.sin (u j - u i) • (P j - P i) else 0) u :=
    (HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦ hterm i j).const_mul (κ / 2)
  refine hsum.congr_fderiv ?_; ext h
  simp only [innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    PiLp.neg_apply, kuramotoVectorField_apply, smul_apply, sum_apply, smul_eq_mul]
  have hite_app : ∀ i j : Fin n,
      (if G.Adj i j then Real.sin (u j - u i) • (P j - P i) else 0) h =
        (if G.Adj i j then Real.sin (u j - u i) * h j else 0) -
          (if G.Adj i j then Real.sin (u j - u i) * h i else 0) := fun i j ↦ by
    split_ifs <;> simp [P, mul_sub]
  simp_rw [hite_app, Finset.sum_sub_distrib]
  have hswap : (∑ i : Fin n, ∑ j : Fin n, if G.Adj i j then Real.sin (u j - u i) * h j else 0) =
      -(∑ i : Fin n, ∑ j : Fin n, if G.Adj i j then Real.sin (u j - u i) * h i else 0) := by
    rw [sum_adj_swap G (fun i j ↦ Real.sin (u j - u i) * h j), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> [rw [show u i - u j = -(u j - u i) by ring, Real.sin_neg, neg_mul]; simp]
  rw [hswap]
  have hrhs :
      (∑ i : Fin n, h i * -(κ * ∑ j : Fin n, if G.Adj i j then Real.sin (u j - u i) else 0)) =
        -κ * ∑ i : Fin n, ∑ j : Fin n, if G.Adj i j then Real.sin (u j - u i) * h i else 0 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show h i * -(κ * ∑ j : Fin n, if G.Adj i j then Real.sin (u j - u i) else 0) =
        -κ * ((∑ j : Fin n, if G.Adj i j then Real.sin (u j - u i) else 0) * h i) by ring,
      Finset.sum_mul]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  rw [hrhs]; ring

/-- `HasGradientAt` formulation of `hasFDerivAt_kuramotoEnergy`. -/
theorem hasGradientAt_kuramotoEnergy {n : ℕ} (G : SimpleGraph (Fin n)) (κ : ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (kuramotoEnergy G κ) (-kuramotoVectorField G κ u) u :=
  hasFDerivAt_kuramotoEnergy G κ u

/-- Exact Euclidean gradient `gradient (kuramotoEnergy G κ) u = -kuramotoVectorField G κ u`. -/
theorem gradient_kuramotoEnergy {n : ℕ} (G : SimpleGraph (Fin n)) (κ : ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    gradient (kuramotoEnergy G κ) u = -kuramotoVectorField G κ u :=
  ((contDiff_kuramotoEnergy G κ).differentiable (by decide) u).hasGradientAt.unique
    (hasGradientAt_kuramotoEnergy G κ u)

/-- Closed invariant zero-sum subspace `\mathcal{I}_0 = {u | ∑ i, u i = 0}`. -/
def kuramotoZeroSumSubspace (n : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) where
  carrier := {u | ∑ i : Fin n, u i = 0}
  add_mem' {u v} hu hv := by
    change ∑ i : Fin n, u i = 0 at hu; change ∑ i : Fin n, v i = 0 at hv
    change ∑ i : Fin n, (u i + v i) = 0; rw [Finset.sum_add_distrib, hu, hv, add_zero]
  zero_mem' := by change ∑ _i : Fin n, (0 : ℝ) = 0; simp
  smul_mem' c {u} hu := by
    change ∑ i : Fin n, u i = 0 at hu; change ∑ i : Fin n, c * u i = 0
    rw [← Finset.mul_sum, hu, mul_zero]
theorem kuramotoZeroSumSubspace_def (n : ℕ) :
    (kuramotoZeroSumSubspace n : Set (EuclideanSpace ℝ (Fin n))) =
      {u | ∑ i : Fin n, u i = 0} := by rfl
@[simp, grind =]
theorem mem_kuramotoZeroSumSubspace_iff {n : ℕ} {u : EuclideanSpace ℝ (Fin n)} :
    u ∈ kuramotoZeroSumSubspace n ↔ ∑ i : Fin n, u i = 0 := by rfl
theorem mem_kuramotoZeroSumSubspace_iff_inner_eq_zero {n : ℕ} {u : EuclideanSpace ℝ (Fin n)} :
    u ∈ kuramotoZeroSumSubspace n ↔ ⟪kuramotoConstVec n 1, u⟫ = 0 := by simp [PiLp.inner_apply]
theorem isClosed_kuramotoZeroSumSubspace (n : ℕ) :
    IsClosed (kuramotoZeroSumSubspace n : Set (EuclideanSpace ℝ (Fin n))) := by
  have heq : (kuramotoZeroSumSubspace n : Set (EuclideanSpace ℝ (Fin n))) =
      (fun u : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, u i) ⁻¹' {(0 : ℝ)} := by rfl
  rw [heq]
  have hproj : ∀ i : Fin n, Continuous (fun u : EuclideanSpace ℝ (Fin n) ↦ u i) := fun i ↦
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous
  exact isClosed_singleton.preimage (by fun_prop)

/-- Constant-sum affine hyperplane `\mathcal{I}_c = {u | ∑ i, u i = c}`. -/
def kuramotoSumSlice (n : ℕ) (c : ℝ) : Set (EuclideanSpace ℝ (Fin n)) := {u | ∑ i : Fin n, u i = c}
theorem kuramotoSumSlice_def (n : ℕ) (c : ℝ) :
    kuramotoSumSlice n c = {u | ∑ i : Fin n, u i = c} := by
  rfl
@[simp, grind =]
theorem mem_kuramotoSumSlice_iff {n : ℕ} {c : ℝ} {u : EuclideanSpace ℝ (Fin n)} :
    u ∈ kuramotoSumSlice n c ↔ ∑ i : Fin n, u i = c := by rfl
theorem kuramotoSumSlice_zero_eq (n : ℕ) :
    kuramotoSumSlice n 0 = (kuramotoZeroSumSubspace n : Set (EuclideanSpace ℝ (Fin n))) := by rfl

/-- Skew-symmetry of `sin` places `kuramotoVectorField G κ u` in `kuramotoZeroSumSubspace n`. -/
theorem kuramotoVectorField_mem_kuramotoZeroSumSubspace {n : ℕ} (G : SimpleGraph (Fin n))
    (κ : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    kuramotoVectorField G κ u ∈ kuramotoZeroSumSubspace n := by
  classical
  rw [mem_kuramotoZeroSumSubspace_iff]; simp only [kuramotoVectorField_apply, ← Finset.mul_sum]
  suffices h0 : (∑ i : Fin n, ∑ j : Fin n, if G.Adj i j then Real.sin (u j - u i) else 0) = 0 by
    rw [h0, mul_zero]
  have hanti : (∑ i : Fin n, ∑ j : Fin n, if G.Adj i j then Real.sin (u j - u i) else 0) =
      -(∑ i : Fin n, ∑ j : Fin n, if G.Adj i j then Real.sin (u j - u i) else 0) := by
    conv_lhs => rw [sum_adj_swap G (fun i j ↦ Real.sin (u j - u i))]
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> [rw [show u i - u j = -(u j - u i) by ring, Real.sin_neg]; simp]
  linarith

/-- Adding `kuramotoConstVec n c` preserves solutions of the Kuramoto ODE on `[0, ∞)`. -/
theorem kuramoto_forwardSol_add_const_iff {n : ℕ} (G : SimpleGraph (Fin n)) (κ c : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin n)) :
    (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s ↦ u s + kuramotoConstVec n c)
        (kuramotoVectorField G κ (u t + kuramotoConstVec n c)) (Ici 0) t) ↔
      ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u (kuramotoVectorField G κ (u t)) (Ici 0) t := by
  refine ⟨fun h t ht ↦ ?_, fun h t ht ↦ ?_⟩
  · simpa [kuramotoVectorField_add_const] using (h t ht).sub_const (kuramotoConstVec n c)
  · rw [kuramotoVectorField_add_const]; exact (h t ht).add_const (kuramotoConstVec n c)

/-- Every constant-sum slice `kuramotoSumSlice n c` is forward-invariant on `[0, ∞)`. -/
theorem mem_kuramotoSumSlice_of_forwardSol {n : ℕ} (G : SimpleGraph (Fin n)) (κ c : ℝ)
    {u : ℝ → EuclideanSpace ℝ (Fin n)} (hu0 : u 0 ∈ kuramotoSumSlice n c)
    (hu : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u (kuramotoVectorField G κ (u t)) (Ici 0) t)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) : u t ∈ kuramotoSumSlice n c := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    ∑ i : Fin n, (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
  have hderiv0 : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt (fun τ ↦ L (u τ)) 0 (Ici 0) s := fun s hs ↦ by
    have hd := L.hasFDerivAt.comp_hasDerivWithinAt s (hu s hs)
    have hval : L (kuramotoVectorField G κ (u s)) = 0 := by
      simpa [L, sum_apply] using kuramotoVectorField_mem_kuramotoZeroSumSubspace G κ (u s)
    rwa [hval] at hd
  have hcont : ContinuousOn (fun τ ↦ L (u τ)) (Ici 0) :=
    fun s hs ↦ (hderiv0 s hs).continuousWithinAt
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hcont
    (fun s hs ↦ (hderiv0 s (interior_subset hs)).mono interior_subset) (fun _ _ ↦ le_rfl)
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hcont
    (fun s hs ↦ (hderiv0 s (interior_subset hs)).mono interior_subset) (fun _ _ ↦ le_rfl)
  have heq : L (u t) = L (u 0) := le_antisymm (hanti self_mem_Ici ht ht) (hmono self_mem_Ici ht ht)
  have h0 : L (u 0) = c := by simpa [L, sum_apply] using hu0
  simpa [L, sum_apply, mem_kuramotoSumSlice_iff] using heq.trans h0

/-- Forward invariance of `kuramotoZeroSumSubspace n` on `[0, ∞)`. -/
theorem mem_kuramotoZeroSumSubspace_of_forwardSol {n : ℕ} (G : SimpleGraph (Fin n)) (κ : ℝ)
    {u : ℝ → EuclideanSpace ℝ (Fin n)} (hu0 : u 0 ∈ kuramotoZeroSumSubspace n)
    (hu : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u (kuramotoVectorField G κ (u t)) (Ici 0) t)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) : u t ∈ kuramotoZeroSumSubspace n :=
  mem_kuramotoSumSlice_of_forwardSol G κ 0 hu0 hu ht

/-- Global forward existence and uniqueness on `[0, ∞)` for the Kuramoto ODE from any `u₀`. -/
theorem existsUnique_kuramoto_forward_trajectory {n : ℕ} (G : SimpleGraph (Fin n)) (κ : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ u : ℝ → EuclideanSpace ℝ (Fin n), u 0 = u₀ ∧
      (∀ t ∈ Ici (0 : ℝ), HasDerivAt u (kuramotoVectorField G κ (u t)) t) ∧
      ∀ v : ℝ → EuclideanSpace ℝ (Fin n), v 0 = u₀ →
        (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt v (kuramotoVectorField G κ (v t)) (Ici 0) t) →
        EqOn v u (Ici 0) := by
  have hsmooth : ContDiffOn ℝ 1 (kuramotoVectorField G κ) univ :=
    (contDiff_kuramotoVectorField G κ).contDiffOn.of_le le_top
  obtain ⟨J, u, hJ_open, hJ_conn, h0J, hu0, hu_sol, _, _, hescape⟩ :=
    exists_maximalSolutionOn_open isOpen_univ hsmooth (mem_univ u₀)
  have hIci : Ici (0 : ℝ) ⊆ J := by
    by_contra hnot
    have hbdd : BddAbove J := by
      by_contra hnbdd; apply hnot; intro t (ht : 0 ≤ t)
      obtain ⟨s, hsJ, hts⟩ := not_bddAbove_iff.mp hnbdd t
      exact hJ_conn.out h0J hsJ ⟨ht, hts.le⟩
    let b : ℝ := sSup J
    obtain ⟨ε, hε_pos, hball_sub⟩ := Metric.isOpen_iff.mp hJ_open 0 h0J
    have hhalf_mem : (ε / 2 : ℝ) ∈ J := hball_sub (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε_pos)]; linarith)
    have hb_pos : 0 < b := lt_of_lt_of_le (half_pos hε_pos) (le_csSup hbdd hhalf_mem)
    let M : ℝ := |κ| * (n : ℝ) ^ 2
    have hM_nn : 0 ≤ M := by positivity
    let K : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall u₀ (M * b)
    have hmemK : ∀ t ∈ Ico 0 b, u t ∈ K := fun t ht ↦ by
      obtain ⟨y, hyJ, hty⟩ := exists_lt_of_lt_csSup ⟨0, h0J⟩ ht.2
      have hsubJ : Icc 0 t ⊆ J := hJ_conn.out h0J (hJ_conn.out h0J hyJ ⟨ht.1, hty.le⟩)
      have hderiv_Icc : ∀ s ∈ Icc 0 t,
          HasDerivWithinAt u (kuramotoVectorField G κ (u s)) (Icc 0 t) s :=
        fun s hs ↦ (hu_sol s (hsubJ hs)).2.hasDerivWithinAt
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv_Icc
        (fun s _ ↦ norm_kuramotoVectorField_le G κ (u s))
        (convex_Icc 0 t) ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩
      rw [hu0, sub_zero, Real.norm_of_nonneg ht.1, ← dist_eq_norm] at hmvt
      exact Metric.mem_closedBall.mpr (hmvt.trans (mul_le_mul_of_nonneg_left ht.2.le hM_nn))
    have hev_out := hescape hbdd K (isCompact_closedBall u₀ (M * b)) (subset_univ K)
    obtain ⟨t, ht_out, ht_Ioo⟩ := (hev_out.and (Ioo_mem_nhdsLT hb_pos)).exists
    exact ht_out (hmemK t ⟨ht_Ioo.1.le, ht_Ioo.2⟩)
  refine ⟨u, hu0, fun t ht ↦ (hu_sol t (hIci ht)).2, fun v hv0 hv ↦ ?_⟩
  exact eqOn_Ici_of_contDiffOn_open isOpen_univ hsmooth
    (fun t ht ↦ ⟨mem_univ _, hv t ht⟩)
    (fun t ht ↦ ⟨mem_univ _, (hu_sol t (hIci ht)).2.hasDerivWithinAt⟩) (hv0.trans hu0.symm)

/-- Time derivative `(d/dt) E_n(u(t)) = -‖kuramotoVectorField G κ (u t)‖ ^ 2` along solutions. -/
theorem hasDerivWithinAt_kuramotoEnergy_comp {n : ℕ} (G : SimpleGraph (Fin n)) (κ : ℝ)
    {u : ℝ → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u (kuramotoVectorField G κ (u t)) (Ici 0) t)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (fun s ↦ kuramotoEnergy G κ (u s))
      (-‖kuramotoVectorField G κ (u t)‖ ^ 2) (Ici 0) t := by
  have hd := (hasFDerivAt_kuramotoEnergy G κ (u t)).comp_hasDerivWithinAt t (hu t ht)
  have hval : (innerSL ℝ (-kuramotoVectorField G κ (u t))) (kuramotoVectorField G κ (u t)) =
      -‖kuramotoVectorField G κ (u t)‖ ^ 2 := by
    rw [innerSL_apply_apply, inner_neg_left, real_inner_self_eq_norm_sq]
  rwa [hval] at hd

/-- `kuramotoEnergy` is monotonically nonincreasing along forward Kuramoto solutions. -/
theorem antitoneOn_kuramotoEnergy {n : ℕ} (G : SimpleGraph (Fin n)) (κ : ℝ)
    {u : ℝ → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u (kuramotoVectorField G κ (u t)) (Ici 0) t) :
    AntitoneOn (fun t ↦ kuramotoEnergy G κ (u t)) (Ici 0) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun _ ht ↦ (hasDerivWithinAt_kuramotoEnergy_comp G κ hu ht).continuousWithinAt)
    (fun _ ht ↦ (hasDerivWithinAt_kuramotoEnergy_comp G κ hu (interior_subset ht)).mono
      interior_subset) (fun _ _ ↦ neg_nonpos.mpr (sq_nonneg _))

/-- When `0 ≤ κ`, `kuramotoEnergy G κ (u t) ∈ [0, kuramotoEnergy G κ (u 0)]` for all `t ≥ 0`. -/
theorem kuramotoEnergy_mem_Icc_of_forwardSol {n : ℕ} (G : SimpleGraph (Fin n)) {κ : ℝ}
    (hκ : 0 ≤ κ) {u : ℝ → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u (kuramotoVectorField G κ (u t)) (Ici 0) t)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    kuramotoEnergy G κ (u t) ∈ Icc 0 (kuramotoEnergy G κ (u 0)) :=
  ⟨kuramotoEnergy_nonneg G hκ (u t), antitoneOn_kuramotoEnergy G κ hu self_mem_Ici ht ht⟩

/-- Hessian operator of `kuramotoEnergy G κ` at `u` (`-fderiv` of `kuramotoVectorField`). -/
noncomputable def kuramotoHessian {n : ℕ} (G : SimpleGraph (Fin n)) (κ : ℝ)
    (u : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.comp <|
    ContinuousLinearMap.pi fun i : Fin n ↦ κ • ∑ j : Fin n,
      @ite _ (G.Adj i j) (Classical.propDecidable _) (Real.cos (u j - u i) •
        ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) -
          (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))) 0

/-- Defining equality for `kuramotoHessian`. -/
theorem kuramotoHessian_def {n : ℕ} (G : SimpleGraph (Fin n)) (κ : ℝ)
    (u : EuclideanSpace ℝ (Fin n)) : kuramotoHessian G κ u =
      (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin n ↦ κ • ∑ j : Fin n,
          @ite _ (G.Adj i j) (Classical.propDecidable _) (Real.cos (u j - u i) •
            ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) -
              (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))) 0) := by rfl

@[simp, grind =]
theorem kuramotoHessian_apply {n : ℕ} (G : SimpleGraph (Fin n)) (κ : ℝ)
    (u h : EuclideanSpace ℝ (Fin n)) (i : Fin n) : kuramotoHessian G κ u h i =
      κ * ∑ j : Fin n, @ite ℝ (G.Adj i j) (Classical.propDecidable _)
        (Real.cos (u j - u i) * (h i - h j)) 0 := by
  classical
  simp only [kuramotoHessian_def, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    EuclideanSpace.equiv, PiLp.continuousLinearEquiv_symm_apply, ContinuousLinearMap.pi_apply,
    smul_apply, sum_apply, smul_eq_mul]
  change κ * (∑ j : Fin n, (if G.Adj i j then Real.cos (u j - u i) •
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) -
        (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) else 0) h) = _
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> simp

/-- Fréchet derivative of `kuramotoVectorField G κ` at `u` equals `-kuramotoHessian G κ u`. -/
theorem hasFDerivAt_kuramotoVectorField {n : ℕ} (G : SimpleGraph (Fin n)) (κ : ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (kuramotoVectorField G κ) (-kuramotoHessian G κ u) u := by
  classical
  let P (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hcoord : ∀ i : Fin n, HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin n) ↦
        κ * ∑ j : Fin n, if G.Adj i j then Real.sin (x j - x i) else 0)
      (-(κ • ∑ j : Fin n,
        if G.Adj i j then Real.cos (u j - u i) • (P i - P j) else 0)) u := fun i ↦ by
    have hterm : ∀ j : Fin n, HasFDerivAt
        (fun x : EuclideanSpace ℝ (Fin n) ↦ if G.Adj i j then Real.sin (x j - x i) else 0)
        (if G.Adj i j then -(Real.cos (u j - u i) • (P i - P j)) else 0) u := fun j ↦ by
      by_cases hadj : G.Adj i j
      · simp only [hadj, ↓reduceIte]
        have hsub : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ x j - x i) (P j - P i) u :=
          (P j).hasFDerivAt.sub (P i).hasFDerivAt
        refine ((Real.hasDerivAt_sin (u j - u i)).comp_hasFDerivAt u hsub).congr_fderiv ?_
        ext h; simp [P, mul_sub]
      · simp only [hadj, ↓reduceIte]; exact hasFDerivAt_const (0 : ℝ) u
    refine ((HasFDerivAt.fun_sum fun j _ ↦ hterm j).const_mul κ).congr_fderiv ?_; ext h
    simp only [smul_apply, sum_apply, neg_apply, smul_eq_mul]
    rw [← mul_neg, ← Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> simp
  have hpi := hasFDerivAt_pi.mpr hcoord
  have hcomp := (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp u hpi
  refine hcomp.congr_fderiv ?_; ext h i
  simp only [neg_apply, PiLp.neg_apply, kuramotoHessian_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, EuclideanSpace.equiv, PiLp.continuousLinearEquiv_symm_apply,
    ContinuousLinearMap.pi_apply, smul_apply, sum_apply, smul_eq_mul]
  change -(κ * ∑ j : Fin n, (if G.Adj i j then Real.cos (u j - u i) • (P i - P j) else 0) h) = _
  congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> simp [P]

/-- Quadratic form identity for `kuramotoHessian`: `⟪kuramotoHessian G κ u h, h⟫` equals
`(κ / 2) * ∑ i, ∑ j, if G.Adj i j then cos (u j - u i) * (h j - h i) ^ 2 else 0`. -/
theorem inner_kuramotoHessian_self {n : ℕ} (G : SimpleGraph (Fin n)) (κ : ℝ)
    (u h : EuclideanSpace ℝ (Fin n)) :
    ⟪kuramotoHessian G κ u h, h⟫ = (κ / 2) * ∑ i : Fin n, ∑ j : Fin n,
      @ite ℝ (G.Adj i j) (Classical.propDecidable _)
        (Real.cos (u j - u i) * (h j - h i) ^ 2) 0 := by
  classical
  rw [PiLp.inner_apply]
  have hlhs : (∑ i : Fin n, ⟪kuramotoHessian G κ u h i, h i⟫) = κ * ∑ i : Fin n, ∑ j : Fin n,
      if G.Adj i j then Real.cos (u j - u i) * ((h i - h j) * h i) else 0 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, kuramotoHessian_apply]
    rw [mul_comm (h i), mul_assoc, Finset.sum_mul]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  rw [hlhs]
  have hswap : (∑ i : Fin n, ∑ j : Fin n,
        if G.Adj i j then Real.cos (u j - u i) * ((h i - h j) * h i) else 0) =
      ∑ i : Fin n, ∑ j : Fin n,
        if G.Adj i j then Real.cos (u j - u i) * ((h j - h i) * h j) else 0 := by
    rw [sum_adj_swap G (fun i j ↦ Real.cos (u j - u i) * ((h i - h j) * h i))]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> [rw [show u i - u j = -(u j - u i) by ring, Real.cos_neg]; rfl]
  have hpair : 2 * (∑ i : Fin n, ∑ j : Fin n,
        if G.Adj i j then Real.cos (u j - u i) * ((h i - h j) * h i) else 0) =
      ∑ i : Fin n, ∑ j : Fin n,
        if G.Adj i j then Real.cos (u j - u i) * (h j - h i) ^ 2 else 0 := by
    rw [two_mul]; conv_lhs => rhs; rw [hswap]
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  rw [← hpair]; ring

/-- **Hessian coercivity on `\mathcal{I}_0`**: if `G` is connected, `0 < κ`, and every edge of `G`
has `0 < cos (u j - u i)`, then `kuramotoHessian G κ u` is strictly coercive on
`kuramotoZeroSumSubspace n`. -/
theorem exists_pos_kuramotoHessian_coercive {n : ℕ} {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    {κ : ℝ} (hκ : 0 < κ) {u : EuclideanSpace ℝ (Fin n)}
    (hcos : ∀ i j : Fin n, G.Adj i j → 0 < Real.cos (u j - u i)) :
    ∃ c > 0, ∀ h ∈ kuramotoZeroSumSubspace n, c * ‖h‖ ^ 2 ≤ ⟪kuramotoHessian G κ u h, h⟫ := by
  classical
  let Q : EuclideanSpace ℝ (Fin n) → ℝ := fun h ↦ ⟪kuramotoHessian G κ u h, h⟫
  have hQ_nn : ∀ h : EuclideanSpace ℝ (Fin n), 0 ≤ Q h := fun h ↦ by
    dsimp only [Q]; rw [inner_kuramotoHessian_self]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
    split_ifs with hadj; exacts [mul_nonneg (hcos i j hadj).le (sq_nonneg _), le_rfl]
  have hQ_pos : ∀ h ∈ kuramotoZeroSumSubspace n, h ≠ 0 → 0 < Q h := fun h hh hne ↦ by
    refine lt_of_le_of_ne (hQ_nn h) fun h0 ↦ hne ?_
    have hsum0 : (∑ i : Fin n, ∑ j : Fin n,
        if G.Adj i j then Real.cos (u j - u i) * (h j - h i) ^ 2 else 0) = 0 := by
      have heq := h0.symm; dsimp only [Q] at heq
      rw [inner_kuramotoHessian_self, mul_eq_zero] at heq
      exact heq.resolve_left (by positivity)
    have hadj_eq : ∀ i j : Fin n, G.Adj i j → h i = h j := fun i j hadj ↦ by
      have hrow0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ by
        split_ifs with hab; exacts [mul_nonneg (hcos a b hab).le (sq_nonneg _), le_rfl]).mp
        hsum0 i (Finset.mem_univ i)
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ by
        split_ifs with hik; exacts [mul_nonneg (hcos i k hik).le (sq_nonneg _), le_rfl]).mp
        hrow0 j (Finset.mem_univ j)
      simp only [hadj, ↓reduceIte, mul_eq_zero] at hterm0
      linarith [sq_eq_zero_iff.mp (hterm0.resolve_left (hcos i j hadj).ne')]
    have hwalk_eq : ∀ {a b : Fin n} (_ : G.Walk a b), h a = h b := by
      intro a b p; induction p with
      | nil => rfl
      | cons hadj _ ih => exact (hadj_eq _ _ hadj).trans ih
    have hall_eq : ∀ i j : Fin n, h i = h j := fun i j ↦
      (hconn.preconnected i j).elim fun p ↦ hwalk_eq p
    ext i
    have hsum_h : ∑ j : Fin n, h j = (n : ℝ) * h i := by
      rw [Finset.sum_congr rfl fun j _ ↦ hall_eq j i, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul]
    exact (mul_eq_zero.mp (hsum_h.symm.trans hh)).resolve_left
      (Nat.cast_ne_zero.mpr (Fin.pos i).ne')
  let S : Set (EuclideanSpace ℝ (Fin n)) :=
    (kuramotoZeroSumSubspace n : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.sphere 0 1
  rcases S.eq_empty_or_nonempty with hS_emp | hS_ne
  · refine ⟨1, zero_lt_one, fun h hh ↦ ?_⟩
    by_cases hh0 : h = 0
    · subst hh0; simp
    · exfalso
      have hmem : ‖h‖⁻¹ • h ∈ S := ⟨(kuramotoZeroSumSubspace n).smul_mem ‖h‖⁻¹ hh,
        by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hh0)]⟩
      rw [hS_emp] at hmem; exact hmem
  · have hS_comp : IsCompact S :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).inter_left
        (isClosed_kuramotoZeroSumSubspace n)
    have hQ_cont : Continuous Q := Continuous.inner (kuramotoHessian G κ u).continuous continuous_id
    obtain ⟨h₀, hh₀S, hh₀_min⟩ := hS_comp.exists_isMinOn hS_ne hQ_cont.continuousOn
    have hh₀_ne : h₀ ≠ 0 := fun h0 ↦ by
      have hs : ‖h₀‖ = 1 := by simpa using hh₀S.2
      rw [h0, norm_zero] at hs; norm_num at hs
    refine ⟨Q h₀, hQ_pos h₀ hh₀S.1 hh₀_ne, fun h hh ↦ ?_⟩
    by_cases hh0 : h = 0
    · subst hh0; simp
    · have hn_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh0
      have hu_mem : ‖h‖⁻¹ • h ∈ S := ⟨(kuramotoZeroSumSubspace n).smul_mem ‖h‖⁻¹ hh,
        by simp [norm_smul, inv_mul_cancel₀ hn_pos.ne']⟩
      have hle0 : Q h₀ ≤ Q (‖h‖⁻¹ • h) := hh₀_min hu_mem
      have hscale : Q (‖h‖⁻¹ • h) = (‖h‖⁻¹) ^ 2 * Q h := by
        dsimp only [Q]; rw [map_smul, real_inner_smul_left, real_inner_smul_right]; ring
      rw [hscale] at hle0
      have hmul := mul_le_mul_of_nonneg_right hle0 (sq_nonneg ‖h‖)
      have hcancel : (‖h‖⁻¹) ^ 2 * Q h * ‖h‖ ^ 2 = Q h := by field_simp [hn_pos.ne']
      rwa [hcancel] at hmul

/-! ## Part 2: Deterministic Common-Neighbor Energy Lower Bounds -/

section CommonNeighborBounds

private lemma mul_ncard_commonNeighbors_le_kuramotoTorusEnergy_of_pair_bound
    {n : ℕ} {G : SimpleGraph (Fin n)} {κ c : ℝ} (hκ : 0 ≤ κ)
    {z : Fin n → Circle} {k ℓ : Fin n} (hkℓ : k ≠ ℓ)
    (hpair : ∀ r ∈ G.commonNeighbors k ℓ,
      c ≤ (1 - ((z k * (z r)⁻¹ : Circle) : ℂ).re) + (1 - ((z ℓ * (z r)⁻¹ : Circle) : ℂ).re)) :
    c * κ * ((G.commonNeighbors k ℓ).ncard : ℝ) ≤ kuramotoTorusEnergy G κ z := by
  classical
  let C : Finset (Fin n) := (G.commonNeighbors k ℓ).toFinset
  have hcard : (C.card : ℝ) = ((G.commonNeighbors k ℓ).ncard : ℝ) := by
    rw [Set.ncard_eq_toFinset_card']
  let g (i j : Fin n) : ℝ := if G.Adj i j then 1 - ((z j * (z i)⁻¹ : Circle) : ℂ).re else 0
  have hg_nn : ∀ i j : Fin n, 0 ≤ g i j := fun i j ↦ by
    dsimp only [g]; split_ifs; exacts [sub_re_mul_inv_nonneg _ _, le_rfl]
  have hdisj : Disjoint ({k, ℓ} : Finset (Fin n)) C := by
    rw [Finset.disjoint_insert_left, Finset.disjoint_singleton_left]
    exact ⟨fun h ↦ G.notMem_commonNeighbors_left k ℓ (Set.mem_toFinset.mp h),
      fun h ↦ G.notMem_commonNeighbors_right k ℓ (Set.mem_toFinset.mp h)⟩
  have hrow_k : ∑ r ∈ C, (1 - ((z k * (z r)⁻¹ : Circle) : ℂ).re) ≤ ∑ j : Fin n, g k j := by
    calc ∑ r ∈ C, (1 - ((z k * (z r)⁻¹ : Circle) : ℂ).re)
        = ∑ r ∈ C, g k r := Finset.sum_congr rfl fun r hr ↦ by
            have hadj : G.Adj k r := (Set.mem_toFinset.mp hr).1
            simp only [g, hadj, ↓reduceIte, re_mul_inv_comm]
      _ ≤ ∑ j : Fin n, g k j :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ C) fun j _ _ ↦ hg_nn k j
  have hrow_ℓ : ∑ r ∈ C, (1 - ((z ℓ * (z r)⁻¹ : Circle) : ℂ).re) ≤ ∑ j : Fin n, g ℓ j := by
    calc ∑ r ∈ C, (1 - ((z ℓ * (z r)⁻¹ : Circle) : ℂ).re)
        = ∑ r ∈ C, g ℓ r := Finset.sum_congr rfl fun r hr ↦ by
            have hadj : G.Adj ℓ r := (Set.mem_toFinset.mp hr).2
            simp only [g, hadj, ↓reduceIte, re_mul_inv_comm]
      _ ≤ ∑ j : Fin n, g ℓ j :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ C) fun j _ _ ↦ hg_nn ℓ j
  have hrow_r : ∀ r ∈ C, (1 - ((z k * (z r)⁻¹ : Circle) : ℂ).re) +
      (1 - ((z ℓ * (z r)⁻¹ : Circle) : ℂ).re) ≤ ∑ j : Fin n, g r j := fun r hr ↦ by
    have hr' := Set.mem_toFinset.mp hr
    calc (1 - ((z k * (z r)⁻¹ : Circle) : ℂ).re) + (1 - ((z ℓ * (z r)⁻¹ : Circle) : ℂ).re)
        = ∑ j ∈ ({k, ℓ} : Finset (Fin n)), g r j := by
            rw [Finset.sum_pair hkℓ]; simp only [g, hr'.1.symm, hr'.2.symm, ↓reduceIte]
      _ ≤ ∑ j : Fin n, g r j :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦ hg_nn r j
  have htot_ge : 2 * (c * (C.card : ℝ)) ≤ ∑ i : Fin n, ∑ j : Fin n, g i j := by
    calc 2 * (c * (C.card : ℝ)) = ∑ _r ∈ C, (2 * c) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ r ∈ C, 2 * ((1 - ((z k * (z r)⁻¹ : Circle) : ℂ).re) +
            (1 - ((z ℓ * (z r)⁻¹ : Circle) : ℂ).re)) :=
            Finset.sum_le_sum fun r hr ↦ by linarith [hpair r (Set.mem_toFinset.mp hr)]
      _ = (∑ r ∈ C, (1 - ((z k * (z r)⁻¹ : Circle) : ℂ).re) +
            ∑ r ∈ C, (1 - ((z ℓ * (z r)⁻¹ : Circle) : ℂ).re)) +
          ∑ r ∈ C, ((1 - ((z k * (z r)⁻¹ : Circle) : ℂ).re) +
            (1 - ((z ℓ * (z r)⁻¹ : Circle) : ℂ).re)) := by simp_rw [two_mul, Finset.sum_add_distrib]
      _ ≤ (∑ j : Fin n, g k j + ∑ j : Fin n, g ℓ j) + ∑ r ∈ C, ∑ j : Fin n, g r j :=
            add_le_add (add_le_add hrow_k hrow_ℓ) (Finset.sum_le_sum hrow_r)
      _ = ∑ i ∈ ({k, ℓ} : Finset (Fin n)) ∪ C, ∑ j : Fin n, g i j := by
            rw [Finset.sum_union hdisj, Finset.sum_pair hkℓ]
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, g i j :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦
              Finset.sum_nonneg fun j _ ↦ hg_nn i j
  rw [kuramotoTorusEnergy_def, ← hcard]
  have hmul := mul_le_mul_of_nonneg_left htot_ge (show 0 ≤ κ / 2 by linarith)
  linarith [show (κ / 2) * (2 * (c * (C.card : ℝ))) = c * κ * (C.card : ℝ) by ring]

/-- **Antipodal common-neighbor energy lower bound**: if `0 ≤ κ` and `z k = -z ℓ`, then
`2 * κ * ((G.commonNeighbors k ℓ).ncard : ℝ) ≤ kuramotoTorusEnergy G κ z`. -/
theorem two_mul_ncard_commonNeighbors_le_kuramotoTorusEnergy_of_eq_neg
    {n : ℕ} (G : SimpleGraph (Fin n)) {κ : ℝ} (hκ : 0 ≤ κ)
    {z : Fin n → Circle} {k ℓ : Fin n} (hanti : z k = -z ℓ) :
    2 * κ * ((G.commonNeighbors k ℓ).ncard : ℝ) ≤ kuramotoTorusEnergy G κ z := by
  have hkℓ : k ≠ ℓ := fun h ↦ by subst h; exact circle_ne_neg_self (z k) hanti
  refine mul_ncard_commonNeighbors_le_kuramotoTorusEnergy_of_pair_bound hκ hkℓ fun r _ ↦ ?_
  have hre : ((z k * (z r)⁻¹ : Circle) : ℂ).re = -((z ℓ * (z r)⁻¹ : Circle) : ℂ).re := by
    rw [hanti, neg_mul, Circle.coe_neg, Complex.neg_re]
  linarith

/-- **Sector-boundary antipodal common-neighbor bound**: if `z ∉ torusIndexDomain n` and
`0 ≤ κ`, there exists `k : Fin n` with `z k = -z (k - 1)` and
`2 * κ * ((G.commonNeighbors k (k - 1)).ncard : ℝ) ≤ kuramotoTorusEnergy G κ z`. -/
theorem exists_two_mul_ncard_commonNeighbors_le_of_notMem_torusIndexDomain
    {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n)) {κ : ℝ} (hκ : 0 ≤ κ)
    {z : Fin n → Circle} (hz : z ∉ torusIndexDomain n) :
    ∃ k : Fin n, z k = -z (k - 1) ∧
      2 * κ * ((G.commonNeighbors k (k - 1)).ncard : ℝ) ≤ kuramotoTorusEnergy G κ z := by
  rw [mem_torusIndexDomain_iff] at hz; push Not at hz
  obtain ⟨k, hk⟩ := hz; rw [cyclicPrev_eq_sub_one] at hk
  exact ⟨k, hk, two_mul_ncard_commonNeighbors_le_kuramotoTorusEnergy_of_eq_neg G hκ hk⟩

/-- `(κ / 2)` corollary for `z ∉ torusIndexDomain n`. -/
theorem exists_half_mul_ncard_commonNeighbors_le_of_notMem_torusIndexDomain
    {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n)) {κ : ℝ} (hκ : 0 ≤ κ)
    {z : Fin n → Circle} (hz : z ∉ torusIndexDomain n) :
    ∃ k : Fin n, z k = -z (k - 1) ∧
      (κ / 2) * ((G.commonNeighbors k (k - 1)).ncard : ℝ) ≤ kuramotoTorusEnergy G κ z := by
  obtain ⟨k, hk, hle⟩ := exists_two_mul_ncard_commonNeighbors_le_of_notMem_torusIndexDomain G hκ hz
  exact ⟨k, hk, by nlinarith [Nat.cast_nonneg (α := ℝ) (G.commonNeighbors k (k - 1)).ncard]⟩

/-- **Quarter-turn (`≥ π / 2`) common-neighbor energy lower bound**: if `0 ≤ κ`, `G.Adj k ℓ`, and
`π / 2 ≤ Circle.geodesicDist (z k) (z ℓ)`, then
`(2 - Real.sqrt 2) * κ * ((G.commonNeighbors k ℓ).ncard : ℝ) ≤ kuramotoTorusEnergy G κ z`. -/
theorem two_sub_sqrt_two_mul_ncard_commonNeighbors_le_kuramotoTorusEnergy
    {n : ℕ} (G : SimpleGraph (Fin n)) {κ : ℝ} (hκ : 0 ≤ κ) {z : Fin n → Circle} {k ℓ : Fin n}
    (hadj : G.Adj k ℓ) (hdist : Real.pi / 2 ≤ Circle.geodesicDist (z k) (z ℓ)) :
    (2 - Real.sqrt 2) * κ * ((G.commonNeighbors k ℓ).ncard : ℝ) ≤ kuramotoTorusEnergy G κ z := by
  have hre_nonpos := re_mul_inv_nonpos_iff_pi_div_two_le_geodesicDist.mpr hdist
  refine mul_ncard_commonNeighbors_le_kuramotoTorusEnergy_of_pair_bound hκ (G.ne_of_adj hadj)
    fun r _ ↦ ?_
  let u : ℂ := ((z k * (z r)⁻¹ : Circle) : ℂ)
  let v : ℂ := ((z ℓ * (z r)⁻¹ : Circle) : ℂ)
  have hu_sq : u.re ^ 2 + u.im ^ 2 = 1 := by
    have hns := Circle.normSq_coe (z k * (z r)⁻¹); rw [Complex.normSq_apply] at hns
    linear_combination hns
  have hv_sq : v.re ^ 2 + v.im ^ 2 = 1 := by
    have hns := Circle.normSq_coe (z ℓ * (z r)⁻¹); rw [Complex.normSq_apply] at hns
    linear_combination hns
  have hdot : u.re * v.re + u.im * v.im = ((z ℓ * (z k)⁻¹ : Circle) : ℂ).re := by
    have hprod : (z ℓ * (z r)⁻¹) * (z k * (z r)⁻¹)⁻¹ = z ℓ * (z k)⁻¹ := by
      rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
    have hcoe : v * star u = ((z ℓ * (z k)⁻¹ : Circle) : ℂ) := by
      rw [← hprod, Circle.coe_mul, Circle.coe_inv_eq_conj, Complex.star_def]
    have hre := congrArg Complex.re hcoe
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im] at hre; linarith
  have hsum_sq_le : (u.re + v.re) ^ 2 ≤ 2 := by
    nlinarith [hu_sq, hv_sq, hdot, hre_nonpos, sq_nonneg (u.im + v.im)]
  have hsum_le : u.re + v.re ≤ Real.sqrt 2 :=
    (le_abs_self _).trans (Real.sqrt_sq_eq_abs _ ▸ Real.sqrt_le_sqrt hsum_sq_le)
  change 2 - Real.sqrt 2 ≤ (1 - u.re) + (1 - v.re); linarith

/-- `(κ / 2)` corollary for edges with `π / 2 ≤ Circle.geodesicDist (z k) (z ℓ)`. -/
theorem half_mul_ncard_commonNeighbors_le_kuramotoTorusEnergy
    {n : ℕ} (G : SimpleGraph (Fin n)) {κ : ℝ} (hκ : 0 ≤ κ) {z : Fin n → Circle} {k ℓ : Fin n}
    (hadj : G.Adj k ℓ) (hdist : Real.pi / 2 ≤ Circle.geodesicDist (z k) (z ℓ)) :
    (κ / 2) * ((G.commonNeighbors k ℓ).ncard : ℝ) ≤ kuramotoTorusEnergy G κ z := by
  have hmain := two_sub_sqrt_two_mul_ncard_commonNeighbors_le_kuramotoTorusEnergy G hκ hadj hdist
  have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 3 / 2)]; norm_num
  have hprod_nn : 0 ≤ κ * ((G.commonNeighbors k ℓ).ncard : ℝ) := mul_nonneg hκ (Nat.cast_nonneg _)
  linarith [mul_le_mul_of_nonneg_right (show (1 / 2 : ℝ) ≤ 2 - Real.sqrt 2 by linarith) hprod_nn]

/-- Sharpness witness on `Fin 5` (`m = 3` common neighbors at midpoint angle `π / 4` between
orthogonal endpoints `1` and `exp (π / 2)`) showing that `κ * (G.commonNeighbors k ℓ).ncard`
can strictly exceed `kuramotoTorusEnergy G κ z` under `G.Adj k ℓ` and
`π / 2 ≤ Circle.geodesicDist (z k) (z ℓ)`. -/
theorem exists_geodesicDist_ge_pi_div_two_kuramotoTorusEnergy_lt_mul_ncard :
    ∃ (G : SimpleGraph (Fin 5)) (z : Fin 5 → Circle) (k ℓ : Fin 5), G.Adj k ℓ ∧
      Real.pi / 2 ≤ Circle.geodesicDist (z k) (z ℓ) ∧
      kuramotoTorusEnergy G 1 z < 1 * ((G.commonNeighbors k ℓ).ncard : ℝ) := by
  let G : SimpleGraph (Fin 5) := SimpleGraph.fromRel fun i j : Fin 5 ↦
    (i = 0 ∧ j = 1) ∨ ((i = 0 ∨ i = 1) ∧ (j = 2 ∨ j = 3 ∨ j = 4))
  let u : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 fun i : Fin 5 ↦
    if i = 0 then 0 else if i = 1 then Real.pi / 2 else Real.pi / 4
  have hu : ∀ i : Fin 5, u i =
      if i = 0 then 0 else if i = 1 then Real.pi / 2 else Real.pi / 4 := fun _ ↦ rfl
  refine ⟨G, phaseToTorus u, 0, 1, by simp [G, SimpleGraph.fromRel_adj], ?_, ?_⟩
  · simp only [phaseToTorus_apply, hu, ↓reduceIte, show (1 : Fin 5) ≠ 0 by decide,
      Circle.exp_zero, Circle.geodesicDist_one_exp_pi_div_two, le_rfl]
  · have hcn : G.commonNeighbors 0 1 = ({2, 3, 4} : Set (Fin 5)) := by
      ext r; fin_cases r <;> simp [G, SimpleGraph.mem_commonNeighbors, SimpleGraph.fromRel_adj]
    have hncard : (G.commonNeighbors 0 1).ncard = 3 := by rw [hcn]; simp
    rw [hncard, Nat.cast_ofNat, one_mul, kuramotoTorusEnergy_phaseToTorus, kuramotoEnergy_def]
    have hsum : (∑ i : Fin 5, ∑ j : Fin 5,
        @ite ℝ (G.Adj i j) (Classical.propDecidable _) (1 - Real.cos (u j - u i)) 0) =
        14 - 6 * √2 := by
      have hite : (∑ i : Fin 5, ∑ j : Fin 5,
          @ite ℝ (G.Adj i j) (Classical.propDecidable _) (1 - Real.cos (u j - u i)) 0) =
          ∑ i : Fin 5, ∑ j : Fin 5, if G.Adj i j then 1 - Real.cos (u j - u i) else 0 :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl
      rw [hite]; simp only [Fin.sum_univ_five, Fin.isValue, G, SimpleGraph.fromRel_adj, hu]
      norm_num [show Real.pi / 4 - Real.pi / 2 = -(Real.pi / 4) by ring,
        show Real.pi / 2 - Real.pi / 4 = Real.pi / 4 by ring, Real.cos_pi_div_four]; ring
    rw [hsum]
    have hgt : (4 : ℝ) < 3 * √2 := by
      have hsq : (4 : ℝ) ^ 2 < (3 * √2) ^ 2 := by rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    linarith

end CommonNeighborBounds

/-! ## Part 3: Variational Local Minima, Asymptotic Stability, and Positive Scale Invariance -/

/-- A zero-sum Euclidean phase vector `uStar` is a local-minimum Kuramoto equilibrium in winding
sector `q` when `uStar ∈ kuramotoZeroSumSubspace n`, `phaseToTorus uStar ∈ torusSector n q`,
`IsLocalMin (kuramotoEnergy G κ) uStar`, and `kuramotoVectorField G κ uStar = 0`. -/
def IsLocalMinKuramotoEq {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n)) (κ : ℝ)
    (q : ℤ) (uStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  uStar ∈ kuramotoZeroSumSubspace n ∧ phaseToTorus uStar ∈ torusSector n q ∧
  IsLocalMin (kuramotoEnergy G κ) uStar ∧ kuramotoVectorField G κ uStar = 0
theorem isLocalMinKuramotoEq_def {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n)) (κ : ℝ)
    (q : ℤ) (uStar : EuclideanSpace ℝ (Fin n)) : IsLocalMinKuramotoEq G κ q uStar =
      (uStar ∈ kuramotoZeroSumSubspace n ∧ phaseToTorus uStar ∈ torusSector n q ∧
        IsLocalMin (kuramotoEnergy G κ) uStar ∧ kuramotoVectorField G κ uStar = 0) := by rfl
@[simp, grind =]
theorem isLocalMinKuramotoEq_iff {n : ℕ} [NeZero n] {G : SimpleGraph (Fin n)} {κ : ℝ}
    {q : ℤ} {uStar : EuclideanSpace ℝ (Fin n)} : IsLocalMinKuramotoEq G κ q uStar ↔
      uStar ∈ kuramotoZeroSumSubspace n ∧ phaseToTorus uStar ∈ torusSector n q ∧
      IsLocalMin (kuramotoEnergy G κ) uStar ∧ kuramotoVectorField G κ uStar = 0 := by rfl

/-- Genuine Lyapunov and local asymptotic stability on `kuramotoZeroSumSubspace n` for a
Kuramoto equilibrium `uStar` in winding sector `q`. -/
def IsAsymptoticallyStableKuramotoEq {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n)) (κ : ℝ)
    (q : ℤ) (uStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  uStar ∈ kuramotoZeroSumSubspace n ∧ phaseToTorus uStar ∈ torusSector n q ∧
  kuramotoVectorField G κ uStar = 0 ∧
  (∀ ε > 0, ∃ δ > 0, ∀ u₀ ∈ kuramotoZeroSumSubspace n, ‖u₀ - uStar‖ < δ →
    ∀ u : ℝ → EuclideanSpace ℝ (Fin n), u 0 = u₀ →
      (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u (kuramotoVectorField G κ (u t)) (Ici 0) t) →
      ∀ t ∈ Ici (0 : ℝ), ‖u t - uStar‖ < ε) ∧
  (∃ δ > 0, ∀ u₀ ∈ kuramotoZeroSumSubspace n, ‖u₀ - uStar‖ < δ →
    (∃ u : ℝ → EuclideanSpace ℝ (Fin n), u 0 = u₀ ∧ ∀ t ∈ Ici (0 : ℝ),
      u t ∈ kuramotoZeroSumSubspace n ∧ HasDerivAt u (kuramotoVectorField G κ (u t)) t) ∧
    ∀ u : ℝ → EuclideanSpace ℝ (Fin n), u 0 = u₀ →
      (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u (kuramotoVectorField G κ (u t)) (Ici 0) t) →
      Tendsto u atTop (nhds uStar))
theorem isAsymptoticallyStableKuramotoEq_def {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n))
    (κ : ℝ) (q : ℤ) (uStar : EuclideanSpace ℝ (Fin n)) :
    IsAsymptoticallyStableKuramotoEq G κ q uStar =
      (uStar ∈ kuramotoZeroSumSubspace n ∧ phaseToTorus uStar ∈ torusSector n q ∧
        kuramotoVectorField G κ uStar = 0 ∧
        (∀ ε > 0, ∃ δ > 0, ∀ u₀ ∈ kuramotoZeroSumSubspace n, ‖u₀ - uStar‖ < δ →
          ∀ u : ℝ → EuclideanSpace ℝ (Fin n), u 0 = u₀ →
            (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u (kuramotoVectorField G κ (u t)) (Ici 0) t) →
            ∀ t ∈ Ici (0 : ℝ), ‖u t - uStar‖ < ε) ∧
        (∃ δ > 0, ∀ u₀ ∈ kuramotoZeroSumSubspace n, ‖u₀ - uStar‖ < δ →
          (∃ u : ℝ → EuclideanSpace ℝ (Fin n), u 0 = u₀ ∧ ∀ t ∈ Ici (0 : ℝ),
            u t ∈ kuramotoZeroSumSubspace n ∧ HasDerivAt u (kuramotoVectorField G κ (u t)) t) ∧
          ∀ u : ℝ → EuclideanSpace ℝ (Fin n), u 0 = u₀ →
            (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u (kuramotoVectorField G κ (u t)) (Ici 0) t) →
            Tendsto u atTop (nhds uStar))) := by rfl
@[simp, grind =]
theorem isAsymptoticallyStableKuramotoEq_iff {n : ℕ} [NeZero n] {G : SimpleGraph (Fin n)}
    {κ : ℝ} {q : ℤ} {uStar : EuclideanSpace ℝ (Fin n)} :
    IsAsymptoticallyStableKuramotoEq G κ q uStar ↔
      uStar ∈ kuramotoZeroSumSubspace n ∧ phaseToTorus uStar ∈ torusSector n q ∧
      kuramotoVectorField G κ uStar = 0 ∧
      (∀ ε > 0, ∃ δ > 0, ∀ u₀ ∈ kuramotoZeroSumSubspace n, ‖u₀ - uStar‖ < δ →
        ∀ u : ℝ → EuclideanSpace ℝ (Fin n), u 0 = u₀ →
          (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u (kuramotoVectorField G κ (u t)) (Ici 0) t) →
          ∀ t ∈ Ici (0 : ℝ), ‖u t - uStar‖ < ε) ∧
      (∃ δ > 0, ∀ u₀ ∈ kuramotoZeroSumSubspace n, ‖u₀ - uStar‖ < δ →
        (∃ u : ℝ → EuclideanSpace ℝ (Fin n), u 0 = u₀ ∧ ∀ t ∈ Ici (0 : ℝ),
          u t ∈ kuramotoZeroSumSubspace n ∧ HasDerivAt u (kuramotoVectorField G κ (u t)) t) ∧
        ∀ u : ℝ → EuclideanSpace ℝ (Fin n), u 0 = u₀ →
          (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u (kuramotoVectorField G κ (u t)) (Ici 0) t) →
          Tendsto u atTop (nhds uStar)) := by rfl

/-- Every local minimum of `kuramotoEnergy G κ` is a stationary point of
`kuramotoVectorField G κ`. -/
theorem kuramotoVectorField_eq_zero_of_isLocalMin {n : ℕ} (G : SimpleGraph (Fin n)) (κ : ℝ)
    {uStar : EuclideanSpace ℝ (Fin n)} (hmin : IsLocalMin (kuramotoEnergy G κ) uStar) :
    kuramotoVectorField G κ uStar = 0 := by
  have hfderiv0 := hmin.hasFDerivAt_eq_zero (hasFDerivAt_kuramotoEnergy G κ uStar)
  rwa [← map_zero (innerSL ℝ), innerSL_inj, neg_eq_zero] at hfderiv0

/-- **Variational local-minimum existence in `torusSector n q`**: if `z₀` lies in
`torusSector n q` and strictly beats every frontier configuration, lifting the global sector
minimizer to zero-mean coordinates gives `uStar` with `IsLocalMinKuramotoEq G κ q uStar`. -/
theorem exists_localMinKuramotoEq_of_lt_frontier {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n))
    (κ : ℝ) {q : ℤ} {z₀ : Fin n → Circle} (hz₀ : z₀ ∈ torusSector n q)
    (hfront : ∀ z ∈ frontier (torusSector n q),
      kuramotoTorusEnergy G κ z₀ < kuramotoTorusEnergy G κ z) :
    ∃ uStar : EuclideanSpace ℝ (Fin n), IsLocalMinKuramotoEq G κ q uStar ∧
      kuramotoEnergy G κ uStar ≤ kuramotoTorusEnergy G κ z₀ ∧
      ∀ z ∈ closure (torusSector n q),
        kuramotoEnergy G κ uStar ≤ kuramotoTorusEnergy G κ z := by
  obtain ⟨zStar, hzStar_cl, hzStar_min⟩ :=
    (isCompact_closure_torusSector n q).exists_isMinOn ⟨z₀, subset_closure hz₀⟩
      (continuous_kuramotoTorusEnergy G κ).continuousOn
  have hzStar_le_z₀ : kuramotoTorusEnergy G κ zStar ≤ kuramotoTorusEnergy G κ z₀ :=
    hzStar_min (subset_closure hz₀)
  have hzStar_sec : zStar ∈ torusSector n q := by
    rw [closure_torusSector_eq_union_frontier] at hzStar_cl
    exact hzStar_cl.resolve_right fun hfr ↦ (not_lt.mpr hzStar_le_z₀) (hfront zStar hfr)
  let θ : Fin n → ℝ := fun i ↦ Complex.arg ((zStar i : Circle) : ℂ)
  let μ : ℝ := (∑ i : Fin n, θ i) / (n : ℝ)
  let uStar : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i : Fin n ↦ θ i - μ
  have huStar_apply : ∀ i : Fin n, uStar i = θ i - μ := fun _ ↦ rfl
  have huStar_zero : uStar ∈ kuramotoZeroSumSubspace n := by
    rw [mem_kuramotoZeroSumSubspace_iff]
    simp only [huStar_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, μ]
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n)), sub_self]
  have hphase_eq : phaseToTorus uStar = fun i ↦ Circle.exp (-μ) * zStar i := by
    ext i; simp only [phaseToTorus_apply, huStar_apply, θ]
    rw [sub_eq_neg_add, Circle.exp_add, Circle.exp_arg]
  have huStar_sec : phaseToTorus uStar ∈ torusSector n q := by
    rwa [hphase_eq, mem_torusSector_mul_const]
  have henergy_eq : kuramotoEnergy G κ uStar = kuramotoTorusEnergy G κ zStar := by
    rw [← kuramotoTorusEnergy_phaseToTorus, hphase_eq, kuramotoTorusEnergy_mul_const]
  have huStar_locMin : IsLocalMin (kuramotoEnergy G κ) uStar := by
    have hopen := (isOpen_torusSector n q).preimage (continuous_phaseToTorus n)
    refine eventually_of_mem (hopen.mem_nhds huStar_sec) fun u hu ↦ ?_
    rw [henergy_eq, ← kuramotoTorusEnergy_phaseToTorus]; exact hzStar_min (subset_closure hu)
  exact ⟨uStar, ⟨huStar_zero, huStar_sec, huStar_locMin,
    kuramotoVectorField_eq_zero_of_isLocalMin G κ huStar_locMin⟩,
    henergy_eq ▸ hzStar_le_z₀, fun z hz ↦ henergy_eq ▸ hzStar_min hz⟩

/-- **Nonlinear asymptotic stability criterion on `kuramotoZeroSumSubspace n`**: if `G` is
connected, `0 < κ`, `uStar ∈ kuramotoZeroSumSubspace n` is an equilibrium in
`torusSector n q`, and every edge in `G` has geodesic distance `< π / 2`, then `uStar`
satisfies `IsAsymptoticallyStableKuramotoEq G κ q uStar`. -/
theorem isAsymptoticallyStableKuramotoEq_of_geodesicDist_lt_pi_div_two
    {n : ℕ} [NeZero n] {G : SimpleGraph (Fin n)} (hconn : G.Connected) {κ : ℝ} (hκ : 0 < κ)
    {q : ℤ} {uStar : EuclideanSpace ℝ (Fin n)} (hu_sub : uStar ∈ kuramotoZeroSumSubspace n)
    (hu_sec : phaseToTorus uStar ∈ torusSector n q)
    (hu_eq : kuramotoVectorField G κ uStar = 0)
    (hdist : ∀ i j : Fin n, G.Adj i j →
      Circle.geodesicDist (phaseToTorus uStar i) (phaseToTorus uStar j) < Real.pi / 2) :
    IsAsymptoticallyStableKuramotoEq G κ q uStar := by
  have hcos : ∀ i j : Fin n, G.Adj i j → 0 < Real.cos (uStar j - uStar i) := fun i j hadj ↦
    (cos_sub_pos_iff_geodesicDist_phaseToTorus_lt_pi_div_two uStar i j).mpr (hdist i j hadj)
  obtain ⟨c, hc_pos, hcoerc⟩ := exists_pos_kuramotoHessian_coercive hconn hκ hcos
  have hnegDef : ∀ v ∈ kuramotoZeroSumSubspace n,
      ⟪(-kuramotoHessian G κ uStar) v, v⟫ ≤ -c * ‖v‖ ^ 2 := fun v hv ↦ by
    rw [neg_apply, inner_neg_left, neg_mul]; exact neg_le_neg (hcoerc v hv)
  have hsmooth : ContDiffOn ℝ 1 (kuramotoVectorField G κ) univ :=
    (contDiff_kuramotoVectorField G κ).contDiffOn.of_le le_top
  obtain ⟨δ₀, hδ₀_pos, hstab⟩ :=
    existsUnique_globalForward_expConv_of_hasFDerivAt_negDef isOpen_univ hsmooth (mem_univ uStar)
      hu_eq (hasFDerivAt_kuramotoVectorField G κ uStar) (isClosed_kuramotoZeroSumSubspace n)
      (fun x _ ↦ kuramotoVectorField_mem_kuramotoZeroSumSubspace G κ x) hc_pos hnegDef
  refine ⟨hu_sub, hu_sec, hu_eq, ?_, ?_⟩
  · intro ε hε
    refine ⟨min δ₀ ε, lt_min hδ₀_pos hε, fun u₀ hu₀_sub hu₀_lt u hu0 hu t ht ↦ ?_⟩
    obtain ⟨γ, _, hγ_props, hγ_uniq⟩ := hstab u₀
      ((kuramotoZeroSumSubspace n).sub_mem hu₀_sub hu_sub) (hu₀_lt.trans_le (min_le_left _ _))
    rw [hγ_uniq u hu0 (fun s hs ↦ ⟨mem_univ _, hu s hs⟩) ht]
    have hexp_le : Real.exp (-(c / 2) * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht)
    calc ‖γ t - uStar‖ ≤ ‖u₀ - uStar‖ * Real.exp (-(c / 2) * t) := (hγ_props t ht).2.2.2
      _ ≤ ‖u₀ - uStar‖ * 1 := mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _)
      _ < ε := by linarith [hu₀_lt.trans_le (min_le_right δ₀ ε)]
  · refine ⟨δ₀, hδ₀_pos, fun u₀ hu₀_sub hu₀_lt ↦ ?_⟩
    obtain ⟨γ, hγ0, hγ_props, hγ_uniq⟩ := hstab u₀
      ((kuramotoZeroSumSubspace n).sub_mem hu₀_sub hu_sub) hu₀_lt
    refine ⟨⟨γ, hγ0, fun t ht ↦ ⟨?_, (hγ_props t ht).2.2.1⟩⟩, fun u hu0 hu ↦ ?_⟩
    · simpa using (kuramotoZeroSumSubspace n).add_mem (hγ_props t ht).2.1 hu_sub
    · rw [tendsto_iff_norm_sub_tendsto_zero]
      have hexp0 : Tendsto (fun t : ℝ ↦ ‖u₀ - uStar‖ * Real.exp (-(c / 2) * t)) atTop (nhds 0) := by
        simpa [Function.comp_def, neg_mul] using
          (Real.tendsto_exp_neg_atTop_nhds_zero.comp
            (tendsto_id.const_mul_atTop (half_pos hc_pos))).const_mul ‖u₀ - uStar‖
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp0
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (eventually_atTop.mpr ⟨0, fun t (ht : 0 ≤ t) ↦ ?_⟩)
      rw [hγ_uniq u hu0 (fun s hs ↦ ⟨mem_univ _, hu s hs⟩) ht]; exact (hγ_props t ht).2.2.2

/-- **Asymptotic stability of the synchronous equilibrium `0`** (`q = 0`) on any connected graph
with positive coupling scale. -/
theorem isAsymptoticallyStableKuramotoEq_zero {n : ℕ} [NeZero n] {G : SimpleGraph (Fin n)}
    (hconn : G.Connected) {κ : ℝ} (hκ : 0 < κ) : IsAsymptoticallyStableKuramotoEq G κ 0 0 := by
  refine isAsymptoticallyStableKuramotoEq_of_geodesicDist_lt_pi_div_two hconn hκ
    (kuramotoZeroSumSubspace n).zero_mem ?_ (kuramotoVectorField_zero G κ) ?_
  · rw [phaseToTorus_zero, mem_torusSector_iff, mem_torusIndexDomain_iff]
    exact ⟨fun _ ↦ circle_ne_neg_self 1, torusIndex_const n 1⟩
  · intro _ _ _; simp [Real.pi_pos]

/-- **Master deterministic variational existence and stability criterion**: if `G` is connected,
`0 < κ`, `z₀ ∈ torusSector n q` strictly beats all frontier configurations, and
`kuramotoTorusEnergy G κ z₀ < (2 - √2) * κ * (G.commonNeighbors i j).ncard` for every edge, then
there exists an asymptotically stable equilibrium `uStar` in sector `q`. -/
theorem exists_asymptoticallyStableKuramotoEq_of_sector_bounds
    {n : ℕ} [NeZero n] {G : SimpleGraph (Fin n)} (hconn : G.Connected) {κ : ℝ} (hκ : 0 < κ)
    {q : ℤ} {z₀ : Fin n → Circle} (hz₀ : z₀ ∈ torusSector n q)
    (hfront : ∀ z ∈ frontier (torusSector n q),
      kuramotoTorusEnergy G κ z₀ < kuramotoTorusEnergy G κ z)
    (hcn : ∀ i j : Fin n, G.Adj i j →
      kuramotoTorusEnergy G κ z₀ < (2 - Real.sqrt 2) * κ * ((G.commonNeighbors i j).ncard : ℝ)) :
    ∃ uStar : EuclideanSpace ℝ (Fin n), IsAsymptoticallyStableKuramotoEq G κ q uStar ∧
      kuramotoEnergy G κ uStar ≤ kuramotoTorusEnergy G κ z₀ := by
  obtain ⟨uStar, ⟨hu_sub, hu_sec, _, hu_eq⟩, hu_le, _⟩ :=
    exists_localMinKuramotoEq_of_lt_frontier G κ hz₀ hfront
  refine ⟨uStar, isAsymptoticallyStableKuramotoEq_of_geodesicDist_lt_pi_div_two hconn hκ
    hu_sub hu_sec hu_eq fun i j hadj ↦ by_contra fun hge ↦ ?_, hu_le⟩
  have hlb := two_sub_sqrt_two_mul_ncard_commonNeighbors_le_kuramotoTorusEnergy G hκ.le hadj
    (not_lt.mp hge)
  rw [kuramotoTorusEnergy_phaseToTorus] at hlb; linarith [hcn i j hadj]

/-- Positive coupling-scale invariance of `IsLocalMinKuramotoEq`. -/
theorem isLocalMinKuramotoEq_iff_of_pos {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n))
    {κ₁ κ₂ : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (q : ℤ) (uStar : EuclideanSpace ℝ (Fin n)) :
    IsLocalMinKuramotoEq G κ₁ q uStar ↔ IsLocalMinKuramotoEq G κ₂ q uStar := by
  have imp : ∀ {a b : ℝ}, 0 < a → 0 < b →
      IsLocalMinKuramotoEq G a q uStar → IsLocalMinKuramotoEq G b q uStar := by
    intro a b ha hb ⟨hsub, hsec, hmin, heq0⟩
    have hscale_E : ∀ u : EuclideanSpace ℝ (Fin n),
        kuramotoEnergy G b u = (b / a) * kuramotoEnergy G a u := fun u ↦ by
      rw [← kuramotoEnergy_mul_scale, div_mul_cancel₀ _ ha.ne']
    have hmin_b : IsLocalMin (kuramotoEnergy G b) uStar :=
      hmin.mono fun u (hu : kuramotoEnergy G a uStar ≤ kuramotoEnergy G a u) ↦ by
        change kuramotoEnergy G b uStar ≤ kuramotoEnergy G b u
        rw [hscale_E uStar, hscale_E u]; exact mul_le_mul_of_nonneg_left hu (div_pos hb ha).le
    refine ⟨hsub, hsec, hmin_b, ?_⟩
    rw [show b = (b / a) * a from (div_mul_cancel₀ b ha.ne').symm, kuramotoVectorField_mul_scale,
      heq0, smul_zero]
  exact ⟨imp hκ₁ hκ₂, imp hκ₂ hκ₁⟩

private lemma isAsymptoticallyStableKuramotoEq_of_pos_scale
    {n : ℕ} [NeZero n] {G : SimpleGraph (Fin n)} {κ₁ κ₂ : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂)
    {q : ℤ} {uStar : EuclideanSpace ℝ (Fin n)} (h : IsAsymptoticallyStableKuramotoEq G κ₁ q uStar) :
    IsAsymptoticallyStableKuramotoEq G κ₂ q uStar := by
  obtain ⟨hu_sub, hu_sec, hu_eq1, hlyap, ⟨δ₁, hδ₁_pos, hattr⟩⟩ := h
  let α : ℝ := κ₂ / κ₁
  have hα_pos : 0 < α := div_pos hκ₂ hκ₁
  have hα_inv_pos : 0 < α⁻¹ := inv_pos.mpr hα_pos
  have hκ₂_eq : α * κ₁ = κ₂ := div_mul_cancel₀ κ₂ hκ₁.ne'
  have hu_eq2 : kuramotoVectorField G κ₂ uStar = 0 := by
    rw [← hκ₂_eq, kuramotoVectorField_mul_scale, hu_eq1, smul_zero]
  have hrescale_within : ∀ {u : ℝ → EuclideanSpace ℝ (Fin n)},
      (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u (kuramotoVectorField G κ₂ (u t)) (Ici 0) t) →
      ∀ τ ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s ↦ u (α⁻¹ * s))
        (kuramotoVectorField G κ₁ (u (α⁻¹ * τ))) (Ici 0) τ := by
    intro u hu τ hτ
    have ht : α⁻¹ * τ ∈ Ici (0 : ℝ) := mul_nonneg hα_inv_pos.le hτ
    have hlin : HasDerivWithinAt (fun s : ℝ ↦ α⁻¹ * s) α⁻¹ (Ici 0) τ := by
      simpa using ((hasDerivAt_id τ).const_mul α⁻¹).hasDerivWithinAt
    have hcomp := (hu (α⁻¹ * τ) ht).scomp τ hlin fun s (hs : 0 ≤ s) ↦ mul_nonneg hα_inv_pos.le hs
    have hvec : α⁻¹ • kuramotoVectorField G κ₂ (u (α⁻¹ * τ)) =
        kuramotoVectorField G κ₁ (u (α⁻¹ * τ)) := by
      rw [← hκ₂_eq, kuramotoVectorField_mul_scale, smul_smul, inv_mul_cancel₀ hα_pos.ne', one_smul]
    simpa [Function.comp_def, hvec] using hcomp
  refine ⟨hu_sub, hu_sec, hu_eq2, ?_, ?_⟩
  · intro ε hε; obtain ⟨δ, hδ_pos, hδ⟩ := hlyap ε hε
    refine ⟨δ, hδ_pos, fun u₀ hu₀_sub hu₀_lt u hu0 hu t ht ↦ ?_⟩
    have hbound := hδ u₀ hu₀_sub hu₀_lt (fun s ↦ u (α⁻¹ * s)) (by simp [hu0])
      (hrescale_within hu) (α * t) (mul_nonneg hα_pos.le ht)
    simpa [inv_mul_cancel_left₀ hα_pos.ne' t] using hbound
  · refine ⟨δ₁, hδ₁_pos, fun u₀ hu₀_sub hu₀_lt ↦ ?_⟩
    obtain ⟨⟨w, hw0, hw⟩, hw_tendsto⟩ := hattr u₀ hu₀_sub hu₀_lt
    refine ⟨⟨fun t ↦ w (α * t), by simp [hw0], fun t ht ↦ ?_⟩, fun u hu0 hu ↦ ?_⟩
    · have hαt : α * t ∈ Ici (0 : ℝ) := mul_nonneg hα_pos.le ht
      refine ⟨(hw (α * t) hαt).1, ?_⟩
      have hlin : HasDerivAt (fun s : ℝ ↦ α * s) α t := by simpa using (hasDerivAt_id t).const_mul α
      have hvec : α • kuramotoVectorField G κ₁ (w (α * t)) =
          kuramotoVectorField G κ₂ (w (α * t)) := by rw [← hκ₂_eq, kuramotoVectorField_mul_scale]
      simpa [Function.comp_def, hvec] using (hw (α * t) hαt).2.scomp t hlin
    · have hlim := hw_tendsto (fun s ↦ u (α⁻¹ * s)) (by simp [hu0]) (hrescale_within hu)
      simpa [Function.comp_def, inv_mul_cancel_left₀ hα_pos.ne'] using
        hlim.comp (tendsto_id.const_mul_atTop hα_pos)

/-- **Positive coupling-scale invariance of asymptotic stability** under
`kuramotoVectorField`. -/
theorem isAsymptoticallyStableKuramotoEq_iff_of_pos {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n))
    {κ₁ κ₂ : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (q : ℤ) (uStar : EuclideanSpace ℝ (Fin n)) :
    IsAsymptoticallyStableKuramotoEq G κ₁ q uStar ↔
      IsAsymptoticallyStableKuramotoEq G κ₂ q uStar :=
  ⟨isAsymptoticallyStableKuramotoEq_of_pos_scale hκ₁ hκ₂,
    isAsymptoticallyStableKuramotoEq_of_pos_scale hκ₂ hκ₁⟩

end KuramotoODE

end Papers.arxiv_2402_06744
