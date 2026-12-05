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

public import PaperLib.Analysis.ODE.CyclicPartition
public import PaperLib.Topology.Circle.Geodesic
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.Topology.Circle.Degree

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Winding-Number Partition and Sector Geometry of the $n$-Torus $\mathbb{T}^n$

This module formalizes the geometry and discrete winding-number decomposition of the
$n$-dimensional torus `Fin n → Circle` used to classify twisted equilibrium states of the Kuramoto
model on random geometric graphs (`arXiv:2402.06744`), under standard Lean axioms:

1. **Signed geodesic angle (`signedGeodesicAngle`)**: principal argument
   `Complex.arg ((w * z⁻¹ : Circle) : ℂ)` in `(-π, π]`, related to `Circle.geodesicDist`,
   characterized on lifts `θ - θ' ∈ (-π, π)`, and proved continuous away from antipodes.
2. **Non-antipodal domain $\mathcal{D}$ (`torusIndexDomain`)**: configurations avoiding
   adjacent antipodes `z j = -z (ODE.cyclicPrev j)`, proved rotation-invariant, open, and dense.
3. **Discrete winding index $I(\mathbf{z})$ (`torusIndex`)**: normalized cyclic sum
   `torusWindingReal` proved integer-valued everywhere, identified with `Circle.degree` of
   `torusGeodesicLoop` and with the complex contour integral `(2πi)⁻¹ ∫ (γ'/γ)`, and proved
   locally constant on $\mathcal{D}$.
4. **Winding sectors $K_q$ (`torusSector`)**: homeomorphism `torusSectorHomeomorph`
   with `Circle × torusStepSimplex n q`, convexity-driven preconnectedness and connected
   components in $\mathcal{D}$, frontier `∂K_q = closure K_q \ 𝒟`, global partition of `𝕋^n`,
   exact nonemptiness bound `|q| ≤ ((n : ℤ) - 1) / 2`, shared alternating boundary witness
   `altAntipodalTorus`, and twisted-state membership `twistedExp_mem_torusSector`.

## Main declarations

* `signedGeodesicAngle`, `abs_signedGeodesicAngle_eq_geodesicDist`,
  `signedGeodesicAngle_eq_sub_of_exp_eq`, `continuousAt_signedGeodesicAngle`.
* `torusIndexDomain`, `isOpen_torusIndexDomain`, `dense_torusIndexDomain`.
* `torusWindingReal`, `existsUnique_int_torusWindingReal`, `torusIndex`,
  `geodesicPath`, `angleChange_geodesicPath`, `contourIntegral_geodesicPath`,
  `torusGeodesicLoop`, `degree_torusGeodesicLoop`,
  `sum_contourIntegral_eq_torusIndex`, `continuousOn_torusWindingReal`,
  `isLocallyConstant_torusIndex`.
* `torusSector`, `isOpen_torusSector`, `torusStepSimplex`,
  `torusReconstruct`, `torusSectorHomeomorph`, `isPreconnected_torusSector`,
  `connectedComponentIn_torusIndexDomain_eq_torusSector`, `frontier_torusSector_eq`,
  `iUnion_torusSector_union_iUnion_frontier_eq_univ`, `torusSector_nonempty_iff`,
  `altAntipodalTorus`, `altAntipodalTorus_mem_frontier_torusSector`,
  `frontier_torusSector_inter_nonempty`, `torusCyclicGap`,
  `sum_torusCyclicGap`, `twistedExp_mem_torusSector`.

## Source correspondence

Covers `main_arxiv.tex`:
* Section 2 (`\label{geometry.space}`, lines 306–343):
  - Geodesics, $\gamma_{\mathbf{z}}$, $I(\gamma) = \frac{1}{2\pi \mathrm{i}} \int_\gamma dz/z$,
    and signed arc-length sum (lines 309–330): `signedGeodesicAngle`,
    `signedGeodesicAngle_eq_sub_of_exp_eq`, `geodesicPath`,
    `geodesicPath_unique_of_ne_neg`, `contourIntegral_geodesicPath`,
    `torusGeodesicLoop`, `degree_torusGeodesicLoop`,
    `sum_contourIntegral_eq_torusIndex`, `torusIndex`.
  - Open domain $\mathcal{D}$, local constancy of $I$, connected components $K_q$, frontier
    $\partial K_q = \overline{K_q} \setminus \mathcal{D}$, and global partition (lines 314,
    332–339): `torusIndexDomain`, `isOpen_torusIndexDomain`,
    `dense_torusIndexDomain`, `continuousOn_torusWindingReal`,
    `isLocallyConstant_torusIndex`, `torusSector`, `isOpen_torusSector`,
    `connectedComponentIn_torusIndexDomain_eq_torusSector`,
    `frontier_torusSector_eq`, `iUnion_torusSector_union_iUnion_frontier_eq_univ`.
  - Nonemptiness range $|q| \le \lfloor (n - 1) / 2 \rfloor$ and alternating boundary witness
    $(0, \pi, 0, \pi, \dots) \in \partial K_q \cap \partial K_{q'}$ for $n \ge 2$ (lines 340–341):
    `torusSector_nonempty_iff`, `torusSector_eq_empty_iff`,
    `altAntipodalTorus`, `altAntipodalTorus_mem_frontier_torusSector`,
    `frontier_torusSector_nonempty_iff`, `frontier_torusSector_inter_nonempty`.
* Section 3 (`\label{proof.main.thm}`, line 611):
  - Twisted configuration membership $(e^{\mathrm{i} q x_0}, \dots, e^{\mathrm{i} q x_{n-1}}) \in
    K_q$: `torusCyclicGap`, `sum_torusCyclicGap`, `twistedExp_mem_torusSector`.

## Formalization Notes

None.
-/

public section

open Filter Function Set Topology
open scoped unitInterval

namespace Papers.arxiv_2402_06744

open Circle

/-! ### 1. Signed shortest-arc geodesic step -/

/-- Signed shortest-arc geodesic angle from `z` to `w` on `Circle`, defined as the principal
argument `Complex.arg ((w * z⁻¹ : Circle) : ℂ)` in `(-π, π]`. -/
noncomputable def signedGeodesicAngle (z w : Circle) : ℝ := Complex.arg ((w * z⁻¹ : Circle) : ℂ)

/-- Defining identity for `signedGeodesicAngle`. -/
theorem signedGeodesicAngle_def (z w : Circle) :
    signedGeodesicAngle z w = Complex.arg ((w * z⁻¹ : Circle) : ℂ) := by rfl

@[simp, grind =] theorem signedGeodesicAngle_self (z : Circle) : signedGeodesicAngle z z = 0 := by
  rw [signedGeodesicAngle_def, mul_inv_cancel, coe_one, Complex.arg_one]

/-- `signedGeodesicAngle` is strictly greater than `-π`. -/
theorem neg_pi_lt_signedGeodesicAngle (z w : Circle) : -Real.pi < signedGeodesicAngle z w :=
  Complex.neg_pi_lt_arg _

/-- `signedGeodesicAngle` is at most `π`. -/
theorem signedGeodesicAngle_le_pi (z w : Circle) : signedGeodesicAngle z w ≤ Real.pi :=
  Complex.arg_le_pi _

/-- `signedGeodesicAngle` always lies in `Set.Ioc (-π) π`. -/
theorem signedGeodesicAngle_mem_Ioc (z w : Circle) :
    signedGeodesicAngle z w ∈ Ioc (-Real.pi) Real.pi :=
  ⟨neg_pi_lt_signedGeodesicAngle z w, signedGeodesicAngle_le_pi z w⟩

/-- The absolute value of `signedGeodesicAngle z w` equals `Circle.geodesicDist z w`. -/
theorem abs_signedGeodesicAngle_eq_geodesicDist (z w : Circle) :
    |signedGeodesicAngle z w| = geodesicDist z w := (geodesicDist_eq_abs_arg_div z w).symm

@[simp] theorem exp_signedGeodesicAngle (z w : Circle) : exp (signedGeodesicAngle z w) = w * z⁻¹ :=
  exp_arg (w * z⁻¹)

/-- Exponentiating `signedGeodesicAngle z w` rotates `z` to `w`. -/
@[grind =]
theorem exp_signedGeodesicAngle_mul (z w : Circle) : exp (signedGeodesicAngle z w) * z = w := by
  rw [exp_signedGeodesicAngle, inv_mul_cancel_right]

private lemma exp_pi_eq_neg_one : exp Real.pi = -1 := by
  apply Circle.ext; rw [coe_exp, Complex.exp_pi_mul_I, coe_neg, coe_one]

/-- `signedGeodesicAngle z w` equals `π` if and only if `w = -z`. -/
@[simp, grind =]
theorem signedGeodesicAngle_eq_pi_iff {z w : Circle} :
    signedGeodesicAngle z w = Real.pi ↔ w = -z := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hm := exp_signedGeodesicAngle_mul z w
    rw [h, exp_pi_eq_neg_one, neg_one_mul] at hm; exact hm.symm
  · rw [signedGeodesicAngle_def, h, neg_mul, mul_inv_cancel, coe_neg, coe_one, Complex.arg_neg_one]

/-- `signedGeodesicAngle z w` lies strictly inside `(-π, π)` if and only if `w ≠ -z`. -/
@[grind =]
theorem signedGeodesicAngle_mem_Ioo_iff {z w : Circle} :
    signedGeodesicAngle z w ∈ Ioo (-Real.pi) Real.pi ↔ w ≠ -z := by
  rw [mem_Ioo]
  exact ⟨fun h ↦ mt signedGeodesicAngle_eq_pi_iff.mpr h.2.ne, fun h ↦
    ⟨neg_pi_lt_signedGeodesicAngle z w,
      (signedGeodesicAngle_le_pi z w).lt_of_ne (mt signedGeodesicAngle_eq_pi_iff.mp h)⟩⟩

/-- Left-multiplying both arguments by `c : Circle` preserves `signedGeodesicAngle`. -/
@[simp, grind =]
theorem signedGeodesicAngle_mul_left (c z w : Circle) :
    signedGeodesicAngle (c * z) (c * w) = signedGeodesicAngle z w := by
  have hmul : (c * w) * (c * z)⁻¹ = w * z⁻¹ := by
    rw [mul_comm c w, mul_inv_rev, mul_comm z⁻¹ c⁻¹, mul_assoc, ← mul_assoc c c⁻¹,
      mul_inv_cancel, one_mul]
  rw [signedGeodesicAngle_def, signedGeodesicAngle_def, hmul]

/-- Right-multiplying both arguments by `c : Circle` preserves `signedGeodesicAngle`. -/
@[simp, grind =]
theorem signedGeodesicAngle_mul_right (z w c : Circle) :
    signedGeodesicAngle (z * c) (w * c) = signedGeodesicAngle z w := by
  rw [mul_comm z c, mul_comm w c, signedGeodesicAngle_mul_left]

/-- If `exp θ' = z`, `exp θ = w`, and `θ - θ' ∈ (-π, π)`, then
`signedGeodesicAngle z w = θ - θ'`. -/
theorem signedGeodesicAngle_eq_sub_of_exp_eq {θ θ' : ℝ} {z w : Circle}
    (hz : exp θ' = z) (hw : exp θ = w) (hθ : θ - θ' ∈ Ioo (-Real.pi) Real.pi) :
    signedGeodesicAngle z w = θ - θ' := by
  have hsub : exp θ * (exp θ')⁻¹ = exp (θ - θ') := by rw [exp_sub, div_eq_mul_inv]
  subst hz hw; rw [signedGeodesicAngle_def, hsub]; exact arg_exp hθ.1 hθ.2.le

/-- `signedGeodesicAngle` is jointly continuous at every non-antipodal pair `w ≠ -z`. -/
theorem continuousAt_signedGeodesicAngle {z w : Circle} (h : w ≠ -z) :
    ContinuousAt (fun p : Circle × Circle ↦ signedGeodesicAngle p.1 p.2) (z, w) := by
  have hslit : ((w * z⁻¹ : Circle) : ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff_arg.mpr ⟨mt signedGeodesicAngle_eq_pi_iff.mp h, coe_ne_zero _⟩
  exact ContinuousAt.comp (g := Complex.arg)
    (f := fun p : Circle × Circle ↦ ((p.2 * p.1⁻¹ : Circle) : ℂ))
    (Complex.continuousAt_arg hslit) (by fun_prop)

/-! ### 2. Open non-antipodal domain `𝒟` (`torusIndexDomain`) -/

/-- Open domain of `n`-torus configurations in `Fin n → Circle` where no coordinate is antipodal to
its cyclic predecessor (`∀ j, z j ≠ -z (ODE.cyclicPrev j)`). -/
def torusIndexDomain (n : ℕ) [NeZero n] : Set (Fin n → Circle) :=
  {z | ∀ j : Fin n, z j ≠ -z (ODE.cyclicPrev j)}

/-- Defining identity for `torusIndexDomain`. -/
theorem torusIndexDomain_def (n : ℕ) [NeZero n] :
    torusIndexDomain n = {z | ∀ j : Fin n, z j ≠ -z (ODE.cyclicPrev j)} := by rfl

@[simp, grind =] theorem mem_torusIndexDomain_iff {n : ℕ} [NeZero n] {z : Fin n → Circle} :
    z ∈ torusIndexDomain n ↔ ∀ j : Fin n, z j ≠ -z (ODE.cyclicPrev j) := by rfl

/-- Diagonal rotation by `c : Circle` preserves membership in `torusIndexDomain`. -/
theorem mem_torusIndexDomain_mul_const {n : ℕ} [NeZero n] (c : Circle)
    (z : Fin n → Circle) : (fun j ↦ c * z j) ∈ torusIndexDomain n ↔ z ∈ torusIndexDomain n := by
  simp [mem_torusIndexDomain_iff, ← mul_neg]

/-- For `n = 1`, `torusIndexDomain 1` is the entire circle `Set.univ`. -/
@[simp] theorem torusIndexDomain_one : torusIndexDomain 1 = univ := by
  ext z; simp only [mem_torusIndexDomain_iff, mem_univ, iff_true]; intro j
  rw [Subsingleton.elim (ODE.cyclicPrev j) j]; exact (neg_ne_self (z j)).symm

/-- `torusIndexDomain n` is an open subset of `Fin n → Circle`. -/
theorem isOpen_torusIndexDomain (n : ℕ) [NeZero n] : IsOpen (torusIndexDomain n) := by
  have heq : torusIndexDomain n = ⋂ j : Fin n, {z : Fin n → Circle | z j ≠ -z (ODE.cyclicPrev j)} :=
    by ext z; simp
  exact heq ▸ isOpen_iInter_of_finite fun j ↦
    isOpen_ne_fun (continuous_apply j) (continuous_apply (ODE.cyclicPrev j)).neg

private lemma dist_exp_mul_self_le (δ : ℝ) (hδ : |δ| ≤ Real.pi) (u : Circle) :
    dist (exp δ * u) u ≤ |δ| := by
  have hgd : geodesicDist (exp δ * u) u = |δ| := calc
    geodesicDist (exp δ * u) u = geodesicDist (exp δ * u) (1 * u) := by rw [one_mul]
    _ = geodesicDist (exp δ) 1 := geodesicDist_mul_right (exp δ) 1 u
    _ = |Complex.arg (exp δ : ℂ)| := geodesicDist_one_right (exp δ)
    _ = |δ| := by
      rcases eq_or_lt_of_le (neg_le_of_abs_le hδ) with hneg | hneg
      · rw [← hneg, exp_neg, exp_pi_eq_neg_one, inv_neg, inv_one, coe_neg, coe_one,
          Complex.arg_neg_one, abs_neg]
      · rw [arg_exp hneg (le_of_abs_le hδ)]
  exact (dist_le_geodesicDist _ _).trans_eq hgd

private lemma dense_nonAntipodalAt {n : ℕ} [NeZero n] (j : Fin n) :
    Dense {z : Fin n → Circle | z j ≠ -z (ODE.cyclicPrev j)} := by
  rw [Metric.dense_iff]; intro z ε hε
  by_cases hj : z j ≠ -z (ODE.cyclicPrev j)
  · exact ⟨z, Metric.mem_ball_self hε, hj⟩
  · push Not at hj
    have hjprev : ODE.cyclicPrev j ≠ j := fun heq ↦ neg_ne_self (z j) (heq ▸ hj).symm
    let δ : ℝ := min (ε / 2) (Real.pi / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos Real.pi_pos)
    have hδ_lt_ε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    have hδ_le_pi : δ ≤ Real.pi := (min_le_right _ _).trans (half_le_self Real.pi_pos.le)
    classical
    refine ⟨Function.update z j (exp δ * z j), ?_, ?_⟩
    · rw [Metric.mem_ball, dist_pi_lt_iff hε]; intro i
      by_cases hi : i = j
      · subst hi; rw [Function.update_self]
        exact (dist_exp_mul_self_le δ ((abs_of_pos hδ_pos).trans_le hδ_le_pi) (z i)).trans_lt
          ((abs_of_pos hδ_pos).trans_lt hδ_lt_ε)
      · simp [hi, hε]
    · change Function.update z j (exp δ * z j) j ≠
          -Function.update z j (exp δ * z j) (ODE.cyclicPrev j)
      rw [Function.update_self, Function.update_of_ne hjprev, hj]; intro hbad
      have h1 : Complex.arg (exp δ : ℂ) = Complex.arg (1 : ℂ) :=
        congrArg (fun u : Circle ↦ Complex.arg (u : ℂ))
          (mul_right_cancel (hbad.trans (one_mul _).symm))
      rw [arg_exp (by linarith [Real.pi_pos]) hδ_le_pi] at h1
      have harg1 : Complex.arg ((1 : Circle) : ℂ) = 0 := by rw [coe_one, Complex.arg_one]
      exact hδ_pos.ne' (h1.trans harg1)

/-- `torusIndexDomain n` is dense in `Fin n → Circle`. -/
theorem dense_torusIndexDomain (n : ℕ) [NeZero n] : Dense (torusIndexDomain n) := by
  suffices hfin : ∀ s : Finset (Fin n),
      Dense (⋂ j ∈ s, {z : Fin n → Circle | z j ≠ -z (ODE.cyclicPrev j)}) by
    have heq : torusIndexDomain n =
        ⋂ j ∈ (Finset.univ : Finset (Fin n)), {z : Fin n → Circle | z j ≠ -z (ODE.cyclicPrev j)} :=
      by ext z; simp
    exact heq ▸ hfin Finset.univ
  intro s; classical
  induction s using Finset.induction_on with
  | empty => simp [dense_univ]
  | @insert j s _ ih =>
    rw [Finset.set_biInter_insert]
    exact (dense_nonAntipodalAt j).inter_of_isOpen_left ih
      (isOpen_ne_fun (continuous_apply j) (continuous_apply (ODE.cyclicPrev j)).neg)

/-! ### 3. Discrete winding index `I(z)`, geodesic loops, and contour integrals -/

/-- Normalized real cyclic sum `(2π)⁻¹ * ∑ j, signedGeodesicAngle (z (ODE.cyclicPrev j)) (z j)` on
`Fin n → Circle`. -/
noncomputable def torusWindingReal (n : ℕ) [NeZero n] (z : Fin n → Circle) : ℝ :=
  (2 * Real.pi)⁻¹ * ∑ j : Fin n, signedGeodesicAngle (z (ODE.cyclicPrev j)) (z j)

/-- Defining identity for `torusWindingReal`. -/
theorem torusWindingReal_def (n : ℕ) [NeZero n] (z : Fin n → Circle) :
    torusWindingReal n z =
      (2 * Real.pi)⁻¹ * ∑ j : Fin n, signedGeodesicAngle (z (ODE.cyclicPrev j)) (z j) := by rfl

private lemma exp_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    exp (∑ i ∈ s, f i) = ∏ i ∈ s, exp (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih => rw [Finset.sum_insert his, exp_add, ih, Finset.prod_insert his]

/-- For every `z : Fin n → Circle` (including boundary configurations outside
`torusIndexDomain n`), `torusWindingReal n z` is a unique integer `q : ℤ`. -/
theorem existsUnique_int_torusWindingReal (n : ℕ) [NeZero n] (z : Fin n → Circle) :
    ∃! q : ℤ, torusWindingReal n z = (q : ℝ) := by
  have hexp_one : exp (∑ j : Fin n, signedGeodesicAngle (z (ODE.cyclicPrev j)) (z j)) = 1 := by
    rw [exp_sum]
    simp_rw [exp_signedGeodesicAngle, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
    have hreindex : (∏ j : Fin n, z (ODE.cyclicPrev j)) = ∏ j : Fin n, z j := by
      simp_rw [← ODE.cyclicNextEquiv_symm_apply]
      exact Equiv.prod_comp (ODE.cyclicNextEquiv n).symm z
    rw [hreindex, mul_inv_cancel]
  obtain ⟨q, hq⟩ := exp_eq_one.mp hexp_one
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hval : torusWindingReal n z = (q : ℝ) := by rw [torusWindingReal_def, hq]; field_simp [h2pi]
  exact ⟨q, hval, fun _ hq' ↦ Int.cast_injective (hq'.symm.trans hval)⟩

/-- Discrete integer winding number (index) `I(z)` of a torus configuration `z : Fin n → Circle`,
defined by rounding the integer-valued sum `torusWindingReal n z`. -/
noncomputable def torusIndex (n : ℕ) [NeZero n] (z : Fin n → Circle) : ℤ :=
  round (torusWindingReal n z)

/-- Defining identity for `torusIndex`. -/
theorem torusIndex_def (n : ℕ) [NeZero n] (z : Fin n → Circle) :
    torusIndex n z = round (torusWindingReal n z) := by rfl

/-- Coercing `torusIndex n z` to `ℝ` recovers `torusWindingReal n z` exactly. -/
@[simp] theorem cast_torusIndex (n : ℕ) [NeZero n] (z : Fin n → Circle) :
    (torusIndex n z : ℝ) = torusWindingReal n z := by
  obtain ⟨q, hq, -⟩ := existsUnique_int_torusWindingReal n z; rw [torusIndex_def, hq, round_intCast]

@[simp] theorem torusIndex_eq_iff {n : ℕ} [NeZero n] {z : Fin n → Circle} {q : ℤ} :
    torusIndex n z = q ↔ torusWindingReal n z = (q : ℝ) := by
  rw [← @Int.cast_inj ℝ, cast_torusIndex]

/-- The cyclic sum of signed geodesic angles around `z : Fin n → Circle` equals
`2 * π * (torusIndex n z : ℝ)`. -/
theorem sum_signedGeodesicAngle_eq_two_pi_mul_torusIndex (n : ℕ) [NeZero n] (z : Fin n → Circle) :
    ∑ j : Fin n, signedGeodesicAngle (z (ODE.cyclicPrev j)) (z j) =
      2 * Real.pi * (torusIndex n z : ℝ) := by
  rw [cast_torusIndex, torusWindingReal_def, ← mul_assoc,
    mul_inv_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0), one_mul]

@[simp] theorem torusWindingReal_mul_const (n : ℕ) [NeZero n] (c : Circle) (z : Fin n → Circle) :
    torusWindingReal n (fun j ↦ c * z j) = torusWindingReal n z := by simp [torusWindingReal_def]

/-- Diagonal rotation by `c : Circle` preserves `torusIndex`. -/
@[simp] theorem torusIndex_mul_const (n : ℕ) [NeZero n] (c : Circle) (z : Fin n → Circle) :
    torusIndex n (fun j ↦ c * z j) = torusIndex n z := by simp [torusIndex_def]

@[simp] theorem torusIndex_const (n : ℕ) [NeZero n] (c : Circle) :
    torusIndex n (fun _ ↦ c) = 0 := by simp [torusIndex_def, torusWindingReal_def]

/-- Shortest-arc geodesic path in `Circle` from `z` to `w`, parametrized by
`t ↦ exp (t * signedGeodesicAngle z w) * z`. -/
noncomputable def geodesicPath (z w : Circle) : Path z w where
  toFun t := exp ((t : ℝ) * signedGeodesicAngle z w) * z
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

@[simp] theorem geodesicPath_apply (z w : Circle) (t : I) :
    geodesicPath z w t = exp ((t : ℝ) * signedGeodesicAngle z w) * z := by rfl

/-- The angle swept (`Circle.angleChange`) by `geodesicPath z w` equals
`signedGeodesicAngle z w`. -/
@[simp] theorem angleChange_geodesicPath (z w : Circle) :
    angleChange (geodesicPath z w) = signedGeodesicAngle z w := by
  have hlift : ∀ t : I,
      exp ((t : ℝ) * signedGeodesicAngle z w + Complex.arg (z : ℂ)) = geodesicPath z w t :=
    fun t ↦ by rw [exp_add, exp_arg, geodesicPath_apply]
  rw [angleChange_eq_sub (geodesicPath z w)
    (θ := fun t : I ↦ (t : ℝ) * signedGeodesicAngle z w + Complex.arg (z : ℂ)) (by fun_prop) hlift]
  simp

/-- Uniqueness of the shortest geodesic angle for non-antipodal endpoints `w ≠ -z`: if `|θ| ≤ π`
and `exp θ * z = w`, then `θ = signedGeodesicAngle z w`. -/
theorem geodesicPath_unique_of_ne_neg {z w : Circle} (h : w ≠ -z) {θ : ℝ}
    (hθ : |θ| ≤ Real.pi) (hexp : exp θ * z = w) : θ = signedGeodesicAngle z w := by
  have hlt : |θ| < Real.pi := hθ.lt_of_ne fun habs ↦ h <| by
    have hexp_neg : exp θ = -1 := by
      rcases eq_or_eq_neg_of_abs_eq habs with rfl | rfl
      · exact exp_pi_eq_neg_one
      · rw [exp_neg, exp_pi_eq_neg_one, inv_neg, inv_one]
    rw [hexp_neg, neg_one_mul] at hexp; exact hexp.symm
  have hw : exp (θ + Complex.arg (z : ℂ)) = w := by rw [exp_add, exp_arg, hexp]
  linarith [signedGeodesicAngle_eq_sub_of_exp_eq (exp_arg z) hw
    (by rw [add_sub_cancel_right]; exact abs_lt.mp hlt)]

/-- Normalized complex contour integral `(2πi)⁻¹ ∫_0^1 (γ'(t) / γ(t)) dt` along the geodesic curve
`s ↦ exp (s * signedGeodesicAngle z w) * z` equals `(2π)⁻¹ * signedGeodesicAngle z w`. -/
theorem contourIntegral_geodesicPath (z w : Circle) :
    (2 * Real.pi * Complex.I)⁻¹ *
      (∫ t in (0 : ℝ)..1,
        deriv (fun s : ℝ ↦ ((exp (s * signedGeodesicAngle z w) * z : Circle) : ℂ)) t /
          ((exp (t * signedGeodesicAngle z w) * z : Circle) : ℂ)) =
      (((2 * Real.pi)⁻¹ * signedGeodesicAngle z w : ℝ) : ℂ) := by
  let θ : ℝ := signedGeodesicAngle z w
  let f : ℝ → ℂ := fun s : ℝ ↦ ((exp (s * θ) * z : Circle) : ℂ)
  have hlogderiv : ∀ t : ℝ, deriv f t / f t = (θ : ℂ) * Complex.I := fun t ↦ by
    have hreal : HasDerivAt (fun s : ℝ ↦ ((s * θ : ℝ) : ℂ)) (θ : ℂ) t := by
      simpa using ((hasDerivAt_id t).mul_const θ).ofReal_comp
    have hf_deriv : HasDerivAt f
        ((Complex.exp (((t * θ : ℝ) : ℂ) * Complex.I) * ((θ : ℂ) * Complex.I)) * (z : ℂ)) t :=
      (hreal.mul_const Complex.I).cexp.mul_const (z : ℂ)
    have hft : f t = Complex.exp (((t * θ : ℝ) : ℂ) * Complex.I) * (z : ℂ) := rfl
    have hnum : (Complex.exp (((t * θ : ℝ) : ℂ) * Complex.I) * ((θ : ℂ) * Complex.I)) * (z : ℂ) =
        ((θ : ℂ) * Complex.I) * f t := by rw [hft]; ring
    rw [hf_deriv.deriv, hnum, mul_div_cancel_right₀ _ (coe_ne_zero (exp (t * θ) * z))]
  rw [intervalIntegral.integral_congr fun t _ ↦ hlogderiv t, intervalIntegral.integral_const,
    sub_zero, one_smul]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  dsimp only [θ]; push_cast; field_simp [hpi, Complex.I_ne_zero]

private noncomputable def cycleVertex {n : ℕ} [NeZero n] (z : Fin n → Circle) (k : ℕ) : Circle :=
  z ⟨k % n, Nat.mod_lt k (NeZero.pos n)⟩

private noncomputable def torusPartialLoop {n : ℕ} [NeZero n] (z : Fin n → Circle) :
    ∀ k : ℕ, Path (cycleVertex z 0) (cycleVertex z k)
  | 0 => Path.refl (cycleVertex z 0)
  | k + 1 => (torusPartialLoop z k).trans (geodesicPath (cycleVertex z k) (cycleVertex z (k + 1)))

private lemma angleChange_torusPartialLoop {n : ℕ} [NeZero n] (z : Fin n → Circle) (k : ℕ) :
    angleChange (torusPartialLoop z k) =
      ∑ i ∈ Finset.range k, signedGeodesicAngle (cycleVertex z i) (cycleVertex z (i + 1)) := by
  induction k with
  | zero => simp [torusPartialLoop]
  | succ k ih =>
    rw [torusPartialLoop, angleChange_trans, ih, angleChange_geodesicPath, Finset.sum_range_succ]

/-- Closed piecewise-geodesic loop in `Circle` based at `z ⟨0, NeZero.pos n⟩` obtained by
concatenating the `n` geodesic segments from `z_0` through `z_1, …, z_{n-1}` back to `z_0`. -/
noncomputable def torusGeodesicLoop {n : ℕ} [NeZero n] (z : Fin n → Circle) :
    Path (z ⟨0, NeZero.pos n⟩) (z ⟨0, NeZero.pos n⟩) :=
  (torusPartialLoop z n).cast (by simp [cycleVertex]) (by simp [cycleVertex])

/-- The topological loop degree `Circle.degree` of `torusGeodesicLoop z` equals the discrete
winding index `torusIndex n z`. -/
theorem degree_torusGeodesicLoop {n : ℕ} [NeZero n] (z : Fin n → Circle) :
    degree (torusGeodesicLoop z) = torusIndex n z := by
  have hcongr : angleChange (torusGeodesicLoop z) = angleChange (torusPartialLoop z n) :=
    angleChange_congr _ _ fun _ ↦ rfl
  have hsum : ∑ i ∈ Finset.range n,
      signedGeodesicAngle (cycleVertex z i) (cycleVertex z (i + 1)) =
      ∑ j : Fin n, signedGeodesicAngle (z (ODE.cyclicPrev j)) (z j) := by
    rw [← Fin.sum_univ_eq_sum_range]
    have hstep : ∀ i : Fin n,
        signedGeodesicAngle (cycleVertex z i.val) (cycleVertex z (i.val + 1)) =
          signedGeodesicAngle (z i) (z (ODE.cyclicNext i)) := fun i ↦ by
      simp [cycleVertex, Nat.mod_eq_of_lt i.isLt, ODE.cyclicNext_def]
    simp_rw [hstep]
    rw [← ODE.sum_cyclicPrev (fun j : Fin n ↦ signedGeodesicAngle (z j) (z (ODE.cyclicNext j)))]
    simp_rw [ODE.cyclicNext_cyclicPrev]
  have hang : angleChange (torusGeodesicLoop z) = (torusIndex n z : ℝ) * (2 * Real.pi) := by
    rw [hcongr, angleChange_torusPartialLoop, hsum,
      sum_signedGeodesicAngle_eq_two_pi_mul_torusIndex, mul_comm]
  have hdeg := (angleChange_eq_degree_mul (torusGeodesicLoop z)).symm.trans hang
  exact_mod_cast mul_right_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) hdeg

/-- Summing the normalized complex contour integrals `(2πi)⁻¹ ∫_0^1 (γ_j'(t) / γ_j(t)) dt` over
all `n` cyclic geodesic segments recovers `(torusIndex n z : ℂ)`. -/
theorem sum_contourIntegral_eq_torusIndex (n : ℕ) [NeZero n] (z : Fin n → Circle) :
    (2 * Real.pi * Complex.I)⁻¹ *
      (∑ j : Fin n, ∫ t in (0 : ℝ)..1,
        deriv (fun s : ℝ ↦
            ((exp (s * signedGeodesicAngle (z (ODE.cyclicPrev j)) (z j)) *
              z (ODE.cyclicPrev j) : Circle) : ℂ)) t /
          ((exp (t * signedGeodesicAngle (z (ODE.cyclicPrev j)) (z j)) *
            z (ODE.cyclicPrev j) : Circle) : ℂ)) =
      (torusIndex n z : ℂ) := by
  rw [Finset.mul_sum]; simp_rw [contourIntegral_geodesicPath]
  rw [← Complex.ofReal_sum, ← Finset.mul_sum, ← torusWindingReal_def, ← cast_torusIndex,
    Complex.ofReal_intCast]

/-- `torusWindingReal n` is continuous at every point of `torusIndexDomain n`. -/
theorem continuousAt_torusWindingReal {n : ℕ} [NeZero n] {z : Fin n → Circle}
    (hz : z ∈ torusIndexDomain n) : ContinuousAt (torusWindingReal n) z := by
  unfold torusWindingReal
  have hsum : ∀ s : Finset (Fin n),
      ContinuousAt (fun w : Fin n → Circle ↦
        ∑ j ∈ s, signedGeodesicAngle (w (ODE.cyclicPrev j)) (w j)) z := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simpa using continuousAt_const
    | @insert j s hjs ih =>
      simp_rw [Finset.sum_insert hjs]
      exact (ContinuousAt.comp (g := fun p : Circle × Circle ↦ signedGeodesicAngle p.1 p.2)
        (f := fun w : Fin n → Circle ↦ (w (ODE.cyclicPrev j), w j))
        (continuousAt_signedGeodesicAngle (hz j))
        ((continuous_apply (ODE.cyclicPrev j)).prodMk (continuous_apply j)).continuousAt).add ih
  exact continuousAt_const.mul (hsum Finset.univ)

/-- `torusWindingReal n` is continuous on `torusIndexDomain n`. -/
theorem continuousOn_torusWindingReal (n : ℕ) [NeZero n] :
    ContinuousOn (torusWindingReal n) (torusIndexDomain n) :=
  fun _ hz ↦ (continuousAt_torusWindingReal hz).continuousWithinAt

/-- `torusIndex n` is locally constant on `torusIndexDomain n`. -/
theorem isLocallyConstant_torusIndex (n : ℕ) [NeZero n] :
    IsLocallyConstant (fun z : torusIndexDomain n ↦ torusIndex n z.1) := by
  rw [IsLocallyConstant.iff_isOpen_fiber]; intro q
  have hcont : Continuous (fun z : torusIndexDomain n ↦ torusWindingReal n z.1) :=
    continuousOn_iff_continuous_domRestrict.mp (continuousOn_torusWindingReal n)
  have hpre : (fun z : torusIndexDomain n ↦ torusIndex n z.1) ⁻¹' {q} =
      (fun z : torusIndexDomain n ↦ torusWindingReal n z.1) ⁻¹' Ioo ((q : ℝ) - 1) ((q : ℝ) + 1) :=
    by
    ext z; simp only [mem_preimage, mem_singleton_iff, mem_Ioo, ← cast_torusIndex]
    refine ⟨fun h ↦ by subst h; constructor <;> linarith, fun ⟨h1, h2⟩ ↦ ?_⟩
    have hlt1 : q - 1 < torusIndex n z.1 := by exact_mod_cast h1
    have hlt2 : torusIndex n z.1 < q + 1 := by exact_mod_cast h2
    omega
  exact hpre ▸ isOpen_Ioo.preimage hcont

/-! ### 4. Winding sectors `K_q`, connected components, frontiers, and twisted configurations -/

/-- Winding-number sector `K_q = {z ∈ 𝒟 | I(z) = q}` of non-antipodal `n`-torus configurations
with discrete winding index `q`. -/
def torusSector (n : ℕ) [NeZero n] (q : ℤ) : Set (Fin n → Circle) :=
  {z ∈ torusIndexDomain n | torusIndex n z = q}

/-- Defining identity for `torusSector`. -/
theorem torusSector_def (n : ℕ) [NeZero n] (q : ℤ) :
    torusSector n q = {z ∈ torusIndexDomain n | torusIndex n z = q} := by rfl

@[simp, grind =] theorem mem_torusSector_iff {n : ℕ} [NeZero n] {q : ℤ} {z : Fin n → Circle} :
    z ∈ torusSector n q ↔ z ∈ torusIndexDomain n ∧ torusIndex n z = q := by rfl

/-- Every winding sector `torusSector n q` lies inside `torusIndexDomain n`. -/
theorem torusSector_subset_torusIndexDomain {n : ℕ} [NeZero n] {q : ℤ} :
    torusSector n q ⊆ torusIndexDomain n := fun _ hz ↦ hz.1

/-- Diagonal rotation by `c : Circle` preserves each sector `torusSector n q`. -/
theorem mem_torusSector_mul_const {n : ℕ} [NeZero n] {q : ℤ} (c : Circle)
    (z : Fin n → Circle) : (fun j ↦ c * z j) ∈ torusSector n q ↔ z ∈ torusSector n q := by
  rw [mem_torusSector_iff, mem_torusSector_iff, mem_torusIndexDomain_mul_const,
    torusIndex_mul_const]

/-- Every winding sector `torusSector n q` is an open subset of `Fin n → Circle`. -/
theorem isOpen_torusSector (n : ℕ) [NeZero n] (q : ℤ) : IsOpen (torusSector n q) := by
  have heq : torusSector n q =
      Subtype.val '' ((fun z : torusIndexDomain n ↦ torusIndex n z.1) ⁻¹' {q}) := by
    ext z; simp only [mem_torusSector_iff, mem_image, mem_preimage, mem_singleton_iff,
      Subtype.exists]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨z, h1, h2, rfl⟩, fun ⟨_, h1, h2, rfl⟩ ↦ ⟨h1, h2⟩⟩
  exact heq ▸ (isOpen_torusIndexDomain n).isOpenMap_subtype_val _
    ((isLocallyConstant_torusIndex n) {q})

/-- Distinct winding indices yield disjoint sectors `torusSector n q`. -/
theorem pairwise_disjoint_torusSector (n : ℕ) [NeZero n] : Pairwise (Disjoint on torusSector n) :=
  fun q₁ q₂ hne ↦ by
    change Disjoint (torusSector n q₁) (torusSector n q₂)
    exact Set.disjoint_left.mpr fun _ hz₁ hz₂ ↦ hne (hz₁.2.symm.trans hz₂.2)

/-- The union of `torusSector n q` over all `q : ℤ` is `torusIndexDomain n`. -/
theorem iUnion_torusSector_eq_torusIndexDomain (n : ℕ) [NeZero n] :
    (⋃ q : ℤ, torusSector n q) = torusIndexDomain n := by
  ext z; simp only [mem_iUnion, mem_torusSector_iff]
  exact ⟨fun ⟨_, hz, _⟩ ↦ hz, fun hz ↦ ⟨torusIndex n z, hz, rfl⟩⟩

/-- Convex parameter slice `{δ : Fin n → ℝ | (∀ j, δ j ∈ (-π, π)) ∧ ∑ j, δ j = 2πq}` of
admissible geodesic step-angle tuples in sector `q`. -/
def torusStepSimplex (n : ℕ) (q : ℤ) : Set (Fin n → ℝ) :=
  {δ : Fin n → ℝ | (∀ j : Fin n, δ j ∈ Ioo (-Real.pi) Real.pi) ∧
    ∑ j : Fin n, δ j = 2 * Real.pi * (q : ℝ)}

@[simp, grind =] theorem mem_torusStepSimplex_iff {n : ℕ} {q : ℤ} {δ : Fin n → ℝ} :
    δ ∈ torusStepSimplex n q ↔
      (∀ j : Fin n, δ j ∈ Ioo (-Real.pi) Real.pi) ∧
        ∑ j : Fin n, δ j = 2 * Real.pi * (q : ℝ) := by rfl

/-- `torusStepSimplex n q` is a convex subset of `Fin n → ℝ`. -/
theorem convex_torusStepSimplex (n : ℕ) (q : ℤ) : Convex ℝ (torusStepSimplex n q) := by
  intro δ₁ hδ₁ δ₂ hδ₂ a b ha hb hab; refine ⟨fun j ↦ ?_, ?_⟩
  · simpa [Pi.add_apply, Pi.smul_apply] using
      convex_Ioo (-Real.pi) Real.pi (hδ₁.1 j) (hδ₂.1 j) ha hb hab
  · simp_rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hδ₁.2, hδ₂.2]
    linear_combination (2 * Real.pi * (q : ℝ)) * hab

private def partialStepSum {n : ℕ} (δ : Fin n → ℝ) (k : Fin n) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ j.val ∧ j.val ≤ k.val), δ j

private lemma partialStepSum_zero {n : ℕ} [NeZero n] (δ : Fin n → ℝ) : partialStepSum δ 0 = 0 := by
  have hempty : Finset.univ.filter
      (fun j : Fin n ↦ 1 ≤ j.val ∧ j.val ≤ (0 : Fin n).val) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro j hj
    rw [Finset.mem_filter, Fin.val_zero] at hj; omega
  rw [partialStepSum, hempty, Finset.sum_empty]

/-- Reconstructs a torus configuration in `Fin n → Circle` from its basepoint `z₀` at coordinate
`0` and its tuple of geodesic step angles `δ : Fin n → ℝ`. -/
noncomputable def torusReconstruct {n : ℕ} (z₀ : Circle) (δ : Fin n → ℝ) (k : Fin n) : Circle :=
  exp (partialStepSum δ k) * z₀

@[simp] theorem torusReconstruct_zero {n : ℕ} [NeZero n] (z₀ : Circle) (δ : Fin n → ℝ) :
    torusReconstruct z₀ δ 0 = z₀ := by rw [torusReconstruct, partialStepSum_zero, exp_zero, one_mul]

private lemma partialStepSum_sub_prev_of_pos {n : ℕ} [NeZero n] (δ : Fin n → ℝ) {k : Fin n}
    (hk : 1 ≤ k.val) : partialStepSum δ k - partialStepSum δ (ODE.cyclicPrev k) = δ k := by
  have hprev_val : (ODE.cyclicPrev k).val = k.val - 1 := by
    rw [ODE.cyclicPrev_val, show k.val + n - 1 = (k.val - 1) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  have hset : Finset.univ.filter (fun j : Fin n ↦ 1 ≤ j.val ∧ j.val ≤ k.val) =
      insert k (Finset.univ.filter (fun j : Fin n ↦ 1 ≤ j.val ∧ j.val ≤ (ODE.cyclicPrev k).val)) :=
    by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
      hprev_val]; omega
  have hnotMem : k ∉ Finset.univ.filter
      (fun j : Fin n ↦ 1 ≤ j.val ∧ j.val ≤ (ODE.cyclicPrev k).val) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hprev_val]; omega
  rw [partialStepSum, partialStepSum, hset, Finset.sum_insert hnotMem, add_sub_cancel_right]

private lemma partialStepSum_prev_zero {n : ℕ} [NeZero n] (δ : Fin n → ℝ) :
    partialStepSum δ (ODE.cyclicPrev 0) = (∑ j : Fin n, δ j) - δ 0 := by
  have hprev_val : (ODE.cyclicPrev (0 : Fin n)).val = n - 1 := by
    rw [ODE.cyclicPrev_val, Fin.val_zero, zero_add,
      Nat.mod_eq_of_lt (Nat.sub_lt (NeZero.pos n) Nat.one_pos)]
  have hset : Finset.univ.filter
      (fun j : Fin n ↦ 1 ≤ j.val ∧ j.val ≤ (ODE.cyclicPrev (0 : Fin n)).val) =
      Finset.univ.erase 0 := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
      Fin.ext_iff, Fin.val_zero, and_true, hprev_val]
    have hj := j.isLt; omega
  rw [partialStepSum, hset, Finset.sum_erase_eq_sub (Finset.mem_univ _)]

private lemma torusReconstruct_div_prev {n : ℕ} [NeZero n] {q : ℤ} (z₀ : Circle)
    {δ : Fin n → ℝ} (hsum : ∑ j : Fin n, δ j = 2 * Real.pi * (q : ℝ)) (k : Fin n) :
    torusReconstruct z₀ δ k * (torusReconstruct z₀ δ (ODE.cyclicPrev k))⁻¹ = exp (δ k) := by
  have hquot : torusReconstruct z₀ δ k * (torusReconstruct z₀ δ (ODE.cyclicPrev k))⁻¹ =
      exp (partialStepSum δ k - partialStepSum δ (ODE.cyclicPrev k)) := by
    rw [torusReconstruct, torusReconstruct, exp_sub, div_eq_mul_inv, mul_inv_rev, mul_assoc,
      ← mul_assoc z₀ z₀⁻¹, mul_inv_cancel, one_mul]
  rw [hquot]
  by_cases hk : k = 0
  · subst hk; rw [partialStepSum_zero, partialStepSum_prev_zero, hsum,
      show (0 : ℝ) - (2 * Real.pi * (q : ℝ) - δ 0) = δ 0 - 2 * Real.pi * (q : ℝ) by ring,
      exp_sub, exp_two_pi_mul_int, div_one]
  · exact partialStepSum_sub_prev_of_pos δ (Nat.one_le_iff_ne_zero.mpr fun hv ↦
      hk (Fin.ext (hv.trans (Fin.val_zero n).symm))) ▸ rfl

private lemma signedGeodesicAngle_torusReconstruct {n : ℕ} [NeZero n] {q : ℤ} (z₀ : Circle)
    {δ : Fin n → ℝ} (hδ : δ ∈ torusStepSimplex n q) (k : Fin n) :
    signedGeodesicAngle (torusReconstruct z₀ δ (ODE.cyclicPrev k)) (torusReconstruct z₀ δ k) =
      δ k := by
  rw [signedGeodesicAngle_def, torusReconstruct_div_prev z₀ hδ.2 k]
  exact arg_exp (hδ.1 k).1 (hδ.1 k).2.le

/-- For every `z₀ : Circle` and `δ ∈ torusStepSimplex n q`, `torusReconstruct z₀ δ` belongs to
`torusSector n q`. -/
theorem torusReconstruct_mem_torusSector {n : ℕ} [NeZero n] {q : ℤ} (z₀ : Circle)
    {δ : Fin n → ℝ} (hδ : δ ∈ torusStepSimplex n q) :
    torusReconstruct z₀ δ ∈ torusSector n q := by
  refine ⟨fun j ↦ ?_, ?_⟩
  · rw [← signedGeodesicAngle_mem_Ioo_iff, signedGeodesicAngle_torusReconstruct z₀ hδ j]
    exact hδ.1 j
  · rw [torusIndex_eq_iff, torusWindingReal_def]
    simp_rw [signedGeodesicAngle_torusReconstruct z₀ hδ]
    rw [hδ.2, inv_mul_cancel_left₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0)]

private lemma torusReconstruct_signedGeodesicAngle {n : ℕ} [NeZero n] (z : Fin n → Circle) :
    torusReconstruct (z 0) (fun j ↦ signedGeodesicAngle (z (ODE.cyclicPrev j)) (z j)) = z := by
  set δ : Fin n → ℝ := fun j ↦ signedGeodesicAngle (z (ODE.cyclicPrev j)) (z j)
  suffices h : ∀ m : ℕ, ∀ hm : m < n, torusReconstruct (z 0) δ ⟨m, hm⟩ = z ⟨m, hm⟩
      from funext fun k ↦ h k.val k.isLt
  intro m; induction m with
  | zero =>
    intro hm; rw [show (⟨0, hm⟩ : Fin n) = 0 from Fin.ext (Fin.val_zero n).symm,
      torusReconstruct_zero]
  | succ m ih =>
    intro hm
    have hprev_eq : ODE.cyclicPrev (⟨m + 1, hm⟩ : Fin n) = ⟨m, by omega⟩ := by
      ext; rw [ODE.cyclicPrev_val, show m + 1 + n - 1 = m + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    have hsub := partialStepSum_sub_prev_of_pos δ (k := ⟨m + 1, hm⟩) (Nat.le_add_left 1 m)
    have hstep : partialStepSum δ ⟨m + 1, hm⟩ =
        δ ⟨m + 1, hm⟩ + partialStepSum δ (ODE.cyclicPrev ⟨m + 1, hm⟩) := by linarith
    rw [torusReconstruct, hstep, exp_add, mul_assoc, ← torusReconstruct, hprev_eq,
      ih (by omega), ← hprev_eq, exp_signedGeodesicAngle_mul]

/-- Homeomorphism between `Circle × torusStepSimplex n q` and `torusSector n q` pairing the
basepoint `z 0` with the tuple of geodesic step angles. -/
noncomputable def torusSectorHomeomorph (n : ℕ) [NeZero n] (q : ℤ) :
    (Circle × torusStepSimplex n q) ≃ₜ torusSector n q where
  toFun p := ⟨torusReconstruct p.1 p.2.1, torusReconstruct_mem_torusSector p.1 p.2.2⟩
  invFun z := (z.1 0, ⟨fun j ↦ signedGeodesicAngle (z.1 (ODE.cyclicPrev j)) (z.1 j),
    ⟨fun j ↦ signedGeodesicAngle_mem_Ioo_iff.mpr (z.2.1 j), by
      rw [sum_signedGeodesicAngle_eq_two_pi_mul_torusIndex, z.2.2]⟩⟩)
  left_inv p := Prod.ext (torusReconstruct_zero p.1 p.2.1)
    (Subtype.ext (funext fun j ↦ signedGeodesicAngle_torusReconstruct p.1 p.2.2 j))
  right_inv z := Subtype.ext (torusReconstruct_signedGeodesicAngle z.1)
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun k ↦ ?_) _
    have hsum_cont : Continuous (fun p : Circle × torusStepSimplex n q ↦ partialStepSum p.2.1 k) :=
      by unfold partialStepSum; fun_prop
    exact (exp.continuous.comp hsum_cont).mul continuous_fst
  continuous_invFun := by
    refine Continuous.prodMk ((continuous_apply 0).comp continuous_subtype_val)
      (Continuous.subtype_mk (continuous_pi fun j ↦ ?_) _)
    rw [continuous_iff_continuousAt]; intro z
    exact ContinuousAt.comp (g := fun p : Circle × Circle ↦ signedGeodesicAngle p.1 p.2)
      (f := fun x : torusSector n q ↦ (x.1 (ODE.cyclicPrev j), x.1 j))
      (continuousAt_signedGeodesicAngle (z.2.1 j))
      (((continuous_apply (ODE.cyclicPrev j)).comp continuous_subtype_val).prodMk
        ((continuous_apply j).comp continuous_subtype_val)).continuousAt

@[simp] theorem torusSectorHomeomorph_apply {n : ℕ} [NeZero n] {q : ℤ}
    (p : Circle × torusStepSimplex n q) :
    (torusSectorHomeomorph n q p : Fin n → Circle) = torusReconstruct p.1 p.2.1 := by rfl

@[simp] theorem torusSectorHomeomorph_symm_fst {n : ℕ} [NeZero n] {q : ℤ} (z : torusSector n q) :
    ((torusSectorHomeomorph n q).symm z).1 = z.1 0 := by rfl

@[simp] theorem torusSectorHomeomorph_symm_snd_apply {n : ℕ} [NeZero n] {q : ℤ}
    (z : torusSector n q) (j : Fin n) :
    (((torusSectorHomeomorph n q).symm z).2 : Fin n → ℝ) j =
      signedGeodesicAngle (z.1 (ODE.cyclicPrev j)) (z.1 j) := by rfl

/-- Every winding sector `torusSector n q` is preconnected. -/
theorem isPreconnected_torusSector (n : ℕ) [NeZero n] (q : ℤ) :
    IsPreconnected (torusSector n q) := by
  have : PreconnectedSpace (torusStepSimplex n q) :=
    Subtype.preconnectedSpace (convex_torusStepSimplex n q).isPreconnected
  have hrange : range (Subtype.val ∘ torusSectorHomeomorph n q) = torusSector n q := by
    rw [(torusSectorHomeomorph n q).surjective.range_comp, Subtype.range_coe]
  exact hrange ▸ isPreconnected_range
    (continuous_subtype_val.comp (torusSectorHomeomorph n q).continuous)

/-- Every nonempty winding sector `torusSector n q` is connected. -/
theorem isConnected_torusSector {n : ℕ} [NeZero n] {q : ℤ} (hne : (torusSector n q).Nonempty) :
    IsConnected (torusSector n q) := ⟨hne, isPreconnected_torusSector n q⟩

/-- For every `z ∈ torusSector n q`, the connected component of `z` in
`torusIndexDomain n` is precisely `torusSector n q`. -/
theorem connectedComponentIn_torusIndexDomain_eq_torusSector {n : ℕ} [NeZero n] {q : ℤ}
    {z : Fin n → Circle} (hz : z ∈ torusSector n q) :
    connectedComponentIn (torusIndexDomain n) z = torusSector n q := by
  refine Subset.antisymm ?_ ((isPreconnected_torusSector n q).subset_connectedComponentIn hz
    torusSector_subset_torusIndexDomain)
  let others : Set (Fin n → Circle) := ⋃ (q' : ℤ) (_ : q' ≠ q), torusSector n q'
  have hopen_others : IsOpen others :=
    isOpen_iUnion fun q' ↦ isOpen_iUnion fun _ ↦ isOpen_torusSector n q'
  have hdisj : Disjoint (torusSector n q) others := Set.disjoint_left.mpr fun x hx hxo ↦ by
    simp only [others, mem_iUnion] at hxo; obtain ⟨q', hq', hxq'⟩ := hxo
    exact hq' (hxq'.2.symm.trans hx.2)
  have hsub : connectedComponentIn (torusIndexDomain n) z ⊆ torusSector n q ∪ others := by
    intro x hx; have hxd : x ∈ torusIndexDomain n := connectedComponentIn_subset _ _ hx
    by_cases hxq : torusIndex n x = q
    · exact Or.inl ⟨hxd, hxq⟩
    · exact Or.inr (mem_iUnion.mpr ⟨torusIndex n x, mem_iUnion.mpr ⟨hxq, hxd, rfl⟩⟩)
  exact isPreconnected_connectedComponentIn.subset_left_of_subset_union
    (isOpen_torusSector n q) hopen_others hdisj hsub ⟨z, mem_connectedComponentIn hz.1, hz⟩

/-- The frontier `∂K_q` of `torusSector n q` consists of the points in
`closure (torusSector n q)` outside `torusIndexDomain n`. -/
theorem frontier_torusSector_eq (n : ℕ) [NeZero n] (q : ℤ) :
    frontier (torusSector n q) = closure (torusSector n q) \ torusIndexDomain n := by
  rw [(isOpen_torusSector n q).frontier_eq]; ext z; simp only [Set.mem_sdiff]
  refine ⟨fun ⟨hz_cl, hz_not⟩ ↦ ⟨hz_cl, fun hz_dom ↦ hz_not ?_⟩,
    fun ⟨hz_cl, hz_not_dom⟩ ↦ ⟨hz_cl, fun hz_sec ↦ hz_not_dom hz_sec.1⟩⟩
  obtain ⟨w, hw_q', hw_q⟩ := mem_closure_iff.mp hz_cl _
    (isOpen_torusSector n (torusIndex n z)) ⟨hz_dom, rfl⟩
  exact ⟨hz_dom, hw_q'.2.symm.trans hw_q.2⟩

/-- The closure of `torusSector n q` is `torusSector n q ∪ frontier (torusSector n q)`. -/
theorem closure_torusSector_eq_union_frontier (n : ℕ) [NeZero n] (q : ℤ) :
    closure (torusSector n q) = torusSector n q ∪ frontier (torusSector n q) :=
  closure_eq_self_union_frontier (torusSector n q)

/-- `closure (torusSector n q)` is compact. -/
theorem isCompact_closure_torusSector (n : ℕ) [NeZero n] (q : ℤ) :
    IsCompact (closure (torusSector n q)) := isClosed_closure.isCompact

/-- `frontier (torusSector n q)` is compact. -/
theorem isCompact_frontier_torusSector (n : ℕ) [NeZero n] (q : ℤ) :
    IsCompact (frontier (torusSector n q)) := isClosed_frontier.isCompact

private lemma abs_torusIndex_le (n : ℕ) [NeZero n] (z : Fin n → Circle) :
    |torusIndex n z| ≤ (n : ℤ) := by
  have hsum_le : |∑ j : Fin n, signedGeodesicAngle (z (ODE.cyclicPrev j)) (z j)| ≤
      (n : ℝ) * Real.pi :=
    (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun _ _ ↦
        (abs_signedGeodesicAngle_eq_geodesicDist _ _).trans_le (geodesicDist_le_pi _ _)).trans_eq
        (by simp)
  have hhalf : |(torusIndex n z : ℝ)| ≤ (n : ℝ) / 2 := by
    rw [cast_torusIndex, torusWindingReal_def, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹)]
    exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq
      (by field_simp [Real.pi_pos.ne'])
  exact_mod_cast (show |(torusIndex n z : ℝ)| ≤ (n : ℝ) by linarith)

/-- Global torus decomposition: `Fin n → Circle` is the union of all open winding sectors
`torusSector n q` together with their frontiers `frontier (torusSector n q)`. -/
theorem iUnion_torusSector_union_iUnion_frontier_eq_univ (n : ℕ) [NeZero n] :
    (⋃ q : ℤ, torusSector n q) ∪ (⋃ q : ℤ, frontier (torusSector n q)) = univ := by
  have hfin_dom : torusIndexDomain n =
      ⋃ q ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), torusSector n q := by
    ext z; simp only [Finset.mem_Icc, mem_iUnion, mem_torusSector_iff]
    exact ⟨fun hz ↦ ⟨torusIndex n z, abs_le.mp (abs_torusIndex_le n z), hz, rfl⟩,
      fun ⟨_, _, hz, _⟩ ↦ hz⟩
  have huniv : univ = ⋃ q ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), closure (torusSector n q) := by
    rw [← (dense_torusIndexDomain n).closure_eq, hfin_dom, Finset.closure_biUnion]
  refine Subset.antisymm (subset_univ _) fun z hz ↦ ?_
  rw [huniv, mem_iUnion] at hz; obtain ⟨q, hq⟩ := hz; rw [mem_iUnion] at hq; obtain ⟨_, hzq⟩ := hq
  rcases (closure_torusSector_eq_union_frontier n q ▸ hzq) with hsec | hfr
  · exact Or.inl (mem_iUnion.mpr ⟨q, hsec⟩)
  · exact Or.inr (mem_iUnion.mpr ⟨q, hfr⟩)

/-- Exact nonemptiness range for winding sectors: `torusSector n q` is nonempty if and only
if `|q| ≤ ((n : ℤ) - 1) / 2`. -/
theorem torusSector_nonempty_iff {n : ℕ} [NeZero n] {q : ℤ} :
    (torusSector n q).Nonempty ↔ |q| ≤ ((n : ℤ) - 1) / 2 := by
  have hn_pos : 1 ≤ n := NeZero.pos n
  refine ⟨?_, fun hq ↦ ?_⟩
  · rintro ⟨z, hz⟩
    have hlt_sum : |∑ j : Fin n, signedGeodesicAngle (z (ODE.cyclicPrev j)) (z j)| <
        (n : ℝ) * Real.pi :=
      (Finset.abs_sum_le_sum_abs _ _).trans_lt <|
        (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦
          abs_lt.mpr (signedGeodesicAngle_mem_Ioo_iff.mpr (hz.1 j))).trans_eq (by simp)
    rw [sum_signedGeodesicAngle_eq_two_pi_mul_torusIndex, hz.2, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hlt_sum
    have hlt_int : 2 * |q| < (n : ℤ) := by
      exact_mod_cast (show 2 * |(q : ℝ)| < (n : ℝ) by nlinarith [Real.pi_pos])
    have hq_lo := neg_le_abs q; have hq_hi := le_abs_self q; omega
  · have hlt_int : 2 * |q| < (n : ℤ) := by
      have hq_lo := neg_le_abs q; have hq_hi := le_abs_self q; omega
    have hlt_real : 2 * |(q : ℝ)| < (n : ℝ) := by exact_mod_cast hlt_int
    have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    let δ : Fin n → ℝ := fun _ ↦ 2 * Real.pi * (q : ℝ) / (n : ℝ)
    have hδ : δ ∈ torusStepSimplex n q := ⟨fun _ ↦ abs_lt.mp <| by
      dsimp only [δ]
      rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
        abs_of_pos hn_real, div_lt_iff₀ hn_real]; nlinarith [Real.pi_pos], by
      simp only [δ, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      exact mul_div_cancel₀ _ hn_real.ne'⟩
    exact ⟨torusReconstruct 1 δ, torusReconstruct_mem_torusSector 1 hδ⟩

/-- `torusSector n q` is empty if and only if `((n : ℤ) - 1) / 2 < |q|`. -/
theorem torusSector_eq_empty_iff {n : ℕ} [NeZero n] {q : ℤ} :
    torusSector n q = ∅ ↔ ((n : ℤ) - 1) / 2 < |q| := by
  rw [← not_nonempty_iff_eq_empty, torusSector_nonempty_iff, not_le]

/-- Alternating antipodal torus configuration `j ↦ 1` for even `j` and `j ↦ -1` for odd `j`,
corresponding in angle coordinates to `(0, π, 0, π, …)`. -/
noncomputable def altAntipodalTorus (n : ℕ) : Fin n → Circle :=
  fun j ↦ if Even j.val then 1 else -1

@[simp] theorem altAntipodalTorus_apply (n : ℕ) (j : Fin n) :
    altAntipodalTorus n j = if Even j.val then 1 else -1 := by rfl

private lemma altAntipodalTorus_eq_neg_one_pow (n : ℕ) (j : Fin n) :
    altAntipodalTorus n j = (-1 : Circle) ^ j.val := by
  rw [altAntipodalTorus_apply]; split_ifs with hev
  · exact (Even.neg_one_pow hev).symm
  · exact (Odd.neg_one_pow (Nat.not_even_iff_odd.mp hev)).symm

private lemma altAntipodalTorus_notMem_torusIndexDomain {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    altAntipodalTorus n ∉ torusIndexDomain n := by
  rw [mem_torusIndexDomain_iff]; push Not; refine ⟨⟨1, by omega⟩, ?_⟩
  have hprev : ODE.cyclicPrev (⟨1, by omega⟩ : Fin n) = 0 := by
    ext; rw [ODE.cyclicPrev_val, Fin.val_zero, show 1 + n - 1 = n by omega, Nat.mod_self]
  rw [hprev, altAntipodalTorus_apply, altAntipodalTorus_apply, Fin.val_zero]; simp

private lemma card_stepFilter_eq {n : ℕ} (k : Fin n) :
    (Finset.univ.filter (fun j : Fin n ↦ 1 ≤ j.val ∧ j.val ≤ k.val)).card = k.val := by
  have hbij : (Finset.univ.filter (fun j : Fin n ↦ 1 ≤ j.val ∧ j.val ≤ k.val)).card =
      (Finset.univ : Finset (Fin k.val)).card := by
    refine (Finset.card_bij (fun (i : Fin k.val) _ ↦ (⟨i.val + 1, by omega⟩ : Fin n))
      (fun i _ ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h))
      (fun j hj ↦ ?_)).symm
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨⟨j.val - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
  simpa using hbij

private lemma sum_sign_cutoff {n : ℕ} [NeZero n] (p : ℕ) (hp : p ≤ n - 1) :
    ∑ j ∈ Finset.univ.erase (0 : Fin n), (if j.val ≤ p then (1 : ℝ) else -1) =
      (2 * (p : ℝ) - ((n - 1 : ℕ) : ℝ)) := by
  set S : Finset (Fin n) := Finset.univ.erase 0
  have hcardS : S.card = n - 1 := by simp [S, Finset.card_erase_of_mem]
  have hcard_pos : (S.filter (fun j : Fin n ↦ j.val ≤ p)).card = p := by
    rcases eq_or_ne p 0 with rfl | hp0
    · have hempty : S.filter (fun j : Fin n ↦ j.val ≤ 0) = ∅ := by
        ext j; simp only [S, Finset.mem_filter, Finset.mem_erase, ne_eq, Fin.ext_iff, Fin.val_zero,
          Finset.mem_univ, and_true, Finset.notMem_empty, iff_false]; omega
      rw [hempty, Finset.card_empty]
    · have hp_lt : p < n := Nat.lt_of_le_pred (NeZero.pos n) hp
      have heq : S.filter (fun j : Fin n ↦ j.val ≤ p) =
          Finset.univ.filter (fun j : Fin n ↦ 1 ≤ j.val ∧ j.val ≤ (⟨p, hp_lt⟩ : Fin n).val) := by
        ext j; simp only [S, Finset.mem_filter, Finset.mem_erase, ne_eq, Fin.ext_iff, Fin.val_zero,
          Finset.mem_univ, and_true, true_and]; omega
      rw [heq, card_stepFilter_eq]
  have hcard_neg : (S.filter (fun j : Fin n ↦ ¬ j.val ≤ p)).card = n - 1 - p := by
    have htot := Finset.card_filter_add_card_filter_not (s := S) (p := fun j ↦ j.val ≤ p); omega
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, hcard_pos, hcard_neg,
    nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_neg_one, Nat.cast_sub hp]; ring

/-- For `2 ≤ n` and every admissible winding index `|q| ≤ ((n : ℤ) - 1) / 2`, the alternating
antipodal configuration `altAntipodalTorus n` lies on `frontier (torusSector n q)`. -/
theorem altAntipodalTorus_mem_frontier_torusSector {n : ℕ} [NeZero n] (hn : 2 ≤ n) {q : ℤ}
    (hq : |q| ≤ ((n : ℤ) - 1) / 2) : altAntipodalTorus n ∈ frontier (torusSector n q) := by
  rw [frontier_torusSector_eq]
  refine ⟨Metric.mem_closure_iff.mpr fun r hr ↦ ?_, altAntipodalTorus_notMem_torusIndexDomain hn⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge_two : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let ε : ℝ := min (r / (2 * (n : ℝ))) (Real.pi / (4 * (n : ℝ)))
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  have hnε_lt_r : (n : ℝ) * ε < r := by
    have hmul := mul_le_mul_of_nonneg_left (min_le_left (r / (2 * (n : ℝ)))
      (Real.pi / (4 * (n : ℝ)))) hn_pos.le
    have hhalf : (n : ℝ) * (r / (2 * (n : ℝ))) = r / 2 := by field_simp [hn_pos.ne']
    linarith
  have h2nε_lt_pi : 2 * (n : ℝ) * ε < Real.pi := by
    have hmul := mul_le_mul_of_nonneg_left (min_le_right (r / (2 * (n : ℝ)))
      (Real.pi / (4 * (n : ℝ)))) (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ))
    have hhalf : 2 * (n : ℝ) * (Real.pi / (4 * (n : ℝ))) = Real.pi / 2 := by
      field_simp [hn_pos.ne']; ring
    linarith [Real.pi_pos]
  have hε_lt_pi : ε < Real.pi := by nlinarith
  let M : ℕ := (n - 1) / 2
  have hqM : |q| ≤ (M : ℤ) := (show ((n : ℤ) - 1) / 2 = (M : ℤ) by omega) ▸ hq
  have hq_lo : -(M : ℤ) ≤ q := (abs_le.mp hqM).1
  have hq_hi : q ≤ (M : ℤ) := (abs_le.mp hqM).2
  have hex_p : ∃ p : ℕ, p ≤ n - 1 ∧
      |2 * Real.pi * (q : ℝ) - (2 * (p : ℝ) - ((n - 1 : ℕ) : ℝ)) * (Real.pi - ε)| < Real.pi := by
    rcases Nat.even_or_odd' (n - 1) with ⟨k, hk | hk⟩
    · have hkM : k = M := by omega
      refine ⟨(q + (k : ℤ)).toNat, by omega, ?_⟩
      have hdiff : 2 * (((q + (k : ℤ)).toNat : ℕ) : ℝ) - ((n - 1 : ℕ) : ℝ) = 2 * (q : ℝ) := by
        exact_mod_cast (show 2 * (((q + (k : ℤ)).toNat : ℕ) : ℤ) - ((n - 1 : ℕ) : ℤ) = 2 * q by
          omega)
      rw [hdiff, show 2 * Real.pi * (q : ℝ) - 2 * (q : ℝ) * (Real.pi - ε) = 2 * (q : ℝ) * ε by
        ring, abs_mul, abs_mul, abs_two, abs_of_pos hε_pos]
      have hq_le_n : |(q : ℝ)| ≤ (n : ℝ) := by
        exact_mod_cast (hqM.trans (show (M : ℤ) ≤ (n : ℤ) by omega))
      nlinarith
    · have hkM : k = M := by omega
      by_cases hq0 : 0 ≤ q
      · refine ⟨(q + (k : ℤ) + 1).toNat, by omega, ?_⟩
        have hdiff : 2 * (((q + (k : ℤ) + 1).toNat : ℕ) : ℝ) - ((n - 1 : ℕ) : ℝ) =
            2 * (q : ℝ) + 1 := by
          exact_mod_cast (show 2 * (((q + (k : ℤ) + 1).toNat : ℕ) : ℤ) - ((n - 1 : ℕ) : ℤ) =
            2 * q + 1 by omega)
        rw [hdiff, show 2 * Real.pi * (q : ℝ) - (2 * (q : ℝ) + 1) * (Real.pi - ε) =
            -Real.pi + (2 * (q : ℝ) + 1) * ε by ring, abs_lt]
        have hq_nn : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq0
        have h2q1_le : 2 * (q : ℝ) + 1 ≤ (n : ℝ) := by
          exact_mod_cast (show 2 * q + 1 ≤ (n : ℤ) by omega)
        constructor <;> nlinarith
      · refine ⟨(q + (k : ℤ)).toNat, by omega, ?_⟩
        have hdiff : 2 * (((q + (k : ℤ)).toNat : ℕ) : ℝ) - ((n - 1 : ℕ) : ℝ) =
            2 * (q : ℝ) - 1 := by
          exact_mod_cast (show 2 * (((q + (k : ℤ)).toNat : ℕ) : ℤ) - ((n - 1 : ℕ) : ℤ) =
            2 * q - 1 by omega)
        rw [hdiff, show 2 * Real.pi * (q : ℝ) - (2 * (q : ℝ) - 1) * (Real.pi - ε) =
            Real.pi - (1 - 2 * (q : ℝ)) * ε by ring, abs_lt]
        have hq_neg : (q : ℝ) ≤ -1 := by exact_mod_cast (show q ≤ -1 by omega)
        have h12q_le : 1 - 2 * (q : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (show 1 - 2 * q ≤ (n : ℤ) by omega)
        constructor <;> nlinarith
  obtain ⟨p, hp_le, hδ0_lt⟩ := hex_p
  let sgn : Fin n → ℝ := fun j ↦ if j.val ≤ p then 1 else -1
  let δ_tail : Fin n → ℝ := fun j ↦ sgn j * (Real.pi - ε)
  let δ0 : ℝ := 2 * Real.pi * (q : ℝ) - ∑ j ∈ Finset.univ.erase 0, δ_tail j
  let δ : Fin n → ℝ := fun j ↦ if j = 0 then δ0 else δ_tail j
  have hsum_tail : ∑ j ∈ Finset.univ.erase (0 : Fin n), δ_tail j =
      (2 * (p : ℝ) - ((n - 1 : ℕ) : ℝ)) * (Real.pi - ε) := by
    simp only [δ_tail, sgn, ← Finset.sum_mul]; rw [sum_sign_cutoff p hp_le]
  have hδ_mem : δ ∈ torusStepSimplex n q := by
    refine ⟨fun j ↦ ?_, ?_⟩
    · by_cases hj0 : j = 0
      · subst hj0; simp only [δ, ↓reduceIte, δ0, hsum_tail]; exact abs_lt.mp hδ0_lt
      · simp only [δ, hj0, ↓reduceIte, δ_tail, sgn]
        split_ifs <;> refine mem_Ioo.mpr ⟨by linarith, by linarith⟩
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin n))]
      have herase : ∑ j ∈ Finset.univ.erase (0 : Fin n), δ j =
          ∑ j ∈ Finset.univ.erase (0 : Fin n), δ_tail j :=
        Finset.sum_congr rfl fun j hj ↦ by simp [δ, Finset.ne_of_mem_erase hj]
      simp only [δ, ↓reduceIte, herase, δ0, sub_add_cancel]
  refine ⟨torusReconstruct 1 δ, torusReconstruct_mem_torusSector 1 hδ_mem, ?_⟩
  rw [dist_comm, dist_pi_lt_iff hr]; intro k
  let S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ 1 ≤ j.val ∧ j.val ≤ k.val)
  have hδ_on_S : ∀ j ∈ S, δ j = sgn j * Real.pi - sgn j * ε := fun j hj ↦ by
    have hj_ne : j ≠ 0 := fun h0 ↦ by
      subst h0; have hj1 := (Finset.mem_filter.mp hj).2.1; rw [Fin.val_zero] at hj1; omega
    simp only [δ, hj_ne, ↓reduceIte, δ_tail]; ring
  have hexp_sgn_pi : ∀ j : Fin n, exp (sgn j * Real.pi) = -1 := fun j ↦ by
    dsimp only [sgn]; split_ifs
    · rw [one_mul, exp_pi_eq_neg_one]
    · rw [neg_one_mul, exp_neg, exp_pi_eq_neg_one, inv_neg, inv_one]
  have hrecon_eq : torusReconstruct 1 δ k =
      exp (-(∑ j ∈ S, sgn j * ε)) * altAntipodalTorus n k := by
    rw [torusReconstruct, mul_one, partialStepSum, Finset.sum_congr rfl hδ_on_S,
      Finset.sum_sub_distrib, sub_eq_add_neg, add_comm, exp_add, exp_sum]
    simp_rw [hexp_sgn_pi]
    rw [Finset.prod_const, card_stepFilter_eq k, ← altAntipodalTorus_eq_neg_one_pow]
  have herr_abs : |-(∑ j ∈ S, sgn j * ε)| ≤ (n : ℝ) * ε := by
    rw [abs_neg]
    calc
      |∑ j ∈ S, sgn j * ε| ≤ ∑ j ∈ S, |sgn j * ε| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ _j ∈ S, ε := Finset.sum_congr rfl fun j _ ↦ by
            rw [abs_mul, abs_of_pos hε_pos]; dsimp only [sgn]; split_ifs <;> simp
      _ = (k.val : ℝ) * ε := by rw [Finset.sum_const, card_stepFilter_eq k, nsmul_eq_mul]
      _ ≤ (n : ℝ) * ε := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr k.isLt.le) hε_pos.le
  rw [hrecon_eq]
  exact ((dist_exp_mul_self_le _ (herr_abs.trans (by nlinarith)) _).trans herr_abs).trans_lt
    hnε_lt_r

/-- For `2 ≤ n` and `|q| ≤ ((n : ℤ) - 1) / 2`, `frontier (torusSector n q)` is nonempty. -/
theorem frontier_torusSector_nonempty {n : ℕ} [NeZero n] (hn : 2 ≤ n) {q : ℤ}
    (hq : |q| ≤ ((n : ℤ) - 1) / 2) : (frontier (torusSector n q)).Nonempty :=
  ⟨altAntipodalTorus n, altAntipodalTorus_mem_frontier_torusSector hn hq⟩

/-- Exact nonemptiness characterization of sector frontiers across all `n` and `q`:
`frontier (torusSector n q)` is nonempty if and only if `2 ≤ n` and `|q| ≤ ((n : ℤ) - 1) / 2`. -/
theorem frontier_torusSector_nonempty_iff {n : ℕ} [NeZero n] {q : ℤ} :
    (frontier (torusSector n q)).Nonempty ↔ 2 ≤ n ∧ |q| ≤ ((n : ℤ) - 1) / 2 := by
  refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun ⟨hn, hq⟩ ↦ frontier_torusSector_nonempty hn hq⟩
  have hn_pos : 1 ≤ n := NeZero.pos n
  have hn2 : 2 ≤ n := by
    by_contra hlt; have hn1 : n = 1 := by omega
    subst hn1; rw [frontier_torusSector_eq, torusIndexDomain_one, Set.sdiff_univ] at hz; exact hz
  have hsec_ne : (torusSector n q).Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty.mp hemp, frontier_empty] at hz; exact hz
  exact ⟨hn2, torusSector_nonempty_iff.mp hsec_ne⟩

/-- For `2 ≤ n` and any two admissible winding indices `|q| ≤ ((n : ℤ) - 1) / 2` and
`|q'| ≤ ((n : ℤ) - 1) / 2`, the sector frontiers `frontier (torusSector n q)` and
`frontier (torusSector n q')` have nonempty intersection. -/
theorem frontier_torusSector_inter_nonempty {n : ℕ} [NeZero n] (hn : 2 ≤ n) {q q' : ℤ}
    (hq : |q| ≤ ((n : ℤ) - 1) / 2) (hq' : |q'| ≤ ((n : ℤ) - 1) / 2) :
    (frontier (torusSector n q) ∩ frontier (torusSector n q')).Nonempty :=
  ⟨altAntipodalTorus n, altAntipodalTorus_mem_frontier_torusSector hn hq,
    altAntipodalTorus_mem_frontier_torusSector hn hq'⟩

/-- Cyclic angle gap of a real tuple `x : Fin n → ℝ`: `x j - x (ODE.cyclicPrev j)` for `j.val ≠ 0`,
and `2 * π + x j - x (ODE.cyclicPrev j)` at the wrap-around index `j.val = 0`. -/
noncomputable def torusCyclicGap {n : ℕ} [NeZero n] (x : Fin n → ℝ) (j : Fin n) : ℝ :=
  if j.val = 0 then 2 * Real.pi + x j - x (ODE.cyclicPrev j) else x j - x (ODE.cyclicPrev j)

/-- Defining identity for `torusCyclicGap`. -/
theorem torusCyclicGap_def {n : ℕ} [NeZero n] (x : Fin n → ℝ) (j : Fin n) :
    torusCyclicGap x j =
      if j.val = 0 then 2 * Real.pi + x j - x (ODE.cyclicPrev j) else x j - x (ODE.cyclicPrev j) :=
  by rfl

@[simp, grind =] theorem torusCyclicGap_zero {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    torusCyclicGap x 0 = 2 * Real.pi + x 0 - x (ODE.cyclicPrev 0) := by simp [torusCyclicGap_def]

@[simp, grind =] theorem torusCyclicGap_of_ne_zero {n : ℕ} [NeZero n] (x : Fin n → ℝ) {j : Fin n}
    (hj : j.val ≠ 0) : torusCyclicGap x j = x j - x (ODE.cyclicPrev j) := by
  simp [torusCyclicGap_def, hj]

/-- For every `x : Fin n → ℝ`, the cyclic angle gaps telescope to `2 * π`. -/
theorem sum_torusCyclicGap {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    ∑ j : Fin n, torusCyclicGap x j = 2 * Real.pi := by
  have hsplit : ∀ j : Fin n, torusCyclicGap x j =
      (if j = 0 then (2 * Real.pi : ℝ) else 0) + (x j - x (ODE.cyclicPrev j)) := fun j ↦ by
    by_cases hj : j = 0
    · subst hj; rw [torusCyclicGap_zero]; simp only [↓reduceIte]; ring
    · have hjv : j.val ≠ 0 := fun hv ↦ hj (Fin.ext (hv.trans (Fin.val_zero n).symm))
      rw [torusCyclicGap_of_ne_zero x hjv]; simp [hj]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_sub_distrib, ODE.sum_cyclicPrev x,
    sub_self, add_zero]
  simp

/-- If the `q`-scaled cyclic angle gaps of `x : Fin n → ℝ` all have magnitude strictly less than
`π`, then the sampled `q`-twisted state `j ↦ exp (q * x j)` lies in `torusSector n q`. -/
theorem twistedExp_mem_torusSector {n : ℕ} [NeZero n] {x : Fin n → ℝ} {q : ℤ}
    (hgap : ∀ j : Fin n, |(q : ℝ) * torusCyclicGap x j| < Real.pi) :
    (fun j : Fin n ↦ exp ((q : ℝ) * x j)) ∈ torusSector n q := by
  have hstep : ∀ j : Fin n,
      signedGeodesicAngle (exp ((q : ℝ) * x (ODE.cyclicPrev j))) (exp ((q : ℝ) * x j)) =
        (q : ℝ) * torusCyclicGap x j := fun j ↦ by
    by_cases hj : j.val = 0
    · have hexp_wrap : exp ((q : ℝ) * (2 * Real.pi) + (q : ℝ) * x j) = exp ((q : ℝ) * x j) := by
        rw [exp_add, exp_int_mul_two_pi, one_mul]
      have hdiff : ((q : ℝ) * (2 * Real.pi) + (q : ℝ) * x j) - (q : ℝ) * x (ODE.cyclicPrev j) =
          (q : ℝ) * torusCyclicGap x j := by simp only [torusCyclicGap_def, hj, ↓reduceIte]; ring
      exact hdiff ▸ signedGeodesicAngle_eq_sub_of_exp_eq rfl hexp_wrap
        (by rw [hdiff]; exact abs_lt.mp (hgap j))
    · have hdiff : (q : ℝ) * x j - (q : ℝ) * x (ODE.cyclicPrev j) =
          (q : ℝ) * torusCyclicGap x j := by rw [torusCyclicGap_of_ne_zero x hj]; ring
      exact hdiff ▸ signedGeodesicAngle_eq_sub_of_exp_eq rfl rfl
        (by rw [hdiff]; exact abs_lt.mp (hgap j))
  refine ⟨fun j ↦ (signedGeodesicAngle_mem_Ioo_iff.mp ((hstep j).symm ▸ abs_lt.mp (hgap j))), ?_⟩
  rw [torusIndex_eq_iff, torusWindingReal_def]
  simp_rw [hstep, ← Finset.mul_sum, sum_torusCyclicGap]
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  field_simp [h2pi]

end Papers.arxiv_2402_06744
