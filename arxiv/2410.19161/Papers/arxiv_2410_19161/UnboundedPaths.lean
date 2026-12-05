module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Falkowski, Carl-Fredrik Lidgren,
   "Conjugating by singular operators: On the boundedness of similarity transforms near singular
   points", arXiv:2410.19161v1, https://arxiv.org/abs/2410.19161. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Papers.arxiv_2410_19161.Preliminaries
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Existence of Unbounded Similarity Paths and Local Supremum Classifications

This module formalizes Sections 3.1, 3.2, 3.3 (except the Hadamard modifier specialization
depending on Section 2.6), Introduction Theorem 1.6, and Section 4 of Falkowski and Lidgren
(`arXiv:2410.19161v1`), classifying `frakSCap φ Z` and `frakSIdCap Z` under standard Lean axioms.

## Source correspondence

* Intro Theorem 1.6 (`conjugating-by-singular-operators-v11.tex`, lines 198–202):
  `intro_unbounded_paths_classification`.
* `thm:S(Z)-contained-in-cup-cap-ker` (lines 1553–1569): `mem_frakSCap_iff_exists_ball`,
  `frakSCap_eq_biUnion_biInter`, `frakSCap_eq_univ_of_notMem_closure_isUnit`.
* `corollary:S^phi-local-closure-properties` (lines 1572–1621):
  `exists_unit_one_add_conj_mem_frakSCap`, `exists_inverse_one_add_conj_mem_frakSCap`,
  `exists_exp_conj_mem_frakSCap`, `mul_mem_and_commutator_mem_frakSCap_of_exp_even_odd`,
  `exp_smul_of_sq_eq_zero`, `exp_smul_of_sq_eq_one`,
  `mul_mem_and_sub_mem_frakSCap_of_sq_eq_zero`, `mul_mem_and_sub_mem_frakSCap_of_sq_eq_one`.
* `prop:Exy-properties` & `lemma:E-of-basis-sum-to-I` (lines 1626–1669): `rankOneOp`,
  `rankOneOp_mul_rankOneOp`, `rankOneOp_sq_self`, `inner_eq_zero_iff_rankOneOp_mul_eq_zero`,
  `rankOneOp_sq_eq_zero_of_ortho`, `rankOneOp_mul_op_mul_rankOneOp`,
  `rankOneOp_mul_op_mul_rankOneOp_eq_zero_iff`, `forall_unit_inner_apply_eq_zero_iff`,
  `forall_unit_ortho_inner_apply_eq_zero_iff`, `sum_rankOneOp_orthonormalBasis`,
  `sum_rankOneOp_euclideanBasis`.
* `lemma:subspace-of-matrices-spans` & `thm:S^phi(Z)-classification` (lines 1672–1716):
  `eq_top_of_mem_one_rankOneOp_commutator`, `frakSCap_eq_scalar_or_univ`.
* `lemma:subspace-with-closure-violates-invariance` & `thm:S(singular)-is-cI` (lines 1724–1773):
  `exists_not_mapsTo_of_rankOneOp_commutator_involution`, `frakSIdCap_eq_scalar_of_not_isUnit`,
  `frakSIdCap_eq_scalar_of_not_isUnit_finiteDimensional`.
* Section 4 Conjectures and Question (lines 1793–1827): `HilbertModifiedCapDichotomyConjecture`,
  `HilbertCapCupEquivalenceConjecture`, `LocalCapFromCupNeighborhoodConjecture`,
  `HilbertCupEqKerQuestion`.

## Formalization notes

* In `thm:S(singular)-is-cI` (and Intro Theorem 1.6), on infinite-dimensional Hilbert spaces one
  must assume `Z ∈ closure {U | IsUnit U}` (automatic in finite dimensions via
  `mem_closure_isUnit_of_finiteDimensional`; see `Errata.lean` for the unilateral shift witness).
-/

public section

namespace Papers.arxiv_2410_19161

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace

/-! ### Open-Neighborhood Stability and Local Closure Properties of `frakSCap` -/

section LocalClosure

variable {V Y : Type*} [NormedRing V] [NormedAlgebra ℂ V]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- Scalar multiples of `1 : V` belong to `frakSCap φ z` for every `φ` and `z`. -/
theorem scalar_subset_frakSCap (φ : V →L[ℂ] Y) (z : V) :
    Set.range (fun c : ℂ ↦ c • (1 : V)) ⊆ frakSCap φ z := by
  rintro _ ⟨c, rfl⟩
  rw [mem_frakSCap_iff, frakNCap_lt_top_iff]
  refine ⟨1, zero_lt_one, ‖φ (c • (1 : V))‖₊, fun u _ ↦ ?_⟩
  rw [mul_smul_comm, smul_mul_assoc, mul_one, Units.mul_inv]

/-- Membership in `frakSCap φ z` is equivalent to uniform membership in `frakSCap φ z'` on an
open metric ball around `z`. -/
theorem mem_frakSCap_iff_exists_ball (φ : V →L[ℂ] Y) (z a : V) :
    a ∈ frakSCap φ z ↔ ∃ r > 0, ∀ z' : V, ‖z' - z‖ < r → a ∈ frakSCap φ z' := by
  refine ⟨fun ha ↦ ?_, fun ⟨r, hr, hball⟩ ↦ hball z (by simpa using hr)⟩
  obtain ⟨r, hr, M, hM⟩ := (frakNCap_lt_top_iff φ a z).mp ((mem_frakSCap_iff φ z a).mp ha)
  refine ⟨r, hr, fun z' hz' ↦ (mem_frakSCap_iff φ z' a).mpr
    ((frakNCap_lt_top_iff φ a z').mpr ⟨r - ‖z' - z‖, sub_pos.mpr hz', M, fun u hu ↦ hM u ?_⟩)⟩
  have htri : ‖(u : V) - z‖ ≤ ‖(u : V) - z'‖ + ‖z' - z‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le ((u : V) - z') (z' - z)
  linarith

/-- Representation of `frakSCap φ z` as the union over all open, metrically bounded neighborhoods
`U` of `z` of `⋂ z' ∈ U, frakSCap φ z'`. -/
theorem frakSCap_eq_biUnion_biInter (φ : V →L[ℂ] Y) (z : V) :
    frakSCap φ z =
      ⋃ (U : Set V) (_ : IsOpen U ∧ Bornology.IsBounded U ∧ z ∈ U), ⋂ z' ∈ U, frakSCap φ z' := by
  ext a
  simp only [Set.mem_iUnion, Set.mem_iInter]
  refine ⟨fun ha ↦ ?_, fun ⟨U, ⟨_, _, hzU⟩, hU⟩ ↦ hU z hzU⟩
  obtain ⟨r, hr, hball⟩ := (mem_frakSCap_iff_exists_ball φ z a).mp ha
  exact ⟨Metric.ball z r, ⟨Metric.isOpen_ball, Metric.isBounded_ball, Metric.mem_ball_self hr⟩,
    fun z' hz' ↦ hball z' (by simpa [dist_eq_norm] using hz')⟩

/-- If `z : V` does not lie in the closure of the invertible elements `{u : V | IsUnit u}`, then
every `a : V` belongs to `frakSCap φ z`. -/
theorem frakSCap_eq_univ_of_notMem_closure_isUnit (φ : V →L[ℂ] Y) {z : V}
    (hz : z ∉ closure {u : V | IsUnit u}) :
    frakSCap φ z = Set.univ := by
  rw [Metric.mem_closure_iff] at hz
  push Not at hz
  obtain ⟨r, hr, hball⟩ := hz
  ext a
  simp only [Set.mem_univ, iff_true, mem_frakSCap_iff, frakNCap_lt_top_iff]
  refine ⟨r, hr, 0, fun u hu ↦ ?_⟩
  have hle : r ≤ dist z (u : V) := hball (u : V) u.isUnit
  rw [dist_comm, dist_eq_norm] at hle
  exact absurd hu (not_lt_of_ge hle)

private lemma conj_inv_mem_frakSCap_of_mem_mul_inv (φ : V →L[ℂ] Y) {z w a b : V} (u : Vˣ)
    (hw : w = z * (↑u⁻¹ : V)) (hb : b = (↑u⁻¹ : V) * a * (u : V))
    (ha : a ∈ frakSCap φ w) :
    b ∈ frakSCap φ z := by
  obtain ⟨r₁, hr₁, M, hM⟩ :=
    (frakNCap_lt_top_iff φ a w).mp ((mem_frakSCap_iff φ w a).mp ha)
  let d : ℝ := ‖(↑u⁻¹ : V)‖ + 1
  have hd : 0 < d := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  refine (mem_frakSCap_iff φ z b).mpr
    ((frakNCap_lt_top_iff φ b z).mpr ⟨r₁ / d, div_pos hr₁ hd, M, ?_⟩)
  intro v hv
  have hdist : ‖(↑(v * u⁻¹) : V) - w‖ < r₁ := by
    have hsub : (↑(v * u⁻¹) : V) - w = ((v : V) - z) * (↑u⁻¹ : V) := by
      rw [hw, Units.val_mul, sub_mul]
    rw [hsub]
    calc
      ‖((v : V) - z) * (↑u⁻¹ : V)‖ ≤ ‖(v : V) - z‖ * ‖(↑u⁻¹ : V)‖ := norm_mul_le _ _
      _ ≤ ‖(v : V) - z‖ * d :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
      _ < (r₁ / d) * d := mul_lt_mul_of_pos_right hv hd
      _ = r₁ := div_mul_cancel₀ r₁ hd.ne'
  have hconj : (v : V) * b * ↑v⁻¹ = (↑(v * u⁻¹) : V) * a * ↑(v * u⁻¹)⁻¹ := by
    rw [hb, mul_inv_rev, inv_inv, Units.val_mul, Units.val_mul]
    simp only [mul_assoc]
  rw [hconj]
  exact hM (v * u⁻¹) hdist

private lemma exists_unit_one_add_and_norm_mul_inv_sub_lt {R : Type*} [NormedRing R]
    [CompleteSpace R] (z : R) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ r > 0, ∀ x : R, ‖x‖ < r →
      ∃ u : Rˣ, (u : R) = 1 + x ∧ ‖z * (↑u⁻¹ : R) - z‖ < r₀ := by
  let K : ℝ := 2 * (‖z‖ + 1) * (‖(1 : R)‖ + 1)
  have hK : 0 < K := by positivity
  refine ⟨min (1 / 2) (r₀ / K), lt_min (by norm_num) (div_pos hr₀ hK), fun x hx ↦ ?_⟩
  have hx_half : ‖x‖ < 1 / 2 := hx.trans_le (min_le_left _ _)
  have hx1 : ‖-x‖ < 1 := by simpa using hx_half.trans (by norm_num)
  have hu_unit : IsUnit (1 + x) := by
    rw [← sub_neg_eq_add]
    exact (Units.oneSub (-x) hx1).isUnit
  obtain ⟨u, hu_val⟩ := hu_unit
  refine ⟨u, hu_val, ?_⟩
  have hinv_eq : (↑u⁻¹ : R) = 1 - x * (↑u⁻¹ : R) := by
    have hmul : (1 + x) * (↑u⁻¹ : R) = 1 := by rw [← hu_val, Units.mul_inv]
    rw [add_mul, one_mul] at hmul
    exact eq_sub_of_add_eq hmul
  have hinv_norm : ‖(↑u⁻¹ : R)‖ ≤ 2 * (‖(1 : R)‖ + 1) := by
    have htri : ‖(↑u⁻¹ : R)‖ ≤ ‖(1 : R)‖ + ‖x‖ * ‖(↑u⁻¹ : R)‖ :=
      (congrArg norm hinv_eq).le.trans <| (norm_sub_le _ _).trans <|
        add_le_add le_rfl (norm_mul_le _ _)
    linarith [mul_le_mul_of_nonneg_right hx_half.le (norm_nonneg (↑u⁻¹ : R))]
  have hdiff : z * (↑u⁻¹ : R) - z = -(z * (x * (↑u⁻¹ : R))) := by
    conv_lhs => rw [hinv_eq]
    rw [mul_sub, mul_one, sub_sub_cancel_left]
  have hxK : ‖x‖ < r₀ / K := hx.trans_le (min_le_right _ _)
  calc
    ‖z * (↑u⁻¹ : R) - z‖ = ‖z * (x * (↑u⁻¹ : R))‖ := by rw [hdiff, norm_neg]
    _ ≤ ‖z‖ * (‖x‖ * ‖(↑u⁻¹ : R)‖) :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (‖z‖ + 1) * (‖x‖ * (2 * (‖(1 : R)‖ + 1))) :=
      mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hinv_norm (norm_nonneg x))
        (mul_nonneg (norm_nonneg x) (norm_nonneg _)) (by positivity)
    _ = K * ‖x‖ := by dsimp [K]; ring
    _ < K * (r₀ / K) := mul_lt_mul_of_pos_left hxK hK
    _ = r₀ := mul_div_cancel₀ r₀ hK.ne'

/-- In a complex Banach algebra `V`, if `a ∈ frakSCap φ z`, then for all sufficiently small `x : V`
the element `1 + x` is a unit and `(1 + x)⁻¹ * a * (1 + x) ∈ frakSCap φ z`. -/
theorem exists_unit_one_add_conj_mem_frakSCap [CompleteSpace V] (φ : V →L[ℂ] Y) {z a : V}
    (ha : a ∈ frakSCap φ z) :
    ∃ r > 0, ∀ x : V, ‖x‖ < r →
      ∃ u : Vˣ, (u : V) = 1 + x ∧ (↑u⁻¹ : V) * a * ↑u ∈ frakSCap φ z := by
  obtain ⟨r₀, hr₀, hball⟩ := (mem_frakSCap_iff_exists_ball φ z a).mp ha
  obtain ⟨r, hr, hu_bound⟩ := exists_unit_one_add_and_norm_mul_inv_sub_lt z hr₀
  refine ⟨r, hr, fun x hx ↦ ?_⟩
  obtain ⟨u, hu_val, hz_dist⟩ := hu_bound x hx
  exact ⟨u, hu_val,
    conj_inv_mem_frakSCap_of_mem_mul_inv φ u rfl rfl (hball (z * (↑u⁻¹ : V)) hz_dist)⟩

/-- `Ring.inverse` formulation of local `(1 + x)`-conjugation invariance of `frakSCap φ z`. -/
theorem exists_inverse_one_add_conj_mem_frakSCap [CompleteSpace V] (φ : V →L[ℂ] Y) {z a : V}
    (ha : a ∈ frakSCap φ z) :
    ∃ r > 0, ∀ x : V, ‖x‖ < r → Ring.inverse (1 + x) * a * (1 + x) ∈ frakSCap φ z := by
  obtain ⟨r, hr, hu⟩ := exists_unit_one_add_conj_mem_frakSCap φ ha
  refine ⟨r, hr, fun x hx ↦ ?_⟩
  obtain ⟨u, hu_eq, hmem⟩ := hu x hx
  rwa [← hu_eq, Ring.inverse_unit]

private lemma continuous_exp_ℂ [CompleteSpace V] : Continuous (NormedSpace.exp : V → V) := by
  rw [← continuousOn_univ, ← Metric.eball_top_eq_univ (0 : V),
    ← NormedSpace.expSeries_radius_eq_top ℂ V]
  exact NormedSpace.continuousOn_exp (𝕂 := ℂ)

private lemma exp_neg_mul_exp_ℂ [CompleteSpace V] (x : V) :
    NormedSpace.exp (-x) * NormedSpace.exp x = 1 := by
  have hmem : ∀ y : V, y ∈ Metric.eball (0 : V) (NormedSpace.expSeries ℂ V).radius := fun y ↦ by
    rw [NormedSpace.expSeries_radius_eq_top ℂ V]; exact edist_lt_top y 0
  rw [← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) (Commute.refl x).neg_left
    (hmem (-x)) (hmem x), neg_add_cancel, NormedSpace.exp_zero]

/-- Exponential conjugation closure of `frakSCap φ z`: for `a ∈ frakSCap φ z`, there exists
`r' > 0` such that `exp (-x) * a * exp x ∈ frakSCap φ z` whenever `‖x‖ < r'`. -/
theorem exists_exp_conj_mem_frakSCap [CompleteSpace V] (φ : V →L[ℂ] Y) {z a : V}
    (ha : a ∈ frakSCap φ z) :
    ∃ r' > 0, ∀ x : V, ‖x‖ < r' →
      NormedSpace.exp (-x) * a * NormedSpace.exp x ∈ frakSCap φ z := by
  obtain ⟨r, hr, hu⟩ := exists_unit_one_add_conj_mem_frakSCap φ ha
  have hcont : ContinuousAt (fun x : V ↦ NormedSpace.exp x - 1) 0 :=
    continuous_exp_ℂ.continuousAt.sub continuousAt_const
  obtain ⟨r', hr', hball⟩ := Metric.continuousAt_iff.mp hcont r hr
  refine ⟨r', hr', fun x hx ↦ ?_⟩
  have hdist : ‖NormedSpace.exp x - 1‖ < r := by
    simpa [dist_eq_norm, NormedSpace.exp_zero] using hball (by simpa [dist_zero_right] using hx)
  obtain ⟨u, hu_val, hmem⟩ := hu (NormedSpace.exp x - 1) hdist
  have hu_exp : (u : V) = NormedSpace.exp x := by rw [hu_val, add_sub_cancel]
  have hu_inv : (↑u⁻¹ : V) = NormedSpace.exp (-x) := by
    calc
      (↑u⁻¹ : V) = (NormedSpace.exp (-x) * NormedSpace.exp x) * ↑u⁻¹ := by
        rw [exp_neg_mul_exp_ℂ, one_mul]
      _ = (NormedSpace.exp (-x) * (u : V)) * ↑u⁻¹ := by rw [hu_exp]
      _ = NormedSpace.exp (-x) := by simp [mul_assoc]
  rwa [hu_inv, hu_exp] at hmem

/-- General even/odd exponential expansion closure: if `exp ((ε : ℂ) • x) = f ε • 1 + g ε • x`
near `0` with `f` even and `g` odd, then for every `a ∈ frakSCap φ z` both `x * a * x` and
`x * a - a * x` belong to `frakSCap φ z`. -/
theorem mul_mem_and_commutator_mem_frakSCap_of_exp_even_odd [CompleteSpace V] (φ : V →L[ℂ] Y)
    {z a x : V} {f g : ℝ → ℂ} (hf : Function.Even f) (hg : Function.Odd g)
    (hexp : ∀ᶠ ε : ℝ in 𝓝 0, NormedSpace.exp ((ε : ℂ) • x) = f ε • (1 : V) + g ε • x)
    (ha : a ∈ frakSCap φ z) :
    x * a * x ∈ frakSCap φ z ∧ x * a - a * x ∈ frakSCap φ z := by
  let S := frakSCapSubmodule φ z
  by_cases hx0 : x = 0
  · subst hx0
    simp only [zero_mul, mul_zero, sub_self]
    exact ⟨by rw [← mem_frakSCapSubmodule]; exact S.zero_mem,
      by rw [← mem_frakSCapSubmodule]; exact S.zero_mem⟩
  obtain ⟨r', hr', hconj⟩ := exists_exp_conj_mem_frakSCap φ ha
  have hnorm : ∀ᶠ ε : ℝ in 𝓝 0, ‖((ε : ℂ) • x : V)‖ < r' := by
    refine Metric.mem_nhds_iff.mpr ⟨r' / (‖x‖ + 1), by positivity, fun ε hε ↦ ?_⟩
    have hlt : |ε| < r' / (‖x‖ + 1) := by simpa [Real.dist_eq] using hε
    calc
      ‖((ε : ℂ) • x : V)‖ = |ε| * ‖x‖ := by simp [norm_smul]
      _ ≤ |ε| * (‖x‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg ε)
      _ < (r' / (‖x‖ + 1)) * (‖x‖ + 1) := mul_lt_mul_of_pos_right hlt (by positivity)
      _ = r' := div_mul_cancel₀ r' (by positivity)
  have hexp_neg : ∀ᶠ ε : ℝ in 𝓝 0,
      NormedSpace.exp (-((ε : ℂ) • x)) = f ε • (1 : V) - g ε • x := by
    have hneg : Filter.Tendsto (fun ε : ℝ ↦ -ε) (𝓝 0) (𝓝 0) := by
      simpa using continuous_neg.tendsto (0 : ℝ)
    filter_upwards [hneg.eventually hexp] with ε hε
    have hsmul_neg : ((-ε : ℝ) : ℂ) • x = -((ε : ℂ) • x) := by simp
    rw [← hsmul_neg, hε, hf ε, hg ε, neg_smul, sub_eq_add_neg]
  have hf_ev : ∀ᶠ ε : ℝ in 𝓝 0, f ε ≠ 0 := by
    have h1_ne : (1 : V) ≠ 0 := fun h1 ↦ hx0 (by simpa [h1] using (one_mul x).symm)
    have h2_ne : (2 : ℂ) • (1 : V) ≠ 0 := smul_ne_zero two_ne_zero h1_ne
    have hlim_pos :
        Tendsto (fun ε : ℝ ↦ NormedSpace.exp ((ε : ℂ) • x)) (𝓝 0) (𝓝 (1 : V)) := by
      have hc : Continuous (fun ε : ℝ ↦ NormedSpace.exp ((ε : ℂ) • x)) :=
        continuous_exp_ℂ.comp (Complex.continuous_ofReal.smul continuous_const)
      simpa [NormedSpace.exp_zero] using hc.tendsto 0
    have hlim_neg :
        Tendsto (fun ε : ℝ ↦ NormedSpace.exp (-((ε : ℂ) • x))) (𝓝 0) (𝓝 (1 : V)) := by
      have hc : Continuous (fun ε : ℝ ↦ NormedSpace.exp (-((ε : ℂ) • x))) :=
        continuous_exp_ℂ.comp (Complex.continuous_ofReal.smul continuous_const).neg
      simpa [NormedSpace.exp_zero] using hc.tendsto 0
    have hne : ∀ᶠ ε : ℝ in 𝓝 0,
        NormedSpace.exp ((ε : ℂ) • x) + NormedSpace.exp (-((ε : ℂ) • x)) ≠ 0 := by
      have hadd := hlim_pos.add hlim_neg
      rw [two_smul] at h2_ne
      exact hadd.eventually_ne h2_ne
    filter_upwards [hexp, hexp_neg, hne] with ε hpos hneg hsum hf0
    apply hsum
    rw [hpos, hneg, hf0, zero_smul, zero_add, zero_sub, add_neg_cancel]
  have hg_ev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), g ε ≠ 0 := by
    have h1 : HasDerivAt (fun ε : ℝ ↦ NormedSpace.exp (ε • x)) x 0 := by
      simpa [NormedSpace.exp_zero] using hasDerivAt_exp_smul_const (𝕂 := ℝ) x 0
    have h2 : HasDerivAt (fun ε : ℝ ↦ NormedSpace.exp (-(ε • x))) (-x) 0 := by
      simpa [NormedSpace.exp_zero, smul_neg] using hasDerivAt_exp_smul_const (𝕂 := ℝ) (-x) 0
    have ht1 : Tendsto (fun ε : ℝ ↦ ε⁻¹ • (NormedSpace.exp (ε • x) - 1))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 x) := by
      simpa [NormedSpace.exp_zero] using HasDerivAt.tendsto_slope_zero_right h1
    have ht2 : Tendsto (fun ε : ℝ ↦ ε⁻¹ • (NormedSpace.exp (-(ε • x)) - 1))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (-x)) := by
      simpa [NormedSpace.exp_zero] using HasDerivAt.tendsto_slope_zero_right h2
    have h2x_ne : x - -x ≠ 0 := by
      rw [sub_neg_eq_add, ← two_smul ℝ x]; exact smul_ne_zero two_ne_zero hx0
    have hne_gt := (ht1.sub ht2).eventually_ne h2x_ne
    filter_upwards [hexp.filter_mono nhdsWithin_le_nhds,
      hexp_neg.filter_mono nhdsWithin_le_nhds, hne_gt]
      with ε hpos hneg hdiff hg0
    apply hdiff
    rw [Complex.coe_smul] at hpos hneg
    rw [hpos, hneg, hg0, zero_smul, add_zero, sub_zero, sub_self]
  have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      (f ε ≠ 0 ∧ g ε ≠ 0) ∧
        ‖((ε : ℂ) • x : V)‖ < r' ∧
        NormedSpace.exp ((ε : ℂ) • x) = f ε • (1 : V) + g ε • x ∧
        NormedSpace.exp (-((ε : ℂ) • x)) = f ε • (1 : V) - g ε • x := by
    filter_upwards [hf_ev.filter_mono nhdsWithin_le_nhds, hg_ev,
      hnorm.filter_mono nhdsWithin_le_nhds, hexp.filter_mono nhdsWithin_le_nhds,
      hexp_neg.filter_mono nhdsWithin_le_nhds] with ε hf0 hg0 hnr hp hn
    exact ⟨⟨hf0, hg0⟩, hnr, hp, hn⟩
  obtain ⟨ε, ⟨hf0, hg0⟩, hε_norm, hε_pos, hε_neg⟩ := hev.exists
  have haS : a ∈ S := by rw [mem_frakSCapSubmodule]; exact ha
  have hu_plus : (f ε • (1 : V) - g ε • x) * a * (f ε • (1 : V) + g ε • x) ∈ S := by
    rw [mem_frakSCapSubmodule, ← hε_neg, ← hε_pos]; exact hconj ((ε : ℂ) • x) hε_norm
  have hu_minus : (f ε • (1 : V) + g ε • x) * a * (f ε • (1 : V) - g ε • x) ∈ S := by
    rw [mem_frakSCapSubmodule, ← hε_neg, ← hε_pos]
    simpa using hconj (-((ε : ℂ) • x)) (by simpa using hε_norm)
  have hexpand : ∀ c d : ℂ,
      (c • (1 : V) - d • x) * a * (c • (1 : V) + d • x) =
        (c * c) • a + (c * d) • (a * x - x * a) - (d * d) • (x * a * x) := fun c d ↦ by
    simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; module
  have hexpand_minus :
      (f ε • (1 : V) + g ε • x) * a * (f ε • (1 : V) - g ε • x) =
        (f ε * f ε) • a - (f ε * g ε) • (a * x - x * a) - (g ε * g ε) • (x * a * x) := by
    simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; module
  have hxax_scaled : (2 * (g ε * g ε)) • (x * a * x) ∈ S := by
    have hmem := S.sub_mem (S.smul_mem (2 * (f ε * f ε)) haS)
      (S.add_mem hu_plus hu_minus)
    rwa [hexpand (f ε) (g ε), hexpand_minus, show (2 * (f ε * f ε)) • a -
      (((f ε * f ε) • a + (f ε * g ε) • (a * x - x * a) - (g ε * g ε) • (x * a * x)) +
        ((f ε * f ε) • a - (f ε * g ε) • (a * x - x * a) - (g ε * g ε) • (x * a * x))) =
      (2 * (g ε * g ε)) • (x * a * x) by module] at hmem
  have hcomm_scaled : (2 * (f ε * g ε)) • (x * a - a * x) ∈ S := by
    have hmem := S.sub_mem hu_minus hu_plus
    rwa [hexpand_minus, hexpand (f ε) (g ε), show
      ((f ε * f ε) • a - (f ε * g ε) • (a * x - x * a) - (g ε * g ε) • (x * a * x)) -
        ((f ε * f ε) • a + (f ε * g ε) • (a * x - x * a) - (g ε * g ε) • (x * a * x)) =
      (2 * (f ε * g ε)) • (x * a - a * x) by module] at hmem
  have hg_ne : (2 : ℂ) * (g ε * g ε) ≠ 0 := mul_ne_zero two_ne_zero (mul_ne_zero hg0 hg0)
  have hfg_ne : (2 : ℂ) * (f ε * g ε) ≠ 0 := mul_ne_zero two_ne_zero (mul_ne_zero hf0 hg0)
  have hxax_mem : x * a * x ∈ S := by
    have h := S.smul_mem (2 * (g ε * g ε))⁻¹ hxax_scaled
    rwa [smul_smul, inv_mul_cancel₀ hg_ne, one_smul] at h
  have hcomm_mem : x * a - a * x ∈ S := by
    have h := S.smul_mem (2 * (f ε * g ε))⁻¹ hcomm_scaled
    rwa [smul_smul, inv_mul_cancel₀ hfg_ne, one_smul] at h
  exact ⟨by rwa [← mem_frakSCapSubmodule], by rwa [← mem_frakSCapSubmodule]⟩

/-- For a square-zero element `x ^ 2 = 0`, `exp ((ε : ℂ) • x) = 1 + (ε : ℂ) • x`. -/
theorem exp_smul_of_sq_eq_zero [CompleteSpace V] {x : V} (hx : x ^ 2 = 0) (ε : ℝ) :
    NormedSpace.exp ((ε : ℂ) • x) = 1 + (ε : ℂ) • x := by
  have hsum := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((ε : ℂ) • x)
  have hvanish : ∀ n : ℕ, n ∉ ({0, 1} : Finset ℕ) →
      (Nat.factorial n : ℂ)⁻¹ • (((ε : ℂ) • x) ^ n) = 0 := fun n hn ↦ by
    have h2 : 2 ≤ n := by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn; omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h2
    have hxpow : x ^ (2 + k) = 0 := by rw [pow_add, hx, zero_mul]
    simp [smul_pow, hxpow]
  rw [hsum.unique (hasSum_sum_of_ne_finset_zero hvanish), Finset.sum_pair zero_ne_one]
  simp

/-- For an involution `x ^ 2 = 1`, `exp ((ε : ℂ) • x) = cosh ε • 1 + sinh ε • x`. -/
theorem exp_smul_of_sq_eq_one [CompleteSpace V] {x : V} (hx : x ^ 2 = 1) (ε : ℝ) :
    NormedSpace.exp ((ε : ℂ) • x) = Complex.cosh ε • 1 + Complex.sinh ε • x := by
  have hc_pos : HasSum (fun n : ℕ ↦ (Nat.factorial n : ℂ)⁻¹ * (ε : ℂ) ^ n) (Complex.exp ε) := by
    simpa [Complex.exp_eq_exp_ℂ, smul_eq_mul] using
      NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (ε : ℂ)
  have hc_neg : HasSum (fun n : ℕ ↦ (Nat.factorial n : ℂ)⁻¹ * (-(ε : ℂ)) ^ n)
      (Complex.exp (-ε)) := by
    simpa [Complex.exp_eq_exp_ℂ, smul_eq_mul] using
      NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (-(ε : ℂ))
  have hcosh : HasSum (fun n : ℕ ↦ ((2⁻¹ : ℂ) * ((Nat.factorial n : ℂ)⁻¹ * (ε : ℂ) ^ n +
      (Nat.factorial n : ℂ)⁻¹ * (-(ε : ℂ)) ^ n)) • (1 : V)) (Complex.cosh ε • (1 : V)) := by
    have heq : (2⁻¹ : ℂ) * (Complex.exp ε + Complex.exp (-ε)) = Complex.cosh ε := by
      rw [← Complex.two_cosh, ← mul_assoc, inv_mul_cancel₀ two_ne_zero, one_mul]
    simpa [heq] using ((hc_pos.add hc_neg).const_smul (2⁻¹ : ℂ)).smul_const (1 : V)
  have hsinh : HasSum (fun n : ℕ ↦ ((2⁻¹ : ℂ) * ((Nat.factorial n : ℂ)⁻¹ * (ε : ℂ) ^ n -
      (Nat.factorial n : ℂ)⁻¹ * (-(ε : ℂ)) ^ n)) • x) (Complex.sinh ε • x) := by
    have heq : (2⁻¹ : ℂ) * (Complex.exp ε - Complex.exp (-ε)) = Complex.sinh ε := by
      rw [← Complex.two_sinh, ← mul_assoc, inv_mul_cancel₀ two_ne_zero, one_mul]
    simpa [heq] using ((hc_pos.sub hc_neg).const_smul (2⁻¹ : ℂ)).smul_const x
  refine (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((ε : ℂ) • x)).unique
    ((hcosh.add hsinh).congr_fun fun n ↦ ?_)
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hpow : x ^ (k + k) = 1 := by rw [← two_mul, pow_mul, hx, one_pow]
    have hzero2 : (2⁻¹ : ℂ) * ((Nat.factorial (k + k) : ℂ)⁻¹ * (ε : ℂ) ^ (k + k) -
        (Nat.factorial (k + k) : ℂ)⁻¹ * (-(ε : ℂ)) ^ (k + k)) = 0 := by
      rw [Even.neg_pow ⟨k, rfl⟩]; ring
    have hcoeff : (2⁻¹ : ℂ) * ((Nat.factorial (k + k) : ℂ)⁻¹ * (ε : ℂ) ^ (k + k) +
        (Nat.factorial (k + k) : ℂ)⁻¹ * (-(ε : ℂ)) ^ (k + k)) =
        (Nat.factorial (k + k) : ℂ)⁻¹ * (ε : ℂ) ^ (k + k) := by
      rw [Even.neg_pow ⟨k, rfl⟩]; ring
    rw [smul_pow, hpow, smul_smul, hzero2, zero_smul, add_zero, hcoeff]
  · have hpow : x ^ (2 * k + 1) = x := by rw [pow_add, pow_mul, hx, one_pow, one_mul, pow_one]
    have hzero1 : (2⁻¹ : ℂ) * ((Nat.factorial (2 * k + 1) : ℂ)⁻¹ * (ε : ℂ) ^ (2 * k + 1) +
        (Nat.factorial (2 * k + 1) : ℂ)⁻¹ * (-(ε : ℂ)) ^ (2 * k + 1)) = 0 := by
      rw [Odd.neg_pow ⟨k, rfl⟩]; ring
    have hcoeff : (2⁻¹ : ℂ) * ((Nat.factorial (2 * k + 1) : ℂ)⁻¹ * (ε : ℂ) ^ (2 * k + 1) -
        (Nat.factorial (2 * k + 1) : ℂ)⁻¹ * (-(ε : ℂ)) ^ (2 * k + 1)) =
        (Nat.factorial (2 * k + 1) : ℂ)⁻¹ * (ε : ℂ) ^ (2 * k + 1) := by
      rw [Odd.neg_pow ⟨k, rfl⟩]; ring
    rw [smul_pow, hpow, smul_smul, hzero1, zero_smul, zero_add, hcoeff]

/-- Square-zero closure of `frakSCap φ z`: if `x ^ 2 = 0` and `a ∈ frakSCap φ z`, then
`x * a * x ∈ frakSCap φ z` and `x * a - a * x ∈ frakSCap φ z`. -/
theorem mul_mem_and_sub_mem_frakSCap_of_sq_eq_zero [CompleteSpace V] (φ : V →L[ℂ] Y)
    {z a x : V} (hx : x ^ 2 = 0) (ha : a ∈ frakSCap φ z) :
    x * a * x ∈ frakSCap φ z ∧ x * a - a * x ∈ frakSCap φ z :=
  mul_mem_and_commutator_mem_frakSCap_of_exp_even_odd φ
    (f := fun _ ↦ 1) (g := fun ε : ℝ ↦ (ε : ℂ)) (fun _ ↦ rfl) (fun ε ↦ by simp)
    (Filter.Eventually.of_forall fun ε ↦ by rw [exp_smul_of_sq_eq_zero hx ε]; simp) ha

/-- Involutive closure of `frakSCap φ z`: if `x ^ 2 = 1` and `a ∈ frakSCap φ z`, then
`x * a * x ∈ frakSCap φ z` and `x * a - a * x ∈ frakSCap φ z`. -/
theorem mul_mem_and_sub_mem_frakSCap_of_sq_eq_one [CompleteSpace V] (φ : V →L[ℂ] Y)
    {z a x : V} (hx : x ^ 2 = 1) (ha : a ∈ frakSCap φ z) :
    x * a * x ∈ frakSCap φ z ∧ x * a - a * x ∈ frakSCap φ z :=
  mul_mem_and_commutator_mem_frakSCap_of_exp_even_odd φ
    (f := fun ε : ℝ ↦ Complex.cosh ε) (g := fun ε : ℝ ↦ Complex.sinh ε)
    (fun ε ↦ by simp [Complex.cosh_neg]) (fun ε ↦ by simp [Complex.sinh_neg])
    (Filter.Eventually.of_forall fun ε ↦ exp_smul_of_sq_eq_one hx ε) ha

end LocalClosure

/-! ### Rank-One Operators and Classification in Finite Dimensions -/

section RankOneProperties

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]

private lemma inner_self_of_unit {x : X} (hx : ‖x‖ = 1) : inner ℂ x x = 1 := by
  rw [inner_self_eq_norm_sq_to_K, hx]; simp

private lemma exists_unit_normalize {x : X} (hx : x ≠ 0) :
    ∃ u : X, ‖u‖ = 1 ∧ inner ℂ u u = 1 ∧ x = (‖x‖ : ℂ) • u ∧
      ∀ W : Submodule ℂ X, x ∈ W ↔ u ∈ W := by
  have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  let u : X := ((‖x‖⁻¹ : ℝ) : ℂ) • x
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hxn]
  have hxeq : x = (‖x‖ : ℂ) • u := by simp [u, smul_smul, mul_inv_cancel₀ hxn]
  exact ⟨u, hu, inner_self_of_unit hu, hxeq, fun W ↦
    ⟨fun hW ↦ W.smul_mem _ hW, fun huW ↦ hxeq ▸ W.smul_mem _ huW⟩⟩

/-- Continuous rank-one operator `E_{xy} : u ↦ ⟪y, u⟫_ℂ • x` on a complex inner product space. -/
abbrev rankOneOp (x y : X) : X →L[ℂ] X :=
  InnerProductSpace.rankOne ℂ x y

theorem rankOneOp_def (x y : X) : rankOneOp x y = InnerProductSpace.rankOne ℂ x y := rfl

theorem rankOneOp_apply (x y u : X) : rankOneOp x y u = inner ℂ y u • x :=
  InnerProductSpace.rankOne_apply x y u

/-- Composition identity `E_{xy} * E_{yz} = E_{xz}` for a unit vector `y`. -/
theorem rankOneOp_mul_rankOneOp {x y z : X} (hy : ‖y‖ = 1) :
    rankOneOp x y * rankOneOp y z = rankOneOp x z := by
  rw [ContinuousLinearMap.mul_def, rankOneOp_def, InnerProductSpace.rankOne_comp_rankOne,
    inner_self_of_unit hy, one_smul]

/-- Idempotence `E_{xx} ^ 2 = E_{xx}` for a unit vector `x`. -/
theorem rankOneOp_sq_self {x : X} (hx : ‖x‖ = 1) :
    rankOneOp x x ^ 2 = rankOneOp x x := by
  rw [sq, rankOneOp_mul_rankOneOp hx]

/-- Orthogonality characterization `⟪x, z⟫_ℂ = 0 ↔ E_{yz} * E_{xy} = 0` for a unit vector `y`. -/
theorem inner_eq_zero_iff_rankOneOp_mul_eq_zero {x y z : X} (hy : ‖y‖ = 1) :
    inner ℂ x z = 0 ↔ rankOneOp y z * rankOneOp x y = 0 := by
  have hy_ne : y ≠ 0 := fun h ↦ by simp [h] at hy
  have hE_ne : rankOneOp y y ≠ 0 := InnerProductSpace.rankOne_ne_zero hy_ne hy_ne
  rw [ContinuousLinearMap.mul_def, rankOneOp_def, InnerProductSpace.rankOne_comp_rankOne,
    smul_eq_zero, or_iff_left hE_ne, inner_eq_zero_symm]

/-- Nilpotence `E_{xy} ^ 2 = 0` whenever `x` and `y` are orthogonal. -/
theorem rankOneOp_sq_eq_zero_of_ortho {x y : X} (hxy : inner ℂ x y = 0) :
    rankOneOp x y ^ 2 = 0 := by
  rw [sq, ContinuousLinearMap.mul_def, rankOneOp_def, InnerProductSpace.rankOne_comp_rankOne,
    inner_eq_zero_symm.mp hxy, zero_smul]

/-- Sandwiching any bounded operator `A` between `E_{xy}` yields `⟪y, A x⟫_ℂ • E_{xy}`. -/
theorem rankOneOp_mul_op_mul_rankOneOp (A : X →L[ℂ] X) (x y : X) :
    rankOneOp x y * A * rankOneOp x y = inner ℂ y (A x) • rankOneOp x y := by
  rw [mul_assoc, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, rankOneOp_def,
    InnerProductSpace.comp_rankOne, InnerProductSpace.rankOne_comp_rankOne]

/-- Vanishing of `E_{xy} * A * E_{xy}` for unit vectors `x, y` is equivalent to `⟪A x, y⟫_ℂ = 0`. -/
theorem rankOneOp_mul_op_mul_rankOneOp_eq_zero_iff (A : X →L[ℂ] X) {x y : X}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    rankOneOp x y * A * rankOneOp x y = 0 ↔ inner ℂ (A x) y = 0 := by
  have hx_ne : x ≠ 0 := fun h ↦ by simp [h] at hx
  have hy_ne : y ≠ 0 := fun h ↦ by simp [h] at hy
  rw [rankOneOp_mul_op_mul_rankOneOp, smul_eq_zero,
    or_iff_left (InnerProductSpace.rankOne_ne_zero hx_ne hy_ne), inner_eq_zero_symm]

/-- A bounded operator `A` vanishes if and only if `⟪y, A x⟫_ℂ = 0` for all unit vectors `x, y`. -/
theorem forall_unit_inner_apply_eq_zero_iff (A : X →L[ℂ] X) :
    (∀ x y : X, ‖x‖ = 1 → ‖y‖ = 1 → inner ℂ y (A x) = 0) ↔ A = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  ext x
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨u₁, hu₁, -, hx_eq, -⟩ := exists_unit_normalize hx
  have hAu₁ : A u₁ = 0 := by
    by_contra hne
    obtain ⟨y₁, hy₁, hy₁_self, hscale, -⟩ := exists_unit_normalize hne
    have hzero := h u₁ y₁ hu₁ hy₁
    rw [hscale, inner_smul_right, hy₁_self, mul_one] at hzero
    exact norm_ne_zero_iff.mpr hne (Complex.ofReal_eq_zero.mp hzero)
  rw [hx_eq, map_smul, hAu₁, smul_zero, zero_apply]

/-- A bounded operator `A` is a scalar multiple of the identity if and only if `⟪y, A x⟫_ℂ = 0`
for all orthogonal pairs of unit vectors `x, y`. -/
theorem forall_unit_ortho_inner_apply_eq_zero_iff (A : X →L[ℂ] X) :
    (∀ x y : X, ‖x‖ = 1 → ‖y‖ = 1 → inner ℂ x y = 0 → inner ℂ y (A x) = 0) ↔
      ∃ c : ℂ, A = c • 1 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hunit : ∀ x : X, ‖x‖ = 1 → A x = inner ℂ x (A x) • x := by
      intro x hx
      let w : X := A x - inner ℂ x (A x) • x
      suffices hw : w = 0 from sub_eq_zero.mp hw
      by_contra hw_ne
      obtain ⟨y, hy, hy_self, hw_eq, -⟩ := exists_unit_normalize hw_ne
      have hwn_ne : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw_ne)
      have hxw : inner ℂ x w = 0 := by
        rw [inner_sub_right, inner_smul_right, inner_self_of_unit hx, mul_one, sub_self]
      have hxy : inner ℂ x y = 0 := by
        rw [hw_eq, inner_smul_right] at hxw
        exact (mul_eq_zero.mp hxw).resolve_left hwn_ne
      have hyAx := h x y hx hy hxy
      have hdecomp : A x = inner ℂ x (A x) • x + w := by simp [w]
      rw [hdecomp, inner_add_right, inner_smul_right, inner_eq_zero_symm.mp hxy, mul_zero,
        zero_add, hw_eq, inner_smul_right, hy_self, mul_one] at hyAx
      exact hwn_ne hyAx
    have hall : ∀ v : X, ∃ c : ℂ, A v = c • v := fun v ↦ by
      by_cases hv : v = 0
      · exact ⟨0, by simp [hv]⟩
      obtain ⟨u, hu, -, hv_eq, -⟩ := exists_unit_normalize hv
      have hAv : A v = inner ℂ u (A u) • v := by
        have h1 : A v = (‖v‖ : ℂ) • A u := by conv_lhs => rw [hv_eq]; rw [map_smul]
        have h2 : (‖v‖ : ℂ) • A u = (‖v‖ : ℂ) • (inner ℂ u (A u) • u) :=
          congrArg ((‖v‖ : ℂ) • ·) (hunit u hu)
        rw [h1, h2, smul_comm, ← hv_eq]
      exact ⟨inner ℂ u (A u), hAv⟩
    by_cases hex : ∃ v₀ : X, v₀ ≠ 0
    · obtain ⟨v₀, hv₀⟩ := hex
      obtain ⟨u₀, hu₀, hu₀_self, -, -⟩ := exists_unit_normalize hv₀
      let c₀ : ℂ := inner ℂ u₀ (A u₀)
      have hAu₀ : A u₀ = c₀ • u₀ := hunit u₀ hu₀
      refine ⟨c₀, ?_⟩
      ext v
      let w : X := v - inner ℂ u₀ v • u₀
      have hu₀w : inner ℂ u₀ w = 0 := by
        rw [inner_sub_right, inner_smul_right, hu₀_self, mul_one, sub_self]
      have hAw : A w = c₀ • w := by
        by_cases hw : w = 0
        · simp [hw]
        obtain ⟨cw, hcw⟩ := hall w
        obtain ⟨c₁, hc₁⟩ := hall (u₀ + w)
        have hlin : (c₀ - c₁) • u₀ + (cw - c₁) • w = 0 := by
          have hsum : c₁ • (u₀ + w) = c₀ • u₀ + cw • w := by rw [← hc₁, map_add, hAu₀, hcw]
          calc
            (c₀ - c₁) • u₀ + (cw - c₁) • w = (c₀ • u₀ + cw • w) - c₁ • (u₀ + w) := by module
            _ = 0 := sub_eq_zero.mpr hsum.symm
        have hc₀ : c₀ = c₁ := by
          have h0 := congrArg (inner ℂ u₀) hlin
          rw [inner_add_right, inner_smul_right, inner_smul_right, hu₀_self, hu₀w,
            mul_one, mul_zero, add_zero, inner_zero_right] at h0
          exact sub_eq_zero.mp h0
        have hcw' : cw = c₁ := sub_eq_zero.mp <| (mul_eq_zero.mp (by
          simpa [inner_add_right, inner_smul_right, inner_eq_zero_symm.mp hu₀w] using
            congrArg (inner ℂ w) hlin)).resolve_right (inner_self_ne_zero.mpr hw)
        rw [hcw, hcw', hc₀]
      have hv_eq : v = inner ℂ u₀ v • u₀ + w := by simp [w]
      change A v = c₀ • v
      conv_lhs => rw [hv_eq]
      rw [map_add, map_smul, hAu₀, hAw, smul_comm, ← smul_add, ← hv_eq]
    · push Not at hex
      exact ⟨0, by ext v; simp [hex v]⟩
  · rintro ⟨c, rfl⟩ x y _ _ hxy
    simp [inner_smul_right, inner_eq_zero_symm.mp hxy]

/-- The diagonal rank-one projections along any finite orthonormal basis sum to `1`. -/
theorem sum_rankOneOp_orthonormalBasis {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ X) :
    ∑ i : ι, rankOneOp (b i) (b i) = 1 :=
  b.sum_rankOne_eq_id

/-- On `EuclideanSpace ℂ (Fin n)`, the rank-one projections along an orthonormal basis sum to
`1`. -/
theorem sum_rankOneOp_euclideanBasis {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))) :
    ∑ i : Fin n, rankOneOp (b i) (b i) = 1 :=
  b.sum_rankOne_eq_id

private lemma exists_swap_involution [CompleteSpace X] {x y : X}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : inner ℂ x y = 0) :
    ∃ T : X →L[ℂ] X, T ^ 2 = 1 ∧ T * rankOneOp x y * T = rankOneOp y x := by
  let T : X →L[ℂ] X := 1 - rankOneOp (x - y) (x - y)
  have hxx := inner_self_of_unit hx
  have hyy := inner_self_of_unit hy
  have hyx : inner ℂ y x = 0 := inner_eq_zero_symm.mp hxy
  have hdd : inner ℂ (x - y) (x - y) = 2 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, hxx, hyy, hxy, hyx]; norm_num
  have hT_sq : T ^ 2 = 1 := by
    dsimp [T]
    rw [sq, sub_mul, one_mul, mul_sub, mul_one, ContinuousLinearMap.mul_def, rankOneOp_def,
      InnerProductSpace.rankOne_comp_rankOne, hdd]
    module
  have hTx : T x = y := by
    have hdx : inner ℂ (x - y) x = 1 := by rw [inner_sub_left, hxx, hyx, sub_zero]
    calc
      T x = x - rankOneOp (x - y) (x - y) x := rfl
      _ = x - inner ℂ (x - y) x • (x - y) := by rw [rankOneOp_apply]
      _ = y := by rw [hdx, one_smul, sub_sub_cancel]
  have hTy : T y = x := by
    have hdy : inner ℂ (x - y) y = -1 := by rw [inner_sub_left, hxy, hyy, zero_sub]
    calc
      T y = y - rankOneOp (x - y) (x - y) y := rfl
      _ = y - inner ℂ (x - y) y • (x - y) := by rw [rankOneOp_apply]
      _ = x := by rw [hdy, neg_one_smul, sub_neg_eq_add, add_sub_cancel]
  have hT_adj : ContinuousLinearMap.adjoint T = T := by
    dsimp [T]
    rw [map_sub, ContinuousLinearMap.adjoint_one, rankOneOp_def, InnerProductSpace.adjoint_rankOne]
  refine ⟨T, hT_sq, ?_⟩
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, rankOneOp_def,
    InnerProductSpace.comp_rankOne, InnerProductSpace.rankOne_comp, hT_adj, hTx, hTy]

end RankOneProperties

section FiniteDimClassification

/-- Any `ℂ`-submodule `S` of `End(ℂ^n)` (`n ≥ 2`) containing `1`, a pair `E_{xy}, E_{yx}` for
orthonormal `x, y`, and closed under commutators with `E_{vw}` for orthogonal `v, w` equals `⊤`. -/
theorem eq_top_of_mem_one_rankOneOp_commutator {n : ℕ} (hn : 2 ≤ n)
    (S : Submodule ℂ (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)))
    (h1 : (1 : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) ∈ S)
    (h2 : ∃ x y : EuclideanSpace ℂ (Fin n),
      ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ inner ℂ x y = 0 ∧ rankOneOp x y ∈ S ∧ rankOneOp y x ∈ S)
    (h3 : ∀ A ∈ S, ∀ v w : EuclideanSpace ℂ (Fin n),
      inner ℂ v w = 0 → A * rankOneOp v w - rankOneOp v w * A ∈ S) :
    S = ⊤ := by
  classical
  obtain ⟨x, y, hx, hy, hxy, hExy, hEyx⟩ := h2
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by simpa [i₀, i₁] using congrArg Fin.val h
  let v : Fin n → EuclideanSpace ℂ (Fin n) := fun i ↦
    if i = i₀ then x else if i = i₁ then y else 0
  let s : Set (Fin n) := {i₀, i₁}
  have hv_ortho : Orthonormal ℂ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    simp only [Set.domRestrict_apply, Subtype.mk.injEq, s, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb ⊢
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · simp [v, hx]
    · simp [v, hi₀₁, hi₀₁.symm, hxy]
    · simp [v, hi₀₁.symm, inner_eq_zero_symm.mp hxy]
    · simp [v, hi₀₁.symm, hy]
  obtain ⟨e, he⟩ := hv_ortho.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have he0 : e i₀ = x := by simpa [v] using he i₀ (by simp [s])
  have he1 : e i₁ = y := by simpa [v, hi₀₁.symm] using he i₁ (by simp [s])
  have hEmul_eq : ∀ i j l : Fin n,
      rankOneOp (e i) (e j) * rankOneOp (e j) (e l) = rankOneOp (e i) (e l) := fun i j l ↦
    rankOneOp_mul_rankOneOp (e.orthonormal.1 j)
  have hEmul_ne : ∀ {j k : Fin n}, j ≠ k → ∀ i l : Fin n,
      rankOneOp (e i) (e j) * rankOneOp (e k) (e l) = 0 := fun hjk i l ↦ by
    rw [ContinuousLinearMap.mul_def, rankOneOp_def, InnerProductSpace.rankOne_comp_rankOne,
      e.orthonormal.2 hjk, zero_smul]
  have hE01 : rankOneOp (e i₀) (e i₁) ∈ S := by rwa [he0, he1]
  have hE10 : rankOneOp (e i₁) (e i₀) ∈ S := by rwa [he0, he1]
  have hE0l : ∀ l : Fin n, l ≠ i₀ → rankOneOp (e i₀) (e l) ∈ S := fun l hl0 ↦ by
    by_cases hl1 : l = i₁
    · exact hl1 ▸ hE01
    have hc := h3 _ hE01 (e i₁) (e l) (e.orthonormal.2 (Ne.symm hl1))
    rwa [hEmul_eq, hEmul_ne hl0, sub_zero] at hc
  have hEk1 : ∀ k : Fin n, k ≠ i₀ → k ≠ i₁ → rankOneOp (e k) (e i₁) ∈ S := fun k hk0 hk1 ↦ by
    have hc := h3 _ hE01 (e k) (e i₀) (e.orthonormal.2 hk0)
    rw [hEmul_ne hk1.symm, hEmul_eq, zero_sub] at hc
    exact S.neg_mem_iff.mp hc
  have hEk0 : ∀ k : Fin n, k ≠ i₀ → rankOneOp (e k) (e i₀) ∈ S := fun k hk0 ↦ by
    by_cases hk1 : k = i₁
    · exact hk1 ▸ hE10
    have hc := h3 _ hE10 (e k) (e i₁) (e.orthonormal.2 hk1)
    rw [hEmul_ne hk0.symm, hEmul_eq, zero_sub] at hc
    exact S.neg_mem_iff.mp hc
  have hEoff : ∀ i j : Fin n, i ≠ j → rankOneOp (e i) (e j) ∈ S := fun i j hij ↦ by
    by_cases hi : i = i₀
    · exact hi ▸ hE0l j (hi ▸ hij).symm
    by_cases hj : j = i₀
    · exact hj ▸ hEk0 i hi
    have hc := h3 _ (hEk0 i hi) (e i₀) (e j) (e.orthonormal.2 (Ne.symm hj))
    rwa [hEmul_eq, hEmul_ne hij.symm, sub_zero] at hc
  have hEdiag : ∀ i : Fin n, rankOneOp (e i) (e i) ∈ S := fun i ↦ by
    have hdiff : ∀ k : Fin n, rankOneOp (e i) (e i) - rankOneOp (e k) (e k) ∈ S := fun k ↦ by
      by_cases hik : i = k
      · subst hik; simp
      have hc := h3 _ (hEoff i k hik) (e k) (e i) (e.orthonormal.2 (Ne.symm hik))
      rwa [hEmul_eq, hEmul_eq] at hc
    have hsum : ∑ k : Fin n, (rankOneOp (e i) (e i) - rankOneOp (e k) (e k)) ∈ S :=
      S.sum_mem fun k _ ↦ hdiff k
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      sum_rankOneOp_orthonormalBasis e, ← Nat.cast_smul_eq_nsmul ℂ] at hsum
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnsmul : (n : ℂ) • rankOneOp (e i) (e i) ∈ S := by
      have h := S.add_mem hsum h1
      rwa [sub_add_cancel] at h
    have hscaled := S.smul_mem (n : ℂ)⁻¹ hnsmul
    rwa [smul_smul, inv_mul_cancel₀ hn_ne, one_smul] at hscaled
  have hEall : ∀ i j : Fin n, rankOneOp (e i) (e j) ∈ S := fun i j ↦
    if hij : i = j then hij ▸ hEdiag i else hEoff i j hij
  rw [Submodule.eq_top_iff']
  intro B
  have hB : B = ∑ i : Fin n, ∑ j : Fin n, inner ℂ (e i) (B (e j)) • rankOneOp (e i) (e j) := by
    calc
      B = (∑ i : Fin n, rankOneOp (e i) (e i)) * B * (∑ j : Fin n, rankOneOp (e j) (e j)) := by
        rw [sum_rankOneOp_orthonormalBasis e, one_mul, mul_one]
      _ = ∑ i : Fin n, ∑ j : Fin n, rankOneOp (e i) (e i) * B * rankOneOp (e j) (e j) := by
        rw [Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
      _ = ∑ i : Fin n, ∑ j : Fin n, inner ℂ (e i) (B (e j)) • rankOneOp (e i) (e j) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_assoc, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, rankOneOp_def,
          InnerProductSpace.comp_rankOne, InnerProductSpace.rankOne_comp_rankOne]
  rw [hB]
  exact S.sum_mem fun i _ ↦ S.sum_mem fun j _ ↦ S.smul_mem _ (hEall i j)

/-- Classification of `frakSCap φ Z` on `End(ℂ^n)`: for every continuous linear modifier `φ` and
every operator `Z` on `EuclideanSpace ℂ (Fin n)`, either `frakSCap φ Z = {c • 1}` or `Set.univ`. -/
theorem frakSCap_eq_scalar_or_univ {n : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (φ : (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) →L[ℂ] Y)
    (Z : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
    frakSCap φ Z = Set.range (fun c : ℂ ↦ c • 1) ∨ frakSCap φ Z = Set.univ := by
  by_cases hscal : frakSCap φ Z = Set.range (fun c : ℂ ↦ c • 1)
  · exact Or.inl hscal
  refine Or.inr ?_
  have hnot_sub : ¬ frakSCap φ Z ⊆ Set.range (fun c : ℂ ↦ c • 1) := fun hsub ↦
    hscal (Set.Subset.antisymm hsub (scalar_subset_frakSCap φ Z))
  obtain ⟨A, hA_mem, hA_not_scal⟩ := Set.not_subset.mp hnot_sub
  have hnot_forall :
      ¬ (∀ x y : EuclideanSpace ℂ (Fin n),
          ‖x‖ = 1 → ‖y‖ = 1 → inner ℂ x y = 0 → inner ℂ y (A x) = 0) :=
    fun h ↦ let ⟨c, hc⟩ := (forall_unit_ortho_inner_apply_eq_zero_iff A).mp h
      hA_not_scal ⟨c, hc.symm⟩
  push Not at hnot_forall
  obtain ⟨x, y, hx, hy, hxy, hyAx⟩ := hnot_forall
  have hortho_pair : Orthonormal ℂ ![x, y] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hx, hy, hxy, inner_eq_zero_symm.mp hxy]
  have hn : 2 ≤ n := by simpa using hortho_pair.linearIndependent.fintype_card_le_finrank
  let S := frakSCapSubmodule φ Z
  have hExy : rankOneOp x y ∈ S := by
    have hmul :=
      (mul_mem_and_sub_mem_frakSCap_of_sq_eq_zero φ (rankOneOp_sq_eq_zero_of_ortho hxy) hA_mem).1
    rw [rankOneOp_mul_op_mul_rankOneOp] at hmul
    simpa [smul_smul, inv_mul_cancel₀ hyAx] using S.smul_mem (inner ℂ y (A x))⁻¹ hmul
  have hEyx : rankOneOp y x ∈ S := by
    obtain ⟨T, hT_sq, hT_conj⟩ := exists_swap_involution hx hy hxy
    exact hT_conj ▸ (mul_mem_and_sub_mem_frakSCap_of_sq_eq_one φ hT_sq hExy).1
  have hcomm : ∀ B ∈ S, ∀ v w : EuclideanSpace ℂ (Fin n),
      inner ℂ v w = 0 → B * rankOneOp v w - rankOneOp v w * B ∈ S := fun B hB v w hvw ↦ by
    simpa [neg_sub] using S.neg_mem
      ((mul_mem_and_sub_mem_frakSCap_of_sq_eq_zero φ (rankOneOp_sq_eq_zero_of_ortho hvw) hB).2)
  have htop : frakSCapSubmodule φ Z = ⊤ := eq_top_of_mem_one_rankOneOp_commutator hn S
    (scalar_subset_frakSCap φ Z ⟨1, one_smul ℂ 1⟩) ⟨x, y, hx, hy, hxy, hExy, hEyx⟩ hcomm
  rw [← coe_frakSCapSubmodule φ Z, htop]
  rfl

end FiniteDimClassification

/-! ### Unmodified Classification on Hilbert Spaces -/

section HilbertClassification

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]

private lemma exists_householder_involution {a b₀ : X} (ha : ‖a‖ = 1) (hb₀ : ‖b₀‖ = 1) :
    ∃ (ω : ℂ) (R : X →L[ℂ] X),
      ‖ω‖ = 1 ∧ R ^ 2 = 1 ∧ ContinuousLinearMap.adjoint R = R ∧ R a = ω • b₀ := by
  let α : ℂ := inner ℂ a b₀
  let ω : ℂ := if α = 0 then 1 else starRingEnd ℂ α / (‖α‖ : ℂ)
  have hω_norm : ‖ω‖ = 1 := by by_cases hα : α = 0 <;> simp [ω, hα]
  let b : X := ω • b₀
  have hb : ‖b‖ = 1 := by simp [b, norm_smul, hω_norm, hb₀]
  have hab_symm : inner ℂ a b = inner ℂ b a := by
    by_cases hα : α = 0
    · have hα0 : inner ℂ a b₀ = 0 := hα
      simp [b, ω, hα, hα0, inner_eq_zero_symm.mp hα0]
    · have h1 : inner ℂ a b = (starRingEnd ℂ α * α) / (‖α‖ : ℂ) := by
        simp [b, ω, hα, inner_smul_right, α, div_mul_eq_mul_div]
      rw [← inner_conj_symm b a, h1, map_div₀, map_mul, RingHomCompTriple.comp_apply,
        RingHom.id_apply, Complex.conj_ofReal, mul_comm α]
  by_cases hab : a = b
  · exact ⟨ω, 1, hω_norm, one_pow 2, ContinuousLinearMap.adjoint_one, by simp [hab, b]⟩
  let d : X := a - b
  have hdd_ne : inner ℂ d d ≠ 0 := inner_self_ne_zero.mpr (sub_ne_zero.mpr hab)
  let R : X →L[ℂ] X := 1 - (2 / inner ℂ d d) • rankOneOp d d
  have hdd_eq : inner ℂ d d = 2 * (1 - inner ℂ b a) := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_self_of_unit ha,
      inner_self_of_unit hb, hab_symm]; ring
  have hda_eq : 2 * inner ℂ d a = inner ℂ d d := by
    rw [hdd_eq, inner_sub_left, inner_self_of_unit ha]
  have hR_sq : R ^ 2 = 1 := by
    dsimp [R]
    have hscalar : 2 / inner ℂ d d * (2 / inner ℂ d d) * inner ℂ d d = 2 * (2 / inner ℂ d d) := by
      field_simp [hdd_ne]
    rw [sq, sub_mul, one_mul, mul_sub, mul_one, smul_mul_assoc, mul_smul_comm,
      ContinuousLinearMap.mul_def, rankOneOp_def, InnerProductSpace.rankOne_comp_rankOne,
      smul_smul, smul_smul, hscalar]
    module
  have hR_adj : ContinuousLinearMap.adjoint R = R := by
    dsimp [R]
    rw [map_sub, ContinuousLinearMap.adjoint_one, ContinuousLinearMap.adjoint.map_smulₛₗ,
      rankOneOp_def, InnerProductSpace.adjoint_rankOne]
    have hc : (starRingEnd ℂ) (2 / inner ℂ d d) = 2 / inner ℂ d d := by
      rw [map_div₀, map_ofNat, inner_conj_symm]
    rw [hc]
  have hRa : R a = b := by
    have hcoeff : (2 / inner ℂ d d) * inner ℂ d a = 1 := by
      rw [div_mul_eq_mul_div, hda_eq, div_self hdd_ne]
    calc
      R a = a - ((2 / inner ℂ d d) * inner ℂ d a) • d := by simp [R, smul_smul]
      _ = b := by rw [hcoeff, one_smul]; simp [d]
  exact ⟨ω, R, hω_norm, hR_sq, hR_adj, hRa⟩

/-- On any complex Hilbert space `X`, a subspace `V` of `X →L[ℂ] X` containing `E_{ee'}, E_{e'e}`
for some orthonormal `e, e'`, closed under commutators with orthonormal `E_{vw}`, and closed under
conjugation by involutions `T ^ 2 = 1` violates invariance of every non-trivial subspace `W`. -/
theorem exists_not_mapsTo_of_rankOneOp_commutator_involution
    (V : Submodule ℂ (X →L[ℂ] X))
    (h1 : ∃ e e' : X, ‖e‖ = 1 ∧ ‖e'‖ = 1 ∧ inner ℂ e e' = 0 ∧
      rankOneOp e e' ∈ V ∧ rankOneOp e' e ∈ V)
    (h2 : ∀ A ∈ V, ∀ v w : X, ‖v‖ = 1 → ‖w‖ = 1 → inner ℂ v w = 0 →
      A * rankOneOp v w - rankOneOp v w * A ∈ V)
    (h3 : ∀ A ∈ V, ∀ T : X →L[ℂ] X, T ^ 2 = 1 → T * A * T ∈ V)
    {W : Submodule ℂ X} (hW_bot : W ≠ ⊥) (hW_top : W ≠ ⊤) :
    ∃ A ∈ V, ¬ Set.MapsTo A W W := by
  obtain ⟨e, e', he, he', -, hEee', -⟩ := h1
  obtain ⟨w₀, hw₀W, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_bot
  obtain ⟨y₀, hy₀_norm, hy₀_self, -, hy₀_mem⟩ := exists_unit_normalize hw₀_ne
  have hy₀W : y₀ ∈ W := (hy₀_mem W).mp hw₀W
  obtain ⟨v₀, hv₀_notW⟩ : ∃ v : X, v ∉ W := by
    by_contra! hall; exact hW_top (Submodule.eq_top_iff'.mpr hall)
  let z' : X := v₀ - inner ℂ y₀ v₀ • y₀
  have hz'_notW : z' ∉ W := fun hzW ↦ hv₀_notW <| by
    simpa [z'] using W.add_mem hzW (W.smul_mem (inner ℂ y₀ v₀) hy₀W)
  obtain ⟨z₀, hz₀_norm, -, -, hz₀_mem⟩ :=
    exists_unit_normalize (fun h ↦ hz'_notW (h ▸ W.zero_mem) : z' ≠ 0)
  have hz₀_notW : z₀ ∉ W := fun hz₀W ↦ hz'_notW ((hz₀_mem W).mpr hz₀W)
  obtain ⟨ω₁, R₁, hω₁_norm, hR₁_sq, hR₁_adj, hR₁e⟩ :=
    exists_householder_involution he hz₀_norm
  let z₁ : X := ω₁ • z₀
  have hω₁_ne : ω₁ ≠ 0 := fun h ↦ by simp [h] at hω₁_norm
  have hz₁_notW : z₁ ∉ W := fun hz₁W ↦ hz₀_notW <| by
    simpa [z₁, smul_smul, inv_mul_cancel₀ hω₁_ne] using W.smul_mem ω₁⁻¹ hz₁W
  let e₁ : X := R₁ e'
  have he₁_self : inner ℂ e₁ e₁ = 1 := by
    rw [← ContinuousLinearMap.adjoint_inner_right, hR₁_adj,
      show R₁ (R₁ e') = (R₁ ^ 2) e' from rfl, hR₁_sq, one_apply_eq_self,
      inner_self_of_unit he']
  have he₁_norm : ‖e₁‖ = 1 := by rw [@norm_eq_sqrt_re_inner ℂ, he₁_self]; simp
  let B₁ : X →L[ℂ] X := R₁ * rankOneOp e e' * R₁
  have hB₁_mem : B₁ ∈ V := h3 _ hEee' R₁ hR₁_sq
  have hB₁_eq : B₁ = rankOneOp z₁ e₁ := by
    dsimp [B₁, e₁, z₁]
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, rankOneOp_def,
      InnerProductSpace.comp_rankOne, InnerProductSpace.rankOne_comp, hR₁_adj, hR₁e]
  by_cases hey : inner ℂ e₁ y₀ = 0
  · let B₂ : X →L[ℂ] X := B₁ * rankOneOp e₁ y₀ - rankOneOp e₁ y₀ * B₁
    refine ⟨B₂, h2 B₁ hB₁_mem e₁ y₀ he₁_norm hy₀_norm hey, fun hmaps ↦ hz₁_notW ?_⟩
    have h1' : rankOneOp e₁ y₀ y₀ = e₁ := by rw [rankOneOp_apply, hy₀_self, one_smul]
    have h2' : B₁ e₁ = z₁ := by rw [hB₁_eq, rankOneOp_apply, he₁_self, one_smul]
    have h3' : B₁ y₀ = 0 := by rw [hB₁_eq, rankOneOp_apply, hey, zero_smul]
    have hB₂y₀ : B₂ y₀ = z₁ := by
      change B₁ (rankOneOp e₁ y₀ y₀) - rankOneOp e₁ y₀ (B₁ y₀) = z₁
      rw [h1', h2', h3', map_zero, sub_zero]
    exact hB₂y₀ ▸ hmaps hy₀W
  · refine ⟨B₁, hB₁_mem, fun hmaps ↦ hz₁_notW ?_⟩
    have hmem : inner ℂ e₁ y₀ • z₁ ∈ W := by simpa [hB₁_eq, rankOneOp_apply] using hmaps hy₀W
    simpa [smul_smul, inv_mul_cancel₀ hey] using W.smul_mem (inner ℂ e₁ y₀)⁻¹ hmem

private lemma not_bounded_below_of_not_isUnit_mem_closure {Z : X →L[ℂ] X}
    (hZ_sing : ¬ IsUnit Z) (hZ_cl : Z ∈ closure {U : X →L[ℂ] X | IsUnit U}) :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ x : X, c * ‖x‖ ≤ ‖Z x‖ := by
  rintro ⟨c, hc, hlow⟩
  let c_inv : ℝ≥0 := ⟨c⁻¹, inv_nonneg.mpr hc.le⟩
  have hanti : AntilipschitzWith c_inv Z :=
    AntilipschitzWith.of_le_mul_dist fun x y ↦ by
      change dist x y ≤ c⁻¹ * dist (Z x) (Z y)
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      calc
        ‖x - y‖ = c⁻¹ * (c * ‖x - y‖) := by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
        _ ≤ c⁻¹ * ‖Z (x - y)‖ := mul_le_mul_of_nonneg_left (hlow (x - y)) (inv_nonneg.mpr hc.le)
  have hnot_dense : Z.range.topologicalClosure ≠ ⊤ := fun htop ↦
    hZ_sing <| ContinuousLinearMap.isUnit_iff_bijective.mpr <|
      (ContinuousLinearMap.bijective_iff_dense_range_and_antilipschitz Z).mpr ⟨htop, _, hanti⟩
  let K : Submodule ℂ X := Z.range.topologicalClosure
  have : CompleteSpace K := Z.range.isClosed_topologicalClosure.completeSpace_coe
  obtain ⟨y₀, hy₀K, hy₀_ne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.orthogonal_eq_bot_iff.not.mpr hnot_dense)
  obtain ⟨y, hy_norm, -, -, hy_mem⟩ := exists_unit_normalize hy₀_ne
  have hyK : y ∈ Kᗮ := (hy_mem Kᗮ).mp hy₀K
  obtain ⟨U₀, hU₀_unit, hU₀_dist⟩ := Metric.mem_closure_iff.mp hZ_cl (c / 2) (half_pos hc)
  let U : (X →L[ℂ] X)ˣ := hU₀_unit.unit
  have hU_dist : ‖(U : X →L[ℂ] X) - Z‖ < c / 2 := by
    rw [IsUnit.unit_spec hU₀_unit, ← dist_eq_norm, dist_comm]; exact hU₀_dist
  let x : X := (↑U⁻¹ : X →L[ℂ] X) y
  have hUx : (U : X →L[ℂ] X) x = y := by change ((U : X →L[ℂ] X) * ↑U⁻¹) y = y; simp
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr fun hx0 ↦ by
    have : ‖y‖ = 0 := by simp [← hUx, hx0]
    linarith [hy_norm]
  have hortho : inner ℂ ((U : X →L[ℂ] X) x) (Z x) = 0 := by
    rw [hUx]
    exact inner_eq_zero_symm.mp
      ((Submodule.mem_orthogonal K y).mp hyK (Z x) (Z.range.le_topologicalClosure ⟨x, rfl⟩))
  have hpyth : ‖(U : X →L[ℂ] X) x - Z x‖ ^ 2 = 1 + ‖Z x‖ ^ 2 := by
    have hUx_norm : ‖(U : X →L[ℂ] X) x‖ = 1 := by rw [hUx, hy_norm]
    have hsq := norm_sub_sq (𝕜 := ℂ) ((U : X →L[ℂ] X) x) (Z x)
    rwa [hortho, map_zero, mul_zero, sub_zero, hUx_norm, one_pow] at hsq
  have hgt : (c * ‖x‖) ^ 2 < ‖(U : X →L[ℂ] X) x - Z x‖ ^ 2 := by
    linarith [pow_le_pow_left₀ (by positivity) (hlow x) 2]
  have hle_half : ‖(U : X →L[ℂ] X) x - Z x‖ ≤ (c / 2) * ‖x‖ :=
    (ContinuousLinearMap.le_opNorm ((U : X →L[ℂ] X) - Z) x).trans
      (mul_le_mul_of_nonneg_right hU_dist.le hx_pos.le)
  have hlt : ‖(U : X →L[ℂ] X) x - Z x‖ ^ 2 < (c * ‖x‖) ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) hle_half 2).trans_lt (by nlinarith [mul_pos hc hx_pos])
  exact lt_irrefl _ (hgt.trans hlt)

/-- On any complex Hilbert space `X`, for every singular operator `Z` in the closure of the
invertible operators, `frakSIdCap Z` consists exclusively of scalar multiples of `1`. -/
theorem frakSIdCap_eq_scalar_of_not_isUnit {Z : X →L[ℂ] X}
    (hZ_sing : ¬ IsUnit Z) (hZ_cl : Z ∈ closure {U : X →L[ℂ] X | IsUnit U}) :
    frakSIdCap Z = Set.range (fun c : ℂ ↦ c • 1) := by
  refine Set.Subset.antisymm ?_ (opScalar_subset_frakSIdCap Z)
  by_contra hnot_sub
  obtain ⟨A₀, hA₀_mem, hA₀_not_scal⟩ := Set.not_subset.mp hnot_sub
  have hnot_forall :
      ¬ (∀ x y : X, ‖x‖ = 1 → ‖y‖ = 1 → inner ℂ x y = 0 → inner ℂ y (A₀ x) = 0) :=
    fun h ↦ let ⟨c, hc⟩ := (forall_unit_ortho_inner_apply_eq_zero_iff A₀).mp h
      hA₀_not_scal ⟨c, hc.symm⟩
  push Not at hnot_forall
  obtain ⟨e, e', he, he', hee', he'A₀e⟩ := hnot_forall
  let S₀ := frakSCapSubmodule (.id ℂ (X →L[ℂ] X)) Z
  have hE₁_Z : rankOneOp e e' ∈ frakSIdCap Z := by
    have hmul := (mul_mem_and_sub_mem_frakSCap_of_sq_eq_zero (.id ℂ (X →L[ℂ] X))
      (rankOneOp_sq_eq_zero_of_ortho hee') hA₀_mem).1
    rw [rankOneOp_mul_op_mul_rankOneOp] at hmul
    have hscaled := S₀.smul_mem (inner ℂ e' (A₀ e))⁻¹
      (by rwa [mem_frakSCapSubmodule, ← frakSIdCap_def])
    rw [smul_smul, inv_mul_cancel₀ he'A₀e, one_smul] at hscaled
    rwa [mem_frakSCapSubmodule, ← frakSIdCap_def] at hscaled
  have hE₂_Z : rankOneOp e' e ∈ frakSIdCap Z := by
    obtain ⟨T, hT_sq, hT_conj⟩ := exists_swap_involution he he' hee'
    rw [frakSIdCap_def] at hE₁_Z ⊢
    exact hT_conj ▸ (mul_mem_and_sub_mem_frakSCap_of_sq_eq_one (.id ℂ (X →L[ℂ] X)) hT_sq hE₁_Z).1
  obtain ⟨r₁, hr₁, hball₁⟩ :=
    (mem_frakSCap_iff_exists_ball (.id ℂ (X →L[ℂ] X)) Z (rankOneOp e e')).mp
      (by rwa [← frakSIdCap_def])
  obtain ⟨r₂, hr₂, hball₂⟩ :=
    (mem_frakSCap_iff_exists_ball (.id ℂ (X →L[ℂ] X)) Z (rankOneOp e' e)).mp
      (by rwa [← frakSIdCap_def])
  let r₀ : ℝ := min r₁ r₂
  have hr₀ : 0 < r₀ := lt_min hr₁ hr₂
  have hnot_bb := not_bounded_below_of_not_isUnit_mem_closure hZ_sing hZ_cl
  push Not at hnot_bb
  obtain ⟨x₀, hx₀⟩ := hnot_bb (r₀ / 4) (by positivity)
  have hx₀_ne : x₀ ≠ 0 := fun h ↦ by simp [h] at hx₀
  obtain ⟨v, hv_norm, hv_self, hx₀_eq, -⟩ := exists_unit_normalize hx₀_ne
  have hZv : ‖Z v‖ < r₀ / 4 := by
    have hpos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀_ne
    have hZx₀_eq : ‖Z x₀‖ = ‖x₀‖ * ‖Z v‖ := by
      conv_lhs => rw [hx₀_eq]
      rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    have hZx₀ : ‖x₀‖ * ‖Z v‖ < ‖x₀‖ * (r₀ / 4) := by linarith [hx₀, hZx₀_eq]
    exact lt_of_mul_lt_mul_left hZx₀ hpos.le
  obtain ⟨U₀, hU₀_unit, hU₀_dist⟩ :=
    Metric.mem_closure_iff.mp hZ_cl (r₀ / 4) (by positivity)
  let U : (X →L[ℂ] X)ˣ := hU₀_unit.unit
  have hU_dist : ‖(U : X →L[ℂ] X) - Z‖ < r₀ / 4 := by
    rw [IsUnit.unit_spec hU₀_unit, ← dist_eq_norm, dist_comm]; exact hU₀_dist
  let P : X →L[ℂ] X := 1 - rankOneOp v v
  let Q : X →L[ℂ] X := rankOneOp v v
  let Z' : X →L[ℂ] X := (U : X →L[ℂ] X) * P
  have hUv_norm : ‖(U : X →L[ℂ] X) v‖ < r₀ / 2 := by
    calc
      ‖(U : X →L[ℂ] X) v‖ = ‖((U : X →L[ℂ] X) - Z) v + Z v‖ := by simp
      _ ≤ ‖((U : X →L[ℂ] X) - Z) v‖ + ‖Z v‖ := norm_add_le _ _
      _ ≤ ‖(U : X →L[ℂ] X) - Z‖ * ‖v‖ + ‖Z v‖ :=
        add_le_add (ContinuousLinearMap.le_opNorm _ _) le_rfl
      _ < (r₀ / 4) * 1 + r₀ / 4 := by rw [hv_norm]; linarith
      _ = r₀ / 2 := by ring
  have hZ'_dist : ‖Z' - Z‖ < r₀ := by
    have hdiff : Z' - Z = ((U : X →L[ℂ] X) - Z) - rankOneOp ((U : X →L[ℂ] X) v) v := by
      dsimp [Z', P]
      rw [mul_sub, mul_one, ContinuousLinearMap.mul_def, rankOneOp_def,
        InnerProductSpace.comp_rankOne, rankOneOp_def]
      abel
    calc
      ‖Z' - Z‖ ≤ ‖(U : X →L[ℂ] X) - Z‖ + ‖rankOneOp ((U : X →L[ℂ] X) v) v‖ := by
        rw [hdiff]; exact norm_sub_le _ _
      _ = ‖(U : X →L[ℂ] X) - Z‖ + ‖(U : X →L[ℂ] X) v‖ := by
        rw [rankOneOp_def, InnerProductSpace.norm_rankOne, hv_norm, mul_one]
      _ < r₀ / 4 + r₀ / 2 := add_lt_add hU_dist hUv_norm
      _ < r₀ := by linarith
  have hQ_sq : Q ^ 2 = Q := rankOneOp_sq_self hv_norm
  have hP_sq : P ^ 2 = P := by
    dsimp [P]; rw [sq, sub_mul, one_mul, mul_sub, mul_one, ← sq, hQ_sq]; module
  have hPQ : P * Q = 0 := by dsimp [P]; rw [sub_mul, one_mul, ← sq, hQ_sq, sub_self]
  have hQP : Q * P = 0 := by dsimp [P]; rw [mul_sub, mul_one, ← sq, hQ_sq, sub_self]
  have hPQ_inv : ∀ {c : ℂ}, c ≠ 0 → (P + c • Q) * (P + c⁻¹ • Q) = 1 := fun hc ↦ by
    rw [add_mul, mul_add, mul_add, ← sq, hP_sq, mul_smul_comm, smul_mul_assoc, hPQ, hQP,
      smul_zero, smul_zero, add_zero, zero_add, smul_mul_assoc, mul_smul_comm, ← sq, hQ_sq,
      smul_smul, mul_inv_cancel₀ hc, one_smul]
    dsimp [P]; abel
  have hZ'_cl : Z' ∈ closure {W : X →L[ℂ] X | IsUnit W} := by
    rw [Metric.mem_closure_iff]
    intro δ hδ
    let t : ℝ := δ / (2 * (‖(U : X →L[ℂ] X)‖ + 1))
    have ht_pos : 0 < t := by positivity
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
    let W : X →L[ℂ] X := (U : X →L[ℂ] X) * (P + (t : ℂ) • Q)
    let Winv : X →L[ℂ] X := (P + (t : ℂ)⁻¹ • Q) * (↑U⁻¹ : X →L[ℂ] X)
    have h1 : W * Winv = 1 := by
      calc
        W * Winv = (U : X →L[ℂ] X) * ((P + (t : ℂ) • Q) * (P + (t : ℂ)⁻¹ • Q)) * ↑U⁻¹ := by
          simp [W, Winv, mul_assoc]
        _ = 1 := by rw [hPQ_inv ht_ne, mul_one, Units.mul_inv]
    have h2 : Winv * W = 1 := by
      calc
        Winv * W = (P + (t : ℂ)⁻¹ • Q) * ((↑U⁻¹ : X →L[ℂ] X) * (U : X →L[ℂ] X)) *
            (P + (t : ℂ) • Q) := by simp [W, Winv, mul_assoc]
        _ = 1 := by
          rw [Units.inv_mul, mul_one]
          simpa [inv_inv] using hPQ_inv (inv_ne_zero ht_ne)
    refine ⟨W, ⟨⟨W, Winv, h1, h2⟩, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have hZ'W : Z' - W = -((t : ℂ) • ((U : X →L[ℂ] X) * Q)) := by
      dsimp [Z', W]; rw [mul_add, mul_smul_comm]; abel
    have hQ_norm : ‖Q‖ = 1 := by
      dsimp [Q]; rw [rankOneOp_def, InnerProductSpace.norm_rankOne, hv_norm, mul_one]
    calc
      ‖Z' - W‖ = t * ‖(U : X →L[ℂ] X) * Q‖ := by
        rw [hZ'W, norm_neg, norm_smul, Complex.norm_of_nonneg ht_pos.le]
      _ ≤ t * (‖(U : X →L[ℂ] X)‖ * ‖Q‖) :=
        mul_le_mul_of_nonneg_left (norm_mul_le _ _) ht_pos.le
      _ ≤ t * (‖(U : X →L[ℂ] X)‖ + 1) := by
        rw [hQ_norm, mul_one]
        exact mul_le_mul_of_nonneg_left (by linarith) ht_pos.le
      _ = δ / 2 := by dsimp [t]; field_simp
      _ < δ := half_lt_self hδ
  have hker_eq : LinearMap.ker (Z' : X →ₗ[ℂ] X) = ℂ ∙ v := by
    ext x
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Submodule.mem_span_singleton]
    constructor
    · intro hx
      have hPx : P x = 0 := by
        have h : ((↑U⁻¹ : X →L[ℂ] X) * ((U : X →L[ℂ] X) * P)) x = 0 := by
          rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hx, map_zero]
        rwa [← mul_assoc, Units.inv_mul, one_mul] at h
      exact ⟨inner ℂ v x, (sub_eq_zero.mp (by simpa [P] using hPx)).symm⟩
    · rintro ⟨c, rfl⟩
      have hPv : P v = 0 := by
        change v - rankOneOp v v v = 0
        rw [rankOneOp_apply, hv_self, one_smul, sub_self]
      simp [Z', map_smul, hPv]
  have hker_bot : LinearMap.ker (Z' : X →ₗ[ℂ] X) ≠ ⊥ := by
    rw [hker_eq]
    exact Submodule.span_singleton_eq_bot.not.mpr (fun h ↦ by simp [h] at hv_norm)
  have hker_top : LinearMap.ker (Z' : X →ₗ[ℂ] X) ≠ ⊤ := by
    rw [hker_eq]
    intro htop
    obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp (htop ▸ Submodule.mem_top : e ∈ ℂ ∙ v)
    obtain ⟨β, rfl⟩ := Submodule.mem_span_singleton.mp (htop ▸ Submodule.mem_top : e' ∈ ℂ ∙ v)
    have hα_ne : α ≠ 0 := fun h ↦ by simp [h] at he
    have hβ_ne : β ≠ 0 := fun h ↦ by simp [h] at he'
    rw [inner_smul_left, inner_smul_right, hv_self, mul_one, mul_eq_zero, map_eq_zero] at hee'
    exact hee'.elim hα_ne hβ_ne
  let V' := frakSCapSubmodule (.id ℂ (X →L[ℂ] X)) Z'
  have hV'_comm : ∀ B ∈ V', ∀ x y : X, ‖x‖ = 1 → ‖y‖ = 1 → inner ℂ x y = 0 →
      B * rankOneOp x y - rankOneOp x y * B ∈ V' := fun B hB x y _ _ hxy ↦ by
    rw [mem_frakSCapSubmodule] at hB ⊢
    have hc := (mul_mem_and_sub_mem_frakSCap_of_sq_eq_zero
      (.id ℂ (X →L[ℂ] X)) (rankOneOp_sq_eq_zero_of_ortho hxy) hB).2
    have hneg := V'.neg_mem (by rwa [mem_frakSCapSubmodule])
    rwa [mem_frakSCapSubmodule, neg_sub] at hneg
  have hV'_inv : ∀ B ∈ V', ∀ T : X →L[ℂ] X, T ^ 2 = 1 → T * B * T ∈ V' := fun _ hB _ hT ↦ by
    rw [mem_frakSCapSubmodule] at hB ⊢
    exact (mul_mem_and_sub_mem_frakSCap_of_sq_eq_one (.id ℂ (X →L[ℂ] X)) hT hB).1
  obtain ⟨B, hBV', hB_not_maps⟩ := exists_not_mapsTo_of_rankOneOp_commutator_involution V'
    ⟨e, e', he, he', hee',
      by rw [mem_frakSCapSubmodule]; exact hball₁ Z' (hZ'_dist.trans_le (min_le_left r₁ r₂)),
      by rw [mem_frakSCapSubmodule]; exact hball₂ Z' (hZ'_dist.trans_le (min_le_right r₁ r₂))⟩
    hV'_comm hV'_inv hker_bot hker_top
  rw [mem_frakSCapSubmodule, ← frakSIdCap_def] at hBV'
  exact hB_not_maps (frakSIdCup_subset_frakSKer Z' (frakSIdCap_subset_frakSIdCup hZ'_cl hBV'))

end HilbertClassification

section FiniteDimUnmodified

/-- Every bounded linear operator on a finite-dimensional complex normed space belongs to the
closure of the invertible operators. -/
theorem mem_closure_isUnit_of_finiteDimensional {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X] (Z : X →L[ℂ] X) :
    Z ∈ closure {U : X →L[ℂ] X | IsUnit U} := by
  classical
  have : CompleteSpace X := FiniteDimensional.completeSpace ℂ X
  rw [Metric.mem_closure_iff]
  intro r hr
  let S : Finset ℂ := (Module.End.finite_hasEigenvalue (Z : X →ₗ[ℂ] X)).toFinset
  let δ : ℝ := r / (2 * (‖(1 : X →L[ℂ] X)‖ + 1))
  have hδ : 0 < δ := by positivity
  let f : ℕ → ℂ := fun k ↦ -(((δ / ((k : ℝ) + 1) : ℝ) : ℂ))
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    have hreal : δ / ((a : ℝ) + 1) = δ / ((b : ℝ) + 1) :=
      Complex.ofReal_inj.mp (neg_inj.mp hab)
    have h1 := (div_eq_div_iff (Nat.cast_add_one_pos a).ne' (Nat.cast_add_one_pos b).ne').mp hreal
    exact Nat.cast_injective (add_right_cancel (mul_left_cancel₀ hδ.ne' h1.symm))
  obtain ⟨_, ⟨k, -, rfl⟩, hnotMem⟩ :=
    (Set.infinite_univ.image hf_inj.injOn).exists_notMem_finset S
  let t : ℝ := δ / ((k : ℝ) + 1)
  have ht_pos : 0 < t := div_pos hδ (Nat.cast_add_one_pos k)
  have ht_le : t ≤ δ := div_le_self hδ.le (by linarith [Nat.cast_nonneg (α := ℝ) k])
  let U : X →L[ℂ] X := Z + (t : ℂ) • 1
  have hU_inj : Function.Injective U := by
    rw [← ContinuousLinearMap.coe_coe, ← LinearMap.ker_eq_bot]
    by_contra hker_ne
    obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    have hZv : (Z : X →ₗ[ℂ] X) v = f k • v := by
      have hUv : Z v + (t : ℂ) • v = 0 := by simpa [U] using LinearMap.mem_ker.mp hv_ker
      have hfk : f k = -(t : ℂ) := rfl
      rw [hfk, neg_smul]
      exact eq_neg_of_add_eq_zero_left hUv
    exact hnotMem ((Set.Finite.mem_toFinset _).mpr
      (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hZv, hv_ne⟩))
  refine ⟨U, ContinuousLinearMap.isUnit_iff_bijective.mpr
    ⟨hU_inj, LinearMap.injective_iff_surjective.mp hU_inj⟩, ?_⟩
  rw [dist_eq_norm, show Z - U = -((t : ℂ) • (1 : X →L[ℂ] X)) by simp [U], norm_neg, norm_smul,
    Complex.norm_of_nonneg ht_pos.le]
  calc
    t * ‖(1 : X →L[ℂ] X)‖ ≤ δ * (‖(1 : X →L[ℂ] X)‖ + 1) :=
      mul_le_mul ht_le (by linarith) (norm_nonneg _) hδ.le
    _ = r / 2 := by dsimp [δ]; field_simp
    _ < r := half_lt_self hr

/-- On a finite-dimensional complex Hilbert space, for every singular operator `Z` (with no
closure hypothesis needed), `frakSIdCap Z = {c • 1}`. -/
theorem frakSIdCap_eq_scalar_of_not_isUnit_finiteDimensional {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
    {Z : X →L[ℂ] X} (hZ_sing : ¬ IsUnit Z) :
    frakSIdCap Z = Set.range (fun c : ℂ ↦ c • 1) := by
  have : CompleteSpace X := FiniteDimensional.completeSpace ℂ X
  exact frakSIdCap_eq_scalar_of_not_isUnit hZ_sing (mem_closure_isUnit_of_finiteDimensional Z)

/-- Combined main classification of Section 3: `(1)` on any complex Hilbert space `X`,
`frakSIdCap Z = {c • 1}` at every singular operator `Z` in the closure of the invertible group;
`(2)` on `EuclideanSpace ℂ (Fin n)`, every bounded linear modifier `φ` satisfies the dichotomy
`frakSCap φ Z = {c • 1} ∨ frakSCap φ Z = Set.univ`. -/
theorem intro_unbounded_paths_classification :
    (∀ {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
        {Z : X →L[ℂ] X},
        ¬ IsUnit Z → Z ∈ closure {U : X →L[ℂ] X | IsUnit U} →
        frakSIdCap Z = Set.range (fun c : ℂ ↦ c • 1)) ∧
      (∀ {n : ℕ}
        (φ : (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) →L[ℂ]
          (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)))
        (Z : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)),
        frakSCap φ Z = Set.range (fun c : ℂ ↦ c • 1) ∨ frakSCap φ Z = Set.univ) :=
  ⟨fun hsing hcl ↦ frakSIdCap_eq_scalar_of_not_isUnit hsing hcl,
    fun φ Z ↦ frakSCap_eq_scalar_or_univ φ Z⟩

end FiniteDimUnmodified

/-! ### Concluding Conjectures and Open Question -/

section Conjectures

universe u v

/-- Conjecture extending the finite-dimensional modified `frakSCap` dichotomy to arbitrary complex
Hilbert spaces `X` and Banach spaces `Y` for singular operators `Z`. -/
def HilbertModifiedCapDichotomyConjecture : Prop :=
  ∀ (X : Type u) [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (φ : (X →L[ℂ] X) →L[ℂ] Y) (Z : X →L[ℂ] X),
    ¬ IsUnit Z →
    frakSCap φ Z = Set.range (fun c : ℂ ↦ c • 1) ∨ frakSCap φ Z = Set.univ

theorem hilbertModifiedCapDichotomyConjecture_def :
    HilbertModifiedCapDichotomyConjecture.{u, v} =
      (∀ (X : Type u) [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
        (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
        (φ : (X →L[ℂ] X) →L[ℂ] Y) (Z : X →L[ℂ] X),
        ¬ IsUnit Z →
        frakSCap φ Z = Set.range (fun c : ℂ ↦ c • 1) ∨ frakSCap φ Z = Set.univ) := by rfl

@[simp, grind =]
theorem hilbertModifiedCapDichotomyConjecture_iff :
    HilbertModifiedCapDichotomyConjecture.{u, v} ↔
      ∀ (X : Type u) [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
        (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
        (φ : (X →L[ℂ] X) →L[ℂ] Y) (Z : X →L[ℂ] X),
        ¬ IsUnit Z →
        frakSCap φ Z = Set.range (fun c : ℂ ↦ c • 1) ∨ frakSCap φ Z = Set.univ := by rfl

/-- Conjecture that for a bounded linear modifier `φ : (X →L[ℂ] X) →L[ℂ] Y` on a complex Hilbert
space `X`, equality `frakSCap φ Z = frakSIdCap Z` for all generalized index zero operators `Z` is
equivalent to equality `frakSCup φ Z = frakSIdCup Z` for all generalized index zero operators
`Z`. -/
def HilbertCapCupEquivalenceConjecture : Prop :=
  ∀ (X : Type u) [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (φ : (X →L[ℂ] X) →L[ℂ] Y),
    (∀ Z : X →L[ℂ] X, IsGenIndexZero Z → frakSCap φ Z = frakSIdCap Z) ↔
      (∀ Z : X →L[ℂ] X, IsGenIndexZero Z → frakSCup φ Z = frakSIdCup Z)

theorem hilbertCapCupEquivalenceConjecture_def :
    HilbertCapCupEquivalenceConjecture.{u, v} =
      (∀ (X : Type u) [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
        (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
        (φ : (X →L[ℂ] X) →L[ℂ] Y),
        (∀ Z : X →L[ℂ] X, IsGenIndexZero Z → frakSCap φ Z = frakSIdCap Z) ↔
          (∀ Z : X →L[ℂ] X, IsGenIndexZero Z → frakSCup φ Z = frakSIdCup Z)) := by rfl

@[simp, grind =]
theorem hilbertCapCupEquivalenceConjecture_iff :
    HilbertCapCupEquivalenceConjecture.{u, v} ↔
      ∀ (X : Type u) [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
        (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
        (φ : (X →L[ℂ] X) →L[ℂ] Y),
        (∀ Z : X →L[ℂ] X, IsGenIndexZero Z → frakSCap φ Z = frakSIdCap Z) ↔
          (∀ Z : X →L[ℂ] X, IsGenIndexZero Z → frakSCup φ Z = frakSIdCup Z) := by rfl

/-- Conjecture expressing `frakSCap φ z` in any complex Banach algebra `V` as the union over all
open bounded neighborhoods `U` of `z` of `⋂ z' ∈ U, frakSCup φ z'`. -/
def LocalCapFromCupNeighborhoodConjecture : Prop :=
  ∀ (V : Type u) [NormedRing V] [NormedAlgebra ℂ V] [CompleteSpace V]
    (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (φ : V →L[ℂ] Y) (z : V),
    frakSCap φ z =
      ⋃ (U : Set V) (_ : IsOpen U ∧ Bornology.IsBounded U ∧ z ∈ U), ⋂ z' ∈ U, frakSCup φ z'

theorem localCapFromCupNeighborhoodConjecture_def :
    LocalCapFromCupNeighborhoodConjecture.{u, v} =
      (∀ (V : Type u) [NormedRing V] [NormedAlgebra ℂ V] [CompleteSpace V]
        (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
        (φ : V →L[ℂ] Y) (z : V),
        frakSCap φ z =
          ⋃ (U : Set V) (_ : IsOpen U ∧ Bornology.IsBounded U ∧ z ∈ U),
            ⋂ z' ∈ U, frakSCup φ z') := by rfl

@[simp, grind =]
theorem localCapFromCupNeighborhoodConjecture_iff :
    LocalCapFromCupNeighborhoodConjecture.{u, v} ↔
      ∀ (V : Type u) [NormedRing V] [NormedAlgebra ℂ V] [CompleteSpace V]
        (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
        (φ : V →L[ℂ] Y) (z : V),
        frakSCap φ z =
          ⋃ (U : Set V) (_ : IsOpen U ∧ Bornology.IsBounded U ∧ z ∈ U),
            ⋂ z' ∈ U, frakSCup φ z' := by rfl

/-- Open question asking whether `frakSIdCup Z = frakSKer Z` holds for every bounded operator `Z`
on a complex Hilbert space `X` lying in the closure of the invertible operators, without assuming
generalized index zero. -/
def HilbertCupEqKerQuestion : Prop :=
  ∀ (X : Type u) [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    (Z : X →L[ℂ] X),
    Z ∈ closure {U : X →L[ℂ] X | IsUnit U} → frakSIdCup Z = frakSKer Z

theorem hilbertCupEqKerQuestion_def :
    HilbertCupEqKerQuestion.{u} =
      (∀ (X : Type u) [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
        (Z : X →L[ℂ] X),
        Z ∈ closure {U : X →L[ℂ] X | IsUnit U} → frakSIdCup Z = frakSKer Z) := by rfl

@[simp, grind =]
theorem hilbertCupEqKerQuestion_iff :
    HilbertCupEqKerQuestion.{u} ↔
      ∀ (X : Type u) [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
        (Z : X →L[ℂ] X),
        Z ∈ closure {U : X →L[ℂ] X | IsUnit U} → frakSIdCup Z = frakSKer Z := by rfl

end Conjectures

end

end Papers.arxiv_2410_19161
