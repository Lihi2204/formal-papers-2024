module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinmi Hwang, Sejong Kim, "Near-order
   relation of power means", arXiv:2407.07438, https://arxiv.org/abs/2407.07438. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CStarAlgebra.ThompsonMetric
public import PaperLib.Analysis.PositiveOperator.Cordes
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Algebraic Cone Helpers, Thompson Metric Completeness, and Lemma `L:Thompson_metric`

Foundational unital $C^*$-algebra identities for `IsStrictlyPositive`, completeness of the
strictly positive cone under Thompson's part metric (`ThompsonPoint A`), and Lemma
`\ref{L:Thompson_metric}` for `arXiv:2407.07438v1`.

## Main declarations

* Strictly positive cone & functional calculus helpers:
  `isStrictlyPositive_one`, `isStrictlyPositive_sum`, `isStrictlyPositive_conj_of_isUnit`,
  `le_conj_iff_of_isUnit`, `le_herm_conj_iff`, `ringInverse_le_ringInverse_iff`,
  `ringInverse_pos_smul`, `ringInverse_smul_one`, `ringInverse_conj_of_isUnit`,
  `rpow_smul_one`, `sqrt_smul_of_isStrictlyPositive`, `sqrt_mul_sqrt_ringInverse`,
  `sqrt_ringInverse_mul_sqrt`, `isStrictlyPositive_exp`, `rpow_exp`, `ringInverse_exp`,
  `cfc_mul_eq_mul_cfc_of_intertwine`, `rpow_mul_star_self_eq`, `rpow_unitary_conj`,
  `log_unitary_conj`, `log_rpow`.
* Complete Thompson metric cone & Lemma `\ref{L:Thompson_metric}`:
  `ThompsonPoint`, `thompsonDist_add_le`, `thompsonDist_sum_le`,
  `thompsonDist_rpow_le`, `thompsonDist_rpow_le_abs`.
-/

public section

namespace Papers.arxiv_2407_07438

open ContinuousMap Filter Ring Set Topology
open scoped CStarAlgebra

section ConeAndAlgebra

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The identity `1` in a unital $C^*$-algebra is strictly positive. -/
theorem isStrictlyPositive_one : IsStrictlyPositive (1 : A) :=
  IsStrictlyPositive.iff_of_unital.mpr ⟨zero_le_one, isUnit_one⟩

/-- Positive scalar multiplication preserves strict positivity. -/
theorem isStrictlyPositive_smul {c : ℝ} (hc : 0 < c) {a : A} (ha : IsStrictlyPositive a) :
    IsStrictlyPositive (c • a) :=
  ha.smul hc

/-- The sum of two strictly positive elements is strictly positive. -/
theorem isStrictlyPositive_add {a b : A} (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b) :
    IsStrictlyPositive (a + b) :=
  ha.add_nonneg hb.nonneg

/-- A positive probability combination of strictly positive elements is strictly positive. -/
theorem isStrictlyPositive_sum {n : ℕ} {ω : Fin n → ℝ} (hω_pos : ∀ j, 0 < ω j)
    (hω_sum : ∑ j, ω j = 1) {a : Fin n → A} (ha : ∀ j, IsStrictlyPositive (a j)) :
    IsStrictlyPositive (∑ j, ω j • a j) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h0 := hω_sum
    rw [h, Finset.sum_empty] at h0
    linarith
  obtain ⟨j₀, hj₀⟩ := hne
  have hrest : 0 ≤ ∑ j ∈ Finset.univ.erase j₀, ω j • a j :=
    Finset.sum_nonneg fun j _ ↦ smul_nonneg (hω_pos j).le (ha j).nonneg
  have heq : ω j₀ • a j₀ + ∑ j ∈ Finset.univ.erase j₀, ω j • a j = ∑ j, ω j • a j :=
    Finset.add_sum_erase Finset.univ (fun j ↦ ω j • a j) hj₀
  rw [← heq]
  exact (isStrictlyPositive_smul (hω_pos j₀) (ha j₀)).add_nonneg hrest

/-- Invertible congruence preserves strict positivity. -/
theorem isStrictlyPositive_conj_of_isUnit {c x : A} (hc : IsUnit c)
    (hx : IsStrictlyPositive x) : IsStrictlyPositive (c * x * star c) :=
  hc.isStrictlyPositive_star_right_conjugate_iff.mpr hx

omit [PartialOrder A] [StarOrderedRing A] in
private lemma inv_conj_of_isUnit_helper {c u : A} (hc : IsUnit c) :
    (↑hc.unit⁻¹ : A) * (c * u * star c) * star (↑hc.unit⁻¹ : A) = u := by
  let g : A := ↑hc.unit⁻¹
  have hg : g * c = 1 := hc.val_inv_mul
  have hsg : star c * star g = 1 := by simpa only [star_mul, star_one] using congrArg star hg
  calc g * (c * u * star c) * star g
      = (g * c) * u * (star c * star g) := by simp only [mul_assoc]
    _ = u := by rw [hg, hsg, one_mul, mul_one]

/-- Invertible congruence preserves and reflects the Loewner order. -/
theorem le_conj_iff_of_isUnit {c u v : A} (hc : IsUnit c) :
    c * u * star c ≤ c * v * star c ↔ u ≤ v :=
  ⟨fun h ↦ by
      simpa only [inv_conj_of_isUnit_helper hc] using
        star_right_conjugate_le_conjugate h (↑hc.unit⁻¹ : A),
    fun huv ↦ star_right_conjugate_le_conjugate huv c⟩

/-- Conjugation by a self-adjoint strictly positive element preserves and reflects order. -/
theorem le_herm_conj_iff {c u v : A} (hc : IsStrictlyPositive c) :
    c * u * c ≤ c * v * c ↔ u ≤ v := by
  have hs := hc.isSelfAdjoint.star_eq
  calc c * u * c ≤ c * v * c
      ↔ c * u * star c ≤ c * v * star c := by rw [hs]
    _ ↔ u ≤ v := le_conj_iff_of_isUnit hc.isUnit

/-- Inversion reverses the Loewner order on strictly positive elements. -/
theorem ringInverse_le_ringInverse_iff {x y : A}
    (hx : IsStrictlyPositive x) (hy : IsStrictlyPositive y) :
    x⁻¹ʳ ≤ y⁻¹ʳ ↔ y ≤ x :=
  ⟨fun h ↦ by
      simpa only [Ring.inverse_inverse hx.isUnit, Ring.inverse_inverse hy.isUnit] using
        CStarAlgebra.ringInverse_le_ringInverse h hx.ringInverse,
    fun h ↦ CStarAlgebra.ringInverse_le_ringInverse h hy⟩

omit [PartialOrder A] [StarOrderedRing A] in
/-- Ring inverse of a positive scalar multiple. -/
theorem ringInverse_pos_smul {c : ℝ} (hc : 0 < c) {x : A} (hx : IsUnit x) :
    (c • x)⁻¹ʳ = c⁻¹ • x⁻¹ʳ := by
  have hc0 : c ≠ 0 := ne_of_gt hc
  lift x to Aˣ using hx
  let u : Aˣ :=
    ⟨c • (x : A), c⁻¹ • (↑x⁻¹ : A),
      by rw [smul_mul_smul_comm, mul_inv_cancel₀ hc0, Units.mul_inv, one_smul],
      by rw [smul_mul_smul_comm, inv_mul_cancel₀ hc0, Units.inv_mul, one_smul]⟩
  change Ring.inverse (u : A) = c⁻¹ • Ring.inverse (x : A)
  rw [Ring.inverse_unit, Ring.inverse_unit]
  rfl

omit [PartialOrder A] [StarOrderedRing A] in
/-- Ring inverse of `c • 1` for `0 < c`. -/
theorem ringInverse_smul_one {c : ℝ} (hc : 0 < c) :
    (c • (1 : A))⁻¹ʳ = c⁻¹ • (1 : A) := by
  rw [ringInverse_pos_smul hc isUnit_one, Ring.inverse_one]

omit [PartialOrder A] [StarOrderedRing A] in
/-- Ring inverse of an invertible congruence `c * x * star c`. -/
theorem ringInverse_conj_of_isUnit {c x : A} (hc : IsUnit c) (hx : IsUnit x) :
    (c * x * star c)⁻¹ʳ = star (↑hc.unit⁻¹ : A) * x⁻¹ʳ * (↑hc.unit⁻¹ : A) := by
  have hunit : IsUnit (c * x * star c) := (hc.mul hx).mul hc.star
  let ci : A := ↑hc.unit⁻¹
  have h1 : c * ci = 1 := hc.mul_val_inv
  have hsc : star c * star ci = 1 := by
    simpa only [star_mul, star_one] using congrArg star (hc.val_inv_mul : ci * c = 1)
  have h3 : x * x⁻¹ʳ = 1 := Ring.mul_inverse_cancel x hx
  have hprod : (c * x * star c) * (star ci * x⁻¹ʳ * ci) = 1 :=
    calc (c * x * star c) * (star ci * x⁻¹ʳ * ci)
        = c * (x * ((star c * star ci) * x⁻¹ʳ)) * ci := by simp only [mul_assoc]
      _ = c * ci := by simp only [hsc, one_mul, h3, mul_one]
      _ = 1 := h1
  calc (c * x * star c)⁻¹ʳ
      = (c * x * star c)⁻¹ʳ * ((c * x * star c) * (star ci * x⁻¹ʳ * ci)) := by
          rw [hprod, mul_one]
    _ = ((c * x * star c)⁻¹ʳ * (c * x * star c)) * (star ci * x⁻¹ʳ * ci) := by
          simp only [mul_assoc]
    _ = star ci * x⁻¹ʳ * ci := by rw [Ring.inverse_mul_cancel _ hunit, one_mul]

/-- Power of a positive scalar multiple of `1`. -/
theorem rpow_smul_one {c : ℝ} (hc : 0 < c) (y : ℝ) :
    (c • (1 : A)) ^ y = (c ^ y) • (1 : A) := by
  rw [CStarAlgebra.smul_rpow_of_isStrictlyPositive hc isStrictlyPositive_one, CFC.one_rpow]

/-- `CFC.sqrt (c • x) = Real.sqrt c • CFC.sqrt x` for `0 < c` and strictly positive `x`. -/
theorem sqrt_smul_of_isStrictlyPositive {c : ℝ} (hc : 0 < c) {x : A}
    (hx : IsStrictlyPositive x) : CFC.sqrt (c • x) = Real.sqrt c • CFC.sqrt x := by
  rw [CFC.sqrt_eq_rpow, CFC.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  exact CStarAlgebra.smul_rpow_of_isStrictlyPositive hc hx (1 / 2)

/-- `CFC.sqrt x * CFC.sqrt x⁻¹ʳ = 1` for strictly positive `x`. -/
theorem sqrt_mul_sqrt_ringInverse {x : A} (hx : IsStrictlyPositive x) :
    CFC.sqrt x * CFC.sqrt x⁻¹ʳ = 1 := by
  have h1 : CFC.sqrt x = x ^ (1 / 2 : ℝ) := CFC.sqrt_eq_rpow
  have h2 : CFC.sqrt x⁻¹ʳ = x ^ (-1 / 2 : ℝ) := by
    rw [CFC.sqrt_eq_rpow, CFC.inverse_eq_rpow_neg_one hx, CFC.rpow_rpow x (-1) (1 / 2) hx]
    norm_num
  rw [h1, h2, ← CFC.rpow_add hx.isUnit, show (1 / 2 : ℝ) + -1 / 2 = 0 by norm_num,
    CFC.rpow_zero _ hx.nonneg]

/-- `CFC.sqrt x⁻¹ʳ * CFC.sqrt x = 1` for strictly positive `x`. -/
theorem sqrt_ringInverse_mul_sqrt {x : A} (hx : IsStrictlyPositive x) :
    CFC.sqrt x⁻¹ʳ * CFC.sqrt x = 1 := by
  have h1 : CFC.sqrt x = x ^ (1 / 2 : ℝ) := CFC.sqrt_eq_rpow
  have h2 : CFC.sqrt x⁻¹ʳ = x ^ (-1 / 2 : ℝ) := by
    rw [CFC.sqrt_eq_rpow, CFC.inverse_eq_rpow_neg_one hx, CFC.rpow_rpow x (-1) (1 / 2) hx]
    norm_num
  rw [h1, h2, ← CFC.rpow_add hx.isUnit, show (-1 / 2 : ℝ) + 1 / 2 = 0 by norm_num,
    CFC.rpow_zero _ hx.nonneg]

/-- Exponential of a self-adjoint element is strictly positive. -/
theorem isStrictlyPositive_exp {x : A} (hx : IsSelfAdjoint x) :
    IsStrictlyPositive (NormedSpace.exp x) := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  rw [IsStrictlyPositive.iff_of_unital]
  exact ⟨hx.exp_nonneg, NormedSpace.isUnit_exp x⟩

/-- Real power of `NormedSpace.exp x` for self-adjoint `x`: `(exp x) ^ p = exp (p • x)`. -/
theorem rpow_exp {x : A} (hx : IsSelfAdjoint x) (p : ℝ) :
    (NormedSpace.exp x) ^ p = NormedSpace.exp (p • x) := by
  have hexp_sp : IsStrictlyPositive (NormedSpace.exp x) := isStrictlyPositive_exp hx
  rw [CFC.rpow_eq_cfc_real hexp_sp.nonneg, ← CFC.real_exp_eq_normedSpace_exp hx]
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ p) (Real.exp '' spectrum ℝ x) :=
    ContinuousOn.rpow_const continuousOn_id fun t ht ↦ by
      obtain ⟨s, _, rfl⟩ := ht
      exact Or.inl (Real.exp_pos s).ne'
  rw [← cfc_comp' (fun t : ℝ ↦ t ^ p) Real.exp x hcont (Real.continuous_exp.continuousOn) hx]
  rw [← CFC.real_exp_eq_normedSpace_exp (IsSelfAdjoint.smul (IsSelfAdjoint.all p) hx)]
  rw [← cfc_comp_const_mul p Real.exp x Real.continuous_exp.continuousOn hx]
  exact cfc_congr fun r _ ↦ (Real.exp_mul r p).symm.trans (by rw [mul_comm])

omit [PartialOrder A] [StarOrderedRing A] in
/-- Ring inverse of `NormedSpace.exp x` is `NormedSpace.exp (-x)`. -/
theorem ringInverse_exp {x : A} :
    (NormedSpace.exp x)⁻¹ʳ = NormedSpace.exp (-x) := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  have hprod : NormedSpace.exp x * NormedSpace.exp (-x) = 1 := by
    rw [← NormedSpace.exp_add_of_commute (Commute.neg_right rfl), add_neg_cancel,
      NormedSpace.exp_zero]
  calc (NormedSpace.exp x)⁻¹ʳ
      = (NormedSpace.exp x)⁻¹ʳ * (NormedSpace.exp x * NormedSpace.exp (-x)) := by
          rw [hprod, mul_one]
    _ = ((NormedSpace.exp x)⁻¹ʳ * NormedSpace.exp x) * NormedSpace.exp (-x) := by
          simp only [mul_assoc]
    _ = NormedSpace.exp (-x) := by
          rw [Ring.inverse_mul_cancel _ (NormedSpace.isUnit_exp x), one_mul]

omit [PartialOrder A] [StarOrderedRing A] in
/-- Real CFC intertwining in any unital $C^*$-algebra: if `a` and `b` are self-adjoint and
`a * M = M * b`, then `cfc f a * M = M * cfc f b`. -/
theorem cfc_mul_eq_mul_cfc_of_intertwine {a b M : A}
    (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b)
    (h : a * M = M * b) (f : ℝ → ℝ)
    (hfa : ContinuousOn f (spectrum ℝ a) := by cfc_cont_tac)
    (hfb : ContinuousOn f (spectrum ℝ b) := by cfc_cont_tac) :
    cfc f a * M = M * cfc f b := by
  let K : Set ℝ := spectrum ℝ a ∪ spectrum ℝ b
  have hca : IsCompact (spectrum ℝ a) := ContinuousFunctionalCalculus.isCompact_spectrum a
  have hcb : IsCompact (spectrum ℝ b) := ContinuousFunctionalCalculus.isCompact_spectrum b
  have : CompactSpace K := isCompact_iff_compactSpace.mp (hca.union hcb)
  let ιa : C(spectrum ℝ a, K) := ⟨Set.inclusion Set.subset_union_left, continuous_inclusion _⟩
  let ιb : C(spectrum ℝ b, K) := ⟨Set.inclusion Set.subset_union_right, continuous_inclusion _⟩
  let φa := (cfcHom ha).comp (ιa.compStarAlgHom' ℝ ℝ)
  let φb := (cfcHom hb).comp (ιb.compStarAlgHom' ℝ ℝ)
  have hφa : Continuous φa := (cfcHom_continuous ha).comp (continuous_precomp ιa)
  have hφb : Continuous φb := (cfcHom_continuous hb).comp (continuous_precomp ιb)
  have hφa_id : φa (.restrict K (.id ℝ)) = a := by
    rw [← cfcHom_id (R := ℝ) ha]
    exact congrArg (cfcHom ha) (ContinuousMap.ext fun _ ↦ rfl)
  have hφb_id : φb (.restrict K (.id ℝ)) = b := by
    rw [← cfcHom_id (R := ℝ) hb]
    exact congrArg (cfcHom hb) (ContinuousMap.ext fun _ ↦ rfl)
  have key (g : C(K, ℝ)) : φa g * M = M * φb g := by
    induction g using ContinuousMap.induction_on_of_compact with
    | const r =>
      have hr : ContinuousMap.const K r = algebraMap ℝ C(K, ℝ) r := by ext; simp
      simp [hr, Algebra.algebraMap_eq_smul_one]
    | id => rwa [hφa_id, hφb_id]
    | star_id =>
      have hsid : star (ContinuousMap.restrict K (.id ℝ)) =
          ContinuousMap.restrict K (.id ℝ) := by
        ext x; simp
      rwa [hsid, hφa_id, hφb_id]
    | add f g hf hg => rw [map_add, map_add, add_mul, mul_add, hf, hg]
    | mul f g hf hg =>
      rw [map_mul, map_mul, mul_assoc, hg, ← mul_assoc, hf, mul_assoc]
    | frequently g hg =>
      have hclosed : IsClosed {g : C(K, ℝ) | φa g * M = M * φb g} :=
        isClosed_eq (by fun_prop) (by fun_prop)
      exact hclosed.closure_subset_iff.mpr subset_rfl (mem_closure_iff_frequently.mpr hg)
  have hf : ContinuousOn f K := hfa.union_of_isClosed hfb hca.isClosed hcb.isClosed
  have hfa' : cfc f a = φa ⟨_, hf.domRestrict⟩ := by
    rw [cfc_apply f a]
    exact congrArg (cfcHom ha) (ContinuousMap.ext fun _ ↦ rfl)
  have hfb' : cfc f b = φb ⟨_, hf.domRestrict⟩ := by
    rw [cfc_apply f b]
    exact congrArg (cfcHom hb) (ContinuousMap.ext fun _ ↦ rfl)
  rw [hfa', hfb', key]

/-- Power-intertwining identity for invertible elements in a unital $C^*$-algebra:
`(M * star M) ^ θ = M * (star M * M) ^ (θ - 1) * star M`. -/
theorem rpow_mul_star_self_eq {M : A} (hM : IsUnit M) (θ : ℝ) :
    (M * star M) ^ θ = M * (star M * M) ^ (θ - 1) * star M := by
  have ha_sp : IsStrictlyPositive (M * star M) := by
    simpa only [mul_one] using
      hM.isStrictlyPositive_star_right_conjugate_iff.mpr isStrictlyPositive_one
  have hb_sp : IsStrictlyPositive (star M * M) := by
    simpa only [mul_one, star_star] using
      hM.star.isStrictlyPositive_star_right_conjugate_iff.mpr isStrictlyPositive_one
  have hθ : θ = (θ - 1) + 1 := by ring
  conv_lhs => rw [hθ, CFC.rpow_add ha_sp.isUnit, CFC.rpow_one _ ha_sp.nonneg]
  have hcont_a : ContinuousOn (fun x : ℝ ↦ x ^ (θ - 1)) (spectrum ℝ (M * star M)) :=
    ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (ha_sp.spectrum_pos hx).ne'
  have hcont_b : ContinuousOn (fun x : ℝ ↦ x ^ (θ - 1)) (spectrum ℝ (star M * M)) :=
    ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (hb_sp.spectrum_pos hx).ne'
  have hinter := cfc_mul_eq_mul_cfc_of_intertwine ha_sp.isSelfAdjoint hb_sp.isSelfAdjoint
    (by simp only [mul_assoc] : (M * star M) * M = M * (star M * M))
    (fun x : ℝ ↦ x ^ (θ - 1)) hcont_a hcont_b
  rw [← CFC.rpow_eq_cfc_real ha_sp.nonneg, ← CFC.rpow_eq_cfc_real hb_sp.nonneg] at hinter
  rw [← mul_assoc, hinter, mul_assoc]

omit [PartialOrder A] [StarOrderedRing A] in
/-- Any element `u ∈ unitary A` is a unit. -/
theorem isUnit_of_mem_unitary {u : A} (hu : u ∈ unitary A) : IsUnit u :=
  isUnit_iff_exists.mpr ⟨star u, Unitary.mul_star_self_of_mem hu, Unitary.star_mul_self_of_mem hu⟩

/-- Unitary conjugation commutes with real powers of strictly positive elements. -/
theorem rpow_unitary_conj {u a : A} (hu : u ∈ unitary A)
    (ha : IsStrictlyPositive a) (y : ℝ) :
    (u * a * star u) ^ y = u * (a ^ y) * star u := by
  have hU1 : u * star u = 1 := Unitary.mul_star_self_of_mem hu
  have hU2 : star u * u = 1 := Unitary.star_mul_self_of_mem hu
  have hc_sp : IsStrictlyPositive (u * a * star u) :=
    isStrictlyPositive_conj_of_isUnit (isUnit_of_mem_unitary hu) ha
  have hcont1 : ContinuousOn (fun x : ℝ ↦ x ^ y) (spectrum ℝ (u * a * star u)) :=
    ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (hc_sp.spectrum_pos hx).ne'
  have hcont2 : ContinuousOn (fun x : ℝ ↦ x ^ y) (spectrum ℝ a) :=
    ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (ha.spectrum_pos hx).ne'
  have hinter := cfc_mul_eq_mul_cfc_of_intertwine hc_sp.isSelfAdjoint ha.isSelfAdjoint
    (by rw [mul_assoc, mul_assoc u a, hU2, mul_one] : (u * a * star u) * u = u * a)
    (fun x : ℝ ↦ x ^ y) hcont1 hcont2
  rw [← CFC.rpow_eq_cfc_real hc_sp.nonneg, ← CFC.rpow_eq_cfc_real ha.nonneg] at hinter
  calc (u * a * star u) ^ y
      = (u * a * star u) ^ y * (u * star u) := by rw [hU1, mul_one]
    _ = ((u * a * star u) ^ y * u) * star u := by simp only [mul_assoc]
    _ = u * (a ^ y) * star u := by rw [hinter]

/-- Unitary conjugation commutes with `CFC.log` on strictly positive elements. -/
theorem log_unitary_conj {u a : A} (hu : u ∈ unitary A) (ha : IsStrictlyPositive a) :
    CFC.log (u * a * star u) = u * CFC.log a * star u := by
  have hU1 : u * star u = 1 := Unitary.mul_star_self_of_mem hu
  have hU2 : star u * u = 1 := Unitary.star_mul_self_of_mem hu
  have hc_sp : IsStrictlyPositive (u * a * star u) :=
    isStrictlyPositive_conj_of_isUnit (isUnit_of_mem_unitary hu) ha
  have hcont1 : ContinuousOn Real.log (spectrum ℝ (u * a * star u)) :=
    Real.continuousOn_log.mono fun x hx ↦ (hc_sp.spectrum_pos hx).ne'
  have hcont2 : ContinuousOn Real.log (spectrum ℝ a) :=
    Real.continuousOn_log.mono fun x hx ↦ (ha.spectrum_pos hx).ne'
  have hinter := cfc_mul_eq_mul_cfc_of_intertwine hc_sp.isSelfAdjoint ha.isSelfAdjoint
    (by rw [mul_assoc, mul_assoc u a, hU2, mul_one] : (u * a * star u) * u = u * a)
    Real.log hcont1 hcont2
  change cfc Real.log (u * a * star u) = u * cfc Real.log a * star u
  calc cfc Real.log (u * a * star u)
      = cfc Real.log (u * a * star u) * (u * star u) := by rw [hU1, mul_one]
    _ = (cfc Real.log (u * a * star u) * u) * star u := by simp only [mul_assoc]
    _ = u * cfc Real.log a * star u := by rw [hinter]

/-- Logarithm of a real power of a strictly positive element: `log (a ^ p) = p • log a`. -/
theorem log_rpow {a : A} (ha : IsStrictlyPositive a) (p : ℝ) :
    CFC.log (a ^ p) = p • CFC.log a := by
  have hcont : ContinuousOn Real.log ((fun x : ℝ ↦ x ^ p) '' spectrum ℝ a) :=
    Real.continuousOn_log.mono fun y hy ↦ by
      obtain ⟨x, hx, rfl⟩ := hy
      exact (Real.rpow_pos_of_pos (ha.spectrum_pos hx) p).ne'
  have hcont_p : ContinuousOn (fun x : ℝ ↦ x ^ p) (spectrum ℝ a) :=
    ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (ha.spectrum_pos hx).ne'
  have hcont_a : ContinuousOn Real.log (spectrum ℝ a) :=
    Real.continuousOn_log.mono fun x hx ↦ (ha.spectrum_pos hx).ne'
  rw [CFC.log, CFC.log, CFC.rpow_eq_cfc_real ha.nonneg,
    ← cfc_comp' Real.log (fun x : ℝ ↦ x ^ p) a hcont hcont_p ha.isSelfAdjoint,
    ← cfc_const_mul p Real.log a hcont_a]
  refine cfc_congr fun x hx ↦ ?_
  rw [Real.log_rpow (ha.spectrum_pos hx)]

end ConeAndAlgebra

section ThompsonMetricSection

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Bundled strictly positive cone equipped with Thompson's part metric. -/
@[ext]
structure ThompsonPoint (A : Type*) [Ring A] [LE A] where
  /-- Underlying strictly positive element. -/
  val : A
  /-- Strict positivity witness. -/
  pos : IsStrictlyPositive val

/-- Identity element in `ThompsonPoint A`. -/
@[expose] def ThompsonPoint.one : ThompsonPoint A :=
  ⟨1, isStrictlyPositive_one⟩

instance : Nonempty (ThompsonPoint A) := ⟨ThompsonPoint.one⟩

noncomputable instance : MetricSpace (ThompsonPoint A) where
  dist x y := CStarAlgebra.thompsonDist x.val y.val
  dist_self x := CStarAlgebra.thompsonDist_self x.pos
  dist_comm x y := CStarAlgebra.thompsonDist_comm x.pos y.pos
  dist_triangle x y z := CStarAlgebra.thompsonDist_triangle x.pos y.pos z.pos
  eq_of_dist_eq_zero {x y} h :=
    ThompsonPoint.ext ((CStarAlgebra.thompsonDist_eq_zero_iff x.pos y.pos).mp h)

@[simp]
lemma ThompsonPoint.dist_eq (x y : ThompsonPoint A) :
    dist x y = CStarAlgebra.thompsonDist x.val y.val := rfl

/-- Completeness of the strictly positive cone under Thompson's part metric (`main.tex:148`). -/
instance : CompleteSpace (ThompsonPoint A) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  rw [Metric.cauchySeq_iff'] at hu
  obtain ⟨N, hN⟩ := hu 1 zero_lt_one
  have hnorm_bound : ∀ k ≥ N, ‖(u k).val‖ ≤ Real.exp 1 * ‖(u N).val‖ := fun k hk ↦ by
    have hdk : CStarAlgebra.thompsonDist (u N).val (u k).val ≤ 1 := by
      have h := hN k hk
      rw [ThompsonPoint.dist_eq, CStarAlgebra.thompsonDist_comm (u k).pos (u N).pos] at h
      exact h.le
    obtain ⟨_, hhigh⟩ := (CStarAlgebra.thompsonDist_le_iff (u N).pos (u k).pos zero_le_one).mp hdk
    have hnorm := CStarAlgebra.norm_le_norm_of_le_of_nonneg hhigh (u k).pos.nonneg
    rwa [norm_smul, Real.norm_of_nonneg (Real.exp_pos 1).le] at hnorm
  have hcauchy_norm : CauchySeq (fun k ↦ (u k).val) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let M : ℝ := max (‖(u N).val‖ * Real.exp 1) 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let δ : ℝ := Real.log (1 + ε / M)
    have hδ_pos : 0 < δ := Real.log_pos (by linarith [div_pos hε hM_pos])
    obtain ⟨K, hK⟩ := hu (δ / 2) (half_pos hδ_pos)
    refine ⟨max K N, fun m hm n hn ↦ ?_⟩
    have hdm : CStarAlgebra.thompsonDist (u m).val (u K).val < δ / 2 :=
      hK m (le_trans (le_max_left K N) hm)
    have hdn : CStarAlgebra.thompsonDist (u K).val (u n).val < δ / 2 := by
      rw [CStarAlgebra.thompsonDist_comm (u K).pos (u n).pos]
      exact hK n (le_trans (le_max_left K N) hn)
    have hmn : CStarAlgebra.thompsonDist (u m).val (u n).val < δ :=
      (CStarAlgebra.thompsonDist_triangle (u m).pos (u K).pos (u n).pos).trans_lt (by linarith)
    rw [dist_eq_norm]
    have hdiff := CStarAlgebra.norm_sub_le_exp_thompsonDist_sub_one_mul (u m).pos (u n).pos
    have hexp_lt : Real.exp (CStarAlgebra.thompsonDist (u m).val (u n).val) - 1 < ε / M := by
      have hexp := Real.exp_strictMono hmn
      rw [Real.exp_log (by linarith [div_pos hε hM_pos])] at hexp
      linarith
    have hm_bound : ‖(u m).val‖ ≤ M := by
      have hb := hnorm_bound m (le_trans (le_max_right K N) hm)
      calc ‖(u m).val‖ ≤ Real.exp 1 * ‖(u N).val‖ := hb
        _ = ‖(u N).val‖ * Real.exp 1 := mul_comm _ _
        _ ≤ M := le_max_left _ _
    have hnorm_sub : ‖(u n).val - (u m).val‖ < ε := by
      calc ‖(u n).val - (u m).val‖
          ≤ (Real.exp (CStarAlgebra.thompsonDist (u m).val (u n).val) - 1) * ‖(u m).val‖ :=
            hdiff
        _ ≤ (Real.exp (CStarAlgebra.thompsonDist (u m).val (u n).val) - 1) * M :=
            mul_le_mul_of_nonneg_left hm_bound
              (sub_nonneg.mpr (Real.one_le_exp (CStarAlgebra.thompsonDist_nonneg _ _)))
        _ < (ε / M) * M := mul_lt_mul_of_pos_right hexp_lt hM_pos
        _ = ε := div_mul_cancel₀ ε hM_pos.ne'
    simpa only [norm_sub_rev] using hnorm_sub
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy_norm
  have hL_low : Real.exp (-1) • (u N).val ≤ L := by
    have hev : ∀ᶠ k in atTop, Real.exp (-1) • (u N).val ≤ (u k).val :=
      eventually_atTop.mpr ⟨N, fun k hk ↦ by
        have hdk : CStarAlgebra.thompsonDist (u N).val (u k).val ≤ 1 := by
          have h := hN k hk
          rw [ThompsonPoint.dist_eq, CStarAlgebra.thompsonDist_comm (u k).pos (u N).pos] at h
          exact h.le
        exact ((CStarAlgebra.thompsonDist_le_iff (u N).pos (u k).pos zero_le_one).mp hdk).1⟩
    exact ge_of_tendsto hL hev
  have hL_sp : IsStrictlyPositive L :=
    (isStrictlyPositive_smul (Real.exp_pos (-1)) (u N).pos).of_le hL_low
  refine ⟨⟨L, hL_sp⟩, ?_⟩
  rw [Metric.tendsto_atTop]
  have htd := (CStarAlgebra.tendsto_thompsonDist_zero_iff_tendsto_norm
    (fun k ↦ (u k).pos) hL_sp).mpr hL
  rw [Metric.tendsto_atTop] at htd
  intro ε hε
  obtain ⟨K, hK⟩ := htd ε hε
  refine ⟨K, fun k hk ↦ ?_⟩
  have hk' := hK k hk
  rw [ThompsonPoint.dist_eq]
  simpa only [Real.dist_eq, sub_zero,
    abs_of_nonneg (CStarAlgebra.thompsonDist_nonneg _ _)] using hk'

/-- Lemma `\ref{L:Thompson_metric}` (2): `d_T(A + B, C + D) ≤ max(d_T(A, C), d_T(B, D))`. -/
theorem thompsonDist_add_le {A₁ A₂ B₁ B₂ : A}
    (hA₁ : IsStrictlyPositive A₁) (hA₂ : IsStrictlyPositive A₂)
    (hB₁ : IsStrictlyPositive B₁) (hB₂ : IsStrictlyPositive B₂) :
    CStarAlgebra.thompsonDist (A₁ + A₂) (B₁ + B₂) ≤
      max (CStarAlgebra.thompsonDist A₁ B₁) (CStarAlgebra.thompsonDist A₂ B₂) := by
  let r : ℝ := max (CStarAlgebra.thompsonDist A₁ B₁) (CStarAlgebra.thompsonDist A₂ B₂)
  have hr : 0 ≤ r := le_max_of_le_left (CStarAlgebra.thompsonDist_nonneg _ _)
  have h1 := (CStarAlgebra.thompsonDist_le_iff hA₁ hB₁ hr).mp (le_max_left _ _)
  have h2 := (CStarAlgebra.thompsonDist_le_iff hA₂ hB₂ hr).mp (le_max_right _ _)
  refine (CStarAlgebra.thompsonDist_le_iff (isStrictlyPositive_add hA₁ hA₂)
    (isStrictlyPositive_add hB₁ hB₂) hr).mpr ⟨?_, ?_⟩
  · rw [smul_add]
    exact add_le_add h1.1 h2.1
  · rw [smul_add]
    exact add_le_add h1.2 h2.2

/-- Weighted finite-sum contraction bound for `CStarAlgebra.thompsonDist`. -/
theorem thompsonDist_sum_le {n : ℕ} {ω : Fin n → ℝ} (hω_pos : ∀ j, 0 < ω j)
    (hω_sum : ∑ j, ω j = 1) {a b : Fin n → A}
    (ha : ∀ j, IsStrictlyPositive (a j)) (hb : ∀ j, IsStrictlyPositive (b j))
    {r : ℝ} (hr : 0 ≤ r) (hbound : ∀ j, CStarAlgebra.thompsonDist (a j) (b j) ≤ r) :
    CStarAlgebra.thompsonDist (∑ j, ω j • a j) (∑ j, ω j • b j) ≤ r := by
  refine (CStarAlgebra.thompsonDist_le_iff
    (isStrictlyPositive_sum hω_pos hω_sum ha)
    (isStrictlyPositive_sum hω_pos hω_sum hb) hr).mpr ⟨?_, ?_⟩
  · rw [Finset.smul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hj := ((CStarAlgebra.thompsonDist_le_iff (ha j) (hb j) hr).mp (hbound j)).1
    rw [smul_comm]
    exact smul_le_smul_of_nonneg_left hj (hω_pos j).le
  · rw [Finset.smul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hj := ((CStarAlgebra.thompsonDist_le_iff (ha j) (hb j) hr).mp (hbound j)).2
    rw [smul_comm]
    exact smul_le_smul_of_nonneg_left hj (hω_pos j).le

/-- Lemma `\ref{L:Thompson_metric}` (3): `d_T(A^t, B^t) ≤ t * d_T(A, B)` for `t ∈ [0, 1]`. -/
theorem thompsonDist_rpow_le {a b : A} (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    CStarAlgebra.thompsonDist (a ^ t) (b ^ t) ≤ t * CStarAlgebra.thompsonDist a b := by
  let r : ℝ := CStarAlgebra.thompsonDist a b
  have hr : 0 ≤ r := CStarAlgebra.thompsonDist_nonneg a b
  obtain ⟨hlow, hhigh⟩ := CStarAlgebra.thompsonDist_bounds ha hb
  refine (CStarAlgebra.thompsonDist_le_iff (ha.rpow a t) (hb.rpow b t)
    (mul_nonneg ht.1 hr)).mpr ⟨?_, ?_⟩
  · have hstep := CFC.rpow_le_rpow ht hlow
    rw [CStarAlgebra.smul_rpow_of_isStrictlyPositive (Real.exp_pos (-r)) ha t,
      ← Real.exp_mul, neg_mul, mul_comm r t] at hstep
    exact hstep
  · have hstep := CFC.rpow_le_rpow ht hhigh
    rw [CStarAlgebra.smul_rpow_of_isStrictlyPositive (Real.exp_pos r) ha t,
      ← Real.exp_mul, mul_comm r t] at hstep
    exact hstep

/-- Extended power contraction `d_T(A^t, B^t) ≤ |t| * d_T(A, B)` for `t ∈ [-1, 1]`. -/
theorem thompsonDist_rpow_le_abs {a b : A} (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b)
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    CStarAlgebra.thompsonDist (a ^ t) (b ^ t) ≤ |t| * CStarAlgebra.thompsonDist a b := by
  rcases le_or_gt 0 t with ht0 | ht0
  · rw [abs_of_nonneg ht0]
    exact thompsonDist_rpow_le ha hb ⟨ht0, ht.2⟩
  · rw [abs_of_neg ht0]
    have hinv_eq {x : A} (hx : IsStrictlyPositive x) : x ^ t = (x⁻¹ʳ) ^ (-t) :=
      calc x ^ t = (hx.isUnit.unit : A) ^ (-(-t)) := by simp [IsUnit.unit_spec]
        _ = ((hx.isUnit.unit⁻¹ : Aˣ) : A) ^ (-t) :=
            CFC.rpow_neg hx.isUnit.unit (-t) (by simpa [IsUnit.unit_spec] using hx.nonneg)
        _ = (x⁻¹ʳ) ^ (-t) := by rw [← Ring.inverse_unit, IsUnit.unit_spec]
    have hnt : -t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht0], by linarith [ht.1]⟩
    rw [hinv_eq ha, hinv_eq hb]
    have hstep := thompsonDist_rpow_le ha.ringInverse hb.ringInverse hnt
    rwa [CStarAlgebra.thompsonDist_ringInverse ha hb] at hstep

end ThompsonMetricSection

end Papers.arxiv_2407_07438
