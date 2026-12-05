module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabyasachi Chatterjee, "Minmax Trend
   Filtering: Generalizations of Total Variation Denoising via a Local Minmax/Maxmin Formula",
   arXiv:2410.03041 (v4), https://arxiv.org/abs/2410.03041. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03041.Defs
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Discrete Polynomial Projections and Approximation Bounds (`arXiv:2410.03041v4`)

Formalization of discrete orthogonal polynomial estimates, projection diagonal bounds,
shift-invariance on discrete intervals, polynomial approximation in terms of total variation, and
subset monotonicity of `intervalTotalVariation`, proved purely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Basis**: `linearIndependent_monomialVec`, `orthoPolyVec`, `orthoPolyVec_orthogonal`,
  `orthoPolyVec_sub_monomialVec_mem`, `polySubspace_starProjection_eq_sum`.
- **Bounds (`lem:poly1`, `lem:poly2`, `prop:poly`)**: `orthoPolyVec_norm_sq_ge`,
  `orthoPolyVec_abs_le`, `polySubspace_starProjection_single_diag_le`.
- **Shift-invariance & `ℓ^∞` bound**: `localPolyProj_Icc_eq_polySubspace`,
  `localPolyProj_single_diag_le`, `norm_sq_starProjection_polyOnInterval_single`,
  `localPolyProj_norm_inf_le`, `abs_localPolyProj_le_sup`.
- **Approximation (`lem:approxpoly`) & TV monotonicity**: `exists_mem_polySubspace_eq_on_range`,
  `polySubspace_eq_top_of_le`, `abs_le_pow_mul_sum_abs_discreteDiff`,
  `abs_sub_polySubspace_starProjection_le`, `abs_sub_localPolyProj_le`,
  `intervalTotalVariation_mono_subset`.

## Source correspondence

`standalone.tex` (`\label{prop:poly}`, `\label{lem:poly1}`, `\label{lem:poly2}`) and
`standalone_approx.tex` (`\label{lem:approxpoly}`) of `arXiv:2410.03041v4`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2410_03041

open Finset Real
open scoped BigOperators Polynomial

/-! ### 1. Linear Independence and Monic Gram-Schmidt -/

section GramSchmidtBasis

private theorem sum_fin_euclidean_apply {m ι : ℕ} (f : Fin ι → EuclideanSpace ℝ (Fin m))
    (t : Fin m) : (∑ j : Fin ι, f j) t = ∑ j : Fin ι, f j t := by simp

private theorem eq_zero_of_sum_mul_pow_eq_zero {r : ℕ} (c : Fin (r + 1) → ℝ)
    {ι : Type*} (s : Finset ι) (hs : r < s.card) (v : ι → ℝ) (hv : Set.InjOn v s)
    (heval : ∀ i ∈ s, ∑ k : Fin (r + 1), c k * v i ^ k.val = 0) :
    ∀ k : Fin (r + 1), c k = 0 := by
  let P : ℝ[X] := ∑ k : Fin (r + 1), Polynomial.C (c k) * Polynomial.X ^ k.val
  have hdeg_le : P.degree ≤ (r : WithBot ℕ) := (Polynomial.degree_sum_le _ _).trans
    (Finset.sup_le fun k _ ↦ by
      by_cases hck : c k = 0
      · simp [hck]
      · rw [Polynomial.degree_C_mul_X_pow _ hck]
        exact WithBot.coe_le_coe.mpr (Nat.le_of_lt_succ k.isLt))
  have hP0 : P = 0 := Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero s hv
    (lt_of_le_of_lt hdeg_le (WithBot.coe_lt_coe.mpr hs)) fun i hi ↦ by
      simpa [P, Polynomial.eval_finsetSum] using heval i hi
  intro j; have hcoeff : P.coeff j.val = 0 := by rw [hP0, Polynomial.coeff_zero]
  have hmap := map_sum (Polynomial.lcoeff ℝ j.val)
    (fun k : Fin (r + 1) ↦ Polynomial.C (c k) * Polynomial.X ^ k.val) Finset.univ
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow] at hmap
  rw [show P = ∑ k : Fin (r + 1), Polynomial.C (c k) * Polynomial.X ^ k.val from rfl, hmap,
    Finset.sum_eq_single j (fun k _ hkj ↦ by simp [Fin.val_injective.ne hkj.symm])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)] at hcoeff
  simpa using hcoeff

/-- For `r < m`, the discrete monomial vectors `b_0, ..., b_r ∈ ℝ^m` are linearly
independent. -/
theorem linearIndependent_monomialVec {m r : ℕ} (hmr : r < m) :
    LinearIndependent ℝ (fun j : Fin (r + 1) ↦ monomialVec m j.val) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  refine eq_zero_of_sum_mul_pow_eq_zero c Finset.univ (by simpa using hmr)
    (fun t : Fin m ↦ ((t.val + 1 : ℕ) : ℝ))
    (fun t₁ _ t₂ _ h ↦ Fin.ext (by have := Nat.cast_injective (R := ℝ) h; omega)) fun t _ ↦ ?_
  have hct := congr_fun (congr_arg WithLp.ofLp hc) t; rw [sum_fin_euclidean_apply] at hct
  simpa [PiLp.smul_apply, smul_eq_mul, monomialVec_apply] using hct

/-- Discrete orthogonal polynomial vectors `b̃_0, ..., b̃_r ∈ ℝ^m` obtained by Gram-Schmidt
orthogonalization of `b_0, ..., b_r`. -/
noncomputable def orthoPolyVec (m r : ℕ) (j : Fin (r + 1)) : EuclideanSpace ℝ (Fin m) :=
  InnerProductSpace.gramSchmidt ℝ (fun k : Fin (r + 1) ↦ monomialVec m k.val) j

theorem orthoPolyVec_def (m r : ℕ) (j : Fin (r + 1)) : orthoPolyVec m r j =
    InnerProductSpace.gramSchmidt ℝ (fun k : Fin (r + 1) ↦ monomialVec m k.val) j := by
  rw [orthoPolyVec]

theorem orthoPolyVec_zero (m r : ℕ) :
    orthoPolyVec m r ⟨0, Nat.zero_lt_succ r⟩ = monomialVec m 0 := by
  rw [orthoPolyVec_def]; exact InnerProductSpace.gramSchmidt_bot ℝ _

theorem orthoPolyVec_orthogonal {m r : ℕ} {j k : Fin (r + 1)} (hjk : j ≠ k) :
    inner ℝ (orthoPolyVec m r j) (orthoPolyVec m r k) = 0 := by
  rw [orthoPolyVec_def, orthoPolyVec_def]; exact InnerProductSpace.gramSchmidt_orthogonal ℝ _ hjk

theorem orthoPolyVec_ne_zero {m r : ℕ} (hmr : r < m) (j : Fin (r + 1)) :
    orthoPolyVec m r j ≠ 0 := by
  rw [orthoPolyVec_def]
  exact InnerProductSpace.gramSchmidt_ne_zero j (linearIndependent_monomialVec hmr)

theorem orthoPolyVec_mem_polySubspace (m r : ℕ) (j : Fin (r + 1)) :
    orthoPolyVec m r j ∈ polySubspace m r := by
  rw [orthoPolyVec_def, polySubspace_def]; exact Submodule.span_mono (Set.image_subset_range _ _)
    (InnerProductSpace.gramSchmidt_mem_span ℝ _ (le_rfl : j ≤ j))

theorem span_orthoPolyVec_eq (m r : ℕ) :
    Submodule.span ℝ (Set.range (orthoPolyVec m r)) = polySubspace m r := by
  have hfn : orthoPolyVec m r = InnerProductSpace.gramSchmidt ℝ
      (fun k : Fin (r + 1) ↦ monomialVec m k.val) := funext (orthoPolyVec_def m r)
  rw [hfn, polySubspace_def]; exact InnerProductSpace.span_gramSchmidt ℝ _

theorem orthoPolyVec_sub_monomialVec_mem (m r : ℕ) (j : Fin (r + 1)) :
    monomialVec m j.val - orthoPolyVec m r j ∈
      Submodule.span ℝ ((fun k : Fin (r + 1) ↦ monomialVec m k.val) '' Set.Iio j) := by
  rw [orthoPolyVec_def, ← InnerProductSpace.span_gramSchmidt_Iio ℝ
    (fun k : Fin (r + 1) ↦ monomialVec m k.val) j]
  have hgs := InnerProductSpace.gramSchmidt_def' ℝ (fun k : Fin (r + 1) ↦ monomialVec m k.val) j
  rw [sub_eq_of_eq_add (hgs.trans (add_comm _ _))]
  refine Submodule.sum_mem _ fun i hi ↦ ?_; rw [Submodule.starProjection_singleton]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, Finset.mem_Iio.mp hi, rfl⟩)

private theorem span_Iio_eq_polySubspace {m r : ℕ} {j : Fin (r + 1)} (hj : 0 < j.val) :
    Submodule.span ℝ ((fun k : Fin (r + 1) ↦ monomialVec m k.val) '' Set.Iio j) =
      polySubspace m (j.val - 1) := by
  rw [polySubspace_def]; refine Submodule.span_eq_span ?_ ?_
  · rintro _ ⟨k, hk, rfl⟩
    exact Submodule.subset_span ⟨⟨k.val, by have : k.val < j.val := hk; omega⟩, rfl⟩
  · rintro _ ⟨k, rfl⟩
    exact Submodule.subset_span ⟨⟨k.val, by omega⟩, Fin.mk_lt_mk.mpr (by omega), rfl⟩

theorem orthoPolyVec_eq_sub_starProjection {m r : ℕ} {j : Fin (r + 1)} (hj : 0 < j.val) :
    orthoPolyVec m r j =
      monomialVec m j.val - (polySubspace m (j.val - 1)).starProjection (monomialVec m j.val) := by
  have hmem : monomialVec m j.val - orthoPolyVec m r j ∈ polySubspace m (j.val - 1) := by
    rw [← span_Iio_eq_polySubspace hj]; exact orthoPolyVec_sub_monomialVec_mem m r j
  have hortho : monomialVec m j.val - (monomialVec m j.val - orthoPolyVec m r j) ∈
      (polySubspace m (j.val - 1))ᗮ := by
    rw [sub_sub_cancel, ← span_Iio_eq_polySubspace hj, ← InnerProductSpace.span_gramSchmidt_Iio ℝ
      (fun k : Fin (r + 1) ↦ monomialVec m k.val) j, Submodule.mem_orthogonal]
    intro w hw; induction hw using Submodule.span_induction with
    | mem _ hx => obtain ⟨k, hk, rfl⟩ := hx; exact orthoPolyVec_orthogonal hk.ne
    | zero => simp
    | add _ _ _ _ hx hy => simp [inner_add_left, hx, hy]
    | smul _ _ _ hx => simp [inner_smul_left, hx]
  rw [Submodule.eq_starProjection_of_mem_orthogonal hmem hortho, sub_sub_cancel]

private theorem exists_coeffs_span_subset {m r : ℕ} (s : Finset (Fin (r + 1)))
    {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ Submodule.span ℝ
      ((fun k : Fin (r + 1) ↦ monomialVec m k.val) '' (s : Set (Fin (r + 1))))) :
    ∃ b : Fin (r + 1) → ℝ, u = ∑ k ∈ s, b k • monomialVec m k.val := by
  induction hu using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨k, hk, rfl⟩ := hx; exact ⟨fun t ↦ if t = k then 1 else 0, (Finset.sum_eq_single k
      (fun t _ htk ↦ by simp [htk]) (fun hk' ↦ absurd hk hk') |>.trans (by simp)).symm⟩
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨bx, rfl⟩ := hx; obtain ⟨by_, rfl⟩ := hy
    exact ⟨bx + by_, by simp [add_smul, Finset.sum_add_distrib]⟩
  | smul c _ _ hx =>
    obtain ⟨bx, rfl⟩ := hx; exact ⟨fun k ↦ c * bx k, by simp [Finset.smul_sum, smul_smul]⟩

theorem exists_coeffs_orthoPolyVec (m r : ℕ) (j : Fin (r + 1)) :
    ∃ a : Fin (r + 1) → ℝ, a j = 1 ∧ (∀ k : Fin (r + 1), j < k → a k = 0) ∧
      orthoPolyVec m r j = ∑ k : Fin (r + 1), a k • monomialVec m k.val := by
  have hmem : monomialVec m j.val - orthoPolyVec m r j ∈ Submodule.span ℝ
      ((fun k : Fin (r + 1) ↦ monomialVec m k.val) '' (Finset.Iio j : Set (Fin (r + 1)))) := by
    simpa only [Finset.coe_Iio] using orthoPolyVec_sub_monomialVec_mem m r j
  obtain ⟨b, hb⟩ := exists_coeffs_span_subset (Finset.Iio j) hmem
  refine ⟨fun k ↦ if k = j then 1 else if k < j then -b k else 0, by simp,
    fun k hjk ↦ by simp [ne_of_gt hjk, not_lt_of_gt hjk], ?_⟩
  rw [show orthoPolyVec m r j = monomialVec m j.val -
      ∑ k ∈ Finset.Iio j, b k • monomialVec m k.val by rw [← hb, sub_sub_cancel],
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  simp only [↓reduceIte, one_smul, sub_eq_add_neg, ← Finset.sum_neg_distrib, add_right_inj]
  refine Finset.sum_subset_zero_on_sdiff
    (fun k hk ↦ Finset.mem_erase.mpr ⟨(Finset.mem_Iio.mp hk).ne, Finset.mem_univ _⟩)
    (fun k hk ↦ by
      simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_Iio] at hk; simp [hk.1.1, hk.2])
    (fun k hk ↦ by have hkj := Finset.mem_Iio.mp hk; simp [hkj.ne, hkj, neg_smul])

/-- Orthogonal projection onto `polySubspace m r` expanded in the Gram-Schmidt basis `b̃_j` when
`r < m`. -/
theorem polySubspace_starProjection_eq_sum {m r : ℕ} (hmr : r < m)
    (y : EuclideanSpace ℝ (Fin m)) :
    (polySubspace m r).starProjection y =
      ∑ j : Fin (r + 1),
        (inner ℝ (orthoPolyVec m r j) y / ‖orthoPolyVec m r j‖ ^ 2) • orthoPolyVec m r j := by
  refine Submodule.eq_starProjection_of_mem_orthogonal
    (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (orthoPolyVec_mem_polySubspace m r j)) ?_
  rw [← span_orthoPolyVec_eq m r, Submodule.mem_orthogonal]; intro w hw
  induction hw using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨k, rfl⟩ := hx
    rw [inner_sub_right, sub_eq_zero]; simp only [inner_sum, inner_smul_right]
    rw [Finset.sum_eq_single k (fun j _ hjk ↦ by rw [orthoPolyVec_orthogonal hjk.symm, mul_zero])
      (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    have hne : ‖orthoPolyVec m r k‖ ≠ 0 := norm_ne_zero_iff.mpr (orthoPolyVec_ne_zero hmr k)
    rw [real_inner_self_eq_norm_sq]; field_simp [hne]
  | zero => simp
  | add _ _ _ _ hx hz => simp [inner_add_left, hx, hz]
  | smul _ _ _ hx => simp [inner_smul_left, hx]

end GramSchmidtBasis

/-! ### 2. Coercivity on `[0, 1]` and Riemann Sum Comparison -/

section CoercivityRiemann

private noncomputable def unitPolyEval {r : ℕ} (c : EuclideanSpace ℝ (Fin (r + 1)))
    (x : ℝ) : ℝ := ∑ u : Fin (r + 1), c u * x ^ u.val

private theorem unitPolyEval_continuous {r : ℕ} (c : EuclideanSpace ℝ (Fin (r + 1))) :
    Continuous (unitPolyEval c) :=
  continuous_finsetSum _ fun u _ ↦ Continuous.mul continuous_const (continuous_pow u.val)

private theorem sum_abs_sq_le_card_norm_sq {r : ℕ} (c : EuclideanSpace ℝ (Fin (r + 1))) :
    (∑ u : Fin (r + 1), |c u|) ^ 2 ≤ (r + 1 : ℝ) * ‖c‖ ^ 2 := by
  simpa [Finset.card_univ, Fintype.card_fin, EuclideanSpace.real_norm_sq_eq, sq_abs] using
    sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (r + 1)))) (f := fun u ↦ |c u|)

private theorem abs_unitPolyEval_le_sum_abs {r : ℕ} (c : EuclideanSpace ℝ (Fin (r + 1)))
    {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) : |unitPolyEval c z| ≤ ∑ u : Fin (r + 1), |c u| :=
  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ ↦ by
    rw [abs_mul, abs_pow]; exact mul_le_of_le_one_right (abs_nonneg _)
      (pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith [hz.1], hz.2⟩)))

private theorem exists_pos_le_integral_sq_unitPoly (r : ℕ) :
    ∃ κ > 0, ∀ c : EuclideanSpace ℝ (Fin (r + 1)),
      κ * ‖c‖ ^ 2 ≤ ∫ x in (0 : ℝ)..1, (unitPolyEval c x) ^ 2 := by
  let J : EuclideanSpace ℝ (Fin (r + 1)) → ℝ := fun c ↦ ∫ x in (0 : ℝ)..1, (unitPolyEval c x) ^ 2
  have hJ_cont : Continuous J := by
    have hJ_eq : J = fun c ↦ ∑ u : Fin (r + 1), ∑ v : Fin (r + 1),
        (c u * c v) * ∫ x in (0 : ℝ)..1, x ^ (u.val + v.val) := by
      ext c
      have hexp : ∀ x : ℝ, (unitPolyEval c x) ^ 2 = ∑ u : Fin (r + 1),
          ∑ v : Fin (r + 1), (c u * c v) * x ^ (u.val + v.val) := fun x ↦ by
        rw [sq, unitPolyEval, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by rw [pow_add]; ring
      simp only [J, hexp]
      have h1 : ∀ u : Fin (r + 1), IntervalIntegrable
          (fun x : ℝ ↦ ∑ v : Fin (r + 1), c u * c v * x ^ (u.val + v.val))
          MeasureTheory.volume 0 1 := fun u ↦
        (continuous_finsetSum _ fun v _ ↦
          continuous_const.mul (continuous_pow (u.val + v.val))).intervalIntegrable 0 1
      rw [intervalIntegral.integral_finsetSum fun u _ ↦ h1 u]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have h2 : ∀ v : Fin (r + 1), IntervalIntegrable
          (fun x : ℝ ↦ c u * c v * x ^ (u.val + v.val)) MeasureTheory.volume 0 1 := fun v ↦
        (continuous_const.mul (continuous_pow (u.val + v.val))).intervalIntegrable 0 1
      rw [intervalIntegral.integral_finsetSum fun v _ ↦ h2 v]
      exact Finset.sum_congr rfl fun v _ ↦ intervalIntegral.integral_const_mul _ _
    rw [hJ_eq]; exact continuous_finsetSum _ fun u _ ↦ continuous_finsetSum _ fun v _ ↦
      Continuous.mul ((PiLp.continuous_apply 2 _ u).mul (PiLp.continuous_apply 2 _ v))
        continuous_const
  have hJ_pos : ∀ c ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (r + 1))) 1, 0 < J c := by
    intro c hc; rw [mem_sphere_zero_iff_norm] at hc
    refine intervalIntegral.integral_pos zero_lt_one
      ((unitPolyEval_continuous c).pow 2).continuousOn (fun _ _ ↦ sq_nonneg _) ?_
    by_contra hle; push Not at hle; let nodes : Fin (r + 1) → ℝ := fun k ↦ (k.val : ℝ) / (r + 1 : ℝ)
    have hc0 : c = 0 := by
      ext u; refine eq_zero_of_sum_mul_pow_eq_zero c Finset.univ (by simp) nodes
        (fun k₁ _ k₂ _ h ↦ Fin.ext (Nat.cast_injective
          ((div_left_inj₀ (by positivity : (r + 1 : ℝ) ≠ 0)).mp h)))
        (fun k _ ↦ sq_eq_zero_iff.mp (le_antisymm (hle (nodes k) ⟨by positivity,
          (div_le_one (by positivity)).mpr (by exact_mod_cast k.isLt.le)⟩) (sq_nonneg _))) u
    rw [hc0, norm_zero] at hc; exact one_ne_zero hc.symm
  have hne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (r + 1))) 1).Nonempty :=
    ⟨EuclideanSpace.single ⟨0, Nat.zero_lt_succ r⟩ (1 : ℝ), by
      rw [mem_sphere_zero_iff_norm, PiLp.norm_single]; simp⟩
  obtain ⟨c₀, hc₀, hmin⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin (r + 1))) 1).exists_isMinOn
    hne hJ_cont.continuousOn
  refine ⟨J c₀, hJ_pos c₀ hc₀, fun c ↦ ?_⟩
  by_cases hc : c = 0
  · subst hc; simp [intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _]
  · let u : EuclideanSpace ℝ (Fin (r + 1)) := (‖c‖⁻¹) • c
    have hnorm_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    have hu_mem : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (r + 1))) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnorm_pos.ne']
    have hJ_scale : J c = ‖c‖ ^ 2 * J u := by
      have hev : ∀ x : ℝ, (unitPolyEval c x) ^ 2 = ‖c‖ ^ 2 * (unitPolyEval u x) ^ 2 := fun x ↦ by
        rw [← mul_pow]; congr 1; simp only [unitPolyEval, u, PiLp.smul_apply, smul_eq_mul,
          Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by field_simp [hnorm_pos.ne']
      simp_rw [J, hev, intervalIntegral.integral_const_mul]
    change J c₀ * ‖c‖ ^ 2 ≤ J c; rw [hJ_scale, mul_comm (J c₀)]
    exact mul_le_mul_of_nonneg_left (hmin hu_mem) (sq_nonneg _)

private theorem abs_pow_sub_pow_le {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) (u : ℕ) : |x ^ u - y ^ u| ≤ (u : ℝ) * |x - y| := by
  induction u with
  | zero => simp
  | succ k ih =>
    have h1 : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
    have h2 : |y ^ k| ≤ 1 :=
      (abs_pow _ _).trans_le (pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith [hy.1], hy.2⟩))
    calc |x ^ (k + 1) - y ^ (k + 1)|
        = |x * (x ^ k - y ^ k) + (x - y) * y ^ k| := by ring_nf
      _ ≤ |x| * |x ^ k - y ^ k| + |x - y| * |y ^ k| :=
          (abs_add_le _ _).trans_eq (by simp only [abs_mul])
      _ ≤ 1 * ((k : ℝ) * |x - y|) + |x - y| * 1 := by gcongr
      _ = ((k + 1 : ℕ) : ℝ) * |x - y| := by push_cast; ring

private theorem abs_unitPolyEval_sq_sub_le {r : ℕ} (c : EuclideanSpace ℝ (Fin (r + 1)))
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |(unitPolyEval c x) ^ 2 - (unitPolyEval c y) ^ 2| ≤
      2 * (r + 1 : ℝ) ^ 2 * |x - y| * ‖c‖ ^ 2 := by
  have hdiff : |unitPolyEval c x - unitPolyEval c y| ≤
      (r + 1 : ℝ) * |x - y| * ∑ u : Fin (r + 1), |c u| :=
    calc |unitPolyEval c x - unitPolyEval c y|
        = |∑ u : Fin (r + 1), c u * (x ^ u.val - y ^ u.val)| := by
          simp only [unitPolyEval, ← Finset.sum_sub_distrib, mul_sub]
      _ ≤ ∑ u : Fin (r + 1), |c u| * ((r + 1 : ℝ) * |x - y|) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ ↦ by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((abs_pow_sub_pow_le hx hy u.val).trans
              (mul_le_mul_of_nonneg_right (by exact_mod_cast u.isLt.le) (abs_nonneg _)))
              (abs_nonneg _))
      _ = (r + 1 : ℝ) * |x - y| * ∑ u : Fin (r + 1), |c u| := by rw [← Finset.sum_mul]; ring
  have hsum : |unitPolyEval c x + unitPolyEval c y| ≤ 2 * ∑ u : Fin (r + 1), |c u| :=
    (abs_add_le _ _).trans ((add_le_add (abs_unitPolyEval_le_sum_abs c hx)
      (abs_unitPolyEval_le_sum_abs c hy)).trans_eq (by ring))
  calc |(unitPolyEval c x) ^ 2 - (unitPolyEval c y) ^ 2|
      = |unitPolyEval c x - unitPolyEval c y| * |unitPolyEval c x + unitPolyEval c y| := by
        rw [← abs_mul]; ring_nf
    _ ≤ ((r + 1 : ℝ) * |x - y| * ∑ u : Fin (r + 1), |c u|) * (2 * ∑ u : Fin (r + 1), |c u|) :=
        mul_le_mul hdiff hsum (abs_nonneg _) (by positivity)
    _ = 2 * (r + 1 : ℝ) * |x - y| * (∑ u : Fin (r + 1), |c u|) ^ 2 := by ring
    _ ≤ 2 * (r + 1 : ℝ) * |x - y| * ((r + 1 : ℝ) * ‖c‖ ^ 2) := by
        gcongr; exact sum_abs_sq_le_card_norm_sq c
    _ = 2 * (r + 1 : ℝ) ^ 2 * |x - y| * ‖c‖ ^ 2 := by ring

private theorem abs_integral_unitPoly_sq_sub_riemann_le (r : ℕ) {m : ℕ} (hm : 0 < m)
    (c : EuclideanSpace ℝ (Fin (r + 1))) :
    |(∫ x in (0 : ℝ)..1, (unitPolyEval c x) ^ 2) -
        (1 / (m : ℝ)) * ∑ t : Fin m, (unitPolyEval c (((t.val + 1 : ℕ) : ℝ) / m)) ^ 2| ≤
      (2 * ((r + 1 : ℝ) ^ 2) / (m : ℝ)) * ‖c‖ ^ 2 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let pts : ℕ → ℝ := fun k ↦ (k : ℝ) / (m : ℝ)
  have hlen : ∀ t : Fin m, pts (t.val + 1) - pts t.val = 1 / (m : ℝ) := fun t ↦ by
    simp only [pts, Nat.cast_add, Nat.cast_one]; ring
  have hpts_le : ∀ t : Fin m, pts t.val ≤ pts (t.val + 1) := fun t ↦ by
    simp only [pts]; gcongr; exact Nat.le_succ _
  have hsub_eq : (∫ x in (0 : ℝ)..1, (unitPolyEval c x) ^ 2) -
      (1 / (m : ℝ)) * ∑ t : Fin m, (unitPolyEval c (((t.val + 1 : ℕ) : ℝ) / m)) ^ 2 =
      ∑ t : Fin m, ∫ x in (pts t.val)..(pts (t.val + 1)),
        ((unitPolyEval c x) ^ 2 - (unitPolyEval c (pts (t.val + 1))) ^ 2) := by
    have hadj := intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume)
      (f := fun x ↦ (unitPolyEval c x) ^ 2) (a := pts) (n := m)
      (fun k _ ↦ ((unitPolyEval_continuous c).pow 2).intervalIntegrable _ _)
    rw [show pts 0 = 0 by simp [pts], show pts m = 1 by simp [pts, div_self hm_pos.ne']] at hadj
    change (∫ x in (0 : ℝ)..1, (unitPolyEval c x) ^ 2) -
        (1 / (m : ℝ)) * ∑ t : Fin m, (unitPolyEval c (pts (t.val + 1))) ^ 2 = _
    rw [← hadj, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
    rw [show ∑ t : Fin m, (1 / (m : ℝ)) * (unitPolyEval c (pts (t.val + 1))) ^ 2 = ∑ t : Fin m,
        ∫ _ in (pts t.val)..(pts (t.val + 1)), (unitPolyEval c (pts (t.val + 1))) ^ 2 from
      Finset.sum_congr rfl fun t _ ↦ by
        rw [intervalIntegral.integral_const, smul_eq_mul, hlen t, mul_comm],
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ (intervalIntegral.integral_sub
      (((unitPolyEval_continuous c).pow 2).intervalIntegrable _ _) intervalIntegrable_const).symm
  rw [hsub_eq]
  calc |∑ t : Fin m, ∫ x in (pts t.val)..(pts (t.val + 1)),
          ((unitPolyEval c x) ^ 2 - (unitPolyEval c (pts (t.val + 1))) ^ 2)|
      ≤ ∑ t : Fin m, ∫ x in (pts t.val)..(pts (t.val + 1)),
          |(unitPolyEval c x) ^ 2 - (unitPolyEval c (pts (t.val + 1))) ^ 2| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ ↦
          intervalIntegral.abs_integral_le_integral_abs (hpts_le t))
    _ ≤ ∑ t : Fin m, ∫ _ in (pts t.val)..(pts (t.val + 1)),
          (2 * (r + 1 : ℝ) ^ 2 * (1 / (m : ℝ)) * ‖c‖ ^ 2) := by
        refine Finset.sum_le_sum fun t _ ↦ intervalIntegral.integral_mono_on (hpts_le t)
          ((((unitPolyEval_continuous c).pow 2).sub continuous_const).abs.intervalIntegrable _ _ :
            IntervalIntegrable (fun x ↦ |(unitPolyEval c x) ^ 2 -
              (unitPolyEval c (pts (t.val + 1))) ^ 2|)
              MeasureTheory.volume (pts t.val) (pts (t.val + 1)))
          intervalIntegrable_const fun x hx ↦ ?_
        have hpt_in : pts (t.val + 1) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨by simp only [pts]; positivity, (div_le_one hm_pos).mpr (by exact_mod_cast t.isLt)⟩
        have hx01 : x ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨(by simp only [pts]; positivity : 0 ≤ pts t.val).trans hx.1, hx.2.trans hpt_in.2⟩
        have hdist : |x - pts (t.val + 1)| ≤ 1 / (m : ℝ) :=
          abs_le.mpr ⟨by linarith [hx.1, hlen t], (sub_nonpos.mpr hx.2).trans (by positivity)⟩
        exact (abs_unitPolyEval_sq_sub_le c hx01 hpt_in).trans (by gcongr)
    _ = (2 * ((r + 1 : ℝ) ^ 2) / (m : ℝ)) * ‖c‖ ^ 2 := by
        simp only [intervalIntegral.integral_const, smul_eq_mul, hlen, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hm_pos.ne']

private theorem exists_coercive_riemann_poly (r : ℕ) :
    ∃ κ > 0, ∃ M : ℕ, r + 1 < M ∧ ∀ m : ℕ, M ≤ m →
      ∀ c : EuclideanSpace ℝ (Fin (r + 1)), (κ / 2) * ‖c‖ ^ 2 ≤
        (1 / (m : ℝ)) * ∑ t : Fin m, (unitPolyEval c (((t.val + 1 : ℕ) : ℝ) / m)) ^ 2 := by
  obtain ⟨κ, hκ, hInt⟩ := exists_pos_le_integral_sq_unitPoly r
  refine ⟨κ, hκ, Nat.ceil (4 * (r + 1 : ℝ) ^ 2 / κ) + r + 2, by omega, fun m hm c ↦ ?_⟩
  have hm_pos : 0 < m := by omega
  have hm_real_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have herr_const : 2 * ((r + 1 : ℝ) ^ 2) / (m : ℝ) ≤ κ / 2 := by
    have hceil : 4 * (r + 1 : ℝ) ^ 2 / κ ≤ (m : ℝ) := (Nat.le_ceil _).trans
      (by exact_mod_cast (by omega : Nat.ceil (4 * (r + 1 : ℝ) ^ 2 / κ) ≤ m))
    rw [div_le_div_iff₀ hm_real_pos zero_lt_two]; linarith [(div_le_iff₀ hκ).mp hceil]
  have hlower := (abs_le.mp (abs_integral_unitPoly_sq_sub_riemann_le r hm_pos c)).2
  nlinarith [hInt c, sq_nonneg ‖c‖]

end CoercivityRiemann

/-! ### 3. Norm Lower/Upper Bounds and Projection Diagonal Bound -/

section PolyBounds

private theorem orthoPolyVec_eval_as_unitPoly {m r : ℕ} (hm : 0 < m)
    (a : Fin (r + 1) → ℝ) (v : EuclideanSpace ℝ (Fin m))
    (hv : v = ∑ k : Fin (r + 1), a k • monomialVec m k.val) :
    let c : EuclideanSpace ℝ (Fin (r + 1)) := WithLp.toLp 2 fun k ↦ a k * (m : ℝ) ^ k.val
    ∀ t : Fin m, v t = unitPolyEval c (((t.val + 1 : ℕ) : ℝ) / m) := by
  intro c t; have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  rw [hv, sum_fin_euclidean_apply]; simp only [unitPolyEval, PiLp.smul_apply, smul_eq_mul,
    monomialVec_apply, c]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [div_pow, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero k.val hm_ne)]

/-- Lemma `lem:poly1`: for `r < m`, `‖b̃_j‖^2 ≥ c_r * m^{2j + 1}` for all `0 ≤ j ≤ r`. -/
theorem orthoPolyVec_norm_sq_ge (r : ℕ) :
    ∃ c > 0, ∀ m : ℕ, r < m → ∀ j : Fin (r + 1),
      c * (m : ℝ) ^ (2 * j.val + 1) ≤ ‖orthoPolyVec m r j‖ ^ 2 := by
  obtain ⟨κ, hκ, M, hMr, hRiem⟩ := exists_coercive_riemann_poly r
  let S : Finset (ℕ × Fin (r + 1)) := Finset.Ico (r + 1) M ×ˢ Finset.univ
  have hSne : S.Nonempty := ⟨(r + 1, ⟨0, Nat.zero_lt_succ r⟩),
    Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, hMr⟩, Finset.mem_univ _⟩⟩
  let ratio : ℕ × Fin (r + 1) → ℝ :=
    fun p ↦ ‖orthoPolyVec p.1 r p.2‖ ^ 2 / (p.1 : ℝ) ^ (2 * p.2.val + 1)
  have hcfin_pos : 0 < S.inf' hSne ratio := by
    rw [Finset.lt_inf'_iff]; intro p hp
    have hrm : r < p.1 := (Finset.mem_Ico.mp (Finset.mem_product.mp hp).1).1
    exact div_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (orthoPolyVec_ne_zero hrm p.2)))
      (pow_pos (by exact_mod_cast lt_of_le_of_lt (Nat.zero_le r) hrm) _)
  refine ⟨min (κ / 2) (S.inf' hSne ratio), lt_min (half_pos hκ) hcfin_pos, fun m hrm j ↦ ?_⟩
  by_cases hmM : M ≤ m
  · have hm_pos : 0 < m := lt_of_le_of_lt (Nat.zero_le r) hrm
    have hm_real_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
    obtain ⟨a, haj, _, ha_eq⟩ := exists_coeffs_orthoPolyVec m r j
    let coeff : EuclideanSpace ℝ (Fin (r + 1)) := WithLp.toLp 2 fun k ↦ a k * (m : ℝ) ^ k.val
    have heval := orthoPolyVec_eval_as_unitPoly hm_pos a (orthoPolyVec m r j) ha_eq
    have hcoeff_ge : (m : ℝ) ^ (2 * j.val) ≤ ‖coeff‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact (show (m : ℝ) ^ (2 * j.val) = (coeff j) ^ 2 by
        simp only [coeff, haj, one_mul, ← pow_mul, mul_comm j.val 2]) ▸
        Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
    have hmul : (κ / 2) * (m : ℝ) ^ (2 * j.val) ≤ (1 / (m : ℝ)) * ‖orthoPolyVec m r j‖ ^ 2 := by
      have hn : ‖orthoPolyVec m r j‖ ^ 2 =
          ∑ t : Fin m, (unitPolyEval coeff (((t.val + 1 : ℕ) : ℝ) / m)) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]; exact Finset.sum_congr rfl fun t _ ↦ by rw [heval t]
      rw [hn]
      exact (mul_le_mul_of_nonneg_left hcoeff_ge (half_pos hκ).le).trans (hRiem m hmM coeff)
    have hfinal : (κ / 2) * (m : ℝ) ^ (2 * j.val + 1) ≤ ‖orthoPolyVec m r j‖ ^ 2 := by
      rw [pow_succ, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right hmul hm_real_pos.le).trans_eq (by
        field_simp [hm_real_pos.ne'])
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_nonneg hm_real_pos.le _)).trans hfinal
  · have hm_pos : (0 : ℝ) < (m : ℝ) ^ (2 * j.val + 1) :=
      pow_pos (by exact_mod_cast lt_of_le_of_lt (Nat.zero_le r) hrm) _
    have hmem : (m, j) ∈ S := Finset.mem_product.mpr
      ⟨Finset.mem_Ico.mpr ⟨hrm, lt_of_not_ge hmM⟩, Finset.mem_univ j⟩
    have hinf_le : S.inf' hSne ratio ≤ ratio (m, j) := Finset.inf'_le ratio hmem
    have hratio_ge : S.inf' hSne ratio * (m : ℝ) ^ (2 * j.val + 1) ≤
        ‖orthoPolyVec m r j‖ ^ 2 := (le_div_iff₀ hm_pos).mp hinf_le
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hm_pos.le).trans hratio_ge

private theorem norm_sq_monomialVec_le {m j : ℕ} :
    ‖monomialVec m j‖ ^ 2 ≤ (m : ℝ) * (m : ℝ) ^ (2 * j) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  calc ∑ t : Fin m, (monomialVec m j t) ^ 2 ≤ ∑ _ : Fin m, ((m : ℝ) ^ j) ^ 2 :=
        Finset.sum_le_sum fun t _ ↦ by
          simp only [monomialVec_apply]; rw [sq_le_sq₀ (by positivity) (by positivity)]
          exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast t.isLt) j
    _ = (m : ℝ) * (m : ℝ) ^ (2 * j) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← pow_mul,
          mul_comm j 2]

private theorem norm_sq_orthoPolyVec_le {m r : ℕ} (j : Fin (r + 1)) :
    ‖orthoPolyVec m r j‖ ^ 2 ≤ ‖monomialVec m j.val‖ ^ 2 := by
  by_cases hj0 : j.val = 0
  · rw [show j = ⟨0, Nat.zero_lt_succ r⟩ from Fin.ext hj0, orthoPolyVec_zero]
  · have hdecomp := orthoPolyVec_eq_sub_starProjection (m := m) (r := r) (Nat.pos_of_ne_zero hj0)
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (orthoPolyVec m r j)
      ((polySubspace m (j.val - 1)).starProjection (monomialVec m j.val)) (by
        rw [hdecomp]; exact Submodule.starProjection_inner_eq_zero _ _
          (Submodule.starProjection_apply_mem _ _))
    rw [show orthoPolyVec m r j + (polySubspace m (j.val - 1)).starProjection
      (monomialVec m j.val) = monomialVec m j.val by rw [hdecomp, sub_add_cancel]] at hpyth
    linarith [sq_nonneg ‖(polySubspace m (j.val - 1)).starProjection (monomialVec m j.val)‖]

/-- Lemma `lem:poly2`: for all `m`, `0 ≤ j ≤ r`, and `i : Fin m`, `|b̃_j(i)| ≤ C_r * m^j`. -/
theorem orthoPolyVec_abs_le (r : ℕ) :
    ∃ C > 0, ∀ m : ℕ, ∀ j : Fin (r + 1), ∀ i : Fin m,
      |orthoPolyVec m r j i| ≤ C * (m : ℝ) ^ j.val := by
  obtain ⟨κ, hκ, M, _, hRiem⟩ := exists_coercive_riemann_poly r
  let Cbig : ℝ := max (Real.sqrt (M : ℝ)) (1 + Real.sqrt (2 * (r + 1 : ℝ) / κ))
  refine ⟨Cbig, lt_of_lt_of_le (by positivity) (le_max_right _ _), fun m j i ↦ ?_⟩
  have hm_pos : 0 < m := Fin.pos i
  have hm_real_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  by_cases hmM : M ≤ m
  · by_cases hj0 : j.val = 0
    · rw [show j = ⟨0, Nat.zero_lt_succ r⟩ from Fin.ext hj0, orthoPolyVec_zero]
      simp only [monomialVec_apply, pow_zero, abs_one, mul_one]
      exact (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans (le_max_right _ _)
    · have hj_pos : 0 < j.val := Nat.pos_of_ne_zero hj0
      let v := (polySubspace m (j.val - 1)).starProjection (monomialVec m j.val)
      have hv_norm : ‖v‖ ^ 2 ≤ (m : ℝ) * (m : ℝ) ^ (2 * j.val) :=
        ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
          (Submodule.norm_starProjection_apply_le _ _)).trans norm_sq_monomialVec_le
      have hv_sub : v ∈ Submodule.span ℝ ((fun k : Fin (r + 1) ↦ monomialVec m k.val) ''
          ((Finset.univ : Finset (Fin (r + 1))) : Set (Fin (r + 1)))) := by
        rw [Finset.coe_univ, Set.image_univ, ← polySubspace_def]
        exact polySubspace_mono (by omega : j.val - 1 ≤ r) (Submodule.starProjection_apply_mem _ _)
      obtain ⟨a, ha_eq⟩ := exists_coeffs_span_subset Finset.univ hv_sub
      let coeff : EuclideanSpace ℝ (Fin (r + 1)) := WithLp.toLp 2 fun k ↦ a k * (m : ℝ) ^ k.val
      have heval := orthoPolyVec_eval_as_unitPoly hm_pos a v ha_eq
      have hcoeff_sq : ‖coeff‖ ^ 2 ≤ (2 / κ) * (m : ℝ) ^ (2 * j.val) := by
        have hns : ∑ t : Fin m, (unitPolyEval coeff (((t.val + 1 : ℕ) : ℝ) / m)) ^ 2 = ‖v‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq]
          exact Finset.sum_congr rfl fun t _ ↦ congrArg (· ^ 2) (heval t).symm
        have h1 : (κ / 2) * ‖coeff‖ ^ 2 ≤ (m : ℝ) ^ (2 * j.val) := by
          refine (hRiem m hmM coeff).trans ?_; rw [hns]
          exact (mul_le_mul_of_nonneg_left hv_norm (by positivity)).trans_eq
            (by field_simp [hm_real_pos.ne'])
        calc ‖coeff‖ ^ 2 = (2 / κ) * ((κ / 2) * ‖coeff‖ ^ 2) := by field_simp [hκ.ne']
          _ ≤ (2 / κ) * (m : ℝ) ^ (2 * j.val) := mul_le_mul_of_nonneg_left h1 (by positivity)
      have hpt : ((i.val + 1 : ℕ) : ℝ) / m ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hm_real_pos).mpr (by exact_mod_cast i.isLt)⟩
      have hvi_sq : (v i) ^ 2 ≤ (2 * (r + 1 : ℝ) / κ) * (m : ℝ) ^ (2 * j.val) :=
        calc (v i) ^ 2 = |v i| ^ 2 := (sq_abs _).symm
          _ ≤ (∑ k : Fin (r + 1), |coeff k|) ^ 2 := (sq_le_sq₀ (abs_nonneg _)
              (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mpr
              (heval i ▸ abs_unitPolyEval_le_sum_abs _ hpt)
          _ ≤ (r + 1 : ℝ) * ‖coeff‖ ^ 2 := sum_abs_sq_le_card_norm_sq coeff
          _ ≤ (r + 1 : ℝ) * ((2 / κ) * (m : ℝ) ^ (2 * j.val)) := by gcongr
          _ = (2 * (r + 1 : ℝ) / κ) * (m : ℝ) ^ (2 * j.val) := by ring
      have hvi_abs : |v i| ≤ Real.sqrt (2 * (r + 1 : ℝ) / κ) * (m : ℝ) ^ j.val := by
        rw [← Real.sqrt_sq (pow_nonneg hm_real_pos.le j.val), ← Real.sqrt_mul (by positivity)]
        exact Real.abs_le_sqrt (hvi_sq.trans_eq (by rw [← pow_mul, mul_comm j.val 2]))
      have hbi_abs : |monomialVec m j.val i| ≤ (m : ℝ) ^ j.val := by
        rw [monomialVec_apply, abs_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast i.isLt) j.val
      rw [orthoPolyVec_eq_sub_starProjection hj_pos, PiLp.sub_apply]
      calc |monomialVec m j.val i - v i| ≤ |monomialVec m j.val i| + |v i| := abs_sub _ _
        _ ≤ (1 + Real.sqrt (2 * (r + 1 : ℝ) / κ)) * (m : ℝ) ^ j.val := by linarith
        _ ≤ Cbig * (m : ℝ) ^ j.val := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · have hm_lt : m < M := lt_of_not_ge hmM
    have hcoord_sq : (orthoPolyVec m r j i) ^ 2 ≤ (M : ℝ) * (m : ℝ) ^ (2 * j.val) :=
      calc (orthoPolyVec m r j i) ^ 2 ≤ ∑ t : Fin m, (orthoPolyVec m r j t) ^ 2 :=
            Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
        _ = ‖orthoPolyVec m r j‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq _).symm
        _ ≤ ‖monomialVec m j.val‖ ^ 2 := norm_sq_orthoPolyVec_le j
        _ ≤ (m : ℝ) * (m : ℝ) ^ (2 * j.val) := norm_sq_monomialVec_le
        _ ≤ (M : ℝ) * (m : ℝ) ^ (2 * j.val) := by gcongr
    calc |orthoPolyVec m r j i|
        ≤ Real.sqrt ((M : ℝ) * (m : ℝ) ^ (2 * j.val)) := Real.abs_le_sqrt hcoord_sq
      _ = Real.sqrt (M : ℝ) * (m : ℝ) ^ j.val := by
          rw [Real.sqrt_mul (Nat.cast_nonneg M), mul_comm 2 j.val, pow_mul,
            Real.sqrt_sq (pow_nonneg hm_real_pos.le j.val)]
      _ ≤ Cbig * (m : ℝ) ^ j.val := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

/-- Symmetry of orthogonal projection onto any finite-dimensional subspace of `EuclideanSpace`. -/
theorem inner_starProjection_eq {n : ℕ} (K : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (x y : EuclideanSpace ℝ (Fin n)) :
    inner ℝ x (K.starProjection y) = inner ℝ (K.starProjection x) y := by
  have h1 : inner ℝ (K.starProjection x) (y - K.starProjection y) = 0 := by
    rw [real_inner_comm]
    exact Submodule.starProjection_inner_eq_zero y _ (Submodule.starProjection_apply_mem _ _)
  have h2 : inner ℝ (x - K.starProjection x) (K.starProjection y) = 0 :=
    Submodule.starProjection_inner_eq_zero x _ (Submodule.starProjection_apply_mem _ _)
  rw [inner_sub_right, sub_eq_zero] at h1; rw [inner_sub_left, sub_eq_zero] at h2; rw [h2, h1]

/-- Squared Euclidean norm of `P e_i` equals the `i`-th diagonal entry `(P e_i)_i`. -/
theorem norm_sq_starProjection_single {n : ℕ} (K : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (i : Fin n) :
    ‖K.starProjection (EuclideanSpace.single i (1 : ℝ))‖ ^ 2 =
      (K.starProjection (EuclideanSpace.single i (1 : ℝ))) i := by
  have horth : inner ℝ
      (EuclideanSpace.single i (1 : ℝ) - K.starProjection (EuclideanSpace.single i (1 : ℝ)))
      (K.starProjection (EuclideanSpace.single i (1 : ℝ))) = 0 :=
    Submodule.starProjection_inner_eq_zero _ _ (Submodule.starProjection_apply_mem _ _)
  rw [inner_sub_left, sub_eq_zero] at horth
  rw [← real_inner_self_eq_norm_sq, ← horth, EuclideanSpace.inner_single_left]; simp

/-- Proposition `prop:poly`: diagonal entries of the projection matrix onto `S^{(r)}_m` satisfy
`P^{(r)}_{ii} ≤ C_r / m`. -/
theorem polySubspace_starProjection_single_diag_le (r : ℕ) :
    ∃ C > 0, ∀ {m : ℕ}, 0 < m → ∀ i : Fin m,
      ((polySubspace m r).starProjection (EuclideanSpace.single i (1 : ℝ))) i ≤ C / (m : ℝ) := by
  obtain ⟨c₁, hc₁, hlow⟩ := orthoPolyVec_norm_sq_ge r; obtain ⟨C₂, _, hupp⟩ := orthoPolyVec_abs_le r
  let C : ℝ := max (r + 1 : ℝ) ((r + 1 : ℝ) * C₂ ^ 2 / c₁)
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun {m} hm i ↦ ?_⟩
  have hm_real_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  by_cases hmr : r < m
  · have hdiag : ((polySubspace m r).starProjection (EuclideanSpace.single i (1 : ℝ))) i =
        ∑ j : Fin (r + 1), (orthoPolyVec m r j i) ^ 2 / ‖orthoPolyVec m r j‖ ^ 2 := by
      rw [polySubspace_starProjection_eq_sum hmr, sum_fin_euclidean_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hinner : inner ℝ (orthoPolyVec m r j) (EuclideanSpace.single i (1 : ℝ)) =
          orthoPolyVec m r j i := by rw [real_inner_comm, EuclideanSpace.inner_single_left]; simp
      rw [PiLp.smul_apply, smul_eq_mul, hinner]; ring
    rw [hdiag]
    calc ∑ j : Fin (r + 1), (orthoPolyVec m r j i) ^ 2 / ‖orthoPolyVec m r j‖ ^ 2
        ≤ ∑ _ : Fin (r + 1), (C₂ ^ 2 / c₁) / (m : ℝ) := Finset.sum_le_sum fun j _ ↦ by
          have habs := hupp m j i
          have hnum : (orthoPolyVec m r j i) ^ 2 ≤ C₂ ^ 2 * (m : ℝ) ^ (2 * j.val) :=
            calc (orthoPolyVec m r j i) ^ 2 = |orthoPolyVec m r j i| ^ 2 := (sq_abs _).symm
              _ ≤ (C₂ * (m : ℝ) ^ j.val) ^ 2 :=
                  (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans habs)).mpr habs
              _ = C₂ ^ 2 * (m : ℝ) ^ (2 * j.val) := by rw [mul_pow, ← pow_mul, mul_comm j.val 2]
          calc (orthoPolyVec m r j i) ^ 2 / ‖orthoPolyVec m r j‖ ^ 2
              ≤ (C₂ ^ 2 * (m : ℝ) ^ (2 * j.val)) / (c₁ * (m : ℝ) ^ (2 * j.val + 1)) :=
                div_le_div₀ (by positivity) hnum (mul_pos hc₁ (pow_pos hm_real_pos _))
                  (hlow m hmr j)
            _ = (C₂ ^ 2 / c₁) / (m : ℝ) := by
                have hA : (m : ℝ) ^ (2 * j.val) ≠ 0 := pow_ne_zero _ hm_real_pos.ne'
                rw [pow_succ _ (2 * j.val), mul_left_comm c₁, mul_comm (C₂ ^ 2),
                  mul_div_mul_left _ _ hA]; ring
      _ = ((r + 1 : ℝ) * C₂ ^ 2 / c₁) / (m : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
      _ ≤ C / (m : ℝ) := div_le_div_of_nonneg_right (le_max_right _ _) hm_real_pos.le
  · have hle_r : m ≤ r := not_lt.mp hmr
    have hdiag_le_one :
        ((polySubspace m r).starProjection (EuclideanSpace.single i (1 : ℝ))) i ≤ 1 := by
      rw [← norm_sq_starProjection_single]
      have hle1 : ‖(polySubspace m r).starProjection (EuclideanSpace.single i (1 : ℝ))‖ ≤ 1 :=
        (Submodule.norm_starProjection_apply_le _ _).trans (by simp [PiLp.norm_single])
      exact ((sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr hle1).trans_eq (one_pow 2)
    have hone_le : (1 : ℝ) ≤ (r + 1 : ℝ) / (m : ℝ) :=
      (one_le_div hm_real_pos).mpr (by exact_mod_cast (by omega : m ≤ r + 1))
    exact hdiag_le_one.trans (hone_le.trans
      (div_le_div_of_nonneg_right (le_max_left _ _) hm_real_pos.le))

end PolyBounds

/-! ### 4. Shift-Invariance Bridge and `ℓ^∞` Operator Bound -/

section ShiftInvariance

private noncomputable def embedIccFun {n : ℕ} (a b : Fin n)
    (v : EuclideanSpace ℝ (Fin (b.val - a.val + 1))) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun t : Fin n ↦
    if h : a.val ≤ t.val ∧ t.val ≤ b.val then v ⟨t.val - a.val, by omega⟩ else 0

private theorem embedIccFun_apply {n : ℕ} (a b : Fin n)
    (v : EuclideanSpace ℝ (Fin (b.val - a.val + 1))) (t : Fin n) : embedIccFun a b v t =
    if h : a.val ≤ t.val ∧ t.val ≤ b.val then v ⟨t.val - a.val, by omega⟩ else 0 := rfl

private theorem embedIccFun_norm_map {n : ℕ} (a b : Fin n) (hab : a ≤ b)
    (v : EuclideanSpace ℝ (Fin (b.val - a.val + 1))) : ‖embedIccFun a b v‖ = ‖v‖ := by
  have hab_val : a.val ≤ b.val := hab
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun t : Fin n ↦ a.val ≤ t.val ∧ t.val ≤ b.val)]
  have hzero : ∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ ¬(a.val ≤ t.val ∧ t.val ≤ b.val)),
      (embedIccFun a b v t) ^ 2 = 0 := Finset.sum_eq_zero fun t ht ↦ by
    have hnt := (Finset.mem_filter.mp ht).2; rw [embedIccFun_apply]; split_ifs; simp
  rw [hzero, add_zero]; symm
  refine Finset.sum_bij (fun (s : Fin (b.val - a.val + 1)) _ ↦ ⟨a.val + s.val, by omega⟩)
    (fun s _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩)
    (fun s₁ _ s₂ _ h ↦ Fin.ext (by have := Fin.ext_iff.mp h; dsimp at this; omega))
    (fun t ht ↦ ⟨⟨t.val - a.val, by have := (Finset.mem_filter.mp ht).2; omega⟩,
      Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.mp ht).2; dsimp; omega)⟩)
    fun s _ ↦ ?_
  have hs : a.val ≤ a.val + s.val ∧ a.val + s.val ≤ b.val := by omega
  rw [embedIccFun_apply]; dsimp only; split_ifs
  exact congrArg (fun x ↦ (v x) ^ 2) (Fin.ext (by dsimp; omega))

private noncomputable def embedIcc {n : ℕ} (a b : Fin n) (hab : a ≤ b) :
    EuclideanSpace ℝ (Fin (b.val - a.val + 1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun := embedIccFun a b
  map_add' v w := by ext t; simp only [embedIccFun_apply, PiLp.add_apply]; split_ifs <;> simp
  map_smul' c v := by
    ext t; simp only [embedIccFun_apply, PiLp.smul_apply, smul_eq_mul]; split_ifs <;> simp
  norm_map' v := by change ‖embedIccFun a b v‖ = ‖v‖; exact embedIccFun_norm_map a b hab v

private theorem embedIcc_apply {n : ℕ} {a b : Fin n} (hab : a ≤ b)
    (v : EuclideanSpace ℝ (Fin (b.val - a.val + 1))) (t : Fin n) : embedIcc a b hab v t =
    if h : a.val ≤ t.val ∧ t.val ≤ b.val then v ⟨t.val - a.val, by omega⟩ else 0 := rfl

private theorem pow_add_choose_fin {j : ℕ} (x y : ℝ) :
    (x + y) ^ j = ∑ k : Fin (j + 1), (j.choose k.val : ℝ) * y ^ (j - k.val) * x ^ k.val := by
  rw [add_pow, ← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun k _ ↦ by ring

private theorem map_polySubspace_embedIcc {n r : ℕ} {a b : Fin n} (hab : a ≤ b) :
    Submodule.map (embedIcc a b hab).toLinearMap (polySubspace (b.val - a.val + 1) r) =
      polyOnInterval n r (Finset.Icc a b) := by
  let m := b.val - a.val + 1; refine le_antisymm ?_ ?_
  · rw [Submodule.map_le_iff_le_comap, polySubspace_def, Submodule.span_le]; rintro _ ⟨j, rfl⟩
    have hexp : embedIcc a b hab (monomialVec m j.val) = ∑ k : Fin (j.val + 1),
        ((j.val.choose k.val : ℝ) * (-(a.val : ℝ)) ^ (j.val - k.val)) •
          intervalMonomialVec n (Finset.Icc a b) k.val := by
      ext t; rw [sum_fin_euclidean_apply, embedIcc_apply]; split_ifs with ht
      · have hmem : t ∈ Finset.Icc a b :=
          Finset.mem_Icc.mpr ⟨Fin.mk_le_mk.mpr ht.1, Fin.mk_le_mk.mpr ht.2⟩
        rw [monomialVec_apply, show ((t.val - a.val + 1 : ℕ) : ℝ) =
            ((t.val + 1 : ℕ) : ℝ) + (-(a.val : ℝ)) by push_cast [ht.1]; ring,
          pow_add_choose_fin]
        exact Finset.sum_congr rfl fun k _ ↦ by
          simp [PiLp.smul_apply, smul_eq_mul, intervalMonomialVec_apply, hmem]
      · have hnt : t ∉ Finset.Icc a b := fun h ↦ by
          have h1 := Finset.mem_Icc.mp h; exact ht ⟨h1.1, h1.2⟩
        simp [PiLp.smul_apply, intervalMonomialVec_apply, hnt]
    change embedIcc a b hab (monomialVec m j.val) ∈ polyOnInterval n r (Finset.Icc a b)
    rw [hexp]; refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
    rw [polyOnInterval_def]; exact Submodule.subset_span ⟨⟨k.val, by omega⟩, rfl⟩
  · rw [polyOnInterval_def, Submodule.span_le]; rintro _ ⟨j, rfl⟩
    refine ⟨∑ k : Fin (j.val + 1), ((j.val.choose k.val : ℝ) * (a.val : ℝ) ^ (j.val - k.val)) •
        monomialVec m k.val, Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (by
        rw [polySubspace_def]; exact Submodule.subset_span ⟨⟨k.val, by omega⟩, rfl⟩), ?_⟩
    ext t; change embedIcc a b hab _ t = _; rw [embedIcc_apply, intervalMonomialVec_apply]
    split_ifs with ht hmem hmem
    · rw [sum_fin_euclidean_apply, show ((t.val + 1 : ℕ) : ℝ) =
          ((t.val - a.val + 1 : ℕ) : ℝ) + (a.val : ℝ) by push_cast [ht.1]; ring,
        pow_add_choose_fin]
      exact Finset.sum_congr rfl fun k _ ↦ by
        simp [PiLp.smul_apply, smul_eq_mul, monomialVec_apply]
    · exact absurd (Finset.mem_Icc.mpr ⟨Fin.mk_le_mk.mpr ht.1, Fin.mk_le_mk.mpr ht.2⟩) hmem
    · have h1 := Finset.mem_Icc.mp hmem; exact absurd ⟨h1.1, h1.2⟩ ht
    · rfl

/-- Shift-invariance of local polynomial projection on `I = [a : b]`. -/
theorem localPolyProj_Icc_eq_polySubspace {n r : ℕ} {a b : Fin n} (hab : a ≤ b)
    (y : EuclideanSpace ℝ (Fin n)) (s : Fin (b.val - a.val + 1)) :
    localPolyProj r (Finset.Icc a b) y ⟨a.val + s.val, by omega⟩ =
      ((polySubspace (b.val - a.val + 1) r).starProjection (restrictIcc a b y)) s := by
  let m := b.val - a.val + 1; let f := embedIcc a b hab
  let yI : EuclideanSpace ℝ (Fin n) := f (restrictIcc a b y)
  have horth : y - yI ∈ (polyOnInterval n r (Finset.Icc a b))ᗮ := by
    rw [Submodule.mem_orthogonal]; intro w hw; rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    by_cases ht : t ∈ Finset.Icc a b
    · have h1 := Finset.mem_Icc.mp ht; have ha : a.val ≤ t.val := h1.1
      have hyI : yI t = y t := by
        dsimp [yI, f]; rw [embedIcc_apply]; split_ifs with h
        · rw [restrictIcc_apply]; exact congrArg y (Fin.ext (Nat.add_sub_cancel' ha))
        · exact absurd ⟨h1.1, h1.2⟩ h
      simp [PiLp.sub_apply, hyI]
    · simp [apply_eq_zero_of_mem_polyOnInterval hw ht]
  have hproj_eq : (polyOnInterval n r (Finset.Icc a b)).starProjection y =
      (polyOnInterval n r (Finset.Icc a b)).starProjection yI := by
    rw [← sub_eq_zero, ← map_sub]
    exact Submodule.eq_starProjection_of_mem_orthogonal (zero_mem _) (by simpa using horth)
  have hmap : f ((polySubspace m r).starProjection (restrictIcc a b y)) =
      (polyOnInterval n r (Finset.Icc a b)).starProjection yI := by
    rw [← map_polySubspace_embedIcc (r := r) hab]
    exact f.map_starProjection (polySubspace m r) (restrictIcc a b y)
  rw [localPolyProj_def, hproj_eq, ← hmap]
  have hmem : a.val ≤ a.val + s.val ∧ a.val + s.val ≤ b.val := by
    have : a.val ≤ b.val := hab; omega
  dsimp [f]; rw [embedIcc_apply]; dsimp only; split_ifs
  exact congrArg (fun x ↦ ((polySubspace m r).starProjection (restrictIcc a b y)) x)
    (Fin.ext (by simp))

/-- Diagonal entry bound for `localPolyProj` on any `I ∈ discreteIntervals n`. -/
theorem localPolyProj_single_diag_le (r : ℕ) :
    ∃ C > 0, ∀ {n : ℕ} {I : Finset (Fin n)}, I ∈ discreteIntervals n →
      ∀ {j : Fin n}, j ∈ I →
        localPolyProj r I (EuclideanSpace.single j (1 : ℝ)) j ≤ C / (I.card : ℝ) := by
  obtain ⟨C, hCpos, hC⟩ := polySubspace_starProjection_single_diag_le r
  refine ⟨C, hCpos, fun {n} {I} hI {j} hj ↦ ?_⟩
  obtain ⟨a, b, hab, rfl⟩ := mem_discreteIntervals_iff.mp hI
  have hj1 := Finset.mem_Icc.mp hj
  have ha : a.val ≤ j.val := hj1.1; have hb : j.val ≤ b.val := hj1.2
  let s : Fin (b.val - a.val + 1) := ⟨j.val - a.val, by omega⟩
  have hjeq : j = ⟨a.val + s.val, by omega⟩ := Fin.ext (by simp [s]; omega)
  have hrest : restrictIcc a b (EuclideanSpace.single j (1 : ℝ)) =
      EuclideanSpace.single s (1 : ℝ) := by
    ext t; rw [restrictIcc_apply, PiLp.single_apply, PiLp.single_apply]
    split_ifs with h1 h2 h2
    · rfl
    · exfalso; apply h2; ext; have h1' := Fin.ext_iff.mp h1; dsimp at h1'; simp [s]; omega
    · exfalso; apply h1; ext; have h2' := Fin.ext_iff.mp h2; simp [s] at h2'; dsimp; omega
    · rfl
  rw [card_Icc_fin hab]; conv_lhs => rw [hjeq, localPolyProj_Icc_eq_polySubspace hab, ← hjeq, hrest]
  exact hC (by omega : 0 < b.val - a.val + 1) s

/-- Squared norm of `(polyOnInterval n r I).starProjection e_j` equals `localPolyProj r I e_j j`.
-/
theorem norm_sq_starProjection_polyOnInterval_single {n r : ℕ} (I : Finset (Fin n)) (j : Fin n) :
    ‖(polyOnInterval n r I).starProjection (EuclideanSpace.single j (1 : ℝ))‖ ^ 2 =
      localPolyProj r I (EuclideanSpace.single j (1 : ℝ)) j := by
  rw [localPolyProj_def]; exact norm_sq_starProjection_single (polyOnInterval n r I) j

/-- Operator `ℓ^∞` bound on `polySubspace`: `|(P^{(r)}_n y)_i| ≤ C_r * ‖y‖_∞`. -/
theorem localPolyProj_norm_inf_le (r : ℕ) :
    ∃ C > 0, ∀ {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (i : Fin n),
      |((polySubspace n r).starProjection y) i| ≤
        C * (Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ fun t ↦ |y t|) := by
  obtain ⟨C₀, hC₀, hdiag⟩ := polySubspace_starProjection_single_diag_le r
  refine ⟨Real.sqrt C₀, Real.sqrt_pos.mpr hC₀, fun {n} y i ↦ ?_⟩
  let e := EuclideanSpace.single i (1 : ℝ); let P := (polySubspace n r).starProjection
  have hinner : (P y) i = inner ℝ (P e) y := by
    have he : (P y) i = inner ℝ e (P y) := by rw [EuclideanSpace.inner_single_left]; simp
    rw [he, inner_starProjection_eq]
  have hsup_nonneg : 0 ≤ Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ fun t ↦ |y t| :=
    (abs_nonneg (y i)).trans (Finset.le_sup' (fun t ↦ |y t|) (Finset.mem_univ i))
  have hl1 : ∑ t : Fin n, |(P e) t| ≤ Real.sqrt C₀ := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
      (f := fun t ↦ |(P e) t|)
    simp only [Finset.card_univ, Fintype.card_fin, sq_abs] at hcs
    rw [← EuclideanSpace.real_norm_sq_eq, norm_sq_starProjection_single] at hcs
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Fin.pos i)
    have hsq : (∑ t : Fin n, |(P e) t|) ^ 2 ≤ C₀ := hcs.trans
      ((mul_le_mul_of_nonneg_left (hdiag (Fin.pos i) i) hn_pos.le).trans_eq
        (mul_div_cancel₀ C₀ hn_pos.ne'))
    exact (le_abs_self _).trans (Real.abs_le_sqrt hsq)
  calc |(P y) i| = |∑ t : Fin n, (P e) t * y t| := by
        rw [hinner, PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
        congr 1; exact Finset.sum_congr rfl fun t _ ↦ mul_comm _ _
    _ ≤ ∑ t : Fin n, |(P e) t| * (Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ fun u ↦ |y u|) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun u ↦ |y u|) (Finset.mem_univ t)) (abs_nonneg _))
    _ = (∑ t : Fin n, |(P e) t|) * (Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ fun u ↦ |y u|) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ Real.sqrt C₀ * (Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ fun u ↦ |y u|) :=
        mul_le_mul_of_nonneg_right hl1 hsup_nonneg

/-- Interval `ℓ^∞` operator bound on `localPolyProj r I`. -/
theorem abs_localPolyProj_le_sup (r : ℕ) :
    ∃ C > 0, ∀ {n : ℕ} {I : Finset (Fin n)} (hI : I ∈ discreteIntervals n)
      (y : EuclideanSpace ℝ (Fin n)) {i : Fin n}, i ∈ I →
      |localPolyProj r I y i| ≤
        C * (I.sup' (nonempty_of_mem_discreteIntervals hI) fun t ↦ |y t|) := by
  obtain ⟨C, hCpos, hC⟩ := localPolyProj_norm_inf_le r
  refine ⟨C, hCpos, fun {n} {I} hI y {i} hi ↦ ?_⟩
  obtain ⟨a, b, hab, rfl⟩ := mem_discreteIntervals_iff.mp hI
  have hi1 := Finset.mem_Icc.mp hi
  have ha : a.val ≤ i.val := hi1.1; have hb : i.val ≤ b.val := hi1.2
  let s : Fin (b.val - a.val + 1) := ⟨i.val - a.val, by omega⟩
  have hieq : i = ⟨a.val + s.val, by omega⟩ := Fin.ext (by simp [s]; omega)
  have hsup_le : (Finset.univ.sup' ⟨s, Finset.mem_univ s⟩ fun t ↦ |(restrictIcc a b y) t|) ≤
      (Finset.Icc a b).sup' (nonempty_of_mem_discreteIntervals hI) fun u ↦ |y u| := by
    refine Finset.sup'_le _ _ fun t _ ↦ ?_; rw [restrictIcc_apply]
    exact Finset.le_sup' (fun u ↦ |y u|) (Finset.mem_Icc.mpr
      ⟨Fin.mk_le_mk.mpr (by omega), Fin.mk_le_mk.mpr (by omega)⟩)
  rw [hieq, localPolyProj_Icc_eq_polySubspace hab y s]
  exact (hC (restrictIcc a b y) s).trans (mul_le_mul_of_nonneg_left hsup_le hCpos.le)

end ShiftInvariance

/-! ### 5. Interpolation, Discrete Integration, `lem:approxpoly`, and TV Monotonicity -/

section ApproxPoly

/-- Existence of a discrete polynomial of degree `≤ r` matching `θ` on the initial coordinates
`0 .. min n (r + 1) - 1`. -/
theorem exists_mem_polySubspace_eq_on_range (n r : ℕ) (θ : EuclideanSpace ℝ (Fin n)) :
    ∃ v ∈ polySubspace n r, ∀ t : Fin n, t.val < min n (r + 1) → v t = θ t := by
  let s : Finset ℕ := Finset.range (min n (r + 1))
  let nodal : ℕ → ℝ := fun t ↦ ((t + 1 : ℕ) : ℝ)
  have hnodal_inj : Set.InjOn nodal s := fun _ _ _ _ h ↦ by
    have := Nat.cast_injective (R := ℝ) h; omega
  let vals : ℕ → ℝ := fun t ↦ if h : t < n then θ ⟨t, h⟩ else 0
  let P : ℝ[X] := Lagrange.interpolate s nodal vals
  have hdeg : P.degree < ((r + 1 : ℕ) : WithBot ℕ) :=
    lt_of_lt_of_le (Lagrange.degree_interpolate_lt vals hnodal_inj)
      (by rw [Finset.card_range]; exact WithBot.coe_le_coe.mpr (min_le_right n (r + 1)))
  have hnatdeg : P.natDegree < r + 1 := by
    by_cases hP0 : P = 0
    · simp [hP0]
    · rw [Polynomial.degree_eq_natDegree hP0] at hdeg; exact WithBot.coe_lt_coe.mp hdeg
  let v : EuclideanSpace ℝ (Fin n) := ∑ j : Fin (r + 1), P.coeff j.val • monomialVec n j.val
  refine ⟨v, Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (by
    rw [polySubspace_def]; exact Submodule.subset_span ⟨j, rfl⟩), fun t ht ↦ ?_⟩
  have hpeval : P.eval (nodal t.val) = v t := by
    rw [Polynomial.eval_eq_sum_range' hnatdeg, ← Fin.sum_univ_eq_sum_range, sum_fin_euclidean_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [nodal, PiLp.smul_apply, smul_eq_mul]
  rw [← hpeval, Lagrange.eval_interpolate_at_node vals hnodal_inj (Finset.mem_range.mpr ht)]
  simp [vals, t.isLt]

/-- When `n ≤ r + 1`, `polySubspace n r` is the whole space `⊤`. -/
theorem polySubspace_eq_top_of_le {n r : ℕ} (hnr : n ≤ r + 1) : polySubspace n r = ⊤ := by
  rw [eq_top_iff]; intro θ _; obtain ⟨v, hv_mem, hveq⟩ := exists_mem_polySubspace_eq_on_range n r θ
  rwa [show v = θ from by ext t; exact hveq t (by omega)] at hv_mem

private theorem fwdDiff_iter_shift_congr {f g : ℕ → ℝ} {k m₁ m₂ : ℕ}
    (h : ∀ j ≤ k, f (m₁ + j) = g (m₂ + j)) :
    (fwdDiff 1)^[k] f m₁ = (fwdDiff 1)^[k] g m₂ := by
  rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift]; exact Finset.sum_congr rfl fun j hj ↦
    by simp only [smul_eq_mul, mul_one, h j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]

private theorem discreteDiff_add {n k : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    discreteDiff k (u + v) = discreteDiff k u + discreteDiff k v := by
  ext t; simp only [discreteDiff_apply, PiLp.add_apply]
  rw [fwdDiff_iter_shift_congr (g := (fun m ↦ if h : m < n then u ⟨m, h⟩ else 0) +
      (fun m ↦ if h : m < n then v ⟨m, h⟩ else 0)) (m₂ := t.val)
    fun j _ ↦ by simp only [Pi.add_apply]; split_ifs <;> simp, fwdDiff_iter_add, Pi.add_apply]

private theorem discreteDiff_smul {n k : ℕ} (c : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    discreteDiff k (c • u) = c • discreteDiff k u := by
  ext t; simp only [discreteDiff_apply, PiLp.smul_apply, smul_eq_mul]
  rw [fwdDiff_iter_shift_congr (g := c • fun m ↦ if h : m < n then u ⟨m, h⟩ else 0) (m₂ := t.val)
    fun j _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp,
    fwdDiff_iter_const_smul, Pi.smul_apply, smul_eq_mul]

private theorem discreteDiff_sub {n k : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    discreteDiff k (u - v) = discreteDiff k u - discreteDiff k v := by
  rw [sub_eq_add_neg, discreteDiff_add, ← neg_one_smul ℝ v, discreteDiff_smul,
    neg_one_smul, ← sub_eq_add_neg]

theorem discreteDiff_succ_eq_discreteDiff_one {n k : ℕ} (g : EuclideanSpace ℝ (Fin n))
    (t : Fin (n - (k + 1))) :
    discreteDiff (k + 1) g t = discreteDiff k (discreteDiff 1 g) ⟨t.val, by omega⟩ := by
  rw [discreteDiff_apply, discreteDiff_apply, Function.iterate_succ_apply]
  refine fwdDiff_iter_shift_congr fun j hj ↦ ?_
  have hmem : t.val + j < n - 1 := by omega
  have hm1 : t.val + j + 1 < n := by omega
  have hm0 : t.val + j < n := by omega
  simp only [fwdDiff, hmem, ↓reduceDIte, discreteDiff_apply, Function.iterate_one, hm1, hm0]

private theorem sum_discreteDiff_one_fin {n : ℕ} (g : EuclideanSpace ℝ (Fin n)) :
    ∀ m (hm : m < n), g ⟨m, hm⟩ - g ⟨0, Nat.zero_lt_of_lt hm⟩ =
        ∑ s : Fin m, discreteDiff 1 g ⟨s.val, by omega⟩ := by
  intro m; induction m with
  | zero => intro _; simp
  | succ k ih =>
    intro hm; rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    rw [← ih (by omega), discreteDiff_succ_apply, discreteDiff_zero_apply, discreteDiff_zero_apply]
    ring

/-- Discrete integration bound: if `g` vanishes on `0..(k-1)` (`k ≤ n`), then
`|g i| ≤ n^{k-1} * |D^{(k)}(g)|_1`. -/
theorem abs_le_pow_mul_sum_abs_discreteDiff :
    ∀ {k n : ℕ}, k ≤ n → ∀ (g : EuclideanSpace ℝ (Fin n)),
      (∀ t : Fin n, t.val < k → g t = 0) →
      ∀ i : Fin n, |g i| ≤ (n : ℝ) ^ (k - 1) * ∑ t : Fin (n - k), |discreteDiff k g t| := by
  intro k; induction k with
  | zero =>
    intro n _ g _ i; simp only [Nat.zero_sub, pow_zero, one_mul, Nat.sub_zero]
    simpa [discreteDiff_zero_apply] using Finset.single_le_sum
      (f := fun t : Fin n ↦ |discreteDiff 0 g t|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
  | succ k ih =>
    intro n hk g hvan i
    have h0 : g ⟨0, by omega⟩ = 0 := hvan ⟨0, by omega⟩ (Nat.zero_lt_succ k)
    have hsum := sum_discreteDiff_one_fin g i.val i.isLt; rw [h0, sub_zero] at hsum
    rcases k with _ | k'
    · simp only [Nat.reduceSubDiff, pow_zero, one_mul]
      let emb : Fin i.val ↪ Fin (n - 1) :=
        ⟨fun s ↦ ⟨s.val, by omega⟩, fun a b h ↦ Fin.ext (by simpa using Fin.ext_iff.mp h)⟩
      have hgi : g i = ∑ s : Fin i.val, discreteDiff 1 g (emb s) := hsum
      calc |g i| = |∑ s : Fin i.val, discreteDiff 1 g (emb s)| := by rw [hgi]
        _ ≤ ∑ s : Fin i.val, |discreteDiff 1 g (emb s)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ t ∈ Finset.univ.map emb, |discreteDiff 1 g t| := by rw [Finset.sum_map]
        _ ≤ ∑ t : Fin (n - 1), |discreteDiff 1 g t| :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _
    · let h : EuclideanSpace ℝ (Fin (n - 1)) := discreteDiff 1 g
      have hvan' : ∀ s : Fin (n - 1), s.val < k' + 1 → h s = 0 := fun s hs ↦ by
        have hs1 : s.val + 1 < k' + 2 := by omega
        have hs0 : s.val < k' + 2 := by omega
        rw [discreteDiff_succ_apply, discreteDiff_zero_apply, discreteDiff_zero_apply,
          hvan ⟨s.val + 1, by omega⟩ hs1, hvan ⟨s.val, by omega⟩ hs0, sub_zero]
      have hsum_eq : ∑ t : Fin (n - 1 - (k' + 1)), |discreteDiff (k' + 1) h t| =
          ∑ t : Fin (n - (k' + 2)), |discreteDiff (k' + 2) g t| :=
        Fintype.sum_equiv (finCongr (by omega : n - 1 - (k' + 1) = n - (k' + 2))) _ _ fun t ↦ by
          change |discreteDiff (k' + 1) h t| = |discreteDiff (k' + 2) g ⟨t.val, by omega⟩|
          rw [discreteDiff_succ_eq_discreteDiff_one (k := k' + 1) g ⟨t.val, by omega⟩]
      have hbound_h : ∀ s : Fin (n - 1),
          |h s| ≤ (n : ℝ) ^ k' * ∑ t : Fin (n - (k' + 2)), |discreteDiff (k' + 2) g t| := fun s ↦ by
        have hs := ih (by omega : k' + 1 ≤ n - 1) h hvan' s
        simp only [Nat.add_sub_cancel, hsum_eq] at hs
        have hpow : ((n - 1 : ℕ) : ℝ) ^ k' ≤ (n : ℝ) ^ k' := by
          gcongr; exact_mod_cast Nat.sub_le n 1
        exact hs.trans (mul_le_mul_of_nonneg_right hpow (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
      let S := ∑ t : Fin (n - (k' + 2)), |discreteDiff (k' + 2) g t|
      calc |g i| ≤ ∑ s : Fin i.val, |h ⟨s.val, by omega⟩| := hsum ▸ Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin i.val, ((n : ℝ) ^ k' * S) :=
            Finset.sum_le_sum fun s _ ↦ hbound_h ⟨s.val, by omega⟩
        _ = (i.val : ℝ) * ((n : ℝ) ^ k' * S) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (n : ℝ) * ((n : ℝ) ^ k' * S) := by gcongr; exact_mod_cast i.isLt.le
        _ = (n : ℝ) ^ (k' + 1) * S := by rw [pow_succ', mul_assoc]

private theorem discreteDiff_monomialVec_eq_zero {n r j : ℕ} (hjr : j ≤ r) :
    discreteDiff (r + 1) (monomialVec n j) = 0 := by
  ext t; rw [discreteDiff_apply, PiLp.zero_apply]; let P : ℝ[X] := (Polynomial.X + 1) ^ j
  have h1 : (Polynomial.X + (1 : ℝ[X])).natDegree ≤ 1 := by simp
  have hdeg : P.natDegree < r + 1 :=
    (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left j h1)).trans_lt (by omega)
  have hcongr : (fwdDiff 1)^[r + 1]
        (fun m ↦ if h : m < n then monomialVec n j ⟨m, h⟩ else 0) t.val =
      (fwdDiff 1)^[r + 1] P.eval (t.val : ℝ) := by
    rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift]
    exact Finset.sum_congr rfl fun k hk ↦ by
      have hk' : t.val + k < n := by have := Finset.mem_range.mp hk; omega
      simp [hk', monomialVec_apply, P, smul_eq_mul]
  rw [hcongr, Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hdeg, Pi.zero_apply]

theorem discreteDiff_succ_eq_zero_of_mem_polySubspace {n r : ℕ}
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ polySubspace n r) : discreteDiff (r + 1) v = 0 := by
  rw [polySubspace_def] at hv; induction hv using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨j, rfl⟩ := hx; exact discreteDiff_monomialVec_eq_zero (Nat.le_of_lt_succ j.isLt)
  | zero => ext t; simp [discreteDiff_apply, fwdDiff_iter_eq_sum_shift]
  | add _ _ _ _ hx hy => rw [discreteDiff_add, hx, hy, add_zero]
  | smul _ _ _ hx => rw [discreteDiff_smul, hx, smul_zero]

/-- Lemma `lem:approxpoly`: pointwise approximation error of projecting `θ` onto `S^{(r)}_n` is
bounded by `C_r * TV^{(r+1)}(θ)`. -/
theorem abs_sub_polySubspace_starProjection_le (r : ℕ) :
    ∃ C > 0, ∀ {n : ℕ}, 0 < n → ∀ (θ : EuclideanSpace ℝ (Fin n)) (i : Fin n),
      |θ i - ((polySubspace n r).starProjection θ) i| ≤ C * totalVariation (r + 1) θ := by
  obtain ⟨C₁, hC₁, hinf⟩ := localPolyProj_norm_inf_le r
  refine ⟨1 + C₁, by positivity, fun {n} _ θ i ↦ ?_⟩
  by_cases hnr : n ≤ r + 1
  · have hproj : (polySubspace n r).starProjection θ = θ :=
      Submodule.starProjection_eq_self_iff.mpr (polySubspace_eq_top_of_le hnr ▸ trivial)
    rw [hproj, sub_self, abs_zero]; exact mul_nonneg (by positivity) (totalVariation_nonneg _ _)
  · have hlt : r + 1 < n := not_le.mp hnr
    obtain ⟨v, hv_mem, hv_eq⟩ := exists_mem_polySubspace_eq_on_range n r θ
    let g : EuclideanSpace ℝ (Fin n) := θ - v
    have hdiff_eq : θ - (polySubspace n r).starProjection θ =
        g - (polySubspace n r).starProjection g := by
      simp only [g, map_sub, Submodule.starProjection_eq_self_iff.mpr hv_mem]; abel
    have hvan : ∀ t : Fin n, t.val < r + 1 → g t = 0 := fun t ht ↦ by
      simp [g, PiLp.sub_apply, hv_eq t (lt_min t.isLt ht)]
    have hg_le : ∀ t : Fin n, |g t| ≤ totalVariation (r + 1) θ := fun t ↦ by
      have hbound := abs_le_pow_mul_sum_abs_discreteDiff hlt.le g hvan t
      rw [discreteDiff_sub, discreteDiff_succ_eq_zero_of_mem_polySubspace hv_mem,
        sub_zero] at hbound
      simpa only [totalVariation_def, Nat.add_sub_cancel] using hbound
    have hproj_g : |((polySubspace n r).starProjection g) i| ≤ C₁ * totalVariation (r + 1) θ :=
      (hinf g i).trans (mul_le_mul_of_nonneg_left (Finset.sup'_le _ _ fun t _ ↦ hg_le t) hC₁.le)
    calc |θ i - ((polySubspace n r).starProjection θ) i|
        = |g i - ((polySubspace n r).starProjection g) i| := by
          rw [← PiLp.sub_apply, hdiff_eq, PiLp.sub_apply]
      _ ≤ |g i| + |((polySubspace n r).starProjection g) i| := abs_sub _ _
      _ ≤ (1 + C₁) * totalVariation (r + 1) θ := by linarith [hg_le i, hproj_g]

/-- Interval version of `lem:approxpoly`: for `I ∈ discreteIntervals n` and `i ∈ I`,
`|θ_i - (P^{(|I|, r)} θ_I)_i| ≤ C_r * TV^{(r+1)}(θ_I)`. -/
theorem abs_sub_localPolyProj_le (r : ℕ) :
    ∃ C > 0, ∀ {n : ℕ} {I : Finset (Fin n)}, I ∈ discreteIntervals n →
      ∀ (θ : EuclideanSpace ℝ (Fin n)) {i : Fin n}, i ∈ I →
        |θ i - localPolyProj r I θ i| ≤ C * intervalTotalVariation (r + 1) I θ := by
  obtain ⟨C, hCpos, hC⟩ := abs_sub_polySubspace_starProjection_le r
  refine ⟨C, hCpos, fun {n} {I} hI θ {i} hi ↦ ?_⟩
  have hIeq := eq_Icc_min'_max' hI; let hne := nonempty_of_mem_discreteIntervals hI
  let a := I.min' hne; let b := I.max' hne
  have hab : a ≤ b := Finset.min'_le I b (Finset.max'_mem I hne)
  have hai : a ≤ i := Finset.min'_le I i hi; have hib : i ≤ b := Finset.le_max' I i hi
  let s : Fin (b.val - a.val + 1) := ⟨i.val - a.val, by omega⟩
  have hieq : i = ⟨a.val + s.val, by omega⟩ := Fin.ext (by simp [s]; omega)
  have hbridge : localPolyProj r I θ i =
      ((polySubspace (b.val - a.val + 1) r).starProjection (restrictIcc a b θ)) s := by
    conv_lhs => rw [hIeq, hieq]; exact localPolyProj_Icc_eq_polySubspace hab θ s
  rw [hbridge, show θ i = (restrictIcc a b θ) s by rw [hieq, restrictIcc_apply],
    show intervalTotalVariation (r + 1) I θ = totalVariation (r + 1) (restrictIcc a b θ) by
      simp only [intervalTotalVariation_def, hI, ↓reduceDIte, a, b]]
  exact hC (Nat.succ_pos _) (restrictIcc a b θ) s

/-- Monotonicity of `intervalTotalVariation` under interval inclusion `I ⊆ J`. -/
theorem intervalTotalVariation_mono_subset {n : ℕ} (r : ℕ) {I J : Finset (Fin n)}
    (hJ : J ∈ discreteIntervals n) (hIJ : I ⊆ J) (θ : EuclideanSpace ℝ (Fin n)) :
    intervalTotalVariation r I θ ≤ intervalTotalVariation r J θ := by
  by_cases hI : I ∈ discreteIntervals n
  · simp only [intervalTotalVariation_def, hI, hJ, ↓reduceDIte]
    let hIne := nonempty_of_mem_discreteIntervals hI
    let hJne := nonempty_of_mem_discreteIntervals hJ
    let a₁ := I.min' hIne; let b₁ := I.max' hIne; let a₂ := J.min' hJne; let b₂ := J.max' hJne
    have ha₂a₁ : a₂.val ≤ a₁.val := Finset.min'_le J a₁ (hIJ (Finset.min'_mem I hIne))
    have hb₁b₂ : b₁.val ≤ b₂.val := Finset.le_max' J b₁ (hIJ (Finset.max'_mem I hIne))
    have hab₁ : a₁.val ≤ b₁.val := Finset.min'_le I b₁ (Finset.max'_mem I hIne)
    have hpow_le : ((b₁.val - a₁.val + 1 : ℕ) : ℝ) ^ (r - 1) ≤
        ((b₂.val - a₂.val + 1 : ℕ) : ℝ) ^ (r - 1) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _)
        (by exact_mod_cast (by omega : b₁.val - a₁.val + 1 ≤ b₂.val - a₂.val + 1)) (r - 1)
    let emb : Fin (b₁.val - a₁.val + 1 - r) ↪ Fin (b₂.val - a₂.val + 1 - r) :=
      ⟨fun t ↦ ⟨(a₁.val - a₂.val) + t.val, by omega⟩, fun s t hst ↦
        Fin.ext (by have := Fin.ext_iff.mp hst; dsimp at this; omega)⟩
    have hdiff_eq : ∀ t : Fin (b₁.val - a₁.val + 1 - r),
        discreteDiff r (restrictIcc a₁ b₁ θ) t =
          discreteDiff r (restrictIcc a₂ b₂ θ) (emb t) := fun t ↦ by
      rw [discreteDiff_apply, discreteDiff_apply]; refine fwdDiff_iter_shift_congr fun j hj ↦ ?_
      have hemb : (emb t).val = (a₁.val - a₂.val) + t.val := rfl
      have ht1 : t.val + j < b₁.val - a₁.val + 1 := by omega
      have ht2 : (emb t).val + j < b₂.val - a₂.val + 1 := by rw [hemb]; omega
      simp only [ht1, ht2, ↓reduceDIte, restrictIcc_apply]
      have hval : a₁.val + (t.val + j) = a₂.val + ((emb t).val + j) := by rw [hemb]; omega
      exact congrArg θ (Fin.ext hval)
    have hsum_le : ∑ t : Fin (b₁.val - a₁.val + 1 - r), |discreteDiff r (restrictIcc a₁ b₁ θ) t| ≤
        ∑ t : Fin (b₂.val - a₂.val + 1 - r), |discreteDiff r (restrictIcc a₂ b₂ θ) t| :=
      calc ∑ t : Fin (b₁.val - a₁.val + 1 - r), |discreteDiff r (restrictIcc a₁ b₁ θ) t|
          = ∑ t ∈ Finset.univ.map emb, |discreteDiff r (restrictIcc a₂ b₂ θ) t| := by
            rw [Finset.sum_map]; exact Finset.sum_congr rfl fun t _ ↦ by rw [hdiff_eq t]
        _ ≤ ∑ u : Fin (b₂.val - a₂.val + 1 - r), |discreteDiff r (restrictIcc a₂ b₂ θ) u| :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _
    rw [totalVariation_def, totalVariation_def]
    exact mul_le_mul hpow_le hsum_le (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
  · have hI0 : intervalTotalVariation r I θ = 0 := by simp [intervalTotalVariation_def, hI]
    rw [hI0]; exact intervalTotalVariation_nonneg _ _ _

end ApproxPoly

end Papers.arxiv_2410_03041
