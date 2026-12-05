module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr Blaschke, "Coval description of the
   boundary of a numerical range and the secondary values of a matrix", arXiv:2410.03744 (v1),
   https://arxiv.org/abs/2410.03744. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03744.PrimalKippenhahnPoly

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.FinCases

/-!
# Vanishing of the Primal Kippenhahn Polynomial on `C(A)` and `∂W(A)`

Proof that the $3 \times 3$ primal Kippenhahn polynomial `primalKippenhahnPoly A` vanishes on both
the primal Kippenhahn curve $C(A)$ and the full boundary $\partial W(A)$ of the numerical range.

## Main declarations

- `Papers.arxiv_2410_03744.eval_primalKippenhahnPoly_eq_zero_of_mem_kippenhahnCurve`:
  vanishing of `primalKippenhahnPoly A` on $C(A)$.
- `Papers.arxiv_2410_03744.eval_primalKippenhahnPoly_eq_zero_of_mem_frontier_numericalRange`:
  vanishing of `primalKippenhahnPoly A` on $\partial W(A)$.

All theorems are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_03744

open Complex Matrix Filter
open scoped InnerProductSpace Topology

section PrimalKippenhahnVanishingSection

private lemma cubic_common_root_disc_zero {A B C D m : ℝ}
    (hf : A * m ^ 3 + B * m ^ 2 + C * m + D = 0) (hdf : 3 * A * m ^ 2 + 2 * B * m + C = 0) :
    cubicDiscriminant A B C D = 0 := by
  rw [cubicDiscriminant_def]
  by_cases hA : A = 0
  · subst hA
    have hq : C ^ 2 - 4 * B * D = 0 := by linear_combination (2 * B * m + C) * hdf - 4 * B * hf
    linear_combination B ^ 2 * hq
  · set u := B ^ 2 - 3 * A * C
    set v := B * C - 9 * A * D
    set w := C ^ 2 - 3 * B * D
    have hr1 : B * m ^ 2 + 2 * C * m + 3 * D = 0 := by linear_combination 3 * hf - m * hdf
    have hr2 : 2 * u * m + v = 0 := by dsimp [u, v]; linear_combination B * hdf - 3 * A * hr1
    by_cases hu : u = 0
    · have hv : v = 0 := by rw [hu] at hr2; linarith
      have hid : v ^ 2 - 4 * u * w = -3 * (B ^ 2 * C ^ 2 - 4 * A * C ^ 3 - 4 * B ^ 3 * D -
          27 * A ^ 2 * D ^ 2 + 18 * A * B * C * D) := by dsimp [u, v, w]; ring
      rw [hu, hv] at hid; linarith
    · have hid : 3 * A * v ^ 2 - 4 * B * u * v + 4 * C * u ^ 2 = -9 * A * (B ^ 2 * C ^ 2 -
          4 * A * C ^ 3 - 4 * B ^ 3 * D - 27 * A ^ 2 * D ^ 2 + 18 * A * B * C * D) := by
        dsimp [u, v]; ring
      have hsub : 3 * A * v ^ 2 - 4 * B * u * v + 4 * C * u ^ 2 =
          4 * u ^ 2 * (3 * A * m ^ 2 + 2 * B * m + C) := by
        rw [show v = -2 * u * m by linarith]; ring
      rw [hdf, mul_zero] at hsub
      exact (mul_eq_zero.mp (by linarith : 9 * A * (B ^ 2 * C ^ 2 - 4 * A * C ^ 3 -
        4 * B ^ 3 * D - 27 * A ^ 2 * D ^ 2 + 18 * A * B * C * D) = 0)).resolve_left
        (mul_ne_zero (by norm_num) hA)

private lemma cubicDiscriminant_eq_zero_of_pderiv_eq_zero {c3 c2 c1 c0 u v : ℝ}
    (huv : u ≠ 0 ∨ v ≠ 0) (hu : 3 * c3 * u ^ 2 + 2 * c2 * u * v + c1 * v ^ 2 = 0)
    (hv : c2 * u ^ 2 + 2 * c1 * u * v + 3 * c0 * v ^ 2 = 0) :
    cubicDiscriminant c3 c2 c1 c0 = 0 := by
  by_cases hv0 : v = 0
  · subst hv0
    have hu0 : u ≠ 0 := huv.resolve_right (by simp)
    have hc3 : c3 = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp (by linarith :
      3 * c3 * u ^ 2 = 0)).resolve_right (pow_ne_zero 2 hu0))).resolve_left (by norm_num)
    have hc2 : c2 = 0 := (mul_eq_zero.mp (by linarith : c2 * u ^ 2 = 0)).resolve_right
      (pow_ne_zero 2 hu0)
    rw [cubicDiscriminant_def, hc3, hc2]; ring
  · have hcube : c3 * u ^ 3 + c2 * u ^ 2 * v + c1 * u * v ^ 2 + c0 * v ^ 3 = 0 := by
      linear_combination (u * hu + v * hv) / 3
    apply cubic_common_root_disc_zero (m := u / v)
    · field_simp [hv0]; linarith
    · field_simp [hv0]; linarith

private lemma eval_primalKippenhahnPoly_eq_zero_of_pderiv_prop (A : Matrix (Fin 3) (Fin 3) ℂ)
    {z : ℂ} {u v w : ℝ} (huv : u ≠ 0 ∨ v ≠ 0) (hw : w = -(u * z.re + v * z.im))
    (hre : z.re * MvPolynomial.eval ![u, v,
      w] (MvPolynomial.pderiv 2 (homogeneousKippenhahnPoly A)) =
      MvPolynomial.eval ![u, v, w] (MvPolynomial.pderiv 0 (homogeneousKippenhahnPoly A)))
    (him : z.im * MvPolynomial.eval ![u, v,
      w] (MvPolynomial.pderiv 2 (homogeneousKippenhahnPoly A)) =
      MvPolynomial.eval ![u, v, w] (MvPolynomial.pderiv 1 (homogeneousKippenhahnPoly A))) :
    MvPolynomial.eval ![z.re, z.im] (primalKippenhahnPoly A) = 0 := by
  rw [eval_primalKippenhahnPoly]
  set c3 := MvPolynomial.eval ![z.re, z.im] (primalKippenhahnCoeff3 A)
  set c2 := MvPolynomial.eval ![z.re, z.im] (primalKippenhahnCoeff2 A)
  set c1 := MvPolynomial.eval ![z.re, z.im] (primalKippenhahnCoeff1 A)
  set c0 := MvPolynomial.eval ![z.re, z.im] (primalKippenhahnCoeff0 A)
  have hgu : HasDerivAt (fun U : ℝ ↦ homogeneousKippenhahnPolyEval A U v (-(U * z.re + v * z.im)))
      (3 * c3 * u ^ 2 + 2 * c2 * u * v + c1 * v ^ 2) u := by
    have hpoly : HasDerivAt (fun U : ℝ ↦ c3 * U ^ 3 + c2 * U ^ 2 * v + c1 * U * v ^ 2 + c0 * v ^ 3)
        (3 * c3 * u ^ 2 + 2 * c2 * u * v + c1 * v ^ 2) u := by
      have h3 := ((hasDerivAt_id' u).pow 3).const_mul c3
      have h2 := (((hasDerivAt_id' u).pow 2).const_mul c2).mul_const v
      have h1 := ((hasDerivAt_id' u).const_mul c1).mul_const (v ^ 2)
      exact ((((h3.add h2).add h1).add_const (c0 * v ^ 3)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    exact hpoly.congr_of_eventuallyEq (Eventually.of_forall fun U ↦
      kippenhahnPolyEval_neg_linear_eq_cubic A z.re z.im U v)
  have hgu' : HasDerivAt (fun U : ℝ ↦ homogeneousKippenhahnPolyEval A U v (-(U * z.re + v * z.im)))
      (MvPolynomial.eval ![u, v, w] (MvPolynomial.pderiv 0 (homogeneousKippenhahnPoly A)) -
        z.re * MvPolynomial.eval ![u, v, w] (MvPolynomial.pderiv 2 (homogeneousKippenhahnPoly A)))
      u := by
    have hcomp := hasDerivAt_eval_comp_fin_three (homogeneousKippenhahnPoly A)
      ![fun U ↦ U, fun _ ↦ v, fun U ↦ -(U * z.re + v * z.im)] ![1, 0, -z.re] u (fun i ↦ by
        fin_cases i
        · exact hasDerivAt_id' u
        · exact hasDerivAt_const u v
        · exact ((((hasDerivAt_id' u).mul_const z.re).add_const (v * z.im)).neg
            |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp))
    refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun U ↦ ?_)).congr_deriv ?_
    · rw [← eval_homogeneousKippenhahnPoly]
      exact congrArg (fun g ↦ MvPolynomial.eval g _) (by ext i; fin_cases i <;> rfl)
    · rw [Fin.sum_univ_three]
      rw [show (fun j : Fin 3 ↦ ![fun U ↦ U, fun _ ↦ v, fun U ↦ -(U * z.re + v * z.im)] j u) =
        ![u, v, w] by ext i; fin_cases i <;> simp [hw]]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]; ring
  have hgv : HasDerivAt (fun V : ℝ ↦ homogeneousKippenhahnPolyEval A u V (-(u * z.re + V * z.im)))
      (c2 * u ^ 2 + 2 * c1 * u * v + 3 * c0 * v ^ 2) v := by
    have hpoly : HasDerivAt (fun V : ℝ ↦ c3 * u ^ 3 + c2 * u ^ 2 * V + c1 * u * V ^ 2 + c0 * V ^ 3)
        (c2 * u ^ 2 + 2 * c1 * u * v + 3 * c0 * v ^ 2) v := by
      have h2 := (hasDerivAt_id' v).const_mul (c2 * u ^ 2)
      have h1 := ((hasDerivAt_id' v).pow 2).const_mul (c1 * u)
      have h0 := ((hasDerivAt_id' v).pow 3).const_mul c0
      exact (((((hasDerivAt_const v (c3 * u ^ 3)).add h2).add h1).add h0).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    exact hpoly.congr_of_eventuallyEq (Eventually.of_forall fun V ↦
      kippenhahnPolyEval_neg_linear_eq_cubic A z.re z.im u V)
  have hgv' : HasDerivAt (fun V : ℝ ↦ homogeneousKippenhahnPolyEval A u V (-(u * z.re + V * z.im)))
      (MvPolynomial.eval ![u, v, w] (MvPolynomial.pderiv 1 (homogeneousKippenhahnPoly A)) -
        z.im * MvPolynomial.eval ![u, v, w] (MvPolynomial.pderiv 2 (homogeneousKippenhahnPoly A)))
      v := by
    have hcomp := hasDerivAt_eval_comp_fin_three (homogeneousKippenhahnPoly A)
      ![fun _ ↦ u, fun V ↦ V, fun V ↦ -(u * z.re + V * z.im)] ![0, 1, -z.im] v (fun i ↦ by
        fin_cases i
        · exact hasDerivAt_const v u
        · exact hasDerivAt_id' v
        · exact ((((hasDerivAt_id' v).mul_const z.im).const_add (u * z.re)).neg
            |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp))
    refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun V ↦ ?_)).congr_deriv ?_
    · rw [← eval_homogeneousKippenhahnPoly]
      exact congrArg (fun g ↦ MvPolynomial.eval g _) (by ext i; fin_cases i <;> rfl)
    · rw [Fin.sum_univ_three]
      rw [show (fun j : Fin 3 ↦ ![fun _ ↦ u, fun V ↦ V, fun V ↦ -(u * z.re + V * z.im)] j v) =
        ![u, v, w] by ext i; fin_cases i <;> simp [hw]]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]; ring
  exact cubicDiscriminant_eq_zero_of_pderiv_eq_zero huv
    ((hgu.unique hgu').trans (sub_eq_zero.mpr hre.symm))
    ((hgv.unique hgv').trans (sub_eq_zero.mpr him.symm))

private lemma continuous_eval_mvPoly_complex (P : MvPolynomial (Fin 2) ℝ) :
    Continuous (fun z : ℂ ↦ MvPolynomial.eval ![z.re, z.im] P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using continuous_const
  | add p q hp hq =>
    have hadd : (fun z : ℂ ↦ MvPolynomial.eval ![z.re, z.im] (p + q)) =
        fun z : ℂ ↦ MvPolynomial.eval ![z.re, z.im] p + MvPolynomial.eval ![z.re, z.im] q := by
      ext z; simp
    rw [hadd]; exact hp.add hq
  | mul_X p k hp =>
    have hmul : (fun z : ℂ ↦ MvPolynomial.eval ![z.re, z.im] (p * MvPolynomial.X k)) =
        fun z : ℂ ↦ MvPolynomial.eval ![z.re, z.im] p * (![z.re, z.im] k) := by
      ext z; simp
    rw [hmul]
    exact hp.mul (by
      match k with | 0 => exact Complex.continuous_re | 1 => exact Complex.continuous_im)

/-- The primal Kippenhahn polynomial vanishes on the entire primal Kippenhahn curve $C(A)$. -/
theorem eval_primalKippenhahnPoly_eq_zero_of_mem_kippenhahnCurve (A : Matrix (Fin 3) (Fin 3) ℂ)
    {z : ℂ} (hz : z ∈ kippenhahnCurve A) :
    MvPolynomial.eval ![z.re, z.im] (primalKippenhahnPoly A) = 0 := by
  rw [kippenhahnCurve_def] at hz
  have hclosed : IsClosed {w : ℂ | MvPolynomial.eval ![w.re, w.im] (primalKippenhahnPoly A) = 0} :=
    isClosed_eq (continuous_eval_mvPoly_complex (primalKippenhahnPoly A)) continuous_const
  refine closure_minimal (fun w hw ↦ ?_) hclosed hz
  obtain ⟨u, v, w', h0, hdw, hre, him⟩ := mem_kippenhahnSmoothDual_iff.mp hw
  have heul := euler_homogeneousKippenhahnPoly A u v w'
  rw [h0, mul_zero] at heul
  have hw' : w' = -(u * w.re + v * w.im) := by
    have hlin : (u * w.re + v * w.im + w') *
        MvPolynomial.eval ![u, v, w'] (MvPolynomial.pderiv 2 (homogeneousKippenhahnPoly A)) =
          0 := by
      linear_combination heul + u * hre + v * him
    linarith [(mul_eq_zero.mp hlin).resolve_right hdw]
  have huv : u ≠ 0 ∨ v ≠ 0 := by
    by_contra h; push Not at h; rcases h with ⟨rfl, rfl⟩
    rw [show w' = 0 by simp [hw']] at hdw
    have hd0 : HasDerivAt (fun t : ℝ ↦ homogeneousKippenhahnPolyEval A 0 0 t) 0 0 := by
      have hcube : (fun t : ℝ ↦ homogeneousKippenhahnPolyEval A 0 0 t) = fun t ↦ t ^ 3 := by
        ext t; apply Complex.ofReal_injective
        rw [ofReal_homogeneousKippenhahnPolyEval]; simp
      rw [hcube]; simpa using hasDerivAt_pow 3 (0 : ℝ)
    exact hdw ((hasDerivAt_homogeneousKippenhahnPolyEval_w A 0 0 0).unique hd0)
  exact eval_primalKippenhahnPoly_eq_zero_of_pderiv_prop A huv hw' hre him

private lemma exists_supporting_line_of_mem_frontier {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) {z : ℂ} (hz : z ∈ frontier A.numericalRange) :
    ∃ p θ : ℝ, pedalCoord p θ z = 0 ∧ ∀ w ∈ A.numericalRange, 0 ≤ pedalCoord p θ w := by
  have hz_mem : z ∈ A.numericalRange :=
    A.isCompact_numericalRange.isClosed.closure_eq ▸ frontier_subset_closure hz
  by_cases hint : (interior A.numericalRange).Nonempty
  · obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point A.convex_numericalRange.interior
      isOpen_interior hz.2
    have ⟨w₀, hw₀⟩ := hint
    have hflin (w : ℂ) : f w = f 1 * w.re + f I * w.im := by
      have hw : w = w.re • (1 : ℂ) + w.im • I := by apply Complex.ext <;> simp [Complex.real_smul]
      conv_lhs => rw [hw]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
    let u : ℂ := ⟨-f I, f 1⟩
    have hu_ne : u ≠ 0 := fun h0 ↦ by
      have hf1 : f 1 = 0 := congrArg Complex.im h0
      have hfI : f I = 0 := neg_eq_zero.mp (congrArg Complex.re h0)
      linarith [hf w₀ hw₀, show f w₀ = 0 by rw [hflin, hf1, hfI]; ring,
        show f z = 0 by rw [hflin, hf1, hfI]; ring]
    have hr_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    let θ : ℝ := Complex.arg u
    let p : ℝ := f z / ‖u‖
    have hped (w : ℂ) : pedalCoord p θ w = (f z - f w) / ‖u‖ := by
      rw [pedalCoord_def, show Real.cos θ = -f I / ‖u‖ by simpa [θ, u] using Complex.cos_arg hu_ne,
        show Real.sin θ = f 1 / ‖u‖ by simpa [θ, u] using Complex.sin_arg u, hflin w]
      dsimp only [p]; field_simp [hr_pos.ne']; ring
    have hle (w : ℂ) (hw : w ∈ A.numericalRange) : f w ≤ f z :=
      closure_minimal (fun y hy ↦ (hf y hy).le) (isClosed_le f.continuous continuous_const)
        (A.convex_numericalRange.closure_interior_eq_closure_of_nonempty_interior hint ▸
          subset_closure hw)
    refine ⟨p, θ, by rw [hped, sub_self, zero_div], fun w hw ↦ ?_⟩
    rw [hped]; exact div_nonneg (sub_nonneg.mpr (hle w hw)) hr_pos.le
  · rw [Set.not_nonempty_iff_eq_empty] at hint
    have hcol : Collinear ℝ A.numericalRange := by
      by_contra hncol
      have hex : ∃ w₁ ∈ A.numericalRange, ∃ w₂ ∈ A.numericalRange, tripleAreaDet z w₁ w₂ ≠ 0 := by
        by_contra hall; push Not at hall; apply hncol; rw [collinear_iff_of_mem hz_mem]
        by_cases hsing : ∀ w ∈ A.numericalRange, w = z
        · exact ⟨0, fun w hw ↦ ⟨0, by simp [hsing w hw]⟩⟩
        · push Not at hsing; obtain ⟨w₁, hw₁, hw₁z⟩ := hsing
          refine ⟨w₁ - z, fun w hw ↦ ?_⟩
          have h3 := (collinear_complex_iff_tripleAreaDet_eq_zero z w₁ w).mpr (hall w₁ hw₁ w hw)
          rw [collinear_iff_of_mem (p₀ := z) (by simp)] at h3
          obtain ⟨v, hv⟩ := h3; obtain ⟨r₁, hr₁⟩ := hv w₁ (by simp); obtain ⟨r₂, hr₂⟩ :=
            hv w (by simp)
          have hr₁0 : r₁ ≠ 0 := fun h0 ↦ hw₁z (by simpa [h0] using hr₁)
          refine ⟨r₂ / r₁, ?_⟩
          have hv_eq : w₁ - z = r₁ • v := by rw [hr₁, vadd_eq_add, add_sub_cancel_right]
          rw [hr₂, vadd_eq_add, vadd_eq_add, hv_eq, smul_smul, div_mul_cancel₀ _ hr₁0]
      obtain ⟨w₁, hw₁, w₂, hw₂, hdet⟩ := hex
      let e : (ℝ × ℝ) →ₗ[ℝ] ℂ :=
        { toFun := fun q ↦ q.1 • (w₁ - z) + q.2 • (w₂ - z)
          map_add' := fun a b ↦ by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
          map_smul' := fun r a ↦ by simp [smul_add]; ring }
      have he_inj : Function.Injective e := by
        rw [injective_iff_map_eq_zero]; rintro ⟨s, t⟩ hst
        have hre := congrArg Complex.re hst; have him := congrArg Complex.im hst
        simp only [e, LinearMap.coe_mk, AddHom.coe_mk, Complex.add_re, Complex.add_im,
          Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.sub_re, Complex.sub_im, Complex.zero_re, Complex.zero_im, zero_mul, sub_zero,
          add_zero] at hre him
        rw [tripleAreaDet_def] at hdet
        exact Prod.ext
          ((mul_eq_zero.mp (by linear_combination (w₂.im - z.im) * hre - (w₂.re - z.re) * him :
            s * ((w₁.re - z.re) * (w₂.im - z.im) - (w₂.re - z.re) * (w₁.im - z.im)) =
              0)).resolve_right
            hdet)
          ((mul_eq_zero.mp (by linear_combination -(w₁.im - z.im) * hre + (w₁.re - z.re) * him :
            t * ((w₁.re - z.re) * (w₂.im - z.im) - (w₂.re - z.re) * (w₁.im - z.im)) =
              0)).resolve_right
            hdet)
      let L : (ℝ × ℝ) ≃L[ℝ] ℂ := (LinearEquiv.ofBijective e ⟨he_inj,
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (by simp [Module.finrank_prod,
            Complex.finrank_real_complex])).mp he_inj⟩).toContinuousLinearEquiv
      let U : Set (ℝ × ℝ) := {q | 0 < q.1 ∧ 0 < q.2 ∧ q.1 + q.2 < 1}
      have hVopen : IsOpen ((fun q : ℝ × ℝ ↦ z + L q) '' U) := by
        have hUopen : IsOpen U := (isOpen_lt continuous_const continuous_fst).inter
          ((isOpen_lt continuous_const continuous_snd).inter
            (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))
        simpa [Set.image_image] using (Homeomorph.addLeft z).isOpenMap (L '' U)
          (L.isOpenMap U hUopen)
      have hVsub : (fun q : ℝ × ℝ ↦ z + L q) '' U ⊆ A.numericalRange := by
        rintro _ ⟨⟨s, t⟩, ⟨hs, ht, hst⟩, rfl⟩
        have ht1 : (1 - t : ℝ) ≠ 0 := by linarith
        have hcomb : z + L (s, t) =
            (1 - t) • (((1 - s - t) / (1 - t)) • z + (s / (1 - t)) • w₁) + t • w₂ := by
          change z + (s • (w₁ - z) + t • (w₂ - z)) = _
          simp only [smul_add, smul_sub, smul_smul, mul_div_cancel₀ _ ht1, sub_smul, one_smul]; abel
        dsimp only; rw [hcomb]
        exact A.convex_numericalRange
          (A.convex_numericalRange hz_mem hw₁ (div_nonneg (by linarith) (by linarith))
            (div_nonneg hs.le (by linarith)) (by field_simp [ht1]; ring))
          hw₂ (by linarith) ht.le (by ring)
      have hmem : z + L (1 / 4, 1 / 4) ∈ interior A.numericalRange :=
        interior_maximal hVsub hVopen ⟨(1 / 4, 1 / 4), by norm_num [U], rfl⟩
      rw [hint] at hmem; exact hmem
    rw [collinear_iff_of_mem hz_mem] at hcol; obtain ⟨v, hv⟩ := hcol
    let θ : ℝ := if v = 0 then 0 else Complex.arg v
    let p : ℝ := Real.sin θ * z.re - Real.cos θ * z.im
    have hperp : Real.cos θ * v.im - Real.sin θ * v.re = 0 := by
      by_cases hv0 : v = 0
      · simp [hv0]
      · simp only [θ, ite_eq_right_iff.mpr fun h ↦ absurd h hv0, Complex.cos_arg hv0,
          Complex.sin_arg v]; ring
    refine ⟨p, θ, by rw [pedalCoord_def]; dsimp only [p]; ring, fun w hw ↦ ?_⟩
    obtain ⟨r, rfl⟩ := hv w hw
    have hval : pedalCoord p θ (r • v +ᵥ z) = 0 := by
      rw [pedalCoord_def, vadd_eq_add]
      simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      dsimp only [p]; linear_combination r * hperp
    rw [hval]

private lemma inner_pedalMatrix_eq {n : Type*} [Fintype n] [DecidableEq n] (p θ : ℝ)
    (A : Matrix n n ℂ) {x : EuclideanSpace ℂ n} (hx : ‖x‖ = 1) :
    ⟪x, (pedalMatrix p θ A).toEuclideanLin x⟫_ℂ =
      (pedalCoord p θ ⟪x, A.toEuclideanLin x⟫_ℂ : ℂ) := by
  have h1 : (∑ i : n, inner ℂ (x i) (x i)) = 1 := by
    rw [← PiLp.inner_apply, inner_self_eq_norm_sq_to_K, hx]; simp
  have hstar : star ⟪x, A.toEuclideanLin x⟫_ℂ = ⟪x, Aᴴ.toEuclideanLin x⟫_ℂ := by
    simp only [PiLp.inner_apply, toLpLin_apply, mulVec, dotProduct, RCLike.inner_apply,
      star_sum, star_mul', Complex.star_def, conjTranspose_apply, Finset.sum_mul,
      starRingEnd_self_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [pedalMatrix_def, ofReal_pedalCoord_eq, hstar]
  simp only [toLpLin_apply, add_mulVec, sub_mulVec, smul_mulVec, one_mulVec,
    PiLp.inner_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, inner_add_right,
    inner_sub_right, inner_smul_right, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, h1, mul_one]

/-- The primal Kippenhahn polynomial vanishes at every boundary point $z \in \partial W(A)$
of the numerical range of a $3 \times 3$ matrix. -/
theorem eval_primalKippenhahnPoly_eq_zero_of_mem_frontier_numericalRange
    (A : Matrix (Fin 3) (Fin 3) ℂ) {z : ℂ} (hz : z ∈ frontier A.numericalRange) :
    MvPolynomial.eval ![z.re, z.im] (primalKippenhahnPoly A) = 0 := by
  have hz_mem : z ∈ A.numericalRange :=
    A.isCompact_numericalRange.isClosed.closure_eq ▸ frontier_subset_closure hz
  obtain ⟨p, θ, hz0, hge⟩ := exists_supporting_line_of_mem_frontier A hz
  let u : ℝ := -Real.sin θ
  let v : ℝ := Real.cos θ
  let w : ℝ := p
  have huv : u ≠ 0 ∨ v ≠ 0 := by
    by_contra h; push Not at h; have htrig := Real.sin_sq_add_cos_sq θ
    simp only [u, v, neg_eq_zero] at h; rw [h.1, h.2] at htrig; norm_num at htrig
  have hw : w = -(u * z.re + v * z.im) := by
    rw [pedalCoord_def] at hz0; simp only [u, v, w]; linarith
  let M : Matrix (Fin 3) (Fin 3) ℂ := pedalMatrix p θ A
  have hM : M.IsHermitian := isHermitian_pedalMatrix p θ A
  let U : Matrix (Fin 3) (Fin 3) ℂ := hM.eigenvectorUnitary
  have hU : U ∈ unitaryGroup (Fin 3) ℂ := SetLike.coe_mem _
  let B : Matrix (Fin 3) (Fin 3) ℂ := Uᴴ * A * U
  have hM_eq : (u : ℂ) • realPartMatrix A + (v : ℂ) • imagPartMatrix A + (w : ℂ) • 1 = M := by
    simp only [M, u, v, w, pedalMatrix_eq_realPart_imagPart, Complex.ofReal_neg, neg_smul]; abel
  have hdiag : (u : ℂ) • realPartMatrix B + (v : ℂ) • imagPartMatrix B +
      (w : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) =
      Matrix.diagonal (fun i ↦ (hM.eigenvalues i : ℂ)) := by
    have hUU : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
    have hconj : Uᴴ * M * U = Matrix.diagonal (fun i ↦ (hM.eigenvalues i : ℂ)) := by
      simpa [U, star_eq_conjTranspose, Unitary.conjStarAlgAut_apply, Function.comp_def] using
        hM.conjStarAlgAut_star_eigenvectorUnitary
    have hr : realPartMatrix B = Uᴴ * realPartMatrix A * U := by
      simpa [B, star_eq_conjTranspose] using realPartMatrix_conj_mul_mul U A
    have hi : imagPartMatrix B = Uᴴ * imagPartMatrix A * U := by
      simpa [B, star_eq_conjTranspose] using imagPartMatrix_conj_mul_mul U A
    rw [← hconj, ← hM_eq, hr, hi]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hUU]
  have hpedB : pedalMatrix p θ B = Matrix.diagonal (fun i ↦ (hM.eigenvalues i : ℂ)) := by
    rw [← hdiag, pedalMatrix_eq_realPart_imagPart]; simp only [u, v, w, Complex.ofReal_neg,
      neg_smul]
    abel
  have hμ_nonneg (i : Fin 3) : 0 ≤ hM.eigenvalues i := by
    have hmem : (hM.eigenvalues i : ℂ) ∈ (pedalMatrix p θ B).numericalRange := by
      rw [hpedB]; simpa using Matrix.diag_mem_numericalRange
        (Matrix.diagonal (fun j ↦ (hM.eigenvalues j : ℂ))) i
    obtain ⟨y, hy_norm, hy_eq⟩ := Matrix.mem_numericalRange_iff.mp hmem
    rw [inner_pedalMatrix_eq p θ B hy_norm] at hy_eq
    have hyA : ⟪y, B.toEuclideanLin y⟫_ℂ ∈ A.numericalRange := by
      rw [← Matrix.numericalRange_conjTranspose_mul_mul_unitary hU A]
      exact Matrix.mem_numericalRange_iff.mpr ⟨y, hy_norm, rfl⟩
    exact Complex.ofReal_injective hy_eq ▸ hge _ hyA
  obtain ⟨hdu, hdv, hdw'⟩ := kippenhahn_pderiv_of_diagonal_pencil B u v w hM.eigenvalues hdiag
  rw [homogeneousKippenhahnPoly_conj_unitary hU] at hdu hdv hdw'
  have hz_B : z ∈ B.numericalRange := by
    rwa [Matrix.numericalRange_conjTranspose_mul_mul_unitary hU]
  obtain ⟨x, hx_norm, hx_eq⟩ := Matrix.mem_numericalRange_iff.mp hz_B
  have hsum_zero : ∑ i : Fin 3, ‖x i‖ ^ 2 * hM.eigenvalues i = 0 := by
    have hinner := inner_pedalMatrix_eq p θ B hx_norm
    rw [hx_eq, hz0, Complex.ofReal_zero, hpedB, PiLp.inner_apply] at hinner
    have hreal : (∑ i : Fin 3, inner ℂ (x i)
        ((Matrix.diagonal (fun j ↦ (hM.eigenvalues j : ℂ))).toEuclideanLin x i)) =
        ((∑ i : Fin 3, ‖x i‖ ^ 2 * hM.eigenvalues i : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [toLpLin_apply, mulVec_diagonal, RCLike.inner_apply]
      rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul,
        mul_comm (hM.eigenvalues i)]
    exact Complex.ofReal_injective (hreal.symm.trans hinner)
  have hterm0 (i : Fin 3) : ‖x i‖ ^ 2 * hM.eigenvalues i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (sq_nonneg _) (hμ_nonneg j)).mp hsum_zero i (Finset.mem_univ i)
  obtain ⟨k, hxk⟩ : ∃ k : Fin 3, x k ≠ 0 := by
    by_contra hall; push Not at hall
    have hx0 : x = 0 := by ext i; exact hall i
    simp [hx0] at hx_norm
  have hμk : hM.eigenvalues k = 0 :=
    (mul_eq_zero.mp (hterm0 k)).resolve_left (pow_ne_zero 2 (norm_ne_zero_iff.mpr hxk))
  have hpderiv : z.re * MvPolynomial.eval ![u, v, w]
      (MvPolynomial.pderiv 2 (homogeneousKippenhahnPoly A)) =
      MvPolynomial.eval ![u, v, w] (MvPolynomial.pderiv 0 (homogeneousKippenhahnPoly A)) ∧
    z.im * MvPolynomial.eval ![u, v, w]
      (MvPolynomial.pderiv 2 (homogeneousKippenhahnPoly A)) =
      MvPolynomial.eval ![u, v, w] (MvPolynomial.pderiv 1 (homogeneousKippenhahnPoly A)) := by
    by_cases hmulti : ∃ j : Fin 3, j ≠ k ∧ hM.eigenvalues j = 0
    · obtain ⟨j, hjk, hμj⟩ := hmulti
      have hall (i : Fin 3) : ∏ l ∈ Finset.univ.erase i, hM.eigenvalues l = 0 := by
        by_cases hik : i = k
        · exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hik ▸ hjk, Finset.mem_univ j⟩) hμj
        · exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hik, Finset.mem_univ k⟩) hμk
      simp [hdu, hdv, hdw', hall]
    · push Not at hmulti
      have hx_other (i : Fin 3) (hi : i ≠ k) : x i = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp
          ((mul_eq_zero.mp (hterm0 i)).resolve_right (hmulti i hi)))
      have hxk_sq : ‖x k‖ ^ 2 = 1 := by
        have hsq := EuclideanSpace.norm_sq_eq x
        rw [hx_norm, one_pow, Finset.sum_eq_single k (fun i _ hi ↦ by simp [hx_other i hi])
          (by simp)] at hsq
        exact hsq.symm
      have hzB : z = B k k := by
        rw [← hx_eq, PiLp.inner_apply, Finset.sum_eq_single k
          (fun i _ hi ↦ by simp [hx_other i hi]) (by simp)]
        simp only [toLpLin_apply, mulVec, dotProduct, RCLike.inner_apply]
        rw [Finset.sum_eq_single k (fun i _ hi ↦ by simp [hx_other i hi]) (by simp),
          mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, hxk_sq, Complex.ofReal_one,
          mul_one]
      have herase (i : Fin 3) (hi : i ≠ k) : ∏ l ∈ Finset.univ.erase i, hM.eigenvalues l = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hi.symm, Finset.mem_univ k⟩) hμk
      constructor
      · rw [hdu, hdw', Finset.sum_eq_single k (fun i _ hi ↦ herase i hi) (by simp),
          Finset.sum_eq_single k (fun i _ hi ↦ by rw [herase i hi, mul_zero]) (by simp), hzB]
      · rw [hdv, hdw', Finset.sum_eq_single k (fun i _ hi ↦ herase i hi) (by simp),
          Finset.sum_eq_single k (fun i _ hi ↦ by rw [herase i hi, mul_zero]) (by simp), hzB]
  exact eval_primalKippenhahnPoly_eq_zero_of_pderiv_prop A huv hw hpderiv.1 hpderiv.2

end PrimalKippenhahnVanishingSection

end Papers.arxiv_2410_03744
