module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey V. Stasenko, Alexander N. Kirdin,
   "Preservation of dissipativity in dimensionality reduction", arXiv:2410.11889,
   https://arxiv.org/abs/2410.11889. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Papers.arxiv_2410_11889.Defs

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Csiszár–Morimoto Divergences and Monotone Trees

This module formalizes Sections 3.6 and 4 of Stasenko and Kirdin (`arXiv:2410.11889`):

## Main declarations

* `csiszarMorimotoDivergence`: Csiszár–Morimoto $f$-divergence
  $H_f(x; x^{\mathrm{eq}}) = \sum_i x_i^{\mathrm{eq}} f(x_i / x_i^{\mathrm{eq}})$
  (`\eqref{Morimoto}`, Section 3.6).
* `fderiv_csiszarMorimotoDivergence`, `shahshahaniInner_csiszarMorimotoDivergence`,
  `shahshahaniGrad_csiszarMorimotoDivergence`, `csiszarMorimotoDivergence_stronglyConvexOnBox`:
  exact first partial derivatives, diagonal Hessian / Shahshahani inner product, Shahshahani
  gradient vector $e_x$, and strong convexity on bounded positive boxes.
* `klDivergenceCoord`, `centeredKLDivergence`, `burgDivergence`: concrete Shahshahani inner
  products and gradients for the Kullback–Leibler divergence ($f(z) = z \ln z$), centered KL
  divergence ($f(z) = z(\ln z - 1)$), and relative Burg entropy ($f(z) = -\ln z$), together
  with `klDivergenceCoord_eq_toReal_klDiv` linking `klDivergenceCoord` to
  `InformationTheory.klDiv`.
* `SmoothImmersedTree`, `IsMonotoneTree`: smoothly immersed trees in $U$ along which $H$ is
  strictly monotone along every simple path and has non-vanishing derivative along every edge
  arc (Section 4, `\label{monoton}`).
* `monotoneTree_existsUnique_min_vertex`, `monotoneTreeArcProjector`,
  `monotoneTreeArcProjector_preserves_dissipativity`, `monotoneTreeArcProjector_symm`,
  `monotoneTree_descent_toward_min`: uniqueness of the global minimum vertex $v^*$, unique
  dissipativity-preserving arc projector, orientation-reversal invariance, and descent along
  the unique path to $v^*$.

## Source correspondence

* Section 3.6 (`\label{SecMorimoto}`), equation `\eqref{Morimoto}`.
* Section 4 (`\label{monoton}`).
-/

@[expose] public section

namespace Papers.arxiv_2410_11889

section CsiszarMorimotoDivergences

open scoped BigOperators Topology

/-- Csiszár–Morimoto $f$-divergence (`\eqref{Morimoto}`, Section 3.6):
$H_f(x; x^{\mathrm{eq}}) = \sum_{i=1}^n x_i^{\mathrm{eq}} f(x_i / x_i^{\mathrm{eq}})$. -/
noncomputable def csiszarMorimotoDivergence {n : ℕ} (f : ℝ → ℝ)
    (x_eq x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, x_eq i * f (x i / x_eq i)

theorem csiszarMorimotoDivergence_def {n : ℕ} (f : ℝ → ℝ)
    (x_eq x : EuclideanSpace ℝ (Fin n)) :
    csiszarMorimotoDivergence f x_eq x = ∑ i : Fin n, x_eq i * f (x i / x_eq i) :=
  rfl

/-- Bounded open coordinate box $\{x \in \mathbb{R}^n \mid \forall i,\, a_i < x_i < b_i\}$. -/
def coordOpenBox {n : ℕ} (a b : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, a i < x i ∧ x i < b i}

theorem isOpen_coordOpenBox {n : ℕ} (a b : Fin n → ℝ) : IsOpen (coordOpenBox a b) := by
  have heq : coordOpenBox a b =
      ⋂ i : Fin n, ((fun x : EuclideanSpace ℝ (Fin n) ↦ x i) ⁻¹' Set.Ioo (a i) (b i)) := by
    ext x
    simp [coordOpenBox, Set.mem_Ioo]
  rw [heq]
  refine isOpen_iInter_of_finite fun i ↦ ?_
  exact isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous

theorem convex_coordOpenBox {n : ℕ} (a b : Fin n → ℝ) : Convex ℝ (coordOpenBox a b) := by
  intro x hx y hy u v hu hv huv i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  constructor
  · have h_gt : u * a i + v * a i < u * x i + v * y i := by
      by_cases hu0 : u = 0
      · subst hu0
        simp only [zero_mul, zero_add] at huv ⊢
        subst huv
        simpa using (hy i).1
      · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
        exact add_lt_add_of_lt_of_le
          (mul_lt_mul_of_pos_left (hx i).1 hu_pos)
          (mul_le_mul_of_nonneg_left (hy i).1.le hv)
    calc a i = u * a i + v * a i := by linear_combination a i * huv.symm
      _ < u * x i + v * y i := h_gt
  · have h_lt : u * x i + v * y i < u * b i + v * b i := by
      by_cases hu0 : u = 0
      · subst hu0
        simp only [zero_mul, zero_add] at huv ⊢
        subst huv
        simpa using (hy i).2
      · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
        exact add_lt_add_of_lt_of_le
          (mul_lt_mul_of_pos_left (hx i).2 hu_pos)
          (mul_le_mul_of_nonneg_left (hy i).2.le hv)
    calc u * x i + v * y i < u * b i + v * b i := h_lt
      _ = b i := by linear_combination b i * huv

/-- First Fréchet derivative of the Csiszár–Morimoto $f$-divergence (`Section 3.6`):
$\partial H_f / \partial x_i = f'(x_i / x_i^{\mathrm{eq}})$ and
$D_x H_f(v) = \sum_i f'(x_i / x_i^{\mathrm{eq}}) v_i$. -/
theorem fderiv_csiszarMorimotoDivergence {n : ℕ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Ioi 0))
    {x_eq x : EuclideanSpace ℝ (Fin n)} (hx_eq : ∀ i, 0 < x_eq i) (hx : ∀ i, 0 < x i)
    (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (csiszarMorimotoDivergence f x_eq) x v =
      ∑ i : Fin n, deriv f (x i / x_eq i) * v i := by
  let proj : Fin n → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := fun i ↦ EuclideanSpace.proj i
  have hterm : ∀ i : Fin n,
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ x_eq i * f (z i / x_eq i))
        (deriv f (x i / x_eq i) • proj i) x := by
    intro i
    have hcoord : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) (proj i) x :=
      (proj i).hasFDerivAt
    have hdiv : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ z i / x_eq i)
        ((x_eq i)⁻¹ • proj i) x := by
      simpa [div_eq_inv_mul] using hcoord.const_mul (x_eq i)⁻¹
    have hf_diff : DifferentiableAt ℝ f (x i / x_eq i) :=
      (hf.contDiffAt (Ioi_mem_nhds (div_pos (hx i) (hx_eq i)))).differentiableAt (by simp)
    have hcomp := hf_diff.hasDerivAt.comp_hasFDerivAt x hdiv
    have hmul := hcomp.const_mul (x_eq i)
    have hcoeff : x_eq i • deriv f (x i / x_eq i) • (x_eq i)⁻¹ • proj i =
        deriv f (x i / x_eq i) • proj i := by
      rw [smul_smul, smul_smul]
      congr 1
      field_simp [(hx_eq i).ne']
    rw [hcoeff] at hmul
    exact hmul
  have hsum := HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  rw [Finset.sum_fn] at hsum
  have hfn : (fun z : EuclideanSpace ℝ (Fin n) ↦
      ∑ i : Fin n, x_eq i * f (z i / x_eq i)) = csiszarMorimotoDivergence f x_eq :=
    rfl
  rw [hfn] at hsum
  rw [hsum.fderiv]
  simp [proj]

/-- Second Fréchet derivative / Shahshahani inner product of the Csiszár–Morimoto
$f$-divergence (`Section 3.6`):
$\langle z \mid y \rangle_x =
  \sum_i f''(x_i / x_i^{\mathrm{eq}}) \frac{z_i y_i}{x_i^{\mathrm{eq}}}$. -/
theorem shahshahaniInner_csiszarMorimotoDivergence {n : ℕ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Ioi 0))
    {x_eq x : EuclideanSpace ℝ (Fin n)} (hx_eq : ∀ i, 0 < x_eq i) (hx : ∀ i, 0 < x i)
    (z y : EuclideanSpace ℝ (Fin n)) :
    shahshahaniInner (csiszarMorimotoDivergence f x_eq) x z y =
      ∑ i : Fin n, deriv (deriv f) (x i / x_eq i) * (z i * y i / x_eq i) := by
  let proj : Fin n → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := fun i ↦ EuclideanSpace.proj i
  let U_pos : Set (EuclideanSpace ℝ (Fin n)) := {w | ∀ i, 0 < w i}
  have hU_open : IsOpen U_pos := by
    have heq : U_pos =
        ⋂ i : Fin n, ((fun w : EuclideanSpace ℝ (Fin n) ↦ w i) ⁻¹' Set.Ioi 0) := by
      ext w; simp [U_pos]
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage (proj i).continuous
  let Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    fun w ↦ ∑ i : Fin n, deriv f (w i / x_eq i) • proj i
  have hev : fderiv ℝ (csiszarMorimotoDivergence f x_eq) =ᶠ[𝓝 x] Φ := by
    filter_upwards [hU_open.mem_nhds hx] with w hw
    ext v
    rw [fderiv_csiszarMorimotoDivergence hf hx_eq hw v]
    simp [Φ, proj]
  have hΦ_term : ∀ i : Fin n,
      HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ deriv f (w i / x_eq i) • proj i)
        (((deriv (deriv f) (x i / x_eq i) * (x_eq i)⁻¹) • proj i).smulRight (proj i)) x := by
    intro i
    have hcoord : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ w i) (proj i) x :=
      (proj i).hasFDerivAt
    have hdiv : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ w i / x_eq i)
        ((x_eq i)⁻¹ • proj i) x := by
      simpa [div_eq_inv_mul] using hcoord.const_mul (x_eq i)⁻¹
    have hderiv_eq : deriv f = fun t : ℝ ↦ fderiv ℝ f t 1 := rfl
    have hdf_c1 : ContDiffAt ℝ 1 (deriv f) (x i / x_eq i) := by
      rw [hderiv_eq]
      exact ((hf.contDiffAt (Ioi_mem_nhds (div_pos (hx i) (hx_eq i)))).fderiv_right
        (m := (1 : WithTop ℕ∞)) le_rfl).clm_apply contDiffAt_const
    have hdf_diff : DifferentiableAt ℝ (deriv f) (x i / x_eq i) :=
      hdf_c1.differentiableAt (by simp)
    have hcomp := hdf_diff.hasDerivAt.comp_hasFDerivAt x hdiv
    simpa [smul_smul, mul_assoc] using hcomp.smul_const (proj i)
  have hΦ_has : HasFDerivAt Φ
      (∑ i : Fin n,
        ((deriv (deriv f) (x i / x_eq i) * (x_eq i)⁻¹) • proj i).smulRight (proj i)) x := by
    have hs := HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ hΦ_term i
    rwa [Finset.sum_fn] at hs
  rw [shahshahaniInner_def, hev.fderiv_eq, hΦ_has.fderiv]
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp [proj]
  ring

/-- On any bounded positive open box `coordOpenBox a b` where
$f''(x_i / x_i^{\mathrm{eq}}) \ge c > 0$, the Csiszár–Morimoto $f$-divergence is a strongly
convex $C^2$ Lyapunov function (`StronglyConvexLyapunov`). -/
theorem csiszarMorimotoDivergence_stronglyConvexOnBox {n : ℕ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Ioi 0))
    {x_eq : EuclideanSpace ℝ (Fin n)} (hx_eq : ∀ i, 0 < x_eq i)
    {a b : Fin n → ℝ} (ha : ∀ i, 0 < a i) (hab : ∀ i, a i < b i)
    {c_min : ℝ} (hc_min : 0 < c_min)
    (hf2 : ∀ i z, z ∈ Set.Icc (a i / x_eq i) (b i / x_eq i) → c_min ≤ deriv (deriv f) z) :
    StronglyConvexLyapunov (coordOpenBox a b) (csiszarMorimotoDivergence f x_eq) where
  isOpen := isOpen_coordOpenBox a b
  convex := convex_coordOpenBox a b
  contDiffOn := by
    let proj : Fin n → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := fun i ↦ EuclideanSpace.proj i
    refine ContDiffOn.sum fun i _ ↦ ?_
    have hdiv_cont : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) ↦ x i / x_eq i) := by
      have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦ x i / x_eq i) =
          fun y : EuclideanSpace ℝ (Fin n) ↦ (x_eq i)⁻¹ • proj i y := by
        ext y; simp [div_eq_inv_mul, proj]
      rw [heq]
      exact (proj i).contDiff.const_smul (x_eq i)⁻¹
    refine contDiffOn_const.mul (hf.comp hdiv_cont.contDiffOn fun x hx ↦ ?_)
    exact div_pos (lt_trans (ha i) (hx i).1) (hx_eq i)
  exists_coercivity := by
    by_cases hn : n = 0
    · subst hn
      refine ⟨1, zero_lt_one, fun x _ y ↦ ?_⟩
      have hy : y = 0 := Subsingleton.elim y 0
      subst hy; simp
    · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
      let x_max : ℝ := Finset.univ.sup' Finset.univ_nonempty x_eq
      have hx_max_pos : 0 < x_max := by
        obtain ⟨i₀⟩ := ‹Nonempty (Fin n)›
        exact lt_of_lt_of_le (hx_eq i₀) (Finset.le_sup' x_eq (Finset.mem_univ i₀))
      refine ⟨c_min / x_max, div_pos hc_min hx_max_pos, fun x hx y ↦ ?_⟩
      have hx_pos : ∀ i, 0 < x i := fun i ↦ lt_trans (ha i) (hx i).1
      rw [← shahshahaniInner_def, shahshahaniInner_csiszarMorimotoDivergence hf hx_eq hx_pos y y]
      have hnorm_sq : ‖y‖ ^ 2 = ∑ i : Fin n, (y i) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs]
      rw [hnorm_sq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hratio_mem : x i / x_eq i ∈ Set.Icc (a i / x_eq i) (b i / x_eq i) :=
        ⟨div_le_div_of_nonneg_right (hx i).1.le (hx_eq i).le,
         div_le_div_of_nonneg_right (hx i).2.le (hx_eq i).le⟩
      have hf2_ge : c_min ≤ deriv (deriv f) (x i / x_eq i) := hf2 i _ hratio_mem
      have hxi_le : x_eq i ≤ x_max := Finset.le_sup' x_eq (Finset.mem_univ i)
      have hdiv_ge : c_min / x_max ≤ deriv (deriv f) (x i / x_eq i) / x_eq i :=
        div_le_div₀ (le_trans hc_min.le hf2_ge) hf2_ge (hx_eq i) hxi_le
      calc (c_min / x_max) * y i ^ 2
          ≤ (deriv (deriv f) (x i / x_eq i) / x_eq i) * y i ^ 2 :=
            mul_le_mul_of_nonneg_right hdiv_ge (sq_nonneg _)
        _ = deriv (deriv f) (x i / x_eq i) * (y i * y i / x_eq i) := by ring

/-- Shahshahani gradient vector $e_x$ of the Csiszár–Morimoto $f$-divergence (`Section 3.6`):
$e_{x, i} = x_i^{\mathrm{eq}} \frac{f'(x_i / x_i^{\mathrm{eq}})}{f''(x_i / x_i^{\mathrm{eq}})}$. -/
noncomputable def morimotoGrad {n : ℕ} (f : ℝ → ℝ)
    (x_eq x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦
    x_eq i * (deriv f (x i / x_eq i) / deriv (deriv f) (x i / x_eq i)))

theorem shahshahaniGrad_csiszarMorimotoDivergence {n : ℕ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Ioi 0))
    {x_eq x : EuclideanSpace ℝ (Fin n)} (hx_eq : ∀ i, 0 < x_eq i) (hx : ∀ i, 0 < x i)
    (hf2_ne : ∀ i, deriv (deriv f) (x i / x_eq i) ≠ 0)
    (Q : EuclideanSpace ℝ (Fin n)) :
    shahshahaniInner (csiszarMorimotoDivergence f x_eq) x (morimotoGrad f x_eq x) Q =
      fderiv ℝ (csiszarMorimotoDivergence f x_eq) x Q := by
  rw [shahshahaniInner_csiszarMorimotoDivergence hf hx_eq hx,
    fderiv_csiszarMorimotoDivergence hf hx_eq hx]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp [morimotoGrad]
  field_simp [hf2_ne i, (hx_eq i).ne']

/-- **Example 1 (Section 3.6)**: Kullback–Leibler divergence ($f(z) = z \ln z$),
$H_{\mathrm{KL}}(x; x^{\mathrm{eq}}) = \sum_i x_i \ln(x_i / x_i^{\mathrm{eq}})$. -/
noncomputable def klDivergenceCoord {n : ℕ}
    (x_eq x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, x i * Real.log (x i / x_eq i)

theorem klDivergenceCoord_eq_csiszarMorimoto {n : ℕ}
    {x_eq : EuclideanSpace ℝ (Fin n)} (hx_eq : ∀ i, 0 < x_eq i)
    (x : EuclideanSpace ℝ (Fin n)) :
    klDivergenceCoord x_eq x = csiszarMorimotoDivergence (fun z ↦ z * Real.log z) x_eq x := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp [csiszarMorimotoDivergence]
  rw [← mul_assoc, mul_div_cancel₀ _ (hx_eq i).ne']

theorem contDiffOn_mul_log_Ioi : ContDiffOn ℝ 2 (fun z : ℝ ↦ z * Real.log z) (Set.Ioi 0) :=
  contDiffOn_id.mul
    ((Real.contDiffOn_log : ContDiffOn ℝ 2 Real.log {0}ᶜ).mono fun _ hz ↦ ne_of_gt hz)

theorem deriv_mul_log_pos {z : ℝ} (hz : 0 < z) :
    deriv (fun t : ℝ ↦ t * Real.log t) z = 1 + Real.log z := by
  have hd : HasDerivAt (fun t : ℝ ↦ t * Real.log t) (1 * Real.log z + z * z⁻¹) z :=
    (hasDerivAt_id z).mul (Real.hasDerivAt_log hz.ne')
  rw [hd.deriv, one_mul, mul_inv_cancel₀ hz.ne', add_comm]

theorem deriv2_mul_log_pos {z : ℝ} (hz : 0 < z) :
    deriv (deriv (fun t : ℝ ↦ t * Real.log t)) z = z⁻¹ := by
  have hev : deriv (fun t : ℝ ↦ t * Real.log t) =ᶠ[𝓝 z] fun t : ℝ ↦ 1 + Real.log t := by
    filter_upwards [Ioi_mem_nhds hz] with t ht
    exact deriv_mul_log_pos ht
  rw [hev.deriv_eq]
  have hd : HasDerivAt (fun t : ℝ ↦ 1 + Real.log t) z⁻¹ z :=
    (Real.hasDerivAt_log hz.ne').const_add 1
  exact hd.deriv

theorem fderiv_klDivergenceCoord {n : ℕ}
    {x_eq x : EuclideanSpace ℝ (Fin n)} (hx_eq : ∀ i, 0 < x_eq i) (hx : ∀ i, 0 < x i)
    (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (klDivergenceCoord x_eq) x v =
      ∑ i : Fin n, (1 + Real.log (x i / x_eq i)) * v i := by
  have heq : klDivergenceCoord x_eq =
      csiszarMorimotoDivergence (fun z ↦ z * Real.log z) x_eq := by
    ext w; exact klDivergenceCoord_eq_csiszarMorimoto hx_eq w
  rw [heq, fderiv_csiszarMorimotoDivergence contDiffOn_mul_log_Ioi hx_eq hx]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [deriv_mul_log_pos (div_pos (hx i) (hx_eq i))]

theorem shahshahaniInner_klDivergenceCoord {n : ℕ}
    {x_eq x : EuclideanSpace ℝ (Fin n)} (hx_eq : ∀ i, 0 < x_eq i) (hx : ∀ i, 0 < x i)
    (z y : EuclideanSpace ℝ (Fin n)) :
    shahshahaniInner (klDivergenceCoord x_eq) x z y =
      ∑ i : Fin n, z i * y i / x i := by
  have heq : klDivergenceCoord x_eq =
      csiszarMorimotoDivergence (fun t ↦ t * Real.log t) x_eq := by
    ext w; exact klDivergenceCoord_eq_csiszarMorimoto hx_eq w
  rw [heq, shahshahaniInner_csiszarMorimotoDivergence contDiffOn_mul_log_Ioi hx_eq hx]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [deriv2_mul_log_pos (div_pos (hx i) (hx_eq i))]
  field_simp [(hx i).ne', (hx_eq i).ne']

theorem morimotoGrad_klDivergenceCoord_apply {n : ℕ}
    {x_eq x : EuclideanSpace ℝ (Fin n)} (hx_eq : ∀ i, 0 < x_eq i) (hx : ∀ i, 0 < x i)
    (i : Fin n) :
    morimotoGrad (fun t ↦ t * Real.log t) x_eq x i =
      x i * (1 + Real.log (x i / x_eq i)) := by
  dsimp [morimotoGrad]
  rw [deriv_mul_log_pos (div_pos (hx i) (hx_eq i)),
    deriv2_mul_log_pos (div_pos (hx i) (hx_eq i))]
  field_simp [(hx_eq i).ne']

/-- Bridge between `klDivergenceCoord` and Mathlib's `InformationTheory.klDiv` on finite discrete
measures $\mu = \sum_i x_i \delta_i$ and $\nu = \sum_i x_i^{\mathrm{eq}} \delta_i$.
In general, $(\mathrm{klDiv}(\mu, \nu)).\mathrm{toReal} = H_{\mathrm{KL}}(x; x^{\mathrm{eq}}) +
\sum_i (x_i^{\mathrm{eq}} - x_i)$, so the two agree identically whenever $\sum_i x_i =
\sum_i x_i^{\mathrm{eq}}$ (in particular on the probability simplex). -/
theorem toReal_klDiv_eq_klDivergenceCoord_add {n : ℕ}
    {x_eq x : EuclideanSpace ℝ (Fin n)} (hx_eq : ∀ i, 0 < x_eq i) (hx : ∀ i, 0 < x i) :
    (InformationTheory.klDiv
      (MeasureTheory.Measure.sum fun i : Fin n ↦
        ENNReal.ofReal (x i) • MeasureTheory.Measure.dirac i)
      (MeasureTheory.Measure.sum fun i : Fin n ↦
        ENNReal.ofReal (x_eq i) • MeasureTheory.Measure.dirac i)).toReal =
      klDivergenceCoord x_eq x + ∑ i : Fin n, (x_eq i - x i) := by
  let μ : MeasureTheory.Measure (Fin n) :=
    MeasureTheory.Measure.sum fun i : Fin n ↦
      ENNReal.ofReal (x i) • MeasureTheory.Measure.dirac i
  let ν : MeasureTheory.Measure (Fin n) :=
    MeasureTheory.Measure.sum fun i : Fin n ↦
      ENNReal.ofReal (x_eq i) • MeasureTheory.Measure.dirac i
  have hμ_sing : ∀ i : Fin n, μ {i} = ENNReal.ofReal (x i) := by
    intro i
    dsimp [μ]
    rw [MeasureTheory.Measure.sum_apply _ (MeasurableSet.singleton i), tsum_fintype,
      Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  have hν_sing : ∀ i : Fin n, ν {i} = ENNReal.ofReal (x_eq i) := by
    intro i
    dsimp [ν]
    rw [MeasureTheory.Measure.sum_apply _ (MeasurableSet.singleton i), tsum_fintype,
      Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  have hfin_μ : MeasureTheory.IsFiniteMeasure μ := by
    refine ⟨?_⟩
    dsimp [μ]
    rw [MeasureTheory.Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    exact ENNReal.sum_lt_top.mpr fun i _ ↦ by simp
  have hfin_ν : MeasureTheory.IsFiniteMeasure ν := by
    refine ⟨?_⟩
    dsimp [ν]
    rw [MeasureTheory.Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    exact ENNReal.sum_lt_top.mpr fun i _ ↦ by simp
  have h_ac : MeasureTheory.Measure.AbsolutelyContinuous μ ν := by
    intro s hs0
    have hs_meas : MeasurableSet s := MeasurableSet.of_discrete
    dsimp [μ, ν] at hs0 ⊢
    rw [MeasureTheory.Measure.sum_apply _ hs_meas, tsum_fintype, Finset.sum_eq_zero_iff] at hs0 ⊢
    intro i _
    have hνi := hs0 i (Finset.mem_univ i)
    simp only [smul_apply, smul_eq_mul, mul_eq_zero,
      ENNReal.ofReal_eq_zero] at hνi ⊢
    exact hνi.imp_left fun hle ↦ by linarith [hx_eq i]
  rw [InformationTheory.toReal_klDiv_eq_integral_klFun h_ac,
    MeasureTheory.integral_fintype MeasureTheory.Integrable.of_finite]
  simp only [MeasureTheory.Measure.real, hν_sing, ENNReal.toReal_ofReal (hx_eq _).le, smul_eq_mul]
  dsimp only [klDivergenceCoord]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h_rn : (μ.rnDeriv ν i).toReal = x i / x_eq i := by
    have hset : ∫⁻ a in ({i} : Set (Fin n)), μ.rnDeriv ν a ∂ν = μ {i} :=
      MeasureTheory.Measure.setLIntegral_rnDeriv h_ac {i}
    have hind : ({i} : Set (Fin n)).indicator (μ.rnDeriv ν) =
        ({i} : Set (Fin n)).indicator (fun _ ↦ μ.rnDeriv ν i) := by
      ext a
      by_cases ha : a = i <;> simp [ha]
    rw [← MeasureTheory.lintegral_indicator (MeasurableSet.singleton i), hind,
      MeasureTheory.lintegral_indicator_const (MeasurableSet.singleton i),
      hν_sing i, hμ_sing i] at hset
    have hreal := congrArg ENNReal.toReal hset
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hx_eq i).le,
      ENNReal.toReal_ofReal (hx i).le] at hreal
    exact eq_div_of_mul_eq (hx_eq i).ne' hreal
  rw [h_rn, InformationTheory.klFun_apply]
  dsimp [klDivergenceCoord]
  have hcancel : x_eq i * (x i / x_eq i) = x i := mul_div_cancel₀ _ (hx_eq i).ne'
  calc
    x_eq i * (x i / x_eq i * Real.log (x i / x_eq i) + 1 - x i / x_eq i)
        = (x_eq i * (x i / x_eq i)) * Real.log (x i / x_eq i) +
            (x_eq i - x_eq i * (x i / x_eq i)) := by ring
    _ = x i * Real.log (x i / x_eq i) + (x_eq i - x i) := by rw [hcancel]

theorem klDivergenceCoord_eq_toReal_klDiv {n : ℕ}
    {x_eq x : EuclideanSpace ℝ (Fin n)} (hx_eq : ∀ i, 0 < x_eq i) (hx : ∀ i, 0 < x i)
    (hsum : ∑ i : Fin n, x i = ∑ i : Fin n, x_eq i) :
    klDivergenceCoord x_eq x =
      (InformationTheory.klDiv
        (MeasureTheory.Measure.sum fun i : Fin n ↦
          ENNReal.ofReal (x i) • MeasureTheory.Measure.dirac i)
        (MeasureTheory.Measure.sum fun i : Fin n ↦
          ENNReal.ofReal (x_eq i) • MeasureTheory.Measure.dirac i)).toReal := by
  rw [toReal_klDiv_eq_klDivergenceCoord_add hx_eq hx]
  have hzero : ∑ i : Fin n, (x_eq i - x i) = 0 := by
    rw [Finset.sum_sub_distrib, hsum, sub_self]
  linarith

/-- **Example 2 (Section 3.6)**: Centered Kullback–Leibler divergence ($f(z) = z(\ln z - 1)$),
$H_{\mathrm{cKL}}(x; x^{\mathrm{eq}}) = \sum_i x_i (\ln(x_i / x_i^{\mathrm{eq}}) - 1)$. -/
noncomputable def centeredKLDivergence {n : ℕ}
    (x_eq x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, x i * (Real.log (x i / x_eq i) - 1)

theorem centeredKLDivergence_eq_csiszarMorimoto {n : ℕ}
    {x_eq : EuclideanSpace ℝ (Fin n)} (hx_eq : ∀ i, 0 < x_eq i)
    (x : EuclideanSpace ℝ (Fin n)) :
    centeredKLDivergence x_eq x =
      csiszarMorimotoDivergence (fun z ↦ z * (Real.log z - 1)) x_eq x := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp [csiszarMorimotoDivergence]
  rw [← mul_assoc, mul_div_cancel₀ _ (hx_eq i).ne']

theorem contDiffOn_mul_log_sub_one_Ioi :
    ContDiffOn ℝ 2 (fun z : ℝ ↦ z * (Real.log z - 1)) (Set.Ioi 0) :=
  contDiffOn_id.mul
    (((Real.contDiffOn_log : ContDiffOn ℝ 2 Real.log {0}ᶜ).mono fun _ hz ↦ ne_of_gt hz).sub
      contDiffOn_const)

theorem deriv_mul_log_sub_one_pos {z : ℝ} (hz : 0 < z) :
    deriv (fun t : ℝ ↦ t * (Real.log t - 1)) z = Real.log z := by
  have hd : HasDerivAt (fun t : ℝ ↦ t * (Real.log t - 1))
      (1 * (Real.log z - 1) + z * z⁻¹) z :=
    (hasDerivAt_id z).mul ((Real.hasDerivAt_log hz.ne').sub_const 1)
  rw [hd.deriv, one_mul, mul_inv_cancel₀ hz.ne', sub_add_cancel]

theorem deriv2_mul_log_sub_one_pos {z : ℝ} (hz : 0 < z) :
    deriv (deriv (fun t : ℝ ↦ t * (Real.log t - 1))) z = z⁻¹ := by
  have hev : deriv (fun t : ℝ ↦ t * (Real.log t - 1)) =ᶠ[𝓝 z] Real.log := by
    filter_upwards [Ioi_mem_nhds hz] with t ht
    exact deriv_mul_log_sub_one_pos ht
  rw [hev.deriv_eq, (Real.hasDerivAt_log hz.ne').deriv]

theorem fderiv_centeredKLDivergence {n : ℕ}
    {x_eq x : EuclideanSpace ℝ (Fin n)} (hx_eq : ∀ i, 0 < x_eq i) (hx : ∀ i, 0 < x i)
    (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (centeredKLDivergence x_eq) x v =
      ∑ i : Fin n, Real.log (x i / x_eq i) * v i := by
  have heq : centeredKLDivergence x_eq =
      csiszarMorimotoDivergence (fun z ↦ z * (Real.log z - 1)) x_eq := by
    ext w; exact centeredKLDivergence_eq_csiszarMorimoto hx_eq w
  rw [heq, fderiv_csiszarMorimotoDivergence contDiffOn_mul_log_sub_one_Ioi hx_eq hx]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [deriv_mul_log_sub_one_pos (div_pos (hx i) (hx_eq i))]

theorem shahshahaniInner_centeredKLDivergence {n : ℕ}
    {x_eq x : EuclideanSpace ℝ (Fin n)} (hx_eq : ∀ i, 0 < x_eq i) (hx : ∀ i, 0 < x i)
    (z y : EuclideanSpace ℝ (Fin n)) :
    shahshahaniInner (centeredKLDivergence x_eq) x z y =
      ∑ i : Fin n, z i * y i / x i := by
  have heq : centeredKLDivergence x_eq =
      csiszarMorimotoDivergence (fun t ↦ t * (Real.log t - 1)) x_eq := by
    ext w; exact centeredKLDivergence_eq_csiszarMorimoto hx_eq w
  rw [heq, shahshahaniInner_csiszarMorimotoDivergence contDiffOn_mul_log_sub_one_Ioi hx_eq hx]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [deriv2_mul_log_sub_one_pos (div_pos (hx i) (hx_eq i))]
  field_simp [(hx i).ne', (hx_eq i).ne']

theorem morimotoGrad_centeredKLDivergence_apply {n : ℕ}
    {x_eq x : EuclideanSpace ℝ (Fin n)} (hx_eq : ∀ i, 0 < x_eq i) (hx : ∀ i, 0 < x i)
    (i : Fin n) :
    morimotoGrad (fun t ↦ t * (Real.log t - 1)) x_eq x i =
      x i * Real.log (x i / x_eq i) := by
  dsimp [morimotoGrad]
  rw [deriv_mul_log_sub_one_pos (div_pos (hx i) (hx_eq i)),
    deriv2_mul_log_sub_one_pos (div_pos (hx i) (hx_eq i))]
  field_simp [(hx_eq i).ne']

/-- **Example 3 (Section 3.6)**: Relative Burg entropy ($f(z) = -\ln z$),
$H_{\mathrm{Burg}}(x; x^{\mathrm{eq}}) = -\sum_i x_i^{\mathrm{eq}} \ln(x_i / x_i^{\mathrm{eq}})$. -/
noncomputable def burgDivergence {n : ℕ}
    (x_eq x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -∑ i : Fin n, x_eq i * Real.log (x i / x_eq i)

theorem burgDivergence_eq_csiszarMorimoto {n : ℕ}
    (x_eq x : EuclideanSpace ℝ (Fin n)) :
    burgDivergence x_eq x = csiszarMorimotoDivergence (fun z ↦ -Real.log z) x_eq x := by
  simp [burgDivergence, csiszarMorimotoDivergence, Finset.sum_neg_distrib]

theorem contDiffOn_neg_log_Ioi : ContDiffOn ℝ 2 (fun z : ℝ ↦ -Real.log z) (Set.Ioi 0) :=
  ((Real.contDiffOn_log : ContDiffOn ℝ 2 Real.log {0}ᶜ).mono fun _ hz ↦ ne_of_gt hz).neg

theorem deriv_neg_log_pos {z : ℝ} (hz : 0 < z) :
    deriv (fun t : ℝ ↦ -Real.log t) z = -z⁻¹ :=
  (Real.hasDerivAt_log hz.ne').neg.deriv

theorem deriv2_neg_log_pos {z : ℝ} (hz : 0 < z) :
    deriv (deriv (fun t : ℝ ↦ -Real.log t)) z = (z ^ 2)⁻¹ := by
  have hev : deriv (fun t : ℝ ↦ -Real.log t) =ᶠ[𝓝 z] fun t : ℝ ↦ -t⁻¹ := by
    filter_upwards [Ioi_mem_nhds hz] with t ht
    exact deriv_neg_log_pos ht
  rw [hev.deriv_eq]
  have hd : HasDerivAt (fun t : ℝ ↦ -t⁻¹) (-(-(z ^ 2)⁻¹)) z :=
    (hasDerivAt_inv hz.ne').neg
  simp [hd.deriv]

theorem fderiv_burgDivergence {n : ℕ}
    {x_eq x : EuclideanSpace ℝ (Fin n)} (hx_eq : ∀ i, 0 < x_eq i) (hx : ∀ i, 0 < x i)
    (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (burgDivergence x_eq) x v =
      ∑ i : Fin n, (-x_eq i / x i) * v i := by
  have heq : burgDivergence x_eq = csiszarMorimotoDivergence (fun z ↦ -Real.log z) x_eq := by
    ext w; exact burgDivergence_eq_csiszarMorimoto x_eq w
  rw [heq, fderiv_csiszarMorimotoDivergence contDiffOn_neg_log_Ioi hx_eq hx]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [deriv_neg_log_pos (div_pos (hx i) (hx_eq i))]
  field_simp [(hx i).ne', (hx_eq i).ne']

theorem shahshahaniInner_burgDivergence {n : ℕ}
    {x_eq x : EuclideanSpace ℝ (Fin n)} (hx_eq : ∀ i, 0 < x_eq i) (hx : ∀ i, 0 < x i)
    (z y : EuclideanSpace ℝ (Fin n)) :
    shahshahaniInner (burgDivergence x_eq) x z y =
      ∑ i : Fin n, z i * y i * x_eq i / (x i) ^ 2 := by
  have heq : burgDivergence x_eq = csiszarMorimotoDivergence (fun t ↦ -Real.log t) x_eq := by
    ext w; exact burgDivergence_eq_csiszarMorimoto x_eq w
  rw [heq, shahshahaniInner_csiszarMorimotoDivergence contDiffOn_neg_log_Ioi hx_eq hx]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [deriv2_neg_log_pos (div_pos (hx i) (hx_eq i))]
  field_simp [(hx i).ne', (hx_eq i).ne']

theorem morimotoGrad_burgDivergence_apply {n : ℕ}
    {x_eq x : EuclideanSpace ℝ (Fin n)} (hx_eq : ∀ i, 0 < x_eq i) (hx : ∀ i, 0 < x i)
    (i : Fin n) :
    morimotoGrad (fun t ↦ -Real.log t) x_eq x i = -x i := by
  dsimp [morimotoGrad]
  rw [deriv_neg_log_pos (div_pos (hx i) (hx_eq i)),
    deriv2_neg_log_pos (div_pos (hx i) (hx_eq i))]
  field_simp [(hx i).ne', (hx_eq i).ne']

end CsiszarMorimotoDivergences

section MonotoneTrees

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A finite tree smoothly immersed in $U \subseteq E$ (`Section 4`, `\label{monoton}`):
a finite nonempty acyclic connected simple graph `G` with vertex embeddings `pos : V → U` and
regular $C^2$ edge arcs $\gamma_{u,v} : [0, 1] \to U$ respecting orientation reversal. -/
structure SmoothImmersedTree (U : Set E) where
  /-- Vertex type of the tree. -/
  V : Type*
  /-- Finiteness of the vertex set. -/
  [fintypeV : Fintype V]
  /-- Decidable equality on vertices. -/
  [decidableEqV : DecidableEq V]
  /-- Nonemptiness of the vertex set. -/
  [nonemptyV : Nonempty V]
  /-- Underlying simple graph. -/
  G : SimpleGraph V
  /-- Tree property (connected and acyclic). -/
  isTree : G.IsTree
  /-- Immersion of vertices into $U$. -/
  pos : V → E
  /-- Every vertex lies in $U$. -/
  pos_mem : ∀ v : V, pos v ∈ U
  /-- Smooth arc parameterizing each oriented edge $(u, v)$. -/
  arc : ∀ {u v : V}, G.Adj u v → ℝ → E
  /-- Each edge arc maps $[0, 1]$ into $U$. -/
  arc_mapsTo : ∀ {u v : V} (h : G.Adj u v), Set.MapsTo (arc h) (Set.Icc 0 1) U
  /-- Each edge arc is $C^2$. -/
  arc_contDiff : ∀ {u v : V} (h : G.Adj u v), ContDiff ℝ 2 (arc h)
  /-- Starting endpoint of an edge arc. -/
  arc_zero : ∀ {u v : V} (h : G.Adj u v), arc h 0 = pos u
  /-- Ending endpoint of an edge arc. -/
  arc_one : ∀ {u v : V} (h : G.Adj u v), arc h 1 = pos v
  /-- Regularity of each edge arc on $[0, 1]$. -/
  arc_regular : ∀ {u v : V} (h : G.Adj u v) (t : ℝ), t ∈ Set.Icc 0 1 → deriv (arc h) t ≠ 0
  /-- Orientation-reversal compatibility of edge arcs. -/
  arc_symm : ∀ {u v : V} (h : G.Adj u v) (t : ℝ), arc h.symm t = arc h (1 - t)

attribute [local instance] SmoothImmersedTree.fintypeV SmoothImmersedTree.decidableEqV
  SmoothImmersedTree.nonemptyV

/-- A smoothly immersed tree $T \subset U$ is monotone with respect to $H$ (`Section 4`,
`\label{monoton}`) if the derivative of $H$ along every edge arc never vanishes on $[0, 1]$
and $H$ is strictly monotone along every simple path in $T$. -/
def IsMonotoneTree {U : Set E} (T : SmoothImmersedTree U) (H : E → ℝ) : Prop :=
  (∀ {u v : T.V} (h : T.G.Adj u v) (t : ℝ), t ∈ Set.Icc 0 1 → deriv (H ∘ T.arc h) t ≠ 0) ∧
  (∀ {u v : T.V} (p : T.G.Walk u v), p.IsPath →
    StrictMono (fun i : Fin (p.length + 1) ↦ H (T.pos (p.getVert i))) ∨
    StrictAnti (fun i : Fin (p.length + 1) ↦ H (T.pos (p.getVert i))))

/-- Along every edge arc of a monotone tree,
$D_{\gamma_{u,v}(t)} H(\dot{\gamma}_{u,v}(t)) \ne 0$. -/
theorem IsMonotoneTree.edge_fderiv_ne_zero {U : Set E} {H : E → ℝ}
    (hH : StronglyConvexLyapunov U H) {T : SmoothImmersedTree U}
    (hT : IsMonotoneTree T H) {u v : T.V} (h : T.G.Adj u v) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    fderiv ℝ H (T.arc h t) (deriv (T.arc h) t) ≠ 0 := by
  have hH_diff : DifferentiableAt ℝ H (T.arc h t) :=
    (hH.contDiffOn.contDiffAt (hH.isOpen.mem_nhds (T.arc_mapsTo h ht))).differentiableAt (by simp)
  have hγ_diff : DifferentiableAt ℝ (T.arc h) t :=
    ((T.arc_contDiff h).differentiable (by decide)).differentiableAt
  have hcomp : HasDerivAt (H ∘ T.arc h) (fderiv ℝ H (T.arc h t) (deriv (T.arc h) t)) t :=
    hH_diff.hasFDerivAt.comp_hasDerivAt t hγ_diff.hasDerivAt
  rw [← hcomp.deriv]
  exact hT.1 h t ht

/-- **Uniqueness of minimum node (`Section 4`, `\label{monoton}`)**: On a monotone tree, there
exists a unique vertex $v^* \in V$ minimizing $H(\mathrm{pos}(v))$. -/
theorem monotoneTree_existsUnique_min_vertex {U : Set E} {T : SmoothImmersedTree U}
    {H : E → ℝ} (hT : IsMonotoneTree T H) :
    ∃! v_star : T.V, ∀ v : T.V, H (T.pos v_star) ≤ H (T.pos v) := by
  obtain ⟨v₁, _, hv₁_min⟩ :=
    Finset.univ.exists_min_image (fun v : T.V ↦ H (T.pos v)) Finset.univ_nonempty
  refine ⟨v₁, fun v ↦ hv₁_min v (Finset.mem_univ v), fun v₂ hv₂_min ↦ ?_⟩
  by_contra hne
  obtain ⟨p, hp⟩ := T.isTree.1.exists_isPath v₁ v₂
  have hlen : 1 ≤ p.length := by
    by_contra h0
    push Not at h0
    have h_eq : v₁ = v₂ := by
      cases p with
      | nil => rfl
      | cons _ _ => simp at h0
    exact hne h_eq.symm
  have h0_lt : (⟨0, Nat.succ_pos _⟩ : Fin (p.length + 1)) <
      ⟨p.length, Nat.lt_succ_self _⟩ := by
    simp only [Fin.lt_def]
    omega
  have hv1_get : p.getVert 0 = v₁ := SimpleGraph.Walk.getVert_zero p
  have hv2_get : p.getVert p.length = v₂ := SimpleGraph.Walk.getVert_length p
  rcases hT.2 p hp with hmono | hanti
  · have hlt := hmono h0_lt
    simp only [hv1_get, hv2_get] at hlt
    linarith [hv₂_min v₁]
  · have hlt := hanti h0_lt
    simp only [hv1_get, hv2_get] at hlt
    linarith [hv₁_min v₂ (Finset.mem_univ v₂)]

/-- Canonical 1-dimensional dissipativity-preserving projector along an edge arc
$\gamma_{u,v}(t)$ of a monotone tree (`Section 4`, Eq. `\eqref{1Dprojector}` /
Theorem `\ref{Theor1Dpro}`):
$\mathcal{P}_{e, t}(Q) =
  \frac{D_{\gamma_{u,v}(t)} H(Q)}{D_{\gamma_{u,v}(t)} H(\dot{\gamma}_{u,v}(t))}
  \dot{\gamma}_{u,v}(t)$. -/
noncomputable def monotoneTreeArcProjector {U : Set E} (T : SmoothImmersedTree U) (H : E → ℝ)
    {u v : T.V} (h : T.G.Adj u v) (t : ℝ) : E →ₗ[ℝ] E :=
  let e_t : E := deriv (T.arc h) t
  let denom : ℝ := fderiv ℝ H (T.arc h t) e_t
  { toFun := fun Q ↦ (fderiv ℝ H (T.arc h t) Q / denom) • e_t
    map_add' := fun Q₁ Q₂ ↦ by simp [add_div, add_smul]
    map_smul' := fun r Q ↦ by simp [mul_div_assoc, smul_smul] }

/-- The arc projector `monotoneTreeArcProjector` is a linear projector onto the edge tangent line
$\mathbb{R} \dot{\gamma}_{u,v}(t)$, preserves the exact value of $D_x H(Q)$, and preserves
dissipativity for every dissipative vector field on $U$ (`Section 4`). -/
theorem monotoneTreeArcProjector_preserves_dissipativity {U : Set E} {H : E → ℝ}
    (hH : StronglyConvexLyapunov U H) {T : SmoothImmersedTree U}
    (hT : IsMonotoneTree T H) {u v : T.V} (h : T.G.Adj u v) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    IsLinearProjectorOnto (Submodule.span ℝ {deriv (T.arc h) t})
      (monotoneTreeArcProjector T H h t) ∧
    (∀ Q : E, fderiv ℝ H (T.arc h t) (monotoneTreeArcProjector T H h t Q) =
      fderiv ℝ H (T.arc h t) Q) ∧
    PreservesDissipativityAt U H (monotoneTreeArcProjector T H h t) (T.arc h t) := by
  have hne : fderiv ℝ H (T.arc h t) (deriv (T.arc h) t) ≠ 0 :=
    hT.edge_fderiv_ne_zero hH h ht
  have hval : ∀ Q : E,
      fderiv ℝ H (T.arc h t) (monotoneTreeArcProjector T H h t Q) = fderiv ℝ H (T.arc h t) Q := by
    intro Q
    dsimp [monotoneTreeArcProjector]
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne]
  refine ⟨?_, hval, ?_⟩
  · rw [isLinearProjectorOnto_iff]
    refine ⟨fun Q ↦ Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)), ?_⟩
    intro w hw
    rw [Submodule.mem_span_singleton] at hw
    rcases hw with ⟨c, rfl⟩
    dsimp [monotoneTreeArcProjector]
    rw [map_smul, smul_eq_mul, mul_div_cancel_right₀ _ hne]
  · intro Q _ hQ_diss
    rw [hval (Q (T.arc h t))]
    exact hQ_diss (T.arc h t) (T.arc_mapsTo h ht)

/-- Orientation-reversal invariance of the arc projector (`Section 4`): reversing the edge
orientation $\gamma_{v,u}(s) = \gamma_{u,v}(1 - s)$ leaves the projector unchanged. -/
theorem monotoneTreeArcProjector_symm {U : Set E} (T : SmoothImmersedTree U) (H : E → ℝ)
    {u v : T.V} (h : T.G.Adj u v) (t : ℝ) :
    monotoneTreeArcProjector T H h.symm (1 - t) = monotoneTreeArcProjector T H h t := by
  have h_arc_eq : T.arc h.symm = fun s : ℝ ↦ T.arc h (1 - s) := by
    ext s; exact T.arc_symm h s
  have h_deriv : deriv (T.arc h.symm) (1 - t) = -deriv (T.arc h) t := by
    rw [h_arc_eq]
    have hγ_diff : DifferentiableAt ℝ (T.arc h) (1 - (1 - t)) :=
      ((T.arc_contDiff h).differentiable (by decide)).differentiableAt
    have hsub_d : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1 : ℝ) (1 - t) := by
      have hd := (hasDerivAt_id (1 - t)).const_sub (1 : ℝ)
      simpa using hd
    have hcomp : HasDerivAt (fun s : ℝ ↦ T.arc h (1 - s))
        ((fderiv ℝ (T.arc h) (1 - (1 - t))) (-1 : ℝ)) (1 - t) :=
      hγ_diff.hasFDerivAt.comp_hasDerivAt (1 - t) hsub_d
    rw [hcomp.deriv]
    simp [sub_sub_cancel]
  have h_pt : T.arc h.symm (1 - t) = T.arc h t := by
    rw [T.arc_symm, sub_sub_cancel]
  ext Q
  dsimp [monotoneTreeArcProjector]
  rw [h_deriv, h_pt, map_neg, div_neg, neg_smul, smul_neg, neg_neg]

/-- Descent along the unique path to the global minimum vertex $v^*$ (`Section 4`,
`\label{monoton}`): if $u \ne v^*$ and $e = (u, w)$ is the first edge on the unique simple path
from $u$ to $v^*$, then $H$ decreases strictly along $\gamma_{u,w}$
($D_{\gamma_{u,w}(t)} H(\dot{\gamma}_{u,w}(t)) < 0$) and every strictly dissipative vector
field projects to a positive multiple of $\dot{\gamma}_{u,w}(t)$ pointing toward $v^*$. -/
theorem monotoneTree_descent_toward_min {U : Set E} {H : E → ℝ}
    (hH : StronglyConvexLyapunov U H) {T : SmoothImmersedTree U}
    (hT : IsMonotoneTree T H) {v_star : T.V}
    (hv_star : ∀ v : T.V, H (T.pos v_star) ≤ H (T.pos v))
    {u : T.V} (hu : u ≠ v_star) :
    ∃ (w : T.V) (h : T.G.Adj u w),
      H (T.pos w) < H (T.pos u) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, fderiv ℝ H (T.arc h t) (deriv (T.arc h) t) < 0) ∧
      (∀ (Q : E → E) (t : ℝ), t ∈ Set.Icc 0 1 →
        fderiv ℝ H (T.arc h t) (Q (T.arc h t)) < 0 →
        ∃ α : ℝ, 0 < α ∧
          monotoneTreeArcProjector T H h t (Q (T.arc h t)) = α • deriv (T.arc h) t) := by
  obtain ⟨p, hp⟩ := T.isTree.1.exists_isPath u v_star
  cases p with
  | nil => exact False.elim (hu rfl)
  | @cons _ w _ hadj p' =>
    have hHw_lt : H (T.pos w) < H (T.pos u) := by
      let walk := SimpleGraph.Walk.cons hadj p'
      have h01 : (⟨0, Nat.succ_pos _⟩ : Fin (walk.length + 1)) <
          ⟨1, Nat.succ_lt_succ (Nat.succ_pos _)⟩ := by
        simp only [Fin.lt_def]
        omega
      have h0_last : (⟨0, Nat.succ_pos _⟩ : Fin (walk.length + 1)) <
          ⟨walk.length, Nat.lt_succ_self _⟩ := by
        change (0 : ℕ) < walk.length
        simp [walk]
      have hv0 : walk.getVert 0 = u := rfl
      have hv1 : walk.getVert 1 = w := by simp [walk]
      have hvlast : walk.getVert walk.length = v_star := SimpleGraph.Walk.getVert_length walk
      rcases hT.2 walk hp with hmono | hanti
      · have hlt := hmono h0_last
        dsimp only at hlt
        rw [hv0, hvlast] at hlt
        linarith [hv_star u]
      · have hlt := hanti h01
        dsimp only at hlt
        rw [hv0, hv1] at hlt
        exact hlt
    refine ⟨w, hadj, hHw_lt, ?_, ?_⟩
    · intro t ht
      by_contra hge
      push Not at hge
      have hne := hT.edge_fderiv_ne_zero hH hadj ht
      have hpos_t : 0 < fderiv ℝ H (T.arc hadj t) (deriv (T.arc hadj) t) :=
        lt_of_le_of_ne hge (Ne.symm hne)
      let g : ℝ → ℝ := fun r ↦ fderiv ℝ H (T.arc hadj r) (deriv (T.arc hadj) r)
      have hg_cont : ContinuousOn g (Set.Icc 0 1) := by
        have hH_c1 : ContDiffOn ℝ 1 (fderiv ℝ H) U :=
          hH.contDiffOn.fderiv_of_isOpen hH.isOpen (by decide)
        have hγ_c2 : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) (T.arc hadj) := T.arc_contDiff hadj
        have hdγ_c1 : ContDiff ℝ 1 (deriv (T.arc hadj)) := hγ_c2.deriv'
        have hcomp1 : ContinuousOn (fun r ↦ fderiv ℝ H (T.arc hadj r)) (Set.Icc 0 1) :=
          hH_c1.continuousOn.comp hγ_c2.continuous.continuousOn (T.arc_mapsTo hadj)
        exact hcomp1.clm_apply hdγ_c1.continuous.continuousOn
      have hpos_all : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < g s := by
        intro s hs
        by_contra hle_s
        push Not at hle_s
        have hneg_s : g s < 0 := lt_of_le_of_ne hle_s (hT.edge_fderiv_ne_zero hH hadj hs)
        rcases le_total s t with hst | hts
        · have hsub : Set.Icc s t ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc hs.1 ht.2
          obtain ⟨r, hr_mem, hr_zero⟩ :=
            intermediate_value_Icc hst (hg_cont.mono hsub) ⟨hneg_s.le, hpos_t.le⟩
          exact hT.edge_fderiv_ne_zero hH hadj (hsub hr_mem) hr_zero
        · have hsub : Set.Icc t s ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc ht.1 hs.2
          obtain ⟨r, hr_mem, hr_zero⟩ :=
            intermediate_value_Icc' hts (hg_cont.mono hsub) ⟨hneg_s.le, hpos_t.le⟩
          exact hT.edge_fderiv_ne_zero hH hadj (hsub hr_mem) hr_zero
      have hcomp_c2 : ContDiffOn ℝ 2 (H ∘ T.arc hadj) (Set.Icc 0 1) :=
        hH.contDiffOn.comp (T.arc_contDiff hadj).contDiffOn (T.arc_mapsTo hadj)
      have hmono_edge : StrictMonoOn (H ∘ T.arc hadj) (Set.Icc 0 1) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) hcomp_c2.continuousOn fun r hr ↦ ?_
        have hr_icc : r ∈ Set.Icc (0 : ℝ) 1 := interior_subset hr
        have hH_diff : DifferentiableAt ℝ H (T.arc hadj r) :=
          (hH.contDiffOn.contDiffAt
            (hH.isOpen.mem_nhds (T.arc_mapsTo hadj hr_icc))).differentiableAt (by simp)
        have hγ_diff : DifferentiableAt ℝ (T.arc hadj) r :=
          ((T.arc_contDiff hadj).differentiable (by decide)).differentiableAt
        have hcomp_d : HasDerivAt (H ∘ T.arc hadj) (g r) r :=
          hH_diff.hasFDerivAt.comp_hasDerivAt r hγ_diff.hasDerivAt
        rw [hcomp_d.deriv]
        exact hpos_all r hr_icc
      have h01_lt : (H ∘ T.arc hadj) 0 < (H ∘ T.arc hadj) 1 :=
        hmono_edge (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
          zero_lt_one
      simp only [Function.comp_apply, T.arc_zero, T.arc_one] at h01_lt
      linarith
    · intro Q t ht hQ_neg
      have hdenom_neg : fderiv ℝ H (T.arc hadj t) (deriv (T.arc hadj) t) < 0 := by
        by_contra hge
        push Not at hge
        have hne := hT.edge_fderiv_ne_zero hH hadj ht
        have hpos_t : 0 < fderiv ℝ H (T.arc hadj t) (deriv (T.arc hadj) t) :=
          lt_of_le_of_ne hge (Ne.symm hne)
        let g : ℝ → ℝ := fun r ↦ fderiv ℝ H (T.arc hadj r) (deriv (T.arc hadj) r)
        have hg_cont : ContinuousOn g (Set.Icc 0 1) := by
          have hH_c1 : ContDiffOn ℝ 1 (fderiv ℝ H) U :=
            hH.contDiffOn.fderiv_of_isOpen hH.isOpen (by decide)
          have hγ_c2 : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) (T.arc hadj) := T.arc_contDiff hadj
          have hdγ_c1 : ContDiff ℝ 1 (deriv (T.arc hadj)) := hγ_c2.deriv'
          have hcomp1 : ContinuousOn (fun r ↦ fderiv ℝ H (T.arc hadj r)) (Set.Icc 0 1) :=
            hH_c1.continuousOn.comp hγ_c2.continuous.continuousOn (T.arc_mapsTo hadj)
          exact hcomp1.clm_apply hdγ_c1.continuous.continuousOn
        have hpos_all : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < g s := by
          intro s hs
          by_contra hle_s
          push Not at hle_s
          have hneg_s : g s < 0 := lt_of_le_of_ne hle_s (hT.edge_fderiv_ne_zero hH hadj hs)
          rcases le_total s t with hst | hts
          · have hsub : Set.Icc s t ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc hs.1 ht.2
            obtain ⟨r, hr_mem, hr_zero⟩ :=
              intermediate_value_Icc hst (hg_cont.mono hsub) ⟨hneg_s.le, hpos_t.le⟩
            exact hT.edge_fderiv_ne_zero hH hadj (hsub hr_mem) hr_zero
          · have hsub : Set.Icc t s ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc ht.1 hs.2
            obtain ⟨r, hr_mem, hr_zero⟩ :=
              intermediate_value_Icc' hts (hg_cont.mono hsub) ⟨hneg_s.le, hpos_t.le⟩
            exact hT.edge_fderiv_ne_zero hH hadj (hsub hr_mem) hr_zero
        have hcomp_c2 : ContDiffOn ℝ 2 (H ∘ T.arc hadj) (Set.Icc 0 1) :=
          hH.contDiffOn.comp (T.arc_contDiff hadj).contDiffOn (T.arc_mapsTo hadj)
        have hmono_edge : StrictMonoOn (H ∘ T.arc hadj) (Set.Icc 0 1) := by
          refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) hcomp_c2.continuousOn fun r hr ↦ ?_
          have hr_icc : r ∈ Set.Icc (0 : ℝ) 1 := interior_subset hr
          have hH_diff : DifferentiableAt ℝ H (T.arc hadj r) :=
            (hH.contDiffOn.contDiffAt
              (hH.isOpen.mem_nhds (T.arc_mapsTo hadj hr_icc))).differentiableAt (by simp)
          have hγ_diff : DifferentiableAt ℝ (T.arc hadj) r :=
            ((T.arc_contDiff hadj).differentiable (by decide)).differentiableAt
          have hcomp_d : HasDerivAt (H ∘ T.arc hadj) (g r) r :=
            hH_diff.hasFDerivAt.comp_hasDerivAt r hγ_diff.hasDerivAt
          rw [hcomp_d.deriv]
          exact hpos_all r hr_icc
        have h01_lt : (H ∘ T.arc hadj) 0 < (H ∘ T.arc hadj) 1 :=
          hmono_edge (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
            zero_lt_one
        simp only [Function.comp_apply, T.arc_zero, T.arc_one] at h01_lt
        linarith
      refine ⟨fderiv ℝ H (T.arc hadj t) (Q (T.arc hadj t)) /
          fderiv ℝ H (T.arc hadj t) (deriv (T.arc hadj) t),
        div_pos_of_neg_of_neg hQ_neg hdenom_neg, rfl⟩

end MonotoneTrees

end Papers.arxiv_2410_11889
