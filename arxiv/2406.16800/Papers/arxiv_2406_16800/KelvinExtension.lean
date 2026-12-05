module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Bobrowski, Elżbieta Ratajczyk, "From
   snapping-out Brownian motions to Walsh’s spider processes on star-like graphs",
   arXiv:2406.16800, https://arxiv.org/abs/2406.16800, DOI: https://doi.org/10.4171/dm/1020.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16800.Generators

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lord Kelvin Extension Operator for Non-Sticky Snapping-Out Brownian Motion

Construction and boundedness of the Lord Kelvin extension operator $E : \mathfrak{F}_k \to
\mathfrak{G}_k$ associated with the non-sticky snapping-out generator $A^{\mathrm{s\text{-}o}}_c$:

1. **Non-sticky snapping-out generator $A^{\mathrm{s\text{-}o}}_c$** (`\eqref{coo:1}`):
   specialization `nonStickySnappingOutGenerator` of `snappingOutGenerator` to $a = 0$, $b = 1$,
   with matrix boundary condition $f'(0) = -Q f(0)$ and Feller semigroup
   `nonStickySnappingOutFkSemigroup`.
2. **Kelvin integral operator** (`\eqref{coo:11}`): `kelvinIntegralVec`, its variable-change and
   factorized-exponential identities, exact time derivative, $\infty$-limit
   $\Pi f(\infty) - f(\infty)$ (Lemma 4.2, Step III), and sharp $L^\infty$ bound via the
   scale-invariant constant `kelvinBoundConst` (`\eqref{coo:8}`).
3. **Negative branch and Kelvin extension** (`\eqref{coo:9}`, `\eqref{coo:11}`):
   `kelvinNegBranch` and bounded linear extension `kelvinExtensionOp : FkSpace k →L[ℝ] GkSpace k`
   satisfying $R \circ E = \mathrm{id}$ and $\|E\| \le M(c)$.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2406.16800»`:

* `snappingIntensityMatrix_mulVec_apply`, `nonStickySnappingOutGenerator`,
  `mem_nonStickySnappingOutGenerator_domain_iff`,
  `mem_nonStickySnappingOutGenerator_domain_iff_explicit`,
  `dense_nonStickySnappingOutGenerator_domain`, `nonStickySnappingOutFkSemigroup`,
  `nonStickySnappingOutFkSemigroup_generator_eq`.
* `kelvinIntegralVec`, `kelvinIntegralVec_eq_sub_var`, `kelvinIntegralVec_eq_exp_mul`,
  `hasDerivAt_kelvinIntegralVec_apply`, `continuous_kelvinIntegralVec`,
  `kelvinIntegralVec_const`, `tendsto_kelvinIntegralVec_atTop`,
  `abs_add_two_mul_kelvinIntegralVec_le`.
* `kelvinNegBranch`, `norm_kelvinNegBranch_le`, `kelvinExtensionOp`,
  `kelvinExtensionOp_apply_nonneg`, `kelvinExtensionOp_apply_neg_of_nonneg`,
  `restrictionOp_kelvinExtensionOp`, `restrictionOp_comp_kelvinExtensionOp`,
  `norm_kelvinExtensionOp_le`.

## Source correspondence

`fromsotows.tex` (`arXiv:2406.16800`):
* Section 4.1, eq. `\eqref{coo:1}`: `nonStickySnappingOutGenerator`,
  `mem_nonStickySnappingOutGenerator_domain_iff_explicit`.
* Section 4.4, Lemma `\label{coo:lem1}` (Step III), eqs `\eqref{coo:8}`–`\eqref{coo:9}`,
  `\eqref{coo:11}`: `kelvinIntegralVec`, `tendsto_kelvinIntegralVec_atTop`, `kelvinNegBranch`,
  `kelvinExtensionOp`, `norm_kelvinExtensionOp_le`.

-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal Matrix NNReal Topology
open Filter Finset MeasureTheory Semigroups Set TauCeti TauCeti.Semigroups

namespace Papers.arxiv_2406_16800

/-! ### 1. Non-sticky snapping-out generator $A^{\mathrm{s\text{-}o}}_c$ (`\eqref{coo:1}`) -/

section NonStickyGenerator

variable {k : ℕ}

/-- Coordinate evaluation of `snappingIntensityMatrix c *ᵥ v`:
`(Q *ᵥ v) i = c i * ((k - 1)⁻¹ * ∑_{j ≠ i} v j - v i)`. -/
theorem snappingIntensityMatrix_mulVec_apply (c v : Fin k → ℝ) (i : Fin k) :
    (snappingIntensityMatrix c *ᵥ v) i =
      c i * (((k : ℝ) - 1)⁻¹ * (∑ j ∈ Finset.univ.erase i, v j) - v i) := by
  simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), snappingIntensityMatrix_apply]
  simp only [↓reduceIte]
  have hoff : ∑ j ∈ Finset.univ.erase i, snappingIntensityMatrix c i j * v j =
      c i * ((k : ℝ) - 1)⁻¹ * ∑ j ∈ Finset.univ.erase i, v j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj ↦ by
      simp only [snappingIntensityMatrix_apply, (Finset.ne_of_mem_erase hj).symm, ↓reduceIte,
        div_eq_mul_inv]
  rw [hoff]; ring

/-- Non-sticky snapping-out Brownian motion generator $A^{\mathrm{s\text{-}o}}_c$ on
$\mathfrak{F}_k$ obtained from `snappingOutGenerator` with $a = 0$ and $b = 1$. -/
def nonStickySnappingOutGenerator (k : ℕ) (c : Fin k → ℝ) : FkSpace k →ₗ.[ℝ] FkSpace k :=
  snappingOutGenerator k 0 (fun _ ↦ 1) c

/-- Definitional expansion of `nonStickySnappingOutGenerator`. -/
theorem nonStickySnappingOutGenerator_def (k : ℕ) (c : Fin k → ℝ) :
    nonStickySnappingOutGenerator k c = snappingOutGenerator k 0 (fun _ ↦ 1) c := rfl

/-- Coordinate evaluation of `nonStickySnappingOutGenerator k c`. -/
@[simp, grind =]
theorem nonStickySnappingOutGenerator_apply (c : Fin k → ℝ)
    (f : (nonStickySnappingOutGenerator k c).domain) (i : Fin k) :
    nonStickySnappingOutGenerator k c f i = halfLineLaplacian (f.2.1 i) := rfl

/-- Matrix-form domain characterization for `nonStickySnappingOutGenerator`:
$f \in D(A^{\mathrm{s\text{-}o}}_c)$ iff each $f_i \in C^2([0,\infty])$ and $f'(0) = -Q f(0)$. -/
theorem mem_nonStickySnappingOutGenerator_domain_iff (c : Fin k → ℝ) (f : FkSpace k) :
    f ∈ (nonStickySnappingOutGenerator k c).domain ↔
      (∀ i : Fin k, IsHalfLineC2 (f i)) ∧
        ∀ i : Fin k, halfLineDeriv (f i) 0 =
          -(snappingIntensityMatrix c *ᵥ fun j ↦ f j 0) i := by
  rw [nonStickySnappingOutGenerator_def, snappingOutGenerator_domain, mem_snappingOutDomain_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  rw [snappingIntensityMatrix_mulVec_apply]
  simp only [Pi.zero_apply, zero_mul, one_mul, zero_sub, neg_eq_iff_eq_neg]

/-- Explicit transmission-condition characterization (`\eqref{coo:1}`) of
`(nonStickySnappingOutGenerator k c).domain`. -/
theorem mem_nonStickySnappingOutGenerator_domain_iff_explicit (c : Fin k → ℝ) (f : FkSpace k) :
    f ∈ (nonStickySnappingOutGenerator k c).domain ↔
      (∀ i : Fin k, IsHalfLineC2 (f i)) ∧
        ∀ i : Fin k, halfLineDeriv (f i) 0 =
          c i * (f i 0 - ((k : ℝ) - 1)⁻¹ * ∑ j ∈ Finset.univ.erase i, f j 0) := by
  rw [mem_nonStickySnappingOutGenerator_domain_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  rw [snappingIntensityMatrix_mulVec_apply]; constructor <;> intro h <;> linarith

/-- Density of `D(A^{s-o}_c)` in `FkSpace k`. -/
theorem dense_nonStickySnappingOutGenerator_domain (c : Fin k → ℝ) :
    Dense ((nonStickySnappingOutGenerator k c).domain : Set (FkSpace k)) :=
  dense_snappingOutGenerator_domain fun _ ↦ one_ne_zero

/-- The non-sticky snapping-out Feller contraction semigroup on $\mathfrak{F}_k$. -/
def nonStickySnappingOutFkSemigroup (hk : 2 ≤ k) {c : Fin k → ℝ} (hc : ∀ i, 0 < c i) :
    ContractionSemigroup (FkSpace k) :=
  snappingOutFkSemigroup hk (fun _ ↦ le_rfl) (fun _ ↦ one_pos) (fun i ↦ (hc i).le)

/-- Generator identification for `nonStickySnappingOutFkSemigroup`. -/
theorem nonStickySnappingOutFkSemigroup_generator_eq (hk : 2 ≤ k) {c : Fin k → ℝ}
    (hc : ∀ i, 0 < c i) :
    (nonStickySnappingOutFkSemigroup hk hc).toStronglyContinuousSemigroup.generator =
      nonStickySnappingOutGenerator k c :=
  snappingOutFkSemigroup_generator_eq hk (fun _ ↦ le_rfl) (fun _ ↦ one_pos) (fun i ↦ (hc i).le)

end NonStickyGenerator

/-! ### 2. Kelvin integral vector (`\eqref{coo:11}`), derivatives, and Step III estimates -/

section KelvinIntegral

variable {k : ℕ}

private lemma exp_zero_matrix : NormedSpace.exp (0 : Matrix (Fin k) (Fin k) ℝ) = 1 := by
  open scoped Matrix.Norms.Operator in exact NormedSpace.exp_zero

theorem hasDerivAt_exp_smul_apply (Q : Matrix (Fin k) (Fin k) ℝ) (t : ℝ) (i j : Fin k) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • Q) i j)
      ((NormedSpace.exp (t • Q) * Q) i j) t := by
  open scoped Matrix.Norms.Operator in
  · let L : Matrix (Fin k) (Fin k) ℝ →ₗ[ℝ] ℝ :=
      { toFun := fun M ↦ M i j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let eval : Matrix (Fin k) (Fin k) ℝ →L[ℝ] ℝ :=
      { toLinearMap := L
        cont := L.continuous_of_finiteDimensional }
    have h : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • Q))
        (NormedSpace.exp (t • Q) * Q) t := by
      apply hasDerivAt_exp_smul_const
    exact eval.hasFDerivAt.comp_hasDerivAt t h

private lemma tendsto_ofReal_top (g : C(ℝ≥0∞, ℝ)) :
    Tendsto (fun t : ℝ ↦ g (ENNReal.ofReal t)) atTop (𝓝 (g ⊤)) :=
  (tendsto_ennreal_atTop_iff_ofReal g (g ⊤)).mp ((continuous_ennreal_iff g).mp g.continuous).2

private lemma continuous_mulVec_apply {A : ℝ → Matrix (Fin k) (Fin k) ℝ} {v : ℝ → Fin k → ℝ}
    (hA : Continuous A) (hv : Continuous v) : Continuous (fun s : ℝ ↦ A s *ᵥ v s) := by
  refine continuous_pi fun i ↦ ?_
  simp only [Matrix.mulVec, dotProduct]
  exact continuous_finsetSum _ fun j _ ↦
    ((continuous_apply j).comp ((continuous_apply i).comp hA)).mul ((continuous_apply j).comp hv)

private lemma continuous_halfLineVec (f : FkSpace k) :
    Continuous (fun s : ℝ ↦ fun j : Fin k ↦ f j (ENNReal.ofReal s)) :=
  continuous_pi fun j ↦ (f j).continuous.comp ENNReal.continuous_ofReal

private lemma continuous_exp_smul_mul_snapping (c : Fin k → ℝ) :
    Continuous (fun s : ℝ ↦
      NormedSpace.exp (s • snappingIntensityMatrix c) * snappingIntensityMatrix c) :=
  (Matrix.continuous_exp_smul (snappingIntensityMatrix c)).matrix_mul continuous_const

private lemma continuous_kelvinIntegrand (c : Fin k → ℝ) (f : FkSpace k) (t : ℝ) :
    Continuous (fun s : ℝ ↦
      (NormedSpace.exp ((t - s) • snappingIntensityMatrix c) * snappingIntensityMatrix c) *ᵥ
        fun j ↦ f j (ENNReal.ofReal s)) :=
  continuous_mulVec_apply
    ((continuous_exp_smul_mul_snapping c).comp (continuous_const.sub continuous_id))
    (continuous_halfLineVec f)

private lemma continuous_kelvinEntry (c : Fin k → ℝ) (i j : Fin k) :
    Continuous (fun u : ℝ ↦
      (NormedSpace.exp (u • snappingIntensityMatrix c) * snappingIntensityMatrix c) i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp (continuous_exp_smul_mul_snapping c))

/-- The Duhamel integral vector appearing in `\eqref{coo:11}`:
$\int_0^t (e^{(t-s)Q} Q) f(s)\,ds$. -/
def kelvinIntegralVec (c : Fin k → ℝ) (f : FkSpace k) (t : ℝ) : Fin k → ℝ :=
  ∫ s in (0 : ℝ)..t,
    (NormedSpace.exp ((t - s) • snappingIntensityMatrix c) * snappingIntensityMatrix c) *ᵥ
      (fun j ↦ f j (ENNReal.ofReal s))

/-- Definitional expansion of `kelvinIntegralVec`. -/
theorem kelvinIntegralVec_def (c : Fin k → ℝ) (f : FkSpace k) (t : ℝ) :
    kelvinIntegralVec c f t =
      ∫ s in (0 : ℝ)..t,
        (NormedSpace.exp ((t - s) • snappingIntensityMatrix c) * snappingIntensityMatrix c) *ᵥ
          (fun j ↦ f j (ENNReal.ofReal s)) := rfl

/-- At `t = 0`, `kelvinIntegralVec c f 0 = 0`. -/
@[simp, grind =]
theorem kelvinIntegralVec_zero (c : Fin k → ℝ) (f : FkSpace k) : kelvinIntegralVec c f 0 = 0 := by
  simp [kelvinIntegralVec_def]

/-- Additivity of `kelvinIntegralVec` in `f`. -/
theorem kelvinIntegralVec_add (c : Fin k → ℝ) (f₁ f₂ : FkSpace k) (t : ℝ) :
    kelvinIntegralVec c (f₁ + f₂) t = kelvinIntegralVec c f₁ t + kelvinIntegralVec c f₂ t := by
  simp only [kelvinIntegralVec_def]
  rw [← intervalIntegral.integral_add
    ((continuous_kelvinIntegrand c f₁ t).intervalIntegrable (μ := volume) 0 t)
    ((continuous_kelvinIntegrand c f₂ t).intervalIntegrable (μ := volume) 0 t)]
  exact intervalIntegral.integral_congr fun s _ ↦ by rw [← Matrix.mulVec_add]; rfl

/-- Scalar homogeneity of `kelvinIntegralVec` in `f`. -/
theorem kelvinIntegralVec_smul (c : Fin k → ℝ) (r : ℝ) (f : FkSpace k) (t : ℝ) :
    kelvinIntegralVec c (r • f) t = r • kelvinIntegralVec c f t := by
  simp only [kelvinIntegralVec_def, ← intervalIntegral.integral_smul]
  exact intervalIntegral.integral_congr fun s _ ↦ by rw [← Matrix.mulVec_smul]; rfl

/-- Change-of-variables identity `u = t - s` for `kelvinIntegralVec`:
`kelvinIntegralVec c f t = ∫ u in 0..t, (exp (u • Q) * Q) *ᵥ f(t - u)`. -/
theorem kelvinIntegralVec_eq_sub_var (c : Fin k → ℝ) (f : FkSpace k) (t : ℝ) :
    kelvinIntegralVec c f t =
      ∫ u in (0 : ℝ)..t,
        (NormedSpace.exp (u • snappingIntensityMatrix c) * snappingIntensityMatrix c) *ᵥ
          (fun j ↦ f j (ENNReal.ofReal (t - u))) := by
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun u : ℝ ↦
      (NormedSpace.exp (u • snappingIntensityMatrix c) * snappingIntensityMatrix c) *ᵥ
        (fun j ↦ f j (ENNReal.ofReal (t - u)))) t (a := (0 : ℝ)) (b := t)
  rw [sub_self, sub_zero] at hsub
  rw [← hsub, kelvinIntegralVec_def]
  exact intervalIntegral.integral_congr fun s _ ↦ by simp only [sub_sub_cancel]

/-- Factorized exponential representation of `kelvinIntegralVec`:
`kelvinIntegralVec c f t = exp (t • Q) *ᵥ ∫ s in 0..t, (exp ((-s) • Q) * Q) *ᵥ f(s)`. -/
theorem kelvinIntegralVec_eq_exp_mul (c : Fin k → ℝ) (f : FkSpace k) (t : ℝ) :
    kelvinIntegralVec c f t =
      NormedSpace.exp (t • snappingIntensityMatrix c) *ᵥ
        ∫ s in (0 : ℝ)..t,
          (NormedSpace.exp ((-s) • snappingIntensityMatrix c) * snappingIntensityMatrix c) *ᵥ
            (fun j ↦ f j (ENNReal.ofReal s)) := by
  set Q := snappingIntensityMatrix c
  let L : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ) := (NormedSpace.exp (t • Q)).mulVecLin.toContinuousLinearMap
  have hc : Continuous (fun s : ℝ ↦
      (NormedSpace.exp ((-s) • Q) * Q) *ᵥ (fun j ↦ f j (ENNReal.ofReal s))) :=
    continuous_mulVec_apply ((continuous_exp_smul_mul_snapping c).comp continuous_neg)
      (continuous_halfLineVec f)
  have hcomm := L.intervalIntegral_comp_comm (hc.intervalIntegrable (μ := volume) 0 t)
  change (∫ s in (0 : ℝ)..t, NormedSpace.exp (t • Q) *ᵥ
      ((NormedSpace.exp ((-s) • Q) * Q) *ᵥ fun j ↦ f j (ENNReal.ofReal s))) =
    NormedSpace.exp (t • Q) *ᵥ ∫ s in (0 : ℝ)..t,
      (NormedSpace.exp ((-s) • Q) * Q) *ᵥ fun j ↦ f j (ENNReal.ofReal s) at hcomm
  rw [← hcomm, kelvinIntegralVec_def]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.exp_add_smul, ← sub_eq_add_neg]

/-- Coordinatewise interval-integral evaluation of `kelvinIntegralVec`. -/
theorem kelvinIntegralVec_apply (c : Fin k → ℝ) (f : FkSpace k) (t : ℝ) (i : Fin k) :
    kelvinIntegralVec c f t i =
      ∫ s in (0 : ℝ)..t,
        ((NormedSpace.exp ((t - s) • snappingIntensityMatrix c) * snappingIntensityMatrix c) *ᵥ
          fun j ↦ f j (ENNReal.ofReal s)) i :=
  ((ContinuousLinearMap.proj (R := ℝ) i).intervalIntegral_comp_comm
    ((continuous_kelvinIntegrand c f t).intervalIntegrable (μ := volume) 0 t)).symm

/-- Exact derivative of each coordinate of `kelvinIntegralVec c f` at every `t : ℝ`:
`(d/dt)(kelvinIntegralVec c f t)_i = (Q *ᵥ (kelvinIntegralVec c f t + f(ofReal t)))_i`. -/
theorem hasDerivAt_kelvinIntegralVec_apply (c : Fin k → ℝ) (f : FkSpace k) (t : ℝ) (i : Fin k) :
    HasDerivAt (fun u : ℝ ↦ kelvinIntegralVec c f u i)
      ((snappingIntensityMatrix c *ᵥ
        (kelvinIntegralVec c f t + fun j ↦ f j (ENNReal.ofReal t))) i) t := by
  set Q := snappingIntensityMatrix c
  let h : ℝ → Fin k → ℝ := fun s ↦
    (NormedSpace.exp ((-s) • Q) * Q) *ᵥ fun j ↦ f j (ENNReal.ofReal s)
  have hh_cont : Continuous h :=
    continuous_mulVec_apply ((continuous_exp_smul_mul_snapping c).comp continuous_neg)
      (continuous_halfLineVec f)
  let H : ℝ → Fin k → ℝ := fun u ↦ ∫ s in (0 : ℝ)..u, h s
  have hHj (j : Fin k) (u : ℝ) : H u j = ∫ s in (0 : ℝ)..u, h s j :=
    ((ContinuousLinearMap.proj (R := ℝ) j).intervalIntegral_comp_comm
      (hh_cont.intervalIntegrable (μ := volume) 0 u)).symm
  have hH_deriv (j : Fin k) : HasDerivAt (fun u : ℝ ↦ H u j) (h t j) t := by
    have hcj : Continuous (fun s : ℝ ↦ h s j) := (continuous_apply j).comp hh_cont
    exact (intervalIntegral.integral_hasDerivAt_right (hcj.intervalIntegrable (μ := volume) 0 t)
      (hcj.stronglyMeasurableAtFilter _ _) hcj.continuousAt).congr_of_eventuallyEq
      (Eventually.of_forall (hHj j))
  have hexp_deriv (j : Fin k) : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • Q) i j)
      ((Q * NormedSpace.exp (t • Q)) i j) t := by
    rw [← Matrix.exp_smul_mul_self Q t]; exact hasDerivAt_exp_smul_apply Q t i j
  have hsum := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
    (hexp_deriv j).mul (hH_deriv j)
  have heq : ∀ u : ℝ, kelvinIntegralVec c f u i =
      ∑ j : Fin k, NormedSpace.exp (u • Q) i j * H u j := fun u ↦ by
    rw [kelvinIntegralVec_eq_exp_mul c f u]; rfl
  refine (hsum.congr_of_eventuallyEq (Eventually.of_forall heq)).congr_deriv ?_
  rw [Finset.sum_add_distrib]
  have h1 : ∑ j : Fin k, (Q * NormedSpace.exp (t • Q)) i j * H t j =
      (Q *ᵥ kelvinIntegralVec c f t) i := by
    change ((Q * NormedSpace.exp (t • Q)) *ᵥ H t) i = _
    rw [← Matrix.mulVec_mulVec, ← kelvinIntegralVec_eq_exp_mul c f t]
  have h2 : ∑ j : Fin k, NormedSpace.exp (t • Q) i j * h t j =
      (Q *ᵥ fun j ↦ f j (ENNReal.ofReal t)) i := by
    change (NormedSpace.exp (t • Q) *ᵥ h t) i = _
    dsimp only [h]
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.exp_add_smul, add_neg_cancel,
      zero_smul, exp_zero_matrix, Matrix.one_mul]
  rw [h1, h2, Matrix.mulVec_add, Pi.add_apply]

/-- Continuity of `t ↦ kelvinIntegralVec c f t` on `ℝ`. -/
theorem continuous_kelvinIntegralVec (c : Fin k → ℝ) (f : FkSpace k) :
    Continuous (kelvinIntegralVec c f) :=
  continuous_pi fun i ↦ continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_kelvinIntegralVec_apply c f t i).continuousAt

/-- Closed-form evaluation of `kelvinIntegralVec` on constant functions:
`kelvinIntegralVec c (const v) t = exp (t • Q) *ᵥ v - v`. -/
theorem kelvinIntegralVec_const (c : Fin k → ℝ) (v : Fin k → ℝ) (t : ℝ) :
    kelvinIntegralVec c (fun j ↦ ContinuousMap.const ℝ≥0∞ (v j)) t =
      NormedSpace.exp (t • snappingIntensityMatrix c) *ᵥ v - v := by
  set Q := snappingIntensityMatrix c
  ext i
  rw [kelvinIntegralVec_eq_sub_var, Pi.sub_apply]
  have hcont := continuous_mulVec_apply (continuous_exp_smul_mul_snapping c)
    (continuous_const (y := v))
  have hproj := ((ContinuousLinearMap.proj (R := ℝ) i).intervalIntegral_comp_comm
    (hcont.intervalIntegrable (μ := volume) 0 t)).symm
  change (ContinuousLinearMap.proj (R := ℝ) i)
      (∫ u in (0 : ℝ)..t, (NormedSpace.exp (u • Q) * Q) *ᵥ v) =
    (NormedSpace.exp (t • Q) *ᵥ v) i - v i
  rw [hproj]
  simp only [ContinuousLinearMap.proj_apply]
  have hd : ∀ u ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun r : ℝ ↦ (NormedSpace.exp (r • Q) *ᵥ v) i)
        (((NormedSpace.exp (u • Q) * Q) *ᵥ v) i) u := fun u _ ↦
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
      (hasDerivAt_exp_smul_apply Q u i j).mul_const (v j)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (((continuous_apply i).comp hcont).intervalIntegrable (μ := volume) 0 t),
    zero_smul, exp_zero_matrix, Matrix.one_mulVec]

/-- Exponential convergence of `exp (t • Q) *ᵥ v` to the Walsh projection `walshProjVec α v`
as `t → ∞`. -/
theorem tendsto_exp_smul_snapping_mulVec_atTop (hk : 2 ≤ k) {c : Fin k → ℝ} (hc : ∀ i, 0 < c i)
    (v : Fin k → ℝ) :
    Tendsto (fun t : ℝ ↦ NormedSpace.exp (t • snappingIntensityMatrix c) *ᵥ v) atTop
      (𝓝 (walshProjVec (walshWeights c) v)) := by
  rw [tendsto_pi_nhds]; intro i
  set rate := maxPermeability hk c * snappingSpectralGap hk c
  have hrate : 0 < rate := mul_pos (maxPermeability_pos hk hc) (snappingSpectralGap_pos hk hc)
  set K : ℝ := ∑ j : Fin k, Real.sqrt (c i / c j) * |v j|
  have hK0 : Tendsto (fun t : ℝ ↦ K * Real.exp (-rate * t)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def, id_eq] using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hrate))).const_mul K
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ hK0
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [norm_norm, Real.norm_eq_abs, walshProjVec_apply]
  have hsub : (NormedSpace.exp (t • snappingIntensityMatrix c) *ᵥ v) i -
      ∑ j : Fin k, walshWeights c j * v j =
      ∑ j : Fin k, (NormedSpace.exp (t • snappingIntensityMatrix c) i j - walshWeights c j) * v j :=
    by simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, sub_mul]
  rw [hsub]
  calc |∑ j : Fin k, (NormedSpace.exp (t • snappingIntensityMatrix c) i j - walshWeights c j) * v j|
      ≤ ∑ j : Fin k,
          |(NormedSpace.exp (t • snappingIntensityMatrix c) i j - walshWeights c j) * v j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin k, (Real.exp (-rate * t) * Real.sqrt (c i / c j)) * |v j| :=
        Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right
            (abs_exp_smul_snapping_sub_walshWeights_le hk hc ht i j) (abs_nonneg _)
    _ = K * Real.exp (-rate * t) := by
        dsimp only [K]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma abs_exp_smul_snapping_mul_mulVec_le (hk : 2 ≤ k) {c : Fin k → ℝ} (hc : ∀ i, 0 < c i)
    {u : ℝ} (hu : 0 ≤ u) {B : ℝ} (hB : 0 ≤ B) (v : Fin k → ℝ) (hv : ∀ j, |v j| ≤ B) (i : Fin k) :
    |((NormedSpace.exp (u • snappingIntensityMatrix c) * snappingIntensityMatrix c) *ᵥ v) i| ≤
      maxPermeability hk c * kelvinM0 hk c *
        Real.exp (-(maxPermeability hk c * snappingSpectralGap hk c) * u) * B := by
  simp only [Matrix.mulVec, dotProduct]
  calc |∑ j : Fin k, (NormedSpace.exp (u • snappingIntensityMatrix c) *
          snappingIntensityMatrix c) i j * v j|
      ≤ ∑ j : Fin k, |(NormedSpace.exp (u • snappingIntensityMatrix c) *
          snappingIntensityMatrix c) i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin k, |(NormedSpace.exp (u • snappingIntensityMatrix c) *
          snappingIntensityMatrix c) i j| * B :=
        Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)
    _ = (∑ j : Fin k, |(NormedSpace.exp (u • snappingIntensityMatrix c) *
          snappingIntensityMatrix c) i j|) * B := (Finset.sum_mul _ _ _).symm
    _ ≤ maxPermeability hk c * kelvinM0 hk c *
          Real.exp (-(maxPermeability hk c * snappingSpectralGap hk c) * u) * B :=
        mul_le_mul_of_nonneg_right (sum_abs_exp_smul_snapping_mul_row_le hk hc hu i) hB

private lemma tendsto_kelvinIntegralVec_atTop_of_top_eq_zero (hk : 2 ≤ k) {c : Fin k → ℝ}
    (hc : ∀ i, 0 < c i) {f : FkSpace k} (hf : ∀ j : Fin k, f j ⊤ = 0) :
    Tendsto (kelvinIntegralVec c f) atTop (𝓝 0) := by
  rw [tendsto_pi_nhds]; intro i
  set rate := maxPermeability hk c * snappingSpectralGap hk c
  have hrate : 0 < rate := mul_pos (maxPermeability_pos hk hc) (snappingSpectralGap_pos hk hc)
  set C₀ := maxPermeability hk c * kelvinM0 hk c
  have hC₀ : 0 ≤ C₀ := mul_nonneg (maxPermeability_pos hk hc).le
    ((kelvinRowConst_nonneg hk c ⟨0, by omega⟩).trans (kelvinRowConst_le_kelvinM0 hk c _))
  set K : ℝ := C₀ / rate + 1
  have hK : 0 < K := by positivity
  rw [Metric.tendsto_atTop]; intro ε hε
  have hsmall : ∀ j : Fin k, ∃ T : ℝ, ∀ s ≥ T, |f j (ENNReal.ofReal s)| ≤ ε / (2 * K) := fun j ↦ by
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp (hf j ▸ tendsto_ofReal_top (f j)) (ε / (2 * K))
      (by positivity)
    exact ⟨T, fun s hs ↦ by simpa [Real.dist_eq] using (hT s hs).le⟩
  choose T hT using hsmall
  let t₀ : ℝ := max 0 (Finset.univ.sup' (@Finset.univ_nonempty (Fin k) _ ⟨⟨0, by omega⟩⟩) T)
  have ht₀_nn : 0 ≤ t₀ := le_max_left _ _
  have htail_small : ∀ s ≥ t₀, ∀ j : Fin k, |f j (ENNReal.ofReal s)| ≤ ε / (2 * K) := fun s hs j ↦
    hT j s ((Finset.le_sup' T (Finset.mem_univ j)).trans ((le_max_right _ _).trans hs))
  have hhead_lim :
      Tendsto (fun t : ℝ ↦ C₀ * ‖f‖ * t₀ * Real.exp (-rate * (t - t₀))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def, id_eq, sub_eq_add_neg] using
      (Real.tendsto_exp_atBot.comp
        ((tendsto_id.atTop_add tendsto_const_nhds).const_mul_atTop_of_neg
          (neg_lt_zero.mpr hrate))).const_mul (C₀ * ‖f‖ * t₀)
  obtain ⟨t₁, ht₁⟩ := Metric.tendsto_atTop.mp hhead_lim (ε / 2) (half_pos hε)
  refine ⟨max t₀ t₁, fun t ht ↦ ?_⟩
  have htt₀ : t₀ ≤ t := (le_max_left t₀ t₁).trans ht
  rw [Pi.zero_apply, Real.dist_eq, sub_zero, kelvinIntegralVec_apply]
  set φ : ℝ → ℝ := fun s ↦
    ((NormedSpace.exp ((t - s) • snappingIntensityMatrix c) * snappingIntensityMatrix c) *ᵥ
      fun j ↦ f j (ENNReal.ofReal s)) i
  have hφ_cont : Continuous φ := (continuous_apply i).comp (continuous_kelvinIntegrand c f t)
  have hsplit : ∫ s in (0 : ℝ)..t, φ s = (∫ s in (0 : ℝ)..t₀, φ s) + ∫ s in t₀..t, φ s :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hφ_cont.intervalIntegrable (μ := volume) 0 t₀)
      (hφ_cont.intervalIntegrable (μ := volume) t₀ t)).symm
  have hhead : |∫ s in (0 : ℝ)..t₀, φ s| < ε / 2 := by
    have hbound : |∫ s in (0 : ℝ)..t₀, φ s| ≤ C₀ * ‖f‖ * t₀ * Real.exp (-rate * (t - t₀)) := by
      refine (intervalIntegral.abs_integral_le_integral_abs ht₀_nn).trans ?_
      refine (intervalIntegral.integral_mono_on ht₀_nn
        (hφ_cont.abs.intervalIntegrable (μ := volume) 0 t₀)
        (continuous_const (y := C₀ * ‖f‖ * Real.exp (-rate * (t - t₀))).intervalIntegrable
          (μ := volume) 0 t₀) fun s hs ↦ ?_).trans_eq ?_
      · have hle := abs_exp_smul_snapping_mul_mulVec_le hk hc (sub_nonneg.mpr (hs.2.trans htt₀))
          (norm_nonneg f) (fun j ↦ f j (ENNReal.ofReal s))
          (fun j ↦ ((f j).norm_coe_le_norm _).trans (norm_le_pi_norm f j)) i
        have hexp_le : Real.exp (-rate * (t - s)) ≤ Real.exp (-rate * (t - t₀)) :=
          Real.exp_le_exp.mpr (by nlinarith [hs.2, hrate])
        calc |φ s| ≤ C₀ * Real.exp (-rate * (t - s)) * ‖f‖ := hle
          _ ≤ C₀ * Real.exp (-rate * (t - t₀)) * ‖f‖ := by gcongr
          _ = C₀ * ‖f‖ * Real.exp (-rate * (t - t₀)) := by ring
      · rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
    have hlt := ht₁ t ((le_max_right t₀ t₁).trans ht)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    exact hbound.trans_lt hlt
  have htail : |∫ s in t₀..t, φ s| ≤ ε / 2 := by
    have hbound : |∫ s in t₀..t, φ s| ≤
        ∫ s in t₀..t, C₀ * Real.exp (-rate * (t - s)) * (ε / (2 * K)) :=
      (intervalIntegral.abs_integral_le_integral_abs htt₀).trans
        (intervalIntegral.integral_mono_on htt₀
          (hφ_cont.abs.intervalIntegrable (μ := volume) t₀ t)
          (Continuous.intervalIntegrable (μ := volume) (by fun_prop) t₀ t) fun s hs ↦
            abs_exp_smul_snapping_mul_mulVec_le hk hc (sub_nonneg.mpr hs.2) (by positivity)
              (fun j ↦ f j (ENNReal.ofReal s)) (htail_small s hs.1) i)
    have hint_eval : ∫ s in t₀..t, C₀ * Real.exp (-rate * (t - s)) * (ε / (2 * K)) =
        (C₀ / rate) * (1 - Real.exp (-rate * (t - t₀))) * (ε / (2 * K)) := by
      have hd : ∀ s ∈ Set.uIcc t₀ t,
          HasDerivAt (fun r : ℝ ↦ (C₀ / rate) * Real.exp (-rate * (t - r)) * (ε / (2 * K)))
            (C₀ * Real.exp (-rate * (t - s)) * (ε / (2 * K))) s := fun s _ ↦ by
        have hlin : HasDerivAt (fun r : ℝ ↦ -rate * (t - r)) rate s := by
          simpa using ((hasDerivAt_id s).const_sub t).const_mul (-rate)
        exact ((hlin.exp.const_mul (C₀ / rate)).mul_const (ε / (2 * K))).congr_deriv
          (by field_simp [hrate.ne'])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (μ := volume) (by fun_prop) t₀ t)]
      simp only [sub_self, mul_zero, Real.exp_zero]; ring
    have hle1 : 1 - Real.exp (-rate * (t - t₀)) ≤ 1 := by linarith [Real.exp_pos (-rate * (t - t₀))]
    have hleK : C₀ / rate ≤ K := by dsimp only [K]; linarith
    calc |∫ s in t₀..t, φ s|
        ≤ (C₀ / rate) * (1 - Real.exp (-rate * (t - t₀))) * (ε / (2 * K)) :=
          hbound.trans_eq hint_eval
      _ ≤ (C₀ / rate) * 1 * (ε / (2 * K)) := by gcongr
      _ ≤ K * 1 * (ε / (2 * K)) := by gcongr
      _ = ε / 2 := by field_simp [hK.ne']
  rw [hsplit]
  exact (abs_add_le _ _).trans_lt (by linarith)

/-- **Lemma 4.2, Step III (asymptotic limit)**: as `t → ∞`, `kelvinIntegralVec c f t` converges
to `walshProjVec (walshWeights c) (fun j ↦ f j ⊤) - fun j ↦ f j ⊤`. -/
theorem tendsto_kelvinIntegralVec_atTop (hk : 2 ≤ k) {c : Fin k → ℝ} (hc : ∀ i, 0 < c i)
    (f : FkSpace k) :
    Tendsto (kelvinIntegralVec c f) atTop
      (𝓝 (walshProjVec (walshWeights c) (fun j ↦ f j ⊤) - fun j ↦ f j ⊤)) := by
  let m : Fin k → ℝ := fun j ↦ f j ⊤
  let fc : FkSpace k := fun j ↦ ContinuousMap.const ℝ≥0∞ (m j)
  have h1 : Tendsto (kelvinIntegralVec c fc) atTop (𝓝 (walshProjVec (walshWeights c) m - m)) :=
    ((tendsto_exp_smul_snapping_mulVec_atTop hk hc m).sub
      (tendsto_const_nhds (x := m))).congr fun t ↦ (kelvinIntegralVec_const c m t).symm
  have h2 : Tendsto (kelvinIntegralVec c (f - fc)) atTop (𝓝 0) :=
    tendsto_kelvinIntegralVec_atTop_of_top_eq_zero hk hc fun j ↦ by simp [fc, m]
  simpa only [add_zero] using (h1.add h2).congr fun t ↦ by
    rw [← kelvinIntegralVec_add c fc (f - fc) t, add_sub_cancel]

/-- **Lemma 4.2, Step III (`\eqref{coo:8}`)**: pointwise uniform bound on the negative-branch
formula `|f_i(t) + 2 * (kelvinIntegralVec c f t)_i| ≤ kelvinBoundConst hk c * ‖f‖` for `t ≥ 0`. -/
theorem abs_add_two_mul_kelvinIntegralVec_le (hk : 2 ≤ k) {c : Fin k → ℝ} (hc : ∀ i, 0 < c i)
    (f : FkSpace k) {t : ℝ} (ht : 0 ≤ t) (i : Fin k) :
    |f i (ENNReal.ofReal t) + 2 * kelvinIntegralVec c f t i| ≤ kelvinBoundConst hk c * ‖f‖ := by
  set Q := snappingIntensityMatrix c
  have hfi : |f i (ENNReal.ofReal t)| ≤ ‖f‖ :=
    ((f i).norm_coe_le_norm _).trans (norm_le_pi_norm f i)
  have hint_le : |kelvinIntegralVec c f t i| ≤
      (∑ j : Fin k, ∫ u : ℝ in Set.Ioi 0, |(NormedSpace.exp (u • Q) * Q) i j|) * ‖f‖ := by
    rw [kelvinIntegralVec_eq_sub_var]
    have hc_vec : Continuous (fun u : ℝ ↦
        (NormedSpace.exp (u • Q) * Q) *ᵥ fun j ↦ f j (ENNReal.ofReal (t - u))) :=
      continuous_mulVec_apply (continuous_exp_smul_mul_snapping c)
        ((continuous_halfLineVec f).comp (continuous_const.sub continuous_id))
    have hproj := ((ContinuousLinearMap.proj (R := ℝ) i).intervalIntegral_comp_comm
      (hc_vec.intervalIntegrable (μ := volume) 0 t)).symm
    change |(ContinuousLinearMap.proj (R := ℝ) i)
        (∫ u in (0 : ℝ)..t, (NormedSpace.exp (u • Q) * Q) *ᵥ
          fun j ↦ f j (ENNReal.ofReal (t - u)))| ≤ _
    rw [hproj]
    simp only [ContinuousLinearMap.proj_apply]
    have hprod_cont (j : Fin k) : Continuous (fun u : ℝ ↦
        (NormedSpace.exp (u • Q) * Q) i j * f j (ENNReal.ofReal (t - u))) :=
      (continuous_kelvinEntry c i j).mul
        ((f j).continuous.comp (ENNReal.continuous_ofReal.comp
          (continuous_const.sub continuous_id)))
    have hsum_int :
        (∫ u in (0 : ℝ)..t,
          ((NormedSpace.exp (u • Q) * Q) *ᵥ fun j ↦ f j (ENNReal.ofReal (t - u))) i) =
        ∑ j : Fin k, ∫ u in (0 : ℝ)..t,
          (NormedSpace.exp (u • Q) * Q) i j * f j (ENNReal.ofReal (t - u)) := by
      simp only [Matrix.mulVec, dotProduct, intervalIntegral.integral_of_le ht]
      exact MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦
        ((hprod_cont j).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    rw [hsum_int, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    calc |∫ u in (0 : ℝ)..t, (NormedSpace.exp (u • Q) * Q) i j * f j (ENNReal.ofReal (t - u))|
        ≤ ∫ u in (0 : ℝ)..t, |(NormedSpace.exp (u • Q) * Q) i j * f j (ENNReal.ofReal (t - u))| :=
          intervalIntegral.abs_integral_le_integral_abs ht
      _ ≤ ∫ u in (0 : ℝ)..t, |(NormedSpace.exp (u • Q) * Q) i j| * ‖f‖ :=
          intervalIntegral.integral_mono_on ht
            ((hprod_cont j).abs.intervalIntegrable (μ := volume) 0 t)
            (((continuous_kelvinEntry c i j).abs.mul continuous_const).intervalIntegrable
              (μ := volume) 0 t)
            fun u _ ↦ by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_left
                (((f j).norm_coe_le_norm _).trans (norm_le_pi_norm f j)) (abs_nonneg _)
      _ = (∫ u in Set.Ioc (0 : ℝ) t, |(NormedSpace.exp (u • Q) * Q) i j|) * ‖f‖ := by
          rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_of_le ht]
      _ ≤ (∫ u in Set.Ioi (0 : ℝ), |(NormedSpace.exp (u • Q) * Q) i j|) * ‖f‖ :=
          mul_le_mul_of_nonneg_right
            (MeasureTheory.setIntegral_mono_set (integrableOn_abs_exp_smul_snapping_mul hk hc i j)
              (ae_of_all _ fun _ ↦ abs_nonneg _) (Eventually.of_forall Set.Ioc_subset_Ioi_self))
            (norm_nonneg f)
  have h2abs : |2 * kelvinIntegralVec c f t i| = 2 * |kelvinIntegralVec c f t i| := by
    rw [abs_mul, abs_of_pos two_pos]
  calc |f i (ENNReal.ofReal t) + 2 * kelvinIntegralVec c f t i|
      ≤ |f i (ENNReal.ofReal t)| + |2 * kelvinIntegralVec c f t i| := abs_add_le _ _
    _ = |f i (ENNReal.ofReal t)| + 2 * |kelvinIntegralVec c f t i| := by rw [h2abs]
    _ ≤ (1 + 2 * ∑ j : Fin k, ∫ u : ℝ in Set.Ioi 0, |(NormedSpace.exp (u • Q) * Q) i j|) * ‖f‖ :=
        by nlinarith
    _ ≤ kelvinBoundConst hk c * ‖f‖ :=
        mul_le_mul_of_nonneg_right (one_add_two_mul_sum_integral_Ioi_le_kelvinBoundConst hk hc i)
          (norm_nonneg f)

end KelvinIntegral

/-! ### 3. Negative branch `kelvinNegBranch` and Kelvin extension operator `kelvinExtensionOp` -/

section KelvinExtensionOperator

variable {k : ℕ}

/-- The negative-branch half-line function $g_i(x) = \tilde f_i(-x)$ in `C(ℝ≥0∞, ℝ)` defined by
`\eqref{coo:9}` and `\eqref{coo:11}`. -/
def kelvinNegBranch (hk : 2 ≤ k) {c : Fin k → ℝ} (hc : ∀ i, 0 < c i) (f : FkSpace k) (i : Fin k) :
    C(ℝ≥0∞, ℝ) :=
  mkHalfLine
    (fun t : ℝ ↦ f i (ENNReal.ofReal t) + 2 * kelvinIntegralVec c f t i)
    (((f i).continuous.comp ENNReal.continuous_ofReal).add
      (continuous_const.mul ((continuous_apply i).comp (continuous_kelvinIntegralVec c f)))
      ).continuousOn
    (2 * walshProjVec (walshWeights c) (fun j ↦ f j ⊤) i - f i ⊤)
    (by
      have hcomb := (tendsto_ofReal_top (f i)).add
        ((tendsto_pi_nhds.mp (tendsto_kelvinIntegralVec_atTop hk hc f) i).const_mul 2)
      simp only [Pi.sub_apply] at hcomb
      rwa [show f i ⊤ + 2 * (walshProjVec (walshWeights c) (fun j ↦ f j ⊤) i - f i ⊤) =
        2 * walshProjVec (walshWeights c) (fun j ↦ f j ⊤) i - f i ⊤ by ring] at hcomb)

/-- Evaluation of `kelvinNegBranch` at `ENNReal.ofReal t` for `0 ≤ t`. -/
@[simp, grind =]
theorem kelvinNegBranch_ofReal (hk : 2 ≤ k) {c : Fin k → ℝ} (hc : ∀ i, 0 < c i)
    (f : FkSpace k) (i : Fin k) {t : ℝ} (ht : 0 ≤ t) :
    kelvinNegBranch hk hc f i (ENNReal.ofReal t) =
      f i (ENNReal.ofReal t) + 2 * kelvinIntegralVec c f t i :=
  mkHalfLine_ofReal _ _ _ _ ht

/-- Compatibility at `0`: `kelvinNegBranch hk hc f i 0 = f i 0`. -/
@[simp, grind =]
theorem kelvinNegBranch_zero (hk : 2 ≤ k) {c : Fin k → ℝ} (hc : ∀ i, 0 < c i)
    (f : FkSpace k) (i : Fin k) : kelvinNegBranch hk hc f i 0 = f i 0 := by
  simpa using kelvinNegBranch_ofReal hk hc f i le_rfl

/-- Limit value at `∞` of `kelvinNegBranch`. -/
@[simp, grind =]
theorem kelvinNegBranch_top (hk : 2 ≤ k) {c : Fin k → ℝ} (hc : ∀ i, 0 < c i)
    (f : FkSpace k) (i : Fin k) :
    kelvinNegBranch hk hc f i ⊤ =
      2 * walshProjVec (walshWeights c) (fun j ↦ f j ⊤) i - f i ⊤ :=
  mkHalfLine_top _ _ _ _

/-- Additivity of `kelvinNegBranch` in `f`. -/
theorem kelvinNegBranch_add (hk : 2 ≤ k) {c : Fin k → ℝ} (hc : ∀ i, 0 < c i)
    (f₁ f₂ : FkSpace k) (i : Fin k) :
    kelvinNegBranch hk hc (f₁ + f₂) i =
      kelvinNegBranch hk hc f₁ i + kelvinNegBranch hk hc f₂ i := by
  ext x
  cases x with
  | top =>
      simp only [kelvinNegBranch_top, ContinuousMap.add_apply, Pi.add_apply, walshProjVec_apply,
        mul_add, Finset.sum_add_distrib]; ring
  | coe y =>
      rw [← ENNReal.ofReal_coe_nnreal, kelvinNegBranch_ofReal hk hc (f₁ + f₂) i y.coe_nonneg,
        ContinuousMap.add_apply, kelvinNegBranch_ofReal hk hc f₁ i y.coe_nonneg,
        kelvinNegBranch_ofReal hk hc f₂ i y.coe_nonneg, Pi.add_apply, ContinuousMap.add_apply,
        kelvinIntegralVec_add, Pi.add_apply]; ring

/-- Scalar homogeneity of `kelvinNegBranch` in `f`. -/
theorem kelvinNegBranch_smul (hk : 2 ≤ k) {c : Fin k → ℝ} (hc : ∀ i, 0 < c i)
    (r : ℝ) (f : FkSpace k) (i : Fin k) :
    kelvinNegBranch hk hc (r • f) i = r • kelvinNegBranch hk hc f i := by
  ext x
  cases x with
  | top =>
      simp only [kelvinNegBranch_top, ContinuousMap.smul_apply, Pi.smul_apply, smul_eq_mul,
        walshProjVec_apply]
      have hsum : ∑ j : Fin k, walshWeights c j * (r * f j ⊤) =
          r * ∑ j : Fin k, walshWeights c j * f j ⊤ := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsum]; ring
  | coe y =>
      rw [← ENNReal.ofReal_coe_nnreal, kelvinNegBranch_ofReal hk hc (r • f) i y.coe_nonneg,
        ContinuousMap.smul_apply, kelvinNegBranch_ofReal hk hc f i y.coe_nonneg, Pi.smul_apply,
        ContinuousMap.smul_apply, kelvinIntegralVec_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        smul_eq_mul]; ring

/-- Uniform sup-norm bound on `kelvinNegBranch`:
`‖kelvinNegBranch hk hc f i‖ ≤ kelvinBoundConst hk c * ‖f‖`. -/
theorem norm_kelvinNegBranch_le (hk : 2 ≤ k) {c : Fin k → ℝ} (hc : ∀ i, 0 < c i)
    (f : FkSpace k) (i : Fin k) :
    ‖kelvinNegBranch hk hc f i‖ ≤ kelvinBoundConst hk c * ‖f‖ := by
  have hMnn : 0 ≤ kelvinBoundConst hk c := zero_le_one.trans (one_le_kelvinBoundConst hk hc)
  rw [ContinuousMap.norm_le _ (mul_nonneg hMnn (norm_nonneg f))]
  intro x
  cases x with
  | coe y =>
      rw [← ENNReal.ofReal_coe_nnreal, kelvinNegBranch_ofReal hk hc f i y.coe_nonneg,
        Real.norm_eq_abs]
      exact abs_add_two_mul_kelvinIntegralVec_le hk hc f y.coe_nonneg i
  | top =>
      rw [Real.norm_eq_abs]
      refine le_of_tendsto (tendsto_ofReal_top (kelvinNegBranch hk hc f i)).abs ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [kelvinNegBranch_ofReal hk hc f i ht]
      exact abs_add_two_mul_kelvinIntegralVec_le hk hc f ht i

/-- The Lord Kelvin linear extension operator $E : \mathfrak{F}_k \to \mathfrak{G}_k$ defined by
`\eqref{coo:9}` and `\eqref{coo:11}` for all $f \in \mathfrak{F}_k$. -/
def kelvinExtensionOp (hk : 2 ≤ k) {c : Fin k → ℝ} (hc : ∀ i, 0 < c i) :
    FkSpace k →L[ℝ] GkSpace k :=
  LinearMap.mkContinuous
    { toFun := fun f i ↦ gluedEReal (f i) (kelvinNegBranch hk hc f i)
        (kelvinNegBranch_zero hk hc f i).symm
      map_add' := fun f₁ f₂ ↦ funext fun i ↦ ContinuousMap.ext fun x ↦ by
        cases x using EReal.rec with
        | bot => simp [kelvinNegBranch_add]
        | top => simp
        | coe y =>
            rcases le_or_gt 0 y with hy | hy
            · simp [gluedEReal_of_nonneg _ _ _ hy]
            · have hy' : 0 ≤ -y := neg_nonneg.mpr hy.le
              have hneg : (y : EReal) = ((-(-y) : ℝ) : EReal) := by simp
              rw [hneg, gluedEReal_neg_of_nonneg _ _ _ hy', Pi.add_apply, ContinuousMap.add_apply,
                gluedEReal_neg_of_nonneg _ _ _ hy', gluedEReal_neg_of_nonneg _ _ _ hy',
                kelvinNegBranch_add, ContinuousMap.add_apply]
      map_smul' := fun r f ↦ funext fun i ↦ ContinuousMap.ext fun x ↦ by
        cases x using EReal.rec with
        | bot => simp [kelvinNegBranch_smul]
        | top => simp
        | coe y =>
            rcases le_or_gt 0 y with hy | hy
            · simp [gluedEReal_of_nonneg _ _ _ hy]
            · have hy' : 0 ≤ -y := neg_nonneg.mpr hy.le
              have hneg : (y : EReal) = ((-(-y) : ℝ) : EReal) := by simp
              rw [RingHom.id_apply, hneg, gluedEReal_neg_of_nonneg _ _ _ hy', Pi.smul_apply,
                ContinuousMap.smul_apply, gluedEReal_neg_of_nonneg _ _ _ hy',
                kelvinNegBranch_smul, ContinuousMap.smul_apply] }
    (kelvinBoundConst hk c)
    (fun f ↦ by
      have hM1 : 1 ≤ kelvinBoundConst hk c := one_le_kelvinBoundConst hk hc
      have hMnn : 0 ≤ kelvinBoundConst hk c := zero_le_one.trans hM1
      rw [pi_norm_le_iff_of_nonneg (mul_nonneg hMnn (norm_nonneg f))]
      intro i
      rw [ContinuousMap.norm_le _ (mul_nonneg hMnn (norm_nonneg f))]
      intro x
      change ‖gluedEReal (f i) (kelvinNegBranch hk hc f i)
          (kelvinNegBranch_zero hk hc f i).symm x‖ ≤ kelvinBoundConst hk c * ‖f‖
      have hpos_le : ∀ z : ℝ≥0∞, ‖f i z‖ ≤ kelvinBoundConst hk c * ‖f‖ := fun z ↦
        (((f i).norm_coe_le_norm z).trans (norm_le_pi_norm f i)).trans
          (by nlinarith [norm_nonneg f])
      have hneg_le : ∀ z : ℝ≥0∞, ‖kelvinNegBranch hk hc f i z‖ ≤ kelvinBoundConst hk c * ‖f‖ :=
        fun z ↦ ((kelvinNegBranch hk hc f i).norm_coe_le_norm z).trans
          (norm_kelvinNegBranch_le hk hc f i)
      cases x using EReal.rec with
      | bot => simpa only [gluedEReal_bot] using hneg_le ⊤
      | top => simpa only [gluedEReal_top] using hpos_le ⊤
      | coe y =>
          rcases le_or_gt 0 y with hy | hy
          · simpa only [gluedEReal_of_nonneg _ _ _ hy] using hpos_le (ENNReal.ofReal y)
          · have hy' : 0 ≤ -y := neg_nonneg.mpr hy.le
            have hneg : (y : EReal) = ((-(-y) : ℝ) : EReal) := by simp
            rw [hneg, gluedEReal_neg_of_nonneg _ _ _ hy']
            exact hneg_le (ENNReal.ofReal (-y)))

/-- Evaluation of `kelvinExtensionOp` on nonnegative real points `0 ≤ x`. -/
@[simp, grind =]
theorem kelvinExtensionOp_apply_nonneg (hk : 2 ≤ k) {c : Fin k → ℝ} (hc : ∀ i, 0 < c i)
    (f : FkSpace k) (i : Fin k) {x : ℝ} (hx : 0 ≤ x) :
    kelvinExtensionOp hk hc f i (x : EReal) = f i (ENNReal.ofReal x) :=
  gluedEReal_of_nonneg (f i) (kelvinNegBranch hk hc f i) (kelvinNegBranch_zero hk hc f i).symm hx

/-- Evaluation of `kelvinExtensionOp` on nonpositive real points `-x` (`0 ≤ x`). -/
theorem kelvinExtensionOp_apply_neg_of_nonneg (hk : 2 ≤ k) {c : Fin k → ℝ} (hc : ∀ i, 0 < c i)
    (f : FkSpace k) (i : Fin k) {x : ℝ} (hx : 0 ≤ x) :
    kelvinExtensionOp hk hc f i ((-x : ℝ) : EReal) =
      kelvinNegBranch hk hc f i (ENNReal.ofReal x) :=
  gluedEReal_neg_of_nonneg (f i) (kelvinNegBranch hk hc f i)
    (kelvinNegBranch_zero hk hc f i).symm hx

/-- Evaluation of `kelvinExtensionOp` at `+∞`. -/
@[simp, grind =]
theorem kelvinExtensionOp_apply_top (hk : 2 ≤ k) {c : Fin k → ℝ} (hc : ∀ i, 0 < c i)
    (f : FkSpace k) (i : Fin k) : kelvinExtensionOp hk hc f i ⊤ = f i ⊤ := rfl

/-- Evaluation of `kelvinExtensionOp` at `-∞`. -/
@[simp, grind =]
theorem kelvinExtensionOp_apply_bot (hk : 2 ≤ k) {c : Fin k → ℝ} (hc : ∀ i, 0 < c i)
    (f : FkSpace k) (i : Fin k) :
    kelvinExtensionOp hk hc f i ⊥ =
      2 * walshProjVec (walshWeights c) (fun j ↦ f j ⊤) i - f i ⊤ := rfl

/-- Pointwise left-inverse identity `restrictionOp k (kelvinExtensionOp hk hc f) = f`. -/
@[simp, grind =]
theorem restrictionOp_kelvinExtensionOp (hk : 2 ≤ k) {c : Fin k → ℝ} (hc : ∀ i, 0 < c i)
    (f : FkSpace k) : restrictionOp k (kelvinExtensionOp hk hc f) = f :=
  funext fun i ↦ restrictEReal_gluedEReal (f i) (kelvinNegBranch hk hc f i)
    (kelvinNegBranch_zero hk hc f i).symm

/-- Operator-level retraction identity `R ∘ E = id`. -/
theorem restrictionOp_comp_kelvinExtensionOp (hk : 2 ≤ k) {c : Fin k → ℝ} (hc : ∀ i, 0 < c i) :
    (restrictionOp k).comp (kelvinExtensionOp hk hc) = ContinuousLinearMap.id ℝ (FkSpace k) := by
  ext f i x
  exact congrArg (fun h : FkSpace k ↦ h i x) (restrictionOp_kelvinExtensionOp hk hc f)

/-- Operator-norm bound (`\eqref{coo:8}`): `‖kelvinExtensionOp hk hc‖ ≤ kelvinBoundConst hk c`. -/
theorem norm_kelvinExtensionOp_le (hk : 2 ≤ k) {c : Fin k → ℝ} (hc : ∀ i, 0 < c i) :
    ‖kelvinExtensionOp hk hc‖ ≤ kelvinBoundConst hk c :=
  LinearMap.mkContinuous_norm_le _ (zero_le_one.trans (one_le_kelvinBoundConst hk hc)) _

end KelvinExtensionOperator

end Papers.arxiv_2406_16800
