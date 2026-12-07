module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Quesne, "Quasi-exactly solvable
   potentials in Wigner-Dunkl quantum mechanics", arXiv:2401.04586 (v2),
   https://arxiv.org/abs/2401.04586. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import Papers.arxiv_2401_04586.TridiagonalSpectrum

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Radial Coulomb and Quasi-Exactly Solvable Radial Coulomb Eigenstates

Formalizes the three-dimensional radial Coulomb reduction in Section 4 of Quesne (2024),
`arXiv:2401.04586v2` (`main.tex` lines 234–259, Eqs. (20)–(22)):
1. The exactly solvable (ES) radial Coulomb Hamiltonian (Eq. (20)) and its generalized Laguerre
   eigenfunctions, regularity, and `L²(0, ∞)` integrability for `0 < α` and `-1 < l`.
2. The `n`-th quasi-exactly solvable (QES) radial Coulomb polynomial operator (Eqs. (21)–(22)),
   tridiagonal matrix representation, strict anti-monotonicity of the coupling eigenvalues
   `α₀ > α₁ > ⋯ > αₙ`, repaired Sturm nodal-count order `posRootsCount (p k) = n - k`,
   ground-state minimality at `k = Fin.last n`, and explicit `n = 0` and `n = 1` formulas.
3. Reusable quadratic-exponential decay and `L¹(0, ∞)` integrability lemmas for planar
   Dunkl-Coulomb applications.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_04586

open Filter MeasureTheory Polynomial Set
open scoped Topology

/-! ### Section 1: Radial Coulomb Potentials, Hamiltonians, and Quadratic-Exponential Decay -/

/-- The exactly solvable 3D radial Coulomb potential `-α / r + l * (l + 1) / r ^ 2`. -/
def radialCoulombPotential (α l : ℝ) (r : ℝ) : ℝ := -α / r + l * (l + 1) / r ^ 2
theorem radialCoulombPotential_def (α l : ℝ) :
    radialCoulombPotential α l = fun r ↦ -α / r + l * (l + 1) / r ^ 2 := by rfl
@[simp, grind =] theorem radialCoulombPotential_apply (α l r : ℝ) :
    radialCoulombPotential α l r = -α / r + l * (l + 1) / r ^ 2 := by rfl

/-- The exactly solvable 3D radial Coulomb Hamiltonian `-φ''(r) + V(r) * φ(r)`. -/
def radialCoulombHam (α l : ℝ) (φ : ℝ → ℝ) (r : ℝ) : ℝ :=
  -deriv (deriv φ) r + radialCoulombPotential α l r * φ r
theorem radialCoulombHam_def (α l : ℝ) (φ : ℝ → ℝ) :
    radialCoulombHam α l φ =
      fun r ↦ -deriv (deriv φ) r + radialCoulombPotential α l r * φ r := by rfl
@[simp, grind =] theorem radialCoulombHam_apply (α l : ℝ) (φ : ℝ → ℝ) (r : ℝ) :
    radialCoulombHam α l φ r = -deriv (deriv φ) r + radialCoulombPotential α l r * φ r := by rfl

/-- The QES radial Coulomb potential `a² r² + 2ab r - (b(2l+2) + αk)/r + l(l+1)/r²`. -/
def radialQESCoulombPotential (a b l αk : ℝ) (r : ℝ) : ℝ :=
  a ^ 2 * r ^ 2 + 2 * a * b * r - (b * (2 * l + 2) + αk) / r + l * (l + 1) / r ^ 2
theorem radialQESCoulombPotential_def (a b l αk : ℝ) :
    radialQESCoulombPotential a b l αk = fun r ↦
      a ^ 2 * r ^ 2 + 2 * a * b * r - (b * (2 * l + 2) + αk) / r + l * (l + 1) / r ^ 2 := by rfl
@[simp, grind =] theorem radialQESCoulombPotential_apply (a b l αk r : ℝ) :
    radialQESCoulombPotential a b l αk r =
      a ^ 2 * r ^ 2 + 2 * a * b * r - (b * (2 * l + 2) + αk) / r + l * (l + 1) / r ^ 2 := by rfl

/-- The QES radial Coulomb Hamiltonian `-φ''(r) + V_QES(r) * φ(r)`. -/
def radialQESCoulombHam (a b l αk : ℝ) (φ : ℝ → ℝ) (r : ℝ) : ℝ :=
  -deriv (deriv φ) r + radialQESCoulombPotential a b l αk r * φ r
theorem radialQESCoulombHam_def (a b l αk : ℝ) (φ : ℝ → ℝ) :
    radialQESCoulombHam a b l αk φ =
      fun r ↦ -deriv (deriv φ) r + radialQESCoulombPotential a b l αk r * φ r := by rfl
@[simp, grind =] theorem radialQESCoulombHam_apply (a b l αk : ℝ) (φ : ℝ → ℝ) (r : ℝ) :
    radialQESCoulombHam a b l αk φ r =
      -deriv (deriv φ) r + radialQESCoulombPotential a b l αk r * φ r := by rfl

private lemma exp_neg_quad_le {c₂ : ℝ} (hc₂ : 0 < c₂) (c₁ r : ℝ) :
    Real.exp (-c₂ * r ^ 2 - c₁ * r) ≤
      Real.exp (c₁ ^ 2 / (2 * c₂)) * Real.exp (-(c₂ / 2) * r ^ 2) := by
  rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
  have hsq : 0 ≤ (c₂ / 2) * (r + c₁ / c₂) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have hid : c₁ ^ 2 / (2 * c₂) + -(c₂ / 2) * r ^ 2 - (-c₂ * r ^ 2 - c₁ * r) =
      (c₂ / 2) * (r + c₁ / c₂) ^ 2 := by field_simp [hc₂.ne']; ring
  linarith

/-- Rapid decay at `+∞` of `r ^ s * exp (-c₂ * r ^ 2 - c₁ * r)` for `0 < c₂` and arbitrary
`s, c₁ : ℝ`. -/
theorem tendsto_rpow_mul_exp_neg_quad_atTop (s : ℝ) {c₂ : ℝ} (hc₂ : 0 < c₂) (c₁ : ℝ) :
    Tendsto (fun r : ℝ ↦ r ^ s * Real.exp (-c₂ * r ^ 2 - c₁ * r)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun r : ℝ ↦ r ^ s * Real.exp (-(c₂ / 2) * r ^ 2)) atTop (𝓝 0) :=
    (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg (by linarith : 0 < c₂ / 2) s).trans_tendsto
      (Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (by norm_num : -(1 / 2 : ℝ) < 0) tendsto_id))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [mul_zero] using h0.const_mul (Real.exp (c₁ ^ 2 / (2 * c₂))))
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
        exact mul_nonneg (Real.rpow_nonneg hr.le _) (Real.exp_pos _).le)
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
        simpa only [mul_left_comm] using
          mul_le_mul_of_nonneg_left (exp_neg_quad_le hc₂ c₁ r) (Real.rpow_nonneg hr.le s))

/-- `IntegrableOn` over `(0, ∞)` of `r ^ s * exp (-c₂ * r ^ 2 - c₁ * r)` for `-1 < s`, `0 < c₂`,
and arbitrary `c₁ : ℝ`. -/
theorem integrableOn_Ioi_rpow_mul_exp_neg_quad {s c₂ : ℝ} (hs : -1 < s) (hc₂ : 0 < c₂)
    (c₁ : ℝ) :
    IntegrableOn (fun r : ℝ ↦ r ^ s * Real.exp (-c₂ * r ^ 2 - c₁ * r)) (Ioi 0) := by
  have hdom : IntegrableOn (fun r : ℝ ↦
      Real.exp (c₁ ^ 2 / (2 * c₂)) * (r ^ s * Real.exp (-(c₂ / 2) * r ^ 2))) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_sq (by linarith : 0 < c₂ / 2) hs).const_mul _
  have hmeas : AEStronglyMeasurable (fun r : ℝ ↦ r ^ s * Real.exp (-c₂ * r ^ 2 - c₁ * r))
      (volume.restrict (Ioi 0)) :=
    ((continuousOn_id.rpow_const fun _ hr ↦ Or.inl (ne_of_gt hr)).mul
      (Real.continuous_exp.comp ((continuous_const.mul (continuous_id.pow 2)).sub
        (continuous_const.mul continuous_id))).continuousOn).aestronglyMeasurable
      measurableSet_Ioi
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (le_of_lt hr) _) (Real.exp_pos _).le)]
  simpa only [mul_left_comm] using
    mul_le_mul_of_nonneg_left (exp_neg_quad_le hc₂ c₁ r) (Real.rpow_nonneg (le_of_lt hr) s)

private lemma integrableOn_Ioi_rpow_mul_exp_neg_quad_poly {s c₂ : ℝ} (hs : -1 < s) (hc₂ : 0 < c₂)
    (c₁ : ℝ) (q : ℝ[X]) :
    IntegrableOn (fun r : ℝ ↦ r ^ s * Real.exp (-c₂ * r ^ 2 - c₁ * r) * q.eval r) (Ioi 0) := by
  have heq : EqOn (fun r : ℝ ↦ r ^ s * Real.exp (-c₂ * r ^ 2 - c₁ * r) * q.eval r)
      (fun r : ℝ ↦ ∑ j ∈ Finset.range (q.natDegree + 1),
        q.coeff j * (r ^ (s + (j : ℝ)) * Real.exp (-c₂ * r ^ 2 - c₁ * r))) (Ioi 0) := by
    intro r hr; dsimp only; rw [q.eval_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Real.rpow_add hr, Real.rpow_natCast]; ring
  refine IntegrableOn.congr_fun (integrable_finsetSum _ fun j _ ↦
    (integrableOn_Ioi_rpow_mul_exp_neg_quad (by linarith [Nat.cast_nonneg (α := ℝ) j])
      hc₂ c₁).const_mul _) heq.symm measurableSet_Ioi

private lemma tendsto_rpow_mul_exp_neg_quad_poly_atTop (s : ℝ) {c₂ : ℝ} (hc₂ : 0 < c₂) (c₁ : ℝ)
    (q : ℝ[X]) :
    Tendsto (fun r : ℝ ↦ r ^ s * Real.exp (-c₂ * r ^ 2 - c₁ * r) * q.eval r) atTop (𝓝 0) := by
  have hev : (fun r : ℝ ↦ r ^ s * Real.exp (-c₂ * r ^ 2 - c₁ * r) * q.eval r) =ᶠ[atTop]
      fun r : ℝ ↦ ∑ j ∈ Finset.range (q.natDegree + 1),
        q.coeff j * (r ^ (s + (j : ℝ)) * Real.exp (-c₂ * r ^ 2 - c₁ * r)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [q.eval_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Real.rpow_add hr, Real.rpow_natCast]; ring
  refine Tendsto.congr' hev.symm ?_
  rw [show (0 : ℝ) = ∑ _ ∈ Finset.range (q.natDegree + 1), (0 : ℝ) by simp]
  exact tendsto_finsetSum _ fun j _ ↦ by
    simpa using (tendsto_rpow_mul_exp_neg_quad_atTop (s + j) hc₂ c₁).const_mul (q.coeff j)

private lemma contDiff_poly_eval (p : ℝ[X]) : ContDiff ℝ 2 fun r : ℝ ↦ p.eval r := by
  simpa [aeval_def] using (p.contDiff_aeval (𝕜 := ℝ) (2 : WithTop ℕ∞))

/-! ### Section 2: General Second-Derivative Similarity Transformation -/

private lemma secondDeriv_exp_mul_rpow_mul {Q Q' Q'' g g' g'' : ℝ → ℝ} {l r : ℝ} (hr : 0 < r)
    (hQ : ∀ t > 0, HasDerivAt Q (Q' t) t) (hQ' : HasDerivAt Q' (Q'' r) r)
    (hg : ∀ t > 0, HasDerivAt g (g' t) t) (hg' : HasDerivAt g' (g'' r) r) :
    let φ : ℝ → ℝ := fun t ↦ Real.exp (Q t) * t ^ (l + 1) * g t;
    deriv φ r = Real.exp (Q r) * r ^ l * ((r * Q' r + (l + 1)) * g r + r * g' r) ∧
      -deriv (deriv φ) r + (l * (l + 1) / r ^ 2) * φ r =
        -Real.exp (Q r) * r ^ l * (r * (Q' r ^ 2 + Q'' r) * g r +
          2 * (l + 1) * Q' r * g r + 2 * (r * Q' r + (l + 1)) * g' r + r * g'' r) := by
  intro φ
  have h1 : ∀ t > 0, HasDerivAt φ
      ((Real.exp (Q t) * t ^ l) * ((t * Q' t + (l + 1)) * g t + t * g' t)) t := by
    intro t ht
    have hrp : HasDerivAt (fun u : ℝ ↦ u ^ (l + 1)) ((l + 1) * t ^ l) t := by
      simpa [add_sub_cancel_right] using
        (Real.hasDerivAt_rpow_const (x := t) (p := l + 1) (Or.inl ht.ne'))
    refine (((hQ t ht).exp.mul hrp).mul (hg t ht)).congr_deriv ?_
    have hpow : t ^ (l + 1) = t * t ^ l := by rw [Real.rpow_add ht, Real.rpow_one, mul_comm]
    dsimp only [Pi.mul_apply]; rw [hpow]; ring
  let d1 : ℝ → ℝ := fun t ↦ (Real.exp (Q t) * t ^ l) * ((t * Q' t + (l + 1)) * g t + t * g' t)
  have hev : deriv φ =ᶠ[𝓝 r] d1 :=
    Filter.mem_of_superset (Ioi_mem_nhds hr) fun t ht ↦ (h1 t ht).deriv
  have hd_pre : HasDerivAt (fun t ↦ Real.exp (Q t) * t ^ l)
      (Real.exp (Q r) * Q' r * r ^ l + Real.exp (Q r) * (l * r ^ (l - 1))) r :=
    (hQ r hr).exp.mul (Real.hasDerivAt_rpow_const (x := r) (p := l) (Or.inl hr.ne'))
  have hd_in : HasDerivAt (fun t ↦ (t * Q' t + (l + 1)) * g t + t * g' t)
      (((1 * Q' r + r * Q'' r) * g r + (r * Q' r + (l + 1)) * g' r) +
        (1 * g' r + r * g'' r)) r :=
    ((((hasDerivAt_id r).mul hQ').add_const (l + 1)).mul (hg r hr)).add
      ((hasDerivAt_id r).mul hg')
  have hpow1 : r ^ (l + 1) = r * r ^ l := by rw [Real.rpow_add hr, Real.rpow_one, mul_comm]
  have hpowm : r ^ (l - 1) = r ^ l / r := by rw [Real.rpow_sub hr, Real.rpow_one]
  refine ⟨(h1 r hr).deriv, ?_⟩
  have hd1 : deriv d1 r = _ := (hd_pre.mul hd_in).deriv
  rw [hev.deriv_eq, hd1]; dsimp only [φ]
  rw [hpow1, hpowm]; field_simp [hr.ne']; ring

/-! ### Section 3: Exactly Solvable Radial Coulomb Eigenfunctions (Eq. (20)) -/

/-- The `k`-th exactly solvable radial Coulomb eigenvalue `-(α ^ 2) / (4 * (k + l + 1) ^ 2)`. -/
def radialCoulombEnergy (α l : ℝ) (k : ℕ) : ℝ := -(α ^ 2) / (4 * ((k : ℝ) + l + 1) ^ 2)
theorem radialCoulombEnergy_def (α l : ℝ) :
    radialCoulombEnergy α l = fun k : ℕ ↦ -(α ^ 2) / (4 * ((k : ℝ) + l + 1) ^ 2) := by rfl
@[simp, grind =] theorem radialCoulombEnergy_apply (α l : ℝ) (k : ℕ) :
    radialCoulombEnergy α l k = -(α ^ 2) / (4 * ((k : ℝ) + l + 1) ^ 2) := by rfl

/-- Scale parameter `β = α / (k + l + 1)` for the `k`-th ES radial Coulomb state. -/
def radialCoulombBeta (α l : ℝ) (k : ℕ) : ℝ := α / ((k : ℝ) + l + 1)
theorem radialCoulombBeta_def (α l : ℝ) :
    radialCoulombBeta α l = fun k : ℕ ↦ α / ((k : ℝ) + l + 1) := by rfl
@[simp, grind =] theorem radialCoulombBeta_apply (α l : ℝ) (k : ℕ) :
    radialCoulombBeta α l k = α / ((k : ℝ) + l + 1) := by rfl

/-- The `k`-th ES radial Coulomb eigenfunction
`exp (-1/2 * β * r) * r^(l+1) * L_k^{(2l+1)}(β * r)`. -/
def radialCoulombEigenfun (α l : ℝ) (k : ℕ) (r : ℝ) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * radialCoulombBeta α l k * r) * r ^ (l + 1) *
    (genLaguerre ℝ (2 * l + 1) k).eval (radialCoulombBeta α l k * r)
theorem radialCoulombEigenfun_def (α l : ℝ) (k : ℕ) :
    radialCoulombEigenfun α l k = fun r ↦
      Real.exp (-(1 / 2 : ℝ) * radialCoulombBeta α l k * r) * r ^ (l + 1) *
        (genLaguerre ℝ (2 * l + 1) k).eval (radialCoulombBeta α l k * r) := by rfl
@[simp, grind =] theorem radialCoulombEigenfun_apply (α l : ℝ) (k : ℕ) (r : ℝ) :
    radialCoulombEigenfun α l k r =
      Real.exp (-(1 / 2 : ℝ) * radialCoulombBeta α l k * r) * r ^ (l + 1) *
        (genLaguerre ℝ (2 * l + 1) k).eval (radialCoulombBeta α l k * r) := by rfl

/-- Smoothness (`C^2`) of `radialCoulombEigenfun α l k` on `(0, ∞)`. -/
theorem contDiffOn_radialCoulombEigenfun (α l : ℝ) (k : ℕ) :
    ContDiffOn ℝ 2 (radialCoulombEigenfun α l k) (Ioi 0) := by
  let β := radialCoulombBeta α l k
  have hexp : ContDiff ℝ 2 (fun r : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * β * r)) :=
    (contDiff_const.mul contDiff_id).exp
  have hrpow : ContDiffOn ℝ 2 (fun r : ℝ ↦ r ^ (l + 1)) (Ioi 0) :=
    contDiffOn_id.rpow_const_of_ne fun _ hr ↦ ne_of_gt hr
  have hpoly : ContDiff ℝ 2 (fun r : ℝ ↦ (genLaguerre ℝ (2 * l + 1) k).eval (β * r)) :=
    (contDiff_poly_eval _).comp (contDiff_const.mul contDiff_id)
  exact (hexp.contDiffOn.mul hrpow).mul hpoly.contDiffOn

/-- **ES Radial Coulomb Eigenvalue Equation**: for `0 < α`, `-1 < l`, and `r > 0`,
`radialCoulombHam α l (radialCoulombEigenfun α l k) r = radialCoulombEnergy α l k * ...`. -/
theorem radialCoulombHam_radialCoulombEigenfun {α l : ℝ} (hα : 0 < α) (hl : -1 < l) (k : ℕ)
    {r : ℝ} (hr : 0 < r) :
    radialCoulombHam α l (radialCoulombEigenfun α l k) r =
      radialCoulombEnergy α l k * radialCoulombEigenfun α l k r := by
  set β := radialCoulombBeta α l k; set L := genLaguerre ℝ (2 * l + 1) k
  let Q : ℝ → ℝ := fun t ↦ -(1 / 2 : ℝ) * β * t
  let Q' : ℝ → ℝ := fun _ ↦ -(1 / 2 : ℝ) * β; let Q'' : ℝ → ℝ := fun _ ↦ 0
  let g : ℝ → ℝ := fun t ↦ L.eval (β * t)
  let g' : ℝ → ℝ := fun t ↦ β * L.derivative.eval (β * t)
  let g'' : ℝ → ℝ := fun t ↦ β ^ 2 * L.derivative.derivative.eval (β * t)
  have hQ : ∀ t > 0, HasDerivAt Q (Q' t) t := fun t _ ↦ by
    simpa [Q, Q'] using (hasDerivAt_id t).const_mul (-(1 / 2 : ℝ) * β)
  have hg : ∀ t > 0, HasDerivAt g (g' t) t := fun t _ ↦
    ((L.hasDerivAt (β * t)).comp t (by simpa using (hasDerivAt_id t).const_mul β)).congr_deriv
      (by dsimp [g']; ring)
  have hg' : HasDerivAt g' (g'' r) r :=
    (((L.derivative.hasDerivAt (β * r)).comp r
      (by simpa using (hasDerivAt_id r).const_mul β)).const_mul β).congr_deriv
      (by dsimp [g'']; ring)
  have hsd := (secondDeriv_exp_mul_rpow_mul (l := l) (Q'' := Q'') (g'' := g'') hr hQ
    (hasDerivAt_const r (-(1 / 2 : ℝ) * β)) hg hg').2
  change -deriv (deriv (radialCoulombEigenfun α l k)) r +
    (l * (l + 1) / r ^ 2) * radialCoulombEigenfun α l k r = _ at hsd
  have hode := congrArg (eval (β * r)) (genLaguerre_ode ℝ (2 * l + 1) k)
  simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_zero] at hode
  have hk_pos : 0 < (k : ℝ) + l + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hβ : α = ((k : ℝ) + l + 1) * β := by
    dsimp only [β]; rw [radialCoulombBeta_apply]; field_simp [hk_pos.ne']
  rw [radialCoulombHam_apply, radialCoulombPotential_apply,
    show -deriv (deriv (radialCoulombEigenfun α l k)) r +
        (-α / r + l * (l + 1) / r ^ 2) * radialCoulombEigenfun α l k r =
      (-deriv (deriv (radialCoulombEigenfun α l k)) r +
        l * (l + 1) / r ^ 2 * radialCoulombEigenfun α l k r) +
      (-α / r) * radialCoulombEigenfun α l k r by ring, hsd]
  dsimp only [Q, Q', Q'', g, g', g'']
  have hE : radialCoulombEnergy α l k = -(1 / 4 : ℝ) * β ^ 2 := by
    rw [radialCoulombEnergy_apply, hβ]; field_simp [hk_pos.ne']
  rw [show genLaguerre ℝ (2 * l + 1) k = L from rfl] at hode
  rw [radialCoulombEigenfun_apply, hE,
    show radialCoulombBeta α l k = β from rfl,
    show genLaguerre ℝ (2 * l + 1) k = L from rfl,
    show r ^ (l + 1) = r * r ^ l by rw [Real.rpow_add hr, Real.rpow_one, mul_comm],
    show -α / r * (Real.exp (-(1 / 2 : ℝ) * β * r) * (r * r ^ l) * L.eval (β * r)) =
      -(((k : ℝ) + l + 1) * β) * Real.exp (-(1 / 2 : ℝ) * β * r) * r ^ l * L.eval (β * r) by
        rw [hβ]; field_simp [hr.ne']]
  linear_combination -Real.exp (-(1 / 2 : ℝ) * β * r) * r ^ l * β * hode

/-- Square-integrability of `radialCoulombEigenfun α l k` on `(0, ∞)` for `0 < α` and `-1 < l`. -/
theorem integrableOn_radialCoulombEigenfun_sq {α l : ℝ} (hα : 0 < α) (hl : -1 < l) (k : ℕ) :
    IntegrableOn (fun r ↦ (radialCoulombEigenfun α l k r) ^ 2) (Ioi 0) := by
  set β := radialCoulombBeta α l k; set P := (genLaguerre ℝ (2 * l + 1) k) ^ 2
  have hβ : 0 < β := div_pos hα (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have heq : EqOn (fun r ↦ (radialCoulombEigenfun α l k r) ^ 2)
      (fun r ↦ ∑ j ∈ Finset.range (P.natDegree + 1),
        (P.coeff j * β ^ j) * (r ^ (2 * l + 2 + (j : ℝ)) * Real.exp (-β * r ^ (1 : ℝ))))
      (Ioi 0) := by
    intro r hr; dsimp only
    rw [radialCoulombEigenfun_apply, mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.rpow_natCast,
      ← Real.rpow_mul hr.le, ← eval_pow, show P = (genLaguerre ℝ (2 * l + 1) k) ^ 2 from rfl,
      P.eval_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.rpow_add hr, Real.rpow_natCast, Real.rpow_one, mul_pow]
    dsimp only [β, P]; ring
  refine IntegrableOn.congr_fun ?_ heq.symm measurableSet_Ioi
  refine integrable_finsetSum _ fun j _ ↦ ?_
  exact (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1)
    (by linarith [Nat.cast_nonneg (α := ℝ) j]) one_pos hβ).const_mul _

/-! ### Section 4: QES Radial Coulomb Operator, Spectrum, and Nodal Ordering (Eqs. (21)–(22)) -/

/-- The fixed QES radial Coulomb energy `E^{(n)}_{a,b,l} = a * (2n + 2l + 3) - b^2`. -/
def radialQESCoulombEnergy (a b l : ℝ) (n : ℕ) : ℝ := a * (2 * (n : ℝ) + 2 * l + 3) - b ^ 2
theorem radialQESCoulombEnergy_def (a b l : ℝ) :
    radialQESCoulombEnergy a b l = fun n : ℕ ↦ a * (2 * (n : ℝ) + 2 * l + 3) - b ^ 2 := by rfl
@[simp, grind =] theorem radialQESCoulombEnergy_apply (a b l : ℝ) (n : ℕ) :
    radialQESCoulombEnergy a b l n = a * (2 * (n : ℝ) + 2 * l + 3) - b ^ 2 := by rfl

/-- The QES radial Coulomb polynomial-ansatz wavefunction
`exp (-1/2 * a * r^2 - b * r) * r^(l+1) * p(r)`. -/
def radialQESCoulombAnsatz (a b l : ℝ) (p : ℝ[X]) (r : ℝ) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * a * r ^ 2 - b * r) * r ^ (l + 1) * p.eval r
theorem radialQESCoulombAnsatz_def (a b l : ℝ) (p : ℝ[X]) :
    radialQESCoulombAnsatz a b l p =
      fun r ↦ Real.exp (-(1 / 2 : ℝ) * a * r ^ 2 - b * r) * r ^ (l + 1) * p.eval r := by rfl
@[simp, grind =] theorem radialQESCoulombAnsatz_apply (a b l : ℝ) (p : ℝ[X]) (r : ℝ) :
    radialQESCoulombAnsatz a b l p r =
      Real.exp (-(1 / 2 : ℝ) * a * r ^ 2 - b * r) * r ^ (l + 1) * p.eval r := by rfl

/-- General radial ansatz `exp (-1/2 * a * r^2 - b * r) * r^(l+1) * f(r)` for arbitrary
`f : ℝ → ℝ`. -/
def radialQESCoulombAnsatzFun (a b l : ℝ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * a * r ^ 2 - b * r) * r ^ (l + 1) * f r
theorem radialQESCoulombAnsatzFun_def (a b l : ℝ) (f : ℝ → ℝ) :
    radialQESCoulombAnsatzFun a b l f =
      fun r ↦ Real.exp (-(1 / 2 : ℝ) * a * r ^ 2 - b * r) * r ^ (l + 1) * f r := by rfl
@[simp, grind =] theorem radialQESCoulombAnsatzFun_apply (a b l : ℝ) (f : ℝ → ℝ) (r : ℝ) :
    radialQESCoulombAnsatzFun a b l f r =
      Real.exp (-(1 / 2 : ℝ) * a * r ^ 2 - b * r) * r ^ (l + 1) * f r := by rfl

/-- The `n`-th QES radial Coulomb polynomial differential operator on `ℝ[X]`. -/
def radialQESCoulombPolyOp (a b l : ℝ) (n : ℕ) : ℝ[X] →ₗ[ℝ] ℝ[X] where
  toFun p := -X * p.derivative.derivative +
    (2 * C a * X ^ 2 + 2 * C b * X - C (2 * l + 2)) * p.derivative -
    2 * C ((n : ℝ) * a) * X * p
  map_add' p q := by simp only [derivative_add]; ring
  map_smul' c p := by simp only [smul_eq_C_mul, derivative_C_mul, RingHom.id_apply]; ring
theorem radialQESCoulombPolyOp_def (a b l : ℝ) (n : ℕ) :
    (radialQESCoulombPolyOp a b l n : ℝ[X] → ℝ[X]) = fun p ↦ -X * p.derivative.derivative +
      (2 * C a * X ^ 2 + 2 * C b * X - C (2 * l + 2)) * p.derivative -
      2 * C ((n : ℝ) * a) * X * p := by rfl
@[simp, grind =] theorem radialQESCoulombPolyOp_apply (a b l : ℝ) (n : ℕ) (p : ℝ[X]) :
    radialQESCoulombPolyOp a b l n p = -X * p.derivative.derivative +
      (2 * C a * X ^ 2 + 2 * C b * X - C (2 * l + 2)) * p.derivative -
      2 * C ((n : ℝ) * a) * X * p := by rfl

/-- Smoothness (`C^2`) of `radialQESCoulombAnsatz a b l p` on `(0, ∞)`. -/
theorem contDiffOn_radialQESCoulombAnsatz (a b l : ℝ) (p : ℝ[X]) :
    ContDiffOn ℝ 2 (radialQESCoulombAnsatz a b l p) (Ioi 0) := by
  have hexp : ContDiff ℝ 2 (fun r : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * a * r ^ 2 - b * r)) :=
    (((contDiff_const.mul (contDiff_id.pow 2)).sub (contDiff_const.mul contDiff_id)).exp)
  have hrpow : ContDiffOn ℝ 2 (fun r : ℝ ↦ r ^ (l + 1)) (Ioi 0) :=
    contDiffOn_id.rpow_const_of_ne fun _ hr ↦ ne_of_gt hr
  exact (hexp.contDiffOn.mul hrpow).mul (contDiff_poly_eval p).contDiffOn

/-- **Gauge transformation for QES radial Coulomb**: reduces the radial Schrödinger equation on
`(0, ∞)` to the polynomial eigenvalue problem `radialQESCoulombPolyOp a b l n p = C αk * p`. -/
theorem radialQESCoulombHam_radialQESCoulombAnsatz (a b l αk : ℝ) (n : ℕ) (p : ℝ[X])
    {r : ℝ} (hr : 0 < r) :
    radialQESCoulombHam a b l αk (radialQESCoulombAnsatz a b l p) r -
        radialQESCoulombEnergy a b l n * radialQESCoulombAnsatz a b l p r =
      Real.exp (-(1 / 2 : ℝ) * a * r ^ 2 - b * r) * r ^ l *
        ((radialQESCoulombPolyOp a b l n p - C αk * p).eval r) := by
  let Q : ℝ → ℝ := fun t ↦ -(1 / 2 : ℝ) * a * t ^ 2 - b * t
  let Q' : ℝ → ℝ := fun t ↦ -a * t - b; let Q'' : ℝ → ℝ := fun _ ↦ -a
  let g : ℝ → ℝ := fun t ↦ p.eval t; let g' : ℝ → ℝ := fun t ↦ p.derivative.eval t
  let g'' : ℝ → ℝ := fun t ↦ p.derivative.derivative.eval t
  have hQ : ∀ t > 0, HasDerivAt Q (Q' t) t := fun t _ ↦
    (((hasDerivAt_pow 2 t).const_mul (-(1 / 2 : ℝ) * a)).sub
      ((hasDerivAt_id t).const_mul b)).congr_deriv (by dsimp [Q']; ring)
  have hQ' : HasDerivAt Q' (Q'' r) r :=
    ((hasDerivAt_id r).const_mul (-a)).sub_const b |>.congr_deriv (by dsimp [Q'']; ring)
  have hsd := (secondDeriv_exp_mul_rpow_mul (l := l) (g := g) (g' := g') (g'' := g'')
    hr hQ hQ' (fun t _ ↦ p.hasDerivAt t) (p.derivative.hasDerivAt r)).2
  change -deriv (deriv (radialQESCoulombAnsatz a b l p)) r +
    (l * (l + 1) / r ^ 2) * radialQESCoulombAnsatz a b l p r = _ at hsd
  rw [radialQESCoulombHam_apply, radialQESCoulombPotential_apply,
    show -deriv (deriv (radialQESCoulombAnsatz a b l p)) r +
        (a ^ 2 * r ^ 2 + 2 * a * b * r - (b * (2 * l + 2) + αk) / r + l * (l + 1) / r ^ 2) *
          radialQESCoulombAnsatz a b l p r =
      (-deriv (deriv (radialQESCoulombAnsatz a b l p)) r +
        l * (l + 1) / r ^ 2 * radialQESCoulombAnsatz a b l p r) +
      (a ^ 2 * r ^ 2 + 2 * a * b * r - (b * (2 * l + 2) + αk) / r) *
        radialQESCoulombAnsatz a b l p r by ring, hsd]
  dsimp only [Q, Q', Q'', g, g', g'']
  rw [radialQESCoulombAnsatz_apply, radialQESCoulombEnergy_apply, radialQESCoulombPolyOp_apply]
  simp only [eval_sub, eval_add, eval_mul, eval_neg, eval_X, eval_pow, eval_C, eval_ofNat]
  have hpow : r ^ (l + 1) = r * r ^ l := by rw [Real.rpow_add hr, Real.rpow_one, mul_comm]
  rw [hpow]; field_simp [hr.ne']; ring

/-- Tridiagonal matrix action of `radialQESCoulombPolyOp a b l n` on `X ^ j`. -/
theorem radialQESCoulombPolyOp_monomial (a b l : ℝ) (n j : ℕ) :
    radialQESCoulombPolyOp a b l n (X ^ j) =
      C (2 * a * ((j : ℝ) - n)) * X ^ (j + 1) + C (2 * b * (j : ℝ)) * X ^ j +
        C (-(j : ℝ) * ((j : ℝ) + 2 * l + 1)) * X ^ (j - 1) := by
  rw [radialQESCoulombPolyOp_apply]
  rcases j with _ | _ | m
  · simp [map_neg, map_mul, map_natCast, map_ofNat]; ring
  · simp [map_sub, map_add, map_mul, map_neg, map_natCast, map_ofNat]; ring
  · rw [derivative_X_pow, derivative_C_mul, derivative_X_pow]
    simp only [Nat.add_sub_cancel, show m + 2 + 1 = m + 3 by omega,
      show m + 2 - 1 = m + 1 by omega, pow_add, map_add, map_sub, map_mul, map_neg,
      map_natCast, map_ofNat, map_one, Nat.cast_add]
    ring

private lemma radialQESCoulombHam_of_polyOp (a b l αk : ℝ) (n : ℕ) (p : ℝ[X])
    (hp : radialQESCoulombPolyOp a b l n p = C αk * p) {r : ℝ} (hr : 0 < r) :
    radialQESCoulombHam a b l αk (radialQESCoulombAnsatz a b l p) r =
      radialQESCoulombEnergy a b l n * radialQESCoulombAnsatz a b l p r := by
  have h := radialQESCoulombHam_radialQESCoulombAnsatz a b l αk n p hr
  rw [hp, sub_self, eval_zero, mul_zero] at h; exact eq_of_sub_eq_zero h

private lemma radialQESCoulombHam_ode_sub (a b l αk E : ℝ) (φ : ℝ → ℝ) {r : ℝ}
    (h : radialQESCoulombHam a b l αk φ r = E * φ r) :
    -deriv (deriv φ) r + (radialQESCoulombPotential a b l αk r - E) * φ r = 0 := by
  rw [radialQESCoulombHam_apply] at h; linear_combination h

private lemma radialQESCoulomb_wronskian_eq (a b l : ℝ) {f g : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableAt ℝ f r) (hg : DifferentiableAt ℝ g r) :
    deriv (radialQESCoulombAnsatzFun a b l f) r * radialQESCoulombAnsatzFun a b l g r -
        radialQESCoulombAnsatzFun a b l f r * deriv (radialQESCoulombAnsatzFun a b l g) r =
      Real.exp (-a * r ^ 2 - 2 * b * r) * r ^ (2 * l + 2) *
        (deriv f r * g r - f r * deriv g r) := by
  let pre : ℝ → ℝ := fun t ↦ Real.exp (-(1 / 2 : ℝ) * a * t ^ 2 - b * t) * t ^ (l + 1)
  have hpre : DifferentiableAt ℝ pre r :=
    ((((differentiableAt_id.pow 2).const_mul (-(1 / 2 : ℝ) * a)).sub
      (differentiableAt_id.const_mul b)).exp).mul
      (differentiableAt_id.rpow_const (Or.inl hr.ne'))
  have hf_eq : radialQESCoulombAnsatzFun a b l f = pre * f := rfl
  have hg_eq : radialQESCoulombAnsatzFun a b l g = pre * g := rfl
  rw [hf_eq, hg_eq, (hpre.hasDerivAt.mul hf.hasDerivAt).deriv,
    (hpre.hasDerivAt.mul hg.hasDerivAt).deriv]
  have hsq : pre r ^ 2 = Real.exp (-a * r ^ 2 - 2 * b * r) * r ^ (2 * l + 2) := by
    dsimp [pre]
    rw [mul_pow, ← Real.exp_nat_mul, show (r ^ (l + 1)) ^ 2 = r ^ (2 * l + 2) from by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]; congr 1; ring]
    congr 2; ring
  dsimp only [Pi.mul_apply]; rw [← hsq]; ring

private lemma tendsto_exp_mul_rpow_nhdsGT_zero (a b : ℝ) {l : ℝ} (hl : -1 < l) :
    Tendsto (fun r : ℝ ↦ Real.exp (-a * r ^ 2 - 2 * b * r) * r ^ (2 * l + 2)) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun r : ℝ ↦ Real.exp (-a * r ^ 2 - 2 * b * r)) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous fun r : ℝ ↦ Real.exp (-a * r ^ 2 - 2 * b * r) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun r : ℝ ↦ r ^ (2 * l + 2)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun r : ℝ ↦ r ^ (2 * l + 2)) 0 :=
      continuousAt_id.rpow_const (Or.inr (by linarith))
    simpa [Real.zero_rpow (by linarith : 2 * l + 2 ≠ 0)] using
      hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simpa using h1.mul h2

private lemma radialQESCoulomb_wronskian_poly_nhdsGT_zero (a b : ℝ) {l : ℝ} (hl : -1 < l)
    (p q : ℝ[X]) :
    Tendsto (fun r ↦ deriv (radialQESCoulombAnsatz a b l p) r *
        radialQESCoulombAnsatz a b l q r -
      radialQESCoulombAnsatz a b l p r * deriv (radialQESCoulombAnsatz a b l q) r)
      (𝓝[>] 0) (𝓝 0) := by
  have hev : (fun r ↦ deriv (radialQESCoulombAnsatz a b l p) r *
        radialQESCoulombAnsatz a b l q r -
      radialQESCoulombAnsatz a b l p r * deriv (radialQESCoulombAnsatz a b l q) r) =ᶠ[𝓝[>] 0]
      fun r ↦ Real.exp (-a * r ^ 2 - 2 * b * r) * r ^ (2 * l + 2) *
        (p.derivative.eval r * q.eval r - p.eval r * q.derivative.eval r) := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    simpa only [radialQESCoulombAnsatzFun_def, radialQESCoulombAnsatz_def,
      (p.hasDerivAt r).deriv, (q.hasDerivAt r).deriv] using
      radialQESCoulomb_wronskian_eq a b l hr p.differentiableAt q.differentiableAt
  have hpoly : Tendsto (fun r : ℝ ↦ p.derivative.eval r * q.eval r -
      p.eval r * q.derivative.eval r) (𝓝[>] 0)
      (𝓝 (p.derivative.eval 0 * q.eval 0 - p.eval 0 * q.derivative.eval 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      (((contDiff_poly_eval p.derivative).continuous.mul (contDiff_poly_eval q).continuous).sub
        ((contDiff_poly_eval p).continuous.mul
          (contDiff_poly_eval q.derivative).continuous)).continuousAt.tendsto
  simpa using Tendsto.congr' hev.symm ((tendsto_exp_mul_rpow_nhdsGT_zero a b hl).mul hpoly)

private lemma radialQESCoulomb_wronskian_poly_atTop {a : ℝ} (ha : 0 < a) (b l : ℝ)
    (p q : ℝ[X]) :
    Tendsto (fun r ↦ deriv (radialQESCoulombAnsatz a b l p) r *
        radialQESCoulombAnsatz a b l q r -
      radialQESCoulombAnsatz a b l p r * deriv (radialQESCoulombAnsatz a b l q) r)
      atTop (𝓝 0) := by
  have hev : (fun r ↦ deriv (radialQESCoulombAnsatz a b l p) r *
        radialQESCoulombAnsatz a b l q r -
      radialQESCoulombAnsatz a b l p r * deriv (radialQESCoulombAnsatz a b l q) r) =ᶠ[atTop]
      fun r ↦ r ^ (2 * l + 2) * Real.exp (-a * r ^ 2 - 2 * b * r) *
        (p.derivative * q - p * q.derivative).eval r := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    simpa only [radialQESCoulombAnsatzFun_def, radialQESCoulombAnsatz_def,
      (p.hasDerivAt r).deriv, (q.hasDerivAt r).deriv, eval_sub, eval_mul,
      mul_comm (Real.exp _) (r ^ (2 * l + 2))] using
      radialQESCoulomb_wronskian_eq a b l hr p.differentiableAt q.differentiableAt
  exact Tendsto.congr' hev.symm (tendsto_rpow_mul_exp_neg_quad_poly_atTop (2 * l + 2) ha (2 * b)
    (p.derivative * q - p * q.derivative))

/-- **Existence, nodal order, `L²` integrability, and completeness of QES radial Coulomb
eigenstates** (Eqs. (21)–(22), with regularity `-1 < l` and repaired nodal order
`posRootsCount (p k) = n - k`). -/
theorem exists_radialQESCoulomb_eigenstates {a : ℝ} (ha : 0 < a) (b : ℝ) {l : ℝ}
    (hl : -1 < l) (n : ℕ) :
    ∃ (αseq : Fin (n + 1) → ℝ) (p : Fin (n + 1) → ℝ[X]),
      StrictAnti αseq ∧
      (∀ k, (p k).Monic ∧ (p k).natDegree = n ∧ (p k).eval 0 ≠ 0) ∧
      (∀ k, ∀ r > 0, radialQESCoulombHam a b l (αseq k)
        (radialQESCoulombAnsatz a b l (p k)) r =
          radialQESCoulombEnergy a b l n * radialQESCoulombAnsatz a b l (p k) r) ∧
      (∀ k : Fin (n + 1), posRootsCount (p k) = n - k.1) ∧
      (∀ k, IntegrableOn (fun r ↦ (radialQESCoulombAnsatz a b l (p k) r) ^ 2) (Ioi 0)) ∧
      (∀ αk : ℝ, ∀ q : ℝ[X], q ≠ 0 → q.natDegree ≤ n →
        radialQESCoulombPolyOp a b l n q = C αk * q → αk ∈ Set.range αseq) := by
  let sub : ℕ → ℝ := fun j ↦ 2 * a * ((j : ℝ) - n)
  let diag : ℕ → ℝ := fun j ↦ 2 * b * (j : ℝ)
  let sup : ℕ → ℝ := fun j ↦ -(j : ℝ) * ((j : ℝ) + 2 * l + 1)
  obtain ⟨lam, p, hlam, hp_monic, hp_eig, hcomp⟩ := exists_strictMono_monic_eigenvalues_polyOp
    (radialQESCoulombPolyOp a b l n) sub diag sup
    (fun j _ ↦ radialQESCoulombPolyOp_monomial a b l n j) (by simp [sub]) (by simp [sup])
    (fun j hj ↦ mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr (Nat.cast_lt.mpr hj)))
    (fun j _ ↦ by dsimp [sup]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j])
  let φ : Fin (n + 1) → ℝ → ℝ := fun k ↦ radialQESCoulombAnsatz a b l (p k)
  let V : Fin (n + 1) → ℝ → ℝ := fun k r ↦
    radialQESCoulombPotential a b l (lam k) r - radialQESCoulombEnergy a b l n
  let pre : Fin (n + 1) → ℝ → ℝ := fun _ r ↦
    Real.exp (-(1 / 2 : ℝ) * a * r ^ 2 - b * r) * r ^ (l + 1)
  have hnodal : ∀ k : Fin (n + 1), posRootsCount (p k) = k.1 :=
    nodal_count_eq_index_of_radial_family φ V pre p (fun _ _ _ ↦ rfl)
      (fun _ _ hr ↦ mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hr _))
      (fun k ↦ (hp_monic k).1.ne_zero)
      (fun k ↦ (posRootsCount_le_natDegree (p k)).trans_eq (hp_monic k).2.1)
      (fun k ↦ contDiffOn_radialQESCoulombAnsatz a b l (p k))
      (fun k r hr ↦ radialQESCoulombHam_ode_sub _ _ _ _ _ _
        (radialQESCoulombHam_of_polyOp a b l (lam k) n (p k) (hp_eig k) hr))
      (fun j k hjk r hr ↦ by
        simp only [V, radialQESCoulombPotential_apply]
        have : (b * (2 * l + 2) + lam j) / r < (b * (2 * l + 2) + lam k) / r :=
          div_lt_div_of_pos_right (by linarith [hlam hjk]) hr
        linarith)
      (fun j k _ ↦ radialQESCoulomb_wronskian_poly_nhdsGT_zero a b hl (p j) (p k))
      (fun j k _ ↦ radialQESCoulomb_wronskian_poly_atTop ha b l (p j) (p k))
  refine ⟨fun k ↦ lam k.rev, fun k ↦ p k.rev, fun _ _ hij ↦ hlam (Fin.rev_lt_rev.mpr hij),
    fun k ↦ hp_monic k.rev,
    fun k r hr ↦ radialQESCoulombHam_of_polyOp a b l _ n _ (hp_eig k.rev) hr,
    fun k ↦ by rw [hnodal k.rev, Fin.val_rev]; omega, fun k ↦ ?_,
    fun αk q hq0 hqd hqe ↦ ?_⟩
  · have heq : EqOn (fun r ↦ (radialQESCoulombAnsatz a b l (p k.rev) r) ^ 2)
        (fun r ↦ r ^ (2 * l + 2) * Real.exp (-a * r ^ 2 - 2 * b * r) * ((p k.rev) ^ 2).eval r)
        (Ioi 0) := by
      intro r hr; dsimp only
      rw [radialQESCoulombAnsatz_apply, mul_pow, mul_pow, ← Real.exp_nat_mul,
        show (r ^ (l + 1)) ^ 2 = r ^ (2 * l + 2) from by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]; congr 1; ring, eval_pow]
      congr 1; · rw [mul_comm]; congr 1; ring
    exact IntegrableOn.congr_fun
      (integrableOn_Ioi_rpow_mul_exp_neg_quad_poly (by linarith) ha (2 * b) ((p k.rev) ^ 2))
      heq.symm measurableSet_Ioi
  · obtain ⟨k, hk⟩ := hcomp αk q hq0 hqd hqe
    exact ⟨k.rev, by simpa only [Fin.rev_rev] using hk⟩

/-- **Ground-state minimality** (Wronskian boundary form): no state `radialQESCoulombAnsatzFun`
with right-continuous `f` nonvanishing at `0` and vanishing Wronskian at `0⁺` and `∞` can solve
`radialQESCoulombHam a b l α₀` at an energy `E' < radialQESCoulombEnergy a b l n` below a
zero-node polynomial eigenstate `(α₀, p₀)`. -/
theorem radialQESCoulomb_no_eigenvalue_below_ground_state (a b l : ℝ) (n : ℕ) {α₀ : ℝ}
    {p₀ : ℝ[X]} (hp₀_ne : p₀ ≠ 0) (hp₀_cnt : posRootsCount p₀ = 0)
    (hp₀_eig : ∀ r > 0, radialQESCoulombHam a b l α₀ (radialQESCoulombAnsatz a b l p₀) r =
      radialQESCoulombEnergy a b l n * radialQESCoulombAnsatz a b l p₀ r)
    {f : ℝ → ℝ} (hf_cont : ContinuousWithinAt f (Ici 0) 0) (hf0 : f 0 ≠ 0)
    (hcψ : ContDiffOn ℝ 2 (radialQESCoulombAnsatzFun a b l f) (Ioi 0)) {E' : ℝ}
    (hE' : E' < radialQESCoulombEnergy a b l n)
    (hodeψ : ∀ r > 0, radialQESCoulombHam a b l α₀ (radialQESCoulombAnsatzFun a b l f) r =
      E' * radialQESCoulombAnsatzFun a b l f r)
    (hW₀ : Tendsto (fun r ↦ deriv (radialQESCoulombAnsatzFun a b l f) r *
        radialQESCoulombAnsatz a b l p₀ r -
      radialQESCoulombAnsatzFun a b l f r * deriv (radialQESCoulombAnsatz a b l p₀) r)
      (𝓝[>] 0) (𝓝 0))
    (hWtop : Tendsto (fun r ↦ deriv (radialQESCoulombAnsatzFun a b l f) r *
        radialQESCoulombAnsatz a b l p₀ r -
      radialQESCoulombAnsatzFun a b l f r * deriv (radialQESCoulombAnsatz a b l p₀) r)
      atTop (𝓝 0)) : False := by
  let pre : ℝ → ℝ := fun r ↦ Real.exp (-(1 / 2 : ℝ) * a * r ^ 2 - b * r) * r ^ (l + 1)
  let V₀ : ℝ → ℝ := fun r ↦
    radialQESCoulombPotential a b l α₀ r - radialQESCoulombEnergy a b l n
  let V_ψ : ℝ → ℝ := fun r ↦ radialQESCoulombPotential a b l α₀ r - E'
  have hpre : ∀ r > 0, 0 < pre r := fun r hr ↦
    mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hr _)
  exact no_eigenvalue_below_ground_state_of_posRootsCount_zero (pre₀ := pre) (pre₁ := pre)
    (V₀ := V₀) (V_ψ := V_ψ) (fun _ _ ↦ rfl) hpre hp₀_ne hp₀_cnt (fun _ _ ↦ rfl) hpre hf_cont hf0
    (contDiffOn_radialQESCoulombAnsatz a b l p₀) hcψ
    (fun r hr ↦ radialQESCoulombHam_ode_sub _ _ _ _ _ _ (hp₀_eig r hr))
    (fun r hr ↦ radialQESCoulombHam_ode_sub _ _ _ _ _ _ (hodeψ r hr))
    (fun r _ ↦ by dsimp [V₀, V_ψ]; linarith) hW₀ hWtop

private lemma poly_norm_eventually_le (q : ℝ[X]) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r in atTop, |q.eval r| ≤ C * r ^ q.natDegree := by
  refine ⟨∑ j ∈ Finset.range (q.natDegree + 1), |q.coeff j|,
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  rw [q.eval_eq_sum_range, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
  rw [abs_mul, abs_pow, abs_of_nonneg (zero_le_one.trans hr)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (Nat.lt_succ_iff.mp
    (Finset.mem_range.mp hj))) (abs_nonneg _)

/-- **Ground-state minimality for regularity/growth-bounded states**: for `0 < a` and `-1 < l`,
if `f` is right-continuous and nonzero at `0` with bounded derivative near `0⁺` and polynomial
growth of `f` and `deriv f` at `∞`, no energy `E' < radialQESCoulombEnergy a b l n` occurs. -/
theorem radialQESCoulomb_no_eigenvalue_below_ground_state_of_growth {a : ℝ} (ha : 0 < a) (b : ℝ)
    {l : ℝ} (hl : -1 < l) (n : ℕ) {α₀ : ℝ} {p₀ : ℝ[X]} (hp₀_ne : p₀ ≠ 0)
    (hp₀_cnt : posRootsCount p₀ = 0)
    (hp₀_eig : ∀ r > 0, radialQESCoulombHam a b l α₀ (radialQESCoulombAnsatz a b l p₀) r =
      radialQESCoulombEnergy a b l n * radialQESCoulombAnsatz a b l p₀ r)
    {f : ℝ → ℝ} (hf_cont : ContinuousWithinAt f (Ici 0) 0) (hf0 : f 0 ≠ 0)
    (hcψ : ContDiffOn ℝ 2 (radialQESCoulombAnsatzFun a b l f) (Ioi 0))
    (hf_deriv0 : ∃ C δ, 0 < δ ∧ ∀ r ∈ Ioo (0 : ℝ) δ, |deriv f r| ≤ C)
    (hf_top : ∃ C : ℝ, ∃ N : ℕ, ∀ᶠ r in atTop, |f r| ≤ C * r ^ N ∧ |deriv f r| ≤ C * r ^ N)
    {E' : ℝ} (hE' : E' < radialQESCoulombEnergy a b l n)
    (hodeψ : ∀ r > 0, radialQESCoulombHam a b l α₀ (radialQESCoulombAnsatzFun a b l f) r =
      E' * radialQESCoulombAnsatzFun a b l f r) : False := by
  let pre : ℝ → ℝ := fun t ↦ Real.exp (-(1 / 2 : ℝ) * a * t ^ 2 - b * t) * t ^ (l + 1)
  have hf_diff : ∀ r > 0, DifferentiableAt ℝ f r := fun r hr ↦ by
    have hpre_ne : pre r ≠ 0 := (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hr _)).ne'
    have hpre_diff : DifferentiableAt ℝ pre r :=
      ((((differentiableAt_id.pow 2).const_mul (-(1 / 2 : ℝ) * a)).sub
        (differentiableAt_id.const_mul b)).exp).mul
        (differentiableAt_id.rpow_const (Or.inl hr.ne'))
    have hψ_diff : DifferentiableAt ℝ (radialQESCoulombAnsatzFun a b l f) r :=
      (hcψ.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioi.mem_nhds hr)
    refine (hψ_diff.div hpre_diff hpre_ne).congr_of_eventuallyEq
      (Filter.mem_of_superset (Ioi_mem_nhds hr) fun t (ht : 0 < t) ↦ ?_)
    have hpt : pre t ≠ 0 := (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos ht _)).ne'
    simp only [Set.mem_ofPred_eq, Pi.div_apply, pre, radialQESCoulombAnsatzFun_apply]
    field_simp [hpt]
  have hW_ev : ∀ r > 0, deriv (radialQESCoulombAnsatzFun a b l f) r *
        radialQESCoulombAnsatz a b l p₀ r -
      radialQESCoulombAnsatzFun a b l f r * deriv (radialQESCoulombAnsatz a b l p₀) r =
      Real.exp (-a * r ^ 2 - 2 * b * r) * r ^ (2 * l + 2) *
        (deriv f r * p₀.eval r - f r * p₀.derivative.eval r) := fun r hr ↦ by
    have hp_eq : radialQESCoulombAnsatz a b l p₀ = radialQESCoulombAnsatzFun a b l p₀.eval := rfl
    rw [hp_eq]
    simpa only [(p₀.hasDerivAt r).deriv] using
      radialQESCoulomb_wronskian_eq a b l hr (hf_diff r hr) p₀.differentiableAt
  have hW₀ : Tendsto (fun r ↦ deriv (radialQESCoulombAnsatzFun a b l f) r *
        radialQESCoulombAnsatz a b l p₀ r -
      radialQESCoulombAnsatzFun a b l f r * deriv (radialQESCoulombAnsatz a b l p₀) r)
      (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨C₀, δ, hδ0, hδ⟩ := hf_deriv0
    have hC₀ : 0 ≤ C₀ := (abs_nonneg _).trans (hδ (δ / 2) ⟨half_pos hδ0, half_lt_self hδ0⟩)
    let K₀ := C₀ * (|p₀.eval 0| + 1) + (|f 0| + 1) * (|p₀.derivative.eval 0| + 1)
    have hfr := (hf_cont.tendsto.mono_left
      (nhdsWithin_mono 0 Ioi_subset_Ici_self)).abs.eventually (gt_mem_nhds (lt_add_one |f 0|))
    have hpr : ∀ᶠ r in 𝓝[>] (0 : ℝ), |p₀.eval r| < |p₀.eval 0| + 1 :=
      (((contDiff_poly_eval p₀).continuous.tendsto 0).mono_left
        nhdsWithin_le_nhds).abs.eventually (gt_mem_nhds (lt_add_one _))
    have hpdr : ∀ᶠ r in 𝓝[>] (0 : ℝ), |p₀.derivative.eval r| < |p₀.derivative.eval 0| + 1 :=
      (((contDiff_poly_eval p₀.derivative).continuous.tendsto 0).mono_left
        nhdsWithin_le_nhds).abs.eventually (gt_mem_nhds (lt_add_one _))
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (by simpa only [mul_zero] using
        (tendsto_exp_mul_rpow_nhdsGT_zero a b hl).const_mul K₀)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [Ioo_mem_nhdsGT hδ0, hfr, hpr, hpdr] with r hrδ hf_lt hp_lt hpd_lt
    rw [hW_ev r hrδ.1, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos (Real.rpow_pos_of_pos hrδ.1 _)]
    have hlin : |deriv f r * p₀.eval r - f r * p₀.derivative.eval r| ≤ K₀ :=
      ((abs_sub _ _).trans (by rw [abs_mul, abs_mul])).trans <| add_le_add
        (mul_le_mul (hδ r hrδ) hp_lt.le (abs_nonneg _) hC₀)
        (mul_le_mul hf_lt.le hpd_lt.le (abs_nonneg _) (by positivity))
    simpa [K₀, mul_comm K₀] using mul_le_mul_of_nonneg_left hlin
      (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hrδ.1.le _))
  have hWtop : Tendsto (fun r ↦ deriv (radialQESCoulombAnsatzFun a b l f) r *
        radialQESCoulombAnsatz a b l p₀ r -
      radialQESCoulombAnsatzFun a b l f r * deriv (radialQESCoulombAnsatz a b l p₀) r)
      atTop (𝓝 0) := by
    obtain ⟨C₁, N, htop⟩ := hf_top; obtain ⟨Cp, hCp, hp_ev⟩ := poly_norm_eventually_le p₀
    obtain ⟨Cpd, hCpd, hpd_ev⟩ := poly_norm_eventually_le p₀.derivative
    let K₁ : ℝ := max C₁ 0 * (Cp + Cpd)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (by simpa only [mul_zero] using (tendsto_rpow_mul_exp_neg_quad_atTop
        (2 * l + 2 + (N + p₀.natDegree : ℝ)) ha (2 * b)).const_mul K₁)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (1 : ℝ), htop, hp_ev,
      hpd_ev] with r hr hr1 ⟨hfr, hdfr⟩ hpr hpdr
    have hC₁ : 0 ≤ C₁ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hfr) (pow_pos hr N)
    rw [hW_ev r hr, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos (Real.rpow_pos_of_pos hr _)]
    have hpow_d : r ^ p₀.derivative.natDegree ≤ r ^ p₀.natDegree :=
      pow_le_pow_right₀ hr1 ((natDegree_derivative_le (p := p₀)).trans (Nat.sub_le _ _))
    have hlin : |deriv f r * p₀.eval r - f r * p₀.derivative.eval r| ≤
        K₁ * r ^ (N + p₀.natDegree) := by
      have h1 := add_le_add (mul_le_mul hdfr hpr (abs_nonneg _) (by positivity))
        (mul_le_mul hfr hpdr (abs_nonneg _) (by positivity))
      have h2 := add_le_add (le_refl (C₁ * r ^ N * (Cp * r ^ p₀.natDegree)))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_d hCpd)
          (mul_nonneg hC₁ (pow_nonneg hr.le N)))
      exact ((abs_sub _ _).trans (by rw [abs_mul, abs_mul])).trans
        ((h1.trans h2).trans_eq (by dsimp [K₁]; rw [max_eq_left hC₁, pow_add]; ring))
    have hrpow : r ^ (2 * l + 2) * r ^ (N + p₀.natDegree) =
        r ^ (2 * l + 2 + (N + p₀.natDegree : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hr, Nat.cast_add]
    calc Real.exp (-a * r ^ 2 - 2 * b * r) * r ^ (2 * l + 2) *
          |deriv f r * p₀.eval r - f r * p₀.derivative.eval r|
        ≤ Real.exp (-a * r ^ 2 - 2 * b * r) * r ^ (2 * l + 2) * (K₁ * r ^ (N + p₀.natDegree)) :=
          mul_le_mul_of_nonneg_left hlin (by positivity)
      _ = K₁ * (r ^ (2 * l + 2 + (N + p₀.natDegree : ℝ)) * Real.exp (-a * r ^ 2 - 2 * b * r)) := by
          rw [← hrpow]; ring
  exact radialQESCoulomb_no_eigenvalue_below_ground_state a b l n hp₀_ne hp₀_cnt hp₀_eig
    hf_cont hf0 hcψ hE' hodeψ hW₀ hWtop

/-- **Ground-state minimality for polynomial-ansatz states**: for `0 < a` and `-1 < l`, no
polynomial `q : ℝ[X]` with `q.eval 0 ≠ 0` can yield an eigenstate `radialQESCoulombAnsatz a b l q`
of `radialQESCoulombHam a b l α₀` at energy `E' < radialQESCoulombEnergy a b l n`. -/
theorem radialQESCoulomb_no_poly_eigenvalue_below_ground_state {a : ℝ} (ha : 0 < a) (b : ℝ)
    {l : ℝ} (hl : -1 < l) (n : ℕ) {α₀ : ℝ} {p₀ : ℝ[X]} (hp₀_ne : p₀ ≠ 0)
    (hp₀_cnt : posRootsCount p₀ = 0)
    (hp₀_eig : ∀ r > 0, radialQESCoulombHam a b l α₀ (radialQESCoulombAnsatz a b l p₀) r =
      radialQESCoulombEnergy a b l n * radialQESCoulombAnsatz a b l p₀ r)
    {q : ℝ[X]} (hq0 : q.eval 0 ≠ 0) {E' : ℝ} (hE' : E' < radialQESCoulombEnergy a b l n)
    (hodeq : ∀ r > 0, radialQESCoulombHam a b l α₀ (radialQESCoulombAnsatz a b l q) r =
      E' * radialQESCoulombAnsatz a b l q r) : False :=
  radialQESCoulomb_no_eigenvalue_below_ground_state a b l n hp₀_ne hp₀_cnt hp₀_eig
    (contDiff_poly_eval q).continuous.continuousWithinAt hq0
    (contDiffOn_radialQESCoulombAnsatz a b l q) hE' hodeq
    (radialQESCoulomb_wronskian_poly_nhdsGT_zero a b hl q p₀)
    (radialQESCoulomb_wronskian_poly_atTop ha b l q p₀)

/-! ### Section 5: Explicit `n = 0` and `n = 1` QES Radial Coulomb Cases -/

/-- Explicit `n = 0` polynomial eigenvalue identity (`α₀ = 0`, `p = 1`). -/
theorem radialQESCoulombPolyOp_zero_one (a b l : ℝ) :
    radialQESCoulombPolyOp a b l 0 1 = C 0 * 1 := by simp [radialQESCoulombPolyOp_apply]

/-- Explicit `n = 0` Hamiltonian eigenvalue equation (`α₀ = 0`, `p = 1`). -/
theorem radialQESCoulombHam_zero_one (a b l : ℝ) {r : ℝ} (hr : 0 < r) :
    radialQESCoulombHam a b l 0 (radialQESCoulombAnsatz a b l 1) r =
      radialQESCoulombEnergy a b l 0 * radialQESCoulombAnsatz a b l 1 r :=
  radialQESCoulombHam_of_polyOp a b l 0 0 1 (radialQESCoulombPolyOp_zero_one a b l) hr

private lemma radialQESCoulombPolyOp_one_linear (a b l α c : ℝ) (h1 : α = 2 * b - c)
    (h2 : α * c = -(2 * a * (2 * l + 2))) :
    radialQESCoulombPolyOp a b l 1 (2 * C a * X + C c) = C α * (2 * C a * X + C c) := by
  rw [radialQESCoulombPolyOp_apply]
  have hd1 : (2 * C a * X + C c).derivative = 2 * C a := by
    simp only [derivative_add, derivative_mul, derivative_C, derivative_X, add_zero, mul_one]
    norm_num
  have hd2 : (2 * C a * X + C c).derivative.derivative = 0 := by rw [hd1]; simp
  rw [hd2, hd1, mul_zero, zero_add, Nat.cast_one, one_mul]
  have hc1 : C α = 2 * C b - C c := by rw [h1, map_sub, map_mul, map_ofNat]
  have hc2 : C α * C c = -(C (2 * l + 2) * (2 * C a)) := by
    rw [← map_mul, h2]; simp only [map_neg, map_add, map_mul, map_ofNat]; ring
  rw [mul_add (C α), hc2, hc1]; ring

/-- Explicit `n = 1` upper coupling eigenvalue `α₊ = b + √(b² + 2a(2l+2))` paired with
`2a X + b - √(b² + 2a(2l+2))` (the excited `1`-node polynomial when `0 < a` and `-1 < l`). -/
theorem radialQESCoulombPolyOp_one_plus (a b l : ℝ) (hΔ : 0 ≤ b ^ 2 + 2 * a * (2 * l + 2)) :
    let s := Real.sqrt (b ^ 2 + 2 * a * (2 * l + 2));
    radialQESCoulombPolyOp a b l 1 (2 * C a * X + C (b - s)) =
      C (b + s) * (2 * C a * X + C (b - s)) :=
  radialQESCoulombPolyOp_one_linear a b l _ _ (by ring)
    (by rw [← sq_sub_sq, Real.sq_sqrt hΔ]; ring)

/-- Explicit `n = 1` lower coupling eigenvalue `α₋ = b - √(b² + 2a(2l+2))` paired with
`2a X + b + √(b² + 2a(2l+2))` (the nodeless ground-state polynomial when `0 < a` and `-1 < l`). -/
theorem radialQESCoulombPolyOp_one_minus (a b l : ℝ) (hΔ : 0 ≤ b ^ 2 + 2 * a * (2 * l + 2)) :
    let s := Real.sqrt (b ^ 2 + 2 * a * (2 * l + 2));
    radialQESCoulombPolyOp a b l 1 (2 * C a * X + C (b + s)) =
      C (b - s) * (2 * C a * X + C (b + s)) :=
  radialQESCoulombPolyOp_one_linear a b l _ _ (by ring)
    (by rw [mul_comm (b - _), ← sq_sub_sq, Real.sq_sqrt hΔ]; ring)

/-- Explicit `n = 1` Hamiltonian eigenvalue equation for the upper coupling
`α₊ = b + √(b² + 2a(2l+2))` and `2a X + b - √(b² + 2a(2l+2))`. -/
theorem radialQESCoulombHam_one_plus (a b l : ℝ) (hΔ : 0 ≤ b ^ 2 + 2 * a * (2 * l + 2))
    {r : ℝ} (hr : 0 < r) :
    let s := Real.sqrt (b ^ 2 + 2 * a * (2 * l + 2));
    radialQESCoulombHam a b l (b + s) (radialQESCoulombAnsatz a b l (2 * C a * X + C (b - s))) r =
      radialQESCoulombEnergy a b l 1 *
        radialQESCoulombAnsatz a b l (2 * C a * X + C (b - s)) r :=
  radialQESCoulombHam_of_polyOp a b l _ 1 _ (radialQESCoulombPolyOp_one_plus a b l hΔ) hr

/-- Explicit `n = 1` Hamiltonian eigenvalue equation for the lower coupling
`α₋ = b - √(b² + 2a(2l+2))` and `2a X + b + √(b² + 2a(2l+2))`. -/
theorem radialQESCoulombHam_one_minus (a b l : ℝ) (hΔ : 0 ≤ b ^ 2 + 2 * a * (2 * l + 2))
    {r : ℝ} (hr : 0 < r) :
    let s := Real.sqrt (b ^ 2 + 2 * a * (2 * l + 2));
    radialQESCoulombHam a b l (b - s) (radialQESCoulombAnsatz a b l (2 * C a * X + C (b + s))) r =
      radialQESCoulombEnergy a b l 1 *
        radialQESCoulombAnsatz a b l (2 * C a * X + C (b + s)) r :=
  radialQESCoulombHam_of_polyOp a b l _ 1 _ (radialQESCoulombPolyOp_one_minus a b l hΔ) hr

/-- Explicit `n = 1` nodal-order verification: for `0 < a` and `-1 < l`, `α₋ < α₊`, the `α₊`
polynomial `2a X + b - √(...)` has `1` positive root (excited state), and the `α₋` polynomial
`2a X + b + √(...)` has `0` positive roots (ground state). -/
theorem radialQESCoulomb_one_nodal {a : ℝ} (ha : 0 < a) (b : ℝ) {l : ℝ} (hl : -1 < l) :
    let s := Real.sqrt (b ^ 2 + 2 * a * (2 * l + 2));
    b - s < b + s ∧ posRootsCount (2 * C a * X + C (b - s)) = 1 ∧
      posRootsCount (2 * C a * X + C (b + s)) = 0 := by
  intro s
  have hs_sq : s ^ 2 = b ^ 2 + 2 * a * (2 * l + 2) := Real.sq_sqrt (by nlinarith [sq_nonneg b])
  have hlt : |b| < s := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg b) (by nlinarith)
  have hbm : b - s < 0 := by linarith [(abs_lt.mp hlt).2]
  have hbp : 0 < b + s := by linarith [(abs_lt.mp hlt).1]
  have hroots (c : ℝ) : (2 * C a * X + C c).roots = {-c / (2 * a)} := by
    have hfac : 2 * C a * X + C c = C (2 * a) * (X - C (-c / (2 * a))) := by
      rw [mul_sub, ← C_mul, show 2 * a * (-c / (2 * a)) = -c by field_simp [ha.ne'], C_neg,
        sub_neg_eq_add, map_mul, map_ofNat]
    rw [hfac, roots_C_mul _ (by positivity), roots_X_sub_C]
  refine ⟨by linarith, ?_, ?_⟩
  · rw [posRootsCount_def, posRootsFinset_def, hroots (b - s)]
    have h1 : ({-(b - s) / (2 * a)} : Multiset ℝ).toFinset = {-(b - s) / (2 * a)} := by simp
    rw [h1, Finset.filter_singleton,
      ite_eq_left_iff.mpr fun h ↦ absurd (div_pos (neg_pos.mpr hbm) (by positivity)) h,
      Finset.card_singleton]
  · rw [posRootsCount_def, posRootsFinset_def, hroots (b + s)]
    have h1 : ({-(b + s) / (2 * a)} : Multiset ℝ).toFinset = {-(b + s) / (2 * a)} := by simp
    rw [h1, Finset.filter_singleton,
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr hbp.le) (by positivity))), Finset.card_empty]

end Papers.arxiv_2401_04586

end
end
