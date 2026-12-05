module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas A. Courtade, Max Fathi, "Stability
   of the Poincaré–Korn Inequality", arXiv:2405.01441, https://arxiv.org/abs/2405.01441, DOI:
   https://doi.org/10.1007/s00205-025-02127-7. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_01441.BarbourGen

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Barbour's Stein Solution and Higher-Order Hilbert--Schmidt Regularity

Definitions of Barbour's Ornstein--Uhlenbeck Stein solution `barbourSol` and centered potential
`barbourPotential`, together with higher-order $C^k$ smoothness and Hilbert--Schmidt derivative
bounds (`main.tex` lines 474--487, Lemma 3) for Thomas A. Courtade and Max Fathi, *Stability of
the Poincaré--Korn inequality* (`arXiv:2405.01441v1`, `main.tex`),
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2405_01441.barbourSol`, `Papers.arxiv_2405_01441.barbourSol_def`:
  Barbour's Stein solution $\varphi_f(x) = \int_0^\infty e^{-t} P_t(\nabla f)(x)\,dt$.
- `Papers.arxiv_2405_01441.barbourPotential`,
  `Papers.arxiv_2405_01441.barbourPotential_def`: centered Ornstein--Uhlenbeck potential
  $\Psi_f(x) = \int_0^\infty (P_t f(x) - \int_E f\,d\gamma)\,dt$.
- `Papers.arxiv_2405_01441.barbourSol_eq_barbourGen`: identification
  `barbourSol f = barbourGen 1 (gradient f)`.
- `Papers.arxiv_2405_01441.contDiff_barbourSol`: $C^k$ regularity of $\varphi_f$ for $k \ge 1$.
- `Papers.arxiv_2405_01441.multilinearHsNorm_iteratedFDeriv_barbourSol_le`: higher-order
  Hilbert--Schmidt bound $\|D^k \varphi_f(x)\|_2 \le \sup_y \|D^k f(y)\|_2$ for $k \ge 1$.

## Source correspondence

- `main.tex`, Lemma 3 (`lines 474--487`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_01441

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

section BarbourDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- **Barbour's Stein solution** $\varphi_f(x) = \int_0^\infty e^{-t} \int_E \nabla f(e^{-t} x +
\sqrt{1 - e^{-2t}} z) \, d\gamma(z) \, dt$ (`main.tex` line 477). -/
def barbourSol (f : E → ℝ) (x : E) : E :=
  ∫ t in Set.Ioi (0 : ℝ),
    Real.exp (-t) •
      ∫ z, gradient f (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • z) ∂stdGaussian E

/-- Definitional unfolding of `barbourSol`. -/
theorem barbourSol_def (f : E → ℝ) (x : E) :
    barbourSol f x =
      ∫ t in Set.Ioi (0 : ℝ),
        Real.exp (-t) •
          ∫ z, gradient f (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • z)
            ∂stdGaussian E := by
  rfl

/-- Centered Ornstein--Uhlenbeck potential
$\Psi_f(x) = \int_0^\infty (P_t f(x) - \int_E f \, d\gamma) \, dt$ whose gradient is
`barbourSol f`. -/
def barbourPotential (f : E → ℝ) (x : E) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), (ouSemigroup t f x - ∫ z, f z ∂stdGaussian E)

/-- Definitional unfolding of `barbourPotential`. -/
theorem barbourPotential_def (f : E → ℝ) (x : E) :
    barbourPotential f x =
      ∫ t in Set.Ioi (0 : ℝ), (ouSemigroup t f x - ∫ z, f z ∂stdGaussian E) := by
  rfl

/-- Identification of `barbourSol f` as `barbourGen 1 (gradient f)`. -/
theorem barbourSol_eq_barbourGen (f : E → ℝ) :
    barbourSol f = barbourGen 1 (gradient f) := by
  ext x
  simp [barbourSol_def, barbourGen_def]

end BarbourDefs

section BarbourRegularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Higher-order smoothness of Barbour's Stein solution** (`main.tex` lines 477--485, Lemma 3):
if $k \ge 1$, $f \in C^k(E, \mathbb{R})$, and $D^k f$ is uniformly bounded in Hilbert--Schmidt
norm, then $\varphi_f \in C^k(E, E)$. -/
theorem contDiff_barbourSol {k : ℕ} (hk : 1 ≤ k) {f : E → ℝ} (hf : ContDiff ℝ k f)
    (hB : ∃ B, ∀ y, multilinearHsNorm (iteratedFDeriv ℝ k f y) ≤ B) :
    ContDiff ℝ k (barbourSol f) := by
  obtain ⟨B, hBf⟩ := hB
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hf' : ContDiff ℝ ((m : WithTop ℕ∞) + 1) f := by simpa [Nat.cast_succ] using hf
  have hgrad_cd : ContDiff ℝ m (gradient f) :=
    (((InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap).contDiff.comp
      ((contDiff_succ_iff_fderiv.mp hf').2.2))
  rw [barbourSol_eq_barbourGen]
  refine (contDiff_succ_and_iteratedFDeriv_barbourGen m le_rfl hgrad_cd ⟨B, fun y ↦ ?_⟩).1
  exact (norm_le_multilinearHsNorm _).trans
    ((multilinearHsNorm_iteratedFDeriv_gradient hf y).trans_le (hBf y))

/-- **Higher-order Hilbert--Schmidt regularity bound** (`main.tex` line 485): for all $k \ge 1$
and $f \in C^k(E, \mathbb{R})$ with bounded $k$-th
derivative tensor,
$\|D^k \varphi_f(x)\|_2 \le \sup_y \|D^k f(y)\|_2$ for every $x \in E$. -/
theorem multilinearHsNorm_iteratedFDeriv_barbourSol_le {k : ℕ} (hk : 1 ≤ k) {f : E → ℝ}
    (hf : ContDiff ℝ k f)
    (hB : ∃ B, ∀ y, multilinearHsNorm (iteratedFDeriv ℝ k f y) ≤ B) (x : E) :
    multilinearHsNorm (iteratedFDeriv ℝ k (barbourSol f) x) ≤
      ⨆ y, multilinearHsNorm (iteratedFDeriv ℝ k f y) := by
  obtain ⟨B₀, hB₀⟩ := hB
  have hbdd : BddAbove (range fun y ↦ multilinearHsNorm (iteratedFDeriv ℝ k f y)) :=
    ⟨B₀, by rintro _ ⟨y, rfl⟩; exact hB₀ y⟩
  let B : ℝ := ⨆ y, multilinearHsNorm (iteratedFDeriv ℝ k f y)
  have hBf (y : E) : multilinearHsNorm (iteratedFDeriv ℝ k f y) ≤ B :=
    le_ciSup hbdd y
  have hB_nn : 0 ≤ B := (multilinearHsNorm_nonneg _).trans (hBf 0)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have : FiniteDimensional ℝ (E [×m]→L[ℝ] E) :=
    finiteDimensional_continuousMultilinearMap (E := E) m
  let H : E → (E [×m]→L[ℝ] E) := iteratedFDeriv ℝ m (gradient f)
  have hf' : ContDiff ℝ ((m : WithTop ℕ∞) + 1) f := by simpa [Nat.cast_succ] using hf
  have hgrad_cd : ContDiff ℝ m (gradient f) :=
    (((InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap).contDiff.comp
      ((contDiff_succ_iff_fderiv.mp hf').2.2))
  have hH_cont : Continuous H := hgrad_cd.continuous_iteratedFDeriv le_rfl
  have hH_hs (y : E) : multilinearHsNorm (H y) ≤ B :=
    (multilinearHsNorm_iteratedFDeriv_gradient hf y).trans_le (hBf y)
  have hH_op (y : E) : ‖H y‖ ≤ B := (norm_le_multilinearHsNorm _).trans (hH_hs y)
  have hiter_eq : iteratedFDeriv ℝ m (barbourSol f) = barbourGen (1 + m) H := by
    rw [barbourSol_eq_barbourGen]
    exact funext (contDiff_succ_and_iteratedFDeriv_barbourGen m le_rfl hgrad_cd ⟨B, hH_op⟩).2
  have hbismut := (hasFDerivAt_and_contDiff_one_barbourGen_of_bounded
    (r := 1 + m) (by linarith [Nat.cast_nonneg (α := ℝ) m]) hH_cont hB_nn hH_op).2 x
  let Lₗ : (E →L[ℝ] (E [×m]→L[ℝ] E)) →L[ℝ] (E [×(m + 1)]→L[ℝ] E) :=
    (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (m + 1) ↦ E) E).symm.toLinearIsometry.toContinuousLinearMap
  let innerZ (t : ℝ) : E →L[ℝ] (E [×m]→L[ℝ] E) :=
    ∫ z, (innerSL ℝ z).smulRight
      (H (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • z)) ∂stdGaussian E
  let S (t : ℝ) : E [×(m + 1)]→L[ℝ] E := Lₗ (innerZ t)
  have hS_hs (t : ℝ) : multilinearHsNorm (S t) ≤ B := by
    let e := stdOrthonormalBasis ℝ E
    have hnorm1 : Integrable (fun z : E ↦ ‖z‖) (stdGaussian E) := by
      simpa using integrable_norm_pow_stdGaussian (E := E) 1
    have hbil := (ContinuousLinearMap.smulRightL ℝ E (E [×m]→L[ℝ] E)).continuous₂
    have hint_z : Integrable (fun z ↦ (innerSL ℝ z).smulRight
        (H (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • z))) (stdGaussian E) := by
      refine (hnorm1.const_mul B).mono'
        (hbil.comp ((innerSL ℝ).continuous.prodMk
          (hH_cont.comp (by fun_prop)))).aestronglyMeasurable
        (ae_of_all _ fun z ↦ ?_)
      rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, mul_comm]
      exact mul_le_mul_of_nonneg_right (hH_op _) (norm_nonneg z)
    have hS_apply (j : Fin (Module.finrank ℝ E)) (tail : Fin m → Fin (Module.finrank ℝ E))
        (r : Fin (Module.finrank ℝ E)) :
        ⟪e r, S t (Fin.cons (e j) (fun i ↦ e (tail i)))⟫_ℝ =
          ∫ z, ⟪z, e j⟫_ℝ *
            ⟪e r, H (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • z)
              (fun i ↦ e (tail i))⟫_ℝ ∂stdGaussian E := by
      let evCLM : (E →L[ℝ] (E [×m]→L[ℝ] E)) →L[ℝ] ℝ :=
        (innerSL ℝ (e r)).comp
          ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ E) E (fun i ↦ e (tail i))).comp
            (ContinuousLinearMap.apply ℝ (E [×m]→L[ℝ] E) (e j)))
      have hcomm := (evCLM.integral_comp_comm hint_z).symm
      have hlhs : ⟪e r, S t (Fin.cons (e j) (fun i ↦ e (tail i)))⟫_ℝ = evCLM (innerZ t) := by
        simp [S, Lₗ, evCLM]
      rw [hlhs, hcomm]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      dsimp [evCLM]
      simp [inner_smul_right]
    have hH_eval_le (tail : Fin m → Fin (Module.finrank ℝ E)) (r : Fin (Module.finrank ℝ E))
        (z : E) :
        |⟪e r, H (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • z)
          (fun i ↦ e (tail i))⟫_ℝ| ≤ B := by
      have hop : ‖H (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • z)
          (fun i ↦ e (tail i))‖ ≤
          ‖H (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • z)‖ := by
        have h1 := (H (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • z)).le_opNorm
          (fun i ↦ e (tail i))
        simpa [e.orthonormal.1] using h1
      calc |⟪e r, H (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • z)
              (fun i ↦ e (tail i))⟫_ℝ|
          ≤ ‖e r‖ * ‖H (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • z)
              (fun i ↦ e (tail i))‖ := abs_real_inner_le_norm _ _
        _ = ‖H (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • z)
              (fun i ↦ e (tail i))‖ := by rw [e.orthonormal.1 r, one_mul]
        _ ≤ B := hop.trans (hH_op _)
    have hsq_le : multilinearHsSq (S t) ≤ B ^ 2 := by
      have hcons : multilinearHsSq (S t) =
          ∑ tail : Fin m → Fin (Module.finrank ℝ E),
            ∑ r : Fin (Module.finrank ℝ E),
              ∑ j : Fin (Module.finrank ℝ E),
                ⟪e r, S t (Fin.cons (e j) (fun i ↦ e (tail i)))⟫_ℝ ^ 2 := by
        rw [multilinearHsSq_def]
        have heq := Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m + 1) ↦ Fin (Module.finrank ℝ E)))
          (fun idx ↦ ‖S t (fun i ↦ e (idx i))‖ ^ 2)
        rw [← heq, Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun tail _ ↦ ?_
        have hstep (j : Fin (Module.finrank ℝ E)) :
            ‖S t (fun i ↦ e ((Fin.consEquiv
              (fun _ : Fin (m + 1) ↦ Fin (Module.finrank ℝ E)) (j, tail)) i))‖ ^ 2 =
              ∑ r : Fin (Module.finrank ℝ E),
                ⟪e r, S t (Fin.cons (e j) (fun i ↦ e (tail i)))⟫_ℝ ^ 2 := by
          have hfn : (fun i : Fin (m + 1) ↦
              e ((Fin.consEquiv
                (fun _ : Fin (m + 1) ↦ Fin (Module.finrank ℝ E)) (j, tail)) i)) =
              Fin.cons (e j) (fun i ↦ e (tail i)) :=
            funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
          rw [hfn, ← e.sum_sq_inner_right]
        exact (Finset.sum_congr rfl fun j _ ↦ hstep j).trans Finset.sum_comm
      rw [hcons]
      simp_rw [hS_apply]
      have hbessel (tail : Fin m → Fin (Module.finrank ℝ E)) (r : Fin (Module.finrank ℝ E)) :
          (∑ j : Fin (Module.finrank ℝ E),
              (∫ z, ⟪z, e j⟫_ℝ *
                ⟪e r, H (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • z)
                  (fun i ↦ e (tail i))⟫_ℝ ∂stdGaussian E) ^ 2) ≤
            ∫ z, ⟪e r, H (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • z)
              (fun i ↦ e (tail i))⟫_ℝ ^ 2 ∂stdGaussian E := by
        refine sum_sq_integral_coord_mul_stdGaussian_le (B := B) ?_ (hH_eval_le tail r)
        have hev : Continuous fun M : E [×m]→L[ℝ] E ↦ M (fun i ↦ e (tail i)) :=
          (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ E) E (fun i ↦ e (tail i))).continuous
        exact continuous_const.inner (hev.comp (hH_cont.comp (by fun_prop)))
      have hint_sq (tail : Fin m → Fin (Module.finrank ℝ E)) (r : Fin (Module.finrank ℝ E)) :
          Integrable (fun z ↦ ⟪e r, H (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • z)
            (fun i ↦ e (tail i))⟫_ℝ ^ 2) (stdGaussian E) := by
        have hev : Continuous fun M : E [×m]→L[ℝ] E ↦ M (fun i ↦ e (tail i)) :=
          (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ E) E (fun i ↦ e (tail i))).continuous
        refine (integrable_const (B ^ 2)).mono'
          (((continuous_const.inner
            (hev.comp (hH_cont.comp (by fun_prop)))).pow 2).aestronglyMeasurable)
          (ae_of_all _ fun z ↦ ?_)
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hH_eval_le tail r z) 2
      calc (∑ tail, ∑ r, ∑ j,
              (∫ z, ⟪z, e j⟫_ℝ *
                ⟪e r, H (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • z)
                  (fun i ↦ e (tail i))⟫_ℝ ∂stdGaussian E) ^ 2)
          ≤ ∑ tail, ∑ r,
              ∫ z, ⟪e r, H (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • z)
                (fun i ↦ e (tail i))⟫_ℝ ^ 2 ∂stdGaussian E :=
            Finset.sum_le_sum fun tail _ ↦ Finset.sum_le_sum fun r _ ↦ hbessel tail r
        _ = ∫ z, (∑ tail : Fin m → Fin (Module.finrank ℝ E),
              ∑ r : Fin (Module.finrank ℝ E),
                ⟪e r, H (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • z)
                  (fun i ↦ e (tail i))⟫_ℝ ^ 2) ∂stdGaussian E := by
            simp_rw [← integral_finsetSum _ fun r _ ↦ hint_sq _ r]
            exact (integral_finsetSum _ fun tail _ ↦
              integrable_finsetSum _ fun r _ ↦ hint_sq tail r).symm
        _ = ∫ z, multilinearHsSq
              (H (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • z)) ∂stdGaussian E := by
            refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
            dsimp only
            rw [multilinearHsSq_def]
            exact Finset.sum_congr rfl fun tail _ ↦ e.sum_sq_inner_right _
        _ ≤ ∫ _z, B ^ 2 ∂stdGaussian E := by
            refine integral_mono
              ((integrable_const (B ^ 2)).mono'
                (continuous_multilinearHsSq.comp (hH_cont.comp (by fun_prop))).aestronglyMeasurable
                (ae_of_all _ fun z ↦ by
                  rw [Real.norm_of_nonneg (multilinearHsSq_nonneg _), ← sq_multilinearHsNorm]
                  exact pow_le_pow_left₀ (multilinearHsNorm_nonneg _) (hH_hs _) 2))
              (integrable_const (B ^ 2)) fun z ↦ ?_
            rw [← sq_multilinearHsNorm]
            exact pow_le_pow_left₀ (multilinearHsNorm_nonneg _) (hH_hs _) 2
        _ = B ^ 2 := by simp
    rw [multilinearHsNorm_def]
    exact Real.sqrt_le_iff.mpr ⟨hB_nn, hsq_le⟩
  let w (t : ℝ) : ℝ := Real.exp (-((1 + (m : ℝ) + 1) * t)) / Real.sqrt (1 - Real.exp (-2 * t))
  have hw_nn {t : ℝ} : 0 ≤ w t := div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
  have hw_le {t : ℝ} (ht : 0 < t) : w t ≤ Real.exp (-2 * t) / Real.sqrt (1 - Real.exp (-2 * t)) :=
    div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (Real.sqrt_nonneg _)
  have hint_innerZ : IntegrableOn (fun t : ℝ ↦ w t • innerZ t) (Ioi 0) volume := by
    have hnorm1 : Integrable (fun z : E ↦ ‖z‖) (stdGaussian E) := by
      simpa using integrable_norm_pow_stdGaussian (E := E) 1
    let Mz : ℝ := B * ∫ z : E, ‖z‖ ∂stdGaussian E
    have hbil := (ContinuousLinearMap.smulRightL ℝ E (E [×m]→L[ℝ] E)).continuous₂
    have hcont_t : Continuous innerZ := by
      rw [continuous_iff_continuousAt]
      intro t₀
      refine tendsto_integral_filter_of_dominated_convergence (fun z ↦ B * ‖z‖)
        (Eventually.of_forall fun t ↦
          (hbil.comp ((innerSL ℝ).continuous.prodMk
            (hH_cont.comp (by fun_prop)))).aestronglyMeasurable)
        (Eventually.of_forall fun t ↦ ae_of_all _ fun z ↦ by
          rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, mul_comm]
          exact mul_le_mul_of_nonneg_right (hH_op _) (norm_nonneg z))
        (hnorm1.const_mul B)
        (ae_of_all _ fun z ↦ ?_)
      let smulZ : (E [×m]→L[ℝ] E) →L[ℝ] (E →L[ℝ] (E [×m]→L[ℝ] E)) :=
        ContinuousLinearMap.smulRightL ℝ E (E [×m]→L[ℝ] E) (innerSL ℝ z)
      have hc : Continuous fun t : ℝ ↦
          smulZ (H (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • z)) :=
        smulZ.continuous.comp (hH_cont.comp (by fun_prop))
      exact hc.continuousAt
    have hw_meas : Measurable w := by dsimp [w]; fun_prop
    refine (integrableOn_bismut_Ioi.const_mul Mz).mono'
      (hw_meas.smul hcont_t.measurable).aestronglyMeasurable ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    rw [norm_smul, Real.norm_of_nonneg hw_nn, mul_comm Mz]
    refine mul_le_mul (hw_le ht) ?_ (norm_nonneg _)
      (div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))
    have hint_zt : Integrable (fun z ↦ (innerSL ℝ z).smulRight
        (H (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • z))) (stdGaussian E) := by
      refine (hnorm1.const_mul B).mono'
        (hbil.comp ((innerSL ℝ).continuous.prodMk
          (hH_cont.comp (by fun_prop)))).aestronglyMeasurable
        (ae_of_all _ fun z ↦ ?_)
      rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, mul_comm]
      exact mul_le_mul_of_nonneg_right (hH_op _) (norm_nonneg z)
    calc ‖innerZ t‖
        ≤ ∫ z, ‖(innerSL ℝ z).smulRight
            (H (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • z))‖ ∂stdGaussian E :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ z, B * ‖z‖ ∂stdGaussian E := by
          refine integral_mono hint_zt.norm (hnorm1.const_mul B) fun z ↦ ?_
          rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, mul_comm]
          exact mul_le_mul_of_nonneg_right (hH_op _) (norm_nonneg z)
      _ = Mz := integral_const_mul _ _
  have hint_wS : IntegrableOn (fun t : ℝ ↦ w t • S t) (Ioi 0) volume :=
    (Lₗ.integrable_comp hint_innerZ).congr (ae_of_all _ fun t ↦ by simp [S])
  have hint_hs : IntegrableOn (fun t : ℝ ↦ multilinearHsNorm (w t • S t)) (Ioi 0) volume := by
    refine (integrableOn_bismut_Ioi.mul_const B).mono'
      (continuous_multilinearHsNorm.comp_aestronglyMeasurable hint_wS.aestronglyMeasurable) ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (multilinearHsNorm_nonneg _), multilinearHsNorm_smul,
      abs_of_nonneg hw_nn]
    exact mul_le_mul (hw_le ht) (hS_hs t) (multilinearHsNorm_nonneg _)
      (div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))
  have hiter_top : iteratedFDeriv ℝ (m + 1) (barbourSol f) x = ∫ t in Ioi (0 : ℝ), w t • S t := by
    change Lₗ (fderiv ℝ (iteratedFDeriv ℝ m (barbourSol f)) x) = _
    rw [hiter_eq, hbismut]
    refine (Lₗ.integral_comp_comm hint_innerZ).symm.trans ?_
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ map_smul Lₗ (w t) (innerZ t)
  rw [hiter_top]
  calc multilinearHsNorm (∫ t in Ioi (0 : ℝ), w t • S t)
      ≤ ∫ t in Ioi (0 : ℝ), multilinearHsNorm (w t • S t) :=
        multilinearHsNorm_integral_le hint_wS hint_hs
    _ ≤ ∫ t in Ioi (0 : ℝ), (Real.exp (-2 * t) / Real.sqrt (1 - Real.exp (-2 * t))) * B := by
        refine setIntegral_mono_on hint_hs (integrableOn_bismut_Ioi.mul_const B) measurableSet_Ioi
          fun t ht ↦ ?_
        rw [multilinearHsNorm_smul, abs_of_nonneg hw_nn]
        exact mul_le_mul (hw_le ht) (hS_hs t) (multilinearHsNorm_nonneg _)
          (div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))
    _ = (∫ t in Ioi (0 : ℝ), Real.exp (-2 * t) / Real.sqrt (1 - Real.exp (-2 * t))) * B :=
        integral_mul_const _ _
    _ = B := by rw [integral_bismut_Ioi, one_mul]

end BarbourRegularity

end Papers.arxiv_2405_01441
