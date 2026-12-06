module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jathin Korrapati, Tanish Baranwal, Rahul
   Shah, "Discrete vs. Continuous Trade-offs for Generative Models", arXiv:2412.19114 (v1),
   https://arxiv.org/abs/2412.19114v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Stochastic Process Definitions for Discrete and Continuous Diffusion Models

This module defines the canonical Markov kernels and finite-horizon trajectory laws used in the
discrete Girsanov and score-based generative modeling analysis of
*Discrete vs. Continuous Trade-offs for Generative Models* (`arXiv:2412.19114v1`):

1. **Discrete Euler–Maruyama transition kernel** `emStepKernel b h` on `EuclideanSpace ℝ (Fin d)`,
   representing `X_{k+1} = X_k + h b(X_k) + √(2 h) g_k` with `g_k ~ stdGaussian`
   (`main.tex:221-225`), together with its identification as
   `multivariateGaussian (x + h • b x) ((2 * h) • 1)` for `0 ≤ h`.
2. **Iterated transition kernel** `emIterKernel b h N` and **finite-horizon path measure**
   `emPathLaw μ₀ b h N` on `Fin (N + 1) → EuclideanSpace ℝ (Fin d)`, along with coordinate
   marginal and step-extension identities.
3. **Forward Ornstein–Uhlenbeck transition kernel** `ouForwardKernel t` and marginal law
   `ouForwardLaw q t` on `EuclideanSpace ℝ (Fin d)`, representing the continuous-time SDE
   `dX̃_t = -X̃_t dt + √2 dB_t` (`main.tex:80, 179-185`).

## Main declarations

* `Papers.arxiv_2412_19114.emStepKernel`: one-step Euler–Maruyama Markov kernel on
  `EuclideanSpace ℝ (Fin d)`.
* `Papers.arxiv_2412_19114.emStepKernel_apply_eq_multivariateGaussian`: equality between
  `emStepKernel b h x` and `multivariateGaussian (x + h • b x) ((2 * h) • 1)` for `0 ≤ h`.
* `Papers.arxiv_2412_19114.emIterKernel`: `N`-step composite Euler–Maruyama Markov kernel.
* `Papers.arxiv_2412_19114.emPathLaw`: `N`-step Euler–Maruyama trajectory measure on
  `Fin (N + 1) → EuclideanSpace ℝ (Fin d)`.
* `Papers.arxiv_2412_19114.ouForwardKernel`, `Papers.arxiv_2412_19114.ouForwardLaw`:
  forward Ornstein–Uhlenbeck transition kernel and pushed-forward distribution at time `t`.

## Source correspondence

* `main.tex:79-81` (Section 1.1.1): forward Ornstein–Uhlenbeck process `dX̃_t = -X̃_t dt + √2 dB_t`.
* `main.tex:221-239` (Section 1.3): discrete Euler–Maruyama processes (1)
  and (2) with step size `h > 0` and trajectory `X = (x_0, x_h, ..., x_{Nh})`.

## Formalization Notes

None in this module (see `Papers/arxiv_2412_19114/Errata.lean` for discrepancies in `main.tex:191`
and `main.tex:308`).
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2412_19114

section EulerMaruyama

variable {d : ℕ}

/-- One-step discrete Euler–Maruyama transition kernel on `EuclideanSpace ℝ (Fin d)` with drift
`b` and step size `h`, pushing `z ~ stdGaussian (EuclideanSpace ℝ (Fin d))` to
`x + h • b x + Real.sqrt (2 * h) • z`. -/
noncomputable def emStepKernel
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (h : ℝ) :
    Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
  (Kernel.id ×ₖ Kernel.const (EuclideanSpace ℝ (Fin d))
    (stdGaussian (EuclideanSpace ℝ (Fin d)))).map
    (fun p ↦ p.1 + h • b p.1 + Real.sqrt (2 * h) • p.2)

theorem emStepKernel_def (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (h : ℝ) :
    emStepKernel b h =
      (Kernel.id ×ₖ Kernel.const (EuclideanSpace ℝ (Fin d))
        (stdGaussian (EuclideanSpace ℝ (Fin d)))).map
        (fun p ↦ p.1 + h • b p.1 + Real.sqrt (2 * h) • p.2) := by
  rfl

/-- `emStepKernel b h` is a Markov kernel whenever `b` is measurable. -/
theorem isMarkovKernel_emStepKernel
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hb : Measurable b) (h : ℝ) :
    IsMarkovKernel (emStepKernel b h) := by
  rw [emStepKernel_def]
  have hmap : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      p.1 + h • b p.1 + Real.sqrt (2 * h) • p.2) :=
    (measurable_fst.add (hb.comp measurable_fst |>.const_smul h)).add
      (measurable_snd.const_smul (Real.sqrt (2 * h)))
  exact Kernel.IsMarkovKernel.map _ hmap

/-- Evaluating `emStepKernel b h` at `x` pushes `stdGaussian (EuclideanSpace ℝ (Fin d))` forward
along `z ↦ x + h • b x + Real.sqrt (2 * h) • z`. -/
@[simp]
theorem emStepKernel_apply {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hb : Measurable b) (h : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    emStepKernel b h x =
      (stdGaussian (EuclideanSpace ℝ (Fin d))).map
        (fun z ↦ x + h • b x + Real.sqrt (2 * h) • z) := by
  have hmap : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      p.1 + h • b p.1 + Real.sqrt (2 * h) • p.2) :=
    (measurable_fst.add (hb.comp measurable_fst |>.const_smul h)).add
      (measurable_snd.const_smul (Real.sqrt (2 * h)))
  rw [emStepKernel_def, Kernel.map_apply _ hmap, Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map hmap measurable_prodMk_left]
  rfl

/-- For nonnegative step size `0 ≤ h`, `emStepKernel b h x` equals the isotropic multivariate
Gaussian measure `multivariateGaussian (x + h • b x) ((2 * h) • 1)`. -/
theorem emStepKernel_apply_eq_multivariateGaussian
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hb : Measurable b)
    {h : ℝ} (hh : 0 ≤ h) (x : EuclideanSpace ℝ (Fin d)) :
    emStepKernel b h x =
      multivariateGaussian (x + h • b x) ((2 * h) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  rw [emStepKernel_apply hb h x, ← multivariateGaussian_zero_one,
    TauCeti.Probability.map_add_smul_multivariateGaussian 0 Matrix.PosSemidef.one
      (x + h • b x) (Real.sqrt (2 * h)),
    smul_zero, add_zero, Real.sq_sqrt (by positivity)]

/-- `N`-step composite discrete Euler–Maruyama Markov kernel on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def emIterKernel
    (b : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (h : ℝ) :
    ℕ → Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
  | 0 => Kernel.id
  | N + 1 => emStepKernel (b N) h ∘ₖ emIterKernel b h N

@[simp]
theorem emIterKernel_zero
    (b : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (h : ℝ) :
    emIterKernel b h 0 = Kernel.id := by
  rfl

@[simp]
theorem emIterKernel_succ
    (b : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (h : ℝ) (N : ℕ) :
    emIterKernel b h (N + 1) = emStepKernel (b N) h ∘ₖ emIterKernel b h N := by
  rfl

/-- `emIterKernel b h N` is a Markov kernel when each step drift `b k` is measurable. -/
theorem isMarkovKernel_emIterKernel
    {b : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hb : ∀ k, Measurable (b k)) (h : ℝ) (N : ℕ) :
    IsMarkovKernel (emIterKernel b h N) := by
  induction N with
  | zero =>
    rw [emIterKernel_zero]
    infer_instance
  | succ N ih =>
    rw [emIterKernel_succ]
    have := ih
    have := isMarkovKernel_emStepKernel (hb N) h
    infer_instance

/-- Finite-horizon `N`-step Euler–Maruyama path measure on
`Fin (N + 1) → EuclideanSpace ℝ (Fin d)` with initial distribution `μ₀`, drift sequence `b`,
and step size `h`. -/
noncomputable def emPathLaw (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (b : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (h : ℝ) :
    (N : ℕ) → Measure (Fin (N + 1) → EuclideanSpace ℝ (Fin d))
  | 0 => μ₀.map (fun x _ ↦ x)
  | N + 1 =>
    (emPathLaw μ₀ b h N ⊗ₘ
        (emStepKernel (b N) h).comap (fun ω : Fin (N + 1) → EuclideanSpace ℝ (Fin d) ↦
          ω (Fin.last N)) (measurable_pi_apply (Fin.last N))).map
      (fun p ↦ Fin.snoc p.1 p.2)

@[simp]
theorem emPathLaw_zero (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (b : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (h : ℝ) :
    emPathLaw μ₀ b h 0 = μ₀.map (fun x _ ↦ x) := by
  rfl

theorem emPathLaw_succ (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (b : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (h : ℝ) (N : ℕ) :
    emPathLaw μ₀ b h (N + 1) =
      (emPathLaw μ₀ b h N ⊗ₘ
          (emStepKernel (b N) h).comap (fun ω : Fin (N + 1) → EuclideanSpace ℝ (Fin d) ↦
            ω (Fin.last N)) (measurable_pi_apply (Fin.last N))).map
        (fun p ↦ Fin.snoc p.1 p.2) := by
  rfl

/-- `emPathLaw μ₀ b h N` is a probability measure whenever `μ₀` is a probability measure and each
drift `b k` is measurable. -/
theorem isProbabilityMeasure_emPathLaw
    {μ₀ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ₀]
    {b : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hb : ∀ k, Measurable (b k)) (h : ℝ) (N : ℕ) :
    IsProbabilityMeasure (emPathLaw μ₀ b h N) := by
  induction N with
  | zero =>
    rw [emPathLaw_zero]
    infer_instance
  | succ N ih =>
    rw [emPathLaw_succ]
    have := ih
    have := isMarkovKernel_emStepKernel (hb N) h
    infer_instance

/-- Pushing `emPathLaw μ₀ b h N` forward along the terminal coordinate `ω ↦ ω (Fin.last N)`
recovers the `N`-step transition distribution `emIterKernel b h N ∘ₘ μ₀`. -/
theorem emPathLaw_map_last {μ₀ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ₀]
    {b : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hb : ∀ k, Measurable (b k)) (h : ℝ) (N : ℕ) :
    (emPathLaw μ₀ b h N).map (fun ω ↦ ω (Fin.last N)) = emIterKernel b h N ∘ₘ μ₀ := by
  induction N with
  | zero =>
    rw [emPathLaw_zero, Measure.map_map (measurable_pi_apply _) (by fun_prop), emIterKernel_zero,
      Measure.id_comp]
    have hcomp : ((fun f : Fin 1 → EuclideanSpace ℝ (Fin d) ↦ f (Fin.last 0)) ∘
        fun x _ ↦ x) = id := by
      ext x
      rfl
    rw [hcomp, Measure.map_id]
  | succ N ih =>
    rw [emPathLaw_succ, Measure.map_map (measurable_pi_apply _) (by fun_prop)]
    have heq : ((fun ω : Fin (N + 2) → EuclideanSpace ℝ (Fin d) ↦ ω (Fin.last (N + 1))) ∘
        fun p : (Fin (N + 1) → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
          Fin.snoc p.1 p.2) = Prod.snd := by
      ext p
      simp
    have := isProbabilityMeasure_emPathLaw (μ₀ := μ₀) hb h N
    have := isMarkovKernel_emStepKernel (hb N) h
    have := isMarkovKernel_emIterKernel hb h N
    rw [heq]
    change (emPathLaw μ₀ b h N ⊗ₘ
      (emStepKernel (b N) h).comap (fun ω : Fin (N + 1) → EuclideanSpace ℝ (Fin d) ↦
        ω (Fin.last N)) (measurable_pi_apply (Fin.last N))).snd =
      emIterKernel b h (N + 1) ∘ₘ μ₀
    rw [Measure.snd_compProd]
    ext s hs
    rw [Measure.bind_apply hs (by fun_prop), Measure.bind_apply hs (by fun_prop)]
    simp only [Kernel.comap_apply, emIterKernel_succ]
    rw [← lintegral_map (Kernel.measurable_coe _ hs) (measurable_pi_apply (Fin.last N)), ih,
      Measure.lintegral_bind (Kernel.measurable _).aemeasurable
        (Kernel.measurable_coe _ hs).aemeasurable]
    exact lintegral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only
      exact (Kernel.comp_apply' _ _ _ hs).symm)

/-- Pushing `emPathLaw μ₀ b h N` forward along coordinate `k ≤ N` yields the `k`-step marginal
`emIterKernel b h k ∘ₘ μ₀`. -/
theorem emPathLaw_map_eval {μ₀ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ₀]
    {b : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hb : ∀ k, Measurable (b k)) (h : ℝ) {N k : ℕ} (hk : k ≤ N) :
    (emPathLaw μ₀ b h N).map (fun ω ↦ ω ⟨k, Nat.lt_succ_of_le hk⟩) = emIterKernel b h k ∘ₘ μ₀ := by
  induction N with
  | zero =>
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    simpa using emPathLaw_map_last hb h 0
  | succ N ih =>
    rcases Nat.of_le_succ hk with hkN | rfl
    · rw [emPathLaw_succ, Measure.map_map (measurable_pi_apply _) (by fun_prop)]
      have heq : ((fun ω : Fin (N + 2) → EuclideanSpace ℝ (Fin d) ↦
          ω ⟨k, Nat.lt_succ_of_le (Nat.le_succ_of_le hkN)⟩) ∘
          fun p : (Fin (N + 1) → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
            Fin.snoc p.1 p.2) =
          (fun ω : Fin (N + 1) → EuclideanSpace ℝ (Fin d) ↦ ω ⟨k, Nat.lt_succ_of_le hkN⟩) ∘
            Prod.fst := by
        funext p
        dsimp only [Function.comp_apply]
        have hcast : (⟨k, Nat.lt_succ_of_le (Nat.le_succ_of_le hkN)⟩ : Fin (N + 2)) =
            Fin.castSucc ⟨k, Nat.lt_succ_of_le hkN⟩ := by
          ext
          rfl
        rw [hcast, Fin.snoc_castSucc]
      have := isProbabilityMeasure_emPathLaw (μ₀ := μ₀) hb h N
      have := isMarkovKernel_emStepKernel (hb N) h
      rw [heq, ← Measure.map_map (measurable_pi_apply _) measurable_fst]
      change ((emPathLaw μ₀ b h N ⊗ₘ
          (emStepKernel (b N) h).comap (fun ω : Fin (N + 1) → EuclideanSpace ℝ (Fin d) ↦
            ω (Fin.last N)) (measurable_pi_apply (Fin.last N))).fst).map
        (fun ω : Fin (N + 1) → EuclideanSpace ℝ (Fin d) ↦ ω ⟨k, Nat.lt_succ_of_le hkN⟩) =
        emIterKernel b h k ∘ₘ μ₀
      rw [Measure.fst_compProd, ih hkN]
    · exact emPathLaw_map_last hb h (N + 1)

end EulerMaruyama

section OrnsteinUhlenbeck

variable {d : ℕ}

/-- Forward Ornstein–Uhlenbeck transition kernel on `EuclideanSpace ℝ (Fin d)` at time `t`,
corresponding to `dX̃_t = -X̃_t dt + √2 dB_t` (`main.tex:80`), mapping `x` to the law of
`exp(-t) • x + √(1 - exp(-2 t)) • Z` with `Z ~ stdGaussian (EuclideanSpace ℝ (Fin d))`. -/
noncomputable def ouForwardKernel (t : ℝ) :
    Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
  (Kernel.id ×ₖ Kernel.const (EuclideanSpace ℝ (Fin d))
    (stdGaussian (EuclideanSpace ℝ (Fin d)))).map
    (fun p ↦ Real.exp (-t) • p.1 + Real.sqrt (1 - Real.exp (-2 * t)) • p.2)

theorem ouForwardKernel_def (t : ℝ) :
    ouForwardKernel (d := d) t =
      (Kernel.id ×ₖ Kernel.const (EuclideanSpace ℝ (Fin d))
        (stdGaussian (EuclideanSpace ℝ (Fin d)))).map
        (fun p ↦ Real.exp (-t) • p.1 + Real.sqrt (1 - Real.exp (-2 * t)) • p.2) := by
  rfl

/-- `ouForwardKernel t` is a Markov kernel for every `t : ℝ`. -/
instance instIsMarkovKernelOuForwardKernel (t : ℝ) :
    IsMarkovKernel (ouForwardKernel (d := d) t) := by
  rw [ouForwardKernel_def]
  exact Kernel.IsMarkovKernel.map _ (by fun_prop)

/-- Evaluating `ouForwardKernel t` at `x` pushes `stdGaussian` forward along
`z ↦ Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • z`. -/
@[simp]
theorem ouForwardKernel_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ouForwardKernel t x =
      (stdGaussian (EuclideanSpace ℝ (Fin d))).map
        (fun z ↦ Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • z) := by
  have hmap : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-t) • p.1 + Real.sqrt (1 - Real.exp (-2 * t)) • p.2) := by fun_prop
  rw [ouForwardKernel_def, Kernel.map_apply _ hmap, Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map hmap measurable_prodMk_left]
  rfl

/-- For `0 ≤ t`, `ouForwardKernel t x` equals the isotropic multivariate Gaussian law
`multivariateGaussian (Real.exp (-t) • x) ((1 - Real.exp (-2 * t)) • 1)`. -/
theorem ouForwardKernel_apply_eq_multivariateGaussian {t : ℝ} (ht : 0 ≤ t)
    (x : EuclideanSpace ℝ (Fin d)) :
    ouForwardKernel t x =
      multivariateGaussian (Real.exp (-t) • x)
        ((1 - Real.exp (-2 * t)) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  have hexp : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [ouForwardKernel_apply t x, ← multivariateGaussian_zero_one,
    TauCeti.Probability.map_add_smul_multivariateGaussian 0 Matrix.PosSemidef.one
      (Real.exp (-t) • x) (Real.sqrt (1 - Real.exp (-2 * t))),
    smul_zero, add_zero, Real.sq_sqrt (sub_nonneg.mpr hexp)]

/-- Marginal distribution `q_t` at time `t` of the forward Ornstein–Uhlenbeck process initialized
at `q` (`main.tex:182-185`). -/
noncomputable def ouForwardLaw (q : Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  ouForwardKernel t ∘ₘ q

theorem ouForwardLaw_def (q : Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ) :
    ouForwardLaw q t = ouForwardKernel t ∘ₘ q := by
  rfl

/-- `ouForwardLaw q t` is a probability measure whenever `q` is a probability measure. -/
instance instIsProbabilityMeasureOuForwardLaw
    (q : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure q] (t : ℝ) :
    IsProbabilityMeasure (ouForwardLaw q t) := by
  rw [ouForwardLaw_def]
  infer_instance

end OrnsteinUhlenbeck

end Papers.arxiv_2412_19114
