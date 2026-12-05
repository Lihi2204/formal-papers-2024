module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauricio J. del Razo, Luigi Delle Site,
   "Dynamics of systems with varying number of particles: from Liouville equations to general
   master equations for open systems", arXiv:2403.14517 (v1), https://arxiv.org/abs/2403.14517,
   DOI: https://doi.org/10.21468/SciPostPhys.18.1.001. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.GaussGreen
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Papers.arxiv_2403_14517.LiouvillePhaseSpace

/-!
# Bergmann--Lebowitz Equation for Open Systems

This module formalizes Section III.B (`\label{sec:LiouvilleEqns2}`) of del Razo and Delle Site
(`arXiv:2403.14517v1`, *SciPost Phys.* 18, 001 (2025)):

* Time-independent Markovian system-reservoir transition kernels $K_{nm}(\mathbf{X}^n,
  \mathbf{Y}^m)$, reservoir gain and loss operators `\label{eq:gaintranskernel}`,
  `\label{eq:losstranskernel}`, and the Bergmann--Lebowitz integro-differential equation
  `\label{liouvext}`.
* Column-wise probability conservation `\label{eq:probConservQnm}` for the Bergmann--Lebowitz
  coupling operator via Fubini's theorem.
* The Grand Canonical density hierarchy
  $f_n^{\mathrm{GC}}(\mathbf{X}^n) = Z^{-1} \exp(-\beta H_n(\mathbf{X}^n) + \beta\mu n)$,
  exact vanishing of its canonical Poisson bracket $\{f_n^{\mathrm{GC}}, H_n\} = 0$ and
  Liouville derivative $\Lambda_n f_n^{\mathrm{GC}} = 0$, and stationary equilibrium under the
  flux-balance condition `\label{gc-cond}`.

## Main declarations

* `Papers.arxiv_2403_14517.BLKernel`: Markovian transition kernels $K_{nm}(\mathbf{X}^n,
  \mathbf{Y}^m)$.
* `Papers.arxiv_2403_14517.blGainOp`, `Papers.arxiv_2403_14517.blLossOp`,
  `Papers.arxiv_2403_14517.blCouplingOp`: reservoir gain, loss, and net coupling operators.
* `Papers.arxiv_2403_14517.couplingAction_blCouplingOp_eq`: equivalence between
  `couplingAction (blCouplingOp K)` and `blGainOp K - blLossOp K`.
* `Papers.arxiv_2403_14517.isColumnProbConserving_blCouplingOp`: column-wise probability
  conservation (`\label{eq:probConservQnm}`).
* `Papers.arxiv_2403_14517.grandCanonicalDensity`,
  `Papers.arxiv_2403_14517.SatisfiesBLFluxBalance`,
  `Papers.arxiv_2403_14517.grandCanonical_stationary_bergmannLebowitz`: Grand Canonical
  stationarity theorem (`\label{gc-cond}`).

## Source correspondence

Corresponds to `dynamics_open_systems.tex` (`arXiv:2403.14517v1`):
* `\label{sec:LiouvilleEqns2}`, `\label{liouvext}`, `\label{gc-cond}`,
  `\label{eq:losstranskernel}`, `\label{eq:gaintranskernel}`.

## Formalization notes

See `README.md#formalization-notes` item 3 for the dummy integration variable in
`\label{gc-cond}` ($d\mathbf{Y}^m$ vs $d\mathbf{X}^m$).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology

namespace Papers.arxiv_2403_14517

/-! ### Transition Kernels and Bergmann--Lebowitz Reservoir Coupling -/

/-- Time-independent Markovian transition kernel $K_{nm}(\mathbf{X}^n, \mathbf{Y}^m)$ giving
the transition rate per unit time from $m$-particle state $\mathbf{Y}^m$ to $n$-particle state
$\mathbf{X}^n$ (`\label{sec:LiouvilleEqns2}`). -/
abbrev BLKernel (d : ℕ) : Type :=
  (n m : ℕ) → PhaseN d n → PhaseN d m → ℝ

/-- Reservoir probability gain operator
$(\mathcal{G}_n f)(\mathbf{X}^n) = \sum_{m=0}^{\infty} \int K_{nm}(\mathbf{X}^n, \mathbf{Y}^m)
f_m(\mathbf{Y}^m)\,d\mathbf{Y}^m$ (`\label{liouvext}`, `\label{eq:gaintranskernel}`). -/
def blGainOp {d : ℕ} (K : BLKernel d) (f : GrandDensity (PhasePoint d))
    (n : ℕ) (x : PhaseN d n) : ℝ :=
  ∑' m : ℕ, ∫ y : PhaseN d m, K n m x y * f m y ∂(Measure.pi fun _ : Fin m ↦ volume)

/-- Total outgoing transition rate $\sum_{k=0}^{\infty} \int K_{km}(\mathbf{Y}^k,
\mathbf{X}^m)\,d\mathbf{Y}^k$ from state $\mathbf{X}^m$. -/
def blLossRate {d : ℕ} (K : BLKernel d) (m : ℕ) (x : PhaseN d m) : ℝ :=
  ∑' k : ℕ, ∫ y : PhaseN d k, K k m y x ∂(Measure.pi fun _ : Fin k ↦ volume)

/-- Reservoir probability loss operator
$(\mathcal{L}_n f)(\mathbf{X}^n) = \sum_{m=0}^{\infty} \int K_{mn}(\mathbf{Y}^m, \mathbf{X}^n)
f_n(\mathbf{X}^n)\,d\mathbf{Y}^m$ (`\label{liouvext}`, `\label{eq:losstranskernel}`). -/
def blLossOp {d : ℕ} (K : BLKernel d) (f : GrandDensity (PhasePoint d))
    (n : ℕ) (x : PhaseN d n) : ℝ :=
  blLossRate K n x * f n x

/-- Coupling matrix $\mathcal{Q}_{nm}^{\mathrm{BL}}$ representing the Bergmann--Lebowitz
reservoir interaction inside the general master equation framework:
$(\mathcal{Q}_{nm}^{\mathrm{BL}} \eta_m)(\mathbf{X}^n) = \int K_{nm}(\mathbf{X}^n, \mathbf{Y}^m)
\eta_m(\mathbf{Y}^m)\,d\mathbf{Y}^m - \delta_{nm} (\text{loss rate}) \eta_m(\mathbf{X}^n)$. -/
def blCouplingOp {d : ℕ} (K : BLKernel d) : CouplingMatrix (PhasePoint d) :=
  fun n m η x ↦
    (∫ y : PhaseN d m, K n m x y * η y ∂(Measure.pi fun _ : Fin m ↦ volume)) -
      if h : n = m then blLossRate K m (h ▸ x) * (h ▸ η) x else 0

/-- Summing `blCouplingOp K` over $m \in \mathbb{N}$ recovers the exact Bergmann--Lebowitz
gain-minus-loss reservoir term `\label{liouvext}` (`\mathcal{G}_n f - \mathcal{L}_n f`). -/
theorem couplingAction_blCouplingOp_eq {d : ℕ} (K : BLKernel d)
    (f : GrandDensity (PhasePoint d)) (n : ℕ) (x : PhaseN d n)
    (hgain : Summable fun m : ℕ ↦
      ∫ y : PhaseN d m, K n m x y * f m y ∂(Measure.pi fun _ : Fin m ↦ volume)) :
    couplingAction (blCouplingOp K) f n x = blGainOp K f n x - blLossOp K f n x := by
  rw [couplingAction_def]
  dsimp only [blCouplingOp]
  have hdiag : Summable fun m : ℕ ↦
      (if h : n = m then blLossRate K m (h ▸ x) * (h ▸ f m) x else 0) := by
    refine summable_of_ne_finset_zero (s := {n}) fun m hm ↦ ?_
    have hnm : n ≠ m := by
      simp only [Finset.mem_singleton] at hm
      exact Ne.symm hm
    simp [hnm]
  rw [hgain.tsum_sub hdiag, blGainOp]
  congr 1
  rw [tsum_eq_single n]
  · simp [blLossOp]
  · intro m hmn
    simp [Ne.symm hmn]

/-- Bergmann--Lebowitz column-wise probability conservation (`\label{eq:probConservQnm}`):
for every $m$ and integrable $m$-particle test density $\eta$,
$\sum_{n=0}^{\infty} \int (\mathcal{Q}_{nm}^{\mathrm{BL}} \eta)(\mathbf{X}^n)\,
d\mathbf{X}^n = 0$. -/
theorem isColumnProbConserving_blCouplingOp {d : ℕ} (K : BLKernel d)
    (hloss_int : ∀ (m : ℕ) (η : PhaseN d m → ℝ),
      Integrable η (Measure.pi fun _ : Fin m ↦ volume) →
      Integrable (fun x : PhaseN d m ↦ blLossRate K m x * η x)
        (Measure.pi fun _ : Fin m ↦ volume))
    (hFubini : ∀ (n m : ℕ) (η : PhaseN d m → ℝ),
      Integrable η (Measure.pi fun _ : Fin m ↦ volume) →
      (∫ x : PhaseN d n,
        ∫ y : PhaseN d m, K n m x y * η y ∂(Measure.pi fun _ : Fin m ↦ volume)
        ∂(Measure.pi fun _ : Fin n ↦ volume)) =
      ∫ y : PhaseN d m,
        (∫ x : PhaseN d n, K n m x y ∂(Measure.pi fun _ : Fin n ↦ volume)) * η y
        ∂(Measure.pi fun _ : Fin m ↦ volume))
    (hsum_swap : ∀ (m : ℕ) (η : PhaseN d m → ℝ),
      Integrable η (Measure.pi fun _ : Fin m ↦ volume) →
      (∑' n : ℕ, ∫ y : PhaseN d m,
        (∫ x : PhaseN d n, K n m x y ∂(Measure.pi fun _ : Fin n ↦ volume)) * η y
        ∂(Measure.pi fun _ : Fin m ↦ volume)) =
      ∫ y : PhaseN d m, blLossRate K m y * η y ∂(Measure.pi fun _ : Fin m ↦ volume))
    (hsummable : ∀ (m : ℕ) (η : PhaseN d m → ℝ),
      Integrable η (Measure.pi fun _ : Fin m ↦ volume) →
      Summable fun n : ℕ ↦
        sectorIntegral (volume : Measure (PhasePoint d)) n (blCouplingOp K n m η)) :
    IsColumnProbConserving (volume : Measure (PhasePoint d)) (blCouplingOp K) := by
  intro m η hη hint
  refine ⟨hsummable m η hη, ?_⟩
  let lossTerm : ℕ → ℝ := fun n ↦
    if n = m then
      ∫ x : PhaseN d m, blLossRate K m x * η x ∂(Measure.pi fun _ : Fin m ↦ volume)
    else 0
  have hloss_sum : Summable lossTerm := by
    refine summable_of_ne_finset_zero (s := {m}) fun n hn ↦ ?_
    have hnm : n ≠ m := by simpa using hn
    simp [lossTerm, hnm]
  have hdecomp : ∀ n : ℕ,
      sectorIntegral (volume : Measure (PhasePoint d)) n (blCouplingOp K n m η) =
        (∫ x : PhaseN d n,
          ∫ y : PhaseN d m, K n m x y * η y ∂(Measure.pi fun _ : Fin m ↦ volume)
          ∂(Measure.pi fun _ : Fin n ↦ volume)) - lossTerm n := by
    intro n
    rw [sectorIntegral_def]
    by_cases hnm : n = m
    · subst hnm
      have heq_fn : blCouplingOp K n n η =
          fun x : PhaseN d n ↦
            (∫ y : PhaseN d n, K n n x y * η y ∂(Measure.pi fun _ : Fin n ↦ volume)) -
              blLossRate K n x * η x := by
        ext x
        simp [blCouplingOp]
      have hsub : Integrable
          (fun x : PhaseN d n ↦
            (∫ y : PhaseN d n, K n n x y * η y ∂(Measure.pi fun _ : Fin n ↦ volume)) -
              blLossRate K n x * η x)
          (Measure.pi fun _ : Fin n ↦ volume) :=
        heq_fn ▸ hint n
      have hfirst : Integrable
          (fun x : PhaseN d n ↦
            ∫ y : PhaseN d n, K n n x y * η y ∂(Measure.pi fun _ : Fin n ↦ volume))
          (Measure.pi fun _ : Fin n ↦ volume) := by
        convert hsub.add (hloss_int n η hη) using 1
        ext x
        simp
      rw [heq_fn, integral_sub hfirst (hloss_int n η hη)]
      simp [lossTerm]
    · have heq_fn : blCouplingOp K n m η =
          fun x : PhaseN d n ↦
            ∫ y : PhaseN d m, K n m x y * η y ∂(Measure.pi fun _ : Fin m ↦ volume) := by
        ext x
        simp [blCouplingOp, hnm]
      rw [heq_fn]
      simp [lossTerm, hnm]
  have hgain_sum : Summable fun n : ℕ ↦
      ∫ x : PhaseN d n,
        ∫ y : PhaseN d m, K n m x y * η y ∂(Measure.pi fun _ : Fin m ↦ volume)
        ∂(Measure.pi fun _ : Fin n ↦ volume) := by
    have hadd : (fun n : ℕ ↦
        ∫ x : PhaseN d n,
          ∫ y : PhaseN d m, K n m x y * η y ∂(Measure.pi fun _ : Fin m ↦ volume)
          ∂(Measure.pi fun _ : Fin n ↦ volume)) =
        fun n ↦
          sectorIntegral (volume : Measure (PhasePoint d)) n (blCouplingOp K n m η) +
            lossTerm n := by
      ext n
      linarith [hdecomp n]
    rw [hadd]
    exact (hsummable m η hη).add hloss_sum
  simp_rw [hdecomp]
  rw [hgain_sum.tsum_sub hloss_sum]
  simp_rw [hFubini _ m η hη]
  rw [hsum_swap m η hη]
  have hloss_val : (∑' n : ℕ, lossTerm n) =
      ∫ x : PhaseN d m, blLossRate K m x * η x ∂(Measure.pi fun _ : Fin m ↦ volume) := by
    rw [tsum_eq_single m]
    · simp [lossTerm]
    · intro n hnm
      simp [lossTerm, hnm]
  rw [hloss_val, sub_self]

/-! ### Grand Canonical Ensemble and Flux-Balance Stationarity (`\label{gc-cond}`) -/

/-- Grand Canonical $n$-particle equilibrium density
$f_n^{\mathrm{GC}}(\mathbf{X}^n) = Z^{-1} \exp(-\beta H_n(\mathbf{X}^n) + \beta\mu n)$
(Section III.B, lines 316--319). -/
def grandCanonicalDensity {d : ℕ} (M : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (β μ Z : ℝ) (n : ℕ) (x : PhaseN d n) : ℝ :=
  Z⁻¹ * Real.exp (-β * hamiltonian M V x + β * μ * (n : ℝ))

/-- Differentiability of `hamiltonian M V` when $V$ is differentiable. -/
theorem differentiable_hamiltonian {d n : ℕ} (M : ℝ)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : Differentiable ℝ V) :
    Differentiable ℝ (hamiltonian M V : PhaseN d n → ℝ) := by
  have hfn : (hamiltonian M V : PhaseN d n → ℝ) = fun y ↦
      (∑ i : Fin n, ‖(y i).2‖ ^ 2 / (2 * M)) +
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (1 / 2 : ℝ) * V ((y j).1 - (y i).1) :=
    funext fun y ↦ by simp only [hamiltonian_def, pairPotentialEnergy_def]
  rw [hfn]
  intro x
  refine DifferentiableAt.add ?_ ?_
  · refine DifferentiableAt.fun_sum fun i _ ↦ ?_
    have hi : DifferentiableAt ℝ (fun y : PhaseN d n ↦ (y i).2) x :=
      ((differentiable_pi.mp differentiable_id i) x).snd
    exact (hi.norm_sq (𝕜 := ℝ)).mul_const (2 * M)⁻¹
  · refine DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦ ?_
    have hj : DifferentiableAt ℝ (fun y : PhaseN d n ↦ (y j).1) x :=
      ((differentiable_pi.mp differentiable_id j) x).fst
    have hi : DifferentiableAt ℝ (fun y : PhaseN d n ↦ (y i).1) x :=
      ((differentiable_pi.mp differentiable_id i) x).fst
    have hcomp : DifferentiableAt ℝ (fun y : PhaseN d n ↦ V ((y j).1 - (y i).1)) x :=
      DifferentiableAt.comp x (hV ((x j).1 - (x i).1)) (hj.sub hi)
    exact hcomp.const_mul (1 / 2 : ℝ)

/-- Differentiability of `grandCanonicalDensity M V β μ Z n` when $V$ is differentiable. -/
theorem differentiable_grandCanonicalDensity {d n : ℕ} (M : ℝ)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : Differentiable ℝ V)
    (β μ Z : ℝ) :
    Differentiable ℝ (grandCanonicalDensity M V β μ Z n) := by
  intro x
  unfold grandCanonicalDensity
  exact (((differentiable_hamiltonian M hV x).const_mul (-β)).add_const
    (β * μ * (n : ℝ))).exp.const_mul Z⁻¹

/-- The Grand Canonical density has identically vanishing canonical Poisson bracket with the
$n$-particle Hamiltonian: $\{f_n^{\mathrm{GC}}, H_n\}(\mathbf{X}^n) = 0$. -/
theorem poissonBracket_grandCanonicalDensity_hamiltonian {d n : ℕ} (M : ℝ)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : Differentiable ℝ V)
    (β μ Z : ℝ) (x : PhaseN d n) :
    poissonBracket (grandCanonicalDensity M V β μ Z n) (hamiltonian M V) x = 0 := by
  rw [poissonBracket_def]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun α _ ↦ ?_
  have hH_q : DifferentiableAt ℝ
      (fun q : EuclideanSpace ℝ (Fin d) ↦
        hamiltonian M V (Function.update x i (q, (x i).2))) (x i).1 :=
    (differentiable_hamiltonian M hV _).comp (x i).1 (differentiableAt_pi.mpr fun k ↦ by
      by_cases hki : k = i
      · subst hki
        simp
      · simp [hki])
  have hH_p : DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ (Fin d) ↦
        hamiltonian M V (Function.update x i ((x i).1, p))) (x i).2 :=
    (differentiable_hamiltonian M hV _).comp (x i).2 (differentiableAt_pi.mpr fun k ↦ by
      by_cases hki : k = i
      · subst hki
        simpa using (differentiableAt_const _).prodMk differentiableAt_id
      · simp [hki])
  have hGC_q : partialQ (grandCanonicalDensity M V β μ Z n) i α x =
      (-β * grandCanonicalDensity M V β μ Z n x) * partialQ (hamiltonian M V) i α x := by
    rw [partialQ_def, partialQ_def]
    have hfn : (fun q : EuclideanSpace ℝ (Fin d) ↦
        grandCanonicalDensity M V β μ Z n (Function.update x i (q, (x i).2))) =
        fun q ↦ Z⁻¹ * Real.exp
          (-β * hamiltonian M V (Function.update x i (q, (x i).2)) + β * μ * (n : ℝ)) := rfl
    rw [hfn]
    have hd : HasFDerivAt
        (fun q : EuclideanSpace ℝ (Fin d) ↦
          Z⁻¹ * Real.exp
            (-β * hamiltonian M V (Function.update x i (q, (x i).2)) + β * μ * (n : ℝ)))
        (Z⁻¹ • (Real.exp (-β * hamiltonian M V x + β * μ * (n : ℝ)) •
          ((-β) • fderiv ℝ (fun q ↦ hamiltonian M V (Function.update x i (q, (x i).2)))
            (x i).1))) (x i).1 := by
      have h1 : HasFDerivAt
          (fun q : EuclideanSpace ℝ (Fin d) ↦
            -β * hamiltonian M V (Function.update x i (q, (x i).2)) + β * μ * (n : ℝ))
          ((-β) • fderiv ℝ (fun q ↦ hamiltonian M V (Function.update x i (q, (x i).2)))
            (x i).1) (x i).1 :=
        (hH_q.hasFDerivAt.const_mul (-β)).add_const (β * μ * (n : ℝ))
      simpa [Function.update_eq_self] using (h1.exp).const_mul Z⁻¹
    rw [hd.fderiv]
    simp only [smul_apply, smul_eq_mul, grandCanonicalDensity]
    ring
  have hGC_p : partialP (grandCanonicalDensity M V β μ Z n) i α x =
      (-β * grandCanonicalDensity M V β μ Z n x) * partialP (hamiltonian M V) i α x := by
    rw [partialP_def, partialP_def]
    have hfn : (fun p : EuclideanSpace ℝ (Fin d) ↦
        grandCanonicalDensity M V β μ Z n (Function.update x i ((x i).1, p))) =
        fun p ↦ Z⁻¹ * Real.exp
          (-β * hamiltonian M V (Function.update x i ((x i).1, p)) + β * μ * (n : ℝ)) := rfl
    rw [hfn]
    have hd : HasFDerivAt
        (fun p : EuclideanSpace ℝ (Fin d) ↦
          Z⁻¹ * Real.exp
            (-β * hamiltonian M V (Function.update x i ((x i).1, p)) + β * μ * (n : ℝ)))
        (Z⁻¹ • (Real.exp (-β * hamiltonian M V x + β * μ * (n : ℝ)) •
          ((-β) • fderiv ℝ (fun p ↦ hamiltonian M V (Function.update x i ((x i).1, p)))
            (x i).2))) (x i).2 := by
      have h1 : HasFDerivAt
          (fun p : EuclideanSpace ℝ (Fin d) ↦
            -β * hamiltonian M V (Function.update x i ((x i).1, p)) + β * μ * (n : ℝ))
          ((-β) • fderiv ℝ (fun p ↦ hamiltonian M V (Function.update x i ((x i).1, p)))
            (x i).2) (x i).2 :=
        (hH_p.hasFDerivAt.const_mul (-β)).add_const (β * μ * (n : ℝ))
      simpa [Function.update_eq_self] using (h1.exp).const_mul Z⁻¹
    rw [hd.fderiv]
    simp only [smul_apply, smul_eq_mul, grandCanonicalDensity]
    ring
  rw [hGC_q, hGC_p]
  ring

/-- Bergmann--Lebowitz Grand Canonical flux-balance condition (`\label{gc-cond}`, line 316,
with corrected integration variable $d\mathbf{Y}^m$):
$\sum_{m=0}^{\infty} \int [e^{-\beta H_m(\mathbf{Y}^m) + \beta\mu m} K_{nm}(\mathbf{X}^n,
\mathbf{Y}^m) - K_{mn}(\mathbf{Y}^m, \mathbf{X}^n) e^{-\beta H_n(\mathbf{X}^n) + \beta\mu n}]\,
d\mathbf{Y}^m = 0$. -/
def SatisfiesBLFluxBalance {d : ℕ} (M : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (β μ : ℝ) (K : BLKernel d) : Prop :=
  ∀ (n : ℕ) (x : PhaseN d n),
    (∑' m : ℕ, ∫ y : PhaseN d m,
      (Real.exp (-β * hamiltonian M V y + β * μ * (m : ℝ)) * K n m x y -
        K m n y x * Real.exp (-β * hamiltonian M V x + β * μ * (n : ℝ)))
      ∂(Measure.pi fun _ : Fin m ↦ volume)) = 0

/-- Grand Canonical stationarity theorem (`\label{gc-cond}`, line 319): if the transition
kernel $K$ satisfies flux balance at inverse temperature $\beta$ and chemical potential $\mu$,
and $V$ is differentiable and even with $M \neq 0$, then both the Liouville operator
$\Lambda_n f_n^{\mathrm{GC}}$ and the Bergmann--Lebowitz reservoir coupling
$\mathcal{G}_n f^{\mathrm{GC}} - \mathcal{L}_n f^{\mathrm{GC}}$ vanish identically, so
$f^{\mathrm{GC}}$ is a stationary solution ($\partial_t f_n^{\mathrm{GC}} = 0$). -/
theorem grandCanonical_stationary_bergmannLebowitz {d : ℕ} {M : ℝ} (hM : M ≠ 0)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV_diff : Differentiable ℝ V)
    (hV_even : ∀ r : EuclideanSpace ℝ (Fin d), V (-r) = V r)
    {β μ Z : ℝ} {K : BLKernel d}
    (hflux : SatisfiesBLFluxBalance M V β μ K)
    (hint_gain : ∀ (n m : ℕ) (x : PhaseN d n),
      Integrable (fun y : PhaseN d m ↦
        Real.exp (-β * hamiltonian M V y + β * μ * (m : ℝ)) * K n m x y)
        (Measure.pi fun _ : Fin m ↦ volume))
    (hint_loss : ∀ (n m : ℕ) (x : PhaseN d n),
      Integrable (fun y : PhaseN d m ↦
        K m n y x * Real.exp (-β * hamiltonian M V x + β * μ * (n : ℝ)))
        (Measure.pi fun _ : Fin m ↦ volume))
    (hsum_gain : ∀ (n : ℕ) (x : PhaseN d n),
      Summable fun m : ℕ ↦
        ∫ y : PhaseN d m,
          Real.exp (-β * hamiltonian M V y + β * μ * (m : ℝ)) * K n m x y
          ∂(Measure.pi fun _ : Fin m ↦ volume))
    (hsum_loss : ∀ (n : ℕ) (x : PhaseN d n),
      Summable fun m : ℕ ↦
        ∫ y : PhaseN d m,
          K m n y x * Real.exp (-β * hamiltonian M V x + β * μ * (n : ℝ))
          ∂(Measure.pi fun _ : Fin m ↦ volume))
    (n : ℕ) (x : PhaseN d n) :
    liouvilleOp M V (grandCanonicalDensity M V β μ Z n) x = 0 ∧
      blGainOp K (grandCanonicalDensity M V β μ Z) n x -
        blLossOp K (grandCanonicalDensity M V β μ Z) n x = 0 := by
  refine ⟨?_, ?_⟩
  · rw [← poissonBracket_hamiltonian_eq_liouvilleOp hM hV_diff hV_even
      (differentiable_grandCanonicalDensity M hV_diff β μ Z) x]
    exact poissonBracket_grandCanonicalDensity_hamiltonian M hV_diff β μ Z x
  · have hgain_eq : blGainOp K (grandCanonicalDensity M V β μ Z) n x =
        Z⁻¹ * ∑' m : ℕ, ∫ y : PhaseN d m,
          Real.exp (-β * hamiltonian M V y + β * μ * (m : ℝ)) * K n m x y
          ∂(Measure.pi fun _ : Fin m ↦ volume) := by
      rw [blGainOp, ← tsum_mul_left]
      congr 1
      funext m
      rw [← integral_const_mul]
      congr 1
      ext y
      simp only [grandCanonicalDensity]
      ring
    have hloss_eq : blLossOp K (grandCanonicalDensity M V β μ Z) n x =
        Z⁻¹ * ∑' m : ℕ, ∫ y : PhaseN d m,
          K m n y x * Real.exp (-β * hamiltonian M V x + β * μ * (n : ℝ))
          ∂(Measure.pi fun _ : Fin m ↦ volume) := by
      rw [blLossOp, blLossRate, grandCanonicalDensity]
      have hmul : (∑' m : ℕ, ∫ y : PhaseN d m, K m n y x ∂(Measure.pi fun _ : Fin m ↦ volume)) *
          (Z⁻¹ * Real.exp (-β * hamiltonian M V x + β * μ * (n : ℝ))) =
          Z⁻¹ * ∑' m : ℕ,
            (∫ y : PhaseN d m, K m n y x ∂(Measure.pi fun _ : Fin m ↦ volume)) *
              Real.exp (-β * hamiltonian M V x + β * μ * (n : ℝ)) := by
        rw [tsum_mul_right]
        ring
      rw [hmul]
      congr 1
      exact tsum_congr fun m ↦ (integral_mul_const _ _).symm
    rw [hgain_eq, hloss_eq, ← mul_sub, ← (hsum_gain n x).tsum_sub (hsum_loss n x)]
    have hterm : ∀ m : ℕ,
        (∫ y : PhaseN d m,
          Real.exp (-β * hamiltonian M V y + β * μ * (m : ℝ)) * K n m x y
          ∂(Measure.pi fun _ : Fin m ↦ volume)) -
        (∫ y : PhaseN d m,
          K m n y x * Real.exp (-β * hamiltonian M V x + β * μ * (n : ℝ))
          ∂(Measure.pi fun _ : Fin m ↦ volume)) =
        ∫ y : PhaseN d m,
          (Real.exp (-β * hamiltonian M V y + β * μ * (m : ℝ)) * K n m x y -
            K m n y x * Real.exp (-β * hamiltonian M V x + β * μ * (n : ℝ)))
          ∂(Measure.pi fun _ : Fin m ↦ volume) :=
      fun m ↦ (integral_sub (hint_gain n m x) (hint_loss n m x)).symm
    simp_rw [hterm]
    rw [hflux n x, mul_zero]

end Papers.arxiv_2403_14517
