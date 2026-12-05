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

public import Papers.arxiv_2403_14517.BergmannLebowitz
public import Papers.arxiv_2403_14517.OpenSubsystemLiouville
public import Papers.arxiv_2403_14517.ReactionDiffusionCDME

/-!
# Langevin Dynamics with Varying Particle Number and Model Unification

This module formalizes Section IV.B (`\label{sec:mastereqRD2}`) and Section V
(`\label{sec:recoveryPrevMod}`) of del Razo and Delle Site (`arXiv:2403.14517v1`,
*SciPost Phys.* 18, 001 (2025)):

* Klein--Kramers Fokker--Planck generator $\mathcal{K}_n$ (`\label{eq:Lrhon}`, lines 472--474)
  for $n$ particles with hydrodynamic friction tensor $\eta_{ij}$ and potential $U(\mathbf{q})$,
  and the Klein--Kramers reaction-diffusion master equation `\label{eq:CDMEhydrogeneral}`.
* Divergence-form identity `\label{eq:DnLangevin}` (lines 514--516) rewriting the Hamiltonian
  streaming part of $\mathcal{K}_n$ as $-\sum_{i=1}^n (\nabla_{q_i} \cdot (v_i f_n) +
  \frac{1}{m} \nabla_{v_i} \cdot (F_i f_n))$, and exact zero-noise deterministic reduction to the
  $n$-particle Liouville operator (line 519).
* Exact Maxwell--Boltzmann stationarity $\mathcal{K}_n f_n^{\mathrm{MB}} = 0$ for arbitrary
  friction tensors $\eta_{ij}$ and differentiable potentials $U$.
* Unified recovery (`\label{sec:recoveryPrevMod}`, `\label{eq:generalstruct}`) of all four
  open-system frameworks (open-subsystem Liouville, Bergmann--Lebowitz, overdamped CDME, and
  Langevin-CDME) as special cases of `SatisfiesGeneralMasterEq`, together with a concrete
  non-vacuous 3D witness.

## Main declarations

* `Papers.arxiv_2403_14517.kleinKramersOp`: Klein--Kramers generator `\label{eq:Lrhon}`.
* `Papers.arxiv_2403_14517.kleinKramersDivForm`,
  `Papers.arxiv_2403_14517.kleinKramersOp_eq_divForm`: divergence-form identity
  `\label{eq:DnLangevin}`.
* `Papers.arxiv_2403_14517.kleinKramersOp_zeroNoise_eq_neg_liouvilleOp`: deterministic
  zero-noise reduction to the Liouville operator.
* `Papers.arxiv_2403_14517.maxwellBoltzmannDensity`,
  `Papers.arxiv_2403_14517.kleinKramersOp_maxwellBoltzmann_eq_zero`: exact Maxwell--Boltzmann
  stationarity under Klein--Kramers dynamics.
* `Papers.arxiv_2403_14517.openSubsystem_recovers_generalMasterEq`,
  `Papers.arxiv_2403_14517.bergmannLebowitz_recovers_generalMasterEq`,
  `Papers.arxiv_2403_14517.cdmeAA_recovers_generalMasterEq`,
  `Papers.arxiv_2403_14517.langevinCDME_recovers_generalMasterEq`: unified recovery theorems.
* `Papers.arxiv_2403_14517.nonVacuous_3d_openSystem_witness`: 3D non-vacuous witness.

## Source correspondence

Corresponds to `dynamics_open_systems.tex` (`arXiv:2403.14517v1`):
* `\label{sec:mastereqRD2}`, `\label{eq:langevinHydro}`, `\label{eq:Lrhon}`,
  `\label{eq:CDMEhydrogeneral}`, `\label{eq:Langevinnormalization}`,
  `\label{sec:recoveryPrevMod}`, `\label{eqliouvsub2}`, `\label{eq:DnLangevin}`,
  `\label{eq:generalstruct}`.

## Formalization notes

See `README.md#formalization-notes` item 1 for the sign $\mathcal{A}_n f_n \to -\Lambda_n f_n$
in Section V (`\label{eqliouvsub2}` and `\label{liouvext}`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2403_14517

/-! ### Klein--Kramers Generator (`\label{eq:Lrhon}`) and Divergence Form
(`\label{eq:DnLangevin}`) -/

/-- Klein--Kramers Fokker--Planck generator `\label{eq:Lrhon}` (lines 472--474) acting on a
position-velocity density $f_n(\mathbf{q}, \mathbf{v})$ on `PhaseN d n` (with second component
representing velocity $\mathbf{v}_i$):
$\mathcal{K}_n f_n = \sum_{i=1}^n (-v_i \cdot \nabla_{q_i} f_n + \frac{1}{m} \nabla_{q_i} U \cdot
\nabla_{v_i} f_n) + \sum_{i,j=1}^n \frac{1}{m} \nabla_{v_i} \cdot \eta_{ij}
(v_j f_n + \frac{k_B T}{m} \nabla_{v_j} f_n)$. -/
def kleinKramersOp {d n : ℕ} (m kBT : ℝ)
    (U : ConfigN d n → ℝ)
    (fric : ConfigN d n → Fin n → Fin n → Matrix (Fin d) (Fin d) ℝ)
    (f : PhaseN d n → ℝ) (x : PhaseN d n) : ℝ :=
  (∑ i : Fin n, ∑ α : Fin d,
    (-(x i).2 α * partialQ f i α x +
      (1 / m) * configPartial U i α (fun k ↦ (x k).1) * partialP f i α x)) +
  (∑ i : Fin n, ∑ j : Fin n, ∑ α : Fin d,
    (1 / m) * partialP (fun y ↦
      ∑ β : Fin d, fric (fun k ↦ (y k).1) i j α β *
        ((y j).2 β * f y + (kBT / m) * partialP f j β y)) i α x)

/-- Divergence-form Klein--Kramers generator `\label{eq:DnLangevin}` (lines 514--516):
$-\sum_{i=1}^n (\nabla_{q_i} \cdot (v_i f_n) + \frac{1}{m} \nabla_{v_i} \cdot (F_i f_n)) +
\sum_{i,j=1}^n \frac{1}{m} \nabla_{v_i} \cdot \eta_{ij} (v_j f_n + \frac{k_B T}{m}
\nabla_{v_j} f_n)$. -/
def kleinKramersDivForm {d n : ℕ} (m kBT : ℝ)
    (F : ConfigN d n → Fin n → EuclideanSpace ℝ (Fin d))
    (fric : ConfigN d n → Fin n → Fin n → Matrix (Fin d) (Fin d) ℝ)
    (f : PhaseN d n → ℝ) (x : PhaseN d n) : ℝ :=
  -(∑ i : Fin n,
      (divQ (fun y ↦ f y • (y i).2) i x +
        (1 / m) * divP (fun y ↦ f y • F (fun k ↦ (y k).1) i) i x)) +
  (∑ i : Fin n, ∑ j : Fin n, ∑ α : Fin d,
    (1 / m) * partialP (fun y ↦
      ∑ β : Fin d, fric (fun k ↦ (y k).1) i j α β *
        ((y j).2 β * f y + (kBT / m) * partialP f j β y)) i α x)

/-- Exact equivalence between the expanded Klein--Kramers operator `\label{eq:Lrhon}` and its
divergence form `\label{eq:DnLangevin}` when $F_i(\mathbf{q}) = -\nabla_{q_i} U(\mathbf{q})$
and $f$ is differentiable. -/
theorem kleinKramersOp_eq_divForm {d n : ℕ} (m kBT : ℝ)
    (U : ConfigN d n → ℝ)
    (fric : ConfigN d n → Fin n → Fin n → Matrix (Fin d) (Fin d) ℝ)
    {f : PhaseN d n → ℝ} (hf : Differentiable ℝ f) (x : PhaseN d n) :
    kleinKramersOp m kBT U fric f x =
      kleinKramersDivForm m kBT
        (fun q i ↦ ∑ α : Fin d, (-configPartial U i α q) • EuclideanSpace.single α 1)
        fric f x := by
  rw [kleinKramersOp, kleinKramersDivForm]
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hq_diff : DifferentiableAt ℝ
      (fun q : EuclideanSpace ℝ (Fin d) ↦ f (Function.update x i (q, (x i).2))) (x i).1 :=
    (hf _).comp (x i).1 (differentiableAt_pi.mpr fun k ↦ by
      by_cases hki : k = i
      · subst hki; simp
      · simp [hki])
  have hp_diff : DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ (Fin d) ↦ f (Function.update x i ((x i).1, p))) (x i).2 :=
    (hf _).comp (x i).2 (differentiableAt_pi.mpr fun k ↦ by
      by_cases hki : k = i
      · subst hki; simpa using (differentiableAt_const _).prodMk differentiableAt_id
      · simp [hki])
  have hq_const : ∀ p : EuclideanSpace ℝ (Fin d),
      (fun k : Fin n ↦ (Function.update x i ((x i).1, p) k).1) = fun k ↦ (x k).1 := by
    intro p; funext k; by_cases hki : k = i <;> simp [hki]
  rw [divQ_const_smul (fun y ↦ (y i).2) f i x (fun q ↦ by simp) hq_diff,
    divP_const_smul _ f i x (fun p ↦ by rw [hq_const p]) hp_diff]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hcoord :
      (∑ β : Fin d, (-configPartial U i β (fun k ↦ (x k).1)) •
        (EuclideanSpace.single β (1 : ℝ) : EuclideanSpace ℝ (Fin d))).ofLp α =
      -configPartial U i α (fun k ↦ (x k).1) := by
    rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single α]
    · simp [EuclideanSpace.single]
    · intro β _ hβα
      simp [EuclideanSpace.single, Ne.symm hβα]
    · intro hα
      exact absurd (Finset.mem_univ α) hα
  rw [hcoord]
  ring

/-- Deterministic zero-noise limit ($\eta = 0$, lines 519 and 562): for pair potential
$U(\mathbf{q}) = \frac{1}{2} \sum_{i \neq j} V(\mathbf{q}_j - \mathbf{q}_i)$, under the
canonical velocity-momentum relation $\mathbf{p}_i = m \mathbf{v}_i$ (so $\nabla_{v_i} =
m \nabla_{p_i}$), setting the friction tensor $\eta = 0$ in `kleinKramersOp` recovers
$-\Lambda_n$ (`-liouvilleOp`). -/
theorem kleinKramersOp_zeroNoise_eq_neg_liouvilleOp {d n : ℕ} {m kBT : ℝ} (hm : m ≠ 0)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV_diff : Differentiable ℝ V)
    (hV_even : ∀ r : EuclideanSpace ℝ (Fin d), V (-r) = V r)
    {f : PhaseN d n → ℝ} (hf : Differentiable ℝ f) (x : PhaseN d n) :
    let xPhase : PhaseN d n := fun k ↦ ((x k).1, m • (x k).2)
    let fPhase : PhaseN d n → ℝ := fun y ↦ f (fun k ↦ ((y k).1, (1 / m) • (y k).2))
    kleinKramersOp m kBT (pairPotentialEnergy V) (fun _ _ _ ↦ 0) f x =
      -liouvilleOp m V fPhase xPhase := by
  intro xPhase fPhase
  have hfPhase_diff : Differentiable ℝ fPhase :=
    hf.comp (differentiable_pi.mpr fun k ↦
      ((differentiable_pi.mp differentiable_id k).fst).prodMk
        (((differentiable_pi.mp differentiable_id k).snd).const_smul (1 / m)))
  have hscale : ∀ (i : Fin n) (α : Fin d),
      partialP f i α x = m * partialP fPhase i α xPhase := by
    intro i α
    rw [partialP_def, partialP_def]
    have hcomp :
        (fun p : EuclideanSpace ℝ (Fin d) ↦ f (Function.update x i ((x i).1, p))) =
        (fun p : EuclideanSpace ℝ (Fin d) ↦
          fPhase (Function.update xPhase i ((xPhase i).1, m • p))) := by
      ext p
      simp only [fPhase, xPhase]
      congr 1
      funext k
      by_cases hki : k = i
      · subst hki
        simp only [Function.update_self, Prod.mk.injEq, true_and]
        rw [smul_smul, one_div, inv_mul_cancel₀ hm, one_smul]
      · simp only [Function.update_of_ne hki]
        rw [smul_smul, one_div, inv_mul_cancel₀ hm, one_smul]
    rw [hcomp]
    have hg_diff : DifferentiableAt ℝ
        (fun p' : EuclideanSpace ℝ (Fin d) ↦
          fPhase (Function.update xPhase i ((xPhase i).1, p'))) (m • (x i).2) :=
      (hfPhase_diff _).comp (m • (x i).2) (differentiableAt_pi.mpr fun k ↦ by
        by_cases hki : k = i
        · subst hki; simpa using (differentiableAt_const _).prodMk differentiableAt_id
        · simp [hki])
    have hd : HasFDerivAt
        (fun p : EuclideanSpace ℝ (Fin d) ↦
          fPhase (Function.update xPhase i ((xPhase i).1, m • p)))
        ((fderiv ℝ (fun p' ↦ fPhase (Function.update xPhase i ((xPhase i).1, p')))
          (m • (x i).2)).comp (m • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))))
        (x i).2 :=
      hg_diff.hasFDerivAt.comp (x i).2 ((hasFDerivAt_id (x i).2).const_smul m)
    rw [hd.fderiv]
    simp [xPhase]
  have hq_eq : ∀ (i : Fin n) (α : Fin d),
      partialQ f i α x = partialQ fPhase i α xPhase := by
    intro i α
    rw [partialQ_def, partialQ_def]
    congr 2
    funext q
    simp only [fPhase, xPhase]
    congr 1
    funext k
    by_cases hki : k = i
    · subst hki
      simp only [Function.update_self, Prod.mk.injEq, true_and]
      rw [smul_smul, one_div, inv_mul_cancel₀ hm, one_smul]
    · simp only [Function.update_of_ne hki]
      rw [smul_smul, one_div, inv_mul_cancel₀ hm, one_smul]
  rw [kleinKramersOp, liouvilleOp_def]
  have hnoise0 : (∑ i : Fin n, ∑ j : Fin n, ∑ α : Fin d,
      (1 / m) * partialP (fun y : PhaseN d n ↦
        ∑ β : Fin d, (0 : Matrix (Fin d) (Fin d) ℝ) α β *
          ((y j).2 β * f y + (kBT / m) * partialP f j β y)) i α x) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
      Finset.sum_eq_zero fun α _ ↦ ?_
    simp [partialP_def]
  rw [hnoise0, add_zero, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hqPhase_diff : DifferentiableAt ℝ
      (fun q : EuclideanSpace ℝ (Fin d) ↦
        fPhase (Function.update xPhase i (q, (xPhase i).2))) (xPhase i).1 :=
    (hfPhase_diff _).comp (xPhase i).1 (differentiableAt_pi.mpr fun k ↦ by
      by_cases hki : k = i
      · subst hki; simp
      · simp [hki])
  have hpPhase_diff : DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ (Fin d) ↦
        fPhase (Function.update xPhase i ((xPhase i).1, p))) (xPhase i).2 :=
    (hfPhase_diff _).comp (xPhase i).2 (differentiableAt_pi.mpr fun k ↦ by
      by_cases hki : k = i
      · subst hki; simpa using (differentiableAt_const _).prodMk differentiableAt_id
      · simp [hki])
  have hqPhase_const : ∀ p : EuclideanSpace ℝ (Fin d),
      (fun k : Fin n ↦ (Function.update xPhase i ((xPhase i).1, p) k).1) =
      fun k ↦ (xPhase k).1 := by
    intro p; funext k; by_cases hki : k = i <;> simp [hki]
  rw [divQ_const_smul (fun y ↦ (1 / m) • (y i).2) fPhase i xPhase (fun q ↦ by simp) hqPhase_diff,
    divP_const_smul _ fPhase i xPhase (fun p ↦ by rw [hqPhase_const p]) hpPhase_diff]
  rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hU_eq : configPartial (pairPotentialEnergy V) i α (fun k ↦ (x k).1) =
      -totalForceCoord V (fun k ↦ (xPhase k).1) i α := by
    have hq_pair : configPartial (pairPotentialEnergy V) i α (fun k ↦ (x k).1) =
        partialQ (hamiltonian m V) i α xPhase := by
      simp only [configPartial_def, partialQ_def, hamiltonian_def]
      have hdiff_fn :
          (fun q : EuclideanSpace ℝ (Fin d) ↦
            (∑ k : Fin n, ‖(Function.update xPhase i (q, (xPhase i).2) k).2‖ ^ 2 / (2 * m)) +
            pairPotentialEnergy V (fun k ↦ (Function.update xPhase i (q, (xPhase i).2) k).1)) =
          fun q ↦
            (∑ k : Fin n, ‖(xPhase k).2‖ ^ 2 / (2 * m)) +
            pairPotentialEnergy V (Function.update (fun k ↦ (x k).1) i q) := by
        ext q
        congr 1
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hki : k = i <;> simp [hki]
        · congr 1
          ext k
          by_cases hki : k = i <;> simp [hki, xPhase]
      rw [hdiff_fn]
      have hppe_diff : Differentiable ℝ (@pairPotentialEnergy d n V) := by
        have hfn_ppe : (@pairPotentialEnergy d n V) = fun y ↦
            ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (1 / 2 : ℝ) * V (y j - y i) :=
          funext fun y ↦ pairPotentialEnergy_def V y
        rw [hfn_ppe]
        intro q
        exact DifferentiableAt.fun_sum fun j _ ↦ DifferentiableAt.fun_sum fun k _ ↦
          ((hV_diff _).comp q ((differentiable_pi.mp (differentiable_id (𝕜 := ℝ)) k q).sub
            (differentiable_pi.mp (differentiable_id (𝕜 := ℝ)) j q))).const_mul (1 / 2 : ℝ)
      have hd : HasFDerivAt
          (fun q : EuclideanSpace ℝ (Fin d) ↦
            (∑ k : Fin n, ‖(xPhase k).2‖ ^ 2 / (2 * m)) +
            pairPotentialEnergy V (Function.update (fun k ↦ (x k).1) i q))
          (fderiv ℝ (fun q ↦ pairPotentialEnergy V (Function.update (fun k ↦ (x k).1) i q))
            (x i).1) (x i).1 :=
        ((hppe_diff _).comp (x i).1
          (differentiableAt_pi.mpr fun k ↦ by
            by_cases hki : k = i
            · subst hki; simp
            · simp [hki])).hasFDerivAt.const_add _
      rw [hd.fderiv]
    linarith [neg_partialQ_hamiltonian m hV_diff hV_even xPhase i α, hq_pair]
  rw [hq_eq i α, hscale i α, hU_eq, totalForceVec_apply]
  simp only [xPhase, PiLp.smul_apply, smul_eq_mul]
  field_simp [hm]
  ring

/-! ### Maxwell--Boltzmann Stationarity under Klein--Kramers Dynamics -/

/-- Maxwell--Boltzmann stationary equilibrium density for the Klein--Kramers equation:
$f_n^{\mathrm{MB}}(\mathbf{q}, \mathbf{v}) = Z^{-1} \exp(-(U(\mathbf{q}) + \frac{1}{2} m
\sum_{i=1}^n \|\mathbf{v}_i\|^2) / (k_B T))$. -/
def maxwellBoltzmannDensity {d n : ℕ} (m kBT Z : ℝ)
    (U : ConfigN d n → ℝ) (x : PhaseN d n) : ℝ :=
  Z⁻¹ * Real.exp (-(U (fun k ↦ (x k).1) + (m / 2) * ∑ i : Fin n, ‖(x i).2‖ ^ 2) / kBT)

/-- Exact stationarity of the Maxwell--Boltzmann distribution under the Klein--Kramers
generator `\label{eq:Lrhon}`: for any $m \neq 0$, $k_B T \neq 0$, differentiable potential $U$,
and arbitrary configuration-dependent friction tensor $\eta_{ij}$,
$(\mathcal{K}_n f_n^{\mathrm{MB}})(\mathbf{q}, \mathbf{v}) = 0$. -/
theorem kleinKramersOp_maxwellBoltzmann_eq_zero {d n : ℕ} {m kBT : ℝ}
    (hm : m ≠ 0) (hkBT : kBT ≠ 0) (Z : ℝ)
    {U : ConfigN d n → ℝ} (hU : Differentiable ℝ U)
    (fric : ConfigN d n → Fin n → Fin n → Matrix (Fin d) (Fin d) ℝ)
    (x : PhaseN d n) :
    kleinKramersOp m kBT U fric (maxwellBoltzmannDensity m kBT Z U) x = 0 := by
  let fMB := maxwellBoltzmannDensity m kBT Z U
  have hQ_deriv : ∀ (i : Fin n) (α : Fin d),
      partialQ fMB i α x =
        (-configPartial U i α (fun k ↦ (x k).1) / kBT) * fMB x := by
    intro i α
    rw [partialQ_def, configPartial_def]
    have hU_at : DifferentiableAt ℝ
        (fun q : EuclideanSpace ℝ (Fin d) ↦
          U (Function.update (fun k ↦ (x k).1) i q)) (x i).1 :=
      (hU _).comp (x i).1 (differentiableAt_pi.mpr fun k ↦ by
        by_cases hki : k = i
        · subst hki; simp
        · simp [hki])
    have hfn :
        (fun q : EuclideanSpace ℝ (Fin d) ↦ fMB (Function.update x i (q, (x i).2))) =
        fun q ↦ Z⁻¹ * Real.exp
          (-(U (Function.update (fun k ↦ (x k).1) i q) +
            (m / 2) * ∑ k : Fin n, ‖(x k).2‖ ^ 2) / kBT) := by
      ext q
      have hU_upd : (fun k : Fin n ↦ (Function.update x i (q, (x i).2) k).1) =
          Function.update (fun k ↦ (x k).1) i q := by
        funext k; by_cases hki : k = i <;> simp [hki]
      have hsum_upd :
          (∑ k : Fin n, ‖(Function.update x i (q, (x i).2) k).2‖ ^ 2) =
          ∑ k : Fin n, ‖(x k).2‖ ^ 2 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hki : k = i <;> simp [hki]
      simp only [fMB, maxwellBoltzmannDensity, hU_upd, hsum_upd]
    rw [hfn]
    have h1 : HasFDerivAt
        (fun q : EuclideanSpace ℝ (Fin d) ↦
          -(U (Function.update (fun k ↦ (x k).1) i q) +
            (m / 2) * ∑ k : Fin n, ‖(x k).2‖ ^ 2) / kBT)
        ((-kBT⁻¹) • fderiv ℝ (fun q ↦ U (Function.update (fun k ↦ (x k).1) i q)) (x i).1)
        (x i).1 := by
      have hd_inner : HasFDerivAt
          (fun q : EuclideanSpace ℝ (Fin d) ↦
            -(U (Function.update (fun k ↦ (x k).1) i q) +
              (m / 2) * ∑ k : Fin n, ‖(x k).2‖ ^ 2))
          (-fderiv ℝ (fun q ↦ U (Function.update (fun k ↦ (x k).1) i q)) (x i).1) (x i).1 :=
        (hU_at.hasFDerivAt.add_const _).neg
      have hdiv_eq :
          (fun q : EuclideanSpace ℝ (Fin d) ↦
            -(U (Function.update (fun k ↦ (x k).1) i q) +
              (m / 2) * ∑ k : Fin n, ‖(x k).2‖ ^ 2) / kBT) =
          fun q ↦ kBT⁻¹ *
            -(U (Function.update (fun k ↦ (x k).1) i q) +
              (m / 2) * ∑ k : Fin n, ‖(x k).2‖ ^ 2) := by
        ext q; rw [div_eq_inv_mul]
      rw [hdiv_eq]
      convert hd_inner.const_mul kBT⁻¹ using 1
      ext v
      simp [smul_eq_mul]
    have hd_all := (h1.exp).const_mul Z⁻¹
    have heval :
        -(U (Function.update (fun k ↦ (x k).1) i (x i).1) +
          (m / 2) * ∑ k : Fin n, ‖(x k).2‖ ^ 2) / kBT =
        -(U (fun k ↦ (x k).1) + (m / 2) * ∑ k : Fin n, ‖(x k).2‖ ^ 2) / kBT := by
      have hupd_self : Function.update (fun k ↦ (x k).1) i (x i).1 = fun k ↦ (x k).1 := by
        funext k; by_cases hki : k = i <;> simp [hki]
      rw [hupd_self]
    rw [hd_all.fderiv]
    simp only [smul_apply, heval, fMB, maxwellBoltzmannDensity, smul_eq_mul]
    field_simp [hkBT]
  have hP_deriv : ∀ (j : Fin n) (β : Fin d) (y : PhaseN d n),
      partialP fMB j β y = (-m * (y j).2 β / kBT) * fMB y := by
    intro j β y
    rw [partialP_def]
    have hfn :
        (fun p : EuclideanSpace ℝ (Fin d) ↦ fMB (Function.update y j ((y j).1, p))) =
        fun p ↦ Z⁻¹ * Real.exp
          (-(U (fun k ↦ (y k).1) +
            (m / 2) * (∑ k ∈ Finset.univ.erase j, ‖(y k).2‖ ^ 2) +
            (m / 2) * ‖p‖ ^ 2) / kBT) := by
      ext p
      have hU_same : (fun k : Fin n ↦ (Function.update y j ((y j).1, p) k).1) =
          fun k ↦ (y k).1 := by
        funext k; by_cases hkj : k = j <;> simp [hkj]
      simp only [fMB, maxwellBoltzmannDensity, hU_same]
      congr 3
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
      simp only [Function.update_self]
      have herase :
          (∑ k ∈ Finset.univ.erase j, ‖(Function.update y j ((y j).1, p) k).2‖ ^ 2) =
          ∑ k ∈ Finset.univ.erase j, ‖(y k).2‖ ^ 2 := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      rw [herase]
      ring
    rw [hfn]
    have hnorm_d : HasFDerivAt
        (fun p : EuclideanSpace ℝ (Fin d) ↦ (m / 2) * ‖p‖ ^ 2)
        ((m / 2) • ((2 : ℝ) • innerSL ℝ (y j).2)) (y j).2 := by
      convert ((hasStrictFDerivAt_norm_sq (y j).2).hasFDerivAt).const_mul (m / 2) using 2
      norm_cast
    have h1 : HasFDerivAt
        (fun p : EuclideanSpace ℝ (Fin d) ↦
          -(U (fun k ↦ (y k).1) +
            (m / 2) * (∑ k ∈ Finset.univ.erase j, ‖(y k).2‖ ^ 2) +
            (m / 2) * ‖p‖ ^ 2) / kBT)
        ((-kBT⁻¹) • ((m / 2) • ((2 : ℝ) • innerSL ℝ (y j).2))) (y j).2 := by
      have hd_inner : HasFDerivAt
          (fun p : EuclideanSpace ℝ (Fin d) ↦
            -(U (fun k ↦ (y k).1) +
              (m / 2) * (∑ k ∈ Finset.univ.erase j, ‖(y k).2‖ ^ 2) +
              (m / 2) * ‖p‖ ^ 2))
          (-((m / 2) • ((2 : ℝ) • innerSL ℝ (y j).2))) (y j).2 :=
        (hnorm_d.const_add _).neg
      have hdiv_eq :
          (fun p : EuclideanSpace ℝ (Fin d) ↦
            -(U (fun k ↦ (y k).1) +
              (m / 2) * (∑ k ∈ Finset.univ.erase j, ‖(y k).2‖ ^ 2) +
              (m / 2) * ‖p‖ ^ 2) / kBT) =
          fun p ↦ kBT⁻¹ *
            -(U (fun k ↦ (y k).1) +
              (m / 2) * (∑ k ∈ Finset.univ.erase j, ‖(y k).2‖ ^ 2) +
              (m / 2) * ‖p‖ ^ 2) := by
        ext p; rw [div_eq_inv_mul]
      rw [hdiv_eq]
      convert hd_inner.const_mul kBT⁻¹ using 1
      ext v
      simp [smul_eq_mul]
    have hd_all := (h1.exp).const_mul Z⁻¹
    have heval :
        -(U (fun k ↦ (y k).1) +
          (m / 2) * (∑ k ∈ Finset.univ.erase j, ‖(y k).2‖ ^ 2) +
          (m / 2) * ‖(y j).2‖ ^ 2) / kBT =
        -(U (fun k ↦ (y k).1) + (m / 2) * ∑ k : Fin n, ‖(y k).2‖ ^ 2) / kBT := by
      congr 2
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
      ring
    rw [hd_all.fderiv]
    simp only [smul_apply, innerSL_apply_apply,
      EuclideanSpace.inner_single_right, conj_trivial, one_mul, heval, fMB,
      maxwellBoltzmannDensity, smul_eq_mul]
    field_simp [hkBT]
  rw [kleinKramersOp]
  have hstream0 : (∑ i : Fin n, ∑ α : Fin d,
      (-(x i).2 α * partialQ fMB i α x +
        (1 / m) * configPartial U i α (fun k ↦ (x k).1) * partialP fMB i α x)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun α _ ↦ ?_
    rw [hQ_deriv i α, hP_deriv i α x]
    field_simp [hm, hkBT]
    ring
  have hdiss0 : (∑ i : Fin n, ∑ j : Fin n, ∑ α : Fin d,
      (1 / m) * partialP (fun y : PhaseN d n ↦
        ∑ β : Fin d, fric (fun k ↦ (y k).1) i j α β *
          ((y j).2 β * fMB y + (kBT / m) * partialP fMB j β y)) i α x) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
      Finset.sum_eq_zero fun α _ ↦ ?_
    have hzero_fn :
        (fun y : PhaseN d n ↦
          ∑ β : Fin d, fric (fun k ↦ (y k).1) i j α β *
            ((y j).2 β * fMB y + (kBT / m) * partialP fMB j β y)) = fun _ ↦ 0 := by
      ext y
      refine Finset.sum_eq_zero fun β _ ↦ ?_
      rw [hP_deriv j β y]
      have hbal : (y j).2 β * fMB y + (kBT / m) * ((-m * (y j).2 β / kBT) * fMB y) = 0 := by
        field_simp [hm, hkBT]
        ring
      rw [hbal, mul_zero]
    rw [hzero_fn]
    simp [partialP_def]
  rw [hstream0, hdiss0, add_zero]

/-! ### Section V Unification: All Four Models as Special Cases (`\label{eq:generalstruct}`) -/

/-- Recovery of the open-subsystem Liouville hierarchy (`\label{eqliouvsub2}`, lines 531--533)
within `SatisfiesGeneralMasterEq` with transport $\mathcal{A}_n = -\Lambda_n$ and coupling
$\mathcal{Q}_{n,n}$ carrying the mean-field term $\Psi_n$ and outward boundary flux, while
$\mathcal{Q}_{n,n+1}$ carries the inward boundary flux from the $(n+1)$-particle sector. -/
theorem openSubsystem_recovers_generalMasterEq {d : ℕ} (M : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (Sc : Set (PhasePoint d))
    (f2Cond : PhasePoint d → PhasePoint d → ℝ)
    (D : GaussGreenBundle d) (hD_meas : MeasurableSet D.boundarySet)
    (invMass : ℝ) (f1Reservoir : PhasePoint d → ℝ)
    (f : TimeGrandDensity (PhasePoint d))
    (hint : ∀ (t : ℝ) (n : ℕ) (x : PhaseN d n),
      IntegrableOn
        (fun q : EuclideanSpace ℝ (Fin d) ↦
          ∫ p in {p : EuclideanSpace ℝ (Fin d) | 0 < ⟪p, D.outwardNormal q⟫_ℝ},
            (invMass * ⟪p, D.outwardNormal q⟫_ℝ) *
              f t (n + 1) (appendParticle x (q, p)) ∂volume)
        D.boundarySet D.boundaryMeasure ∧
      IntegrableOn
        (fun q : EuclideanSpace ℝ (Fin d) ↦
          ∫ p in {p : EuclideanSpace ℝ (Fin d) | 0 < ⟪p, D.outwardNormal q⟫_ℝ},
            (invMass * ⟪p, D.outwardNormal q⟫_ℝ) *
              (f t n x * f1Reservoir (q, -p)) ∂volume)
        D.boundarySet D.boundaryMeasure ∧
      ∀ q ∈ D.boundarySet,
        IntegrableOn
          (fun p : EuclideanSpace ℝ (Fin d) ↦
            (invMass * ⟪p, D.outwardNormal q⟫_ℝ) *
              f t (n + 1) (appendParticle x (q, p)))
          {p : EuclideanSpace ℝ (Fin d) | 0 < ⟪p, D.outwardNormal q⟫_ℝ} volume ∧
        IntegrableOn
          (fun p : EuclideanSpace ℝ (Fin d) ↦
            (invMass * ⟪p, D.outwardNormal q⟫_ℝ) *
              (f t n x * f1Reservoir (q, -p)))
          {p : EuclideanSpace ℝ (Fin d) | 0 < ⟪p, D.outwardNormal q⟫_ℝ} volume) :
    let Q : CouplingMatrix (PhasePoint d) := fun n m η x ↦
      (if h : m = n then
        (-∑ i : Fin n, divP (fun y ↦ (h ▸ η) y • meanFieldForce V Sc f2Cond (y i)) i x) -
        ((n + 1 : ℝ)) *
          ∫ q in D.boundarySet,
            ∫ p in {p : EuclideanSpace ℝ (Fin d) | 0 < ⟪p, D.outwardNormal q⟫_ℝ},
              (invMass * ⟪p, D.outwardNormal q⟫_ℝ) * ((h ▸ η) x * f1Reservoir (q, -p))
            ∂volume ∂D.boundaryMeasure
       else 0) +
      (if h : m = n + 1 then
        ((n + 1 : ℝ)) *
          ∫ q in D.boundarySet,
            ∫ p in {p : EuclideanSpace ℝ (Fin d) | 0 < ⟪p, D.outwardNormal q⟫_ℝ},
              (invMass * ⟪p, D.outwardNormal q⟫_ℝ) * (h ▸ η) (appendParticle x (q, p))
            ∂volume ∂D.boundaryMeasure
       else 0)
    SatisfiesGeneralMasterEq (fun _ η x ↦ -liouvilleOp M V η x) Q f ↔
      ∀ (t : ℝ) (n : ℕ) (x : PhaseN d n),
        deriv (fun s ↦ f s n x) t + liouvilleOp M V (f t n) x =
          meanFieldTerm V Sc f2Cond (f t) n x +
            boundaryFluxTerm D invMass f1Reservoir (f t) n x := by
  intro Q
  refine forall₃_congr fun t n x ↦ ?_
  rw [couplingAction_def]
  have hsum_nn : Summable fun m : ℕ ↦
      (if h : m = n then
        (-∑ i : Fin n, divP (fun y ↦ (h ▸ f t m) y • meanFieldForce V Sc f2Cond (y i)) i x) -
        ((n + 1 : ℝ)) *
          ∫ q in D.boundarySet,
            ∫ p in {p : EuclideanSpace ℝ (Fin d) | 0 < ⟪p, D.outwardNormal q⟫_ℝ},
              (invMass * ⟪p, D.outwardNormal q⟫_ℝ) * ((h ▸ f t m) x * f1Reservoir (q, -p))
            ∂volume ∂D.boundaryMeasure
       else 0) := by
    refine summable_of_ne_finset_zero (s := {n}) fun m hm ↦ ?_
    have hne : m ≠ n := by simpa using hm
    simp [hne]
  have hsum_succ : Summable fun m : ℕ ↦
      (if h : m = n + 1 then
        ((n + 1 : ℝ)) *
          ∫ q in D.boundarySet,
            ∫ p in {p : EuclideanSpace ℝ (Fin d) | 0 < ⟪p, D.outwardNormal q⟫_ℝ},
              (invMass * ⟪p, D.outwardNormal q⟫_ℝ) * (h ▸ f t m) (appendParticle x (q, p))
            ∂volume ∂D.boundaryMeasure
       else 0) := by
    refine summable_of_ne_finset_zero (s := {n + 1}) fun m hm ↦ ?_
    have hne : m ≠ n + 1 := by simpa using hm
    simp [hne]
  obtain ⟨hg_out, hl_out, hin⟩ := hint t n x
  have hsplit_bf :
      boundaryFluxTerm D invMass f1Reservoir (f t) n x =
      ((n + 1 : ℝ)) *
        (∫ q in D.boundarySet,
          ∫ p in {p : EuclideanSpace ℝ (Fin d) | 0 < ⟪p, D.outwardNormal q⟫_ℝ},
            (invMass * ⟪p, D.outwardNormal q⟫_ℝ) * f t (n + 1) (appendParticle x (q, p))
          ∂volume ∂D.boundaryMeasure) -
      ((n + 1 : ℝ)) *
        (∫ q in D.boundarySet,
          ∫ p in {p : EuclideanSpace ℝ (Fin d) | 0 < ⟪p, D.outwardNormal q⟫_ℝ},
            (invMass * ⟪p, D.outwardNormal q⟫_ℝ) * (f t n x * f1Reservoir (q, -p))
          ∂volume ∂D.boundaryMeasure) := by
    rw [boundaryFluxTerm_def, ← mul_sub]
    congr 1
    rw [← integral_sub hg_out hl_out]
    refine setIntegral_congr_fun hD_meas fun q hq ↦ ?_
    obtain ⟨hgp, hlp⟩ := hin q hq
    rw [← integral_sub hgp hlp]
    refine setIntegral_congr_fun
      (measurableSet_lt measurable_const
        (Continuous.measurable (continuous_id.inner continuous_const))) fun p _ ↦ ?_
    ring
  have hQ_eq : (∑' m : ℕ, Q n m (f t m) x) =
      meanFieldTerm V Sc f2Cond (f t) n x +
        boundaryFluxTerm D invMass f1Reservoir (f t) n x := by
    simp only [Q]
    rw [hsum_nn.tsum_add hsum_succ, tsum_eq_single n (fun m hne ↦ by simp [hne]),
      tsum_eq_single (n + 1) (fun m hne ↦ by simp [hne])]
    simp only [↓reduceDIte, meanFieldTerm_def, hsplit_bf]
    ring
  rw [hQ_eq, sub_neg_eq_add]

/-- Recovery of the Bergmann--Lebowitz open-system master equation (`\label{liouvext}`,
lines 537--539) within `SatisfiesGeneralMasterEq` with transport $\mathcal{A}_n = -\Lambda_n$
and coupling $\mathcal{Q} = \mathrm{blCouplingOp}\,K$. -/
theorem bergmannLebowitz_recovers_generalMasterEq {d : ℕ} (M : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (K : BLKernel d)
    (f : TimeGrandDensity (PhasePoint d))
    (hgain : ∀ (t : ℝ) (n : ℕ) (x : PhaseN d n), Summable fun m : ℕ ↦
      ∫ y : PhaseN d m, K n m x y * f t m y ∂(Measure.pi fun _ : Fin m ↦ volume)) :
    SatisfiesGeneralMasterEq (fun _ η x ↦ -liouvilleOp M V η x) (blCouplingOp K) f ↔
      ∀ (t : ℝ) (n : ℕ) (x : PhaseN d n),
        deriv (fun s ↦ f s n x) t + liouvilleOp M V (f t n) x =
          blGainOp K (f t) n x - blLossOp K (f t) n x := by
  refine forall₃_congr fun t n x ↦ ?_
  rw [couplingAction_blCouplingOp_eq K (f t) n x (hgain t n x), sub_neg_eq_add]

/-- Recovery of the overdamped $A + A \to A$ chemical diffusion master equation (`\label{CDME_n}`,
lines 549--551) within `SatisfiesGeneralMasterEq` with transport $\mathcal{A}_n = \mathcal{D}_n$
and coupling $\mathcal{Q} = \mathrm{cdmeCouplingAA}\,\mu\,\lambda$. -/
theorem cdmeAA_recovers_generalMasterEq {d : ℕ}
    (A : (n : ℕ) → ConfigN d n → Fin n → EuclideanSpace ℝ (Fin d))
    (D : (n : ℕ) → ConfigN d n → Fin n → Fin n → Matrix (Fin d) (Fin d) ℝ)
    (rate : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (f : TimeGrandDensity (EuclideanSpace ℝ (Fin d))) :
    SatisfiesGeneralMasterEq (fun n η q ↦ fpDiffusionOp (A n) (D n) η q)
      (cdmeCouplingAA volume rate) f ↔
      ∀ (t : ℝ) (n : ℕ) (q : ConfigN d n),
        deriv (fun s ↦ f s n q) t - fpDiffusionOp (A n) (D n) (f t n) q =
          totalGainAA volume rate n (f t (n + 1)) q - totalLossAA volume rate n (f t n) q := by
  refine forall₃_congr fun t n q ↦ ?_
  rw [couplingAction_cdmeCouplingAA_eq]

/-- Recovery of the Klein--Kramers reaction-diffusion master equation
(`\label{eq:CDMEhydrogeneral}`, lines 559--561) within `SatisfiesGeneralMasterEq` with transport
$\mathcal{A}_n = \mathcal{K}_n$ and multi-reaction coupling
$\mathcal{Q}_{nm} = \sum_{r=1}^M \mathcal{Q}_{nm}^{(r)}$. -/
theorem langevinCDME_recovers_generalMasterEq {d M : ℕ} (m kBT : ℝ)
    (U : (n : ℕ) → ConfigN d n → ℝ)
    (fric : (n : ℕ) → ConfigN d n → Fin n → Fin n → Matrix (Fin d) (Fin d) ℝ)
    (Qrxn : Fin M → CouplingMatrix (PhasePoint d))
    (f : TimeGrandDensity (PhasePoint d))
    (hsumm : ∀ (t : ℝ) (n : ℕ) (x : PhaseN d n) (r : Fin M),
      Summable fun m' : ℕ ↦ Qrxn r n m' (f t m') x) :
    let Q : CouplingMatrix (PhasePoint d) := fun n m' η x ↦ ∑ r : Fin M, Qrxn r n m' η x
    SatisfiesGeneralMasterEq (fun n η x ↦ kleinKramersOp m kBT (U n) (fric n) η x) Q f ↔
      ∀ (t : ℝ) (n : ℕ) (x : PhaseN d n),
        deriv (fun s ↦ f s n x) t - kleinKramersOp m kBT (U n) (fric n) (f t n) x =
          ∑ r : Fin M, couplingAction (Qrxn r) (f t) n x := by
  intro Q
  refine forall₃_congr fun t n x ↦ ?_
  rw [couplingAction_def]
  have hQ_eq : (∑' m' : ℕ, Q n m' (f t m') x) =
      ∑ r : Fin M, couplingAction (Qrxn r) (f t) n x := by
    simp only [Q, couplingAction_def]
    exact Summable.tsum_finsetSum fun r _ ↦ hsumm t n x r
  rw [hQ_eq]

/-- Non-vacuous 3D ($d = 3$) witness on canonical carriers (`PhaseN 3 n`, `ballGaussGreenBundle3`,
`grandCanonicalDensity`, `maxwellBoltzmannDensity`) showing joint consistency of the Grand
Canonical Bergmann--Lebowitz stationarity, Maxwell--Boltzmann Klein--Kramers stationarity,
and Gauss--Green boundary domain hypotheses in three spatial dimensions. -/
theorem nonVacuous_3d_openSystem_witness :
    let D := ballGaussGreenBundle3 0 1
    let V : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 0
    let U : ConfigN 3 2 → ℝ := fun _ ↦ 0
    let K : BLKernel 3 := fun _ _ _ _ ↦ 0
    let fric : ConfigN 3 2 → Fin 2 → Fin 2 → Matrix (Fin 3) (Fin 3) ℝ := fun _ _ _ ↦ 1
    let x₀ : PhaseN 3 2 := fun i ↦
      (EuclideanSpace.single (Fin.ofNat 3 i.val) 1, EuclideanSpace.single 0 1)
    IsGaussGreenBoundaryDomain D.interiorSet D ∧
      SatisfiesBLFluxBalance 1 V 1 0 K ∧
      liouvilleOp 1 V (grandCanonicalDensity 1 V 1 0 1 2) x₀ = 0 ∧
      kleinKramersOp 1 1 U fric (maxwellBoltzmannDensity 1 1 1 U) x₀ = 0 := by
  intro D V U K fric x₀
  have hV_diff : Differentiable ℝ V := differentiable_const (0 : ℝ)
  have hU_diff : Differentiable ℝ U := differentiable_const (0 : ℝ)
  have hflux : SatisfiesBLFluxBalance 1 V 1 0 K := by
    intro n x
    dsimp [K]
    simp
  refine ⟨?_, hflux, ?_, ?_⟩
  · rw [ballGaussGreenBundle3_interiorSet]
    exact isGaussGreenBoundaryDomain_ball3 (0 : EuclideanSpace ℝ (Fin 3)) zero_lt_one
  · exact (grandCanonical_stationary_bergmannLebowitz one_ne_zero hV_diff
      (fun _ ↦ rfl) hflux
      (fun n m x ↦ by dsimp [K]; simp) (fun n m x ↦ by dsimp [K]; simp)
      (fun n x ↦ by dsimp [K]; simp) (fun n x ↦ by dsimp [K]; simp) 2 x₀).1
  · exact kleinKramersOp_maxwellBoltzmann_eq_zero one_ne_zero one_ne_zero 1
      hU_diff fric x₀

end Papers.arxiv_2403_14517
