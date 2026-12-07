module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shantanu Singh, Nikolaos Bekiaris-Liberis,
   "Numerical and Lyapunov-Based Investigation of the Effect of Stenosis on Blood Transport
   Stability Using a Control-Theoretic PDE Model of Cardiovascular Flow", arXiv:2408.01058,
   https://arxiv.org/abs/2408.01058v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_01058.HyperbolicDecay
public import Papers.arxiv_2408_01058.Linearization

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Lyapunov Exponential Stability of the Linearized Cardiovascular Blood-Flow System

This module synthesizes the linearized Riemann error PDE (`Linearization.lean`) and the weighted
quadratic Lyapunov integration-by-parts and Grönwall calculus (`QuadraticLyapunov.lean`,
`HyperbolicDecay.lean`) to formalize Section IV-A (Proposition IV.1,
eqs. (25)–(37)) and Section IV-B (eq. (38)) of Singh and Bekiaris-Liberis
(`arXiv:2408.01058v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2408_01058.ArteryParams.bloodFlowDissipationMatrix`: interior Lyapunov
  dissipation matrix $R(x, t)$ (eq. (32)) evaluated along a reference flow
  $(u^*, v^*)$, with entrywise formulas matching Section IV-B.
- `Papers.arxiv_2408_01058.ArteryParams.bloodFlow_linearized_exponential_stability`,
  `Papers.arxiv_2408_01058.ArteryParams.bloodFlow_linearized_exponential_stability_of_subcritical`
  (repaired Proposition IV.1): squared $L^2$ equivalence bounds,
  differential Lyapunov dissipation, Grönwall energy decay
  $\mathcal{V}(t) \le e^{-(\delta / M) t} \mathcal{V}(0)$, and $L^2$-norm exponential stability
  $\|e(\cdot, t)\|_{L^2} \le \sqrt{M / m}\,e^{-(\delta / (2 M)) t}\,\|e(\cdot, 0)\|_{L^2}$.
- `Papers.arxiv_2408_01058.ArteryParams.bloodFlow_linearized_stability_of_symmMinEig2`:
  Section IV-B minimum-eigenvalue criterion (eq. (38)), deriving
  $R(x, t) \ge \delta I$, the repaired scaled Loewner bound
  $R(x, t) \ge (\delta / M)\mathcal{P}(x)$, and exponential $L^2$ decay from
  $\delta / M \le \lambda_{\min}(R(x, t)) / M$.
- `Papers.arxiv_2408_01058.exists_abdominalAorta_reference_and_lyapunov_witness`:
  intended-domain joint satisfiability witness on the clinical abdominal aorta
  ($L = 0.06\,\mathrm{m}$, $r_0 = 0.55\,\mathrm{cm}$) with $p_1 = 1, p_2 = 0.98$, verifying all
  reference-trajectory, boundary, and matrix dissipation conditions simultaneously.
- `Papers.arxiv_2408_01058.exists_abdominalAorta_loewner_unscaled_counterexample`: concrete
  counterexample on the clinical abdominal-aorta weight parameters ($L = 0.06\,\mathrm{m}$,
  $p_1 = 1$, $p_2 = 0.98$, $\mu = 1$) refuting the unscaled bound
  $R(x, t) \ge \delta \mathcal{P}(x)$ in eq. (38).

## Source correspondence

Corresponds to `BloodFlow_Lyapunov_Numerical_Analysis.tex`
(`arXiv:2408.01058v1`), Section IV-A (Proposition IV.1, eqs. (25)–(37)) and Section IV-B
(eq. (38), lines 529–535).

## Formalization Notes

- Section IV-A, eq. (29) writes $m \|z\|_{L^2} \le \mathcal{V}(z) \le
  M \|z\|_{L^2}$ without the square on $\|z\|_{L^2}$; `bloodFlow_linearized_exponential_stability`
  uses the squared bounds $m \|e\|_{L^2}^2 \le \mathcal{V}(e) \le M \|e\|_{L^2}^2$.
- Section IV-B, eq. (38) deduces $R(x, t) \ge \delta \mathcal{P}(x)$ and
  exponential decay rate $\delta$ from $\lambda_{\min}(R) / M \ge \delta / M$;
  `bloodFlow_linearized_stability_of_symmMinEig2` establishes the valid inequalities
  $R(x, t) \ge \delta I$ and $R(x, t) \ge (\delta / M)\mathcal{P}(x)$ and $L^2$-norm decay rate
  $\delta / (2 M)$, while `exists_abdominalAorta_loewner_unscaled_counterexample` refutes
  $R(x, t) \ge \delta \mathcal{P}(x)$ on the clinical abdominal-aorta parameters.
-/

public section

namespace Papers.arxiv_2408_01058

open MeasureTheory Set Filter Topology Matrix

private lemma spaceTimeDomain_eq_prod (L : ℝ) :
    spaceTimeDomain L = Set.Icc 0 L ×ˢ Set.Ici 0 := by
  ext q; simp

/-! ### 1. Interior Lyapunov Dissipation Matrix $R(x, t)$ for Linearized Blood Flow -/

namespace ArteryParams

/-- Interior Lyapunov dissipation matrix
$R(x, t) = \mathcal{P}(x)\Gamma(x, t) + \Gamma(x, t)^\top \mathcal{P}(x) -
\frac{\mathrm{d}\mathcal{P}}{\mathrm{d}x}(x)\Lambda(x, t) -
\mathcal{P}(x)\frac{\partial \Lambda}{\partial x}(x, t)$ (eq. (32))
evaluated along a reference trajectory $(u^*, v^*)$. -/
noncomputable def bloodFlowDissipationMatrix (P : ArteryParams) (uRef vRef : ℝ × ℝ → ℝ)
    (p₁ p₂ μ x t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  dissipationMatrix p₁ p₂ μ
    (linearizedCharSpeed₁ uRef vRef x t)
    (linearizedCharSpeed₂ uRef vRef x t)
    (partialX P.L (fun q ↦ linearizedCharSpeed₁ uRef vRef q.1 q.2) x t)
    (partialX P.L (fun q ↦ linearizedCharSpeed₂ uRef vRef q.1 q.2) x t)
    (P.linearizedReactionMatrix uRef vRef x t) x

/-- Definitional unfolding of `bloodFlowDissipationMatrix`. -/
theorem bloodFlowDissipationMatrix_def (P : ArteryParams) (uRef vRef : ℝ × ℝ → ℝ)
    (p₁ p₂ μ x t : ℝ) :
    P.bloodFlowDissipationMatrix uRef vRef p₁ p₂ μ x t =
      dissipationMatrix p₁ p₂ μ
        (linearizedCharSpeed₁ uRef vRef x t)
        (linearizedCharSpeed₂ uRef vRef x t)
        (partialX P.L (fun q ↦ linearizedCharSpeed₁ uRef vRef q.1 q.2) x t)
        (partialX P.L (fun q ↦ linearizedCharSpeed₂ uRef vRef q.1 q.2) x t)
        (P.linearizedReactionMatrix uRef vRef x t) x := by rfl

/-- Symmetry of `bloodFlowDissipationMatrix`. -/
theorem isSymm_bloodFlowDissipationMatrix (P : ArteryParams) (uRef vRef : ℝ × ℝ → ℝ)
    (p₁ p₂ μ x t : ℝ) :
    (P.bloodFlowDissipationMatrix uRef vRef p₁ p₂ μ x t).IsSymm := by
  rw [P.bloodFlowDissipationMatrix_def]
  exact isSymm_dissipationMatrix _ _ _ _ _ _ _ _ _

@[simp, grind =] theorem bloodFlowDissipationMatrix_zero_zero (P : ArteryParams)
    (uRef vRef : ℝ × ℝ → ℝ) (p₁ p₂ μ x t : ℝ) :
    P.bloodFlowDissipationMatrix uRef vRef p₁ p₂ μ x t 0 0 =
      p₁ * Real.exp (-μ * x) *
        (2 * P.linearizedReactionMatrix uRef vRef x t 0 0 +
          μ * linearizedCharSpeed₁ uRef vRef x t -
          partialX P.L (fun q ↦ linearizedCharSpeed₁ uRef vRef q.1 q.2) x t) := by
  rw [bloodFlowDissipationMatrix_def, dissipationMatrix_apply_zero_zero]

@[simp, grind =] theorem bloodFlowDissipationMatrix_zero_one (P : ArteryParams)
    (uRef vRef : ℝ × ℝ → ℝ) (p₁ p₂ μ x t : ℝ) :
    P.bloodFlowDissipationMatrix uRef vRef p₁ p₂ μ x t 0 1 =
      p₁ * Real.exp (-μ * x) * P.linearizedReactionMatrix uRef vRef x t 0 1 +
        p₂ * Real.exp (μ * x) * P.linearizedReactionMatrix uRef vRef x t 1 0 := by
  rw [bloodFlowDissipationMatrix_def, dissipationMatrix_apply_zero_one]

@[simp, grind =] theorem bloodFlowDissipationMatrix_one_zero (P : ArteryParams)
    (uRef vRef : ℝ × ℝ → ℝ) (p₁ p₂ μ x t : ℝ) :
    P.bloodFlowDissipationMatrix uRef vRef p₁ p₂ μ x t 1 0 =
      p₁ * Real.exp (-μ * x) * P.linearizedReactionMatrix uRef vRef x t 0 1 +
        p₂ * Real.exp (μ * x) * P.linearizedReactionMatrix uRef vRef x t 1 0 := by
  rw [bloodFlowDissipationMatrix_def, dissipationMatrix_apply_one_zero]

@[simp, grind =] theorem bloodFlowDissipationMatrix_one_one (P : ArteryParams)
    (uRef vRef : ℝ × ℝ → ℝ) (p₁ p₂ μ x t : ℝ) :
    P.bloodFlowDissipationMatrix uRef vRef p₁ p₂ μ x t 1 1 =
      p₂ * Real.exp (μ * x) *
        (2 * P.linearizedReactionMatrix uRef vRef x t 1 1 -
          μ * linearizedCharSpeed₂ uRef vRef x t -
          partialX P.L (fun q ↦ linearizedCharSpeed₂ uRef vRef q.1 q.2) x t) := by
  rw [bloodFlowDissipationMatrix_def, dissipationMatrix_apply_one_one]

/-! ### 2. Proposition IV.1 (Repaired): Exponential $L^2$ Stability of Linearized Blood Flow -/

/-- **Proposition IV.1 (Repaired)**: Let $(u^*, v^*) \in
C^1([0, L] \times [0, \infty); \Omega_{\mathrm{R}})$ be a subcritical reference trajectory
satisfying $\partial_v G(u^*(L, t), v^*(L, t)) \ne 0$, and
let $(e_u, e_v)$ be a $C^1$ solution of the linearized error PDE
satisfying the linearized inlet and outlet boundary conditions. If positive constants $p_1, p_2,
\delta$ and $\mu \in \mathbb{R}$ satisfy
the boundary and interior dissipation conditions (25)–(27), then for all $t \ge 0$:
1. $m \|e(\cdot, t)\|_{L^2}^2 \le \mathcal{V}(e(\cdot, t)) \le M \|e(\cdot, t)\|_{L^2}^2$,
2. $\frac{\mathrm{d}}{\mathrm{d}t}\mathcal{V}(e(\cdot, t)) \le -\delta \|e(\cdot, t)\|_{L^2}^2$,
3. $\mathcal{V}(e(\cdot, t)) \le e^{-(\delta / M) t} \mathcal{V}(e(\cdot, 0))$, and
4. $\|e(\cdot, t)\|_{L^2} \le \sqrt{M / m}\,e^{-(\delta / (2 M)) t}\,\|e(\cdot, 0)\|_{L^2}$. -/
theorem bloodFlow_linearized_exponential_stability (P : ArteryParams)
    {uRef vRef eU eV : ℝ × ℝ → ℝ} {p₁ p₂ μ δ : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hδ : 0 < δ)
    (hu_cd : ContDiffOn ℝ 1 uRef (spaceTimeDomain P.L))
    (hv_cd : ContDiffOn ℝ 1 vRef (spaceTimeDomain P.L))
    (hΩ : ∀ x ∈ Set.Icc 0 P.L, ∀ t ∈ Set.Ici 0,
      (uRef (x, t), vRef (x, t)) ∈ riemannSubcriticalDomain)
    (hGv : ∀ t ∈ Set.Ici (0 : ℝ),
      P.stenosisBoundaryDerivV (uRef (P.L, t)) (vRef (P.L, t)) ≠ 0)
    (he_sol : P.IsLinearizedErrorSol uRef vRef eU eV)
    (hbc₀ : LinearizedInletBC uRef vRef eU eV)
    (hbcL : P.LinearizedOutletBC uRef vRef eU eV)
    (hcond₁ : ∀ t ∈ Set.Ici (0 : ℝ),
      |linearizedCharSpeed₂ uRef vRef 0 t| / linearizedCharSpeed₁ uRef vRef 0 t ≤ p₂ / p₁)
    (hcond₂ : ∀ t ∈ Set.Ici (0 : ℝ),
      Real.exp (2 * μ * P.L) *
        (p₂ * |linearizedCharSpeed₂ uRef vRef P.L t| /
          (p₁ * linearizedCharSpeed₁ uRef vRef P.L t)) *
        P.outletReflectionCoeff uRef vRef t ^ 2 ≤ 1)
    (hR_psd : ∀ x ∈ Set.Icc 0 P.L, ∀ t ∈ Set.Ici 0,
      (P.bloodFlowDissipationMatrix uRef vRef p₁ p₂ μ x t -
        δ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef) :
    ∀ t ∈ Set.Ici (0 : ℝ),
      lyapunovMinWeight P.L p₁ p₂ μ *
          spatialL2Norm P.L (fun x ↦ eU (x, t)) (fun x ↦ eV (x, t)) ^ 2 ≤
        lyapunovFunctional P.L p₁ p₂ μ (fun x ↦ eU (x, t)) (fun x ↦ eV (x, t)) ∧
      lyapunovFunctional P.L p₁ p₂ μ (fun x ↦ eU (x, t)) (fun x ↦ eV (x, t)) ≤
        lyapunovMaxWeight P.L p₁ p₂ μ *
          spatialL2Norm P.L (fun x ↦ eU (x, t)) (fun x ↦ eV (x, t)) ^ 2 ∧
      derivWithin
          (fun τ ↦ lyapunovFunctional P.L p₁ p₂ μ (fun x ↦ eU (x, τ)) (fun x ↦ eV (x, τ)))
          (Set.Ici 0) t ≤
        -δ * spatialL2Norm P.L (fun x ↦ eU (x, t)) (fun x ↦ eV (x, t)) ^ 2 ∧
      lyapunovFunctional P.L p₁ p₂ μ (fun x ↦ eU (x, t)) (fun x ↦ eV (x, t)) ≤
        Real.exp (-(δ / lyapunovMaxWeight P.L p₁ p₂ μ) * t) *
          lyapunovFunctional P.L p₁ p₂ μ (fun x ↦ eU (x, 0)) (fun x ↦ eV (x, 0)) ∧
      spatialL2Norm P.L (fun x ↦ eU (x, t)) (fun x ↦ eV (x, t)) ≤
        Real.sqrt (lyapunovMaxWeight P.L p₁ p₂ μ / lyapunovMinWeight P.L p₁ p₂ μ) *
          Real.exp (-(δ / (2 * lyapunovMaxWeight P.L p₁ p₂ μ)) * t) *
          spatialL2Norm P.L (fun x ↦ eU (x, 0)) (fun x ↦ eV (x, 0)) := by
  have hst := spaceTimeDomain_eq_prod P.L
  have hu_cd' : ContDiffOn ℝ 1 uRef (Set.Icc 0 P.L ×ˢ Set.Ici 0) := hst ▸ hu_cd
  have hv_cd' : ContDiffOn ℝ 1 vRef (Set.Icc 0 P.L ×ˢ Set.Ici 0) := hst ▸ hv_cd
  let Λ₁ : ℝ × ℝ → ℝ := fun q ↦ linearizedCharSpeed₁ uRef vRef q.1 q.2
  let Λ₂ : ℝ × ℝ → ℝ := fun q ↦ linearizedCharSpeed₂ uRef vRef q.1 q.2
  let Γ₁₁ : ℝ × ℝ → ℝ := fun q ↦ P.linearizedReactionMatrix uRef vRef q.1 q.2 0 0
  let Γ₁₂ : ℝ × ℝ → ℝ := fun q ↦ P.linearizedReactionMatrix uRef vRef q.1 q.2 0 1
  let Γ₂₁ : ℝ × ℝ → ℝ := fun q ↦ P.linearizedReactionMatrix uRef vRef q.1 q.2 1 0
  let Γ₂₂ : ℝ × ℝ → ℝ := fun q ↦ P.linearizedReactionMatrix uRef vRef q.1 q.2 1 1
  have hΛ₁_cd : ContDiffOn ℝ 1 Λ₁ (Set.Icc 0 P.L ×ˢ Set.Ici 0) :=
    contDiffOn_linearizedCharSpeed₁ hu_cd' hv_cd'
  have hΛ₂_cd : ContDiffOn ℝ 1 Λ₂ (Set.Icc 0 P.L ×ˢ Set.Ici 0) :=
    contDiffOn_linearizedCharSpeed₂ hu_cd' hv_cd'
  have hΛ₁_pos : ∀ x ∈ Set.Icc 0 P.L, ∀ t ∈ Set.Ici 0, 0 < Λ₁ (x, t) :=
    fun x hx t ht ↦ (linearizedCharSpeed₂_lt_zero_and_zero_lt_linearizedCharSpeed₁ (hΩ x hx t ht)).2
  have hΛ₂_neg : ∀ x ∈ Set.Icc 0 P.L, ∀ t ∈ Set.Ici 0, Λ₂ (x, t) < 0 :=
    fun x hx t ht ↦ (linearizedCharSpeed₂_lt_zero_and_zero_lt_linearizedCharSpeed₁ (hΩ x hx t ht)).1
  have hne : ∀ q ∈ spaceTimeDomain P.L, uRef q ≠ vRef q := by
    intro q hq
    rcases mem_spaceTimeDomain.mp hq with ⟨hq1, hq2⟩
    exact sub_ne_zero.mp (sub_pos_of_mem_riemannSubcriticalDomain (hΩ q.1 hq1 q.2 hq2)).ne'
  have hΓ₁₁ : ContinuousOn Γ₁₁ (Set.Icc 0 P.L ×ˢ Set.Ici 0) :=
    hst ▸ P.continuousOn_linearizedReactionMatrix_apply hu_cd hv_cd hne 0 0
  have hΓ₁₂ : ContinuousOn Γ₁₂ (Set.Icc 0 P.L ×ˢ Set.Ici 0) :=
    hst ▸ P.continuousOn_linearizedReactionMatrix_apply hu_cd hv_cd hne 0 1
  have hΓ₂₁ : ContinuousOn Γ₂₁ (Set.Icc 0 P.L ×ˢ Set.Ici 0) :=
    hst ▸ P.continuousOn_linearizedReactionMatrix_apply hu_cd hv_cd hne 1 0
  have hΓ₂₂ : ContinuousOn Γ₂₂ (Set.Icc 0 P.L ×ˢ Set.Ici 0) :=
    hst ▸ P.continuousOn_linearizedReactionMatrix_apply hu_cd hv_cd hne 1 1
  rcases (P.isLinearizedErrorSol_iff_components uRef vRef eU eV).mp he_sol with
    ⟨heU_cd, heV_cd, hpdeU, hpdeV⟩
  have heU_cd' : ContDiffOn ℝ 1 eU (Set.Icc 0 P.L ×ˢ Set.Ici 0) := hst ▸ heU_cd
  have heV_cd' : ContDiffOn ℝ 1 eV (Set.Icc 0 P.L ×ˢ Set.Ici 0) := hst ▸ heV_cd
  have hpde₁ : ∀ x ∈ Set.Icc 0 P.L, ∀ t ∈ Set.Ici 0,
      derivWithin (fun s ↦ eU (x, s)) (Set.Ici 0) t +
        Λ₁ (x, t) * derivWithin (fun y ↦ eU (y, t)) (Set.Icc 0 P.L) x +
        Γ₁₁ (x, t) * eU (x, t) + Γ₁₂ (x, t) * eV (x, t) = 0 :=
    fun x hx t ht ↦ by simpa [Λ₁, Γ₁₁, Γ₁₂, partialT_def, partialX_def] using hpdeU x hx t ht
  have hpde₂ : ∀ x ∈ Set.Icc 0 P.L, ∀ t ∈ Set.Ici 0,
      derivWithin (fun s ↦ eV (x, s)) (Set.Ici 0) t +
        Λ₂ (x, t) * derivWithin (fun y ↦ eV (y, t)) (Set.Icc 0 P.L) x +
        Γ₂₁ (x, t) * eU (x, t) + Γ₂₂ (x, t) * eV (x, t) = 0 :=
    fun x hx t ht ↦ by simpa [Λ₂, Γ₂₁, Γ₂₂, partialT_def, partialX_def] using hpdeV x hx t ht
  have ha_eq : ∀ t ∈ Set.Ici (0 : ℝ),
      inletReflectionCoeff uRef vRef t = -Λ₂ (0, t) / Λ₁ (0, t) :=
    fun t _ ↦ inletReflectionCoeff_eq_neg_div uRef vRef t
  have hbc₀' : ∀ t ∈ Set.Ici (0 : ℝ), eU (0, t) = -inletReflectionCoeff uRef vRef t * eV (0, t) :=
    (linearizedInletBC_def uRef vRef eU eV).mp hbc₀
  have hbcL_res : ∀ t ∈ Set.Ici (0 : ℝ),
      P.stenosisBoundaryDerivU (uRef (P.L, t)) (vRef (P.L, t)) * eU (P.L, t) +
        P.stenosisBoundaryDerivV (uRef (P.L, t)) (vRef (P.L, t)) * eV (P.L, t) = 0 :=
    fun t ht ↦ (P.linearizedOutletBC_pointwise_iff (hGv t ht)).mpr
      ((P.linearizedOutletBC_def uRef vRef eU eV).mp hbcL t ht)
  have hbcL' : ∀ t ∈ Set.Ici (0 : ℝ),
      eV (P.L, t) = -P.outletReflectionCoeff uRef vRef t * eU (P.L, t) :=
    fun t ht ↦ (P.linearizedOutletBC_pointwise_iff (hGv t ht)).mp (hbcL_res t ht)
  have hR_psd' : ∀ x ∈ Set.Icc 0 P.L, ∀ t ∈ Set.Ici 0,
      (dissipationMatrix p₁ p₂ μ (Λ₁ (x, t)) (Λ₂ (x, t))
        (derivWithin (fun y ↦ Λ₁ (y, t)) (Set.Icc 0 P.L) x)
        (derivWithin (fun y ↦ Λ₂ (y, t)) (Set.Icc 0 P.L) x)
        !![Γ₁₁ (x, t), Γ₁₂ (x, t); Γ₂₁ (x, t), Γ₂₂ (x, t)] x -
        δ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef := by
    intro x hx t ht
    have hmat : !![Γ₁₁ (x, t), Γ₁₂ (x, t); Γ₂₁ (x, t), Γ₂₂ (x, t)] =
        P.linearizedReactionMatrix uRef vRef x t := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    have hR_eq : dissipationMatrix p₁ p₂ μ (Λ₁ (x, t)) (Λ₂ (x, t))
        (derivWithin (fun y ↦ Λ₁ (y, t)) (Set.Icc 0 P.L) x)
        (derivWithin (fun y ↦ Λ₂ (y, t)) (Set.Icc 0 P.L) x)
        !![Γ₁₁ (x, t), Γ₁₂ (x, t); Γ₂₁ (x, t), Γ₂₂ (x, t)] x =
        P.bloodFlowDissipationMatrix uRef vRef p₁ p₂ μ x t := by
      rw [hmat, bloodFlowDissipationMatrix_def, partialX_def, partialX_def]
    rw [hR_eq]; exact hR_psd x hx t ht
  intro t ht
  have heU_slice : ContinuousOn (fun x ↦ eU (x, t)) (Set.Icc 0 P.L) :=
    heU_cd'.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) fun _ hx ↦ ⟨hx, ht⟩
  have heV_slice : ContinuousOn (fun x ↦ eV (x, t)) (Set.Icc 0 P.L) :=
    heV_cd'.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) fun _ hx ↦ ⟨hx, ht⟩
  refine ⟨lyapunovMinWeight_mul_spatialL2Norm_sq_le P.hL.le hp₁ hp₂ heU_slice heV_slice,
    lyapunovFunctional_le_lyapunovMaxWeight_mul_spatialL2Norm_sq P.hL.le hp₁ hp₂
      heU_slice heV_slice,
    derivWithin_lyapunovFunctional_le_neg_mul_spatialL2Norm_sq P.hL hp₁ hΛ₁_cd hΛ₂_cd
      hΛ₁_pos hΛ₂_neg hΓ₁₁ hΓ₁₂ hΓ₂₁ hΓ₂₂ heU_cd' heV_cd' hpde₁ hpde₂ hbc₀' hbcL' ha_eq
      hcond₁ hcond₂ hR_psd' ht,
    lyapunovFunctional_le_exp_mul_init P.hL hp₁ hΛ₁_cd hΛ₂_cd
      hΛ₁_pos hΛ₂_neg hΓ₁₁ hΓ₁₂ hΓ₂₁ hΓ₂₂ heU_cd' heV_cd' hpde₁ hpde₂ hbc₀' hbcL' ha_eq
      hcond₁ hcond₂ hR_psd' hp₂ hδ.le ht,
    spatialL2Norm_le_sqrt_mul_exp_mul_init P.hL hp₁ hΛ₁_cd hΛ₂_cd
      hΛ₁_pos hΛ₂_neg hΓ₁₁ hΓ₁₂ hΓ₂₁ hΓ₂₂ heU_cd' heV_cd' hpde₁ hpde₂ hbc₀' hbcL' ha_eq
      hcond₁ hcond₂ hR_psd' hp₂ hδ ht⟩

/-- Physical-coordinate formulation of Proposition IV.1 starting directly from a $C^1$ reference
flow $(A^*, V^*)$ evolving inside the subcritical domain $\Omega$ with
$\partial_v G(u^*(L, t), v^*(L, t)) \ne 0$. -/
theorem bloodFlow_linearized_exponential_stability_of_subcritical (P : ArteryParams)
    {AStar VStar eU eV : ℝ × ℝ → ℝ} {p₁ p₂ μ δ : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hδ : 0 < δ)
    (hA_cd : ContDiffOn ℝ 1 AStar (spaceTimeDomain P.L))
    (hV_cd : ContDiffOn ℝ 1 VStar (spaceTimeDomain P.L))
    (hΩ_AV : ∀ x ∈ Set.Icc 0 P.L, ∀ t ∈ Set.Ici 0,
      (AStar (x, t), VStar (x, t)) ∈ P.subcriticalDomain)
    (hGv : ∀ t ∈ Set.Ici (0 : ℝ),
      P.stenosisBoundaryDerivV (P.riemannU (AStar (P.L, t)) (VStar (P.L, t)))
        (P.riemannV (AStar (P.L, t)) (VStar (P.L, t))) ≠ 0)
    (he_sol : P.IsLinearizedErrorSol (fun q ↦ P.riemannU (AStar q) (VStar q))
      (fun q ↦ P.riemannV (AStar q) (VStar q)) eU eV)
    (hbc₀ : LinearizedInletBC (fun q ↦ P.riemannU (AStar q) (VStar q))
      (fun q ↦ P.riemannV (AStar q) (VStar q)) eU eV)
    (hbcL : P.LinearizedOutletBC (fun q ↦ P.riemannU (AStar q) (VStar q))
      (fun q ↦ P.riemannV (AStar q) (VStar q)) eU eV)
    (hcond₁ : ∀ t ∈ Set.Ici (0 : ℝ),
      |linearizedCharSpeed₂ (fun q ↦ P.riemannU (AStar q) (VStar q))
          (fun q ↦ P.riemannV (AStar q) (VStar q)) 0 t| /
        linearizedCharSpeed₁ (fun q ↦ P.riemannU (AStar q) (VStar q))
          (fun q ↦ P.riemannV (AStar q) (VStar q)) 0 t ≤ p₂ / p₁)
    (hcond₂ : ∀ t ∈ Set.Ici (0 : ℝ),
      Real.exp (2 * μ * P.L) *
        (p₂ * |linearizedCharSpeed₂ (fun q ↦ P.riemannU (AStar q) (VStar q))
            (fun q ↦ P.riemannV (AStar q) (VStar q)) P.L t| /
          (p₁ * linearizedCharSpeed₁ (fun q ↦ P.riemannU (AStar q) (VStar q))
            (fun q ↦ P.riemannV (AStar q) (VStar q)) P.L t)) *
        P.outletReflectionCoeff (fun q ↦ P.riemannU (AStar q) (VStar q))
          (fun q ↦ P.riemannV (AStar q) (VStar q)) t ^ 2 ≤ 1)
    (hR_psd : ∀ x ∈ Set.Icc 0 P.L, ∀ t ∈ Set.Ici 0,
      (P.bloodFlowDissipationMatrix (fun q ↦ P.riemannU (AStar q) (VStar q))
        (fun q ↦ P.riemannV (AStar q) (VStar q)) p₁ p₂ μ x t -
        δ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef) :
    ∀ t ∈ Set.Ici (0 : ℝ),
      spatialL2Norm P.L (fun x ↦ eU (x, t)) (fun x ↦ eV (x, t)) ≤
        Real.sqrt (lyapunovMaxWeight P.L p₁ p₂ μ / lyapunovMinWeight P.L p₁ p₂ μ) *
          Real.exp (-(δ / (2 * lyapunovMaxWeight P.L p₁ p₂ μ)) * t) *
          spatialL2Norm P.L (fun x ↦ eU (x, 0)) (fun x ↦ eV (x, 0)) := by
  let uRef : ℝ × ℝ → ℝ := fun q ↦ P.riemannU (AStar q) (VStar q)
  let vRef : ℝ × ℝ → ℝ := fun q ↦ P.riemannV (AStar q) (VStar q)
  have hA_pos : ∀ q ∈ spaceTimeDomain P.L, 0 < AStar q := by
    intro q hq
    rcases mem_spaceTimeDomain.mp hq with ⟨hq1, hq2⟩
    exact (P.mem_subcriticalDomain.mp (hΩ_AV q.1 hq1 q.2 hq2)).1
  have hu_eq : uRef = fun q ↦ VStar q + 2 * Real.sqrt (2 * P.β / (P.ρ * P.A₀)) *
      AStar q ^ ((1 : ℝ) / 4) := by
    ext q; exact P.riemannU_eq_formula (AStar q) (VStar q)
  have hv_eq : vRef = fun q ↦ VStar q - 2 * Real.sqrt (2 * P.β / (P.ρ * P.A₀)) *
      AStar q ^ ((1 : ℝ) / 4) := by
    ext q; exact P.riemannV_eq_formula (AStar q) (VStar q)
  have hpow_cd : ContDiffOn ℝ 1 (fun q ↦ AStar q ^ ((1 : ℝ) / 4)) (spaceTimeDomain P.L) :=
    fun q hq ↦ (Real.contDiffAt_rpow_const_of_ne (hA_pos q hq).ne').comp_contDiffWithinAt q
      (hA_cd q hq)
  have hu_cd : ContDiffOn ℝ 1 uRef (spaceTimeDomain P.L) := by
    rw [hu_eq]; exact hV_cd.add (contDiffOn_const.mul hpow_cd)
  have hv_cd : ContDiffOn ℝ 1 vRef (spaceTimeDomain P.L) := by
    rw [hv_eq]; exact hV_cd.sub (contDiffOn_const.mul hpow_cd)
  exact fun t ht ↦ (P.bloodFlow_linearized_exponential_stability hp₁ hp₂ hδ hu_cd hv_cd
    (fun x hx t ht ↦ P.riemann_mem_riemannSubcriticalDomain (hΩ_AV x hx t ht))
    hGv he_sol hbc₀ hbcL hcond₁ hcond₂ hR_psd t ht).2.2.2.2

/-! ### 3. Section IV-B Minimum-Eigenvalue Stability Criterion -/

/-- **Section IV-B Criterion (Repaired, eq. (38))**: If
$\delta / M \le \lambda_{\min}(R(x, t)) / M$ for all $x \in [0, L]$ and $t \ge 0$ with
$M \ge \max_{x \in [0, L]} \lambda_{\max}(\mathcal{P}(x))$, then $R(x, t) \ge \delta I$,
$R(x, t) \ge (\delta / M)\mathcal{P}(x)$, and the linearized blood-flow error system is
exponentially stable in $L^2$ with decay rate $\delta / (2 M)$. -/
theorem bloodFlow_linearized_stability_of_symmMinEig2 (P : ArteryParams)
    {uRef vRef eU eV : ℝ × ℝ → ℝ} {p₁ p₂ μ δ M : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hδ : 0 < δ)
    (hM_ge : lyapunovMaxWeight P.L p₁ p₂ μ ≤ M)
    (hu_cd : ContDiffOn ℝ 1 uRef (spaceTimeDomain P.L))
    (hv_cd : ContDiffOn ℝ 1 vRef (spaceTimeDomain P.L))
    (hΩ : ∀ x ∈ Set.Icc 0 P.L, ∀ t ∈ Set.Ici 0,
      (uRef (x, t), vRef (x, t)) ∈ riemannSubcriticalDomain)
    (hGv : ∀ t ∈ Set.Ici (0 : ℝ),
      P.stenosisBoundaryDerivV (uRef (P.L, t)) (vRef (P.L, t)) ≠ 0)
    (he_sol : P.IsLinearizedErrorSol uRef vRef eU eV)
    (hbc₀ : LinearizedInletBC uRef vRef eU eV)
    (hbcL : P.LinearizedOutletBC uRef vRef eU eV)
    (hcond₁ : ∀ t ∈ Set.Ici (0 : ℝ),
      |linearizedCharSpeed₂ uRef vRef 0 t| / linearizedCharSpeed₁ uRef vRef 0 t ≤ p₂ / p₁)
    (hcond₂ : ∀ t ∈ Set.Ici (0 : ℝ),
      Real.exp (2 * μ * P.L) *
        (p₂ * |linearizedCharSpeed₂ uRef vRef P.L t| /
          (p₁ * linearizedCharSpeed₁ uRef vRef P.L t)) *
        P.outletReflectionCoeff uRef vRef t ^ 2 ≤ 1)
    (heig : ∀ x ∈ Set.Icc 0 P.L, ∀ t ∈ Set.Ici 0,
      δ / M ≤ symmMinEig2 (P.bloodFlowDissipationMatrix uRef vRef p₁ p₂ μ x t) / M) :
    (∀ x ∈ Set.Icc 0 P.L, ∀ t ∈ Set.Ici 0,
      (P.bloodFlowDissipationMatrix uRef vRef p₁ p₂ μ x t -
        δ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef) ∧
    (∀ x ∈ Set.Icc 0 P.L, ∀ t ∈ Set.Ici 0,
      (P.bloodFlowDissipationMatrix uRef vRef p₁ p₂ μ x t -
        (δ / M) • lyapunovWeightMatrix p₁ p₂ μ x).PosSemidef) ∧
    (∀ t ∈ Set.Ici (0 : ℝ),
      spatialL2Norm P.L (fun x ↦ eU (x, t)) (fun x ↦ eV (x, t)) ≤
        Real.sqrt (lyapunovMaxWeight P.L p₁ p₂ μ / lyapunovMinWeight P.L p₁ p₂ μ) *
          Real.exp (-(δ / (2 * lyapunovMaxWeight P.L p₁ p₂ μ)) * t) *
          spatialL2Norm P.L (fun x ↦ eU (x, 0)) (fun x ↦ eV (x, 0))) := by
  have hM_pos : 0 < M := lt_of_lt_of_le (lyapunovMaxWeight_pos P.L p₂ μ hp₁) hM_ge
  have hR_psd : ∀ x ∈ Set.Icc 0 P.L, ∀ t ∈ Set.Ici 0,
      (P.bloodFlowDissipationMatrix uRef vRef p₁ p₂ μ x t -
        δ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef := fun x hx t ht ↦
    posSemidef_sub_smul_one_of_div_le_div
      (P.isSymm_bloodFlowDissipationMatrix uRef vRef p₁ p₂ μ x t) hM_pos (heig x hx t ht)
  refine ⟨hR_psd, fun x hx t ht ↦
      posSemidef_sub_div_smul_lyapunovWeightMatrix
        (P.isSymm_bloodFlowDissipationMatrix uRef vRef p₁ p₂ μ x t) hp₁ hp₂.le hδ.le hM_ge
        (heig x hx t ht) hx,
    fun t ht ↦ (P.bloodFlow_linearized_exponential_stability hp₁ hp₂ hδ hu_cd hv_cd hΩ
      hGv he_sol hbc₀ hbcL hcond₁ hcond₂ hR_psd t ht).2.2.2.2⟩

end ArteryParams

/-! ### 4. Clinical Abdominal-Aorta Non-Vacuity Witness and Loewner Counterexample -/

private lemma exp_small_pos_le_inv {y : ℝ} (hy : y < 1) : Real.exp y ≤ (1 - y)⁻¹ := by
  have hpos : 0 < 1 - y := sub_pos.mpr hy
  have h1 : 1 - y ≤ (Real.exp y)⁻¹ := by
    rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-y)]
  exact le_inv_of_le_inv₀ hpos h1

private lemma exp_small_neg_ge {y : ℝ} : 1 - y ≤ Real.exp (-y) := by
  linarith [Real.add_one_le_exp (-y)]

private lemma invRiemannA_at_one_zero (P : ArteryParams) :
    P.invRiemannA 1 0 = P.ρ ^ 2 * P.A₀ ^ 2 / ((4 : ℝ) ^ 5 * P.β ^ 2) := by
  rw [P.invRiemannA_eq_fourth_pow]
  have hw4 : (8 * P.waveSpeedFactor) ^ 4 = (4 : ℝ) ^ 5 * P.β ^ 2 / (P.ρ ^ 2 * P.A₀ ^ 2) := by
    calc (8 * P.waveSpeedFactor) ^ 4 = (64 : ℝ) ^ 2 * (P.waveSpeedFactor ^ 2) ^ 2 := by ring
      _ = (64 : ℝ) ^ 2 * (P.β / (2 * P.ρ * P.A₀)) ^ 2 := by rw [P.waveSpeedFactor_sq]
      _ = (4 : ℝ) ^ 5 * P.β ^ 2 / (P.ρ ^ 2 * P.A₀ ^ 2) := by ring
  rw [div_pow, hw4]
  have hβ := P.hβ.ne'; have hρ := P.hρ.ne'; have hA₀ := P.hA₀.ne'
  field_simp; ring

private lemma invRiemannA_at_two_zero (P : ArteryParams) :
    P.invRiemannA 2 0 = 16 * (P.ρ ^ 2 * P.A₀ ^ 2 / ((4 : ℝ) ^ 5 * P.β ^ 2)) := by
  rw [P.invRiemannA_eq_fourth_pow]
  have hw4 : (8 * P.waveSpeedFactor) ^ 4 = (4 : ℝ) ^ 5 * P.β ^ 2 / (P.ρ ^ 2 * P.A₀ ^ 2) := by
    calc (8 * P.waveSpeedFactor) ^ 4 = (64 : ℝ) ^ 2 * (P.waveSpeedFactor ^ 2) ^ 2 := by ring
      _ = (64 : ℝ) ^ 2 * (P.β / (2 * P.ρ * P.A₀)) ^ 2 := by rw [P.waveSpeedFactor_sq]
      _ = (4 : ℝ) ^ 5 * P.β ^ 2 / (P.ρ ^ 2 * P.A₀ ^ 2) := by ring
  rw [div_pow, hw4]
  have hβ := P.hβ.ne'; have hρ := P.hρ.ne'; have hA₀ := P.hA₀.ne'
  field_simp; ring

private lemma invRiemannV_eval (P : ArteryParams) {u v : ℝ} (huv : v ≤ u) :
    invRiemannV u v = (u + v) / 2 := by
  have hU := P.riemannU_invRiemann huv
  have hV := P.riemannV_invRiemann huv
  rw [P.riemannU_eq_formula] at hU
  rw [P.riemannV_eq_formula] at hV
  linarith

private lemma thirty_two_mul_arterialPressure_invRiemann (P : ArteryParams) {u v : ℝ}
    (huv : v ≤ u) :
    32 * P.arterialPressure (P.invRiemannA u v) =
      P.ρ * (u - v) ^ 2 - 32 * P.β / Real.sqrt P.A₀ := by
  have hsq : Real.sqrt (P.invRiemannA u v) = (P.ρ * P.A₀ / (32 * P.β)) * (u - v) ^ 2 := by
    have hpos : 0 ≤ (P.ρ * P.A₀ / (32 * P.β)) * (u - v) ^ 2 := by
      have hρ := P.hρ.le; have hA₀ := P.hA₀.le; have hβ := P.hβ.le; positivity
    rw [← Real.sqrt_sq hpos]; congr 1
    have hinv : P.invRiemannA u v =
        (P.ρ ^ 2 * P.A₀ ^ 2 / ((4 : ℝ) ^ 5 * P.β ^ 2)) * (u - v) ^ 4 := by
      have hw : P.waveSpeed (P.invRiemannA u v) = (u - v) / 8 := P.waveSpeed_invRiemannA huv
      have hsqw := P.waveSpeed_sq (by
        rw [P.invRiemannA_eq_fourth_pow]
        have hw_pos := P.waveSpeedFactor_pos
        positivity : 0 ≤ P.invRiemannA u v)
      rw [hw] at hsqw
      have hβ := P.hβ.ne'; have hρ := P.hρ.ne'; have hA₀ := P.hA₀.ne'
      have hsqA : Real.sqrt (P.invRiemannA u v) =
          (2 * P.ρ * P.A₀ / P.β) * ((u - v) / 8) ^ 2 := by
        field_simp at hsqw ⊢; linarith
      calc P.invRiemannA u v = Real.sqrt (P.invRiemannA u v) ^ 2 :=
            (Real.sq_sqrt (by
              rw [P.invRiemannA_eq_fourth_pow]
              have hw_pos := P.waveSpeedFactor_pos
              positivity)).symm
        _ = ((2 * P.ρ * P.A₀ / P.β) * ((u - v) / 8) ^ 2) ^ 2 := by rw [hsqA]
        _ = (P.ρ ^ 2 * P.A₀ ^ 2 / ((4 : ℝ) ^ 5 * P.β ^ 2)) * (u - v) ^ 4 := by ring
    rw [hinv]; ring
  rw [P.arterialPressure_def, hsq]
  have hA₀_sq : Real.sqrt P.A₀ ^ 2 = P.A₀ := Real.sq_sqrt P.hA₀.le
  have hA₀_sqrt_ne := (Real.sqrt_pos.mpr P.hA₀).ne'
  have hβ := P.hβ.ne'; have hA₀_ne := P.hA₀.ne'
  calc 32 * ((P.β / P.A₀) * ((P.ρ * P.A₀ / (32 * P.β)) * (u - v) ^ 2 - Real.sqrt P.A₀))
      = (P.A₀ * P.ρ * (u - v) ^ 2 - 32 * P.β * Real.sqrt P.A₀) / P.A₀ := by field_simp
    _ = P.ρ * (u - v) ^ 2 - 32 * P.β * Real.sqrt P.A₀ / P.A₀ := by
        rw [sub_div]; congr 1; field_simp
    _ = P.ρ * (u - v) ^ 2 - 32 * P.β * Real.sqrt P.A₀ / (Real.sqrt P.A₀ ^ 2) := by rw [hA₀_sq]
    _ = P.ρ * (u - v) ^ 2 - 32 * P.β / Real.sqrt P.A₀ := by field_simp

private lemma d₁Coeff_formula (P : ArteryParams) :
    P.d₁Coeff = P.RT * P.ρ ^ 2 * P.A₀ ^ 2 / ((4 : ℝ) ^ 3 * P.β ^ 2) := by
  have h01 := P.stenosisBoundaryG_eq_32_mul_physicalStenosisDropResidual_invRiemann 0 (-1)
  have h10 := P.stenosisBoundaryG_eq_32_mul_physicalStenosisDropResidual_invRiemann 1 0
  rw [P.stenosisBoundaryG_def, P.physicalStenosisDropResidual_def] at h01 h10
  simp only [mul_sub] at h01 h10
  rw [thirty_two_mul_arterialPressure_invRiemann P zero_le_one, invRiemannA_at_one_zero,
    (invRiemannV_eval P zero_le_one)] at h10
  rw [thirty_two_mul_arterialPressure_invRiemann P (by norm_num),
    (invRiemannV_eval P (by norm_num))] at h01
  have hinv01 : P.invRiemannA 0 (-1) = P.ρ ^ 2 * P.A₀ ^ 2 / ((4 : ℝ) ^ 5 * P.β ^ 2) := by
    have h1 := invRiemannA_at_one_zero P
    rw [P.invRiemannA_eq_fourth_pow] at h1 ⊢
    convert h1 using 2; norm_num
  rw [hinv01] at h01
  have hdiff : 2 * P.d₁Coeff = 32 * P.RT * (P.ρ ^ 2 * P.A₀ ^ 2 / ((4 : ℝ) ^ 5 * P.β ^ 2)) := by
    linarith
  have hβ := P.hβ.ne'; have hρ := P.hρ.ne'; have hA₀ := P.hA₀.ne'
  field_simp at hdiff ⊢; linarith

private lemma d₂Coeff_formula (P : ArteryParams) :
    P.d₂Coeff = P.ρ ^ 2 * P.A₀ ^ 2 / ((4 : ℝ) ^ 5 * P.β ^ 2 * P.As) := by
  set c₀ : ℝ := (P.ρ ^ 2 * P.A₀ ^ 2 / ((4 : ℝ) ^ 5 * P.β ^ 2)) / P.As
  have hc₀_eq : c₀ = P.ρ ^ 2 * P.A₀ ^ 2 / ((4 : ℝ) ^ 5 * P.β ^ 2 * P.As) := by
    dsimp [c₀]; ring
  rw [← hc₀_eq]
  have h10 := P.stenosisBoundaryG_eq_32_mul_physicalStenosisDropResidual_invRiemann 1 0
  have h20 := P.stenosisBoundaryG_eq_32_mul_physicalStenosisDropResidual_invRiemann 2 0
  rw [P.stenosisBoundaryG_def, P.physicalStenosisDropResidual_def] at h10 h20
  simp only [mul_sub] at h10 h20
  rw [thirty_two_mul_arterialPressure_invRiemann P zero_le_one, invRiemannA_at_one_zero,
    (invRiemannV_eval P zero_le_one)] at h10
  rw [thirty_two_mul_arterialPressure_invRiemann P zero_le_two, invRiemannA_at_two_zero,
    (invRiemannV_eval P zero_le_two)] at h20
  have hK : 4 * P.Ks * P.ρ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) P.hKs.ne') P.hρ.ne'
  have hβ := P.hβ.ne'; have hρ := P.hρ.ne'; have hA₀ := P.hA₀.ne'; have hAs := P.hAs.ne'
  have hsq1 : (P.d₂Coeff - 1) ^ 2 = (c₀ - 1) ^ 2 := by
    apply mul_left_cancel₀ hK
    have hd1 := d₁Coeff_formula P
    have hd1_t : P.d₁Coeff * (1 - 0 : ℝ) ^ 4 * (1 + 0) =
        32 * (P.RT * (P.ρ ^ 2 * P.A₀ ^ 2 / ((4 : ℝ) ^ 5 * P.β ^ 2)) * ((1 + 0) / 2)) := by
      rw [hd1]; field_simp; ring
    have hc_t : (P.ρ ^ 2 * P.A₀ ^ 2 / ((4 : ℝ) ^ 5 * P.β ^ 2)) / P.As = c₀ := rfl
    rw [hc_t] at h10; linarith
  have hsq2 : (16 * P.d₂Coeff - 1) ^ 2 = (16 * c₀ - 1) ^ 2 := by
    apply mul_left_cancel₀ (mul_ne_zero hK (by norm_num : (2 + 0 : ℝ) ^ 2 ≠ 0))
    have hd1 := d₁Coeff_formula P
    have hd1_t : P.d₁Coeff * (2 - 0 : ℝ) ^ 4 * (2 + 0) =
        32 * (P.RT * (16 * (P.ρ ^ 2 * P.A₀ ^ 2 / ((4 : ℝ) ^ 5 * P.β ^ 2))) * ((2 + 0) / 2)) := by
      rw [hd1]; field_simp; ring
    have hc_t : 16 * (P.ρ ^ 2 * P.A₀ ^ 2 / ((4 : ℝ) ^ 5 * P.β ^ 2)) / P.As = 16 * c₀ := by
      dsimp [c₀]; ring
    rw [hc_t] at h20; linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq1 with h1 | h1 <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq2 with h2 | h2 <;> linarith

private lemma abdominalAorta_waveSpeed_sq (P : ArteryParams)
    (hA₀ : P.A₀ = Real.pi * (11 / 2000) ^ 2) (hρ : P.ρ = 1060)
    (hβ : P.β = (1 / 2000) * 400000 * Real.sqrt Real.pi * (4 / 3)) :
    P.waveSpeed P.A₀ ^ 2 = 40000 / 1749 := by
  have hsq := P.waveSpeed_sq P.hA₀.le
  have hA₀_sq : Real.sqrt P.A₀ = Real.sqrt Real.pi * (11 / 2000) := by
    have hp : 0 ≤ Real.sqrt Real.pi * (11 / 2000 : ℝ) := by positivity
    rw [← Real.sqrt_sq hp]; congr 1
    rw [hA₀, mul_pow, Real.sq_sqrt Real.pi_pos.le]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [hsq, hA₀_sq, hA₀, hρ, hβ]
  field_simp; rw [Real.sq_sqrt Real.pi_pos.le]; ring

private lemma abdominalAorta_riemann_diff (P : ArteryParams) :
    P.riemannU P.A₀ (1 / 10) - P.riemannV P.A₀ (1 / 10) = 8 * P.waveSpeed P.A₀ := by
  rw [P.riemannU_eq_formula, P.riemannV_eq_formula]
  have hsq1 : (2 * Real.sqrt (2 * P.β / (P.ρ * P.A₀)) * P.A₀ ^ ((1 : ℝ) / 4)) ^ 2 =
      (4 * P.waveSpeed P.A₀) ^ 2 := by
    have hrad : 0 ≤ 2 * P.β / (P.ρ * P.A₀) := by
      have hβp := P.hβ.le; have hρp := P.hρ.le; have hA₀p := P.hA₀.le; positivity
    calc (2 * Real.sqrt (2 * P.β / (P.ρ * P.A₀)) * P.A₀ ^ ((1 : ℝ) / 4)) ^ 2
        = 4 * Real.sqrt (2 * P.β / (P.ρ * P.A₀)) ^ 2 *
            (P.A₀ ^ ((1 : ℝ) / 4)) ^ (2 : ℕ) := by ring
      _ = 4 * (2 * P.β / (P.ρ * P.A₀)) * P.A₀ ^ ((1 : ℝ) / 2) := by
          rw [Real.sq_sqrt hrad, ← Real.rpow_natCast, ← Real.rpow_mul P.hA₀.le]; norm_num
      _ = 16 * ((P.β / (2 * P.ρ * P.A₀)) * Real.sqrt P.A₀) := by
          rw [Real.sqrt_eq_rpow]; ring
      _ = (4 * P.waveSpeed P.A₀) ^ 2 := by rw [← P.waveSpeed_sq P.hA₀.le]; ring
  have hnonneg : 0 ≤ 2 * Real.sqrt (2 * P.β / (P.ρ * P.A₀)) * P.A₀ ^ ((1 : ℝ) / 4) := by
    have hβp := P.hβ.le; have hρp := P.hρ.le; have hA₀p := P.hA₀.le; positivity
  have hc_pos : 0 < P.waveSpeed P.A₀ := P.waveSpeed_pos P.hA₀
  nlinarith

private lemma abdominalAorta_outlet_numeric {c Kd : ℝ} (hc_pos : 0 < c)
    (hc_low : 469 / 100 < c) (hc_high : c < 479 / 100)
    (hKd_low : 1055 < Kd) (hKd_high : Kd < 1408) :
    let Gu : ℝ := (8 * c) * (2120 - Kd * (1 / 10 + c))
    let Gv : ℝ := (8 * c) * (-2120 + Kd * (1 / 10 - c))
    Gv < 0 ∧
      (25 / 19 : ℝ) * ((98 / 100) * |1 / 10 - c| / (1 * (1 / 10 + c))) *
        (Gu / Gv) ^ 2 ≤ 1 := by
  intro Gu Gv
  have h8c : 0 < 8 * c := by linarith
  have hGu_f1 : 2120 - Kd * (1 / 10 + c) < 0 := by nlinarith
  have hGu_f2 : -4766 < 2120 - Kd * (1 / 10 + c) := by nlinarith
  have hGv_f : -2120 + Kd * (1 / 10 - c) < -6962 := by nlinarith
  have hGu_neg : Gu < 0 := mul_neg_of_pos_of_neg h8c hGu_f1
  have hGu_low : -(8 * c) * 4766 < Gu := by
    dsimp [Gu]; linarith [mul_lt_mul_of_pos_left hGu_f2 h8c]
  have hGv_bound : Gv < -(8 * c) * 6962 := by
    dsimp [Gv]; linarith [mul_lt_mul_of_pos_left hGv_f h8c]
  have hGv_neg : Gv < 0 := by linarith
  refine ⟨hGv_neg, ?_⟩
  have hb_nonneg : 0 ≤ Gu / Gv := div_nonneg_of_nonpos hGu_neg.le hGv_neg.le
  have hb_le : Gu / Gv ≤ 3 / 4 := by
    rw [div_le_iff_of_neg hGv_neg]; nlinarith
  have hb_sq : (Gu / Gv) ^ 2 ≤ (3 / 4) ^ 2 :=
    pow_le_pow_left₀ hb_nonneg hb_le 2
  have hratio : (98 / 100 : ℝ) * |1 / 10 - c| / (1 * (1 / 10 + c)) ≤ 98 / 100 := by
    rw [abs_of_neg (by linarith : 1 / 10 - c < 0), one_mul, div_le_iff₀ (by linarith)]
    nlinarith
  have hprod_nonneg : 0 ≤ (98 / 100 : ℝ) * |1 / 10 - c| / (1 * (1 / 10 + c)) :=
    div_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) (by linarith)
  calc (25 / 19 : ℝ) * ((98 / 100) * |1 / 10 - c| / (1 * (1 / 10 + c))) *
        (Gu / Gv) ^ 2
      ≤ (25 / 19) * (98 / 100) * (3 / 4) ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hratio (by norm_num)) hb_sq
          (sq_nonneg _) (by norm_num)
    _ ≤ 1 := by norm_num

private lemma abdominalAorta_outlet_cond (P : ArteryParams)
    (hL : P.L = 3 / 50) (hA₀ : P.A₀ = Real.pi * (11 / 2000) ^ 2)
    (hρ : P.ρ = 1060) (hβ : P.β = (1 / 2000) * 400000 * Real.sqrt Real.pi * (4 / 3))
    (hRT : P.RT = 133000000) (hAs : P.As = P.A₀)
    (uRef vRef : ℝ × ℝ → ℝ) {u₀ v₀ : ℝ}
    (huRef : uRef = fun _ ↦ u₀) (hvRef : vRef = fun _ ↦ v₀)
    (hu₀ : u₀ = P.riemannU P.A₀ (1 / 10)) (hv₀ : v₀ = P.riemannV P.A₀ (1 / 10)) :
    (∀ t ∈ Set.Ici (0 : ℝ), P.stenosisBoundaryDerivV (uRef (P.L, t)) (vRef (P.L, t)) ≠ 0) ∧
      (∀ t ∈ Set.Ici (0 : ℝ),
        Real.exp (2 * 2 * P.L) *
          ((98 / 100) * |linearizedCharSpeed₂ uRef vRef P.L t| /
            (1 * linearizedCharSpeed₁ uRef vRef P.L t)) *
          P.outletReflectionCoeff uRef vRef t ^ 2 ≤ 1) := by
  set c : ℝ := P.waveSpeed P.A₀
  have hc_pos : 0 < c := P.waveSpeed_pos P.hA₀
  have hc_sq : c ^ 2 = 40000 / 1749 := abdominalAorta_waveSpeed_sq P hA₀ hρ hβ
  have hc_low : 469 / 100 < c := by nlinarith
  have hc_high : c < 479 / 100 := by nlinarith
  have hu_sub_v : u₀ - v₀ = 8 * c := by
    rw [hu₀, hv₀]; exact abdominalAorta_riemann_diff P
  have hu_add_v : u₀ + v₀ = 2 * (1 / 10) := by
    rw [hu₀, hv₀, P.riemannU_eq_formula, P.riemannV_eq_formula]; ring
  have h53_eq : 5 * u₀ + 3 * v₀ = 8 * (1 / 10 + c) := by linarith
  have h35_eq : 3 * u₀ + 5 * v₀ = 8 * (1 / 10 - c) := by linarith
  have hd2_eq : P.d₂Coeff * (u₀ - v₀) ^ 4 = 1 := by
    rw [hu₀, hv₀]
    have hinv := P.invRiemannA_riemann P.hA₀.le (1 / 10 : ℝ)
    rw [P.invRiemannA_eq_fourth_pow] at hinv
    have hw4 : (8 * P.waveSpeedFactor) ^ 4 = (4 : ℝ) ^ 5 * P.β ^ 2 / (P.ρ ^ 2 * P.A₀ ^ 2) := by
      calc (8 * P.waveSpeedFactor) ^ 4 = (64 : ℝ) ^ 2 * (P.waveSpeedFactor ^ 2) ^ 2 := by ring
        _ = (64 : ℝ) ^ 2 * (P.β / (2 * P.ρ * P.A₀)) ^ 2 := by rw [P.waveSpeedFactor_sq]
        _ = (4 : ℝ) ^ 5 * P.β ^ 2 / (P.ρ ^ 2 * P.A₀ ^ 2) := by ring
    rw [div_pow, hw4] at hinv
    rw [d₂Coeff_formula, hAs]
    have hβn := P.hβ.ne'; have hρn := P.hρ.ne'; have hA₀n := P.hA₀.ne'
    field_simp at hinv ⊢; linarith
  have hA₀_sq : Real.sqrt P.A₀ = Real.sqrt Real.pi * (11 / 2000) := by
    have hp : 0 ≤ Real.sqrt Real.pi * (11 / 2000 : ℝ) := by positivity
    rw [← Real.sqrt_sq hp]; congr 1
    rw [hA₀, mul_pow, Real.sq_sqrt Real.pi_pos.le]
  set Kd : ℝ := 4 * P.RT * P.ρ * (P.A₀ * Real.sqrt P.A₀ / P.β)
  have hd1_sq : P.d₁Coeff * (u₀ - v₀) ^ 2 * 8 = Kd := by
    rw [hu_sub_v, show (8 * c) ^ 2 = 64 * c ^ 2 by ring, hc_sq]
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    dsimp [Kd]; rw [d₁Coeff_formula, hA₀_sq, hA₀, hρ, hβ, hRT]
    field_simp; rw [Real.sq_sqrt Real.pi_pos.le]; ring
  have hKd_bounds : 1055 < Kd ∧ Kd < 1408 := by
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hKd_pi : Kd = Real.pi * (28146657 / 80000) := by
      dsimp [Kd]; rw [hA₀_sq, hA₀, hρ, hβ, hRT]
      field_simp; ring
    rw [hKd_pi]
    constructor <;> nlinarith [Real.pi_gt_three, Real.pi_lt_four]
  have hGu_eq : P.stenosisBoundaryDerivU u₀ v₀ = (8 * c) * (2120 - Kd * (1 / 10 + c)) := by
    rw [P.stenosisBoundaryDerivU_at_stenosisArea hd2_eq, hu_sub_v, h53_eq, hρ]
    calc 2 * 1060 * (8 * c) - P.d₁Coeff * (8 * c) ^ 3 * (8 * (1 / 10 + c))
        = (8 * c) * (2120 - (P.d₁Coeff * (8 * c) ^ 2 * 8) * (1 / 10 + c)) := by ring
      _ = (8 * c) * (2120 - Kd * (1 / 10 + c)) := by rw [← hu_sub_v, hd1_sq]
  have hGv_eq : P.stenosisBoundaryDerivV u₀ v₀ = (8 * c) * (-2120 + Kd * (1 / 10 - c)) := by
    rw [P.stenosisBoundaryDerivV_at_stenosisArea hd2_eq, hu_sub_v, h35_eq, hρ]
    calc -2 * 1060 * (8 * c) + P.d₁Coeff * (8 * c) ^ 3 * (8 * (1 / 10 - c))
        = (8 * c) * (-2120 + (P.d₁Coeff * (8 * c) ^ 2 * 8) * (1 / 10 - c)) := by ring
      _ = (8 * c) * (-2120 + Kd * (1 / 10 - c)) := by rw [← hu_sub_v, hd1_sq]
  have hnum := abdominalAorta_outlet_numeric hc_pos hc_low hc_high hKd_bounds.1 hKd_bounds.2
  have hexp : Real.exp (2 * 2 * P.L) ≤ 25 / 19 := by
    rw [show 2 * (2 : ℝ) * P.L = 6 / 25 by linarith [hL]]
    exact (exp_small_pos_le_inv (by norm_num)).trans (by norm_num)
  refine ⟨fun t _ ↦ by rw [huRef, hvRef]; dsimp only; rw [hGv_eq]; exact hnum.1.ne, ?_⟩
  intro t _
  have hL1_eq : linearizedCharSpeed₁ uRef vRef P.L t = 1 / 10 + c := by
    rw [linearizedCharSpeed₁_def, huRef, hvRef]; dsimp only; linarith
  have hL2_eq : linearizedCharSpeed₂ uRef vRef P.L t = 1 / 10 - c := by
    rw [linearizedCharSpeed₂_def, huRef, hvRef]; dsimp only; linarith
  have hb_eq : P.outletReflectionCoeff uRef vRef t =
      ((8 * c) * (2120 - Kd * (1 / 10 + c))) /
        ((8 * c) * (-2120 + Kd * (1 / 10 - c))) := by
    rw [P.outletReflectionCoeff_def, huRef, hvRef]; dsimp only; rw [hGu_eq, hGv_eq]
  rw [hL1_eq, hL2_eq, hb_eq, mul_assoc]
  have hnonneg_rhs : 0 ≤ ((98 / 100 : ℝ) * |1 / 10 - c| / (1 * (1 / 10 + c))) *
      (((8 * c) * (2120 - Kd * (1 / 10 + c))) /
        ((8 * c) * (-2120 + Kd * (1 / 10 - c)))) ^ 2 := by
    have : 0 < 1 / 10 + c := by linarith
    positivity
  exact (mul_le_mul_of_nonneg_right hexp hnonneg_rhs).trans (by linarith [hnum.2])

private lemma abdominalAorta_gamma_bounds {c : ℝ} (hc_pos : 0 < c)
    (hc_low : 469 / 100 < c) (hc_high : c < 479 / 100) :
    452 < (56000 / 121 : ℝ) * ((c - 1 / 10) / c) ∧
      (56000 / 121 : ℝ) * ((c - 1 / 10) / c) < 454 ∧
      472 < (56000 / 121 : ℝ) * ((c + 1 / 10) / c) ∧
      (56000 / 121 : ℝ) * ((c + 1 / 10) / c) < 474 := by
  have hq1_low : 978 / 1000 < (c - 1 / 10) / c := by rw [lt_div_iff₀ hc_pos]; nlinarith
  have hq1_high : (c - 1 / 10) / c < 980 / 1000 := by rw [div_lt_iff₀ hc_pos]; nlinarith
  have hq2_low : 1020 / 1000 < (c + 1 / 10) / c := by rw [lt_div_iff₀ hc_pos]; nlinarith
  have hq2_high : (c + 1 / 10) / c < 1022 / 1000 := by rw [div_lt_iff₀ hc_pos]; nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

private lemma abdominalAorta_dissipation_posSemidef_of_exp_prod
    (R : Matrix (Fin 2) (Fin 2) ℝ) (hR_symm : R.IsSymm)
    {a b c γ₁ γ₂ : ℝ} (hab : a * b = 1)
    (ha_low : 88 / 100 ≤ a) (ha_high : a ≤ 1)
    (hb_low : 1 ≤ b) (hb_high : b ≤ 50 / 44)
    (hc_low : 469 / 100 < c) (hc_high : c < 479 / 100)
    (hγ₁_low : 452 < γ₁) (hγ₁_high : γ₁ < 454)
    (hγ₂_low : 472 < γ₂) (hγ₂_high : γ₂ < 474)
    (hR00 : R 0 0 = a * (2 * γ₁ + 2 * (1 / 10 + c)))
    (hR11 : R 1 1 = (98 / 100) * b * (2 * γ₂ - 2 * (1 / 10 - c)))
    (hR01 : R 0 1 = a * γ₂ + (98 / 100) * b * γ₁) :
    (R - (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef := by
  rw [posSemidef_sub_smul_one_iff_le_symmMinEig2 hR_symm]
  set d₁ : ℝ := 2 * (1 / 10 + c)
  set d₂ : ℝ := -2 * (1 / 10 - c)
  have hd₁_bounds : 958 / 100 < d₁ ∧ d₁ < 978 / 100 := by dsimp [d₁]; constructor <;> linarith
  have hd₂_bounds : 918 / 100 < d₂ ∧ d₂ < 938 / 100 := by dsimp [d₂]; constructor <;> linarith
  have hid_det : R 0 0 * R 1 1 - R 0 1 ^ 2 =
      (98 / 100) * (2 * γ₁ * d₂ + 2 * γ₂ * d₁ + d₁ * d₂) -
        (a * γ₂ - (98 / 100) * b * γ₁) ^ 2 := by
    rw [hR00, hR11, hR01]
    have h2 : 2 * γ₂ - 2 * (1 / 10 - c) = 2 * γ₂ + d₂ := by dsimp [d₂]; ring
    rw [h2]
    linear_combination
      (2 * (98 / 100) * γ₁ * d₂ + 2 * (98 / 100) * γ₂ * d₁ + (98 / 100) * d₁ * d₂) * hab
  have hpos_part : 17000 < (98 / 100) * (2 * γ₁ * d₂ + 2 * γ₂ * d₁ + d₁ * d₂) := by
    nlinarith [hd₁_bounds.1, hd₂_bounds.1]
  have hdiff_low : -100 < a * γ₂ - (98 / 100) * b * γ₁ := by nlinarith
  have hdiff_high : a * γ₂ - (98 / 100) * b * γ₁ < 100 := by nlinarith
  have hdiff_sq : (a * γ₂ - (98 / 100) * b * γ₁) ^ 2 < 10000 := by nlinarith
  have hsum_hi : R 0 0 + R 1 1 < 2500 := by
    rw [hR00, hR11]
    have h2 : 2 * γ₂ - 2 * (1 / 10 - c) = 2 * γ₂ + d₂ := by dsimp [d₂]; ring
    rw [h2]
    nlinarith [hd₁_bounds.2, hd₂_bounds.2]
  have hsum_lo : 2 < R 0 0 + R 1 1 := by
    rw [hR00, hR11]
    have h2 : 2 * γ₂ - 2 * (1 / 10 - c) = 2 * γ₂ + d₂ := by dsimp [d₂]; ring
    rw [h2]
    nlinarith [hd₁_bounds.1, hd₂_bounds.1]
  have hdet_pos : R 0 1 ^ 2 < (R 0 0 - 1) * (R 1 1 - 1) := by linarith
  have hsq_lt : (R 0 0 - R 1 1) ^ 2 + 4 * R 0 1 ^ 2 < (R 0 0 + R 1 1 - 2) ^ 2 := by
    have hid : (R 0 0 + R 1 1 - 2) ^ 2 - ((R 0 0 - R 1 1) ^ 2 + 4 * R 0 1 ^ 2) =
        4 * ((R 0 0 - 1) * (R 1 1 - 1) - R 0 1 ^ 2) := by ring
    linarith
  have hsqrt_lt : Real.sqrt ((R 0 0 - R 1 1) ^ 2 + 4 * R 0 1 ^ 2) < R 0 0 + R 1 1 - 2 := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ R 0 0 + R 1 1 - 2)]
    exact Real.sqrt_lt_sqrt (by positivity) hsq_lt
  rw [symmMinEig2_def]; linarith

/-- **Intended-domain joint non-vacuity witness**: on any healthy abdominal-aorta `ArteryParams`
($L = 0.06\,\mathrm{m}$, $r_0 = 0.55\,\mathrm{cm}$, $A_{\mathrm{s}} = A_0$) with the paper's
weight parameters $p_1 = 1$, $p_2 = 0.98$ (Section IV-B line 529), $\mu = 2$, and $\delta = 1$,
the uniform subcritical reference state $(A^*, V^*) = (A_0, 0.1\,\mathrm{m/s}) \in \Omega$
jointly satisfies every reference-trajectory, boundary-slope, and Lyapunov matrix hypothesis of
`bloodFlow_linearized_exponential_stability` and `bloodFlow_linearized_stability_of_symmMinEig2`.
-/
theorem exists_abdominalAorta_reference_and_lyapunov_witness (P : ArteryParams)
    (hL : P.L = 3 / 50) (hA₀ : P.A₀ = Real.pi * (11 / 2000) ^ 2)
    (hρ : P.ρ = 1060) (hKr : P.Kr = 8 * Real.pi * (7 / 2000))
    (hβ : P.β = (1 / 2000) * 400000 * Real.sqrt Real.pi * (4 / 3))
    (hRT : P.RT = 133000000) (hAs : P.As = P.A₀) :
    let AStar : ℝ × ℝ → ℝ := fun _ ↦ P.A₀
    let VStar : ℝ × ℝ → ℝ := fun _ ↦ 1 / 10
    let uRef : ℝ × ℝ → ℝ := fun q ↦ P.riemannU (AStar q) (VStar q)
    let vRef : ℝ × ℝ → ℝ := fun q ↦ P.riemannV (AStar q) (VStar q)
    let p₁ : ℝ := 1; let p₂ : ℝ := 98 / 100; let μ : ℝ := 2; let δ : ℝ := 1
    ContDiffOn ℝ 1 uRef (spaceTimeDomain P.L) ∧
    ContDiffOn ℝ 1 vRef (spaceTimeDomain P.L) ∧
    (∀ x ∈ Set.Icc 0 P.L, ∀ t ∈ Set.Ici 0, (AStar (x, t), VStar (x, t)) ∈ P.subcriticalDomain) ∧
    (∀ x ∈ Set.Icc 0 P.L, ∀ t ∈ Set.Ici 0, (uRef (x, t), vRef (x, t)) ∈ riemannSubcriticalDomain) ∧
    (∀ t ∈ Set.Ici (0 : ℝ), P.stenosisBoundaryDerivV (uRef (P.L, t)) (vRef (P.L, t)) ≠ 0) ∧
    (∀ t ∈ Set.Ici (0 : ℝ),
      |linearizedCharSpeed₂ uRef vRef 0 t| / linearizedCharSpeed₁ uRef vRef 0 t ≤ p₂ / p₁) ∧
    (∀ t ∈ Set.Ici (0 : ℝ),
      Real.exp (2 * μ * P.L) *
        (p₂ * |linearizedCharSpeed₂ uRef vRef P.L t| /
          (p₁ * linearizedCharSpeed₁ uRef vRef P.L t)) *
        P.outletReflectionCoeff uRef vRef t ^ 2 ≤ 1) ∧
    (∀ x ∈ Set.Icc 0 P.L, ∀ t ∈ Set.Ici 0,
      (P.bloodFlowDissipationMatrix uRef vRef p₁ p₂ μ x t -
        δ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef) := by
  intro AStar VStar uRef vRef p₁ p₂ μ δ
  set c : ℝ := P.waveSpeed P.A₀
  set u₀ : ℝ := P.riemannU P.A₀ (1 / 10)
  set v₀ : ℝ := P.riemannV P.A₀ (1 / 10)
  have huRef_eq : uRef = fun _ ↦ u₀ := rfl
  have hvRef_eq : vRef = fun _ ↦ v₀ := rfl
  have hc_pos : 0 < c := P.waveSpeed_pos P.hA₀
  have hc_sq : c ^ 2 = 40000 / 1749 := abdominalAorta_waveSpeed_sq P hA₀ hρ hβ
  have hc_low : 469 / 100 < c := by nlinarith
  have hc_high : c < 479 / 100 := by nlinarith
  have hAV_sub : (P.A₀, (1 / 10 : ℝ)) ∈ P.subcriticalDomain :=
    P.mem_subcriticalDomain.mpr ⟨P.hA₀, by norm_num, by linarith⟩
  have huv_sub : (u₀, v₀) ∈ riemannSubcriticalDomain :=
    P.riemann_mem_riemannSubcriticalDomain hAV_sub
  have hu_cd : ContDiffOn ℝ 1 uRef (spaceTimeDomain P.L) :=
    huRef_eq ▸ contDiffOn_const (c := u₀)
  have hv_cd : ContDiffOn ℝ 1 vRef (spaceTimeDomain P.L) :=
    hvRef_eq ▸ contDiffOn_const (c := v₀)
  have hu_sub_v : u₀ - v₀ = 8 * c := abdominalAorta_riemann_diff P
  have hu_add_v : u₀ + v₀ = 2 * (1 / 10) := by
    dsimp [u₀, v₀]; rw [P.riemannU_eq_formula, P.riemannV_eq_formula]; ring
  have hL1_eq : ∀ x t, linearizedCharSpeed₁ uRef vRef x t = 1 / 10 + c := fun x t ↦ by
    rw [linearizedCharSpeed₁_def]; dsimp [uRef, vRef, AStar, VStar]; linarith
  have hL2_eq : ∀ x t, linearizedCharSpeed₂ uRef vRef x t = 1 / 10 - c := fun x t ↦ by
    rw [linearizedCharSpeed₂_def]; dsimp [uRef, vRef, AStar, VStar]; linarith
  have hL2_neg : ∀ x t, linearizedCharSpeed₂ uRef vRef x t < 0 :=
    fun x t ↦ by rw [hL2_eq]; linarith
  have hcond₁ : ∀ t ∈ Set.Ici (0 : ℝ),
      |linearizedCharSpeed₂ uRef vRef 0 t| / linearizedCharSpeed₁ uRef vRef 0 t ≤ p₂ / p₁ := by
    intro t _
    rw [abs_of_neg (hL2_neg 0 t), hL2_eq, hL1_eq]
    have hnum : -(1 / 10 - c) < 469 / 100 := by linarith
    have hden : (479 / 100 : ℝ) < 1 / 10 + c := by linarith
    calc -(1 / 10 - c) / (1 / 10 + c) ≤ (469 / 100) / (479 / 100) :=
          div_le_div₀ (by norm_num) hnum.le (by norm_num) hden.le
      _ ≤ p₂ / p₁ := by norm_num [p₁, p₂]
  have hout := abdominalAorta_outlet_cond P hL hA₀ hρ hβ hRT hAs uRef vRef huRef_eq hvRef_eq
    (show u₀ = P.riemannU P.A₀ (1 / 10) from rfl)
    (show v₀ = P.riemannV P.A₀ (1 / 10) from rfl)
  refine ⟨hu_cd, hv_cd, fun _ _ _ _ ↦ hAV_sub, fun _ _ _ _ ↦ huv_sub,
    hout.1, hcond₁, hout.2, ?_⟩
  intro x hx t _
  have hx_le : x ≤ 3 / 50 := hL ▸ hx.2
  have hμ_pos : (0 : ℝ) < μ := by norm_num [μ]
  have hexp_neg : 88 / 100 ≤ Real.exp (-μ * x) ∧ Real.exp (-μ * x) ≤ 1 := by
    have h1 : 88 / 100 ≤ Real.exp (-(μ * x)) :=
      le_trans (by norm_num [μ]; linarith [hx.1, hx_le]) exp_small_neg_ge
    have h2 : Real.exp (-μ * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hx.1, hμ_pos])
    exact ⟨by simpa [neg_mul] using h1, h2⟩
  have hexp_pos : 1 ≤ Real.exp (μ * x) ∧ Real.exp (μ * x) ≤ 50 / 44 := by
    have h1 : 1 ≤ Real.exp (μ * x) := Real.one_le_exp (by nlinarith [hx.1, hμ_pos])
    have h2 : Real.exp (μ * x) ≤ 50 / 44 :=
      (exp_small_pos_le_inv (by norm_num [μ]; linarith [hx.1, hx_le])).trans
        (inv_le_of_inv_le₀ (by norm_num) (by norm_num [μ]; linarith [hx.1, hx_le]))
    exact ⟨h1, h2⟩
  have hab : Real.exp (-μ * x) * Real.exp (μ * x) = 1 := by
    rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  have hdx1 : partialX P.L (fun q ↦ linearizedCharSpeed₁ uRef vRef q.1 q.2) x t = 0 := by
    have hc : (fun y ↦ linearizedCharSpeed₁ uRef vRef y t) = fun _ ↦ 1 / 10 + c :=
      funext fun y ↦ hL1_eq y t
    rw [partialX_def, hc]
    exact (hasDerivWithinAt_const x (Set.Icc 0 P.L) (1 / 10 + c)).derivWithin
      (uniqueDiffOn_Icc P.hL x hx)
  have hdx2 : partialX P.L (fun q ↦ linearizedCharSpeed₂ uRef vRef q.1 q.2) x t = 0 := by
    have hc : (fun y ↦ linearizedCharSpeed₂ uRef vRef y t) = fun _ ↦ 1 / 10 - c :=
      funext fun y ↦ hL2_eq y t
    rw [partialX_def, hc]
    exact (hasDerivWithinAt_const x (Set.Icc 0 P.L) (1 / 10 - c)).derivWithin
      (uniqueDiffOn_Icc P.hL x hx)
  have hux : partialX P.L uRef x t = 0 := by
    rw [partialX_def, huRef_eq]
    exact (hasDerivWithinAt_const x (Set.Icc 0 P.L) u₀).derivWithin (uniqueDiffOn_Icc P.hL x hx)
  have hvx : partialX P.L vRef x t = 0 := by
    rw [partialX_def, hvRef_eq]
    exact (hasDerivWithinAt_const x (Set.Icc 0 P.L) v₀).derivWithin (uniqueDiffOn_Icc P.hL x hx)
  have hkap_div : P.riemannKappa / (u₀ - v₀) ^ 5 = (56000 / 121) / (8 * c) := by
    have hinv := P.invRiemannA_riemann P.hA₀.le (1 / 10 : ℝ)
    rw [P.invRiemannA_eq_fourth_pow] at hinv
    have hw4 : (8 * P.waveSpeedFactor) ^ 4 = (4 : ℝ) ^ 5 * P.β ^ 2 / (P.ρ ^ 2 * P.A₀ ^ 2) := by
      calc (8 * P.waveSpeedFactor) ^ 4 = (64 : ℝ) ^ 2 * (P.waveSpeedFactor ^ 2) ^ 2 := by ring
        _ = (64 : ℝ) ^ 2 * (P.β / (2 * P.ρ * P.A₀)) ^ 2 := by rw [P.waveSpeedFactor_sq]
        _ = (4 : ℝ) ^ 5 * P.β ^ 2 / (P.ρ ^ 2 * P.A₀ ^ 2) := by ring
    rw [div_pow, hw4] at hinv
    have huv5 : (u₀ - v₀) ^ 5 = (u₀ - v₀) ^ 4 * (8 * c) := by rw [← hu_sub_v]; ring
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hβn := P.hβ.ne'; have hρn := P.hρ.ne'; have hA₀n := P.hA₀.ne'; have hc_ne := hc_pos.ne'
    rw [huv5, P.riemannKappa_eq_512]
    have huv4 : (u₀ - v₀) ^ 4 = 1024 * P.β ^ 2 * P.A₀ / (P.ρ ^ 2 * P.A₀ ^ 2) := by
      dsimp [u₀, v₀]; field_simp at hinv ⊢; linarith
    rw [huv4, hKr, hA₀]
    field_simp; ring
  set γ₁ : ℝ := (56000 / 121) * ((c - 1 / 10) / c)
  set γ₂ : ℝ := (56000 / 121) * ((c + 1 / 10) / c)
  have h35 : 3 * u₀ + 5 * v₀ = -(8 * (c - 1 / 10)) := by linarith
  have h53 : 5 * u₀ + 3 * v₀ = 8 * (c + 1 / 10) := by linarith
  have hΓ00 : P.linearizedReactionMatrix uRef vRef x t 0 0 = γ₁ := by
    rw [ArteryParams.linearizedReactionMatrix_zero_zero, hux, huRef_eq, hvRef_eq]
    simp only [mul_zero, zero_sub]
    rw [h35, show -(P.riemannKappa * -(8 * (c - 1 / 10)) / (u₀ - v₀) ^ 5) =
        (P.riemannKappa / (u₀ - v₀) ^ 5) * (8 * (c - 1 / 10)) by ring, hkap_div]
    dsimp [γ₁]; field_simp [hc_pos.ne']
  have hΓ01 : P.linearizedReactionMatrix uRef vRef x t 0 1 = γ₂ := by
    rw [ArteryParams.linearizedReactionMatrix_zero_one, hux, huRef_eq, hvRef_eq]
    simp only [mul_zero, zero_add]
    rw [h53, show P.riemannKappa * (8 * (c + 1 / 10)) / (u₀ - v₀) ^ 5 =
        (P.riemannKappa / (u₀ - v₀) ^ 5) * (8 * (c + 1 / 10)) by ring, hkap_div]
    dsimp [γ₂]; field_simp [hc_pos.ne']
  have hΓ10 : P.linearizedReactionMatrix uRef vRef x t 1 0 = γ₁ := by
    rw [ArteryParams.linearizedReactionMatrix_one_zero, hvx, huRef_eq, hvRef_eq]
    simp only [mul_zero, zero_sub]
    rw [h35, show -(P.riemannKappa * -(8 * (c - 1 / 10)) / (u₀ - v₀) ^ 5) =
        (P.riemannKappa / (u₀ - v₀) ^ 5) * (8 * (c - 1 / 10)) by ring, hkap_div]
    dsimp [γ₁]; field_simp [hc_pos.ne']
  have hΓ11 : P.linearizedReactionMatrix uRef vRef x t 1 1 = γ₂ := by
    rw [ArteryParams.linearizedReactionMatrix_one_one, hvx, huRef_eq, hvRef_eq]
    simp only [mul_zero, zero_add]
    rw [h53, show P.riemannKappa * (8 * (c + 1 / 10)) / (u₀ - v₀) ^ 5 =
        (P.riemannKappa / (u₀ - v₀) ^ 5) * (8 * (c + 1 / 10)) by ring, hkap_div]
    dsimp [γ₂]; field_simp [hc_pos.ne']
  have hγ_bounds := abdominalAorta_gamma_bounds hc_pos hc_low hc_high
  set R : Matrix (Fin 2) (Fin 2) ℝ := P.bloodFlowDissipationMatrix uRef vRef p₁ p₂ μ x t
  have h00 : R 0 0 = Real.exp (-μ * x) * (2 * γ₁ + 2 * (1 / 10 + c)) := by
    dsimp [R]
    rw [ArteryParams.bloodFlowDissipationMatrix_zero_zero, hdx1, hΓ00, hL1_eq]
    simp only [p₁, μ]; ring
  have h11 : R 1 1 = (98 / 100) * Real.exp (μ * x) * (2 * γ₂ - 2 * (1 / 10 - c)) := by
    dsimp [R]
    rw [ArteryParams.bloodFlowDissipationMatrix_one_one, hdx2, hΓ11, hL2_eq]
    simp only [p₂, μ]; ring
  have h01 : R 0 1 = Real.exp (-μ * x) * γ₂ + (98 / 100) * Real.exp (μ * x) * γ₁ := by
    simp only [R, ArteryParams.bloodFlowDissipationMatrix_zero_one, hΓ01, hΓ10, p₁, p₂]; ring
  exact abdominalAorta_dissipation_posSemidef_of_exp_prod R
    (P.isSymm_bloodFlowDissipationMatrix uRef vRef p₁ p₂ μ x t)
    hab hexp_neg.1 hexp_neg.2 hexp_pos.1 hexp_pos.2 hc_low hc_high
    hγ_bounds.1 hγ_bounds.2.1 hγ_bounds.2.2.1 hγ_bounds.2.2.2 h00 h11 h01

/-- **Clinical abdominal-aorta counterexample to unscaled Loewner bound in eq. (38)**: for the
clinical segment length $L = 0.06\,\mathrm{m}$ and weight parameters $p_1 = 1$, $p_2 = 0.98$
(Section IV-B line 529) with $\mu = 1$, $M = \max_{x \in [0, L]} \lambda_{\max}(\mathcal{P}(x))
> 1$, so $R = \delta I_2$ satisfies $\lambda_{\min}(R) / M \ge \delta / M$ yet violates
$R \ge \delta \mathcal{P}(x)$ on $[0, L]$. -/
theorem exists_abdominalAorta_loewner_unscaled_counterexample {L δ : ℝ}
    (hL : L = 3 / 50) (hδ : 0 < δ) :
    let R : Matrix (Fin 2) (Fin 2) ℝ := δ • 1
    let M : ℝ := lyapunovMaxWeight L 1 (98 / 100) 1
    R.IsSymm ∧ symmMinEig2 R = δ ∧ δ / M ≤ symmMinEig2 R / M ∧
      ∃ x ∈ Set.Icc 0 L, ¬ (R - δ • lyapunovWeightMatrix 1 (98 / 100) 1 x).PosSemidef := by
  have hL_pos : 0 < L := by linarith
  have hM_gt : 1 < lyapunovMaxWeight L 1 (98 / 100) 1 := by
    rw [lyapunovMaxWeight_eq_of_nonneg hL_pos.le zero_lt_one (by norm_num) zero_le_one, hL]
    have hexp : 106 / 100 ≤ Real.exp (1 * (3 / 50)) := by
      linarith [Real.add_one_le_exp (1 * (3 / 50 : ℝ))]
    exact lt_max_of_lt_right (by linarith)
  exact exists_not_posSemidef_sub_smul_lyapunovWeightMatrix_of_one_lt
    hL_pos.le zero_lt_one (by norm_num) hδ hM_gt

end Papers.arxiv_2408_01058
