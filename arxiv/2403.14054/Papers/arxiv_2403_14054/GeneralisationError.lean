module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santiago Badia, Wei Li, Alberto F. Martín,
   "Adaptive Finite Element Interpolated Neural Networks", arXiv:2403.14054 (v2),
   https://arxiv.org/abs/2403.14054v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_14054.ErrorAnalysis
public import Papers.arxiv_2403_14054.QuasiEmulation

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Basic.ENNReal.Real

/-!
# Exact-Emulation Minimisers, Quotient Equivalence Classes, and Generalisation Error

This module completes Section 3.2 (`analysis.tex:161-173`) and formalizes Section 3.3
(`\label{subsec:generalisation-error}`, `analysis.tex:175-207`) of Badia, Li, and Martín
(`arXiv:2403.14054v2`), establishing exact-emulation global minimisers relative to `feMinSol`,
full-sequence quasiminimiser iterate convergence to `feMinSol` under dense/quasi-emulation
(Remark 2.1), the a priori error estimate for `δ`-emulators (Corollary 3.12, Eq. `(30)`), the
interpolation equivalence relation and quotient space `N / ~`, the generalisation error
decomposition (Proposition 3.13, Eq. `(31)`) in both guarded `ℝ` and
unconditional `[0, ∞]` forms, unboundedness of unregularised ReLU equivalence classes (Footnote 1),
compiling counterexamples for the `README.md#formalization-notes` items in Theorem 3.7 (Eq. `(29)`),
Example 3.11, Corollary 3.12 (Eq. `(30)`), and Proposition 3.13 (Eq. `(31)`), and a joint
non-vacuity witness on a genuinely indefinite, non-coercive 2D system.

## Main declarations

- `Papers.arxiv_2403_14054.isFEINNMinimizer_iff_eq_feMinSol`,
  `Papers.arxiv_2403_14054.exists_feinnMinimizer_eq_feMinSol`,
  `Papers.arxiv_2403_14054.feinnMinimizer_apriori_bound`: exact-emulation global minimisers and
  their discrete finite element a priori error estimate (`analysis.tex:161-166`).
- `Papers.arxiv_2403_14054.tendsto_feMinSol_of_quasiminimiser_seq`,
  `Papers.arxiv_2403_14054.tendsto_feMinSol_of_isDeltaEmulator_quasiminimiser_seq`: Remark 2.1
  full-sequence convergence `π_h(u_{N,k}) → feMinSol` as `ε_k → 0` under closure density or
  `δ`-emulation.
- `Papers.arxiv_2403_14054.deltaEmulator_quasiminimiser_error_sharp`,
  `Papers.arxiv_2403_14054.deltaEmulator_quasiminimiser_error`: Corollary 3.12 (Eq. `(30)`) a
  priori error bounds for `ε`-quasiminimisers of `δ`-emulators (`analysis.tex:167-173`).
- `Papers.arxiv_2403_14054.interpSetoid`, `Papers.arxiv_2403_14054.NNQuotient`,
  `Papers.arxiv_2403_14054.interpEquivClass`, `Papers.arxiv_2403_14054.quotientInterpEquiv`,
  `Papers.arxiv_2403_14054.quotientInterpEquiv_symm_mk`,
  `Papers.arxiv_2403_14054.quotientLoss`,
  `Papers.arxiv_2403_14054.existsUnique_quotientMinimizer_of_interpManifold_eq`,
  `Papers.arxiv_2403_14054.quotient_quasiminimiser_dist_le`: interpolation equivalence relation,
  quotient space `N / ~`, exact-emulation quotient well-posedness, and quasi-emulation proximity.
- `Papers.arxiv_2403_14054.interpComplement`,
  `Papers.arxiv_2403_14054.generalisation_error_pointwise`,
  `Papers.arxiv_2403_14054.generalisation_error_sSup`,
  `Papers.arxiv_2403_14054.generalisation_error_sSup_of_isDeltaEmulator`,
  `Papers.arxiv_2403_14054.generalisation_error_iSup_ennreal`: Proposition 3.13
  (`\label{prop:accuracy}`, Eq. `(31)`) decomposing total neural network error into finite element,
  generalisation, and training errors.
- `Papers.arxiv_2403_14054.not_bddAbove_interpComplement_of_kernel_ray`,
  `Papers.arxiv_2403_14054.exists_relu_midpoint_spike_unbounded`: Footnote 1 unboundedness of
  unregularised equivalence classes in the presence of nonzero interpolation-kernel rays.
- `Papers.arxiv_2403_14054.not_forall_feinn_quasiminimiser_error_mul_beta`,
  `Papers.arxiv_2403_14054.not_forall_deltaEmulator_quasiminimiser_error_mul_beta`,
  `Papers.arxiv_2403_14054.not_tendsto_tanhBump_nat_half_hat`,
  `Papers.arxiv_2403_14054.not_tendsto_tanhBump_half_hat`,
  `Papers.arxiv_2403_14054.not_forall_generalisation_error_add_eps`,
  `Papers.arxiv_2403_14054.not_forall_apriori_without_exact_lifting`,
  `Papers.arxiv_2403_14054.exists_joint_indefinite_feinn_witness`: source-errata counterexamples
  and joint non-coercive intended-domain witness.

## Source correspondence

- `analysis.tex` (`arXiv:2403.14054v2`):
  - Exact-emulation minimisers, Remark 2.1 iterate convergence, and Corollary 3.12 / Eq. `(30)`
    (`analysis.tex:161-173`): `isFEINNMinimizer_iff_eq_feMinSol`,
    `exists_feinnMinimizer_eq_feMinSol`, `feinnMinimizer_apriori_bound`,
    `tendsto_feMinSol_of_quasiminimiser_seq`,
    `tendsto_feMinSol_of_isDeltaEmulator_quasiminimiser_seq`,
    `deltaEmulator_quasiminimiser_error_sharp`, `deltaEmulator_quasiminimiser_error`.
  - `\label{subsec:generalisation-error}`, quotient space `\mathcal{N} / \sim`
    (`analysis.tex:175-186`): `interpSetoid`, `NNQuotient`, `interpEquivClass`,
    `quotientInterpEquiv`, `quotientInterpEquiv_symm_mk`, `quotientLoss`,
    `quotientLoss_minimizer_iff_eq_feMinSol`,
    `existsUnique_quotientMinimizer_of_interpManifold_eq`, `quotient_quasiminimiser_dist_le`.
  - `\label{prop:accuracy}` (Proposition 3.13, Eq. `(31)`) and Footnote 1 (`analysis.tex:187-202`):
    `interpComplement`, `generalisation_error_pointwise`, `generalisation_error_sSup`,
    `generalisation_error_sSup_of_isDeltaEmulator`, `generalisation_error_iSup_ennreal`,
    `not_bddAbove_interpComplement_of_kernel_ray`, `exists_relu_midpoint_spike_unbounded`.

## Formalization Notes

1. In Theorem 3.7 (`\label{eq:feinn-error}`, Eq. `(29)`, `analysis.tex:111-117`) and Corollary 3.12
   (Eq. `(30)`, `analysis.tex:167-173`), the quasiminimisation tolerance term is written `+ β * ε`
   instead of `+ ε / β` (`feinn_quasiminimiser_error`, `deltaEmulator_quasiminimiser_error`;
   counterexamples in `not_forall_feinn_quasiminimiser_error_mul_beta` and
   `not_forall_deltaEmulator_quasiminimiser_error_mul_beta`).
2. In Example 3.11 (`\label{ex:tanh}`, `analysis.tex:156`), `lim_{m → ∞} f_m(1 / 2) = 0` differs
   from the unit-support hat value `h(1 / 2) = 1 / 2` over both `m ∈ ℕ` and `m ∈ ℝ`
   (`not_tendsto_tanhBump_nat_half_hat`, `not_tendsto_tanhBump_half_hat`).
3. In Proposition 3.13 (`\label{prop:accuracy}`, Eq. `(31)`, `analysis.tex:187-193`), passing from
   the dual residual bound `‖r_h(π_h(u_N))‖ ≤ ε` to `‖u_h - π_h(u_N)‖` divides by the discrete
   inf–sup constant `β > 0`, giving `+ ε / β` rather than `+ ε` (`generalisation_error_sSup`,
   `generalisation_error_iSup_ennreal`; counterexample in
   `not_forall_generalisation_error_add_eps`), and the real `sSup` over `[π_h(u_N)]` requires
   boundedness above of `‖π_h^⊥(·)‖` (`exists_relu_midpoint_spike_unbounded`).
-/

public section

noncomputable section

namespace Papers.arxiv_2403_14054

open scoped InnerProductSpace

private lemma opNorm_bound_bilinear {U : Type*} [SeminormedAddCommGroup U] [NormedSpace ℝ U]
    (B : U →L[ℝ] U →L[ℝ] ℝ) (x y : U) :
    B x y ≤ ‖B‖ * ‖x‖ * ‖y‖ := by
  calc B x y ≤ ‖B x y‖ := Real.le_norm_self _
    _ ≤ ‖B x‖ * ‖y‖ := (B x).le_opNorm y
    _ ≤ (‖B‖ * ‖x‖) * ‖y‖ := mul_le_mul_of_nonneg_right (B.le_opNorm x) (norm_nonneg y)
    _ = ‖B‖ * ‖x‖ * ‖y‖ := by ring

/-! ### 1. Exact-Emulation `feMinSol` Minimisers, Iterate Convergence, and Corollary 3.12 -/

section ExactAndQuasiEmulationError

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- Under exact emulation `interpManifold d ws ρ π_h = (U_h : Set U)` and discrete inf–sup
stability on `U_h × V_h`, global FEINN minimisers are precisely those realizations
`u_N ∈ nnManifold d ws ρ` satisfying `π_h u_N = feMinSol B ℓbar U_h V_h hβ`. -/
theorem isFEINNMinimizer_iff_eq_feMinSol {B : U →L[ℝ] U →L[ℝ] ℝ} {ℓbar : StrongDual ℝ U}
    {U_h V_h : Submodule ℝ U} [CompleteSpace U_h] [CompleteSpace V_h] {β : ℝ}
    (hβ : (B.bilinearComp U_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith β)
    {d : ℕ} {ws : List ℕ} {ρ : ℝ → ℝ}
    {π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U}
    (hemul : interpManifold d ws ρ π_h = (U_h : Set U))
    {u_N : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsFEINNMinimizer B ℓbar V_h d ws ρ π_h u_N ↔
      u_N ∈ nnManifold d ws ρ ∧ π_h u_N = feMinSol B ℓbar U_h V_h hβ := by
  refine isFEINNMinimizer_iff_of_interpManifold_eq B ℓbar V_h hemul
    (feMinSol_mem B ℓbar U_h V_h hβ)
    (fun _ hw_h ↦ norm_rieszResidual_feMinSol_le B ℓbar U_h V_h hβ hw_h)
    fun w_h hw_h hle ↦ ?_
  exact (forall_norm_rieszResidual_le_iff_eq_feMinSol hβ hw_h).mp fun z_h hz_h ↦
    hle.trans (norm_rieszResidual_feMinSol_le B ℓbar U_h V_h hβ hz_h)

/-- Under exact emulation `interpManifold d ws ρ π_h = (U_h : Set U)`, there exists a global FEINN
minimiser `u_N` whose interpolant equals `feMinSol B ℓbar U_h V_h hβ`. -/
theorem exists_feinnMinimizer_eq_feMinSol {B : U →L[ℝ] U →L[ℝ] ℝ} {ℓbar : StrongDual ℝ U}
    {U_h V_h : Submodule ℝ U} [CompleteSpace U_h] [CompleteSpace V_h] {β : ℝ}
    (hβ : (B.bilinearComp U_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith β)
    {d : ℕ} {ws : List ℕ} {ρ : ℝ → ℝ}
    {π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U}
    (hemul : interpManifold d ws ρ π_h = (U_h : Set U)) :
    ∃ u_N, IsFEINNMinimizer B ℓbar V_h d ws ρ π_h u_N ∧
      π_h u_N = feMinSol B ℓbar U_h V_h hβ :=
  exists_feinnMinimizer_of_interpManifold_eq B ℓbar V_h hemul
    (feMinSol_mem B ℓbar U_h V_h hβ)
    fun _ hw_h ↦ norm_rieszResidual_feMinSol_le B ℓbar U_h V_h hβ hw_h

/-- Under exact emulation and exact discrete Dirichlet lifting, every global FEINN minimiser `u_N`
satisfies the finite element a priori bound
`‖u - π_h u_N‖ ≤ (1 + 4 * γ / β) * inf_{w_h ∈ U_h} ‖u - w_h‖`. -/
theorem feinnMinimizer_apriori_bound {B : U →L[ℝ] U →L[ℝ] ℝ} {ℓbar : StrongDual ℝ U}
    {U_h V_h : Submodule ℝ U} [CompleteSpace U_h] [CompleteSpace V_h] {β γ : ℝ}
    (hβ : (B.bilinearComp U_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith β)
    {d : ℕ} {ws : List ℕ} {ρ : ℝ → ℝ}
    {π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U}
    (hemul : interpManifold d ws ρ π_h = (U_h : Set U))
    (hγ : 0 ≤ γ) (hB : ∀ x y : U, B x y ≤ γ * ‖x‖ * ‖y‖)
    {u : U} (hlift : ∀ v_h ∈ V_h, ℓbar v_h = B u v_h)
    {u_N : EuclideanSpace ℝ (Fin d) → ℝ}
    (hmin : IsFEINNMinimizer B ℓbar V_h d ws ρ π_h u_N) :
    ‖u - π_h u_N‖ ≤
      (1 + 4 * γ / β) * sInf ((fun w_h : U ↦ ‖u - w_h‖) '' (U_h : Set U)) := by
  rw [((isFEINNMinimizer_iff_eq_feMinSol hβ hemul).mp hmin).2]
  exact norm_sub_feMinSol_le_sInf hβ hγ hB hlift

/-- Full-sequence iterate convergence under closure density: when
`closure (interpManifold d ws ρ π_h) = (U_h : Set U)` on complete inf–sup stable subspaces
`U_h × V_h`, the interpolants `π_h (u_seq k)` of any sequence of `ε_k`-quasiminimisers with
`ε_k → 0` converge in `U` to the unique discrete minimal residual solution
`feMinSol B ℓbar U_h V_h hβ`. -/
theorem tendsto_feMinSol_of_quasiminimiser_seq {B : U →L[ℝ] U →L[ℝ] ℝ}
    {ℓbar : StrongDual ℝ U} {U_h V_h : Submodule ℝ U} [CompleteSpace U_h] [CompleteSpace V_h]
    {β : ℝ} (hβ : (B.bilinearComp U_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith β)
    {d : ℕ} {ws : List ℕ} {ρ : ℝ → ℝ}
    {π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U} (hπ : ∀ f, π_h f ∈ U_h)
    (hclos : closure (interpManifold d ws ρ π_h) = (U_h : Set U))
    {ε : ℕ → ℝ} {u_seq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : ∀ k, IsFEINNQuasiminimiser B ℓbar V_h d ws ρ π_h (ε k) (u_seq k))
    (hε : Filter.Tendsto ε Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k ↦ π_h (u_seq k)) Filter.atTop
      (nhds (feMinSol B ℓbar U_h V_h hβ)) := by
  set u_star := feMinSol B ℓbar U_h V_h hβ
  have hinf : feinnInfLoss B ℓbar V_h d ws ρ π_h = ‖rieszResidual B ℓbar V_h u_star‖ :=
    (feinnInfLoss_eq_sInf_subspace_of_closure_eq B ℓbar V_h hclos).trans
      (sInf_rieszResidual_subspace_eq B ℓbar U_h V_h hβ)
  have hloss_lim : Filter.Tendsto (fun k ↦ feinnLoss B ℓbar V_h π_h (u_seq k)) Filter.atTop
      (nhds ‖rieszResidual B ℓbar V_h u_star‖) :=
    hinf ▸ tendsto_feinnLoss_of_quasiminimiser_seq B ℓbar V_h d ws ρ π_h hq hε
  have hsq_lim : Filter.Tendsto
      (fun k ↦ feinnLoss B ℓbar V_h π_h (u_seq k) ^ 2 -
        ‖rieszResidual B ℓbar V_h u_star‖ ^ 2)
      Filter.atTop (nhds 0) := by
    rw [← sub_self (‖rieszResidual B ℓbar V_h u_star‖ ^ 2)]
    exact (hloss_lim.pow 2).sub tendsto_const_nhds
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hβδ : 0 < (β * δ) ^ 2 := sq_pos_of_pos (mul_pos hβ.pos hδ)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hsq_lim.eventually (Iio_mem_nhds hβδ))
  refine ⟨N₀, fun k hk ↦ ?_⟩
  have hlt : feinnLoss B ℓbar V_h π_h (u_seq k) ^ 2 -
      ‖rieszResidual B ℓbar V_h u_star‖ ^ 2 < (β * δ) ^ 2 := hN₀ k hk
  have hpyth := rieszResidual_norm_sq_eq_add_sub_sq B ℓbar U_h V_h hβ (hπ (u_seq k))
  have hlow := (rieszResidual_sub_bounds ℓbar hβ (norm_nonneg B) (opNorm_bound_bilinear B)
    (feMinSol_mem B ℓbar U_h V_h hβ) (hπ (u_seq k))).1
  rw [norm_sub_rev u_star (π_h (u_seq k))] at hlow
  rw [feinnLoss_def] at hlt
  have hsq1 : (β * ‖π_h (u_seq k) - u_star‖) ^ 2 ≤
      ‖rieszResidual B ℓbar V_h u_star - rieszResidual B ℓbar V_h (π_h (u_seq k))‖ ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hβ.pos.le (norm_nonneg _)) hlow 2
  have hsq2 : (β * ‖π_h (u_seq k) - u_star‖) ^ 2 < (β * δ) ^ 2 := by linarith
  have hmul_lt : β * ‖π_h (u_seq k) - u_star‖ < β * δ :=
    lt_of_pow_lt_pow_left₀ 2 (mul_pos hβ.pos hδ).le hsq2
  rw [dist_eq_norm]
  exact lt_of_mul_lt_mul_left hmul_lt hβ.pos.le

/-- Full-sequence iterate convergence under `δ`-emulation: when `(d, ws, ρ)` is a `δ`-emulator of a
complete inf–sup stable trial space `U_h`, the interpolants `π_h (u_seq k)` of any sequence of
`ε_k`-quasiminimisers with `ε_k → 0` converge in `U` to `feMinSol B ℓbar U_h V_h hβ`. -/
theorem tendsto_feMinSol_of_isDeltaEmulator_quasiminimiser_seq {B : U →L[ℝ] U →L[ℝ] ℝ}
    {ℓbar : StrongDual ℝ U} {U_h V_h : Submodule ℝ U} [CompleteSpace U_h] [CompleteSpace V_h]
    {β : ℝ} (hβ : (B.bilinearComp U_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith β)
    {d : ℕ} {ws : List ℕ} {ρ : ℝ → ℝ}
    {π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U} (hπ : ∀ f, π_h f ∈ U_h)
    {δ : ℝ} (hδ : IsDeltaEmulator d ws ρ π_h U_h δ)
    {ε : ℕ → ℝ} {u_seq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : ∀ k, IsFEINNQuasiminimiser B ℓbar V_h d ws ρ π_h (ε k) (u_seq k))
    (hε : Filter.Tendsto ε Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k ↦ π_h (u_seq k)) Filter.atTop
      (nhds (feMinSol B ℓbar U_h V_h hβ)) :=
  tendsto_feMinSol_of_quasiminimiser_seq hβ hπ
    (closure_interpManifold_eq_of_isDeltaEmulator hπ hδ) hq hε

/-- Sharp `δ`-emulator quasiminimiser error bound with constant `1 + 3 * γ / β`: when `(d, ws, ρ)`
is a `δ`-emulator of `U_h`, every `ε`-quasiminimiser `u_N` under exact discrete Dirichlet lifting
satisfies `‖u - π_h u_N‖ ≤ (1 + 3 * γ / β) * inf_{w_h ∈ U_h} ‖u - w_h‖ + ε / β`. -/
theorem deltaEmulator_quasiminimiser_error_sharp {B : U →L[ℝ] U →L[ℝ] ℝ} {ℓbar : StrongDual ℝ U}
    {U_h V_h : Submodule ℝ U} [FiniteDimensional ℝ U_h] [CompleteSpace V_h] {β : ℝ}
    (hβ : (B.bilinearComp U_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith β)
    {d : ℕ} {ws : List ℕ} {ρ : ℝ → ℝ}
    {π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U} (hπ : ∀ f, π_h f ∈ U_h)
    {δ : ℝ} (hδ : IsDeltaEmulator d ws ρ π_h U_h δ)
    {γ : ℝ} (hγ : 0 ≤ γ) (hB : ∀ x y : U, B x y ≤ γ * ‖x‖ * ‖y‖)
    {u : U} (hlift : ∀ v_h ∈ V_h, ℓbar v_h = B u v_h)
    {ε : ℝ} {u_N : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : IsFEINNQuasiminimiser B ℓbar V_h d ws ρ π_h ε u_N) :
    ‖u - π_h u_N‖ ≤
      (1 + 3 * γ / β) * sInf ((fun w_h : U ↦ ‖u - w_h‖) '' (U_h : Set U)) + ε / β := by
  rw [← sInf_dist_interpManifold_eq_of_isDeltaEmulator hπ hδ u]
  exact feinn_quasiminimiser_error_sharp hβ hπ hγ hB hlift hq

/-- Quasiminimiser a priori error bound for `δ`-emulators with factor `feinnRho γ β`: when
`(d, ws, ρ)` is a `δ`-emulator of `U_h`, every `ε`-quasiminimiser `u_N` under exact discrete
Dirichlet lifting satisfies `‖u - π_h u_N‖ ≤ feinnRho γ β * inf_{w_h ∈ U_h} ‖u - w_h‖ + ε / β`. -/
theorem deltaEmulator_quasiminimiser_error {B : U →L[ℝ] U →L[ℝ] ℝ} {ℓbar : StrongDual ℝ U}
    {U_h V_h : Submodule ℝ U} [FiniteDimensional ℝ U_h] [CompleteSpace V_h] {β : ℝ}
    (hβ : (B.bilinearComp U_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith β)
    {d : ℕ} {ws : List ℕ} {ρ : ℝ → ℝ}
    {π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U} (hπ : ∀ f, π_h f ∈ U_h)
    {δ : ℝ} (hδ : IsDeltaEmulator d ws ρ π_h U_h δ)
    {γ : ℝ} (hγ : 0 ≤ γ) (hB : ∀ x y : U, B x y ≤ γ * ‖x‖ * ‖y‖)
    {u : U} (hlift : ∀ v_h ∈ V_h, ℓbar v_h = B u v_h)
    {ε : ℝ} {u_N : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : IsFEINNQuasiminimiser B ℓbar V_h d ws ρ π_h ε u_N) :
    ‖u - π_h u_N‖ ≤
      feinnRho γ β * sInf ((fun w_h : U ↦ ‖u - w_h‖) '' (U_h : Set U)) + ε / β := by
  rw [← sInf_dist_interpManifold_eq_of_isDeltaEmulator hπ hδ u]
  exact feinn_quasiminimiser_error hβ hπ hγ hB hlift hq

end ExactAndQuasiEmulationError

/-! ### 2. Interpolation Equivalence Relation & Quotient Space `N / ~` -/

section QuotientAlgebraic

variable {U : Type*} [AddCommGroup U] [Module ℝ U]

/-- Equivalence relation `~` on `nnManifold d ws ρ` identifying two neural network realizations
whose finite element interpolations coincide (`π_h u₁ = π_h u₂`). -/
def interpSetoid (d : ℕ) (ws : List ℕ) (ρ : ℝ → ℝ)
    (π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U) : Setoid (nnManifold d ws ρ) where
  r u₁ u₂ := π_h u₁.1 = π_h u₂.1
  iseqv :=
    { refl := fun _ ↦ rfl
      symm := fun h ↦ h.symm
      trans := fun h₁ h₂ ↦ h₁.trans h₂ }

/-- Two realizations in `nnManifold d ws ρ` are `interpSetoid`-related iff their `π_h`
interpolations are equal. -/
@[simp]
lemma interpSetoid_rel {d : ℕ} {ws : List ℕ} {ρ : ℝ → ℝ}
    {π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U}
    (u₁ u₂ : nnManifold d ws ρ) :
    (interpSetoid d ws ρ π_h).r u₁ u₂ ↔ π_h u₁.1 = π_h u₂.1 := by rfl

/-- Quotient space `N / ~` of neural network realizations modulo finite element interpolation
equivalence. -/
abbrev NNQuotient (d : ℕ) (ws : List ℕ) (ρ : ℝ → ℝ)
    (π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U) :=
  Quotient (interpSetoid d ws ρ π_h)

/-- Fiber / equivalence class `[u_h] = { v ∈ nnManifold d ws ρ | π_h v = u_h } ⊆ N` of neural
network realizations interpolating to `u_h ∈ U`. -/
def interpEquivClass (d : ℕ) (ws : List ℕ) (ρ : ℝ → ℝ)
    (π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U) (u_h : U) :
    Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  { v ∈ nnManifold d ws ρ | π_h v = u_h }

lemma interpEquivClass_def (d : ℕ) (ws : List ℕ) (ρ : ℝ → ℝ)
    (π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U) (u_h : U) :
    interpEquivClass d ws ρ π_h u_h = { v ∈ nnManifold d ws ρ | π_h v = u_h } := by rfl

/-- Membership in `interpEquivClass d ws ρ π_h u_h` holds iff the realization belongs to
`nnManifold d ws ρ` and interpolates to `u_h`. -/
@[simp]
lemma mem_interpEquivClass_iff {d : ℕ} {ws : List ℕ} {ρ : ℝ → ℝ}
    {π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U} {u_h : U}
    {v : EuclideanSpace ℝ (Fin d) → ℝ} :
    v ∈ interpEquivClass d ws ρ π_h u_h ↔ v ∈ nnManifold d ws ρ ∧ π_h v = u_h := by rfl

/-- Canonical bijection `N / ~ ≃ N_h` between the quotient space `NNQuotient d ws ρ π_h` and the
interpolated neural network manifold `interpManifold d ws ρ π_h`. -/
def quotientInterpEquiv (d : ℕ) (ws : List ℕ) (ρ : ℝ → ℝ)
    (π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U) :
    NNQuotient d ws ρ π_h ≃ interpManifold d ws ρ π_h :=
  Equiv.ofBijective
    (Quotient.lift
      (fun u : nnManifold d ws ρ ↦
        (⟨π_h u.1, mem_interpManifold_iff.mpr ⟨u.1, u.2, rfl⟩⟩ :
          interpManifold d ws ρ π_h))
      fun _ _ h ↦ Subtype.ext h)
    ⟨by
        intro q₁ q₂ hq
        refine Quotient.inductionOn₂ q₁ q₂ (fun u₁ u₂ h ↦ ?_) hq
        exact Quotient.sound (Subtype.ext_iff.mp h),
      by
        rintro ⟨w_h, hw_h⟩
        rcases mem_interpManifold_iff.mp hw_h with ⟨w, hw, hpi⟩
        exact ⟨Quotient.mk (interpSetoid d ws ρ π_h) ⟨w, hw⟩, Subtype.ext hpi⟩⟩

/-- Evaluating `quotientInterpEquiv` on the equivalence class of `u : nnManifold d ws ρ` yields
the subtype element `⟨π_h u.1, ...⟩` in `interpManifold d ws ρ π_h`. -/
lemma quotientInterpEquiv_mk {d : ℕ} {ws : List ℕ} {ρ : ℝ → ℝ}
    {π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U} (u : nnManifold d ws ρ) :
    quotientInterpEquiv d ws ρ π_h (Quotient.mk (interpSetoid d ws ρ π_h) u) =
      ⟨π_h u.1, mem_interpManifold_iff.mpr ⟨u.1, u.2, rfl⟩⟩ := by rfl

/-- Evaluating `quotientInterpEquiv` on the equivalence class of `u : nnManifold d ws ρ` yields
`π_h u.1` as an element of `U`. -/
@[simp]
lemma coe_quotientInterpEquiv_mk {d : ℕ} {ws : List ℕ} {ρ : ℝ → ℝ}
    {π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U} (u : nnManifold d ws ρ) :
    (quotientInterpEquiv d ws ρ π_h (Quotient.mk (interpSetoid d ws ρ π_h) u)).1 =
      π_h u.1 := by rfl

/-- The inverse equivalence `(quotientInterpEquiv d ws ρ π_h).symm` maps the interpolated point
`⟨π_h u.1, hu⟩` back to the equivalence class of `u`. -/
@[simp]
lemma quotientInterpEquiv_symm_mk {d : ℕ} {ws : List ℕ} {ρ : ℝ → ℝ}
    {π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U}
    (u : nnManifold d ws ρ) (hu : π_h u.1 ∈ interpManifold d ws ρ π_h) :
    (quotientInterpEquiv d ws ρ π_h).symm ⟨π_h u.1, hu⟩ =
      Quotient.mk (interpSetoid d ws ρ π_h) u := by
  apply (quotientInterpEquiv d ws ρ π_h).injective
  ext
  simp

end QuotientAlgebraic

section QuotientHilbert

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- Well-defined FEINN residual loss functional descended to the quotient space `N / ~`. -/
def quotientLoss (B : U →L[ℝ] U →L[ℝ] ℝ) (ℓbar : StrongDual ℝ U) (V_h : Submodule ℝ U)
    [CompleteSpace V_h] (d : ℕ) (ws : List ℕ) (ρ : ℝ → ℝ)
    (π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U) (q : NNQuotient d ws ρ π_h) : ℝ :=
  ‖rieszResidual B ℓbar V_h (quotientInterpEquiv d ws ρ π_h q).1‖

lemma quotientLoss_def (B : U →L[ℝ] U →L[ℝ] ℝ) (ℓbar : StrongDual ℝ U)
    (V_h : Submodule ℝ U) [CompleteSpace V_h] (d : ℕ) (ws : List ℕ) (ρ : ℝ → ℝ)
    (π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U) (q : NNQuotient d ws ρ π_h) :
    quotientLoss B ℓbar V_h d ws ρ π_h q =
      ‖rieszResidual B ℓbar V_h (quotientInterpEquiv d ws ρ π_h q).1‖ := by rfl

/-- On a representative `u : nnManifold d ws ρ`, `quotientLoss` equals `feinnLoss`. -/
@[simp]
lemma quotientLoss_mk (B : U →L[ℝ] U →L[ℝ] ℝ) (ℓbar : StrongDual ℝ U)
    (V_h : Submodule ℝ U) [CompleteSpace V_h] {d : ℕ} {ws : List ℕ} {ρ : ℝ → ℝ}
    (π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U) (u : nnManifold d ws ρ) :
    quotientLoss B ℓbar V_h d ws ρ π_h (Quotient.mk (interpSetoid d ws ρ π_h) u) =
      feinnLoss B ℓbar V_h π_h u.1 := by
  rw [quotientLoss_def, coe_quotientInterpEquiv_mk, feinnLoss_def]

/-- Under exact emulation, a quotient class `q_star ∈ N / ~` minimises `quotientLoss` iff its
interpolated representative equals `feMinSol B ℓbar U_h V_h hβ`. -/
theorem quotientLoss_minimizer_iff_eq_feMinSol {B : U →L[ℝ] U →L[ℝ] ℝ}
    {ℓbar : StrongDual ℝ U} {U_h V_h : Submodule ℝ U}
    [CompleteSpace U_h] [CompleteSpace V_h] {β : ℝ}
    (hβ : (B.bilinearComp U_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith β)
    {d : ℕ} {ws : List ℕ} {ρ : ℝ → ℝ}
    {π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U}
    (hemul : interpManifold d ws ρ π_h = (U_h : Set U))
    (q_star : NNQuotient d ws ρ π_h) :
    (∀ q, quotientLoss B ℓbar V_h d ws ρ π_h q_star ≤
      quotientLoss B ℓbar V_h d ws ρ π_h q) ↔
      (quotientInterpEquiv d ws ρ π_h q_star).1 = feMinSol B ℓbar U_h V_h hβ := by
  have hmem : (quotientInterpEquiv d ws ρ π_h q_star).1 ∈ U_h :=
    SetLike.mem_coe.mp (hemul ▸ (quotientInterpEquiv d ws ρ π_h q_star).2)
  rw [← forall_norm_rieszResidual_le_iff_eq_feMinSol hβ hmem]
  constructor
  · intro hmin w_h hw_h
    have hw_interp : w_h ∈ interpManifold d ws ρ π_h := hemul.symm ▸ hw_h
    let q := (quotientInterpEquiv d ws ρ π_h).symm ⟨w_h, hw_interp⟩
    have hq := hmin q
    have hq_val : (quotientInterpEquiv d ws ρ π_h q).1 = w_h :=
      congrArg Subtype.val ((quotientInterpEquiv d ws ρ π_h).apply_symm_apply ⟨w_h, hw_interp⟩)
    rwa [quotientLoss_def, quotientLoss_def, hq_val] at hq
  · intro hmin q
    rw [quotientLoss_def, quotientLoss_def]
    exact hmin _ (SetLike.mem_coe.mp (hemul ▸ (quotientInterpEquiv d ws ρ π_h q).2))

/-- Quotient well-posedness under exact emulation: when
`interpManifold d ws ρ π_h = (U_h : Set U)`, there exists a unique equivalence class
`q_star : NNQuotient d ws ρ π_h` minimising `quotientLoss`, and its interpolated representative is
`feMinSol B ℓbar U_h V_h hβ`. -/
theorem existsUnique_quotientMinimizer_of_interpManifold_eq {B : U →L[ℝ] U →L[ℝ] ℝ}
    {ℓbar : StrongDual ℝ U} {U_h V_h : Submodule ℝ U}
    [CompleteSpace U_h] [CompleteSpace V_h] {β : ℝ}
    (hβ : (B.bilinearComp U_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith β)
    {d : ℕ} {ws : List ℕ} {ρ : ℝ → ℝ}
    {π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U}
    (hemul : interpManifold d ws ρ π_h = (U_h : Set U)) :
    ∃ q_star : NNQuotient d ws ρ π_h,
      (∀ q, quotientLoss B ℓbar V_h d ws ρ π_h q_star ≤
        quotientLoss B ℓbar V_h d ws ρ π_h q) ∧
      (quotientInterpEquiv d ws ρ π_h q_star).1 = feMinSol B ℓbar U_h V_h hβ ∧
      ∀ q', (∀ q, quotientLoss B ℓbar V_h d ws ρ π_h q' ≤
        quotientLoss B ℓbar V_h d ws ρ π_h q) → q' = q_star := by
  have hu_interp : feMinSol B ℓbar U_h V_h hβ ∈ interpManifold d ws ρ π_h :=
    hemul.symm ▸ feMinSol_mem B ℓbar U_h V_h hβ
  let q_star := (quotientInterpEquiv d ws ρ π_h).symm ⟨feMinSol B ℓbar U_h V_h hβ, hu_interp⟩
  have hval : (quotientInterpEquiv d ws ρ π_h q_star).1 = feMinSol B ℓbar U_h V_h hβ := by
    simp [q_star]
  refine ⟨q_star, (quotientLoss_minimizer_iff_eq_feMinSol hβ hemul q_star).mpr hval, hval, ?_⟩
  intro q' hq'
  have hq'_val := (quotientLoss_minimizer_iff_eq_feMinSol hβ hemul q').mp hq'
  exact (quotientInterpEquiv d ws ρ π_h).injective (Subtype.ext (hq'_val.trans hval.symm))

private lemma feinnInfLoss_eq_zero_and_dist_le_of_mem_closure {B : U →L[ℝ] U →L[ℝ] ℝ}
    {ℓbar : StrongDual ℝ U} {U_h V_h : Submodule ℝ U} [CompleteSpace V_h] {β : ℝ}
    (hβ : (B.bilinearComp U_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith β)
    {d : ℕ} {ws : List ℕ} {ρ : ℝ → ℝ}
    {π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U} (hπ : ∀ f, π_h f ∈ U_h)
    {u_h : U} (hu_h : IsPetrovGalerkinSol B ℓbar U_h V_h u_h)
    (hu_cl : u_h ∈ closure (interpManifold d ws ρ π_h))
    {ε : ℝ} {u_N : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : IsFEINNQuasiminimiser B ℓbar V_h d ws ρ π_h ε u_N) :
    feinnInfLoss B ℓbar V_h d ws ρ π_h = 0 ∧ ‖π_h u_N - u_h‖ ≤ ε / β := by
  have hu_h_mem : u_h ∈ U_h := (isPetrovGalerkinSol_iff.mp hu_h).1
  have hr_zero : rieszResidual B ℓbar V_h u_h = 0 :=
    (rieszResidual_eq_zero_iff hu_h_mem).mpr hu_h
  have hinf_zero : feinnInfLoss B ℓbar V_h d ws ρ π_h = 0 := by
    rw [feinnInfLoss_def]
    have hbdd : BddBelow ((fun w_h : U ↦ ‖rieszResidual B ℓbar V_h w_h‖) ''
        closure (interpManifold d ws ρ π_h)) :=
      ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩
    apply le_antisymm
    · have hle := csInf_le hbdd ⟨u_h, hu_cl, rfl⟩
      simpa [hr_zero] using hle
    · apply Real.sInf_nonneg
      rintro _ ⟨_, _, rfl⟩
      exact norm_nonneg _
  refine ⟨hinf_zero, ?_⟩
  have hloss_le : ‖rieszResidual B ℓbar V_h (π_h u_N)‖ ≤ ε := by
    have h := (isFEINNQuasiminimiser_iff.mp hq).2
    rwa [feinnLoss_def, hinf_zero, zero_add] at h
  have hlow := (rieszResidual_sub_bounds ℓbar hβ (norm_nonneg B)
    (opNorm_bound_bilinear B) (hπ u_N) hu_h_mem).1
  rw [hr_zero, sub_zero] at hlow
  exact (le_div_iff₀ hβ.pos).mpr (by linarith)

/-- Quasi-emulation proximity in the quotient space: when `(d, ws, ρ)` is a `δ`-emulator of `U_h`
and `u_h ∈ U_h` solves the Petrov–Galerkin problem, the closure loss infimum vanishes
(`feinnInfLoss = 0`) and every `ε`-quasiminimiser `u_N` satisfies `‖π_h u_N - u_h‖ ≤ ε / β`. -/
theorem quotient_quasiminimiser_dist_le {B : U →L[ℝ] U →L[ℝ] ℝ} {ℓbar : StrongDual ℝ U}
    {U_h V_h : Submodule ℝ U} [CompleteSpace U_h] [CompleteSpace V_h] {β : ℝ}
    (hβ : (B.bilinearComp U_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith β)
    {d : ℕ} {ws : List ℕ} {ρ : ℝ → ℝ}
    {π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U} (hπ : ∀ f, π_h f ∈ U_h)
    {δ : ℝ} (hδ : IsDeltaEmulator d ws ρ π_h U_h δ)
    {u_h : U} (hu_h : IsPetrovGalerkinSol B ℓbar U_h V_h u_h)
    {ε : ℝ} {u_N : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : IsFEINNQuasiminimiser B ℓbar V_h d ws ρ π_h ε u_N) :
    feinnInfLoss B ℓbar V_h d ws ρ π_h = 0 ∧ ‖π_h u_N - u_h‖ ≤ ε / β := by
  have hu_cl : u_h ∈ closure (interpManifold d ws ρ π_h) := by
    rw [closure_interpManifold_eq_of_isDeltaEmulator hπ hδ]
    exact (isPetrovGalerkinSol_iff.mp hu_h).1
  exact feinnInfLoss_eq_zero_and_dist_le_of_mem_closure hβ hπ hu_h hu_cl hq

end QuotientHilbert

/-! ### 3. Generalisation Error & Proposition 3.13 -/

section InterpComplementAlgebraic

variable {U : Type*} [AddCommGroup U] [Module ℝ U]

/-- Interpolation-complement operator `π_h^⊥(v) = embed v - π_h v` measuring the component of a
neural network realization `v` invisible to the finite element interpolant `π_h` relative to a
function-space embedding `embed : (ℝ^d → ℝ) →ₗ[ℝ] U`. -/
def interpComplement {d : ℕ} (embed π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U)
    (v : EuclideanSpace ℝ (Fin d) → ℝ) : U :=
  embed v - π_h v

lemma interpComplement_def {d : ℕ} (embed π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U)
    (v : EuclideanSpace ℝ (Fin d) → ℝ) :
    interpComplement embed π_h v = embed v - π_h v := by rfl

/-- Evaluating `interpComplement embed π_h` at `v` yields `embed v - π_h v`. -/
@[simp]
lemma interpComplement_apply {d : ℕ} (embed π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U)
    (v : EuclideanSpace ℝ (Fin d) → ℝ) :
    interpComplement embed π_h v = embed v - π_h v := by rfl

end InterpComplementAlgebraic

section GeneralisationErrorHilbert

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- Pointwise generalisation error bound: for the Petrov–Galerkin solution `u_h ∈ closure N_h`, any
`ε`-quasiminimiser `u_N`, and any realization `v ∈ [π_h u_N]`, every `u : U` satisfies
`‖u - embed v‖ ≤ ‖u - u_h‖ + ‖interpComplement embed π_h v‖ + ε / β`. -/
theorem generalisation_error_pointwise {B : U →L[ℝ] U →L[ℝ] ℝ} {ℓbar : StrongDual ℝ U}
    {U_h V_h : Submodule ℝ U} [CompleteSpace V_h] {β : ℝ}
    {u_h : U} (hu_h : IsPetrovGalerkinSol B ℓbar U_h V_h u_h)
    {d : ℕ} {ws : List ℕ} {ρ : ℝ → ℝ}
    {π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U}
    (hu_cl : u_h ∈ closure (interpManifold d ws ρ π_h))
    (hβ : (B.bilinearComp U_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith β)
    (hπ : ∀ f, π_h f ∈ U_h)
    {ε : ℝ} {u_N v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : IsFEINNQuasiminimiser B ℓbar V_h d ws ρ π_h ε u_N)
    (hv : v ∈ interpEquivClass d ws ρ π_h (π_h u_N))
    (embed : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U) (u : U) :
    ‖u - embed v‖ ≤ ‖u - u_h‖ + ‖interpComplement embed π_h v‖ + ε / β := by
  have hdist := (feinnInfLoss_eq_zero_and_dist_le_of_mem_closure hβ hπ hu_h hu_cl hq).2
  have hpi_v : π_h v = π_h u_N := (mem_interpEquivClass_iff.mp hv).2
  have hdecomp :
      u - embed v = (u - u_h) - interpComplement embed π_h v - (π_h u_N - u_h) := by
    rw [interpComplement_def, hpi_v]
    abel
  calc ‖u - embed v‖
      = ‖(u - u_h) - interpComplement embed π_h v - (π_h u_N - u_h)‖ := by rw [hdecomp]
    _ ≤ ‖(u - u_h) - interpComplement embed π_h v‖ + ‖π_h u_N - u_h‖ := norm_sub_le _ _
    _ ≤ ‖u - u_h‖ + ‖interpComplement embed π_h v‖ + ‖π_h u_N - u_h‖ := by
        linarith [norm_sub_le (u - u_h) (interpComplement embed π_h v)]
    _ ≤ ‖u - u_h‖ + ‖interpComplement embed π_h v‖ + ε / β := by linarith

/-- Real-supremum generalisation error bound: when `{ ‖π_h^⊥(w)‖ : w ∈ [π_h u_N] }` is bounded
above in `ℝ`, every realization `v ∈ [π_h u_N]` of an `ε`-quasiminimiser `u_N` satisfies
`‖u - embed v‖ ≤ ‖u - u_h‖ + sup_{w ∈ [π_h u_N]} ‖π_h^⊥(w)‖ + ε / β`. -/
theorem generalisation_error_sSup {B : U →L[ℝ] U →L[ℝ] ℝ} {ℓbar : StrongDual ℝ U}
    {U_h V_h : Submodule ℝ U} [CompleteSpace V_h] {β : ℝ}
    {u_h : U} (hu_h : IsPetrovGalerkinSol B ℓbar U_h V_h u_h)
    {d : ℕ} {ws : List ℕ} {ρ : ℝ → ℝ}
    {π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U}
    (hu_cl : u_h ∈ closure (interpManifold d ws ρ π_h))
    (hβ : (B.bilinearComp U_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith β)
    (hπ : ∀ f, π_h f ∈ U_h)
    {ε : ℝ} {u_N v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : IsFEINNQuasiminimiser B ℓbar V_h d ws ρ π_h ε u_N)
    (hv : v ∈ interpEquivClass d ws ρ π_h (π_h u_N))
    (embed : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U)
    (hbdd : BddAbove ((fun w ↦ ‖interpComplement embed π_h w‖) ''
      interpEquivClass d ws ρ π_h (π_h u_N)))
    (u : U) :
    ‖u - embed v‖ ≤
      ‖u - u_h‖ +
        sSup ((fun w ↦ ‖interpComplement embed π_h w‖) ''
          interpEquivClass d ws ρ π_h (π_h u_N)) +
        ε / β := by
  have hpt := generalisation_error_pointwise hu_h hu_cl hβ hπ hq hv embed u
  have hle_sup :
      ‖interpComplement embed π_h v‖ ≤
        sSup ((fun w ↦ ‖interpComplement embed π_h w‖) ''
          interpEquivClass d ws ρ π_h (π_h u_N)) :=
    le_csSup hbdd ⟨v, hv, rfl⟩
  linarith

/-- Real-supremum generalisation error bound under `δ`-emulation: when `(d, ws, ρ)` is a
`δ`-emulator of a complete trial space `U_h`, every realization `v ∈ [π_h u_N]` of an
`ε`-quasiminimiser satisfies the total error decomposition into finite element, generalisation, and
training errors. -/
theorem generalisation_error_sSup_of_isDeltaEmulator {B : U →L[ℝ] U →L[ℝ] ℝ}
    {ℓbar : StrongDual ℝ U} {U_h V_h : Submodule ℝ U}
    [CompleteSpace U_h] [CompleteSpace V_h] {β : ℝ}
    {u_h : U} (hu_h : IsPetrovGalerkinSol B ℓbar U_h V_h u_h)
    {d : ℕ} {ws : List ℕ} {ρ : ℝ → ℝ}
    {π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U}
    (hβ : (B.bilinearComp U_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith β)
    (hπ : ∀ f, π_h f ∈ U_h)
    {δ : ℝ} (hδ : IsDeltaEmulator d ws ρ π_h U_h δ)
    {ε : ℝ} {u_N v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : IsFEINNQuasiminimiser B ℓbar V_h d ws ρ π_h ε u_N)
    (hv : v ∈ interpEquivClass d ws ρ π_h (π_h u_N))
    (embed : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U)
    (hbdd : BddAbove ((fun w ↦ ‖interpComplement embed π_h w‖) ''
      interpEquivClass d ws ρ π_h (π_h u_N)))
    (u : U) :
    ‖u - embed v‖ ≤
      ‖u - u_h‖ +
        sSup ((fun w ↦ ‖interpComplement embed π_h w‖) ''
          interpEquivClass d ws ρ π_h (π_h u_N)) +
        ε / β := by
  have hu_cl : u_h ∈ closure (interpManifold d ws ρ π_h) := by
    rw [closure_interpManifold_eq_of_isDeltaEmulator hπ hδ]
    exact (isPetrovGalerkinSol_iff.mp hu_h).1
  exact generalisation_error_sSup hu_h hu_cl hβ hπ hq hv embed hbdd u

/-- Unconditional `[0, ∞]`-valued generalisation error bound: valued in `ℝ≥0∞` without any
`BddAbove` assumption (allowing the equivalence-class supremum to be `∞` when unregularised), every
realization `v ∈ [π_h u_N]` of an `ε`-quasiminimiser satisfies
`ENNReal.ofReal ‖u - embed v‖ ≤ ENNReal.ofReal ‖u - u_h‖ + ⨆_{w ∈ [π_h u_N]} ‖π_h^⊥(w)‖ + ε / β`.
Note that `0 ≤ ‖π_h u_N - u_h‖ ≤ ε / β` holds automatically under `hu_h`, `hu_cl`, and `hq`. -/
theorem generalisation_error_iSup_ennreal {B : U →L[ℝ] U →L[ℝ] ℝ} {ℓbar : StrongDual ℝ U}
    {U_h V_h : Submodule ℝ U} [CompleteSpace V_h] {β : ℝ}
    {u_h : U} (hu_h : IsPetrovGalerkinSol B ℓbar U_h V_h u_h)
    {d : ℕ} {ws : List ℕ} {ρ : ℝ → ℝ}
    {π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U}
    (hu_cl : u_h ∈ closure (interpManifold d ws ρ π_h))
    (hβ : (B.bilinearComp U_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith β)
    (hπ : ∀ f, π_h f ∈ U_h)
    {ε : ℝ} {u_N v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : IsFEINNQuasiminimiser B ℓbar V_h d ws ρ π_h ε u_N)
    (hv : v ∈ interpEquivClass d ws ρ π_h (π_h u_N))
    (embed : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U) (u : U) :
    ENNReal.ofReal ‖u - embed v‖ ≤
      ENNReal.ofReal ‖u - u_h‖ +
        (⨆ w ∈ interpEquivClass d ws ρ π_h (π_h u_N),
          ENNReal.ofReal ‖interpComplement embed π_h w‖) +
        ENNReal.ofReal (ε / β) := by
  have hpt := generalisation_error_pointwise hu_h hu_cl hβ hπ hq hv embed u
  calc ENNReal.ofReal ‖u - embed v‖
      ≤ ENNReal.ofReal (‖u - u_h‖ + ‖interpComplement embed π_h v‖ + ε / β) :=
        ENNReal.ofReal_le_ofReal hpt
    _ ≤ ENNReal.ofReal (‖u - u_h‖ + ‖interpComplement embed π_h v‖) +
          ENNReal.ofReal (ε / β) := ENNReal.ofReal_add_le
    _ ≤ ENNReal.ofReal ‖u - u_h‖ + ENNReal.ofReal ‖interpComplement embed π_h v‖ +
          ENNReal.ofReal (ε / β) := by
        gcongr
        exact ENNReal.ofReal_add_le
    _ ≤ ENNReal.ofReal ‖u - u_h‖ +
          (⨆ w ∈ interpEquivClass d ws ρ π_h (π_h u_N),
            ENNReal.ofReal ‖interpComplement embed π_h w‖) +
          ENNReal.ofReal (ε / β) := by
        gcongr
        exact le_iSup₂_of_le v hv le_rfl

end GeneralisationErrorHilbert

section KernelRayNormed

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Kernel-ray unboundedness of unregularised equivalence classes: because `nnManifold d ws ρ` is
closed under arbitrary scalar multiplication (`smul_mem_nnManifold`), any realization
`z ∈ nnManifold d ws ρ` in the kernel of `π_h` (`π_h z = 0`) with `embed z ≠ 0` forces
`{ ‖interpComplement embed π_h w‖ : w ∈ [0] }` to be unbounded above in `ℝ`. -/
theorem not_bddAbove_interpComplement_of_kernel_ray {d : ℕ} {ws : List ℕ} {ρ : ℝ → ℝ}
    {embed π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U}
    (hray : ∃ z ∈ nnManifold d ws ρ, π_h z = 0 ∧ embed z ≠ 0) :
    ¬ BddAbove ((fun w ↦ ‖interpComplement embed π_h w‖) '' interpEquivClass d ws ρ π_h 0) := by
  rcases hray with ⟨z, hz_mem, hz_ker, hz_ne⟩
  rintro ⟨M, hM⟩
  have hz_pos : 0 < ‖embed z‖ := norm_pos_iff.mpr hz_ne
  let c : ℝ := (max M 0 + 1) / ‖embed z‖
  have hc_pos : 0 < c := div_pos (add_pos_of_nonneg_of_pos (le_max_right M 0) zero_lt_one) hz_pos
  have hcz_mem : c • z ∈ interpEquivClass d ws ρ π_h 0 := by
    rw [mem_interpEquivClass_iff]
    exact ⟨smul_mem_nnManifold c hz_mem, by rw [map_smul, hz_ker, smul_zero]⟩
  have hle : ‖interpComplement embed π_h (c • z)‖ ≤ M := hM ⟨c • z, hcz_mem, rfl⟩
  have hval : ‖interpComplement embed π_h (c • z)‖ = max M 0 + 1 := by
    rw [interpComplement_def, map_smul, map_smul, hz_ker, smul_zero, sub_zero, norm_smul,
      Real.norm_of_nonneg hc_pos.le]
    exact div_mul_cancel₀ (max M 0 + 1) hz_pos.ne'
  linarith [le_max_left M 0]

/-- Concrete ReLU midpoint-spike witness: on the 3-point grid `{0, 1 / 2, 1}` modeled in
`EuclideanSpace ℝ (Fin 3)`, where `π_h` performs coarse linear interpolation from mesh nodes `0` and
`1` while `embed` evaluates at all three points `0`, `1 / 2`, and `1`, the 1-hidden-layer ReLU
realization `z(x) = reluHat1D (4 * (x 0 - 1 / 2))` in `nnManifold 1 [3] NeuralNetwork.relu` vanishes
at both mesh nodes (`π_h z = 0`) yet satisfies `embed z ≠ 0`, making `‖π_h^⊥(·)‖` unbounded above
on `[0]`. -/
theorem exists_relu_midpoint_spike_unbounded :
    ∃ (nodes : Fin 2 → EuclideanSpace ℝ (Fin 1))
      (U_h : Submodule ℝ (EuclideanSpace ℝ (Fin 3)))
      (embed π_h : (EuclideanSpace ℝ (Fin 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
      (z : EuclideanSpace ℝ (Fin 1) → ℝ),
      Function.Injective nodes ∧
      IsAdaptiveNodalInterpolant nodes π_h U_h ∧
      z ∈ nnManifold 1 [3] NeuralNetwork.relu ∧
      (∀ i : Fin 2, z (nodes i) = 0) ∧
      π_h z = 0 ∧
      embed z ≠ 0 ∧
      ¬ BddAbove
        ((fun w ↦ ‖interpComplement embed π_h w‖) ''
          interpEquivClass 1 [3] NeuralNetwork.relu π_h 0) := by
  let x₀ : EuclideanSpace ℝ (Fin 1) := 0
  let x_mid : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 2 : ℝ)
  let x₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  let nodes : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![x₀, x₁]
  have hnodes : Function.Injective nodes := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · have h := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) hij
      simp [nodes, x₀, x₁] at h
    · have h := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) hij
      simp [nodes, x₀, x₁] at h
    · rfl
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  let φ₀ : EuclideanSpace ℝ (Fin 3) := e₀ + (1 / 2 : ℝ) • e₁
  let φ₁ : EuclideanSpace ℝ (Fin 3) := (1 / 2 : ℝ) • e₁ + e₂
  let U_h : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := Submodule.span ℝ {φ₀, φ₁}
  let embed : (EuclideanSpace ℝ (Fin 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun f ↦ f x₀ • e₀ + f x_mid • e₁ + f x₁ • e₂
      map_add' := fun f g ↦ by simp only [Pi.add_apply, add_smul]; abel
      map_smul' := fun c f ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, smul_add] }
  let π_h : (EuclideanSpace ℝ (Fin 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun f ↦ f (nodes 0) • φ₀ + f (nodes 1) • φ₁
      map_add' := fun f g ↦ by simp only [Pi.add_apply, add_smul]; abel
      map_smul' := fun c f ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, smul_add] }
  have hπ : IsAdaptiveNodalInterpolant nodes π_h U_h := by
    rw [isAdaptiveNodalInterpolant_iff]
    refine ⟨fun f ↦ ?_, fun f g hfg ↦ ?_, fun u_h hu_h ↦ ?_⟩
    · exact U_h.add_mem
        (U_h.smul_mem _ (Submodule.subset_span (Set.mem_insert φ₀ {φ₁})))
        (U_h.smul_mem _ (Submodule.subset_span (Set.mem_insert_of_mem φ₀ rfl)))
    · change f (nodes 0) • φ₀ + f (nodes 1) • φ₁ = g (nodes 0) • φ₀ + g (nodes 1) • φ₁
      rw [hfg 0, hfg 1]
    · obtain ⟨c₀, c₁, rfl⟩ := Submodule.mem_span_pair.mp hu_h
      refine ⟨![c₀, c₁], fun f hf ↦ ?_⟩
      change f (nodes 0) • φ₀ + f (nodes 1) • φ₁ = c₀ • φ₀ + c₁ • φ₁
      have hf0 := hf 0
      have hf1 := hf 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hf0 hf1
      rw [hf0, hf1]
  let L₁ : NeuralNetwork.AffineLayer 1 3 :=
    { weight := Matrix.of fun _ _ ↦ 4
      bias := fun j ↦ if j = 0 then -1 else if j = 1 then -2 else -3 }
  let L₂ : NeuralNetwork.AffineLayer 3 1 :=
    { weight := Matrix.of fun _ j ↦ if j = 0 then 1 else if j = 1 then -2 else 1
      bias := 0 }
  let z : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ reluHat1D (4 * (x.ofLp 0 - 1 / 2))
  have hz_mem : z ∈ nnManifold 1 [3] NeuralNetwork.relu := by
    rw [mem_nnManifold_iff]
    refine ⟨⟨3, .cons L₁ .nil⟩, L₂, ?_⟩
    ext x
    rw [evalHiddenLast_def]
    simp only [z, L₁, L₂, hiddenFeatures_cons, hiddenFeatures_nil,
      NeuralNetwork.multidimAct_apply, NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec,
      dotProduct, Matrix.of_apply, Fin.sum_univ_one, Fin.sum_univ_three, Fin.isValue, ↓reduceIte,
      Fin.reduceEq, Pi.zero_apply, add_zero, reluHat1D_def]
    have h0 : 4 * x.ofLp 0 + -1 = 4 * (x.ofLp 0 - 1 / 2) + 1 := by ring
    have h1 : 4 * x.ofLp 0 + -2 = 4 * (x.ofLp 0 - 1 / 2) := by ring
    have h2 : 4 * x.ofLp 0 + -3 = 4 * (x.ofLp 0 - 1 / 2) - 1 := by ring
    rw [h0, h1, h2]
    ring
  have hz_nodes : ∀ i : Fin 2, z (nodes i) = 0 := by
    intro i
    fin_cases i
    · change reluHat1D (4 * (x₀.ofLp 0 - 1 / 2)) = 0
      have hx0 : x₀.ofLp 0 = 0 := rfl
      rw [hx0, reluHat1D_eq_max]
      norm_num
    · change reluHat1D (4 * (x₁.ofLp 0 - 1 / 2)) = 0
      have hx1 : x₁.ofLp 0 = 1 := by simp [x₁]
      rw [hx1, reluHat1D_eq_max]
      norm_num
  have hπ_z : π_h z = 0 := by
    change z (nodes 0) • φ₀ + z (nodes 1) • φ₁ = 0
    rw [hz_nodes 0, hz_nodes 1, zero_smul, zero_smul, add_zero]
  have hembed_z : embed z ≠ 0 := by
    intro h0
    have hmid : z x_mid = 1 := by
      change reluHat1D (4 * (x_mid.ofLp 0 - 1 / 2)) = 1
      have hxm : x_mid.ofLp 0 = 1 / 2 := by simp [x_mid]
      rw [hxm, sub_self, mul_zero, reluHat1D_zero]
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 1) h0
    change (z x₀ • e₀ + z x_mid • e₁ + z x₁ • e₂).ofLp 1 = 0 at hcoord
    have hz0 : z x₀ = 0 := hz_nodes 0
    have hz1 : z x₁ = 0 := hz_nodes 1
    rw [hz0, hmid, hz1] at hcoord
    simp [e₀, e₁, e₂] at hcoord
  exact ⟨nodes, U_h, embed, π_h, z, hnodes, hπ, hz_mem, hz_nodes, hπ_z, hembed_z,
    not_bddAbove_interpComplement_of_kernel_ray ⟨z, hz_mem, hπ_z, hembed_z⟩⟩

end KernelRayNormed

/-! ### 4. Source-Errata Counterexamples & Joint Indefinite-System Witness -/

section CounterexamplesAndWitness

private abbrev Euclid1D := EuclideanSpace ℝ (Fin 1)

private def halfInner1D : Euclid1D →L[ℝ] Euclid1D →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • ContinuousLinearMap.realInnerForm Euclid1D

private lemma norm_single_zero_1D : ‖(EuclideanSpace.single 0 (1 : ℝ) : Euclid1D)‖ = 1 := by
  let e₀ : Euclid1D := EuclideanSpace.single 0 1
  have hsq : ‖e₀‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [e₀]
  nlinarith [norm_nonneg e₀, sq_nonneg (‖e₀‖ - 1)]

private lemma halfInner1D_continuousInfSup :
    halfInner1D.SatisfiesInfSupWith (1 / 2) := by
  rw [ContinuousLinearMap.satisfiesInfSupWith_iff]
  refine ⟨by norm_num, fun u ↦ ?_⟩
  by_cases hu : u = 0
  · simp [hu]
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hself : (1 / 2 : ℝ) * ‖u‖ ^ 2 ≤ ‖halfInner1D u‖ * ‖u‖ := by
      have happ : halfInner1D u u = (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
        simp [halfInner1D]
      calc (1 / 2 : ℝ) * ‖u‖ ^ 2 = |halfInner1D u u| := by rw [happ, abs_of_nonneg (by positivity)]
        _ = ‖halfInner1D u u‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖halfInner1D u‖ * ‖u‖ := (halfInner1D u).le_opNorm u
    nlinarith

private lemma halfInner1D_isAdjointNondegenerate :
    halfInner1D.IsAdjointNondegenerate :=
  halfInner1D.isAdjointNondegenerate_of_finrank_eq halfInner1D_continuousInfSup rfl

private lemma halfInner1D_infSup :
    (halfInner1D.bilinearComp (⊤ : Submodule ℝ Euclid1D).subtypeL
      (⊤ : Submodule ℝ Euclid1D).subtypeL).SatisfiesInfSupWith (1 / 2) := by
  rw [ContinuousLinearMap.satisfiesInfSupWith_iff]
  refine ⟨by norm_num, fun u ↦ ?_⟩
  by_cases hu : u = 0
  · simp [hu]
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    let B_top := halfInner1D.bilinearComp (⊤ : Submodule ℝ Euclid1D).subtypeL
      (⊤ : Submodule ℝ Euclid1D).subtypeL
    have hself : (1 / 2 : ℝ) * ‖u‖ ^ 2 ≤ ‖B_top u‖ * ‖u‖ := by
      have happ : B_top u u = (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
        simp only [B_top, halfInner1D, ContinuousLinearMap.bilinearComp_apply,
          FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.realInnerForm_apply,
          smul_eq_mul, real_inner_self_eq_norm_sq, Submodule.coe_subtypeL, Submodule.coe_subtype,
          Submodule.norm_coe]
      calc (1 / 2 : ℝ) * ‖u‖ ^ 2 = |B_top u u| := by rw [happ, abs_of_nonneg (by positivity)]
        _ = ‖B_top u u‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖B_top u‖ * ‖u‖ := (B_top u).le_opNorm u
    nlinarith

private lemma halfInner1D_bound (x y : Euclid1D) :
    halfInner1D x y ≤ (1 / 2 : ℝ) * ‖x‖ * ‖y‖ := by
  simp only [halfInner1D, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.realInnerForm_apply, smul_eq_mul]
  linarith [real_inner_le_norm x y]

private def interpOrigin1D : (Euclid1D → ℝ) →ₗ[ℝ] Euclid1D where
  toFun f := f 0 • EuclideanSpace.single 0 (1 : ℝ)
  map_add' _ _ := by simp [add_smul]
  map_smul' _ _ := by simp [mul_smul]

private lemma isAdaptiveNodalInterpolant_origin1D :
    IsAdaptiveNodalInterpolant (fun _ : Fin 1 ↦ (0 : Euclid1D)) interpOrigin1D ⊤ := by
  rw [isAdaptiveNodalInterpolant_iff]
  refine ⟨fun _ ↦ trivial, fun f g hfg ↦ ?_, fun u_h _ ↦ ?_⟩
  · change f 0 • EuclideanSpace.single 0 (1 : ℝ) = g 0 • EuclideanSpace.single 0 (1 : ℝ)
    rw [hfg 0]
  · refine ⟨fun _ ↦ u_h.ofLp 0, fun f hf ↦ ?_⟩
    change f 0 • EuclideanSpace.single 0 (1 : ℝ) = u_h
    rw [hf 0]
    apply (WithLp.ofLp_injective 2)
    ext k
    fin_cases k
    simp

private lemma sInf_dist_top_eq_zero {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E] (u : E) :
    sInf ((fun w_h : E ↦ ‖u - w_h‖) '' ((⊤ : Submodule ℝ E) : Set E)) = 0 := by
  apply le_antisymm
  · exact csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩ ⟨u, trivial, by simp⟩
  · apply Real.sInf_nonneg
    rintro _ ⟨_, _, rfl⟩
    exact norm_nonneg _

private lemma exists_origin1D_relu_quasiminimiser :
    ∃ u_N : Euclid1D → ℝ,
      u_N ∈ nnManifold 1 [3, 1, 1] NeuralNetwork.relu ∧
      interpOrigin1D u_N = (2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) ∧
      IsFEINNQuasiminimiser halfInner1D 0 ⊤ 1 [3, 1, 1] NeuralNetwork.relu
        interpOrigin1D 1 u_N := by
  let e₀ : Euclid1D := EuclideanSpace.single 0 1
  let θ_hl : HiddenParams 1 [3, 1, 1] := default
  let L : NeuralNetwork.AffineLayer θ_hl.lastDim 1 := ⟨0, fun _ ↦ 2⟩
  let u_N : Euclid1D → ℝ := evalHiddenLast NeuralNetwork.relu θ_hl L
  have hu_N_mem : u_N ∈ nnManifold 1 [3, 1, 1] NeuralNetwork.relu :=
    mem_nnManifold_iff.mpr ⟨θ_hl, L, rfl⟩
  have hπ_uN : interpOrigin1D u_N = (2 : ℝ) • e₀ := by
    change evalHiddenLast NeuralNetwork.relu θ_hl L 0 • e₀ = (2 : ℝ) • e₀
    simp [evalHiddenLast_def, L, NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec]
  have hres_zero : rieszResidual halfInner1D 0 ⊤ (0 : Euclid1D) = 0 :=
    (rieszResidual_eq_zero_iff (U_h := (⊤ : Submodule ℝ Euclid1D)) trivial).mpr
      (isPetrovGalerkinSol_iff.mpr ⟨trivial, by simp⟩)
  have hloss_le : feinnLoss halfInner1D 0 ⊤ interpOrigin1D u_N ≤ 1 := by
    rw [feinnLoss_def, hπ_uN]
    have hupp := (rieszResidual_sub_bounds 0 halfInner1D_infSup (by norm_num) halfInner1D_bound
      (show (2 : ℝ) • e₀ ∈ (⊤ : Submodule ℝ Euclid1D) from trivial)
      (show (0 : Euclid1D) ∈ (⊤ : Submodule ℝ Euclid1D) from trivial)).2
    rw [hres_zero, sub_zero, sub_zero, norm_smul, Real.norm_of_nonneg (by norm_num),
      norm_single_zero_1D] at hupp
    linarith
  have hinf_nn :
      0 ≤ feinnInfLoss halfInner1D 0 ⊤ 1 [3, 1, 1] NeuralNetwork.relu interpOrigin1D := by
    rw [feinnInfLoss_def]
    apply Real.sInf_nonneg
    rintro _ ⟨_, _, rfl⟩
    exact norm_nonneg _
  exact ⟨u_N, hu_N_mem, hπ_uN, isFEINNQuasiminimiser_iff.mpr ⟨hu_N_mem, by linarith⟩⟩

/-- Counterexample to the additive `+ β * ε` tolerance term for FEINN quasiminimisers: on
`EuclideanSpace ℝ (Fin 1)` with `B = (1 / 2) • inner`, `β₀ = β = γ = 1 / 2`, `u = 0`, `ε = 1`, and
a `[3, 1, 1]` ReLU architecture with adaptive nodal interpolation, there exists an
`ε`-quasiminimiser `u_N` violating
`‖u - π_h u_N‖ ≤ feinnRho γ β * inf_{w_h ∈ N_h} ‖u - w_h‖ + β * ε`. -/
theorem not_forall_feinn_quasiminimiser_error_mul_beta :
    ¬ (∀ (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
        (B : U →L[ℝ] U →L[ℝ] ℝ) (ℓbar : StrongDual ℝ U) (U_h V_h : Submodule ℝ U)
        [FiniteDimensional ℝ U_h] [FiniteDimensional ℝ V_h] (β₀ β γ ε : ℝ)
        (d N : ℕ) (ws : List ℕ) (ρ : ℝ → ℝ)
        (nodes : Fin N → EuclideanSpace ℝ (Fin d))
        (π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U) (u : U)
        (u_N : EuclideanSpace ℝ (Fin d) → ℝ),
        B.SatisfiesInfSupWith β₀ →
        B.IsAdjointNondegenerate →
        (B.bilinearComp U_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith β →
        Module.finrank ℝ U_h = Module.finrank ℝ V_h →
        1 ≤ d → 1 ≤ N → 1 ≤ ws.length →
        Function.Injective nodes →
        IsAdaptiveNodalInterpolant nodes π_h U_h →
        (∀ f, π_h f ∈ U_h) →
        0 < γ → (∀ x y : U, B x y ≤ γ * ‖x‖ * ‖y‖) →
        (∀ v_h ∈ V_h, ℓbar v_h = B u v_h) → 0 < ε →
        IsFEINNQuasiminimiser B ℓbar V_h d ws ρ π_h ε u_N →
          ‖u - π_h u_N‖ ≤
            feinnRho γ β * sInf ((fun w_h : U ↦ ‖u - w_h‖) '' interpManifold d ws ρ π_h) +
              β * ε) := by
  intro hall
  have hnodes : Function.Injective (fun _ : Fin 1 ↦ (0 : Euclid1D)) :=
    Function.injective_of_subsingleton _
  have hemul : interpManifold 1 [3, 1, 1] NeuralNetwork.relu interpOrigin1D =
      ((⊤ : Submodule ℝ Euclid1D) : Set Euclid1D) :=
    interpManifold_relu_eq_of_isAdaptiveNodalInterpolant (le_refl 1) hnodes
      isAdaptiveNodalInterpolant_origin1D
  obtain ⟨u_N, -, hπ_uN, hq⟩ := exists_origin1D_relu_quasiminimiser
  have hbad := hall Euclid1D halfInner1D 0 ⊤ ⊤ (1 / 2) (1 / 2) (1 / 2) 1 1 1 [3, 1, 1]
    NeuralNetwork.relu (fun _ : Fin 1 ↦ (0 : Euclid1D)) interpOrigin1D 0 u_N
    halfInner1D_continuousInfSup halfInner1D_isAdjointNondegenerate halfInner1D_infSup rfl
    (le_refl 1) (le_refl 1) (by decide) hnodes isAdaptiveNodalInterpolant_origin1D
    (fun _ ↦ trivial) (by norm_num) halfInner1D_bound (by simp) zero_lt_one hq
  rw [hemul, sInf_dist_top_eq_zero, mul_zero, zero_add, zero_sub, norm_neg, hπ_uN, norm_smul,
    Real.norm_of_nonneg (by norm_num), norm_single_zero_1D] at hbad
  linarith

/-- Counterexample to the additive `+ β * ε` tolerance term for `δ`-emulators: on
`EuclideanSpace ℝ (Fin 1)` with `B = (1 / 2) • inner`, `β₀ = β = γ = 1 / 2`, `u = 0`, `ε = 1`, and
a `δ`-emulating `[3, 1, 1]` ReLU architecture, there exists an `ε`-quasiminimiser `u_N` violating
`‖u - π_h u_N‖ ≤ feinnRho γ β * inf_{w_h ∈ U_h} ‖u - w_h‖ + β * ε`. -/
theorem not_forall_deltaEmulator_quasiminimiser_error_mul_beta :
    ¬ (∀ (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
        (B : U →L[ℝ] U →L[ℝ] ℝ) (ℓbar : StrongDual ℝ U) (U_h V_h : Submodule ℝ U)
        [FiniteDimensional ℝ U_h] [FiniteDimensional ℝ V_h] (β₀ β γ δ ε : ℝ)
        (d N : ℕ) (ws : List ℕ) (ρ : ℝ → ℝ)
        (nodes : Fin N → EuclideanSpace ℝ (Fin d))
        (π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U) (u : U)
        (u_N : EuclideanSpace ℝ (Fin d) → ℝ),
        B.SatisfiesInfSupWith β₀ →
        B.IsAdjointNondegenerate →
        (B.bilinearComp U_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith β →
        Module.finrank ℝ U_h = Module.finrank ℝ V_h →
        1 ≤ d → 1 ≤ N → 1 ≤ ws.length →
        Function.Injective nodes →
        IsAdaptiveNodalInterpolant nodes π_h U_h →
        (∀ f, π_h f ∈ U_h) → 0 < δ → IsDeltaEmulator d ws ρ π_h U_h δ →
        0 < γ → (∀ x y : U, B x y ≤ γ * ‖x‖ * ‖y‖) →
        (∀ v_h ∈ V_h, ℓbar v_h = B u v_h) → 0 < ε →
        IsFEINNQuasiminimiser B ℓbar V_h d ws ρ π_h ε u_N →
          ‖u - π_h u_N‖ ≤
            feinnRho γ β * sInf ((fun w_h : U ↦ ‖u - w_h‖) '' (U_h : Set U)) + β * ε) := by
  intro hall
  have hnodes : Function.Injective (fun _ : Fin 1 ↦ (0 : Euclid1D)) :=
    Function.injective_of_subsingleton _
  have hδ : IsDeltaEmulator 1 [3, 1, 1] NeuralNetwork.relu interpOrigin1D ⊤ (1 / 10) :=
    (isDeltaEmulator_zero_relu (le_refl 1) hnodes isAdaptiveNodalInterpolant_origin1D).mono
      (by norm_num)
  obtain ⟨u_N, -, hπ_uN, hq⟩ := exists_origin1D_relu_quasiminimiser
  have hbad := hall Euclid1D halfInner1D 0 ⊤ ⊤ (1 / 2) (1 / 2) (1 / 2) (1 / 10) 1 1 1 [3, 1, 1]
    NeuralNetwork.relu (fun _ : Fin 1 ↦ (0 : Euclid1D)) interpOrigin1D 0 u_N
    halfInner1D_continuousInfSup halfInner1D_isAdjointNondegenerate halfInner1D_infSup rfl
    (le_refl 1) (le_refl 1) (by decide) hnodes isAdaptiveNodalInterpolant_origin1D
    (fun _ ↦ trivial) (by norm_num) hδ (by norm_num) halfInner1D_bound (by simp) zero_lt_one hq
  rw [sInf_dist_top_eq_zero, mul_zero, zero_add, zero_sub, norm_neg, hπ_uN, norm_smul,
    Real.norm_of_nonneg (by norm_num), norm_single_zero_1D] at hbad
  linarith

/-- Pointwise limit discrepancy at `x = 1 / 2` over natural numbers `m : ℕ`: `tanhBump m (1 / 2)`
converges to `0` as `m → ∞` in `ℕ` rather than to the unit-support hat value
`reluHat1D (1 / 2) = 1 / 2`. -/
theorem not_tendsto_tanhBump_nat_half_hat :
    ¬ Filter.Tendsto (fun m : ℕ ↦ tanhBump (m : ℝ) (1 / 2)) Filter.atTop
        (nhds (reluHat1D (1 / 2))) := by
  intro h
  have hlim0 : Filter.Tendsto (fun m : ℕ ↦ tanhBump (m : ℝ) (1 / 2)) Filter.atTop (nhds 0) :=
    (tendsto_tanhBump_of_quarter_lt_abs (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hhat : reluHat1D (1 / 2) = 1 / 2 := by
    rw [reluHat1D_eq_max]
    norm_num
  rw [hhat] at h
  have heq : (0 : ℝ) = 1 / 2 := tendsto_nhds_unique hlim0 h
  norm_num at heq

/-- Pointwise limit discrepancy at `x = 1 / 2` over real parameters `m : ℝ`: `tanhBump m (1 / 2)`
converges to `0` as `m → ∞` in `ℝ` rather than to the unit-support hat value
`reluHat1D (1 / 2) = 1 / 2`. -/
theorem not_tendsto_tanhBump_half_hat :
    ¬ Filter.Tendsto (fun m : ℝ ↦ tanhBump m (1 / 2)) Filter.atTop
        (nhds (reluHat1D (1 / 2))) := by
  intro h
  have hlim0 : Filter.Tendsto (fun m : ℝ ↦ tanhBump m (1 / 2)) Filter.atTop (nhds 0) :=
    tendsto_tanhBump_of_quarter_lt_abs (by norm_num)
  have hhat : reluHat1D (1 / 2) = 1 / 2 := by
    rw [reluHat1D_eq_max]
    norm_num
  rw [hhat] at h
  have heq : (0 : ℝ) = 1 / 2 := tendsto_nhds_unique hlim0 h
  norm_num at heq

/-- Counterexample to the unscaled `+ ε` training error term in the generalisation error bound: on
`EuclideanSpace ℝ (Fin 1)` with `B = (1 / 2) • inner`, `β₀ = β = γ = 1 / 2`, `embed = π_h`,
`u = u_h = 0`, and `ε = 1`, `‖π_h^⊥(·)‖` vanishes identically (`sSup = 0`) while an
`ε`-quasiminimiser `u_N` of a `[3, 1, 1]` ReLU architecture with `π_h u_N = 2 • e₀` satisfies
`‖u - embed u_N‖ = 2 > 0 + 0 + 1`. -/
theorem not_forall_generalisation_error_add_eps :
    ¬ (∀ (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
        (B : U →L[ℝ] U →L[ℝ] ℝ) (ℓbar : StrongDual ℝ U) (U_h V_h : Submodule ℝ U)
        [FiniteDimensional ℝ U_h] [FiniteDimensional ℝ V_h] (β₀ β γ ε : ℝ)
        (d N : ℕ) (ws : List ℕ) (ρ : ℝ → ℝ)
        (nodes : Fin N → EuclideanSpace ℝ (Fin d))
        (embed π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U) (u u_h : U)
        (u_N v : EuclideanSpace ℝ (Fin d) → ℝ),
        B.SatisfiesInfSupWith β₀ →
        B.IsAdjointNondegenerate →
        (B.bilinearComp U_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith β →
        Module.finrank ℝ U_h = Module.finrank ℝ V_h →
        1 ≤ d → 1 ≤ N → 1 ≤ ws.length →
        Function.Injective nodes →
        IsAdaptiveNodalInterpolant nodes π_h U_h →
        0 < γ → (∀ x y : U, B x y ≤ γ * ‖x‖ * ‖y‖) →
        (∀ v_h ∈ V_h, ℓbar v_h = B u v_h) → (∀ f, π_h f ∈ U_h) →
        interpManifold d ws ρ π_h = (U_h : Set U) →
        IsPetrovGalerkinSol B ℓbar U_h V_h u_h → 0 < ε →
        IsFEINNQuasiminimiser B ℓbar V_h d ws ρ π_h ε u_N →
        v ∈ interpEquivClass d ws ρ π_h (π_h u_N) →
        BddAbove ((fun w ↦ ‖interpComplement embed π_h w‖) ''
          interpEquivClass d ws ρ π_h (π_h u_N)) →
          ‖u - embed v‖ ≤
            ‖u - u_h‖ +
              sSup ((fun w ↦ ‖interpComplement embed π_h w‖) ''
                interpEquivClass d ws ρ π_h (π_h u_N)) +
              ε) := by
  intro hall
  have hnodes : Function.Injective (fun _ : Fin 1 ↦ (0 : Euclid1D)) :=
    Function.injective_of_subsingleton _
  have hemul : interpManifold 1 [3, 1, 1] NeuralNetwork.relu interpOrigin1D =
      ((⊤ : Submodule ℝ Euclid1D) : Set Euclid1D) :=
    interpManifold_relu_eq_of_isAdaptiveNodalInterpolant (le_refl 1) hnodes
      isAdaptiveNodalInterpolant_origin1D
  obtain ⟨u_N, hu_N_mem, hπ_uN, hq⟩ := exists_origin1D_relu_quasiminimiser
  have hpg : IsPetrovGalerkinSol halfInner1D 0 ⊤ ⊤ (0 : Euclid1D) :=
    isPetrovGalerkinSol_iff.mpr ⟨trivial, by simp⟩
  have hv_mem : u_N ∈ interpEquivClass 1 [3, 1, 1] NeuralNetwork.relu interpOrigin1D
      (interpOrigin1D u_N) :=
    mem_interpEquivClass_iff.mpr ⟨hu_N_mem, rfl⟩
  have hbdd : BddAbove ((fun w ↦ ‖interpComplement interpOrigin1D interpOrigin1D w‖) ''
      interpEquivClass 1 [3, 1, 1] NeuralNetwork.relu interpOrigin1D (interpOrigin1D u_N)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨_, -, rfl⟩
    simp
  have hsup0 :
      sSup ((fun w ↦ ‖interpComplement interpOrigin1D interpOrigin1D w‖) ''
        interpEquivClass 1 [3, 1, 1] NeuralNetwork.relu interpOrigin1D (interpOrigin1D u_N)) =
        0 := by
    apply le_antisymm
    · refine csSup_le ⟨_, ⟨u_N, hv_mem, rfl⟩⟩ ?_
      rintro _ ⟨_, -, rfl⟩
      simp
    · exact le_csSup hbdd ⟨u_N, hv_mem, by simp⟩
  have hbad := hall Euclid1D halfInner1D 0 ⊤ ⊤ (1 / 2) (1 / 2) (1 / 2) 1 1 1 [3, 1, 1]
    NeuralNetwork.relu (fun _ : Fin 1 ↦ (0 : Euclid1D)) interpOrigin1D interpOrigin1D 0 0 u_N u_N
    halfInner1D_continuousInfSup halfInner1D_isAdjointNondegenerate halfInner1D_infSup rfl
    (le_refl 1) (le_refl 1) (by decide) hnodes isAdaptiveNodalInterpolant_origin1D
    (by norm_num) halfInner1D_bound (by simp) (fun _ ↦ trivial) hemul hpg zero_lt_one hq hv_mem
    hbdd
  rw [sub_self, norm_zero, hsup0, zero_sub, norm_neg, hπ_uN, norm_smul,
    Real.norm_of_nonneg (by norm_num), norm_single_zero_1D] at hbad
  linarith

/-- Necessity of exact discrete Dirichlet lifting for the unshifted finite element a priori bound:
when the discrete Dirichlet lifting `ubar_h` differs from `ubar` (`ubar - ubar_h ≠ 0`), the
unshifted bound `‖u - feMinSol‖ ≤ (1 + 4 * γ / β) * inf_{w_h ∈ U_h} ‖u - w_h‖` fails without the
Strang lifting error term `+ (4 * γ / β) * ‖ubar - ubar_h‖` of `norm_sub_feMinSol_le_sInf_lifted`.
-/
theorem not_forall_apriori_without_exact_lifting :
    ¬ (∀ (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
        (B : U →L[ℝ] U →L[ℝ] ℝ) (ℓbar : StrongDual ℝ U) (U_h V_h : Submodule ℝ U)
        [FiniteDimensional ℝ U_h] [FiniteDimensional ℝ V_h] (β₀ β γ : ℝ)
        (hβ : (B.bilinearComp U_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith β)
        (u ubar ubar_h : U),
        B.SatisfiesInfSupWith β₀ →
        B.IsAdjointNondegenerate →
        Module.finrank ℝ U_h = Module.finrank ℝ V_h →
        0 < γ → (∀ x y : U, B x y ≤ γ * ‖x‖ * ‖y‖) →
        (∀ v_h ∈ V_h, ℓbar v_h = B u v_h + B (ubar - ubar_h) v_h) →
          ‖u - feMinSol B ℓbar U_h V_h hβ‖ ≤
            (1 + 4 * γ / β) * sInf ((fun w_h : U ↦ ‖u - w_h‖) '' (U_h : Set U))) := by
  intro hall
  let e₀ : Euclid1D := EuclideanSpace.single 0 1
  have hsol : IsFEMinVariationalSol halfInner1D (halfInner1D e₀) ⊤ ⊤ e₀ 0 :=
    isFEMinVariationalSol_iff.mpr ⟨trivial, trivial, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
  have hfe : feMinSol halfInner1D (halfInner1D e₀) ⊤ ⊤ halfInner1D_infSup = e₀ :=
    ((eq_feMinSol_of_isFEMinVariationalSol halfInner1D_infSup hsol).1).symm
  have hbad := hall Euclid1D halfInner1D (halfInner1D e₀) ⊤ ⊤ (1 / 2) (1 / 2) (1 / 2)
    halfInner1D_infSup 0 e₀ 0 halfInner1D_continuousInfSup halfInner1D_isAdjointNondegenerate rfl
    (by norm_num) halfInner1D_bound (by simp)
  rw [hfe, sInf_dist_top_eq_zero, mul_zero, zero_sub, norm_neg, norm_single_zero_1D] at hbad
  linarith

/-- Joint intended-domain non-vacuity witness: on `EuclideanSpace ℝ (Fin 2)` equipped with the
genuinely indefinite, non-coercive Lorentzian bilinear form `B x y = x 0 * y 0 - x 1 * y 1`
(`ContinuousLinearMap.indefiniteInfSupWitness`), distinct 2D nodes `![0, 0]` and `![1, 0]`, full
discrete spaces `U_h = V_h = ⊤`, nodal interpolant `π_h`, nonzero target `u = (3, -2)`, and
`[12, 4, 2]` ReLU architecture, all discrete inf–sup, adaptive nodal interpolation, exact ReLU
emulation, `0`-emulation, and FEINN quasiminimiser error hypotheses hold simultaneously. -/
theorem exists_joint_indefinite_feinn_witness :
    ∃ (B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (U_h V_h : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
      (nodes : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (π_h : (EuclideanSpace ℝ (Fin 2) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (u : EuclideanSpace ℝ (Fin 2)),
      u ≠ 0 ∧
      Function.Injective nodes ∧
      ¬ IsCoercive B ∧
      (B.bilinearComp U_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith 1 ∧
      IsAdaptiveNodalInterpolant nodes π_h U_h ∧
      interpManifold 2 [12, 4, 2] NeuralNetwork.relu π_h = (U_h : Set _) ∧
      IsDeltaEmulator 2 [12, 4, 2] NeuralNetwork.relu π_h U_h 0 ∧
      ∃ u_N,
        IsFEINNQuasiminimiser B (B u) V_h 2 [12, 4, 2] NeuralNetwork.relu π_h (1 / 4) u_N ∧
        ‖u - π_h u_N‖ ≤ 1 / 4 := by
  let B := ContinuousLinearMap.indefiniteInfSupWitness
  let U_h : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ⊤
  let V_h : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ⊤
  let nodes : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![0, EuclideanSpace.single 0 1]
  have hnodes : Function.Injective nodes := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hij
      simp [nodes] at h
    · have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hij
      simp [nodes] at h
    · rfl
  let π_h : (EuclideanSpace ℝ (Fin 2) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun f ↦ ∑ i : Fin 2, f (nodes i) • EuclideanSpace.single i (1 : ℝ)
      map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [mul_smul] }
  let u : EuclideanSpace ℝ (Fin 2) :=
    EuclideanSpace.single 0 (3 : ℝ) - EuclideanSpace.single 1 (2 : ℝ)
  have hu_ne : u ≠ 0 := by
    intro h0
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h0
    simp [u] at h
  have hβ : (B.bilinearComp U_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith 1 := by
    rw [ContinuousLinearMap.satisfiesInfSupWith_iff]
    refine ⟨zero_lt_one, fun w ↦ ?_⟩
    have h1 : 1 * ‖w.1‖ ≤ ‖B w.1‖ :=
      ContinuousLinearMap.indefiniteInfSupWitness_satisfiesInfSupWith.mul_norm_le w.1
    have h2 : ‖B w.1‖ ≤ ‖(B.bilinearComp U_h.subtypeL V_h.subtypeL) w‖ :=
      (B w.1).opNorm_le_bound
        (norm_nonneg ((B.bilinearComp U_h.subtypeL V_h.subtypeL) w))
        fun v ↦ ((B.bilinearComp U_h.subtypeL V_h.subtypeL) w).le_opNorm ⟨v, trivial⟩
    exact h1.trans h2
  have hπ : IsAdaptiveNodalInterpolant nodes π_h U_h := by
    rw [isAdaptiveNodalInterpolant_iff]
    refine ⟨fun _ ↦ trivial, fun f g hfg ↦ ?_, fun u_h _ ↦ ?_⟩
    · change (∑ i : Fin 2, f (nodes i) • EuclideanSpace.single i (1 : ℝ)) =
        ∑ i : Fin 2, g (nodes i) • EuclideanSpace.single i (1 : ℝ)
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hfg i]
    · refine ⟨fun i ↦ u_h.ofLp i, fun f hf ↦ ?_⟩
      change (∑ i : Fin 2, f (nodes i) • EuclideanSpace.single i (1 : ℝ)) = u_h
      apply (WithLp.ofLp_injective 2)
      ext k
      have hf0 := hf 0
      have hf1 := hf 1
      fin_cases k <;> simp [Fin.sum_univ_two, hf0, hf1]
  have hemul : interpManifold 2 [12, 4, 2] NeuralNetwork.relu π_h = (U_h : Set _) :=
    interpManifold_relu_eq_of_isAdaptiveNodalInterpolant (by decide) hnodes hπ
  have hδ : IsDeltaEmulator 2 [12, 4, 2] NeuralNetwork.relu π_h U_h 0 :=
    isDeltaEmulator_zero_relu (by decide) hnodes hπ
  obtain ⟨u_N, hq⟩ := exists_feinnQuasiminimiser B (B u) V_h 2 [12, 4, 2] NeuralNetwork.relu π_h
    (by norm_num : (0 : ℝ) < 1 / 4)
  have herr : ‖u - π_h u_N‖ ≤ 1 / 4 := by
    have hbound := deltaEmulator_quasiminimiser_error_sharp hβ (fun _ ↦ trivial) hδ
      (norm_nonneg B) (opNorm_bound_bilinear B) (fun _ _ ↦ rfl) hq
    rw [sInf_dist_top_eq_zero, mul_zero, zero_add, div_one] at hbound
    exact hbound
  exact ⟨B, U_h, V_h, nodes, π_h, u, hu_ne, hnodes,
    ContinuousLinearMap.not_isCoercive_indefiniteInfSupWitness, hβ, hπ, hemul, hδ,
    ⟨u_N, hq, herr⟩⟩

end CounterexamplesAndWitness

end Papers.arxiv_2403_14054
