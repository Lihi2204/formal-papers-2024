module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gui-Qiang G. Chen, Christopher Irving,
   Monica Torres, "Extended Divergence-Measure Fields, \\ the Gauss-Green Formula\\ and Cauchy
   Fluxes", arXiv:2410.09214, https://arxiv.org/abs/2410.09214. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09214.BalanceLaws
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Entropy Solutions of Hyperbolic Conservation Laws, Cauchy Entropy Fluxes, and Shock Jumps

This module formalizes Section 12.3 (`\label{sec:entropy_sols}`, Equations 12.13–12.16,
Definitions 12.2–12.3, and Theorems 12.4–12.5, `main.tex` lines 5033–5175) of Gui-Qiang G. Chen,
Christopher Irving, and Monica Torres, *Extended Divergence-Measure Fields, the Gauss-Green Formula
and Cauchy Fluxes* (`arXiv:2410.09214v1`), under standard Lean axioms.

## Main declarations & source correspondence

- **Entropy pairs and linear coordinate entropy pairs (`main.tex` lines 5047–5058 and 5079,
  Eq. 12.13 `\label{12E-1}`)**:
  `IsEntropyPair`, `IsConvexEntropyPair`, `IsStrictlyConvexEntropyPair`,
  `isConvexEntropyPair_coord_pos`, `isConvexEntropyPair_coord_neg`.
- **Definition 12.2: Lax entropy solutions and weak-solution implication (`main.tex` lines
  5067–5080, Eq. 12.14 `\label{12E-2}`)**:
  `IsNonpositiveDivDist`, `entropySpaceTimeField`, `IsEntropySolution`,
  `IsEntropySolution.isWeakSolutionConservationLaw`.
- **Laurent Schwartz entropy dissipation theorem (`main.tex` lines 5087–5103, Eq. 12.15
  `\label{12E-3}`)**:
  `existsUnique_entropyDissipationMeasure_on_compactlyContained`,
  `entropyDissipation_nonneg_of_isExtendedDivMeasure`.
- **Definition 12.3 & Theorem 12.4: Cauchy entropy fluxes, local
  $\mathcal{DM}^{\mathrm{ext}}_{\mathrm{loc}}$ compatibility, and entropy balance laws (`main.tex`
  lines 5105–5132, Eq. 12.16 `\label{12E-4}`, `\label{def:12-2}`, `\label{def:12-3}`)**:
  `cauchyEntropyFlux`, `cauchyEntropyFluxLiteral`, `isCauchyFlux_cauchyEntropyFlux`,
  `exists_intermediate_isCompactlyContained`, `hasNormalTraceMeasure_restrict_open_iff`,
  `normalTraceCauchyFlux_restrict_open_eq`, `cauchyEntropyFlux_restrict_open_eq`,
  `cauchyFluxMeasure_cauchyEntropyFlux_restrict_open_eq`,
  `isCauchyFlux_cauchyEntropyFlux_on_compactlyContained`,
  `cauchyEntropyFlux_restrict_eq_of_isNonpositiveDivDist`,
  `cauchyFluxMeasure_cauchyEntropyFlux_restrict_eq_of_isNonpositiveDivDist`,
  `entropyDissipation_restrict_eq_of_isNonpositiveDivDist`,
  `entropy_balance_law_of_isExtendedDivMeasure`,
  `entropy_balance_law_of_isNonpositiveDivDist`, `entropy_balance_law`
  (with the 2D Burgers shock sharpness witness in `Papers.«arxiv-2410.09214».EntropyShockExample`).
- **Theorem 12.5: Normal-trace continuity for $(\mathbf{u}, \mathbf{f}(\mathbf{u}))$ and entropy
  normal-trace jump across shock waves (`main.tex` lines 5135–5167)**:
  `entropy_normalTrace_jump_eq_neg_dissipation`,
  `complementCauchyFluxMeasure_cauchyEntropyFlux_restrict_open_eq`,
  `entropySolution_normalTrace_continuity_and_shock_jump`.

## Formalization notes

- **Definition 12.3, Equation (12.16), and Theorem 12.4 (`main.tex` lines 5106–5132,
  `\label{12E-4}`, `\label{def:12-2}`, `\label{def:12-3}`)**:
  1. Equation (12.16) writes $\mathcal{F}_U^\eta(S) := -((\eta(\mathbf{u}), \mathbf{q}(\mathbf{u}))
     \cdot \nu)_{\partial U}(S)$ with an extra minus sign, even though Definition 2.4's normal trace
     already uses the interior unit normal $\nu_U$ and balances $-\mathrm{div}(G_\eta) =
     +\sigma_\eta
     \ge 0$ (`normalTraceCauchyFlux_frontier`); hence literal Eq. (12.16) gives
     $\mathcal{F}_{\mathrm{lit}, U}^\eta(\partial U) = -\sigma_\eta(U) < 0$ whenever $\sigma_\eta(U)
     > 0$, whereas dropping the extra minus sign (`cauchyEntropyFlux`) satisfies Theorem 12.4
     (`entropy_balance_law`) on every intermediate open $W$ with $U \Subset W \Subset \Omega$.
  2. Line 5124's pointwise Borel-subset sign claim ($\mathcal{F}_U^\eta(S) \ge 0$ for every Borel
     $S \subseteq \partial U$) fails on space-time cylinders even for stationary Lax shocks: on
     $\Omega = (-2, 2)^2 \subset \mathbb{R}^2$ ($n = 2 \ge 2$) for inviscid Burgers $u_t + (u^2/2)_x
     = 0$ with $u(t, x) = 1$ ($x < 0$), $-1$ ($x \ge 0$) and convex entropy pair $(\eta, q) =
     (u^2/2, u^3/3)$, the initial-time and final-time faces of $U = (-1, 1)^2 \Subset \Omega$ have
     opposite nonzero entropy fluxes $\pm 1$, refuting pointwise subset nonnegativity under both
     sign conventions (`exists_burgers_stationary_shock_sign_and_subset_counterexample_dim_two`).
-/

public section

namespace Papers.arxiv_2410_09214

open ContinuousLinearMap Filter Function MeasureTheory MeasureTheory.Measure Metric Set
  TopologicalSpace
open scoped ContDiff Distributions ENNReal MeasureTheory NNReal RealInnerProductSpace Topology
  Papers.arxiv_2410_09214

local notation "Euc" => EuclideanSpace ℝ
local notation "VecM" n => VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
local notation "SignM" n => SignedMeasure (EuclideanSpace ℝ (Fin n))
local notation "mulRR" => ContinuousLinearMap.mul ℝ ℝ

section EntropySolutions

variable {m N : ℕ}

/-- **Entropy pair** $(\eta, \mathbf{q})$ for the hyperbolic system $\partial_t \mathbf{u} +
\mathrm{div}_x\,\mathbf{f}(\mathbf{u}) = 0$ (`main.tex` lines 5047–5055, Eq. 12.13
`\label{12E-1}`): $\nabla q_j(\mathbf{u}) = \nabla\eta(\mathbf{u}) \nabla\mathbf{f}_j(\mathbf{u})$
for every $j = 1, \dots, m$. -/
@[expose] def IsEntropyPair (f : Fin m → Euc (Fin N) → Euc (Fin N)) (η : Euc (Fin N) → ℝ)
    (q : Euc (Fin N) → Euc (Fin m)) : Prop :=
  Differentiable ℝ η ∧ Differentiable ℝ q ∧ (∀ j : Fin m, Differentiable ℝ (f j)) ∧
  ∀ (j : Fin m) (u : Euc (Fin N)),
    fderiv ℝ (fun v ↦ (q v).ofLp j) u = (fderiv ℝ η u).comp (fderiv ℝ (f j) u)

/-- **Convex entropy pair** on a state domain $D \subseteq \mathbb{R}^N$ (`main.tex` lines
5056–5058): an entropy pair $(\eta, \mathbf{q})$ with $C^2$ entropy $\eta$ whose Hessian quadratic
form satisfies $\nabla^2\eta(\mathbf{u})[\mathbf{w}, \mathbf{w}] \ge 0$ for all $\mathbf{u} \in D$
and $\mathbf{w} \in \mathbb{R}^N$. -/
@[expose] def IsConvexEntropyPair (D : Set (Euc (Fin N))) (f : Fin m → Euc (Fin N) → Euc (Fin N))
    (η : Euc (Fin N) → ℝ) (q : Euc (Fin N) → Euc (Fin m)) : Prop :=
  IsEntropyPair f η q ∧ ContDiff ℝ 2 η ∧
  ∀ u ∈ D, ∀ w : Euc (Fin N), 0 ≤ fderiv ℝ (fderiv ℝ η) u w w

/-- **Strictly convex entropy pair** ($\nabla^2\eta(\mathbf{u}) > 0$ on $D$, Theorem 12.5(ii),
`main.tex` line 5145). -/
@[expose]
def IsStrictlyConvexEntropyPair (D : Set (Euc (Fin N))) (f : Fin m → Euc (Fin N) → Euc (Fin N))
    (η : Euc (Fin N) → ℝ) (q : Euc (Fin N) → Euc (Fin m)) : Prop :=
  IsConvexEntropyPair D f η q ∧
  ∀ u ∈ D, ∀ w : Euc (Fin N), w ≠ 0 → 0 < fderiv ℝ (fderiv ℝ η) u w w

/-- Linear coordinate entropy pair $+(u_i, \mathbf{f}_i(\mathbf{u}))$ (`main.tex` line 5079). -/
theorem isConvexEntropyPair_coord_pos (D : Set (Euc (Fin N)))
    {f : Fin m → Euc (Fin N) → Euc (Fin N)} (hf : ∀ j, Differentiable ℝ (f j)) (i : Fin N) :
    IsConvexEntropyPair D f (fun u ↦ u.ofLp i)
      (fun u ↦ WithLp.toLp 2 (fun j ↦ (f j u).ofLp i)) := by
  let L : Euc (Fin N) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
  have hη_clm : (fun u : Euc (Fin N) ↦ u.ofLp i) = ⇑L := rfl
  have hq_diff : Differentiable ℝ (fun u : Euc (Fin N) ↦ WithLp.toLp 2 (fun j ↦ (f j u).ofLp i)) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.differentiable.comp
      (differentiable_pi.mpr fun j ↦ L.differentiable.comp (hf j))
  refine ⟨⟨L.differentiable, hq_diff, hf, fun j u ↦ ?_⟩, L.contDiff, fun u _ w ↦ ?_⟩
  · change fderiv ℝ (⇑L ∘ f j) u = (fderiv ℝ ⇑L u).comp (fderiv ℝ (f j) u)
    rw [fderiv_comp u L.differentiableAt (hf j u), L.fderiv, L.fderiv]
  · rw [hη_clm]
    have hf1 : fderiv ℝ ⇑L = fun _ : Euc (Fin N) ↦ L := funext fun _ ↦ L.fderiv
    rw [hf1, fderiv_const_apply]; simp

/-- Negated linear coordinate entropy pair $-(u_i, \mathbf{f}_i(\mathbf{u}))$ (`main.tex` line
5079). -/
theorem isConvexEntropyPair_coord_neg (D : Set (Euc (Fin N)))
    {f : Fin m → Euc (Fin N) → Euc (Fin N)} (hf : ∀ j, Differentiable ℝ (f j)) (i : Fin N) :
    IsConvexEntropyPair D f (fun u ↦ -u.ofLp i)
      (fun u ↦ -WithLp.toLp 2 (fun j ↦ (f j u).ofLp i)) := by
  let L : Euc (Fin N) →L[ℝ] ℝ := -EuclideanSpace.proj (𝕜 := ℝ) i
  have hη_clm : (fun u : Euc (Fin N) ↦ -u.ofLp i) = ⇑L := rfl
  have hq_diff : Differentiable ℝ
      (fun u : Euc (Fin N) ↦ -WithLp.toLp 2 (fun j ↦ (f j u).ofLp i)) :=
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.differentiable.comp
      (differentiable_pi.mpr fun j ↦
        (EuclideanSpace.proj (𝕜 := ℝ) i).differentiable.comp (hf j))).neg
  refine ⟨⟨L.differentiable, hq_diff, hf, fun j u ↦ ?_⟩, L.contDiff, fun u _ w ↦ ?_⟩
  · change fderiv ℝ (⇑L ∘ f j) u = (fderiv ℝ ⇑L u).comp (fderiv ℝ (f j) u)
    rw [fderiv_comp u L.differentiableAt (hf j u), L.fderiv, L.fderiv]
  · rw [hη_clm]
    have hf1 : fderiv ℝ ⇑L = fun _ : Euc (Fin N) ↦ L := funext fun _ ↦ L.fderiv
    rw [hf1, fderiv_const_apply]; simp

/-- **Lax entropy inequality** $\partial_t \eta(\mathbf{u}) + \mathrm{div}_x\,\mathbf{q}(\mathbf{u})
\le 0$ in $\mathcal{D}'(\Omega)$ (`main.tex` lines 5070–5072, Eq. 12.14 `\label{12E-2}`): testing
against nonnegative $\varphi \in C_{\mathrm{c}}^\infty(\Omega)$ gives
$0 \le \int_\Omega \nabla\varphi \cdot \mathrm{d}G_\eta$. -/
@[expose] def IsNonpositiveDivDist {n : ℕ} (Ω : Set (Euc (Fin n))) (G_η : VecM n) : Prop :=
  IsOpen Ω ∧ IsConcentratedOn G_η Ω ∧
  ∀ φ : Euc (Fin n) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    (∀ y, 0 ≤ φ y) → 0 ≤ ∫ᵛ y, gradient φ y ∂[innerSL ℝ; G_η]

/-- Radon vector-measure field $(\eta(\mathbf{u}), \mathbf{q}(\mathbf{u}))\,\mathcal{L}^{m+1}
\mathbin{\llcorner} \Omega$ associated with an entropy pair $(\eta, \mathbf{q})$ and measurable
state field $\mathbf{u}$ (`main.tex` lines 5074–5076). -/
@[expose] noncomputable def entropySpaceTimeField (Ω : Set (Euc (Fin (m + 1))))
    (η : Euc (Fin N) → ℝ) (q : Euc (Fin N) → Euc (Fin m))
    (u : Euc (Fin (m + 1)) → Euc (Fin N)) :
    VectorMeasure (Euc (Fin (m + 1))) (Euc (Fin (m + 1))) :=
  (volume.restrict Ω).withDensityᵥ (fun y ↦ spaceTimeVec (η (u y)) (q (u y)))

theorem entropySpaceTimeField_def (Ω : Set (Euc (Fin (m + 1))))
    (η : Euc (Fin N) → ℝ) (q : Euc (Fin N) → Euc (Fin m))
    (u : Euc (Fin (m + 1)) → Euc (Fin N)) :
    entropySpaceTimeField Ω η q u =
      (volume.restrict Ω).withDensityᵥ (fun y ↦ spaceTimeVec (η (u y)) (q (u y))) := rfl

/-- **Definition 12.2 (`main.tex` lines 5067–5077, Eq. 12.14 `\label{12E-2}`)**: a measurable state
field $\mathbf{u} : \Omega \to \mathbb{R}^N$ taking values in $D$ is an **entropy solution** of
$\partial_t \mathbf{u} + \mathrm{div}_x\,\mathbf{f}(\mathbf{u}) = 0$ on $\Omega \subseteq
\mathbb{R}^{m+1}$ if $(\mathbf{u}, \mathbf{f}(\mathbf{u}))$ is integrable on $\Omega$ and every
convex entropy pair $(\eta, \mathbf{q})$ on $D$ for which $(\eta(\mathbf{u}),
\mathbf{q}(\mathbf{u}))$ is integrable on $\Omega$ satisfies the Lax entropy inequality (12.14). -/
@[expose] def IsEntropySolution (Ω : Set (Euc (Fin (m + 1)))) (D : Set (Euc (Fin N)))
    (f : Fin m → Euc (Fin N) → Euc (Fin N)) (u : Euc (Fin (m + 1)) → Euc (Fin N)) : Prop :=
  IsOpen Ω ∧ (∀ j, Differentiable ℝ (f j)) ∧
  (∀ᵐ y ∂(volume.restrict Ω), u y ∈ D) ∧
  (∀ i : Fin N, Integrable (fun y ↦ spaceTimeFluxRow f i (u y)) (volume.restrict Ω)) ∧
  ∀ (η : Euc (Fin N) → ℝ) (q : Euc (Fin N) → Euc (Fin m)),
    IsConvexEntropyPair D f η q →
    Integrable (fun y ↦ spaceTimeVec (η (u y)) (q (u y))) (volume.restrict Ω) →
    IsNonpositiveDivDist Ω (entropySpaceTimeField Ω η q u)

private lemma integrable_grad_vecM_cons {n : ℕ} (F : VecM n) {φ : Euc (Fin n) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) : F.Integrable (gradient φ) :=
  ((InnerProductSpace.toDual ℝ (Euc (Fin n))).symm.continuous.comp
    (hφ.continuous_fderiv one_ne_zero)).integrable_of_hasCompactSupport
    (hc.isCompact.of_isClosed_subset (isClosed_tsupport _)
      (by
        rw [tsupport]
        exact closure_minimal (fun x hx ↦ by_contra fun hx' ↦
          mem_support.mp hx (by
            simp [(notMem_tsupport_iff_eventuallyEq.mp hx').fderiv_eq (𝕜 := ℝ)]))
          (isClosed_tsupport φ)))

/-- **Every entropy solution is a weak solution** (`main.tex` lines 5079–5080): choosing the linear
convex entropy pairs $\pm(u_i, \mathbf{f}_i(\mathbf{u}))$ in Definition 12.2 yields
`IsWeakSolutionConservationLaw`. -/
theorem IsEntropySolution.isWeakSolutionConservationLaw {Ω : Set (Euc (Fin (m + 1)))}
    {D : Set (Euc (Fin N))} {f : Fin m → Euc (Fin N) → Euc (Fin N)}
    {u : Euc (Fin (m + 1)) → Euc (Fin N)} (hsol : IsEntropySolution Ω D f u) :
    IsWeakSolutionConservationLaw Ω (spaceTimeConservationField Ω f u) := by
  obtain ⟨hΩ, hf, _, hint_row, hent⟩ := hsol
  have hconc (i : Fin N) : IsConcentratedOn (spaceTimeConservationField Ω f u i) Ω := by
    rw [isConcentratedOn_iff]
    refine nonpos_iff_eq_zero.mp ((Measure.variation_withDensityᵥ_le _ _ _).trans_eq ?_)
    rw [withDensity_apply _ hΩ.measurableSet.compl,
      Measure.restrict_restrict hΩ.measurableSet.compl,
      compl_inter_self, Measure.restrict_empty, lintegral_zero_measure]
  refine ⟨hΩ, hconc, fun i φ hφ hc hs ↦ ?_⟩
  have hpos_pair := isConvexEntropyPair_coord_pos D hf i
  have hneg_pair := isConvexEntropyPair_coord_neg D hf i
  have hneg_vec : (fun y ↦ spaceTimeVec (- (u y).ofLp i)
      (-WithLp.toLp 2 (fun j ↦ (f j (u y)).ofLp i))) =
      -(fun y ↦ spaceTimeFluxRow f i (u y)) := by
    ext y k; refine Fin.cases ?_ (fun j ↦ ?_) k <;> rfl
  have hpos_lax := hent _ _ hpos_pair (hint_row i)
  have hneg_lax := hent _ _ hneg_pair (by rw [hneg_vec]; exact (hint_row i).neg)
  have hlin_zero : ∀ ψ : Euc (Fin (m + 1)) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ω → (∀ y, 0 ≤ ψ y) →
      ∫ᵛ y, gradient ψ y ∂[innerSL ℝ; spaceTimeConservationField Ω f u i] = 0 := by
    intro ψ hψ hcψ hsψ hψ_nn
    have hge : 0 ≤ ∫ᵛ y, gradient ψ y ∂[innerSL ℝ; spaceTimeConservationField Ω f u i] :=
      hpos_lax.2.2 ψ hψ hcψ hsψ hψ_nn
    have hge_neg := hneg_lax.2.2 ψ hψ hcψ hsψ hψ_nn
    have hneg_meas : entropySpaceTimeField Ω (fun v ↦ -v.ofLp i)
        (fun v ↦ -WithLp.toLp 2 (fun j ↦ (f j v).ofLp i)) u =
        -spaceTimeConservationField Ω f u i := by
      refine VectorMeasure.ext fun B hB ↦ ?_
      rw [entropySpaceTimeField_def, spaceTimeConservationField_def, hneg_vec,
        _root_.neg_apply, withDensityᵥ_apply (hint_row i).neg hB,
        withDensityᵥ_apply (hint_row i) hB]
      exact integral_neg _
    rw [hneg_meas, VectorMeasure.integral_neg_vectorMeasure] at hge_neg
    linarith
  obtain ⟨χ, hχ1, hχ_Icc⟩ := TestFunction.exists_eventually_eq_one (Ω := ⟨Ω, hΩ⟩) (n := ⊤)
    hc.isCompact hs
  obtain ⟨M, hM⟩ := hc.isCompact.bddAbove_image hφ.continuous.norm.continuousOn
  let C : ℝ := max M 0 + 1
  have hC_pos : 0 < C := by positivity
  let ψ : Euc (Fin (m + 1)) → ℝ := fun y ↦ C * χ y + φ y
  have hψ_cd : ContDiff ℝ ∞ ψ := (contDiff_const.mul χ.contDiff).add hφ
  have hsupp_Cχ : tsupport (fun y ↦ C * (χ : Euc (Fin (m + 1)) → ℝ) y) ⊆ tsupport χ := by
    rw [tsupport]
    exact closure_minimal (fun y hy ↦ subset_tsupport _ fun h0 ↦ hy (by simp [h0]))
      (isClosed_tsupport _)
  have hCχ_hc : HasCompactSupport (fun y ↦ C * (χ : Euc (Fin (m + 1)) → ℝ) y) :=
    HasCompactSupport.of_support_subset_isCompact χ.hasCompactSupport.isCompact
      ((subset_tsupport _).trans hsupp_Cχ)
  have hψ_hc : HasCompactSupport ψ := hCχ_hc.add hc
  have hψ_supp : tsupport ψ ⊆ Ω :=
    (tsupport_add _ _).trans (union_subset (hsupp_Cχ.trans χ.tsupport_subset) hs)
  have hψ_nn (y : Euc (Fin (m + 1))) : 0 ≤ ψ y := by
    by_cases hy : y ∈ tsupport φ
    · have hχ_eq : (χ : Euc (Fin (m + 1)) → ℝ) y = 1 :=
        interior_subset (subset_interior_iff_mem_nhdsSet.mpr hχ1 hy)
      have hφ_le : |φ y| ≤ M := by
        simpa only [Real.norm_eq_abs] using hM (mem_image_of_mem _ hy)
      have hM_le : M ≤ C := (le_max_left M 0).trans (by linarith)
      dsimp only [ψ]; rw [hχ_eq, mul_one]; linarith [(abs_le.mp hφ_le).1]
    · dsimp only [ψ]
      rw [image_eq_zero_of_notMem_tsupport hy, add_zero]
      exact mul_nonneg hC_pos.le (hχ_Icc y).1
  have h0_ψ := hlin_zero ψ hψ_cd hψ_hc hψ_supp hψ_nn
  have h0_χ := hlin_zero χ χ.contDiff χ.hasCompactSupport χ.tsupport_subset fun y ↦ (hχ_Icc y).1
  have hgrad_ψ : gradient ψ = C • gradient (χ : Euc (Fin (m + 1)) → ℝ) + gradient φ := by
    ext y : 1
    have hdχ : DifferentiableAt ℝ (χ : Euc (Fin (m + 1)) → ℝ) y :=
      (χ.contDiff.of_le (by simp) : ContDiff ℝ 1 _).differentiable one_ne_zero y
    have hdφ : DifferentiableAt ℝ φ y :=
      (hφ.of_le (by simp) : ContDiff ℝ 1 φ).differentiable one_ne_zero y
    change gradient (C • (χ : Euc (Fin (m + 1)) → ℝ) + φ) y =
      C • gradient (χ : Euc (Fin (m + 1)) → ℝ) y + gradient φ y
    rw [gradient, gradient, gradient, fderiv_add (hdχ.const_smul C) hdφ,
      fderiv_const_smul hdχ, map_add, map_smul]
  rw [hgrad_ψ, VectorMeasure.integral_add
      ((integrable_grad_vecM_cons _ (χ.contDiff.of_le (by simp)) χ.hasCompactSupport).smul C)
      (integrable_grad_vecM_cons _ (hφ.of_le (by simp)) hc),
    VectorMeasure.integral_smul, smul_eq_mul, h0_χ, mul_zero, zero_add] at h0_ψ
  exact h0_ψ

private lemma signedMeasure_zero_of_var_zero_cons {n : ℕ} {σ : SignM n} {E : Set (Euc (Fin n))}
    (h0 : σ.variation E = 0) : σ E = 0 :=
  eNorm_eq_zero.mp <| nonpos_iff_eq_zero.mp <| (σ.eNorm_measure_le_variation E).trans_eq h0

private lemma abs_signedMeasure_le_var_real_cons {n : ℕ} (σ : SignM n) (E : Set (Euc (Fin n))) :
    |σ E| ≤ σ.variation.real E := by
  have htr := ENNReal.toReal_mono (measure_ne_top σ.variation E) (σ.eNorm_measure_le_variation E)
  rwa [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _), ← Measure.real] at htr

private lemma exists_exhaustionDomain_diff_lt_cons {n : ℕ} {μ : Measure (Euc (Fin n))}
    [IsFiniteMeasure μ] {U : Set (Euc (Fin n))} (hU : IsOpen U) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, μ.real (U \ exhaustionDomain U δ) < ε := by
  let E : ℕ → Set (Euc (Fin n)) := fun k ↦ U \ exhaustionDomain U (1 / ((k : ℝ) + 1))
  have hE_meas (k : ℕ) : MeasurableSet (E k) :=
    hU.measurableSet.diff (isOpen_exhaustionDomain hU _).measurableSet
  have hE_anti : Antitone E := fun i j hij ↦
    sdiff_subset_sdiff subset_rfl (exhaustionDomain_antitoneOn U (by positivity)
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)))
  have hE_inter : (⋂ k, E k) = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
    have hxU : x ∈ U := (mem_iInter.mp hx 0).1
    obtain ⟨r, hr_pos, hxr⟩ := mem_iUnion₂.mp (biUnion_exhaustionDomain_pos hU ▸ hxU)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hr_pos
    exact (mem_iInter.mp hx k).2 (exhaustionDomain_antitoneOn U (by positivity) hk.le hxr)
  have htend : Tendsto (fun k ↦ μ.real (E k)) atTop (𝓝 0) := by
    have ht := tendsto_measure_iInter_atTop (s := E) (fun k ↦ (hE_meas k).nullMeasurableSet)
      hE_anti ⟨0, measure_ne_top μ (E 0)⟩
    rw [hE_inter, measure_empty] at ht
    simpa only [Measure.real, ENNReal.toReal_zero, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  obtain ⟨k, hk⟩ := ((tendsto_order.mp htend).2 ε hε).exists
  exact ⟨1 / ((k : ℝ) + 1), by positivity, hk⟩

private lemma nonneg_signedMeasure_of_integral_smooth_nonneg {n : ℕ} {W : Set (Euc (Fin n))}
    (hW : IsOpen W) {σ : SignM n} (hσ_conc : IsConcentratedOn σ W)
    (hnn : ∀ φ : Euc (Fin n) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ W →
      (∀ x, 0 ≤ φ x) → 0 ≤ ∫ᵛ x, φ x ∂[mulRR; σ]) :
    ∀ B, MeasurableSet B → 0 ≤ σ B := by
  have hopen_W : ∀ U, IsOpen U → U ⊆ W → 0 ≤ σ U := fun U hU hUW ↦ by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ_pos, hdiff_lt⟩ :=
      exists_exhaustionDomain_diff_lt_cons (μ := σ.variation) hU hε
    let V := exhaustionDomain U δ
    have hVU : IsCompactlyContained V U := isCompactlyContained_exhaustionDomain hU hδ_pos
    obtain ⟨χ, hχ1, hχ_Icc⟩ := TestFunction.exists_eventually_eq_one (Ω := ⟨U, hU⟩) (n := ⊤)
      hVU.isCompact_closure hVU.closure_subset
    have h0_χ : 0 ≤ ∫ᵛ x, (χ : Euc (Fin n) → ℝ) x ∂[mulRR; σ] :=
      hnn χ χ.contDiff χ.hasCompactSupport (χ.tsupport_subset.trans hUW) fun x ↦ (hχ_Icc x).1
    let indU : Euc (Fin n) → ℝ := U.indicator (fun _ ↦ (1 : ℝ))
    have hind_U : ∫ᵛ x, indU x ∂[mulRR; σ] = σ U := by
      rw [VectorMeasure.integral_indicator hU.measurableSet, VectorMeasure.integral_const,
        VectorMeasure.restrict_apply_univ, mul_apply', one_mul]
    have hχ_int : σ.Integrable (χ : Euc (Fin n) → ℝ) :=
      χ.continuous.integrable_of_hasCompactSupport χ.hasCompactSupport
    have h1_int : σ.Integrable indU := (integrable_const (1 : ℝ)).indicator hU.measurableSet
    have hdiff_int : ∫ᵛ x, (χ : Euc (Fin n) → ℝ) x ∂[mulRR; σ] - σ U =
        ∫ᵛ x in (U \ V), ((χ : Euc (Fin n) → ℝ) - indU) x ∂[mulRR; σ] := by
      rw [← hind_U, ← VectorMeasure.integral_sub hχ_int h1_int]
      have h0_compl : ∫ᵛ x in (U \ exhaustionDomain U δ)ᶜ,
          ((χ : Euc (Fin n) → ℝ) - indU) x ∂[mulRR; σ] = 0 :=
        VectorMeasure.setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
          dsimp only [Pi.sub_apply, indU]
          by_cases hxU : x ∈ U
          · have hxV : x ∈ V := by_contra fun hnV ↦ hx ⟨hxU, hnV⟩
            have hχx : (χ : Euc (Fin n) → ℝ) x = 1 :=
              interior_subset (subset_interior_iff_mem_nhdsSet.mpr hχ1 (subset_closure hxV))
            rw [hχx, indicator_of_mem hxU, sub_self]
          · rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hxU (χ.tsupport_subset hm),
              indicator_of_notMem hxU, sub_self]
      have hu := VectorMeasure.setIntegral_add_compl (μ := σ) (B := mulRR)
        (hU.measurableSet.diff (isOpen_exhaustionDomain hU δ).measurableSet) (hχ_int.sub h1_int)
      rw [h0_compl, add_zero] at hu
      exact hu.symm
    have hbd_diff : |∫ᵛ x in (U \ V),
        ((χ : Euc (Fin n) → ℝ) - indU) x ∂[mulRR; σ]| ≤ σ.variation.real (U \ V) := by
      rw [← Real.norm_eq_abs]
      have h1 := VectorMeasure.norm_integral_le_of_norm_le_const (μ := σ.restrict (U \ V))
        (B := mulRR) (f := (χ : Euc (Fin n) → ℝ) - indU) (C := 1) (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs]; dsimp only [Pi.sub_apply, indU]
          by_cases hxU : x ∈ U
          · rw [indicator_of_mem hxU]
            exact abs_le.mpr ⟨by linarith [(hχ_Icc x).1], by linarith [(hχ_Icc x).2]⟩
          · rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hxU (χ.tsupport_subset hm),
              indicator_of_notMem hxU, sub_zero, abs_zero]
            exact zero_le_one)
      refine h1.trans ?_
      rw [one_mul, σ.variation_restrict
        (hU.measurableSet.diff (isOpen_exhaustionDomain hU δ).measurableSet)]
      have hnorm_mul : ‖(mulRR : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ ≤ 1 := by
        refine opNorm_le_bound _ zero_le_one fun a ↦ ?_; rw [one_mul]
        exact opNorm_le_bound _ (norm_nonneg a) fun b ↦ by simp
      simpa only [Measure.real, Measure.restrict_apply_univ] using
        mul_le_of_le_one_left measureReal_nonneg hnorm_mul
    have hle_ε : ∫ᵛ x, (χ : Euc (Fin n) → ℝ) x ∂[mulRR; σ] - σ U ≤ ε :=
      (le_abs_self _).trans ((hdiff_int ▸ hbd_diff).trans hdiff_lt.le)
    linarith
  intro B hB
  have hBW_eq : σ B = σ (B ∩ W) := by
    have hc0 : σ (B \ W) = 0 := signedMeasure_zero_of_var_zero_cons
      (measure_mono_null (fun _ hx ↦ hx.2) (isConcentratedOn_iff.mp hσ_conc))
    have hu := σ.of_union (disjoint_sdiff_self_right.mono_left inter_subset_right)
      (hB.inter hW.measurableSet) (hB.diff hW.measurableSet)
    rw [inter_union_sdiff, hc0, add_zero] at hu
    exact hu
  rw [hBW_eq]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨O, hBO, hO_open, hvarO⟩ := Set.exists_isOpen_lt_add (B ∩ W)
    (measure_ne_top σ.variation (B ∩ W)) (ENNReal.ofReal_pos.mpr hε).ne'
  let U := O ∩ W
  have hBU : B ∩ W ⊆ U := subset_inter hBO inter_subset_right
  have h0_U : 0 ≤ σ U := hopen_W U (hO_open.inter hW) inter_subset_right
  have hpart : U = B ∩ W ∪ (U \ (B ∩ W)) := (union_sdiff_cancel hBU).symm
  have hu := σ.of_union disjoint_sdiff_self_right (hB.inter hW.measurableSet)
    ((hO_open.inter hW).measurableSet.diff (hB.inter hW.measurableSet))
  rw [← hpart] at hu
  have hvar_diff : σ.variation (U \ (B ∩ W)) < ENNReal.ofReal ε := by
    have hm := measure_union disjoint_sdiff_self_right
      (hO_open.measurableSet.diff (hB.inter hW.measurableSet))
      (μ := σ.variation) (s₁ := B ∩ W)
    rw [← (union_sdiff_cancel hBO).symm] at hm
    have hlt_add : σ.variation (B ∩ W) + σ.variation (O \ (B ∩ W)) <
        σ.variation (B ∩ W) + ENNReal.ofReal ε := hm ▸ hvarO
    have hO_lt : σ.variation (O \ (B ∩ W)) < ENNReal.ofReal ε := by
      by_contra hge
      exact hlt_add.not_ge (add_le_add le_rfl (le_of_not_gt hge))
    exact (measure_mono (sdiff_subset_sdiff inter_subset_left subset_rfl)).trans_lt hO_lt
  have habs : |σ (U \ (B ∩ W))| ≤ ε :=
    (abs_signedMeasure_le_var_real_cons σ _).trans
      ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hvar_diff.le).trans_eq
        (ENNReal.toReal_ofReal hε.le))
  linarith [(abs_le.mp habs).2]

/-- **Laurent Schwartz Entropy Dissipation Theorem (`main.tex` lines 5087–5103, Eq. 12.15
`\label{12E-3}`)**: if a Radon vector measure $G_\eta$ satisfies the Lax entropy inequality (12.14)
on $\Omega$, then on every open $W \Subset \Omega$, $G_\eta \mathbin{\llcorner} W \in
\mathcal{DM}^{\mathrm{ext}}(W)$ (`G_η ∈ DM^ext_loc(Ω)`) and its entropy dissipation measure
$\sigma_{\eta, W} := -\mathrm{div}_W(G_\eta \mathbin{\llcorner} W)$ is a nonnegative Radon measure
($\sigma_{\eta, W}(B) \ge 0$ for all Borel $B$). -/
theorem existsUnique_entropyDissipationMeasure_on_compactlyContained {n : ℕ}
    {Ω W : Set (Euc (Fin n))} {G_η : VecM n} (hlax : IsNonpositiveDivDist Ω G_η)
    (hW : IsOpen W) (hWΩ : IsCompactlyContained W Ω) :
    IsExtendedDivMeasure W (G_η.restrict W) ∧
    ∃! σ_W : SignM n, IsConcentratedOn σ_W W ∧
      σ_W = -divMeasure W (G_η.restrict W) ∧
      (∀ B, MeasurableSet B → 0 ≤ σ_W B) ∧
      ∀ φ : Euc (Fin n) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ W →
        ∫ᵛ x, φ x ∂[mulRR; σ_W] = ∫ᵛ x, gradient φ x ∂[innerSL ℝ; G_η.restrict W] := by
  obtain ⟨hΩ, _, hpos⟩ := hlax
  obtain ⟨χ, hχ1, hχ_Icc⟩ := TestFunction.exists_eventually_eq_one (Ω := ⟨Ω, hΩ⟩) (n := ⊤)
    hWΩ.isCompact_closure hWΩ.closure_subset
  let M : ℝ := ∫ᵛ y, gradient (χ : Euc (Fin n) → ℝ) y ∂[innerSL ℝ; G_η]
  have hM_nn : 0 ≤ M := hpos χ χ.contDiff χ.hasCompactSupport χ.tsupport_subset
    fun y ↦ (hχ_Icc y).1
  have htv : divTotalVariation W (G_η.restrict W) < ⊤ := by
    rw [divTotalVariation_eq_iSup_smooth hW (G_η.restrict W)]
    refine (?_ : _ ≤ ENNReal.ofReal M).trans_lt ENNReal.ofReal_lt_top
    refine iSup_le fun φ ↦ iSup_le fun hφ ↦ iSup_le fun hc ↦ iSup_le fun hs ↦
      iSup_le fun hbdd ↦ ?_
    have hgrad_res : ∫ᵛ y, gradient φ y ∂[innerSL ℝ; G_η.restrict W] =
        ∫ᵛ y, gradient φ y ∂[innerSL ℝ; G_η] := by
      have hc0 : ∫ᵛ y in Wᶜ, gradient φ y ∂[innerSL ℝ; G_η] = 0 :=
        VectorMeasure.setIntegral_eq_zero_of_forall_eq_zero fun y hyW ↦ by
          have hf0 : fderiv ℝ φ y = 0 := by
            simpa using (notMem_tsupport_iff_eventuallyEq.mp
              (fun hm ↦ hyW (hs hm))).fderiv_eq (𝕜 := ℝ)
          simp [gradient, hf0]
      have hu := VectorMeasure.setIntegral_add_compl (μ := G_η) (B := innerSL ℝ) hW.measurableSet
        (integrable_grad_vecM_cons G_η (hφ.of_le (by simp)) hc)
      rwa [hc0, add_zero] at hu
    let ψ : Euc (Fin n) → ℝ := fun y ↦ (χ : Euc (Fin n) → ℝ) y - φ y
    have hψ_nn (y : Euc (Fin n)) : 0 ≤ ψ y := by
      by_cases hyW : y ∈ W
      · have hχy : (χ : Euc (Fin n) → ℝ) y = 1 :=
          interior_subset (subset_interior_iff_mem_nhdsSet.mpr hχ1 (subset_closure hyW))
        dsimp only [ψ]; rw [hχy]; linarith [(abs_le.mp (hbdd y)).2]
      · dsimp only [ψ]
        rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hyW (hs hm), sub_zero]
        exact (hχ_Icc y).1
    have h0_ψ := hpos ψ (χ.contDiff.sub hφ) (χ.hasCompactSupport.sub hc)
      ((tsupport_sub _ _).trans (union_subset χ.tsupport_subset (hs.trans hWΩ.subset))) hψ_nn
    have hgrad_ψ : gradient ψ = gradient (χ : Euc (Fin n) → ℝ) - gradient φ := by
      ext y : 1
      have hd1 : DifferentiableAt ℝ (χ : Euc (Fin n) → ℝ) y :=
        (χ.contDiff.of_le (by simp) : ContDiff ℝ 1 _).differentiable one_ne_zero y
      have hd2 : DifferentiableAt ℝ φ y :=
        (hφ.of_le (by simp) : ContDiff ℝ 1 φ).differentiable one_ne_zero y
      change gradient ((χ : Euc (Fin n) → ℝ) - φ) y =
        gradient (χ : Euc (Fin n) → ℝ) y - gradient φ y
      rw [gradient, gradient, gradient, fderiv_sub hd1 hd2, map_sub]
    rw [hgrad_ψ, VectorMeasure.integral_sub
      (integrable_grad_vecM_cons G_η (χ.contDiff.of_le (by simp)) χ.hasCompactSupport)
      (integrable_grad_vecM_cons G_η (hφ.of_le (by simp)) hc)] at h0_ψ
    rw [hgrad_res]
    exact ENNReal.ofReal_le_ofReal (by dsimp only [M]; linarith)
  have hGW : IsExtendedDivMeasure W (G_η.restrict W) :=
    isExtendedDivMeasure_iff.mpr ⟨isConcentratedOn_restrict_self G_η hW.measurableSet, htv⟩
  let σ_W : SignM n := -divMeasure W (G_η.restrict W)
  have hσ_conc : IsConcentratedOn σ_W W := (isConcentratedOn_divMeasure W _).neg
  have hσ_ibp : ∀ φ : Euc (Fin n) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ W →
      ∫ᵛ x, φ x ∂[mulRR; σ_W] = ∫ᵛ x, gradient φ x ∂[innerSL ℝ; G_η.restrict W] := by
    intro φ hφ hc hs
    rw [VectorMeasure.integral_neg_vectorMeasure,
      integral_divMeasure_eq_neg_integral_gradient hW hGW hφ hc hs, neg_neg]
  have hσ_nn : ∀ B, MeasurableSet B → 0 ≤ σ_W B :=
    nonneg_signedMeasure_of_integral_smooth_nonneg hW hσ_conc fun φ hφ hc hs hφ_nn ↦ by
      rw [hσ_ibp φ (hφ.of_le (by simp)) hc hs]
      have hgrad_res : ∫ᵛ y, gradient φ y ∂[innerSL ℝ; G_η.restrict W] =
          ∫ᵛ y, gradient φ y ∂[innerSL ℝ; G_η] := by
        have hc0 : ∫ᵛ y in Wᶜ, gradient φ y ∂[innerSL ℝ; G_η] = 0 :=
          VectorMeasure.setIntegral_eq_zero_of_forall_eq_zero fun y hyW ↦ by
            have hf0 : fderiv ℝ φ y = 0 := by
              simpa using (notMem_tsupport_iff_eventuallyEq.mp
                (fun hm ↦ hyW (hs hm))).fderiv_eq (𝕜 := ℝ)
            simp [gradient, hf0]
        have hu := VectorMeasure.setIntegral_add_compl (μ := G_η) (B := innerSL ℝ) hW.measurableSet
          (integrable_grad_vecM_cons G_η (hφ.of_le (by simp)) hc)
        rwa [hc0, add_zero] at hu
      rw [hgrad_res]
      exact hpos φ hφ hc (hs.trans hWΩ.subset) hφ_nn
  exact ⟨hGW, σ_W, ⟨hσ_conc, rfl, hσ_nn, hσ_ibp⟩, fun τ ⟨_, hτ, _, _⟩ ↦ hτ⟩

/-- Global entropy dissipation nonnegativity when $G_\eta \in \mathcal{DM}^{\mathrm{ext}}(\Omega)$
satisfies the Lax entropy inequality (Eq. 12.15, `main.tex` line 5096). -/
theorem entropyDissipation_nonneg_of_isExtendedDivMeasure {n : ℕ} {Ω : Set (Euc (Fin n))}
    {G_η : VecM n} (hlax : IsNonpositiveDivDist Ω G_η)
    (hG : IsExtendedDivMeasure Ω G_η) {B : Set (Euc (Fin n))} (hB : MeasurableSet B) :
    0 ≤ (-divMeasure Ω G_η) B :=
  nonneg_signedMeasure_of_integral_smooth_nonneg hlax.1 (isConcentratedOn_divMeasure Ω G_η).neg
    (fun φ hφ hc hs hφ_nn ↦ by
      rw [VectorMeasure.integral_neg_vectorMeasure,
        integral_divMeasure_eq_neg_integral_gradient_smooth hlax.1 hG hφ hc hs, neg_neg]
      exact hlax.2.2 φ hφ hc hs hφ_nn) B hB

/-- **Definition 12.3 (Cauchy entropy flux, repaired interior-normal convention, `\label{def:12-2}`,
`main.tex` lines 5105–5121)**: the normal-trace Cauchy flux of $G_\eta = (\eta(\mathbf{u}),
\mathbf{q}(\mathbf{u}))$, balancing positive entropy dissipation $\sigma_\eta =
-\mathrm{div}\,G_\eta
\ge 0$. -/
@[expose] noncomputable def cauchyEntropyFlux {n : ℕ} (Ω : Opens (Euc (Fin n))) (G_η : VecM n)
    (U S : Set (Euc (Fin n))) : ℝ :=
  normalTraceCauchyFlux Ω G_η U S

theorem cauchyEntropyFlux_def {n : ℕ} (Ω : Opens (Euc (Fin n))) (G_η : VecM n)
    (U S : Set (Euc (Fin n))) :
    cauchyEntropyFlux Ω G_η U S = normalTraceCauchyFlux Ω G_η U S := rfl

/-- **Literal Equation (12.16) (`\label{12E-4}`, `main.tex` line 5107)** with the extra minus sign
$-((\eta(\mathbf{u}), \mathbf{q}(\mathbf{u})) \cdot \nu)_{\partial U}(S)$. -/
@[expose]
noncomputable def cauchyEntropyFluxLiteral {n : ℕ} (Ω : Opens (Euc (Fin n))) (G_η : VecM n)
    (U S : Set (Euc (Fin n))) : ℝ :=
  -normalTraceCauchyFlux Ω G_η U S

theorem cauchyEntropyFluxLiteral_def {n : ℕ} (Ω : Opens (Euc (Fin n))) (G_η : VecM n)
    (U S : Set (Euc (Fin n))) :
    cauchyEntropyFluxLiteral Ω G_η U S = -normalTraceCauchyFlux Ω G_η U S := rfl

/-- Sufficiency (`main.tex` lines 5113–5116): `cauchyEntropyFlux` is a Cauchy flux in the sense of
Definition 6.4 for $\sigma_\eta = -\mathrm{div}\,G_\eta$ and any finite dominating measure $\mu \ge
|G_\eta|$ concentrated on $\Omega$ (in particular $\mu = |G_\eta|$). -/
theorem isCauchyFlux_cauchyEntropyFlux {n : ℕ} (Ω : Opens (Euc (Fin n))) {G_η : VecM n}
    (hG : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) G_η) {μ : Measure (Euc (Fin n))}
    [IsFiniteMeasure μ] (hμ_conc : IsMeasureConcentratedOn μ (Ω : Set (Euc (Fin n))))
    (hGμ : G_η.variation ≤ μ) :
    IsCauchyFlux (Ω : Set (Euc (Fin n))) (-divMeasure (Ω : Set (Euc (Fin n))) G_η) μ
      (cauchyEntropyFlux Ω G_η) :=
  isCauchyFlux_normalTraceCauchyFlux Ω hG hμ_conc hGμ

/-- For any open set $U \Subset \Omega$ with $\Omega$ open, there exists an intermediate open set
$W$ with $U \Subset W \Subset \Omega$. -/
theorem exists_intermediate_isCompactlyContained {n : ℕ} {U Ω : Set (Euc (Fin n))}
    (hΩ : IsOpen Ω) (hUΩ : IsCompactlyContained U Ω) :
    ∃ W : Opens (Euc (Fin n)), IsCompactlyContained U (W : Set (Euc (Fin n))) ∧
      IsCompactlyContained (W : Set (Euc (Fin n))) Ω := by
  obtain ⟨δ₀, hδ₀, hsub₀⟩ := exists_pos_isCompactlyContained_exhaustionDomain hΩ hUΩ
  exact ⟨⟨exhaustionDomain Ω δ₀, isOpen_exhaustionDomain hΩ δ₀⟩,
    hsub₀ δ₀ hδ₀ le_rfl, isCompactlyContained_exhaustionDomain hΩ hδ₀⟩

/-- Localization of normal-trace measure representation to nested open domains: for open
$W_0 \subseteq W_1$, $\mathbf{F} \in \mathcal{DM}^{\mathrm{ext}}(W_1)$, and open
$U \Subset W_0$, a signed Radon measure $\nu$ represents the normal trace of
$\mathbf{F} \mathbin{\llcorner} W_0$ on $\partial U$ in $W_0$ if and only if it represents the
normal trace of $\mathbf{F}$ on $\partial U$ in $W_1$. -/
theorem hasNormalTraceMeasure_restrict_open_iff {n : ℕ} {W₀ W₁ : Set (Euc (Fin n))}
    (hW₀ : IsOpen W₀) (hW₁ : IsOpen W₁) (hsub : W₀ ⊆ W₁) {F : VecM n}
    (hF : IsExtendedDivMeasure W₁ F) {U : Set (Euc (Fin n))} (hU : IsOpen U)
    (hUW₀ : IsCompactlyContained U W₀) {ν : SignM n} :
    HasNormalTraceMeasure W₀ (F.restrict W₀) U ν ↔ HasNormalTraceMeasure W₁ F U ν := by
  have hFW₀ : IsExtendedDivMeasure W₀ (F.restrict W₀) := hF.restrict_open hW₀ hsub
  have hUW₁ : IsCompactlyContained U W₁ := hUW₀.mono_right hsub
  have hnt_eq (φ : Euc (Fin n) → ℝ) :
      normalTraceC1 W₀ (F.restrict W₀) U φ = normalTraceC1 W₁ F U φ := by
    rw [normalTraceC1_eq_restrict W₀ (F.restrict W₀) hU.measurableSet φ,
      normalTraceC1_eq_restrict W₁ F hU.measurableSet φ,
      VectorMeasure.restrict_restrict F hU.measurableSet hW₀.measurableSet,
      inter_eq_left.mpr hUW₀.subset,
      divMeasure_restrict_open hW₁ hW₀ hsub hF,
      VectorMeasure.restrict_restrict _ hU.measurableSet hW₀.measurableSet,
      inter_eq_left.mpr hUW₀.subset]
  constructor
  · intro hν
    obtain ⟨hν_conc, hν_eq⟩ := hasNormalTraceMeasure_iff.mp hν
    have hfr_conc := isConcentratedOn_frontier_of_hasNormalTraceMeasure ⟨W₀, hW₀⟩ hFW₀
      hU.measurableSet hUW₀ hν
    refine hasNormalTraceMeasure_iff.mpr ⟨hν_conc.mono hsub, fun φ hφ hcφ _ ↦ ?_⟩
    obtain ⟨χ, hχ1, _⟩ := TestFunction.exists_eventually_eq_one (Ω := ⟨W₀, hW₀⟩) (n := ⊤)
      hUW₀.isCompact_closure hUW₀.closure_subset
    let ψ : Euc (Fin n) → ℝ := fun x ↦ χ x * φ x
    have hψ_cd : ContDiff ℝ 1 ψ := (χ.contDiff.of_le (by simp)).mul hφ
    have hψ_hc : HasCompactSupport ψ := χ.hasCompactSupport.mul_right
    have hψ_supp : tsupport ψ ⊆ W₀ := tsupport_mul_subset_left.trans χ.tsupport_subset
    have hnbhd : closure U ⊆ interior {x | (χ : Euc (Fin n) → ℝ) x = 1} :=
      subset_interior_iff_mem_nhdsSet.mpr hχ1
    have heq_f : U.indicator ψ = U.indicator φ := by
      ext x
      by_cases hx : x ∈ U
      · have h1 : (χ : Euc (Fin n) → ℝ) x = 1 :=
          interior_subset (hnbhd (subset_closure hx))
        simp [hx, ψ, h1]
      · simp [hx]
    have heq_g : U.indicator (gradient ψ) = U.indicator (gradient φ) := by
      ext x
      by_cases hx : x ∈ U
      · have hev : ψ =ᶠ[𝓝 x] φ :=
          Filter.eventually_of_mem (isOpen_interior.mem_nhds (hnbhd (subset_closure hx)))
            fun y hy ↦ by dsimp [ψ]; rw [interior_subset hy, one_mul]
        simp [hx, hev.gradient_eq]
      · simp [hx]
    have hnt_ψ : normalTraceC1 W₁ F U φ = normalTraceC1 W₀ (F.restrict W₀) U ψ := by
      rw [hnt_eq ψ, normalTraceC1_def, normalTraceC1_def, heq_f, heq_g]
    have hint_ψ : ∫ᵛ x, ψ x ∂[mulRR; ν] = ∫ᵛ x, φ x ∂[mulRR; ν] := by
      refine VectorMeasure.integral_congr_ae ?_
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp (isConcentratedOn_iff.mp hfr_conc)]
        with x hx
      have h1 : (χ : Euc (Fin n) → ℝ) x = 1 :=
        interior_subset (hnbhd (frontier_subset_closure (not_not.mp hx)))
      simp [ψ, h1]
    rw [hnt_ψ, hν_eq ψ hψ_cd hψ_hc hψ_supp, hint_ψ]
  · intro hν
    obtain ⟨_, hν_eq⟩ := hasNormalTraceMeasure_iff.mp hν
    have hfr_conc := isConcentratedOn_frontier_of_hasNormalTraceMeasure ⟨W₁, hW₁⟩ hF
      hU.measurableSet hUW₁ hν
    refine hasNormalTraceMeasure_iff.mpr
      ⟨hfr_conc.mono (frontier_subset_closure.trans hUW₀.closure_subset), fun φ hφ hcφ hsφ ↦ ?_⟩
    rw [hnt_eq φ]
    exact hν_eq φ hφ hcφ (hsφ.trans hsub)

/-- Restriction invariance of `normalTraceCauchyFlux`: for open $W_0 \subseteq W_1$,
$\mathbf{F} \in \mathcal{DM}^{\mathrm{ext}}(W_1)$, and open $U \Subset W_0$,
`normalTraceCauchyFlux W₀ (F.restrict W₀) U S = normalTraceCauchyFlux W₁ F U S`. -/
theorem normalTraceCauchyFlux_restrict_open_eq {n : ℕ} {W₀ W₁ : Opens (Euc (Fin n))}
    (hsub : (W₀ : Set (Euc (Fin n))) ⊆ W₁) {F : VecM n}
    (hF : IsExtendedDivMeasure (W₁ : Set (Euc (Fin n))) F) {U : Set (Euc (Fin n))}
    (hU : IsOpen U) (hUW₀ : IsCompactlyContained U (W₀ : Set (Euc (Fin n))))
    {S : Set (Euc (Fin n))} :
    normalTraceCauchyFlux W₀ (F.restrict (W₀ : Set (Euc (Fin n)))) U S =
      normalTraceCauchyFlux W₁ F U S := by
  classical
  have hFW₀ :
      IsExtendedDivMeasure (W₀ : Set (Euc (Fin n))) (F.restrict (W₀ : Set (Euc (Fin n)))) :=
    hF.restrict_open W₀.isOpen hsub
  rw [normalTraceCauchyFlux_def, normalTraceCauchyFlux_def]
  have hiff :
      (∃ ν : SignM n,
        HasNormalTraceMeasure (W₀ : Set (Euc (Fin n))) (F.restrict (W₀ : Set (Euc (Fin n)))) U ν) ↔
      (∃ ν : SignM n, HasNormalTraceMeasure (W₁ : Set (Euc (Fin n))) F U ν) :=
    exists_congr fun _ ↦
      hasNormalTraceMeasure_restrict_open_iff W₀.isOpen W₁.isOpen hsub hF hU hUW₀
  by_cases h₀ : ∃ ν : SignM n,
      HasNormalTraceMeasure (W₀ : Set (Euc (Fin n))) (F.restrict (W₀ : Set (Euc (Fin n)))) U ν
  · have h₁ : ∃ ν : SignM n, HasNormalTraceMeasure (W₁ : Set (Euc (Fin n))) F U ν := hiff.mp h₀
    rw [dite_eq_left h₀, dite_eq_left h₁]
    have hν₀ : HasNormalTraceMeasure (W₁ : Set (Euc (Fin n))) F U h₀.choose :=
      (hasNormalTraceMeasure_restrict_open_iff W₀.isOpen W₁.isOpen hsub hF hU hUW₀).mp
        h₀.choose_spec
    exact congrArg (fun τ : SignM n ↦ τ S) (hν₀.unique W₁.isOpen h₁.choose_spec)
  · have h₁ : ¬ ∃ ν : SignM n, HasNormalTraceMeasure (W₁ : Set (Euc (Fin n))) F U ν :=
      fun h ↦ h₀ (hiff.mpr h)
    rw [dite_eq_right h₀, dite_eq_right h₁]
    split_ifs with hS
    · subst hS
      rw [normalTraceW1Infty_w1pTopOne W₀ hFW₀ U, normalTraceW1Infty_w1pTopOne W₁ hF U,
        divMeasure_restrict_open W₁.isOpen W₀.isOpen hsub hF,
        VectorMeasure.restrict_apply _ W₀.isOpen.measurableSet hU.measurableSet,
        inter_eq_left.mpr hUW₀.subset]
    · rfl

/-- Compatibility of `cauchyEntropyFlux` under restriction to nested open domains
$W_0 \subseteq W_1$ for open $U \Subset W_0$. -/
theorem cauchyEntropyFlux_restrict_open_eq {n : ℕ} {W₀ W₁ : Opens (Euc (Fin n))}
    (hsub : (W₀ : Set (Euc (Fin n))) ⊆ W₁) {F : VecM n}
    (hF : IsExtendedDivMeasure (W₁ : Set (Euc (Fin n))) F) {U : Set (Euc (Fin n))}
    (hU : IsOpen U) (hUW₀ : IsCompactlyContained U (W₀ : Set (Euc (Fin n))))
    {S : Set (Euc (Fin n))} :
    cauchyEntropyFlux W₀ (F.restrict (W₀ : Set (Euc (Fin n)))) U S =
      cauchyEntropyFlux W₁ F U S :=
  normalTraceCauchyFlux_restrict_open_eq hsub hF hU hUW₀

/-- Compatibility of `cauchyFluxMeasure` of `cauchyEntropyFlux` under restriction to nested open
domains $W_0 \subseteq W_1$ for open $U \Subset W_0$. -/
theorem cauchyFluxMeasure_cauchyEntropyFlux_restrict_open_eq {n : ℕ}
    {W₀ W₁ : Opens (Euc (Fin n))} (hsub : (W₀ : Set (Euc (Fin n))) ⊆ W₁) {F : VecM n}
    (hF : IsExtendedDivMeasure (W₁ : Set (Euc (Fin n))) F) {U : Set (Euc (Fin n))}
    (hU : IsOpen U) (hUW₀ : IsCompactlyContained U (W₀ : Set (Euc (Fin n)))) :
    cauchyFluxMeasure (W₀ : Set (Euc (Fin n)))
        (cauchyEntropyFlux W₀ (F.restrict (W₀ : Set (Euc (Fin n))))) U =
      cauchyFluxMeasure (W₁ : Set (Euc (Fin n))) (cauchyEntropyFlux W₁ F) U := by
  classical
  have hflux_eq : ∀ S : Set (Euc (Fin n)),
      cauchyEntropyFlux W₀ (F.restrict (W₀ : Set (Euc (Fin n)))) U S =
        cauchyEntropyFlux W₁ F U S :=
    fun S ↦ cauchyEntropyFlux_restrict_open_eq hsub hF hU hUW₀
  rw [cauchyFluxMeasure_def, cauchyFluxMeasure_def]
  have hiff :
      (IsOpen (W₀ : Set (Euc (Fin n))) ∧ U ⊆ (W₀ : Set (Euc (Fin n))) ∧
        ∃ τ : SignM n, IsConcentratedOn τ (frontier U) ∧
          ∀ S, MeasurableSet S → S ⊆ frontier U →
            τ S = cauchyEntropyFlux W₀ (F.restrict (W₀ : Set (Euc (Fin n)))) U S) ↔
      (IsOpen (W₁ : Set (Euc (Fin n))) ∧ U ⊆ (W₁ : Set (Euc (Fin n))) ∧
        ∃ τ : SignM n, IsConcentratedOn τ (frontier U) ∧
          ∀ S, MeasurableSet S → S ⊆ frontier U → τ S = cauchyEntropyFlux W₁ F U S) := by
    simp only [W₀.isOpen, W₁.isOpen, hUW₀.subset, hUW₀.subset.trans hsub, true_and, hflux_eq]
  by_cases h₀ : IsOpen (W₀ : Set (Euc (Fin n))) ∧ U ⊆ (W₀ : Set (Euc (Fin n))) ∧
      ∃ τ : SignM n, IsConcentratedOn τ (frontier U) ∧
        ∀ S, MeasurableSet S → S ⊆ frontier U →
          τ S = cauchyEntropyFlux W₀ (F.restrict (W₀ : Set (Euc (Fin n)))) U S
  · have h₁ : IsOpen (W₁ : Set (Euc (Fin n))) ∧ U ⊆ (W₁ : Set (Euc (Fin n))) ∧
        ∃ τ : SignM n, IsConcentratedOn τ (frontier U) ∧
          ∀ S, MeasurableSet S → S ⊆ frontier U → τ S = cauchyEntropyFlux W₁ F U S :=
      hiff.mp h₀
    rw [dite_eq_left h₀, dite_eq_left h₁]
    ext B hB
    have hfr : MeasurableSet (frontier U) := isClosed_frontier.measurableSet
    have hsp (τ : SignM n) (hτ_conc : IsConcentratedOn τ (frontier U)) :
        τ B = τ (B ∩ frontier U) := by
      have h0 : τ (B \ frontier U) = 0 := signedMeasure_zero_of_var_zero_cons
        (measure_mono_null (fun _ hx ↦ hx.2) (isConcentratedOn_iff.mp hτ_conc))
      have hu := τ.of_union (disjoint_sdiff_self_right.mono_left inter_subset_right)
        (hB.inter hfr) (hB.diff hfr)
      rw [inter_union_sdiff, h0, add_zero] at hu
      exact hu
    rw [hsp _ h₀.2.2.choose_spec.1, hsp _ h₁.2.2.choose_spec.1,
      h₀.2.2.choose_spec.2 _ (hB.inter hfr) inter_subset_right,
      h₁.2.2.choose_spec.2 _ (hB.inter hfr) inter_subset_right,
      hflux_eq (B ∩ frontier U)]
  · have h₁ : ¬ (IsOpen (W₁ : Set (Euc (Fin n))) ∧ U ⊆ (W₁ : Set (Euc (Fin n))) ∧
        ∃ τ : SignM n, IsConcentratedOn τ (frontier U) ∧
          ∀ S, MeasurableSet S → S ⊆ frontier U → τ S = cauchyEntropyFlux W₁ F U S) :=
      fun h ↦ h₀ (hiff.mpr h)
    rw [dite_eq_right h₀, dite_eq_right h₁]

/-- Local Cauchy flux property on any open $W \Subset \Omega$ under the Lax entropy inequality
(`main.tex` lines 5098–5116): restricting $G_\eta$ to $W$ yields a Cauchy flux on $W$ with
nonnegative entropy dissipation source $\sigma_{\eta, W} = -\mathrm{div}_W(G_\eta
\mathbin{\llcorner} W)$ and any finite dominating measure $\mu \ge |G_\eta \mathbin{\llcorner} W|$
concentrated on $W$. -/
theorem isCauchyFlux_cauchyEntropyFlux_on_compactlyContained {n : ℕ} {Ω W : Set (Euc (Fin n))}
    {G_η : VecM n} (hlax : IsNonpositiveDivDist Ω G_η)
    (hW : IsOpen W) (hWΩ : IsCompactlyContained W Ω) {μ : Measure (Euc (Fin n))}
    [IsFiniteMeasure μ] (hμ_conc : IsMeasureConcentratedOn μ W)
    (hGWμ : (G_η.restrict W).variation ≤ μ) :
    IsCauchyFlux W (-divMeasure W (G_η.restrict W)) μ
      (cauchyEntropyFlux ⟨W, hW⟩ (G_η.restrict W)) :=
  isCauchyFlux_cauchyEntropyFlux ⟨W, hW⟩
    (existsUnique_entropyDissipationMeasure_on_compactlyContained hlax hW hWΩ).1 hμ_conc hGWμ

/-- Independence of `cauchyEntropyFlux` from the choice of intermediate open domain
$U \Subset W \Subset \Omega$ under the Lax entropy inequality (`main.tex` lines 5098–5116). -/
theorem cauchyEntropyFlux_restrict_eq_of_isNonpositiveDivDist {n : ℕ}
    {Ω : Set (Euc (Fin n))} {G_η : VecM n} (hlax : IsNonpositiveDivDist Ω G_η)
    {U : Set (Euc (Fin n))} (hU : IsOpen U) {W₁ W₂ : Opens (Euc (Fin n))}
    (hUW₁ : IsCompactlyContained U (W₁ : Set (Euc (Fin n))))
    (hW₁Ω : IsCompactlyContained (W₁ : Set (Euc (Fin n))) Ω)
    (hUW₂ : IsCompactlyContained U (W₂ : Set (Euc (Fin n))))
    (hW₂Ω : IsCompactlyContained (W₂ : Set (Euc (Fin n))) Ω) {S : Set (Euc (Fin n))} :
    cauchyEntropyFlux W₁ (G_η.restrict (W₁ : Set (Euc (Fin n)))) U S =
      cauchyEntropyFlux W₂ (G_η.restrict (W₂ : Set (Euc (Fin n)))) U S := by
  let W₀ : Opens (Euc (Fin n)) :=
    ⟨(W₁ : Set (Euc (Fin n))) ∩ (W₂ : Set (Euc (Fin n))), W₁.isOpen.inter W₂.isOpen⟩
  have hUW₀ : IsCompactlyContained U (W₀ : Set (Euc (Fin n))) :=
    isCompactlyContained_iff.mpr
      ⟨hUW₁.isCompact_closure, subset_inter hUW₁.closure_subset hUW₂.closure_subset⟩
  have hGW₁ := (existsUnique_entropyDissipationMeasure_on_compactlyContained hlax W₁.isOpen hW₁Ω).1
  have hGW₂ := (existsUnique_entropyDissipationMeasure_on_compactlyContained hlax W₂.isOpen hW₂Ω).1
  have hres₁ :
      (G_η.restrict (W₁ : Set (Euc (Fin n)))).restrict (W₀ : Set (Euc (Fin n))) =
        G_η.restrict (W₀ : Set (Euc (Fin n))) := by
    rw [VectorMeasure.restrict_restrict G_η W₀.isOpen.measurableSet W₁.isOpen.measurableSet]
    dsimp only [W₀]
    rw [Opens.coe_mk, inter_eq_left.mpr inter_subset_left]
  have hres₂ :
      (G_η.restrict (W₂ : Set (Euc (Fin n)))).restrict (W₀ : Set (Euc (Fin n))) =
        G_η.restrict (W₀ : Set (Euc (Fin n))) := by
    rw [VectorMeasure.restrict_restrict G_η W₀.isOpen.measurableSet W₂.isOpen.measurableSet]
    dsimp only [W₀]
    rw [Opens.coe_mk, inter_eq_left.mpr inter_subset_right]
  calc
    cauchyEntropyFlux W₁ (G_η.restrict (W₁ : Set (Euc (Fin n)))) U S
      = cauchyEntropyFlux W₀
          ((G_η.restrict (W₁ : Set (Euc (Fin n)))).restrict (W₀ : Set (Euc (Fin n)))) U S :=
        (cauchyEntropyFlux_restrict_open_eq inter_subset_left hGW₁ hU hUW₀).symm
    _ = cauchyEntropyFlux W₀
          ((G_η.restrict (W₂ : Set (Euc (Fin n)))).restrict (W₀ : Set (Euc (Fin n)))) U S := by
        rw [hres₁, hres₂]
    _ = cauchyEntropyFlux W₂ (G_η.restrict (W₂ : Set (Euc (Fin n)))) U S :=
        cauchyEntropyFlux_restrict_open_eq inter_subset_right hGW₂ hU hUW₀

/-- Independence of `cauchyFluxMeasure (cauchyEntropyFlux ...)` from the choice of intermediate
open domain $U \Subset W \Subset \Omega$ under the Lax entropy inequality. -/
theorem cauchyFluxMeasure_cauchyEntropyFlux_restrict_eq_of_isNonpositiveDivDist {n : ℕ}
    {Ω : Set (Euc (Fin n))} {G_η : VecM n} (hlax : IsNonpositiveDivDist Ω G_η)
    {U : Set (Euc (Fin n))} (hU : IsOpen U) {W₁ W₂ : Opens (Euc (Fin n))}
    (hUW₁ : IsCompactlyContained U (W₁ : Set (Euc (Fin n))))
    (hW₁Ω : IsCompactlyContained (W₁ : Set (Euc (Fin n))) Ω)
    (hUW₂ : IsCompactlyContained U (W₂ : Set (Euc (Fin n))))
    (hW₂Ω : IsCompactlyContained (W₂ : Set (Euc (Fin n))) Ω) :
    cauchyFluxMeasure (W₁ : Set (Euc (Fin n)))
        (cauchyEntropyFlux W₁ (G_η.restrict (W₁ : Set (Euc (Fin n))))) U =
      cauchyFluxMeasure (W₂ : Set (Euc (Fin n)))
        (cauchyEntropyFlux W₂ (G_η.restrict (W₂ : Set (Euc (Fin n))))) U := by
  let W₀ : Opens (Euc (Fin n)) :=
    ⟨(W₁ : Set (Euc (Fin n))) ∩ (W₂ : Set (Euc (Fin n))), W₁.isOpen.inter W₂.isOpen⟩
  have hUW₀ : IsCompactlyContained U (W₀ : Set (Euc (Fin n))) :=
    isCompactlyContained_iff.mpr
      ⟨hUW₁.isCompact_closure, subset_inter hUW₁.closure_subset hUW₂.closure_subset⟩
  have hGW₁ := (existsUnique_entropyDissipationMeasure_on_compactlyContained hlax W₁.isOpen hW₁Ω).1
  have hGW₂ := (existsUnique_entropyDissipationMeasure_on_compactlyContained hlax W₂.isOpen hW₂Ω).1
  have hres₁ :
      (G_η.restrict (W₁ : Set (Euc (Fin n)))).restrict (W₀ : Set (Euc (Fin n))) =
        G_η.restrict (W₀ : Set (Euc (Fin n))) := by
    rw [VectorMeasure.restrict_restrict G_η W₀.isOpen.measurableSet W₁.isOpen.measurableSet]
    dsimp only [W₀]
    rw [Opens.coe_mk, inter_eq_left.mpr inter_subset_left]
  have hres₂ :
      (G_η.restrict (W₂ : Set (Euc (Fin n)))).restrict (W₀ : Set (Euc (Fin n))) =
        G_η.restrict (W₀ : Set (Euc (Fin n))) := by
    rw [VectorMeasure.restrict_restrict G_η W₀.isOpen.measurableSet W₂.isOpen.measurableSet]
    dsimp only [W₀]
    rw [Opens.coe_mk, inter_eq_left.mpr inter_subset_right]
  calc
    cauchyFluxMeasure (W₁ : Set (Euc (Fin n)))
        (cauchyEntropyFlux W₁ (G_η.restrict (W₁ : Set (Euc (Fin n))))) U
      = cauchyFluxMeasure (W₀ : Set (Euc (Fin n)))
          (cauchyEntropyFlux W₀
            ((G_η.restrict (W₁ : Set (Euc (Fin n)))).restrict (W₀ : Set (Euc (Fin n))))) U :=
        (cauchyFluxMeasure_cauchyEntropyFlux_restrict_open_eq inter_subset_left hGW₁ hU hUW₀).symm
    _ = cauchyFluxMeasure (W₀ : Set (Euc (Fin n)))
          (cauchyEntropyFlux W₀
            ((G_η.restrict (W₂ : Set (Euc (Fin n)))).restrict (W₀ : Set (Euc (Fin n))))) U := by
        rw [hres₁, hres₂]
    _ = cauchyFluxMeasure (W₂ : Set (Euc (Fin n)))
          (cauchyEntropyFlux W₂ (G_η.restrict (W₂ : Set (Euc (Fin n))))) U :=
        cauchyFluxMeasure_cauchyEntropyFlux_restrict_open_eq inter_subset_right hGW₂ hU hUW₀

/-- Independence of the local entropy dissipation $\sigma_{\eta, W}(U) =
(-\mathrm{div}_W(G_\eta \mathbin{\llcorner} W))(U)$ from the choice of intermediate open domain
$U \Subset W \Subset \Omega$ under the Lax entropy inequality. -/
theorem entropyDissipation_restrict_eq_of_isNonpositiveDivDist {n : ℕ}
    {Ω : Set (Euc (Fin n))} {G_η : VecM n} (hlax : IsNonpositiveDivDist Ω G_η)
    {U : Set (Euc (Fin n))} (hU : IsOpen U) {W₁ W₂ : Opens (Euc (Fin n))}
    (hUW₁ : IsCompactlyContained U (W₁ : Set (Euc (Fin n))))
    (hW₁Ω : IsCompactlyContained (W₁ : Set (Euc (Fin n))) Ω)
    (hUW₂ : IsCompactlyContained U (W₂ : Set (Euc (Fin n))))
    (hW₂Ω : IsCompactlyContained (W₂ : Set (Euc (Fin n))) Ω) :
    (-divMeasure (W₁ : Set (Euc (Fin n))) (G_η.restrict (W₁ : Set (Euc (Fin n))))) U =
      (-divMeasure (W₂ : Set (Euc (Fin n))) (G_η.restrict (W₂ : Set (Euc (Fin n))))) U := by
  let W₀ : Opens (Euc (Fin n)) :=
    ⟨(W₁ : Set (Euc (Fin n))) ∩ (W₂ : Set (Euc (Fin n))), W₁.isOpen.inter W₂.isOpen⟩
  have hUW₀ : U ⊆ (W₀ : Set (Euc (Fin n))) := subset_inter hUW₁.subset hUW₂.subset
  have hGW₁ := (existsUnique_entropyDissipationMeasure_on_compactlyContained hlax W₁.isOpen hW₁Ω).1
  have hGW₂ := (existsUnique_entropyDissipationMeasure_on_compactlyContained hlax W₂.isOpen hW₂Ω).1
  have hdiv₁ : divMeasure (W₀ : Set (Euc (Fin n))) (G_η.restrict (W₀ : Set (Euc (Fin n)))) =
      (divMeasure (W₁ : Set (Euc (Fin n))) (G_η.restrict (W₁ : Set (Euc (Fin n))))).restrict
        (W₀ : Set (Euc (Fin n))) := by
    have hres :=
      VectorMeasure.restrict_restrict G_η W₀.isOpen.measurableSet W₁.isOpen.measurableSet
    have hinter : (W₀ : Set (Euc (Fin n))) ∩ (W₁ : Set (Euc (Fin n))) =
        (W₀ : Set (Euc (Fin n))) := inter_eq_left.mpr inter_subset_left
    rw [hinter] at hres
    rw [← hres]
    exact divMeasure_restrict_open W₁.isOpen W₀.isOpen inter_subset_left hGW₁
  have hdiv₂ : divMeasure (W₀ : Set (Euc (Fin n))) (G_η.restrict (W₀ : Set (Euc (Fin n)))) =
      (divMeasure (W₂ : Set (Euc (Fin n))) (G_η.restrict (W₂ : Set (Euc (Fin n))))).restrict
        (W₀ : Set (Euc (Fin n))) := by
    have hres :=
      VectorMeasure.restrict_restrict G_η W₀.isOpen.measurableSet W₂.isOpen.measurableSet
    have hinter : (W₀ : Set (Euc (Fin n))) ∩ (W₂ : Set (Euc (Fin n))) =
        (W₀ : Set (Euc (Fin n))) := inter_eq_left.mpr inter_subset_right
    rw [hinter] at hres
    rw [← hres]
    exact divMeasure_restrict_open W₂.isOpen W₀.isOpen inter_subset_right hGW₂
  have heval := congrArg (fun τ : SignM n ↦ τ U) (hdiv₁.symm.trans hdiv₂)
  rw [VectorMeasure.restrict_apply _ W₀.isOpen.measurableSet hU.measurableSet,
    VectorMeasure.restrict_apply _ W₀.isOpen.measurableSet hU.measurableSet,
    inter_eq_left.mpr hUW₀] at heval
  simp only [_root_.neg_apply, heval]

/-- Global form of Theorem 12.4 when $G_\eta \in \mathcal{DM}^{\mathrm{ext}}(\Omega)$ globally. -/
theorem entropy_balance_law_of_isExtendedDivMeasure {n : ℕ} (Ω : Opens (Euc (Fin n)))
    {G_η : VecM n} (hlax : IsNonpositiveDivDist (Ω : Set (Euc (Fin n))) G_η)
    (hG : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) G_η)
    {U : Set (Euc (Fin n))} (hU : IsOpen U)
    (hUΩ : IsCompactlyContained U (Ω : Set (Euc (Fin n)))) :
    cauchyEntropyFlux Ω G_η U (frontier U) = (-divMeasure (Ω : Set (Euc (Fin n))) G_η) U ∧
    0 ≤ cauchyEntropyFlux Ω G_η U (frontier U) := by
  have hbal : cauchyEntropyFlux Ω G_η U (frontier U) =
      (-divMeasure (Ω : Set (Euc (Fin n))) G_η) U := by
    rw [cauchyEntropyFlux, _root_.neg_apply]
    exact normalTraceCauchyFlux_frontier Ω hG hU hUΩ
  exact ⟨hbal, hbal ▸ entropyDissipation_nonneg_of_isExtendedDivMeasure hlax hG hU.measurableSet⟩

/-- **Local $\mathcal{DM}^{\mathrm{ext}}_{\mathrm{loc}}(\Omega)$ Entropy Balance Law** (`main.tex`
lines 5087–5132, Eq. 12.15 & Theorem 12.4): if $G_\eta$ satisfies the Lax entropy inequality (12.14)
on open $\Omega$, then for every open set $U \Subset \Omega$ there exists an intermediate open set
$W$ with $U \Subset W \Subset \Omega$ and $G_\eta \mathbin{\llcorner} W \in
\mathcal{DM}^{\mathrm{ext}}(W)$, and for every such intermediate $W$, the nonnegative entropy
dissipation $\sigma_{\eta, W} = -\mathrm{div}_W(G_\eta \mathbin{\llcorner} W) \ge 0$ in $U$ is
balanced by the Cauchy entropy flux through $\partial U$:
$\mathcal{F}_{W, U}^\eta(\partial U) = \sigma_{\eta, W}(U) \ge 0$. -/
theorem entropy_balance_law_of_isNonpositiveDivDist {n : ℕ} {Ω : Set (Euc (Fin n))}
    {G_η : VecM n} (hlax : IsNonpositiveDivDist Ω G_η)
    {U : Set (Euc (Fin n))} (hU : IsOpen U) (hUΩ : IsCompactlyContained U Ω) :
    (∃ W : Opens (Euc (Fin n)), IsCompactlyContained U (W : Set (Euc (Fin n))) ∧
      IsCompactlyContained (W : Set (Euc (Fin n))) Ω ∧
      IsExtendedDivMeasure (W : Set (Euc (Fin n))) (G_η.restrict (W : Set (Euc (Fin n))))) ∧
    ∀ W : Opens (Euc (Fin n)),
      IsCompactlyContained U (W : Set (Euc (Fin n))) →
      IsCompactlyContained (W : Set (Euc (Fin n))) Ω →
      let G_W := G_η.restrict (W : Set (Euc (Fin n)))
      let σ_W := -divMeasure (W : Set (Euc (Fin n))) G_W
      IsExtendedDivMeasure (W : Set (Euc (Fin n))) G_W ∧
      (∀ B, MeasurableSet B → 0 ≤ σ_W B) ∧
      cauchyEntropyFlux W G_W U (frontier U) = σ_W U ∧
      0 ≤ cauchyEntropyFlux W G_W U (frontier U) := by
  refine ⟨?_, fun W hUW hWΩ ↦ ?_⟩
  · obtain ⟨W, hUW, hWΩ⟩ := exists_intermediate_isCompactlyContained hlax.1 hUΩ
    exact ⟨W, hUW, hWΩ,
      (existsUnique_entropyDissipationMeasure_on_compactlyContained hlax W.isOpen hWΩ).1⟩
  · obtain ⟨hGW, σ_W, ⟨_, rfl, hσ_nn, _⟩, _⟩ :=
      existsUnique_entropyDissipationMeasure_on_compactlyContained hlax W.isOpen hWΩ
    have hbal : cauchyEntropyFlux W (G_η.restrict (W : Set (Euc (Fin n)))) U (frontier U) =
        (-divMeasure (W : Set (Euc (Fin n))) (G_η.restrict (W : Set (Euc (Fin n))))) U := by
      rw [cauchyEntropyFlux, _root_.neg_apply]
      exact normalTraceCauchyFlux_frontier W hGW hU hUW
    exact ⟨hGW, hσ_nn, hbal, hbal ▸ hσ_nn U hU.measurableSet⟩

/-- **Theorem 12.4 (Entropy Balance Laws, `\label{def:12-3}`, `main.tex` lines 5129–5132)**:
for any entropy solution $\mathbf{u}$ of $\partial_t \mathbf{u} + \mathrm{div}_x\,\mathbf{f}
(\mathbf{u}) = 0$ on open $\Omega \subseteq \mathbb{R}^{m+1}$ and any convex entropy pair
$(\eta, \mathbf{q})$ on $D$ with $(\eta(\mathbf{u}), \mathbf{q}(\mathbf{u}))$ integrable on
$\Omega$, the associated field $G_\eta = (\eta(\mathbf{u}), \mathbf{q}(\mathbf{u}))\,
\mathcal{L}^{m+1} \mathbin{\llcorner} \Omega$ belongs locally to
$\mathcal{DM}^{\mathrm{ext}}_{\mathrm{loc}}(\Omega)$: for every open set $U \Subset \Omega$, there
exists an intermediate open $W$ with $U \Subset W \Subset \Omega$ and
$G_\eta \mathbin{\llcorner} W \in \mathcal{DM}^{\mathrm{ext}}(W)$, and for every such $W$, the
nonnegative entropy dissipation $\sigma_{\eta, W} = -\mathrm{div}_W(G_\eta \mathbin{\llcorner} W)
\ge 0$ in $U$ is balanced by the Cauchy entropy flux through $\partial U$:
$\mathcal{F}_{W, U}^\eta(\partial U) = \sigma_{\eta, W}(U) \ge 0$. -/
theorem entropy_balance_law {Ω : Set (Euc (Fin (m + 1)))} {D : Set (Euc (Fin N))}
    {f : Fin m → Euc (Fin N) → Euc (Fin N)} {u : Euc (Fin (m + 1)) → Euc (Fin N)}
    (hsol : IsEntropySolution Ω D f u) {η : Euc (Fin N) → ℝ} {q : Euc (Fin N) → Euc (Fin m)}
    (hconv : IsConvexEntropyPair D f η q)
    (hint : Integrable (fun y ↦ spaceTimeVec (η (u y)) (q (u y))) (volume.restrict Ω))
    {U : Set (Euc (Fin (m + 1)))} (hU : IsOpen U) (hUΩ : IsCompactlyContained U Ω) :
    let G_η := entropySpaceTimeField Ω η q u
    (∃ W : Opens (Euc (Fin (m + 1))),
      IsCompactlyContained U (W : Set (Euc (Fin (m + 1)))) ∧
      IsCompactlyContained (W : Set (Euc (Fin (m + 1)))) Ω ∧
      IsExtendedDivMeasure (W : Set (Euc (Fin (m + 1))))
        (G_η.restrict (W : Set (Euc (Fin (m + 1)))))) ∧
    ∀ W : Opens (Euc (Fin (m + 1))),
      IsCompactlyContained U (W : Set (Euc (Fin (m + 1)))) →
      IsCompactlyContained (W : Set (Euc (Fin (m + 1)))) Ω →
      let G_W := G_η.restrict (W : Set (Euc (Fin (m + 1))))
      let σ_W := -divMeasure (W : Set (Euc (Fin (m + 1)))) G_W
      IsExtendedDivMeasure (W : Set (Euc (Fin (m + 1)))) G_W ∧
      (∀ B, MeasurableSet B → 0 ≤ σ_W B) ∧
      cauchyEntropyFlux W G_W U (frontier U) = σ_W U ∧
      0 ≤ cauchyEntropyFlux W G_W U (frontier U) :=
  entropy_balance_law_of_isNonpositiveDivDist (hsol.2.2.2.2 η q hconv hint) hU hUΩ

/-- **Quantitative Entropy Normal-Trace Jump Identity Across Discontinuity Surfaces (`main.tex`
lines 5145–5160, Theorem 12.5(ii))**: if $G_\eta \in \mathcal{DM}^{\mathrm{ext}}(\Omega)$ does not
concentrate on $\partial U$ (`G_η.variation (frontier U) = 0`) for $U \in \mathcal{O}_\mu$ with
$\overline{U}^{\mathrm{c}} \in \mathcal{O}_\mu$, then the sum of the interior normal-trace measure
on $\partial U$ and the exterior-domain normal-trace measure on $\partial \overline{U}^{\mathrm{c}}$
equals $-\sigma_\eta \mathbin{\llcorner} \partial U$ (where $\sigma_\eta = -\mathrm{div}\,G_\eta$);
in particular, whenever $\sigma_\eta$ has positive dissipation on $\partial U \cap B$, the interior
and exterior normal traces of $G_\eta$ have a strict jump across $\partial U \cap B$. -/
theorem entropy_normalTrace_jump_eq_neg_dissipation {n : ℕ} (Ω : Opens (Euc (Fin n)))
    {G_η : VecM n} (hG : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) G_η)
    {μ : Measure (Euc (Fin n))} [IsFiniteMeasure μ]
    (hμ_conc : IsMeasureConcentratedOn μ (Ω : Set (Euc (Fin n))))
    (hGμ : G_η.variation ≤ μ) {U : Set (Euc (Fin n))}
    (hU : U ∈ adaptedOpenClass (Ω : Set (Euc (Fin n))) μ)
    (hUc : (closure U)ᶜ ∈ globalAdaptedOpenClass (Ω : Set (Euc (Fin n))) μ)
    (hG_fr : G_η.variation (frontier U) = 0) :
    let ℱ_η := cauchyEntropyFlux Ω G_η
    let σ_η := -divMeasure (Ω : Set (Euc (Fin n))) G_η
    cauchyFluxMeasure (Ω : Set (Euc (Fin n))) ℱ_η U +
        complementCauchyFluxMeasure (Ω : Set (Euc (Fin n))) ℱ_η U =
      -σ_η.restrict (frontier U) ∧
    ∀ B, MeasurableSet B → 0 < σ_η (B ∩ frontier U) →
      cauchyFluxMeasure (Ω : Set (Euc (Fin n))) ℱ_η U B ≠
        -complementCauchyFluxMeasure (Ω : Set (Euc (Fin n))) ℱ_η U B := by
  intro ℱ_η σ_η
  have hCF : IsCauchyFlux (Ω : Set _) σ_η μ ℱ_η :=
    isCauchyFlux_cauchyEntropyFlux Ω hG hμ_conc hGμ
  obtain ⟨hU_open, hUΩ, _⟩ := mem_adaptedOpenClass.mp hU
  obtain ⟨δ₀, hδ₀, hsub₀⟩ := exists_pos_isCompactlyContained_exhaustionDomain Ω.isOpen hUΩ
  obtain ⟨δ, ⟨hδ_pos, hδ_lt⟩, hE_str, -⟩ := exists_mem_Ioo_of_ae_Ioi
    (ae_exhaustionDomain_mem_strongAdaptedOpenClass Ω.isOpen hμ_conc) le_rfl hδ₀
  let E := exhaustionDomain (Ω : Set (Euc (Fin n))) δ
  have hE_open : IsOpen E := isOpen_exhaustionDomain Ω.isOpen δ
  have hUE : IsCompactlyContained U E := hsub₀ δ hδ_pos hδ_lt.le
  let W := E \ closure U
  have hW_ad : W ∈ adaptedOpenClass (Ω : Set _) μ := by
    rw [show W = (closure U)ᶜ ∩ E by
        ext x; simp only [W, Set.mem_sdiff, mem_inter_iff, mem_compl_iff];
        exact and_comm,
      mem_adaptedOpenClass_iff_global]
    exact ⟨(isCompactlyContained_exhaustionDomain Ω.isOpen hδ_pos).mono_left inter_subset_right,
      inter_mem_globalAdaptedOpenClass hUc (mem_strongAdaptedOpenClass_iff_global.mp hE_str).2⟩
  have hE_ad : E ∈ adaptedOpenClass (Ω : Set _) μ :=
    strongAdaptedOpenClass_subset_adaptedOpenClass (Ω : Set _) μ hE_str
  have hnt_of_ad {V : Set (Euc (Fin n))} (hV : V ∈ adaptedOpenClass (Ω : Set _) μ) :
      HasNormalTraceMeasure (Ω : Set _) G_η V (cauchyFluxMeasure (Ω : Set _) ℱ_η V) := by
    obtain ⟨ν, hν, -⟩ := existsUnique_hasNormalTraceMeasure_of_mem_adaptedOpenClass Ω hG hGμ hV
    rwa [show ℱ_η = normalTraceCauchyFlux Ω G_η from rfl,
      cauchyFluxMeasure_normalTraceCauchyFlux Ω hG hμ_conc hGμ hV hν]
  have hτU := hnt_of_ad hU
  have hτW := hnt_of_ad hW_ad
  have hτE := hnt_of_ad hE_ad
  have hcomp_eq := (complementCauchyFluxMeasure_eq_restrict hCF hUΩ hUc hδ_pos hUE hE_str).1
  have hmeas_eq : cauchyFluxMeasure (Ω : Set _) ℱ_η U +
      complementCauchyFluxMeasure (Ω : Set _) ℱ_η U = -σ_η.restrict (frontier U) := by
    have hconc_lhs : IsConcentratedOn
        (cauchyFluxMeasure (Ω : Set _) ℱ_η U +
          complementCauchyFluxMeasure (Ω : Set _) ℱ_η U) E :=
      ((isConcentratedOn_cauchyFluxMeasure (Ω : Set _) ℱ_η U).mono
        (frontier_subset_closure.trans hUE.closure_subset)).add
        ((isConcentratedOn_complementCauchyFluxMeasure (Ω : Set _) ℱ_η U).mono
          (frontier_subset_closure.trans hUE.closure_subset))
    have hconc_rhs : IsConcentratedOn (-σ_η.restrict (frontier U)) E :=
      ((isConcentratedOn_restrict_self σ_η isClosed_frontier.measurableSet).mono
        (frontier_subset_closure.trans hUE.closure_subset)).neg
    refine signedMeasure_eq_of_isConcentratedOn_of_integral_smooth_eq hE_open
      hconc_lhs hconc_rhs fun φ hφ hcφ hsφ ↦ ?_
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
    have hsφ_Ω : tsupport φ ⊆ (Ω : Set _) :=
      hsφ.trans (exhaustionDomain_subset_self (Ω : Set (Euc (Fin n))) hδ_pos.le)
    have hint_E_zero : ∫ᵛ x, φ x ∂[mulRR; cauchyFluxMeasure (Ω : Set _) ℱ_η E] = 0 := by
      refine VectorMeasure.integral_eq_zero_of_ae ?_
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp
        (isConcentratedOn_iff.mp (isConcentratedOn_cauchyFluxMeasure (Ω : Set _) ℱ_η E))] with x hx
      have hxfr : x ∈ frontier E := not_not.mp hx
      exact image_eq_zero_of_notMem_tsupport fun hm ↦
        (hE_open.frontier_eq ▸ hxfr).2 (hsφ hm)
    have hE_part : E = U ∪ frontier U ∪ W := by
      ext x; simp only [W, mem_union, Set.mem_sdiff]
      constructor
      · intro hxE
        by_cases hxU : x ∈ U
        · exact Or.inl (Or.inl hxU)
        · by_cases hxcl : x ∈ closure U
          · exact Or.inl (Or.inr (by rw [hU_open.frontier_eq]; exact ⟨hxcl, hxU⟩))
          · exact Or.inr ⟨hxE, hxcl⟩
      · rintro ((hxU | hxfr) | hxW)
        · exact hUE.subset hxU
        · exact hUE.closure_subset (frontier_subset_closure hxfr)
        · exact hxW.1
    have hd_U_fr : Disjoint U (frontier U) :=
      disjoint_left.mpr fun x hxU hxfr ↦ (hU_open.frontier_eq ▸ hxfr).2 hxU
    have hd_Ufr_W : Disjoint (U ∪ frontier U) W :=
      disjoint_left.mpr fun x hx hxW ↦ hxW.2
        (hx.elim (fun h ↦ subset_closure h) (fun h ↦ frontier_subset_closure h))
    have hnt_disj {A B : Set (Euc (Fin n))} (hA : MeasurableSet A) (hB : MeasurableSet B)
        (hd : Disjoint A B) :
        normalTraceC1 (Ω : Set _) G_η (A ∪ B) φ =
          normalTraceC1 (Ω : Set _) G_η A φ + normalTraceC1 (Ω : Set _) G_η B φ := by
      have hind_g : (A ∪ B).indicator (gradient φ) =
          A.indicator (gradient φ) + B.indicator (gradient φ) :=
        indicator_union_of_disjoint hd (gradient φ)
      have hind_p : (A ∪ B).indicator φ = A.indicator φ + B.indicator φ :=
        indicator_union_of_disjoint hd φ
      have hg_int := integrable_grad_vecM_cons G_η hφ1 hcφ
      have hp_int : (divMeasure (Ω : Set _) G_η).Integrable φ :=
        hφ.continuous.integrable_of_hasCompactSupport hcφ
      rw [normalTraceC1_def, normalTraceC1_def, normalTraceC1_def, hind_g, hind_p,
        VectorMeasure.integral_add (hg_int.indicator hA) (hg_int.indicator hB),
        VectorMeasure.integral_add (hp_int.indicator hA) (hp_int.indicator hB)]
      ring
    have hnt_fr : normalTraceC1 (Ω : Set _) G_η (frontier U) φ =
        ∫ᵛ x, φ x ∂[mulRR; σ_η.restrict (frontier U)] := by
      have hg0 : ∫ᵛ x, (frontier U).indicator (gradient φ) x ∂[innerSL ℝ; G_η] = 0 := by
        refine VectorMeasure.integral_eq_zero_of_ae ?_
        filter_upwards [measure_eq_zero_iff_ae_notMem.mp hG_fr] with x hx
        exact indicator_of_notMem hx (gradient φ)
      rw [normalTraceC1_def, hg0, VectorMeasure.integral_indicator isClosed_frontier.measurableSet]
      have hdiv_neg : (divMeasure (Ω : Set _) G_η).restrict (frontier U) =
          -σ_η.restrict (frontier U) := by
        ext S hS
        simp only [σ_η, VectorMeasure.restrict_apply _ isClosed_frontier.measurableSet hS,
          _root_.neg_apply, neg_neg]
      rw [hdiv_neg, VectorMeasure.integral_neg_vectorMeasure]
      ring
    have hnt_sum : normalTraceC1 (Ω : Set _) G_η E φ =
        normalTraceC1 (Ω : Set _) G_η U φ +
        ∫ᵛ x, φ x ∂[mulRR; σ_η.restrict (frontier U)] +
        normalTraceC1 (Ω : Set _) G_η W φ := by
      conv_lhs => rw [hE_part]
      rw [hnt_disj (hU_open.measurableSet.union isClosed_frontier.measurableSet)
          (hE_open.sdiff isClosed_closure).measurableSet hd_Ufr_W,
        hnt_disj hU_open.measurableSet isClosed_frontier.measurableSet hd_U_fr, hnt_fr]
    rw [(hasNormalTraceMeasure_iff.mp hτE).2 φ hφ1 hcφ hsφ_Ω, hint_E_zero,
      (hasNormalTraceMeasure_iff.mp hτU).2 φ hφ1 hcφ hsφ_Ω,
      (hasNormalTraceMeasure_iff.mp hτW).2 φ hφ1 hcφ hsφ_Ω] at hnt_sum
    have hint_res : ∫ᵛ x, φ x ∂[mulRR; (cauchyFluxMeasure (Ω : Set _) ℱ_η W).restrict E] =
        ∫ᵛ x, φ x ∂[mulRR; cauchyFluxMeasure (Ω : Set _) ℱ_η W] := by
      have h0 : ∫ᵛ x in Eᶜ, φ x ∂[mulRR; cauchyFluxMeasure (Ω : Set _) ℱ_η W] = 0 :=
        VectorMeasure.setIntegral_eq_zero_of_forall_eq_zero fun _ hx ↦
          image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hsφ hm)
      have hadd := VectorMeasure.setIntegral_add_compl
        (μ := cauchyFluxMeasure (Ω : Set _) ℱ_η W) (B := mulRR) hE_open.measurableSet
        (hφ.continuous.integrable_of_hasCompactSupport hcφ)
      rwa [h0, add_zero] at hadd
    rw [VectorMeasure.integral_add_vectorMeasure
        (hφ.continuous.integrable_of_hasCompactSupport hcφ)
        (hφ.continuous.integrable_of_hasCompactSupport hcφ),
      VectorMeasure.integral_neg_vectorMeasure, hcomp_eq, hint_res]
    linarith
  refine ⟨hmeas_eq, fun B hB hpos heq_B ↦ ?_⟩
  have heval := congrArg (fun τ : SignM n ↦ τ B) hmeas_eq
  rw [_root_.add_apply, _root_.neg_apply,
    VectorMeasure.restrict_apply _ isClosed_frontier.measurableSet hB] at heval
  linarith

/-- Compatibility of `complementCauchyFluxMeasure` of `cauchyEntropyFlux` under restriction to
nested open domains $W_0 \subseteq W_1$ for $U \in \mathcal{O}_\mu(W_1)$ with $U \Subset W_0$,
$(\overline{U})^{\mathrm{c}} \in \mathcal{O}_\mu^{\mathrm{glob}}(W_1)$, and
$|\mathbf{F}|(\partial U) = 0$. -/
theorem complementCauchyFluxMeasure_cauchyEntropyFlux_restrict_open_eq {n : ℕ}
    {W₀ W₁ : Opens (Euc (Fin n))} (hsub : (W₀ : Set (Euc (Fin n))) ⊆ W₁) {F : VecM n}
    (hF : IsExtendedDivMeasure (W₁ : Set (Euc (Fin n))) F)
    {μ : Measure (Euc (Fin n))} [IsFiniteMeasure μ]
    (hμ_conc : IsMeasureConcentratedOn μ (W₁ : Set (Euc (Fin n))))
    (hFμ : F.variation ≤ μ) {U : Set (Euc (Fin n))}
    (hU : U ∈ adaptedOpenClass (W₁ : Set (Euc (Fin n))) μ)
    (hUW₀ : IsCompactlyContained U (W₀ : Set (Euc (Fin n))))
    (hUc : (closure U)ᶜ ∈ globalAdaptedOpenClass (W₁ : Set (Euc (Fin n))) μ)
    (hF_fr : F.variation (frontier U) = 0) :
    complementCauchyFluxMeasure (W₀ : Set (Euc (Fin n)))
        (cauchyEntropyFlux W₀ (F.restrict (W₀ : Set (Euc (Fin n))))) U =
      complementCauchyFluxMeasure (W₁ : Set (Euc (Fin n))) (cauchyEntropyFlux W₁ F) U := by
  obtain ⟨hU_open, _, hU_lim⟩ := mem_adaptedOpenClass.mp hU
  obtain ⟨hUc_open, hUc_lim⟩ := mem_globalAdaptedOpenClass.mp hUc
  have hFW₀ :
      IsExtendedDivMeasure (W₀ : Set (Euc (Fin n))) (F.restrict (W₀ : Set (Euc (Fin n)))) :=
    hF.restrict_open W₀.isOpen hsub
  let μ₀ : Measure (Euc (Fin n)) := μ.restrict (W₀ : Set (Euc (Fin n)))
  have hμ₀_conc : IsMeasureConcentratedOn μ₀ (W₀ : Set (Euc (Fin n))) :=
    isMeasureConcentratedOn_restrict_self μ W₀.isOpen.measurableSet
  have hFW₀μ₀ : (F.restrict (W₀ : Set (Euc (Fin n)))).variation ≤ μ₀ := by
    rw [F.variation_restrict W₀.isOpen.measurableSet]
    exact Measure.restrict_mono subset_rfl hFμ
  have hUW₀_ad : U ∈ adaptedOpenClass (W₀ : Set (Euc (Fin n))) μ₀ :=
    mem_adaptedOpenClass.mpr ⟨hU_open, hUW₀, by rwa [collarLimInf_restrict_eq_self μ hUW₀.subset]⟩
  have hUcW₀_ad : (closure U)ᶜ ∈ globalAdaptedOpenClass (W₀ : Set (Euc (Fin n))) μ₀ := by
    refine mem_globalAdaptedOpenClass.mpr ⟨hUc_open, ?_⟩
    have hres_μ : μ₀.restrict (W₀ : Set (Euc (Fin n))) = μ.restrict (W₀ : Set (Euc (Fin n))) := by
      dsimp only [μ₀]
      rw [Measure.restrict_restrict W₀.isOpen.measurableSet, inter_self]
    rw [hres_μ]
    exact (collarLimInf_mono (Measure.restrict_mono hsub le_rfl) _).trans_lt hUc_lim
  have hFW₀_fr : (F.restrict (W₀ : Set (Euc (Fin n)))).variation (frontier U) = 0 := by
    rw [F.variation_restrict W₀.isOpen.measurableSet,
      Measure.restrict_apply' W₀.isOpen.measurableSet]
    exact nonpos_iff_eq_zero.mp ((measure_mono inter_subset_left).trans_eq hF_fr)
  have h0 :=
    (entropy_normalTrace_jump_eq_neg_dissipation W₀ hFW₀ hμ₀_conc hFW₀μ₀ hUW₀_ad hUcW₀_ad
      hFW₀_fr).1
  have h1 :=
    (entropy_normalTrace_jump_eq_neg_dissipation W₁ hF hμ_conc hFμ hU hUc hF_fr).1
  have hflux_eq := cauchyFluxMeasure_cauchyEntropyFlux_restrict_open_eq hsub hF hU_open hUW₀
  have hdiv_eq :
      -((-divMeasure (W₀ : Set (Euc (Fin n)))
          (F.restrict (W₀ : Set (Euc (Fin n))))).restrict (frontier U)) =
      -((-divMeasure (W₁ : Set (Euc (Fin n))) F).restrict (frontier U)) := by
    rw [divMeasure_restrict_open W₁.isOpen W₀.isOpen hsub hF]
    ext B hB
    simp only [_root_.neg_apply,
      VectorMeasure.restrict_apply _ isClosed_frontier.measurableSet hB]
    rw [VectorMeasure.restrict_apply _ W₀.isOpen.measurableSet
        (hB.inter isClosed_frontier.measurableSet),
      inter_eq_left.mpr
        (inter_subset_right.trans (frontier_subset_closure.trans hUW₀.closure_subset))]
  ext B hB
  have he0 := congrArg (fun τ : SignM n ↦ τ B) h0
  have he1 := congrArg (fun τ : SignM n ↦ τ B) h1
  have he_rhs := congrArg (fun τ : SignM n ↦ τ B) hdiv_eq
  have he_flux := congrArg (fun τ : SignM n ↦ τ B) hflux_eq
  simp only [_root_.add_apply] at he0 he1
  linarith

/-- **Theorem 12.5 (`main.tex` lines 5135–5150)**: for an entropy solution $\mathbf{u}$ of the
hyperbolic conservation law $\partial_t \mathbf{u} + \mathrm{div}_x\,\mathbf{f}(\mathbf{u}) = 0$ on
open $\Omega \subseteq \mathbb{R}^{m+1}$:
1. **(i) Weak Rankine–Hugoniot normal-trace continuity**: across any adapted discontinuity surface
   $\partial U$ on which $(\mathbf{u}, \mathbf{f}(\mathbf{u}))$ does not concentrate, the interior
   and exterior normal-trace measures of $(\mathbf{u}, \mathbf{f}(\mathbf{u}))$ agree;
2. **(ii) Strict entropy normal-trace jump across shock waves**: for any convex entropy pair
   $(\eta, \mathbf{q})$ with $(\eta(\mathbf{u}), \mathbf{q}(\mathbf{u}))$ integrable on open
   $\Omega$ and non-concentrating on $\partial U$, $G_\eta = (\eta(\mathbf{u}), \mathbf{q}
   (\mathbf{u}))\,\mathcal{L}^{m+1} \mathbin{\llcorner} \Omega \in
   \mathcal{DM}^{\mathrm{ext}}_{\mathrm{loc}}(\Omega)$ satisfies $G_\eta \mathbin{\llcorner} W \in
   \mathcal{DM}^{\mathrm{ext}}(W)$ on every intermediate open $U \Subset W \Subset \Omega$ with
   nonnegative entropy dissipation $\sigma_{\eta, W} = -\mathrm{div}_W(G_\eta \mathbin{\llcorner}
   W) \ge 0$, and whenever $\sigma_{\eta, W}(B \cap \partial U) > 0$ on a Borel shock subset
   $B \cap \partial U$, the interior and exterior normal traces of $G_\eta \mathbin{\llcorner} W$
   have a strict jump on $B$. -/
theorem entropySolution_normalTrace_continuity_and_shock_jump
    {Ω : Opens (Euc (Fin (m + 1)))} {D : Set (Euc (Fin N))}
    {f : Fin m → Euc (Fin N) → Euc (Fin N)} {u : Euc (Fin (m + 1)) → Euc (Fin N)}
    (hsol : IsEntropySolution (Ω : Set (Euc (Fin (m + 1)))) D f u)
    {μ : Measure (Euc (Fin (m + 1)))} [IsFiniteMeasure μ]
    (hμ_conc : IsMeasureConcentratedOn μ (Ω : Set (Euc (Fin (m + 1)))))
    (hFμ : ∀ i : Fin N, (spaceTimeConservationField (Ω : Set (Euc (Fin (m + 1)))) f u i).variation
      ≤ μ)
    {U : Set (Euc (Fin (m + 1)))}
    (hU : U ∈ adaptedOpenClass (Ω : Set (Euc (Fin (m + 1)))) μ)
    (hUc : (closure U)ᶜ ∈ globalAdaptedOpenClass (Ω : Set (Euc (Fin (m + 1)))) μ) :
    ((μ (frontier U) = 0 → ∀ i : Fin N,
        let ℱi := normalTraceCauchyFlux Ω
          (spaceTimeConservationField (Ω : Set (Euc (Fin (m + 1)))) f u i)
        cauchyFluxMeasure (Ω : Set (Euc (Fin (m + 1)))) ℱi U =
          -complementCauchyFluxMeasure (Ω : Set (Euc (Fin (m + 1)))) ℱi U ∧
        ∀ S, MeasurableSet S → S ⊆ frontier U →
          ℱi U S = -complementCauchyFluxMeasure (Ω : Set (Euc (Fin (m + 1)))) ℱi U S) ∧
     (∀ (η : Euc (Fin N) → ℝ) (q : Euc (Fin N) → Euc (Fin m)),
        IsConvexEntropyPair D f η q →
        Integrable (fun y ↦ spaceTimeVec (η (u y)) (q (u y)))
          (volume.restrict (Ω : Set (Euc (Fin (m + 1))))) →
        (entropySpaceTimeField (Ω : Set (Euc (Fin (m + 1)))) η q u).variation ≤ μ →
        (entropySpaceTimeField (Ω : Set (Euc (Fin (m + 1)))) η q u).variation (frontier U) = 0 →
        let G_η := entropySpaceTimeField (Ω : Set (Euc (Fin (m + 1)))) η q u
        (∃ W : Opens (Euc (Fin (m + 1))),
          IsCompactlyContained U (W : Set (Euc (Fin (m + 1)))) ∧
          IsCompactlyContained (W : Set (Euc (Fin (m + 1)))) (Ω : Set (Euc (Fin (m + 1)))) ∧
          IsExtendedDivMeasure (W : Set (Euc (Fin (m + 1))))
            (G_η.restrict (W : Set (Euc (Fin (m + 1)))))) ∧
        ∀ W : Opens (Euc (Fin (m + 1))),
          IsCompactlyContained U (W : Set (Euc (Fin (m + 1)))) →
          IsCompactlyContained (W : Set (Euc (Fin (m + 1)))) (Ω : Set (Euc (Fin (m + 1)))) →
          let G_W := G_η.restrict (W : Set (Euc (Fin (m + 1))))
          let ℱ_W := cauchyEntropyFlux W G_W
          let σ_W := -divMeasure (W : Set (Euc (Fin (m + 1)))) G_W
          IsExtendedDivMeasure (W : Set (Euc (Fin (m + 1)))) G_W ∧
          (∀ B, MeasurableSet B → 0 ≤ σ_W B) ∧
          cauchyFluxMeasure (W : Set (Euc (Fin (m + 1)))) ℱ_W U +
            complementCauchyFluxMeasure (W : Set (Euc (Fin (m + 1)))) ℱ_W U =
              -σ_W.restrict (frontier U) ∧
          ∀ B, MeasurableSet B → 0 < σ_W (B ∩ frontier U) →
            cauchyFluxMeasure (W : Set (Euc (Fin (m + 1)))) ℱ_W U B ≠
              -complementCauchyFluxMeasure (W : Set (Euc (Fin (m + 1)))) ℱ_W U B)) := by
  obtain ⟨_, hF_dm, hdiv0⟩ :=
    isWeakSolutionConservationLaw_iff_divMeasure_eq_zero.mp hsol.isWeakSolutionConservationLaw
  refine ⟨fun hμ_fr i ↦ weak_rankine_hugoniot_matrixExtendedDivMeasure Ω.isOpen hF_dm hdiv0
    hμ_conc hFμ hU hUc hμ_fr i, fun η q hconv hint hGμ hG_fr ↦ ?_⟩
  have hlax := hsol.2.2.2.2 η q hconv hint
  obtain ⟨hU_open, hUΩ, hU_lim⟩ := mem_adaptedOpenClass.mp hU
  obtain ⟨hUc_open, hUc_lim⟩ := mem_globalAdaptedOpenClass.mp hUc
  refine ⟨?_, fun W hUW hWΩ ↦ ?_⟩
  · obtain ⟨W₀, hUW₀, hW₀Ω⟩ := exists_intermediate_isCompactlyContained Ω.isOpen hUΩ
    exact ⟨W₀, hUW₀, hW₀Ω,
      (existsUnique_entropyDissipationMeasure_on_compactlyContained hlax W₀.isOpen hW₀Ω).1⟩
  · obtain ⟨hGW, σ_W, ⟨_, rfl, hσ_nn, _⟩, _⟩ :=
      existsUnique_entropyDissipationMeasure_on_compactlyContained hlax W.isOpen hWΩ
    let G_η := entropySpaceTimeField (Ω : Set (Euc (Fin (m + 1)))) η q u
    let G_W := G_η.restrict (W : Set (Euc (Fin (m + 1))))
    let μ_W : Measure (Euc (Fin (m + 1))) := μ.restrict (W : Set (Euc (Fin (m + 1))))
    have hμW_conc : IsMeasureConcentratedOn μ_W (W : Set (Euc (Fin (m + 1)))) :=
      isMeasureConcentratedOn_restrict_self μ W.isOpen.measurableSet
    have hGWμ : G_W.variation ≤ μ_W := by
      dsimp only [G_W, μ_W]
      rw [G_η.variation_restrict W.isOpen.measurableSet]
      exact Measure.restrict_mono subset_rfl hGμ
    have hUW : U ∈ adaptedOpenClass (W : Set (Euc (Fin (m + 1)))) μ_W :=
      mem_adaptedOpenClass.mpr ⟨hU_open, hUW, by rwa [collarLimInf_restrict_eq_self μ hUW.subset]⟩
    have hUcW : (closure U)ᶜ ∈ globalAdaptedOpenClass (W : Set (Euc (Fin (m + 1)))) μ_W := by
      refine mem_globalAdaptedOpenClass.mpr ⟨hUc_open, ?_⟩
      have hres_μ : μ_W.restrict (W : Set (Euc (Fin (m + 1)))) =
          μ.restrict (W : Set (Euc (Fin (m + 1)))) := by
        dsimp only [μ_W]
        rw [Measure.restrict_restrict W.isOpen.measurableSet, inter_self]
      rw [hres_μ]
      exact (collarLimInf_mono (Measure.restrict_mono hWΩ.subset le_rfl) _).trans_lt hUc_lim
    have hGW_fr : G_W.variation (frontier U) = 0 := by
      dsimp only [G_W]
      rw [G_η.variation_restrict W.isOpen.measurableSet,
        Measure.restrict_apply' W.isOpen.measurableSet]
      exact nonpos_iff_eq_zero.mp ((measure_mono inter_subset_left).trans_eq hG_fr)
    have hjump := entropy_normalTrace_jump_eq_neg_dissipation W hGW hμW_conc hGWμ hUW hUcW hGW_fr
    exact ⟨hGW, hσ_nn, hjump.1, hjump.2⟩

end EntropySolutions

end Papers.arxiv_2410_09214
