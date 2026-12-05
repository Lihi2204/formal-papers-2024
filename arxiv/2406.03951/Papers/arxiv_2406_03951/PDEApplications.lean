module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Lee, C. A. Morales, "L-shadowing lemma
   for the Cauchy equation", arXiv:2406.03951v1, https://arxiv.org/abs/2406.03951. Original paper
   Copyright © 2024 K. Lee, C. A. Morales, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03951.Applications
public import PaperLib.Analysis.PDE.DirichletSemigroup.Basic
public import TauCeti.Analysis.PDE.DirichletProblem
public import TauCeti.Analysis.PDE.Spectrum.Sequence
public import TauCeti.Analysis.Semigroups.Complexification
public import TauCeti.Analysis.Semigroups.ExponentialShift
public import TauCeti.Topology.ContinuousMap.Bounded.UniformContinuous

/-!
# PDE Applications: Dirichlet Heat Equation and Damped Transport Equation (Section 4, Part 2)

This module formalizes the two PDE applications in Section 4 (`\label{sec4}`, `main.tex:856-912`)
of K. Lee and C. A. Morales, *L-shadowing lemma for the Cauchy equation* (`arXiv:2406.03951v1`):

* **Dirichlet heat equation (`\eqref{bolso}`, `main.tex:857-882`)** on any bounded nonempty open
  domain $\Omega \subseteq \mathbb{R}^{n+1}$ via the canonical Dirichlet heat semigroup
  `TauCeti.PDE.dirichletSemigroupL2 Ω` on $L^2(\Omega)$ and its positive monotone Dirichlet
  eigenvalue sequence
  (`TauCeti.PDE.exists_hilbertBasis_nat_isDirichletEigenvalue_laplacian_monotone`):
  `isHyperbolicSemigroup_of_hasGrowthBound_neg`, `dirichletSemigroupL2_exists_hasGrowthBound_neg`,
  `dirichletSemigroupL2_isUniformlyExponentiallyStable`,
  `dirichletHeatEquation_complexify_isHyperbolicSemigroup`, `dirichletHeatEquation_hasLShadowing`,
  `dirichletHeatEquation_hasShadowing`, `dirichletHeatEquation_complexify_hasLShadowing`, and
  `dirichletHeatEquation_complexify_hasShadowing`.
* **Damped transport equation $u_t = u_x - \theta u$ (`\eqref{naro}`, `main.tex:883-912`)** on
  the canonical Banach space `BoundedContinuousFunction.uniformContinuousSubmodule ℂ ℝ ℂ` of
  bounded uniformly continuous functions $UCB(\mathbb{R}, \mathbb{C})$:
  `ucbShiftCLM`, `ucbShiftSemigroup`, `transportSemigroup`,
  `transportSemigroup_isComplexLinear`, `transportSemigroup_isHyperbolicSemigroup`,
  `transportEquation_hasLShadowing`, and `transportEquation_hasShadowing` for $\theta \ne 0$.

All proofs run under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric NormedSpace Set TauCeti.Semigroups
open scoped BoundedContinuousFunction ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2406_03951

/-! ### Section 4.4: PDE application 1 — Dirichlet heat equation (`\eqref{bolso}`) -/

section HeatEquationApplication

/-- Any complex-linear $C_0$-semigroup `S` on a complex Banach space `Z` with negative exponential
growth bound `S.HasGrowthBound (-lam₁) M` (`lam₁ > 0`) is uniformly exponentially stable and
therefore hyperbolic (`main.tex:880-881`). -/
theorem isHyperbolicSemigroup_of_hasGrowthBound_neg
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
    (S : StronglyContinuousSemigroup Z) (hS : S.IsComplexLinear)
    {lam₁ M : ℝ} (hlam₁ : 0 < lam₁) (hb : S.HasGrowthBound (-lam₁) M) :
    IsHyperbolicSemigroup S hS := by
  have hstab : S.IsUniformlyExponentiallyStable := by
    rw [S.isUniformlyExponentiallyStable_iff_growthBound_lt_zero]
    exact lt_of_le_of_lt (S.growthBound_le_of_hasGrowthBound hb)
      (by simpa using neg_lt_zero.mpr hlam₁)
  rw [isHyperbolicSemigroup_iff_hasExponentialDichotomy]
  exact hstab.hasExponentialDichotomy hS

/-- **Exponential decay of the Dirichlet heat semigroup on $L^2(\Omega)$ (`main.tex:857-882`)**:
for any bounded nonempty open domain $\Omega \subseteq \mathbb{R}^{n+1}$, the canonical Dirichlet
heat semigroup `TauCeti.PDE.dirichletSemigroupL2 Ω` on $L^2(\Omega)$ admits a strictly negative
exponential growth bound `HasGrowthBound (-lam₁) 1` given by the first Dirichlet eigenvalue
`lam₁ = λ₁(Ω) > 0`. -/
theorem dirichletSemigroupL2_exists_hasGrowthBound_neg
    {n : ℕ} (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).Nonempty) :
    ∃ lam₁ > 0,
      (TauCeti.PDE.dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup.HasGrowthBound
        (-lam₁) 1 := by
  refine (TauCeti.PDE.exists_hilbertBasis_nat_isDirichletEigenvalue_laplacian_monotone
    hΩ_bdd hΩ_ne).elim fun basis h ↦ h.elim fun κ h ↦ h.elim fun u h ↦ ?_
  have hκ0 : 0 < κ 0 := h.1
  have hmono : Monotone κ := h.2.1
  have hu_val : ∀ k, TauCeti.W1p.value (u k : TauCeti.W1p volume Ω 2) = basis k := h.2.2.2.2.1
  have hu_eig : ∀ (k : ℕ) (v : TauCeti.W1p0 volume Ω 2),
      ⟪TauCeti.W1p.gradient (u k : TauCeti.W1p volume Ω 2),
        TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ =
        κ k * ⟪TauCeti.W1p.value (u k : TauCeti.W1p volume Ω 2),
          TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2)⟫_ℝ := by
    intro k v
    rw [← TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner]
    exact h.2.2.2.2.2.1 k v
  have hmodal := TauCeti.PDE.dirichletSemigroupL2_eq_modalParabolicSemigroup Ω hmono hu_val hu_eig
  refine ⟨κ 0, hκ0,
    StronglyContinuousSemigroup.hasGrowthBound_of_bound le_rfl fun t ht ↦ ?_⟩
  rw [StronglyContinuousSemigroup.realOperator_def, one_mul]
  have hfun : (TauCeti.PDE.dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup t.toNNReal =
      TauCeti.PDE.modalParabolicSemigroup basis κ (t.toNNReal : ℝ) := hmodal t.toNNReal
  rw [hfun, TauCeti.PDE.norm_modalParabolicSemigroup basis hmono t.toNNReal.coe_nonneg,
    Real.coe_toNNReal t ht]
  exact le_of_eq (congrArg Real.exp (by ring))

/-- **Uniform exponential stability of the Dirichlet heat semigroup on $L^2(\Omega)$** for any
bounded nonempty open domain $\Omega \subseteq \mathbb{R}^{n+1}$ (`main.tex:857-882`). -/
theorem dirichletSemigroupL2_isUniformlyExponentiallyStable
    {n : ℕ} (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).Nonempty) :
    (TauCeti.PDE.dirichletSemigroupL2
      Ω).toStronglyContinuousSemigroup.IsUniformlyExponentiallyStable := by
  obtain ⟨lam₁, hlam₁, hb⟩ := dirichletSemigroupL2_exists_hasGrowthBound_neg Ω hΩ_bdd hΩ_ne
  rw [StronglyContinuousSemigroup.isUniformlyExponentiallyStable_iff_growthBound_lt_zero]
  exact lt_of_le_of_lt
    ((TauCeti.PDE.dirichletSemigroupL2
      Ω).toStronglyContinuousSemigroup.growthBound_le_of_hasGrowthBound hb)
    (by simpa using neg_lt_zero.mpr hlam₁)

/-- **Hyperbolicity of the complexified Dirichlet heat semigroup on $L^2(\Omega)$ (`\eqref{bolso}`,
`main.tex:857-882`)**: for any bounded nonempty open domain $\Omega \subseteq \mathbb{R}^{n+1}$,
the complexification of `TauCeti.PDE.dirichletSemigroupL2 Ω` is hyperbolic. -/
theorem dirichletHeatEquation_complexify_isHyperbolicSemigroup
    {n : ℕ} (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).Nonempty) :
    IsHyperbolicSemigroup
      (TauCeti.PDE.dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup.complexify
      (TauCeti.PDE.dirichletSemigroupL2
        Ω).toStronglyContinuousSemigroup.isComplexLinear_complexify := by
  obtain ⟨lam₁, hlam₁, hb⟩ := dirichletSemigroupL2_exists_hasGrowthBound_neg Ω hΩ_bdd hΩ_ne
  exact isHyperbolicSemigroup_of_hasGrowthBound_neg _ _ hlam₁ hb.complexify

/-- **Dirichlet heat equation L-shadowing (`\eqref{bolso}`, `main.tex:857-882`)**: for any bounded
nonempty open domain $\Omega \subseteq \mathbb{R}^{n+1}$, the Dirichlet heat semigroup
`TauCeti.PDE.dirichletSemigroupL2 Ω` on $L^2(\Omega)$ possesses the L-shadowing property. -/
theorem dirichletHeatEquation_hasLShadowing
    {n : ℕ} (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).Nonempty) :
    CauchyHasLShadowing (TauCeti.PDE.dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup :=
  cauchyHasLShadowing_of_isUniformlyExponentiallyStable
    (dirichletSemigroupL2_isUniformlyExponentiallyStable Ω hΩ_bdd hΩ_ne)

/-- **Dirichlet heat equation shadowing (`\eqref{bolso}`, `main.tex:857-882`)**: for any bounded
nonempty open domain $\Omega \subseteq \mathbb{R}^{n+1}$, the Dirichlet heat semigroup
`TauCeti.PDE.dirichletSemigroupL2 Ω` on $L^2(\Omega)$ possesses the shadowing property. -/
theorem dirichletHeatEquation_hasShadowing
    {n : ℕ} (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).Nonempty) :
    CauchyHasShadowing (TauCeti.PDE.dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup :=
  cauchyHasShadowing_of_isUniformlyExponentiallyStable
    (dirichletSemigroupL2_isUniformlyExponentiallyStable Ω hΩ_bdd hΩ_ne)

/-- **Complexified Dirichlet heat equation L-shadowing (`\eqref{bolso}`, `main.tex:857-882`)**:
for any bounded nonempty open domain $\Omega \subseteq \mathbb{R}^{n+1}$, the complexified
Dirichlet heat semigroup on $L^2(\Omega) \otimes_{\mathbb{R}} \mathbb{C}$ possesses the L-shadowing
property via the Main Theorem (`theorem_thA`). -/
theorem dirichletHeatEquation_complexify_hasLShadowing
    {n : ℕ} (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).Nonempty) :
    CauchyHasLShadowing
      (TauCeti.PDE.dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup.complexify :=
  cauchyHasLShadowing_of_isHyperbolicSemigroup
    (dirichletHeatEquation_complexify_isHyperbolicSemigroup Ω hΩ_bdd hΩ_ne)

/-- **Complexified Dirichlet heat equation shadowing (`\eqref{bolso}`, `main.tex:857-882`)**:
for any bounded nonempty open domain $\Omega \subseteq \mathbb{R}^{n+1}$, the complexified
Dirichlet heat semigroup on $L^2(\Omega) \otimes_{\mathbb{R}} \mathbb{C}$ possesses the shadowing
property via Remark 1 (`remark_walker`). -/
theorem dirichletHeatEquation_complexify_hasShadowing
    {n : ℕ} (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).Nonempty) :
    CauchyHasShadowing
      (TauCeti.PDE.dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup.complexify :=
  cauchyHasShadowing_of_isHyperbolicSemigroup
    (dirichletHeatEquation_complexify_isHyperbolicSemigroup Ω hΩ_bdd hΩ_ne)

end HeatEquationApplication

/-! ### Section 4.5: PDE application 2 — Damped transport equation (`\eqref{naro}`) -/

section TransportEquationApplication

/-- Translation by `t : ℝ` on `ℝ →ᵇ ℂ`: `(bcfShift t f)(x) = f(x + t)`. -/
def bcfShift (t : ℝ) (f : ℝ →ᵇ ℂ) : ℝ →ᵇ ℂ :=
  f.compContinuous ⟨fun x : ℝ ↦ x + t, by fun_prop⟩

@[simp]
theorem bcfShift_apply (t : ℝ) (f : ℝ →ᵇ ℂ) (x : ℝ) :
    bcfShift t f x = f (x + t) := by rfl

theorem norm_bcfShift_le (t : ℝ) (f : ℝ →ᵇ ℂ) :
    ‖bcfShift t f‖ ≤ ‖f‖ :=
  f.norm_compContinuous_le _

theorem bcfShift_mem_uniformContinuousSubmodule (t : ℝ) {f : ℝ →ᵇ ℂ}
    (hf : f ∈ BoundedContinuousFunction.uniformContinuousSubmodule ℂ ℝ ℂ) :
    bcfShift t f ∈ BoundedContinuousFunction.uniformContinuousSubmodule ℂ ℝ ℂ := by
  rw [BoundedContinuousFunction.mem_uniformContinuousSubmodule] at hf ⊢
  exact hf.comp (uniformContinuous_id.add uniformContinuous_const)

/-- Translation by `t : ℝ` as a continuous $\mathbb{C}$-linear operator on
`BoundedContinuousFunction.uniformContinuousSubmodule ℂ ℝ ℂ` ($UCB(\mathbb{R}, \mathbb{C})$,
`main.tex:894-909`). -/
def ucbShiftCLM (t : ℝ) :
    BoundedContinuousFunction.uniformContinuousSubmodule ℂ ℝ ℂ →L[ℂ]
      BoundedContinuousFunction.uniformContinuousSubmodule ℂ ℝ ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨bcfShift t f.1, bcfShift_mem_uniformContinuousSubmodule t f.2⟩
      map_add' := fun _ _ ↦ by ext x; rfl
      map_smul' := fun _ _ ↦ by ext x; rfl }
    1 (fun f ↦ by
      rw [one_mul]
      exact norm_bcfShift_le t f.1)

@[simp]
theorem ucbShiftCLM_apply_coe (t : ℝ)
    (f : BoundedContinuousFunction.uniformContinuousSubmodule ℂ ℝ ℂ) (x : ℝ) :
    (ucbShiftCLM t f : ℝ →ᵇ ℂ) x = (f : ℝ →ᵇ ℂ) (x + t) := by rfl

theorem norm_ucbShiftCLM_le (t : ℝ) : ‖ucbShiftCLM t‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

@[simp]
theorem ucbShiftCLM_zero : ucbShiftCLM 0 = 1 := by
  ext f x
  change (f : ℝ →ᵇ ℂ) (x + 0) = (f : ℝ →ᵇ ℂ) x
  rw [add_zero]

theorem ucbShiftCLM_add (s t : ℝ) :
    ucbShiftCLM (s + t) = ucbShiftCLM s * ucbShiftCLM t := by
  ext f x
  change (f : ℝ →ᵇ ℂ) (x + (s + t)) = (f : ℝ →ᵇ ℂ) (x + s + t)
  rw [add_assoc]

/-- The translation $C_0$-semigroup $(S_0(t) u)(x) = u(x + t)$ on
`BoundedContinuousFunction.uniformContinuousSubmodule ℂ ℝ ℂ` ($UCB(\mathbb{R}, \mathbb{C})$). -/
def ucbShiftSemigroup :
    StronglyContinuousSemigroup (BoundedContinuousFunction.uniformContinuousSubmodule ℂ ℝ ℂ) where
  toFun t := (ucbShiftCLM (t : ℝ)).restrictScalars ℝ
  map_zero' := by ext f x; simp
  map_add' s t := by
    ext f x
    change (ucbShiftCLM ((s + t : ℝ≥0) : ℝ) f : ℝ →ᵇ ℂ) x =
      (ucbShiftCLM (s : ℝ) (ucbShiftCLM (t : ℝ) f) : ℝ →ᵇ ℂ) x
    rw [NNReal.coe_add, ucbShiftCLM_add]
    rfl
  continuousAt_zero' f := by
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hfuc : UniformContinuous (f.1 : ℝ → ℂ) :=
      (BoundedContinuousFunction.mem_uniformContinuousSubmodule f.1).mp f.2
    obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp hfuc (ε / 2) (half_pos hε)
    rw [Metric.eventually_nhds_iff]
    refine ⟨δ, hδ, fun t ht ↦ ?_⟩
    have ht' : (t : ℝ) < δ := by
      simpa [NNReal.dist_eq, abs_of_nonneg t.coe_nonneg] using ht
    change dist (ucbShiftCLM (t : ℝ) f) (ucbShiftCLM 0 f) < ε
    rw [ucbShiftCLM_zero, one_apply_eq_self, dist_eq_norm]
    have hle : ‖(ucbShiftCLM (t : ℝ) f : ℝ →ᵇ ℂ) - (f : ℝ →ᵇ ℂ)‖ ≤ ε / 2 := by
      refine (BoundedContinuousFunction.norm_le (half_pos hε).le).mpr fun x ↦ ?_
      have hdist : dist (x + (t : ℝ)) x < δ := by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg t.coe_nonneg]
        exact ht'
      have hfx := huc hdist
      rw [dist_eq_norm] at hfx
      exact hfx.le
    exact hle.trans_lt (half_lt_self hε)

theorem ucbShiftSemigroup_isComplexLinear : ucbShiftSemigroup.IsComplexLinear := by
  rw [StronglyContinuousSemigroup.isComplexLinear_iff]
  intro t c f
  rfl

/-- The damped transport $C_0$-semigroup $(T_\theta(t) u)(x) = e^{-t\theta} u(x + t)$ on
`BoundedContinuousFunction.uniformContinuousSubmodule ℂ ℝ ℂ` (`main.tex:908-910`). -/
def transportSemigroup (θ : ℝ) :
    StronglyContinuousSemigroup (BoundedContinuousFunction.uniformContinuousSubmodule ℂ ℝ ℂ) :=
  ucbShiftSemigroup.expShift θ

@[simp]
theorem transportSemigroup_apply (θ : ℝ) (t : ℝ≥0)
    (f : BoundedContinuousFunction.uniformContinuousSubmodule ℂ ℝ ℂ) :
    transportSemigroup θ t f = Real.exp (-(θ * (t : ℝ))) • ucbShiftCLM (t : ℝ) f := by
  dsimp [transportSemigroup]
  rw [StronglyContinuousSemigroup.expShift_apply_apply]
  rfl

theorem transportSemigroup_isComplexLinear (θ : ℝ) :
    (transportSemigroup θ).IsComplexLinear := by
  rw [StronglyContinuousSemigroup.isComplexLinear_iff]
  intro t c f
  rw [transportSemigroup_apply, transportSemigroup_apply, map_smul, smul_comm]

/-- For any $\theta \ne 0$, the damped transport $C_0$-semigroup
$(T_\theta(t) u)(x) = e^{-t\theta} u(x + t)$ on
`BoundedContinuousFunction.uniformContinuousSubmodule ℂ ℝ ℂ` is hyperbolic
(`main.tex:908-911`). -/
theorem transportSemigroup_isHyperbolicSemigroup {θ : ℝ} (hθ : θ ≠ 0) :
    IsHyperbolicSemigroup (transportSemigroup θ) (transportSemigroup_isComplexLinear θ) := by
  have h0_gb : ucbShiftSemigroup.HasGrowthBound 0 1 := by
    refine StronglyContinuousSemigroup.hasGrowthBound_of_bound le_rfl fun t ht ↦ ?_
    rw [zero_mul, Real.exp_zero, mul_one, StronglyContinuousSemigroup.realOperator_def]
    exact norm_ucbShiftCLM_le (t.toNNReal : ℝ)
  rcases lt_or_gt_of_ne hθ with hθ_neg | hθ_pos
  · rw [isHyperbolicSemigroup_iff_hasExponentialDichotomy]
    let UCB := BoundedContinuousFunction.uniformContinuousSubmodule ℂ ℝ ℂ
    let P₀ : UCB →L[ℂ] UCB := 0
    refine ⟨P₀, IsIdempotentElem.zero, 1, zero_lt_one, -θ, neg_pos.mpr hθ_neg,
      fun _ ↦ by simp [P₀], fun t x ↦ ?_, fun t ↦ ?_⟩
    · rcases x.2 with ⟨y, hy⟩
      have hx0 : (x : UCB) = 0 := hy.symm
      have hnorm0 : ‖x‖ = 0 := by rw [← Submodule.norm_coe, hx0, norm_zero]
      simp [hx0, hnorm0]
    · let K₀ := LinearMap.ker P₀.toLinearMap
      let fwd : K₀ →L[ℂ] K₀ :=
        LinearMap.mkContinuous
          { toFun := fun x ↦ ⟨Real.exp (-(θ * (t : ℝ))) • ucbShiftCLM (t : ℝ) (x : UCB),
              by simp [K₀, P₀]⟩
            map_add' := fun x y ↦ Subtype.ext <| by
              change Real.exp (-(θ * (t : ℝ))) • ucbShiftCLM (t : ℝ) (x.1 + y.1) = _
              rw [map_add, smul_add]; rfl
            map_smul' := fun c x ↦ Subtype.ext <| by
              change Real.exp (-(θ * (t : ℝ))) • ucbShiftCLM (t : ℝ) (c • x.1) =
                c • (Real.exp (-(θ * (t : ℝ))) • ucbShiftCLM (t : ℝ) x.1)
              rw [map_smul, smul_comm] }
          (Real.exp (-(θ * (t : ℝ))))
          (fun x ↦ by
            change ‖Real.exp (-(θ * (t : ℝ))) • ucbShiftCLM (t : ℝ) x.1‖ ≤
              Real.exp (-(θ * (t : ℝ))) * ‖x.1‖
            rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
            refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
            exact ((ucbShiftCLM (t : ℝ)).le_opNorm x.1).trans
              (mul_le_of_le_one_left (norm_nonneg x.1) (norm_ucbShiftCLM_le (t : ℝ))))
      let bwd : K₀ →L[ℂ] K₀ :=
        LinearMap.mkContinuous
          { toFun := fun x ↦ ⟨Real.exp (θ * (t : ℝ)) • ucbShiftCLM (-(t : ℝ)) (x : UCB),
              by simp [K₀, P₀]⟩
            map_add' := fun x y ↦ Subtype.ext <| by
              change Real.exp (θ * (t : ℝ)) • ucbShiftCLM (-(t : ℝ)) (x.1 + y.1) = _
              rw [map_add, smul_add]; rfl
            map_smul' := fun c x ↦ Subtype.ext <| by
              change Real.exp (θ * (t : ℝ)) • ucbShiftCLM (-(t : ℝ)) (c • x.1) =
                c • (Real.exp (θ * (t : ℝ)) • ucbShiftCLM (-(t : ℝ)) x.1)
              rw [map_smul, smul_comm] }
          (Real.exp (θ * (t : ℝ)))
          (fun x ↦ by
            change ‖Real.exp (θ * (t : ℝ)) • ucbShiftCLM (-(t : ℝ)) x.1‖ ≤
              Real.exp (θ * (t : ℝ)) * ‖x.1‖
            rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
            refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
            exact ((ucbShiftCLM (-(t : ℝ))).le_opNorm x.1).trans
              (mul_le_of_le_one_left (norm_nonneg x.1) (norm_ucbShiftCLM_le (-(t : ℝ)))))
      have h_shift_smul : ∀ (s : ℝ) (r : ℝ) (f : UCB),
          ucbShiftCLM s (r • f) = r • ucbShiftCLM s f := fun _ _ _ ↦ by
        ext z; rfl
      refine ⟨ContinuousLinearEquiv.equivOfInverse fwd bwd
        (fun x ↦ Subtype.ext <| by
          change Real.exp (θ * (t : ℝ)) •
            ucbShiftCLM (-(t : ℝ)) (Real.exp (-(θ * (t : ℝ))) • ucbShiftCLM (t : ℝ) x.1) = x.1
          rw [h_shift_smul, smul_smul, ← Real.exp_add]
          have hexp : θ * (t : ℝ) + -(θ * (t : ℝ)) = 0 := by ring
          have hcomp : ucbShiftCLM (-(t : ℝ)) (ucbShiftCLM (t : ℝ) x.1) = x.1 := by
            change (ucbShiftCLM (-(t : ℝ)) * ucbShiftCLM (t : ℝ)) x.1 = x.1
            rw [← ucbShiftCLM_add, neg_add_cancel, ucbShiftCLM_zero, one_apply_eq_self]
          rw [hexp, Real.exp_zero, one_smul, hcomp])
        (fun x ↦ Subtype.ext <| by
          change Real.exp (-(θ * (t : ℝ))) •
            ucbShiftCLM (t : ℝ) (Real.exp (θ * (t : ℝ)) • ucbShiftCLM (-(t : ℝ)) x.1) = x.1
          rw [h_shift_smul, smul_smul, ← Real.exp_add]
          have hexp : -(θ * (t : ℝ)) + θ * (t : ℝ) = 0 := by ring
          have hcomp : ucbShiftCLM (t : ℝ) (ucbShiftCLM (-(t : ℝ)) x.1) = x.1 := by
            change (ucbShiftCLM (t : ℝ) * ucbShiftCLM (-(t : ℝ))) x.1 = x.1
            rw [← ucbShiftCLM_add, add_neg_cancel, ucbShiftCLM_zero, one_apply_eq_self]
          rw [hexp, Real.exp_zero, one_smul, hcomp]),
        fun x ↦ (transportSemigroup_apply θ t x.1).symm,
        fun x ↦ ?_⟩
      change ‖Real.exp (θ * (t : ℝ)) • ucbShiftCLM (-(t : ℝ)) x.1‖ ≤
        1 * Real.exp (- -θ * (t : ℝ)) * ‖x.1‖
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), neg_neg, one_mul]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
      exact ((ucbShiftCLM (-(t : ℝ))).le_opNorm x.1).trans
        (mul_le_of_le_one_left (norm_nonneg x.1) (norm_ucbShiftCLM_le (-(t : ℝ))))
  · have hb : (transportSemigroup θ).HasGrowthBound (-θ) 1 := by
      simpa [transportSemigroup] using h0_gb.expShift (lambda := θ)
    exact isHyperbolicSemigroup_of_hasGrowthBound_neg
      (transportSemigroup θ) (transportSemigroup_isComplexLinear θ) hθ_pos hb

/-- **Damped transport equation L-shadowing (`\eqref{naro}`, `main.tex:883-912`)**: for every
$\theta \ne 0$, the damped transport semigroup $(T_\theta(t) u)(x) = e^{-t\theta} u(x + t)$ on
`BoundedContinuousFunction.uniformContinuousSubmodule ℂ ℝ ℂ` has the L-shadowing property. -/
theorem transportEquation_hasLShadowing {θ : ℝ} (hθ : θ ≠ 0) :
    CauchyHasLShadowing (transportSemigroup θ) :=
  cauchyHasLShadowing_of_isHyperbolicSemigroup (transportSemigroup_isHyperbolicSemigroup hθ)

/-- **Damped transport equation shadowing (`\eqref{naro}`, `main.tex:883-912`)**: for every
$\theta \ne 0$, the damped transport semigroup on
`BoundedContinuousFunction.uniformContinuousSubmodule ℂ ℝ ℂ` has the shadowing property. -/
theorem transportEquation_hasShadowing {θ : ℝ} (hθ : θ ≠ 0) :
    CauchyHasShadowing (transportSemigroup θ) :=
  cauchyHasShadowing_of_isHyperbolicSemigroup (transportSemigroup_isHyperbolicSemigroup hθ)

end TransportEquationApplication

end Papers.arxiv_2406_03951

end
