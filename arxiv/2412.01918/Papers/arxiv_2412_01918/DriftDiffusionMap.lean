module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph W. Jerome, "Linear Reduction and
   Homotopy Control for Steady Drift-Diffusion Systems in Narrow Convex Domains",
   arXiv:2412.01918 (v1), https://arxiv.org/abs/2412.01918. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticPDE.DirichletResolvent
public import PaperLib.Analysis.Sobolev.Duality.Basic
public import Papers.arxiv_2412_01918.ConvexEllipticTools
public import Papers.arxiv_2412_01918.NarrowConvexSobolev

import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# Steady Drift-Diffusion Operator, Fréchet Derivatives, and Lipschitz Bounds

This module formalizes Sections 3.1 and 3.3 of Joseph W. Jerome, *Linear Reduction and Homotopy
Control for Steady Drift-Diffusion Systems in Narrow Convex Domains* (`arXiv:2412.01918v1`),
under standard Lean axioms:

* `DriftDiffusionState`, `DriftDiffusionCodomain`, `DriftDiffusionParams`: the state space
  $\mathcal{H} = (W^{2,2}(\Omega) \cap H^1_0(\Omega)) \times H^1_0(\Omega) \times H^1_0(\Omega)$,
  codomain $\mathcal{G} = L^2(\Omega) \times H^{-1}(\Omega) \times H^{-1}(\Omega)$, and
  physical/boundary parameters $(d_n, c_n, d_p, c_p, D, a_u, a_n, a_p)$ (`Definition 3.1`,
  `\label{defF}`).
* `driftDiffusionF1`, `driftDiffusionF2`, `driftDiffusionF3`, `driftDiffusionF`: the nonlinear
  steady drift-diffusion operator $F : \mathcal{H} \times \mathbb{R} \to \mathcal{G}$
  (`\label{sys11}`, `Lemma 3.1`; note that eq. `(12)` (`main.tex:379–381`) prints `n` in
  $F_3[\psi]$ in place of $p = \tau + a_p$, whereas eq. `(11)` (`\label{sys11}`) and Lemma 3.2
  eq. `(22)` (`\label{der1}`) use $p$).
* `driftDiffusionFh`, `hasFDerivAt_driftDiffusionF_state`, `driftDiffusionFlam`,
  `hasFDerivAt_driftDiffusionF_param`: the partial Fréchet derivatives $F_h(h, \lambda)$ and
  $F_\lambda(h, \lambda)$ (`Lemma 3.2` `\label{Fh}` `\label{der1}`, `Lemma 3.3` `\label{Flam}`
  `\label{Fdersys}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2412_01918

open Bornology Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace NNReal Real Topology

/-! ### Section 1: State Space, Codomain, and Physical Parameters (`Definition 3.1`) -/

section SpacesAndParams

/-- State space $\mathcal{H} = (W^{2,2}(\Omega) \cap H^1_0(\Omega)) \times H^1_0(\Omega) \times
H^1_0(\Omega)$ for the steady drift-diffusion system (`Definition 3.1`, `\label{defF}`). -/
abbrev DriftDiffusionState (N : ℕ) (Omega : Opens (EuclideanSpace ℝ (Fin N))) :=
  TauCeti.PDE.DirichletW2p.ZeroTraceW2p volume Omega 2 ×
    TauCeti.W1p0 volume Omega 2 × TauCeti.W1p0 volume Omega 2

/-- Codomain $\mathcal{G} = L^2(\Omega) \times H^{-1}(\Omega) \times H^{-1}(\Omega)$ for the
steady drift-diffusion operator (`Definition 3.1`, `\label{defF}`). -/
abbrev DriftDiffusionCodomain (N : ℕ) (Omega : Opens (EuclideanSpace ℝ (Fin N))) :=
  Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) ×
    StrongDual ℝ (TauCeti.W1p0 volume Omega 2) ×
    StrongDual ℝ (TauCeti.W1p0 volume Omega 2)

/-- Physical diffusion/mobility coefficients, permanent doping profile $D \in L^\infty(\Omega)$,
and Dirichlet boundary lifts $(a_u, a_n, a_p) \in W^{2,2}(\Omega) \times H^1(\Omega) \times
H^1(\Omega)$ (`Definition 3.1`, `\label{defF}`). -/
structure DriftDiffusionParams (N : ℕ) (Omega : Opens (EuclideanSpace ℝ (Fin N))) where
  /-- Electron diffusion coefficient $d_n > 0$. -/
  d_n : ℝ
  /-- Electron mobility coefficient $c_n > 0$. -/
  c_n : ℝ
  /-- Hole diffusion coefficient $d_p > 0$. -/
  d_p : ℝ
  /-- Hole mobility coefficient $c_p > 0$. -/
  c_p : ℝ
  /-- Positivity of $d_n$. -/
  hd_n : 0 < d_n
  /-- Positivity of $c_n$. -/
  hc_n : 0 < c_n
  /-- Positivity of $d_p$. -/
  hd_p : 0 < d_p
  /-- Positivity of $c_p$. -/
  hc_p : 0 < c_p
  /-- Permanent background doping profile $D \in L^\infty(\Omega)$. -/
  D : Lp ℝ ∞ (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))
  /-- Electrostatic potential Dirichlet boundary lift $a_u \in W^{2,2}(\Omega)$. -/
  a_u : TauCeti.Wkp volume Omega 2 2
  /-- Negative-carrier density Dirichlet boundary lift $a_n \in H^1(\Omega)$. -/
  a_n : TauCeti.W1p volume Omega 2
  /-- Positive-carrier density Dirichlet boundary lift $a_p \in H^1(\Omega)$. -/
  a_p : TauCeti.W1p volume Omega 2

/-- Embedding of the bounded doping profile $D \in L^\infty(\Omega)$ into $L^2(\Omega)$ on a
bounded open domain $\Omega \subset \mathbb{R}^N$. -/
def DriftDiffusionParams.dopingL2 {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (P : DriftDiffusionParams N Omega)
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N)))) :
    Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) :=
  have : IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) :=
    ⟨by simp [hbdd.measure_lt_top]⟩
  ((Lp.memLp P.D).mono_exponent (by simp : (2 : ℝ≥0∞) ≤ ∞)).toLp
    (P.D : EuclideanSpace ℝ (Fin N) → ℝ)

/-- Almost-everywhere evaluation of `DriftDiffusionParams.dopingL2`. -/
@[simp]
theorem DriftDiffusionParams.dopingL2_apply_ae {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (P : DriftDiffusionParams N Omega)
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N)))) :
    (P.dopingL2 hbdd : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))]
      (P.D : EuclideanSpace ℝ (Fin N) → ℝ) := by
  have : IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) :=
    ⟨by simp [hbdd.measure_lt_top]⟩
  exact MemLp.coeFn_toLp ((Lp.memLp P.D).mono_exponent (by simp : (2 : ℝ≥0∞) ≤ ∞))

private lemma norm_fst_le_state {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (h : DriftDiffusionState N Omega) : ‖(h.1 : TauCeti.Wkp volume Omega 2 2)‖ ≤ ‖h‖ :=
  le_max_left ‖h.1‖ ‖h.2‖

private lemma norm_snd_fst_le_state {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (h : DriftDiffusionState N Omega) : ‖(h.2.1 : TauCeti.W1p volume Omega 2)‖ ≤ ‖h‖ :=
  (le_max_left ‖h.2.1‖ ‖h.2.2‖).trans (le_max_right ‖h.1‖ ‖h.2‖)

private lemma norm_snd_snd_le_state {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (h : DriftDiffusionState N Omega) : ‖(h.2.2 : TauCeti.W1p volume Omega 2)‖ ≤ ‖h‖ :=
  (le_max_right ‖h.2.1‖ ‖h.2.2‖).trans (le_max_right ‖h.1‖ ‖h.2‖)

private lemma norm_codomain_le {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {g : DriftDiffusionCodomain N Omega} {M : ℝ}
    (h1 : ‖g.1‖ ≤ M) (h2 : ‖g.2.1‖ ≤ M) (h3 : ‖g.2.2‖ ≤ M) : ‖g‖ ≤ M :=
  max_le h1 (max_le h2 h3)

/-- Linearity of `TauCeti.W1p.value` under addition. -/
lemma w1p_value_add {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (u v : TauCeti.W1p volume Omega 2) :
    TauCeti.W1p.value (u + v) = TauCeti.W1p.value u + TauCeti.W1p.value v := by
  simp only [← TauCeti.W1p.valueL_apply, map_add]

/-- Linearity of `TauCeti.W1p.gradient` under addition. -/
lemma w1p_gradient_add {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (u v : TauCeti.W1p volume Omega 2) :
    TauCeti.W1p.gradient (u + v) = TauCeti.W1p.gradient u + TauCeti.W1p.gradient v := by
  simp only [← TauCeti.W1p.gradientL_apply, map_add]

/-- Linearity of `wkpLaplacian` under addition. -/
lemma wkpLaplacian_add {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (u v : TauCeti.Wkp volume Omega 2 2) :
    wkpLaplacian (u + v) = wkpLaplacian u + wkpLaplacian v := by
  simp only [← wkpLaplacianL_apply, map_add]

private lemma state_add_coe1 {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (a b : DriftDiffusionState N Omega) (c : TauCeti.Wkp volume Omega 2 2) :
    ((a + b).1 : TauCeti.Wkp volume Omega 2 2) + c =
      ((a.1 : TauCeti.Wkp volume Omega 2 2) + c) + (b.1 : TauCeti.Wkp volume Omega 2 2) := by
  change (a.1 : TauCeti.Wkp volume Omega 2 2) + (b.1 : TauCeti.Wkp volume Omega 2 2) + c = _; abel

private lemma state_add_coe21 {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (a b : DriftDiffusionState N Omega) (c : TauCeti.W1p volume Omega 2) :
    ((a + b).2.1 : TauCeti.W1p volume Omega 2) + c =
      ((a.2.1 : TauCeti.W1p volume Omega 2) + c) + (b.2.1 : TauCeti.W1p volume Omega 2) := by
  change (a.2.1 : TauCeti.W1p volume Omega 2) + (b.2.1 : TauCeti.W1p volume Omega 2) + c = _; abel

private lemma state_add_coe22 {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (a b : DriftDiffusionState N Omega) (c : TauCeti.W1p volume Omega 2) :
    ((a + b).2.2 : TauCeti.W1p volume Omega 2) + c =
      ((a.2.2 : TauCeti.W1p volume Omega 2) + c) + (b.2.2 : TauCeti.W1p volume Omega 2) := by
  change (a.2.2 : TauCeti.W1p volume Omega 2) + (b.2.2 : TauCeti.W1p volume Omega 2) + c = _; abel

private lemma state_sub_coe1 {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (a b : DriftDiffusionState N Omega) (c : TauCeti.Wkp volume Omega 2 2) :
    ((b.1 : TauCeti.Wkp volume Omega 2 2) + c) - ((a.1 : TauCeti.Wkp volume Omega 2 2) + c) =
      ((b - a).1 : TauCeti.Wkp volume Omega 2 2) := by
  change _ = (b.1 : TauCeti.Wkp volume Omega 2 2) - (a.1 : TauCeti.Wkp volume Omega 2 2); abel

private lemma state_sub_coe21 {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (a b : DriftDiffusionState N Omega) (c : TauCeti.W1p volume Omega 2) :
    ((b.2.1 : TauCeti.W1p volume Omega 2) + c) - ((a.2.1 : TauCeti.W1p volume Omega 2) + c) =
      ((b - a).2.1 : TauCeti.W1p volume Omega 2) := by
  change _ = (b.2.1 : TauCeti.W1p volume Omega 2) - (a.2.1 : TauCeti.W1p volume Omega 2); abel

private lemma state_sub_coe22 {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (a b : DriftDiffusionState N Omega) (c : TauCeti.W1p volume Omega 2) :
    ((b.2.2 : TauCeti.W1p volume Omega 2) + c) - ((a.2.2 : TauCeti.W1p volume Omega 2) + c) =
      ((b - a).2.2 : TauCeti.W1p volume Omega 2) := by
  change _ = (b.2.2 : TauCeti.W1p volume Omega 2) - (a.2.2 : TauCeti.W1p volume Omega 2); abel

private lemma lp2_f1_rem_zero {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (lam : ℝ) (L₁ L₂ n₁ n₂ p₁ p₂ D : Lp ℝ 2 μ) :
    (-(L₁ + L₂) + lam • ((n₁ + n₂) - (p₁ + p₂)) - D) -
      (-L₁ + lam • (n₁ - p₁) - D) - (-L₂ + lam • (n₂ - p₂)) = 0 := by
  module

private lemma lp2_f1_param_rem_zero {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (lam θ : ℝ) (L V D : Lp ℝ 2 μ) :
    (-L + (lam + θ) • V - D) - (-L + lam • V - D) - θ • V = 0 := by
  module

private lemma lp2_fh1_diff {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (lam₂ lam₁ : ℝ) (L V : Lp ℝ 2 μ) :
    (-L + lam₂ • V) - (-L + lam₁ • V) = (lam₂ - lam₁) • V := by
  module

private lemma lp2_smul_sub_add_cancel {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (θ : ℝ) (a b c d : Lp ℝ 2 μ) :
    θ • ((a + b) - (c + d)) - θ • (a - c) = θ • (b - d) := by
  module

end SpacesAndParams

/-! ### Section 2: Bilinear $L^4 \times L^4 \to L^2$ Product Infrastructure -/

section BilinearLpInfrastructure

/-- Canonical `Fact (1 ≤ (4 : ℝ≥0∞))` instance scoped to `Papers.«arxiv-2412.01918»`. -/
scoped instance instFactOneLeFour : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

private lemma holderTriple_four_four_two : ENNReal.HolderTriple 4 4 2 := ⟨by
  change ((4 : ℝ≥0) : ℝ≥0∞)⁻¹ + ((4 : ℝ≥0) : ℝ≥0∞)⁻¹ = ((2 : ℝ≥0) : ℝ≥0∞)⁻¹
  rw [← ENNReal.coe_inv (by positivity), ← ENNReal.coe_inv (by positivity),
    ← ENNReal.coe_add, ENNReal.coe_inj]
  norm_num⟩

/-- Continuous bilinear multiplication `L^4(μ; ℝ) →L[ℝ] L^4(μ; E) →L[ℝ] L^2(μ; E)`. -/
def lp4SmulL2 {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure α) :
    Lp ℝ 4 μ →L[ℝ] Lp E 4 μ →L[ℝ] Lp E 2 μ :=
  have : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two
  LinearMap.mkContinuous₂
    { toFun := fun f ↦
        { toFun := fun w ↦ ((Lp.memLp f).smul (Lp.memLp w)).toLp (fun x ↦ f x • w x)
          map_add' := fun w₁ w₂ ↦ by
            refine (MemLp.toLp_congr _ _ ?_).trans
              (MemLp.toLp_add ((Lp.memLp f).smul (Lp.memLp w₁)) ((Lp.memLp f).smul (Lp.memLp w₂)))
            filter_upwards [Lp.coeFn_add w₁ w₂] with x hx
            rw [hx, Pi.add_apply, smul_add]; rfl
          map_smul' := fun c w ↦ by
            refine (MemLp.toLp_congr _ _ ?_).trans
              (MemLp.toLp_const_smul c ((Lp.memLp f).smul (Lp.memLp w)))
            filter_upwards [Lp.coeFn_smul c w] with x hx
            rw [hx, Pi.smul_apply]
            change f x • (c • w x) = c • (f x • w x)
            rw [smul_smul, mul_comm, smul_smul] }
      map_add' := fun f₁ f₂ ↦ by
        apply LinearMap.ext; intro w
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        refine (MemLp.toLp_congr _ _ ?_).trans
          (MemLp.toLp_add ((Lp.memLp f₁).smul (Lp.memLp w)) ((Lp.memLp f₂).smul (Lp.memLp w)))
        filter_upwards [Lp.coeFn_add f₁ f₂] with x hx
        rw [hx, Pi.add_apply, add_smul]; rfl
      map_smul' := fun c f ↦ by
        apply LinearMap.ext; intro w
        simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply]
        refine (MemLp.toLp_congr _ _ ?_).trans
          (MemLp.toLp_const_smul c ((Lp.memLp f).smul (Lp.memLp w)))
        filter_upwards [Lp.coeFn_smul c f] with x hx
        rw [hx, Pi.smul_apply]
        change (c * f x) • w x = c • (f x • w x)
        rw [mul_smul] }
    1
    fun f w ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul, Lp.norm_def]
      rw [eLpNorm_congr_ae (MemLp.coeFn_toLp _)]
      have hmul := eLpNorm_smul_le_mul_eLpNorm (Lp.aestronglyMeasurable f)
        (Lp.aestronglyMeasurable w) (hpqr := holderTriple_four_four_two)
      have hto := ENNReal.toReal_mono
        (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f) (Lp.eLpNorm_ne_top w)) hmul
      rwa [ENNReal.toReal_mul] at hto

/-- Almost-everywhere evaluation of `lp4SmulL2`. -/
lemma lp4SmulL2_apply_ae {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure α)
    (f : Lp ℝ 4 μ) (w : Lp E 4 μ) :
    (lp4SmulL2 μ f w : α → E) =ᵐ[μ] fun x ↦ f x • w x := by
  have : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two
  exact MemLp.coeFn_toLp ((Lp.memLp f).smul (Lp.memLp w))

/-- $L^2$ norm bound for `lp4SmulL2`. -/
lemma norm_lp4SmulL2_le {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure α)
    (f : Lp ℝ 4 μ) (w : Lp E 4 μ) :
    ‖lp4SmulL2 μ f w‖ ≤ ‖f‖ * ‖w‖ := by
  have : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two
  change ‖((Lp.memLp f).smul (Lp.memLp w)).toLp (fun x ↦ f x • w x)‖ ≤ ‖f‖ * ‖w‖
  simp only [Lp.norm_def]
  rw [eLpNorm_congr_ae (MemLp.coeFn_toLp _)]
  have hmul := eLpNorm_smul_le_mul_eLpNorm (Lp.aestronglyMeasurable f)
    (Lp.aestronglyMeasurable w) (hpqr := holderTriple_four_four_two)
  have hto := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f) (Lp.eLpNorm_ne_top w)) hmul
  rwa [ENNReal.toReal_mul] at hto

private def coordPartialW1p {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (u : TauCeti.Wkp volume Omega 2 2) (i : Fin N) :
    TauCeti.W1p volume Omega 2 :=
  let pr : (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) →L[ℝ]
      EuclideanSpace ℝ (Fin N) :=
    LinearMap.mkContinuous
      { toFun := fun T ↦ T.adjoint (EuclideanSpace.single i 1)
        map_add' := fun T₁ T₂ ↦ by simp
        map_smul' := fun c T ↦ by simp }
      1
      fun T ↦ by
        rw [one_mul]
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        rw [ContinuousLinearMap.adjoint.norm_map]
        exact mul_le_of_le_one_right (norm_nonneg _) (by simp)
  have hwd : TauCeti.HasWeakFDerivOn volume Omega
      (((innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).compLpL 2
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))))
        (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u)))
      (fun x ↦ innerSL ℝ ((pr.compLpL 2
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))
        (TauCeti.Wkp.iteratedGradient 1 u)) x)) := by
    have h0 := TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient 0 u
    rw [TauCeti.Wkp.iteratedGradient_zero, ← TauCeti.Wkp.firstOrder_one] at h0
    have hcomp := (h0.clm_comp (innerSL ℝ (EuclideanSpace.single i (1 : ℝ)))).congr_ae (by
      filter_upwards [ContinuousLinearMap.coeFn_compLpL
        (innerSL ℝ (EuclideanSpace.single i (1 : ℝ)))
        (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u))] with x hx
      rw [hx.symm])
    refine hcomp.congr_ae_deriv ?_
    filter_upwards [ContinuousLinearMap.coeFn_compLpL pr
      (TauCeti.Wkp.iteratedGradient 1 u)] with x hx
    rw [hx]; ext v; simp [pr, ContinuousLinearMap.adjoint_inner_left]
  TauCeti.W1p.mk _ _ hwd

/-- Every `u ∈ W^{2,2}(Ω)` has `L^4(Ω)` first gradient on bounded convex `Ω ⊂ ℝ^N` (`N ∈ {2,3}`).
-/
lemma memLp_grad_wkp2_l4 {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (u : TauCeti.Wkp volume Omega 2 2) :
    MemLp (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u)) 4
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) := by
  have hcoord : ∀ i : Fin N,
      MemLp (fun x ↦ TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x i) 4
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) := by
    intro i
    have hae : TauCeti.W1p.value (coordPartialW1p u i)
        =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))]
        fun x ↦ TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x i := by
      dsimp only [coordPartialW1p]; rw [TauCeti.W1p.value_mk]
      filter_upwards [ContinuousLinearMap.coeFn_compLpL
        (innerSL ℝ (EuclideanSpace.single i (1 : ℝ)))
        (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u))] with x hx
      rw [hx]; simp [EuclideanSpace.inner_single_left]
    exact (memLp_value_l4_of_convex hN hbdd hconv (coordPartialW1p u i)).ae_eq hae
  have hsum : ∀ s : Finset (Fin N), MemLp (fun x ↦ ∑ i ∈ s,
      (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x i) •
        EuclideanSpace.single i (1 : ℝ)) 4
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have ha_mem : MemLp (fun x ↦
          (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x a) •
            EuclideanSpace.single a (1 : ℝ)) 4
          (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) :=
        (hcoord a).norm.mono' ((hcoord a).aestronglyMeasurable.smul_const _)
          (Filter.Eventually.of_forall fun x ↦ by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_of_le_one_right (abs_nonneg _) (by simp))
      simp only [Finset.sum_insert ha]; exact ha_mem.add ih
  refine (hsum Finset.univ).ae_eq (Filter.Eventually.of_forall fun x ↦ ?_)
  ext j; simp [Pi.single_apply]

/-- Continuous Sobolev embedding `W^{1,2}(Ω) →L[ℝ] L^4(Ω)` on bounded convex `Ω ⊂ ℝ^N`. -/
def w1pValueL4L {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N)))) :
    TauCeti.W1p volume Omega 2 →L[ℝ]
      Lp ℝ 4 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) :=
  let C := Classical.choose (exists_h1_l4_bound hN hbdd hconv)
  have hC := Classical.choose_spec (exists_h1_l4_bound hN hbdd hconv)
  LinearMap.mkContinuous
    { toFun := fun z ↦
        (memLp_value_l4_of_convex hN hbdd hconv z).toLp (TauCeti.W1p.value z)
      map_add' := fun z₁ z₂ ↦ by
        refine (MemLp.toLp_congr _ _ ?_).trans
          (MemLp.toLp_add (memLp_value_l4_of_convex hN hbdd hconv z₁)
            (memLp_value_l4_of_convex hN hbdd hconv z₂))
        rw [w1p_value_add]; exact Lp.coeFn_add _ _
      map_smul' := fun c z ↦ by
        refine (MemLp.toLp_congr _ _ ?_).trans
          (MemLp.toLp_const_smul c (memLp_value_l4_of_convex hN hbdd hconv z))
        have hv : TauCeti.W1p.value (c • z) = c • TauCeti.W1p.value z := by
          simp only [← TauCeti.W1p.valueL_apply, map_smul]
        rw [hv]; exact Lp.coeFn_smul c _ }
    C
    fun z ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_def]
      rw [eLpNorm_congr_ae (MemLp.coeFn_toLp _)]; exact hC.2 z

/-- Almost-everywhere evaluation of `w1pValueL4L`. -/
lemma w1pValueL4L_apply_ae {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (z : TauCeti.W1p volume Omega 2) :
    ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))),
      (w1pValueL4L hN hbdd hconv z) x = TauCeti.W1p.value z x :=
  MemLp.coeFn_toLp (memLp_value_l4_of_convex hN hbdd hconv z)

/-- Continuous gradient embedding `W^{2,2}(Ω) →L[ℝ] L^4(Ω; ℝ^N)` on bounded convex `Ω`. -/
def wkp2GradL4L {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N)))) :
    TauCeti.Wkp volume Omega 2 2 →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin N)) 4
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) :=
  let C := Classical.choose (exists_grad_wkp2_l4_bound hN hbdd hconv)
  have hC := Classical.choose_spec (exists_grad_wkp2_l4_bound hN hbdd hconv)
  LinearMap.mkContinuous
    { toFun := fun u ↦
        (memLp_grad_wkp2_l4 hN hbdd hconv u).toLp
          (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u))
      map_add' := fun u₁ u₂ ↦ by
        refine (MemLp.toLp_congr _ _ ?_).trans
          (MemLp.toLp_add (memLp_grad_wkp2_l4 hN hbdd hconv u₁)
            (memLp_grad_wkp2_l4 hN hbdd hconv u₂))
        have hg : TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 (u₁ + u₂)) =
            TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u₁) +
              TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u₂) := by
          simp only [← TauCeti.Wkp.firstOrderL_apply, ← TauCeti.W1p.gradientL_apply, map_add]
        rw [hg]; exact Lp.coeFn_add _ _
      map_smul' := fun c u ↦ by
        refine (MemLp.toLp_congr _ _ ?_).trans
          (MemLp.toLp_const_smul c (memLp_grad_wkp2_l4 hN hbdd hconv u))
        have hg : TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 (c • u)) =
            c • TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) := by
          simp only [← TauCeti.Wkp.firstOrderL_apply, ← TauCeti.W1p.gradientL_apply, map_smul]
        rw [hg]; exact Lp.coeFn_smul c _ }
    C
    fun u ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_def]
      rw [eLpNorm_congr_ae (MemLp.coeFn_toLp _)]; exact hC.2 u

/-- Almost-everywhere evaluation of `wkp2GradL4L`. -/
lemma wkp2GradL4L_apply_ae {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (u : TauCeti.Wkp volume Omega 2 2) :
    ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))),
      (wkp2GradL4L hN hbdd hconv u) x =
        TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x :=
  MemLp.coeFn_toLp (memLp_grad_wkp2_l4 hN hbdd hconv u)

/-- Almost-everywhere identification of `lp4SmulL2` applied to scalar `W^{1,2}` value and `W^{2,2}`
gradient. -/
lemma lp4SmulL2_drift_ae {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (c : ℝ) (z : TauCeti.W1p volume Omega 2) (u : TauCeti.Wkp volume Omega 2 2) :
    (lp4SmulL2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))
        (c • w1pValueL4L hN hbdd hconv z) (wkp2GradL4L hN hbdd hconv u) :
        EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))]
      fun x ↦ (c * TauCeti.W1p.value z x) •
        TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x := by
  filter_upwards [lp4SmulL2_apply_ae (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))
      (c • w1pValueL4L hN hbdd hconv z) (wkp2GradL4L hN hbdd hconv u),
    Lp.coeFn_smul c (w1pValueL4L hN hbdd hconv z),
    w1pValueL4L_apply_ae hN hbdd hconv z,
    wkp2GradL4L_apply_ae hN hbdd hconv u] with x hx1 hx2 hx3 hx4
  rw [hx1, hx2, Pi.smul_apply, smul_eq_mul, hx3, hx4]

/-- Weak-form evaluation of `TauCeti.W1p0.divergencePairing 2 2 (0, F)` against an a.e.
representative `f`. -/
lemma divergencePairing_zero_snd_apply {N : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin N))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (F : Lp (EuclideanSpace ℝ (Fin N)) 2 (mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))))
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (hf : (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
      =ᵐ[mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))] f)
    (φ : TauCeti.W1p0 mu Omega 2) :
    TauCeti.W1p0.divergencePairing 2 2 (0, F) φ =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        ⟪f x, TauCeti.W1p.gradient (φ : TauCeti.W1p mu Omega 2) x⟫_ℝ ∂mu := by
  rw [TauCeti.W1p0.divergencePairing_apply]
  have h0 : ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
      (0 : Lp ℝ 2 (mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))) x *
        TauCeti.W1p.value (φ : TauCeti.W1p mu Omega 2) x ∂mu =
      ∫ _x in (Omega : Set (EuclideanSpace ℝ (Fin N))), (0 : ℝ) ∂mu := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_zero ℝ 2
      (mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))] with x hx
    rw [hx, Pi.zero_apply, zero_mul]
  rw [h0, integral_zero, zero_add]
  refine integral_congr_ae (hf.mono fun x hx ↦ ?_)
  dsimp only; rw [hx]

/-- `H^{-1}` norm bound for `TauCeti.W1p0.divergencePairing 2 2 (0, F)`. -/
lemma norm_divergencePairing_zero_snd {N : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin N))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (F : Lp (EuclideanSpace ℝ (Fin N)) 2 (mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))) :
    ‖TauCeti.W1p0.divergencePairing (mu := mu) (Omega := Omega) 2 2
      ((0 : Lp ℝ 2 (mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))), F)‖ ≤
      ‖TauCeti.W1p0.divergencePairing (mu := mu) (Omega := Omega) 2 2‖ * ‖F‖ := by
  have hle :=
    (TauCeti.W1p0.divergencePairing (mu := mu) (Omega := Omega) 2 2).le_opNorm
      ((0 : Lp ℝ 2 (mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))), F)
  have hnorm :
      ‖((0 : Lp ℝ 2 (mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))), F)‖ = ‖F‖ := by
    simp [Prod.norm_def]
  rwa [hnorm] at hle

end BilinearLpInfrastructure

/-! ### Section 3: Fundamental Drift-Diffusion Mapping $F$ (`Definition 3.1`, `Lemma 3.1`) -/

section DriftDiffusionOperator

variable {N : ℕ} (hN : N = 2 ∨ N = 3)
  {Omega : Opens (EuclideanSpace ℝ (Fin N))}
  (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
  (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))

/-- First component $F_1(\rho, \sigma, \tau; \lambda) = -\Delta u + \lambda (n - p) - D \in
L^2(\Omega)$ of the drift-diffusion operator (`Definition 3.1`, `\label{sys11}`). -/
@[expose]
def driftDiffusionF1 (P : DriftDiffusionParams N Omega)
    (h : DriftDiffusionState N Omega) (lam : ℝ) :
    Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) :=
  -wkpLaplacian ((h.1 : TauCeti.Wkp volume Omega 2 2) + P.a_u) +
    lam • (TauCeti.W1p.value ((h.2.1 : TauCeti.W1p volume Omega 2) + P.a_n) -
      TauCeti.W1p.value ((h.2.2 : TauCeti.W1p volume Omega 2) + P.a_p)) -
    P.dopingL2 hbdd

/-- Explicit formula for `driftDiffusionF1`. -/
@[simp]
theorem driftDiffusionF1_apply (P : DriftDiffusionParams N Omega)
    (h : DriftDiffusionState N Omega) (lam : ℝ) :
    driftDiffusionF1 hbdd P h lam =
      -wkpLaplacian ((h.1 : TauCeti.Wkp volume Omega 2 2) + P.a_u) +
        lam • (TauCeti.W1p.value ((h.2.1 : TauCeti.W1p volume Omega 2) + P.a_n) -
          TauCeti.W1p.value ((h.2.2 : TauCeti.W1p volume Omega 2) + P.a_p)) -
        P.dopingL2 hbdd :=
  rfl

/-- Second component $F_2(\rho, \sigma, \tau) = -\nabla \cdot (d_n \nabla n - c_n n \nabla u) \in
H^{-1}(\Omega)$ of the drift-diffusion operator (`Definition 3.1`, `\label{sys11}`). -/
def driftDiffusionF2 (P : DriftDiffusionParams N Omega)
    (h : DriftDiffusionState N Omega) :
    StrongDual ℝ (TauCeti.W1p0 volume Omega 2) :=
  TauCeti.W1p0.divergencePairing 2 2
    (0, P.d_n • TauCeti.W1p.gradient ((h.2.1 : TauCeti.W1p volume Omega 2) + P.a_n) -
      lp4SmulL2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))
        (P.c_n • w1pValueL4L hN hbdd hconv ((h.2.1 : TauCeti.W1p volume Omega 2) + P.a_n))
        (wkp2GradL4L hN hbdd hconv ((h.1 : TauCeti.Wkp volume Omega 2 2) + P.a_u)))

private lemma driftDiffusionF2_eq (P : DriftDiffusionParams N Omega)
    (h : DriftDiffusionState N Omega) :
    driftDiffusionF2 hN hbdd hconv P h =
      TauCeti.W1p0.divergencePairing 2 2
        (0, P.d_n • TauCeti.W1p.gradient ((h.2.1 : TauCeti.W1p volume Omega 2) + P.a_n) -
          lp4SmulL2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))
            (P.c_n • w1pValueL4L hN hbdd hconv ((h.2.1 : TauCeti.W1p volume Omega 2) + P.a_n))
            (wkp2GradL4L hN hbdd hconv ((h.1 : TauCeti.Wkp volume Omega 2 2) + P.a_u))) :=
  rfl

/-- Weak-form evaluation of `driftDiffusionF2` on a test function `φ ∈ H^1_0(Ω)` (`Lemma 3.1`). -/
@[simp]
theorem driftDiffusionF2_apply (P : DriftDiffusionParams N Omega)
    (h : DriftDiffusionState N Omega) (φ : TauCeti.W1p0 volume Omega 2) :
    driftDiffusionF2 hN hbdd hconv P h φ =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        ⟪P.d_n • TauCeti.W1p.gradient ((h.2.1 : TauCeti.W1p volume Omega 2) + P.a_n) x -
            (P.c_n * TauCeti.W1p.value ((h.2.1 : TauCeti.W1p volume Omega 2) + P.a_n) x) •
              TauCeti.W1p.gradient
                (TauCeti.Wkp.firstOrder 1 ((h.1 : TauCeti.Wkp volume Omega 2 2) + P.a_u)) x,
          TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2) x⟫_ℝ := by
  refine divergencePairing_zero_snd_apply _ _ ?_ φ
  generalize (h.1 : TauCeti.Wkp volume Omega 2 2) + P.a_u = u
  generalize (h.2.1 : TauCeti.W1p volume Omega 2) + P.a_n = n
  exact (Lp.coeFn_sub (P.d_n • TauCeti.W1p.gradient n) _).trans
    ((Lp.coeFn_smul P.d_n (TauCeti.W1p.gradient n)).fun_sub
      (lp4SmulL2_drift_ae hN hbdd hconv P.c_n n u))

/-- Third component $F_3(\rho, \sigma, \tau) = -\nabla \cdot (d_p \nabla p + c_p p \nabla u) \in
H^{-1}(\Omega)$ of the drift-diffusion operator (`Definition 3.1`, `\label{sys11}`). -/
def driftDiffusionF3 (P : DriftDiffusionParams N Omega)
    (h : DriftDiffusionState N Omega) :
    StrongDual ℝ (TauCeti.W1p0 volume Omega 2) :=
  TauCeti.W1p0.divergencePairing 2 2
    (0, P.d_p • TauCeti.W1p.gradient ((h.2.2 : TauCeti.W1p volume Omega 2) + P.a_p) +
      lp4SmulL2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))
        (P.c_p • w1pValueL4L hN hbdd hconv ((h.2.2 : TauCeti.W1p volume Omega 2) + P.a_p))
        (wkp2GradL4L hN hbdd hconv ((h.1 : TauCeti.Wkp volume Omega 2 2) + P.a_u)))

private lemma driftDiffusionF3_eq (P : DriftDiffusionParams N Omega)
    (h : DriftDiffusionState N Omega) :
    driftDiffusionF3 hN hbdd hconv P h =
      TauCeti.W1p0.divergencePairing 2 2
        (0, P.d_p • TauCeti.W1p.gradient ((h.2.2 : TauCeti.W1p volume Omega 2) + P.a_p) +
          lp4SmulL2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))
            (P.c_p • w1pValueL4L hN hbdd hconv ((h.2.2 : TauCeti.W1p volume Omega 2) + P.a_p))
            (wkp2GradL4L hN hbdd hconv ((h.1 : TauCeti.Wkp volume Omega 2 2) + P.a_u))) :=
  rfl

/-- Weak-form evaluation of `driftDiffusionF3` on a test function `ψ ∈ H^1_0(Ω)` (`Lemma 3.1`). -/
@[simp]
theorem driftDiffusionF3_apply (P : DriftDiffusionParams N Omega)
    (h : DriftDiffusionState N Omega) (ψ : TauCeti.W1p0 volume Omega 2) :
    driftDiffusionF3 hN hbdd hconv P h ψ =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        ⟪P.d_p • TauCeti.W1p.gradient ((h.2.2 : TauCeti.W1p volume Omega 2) + P.a_p) x +
            (P.c_p * TauCeti.W1p.value ((h.2.2 : TauCeti.W1p volume Omega 2) + P.a_p) x) •
              TauCeti.W1p.gradient
                (TauCeti.Wkp.firstOrder 1 ((h.1 : TauCeti.Wkp volume Omega 2 2) + P.a_u)) x,
          TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Omega 2) x⟫_ℝ := by
  refine divergencePairing_zero_snd_apply _ _ ?_ ψ
  generalize (h.1 : TauCeti.Wkp volume Omega 2 2) + P.a_u = u
  generalize (h.2.2 : TauCeti.W1p volume Omega 2) + P.a_p = p
  exact (Lp.coeFn_add (P.d_p • TauCeti.W1p.gradient p) _).trans
    ((Lp.coeFn_smul P.d_p (TauCeti.W1p.gradient p)).fun_add
      (lp4SmulL2_drift_ae hN hbdd hconv P.c_p p u))

/-- The fundamental steady drift-diffusion mapping $F : \mathcal{H} \times \mathbb{R} \to
\mathcal{G}$ (`Definition 3.1`, `\label{sys11}`, `Lemma 3.1`). -/
@[expose]
def driftDiffusionF (P : DriftDiffusionParams N Omega)
    (h : DriftDiffusionState N Omega) (lam : ℝ) :
    DriftDiffusionCodomain N Omega :=
  (driftDiffusionF1 hbdd P h lam,
    driftDiffusionF2 hN hbdd hconv P h,
    driftDiffusionF3 hN hbdd hconv P h)

/-- Unfolded tuple characterization of `driftDiffusionF`. -/
theorem driftDiffusionF_def (P : DriftDiffusionParams N Omega)
    (h : DriftDiffusionState N Omega) (lam : ℝ) :
    driftDiffusionF hN hbdd hconv P h lam =
      (driftDiffusionF1 hbdd P h lam,
        driftDiffusionF2 hN hbdd hconv P h,
        driftDiffusionF3 hN hbdd hconv P h) :=
  rfl

/-! ### Section 4: Partial Fréchet Derivatives $F_h$ and $F_\lambda$ (`Lemmas 3.2–3.3`) -/

private def stateFstWkpL (N : ℕ) (Omega : Opens (EuclideanSpace ℝ (Fin N))) :
    DriftDiffusionState N Omega →L[ℝ] TauCeti.Wkp volume Omega 2 2 :=
  TauCeti.PDE.DirichletW2p.zeroTraceW2pSubtypeL.comp (ContinuousLinearMap.fst ℝ _ _)

private def stateSndW1pL (N : ℕ) (Omega : Opens (EuclideanSpace ℝ (Fin N))) :
    DriftDiffusionState N Omega →L[ℝ] TauCeti.W1p volume Omega 2 :=
  (TauCeti.w1p0Submodule volume Omega 2).toSubmodule.subtypeL.comp
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))

private def stateThdW1pL (N : ℕ) (Omega : Opens (EuclideanSpace ℝ (Fin N))) :
    DriftDiffusionState N Omega →L[ℝ] TauCeti.W1p volume Omega 2 :=
  (TauCeti.w1p0Submodule volume Omega 2).toSubmodule.subtypeL.comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))

private def driftDiffusionFlux2L (P : DriftDiffusionParams N Omega)
    (h : DriftDiffusionState N Omega) :
    DriftDiffusionState N Omega →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin N)) 2
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) :=
  P.d_n • (TauCeti.W1p.gradientL.comp (stateSndW1pL N Omega)) -
    ((lp4SmulL2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))).flip
      (wkp2GradL4L hN hbdd hconv ((h.1 : TauCeti.Wkp volume Omega 2 2) + P.a_u))).comp
      (P.c_n • ((w1pValueL4L hN hbdd hconv).comp (stateSndW1pL N Omega))) -
    (lp4SmulL2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) (P.c_n •
      w1pValueL4L hN hbdd hconv ((h.2.1 : TauCeti.W1p volume Omega 2) + P.a_n))).comp
      ((wkp2GradL4L hN hbdd hconv).comp (stateFstWkpL N Omega))

private lemma driftDiffusionFlux2L_apply (P : DriftDiffusionParams N Omega)
    (h h' : DriftDiffusionState N Omega) :
    driftDiffusionFlux2L hN hbdd hconv P h h' =
      P.d_n • TauCeti.W1p.gradient (h'.2.1 : TauCeti.W1p volume Omega 2) -
        lp4SmulL2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))
          (P.c_n • w1pValueL4L hN hbdd hconv (h'.2.1 : TauCeti.W1p volume Omega 2))
          (wkp2GradL4L hN hbdd hconv ((h.1 : TauCeti.Wkp volume Omega 2 2) + P.a_u)) -
        lp4SmulL2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))
          (P.c_n • w1pValueL4L hN hbdd hconv ((h.2.1 : TauCeti.W1p volume Omega 2) + P.a_n))
          (wkp2GradL4L hN hbdd hconv (h'.1 : TauCeti.Wkp volume Omega 2 2)) := by
  simp only [driftDiffusionFlux2L, sub_apply, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.flip_apply, stateSndW1pL, stateFstWkpL,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    Submodule.subtypeL_apply, TauCeti.W1p.gradientL_apply]
  rw [TauCeti.PDE.DirichletW2p.zeroTraceW2pSubtypeL_apply]

private def driftDiffusionFlux3L (P : DriftDiffusionParams N Omega)
    (h : DriftDiffusionState N Omega) :
    DriftDiffusionState N Omega →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin N)) 2
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) :=
  P.d_p • (TauCeti.W1p.gradientL.comp (stateThdW1pL N Omega)) +
    ((lp4SmulL2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))).flip
      (wkp2GradL4L hN hbdd hconv ((h.1 : TauCeti.Wkp volume Omega 2 2) + P.a_u))).comp
      (P.c_p • ((w1pValueL4L hN hbdd hconv).comp (stateThdW1pL N Omega))) +
    (lp4SmulL2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) (P.c_p •
      w1pValueL4L hN hbdd hconv ((h.2.2 : TauCeti.W1p volume Omega 2) + P.a_p))).comp
      ((wkp2GradL4L hN hbdd hconv).comp (stateFstWkpL N Omega))

private lemma driftDiffusionFlux3L_apply (P : DriftDiffusionParams N Omega)
    (h h' : DriftDiffusionState N Omega) :
    driftDiffusionFlux3L hN hbdd hconv P h h' =
      P.d_p • TauCeti.W1p.gradient (h'.2.2 : TauCeti.W1p volume Omega 2) +
        lp4SmulL2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))
          (P.c_p • w1pValueL4L hN hbdd hconv (h'.2.2 : TauCeti.W1p volume Omega 2))
          (wkp2GradL4L hN hbdd hconv ((h.1 : TauCeti.Wkp volume Omega 2 2) + P.a_u)) +
        lp4SmulL2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))
          (P.c_p • w1pValueL4L hN hbdd hconv ((h.2.2 : TauCeti.W1p volume Omega 2) + P.a_p))
          (wkp2GradL4L hN hbdd hconv (h'.1 : TauCeti.Wkp volume Omega 2 2)) := by
  simp only [driftDiffusionFlux3L, add_apply, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.flip_apply, stateThdW1pL, stateFstWkpL,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    Submodule.subtypeL_apply, TauCeti.W1p.gradientL_apply]
  rw [TauCeti.PDE.DirichletW2p.zeroTraceW2pSubtypeL_apply]

private def driftDiffusionFh1L (lam : ℝ) :
    DriftDiffusionState N Omega →L[ℝ]
      Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) :=
  -(wkpLaplacianL N Omega).comp (stateFstWkpL N Omega) +
    lam • (TauCeti.W1p.valueL.comp (stateSndW1pL N Omega) -
      TauCeti.W1p.valueL.comp (stateThdW1pL N Omega))

private def driftDiffusionFh2L (P : DriftDiffusionParams N Omega)
    (h : DriftDiffusionState N Omega) :
    DriftDiffusionState N Omega →L[ℝ] StrongDual ℝ (TauCeti.W1p0 volume Omega 2) :=
  (TauCeti.W1p0.divergencePairing 2 2).comp
    ((ContinuousLinearMap.inr ℝ
      (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))))
      (Lp (EuclideanSpace ℝ (Fin N)) 2
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))))).comp
      (driftDiffusionFlux2L hN hbdd hconv P h))

private def driftDiffusionFh3L (P : DriftDiffusionParams N Omega)
    (h : DriftDiffusionState N Omega) :
    DriftDiffusionState N Omega →L[ℝ] StrongDual ℝ (TauCeti.W1p0 volume Omega 2) :=
  (TauCeti.W1p0.divergencePairing 2 2).comp
    ((ContinuousLinearMap.inr ℝ
      (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))))
      (Lp (EuclideanSpace ℝ (Fin N)) 2
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))))).comp
      (driftDiffusionFlux3L hN hbdd hconv P h))

private def driftDiffusionFhImpl (P : DriftDiffusionParams N Omega)
    (h : DriftDiffusionState N Omega) (lam : ℝ) :
    DriftDiffusionState N Omega →L[ℝ] DriftDiffusionCodomain N Omega :=
  (driftDiffusionFh1L (N := N) (Omega := Omega) lam).prod
    ((driftDiffusionFh2L hN hbdd hconv P h).prod (driftDiffusionFh3L hN hbdd hconv P h))

/-- Partial Fréchet derivative $F_h(h, \lambda) : \mathcal{H} \to_L \mathcal{G}$ of $F$ with
respect to the state $h = (\rho, \sigma, \tau)$ (`Lemma 3.2`, `\label{Fh}`, `\label{der1}`). -/
def driftDiffusionFh (P : DriftDiffusionParams N Omega)
    (h : DriftDiffusionState N Omega) (lam : ℝ) :
    DriftDiffusionState N Omega →L[ℝ] DriftDiffusionCodomain N Omega :=
  driftDiffusionFhImpl hN hbdd hconv P h lam

/-- Explicit formula for the first component of `driftDiffusionFh` (`\label{der1}`). -/
theorem driftDiffusionFh_fst_apply (P : DriftDiffusionParams N Omega)
    (h : DriftDiffusionState N Omega) (lam : ℝ) (h' : DriftDiffusionState N Omega) :
    (driftDiffusionFh hN hbdd hconv P h lam h').1 =
      -wkpLaplacian (h'.1 : TauCeti.Wkp volume Omega 2 2) +
        lam • (TauCeti.W1p.value (h'.2.1 : TauCeti.W1p volume Omega 2) -
          TauCeti.W1p.value (h'.2.2 : TauCeti.W1p volume Omega 2)) := by
  simp only [driftDiffusionFh, driftDiffusionFhImpl, driftDiffusionFh1L,
    ContinuousLinearMap.prod_apply, add_apply, neg_apply, smul_apply, sub_apply,
    ContinuousLinearMap.comp_apply, stateFstWkpL, stateSndW1pL, stateThdW1pL,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Submodule.subtypeL_apply,
    TauCeti.W1p.valueL_apply]
  rw [TauCeti.PDE.DirichletW2p.zeroTraceW2pSubtypeL_apply, wkpLaplacianL_apply]

private lemma driftDiffusionFh_snd_fst_eq (P : DriftDiffusionParams N Omega)
    (h : DriftDiffusionState N Omega) (lam : ℝ) (h' : DriftDiffusionState N Omega) :
    (driftDiffusionFh hN hbdd hconv P h lam h').2.1 =
      TauCeti.W1p0.divergencePairing 2 2 (0, driftDiffusionFlux2L hN hbdd hconv P h h') :=
  rfl

private lemma driftDiffusionFh_snd_snd_eq (P : DriftDiffusionParams N Omega)
    (h : DriftDiffusionState N Omega) (lam : ℝ) (h' : DriftDiffusionState N Omega) :
    (driftDiffusionFh hN hbdd hconv P h lam h').2.2 =
      TauCeti.W1p0.divergencePairing 2 2 (0, driftDiffusionFlux3L hN hbdd hconv P h h') :=
  rfl

private lemma flux2_ae_eq (P : DriftDiffusionParams N Omega)
    (u ρ' : TauCeti.Wkp volume Omega 2 2) (n σ' : TauCeti.W1p volume Omega 2) :
    ((P.d_n • TauCeti.W1p.gradient σ' -
        lp4SmulL2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))
          (P.c_n • w1pValueL4L hN hbdd hconv σ') (wkp2GradL4L hN hbdd hconv u) -
        lp4SmulL2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))
          (P.c_n • w1pValueL4L hN hbdd hconv n) (wkp2GradL4L hN hbdd hconv ρ') :
        Lp (EuclideanSpace ℝ (Fin N)) 2
          (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))) :
        EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))]
      fun x ↦ P.d_n • TauCeti.W1p.gradient σ' x -
        (P.c_n * TauCeti.W1p.value σ' x) •
          TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x -
        (P.c_n * TauCeti.W1p.value n x) •
          TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ') x := by
  have h1 := (Lp.coeFn_sub (P.d_n • TauCeti.W1p.gradient σ') _).trans
    ((Lp.coeFn_smul P.d_n (TauCeti.W1p.gradient σ')).fun_sub
      (lp4SmulL2_drift_ae hN hbdd hconv P.c_n σ' u))
  exact (Lp.coeFn_sub _ _).trans (h1.fun_sub (lp4SmulL2_drift_ae hN hbdd hconv P.c_n n ρ'))

private lemma flux3_ae_eq (P : DriftDiffusionParams N Omega)
    (u ρ' : TauCeti.Wkp volume Omega 2 2) (p τ' : TauCeti.W1p volume Omega 2) :
    ((P.d_p • TauCeti.W1p.gradient τ' +
        lp4SmulL2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))
          (P.c_p • w1pValueL4L hN hbdd hconv τ') (wkp2GradL4L hN hbdd hconv u) +
        lp4SmulL2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))
          (P.c_p • w1pValueL4L hN hbdd hconv p) (wkp2GradL4L hN hbdd hconv ρ') :
        Lp (EuclideanSpace ℝ (Fin N)) 2
          (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))) :
        EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))]
      fun x ↦ P.d_p • TauCeti.W1p.gradient τ' x +
        (P.c_p * TauCeti.W1p.value τ' x) •
          TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x +
        (P.c_p * TauCeti.W1p.value p x) •
          TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ') x := by
  have h1 := (Lp.coeFn_add (P.d_p • TauCeti.W1p.gradient τ') _).trans
    ((Lp.coeFn_smul P.d_p (TauCeti.W1p.gradient τ')).fun_add
      (lp4SmulL2_drift_ae hN hbdd hconv P.c_p τ' u))
  exact (Lp.coeFn_add _ _).trans (h1.fun_add (lp4SmulL2_drift_ae hN hbdd hconv P.c_p p ρ'))

/-- Weak-form evaluation of the second component of `driftDiffusionFh` (`\label{der1}`). -/
theorem driftDiffusionFh_snd_fst_apply (P : DriftDiffusionParams N Omega)
    (h : DriftDiffusionState N Omega) (lam : ℝ)
    (h' : DriftDiffusionState N Omega) (φ : TauCeti.W1p0 volume Omega 2) :
    (driftDiffusionFh hN hbdd hconv P h lam h').2.1 φ =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        ⟪P.d_n • TauCeti.W1p.gradient (h'.2.1 : TauCeti.W1p volume Omega 2) x -
            (P.c_n * TauCeti.W1p.value (h'.2.1 : TauCeti.W1p volume Omega 2) x) •
              TauCeti.W1p.gradient
                (TauCeti.Wkp.firstOrder 1 ((h.1 : TauCeti.Wkp volume Omega 2 2) + P.a_u)) x -
            (P.c_n * TauCeti.W1p.value ((h.2.1 : TauCeti.W1p volume Omega 2) + P.a_n) x) •
              TauCeti.W1p.gradient
                (TauCeti.Wkp.firstOrder 1 (h'.1 : TauCeti.Wkp volume Omega 2 2)) x,
          TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2) x⟫_ℝ :=
  divergencePairing_zero_snd_apply (driftDiffusionFlux2L hN hbdd hconv P h h') _
    ((Filter.EventuallyEq.of_eq (congrArg
      (fun F : Lp (EuclideanSpace ℝ (Fin N)) 2 _ ↦
        (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)))
      (driftDiffusionFlux2L_apply hN hbdd hconv P h h'))).trans
      (flux2_ae_eq hN hbdd hconv P _ _ _ _)) φ

/-- Weak-form evaluation of the third component of `driftDiffusionFh` (`\label{der1}`). -/
theorem driftDiffusionFh_snd_snd_apply (P : DriftDiffusionParams N Omega)
    (h : DriftDiffusionState N Omega) (lam : ℝ)
    (h' : DriftDiffusionState N Omega) (ψ : TauCeti.W1p0 volume Omega 2) :
    (driftDiffusionFh hN hbdd hconv P h lam h').2.2 ψ =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        ⟪P.d_p • TauCeti.W1p.gradient (h'.2.2 : TauCeti.W1p volume Omega 2) x +
            (P.c_p * TauCeti.W1p.value (h'.2.2 : TauCeti.W1p volume Omega 2) x) •
              TauCeti.W1p.gradient
                (TauCeti.Wkp.firstOrder 1 ((h.1 : TauCeti.Wkp volume Omega 2 2) + P.a_u)) x +
            (P.c_p * TauCeti.W1p.value ((h.2.2 : TauCeti.W1p volume Omega 2) + P.a_p) x) •
              TauCeti.W1p.gradient
                (TauCeti.Wkp.firstOrder 1 (h'.1 : TauCeti.Wkp volume Omega 2 2)) x,
          TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Omega 2) x⟫_ℝ :=
  divergencePairing_zero_snd_apply (driftDiffusionFlux3L hN hbdd hconv P h h') _
    ((Filter.EventuallyEq.of_eq (congrArg
      (fun F : Lp (EuclideanSpace ℝ (Fin N)) 2 _ ↦
        (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)))
      (driftDiffusionFlux3L_apply hN hbdd hconv P h h'))).trans
      (flux3_ae_eq hN hbdd hconv P _ _ _ _)) ψ

private lemma lp4SmulL2_add_add {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure α) (c : ℝ)
    (v₁ v₂ : Lp ℝ 4 μ) (g₁ g₂ : Lp E 4 μ) :
    lp4SmulL2 μ (c • (v₁ + v₂)) (g₁ + g₂) =
      lp4SmulL2 μ (c • v₁) g₁ + lp4SmulL2 μ (c • v₂) g₁ +
        lp4SmulL2 μ (c • v₁) g₂ + lp4SmulL2 μ (c • v₂) g₂ := by
  rw [smul_add, map_add, map_add, add_apply, add_apply]; abel

private lemma norm_divP_lp4_smul_le {c : ℝ} (hc : 0 < c)
    (divP : (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) ×
      Lp (EuclideanSpace ℝ (Fin N)) 2
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))) →L[ℝ]
      StrongDual ℝ (TauCeti.W1p0 volume Omega 2))
    (hdiv : ∀ y, ‖divP (0, y)‖ ≤ ‖divP‖ * ‖y‖)
    (vL4 : TauCeti.W1p volume Omega 2 →L[ℝ]
      Lp ℝ 4 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))))
    (gL4 : TauCeti.Wkp volume Omega 2 2 →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin N)) 4
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))))
    (s : TauCeti.W1p volume Omega 2) (r : TauCeti.Wkp volume Omega 2 2) :
    ‖divP (0, lp4SmulL2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))
        (c • vL4 s) (gL4 r))‖ ≤
      ‖divP‖ * c * ‖vL4‖ * ‖gL4‖ * (‖s‖ * ‖r‖) := by
  have h0 : ‖lp4SmulL2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))
      (c • vL4 s) (gL4 r)‖ ≤ c * ‖vL4 s‖ * ‖gL4 r‖ := by
    have hle := norm_lp4SmulL2_le (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))
      (c • vL4 s) (gL4 r)
    rw [norm_smul, Real.norm_of_nonneg hc.le] at hle
    exact hle
  have h1 : ‖divP (0, lp4SmulL2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))
      (c • vL4 s) (gL4 r))‖ ≤ ‖divP‖ * (c * ‖vL4 s‖ * ‖gL4 r‖) :=
    (hdiv _).trans (mul_le_mul_of_nonneg_left h0 (norm_nonneg divP))
  have hvs : c * ‖vL4 s‖ ≤ c * (‖vL4‖ * ‖s‖) :=
    mul_le_mul_of_nonneg_left (vL4.le_opNorm s) hc.le
  have h2 : c * ‖vL4 s‖ * ‖gL4 r‖ ≤ c * (‖vL4‖ * ‖s‖) * (‖gL4‖ * ‖r‖) :=
    mul_le_mul hvs (gL4.le_opNorm r) (norm_nonneg _) (by positivity)
  have h3 : ‖divP (0, lp4SmulL2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))
      (c • vL4 s) (gL4 r))‖ ≤ ‖divP‖ * (c * (‖vL4‖ * ‖s‖) * (‖gL4‖ * ‖r‖)) :=
    h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg divP))
  exact h3.trans_eq (by ring)

private lemma addGroup_sub_quad_cancel {V : Type*} [AddCommGroup V]
    (a₁ a₂ b₁ b₂ d₁ d₂ : V) :
    (a₁ + a₂ - (d₁ + d₂ + b₁ + b₂)) - (a₁ - d₁) - (a₂ - d₂ - b₁) = -b₂ := by
  abel

private lemma addGroup_add_quad_cancel {V : Type*} [AddCommGroup V]
    (a₁ a₂ b₁ b₂ d₁ d₂ : V) :
    (a₁ + a₂ + (d₁ + d₂ + b₁ + b₂)) - (a₁ + d₁) - (a₂ + d₂ + b₁) = b₂ := by
  abel

private lemma scalar_quad_sum_le {A c₁ c₂ x : ℝ} (hA : 0 ≤ A)
    (hc₂ : 0 ≤ c₂) (hx : 0 ≤ x) :
    A * c₁ * x ≤ A * (c₁ + c₂) * x := by
  have h1 : A * c₁ * x + A * c₂ * x = A * (c₁ + c₂) * x := by ring
  have h2 : 0 ≤ A * c₂ * x := by positivity
  linarith

private lemma driftDiffusionF1_state_rem_zero (P : DriftDiffusionParams N Omega)
    (h h' : DriftDiffusionState N Omega) (lam : ℝ) :
    driftDiffusionF1 hbdd P (h + h') lam -
      driftDiffusionF1 hbdd P h lam -
      (driftDiffusionFh hN hbdd hconv P h lam h').1 = 0 := by
  refine (congrArg₂ (· - ·)
    (congrArg₂ (· - ·)
      (driftDiffusionF1_apply hbdd P (h + h') lam)
      (driftDiffusionF1_apply hbdd P h lam))
    (driftDiffusionFh_fst_apply hN hbdd hconv P h lam h')).trans ?_
  have hw1 : wkpLaplacian (((h + h').1 : TauCeti.Wkp volume Omega 2 2) + P.a_u) =
      wkpLaplacian ((h.1 : TauCeti.Wkp volume Omega 2 2) + P.a_u) +
        wkpLaplacian (h'.1 : TauCeti.Wkp volume Omega 2 2) :=
    (congrArg wkpLaplacian (state_add_coe1 h h' P.a_u)).trans (wkpLaplacian_add _ _)
  have hv1 : TauCeti.W1p.value (((h + h').2.1 : TauCeti.W1p volume Omega 2) + P.a_n) =
      TauCeti.W1p.value ((h.2.1 : TauCeti.W1p volume Omega 2) + P.a_n) +
        TauCeti.W1p.value (h'.2.1 : TauCeti.W1p volume Omega 2) :=
    (congrArg TauCeti.W1p.value (state_add_coe21 h h' P.a_n)).trans (w1p_value_add _ _)
  have hv2 : TauCeti.W1p.value (((h + h').2.2 : TauCeti.W1p volume Omega 2) + P.a_p) =
      TauCeti.W1p.value ((h.2.2 : TauCeti.W1p volume Omega 2) + P.a_p) +
        TauCeti.W1p.value (h'.2.2 : TauCeti.W1p volume Omega 2) :=
    (congrArg TauCeti.W1p.value (state_add_coe22 h h' P.a_p)).trans (w1p_value_add _ _)
  have hnum : (-wkpLaplacian (((h + h').1 : TauCeti.Wkp volume Omega 2 2) + P.a_u) +
      lam • (TauCeti.W1p.value (((h + h').2.1 : TauCeti.W1p volume Omega 2) + P.a_n) -
        TauCeti.W1p.value (((h + h').2.2 : TauCeti.W1p volume Omega 2) + P.a_p)) -
      P.dopingL2 hbdd) -
      (-wkpLaplacian ((h.1 : TauCeti.Wkp volume Omega 2 2) + P.a_u) +
        lam • (TauCeti.W1p.value ((h.2.1 : TauCeti.W1p volume Omega 2) + P.a_n) -
          TauCeti.W1p.value ((h.2.2 : TauCeti.W1p volume Omega 2) + P.a_p)) -
        P.dopingL2 hbdd) -
      (-wkpLaplacian (h'.1 : TauCeti.Wkp volume Omega 2 2) +
        lam • (TauCeti.W1p.value (h'.2.1 : TauCeti.W1p volume Omega 2) -
          TauCeti.W1p.value (h'.2.2 : TauCeti.W1p volume Omega 2))) =
      (-(wkpLaplacian ((h.1 : TauCeti.Wkp volume Omega 2 2) + P.a_u) +
          wkpLaplacian (h'.1 : TauCeti.Wkp volume Omega 2 2)) +
        lam • ((TauCeti.W1p.value ((h.2.1 : TauCeti.W1p volume Omega 2) + P.a_n) +
            TauCeti.W1p.value (h'.2.1 : TauCeti.W1p volume Omega 2)) -
          (TauCeti.W1p.value ((h.2.2 : TauCeti.W1p volume Omega 2) + P.a_p) +
            TauCeti.W1p.value (h'.2.2 : TauCeti.W1p volume Omega 2))) -
        P.dopingL2 hbdd) -
      (-wkpLaplacian ((h.1 : TauCeti.Wkp volume Omega 2 2) + P.a_u) +
        lam • (TauCeti.W1p.value ((h.2.1 : TauCeti.W1p volume Omega 2) + P.a_n) -
          TauCeti.W1p.value ((h.2.2 : TauCeti.W1p volume Omega 2) + P.a_p)) -
        P.dopingL2 hbdd) -
      (-wkpLaplacian (h'.1 : TauCeti.Wkp volume Omega 2 2) +
        lam • (TauCeti.W1p.value (h'.2.1 : TauCeti.W1p volume Omega 2) -
          TauCeti.W1p.value (h'.2.2 : TauCeti.W1p volume Omega 2))) :=
    congrArg (fun x ↦ (x - (-wkpLaplacian ((h.1 : TauCeti.Wkp volume Omega 2 2) + P.a_u) +
      lam • (TauCeti.W1p.value ((h.2.1 : TauCeti.W1p volume Omega 2) + P.a_n) -
        TauCeti.W1p.value ((h.2.2 : TauCeti.W1p volume Omega 2) + P.a_p)) -
      P.dopingL2 hbdd)) - (-wkpLaplacian (h'.1 : TauCeti.Wkp volume Omega 2 2) +
      lam • (TauCeti.W1p.value (h'.2.1 : TauCeti.W1p volume Omega 2) -
        TauCeti.W1p.value (h'.2.2 : TauCeti.W1p volume Omega 2))))
      (congrArg (· - P.dopingL2 hbdd)
        (congrArg₂ (· + ·) (congrArg Neg.neg hw1)
          (congrArg (lam • ·) (congrArg₂ (· - ·) hv1 hv2))))
  exact hnum.trans (lp2_f1_rem_zero _ _ _ _ _ _ _ _ _)

private lemma driftDiffusionF_rem_fst_eq (P : DriftDiffusionParams N Omega)
    (h h' : DriftDiffusionState N Omega) (lam : ℝ) :
    (driftDiffusionF hN hbdd hconv P (h + h') lam -
        driftDiffusionF hN hbdd hconv P h lam -
        driftDiffusionFh hN hbdd hconv P h lam h').1 =
      driftDiffusionF1 hbdd P (h + h') lam -
        driftDiffusionF1 hbdd P h lam -
        (driftDiffusionFh hN hbdd hconv P h lam h').1 :=
  rfl

private lemma driftDiffusionF_rem_snd_fst_eq (P : DriftDiffusionParams N Omega)
    (h h' : DriftDiffusionState N Omega) (lam : ℝ) :
    (driftDiffusionF hN hbdd hconv P (h + h') lam -
        driftDiffusionF hN hbdd hconv P h lam -
        driftDiffusionFh hN hbdd hconv P h lam h').2.1 =
      driftDiffusionF2 hN hbdd hconv P (h + h') -
        driftDiffusionF2 hN hbdd hconv P h -
        (driftDiffusionFh hN hbdd hconv P h lam h').2.1 :=
  rfl

private lemma driftDiffusionF_rem_snd_snd_eq (P : DriftDiffusionParams N Omega)
    (h h' : DriftDiffusionState N Omega) (lam : ℝ) :
    (driftDiffusionF hN hbdd hconv P (h + h') lam -
        driftDiffusionF hN hbdd hconv P h lam -
        driftDiffusionFh hN hbdd hconv P h lam h').2.2 =
      driftDiffusionF3 hN hbdd hconv P (h + h') -
        driftDiffusionF3 hN hbdd hconv P h -
        (driftDiffusionFh hN hbdd hconv P h lam h').2.2 :=
  rfl

private lemma driftDiffusionF_state_rem_comp1 (P : DriftDiffusionParams N Omega)
    (h h' : DriftDiffusionState N Omega) (lam : ℝ) :
    (driftDiffusionF hN hbdd hconv P (h + h') lam -
        driftDiffusionF hN hbdd hconv P h lam -
        driftDiffusionFh hN hbdd hconv P h lam h').1 = 0 :=
  (driftDiffusionF_rem_fst_eq hN hbdd hconv P h h' lam).trans
    (driftDiffusionF1_state_rem_zero hN hbdd hconv P h h' lam)

private lemma driftDiffusionF_state_rem_comp2 (P : DriftDiffusionParams N Omega)
    (h h' : DriftDiffusionState N Omega) (lam : ℝ) :
    ‖(driftDiffusionF hN hbdd hconv P (h + h') lam -
        driftDiffusionF hN hbdd hconv P h lam -
        driftDiffusionFh hN hbdd hconv P h lam h').2.1‖ ≤
      (‖TauCeti.W1p0.divergencePairing (mu := volume) (Omega := Omega) 2 2‖ *
        (P.c_n + P.c_p) * ‖w1pValueL4L hN hbdd hconv‖ *
        ‖wkp2GradL4L hN hbdd hconv‖) * ‖h'‖ ^ 2 := by
  have hρ' := norm_fst_le_state h'
  have hσ' := norm_snd_fst_le_state h'
  have hcomp2 : (driftDiffusionF hN hbdd hconv P (h + h') lam -
        driftDiffusionF hN hbdd hconv P h lam -
        driftDiffusionFh hN hbdd hconv P h lam h').2.1 =
      -TauCeti.W1p0.divergencePairing (mu := volume) (Omega := Omega) 2 2
        (0, lp4SmulL2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))
          (P.c_n • w1pValueL4L hN hbdd hconv (h'.2.1 : TauCeti.W1p volume Omega 2))
          (wkp2GradL4L hN hbdd hconv (h'.1 : TauCeti.Wkp volume Omega 2 2))) := by
    refine (driftDiffusionF_rem_snd_fst_eq hN hbdd hconv P h h' lam).trans ?_
    refine (congrArg₂ (· - ·)
      (congrArg₂ (· - ·)
        (driftDiffusionF2_eq hN hbdd hconv P (h + h'))
        (driftDiffusionF2_eq hN hbdd hconv P h))
      (driftDiffusionFh_snd_fst_eq hN hbdd hconv P h lam h')).trans ?_
    let dP := TauCeti.W1p0.divergencePairing (mu := volume) (Omega := Omega) 2 2
    refine ((congrArg (· - _) (dP.map_sub _ _).symm).trans (dP.map_sub _ _).symm).trans ?_
    refine (congrArg dP (Prod.ext (by simp) ?_)).trans (dP.map_neg _)
    let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
    have hgn : TauCeti.W1p.gradient (((h + h').2.1 : TauCeti.W1p volume Omega 2) + P.a_n) =
        TauCeti.W1p.gradient ((h.2.1 : TauCeti.W1p volume Omega 2) + P.a_n) +
          TauCeti.W1p.gradient (h'.2.1 : TauCeti.W1p volume Omega 2) :=
      (congrArg TauCeti.W1p.gradient (state_add_coe21 h h' P.a_n)).trans (w1p_gradient_add _ _)
    have hvn : w1pValueL4L hN hbdd hconv
          (((h + h').2.1 : TauCeti.W1p volume Omega 2) + P.a_n) =
        w1pValueL4L hN hbdd hconv ((h.2.1 : TauCeti.W1p volume Omega 2) + P.a_n) +
          w1pValueL4L hN hbdd hconv (h'.2.1 : TauCeti.W1p volume Omega 2) :=
      (congrArg (w1pValueL4L hN hbdd hconv) (state_add_coe21 h h' P.a_n)).trans
        ((w1pValueL4L hN hbdd hconv).map_add _ _)
    have hgu : wkp2GradL4L hN hbdd hconv
          (((h + h').1 : TauCeti.Wkp volume Omega 2 2) + P.a_u) =
        wkp2GradL4L hN hbdd hconv ((h.1 : TauCeti.Wkp volume Omega 2 2) + P.a_u) +
          wkp2GradL4L hN hbdd hconv (h'.1 : TauCeti.Wkp volume Omega 2 2) :=
      (congrArg (wkp2GradL4L hN hbdd hconv) (state_add_coe1 h h' P.a_u)).trans
        ((wkp2GradL4L hN hbdd hconv).map_add _ _)
    have hplus : P.d_n • TauCeti.W1p.gradient
          (((h + h').2.1 : TauCeti.W1p volume Omega 2) + P.a_n) -
        lp4SmulL2 μ (P.c_n • w1pValueL4L hN hbdd hconv
          (((h + h').2.1 : TauCeti.W1p volume Omega 2) + P.a_n))
          (wkp2GradL4L hN hbdd hconv (((h + h').1 : TauCeti.Wkp volume Omega 2 2) + P.a_u)) =
        (P.d_n • TauCeti.W1p.gradient ((h.2.1 : TauCeti.W1p volume Omega 2) + P.a_n) +
          P.d_n • TauCeti.W1p.gradient (h'.2.1 : TauCeti.W1p volume Omega 2)) -
        (lp4SmulL2 μ (P.c_n • w1pValueL4L hN hbdd hconv
            ((h.2.1 : TauCeti.W1p volume Omega 2) + P.a_n))
            (wkp2GradL4L hN hbdd hconv ((h.1 : TauCeti.Wkp volume Omega 2 2) + P.a_u)) +
          lp4SmulL2 μ (P.c_n • w1pValueL4L hN hbdd hconv (h'.2.1 : TauCeti.W1p volume Omega 2))
            (wkp2GradL4L hN hbdd hconv ((h.1 : TauCeti.Wkp volume Omega 2 2) + P.a_u)) +
          lp4SmulL2 μ (P.c_n • w1pValueL4L hN hbdd hconv
            ((h.2.1 : TauCeti.W1p volume Omega 2) + P.a_n))
            (wkp2GradL4L hN hbdd hconv (h'.1 : TauCeti.Wkp volume Omega 2 2)) +
          lp4SmulL2 μ (P.c_n • w1pValueL4L hN hbdd hconv (h'.2.1 : TauCeti.W1p volume Omega 2))
            (wkp2GradL4L hN hbdd hconv (h'.1 : TauCeti.Wkp volume Omega 2 2))) :=
      congrArg₂ (· - ·)
        ((congrArg (P.d_n • ·) hgn).trans (smul_add _ _ _))
        ((congrArg₂ (fun x y ↦ lp4SmulL2 μ (P.c_n • x) y) hvn hgu).trans
          (lp4SmulL2_add_add μ P.c_n _ _ _ _))
    refine (congrArg₂ (· - ·) (congrArg (· - _) hplus)
      (driftDiffusionFlux2L_apply hN hbdd hconv P h h')).trans ?_
    exact addGroup_sub_quad_cancel _ _ _ _ _ _
  have hnorm_eq :
      ‖(driftDiffusionF hN hbdd hconv P (h + h') lam -
          driftDiffusionF hN hbdd hconv P h lam -
          driftDiffusionFh hN hbdd hconv P h lam h').2.1‖ =
        ‖TauCeti.W1p0.divergencePairing (mu := volume) (Omega := Omega) 2 2
          (0, lp4SmulL2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))
            (P.c_n • w1pValueL4L hN hbdd hconv (h'.2.1 : TauCeti.W1p volume Omega 2))
            (wkp2GradL4L hN hbdd hconv (h'.1 : TauCeti.Wkp volume Omega 2 2)))‖ :=
    (congrArg norm hcomp2).trans (norm_neg _)
  have hsub := (norm_divP_lp4_smul_le P.hc_n
      (TauCeti.W1p0.divergencePairing (mu := volume) (Omega := Omega) 2 2)
      norm_divergencePairing_zero_snd (w1pValueL4L hN hbdd hconv)
      (wkp2GradL4L hN hbdd hconv)
      (h'.2.1 : TauCeti.W1p volume Omega 2) (h'.1 : TauCeti.Wkp volume Omega 2 2)).trans
    (mul_le_mul_of_nonneg_left ((mul_le_mul hσ' hρ'
      (norm_nonneg (h'.1 : TauCeti.Wkp volume Omega 2 2)) (norm_nonneg h')).trans_eq
      (sq ‖h'‖).symm)
      (mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) P.hc_n.le) (norm_nonneg _))
        (norm_nonneg _)))
  have hsum := scalar_quad_sum_le (c₁ := P.c_n)
    (norm_nonneg (TauCeti.W1p0.divergencePairing (mu := volume) (Omega := Omega) 2 2))
    P.hc_p.le
    (mul_nonneg (mul_nonneg (norm_nonneg (w1pValueL4L hN hbdd hconv))
      (norm_nonneg (wkp2GradL4L hN hbdd hconv))) (sq_nonneg ‖h'‖))
  refine hnorm_eq.trans_le ?_
  calc ‖TauCeti.W1p0.divergencePairing (mu := volume) (Omega := Omega) 2 2
          (0, lp4SmulL2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))
            (P.c_n • w1pValueL4L hN hbdd hconv (h'.2.1 : TauCeti.W1p volume Omega 2))
            (wkp2GradL4L hN hbdd hconv (h'.1 : TauCeti.Wkp volume Omega 2 2)))‖
      ≤ ‖TauCeti.W1p0.divergencePairing (mu := volume) (Omega := Omega) 2 2‖ * P.c_n *
          ‖w1pValueL4L hN hbdd hconv‖ * ‖wkp2GradL4L hN hbdd hconv‖ * ‖h'‖ ^ 2 := hsub
    _ = ‖TauCeti.W1p0.divergencePairing (mu := volume) (Omega := Omega) 2 2‖ * P.c_n *
          (‖w1pValueL4L hN hbdd hconv‖ * ‖wkp2GradL4L hN hbdd hconv‖ * ‖h'‖ ^ 2) := by ring
    _ ≤ ‖TauCeti.W1p0.divergencePairing (mu := volume) (Omega := Omega) 2 2‖ * (P.c_n + P.c_p) *
          (‖w1pValueL4L hN hbdd hconv‖ * ‖wkp2GradL4L hN hbdd hconv‖ * ‖h'‖ ^ 2) := hsum
    _ = (‖TauCeti.W1p0.divergencePairing (mu := volume) (Omega := Omega) 2 2‖ * (P.c_n + P.c_p) *
          ‖w1pValueL4L hN hbdd hconv‖ * ‖wkp2GradL4L hN hbdd hconv‖) * ‖h'‖ ^ 2 := by ring

private lemma driftDiffusionF_state_rem_comp3 (P : DriftDiffusionParams N Omega)
    (h h' : DriftDiffusionState N Omega) (lam : ℝ) :
    ‖(driftDiffusionF hN hbdd hconv P (h + h') lam -
        driftDiffusionF hN hbdd hconv P h lam -
        driftDiffusionFh hN hbdd hconv P h lam h').2.2‖ ≤
      (‖TauCeti.W1p0.divergencePairing (mu := volume) (Omega := Omega) 2 2‖ *
        (P.c_n + P.c_p) * ‖w1pValueL4L hN hbdd hconv‖ *
        ‖wkp2GradL4L hN hbdd hconv‖) * ‖h'‖ ^ 2 := by
  have hρ' := norm_fst_le_state h'
  have hτ' := norm_snd_snd_le_state h'
  have hcomp3 : (driftDiffusionF hN hbdd hconv P (h + h') lam -
        driftDiffusionF hN hbdd hconv P h lam -
        driftDiffusionFh hN hbdd hconv P h lam h').2.2 =
      TauCeti.W1p0.divergencePairing (mu := volume) (Omega := Omega) 2 2
        (0, lp4SmulL2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))
          (P.c_p • w1pValueL4L hN hbdd hconv (h'.2.2 : TauCeti.W1p volume Omega 2))
          (wkp2GradL4L hN hbdd hconv (h'.1 : TauCeti.Wkp volume Omega 2 2))) := by
    refine (driftDiffusionF_rem_snd_snd_eq hN hbdd hconv P h h' lam).trans ?_
    refine (congrArg₂ (· - ·)
      (congrArg₂ (· - ·)
        (driftDiffusionF3_eq hN hbdd hconv P (h + h'))
        (driftDiffusionF3_eq hN hbdd hconv P h))
      (driftDiffusionFh_snd_snd_eq hN hbdd hconv P h lam h')).trans ?_
    let dP := TauCeti.W1p0.divergencePairing (mu := volume) (Omega := Omega) 2 2
    refine ((congrArg (· - _) (dP.map_sub _ _).symm).trans (dP.map_sub _ _).symm).trans ?_
    refine congrArg dP (Prod.ext (by simp) ?_)
    let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
    have hgp : TauCeti.W1p.gradient (((h + h').2.2 : TauCeti.W1p volume Omega 2) + P.a_p) =
        TauCeti.W1p.gradient ((h.2.2 : TauCeti.W1p volume Omega 2) + P.a_p) +
          TauCeti.W1p.gradient (h'.2.2 : TauCeti.W1p volume Omega 2) :=
      (congrArg TauCeti.W1p.gradient (state_add_coe22 h h' P.a_p)).trans (w1p_gradient_add _ _)
    have hvp : w1pValueL4L hN hbdd hconv
          (((h + h').2.2 : TauCeti.W1p volume Omega 2) + P.a_p) =
        w1pValueL4L hN hbdd hconv ((h.2.2 : TauCeti.W1p volume Omega 2) + P.a_p) +
          w1pValueL4L hN hbdd hconv (h'.2.2 : TauCeti.W1p volume Omega 2) :=
      (congrArg (w1pValueL4L hN hbdd hconv) (state_add_coe22 h h' P.a_p)).trans
        ((w1pValueL4L hN hbdd hconv).map_add _ _)
    have hgu : wkp2GradL4L hN hbdd hconv
          (((h + h').1 : TauCeti.Wkp volume Omega 2 2) + P.a_u) =
        wkp2GradL4L hN hbdd hconv ((h.1 : TauCeti.Wkp volume Omega 2 2) + P.a_u) +
          wkp2GradL4L hN hbdd hconv (h'.1 : TauCeti.Wkp volume Omega 2 2) :=
      (congrArg (wkp2GradL4L hN hbdd hconv) (state_add_coe1 h h' P.a_u)).trans
        ((wkp2GradL4L hN hbdd hconv).map_add _ _)
    have hplus : P.d_p • TauCeti.W1p.gradient
          (((h + h').2.2 : TauCeti.W1p volume Omega 2) + P.a_p) +
        lp4SmulL2 μ (P.c_p • w1pValueL4L hN hbdd hconv
          (((h + h').2.2 : TauCeti.W1p volume Omega 2) + P.a_p))
          (wkp2GradL4L hN hbdd hconv (((h + h').1 : TauCeti.Wkp volume Omega 2 2) + P.a_u)) =
        (P.d_p • TauCeti.W1p.gradient ((h.2.2 : TauCeti.W1p volume Omega 2) + P.a_p) +
          P.d_p • TauCeti.W1p.gradient (h'.2.2 : TauCeti.W1p volume Omega 2)) +
        (lp4SmulL2 μ (P.c_p • w1pValueL4L hN hbdd hconv
            ((h.2.2 : TauCeti.W1p volume Omega 2) + P.a_p))
            (wkp2GradL4L hN hbdd hconv ((h.1 : TauCeti.Wkp volume Omega 2 2) + P.a_u)) +
          lp4SmulL2 μ (P.c_p • w1pValueL4L hN hbdd hconv (h'.2.2 : TauCeti.W1p volume Omega 2))
            (wkp2GradL4L hN hbdd hconv ((h.1 : TauCeti.Wkp volume Omega 2 2) + P.a_u)) +
          lp4SmulL2 μ (P.c_p • w1pValueL4L hN hbdd hconv
            ((h.2.2 : TauCeti.W1p volume Omega 2) + P.a_p))
            (wkp2GradL4L hN hbdd hconv (h'.1 : TauCeti.Wkp volume Omega 2 2)) +
          lp4SmulL2 μ (P.c_p • w1pValueL4L hN hbdd hconv (h'.2.2 : TauCeti.W1p volume Omega 2))
            (wkp2GradL4L hN hbdd hconv (h'.1 : TauCeti.Wkp volume Omega 2 2))) :=
      congrArg₂ (· + ·)
        ((congrArg (P.d_p • ·) hgp).trans (smul_add _ _ _))
        ((congrArg₂ (fun x y ↦ lp4SmulL2 μ (P.c_p • x) y) hvp hgu).trans
          (lp4SmulL2_add_add μ P.c_p _ _ _ _))
    refine (congrArg₂ (· - ·) (congrArg (· - _) hplus)
      (driftDiffusionFlux3L_apply hN hbdd hconv P h h')).trans ?_
    exact addGroup_add_quad_cancel _ _ _ _ _ _
  have hnorm_eq :
      ‖(driftDiffusionF hN hbdd hconv P (h + h') lam -
          driftDiffusionF hN hbdd hconv P h lam -
          driftDiffusionFh hN hbdd hconv P h lam h').2.2‖ =
        ‖TauCeti.W1p0.divergencePairing (mu := volume) (Omega := Omega) 2 2
          (0, lp4SmulL2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))
            (P.c_p • w1pValueL4L hN hbdd hconv (h'.2.2 : TauCeti.W1p volume Omega 2))
            (wkp2GradL4L hN hbdd hconv (h'.1 : TauCeti.Wkp volume Omega 2 2)))‖ :=
    congrArg norm hcomp3
  have hsub := (norm_divP_lp4_smul_le P.hc_p
      (TauCeti.W1p0.divergencePairing (mu := volume) (Omega := Omega) 2 2)
      norm_divergencePairing_zero_snd (w1pValueL4L hN hbdd hconv)
      (wkp2GradL4L hN hbdd hconv)
      (h'.2.2 : TauCeti.W1p volume Omega 2) (h'.1 : TauCeti.Wkp volume Omega 2 2)).trans
    (mul_le_mul_of_nonneg_left ((mul_le_mul hτ' hρ'
      (norm_nonneg (h'.1 : TauCeti.Wkp volume Omega 2 2)) (norm_nonneg h')).trans_eq
      (sq ‖h'‖).symm)
      (mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) P.hc_p.le) (norm_nonneg _))
        (norm_nonneg _)))
  have hsum := scalar_quad_sum_le (c₁ := P.c_p)
    (norm_nonneg (TauCeti.W1p0.divergencePairing (mu := volume) (Omega := Omega) 2 2))
    P.hc_n.le
    (mul_nonneg (mul_nonneg (norm_nonneg (w1pValueL4L hN hbdd hconv))
      (norm_nonneg (wkp2GradL4L hN hbdd hconv))) (sq_nonneg ‖h'‖))
  refine hnorm_eq.trans_le ?_
  calc ‖TauCeti.W1p0.divergencePairing (mu := volume) (Omega := Omega) 2 2
          (0, lp4SmulL2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))
            (P.c_p • w1pValueL4L hN hbdd hconv (h'.2.2 : TauCeti.W1p volume Omega 2))
            (wkp2GradL4L hN hbdd hconv (h'.1 : TauCeti.Wkp volume Omega 2 2)))‖
      ≤ ‖TauCeti.W1p0.divergencePairing (mu := volume) (Omega := Omega) 2 2‖ * P.c_p *
          ‖w1pValueL4L hN hbdd hconv‖ * ‖wkp2GradL4L hN hbdd hconv‖ * ‖h'‖ ^ 2 := hsub
    _ = ‖TauCeti.W1p0.divergencePairing (mu := volume) (Omega := Omega) 2 2‖ * P.c_p *
          (‖w1pValueL4L hN hbdd hconv‖ * ‖wkp2GradL4L hN hbdd hconv‖ * ‖h'‖ ^ 2) := by ring
    _ ≤ ‖TauCeti.W1p0.divergencePairing (mu := volume) (Omega := Omega) 2 2‖ * (P.c_p + P.c_n) *
          (‖w1pValueL4L hN hbdd hconv‖ * ‖wkp2GradL4L hN hbdd hconv‖ * ‖h'‖ ^ 2) := hsum
    _ = (‖TauCeti.W1p0.divergencePairing (mu := volume) (Omega := Omega) 2 2‖ * (P.c_n + P.c_p) *
          ‖w1pValueL4L hN hbdd hconv‖ * ‖wkp2GradL4L hN hbdd hconv‖) * ‖h'‖ ^ 2 := by ring

private lemma driftDiffusionF_state_rem_le (P : DriftDiffusionParams N Omega)
    (h h' : DriftDiffusionState N Omega) (lam : ℝ) :
    ‖driftDiffusionF hN hbdd hconv P (h + h') lam -
      driftDiffusionF hN hbdd hconv P h lam -
      driftDiffusionFh hN hbdd hconv P h lam h'‖ ≤
    (‖TauCeti.W1p0.divergencePairing (mu := volume) (Omega := Omega) 2 2‖ *
      (P.c_n + P.c_p) * ‖w1pValueL4L hN hbdd hconv‖ *
      ‖wkp2GradL4L hN hbdd hconv‖) * ‖h'‖ ^ 2 := by
  refine norm_codomain_le ?_
    (driftDiffusionF_state_rem_comp2 hN hbdd hconv P h h' lam)
    (driftDiffusionF_state_rem_comp3 hN hbdd hconv P h h' lam)
  have h1 :
      ‖(driftDiffusionF hN hbdd hconv P (h + h') lam -
          driftDiffusionF hN hbdd hconv P h lam -
          driftDiffusionFh hN hbdd hconv P h lam h').1‖ = 0 :=
    (congrArg norm (driftDiffusionF_state_rem_comp1 hN hbdd hconv P h h' lam)).trans norm_zero
  have := P.hc_n.le; have := P.hc_p.le
  exact h1.trans_le (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _)
    (by positivity)) (norm_nonneg _)) (norm_nonneg _)) (sq_nonneg _))

/-- Fréchet differentiability of $v \mapsto F(v, \lambda)$ with derivative $F_h(h, \lambda)$
(`Lemma 3.2`, `\label{Fh}`). -/
theorem hasFDerivAt_driftDiffusionF_state (P : DriftDiffusionParams N Omega)
    (h : DriftDiffusionState N Omega) (lam : ℝ) :
    HasFDerivAt (fun v ↦ driftDiffusionF hN hbdd hconv P v lam)
      (driftDiffusionFh hN hbdd hconv P h lam) h := by
  let C_rem : ℝ := ‖TauCeti.W1p0.divergencePairing (mu := volume) (Omega := Omega) 2 2‖ *
    (P.c_n + P.c_p) * ‖w1pValueL4L hN hbdd hconv‖ * ‖wkp2GradL4L hN hbdd hconv‖
  have hC_pos : 0 < C_rem + 1 := by
    have := P.hc_n.le; have := P.hc_p.le
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (by positivity))
        (norm_nonneg _)) (norm_nonneg _)) zero_lt_one
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsLittleO.of_bound fun ε hε ↦
    Metric.eventually_nhds_iff.2 ⟨ε / (C_rem + 1), by positivity, fun h' hh' ↦ ?_⟩
  rw [dist_zero_right] at hh'
  calc ‖driftDiffusionF hN hbdd hconv P (h + h') lam -
        driftDiffusionF hN hbdd hconv P h lam -
        driftDiffusionFh hN hbdd hconv P h lam h'‖
      ≤ C_rem * ‖h'‖ ^ 2 := driftDiffusionF_state_rem_le hN hbdd hconv P h h' lam
    _ ≤ (C_rem + 1) * ‖h'‖ * ‖h'‖ := by nlinarith [sq_nonneg ‖h'‖, norm_nonneg h']
    _ ≤ (C_rem + 1) * (ε / (C_rem + 1)) * ‖h'‖ := by gcongr
    _ = ε * ‖h'‖ := by field_simp [hC_pos.ne']

/-- Partial Fréchet derivative $F_\lambda(h, \lambda) : \mathbb{R} \to_L \mathcal{G}$ of $F$ with
respect to the homotopy parameter $\lambda$ (`Lemma 3.3`, `\label{Flam}`, `\label{Fdersys}`). -/
@[expose]
def driftDiffusionFlam (P : DriftDiffusionParams N Omega)
    (h : DriftDiffusionState N Omega) :
    ℝ →L[ℝ] DriftDiffusionCodomain N Omega :=
  ((ContinuousLinearMap.id ℝ ℝ).smulRight
    (TauCeti.W1p.value ((h.2.1 : TauCeti.W1p volume Omega 2) + P.a_n) -
      TauCeti.W1p.value ((h.2.2 : TauCeti.W1p volume Omega 2) + P.a_p))).prod 0

/-- Evaluation of `driftDiffusionFlam` on `θ : ℝ` (`\label{Fdersys}`). -/
@[simp]
theorem driftDiffusionFlam_apply (P : DriftDiffusionParams N Omega)
    (h : DriftDiffusionState N Omega) (θ : ℝ) :
    driftDiffusionFlam P h θ =
      (θ • (TauCeti.W1p.value ((h.2.1 : TauCeti.W1p volume Omega 2) + P.a_n) -
        TauCeti.W1p.value ((h.2.2 : TauCeti.W1p volume Omega 2) + P.a_p)), 0, 0) :=
  rfl

/-- Fréchet differentiability of $\mu \mapsto F(h, \mu)$ with derivative $F_\lambda(h, \lambda)$
(`Lemma 3.3`, `\label{Flam}`). -/
theorem hasFDerivAt_driftDiffusionF_param (P : DriftDiffusionParams N Omega)
    (h : DriftDiffusionState N Omega) (lam : ℝ) :
    HasFDerivAt (fun mu ↦ driftDiffusionF hN hbdd hconv P h mu)
      (driftDiffusionFlam P h) lam := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ Filter.Eventually.of_forall fun θ ↦ ?_
  have heq : driftDiffusionF hN hbdd hconv P h (lam + θ) -
      driftDiffusionF hN hbdd hconv P h lam -
      driftDiffusionFlam P h θ = 0 := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change driftDiffusionF1 hbdd P h (lam + θ) -
        driftDiffusionF1 hbdd P h lam -
        θ • (TauCeti.W1p.value ((h.2.1 : TauCeti.W1p volume Omega 2) + P.a_n) -
          TauCeti.W1p.value ((h.2.2 : TauCeti.W1p volume Omega 2) + P.a_p)) = 0
      rw [driftDiffusionF1_apply, driftDiffusionF1_apply]
      exact lp2_f1_param_rem_zero _ _ _ _ _ _
    · refine ContinuousLinearMap.ext fun φ ↦ ?_
      change driftDiffusionF2 hN hbdd hconv P h φ -
        driftDiffusionF2 hN hbdd hconv P h φ - 0 = 0
      ring
    · refine ContinuousLinearMap.ext fun ψ ↦ ?_
      change driftDiffusionF3 hN hbdd hconv P h ψ -
        driftDiffusionF3 hN hbdd hconv P h ψ - 0 = 0
      ring
  rw [heq, norm_zero]
  positivity

end DriftDiffusionOperator

end Papers.arxiv_2412_01918
