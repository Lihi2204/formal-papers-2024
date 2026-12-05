module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Hugo Gonzalez Martinez, Juan Ricardo
   Muñoz, "Feedback boundary stabilization for the Hirota-Satsuma system with time-delay",
   arXiv:2408.15705, https://arxiv.org/abs/2408.15705. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15705.StateSpace
public import TauCeti.Analysis.Sobolev.W1p.Zero
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Order.ProjIcc

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Kato Smoothing Banach Space for the Hirota–Satsuma System

This module develops the first-order spatial Sobolev pair space and the Kato smoothing evolution
Banach space $\mathcal{B} = C([0, T], X_0) \cap L^2(0, T, [H^1(0, L)]^2)$ for the boundary
feedback stabilization of the Hirota–Satsuma system (`arXiv:2408.15705v1`):

1. **Spatial $H^1$ pair space**: `SpatialH1 L` ($H^1(0, L) = W^{1,2}(0, L)$) and `SpatialH1Pair L`
   ($[H^1(0, L)]^2$), equipped with continuous linear value and weak-gradient operators
   `spatialH1PairValueCLM`, `spatialH1PairGradCLM`, injectivity of the value map, and the
   Pythagorean graph-norm identity `norm_sq_spatialH1Pair_eq`.
2. **Bochner and continuous compatibility operators**: Bochner lifts `bochnerSpatialValueCLM`,
   `bochnerSpatialGradCLM`, the injective continuous-to-$L^2$ embedding `contToLpSpatialPairCLM`,
   the compatibility kernel `katoSubmodule = LinearMap.ker (katoCompatCLM L T)`, and its
   completeness.
3. **Kato smoothing Banach space `KatoSpace L T`**: equipped with the exact paper norm
   $\|(u, v)\|_{\mathcal{B}} = \sup_{t \in [0, T]} \|(u(t), v(t))\|_{X_0} +
   \|(u_x, v_x)\|_{L^2(0, T, X_0)}$, proved complete via `rawCLE`, together with the full-norm
   equivalence `norm_sobolev_le_mul_norm`, continuous linear projections (`trajCLM`, `sobolevCLM`,
   `spatialDerivCLM`, `evalCLM`), and the closed zero-Dirichlet subspace predicate
   `KatoSpace.IsZeroBoundary`.

## Main declarations

* `Papers.«arxiv-2408.15705».SpatialH1`, `Papers.«arxiv-2408.15705».SpatialH1Pair`:
  first-order spatial Sobolev space $H^1(0, L)$ and coupled pair $[H^1(0, L)]^2$.
* `Papers.«arxiv-2408.15705».spatialH1PairValueCLM`,
  `Papers.«arxiv-2408.15705».spatialH1PairGradCLM`,
  `Papers.«arxiv-2408.15705».spatialH1PairValueCLM_injective`,
  `Papers.«arxiv-2408.15705».norm_sq_spatialH1Pair_eq`: value and weak-gradient projections on
  `SpatialH1Pair L`.
* `Papers.«arxiv-2408.15705».bochnerSpatialValueCLM`,
  `Papers.«arxiv-2408.15705».bochnerSpatialGradCLM`,
  `Papers.«arxiv-2408.15705».contToLpSpatialPairCLM`,
  `Papers.«arxiv-2408.15705».katoCompatCLM`,
  `Papers.«arxiv-2408.15705».katoSubmodule`: Bochner compatibility operator and closed kernel
  submodule.
* `Papers.«arxiv-2408.15705».KatoSpace`, `Papers.«arxiv-2408.15705».KatoSpace.mkOfAeEq`,
  `Papers.«arxiv-2408.15705».KatoSpace.ext_traj`,
  `Papers.«arxiv-2408.15705».KatoSpace.ext_sobolev`,
  `Papers.«arxiv-2408.15705».KatoSpace.norm_sobolev_le_mul_norm`,
  `Papers.«arxiv-2408.15705».KatoSpace.rawCLE`: Kato smoothing Banach space $\mathcal{B}$,
  completeness, and Sobolev graph-norm bound.
* `Papers.«arxiv-2408.15705».KatoSpace.trajCLM`,
  `Papers.«arxiv-2408.15705».KatoSpace.sobolevCLM`,
  `Papers.«arxiv-2408.15705».KatoSpace.spatialDerivCLM`,
  `Papers.«arxiv-2408.15705».KatoSpace.evalCLM`,
  `Papers.«arxiv-2408.15705».KatoSpace.IsZeroBoundary`,
  `Papers.«arxiv-2408.15705».KatoSpace.isClosed_setOf_isZeroBoundary`: continuous projections
  and closed homogeneous Dirichlet trace subspace.

## Source correspondence

* `main.tex` (`arXiv:2408.15705v1`):
  * Section 1.1: Kato smoothing space
    $\mathcal{B} = C([0, T], X_0) \cap L^2(0, T, [H^1(0, L)]^2)$ with norm
    $\|(u, v)\|_{\mathcal{B}} = \sup_{t \in [0, T]} \|(u(t), v(t))\|_{X_0} +
    \|(u_x, v_x)\|_{L^2(0, T, X_0)}$ (`Papers.«arxiv-2408.15705».SpatialH1`,
    `Papers.«arxiv-2408.15705».SpatialH1Pair`, `Papers.«arxiv-2408.15705».KatoSpace`,
    `Papers.«arxiv-2408.15705».KatoSpace.norm_def`, and
    `Papers.«arxiv-2408.15705».KatoSpace.norm_sobolev_le_mul_norm`).

-/

public section

noncomputable section

namespace Papers.arxiv_2408_15705

open MeasureTheory Set Filter TopologicalSpace Topology

/-! ### Spatial $H^1$ pairs and value/gradient operators -/

/-- First-order spatial Sobolev space $H^1(0, L) = W^{1,2}(0, L)$. -/
abbrev SpatialH1 (L : ℝ) := TauCeti.W1p volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2

/-- Coupled spatial $H^1$ pair space $[H^1(0, L)]^2$ with the Euclidean product norm. -/
def SpatialH1Pair (L : ℝ) : Type := WithLp 2 (SpatialH1 L × SpatialH1 L)

namespace SpatialH1Pair

/-- Normed group structure on `SpatialH1Pair L`. -/
instance (L : ℝ) : NormedAddCommGroup (SpatialH1Pair L) :=
  inferInstanceAs (NormedAddCommGroup (WithLp 2 (SpatialH1 L × SpatialH1 L)))

/-- Real normed space structure on `SpatialH1Pair L`. -/
instance (L : ℝ) : NormedSpace ℝ (SpatialH1Pair L) :=
  inferInstanceAs (NormedSpace ℝ (WithLp 2 (SpatialH1 L × SpatialH1 L)))

/-- Completeness of `SpatialH1Pair L`. -/
instance (L : ℝ) : CompleteSpace (SpatialH1Pair L) :=
  inferInstanceAs (CompleteSpace (WithLp 2 (SpatialH1 L × SpatialH1 L)))

/-- Pair constructor `(u, v) ↦ WithLp.toLp 2 (u, v)` in `SpatialH1Pair L`. -/
def mkPair {L : ℝ} (u v : SpatialH1 L) : SpatialH1Pair L :=
  show WithLp 2 (SpatialH1 L × SpatialH1 L) from WithLp.toLp 2 (u, v)

/-- First component projection `SpatialH1Pair L → SpatialH1 L`. -/
def fst {L : ℝ} (uv : SpatialH1Pair L) : SpatialH1 L :=
  (WithLp.ofLp (show WithLp 2 (SpatialH1 L × SpatialH1 L) from uv)).1

/-- Second component projection `SpatialH1Pair L → SpatialH1 L`. -/
def snd {L : ℝ} (uv : SpatialH1Pair L) : SpatialH1 L :=
  (WithLp.ofLp (show WithLp 2 (SpatialH1 L × SpatialH1 L) from uv)).2

/-- Continuous linear first projection `SpatialH1Pair L →L[ℝ] SpatialH1 L`. -/
def fstCLM (L : ℝ) : SpatialH1Pair L →L[ℝ] SpatialH1 L :=
  show WithLp 2 (SpatialH1 L × SpatialH1 L) →L[ℝ] SpatialH1 L from
    WithLp.fstL 2 ℝ (SpatialH1 L) (SpatialH1 L)

/-- Continuous linear second projection `SpatialH1Pair L →L[ℝ] SpatialH1 L`. -/
def sndCLM (L : ℝ) : SpatialH1Pair L →L[ℝ] SpatialH1 L :=
  show WithLp 2 (SpatialH1 L × SpatialH1 L) →L[ℝ] SpatialH1 L from
    WithLp.sndL 2 ℝ (SpatialH1 L) (SpatialH1 L)

/-- Application formula for `SpatialH1Pair.fstCLM`. -/
@[grind =] theorem fstCLM_apply {L : ℝ} (uv : SpatialH1Pair L) :
    fstCLM L uv = fst uv := by rfl

/-- Application formula for `SpatialH1Pair.sndCLM`. -/
@[grind =] theorem sndCLM_apply {L : ℝ} (uv : SpatialH1Pair L) :
    sndCLM L uv = snd uv := by rfl

@[simp, grind =] theorem fst_mkPair {L : ℝ} (u v : SpatialH1 L) : fst (mkPair u v) = u := by rfl

@[simp, grind =] theorem snd_mkPair {L : ℝ} (u v : SpatialH1 L) : snd (mkPair u v) = v := by rfl

@[simp, grind =] theorem mkPair_fst_snd {L : ℝ} (uv : SpatialH1Pair L) :
    mkPair (fst uv) (snd uv) = uv := by rfl

@[simp, grind =] theorem mkPair_zero_zero (L : ℝ) : mkPair (0 : SpatialH1 L) 0 = 0 := by rfl

@[simp, grind =] theorem fst_zero (L : ℝ) : fst (0 : SpatialH1Pair L) = 0 := by rfl

@[simp, grind =] theorem snd_zero (L : ℝ) : snd (0 : SpatialH1Pair L) = 0 := by rfl

@[simp, grind =] theorem fst_add {L : ℝ} (uv₁ uv₂ : SpatialH1Pair L) :
    fst (uv₁ + uv₂) = fst uv₁ + fst uv₂ := by rfl

@[simp, grind =] theorem snd_add {L : ℝ} (uv₁ uv₂ : SpatialH1Pair L) :
    snd (uv₁ + uv₂) = snd uv₁ + snd uv₂ := by rfl

@[simp, grind =] theorem fst_neg {L : ℝ} (uv : SpatialH1Pair L) : fst (-uv) = -fst uv := by rfl

@[simp, grind =] theorem snd_neg {L : ℝ} (uv : SpatialH1Pair L) : snd (-uv) = -snd uv := by rfl

@[simp, grind =] theorem fst_sub {L : ℝ} (uv₁ uv₂ : SpatialH1Pair L) :
    fst (uv₁ - uv₂) = fst uv₁ - fst uv₂ := by rfl

@[simp, grind =] theorem snd_sub {L : ℝ} (uv₁ uv₂ : SpatialH1Pair L) :
    snd (uv₁ - uv₂) = snd uv₁ - snd uv₂ := by rfl

@[simp, grind =] theorem fst_smul {L : ℝ} (c : ℝ) (uv : SpatialH1Pair L) :
    fst (c • uv) = c • fst uv := by rfl

@[simp, grind =] theorem snd_smul {L : ℝ} (c : ℝ) (uv : SpatialH1Pair L) :
    snd (c • uv) = c • snd uv := by rfl

/-- Extensionality for `SpatialH1Pair L` via `fst` and `snd`. -/
@[ext] theorem ext {L : ℝ} {uv₁ uv₂ : SpatialH1Pair L} (h₁ : fst uv₁ = fst uv₂)
    (h₂ : snd uv₁ = snd uv₂) : uv₁ = uv₂ :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (SpatialH1 L) (SpatialH1 L)).injective
    (Prod.ext h₁ h₂)

/-- Squared norm identity on `SpatialH1Pair L`. -/
theorem norm_sq_eq {L : ℝ} (uv : SpatialH1Pair L) : ‖uv‖ ^ 2 = ‖fst uv‖ ^ 2 + ‖snd uv‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 (show WithLp 2 (SpatialH1 L × SpatialH1 L) from uv)

/-- Squared norm of a pair `SpatialH1Pair.mkPair u v`. -/
@[simp, grind =] theorem norm_sq_mkPair {L : ℝ} (u v : SpatialH1 L) :
    ‖mkPair u v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := norm_sq_eq (mkPair u v)

end SpatialH1Pair

/-- Continuous linear value projection `[H^1(0, L)]^2 →L[ℝ] [L^2(0, L)]^2`. -/
def spatialH1PairValueCLM (L : ℝ) : SpatialH1Pair L →L[ℝ] SpatialPairL2 L :=
  LinearMap.mkContinuous
    { toFun := fun uv ↦
        SpatialPairL2.mkPair (TauCeti.W1p.value (SpatialH1Pair.fst uv))
          (TauCeti.W1p.value (SpatialH1Pair.snd uv))
      map_add' := fun uv₁ uv₂ ↦ by
        ext1 <;> simp [← TauCeti.W1p.valueL_apply, map_add]
      map_smul' := fun c uv ↦ by
        ext1 <;> simp [← TauCeti.W1p.valueL_apply, map_smul] }
    1
    (fun uv ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      have hsq :
          ‖SpatialPairL2.mkPair (TauCeti.W1p.value (SpatialH1Pair.fst uv))
            (TauCeti.W1p.value (SpatialH1Pair.snd uv))‖ ^ 2 ≤ ‖uv‖ ^ 2 := by
        rw [SpatialPairL2.norm_sq_mkPair, SpatialH1Pair.norm_sq_eq,
          TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (SpatialH1Pair.fst uv),
          TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (SpatialH1Pair.snd uv)]
        linarith [sq_nonneg ‖TauCeti.W1p.gradient (SpatialH1Pair.fst uv)‖,
          sq_nonneg ‖TauCeti.W1p.gradient (SpatialH1Pair.snd uv)‖]
      nlinarith [norm_nonneg (SpatialPairL2.mkPair (TauCeti.W1p.value (SpatialH1Pair.fst uv))
        (TauCeti.W1p.value (SpatialH1Pair.snd uv))), norm_nonneg uv])

/-- Continuous linear weak spatial derivative map `[H^1(0, L)]^2 →L[ℝ] [L^2(0, L)]^2`. -/
def spatialH1PairGradCLM (L : ℝ) : SpatialH1Pair L →L[ℝ] SpatialPairL2 L :=
  LinearMap.mkContinuous
    { toFun := fun uv ↦
        SpatialPairL2.mkPair (TauCeti.W1p.gradient (SpatialH1Pair.fst uv))
          (TauCeti.W1p.gradient (SpatialH1Pair.snd uv))
      map_add' := fun uv₁ uv₂ ↦ by
        ext1 <;> simp [← TauCeti.W1p.gradientL_apply, map_add]
      map_smul' := fun c uv ↦ by
        ext1 <;> simp [← TauCeti.W1p.gradientL_apply, map_smul] }
    1
    (fun uv ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      have hsq :
          ‖SpatialPairL2.mkPair (TauCeti.W1p.gradient (SpatialH1Pair.fst uv))
            (TauCeti.W1p.gradient (SpatialH1Pair.snd uv))‖ ^ 2 ≤ ‖uv‖ ^ 2 := by
        rw [SpatialPairL2.norm_sq_mkPair, SpatialH1Pair.norm_sq_eq,
          TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (SpatialH1Pair.fst uv),
          TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (SpatialH1Pair.snd uv)]
        linarith [sq_nonneg ‖TauCeti.W1p.value (SpatialH1Pair.fst uv)‖,
          sq_nonneg ‖TauCeti.W1p.value (SpatialH1Pair.snd uv)‖]
      nlinarith [norm_nonneg (SpatialPairL2.mkPair (TauCeti.W1p.gradient (SpatialH1Pair.fst uv))
        (TauCeti.W1p.gradient (SpatialH1Pair.snd uv))), norm_nonneg uv])

@[simp, grind =] theorem spatialH1PairValueCLM_apply {L : ℝ} (uv : SpatialH1Pair L) :
    spatialH1PairValueCLM L uv =
      SpatialPairL2.mkPair (TauCeti.W1p.value (SpatialH1Pair.fst uv))
        (TauCeti.W1p.value (SpatialH1Pair.snd uv)) := by
  rfl

@[simp, grind =] theorem spatialH1PairGradCLM_apply {L : ℝ} (uv : SpatialH1Pair L) :
    spatialH1PairGradCLM L uv =
      SpatialPairL2.mkPair (TauCeti.W1p.gradient (SpatialH1Pair.fst uv))
        (TauCeti.W1p.gradient (SpatialH1Pair.snd uv)) := by
  rfl

/-- `spatialH1PairValueCLM L` is injective by uniqueness of weak spatial derivatives. -/
theorem spatialH1PairValueCLM_injective (L : ℝ) :
    Function.Injective (spatialH1PairValueCLM L) := by
  intro uv₁ uv₂ h
  rw [spatialH1PairValueCLM_apply, spatialH1PairValueCLM_apply] at h
  have h1 : TauCeti.W1p.value (SpatialH1Pair.fst uv₁) =
      TauCeti.W1p.value (SpatialH1Pair.fst uv₂) := by simpa using congrArg SpatialPairL2.fst h
  have h2 : TauCeti.W1p.value (SpatialH1Pair.snd uv₁) =
      TauCeti.W1p.value (SpatialH1Pair.snd uv₂) := by simpa using congrArg SpatialPairL2.snd h
  exact SpatialH1Pair.ext (TauCeti.W1p.ext_value h1) (TauCeti.W1p.ext_value h2)

/-- Pythagorean decomposition of the squared `[H^1(0, L)]^2` norm into value and spatial
derivative `[L^2(0, L)]^2` norms. -/
theorem norm_sq_spatialH1Pair_eq {L : ℝ} (uv : SpatialH1Pair L) :
    ‖uv‖ ^ 2 = ‖spatialH1PairValueCLM L uv‖ ^ 2 + ‖spatialH1PairGradCLM L uv‖ ^ 2 := by
  rw [SpatialH1Pair.norm_sq_eq, TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
    TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, spatialH1PairValueCLM_apply,
    spatialH1PairGradCLM_apply, SpatialPairL2.norm_sq_mkPair, SpatialPairL2.norm_sq_mkPair]
  ring

/-! ### Bochner lifts and compatibility kernel -/

/-- Bochner $L^2(0, T)$ lift of `spatialH1PairValueCLM L`. -/
def bochnerSpatialValueCLM (L T : ℝ) :
    Lp (SpatialH1Pair L) 2 (volume.restrict (Ioo 0 T)) →L[ℝ]
      Lp (SpatialPairL2 L) 2 (volume.restrict (Ioo 0 T)) :=
  (spatialH1PairValueCLM L).compLpL 2 (volume.restrict (Ioo 0 T))

/-- Bochner $L^2(0, T)$ lift of `spatialH1PairGradCLM L`. -/
def bochnerSpatialGradCLM (L T : ℝ) :
    Lp (SpatialH1Pair L) 2 (volume.restrict (Ioo 0 T)) →L[ℝ]
      Lp (SpatialPairL2 L) 2 (volume.restrict (Ioo 0 T)) :=
  (spatialH1PairGradCLM L).compLpL 2 (volume.restrict (Ioo 0 T))

/-- Almost-everywhere evaluation of `bochnerSpatialValueCLM L T`. -/
theorem bochnerSpatialValueCLM_apply_ae (L T : ℝ)
    (g : Lp (SpatialH1Pair L) 2 (volume.restrict (Ioo 0 T))) :
    bochnerSpatialValueCLM L T g =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ spatialH1PairValueCLM L (g t) := (spatialH1PairValueCLM L).coeFn_compLpL g

/-- Almost-everywhere evaluation of `bochnerSpatialGradCLM L T`. -/
theorem bochnerSpatialGradCLM_apply_ae (L T : ℝ)
    (g : Lp (SpatialH1Pair L) 2 (volume.restrict (Ioo 0 T))) :
    bochnerSpatialGradCLM L T g =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ spatialH1PairGradCLM L (g t) := (spatialH1PairGradCLM L).coeFn_compLpL g

private lemma norm_sq_lp_eq_add_of_ae_pyth {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {μ : Measure ℝ}
    (g : Lp E 2 μ) (gv gg : Lp F 2 μ)
    (hae : ∀ᵐ t ∂μ, ‖g t‖ ^ 2 = ‖gv t‖ ^ 2 + ‖gg t‖ ^ 2) :
    ‖g‖ ^ 2 = ‖gv‖ ^ 2 + ‖gg‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq g, ← Lp.integral_norm_sq_eq_norm_sq gv,
    ← Lp.integral_norm_sq_eq_norm_sq gg,
    ← integral_add (Lp.memLp gv).norm.integrable_sq (Lp.memLp gg).norm.integrable_sq]
  exact integral_congr_ae hae

private lemma norm_sq_lp_spatialH1Pair_eq {L T : ℝ}
    (g : Lp (SpatialH1Pair L) 2 (volume.restrict (Ioo 0 T))) :
    ‖g‖ ^ 2 = ‖bochnerSpatialValueCLM L T g‖ ^ 2 + ‖bochnerSpatialGradCLM L T g‖ ^ 2 := by
  refine norm_sq_lp_eq_add_of_ae_pyth g _ _ ?_
  filter_upwards [bochnerSpatialValueCLM_apply_ae L T g,
    bochnerSpatialGradCLM_apply_ae L T g] with t hv hg
  rw [hv, hg]; exact norm_sq_spatialH1Pair_eq (g t)

section Kato

variable (L T : ℝ) [Fact (0 < T)]

private lemma memLp_cont_projIcc (f : C(Icc 0 T, SpatialPairL2 L)) :
    MemLp (fun t ↦ f (Set.projIcc 0 T (Fact.out : 0 < T).le t)) 2
      (volume.restrict (Ioo 0 T)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := Real.isFiniteMeasure_restrict_Ioo 0 T
  exact MemLp.of_bound (f.continuous.comp continuous_projIcc).aestronglyMeasurable ‖f‖
    (Eventually.of_forall fun t ↦ ContinuousMap.norm_coe_le_norm f _)

private lemma norm_sq_toLp_cont_projIcc_le (f : C(Icc 0 T, SpatialPairL2 L)) :
    ‖(memLp_cont_projIcc L T f).toLp _‖ ^ 2 ≤ T * ‖f‖ ^ 2 := by
  have hT : (0 : ℝ) ≤ T := (Fact.out : 0 < T).le
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := Real.isFiniteMeasure_restrict_Ioo 0 T
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  have hae : (fun t ↦ ‖(memLp_cont_projIcc L T f).toLp _ t‖ ^ 2) =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ ‖f (Set.projIcc 0 T hT t)‖ ^ 2 := by
    filter_upwards [(memLp_cont_projIcc L T f).coeFn_toLp] with t ht; rw [ht]
  calc
    ∫ t in Ioo 0 T, ‖(memLp_cont_projIcc L T f).toLp _ t‖ ^ 2
        = ∫ t in Ioo 0 T, ‖f (Set.projIcc 0 T hT t)‖ ^ 2 := integral_congr_ae hae
    _ ≤ ∫ _ in Ioo 0 T, ‖f‖ ^ 2 := by
        refine integral_mono_ae
          ((memLp_cont_projIcc L T f).norm.integrable_sq) (integrable_const _)
          (Eventually.of_forall fun t ↦ ?_)
        exact sq_le_sq' (by linarith [norm_nonneg (f (Set.projIcc 0 T hT t)), norm_nonneg f])
          (ContinuousMap.norm_coe_le_norm f _)
    _ = T * ‖f‖ ^ 2 := by
        rw [setIntegral_const, Real.volume_real_Ioo, sub_zero, max_eq_left hT, smul_eq_mul]

/-- Continuous linear embedding `C([0, T], X₀) →L[ℝ] L²(0, T; X₀)` bounded in operator norm by
`√T`. -/
def contToLpSpatialPairCLM :
    C(Icc 0 T, SpatialPairL2 L) →L[ℝ] Lp (SpatialPairL2 L) 2 (volume.restrict (Ioo 0 T)) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_cont_projIcc L T f).toLp _
      map_add' := fun f g ↦ MemLp.toLp_add (memLp_cont_projIcc L T f) (memLp_cont_projIcc L T g)
      map_smul' := fun c f ↦ MemLp.toLp_const_smul c (memLp_cont_projIcc L T f) }
    (Real.sqrt T)
    (fun f ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk]
      have hT : (0 : ℝ) ≤ T := (Fact.out : 0 < T).le
      have hsq : ‖(memLp_cont_projIcc L T f).toLp _‖ ^ 2 ≤ (Real.sqrt T * ‖f‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hT]; exact norm_sq_toLp_cont_projIcc_le L T f
      have hnn : 0 ≤ Real.sqrt T * ‖f‖ := mul_nonneg (Real.sqrt_nonneg T) (norm_nonneg f)
      nlinarith [norm_nonneg ((memLp_cont_projIcc L T f).toLp _)])

/-- Almost-everywhere evaluation formula for `contToLpSpatialPairCLM L T f`. -/
theorem contToLpSpatialPairCLM_apply_ae (f : C(Icc 0 T, SpatialPairL2 L)) :
    contToLpSpatialPairCLM L T f =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ f (Set.projIcc 0 T (Fact.out : 0 < T).le t) :=
  (memLp_cont_projIcc L T f).coeFn_toLp

/-- Squared $L^2(0, T; X_0)$ norm bound `‖contToLpSpatialPairCLM L T f‖ ^ 2 ≤ T * ‖f‖ ^ 2`. -/
theorem norm_sq_contToLpSpatialPairCLM_le (f : C(Icc 0 T, SpatialPairL2 L)) :
    ‖contToLpSpatialPairCLM L T f‖ ^ 2 ≤ T * ‖f‖ ^ 2 :=
  norm_sq_toLp_cont_projIcc_le L T f

/-- Injectivity of `contToLpSpatialPairCLM L T` on `[0, T]` for `0 < T`. -/
theorem contToLpSpatialPairCLM_injective :
    Function.Injective (contToLpSpatialPairCLM L T) := by
  intro f g hfg
  have hT_pos : (0 : ℝ) < T := Fact.out
  have hae : (fun t ↦ f (Set.projIcc 0 T hT_pos.le t)) =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ g (Set.projIcc 0 T hT_pos.le t) :=
    (contToLpSpatialPairCLM_apply_ae L T f).symm.trans
      ((Lp.ext_iff.mp hfg).trans (contToLpSpatialPairCLM_apply_ae L T g))
  rw [restrict_Ioo_eq_restrict_Icc] at hae
  have heq := Measure.eqOn_Icc_of_ae_eq volume hT_pos.ne hae
    (f.continuous.comp continuous_projIcc).continuousOn
    (g.continuous.comp continuous_projIcc).continuousOn
  ext1 t
  simpa only [Set.projIcc_of_mem hT_pos.le t.property] using heq t.property

/-- Compatibility continuous linear map measuring the discrepancy in $L^2(0, T; X_0)$ between a
continuous trajectory and the spatial value of an $L^2(0, T; [H^1(0, L)]^2)$ field. -/
def katoCompatCLM :
    (C(Icc 0 T, SpatialPairL2 L) × Lp (SpatialH1Pair L) 2 (volume.restrict (Ioo 0 T))) →L[ℝ]
      Lp (SpatialPairL2 L) 2 (volume.restrict (Ioo 0 T)) :=
  LinearMap.mkContinuous
    { toFun := fun p ↦ bochnerSpatialValueCLM L T p.2 - contToLpSpatialPairCLM L T p.1
      map_add' := fun p q ↦ by simp [map_add, sub_add_sub_comm]
      map_smul' := fun c p ↦ by simp [map_smul, smul_sub] }
    (‖bochnerSpatialValueCLM L T‖ + ‖contToLpSpatialPairCLM L T‖)
    (fun p ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk]
      have htri := norm_sub_le (bochnerSpatialValueCLM L T p.2) (contToLpSpatialPairCLM L T p.1)
      have hb1 := ContinuousLinearMap.le_opNorm (bochnerSpatialValueCLM L T) p.2
      have hb2 := ContinuousLinearMap.le_opNorm (contToLpSpatialPairCLM L T) p.1
      have hp1 : ‖p.1‖ ≤ ‖p‖ := le_max_left ‖p.1‖ ‖p.2‖
      have hp2 : ‖p.2‖ ≤ ‖p‖ := le_max_right ‖p.1‖ ‖p.2‖
      nlinarith [norm_nonneg (bochnerSpatialValueCLM L T),
        norm_nonneg (contToLpSpatialPairCLM L T)])

/-- Closed kernel submodule cutting out $C([0, T], X_0) \cap L^2(0, T, [H^1(0, L)]^2)$ inside
the ambient product space. -/
def katoSubmodule :
    Submodule ℝ
      (C(Icc 0 T, SpatialPairL2 L) × Lp (SpatialH1Pair L) 2 (volume.restrict (Ioo 0 T))) :=
  LinearMap.ker (katoCompatCLM L T).toLinearMap

/-- Shortcut normed group instance on `katoSubmodule L T`. -/
instance instNormedAddCommGroupKatoSubmodule : NormedAddCommGroup (katoSubmodule L T) :=
  (katoSubmodule L T).normedAddCommGroup

/-- Shortcut real normed space instance on `katoSubmodule L T`. -/
instance instNormedSpaceKatoSubmodule : NormedSpace ℝ (katoSubmodule L T) :=
  Submodule.normedSpace (katoSubmodule L T)

@[simp, grind =] theorem mem_katoSubmodule_iff
    (p : C(Icc 0 T, SpatialPairL2 L) × Lp (SpatialH1Pair L) 2 (volume.restrict (Ioo 0 T))) :
    p ∈ katoSubmodule L T ↔ bochnerSpatialValueCLM L T p.2 = contToLpSpatialPairCLM L T p.1 := by
  change katoCompatCLM L T p = 0 ↔ _
  rw [katoCompatCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, sub_eq_zero]

/-- Topological closedness of `katoSubmodule L T`. -/
theorem isClosed_katoSubmodule :
    IsClosed (katoSubmodule L T :
      Set (C(Icc 0 T, SpatialPairL2 L) × Lp (SpatialH1Pair L) 2 (volume.restrict (Ioo 0 T)))) :=
  ContinuousLinearMap.isClosed_ker (katoCompatCLM L T)

/-- Completeness of `katoSubmodule L T`. -/
instance : CompleteSpace (katoSubmodule L T) :=
  (isClosed_katoSubmodule L T).completeSpace_coe

/-- Kato smoothing evolution space $\mathcal{B} = C([0, T], X_0) \cap L^2(0, T, [H^1(0, L)]^2)$
equipped with the exact norm `‖w.traj‖ + ‖w.spatialDeriv‖`. -/
@[ext]
structure KatoSpace where
  /-- Underlying compatible pair in `katoSubmodule L T`. -/
  raw : katoSubmodule L T

end Kato

/-! ### `KatoSpace` algebraic, Banach, and Dirichlet-trace API -/

namespace KatoSpace

variable {L T : ℝ} [Fact (0 < T)]

/-- Continuous time trajectory `w.traj ∈ C([0, T], X₀)` of an element `w ∈ KatoSpace L T`. -/
def traj (w : KatoSpace L T) : C(Icc 0 T, SpatialPairL2 L) := w.raw.1.1

/-- Bochner spatial Sobolev representative `w.sobolev ∈ L²(0, T; [H¹(0, L)]²)`. -/
def sobolev (w : KatoSpace L T) : Lp (SpatialH1Pair L) 2 (volume.restrict (Ioo 0 T)) := w.raw.1.2

/-- Weak spatial derivative `w.spatialDeriv = (u_x, v_x) ∈ L²(0, T; X₀)`. -/
def spatialDeriv (w : KatoSpace L T) : Lp (SpatialPairL2 L) 2 (volume.restrict (Ioo 0 T)) :=
  bochnerSpatialGradCLM L T w.sobolev

/-- Zero element of `KatoSpace L T`. -/
instance : Zero (KatoSpace L T) := ⟨⟨0⟩⟩

/-- Addition on `KatoSpace L T`. -/
instance : Add (KatoSpace L T) := ⟨fun w₁ w₂ ↦ ⟨w₁.raw + w₂.raw⟩⟩

/-- Negation on `KatoSpace L T`. -/
instance : Neg (KatoSpace L T) := ⟨fun w ↦ ⟨-w.raw⟩⟩

/-- Subtraction on `KatoSpace L T`. -/
instance : Sub (KatoSpace L T) := ⟨fun w₁ w₂ ↦ ⟨w₁.raw - w₂.raw⟩⟩

/-- Real scalar multiplication on `KatoSpace L T`. -/
instance : SMul ℝ (KatoSpace L T) := ⟨fun c w ↦ ⟨c • w.raw⟩⟩

/-- Natural-number scalar multiplication on `KatoSpace L T`. -/
instance : SMul ℕ (KatoSpace L T) := ⟨fun n w ↦ ⟨n • w.raw⟩⟩

/-- Integer scalar multiplication on `KatoSpace L T`. -/
instance : SMul ℤ (KatoSpace L T) := ⟨fun n w ↦ ⟨n • w.raw⟩⟩

@[simp, grind =] theorem raw_zero : (0 : KatoSpace L T).raw = 0 := by rfl

@[simp, grind =] theorem raw_add (w₁ w₂ : KatoSpace L T) :
    (w₁ + w₂).raw = w₁.raw + w₂.raw := by rfl

@[simp, grind =] theorem raw_neg (w : KatoSpace L T) : (-w).raw = -w.raw := by rfl

@[simp, grind =] theorem raw_sub (w₁ w₂ : KatoSpace L T) :
    (w₁ - w₂).raw = w₁.raw - w₂.raw := by rfl

@[simp, grind =] theorem raw_smul (c : ℝ) (w : KatoSpace L T) : (c • w).raw = c • w.raw := by rfl

@[simp, grind =] theorem raw_nsmul (n : ℕ) (w : KatoSpace L T) : (n • w).raw = n • w.raw := by rfl

@[simp, grind =] theorem raw_zsmul (n : ℤ) (w : KatoSpace L T) : (n • w).raw = n • w.raw := by rfl

/-- Abelian group structure on `KatoSpace L T`. -/
instance : AddCommGroup (KatoSpace L T) where
  add_assoc := by intros; ext1; simp [add_assoc]
  zero_add := by intros; ext1; simp
  add_zero := by intros; ext1; simp
  nsmul n w := n • w
  nsmul_zero := by intros; ext1; simp
  nsmul_succ n w := by ext1; simp [succ_nsmul]
  neg_add_cancel := by intros; ext1; simp
  sub_eq_add_neg := by intros; ext1; simp [sub_eq_add_neg]
  zsmul n w := n • w
  zsmul_zero' := by intros; ext1; simp
  zsmul_succ' n w := by ext1; simp [add_smul]
  zsmul_neg' n w := by ext1; simp [add_smul]
  add_comm := by intros; ext1; simp [add_comm]

/-- Real vector space structure on `KatoSpace L T`. -/
instance : Module ℝ (KatoSpace L T) where
  one_smul := by intros; ext1; simp
  mul_smul := by intros; ext1; simp [mul_smul]
  smul_zero := by intros; ext1; simp
  smul_add := by intros; ext1; simp [smul_add]
  add_smul := by intros; ext1; simp [add_smul]
  zero_smul := by intros; ext1; simp

@[simp, grind =] theorem traj_zero : (0 : KatoSpace L T).traj = 0 := by rfl

@[simp, grind =] theorem traj_add (w₁ w₂ : KatoSpace L T) :
    (w₁ + w₂).traj = w₁.traj + w₂.traj := by rfl

@[simp, grind =] theorem traj_neg (w : KatoSpace L T) : (-w).traj = -w.traj := by rfl

@[simp, grind =] theorem traj_sub (w₁ w₂ : KatoSpace L T) :
    (w₁ - w₂).traj = w₁.traj - w₂.traj := by rfl

@[simp, grind =] theorem traj_smul (c : ℝ) (w : KatoSpace L T) :
    (c • w).traj = c • w.traj := by rfl

@[simp, grind =] theorem sobolev_zero : (0 : KatoSpace L T).sobolev = 0 := by rfl

@[simp, grind =] theorem sobolev_add (w₁ w₂ : KatoSpace L T) :
    (w₁ + w₂).sobolev = w₁.sobolev + w₂.sobolev := by rfl

@[simp, grind =] theorem sobolev_neg (w : KatoSpace L T) : (-w).sobolev = -w.sobolev := by rfl

@[simp, grind =] theorem sobolev_sub (w₁ w₂ : KatoSpace L T) :
    (w₁ - w₂).sobolev = w₁.sobolev - w₂.sobolev := by rfl

@[simp, grind =] theorem sobolev_smul (c : ℝ) (w : KatoSpace L T) :
    (c • w).sobolev = c • w.sobolev := by rfl

@[simp, grind =] theorem spatialDeriv_zero : (0 : KatoSpace L T).spatialDeriv = 0 :=
  map_zero (bochnerSpatialGradCLM L T)

@[simp, grind =] theorem spatialDeriv_add (w₁ w₂ : KatoSpace L T) :
    (w₁ + w₂).spatialDeriv = w₁.spatialDeriv + w₂.spatialDeriv :=
  map_add (bochnerSpatialGradCLM L T) w₁.sobolev w₂.sobolev

@[simp, grind =] theorem spatialDeriv_neg (w : KatoSpace L T) :
    (-w).spatialDeriv = -w.spatialDeriv :=
  map_neg (bochnerSpatialGradCLM L T) w.sobolev

@[simp, grind =] theorem spatialDeriv_sub (w₁ w₂ : KatoSpace L T) :
    (w₁ - w₂).spatialDeriv = w₁.spatialDeriv - w₂.spatialDeriv :=
  map_sub (bochnerSpatialGradCLM L T) w₁.sobolev w₂.sobolev

@[simp, grind =] theorem spatialDeriv_smul (c : ℝ) (w : KatoSpace L T) :
    (c • w).spatialDeriv = c • w.spatialDeriv :=
  map_smul (bochnerSpatialGradCLM L T) c w.sobolev

/-- Equality in $L^2(0, T; X_0)$ between the spatial value of `w.sobolev` and `w.traj`. -/
theorem spatialValue_sobolev_eq (w : KatoSpace L T) :
    bochnerSpatialValueCLM L T w.sobolev = contToLpSpatialPairCLM L T w.traj :=
  (mem_katoSubmodule_iff L T w.raw.1).mp w.raw.2

/-- Almost-everywhere compatibility between `w.sobolev t` and `w.traj t` on `(0, T)`. -/
theorem spatialValue_ae_eq_traj (w : KatoSpace L T) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      spatialH1PairValueCLM L (w.sobolev t) =
        w.traj (Set.projIcc 0 T (Fact.out : 0 < T).le t) := by
  have hLp := Lp.ext_iff.mp (spatialValue_sobolev_eq w)
  filter_upwards [bochnerSpatialValueCLM_apply_ae L T w.sobolev, hLp,
    contToLpSpatialPairCLM_apply_ae L T w.traj] with t h1 h2 h3
  exact h1.symm.trans (h2.trans h3)

/-- Almost-everywhere evaluation of `w.spatialDeriv` as `spatialH1PairGradCLM L (w.sobolev t)`. -/
theorem spatialDeriv_apply_ae (w : KatoSpace L T) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), w.spatialDeriv t = spatialH1PairGradCLM L (w.sobolev t) :=
  bochnerSpatialGradCLM_apply_ae L T w.sobolev

/-- Constructor building an element of `KatoSpace L T` from a continuous trajectory `traj`, a
Bochner Sobolev field `sobolev`, and almost-everywhere value compatibility on `(0, T)`. -/
def mkOfAeEq (traj : C(Icc 0 T, SpatialPairL2 L))
    (sobolev : Lp (SpatialH1Pair L) 2 (volume.restrict (Ioo 0 T)))
    (hcompat : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      spatialH1PairValueCLM L (sobolev t) =
        traj (Set.projIcc 0 T (Fact.out : 0 < T).le t)) :
    KatoSpace L T :=
  ⟨⟨(traj, sobolev), (mem_katoSubmodule_iff L T (traj, sobolev)).mpr <| Lp.ext <| by
    filter_upwards [bochnerSpatialValueCLM_apply_ae L T sobolev, hcompat,
      contToLpSpatialPairCLM_apply_ae L T traj] with t h1 h2 h3
    exact h1.trans (h2.trans h3.symm)⟩⟩

@[simp, grind =] theorem traj_mkOfAeEq (traj : C(Icc 0 T, SpatialPairL2 L))
    (sobolev : Lp (SpatialH1Pair L) 2 (volume.restrict (Ioo 0 T))) (hcompat) :
    (mkOfAeEq traj sobolev hcompat).traj = traj := by rfl

@[simp, grind =] theorem sobolev_mkOfAeEq (traj : C(Icc 0 T, SpatialPairL2 L))
    (sobolev : Lp (SpatialH1Pair L) 2 (volume.restrict (Ioo 0 T))) (hcompat) :
    (mkOfAeEq traj sobolev hcompat).sobolev = sobolev := by rfl

@[simp, grind =] theorem spatialDeriv_mkOfAeEq (traj : C(Icc 0 T, SpatialPairL2 L))
    (sobolev : Lp (SpatialH1Pair L) 2 (volume.restrict (Ioo 0 T))) (hcompat) :
    (mkOfAeEq traj sobolev hcompat).spatialDeriv = bochnerSpatialGradCLM L T sobolev := by rfl

/-- Two elements of `KatoSpace L T` with the same continuous trajectory are equal, by uniqueness
of weak spatial derivatives at almost every time `t ∈ (0, T)`. -/
theorem ext_traj {w₁ w₂ : KatoSpace L T} (h : w₁.traj = w₂.traj) : w₁ = w₂ := by
  ext1; apply Subtype.ext; refine Prod.ext h (Lp.ext ?_)
  filter_upwards [spatialValue_ae_eq_traj w₁, spatialValue_ae_eq_traj w₂] with t ht₁ ht₂
  change w₁.sobolev t = w₂.sobolev t
  exact spatialH1PairValueCLM_injective L (by rw [ht₁, ht₂, h])

/-- Two elements of `KatoSpace L T` with the same Bochner Sobolev field are equal. -/
theorem ext_sobolev {w₁ w₂ : KatoSpace L T} (h : w₁.sobolev = w₂.sobolev) : w₁ = w₂ :=
  ext_traj <| contToLpSpatialPairCLM_injective L T <| by
    rw [← spatialValue_sobolev_eq, ← spatialValue_sobolev_eq, h]

/-- Exact paper norm `‖w‖ = ‖w.traj‖ + ‖w.spatialDeriv‖` on `KatoSpace L T`. -/
instance : Norm (KatoSpace L T) where norm w := ‖w.traj‖ + ‖w.spatialDeriv‖

/-- Definitional unfolding of the `KatoSpace L T` norm. -/
@[simp, grind =] theorem norm_def (w : KatoSpace L T) : ‖w‖ = ‖w.traj‖ + ‖w.spatialDeriv‖ := by
  rfl

/-- `NormedSpace.Core` witness equipping `KatoSpace L T` with `‖w.traj‖ + ‖w.spatialDeriv‖`. -/
theorem katoNormedSpaceCore : NormedSpace.Core ℝ (KatoSpace L T) where
  norm_nonneg w := add_nonneg (norm_nonneg w.traj) (norm_nonneg w.spatialDeriv)
  norm_smul c w := by
    rw [norm_def, norm_def, traj_smul, spatialDeriv_smul, norm_smul, norm_smul, mul_add]
  norm_triangle w₁ w₂ := by
    rw [norm_def, norm_def, norm_def, traj_add, spatialDeriv_add]
    linarith [norm_add_le w₁.traj w₂.traj, norm_add_le w₁.spatialDeriv w₂.spatialDeriv]
  norm_eq_zero_iff w := by
    rw [norm_def]
    refine ⟨fun h0 ↦ ext_traj ?_, ?_⟩
    · have htraj0 : ‖w.traj‖ = 0 :=
        le_antisymm (by linarith [norm_nonneg w.spatialDeriv]) (norm_nonneg w.traj)
      exact (norm_eq_zero.mp htraj0).trans traj_zero.symm
    · rintro rfl; simp

/-- Normed group structure on `KatoSpace L T` with exact norm `‖w.traj‖ + ‖w.spatialDeriv‖`. -/
instance : NormedAddCommGroup (KatoSpace L T) := NormedAddCommGroup.ofCore katoNormedSpaceCore

/-- Real normed space structure on `KatoSpace L T`. -/
instance : NormedSpace ℝ (KatoSpace L T) := NormedSpace.ofCore katoNormedSpaceCore

/-- `‖w.traj‖ ≤ ‖w‖` for every `w ∈ KatoSpace L T`. -/
theorem norm_traj_le (w : KatoSpace L T) : ‖w.traj‖ ≤ ‖w‖ := by
  rw [norm_def]; linarith [norm_nonneg w.spatialDeriv]

/-- Pointwise-in-time bound `‖w.traj t‖ ≤ ‖w‖` for every `t ∈ [0, T]`. -/
theorem norm_traj_apply_le (w : KatoSpace L T) (t : Icc 0 T) : ‖w.traj t‖ ≤ ‖w‖ :=
  (ContinuousMap.norm_coe_le_norm w.traj t).trans (norm_traj_le w)

/-- `‖w.spatialDeriv‖ ≤ ‖w‖` for every `w ∈ KatoSpace L T`. -/
theorem norm_spatialDeriv_le (w : KatoSpace L T) : ‖w.spatialDeriv‖ ≤ ‖w‖ := by
  rw [norm_def]; linarith [norm_nonneg w.traj]

/-- Equivalence bound controlling the full Bochner $L^2(0, T; [H^1(0, L)]^2)$ norm by the
Kato norm: `‖w.sobolev‖ ≤ √(T + 1) * ‖w‖`. -/
theorem norm_sobolev_le_mul_norm (w : KatoSpace L T) :
    ‖w.sobolev‖ ≤ Real.sqrt (T + 1) * ‖w‖ := by
  have hT : (0 : ℝ) < T := Fact.out
  have hT1 : 0 ≤ T + 1 := by linarith
  have hpyth : ‖w.sobolev‖ ^ 2 =
      ‖contToLpSpatialPairCLM L T w.traj‖ ^ 2 + ‖w.spatialDeriv‖ ^ 2 := by
    rw [norm_sq_lp_spatialH1Pair_eq w.sobolev, spatialValue_sobolev_eq]; rfl
  have hsq : ‖w.sobolev‖ ^ 2 ≤ (Real.sqrt (T + 1) * ‖w‖) ^ 2 := by
    rw [hpyth, mul_pow, Real.sq_sqrt hT1, norm_def]
    have hcont := norm_sq_contToLpSpatialPairCLM_le L T w.traj
    nlinarith [sq_nonneg ‖w.traj‖, sq_nonneg ‖w.spatialDeriv‖,
      mul_nonneg (norm_nonneg w.traj) (norm_nonneg w.spatialDeriv)]
  have hnn : 0 ≤ Real.sqrt (T + 1) * ‖w‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg w)
  nlinarith [norm_nonneg w.sobolev]

private lemma norm_raw_le_mul_norm (w : KatoSpace L T) :
    ‖w.raw‖ ≤ Real.sqrt (T + 1) * ‖w‖ := by
  have hT : (0 : ℝ) < T := Fact.out
  have h1 : 1 ≤ Real.sqrt (T + 1) := Real.le_sqrt_of_sq_le (by linarith)
  change max ‖w.traj‖ ‖w.sobolev‖ ≤ _
  refine max_le ?_ (norm_sobolev_le_mul_norm w)
  calc
    ‖w.traj‖ ≤ 1 * ‖w‖ := by rw [one_mul]; exact norm_traj_le w
    _ ≤ Real.sqrt (T + 1) * ‖w‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg w)

private lemma norm_le_two_mul_norm_raw (p : katoSubmodule L T) :
    ‖(⟨p⟩ : KatoSpace L T)‖ ≤ 2 * ‖p‖ := by
  change ‖p.1.1‖ + ‖bochnerSpatialGradCLM L T p.1.2‖ ≤ 2 * max ‖p.1.1‖ ‖p.1.2‖
  have hgrad_sq : ‖bochnerSpatialGradCLM L T p.1.2‖ ^ 2 ≤ ‖p.1.2‖ ^ 2 := by
    rw [norm_sq_lp_spatialH1Pair_eq p.1.2]
    linarith [sq_nonneg ‖bochnerSpatialValueCLM L T p.1.2‖]
  have hgrad : ‖bochnerSpatialGradCLM L T p.1.2‖ ≤ ‖p.1.2‖ := by
    nlinarith [norm_nonneg (bochnerSpatialGradCLM L T p.1.2), norm_nonneg p.1.2]
  linarith [le_max_left ‖p.1.1‖ ‖p.1.2‖, le_max_right ‖p.1.1‖ ‖p.1.2‖]

/-- Continuous linear equivalence between `KatoSpace L T` and `katoSubmodule L T`. -/
def rawCLE : KatoSpace L T ≃L[ℝ] katoSubmodule L T :=
  ContinuousLinearEquiv.equivOfInverse
    (LinearMap.mkContinuous
      ({ toFun := KatoSpace.raw
         map_add' := fun w₁ w₂ ↦ raw_add w₁ w₂
         map_smul' := fun c w ↦ raw_smul c w } : KatoSpace L T →ₗ[ℝ] katoSubmodule L T)
      (Real.sqrt (T + 1))
      (fun w ↦ by rw [LinearMap.coe_mk, AddHom.coe_mk]; exact norm_raw_le_mul_norm w))
    (LinearMap.mkContinuous
      ({ toFun := fun p ↦ ⟨p⟩
         map_add' := fun p q ↦ by ext1; exact (raw_add ⟨p⟩ ⟨q⟩).symm
         map_smul' := fun c p ↦ by ext1; exact (raw_smul c ⟨p⟩).symm } :
        katoSubmodule L T →ₗ[ℝ] KatoSpace L T)
      2
      (fun p ↦ by rw [LinearMap.coe_mk, AddHom.coe_mk]; exact norm_le_two_mul_norm_raw p))
    (by intro w; ext1; rfl) (by intro p; rfl)

/-- Completeness of the Banach space `KatoSpace L T`. -/
instance : CompleteSpace (KatoSpace L T) := by
  let uEquiv : KatoSpace L T ≃ᵤ katoSubmodule L T :=
    { toEquiv := (rawCLE (L := L) (T := T)).toEquiv
      uniformContinuous_toFun :=
        (rawCLE (L := L) (T := T)).toContinuousLinearMap.uniformContinuous
      uniformContinuous_invFun :=
        (rawCLE (L := L) (T := T)).symm.toContinuousLinearMap.uniformContinuous }
  exact uEquiv.completeSpace_iff.mpr inferInstance

/-- Continuous linear projection `KatoSpace L T →L[ℝ] C([0, T], X₀)` onto the trajectory. -/
def trajCLM : KatoSpace L T →L[ℝ] C(Icc 0 T, SpatialPairL2 L) :=
  LinearMap.mkContinuous
    ({ toFun := traj, map_add' := traj_add, map_smul' := traj_smul } :
      KatoSpace L T →ₗ[ℝ] C(Icc 0 T, SpatialPairL2 L))
    1 (fun w ↦ by rw [LinearMap.coe_mk, AddHom.coe_mk, one_mul]; exact norm_traj_le w)

/-- Continuous linear projection `KatoSpace L T →L[ℝ] L²(0, T; [H¹(0, L)]²)` onto the Bochner
spatial Sobolev representative. -/
def sobolevCLM : KatoSpace L T →L[ℝ] Lp (SpatialH1Pair L) 2 (volume.restrict (Ioo 0 T)) :=
  LinearMap.mkContinuous
    ({ toFun := sobolev, map_add' := sobolev_add, map_smul' := sobolev_smul } :
      KatoSpace L T →ₗ[ℝ] Lp (SpatialH1Pair L) 2 (volume.restrict (Ioo 0 T)))
    (Real.sqrt (T + 1))
    (fun w ↦ by rw [LinearMap.coe_mk, AddHom.coe_mk]; exact norm_sobolev_le_mul_norm w)

/-- Continuous linear projection `KatoSpace L T →L[ℝ] L²(0, T; X₀)` onto the weak spatial
derivative `(u_x, v_x)`. -/
def spatialDerivCLM : KatoSpace L T →L[ℝ] Lp (SpatialPairL2 L) 2 (volume.restrict (Ioo 0 T)) :=
  LinearMap.mkContinuous
    ({ toFun := spatialDeriv
       map_add' := spatialDeriv_add
       map_smul' := spatialDeriv_smul } :
      KatoSpace L T →ₗ[ℝ] Lp (SpatialPairL2 L) 2 (volume.restrict (Ioo 0 T)))
    1 (fun w ↦ by rw [LinearMap.coe_mk, AddHom.coe_mk, one_mul]; exact norm_spatialDeriv_le w)

/-- Continuous linear time-evaluation `w ↦ w.traj t` at `t ∈ [0, T]`. -/
def evalCLM (t : Icc 0 T) : KatoSpace L T →L[ℝ] SpatialPairL2 L :=
  (ContinuousMap.evalCLM ℝ t).comp trajCLM

@[simp, grind =] theorem trajCLM_apply (w : KatoSpace L T) :
    trajCLM w = w.traj := by simp [trajCLM]

@[simp, grind =] theorem sobolevCLM_apply (w : KatoSpace L T) :
    sobolevCLM w = w.sobolev := by simp [sobolevCLM]

@[simp, grind =] theorem spatialDerivCLM_apply (w : KatoSpace L T) :
    spatialDerivCLM w = w.spatialDeriv := by simp [spatialDerivCLM]

@[simp, grind =] theorem evalCLM_apply (t : Icc 0 T) (w : KatoSpace L T) :
    evalCLM t w = w.traj t := by simp [evalCLM]

/-- Homogeneous Dirichlet boundary predicate on `KatoSpace L T`: for almost every `t ∈ (0, T)`,
both spatial components of `w.sobolev t` belong to $H_0^1(0, L)$. -/
def IsZeroBoundary (w : KatoSpace L T) : Prop :=
  ∀ᵐ t ∂volume.restrict (Ioo 0 T),
    SpatialH1Pair.fst (w.sobolev t) ∈ TauCeti.w1p0Submodule volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2 ∧
      SpatialH1Pair.snd (w.sobolev t) ∈ TauCeti.w1p0Submodule volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2

/-- Definitional unfolding of `KatoSpace.IsZeroBoundary`. -/
theorem isZeroBoundary_def (w : KatoSpace L T) :
    w.IsZeroBoundary =
      (∀ᵐ t ∂volume.restrict (Ioo 0 T),
        SpatialH1Pair.fst (w.sobolev t) ∈ TauCeti.w1p0Submodule volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2 ∧
          SpatialH1Pair.snd (w.sobolev t) ∈
            TauCeti.w1p0Submodule volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2) := by rfl

@[simp, grind =] theorem isZeroBoundary_iff (w : KatoSpace L T) :
    w.IsZeroBoundary ↔
      ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        SpatialH1Pair.fst (w.sobolev t) ∈ TauCeti.w1p0Submodule volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2 ∧
          SpatialH1Pair.snd (w.sobolev t) ∈
            TauCeti.w1p0Submodule volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2 := by rfl

/-- The zero element of `KatoSpace L T` satisfies `IsZeroBoundary`. -/
theorem isZeroBoundary_zero : (0 : KatoSpace L T).IsZeroBoundary := by
  rw [isZeroBoundary_iff, sobolev_zero]
  filter_upwards [Lp.coeFn_zero (SpatialH1Pair L) 2 (volume.restrict (Ioo 0 T))] with t ht
  rw [ht, Pi.zero_apply]; exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩

/-- `IsZeroBoundary` is closed under addition. -/
theorem IsZeroBoundary.add {w₁ w₂ : KatoSpace L T} (h₁ : w₁.IsZeroBoundary)
    (h₂ : w₂.IsZeroBoundary) : (w₁ + w₂).IsZeroBoundary := by
  rw [isZeroBoundary_iff] at h₁ h₂ ⊢
  filter_upwards [h₁, h₂, Lp.coeFn_add w₁.sobolev w₂.sobolev] with t ht₁ ht₂ hadd
  rw [sobolev_add, hadd, Pi.add_apply]
  exact ⟨Submodule.add_mem _ ht₁.1 ht₂.1, Submodule.add_mem _ ht₁.2 ht₂.2⟩

/-- `IsZeroBoundary` is closed under scalar multiplication. -/
theorem IsZeroBoundary.smul {w : KatoSpace L T} (c : ℝ) (hw : w.IsZeroBoundary) :
    (c • w).IsZeroBoundary := by
  rw [isZeroBoundary_iff] at hw ⊢
  filter_upwards [hw, Lp.coeFn_smul c w.sobolev] with t ht hsmul
  rw [sobolev_smul, hsmul, Pi.smul_apply]
  exact ⟨Submodule.smul_mem _ c ht.1, Submodule.smul_mem _ c ht.2⟩

/-- `IsZeroBoundary` is closed under subtraction. -/
theorem IsZeroBoundary.sub {w₁ w₂ : KatoSpace L T} (h₁ : w₁.IsZeroBoundary)
    (h₂ : w₂.IsZeroBoundary) : (w₁ - w₂).IsZeroBoundary := by
  rw [sub_eq_add_neg]; simpa using h₁.add (h₂.smul (-1))

/-- The subset `{w : KatoSpace L T | w.IsZeroBoundary}` is topologically closed in
`KatoSpace L T`, preserving homogeneous Dirichlet traces under limits and integrals. -/
theorem isClosed_setOf_isZeroBoundary :
    IsClosed {w : KatoSpace L T | w.IsZeroBoundary} := by
  set S : Set (SpatialH1Pair L) :=
    {uv | SpatialH1Pair.fst uv ∈ TauCeti.w1p0Submodule volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2 ∧
      SpatialH1Pair.snd uv ∈ TauCeti.w1p0Submodule volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2}
  have hS_closed : IsClosed S :=
    ((TauCeti.w1p0Submodule volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2).isClosed.preimage
      (SpatialH1Pair.fstCLM L).continuous).inter
      ((TauCeti.w1p0Submodule volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2).isClosed.preimage
        (SpatialH1Pair.sndCLM L).continuous)
  refine IsSeqClosed.isClosed fun u w hu hw ↦ ?_
  have hsob : Tendsto (fun n ↦ (u n).sobolev) atTop (𝓝 w.sobolev) := by
    simpa only [Function.comp_def, sobolevCLM_apply] using
      (sobolevCLM.continuous.tendsto w).comp hw
  obtain ⟨ns, -, hns⟩ := (tendstoInMeasure_of_tendsto_Lp hsob).exists_seq_tendsto_ae
  have hall : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ k : ℕ, (u (ns k)).sobolev t ∈ S :=
    ae_all_iff.mpr fun k ↦ hu (ns k)
  rw [Set.mem_ofPred_eq, isZeroBoundary_iff]
  filter_upwards [hns, hall] with t ht hmem
  exact hS_closed.mem_of_tendsto ht (Eventually.of_forall hmem)

end KatoSpace

end Papers.arxiv_2408_15705

end
