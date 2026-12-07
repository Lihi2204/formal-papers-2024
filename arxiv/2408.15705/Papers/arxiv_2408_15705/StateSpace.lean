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

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.MeasureTheory.Function.LpSpace.Complete
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Spatial and Weighted Delay Hilbert State Spaces for the Hirota–Satsuma System

This module defines the $L^2$ spatial and delay carrier spaces, the weighted Hilbert state space
$H = [L^2(0, L)]^2 \times L^2(0, 1)$, and the total energy functional for the feedback boundary
stabilization of the Hirota–Satsuma system with constant time-delay (`arXiv:2408.15705v2`):

1. **Spatial and delay $L^2$ spaces**: `SpatialL2 L` ($L^2(0, L)$), `SpatialPairL2 L`
   ($X_0 = [L^2(0, L)]^2$ with the Euclidean $L^2$ product norm and inner product), and `DelayL2`
   ($L^2(0, 1)$), together with `mkPair`, `fst`, `snd`, `fstCLM`, `sndCLM`, extensionality,
   squared-norm decomposition, and inner-product identities.
2. **State space and total energy**: `HirotaSatsumaState L β h` carrying $(u, v, z)$, its real
   vector space structure, and `HirotaSatsumaState.totalEnergy`
   $E(u, v, z) = \frac{1}{2}(\|u\|_{L^2}^2 + \|v\|_{L^2}^2 + \beta h \|z\|_{L^2}^2)$ with scaling,
   nonnegativity, and set-integral formulas.
3. **Weighted Hilbert structure**: under `[Fact (0 < β)]` and `[Fact (0 < h)]`, the linear
   isometric equivalence `HirotaSatsumaState.toWeightedProdₗᵢ` onto
   `WithLp 2 (SpatialPairL2 L × DelayL2)`, inducing `NormedAddCommGroup`,
   `InnerProductSpace ℝ`, `CompleteSpace`, `totalEnergy_eq_half_norm_sq`, component projections
   `spatialPairCLM`, `uCLM`, `vCLM`, `zCLM`, and the isometric zero-delay embedding
   `ofSpatialPairₗᵢ` / `ofSpatialPairCLM`.

## Main declarations

* `Papers.«arxiv-2408.15705».SpatialL2`, `Papers.«arxiv-2408.15705».SpatialPairL2`,
  `Papers.«arxiv-2408.15705».DelayL2`: spatial and transport-delay $L^2$ spaces.
* `Papers.«arxiv-2408.15705».HirotaSatsumaState`: state triple $(u, v, z)$ in
  $H = [L^2(0, L)]^2 \times L^2(0, 1)$.
* `Papers.«arxiv-2408.15705».HirotaSatsumaState.totalEnergy`,
  `Papers.«arxiv-2408.15705».HirotaSatsumaState.totalEnergy_eq_setIntegral`: total energy
  functional and its set-integral representation.
* `Papers.«arxiv-2408.15705».HirotaSatsumaState.toWeightedProd`,
  `Papers.«arxiv-2408.15705».HirotaSatsumaState.toWeightedProdₗᵢ`,
  `Papers.«arxiv-2408.15705».HirotaSatsumaState.inner_def`,
  `Papers.«arxiv-2408.15705».HirotaSatsumaState.norm_sq_eq`,
  `Papers.«arxiv-2408.15705».HirotaSatsumaState.totalEnergy_eq_half_norm_sq`: weighted Hilbert
  inner product, completeness, and energy-norm identity.
* `Papers.«arxiv-2408.15705».HirotaSatsumaState.spatialPairCLM`,
  `Papers.«arxiv-2408.15705».HirotaSatsumaState.uCLM`,
  `Papers.«arxiv-2408.15705».HirotaSatsumaState.vCLM`,
  `Papers.«arxiv-2408.15705».HirotaSatsumaState.zCLM`,
  `Papers.«arxiv-2408.15705».HirotaSatsumaState.ofSpatialPairₗᵢ`,
  `Papers.«arxiv-2408.15705».HirotaSatsumaState.ofSpatialPairCLM`: continuous linear component
  projections and isometric spatial-pair embedding into $H$.

## Source correspondence

* `main.tex` (`arXiv:2408.15705v2`):
  * Section 1.1: spatial pair space $X_0 = [L^2(0, L)]^2$
    (`Papers.«arxiv-2408.15705».SpatialPairL2`), delay space $L^2(0, 1)$
    (`Papers.«arxiv-2408.15705».DelayL2`), and state space $H = X_0 \times L^2(0, 1)$
    (`Papers.«arxiv-2408.15705».HirotaSatsumaState`).
  * `\label{eq:En}` (Section 1.1): total energy functional
    `Papers.«arxiv-2408.15705».HirotaSatsumaState.totalEnergy` and
    `Papers.«arxiv-2408.15705».HirotaSatsumaState.totalEnergy_eq_setIntegral`.
  * Section 2.1: weighted Hilbert inner product on $H$
    (`Papers.«arxiv-2408.15705».HirotaSatsumaState.inner_def`,
    `Papers.«arxiv-2408.15705».HirotaSatsumaState.norm_sq_eq`,
    `Papers.«arxiv-2408.15705».HirotaSatsumaState.totalEnergy_eq_half_norm_sq`, and
    `Papers.«arxiv-2408.15705».HirotaSatsumaState.toWeightedProdₗᵢ`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_15705

open MeasureTheory Set Filter
open scoped InnerProductSpace

/-! ### Spatial $L^2$, delay $L^2$, and coupled spatial pair $X_0$ -/

/-- Spatial square-integrable scalar function space $L^2(0, L)$. -/
abbrev SpatialL2 (L : ℝ) := Lp ℝ 2 (volume.restrict (Ioo 0 L))

/-- Coupled spatial wave state space $X_0 = [L^2(0, L)]^2$ with the Euclidean product norm. -/
abbrev SpatialPairL2 (L : ℝ) := WithLp 2 (SpatialL2 L × SpatialL2 L)

/-- Transport delay history space $L^2(0, 1)$. -/
abbrev DelayL2 := Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))

namespace SpatialPairL2

/-- Pair constructor `(u, v) ↦ WithLp.toLp 2 (u, v)` in `SpatialPairL2 L`. -/
def mkPair {L : ℝ} (u v : SpatialL2 L) : SpatialPairL2 L := WithLp.toLp 2 (u, v)

/-- First component projection `SpatialPairL2 L → SpatialL2 L`. -/
def fst {L : ℝ} (uv : SpatialPairL2 L) : SpatialL2 L := (WithLp.ofLp uv).1

/-- Second component projection `SpatialPairL2 L → SpatialL2 L`. -/
def snd {L : ℝ} (uv : SpatialPairL2 L) : SpatialL2 L := (WithLp.ofLp uv).2

/-- Continuous linear first projection `SpatialPairL2 L →L[ℝ] SpatialL2 L`. -/
def fstCLM (L : ℝ) : SpatialPairL2 L →L[ℝ] SpatialL2 L :=
  WithLp.fstL 2 ℝ (SpatialL2 L) (SpatialL2 L)

/-- Continuous linear second projection `SpatialPairL2 L →L[ℝ] SpatialL2 L`. -/
def sndCLM (L : ℝ) : SpatialPairL2 L →L[ℝ] SpatialL2 L :=
  WithLp.sndL 2 ℝ (SpatialL2 L) (SpatialL2 L)

@[simp, grind =] theorem fstCLM_apply {L : ℝ} (uv : SpatialPairL2 L) :
    fstCLM L uv = fst uv := by rfl

@[simp, grind =] theorem sndCLM_apply {L : ℝ} (uv : SpatialPairL2 L) :
    sndCLM L uv = snd uv := by rfl

@[simp, grind =] theorem fst_mkPair {L : ℝ} (u v : SpatialL2 L) : fst (mkPair u v) = u := by rfl

@[simp, grind =] theorem snd_mkPair {L : ℝ} (u v : SpatialL2 L) : snd (mkPair u v) = v := by rfl

@[simp, grind =] theorem mkPair_fst_snd {L : ℝ} (uv : SpatialPairL2 L) :
    mkPair (fst uv) (snd uv) = uv := by rfl

@[simp, grind =] theorem mkPair_zero_zero (L : ℝ) : mkPair (0 : SpatialL2 L) 0 = 0 := by rfl

@[simp, grind =] theorem fst_zero (L : ℝ) : fst (0 : SpatialPairL2 L) = 0 := by rfl

@[simp, grind =] theorem snd_zero (L : ℝ) : snd (0 : SpatialPairL2 L) = 0 := by rfl

@[simp, grind =] theorem fst_add {L : ℝ} (uv₁ uv₂ : SpatialPairL2 L) :
    fst (uv₁ + uv₂) = fst uv₁ + fst uv₂ := by rfl

@[simp, grind =] theorem snd_add {L : ℝ} (uv₁ uv₂ : SpatialPairL2 L) :
    snd (uv₁ + uv₂) = snd uv₁ + snd uv₂ := by rfl

@[simp, grind =] theorem fst_neg {L : ℝ} (uv : SpatialPairL2 L) : fst (-uv) = -fst uv := by rfl

@[simp, grind =] theorem snd_neg {L : ℝ} (uv : SpatialPairL2 L) : snd (-uv) = -snd uv := by rfl

@[simp, grind =] theorem fst_sub {L : ℝ} (uv₁ uv₂ : SpatialPairL2 L) :
    fst (uv₁ - uv₂) = fst uv₁ - fst uv₂ := by rfl

@[simp, grind =] theorem snd_sub {L : ℝ} (uv₁ uv₂ : SpatialPairL2 L) :
    snd (uv₁ - uv₂) = snd uv₁ - snd uv₂ := by rfl

@[simp, grind =] theorem fst_smul {L : ℝ} (c : ℝ) (uv : SpatialPairL2 L) :
    fst (c • uv) = c • fst uv := by rfl

@[simp, grind =] theorem snd_smul {L : ℝ} (c : ℝ) (uv : SpatialPairL2 L) :
    snd (c • uv) = c • snd uv := by rfl

/-- Extensionality for `SpatialPairL2 L` via `fst` and `snd`. -/
@[ext] theorem ext {L : ℝ} {uv₁ uv₂ : SpatialPairL2 L} (h₁ : fst uv₁ = fst uv₂)
    (h₂ : snd uv₁ = snd uv₂) : uv₁ = uv₂ :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (SpatialL2 L) (SpatialL2 L)).injective
    (Prod.ext h₁ h₂)

/-- Squared norm identity on `SpatialPairL2 L`. -/
theorem norm_sq_eq {L : ℝ} (uv : SpatialPairL2 L) : ‖uv‖ ^ 2 = ‖fst uv‖ ^ 2 + ‖snd uv‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 uv

/-- Squared norm of a pair `SpatialPairL2.mkPair u v`. -/
@[simp] theorem norm_sq_mkPair {L : ℝ} (u v : SpatialL2 L) :
    ‖mkPair u v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := norm_sq_eq (mkPair u v)

/-- Inner product decomposition on `SpatialPairL2 L`. -/
theorem inner_eq {L : ℝ} (uv₁ uv₂ : SpatialPairL2 L) :
    ⟪uv₁, uv₂⟫_ℝ = ⟪fst uv₁, fst uv₂⟫_ℝ + ⟪snd uv₁, snd uv₂⟫_ℝ :=
  WithLp.prod_inner_apply uv₁ uv₂

/-- Inner product of pairs `SpatialPairL2.mkPair u₁ v₁` and `SpatialPairL2.mkPair u₂ v₂`. -/
@[grind =] theorem inner_mkPair {L : ℝ} (u₁ v₁ u₂ v₂ : SpatialL2 L) :
    ⟪mkPair u₁ v₁, mkPair u₂ v₂⟫_ℝ = ⟪u₁, u₂⟫_ℝ + ⟪v₁, v₂⟫_ℝ :=
  inner_eq (mkPair u₁ v₁) (mkPair u₂ v₂)

end SpatialPairL2

/-! ### Weighted state Hilbert space $H$ and total energy functional -/

/-- Full state triple `(u, v, z)` in $H = [L^2(0, L)]^2 \times L^2(0, 1)$ for the Hirota–Satsuma
system on `(0, L)` with feedback delay gain `β` and time-delay `h`. -/
@[ext]
structure HirotaSatsumaState (L β h : ℝ) where
  /-- First spatial wave component `u ∈ L²(0, L)`. -/
  u : SpatialL2 L
  /-- Second spatial wave component `v ∈ L²(0, L)`. -/
  v : SpatialL2 L
  /-- Boundary transport delay history `z ∈ L²(0, 1)`. -/
  z : DelayL2

namespace HirotaSatsumaState

section Algebra

variable {L β h : ℝ}

/-- Zero state `(0, 0, 0)` in `HirotaSatsumaState L β h`. -/
instance : Zero (HirotaSatsumaState L β h) := ⟨⟨0, 0, 0⟩⟩

/-- Componentwise addition on `HirotaSatsumaState L β h`. -/
instance : Add (HirotaSatsumaState L β h) := ⟨fun U V ↦ ⟨U.u + V.u, U.v + V.v, U.z + V.z⟩⟩

/-- Componentwise negation on `HirotaSatsumaState L β h`. -/
instance : Neg (HirotaSatsumaState L β h) := ⟨fun U ↦ ⟨-U.u, -U.v, -U.z⟩⟩

/-- Componentwise subtraction on `HirotaSatsumaState L β h`. -/
instance : Sub (HirotaSatsumaState L β h) := ⟨fun U V ↦ ⟨U.u - V.u, U.v - V.v, U.z - V.z⟩⟩

/-- Componentwise real scalar multiplication on `HirotaSatsumaState L β h`. -/
instance : SMul ℝ (HirotaSatsumaState L β h) := ⟨fun c U ↦ ⟨c • U.u, c • U.v, c • U.z⟩⟩

/-- Componentwise natural-number scalar multiplication on `HirotaSatsumaState L β h`. -/
instance : SMul ℕ (HirotaSatsumaState L β h) := ⟨fun n U ↦ ⟨n • U.u, n • U.v, n • U.z⟩⟩

/-- Componentwise integer scalar multiplication on `HirotaSatsumaState L β h`. -/
instance : SMul ℤ (HirotaSatsumaState L β h) := ⟨fun n U ↦ ⟨n • U.u, n • U.v, n • U.z⟩⟩

@[simp, grind =] theorem u_zero : (0 : HirotaSatsumaState L β h).u = 0 := by rfl

@[simp, grind =] theorem v_zero : (0 : HirotaSatsumaState L β h).v = 0 := by rfl

@[simp, grind =] theorem z_zero : (0 : HirotaSatsumaState L β h).z = 0 := by rfl

@[simp, grind =] theorem mk_zero : (⟨0, 0, 0⟩ : HirotaSatsumaState L β h) = 0 := by rfl

@[simp, grind =] theorem u_add (U V : HirotaSatsumaState L β h) : (U + V).u = U.u + V.u := by rfl

@[simp, grind =] theorem v_add (U V : HirotaSatsumaState L β h) : (U + V).v = U.v + V.v := by rfl

@[simp, grind =] theorem z_add (U V : HirotaSatsumaState L β h) : (U + V).z = U.z + V.z := by rfl

@[simp, grind =] theorem u_neg (U : HirotaSatsumaState L β h) : (-U).u = -U.u := by rfl

@[simp, grind =] theorem v_neg (U : HirotaSatsumaState L β h) : (-U).v = -U.v := by rfl

@[simp, grind =] theorem z_neg (U : HirotaSatsumaState L β h) : (-U).z = -U.z := by rfl

@[simp, grind =] theorem u_sub (U V : HirotaSatsumaState L β h) : (U - V).u = U.u - V.u := by rfl

@[simp, grind =] theorem v_sub (U V : HirotaSatsumaState L β h) : (U - V).v = U.v - V.v := by rfl

@[simp, grind =] theorem z_sub (U V : HirotaSatsumaState L β h) : (U - V).z = U.z - V.z := by rfl

@[simp, grind =] theorem u_smul (c : ℝ) (U : HirotaSatsumaState L β h) :
    (c • U).u = c • U.u := by rfl

@[simp, grind =] theorem v_smul (c : ℝ) (U : HirotaSatsumaState L β h) :
    (c • U).v = c • U.v := by rfl

@[simp, grind =] theorem z_smul (c : ℝ) (U : HirotaSatsumaState L β h) :
    (c • U).z = c • U.z := by rfl

@[simp, grind =] theorem u_nsmul (n : ℕ) (U : HirotaSatsumaState L β h) :
    (n • U).u = n • U.u := by rfl

@[simp, grind =] theorem v_nsmul (n : ℕ) (U : HirotaSatsumaState L β h) :
    (n • U).v = n • U.v := by rfl

@[simp, grind =] theorem z_nsmul (n : ℕ) (U : HirotaSatsumaState L β h) :
    (n • U).z = n • U.z := by rfl

@[simp, grind =] theorem u_zsmul (n : ℤ) (U : HirotaSatsumaState L β h) :
    (n • U).u = n • U.u := by rfl

@[simp, grind =] theorem v_zsmul (n : ℤ) (U : HirotaSatsumaState L β h) :
    (n • U).v = n • U.v := by rfl

@[simp, grind =] theorem z_zsmul (n : ℤ) (U : HirotaSatsumaState L β h) :
    (n • U).z = n • U.z := by rfl

/-- Abelian group structure on `HirotaSatsumaState L β h`. -/
instance : AddCommGroup (HirotaSatsumaState L β h) where
  add_assoc := by intros; ext1 <;> simp [add_assoc]
  zero_add := by intros; ext1 <;> simp
  add_zero := by intros; ext1 <;> simp
  nsmul n U := n • U
  nsmul_zero := by intros; ext1 <;> simp
  nsmul_succ n U := by ext1 <;> simp [succ_nsmul]
  neg_add_cancel := by intros; ext1 <;> simp
  sub_eq_add_neg := by intros; ext1 <;> simp [sub_eq_add_neg]
  zsmul n U := n • U
  zsmul_zero' := by intros; ext1 <;> simp
  zsmul_succ' n U := by ext1 <;> simp [add_smul]
  zsmul_neg' n U := by ext1 <;> simp [add_smul]
  add_comm := by intros; ext1 <;> simp [add_comm]

/-- Real vector space structure on `HirotaSatsumaState L β h`. -/
instance : Module ℝ (HirotaSatsumaState L β h) where
  one_smul := by intros; ext1 <;> simp
  mul_smul := by intros; ext1 <;> simp [mul_smul]
  smul_zero := by intros; ext1 <;> simp
  smul_add := by intros; ext1 <;> simp [smul_add]
  add_smul := by intros; ext1 <;> simp [add_smul]
  zero_smul := by intros; ext1 <;> simp

/-- Total energy functional
`E(U) = (1 / 2) * (‖U.u‖ ^ 2 + ‖U.v‖ ^ 2 + β * h * ‖U.z‖ ^ 2)` associated with a state `U`. -/
def totalEnergy (U : HirotaSatsumaState L β h) : ℝ :=
  (1 / 2) * (‖U.u‖ ^ 2 + ‖U.v‖ ^ 2 + β * h * ‖U.z‖ ^ 2)

/-- Definitional unfolding of `totalEnergy`. -/
theorem totalEnergy_def (U : HirotaSatsumaState L β h) :
    totalEnergy U = (1 / 2) * (‖U.u‖ ^ 2 + ‖U.v‖ ^ 2 + β * h * ‖U.z‖ ^ 2) := by rfl

@[simp, grind =] theorem totalEnergy_zero : totalEnergy (0 : HirotaSatsumaState L β h) = 0 := by
  simp [totalEnergy]

@[simp, grind =] theorem totalEnergy_neg (U : HirotaSatsumaState L β h) :
    totalEnergy (-U) = totalEnergy U := by simp [totalEnergy]

/-- Quadratic scaling of `totalEnergy` under scalar multiplication. -/
theorem totalEnergy_smul (c : ℝ) (U : HirotaSatsumaState L β h) :
    totalEnergy (c • U) = c ^ 2 * totalEnergy U := by
  simp only [totalEnergy, u_smul, v_smul, z_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- Nonnegativity of `totalEnergy U` whenever `0 ≤ β` and `0 ≤ h`. -/
theorem totalEnergy_nonneg (hβ : 0 ≤ β) (hh : 0 ≤ h) (U : HirotaSatsumaState L β h) :
    0 ≤ totalEnergy U := by rw [totalEnergy_def]; positivity

private lemma setIntegral_sq_eq_norm_sq {s : Set ℝ} (f : Lp ℝ 2 (volume.restrict s)) :
    ∫ x in s, (f x) ^ 2 = ‖f‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq f]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs, sq_abs])

/-- Set-integral representation of `totalEnergy U` over `(0, L)` and `(0, 1)`. -/
theorem totalEnergy_eq_setIntegral (U : HirotaSatsumaState L β h) :
    totalEnergy U =
      (1 / 2) * (∫ x in Ioo 0 L, ((U.u x) ^ 2 + (U.v x) ^ 2)) +
        (β / 2) * h * (∫ ρ in Ioo (0 : ℝ) 1, (U.z ρ) ^ 2) := by
  have hadd : ∫ x in Ioo 0 L, ((U.u x) ^ 2 + (U.v x) ^ 2) =
      (∫ x in Ioo 0 L, (U.u x) ^ 2) + ∫ x in Ioo 0 L, (U.v x) ^ 2 :=
    integral_add (Lp.memLp U.u).integrable_sq (Lp.memLp U.v).integrable_sq
  rw [hadd, setIntegral_sq_eq_norm_sq U.u, setIntegral_sq_eq_norm_sq U.v,
    setIntegral_sq_eq_norm_sq U.z, totalEnergy_def]
  ring

end Algebra

section Hilbert

variable {L β h : ℝ} [Fact (0 < β)] [Fact (0 < h)]

/-- Linear equivalence identifying `HirotaSatsumaState L β h` with the unweighted $L^2$ product
`WithLp 2 (SpatialPairL2 L × DelayL2)` via rescaling `z ↦ √(β * h) • z`. -/
def toWeightedProd :
    HirotaSatsumaState L β h ≃ₗ[ℝ] WithLp 2 (SpatialPairL2 L × DelayL2) where
  toFun U := WithLp.toLp 2 (SpatialPairL2.mkPair U.u U.v, Real.sqrt (β * h) • U.z)
  map_add' U V := by
    apply WithLp.ofLp_injective; ext1
    · rfl
    · exact smul_add (Real.sqrt (β * h)) U.z V.z
  map_smul' c U := by
    apply WithLp.ofLp_injective; ext1
    · rfl
    · exact smul_comm (Real.sqrt (β * h)) c U.z
  invFun P := ⟨SpatialPairL2.fst (WithLp.ofLp P).1, SpatialPairL2.snd (WithLp.ofLp P).1,
    (Real.sqrt (β * h))⁻¹ • (WithLp.ofLp P).2⟩
  left_inv U := by
    have hne : Real.sqrt (β * h) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos Fact.out Fact.out)).ne'
    ext <;> simp [inv_smul_smul₀ hne]
  right_inv P := by
    have hne : Real.sqrt (β * h) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos Fact.out Fact.out)).ne'
    apply WithLp.ofLp_injective; ext1
    · exact SpatialPairL2.mkPair_fst_snd (WithLp.ofLp P).1
    · exact smul_inv_smul₀ hne (WithLp.ofLp P).2

@[simp, grind =] theorem toWeightedProd_apply (U : HirotaSatsumaState L β h) :
    toWeightedProd U =
      WithLp.toLp 2 (SpatialPairL2.mkPair U.u U.v, Real.sqrt (β * h) • U.z) := by rfl

/-- Weighted Hilbert norm structure on `HirotaSatsumaState L β h` induced by `toWeightedProd`. -/
instance : NormedAddCommGroup (HirotaSatsumaState L β h) :=
  NormedAddCommGroup.induced _ _ (toWeightedProd : HirotaSatsumaState L β h ≃ₗ[ℝ] _)
    toWeightedProd.injective

/-- Weighted real inner product structure on `HirotaSatsumaState L β h` induced by
`toWeightedProd`. -/
instance : InnerProductSpace ℝ (HirotaSatsumaState L β h) :=
  InnerProductSpace.induced (toWeightedProd : HirotaSatsumaState L β h ≃ₗ[ℝ] _)

/-- Linear isometric equivalence between `HirotaSatsumaState L β h` and
`WithLp 2 (SpatialPairL2 L × DelayL2)`. -/
def toWeightedProdₗᵢ :
    HirotaSatsumaState L β h ≃ₗᵢ[ℝ] WithLp 2 (SpatialPairL2 L × DelayL2) :=
  { toWeightedProd with norm_map' := fun _ ↦ rfl }

@[simp, grind =] theorem coe_toWeightedProdₗᵢ :
    ⇑(toWeightedProdₗᵢ : HirotaSatsumaState L β h ≃ₗᵢ[ℝ] _) = toWeightedProd := by rfl

/-- Completeness of the weighted state Hilbert space `HirotaSatsumaState L β h`. -/
instance : CompleteSpace (HirotaSatsumaState L β h) :=
  (toWeightedProdₗᵢ (L := L) (β := β) (h := h)).toIsometryEquiv.completeSpace_iff.2 inferInstance

/-- Weighted inner product formula on `HirotaSatsumaState L β h`. -/
@[simp] theorem inner_def (U V : HirotaSatsumaState L β h) :
    ⟪U, V⟫_ℝ = ⟪U.u, V.u⟫_ℝ + ⟪U.v, V.v⟫_ℝ + β * h * ⟪U.z, V.z⟫_ℝ := by
  have hnn : 0 ≤ β * h := (mul_pos (Fact.out : 0 < β) (Fact.out : 0 < h)).le
  change ⟪toWeightedProd U, toWeightedProd V⟫_ℝ = _
  rw [WithLp.prod_inner_apply]
  simp only [toWeightedProd_apply, SpatialPairL2.inner_mkPair,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  rw [← mul_assoc, Real.mul_self_sqrt hnn]

/-- Weighted squared-norm formula on `HirotaSatsumaState L β h`. -/
theorem norm_sq_eq (U : HirotaSatsumaState L β h) :
    ‖U‖ ^ 2 = ‖U.u‖ ^ 2 + ‖U.v‖ ^ 2 + β * h * ‖U.z‖ ^ 2 := by
  have hnn : 0 ≤ β * h := (mul_pos (Fact.out : 0 < β) (Fact.out : 0 < h)).le
  change ‖toWeightedProd U‖ ^ 2 = _
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp only [WithLp.fst, WithLp.snd, toWeightedProd_apply, SpatialPairL2.norm_sq_mkPair,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt hnn]

/-- Identification of `totalEnergy U` with half the squared weighted Hilbert norm on $H$. -/
@[simp] theorem totalEnergy_eq_half_norm_sq (U : HirotaSatsumaState L β h) :
    totalEnergy U = (1 / 2) * ‖U‖ ^ 2 := by rw [norm_sq_eq, totalEnergy_def]

/-- Continuous linear projection `H →L[ℝ] X₀` onto the spatial wave pair `(u, v)`. -/
def spatialPairCLM : HirotaSatsumaState L β h →L[ℝ] SpatialPairL2 L :=
  (WithLp.fstL 2 ℝ (SpatialPairL2 L) DelayL2).comp
    toWeightedProdₗᵢ.toLinearIsometry.toContinuousLinearMap

/-- Continuous linear projection onto the first spatial wave component `u ∈ L²(0, L)`. -/
def uCLM : HirotaSatsumaState L β h →L[ℝ] SpatialL2 L :=
  (SpatialPairL2.fstCLM L).comp spatialPairCLM

/-- Continuous linear projection onto the second spatial wave component `v ∈ L²(0, L)`. -/
def vCLM : HirotaSatsumaState L β h →L[ℝ] SpatialL2 L :=
  (SpatialPairL2.sndCLM L).comp spatialPairCLM

/-- Continuous linear projection onto the transport delay component `z ∈ L²(0, 1)`. -/
def zCLM : HirotaSatsumaState L β h →L[ℝ] DelayL2 :=
  (Real.sqrt (β * h))⁻¹ • ((WithLp.sndL 2 ℝ (SpatialPairL2 L) DelayL2).comp
    toWeightedProdₗᵢ.toLinearIsometry.toContinuousLinearMap)

@[simp, grind =] theorem spatialPairCLM_apply (U : HirotaSatsumaState L β h) :
    spatialPairCLM U = SpatialPairL2.mkPair U.u U.v := by rfl

@[simp, grind =] theorem uCLM_apply (U : HirotaSatsumaState L β h) : uCLM U = U.u := by rfl

@[simp, grind =] theorem vCLM_apply (U : HirotaSatsumaState L β h) : vCLM U = U.v := by rfl

@[simp, grind =] theorem zCLM_apply (U : HirotaSatsumaState L β h) : zCLM U = U.z := by
  have hne : Real.sqrt (β * h) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos Fact.out Fact.out)).ne'
  simp [zCLM, inv_smul_smul₀ hne]

/-- Isometric linear embedding `X₀ →ₗᵢ[ℝ] H` sending `(u, v)` to `(u, v, 0)`. -/
def ofSpatialPairₗᵢ : SpatialPairL2 L →ₗᵢ[ℝ] HirotaSatsumaState L β h where
  toFun uv := ⟨SpatialPairL2.fst uv, SpatialPairL2.snd uv, 0⟩
  map_add' _ _ := by ext1 <;> simp
  map_smul' _ _ := by ext1 <;> simp
  norm_map' uv := by
    rw [LinearMap.coe_mk, AddHom.coe_mk]
    have hsq : ‖(⟨SpatialPairL2.fst uv, SpatialPairL2.snd uv, 0⟩ :
        HirotaSatsumaState L β h)‖ ^ 2 = ‖uv‖ ^ 2 := by
      rw [norm_sq_eq, SpatialPairL2.norm_sq_eq]; simp
    nlinarith [norm_nonneg (⟨SpatialPairL2.fst uv, SpatialPairL2.snd uv, 0⟩ :
      HirotaSatsumaState L β h), norm_nonneg uv]

/-- Continuous linear isometric embedding `X₀ →L[ℝ] H` sending `(u, v)` to `(u, v, 0)`. -/
def ofSpatialPairCLM : SpatialPairL2 L →L[ℝ] HirotaSatsumaState L β h :=
  ofSpatialPairₗᵢ.toContinuousLinearMap

@[simp, grind =] theorem u_ofSpatialPairₗᵢ (uv : SpatialPairL2 L) :
    (ofSpatialPairₗᵢ (β := β) (h := h) uv).u = SpatialPairL2.fst uv := by rfl

@[simp, grind =] theorem v_ofSpatialPairₗᵢ (uv : SpatialPairL2 L) :
    (ofSpatialPairₗᵢ (β := β) (h := h) uv).v = SpatialPairL2.snd uv := by rfl

@[simp, grind =] theorem z_ofSpatialPairₗᵢ (uv : SpatialPairL2 L) :
    (ofSpatialPairₗᵢ (β := β) (h := h) uv).z = 0 := by rfl

@[simp, grind =] theorem u_ofSpatialPairCLM (uv : SpatialPairL2 L) :
    (ofSpatialPairCLM (β := β) (h := h) uv).u = SpatialPairL2.fst uv := by
  simp [ofSpatialPairCLM, ofSpatialPairₗᵢ]

@[simp, grind =] theorem v_ofSpatialPairCLM (uv : SpatialPairL2 L) :
    (ofSpatialPairCLM (β := β) (h := h) uv).v = SpatialPairL2.snd uv := by
  simp [ofSpatialPairCLM, ofSpatialPairₗᵢ]

@[simp, grind =] theorem z_ofSpatialPairCLM (uv : SpatialPairL2 L) :
    (ofSpatialPairCLM (β := β) (h := h) uv).z = 0 := by
  simp [ofSpatialPairCLM, ofSpatialPairₗᵢ]

@[simp, grind =] theorem norm_ofSpatialPairCLM (uv : SpatialPairL2 L) :
    ‖ofSpatialPairCLM (β := β) (h := h) uv‖ = ‖uv‖ := ofSpatialPairₗᵢ.norm_map uv

/-- Left-inverse identity `spatialPairCLM (ofSpatialPairCLM uv) = uv`. -/
@[grind =] theorem spatialPairCLM_ofSpatialPairCLM (uv : SpatialPairL2 L) :
    spatialPairCLM (ofSpatialPairCLM (β := β) (h := h) uv) = uv := by ext1 <;> simp

end Hilbert

end HirotaSatsumaState

end Papers.arxiv_2408_15705

end
