module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amanda E. Diegel, Cheng Wang, Steven M.
   Wise, "Convergence Analysis of a Preconditioned Steepest Descent Solver for the Cahn-Hilliard
   Equation with Logarithmic Potential", arXiv:2401.16316 (v2),
   https://arxiv.org/abs/2401.16316v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.PeriodicSobolev.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Analysis.Holder.Iterated
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Periodic $C^k_{\mathrm{per}}(\Omega)$ Function Spaces on the 2D Torus

Banach space `TorusCk k` representing $C^k_{\mathrm{per}}(\Omega)$ on the 2D unit torus
$\Omega = [0,1]^2$ (`UnitAddTorus (Fin 2)`), together with continuous inclusions `toLowerL`,
pointwise evaluation, coordinate partial derivatives `partialDerivL`, periodic Laplacian
`laplacianL`, integration-by-parts identities on $\mathbb{T}^2$, and the continuous embedding
`toPeriodicL2` into $L^2(\mathbb{T}^2)$.

## Main declarations

- `Papers.arxiv_2401_16316.TorusCk`: Banach space $C^k_{\mathrm{per}}(\Omega)$ of periodic
  $C^k$ functions on `UnitAddTorus (Fin 2)`.
- `Papers.arxiv_2401_16316.TorusCk.toContinuousMapL`,
  `Papers.arxiv_2401_16316.TorusCk.toLowerL`,
  `Papers.arxiv_2401_16316.TorusCk.toPeriodicL2`: canonical embeddings into $C_{\mathrm{per}}$,
  lower $C^{k_1}_{\mathrm{per}}$, and $L^2_{\mathrm{per}}$.
- `Papers.arxiv_2401_16316.TorusCk.partialDerivL`,
  `Papers.arxiv_2401_16316.TorusCk.laplacianL`,
  `Papers.arxiv_2401_16316.TorusCk.gradNormAt`: spatial derivatives and gradient magnitude.
- `Papers.arxiv_2401_16316.TorusCk.integral_partialDerivL_eq_zero`,
  `Papers.arxiv_2401_16316.TorusCk.integral_mul_partialDerivL`,
  `Papers.arxiv_2401_16316.TorusCk.integral_mul_laplacianL_eq_neg_grad`: periodic
  integration by parts on $\mathbb{T}^2$.

## Source correspondence

- `psd_final.tex` (arXiv:2401.16316v2), Sections 1 and 2.2:
  periodic spaces $C_{\mathrm{per}}(\Omega)$, $C^2_{\mathrm{per}}(\Omega)$, and
  $C^6_{\mathrm{per}}(\Omega)$.

## Formalization notes

None in the definitions and identities established in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_16316

open MeasureTheory Set Filter TopologicalSpace
open scoped NNReal ContDiff InnerProductSpace

/-- Periodic lift of a function `f : UnitAddTorus (Fin 2) → ℝ` to `Fin 2 → ℝ`. -/
def torusLift (f : UnitAddTorus (Fin 2) → ℝ) : (Fin 2 → ℝ) → ℝ :=
  fun x ↦ f fun i ↦ (x i : UnitAddCircle)

lemma torusLift_def (f : UnitAddTorus (Fin 2) → ℝ) :
    torusLift f = fun x ↦ f fun i ↦ (x i : UnitAddCircle) := by
  rfl

@[simp]
lemma torusLift_apply (f : UnitAddTorus (Fin 2) → ℝ) (x : Fin 2 → ℝ) :
    torusLift f x = f fun i ↦ (x i : UnitAddCircle) := by
  rfl

private lemma ckZero_coe_neg {k : ℕ}
    (f : TauCeti.CkHolderSpace k (0 : ℝ≥0) (Fin 2 → ℝ) ℝ) (x : Fin 2 → ℝ) :
    (-f) x = -f x := by
  rw [← neg_one_smul ℝ f, TauCeti.CkHolderSpace.coe_smul, Pi.smul_apply, smul_eq_mul, neg_one_mul]

private lemma ckZero_coe_sub {k : ℕ}
    (f g : TauCeti.CkHolderSpace k (0 : ℝ≥0) (Fin 2 → ℝ) ℝ) (x : Fin 2 → ℝ) :
    (f - g) x = f x - g x := by
  rw [sub_eq_add_neg, TauCeti.CkHolderSpace.coe_add, Pi.add_apply, ckZero_coe_neg, sub_eq_add_neg]

/-- Submodule of `ℤ²`-periodic maps inside `TauCeti.CkHolderSpace k 0 (Fin 2 → ℝ) ℝ`. -/
def periodicTorusCkSubmodule (k : ℕ) :
    Submodule ℝ (TauCeti.CkHolderSpace k (0 : ℝ≥0) (Fin 2 → ℝ) ℝ) where
  carrier := {f | ∀ (x : Fin 2 → ℝ) (m : Fin 2 → ℤ), f (x + fun i ↦ (m i : ℝ)) = f x}
  zero_mem' x m := by simp
  add_mem' {f g} hf hg x m := by
    simp only [Set.mem_ofPred_eq, TauCeti.CkHolderSpace.coe_add, Pi.add_apply] at hf hg ⊢
    rw [hf x m, hg x m]
  smul_mem' c {f} hf x m := by
    simp only [Set.mem_ofPred_eq, TauCeti.CkHolderSpace.coe_smul, Pi.smul_apply,
      smul_eq_mul] at hf ⊢
    rw [hf x m]

@[simp]
theorem mem_periodicTorusCkSubmodule_iff {k : ℕ}
    (f : TauCeti.CkHolderSpace k (0 : ℝ≥0) (Fin 2 → ℝ) ℝ) :
    f ∈ periodicTorusCkSubmodule k ↔
      ∀ (x : Fin 2 → ℝ) (m : Fin 2 → ℤ), f (x + fun i ↦ (m i : ℝ)) = f x :=
  Iff.rfl

private def ckZeroEvalL {k : ℕ} (x : Fin 2 → ℝ) :
    TauCeti.CkHolderSpace k (0 : ℝ≥0) (Fin 2 → ℝ) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f x
      map_add' := fun f g ↦ by simp
      map_smul' := fun c f ↦ by simp }
    1 fun f ↦ by
      rw [one_mul]
      exact f.norm_apply_le x

theorem isClosed_periodicTorusCkSubmodule (k : ℕ) :
    IsClosed (periodicTorusCkSubmodule k :
      Set (TauCeti.CkHolderSpace k (0 : ℝ≥0) (Fin 2 → ℝ) ℝ)) := by
  have hset : (periodicTorusCkSubmodule k :
        Set (TauCeti.CkHolderSpace k (0 : ℝ≥0) (Fin 2 → ℝ) ℝ)) =
      ⋂ (x : Fin 2 → ℝ) (m : Fin 2 → ℤ),
        (fun f ↦ ckZeroEvalL (x + fun i ↦ (m i : ℝ)) f - ckZeroEvalL x f) ⁻¹' {0} := by
    ext f
    simp [mem_periodicTorusCkSubmodule_iff, ckZeroEvalL, sub_eq_zero]
  rw [hset]
  refine isClosed_iInter fun x ↦ isClosed_iInter fun m ↦ isClosed_singleton.preimage ?_
  exact (ckZeroEvalL (x + fun i ↦ (m i : ℝ))).continuous.sub (ckZeroEvalL x).continuous

instance instCompleteSpace_periodicTorusCkSubmodule (k : ℕ) :
    CompleteSpace (periodicTorusCkSubmodule k) :=
  (isClosed_periodicTorusCkSubmodule k).completeSpace_coe

/-- Periodic $C^k_{\mathrm{per}}(\Omega)$ Banach space on `UnitAddTorus (Fin 2)` for order `k : ℕ`,
modeled as the closed `ℤ²`-periodic subspace of `TauCeti.CkHolderSpace k 0 (Fin 2 → ℝ) ℝ`. -/
structure TorusCk (k : ℕ) where
  /-- Underlying `ℤ²`-periodic element in `periodicTorusCkSubmodule k`. -/
  toSubmodule : periodicTorusCkSubmodule k

namespace TorusCk

/-- Underlying `TauCeti.CkHolderSpace` element on `Fin 2 → ℝ`. -/
@[expose] def toCkHolderSpace {k : ℕ} (u : TorusCk k) :
    TauCeti.CkHolderSpace k (0 : ℝ≥0) (Fin 2 → ℝ) ℝ :=
  u.toSubmodule.1

theorem periodic {k : ℕ} (u : TorusCk k) (x : Fin 2 → ℝ) (m : Fin 2 → ℤ) :
    u.toCkHolderSpace (x + fun i ↦ (m i : ℝ)) = u.toCkHolderSpace x :=
  u.toSubmodule.2 x m

theorem toSubmodule_injective {k : ℕ} :
    Function.Injective (toSubmodule (k := k)) := by
  rintro ⟨u⟩ ⟨v⟩ rfl
  rfl

theorem toCkHolderSpace_injective {k : ℕ} :
    Function.Injective (toCkHolderSpace (k := k)) := by
  intro u v huv
  exact toSubmodule_injective (Subtype.ext huv)

/-- Pointwise evaluation of a `TorusCk` element on `UnitAddTorus (Fin 2)` via canonical lifts. -/
def toFun {k : ℕ} (u : TorusCk k) (z : UnitAddTorus (Fin 2)) : ℝ :=
  u.toCkHolderSpace (fun i ↦ (z i).out)

theorem toFun_toTorus {k : ℕ} (u : TorusCk k) (x : Fin 2 → ℝ) :
    u.toFun (fun i ↦ (x i : UnitAddCircle)) = u.toCkHolderSpace x := by
  have hcoe : (fun i : Fin 2 ↦ (((fun j ↦ (x j : UnitAddCircle)) i).out : UnitAddCircle)) =
      fun i ↦ (x i : UnitAddCircle) := by
    ext i
    simp
  obtain ⟨m, hm⟩ := TauCeti.UnitAddTorus.coe_eq_coe_iff.1 hcoe.symm
  dsimp only [toFun]
  rw [hm]
  exact u.periodic x m

theorem toFun_injective {k : ℕ} : Function.Injective (toFun (k := k)) := by
  intro u v huv
  apply toCkHolderSpace_injective
  apply TauCeti.CkHolderSpace.ext
  intro x
  have h := congrFun huv (fun i ↦ (x i : UnitAddCircle))
  rwa [toFun_toTorus, toFun_toTorus] at h

instance instFunLike {k : ℕ} : FunLike (TorusCk k) (UnitAddTorus (Fin 2)) ℝ where
  coe := toFun
  coe_injective := toFun_injective

@[ext]
theorem ext {k : ℕ} {u v : TorusCk k} (h : ∀ z, u z = v z) : u = v :=
  DFunLike.ext u v h

@[simp]
theorem coe_toTorus {k : ℕ} (u : TorusCk k) (x : Fin 2 → ℝ) :
    u (fun i ↦ (x i : UnitAddCircle)) = u.toCkHolderSpace x :=
  toFun_toTorus u x

@[simp]
theorem torusLift_coe {k : ℕ} (u : TorusCk k) :
    torusLift u = (u.toCkHolderSpace : (Fin 2 → ℝ) → ℝ) :=
  funext fun x ↦ coe_toTorus u x

instance instZero {k : ℕ} : Zero (TorusCk k) := ⟨⟨0⟩⟩
instance instAdd {k : ℕ} : Add (TorusCk k) := ⟨fun u v ↦ ⟨u.toSubmodule + v.toSubmodule⟩⟩
instance instNeg {k : ℕ} : Neg (TorusCk k) := ⟨fun u ↦ ⟨-u.toSubmodule⟩⟩
instance instSub {k : ℕ} : Sub (TorusCk k) := ⟨fun u v ↦ ⟨u.toSubmodule - v.toSubmodule⟩⟩
instance instSMulReal {k : ℕ} : SMul ℝ (TorusCk k) := ⟨fun c u ↦ ⟨c • u.toSubmodule⟩⟩
instance instSMulNat {k : ℕ} : SMul ℕ (TorusCk k) := ⟨fun n u ↦ ⟨n • u.toSubmodule⟩⟩
instance instSMulInt {k : ℕ} : SMul ℤ (TorusCk k) := ⟨fun n u ↦ ⟨n • u.toSubmodule⟩⟩

@[simp] theorem toSubmodule_zero {k : ℕ} : (0 : TorusCk k).toSubmodule = 0 := rfl
@[simp] theorem toSubmodule_add {k : ℕ} (u v : TorusCk k) :
    (u + v).toSubmodule = u.toSubmodule + v.toSubmodule := rfl
@[simp] theorem toSubmodule_neg {k : ℕ} (u : TorusCk k) : (-u).toSubmodule = -u.toSubmodule := rfl
@[simp] theorem toSubmodule_sub {k : ℕ} (u v : TorusCk k) :
    (u - v).toSubmodule = u.toSubmodule - v.toSubmodule := rfl
@[simp] theorem toSubmodule_smul {k : ℕ} (c : ℝ) (u : TorusCk k) :
    (c • u).toSubmodule = c • u.toSubmodule := rfl

@[simp] theorem toCkHolderSpace_zero {k : ℕ} : (0 : TorusCk k).toCkHolderSpace = 0 := rfl
@[simp] theorem toCkHolderSpace_add {k : ℕ} (u v : TorusCk k) :
    (u + v).toCkHolderSpace = u.toCkHolderSpace + v.toCkHolderSpace := rfl
@[simp] theorem toCkHolderSpace_neg {k : ℕ} (u : TorusCk k) :
    (-u).toCkHolderSpace = -u.toCkHolderSpace := rfl
@[simp] theorem toCkHolderSpace_sub {k : ℕ} (u v : TorusCk k) :
    (u - v).toCkHolderSpace = u.toCkHolderSpace - v.toCkHolderSpace := rfl
@[simp] theorem toCkHolderSpace_smul {k : ℕ} (c : ℝ) (u : TorusCk k) :
    (c • u).toCkHolderSpace = c • u.toCkHolderSpace := rfl
@[simp] theorem toCkHolderSpace_nsmul {k : ℕ} (n : ℕ) (u : TorusCk k) :
    (n • u).toCkHolderSpace = n • u.toCkHolderSpace := rfl
@[simp] theorem toCkHolderSpace_zsmul {k : ℕ} (n : ℤ) (u : TorusCk k) :
    (n • u).toCkHolderSpace = n • u.toCkHolderSpace := rfl

@[simp] theorem coe_zero {k : ℕ} (z : UnitAddTorus (Fin 2)) : (0 : TorusCk k) z = 0 := by
  change (0 : TauCeti.CkHolderSpace k (0 : ℝ≥0) (Fin 2 → ℝ) ℝ) _ = 0
  simp

@[simp] theorem coe_add {k : ℕ} (u v : TorusCk k) (z : UnitAddTorus (Fin 2)) :
    (u + v) z = u z + v z := by
  change (u.toCkHolderSpace + v.toCkHolderSpace) _ = _
  simp only [TauCeti.CkHolderSpace.coe_add, Pi.add_apply]
  rfl

@[simp] theorem coe_neg {k : ℕ} (u : TorusCk k) (z : UnitAddTorus (Fin 2)) : (-u) z = -u z := by
  change (-u.toCkHolderSpace) _ = _
  exact ckZero_coe_neg _ _

@[simp] theorem coe_sub {k : ℕ} (u v : TorusCk k) (z : UnitAddTorus (Fin 2)) :
    (u - v) z = u z - v z := by
  change (u.toCkHolderSpace - v.toCkHolderSpace) _ = _
  exact ckZero_coe_sub _ _ _

@[simp] theorem coe_smul {k : ℕ} (c : ℝ) (u : TorusCk k) (z : UnitAddTorus (Fin 2)) :
    (c • u) z = c * u z := by
  change (c • u.toCkHolderSpace) _ = _
  simp only [TauCeti.CkHolderSpace.coe_smul, Pi.smul_apply, smul_eq_mul]
  rfl

instance instAddCommGroup {k : ℕ} : AddCommGroup (TorusCk k) :=
  Function.Injective.addCommGroup toCkHolderSpace toCkHolderSpace_injective
    toCkHolderSpace_zero toCkHolderSpace_add toCkHolderSpace_neg toCkHolderSpace_sub
    (fun u n ↦ toCkHolderSpace_nsmul n u) (fun u n ↦ toCkHolderSpace_zsmul n u)

instance instModuleReal {k : ℕ} : Module ℝ (TorusCk k) :=
  Function.Injective.module ℝ
    ({ toFun := toCkHolderSpace, map_zero' := toCkHolderSpace_zero,
       map_add' := toCkHolderSpace_add } :
      TorusCk k →+ TauCeti.CkHolderSpace k (0 : ℝ≥0) (Fin 2 → ℝ) ℝ)
    toCkHolderSpace_injective fun c u ↦ toCkHolderSpace_smul c u

instance instNorm {k : ℕ} : Norm (TorusCk k) := ⟨fun u ↦ ‖u.toCkHolderSpace‖⟩

theorem norm_def {k : ℕ} (u : TorusCk k) : ‖u‖ = ‖u.toCkHolderSpace‖ := rfl

instance instNormedAddCommGroup {k : ℕ} : NormedAddCommGroup (TorusCk k) :=
  NormedAddCommGroup.ofCore
    { norm_nonneg := fun u ↦ norm_nonneg u.toCkHolderSpace
      norm_smul := fun (c : ℝ) u ↦ norm_smul c u.toCkHolderSpace
      norm_triangle := fun u v ↦ norm_add_le u.toCkHolderSpace v.toCkHolderSpace
      norm_eq_zero_iff := fun u ↦ by
        rw [norm_def, norm_eq_zero]
        exact ⟨fun h ↦ toCkHolderSpace_injective h, fun h ↦ by rw [h, toCkHolderSpace_zero]⟩ }

instance instNormedSpace {k : ℕ} : NormedSpace ℝ (TorusCk k) where
  norm_smul_le c u := (norm_smul c u.toCkHolderSpace).le

private theorem isometry_toSubmodule {k : ℕ} :
    Isometry (toSubmodule : TorusCk k → periodicTorusCkSubmodule k) :=
  Isometry.of_dist_eq fun u v ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    exact (Submodule.norm_coe (u.toSubmodule - v.toSubmodule)).symm

instance instCompleteSpace {k : ℕ} : CompleteSpace (TorusCk k) :=
  (isometry_toSubmodule.isUniformInducing.completeSpace_congr (fun s ↦ ⟨⟨s⟩, rfl⟩)).2
    inferInstance

theorem contDiff {k : ℕ} (u : TorusCk k) : ContDiff ℝ k (torusLift u) := by
  rw [torusLift_coe]
  exact u.toCkHolderSpace.contDiff

theorem continuous {k : ℕ} (u : TorusCk k) : Continuous (u : UnitAddTorus (Fin 2) → ℝ) := by
  refine TauCeti.UnitAddTorus.isOpenQuotientMap_coe.isQuotientMap.continuous_iff.2 ?_
  change Continuous (torusLift u)
  exact u.contDiff.continuous

theorem norm_apply_le {k : ℕ} (u : TorusCk k) (z : UnitAddTorus (Fin 2)) : |u z| ≤ ‖u‖ :=
  u.toCkHolderSpace.norm_apply_le _

theorem iteratedFDeriv_apply_le {k : ℕ} (u : TorusCk k) {j : ℕ} (hj : j ≤ k) (x : Fin 2 → ℝ) :
    ‖iteratedFDeriv ℝ j u.toCkHolderSpace x‖ ≤ ‖u‖ :=
  u.toCkHolderSpace.norm_iteratedFDeriv_apply_le hj x

/-- Continuous pointwise evaluation functional on `TorusCk k`. -/
def evalCLM {k : ℕ} (z : UnitAddTorus (Fin 2)) : TorusCk k →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ u z
      map_add' := fun u v ↦ coe_add u v z
      map_smul' := fun c u ↦ coe_smul c u z }
    1 fun u ↦ by
      rw [one_mul]
      exact u.norm_apply_le z

@[simp]
theorem evalCLM_apply {k : ℕ} (z : UnitAddTorus (Fin 2)) (u : TorusCk k) :
    evalCLM z u = u z := by
  unfold evalCLM
  rfl

private lemma memHolder_zero_of_bound {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {g : E → F} {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x, ‖g x‖ ≤ M) :
    HolderWith (⟨2 * M, mul_nonneg zero_le_two hM0⟩ : ℝ≥0) (0 : ℝ≥0) g := by
  intro x₁ x₂
  simp only [NNReal.coe_zero, ENNReal.rpow_zero, mul_one, edist_dist, dist_eq_norm]
  have hbd : ‖g x₁ - g x₂‖ ≤ 2 * M := (norm_sub_le (g x₁) (g x₂)).trans (by linarith [hM x₁, hM x₂])
  rw [← @ENNReal.ofReal_coe_nnreal ⟨2 * M, mul_nonneg zero_le_two hM0⟩]
  exact ENNReal.ofReal_le_ofReal hbd

/-- Construct a `TorusCk k` element from a periodic `C^k` function on `Fin 2 → ℝ` with explicit
derivative bounds `B i`. -/
def ofBounds {k : ℕ} (f : (Fin 2 → ℝ) → ℝ) (hf : ContDiff ℝ k f)
    (hper : ∀ (x : Fin 2 → ℝ) (m : Fin 2 → ℤ), f (x + fun i ↦ (m i : ℝ)) = f x)
    (B : Fin (k + 1) → ℝ) (hB0 : ∀ i, 0 ≤ B i)
    (hbdd : ∀ (i : Fin (k + 1)) (x : Fin 2 → ℝ), ‖iteratedFDeriv ℝ i f x‖ ≤ B i) :
    TorusCk k :=
  ⟨⟨TauCeti.CkHolderSpace.ofContDiff f hf
      (fun i hi ↦ ⟨B ⟨i, Nat.lt_succ_of_le hi⟩, hbdd ⟨i, Nat.lt_succ_of_le hi⟩⟩)
      (memHolder_zero_of_bound (hB0 (Fin.last k)) (hbdd (Fin.last k))).memHolder,
    fun x m ↦ by
      simp only [TauCeti.CkHolderSpace.coe_ofContDiff]
      exact hper x m⟩⟩

@[simp]
lemma ofBounds_toCkHolderSpace {k : ℕ} (f : (Fin 2 → ℝ) → ℝ) (hf : ContDiff ℝ k f)
    (hper : ∀ (x : Fin 2 → ℝ) (m : Fin 2 → ℤ), f (x + fun i ↦ (m i : ℝ)) = f x)
    (B : Fin (k + 1) → ℝ) (hB0 : ∀ i, 0 ≤ B i)
    (hbdd : ∀ (i : Fin (k + 1)) (x : Fin 2 → ℝ), ‖iteratedFDeriv ℝ i f x‖ ≤ B i) :
    ((ofBounds f hf hper B hB0 hbdd).toCkHolderSpace : (Fin 2 → ℝ) → ℝ) = f := by
  change (TauCeti.CkHolderSpace.ofContDiff f hf _ _ : (Fin 2 → ℝ) → ℝ) = f
  exact TauCeti.CkHolderSpace.coe_ofContDiff f hf _ _

lemma norm_ofBounds_le {k : ℕ} (f : (Fin 2 → ℝ) → ℝ) (hf : ContDiff ℝ k f)
    (hper : ∀ (x : Fin 2 → ℝ) (m : Fin 2 → ℤ), f (x + fun i ↦ (m i : ℝ)) = f x)
    (B : Fin (k + 1) → ℝ) (hB0 : ∀ i, 0 ≤ B i)
    (hbdd : ∀ (i : Fin (k + 1)) (x : Fin 2 → ℝ), ‖iteratedFDeriv ℝ i f x‖ ≤ B i) :
    ‖ofBounds f hf hper B hB0 hbdd‖ ≤ (∑ i : Fin (k + 1), B i) + 2 * B (Fin.last k) := by
  let u := ofBounds f hf hper B hB0 hbdd
  rw [norm_def, u.toCkHolderSpace.norm_eq]
  have hsum : ∑ i : Fin (k + 1), ‖u.toCkHolderSpace.iteratedFDeriv i‖ ≤
      ∑ i : Fin (k + 1), B i := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    refine (BoundedContinuousFunction.norm_le (hB0 i)).mpr fun x ↦ ?_
    change ‖u.toCkHolderSpace.iteratedFDeriv i x‖ ≤ B i
    rw [← u.toCkHolderSpace.iteratedFDeriv_eq i x,
      show (u.toCkHolderSpace : (Fin 2 → ℝ) → ℝ) = f from
        ofBounds_toCkHolderSpace f hf hper B hB0 hbdd]
    exact hbdd i x
  have hhold : (nnHolderNorm 0 (iteratedFDeriv ℝ k u.toCkHolderSpace) : ℝ) ≤
      2 * B (Fin.last k) := by
    rw [show (u.toCkHolderSpace : (Fin 2 → ℝ) → ℝ) = f from
      ofBounds_toCkHolderSpace f hf hper B hB0 hbdd]
    exact_mod_cast (memHolder_zero_of_bound (hB0 (Fin.last k)) (hbdd (Fin.last k))).nnholderNorm_le
  exact add_le_add hsum hhold

private lemma exists_forall_norm_iteratedFDeriv_le_real {k : ℕ} (f : UnitAddTorus (Fin 2) → ℝ)
    (hf : ContDiff ℝ k (torusLift f)) (i : Fin (k + 1)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : Fin 2 → ℝ, ‖iteratedFDeriv ℝ i (torusLift f) x‖ ≤ M := by
  let g : (Fin 2 → ℝ) → ℝ := fun x ↦ ‖iteratedFDeriv ℝ i (torusLift f) x‖
  have hg_cont : Continuous g :=
    (hf.continuous_iteratedFDeriv (by exact_mod_cast i.is_le)).norm
  let box : Set (Fin 2 → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1
  have hbox_cpt : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hbox_ne : box.Nonempty := ⟨0, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩⟩
  obtain ⟨x₀, -, hx₀⟩ := hbox_cpt.exists_isMaxOn hbox_ne hg_cont.continuousOn
  refine ⟨max (g x₀) 0, le_max_right _ _, fun x ↦ ?_⟩
  let m : Fin 2 → ℤ := fun j ↦ -⌊x j⌋
  let y : Fin 2 → ℝ := x + fun j ↦ (m j : ℝ)
  have hy_mem : y ∈ box := by
    intro j _
    change 0 ≤ x j + ((-(⌊x j⌋ : ℤ) : ℤ) : ℝ) ∧ x j + ((-(⌊x j⌋ : ℤ) : ℤ) : ℝ) ≤ 1
    push_cast
    have hfl := Int.floor_le (x j)
    have hlt := Int.lt_floor_add_one (x j)
    constructor <;> linarith
  have hper_lift : ∀ z : Fin 2 → ℝ,
      torusLift f (z + fun j ↦ (m j : ℝ)) = torusLift f z := fun z ↦
    TauCeti.UnitAddTorus.periodic_comp_coe f m z
  have hiter_eq : iteratedFDeriv ℝ i (torusLift f) y = iteratedFDeriv ℝ i (torusLift f) x := by
    have hcomp : torusLift f = fun z ↦ torusLift f (z + fun j ↦ (m j : ℝ)) :=
      (funext hper_lift).symm
    have heq : iteratedFDeriv ℝ i (fun z ↦ torusLift f (z + fun j ↦ (m j : ℝ))) x =
        iteratedFDeriv ℝ i (torusLift f) (x + fun j ↦ (m j : ℝ)) := by
      rw [iteratedFDeriv_comp_add_right]
    conv_rhs => rw [hcomp]
    exact heq.symm
  have hle : g x ≤ g x₀ := by
    change ‖iteratedFDeriv ℝ i (torusLift f) x‖ ≤ g x₀
    rw [← hiter_eq]
    exact hx₀ hy_mem
  exact hle.trans (le_max_left _ _)

/-- Construct a `TorusCk k` element from `f : UnitAddTorus (Fin 2) → ℝ` with `C^k` lift. -/
def ofTorusContDiff {k : ℕ} (f : UnitAddTorus (Fin 2) → ℝ) (hf : ContDiff ℝ k (torusLift f)) :
    TorusCk k :=
  let ex := fun i : Fin (k + 1) ↦ exists_forall_norm_iteratedFDeriv_le_real f hf i
  ofBounds (torusLift f) hf
    (fun x m ↦ TauCeti.UnitAddTorus.periodic_comp_coe f m x)
    (fun i ↦ (ex i).choose) (fun i ↦ (ex i).choose_spec.1)
    (fun i x ↦ (ex i).choose_spec.2 x)

@[simp]
theorem coe_ofTorusContDiff {k : ℕ} (f : UnitAddTorus (Fin 2) → ℝ)
    (hf : ContDiff ℝ k (torusLift f)) :
    (ofTorusContDiff f hf : UnitAddTorus (Fin 2) → ℝ) = f := by
  ext z
  obtain ⟨x, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
  rw [coe_toTorus]
  dsimp only [ofTorusContDiff]
  exact congrFun (ofBounds_toCkHolderSpace (torusLift f) hf _ _ _ _) x

/-- Forgetful continuous linear embedding `TorusCk k →L[ℝ] C(UnitAddTorus (Fin 2), ℝ)`. -/
def toContinuousMapL {k : ℕ} : TorusCk k →L[ℝ] C(UnitAddTorus (Fin 2), ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨u, u.continuous⟩
      map_add' := fun u v ↦ ContinuousMap.ext fun z ↦ coe_add u v z
      map_smul' := fun c u ↦ ContinuousMap.ext fun z ↦ coe_smul c u z }
    1 fun u ↦ by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg u)]
      intro z
      exact u.norm_apply_le z

@[simp]
theorem toContinuousMapL_apply {k : ℕ} (u : TorusCk k) (z : UnitAddTorus (Fin 2)) :
    toContinuousMapL u z = u z := by
  unfold toContinuousMapL
  rfl

theorem norm_toContinuousMapL_le {k : ℕ} :
    ‖(toContinuousMapL (k := k))‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem toContinuousMapL_injective {k : ℕ} :
    Function.Injective (toContinuousMapL (k := k)) := fun _ _ h ↦
  ext fun z ↦ congrArg (fun f : C(UnitAddTorus (Fin 2), ℝ) ↦ f z) h

private def toLowerFun {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (u : TorusCk k₂) : TorusCk k₁ :=
  ofBounds u.toCkHolderSpace (u.toCkHolderSpace.contDiff.of_le (mod_cast h))
    (fun x m ↦ u.periodic x m)
    (fun i ↦ ‖u.toCkHolderSpace.iteratedFDeriv ⟨i.1, by omega⟩‖)
    (fun _ ↦ norm_nonneg _)
    (fun i x ↦ by
      rw [u.toCkHolderSpace.iteratedFDeriv_eq ⟨i.1, by omega⟩]
      exact (u.toCkHolderSpace.iteratedFDeriv _).norm_coe_le_norm x)

private lemma toLowerFun_toCkHolderSpace {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (u : TorusCk k₂) :
    ((toLowerFun h u).toCkHolderSpace : (Fin 2 → ℝ) → ℝ) = u.toCkHolderSpace :=
  ofBounds_toCkHolderSpace _ _ _ _ _ _

/-- Continuous inclusion `TorusCk k₂ →L[ℝ] TorusCk k₁` for `k₁ ≤ k₂`. -/
def toLowerL {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) : TorusCk k₂ →L[ℝ] TorusCk k₁ :=
  LinearMap.mkContinuous
    { toFun := toLowerFun h
      map_add' := fun u v ↦ by
        apply ext
        intro z
        obtain ⟨x, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
        rw [coe_add, coe_toTorus, coe_toTorus, coe_toTorus,
          congrFun (toLowerFun_toCkHolderSpace h (u + v)) x,
          congrFun (toLowerFun_toCkHolderSpace h u) x,
          congrFun (toLowerFun_toCkHolderSpace h v) x,
          toCkHolderSpace_add, TauCeti.CkHolderSpace.coe_add, Pi.add_apply]
      map_smul' := fun c u ↦ by
        apply ext
        intro z
        obtain ⟨x, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
        rw [RingHom.id_apply, coe_smul, coe_toTorus, coe_toTorus,
          congrFun (toLowerFun_toCkHolderSpace h (c • u)) x,
          congrFun (toLowerFun_toCkHolderSpace h u) x,
          toCkHolderSpace_smul, TauCeti.CkHolderSpace.coe_smul, Pi.smul_apply, smul_eq_mul] }
    3 fun u ↦ by
      change ‖toLowerFun h u‖ ≤ 3 * ‖u‖
      have h1 : ‖toLowerFun h u‖ ≤
          (∑ i : Fin (k₁ + 1), ‖u.toCkHolderSpace.iteratedFDeriv ⟨i.1, by omega⟩‖) +
            2 * ‖u.toCkHolderSpace.iteratedFDeriv ⟨k₁, by omega⟩‖ := by
        unfold toLowerFun
        exact norm_ofBounds_le _ _ _ _ _ _
      have hsum : ∑ i : Fin (k₁ + 1), ‖u.toCkHolderSpace.iteratedFDeriv ⟨i.1, by omega⟩‖ ≤
          ‖u‖ := by
        let f : Fin (k₁ + 1) → Fin (k₂ + 1) := fun i ↦ ⟨i.1, by omega⟩
        have hinj : Function.Injective f := fun a b hab ↦ by
          simpa [f, Fin.ext_iff] using hab
        have hle := Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun l : Fin (k₂ + 1) ↦ ‖u.toCkHolderSpace.iteratedFDeriv l‖)
          (Finset.subset_univ (Finset.image f Finset.univ)) (fun _ _ _ ↦ norm_nonneg _)
        rw [Finset.sum_image (fun a _ b _ hab ↦ hinj hab)] at hle
        exact hle.trans (by
          rw [norm_def, u.toCkHolderSpace.norm_eq]
          exact le_add_of_nonneg_right (NNReal.coe_nonneg _))
      have hlast : ‖u.toCkHolderSpace.iteratedFDeriv ⟨k₁, by omega⟩‖ ≤ ‖u‖ :=
        u.toCkHolderSpace.norm_iteratedFDeriv_le _
      linarith

@[simp]
theorem toLowerL_apply {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (u : TorusCk k₂) (z : UnitAddTorus (Fin 2)) :
    toLowerL h u z = u z := by
  unfold toLowerL
  rw [LinearMap.mkContinuous_apply]
  obtain ⟨x, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
  rw [coe_toTorus, coe_toTorus]
  exact congrFun (toLowerFun_toCkHolderSpace h u) x

theorem toLowerL_injective {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    Function.Injective (toLowerL h : TorusCk k₂ → TorusCk k₁) := fun _ _ heq ↦
  ext fun z ↦ by
    have := congrArg (fun f : TorusCk k₁ ↦ f z) heq
    simpa only [toLowerL_apply] using this

theorem norm_toLowerL_le {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (u : TorusCk k₂) :
    ‖toLowerL h u‖ ≤ 3 * ‖u‖ := by
  have hop : ‖(toLowerL h : TorusCk k₂ →L[ℝ] TorusCk k₁)‖ ≤ 3 := by
    unfold toLowerL
    exact LinearMap.mkContinuous_norm_le _ (by norm_num) _
  exact (toLowerL h).le_opNorm u |>.trans (mul_le_mul_of_nonneg_right hop (norm_nonneg u))

private def partialDerivFun (i : Fin 2) {k : ℕ} (u : TorusCk (k + 1)) : TorusCk k :=
  let e : Fin 2 → ℝ := Pi.single i 1
  let A : ((Fin 2 → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ e
  let dFun : (Fin 2 → ℝ) → ℝ := fun x ↦ fderiv ℝ u.toCkHolderSpace x e
  have hcd : ContDiff ℝ k dFun := A.contDiff.comp u.toCkHolderSpace.contDiff_fderiv
  have hper : ∀ (x : Fin 2 → ℝ) (m : Fin 2 → ℤ), dFun (x + fun j ↦ (m j : ℝ)) = dFun x := by
    intro x m
    dsimp only [dFun]
    rw [Function.Periodic.fderiv (fun y ↦ u.periodic y m) x]
  have hbdd : ∀ (j : Fin (k + 1)) (x : Fin 2 → ℝ),
      ‖iteratedFDeriv ℝ j dFun x‖ ≤ ‖u.toCkHolderSpace.iteratedFDeriv j.succ‖ := by
    intro j x
    have hcomp : dFun = A ∘ fderiv ℝ u.toCkHolderSpace := rfl
    rw [hcomp, A.iteratedFDeriv_comp_left u.toCkHolderSpace.contDiff_fderiv.contDiffAt
      (by exact_mod_cast j.is_le)]
    have hA : ‖A‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ ?_
      rw [one_mul]
      refine (L.le_opNorm e).trans ?_
      have he : ‖e‖ ≤ 1 := by simp [e, Pi.norm_single]
      exact (mul_le_mul_of_nonneg_left he (norm_nonneg L)).trans_eq (mul_one _)
    calc ‖A.compContinuousMultilinearMap (iteratedFDeriv ℝ j (fderiv ℝ u.toCkHolderSpace) x)‖
        ≤ ‖A‖ * ‖iteratedFDeriv ℝ j (fderiv ℝ u.toCkHolderSpace) x‖ :=
          A.norm_compContinuousMultilinearMap_le _
      _ ≤ 1 * ‖iteratedFDeriv ℝ (j + 1) u.toCkHolderSpace x‖ := by
          rw [norm_iteratedFDeriv_fderiv]
          exact mul_le_mul_of_nonneg_right hA (norm_nonneg _)
      _ = ‖u.toCkHolderSpace.iteratedFDeriv j.succ x‖ := by
          rw [one_mul, ← Fin.val_succ, u.toCkHolderSpace.iteratedFDeriv_eq j.succ x]
      _ ≤ ‖u.toCkHolderSpace.iteratedFDeriv j.succ‖ :=
          (u.toCkHolderSpace.iteratedFDeriv j.succ).norm_coe_le_norm x
  ofBounds dFun hcd hper
    (fun j ↦ ‖u.toCkHolderSpace.iteratedFDeriv j.succ‖) (fun _ ↦ norm_nonneg _) hbdd

private lemma partialDerivFun_toCkHolderSpace (i : Fin 2) {k : ℕ} (u : TorusCk (k + 1)) :
    ((partialDerivFun i u).toCkHolderSpace : (Fin 2 → ℝ) → ℝ) =
      fun x ↦ fderiv ℝ u.toCkHolderSpace x (Pi.single i 1) := by
  unfold partialDerivFun
  exact ofBounds_toCkHolderSpace _ _ _ _ _ _

/-- Coordinate partial derivative `∂_i : TorusCk (k + 1) →L[ℝ] TorusCk k`. -/
def partialDerivL (i : Fin 2) {k : ℕ} : TorusCk (k + 1) →L[ℝ] TorusCk k :=
  LinearMap.mkContinuous
    { toFun := partialDerivFun i
      map_add' := fun u v ↦ by
        apply ext
        intro z
        obtain ⟨x, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
        rw [coe_add, coe_toTorus, coe_toTorus, coe_toTorus,
          congrFun (partialDerivFun_toCkHolderSpace i (u + v)) x,
          congrFun (partialDerivFun_toCkHolderSpace i u) x,
          congrFun (partialDerivFun_toCkHolderSpace i v) x]
        have hu := (u.toCkHolderSpace.contDiff.differentiable (by simp)) x
        have hv := (v.toCkHolderSpace.contDiff.differentiable (by simp)) x
        have hcoe : (⇑(u.toCkHolderSpace + v.toCkHolderSpace) : (Fin 2 → ℝ) → ℝ) =
            ⇑u.toCkHolderSpace + ⇑v.toCkHolderSpace :=
          TauCeti.CkHolderSpace.coe_add _ _
        rw [toCkHolderSpace_add, hcoe, fderiv_add hu hv, add_apply]
      map_smul' := fun c u ↦ by
        apply ext
        intro z
        obtain ⟨x, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
        rw [RingHom.id_apply, coe_smul, coe_toTorus, coe_toTorus,
          congrFun (partialDerivFun_toCkHolderSpace i (c • u)) x,
          congrFun (partialDerivFun_toCkHolderSpace i u) x]
        have hu := (u.toCkHolderSpace.contDiff.differentiable (by simp)) x
        have hcoe : (⇑(c • u.toCkHolderSpace) : (Fin 2 → ℝ) → ℝ) =
            c • ⇑u.toCkHolderSpace :=
          TauCeti.CkHolderSpace.coe_smul _ _
        rw [toCkHolderSpace_smul, hcoe, fderiv_const_smul hu, smul_apply, smul_eq_mul] }
    3 fun u ↦ by
      change ‖partialDerivFun i u‖ ≤ 3 * ‖u‖
      have h1 : ‖partialDerivFun i u‖ ≤
          (∑ j : Fin (k + 1), ‖u.toCkHolderSpace.iteratedFDeriv j.succ‖) +
            2 * ‖u.toCkHolderSpace.iteratedFDeriv (Fin.last k).succ‖ := by
        unfold partialDerivFun
        exact norm_ofBounds_le _ _ _ _ _ _
      have hsum : ∑ j : Fin (k + 1), ‖u.toCkHolderSpace.iteratedFDeriv j.succ‖ ≤ ‖u‖ := by
        have htot : ∑ l : Fin (k + 2), ‖u.toCkHolderSpace.iteratedFDeriv l‖ ≤ ‖u‖ := by
          rw [norm_def, u.toCkHolderSpace.norm_eq]
          exact le_add_of_nonneg_right (NNReal.coe_nonneg _)
        rw [Fin.sum_univ_succ] at htot
        linarith [norm_nonneg (u.toCkHolderSpace.iteratedFDeriv 0)]
      have hlast : ‖u.toCkHolderSpace.iteratedFDeriv (Fin.last k).succ‖ ≤ ‖u‖ :=
        u.toCkHolderSpace.norm_iteratedFDeriv_le _
      linarith

theorem norm_partialDerivL_le (i : Fin 2) {k : ℕ} (u : TorusCk (k + 1)) :
    ‖partialDerivL i u‖ ≤ 3 * ‖u‖ := by
  have hop : ‖(partialDerivL (k := k) i)‖ ≤ 3 := by
    unfold partialDerivL
    exact LinearMap.mkContinuous_norm_le _ (by norm_num) _
  exact (partialDerivL i).le_opNorm u |>.trans (mul_le_mul_of_nonneg_right hop (norm_nonneg u))

theorem partialDerivL_toCkHolderSpace (i : Fin 2) {k : ℕ} (u : TorusCk (k + 1)) (x : Fin 2 → ℝ) :
    (partialDerivL i u).toCkHolderSpace x = fderiv ℝ u.toCkHolderSpace x (Pi.single i 1) := by
  unfold partialDerivL
  rw [LinearMap.mkContinuous_apply]
  exact congrFun (partialDerivFun_toCkHolderSpace i u) x

theorem hasDerivAt_partialDerivL (i : Fin 2) {k : ℕ} (u : TorusCk (k + 1))
    (z : UnitAddTorus (Fin 2)) :
    HasDerivAt
      (fun t : ℝ ↦ u (z + fun j ↦ ((t * (if j = i then (1 : ℝ) else 0) : ℝ) : UnitAddCircle)))
      (partialDerivL i u z) 0 := by
  obtain ⟨x, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
  have hfun : (fun t : ℝ ↦ u ((fun j ↦ (x j : UnitAddCircle)) +
      fun j ↦ ((t * (if j = i then (1 : ℝ) else 0) : ℝ) : UnitAddCircle))) =
      fun t : ℝ ↦ u.toCkHolderSpace (x + t • Pi.single i 1) := by
    funext t
    have harg_eq : (fun j : Fin 2 ↦ (x j : UnitAddCircle)) +
        (fun j : Fin 2 ↦ ((t * (if j = i then (1 : ℝ) else 0) : ℝ) : UnitAddCircle)) =
        fun j : Fin 2 ↦
          ((x j + t * (Pi.single (M := fun _ ↦ ℝ) i 1 j) : ℝ) : UnitAddCircle) := by
      ext j
      simp [Pi.single_apply]
    rw [harg_eq, coe_toTorus]
    rfl
  rw [hfun, coe_toTorus, partialDerivL_toCkHolderSpace]
  have hd : HasFDerivAt u.toCkHolderSpace (fderiv ℝ u.toCkHolderSpace x)
      (x + (0 : ℝ) • Pi.single i (1 : ℝ)) := by
    rw [zero_smul, add_zero]
    exact ((u.toCkHolderSpace.contDiff.differentiable (by simp)) x).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • Pi.single i (1 : ℝ)) (Pi.single i 1) 0 := by
    convert ((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add x using 1
    simp
  exact hd.comp_hasDerivAt 0 hline

/-- Periodic Laplacian `Δ = ∂₀² + ∂₁² : TorusCk (k + 2) →L[ℝ] TorusCk k`. -/
def laplacianL {k : ℕ} : TorusCk (k + 2) →L[ℝ] TorusCk k :=
  (partialDerivL 0).comp (partialDerivL 0) + (partialDerivL 1).comp (partialDerivL 1)

@[simp]
theorem laplacianL_apply {k : ℕ} (u : TorusCk (k + 2)) (z : UnitAddTorus (Fin 2)) :
    laplacianL u z =
      partialDerivL 0 (partialDerivL 0 u) z + partialDerivL 1 (partialDerivL 1 u) z := by
  simp [laplacianL]

/-- Euclidean gradient norm `|∇ u(z)| = √((∂₀ u(z))² + (∂₁ u(z))²)` at `z`. -/
def gradNormAt {k : ℕ} (u : TorusCk (k + 1)) (z : UnitAddTorus (Fin 2)) : ℝ :=
  Real.sqrt ((partialDerivL 0 u z) ^ 2 + (partialDerivL 1 u z) ^ 2)

theorem gradNormAt_sq {k : ℕ} (u : TorusCk (k + 1)) (z : UnitAddTorus (Fin 2)) :
    (gradNormAt u z) ^ 2 = (partialDerivL 0 u z) ^ 2 + (partialDerivL 1 u z) ^ 2 :=
  Real.sq_sqrt (by positivity)

/-! ### Torus Integration by Parts and Periodic `L²` Embedding -/

private theorem integral_eq_zero_of_hasDerivAt (i : Fin 2)
    {f g : UnitAddTorus (Fin 2) → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ z, HasDerivAt
      (fun t : ℝ ↦ f (z + fun j ↦ ((t * (if j = i then (1 : ℝ) else 0) : ℝ) : UnitAddCircle)))
      (g z) 0) :
    ∫ z : UnitAddTorus (Fin 2), g z = 0 := by
  let fC : UnitAddTorus (Fin 2) → ℂ := fun z ↦ (f z : ℂ)
  let gC : UnitAddTorus (Fin 2) → ℂ := fun z ↦ (g z : ℂ)
  have hfc : Continuous fC := Complex.continuous_ofReal.comp hf
  have hgc : Continuous gC := Complex.continuous_ofReal.comp hg
  have hfgC : ∀ z, HasDerivAt
      (fun t : ℝ ↦ fC (z + fun j ↦
        ((t * (Pi.single (M := fun _ ↦ ℝ) i 1 j) : ℝ) : UnitAddCircle)))
      (gC z) 0 := fun z ↦ by
    have hfg0 : HasDerivAt
        (fun t : ℝ ↦ f (z + fun j ↦
          ((t * (Pi.single (M := fun _ ↦ ℝ) i 1 j) : ℝ) : UnitAddCircle)))
        (g z) 0 := by
      convert hfg z using 2 with t
      simp [Pi.single_apply]
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hfg0
  have hm := TauCeti.UnitAddTorus.mFourierCoeff_eq_smul_of_hasDerivAt hfc hgc hfgC 0
  simp only [Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, mul_zero,
    zero_smul] at hm
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, neg_zero, UnitAddTorus.mFourier_zero]
    at hm
  have hint : Integrable g (volume : Measure (UnitAddTorus (Fin 2))) :=
    hg.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hcomm : ∫ z : UnitAddTorus (Fin 2), gC z = ((∫ z : UnitAddTorus (Fin 2), g z : ℝ) : ℂ) := by
    simpa [gC] using Complex.ofRealCLM.integral_comp_comm hint
  have hzero : ∫ z : UnitAddTorus (Fin 2), gC z = 0 := by
    simpa [gC, smul_eq_mul, one_mul] using hm
  exact Complex.ofReal_injective (hcomm.symm.trans hzero)

/-- The integral of any coordinate partial derivative on the 2D periodic torus vanishes. -/
theorem integral_partialDerivL_eq_zero (i : Fin 2) {k : ℕ} (u : TorusCk (k + 1)) :
    ∫ z : UnitAddTorus (Fin 2), partialDerivL i u z = 0 :=
  integral_eq_zero_of_hasDerivAt i u.continuous (partialDerivL i u).continuous
    (hasDerivAt_partialDerivL i u)

/-- Periodic integration by parts along coordinate `i` for `u, v ∈ TorusCk (k + 1)`. -/
theorem integral_mul_partialDerivL (i : Fin 2) {k₁ k₂ : ℕ}
    (u : TorusCk (k₁ + 1)) (v : TorusCk (k₂ + 1)) :
    ∫ z : UnitAddTorus (Fin 2), u z * partialDerivL i v z =
      -∫ z : UnitAddTorus (Fin 2), partialDerivL i u z * v z := by
  have hz : ∫ z : UnitAddTorus (Fin 2),
      (partialDerivL i u z * v z + u z * partialDerivL i v z) = 0 :=
    integral_eq_zero_of_hasDerivAt i (u.continuous.mul v.continuous)
      (((partialDerivL i u).continuous.mul v.continuous).add
        (u.continuous.mul (partialDerivL i v).continuous))
      fun z ↦ by
        have hz0 : (z + fun j : Fin 2 ↦
            ((0 * (if j = i then (1 : ℝ) else 0) : ℝ) : UnitAddCircle)) = z := by
          ext j
          simp
        convert (hasDerivAt_partialDerivL i u z).mul (hasDerivAt_partialDerivL i v z) using 1
        rw [hz0]
  have hi1 : Integrable (fun z ↦ partialDerivL i u z * v z)
      (volume : Measure (UnitAddTorus (Fin 2))) :=
    ((partialDerivL i u).continuous.mul v.continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hi2 : Integrable (fun z ↦ u z * partialDerivL i v z)
      (volume : Measure (UnitAddTorus (Fin 2))) :=
    (u.continuous.mul (partialDerivL i v).continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [integral_add hi1 hi2] at hz
  linarith

/-- Periodic Green/integration-by-parts identity for the Laplacian on `UnitAddTorus (Fin 2)`:
`∫ Δu · v = -∫ ∇u · ∇v`. -/
theorem integral_mul_laplacianL_eq_neg_grad {k₁ k₂ : ℕ}
    (u : TorusCk (k₁ + 2)) (v : TorusCk (k₂ + 1)) :
    ∫ z : UnitAddTorus (Fin 2), laplacianL u z * v z =
      -(∫ z : UnitAddTorus (Fin 2),
        partialDerivL 0 u z * partialDerivL 0 v z +
          partialDerivL 1 u z * partialDerivL 1 v z) := by
  have hi0 : Integrable (fun z ↦ partialDerivL 0 (partialDerivL 0 u) z * v z)
      (volume : Measure (UnitAddTorus (Fin 2))) :=
    ((partialDerivL 0 (partialDerivL 0 u)).continuous.mul
      v.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hi1 : Integrable (fun z ↦ partialDerivL 1 (partialDerivL 1 u) z * v z)
      (volume : Measure (UnitAddTorus (Fin 2))) :=
    ((partialDerivL 1 (partialDerivL 1 u)).continuous.mul
      v.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hg0 : Integrable (fun z ↦ partialDerivL 0 u z * partialDerivL 0 v z)
      (volume : Measure (UnitAddTorus (Fin 2))) :=
    ((partialDerivL 0 u).continuous.mul
      (partialDerivL 0 v).continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hg1 : Integrable (fun z ↦ partialDerivL 1 u z * partialDerivL 1 v z)
      (volume : Measure (UnitAddTorus (Fin 2))) :=
    ((partialDerivL 1 u).continuous.mul
      (partialDerivL 1 v).continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hsplit : (fun z ↦ laplacianL u z * v z) =
      fun z ↦ partialDerivL 0 (partialDerivL 0 u) z * v z +
        partialDerivL 1 (partialDerivL 1 u) z * v z := by
    ext z
    simp [laplacianL_apply, add_mul]
  rw [hsplit, integral_add hi0 hi1, integral_add hg0 hg1]
  have hp0 := integral_mul_partialDerivL 0 v (partialDerivL 0 u)
  have hp1 := integral_mul_partialDerivL 1 v (partialDerivL 1 u)
  have hc0a : ∫ z : UnitAddTorus (Fin 2), partialDerivL 0 (partialDerivL 0 u) z * v z =
      ∫ z : UnitAddTorus (Fin 2), v z * partialDerivL 0 (partialDerivL 0 u) z :=
    integral_congr_ae (Eventually.of_forall fun z ↦ mul_comm _ _)
  have hc0b : ∫ z : UnitAddTorus (Fin 2), partialDerivL 0 v z * partialDerivL 0 u z =
      ∫ z : UnitAddTorus (Fin 2), partialDerivL 0 u z * partialDerivL 0 v z :=
    integral_congr_ae (Eventually.of_forall fun z ↦ mul_comm _ _)
  have hc1a : ∫ z : UnitAddTorus (Fin 2), partialDerivL 1 (partialDerivL 1 u) z * v z =
      ∫ z : UnitAddTorus (Fin 2), v z * partialDerivL 1 (partialDerivL 1 u) z :=
    integral_congr_ae (Eventually.of_forall fun z ↦ mul_comm _ _)
  have hc1b : ∫ z : UnitAddTorus (Fin 2), partialDerivL 1 v z * partialDerivL 1 u z =
      ∫ z : UnitAddTorus (Fin 2), partialDerivL 1 u z * partialDerivL 1 v z :=
    integral_congr_ae (Eventually.of_forall fun z ↦ mul_comm _ _)
  linarith

/-- On `UnitAddTorus (Fin 2)`, `periodicBoxMeasure 2 1` coincides with Haar `volume`. -/
@[simp]
theorem periodicBoxMeasure_two_one :
    UnitAddTorus.periodicBoxMeasure 2 1 = (volume : Measure (UnitAddTorus (Fin 2))) := by
  rw [UnitAddTorus.periodicBoxMeasure_def, one_pow, ENNReal.ofReal_one, one_smul]

/-- Continuous linear embedding `TorusCk k →L[ℝ] Lp ℝ 2 (periodicBoxMeasure 2 1)`. -/
def toPeriodicL2 {k : ℕ} :
    TorusCk k →L[ℝ] Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 2 1) :=
  (ContinuousMap.toLp (E := ℝ) 2 (UnitAddTorus.periodicBoxMeasure 2 1) ℝ).comp toContinuousMapL

theorem toPeriodicL2_ae {k : ℕ} (u : TorusCk k) :
    (toPeriodicL2 u : UnitAddTorus (Fin 2) → ℝ) =ᵐ[volume] u := by
  have hae := ContinuousMap.coeFn_toLp (p := (2 : ENNReal)) (𝕜 := ℝ)
    (UnitAddTorus.periodicBoxMeasure 2 1) (toContinuousMapL u)
  exact (UnitAddTorus.ae_periodicBoxMeasure_iff (d := 2) zero_lt_one).mp
    (hae.mono fun z hz ↦ by simpa [toPeriodicL2, toContinuousMapL_apply] using hz)

theorem inner_toPeriodicL2 {k₁ k₂ : ℕ} (u : TorusCk k₁) (v : TorusCk k₂) :
    ⟪toPeriodicL2 u, toPeriodicL2 v⟫_ℝ = ∫ z : UnitAddTorus (Fin 2), u z * v z := by
  rw [L2.inner_def, UnitAddTorus.integral_periodicBoxMeasure_real zero_le_one, one_pow, one_mul]
  refine integral_congr_ae ?_
  filter_upwards [toPeriodicL2_ae u, toPeriodicL2_ae v] with z hu hv
  rw [hu, hv, real_inner_eq_re_inner, RCLike.re_to_real]
  exact mul_comm (v z) (u z)

theorem norm_toPeriodicL2_le {k : ℕ} (u : TorusCk k) :
    ‖toPeriodicL2 u‖ ≤ ‖u‖ := by
  have hvol : (volume : Measure (UnitAddTorus (Fin 2))).real Set.univ = 1 := by
    rw [← periodicBoxMeasure_two_one, UnitAddTorus.periodicBoxMeasure_real_univ 2 zero_le_one,
      one_pow]
  have hsq : ‖toPeriodicL2 u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_toPeriodicL2]
    have hi : Integrable (fun z : UnitAddTorus (Fin 2) ↦ u z * u z) volume :=
      (u.continuous.mul u.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hconst : ∫ _z : UnitAddTorus (Fin 2), ‖u‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [integral_const, hvol, one_smul]
    calc ∫ z : UnitAddTorus (Fin 2), u z * u z
        ≤ ∫ _z : UnitAddTorus (Fin 2), ‖u‖ ^ 2 := by
          refine integral_mono hi (integrable_const _) fun z ↦ ?_
          rw [← sq]
          have h1 : |u z| ≤ ‖u‖ := u.norm_apply_le z
          exact sq_le_sq.mpr (by simpa [abs_of_nonneg (norm_nonneg u)] using h1)
      _ = ‖u‖ ^ 2 := hconst
  nlinarith [norm_nonneg (toPeriodicL2 u), norm_nonneg u]

end TorusCk

end Papers.arxiv_2401_16316
