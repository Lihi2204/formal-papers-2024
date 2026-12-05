module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nenad Teofanov, Filip Tomić, Stefan Tutić,
   "Band-limited wavelets beyond Gevrey regularity", arXiv:2402.16426,
   https://arxiv.org/abs/2402.16426. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Analytic.PartialDeriv
public import PaperLib.Analysis.Ultradifferentiable.Class
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.Separation.Basic
public import Papers.arxiv_2402_16426.LambertAndSequences

import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.Algebra.ConstMulAction
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv

/-!
# Extended Gevrey Classes $\mathcal{E}_{\{\tau,\sigma\}}$ and $\mathcal{E}_{(\tau,\sigma)}$

This module formalizes Subsection 2.5 of Teofanov, Tomić, and Tutić,
*Band-limited wavelets beyond Gevrey regularity* (`arXiv:2402.16426`):

1. **Function classes (Definition 2.2)**: Gevrey classes $\mathcal{G}_t(\mathbb{R}^d)$
   (`GevreyClass`), Roumieu and Beurling extended Gevrey classes (`ExtendedGevreyRoumieu`,
   `ExtendedGevreyBeurling`), compactly supported subspaces (`CompactExtendedGevreyRoumieu`,
   `CompactExtendedGevreyBeurling`), and projective intersections (`ExtendedGevreyRoumieuInter`,
   `ExtendedGevreyBeurlingInter`, `CompactExtendedGevreyRoumieuInter`,
   `CompactExtendedGevreyBeurlingInter`), plus 1D bridges (`fun1D`, `norm_partialDerivVec_finOne`)
   and Fréchet–coordinate bounds (`norm_partialDerivVec_le_norm_iteratedFDeriv`,
   `norm_iteratedFDeriv_le_of_partialDerivVec`).
2. **Embeddings and coincidences**: $\mathcal{E}_{(\tau,\sigma)} \subseteq
   \mathcal{E}_{\{\tau,\sigma\}}$, monotonicity in $\tau$ and $\sigma$,
   $\mathcal{E}_{\{\tau,1\}} = \mathcal{G}_\tau$ ($\tau \ge 0$),
   $\mathcal{G}_t \subseteq \mathcal{E}_{(\tau,\sigma)} \subseteq \mathcal{E}_{\{\tau,\sigma\}}
   \subseteq C^\infty$, and equality $\bigcap_{\tau > 0} \mathcal{E}_{(\tau,\sigma)} =
   \bigcap_{\tau > 0} \mathcal{E}_{\{\tau,\sigma\}}$.
3. **Stability properties (Proposition 2.4 `i)`, `ii)`, `iv)`)**: closure under linear operations,
   pointwise multiplication (via vector-valued multi-index Leibniz rule and `(M.1)`), finite-order
   differentiation (via `\widetilde{(M.2)'}`), and translations and dilations.
-/

public section

noncomputable section

open Real Filter Set Finset
open scoped Topology ContDiff

namespace Papers.arxiv_2402_16426

/-! ### 1. Function Class Definitions (Definition 2.2) -/

section Definitions

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private abbrev IsEGBound (τ σ C h : ℝ) (K : Set (Fin d → ℝ)) (f : (Fin d → ℝ) → F) : Prop :=
  ∀ (α : MultiIndex d), ∀ x ∈ K,
    ‖partialDerivVec ℝ α f x‖ ≤ C * h ^ ((α.degree : ℝ) ^ σ) * extendedGevreyM τ σ α.degree

/-- Classical Gevrey class $\mathcal{G}_t(\mathbb{R}^d)$ (eq. (9), Subsection 2.5). -/
@[expose] def GevreyClass (t : ℝ) (f : (Fin d → ℝ) → F) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ K : Set (Fin d → ℝ), IsCompact K → ∃ C > (0 : ℝ), ∃ h > (0 : ℝ),
    ∀ (α : MultiIndex d), ∀ x ∈ K,
      ‖partialDerivVec ℝ α f x‖ ≤ C * h ^ α.degree * ((α.degree.factorial : ℝ) ^ t)
@[simp] theorem gevreyClass_iff (t : ℝ) (f : (Fin d → ℝ) → F) :
    GevreyClass t f ↔ ContDiff ℝ ∞ f ∧ ∀ K : Set (Fin d → ℝ), IsCompact K →
      ∃ C > (0 : ℝ), ∃ h > (0 : ℝ), ∀ (α : MultiIndex d), ∀ x ∈ K,
        ‖partialDerivVec ℝ α f x‖ ≤ C * h ^ α.degree * ((α.degree.factorial : ℝ) ^ t) := Iff.rfl
theorem GevreyClass.contDiff {t : ℝ} {f : (Fin d → ℝ) → F} (hf : GevreyClass t f) :
    ContDiff ℝ ∞ f := hf.1

/-- Extended Gevrey class of Roumieu type $\mathcal{E}_{\{\tau,\sigma\}}(\mathbb{R}^d)$
(Definition 2.2, eq. (10)). -/
@[expose] def ExtendedGevreyRoumieu (τ σ : ℝ) (f : (Fin d → ℝ) → F) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ K : Set (Fin d → ℝ), IsCompact K → ∃ C > (0 : ℝ), ∃ h > (0 : ℝ),
    ∀ (α : MultiIndex d), ∀ x ∈ K,
      ‖partialDerivVec ℝ α f x‖ ≤ C * h ^ ((α.degree : ℝ) ^ σ) * extendedGevreyM τ σ α.degree
@[simp] theorem extendedGevreyRoumieu_iff (τ σ : ℝ) (f : (Fin d → ℝ) → F) :
    ExtendedGevreyRoumieu τ σ f ↔ ContDiff ℝ ∞ f ∧ ∀ K : Set (Fin d → ℝ), IsCompact K →
      ∃ C > (0 : ℝ), ∃ h > (0 : ℝ), ∀ (α : MultiIndex d), ∀ x ∈ K, ‖partialDerivVec ℝ α f x‖ ≤
        C * h ^ ((α.degree : ℝ) ^ σ) * extendedGevreyM τ σ α.degree := Iff.rfl
theorem ExtendedGevreyRoumieu.contDiff {τ σ : ℝ} {f : (Fin d → ℝ) → F}
    (hf : ExtendedGevreyRoumieu τ σ f) : ContDiff ℝ ∞ f := hf.1

/-- Extended Gevrey class of Beurling type $\mathcal{E}_{(\tau,\sigma)}(\mathbb{R}^d)$
(Definition 2.2, eq. (11)). -/
@[expose] def ExtendedGevreyBeurling (τ σ : ℝ) (f : (Fin d → ℝ) → F) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ K : Set (Fin d → ℝ), IsCompact K → ∀ h > (0 : ℝ), ∃ C > (0 : ℝ),
    ∀ (α : MultiIndex d), ∀ x ∈ K,
      ‖partialDerivVec ℝ α f x‖ ≤ C * h ^ ((α.degree : ℝ) ^ σ) * extendedGevreyM τ σ α.degree
@[simp] theorem extendedGevreyBeurling_iff (τ σ : ℝ) (f : (Fin d → ℝ) → F) :
    ExtendedGevreyBeurling τ σ f ↔ ContDiff ℝ ∞ f ∧ ∀ K : Set (Fin d → ℝ), IsCompact K →
      ∀ h > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (α : MultiIndex d), ∀ x ∈ K, ‖partialDerivVec ℝ α f x‖ ≤
        C * h ^ ((α.degree : ℝ) ^ σ) * extendedGevreyM τ σ α.degree := Iff.rfl
theorem ExtendedGevreyBeurling.contDiff {τ σ : ℝ} {f : (Fin d → ℝ) → F}
    (hf : ExtendedGevreyBeurling τ σ f) : ContDiff ℝ ∞ f := hf.1

/-- Compactly supported Roumieu class $\mathcal{D}_{\{\tau,\sigma\}}(\mathbb{R}^d)$. -/
@[expose] def CompactExtendedGevreyRoumieu (τ σ : ℝ) (f : (Fin d → ℝ) → F) : Prop :=
  HasCompactSupport f ∧ ExtendedGevreyRoumieu τ σ f
@[simp] theorem compactExtendedGevreyRoumieu_iff (τ σ : ℝ) (f : (Fin d → ℝ) → F) :
    CompactExtendedGevreyRoumieu τ σ f ↔
      HasCompactSupport f ∧ ExtendedGevreyRoumieu τ σ f := Iff.rfl
theorem CompactExtendedGevreyRoumieu.hasCompactSupport {τ σ : ℝ} {f : (Fin d → ℝ) → F}
    (hf : CompactExtendedGevreyRoumieu τ σ f) : HasCompactSupport f := hf.1
theorem CompactExtendedGevreyRoumieu.contDiff {τ σ : ℝ} {f : (Fin d → ℝ) → F}
    (hf : CompactExtendedGevreyRoumieu τ σ f) : ContDiff ℝ ∞ f := hf.2.contDiff

/-- Compactly supported Beurling class $\mathcal{D}_{(\tau,\sigma)}(\mathbb{R}^d)$. -/
@[expose] def CompactExtendedGevreyBeurling (τ σ : ℝ) (f : (Fin d → ℝ) → F) : Prop :=
  HasCompactSupport f ∧ ExtendedGevreyBeurling τ σ f
@[simp] theorem compactExtendedGevreyBeurling_iff (τ σ : ℝ) (f : (Fin d → ℝ) → F) :
    CompactExtendedGevreyBeurling τ σ f ↔
      HasCompactSupport f ∧ ExtendedGevreyBeurling τ σ f := Iff.rfl
theorem CompactExtendedGevreyBeurling.hasCompactSupport {τ σ : ℝ} {f : (Fin d → ℝ) → F}
    (hf : CompactExtendedGevreyBeurling τ σ f) : HasCompactSupport f := hf.1
theorem CompactExtendedGevreyBeurling.contDiff {τ σ : ℝ} {f : (Fin d → ℝ) → F}
    (hf : CompactExtendedGevreyBeurling τ σ f) : ContDiff ℝ ∞ f := hf.2.contDiff

/-- Projective Roumieu intersection class $\mathcal{E}_{\{\sigma\}}(\mathbb{R}^d) =
\bigcap_{\tau > 0} \mathcal{E}_{\{\tau,\sigma\}}(\mathbb{R}^d)$ (eq. (12)). -/
@[expose] def ExtendedGevreyRoumieuInter (σ : ℝ) (f : (Fin d → ℝ) → F) : Prop :=
  ∀ τ > (0 : ℝ), ExtendedGevreyRoumieu τ σ f
@[simp] theorem extendedGevreyRoumieuInter_iff (σ : ℝ) (f : (Fin d → ℝ) → F) :
    ExtendedGevreyRoumieuInter σ f ↔ ∀ τ > (0 : ℝ), ExtendedGevreyRoumieu τ σ f := Iff.rfl
theorem ExtendedGevreyRoumieuInter.contDiff {σ : ℝ} {f : (Fin d → ℝ) → F}
    (hf : ExtendedGevreyRoumieuInter σ f) : ContDiff ℝ ∞ f := (hf 1 zero_lt_one).contDiff

/-- Projective Beurling intersection class $\mathcal{E}_{(\sigma)}(\mathbb{R}^d) =
\bigcap_{\tau > 0} \mathcal{E}_{(\tau,\sigma)}(\mathbb{R}^d)$ (eq. (12)). -/
@[expose] def ExtendedGevreyBeurlingInter (σ : ℝ) (f : (Fin d → ℝ) → F) : Prop :=
  ∀ τ > (0 : ℝ), ExtendedGevreyBeurling τ σ f
@[simp] theorem extendedGevreyBeurlingInter_iff (σ : ℝ) (f : (Fin d → ℝ) → F) :
    ExtendedGevreyBeurlingInter σ f ↔ ∀ τ > (0 : ℝ), ExtendedGevreyBeurling τ σ f := Iff.rfl
theorem ExtendedGevreyBeurlingInter.contDiff {σ : ℝ} {f : (Fin d → ℝ) → F}
    (hf : ExtendedGevreyBeurlingInter σ f) : ContDiff ℝ ∞ f := (hf 1 zero_lt_one).contDiff

/-- Compactly supported Roumieu intersection class $\mathcal{D}_{\{\sigma\}}(\mathbb{R}^d)$
(eq. (12)). -/
@[expose] def CompactExtendedGevreyRoumieuInter (σ : ℝ) (f : (Fin d → ℝ) → F) : Prop :=
  HasCompactSupport f ∧ ExtendedGevreyRoumieuInter σ f
@[simp] theorem compactExtendedGevreyRoumieuInter_iff (σ : ℝ) (f : (Fin d → ℝ) → F) :
    CompactExtendedGevreyRoumieuInter σ f ↔
      HasCompactSupport f ∧ ExtendedGevreyRoumieuInter σ f := Iff.rfl
theorem compactExtendedGevreyRoumieuInter_iff_forall (σ : ℝ) (f : (Fin d → ℝ) → F) :
    CompactExtendedGevreyRoumieuInter σ f ↔
      ∀ τ > (0 : ℝ), CompactExtendedGevreyRoumieu τ σ f :=
  ⟨fun h τ hτ ↦ ⟨h.1, h.2 τ hτ⟩, fun h ↦ ⟨(h 1 zero_lt_one).1, fun τ hτ ↦ (h τ hτ).2⟩⟩
theorem CompactExtendedGevreyRoumieuInter.hasCompactSupport {σ : ℝ} {f : (Fin d → ℝ) → F}
    (hf : CompactExtendedGevreyRoumieuInter σ f) : HasCompactSupport f := hf.1
theorem CompactExtendedGevreyRoumieuInter.contDiff {σ : ℝ} {f : (Fin d → ℝ) → F}
    (hf : CompactExtendedGevreyRoumieuInter σ f) : ContDiff ℝ ∞ f := hf.2.contDiff

/-- Compactly supported Beurling intersection class $\mathcal{D}_{(\sigma)}(\mathbb{R}^d)$
(eq. (12)). -/
@[expose] def CompactExtendedGevreyBeurlingInter (σ : ℝ) (f : (Fin d → ℝ) → F) : Prop :=
  HasCompactSupport f ∧ ExtendedGevreyBeurlingInter σ f
@[simp] theorem compactExtendedGevreyBeurlingInter_iff (σ : ℝ) (f : (Fin d → ℝ) → F) :
    CompactExtendedGevreyBeurlingInter σ f ↔
      HasCompactSupport f ∧ ExtendedGevreyBeurlingInter σ f := Iff.rfl
theorem compactExtendedGevreyBeurlingInter_iff_forall (σ : ℝ) (f : (Fin d → ℝ) → F) :
    CompactExtendedGevreyBeurlingInter σ f ↔
      ∀ τ > (0 : ℝ), CompactExtendedGevreyBeurling τ σ f :=
  ⟨fun h τ hτ ↦ ⟨h.1, h.2 τ hτ⟩, fun h ↦ ⟨(h 1 zero_lt_one).1, fun τ hτ ↦ (h τ hτ).2⟩⟩
theorem CompactExtendedGevreyBeurlingInter.hasCompactSupport {σ : ℝ} {f : (Fin d → ℝ) → F}
    (hf : CompactExtendedGevreyBeurlingInter σ f) : HasCompactSupport f := hf.1
theorem CompactExtendedGevreyBeurlingInter.contDiff {σ : ℝ} {f : (Fin d → ℝ) → F}
    (hf : CompactExtendedGevreyBeurlingInter σ f) : ContDiff ℝ ∞ f := hf.2.contDiff

end Definitions

/-! ### 2. One-Dimensional Embedding and Derivative Norm Bridges -/

section OneDimAndNormBridges

/-- Canonical lift of a univariate function `f : ℝ → F` to `(Fin 1 → ℝ) → F`. -/
@[expose] def fun1D {F : Type*} (f : ℝ → F) : (Fin 1 → ℝ) → F := fun x ↦ f (x 0)
theorem fun1D_def {F : Type*} (f : ℝ → F) : fun1D f = fun x ↦ f (x 0) := rfl
@[simp] theorem fun1D_apply {F : Type*} (f : ℝ → F) (x : Fin 1 → ℝ) : fun1D f x = f (x 0) := rfl
@[simp] theorem fun1D_zero {F : Type*} [Zero F] : fun1D (0 : ℝ → F) = 0 := rfl
@[simp] theorem fun1D_add {F : Type*} [Add F] (f g : ℝ → F) :
    fun1D (f + g) = fun1D f + fun1D g := rfl
@[simp] theorem fun1D_neg {F : Type*} [Neg F] (f : ℝ → F) : fun1D (-f) = -fun1D f := rfl
@[simp] theorem fun1D_sub {F : Type*} [Sub F] (f g : ℝ → F) :
    fun1D (f - g) = fun1D f - fun1D g := rfl
@[simp] theorem fun1D_smul {R F : Type*} [SMul R F] (c : R) (f : ℝ → F) :
    fun1D (c • f) = c • fun1D f := rfl
@[simp] theorem fun1D_mul {A : Type*} [Mul A] (f g : ℝ → A) :
    fun1D (f * g) = fun1D f * fun1D g := rfl

private def cleFun1D : (Fin 1 → ℝ) ≃L[ℝ] ℝ := ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ
private lemma cleFun1D_apply (x : Fin 1 → ℝ) : cleFun1D x = x 0 := rfl
private lemma cleFun1D_symm_apply (t : ℝ) (i : Fin 1) : cleFun1D.symm t i = t := rfl

theorem hasCompactSupport_fun1D_iff {F : Type*} [Zero F] (f : ℝ → F) :
    HasCompactSupport (fun1D f) ↔ HasCompactSupport f :=
  ⟨fun hf ↦ (by ext t; rfl : f = fun1D f ∘ cleFun1D.symm.toHomeomorph) ▸
    hf.comp_homeomorph cleFun1D.symm.toHomeomorph,
   fun hf ↦ (by ext x; rfl : fun1D f = f ∘ cleFun1D.toHomeomorph) ▸
    hf.comp_homeomorph cleFun1D.toHomeomorph⟩

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem contDiff_fun1D_iff {m : WithTop ℕ∞} (f : ℝ → F) :
    ContDiff ℝ m (fun1D f) ↔ ContDiff ℝ m f :=
  ⟨fun hf ↦ (by ext t; rfl : f = fun1D f ∘ cleFun1D.symm) ▸ hf.comp cleFun1D.symm.contDiff,
   fun hf ↦ (by ext x; rfl : fun1D f = f ∘ cleFun1D) ▸ hf.comp cleFun1D.contDiff⟩

/-- On `Fin 1 → ℝ`, `partialDerivVec` coincides with 1D `iteratedDeriv`. -/
theorem partialDerivVec_finOne (α : MultiIndex 1) (f : ℝ → F) (x : Fin 1 → ℝ) :
    partialDerivVec ℝ α (fun1D f) x = iteratedDeriv (α 0) f (x 0) := by
  have hdeg : α.degree = α 0 := by simp [MultiIndex.degree_def]
  rw [partialDerivVec_def, show fun1D f = f ∘ cleFun1D from rfl,
    cleFun1D.iteratedFDeriv_comp_right f x α.degree]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hunit : (fun k : Fin α.degree ↦
      (cleFun1D : (Fin 1 → ℝ) →L[ℝ] ℝ) (Pi.single (α.coordFun k) 1)) = fun _ ↦ 1 := by
    ext k; simp [ContinuousLinearEquiv.coe_coe, cleFun1D_apply, Subsingleton.elim _ (0 : Fin 1)]
  rw [hunit]
  exact (fun (n : ℕ) (hn : n = α 0) ↦ match n, hn with
    | _, rfl => (iteratedDeriv_eq_iteratedFDeriv (n := α 0) (f := f) (x := x 0)).symm)
    α.degree hdeg

/-- Norm identification between `partialDerivVec` on `Fin 1 → ℝ` and 1D `iteratedDeriv`. -/
theorem norm_partialDerivVec_finOne (α : MultiIndex 1) (f : ℝ → F) (x : Fin 1 → ℝ) :
    ‖partialDerivVec ℝ α (fun x : Fin 1 → ℝ ↦ f (x 0)) x‖ = ‖iteratedDeriv (α 0) f (x 0)‖ :=
  congrArg norm (partialDerivVec_finOne α f x)

private lemma fun1D_bound_iff (f : ℝ → F) (B : ℕ → ℝ) (K : Set (Fin 1 → ℝ)) :
    (∀ (α : MultiIndex 1), ∀ x ∈ K, ‖partialDerivVec ℝ α (fun1D f) x‖ ≤ B α.degree) ↔
    (∀ (p : ℕ), ∀ t ∈ cleFun1D '' K, ‖iteratedDeriv p f t‖ ≤ B p) :=
  ⟨fun h p _ ⟨x, hx, hxt⟩ ↦ by
    subst hxt
    simpa [partialDerivVec_finOne, MultiIndex.degree_def, cleFun1D_apply] using
      h (fun _ ↦ p) x hx,
   fun h α x hx ↦ by
    simpa [partialDerivVec_finOne, MultiIndex.degree_def] using
      h (α 0) (x 0) ⟨x, hx, rfl⟩⟩

private lemma roumieu_fun1D_bounds_iff (f : ℝ → F) (W : ℕ → ℝ → ℝ) :
    (∀ K : Set (Fin 1 → ℝ), IsCompact K → ∃ C > (0 : ℝ), ∃ h > (0 : ℝ),
      ∀ (α : MultiIndex 1), ∀ x ∈ K, ‖partialDerivVec ℝ α (fun1D f) x‖ ≤ C * W α.degree h) ↔
    (∀ K : Set ℝ, IsCompact K → ∃ C > (0 : ℝ), ∃ h > (0 : ℝ),
      ∀ (p : ℕ), ∀ x ∈ K, ‖iteratedDeriv p f x‖ ≤ C * W p h) :=
  ⟨fun hf K hK ↦
    let ⟨C, hC, h, hh, hbd⟩ := hf (cleFun1D.symm '' K) (hK.image cleFun1D.symm.continuous)
    ⟨C, hC, h, hh, fun p t ht ↦
      (fun1D_bound_iff f (fun q ↦ C * W q h) _).mp hbd p t ⟨_, ⟨t, ht, rfl⟩, rfl⟩⟩,
   fun hf K hK ↦
    let ⟨C, hC, h, hh, hbd⟩ := hf (cleFun1D '' K) (hK.image cleFun1D.continuous)
    ⟨C, hC, h, hh, (fun1D_bound_iff f (fun q ↦ C * W q h) _).mpr hbd⟩⟩

private lemma beurling_fun1D_bounds_iff (f : ℝ → F) (W : ℕ → ℝ → ℝ) :
    (∀ K : Set (Fin 1 → ℝ), IsCompact K → ∀ h > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ (α : MultiIndex 1), ∀ x ∈ K, ‖partialDerivVec ℝ α (fun1D f) x‖ ≤ C * W α.degree h) ↔
    (∀ K : Set ℝ, IsCompact K → ∀ h > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ (p : ℕ), ∀ x ∈ K, ‖iteratedDeriv p f x‖ ≤ C * W p h) :=
  ⟨fun hf K hK h hh ↦
    let ⟨C, hC, hbd⟩ := hf (cleFun1D.symm '' K) (hK.image cleFun1D.symm.continuous) h hh
    ⟨C, hC, fun p t ht ↦
      (fun1D_bound_iff f (fun q ↦ C * W q h) _).mp hbd p t ⟨_, ⟨t, ht, rfl⟩, rfl⟩⟩,
   fun hf K hK h hh ↦
    let ⟨C, hC, hbd⟩ := hf (cleFun1D '' K) (hK.image cleFun1D.continuous) h hh
    ⟨C, hC, (fun1D_bound_iff f (fun q ↦ C * W q h) _).mpr hbd⟩⟩

theorem gevreyClass_fun1D_iff {t : ℝ} {f : ℝ → F} :
    GevreyClass t (fun1D f) ↔ ContDiff ℝ ∞ f ∧ ∀ K : Set ℝ, IsCompact K →
      ∃ C > (0 : ℝ), ∃ h > (0 : ℝ), ∀ (p : ℕ), ∀ x ∈ K,
        ‖iteratedDeriv p f x‖ ≤ C * h ^ p * ((p.factorial : ℝ) ^ t) := by
  simpa only [gevreyClass_iff, contDiff_fun1D_iff, mul_assoc] using
    and_congr Iff.rfl (roumieu_fun1D_bounds_iff f fun p h ↦ h ^ p * ((p.factorial : ℝ) ^ t))
theorem extendedGevreyRoumieu_fun1D_iff {τ σ : ℝ} {f : ℝ → F} :
    ExtendedGevreyRoumieu τ σ (fun1D f) ↔ ContDiff ℝ ∞ f ∧ ∀ K : Set ℝ, IsCompact K →
      ∃ C > (0 : ℝ), ∃ h > (0 : ℝ), ∀ (p : ℕ), ∀ x ∈ K,
        ‖iteratedDeriv p f x‖ ≤ C * h ^ ((p : ℝ) ^ σ) * extendedGevreyM τ σ p := by
  simpa only [extendedGevreyRoumieu_iff, contDiff_fun1D_iff, mul_assoc] using
    and_congr Iff.rfl
      (roumieu_fun1D_bounds_iff f fun p h ↦ h ^ ((p : ℝ) ^ σ) * extendedGevreyM τ σ p)
theorem extendedGevreyBeurling_fun1D_iff {τ σ : ℝ} {f : ℝ → F} :
    ExtendedGevreyBeurling τ σ (fun1D f) ↔ ContDiff ℝ ∞ f ∧ ∀ K : Set ℝ, IsCompact K →
      ∀ h > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (p : ℕ), ∀ x ∈ K,
        ‖iteratedDeriv p f x‖ ≤ C * h ^ ((p : ℝ) ^ σ) * extendedGevreyM τ σ p := by
  simpa only [extendedGevreyBeurling_iff, contDiff_fun1D_iff, mul_assoc] using
    and_congr Iff.rfl
      (beurling_fun1D_bounds_iff f fun p h ↦ h ^ ((p : ℝ) ^ σ) * extendedGevreyM τ σ p)
theorem compactExtendedGevreyRoumieu_fun1D_iff {τ σ : ℝ} {f : ℝ → F} :
    CompactExtendedGevreyRoumieu τ σ (fun1D f) ↔
      HasCompactSupport f ∧ ContDiff ℝ ∞ f ∧ ∀ K : Set ℝ, IsCompact K →
        ∃ C > (0 : ℝ), ∃ h > (0 : ℝ), ∀ (p : ℕ), ∀ x ∈ K,
          ‖iteratedDeriv p f x‖ ≤ C * h ^ ((p : ℝ) ^ σ) * extendedGevreyM τ σ p := by
  rw [compactExtendedGevreyRoumieu_iff, hasCompactSupport_fun1D_iff,
    extendedGevreyRoumieu_fun1D_iff]
theorem compactExtendedGevreyBeurling_fun1D_iff {τ σ : ℝ} {f : ℝ → F} :
    CompactExtendedGevreyBeurling τ σ (fun1D f) ↔
      HasCompactSupport f ∧ ContDiff ℝ ∞ f ∧ ∀ K : Set ℝ, IsCompact K →
        ∀ h > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (p : ℕ), ∀ x ∈ K,
          ‖iteratedDeriv p f x‖ ≤ C * h ^ ((p : ℝ) ^ σ) * extendedGevreyM τ σ p := by
  rw [compactExtendedGevreyBeurling_iff, hasCompactSupport_fun1D_iff,
    extendedGevreyBeurling_fun1D_iff]
theorem extendedGevreyRoumieuInter_fun1D_iff {σ : ℝ} {f : ℝ → F} :
    ExtendedGevreyRoumieuInter σ (fun1D f) ↔ ContDiff ℝ ∞ f ∧ ∀ τ > (0 : ℝ),
      ∀ K : Set ℝ, IsCompact K → ∃ C > (0 : ℝ), ∃ h > (0 : ℝ), ∀ (p : ℕ), ∀ x ∈ K,
        ‖iteratedDeriv p f x‖ ≤ C * h ^ ((p : ℝ) ^ σ) * extendedGevreyM τ σ p :=
  ⟨fun h ↦ ⟨(contDiff_fun1D_iff f).mp (h 1 zero_lt_one).contDiff,
      fun τ hτ ↦ (extendedGevreyRoumieu_fun1D_iff.mp (h τ hτ)).2⟩,
   fun ⟨hcd, hbd⟩ τ hτ ↦ extendedGevreyRoumieu_fun1D_iff.mpr ⟨hcd, hbd τ hτ⟩⟩
theorem extendedGevreyBeurlingInter_fun1D_iff {σ : ℝ} {f : ℝ → F} :
    ExtendedGevreyBeurlingInter σ (fun1D f) ↔ ContDiff ℝ ∞ f ∧ ∀ τ > (0 : ℝ),
      ∀ K : Set ℝ, IsCompact K → ∀ h > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (p : ℕ), ∀ x ∈ K,
        ‖iteratedDeriv p f x‖ ≤ C * h ^ ((p : ℝ) ^ σ) * extendedGevreyM τ σ p :=
  ⟨fun h ↦ ⟨(contDiff_fun1D_iff f).mp (h 1 zero_lt_one).contDiff,
      fun τ hτ ↦ (extendedGevreyBeurling_fun1D_iff.mp (h τ hτ)).2⟩,
   fun ⟨hcd, hbd⟩ τ hτ ↦ extendedGevreyBeurling_fun1D_iff.mpr ⟨hcd, hbd τ hτ⟩⟩
theorem compactExtendedGevreyRoumieuInter_fun1D_iff {σ : ℝ} {f : ℝ → F} :
    CompactExtendedGevreyRoumieuInter σ (fun1D f) ↔ HasCompactSupport f ∧ ContDiff ℝ ∞ f ∧
      ∀ τ > (0 : ℝ), ∀ K : Set ℝ, IsCompact K → ∃ C > (0 : ℝ), ∃ h > (0 : ℝ),
        ∀ (p : ℕ), ∀ x ∈ K,
          ‖iteratedDeriv p f x‖ ≤ C * h ^ ((p : ℝ) ^ σ) * extendedGevreyM τ σ p := by
  rw [compactExtendedGevreyRoumieuInter_iff, hasCompactSupport_fun1D_iff,
    extendedGevreyRoumieuInter_fun1D_iff]
theorem compactExtendedGevreyBeurlingInter_fun1D_iff {σ : ℝ} {f : ℝ → F} :
    CompactExtendedGevreyBeurlingInter σ (fun1D f) ↔ HasCompactSupport f ∧ ContDiff ℝ ∞ f ∧
      ∀ τ > (0 : ℝ), ∀ K : Set ℝ, IsCompact K → ∀ h > (0 : ℝ), ∃ C > (0 : ℝ),
        ∀ (p : ℕ), ∀ x ∈ K,
          ‖iteratedDeriv p f x‖ ≤ C * h ^ ((p : ℝ) ^ σ) * extendedGevreyM τ σ p := by
  rw [compactExtendedGevreyBeurlingInter_iff, hasCompactSupport_fun1D_iff,
    extendedGevreyBeurlingInter_fun1D_iff]

theorem fun1D_iteratedDeriv (k : ℕ) (f : ℝ → F) :
    fun1D (iteratedDeriv k f) = partialDerivVec ℝ (fun _ : Fin 1 ↦ k) (fun1D f) := by
  ext x; exact (partialDerivVec_finOne (fun _ ↦ k) f x).symm

/-- Every coordinate partial derivative norm is bounded by `‖iteratedFDeriv ℝ α.degree f x‖`. -/
theorem norm_partialDerivVec_le_norm_iteratedFDeriv {d : ℕ}
    (α : MultiIndex d) (f : (Fin d → ℝ) → F) (x : Fin d → ℝ) :
    ‖partialDerivVec ℝ α f x‖ ≤ ‖iteratedFDeriv ℝ α.degree f x‖ := by
  rw [partialDerivVec_def]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans_eq ?_
  rw [Finset.prod_eq_one fun k _ ↦ by rw [Pi.norm_single, norm_one], mul_one]

private lemma fiber_card_eq {d n : ℕ} (r : Fin n → Fin d) :
    MultiIndex.degree (fun j : Fin d ↦ Fintype.card {k : Fin n // r k = j}) = n := by
  rw [MultiIndex.degree_def]
  exact (Fintype.card_sigma.symm.trans (Fintype.card_congr (Equiv.sigmaFiberEquiv r))).trans
    (Fintype.card_fin n)

private lemma iteratedFDeriv_single_eq_partialDerivVec {d : ℕ} {f : (Fin d → ℝ) → F} :
    ∀ {n : ℕ} {x : Fin d → ℝ}, ContDiffAt ℝ n f x → ∀ (r : Fin n → Fin d),
      iteratedFDeriv ℝ n f x (fun k ↦ Pi.single (r k) (1 : ℝ)) =
        partialDerivVec ℝ (fun j ↦ Fintype.card {k : Fin n // r k = j}) f x
  | 0, x, _, r => by
    have hα : (fun j : Fin d ↦ Fintype.card {k : Fin 0 // r k = j}) = 0 := by ext j; simp
    rw [hα, partialDerivVec_zero, iteratedFDeriv_zero_apply]
  | n + 1, x, hf, r => by
    let α' : MultiIndex d := fun j ↦ Fintype.card {k : Fin n // r k.succ = j}
    have hα_eq : (fun j ↦ Fintype.card {k : Fin (n + 1) // r k = j}) =
        Pi.single (r 0) 1 + α' := by
      ext j; simp only [α', Pi.add_apply, Pi.single_apply, Fintype.card_subtype,
        Finset.card_filter, Fin.sum_univ_succ]
      by_cases hj : j = r 0 <;> simp [hj, Ne.symm]
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ n f) x :=
      (hf.iteratedFDeriv_right (m := 1) (by norm_cast; omega)).differentiableAt one_ne_zero
    have hev : (fun y ↦ iteratedFDeriv ℝ n f y (fun k ↦ Pi.single (r k.succ) (1 : ℝ))) =ᶠ[𝓝 x]
        partialDerivVec ℝ α' f := by
      filter_upwards [hf.eventually (by simp : ((n + 1 : ℕ) : WithTop ℕ∞) ≠ ∞)] with y hy
      exact iteratedFDeriv_single_eq_partialDerivVec
        (hy.of_le (by norm_cast; omega)) (r ∘ Fin.succ)
    rw [hdiff.iteratedFDeriv_succ_apply_left']
    change fderiv ℝ (fun y ↦ iteratedFDeriv ℝ n f y (fun k ↦ Pi.single (r k.succ) (1 : ℝ))) x
        (Pi.single (r 0) 1) = _
    rw [hev.fderiv_eq, hα_eq, ← partialDerivVec_single_add (r 0) α'
      (by rw [show α'.degree = n from fiber_card_eq (r ∘ Fin.succ)]; exact hf)]

/-- Bounding `‖iteratedFDeriv ℝ n f x‖` by a uniform bound on all order-`n` coordinate partial
derivatives `partialDerivVec ℝ α f x`. -/
theorem norm_iteratedFDeriv_le_of_partialDerivVec {d : ℕ} {f : (Fin d → ℝ) → F} {x : Fin d → ℝ}
    {n : ℕ} (hf : ContDiffAt ℝ n f x) {B : ℝ}
    (hbd : ∀ (α : MultiIndex d), α.degree = n → ‖partialDerivVec ℝ α f x‖ ≤ B) :
    ‖iteratedFDeriv ℝ n f x‖ ≤ (d : ℝ) ^ n * B := by
  have hnonneg : 0 ≤ (d : ℝ) ^ n * B := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using (norm_nonneg _).trans (hbd 0 MultiIndex.degree_zero)
    · rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp [hn.ne']
      · exact mul_nonneg (by positivity)
          ((norm_nonneg _).trans (hbd (Pi.single ⟨0, hd⟩ n) (MultiIndex.degree_single _ _)))
  refine ContinuousMultilinearMap.opNorm_le_bound hnonneg fun v ↦ ?_
  have hmap : iteratedFDeriv ℝ n f x v = ∑ r : Fin n → Fin d,
      (∏ k : Fin n, v k (r k)) • iteratedFDeriv ℝ n f x (fun k ↦ Pi.single (r k) (1 : ℝ)) := by
    conv_lhs => rw [show v = fun k ↦ ∑ i : Fin d, v k i • Pi.single i (1 : ℝ) by
      ext k j; simp [Finset.sum_apply, Pi.single_apply], ContinuousMultilinearMap.map_sum]
    exact Finset.sum_congr rfl fun r _ ↦ ContinuousMultilinearMap.map_smul_univ
      (iteratedFDeriv ℝ n f x) (fun k ↦ v k (r k)) (fun k ↦ Pi.single (r k) (1 : ℝ))
  rw [hmap]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
    (g := fun _ : Fin n → Fin d ↦ (∏ k : Fin n, ‖v k‖) * B) fun r _ ↦ ?_).trans_eq
    (by simp [nsmul_eq_mul]; ring))
  rw [norm_smul, Real.norm_eq_abs, abs_prod, iteratedFDeriv_single_eq_partialDerivVec hf r]
  exact mul_le_mul (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
    fun k _ ↦ norm_le_pi_norm (v k) (r k)) (hbd _ (fiber_card_eq r))
    (norm_nonneg _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)

end OneDimAndNormBridges

/-! ### 3. Continuous Embeddings and Class Coincidences (Subsection 2.5) -/

section Embeddings

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {τ τ₀ τ₁ τ₂ σ σ₁ σ₂ : ℝ} {f : (Fin d → ℝ) → F}

/-- Beurling-to-Roumieu inclusion $\mathcal{E}_{(\tau,\sigma)}(\mathbb{R}^d) \subseteq
\mathcal{E}_{\{\tau,\sigma\}}(\mathbb{R}^d)$. -/
theorem ExtendedGevreyBeurling.toRoumieu (hf : ExtendedGevreyBeurling τ σ f) :
    ExtendedGevreyRoumieu τ σ f :=
  ⟨hf.1, fun K hK ↦ let ⟨C, hC, hbd⟩ := hf.2 K hK 1 zero_lt_one; ⟨C, hC, 1, zero_lt_one, hbd⟩⟩
theorem CompactExtendedGevreyBeurling.toRoumieu (hf : CompactExtendedGevreyBeurling τ σ f) :
    CompactExtendedGevreyRoumieu τ σ f := ⟨hf.1, hf.2.toRoumieu⟩
theorem ExtendedGevreyBeurlingInter.toRoumieuInter (hf : ExtendedGevreyBeurlingInter σ f) :
    ExtendedGevreyRoumieuInter σ f := fun τ hτ ↦ (hf τ hτ).toRoumieu
theorem CompactExtendedGevreyBeurlingInter.toRoumieuInter
    (hf : CompactExtendedGevreyBeurlingInter σ f) :
    CompactExtendedGevreyRoumieuInter σ f := ⟨hf.1, hf.2.toRoumieuInter⟩

private lemma isEGBound_mono_tau {C h : ℝ} {K : Set (Fin d → ℝ)} (hC : 0 ≤ C) (hh : 0 ≤ h)
    (hτ : τ₁ ≤ τ₂) (hbd : IsEGBound τ₁ σ C h K f) : IsEGBound τ₂ σ C h K f :=
  fun α x hx ↦ (hbd α x hx).trans (mul_le_mul_of_nonneg_left
    (extendedGevreyM_mono_tau hτ α.degree) (mul_nonneg hC (Real.rpow_nonneg hh _)))

/-- Monotonicity in $\tau$ for Roumieu extended Gevrey spaces ($\tau_1 \le \tau_2$). -/
theorem ExtendedGevreyRoumieu.mono_tau (hτ : τ₁ ≤ τ₂)
    (hf : ExtendedGevreyRoumieu τ₁ σ f) : ExtendedGevreyRoumieu τ₂ σ f :=
  ⟨hf.1, fun K hK ↦ let ⟨C, hC, h, hh, hbd⟩ := hf.2 K hK
    ⟨C, hC, h, hh, isEGBound_mono_tau hC.le hh.le hτ hbd⟩⟩

/-- Monotonicity in $\tau$ for Beurling extended Gevrey spaces ($\tau_1 \le \tau_2$). -/
theorem ExtendedGevreyBeurling.mono_tau (hτ : τ₁ ≤ τ₂)
    (hf : ExtendedGevreyBeurling τ₁ σ f) : ExtendedGevreyBeurling τ₂ σ f :=
  ⟨hf.1, fun K hK h hh ↦ let ⟨C, hC, hbd⟩ := hf.2 K hK h hh
    ⟨C, hC, isEGBound_mono_tau hC.le hh.le hτ hbd⟩⟩
theorem CompactExtendedGevreyRoumieu.mono_tau (hτ : τ₁ ≤ τ₂)
    (hf : CompactExtendedGevreyRoumieu τ₁ σ f) : CompactExtendedGevreyRoumieu τ₂ σ f :=
  ⟨hf.1, hf.2.mono_tau hτ⟩
theorem CompactExtendedGevreyBeurling.mono_tau (hτ : τ₁ ≤ τ₂)
    (hf : CompactExtendedGevreyBeurling τ₁ σ f) : CompactExtendedGevreyBeurling τ₂ σ f :=
  ⟨hf.1, hf.2.mono_tau hτ⟩

/-- For $\tau_1 < \tau_2$ and $\sigma > 0$, $\mathcal{E}_{\{\tau_1,\sigma\}}(\mathbb{R}^d)
\subseteq \mathcal{E}_{(\tau_2,\sigma)}(\mathbb{R}^d)$. -/
theorem ExtendedGevreyRoumieu.toBeurling_of_lt_tau (hτ : τ₁ < τ₂) (hσ : 0 < σ)
    (hf : ExtendedGevreyRoumieu τ₁ σ f) : ExtendedGevreyBeurling τ₂ σ f := by
  refine ⟨hf.1, fun K hK h hh ↦ ?_⟩
  obtain ⟨C, hC, h₁, hh₁, hbd⟩ := hf.2 K hK
  obtain ⟨A, hA, hM⟩ := exists_const_mul_extendedGevreyM_le hτ hσ (show 0 ≤ h₁ / h by positivity)
  refine ⟨C * A, mul_pos hC hA, fun α x hx ↦ ?_⟩
  have h1 : h₁ ^ ((α.degree : ℝ) ^ σ) =
      (h₁ / h) ^ ((α.degree : ℝ) ^ σ) * h ^ ((α.degree : ℝ) ^ σ) := by
    rw [← Real.mul_rpow (by positivity) hh.le, div_mul_cancel₀ _ hh.ne']
  have hp := Real.rpow_nonneg hh.le ((α.degree : ℝ) ^ σ)
  calc ‖partialDerivVec ℝ α f x‖
      ≤ C * h ^ ((α.degree : ℝ) ^ σ) *
          ((h₁ / h) ^ ((α.degree : ℝ) ^ σ) * extendedGevreyM τ₁ σ α.degree) :=
        (hbd α x hx).trans_eq (by rw [h1]; ring)
    _ ≤ (C * A) * h ^ ((α.degree : ℝ) ^ σ) * extendedGevreyM τ₂ σ α.degree :=
        (mul_le_mul_of_nonneg_left (hM α.degree) (by positivity)).trans_eq (by ring)

/-- Coincidence $\bigcap_{\tau > 0} \mathcal{E}_{(\tau,\sigma)} =
\bigcap_{\tau > 0} \mathcal{E}_{\{\tau,\sigma\}}$ for $\sigma > 0$ (eq. (12)). -/
theorem extendedGevreyBeurlingInter_iff_roumieuInter (hσ : 0 < σ) :
    ExtendedGevreyBeurlingInter σ f ↔ ExtendedGevreyRoumieuInter σ f :=
  ⟨fun h ↦ h.toRoumieuInter, fun h τ hτ ↦
    (h (τ / 2) (half_pos hτ)).toBeurling_of_lt_tau (half_lt_self hτ) hσ⟩
theorem compactExtendedGevreyBeurlingInter_iff_roumieuInter (hσ : 0 < σ) :
    CompactExtendedGevreyBeurlingInter σ f ↔ CompactExtendedGevreyRoumieuInter σ f := by
  simp only [compactExtendedGevreyBeurlingInter_iff, compactExtendedGevreyRoumieuInter_iff,
    extendedGevreyBeurlingInter_iff_roumieuInter hσ]

/-- Strict increase of $\sigma$ embeds $\mathcal{E}_{\{\tau,\sigma_1\}}$ into every Beurling
class $\mathcal{E}_{(\tau_0,\sigma_2)}$ for $\tau_0 > 0$ and $0 < \sigma_1 < \sigma_2$. -/
theorem ExtendedGevreyRoumieu.toBeurling_of_lt_sigma (hτ₀ : 0 < τ₀) (hσ₁ : 0 < σ₁) (hσ : σ₁ < σ₂)
    (hf : ExtendedGevreyRoumieu τ σ₁ f) : ExtendedGevreyBeurling τ₀ σ₂ f := by
  have hσ₂ : 0 < σ₂ := hσ₁.trans hσ
  refine ⟨hf.1, fun K hK h hh ↦ ?_⟩
  obtain ⟨C, hC, h₀, hh₀, hbd⟩ := hf.2 K hK
  let B : ℝ := max h₀ 1 * max h⁻¹ 1
  have hB1 : 1 ≤ B := one_le_mul_of_one_le_of_one_le (le_max_right _ _) (le_max_right _ _)
  obtain ⟨K₁, hK₁, hBabs⟩ :=
    exists_const_mul_rpow_le_extendedGevreyM (half_pos hτ₀) hσ₂ (zero_le_one.trans hB1)
  obtain ⟨N₂, hN₂⟩ := Filter.tendsto_atTop_atTop.mp
    ((tendsto_rpow_atTop (sub_pos.mpr hσ)).comp tendsto_natCast_atTop_atTop) (2 * max τ 0 / τ₀)
  let N : ℕ := max N₂ 1
  let ratio : ℕ → ℝ := fun q ↦ extendedGevreyM τ σ₁ q / extendedGevreyM (τ₀ / 2) σ₂ q
  let K₂ : ℝ := max 1 ((Finset.range N).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩ ratio)
  have hK₂ : 0 < K₂ := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨C * (K₁ * K₂), mul_pos hC (mul_pos hK₁ hK₂), fun α x hx ↦ ?_⟩
  set p : ℕ := α.degree
  have hM_le : extendedGevreyM τ σ₁ p ≤ K₂ * extendedGevreyM (τ₀ / 2) σ₂ p := by
    by_cases hp : p < N
    · exact (div_le_iff₀ (extendedGevreyM_pos (τ₀ / 2) σ₂ p)).mp
        ((Finset.le_sup' ratio (Finset.mem_range.mpr hp)).trans (le_max_right _ _))
    · have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (le_max_right N₂ 1).trans (not_lt.mp hp)
      have hexp : τ * (p : ℝ) ^ σ₁ ≤ (τ₀ / 2) * (p : ℝ) ^ σ₂ := calc
        τ * (p : ℝ) ^ σ₁ ≤ max τ 0 * (p : ℝ) ^ σ₁ := by gcongr; exact le_max_left _ _
        _ = (τ₀ / 2) * (2 * max τ 0 / τ₀) * (p : ℝ) ^ σ₁ := by field_simp [hτ₀.ne']
        _ ≤ (τ₀ / 2) * (p : ℝ) ^ (σ₂ - σ₁) * (p : ℝ) ^ σ₁ := by
            gcongr; exact hN₂ p ((le_max_left N₂ 1).trans (not_lt.mp hp))
        _ = (τ₀ / 2) * (p : ℝ) ^ σ₂ := by
            rw [mul_assoc, ← Real.rpow_add (zero_lt_one.trans_le hp1), sub_add_cancel]
      rw [extendedGevreyM_of_ne_zero _ _ (by omega), extendedGevreyM_of_ne_zero _ _ (by omega)]
      exact (Real.rpow_le_rpow_of_exponent_le hp1 hexp).trans
        (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
  have hp_rpow : (p : ℝ) ^ σ₁ ≤ (p : ℝ) ^ σ₂ := by
    rcases Nat.eq_zero_or_pos p with hp0 | hp_pos
    · simp [hp0, Real.zero_rpow hσ₁.ne', Real.zero_rpow hσ₂.ne']
    · exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp_pos) hσ.le
  have hh₀_le : h₀ ^ ((p : ℝ) ^ σ₁) ≤ B ^ ((p : ℝ) ^ σ₂) * h ^ ((p : ℝ) ^ σ₂) := by
    have h1 := (Real.rpow_le_rpow hh₀.le (le_max_left _ 1) (by positivity)).trans
      (Real.rpow_le_rpow_of_exponent_le (le_max_right _ _) hp_rpow)
    have h2 : (1 : ℝ) ≤ (max h⁻¹ 1 * h) ^ ((p : ℝ) ^ σ₂) := Real.one_le_rpow
      ((inv_mul_cancel₀ hh.ne').symm.trans_le
        (mul_le_mul_of_nonneg_right (le_max_left h⁻¹ 1) hh.le)) (by positivity)
    exact ((h1.trans_eq (mul_one _).symm).trans
      (mul_le_mul_of_nonneg_left h2 (by positivity))).trans_eq
      (by rw [Real.mul_rpow (zero_le_one.trans (le_max_right _ _)) hh.le, ← mul_assoc,
        ← Real.mul_rpow (zero_le_one.trans (le_max_right _ _))
          (zero_le_one.trans (le_max_right _ _))])
  have hM1 := (extendedGevreyM_pos τ σ₁ p).le
  calc ‖partialDerivVec ℝ α f x‖
      ≤ C * h₀ ^ ((p : ℝ) ^ σ₁) * extendedGevreyM τ σ₁ p := hbd α x hx
    _ ≤ C * h ^ ((p : ℝ) ^ σ₂) * (B ^ ((p : ℝ) ^ σ₂) * extendedGevreyM τ σ₁ p) :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh₀_le hC.le) hM1).trans_eq
          (by ring)
    _ ≤ C * h ^ ((p : ℝ) ^ σ₂) *
          ((K₁ * extendedGevreyM (τ₀ / 2) σ₂ p) * (K₂ * extendedGevreyM (τ₀ / 2) σ₂ p)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (hBabs p) hM_le hM1
          (mul_nonneg hK₁.le (extendedGevreyM_pos _ _ _).le))
          (mul_nonneg hC.le (Real.rpow_nonneg hh.le _))
    _ = (C * (K₁ * K₂)) * h ^ ((p : ℝ) ^ σ₂) * extendedGevreyM τ₀ σ₂ p := by
        conv_rhs => rw [← add_halves τ₀, ← extendedGevreyM_mul]
        ring

theorem ExtendedGevreyRoumieu.mono_sigma_lt (hτ₀ : 0 < τ₀) (hσ₁ : 0 < σ₁) (hσ : σ₁ < σ₂)
    (hf : ExtendedGevreyRoumieu τ σ₁ f) : ExtendedGevreyRoumieu τ₀ σ₂ f :=
  (hf.toBeurling_of_lt_sigma hτ₀ hσ₁ hσ).toRoumieu
theorem ExtendedGevreyBeurling.mono_sigma_lt (hτ₀ : 0 < τ₀) (hσ₁ : 0 < σ₁) (hσ : σ₁ < σ₂)
    (hf : ExtendedGevreyBeurling τ σ₁ f) : ExtendedGevreyBeurling τ₀ σ₂ f :=
  hf.toRoumieu.toBeurling_of_lt_sigma hτ₀ hσ₁ hσ
theorem ExtendedGevreyRoumieu.mono_sigma (hτ : 0 < τ) (hσ₁ : 0 < σ₁) (hσ : σ₁ ≤ σ₂)
    (hf : ExtendedGevreyRoumieu τ σ₁ f) : ExtendedGevreyRoumieu τ σ₂ f :=
  (eq_or_lt_of_le hσ).elim (fun h ↦ h ▸ hf) (hf.mono_sigma_lt hτ hσ₁)
theorem ExtendedGevreyBeurling.mono_sigma (hτ : 0 < τ) (hσ₁ : 0 < σ₁) (hσ : σ₁ ≤ σ₂)
    (hf : ExtendedGevreyBeurling τ σ₁ f) : ExtendedGevreyBeurling τ σ₂ f :=
  (eq_or_lt_of_le hσ).elim (fun h ↦ h ▸ hf) (hf.mono_sigma_lt hτ hσ₁)
theorem CompactExtendedGevreyRoumieu.mono_sigma (hτ : 0 < τ) (hσ₁ : 0 < σ₁) (hσ : σ₁ ≤ σ₂)
    (hf : CompactExtendedGevreyRoumieu τ σ₁ f) : CompactExtendedGevreyRoumieu τ σ₂ f :=
  ⟨hf.1, hf.2.mono_sigma hτ hσ₁ hσ⟩
theorem CompactExtendedGevreyBeurling.mono_sigma (hτ : 0 < τ) (hσ₁ : 0 < σ₁) (hσ : σ₁ ≤ σ₂)
    (hf : CompactExtendedGevreyBeurling τ σ₁ f) : CompactExtendedGevreyBeurling τ σ₂ f :=
  ⟨hf.1, hf.2.mono_sigma hτ hσ₁ hσ⟩
theorem ExtendedGevreyRoumieuInter.mono_sigma (hσ₁ : 0 < σ₁) (hσ : σ₁ ≤ σ₂)
    (hf : ExtendedGevreyRoumieuInter σ₁ f) : ExtendedGevreyRoumieuInter σ₂ f :=
  fun τ hτ ↦ (hf τ hτ).mono_sigma hτ hσ₁ hσ
theorem ExtendedGevreyBeurlingInter.mono_sigma (hσ₁ : 0 < σ₁) (hσ : σ₁ ≤ σ₂)
    (hf : ExtendedGevreyBeurlingInter σ₁ f) : ExtendedGevreyBeurlingInter σ₂ f :=
  fun τ hτ ↦ (hf τ hτ).mono_sigma hτ hσ₁ hσ
theorem CompactExtendedGevreyRoumieuInter.mono_sigma (hσ₁ : 0 < σ₁) (hσ : σ₁ ≤ σ₂)
    (hf : CompactExtendedGevreyRoumieuInter σ₁ f) : CompactExtendedGevreyRoumieuInter σ₂ f :=
  ⟨hf.1, hf.2.mono_sigma hσ₁ hσ⟩
theorem CompactExtendedGevreyBeurlingInter.mono_sigma (hσ₁ : 0 < σ₁) (hσ : σ₁ ≤ σ₂)
    (hf : CompactExtendedGevreyBeurlingInter σ₁ f) : CompactExtendedGevreyBeurlingInter σ₂ f :=
  ⟨hf.1, hf.2.mono_sigma hσ₁ hσ⟩

/-- Coincidence $\mathcal{E}_{\{\tau,1\}}(\mathbb{R}^d) = \mathcal{G}_\tau(\mathbb{R}^d)$
(stated in Subsection 2.5 for $\tau > 1$, holding for all $\tau \ge 0$). -/
theorem extendedGevreyRoumieu_sigma_one_iff_gevrey (hτ : 0 ≤ τ) :
    ExtendedGevreyRoumieu τ 1 f ↔ GevreyClass τ f := by
  refine ⟨fun ⟨hcd, hbd⟩ ↦ ⟨hcd, fun K hK ↦ ?_⟩, fun ⟨hcd, hbd⟩ ↦ ⟨hcd, fun K hK ↦ ?_⟩⟩
  · obtain ⟨C, hC, h, hh, hbd⟩ := hbd K hK
    refine ⟨C, hC, h * Real.exp τ, mul_pos hh (Real.exp_pos τ), fun α x hx ↦ ?_⟩
    simpa [Real.rpow_one, Real.rpow_natCast, mul_pow, mul_assoc] using (hbd α x hx).trans
      (mul_le_mul_of_nonneg_left (extendedGevreyM_stirling_bounds hτ α.degree).2 (by positivity))
  · obtain ⟨C, hC, h, hh, hbd⟩ := hbd K hK
    refine ⟨C, hC, h, hh, fun α x hx ↦ ?_⟩
    simpa [Real.rpow_one, Real.rpow_natCast, mul_assoc] using (hbd α x hx).trans
      (mul_le_mul_of_nonneg_left (extendedGevreyM_stirling_bounds hτ α.degree).1 (by positivity))

/-- Every Gevrey function belongs to $\mathcal{E}_{(\tau,\sigma)}(\mathbb{R}^d)$ for $\tau > 0$
and $\sigma > 1$ (Subsection 2.5). -/
theorem GevreyClass.toExtendedGevreyBeurling {t : ℝ} (hτ : 0 < τ) (hσ : 1 < σ)
    (hf : GevreyClass t f) : ExtendedGevreyBeurling τ σ f :=
  ((extendedGevreyRoumieu_sigma_one_iff_gevrey (le_max_right t 0)).mpr
    ⟨hf.1, fun K hK ↦ let ⟨C, hC, h, hh, hbd⟩ := hf.2 K hK
      ⟨C, hC, h, hh, fun α x hx ↦ (hbd α x hx).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.factorial_pos α.degree)
          (le_max_left t 0)) (by positivity))⟩⟩).toBeurling_of_lt_sigma hτ zero_lt_one hσ

theorem GevreyClass.toExtendedGevreyRoumieu {t : ℝ} (hτ : 0 < τ) (hσ : 1 < σ)
    (hf : GevreyClass t f) : ExtendedGevreyRoumieu τ σ f :=
  (hf.toExtendedGevreyBeurling hτ hσ).toRoumieu
theorem GevreyClass.toExtendedGevreyBeurlingInter {t : ℝ} (hσ : 1 < σ)
    (hf : GevreyClass t f) : ExtendedGevreyBeurlingInter σ f :=
  fun _ hτ ↦ hf.toExtendedGevreyBeurling hτ hσ
theorem GevreyClass.toExtendedGevreyRoumieuInter {t : ℝ} (hσ : 1 < σ)
    (hf : GevreyClass t f) : ExtendedGevreyRoumieuInter σ f :=
  fun _ hτ ↦ hf.toExtendedGevreyRoumieu hτ hσ

end Embeddings

/-! ### 4. Vector-Valued Multi-Index Calculus and Proposition 2.4 -/

section CalculusAndProperties

open scoped RightActions

variable {d : ℕ}

theorem partialDerivVec_const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : F) (α : MultiIndex d) (x : Fin d → ℝ) :
    partialDerivVec ℝ α (fun _ : Fin d → ℝ ↦ c) x = if α = 0 then c else 0 := by
  by_cases hα : α = 0
  · subst hα; simp [partialDerivVec_zero]
  · simp [hα, partialDerivVec_def,
      iteratedFDeriv_const_of_ne (by rwa [ne_eq, MultiIndex.degree_eq_zero_iff])]

private lemma exists_split_succ {d n : ℕ} {α : MultiIndex d} (hn : α.degree = n + 1) :
    ∃ (i : Fin d) (α' : MultiIndex d), α = Pi.single i 1 + α' ∧ α'.degree = n := by
  obtain ⟨i, _⟩ : ∃ i : Fin d, 0 < α i := by
    by_contra! h; simp [show α = 0 from funext fun j ↦ Nat.eq_zero_of_le_zero (h j)] at hn
  have hsplit : α = Pi.single i 1 + (α - Pi.single i 1) := by
    ext j; by_cases hji : j = i <;> simp [hji]; omega
  exact ⟨i, α - Pi.single i 1, hsplit, by
    have hsum := congr_arg MultiIndex.degree hsplit
    rw [MultiIndex.degree_add, MultiIndex.degree_single, hn] at hsum; omega⟩

private lemma contDiffAt_partialDerivVec {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : (Fin d → ℝ) → F} {x : Fin d → ℝ} {m : ℕ} (γ : MultiIndex d)
    (hf : ContDiffAt ℝ (γ.degree + m : ℕ) f x) :
    ContDiffAt ℝ m (partialDerivVec ℝ γ f) x :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin γ.degree ↦ Fin d → ℝ) F
    (fun k ↦ Pi.single (γ.coordFun k) 1)).contDiff.contDiffAt.comp x
    (hf.iteratedFDeriv_right (m := m) (by norm_cast; omega))

theorem partialDerivVec_add_index {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : (Fin d → ℝ) → F} {x : Fin d → ℝ}
    (β α : MultiIndex d) (hf : ContDiffAt ℝ (β.degree + α.degree : ℕ) f x) :
    partialDerivVec ℝ (β + α) f x = partialDerivVec ℝ β (partialDerivVec ℝ α f) x := by
  induction hn : β.degree generalizing β x with
  | zero => rw [MultiIndex.eq_zero_of_degree_eq_zero hn, zero_add, partialDerivVec_zero]
  | succ n ih =>
    obtain ⟨i, β', hβ_eq, hβ'_deg⟩ := exists_split_succ hn
    have hcd_α : ContDiffAt ℝ (β'.degree + 1 : ℕ) (partialDerivVec ℝ α f) x :=
      contDiffAt_partialDerivVec α (by simpa [hβ'_deg, hn, add_comm] using hf)
    rw [hβ_eq, add_assoc, partialDerivVec_single_add (𝕜 := ℝ) (f := f) (x := x) i (β' + α)
        (by simpa [MultiIndex.degree_add, hβ'_deg, hn, add_assoc, add_comm, add_left_comm]
          using hf),
      partialDerivVec_single_add (𝕜 := ℝ) (f := partialDerivVec ℝ α f) (x := x) i β' hcd_α,
      Filter.EventuallyEq.fderiv_eq (by
        filter_upwards [hf.eventually (fun h ↦ ENat.natCast_ne_top _ (WithTop.coe_injective h))]
          with y hy
        exact ih β' (hy.of_le (by norm_cast; omega)) hβ'_deg)]

private lemma choose_pascal_multiIndex (i : Fin d) (α' γ : MultiIndex d) :
    (if 1 ≤ γ i then α'.choose (γ - Pi.single i 1) else 0) +
      (if γ ≤ α' then α'.choose γ else 0) = MultiIndex.choose (Pi.single i 1 + α') γ := by
  set e : MultiIndex d := Pi.single i 1
  have hpe : ∏ j ∈ Finset.univ.erase i, ((e + α') j).choose (γ j) =
      ∏ j ∈ Finset.univ.erase i, (α' j).choose (γ j) :=
    Finset.prod_congr rfl fun j hj ↦ by simp [e, Finset.ne_of_mem_erase hj]
  have hps : ∏ j ∈ Finset.univ.erase i, (α' j).choose ((γ - e) j) =
      ∏ j ∈ Finset.univ.erase i, (α' j).choose (γ j) :=
    Finset.prod_congr rfl fun j hj ↦ by simp [e, Finset.ne_of_mem_erase hj]
  have h1 : (if γ ≤ α' then α'.choose γ else 0) = α'.choose γ := by
    by_cases hle : γ ≤ α' <;> simp [hle, MultiIndex.choose_eq_zero_of_not_le]
  rw [h1, MultiIndex.choose_eq_mul_prod_erase (e + α') γ i, hpe,
    MultiIndex.choose_eq_mul_prod_erase α' γ i]
  by_cases hγi : 1 ≤ γ i
  · obtain ⟨m, hm⟩ : ∃ m, γ i = m + 1 := ⟨γ i - 1, by omega⟩
    simp only [hγi, ↓reduceIte]
    rw [MultiIndex.choose_eq_mul_prod_erase α' (γ - e) i, hps, ← add_mul,
      show (γ - e) i = m by simp [e, hm], hm, Pi.add_apply, show e i = 1 by simp [e],
      add_comm 1 (α' i), Nat.choose_succ_succ, add_comm]
  · simp [show γ i = 0 by omega, e]

/-- Vector-valued multi-index Leibniz rule for `[NormedRing F] [NormedAlgebra ℝ F]`. -/
theorem partialDerivVec_mul {F : Type*} [NormedRing F] [NormedAlgebra ℝ F]
    {f g : (Fin d → ℝ) → F} {x : Fin d → ℝ}
    (α : MultiIndex d) (hf : ContDiffAt ℝ α.degree f x) (hg : ContDiffAt ℝ α.degree g x) :
    partialDerivVec ℝ α (f * g) x = ∑ β ∈ MultiIndex.iicFinset α,
      (α.choose β : ℝ) • (partialDerivVec ℝ β f x * partialDerivVec ℝ (α - β) g x) := by
  induction hn : α.degree generalizing α x with
  | zero =>
    have hα := MultiIndex.eq_zero_of_degree_eq_zero hn; subst hα
    simp [show MultiIndex.iicFinset (0 : MultiIndex d) = {0} by ext; simp,
      show (0 - 0 : MultiIndex d) = 0 from funext fun _ ↦ rfl, partialDerivVec_zero]
  | succ n ih =>
    obtain ⟨i, α', hα_eq, hα'_deg⟩ := exists_split_succ hn
    let e : MultiIndex d := Pi.single i 1
    let S := MultiIndex.iicFinset α'
    let T := MultiIndex.iicFinset (e + α')
    have hev : partialDerivVec ℝ α' (f * g) =ᶠ[𝓝 x] fun y ↦ ∑ β ∈ S,
        (α'.choose β : ℝ) • (partialDerivVec ℝ β f y * partialDerivVec ℝ (α' - β) g y) := by
      filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y hyf hyg
      exact ih α' (hyf.of_le (by norm_cast; omega)) (hyg.of_le (by norm_cast; omega)) hα'_deg
    rw [hα_eq, partialDerivVec_single_add (𝕜 := ℝ) (f := f * g) (x := x) i α'
        (by rw [hα'_deg, ← hn]; exact hf.mul hg), hev.fderiv_eq]
    have hdeg : ∀ β ∈ S, β.degree ≤ α'.degree ∧ (α' - β).degree ≤ α'.degree := fun β hβ ↦
      have hle := MultiIndex.mem_iicFinset_iff.mp hβ
      ⟨Finset.sum_le_sum fun j _ ↦ hle j, by rw [MultiIndex.degree_sub hle]; omega⟩
    have hdiff : ∀ {h : (Fin d → ℝ) → F} (γ : MultiIndex d),
        ContDiffAt ℝ (γ.degree + 1 : ℕ) h x →
        HasFDerivAt (partialDerivVec ℝ γ h) (fderiv ℝ (partialDerivVec ℝ γ h) x) x :=
      fun γ hh ↦ ((contDiffAt_partialDerivVec (m := 1) γ hh).differentiableAt
        one_ne_zero).hasFDerivAt
    let L (β : MultiIndex d) :=
      partialDerivVec ℝ β f x • fderiv ℝ (partialDerivVec ℝ (α' - β) g) x +
        fderiv ℝ (partialDerivVec ℝ β f) x <• partialDerivVec ℝ (α' - β) g x
    have hterm_diff : ∀ β ∈ S, HasFDerivAt
        (fun y ↦ (α'.choose β : ℝ) •
          (partialDerivVec ℝ β f y * partialDerivVec ℝ (α' - β) g y))
        ((α'.choose β : ℝ) • L β) x := fun β hβ ↦
      ((hdiff β (hf.of_le (by norm_cast; have := (hdeg β hβ).1; omega))).fun_mul'
        (hdiff (α' - β) (hg.of_le (by norm_cast; have := (hdeg β hβ).2; omega)))).const_smul
        (α'.choose β : ℝ)
    rw [(HasFDerivAt.fun_sum (u := S) hterm_diff).fderiv, sum_apply]
    let P : MultiIndex d → F :=
      fun γ ↦ partialDerivVec ℝ γ f x * partialDerivVec ℝ (e + α' - γ) g x
    have hsplit : (∑ β ∈ S, ((α'.choose β : ℝ) • L β) (Pi.single i 1)) =
        (∑ β ∈ S, (α'.choose β : ℝ) •
          (partialDerivVec ℝ (e + β) f x * partialDerivVec ℝ (α' - β) g x)) +
        ∑ β ∈ S, (α'.choose β : ℝ) •
          (partialDerivVec ℝ β f x * partialDerivVec ℝ (e + (α' - β)) g x) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun β hβ ↦ ?_
      rw [smul_apply, add_apply, smul_apply, smul_apply,
        ← partialDerivVec_single_add i β
          (hf.of_le (by norm_cast; have := (hdeg β hβ).1; omega)),
        ← partialDerivVec_single_add i (α' - β)
          (hg.of_le (by norm_cast; have := (hdeg β hβ).2; omega))]
      change (α'.choose β : ℝ) •
          (partialDerivVec ℝ β f x * partialDerivVec ℝ (e + (α' - β)) g x +
            partialDerivVec ℝ (e + β) f x * partialDerivVec ℝ (α' - β) g x) = _
      rw [smul_add, add_comm]
    have hsum1 : ∑ β ∈ S, (α'.choose β : ℝ) •
        (partialDerivVec ℝ (e + β) f x * partialDerivVec ℝ (α' - β) g x) =
        ∑ γ ∈ T, (if 1 ≤ γ i then (α'.choose (γ - e) : ℝ) else 0) • P γ := by
      simp only [ite_smul, zero_smul, ← Finset.sum_filter]
      refine Finset.sum_bij (fun β _ ↦ e + β)
        (fun β hβ ↦ Finset.mem_filter.mpr ⟨MultiIndex.mem_iicFinset_iff.mpr fun j ↦
          Nat.add_le_add_left (MultiIndex.mem_iicFinset_iff.mp hβ j) _, by simp [e]⟩)
        (fun _ _ _ _ h ↦ add_left_cancel h) (fun γ hγ ↦ ?_) (fun β _ ↦ ?_)
      · simp only [T, Finset.mem_filter, MultiIndex.mem_iicFinset_iff] at hγ
        refine ⟨γ - e, MultiIndex.mem_iicFinset_iff.mpr fun j ↦ ?_, funext fun j ↦ ?_⟩
        · by_cases hji : j = i
          · rw [hji]; have h1 := hγ.1 i; simp [e] at h1 ⊢; omega
          · simpa [e, hji] using hγ.1 j
        · by_cases hji : j = i
          · rw [hji]; have h2 := hγ.2; simp [e]; omega
          · simp [e, hji]
      · simp only [P, show e + β - e = β from funext fun j ↦ Nat.add_sub_cancel_left _ _,
          show α' - β = e + α' - (e + β) by ext j; simp only [Pi.sub_apply, Pi.add_apply]; omega]
    have hsum2 : ∑ β ∈ S, (α'.choose β : ℝ) •
        (partialDerivVec ℝ β f x * partialDerivVec ℝ (e + (α' - β)) g x) =
        ∑ γ ∈ T, (if γ ≤ α' then (α'.choose γ : ℝ) else 0) • P γ := by
      simp only [ite_smul, zero_smul, ← Finset.sum_filter]
      rw [show T.filter (fun γ ↦ γ ≤ α') = S by
        ext γ; simp only [T, S, Finset.mem_filter, MultiIndex.mem_iicFinset_iff,
          and_iff_right_iff_imp]; exact fun hle j ↦ (hle j).trans (Nat.le_add_left _ _)]
      refine Finset.sum_congr rfl fun β hβ ↦ ?_
      simp only [P, show e + (α' - β) = e + α' - β by
        ext j; have hle_j : β j ≤ α' j := MultiIndex.mem_iicFinset_iff.mp hβ j
        simp only [Pi.add_apply, Pi.sub_apply]; omega]
    rw [hsplit, hsum1, hsum2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [← add_smul, show (if 1 ≤ γ i then (α'.choose (γ - e) : ℝ) else 0) +
      (if γ ≤ α' then (α'.choose γ : ℝ) else 0) = ((e + α').choose γ : ℝ) by
        exact_mod_cast choose_pascal_multiIndex i α' γ]

/-- `extendedGevreyM τ σ` is a Denjoy–Carleman weight sequence (`Ultradifferentiable.IsWeightSeq`)
for all `τ > 0` and `σ ≥ 1`. -/
theorem extendedGevreyM_isWeightSeq {τ σ : ℝ} (hτ : 0 < τ) (hσ : 1 ≤ σ) :
    Ultradifferentiable.IsWeightSeq (extendedGevreyM τ σ) := by
  refine ⟨extendedGevreyM_zero τ σ, fun p q hpq ↦ ?_, fun _ ↦ extendedGevreyM_logConvex hτ hσ⟩
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simpa using one_le_extendedGevreyM hτ.le q
  · have hq : 0 < q := hp.trans_le hpq
    rw [extendedGevreyM_of_ne_zero τ σ hp.ne', extendedGevreyM_of_ne_zero τ σ hq.ne']
    have hpq' : (p : ℝ) ≤ (q : ℝ) := by exact_mod_cast hpq
    exact (Real.rpow_le_rpow (Nat.cast_nonneg p) hpq' (by positivity)).trans
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq)
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg p) hpq' (by linarith))
          hτ.le))

section LinearOps

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {τ σ : ℝ} {f g : (Fin d → ℝ) → F}

private lemma isEGBound_const (c : F) {h : ℝ} (hh : 0 < h) (K : Set (Fin d → ℝ)) :
    IsEGBound τ σ (max (‖c‖ / min h 1) 1) h K (fun _ ↦ c) := fun α x _ ↦ by
  rw [partialDerivVec_const]
  by_cases hα : α = 0
  · subst hα; simp only [↓reduceIte, MultiIndex.degree_zero, CharP.cast_eq_zero,
      extendedGevreyM_zero, mul_one]
    have hpow : min h 1 ≤ h ^ ((0 : ℝ) ^ σ) := by
      by_cases hσ0 : σ = 0 <;> simp [hσ0, Real.zero_rpow]
    exact (div_mul_cancel₀ _ (lt_min hh zero_lt_one).ne').symm.trans_le
      (mul_le_mul (le_max_left _ _) hpow (lt_min hh zero_lt_one).le (by positivity))
  · simpa [hα] using mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hh.le _))
      (extendedGevreyM_pos τ σ α.degree).le

theorem ExtendedGevreyRoumieu.const (τ σ : ℝ) (c : F) :
    ExtendedGevreyRoumieu τ σ (fun _ : Fin d → ℝ ↦ c) :=
  ⟨contDiff_const, fun K _ ↦ ⟨_, by positivity, 1, zero_lt_one, isEGBound_const c zero_lt_one K⟩⟩
theorem ExtendedGevreyBeurling.const (τ σ : ℝ) (c : F) :
    ExtendedGevreyBeurling τ σ (fun _ : Fin d → ℝ ↦ c) :=
  ⟨contDiff_const, fun K _ h hh ↦ ⟨_, by positivity, isEGBound_const c hh K⟩⟩
theorem ExtendedGevreyRoumieu.zero (τ σ : ℝ) :
    ExtendedGevreyRoumieu τ σ (0 : (Fin d → ℝ) → F) := ExtendedGevreyRoumieu.const τ σ 0
theorem ExtendedGevreyBeurling.zero (τ σ : ℝ) :
    ExtendedGevreyBeurling τ σ (0 : (Fin d → ℝ) → F) := ExtendedGevreyBeurling.const τ σ 0
theorem CompactExtendedGevreyRoumieu.zero (τ σ : ℝ) :
    CompactExtendedGevreyRoumieu τ σ (0 : (Fin d → ℝ) → F) := ⟨.zero, .zero τ σ⟩
theorem CompactExtendedGevreyBeurling.zero (τ σ : ℝ) :
    CompactExtendedGevreyBeurling τ σ (0 : (Fin d → ℝ) → F) := ⟨.zero, .zero τ σ⟩
theorem ExtendedGevreyRoumieuInter.const (σ : ℝ) (c : F) :
    ExtendedGevreyRoumieuInter σ (fun _ : Fin d → ℝ ↦ c) := fun τ _ ↦ .const τ σ c
theorem ExtendedGevreyBeurlingInter.const (σ : ℝ) (c : F) :
    ExtendedGevreyBeurlingInter σ (fun _ : Fin d → ℝ ↦ c) := fun τ _ ↦ .const τ σ c
theorem ExtendedGevreyRoumieuInter.zero (σ : ℝ) :
    ExtendedGevreyRoumieuInter σ (0 : (Fin d → ℝ) → F) := fun τ _ ↦ .zero τ σ
theorem ExtendedGevreyBeurlingInter.zero (σ : ℝ) :
    ExtendedGevreyBeurlingInter σ (0 : (Fin d → ℝ) → F) := fun τ _ ↦ .zero τ σ
theorem CompactExtendedGevreyRoumieuInter.zero (σ : ℝ) :
    CompactExtendedGevreyRoumieuInter σ (0 : (Fin d → ℝ) → F) := ⟨.zero, .zero σ⟩
theorem CompactExtendedGevreyBeurlingInter.zero (σ : ℝ) :
    CompactExtendedGevreyBeurlingInter σ (0 : (Fin d → ℝ) → F) := ⟨.zero, .zero σ⟩

theorem ExtendedGevreyRoumieu.neg (hf : ExtendedGevreyRoumieu τ σ f) :
    ExtendedGevreyRoumieu τ σ (-f) :=
  ⟨hf.1.neg, fun K hK ↦ let ⟨C, hC, h, hh, hbd⟩ := hf.2 K hK
    ⟨C, hC, h, hh, fun α x hx ↦ by simpa [partialDerivVec_neg, norm_neg] using hbd α x hx⟩⟩
theorem ExtendedGevreyBeurling.neg (hf : ExtendedGevreyBeurling τ σ f) :
    ExtendedGevreyBeurling τ σ (-f) :=
  ⟨hf.1.neg, fun K hK h hh ↦ let ⟨C, hC, hbd⟩ := hf.2 K hK h hh
    ⟨C, hC, fun α x hx ↦ by simpa [partialDerivVec_neg, norm_neg] using hbd α x hx⟩⟩
theorem CompactExtendedGevreyRoumieu.neg (hf : CompactExtendedGevreyRoumieu τ σ f) :
    CompactExtendedGevreyRoumieu τ σ (-f) := ⟨hf.1.neg, hf.2.neg⟩
theorem CompactExtendedGevreyBeurling.neg (hf : CompactExtendedGevreyBeurling τ σ f) :
    CompactExtendedGevreyBeurling τ σ (-f) := ⟨hf.1.neg, hf.2.neg⟩
theorem ExtendedGevreyRoumieuInter.neg (hf : ExtendedGevreyRoumieuInter σ f) :
    ExtendedGevreyRoumieuInter σ (-f) := fun τ hτ ↦ (hf τ hτ).neg
theorem ExtendedGevreyBeurlingInter.neg (hf : ExtendedGevreyBeurlingInter σ f) :
    ExtendedGevreyBeurlingInter σ (-f) := fun τ hτ ↦ (hf τ hτ).neg
theorem CompactExtendedGevreyRoumieuInter.neg (hf : CompactExtendedGevreyRoumieuInter σ f) :
    CompactExtendedGevreyRoumieuInter σ (-f) := ⟨hf.1.neg, hf.2.neg⟩
theorem CompactExtendedGevreyBeurlingInter.neg (hf : CompactExtendedGevreyBeurlingInter σ f) :
    CompactExtendedGevreyBeurlingInter σ (-f) := ⟨hf.1.neg, hf.2.neg⟩

private lemma isEGBound_smul (c : ℝ) {C h : ℝ} {K : Set (Fin d → ℝ)} (hfcd : ContDiff ℝ ∞ f)
    (hbd : IsEGBound τ σ C h K f) : IsEGBound τ σ (max |c| 1 * C) h K (c • f) := fun α x hx ↦ by
  rw [partialDerivVec_smul c (hfcd.contDiffAt.of_le (by simp)), norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul (le_max_left |c| 1) (hbd α x hx) (norm_nonneg _) (by positivity)).trans_eq
    (by ring)

theorem ExtendedGevreyRoumieu.smul (c : ℝ) (hf : ExtendedGevreyRoumieu τ σ f) :
    ExtendedGevreyRoumieu τ σ (c • f) :=
  ⟨hf.1.const_smul c, fun K hK ↦ let ⟨C, hC, h, hh, hbd⟩ := hf.2 K hK
    ⟨_, mul_pos (by positivity) hC, h, hh, isEGBound_smul c hf.1 hbd⟩⟩
theorem ExtendedGevreyBeurling.smul (c : ℝ) (hf : ExtendedGevreyBeurling τ σ f) :
    ExtendedGevreyBeurling τ σ (c • f) :=
  ⟨hf.1.const_smul c, fun K hK h hh ↦ let ⟨C, hC, hbd⟩ := hf.2 K hK h hh
    ⟨_, mul_pos (by positivity) hC, isEGBound_smul c hf.1 hbd⟩⟩
theorem CompactExtendedGevreyRoumieu.smul (c : ℝ) (hf : CompactExtendedGevreyRoumieu τ σ f) :
    CompactExtendedGevreyRoumieu τ σ (c • f) := ⟨hf.1.smul_left, hf.2.smul c⟩
theorem CompactExtendedGevreyBeurling.smul (c : ℝ) (hf : CompactExtendedGevreyBeurling τ σ f) :
    CompactExtendedGevreyBeurling τ σ (c • f) := ⟨hf.1.smul_left, hf.2.smul c⟩
theorem ExtendedGevreyRoumieuInter.smul (c : ℝ) (hf : ExtendedGevreyRoumieuInter σ f) :
    ExtendedGevreyRoumieuInter σ (c • f) := fun τ hτ ↦ (hf τ hτ).smul c
theorem ExtendedGevreyBeurlingInter.smul (c : ℝ) (hf : ExtendedGevreyBeurlingInter σ f) :
    ExtendedGevreyBeurlingInter σ (c • f) := fun τ hτ ↦ (hf τ hτ).smul c
theorem CompactExtendedGevreyRoumieuInter.smul (c : ℝ)
    (hf : CompactExtendedGevreyRoumieuInter σ f) :
    CompactExtendedGevreyRoumieuInter σ (c • f) := ⟨hf.1.smul_left, hf.2.smul c⟩
theorem CompactExtendedGevreyBeurlingInter.smul (c : ℝ)
    (hf : CompactExtendedGevreyBeurlingInter σ f) :
    CompactExtendedGevreyBeurlingInter σ (c • f) := ⟨hf.1.smul_left, hf.2.smul c⟩

private lemma isEGBound_add {Cf Cg hf_h hg_h : ℝ} {K : Set (Fin d → ℝ)}
    (hfcd : ContDiff ℝ ∞ f) (hgcd : ContDiff ℝ ∞ g) (hCf : 0 ≤ Cf) (hCg : 0 ≤ Cg)
    (hhf : 0 ≤ hf_h) (hhg : 0 ≤ hg_h)
    (hfb : IsEGBound τ σ Cf hf_h K f) (hgb : IsEGBound τ σ Cg hg_h K g) :
    IsEGBound τ σ (Cf + Cg) (max hf_h hg_h) K (f + g) := fun α x hx ↦ by
  rw [partialDerivVec_add (hfcd.contDiffAt.of_le (by simp)) (hgcd.contDiffAt.of_le (by simp))]
  have hM := (extendedGevreyM_pos τ σ α.degree).le
  have he := Real.rpow_nonneg (Nat.cast_nonneg α.degree) σ
  exact (norm_add_le _ _).trans ((add_le_add
    ((hfb α x hx).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hhf (le_max_left _ _) he) hCf) hM))
    ((hgb α x hx).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hhg (le_max_right _ _) he) hCg) hM))).trans_eq (by ring))

theorem ExtendedGevreyRoumieu.add (hf : ExtendedGevreyRoumieu τ σ f)
    (hg : ExtendedGevreyRoumieu τ σ g) : ExtendedGevreyRoumieu τ σ (f + g) :=
  ⟨hf.1.add hg.1, fun K hK ↦ let ⟨Cf, hCf, hf_h, hhf, hfb⟩ := hf.2 K hK
    let ⟨Cg, hCg, hg_h, hhg, hgb⟩ := hg.2 K hK
    ⟨Cf + Cg, add_pos hCf hCg, max hf_h hg_h, lt_of_lt_of_le hhf (le_max_left _ _),
      isEGBound_add hf.1 hg.1 hCf.le hCg.le hhf.le hhg.le hfb hgb⟩⟩
theorem ExtendedGevreyBeurling.add (hf : ExtendedGevreyBeurling τ σ f)
    (hg : ExtendedGevreyBeurling τ σ g) : ExtendedGevreyBeurling τ σ (f + g) :=
  ⟨hf.1.add hg.1, fun K hK h hh ↦ let ⟨Cf, hCf, hfb⟩ := hf.2 K hK h hh
    let ⟨Cg, hCg, hgb⟩ := hg.2 K hK h hh
    ⟨Cf + Cg, add_pos hCf hCg, by
      simpa only [max_self] using isEGBound_add hf.1 hg.1 hCf.le hCg.le hh.le hh.le hfb hgb⟩⟩
theorem CompactExtendedGevreyRoumieu.add (hf : CompactExtendedGevreyRoumieu τ σ f)
    (hg : CompactExtendedGevreyRoumieu τ σ g) : CompactExtendedGevreyRoumieu τ σ (f + g) :=
  ⟨hf.1.add hg.1, hf.2.add hg.2⟩
theorem CompactExtendedGevreyBeurling.add (hf : CompactExtendedGevreyBeurling τ σ f)
    (hg : CompactExtendedGevreyBeurling τ σ g) : CompactExtendedGevreyBeurling τ σ (f + g) :=
  ⟨hf.1.add hg.1, hf.2.add hg.2⟩
theorem ExtendedGevreyRoumieuInter.add (hf : ExtendedGevreyRoumieuInter σ f)
    (hg : ExtendedGevreyRoumieuInter σ g) : ExtendedGevreyRoumieuInter σ (f + g) :=
  fun τ hτ ↦ (hf τ hτ).add (hg τ hτ)
theorem ExtendedGevreyBeurlingInter.add (hf : ExtendedGevreyBeurlingInter σ f)
    (hg : ExtendedGevreyBeurlingInter σ g) : ExtendedGevreyBeurlingInter σ (f + g) :=
  fun τ hτ ↦ (hf τ hτ).add (hg τ hτ)
theorem CompactExtendedGevreyRoumieuInter.add (hf : CompactExtendedGevreyRoumieuInter σ f)
    (hg : CompactExtendedGevreyRoumieuInter σ g) : CompactExtendedGevreyRoumieuInter σ (f + g) :=
  ⟨hf.1.add hg.1, hf.2.add hg.2⟩
theorem CompactExtendedGevreyBeurlingInter.add (hf : CompactExtendedGevreyBeurlingInter σ f)
    (hg : CompactExtendedGevreyBeurlingInter σ g) :
    CompactExtendedGevreyBeurlingInter σ (f + g) := ⟨hf.1.add hg.1, hf.2.add hg.2⟩

theorem ExtendedGevreyRoumieu.sub (hf : ExtendedGevreyRoumieu τ σ f)
    (hg : ExtendedGevreyRoumieu τ σ g) : ExtendedGevreyRoumieu τ σ (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg
theorem ExtendedGevreyBeurling.sub (hf : ExtendedGevreyBeurling τ σ f)
    (hg : ExtendedGevreyBeurling τ σ g) : ExtendedGevreyBeurling τ σ (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg
theorem CompactExtendedGevreyRoumieu.sub (hf : CompactExtendedGevreyRoumieu τ σ f)
    (hg : CompactExtendedGevreyRoumieu τ σ g) : CompactExtendedGevreyRoumieu τ σ (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg
theorem CompactExtendedGevreyBeurling.sub (hf : CompactExtendedGevreyBeurling τ σ f)
    (hg : CompactExtendedGevreyBeurling τ σ g) : CompactExtendedGevreyBeurling τ σ (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg
theorem ExtendedGevreyRoumieuInter.sub (hf : ExtendedGevreyRoumieuInter σ f)
    (hg : ExtendedGevreyRoumieuInter σ g) : ExtendedGevreyRoumieuInter σ (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg
theorem ExtendedGevreyBeurlingInter.sub (hf : ExtendedGevreyBeurlingInter σ f)
    (hg : ExtendedGevreyBeurlingInter σ g) : ExtendedGevreyBeurlingInter σ (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg
theorem CompactExtendedGevreyRoumieuInter.sub (hf : CompactExtendedGevreyRoumieuInter σ f)
    (hg : CompactExtendedGevreyRoumieuInter σ g) : CompactExtendedGevreyRoumieuInter σ (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg
theorem CompactExtendedGevreyBeurlingInter.sub (hf : CompactExtendedGevreyBeurlingInter σ f)
    (hg : CompactExtendedGevreyBeurlingInter σ g) :
    CompactExtendedGevreyBeurlingInter σ (f - g) := sub_eq_add_neg f g ▸ hf.add hg.neg

end LinearOps

private lemma nat_le_rpow_of_one_le {σ : ℝ} (hσ : 1 ≤ σ) : ∀ n : ℕ, (n : ℝ) ≤ (n : ℝ) ^ σ
  | 0 => by simp [Real.zero_rpow (zero_lt_one.trans_le hσ).ne']
  | n + 1 => by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast n.succ_pos) hσ

private lemma rpow_add_le_rpow_of_one_le {σ : ℝ} (hσ : 1 ≤ σ) (j k : ℕ) :
    (j : ℝ) ^ σ + (k : ℝ) ^ σ ≤ ((j + k : ℕ) : ℝ) ^ σ := by
  rcases Nat.eq_zero_or_pos (j + k) with h0 | hn
  · obtain ⟨rfl, rfl⟩ : j = 0 ∧ k = 0 := ⟨by omega, by omega⟩
    simp [Real.zero_rpow (by linarith)]
  · have hn_pos : (0 : ℝ) < ((j + k : ℕ) : ℝ) := Nat.cast_pos.mpr hn
    have hsum : ((j : ℝ) / ((j + k : ℕ) : ℝ)) ^ σ + ((k : ℝ) / ((j + k : ℕ) : ℝ)) ^ σ ≤ 1 :=
      (add_le_add (Real.rpow_le_self_of_le_one (by positivity)
          ((div_le_one hn_pos).mpr (by exact_mod_cast Nat.le_add_right j k)) hσ)
        (Real.rpow_le_self_of_le_one (by positivity)
          ((div_le_one hn_pos).mpr (by exact_mod_cast Nat.le_add_left k j)) hσ)).trans_eq
        (by rw [← add_div, ← Nat.cast_add, div_self hn_pos.ne'])
    have hm := mul_le_mul_of_nonneg_right hsum (Real.rpow_nonneg hn_pos.le σ)
    rwa [add_mul, Real.div_rpow (Nat.cast_nonneg j) hn_pos.le,
      Real.div_rpow (Nat.cast_nonneg k) hn_pos.le,
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos hn_pos σ).ne',
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos hn_pos σ).ne', one_mul] at hm

private lemma rpow_half_le_of_one_le {σ : ℝ} (hσ : 1 ≤ σ) (j k : ℕ) :
    (2 : ℝ) ^ (1 - σ) * ((j + k : ℕ) : ℝ) ^ σ ≤ (j : ℝ) ^ σ + (k : ℝ) ^ σ := by
  have hc := (convexOn_rpow hσ).2 (by positivity : (0 : ℝ) ≤ j) (by positivity : (0 : ℝ) ≤ k)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hc
  rw [show (1 / 2 : ℝ) * j + (1 / 2 : ℝ) * k = (2 : ℝ)⁻¹ * ((j + k : ℕ) : ℝ) by push_cast; ring,
    Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow zero_le_two,
    ← Real.rpow_neg zero_le_two] at hc
  have hmul := mul_le_mul_of_nonneg_left hc zero_le_two
  rw [← mul_assoc, show (2 : ℝ) * (2 : ℝ) ^ (-σ) = (2 : ℝ) ^ (1 - σ) by
    rw [Real.rpow_sub zero_lt_two, Real.rpow_one, Real.rpow_neg zero_le_two,
      div_eq_mul_inv]] at hmul
  linarith

private lemma rpow_add_le_two_rpow_of_one_le {σ : ℝ} (hσ : 1 ≤ σ) (p s : ℕ) :
    ((p + s : ℕ) : ℝ) ^ σ ≤ (2 : ℝ) ^ (σ - 1) * ((p : ℝ) ^ σ + (s : ℝ) ^ σ) := by
  have h := mul_le_mul_of_nonneg_left (rpow_half_le_of_one_le hσ p s)
    (Real.rpow_nonneg zero_le_two (σ - 1))
  rwa [← mul_assoc, ← Real.rpow_add zero_lt_two, show (σ - 1) + (1 - σ) = 0 by ring,
    Real.rpow_zero, one_mul] at h

private lemma two_pow_le_two_rpow {σ : ℝ} (hσ : 1 ≤ σ) (n : ℕ) :
    (2 : ℝ) ^ n ≤ (2 : ℝ) ^ ((n : ℝ) ^ σ) :=
  (Real.rpow_natCast 2 n).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_le one_le_two (nat_le_rpow_of_one_le hσ n))

section MultiplicationProp24

variable {d : ℕ} {F : Type*} [NormedRing F] [NormedAlgebra ℝ F]
variable {τ σ : ℝ} {f g : (Fin d → ℝ) → F}

private lemma degree_add_sub_of_le {α β : MultiIndex d} (hβ : β ≤ α) :
    β.degree + (α - β).degree = α.degree := by
  have : β.degree ≤ α.degree := Finset.sum_le_sum fun j _ ↦ hβ j
  rw [MultiIndex.degree_sub hβ]; omega

private lemma norm_partialDerivVec_mul_le {Cf Cg H₁ H₂ : ℝ} (hτ : 0 < τ) (hσ : 1 ≤ σ)
    (hCf : 0 ≤ Cf) (hCg : 0 ≤ Cg) (hH₂ : 0 ≤ H₂) {x : Fin d → ℝ} (α : MultiIndex d)
    (hf : ContDiffAt ℝ α.degree f x) (hg : ContDiffAt ℝ α.degree g x)
    (hfb : ∀ β : MultiIndex d, β ≤ α → ‖partialDerivVec ℝ β f x‖ ≤
      Cf * H₁ ^ ((β.degree : ℝ) ^ σ) * extendedGevreyM τ σ β.degree)
    (hgb : ∀ γ : MultiIndex d, γ ≤ α → ‖partialDerivVec ℝ γ g x‖ ≤
      Cg * H₁ ^ ((γ.degree : ℝ) ^ σ) * extendedGevreyM τ σ γ.degree)
    (hpow : ∀ β : MultiIndex d, β ≤ α →
      H₁ ^ ((β.degree : ℝ) ^ σ) * H₁ ^ (((α - β).degree : ℝ) ^ σ) ≤ H₂ ^ ((α.degree : ℝ) ^ σ)) :
    ‖partialDerivVec ℝ α (f * g) x‖ ≤ (2 : ℝ) ^ α.degree *
      (Cf * Cg * H₂ ^ ((α.degree : ℝ) ^ σ) * extendedGevreyM τ σ α.degree) := by
  have hW := extendedGevreyM_isWeightSeq hτ hσ
  rw [partialDerivVec_mul α hf hg]
  calc ‖∑ β ∈ MultiIndex.iicFinset α,
          (α.choose β : ℝ) • (partialDerivVec ℝ β f x * partialDerivVec ℝ (α - β) g x)‖
      ≤ ∑ β ∈ MultiIndex.iicFinset α,
          ‖(α.choose β : ℝ) • (partialDerivVec ℝ β f x * partialDerivVec ℝ (α - β) g x)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ β ∈ MultiIndex.iicFinset α, (α.choose β : ℝ) *
          (Cf * Cg * H₂ ^ ((α.degree : ℝ) ^ σ) * extendedGevreyM τ σ α.degree) := by
        refine Finset.sum_le_sum fun β hβ ↦ ?_
        have hβle := MultiIndex.mem_iicFinset_iff.mp hβ
        have hMmul : extendedGevreyM τ σ β.degree * extendedGevreyM τ σ (α - β).degree ≤
            extendedGevreyM τ σ α.degree := by
          rw [← degree_add_sub_of_le hβle]; exact hW.mul_le_add _ _
        have hprod := mul_le_mul (hfb β hβle) (hgb (α - β) fun j ↦ Nat.sub_le _ _)
          (norm_nonneg _) ((norm_nonneg _).trans (hfb β hβle))
        have hpm : H₁ ^ ((β.degree : ℝ) ^ σ) * H₁ ^ (((α - β).degree : ℝ) ^ σ) *
            (extendedGevreyM τ σ β.degree * extendedGevreyM τ σ (α - β).degree) ≤
            H₂ ^ ((α.degree : ℝ) ^ σ) * extendedGevreyM τ σ α.degree :=
          mul_le_mul (hpow β hβle) hMmul
            (mul_nonneg (extendedGevreyM_pos _ _ _).le (extendedGevreyM_pos _ _ _).le)
            (Real.rpow_nonneg hH₂ _)
        rw [norm_smul, Real.norm_natCast]
        refine mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ?_) (Nat.cast_nonneg _)
        exact (hprod.trans_eq (by ring)).trans
          ((mul_le_mul_of_nonneg_left hpm (mul_nonneg hCf hCg)).trans_eq (by ring))
    _ = (2 : ℝ) ^ α.degree *
          (Cf * Cg * H₂ ^ ((α.degree : ℝ) ^ σ) * extendedGevreyM τ σ α.degree) := by
        rw [← Finset.sum_mul, show (∑ β ∈ MultiIndex.iicFinset α, (α.choose β : ℝ)) =
          (2 : ℝ) ^ α.degree from mod_cast MultiIndex.sum_iicFinset_choose α]

/-- Proposition 2.4 `i)`: $\mathcal{E}_{\{\tau,\sigma\}}(\mathbb{R}^d)$ is closed under
pointwise multiplication for $\tau > 0$ and $\sigma \ge 1$. -/
theorem ExtendedGevreyRoumieu.mul (hτ : 0 < τ) (hσ : 1 ≤ σ)
    (hf : ExtendedGevreyRoumieu τ σ f) (hg : ExtendedGevreyRoumieu τ σ g) :
    ExtendedGevreyRoumieu τ σ (f * g) := by
  refine ⟨hf.1.mul hg.1, fun K hK ↦ ?_⟩
  obtain ⟨Cf, hCf, hf_h, hhf, hfb⟩ := hf.2 K hK
  obtain ⟨Cg, hCg, hg_h, hhg, hgb⟩ := hg.2 K hK
  let H : ℝ := max (max hf_h hg_h) 1
  have hH1 : 1 ≤ H := le_max_right _ _
  have hH0 : 0 < H := zero_lt_one.trans_le hH1
  refine ⟨Cf * Cg, mul_pos hCf hCg, 2 * H, by positivity, fun α x hx ↦ ?_⟩
  have hbd := norm_partialDerivVec_mul_le (H₁ := H) (H₂ := H) hτ hσ hCf.le hCg.le hH0.le α
    (hf.1.contDiffAt.of_le (by simp)) (hg.1.contDiffAt.of_le (by simp))
    (fun β _ ↦ (hfb β x hx).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hhf.le ((le_max_left _ _).trans (le_max_left _ _))
        (Real.rpow_nonneg (Nat.cast_nonneg _) σ)) hCf.le) (extendedGevreyM_pos _ _ _).le))
    (fun γ _ ↦ (hgb γ x hx).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hhg.le ((le_max_right _ _).trans (le_max_left _ _))
        (Real.rpow_nonneg (Nat.cast_nonneg _) σ)) hCg.le) (extendedGevreyM_pos _ _ _).le))
    (fun β hβ ↦ (Real.rpow_add hH0 _ _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hH1
      (by simpa only [degree_add_sub_of_le hβ] using
        rpow_add_le_rpow_of_one_le hσ β.degree (α - β).degree)))
  have hM := (extendedGevreyM_pos τ σ α.degree).le
  exact (hbd.trans (mul_le_mul_of_nonneg_right (two_pow_le_two_rpow hσ α.degree)
    (mul_nonneg (mul_nonneg (mul_nonneg hCf.le hCg.le) (Real.rpow_nonneg hH0.le _)) hM))).trans_eq
    (by rw [Real.mul_rpow zero_le_two hH0.le]; ring)

/-- Proposition 2.4 `i)`: $\mathcal{E}_{(\tau,\sigma)}(\mathbb{R}^d)$ is closed under
pointwise multiplication for $\tau > 0$ and $\sigma \ge 1$. -/
theorem ExtendedGevreyBeurling.mul (hτ : 0 < τ) (hσ : 1 ≤ σ)
    (hf : ExtendedGevreyBeurling τ σ f) (hg : ExtendedGevreyBeurling τ σ g) :
    ExtendedGevreyBeurling τ σ (f * g) := by
  refine ⟨hf.1.mul hg.1, fun K hK h hh ↦ ?_⟩
  let h₁ : ℝ := (min h 1 / 2) ^ ((2 : ℝ) ^ (σ - 1))
  have hm : 0 < min h 1 / 2 := div_pos (lt_min hh zero_lt_one) two_pos
  have hh₁ : 0 < h₁ := Real.rpow_pos_of_pos hm _
  have hh₁1 : h₁ ≤ 1 := Real.rpow_le_one hm.le (by linarith [min_le_right h 1]) (by positivity)
  obtain ⟨Cf, hCf, hfb⟩ := hf.2 K hK h₁ hh₁
  obtain ⟨Cg, hCg, hgb⟩ := hg.2 K hK h₁ hh₁
  refine ⟨Cf * Cg, mul_pos hCf hCg, fun α x hx ↦ ?_⟩
  have hhalf : h₁ ^ ((2 : ℝ) ^ (1 - σ)) = min h 1 / 2 := by
    dsimp only [h₁]
    rw [← Real.rpow_mul hm.le, ← Real.rpow_add zero_lt_two,
      show (σ - 1) + (1 - σ) = 0 by ring, Real.rpow_zero, Real.rpow_one]
  have hbd := norm_partialDerivVec_mul_le (H₁ := h₁) (H₂ := min h 1 / 2) hτ hσ hCf.le hCg.le
    hm.le α (hf.1.contDiffAt.of_le (by simp)) (hg.1.contDiffAt.of_le (by simp))
    (fun β _ ↦ hfb β x hx) (fun γ _ ↦ hgb γ x hx) (fun β hβ ↦
      (Real.rpow_add hh₁ _ _).symm.trans_le ((Real.rpow_le_rpow_of_exponent_ge hh₁ hh₁1
        (by simpa only [degree_add_sub_of_le hβ] using
          rpow_half_le_of_one_le hσ β.degree (α - β).degree)).trans_eq
        (by rw [Real.rpow_mul hh₁.le, hhalf])))
  have h2pow : (2 : ℝ) ^ α.degree * (min h 1 / 2) ^ ((α.degree : ℝ) ^ σ) ≤
      h ^ ((α.degree : ℝ) ^ σ) :=
    (mul_le_mul (two_pow_le_two_rpow hσ α.degree) (Real.rpow_le_rpow hm.le
      (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two)
      (Real.rpow_nonneg (Nat.cast_nonneg _) σ)) (by positivity) (by positivity)).trans_eq
      (by rw [← Real.mul_rpow zero_le_two (by positivity), mul_div_cancel₀ _ two_ne_zero])
  exact (hbd.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h2pow (mul_nonneg hCf.le hCg.le))
    (extendedGevreyM_pos τ σ α.degree).le)

theorem CompactExtendedGevreyRoumieu.mul_left (hτ : 0 < τ) (hσ : 1 ≤ σ)
    (hf : ExtendedGevreyRoumieu τ σ f) (hg : CompactExtendedGevreyRoumieu τ σ g) :
    CompactExtendedGevreyRoumieu τ σ (f * g) := ⟨hg.1.mul_left, hf.mul hτ hσ hg.2⟩
theorem CompactExtendedGevreyRoumieu.mul_right (hτ : 0 < τ) (hσ : 1 ≤ σ)
    (hf : CompactExtendedGevreyRoumieu τ σ f) (hg : ExtendedGevreyRoumieu τ σ g) :
    CompactExtendedGevreyRoumieu τ σ (f * g) := ⟨hf.1.mul_right, hf.2.mul hτ hσ hg⟩
theorem CompactExtendedGevreyRoumieu.mul (hτ : 0 < τ) (hσ : 1 ≤ σ)
    (hf : CompactExtendedGevreyRoumieu τ σ f) (hg : CompactExtendedGevreyRoumieu τ σ g) :
    CompactExtendedGevreyRoumieu τ σ (f * g) := hf.mul_right hτ hσ hg.2
theorem CompactExtendedGevreyBeurling.mul_left (hτ : 0 < τ) (hσ : 1 ≤ σ)
    (hf : ExtendedGevreyBeurling τ σ f) (hg : CompactExtendedGevreyBeurling τ σ g) :
    CompactExtendedGevreyBeurling τ σ (f * g) := ⟨hg.1.mul_left, hf.mul hτ hσ hg.2⟩
theorem CompactExtendedGevreyBeurling.mul_right (hτ : 0 < τ) (hσ : 1 ≤ σ)
    (hf : CompactExtendedGevreyBeurling τ σ f) (hg : ExtendedGevreyBeurling τ σ g) :
    CompactExtendedGevreyBeurling τ σ (f * g) := ⟨hf.1.mul_right, hf.2.mul hτ hσ hg⟩
theorem CompactExtendedGevreyBeurling.mul (hτ : 0 < τ) (hσ : 1 ≤ σ)
    (hf : CompactExtendedGevreyBeurling τ σ f) (hg : CompactExtendedGevreyBeurling τ σ g) :
    CompactExtendedGevreyBeurling τ σ (f * g) := hf.mul_right hτ hσ hg.2
theorem ExtendedGevreyRoumieuInter.mul (hσ : 1 ≤ σ)
    (hf : ExtendedGevreyRoumieuInter σ f) (hg : ExtendedGevreyRoumieuInter σ g) :
    ExtendedGevreyRoumieuInter σ (f * g) := fun τ hτ ↦ (hf τ hτ).mul hτ hσ (hg τ hτ)
theorem ExtendedGevreyBeurlingInter.mul (hσ : 1 ≤ σ)
    (hf : ExtendedGevreyBeurlingInter σ f) (hg : ExtendedGevreyBeurlingInter σ g) :
    ExtendedGevreyBeurlingInter σ (f * g) := fun τ hτ ↦ (hf τ hτ).mul hτ hσ (hg τ hτ)
theorem CompactExtendedGevreyRoumieuInter.mul (hσ : 1 ≤ σ)
    (hf : CompactExtendedGevreyRoumieuInter σ f) (hg : CompactExtendedGevreyRoumieuInter σ g) :
    CompactExtendedGevreyRoumieuInter σ (f * g) := ⟨hf.1.mul_right, hf.2.mul hσ hg.2⟩
theorem CompactExtendedGevreyBeurlingInter.mul (hσ : 1 ≤ σ)
    (hf : CompactExtendedGevreyBeurlingInter σ f) (hg : CompactExtendedGevreyBeurlingInter σ g) :
    CompactExtendedGevreyBeurlingInter σ (f * g) := ⟨hf.1.mul_right, hf.2.mul hσ hg.2⟩

end MultiplicationProp24

section DifferentiationProp24

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {τ σ : ℝ} {f : (Fin d → ℝ) → F}

private lemma contDiff_partialDerivVec (hf : ContDiff ℝ ∞ f) (γ : MultiIndex d) :
    ContDiff ℝ ∞ (partialDerivVec ℝ γ f) :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin γ.degree ↦ Fin d → ℝ) F
    (fun k ↦ Pi.single (γ.coordFun k) (1 : ℝ))).contDiff.comp
    (hf.iteratedFDeriv_right (m := (⊤ : ℕ∞)) (by simp))

theorem hasCompactSupport_partialDerivVec (hf : HasCompactSupport f) (γ : MultiIndex d) :
    HasCompactSupport (partialDerivVec ℝ γ f) :=
  (show partialDerivVec ℝ γ f = (fun L : (Fin d → ℝ) [×γ.degree]→L[ℝ] F ↦
      L (fun k ↦ Pi.single (γ.coordFun k) 1)) ∘ iteratedFDeriv ℝ γ.degree f from
    funext (partialDerivVec_def ℝ γ f)) ▸ (hf.iteratedFDeriv γ.degree).comp_left (zero_apply _)

private lemma extendedGevreyM_shift_le (hτ : 0 < τ) (hσ : 1 ≤ σ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ p s : ℕ, extendedGevreyM τ σ (p + s) ≤
      (B ^ s) ^ (((p + s : ℕ) : ℝ) ^ σ) * extendedGevreyM τ σ p := by
  obtain ⟨B₀, _, hB₀⟩ := extendedGevreyM_moderate_growth_prime hτ hσ
  refine ⟨max B₀ 1, le_max_right _ _, fun p s ↦ ?_⟩
  induction s with
  | zero => simp
  | succ s ih =>
    have hB1 : 1 ≤ max B₀ 1 := le_max_right _ _
    have hexp : (((p + s : ℕ) : ℝ) ^ σ) ≤ (((p + (s + 1) : ℕ) : ℝ) ^ σ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.le_succ (p + s)) (by linarith)
    have hstep₀ : extendedGevreyM τ σ (p + (s + 1)) ≤
        B₀ ^ (((p + s : ℕ) : ℝ) ^ σ) * extendedGevreyM τ σ (p + s) := by
      simpa only [add_assoc] using hB₀ (p + s)
    have hstep := hstep₀.trans (mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow (by positivity) (le_max_left _ _) (by positivity)).trans
        (Real.rpow_le_rpow_of_exponent_le hB1 hexp)) (extendedGevreyM_pos _ _ _).le)
    have ih' := ih.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (n := s) hB1) hexp)
      (extendedGevreyM_pos τ σ p).le)
    refine hstep.trans ((mul_le_mul_of_nonneg_left ih' (by positivity)).trans_eq ?_)
    rw [← mul_assoc, ← Real.mul_rpow (by positivity) (by positivity), pow_succ']

/-- Proposition 2.4 `ii)`: $\mathcal{E}_{\{\tau,\sigma\}}(\mathbb{R}^d)$ is closed under
finite-order partial differentiation for $\tau > 0$ and $\sigma \ge 1$. -/
theorem ExtendedGevreyRoumieu.partialDerivVec (hτ : 0 < τ) (hσ : 1 ≤ σ)
    (hf : ExtendedGevreyRoumieu τ σ f) (γ : MultiIndex d) :
    ExtendedGevreyRoumieu τ σ (_root_.partialDerivVec ℝ γ f) := by
  obtain ⟨B, hB1, hshift⟩ := extendedGevreyM_shift_le (τ := τ) hτ hσ
  refine ⟨contDiff_partialDerivVec hf.1 γ, fun K hK ↦ ?_⟩
  obtain ⟨C, hC, h₀, hh₀, hbd⟩ := hf.2 K hK
  let H : ℝ := max h₀ 1 * B ^ γ.degree
  have hH1 : 1 ≤ H := one_le_mul_of_one_le_of_one_le (le_max_right _ _) (one_le_pow₀ hB1)
  let h₁ : ℝ := H ^ ((2 : ℝ) ^ (σ - 1))
  have hh₁1 : 1 ≤ h₁ := Real.one_le_rpow hH1 (by positivity)
  refine ⟨C * h₁ ^ ((γ.degree : ℝ) ^ σ), mul_pos hC (by positivity), h₁,
    zero_lt_one.trans_le hh₁1, fun α x hx ↦ ?_⟩
  rw [← partialDerivVec_add_index α γ (hf.1.contDiffAt.of_le (by simp))]
  have hbound := hbd (α + γ) x hx
  rw [MultiIndex.degree_add] at hbound
  have hH_pow : H ^ (((α.degree + γ.degree : ℕ) : ℝ) ^ σ) ≤
      h₁ ^ ((γ.degree : ℝ) ^ σ) * h₁ ^ ((α.degree : ℝ) ^ σ) :=
    (Real.rpow_le_rpow_of_exponent_le hH1 (rpow_add_le_two_rpow_of_one_le hσ _ _)).trans_eq
      (by rw [Real.rpow_mul (zero_lt_one.trans_le hH1).le,
        Real.rpow_add (zero_lt_one.trans_le hh₁1), mul_comm])
  have hh₀_le := Real.rpow_le_rpow hh₀.le (le_max_left h₀ 1)
    (Real.rpow_nonneg (Nat.cast_nonneg (α.degree + γ.degree)) σ)
  have h1 : C * h₀ ^ (((α.degree + γ.degree : ℕ) : ℝ) ^ σ) *
      extendedGevreyM τ σ (α.degree + γ.degree) ≤
      C * H ^ (((α.degree + γ.degree : ℕ) : ℝ) ^ σ) * extendedGevreyM τ σ α.degree :=
    (mul_le_mul (mul_le_mul_of_nonneg_left hh₀_le hC.le) (hshift α.degree γ.degree)
      (extendedGevreyM_pos _ _ _).le (by positivity)).trans_eq (by
      rw [mul_assoc C, ← mul_assoc ((max h₀ 1) ^ _),
        ← Real.mul_rpow (by positivity) (by positivity), mul_assoc])
  exact hbound.trans (h1.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hH_pow hC.le) (extendedGevreyM_pos _ _ _).le).trans_eq (by ring)))

/-- Proposition 2.4 `ii)`: $\mathcal{E}_{(\tau,\sigma)}(\mathbb{R}^d)$ is closed under
finite-order partial differentiation for $\tau > 0$ and $\sigma \ge 1$. -/
theorem ExtendedGevreyBeurling.partialDerivVec (hτ : 0 < τ) (hσ : 1 ≤ σ)
    (hf : ExtendedGevreyBeurling τ σ f) (γ : MultiIndex d) :
    ExtendedGevreyBeurling τ σ (_root_.partialDerivVec ℝ γ f) := by
  obtain ⟨B, hB1, hshift⟩ := extendedGevreyM_shift_le (τ := τ) hτ hσ
  refine ⟨contDiff_partialDerivVec hf.1 γ, fun K hK h hh ↦ ?_⟩
  let h₁ : ℝ := min h 1 / B ^ γ.degree
  have hBpow : 1 ≤ B ^ γ.degree := one_le_pow₀ hB1
  have hh₁ : 0 < h₁ := div_pos (lt_min hh zero_lt_one) (zero_lt_one.trans_le hBpow)
  obtain ⟨C, hC, hbd⟩ := hf.2 K hK h₁ hh₁
  refine ⟨C, hC, fun α x hx ↦ ?_⟩
  rw [← partialDerivVec_add_index α γ (hf.1.contDiffAt.of_le (by simp))]
  have hbound := hbd (α + γ) x hx
  rw [MultiIndex.degree_add] at hbound
  have hexp : (α.degree : ℝ) ^ σ ≤ ((α.degree + γ.degree : ℕ) : ℝ) ^ σ :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.le_add_right _ _) (by linarith)
  have hmin : (min h 1) ^ (((α.degree + γ.degree : ℕ) : ℝ) ^ σ) ≤ h ^ ((α.degree : ℝ) ^ σ) :=
    (Real.rpow_le_rpow_of_exponent_ge (lt_min hh zero_lt_one) (min_le_right _ _) hexp).trans
      (Real.rpow_le_rpow (lt_min hh zero_lt_one).le (min_le_left _ _) (by positivity))
  have h1 : C * h₁ ^ (((α.degree + γ.degree : ℕ) : ℝ) ^ σ) *
      extendedGevreyM τ σ (α.degree + γ.degree) ≤
      C * (min h 1) ^ (((α.degree + γ.degree : ℕ) : ℝ) ^ σ) * extendedGevreyM τ σ α.degree :=
    (mul_le_mul_of_nonneg_left (hshift α.degree γ.degree) (by positivity)).trans_eq (by
      rw [mul_assoc C, ← mul_assoc (h₁ ^ _),
        ← Real.mul_rpow hh₁.le (zero_lt_one.trans_le hBpow).le,
        div_mul_cancel₀ _ (by positivity), mul_assoc])
  exact hbound.trans (h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmin hC.le)
    (extendedGevreyM_pos _ _ _).le))

theorem CompactExtendedGevreyRoumieu.partialDerivVec (hτ : 0 < τ) (hσ : 1 ≤ σ)
    (hf : CompactExtendedGevreyRoumieu τ σ f) (γ : MultiIndex d) :
    CompactExtendedGevreyRoumieu τ σ (_root_.partialDerivVec ℝ γ f) :=
  ⟨hasCompactSupport_partialDerivVec hf.1 γ, hf.2.partialDerivVec hτ hσ γ⟩
theorem CompactExtendedGevreyBeurling.partialDerivVec (hτ : 0 < τ) (hσ : 1 ≤ σ)
    (hf : CompactExtendedGevreyBeurling τ σ f) (γ : MultiIndex d) :
    CompactExtendedGevreyBeurling τ σ (_root_.partialDerivVec ℝ γ f) :=
  ⟨hasCompactSupport_partialDerivVec hf.1 γ, hf.2.partialDerivVec hτ hσ γ⟩
theorem ExtendedGevreyRoumieuInter.partialDerivVec (hσ : 1 ≤ σ)
    (hf : ExtendedGevreyRoumieuInter σ f) (γ : MultiIndex d) :
    ExtendedGevreyRoumieuInter σ (_root_.partialDerivVec ℝ γ f) :=
  fun τ hτ ↦ (hf τ hτ).partialDerivVec hτ hσ γ
theorem ExtendedGevreyBeurlingInter.partialDerivVec (hσ : 1 ≤ σ)
    (hf : ExtendedGevreyBeurlingInter σ f) (γ : MultiIndex d) :
    ExtendedGevreyBeurlingInter σ (_root_.partialDerivVec ℝ γ f) :=
  fun τ hτ ↦ (hf τ hτ).partialDerivVec hτ hσ γ
theorem CompactExtendedGevreyRoumieuInter.partialDerivVec (hσ : 1 ≤ σ)
    (hf : CompactExtendedGevreyRoumieuInter σ f) (γ : MultiIndex d) :
    CompactExtendedGevreyRoumieuInter σ (_root_.partialDerivVec ℝ γ f) :=
  ⟨hasCompactSupport_partialDerivVec hf.1 γ, hf.2.partialDerivVec hσ γ⟩
theorem CompactExtendedGevreyBeurlingInter.partialDerivVec (hσ : 1 ≤ σ)
    (hf : CompactExtendedGevreyBeurlingInter σ f) (γ : MultiIndex d) :
    CompactExtendedGevreyBeurlingInter σ (_root_.partialDerivVec ℝ γ f) :=
  ⟨hasCompactSupport_partialDerivVec hf.1 γ, hf.2.partialDerivVec hσ γ⟩

theorem ExtendedGevreyRoumieu.iteratedDeriv_fun1D (hτ : 0 < τ) (hσ : 1 ≤ σ) {f : ℝ → F}
    (hf : ExtendedGevreyRoumieu τ σ (fun1D f)) (k : ℕ) :
    ExtendedGevreyRoumieu τ σ (fun1D (iteratedDeriv k f)) :=
  (fun1D_iteratedDeriv k f).symm ▸ hf.partialDerivVec hτ hσ (fun _ ↦ k)
theorem ExtendedGevreyBeurling.iteratedDeriv_fun1D (hτ : 0 < τ) (hσ : 1 ≤ σ) {f : ℝ → F}
    (hf : ExtendedGevreyBeurling τ σ (fun1D f)) (k : ℕ) :
    ExtendedGevreyBeurling τ σ (fun1D (iteratedDeriv k f)) :=
  (fun1D_iteratedDeriv k f).symm ▸ hf.partialDerivVec hτ hσ (fun _ ↦ k)
theorem CompactExtendedGevreyRoumieu.iteratedDeriv_fun1D (hτ : 0 < τ) (hσ : 1 ≤ σ) {f : ℝ → F}
    (hf : CompactExtendedGevreyRoumieu τ σ (fun1D f)) (k : ℕ) :
    CompactExtendedGevreyRoumieu τ σ (fun1D (iteratedDeriv k f)) :=
  (fun1D_iteratedDeriv k f).symm ▸ hf.partialDerivVec hτ hσ (fun _ ↦ k)
theorem CompactExtendedGevreyBeurling.iteratedDeriv_fun1D (hτ : 0 < τ) (hσ : 1 ≤ σ) {f : ℝ → F}
    (hf : CompactExtendedGevreyBeurling τ σ (fun1D f)) (k : ℕ) :
    CompactExtendedGevreyBeurling τ σ (fun1D (iteratedDeriv k f)) :=
  (fun1D_iteratedDeriv k f).symm ▸ hf.partialDerivVec hτ hσ (fun _ ↦ k)
theorem ExtendedGevreyRoumieuInter.iteratedDeriv_fun1D (hσ : 1 ≤ σ) {f : ℝ → F}
    (hf : ExtendedGevreyRoumieuInter σ (fun1D f)) (k : ℕ) :
    ExtendedGevreyRoumieuInter σ (fun1D (iteratedDeriv k f)) :=
  fun τ hτ ↦ (hf τ hτ).iteratedDeriv_fun1D hτ hσ k
theorem ExtendedGevreyBeurlingInter.iteratedDeriv_fun1D (hσ : 1 ≤ σ) {f : ℝ → F}
    (hf : ExtendedGevreyBeurlingInter σ (fun1D f)) (k : ℕ) :
    ExtendedGevreyBeurlingInter σ (fun1D (iteratedDeriv k f)) :=
  fun τ hτ ↦ (hf τ hτ).iteratedDeriv_fun1D hτ hσ k
theorem CompactExtendedGevreyRoumieuInter.iteratedDeriv_fun1D (hσ : 1 ≤ σ) {f : ℝ → F}
    (hf : CompactExtendedGevreyRoumieuInter σ (fun1D f)) (k : ℕ) :
    CompactExtendedGevreyRoumieuInter σ (fun1D (iteratedDeriv k f)) :=
  (fun1D_iteratedDeriv k f).symm ▸ hf.partialDerivVec hσ (fun _ ↦ k)
theorem CompactExtendedGevreyBeurlingInter.iteratedDeriv_fun1D (hσ : 1 ≤ σ) {f : ℝ → F}
    (hf : CompactExtendedGevreyBeurlingInter σ (fun1D f)) (k : ℕ) :
    CompactExtendedGevreyBeurlingInter σ (fun1D (iteratedDeriv k f)) :=
  (fun1D_iteratedDeriv k f).symm ▸ hf.partialDerivVec hσ (fun _ ↦ k)

end DifferentiationProp24

section AffineInvarianceProp24

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {τ σ : ℝ} {f : (Fin d → ℝ) → F}

theorem partialDerivVec_comp_add_right (a : Fin d → ℝ) (α : MultiIndex d)
    (f : (Fin d → ℝ) → F) (x : Fin d → ℝ) :
    partialDerivVec ℝ α (fun z ↦ f (z + a)) x = partialDerivVec ℝ α f (x + a) := by
  rw [partialDerivVec_def, iteratedFDeriv_comp_add_right, partialDerivVec_def]

theorem partialDerivVec_comp_sub_right (a : Fin d → ℝ) (α : MultiIndex d)
    (f : (Fin d → ℝ) → F) (x : Fin d → ℝ) :
    partialDerivVec ℝ α (fun z ↦ f (z - a)) x = partialDerivVec ℝ α f (x - a) := by
  rw [partialDerivVec_def, iteratedFDeriv_comp_sub, partialDerivVec_def]

theorem partialDerivVec_comp_smul (c : ℝ) (α : MultiIndex d)
    (f : (Fin d → ℝ) → F) (x : Fin d → ℝ) :
    partialDerivVec ℝ α (fun z ↦ f (c • z)) x = c ^ α.degree • partialDerivVec ℝ α f (c • x) := by
  rw [partialDerivVec_def, TauCeti.iteratedFDeriv_comp_const_smul_apply, smul_apply,
    partialDerivVec_def]

/-- Proposition 2.4 `iv)` (translation) in $\mathcal{E}_{\{\tau,\sigma\}}(\mathbb{R}^d)$. -/
theorem ExtendedGevreyRoumieu.comp_add_right (hf : ExtendedGevreyRoumieu τ σ f) (a : Fin d → ℝ) :
    ExtendedGevreyRoumieu τ σ (fun x ↦ f (x + a)) :=
  ⟨hf.1.comp (contDiff_id.add contDiff_const), fun K hK ↦
    let ⟨C, hC, h, hh, hbd⟩ := hf.2 ((· + a) '' K) (hK.image (continuous_id.add continuous_const))
    ⟨C, hC, h, hh, fun α x hx ↦
      (partialDerivVec_comp_add_right a α f x).symm ▸ hbd α (x + a) ⟨x, hx, rfl⟩⟩⟩

/-- Proposition 2.4 `iv)` (translation) in $\mathcal{E}_{(\tau,\sigma)}(\mathbb{R}^d)$. -/
theorem ExtendedGevreyBeurling.comp_add_right (hf : ExtendedGevreyBeurling τ σ f)
    (a : Fin d → ℝ) : ExtendedGevreyBeurling τ σ (fun x ↦ f (x + a)) :=
  ⟨hf.1.comp (contDiff_id.add contDiff_const), fun K hK h hh ↦
    let ⟨C, hC, hbd⟩ := hf.2 ((· + a) '' K) (hK.image (continuous_id.add continuous_const)) h hh
    ⟨C, hC, fun α x hx ↦
      (partialDerivVec_comp_add_right a α f x).symm ▸ hbd α (x + a) ⟨x, hx, rfl⟩⟩⟩

theorem ExtendedGevreyRoumieu.comp_sub_right (hf : ExtendedGevreyRoumieu τ σ f) (a : Fin d → ℝ) :
    ExtendedGevreyRoumieu τ σ (fun x ↦ f (x - a)) := by
  simpa only [sub_eq_add_neg] using hf.comp_add_right (-a)
theorem ExtendedGevreyBeurling.comp_sub_right (hf : ExtendedGevreyBeurling τ σ f)
    (a : Fin d → ℝ) : ExtendedGevreyBeurling τ σ (fun x ↦ f (x - a)) := by
  simpa only [sub_eq_add_neg] using hf.comp_add_right (-a)
theorem CompactExtendedGevreyRoumieu.comp_add_right (hf : CompactExtendedGevreyRoumieu τ σ f)
    (a : Fin d → ℝ) : CompactExtendedGevreyRoumieu τ σ (fun x ↦ f (x + a)) :=
  ⟨hf.1.comp_homeomorph (Homeomorph.addRight a), hf.2.comp_add_right a⟩
theorem CompactExtendedGevreyRoumieu.comp_sub_right (hf : CompactExtendedGevreyRoumieu τ σ f)
    (a : Fin d → ℝ) : CompactExtendedGevreyRoumieu τ σ (fun x ↦ f (x - a)) := by
  simpa only [sub_eq_add_neg] using hf.comp_add_right (-a)
theorem CompactExtendedGevreyBeurling.comp_add_right (hf : CompactExtendedGevreyBeurling τ σ f)
    (a : Fin d → ℝ) : CompactExtendedGevreyBeurling τ σ (fun x ↦ f (x + a)) :=
  ⟨hf.1.comp_homeomorph (Homeomorph.addRight a), hf.2.comp_add_right a⟩
theorem CompactExtendedGevreyBeurling.comp_sub_right (hf : CompactExtendedGevreyBeurling τ σ f)
    (a : Fin d → ℝ) : CompactExtendedGevreyBeurling τ σ (fun x ↦ f (x - a)) := by
  simpa only [sub_eq_add_neg] using hf.comp_add_right (-a)
theorem ExtendedGevreyRoumieuInter.comp_add_right (hf : ExtendedGevreyRoumieuInter σ f)
    (a : Fin d → ℝ) : ExtendedGevreyRoumieuInter σ (fun x ↦ f (x + a)) :=
  fun τ hτ ↦ (hf τ hτ).comp_add_right a
theorem ExtendedGevreyRoumieuInter.comp_sub_right (hf : ExtendedGevreyRoumieuInter σ f)
    (a : Fin d → ℝ) : ExtendedGevreyRoumieuInter σ (fun x ↦ f (x - a)) :=
  fun τ hτ ↦ (hf τ hτ).comp_sub_right a
theorem ExtendedGevreyBeurlingInter.comp_add_right (hf : ExtendedGevreyBeurlingInter σ f)
    (a : Fin d → ℝ) : ExtendedGevreyBeurlingInter σ (fun x ↦ f (x + a)) :=
  fun τ hτ ↦ (hf τ hτ).comp_add_right a
theorem ExtendedGevreyBeurlingInter.comp_sub_right (hf : ExtendedGevreyBeurlingInter σ f)
    (a : Fin d → ℝ) : ExtendedGevreyBeurlingInter σ (fun x ↦ f (x - a)) :=
  fun τ hτ ↦ (hf τ hτ).comp_sub_right a
theorem CompactExtendedGevreyRoumieuInter.comp_add_right
    (hf : CompactExtendedGevreyRoumieuInter σ f) (a : Fin d → ℝ) :
    CompactExtendedGevreyRoumieuInter σ (fun x ↦ f (x + a)) :=
  ⟨hf.1.comp_homeomorph (Homeomorph.addRight a), hf.2.comp_add_right a⟩
theorem CompactExtendedGevreyRoumieuInter.comp_sub_right
    (hf : CompactExtendedGevreyRoumieuInter σ f) (a : Fin d → ℝ) :
    CompactExtendedGevreyRoumieuInter σ (fun x ↦ f (x - a)) := by
  simpa only [sub_eq_add_neg] using hf.comp_add_right (-a)
theorem CompactExtendedGevreyBeurlingInter.comp_add_right
    (hf : CompactExtendedGevreyBeurlingInter σ f) (a : Fin d → ℝ) :
    CompactExtendedGevreyBeurlingInter σ (fun x ↦ f (x + a)) :=
  ⟨hf.1.comp_homeomorph (Homeomorph.addRight a), hf.2.comp_add_right a⟩
theorem CompactExtendedGevreyBeurlingInter.comp_sub_right
    (hf : CompactExtendedGevreyBeurlingInter σ f) (a : Fin d → ℝ) :
    CompactExtendedGevreyBeurlingInter σ (fun x ↦ f (x - a)) := by
  simpa only [sub_eq_add_neg] using hf.comp_add_right (-a)

private lemma isEGBound_comp_smul {C h : ℝ} {K : Set (Fin d → ℝ)} (hσ : 1 ≤ σ) (c : ℝ)
    (hh : 0 ≤ h) (hbd : IsEGBound τ σ C h ((fun x ↦ c • x) '' K) f) :
    IsEGBound τ σ C (max |c| 1 * h) K (fun x ↦ f (c • x)) := fun α x hx ↦ by
  rw [partialDerivVec_comp_smul, norm_smul, Real.norm_eq_abs, abs_pow]
  have hcpow : |c| ^ α.degree ≤ (max |c| 1) ^ ((α.degree : ℝ) ^ σ) :=
    (pow_le_pow_left₀ (abs_nonneg c) (le_max_left _ _) _).trans
      ((Real.rpow_natCast (max |c| 1) α.degree).symm.trans_le
        (Real.rpow_le_rpow_of_exponent_le (le_max_right _ _) (nat_le_rpow_of_one_le hσ α.degree)))
  exact (mul_le_mul hcpow (hbd α (c • x) ⟨x, hx, rfl⟩) (norm_nonneg _) (by positivity)).trans_eq
    (by rw [Real.mul_rpow (zero_le_one.trans (le_max_right _ _)) hh]; ring)

/-- Proposition 2.4 `iv)` (dilation) in $\mathcal{E}_{\{\tau,\sigma\}}(\mathbb{R}^d)$ for
$\sigma \ge 1$. -/
theorem ExtendedGevreyRoumieu.comp_smul (hσ : 1 ≤ σ)
    (hf : ExtendedGevreyRoumieu τ σ f) (c : ℝ) :
    ExtendedGevreyRoumieu τ σ (fun x ↦ f (c • x)) :=
  ⟨hf.1.comp (contDiff_id.const_smul c), fun K hK ↦
    let ⟨C, hC, h, hh, hbd⟩ := hf.2 ((c • ·) '' K) (hK.image (continuous_const_smul c))
    ⟨C, hC, max |c| 1 * h, mul_pos (by positivity) hh, isEGBound_comp_smul hσ c hh.le hbd⟩⟩

/-- Proposition 2.4 `iv)` (dilation) in $\mathcal{E}_{(\tau,\sigma)}(\mathbb{R}^d)$ for
$\sigma \ge 1$. -/
theorem ExtendedGevreyBeurling.comp_smul (hσ : 1 ≤ σ)
    (hf : ExtendedGevreyBeurling τ σ f) (c : ℝ) :
    ExtendedGevreyBeurling τ σ (fun x ↦ f (c • x)) := by
  refine ⟨hf.1.comp (contDiff_id.const_smul c), fun K hK h hh ↦ ?_⟩
  have hMc0 : 0 < max |c| 1 := by positivity
  obtain ⟨C, hC, hbd⟩ := hf.2 ((c • ·) '' K) (hK.image (continuous_const_smul c))
    (h / max |c| 1) (div_pos hh hMc0)
  exact ⟨C, hC, by simpa only [mul_div_cancel₀ _ hMc0.ne'] using
    isEGBound_comp_smul hσ c (div_pos hh hMc0).le hbd⟩

theorem CompactExtendedGevreyRoumieu.comp_smul (hσ : 1 ≤ σ)
    (hf : CompactExtendedGevreyRoumieu τ σ f) {c : ℝ} (hc : c ≠ 0) :
    CompactExtendedGevreyRoumieu τ σ (fun x ↦ f (c • x)) :=
  ⟨hf.1.comp_smul hc, hf.2.comp_smul hσ c⟩
theorem CompactExtendedGevreyBeurling.comp_smul (hσ : 1 ≤ σ)
    (hf : CompactExtendedGevreyBeurling τ σ f) {c : ℝ} (hc : c ≠ 0) :
    CompactExtendedGevreyBeurling τ σ (fun x ↦ f (c • x)) :=
  ⟨hf.1.comp_smul hc, hf.2.comp_smul hσ c⟩
theorem ExtendedGevreyRoumieuInter.comp_smul (hσ : 1 ≤ σ)
    (hf : ExtendedGevreyRoumieuInter σ f) (c : ℝ) :
    ExtendedGevreyRoumieuInter σ (fun x ↦ f (c • x)) := fun τ hτ ↦ (hf τ hτ).comp_smul hσ c
theorem ExtendedGevreyBeurlingInter.comp_smul (hσ : 1 ≤ σ)
    (hf : ExtendedGevreyBeurlingInter σ f) (c : ℝ) :
    ExtendedGevreyBeurlingInter σ (fun x ↦ f (c • x)) := fun τ hτ ↦ (hf τ hτ).comp_smul hσ c
theorem CompactExtendedGevreyRoumieuInter.comp_smul (hσ : 1 ≤ σ)
    (hf : CompactExtendedGevreyRoumieuInter σ f) {c : ℝ} (hc : c ≠ 0) :
    CompactExtendedGevreyRoumieuInter σ (fun x ↦ f (c • x)) :=
  ⟨hf.1.comp_smul hc, hf.2.comp_smul hσ c⟩
theorem CompactExtendedGevreyBeurlingInter.comp_smul (hσ : 1 ≤ σ)
    (hf : CompactExtendedGevreyBeurlingInter σ f) {c : ℝ} (hc : c ≠ 0) :
    CompactExtendedGevreyBeurlingInter σ (fun x ↦ f (c • x)) :=
  ⟨hf.1.comp_smul hc, hf.2.comp_smul hσ c⟩

end AffineInvarianceProp24

end CalculusAndProperties

end Papers.arxiv_2402_16426
