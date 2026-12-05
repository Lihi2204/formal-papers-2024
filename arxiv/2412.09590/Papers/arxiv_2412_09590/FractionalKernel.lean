module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhishek Chaudhary, Ujjwal Koley, Emil
   Wiedemann, "Dissipative measure-valued solutions and weak-strong uniqueness for the Euler
   alignment system", arXiv:2412.09590, https://arxiv.org/abs/2412.09590, DOI:
   https://doi.org/10.1007/s00028-025-01150-1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2412.09590/README.md.
-/
public import Papers.arxiv_2412_09590.PeriodicTorusKernel
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Weak Iterated Laplacians and Periodic Fractional Alignment Kernel

Formalizes $H^{2m}(\mathbb{T}^d; \mathbb{R}^d)$ via weak iterated Laplacians $\Delta^m$, the
periodic fractional kernel $\kappa_\lambda(z) = \sum_{n \in \mathbb{Z}^d}
\|z_{\mathrm{rep}} - 2\pi n\|^{-(d + 2\lambda)}$, its decomposition
$\kappa_\lambda^{0,1} + \kappa_\lambda^{2,M} + \kappa_\lambda^{M,\infty}$, the fractional Poincaré
inequality, and near-diagonal integrability under standard Lean axioms.

## Main declarations
- `Papers.«arxiv-2412.09590».torusLaplacian`, `Papers.«arxiv-2412.09590».iteratedTorusLaplacian`,
  `Papers.«arxiv-2412.09590».MemTorusH2m`, `Papers.«arxiv-2412.09590».weakIteratedLaplacian`.
- `Papers.«arxiv-2412.09590».periodicFracKernel`, `Papers.«arxiv-2412.09590».periodicFracKernel01`,
  `Papers.«arxiv-2412.09590».periodicFracKernel2M`,
  `Papers.«arxiv-2412.09590».periodicFracKernelTail`,
  `Papers.«arxiv-2412.09590».benyi_oh_fractional_poincare`,
  `Papers.«arxiv-2412.09590».integrable_norm_sq_mul_periodicFracKernel`.

## Source correspondence
- `arXiv:2412.09590` (`main.tex`), Sections 1–3
  (`\eqref{NS}`, `\label{dissipative weak solution}`, `\eqref{today7}`–`\eqref{today10}`).
-/

public section
namespace Papers.arxiv_2412_09590
open Filter MeasureTheory Set Topology
open scoped ENNReal RealInnerProductSpace

/-! ### 1. Classical and weak iterated Laplacians on $\mathbb{T}^d$ -/

private lemma memLp_two_of_continuous {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {g : PeriodicTorus d → E} (hg : Continuous g) : MemLp g 2 volume := by
  obtain ⟨C, hC⟩ := (isCompact_range hg.norm).bddAbove
  exact MemLp.of_bound hg.aestronglyMeasurable C (Eventually.of_forall fun x ↦ hC ⟨x, rfl⟩)
section SmoothLaplacian
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma IsSmoothTorus.add {f g : PeriodicTorus d → E} (hf : IsSmoothTorus f) (hg : IsSmoothTorus g) :
    IsSmoothTorus (fun x ↦ f x + g x) := by
  rw [isSmoothTorus_iff] at hf hg ⊢; convert hf.add hg using 1; ext; simp
lemma IsSmoothTorus.sub {f g : PeriodicTorus d → E} (hf : IsSmoothTorus f) (hg : IsSmoothTorus g) :
    IsSmoothTorus (fun x ↦ f x - g x) := by
  rw [isSmoothTorus_iff] at hf hg ⊢; convert hf.sub hg using 1; ext; simp
lemma IsSmoothTorus.smul {r : PeriodicTorus d → ℝ} {u : PeriodicTorus d → E}
    (hr : IsSmoothTorus r) (hu : IsSmoothTorus u) : IsSmoothTorus (fun x ↦ r x • u x) := by
  rw [isSmoothTorus_iff] at hr hu ⊢; convert hr.smul hu using 1; ext; simp
lemma IsSmoothTorus.sum {ι : Type*} (s : Finset ι) {g : ι → PeriodicTorus d → E}
    (hg : ∀ i ∈ s, IsSmoothTorus (g i)) : IsSmoothTorus (fun x ↦ ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isSmoothTorus_const 0
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
/-- Spatial Laplacian $\Delta f = \sum_{j=1}^d \partial_{x_j}^2 f$ on $\mathbb{T}^d$. -/
noncomputable def torusLaplacian (f : PeriodicTorus d → E) (x : PeriodicTorus d) : E :=
  ∑ j : Fin d, torusPartDeriv j (torusPartDeriv j f) x
lemma torusLaplacian_def (f : PeriodicTorus d → E) :
    torusLaplacian f = fun x ↦ ∑ j : Fin d, torusPartDeriv j (torusPartDeriv j f) x := by rfl
@[simp] lemma torusLaplacian_apply (f : PeriodicTorus d → E) (x : PeriodicTorus d) :
    torusLaplacian f x = ∑ j : Fin d, torusPartDeriv j (torusPartDeriv j f) x := by rfl
lemma IsSmoothTorus.torusLaplacian {f : PeriodicTorus d → E} (hf : IsSmoothTorus f) :
    IsSmoothTorus (Papers.arxiv_2412_09590.torusLaplacian f) :=
  IsSmoothTorus.sum Finset.univ fun j _ ↦ (hf.torusPartDeriv j).torusPartDeriv j
/-- Iterated spatial Laplacian $\Delta^m f$ on $\mathbb{T}^d$. -/
noncomputable def iteratedTorusLaplacian : ℕ → (PeriodicTorus d → E) → PeriodicTorus d → E
  | 0, f => f | m + 1, f => torusLaplacian (iteratedTorusLaplacian m f)
@[simp] lemma iteratedTorusLaplacian_zero (f : PeriodicTorus d → E) :
    iteratedTorusLaplacian 0 f = f := by rfl
@[simp] lemma iteratedTorusLaplacian_succ (m : ℕ) (f : PeriodicTorus d → E) :
    iteratedTorusLaplacian (m + 1) f = torusLaplacian (iteratedTorusLaplacian m f) := by rfl
lemma iteratedTorusLaplacian_torusLaplacian_comm (m : ℕ) (f : PeriodicTorus d → E) :
    iteratedTorusLaplacian m (torusLaplacian f) = torusLaplacian (iteratedTorusLaplacian m f) := by
  induction m with | zero => rfl | succ _ ih => simp [ih]
lemma IsSmoothTorus.iteratedTorusLaplacian (m : ℕ) {f : PeriodicTorus d → E}
    (hf : IsSmoothTorus f) :
    IsSmoothTorus (Papers.arxiv_2412_09590.iteratedTorusLaplacian m f) := by
  induction m with | zero => exact hf | succ _ ih => exact ih.torusLaplacian
end SmoothLaplacian
lemma IsSmoothTorus.mul {d : ℕ} {f g : PeriodicTorus d → ℝ}
    (hf : IsSmoothTorus f) (hg : IsSmoothTorus g) : IsSmoothTorus (fun x ↦ f x * g x) := by
  rw [isSmoothTorus_iff] at hf hg ⊢; convert hf.mul hg using 1; ext; simp
/-- Symmetry of the spatial Laplacian on $C^2(\mathbb{T}^d; H)$. -/
theorem integral_inner_torusLaplacian {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {u v : PeriodicTorus d → H} (hu : IsC2Torus u) (hv : IsC2Torus v) :
    ∫ x : PeriodicTorus d, ⟪torusLaplacian u x, v x⟫ =
      ∫ x : PeriodicTorus d, ⟪u x, torusLaplacian v x⟫ := by
  simp_rw [torusLaplacian_apply, sum_inner, inner_sum]
  have hi : ∀ {f g : PeriodicTorus d → H}, Continuous f → Continuous g →
      Integrable (fun x ↦ ⟪f x, g x⟫) volume := fun hf hg ↦
    (Continuous.inner (𝕜 := ℝ) hf hg).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum Finset.univ
      (f := fun j x ↦ ⟪torusPartDeriv j (torusPartDeriv j u) x, v x⟫)
      fun j _ ↦ hi ((hu.isC1Torus_torusPartDeriv j).continuous_torusPartDeriv j)
        hv.isC1Torus.continuous,
    integral_finsetSum Finset.univ
      (f := fun j x ↦ ⟪u x, torusPartDeriv j (torusPartDeriv j v) x⟫)
      fun j _ ↦ hi hu.isC1Torus.continuous
        ((hv.isC1Torus_torusPartDeriv j).continuous_torusPartDeriv j)]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [integral_inner_torusPartDeriv_eq_neg (hu.isC1Torus_torusPartDeriv j) hv.isC1Torus j,
      integral_inner_torusPartDeriv_eq_neg hu.isC1Torus (hv.isC1Torus_torusPartDeriv j) j, neg_neg]
/-- Symmetry of the iterated Laplacian $\Delta^m$ on $C^\infty(\mathbb{T}^d; H)$. -/
theorem integral_inner_iteratedTorusLaplacian {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (m : ℕ) {u v : PeriodicTorus d → H}
    (hu : IsSmoothTorus u) (hv : IsSmoothTorus v) :
    ∫ x : PeriodicTorus d, ⟪iteratedTorusLaplacian m u x, v x⟫ =
      ∫ x : PeriodicTorus d, ⟪u x, iteratedTorusLaplacian m v x⟫ := by
  induction m generalizing v with | zero => rfl | succ m ih =>
    simp only [iteratedTorusLaplacian_succ]
    rw [integral_inner_torusLaplacian (hu.iteratedTorusLaplacian m).isC2Torus hv.isC2Torus,
      ih hv.torusLaplacian, iteratedTorusLaplacian_torusLaplacian_comm]
section WeakH2m
variable {d : ℕ}
/-- Weak iterated Laplacian relation $w = \Delta^m u$ in $L^2(\mathbb{T}^d; \mathbb{R}^d)$. -/
def HasWeakIteratedLaplacian (m : ℕ) (u w : PeriodicTorus d → EuclideanSpace ℝ (Fin d)) : Prop :=
  MemLp u 2 volume ∧ MemLp w 2 volume ∧ ∀ ψ : PeriodicTorus d → EuclideanSpace ℝ (Fin d),
    IsSmoothTorus ψ → ∫ x, ⟪u x, iteratedTorusLaplacian m ψ x⟫ = ∫ x, ⟪w x, ψ x⟫
@[simp] lemma hasWeakIteratedLaplacian_iff {m : ℕ}
    {u w : PeriodicTorus d → EuclideanSpace ℝ (Fin d)} :
    HasWeakIteratedLaplacian m u w ↔ MemLp u 2 volume ∧ MemLp w 2 volume ∧
      ∀ ψ : PeriodicTorus d → EuclideanSpace ℝ (Fin d), IsSmoothTorus ψ →
        ∫ x, ⟪u x, iteratedTorusLaplacian m ψ x⟫ = ∫ x, ⟪w x, ψ x⟫ := Iff.rfl
/-- Membership in $H^{2m}(\mathbb{T}^d; \mathbb{R}^d)$ via existence of $\Delta^m u \in L^2$. -/
def MemTorusH2m (m : ℕ) (u : PeriodicTorus d → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ w, HasWeakIteratedLaplacian m u w
@[simp] lemma memTorusH2m_iff {m : ℕ} {u : PeriodicTorus d → EuclideanSpace ℝ (Fin d)} :
    MemTorusH2m m u ↔ ∃ w, HasWeakIteratedLaplacian m u w := Iff.rfl
/-- Representative of $\Delta^m u \in L^2(\mathbb{T}^d; \mathbb{R}^d)$: agrees pointwise with
`iteratedTorusLaplacian m u` on smooth fields, chooses a weak representative on $H^{2m}$,
and is zero outside $H^{2m}$. -/
noncomputable def weakIteratedLaplacian (m : ℕ)
    (u : PeriodicTorus d → EuclideanSpace ℝ (Fin d)) :
    PeriodicTorus d → EuclideanSpace ℝ (Fin d) := by
  classical
  exact if IsSmoothTorus u then Papers.arxiv_2412_09590.iteratedTorusLaplacian m u
    else if h : MemTorusH2m m u then Classical.choose (memTorusH2m_iff.mp h) else 0
/-- On smooth periodic fields, `weakIteratedLaplacian` equals `iteratedTorusLaplacian`
pointwise everywhere. -/
theorem IsSmoothTorus.weakIteratedLaplacian_eq (m : ℕ)
    {u : PeriodicTorus d → EuclideanSpace ℝ (Fin d)} (hu : IsSmoothTorus u) :
    weakIteratedLaplacian m u = Papers.arxiv_2412_09590.iteratedTorusLaplacian m u := by
  unfold weakIteratedLaplacian
  split_ifs; rfl
lemma weakIteratedLaplacian_of_not_mem {m : ℕ}
    {u : PeriodicTorus d → EuclideanSpace ℝ (Fin d)} (hu : ¬ MemTorusH2m m u) :
    weakIteratedLaplacian m u = 0 := by
  unfold weakIteratedLaplacian
  have hns : ¬ IsSmoothTorus u := fun hs ↦ hu ⟨_,
    ⟨memLp_two_of_continuous hs.isC2Torus.isC1Torus.continuous,
      memLp_two_of_continuous (hs.iteratedTorusLaplacian m).isC2Torus.isC1Torus.continuous,
      fun _ hψ ↦ (integral_inner_iteratedTorusLaplacian m hs hψ).symm⟩⟩
  split_ifs; rfl
lemma MemTorusH2m.hasWeakIteratedLaplacian {m : ℕ}
    {u : PeriodicTorus d → EuclideanSpace ℝ (Fin d)} (hu : MemTorusH2m m u) :
    HasWeakIteratedLaplacian m u (weakIteratedLaplacian m u) := by
  unfold weakIteratedLaplacian
  split_ifs with hs
  · exact ⟨memLp_two_of_continuous hs.isC2Torus.isC1Torus.continuous,
      memLp_two_of_continuous (hs.iteratedTorusLaplacian m).isC2Torus.isC1Torus.continuous,
      fun _ hψ ↦ (integral_inner_iteratedTorusLaplacian m hs hψ).symm⟩
  · exact Classical.choose_spec (memTorusH2m_iff.mp hu)
lemma MemTorusH2m.memLp {m : ℕ} {u : PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    (hu : MemTorusH2m m u) : MemLp u 2 volume := hu.hasWeakIteratedLaplacian.1
lemma MemTorusH2m.memLp_weakIteratedLaplacian {m : ℕ}
    {u : PeriodicTorus d → EuclideanSpace ℝ (Fin d)} (hu : MemTorusH2m m u) :
    MemLp (weakIteratedLaplacian m u) 2 volume := hu.hasWeakIteratedLaplacian.2.1
/-- Every smooth periodic vector field possesses a classical weak iterated Laplacian. -/
theorem IsSmoothTorus.hasWeakIteratedLaplacian (m : ℕ)
    {u : PeriodicTorus d → EuclideanSpace ℝ (Fin d)} (hu : IsSmoothTorus u) :
    HasWeakIteratedLaplacian m u (Papers.arxiv_2412_09590.iteratedTorusLaplacian m u) :=
  ⟨memLp_two_of_continuous hu.isC2Torus.isC1Torus.continuous,
    memLp_two_of_continuous (hu.iteratedTorusLaplacian m).isC2Torus.isC1Torus.continuous,
    fun _ hψ ↦ (integral_inner_iteratedTorusLaplacian m hu hψ).symm⟩
/-- Every smooth periodic vector field belongs to $H^{2m}(\mathbb{T}^d; \mathbb{R}^d)$. -/
theorem IsSmoothTorus.memTorusH2m (m : ℕ)
    {u : PeriodicTorus d → EuclideanSpace ℝ (Fin d)} (hu : IsSmoothTorus u) :
    MemTorusH2m m u := ⟨_, hu.hasWeakIteratedLaplacian m⟩
private noncomputable def smoothSubalgebra (d : ℕ) : Subalgebra ℝ C(PeriodicTorus d, ℝ) :=
  { carrier := {f : C(PeriodicTorus d, ℝ) | IsSmoothTorus f}, mul_mem' := fun hf hg ↦ hf.mul hg,
    one_mem' := isSmoothTorus_const 1, add_mem' := fun hf hg ↦ hf.add hg,
    zero_mem' := isSmoothTorus_const 0, algebraMap_mem' := fun r ↦ isSmoothTorus_const r }
private lemma mem_smoothSubalgebra_coord (d : ℕ) (j : Fin d) (L : ℂ →L[ℝ] ℝ) :
    (⟨fun z ↦ L (AddCircle.homeomorphCircle' (z j) : ℂ), L.continuous.comp <|
      continuous_subtype_val.comp <| AddCircle.homeomorphCircle'.continuous.comp
        (continuous_apply j)⟩ : C(PeriodicTorus d, ℝ)) ∈ smoothSubalgebra d := by
  change IsSmoothTorus _; rw [isSmoothTorus_iff]
  convert L.contDiff.comp (((Complex.contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ).comp
    ((Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj j).contDiff).mul
      (contDiff_const (c := Complex.I)))) using 1
  ext y; simp [AddCircle.homeomorphCircle'_apply_mk, Circle.coe_exp]
private lemma smoothSubalgebra_separatesPoints (d : ℕ) :
    (smoothSubalgebra d).SeparatesPoints := fun z₁ z₂ hne ↦ by
  obtain ⟨j, hj⟩ : ∃ j : Fin d, z₁ j ≠ z₂ j := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  have hneC : (AddCircle.homeomorphCircle' (z₁ j) : ℂ) ≠ (AddCircle.homeomorphCircle' (z₂ j) : ℂ) :=
    fun h ↦ hj (AddCircle.homeomorphCircle'.injective (Subtype.ext h))
  by_cases hre : Complex.reCLM (AddCircle.homeomorphCircle' (z₁ j) : ℂ) ≠
      Complex.reCLM (AddCircle.homeomorphCircle' (z₂ j) : ℂ)
  · exact ⟨_, ⟨_, mem_smoothSubalgebra_coord d j Complex.reCLM, rfl⟩, hre⟩
  · push Not at hre; exact ⟨_, ⟨_, mem_smoothSubalgebra_coord d j Complex.imCLM, rfl⟩,
      fun him ↦ hneC (Complex.ext hre him)⟩
private lemma ae_eq_zero_of_forall_smooth_integral_eq_zero {g : PeriodicTorus d → ℝ}
    (hg : MemLp g 2 volume)
    (h0 : ∀ φ : PeriodicTorus d → ℝ, IsSmoothTorus φ → ∫ x, g x * φ x = 0) : g =ᵐ[volume] 0 := by
  set G : Lp ℝ 2 (volume : Measure (PeriodicTorus d)) := hg.toLp g
  let L : C(PeriodicTorus d, ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure (PeriodicTorus d)) :=
    ContinuousMap.toLp 2 (volume : Measure (PeriodicTorus d)) ℝ
  have hsm : (smoothSubalgebra d : Set C(PeriodicTorus d, ℝ)) ⊆ {f | ⟪G, L f⟫ = 0} := fun f hf ↦ by
    change ⟪G, L f⟫ = 0; rw [L2.inner_def, ← h0 f hf]; refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (volume : Measure (PeriodicTorus d)) f]
      with x hx hf'; rw [hx, hf']; simp [mul_comm]
  have hinner0 : ∀ f : C(PeriodicTorus d, ℝ), ⟪G, L f⟫ = 0 := fun f ↦ closure_minimal hsm
    (isClosed_eq (Continuous.inner (𝕜 := ℝ) continuous_const L.continuous) continuous_const)
    (ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints
      (smoothSubalgebra d) (smoothSubalgebra_separatesPoints d) f)
  have hG : G = 0 := inner_self_eq_zero.mp <| closure_minimal
    (by rintro _ ⟨f, rfl⟩; exact hinner0 f)
    (isClosed_eq (Continuous.inner (𝕜 := ℝ) continuous_const continuous_id) continuous_const)
    (ContinuousMap.toLp_denseRange ℝ (volume : Measure (PeriodicTorus d)) ℝ ENNReal.ofNat_ne_top G)
  filter_upwards [hg.coeFn_toLp, Lp.coeFn_zero ℝ 2 (volume : Measure (PeriodicTorus d))]
    with x hx hz; rw [← hx]; change G x = (0 : PeriodicTorus d → ℝ) x; rw [hG, hz]
private lemma integrable_inner_smooth {w ψ : PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    (hw : MemLp w 2 volume) (hψ : IsSmoothTorus ψ) : Integrable (fun x ↦ ⟪w x, ψ x⟫) volume := by
  have hmψ := memLp_two_of_continuous hψ.isC2Torus.isC1Torus.continuous
  refine (L2.integrable_inner (𝕜 := ℝ) (hw.toLp w) (hmψ.toLp ψ)).congr ?_
  filter_upwards [hw.coeFn_toLp, hmψ.coeFn_toLp] with x hx1 hx2; simp [hx1, hx2]
/-- Uniqueness a.e. of the weak iterated Laplacian in $L^2(\mathbb{T}^d; \mathbb{R}^d)$. -/
theorem HasWeakIteratedLaplacian.ae_eq {m : ℕ}
    {u w₁ w₂ : PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    (hw₁ : HasWeakIteratedLaplacian m u w₁) (hw₂ : HasWeakIteratedLaplacian m u w₂) :
    w₁ =ᵐ[volume] w₂ := by
  have hsub : MemLp (w₁ - w₂) 2 volume := hw₁.2.1.sub hw₂.2.1
  have horth : ∀ ψ : PeriodicTorus d → EuclideanSpace ℝ (Fin d),
      IsSmoothTorus ψ → ∫ x, ⟪(w₁ - w₂) x, ψ x⟫ = 0 := fun ψ hψ ↦ by
    have heq : (fun x ↦ ⟪(w₁ - w₂) x, ψ x⟫) = fun x ↦ ⟪w₁ x, ψ x⟫ - ⟪w₂ x, ψ x⟫ :=
      funext fun x ↦ inner_sub_left (w₁ x) (w₂ x) (ψ x)
    rw [heq, integral_sub (integrable_inner_smooth hw₁.2.1 hψ) (integrable_inner_smooth hw₂.2.1 hψ),
      ← hw₁.2.2 ψ hψ, ← hw₂.2.2 ψ hψ, sub_self]
  have hcoord : ∀ i : Fin d, (fun x ↦ w₁ x i - w₂ x i) =ᵐ[volume] 0 := fun i ↦ by
    refine ae_eq_zero_of_forall_smooth_integral_eq_zero
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).comp_memLp' hsub) fun φ hφ ↦ ?_
    have hpt : (fun x ↦ (w₁ x i - w₂ x i) * φ x) =
        fun x ↦ ⟪(w₁ - w₂) x, φ x • EuclideanSpace.single i (1 : ℝ)⟫ := by
      ext x; simp [inner_smul_right, EuclideanSpace.inner_single_right, mul_comm]
    simpa [hpt] using horth _ (hφ.smul (isSmoothTorus_const _))
  filter_upwards [eventually_all.mpr hcoord] with x hx; ext i; exact sub_eq_zero.mp (hx i)
/-- For smooth fields, `weakIteratedLaplacian` agrees a.e. with `iteratedTorusLaplacian`. -/
theorem IsSmoothTorus.weakIteratedLaplacian_ae_eq (m : ℕ)
    {u : PeriodicTorus d → EuclideanSpace ℝ (Fin d)} (hu : IsSmoothTorus u) :
    weakIteratedLaplacian m u =ᵐ[volume] Papers.arxiv_2412_09590.iteratedTorusLaplacian m u :=
  (hu.memTorusH2m m).hasWeakIteratedLaplacian.ae_eq (hu.hasWeakIteratedLaplacian m)
end WeakH2m

/-! ### 2. Periodic fractional kernel $\kappa_\lambda$, three-regime decomposition & Poincaré -/

private lemma measurable_tsum_of_nonneg {α ι : Type*} [MeasurableSpace α] [Countable ι]
    {f : ι → α → ℝ} (hf : ∀ i, Measurable (f i)) (hnn : ∀ i x, 0 ≤ f i x) :
    Measurable fun x ↦ ∑' i, f i x := by
  have heq : (fun x ↦ ∑' i, f i x) = fun x ↦ (∑' i, ENNReal.ofReal (f i x)).toReal := by
    ext x; by_cases hs : Summable fun i ↦ f i x
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ hnn i x) hs,
        ENNReal.toReal_ofReal (tsum_nonneg fun i ↦ hnn i x)]
    · have htop : (∑' i, ENNReal.ofReal (f i x)) = ⊤ := by
        by_contra hne
        exact hs ((ENNReal.summable_toReal hne).congr fun i ↦ ENNReal.toReal_ofReal (hnn i x))
      rw [tsum_eq_zero_of_not_summable hs, htop, ENNReal.toReal_top]
  rw [heq]; refine Measurable.ennreal_toReal ?_; simp_rw [tsum_eq_iSup_sum]
  exact Measurable.iSup fun s ↦ s.measurable_fun_sum fun i _ ↦ (hf i).ennreal_ofReal
private lemma tsum_split_finset {ι : Type*} [DecidableEq ι] {f : ι → ℝ} (hf : Summable f)
    (hnn : ∀ i, 0 ≤ f i) (s : Finset ι) :
    (∑' i, f i) = (∑ i ∈ s, f i) + ∑' i, if i ∈ s then 0 else f i := by
  have hs1 : Summable fun i ↦ if i ∈ s then f i else 0 :=
    summable_of_ne_finset_zero (s := s) fun i hi ↦ by simp [hi]
  have hs2 : Summable fun i ↦ if i ∈ s then 0 else f i :=
    Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> [exact le_rfl; exact hnn _])
      (fun _ ↦ by split_ifs <;> [exact hnn _; exact le_rfl]) hf
  conv_lhs => rw [show f = (fun i ↦ if i ∈ s then f i else 0) + fun i ↦ if i ∈ s then 0 else f i
    from funext fun i ↦ by by_cases hi : i ∈ s <;> simp [hi]]
  simp only [Pi.add_apply]; rw [hs1.tsum_add hs2, tsum_eq_sum (s := s) fun i hi ↦ by simp [hi]]
  congr 1; exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
section FracKernel
variable {d : ℕ}
/-- Supremum lattice norm $\|n\|_\infty = \max_i |n_i|$ on $\mathbb{Z}^d$. -/
def latticeSupNorm (n : Fin d → ℤ) : ℕ := Finset.univ.sup fun i ↦ (n i).natAbs
lemma latticeSupNorm_def (n : Fin d → ℤ) :
    latticeSupNorm n = Finset.univ.sup fun i ↦ (n i).natAbs := by rfl
@[simp] lemma latticeSupNorm_zero : latticeSupNorm (0 : Fin d → ℤ) = 0 := by
  simp [latticeSupNorm_def]
@[simp] lemma latticeSupNorm_neg (n : Fin d → ℤ) : latticeSupNorm (-n) = latticeSupNorm n := by
  simp [latticeSupNorm_def]
@[simp] lemma latticeSupNorm_eq_zero_iff {n : Fin d → ℤ} : latticeSupNorm n = 0 ↔ n = 0 := by
  simp [latticeSupNorm_def, funext_iff]
/-- Finite $\ell^\infty$ lattice cube $\{-M, \dots, M\}^d \subset \mathbb{Z}^d$. -/
def latticeCube (M : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(M : ℤ)) M
lemma latticeCube_def (M : ℕ) :
    latticeCube (d := d) M = Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(M : ℤ)) M := by rfl
@[simp] lemma mem_latticeCube_iff {M : ℕ} {n : Fin d → ℤ} :
    n ∈ latticeCube M ↔ latticeSupNorm n ≤ M := by
  simp only [latticeCube_def, Fintype.mem_piFinset, Finset.mem_Icc, latticeSupNorm_def,
    Finset.sup_le_iff, Finset.mem_univ, forall_true_left]
  exact forall_congr' fun _ ↦ by omega
private lemma card_latticeCube_le (M : ℕ) : (latticeCube (d := d) M).card ≤ (2 * M + 1) ^ d := by
  rw [latticeCube_def, Fintype.card_piFinset_const]; refine Nat.pow_le_pow_left ?_ d
  have hsub : Finset.Icc (-(M : ℤ)) M ⊆
      (Finset.range (2 * M + 1)).image (fun k : ℕ ↦ (k : ℤ) - (M : ℤ)) := fun z hz ↦ by
    rw [Finset.mem_Icc] at hz; rw [Finset.mem_image]
    refine ⟨(z + M).toNat, Finset.mem_range.mpr ?_, ?_⟩ <;> omega
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
/-- Uniform lower bound $\pi \|n\|_\infty \le \|z_{\mathrm{rep}} - 2\pi n\|$ for all $n \ne 0$. -/
theorem pi_mul_latticeSupNorm_le_norm_sub_latticePoint (z : PeriodicTorus d)
    {n : Fin d → ℤ} (hn : n ≠ 0) :
    Real.pi * (latticeSupNorm n : ℝ) ≤ ‖torusCenteredRep z - latticePoint n‖ := by
  have hpos : 0 < latticeSupNorm n := Nat.pos_of_ne_zero (mt latticeSupNorm_eq_zero_iff.mp hn)
  obtain ⟨i, hi⟩ : ∃ i : Fin d, (n i).natAbs = latticeSupNorm n := by
    by_contra hall; push Not at hall
    exact lt_irrefl (latticeSupNorm n) ((Finset.sup_lt_iff hpos).mpr fun i _ ↦
      lt_of_le_of_ne (Finset.le_sup (f := fun j ↦ (n j).natAbs) (Finset.mem_univ i)) (hall i))
  have h1 : 1 ≤ (latticeSupNorm n : ℝ) := by exact_mod_cast hpos
  have habs_n : |(n i : ℝ)| = (latticeSupNorm n : ℝ) := by
    rw [← hi, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have hcoord : Real.pi * (latticeSupNorm n : ℝ) ≤ ‖(torusCenteredRep z - latticePoint n) i‖ := by
    rw [PiLp.sub_apply, Real.norm_eq_abs, latticePoint_apply]
    have hrev := abs_sub_abs_le_abs_sub (2 * Real.pi * (n i : ℝ)) (torusCenteredRep z i)
    rw [abs_sub_comm, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi), habs_n] at hrev
    nlinarith [Real.pi_pos, abs_torusCenteredRep_apply_le_pi z i]
  exact hcoord.trans (PiLp.norm_apply_le (torusCenteredRep z - latticePoint n) i)
/-- Nonvanishing of $z_{\mathrm{rep}} - 2\pi n$ whenever $z \ne 0$ or $n \ne 0$. -/
theorem torusCenteredRep_sub_latticePoint_ne_zero {z : PeriodicTorus d} {n : Fin d → ℤ}
    (h : z ≠ 0 ∨ n ≠ 0) : torusCenteredRep z - latticePoint n ≠ 0 := by
  intro heq; rcases h with hz | hn
  · exact hz (by simpa using congrArg torusQuot (sub_eq_zero.mp heq))
  · have hle := pi_mul_latticeSupNorm_le_norm_sub_latticePoint z hn
    have hpos : 0 < Real.pi * (latticeSupNorm n : ℝ) := mul_pos Real.pi_pos <|
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt latticeSupNorm_eq_zero_iff.mp hn))
    rw [heq, norm_zero] at hle; linarith
private lemma summable_inv_latticeSupNorm_rpow {lam : ℝ} (hlam : 0 < lam) :
    Summable fun n : Fin d → ℤ ↦
      if n = 0 then (0 : ℝ) else ((latticeSupNorm n : ℝ) ^ ((d : ℝ) + 2 * lam))⁻¹ := by
  set p := (d : ℝ) + 2 * lam; set r : ℝ := (2 : ℝ) ^ (-2 * lam)
  let g : (Fin d → ℤ) → ℝ := fun n ↦ if n = 0 then 0 else ((latticeSupNorm n : ℝ) ^ p)⁻¹
  have hg_nn : 0 ≤ g := fun _ ↦ by dsimp [g]; split_ifs <;> positivity
  have hgeom : Summable fun j : ℕ ↦ (5 ^ d : ℝ) * r ^ j :=
    (summable_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))).mul_left (5 ^ d : ℝ)
  refine summable_of_sum_le hg_nn (c := ∑' j : ℕ, (5 ^ d : ℝ) * r ^ j) fun s ↦ ?_
  set J := Nat.log 2 (s.sup latticeSupNorm + 1) + 1
  let shell : ℕ → Finset (Fin d → ℤ) := fun j ↦
    (latticeCube (2 ^ (j + 1))).filter fun n ↦ 2 ^ j ≤ latticeSupNorm n
  have hsub : s.filter (· ≠ 0) ⊆ (Finset.range J).biUnion shell := fun n hn ↦ by
    rw [Finset.mem_filter] at hn
    have hjJ : Nat.log 2 (latticeSupNorm n) < J := Nat.lt_succ_of_le <| Nat.log_mono_right <|
      (Finset.le_sup (f := latticeSupNorm) hn.1).trans (Nat.le_succ _)
    exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_range.mpr hjJ, Finset.mem_filter.mpr
      ⟨mem_latticeCube_iff.mpr (Nat.lt_pow_succ_log_self one_lt_two _).le,
        Nat.pow_log_le_self 2 (mt latticeSupNorm_eq_zero_iff.mp hn.2)⟩⟩
  have hshell_le : ∀ j : ℕ, ∑ n ∈ shell j, g n ≤ (5 ^ d : ℝ) * r ^ j := fun j ↦ by
    have hterm : ∀ n ∈ shell j, g n ≤ (((2 : ℝ) ^ j) ^ p)⁻¹ := fun n hn ↦ by
      rw [Finset.mem_filter] at hn; have hpos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
      have hn0 : n ≠ 0 := by rintro rfl; simp at hn
      simpa only [g, hn0, ↓reduceIte] using inv_anti₀ (Real.rpow_pos_of_pos hpos p)
        (Real.rpow_le_rpow hpos.le (by exact_mod_cast hn.2) (by positivity))
    have hc1 : (shell j).card ≤ (2 * 2 ^ (j + 1) + 1) ^ d :=
      (Finset.card_filter_le _ _).trans (card_latticeCube_le (2 ^ (j + 1)))
    have hcard : ((shell j).card : ℝ) ≤ (5 ^ d : ℝ) * ((2 : ℝ) ^ d) ^ j := by
      have h2j : 2 * 2 ^ (j + 1) + 1 ≤ 5 * 2 ^ j := by
        have hpos : 1 ≤ 2 ^ j := Nat.one_le_two_pow; rw [pow_succ]; omega
      exact_mod_cast (hc1.trans (Nat.pow_le_pow_left h2j d)).trans_eq (by ring)
    refine (Finset.sum_le_sum hterm).trans ?_; rw [Finset.sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_
    rw [mul_assoc]; congr 1
    rw [← pow_mul, ← Real.rpow_natCast (2 : ℝ) (d * j), Nat.cast_mul,
      ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul two_pos.le (j : ℝ) p,
      ← Real.rpow_neg two_pos.le, ← Real.rpow_add two_pos, ← Real.rpow_natCast r j,
      ← Real.rpow_mul two_pos.le]; congr 1; dsimp [p]; ring
  have hbiU : ∀ u : Finset ℕ, ∑ n ∈ u.biUnion shell, g n ≤ ∑ j ∈ u, ∑ n ∈ shell j, g n := by
    intro u; induction u using Finset.induction_on with | empty => simp | insert a u ha ih =>
      have hsd : (shell a ∪ u.biUnion shell) \ u.biUnion shell ⊆ shell a := fun x hx ↦
        (Finset.mem_union.mp (Finset.mem_sdiff.mp hx).1).resolve_right (Finset.mem_sdiff.mp hx).2
      rw [Finset.biUnion_insert, Finset.sum_insert ha, ← Finset.sdiff_union_of_subset
        (Finset.subset_union_right : u.biUnion shell ⊆ shell a ∪ u.biUnion shell),
        Finset.sum_union Finset.sdiff_disjoint]
      exact add_le_add (Finset.sum_le_sum_of_subset_of_nonneg hsd fun n _ _ ↦ hg_nn n) ih
  have hfilter : ∑ n ∈ s, g n = ∑ n ∈ s.filter (· ≠ 0), g n := by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun n _ ↦ by dsimp [g]; split_ifs <;> rfl
  exact hfilter.le.trans <| (Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ ↦ hg_nn n).trans
    <| (hbiU _).trans <| (Finset.sum_le_sum fun j _ ↦ hshell_le j).trans <|
      hgeom.sum_le_tsum (Finset.range J) fun _ _ ↦ by positivity
private lemma term_le_pi_latticeSupNorm (z : PeriodicTorus d) {lam : ℝ} (hlam : 0 < lam)
    {n : Fin d → ℤ} (hn : n ≠ 0) :
    (‖torusCenteredRep z - latticePoint n‖ ^ ((d : ℝ) + 2 * lam))⁻¹ ≤
      (Real.pi ^ ((d : ℝ) + 2 * lam))⁻¹ *
        ((latticeSupNorm n : ℝ) ^ ((d : ℝ) + 2 * lam))⁻¹ := by
  set p := (d : ℝ) + 2 * lam; have hp : 0 < p := by positivity
  have hpos : 0 < Real.pi * (latticeSupNorm n : ℝ) := mul_pos Real.pi_pos <|
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt latticeSupNorm_eq_zero_iff.mp hn))
  rw [← mul_inv, ← Real.mul_rpow Real.pi_pos.le (Nat.cast_nonneg _)]
  exact inv_anti₀ (Real.rpow_pos_of_pos hpos p)
    (Real.rpow_le_rpow hpos.le (pi_mul_latticeSupNorm_le_norm_sub_latticePoint z hn) hp.le)
/-- Summability of the lattice series defining $\kappa_\lambda(z)$ when $0 < \lambda$. -/
theorem summable_periodicFracKernel_term {lam : ℝ} (hlam : 0 < lam) (z : PeriodicTorus d) :
    Summable fun n : Fin d → ℤ ↦
      (‖torusCenteredRep z - latticePoint n‖ ^ ((d : ℝ) + 2 * lam))⁻¹ := by
  set p := (d : ℝ) + 2 * lam
  have hmaj := (summable_inv_latticeSupNorm_rpow (d := d) hlam).mul_left ((Real.pi ^ p)⁻¹)
  have hf0 : Summable fun n : Fin d → ℤ ↦ if n = 0 then (‖torusCenteredRep z‖ ^ p)⁻¹ else 0 :=
    summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by simp [Finset.mem_singleton.not.mp hn]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) (hf0.add hmaj)
  by_cases hn : n = 0; · subst hn; simp
  · simp only [hn, ↓reduceIte, zero_add]; exact term_le_pi_latticeSupNorm z hlam hn
/-- Periodic fractional kernel $\kappa_\lambda(z) = \sum_{n \in \mathbb{Z}^d}
\|z_{\mathrm{rep}} - 2\pi n\|^{-(d + 2\lambda)}$ on $\mathbb{T}^d$. -/
noncomputable def periodicFracKernel (lam : ℝ) (z : PeriodicTorus d) : ℝ :=
  ∑' n : Fin d → ℤ, (‖torusCenteredRep z - latticePoint n‖ ^ ((d : ℝ) + 2 * lam))⁻¹
lemma periodicFracKernel_def (lam : ℝ) : periodicFracKernel (d := d) lam = fun z ↦
    ∑' n : Fin d → ℤ, (‖torusCenteredRep z - latticePoint n‖ ^ ((d : ℝ) + 2 * lam))⁻¹ := by rfl
lemma periodicFracKernel_apply (lam : ℝ) (z : PeriodicTorus d) :
    periodicFracKernel lam z =
      ∑' n : Fin d → ℤ, (‖torusCenteredRep z - latticePoint n‖ ^ ((d : ℝ) + 2 * lam))⁻¹ := by rfl
/-- Measurability of the periodic fractional kernel $\kappa_\lambda$. -/
theorem measurable_periodicFracKernel (lam : ℝ) : Measurable (@periodicFracKernel d lam) :=
  measurable_tsum_of_nonneg
    (fun _ ↦ ((measurable_torusCenteredRep.sub measurable_const).norm.pow_const _).inv)
    (fun _ _ ↦ by positivity)
/-- Lattice-shift invariance $\kappa_\lambda(\pi(v)) = \sum_{n \in \mathbb{Z}^d}
\|v - 2\pi n\|^{-(d + 2\lambda)}$ for $v \in \mathbb{R}^d$. -/
theorem periodicFracKernel_torusQuot (lam : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    periodicFracKernel lam (torusQuot v) =
      ∑' n : Fin d → ℤ, (‖v - latticePoint n‖ ^ ((d : ℝ) + 2 * lam))⁻¹ := by
  have hcoord : ∀ i : Fin d, ∃ k : ℤ,
      v i = torusCenteredRep (torusQuot v) i + 2 * Real.pi * (k : ℝ) := fun i ↦ by
    have hq : ((v i : ℝ) : AddCircle (2 * Real.pi)) =
        ((torusCenteredRep (torusQuot v) i : ℝ) : AddCircle (2 * Real.pi)) := by
      simpa only [torusQuot_apply] using
        (congrFun (torusQuot_torusCenteredRep (torusQuot v)) i).symm
    rcases AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp hq) with ⟨k, hk⟩
    refine ⟨-k, ?_⟩; push_cast
    linarith [show (k : ℝ) * (2 * Real.pi) = -v i + torusCenteredRep (torusQuot v) i
      by simpa [zsmul_eq_mul] using hk]
  choose m hm using hcoord
  have hvm : v = torusCenteredRep (torusQuot v) + latticePoint m := by ext i; simpa using hm i
  rw [periodicFracKernel_apply, ← (Equiv.subRight m).tsum_eq]; refine tsum_congr fun n ↦ ?_
  have hsub : torusCenteredRep (torusQuot v) - latticePoint (n - m) = v - latticePoint n := by
    conv_rhs => rw [hvm]
    rw [latticePoint_sub]; abel
  simp only [Equiv.subRight_apply, hsub]
/-- Evenness $\kappa_\lambda(-z) = \kappa_\lambda(z)$ of the periodic fractional kernel. -/
@[simp] theorem periodicFracKernel_neg (lam : ℝ) (z : PeriodicTorus d) :
    periodicFracKernel lam (-z) = periodicFracKernel lam z := by
  rw [show -z = torusQuot (-torusCenteredRep z) by simp, periodicFracKernel_torusQuot,
    periodicFracKernel_apply, ← (Equiv.neg (Fin d → ℤ)).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  have hnorm : ‖-torusCenteredRep z - latticePoint (-n)‖ = ‖torusCenteredRep z - latticePoint n‖ :=
    by rw [latticePoint_neg, ← neg_sub, norm_neg]; congr 1; abel
  simp only [Equiv.neg_apply, hnorm]
theorem periodicFracKernel_nonneg (lam : ℝ) (z : PeriodicTorus d) :
    0 ≤ periodicFracKernel lam z := tsum_nonneg fun _ ↦ by positivity
/-- Near-field regime $\kappa_\lambda^{0,1}(z)$ summing over $\|n\|_\infty \le 1$. -/
noncomputable def periodicFracKernel01 (lam : ℝ) (z : PeriodicTorus d) : ℝ :=
  ∑ n ∈ latticeCube 1, (‖torusCenteredRep z - latticePoint n‖ ^ ((d : ℝ) + 2 * lam))⁻¹
lemma periodicFracKernel01_def (lam : ℝ) : periodicFracKernel01 (d := d) lam = fun z ↦
    ∑ n ∈ latticeCube 1, (‖torusCenteredRep z - latticePoint n‖ ^ ((d : ℝ) + 2 * lam))⁻¹ := by rfl
@[simp] lemma periodicFracKernel01_apply (lam : ℝ) (z : PeriodicTorus d) :
    periodicFracKernel01 lam z =
      ∑ n ∈ latticeCube 1, (‖torusCenteredRep z - latticePoint n‖ ^ ((d : ℝ) + 2 * lam))⁻¹ := by rfl
/-- Intermediate regime $\kappa_\lambda^{2,M}(z)$ summing over $1 < \|n\|_\infty \le M$. -/
noncomputable def periodicFracKernel2M (M : ℕ) (lam : ℝ) (z : PeriodicTorus d) : ℝ :=
  ∑ n ∈ latticeCube M \ latticeCube 1,
    (‖torusCenteredRep z - latticePoint n‖ ^ ((d : ℝ) + 2 * lam))⁻¹
lemma periodicFracKernel2M_def (M : ℕ) (lam : ℝ) :
    periodicFracKernel2M (d := d) M lam = fun z ↦ ∑ n ∈ latticeCube M \ latticeCube 1,
      (‖torusCenteredRep z - latticePoint n‖ ^ ((d : ℝ) + 2 * lam))⁻¹ := by rfl
@[simp] lemma periodicFracKernel2M_apply (M : ℕ) (lam : ℝ) (z : PeriodicTorus d) :
    periodicFracKernel2M M lam z = ∑ n ∈ latticeCube M \ latticeCube 1,
      (‖torusCenteredRep z - latticePoint n‖ ^ ((d : ℝ) + 2 * lam))⁻¹ := by rfl
/-- Tail regime $\kappa_\lambda^{M,\infty}(z)$ summing over $\|n\|_\infty > M$. -/
noncomputable def periodicFracKernelTail (M : ℕ) (lam : ℝ) (z : PeriodicTorus d) : ℝ :=
  ∑' n : Fin d → ℤ, if M < latticeSupNorm n then
    (‖torusCenteredRep z - latticePoint n‖ ^ ((d : ℝ) + 2 * lam))⁻¹ else 0
lemma periodicFracKernelTail_def (M : ℕ) (lam : ℝ) :
    periodicFracKernelTail (d := d) M lam = fun z ↦ ∑' n : Fin d → ℤ, if M < latticeSupNorm n then
      (‖torusCenteredRep z - latticePoint n‖ ^ ((d : ℝ) + 2 * lam))⁻¹ else 0 := by rfl
@[simp] lemma periodicFracKernelTail_apply (M : ℕ) (lam : ℝ) (z : PeriodicTorus d) :
    periodicFracKernelTail M lam z = ∑' n : Fin d → ℤ, if M < latticeSupNorm n then
      (‖torusCenteredRep z - latticePoint n‖ ^ ((d : ℝ) + 2 * lam))⁻¹ else 0 := by rfl
/-- Three-regime decomposition $\kappa_\lambda = \kappa_\lambda^{0,1} + \kappa_\lambda^{2,M} +
\kappa_\lambda^{M,\infty}$ for $1 \le M$ and $0 < \lambda$. -/
theorem periodicFracKernel_eq_add_three_parts {M : ℕ} (hM : 1 ≤ M) {lam : ℝ}
    (hlam : 0 < lam) (z : PeriodicTorus d) :
    periodicFracKernel lam z = periodicFracKernel01 lam z + periodicFracKernel2M M lam z +
      periodicFracKernelTail M lam z := by
  have hsub : latticeCube (d := d) 1 ⊆ latticeCube M := fun _ hn ↦
    mem_latticeCube_iff.mpr ((mem_latticeCube_iff.mp hn).trans hM)
  have h12 : periodicFracKernel01 lam z + periodicFracKernel2M M lam z =
      ∑ n ∈ latticeCube M, (‖torusCenteredRep z - latticePoint n‖ ^ ((d : ℝ) + 2 * lam))⁻¹ := by
    rw [periodicFracKernel01_apply, periodicFracKernel2M_apply, Finset.sum_sdiff_eq_sub hsub]; ring
  rw [h12, periodicFracKernel_apply, periodicFracKernelTail_apply,
    tsum_split_finset (summable_periodicFracKernel_term hlam z)
      (fun _ ↦ by positivity) (latticeCube M)]
  congr 1; exact tsum_congr fun n ↦ by
    by_cases hn : latticeSupNorm n ≤ M <;> simp [mem_latticeCube_iff, hn, not_lt.mpr, lt_of_not_ge]
lemma periodicFracKernel01_nonneg (lam : ℝ) (z : PeriodicTorus d) :
    0 ≤ periodicFracKernel01 lam z := Finset.sum_nonneg fun _ _ ↦ by positivity
lemma periodicFracKernel2M_nonneg (M : ℕ) (lam : ℝ) (z : PeriodicTorus d) :
    0 ≤ periodicFracKernel2M M lam z := Finset.sum_nonneg fun _ _ ↦ by positivity
lemma periodicFracKernelTail_nonneg (M : ℕ) (lam : ℝ) (z : PeriodicTorus d) :
    0 ≤ periodicFracKernelTail M lam z := tsum_nonneg fun _ ↦ by split_ifs <;> positivity
lemma measurable_periodicFracKernel01 (lam : ℝ) : Measurable (@periodicFracKernel01 d lam) :=
  Finset.measurable_sum _ fun _ _ ↦
    ((measurable_torusCenteredRep.sub measurable_const).norm.pow_const _).inv
lemma measurable_periodicFracKernel2M (M : ℕ) (lam : ℝ) :
    Measurable (@periodicFracKernel2M d M lam) := Finset.measurable_sum _ fun _ _ ↦
  ((measurable_torusCenteredRep.sub measurable_const).norm.pow_const _).inv
lemma measurable_periodicFracKernelTail (M : ℕ) (lam : ℝ) :
    Measurable (@periodicFracKernelTail d M lam) := by
  refine measurable_tsum_of_nonneg (fun n ↦ ?_) (fun _ _ ↦ by split_ifs <;> positivity)
  by_cases h : M < latticeSupNorm n <;> simp only [h, ↓reduceIte]
  · exact ((measurable_torusCenteredRep.sub measurable_const).norm.pow_const _).inv
  · exact measurable_const
/-- Uniform $L^\infty$ bound on the intermediate kernel $\kappa_\lambda^{2,M}$. -/
theorem periodicFracKernel2M_le (M : ℕ) {lam : ℝ} (hlam : 0 < lam) (z : PeriodicTorus d) :
    periodicFracKernel2M M lam z ≤
      ((latticeCube (d := d) M).card : ℝ) * (Real.pi ^ ((d : ℝ) + 2 * lam))⁻¹ := by
  rw [periodicFracKernel2M_apply]
  refine (Finset.sum_le_sum (g := fun _ ↦ (Real.pi ^ ((d : ℝ) + 2 * lam))⁻¹) fun n hn ↦ ?_).trans ?_
  · rw [Finset.mem_sdiff, mem_latticeCube_iff, mem_latticeCube_iff, not_le] at hn
    exact inv_anti₀ (Real.rpow_pos_of_pos Real.pi_pos _)
      (Real.rpow_le_rpow Real.pi_pos.le
        ((le_mul_of_one_le_right Real.pi_pos.le (by exact_mod_cast hn.2.le)).trans
          (pi_mul_latticeSupNorm_le_norm_sub_latticePoint z (by rintro rfl; simp at hn)))
        (by positivity))
  · rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card Finset.sdiff_subset)
      (by positivity)
end FracKernel
/-- Uniform spatial upper bound on the tail $\kappa_\lambda^{M,\infty}$. -/
noncomputable def fracKernelTailBound (d : ℕ) (lam : ℝ) (M : ℕ) : ℝ :=
  ∑' n : Fin d → ℤ, if M < latticeSupNorm n then
    ((Real.pi * (latticeSupNorm n : ℝ)) ^ ((d : ℝ) + 2 * lam))⁻¹ else 0
lemma fracKernelTailBound_def (d : ℕ) (lam : ℝ) (M : ℕ) :
    fracKernelTailBound d lam M = ∑' n : Fin d → ℤ, if M < latticeSupNorm n then
      ((Real.pi * (latticeSupNorm n : ℝ)) ^ ((d : ℝ) + 2 * lam))⁻¹ else 0 := by rfl
private lemma tail_bound_term_le {d : ℕ} (M : ℕ) (lam : ℝ) (n : Fin d → ℤ) :
    (if M < latticeSupNorm n then
      ((Real.pi * (latticeSupNorm n : ℝ)) ^ ((d : ℝ) + 2 * lam))⁻¹ else 0) ≤
      (Real.pi ^ ((d : ℝ) + 2 * lam))⁻¹ *
        if n = 0 then 0 else ((latticeSupNorm n : ℝ) ^ ((d : ℝ) + 2 * lam))⁻¹ := by
  by_cases hlt : M < latticeSupNorm n
  · have hn0 : n ≠ 0 := by rintro rfl; simp at hlt
    simp only [hlt, hn0, ↓reduceIte, Real.mul_rpow Real.pi_pos.le (Nat.cast_nonneg _),
      mul_inv, mul_comm]; exact le_rfl
  · simp only [hlt, ↓reduceIte]; split_ifs <;> positivity
/-- Uniform spatial bound $\kappa_\lambda^{M,\infty}(z) \le \mathrm{fracKernelTailBound}$. -/
theorem periodicFracKernelTail_le_bound {d : ℕ} (M : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (z : PeriodicTorus d) : periodicFracKernelTail M lam z ≤ fracKernelTailBound d lam M := by
  set p := (d : ℝ) + 2 * lam
  have hmaj := (summable_inv_latticeSupNorm_rpow (d := d) hlam).mul_left ((Real.pi ^ p)⁻¹)
  have hsumL : Summable fun n : Fin d → ℤ ↦
      if M < latticeSupNorm n then (‖torusCenteredRep z - latticePoint n‖ ^ p)⁻¹ else 0 :=
    Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs <;> [exact le_rfl; positivity])
      (summable_periodicFracKernel_term hlam z)
  refine hsumL.tsum_le_tsum (fun n ↦ ?_) (Summable.of_nonneg_of_le
    (fun _ ↦ by split_ifs <;> positivity) (tail_bound_term_le M lam) hmaj)
  split_ifs with hlt
  · rw [Real.mul_rpow Real.pi_pos.le (Nat.cast_nonneg _), mul_inv]
    exact term_le_pi_latticeSupNorm z hlam (by rintro rfl; simp at hlt)
  · exact le_rfl
/-- Uniform tail decay $\lim_{M \to \infty} \mathrm{fracKernelTailBound}(d, \lambda, M) = 0$. -/
theorem tendsto_fracKernelTailBound_zero {d : ℕ} {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fracKernelTailBound d lam) atTop (𝓝 0) := by
  set p := (d : ℝ) + 2 * lam
  have hmaj := (summable_inv_latticeSupNorm_rpow (d := d) hlam).mul_left ((Real.pi ^ p)⁻¹)
  rw [funext (fracKernelTailBound_def d lam)]
  conv_rhs => rw [show (0 : ℝ) = ∑' _n : Fin d → ℤ, (0 : ℝ) by simp]
  refine tendsto_tsum_of_dominated_convergence hmaj (fun n ↦ tendsto_const_nhds.congr' ?_)
    (Eventually.of_forall fun M n ↦ ?_)
  · filter_upwards [eventually_ge_atTop (latticeSupNorm n)] with M hM; simp [not_lt.mpr hM]
  · rw [Real.norm_eq_abs, abs_of_nonneg (by split_ifs <;> positivity)]
    exact tail_bound_term_le M lam n
private lemma periodicFracKernel_eq_zero_add_tail0 {d : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (z : PeriodicTorus d) : periodicFracKernel lam z =
      (‖torusCenteredRep z‖ ^ ((d : ℝ) + 2 * lam))⁻¹ + periodicFracKernelTail 0 lam z := by
  rw [periodicFracKernel_apply, periodicFracKernelTail_apply,
    tsum_split_finset (summable_periodicFracKernel_term hlam z) (fun _ ↦ by positivity) {0}]
  simp only [Finset.sum_singleton, latticePoint_zero, sub_zero, Finset.mem_singleton]
  congr 1; exact tsum_congr fun n ↦ by
    by_cases hn : n = 0 <;> simp [hn, Nat.pos_iff_ne_zero, latticeSupNorm_eq_zero_iff]
/-- Uniform $L^\infty$ bound on $\kappa_\lambda(z)$ away from the diagonal ($\delta > 0$). -/
theorem exists_periodicFracKernel_le_of_le_norm {d : ℕ} {lam : ℝ} (hlam : 0 < lam) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ C ≥ 0, ∀ z : PeriodicTorus d, δ ≤ ‖torusCenteredRep z‖ → periodicFracKernel lam z ≤ C := by
  set p := (d : ℝ) + 2 * lam; have hp : 0 < p := by positivity
  refine ⟨(δ ^ p)⁻¹ + fracKernelTailBound d lam 0, add_nonneg (by positivity)
      (tsum_nonneg fun _ ↦ by split_ifs <;> positivity), fun z hz ↦ ?_⟩
  rw [periodicFracKernel_eq_zero_add_tail0 hlam z]
  exact add_le_add (inv_anti₀ (Real.rpow_pos_of_pos hδ p) (Real.rpow_le_rpow hδ.le hz hp.le))
    (periodicFracKernelTail_le_bound 0 hlam z)
/-- Positive lower bound $(\sqrt{d}\,\pi)^{-(d + 2\lambda)} \le \kappa_\lambda(z)$ for $z \ne 0$. -/
theorem inv_rpow_sqrt_pi_le_periodicFracKernel {d : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {z : PeriodicTorus d} (hz : z ≠ 0) :
    ((Real.sqrt d * Real.pi) ^ ((d : ℝ) + 2 * lam))⁻¹ ≤ periodicFracKernel lam z := by
  have hpos_z : 0 < ‖torusCenteredRep z‖ := norm_pos_iff.mpr (mt torusCenteredRep_eq_zero_iff.mp hz)
  have h0 : ((Real.sqrt d * Real.pi) ^ ((d : ℝ) + 2 * lam))⁻¹ ≤
      (‖torusCenteredRep z - latticePoint 0‖ ^ ((d : ℝ) + 2 * lam))⁻¹ := by
    rw [latticePoint_zero, sub_zero]; exact inv_anti₀ (Real.rpow_pos_of_pos hpos_z _)
      (Real.rpow_le_rpow hpos_z.le (norm_torusCenteredRep_le z) (by positivity))
  exact h0.trans <| (summable_periodicFracKernel_term hlam z).le_tsum 0 fun _ _ ↦ by positivity
/-- Strict positivity of $\kappa_\lambda(z)$ for all $z \ne 0$ when $0 < \lambda$. -/
theorem periodicFracKernel_pos_of_ne_zero {d : ℕ} [NeZero d] {lam : ℝ} (hlam : 0 < lam)
    {z : PeriodicTorus d} (hz : z ≠ 0) : 0 < periodicFracKernel lam z := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  exact (inv_pos.mpr (Real.rpow_pos_of_pos (mul_pos (Real.sqrt_pos.mpr hd) Real.pi_pos) _)).trans_le
    (inv_rpow_sqrt_pi_le_periodicFracKernel hlam hz)
/-- Fractional Poincaré inequality on $\mathbb{T}^d$ (Bényi–Oh). -/
theorem benyi_oh_fractional_poincare {d : ℕ} [NeZero d] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {lam : ℝ} (hlam : 0 < lam) {f : PeriodicTorus d → H}
    (hf : MemLp f 2 volume) (hE : Integrable (fun p : PeriodicTorus d × PeriodicTorus d ↦
      ‖f p.1 - f p.2‖ ^ 2 * periodicFracKernel lam (p.1 - p.2)) volume) :
    ∫ x : PeriodicTorus d, ‖f x - torusMean f‖ ^ 2 ≤
      ((Real.sqrt d * Real.pi) ^ ((d : ℝ) + 2 * lam) / (2 * (2 * Real.pi) ^ d)) *
        ∫ p : PeriodicTorus d × PeriodicTorus d,
          ‖f p.1 - f p.2‖ ^ 2 * periodicFracKernel lam (p.1 - p.2) := by
  set C := (Real.sqrt d * Real.pi) ^ ((d : ℝ) + 2 * lam)
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hCpos : 0 < C := Real.rpow_pos_of_pos (mul_pos (Real.sqrt_pos.mpr hd) Real.pi_pos) _
  have hf2 : Integrable (fun x ↦ ‖f x‖ ^ 2) volume := by
    simpa using hf.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  have hfprod : Integrable (fun p : PeriodicTorus d × PeriodicTorus d ↦ ‖f p.1 - f p.2‖ ^ 2)
      volume := by
    refine (((hf2.const_mul 2).comp_fst volume).add ((hf2.const_mul 2).comp_snd volume)).mono'
      (((hf.aestronglyMeasurable.comp_fst.sub hf.aestronglyMeasurable.comp_snd).norm).pow 2)
      (Eventually.of_forall fun p ↦ ?_)
    dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [norm_sub_le (f p.1) (f p.2), norm_nonneg (f p.1 - f p.2), norm_nonneg (f p.1),
      norm_nonneg (f p.2), sq_nonneg (‖f p.1‖ - ‖f p.2‖)]
  have hae : ∀ᵐ p : PeriodicTorus d × PeriodicTorus d ∂volume,
      ‖f p.1 - f p.2‖ ^ 2 ≤ C * (‖f p.1 - f p.2‖ ^ 2 * periodicFracKernel lam (p.1 - p.2)) := by
    have hdiag : ∀ᵐ p : PeriodicTorus d × PeriodicTorus d ∂volume, p.1 ≠ p.2 := by
      rw [ae_iff]; simpa [Classical.not_not] using volume_diag_periodicTorus_eq_zero (d := d)
    filter_upwards [hdiag] with p hp
    have h1 : 1 ≤ C * periodicFracKernel lam (p.1 - p.2) := by
      simpa [C, mul_inv_cancel₀ hCpos.ne'] using mul_le_mul_of_nonneg_left
        (inv_rpow_sqrt_pi_le_periodicFracKernel hlam (sub_ne_zero.mpr hp)) hCpos.le
    nlinarith [sq_nonneg ‖f p.1 - f p.2‖]
  rw [integral_norm_sub_torusMean_sq_eq hf, ← integral_prod _ hfprod, div_eq_mul_inv,
    mul_comm C _, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← integral_const_mul]; exact integral_mono_ae hfprod (hE.const_mul C) hae
/-! ### 3. Near-diagonal integrability of $\|z_{\mathrm{rep}}\|^2 \kappa_\lambda(z)$ -/
private noncomputable def centeredDomain (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  WithLp.ofLp ⁻¹' (Set.univ.pi fun _ : Fin d ↦ Ioc (-Real.pi) (-Real.pi + 2 * Real.pi))
private lemma measurableSet_centeredDomain (d : ℕ) : MeasurableSet (centeredDomain d) :=
  (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable <|
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
private lemma measurePreserving_torusQuot_centeredDomain (d : ℕ) :
    MeasurePreserving (@torusQuot d) (volume.restrict (centeredDomain d)) volume := by
  let I : Set ℝ := Ioc (-Real.pi) (-Real.pi + 2 * Real.pi)
  let Q : Set (Fin d → ℝ) := Set.univ.pi fun _ : Fin d ↦ I
  have h1 : MeasurePreserving (@WithLp.ofLp 2 (Fin d → ℝ)) (volume.restrict (centeredDomain d))
      (volume.restrict Q) := (PiLp.volume_preserving_ofLp (Fin d)).restrict_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc)
  have hmk : MeasurePreserving ((↑) : ℝ → AddCircle (2 * Real.pi)) (volume.restrict I) volume :=
    AddCircle.measurePreserving_mk (2 * Real.pi) (-Real.pi)
  have h2 : MeasurePreserving (fun (x : Fin d → ℝ) (i : Fin d) ↦ (x i : AddCircle (2 * Real.pi)))
      (volume.restrict Q) volume := by
    change MeasurePreserving _ ((Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)).restrict Q) _
    rw [Measure.restrict_pi_pi (μ := fun _ : Fin d ↦ (volume : Measure ℝ)) (fun _ : Fin d ↦ I)]
    exact ⟨measurable_pi_iff.mpr fun i ↦ AddCircle.measurable_mk'.comp (measurable_pi_apply i),
      (Measure.pi_map_pi (μ := fun _ : Fin d ↦ volume.restrict I)
        (f := fun _ : Fin d ↦ ((↑) : ℝ → AddCircle (2 * Real.pi)))
        (hμ := fun _ ↦ by rw [hmk.map_eq]; infer_instance)
        (fun _ ↦ AddCircle.measurable_mk'.aemeasurable)).trans (by simp_rw [hmk.map_eq]; rfl)⟩
  simpa only [show ((fun (x : Fin d → ℝ) (i : Fin d) ↦ (x i : AddCircle (2 * Real.pi))) ∘
      @WithLp.ofLp 2 (Fin d → ℝ)) = @torusQuot d by ext y i; simp] using h2.comp h1
private lemma torusCenteredRep_torusQuot_of_mem {d : ℕ} {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ centeredDomain d) : torusCenteredRep (torusQuot y) = y := by
  ext i; have hi : y i ∈ Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := hy i (mem_univ i)
  simpa using congrArg Subtype.val (AddCircle.equivIoc_coe_eq (p := 2 * Real.pi) (a := -Real.pi) hi)
section NearDiag
variable {d : ℕ} [NeZero d]
/-- Every singleton $\{z_0\}$ on $\mathbb{T}^d$ has Haar measure zero in dimension $d \ge 1$. -/
theorem volume_singleton_periodicTorus_eq_zero (z₀ : PeriodicTorus d) :
    (volume : Measure (PeriodicTorus d)) {z₀} = 0 := by
  rw [show ({z₀} : Set (PeriodicTorus d)) = univ.pi fun i ↦ {z₀ i} by ext z; simp [funext_iff]]
  change (Measure.pi fun _ : Fin d ↦ (volume : Measure (AddCircle (2 * Real.pi))))
      (univ.pi fun i ↦ {z₀ i}) = 0
  rw [Measure.pi_pi]
  have h1 : ∀ i : Fin d, (volume : Measure (AddCircle (2 * Real.pi))) {z₀ i} = 0 := fun i ↦ by
    rw [← Metric.closedBall_zero, AddCircle.volume_closedBall]
    simp [min_eq_right (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  simp [h1, zero_pow (NeZero.ne d)]
/-- Power-law integrability of $\|z_{\mathrm{rep}}\|^p$ on $\mathbb{T}^d$ for every $p > -d$. -/
theorem integrable_rpow_norm_torusCenteredRep {p : ℝ} (hp : -(d : ℝ) < p) :
    Integrable (fun z : PeriodicTorus d ↦ ‖torusCenteredRep z‖ ^ p) volume := by
  have hfin : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [finrank_euclideanSpace, Fintype.card_fin]; exact Nat.pos_of_ne_zero (NeZero.ne d)
  have hα : -p < (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) := by
    rw [finrank_euclideanSpace, Fintype.card_fin]; linarith
  have hsub : centeredDomain d ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt d * Real.pi + 1) := fun y hy ↦ by
    rw [Metric.mem_ball, dist_zero_right, ← torusCenteredRep_torusQuot_of_mem hy]
    linarith [norm_torusCenteredRep_le (torusQuot y)]
  have hon : IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ p) (centeredDomain d) volume :=
    (integrableOn_ball_of_norm_le_rpow hfin (C := 1) hα
      (Eventually.of_forall fun _ ↦ by rw [Real.norm_of_nonneg (by positivity), one_mul, neg_neg])
      (measurable_norm.pow_const p).aestronglyMeasurable).mono_set hsub
  rw [← (measurePreserving_torusQuot_centeredDomain d).integrable_comp
    (measurable_torusCenteredRep.norm.pow_const p).aestronglyMeasurable]
  exact hon.congr_fun
    (fun y hy ↦ by simp [Function.comp_apply, torusCenteredRep_torusQuot_of_mem hy])
    (measurableSet_centeredDomain d)
private lemma integrable_rpow_norm_mul_periodicFracKernel {lam q : ℝ} (hlam0 : 0 < lam)
    (hqp : 2 * lam < q) :
    Integrable (fun z : PeriodicTorus d ↦ ‖torusCenteredRep z‖ ^ q * periodicFracKernel lam z)
      volume := by
  set p := (d : ℝ) + 2 * lam; have hq0 : 0 < q := by linarith
  have hrpow : Integrable (fun z : PeriodicTorus d ↦ ‖torusCenteredRep z‖ ^ (q - p)) volume :=
    integrable_rpow_norm_torusCenteredRep (by dsimp [p]; linarith)
  refine (hrpow.add (integrable_const ((Real.sqrt d * Real.pi) ^ q *
      fracKernelTailBound d lam 0))).mono'
    (((measurable_torusCenteredRep.norm.pow_const q).mul
      (measurable_periodicFracKernel lam)).aestronglyMeasurable) (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
    (periodicFracKernel_nonneg lam z))]
  by_cases hz : z = 0
  · subst hz; simp only [torusCenteredRep_zero, norm_zero, Real.zero_rpow hq0.ne', zero_mul,
      Pi.add_apply, fracKernelTailBound_def]
    exact add_nonneg (Real.rpow_nonneg le_rfl _)
      (mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ by split_ifs <;> positivity))
  · have hpos : 0 < ‖torusCenteredRep z‖ :=
      norm_pos_iff.mpr (mt torusCenteredRep_eq_zero_iff.mp hz)
    rw [periodicFracKernel_eq_zero_add_tail0 hlam0 z, mul_add,
      show ‖torusCenteredRep z‖ ^ q * (‖torusCenteredRep z‖ ^ p)⁻¹ = ‖torusCenteredRep z‖ ^ (q - p)
        by rw [← Real.rpow_neg hpos.le, ← Real.rpow_add hpos, sub_eq_add_neg]]
    exact add_le_add le_rfl (mul_le_mul
      (Real.rpow_le_rpow (norm_nonneg _) (norm_torusCenteredRep_le z) hq0.le)
      (periodicFracKernelTail_le_bound 0 hlam0 z) (periodicFracKernelTail_nonneg 0 lam z)
      (by positivity))
/-- Near-diagonal integrability of $\|z_{\mathrm{rep}}\|^2 \kappa_\lambda(z)$ for
$0 < \lambda < 1$. -/
theorem integrable_norm_sq_mul_periodicFracKernel {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    Integrable (fun z : PeriodicTorus d ↦ ‖torusCenteredRep z‖ ^ 2 * periodicFracKernel lam z)
      volume :=
  (integrable_rpow_norm_mul_periodicFracKernel (q := 2) hlam0 (by linarith)).congr
    (Eventually.of_forall fun _ ↦ by simp)
/-- Product-torus integrability of $\|(x - y)_{\mathrm{rep}}\|^2 \kappa_\lambda(x - y)$. -/
theorem integrable_prod_norm_sq_mul_periodicFracKernel {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    Integrable (fun p : PeriodicTorus d × PeriodicTorus d ↦
      ‖torusCenteredRep (p.1 - p.2)‖ ^ 2 * periodicFracKernel lam (p.1 - p.2)) volume := by
  have hint := integrable_norm_sq_mul_periodicFracKernel (d := d) hlam0 hlam1
  have hmeas : AEStronglyMeasurable (fun p : PeriodicTorus d × PeriodicTorus d ↦
      ‖torusCenteredRep (p.1 - p.2)‖ ^ 2 * periodicFracKernel lam (p.1 - p.2))
      (volume.prod volume) :=
    (((measurable_torusCenteredRep.norm.pow_const 2).mul
      (measurable_periodicFracKernel lam)).comp
        (measurable_fst.sub measurable_snd)).aestronglyMeasurable
  have hsymm : ∀ x y : PeriodicTorus d,
      ‖torusCenteredRep (x - y)‖ ^ 2 * periodicFracKernel lam (x - y) =
        ‖torusCenteredRep (y - x)‖ ^ 2 * periodicFracKernel lam (y - x) := fun x y ↦ by
    rw [(neg_sub y x).symm, norm_torusCenteredRep_neg, periodicFracKernel_neg]
  change Integrable _ (volume.prod volume); rw [integrable_prod_iff hmeas]
  refine ⟨Eventually.of_forall fun x ↦ by simp_rw [hsymm x]; exact hint.comp_sub_right x, ?_⟩
  refine (integrable_const (∫ z : PeriodicTorus d,
    ‖‖torusCenteredRep z‖ ^ 2 * periodicFracKernel lam z‖)).congr (Eventually.of_forall fun x ↦ ?_)
  simp_rw [hsymm x]; exact (integral_sub_right_eq_self _ x).symm
/-- Vanishing of $\lim_{\delta \to 0^+} \int_{\|z_{\mathrm{rep}}\| < \delta} \|z_{\mathrm{rep}}\|^2
\kappa_\lambda(z)\,dz = 0$ for $0 < \lambda < 1$. -/
theorem tendsto_setIntegral_norm_sq_mul_periodicFracKernel_zero {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    Tendsto (fun δ : ℝ ↦ ∫ z in {z : PeriodicTorus d | ‖torusCenteredRep z‖ < δ},
      ‖torusCenteredRep z‖ ^ 2 * periodicFracKernel lam z) (𝓝[>] 0) (𝓝 0) := by
  let g : PeriodicTorus d → ℝ := fun z ↦ ‖torusCenteredRep z‖ ^ 2 * periodicFracKernel lam z
  have hg : Integrable g volume := integrable_norm_sq_mul_periodicFracKernel hlam0 hlam1
  have hms : ∀ δ : ℝ, MeasurableSet {z : PeriodicTorus d | ‖torusCenteredRep z‖ < δ} :=
    fun δ ↦ measurableSet_lt measurable_torusCenteredRep.norm measurable_const
  have h0 : (0 : ℝ) = ∫ _z : PeriodicTorus d, (0 : ℝ) := (integral_zero (PeriodicTorus d) ℝ).symm
  rw [funext fun δ ↦ (integral_indicator (hms δ)).symm]; conv_rhs => rw [h0]
  refine tendsto_integral_filter_of_dominated_convergence (fun z ↦ ‖g z‖)
    (Eventually.of_forall fun δ ↦ hg.aestronglyMeasurable.indicator (hms δ))
    (Eventually.of_forall fun _ ↦ Eventually.of_forall fun z ↦ norm_indicator_le_norm_self g z)
    hg.norm ?_
  have hae : ∀ᵐ z : PeriodicTorus d ∂volume, z ≠ 0 := by
    rw [ae_iff]
    simpa [Classical.not_not] using volume_singleton_periodicTorus_eq_zero (0 : PeriodicTorus d)
  filter_upwards [hae] with z hz; refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (norm_pos_iff.mpr (mt torusCenteredRep_eq_zero_iff.mp hz))]
    with δ hδ; simp [not_lt.mpr hδ.2.le]
/-- Integrability of $\|z_{\mathrm{rep}}\| \kappa_\lambda(z)$ for $0 < \lambda < 1 / 2$. -/
theorem integrable_norm_mul_periodicFracKernel_of_lt_half {lam : ℝ} (hlam0 : 0 < lam)
    (hlam : lam < 1 / 2) :
    Integrable (fun z : PeriodicTorus d ↦ ‖torusCenteredRep z‖ * periodicFracKernel lam z) volume :=
  (integrable_rpow_norm_mul_periodicFracKernel (q := 1) hlam0 (by linarith)).congr
    (Eventually.of_forall fun _ ↦ by simp [Real.rpow_one])
end NearDiag
end Papers.arxiv_2412_09590
