module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Benfenati, Alessio Marta, "A
   singular Riemannian Geometry Approach to Deep Neural Networks III. Piecewise Differentiable
   Layers and Random Walks on $n$-dimensional Classes", arXiv:2404.06104,
   https://arxiv.org/abs/2404.06104v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06104.NullCurvesAndDistance
public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Geometry.Manifold.Diffeomorph

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.Connected.PathConnected
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Opens

/-!
# Level-Set Submanifolds, Neural Network Geometry, and Random Walks

Formalizes regular level sets, level-curve equivalence, embedded submanifold structure of
connected level-set components, smooth neural networks (`SmoothNet` API, `SmoothLayer` API,
`twoLayerWitness`), null-vector integral curves, Euler-step `o(δ)` asymptotics, polygonal walks
(`polygonalCurve`), and MNIST mesh complexity (`mnist_meshPointCount_gt`) from `arXiv:2404.06104`.

## Formalization notes

None in this module; see `Papers/arxiv_2404_06104/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2404_06104

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal Manifold NNReal Asymptotics

noncomputable section

section LevelCurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Critical set `{x ∈ D | Df_x = 0}` of a scalar function `f : E → ℝ` on `D ⊆ E`. -/
def critSet (D : Set E) (f : E → ℝ) : Set E := {x ∈ D | fderiv ℝ f x = 0}

@[simp] lemma mem_critSet_iff (D : Set E) (f : E → ℝ) (x : E) :
    x ∈ critSet D f ↔ x ∈ D ∧ fderiv ℝ f x = 0 := by rfl

/-- Removing the critical set of a `C^1` function from an open set `D` leaves an open set. -/
theorem isOpen_sdiff_critSet {D : Set E} {f : E → ℝ} (hD : IsOpen D) (hf : ContDiffOn ℝ 1 f D) :
    IsOpen (D \ critSet D f) := by
  rw [isOpen_iff_mem_nhds]; intro x ⟨hxD, hxcrit⟩
  have hcont : ContinuousAt (fderiv ℝ f) x :=
    ((hf.contDiffAt (hD.mem_nhds hxD)).fderiv_right (m := 0) le_rfl).continuousAt
  filter_upwards [hD.mem_nhds hxD,
    hcont.preimage_mem_nhds (isClosed_singleton.isOpen_compl.mem_nhds fun h ↦ hxcrit ⟨hxD, h⟩)]
    with y hyD hyne using ⟨hyD, fun h ↦ hyne h.2⟩

/-- A `C^1` scalar function on `D` is a submersion on `D \ critSet D f`. -/
theorem isSubmersionOnOpen_sdiff_critSet {D : Set E} {f : E → ℝ} (_hD : IsOpen D)
    (hf : ContDiffOn ℝ 1 f D) : IsSubmersionOnOpen (D \ critSet D f) f := by
  rw [isSubmersionOnOpen_iff_surjective_fderiv]
  refine ⟨hf.mono sdiff_subset, fun x ⟨hxD, hxcrit⟩ y ↦ ?_⟩
  obtain ⟨v, hv⟩ : ∃ v : E, fderiv ℝ f x v ≠ 0 := by
    by_contra h; push Not at h; exact hxcrit ⟨hxD, ContinuousLinearMap.ext h⟩
  exact ⟨(y / fderiv ℝ f x v) • v, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]⟩

/-- For a submersion on `D`, the critical set is empty. -/
lemma critSet_eq_empty_of_isSubmersionOnOpen {D : Set E} {f : E → ℝ}
    (hf : IsSubmersionOnOpen D f) : critSet D f = ∅ := by
  rw [isSubmersionOnOpen_iff_surjective_fderiv] at hf
  exact eq_empty_of_forall_notMem fun x ⟨hxD, hx0⟩ ↦ by
    obtain ⟨v, hv⟩ := hf.2 x hxD 1; simp [hx0] at hv

/-- Level-curve equivalence on `D`: `x, y ∈ D` joined by a piecewise `C^1` curve in `D` along
which `f` is constant. -/
def LevelCurveEquiv (D : Set E) (f : E → ℝ) (x y : E) : Prop :=
  x ∈ D ∧ ∃ γ : ℝ → E, TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 γ 0 1 ∧
    MapsTo γ (Icc 0 1) D ∧ γ 0 = x ∧ γ 1 = y ∧ ∀ s ∈ Icc (0 : ℝ) 1, f (γ s) = f x

lemma levelCurveEquiv_def (D : Set E) (f : E → ℝ) (x y : E) :
    LevelCurveEquiv D f x y ↔
      x ∈ D ∧ ∃ γ : ℝ → E, TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 γ 0 1 ∧
        MapsTo γ (Icc 0 1) D ∧ γ 0 = x ∧ γ 1 = y ∧ ∀ s ∈ Icc (0 : ℝ) 1, f (γ s) = f x := by
  rfl

lemma LevelCurveEquiv.mem_left {D : Set E} {f : E → ℝ} {x y : E}
    (h : LevelCurveEquiv D f x y) : x ∈ D := (levelCurveEquiv_def D f x y).1 h |>.1

lemma LevelCurveEquiv.mem_right {D : Set E} {f : E → ℝ} {x y : E}
    (h : LevelCurveEquiv D f x y) : y ∈ D := by
  obtain ⟨_, γ, _, hmap, _, rfl, _⟩ := (levelCurveEquiv_def D f x y).1 h
  exact hmap ⟨zero_le_one, le_rfl⟩

lemma LevelCurveEquiv.refl {D : Set E} {f : E → ℝ} {x : E} (hx : x ∈ D) :
    LevelCurveEquiv D f x x :=
  (levelCurveEquiv_def D f x x).2
    ⟨hx, fun _ ↦ x, isPiecewiseContMDiffOn_const x zero_lt_one, fun _ _ ↦ hx, rfl, rfl,
      fun _ _ ↦ rfl⟩

lemma LevelCurveEquiv.symm {D : Set E} {f : E → ℝ} {x y : E} (h : LevelCurveEquiv D f x y) :
    LevelCurveEquiv D f y x := by
  obtain ⟨_, γ, hγ, hmap, h0, h1, hc⟩ := (levelCurveEquiv_def D f x y).1 h
  refine (levelCurveEquiv_def D f y x).2 ⟨h1 ▸ hmap ⟨zero_le_one, le_rfl⟩, reverseCurve γ,
    isPiecewiseContMDiffOn_reverse hγ, fun s hs ↦ ?_, by simp [h1], by simp [h0], fun s hs ↦ ?_⟩
  · rw [reverseCurve_apply]; exact hmap ⟨by linarith [hs.2], by linarith [hs.1]⟩
  · rw [reverseCurve_apply]
    exact (hc (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).trans
      (h1 ▸ hc 1 ⟨zero_le_one, le_rfl⟩).symm

lemma LevelCurveEquiv.trans {D : Set E} {f : E → ℝ} {x y z : E}
    (h₁ : LevelCurveEquiv D f x y) (h₂ : LevelCurveEquiv D f y z) : LevelCurveEquiv D f x z := by
  obtain ⟨hx, γ₁, hγ₁, hmap₁, h10, h11, h1c⟩ := (levelCurveEquiv_def D f x y).1 h₁
  obtain ⟨_, γ₂, hγ₂, hmap₂, h20, h21, h2c⟩ := (levelCurveEquiv_def D f y z).1 h₂
  refine (levelCurveEquiv_def D f x z).2 ⟨hx, Manifold.SingularRiemannianMetric.concatPath γ₁ γ₂,
    Manifold.SingularRiemannianMetric.isPiecewiseContMDiffOn_concatPath hγ₁ hγ₂
      (h11.trans h20.symm),
    fun s hs ↦ ?_, by simp [h10], by simp [h21], fun s hs ↦ ?_⟩
  · rw [Manifold.SingularRiemannianMetric.concatPath_def]
    split_ifs with hle
    · exact hmap₁ ⟨by linarith [hs.1], by linarith⟩
    · exact hmap₂ ⟨by linarith [not_le.mp hle], by linarith [hs.2]⟩
  · rw [Manifold.SingularRiemannianMetric.concatPath_def]
    split_ifs with hle
    · exact h1c (2 * s) ⟨by linarith [hs.1], by linarith⟩
    · exact (h2c (2 * s - 1) ⟨by linarith [not_le.mp hle], by linarith [hs.2]⟩).trans
        (h11 ▸ h1c 1 ⟨zero_le_one, le_rfl⟩)

private lemma isPiecewiseContMDiffOn_opens_of_ambient (U : TopologicalSpace.Opens E)
    {γ : ℝ → U} {γ₀ : ℝ → E} {a b : ℝ}
    (hγ₀ : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 γ₀ a b)
    (heq : EqOn (Subtype.val ∘ γ) γ₀ (Icc a b)) :
    TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 γ a b := by
  obtain ⟨n, τ, hτ0, hτlast, hτstrict, hpieces⟩ := hγ₀.exists_partition
  have hmono : Monotone τ := Fin.strictMono_iff_lt_succ.mpr hτstrict |>.monotone
  refine .of_partition τ hτ0 hτlast hτstrict fun i ↦ ?_
  have hsub : Icc (τ i.castSucc) (τ i.succ) ⊆ Icc a b :=
    Icc_subset_Icc (hτ0 ▸ hmono (Fin.zero_le i.castSucc)) (hτlast ▸ hmono (Fin.le_last i.succ))
  exact (TauCeti.ContMDiffOn.subtypeVal_comp_iff U γ (Icc (τ i.castSucc) (τ i.succ))).1
    ((hpieces i).congr fun t ht ↦ heq (hsub ht))

private lemma hasDerivWithinAt_comp_of_contDiffOn {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {D : Set E} {f : E → G} {γ : ℝ → E} {u v s : ℝ} (hD : IsOpen D)
    (hf : ContDiffOn ℝ 1 f D) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ (Icc u v))
    (hmap : MapsTo γ (Icc u v) D) (hs : s ∈ Icc u v) :
    HasDerivWithinAt (f ∘ γ) (fderiv ℝ f (γ s) (derivWithin γ (Icc u v) s)) (Icc u v) s :=
  ((hf.contDiffAt (hD.mem_nhds (hmap hs))).differentiableAt one_ne_zero).hasFDerivAt
    |>.comp_hasDerivWithinAt s
      ((contMDiffOn_iff_contDiffOn.1 hγ).differentiableOn one_ne_zero s hs).hasDerivWithinAt

private lemma isConst_along_null_piecewise {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {D : Set E} {f : E → G} (hD : IsOpen D) (hf : ContDiffOn ℝ 1 f D) {γ : ℝ → E} {a b : ℝ}
    (hmap : MapsTo γ (Icc a b) D) (hnull : ∃ (n : ℕ) (τ : Fin (n + 2) → ℝ),
      τ 0 = a ∧ τ (Fin.last (n + 1)) = b ∧ (∀ i : Fin (n + 1), τ i.castSucc < τ i.succ) ∧
      ∀ i : Fin (n + 1), ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ (Icc (τ i.castSucc) (τ i.succ)) ∧
        ∀ s ∈ Ioo (τ i.castSucc) (τ i.succ),
          derivWithin γ (Icc (τ i.castSucc) (τ i.succ)) s ∈ (fderiv ℝ f (γ s)).ker) :
    ∀ s ∈ Icc a b, f (γ s) = f (γ a) := by
  obtain ⟨n, τ, hτ0, hτlast, hτstrict, hpieces⟩ := hnull
  have hmono : Monotone τ := Fin.strictMono_iff_lt_succ.mpr hτstrict |>.monotone
  have hpiece : ∀ i : Fin (n + 1), ∀ s ∈ Icc (τ i.castSucc) (τ i.succ),
      f (γ s) = f (γ (τ i.castSucc)) := fun i s hs ↦ by
    have hsub : Icc (τ i.castSucc) (τ i.succ) ⊆ Icc a b :=
      Icc_subset_Icc (hτ0 ▸ hmono (Fin.zero_le i.castSucc)) (hτlast ▸ hmono (Fin.le_last i.succ))
    have hcont : ContinuousOn (f ∘ γ) (Icc (τ i.castSucc) (τ i.succ)) :=
      hf.continuousOn.comp (hpieces i).1.continuousOn (hmap.mono_left hsub)
    have hdiff : DifferentiableOn ℝ (f ∘ γ) (Ioo (τ i.castSucc) (τ i.succ)) := fun t ht ↦
      ((hasDerivWithinAt_comp_of_contDiffOn hD hf (hpieces i).1 (hmap.mono_left hsub)
        (Ioo_subset_Icc_self ht)).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)).differentiableAt.differentiableWithinAt
    have hfderiv : (Ioo (τ i.castSucc) (τ i.succ)).EqOn (fderiv ℝ (f ∘ γ)) 0 := fun t ht ↦ by
      have hhas := (hasDerivWithinAt_comp_of_contDiffOn hD hf (hpieces i).1 (hmap.mono_left hsub)
        (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
      rw [show fderiv ℝ f (γ t) (derivWithin γ (Icc (τ i.castSucc) (τ i.succ)) t) = 0 from
        (hpieces i).2 t ht] at hhas
      rw [hhas.hasFDerivAt.fderiv]; simp
    obtain ⟨c, hc⟩ := isOpen_Ioo.exists_is_const_of_fderiv_eq_zero isPreconnected_Ioo hdiff hfderiv
    have hconst_icc : EqOn (f ∘ γ) (fun _ ↦ c) (Icc (τ i.castSucc) (τ i.succ)) :=
      EqOn.of_subset_closure hc hcont continuousOn_const Ioo_subset_Icc_self
        (closure_Ioo (hτstrict i).ne).symm.subset
    exact (hconst_icc hs).trans (hconst_icc (left_mem_Icc.2 (hτstrict i).le)).symm
  have hind : ∀ k (hk : k ≤ n + 1), ∀ s ∈ Icc a (τ ⟨k, Nat.lt_succ_of_le hk⟩),
      f (γ s) = f (γ a) := by
    intro k; induction k with
    | zero => intro _ s hs; rw [le_antisymm (by simpa [hτ0] using hs.2) hs.1]
    | succ k ih =>
      intro hk s hs; let i : Fin (n + 1) := ⟨k, Nat.lt_of_succ_le hk⟩
      rcases le_total s (τ i.castSucc) with hle | hge
      · exact ih i.2.le s ⟨hs.1, hle⟩
      · exact (hpiece i s ⟨hge, hs.2⟩).trans
          (ih i.2.le _ ⟨hτ0 ▸ hmono (Fin.zero_le i.castSucc), le_rfl⟩)
  exact fun s hs ↦ hind (n + 1) le_rfl s (by
    rwa [show (⟨n + 1, Nat.lt_succ_of_le le_rfl⟩ : Fin (n + 2)) = Fin.last (n + 1) from rfl,
      hτlast])

/-- On an open set `D ⊆ E`, `LevelCurveEquiv D f` coincides with `NullCurveEquiv` for `f^* g_Euc`.
-/
theorem levelCurveEquiv_iff_nullCurveEquiv {D : Set E} {f : E → ℝ} (hD : IsOpen D)
    (hf : ContDiffOn ℝ 1 f D) (x y : (⟨D, hD⟩ : TopologicalSpace.Opens E)) :
    LevelCurveEquiv D f x.1 y.1 ↔
      NullCurveEquiv (pullbackFromAmbient ⟨D, hD⟩ f hf (ofEuclidean ℝ 0)) x y := by
  let U : TopologicalSpace.Opens E := ⟨D, hD⟩
  rw [nullCurveEquiv_def]
  constructor
  · intro h
    obtain ⟨_, γ, hγ, hmap, h0, h1, hconst⟩ := (levelCurveEquiv_def D f x.1 y.1).1 h
    let _ := Classical.propDecidable
    let γU : ℝ → U := fun t ↦ if ht : γ t ∈ D then ⟨γ t, ht⟩ else x
    have heq : EqOn (Subtype.val ∘ γU) γ (Icc 0 1) := fun t ht ↦ by simp [γU, hmap ht]
    have hγU : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 γU 0 1 :=
      isPiecewiseContMDiffOn_opens_of_ambient U hγ heq
    obtain ⟨n, τ, hτ0, hτlast, hτstrict, hpieces⟩ := hγU.exists_partition
    have hmono : Monotone τ := Fin.strictMono_iff_lt_succ.mpr hτstrict |>.monotone
    refine ⟨γU, (isNullCurve_def _ _ _ _).2
      ⟨hγU, n, τ, hτ0, hτlast, hτstrict, fun i ↦ ⟨hpieces i, fun s hs ↦ ?_⟩⟩,
      Subtype.ext (by simpa [h0] using heq (left_mem_Icc.2 zero_le_one)),
      Subtype.ext (by simpa [h1] using heq (right_mem_Icc.2 zero_le_one))⟩
    have hsub : Icc (τ i.castSucc) (τ i.succ) ⊆ Icc 0 1 :=
      Icc_subset_Icc (hτ0 ▸ hmono (Fin.zero_le i.castSucc)) (hτlast ▸ hmono (Fin.le_last i.succ))
    have hs01 : s ∈ Ioo (0 : ℝ) 1 :=
      ⟨(hτ0 ▸ hmono (Fin.zero_le i.castSucc)).trans_lt hs.1,
        hs.2.trans_le (hτlast ▸ hmono (Fin.le_last i.succ))⟩
    have hev : (Subtype.val ∘ γU) =ᶠ[𝓝 s] γ :=
      Filter.eventually_of_mem (Icc_mem_nhds hs01.1 hs01.2) fun t ht ↦ heq ht
    have hmf_eq : tangentToAmbient (γU s) (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γU s 1) =
        derivWithin γ (Icc (τ i.castSucc) (τ i.succ)) s := by
      rw [tangentToAmbient_apply, ← TauCeti.Manifold.mfderiv_subtype_val_comp_apply,
        mfderiv_eq_fderiv, hev.fderiv_eq]
      change fderiv ℝ γ s 1 = _
      rw [fderiv_eq_smul_deriv, one_smul]
      exact (derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)).symm
    have hγ_piece : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ (Icc (τ i.castSucc) (τ i.succ)) :=
      ((TauCeti.ContMDiffOn.subtypeVal_comp_iff U γU _).2 (hpieces i)).congr
        fun t ht ↦ (heq (hsub ht)).symm
    have hhas := hasDerivWithinAt_comp_of_contDiffOn hD hf hγ_piece (hmap.mono_left hsub)
      (Ioo_subset_Icc_self hs)
    have hz : HasDerivWithinAt (f ∘ γ) 0 (Icc (τ i.castSucc) (τ i.succ)) s :=
      (hasDerivWithinAt_const s _ (f x.1)).congr_of_mem (fun t ht ↦ hconst t (hsub ht))
        (Ioo_subset_Icc_self hs)
    rw [mem_nullSubspace_pullbackFromAmbient_iff U f hf (ofEuclidean ℝ 0)
      (isPosDef_ofEuclidean 0), hmf_eq]
    change fderiv ℝ f ((Subtype.val ∘ γU) s)
      (derivWithin γ (Icc (τ i.castSucc) (τ i.succ)) s) = 0
    rw [heq (hsub (Ioo_subset_Icc_self hs))]
    exact (hhas.derivWithin (uniqueDiffOn_Icc (hτstrict i) s (Ioo_subset_Icc_self hs))).symm.trans
      (hz.derivWithin (uniqueDiffOn_Icc (hτstrict i) s (Ioo_subset_Icc_self hs)))
  · rintro ⟨γU, hnull, h0, h1⟩
    obtain ⟨hγU, n, τ, hτ0, hτlast, hτstrict, hpieces⟩ := (isNullCurve_def _ _ _ _).1 hnull
    let γ : ℝ → E := Subtype.val ∘ γU
    have hγ : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 γ 0 1 :=
      Manifold.SingularRiemannianMetric.isPiecewiseContMDiffOn_comp_contMDiff hγU
        (contMDiff_subtype_val.of_le le_top)
    have hmap : MapsTo γ (Icc 0 1) D := fun t _ ↦ (γU t).2
    have hγ0 : γ 0 = x.1 := congrArg Subtype.val h0
    have hγ1 : γ 1 = y.1 := congrArg Subtype.val h1
    refine (levelCurveEquiv_def D f x.1 y.1).2 ⟨x.2, γ, hγ, hmap, hγ0, hγ1, fun s hs ↦ ?_⟩
    refine hγ0 ▸ isConst_along_null_piecewise hD hf hmap ⟨n, τ, hτ0, hτlast, hτstrict,
      fun i ↦ ⟨(TauCeti.ContMDiffOn.subtypeVal_comp_iff U γU _).2 (hpieces i).1,
        fun t ht ↦ ?_⟩⟩ s hs
    have hmem := (mem_nullSubspace_pullbackFromAmbient_iff U f hf
      (ofEuclidean ℝ 0) (isPosDef_ofEuclidean 0) (γU t) _).1 ((hpieces i).2 t ht)
    have hdv : derivWithin γ (Icc (τ i.castSucc) (τ i.succ)) t =
        tangentToAmbient (γU t) (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γU t 1) := by
      have hm : tangentToAmbient (γU t) (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γU t 1) = fderiv ℝ γ t 1 := by
        rw [tangentToAmbient_apply, ← TauCeti.Manifold.mfderiv_subtype_val_comp_apply,
          mfderiv_eq_fderiv]; rfl
      rw [hm, derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2), fderiv_eq_smul_deriv, one_smul]
    change fderiv ℝ f (γ t) (derivWithin γ (Icc (τ i.castSucc) (τ i.succ)) t) = 0
    rw [hdv]; exact hmem

/-- Level-curve equivalence implies metric equivalence (`Pd(x, y) = 0`) for `f^* g_Euc`. -/
theorem levelCurveEquiv_implies_metricEquiv {D : Set E} {f : E → ℝ} (hD : IsOpen D)
    (hf : ContDiffOn ℝ 1 f D) {x y : (⟨D, hD⟩ : TopologicalSpace.Opens E)}
    (h : LevelCurveEquiv D f x.1 y.1) :
    MetricEquiv (pullbackFromAmbient ⟨D, hD⟩ f hf (ofEuclidean ℝ 0)) x y :=
  ((levelCurveEquiv_iff_nullCurveEquiv hD hf x y).1 h).to_metricEquiv

end LevelCurves

section LevelSetSubmanifolds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma levelSet_local_submersion_aux {D : Set E} {f : E → ℝ} {r : ℕ∞ω} (hr : 1 ≤ r)
    (hD : IsOpen D) (hf : ContDiffOn ℝ r f D) {c : ℝ} (hpos : 0 < Module.finrank ℝ E)
    {y : E} (hy : y ∈ {z ∈ D \ critSet D f | f z = c}) :
    let m := Module.finrank ℝ E - (Module.finrank ℝ E - 1)
    let φ : E → (Fin m → ℝ) := fun z _ ↦ f z - c
    IsOpen (D \ critSet D f) ∧ ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, Fin m → ℝ) r φ (D \ critSet D f) ∧
    ({z ∈ D \ critSet D f | f z = c} ∩ (D \ critSet D f)) = {z ∈ D \ critSet D f | φ z = 0} ∧
    Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin m → ℝ) φ y) ∧
    (∀ u : TangentSpace 𝓘(ℝ, E) y,
      u ∈ LinearMap.ker (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin m → ℝ) φ y).toLinearMap ↔
        NormedSpace.fromTangentSpace (𝕜 := ℝ) y u ∈ (fderiv ℝ f y).ker) := by
  intro m φ; have hm : m = 1 := by dsimp [m]; omega
  obtain ⟨v, hv⟩ : ∃ v : E, fderiv ℝ f y v ≠ 0 := by
    by_contra h; push Not at h; exact hy.1.2 ⟨hy.1.1, ContinuousLinearMap.ext h⟩
  have hfderiv_φ : fderiv ℝ φ y = ContinuousLinearMap.pi fun _ ↦ fderiv ℝ f y :=
    (hasFDerivAt_pi.2 fun _ ↦ (((hf.of_le hr).contDiffAt
      (hD.mem_nhds hy.1.1)).differentiableAt one_ne_zero).hasFDerivAt.sub_const c).fderiv
  refine ⟨isOpen_sdiff_critSet hD (hf.of_le hr),
    contMDiffOn_iff_contDiffOn.2 (contDiffOn_pi.2 fun _ ↦ (hf.mono sdiff_subset).sub
      contDiffOn_const),
    by ext z; simp only [mem_inter_iff, mem_ofPred_eq, φ, funext_iff, Pi.zero_apply, sub_eq_zero]
       exact ⟨fun ⟨⟨hz, hf⟩, _⟩ ↦ ⟨hz, fun _ ↦ hf⟩,
         fun ⟨hz, hφ⟩ ↦ ⟨⟨hz, hφ ⟨0, by omega⟩⟩, hz⟩⟩,
    TauCeti.isRegularPoint_iff.1 <| TauCeti.isRegularPoint_iff_surjective_fderiv.2 fun u ↦
      ⟨(u ⟨0, by omega⟩ / fderiv ℝ f y v) • v, by
        ext i; obtain ⟨k, hk⟩ := i; obtain rfl : k = 0 := by omega
        rw [hfderiv_φ]; simp [div_mul_cancel₀ _ hv]⟩, fun u ↦ ?_⟩
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ← mvfderiv_apply_eq_mfderiv_apply,
    TauCeti.mvfderiv_eq_fderiv_apply, hfderiv_φ, NormedSpace.fromTangentSpace_apply]
  change (ContinuousLinearMap.pi fun _ ↦ fderiv ℝ f y) u = 0 ↔ (fderiv ℝ f y) u = 0
  simp only [funext_iff, Pi.zero_apply]; exact ⟨fun h ↦ h ⟨0, by omega⟩, fun h _ ↦ h⟩

/-- Regular level sets `{z ∈ D \ critSet D f | f z = c}` of a `C^r` function (`1 ≤ r`) are
`(finrank ℝ E - 1)`-dimensional `C^r` embedded submanifolds. -/
theorem isEmbeddedSubmanifold_levelSet {D : Set E} {f : E → ℝ} {r : ℕ∞ω} (hr : 1 ≤ r)
    (hD : IsOpen D) (hf : ContDiffOn ℝ r f D) (c : ℝ) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E) r (Module.finrank ℝ E - 1)
      {z ∈ D \ critSet D f | f z = c} := by
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with hzero | hpos
  · have : Subsingleton E := Module.finrank_zero_iff.1 hzero
    have hZ0 : {z ∈ D \ critSet D f | f z = c} = ∅ := eq_empty_of_forall_notMem fun y hy ↦
      hy.1.2 ⟨hy.1.1, by ext v; simp [Subsingleton.elim v 0]⟩
    rw [hZ0]; exact Manifold.isEmbeddedSubmanifold_empty 𝓘(ℝ, E) r (Nat.sub_le _ _)
  · refine Manifold.isEmbeddedSubmanifold_of_local_submersion (I := 𝓘(ℝ, E)) hr
      (Nat.sub_le _ _) fun y hy ↦ ?_
    obtain ⟨hE₀, hφ_cd, hZE₀, hsurj, -⟩ := levelSet_local_submersion_aux hr hD hf hpos hy
    exact ⟨D \ critSet D f, _, hE₀, hy.1, hφ_cd, hZE₀, hsurj⟩

/-- At a point `y` of a regular level set, the intrinsic tangent subspace maps under
`NormedSpace.fromTangentSpace y` onto `Ker(Df_y)`. -/
theorem submanifoldTangentSubspace_levelSet {D : Set E} {f : E → ℝ} {r : ℕ∞ω} (hr : 1 ≤ r)
    (hD : IsOpen D) (hf : ContDiffOn ℝ r f D) {c : ℝ} {y : E}
    (hy : y ∈ {z ∈ D \ critSet D f | f z = c}) :
    Submodule.map (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).toLinearMap
        (Manifold.submanifoldTangentSubspace 𝓘(ℝ, E) {z ∈ D \ critSet D f | f z = c} y) =
      LinearMap.ker (fderiv ℝ f y).toLinearMap := by
  have hpos : 0 < Module.finrank ℝ E := by
    by_contra h0; have : Subsingleton E := Module.finrank_zero_iff.1 (Nat.eq_zero_of_not_pos h0)
    exact hy.1.2 ⟨hy.1.1, by ext v; simp [Subsingleton.elim v 0]⟩
  obtain ⟨hE₀, hφ_cd, hZE₀, hsurj, hker⟩ := levelSet_local_submersion_aux hr hD hf hpos hy
  have htan := Manifold.submanifoldTangentSubspace_eq_ker_mfderiv_of_local_submersion
    (I := 𝓘(ℝ, E)) hr hE₀ hy.1 hy hφ_cd hZE₀ hsurj
  ext w; simp only [Submodule.mem_map]
  refine ⟨fun ⟨u, hu, hwu⟩ ↦ hwu ▸ (hker u).1 (htan ▸ hu),
    fun hw ↦ ⟨(NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm w, ?_,
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).apply_symm_apply w⟩⟩
  rw [htan, hker, (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).apply_symm_apply]; exact hw

omit [FiniteDimensional ℝ E] in
private lemma exists_open_nhds_levelSet_piecewiseC1 {D : Set E} {f : E → ℝ} {r : ℕ∞ω} (hr : 1 ≤ r)
    (hD : IsOpen D) (hf : ContDiffOn ℝ r f D) (c : ℝ)
    (hZ : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E) r (Module.finrank ℝ E - 1)
      {z ∈ D \ critSet D f | f z = c})
    {y : E} (hy : y ∈ {z ∈ D \ critSet D f | f z = c}) :
    ∃ V : Set E, IsOpen V ∧ y ∈ V ∧ ∀ z ∈ {z ∈ D \ critSet D f | f z = c} ∩ V,
      ∃ γ : ℝ → E, TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 γ 0 1 ∧
        MapsTo γ (Icc 0 1) {z ∈ D \ critSet D f | f z = c} ∧ γ 0 = y ∧ γ 1 = z := by
  obtain ⟨e, hysrc, hslice, -, hesymm⟩ := ((Manifold.isEmbeddedSubmanifold_def _ _ _ _).1 hZ).2 y hy
  let G := Fin (Module.finrank ℝ E - (Module.finrank ℝ E - 1)) → ℝ
  have h2 : ∀ {w}, w ∈ {z ∈ D \ critSet D f | f z = c} → w ∈ e.source → (e w).2 = 0 :=
    fun hw hws ↦ by simpa only [mem_prod, mem_univ, mem_singleton_iff, true_and] using
      (TauCeti.isSliceChart_iff.1 hslice _ hws).1 hw
  have hey2 := h2 hy hysrc
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (e.continuousOn_symm.isOpen_inter_preimage
    e.open_target (isOpen_sdiff_critSet hD (hf.of_le hr))) (e y) ⟨e.map_source hysrc,
      show e.symm (e y) ∈ D \ critSet D f from (e.left_inv hysrc).symm ▸ hy.1⟩
  refine ⟨e.source ∩ e ⁻¹' Metric.ball (e y) δ,
    e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball,
    ⟨hysrc, Metric.mem_ball_self hδ⟩, fun z ⟨hzZ, hzsrc, hzball⟩ ↦ ?_⟩
  have hz2 := h2 hzZ hzsrc
  have hz1 : (e z).1 ∈ Metric.ball (e y).1 δ := by
    change e z ∈ Metric.ball (e y) δ at hzball; rw [Metric.mem_ball, Prod.dist_eq] at hzball
    exact Metric.mem_ball.2 ((le_max_left _ _).trans_lt hzball)
  let γ : ℝ → E := fun t ↦ e.symm (lineCurve (e y).1 (e z).1 t, (0 : G))
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, (lineCurve (e y).1 (e z).1 t, (0 : G)) ∈ Metric.ball (e y) δ :=
    fun t ht ↦ by
      have h1 : dist (lineCurve (e y).1 (e z).1 t) (e y).1 < δ := Metric.mem_ball.1 <|
        (convex_ball (e y).1 δ).segment_subset (Metric.mem_ball_self hδ) hz1
          (segment_eq_image' ℝ (e y).1 (e z).1 ▸ ⟨t, ht, (lineCurve_def _ _ _).symm⟩)
      rw [Metric.mem_ball, show e y = ((e y).1, (0 : G)) from Prod.ext rfl hey2, Prod.dist_eq]
      simpa using max_lt h1 hδ
  refine ⟨γ, .of_contMDiffOn zero_lt_one ((hesymm.of_le hr).comp
    (((contDiff_lineCurve (e y).1 (e z).1).prodMk contDiff_const).contMDiff.contMDiffOn)
    fun t ht ↦ (hball (hseg t ht)).1), fun t ht ↦ ?_, ?_, ?_⟩
  · have htW := hball (hseg t ht)
    have he2 : (e (γ t)).2 = 0 := by rw [show e (γ t) = _ from e.right_inv htW.1]
    exact (TauCeti.isSliceChart_iff.1 hslice (γ t) (e.map_target htW.1)).2 ⟨mem_univ _, he2⟩
  · simp only [γ, lineCurve_zero]
    rw [show ((e y).1, (0 : G)) = e y from Prod.ext rfl hey2.symm, e.left_inv hysrc]
  · simp only [γ, lineCurve_one]
    rw [show ((e z).1, (0 : G)) = e z from Prod.ext rfl hz2.symm, e.left_inv hzsrc]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma isClopen_setOf_rel_of_local {Z : Set E} {R : E → E → Prop}
    (hsym : ∀ {a b}, a ∈ Z → b ∈ Z → R a b → R b a)
    (htrans : ∀ {a b c}, a ∈ Z → b ∈ Z → c ∈ Z → R a b → R b c → R a c)
    (hloc : ∀ y ∈ Z, ∃ V : Set E, IsOpen V ∧ y ∈ V ∧ ∀ z ∈ Z ∩ V, R y z)
    {x : E} (hx : x ∈ Z) : IsClopen ((Subtype.val : Z → E) ⁻¹' {z ∈ Z | R x z}) :=
  ⟨by rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]; rintro ⟨y, hy⟩ hyNot
      obtain ⟨V, hV, hyV, hR⟩ := hloc y hy
      exact Filter.mem_of_superset ((hV.preimage continuous_subtype_val).mem_nhds hyV)
        fun ⟨z, hz⟩ hzV ⟨_, hxz⟩ ↦ hyNot ⟨hy, htrans hx hz hy hxz (hsym hy hz (hR z ⟨hz, hzV⟩))⟩,
   by rw [isOpen_iff_mem_nhds]; rintro ⟨y, hy⟩ ⟨_, hxy⟩
      obtain ⟨V, hV, hyV, hR⟩ := hloc y hy
      exact Filter.mem_of_superset ((hV.preimage continuous_subtype_val).mem_nhds hyV)
        fun ⟨z, hz⟩ hzV ↦ ⟨hz, htrans hx hy hz hxy (hR z ⟨hz, hzV⟩)⟩⟩

private lemma isClopen_levelCurveEquiv_levelSet {D : Set E} {f : E → ℝ} {r : ℕ∞ω} (hr : 1 ≤ r)
    (hD : IsOpen D) (hf : ContDiffOn ℝ r f D) {c : ℝ} {x : E}
    (hx : x ∈ {z ∈ D \ critSet D f | f z = c}) :
    IsClopen ((Subtype.val : {z ∈ D \ critSet D f | f z = c} → E) ⁻¹'
      {z ∈ {z ∈ D \ critSet D f | f z = c} | LevelCurveEquiv (D \ critSet D f) f x z}) := by
  refine isClopen_setOf_rel_of_local (fun _ _ h ↦ h.symm) (fun _ _ _ h1 h2 ↦ h1.trans h2)
    (fun w hw ↦ ?_) hx
  obtain ⟨V, hV, hwV, hc⟩ := exists_open_nhds_levelSet_piecewiseC1 hr hD hf c
    (isEmbeddedSubmanifold_levelSet hr hD hf c) hw
  exact ⟨V, hV, hwV, fun z hz ↦ let ⟨γ, hγ, hmap, h0, h1⟩ := hc z hz;
    (levelCurveEquiv_def _ _ _ _).2 ⟨hw.1, γ, hγ, hmap.mono_right (fun _ h ↦ h.1), h0, h1,
      fun s hs ↦ (hmap hs).2.trans hw.2.symm⟩⟩

omit [FiniteDimensional ℝ E] in
private lemma levelCurveEquiv_joinedIn {D : Set E} {f : E → ℝ} {c : ℝ} {x y : E}
    (hx : x ∈ {z ∈ D \ critSet D f | f z = c}) (h : LevelCurveEquiv (D \ critSet D f) f x y) :
    JoinedIn {z ∈ D \ critSet D f | f z = c} x y :=
  let ⟨_, γ, hγ, hmap, h0, h1, hc⟩ := (levelCurveEquiv_def _ _ _ _).1 h
  ⟨⟨⟨fun t ↦ γ t.1, hγ.continuousOn.comp_continuous continuous_subtype_val fun t ↦ t.2⟩,
    by simpa using h0, by simpa using h1⟩, fun t ↦ ⟨hmap t.2, (hc t.1 t.2).trans hx.2⟩⟩

/-- Membership in the connected component of `x` in `{z ∈ E₀ | f z = c}` is equivalent to
`LevelCurveEquiv E₀ f x y` (`E₀ = D \ critSet D f`). -/
theorem mem_connectedComponentIn_levelSet_iff_levelCurveEquiv {D : Set E} {f : E → ℝ} {r : ℕ∞ω}
    (hr : 1 ≤ r) (hD : IsOpen D) (hf : ContDiffOn ℝ r f D) {c : ℝ} {x y : E}
    (hx : x ∈ {z ∈ D \ critSet D f | f z = c}) :
    y ∈ connectedComponentIn {z ∈ D \ critSet D f | f z = c} x ↔
      LevelCurveEquiv (D \ critSet D f) f x y := by
  let E₀ := D \ critSet D f; let Z := {z ∈ E₀ | f z = c}
  refine ⟨fun hyC ↦ ?_, fun h ↦ (isPathConnected_pathComponentIn hx).isConnected.isPreconnected
    |>.subset_connectedComponentIn (mem_pathComponentIn_self hx) pathComponentIn_subset
      (levelCurveEquiv_joinedIn hx h)⟩
  have hsub := (isClopen_levelCurveEquiv_levelSet hr hD hf hx).connectedComponent_subset
    (show (⟨x, hx⟩ : Z) ∈ (Subtype.val : Z → E) ⁻¹' {z ∈ Z | LevelCurveEquiv E₀ f x z} from
      ⟨hx, LevelCurveEquiv.refl hx.1⟩)
  rw [connectedComponentIn_eq_image hx] at hyC
  obtain ⟨⟨w, hw⟩, hmem, rfl⟩ := hyC; exact (hsub hmem).2

/-- Connected components of a regular level set coincide with its path-connected components. -/
theorem connectedComponentIn_levelSet_eq_pathComponentIn {D : Set E} {f : E → ℝ} {r : ℕ∞ω}
    (hr : 1 ≤ r) (hD : IsOpen D) (hf : ContDiffOn ℝ r f D) {c : ℝ} {x : E}
    (hx : x ∈ {z ∈ D \ critSet D f | f z = c}) :
    connectedComponentIn {z ∈ D \ critSet D f | f z = c} x =
      pathComponentIn {z ∈ D \ critSet D f | f z = c} x :=
  Subset.antisymm (fun _ hy ↦ levelCurveEquiv_joinedIn hx
    ((mem_connectedComponentIn_levelSet_iff_levelCurveEquiv hr hD hf hx).1 hy))
    ((isPathConnected_pathComponentIn hx).isConnected.isPreconnected.subset_connectedComponentIn
      (mem_pathComponentIn_self hx) pathComponentIn_subset)

private lemma exists_isOpen_inter_levelSet_eq_component {D : Set E} {f : E → ℝ} {r : ℕ∞ω}
    (hr : 1 ≤ r) (hD : IsOpen D) (hf : ContDiffOn ℝ r f D) {c : ℝ} {x : E}
    (hx : x ∈ {z ∈ D \ critSet D f | f z = c}) :
    ∃ W : Set E, IsOpen W ∧ {z ∈ D \ critSet D f | f z = c} ∩ W =
      connectedComponentIn {z ∈ D \ critSet D f | f z = c} x := by
  let Z := {z ∈ D \ critSet D f | f z = c}
  have hopen : IsOpen ((Subtype.val : Z → E) ⁻¹' connectedComponentIn Z x) := by
    rw [show (Subtype.val : Z → E) ⁻¹' connectedComponentIn Z x =
        (Subtype.val : Z → E) ⁻¹' {z ∈ Z | LevelCurveEquiv (D \ critSet D f) f x z} from
      ext fun ⟨_, hz⟩ ↦ by
        simp only [mem_preimage, mem_ofPred_eq, hz, true_and]
        exact mem_connectedComponentIn_levelSet_iff_levelCurveEquiv hr hD hf hx]
    exact (isClopen_levelCurveEquiv_levelSet hr hD hf hx).isOpen
  obtain ⟨W, hW, hpre⟩ := isOpen_induced_iff.1 hopen; have hpre' := Set.ext_iff.1 hpre
  refine ⟨W, hW, ext fun z ↦ ⟨fun ⟨hzZ, hzW⟩ ↦ (hpre' ⟨z, hzZ⟩).1 hzW,
    fun hzC ↦ let hzZ := connectedComponentIn_subset Z x hzC; ⟨hzZ, (hpre' ⟨z, hzZ⟩).2 hzC⟩⟩⟩

/-- Every connected component of a regular level set is path-connected. -/
theorem isPathConnected_connectedComponentIn_levelSet {D : Set E} {f : E → ℝ} {r : ℕ∞ω}
    (hr : 1 ≤ r) (hD : IsOpen D) (hf : ContDiffOn ℝ r f D) {c : ℝ} {x : E}
    (hx : x ∈ {z ∈ D \ critSet D f | f z = c}) :
    IsPathConnected (connectedComponentIn {z ∈ D \ critSet D f | f z = c} x) :=
  (connectedComponentIn_levelSet_eq_pathComponentIn hr hD hf hx).symm ▸
    isPathConnected_pathComponentIn hx

/-- Each connected component of a regular level set of a `C^r` function (`1 ≤ r`) is a
`(finrank ℝ E - 1)`-dimensional `C^r` embedded submanifold. -/
theorem isEmbeddedSubmanifold_connectedComponentIn_levelSet {D : Set E} {f : E → ℝ} {r : ℕ∞ω}
    (hr : 1 ≤ r) (hD : IsOpen D) (hf : ContDiffOn ℝ r f D) {c : ℝ} {x : E}
    (hx : x ∈ {z ∈ D \ critSet D f | f z = c}) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E) r (Module.finrank ℝ E - 1)
      (connectedComponentIn {z ∈ D \ critSet D f | f z = c} x) := by
  obtain ⟨W, hW, hZW⟩ := exists_isOpen_inter_levelSet_eq_component hr hD hf hx; rw [← hZW]
  exact Manifold.isEmbeddedSubmanifold_inter_isOpen (isEmbeddedSubmanifold_levelSet hr hD hf c) hW

/-- Smooth specialization (`r = ⊤`) of `isEmbeddedSubmanifold_connectedComponentIn_levelSet`. -/
theorem isEmbeddedSubmanifold_connectedComponentIn_levelSet_smooth {D : Set E} {f : E → ℝ}
    (hD : IsOpen D) (hf : ContDiffOn ℝ ⊤ f D) {c : ℝ} {x : E}
    (hx : x ∈ {z ∈ D \ critSet D f | f z = c}) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E) ⊤ (Module.finrank ℝ E - 1)
      (connectedComponentIn {z ∈ D \ critSet D f | f z = c} x) :=
  isEmbeddedSubmanifold_connectedComponentIn_levelSet le_top hD hf hx

/-- `C^1` specialization (`r = 1`) of `isEmbeddedSubmanifold_connectedComponentIn_levelSet`. -/
theorem isEmbeddedSubmanifold_connectedComponentIn_levelSet_c1 {D : Set E} {f : E → ℝ}
    (hD : IsOpen D) (hf : ContDiffOn ℝ 1 f D) {c : ℝ} {x : E}
    (hx : x ∈ {z ∈ D \ critSet D f | f z = c}) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E) 1 (Module.finrank ℝ E - 1)
      (connectedComponentIn {z ∈ D \ critSet D f | f z = c} x) :=
  isEmbeddedSubmanifold_connectedComponentIn_levelSet le_rfl hD hf hx

/-- At every point `y` of a connected component `C` of a regular level set, the intrinsic tangent
subspace of `C` maps onto the ambient image of `g.nullSubspace y` for `g = f^* g_Euc`. -/
theorem submanifoldTangentSubspace_connectedComponentIn_levelSet {D : Set E} {f : E → ℝ} {r : ℕ∞ω}
    (hr : 1 ≤ r) (hD : IsOpen D) (hf : ContDiffOn ℝ r f D) {c : ℝ} {x y : E}
    (hx : x ∈ {z ∈ D \ critSet D f | f z = c})
    (hy : y ∈ connectedComponentIn {z ∈ D \ critSet D f | f z = c} x) :
    let U₀ : TopologicalSpace.Opens E := ⟨D \ critSet D f, isOpen_sdiff_critSet hD (hf.of_le hr)⟩
    let g := pullbackFromAmbient U₀ f ((hf.mono sdiff_subset).of_le hr) (ofEuclidean ℝ 0)
    Submodule.map (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).toLinearMap
        (Manifold.submanifoldTangentSubspace 𝓘(ℝ, E)
          (connectedComponentIn {z ∈ D \ critSet D f | f z = c} x) y) =
      Submodule.map
        (tangentToAmbient (⟨y, (connectedComponentIn_subset _ x hy).1⟩ : U₀)).toLinearMap
        (g.nullSubspace ⟨y, (connectedComponentIn_subset _ x hy).1⟩) := by
  intro U₀ g
  obtain ⟨W, hW, hZW⟩ := exists_isOpen_inter_levelSet_eq_component hr hD hf hx
  have hyZW : y ∈ {z ∈ D \ critSet D f | f z = c} ∩ W := hZW ▸ hy
  rw [← hZW, Manifold.submanifoldTangentSubspace_inter_isOpen hW hyZW.2,
    submanifoldTangentSubspace_levelSet hr hD hf hyZW.1,
    nullSubspace_pullbackFromAmbient_eq_ker_fderiv U₀ f ((hf.mono sdiff_subset).of_le hr)
      (ofEuclidean ℝ 0) (isPosDef_ofEuclidean 0) ⟨y, (connectedComponentIn_subset _ x hy).1⟩]

/-- Connected components of level sets of a `C^r` submersion (`1 ≤ r`) on an open set `D ⊆ E`
are `(finrank ℝ E - 1)`-dimensional `C^r` embedded submanifolds (`prop:smooth`). -/
theorem isEmbeddedSubmanifold_connectedComponentIn_levelSet_of_isSubmersionOnOpen
    {D : Set E} {f : E → ℝ} {r : ℕ∞ω} (hr : 1 ≤ r) (hD : IsOpen D) (hf : ContDiffOn ℝ r f D)
    (hsub : IsSubmersionOnOpen D f) {c : ℝ} {x : E} (hx : x ∈ {z ∈ D | f z = c}) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E) r (Module.finrank ℝ E - 1)
      (connectedComponentIn {z ∈ D | f z = c} x) := by
  have hset : {z ∈ D \ critSet D f | f z = c} = {z ∈ D | f z = c} := by
    rw [critSet_eq_empty_of_isSubmersionOnOpen hsub, sdiff_empty]
  exact hset ▸ isEmbeddedSubmanifold_connectedComponentIn_levelSet hr hD hf (hset.symm ▸ hx)

/-- At every point `y` of a connected component of a `C^r` submersion level set, the intrinsic
tangent subspace maps onto the ambient image of `g.nullSubspace y` for `g = f^* g_Euc`. -/
theorem submanifoldTangentSubspace_connectedComponentIn_levelSet_of_isSubmersionOnOpen
    {D : Set E} {f : E → ℝ} {r : ℕ∞ω} (hr : 1 ≤ r) (hD : IsOpen D) (hf : ContDiffOn ℝ r f D)
    (hsub : IsSubmersionOnOpen D f) {c : ℝ} {x y : E} (hx : x ∈ {z ∈ D | f z = c})
    (hy : y ∈ connectedComponentIn {z ∈ D | f z = c} x) :
    let U : TopologicalSpace.Opens E := ⟨D, hD⟩
    let g := pullbackFromAmbient U f (hf.of_le hr) (ofEuclidean ℝ 0)
    Submodule.map (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).toLinearMap
        (Manifold.submanifoldTangentSubspace 𝓘(ℝ, E)
          (connectedComponentIn {z ∈ D | f z = c} x) y) =
      Submodule.map
        (tangentToAmbient (⟨y, (connectedComponentIn_subset _ x hy).1⟩ : U)).toLinearMap
        (g.nullSubspace ⟨y, (connectedComponentIn_subset _ x hy).1⟩) := by
  intro U g
  have hset : {z ∈ D \ critSet D f | f z = c} = {z ∈ D | f z = c} := by
    rw [critSet_eq_empty_of_isSubmersionOnOpen hsub, sdiff_empty]
  have hsubm := submanifoldTangentSubspace_connectedComponentIn_levelSet hr hD hf
    (hset.symm ▸ hx) (hset.symm ▸ hy)
  dsimp only at hsubm; conv_lhs at hsubm => rw [hset]
  rw [nullSubspace_pullbackFromAmbient_eq_ker_fderiv _ _ _ _ (isPosDef_ofEuclidean 0)] at hsubm
  exact hsubm.trans (nullSubspace_pullbackFromAmbient_eq_ker_fderiv U f (hf.of_le hr)
    (ofEuclidean ℝ 0) (isPosDef_ofEuclidean 0)
    ⟨y, (connectedComponentIn_subset _ x hy).1⟩).symm

end LevelSetSubmanifolds

section NeuralNetworkGeometry

namespace SmoothNet

/-- Recursive helper implementing suffix composition `Λ_n ∘ ... ∘ Λ_{i+1}`. -/
def suffixMapAux {n : ℕ} (net : SmoothNet n) :
    ∀ (k : ℕ) (i : Fin (n + 1)), n - i.1 = k → net.E i → net.E (Fin.last n)
  | 0, i, hi => fun x ↦ cast (congrArg net.E (Fin.ext (by dsimp; omega) : i = Fin.last n)) x
  | k + 1, i, hi => fun x ↦
      suffixMapAux net k ⟨i.1 + 1, by omega⟩ (by dsimp; omega) (net.Λ ⟨i.1, by omega⟩ x)

private lemma suffixMapAux_eq {n : ℕ} (net : SmoothNet n) {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (i : Fin (n + 1)) (h₁ : n - i.1 = k₁) (h₂ : n - i.1 = k₂) :
    suffixMapAux net k₁ i h₁ = suffixMapAux net k₂ i h₂ := by subst hk; rfl

/-- Suffix composition map `N_{i+1} = Λ_n ∘ ... ∘ Λ_{i+1} : E_i → E_n`. -/
def suffixMap {n : ℕ} (net : SmoothNet n) (i : Fin (n + 1)) : net.E i → net.E (Fin.last n) :=
  suffixMapAux net (n - i.1) i rfl

@[simp] lemma suffixMap_last {n : ℕ} (net : SmoothNet n) (x : net.E (Fin.last n)) :
    net.suffixMap (Fin.last n) x = x := by
  have h0 : n - (Fin.last n).1 = 0 := by simp
  rw [suffixMap, suffixMapAux_eq net h0 (Fin.last n) rfl h0]; rfl

@[simp] lemma suffixMap_castSucc {n : ℕ} (net : SmoothNet n) (i : Fin n) (x : net.E i.castSucc) :
    net.suffixMap i.castSucc x = net.suffixMap i.succ (net.Λ i x) := by
  have hsub : n - i.castSucc.1 = (n - i.succ.1) + 1 := by
    simp only [Fin.val_castSucc, Fin.val_succ]; omega
  rw [suffixMap, suffixMapAux_eq net hsub i.castSucc rfl hsub]; rfl

/-- Full network map `N = Λ_n ∘ ... ∘ Λ_1 : E_0 → E_n`. -/
def eval {n : ℕ} (net : SmoothNet n) : net.E 0 → net.E (Fin.last n) := net.suffixMap 0

lemma eval_def {n : ℕ} (net : SmoothNet n) : net.eval = net.suffixMap 0 := by rfl

lemma suffixMap_mapsTo {n : ℕ} (net : SmoothNet n) (i : Fin (n + 1)) :
    MapsTo (net.suffixMap i) (net.M i) (net.M (Fin.last n)) := by
  suffices h : ∀ (k : ℕ) (i : Fin (n + 1)), n - i.1 = k →
      MapsTo (net.suffixMap i) (net.M i) (net.M (Fin.last n)) from h (n - i.1) i rfl
  intro k; induction k with
  | zero =>
    intro i hi x hx; obtain rfl : i = Fin.last n := Fin.ext (by dsimp; omega); simpa using hx
  | succ k ih =>
    intro i hi x hx; let j : Fin n := ⟨i.1, by omega⟩
    change net.suffixMap j.castSucc x ∈ (net.M (Fin.last n) : Set (net.E (Fin.last n)))
    rw [suffixMap_castSucc]
    exact ih j.succ (by simp [j]; omega) (by rw [← net.image_Λ j]; exact mem_image_of_mem _ hx)

lemma eval_mapsTo {n : ℕ} (net : SmoothNet n) :
    MapsTo net.eval (net.M 0) (net.M (Fin.last n)) :=
  net.suffixMap_mapsTo 0

/-- Each suffix composition `N_{i+1}` is a `C^1` submersion on `M_i`. -/
theorem suffixMap_isSubmersionOnOpen {n : ℕ} (net : SmoothNet n) (i : Fin (n + 1)) :
    IsSubmersionOnOpen (net.M i) (net.suffixMap i) := by
  suffices h : ∀ (k : ℕ) (i : Fin (n + 1)), n - i.1 = k →
      IsSubmersionOnOpen (net.M i) (net.suffixMap i) from h (n - i.1) i rfl
  intro k; induction k with
  | zero =>
    intro i hi; obtain rfl : i = Fin.last n := Fin.ext (by dsimp; omega)
    rw [show net.suffixMap (Fin.last n) = id from funext net.suffixMap_last,
      isSubmersionOnOpen_iff_surjective_fderiv]
    exact ⟨contDiffOn_id, fun x _ ↦ by simpa using Function.surjective_id⟩
  | succ k ih =>
    intro i hi; let j : Fin n := ⟨i.1, by omega⟩
    change IsSubmersionOnOpen (net.M j.castSucc) (net.suffixMap j.castSucc)
    have ihs := ih j.succ (by simp [j]; omega)
    rw [isSubmersionOnOpen_iff_surjective_fderiv] at ihs
    have hΛ := net.isSubmersion_Λ j
    rw [isSubmersionOnOpen_iff_surjective_fderiv] at hΛ
    have hmap : MapsTo (net.Λ j) (net.M j.castSucc) (net.M j.succ) := fun x hx ↦
      net.image_Λ j ▸ mem_image_of_mem _ hx
    rw [show net.suffixMap j.castSucc = net.suffixMap j.succ ∘ net.Λ j from
      funext (net.suffixMap_castSucc j), isSubmersionOnOpen_iff_surjective_fderiv]
    refine ⟨ihs.1.comp hΛ.1 hmap, fun x hx ↦ ?_⟩
    rw [fderiv_comp x ((ihs.1.contDiffAt ((net.M j.succ).isOpen.mem_nhds
      (hmap hx))).differentiableAt one_ne_zero) ((hΛ.1.contDiffAt
      ((net.M j.castSucc).isOpen.mem_nhds hx)).differentiableAt one_ne_zero)]
    exact (ihs.2 (net.Λ j x) (hmap hx)).comp (hΛ.2 x hx)

private lemma suffixMap_contDiffOn {n : ℕ} (net : SmoothNet n) (i : Fin (n + 1)) :
    ContDiffOn ℝ (0 + 1) (net.suffixMap i) (net.M i) := by
  have h := net.suffixMap_isSubmersionOnOpen i
  rw [isSubmersionOnOpen_iff_surjective_fderiv] at h
  exact h.1

private lemma suffixMap_surjective_fderiv {n : ℕ} (net : SmoothNet n) (i : Fin (n + 1))
    {x : net.E i} (hx : x ∈ (net.M i : Set (net.E i))) :
    Function.Surjective (fderiv ℝ (net.suffixMap i) x) := by
  have h := net.suffixMap_isSubmersionOnOpen i
  rw [isSubmersionOnOpen_iff_surjective_fderiv] at h
  exact h.2 x hx

/-- The full network map `net.eval` is a `C^1` submersion on `net.M 0`. -/
theorem eval_isSubmersionOnOpen {n : ℕ} (net : SmoothNet n) :
    IsSubmersionOnOpen (net.M 0) net.eval := by
  rw [eval_def]; exact net.suffixMap_isSubmersionOnOpen 0

/-- Dimension monotonicity across consecutive layers: `dim M_{i+1} ≤ dim M_i`. -/
theorem finrank_succ_le {n : ℕ} (net : SmoothNet n) (i : Fin n) :
    Module.finrank ℝ (net.E i.succ) ≤ Module.finrank ℝ (net.E i.castSucc) := by
  obtain ⟨x, hx⟩ := (net.isPathConnected_M i.castSucc).nonempty
  have hΛ := net.isSubmersion_Λ i
  rw [isSubmersionOnOpen_iff_surjective_fderiv] at hΛ
  exact LinearMap.finrank_le_finrank_of_surjective (hΛ.2 x hx)

/-- Dimension monotonicity to the output space: `dim M_n ≤ dim M_i`. -/
theorem finrank_last_le {n : ℕ} (net : SmoothNet n) (i : Fin (n + 1)) :
    Module.finrank ℝ (net.E (Fin.last n)) ≤ Module.finrank ℝ (net.E i) :=
  let ⟨_, hx⟩ := (net.isPathConnected_M i).nonempty
  LinearMap.finrank_le_finrank_of_surjective (net.suffixMap_surjective_fderiv i hx)

/-- Pullback metric `g^{(i)} = (N_{i+1})^* g_n` on `net.M i`. -/
def pullbackMetric {n : ℕ} (net : SmoothNet n) (i : Fin (n + 1)) :
    Manifold.SingularRiemannianMetric 𝓘(ℝ, net.E i) 0 (net.M i) :=
  pullbackOpens (net.M i) (net.M (Fin.last n)) (net.suffixMap i)
    (net.suffixMap_contDiffOn i) (net.suffixMap_mapsTo i) net.gOut

lemma mem_nullSubspace_pullbackMetric_iff {n : ℕ} (net : SmoothNet n) (i : Fin (n + 1))
    (p : net.M i) (v : TangentSpace 𝓘(ℝ, net.E i) p) :
    v ∈ (net.pullbackMetric i).nullSubspace p ↔
      fderiv ℝ (net.suffixMap i) p.1 (tangentToAmbient p v) = 0 :=
  mem_nullSubspace_pullbackOpens_iff (net.M i) (net.M (Fin.last n)) (net.suffixMap i)
    (net.suffixMap_contDiffOn i) (net.suffixMap_mapsTo i) net.gOut net.gOut_posDef p v

/-- At `p : net.M i`, the null subspace of `g^{(i)}_p` identifies via `tangentToAmbient p` with
`Ker(D(N_{i+1})_p)`. -/
theorem nullSubspace_pullbackMetric_eq_ker_fderiv {n : ℕ} (net : SmoothNet n) (i : Fin (n + 1))
    (p : net.M i) :
    Submodule.map (tangentToAmbient p).toLinearMap ((net.pullbackMetric i).nullSubspace p) =
      (fderiv ℝ (net.suffixMap i) p.1).ker :=
  nullSubspace_pullbackOpens_eq_ker_fderiv (net.M i) (net.M (Fin.last n)) (net.suffixMap i)
    (net.suffixMap_contDiffOn i) (net.suffixMap_mapsTo i) net.gOut net.gOut_posDef p

/-- Rank-nullity dimension of `Ker(g^{(i)}_p)`:
`finrank(nullSubspace p) + dim E_n = dim E_i`. -/
theorem finrank_ker_pullbackMetric {n : ℕ} (net : SmoothNet n) (i : Fin (n + 1))
    (p : net.M i) :
    Module.finrank ℝ ((net.pullbackMetric i).nullSubspace p) +
        Module.finrank ℝ (net.E (Fin.last n)) =
      Module.finrank ℝ (net.E i) := by
  have hmap : Module.finrank ℝ ((net.pullbackMetric i).nullSubspace p) =
      Module.finrank ℝ (fderiv ℝ (net.suffixMap i) p.1).ker := by
    rw [← net.nullSubspace_pullbackMetric_eq_ker_fderiv i p,
      LinearEquiv.finrank_map_eq (tangentToAmbient p).toLinearEquiv]
  rw [hmap]
  have hrn := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ (net.suffixMap i) p.1).toLinearMap
  rw [LinearMap.range_eq_top.2 (net.suffixMap_surjective_fderiv i p.2), finrank_top] at hrn
  omega

/-- Metrically equivalent points in `M_i` for `g^{(i)}` map to the same `N_{i+1}` output. -/
theorem suffixMap_eq_of_metricEquiv {n : ℕ} (net : SmoothNet n) (i : Fin (n + 1))
    {x y : net.M i} (h : MetricEquiv (net.pullbackMetric i) x y) :
    net.suffixMap i x.1 = net.suffixMap i y.1 := by
  have : PathConnectedSpace (net.M i) :=
    isPathConnected_iff_pathConnectedSpace.mp (net.isPathConnected_M i)
  have : PathConnectedSpace (net.M (Fin.last n)) :=
    isPathConnected_iff_pathConnectedSpace.mp (net.isPathConnected_M (Fin.last n))
  exact eq_of_metricEquiv_pullbackOpens (net.M i) (net.M (Fin.last n)) (net.suffixMap i)
    (net.suffixMap_contDiffOn i) (net.suffixMap_mapsTo i) net.gOut net.gOut_posDef h

/-- Points in `M_i` joined by a null curve for `g^{(i)}` have identical output under `N_{i+1}`. -/
theorem suffixMap_eq_of_nullCurveEquiv {n : ℕ} (net : SmoothNet n) (i : Fin (n + 1))
    {x y : net.M i} (h : NullCurveEquiv (net.pullbackMetric i) x y) :
    net.suffixMap i x.1 = net.suffixMap i y.1 :=
  net.suffixMap_eq_of_metricEquiv i h.to_metricEquiv

/-- Metrically equivalent inputs in `M_0` for `g^{(0)}` share the same network output. -/
theorem eval_eq_of_metricEquiv {n : ℕ} (net : SmoothNet n) {x y : net.M 0}
    (h : MetricEquiv (net.pullbackMetric 0) x y) : net.eval x.1 = net.eval y.1 :=
  net.suffixMap_eq_of_metricEquiv 0 h

/-- Input points in `M_0` joined by a null curve for `g^{(0)}` share the same network output. -/
theorem eval_eq_of_nullCurveEquiv {n : ℕ} (net : SmoothNet n) {x y : net.M 0}
    (h : NullCurveEquiv (net.pullbackMetric 0) x y) : net.eval x.1 = net.eval y.1 :=
  net.suffixMap_eq_of_nullCurveEquiv 0 h

end SmoothNet

/-- Every `SmoothLayer` evaluation is globally surjective. -/
theorem SmoothLayer.apply_surjective {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] (L : SmoothLayer E E') :
    Function.Surjective L.apply := fun y ↦ by
  obtain ⟨x, hx⟩ := L.surjective_A (L.F.symm y - L.b)
  exact ⟨x, by simp [SmoothLayer.apply_def, hx]⟩

/-- Every `SmoothLayer` maps `Set.univ` onto `Set.univ`. -/
theorem SmoothLayer.image_univ {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] (L : SmoothLayer E E') :
    L.apply '' Set.univ = Set.univ :=
  image_univ_of_surjective L.apply_surjective

/-- Every `SmoothLayer` evaluation is continuous. -/
theorem SmoothLayer.continuous {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] (L : SmoothLayer E E') :
    Continuous L.apply := by
  rw [show L.apply = fun x ↦ L.F (L.A x + L.b) from funext L.apply_def]
  exact L.F.continuous.comp (L.A.continuous.add continuous_const)

/-- Every `SmoothLayer` defines a global `C^1` submersion on `Set.univ`. -/
theorem SmoothLayer.isSubmersionOnOpen {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] (L : SmoothLayer E E') :
    IsSubmersionOnOpen Set.univ L.apply := by
  rw [isSubmersionOnOpen_iff_surjective_fderiv]
  have hF_cd : ContDiff ℝ 1 L.F := contMDiff_iff_contDiff.1 L.F.contMDiff
  have hFinv_cd : ContDiff ℝ 1 L.F.symm := contMDiff_iff_contDiff.1 L.F.symm.contMDiff
  have happ : L.apply = fun x ↦ L.F (L.A x + L.b) := funext L.apply_def
  refine ⟨by rw [happ]; exact (hF_cd.comp (L.A.contDiff.add contDiff_const)).contDiffOn,
    fun x _ ↦ ?_⟩
  have hcomp : fderiv ℝ L.apply x = (fderiv ℝ L.F (L.A x + L.b)).comp L.A := by
    rw [happ]
    exact ((hF_cd.differentiable one_ne_zero _).hasFDerivAt.comp x
      (L.A.hasFDerivAt.add_const L.b)).fderiv
  have hF_surj : Function.Surjective (fderiv ℝ L.F (L.A x + L.b)) := fun w ↦
    ⟨fderiv ℝ L.F.symm (L.F (L.A x + L.b)) w, by
      have h1 := ((hF_cd.differentiable one_ne_zero _).hasFDerivAt.comp (L.F (L.A x + L.b))
        (hFinv_cd.differentiable one_ne_zero _).hasFDerivAt).fderiv
      rw [show (L.F ∘ L.F.symm) = id from funext L.F.apply_symm_apply, fderiv_id,
        L.F.symm_apply_apply] at h1
      simpa using DFunLike.congr_fun h1.symm w⟩
  rw [hcomp]; exact hF_surj.comp L.surjective_A

/-- Restriction of a `SmoothLayer` to any open set `M ⊆ E` is a `C^1` submersion on `M`. -/
theorem SmoothLayer.isSubmersionOnOpen_of_open {E E' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (L : SmoothLayer E E') (M : Set E) : IsSubmersionOnOpen M L.apply := by
  have h := L.isSubmersionOnOpen
  rw [isSubmersionOnOpen_iff_surjective_fderiv] at h ⊢
  exact ⟨h.1.mono (subset_univ M), fun x _ ↦ h.2 x trivial⟩

/-- Between Banach (e.g. finite-dimensional) spaces, a `SmoothLayer` is an open map. -/
theorem SmoothLayer.isOpenMap {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E] [CompleteSpace E']
    (L : SmoothLayer E E') : IsOpenMap L.apply := by
  have hF : IsOpenMap L.F := L.F.toHomeomorph.isOpenMap
  have hT : IsOpenMap (fun y : E' ↦ y + L.b) := (Homeomorph.addRight L.b).isOpenMap
  have hA : IsOpenMap L.A := L.A.isOpenMap L.surjective_A
  rw [show L.apply = fun x ↦ L.F (L.A x + L.b) from funext L.apply_def]
  exact hF.comp (hT.comp hA)

/-- Images of open sets under a `SmoothLayer` between complete normed spaces are open. -/
theorem SmoothLayer.isOpen_image {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E] [CompleteSpace E']
    (L : SmoothLayer E E') {M : Set E} (hM : IsOpen M) : IsOpen (L.apply '' M) :=
  L.isOpenMap M hM

/-- Images of path-connected sets under a `SmoothLayer` remain path-connected. -/
theorem SmoothLayer.isPathConnected_image {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] (L : SmoothLayer E E') {M : Set E}
    (hM : IsPathConnected M) : IsPathConnected (L.apply '' M) :=
  hM.image L.continuous

/-- Propagates an initial domain `M₀ ⊆ E_0` forward through a sequence of `SmoothLayer`s via
`M_{i+1} = Λ_i(M_i)`, matching the manifold restriction framework of `def_layer`. -/
def SmoothLayer.propagateDomains {n : ℕ} (E : Fin (n + 1) → Type*)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (M₀ : Set (E 0)) (layers : ∀ i : Fin n, SmoothLayer (E i.castSucc) (E i.succ)) :
    ∀ i : Fin (n + 1), Set (E i) :=
  Fin.induction M₀ (fun i prev ↦ (layers i).apply '' prev)

@[simp] lemma SmoothLayer.propagateDomains_zero {n : ℕ} (E : Fin (n + 1) → Type*)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (M₀ : Set (E 0)) (layers : ∀ i : Fin n, SmoothLayer (E i.castSucc) (E i.succ)) :
    SmoothLayer.propagateDomains E M₀ layers 0 = M₀ := by
  simp [SmoothLayer.propagateDomains]

@[simp] lemma SmoothLayer.propagateDomains_succ {n : ℕ} (E : Fin (n + 1) → Type*)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (M₀ : Set (E 0)) (layers : ∀ i : Fin n, SmoothLayer (E i.castSucc) (E i.succ)) (i : Fin n) :
    SmoothLayer.propagateDomains E M₀ layers i.succ =
      (layers i).apply '' SmoothLayer.propagateDomains E M₀ layers i.castSucc := by
  simp [SmoothLayer.propagateDomains]

/-- Propagated domains from an open `M₀` remain open at every layer. -/
theorem SmoothLayer.propagateDomains_isOpen {n : ℕ} (E : Fin (n + 1) → Type*)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    {M₀ : Set (E 0)} (hM₀ : IsOpen M₀)
    (layers : ∀ i : Fin n, SmoothLayer (E i.castSucc) (E i.succ)) :
    ∀ i : Fin (n + 1), IsOpen (SmoothLayer.propagateDomains E M₀ layers i) :=
  Fin.induction hM₀ fun i ih ↦ (layers i).isOpen_image ih

/-- Propagated domains from a path-connected `M₀` remain path-connected at every layer. -/
theorem SmoothLayer.propagateDomains_isPathConnected {n : ℕ} (E : Fin (n + 1) → Type*)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {M₀ : Set (E 0)} (hM₀ : IsPathConnected M₀)
    (layers : ∀ i : Fin n, SmoothLayer (E i.castSucc) (E i.succ)) :
    ∀ i : Fin (n + 1), IsPathConnected (SmoothLayer.propagateDomains E M₀ layers i) :=
  Fin.induction hM₀ fun i ih ↦ (layers i).isPathConnected_image ih

/-- Constructs a `SmoothNet` from an open path-connected input domain `M₀ ⊆ E_0`, a family of
`SmoothLayer` transitions `Λ_i = (layers i).apply` (`def_layer`), and a positive-definite `C^0`
metric on the propagated output manifold `M_n`. -/
@[expose] def SmoothNet.ofLayers {n : ℕ} (E : Fin (n + 1) → Type*)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    (M₀ : Set (E 0)) (hM₀_open : IsOpen M₀) (hM₀_conn : IsPathConnected M₀)
    (layers : ∀ i : Fin n, SmoothLayer (E i.castSucc) (E i.succ))
    (gOut : Manifold.SingularRiemannianMetric 𝓘(ℝ, E (Fin.last n)) 0
      (⟨SmoothLayer.propagateDomains E M₀ layers (Fin.last n),
        SmoothLayer.propagateDomains_isOpen E hM₀_open layers (Fin.last n)⟩ :
        TopologicalSpace.Opens (E (Fin.last n))))
    (gOut_posDef : gOut.IsPosDef) : SmoothNet n where
  E := E
  M i := ⟨SmoothLayer.propagateDomains E M₀ layers i,
    SmoothLayer.propagateDomains_isOpen E hM₀_open layers i⟩
  isPathConnected_M := SmoothLayer.propagateDomains_isPathConnected E hM₀_conn layers
  Λ i := (layers i).apply
  isSubmersion_Λ i := (layers i).isSubmersionOnOpen_of_open _
  image_Λ i := (SmoothLayer.propagateDomains_succ E M₀ layers i).symm
  gOut := gOut
  gOut_posDef := gOut_posDef

@[simp] lemma SmoothNet.ofLayers_E {n : ℕ} (E : Fin (n + 1) → Type*)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    (M₀ : Set (E 0)) (hM₀_open : IsOpen M₀) (hM₀_conn : IsPathConnected M₀)
    (layers : ∀ i : Fin n, SmoothLayer (E i.castSucc) (E i.succ))
    (gOut : Manifold.SingularRiemannianMetric 𝓘(ℝ, E (Fin.last n)) 0
      (⟨SmoothLayer.propagateDomains E M₀ layers (Fin.last n),
        SmoothLayer.propagateDomains_isOpen E hM₀_open layers (Fin.last n)⟩ :
        TopologicalSpace.Opens (E (Fin.last n))))
    (gOut_posDef : gOut.IsPosDef) :
    (SmoothNet.ofLayers E M₀ hM₀_open hM₀_conn layers gOut gOut_posDef).E = E := by rfl

@[simp] lemma SmoothNet.ofLayers_Λ {n : ℕ} (E : Fin (n + 1) → Type*)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    (M₀ : Set (E 0)) (hM₀_open : IsOpen M₀) (hM₀_conn : IsPathConnected M₀)
    (layers : ∀ i : Fin n, SmoothLayer (E i.castSucc) (E i.succ))
    (gOut : Manifold.SingularRiemannianMetric 𝓘(ℝ, E (Fin.last n)) 0
      (⟨SmoothLayer.propagateDomains E M₀ layers (Fin.last n),
        SmoothLayer.propagateDomains_isOpen E hM₀_open layers (Fin.last n)⟩ :
        TopologicalSpace.Opens (E (Fin.last n))))
    (gOut_posDef : gOut.IsPosDef) (i : Fin n) :
    (SmoothNet.ofLayers E M₀ hM₀_open hM₀_conn layers gOut gOut_posDef).Λ i =
      (layers i).apply := by rfl

/-- Constructs a global `SmoothNet` (`M_i = ⊤`) directly from a family of `SmoothLayer` maps and
a positive-definite `C^0` output metric on `⊤ : Opens (E_n)`. -/
@[expose] def SmoothNet.ofUnivLayers {n : ℕ} (E : Fin (n + 1) → Type*)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    (layers : ∀ i : Fin n, SmoothLayer (E i.castSucc) (E i.succ))
    (gOut : Manifold.SingularRiemannianMetric 𝓘(ℝ, E (Fin.last n)) 0
      (⊤ : TopologicalSpace.Opens (E (Fin.last n))))
    (gOut_posDef : gOut.IsPosDef) : SmoothNet n where
  E := E
  M _ := ⊤
  isPathConnected_M _ := isPathConnected_univ
  Λ i := (layers i).apply
  isSubmersion_Λ i := (layers i).isSubmersionOnOpen
  image_Λ i := (layers i).image_univ
  gOut := gOut
  gOut_posDef := gOut_posDef

@[simp] lemma SmoothNet.ofUnivLayers_E {n : ℕ} (E : Fin (n + 1) → Type*)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    (layers : ∀ i : Fin n, SmoothLayer (E i.castSucc) (E i.succ))
    (gOut : Manifold.SingularRiemannianMetric 𝓘(ℝ, E (Fin.last n)) 0
      (⊤ : TopologicalSpace.Opens (E (Fin.last n))))
    (gOut_posDef : gOut.IsPosDef) :
    (SmoothNet.ofUnivLayers E layers gOut gOut_posDef).E = E := by rfl

@[simp] lemma SmoothNet.ofUnivLayers_M {n : ℕ} (E : Fin (n + 1) → Type*)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    (layers : ∀ i : Fin n, SmoothLayer (E i.castSucc) (E i.succ))
    (gOut : Manifold.SingularRiemannianMetric 𝓘(ℝ, E (Fin.last n)) 0
      (⊤ : TopologicalSpace.Opens (E (Fin.last n))))
    (gOut_posDef : gOut.IsPosDef) (i : Fin (n + 1)) :
    (SmoothNet.ofUnivLayers E layers gOut gOut_posDef).M i = ⊤ := by rfl

@[simp] lemma SmoothNet.ofUnivLayers_Λ {n : ℕ} (E : Fin (n + 1) → Type*)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    (layers : ∀ i : Fin n, SmoothLayer (E i.castSucc) (E i.succ))
    (gOut : Manifold.SingularRiemannianMetric 𝓘(ℝ, E (Fin.last n)) 0
      (⊤ : TopologicalSpace.Opens (E (Fin.last n))))
    (gOut_posDef : gOut.IsPosDef) (i : Fin n) :
    (SmoothNet.ofUnivLayers E layers gOut gOut_posDef).Λ i = (layers i).apply := by rfl

/-- Componentwise hyperbolic sine `C^1` diffeomorphism on `EuclideanSpace ℝ (Fin d)`, providing
a concrete nonlinear activation `F` for `SmoothLayer`. -/
def sinhDiffeo (d : ℕ) :
    EuclideanSpace ℝ (Fin d) ≃ₘ^1⟮𝓘(ℝ, EuclideanSpace ℝ (Fin d)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin d))⟯ EuclideanSpace ℝ (Fin d) where
  toFun x := WithLp.toLp 2 (fun j ↦ Real.sinh (x j))
  invFun y := WithLp.toLp 2 (fun j ↦ Real.arsinh (y j))
  left_inv x := by ext j; simp [Real.arsinh_sinh]
  right_inv y := by ext j; simp [Real.sinh_arsinh]
  contMDiff_toFun := by
    rw [contMDiff_iff_contDiff]
    have hpi : ContDiff ℝ 1 (fun (x : EuclideanSpace ℝ (Fin d)) j ↦ Real.sinh (x j)) :=
      contDiff_pi.2 fun j ↦ Real.contDiff_sinh.comp (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
    exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.toContinuousLinearMap)
      |>.contDiff.comp hpi
  contMDiff_invFun := by
    rw [contMDiff_iff_contDiff]
    have hpi : ContDiff ℝ 1 (fun (y : EuclideanSpace ℝ (Fin d)) j ↦ Real.arsinh (y j)) :=
      contDiff_pi.2 fun j ↦ Real.contDiff_arsinh.comp (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
    exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.toContinuousLinearMap)
      |>.contDiff.comp hpi

@[simp] lemma sinhDiffeo_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    sinhDiffeo d x j = Real.sinh (x j) := by rfl

/-- Ambient Euclidean spaces `ℝ³`, `ℝ²`, `ℝ¹` for `twoLayerWitness`. -/
abbrev twoLayerSpace (i : Fin 3) : Type := EuclideanSpace ℝ (Fin (3 - i.1))

/-- Coordinate-drop projection `ℝ^{m+1} → ℝ^m` used in `twoLayerWitness`. -/
def dropLastProj (m : ℕ) : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  ((WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toLinearMap.comp
    ({ toFun := fun (v : EuclideanSpace ℝ (Fin (m + 1))) j ↦ v j.castSucc
       map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ] (Fin m → ℝ))).toContinuousLinearMap

@[simp] lemma dropLastProj_apply (m : ℕ) (v : EuclideanSpace ℝ (Fin (m + 1))) (j : Fin m) :
    dropLastProj m v j = v j.castSucc := by rfl

lemma dropLastProj_surjective (m : ℕ) : Function.Surjective (dropLastProj m) := fun y ↦ by
  refine ⟨WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) (fun j : Fin m ↦ y j) (0 : ℝ)), ?_⟩
  ext j
  change Fin.snoc (α := fun _ ↦ ℝ) (fun j : Fin m ↦ y j) (0 : ℝ) j.castSucc = y j
  rw [Fin.snoc_castSucc]

lemma dropLastProj_isSubmersion (m : ℕ) : IsSubmersionOnOpen Set.univ (dropLastProj m) := by
  rw [isSubmersionOnOpen_iff_surjective_fderiv]
  exact ⟨(dropLastProj m).contDiff.contDiffOn,
    fun _ _ ↦ by rw [ContinuousLinearMap.fderiv]; exact dropLastProj_surjective m⟩

/-- Concrete nonlinear `SmoothLayer` from `ℝ³` to `ℝ²` (`x ↦ sinh (A x + b)`). -/
@[expose] def twoLayerNonlinearLayer0 :
    SmoothLayer (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 2)) where
  A := dropLastProj 2
  surjective_A := dropLastProj_surjective 2
  b := WithLp.toLp 2 ![1, -1]
  F := sinhDiffeo 2

/-- Concrete nonlinear `SmoothLayer` from `ℝ²` to `ℝ¹` (`y ↦ sinh (A y + b)`). -/
@[expose] def twoLayerNonlinearLayer1 :
    SmoothLayer (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1)) where
  A := dropLastProj 1
  surjective_A := dropLastProj_surjective 1
  b := WithLp.toLp 2 ![1]
  F := sinhDiffeo 1

/-- Linear `SmoothLayer`s matching the coordinate-projection witness `twoLayerWitness`. -/
@[expose] def twoLayerLinearLayers (i : Fin 2) :
    SmoothLayer (twoLayerSpace i.castSucc) (twoLayerSpace i.succ) :=
  match i with
  | 0 => ⟨dropLastProj 2, dropLastProj_surjective 2, 0,
      Diffeomorph.refl 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 1⟩
  | 1 => ⟨dropLastProj 1, dropLastProj_surjective 1, 0,
      Diffeomorph.refl 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) 1⟩

/-- Nonlinear `SmoothLayer`s composing `twoLayerNonlinearWitness : SmoothNet 2`. -/
@[expose] def twoLayerNonlinearLayers (i : Fin 2) :
    SmoothLayer (twoLayerSpace i.castSucc) (twoLayerSpace i.succ) :=
  match i with
  | 0 => twoLayerNonlinearLayer0
  | 1 => twoLayerNonlinearLayer1

/-- Concrete non-trivial two-layer smooth neural network witness `ℝ³ → ℝ² → ℝ¹` on `⊤`
with canonical Euclidean output metric, proving joint consistency of `SmoothNet`. -/
@[expose] def twoLayerWitness : SmoothNet 2 :=
  SmoothNet.ofUnivLayers twoLayerSpace twoLayerLinearLayers
    (ofEuclideanOpens (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1))) 0)
    (isPosDef_ofEuclideanOpens _ _)

@[simp] lemma twoLayerWitness_E (i : Fin 3) : twoLayerWitness.E i = twoLayerSpace i := by rfl
@[simp] lemma twoLayerWitness_M (i : Fin 3) : twoLayerWitness.M i = ⊤ := by rfl
@[simp] lemma twoLayerWitness_Λ (i : Fin 2) :
    twoLayerWitness.Λ i = (twoLayerLinearLayers i).apply := by rfl

/-- Concrete nonlinear two-layer `SmoothNet 2` built from `SmoothLayer`s with componentwise `sinh`
activations (`twoLayerNonlinearLayer0`, `twoLayerNonlinearLayer1`) and nonzero biases. -/
@[expose] def twoLayerNonlinearWitness : SmoothNet 2 :=
  SmoothNet.ofUnivLayers twoLayerSpace twoLayerNonlinearLayers
    (ofEuclideanOpens (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1))) 0)
    (isPosDef_ofEuclideanOpens _ _)

/-- Open-ball restricted nonlinear `SmoothNet 2` (`M₀ = ball 0 1 ⊆ ℝ³`), witnessing `def_layer` on
proper open path-connected layer manifolds `M_i`. -/
@[expose] def twoLayerOpenBallWitness : SmoothNet 2 :=
  SmoothNet.ofLayers twoLayerSpace (Metric.ball 0 1) Metric.isOpen_ball
    ((convex_ball (0 : EuclideanSpace ℝ (Fin 3)) 1).isPathConnected
      (Metric.nonempty_ball.2 zero_lt_one))
    twoLayerNonlinearLayers
    (ofEuclideanOpens _ 0)
    (isPosDef_ofEuclideanOpens _ _)

@[simp] lemma twoLayerNonlinearWitness_E (i : Fin 3) :
    twoLayerNonlinearWitness.E i = twoLayerSpace i := by rfl

@[simp] lemma twoLayerOpenBallWitness_mem_M_zero (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ twoLayerOpenBallWitness.M 0 ↔ p ∈ Metric.ball 0 1 := by
  change p ∈ SmoothLayer.propagateDomains twoLayerSpace (Metric.ball 0 1)
    twoLayerNonlinearLayers 0 ↔ _
  rw [SmoothLayer.propagateDomains_zero]

/-- Explicit nonlinear evaluation formula for `twoLayerNonlinearWitness.eval`. -/
theorem twoLayerNonlinearWitness_eval (x : EuclideanSpace ℝ (Fin 3)) :
    twoLayerNonlinearWitness.eval x =
      WithLp.toLp 2 ![Real.sinh (Real.sinh (x 0 + 1) + 1)] := by
  rw [SmoothNet.eval_def]
  change twoLayerNonlinearLayer1.apply (twoLayerNonlinearLayer0.apply x) = _
  ext j; obtain rfl : j = 0 := Fin.eq_zero j
  simp [twoLayerNonlinearLayer0, twoLayerNonlinearLayer1]

/-- At every input `p ∈ ℝ³`, the nonlinear witness induces a `2`-dimensional null subspace. -/
theorem twoLayerNonlinearWitness_finrank_ker (p : EuclideanSpace ℝ (Fin 3)) :
    Module.finrank ℝ ((twoLayerNonlinearWitness.pullbackMetric 0).nullSubspace
      (⟨p, trivial⟩ : twoLayerNonlinearWitness.M 0)) = 2 := by
  have hk := twoLayerNonlinearWitness.finrank_ker_pullbackMetric 0
    (⟨p, trivial⟩ : twoLayerNonlinearWitness.M 0)
  have h3 : Module.finrank ℝ (twoLayerNonlinearWitness.E 0) = 3 := finrank_euclideanSpace_fin
  have h1 : Module.finrank ℝ (twoLayerNonlinearWitness.E (Fin.last 2)) = 1 :=
    finrank_euclideanSpace_fin
  omega

/-- On the open unit ball `M₀ = ball 0 1 ⊆ ℝ³`, `twoLayerOpenBallWitness` induces a
`2`-dimensional null subspace at every point. -/
theorem twoLayerOpenBallWitness_finrank_ker {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ Metric.ball 0 1) :
    Module.finrank ℝ ((twoLayerOpenBallWitness.pullbackMetric 0).nullSubspace
      (⟨p, (twoLayerOpenBallWitness_mem_M_zero p).2 hp⟩ : twoLayerOpenBallWitness.M 0)) = 2 := by
  have hk := twoLayerOpenBallWitness.finrank_ker_pullbackMetric 0
    (⟨p, (twoLayerOpenBallWitness_mem_M_zero p).2 hp⟩ : twoLayerOpenBallWitness.M 0)
  have h3 : Module.finrank ℝ (twoLayerOpenBallWitness.E 0) = 3 := finrank_euclideanSpace_fin
  have h1 : Module.finrank ℝ (twoLayerOpenBallWitness.E (Fin.last 2)) = 1 :=
    finrank_euclideanSpace_fin
  omega

end NeuralNetworkGeometry

section RandomWalks
namespace SmoothNet

/-- An integral curve in `M_i` starting at `γ 0` whose velocity stays in
`(net.pullbackMetric i).nullSubspace` on `[0, T]` remains in the same `N_{i+1}` equivalence
class and is null-curve equivalent to `γ 0` (`al:SIMECnD`, `manuscript.tex:303-305`). -/
theorem suffixMap_eq_of_integralNullCurve {n : ℕ} (net : SmoothNet n) (i : Fin (n + 1))
    {T : ℝ} (hT : 0 < T) {γ : ℝ → net.E i} (hγ : ContDiffOn ℝ 1 γ (Icc 0 T))
    (hmap : MapsTo γ (Icc 0 T) (net.M i))
    (hnull : ∀ (t : ℝ) (ht : t ∈ Icc 0 T),
      (tangentToAmbient (⟨γ t, hmap ht⟩ : net.M i)).symm (derivWithin γ (Icc 0 T) t) ∈
        (net.pullbackMetric i).nullSubspace ⟨γ t, hmap ht⟩) :
    (∀ t ∈ Icc 0 T, net.suffixMap i (γ t) = net.suffixMap i (γ 0)) ∧
      (∀ (t : ℝ) (ht : t ∈ Ioc 0 T),
        NullCurveEquiv (net.pullbackMetric i)
          ⟨γ 0, hmap (left_mem_Icc.2 hT.le)⟩ ⟨γ t, hmap ⟨ht.1.le, ht.2⟩⟩) := by
  have hconst : ∀ t ∈ Icc 0 T, net.suffixMap i (γ t) = net.suffixMap i (γ 0) := by
    refine isConst_along_null_piecewise (net.M i).isOpen (net.suffixMap_contDiffOn i) hmap
      ⟨0, ![0, T], rfl, rfl, Fin.forall_fin_one.2 hT,
        Fin.forall_fin_one.2 ⟨by simpa using contMDiffOn_iff_contDiffOn.2 hγ, fun s hs ↦ ?_⟩⟩
    have hs' : s ∈ Icc 0 T := by simpa using Ioo_subset_Icc_self hs
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    have hmem := (net.mem_nullSubspace_pullbackMetric_iff i ⟨γ s, hmap hs'⟩ _).1 (hnull s hs')
    rwa [ContinuousLinearEquiv.apply_symm_apply] at hmem
  refine ⟨hconst, fun t ⟨ht0, htT⟩ ↦ ?_⟩
  have hmap_mul : MapsTo (fun s : ℝ ↦ t * s) (Icc 0 1) (Icc 0 T) := fun s hs ↦
    ⟨mul_nonneg ht0.le hs.1, (mul_le_of_le_one_right ht0.le hs.2).trans htT⟩
  have hη_cd : ContDiffOn ℝ 1 (fun s ↦ γ (t * s)) (Icc 0 1) :=
    hγ.comp (contDiff_const.mul contDiff_id).contDiffOn hmap_mul
  let _ := Classical.propDecidable
  let x₀ : net.M i := ⟨γ 0, hmap (left_mem_Icc.2 hT.le)⟩
  let η : ℝ → net.M i := fun s ↦ if hs : γ (t * s) ∈ net.M i then ⟨γ (t * s), hs⟩ else x₀
  have heq : EqOn (Subtype.val ∘ η) (fun s ↦ γ (t * s)) (Icc 0 1) := fun s hs ↦ by
    dsimp only [Function.comp_apply, η]
    split_ifs with hmem
    · rfl
    · exact absurd (hmap (hmap_mul hs)) hmem
  have hη_pc : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, net.E i) 1 η 0 1 :=
    isPiecewiseContMDiffOn_opens_of_ambient (net.M i)
      (.of_contMDiffOn zero_lt_one (contMDiffOn_iff_contDiffOn.2 hη_cd)) heq
  have hη_piece : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, net.E i) 1 η (Icc 0 1) :=
    (TauCeti.ContMDiffOn.subtypeVal_comp_iff (net.M i) η (Icc 0 1)).1
      ((contMDiffOn_iff_contDiffOn.2 hη_cd).congr heq)
  rw [nullCurveEquiv_def]
  refine ⟨η, (isNullCurve_def _ _ _ _).2 ⟨hη_pc, 0, ![0, 1], rfl, rfl,
    Fin.forall_fin_one.2 zero_lt_one,
    Fin.forall_fin_one.2 ⟨by simpa using hη_piece, fun s hs ↦ ?_⟩⟩,
    Subtype.ext (by simpa using heq (left_mem_Icc.2 zero_le_one)),
    Subtype.ext (by simpa using heq (right_mem_Icc.2 zero_le_one))⟩
  have hs' : s ∈ Ioo (0 : ℝ) 1 := by simpa using hs
  have hs_icc : s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hs'
  have hev : (Subtype.val ∘ η) =ᶠ[𝓝 s] fun u ↦ γ (t * u) :=
    Filter.eventually_of_mem (Icc_mem_nhds hs'.1 hs'.2) fun u hu ↦ heq hu
  have hdv : derivWithin (fun u ↦ γ (t * u)) (Icc 0 1) s = t • derivWithin γ (Icc 0 T) (t * s) :=
    ((hγ.differentiableOn one_ne_zero (t * s) (hmap_mul hs_icc)).hasDerivWithinAt.scomp s
      (by simpa using (hasDerivWithinAt_id s (Icc 0 1)).const_mul t) hmap_mul).derivWithin
        (uniqueDiffOn_Icc zero_lt_one s hs_icc)
  have hmf : tangentToAmbient (η s) (mfderiv 𝓘(ℝ) 𝓘(ℝ, net.E i) η s 1) =
      t • derivWithin γ (Icc 0 T) (t * s) := by
    rw [tangentToAmbient_apply, ← TauCeti.Manifold.mfderiv_subtype_val_comp_apply,
      mfderiv_eq_fderiv, hev.fderiv_eq]
    change fderiv ℝ (fun u ↦ γ (t * u)) s 1 = _
    rw [fderiv_eq_smul_deriv, one_smul, ← derivWithin_of_mem_nhds (Icc_mem_nhds hs'.1 hs'.2), hdv]
  rw [net.mem_nullSubspace_pullbackMetric_iff i (η s), hmf, map_smul]
  have hker0 := (net.mem_nullSubspace_pullbackMetric_iff i ⟨γ (t * s), hmap (hmap_mul hs_icc)⟩ _).1
    (hnull (t * s) (hmap_mul hs_icc))
  have heq_s : (η s).1 = γ (t * s) := heq hs_icc
  rw [ContinuousLinearEquiv.apply_symm_apply] at hker0
  rw [heq_s, hker0, smul_zero]

/-- An integral curve starting at `γ 0` whose velocity stays in `g^{(0)}.nullSubspace` on
`[0, T]` remains in the same output equivalence class and is null-curve equivalent to `γ 0`. -/
theorem eval_eq_of_integralNullCurve {n : ℕ} (net : SmoothNet n) {T : ℝ} (hT : 0 < T)
    {γ : ℝ → net.E 0} (hγ : ContDiffOn ℝ 1 γ (Icc 0 T)) (hmap : MapsTo γ (Icc 0 T) (net.M 0))
    (hnull : ∀ (t : ℝ) (ht : t ∈ Icc 0 T),
      (tangentToAmbient (⟨γ t, hmap ht⟩ : net.M 0)).symm (derivWithin γ (Icc 0 T) t) ∈
        (net.pullbackMetric 0).nullSubspace ⟨γ t, hmap ht⟩) :
    (∀ t ∈ Icc 0 T, net.eval (γ t) = net.eval (γ 0)) ∧
      (∀ (t : ℝ) (ht : t ∈ Ioc 0 T),
        NullCurveEquiv (net.pullbackMetric 0)
          ⟨γ 0, hmap (left_mem_Icc.2 hT.le)⟩ ⟨γ t, hmap ⟨ht.1.le, ht.2⟩⟩) := by
  simpa only [eval_def] using net.suffixMap_eq_of_integralNullCurve 0 hT hγ hmap hnull

private lemma hasDerivAt_eval_line {n : ℕ} (net : SmoothNet n) (p : net.M 0) (v : net.E 0) :
    HasDerivAt (fun δ : ℝ ↦ net.eval (p.1 + δ • v)) (fderiv ℝ net.eval p.1 v) 0 := by
  have hev_sub : ContDiffOn ℝ 1 net.eval (net.M 0) := by
    rw [eval_def]; exact net.suffixMap_contDiffOn 0
  have hd : DifferentiableAt ℝ net.eval (p.1 + (0 : ℝ) • v) := by
    simpa using (hev_sub.contDiffAt ((net.M 0).isOpen.mem_nhds p.2)).differentiableAt one_ne_zero
  simpa [Function.comp_def] using hd.hasFDerivAt.comp_hasDerivAt 0
    (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p.1)

/-- Moving in any non-null direction `v ∉ nullSubspace p` leaves the output equivalence class
of `p` for all sufficiently small `δ > 0`. -/
theorem exists_eval_ne_of_not_mem_ker {n : ℕ} (net : SmoothNet n) (p : net.M 0) {v : net.E 0}
    (hv : (tangentToAmbient p).symm v ∉ (net.pullbackMetric 0).nullSubspace p) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₀, net.eval (p.1 + δ • v) ≠ net.eval p.1 := by
  rw [net.mem_nullSubspace_pullbackMetric_iff 0 p, ContinuousLinearEquiv.apply_symm_apply,
    ← eval_def] at hv
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff.1 <|
    (net.hasDerivAt_eval_line p v).isLittleO.bound (half_pos (norm_pos_iff.mpr hv))
  refine ⟨δ₀, hδ₀, fun δ ⟨hδ_pos, _⟩ heq ↦ ?_⟩
  have hle := hball (by rwa [dist_zero_right, Real.norm_eq_abs, abs_of_pos hδ_pos])
  simp only [heq, zero_smul, add_zero, sub_self, sub_zero, zero_sub, norm_neg, norm_smul,
    Real.norm_eq_abs, abs_of_pos hδ_pos] at hle
  linarith [mul_pos hδ_pos (norm_pos_iff.mpr hv)]

/-- An Euler step `p + δ • v` along a null vector `v ∈ nullSubspace p` preserves `net.eval` up
to `o(δ)` as `δ → 0`. -/
theorem isLittleO_eval_eulerStep_of_mem_ker {n : ℕ} (net : SmoothNet n) (p : net.M 0)
    {v : net.E 0} (hv : (tangentToAmbient p).symm v ∈ (net.pullbackMetric 0).nullSubspace p) :
    (fun δ : ℝ ↦ net.eval (p.1 + δ • v) - net.eval p.1) =o[𝓝 0] id := by
  rw [net.mem_nullSubspace_pullbackMetric_iff 0 p, ContinuousLinearEquiv.apply_symm_apply,
    ← eval_def] at hv
  have hline := net.hasDerivAt_eval_line p v
  rw [hv] at hline
  rw [Asymptotics.isLittleO_iff]; intro c hc
  filter_upwards [hline.isLittleO.bound hc] with δ hδ; simpa using hδ

end SmoothNet
end RandomWalks

section PolygonalAndMesh
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Polygonal walk interpolating points `p 0, ..., p K` on `[0, K]`. -/
def polygonalCurve {K : ℕ} (p : Fin (K + 1) → E) (t : ℝ) : E :=
  if hK : 0 < K then
    let k := min (Nat.floor (max t 0)) (K - 1)
    lineCurve (p ⟨k, by omega⟩) (p ⟨k + 1, by omega⟩) (t - k)
  else p 0

@[simp] lemma polygonalCurve_zero {K : ℕ} (p : Fin (K + 1) → E) : polygonalCurve p 0 = p 0 := by
  by_cases hK : 0 < K <;> simp [polygonalCurve, hK]

@[simp] lemma polygonalCurve_last {K : ℕ} (p : Fin (K + 1) → E) :
    polygonalCurve p (K : ℝ) = p (Fin.last K) := by
  by_cases hK : 0 < K
  · have hfl : Nat.floor (max (K : ℝ) 0) = K := by
      rw [max_eq_left (Nat.cast_nonneg K), Nat.floor_natCast]
    have hsub : (K : ℝ) - ((K - 1 : ℕ) : ℝ) = 1 := by rw [Nat.cast_sub hK, Nat.cast_one]; ring
    simp only [polygonalCurve, hK, ↓reduceDIte, hfl, Nat.min_eq_right (Nat.sub_le K 1),
      hsub, lineCurve_one]
    exact congrArg p (Fin.ext (by dsimp; omega))
  · obtain rfl : K = 0 := by omega
    simp [polygonalCurve]

lemma polygonalCurve_eqOn_Icc {K : ℕ} (p : Fin (K + 1) → E) (j : Fin K) :
    EqOn (polygonalCurve p) (fun t ↦ lineCurve (p j.castSucc) (p j.succ) (t - j))
      (Icc (j : ℝ) (j + 1 : ℝ)) := fun t ht ↦ by
  have ht0 : 0 ≤ t := (Nat.cast_nonneg j.1).trans ht.1
  simp only [polygonalCurve, j.pos, ↓reduceDIte, max_eq_left ht0]
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · have hfl : Nat.floor ((j : ℝ) + 1) = j.1 + 1 := by rw [← Nat.cast_succ, Nat.floor_natCast]
    by_cases hj : j.1 + 1 ≤ K - 1
    · simp only [hfl, Nat.min_eq_left hj, Nat.cast_add, Nat.cast_one, sub_self, lineCurve_zero,
        add_sub_cancel_left, lineCurve_one]
      rfl
    · have hsub : (j.1 : ℝ) + 1 - ((K - 1 : ℕ) : ℝ) = 1 := by rw [show j.1 = K - 1 by omega]; ring
      simp only [hfl, Nat.min_eq_right (by omega : K - 1 ≤ j.1 + 1), hsub, lineCurve_one,
        show (j : ℝ) + 1 - j = 1 by ring]
      exact congrArg p (Fin.ext (by dsimp; omega))
  · simp only [(Nat.floor_eq_iff ht0).2 ⟨ht.1, hlt⟩, Nat.min_eq_left (by omega : j.1 ≤ K - 1)]; rfl

private lemma isPiecewiseContMDiffOn_polygonalCurve_prefix {K : ℕ} (p : Fin (K + 1) → E) :
    ∀ m, 0 < m → m ≤ K →
      TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 (polygonalCurve p) 0 m := by
  intro m hm hmK; induction m with
  | zero => exact (lt_irrefl 0 hm).elim
  | succ m ih =>
    let j : Fin K := ⟨m, hmK⟩
    have hcd : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 (polygonalCurve p)
        (Icc (m : ℝ) ((m + 1 : ℕ) : ℝ)) :=
      ((contDiff_lineCurve (p j.castSucc) (p j.succ)).comp
        (contDiff_id.sub contDiff_const)).contMDiff.contMDiffOn.congr fun t ht ↦
          polygonalCurve_eqOn_Icc p j (by simpa [Nat.cast_add, Nat.cast_one] using ht)
    have hlast : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 (polygonalCurve p)
        (m : ℝ) ((m + 1 : ℕ) : ℝ) :=
      .of_contMDiffOn (by exact_mod_cast Nat.lt_succ_self m) hcd
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simpa using hlast
    · exact (ih hm_pos (Nat.le_of_lt hmK)).trans hlast

/-- Any polygonal curve `polygonalCurve p` (`0 < K`) is piecewise `C^1` on `[0, K]`. -/
theorem isPiecewiseContMDiffOn_polygonalCurve {K : ℕ} (hK : 0 < K) (p : Fin (K + 1) → E) :
    TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 (polygonalCurve p) 0 K :=
  isPiecewiseContMDiffOn_polygonalCurve_prefix p K hK le_rfl

/-- Total pseudolength of a polygonal walk equals the sum of segment pseudolengths. -/
theorem pseudoLength_polygonalCurve {k : ℕ∞ω} (g : Manifold.SingularRiemannianMetric 𝓘(ℝ, E) k E)
    {K : ℕ} (p : Fin (K + 1) → E) :
    g.pseudoLength (polygonalCurve p) 0 K =
      ∑ j : Fin K, g.pseudoLength (lineCurve (p j.castSucc) (p j.succ)) 0 1 := by
  suffices h : ∀ m (hm : m ≤ K),
      g.pseudoLength (polygonalCurve p) 0 m =
        ∑ j : Fin m,
          g.pseudoLength (lineCurve (p (j.castLE hm).castSucc) (p (j.castLE hm).succ)) 0 1 by
    simpa [Fin.castLE_refl] using h K le_rfl
  intro m hm; induction m with
  | zero => simp
  | succ m ih =>
    let j : Fin K := ⟨m, hm⟩
    have hpiece : g.pseudoLength (polygonalCurve p) m ((m + 1 : ℕ) : ℝ) =
        g.pseudoLength (lineCurve (p j.castSucc) (p j.succ)) 0 1 := by
      have hmle : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
      rw [← g.pseudoLength_comp_affine (polygonalCurve p) hmle]
      refine g.pseudoLength_congr fun t ht ↦ ?_
      have hts : (m : ℝ) + t * (((m + 1 : ℕ) : ℝ) - m) = (j : ℝ) + t := by
        simp [j, Nat.cast_add, Nat.cast_one]
      rw [hts, polygonalCurve_eqOn_Icc p j ⟨by linarith [ht.1], by linarith [ht.2]⟩]
      simp [j]
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simpa [Fin.sum_univ_one, show Fin.castLE hm 0 = j from Fin.ext rfl,
        show j.castSucc = 0 from Fin.ext rfl] using hpiece
    · have h1 := isPiecewiseContMDiffOn_polygonalCurve_prefix p m hm_pos (Nat.le_of_lt hm)
      have h2 : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 (polygonalCurve p)
          (m : ℝ) ((m + 1 : ℕ) : ℝ) :=
        (isPiecewiseContMDiffOn_polygonalCurve_prefix p (m + 1) (Nat.succ_pos m) hm).mono
          (Nat.cast_nonneg m) (by exact_mod_cast Nat.lt_succ_self m) le_rfl
      rw [← g.pseudoLength_add h1 h2, ih (Nat.le_of_lt hm), Fin.sum_univ_castSucc,
        show Fin.castLE hm (Fin.last m) = j from Fin.ext rfl, hpiece]
      rfl

private lemma polygonalCurve_piece_energy {k : ℕ∞ω}
    (g : Manifold.SingularRiemannianMetric 𝓘(ℝ, E) k E) {K : ℕ} (p : Fin (K + 1) → E)
    (j : Fin K) :
    ∫ s in (j.1 : ℝ)..((j.1 : ℝ) + 1),
        g.form (polygonalCurve p s) (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (polygonalCurve p) s 1)
          (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (polygonalCurve p) s 1) =
      ∫ s in (0 : ℝ)..1,
        g.form (lineCurve (p j.castSucc) (p j.succ) s)
          (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (lineCurve (p j.castSucc) (p j.succ)) s 1)
          (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (lineCurve (p j.castSucc) (p j.succ)) s 1) := by
  have hcongr : ∫ s in (j.1 : ℝ)..((j.1 : ℝ) + 1),
      g.form (polygonalCurve p s) (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (polygonalCurve p) s 1)
        (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (polygonalCurve p) s 1) =
      ∫ s in (j.1 : ℝ)..((j.1 : ℝ) + 1),
        g.form (lineCurve (p j.castSucc) (p j.succ) (s - j.1))
          (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (lineCurve (p j.castSucc) (p j.succ)) (s - j.1) 1)
          (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (lineCurve (p j.castSucc) (p j.succ)) (s - j.1) 1) := by
    refine intervalIntegral.integral_congr_uIoo fun s hs ↦ ?_
    rw [uIoo_of_le (by linarith)] at hs
    have hnhds : polygonalCurve p =ᶠ[𝓝 s] fun u ↦ lineCurve (p j.castSucc) (p j.succ) (u - j) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun u hu ↦
        polygonalCurve_eqOn_Icc p j (Ioo_subset_Icc_self hu)
    have hcomp : NormedSpace.fromTangentSpace (𝕜 := ℝ) (polygonalCurve p s)
          (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (polygonalCurve p) s 1) =
        NormedSpace.fromTangentSpace (𝕜 := ℝ) (lineCurve (p j.castSucc) (p j.succ) (s - j.1))
          (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (lineCurve (p j.castSucc) (p j.succ)) (s - j.1) 1) := by
      rw [NormedSpace.fromTangentSpace_apply, NormedSpace.fromTangentSpace_apply,
        mfderiv_eq_fderiv, mfderiv_eq_fderiv, hnhds.fderiv_eq]
      change fderiv ℝ (fun u ↦ lineCurve (p j.castSucc) (p j.succ) (u - j)) s 1 =
        fderiv ℝ (lineCurve (p j.castSucc) (p j.succ)) (s - j.1) 1
      rw [fderiv_eq_smul_deriv, fderiv_eq_smul_deriv, one_smul, one_smul]
      have hd := ((contDiff_lineCurve (p j.castSucc) (p j.succ)).differentiable one_ne_zero
        (s - j)).hasDerivAt
      simpa [Function.comp_def] using (hd.scomp s ((hasDerivAt_id s).sub_const (j : ℝ))).deriv
    have hpt : polygonalCurve p s = lineCurve (p j.castSucc) (p j.succ) (s - j.1) :=
      polygonalCurve_eqOn_Icc p j (Ioo_subset_Icc_self hs)
    have hform_eq : ∀ {a b : E} (hab : a = b) {v : TangentSpace 𝓘(ℝ, E) a}
        {w : TangentSpace 𝓘(ℝ, E) b},
        NormedSpace.fromTangentSpace (𝕜 := ℝ) a v = NormedSpace.fromTangentSpace (𝕜 := ℝ) b w →
        g.form a v v = g.form b w w := by
      rintro a _ rfl v w hvw
      rw [(NormedSpace.fromTangentSpace (𝕜 := ℝ) a).injective hvw]
    exact hform_eq hpt hcomp
  rw [hcongr]
  simpa using intervalIntegral.integral_comp_sub_right (fun u ↦
    g.form (lineCurve (p j.castSucc) (p j.succ) u)
      (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (lineCurve (p j.castSucc) (p j.succ)) u 1)
      (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (lineCurve (p j.castSucc) (p j.succ)) u 1))
    (j.1 : ℝ) (a := (j.1 : ℝ)) (b := j.1 + 1)

/-- Total curve energy of a polygonal walk equals the sum of segment curve energies. -/
theorem curveEnergy_polygonalCurve {k : ℕ∞ω} (g : Manifold.SingularRiemannianMetric 𝓘(ℝ, E) k E)
    {K : ℕ} (p : Fin (K + 1) → E) :
    g.curveEnergy (polygonalCurve p) 0 K =
      ∑ j : Fin K, g.curveEnergy (lineCurve (p j.castSucc) (p j.succ)) 0 1 := by
  have hconv : ∀ (γ : ℝ → E) {a b : ℝ}, a ≤ b →
      g.curveEnergy γ a b =
        ∫ s in a..b, g.form (γ s) (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ s 1)
          (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ s 1) := fun γ a b hab ↦ by
    rw [Manifold.SingularRiemannianMetric.curveEnergy_def, integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le hab]
  have hint : ∀ a b : ℝ, a ≤ b →
      TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 (polygonalCurve p) a b →
      IntervalIntegrable (fun s ↦ g.form (polygonalCurve p s)
        (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (polygonalCurve p) s 1)
        (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (polygonalCurve p) s 1)) volume a b := fun a b hab hpc ↦ by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact (g.integrableOn_form_of_isPiecewiseContMDiffOn hpc).mono_set Ioc_subset_Icc_self
  suffices h : ∀ m (hm : m ≤ K),
      ∫ s in (0 : ℝ)..(m : ℝ), g.form (polygonalCurve p s)
          (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (polygonalCurve p) s 1)
          (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (polygonalCurve p) s 1) =
        ∑ j : Fin m, ∫ s in (0 : ℝ)..1,
          g.form (lineCurve (p (j.castLE hm).castSucc) (p (j.castLE hm).succ) s)
            (mfderiv 𝓘(ℝ) 𝓘(ℝ, E)
              (lineCurve (p (j.castLE hm).castSucc) (p (j.castLE hm).succ)) s 1)
            (mfderiv 𝓘(ℝ) 𝓘(ℝ, E)
              (lineCurve (p (j.castLE hm).castSucc) (p (j.castLE hm).succ)) s 1) by
    rw [hconv (polygonalCurve p) (Nat.cast_nonneg K)]
    simp_rw [hconv _ zero_le_one]
    simpa [Fin.castLE_refl] using h K le_rfl
  intro m hm; induction m with
  | zero => simp
  | succ m ih =>
    let j : Fin K := ⟨m, hm⟩
    have hpiece := polygonalCurve_piece_energy g p j
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · rw [Fin.sum_univ_one, show Fin.castLE hm 0 = j from Fin.ext rfl]
      simpa using hpiece
    · have h1 := isPiecewiseContMDiffOn_polygonalCurve_prefix p m hm_pos (Nat.le_of_lt hm)
      have h2 := (isPiecewiseContMDiffOn_polygonalCurve_prefix p (m + 1) (Nat.succ_pos m) hm).mono
        (Nat.cast_nonneg m) (by exact_mod_cast Nat.lt_succ_self m) le_rfl
      rw [← Nat.cast_succ] at hpiece
      have hmle : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
      rw [← intervalIntegral.integral_add_adjacent_intervals
          (hint 0 m (Nat.cast_nonneg m) h1) (hint m ((m + 1 : ℕ) : ℝ) hmle h2),
        ih (Nat.le_of_lt hm), Fin.sum_univ_castSucc,
        show Fin.castLE hm (Fin.last m) = j from Fin.ext rfl, hpiece]
      rfl

/-- Number of points `(2 ^ n) ^ k` generated after `k` iterations of branching along `2 ^ n`
null-vector grid directions in an `n`-dimensional equivalence class. -/
def meshPointCount (n k : ℕ) : ℕ := (2 ^ n) ^ k

/-- Closed-form exponent expression `meshPointCount n k = 2 ^ (n * k)`. -/
theorem meshPointCount_eq (n k : ℕ) : meshPointCount n k = 2 ^ (n * k) := by
  rw [meshPointCount, ← pow_mul]

/-- Concrete MNIST mesh-complexity bound (`784 - 10 = 774` dimensions, `10` iterations):
`meshPointCount 774 10 = 2 ^ 7740 > 10 ^ 2329`. -/
theorem mnist_meshPointCount_gt : 10 ^ 2329 < meshPointCount 774 10 := by
  rw [meshPointCount_eq]
  have h100 : 126 * 10 ^ 28 ≤ (2 : ℕ) ^ 100 := by norm_num
  have h300 : 2 * 10 ^ 90 ≤ (2 : ℕ) ^ 300 := calc
    2 * 10 ^ 90 = (2 * 10 ^ 6) * 10 ^ 84 := by rw [show 90 = 6 + 84 by norm_num, pow_add, mul_assoc]
    _ ≤ 126 ^ 3 * 10 ^ 84 := Nat.mul_le_mul_right _ (by norm_num)
    _ = (126 * 10 ^ 28) ^ 3 := by rw [mul_pow, ← pow_mul]
    _ ≤ ((2 : ℕ) ^ 100) ^ 3 := Nat.pow_le_pow_left h100 3
    _ = (2 : ℕ) ^ 300 := by rw [← pow_mul]
  have h7500 : 10 ^ 2257 < (2 : ℕ) ^ 7500 := calc
    10 ^ 2257 = 10 ^ 7 * (10 ^ 90) ^ 25 := by
      rw [show 2257 = 7 + 90 * 25 by norm_num, pow_add, pow_mul]
    _ < (2 : ℕ) ^ 25 * (10 ^ 90) ^ 25 := Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
    _ = (2 * 10 ^ 90) ^ 25 := by rw [mul_pow]
    _ ≤ ((2 : ℕ) ^ 300) ^ 25 := Nat.pow_le_pow_left h300 25
    _ = (2 : ℕ) ^ 7500 := by rw [← pow_mul]
  have h240 : 10 ^ 72 ≤ (2 : ℕ) ^ 240 := by
    have h := Nat.pow_le_pow_left (show 10 ^ 3 ≤ (2 : ℕ) ^ 10 by norm_num) 24
    rwa [← pow_mul, ← pow_mul] at h
  calc 10 ^ 2329 = 10 ^ 2257 * 10 ^ 72 := by rw [show 2329 = 2257 + 72 by norm_num, pow_add]
    _ < (2 : ℕ) ^ 7500 * (2 : ℕ) ^ 240 :=
      (Nat.mul_lt_mul_of_pos_right h7500 (by positivity)).trans_le (Nat.mul_le_mul_left _ h240)
    _ = (2 : ℕ) ^ (774 * 10) := by rw [show 774 * 10 = 7500 + 240 by norm_num, pow_add]

end PolygonalAndMesh

end

end Papers.arxiv_2404_06104
