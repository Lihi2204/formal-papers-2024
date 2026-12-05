module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Smirnov,
   "Detecting adversarial attacks on random samples", arXiv:2408.06166 (v1),
   https://arxiv.org/abs/2408.06166. Original paper copyright (c) 2024 Gleb Smirnov,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2408_06166.Defs
public import Papers.arxiv_2408_06166.StepKernel1D
public import Papers.arxiv_2408_06166.ThetaAsymptotics

import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Probability.Kernel.Composition.MeasureCompProd
import TauCeti.Probability.Kernel.Composition.ParallelComp

/-!
# Coordinatewise Stationary Step Kernels and Undetectable Sparse and Hypercube Attacks

This module formalizes the `n`-dimensional coordinatewise stationary Markov chain on
`EuclideanSpace ℝ (Fin n)` preserving `stdGaussian (EuclideanSpace ℝ (Fin n))`, together with the
resulting undetectable adaptive sparse ternary and hypercube adversarial attacks in Section 5
(`\label{generator}`) and Section 1 (`\label{intro}`) of Gleb Smirnov, *Detecting adversarial
attacks on random samples* (`arXiv:2408.06166v1`).

Evolving each coordinate independently via `gaussianStepKernel a` yields the stationary Markov
kernel `gaussianVecStepKernel n a` on `EuclideanSpace ℝ (Fin n)`. Under the stationary one-step
coupling, Hoeffding's inequality bounds the upper tail of the coordinate stay fraction
`sparsityRatio (p.2 - p.1)` by `exp (-2 * n * ε ^ 2)`, and the event of zero unchanged coordinates
has exact probability `(1 - thresholdG a) ^ n`. Coupling via `piecewiseAttackKernel` establishes
the negative detectability halves of the sparse ternary and hypercube phase transitions, as well as
the Gaussian Minkowski-sum volume lower bound with hypercube vertices.

## Main declarations

* `Papers.«arxiv-2408.06166».gaussianVecStepKernel`: `n`-dimensional coordinatewise Markov step
  kernel on `EuclideanSpace ℝ (Fin n)` (`gaussianVecStepKernel_def`,
  `instIsMarkovKernelGaussianVecStepKernel`, `invariant_gaussianVecStepKernel`,
  `gaussianVecStepKernel_apply_support`).
* `Papers.«arxiv-2408.06166».measureReal_sparsityRatio_ge_le_exp`: Hoeffding exponential tail bound
  on the coordinate stay fraction under `stdGaussian ⊗ₘ gaussianVecStepKernel n a`.
* `Papers.«arxiv-2408.06166».measureReal_forall_ne_eq_one_sub_thresholdG_pow`: exact probability
  `(1 - thresholdG a) ^ n` of zero unchanged coordinates.
* `Papers.«arxiv-2408.06166».exists_sparse_attack_ge_one_sub_exp` and
  `Papers.«arxiv-2408.06166».exists_sparse_attack_gt_one_sub_bigO`: adaptive sparse ternary attacks
  above the sparsity threshold `thresholdG a + ε`.
* `Papers.«arxiv-2408.06166».exists_hypercube_attack_ge_one_sub_thresholdG_pow`,
  `Papers.«arxiv-2408.06166».exists_hypercube_attack_gt_one_sub_rpow`, and
  `Papers.«arxiv-2408.06166».add_measureReal_hypercubePerturbationSet_gt`: adaptive hypercube
  attacks for general `a > 0`, subcritical scaling `a = c / √(ln n)` (`0 < c < π / √2`), and the
  corresponding Gaussian Minkowski-sum lower bound.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2408.06166v1`):

* Section 1 (`\label{intro}`):
  - `\label{t_main}` part (2) and `\label{errors_sum}` (lines 224–234):
    `Papers.«arxiv-2408.06166».exists_sparse_attack_ge_one_sub_exp` and
    `Papers.«arxiv-2408.06166».exists_sparse_attack_gt_one_sub_bigO`.
  - `\label{t_cube}` part (2) (lines 263–270):
    `Papers.«arxiv-2408.06166».exists_hypercube_attack_gt_one_sub_rpow`.
  - Hypercube Minkowski-sum corollary part (2) (lines 292–296):
    `Papers.«arxiv-2408.06166».add_measureReal_hypercubePerturbationSet_gt`.
* Section 5 (`\label{generator}`, lines 603–665):
  `Papers.«arxiv-2408.06166».gaussianVecStepKernel`,
  `Papers.«arxiv-2408.06166».invariant_gaussianVecStepKernel`,
  `Papers.«arxiv-2408.06166».measureReal_sparsityRatio_ge_le_exp`,
  `Papers.«arxiv-2408.06166».measureReal_forall_ne_eq_one_sub_thresholdG_pow`, and
  `Papers.«arxiv-2408.06166».exists_hypercube_attack_ge_one_sub_thresholdG_pow`.
-/

public section

namespace Papers.arxiv_2408_06166

open Filter MeasureTheory Set
open ProbabilityTheory
open scoped ENNReal NNReal Pointwise ProbabilityTheory Topology

/-! ### `n`D Coordinatewise Stationary Markov Kernel `gaussianVecStepKernel` -/

private noncomputable def piStepKernel : ∀ n : ℕ, ℝ → Kernel (Fin n → ℝ) (Fin n → ℝ)
  | 0, _ => Kernel.id
  | n + 1, a =>
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
      ((gaussianStepKernel a ∥ₖ piStepKernel n a).comap e e.measurable).map e.symm

private instance instIsMarkovKernelPiStepKernel (n : ℕ) (a : ℝ) :
    IsMarkovKernel (piStepKernel n a) := by
  induction n with
  | zero => dsimp only [piStepKernel]; infer_instance
  | succ n ih =>
    dsimp only [piStepKernel]
    exact Kernel.IsMarkovKernel.map _
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm.measurable

private lemma piStepKernel_apply (n : ℕ) (a : ℝ) (x : Fin n → ℝ) :
    piStepKernel n a x = Measure.pi (fun i : Fin n ↦ gaussianStepKernel a (x i)) := by
  induction n with
  | zero =>
    dsimp only [piStepKernel]
    rw [Kernel.id_apply, Measure.pi_of_empty _ x]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    change (((gaussianStepKernel a ∥ₖ piStepKernel n a).comap e e.measurable).map e.symm) x = _
    rw [Kernel.map_apply _ e.symm.measurable, Kernel.comap_apply, Kernel.parallelComp_apply]
    have he1 : (e x).1 = x 0 := rfl
    have he2 : (e x).2 = fun j : Fin n ↦ x ((0 : Fin (n + 1)).succAbove j) := rfl
    rw [he1, he2, ih]
    exact ((measurePreserving_piFinSuccAbove
      (fun i : Fin (n + 1) ↦ gaussianStepKernel a (x i)) 0).symm e).map_eq

private def prodSwapMid {α β γ δ : Type*} (p : (α × γ) × (β × δ)) : (α × β) × (γ × δ) :=
  ((p.1.1, p.2.1), (p.1.2, p.2.2))

private lemma measurable_prodSwapMid {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ] :
    Measurable (@prodSwapMid α β γ δ) := by
  unfold prodSwapMid
  fun_prop

private lemma compProd_parallelComp {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    (κ : Kernel α γ) (η : Kernel β δ) [IsSFiniteKernel κ] [IsSFiniteKernel η] :
    (μ.prod ν) ⊗ₘ (κ ∥ₖ η) = ((μ ⊗ₘ κ).prod (ν ⊗ₘ η)).map prodSwapMid := by
  ext s hs
  have hs' : MeasurableSet (prodSwapMid ⁻¹' s) := hs.preimage measurable_prodSwapMid
  rw [Measure.compProd_apply hs, Measure.map_apply measurable_prodSwapMid hs,
    Measure.prod_apply hs', Measure.lintegral_compProd (measurable_measure_prodMk_left hs'),
    MeasureTheory.lintegral_prod _ (Kernel.measurable_kernel_prodMk_left hs).aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  simp_rw [Kernel.parallelComp_apply, Measure.prod_apply (measurable_prodMk_left hs),
    Measure.compProd_apply (measurable_prodMk_left hs')]
  have hmeas_yz : ∀ x' : α,
      Measurable (fun yz : β × γ ↦ η yz.1 {w : δ | ((x', yz.1), (yz.2, w)) ∈ s}) := fun x' ↦ by
    let r : (β × γ) × δ → (α × β) × (γ × δ) := fun p ↦ ((x', p.1.1), (p.1.2, p.2))
    have hr : Measurable r := by fun_prop
    exact Kernel.measurable_kernel_prodMk_left (κ := η.prodMkRight γ) (hs.preimage hr)
  exact (lintegral_lintegral_swap (μ := ν) (ν := κ x)
    (f := fun y z ↦ η y {w : δ | ((x, y), (z, w)) ∈ s}) (hmeas_yz x).aemeasurable).trans
    (lintegral_congr fun _ ↦ lintegral_congr fun _ ↦ rfl)

private lemma compProd_piStepKernel_eq_map (n : ℕ) (a : ℝ) :
    ((Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) ⊗ₘ piStepKernel n a) =
      (Measure.pi fun _ : Fin n ↦ (gaussianReal 0 1) ⊗ₘ gaussianStepKernel a).map
        (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)) := by
  let γ₁ : Measure ℝ := gaussianReal 0 1
  let ν₁ : Measure (ℝ × ℝ) := γ₁ ⊗ₘ gaussianStepKernel a
  induction n with
  | zero =>
    let lhs := (Measure.pi fun _ : Fin 0 ↦ γ₁) ⊗ₘ piStepKernel 0 a
    let rhs := (Measure.pi fun _ : Fin 0 ↦ ν₁).map
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin 0))
    have hlhs : IsProbabilityMeasure lhs := inferInstance
    have hrhs : IsProbabilityMeasure rhs :=
      ⟨by
        rw [Measure.map_apply (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin 0)).measurable
          MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    ext s _
    rcases Set.eq_empty_or_nonempty s with rfl | ⟨p, hp⟩
    · simp
    · have huniv : s = Set.univ := by ext q; simpa [Subsingleton.elim q p] using hp
      rw [huniv, hlhs.measure_univ, hrhs.measure_univ]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    let e₂ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ × ℝ) 0
    let arr := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)
    let arrSucc := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin (n + 1))
    let μ₀ : Measure (Fin (n + 1) → ℝ) := Measure.pi fun _ : Fin (n + 1) ↦ γ₁
    let η := gaussianStepKernel a ∥ₖ piStepKernel n a
    change μ₀ ⊗ₘ ((η.comap e e.measurable).map e.symm) =
      (Measure.pi fun _ : Fin (n + 1) ↦ ν₁).map arrSucc
    rw [Measure.compProd_map e.symm.measurable]
    have hpull :
        μ₀ ⊗ₘ η.comap e e.measurable =
          ((μ₀ ⊗ₘ η.comap e e.measurable).map (Prod.map e id)).map (Prod.map e.symm id) := by
      rw [Measure.map_map (e.symm.measurable.prodMap measurable_id)
        (e.measurable.prodMap measurable_id)]
      have hid :
          (Prod.map e.symm (id : ℝ × (Fin n → ℝ) → ℝ × (Fin n → ℝ))) ∘ Prod.map e id = id := by
        ext p <;> simp
      rw [hid, Measure.map_id]
    have hprod_arr :
        ν₁.prod ((Measure.pi fun _ : Fin n ↦ ν₁).map arr) =
          (ν₁.prod (Measure.pi fun _ : Fin n ↦ ν₁)).map (Prod.map id arr) := by
      have : IsProbabilityMeasure ((Measure.pi fun _ : Fin n ↦ ν₁).map arr) :=
        ⟨by rw [Measure.map_apply arr.measurable MeasurableSet.univ, Set.preimage_univ,
          measure_univ]⟩
      refine Measure.prod_eq fun s t hs ht ↦ ?_
      have hpre : Prod.map (id : ℝ × ℝ → ℝ × ℝ) arr ⁻¹' (s ×ˢ t) = s ×ˢ (arr ⁻¹' t) := by
        ext p; simp
      rw [Measure.map_apply (measurable_id.prodMap arr.measurable) (hs.prod ht),
        hpre, Measure.prod_prod, arr.map_apply t]
    rw [hpull, Measure.map_prodMap_compProd_comap μ₀ η e.measurable,
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ γ₁) 0).map_eq,
      compProd_parallelComp, ih, hprod_arr,
      ← (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ν₁) 0).map_eq]
    have hm1 : Measurable (Prod.map (id : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) e.symm) :=
      measurable_id.prodMap e.symm.measurable
    have hm2 : Measurable (Prod.map e.symm (id : ℝ × (Fin n → ℝ) → ℝ × (Fin n → ℝ))) :=
      e.symm.measurable.prodMap measurable_id
    have hm3 : Measurable (Prod.map (id : ℝ × ℝ → ℝ × ℝ) arr) :=
      measurable_id.prodMap arr.measurable
    rw [Measure.map_map hm1 hm2, Measure.map_map (hm1.comp hm2) measurable_prodSwapMid,
      Measure.map_map ((hm1.comp hm2).comp measurable_prodSwapMid) hm3,
      Measure.map_map (((hm1.comp hm2).comp measurable_prodSwapMid).comp hm3) e₂.measurable]
    congr 1
    ext w i
    · change (e.symm ((w 0).1, fun j : Fin n ↦ (w ((0 : Fin (n + 1)).succAbove j)).1)) i = (w i).1
      exact congr_fun (e.symm_apply_apply (fun k : Fin (n + 1) ↦ (w k).1)) i
    · change (e.symm ((w 0).2, fun j : Fin n ↦ (w ((0 : Fin (n + 1)).succAbove j)).2)) i = (w i).2
      exact congr_fun (e.symm_apply_apply (fun k : Fin (n + 1) ↦ (w k).2)) i

private lemma measurable_gaussianVecStepFn (n : ℕ) (a : ℝ) :
    Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦
      (Measure.pi fun i : Fin n ↦ gaussianStepKernel a (x i)).map (WithLp.toLp 2)) := by
  let κ' : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
    ((piStepKernel n a).comap (WithLp.ofLp (p := 2) (V := Fin n → ℝ))
      (WithLp.measurable_ofLp 2 _)).map (WithLp.toLp 2)
  have heq :
      (fun x : EuclideanSpace ℝ (Fin n) ↦
          (Measure.pi fun i : Fin n ↦ gaussianStepKernel a (x i)).map (WithLp.toLp 2)) =
        κ' := by
    ext1 x
    rw [Kernel.map_apply _ (WithLp.measurable_toLp 2 _), Kernel.comap_apply, piStepKernel_apply]
  rw [heq]
  exact κ'.measurable

/-- Coordinatewise `n`-dimensional stationary Markov step kernel on `EuclideanSpace ℝ (Fin n)`,
evolving each coordinate independently via `gaussianStepKernel a`. -/
noncomputable def gaussianVecStepKernel (n : ℕ) (a : ℝ) :
    Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) where
  toFun x := (Measure.pi fun i : Fin n ↦ gaussianStepKernel a (x i)).map (WithLp.toLp 2)
  measurable' := measurable_gaussianVecStepFn n a

/-- Pointwise evaluation identity for `Papers.«arxiv-2408.06166».gaussianVecStepKernel`. -/
theorem gaussianVecStepKernel_def (n : ℕ) (a : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gaussianVecStepKernel n a x =
      (Measure.pi fun i : Fin n ↦ gaussianStepKernel a (x i)).map (WithLp.toLp 2) := by
  rfl

private lemma gaussianVecStepKernel_eq_map_comap (n : ℕ) (a : ℝ) :
    gaussianVecStepKernel n a =
      ((piStepKernel n a).comap (WithLp.ofLp (p := 2) (V := Fin n → ℝ))
        (WithLp.measurable_ofLp 2 _)).map (WithLp.toLp 2) := by
  ext x s hs
  rw [gaussianVecStepKernel_def, Kernel.map_apply _ (WithLp.measurable_toLp 2 _),
    Kernel.comap_apply, piStepKernel_apply]

/-- `gaussianVecStepKernel n a` is a Markov kernel for all `n : ℕ` and `a : ℝ`. -/
instance instIsMarkovKernelGaussianVecStepKernel (n : ℕ) (a : ℝ) :
    IsMarkovKernel (gaussianVecStepKernel n a) := by
  rw [gaussianVecStepKernel_eq_map_comap]
  exact Kernel.IsMarkovKernel.map _ (WithLp.measurable_toLp 2 (Fin n → ℝ))

private noncomputable def splitLpFn (n : ℕ) (w : Fin n → ℝ × ℝ) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  (WithLp.toLp 2 (fun i ↦ (w i).1), WithLp.toLp 2 (fun i ↦ (w i).2))

private lemma measurable_splitLpFn (n : ℕ) : Measurable (splitLpFn n) := by
  have h1 : Measurable (fun w : Fin n → ℝ × ℝ ↦ fun i : Fin n ↦ (w i).1) :=
    Measurable.of_eval fun i ↦ measurable_fst.comp (measurable_pi_apply i)
  have h2 : Measurable (fun w : Fin n → ℝ × ℝ ↦ fun i : Fin n ↦ (w i).2) :=
    Measurable.of_eval fun i ↦ measurable_snd.comp (measurable_pi_apply i)
  exact ((WithLp.measurable_toLp 2 _).comp h1).prodMk ((WithLp.measurable_toLp 2 _).comp h2)

private lemma compProd_gaussianVecStepKernel_eq_map (n : ℕ) (a : ℝ) :
    ((stdGaussian (EuclideanSpace ℝ (Fin n))) ⊗ₘ gaussianVecStepKernel n a) =
      (Measure.pi fun _ : Fin n ↦ (gaussianReal 0 1) ⊗ₘ gaussianStepKernel a).map
        (splitLpFn n) := by
  let γₙ := stdGaussian (EuclideanSpace ℝ (Fin n))
  let ofLpMeas : Measurable (WithLp.ofLp (p := 2) (V := Fin n → ℝ)) := WithLp.measurable_ofLp 2 _
  let toLpMeas : Measurable (WithLp.toLp (p := 2) (V := Fin n → ℝ)) := WithLp.measurable_toLp 2 _
  rw [gaussianVecStepKernel_eq_map_comap, Measure.compProd_map toLpMeas]
  have hpull :
      γₙ ⊗ₘ (piStepKernel n a).comap WithLp.ofLp ofLpMeas =
        ((γₙ ⊗ₘ (piStepKernel n a).comap WithLp.ofLp ofLpMeas).map
          (Prod.map WithLp.ofLp id)).map (Prod.map (WithLp.toLp 2) id) := by
    rw [Measure.map_map (toLpMeas.prodMap measurable_id) (ofLpMeas.prodMap measurable_id)]
    have hid :
        (Prod.map (WithLp.toLp 2) (id : (Fin n → ℝ) → Fin n → ℝ)) ∘
          Prod.map (WithLp.ofLp (p := 2) (V := Fin n → ℝ)) id = id := by
      ext p <;> rfl
    rw [hid, Measure.map_id]
  rw [hpull, Measure.map_prodMap_compProd_comap γₙ (piStepKernel n a) ofLpMeas,
    map_ofLp_stdGaussian n, compProd_piStepKernel_eq_map n a,
    Measure.map_map (measurable_id.prodMap toLpMeas) (toLpMeas.prodMap measurable_id),
    Measure.map_map ((measurable_id.prodMap toLpMeas).comp (toLpMeas.prodMap measurable_id))
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)).measurable]
  rfl

/-- For `a > 0`, `stdGaussian (EuclideanSpace ℝ (Fin n))` is invariant under
`gaussianVecStepKernel n a`. -/
theorem invariant_gaussianVecStepKernel {a : ℝ} (ha : 0 < a) (n : ℕ) :
    (gaussianVecStepKernel n a).Invariant (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  rw [Kernel.Invariant, ← Measure.snd_compProd, compProd_gaussianVecStepKernel_eq_map]
  let ν₁ : Measure (ℝ × ℝ) := (gaussianReal 0 1) ⊗ₘ gaussianStepKernel a
  let proj₂ : (Fin n → ℝ × ℝ) → Fin n → ℝ := fun w i ↦ (w i).2
  have hproj₂ : Measurable proj₂ :=
    Measurable.of_eval fun i ↦ measurable_snd.comp (measurable_pi_apply i)
  have hsnd_ν : ν₁.map Prod.snd = gaussianReal 0 1 := by
    change ν₁.snd = gaussianReal 0 1
    rw [Measure.snd_compProd, (invariant_gaussianStepKernel ha).def]
  rw [Measure.snd, Measure.map_map measurable_snd (measurable_splitLpFn n)]
  have hcomp : Prod.snd ∘ splitLpFn n = (WithLp.toLp 2) ∘ proj₂ := rfl
  rw [hcomp, ← Measure.map_map (WithLp.measurable_toLp 2 _) hproj₂]
  have hpi :
      (Measure.pi fun _ : Fin n ↦ ν₁).map proj₂ =
        Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1) := by
    simpa only [proj₂, hsnd_ν] using
      (Measure.pi_map_pi (μ := fun _ : Fin n ↦ ν₁) (f := fun _ ↦ Prod.snd)
        fun _ ↦ measurable_snd.aemeasurable)
  rw [hpi]
  exact map_pi_eq_stdGaussian

/-- For `a > 0` and every `x ∈ EuclideanSpace ℝ (Fin n)`, `gaussianVecStepKernel n a x` is
supported on `{y | ∀ i, y i - x i ∈ {-a, 0, a}}`. -/
theorem gaussianVecStepKernel_apply_support {a : ℝ} (ha : 0 < a) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    gaussianVecStepKernel n a x {y | ∀ i, y i - x i ∈ ({-a, 0, a} : Set ℝ)} = 1 := by
  have hmeas_set :
      MeasurableSet {y : EuclideanSpace ℝ (Fin n) | ∀ i, y i - x i ∈ ({-a, 0, a} : Set ℝ)} := by
    have hfin : ({-a, 0, a} : Set ℝ).Finite := by simp
    have hsub : {y : EuclideanSpace ℝ (Fin n) | ∀ i, y i - x i ∈ ({-a, 0, a} : Set ℝ)} =
        ⋂ i : Fin n, (fun y : EuclideanSpace ℝ (Fin n) ↦ y i - x i) ⁻¹' ({-a, 0, a} : Set ℝ) := by
      ext y; simp
    rw [hsub]
    refine MeasurableSet.iInter fun i ↦ ?_
    exact (((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)).sub_const _)
      hfin.measurableSet
  rw [gaussianVecStepKernel_def, Measure.map_apply (WithLp.measurable_toLp 2 _) hmeas_set]
  have hpre :
      WithLp.toLp 2 ⁻¹' {y : EuclideanSpace ℝ (Fin n) | ∀ i, y i - x i ∈ ({-a, 0, a} : Set ℝ)} =
        Set.univ.pi (fun i : Fin n ↦ {z : ℝ | z - x i ∈ ({-a, 0, a} : Set ℝ)}) := by
    ext z; simp
  rw [hpre, Measure.pi_pi]
  exact Finset.prod_eq_one fun i _ ↦ gaussianStepKernel_apply_support ha (x i)

private lemma ae_compProd_gaussianVecStepKernel_mem_ternary {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ∀ᵐ p ∂((stdGaussian (EuclideanSpace ℝ (Fin n))) ⊗ₘ gaussianVecStepKernel n a),
      ∀ i : Fin n, p.2 i - p.1 i ∈ ({-a, 0, a} : Set ℝ) := by
  have hfin : ({-a, 0, a} : Set ℝ).Finite := by simp
  have hp_meas :
      MeasurableSet {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
        ∀ i : Fin n, p.2 i - p.1 i ∈ ({-a, 0, a} : Set ℝ)} := by
    have heq : {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
          ∀ i : Fin n, p.2 i - p.1 i ∈ ({-a, 0, a} : Set ℝ)} =
        ⋂ i : Fin n,
          (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ p.2 i - p.1 i) ⁻¹'
            ({-a, 0, a} : Set ℝ) := by ext p; simp
    rw [heq]
    refine MeasurableSet.iInter fun i ↦ ?_
    have hi : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦ y i) :=
      (measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)
    exact ((hi.comp measurable_snd).sub (hi.comp measurable_fst)) hfin.measurableSet
  refine Measure.ae_compProd_of_ae_ae hp_meas (ae_of_all _ fun x ↦ ?_)
  rw [ae_iff]
  exact (prob_compl_eq_zero_iff (hp_meas.preimage measurable_prodMk_left)).mpr
    (gaussianVecStepKernel_apply_support ha n x)

/-- Hoeffding upper-tail bound on the coordinate sparsity ratio of the one-step perturbation under
`(stdGaussian (EuclideanSpace ℝ (Fin n))) ⊗ₘ gaussianVecStepKernel n a`: for `0 < n`, `0 < a`, and
`0 ≤ ε`, the probability that `sparsityRatio (p.2 - p.1) ≥ thresholdG a + ε` is at most
`exp (-2 * n * ε ^ 2)`. -/
theorem measureReal_sparsityRatio_ge_le_exp {n : ℕ} (hn : 0 < n) {a ε : ℝ} (ha : 0 < a)
    (hε : 0 ≤ ε) :
    ((stdGaussian (EuclideanSpace ℝ (Fin n))) ⊗ₘ gaussianVecStepKernel n a).real
        {p | thresholdG a + ε ≤ sparsityRatio (p.2 - p.1)} ≤
      Real.exp (-2 * (n : ℝ) * ε ^ 2) := by
  let ν₁ : Measure (ℝ × ℝ) := (gaussianReal 0 1) ⊗ₘ gaussianStepKernel a
  let P : Measure (Fin n → ℝ × ℝ) := Measure.pi fun _ : Fin n ↦ ν₁
  have hev_meas :
      MeasurableSet {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
        thresholdG a + ε ≤ sparsityRatio (p.2 - p.1)} :=
    measurableSet_le measurable_const
      (measurable_sparsityRatio.comp (continuous_snd.sub continuous_fst).measurable)
  rw [compProd_gaussianVecStepKernel_eq_map n a,
    map_measureReal_apply (measurable_splitLpFn n) hev_meas]
  let D : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 = q.2}
  have hD_meas : MeasurableSet D := (isClosed_eq continuous_fst continuous_snd).measurableSet
  let ind : ℝ × ℝ → ℝ := D.indicator 1
  have hind_meas : Measurable ind := measurable_const.indicator hD_meas
  let Z : Fin n → (Fin n → ℝ × ℝ) → ℝ := fun i w ↦ ind (w i)
  let Y : Fin n → (Fin n → ℝ × ℝ) → ℝ := fun i w ↦ Z i w - thresholdG a
  have hZ_indep : iIndepFun Z P := iIndepFun_pi fun _ ↦ hind_meas.aemeasurable
  have hY_indep : iIndepFun Y P := hZ_indep.comp (fun _ z ↦ z - thresholdG a) (fun _ ↦ by fun_prop)
  have hY_subG : ∀ i ∈ (Finset.univ : Finset (Fin n)), HasSubgaussianMGF (Y i) (1 / 4) P := by
    intro i _
    have hZi_meas : Measurable (Z i) := hind_meas.comp (measurable_pi_apply i)
    have hIcc : ∀ᵐ w ∂P, Z i w ∈ Set.Icc (0 : ℝ) 1 :=
      ae_of_all _ fun w ↦ by dsimp only [Z, ind]; by_cases hw : w i ∈ D <;> simp [hw]
    have hmean : P[Z i] = thresholdG a := by
      have hmp := measurePreserving_eval (fun _ : Fin n ↦ ν₁) i
      calc
        P[Z i] = ∫ q, ind q ∂ν₁ := hmp.hasLaw.integral_comp hind_meas.aestronglyMeasurable
        _ = thresholdG a := by
          dsimp only [ind]
          rw [integral_indicator_one hD_meas]
          exact compProd_gaussianStepKernel_eq_diag ha
    have hsub := hasSubgaussianMGF_of_mem_Icc hZi_meas.aemeasurable hIcc
    have hnorm : ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) = 1 / 4 := by ext; norm_num
    rwa [hmean, hnorm] at hsub
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have htail := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hY_indep hY_subG
    (ε := (n : ℝ) * ε) (mul_nonneg hn_pos.le hε)
  have hpre :
      splitLpFn n ⁻¹' {p | thresholdG a + ε ≤ sparsityRatio (p.2 - p.1)} =
        {w | (n : ℝ) * ε ≤ ∑ i : Fin n, Y i w} := by
    ext w
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, splitLpFn, sparsityRatio_def]
    have hcard :
        ((Finset.univ.filter fun i : Fin n ↦
          (WithLp.toLp 2 (fun j ↦ (w j).2) - WithLp.toLp 2 (fun j ↦ (w j).1)) i = 0).card : ℝ) =
          ∑ i : Fin n, Z i w := by
      rw [Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (if (w i).2 - (w i).1 = 0 then (1 : ℝ) else 0) = D.indicator 1 (w i)
      by_cases hwi : (w i).1 = (w i).2
      · simp [D, hwi]
      · have hsub0 : (w i).2 - (w i).1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hwi)
        simp [D, hwi, hsub0]
    have hsumY : (∑ i : Fin n, Y i w) = (∑ i : Fin n, Z i w) - (n : ℝ) * thresholdG a := by
      simp [Y, Finset.sum_sub_distrib]
    rw [hcard, hsumY, le_div_iff₀ hn_pos]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hrhs :
      Real.exp (-((n : ℝ) * ε) ^ 2 / (2 * ↑(∑ _i : Fin n, (1 / 4 : ℝ≥0)))) =
        Real.exp (-2 * (n : ℝ) * ε ^ 2) := by
    congr 1
    have hsum_nnr : (↑(∑ _i : Fin n, (1 / 4 : ℝ≥0)) : ℝ) = (n : ℝ) * (1 / 4) := by simp
    rw [hsum_nnr]
    field_simp [hn_pos.ne']
    ring
  rw [hpre]
  exact htail.trans_eq hrhs

/-- Exact probability of zero unchanged coordinates under
`(stdGaussian (EuclideanSpace ℝ (Fin n))) ⊗ₘ gaussianVecStepKernel n a` (`a > 0`):
the event `{p | ∀ i, p.1 i ≠ p.2 i}` has probability `(1 - thresholdG a) ^ n`. -/
theorem measureReal_forall_ne_eq_one_sub_thresholdG_pow (n : ℕ) {a : ℝ} (ha : 0 < a) :
    ((stdGaussian (EuclideanSpace ℝ (Fin n))) ⊗ₘ gaussianVecStepKernel n a).real
        {p | ∀ i : Fin n, p.1 i ≠ p.2 i} =
      (1 - thresholdG a) ^ n := by
  let ν₁ : Measure (ℝ × ℝ) := (gaussianReal 0 1) ⊗ₘ gaussianStepKernel a
  have hD_meas : MeasurableSet {q : ℝ × ℝ | q.1 = q.2} :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet
  have hev_meas :
      MeasurableSet {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
        ∀ i : Fin n, p.1 i ≠ p.2 i} := by
    have heq : {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
          ∀ i : Fin n, p.1 i ≠ p.2 i} =
        ⋂ i : Fin n,
          {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) | p.1 i = p.2 i}ᶜ := by
      ext p; simp
    rw [heq]
    refine MeasurableSet.iInter fun i ↦ ?_
    have hi : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ y i) :=
      (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)
    exact (isClosed_eq (hi.comp continuous_fst) (hi.comp continuous_snd)).measurableSet.compl
  rw [compProd_gaussianVecStepKernel_eq_map n a,
    map_measureReal_apply (measurable_splitLpFn n) hev_meas]
  have hpre :
      splitLpFn n ⁻¹' {p | ∀ i : Fin n, p.1 i ≠ p.2 i} =
        Set.univ.pi (fun _ : Fin n ↦ {q : ℝ × ℝ | q.1 = q.2}ᶜ) := by
    ext w; simp [splitLpFn]
  rw [hpre, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  have h1 : ν₁.real {q : ℝ × ℝ | q.1 = q.2}ᶜ = 1 - thresholdG a := by
    rw [probReal_compl_eq_one_sub hD_meas, compProd_gaussianStepKernel_eq_diag ha]
  calc
    (∏ _i : Fin n, (ν₁ {q : ℝ × ℝ | q.1 = q.2}ᶜ).toReal) =
        ∏ _i : Fin n, (1 - thresholdG a) := Finset.prod_congr rfl fun _ _ ↦ h1
    _ = (1 - thresholdG a) ^ n := by simp

/-! ### Undetectable Sparse Ternary and Hypercube Adversarial Attacks -/

/-- Quantitative sparse ternary attack theorem: for `n > 0`, `a > 0`, and `ε > 0`, there exists a
Markov attack kernel `κ` supported almost surely on
`sparsePerturbationSet n a (thresholdG a + ε)` such that for every measurable acceptance region
`Ω`, `falseNegativeRate γ κ Ω + falseAlarmRate γ Ω ≥ 1 - exp (-2 * n * ε ^ 2)`. -/
theorem exists_sparse_attack_ge_one_sub_exp {n : ℕ} (hn : 0 < n) {a ε : ℝ} (ha : 0 < a)
    (hε : 0 < ε) :
    ∃ κ : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)),
      IsMarkovKernel κ ∧
        (∀ x, κ x {x' | x' - x ∈ sparsePerturbationSet n a (thresholdG a + ε)} = 1) ∧
        ∀ Ω : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet Ω →
          1 - Real.exp (-2 * (n : ℝ) * ε ^ 2) ≤
            falseNegativeRate (stdGaussian (EuclideanSpace ℝ (Fin n))) κ Ω +
              falseAlarmRate (stdGaussian (EuclideanSpace ℝ (Fin n))) Ω := by
  let γ := stdGaussian (EuclideanSpace ℝ (Fin n))
  let κ₀ := gaussianVecStepKernel n a
  let S := sparsePerturbationSet n a (thresholdG a + ε)
  have hS_meas : MeasurableSet S := measurableSet_sparsePerturbationSet n a (thresholdG a + ε)
  let T : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) := {p | p.2 - p.1 ∈ S}
  have hT_meas : MeasurableSet T := (continuous_snd.sub continuous_fst).measurable hS_meas
  let v₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n ↦ a)
  let f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ x + v₀
  have hf_meas : Measurable f := (continuous_id.add continuous_const).measurable
  have hv₀_mem : v₀ ∈ S := by
    rw [mem_sparsePerturbationSet_iff, sparsityRatio_const_ne_zero ha.ne']
    exact ⟨fun _ ↦ by simp [v₀], add_pos (thresholdG_pos ha) hε⟩
  let κ := piecewiseAttackKernel κ₀ T hT_meas f hf_meas
  refine ⟨κ, inferInstance, ?_, ?_⟩
  · intro x
    refine piecewiseAttackKernel_apply_eq_one
      (R := fun z ↦ {x' | x' - z ∈ S})
      (fun z ↦ (continuous_sub_right z).measurable hS_meas)
      (fun p hp ↦ hp)
      (fun z ↦ by simpa [f] using hv₀_mem) x
  · intro Ω hΩ
    have hlow := falseNegativeRate_add_falseAlarmRate_piecewiseAttackKernel_ge
      (μ := γ) (κ₀ := κ₀) (hT := hT_meas) (hf := hf_meas)
      (invariant_gaussianVecStepKernel ha n) hΩ
    let B : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
      {p | sparsityRatio (p.2 - p.1) < thresholdG a + ε}
    have hB_meas : MeasurableSet B :=
      measurableSet_lt
        (measurable_sparsityRatio.comp (continuous_snd.sub continuous_fst).measurable)
        measurable_const
    have hTB_ae : (T : Set _) =ᵐ[γ ⊗ₘ κ₀] B := by
      filter_upwards [ae_compProd_gaussianVecStepKernel_mem_ternary ha n] with p hp
      change p.2 - p.1 ∈ S ↔ sparsityRatio (p.2 - p.1) < thresholdG a + ε
      exact ⟨fun hT ↦ (mem_sparsePerturbationSet_iff.mp hT).2,
        fun hB ↦ mem_sparsePerturbationSet_iff.mpr
          ⟨fun i ↦ by simpa [PiLp.sub_apply] using hp i, hB⟩⟩
    have hT_prob : (γ ⊗ₘ κ₀).real T = 1 - (γ ⊗ₘ κ₀).real Bᶜ := by
      rw [measureReal_congr hTB_ae, probReal_compl_eq_one_sub hB_meas]; ring
    have hBc_eq : Bᶜ = {p | thresholdG a + ε ≤ sparsityRatio (p.2 - p.1)} := by
      ext p; simp [B]
    have hhoeff : (γ ⊗ₘ κ₀).real Bᶜ ≤ Real.exp (-2 * (n : ℝ) * ε ^ 2) := by
      rw [hBc_eq]; exact measureReal_sparsityRatio_ge_le_exp hn ha hε.le
    linarith

/-- Big-O strict-inequality form of the sparse ternary attack bound: for `a > 0` and `ε > 0`, there
exists `C > 0` such that for every `n > 0` an adaptive sparse attack in
`sparsePerturbationSet n a (thresholdG a + ε)` forces
`falseNegativeRate γ κ Ω + falseAlarmRate γ Ω > 1 - C * exp (-n * ε ^ 2)` across all Borel tests
`Ω`. -/
theorem exists_sparse_attack_gt_one_sub_bigO {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∃ C > 0, ∀ n : ℕ, 0 < n →
      ∃ κ : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)),
        IsMarkovKernel κ ∧
          (∀ x, κ x {x' | x' - x ∈ sparsePerturbationSet n a (thresholdG a + ε)} = 1) ∧
          ∀ Ω : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet Ω →
            1 - C * Real.exp (-(n : ℝ) * ε ^ 2) <
              falseNegativeRate (stdGaussian (EuclideanSpace ℝ (Fin n))) κ Ω +
                falseAlarmRate (stdGaussian (EuclideanSpace ℝ (Fin n))) Ω := by
  refine ⟨1, zero_lt_one, fun n hn ↦ ?_⟩
  obtain ⟨κ, hmarkov, hsupp, hge⟩ := exists_sparse_attack_ge_one_sub_exp hn ha hε
  refine ⟨κ, hmarkov, hsupp, fun Ω hΩ ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlt_exp : Real.exp (-2 * (n : ℝ) * ε ^ 2) < Real.exp (-(n : ℝ) * ε ^ 2) := by
    rw [Real.exp_lt_exp]; nlinarith [sq_pos_of_pos hε]
  linarith [hge Ω hΩ]

/-- One-step hypercube vertex attack bound for arbitrary `a > 0` and `n : ℕ`: there exists a Markov
attack kernel `κ` supported almost surely on `hypercubePerturbationSet n a` such that for every
measurable acceptance region `Ω`,
`falseNegativeRate γ κ Ω + falseAlarmRate γ Ω ≥ (1 - thresholdG a) ^ n`. -/
theorem exists_hypercube_attack_ge_one_sub_thresholdG_pow (n : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ κ : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)),
      IsMarkovKernel κ ∧
        (∀ x, κ x {x' | x' - x ∈ hypercubePerturbationSet n a} = 1) ∧
        ∀ Ω : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet Ω →
          (1 - thresholdG a) ^ n ≤
            falseNegativeRate (stdGaussian (EuclideanSpace ℝ (Fin n))) κ Ω +
              falseAlarmRate (stdGaussian (EuclideanSpace ℝ (Fin n))) Ω := by
  let γ := stdGaussian (EuclideanSpace ℝ (Fin n))
  let κ₀ := gaussianVecStepKernel n a
  let H := hypercubePerturbationSet n a
  have hH_meas : MeasurableSet H := measurableSet_hypercubePerturbationSet n a
  let T : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) := {p | p.2 - p.1 ∈ H}
  have hT_meas : MeasurableSet T := (continuous_snd.sub continuous_fst).measurable hH_meas
  let v₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n ↦ a)
  let f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ x + v₀
  have hf_meas : Measurable f := (continuous_id.add continuous_const).measurable
  have hv₀_mem : v₀ ∈ H := mem_hypercubePerturbationSet_iff.mpr fun _ ↦ by simp [v₀]
  let κ := piecewiseAttackKernel κ₀ T hT_meas f hf_meas
  refine ⟨κ, inferInstance, ?_, ?_⟩
  · intro x
    refine piecewiseAttackKernel_apply_eq_one
      (R := fun z ↦ {x' | x' - z ∈ H})
      (fun z ↦ (continuous_sub_right z).measurable hH_meas)
      (fun p hp ↦ hp)
      (fun z ↦ by simpa [f] using hv₀_mem) x
  · intro Ω hΩ
    have hlow := falseNegativeRate_add_falseAlarmRate_piecewiseAttackKernel_ge
      (μ := γ) (κ₀ := κ₀) (hT := hT_meas) (hf := hf_meas)
      (invariant_gaussianVecStepKernel ha n) hΩ
    have hT_ae : (T : Set _) =ᵐ[γ ⊗ₘ κ₀] {p | ∀ i : Fin n, p.1 i ≠ p.2 i} := by
      filter_upwards [ae_compProd_gaussianVecStepKernel_mem_ternary ha n] with p hp
      change p.2 - p.1 ∈ H ↔ ∀ i : Fin n, p.1 i ≠ p.2 i
      refine ⟨fun hT i h_eq ↦ ?_, fun hne ↦ mem_hypercubePerturbationSet_iff.mpr fun i ↦ ?_⟩
      · have hi := mem_hypercubePerturbationSet_iff.mp hT i
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
        have h0 : (p.2 - p.1) i = 0 := sub_eq_zero.mpr h_eq.symm
        rcases hi with hneg | hpos <;> linarith
      · have hne0 : p.2 i - p.1 i ≠ 0 := sub_ne_zero.mpr (Ne.symm (hne i))
        rcases hp i with hneg | hzero | hpos
        · exact Or.inl (by simpa [PiLp.sub_apply] using hneg)
        · exact (hne0 hzero).elim
        · exact Or.inr (by simpa [PiLp.sub_apply] using hpos)
    have hT_prob : (γ ⊗ₘ κ₀).real T = (1 - thresholdG a) ^ n := by
      rw [measureReal_congr hT_ae]
      exact measureReal_forall_ne_eq_one_sub_thresholdG_pow n ha
    linarith

/-- Subcritical hypercube attack theorem (`0 < c < π / √2`): there exists `C > 0` such that for
every `n ≥ 2`, an adaptive attack with coordinate perturbations in
`hypercubePerturbationSet n (c / √(ln n))` forces
`falseNegativeRate γ κ Ω + falseAlarmRate γ Ω > 1 - C * n ^ (1 - π^2 / (2 c^2))` across all Borel
acceptance regions `Ω`. -/
theorem exists_hypercube_attack_gt_one_sub_rpow {c : ℝ} (hc0 : 0 < c)
    (hc : c < Real.pi / Real.sqrt 2) :
    ∃ C > 0, ∀ n : ℕ, 2 ≤ n →
      ∃ κ : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)),
        IsMarkovKernel κ ∧
          (∀ x,
            κ x {x' | x' - x ∈ hypercubePerturbationSet n (c / Real.sqrt (Real.log n))} = 1) ∧
          ∀ Ω : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet Ω →
            1 - C * (n : ℝ) ^ (1 - Real.pi ^ 2 / (2 * c ^ 2)) <
              falseNegativeRate (stdGaussian (EuclideanSpace ℝ (Fin n))) κ Ω +
                falseAlarmRate (stdGaussian (EuclideanSpace ℝ (Fin n))) Ω := by
  refine ⟨4 / Real.pi, by positivity, fun n hn ↦ ?_⟩
  have hn1 : (1 : ℝ) < (n : ℝ) := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  have ha : 0 < c / Real.sqrt (Real.log (n : ℝ)) :=
    div_pos hc0 (Real.sqrt_pos.mpr (Real.log_pos hn1))
  obtain ⟨κ, hmarkov, hsupp, hge⟩ := exists_hypercube_attack_ge_one_sub_thresholdG_pow n ha
  refine ⟨κ, hmarkov, hsupp, fun Ω hΩ ↦ ?_⟩
  exact (one_sub_four_div_pi_mul_rpow_lt_one_sub_thresholdG_pow hc0 hc hn).trans_le (hge Ω hΩ)

/-- Gaussian Minkowski-sum lower bound with hypercube vertices (`0 < c < π / √2`): there exists
`C > 0` such that for every `n ≥ 2` and every Borel set `Ω ⊆ EuclideanSpace ℝ (Fin n)`,
`γ(Ωᶜ) + γ(Ω + {-a, a}^n) > 1 - C * n ^ (1 - π^2 / (2 c^2))` where `a = c / √(ln n)`. -/
theorem add_measureReal_hypercubePerturbationSet_gt {c : ℝ} (hc0 : 0 < c)
    (hc : c < Real.pi / Real.sqrt 2) :
    ∃ C > 0, ∀ n : ℕ, 2 ≤ n →
      ∀ Ω : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet Ω →
        1 - C * (n : ℝ) ^ (1 - Real.pi ^ 2 / (2 * c ^ 2)) <
          (stdGaussian (EuclideanSpace ℝ (Fin n))).real Ωᶜ +
            (stdGaussian (EuclideanSpace ℝ (Fin n))).real
              (Ω + hypercubePerturbationSet n (c / Real.sqrt (Real.log n))) := by
  obtain ⟨C, hC, hattack⟩ := exists_hypercube_attack_gt_one_sub_rpow hc0 hc
  refine ⟨C, hC, fun n hn Ω hΩ ↦ ?_⟩
  let γ := stdGaussian (EuclideanSpace ℝ (Fin n))
  let a : ℝ := c / Real.sqrt (Real.log (n : ℝ))
  obtain ⟨κ, _, hsupp, hgt⟩ := hattack n hn
  have hfnr := falseNegativeRate_le_measureReal_sub (μ := γ) (κ := κ)
    (measurableSet_hypercubePerturbationSet n a) hΩ hsupp
  rw [← add_hypercubePerturbationSet_eq_sub n a Ω] at hfnr
  have hfar : falseAlarmRate γ Ω = γ.real Ωᶜ := falseAlarmRate_def γ Ω
  linarith [hgt Ω hΩ]

end Papers.arxiv_2408_06166

end
