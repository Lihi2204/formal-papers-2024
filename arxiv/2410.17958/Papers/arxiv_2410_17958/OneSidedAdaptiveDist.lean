module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Chen, Anindya De, Shivam Nadimpalli,
   Rocco A. Servedio, Erik Waingarten, "Lower Bounds for Convexity Testing", arXiv:2410.17958,
   https://arxiv.org/abs/2410.17958. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_17958.NazarovConcentration
public import Papers.arxiv_2410_17958.PrelimsHaar

import CslibFrontier.Foundations.Probability.Gaussian.CDF
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.Gaussian.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Group.Measure
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Section 4 (Part 1): The Adaptive One-Sided $\mathcal{D}_{\mathrm{no}}$ Construction and Distance
to Convexity

This module formalizes §4.1–§4.2 of `arXiv:2410.17958` (`sections/one-sided-adaptive-2.tex:17-371`):

* **§4.1 Setup & $\mathcal{D}_{\mathrm{no}}$ (`one-sided-adaptive-2.tex:17-113`)**:
  `OneSidedSample`, `oneSidedMeasure`, `projControl`, `projAction`, `embedAction`, `oneSidedC1`,
  `oneSidedRadius`, and `oneSidedSet` (plus the 3-branch characterization `mem_oneSidedSet_cases`).
* **§4.2 Sets in $\mathcal{D}_{\mathrm{no}}$ Are Far from Convex
  (`one-sided-adaptive-2.tex:235-371`)**:
  - `thinShell` (`ThinShell`)
  - **Claim 15 (`claim:a`, `one-sided-adaptive-2.tex:263-266`)**: `oneSided_claim_a`
  - **Claim 16 (`claim:fine`, `one-sided-adaptive-2.tex:291-293`)**:
    `IsFineAction`, `oneSided_claim_fine`
  - **Lemma 13 (`lem:p-enough`, `one-sided-adaptive-2.tex:248-250`)**: `oneSided_lem_p_enough`
  - **Lemma 12 (`lem:distance`, `one-sided-adaptive-2.tex:239-241`)**: `oneSided_lem_distance`
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter Metric
open scoped ENNReal NNReal RealInnerProductSpace Topology Nat

namespace Papers.arxiv_2410_17958

/-! ### §4.1 Control/action subspaces and the $\mathcal{D}_{\mathrm{no}}$ distribution -/

/-- Sample space for $\mathcal{D}_{\mathrm{no}}$ on $\mathbb{R}^{2n}$: a Haar-random orthogonal
frame $U \in O(2n)$ together with independent Nazarov vectors $g^1, \dots, g^N \sim N(0, I_n)$ on
the control subspace $C$ and action vectors $v^1, \dots, v^N \sim N(0, I_n)$ on $A$. -/
abbrev OneSidedSample (n N : ℕ) : Type :=
  OrthogonalGroup (2 * n) × (Fin N → Euc n) × (Fin N → Euc n)

/-- Probability measure of $\mathcal{D}_{\mathrm{no}}$ (`one-sided-adaptive-2.tex:111-113`). -/
@[expose]
noncomputable def oneSidedMeasure (n N : ℕ) : Measure (OneSidedSample n N) :=
  (haarOrthogonal (2 * n)).prod ((nazarovDraw n N).prod (nazarovDraw n N))

theorem oneSidedMeasure_eq_prod (n N : ℕ) :
    oneSidedMeasure n N =
      (haarOrthogonal (2 * n)).prod ((nazarovDraw n N).prod (nazarovDraw n N)) :=
  rfl

instance isProbabilityMeasure_oneSidedMeasure (n N : ℕ) :
    IsProbabilityMeasure (oneSidedMeasure n N) := by
  dsimp [oneSidedMeasure]
  infer_instance

/-- Coordinates of $x \in \mathbb{R}^{2n}$ in the control subspace $C$ (first $n$ coordinates of
$U^{-1} x$). -/
@[expose]
noncomputable def projControl {n : ℕ} (U : OrthogonalGroup (2 * n)) : Euc (2 * n) →ₗ[ℝ] Euc n :=
  (projFirstLM (Nat.le_mul_of_pos_left n two_pos)).comp (orthAct U).symm.toLinearMap

theorem projControl_apply {n : ℕ} (U : OrthogonalGroup (2 * n)) (x : Euc (2 * n)) :
    projControl U x = projFirst (Nat.le_mul_of_pos_left n two_pos) ((orthAct U).symm x) :=
  rfl

/-- Coordinates of $x \in \mathbb{R}^{2n}$ in the action subspace $A$ (last $n$ coordinates of
$U^{-1} x$). -/
@[expose]
noncomputable def projAction {n : ℕ} (U : OrthogonalGroup (2 * n)) : Euc (2 * n) →ₗ[ℝ] Euc n where
  toFun x := WithLp.toLp 2 fun i : Fin n ↦
    ((orthAct U).symm x).ofLp ⟨n + i.1, by omega⟩
  map_add' x y := by ext i; simp
  map_smul' r x := by ext i; simp

/-- Isometric embedding of an action-subspace vector $v \in \mathbb{R}^n$ into
$A \subseteq \mathbb{R}^{2n}$. -/
@[expose]
noncomputable def embedAction {n : ℕ} (U : OrthogonalGroup (2 * n)) (v : Euc n) : Euc (2 * n) :=
  orthAct U (WithLp.toLp 2 fun k : Fin (2 * n) ↦
    if h : k.1 < n then 0 else v.ofLp ⟨k.1 - n, by omega⟩)

theorem norm_sq_eq_projControl_add_projAction {n : ℕ} (U : OrthogonalGroup (2 * n))
    (x : Euc (2 * n)) :
    ‖x‖ ^ 2 = ‖projControl U x‖ ^ 2 + ‖projAction U x‖ ^ 2 := by
  set w := (orthAct U).symm x
  have hw : ‖x‖ = ‖w‖ := ((orthAct U).symm.norm_map x).symm
  rw [hw, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)]
  have hbij : ∑ k : Fin (2 * n), ‖w.ofLp k‖ ^ 2 =
      (∑ i : Fin n, ‖w.ofLp ⟨i.1, by omega⟩‖ ^ 2) +
        ∑ i : Fin n, ‖w.ofLp ⟨n + i.1, by omega⟩‖ ^ 2 := by
    let e : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
      (finSumFinEquiv (m := n) (n := n)).trans (finCongr (by ring))
    rw [← e.sum_comp (fun k : Fin (2 * n) ↦ ‖w.ofLp k‖ ^ 2), Fintype.sum_sum_type]
    congr 1
  exact hbij

theorem norm_projControl_le {n : ℕ} (U : OrthogonalGroup (2 * n)) (x : Euc (2 * n)) :
    ‖projControl U x‖ ≤ ‖x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_sq_eq_projControl_add_projAction U x]
  linarith [sq_nonneg ‖projAction U x‖]

theorem norm_projAction_le {n : ℕ} (U : OrthogonalGroup (2 * n)) (x : Euc (2 * n)) :
    ‖projAction U x‖ ≤ ‖x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_sq_eq_projControl_add_projAction U x]
  linarith [sq_nonneg ‖projControl U x‖]

@[simp]
theorem projControl_embedAction {n : ℕ} (U : OrthogonalGroup (2 * n)) (v : Euc n) :
    projControl U (embedAction U v) = 0 := by
  rw [projControl, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearIsometryEquiv.coe_toLinearEquiv, embedAction, (orthAct U).symm_apply_apply]
  ext i
  simp [projFirstLM_apply, projFirst_ofLp]

@[simp]
theorem projAction_embedAction {n : ℕ} (U : OrthogonalGroup (2 * n)) (v : Euc n) :
    projAction U (embedAction U v) = v := by
  rw [projAction, LinearMap.coe_mk, AddHom.coe_mk, embedAction, (orthAct U).symm_apply_apply]
  ext i
  have h : ¬ (n + i.1 < n) := by omega
  simp [h]

@[simp]
theorem norm_embedAction {n : ℕ} (U : OrthogonalGroup (2 * n)) (v : Euc n) :
    ‖embedAction U v‖ = ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_sq_eq_projControl_add_projAction U (embedAction U v), projControl_embedAction,
    projAction_embedAction, norm_zero, zero_pow two_ne_zero, zero_add]

theorem inner_embedAction_eq {n : ℕ} (U : OrthogonalGroup (2 * n)) (v : Euc n) (x : Euc (2 * n)) :
    ⟪embedAction U v, x⟫ = ⟪v, projAction U x⟫ := by
  have hp1 := norm_sq_eq_projControl_add_projAction U (embedAction U v + x)
  have hp2 := norm_sq_eq_projControl_add_projAction U (embedAction U v - x)
  rw [map_add, projControl_embedAction, zero_add, map_add, projAction_embedAction] at hp1
  rw [map_sub, projControl_embedAction, zero_sub, norm_neg, map_sub, projAction_embedAction] at hp2
  have hdiff : ‖embedAction U v + x‖ ^ 2 - ‖embedAction U v - x‖ ^ 2 =
      ‖v + projAction U x‖ ^ 2 - ‖v - projAction U x‖ ^ 2 := by linarith
  rw [norm_add_sq_real, norm_sub_sq_real, norm_add_sq_real, norm_sub_sq_real] at hdiff
  linarith

@[fun_prop]
theorem continuous_projControl_uncurry (n : ℕ) :
    Continuous fun p : OrthogonalGroup (2 * n) × Euc (2 * n) ↦ projControl p.1 p.2 := by
  have hsymm : Continuous fun p : OrthogonalGroup (2 * n) × Euc (2 * n) ↦
      (orthAct p.1).symm p.2 := by
    have heq : (fun p : OrthogonalGroup (2 * n) × Euc (2 * n) ↦ (orthAct p.1).symm p.2) =
        fun p ↦ orthAct p.1⁻¹ p.2 := funext fun p ↦ by rw [orthAct_symm]
    rw [heq]
    exact (continuous_orthAct_uncurry (2 * n)).comp (continuous_fst.inv.prodMk continuous_snd)
  exact (continuous_projFirst (Nat.le_mul_of_pos_left n two_pos)).comp hsymm

@[fun_prop]
theorem continuous_projAction_uncurry (n : ℕ) :
    Continuous fun p : OrthogonalGroup (2 * n) × Euc (2 * n) ↦ projAction p.1 p.2 := by
  have hsymm : Continuous fun p : OrthogonalGroup (2 * n) × Euc (2 * n) ↦
      (orthAct p.1).symm p.2 := by
    have heq : (fun p : OrthogonalGroup (2 * n) × Euc (2 * n) ↦ (orthAct p.1).symm p.2) =
        fun p ↦ orthAct p.1⁻¹ p.2 := funext fun p ↦ by rw [orthAct_symm]
    rw [heq]
    exact (continuous_orthAct_uncurry (2 * n)).comp (continuous_fst.inv.prodMk continuous_snd)
  have hlin : Continuous fun w : Euc (2 * n) ↦
      (WithLp.toLp 2 fun i : Fin n ↦ w.ofLp ⟨n + i.1, by omega⟩ : Euc n) := by
    let L : Euc (2 * n) →ₗ[ℝ] Euc n :=
      { toFun := fun w ↦ WithLp.toLp 2 fun i : Fin n ↦ w.ofLp ⟨n + i.1, by omega⟩
        map_add' := fun x y ↦ by ext i; simp
        map_smul' := fun r x ↦ by ext i; simp }
    exact L.continuous_of_finiteDimensional
  exact hlin.comp hsymm

/-- Measure-preserving orthogonal split `(projControl U, projAction U)` of $N(0, I_{2n})$ into
independent $N(0, I_n) \otimes N(0, I_n)$ for any fixed $U \in O(2n)$. -/
theorem measurePreserving_projControl_prod_projAction {n : ℕ} (U : OrthogonalGroup (2 * n)) :
    MeasurePreserving (fun x : Euc (2 * n) ↦ (projControl U x, projAction U x))
      (gaussianMeasure (2 * n)) ((gaussianMeasure n).prod (gaussianMeasure n)) := by
  let splitStd : Euc (2 * n) → Euc n × Euc n := fun w ↦
    (projFirst (Nat.le_mul_of_pos_left n two_pos) w,
      WithLp.toLp 2 fun i : Fin n ↦ w.ofLp ⟨n + i.1, by omega⟩)
  have hcomp : (fun x : Euc (2 * n) ↦ (projControl U x, projAction U x)) =
      splitStd ∘ orthAct U⁻¹ := by
    funext x
    ext i
    · simp [splitStd, projControl, projFirstLM_apply, orthAct_symm]
    · simp [splitStd, projAction, orthAct_symm]
  rw [hcomp]
  refine MeasurePreserving.comp ?_ (measurePreserving_orthAct_gaussian U⁻¹)
  let emb : Euc n × Euc n → Euc (2 * n) := fun p ↦
    WithLp.toLp 2 fun k : Fin (2 * n) ↦
      if hk : k.1 < n then p.1.ofLp ⟨k.1, hk⟩ else p.2.ofLp ⟨k.1 - n, by omega⟩
  have hsplit_inv : ∀ p : Euc n × Euc n, splitStd (emb p) = p := fun p ↦ by
    ext i
    · simp [splitStd, emb, projFirst_ofLp]
    · have h : ¬ (n + i.1 < n) := by omega
      simp [splitStd, emb, h]
  let e : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
    (finSumFinEquiv (m := n) (n := n)).trans (finCongr (by ring))
  have hmp_pi1 := measurePreserving_piCongrLeft (fun _ : Fin (2 * n) ↦ gaussianReal 0 1) e
  have hmp_sum := (MeasureTheory.measurePreserving_sumPiEquivProdPi_symm
    (fun _ : Fin n ⊕ Fin n ↦ gaussianReal 0 1))
  have hmp_lp2n := measurePreserving_toLp_pi_gaussianReal (Fin (2 * n))
  have hmp_lpn := (measurePreserving_toLp_pi_gaussianReal (Fin n)).prod
    (measurePreserving_toLp_pi_gaussianReal (Fin n))
  have hemb_mp : MeasurePreserving emb ((gaussianMeasure n).prod (gaussianMeasure n))
      (gaussianMeasure (2 * n)) := by
    have hm_emb : Measurable emb := by
      let L : Euc n × Euc n →ₗ[ℝ] Euc (2 * n) :=
        { toFun := emb
          map_add' := fun p q ↦ by ext k; by_cases hk : k.1 < n <;> simp [emb, hk]
          map_smul' := fun r p ↦ by ext k; by_cases hk : k.1 < n <;> simp [emb, hk] }
      exact L.continuous_of_finiteDimensional.measurable
    refine ⟨hm_emb, ?_⟩
    have hcomm : emb ∘ Prod.map (WithLp.toLp 2) (WithLp.toLp 2) =
        (WithLp.toLp 2) ∘ (MeasurableEquiv.piCongrLeft (fun _ : Fin (2 * n) ↦ ℝ) e) ∘
          (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin n ⊕ Fin n ↦ ℝ).symm := by
      funext pq
      ext k
      simp only [Function.comp_apply, emb, WithLp.ofLp_toLp]
      by_cases hk : k.1 < n
      · let a : Fin n := ⟨k.1, hk⟩
        have hek : e (Sum.inl a) = k := by ext; simp [e, a, finSumFinEquiv_apply_left]
        simp only [hk, ↓reduceDIte]
        conv_rhs => rw [← hek, MeasurableEquiv.piCongrLeft_apply_apply]
        rfl
      · let j : Fin n := ⟨k.1 - n, by omega⟩
        have hek : e (Sum.inr j) = k := by
          ext
          dsimp [e, j]
          omega
        simp only [hk, ↓reduceDIte]
        conv_rhs => rw [← hek, MeasurableEquiv.piCongrLeft_apply_apply]
        rfl
    have hmap1 := (hmp_lp2n.comp (hmp_pi1.comp hmp_sum)).map_eq
    rw [gaussianMeasure_eq_stdGaussian, gaussianMeasure_eq_stdGaussian, ← hmp_lpn.map_eq,
      Measure.map_map hm_emb hmp_lpn.measurable, hcomm, ← hmap1]
  have hm_split : Measurable splitStd := by
    refine Measurable.prodMk (measurable_projFirst (Nat.le_mul_of_pos_left n two_pos)) ?_
    let L : Euc (2 * n) →ₗ[ℝ] Euc n :=
      { toFun := fun w ↦ WithLp.toLp 2 fun i : Fin n ↦ w.ofLp ⟨n + i.1, by omega⟩
        map_add' := fun x y ↦ by ext i; simp
        map_smul' := fun r x ↦ by ext i; simp }
    exact L.continuous_of_finiteDimensional.measurable
  refine ⟨hm_split, ?_⟩
  rw [← hemb_mp.map_eq, Measure.map_map hm_split hemb_mp.measurable,
    show splitStd ∘ emb = id from funext hsplit_inv, Measure.map_id]

/-- Parameter $c_1 := N \left(1 - 2^{-1/N}\right)$ so that $\Phi(r/\sqrt{n})^N = \frac{1}{2}$
(`one-sided-adaptive-2.tex:38-47`). -/
@[expose]
noncomputable def oneSidedC1 (N : ℕ) : ℝ :=
  (N : ℝ) * (1 - (1 / 2 : ℝ) ^ (1 / (N : ℝ)))

/-- Radius $r$ satisfying $\Phi(r / \sqrt{n})^N = \frac{1}{2}$ (`one-sided-adaptive-2.tex:40`). -/
@[expose]
noncomputable def oneSidedRadius (n N : ℕ) : ℝ :=
  nazarovRadius n N (oneSidedC1 N)

theorem oneSidedRadius_eq_nazarovRadius (n N : ℕ) :
    oneSidedRadius n N = nazarovRadius n N (oneSidedC1 N) :=
  rfl

theorem oneSidedC1_bounds {N : ℕ} (hN : 2 ≤ N) :
    (1 / 4 : ℝ) ≤ oneSidedC1 N ∧ oneSidedC1 N ≤ Real.log 2 := by
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hpow_eq : (1 / 2 : ℝ) ^ (1 / (N : ℝ)) = Real.exp (-Real.log 2 / (N : ℝ)) := by
    rw [one_div, Real.inv_rpow two_pos.le, ← Real.rpow_neg two_pos.le,
      Real.rpow_def_of_pos two_pos]
    congr 1; ring
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hln2_lt1 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp two_pos]
    linarith [Real.add_one_le_exp (1 : ℝ), Real.exp_one_gt_d9]
  have hln2_gt : (1 / 2 : ℝ) ≤ Real.log 2 := by
    rw [Real.le_log_iff_exp_le two_pos]
    by_contra hnot
    push Not at hnot
    have := mul_lt_mul'' hnot hnot (by norm_num) (by norm_num)
    rw [← Real.exp_add, add_halves] at this
    linarith [Real.exp_one_lt_d9]
  refine ⟨?_, ?_⟩
  · set u := Real.log 2 / (N : ℝ)
    have hu_pos : 0 < u := div_pos hln2_pos hN_pos
    have hu_le : u ≤ 1 / 2 := by
      dsimp [u]
      rw [div_le_div_iff₀ hN_pos two_pos]
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    have hexp_ub : Real.exp (-u) ≤ (1 + u)⁻¹ := by
      rw [Real.exp_neg, inv_le_inv₀ (Real.exp_pos u) (by linarith)]
      linarith [Real.add_one_le_exp u]
    have h1_sub : u / (1 + u) ≤ 1 - Real.exp (-u) := by
      have : 1 - (1 + u)⁻¹ = u / (1 + u) := by field_simp; ring
      linarith
    rw [oneSidedC1, hpow_eq, show -Real.log 2 / (N : ℝ) = -u by ring]
    calc (1 / 4 : ℝ) ≤ (2 / 3) * Real.log 2 := by linarith
      _ = (N : ℝ) * (u / (3 / 2)) := by dsimp [u]; field_simp
      _ ≤ (N : ℝ) * (u / (1 + u)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left hu_pos.le (by linarith) (by linarith)) hN_pos.le
      _ ≤ (N : ℝ) * (1 - Real.exp (-u)) := mul_le_mul_of_nonneg_left h1_sub hN_pos.le
  · rw [oneSidedC1, hpow_eq]
    have h1 := Real.add_one_le_exp (-(Real.log 2 / (N : ℝ)))
    have hneg : -Real.log 2 / (N : ℝ) = -(Real.log 2 / (N : ℝ)) := neg_div _ _
    rw [← hneg] at h1
    have h2 : 1 - Real.exp (-Real.log 2 / (N : ℝ)) ≤ Real.log 2 / (N : ℝ) := by linarith
    calc (N : ℝ) * (1 - Real.exp (-Real.log 2 / (N : ℝ)))
        ≤ (N : ℝ) * (Real.log 2 / (N : ℝ)) := mul_le_mul_of_nonneg_left h2 hN_pos.le
      _ = Real.log 2 := mul_div_cancel₀ _ hN_pos.ne'

theorem stdPhi_oneSidedRadius_pow {n N : ℕ} (hn : 1 ≤ n) (hN : 2 ≤ N) :
    stdPhi (oneSidedRadius n N / √(n : ℝ)) ^ N = 1 / 2 := by
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  obtain ⟨hc_lb, hc_ub⟩ := oneSidedC1_bounds hN
  have hc_pos : 0 < oneSidedC1 N := by linarith
  have hln2_lt1 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp two_pos]
    linarith [Real.add_one_le_exp (1 : ℝ), Real.exp_one_gt_d9]
  have hc_lt_N : oneSidedC1 N < (N : ℝ) := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  rw [oneSidedRadius, stdPhi_nazarovRadius hn hc_pos hc_lt_N]
  have h1 : 1 - oneSidedC1 N / (N : ℝ) = (1 / 2 : ℝ) ^ (1 / (N : ℝ)) := by
    dsimp [oneSidedC1]; field_simp; ring
  rw [h1, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
    one_div_mul_cancel hN_pos.ne', Real.rpow_one]

/-- No-set $f_{C, A, \vec{H}, \vec{v}} \subseteq \mathbb{R}^{2n}$ drawn from
$\mathcal{D}_{\mathrm{no}}$
(`one-sided-adaptive-2.tex:103-110`). -/
@[expose]
def oneSidedSet {n N : ℕ} (r : ℝ) (ω : OneSidedSample n N) : Set (Euc (2 * n)) :=
  {x | ‖x‖ ≤ √(2 * (n : ℝ)) ∧ ‖projControl ω.1 x‖ ≤ √(n : ℝ) ∧
    ∀ j : Fin N, projControl ω.1 x ∈ nazarovFlap r (ω.2.1 j) →
      √(n : ℝ) / 2 < |⟪ω.2.2 j, projAction ω.1 x⟫|}

theorem mem_oneSidedSet_iff {n N : ℕ} {r : ℝ} {ω : OneSidedSample n N} {x : Euc (2 * n)} :
    x ∈ oneSidedSet r ω ↔
      ‖x‖ ≤ √(2 * (n : ℝ)) ∧ ‖projControl ω.1 x‖ ≤ √(n : ℝ) ∧
        ∀ j : Fin N, projControl ω.1 x ∈ nazarovFlap r (ω.2.1 j) →
          √(n : ℝ) / 2 < |⟪ω.2.2 j, projAction ω.1 x⟫| :=
  Iff.rfl

theorem measurableSet_oneSidedSet {n N : ℕ} (r : ℝ) (ω : OneSidedSample n N) :
    MeasurableSet (oneSidedSet r ω) := by
  have hmC : Measurable (projControl ω.1) :=
    (projControl ω.1).continuous_of_finiteDimensional.measurable
  have hmA : Measurable (projAction ω.1) :=
    (projAction ω.1).continuous_of_finiteDimensional.measurable
  have h1 : MeasurableSet {x : Euc (2 * n) | ‖x‖ ≤ √(2 * (n : ℝ))} :=
    measurableSet_le measurable_norm measurable_const
  have h2 : MeasurableSet {x : Euc (2 * n) | ‖projControl ω.1 x‖ ≤ √(n : ℝ)} :=
    measurableSet_le (measurable_norm.comp hmC) measurable_const
  have h3 : MeasurableSet {x : Euc (2 * n) | ∀ j : Fin N,
      projControl ω.1 x ∈ nazarovFlap r (ω.2.1 j) →
        √(n : ℝ) / 2 < |⟪ω.2.2 j, projAction ω.1 x⟫|} := by
    have heq : {x : Euc (2 * n) | ∀ j : Fin N,
        projControl ω.1 x ∈ nazarovFlap r (ω.2.1 j) →
          √(n : ℝ) / 2 < |⟪ω.2.2 j, projAction ω.1 x⟫|} =
        ⋂ j : Fin N, ((projControl ω.1 ⁻¹' nazarovFlap r (ω.2.1 j))ᶜ ∪
          {x | √(n : ℝ) / 2 < |⟪ω.2.2 j, projAction ω.1 x⟫|}) := by
      ext x; simp [imp_iff_not_or]
    rw [heq]
    exact MeasurableSet.iInter fun j ↦
      ((measurableSet_nazarovFlap r (ω.2.1 j)).preimage hmC).compl.union
        (measurableSet_lt measurable_const
          (continuous_abs.measurable.comp
            ((continuous_const.inner continuous_id).measurable.comp hmA)))
  have heq_set : oneSidedSet r ω =
      ({x | ‖x‖ ≤ √(2 * (n : ℝ))} ∩ {x | ‖projControl ω.1 x‖ ≤ √(n : ℝ)}) ∩
        {x | ∀ j : Fin N, projControl ω.1 x ∈ nazarovFlap r (ω.2.1 j) →
          √(n : ℝ) / 2 < |⟪ω.2.2 j, projAction ω.1 x⟫|} := by
    ext x; simp [oneSidedSet, and_assoc]
  rw [heq_set]
  exact (h1.inter h2).inter h3

private theorem measurableSet_oneSidedSample_mem_flap (n N : ℕ) (r : ℝ) (j : Fin N) :
    MeasurableSet {p : OneSidedSample n N × Euc (2 * n) |
      projControl p.1.1 p.2 ∈ nazarovFlap r (p.1.2.1 j)} := by
  have hmC : Continuous fun p : OneSidedSample n N × Euc (2 * n) ↦ projControl p.1.1 p.2 :=
    (continuous_projControl_uncurry n).comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have hgc : Continuous fun p : OneSidedSample n N × Euc (2 * n) ↦ p.1.2.1 j :=
    (continuous_apply j).comp (continuous_fst.comp (continuous_snd.comp continuous_fst))
  have heqf : {p : OneSidedSample n N × Euc (2 * n) |
      projControl p.1.1 p.2 ∈ nazarovFlap r (p.1.2.1 j)} =
      {p | ‖projControl p.1.1 p.2‖ ≤ √(n : ℝ)} \
        {p | ⟪projControl p.1.1 p.2, p.1.2.1 j⟫ ≤ r} := by
    ext p; simp [mem_nazarovFlap_iff]
  rw [heqf]
  exact (measurableSet_le (continuous_norm.comp hmC).measurable measurable_const).diff
    (measurableSet_le (hmC.inner hgc).measurable measurable_const)

private theorem measurableSet_oneSidedSample_mem_uniqueFlap (n N : ℕ) (r : ℝ) (i : Fin N) :
    MeasurableSet {p : OneSidedSample n N × Euc (2 * n) |
      projControl p.1.1 p.2 ∈ nazarovUniqueFlap r p.1.2.1 i} := by
  have hequ : {p : OneSidedSample n N × Euc (2 * n) |
      projControl p.1.1 p.2 ∈ nazarovUniqueFlap r p.1.2.1 i} =
      {p | projControl p.1.1 p.2 ∈ nazarovFlap r (p.1.2.1 i)} \
        ⋃ j ∈ Finset.univ.erase i,
          {p | projControl p.1.1 p.2 ∈ nazarovFlap r (p.1.2.1 j)} := by
    ext p; simp [mem_nazarovUniqueFlap_iff]
  rw [hequ]
  exact (measurableSet_oneSidedSample_mem_flap n N r i).diff
    (Finset.measurableSet_biUnion _ fun j _ ↦ measurableSet_oneSidedSample_mem_flap n N r j)

theorem measurableSet_uncurry_oneSidedSet (n N : ℕ) (r : ℝ) :
    MeasurableSet {p : OneSidedSample n N × Euc (2 * n) | p.2 ∈ oneSidedSet r p.1} := by
  have hmC : Continuous fun p : OneSidedSample n N × Euc (2 * n) ↦ projControl p.1.1 p.2 :=
    (continuous_projControl_uncurry n).comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have hmA : Continuous fun p : OneSidedSample n N × Euc (2 * n) ↦ projAction p.1.1 p.2 :=
    (continuous_projAction_uncurry n).comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have h1 : MeasurableSet {p : OneSidedSample n N × Euc (2 * n) | ‖p.2‖ ≤ √(2 * (n : ℝ))} :=
    measurableSet_le (measurable_norm.comp measurable_snd) measurable_const
  have h2 : MeasurableSet
      {p : OneSidedSample n N × Euc (2 * n) | ‖projControl p.1.1 p.2‖ ≤ √(n : ℝ)} :=
    measurableSet_le (continuous_norm.comp hmC).measurable measurable_const
  have h3 := measurableSet_oneSidedSample_mem_flap n N r
  have h4 : ∀ j : Fin N, MeasurableSet {p : OneSidedSample n N × Euc (2 * n) |
      √(n : ℝ) / 2 < |⟪p.1.2.2 j, projAction p.1.1 p.2⟫|} := fun j ↦ by
    have hv : Continuous fun p : OneSidedSample n N × Euc (2 * n) ↦ p.1.2.2 j :=
      (continuous_apply j).comp (continuous_snd.comp (continuous_snd.comp continuous_fst))
    exact measurableSet_lt measurable_const (continuous_abs.comp (hv.inner hmA)).measurable
  have heq : {p : OneSidedSample n N × Euc (2 * n) | p.2 ∈ oneSidedSet r p.1} =
      {p | ‖p.2‖ ≤ √(2 * (n : ℝ))} ∩ {p | ‖projControl p.1.1 p.2‖ ≤ √(n : ℝ)} ∩
        ⋂ j : Fin N, (({p | projControl p.1.1 p.2 ∈ nazarovFlap r (p.1.2.1 j)})ᶜ ∪
          {p | √(n : ℝ) / 2 < |⟪p.1.2.2 j, projAction p.1.1 p.2⟫|}) := by
    ext p; simp [oneSidedSet, imp_iff_not_or, and_assoc]
  rw [heq]
  exact (h1.inter h2).inter (MeasurableSet.iInter fun j ↦ (h3 j).compl.union (h4 j))

/-- Verbatim 3-case characterization of `oneSidedSet` matching
`one-sided-adaptive-2.tex:104-109`. -/
theorem mem_oneSidedSet_cases {n N : ℕ} (r : ℝ) (ω : OneSidedSample n N) (x : Euc (2 * n)) :
    (√(2 * (n : ℝ)) < ‖x‖ ∨ √(n : ℝ) < ‖projControl ω.1 x‖ → x ∉ oneSidedSet r ω) ∧
    (‖x‖ ≤ √(2 * (n : ℝ)) → projControl ω.1 x ∈ nazarovBody r ω.2.1 → x ∈ oneSidedSet r ω) ∧
    (‖x‖ ≤ √(2 * (n : ℝ)) → ‖projControl ω.1 x‖ ≤ √(n : ℝ) →
      projControl ω.1 x ∉ nazarovBody r ω.2.1 →
      (x ∈ oneSidedSet r ω ↔
        ∀ j : Fin N, projControl ω.1 x ∈ nazarovFlap r (ω.2.1 j) →
          ⟪embedAction ω.1 (ω.2.2 j), x⟫ ∉ Icc (-√(n : ℝ) / 2) (√(n : ℝ) / 2))) := by
  refine ⟨fun h hx ↦ ?_, fun h1 hB ↦ ?_, fun h1 h2 _ ↦ ?_⟩
  · rcases h with h | h
    · linarith [hx.1]
    · linarith [hx.2.1]
  · refine ⟨h1, by simpa using hB.1, fun j hj ↦ ?_⟩
    exact False.elim (hj.2 (mem_iInter.1 hB.2 j))
  · simp only [oneSidedSet, mem_ofPred_eq, h1, h2, true_and, inner_embedAction_eq]
    refine forall_congr' fun j ↦ imp_congr_right fun _ ↦ ?_
    rw [mem_Icc, neg_div, ← abs_le, not_le]

/-! ### §4.2 Sets in $\mathcal{D}_{\mathrm{no}}$ Are Far from Convex
(`one-sided-adaptive-2.tex:235`) -/

/-- $\mathrm{ThinShell} := \{x \in \mathbb{R}^{2n} : \sqrt{2n} - 2 \le \|x\| \le \sqrt{2n} - 1\}$
(`one-sided-adaptive-2.tex:244`). -/
@[expose]
def thinShell (n : ℕ) : Set (Euc (2 * n)) :=
  {x | √(2 * (n : ℝ)) - 2 ≤ ‖x‖ ∧ ‖x‖ ≤ √(2 * (n : ℝ)) - 1}

theorem measurableSet_thinShell (n : ℕ) : MeasurableSet (thinShell n) :=
  (measurableSet_le measurable_const measurable_norm).inter
    (measurableSet_le measurable_norm measurable_const)

/-- Pullback of $\bigsqcup_{i=1}^N \boldsymbol{U}_i$ from $C \cong \mathbb{R}^n$ to
$\mathbb{R}^{2n}$ (`one-sided-adaptive-2.tex:245`). -/
@[expose]
noncomputable def oneSidedUniqueUnion {n N : ℕ} (r : ℝ) (U : OrthogonalGroup (2 * n))
    (g : Fin N → Euc n) : Set (Euc (2 * n)) :=
  projControl U ⁻¹' nazarovUniqueUnion r g

private theorem measurableSet_uncurry_oneSidedUniqueUnion_inter_thinShell (n N : ℕ) (r : ℝ) :
    MeasurableSet {p : OneSidedSample n N × Euc (2 * n) |
      p.2 ∈ oneSidedUniqueUnion r p.1.1 p.1.2.1 ∩ thinShell n} := by
  have hequ : {p : OneSidedSample n N × Euc (2 * n) |
      p.2 ∈ oneSidedUniqueUnion r p.1.1 p.1.2.1} =
      ⋃ i : Fin N, {p | projControl p.1.1 p.2 ∈ nazarovUniqueFlap r p.1.2.1 i} := by
    ext p; simp [oneSidedUniqueUnion, mem_nazarovUniqueUnion_iff]
  exact (hequ ▸ MeasurableSet.iUnion fun i ↦
    measurableSet_oneSidedSample_mem_uniqueFlap n N r i).inter
    ((measurableSet_thinShell n).preimage measurable_snd)

/-- **Claim 15 (`claim:a`, `one-sided-adaptive-2.tex:263-266`)**:
for any fixed first-stage outcome $(U, g)$ with $\mathrm{Vol}(U_{\mathrm{body}} \cap
\mathrm{ThinShell}) \ge c > 0$, choosing $a = 2 \sqrt{\ln(4 / c)}$ ensures
$\Pr_{x \sim N(0, I_{2n})}[x \in U_{\mathrm{body}} \cap \mathrm{ThinShell} \wedge
\|x_C\| \in [\sqrt{n} - a, \sqrt{n}]] \ge c / 2$. -/
theorem oneSided_claim_a {n N : ℕ} (hn : 1 ≤ n) {r : ℝ} {U : OrthogonalGroup (2 * n)}
    {g : Fin N → Euc n} {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hgood : c ≤ gaussianVol (oneSidedUniqueUnion r U g ∩ thinShell n)) :
    let a := 2 * √(Real.log (4 / c))
    c / 2 ≤ (gaussianMeasure (2 * n)).real
      {x | x ∈ oneSidedUniqueUnion r U g ∩ thinShell n ∧
        √(n : ℝ) - a ≤ ‖projControl U x‖ ∧ ‖projControl U x‖ ≤ √(n : ℝ)} := by
  intro a
  have hlog_pos : 0 < Real.log (4 / c) := Real.log_pos (by rw [one_lt_div hc0]; linarith)
  have ha_pos : 0 < a := mul_pos two_pos (Real.sqrt_pos.2 hlog_pos)
  have hub_C : ∀ x ∈ oneSidedUniqueUnion r U g, ‖projControl U x‖ ≤ √(n : ℝ) := by
    intro x hx
    obtain ⟨i, hxi, _⟩ := mem_iUnion.1 hx
    simpa using hxi.1
  let Low : Set (Euc (2 * n)) := {x | ‖projControl U x‖ < √(n : ℝ) - a}
  have hLowm : MeasurableSet Low :=
    measurableSet_lt
      (measurable_norm.comp (projControl U).continuous_of_finiteDimensional.measurable)
      measurable_const
  have hLow_prob : (gaussianMeasure (2 * n)).real Low ≤ c / 4 := by
    by_cases hna : √(n : ℝ) - a ≤ 0
    · have hemp : Low = ∅ := by
        ext x; simp only [Low, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
        exact hna.trans (norm_nonneg _)
      rw [hemp, measureReal_empty]; positivity
    push Not at hna
    set t : ℝ := Real.log (4 / c)
    have ha_eq : a = 2 * √t := rfl
    have hsub : Low ⊆ {x | ‖projControl U x‖ ^ 2 - (n : ℝ) ≤ -2 * √((n : ℝ) * t)} := by
      intro x hx
      change ‖projControl U x‖ < √(n : ℝ) - a at hx
      have hsq : ‖projControl U x‖ ^ 2 ≤ (√(n : ℝ) - a) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) hna.le).2 hx.le
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
      have hsn2 : √(n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
      have hnt : √((n : ℝ) * t) = √(n : ℝ) * √t := Real.sqrt_mul hn_pos.le t
      have hexp_sq : (√(n : ℝ) - a) ^ 2 = (n : ℝ) - 4 * (√(n : ℝ) * √t) + 4 * t := by
        rw [ha_eq, sub_sq, hsn2, mul_pow, Real.sq_sqrt hlog_pos.le]
        ring
      change ‖projControl U x‖ ^ 2 - (n : ℝ) ≤ -2 * √((n : ℝ) * t)
      rw [hnt]
      rw [hexp_sq] at hsq
      have ht_le : 2 * t < √(n : ℝ) * √t := by
        have hst_pos : 0 < √t := Real.sqrt_pos.2 hlog_pos
        have h1 : 2 * √t < √(n : ℝ) := by linarith [hna, ha_eq]
        have h2 := mul_lt_mul_of_pos_right h1 hst_pos
        rwa [mul_assoc, ← sq, Real.sq_sqrt hlog_pos.le] at h2
      linarith
    refine (measureReal_mono hsub).trans ?_
    have hmp_ctrl : MeasurePreserving (projControl U) (gaussianMeasure (2 * n))
        (gaussianMeasure n) :=
      measurePreserving_fst.comp (measurePreserving_projControl_prod_projAction U)
    have hlaw : (gaussianMeasure (2 * n)).map (fun x ↦ ‖projControl U x‖ ^ 2) =
        TauCeti.Probability.chiSquaredMeasure n := by
      have hcomp : (fun x : Euc (2 * n) ↦ ‖projControl U x‖ ^ 2) =
          (fun w : Euc n ↦ ‖w‖ ^ 2) ∘ projControl U := rfl
      rw [hcomp, ← Measure.map_map (measurable_norm.pow_const 2) hmp_ctrl.measurable,
        hmp_ctrl.map_eq, gaussianMeasure_eq_stdGaussian,
          TauCeti.Probability.stdGaussian_map_norm_sq,
        finrank_euclideanSpace_fin]
    have hpre : {x : Euc (2 * n) | ‖projControl U x‖ ^ 2 - (n : ℝ) ≤ -2 * √((n : ℝ) * t)} =
        (fun x ↦ ‖projControl U x‖ ^ 2) ⁻¹' {y : ℝ | y - (n : ℝ) ≤ -2 * √((n : ℝ) * t)} := rfl
    rw [hpre, ← map_measureReal_apply (by fun_prop)
      (measurableSet_le (by fun_prop) measurable_const), hlaw]
    refine (chiSquared_lower_tail hn hlog_pos).trans_eq ?_
    dsimp [t]
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  let Good := oneSidedUniqueUnion r U g ∩ thinShell n
  have hsub_union : Good ⊆
      {x | x ∈ Good ∧ √(n : ℝ) - a ≤ ‖projControl U x‖ ∧ ‖projControl U x‖ ≤ √(n : ℝ)} ∪ Low :=
    fun x hx ↦ by
      by_cases hlt : ‖projControl U x‖ < √(n : ℝ) - a
      · exact Or.inr hlt
      · exact Or.inl ⟨hx, not_lt.1 hlt, hub_C x hx.1⟩
  have hle := (hgood.trans (measureReal_mono hsub_union)).trans (measureReal_union_le _ _)
  linarith

/-- Predicate that action draw $v$ is *fine* for $x$ (`one-sided-adaptive-2.tex:285-289`):
$x \notin f$, $x + \hat{v}^i \in f$, and $x - \hat{v}^i \in f$ for some $i$ with $x_C \in U_i$ and
$v^i \ne 0$. -/
@[expose]
def IsFineAction {n N : ℕ} (r : ℝ) (U : OrthogonalGroup (2 * n)) (g v : Fin N → Euc n)
    (x : Euc (2 * n)) : Prop :=
  ∃ i : Fin N, v i ≠ 0 ∧ projControl U x ∈ nazarovUniqueFlap r g i ∧
    x ∉ oneSidedSet r (U, g, v) ∧
    x + embedAction U (‖v i‖⁻¹ • v i) ∈ oneSidedSet r (U, g, v) ∧
    x - embedAction U (‖v i‖⁻¹ • v i) ∈ oneSidedSet r (U, g, v)

/-- **Claim 16 (`claim:fine`, `one-sided-adaptive-2.tex:291-293`)**:
for any $n \ge 300$ and any fixed $x \in U_{\mathrm{body}} \cap \mathrm{ThinShell}$ (in particular
with $\|x_C\| \in [\sqrt{n} - a, \sqrt{n}]$), with probability at least $\frac{3}{100}$ over
$v \sim N(0, I_n)^N$, $v$ is fine for $x$ (and satisfies $|\langle \hat{v}^i, x \rangle| \le 1$). -/
theorem oneSided_claim_fine {n N : ℕ} (hn : 300 ≤ n) {r : ℝ} {U : OrthogonalGroup (2 * n)}
    {g : Fin N → Euc n} {x : Euc (2 * n)}
    (hx : x ∈ oneSidedUniqueUnion r U g ∩ thinShell n) :
    (3 / 100 : ℝ) ≤ (nazarovDraw n N).real {v | IsFineAction r U g v x ∧
      ∀ i : Fin N, projControl U x ∈ nazarovUniqueFlap r g i →
        v i ≠ 0 ∧ |⟪embedAction U (‖v i‖⁻¹ • v i), x⟫| ≤ 1} := by
  obtain ⟨i₀, hxi₀⟩ := mem_iUnion.1 hx.1
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  -- Sufficient single-coordinate event on `v i₀`: `|⟪v i₀, x_A⟫| ≤ √n / 4` and `‖v i₀‖ > 3 √n / 4`
  let Ev_1 : Set (Euc n) := {w : Euc n | |⟪w, projAction U x⟫| ≤ √(n : ℝ) / 4 ∧
    (3 / 4 : ℝ) * √(n : ℝ) < ‖w‖}
  have hEv1m : MeasurableSet Ev_1 := by
    have heq : Ev_1 = {w : Euc n | |⟪w, projAction U x⟫| ≤ √(n : ℝ) / 4} ∩
        {w : Euc n | (3 / 4 : ℝ) * √(n : ℝ) < ‖w‖} := rfl
    rw [heq]
    exact (measurableSet_le (continuous_abs.comp (continuous_id.inner continuous_const)).measurable
      measurable_const).inter (measurableSet_lt measurable_const measurable_norm)
  have hsub : ((fun v : Fin N → Euc n ↦ v i₀) ⁻¹' Ev_1) ⊆
      {v | IsFineAction r U g v x ∧ ∀ i : Fin N, projControl U x ∈ nazarovUniqueFlap r g i →
        v i ≠ 0 ∧ |⟪embedAction U (‖v i‖⁻¹ • v i), x⟫| ≤ 1} := by
    intro v hv
    change |⟪v i₀, projAction U x⟫| ≤ √(n : ℝ) / 4 ∧ (3 / 4 : ℝ) * √(n : ℝ) < ‖v i₀‖ at hv
    have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn_pos
    have hv_pos : 0 < ‖v i₀‖ := lt_trans (by positivity) hv.2
    have hv0 : v i₀ ≠ 0 := norm_ne_zero_iff.1 hv_pos.ne'
    let u₀ : Euc (2 * n) := embedAction U (‖v i₀‖⁻¹ • v i₀)
    have hu₀_norm : ‖u₀‖ = 1 := by simp [u₀, norm_smul, hv_pos.ne']
    have hx_not : x ∉ oneSidedSet r (U, g, v) := by
      intro hmem
      have := hmem.2.2 i₀ hxi₀.1
      linarith
    have hx_ball : ‖x‖ ≤ √(2 * (n : ℝ)) - 1 := hx.2.2
    have hxC_ball : ‖projControl U x‖ ≤ √(n : ℝ) := by simpa using hxi₀.1.1
    have honly_i₀ : ∀ j : Fin N, projControl U x ∈ nazarovFlap r (g j) → j = i₀ := by
      intro j hj
      by_contra hne
      exact hxi₀.2 (Set.mem_iUnion₂.2 ⟨j, Finset.mem_erase.2 ⟨hne, Finset.mem_univ j⟩, hj⟩)
    have hx_plus : x + u₀ ∈ oneSidedSet r (U, g, v) := by
      refine ⟨?_, ?_, fun j hj ↦ ?_⟩
      · calc ‖x + u₀‖ ≤ ‖x‖ + ‖u₀‖ := norm_add_le x u₀
          _ ≤ (√(2 * (n : ℝ)) - 1) + 1 := by linarith
          _ = √(2 * (n : ℝ)) := by ring
      · simpa [u₀] using hxC_ball
      · rw [map_add, show projControl U u₀ = 0 by simp [u₀], add_zero] at hj
        have hji : j = i₀ := honly_i₀ j hj
        rw [hji, map_add, show projAction U u₀ = ‖v i₀‖⁻¹ • v i₀ by simp [u₀],
          inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
          inv_mul_eq_div, sq, mul_div_cancel_left₀ _ hv_pos.ne']
        have h1 := (abs_le.1 hv.1).1
        exact lt_of_lt_of_le (by linarith : √(n : ℝ) / 2 < ⟪v i₀, projAction U x⟫ + ‖v i₀‖)
          (le_abs_self _)
    have hx_minus : x - u₀ ∈ oneSidedSet r (U, g, v) := by
      refine ⟨?_, ?_, fun j hj ↦ ?_⟩
      · calc ‖x - u₀‖ ≤ ‖x‖ + ‖u₀‖ := norm_sub_le x u₀
          _ ≤ (√(2 * (n : ℝ)) - 1) + 1 := by linarith
          _ = √(2 * (n : ℝ)) := by ring
      · simpa [u₀] using hxC_ball
      · rw [map_sub, show projControl U u₀ = 0 by simp [u₀], sub_zero] at hj
        have hji : j = i₀ := honly_i₀ j hj
        rw [hji, map_sub, show projAction U u₀ = ‖v i₀‖⁻¹ • v i₀ by simp [u₀],
          inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
          inv_mul_eq_div, sq, mul_div_cancel_left₀ _ hv_pos.ne']
        have h2 := (abs_le.1 hv.1).2
        rw [lt_abs]
        right
        linarith
    refine ⟨⟨i₀, hv0, hxi₀, hx_not, hx_plus, hx_minus⟩, fun i hi ↦ ?_⟩
    have hi_eq : i = i₀ := honly_i₀ i hi.1
    rw [hi_eq]
    refine ⟨hv0, ?_⟩
    rw [inner_embedAction_eq, real_inner_smul_left, abs_mul, abs_inv, abs_norm,
      inv_mul_le_iff₀ hv_pos, mul_one]
    linarith [hv.1, hv.2]
  refine le_trans ?_ (measureReal_mono hsub)
  change (3 / 100 : ℝ) ≤ (nazarovDraw n N).real (Function.eval i₀ ⁻¹' Ev_1)
  rw [nazarovDraw_eq_pi,
    (measurePreserving_eval (fun _ : Fin N ↦ gaussianMeasure n) i₀).measureReal_preimage
      hEv1m.nullMeasurableSet]
  -- Lower-bound `(gaussianMeasure n).real Ev_1 ≥ 1 / 20 - 1 / 50 = 3 / 100`
  let A1 : Set (Euc n) := {w | |⟪w, projAction U x⟫| ≤ √(n : ℝ) / 4}
  let B1 : Set (Euc n) := {w | ‖w‖ ≤ (3 / 4 : ℝ) * √(n : ℝ)}
  have hB1m : MeasurableSet B1 := measurableSet_le measurable_norm measurable_const
  have hA1_ge : (1 / 20 : ℝ) ≤ (gaussianMeasure n).real A1 := by
    rcases eq_or_ne (projAction U x) 0 with hxA0 | hxA_ne
    · have huniv : A1 = univ := by ext w; simp [A1, hxA0, show 0 ≤ √(n : ℝ) / 4 by positivity]
      rw [huniv, probReal_univ]; norm_num
    · have hnxA_pos : 0 < ‖projAction U x‖ := norm_pos_iff.2 hxA_ne
      have hnxA_ub : ‖projAction U x‖ ≤ √(2 * (n : ℝ)) :=
        (norm_projAction_le U x).trans (hx.2.2.trans (by linarith))
      let uA : Euc n := ‖projAction U x‖⁻¹ • projAction U x
      have huA : ‖uA‖ = 1 := by simp [uA, norm_smul, hnxA_pos.ne']
      have hsub_g : ((fun w : Euc n ↦ ⟪uA, w⟫) ⁻¹' Icc (-1 / 6 : ℝ) (1 / 6)) ⊆ A1 := by
        intro w hw
        change |⟪w, projAction U x⟫| ≤ √(n : ℝ) / 4
        have heq : ⟪w, projAction U x⟫ = ‖projAction U x‖ * ⟪uA, w⟫ := by
          rw [real_inner_comm w uA]
          dsimp [uA]
          rw [real_inner_smul_right, mul_inv_cancel_left₀ hnxA_pos.ne']
        rw [heq, abs_mul, abs_of_pos hnxA_pos]
        have habs : |⟪uA, w⟫| ≤ 1 / 6 := abs_le.2 (by simpa [neg_div] using hw)
        have h2 : √(2 * (n : ℝ)) = √2 * √(n : ℝ) := Real.sqrt_mul two_pos.le _
        have hsq2 : √2 ≤ 3 / 2 := by rw [Real.sqrt_le_iff]; norm_num
        calc ‖projAction U x‖ * |⟪uA, w⟫|
            ≤ (√2 * √(n : ℝ)) * (1 / 6) :=
              mul_le_mul (h2 ▸ hnxA_ub) habs (abs_nonneg _) (by positivity)
          _ ≤ (3 / 2 * √(n : ℝ)) * (1 / 6) := by gcongr
          _ = √(n : ℝ) / 4 := by ring
      refine le_trans ?_ (measureReal_mono hsub_g)
      have hlaw : (gaussianMeasure n).map (fun w : Euc n ↦ ⟪uA, w⟫) = gaussianReal 0 1 := by
        rw [gaussianMeasure_eq_stdGaussian, stdGaussian_map_inner,
          show ‖uA‖₊ ^ 2 = (1 : ℝ≥0) from NNReal.eq (by simp [huA])]
      rw [← map_measureReal_apply (by fun_prop) measurableSet_Icc, hlaw, measureReal_def,
        gaussianReal_apply_eq_integral 0 one_ne_zero,
        ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc
          fun _ _ ↦ gaussianPDFReal_nonneg 0 1 _)]
      have hpdf_lb : ∀ y ∈ Icc (-1 / 6 : ℝ) (1 / 6), (1 / 6 : ℝ) ≤ gaussianPDFReal 0 1 y := by
        intro y hy
        rw [gaussianPDFReal_def]
        simp only [NNReal.coe_one, mul_one, sub_zero]
        have hpi : √(2 * π) ≤ 3 := by
          rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩; linarith [Real.pi_lt_d4]
        have hy2 : -y ^ 2 / 2 ≥ -1 / 2 := by
          have : y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
          linarith
        have hexp_ge : (1 / 2 : ℝ) ≤ Real.exp (-y ^ 2 / 2) := by
          linarith [Real.add_one_le_exp (-y ^ 2 / 2)]
        have hinv_ge : (1 / 3 : ℝ) ≤ (√(2 * π))⁻¹ := by
          rw [one_div]; exact inv_anti₀ (Real.sqrt_pos.2 (by positivity)) hpi
        nlinarith
      have hmono := setIntegral_mono_on (integrableOn_const (by simp))
        (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Icc hpdf_lb
      rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul] at hmono
      linarith
  have hB1_le : (gaussianMeasure n).real B1 ≤ 1 / 50 := by
    set t : ℝ := (n : ℝ) / 64
    have ht_pos : 0 < t := by positivity
    have hsub_b : B1 ⊆ {w : Euc n | ‖w‖ ^ 2 - (n : ℝ) ≤ -2 * √((n : ℝ) * t)} := fun w hw ↦ by
      change ‖w‖ ≤ (3 / 4 : ℝ) * √(n : ℝ) at hw
      have hsq := mul_self_le_mul_self (norm_nonneg w) hw
      have hsn2 : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      have hnt : √((n : ℝ) * t) = (n : ℝ) / 8 := by
        dsimp [t]
        rw [show (n : ℝ) * ((n : ℝ) / 64) = ((n : ℝ) / 8) ^ 2 by ring,
          Real.sqrt_sq (by positivity)]
      change ‖w‖ ^ 2 - (n : ℝ) ≤ -2 * √((n : ℝ) * t)
      rw [hnt]; nlinarith
    refine (measureReal_mono hsub_b).trans ?_
    have hlaw : (gaussianMeasure n).map (fun w : Euc n ↦ ‖w‖ ^ 2) =
        TauCeti.Probability.chiSquaredMeasure n := by
      rw [gaussianMeasure_eq_stdGaussian, TauCeti.Probability.stdGaussian_map_norm_sq,
        finrank_euclideanSpace_fin]
    have hpre : {w : Euc n | ‖w‖ ^ 2 - (n : ℝ) ≤ -2 * √((n : ℝ) * t)} =
        (fun w : Euc n ↦ ‖w‖ ^ 2) ⁻¹' {y : ℝ | y - (n : ℝ) ≤ -2 * √((n : ℝ) * t)} := rfl
    rw [hpre, ← map_measureReal_apply (by fun_prop)
      (measurableSet_le (by fun_prop) measurable_const), hlaw]
    refine (chiSquared_lower_tail hn1 ht_pos).trans ?_
    have ht4 : (4 : ℝ) ≤ t := by
      dsimp [t]
      have : (300 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have he4 : (50 : ℝ) ≤ Real.exp 4 := by
      have he1 : (2.7 : ℝ) ≤ Real.exp 1 := le_of_lt (by linarith [Real.exp_one_gt_d9])
      have he2 : (2.7 : ℝ) ^ 2 ≤ Real.exp 2 := by
        have := mul_le_mul he1 he1 (by norm_num) (Real.exp_pos 1).le
        rwa [← sq, ← Real.exp_add, show (1 : ℝ) + 1 = 2 by norm_num] at this
      have he4' : ((2.7 : ℝ) ^ 2) ^ 2 ≤ Real.exp 4 := by
        have := mul_le_mul he2 he2 (by norm_num) (Real.exp_pos 2).le
        rwa [← sq, ← Real.exp_add, show (2 : ℝ) + 2 = 4 by norm_num] at this
      linarith [show (50 : ℝ) ≤ ((2.7 : ℝ) ^ 2) ^ 2 by norm_num]
    calc Real.exp (-t) ≤ Real.exp (-4) := Real.exp_le_exp.2 (by linarith)
      _ = (Real.exp 4)⁻¹ := Real.exp_neg 4
      _ ≤ 1 / 50 := by rw [one_div]; exact inv_anti₀ (by norm_num) he4
  have hunion : A1 ⊆ Ev_1 ∪ B1 := fun w hw ↦ by
    by_cases hb : ‖w‖ ≤ (3 / 4 : ℝ) * √(n : ℝ)
    · exact Or.inr hb
    · exact Or.inl ⟨hw, not_le.1 hb⟩
  have hcomb := (hA1_ge.trans (measureReal_mono hunion)).trans (measureReal_union_le _ _)
  linarith

/-- Gaussian quasi-invariance under unit translation on $\{x : |\langle u, x \rangle| \le 1\}$:
if $\|u\| = 1$ and every $x \in E$ has $|\langle u, x \rangle| \le 1$, then
$\mathrm{Vol}(E + u) \ge e^{-3/2} \mathrm{Vol}(E)$. -/
private theorem gaussianVol_translate_unit_ge {m : ℕ} {u : Euc m} (hu : ‖u‖ = 1)
    {E : Set (Euc m)} (hEm : MeasurableSet E) (hinner : ∀ x ∈ E, |⟪u, x⟫| ≤ 1) :
    Real.exp (-3 / 2) * gaussianVol E ≤ gaussianVol ((· + u) '' E) := by
  have hemb := (Homeomorph.addRight u).measurableEmbedding
  have himg_m : MeasurableSet ((· + u) '' E) := hemb.measurableSet_image.2 hEm
  rw [gaussianVol_eq_measureReal, gaussianVol_eq_measureReal, measureReal_def, measureReal_def,
    gaussianMeasure_eq_stdGaussian, TauCeti.Probability.stdGaussian_eq_withDensity,
    withDensity_apply _ hEm, withDensity_apply _ himg_m]
  have hmp : MeasurePreserving (· + u) (volume : Measure (Euc m)) volume :=
    measurePreserving_add_right volume u
  have hchg : ∫⁻ y in (· + u) '' E,
      ENNReal.ofReal ((2 * π) ^ (-(Fintype.card (Fin m) : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / 2)) =
      ∫⁻ x in E, ENNReal.ofReal ((2 * π) ^ (-(Fintype.card (Fin m) : ℝ) / 2) *
        Real.exp (-‖x + u‖ ^ 2 / 2)) := by
    rw [← lintegral_indicator himg_m, ← hmp.lintegral_comp_emb hemb, ← lintegral_indicator hEm]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ E <;> simp [hx]
  rw [hchg]
  have hpt : ∀ x ∈ E, ENNReal.ofReal (Real.exp (-3 / 2)) *
      ENNReal.ofReal ((2 * π) ^ (-(Fintype.card (Fin m) : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2)) ≤
      ENNReal.ofReal ((2 * π) ^ (-(Fintype.card (Fin m) : ℝ) / 2) *
        Real.exp (-‖x + u‖ ^ 2 / 2)) := by
    intro x hx
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hnorm_sq : ‖x + u‖ ^ 2 ≤ ‖x‖ ^ 2 + 3 := by
      rw [norm_add_sq_real, hu, one_pow, real_inner_comm]
      linarith [(abs_le.1 (hinner x hx)).2]
    have hexp : Real.exp (-3 / 2) * Real.exp (-‖x‖ ^ 2 / 2) ≤ Real.exp (-‖x + u‖ ^ 2 / 2) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    calc Real.exp (-3 / 2) * ((2 * π) ^ (-(Fintype.card (Fin m) : ℝ) / 2) *
            Real.exp (-‖x‖ ^ 2 / 2))
        = (2 * π) ^ (-(Fintype.card (Fin m) : ℝ) / 2) *
            (Real.exp (-3 / 2) * Real.exp (-‖x‖ ^ 2 / 2)) := by ring
      _ ≤ (2 * π) ^ (-(Fintype.card (Fin m) : ℝ) / 2) * Real.exp (-‖x + u‖ ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
  have hlint : ENNReal.ofReal (Real.exp (-3 / 2)) *
      ∫⁻ x in E, ENNReal.ofReal ((2 * π) ^ (-(Fintype.card (Fin m) : ℝ) / 2) *
        Real.exp (-‖x‖ ^ 2 / 2)) ≤
      ∫⁻ x in E, ENNReal.ofReal ((2 * π) ^ (-(Fintype.card (Fin m) : ℝ) / 2) *
        Real.exp (-‖x + u‖ ^ 2 / 2)) := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    exact setLIntegral_mono' hEm hpt
  have hfin : (∫⁻ x in E,
      ENNReal.ofReal ((2 * π) ^ (-(Fintype.card (Fin m) : ℝ) / 2) *
        Real.exp (-‖x + u‖ ^ 2 / 2))) ≠ ⊤ := by
    rw [← hchg, ← withDensity_apply _ himg_m, ← TauCeti.Probability.stdGaussian_eq_withDensity]
    exact measure_ne_top _ _
  have htr := ENNReal.toReal_mono hfin hlint
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at htr

private noncomputable def oneSidedFineSet {n N : ℕ} (r : ℝ) (ω : OneSidedSample n N) :
    Set (Euc (2 * n)) :=
  {x | x ∈ oneSidedUniqueUnion r ω.1 ω.2.1 ∩ thinShell n ∧
    IsFineAction r ω.1 ω.2.1 ω.2.2 x ∧
    ∀ i : Fin N, projControl ω.1 x ∈ nazarovUniqueFlap r ω.2.1 i →
      ω.2.2 i ≠ 0 ∧ |⟪embedAction ω.1 (‖ω.2.2 i‖⁻¹ • ω.2.2 i), x⟫| ≤ 1}

private theorem measurableSet_uncurry_oneSidedFineSet (n N : ℕ) (r : ℝ) :
    MeasurableSet {p : OneSidedSample n N × Euc (2 * n) | p.2 ∈ oneSidedFineSet r p.1} := by
  have hmA : Continuous fun p : OneSidedSample n N × Euc (2 * n) ↦ projAction p.1.1 p.2 :=
    (continuous_projAction_uncurry n).comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have hS := measurableSet_uncurry_oneSidedSet n N r
  have heq : {p : OneSidedSample n N × Euc (2 * n) | p.2 ∈ oneSidedFineSet r p.1} = ⋃ i : Fin N,
      ({p | p.1.2.2 i ≠ 0} ∩
        {p | projControl p.1.1 p.2 ∈ nazarovUniqueFlap r p.1.2.1 i} ∩
        {p | p.2 ∈ thinShell n} ∩
        {p | p.2 ∉ oneSidedSet r p.1} ∩
        {p | (p.1, p.2 + embedAction p.1.1 (‖p.1.2.2 i‖⁻¹ • p.1.2.2 i)) ∈
          {q : OneSidedSample n N × Euc (2 * n) | q.2 ∈ oneSidedSet r q.1}} ∩
        {p | (p.1, p.2 - embedAction p.1.1 (‖p.1.2.2 i‖⁻¹ • p.1.2.2 i)) ∈
          {q : OneSidedSample n N × Euc (2 * n) | q.2 ∈ oneSidedSet r q.1}} ∩
        {p | |⟪‖p.1.2.2 i‖⁻¹ • p.1.2.2 i, projAction p.1.1 p.2⟫| ≤ 1}) := by
    ext p
    simp only [oneSidedFineSet, mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    constructor
    · rintro ⟨⟨_, hxT⟩, ⟨i, hvi, hxi, h0, hp, hm⟩, hbd⟩
      refine ⟨i, ⟨⟨⟨⟨⟨⟨hvi, hxi⟩, hxT⟩, h0⟩, hp⟩, hm⟩, ?_⟩⟩
      rw [← inner_embedAction_eq]
      exact (hbd i hxi).2
    · rintro ⟨i, ⟨⟨⟨⟨⟨⟨hvi, hxi⟩, hxT⟩, h0⟩, hp⟩, hm⟩, hbd⟩⟩
      refine ⟨⟨mem_iUnion.2 ⟨i, hxi⟩, hxT⟩, ⟨i, hvi, hxi, h0, hp, hm⟩, fun j hj ↦ ?_⟩
      have hji : j = i := by
        by_contra hne
        exact Set.disjoint_left.1
          (pairwiseDisjoint_nazarovUniqueFlap r p.1.2.1 (Set.mem_univ i) (Set.mem_univ j)
            (Ne.symm hne)) hxi hj
      subst hji
      rw [inner_embedAction_eq]
      exact ⟨hvi, hbd⟩
  rw [heq]
  refine MeasurableSet.iUnion fun i ↦ ?_
  have hvi_c : Continuous fun p : OneSidedSample n N × Euc (2 * n) ↦ p.1.2.2 i :=
    (continuous_apply i).comp (continuous_snd.comp (continuous_snd.comp continuous_fst))
  have hu_m : Measurable fun p : OneSidedSample n N × Euc (2 * n) ↦
      embedAction p.1.1 (‖p.1.2.2 i‖⁻¹ • p.1.2.2 i) := by
    have hw : Measurable fun p : OneSidedSample n N × Euc (2 * n) ↦
        ‖p.1.2.2 i‖⁻¹ • p.1.2.2 i :=
      ((continuous_norm.comp hvi_c).measurable.inv).smul hvi_c.measurable
    have hemb : Continuous fun q : OrthogonalGroup (2 * n) × Euc n ↦ embedAction q.1 q.2 := by
      let L : Euc n →ₗ[ℝ] Euc (2 * n) :=
        { toFun := fun v ↦ WithLp.toLp 2 fun k : Fin (2 * n) ↦
            if k.1 < n then 0 else v.ofLp ⟨k.1 - n, by omega⟩
          map_add' := fun x y ↦ by ext k; by_cases hk : k.1 < n <;> simp [hk]
          map_smul' := fun c x ↦ by ext k; by_cases hk : k.1 < n <;> simp [hk] }
      exact (continuous_orthAct_uncurry (2 * n)).comp
        (continuous_fst.prodMk (L.continuous_of_finiteDimensional.comp continuous_snd))
    exact hemb.measurable.comp ((continuous_fst.comp continuous_fst).measurable.prodMk hw)
  have hUflap_m := measurableSet_oneSidedSample_mem_uniqueFlap n N r i
  refine (((((((measurableSet_singleton 0).compl.preimage hvi_c.measurable).inter hUflap_m).inter
    ((measurableSet_thinShell n).preimage measurable_snd)).inter hS.compl).inter
    (hS.preimage (measurable_fst.prodMk (measurable_snd.add hu_m)))).inter
    (hS.preimage (measurable_fst.prodMk (measurable_snd.sub hu_m)))).inter ?_
  exact measurableSet_le
    (continuous_abs.measurable.comp
      ((@continuous_inner ℝ (Euc n) _ _ _).measurable.comp
        ((((continuous_norm.comp hvi_c).measurable.inv).smul hvi_c.measurable).prodMk
          hmA.measurable))) measurable_const

private theorem distToConvex_oneSidedSet_ge_fineSet {n N : ℕ} (r : ℝ) (ω : OneSidedSample n N) :
    (1 + 2 * Real.exp (3 / 2))⁻¹ * gaussianVol (oneSidedFineSet r ω) ≤
      distToConvex (oneSidedSet r ω) := by
  let Fine_i : Fin N → Set (Euc (2 * n)) := fun i ↦
    if _ : ω.2.2 i = 0 then ∅ else
      let u := embedAction ω.1 (‖ω.2.2 i‖⁻¹ • ω.2.2 i)
      {x | projControl ω.1 x ∈ nazarovUniqueFlap r ω.2.1 i ∧ x ∈ thinShell n ∧
        x ∉ oneSidedSet r ω ∧ x + u ∈ oneSidedSet r ω ∧ x - u ∈ oneSidedSet r ω ∧
        |⟪u, x⟫| ≤ 1}
  have hFine_eq : oneSidedFineSet r ω = ⋃ i : Fin N, Fine_i i := by
    ext x
    constructor
    · rintro ⟨⟨_, hxT⟩, ⟨i, hvi, hxi, h0, hp, hm⟩, hbd⟩
      refine mem_iUnion.2 ⟨i, ?_⟩
      simp only [Fine_i, hvi, dite_false]
      exact ⟨hxi, hxT, h0, hp, hm, (hbd i hxi).2⟩
    · intro hx
      obtain ⟨i, hxi⟩ := mem_iUnion.1 hx
      by_cases hvi : ω.2.2 i = 0
      · simp [Fine_i, hvi] at hxi
      · simp only [Fine_i, hvi, dite_false, mem_ofPred_eq] at hxi
        refine ⟨⟨mem_iUnion.2 ⟨i, hxi.1⟩, hxi.2.1⟩,
          ⟨i, hvi, hxi.1, hxi.2.2.1, hxi.2.2.2.1, hxi.2.2.2.2.1⟩, fun j hj ↦ ?_⟩
        have hji : j = i := by
          by_contra hne
          exact Set.disjoint_left.1
            (pairwiseDisjoint_nazarovUniqueFlap r ω.2.1 (Set.mem_univ i) (Set.mem_univ j)
              (Ne.symm hne)) hxi.1 hj
        subst hji
        exact ⟨hvi, hxi.2.2.2.2.2⟩
  have hm_i : ∀ i : Fin N, MeasurableSet (Fine_i i) := fun i ↦ by
    dsimp [Fine_i]
    split_ifs with hvi
    · exact MeasurableSet.empty
    · have hmC := (projControl ω.1).continuous_of_finiteDimensional.measurable
      have hS := measurableSet_oneSidedSet r ω
      let u := embedAction ω.1 (‖ω.2.2 i‖⁻¹ • ω.2.2 i)
      exact ((measurableSet_nazarovUniqueFlap r ω.2.1 i).preimage hmC).inter
        ((measurableSet_thinShell n).inter
          (hS.compl.inter
            ((hS.preimage (measurable_add_const u)).inter
              ((hS.preimage (measurable_sub_const u)).inter
                (measurableSet_le
                  (continuous_abs.comp
                    ((@continuous_inner ℝ (Euc (2 * n)) _ _ _).comp
                      ((continuous_const (y := u)).prodMk continuous_id))).measurable
                  (measurable_const (a := (1 : ℝ))))))))
  refine le_distToConvex_iff.2 fun L hL ↦ ?_
  obtain ⟨M, hMm, hsubM, hvolM⟩ := exists_measurable_superset_symmDiff (oneSidedSet r ω) L
  rw [← hvolM]
  have hdisj_U : (univ : Set (Fin N)).PairwiseDisjoint
      fun i ↦ projControl ω.1 ⁻¹' nazarovUniqueFlap r ω.2.1 i :=
    fun i hi j hj hij ↦ Set.disjoint_left.2 fun x h1 h2 ↦
      Set.disjoint_left.1 (pairwiseDisjoint_nazarovUniqueFlap r ω.2.1 hi hj hij) h1 h2
  have hbound_i : ∀ i : Fin N, gaussianVol (Fine_i i) ≤
      gaussianVol (M ∩ (projControl ω.1 ⁻¹' nazarovUniqueFlap r ω.2.1 i)) +
        Real.exp (3 / 2) *
          gaussianVol (M ∩ (projControl ω.1 ⁻¹' nazarovUniqueFlap r ω.2.1 i)) +
        Real.exp (3 / 2) *
          gaussianVol (M ∩ (projControl ω.1 ⁻¹' nazarovUniqueFlap r ω.2.1 i)) := by
    intro i
    by_cases hvi : ω.2.2 i = 0
    · simp only [Fine_i, hvi, dite_true, gaussianVol_eq_measureReal, measureReal_empty]
      positivity
    set u := embedAction ω.1 (‖ω.2.2 i‖⁻¹ • ω.2.2 i)
    have hu : ‖u‖ = 1 := by simp [u, norm_smul, norm_ne_zero_iff.2 hvi]
    have hmem_Fine : ∀ {x : Euc (2 * n)}, x ∈ Fine_i i →
        projControl ω.1 x ∈ nazarovUniqueFlap r ω.2.1 i ∧ x ∈ thinShell n ∧
          x ∉ oneSidedSet r ω ∧ x + u ∈ oneSidedSet r ω ∧ x - u ∈ oneSidedSet r ω ∧
          |⟪u, x⟫| ≤ 1 := fun hx1 ↦ by
      simpa [Fine_i, hvi, u] using hx1
    let E0 := Fine_i i ∩ M
    let Eplus := Fine_i i ∩ ((· + u) ⁻¹' M)
    let Eminus := Fine_i i ∩ ((· + (-u)) ⁻¹' M)
    have hcov : Fine_i i ⊆ E0 ∪ Eplus ∪ Eminus := by
      intro x hx
      have hx' := hmem_Fine hx
      by_cases hxL : x ∈ L
      · left; left
        exact ⟨hx, hsubM (Or.inr ⟨hxL, hx'.2.2.1⟩)⟩
      · by_cases hxpL : x + u ∈ L
        · by_cases hxmL : x - u ∈ L
          · exfalso
            have hmid : (1 / 2 : ℝ) • (x + u) + (1 / 2 : ℝ) • (x - u) = x := by
              ext k; simp; ring
            exact hxL (hmid ▸ hL hxpL hxmL (by norm_num) (by norm_num) (by norm_num))
          · right
            refine ⟨hx, hsubM (Or.inl ⟨?_, ?_⟩)⟩
            · simpa [sub_eq_add_neg] using hx'.2.2.2.2.1
            · simpa [sub_eq_add_neg] using hxmL
        · left; right
          exact ⟨hx, hsubM (Or.inl ⟨hx'.2.2.2.1, hxpL⟩)⟩
    have hmEplus : MeasurableSet Eplus :=
      (hm_i i).inter (hMm.preimage (measurable_id.add_const u))
    have hmEminus : MeasurableSet Eminus :=
      (hm_i i).inter (hMm.preimage (measurable_id.add_const (-u)))
    have hsub0 : E0 ⊆ M ∩ (projControl ω.1 ⁻¹' nazarovUniqueFlap r ω.2.1 i) :=
      fun x ⟨hx1, hxM⟩ ↦ ⟨hxM, (hmem_Fine hx1).1⟩
    have himg_plus : (· + u) '' Eplus ⊆
        M ∩ (projControl ω.1 ⁻¹' nazarovUniqueFlap r ω.2.1 i) := by
      rintro _ ⟨x, ⟨hx1, hxM⟩, rfl⟩
      have hxU : projControl ω.1 x ∈ nazarovUniqueFlap r ω.2.1 i := (hmem_Fine hx1).1
      exact ⟨hxM, by simpa [u] using hxU⟩
    have himg_minus : (· + (-u)) '' Eminus ⊆
        M ∩ (projControl ω.1 ⁻¹' nazarovUniqueFlap r ω.2.1 i) := by
      rintro _ ⟨x, ⟨hx1, hxM⟩, rfl⟩
      have hxU : projControl ω.1 x ∈ nazarovUniqueFlap r ω.2.1 i := (hmem_Fine hx1).1
      exact ⟨hxM, by simpa [u] using hxU⟩
    have htr_plus := gaussianVol_translate_unit_ge hu hmEplus fun x ⟨hx1, _⟩ ↦
      (hmem_Fine hx1).2.2.2.2.2
    have htr_minus := gaussianVol_translate_unit_ge (u := -u) (by simp [hu]) hmEminus
      fun x ⟨hx1, _⟩ ↦ by
        rw [inner_neg_left, abs_neg]
        exact (hmem_Fine hx1).2.2.2.2.2
    have hvp : gaussianVol Eplus ≤ Real.exp (3 / 2) *
        gaussianVol (M ∩ (projControl ω.1 ⁻¹' nazarovUniqueFlap r ω.2.1 i)) := by
      have := mul_le_mul_of_nonneg_left (htr_plus.trans (gaussianVol_mono himg_plus))
        (Real.exp_pos (3 / 2)).le
      rwa [← mul_assoc, ← Real.exp_add, show (3 / 2 : ℝ) + (-3 / 2) = 0 by ring, Real.exp_zero,
        one_mul] at this
    have hvm : gaussianVol Eminus ≤ Real.exp (3 / 2) *
        gaussianVol (M ∩ (projControl ω.1 ⁻¹' nazarovUniqueFlap r ω.2.1 i)) := by
      have := mul_le_mul_of_nonneg_left (htr_minus.trans (gaussianVol_mono himg_minus))
        (Real.exp_pos (3 / 2)).le
      rwa [← mul_assoc, ← Real.exp_add, show (3 / 2 : ℝ) + (-3 / 2) = 0 by ring, Real.exp_zero,
        one_mul] at this
    have hunion_vol : gaussianVol (E0 ∪ Eplus ∪ Eminus) ≤
        gaussianVol E0 + gaussianVol Eplus + gaussianVol Eminus := by
      simp only [gaussianVol_eq_measureReal]
      linarith [measureReal_union_le (μ := gaussianMeasure (2 * n)) (E0 ∪ Eplus) Eminus,
        measureReal_union_le (μ := gaussianMeasure (2 * n)) E0 Eplus]
    calc gaussianVol (Fine_i i)
        ≤ gaussianVol (E0 ∪ Eplus ∪ Eminus) := gaussianVol_mono hcov
      _ ≤ _ := by linarith [gaussianVol_mono hsub0]
  have hsum_Fine : gaussianVol (oneSidedFineSet r ω) ≤ ∑ i : Fin N, gaussianVol (Fine_i i) := by
    rw [hFine_eq]
    have heq : (⋃ i : Fin N, Fine_i i) = ⋃ i ∈ (Finset.univ : Finset (Fin N)), Fine_i i := by simp
    rw [heq]
    exact measureReal_biUnion_finset_le _ _
  have hsum_M : ∑ i : Fin N,
      gaussianVol (M ∩ (projControl ω.1 ⁻¹' nazarovUniqueFlap r ω.2.1 i)) ≤ gaussianVol M := by
    have hdisj_M : (univ : Set (Fin N)).PairwiseDisjoint
        fun i ↦ M ∩ (projControl ω.1 ⁻¹' nazarovUniqueFlap r ω.2.1 i) :=
      fun i hi j hj hij ↦ Disjoint.mono inf_le_right inf_le_right (hdisj_U hi hj hij)
    have hm_Mi : ∀ i ∈ (Finset.univ : Finset (Fin N)),
        MeasurableSet (M ∩ (projControl ω.1 ⁻¹' nazarovUniqueFlap r ω.2.1 i)) := fun i _ ↦
      hMm.inter ((measurableSet_nazarovUniqueFlap r ω.2.1 i).preimage
        (projControl ω.1).continuous_of_finiteDimensional.measurable)
    simp only [gaussianVol_eq_measureReal]
    rw [← measureReal_biUnion_finset (by simpa using hdisj_M) hm_Mi]
    exact measureReal_mono fun x hx ↦ by
      obtain ⟨i, _, hxi⟩ := mem_iUnion₂.1 hx
      exact hxi.1
  have htot : gaussianVol (oneSidedFineSet r ω) ≤ (1 + 2 * Real.exp (3 / 2)) * gaussianVol M := by
    calc gaussianVol (oneSidedFineSet r ω)
        ≤ ∑ i : Fin N, gaussianVol (Fine_i i) := hsum_Fine
      _ ≤ ∑ i : Fin N, (1 + 2 * Real.exp (3 / 2)) *
            gaussianVol (M ∩ (projControl ω.1 ⁻¹' nazarovUniqueFlap r ω.2.1 i)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          linarith [hbound_i i]
      _ = (1 + 2 * Real.exp (3 / 2)) *
            ∑ i : Fin N, gaussianVol (M ∩ (projControl ω.1 ⁻¹' nazarovUniqueFlap r ω.2.1 i)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (1 + 2 * Real.exp (3 / 2)) * gaussianVol M :=
          mul_le_mul_of_nonneg_left hsum_M (by positivity)
  exact (inv_mul_le_iff₀ (by positivity)).2 htot

private theorem mem_oneSidedFineSet_of {n N : ℕ} {r : ℝ} {U : OrthogonalGroup (2 * n)}
    {g v : Fin N → Euc n} {x : Euc (2 * n)}
    (hx : x ∈ oneSidedUniqueUnion r U g ∩ thinShell n)
    (h1 : IsFineAction r U g v x)
    (h2 : ∀ i : Fin N, projControl U x ∈ nazarovUniqueFlap r g i →
      v i ≠ 0 ∧ |⟪embedAction U (‖v i‖⁻¹ • v i), x⟫| ≤ 1) :
    x ∈ oneSidedFineSet r (U, g, v) :=
  ⟨hx, h1, h2⟩

attribute [irreducible] oneSidedFineSet

/-- **Lemma 13 (`lem:p-enough`, `one-sided-adaptive-2.tex:248-250`)**:
if $n \ge 300$ and $p := \mathbb{E}_{\omega \sim \mathcal{D}_{\mathrm{no}}}[\mathrm{Vol}(U(\omega)
\cap \mathrm{ThinShell})] \ge p_0 > 0$, then with probability $\Omega(p_0)$ over
$\omega \sim \mathcal{D}_{\mathrm{no}}$, the set `oneSidedSet r ω` has distance $\Omega(p_0)$ to
convexity (`distToConvex ≥ c * p₀`). -/
theorem oneSided_lem_p_enough {n N : ℕ} (hn : 300 ≤ n) {r p₀ : ℝ} (hp₀ : 0 < p₀)
    (hp : p₀ ≤ ∫ ω : OneSidedSample n N,
      gaussianVol (oneSidedUniqueUnion r ω.1 ω.2.1 ∩ thinShell n) ∂oneSidedMeasure n N) :
    let c_prob := (3 / 400 : ℝ) * p₀
    let c_dist := (3 / 400 : ℝ) * (1 + 2 * Real.exp (3 / 2))⁻¹ * p₀
    c_prob ≤ (oneSidedMeasure n N).real
      {ω | c_dist ≤ distToConvex (oneSidedSet r ω)} := by
  intro c_prob c_dist
  have hUncFine_m := measurableSet_uncurry_oneSidedFineSet n N r
  have hm_vol_Fine : Measurable fun ω : OneSidedSample n N ↦ gaussianVol (oneSidedFineSet r ω) :=
    ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left hUncFine_m)
  have hint_Fine : Integrable (fun ω ↦ gaussianVol (oneSidedFineSet r ω)) (oneSidedMeasure n N) :=
    Integrable.of_bound hm_vol_Fine.aestronglyMeasurable 1 (ae_of_all _ fun _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (gaussianVol_nonneg _)]; exact gaussianVol_le_one _)
  have hexp_Fine : (3 / 100 : ℝ) * p₀ ≤
      ∫ ω, gaussianVol (oneSidedFineSet r ω) ∂oneSidedMeasure n N := by
    have hstage : ∀ (U : OrthogonalGroup (2 * n)) (g : Fin N → Euc n),
        (3 / 100 : ℝ) * gaussianVol (oneSidedUniqueUnion r U g ∩ thinShell n) ≤
          ∫ v, gaussianVol (oneSidedFineSet r (U, g, v)) ∂nazarovDraw n N := by
      intro U g
      have hslice_m : MeasurableSet {q : (Fin N → Euc n) × Euc (2 * n) |
          q.2 ∈ oneSidedFineSet r (U, g, q.1)} := by
        change MeasurableSet ((fun q : (Fin N → Euc n) × Euc (2 * n) ↦ ((U, g, q.1), q.2)) ⁻¹'
          {p : OneSidedSample n N × Euc (2 * n) | p.2 ∈ oneSidedFineSet r p.1})
        exact hUncFine_m.preimage
          ((measurable_const.prodMk (measurable_const.prodMk measurable_fst)).prodMk
          measurable_snd)
      let S_slice : Set ((Fin N → Euc n) × Euc (2 * n)) :=
        {q | q.2 ∈ oneSidedFineSet r (U, g, q.1)}
      have hslice_int : Integrable (S_slice.indicator (1 : (Fin N → Euc n) × Euc (2 * n) → ℝ))
          ((nazarovDraw n N).prod (gaussianMeasure (2 * n))) :=
        (integrable_const (1 : ℝ)).indicator hslice_m
      have hfub : ∫ v, gaussianVol (oneSidedFineSet r (U, g, v)) ∂nazarovDraw n N =
          ∫ x, (nazarovDraw n N).real {v | x ∈ oneSidedFineSet r (U, g, v)}
            ∂gaussianMeasure (2 * n) := by
        have hL : ∀ v : Fin N → Euc n,
            gaussianVol (oneSidedFineSet r (U, g, v)) =
              ∫ x, S_slice.indicator 1 (v, x) ∂gaussianMeasure (2 * n) := fun v ↦ by
          have hm1 : MeasurableSet (oneSidedFineSet r (U, g, v)) :=
            hslice_m.preimage (measurable_const.prodMk measurable_id)
          have hind1 : (fun x : Euc (2 * n) ↦
                S_slice.indicator (1 : (Fin N → Euc n) × Euc (2 * n) → ℝ) (v, x)) =
              (oneSidedFineSet r (U, g, v)).indicator (1 : Euc (2 * n) → ℝ) :=
            funext fun x ↦ by by_cases hx : x ∈ oneSidedFineSet r (U, g, v) <;> simp [S_slice, hx]
          rw [hind1, integral_indicator_one hm1, gaussianVol_eq_measureReal]
        have hR : ∀ x : Euc (2 * n),
            (nazarovDraw n N).real {v | x ∈ oneSidedFineSet r (U, g, v)} =
              ∫ v, S_slice.indicator 1 (v, x) ∂nazarovDraw n N := fun x ↦ by
          have hm2 : MeasurableSet {v : Fin N → Euc n | x ∈ oneSidedFineSet r (U, g, v)} :=
            hslice_m.preimage (measurable_id.prodMk measurable_const)
          have hind2 : (fun v : Fin N → Euc n ↦
                S_slice.indicator (1 : (Fin N → Euc n) × Euc (2 * n) → ℝ) (v, x)) =
              {v | x ∈ oneSidedFineSet r (U, g, v)}.indicator (1 : (Fin N → Euc n) → ℝ) :=
            funext fun v ↦ by by_cases hv : x ∈ oneSidedFineSet r (U, g, v) <;> simp [S_slice, hv]
          rw [hind2, integral_indicator_one hm2]
        simp_rw [hL, hR]
        rw [← integral_prod _ hslice_int, integral_prod_symm _ hslice_int]
      rw [hfub]
      let S_UG := oneSidedUniqueUnion r U g ∩ thinShell n
      have hSUG_m : MeasurableSet S_UG :=
        ((measurableSet_nazarovUniqueUnion r g).preimage
          (projControl U).continuous_of_finiteDimensional.measurable).inter
          (measurableSet_thinShell n)
      have hprob_int : Integrable
          (fun x : Euc (2 * n) ↦ (nazarovDraw n N).real {v | x ∈ oneSidedFineSet r (U, g, v)})
          (gaussianMeasure (2 * n)) := by
        have heq_r : (fun x : Euc (2 * n) ↦
              (nazarovDraw n N).real {v | x ∈ oneSidedFineSet r (U, g, v)}) =
            fun x ↦ ∫ v, S_slice.indicator 1 (v, x) ∂nazarovDraw n N := funext fun x ↦ by
          have hm2 : MeasurableSet {v : Fin N → Euc n | x ∈ oneSidedFineSet r (U, g, v)} :=
            hslice_m.preimage (measurable_id.prodMk measurable_const)
          have hind2 : (fun v : Fin N → Euc n ↦
                S_slice.indicator (1 : (Fin N → Euc n) × Euc (2 * n) → ℝ) (v, x)) =
              {v | x ∈ oneSidedFineSet r (U, g, v)}.indicator (1 : (Fin N → Euc n) → ℝ) :=
            funext fun v ↦ by by_cases hv : x ∈ oneSidedFineSet r (U, g, v) <;> simp [S_slice, hv]
          rw [hind2, integral_indicator_one hm2]
        rw [heq_r]
        exact hslice_int.integral_prod_right
      have hmono := integral_mono ((integrable_const (3 / 100 : ℝ)).indicator hSUG_m)
        hprob_int fun x ↦ by
          by_cases hx : x ∈ S_UG
          · rw [indicator_of_mem hx]
            have hclaim := oneSided_claim_fine hn hx
            exact hclaim.trans
              (measureReal_mono fun v hv ↦ mem_oneSidedFineSet_of hx hv.1 hv.2)
          · rw [indicator_of_notMem hx]
            exact measureReal_nonneg
      have heq : S_UG.indicator (fun _ ↦ (3 / 100 : ℝ)) =
          fun x ↦ (3 / 100 : ℝ) * S_UG.indicator 1 x :=
        funext fun x ↦ by by_cases hx : x ∈ S_UG <;> simp [hx]
      rwa [heq, integral_const_mul, integral_indicator_one hSUG_m] at hmono
    let μ1 := haarOrthogonal (2 * n)
    let μ2 := nazarovDraw n N
    have hUncU := measurableSet_uncurry_oneSidedUniqueUnion_inter_thinShell n N r
    have hint_U : Integrable (fun ω : OneSidedSample n N ↦
        gaussianVol (oneSidedUniqueUnion r ω.1 ω.2.1 ∩ thinShell n)) (oneSidedMeasure n N) :=
      Integrable.of_bound
        (ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left hUncU)).aestronglyMeasurable
        1 (ae_of_all _ fun _ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (gaussianVol_nonneg _)]; exact gaussianVol_le_one _)
    calc (3 / 100 : ℝ) * p₀
        ≤ (3 / 100 : ℝ) * ∫ ω, gaussianVol (oneSidedUniqueUnion r ω.1 ω.2.1 ∩ thinShell n)
            ∂oneSidedMeasure n N := mul_le_mul_of_nonneg_left hp (by norm_num)
      _ = ∫ U, ∫ gv : (Fin N → Euc n) × (Fin N → Euc n),
            (3 / 100 : ℝ) * gaussianVol (oneSidedUniqueUnion r U gv.1 ∩ thinShell n)
            ∂(μ2.prod μ2) ∂μ1 := by
          rw [← integral_const_mul, oneSidedMeasure, integral_prod _ (hint_U.const_mul _)]
      _ ≤ ∫ ω, gaussianVol (oneSidedFineSet r ω) ∂oneSidedMeasure n N := by
          rw [oneSidedMeasure, integral_prod _ hint_Fine]
          refine integral_mono_ae (hint_U.const_mul _).integral_prod_left
            hint_Fine.integral_prod_left (ae_of_all _ fun U ↦ ?_)
          have hgv1 : Integrable (fun gv : (Fin N → Euc n) × (Fin N → Euc n) ↦
              (3 / 100 : ℝ) * gaussianVol (oneSidedUniqueUnion r U gv.1 ∩ thinShell n))
              (μ2.prod μ2) := by
            refine Integrable.of_bound ?_ 1 (ae_of_all _ fun _ ↦ ?_)
            · exact ((ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left
                (hUncU.preimage ((measurable_const.prodMk measurable_fst).prodMk
                  measurable_snd)))).const_mul _).aestronglyMeasurable
            · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num) (gaussianVol_nonneg _))]
              exact (mul_le_mul_of_nonneg_right (by norm_num : (3 / 100 : ℝ) ≤ 1)
                (gaussianVol_nonneg _)).trans (by simpa using gaussianVol_le_one _)
          have hgv2 : Integrable (fun gv : (Fin N → Euc n) × (Fin N → Euc n) ↦
              gaussianVol (oneSidedFineSet r (U, gv))) (μ2.prod μ2) :=
            Integrable.of_bound
              (hm_vol_Fine.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
              1 (ae_of_all _ fun _ ↦ by
                rw [Real.norm_eq_abs, abs_of_nonneg (gaussianVol_nonneg _)]
                exact gaussianVol_le_one _)
          dsimp only [μ2] at hgv1 hgv2 ⊢
          rw [integral_prod _ hgv1, integral_prod _ hgv2]
          refine integral_mono_ae hgv1.integral_prod_left hgv2.integral_prod_left
            (ae_of_all _ fun g ↦ ?_)
          simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
          exact hstage U g
  let Hi : Set (OneSidedSample n N) := {ω | (3 / 400 : ℝ) * p₀ ≤ gaussianVol (oneSidedFineSet r ω)}
  have hHim : MeasurableSet Hi := measurableSet_le measurable_const hm_vol_Fine
  have hrev_markov : (3 / 400 : ℝ) * p₀ ≤ (oneSidedMeasure n N).real Hi := by
    have hpt : ∀ ω : OneSidedSample n N,
        gaussianVol (oneSidedFineSet r ω) ≤
          (3 / 400 : ℝ) * p₀ + Hi.indicator (fun _ ↦ (1 : ℝ)) ω := fun ω ↦ by
      by_cases hω : ω ∈ Hi
      · rw [indicator_of_mem hω]
        linarith [gaussianVol_le_one (oneSidedFineSet r ω), hp₀]
      · rw [indicator_of_notMem hω]
        have : gaussianVol (oneSidedFineSet r ω) < (3 / 400 : ℝ) * p₀ := not_le.1 hω
        linarith
    have hmono := integral_mono (g := fun ω ↦ (3 / 400 : ℝ) * p₀ + Hi.indicator (fun _ ↦ (1 : ℝ)) ω)
      hint_Fine ((integrable_const _).add ((integrable_const (1 : ℝ)).indicator hHim)) hpt
    have hind1 : Hi.indicator (fun _ : OneSidedSample n N ↦ (1 : ℝ)) = Hi.indicator 1 := rfl
    rw [integral_add (integrable_const _) ((integrable_const (1 : ℝ)).indicator hHim),
      integral_const, probReal_univ, smul_eq_mul, one_mul, hind1,
      integral_indicator_one hHim] at hmono
    linarith
  have hsub_dist : Hi ⊆ {ω | c_dist ≤ distToConvex (oneSidedSet r ω)} := fun ω hω ↦ by
    have hd := distToConvex_oneSidedSet_ge_fineSet r ω
    change (3 / 400 : ℝ) * p₀ ≤ gaussianVol (oneSidedFineSet r ω) at hω
    have := mul_le_mul_of_nonneg_left hω (show 0 ≤ (1 + 2 * Real.exp (3 / 2))⁻¹ by positivity)
    calc c_dist = (1 + 2 * Real.exp (3 / 2))⁻¹ * ((3 / 400 : ℝ) * p₀) := by dsimp [c_dist]; ring
      _ ≤ (1 + 2 * Real.exp (3 / 2))⁻¹ * gaussianVol (oneSidedFineSet r ω) := this
      _ ≤ distToConvex (oneSidedSet r ω) := hd
  exact hrev_markov.trans (measureReal_mono hsub_dist)

/-! ### Lemma 12 (`lem:distance`) -/

/-- **Lemma 12 (`lem:distance`, `one-sided-adaptive-2.tex:239-241`)**:
there exist absolute constants $c_{\mathrm{prob}}, \varepsilon_0 > 0$ and $n_0 \in \mathbb{N}$ such
that for all $n \ge n_0$, with probability at least $c_{\mathrm{prob}}$ over
$\omega \sim \mathcal{D}_{\mathrm{no}}$, `oneSidedSet` has Gaussian distance at least
$\varepsilon_0$ to convexity. -/
theorem oneSided_lem_distance :
    ∃ c_prob ε₀ : ℝ, 0 < c_prob ∧ 0 < ε₀ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      c_prob ≤ (oneSidedMeasure n (nazarovDefaultN n)).real
        {ω | ε₀ ≤ distToConvex (oneSidedSet (oneSidedRadius n (nazarovDefaultN n)) ω)} := by
  -- Constant `p₀ > 0` lower-bounding `E[Vol(U ∩ ThinShell)]`
  set c_shell : ℝ := Real.exp (-20) / (144 * 10368)
  set c_naz : ℝ := (3 / 8 : ℝ) * Real.exp (-2000) * (1 / 4) * Real.exp (-2)
  set p₀ : ℝ := c_shell ^ 2 * c_naz
  have hp₀_pos : 0 < p₀ := by positivity
  refine ⟨(3 / 400 : ℝ) * p₀, (3 / 400 : ℝ) * (1 + 2 * Real.exp (3 / 2))⁻¹ * p₀,
    by positivity, by positivity, 90000, fun n hn ↦ ?_⟩
  set N := nazarovDefaultN n
  set r := oneSidedRadius n N
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have hsn_ge300 : (300 : ℝ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hn_pos.le]
    have : (90000 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hceil_lb : (2 : ℝ) ^ √(n : ℝ) ≤ (N : ℝ) := Nat.le_ceil _
  have h2_ge72 : (72 : ℝ) ≤ (2 : ℝ) ^ √(n : ℝ) := by
    have h7 : (7 : ℝ) ≤ √(n : ℝ) := by linarith
    calc (72 : ℝ) ≤ (2 : ℝ) ^ (7 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ √(n : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h7
  have hN2 : 2 ≤ N := by
    have : (72 : ℝ) ≤ N := h2_ge72.trans hceil_lb
    exact_mod_cast (by linarith : (2 : ℝ) ≤ N)
  obtain ⟨hc1_lb, hc1_ub⟩ := oneSidedC1_bounds hN2
  have hc1_le1 : oneSidedC1 N ≤ 1 := by
    have : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp two_pos]
      linarith [Real.add_one_le_exp (1 : ℝ), Real.exp_one_gt_d9]
    linarith
  -- Apply `oneSided_lem_p_enough` once we prove `p₀ ≤ ∫ ω, gaussianVol (oneSidedUniqueUnion ... ∩
  -- thinShell n)`
  refine oneSided_lem_p_enough (by omega) hp₀_pos ?_
  -- For EVERY fixed `U ∈ O(2n)`, in rotated coordinates `(z_C, z_A) ~ N(0, I_n) × N(0, I_n)`,
  -- `{z_C : n - √n ≤ ‖z_C‖^2 ≤ n} × {z_A : n - 4 √n ≤ ‖z_A‖^2 ≤ n - 3 √n} ⊆ ThinShell`!
  let SC : Set (Euc n) := {w | (n : ℝ) - √(n : ℝ) ≤ ‖w‖ ^ 2 ∧ ‖w‖ ^ 2 ≤ (n : ℝ)}
  let SA : Set (Euc n) := {w | (n : ℝ) - 4 * √(n : ℝ) ≤ ‖w‖ ^ 2 ∧ ‖w‖ ^ 2 ≤ (n : ℝ) - 3 * √(n : ℝ)}
  have hSCm : MeasurableSet SC :=
    (measurableSet_le measurable_const (measurable_norm.pow_const 2)).inter
      (measurableSet_le (measurable_norm.pow_const 2) measurable_const)
  have hSAm : MeasurableSet SA :=
    (measurableSet_le measurable_const (measurable_norm.pow_const 2)).inter
      (measurableSet_le (measurable_norm.pow_const 2) measurable_const)
  have hSC_prob : c_shell ≤ (gaussianMeasure n).real SC := by
    have hlaw : (gaussianMeasure n).map (fun w : Euc n ↦ ‖w‖ ^ 2) =
        TauCeti.Probability.chiSquaredMeasure n := by
      rw [gaussianMeasure_eq_stdGaussian, TauCeti.Probability.stdGaussian_map_norm_sq,
        finrank_euclideanSpace_fin]
    have hpre : SC = (fun w : Euc n ↦ ‖w‖ ^ 2) ⁻¹' Icc ((n : ℝ) - √(n : ℝ)) (n : ℝ) := rfl
    rw [hpre, ← map_measureReal_apply (by fun_prop) measurableSet_Icc, hlaw]
    have h := chiSquared_subinterval_prob_ge (by omega : 100 ≤ n)
      (by linarith : (n : ℝ) - √(n : ℝ) ≤ (n : ℝ))
      (by linarith : (n : ℝ) - 4 * √(n : ℝ) ≤ (n : ℝ) - √(n : ℝ)) le_rfl
    have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn_pos
    simpa [c_shell, sub_sub_cancel, div_self hsn_pos.ne'] using h
  have hSA_prob : c_shell ≤ (gaussianMeasure n).real SA := by
    have hlaw : (gaussianMeasure n).map (fun w : Euc n ↦ ‖w‖ ^ 2) =
        TauCeti.Probability.chiSquaredMeasure n := by
      rw [gaussianMeasure_eq_stdGaussian, TauCeti.Probability.stdGaussian_map_norm_sq,
        finrank_euclideanSpace_fin]
    have hpre : SA = (fun w : Euc n ↦ ‖w‖ ^ 2) ⁻¹'
        Icc ((n : ℝ) - 4 * √(n : ℝ)) ((n : ℝ) - 3 * √(n : ℝ)) := rfl
    rw [hpre, ← map_measureReal_apply (by fun_prop) measurableSet_Icc, hlaw]
    have h := chiSquared_subinterval_prob_ge (by omega : 100 ≤ n)
      (by linarith : (n : ℝ) - 4 * √(n : ℝ) ≤ (n : ℝ) - 3 * √(n : ℝ)) le_rfl
      (by linarith : (n : ℝ) - 3 * √(n : ℝ) ≤ (n : ℝ))
    have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn_pos
    have hdiff : ((n : ℝ) - 3 * √(n : ℝ)) - ((n : ℝ) - 4 * √(n : ℝ)) = √(n : ℝ) := by ring
    simpa [c_shell, hdiff, div_self hsn_pos.ne'] using h
  have hprod_in_thinShell : ∀ U : OrthogonalGroup (2 * n), ∀ x : Euc (2 * n),
      projControl U x ∈ SC → projAction U x ∈ SA → x ∈ thinShell n := by
    intro U x hxC hxA
    have hsq := norm_sq_eq_projControl_add_projAction U x
    have h2 : √(2 * (n : ℝ)) = √2 * √(n : ℝ) := Real.sqrt_mul two_pos.le _
    have hsq2_lb : (7 / 5 : ℝ) ≤ √2 := by rw [Real.le_sqrt (by norm_num) two_pos.le]; norm_num
    have hsq2_ub : √2 ≤ (29 / 20 : ℝ) := by rw [Real.sqrt_le_iff]; norm_num
    have hsn2 : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    refine ⟨?_, ?_⟩
    · refine (sq_le_sq₀ (by nlinarith) (norm_nonneg x)).1 ?_
      have h1 : (√(2 * (n : ℝ)) - 2) ^ 2 = 2 * (n : ℝ) - 4 * √2 * √(n : ℝ) + 4 := by
        rw [sub_sq, Real.sq_sqrt (by positivity), h2]; ring
      rw [h1, hsq]
      nlinarith [hxC.1, hxA.1]
    · refine (sq_le_sq₀ (norm_nonneg x) (by nlinarith)).1 ?_
      have h1 : (√(2 * (n : ℝ)) - 1) ^ 2 = 2 * (n : ℝ) - 2 * √2 * √(n : ℝ) + 1 := by
        rw [sub_sq, Real.sq_sqrt (by positivity), h2]; ring
      rw [h1, hsq]
      nlinarith [hxC.2, hxA.2]
  -- For fixed `U` and `g`, `gaussianVol (oneSidedUniqueUnion r U g ∩ thinShell n) ≥ gaussianVol (SC
  -- ∩ U_g) * c_shell`
  have hfixed_Ug : ∀ (U : OrthogonalGroup (2 * n)) (g : Fin N → Euc n),
      c_shell * (gaussianMeasure n).real (SC ∩ nazarovUniqueUnion r g) ≤
        gaussianVol (oneSidedUniqueUnion r U g ∩ thinShell n) := by
    intro U g
    have hsub : (fun x ↦ (projControl U x, projAction U x)) ⁻¹'
        ((SC ∩ nazarovUniqueUnion r g) ×ˢ SA) ⊆ oneSidedUniqueUnion r U g ∩ thinShell n :=
      fun x ⟨⟨hxSC, hxU⟩, hxSA⟩ ↦ ⟨hxU, hprod_in_thinShell U x hxSC hxSA⟩
    refine le_trans ?_ (gaussianVol_mono hsub)
    have hmp := measurePreserving_projControl_prod_projAction U
    rw [gaussianVol_eq_measureReal,
      hmp.measureReal_preimage
        ((hSCm.inter (measurableSet_nazarovUniqueUnion r g)).prod hSAm).nullMeasurableSet,
      measureReal_prod_prod, mul_comm]
    exact mul_le_mul_of_nonneg_left hSA_prob measureReal_nonneg
  -- Expectation over `g ~ nazarovDraw n N` of `(gaussianMeasure n).real (SC ∩ U_g)` is `≥ c_shell *
  -- c_naz`
  have hexp_g : c_shell * c_naz ≤
      ∫ g, (gaussianMeasure n).real (SC ∩ nazarovUniqueUnion r g) ∂nazarovDraw n N := by
    have hUnc : MeasurableSet {p : (Fin N → Euc n) × Euc n |
        p.2 ∈ SC ∩ nazarovUniqueUnion r p.1} :=
      (hSCm.preimage measurable_snd).inter (measurableSet_uncurry_nazarovUniqueUnion n N r)
    rw [show (fun g ↦ (gaussianMeasure n).real (SC ∩ nazarovUniqueUnion r g)) =
      fun g ↦ gaussianVol (SC ∩ nazarovUniqueUnion r g) from rfl,
      integral_gaussianVol_eq hUnc]
    have h2_inv_le : (2 : ℝ) ^ (-√(n : ℝ)) ≤ oneSidedC1 N := by
      have : (2 : ℝ) ^ (-√(n : ℝ)) ≤ 1 / 4 := by
        rw [Real.rpow_neg two_pos.le, one_div]
        exact inv_anti₀ (by norm_num) (by linarith [h2_ge72])
      linarith
    have hceil_ub : (N : ℝ) ≤ 2 * (2 : ℝ) ^ √(n : ℝ) := by
      have hlt : (N : ℝ) ≤ (2 : ℝ) ^ √(n : ℝ) + 1 := by
        dsimp [N]; rw [nazarovDefaultN_eq_ceil]
        exact (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ √(n : ℝ))).le
      linarith [h2_ge72]
    have h72_c1 : 72 * oneSidedC1 N ≤ (N : ℝ) := by linarith [h2_ge72.trans hceil_lb]
    have hmono := integral_mono ((integrable_const c_naz).indicator hSCm)
      (integrable_prob_of_uncurry hUnc) fun x ↦ by
        by_cases hx : x ∈ SC
        · rw [indicator_of_mem hx]
          have hprob_eq : {g : Fin N → Euc n | x ∈ SC ∩ nazarovUniqueUnion r g} =
              {g | x ∈ nazarovUniqueUnion r g} := by ext g; simp [hx]
          rw [hprob_eq]
          have hlb := prob_mem_nazarovUniqueUnion_lb_on_shell hn (by linarith) h2_inv_le hceil_ub
            h72_c1 (by linarith [hx.1]) hx.2
          have hexp_le : Real.exp (-2) ≤ Real.exp (-2 * oneSidedC1 N) :=
            Real.exp_le_exp.2 (by linarith)
          calc c_naz = (3 / 8 : ℝ) * Real.exp (-2000) * (1 / 4) * Real.exp (-2) := rfl
            _ ≤ (3 / 8 : ℝ) * Real.exp (-2000) * oneSidedC1 N * Real.exp (-2 * oneSidedC1 N) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hc1_lb (by positivity)) hexp_le
                  (Real.exp_pos _).le (by positivity)
            _ ≤ _ := hlb
        · rw [indicator_of_notMem hx]
          exact measureReal_nonneg
    have heq : SC.indicator (fun _ ↦ c_naz) = fun x ↦ c_naz * SC.indicator 1 x :=
      funext fun x ↦ by by_cases hx : x ∈ SC <;> simp [hx]
    rw [heq, integral_const_mul, integral_indicator_one hSCm] at hmono
    calc c_shell * c_naz = c_naz * c_shell := mul_comm _ _
      _ ≤ c_naz * (gaussianMeasure n).real SC := mul_le_mul_of_nonneg_left hSC_prob (by positivity)
      _ ≤ _ := hmono
  -- Integrate `hfixed_Ug` over `oneSidedMeasure n N`
  have hUncU := measurableSet_uncurry_oneSidedUniqueUnion_inter_thinShell n N r
  have hint_tot : Integrable (fun ω : OneSidedSample n N ↦
      gaussianVol (oneSidedUniqueUnion r ω.1 ω.2.1 ∩ thinShell n)) (oneSidedMeasure n N) :=
    Integrable.of_bound
      (ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left hUncU)).aestronglyMeasurable
      1 (ae_of_all _ fun _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (gaussianVol_nonneg _)]; exact gaussianVol_le_one _)
  have hUncSC : MeasurableSet {p : (Fin N → Euc n) × Euc n |
      p.2 ∈ SC ∩ nazarovUniqueUnion r p.1} :=
    (hSCm.preimage measurable_snd).inter (measurableSet_uncurry_nazarovUniqueUnion n N r)
  have hint_SC : Integrable (fun g ↦ (gaussianMeasure n).real (SC ∩ nazarovUniqueUnion r g))
      (nazarovDraw n N) :=
    Integrable.of_bound
      (ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left hUncSC)).aestronglyMeasurable
      1 (ae_of_all _ fun _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  rw [oneSidedMeasure, integral_prod _ hint_tot]
  have hU_ge : ∀ U : OrthogonalGroup (2 * n), p₀ ≤
      ∫ gv : (Fin N → Euc n) × (Fin N → Euc n),
        gaussianVol (oneSidedUniqueUnion r U gv.1 ∩ thinShell n)
        ∂(nazarovDraw n N).prod (nazarovDraw n N) := by
    intro U
    have hgv_int : Integrable (fun gv : (Fin N → Euc n) × (Fin N → Euc n) ↦
        gaussianVol (oneSidedUniqueUnion r U gv.1 ∩ thinShell n))
        ((nazarovDraw n N).prod (nazarovDraw n N)) :=
      Integrable.of_bound
        (ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left
          (hUncU.preimage ((measurable_const.prodMk measurable_fst).prodMk
            measurable_snd)))).aestronglyMeasurable
        1 (ae_of_all _ fun _ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (gaussianVol_nonneg _)]; exact gaussianVol_le_one _)
    rw [integral_prod _ hgv_int]
    have h1 : ∀ g : Fin N → Euc n, ∫ _ : Fin N → Euc n,
        gaussianVol (oneSidedUniqueUnion r U g ∩ thinShell n) ∂nazarovDraw n N =
        gaussianVol (oneSidedUniqueUnion r U g ∩ thinShell n) := fun _ ↦ by simp
    simp_rw [h1]
    have hg_int : Integrable (fun g ↦ gaussianVol (oneSidedUniqueUnion r U g ∩ thinShell n))
        (nazarovDraw n N) :=
      Integrable.of_bound
        (ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left
          (hUncU.preimage ((measurable_const.prodMk (measurable_fst.prodMk
            (measurable_const (a := (0 : Fin N → Euc n))))).prodMk
            measurable_snd)))).aestronglyMeasurable
        1 (ae_of_all _ fun _ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (gaussianVol_nonneg _)]; exact gaussianVol_le_one _)
    have hmono := integral_mono (hint_SC.const_mul c_shell) hg_int (hfixed_Ug U)
    rw [integral_const_mul] at hmono
    calc p₀ = c_shell * (c_shell * c_naz) := by dsimp [p₀]; ring
      _ ≤ c_shell * ∫ g, (gaussianMeasure n).real (SC ∩ nazarovUniqueUnion r g)
            ∂nazarovDraw n N := mul_le_mul_of_nonneg_left hexp_g (by positivity)
      _ ≤ _ := hmono
  calc p₀ = ∫ _ : OrthogonalGroup (2 * n), p₀ ∂haarOrthogonal (2 * n) := by simp
    _ ≤ _ := integral_mono (integrable_const p₀) hint_tot.integral_prod_left hU_ge

end Papers.arxiv_2410_17958
