module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristram de Piro, "Functions Analytic at
   Infinity and Normality", arXiv:2403.09584 (v1), https://arxiv.org/abs/2403.09584. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.Support
public import Papers.arxiv_2403_09584.Defs
public import Papers.arxiv_2403_09584.PotentialCalculus

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Papers.arxiv_2403_09584.Examples2D
import Papers.arxiv_2403_09584.InvSqrtAnalyticity
import Papers.arxiv_2403_09584.PointPotentials3D
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Three-Dimensional Newtonian Potential Calculus and Line Zero-Interval Bounds

Coordinate-permutation linear isometries `swapYZ3` and `cycleXYZ3` on $\mathbb{R}^3$, parametric
smoothness and arbitrary-order partial differentiation `partialDeriv3 i j k` of
`newtonianPotential3D ρ`, exterior decay bounds, 1D slice analyticity at infinity, and zero-interval
localization up to derivative order $4$ supporting Lemma `examples2` (`\label{examples2}`) of
Tristram de Piro, *Functions Analytic at Infinity and Normality* (`arXiv:2403.09584v1`).

## Main declarations

* `Papers.«arxiv-2403.09584».swapYZ3`, `Papers.«arxiv-2403.09584».cycleXYZ3`: coordinate-permuting
  linear isometries on `Euclid3`.
* `Papers.«arxiv-2403.09584».contDiffOn_and_partialDeriv3_newtonianPotential3D`: smoothness and
  parametric partial differentiation of `newtonianPotential3D ρ` outside `tsupport ρ`.
* `Papers.«arxiv-2403.09584».newtonianPotential3D_decay_of_lower`: exterior very-moderate and
  higher-derivative moderate decrease bounds.
* `Papers.«arxiv-2403.09584».sliceXY3_isAnalyticAtInfinity_newtonianPotential3D`,
  `Papers.«arxiv-2403.09584».sliceXY3_zero_bounds_newtonianPotential3D`: 1D slice analyticity at
  infinity and zero-interval bounds for derivative orders $m \le 4$.
-/

open Filter MeasureTheory Set Topology
open scoped ContDiff

public section

namespace Papers.arxiv_2403_09584

/-! ### 1. Coordinate Permutations and `vec3` Calculus Helpers -/

/-- Coordinate-swapping linear isometry `(x, y, z) ↦ (x, z, y)` on `Euclid3`. -/
@[expose] noncomputable def swapYZ3 : Euclid3 ≃ₗᵢ[ℝ] Euclid3 where
  toFun p := vec3 (p 0) (p 2) (p 1)
  invFun p := vec3 (p 0) (p 2) (p 1)
  left_inv p := by ext i; fin_cases i <;> simp
  right_inv p := by ext i; fin_cases i <;> simp
  map_add' p q := by ext i; fin_cases i <;> simp [vec3_def]
  map_smul' c p := by ext i; fin_cases i <;> simp [vec3_def]
  norm_map' p := by
    change ‖vec3 (p 0) (p 2) (p 1)‖ = ‖p‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_vec3_sq, ← vec3_eta p, norm_vec3_sq]
    simp; ring

/-- Cyclic coordinate linear isometry `(u, v, w) ↦ (w, u, v)` on `Euclid3`. -/
@[expose] noncomputable def cycleXYZ3 : Euclid3 ≃ₗᵢ[ℝ] Euclid3 where
  toFun p := vec3 (p 2) (p 0) (p 1)
  invFun p := vec3 (p 1) (p 2) (p 0)
  left_inv p := by ext i; fin_cases i <;> simp
  right_inv p := by ext i; fin_cases i <;> simp
  map_add' p q := by ext i; fin_cases i <;> simp [vec3_def]
  map_smul' c p := by ext i; fin_cases i <;> simp [vec3_def]
  norm_map' p := by
    change ‖vec3 (p 2) (p 0) (p 1)‖ = ‖p‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_vec3_sq, ← vec3_eta p, norm_vec3_sq]
    simp; ring

@[simp]
lemma swapYZ3_vec3 (x y z : ℝ) : swapYZ3 (vec3 x y z) = vec3 x z y := by
  ext i; fin_cases i <;> simp [swapYZ3]

@[simp]
lemma cycleXYZ3_vec3 (u v w : ℝ) : cycleXYZ3 (vec3 u v w) = vec3 w u v := by
  ext i; fin_cases i <;> simp [cycleXYZ3]

/-- Basis expansion `vec3 x y z = x • e30 + y • e31 + z • e32`. -/
lemma vec3_eq_smul (x y z : ℝ) : vec3 x y z = x • e30 + y • e31 + z • e32 := by
  ext i; fin_cases i <;> simp [vec3_def, e30_def, e31_def, e32_def]

/-- Smoothness of `z ↦ vec3 x y z`. -/
lemma contDiff_vec3_xy (x y : ℝ) : ContDiff ℝ ∞ (fun z : ℝ ↦ vec3 x y z) := by
  rw [show (fun z : ℝ ↦ vec3 x y z) = fun z ↦ (x • e30 + y • e31) + z • e32 from
    funext fun z ↦ vec3_eq_smul x y z]
  exact contDiff_const.add (contDiff_id.smul contDiff_const)

/-- Derivative of `t ↦ vec3 x y t` is `e32`. -/
lemma hasDerivAt_vec3_xy (x y z : ℝ) : HasDerivAt (fun t : ℝ ↦ vec3 x y t) e32 z := by
  rw [show (fun t : ℝ ↦ vec3 x y t) = fun t ↦ (x • e30 + y • e31) + t • e32 from
    funext fun t ↦ vec3_eq_smul x y t]
  simpa using ((hasDerivAt_id z).smul_const e32).const_add (x • e30 + y • e31)

/-- Smoothness of `q ↦ vec3 (q 0) (q 1) z` on `Euclid2`. -/
lemma contDiff_vec3_z2 (z : ℝ) : ContDiff ℝ ∞ (fun q : Euclid2 ↦ vec3 (q 0) (q 1) z) := by
  let p0 : Euclid2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : Euclid2 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have h : (fun q : Euclid2 ↦ vec3 (q 0) (q 1) z) =
      fun q ↦ (p0 q) • e30 + (p1 q) • e31 + z • e32 :=
    funext fun q ↦ vec3_eq_smul (q 0) (q 1) z
  rw [h]
  exact ((p0.contDiff.smul contDiff_const).add (p1.contDiff.smul contDiff_const)).add
    contDiff_const

/-- Fréchet derivative of `r ↦ vec3 (r 0) (r 1) z` on `Euclid2`. -/
lemma hasFDerivAt_vec3_z2 (z : ℝ) (q : Euclid2) :
    HasFDerivAt (fun r : Euclid2 ↦ vec3 (r 0) (r 1) z)
      ((ContinuousLinearMap.smulRight (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) e30) +
       (ContinuousLinearMap.smulRight (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) e31)) q := by
  let L : Euclid2 →L[ℝ] Euclid3 :=
    (ContinuousLinearMap.smulRight (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) e30) +
    (ContinuousLinearMap.smulRight (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) e31)
  have h1 := (L.hasFDerivAt (x := q)).add_const (z • e32)
  refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ ?_)
  dsimp [L]; exact vec3_eq_smul (r 0) (r 1) z

/-- Chain rule connecting `iteratedDeriv m (sliceXY3 g x y)` with `partialDeriv3 0 0 m g`. -/
lemma iteratedDeriv_sliceXY3_eq_partialDeriv3 {W : Set Euclid3} (hWc : IsClosed W) :
    ∀ (m : ℕ) {g : Euclid3 → ℝ}, ContDiffOn ℝ ∞ g Wᶜ →
      ∀ {x y z : ℝ}, vec3 x y z ∈ Wᶜ →
        iteratedDeriv m (sliceXY3 g x y) z = partialDeriv3 0 0 m g (vec3 x y z)
  | 0, _, _, _, _, _, _ => by simp [sliceXY3]
  | m + 1, g, hg, x, y, z, hxyz => by
      have hu1 : IsOpen (sliceSetXY3 W x y)ᶜ :=
        (hWc.preimage (contDiff_vec3_xy x y).continuous).isOpen_compl
      have hev : deriv (sliceXY3 g x y) =ᶠ[𝓝 z] sliceXY3 (fun p ↦ fderiv ℝ g p e32) x y :=
        Filter.eventually_of_mem (hu1.mem_nhds hxyz) fun t ht ↦ by
          have hd : DifferentiableAt ℝ g (vec3 x y t) :=
            (hg.differentiableOn (by simp)).differentiableAt (hWc.isOpen_compl.mem_nhds ht)
          exact (hd.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_vec3_xy x y t)).deriv
      have hg' : ContDiffOn ℝ ∞ (fun p ↦ fderiv ℝ g p e32) Wᶜ :=
        (hg.fderiv_of_isOpen hWc.isOpen_compl (m := ∞) (by simp)).clm_apply contDiffOn_const
      rw [iteratedDeriv_succ', hev.iteratedDeriv_eq,
        iteratedDeriv_sliceXY3_eq_partialDeriv3 hWc m hg' hxyz, partialDeriv3_zero_zero_succ_z_eq]

/-! ### 2. Smoothness, Equivariance, and Partial Derivatives of `newtonianPotential3D` -/

/-- Express `newtonianPotential3D ρ p` as a set integral over `tsupport ρ`. -/
lemma newtonianPotential3D_eq_setIntegral {ρ : Euclid3 → ℝ} (p : Euclid3) :
    newtonianPotential3D ρ p = ∫ q in tsupport ρ, ρ q * ‖p - q‖⁻¹ := by
  rw [newtonianPotential3D_def]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq ↦ by
    simp [image_eq_zero_of_notMem_tsupport hq]).symm

/-- Equivariance of `newtonianPotential3D` under any linear isometry equivalence of `Euclid3`. -/
lemma newtonianPotential3D_comp_isometry (L : Euclid3 ≃ₗᵢ[ℝ] Euclid3)
    (ρ : Euclid3 → ℝ) (p : Euclid3) :
    newtonianPotential3D ρ (L p) = newtonianPotential3D (ρ ∘ L) p := by
  dsimp [newtonianPotential3D_def]
  rw [← L.measurePreserving.integral_comp L.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (fun z : Euclid3 ↦ ρ z * ‖L p - z‖⁻¹)]
  refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
  change ρ (L q) * ‖L p - L q‖⁻¹ = ρ (L q) * ‖p - q‖⁻¹
  rw [← map_sub, L.norm_map]

/-- Topological support of `ρ ∘ L` under a linear isometry equivalence `L`. -/
lemma tsupport_comp_isometry3 (L : Euclid3 ≃ₗᵢ[ℝ] Euclid3) (ρ : Euclid3 → ℝ) :
    tsupport (ρ ∘ L) = L ⁻¹' tsupport ρ := by
  simpa [tsupport, Function.support_comp_eq_preimage] using
    (L.toHomeomorph.preimage_closure (Function.support ρ)).symm

/-- Integrability of the 3D Newtonian kernel `q ↦ ρ q * ‖p - q‖⁻¹` for continuous compactly
supported `ρ`. -/
lemma integrable_newtonianKernel3D {ρ : Euclid3 → ℝ}
    (hρ_cont : Continuous ρ) (hρ_supp : HasCompactSupport ρ) (p : Euclid3) :
    Integrable (fun q : Euclid3 ↦ ρ q * ‖p - q‖⁻¹) := by
  obtain ⟨M, hM⟩ := hρ_supp.exists_bound_of_continuousOn hρ_cont.continuousOn
  obtain ⟨R, hKR⟩ := hρ_supp.isBounded.subset_ball p
  have hfin3 : (Module.finrank ℝ Euclid3 : ℝ) = 3 := by simp
  have hint : IntegrableOn (fun q : Euclid3 ↦ ‖p - q‖⁻¹) (Metric.ball p R) := by
    simpa [Real.rpow_neg_one] using TauCeti.integrableOn_norm_sub_rpow_ball
      (E := Euclid3) (mu := volume) (s := -1) (by rw [hfin3]; norm_num) p (R := R)
  have hmul : IntegrableOn (fun q : Euclid3 ↦ ρ q * ‖p - q‖⁻¹) (Metric.ball p R) :=
    hint.bdd_mul hρ_cont.aestronglyMeasurable (ae_of_all _ fun q ↦ by
      by_cases hq : q ∈ tsupport ρ
      · exact (hM q hq).trans (le_max_left M 0)
      · rw [image_eq_zero_of_notMem_tsupport hq, norm_zero]; exact le_max_right M 0)
  exact (integrableOn_iff_integrable_of_support_subset fun q hq ↦
    hKR (subset_tsupport ρ fun h0 ↦ hq (by simp [h0]))).mp hmul

private lemma partialDeriv3_const_mul_of_isOpen {u : Set Euclid3} (hu : IsOpen u) (c : ℝ) :
    ∀ (i j k : ℕ) {g : Euclid3 → ℝ}, ContDiffOn ℝ ∞ g u →
      EqOn (partialDeriv3 i j k (fun x ↦ c * g x)) (fun x ↦ c * partialDeriv3 i j k g x) u
  | 0, 0, 0, _, _ => fun _ _ ↦ by simp
  | i + 1, j, k, g, hg => fun p hp ↦ by
      have hstep : EqOn (fun x ↦ fderiv ℝ (fun y ↦ c * g y) x e30)
          (fun x ↦ c * fderiv ℝ g x e30) u := fun x hx ↦ by
        have hd : DifferentiableAt ℝ g x :=
          (hg.differentiableOn (by simp)).differentiableAt (hu.mem_nhds hx)
        dsimp only; rw [(hd.hasFDerivAt.const_mul c).fderiv]; simp
      have hg' : ContDiffOn ℝ ∞ (fun x ↦ fderiv ℝ g x e30) u :=
        (hg.fderiv_of_isOpen hu (m := ∞) (by simp)).clm_apply contDiffOn_const
      rw [partialDeriv3_succ_x_eq, partialDeriv3_congr_of_isOpen hu hstep i j k hp,
        partialDeriv3_const_mul_of_isOpen hu c i j k hg' hp, partialDeriv3_succ_x_eq]
  | 0, j + 1, k, g, hg => fun p hp ↦ by
      have hstep : EqOn (fun x ↦ fderiv ℝ (fun y ↦ c * g y) x e31)
          (fun x ↦ c * fderiv ℝ g x e31) u := fun x hx ↦ by
        have hd : DifferentiableAt ℝ g x :=
          (hg.differentiableOn (by simp)).differentiableAt (hu.mem_nhds hx)
        dsimp only; rw [(hd.hasFDerivAt.const_mul c).fderiv]; simp
      have hg' : ContDiffOn ℝ ∞ (fun x ↦ fderiv ℝ g x e31) u :=
        (hg.fderiv_of_isOpen hu (m := ∞) (by simp)).clm_apply contDiffOn_const
      rw [partialDeriv3_zero_succ_y_eq, partialDeriv3_congr_of_isOpen hu hstep 0 j k hp,
        partialDeriv3_const_mul_of_isOpen hu c 0 j k hg' hp, partialDeriv3_zero_succ_y_eq]
  | 0, 0, k + 1, g, hg => fun p hp ↦ by
      have hstep : EqOn (fun x ↦ fderiv ℝ (fun y ↦ c * g y) x e32)
          (fun x ↦ c * fderiv ℝ g x e32) u := fun x hx ↦ by
        have hd : DifferentiableAt ℝ g x :=
          (hg.differentiableOn (by simp)).differentiableAt (hu.mem_nhds hx)
        dsimp only; rw [(hd.hasFDerivAt.const_mul c).fderiv]; simp
      have hg' : ContDiffOn ℝ ∞ (fun x ↦ fderiv ℝ g x e32) u :=
        (hg.fderiv_of_isOpen hu (m := ∞) (by simp)).clm_apply contDiffOn_const
      rw [partialDeriv3_zero_zero_succ_z_eq, partialDeriv3_congr_of_isOpen hu hstep 0 0 k hp,
        partialDeriv3_const_mul_of_isOpen hu c 0 0 k hg' hp, partialDeriv3_zero_zero_succ_z_eq]
termination_by i j k => i + j + k

/-- Smoothness and parametric partial differentiation of `newtonianPotential3D ρ` outside
`tsupport ρ`. -/
lemma contDiffOn_and_partialDeriv3_newtonianPotential3D {ρ : Euclid3 → ℝ}
    (hρ_cont : Continuous ρ) (hρ_supp : HasCompactSupport ρ) :
    ContDiffOn ℝ ∞ (newtonianPotential3D ρ) (tsupport ρ)ᶜ ∧
    ∀ (i j k : ℕ) {p : Euclid3}, p ∈ (tsupport ρ)ᶜ →
      partialDeriv3 i j k (newtonianPotential3D ρ) p =
        ∫ q in tsupport ρ, ρ q * partialDeriv3 i j k (pointPotential3D q) p := by
  let K := tsupport ρ; let u := Kᶜ
  have hu : IsOpen u := (isClosed_tsupport _).isOpen_compl
  let invN : Euclid3 → ℝ := fun z ↦ ‖z‖⁻¹
  have hinvN_smooth : ContDiffOn ℝ ∞ invN ({0} : Set Euclid3)ᶜ :=
    (contDiffOn_inv_sqrt_norm3_sq_add (a := 0) (d := 0) fun z hz ↦ by
      have hz0 : z ≠ 0 := by simpa using hz
      rw [sub_zero, zero_pow two_ne_zero, add_zero]; positivity).congr fun z _ ↦ by
        dsimp [invN]; rw [sub_zero, zero_pow two_ne_zero, add_zero, ← Real.rpow_natCast,
          ← Real.rpow_mul (norm_nonneg _),
          show ((2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  have hsub : ∀ p ∈ u, ∀ q ∈ K, p - q ∈ ({0} : Set Euclid3)ᶜ := fun p hp q hq h0 ↦
    hp (by simpa [sub_eq_zero.mp h0] using hq)
  let F : Euclid3 → Euclid3 → ℝ := fun p q ↦ ρ q * invN (p - q)
  have hF_cont : ContinuousOn F.uncurry (u ×ˢ K) :=
    (hρ_cont.comp continuous_snd).continuousOn.mul
      (hinvN_smooth.continuousOn.comp (continuous_fst.sub continuous_snd).continuousOn
        fun pq (hpq : pq ∈ u ×ˢ K) ↦ hsub pq.1 hpq.1 pq.2 hpq.2)
  have hF_smooth : ∀ q ∈ K, ContDiffOn ℝ ∞ (fun p ↦ F p q) u := fun q hq ↦
    contDiffOn_const.mul
      (hinvN_smooth.comp (contDiff_id.sub contDiff_const).contDiffOn fun p hp ↦ hsub p hp q hq)
  have hF_iter : ∀ m : ℕ, ContinuousOn
      (fun pq : Euclid3 × Euclid3 ↦ iteratedFDeriv ℝ m (fun x ↦ F x pq.2) pq.1) (u ×ˢ K) :=
    fun m ↦ by
      have hm := ContinuousOn.continuousOn_iteratedFDeriv hinvN_smooth
        isClosed_singleton.isOpen_compl (by simp) (k := m)
      refine ContinuousOn.congr (s := u ×ˢ K)
        ((hρ_cont.comp continuous_snd).continuousOn.smul
          (hm.comp (continuous_fst.sub continuous_snd).continuousOn
            fun pq (hpq : pq ∈ u ×ˢ K) ↦ hsub pq.1 hpq.1 pq.2 hpq.2))
        fun pq (hpq : pq ∈ u ×ˢ K) ↦ ?_
      have hcat : ContDiffAt ℝ ∞ (fun x : Euclid3 ↦ invN (x - pq.2)) pq.1 :=
        ContDiffAt.comp (g := invN) pq.1
          (hinvN_smooth.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds
            (hsub pq.1 hpq.1 pq.2 hpq.2)))
          (contDiff_id.sub contDiff_const).contDiffAt
      change iteratedFDeriv ℝ m (ρ pq.2 • fun x : Euclid3 ↦ invN (x - pq.2)) pq.1 =
        ρ pq.2 • iteratedFDeriv ℝ m invN (pq.1 - pq.2)
      rw [iteratedFDeriv_const_smul_apply (hcat.of_le (by simp)), iteratedFDeriv_comp_sub]
  have hpot_eq : EqOn (newtonianPotential3D ρ) (fun x ↦ ∫ q in K, F x q) u := fun p _ ↦
    newtonianPotential3D_eq_setIntegral p
  refine ⟨(contDiffOn_integral_of_continuousOn_iteratedFDeriv hu hρ_supp hρ_supp.measure_lt_top.ne
      hF_cont hF_smooth hF_iter).congr hpot_eq,
    fun i j k {p} hp ↦ ?_⟩
  rw [partialDeriv3_congr_of_isOpen hu hpot_eq i j k hp,
    partialDeriv3_integral_of_continuousOn_iteratedFDeriv hu hρ_supp hρ_supp.measure_lt_top.ne
      hF_cont hF_smooth hF_iter i j k hp]
  refine setIntegral_congr_fun (isClosed_tsupport _).measurableSet fun q hq ↦ ?_
  have hsm_q : ContDiffOn ℝ ∞ (pointPotential3D q) u :=
    hinvN_smooth.comp (contDiff_id.sub contDiff_const).contDiffOn fun x hx ↦ hsub x hx q hq
  exact partialDeriv3_const_mul_of_isOpen hu (ρ q) i j k hsm_q hp

/-- Exterior decay bounds `(iv)` and `(v)` for `newtonianPotential3D ρ` under linear separation
`c * ‖p‖ ≤ ‖p - q‖`. -/
lemma newtonianPotential3D_decay_of_lower {ρ : Euclid3 → ℝ} {W : Set Euclid3} {c : ℝ}
    (hc : 0 < c) (hKW : tsupport ρ ⊆ W) (hρ_cont : Continuous ρ) (hρ_supp : HasCompactSupport ρ)
    (hdist : ∀ p ∈ Wᶜ, 1 < ‖p‖ → ∀ q ∈ tsupport ρ, c * ‖p‖ ≤ ‖p - q‖) :
    IsVeryModerateDecrease3D W (newtonianPotential3D ρ) ∧
    ∀ i j k : ℕ, 1 ≤ i + j + k →
      IsModerateDecreaseN3D (i + j + k + 1) W (partialDeriv3 i j k (newtonianPotential3D ρ)) := by
  let I : ℝ := ∫ q in tsupport ρ, |ρ q|
  have hI_nn : 0 ≤ I :=
    setIntegral_nonneg (isClosed_tsupport _).measurableSet fun _ _ ↦ abs_nonneg _
  have hρ_int : IntegrableOn (fun q ↦ |ρ q|) (tsupport ρ) :=
    hρ_cont.abs.continuousOn.integrableOn_compact hρ_supp
  have hK_meas : MeasurableSet (tsupport ρ) := (isClosed_tsupport _).measurableSet
  obtain ⟨_, hpderiv_eq⟩ := contDiffOn_and_partialDeriv3_newtonianPotential3D hρ_cont hρ_supp
  refine ⟨⟨(I + 1) / c, by positivity, fun p hp hp1 ↦ ?_⟩, fun i j k _ ↦ ?_⟩
  · have hp_pos : 0 < ‖p‖ := zero_lt_one.trans hp1
    rw [newtonianPotential3D_eq_setIntegral, ← Real.norm_eq_abs]
    calc ‖∫ q in tsupport ρ, ρ q * ‖p - q‖⁻¹‖
        ≤ ∫ q in tsupport ρ, ‖ρ q * ‖p - q‖⁻¹‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ q in tsupport ρ, |ρ q| * (c * ‖p‖)⁻¹ :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (hρ_int.mul_const _)
            (ae_restrict_mem hK_meas |>.mono fun q hq ↦ by
              dsimp only
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
              exact mul_le_mul_of_nonneg_left
                (inv_anti₀ (mul_pos hc hp_pos) (hdist p hp hp1 q hq)) (abs_nonneg _))
      _ = I * (c * ‖p‖)⁻¹ := integral_mul_const _ _
      _ ≤ (I + 1) / c / ‖p‖ := by
          rw [show I * (c * ‖p‖)⁻¹ = (I / c) / ‖p‖ by ring]; gcongr; linarith
  · let N : ℕ := i + j + k + 1
    obtain ⟨C₀, hC₀, hbd⟩ := exists_partialDeriv3_pointPotential3D_bound i j k
    refine ⟨(I + 1) * C₀ / c ^ N, by positivity, fun p hp hp1 ↦ ?_⟩
    have hp_pos : 0 < ‖p‖ := zero_lt_one.trans hp1
    rw [hpderiv_eq i j k (compl_subset_compl.mpr hKW hp), ← Real.norm_eq_abs]
    calc ‖∫ q in tsupport ρ, ρ q * partialDeriv3 i j k (pointPotential3D q) p‖
        ≤ ∫ q in tsupport ρ, ‖ρ q * partialDeriv3 i j k (pointPotential3D q) p‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ q in tsupport ρ, |ρ q| * (C₀ / (c * ‖p‖) ^ N) :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (hρ_int.mul_const _)
            (ae_restrict_mem hK_meas |>.mono fun q hq ↦ by
              have hlt : 0 < c * ‖p‖ := mul_pos hc hp_pos
              have hpq_ge : c * ‖p‖ ≤ ‖p - q‖ := hdist p hp hp1 q hq
              have hpq_ne : p ≠ q := sub_ne_zero.mp (norm_pos_iff.mp (hlt.trans_le hpq_ge))
              dsimp only; rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul_of_nonneg_left ((hbd q p hpq_ne).trans
                (div_le_div_of_nonneg_left hC₀.le (pow_pos hlt N)
                  (pow_le_pow_left₀ hlt.le hpq_ge N))) (abs_nonneg _))
      _ = I * (C₀ / (c * ‖p‖) ^ N) := integral_mul_const _ _
      _ ≤ (I + 1) * C₀ / c ^ N / ‖p‖ ^ N := by
          rw [mul_pow, show I * (C₀ / (c ^ N * ‖p‖ ^ N)) = (I * C₀ / c ^ N) / ‖p‖ ^ N by ring]
          gcongr; linarith

/-! ### 3. Line Analyticity and Zero-Interval Bounds up to Order `4` -/

/-- Analyticity at infinity of 1D coordinate lines `sliceXY3 (newtonianPotential3D ρ) x y`. -/
lemma sliceXY3_isAnalyticAtInfinity_newtonianPotential3D {ρ : Euclid3 → ℝ}
    {W : Set Euclid3} (hρ_cont : Continuous ρ) (hρ_supp : HasCompactSupport ρ)
    (hWc : IsClosed W) (hWb : Bornology.IsBounded W) (x y : ℝ)
    (hsmooth : ContDiffOn ℝ ∞ (sliceXY3 (newtonianPotential3D ρ) x y) (sliceSetXY3 W x y)ᶜ) :
    IsAnalyticAtInfinity (sliceSetXY3 W x y) (sliceXY3 (newtonianPotential3D ρ) x y) := by
  have hcl : IsClosed (sliceSetXY3 W x y) := hWc.preimage (contDiff_vec3_xy x y).continuous
  have hbd : Bornology.IsBounded (sliceSetXY3 W x y) := by
    obtain ⟨R, hR⟩ := hWb.subset_closedBall 0
    refine isBounded_iff_forall_norm_le.mpr ⟨R, fun z hz ↦ ?_⟩
    have h1 : ‖vec3 x y z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hz
    have h2 : ‖z‖ ≤ ‖vec3 x y z‖ := by
      simpa [Real.norm_eq_abs] using abs_coord3_le_norm (vec3 x y z) 2
    exact h2.trans h1
  obtain ⟨M, hKM⟩ := hρ_supp.isBounded.subset_ball 0
  have hq2 : ∃ M₁ : ℝ, ∀ q ∈ tsupport ρ, |q 2| ≤ M₁ := ⟨max M 0, fun q hq ↦
    (abs_coord3_le_norm q 2).trans
      ((lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_zero_right] using hKM hq)
        (le_max_left M 0)).le)⟩
  have hqxy : ∃ M₂ : ℝ, ∀ q ∈ tsupport ρ, (x - q 0) ^ 2 + (y - q 1) ^ 2 ≤ M₂ :=
    ⟨(|x| + max M 0) ^ 2 + (|y| + max M 0) ^ 2, fun q hq ↦ by
      have hqM : ‖q‖ ≤ max M 0 :=
        (lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_zero_right] using hKM hq)
          (le_max_left M 0)).le
      have h0 : (x - q 0) ^ 2 ≤ (|x| + max M 0) ^ 2 := by
        rw [← sq_abs (x - q 0)]
        exact pow_le_pow_left₀ (abs_nonneg _)
          ((abs_sub x (q 0)).trans (by linarith [(abs_coord3_le_norm q 0).trans hqM])) 2
      have h1 : (y - q 1) ^ 2 ≤ (|y| + max M 0) ^ 2 := by
        rw [← sq_abs (y - q 1)]
        exact pow_le_pow_left₀ (abs_nonneg _)
          ((abs_sub y (q 1)).trans (by linarith [(abs_coord3_le_norm q 1).trans hqM])) 2
      linarith⟩
  refine isAnalyticAtInfinity_integral_inv_sqrt_quad (μ := volume) (K := tsupport ρ)
    (isClosed_tsupport _).measurableSet (c := fun q : Euclid3 ↦ q 2)
    (sSq := fun q : Euclid3 ↦ (x - q 0) ^ 2 + (y - q 1) ^ 2) hcl hbd hsmooth
    (hρ_cont.continuousOn.integrableOn_compact hρ_supp)
    (PiLp.continuous_apply 2 _ 2).aestronglyMeasurable
    (((continuous_const.sub (PiLp.continuous_apply 2 _ 0)).pow 2).add
      ((continuous_const.sub (PiLp.continuous_apply 2 _ 1)).pow 2)).aestronglyMeasurable
    hq2 (fun _ _ ↦ by positivity) hqxy ⟨0, fun z _ ↦ ?_⟩
  rw [sliceXY3_def, newtonianPotential3D_eq_setIntegral]
  refine setIntegral_congr_fun (isClosed_tsupport _).measurableSet fun q _ ↦ ?_
  have hsq : ‖vec3 x y z - q‖ ^ 2 = (z - q 2) ^ 2 + ((x - q 0) ^ 2 + (y - q 1) ^ 2) := by
    have := norm_vec3_sub_sq x y z q 0; linarith
  rw [← hsq, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
    show ((2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]

private lemma integral_mul_quad3_rpow_pos {ρ : Euclid3 → ℝ} (hρ_cont : Continuous ρ)
    (hρ_supp : HasCompactSupport ρ) (hρ_nn : ∀ q, 0 ≤ ρ q) (hρ_ne : ρ ≠ 0)
    {x y z M r m : ℝ} (hm : 0 < m) (hKM : tsupport ρ ⊆ Metric.ball 0 M)
    (hpos : ∀ q ∈ tsupport ρ, 0 < (z - q 2) ^ 2 + ((x - q 0) ^ 2 + (y - q 1) ^ 2))
    {num : Euclid3 → ℝ} (hnum_cont : Continuous num)
    (hnum_ge : ∀ q ∈ tsupport ρ, m ≤ num q) (hr : r ≤ 0) :
    0 < ∫ q in tsupport ρ,
      ρ q * (num q * ((z - q 2) ^ 2 + ((x - q 0) ^ 2 + (y - q 1) ^ 2)) ^ r) := by
  have hne : ∃ q₀ : Euclid3, ρ q₀ ≠ 0 := by by_contra h; push Not at h; exact hρ_ne (funext h)
  obtain ⟨q₀, hq₀⟩ := hne
  have hq₀_pos : 0 < ρ q₀ := lt_of_le_of_ne (hρ_nn q₀) hq₀.symm
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.continuousAt_iff.mp hρ_cont.continuousAt (ρ q₀ / 2) (half_pos hq₀_pos)
  let c₀ : ℝ := ρ q₀ / 2
  have hc₀ : 0 < c₀ := half_pos hq₀_pos
  have hball_ge : ∀ q ∈ Metric.ball q₀ δ, c₀ ≤ ρ q ∧ q ∈ tsupport ρ := fun q hq ↦ by
    have hdist : |ρ q - ρ q₀| < c₀ := by simpa [Real.dist_eq, c₀] using hball hq
    have hge : c₀ ≤ ρ q := by dsimp [c₀] at hdist ⊢; linarith [(abs_lt.mp hdist).1]
    exact ⟨hge, subset_tsupport ρ (Function.mem_support.mpr (by linarith))⟩
  let D : ℝ := (|x| + M) ^ 2 + (|y| + M) ^ 2 + (|z| + M) ^ 2 + 1
  have hD : 0 < D := by positivity
  let g : Euclid3 → ℝ :=
    fun q ↦ num q * ((z - q 2) ^ 2 + ((x - q 0) ^ 2 + (y - q 1) ^ 2)) ^ r
  have hg_cont : ContinuousOn g (tsupport ρ) := hnum_cont.continuousOn.mul
    ((((continuous_const.sub (PiLp.continuous_apply 2 _ 2)).pow 2).add
      (((continuous_const.sub (PiLp.continuous_apply 2 _ 0)).pow 2).add
        ((continuous_const.sub (PiLp.continuous_apply 2 _ 1)).pow 2))).continuousOn.rpow_const
      fun q hq ↦ Or.inl (hpos q hq).ne')
  have hg_ge : ∀ q ∈ tsupport ρ, m * D ^ r ≤ g q := fun q hq ↦ by
    have hqM : ‖q‖ < M := by simpa [Metric.mem_ball, dist_zero_right] using hKM hq
    have h0 : (x - q 0) ^ 2 ≤ (|x| + M) ^ 2 := by
      rw [← sq_abs (x - q 0)]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_sub x (q 0)).trans (by linarith [(abs_coord3_le_norm q 0).trans_lt hqM])) 2
    have h1 : (y - q 1) ^ 2 ≤ (|y| + M) ^ 2 := by
      rw [← sq_abs (y - q 1)]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_sub y (q 1)).trans (by linarith [(abs_coord3_le_norm q 1).trans_lt hqM])) 2
    have h2 : (z - q 2) ^ 2 ≤ (|z| + M) ^ 2 := by
      rw [← sq_abs (z - q 2)]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_sub z (q 2)).trans (by linarith [(abs_coord3_le_norm q 2).trans_lt hqM])) 2
    exact mul_le_mul (hnum_ge q hq)
      (Real.rpow_le_rpow_of_nonpos (hpos q hq) (by dsimp [D]; linarith) hr)
      (Real.rpow_nonneg hD.le _) (by linarith [hnum_ge q hq])
  have hint : IntegrableOn (fun q ↦ ρ q * g q) (tsupport ρ) :=
    (hρ_cont.continuousOn.mul hg_cont).integrableOn_compact hρ_supp
  have hvol : 0 < volume.real (Metric.ball q₀ δ) := by
    rw [Measure.real, ENNReal.toReal_pos_iff]
    exact ⟨Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hδ),
      Metric.isBounded_ball.measure_lt_top⟩
  have hconst : 0 < ∫ _ in Metric.ball q₀ δ, c₀ * (m * D ^ r) := by
    rw [setIntegral_const, smul_eq_mul]; exact mul_pos hvol (by positivity)
  have hsub : Metric.ball q₀ δ ⊆ tsupport ρ := fun q hq ↦ (hball_ge q hq).2
  have h1 : ∫ _ in Metric.ball q₀ δ, c₀ * (m * D ^ r) ≤ ∫ q in Metric.ball q₀ δ, ρ q * g q :=
    setIntegral_mono_on (integrableOn_const Metric.isBounded_ball.measure_lt_top.ne)
      (hint.mono_set hsub) measurableSet_ball fun q hq ↦
      mul_le_mul (hball_ge q hq).1 (hg_ge q (hsub hq)) (by positivity) (hρ_nn q)
  have h2 : ∫ q in Metric.ball q₀ δ, ρ q * g q ≤ ∫ q in tsupport ρ, ρ q * g q :=
    setIntegral_mono_set hint (ae_restrict_mem (isClosed_tsupport _).measurableSet |>.mono
      fun q hq ↦ mul_nonneg (hρ_nn q) (by linarith [hg_ge q hq, (by positivity : 0 < m * D ^ r)]))
      (Eventually.of_forall fun q hq ↦ hsub hq)
  exact hconst.trans_le (h1.trans h2)

private lemma inBoundedIntervals_of_four {Z : Set ℝ} {c₁ c₂ L R : ℝ}
    (hL : 0 ≤ L) (hR : 8 * L ≤ R)
    (hcov : Z ⊆ (Ioo (c₁ - L) (c₁ + L) ∪ Ioo (-c₁ - L) (-c₁ + L)) ∪
      (Ioo (c₂ - L) (c₂ + L) ∪ Ioo (-c₂ - L) (-c₂ + L))) :
    InBoundedIntervals 4 R Z := by
  let a : Fin 4 → ℝ := ![c₁ - L, -c₁ - L, c₂ - L, -c₂ - L]
  let b : Fin 4 → ℝ := ![c₁ + L, -c₁ + L, c₂ + L, -c₂ + L]
  refine ⟨4, a, b, le_rfl, fun i ↦ by fin_cases i <;> dsimp [a, b] <;> linarith, ?_,
    fun z hz ↦ ?_⟩
  · rw [Fin.sum_univ_succ, Fin.sum_univ_three]
    dsimp [a, b]; linarith
  · rcases hcov hz with (h1 | h2) | (h3 | h4)
    · exact mem_iUnion.mpr ⟨0, h1⟩
    · exact mem_iUnion.mpr ⟨1, h2⟩
    · exact mem_iUnion.mpr ⟨2, h3⟩
    · exact mem_iUnion.mpr ⟨3, h4⟩

private lemma sliceXY3_iteratedDeriv_integral {ρ : Euclid3 → ℝ} {M x y : ℝ}
    (hρ_cont : Continuous ρ) (hρ_supp : HasCompactSupport ρ)
    (hKM : tsupport ρ ⊆ Metric.ball 0 M) (hsM : M < ‖vec2 x y‖) :
    (∀ q ∈ tsupport ρ,
      ‖vec2 x y‖ - M < Real.sqrt ((x - q 0) ^ 2 + (y - q 1) ^ 2) ∧
      Real.sqrt ((x - q 0) ^ 2 + (y - q 1) ^ 2) < ‖vec2 x y‖ + M ∧ |q 2| < M) ∧
    (∀ z : ℝ, ∀ q ∈ tsupport ρ, 0 < (z - q 2) ^ 2 + ((x - q 0) ^ 2 + (y - q 1) ^ 2)) ∧
    (∀ (m : ℕ) (z : ℝ),
      iteratedDeriv m (sliceXY3 (newtonianPotential3D ρ) x y) z =
        ∫ q in tsupport ρ,
          ρ q * iteratedDeriv m (invSqrtQuad1D (q 2) ((x - q 0) ^ 2 + (y - q 1) ^ 2)) z) := by
  obtain ⟨hpot_sm, hpderiv_eq⟩ := contDiffOn_and_partialDeriv3_newtonianPotential3D hρ_cont hρ_supp
  have hcompl : ∀ z : ℝ, vec3 x y z ∈ (tsupport ρ)ᶜ := fun z hz ↦ by
    have hzM : ‖vec3 x y z‖ < M := by simpa [Metric.mem_ball, dist_zero_right] using hKM hz
    linarith [norm_vec2_le_norm_vec3_xy x y z]
  have hσ_bds : ∀ q ∈ tsupport ρ,
      ‖vec2 x y‖ - M < Real.sqrt ((x - q 0) ^ 2 + (y - q 1) ^ 2) ∧
      Real.sqrt ((x - q 0) ^ 2 + (y - q 1) ^ 2) < ‖vec2 x y‖ + M ∧ |q 2| < M := fun q hq ↦ by
    have hqM : ‖q‖ < M := by simpa [Metric.mem_ball, dist_zero_right] using hKM hq
    have hq2_le : ‖vec2 (q 0) (q 1)‖ ≤ ‖q‖ := by
      simpa [vec3_eta] using norm_vec2_le_norm_vec3_xy (q 0) (q 1) (q 2)
    have hq2_norm : ‖vec2 (q 0) (q 1)‖ < M := hq2_le.trans_lt hqM
    have hsub_norm : ‖vec2 x y - vec2 (q 0) (q 1)‖ =
        Real.sqrt ((x - q 0) ^ 2 + (y - q 1) ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      congr 1; have := norm_vec2_sub_sq x y (vec2 (q 0) (q 1)) 0; simpa using this
    rw [← hsub_norm]
    exact ⟨by linarith [norm_sub_norm_le (vec2 x y) (vec2 (q 0) (q 1))],
      by linarith [norm_sub_le (vec2 x y) (vec2 (q 0) (q 1))],
      (abs_coord3_le_norm q 2).trans_lt hqM⟩
  have hpos : ∀ z : ℝ, ∀ q ∈ tsupport ρ,
      0 < (z - q 2) ^ 2 + ((x - q 0) ^ 2 + (y - q 1) ^ 2) := fun z q hq ↦ by
    have h1 : 0 < Real.sqrt ((x - q 0) ^ 2 + (y - q 1) ^ 2) :=
      (sub_pos.mpr hsM).trans (hσ_bds q hq).1
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (Real.sqrt_pos.mp h1)
  refine ⟨hσ_bds, hpos, fun m z ↦ ?_⟩
  rw [iteratedDeriv_sliceXY3_eq_partialDeriv3 (isClosed_tsupport _) m hpot_sm (hcompl z),
    hpderiv_eq 0 0 m (hcompl z)]
  refine setIntegral_congr_fun (isClosed_tsupport _).measurableSet fun q hq ↦ ?_
  have hqp : vec3 x y z ∈ ({q} : Set Euclid3)ᶜ := fun h ↦
    hcompl z (by rw [mem_singleton_iff.mp h]; exact hq)
  have hsm_q : ContDiffOn ℝ ∞ (pointPotential3D q) ({q} : Set Euclid3)ᶜ :=
    (contDiffOn_inv_sqrt_norm3_sq_add (a := q) (d := 0) fun p hp ↦ by
      have hne : p - q ≠ 0 := sub_ne_zero.mpr (by simpa using hp)
      simpa using sq_pos_of_pos (norm_pos_iff.mpr hne)).congr fun p _ ↦ by
        rw [pointPotential3D_def, zero_pow two_ne_zero, add_zero, ← Real.rpow_natCast,
          ← Real.rpow_mul (norm_nonneg _),
          show ((2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  rw [← iteratedDeriv_sliceXY3_eq_partialDeriv3 isClosed_singleton m hsm_q hqp]
  congr 2; ext t
  dsimp [sliceXY3_def, invSqrtQuad1D_def]; rw [pointPotential3D_def]
  have hsq : ‖vec3 x y t - q‖ ^ 2 = (t - q 2) ^ 2 + ((x - q 0) ^ 2 + (y - q 1) ^ 2) := by
    have := norm_vec3_sub_sq x y t q 0; linarith
  rw [← hsq, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
    show ((2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]

private lemma sliceXY3_zero_bounds_le_two {ρ : Euclid3 → ℝ} {W : Set Euclid3} {M x y : ℝ}
    (hM1 : 1 ≤ M) (hρ_cont : Continuous ρ) (hρ_supp : HasCompactSupport ρ)
    (hρ_nn : ∀ q, 0 ≤ ρ q) (hρ_ne : ρ ≠ 0) (hKM : tsupport ρ ⊆ Metric.ball 0 M)
    (hs : 8 * (3 * M + 1) + 10 < ‖vec2 x y‖) {k : ℕ} (hk : k ≤ 2) :
    ∃ a ≥ 0, ∃ L ∈ Ioc 0 (3 * M + 1),
      {z ∈ (sliceSetXY3 W x y)ᶜ | iteratedDeriv k (sliceXY3 (newtonianPotential3D ρ) x y) z = 0}
        ⊆ Ioo (a - L) (a + L) ∪ Ioo (-a - L) (-a + L) := by
  let B : ℝ := 3 * M + 1
  let s : ℝ := ‖vec2 x y‖
  obtain ⟨hσ_bds, hpos, hiter_eq⟩ := sliceXY3_iteratedDeriv_integral hρ_cont hρ_supp hKM
    (by linarith)
  have hK_meas : MeasurableSet (tsupport ρ) := (isClosed_tsupport _).measurableSet
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · refine ⟨0, le_rfl, 1, ⟨zero_lt_one, by linarith⟩, fun z hz ↦ ?_⟩
    exfalso
    have h0 := hz.2; rw [hiter_eq 0 z] at h0
    have hp := integral_mul_quad3_rpow_pos hρ_cont hρ_supp hρ_nn hρ_ne
      (x := x) (y := y) (z := z) (M := M) (r := -(1 / 2 : ℝ)) (m := 1) zero_lt_one hKM
      (hpos z) (num := fun _ ↦ 1) continuous_const (fun _ _ ↦ le_rfl) (by norm_num)
    simp only [iteratedDeriv_zero, invSqrtQuad1D_def, one_mul] at h0 hp; linarith
  · refine ⟨0, le_rfl, B, ⟨by positivity, le_rfl⟩, fun z hz ↦ ?_⟩
    have h0 := hz.2; rw [hiter_eq 1 z] at h0
    have hlt : |z| < B := by
      by_contra hge; push Not at hge
      rcases le_or_gt 0 z with hznn | hzneg
      · have hzB : B ≤ z := by rwa [abs_of_nonneg hznn] at hge
        have hp := integral_mul_quad3_rpow_pos hρ_cont hρ_supp hρ_nn hρ_ne
          (x := x) (y := y) (z := z) (M := M) (r := -(3 / 2 : ℝ)) (m := 1) zero_lt_one hKM
          (hpos z) (num := fun q ↦ z - q 2) (by fun_prop)
          (fun q hq ↦ by dsimp [B] at hzB; linarith [(abs_lt.mp (hσ_bds q hq).2.2).2])
          (by norm_num)
        have heq : EqOn (fun q ↦ ρ q *
            iteratedDeriv 1 (invSqrtQuad1D (q 2) ((x - q 0) ^ 2 + (y - q 1) ^ 2)) z)
            (fun q ↦ -(ρ q * ((z - q 2) *
              ((z - q 2) ^ 2 + ((x - q 0) ^ 2 + (y - q 1) ^ 2)) ^ (-(3 / 2 : ℝ)))))
            (tsupport ρ) := fun q hq ↦ by
          dsimp only; rw [(iteratedDeriv_invSqrtQuad1D (hpos z q hq)).1]; ring
        rw [setIntegral_congr_fun hK_meas heq, integral_neg] at h0; linarith
      · have hzB : z ≤ -B := by rw [abs_of_neg hzneg] at hge; linarith
        have hp := integral_mul_quad3_rpow_pos hρ_cont hρ_supp hρ_nn hρ_ne
          (x := x) (y := y) (z := z) (M := M) (r := -(3 / 2 : ℝ)) (m := 1) zero_lt_one hKM
          (hpos z) (num := fun q ↦ q 2 - z) (by fun_prop)
          (fun q hq ↦ by dsimp [B] at hzB; linarith [(abs_lt.mp (hσ_bds q hq).2.2).1])
          (by norm_num)
        have heq : EqOn (fun q ↦ ρ q *
            iteratedDeriv 1 (invSqrtQuad1D (q 2) ((x - q 0) ^ 2 + (y - q 1) ^ 2)) z)
            (fun q ↦ ρ q * ((q 2 - z) *
              ((z - q 2) ^ 2 + ((x - q 0) ^ 2 + (y - q 1) ^ 2)) ^ (-(3 / 2 : ℝ))))
            (tsupport ρ) := fun q hq ↦ by
          dsimp only; rw [(iteratedDeriv_invSqrtQuad1D (hpos z q hq)).1]; ring
        rw [setIntegral_congr_fun hK_meas heq] at h0; linarith
    exact Or.inl ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩
  · let α : ℝ := 1 / Real.sqrt 2
    have hα_pos : 0 < α := by positivity
    have hα_sq : 2 * α ^ 2 = 1 := by
      dsimp [α]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hα_lt1 : α < 1 := (sq_lt_sq₀ hα_pos.le zero_le_one).mp (by linarith)
    refine ⟨α * s, by positivity, B, ⟨by positivity, le_rfl⟩, fun z hz ↦ ?_⟩
    have h0 := hz.2; rw [hiter_eq 2 z] at h0
    have hgt : α * s - B < |z| ∧ |z| < α * s + B := by
      constructor
      · by_contra hle; push Not at hle
        have hp := integral_mul_quad3_rpow_pos hρ_cont hρ_supp hρ_nn hρ_ne
          (x := x) (y := y) (z := z) (M := M) (r := -(5 / 2 : ℝ)) (m := 2) zero_lt_two hKM
          (hpos z) (num := fun q ↦ (x - q 0) ^ 2 + (y - q 1) ^ 2 - 2 * (z - q 2) ^ 2)
          (by fun_prop) (fun q hq ↦ by
            let σ := Real.sqrt ((x - q 0) ^ 2 + (y - q 1) ^ 2)
            have hσ_sq : σ ^ 2 = (x - q 0) ^ 2 + (y - q 1) ^ 2 := Real.sq_sqrt (by positivity)
            have hu : |z - q 2| + 1 ≤ α * σ := by
              have h1 : |z - q 2| < |z| + M :=
                (abs_sub z (q 2)).trans_lt (by linarith [(hσ_bds q hq).2.2])
              have h2 : α * (s - M) < α * σ := mul_lt_mul_of_pos_left (hσ_bds q hq).1 hα_pos
              dsimp [B, s] at hle ⊢; nlinarith
            have hsq : 2 * (|z - q 2| + 1) ^ 2 ≤ σ ^ 2 := by
              calc 2 * (|z - q 2| + 1) ^ 2 ≤ 2 * (α * σ) ^ 2 :=
                    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu 2) zero_le_two
                _ = σ ^ 2 := by rw [mul_pow, ← mul_assoc, hα_sq, one_mul]
            rw [← hσ_sq, ← sq_abs (z - q 2)]; nlinarith [abs_nonneg (z - q 2)])
          (by norm_num)
        have heq : EqOn (fun q ↦ ρ q *
            iteratedDeriv 2 (invSqrtQuad1D (q 2) ((x - q 0) ^ 2 + (y - q 1) ^ 2)) z)
            (fun q ↦ -(ρ q * (((x - q 0) ^ 2 + (y - q 1) ^ 2 - 2 * (z - q 2) ^ 2) *
              ((z - q 2) ^ 2 + ((x - q 0) ^ 2 + (y - q 1) ^ 2)) ^ (-(5 / 2 : ℝ)))))
            (tsupport ρ) := fun q hq ↦ by
          dsimp only; rw [(iteratedDeriv_invSqrtQuad1D (hpos z q hq)).2.1]; ring
        rw [setIntegral_congr_fun hK_meas heq, integral_neg] at h0; linarith
      · by_contra hge; push Not at hge
        have hp := integral_mul_quad3_rpow_pos hρ_cont hρ_supp hρ_nn hρ_ne
          (x := x) (y := y) (z := z) (M := M) (r := -(5 / 2 : ℝ)) (m := 2) zero_lt_two hKM
          (hpos z) (num := fun q ↦ 2 * (z - q 2) ^ 2 - ((x - q 0) ^ 2 + (y - q 1) ^ 2))
          (by fun_prop) (fun q hq ↦ by
            let σ := Real.sqrt ((x - q 0) ^ 2 + (y - q 1) ^ 2)
            have hσ_nn : 0 ≤ σ := Real.sqrt_nonneg _
            have hσ_sq : σ ^ 2 = (x - q 0) ^ 2 + (y - q 1) ^ 2 := Real.sq_sqrt (by positivity)
            have hu : α * σ + 1 ≤ |z - q 2| := by
              have h1 : |z| - M < |z - q 2| := by
                linarith [abs_sub_abs_le_abs_sub z (q 2), (hσ_bds q hq).2.2]
              have h2 : α * σ < α * (s + M) := mul_lt_mul_of_pos_left (hσ_bds q hq).2.1 hα_pos
              dsimp [B, s] at hge ⊢; nlinarith
            have hsq : 2 * (α * σ + 1) ^ 2 ≤ 2 * (z - q 2) ^ 2 := by
              rw [← sq_abs (z - q 2)]
              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu 2) zero_le_two
            have h2α : 2 * (α * σ) ^ 2 = σ ^ 2 := by rw [mul_pow, ← mul_assoc, hα_sq, one_mul]
            rw [← hσ_sq]; nlinarith) (by norm_num)
        have heq : EqOn (fun q ↦ ρ q *
            iteratedDeriv 2 (invSqrtQuad1D (q 2) ((x - q 0) ^ 2 + (y - q 1) ^ 2)) z)
            (fun q ↦ ρ q * ((2 * (z - q 2) ^ 2 - ((x - q 0) ^ 2 + (y - q 1) ^ 2)) *
              ((z - q 2) ^ 2 + ((x - q 0) ^ 2 + (y - q 1) ^ 2)) ^ (-(5 / 2 : ℝ))))
            (tsupport ρ) := fun q hq ↦ by
          dsimp only; rw [(iteratedDeriv_invSqrtQuad1D (hpos z q hq)).2.1]
        rw [setIntegral_congr_fun hK_meas heq] at h0; linarith
    rcases le_or_gt 0 z with hznn | hzneg
    · rw [abs_of_nonneg hznn] at hgt; exact Or.inl hgt
    · rw [abs_of_neg hzneg] at hgt; exact Or.inr ⟨by linarith, by linarith⟩

private lemma sliceXY3_zero_bounds_three {ρ : Euclid3 → ℝ} {W : Set Euclid3} {M x y : ℝ}
    (hM1 : 1 ≤ M) (hρ_cont : Continuous ρ) (hρ_supp : HasCompactSupport ρ)
    (hρ_nn : ∀ q, 0 ≤ ρ q) (hρ_ne : ρ ≠ 0) (hKM : tsupport ρ ⊆ Metric.ball 0 M)
    (hs : 8 * (3 * M + 1) + 10 < ‖vec2 x y‖) :
    InBoundedIntervals 4 (8 * (3 * M + 1))
      {z ∈ (sliceSetXY3 W x y)ᶜ | iteratedDeriv 3 (sliceXY3 (newtonianPotential3D ρ) x y) z = 0} :=
  by
  let B : ℝ := 3 * M + 1
  let s : ℝ := ‖vec2 x y‖
  obtain ⟨hσ_bds, hpos, hiter_eq⟩ := sliceXY3_iteratedDeriv_integral hρ_cont hρ_supp hKM
    (by linarith)
  have hK_meas : MeasurableSet (tsupport ρ) := (isClosed_tsupport _).measurableSet
  let β : ℝ := Real.sqrt (3 / 2)
  have hβ_pos : 0 < β := Real.sqrt_pos.mpr (by norm_num)
  have hβ_sq : 2 * β ^ 2 = 3 := by dsimp [β]; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hβ_lt2 : β < 2 := (sq_lt_sq₀ hβ_pos.le (by norm_num)).mp (by linarith)
  refine inBoundedIntervals_of_four (c₁ := 0) (c₂ := β * s) (by positivity : 0 ≤ B) le_rfl
    fun z hz ↦ ?_
  have h0 := hz.2; rw [hiter_eq 3 z] at h0
  by_cases hzB : |z| < B
  · exact Or.inl (Or.inl ⟨by linarith [(abs_lt.mp hzB).1], by linarith [(abs_lt.mp hzB).2]⟩)
  push Not at hzB
  have hgt : β * s - B < |z| ∧ |z| < β * s + B := by
    constructor
    · by_contra hle; push Not at hle
      rcases le_or_gt 0 z with hznn | hzneg
      · have hz_ge : B ≤ z := by rwa [abs_of_nonneg hznn] at hzB
        have hz_le : z ≤ β * s - B := by rwa [abs_of_nonneg hznn] at hle
        have hp := integral_mul_quad3_rpow_pos hρ_cont hρ_supp hρ_nn hρ_ne
          (x := x) (y := y) (z := z) (M := M) (r := -(7 / 2 : ℝ)) (m := 6) (by norm_num) hKM
          (hpos z) (num := fun q ↦
            3 * (z - q 2) * (3 * ((x - q 0) ^ 2 + (y - q 1) ^ 2) - 2 * (z - q 2) ^ 2))
          (by fun_prop) (fun q hq ↦ by
            let σ := Real.sqrt ((x - q 0) ^ 2 + (y - q 1) ^ 2)
            have hσ_sq : σ ^ 2 = (x - q 0) ^ 2 + (y - q 1) ^ 2 := Real.sq_sqrt (by positivity)
            have hu_ge1 : 1 ≤ z - q 2 := by
              dsimp [B] at hz_ge; linarith [(abs_lt.mp (hσ_bds q hq).2.2).2]
            have hu_ub : z - q 2 + 1 ≤ β * σ := by
              have h1 : z - q 2 < z + M := by linarith [(abs_lt.mp (hσ_bds q hq).2.2).1]
              have h2 : β * (s - M) < β * σ := mul_lt_mul_of_pos_left (hσ_bds q hq).1 hβ_pos
              dsimp [B, s] at hz_le ⊢; nlinarith
            have hsq : 2 * (z - q 2 + 1) ^ 2 ≤ 3 * σ ^ 2 := by
              calc 2 * (z - q 2 + 1) ^ 2 ≤ 2 * (β * σ) ^ 2 :=
                    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu_ub 2) zero_le_two
                _ = 3 * σ ^ 2 := by rw [mul_pow, ← mul_assoc, hβ_sq]
            have hdif : 2 ≤ 3 * σ ^ 2 - 2 * (z - q 2) ^ 2 := by nlinarith
            rw [← hσ_sq, mul_assoc]
            calc (6 : ℝ) = 3 * (1 * 2) := by norm_num
              _ ≤ 3 * ((z - q 2) * (3 * σ ^ 2 - 2 * (z - q 2) ^ 2)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul hu_ge1 hdif zero_le_two (by linarith))
                    (by norm_num)) (by norm_num)
        have heq : EqOn (fun q ↦ ρ q *
            iteratedDeriv 3 (invSqrtQuad1D (q 2) ((x - q 0) ^ 2 + (y - q 1) ^ 2)) z)
            (fun q ↦ ρ q * ((3 * (z - q 2) *
              (3 * ((x - q 0) ^ 2 + (y - q 1) ^ 2) - 2 * (z - q 2) ^ 2)) *
              ((z - q 2) ^ 2 + ((x - q 0) ^ 2 + (y - q 1) ^ 2)) ^ (-(7 / 2 : ℝ))))
            (tsupport ρ) := fun q hq ↦ by
          dsimp only; rw [(iteratedDeriv_invSqrtQuad1D (hpos z q hq)).2.2.1]
        rw [setIntegral_congr_fun hK_meas heq] at h0; linarith
      · have hz_le : z ≤ -B := by rw [abs_of_neg hzneg] at hzB; linarith
        have hz_ge : -(β * s - B) ≤ z := by rw [abs_of_neg hzneg] at hle; linarith
        have hp := integral_mul_quad3_rpow_pos hρ_cont hρ_supp hρ_nn hρ_ne
          (x := x) (y := y) (z := z) (M := M) (r := -(7 / 2 : ℝ)) (m := 6) (by norm_num) hKM
          (hpos z) (num := fun q ↦
            3 * (q 2 - z) * (3 * ((x - q 0) ^ 2 + (y - q 1) ^ 2) - 2 * (z - q 2) ^ 2))
          (by fun_prop) (fun q hq ↦ by
            let σ := Real.sqrt ((x - q 0) ^ 2 + (y - q 1) ^ 2)
            have hσ_sq : σ ^ 2 = (x - q 0) ^ 2 + (y - q 1) ^ 2 := Real.sq_sqrt (by positivity)
            have hu_ge1 : 1 ≤ q 2 - z := by
              dsimp [B] at hz_le; linarith [(abs_lt.mp (hσ_bds q hq).2.2).1]
            have hu_ub : (q 2 - z) + 1 ≤ β * σ := by
              have h1 : q 2 - z < -z + M := by linarith [(abs_lt.mp (hσ_bds q hq).2.2).2]
              have h2 : β * (s - M) < β * σ := mul_lt_mul_of_pos_left (hσ_bds q hq).1 hβ_pos
              dsimp [B, s] at hz_ge ⊢; nlinarith
            have hsq : 2 * ((q 2 - z) + 1) ^ 2 ≤ 3 * σ ^ 2 := by
              calc 2 * ((q 2 - z) + 1) ^ 2 ≤ 2 * (β * σ) ^ 2 :=
                    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu_ub 2) zero_le_two
                _ = 3 * σ ^ 2 := by rw [mul_pow, ← mul_assoc, hβ_sq]
            have hneg_sq : (q 2 - z) ^ 2 = (z - q 2) ^ 2 := by ring
            have hdif : 2 ≤ 3 * σ ^ 2 - 2 * (z - q 2) ^ 2 := by rw [← hneg_sq]; nlinarith
            rw [← hσ_sq, mul_assoc]
            calc (6 : ℝ) = 3 * (1 * 2) := by norm_num
              _ ≤ 3 * ((q 2 - z) * (3 * σ ^ 2 - 2 * (z - q 2) ^ 2)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul hu_ge1 hdif zero_le_two (by linarith))
                    (by norm_num)) (by norm_num)
        have heq : EqOn (fun q ↦ ρ q *
            iteratedDeriv 3 (invSqrtQuad1D (q 2) ((x - q 0) ^ 2 + (y - q 1) ^ 2)) z)
            (fun q ↦ -(ρ q * ((3 * (q 2 - z) *
              (3 * ((x - q 0) ^ 2 + (y - q 1) ^ 2) - 2 * (z - q 2) ^ 2)) *
              ((z - q 2) ^ 2 + ((x - q 0) ^ 2 + (y - q 1) ^ 2)) ^ (-(7 / 2 : ℝ)))))
            (tsupport ρ) := fun q hq ↦ by
          dsimp only; rw [(iteratedDeriv_invSqrtQuad1D (hpos z q hq)).2.2.1]; ring
        rw [setIntegral_congr_fun hK_meas heq, integral_neg] at h0; linarith
    · by_contra hge; push Not at hge
      rcases le_or_gt 0 z with hznn | hzneg
      · have hz_ge : β * s + B ≤ z := by rwa [abs_of_nonneg hznn] at hge
        have hp := integral_mul_quad3_rpow_pos hρ_cont hρ_supp hρ_nn hρ_ne
          (x := x) (y := y) (z := z) (M := M) (r := -(7 / 2 : ℝ)) (m := 6) (by norm_num) hKM
          (hpos z) (num := fun q ↦
            3 * (z - q 2) * (2 * (z - q 2) ^ 2 - 3 * ((x - q 0) ^ 2 + (y - q 1) ^ 2)))
          (by fun_prop) (fun q hq ↦ by
            let σ := Real.sqrt ((x - q 0) ^ 2 + (y - q 1) ^ 2)
            have hσ_nn : 0 ≤ σ := Real.sqrt_nonneg _
            have hσ_sq : σ ^ 2 = (x - q 0) ^ 2 + (y - q 1) ^ 2 := Real.sq_sqrt (by positivity)
            have hu_lb : β * σ + 1 ≤ z - q 2 := by
              have h1 : z - M < z - q 2 := by linarith [(abs_lt.mp (hσ_bds q hq).2.2).2]
              have h2 : β * σ < β * (s + M) := mul_lt_mul_of_pos_left (hσ_bds q hq).2.1 hβ_pos
              dsimp [B, s] at hz_ge ⊢; nlinarith
            have hu_ge1 : 1 ≤ z - q 2 := by nlinarith
            have hsq : 2 * (β * σ + 1) ^ 2 ≤ 2 * (z - q 2) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu_lb 2) zero_le_two
            have h2β : 2 * (β * σ) ^ 2 = 3 * σ ^ 2 := by rw [mul_pow, ← mul_assoc, hβ_sq]
            have hdif : 2 ≤ 2 * (z - q 2) ^ 2 - 3 * σ ^ 2 := by nlinarith
            rw [← hσ_sq, mul_assoc]
            calc (6 : ℝ) = 3 * (1 * 2) := by norm_num
              _ ≤ 3 * ((z - q 2) * (2 * (z - q 2) ^ 2 - 3 * σ ^ 2)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul hu_ge1 hdif zero_le_two (by linarith))
                    (by norm_num)) (by norm_num)
        have heq : EqOn (fun q ↦ ρ q *
            iteratedDeriv 3 (invSqrtQuad1D (q 2) ((x - q 0) ^ 2 + (y - q 1) ^ 2)) z)
            (fun q ↦ -(ρ q * ((3 * (z - q 2) *
              (2 * (z - q 2) ^ 2 - 3 * ((x - q 0) ^ 2 + (y - q 1) ^ 2))) *
              ((z - q 2) ^ 2 + ((x - q 0) ^ 2 + (y - q 1) ^ 2)) ^ (-(7 / 2 : ℝ)))))
            (tsupport ρ) := fun q hq ↦ by
          dsimp only; rw [(iteratedDeriv_invSqrtQuad1D (hpos z q hq)).2.2.1]; ring
        rw [setIntegral_congr_fun hK_meas heq, integral_neg] at h0; linarith
      · have hz_le : z ≤ -(β * s + B) := by rw [abs_of_neg hzneg] at hge; linarith
        have hp := integral_mul_quad3_rpow_pos hρ_cont hρ_supp hρ_nn hρ_ne
          (x := x) (y := y) (z := z) (M := M) (r := -(7 / 2 : ℝ)) (m := 6) (by norm_num) hKM
          (hpos z) (num := fun q ↦
            3 * (q 2 - z) * (2 * (z - q 2) ^ 2 - 3 * ((x - q 0) ^ 2 + (y - q 1) ^ 2)))
          (by fun_prop) (fun q hq ↦ by
            let σ := Real.sqrt ((x - q 0) ^ 2 + (y - q 1) ^ 2)
            have hσ_nn : 0 ≤ σ := Real.sqrt_nonneg _
            have hσ_sq : σ ^ 2 = (x - q 0) ^ 2 + (y - q 1) ^ 2 := Real.sq_sqrt (by positivity)
            have hu_lb : β * σ + 1 ≤ q 2 - z := by
              have h1 : -z - M < q 2 - z := by linarith [(abs_lt.mp (hσ_bds q hq).2.2).1]
              have h2 : β * σ < β * (s + M) := mul_lt_mul_of_pos_left (hσ_bds q hq).2.1 hβ_pos
              dsimp [B, s] at hz_le ⊢; nlinarith
            have hu_ge1 : 1 ≤ q 2 - z := by nlinarith
            have hneg_sq : (q 2 - z) ^ 2 = (z - q 2) ^ 2 := by ring
            have hsq : 2 * (β * σ + 1) ^ 2 ≤ 2 * (z - q 2) ^ 2 := by
              rw [← hneg_sq]
              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu_lb 2) zero_le_two
            have h2β : 2 * (β * σ) ^ 2 = 3 * σ ^ 2 := by rw [mul_pow, ← mul_assoc, hβ_sq]
            have hdif : 2 ≤ 2 * (z - q 2) ^ 2 - 3 * σ ^ 2 := by nlinarith
            rw [← hσ_sq, mul_assoc]
            calc (6 : ℝ) = 3 * (1 * 2) := by norm_num
              _ ≤ 3 * ((q 2 - z) * (2 * (z - q 2) ^ 2 - 3 * σ ^ 2)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul hu_ge1 hdif zero_le_two (by linarith))
                    (by norm_num)) (by norm_num)
        have heq : EqOn (fun q ↦ ρ q *
            iteratedDeriv 3 (invSqrtQuad1D (q 2) ((x - q 0) ^ 2 + (y - q 1) ^ 2)) z)
            (fun q ↦ ρ q * ((3 * (q 2 - z) *
              (2 * (z - q 2) ^ 2 - 3 * ((x - q 0) ^ 2 + (y - q 1) ^ 2))) *
              ((z - q 2) ^ 2 + ((x - q 0) ^ 2 + (y - q 1) ^ 2)) ^ (-(7 / 2 : ℝ))))
            (tsupport ρ) := fun q hq ↦ by
          dsimp only; rw [(iteratedDeriv_invSqrtQuad1D (hpos z q hq)).2.2.1]; ring
        rw [setIntegral_congr_fun hK_meas heq] at h0; linarith
  rcases le_or_gt 0 z with hznn | hzneg
  · rw [abs_of_nonneg hznn] at hgt; exact Or.inr (Or.inl hgt)
  · rw [abs_of_neg hzneg] at hgt; exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

private lemma quartic_invSqrt_roots :
    ∃ r₁ r₂ γ₁ γ₂ : ℝ,
      0 < r₁ ∧ 0 < r₂ ∧ 0 < γ₁ ∧ 0 < γ₂ ∧
      γ₁ ^ 2 = r₁ ∧ γ₂ ^ 2 = r₂ ∧
      γ₁ < 1 / 2 ∧ 3 / 2 < γ₂ ∧ γ₂ < 2 ∧
      ∀ u A : ℝ, 3 * (8 * u ^ 4 - 24 * A * u ^ 2 + 3 * A ^ 2) =
        24 * (u ^ 2 - r₁ * A) * (u ^ 2 - r₂ * A) := by
  let r₁ : ℝ := (6 - Real.sqrt 30) / 4
  let r₂ : ℝ := (6 + Real.sqrt 30) / 4
  have h30_gt5 : 5 < Real.sqrt 30 :=
    (sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg 30)).mp
      (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
  have h30_lt6 : Real.sqrt 30 < 6 :=
    (sq_lt_sq₀ (Real.sqrt_nonneg 30) (by norm_num)).mp
      (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; linarith
  have hr₂_pos : 0 < r₂ := by dsimp [r₂]; linarith
  let γ₁ : ℝ := Real.sqrt r₁
  let γ₂ : ℝ := Real.sqrt r₂
  have hγ₁_pos : 0 < γ₁ := Real.sqrt_pos.mpr hr₁_pos
  have hγ₂_pos : 0 < γ₂ := Real.sqrt_pos.mpr hr₂_pos
  have hγ₁_sq : γ₁ ^ 2 = r₁ := Real.sq_sqrt hr₁_pos.le
  have hγ₂_sq : γ₂ ^ 2 = r₂ := Real.sq_sqrt hr₂_pos.le
  refine ⟨r₁, r₂, γ₁, γ₂, hr₁_pos, hr₂_pos, hγ₁_pos, hγ₂_pos, hγ₁_sq, hγ₂_sq,
    (sq_lt_sq₀ hγ₁_pos.le (by norm_num)).mp (by rw [hγ₁_sq]; dsimp [r₁]; linarith),
    (sq_lt_sq₀ (by norm_num) hγ₂_pos.le).mp (by rw [hγ₂_sq]; dsimp [r₂]; linarith),
    (sq_lt_sq₀ hγ₂_pos.le (by norm_num)).mp (by rw [hγ₂_sq]; dsimp [r₂]; linarith),
    fun u A ↦ ?_⟩
  have hprod : r₁ * r₂ = 3 / 8 := by
    dsimp [r₁, r₂]
    calc (6 - Real.sqrt 30) / 4 * ((6 + Real.sqrt 30) / 4)
        = (36 - Real.sqrt 30 ^ 2) / 16 := by ring
      _ = 3 / 8 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hsum : r₁ + r₂ = 3 := by dsimp [r₁, r₂]; ring
  calc 3 * (8 * u ^ 4 - 24 * A * u ^ 2 + 3 * A ^ 2)
      = 24 * (u ^ 4 - (r₁ + r₂) * A * u ^ 2 + (r₁ * r₂) * A ^ 2) := by
          rw [hsum, hprod]; ring
    _ = 24 * (u ^ 2 - r₁ * A) * (u ^ 2 - r₂ * A) := by ring

private lemma sliceXY3_four_outer_bounds {ρ : Euclid3 → ℝ} {M x y z r₁ r₂ γ₁ γ₂ : ℝ}
    (hM1 : 1 ≤ M) (hρ_cont : Continuous ρ) (hρ_supp : HasCompactSupport ρ)
    (hρ_nn : ∀ q, 0 ≤ ρ q) (hρ_ne : ρ ≠ 0) (hKM : tsupport ρ ⊆ Metric.ball 0 M)
    (hs : 8 * (3 * M + 1) + 10 < ‖vec2 x y‖)
    (hγ₁_pos : 0 < γ₁) (hγ₂_pos : 0 < γ₂) (hγ₁_sq : γ₁ ^ 2 = r₁) (hγ₂_sq : γ₂ ^ 2 = r₂)
    (hγ₁_lt_half : γ₁ < 1 / 2) (hγ₂_gt : 3 / 2 < γ₂) (hγ₂_lt2 : γ₂ < 2)
    (hfact : ∀ u A : ℝ, 3 * (8 * u ^ 4 - 24 * A * u ^ 2 + 3 * A ^ 2) =
      24 * (u ^ 2 - r₁ * A) * (u ^ 2 - r₂ * A))
    (h0 : ∫ q in tsupport ρ, ρ q *
      iteratedDeriv 4 (invSqrtQuad1D (q 2) ((x - q 0) ^ 2 + (y - q 1) ^ 2)) z = 0) :
    γ₁ * ‖vec2 x y‖ - (3 * M + 1) < |z| ∧ |z| < γ₂ * ‖vec2 x y‖ + (3 * M + 1) := by
  let B : ℝ := 3 * M + 1
  let s : ℝ := ‖vec2 x y‖
  have hsM : M < s := by dsimp [s]; linarith
  obtain ⟨hσ_bds, hpos, _⟩ := sliceXY3_iteratedDeriv_integral hρ_cont hρ_supp hKM hsM
  have hK_meas : MeasurableSet (tsupport ρ) := (isClosed_tsupport _).measurableSet
  constructor
  · by_contra hle; push Not at hle
    have hnum_c : Continuous (fun q : Euclid3 ↦
        24 * (r₁ * ((x - q 0) ^ 2 + (y - q 1) ^ 2) - (z - q 2) ^ 2) *
          (r₂ * ((x - q 0) ^ 2 + (y - q 1) ^ 2) - (z - q 2) ^ 2)) := by
      have haq : Continuous (fun q : Euclid3 ↦ (x - q 0) ^ 2 + (y - q 1) ^ 2) :=
        ((continuous_const.sub (PiLp.continuous_apply 2 _ 0)).pow 2).add
          ((continuous_const.sub (PiLp.continuous_apply 2 _ 1)).pow 2)
      have hzq : Continuous (fun q : Euclid3 ↦ (z - q 2) ^ 2) :=
        (continuous_const.sub (PiLp.continuous_apply 2 _ 2)).pow 2
      exact (continuous_const.mul ((continuous_const.mul haq).sub hzq)).mul
        ((continuous_const.mul haq).sub hzq)
    have hp := integral_mul_quad3_rpow_pos hρ_cont hρ_supp hρ_nn hρ_ne
      (x := x) (y := y) (z := z) (M := M) (r := -(9 / 2 : ℝ)) (m := 24) (by norm_num) hKM
      (hpos z) hnum_c (fun q hq ↦ by
        obtain ⟨σ, hσ_nn, hσ_sq, hσ_lb, _, hq2⟩ :
            ∃ σ ≥ 0, σ ^ 2 = (x - q 0) ^ 2 + (y - q 1) ^ 2 ∧
              s - M < σ ∧ σ < s + M ∧ |q 2| < M :=
          ⟨_, Real.sqrt_nonneg _, Real.sq_sqrt (by positivity), hσ_bds q hq⟩
        have hu1 : |z - q 2| + 1 ≤ γ₁ * σ := by
          have h1 : |z - q 2| < |z| + M := (abs_sub z (q 2)).trans_lt (by linarith)
          have h2 : γ₁ * (s - M) < γ₁ * σ := mul_lt_mul_of_pos_left hσ_lb hγ₁_pos
          have h3 : γ₁ * M < M := mul_lt_of_lt_one_left (by linarith) (by linarith)
          dsimp [B, s] at hle h2 ⊢; linarith
        have hu2 : |z - q 2| + 1 ≤ γ₂ * σ :=
          hu1.trans (mul_le_mul_of_nonneg_right (by linarith) hσ_nn)
        have hf1 : 1 ≤ r₁ * σ ^ 2 - (z - q 2) ^ 2 := by
          have hsq := pow_le_pow_left₀ (by positivity) hu1 2
          rw [add_sq, sq_abs, mul_pow, hγ₁_sq] at hsq
          have hnn : 0 ≤ 2 * |z - q 2| * 1 := by positivity
          linarith
        have hf2 : 1 ≤ r₂ * σ ^ 2 - (z - q 2) ^ 2 := by
          have hsq := pow_le_pow_left₀ (by positivity) hu2 2
          rw [add_sq, sq_abs, mul_pow, hγ₂_sq] at hsq
          have hnn : 0 ≤ 2 * |z - q 2| * 1 := by positivity
          linarith
        dsimp only; rw [← hσ_sq, mul_assoc]
        calc (24 : ℝ) = 24 * (1 * 1) := by norm_num
          _ ≤ 24 * ((r₁ * σ ^ 2 - (z - q 2) ^ 2) * (r₂ * σ ^ 2 - (z - q 2) ^ 2)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hf1 hf2 zero_le_one (by linarith))
                (by norm_num)) (by norm_num)
    have heq : EqOn (fun q ↦ ρ q *
        iteratedDeriv 4 (invSqrtQuad1D (q 2) ((x - q 0) ^ 2 + (y - q 1) ^ 2)) z)
        (fun q ↦ ρ q * ((24 * (r₁ * ((x - q 0) ^ 2 + (y - q 1) ^ 2) - (z - q 2) ^ 2) *
          (r₂ * ((x - q 0) ^ 2 + (y - q 1) ^ 2) - (z - q 2) ^ 2)) *
          ((z - q 2) ^ 2 + ((x - q 0) ^ 2 + (y - q 1) ^ 2)) ^ (-(9 / 2 : ℝ))))
        (tsupport ρ) := fun q hq ↦ by
      dsimp only; rw [(iteratedDeriv_invSqrtQuad1D (hpos z q hq)).2.2.2, hfact]; ring
    rw [setIntegral_congr_fun hK_meas heq] at h0; linarith
  · by_contra hge; push Not at hge
    have hnum_c : Continuous (fun q : Euclid3 ↦
        24 * ((z - q 2) ^ 2 - r₁ * ((x - q 0) ^ 2 + (y - q 1) ^ 2)) *
          ((z - q 2) ^ 2 - r₂ * ((x - q 0) ^ 2 + (y - q 1) ^ 2))) := by
      have haq : Continuous (fun q : Euclid3 ↦ (x - q 0) ^ 2 + (y - q 1) ^ 2) :=
        ((continuous_const.sub (PiLp.continuous_apply 2 _ 0)).pow 2).add
          ((continuous_const.sub (PiLp.continuous_apply 2 _ 1)).pow 2)
      have hzq : Continuous (fun q : Euclid3 ↦ (z - q 2) ^ 2) :=
        (continuous_const.sub (PiLp.continuous_apply 2 _ 2)).pow 2
      exact (continuous_const.mul (hzq.sub (continuous_const.mul haq))).mul
        (hzq.sub (continuous_const.mul haq))
    have hp := integral_mul_quad3_rpow_pos hρ_cont hρ_supp hρ_nn hρ_ne
      (x := x) (y := y) (z := z) (M := M) (r := -(9 / 2 : ℝ)) (m := 24) (by norm_num) hKM
      (hpos z) hnum_c (fun q hq ↦ by
        obtain ⟨σ, hσ_nn, hσ_sq, _, hσ_ub, hq2⟩ :
            ∃ σ ≥ 0, σ ^ 2 = (x - q 0) ^ 2 + (y - q 1) ^ 2 ∧
              s - M < σ ∧ σ < s + M ∧ |q 2| < M :=
          ⟨_, Real.sqrt_nonneg _, Real.sq_sqrt (by positivity), hσ_bds q hq⟩
        have hu2 : γ₂ * σ + 1 ≤ |z - q 2| := by
          have h1 : |z| - M < |z - q 2| := by linarith [abs_sub_abs_le_abs_sub z (q 2)]
          have h2 : γ₂ * σ < γ₂ * (s + M) := mul_lt_mul_of_pos_left hσ_ub hγ₂_pos
          have h3 : γ₂ * M < 2 * M := mul_lt_mul_of_pos_right hγ₂_lt2 (by linarith)
          dsimp [B, s] at hge h2 ⊢; linarith
        have hu1 : γ₁ * σ + 1 ≤ |z - q 2| := by
          have : γ₁ * σ ≤ γ₂ * σ := mul_le_mul_of_nonneg_right (by linarith) hσ_nn
          linarith
        have hf2 : 1 ≤ (z - q 2) ^ 2 - r₂ * σ ^ 2 := by
          have hsq := pow_le_pow_left₀ (by positivity) hu2 2
          rw [add_sq, mul_pow, hγ₂_sq, sq_abs] at hsq
          have hnn : 0 ≤ 2 * (γ₂ * σ) * 1 := by positivity
          linarith
        have hf1 : 1 ≤ (z - q 2) ^ 2 - r₁ * σ ^ 2 := by
          have hsq := pow_le_pow_left₀ (by positivity) hu1 2
          rw [add_sq, mul_pow, hγ₁_sq, sq_abs] at hsq
          have hnn : 0 ≤ 2 * (γ₁ * σ) * 1 := by positivity
          linarith
        dsimp only; rw [← hσ_sq, mul_assoc]
        calc (24 : ℝ) = 24 * (1 * 1) := by norm_num
          _ ≤ 24 * (((z - q 2) ^ 2 - r₁ * σ ^ 2) * ((z - q 2) ^ 2 - r₂ * σ ^ 2)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hf1 hf2 zero_le_one (by linarith))
                (by norm_num)) (by norm_num)
    have heq : EqOn (fun q ↦ ρ q *
        iteratedDeriv 4 (invSqrtQuad1D (q 2) ((x - q 0) ^ 2 + (y - q 1) ^ 2)) z)
        (fun q ↦ ρ q * ((24 * ((z - q 2) ^ 2 - r₁ * ((x - q 0) ^ 2 + (y - q 1) ^ 2)) *
          ((z - q 2) ^ 2 - r₂ * ((x - q 0) ^ 2 + (y - q 1) ^ 2))) *
          ((z - q 2) ^ 2 + ((x - q 0) ^ 2 + (y - q 1) ^ 2)) ^ (-(9 / 2 : ℝ))))
        (tsupport ρ) := fun q hq ↦ by
      dsimp only; rw [(iteratedDeriv_invSqrtQuad1D (hpos z q hq)).2.2.2, hfact]
    rw [setIntegral_congr_fun hK_meas heq] at h0; linarith

private lemma sliceXY3_zero_bounds_four {ρ : Euclid3 → ℝ} {W : Set Euclid3} {M x y : ℝ}
    (hM1 : 1 ≤ M) (hρ_cont : Continuous ρ) (hρ_supp : HasCompactSupport ρ)
    (hρ_nn : ∀ q, 0 ≤ ρ q) (hρ_ne : ρ ≠ 0) (hKM : tsupport ρ ⊆ Metric.ball 0 M)
    (hs : 8 * (3 * M + 1) + 10 < ‖vec2 x y‖) :
    InBoundedIntervals 4 (8 * (3 * M + 1))
      {z ∈ (sliceSetXY3 W x y)ᶜ | iteratedDeriv 4 (sliceXY3 (newtonianPotential3D ρ) x y) z = 0} :=
  by
  let B : ℝ := 3 * M + 1
  let s : ℝ := ‖vec2 x y‖
  have hsM : M < s := by dsimp [s]; linarith
  obtain ⟨hσ_bds, hpos, hiter_eq⟩ := sliceXY3_iteratedDeriv_integral hρ_cont hρ_supp hKM hsM
  have hK_meas : MeasurableSet (tsupport ρ) := (isClosed_tsupport _).measurableSet
  obtain ⟨r₁, r₂, γ₁, γ₂, _, _, hγ₁_pos, hγ₂_pos, hγ₁_sq, hγ₂_sq,
    hγ₁_lt_half, hγ₂_gt, hγ₂_lt2, hfact⟩ := quartic_invSqrt_roots
  refine inBoundedIntervals_of_four (c₁ := γ₁ * s) (c₂ := γ₂ * s) (by positivity : 0 ≤ B)
    le_rfl fun z hz ↦ ?_
  have h0 := hz.2; rw [hiter_eq 4 z] at h0
  obtain ⟨hnot_low, hnot_high⟩ := sliceXY3_four_outer_bounds hM1 hρ_cont hρ_supp hρ_nn hρ_ne hKM
    hs hγ₁_pos hγ₂_pos hγ₁_sq hγ₂_sq hγ₁_lt_half hγ₂_gt hγ₂_lt2 hfact h0
  by_cases hmid1 : |z| < γ₁ * s + B
  · rcases le_or_gt 0 z with hznn | hzneg
    · rw [abs_of_nonneg hznn] at hnot_low hmid1
      exact Or.inl (Or.inl ⟨hnot_low, hmid1⟩)
    · rw [abs_of_neg hzneg] at hnot_low hmid1
      exact Or.inl (Or.inr ⟨by linarith, by linarith⟩)
  push Not at hmid1
  have hmid2 : γ₂ * s - B < |z| := by
    by_contra hle; push Not at hle
    have hnum_c : Continuous (fun q : Euclid3 ↦
        24 * ((z - q 2) ^ 2 - r₁ * ((x - q 0) ^ 2 + (y - q 1) ^ 2)) *
          (r₂ * ((x - q 0) ^ 2 + (y - q 1) ^ 2) - (z - q 2) ^ 2)) := by
      let aq : Euclid3 → ℝ := fun q ↦ (x - q 0) ^ 2 + (y - q 1) ^ 2
      have haq : Continuous aq :=
        ((continuous_const.sub (PiLp.continuous_apply 2 _ 0)).pow 2).add
          ((continuous_const.sub (PiLp.continuous_apply 2 _ 1)).pow 2)
      have hzq : Continuous (fun q : Euclid3 ↦ (z - q 2) ^ 2) :=
        (continuous_const.sub (PiLp.continuous_apply 2 _ 2)).pow 2
      exact (continuous_const.mul (hzq.sub (continuous_const.mul haq))).mul
        ((continuous_const.mul haq).sub hzq)
    have hp := integral_mul_quad3_rpow_pos hρ_cont hρ_supp hρ_nn hρ_ne
      (x := x) (y := y) (z := z) (M := M) (r := -(9 / 2 : ℝ)) (m := 24) (by norm_num) hKM
      (hpos z) hnum_c (fun q hq ↦ by
        obtain ⟨σ, hσ_nn, hσ_sq, hσ_lb, hσ_ub, hq2⟩ :
            ∃ σ ≥ 0, σ ^ 2 = (x - q 0) ^ 2 + (y - q 1) ^ 2 ∧
              s - M < σ ∧ σ < s + M ∧ |q 2| < M :=
          ⟨_, Real.sqrt_nonneg _, Real.sq_sqrt (by positivity), hσ_bds q hq⟩
        have hu1 : γ₁ * σ + 1 ≤ |z - q 2| := by
          have h1 : |z| - M < |z - q 2| := by linarith [abs_sub_abs_le_abs_sub z (q 2)]
          have h2 : γ₁ * σ < γ₁ * (s + M) := mul_lt_mul_of_pos_left hσ_ub hγ₁_pos
          have h3 : γ₁ * M < M := by nlinarith
          dsimp [B, s] at hmid1 h2 ⊢; linarith
        have hu2 : |z - q 2| + 1 ≤ γ₂ * σ := by
          have h1 : |z - q 2| < |z| + M := (abs_sub z (q 2)).trans_lt (by linarith)
          have h2 : γ₂ * (s - M) < γ₂ * σ := mul_lt_mul_of_pos_left hσ_lb hγ₂_pos
          have h3 : γ₂ * M < 2 * M := by nlinarith
          dsimp [B, s] at hle h2 ⊢; linarith
        have hf1 : 1 ≤ (z - q 2) ^ 2 - r₁ * σ ^ 2 := by
          have hsq := pow_le_pow_left₀ (by positivity) hu1 2
          rw [add_sq, mul_pow, hγ₁_sq, sq_abs] at hsq
          have hnn : 0 ≤ 2 * (γ₁ * σ) * 1 := by positivity
          linarith
        have hf2 : 1 ≤ r₂ * σ ^ 2 - (z - q 2) ^ 2 := by
          have hsq := pow_le_pow_left₀ (by positivity) hu2 2
          rw [add_sq, sq_abs, mul_pow, hγ₂_sq] at hsq
          have hnn : 0 ≤ 2 * |z - q 2| * 1 := by positivity
          linarith
        dsimp only; rw [← hσ_sq, mul_assoc]
        calc (24 : ℝ) = 24 * (1 * 1) := by norm_num
          _ ≤ 24 * (((z - q 2) ^ 2 - r₁ * σ ^ 2) * (r₂ * σ ^ 2 - (z - q 2) ^ 2)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hf1 hf2 zero_le_one (by linarith))
                (by norm_num)) (by norm_num)
    have heq : EqOn (fun q ↦ ρ q *
        iteratedDeriv 4 (invSqrtQuad1D (q 2) ((x - q 0) ^ 2 + (y - q 1) ^ 2)) z)
        (fun q ↦ -(ρ q * ((24 * ((z - q 2) ^ 2 - r₁ * ((x - q 0) ^ 2 + (y - q 1) ^ 2)) *
          (r₂ * ((x - q 0) ^ 2 + (y - q 1) ^ 2) - (z - q 2) ^ 2)) *
          ((z - q 2) ^ 2 + ((x - q 0) ^ 2 + (y - q 1) ^ 2)) ^ (-(9 / 2 : ℝ)))))
        (tsupport ρ) := fun q hq ↦ by
      dsimp only; rw [(iteratedDeriv_invSqrtQuad1D (hpos z q hq)).2.2.2, hfact]; ring
    rw [setIntegral_congr_fun hK_meas heq, integral_neg] at h0; linarith
  rcases le_or_gt 0 z with hznn | hzneg
  · rw [abs_of_nonneg hznn] at hmid2 hnot_high
    exact Or.inr (Or.inl ⟨hmid2, hnot_high⟩)
  · rw [abs_of_neg hzneg] at hmid2 hnot_high
    exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

/-- Zero-interval localization for `sliceXY3 (newtonianPotential3D ρ) x y` up to order `4`. -/
lemma sliceXY3_zero_bounds_newtonianPotential3D {ρ : Euclid3 → ℝ} {W : Set Euclid3}
    (hρ_cont : Continuous ρ) (hρ_supp : HasCompactSupport ρ)
    (hρ_nn : ∀ q, 0 ≤ ρ q) (hρ_ne : ρ ≠ 0) (hWb : Bornology.IsBounded W) (hKW : tsupport ρ ⊆ W) :
    ∃ R₀ > 0, ∃ B > 0,
      (∀ x y : ℝ, R₀ < ‖vec2 x y‖ → ∀ k ≤ 2, ∃ a ≥ 0, ∃ L ∈ Ioc 0 B,
        {z ∈ (sliceSetXY3 W x y)ᶜ | iteratedDeriv k (sliceXY3 (newtonianPotential3D ρ) x y) z = 0}
          ⊆ Ioo (a - L) (a + L) ∪ Ioo (-a - L) (-a + L)) ∧
      (∀ x y : ℝ, R₀ < ‖vec2 x y‖ → ∀ m ≤ 4,
        InBoundedIntervals 4 (8 * B)
          {z ∈ (sliceSetXY3 W x y)ᶜ |
            iteratedDeriv m (sliceXY3 (newtonianPotential3D ρ) x y) z = 0}) := by
  obtain ⟨M₀, hWM₀⟩ := hWb.subset_ball 0
  let M : ℝ := max M₀ 1
  have hM1 : 1 ≤ M := le_max_right _ _
  have hKM : tsupport ρ ⊆ Metric.ball 0 M := hKW.trans fun q hq ↦ by
    have hlt : ‖q‖ < M₀ := by simpa [Metric.mem_ball, dist_zero_right] using hWM₀ hq
    rw [Metric.mem_ball, dist_zero_right]; exact lt_of_lt_of_le hlt (le_max_left M₀ 1)
  refine ⟨8 * (3 * M + 1) + 10, by positivity, 3 * M + 1, by positivity,
    fun x y hs k hk ↦ sliceXY3_zero_bounds_le_two hM1 hρ_cont hρ_supp hρ_nn hρ_ne hKM hs hk,
    fun x y hs m hm ↦ ?_⟩
  rcases (by omega : m ≤ 2 ∨ m = 3 ∨ m = 4) with hm2 | rfl | rfl
  · obtain ⟨a, _, L, ⟨hL0, hLB⟩, hsub⟩ :=
      sliceXY3_zero_bounds_le_two (W := W) hM1 hρ_cont hρ_supp hρ_nn hρ_ne hKM hs hm2
    exact inBoundedIntervals_of_four (c₁ := a) (c₂ := a) hL0.le (by linarith)
      fun z hz ↦ Or.inl (hsub hz)
  · exact sliceXY3_zero_bounds_three hM1 hρ_cont hρ_supp hρ_nn hρ_ne hKM hs
  · exact sliceXY3_zero_bounds_four hM1 hρ_cont hρ_supp hρ_nn hρ_ne hKM hs

end Papers.arxiv_2403_09584
