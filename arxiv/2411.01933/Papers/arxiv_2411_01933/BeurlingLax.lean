/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filippo Bracci, Eva A. Gallardo-Gutiérrez,
   "Invariant subspaces for finite index shifts in Hardy spaces", arXiv:2411.01933,
   https://arxiv.org/abs/2411.01933. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2411_01933.Preliminaries

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Analysis.Fourier.Uniqueness

/-!
# The Beurling–Lax Matrix of a Shift-Invariant Subspace

$S$-inner operators, the Beurling–Lax theorem on finite direct sums $\mathbb{H} =
\bigoplus_{j=1}^d H^2(\mathbb{D})$, the Beurling–Lax matrix representation (Proposition 5.1,
Definition 5.4), density of $\mathbb{H}_\infty$-intersections (Corollary 5.2), and closure of
outer multiples (Proposition 5.3) for Bracci and Gallardo-Gutiérrez, *Invariant subspaces for
finite index shifts in Hardy spaces*, `arXiv:2411.01933` (Section 5).

## Main declarations

- `Papers.arxiv_2411_01933.IsSInnerOp`: $S$-inner operators on `HardySum d`.
- `Papers.arxiv_2411_01933.exists_isSInnerOp`: the Beurling–Lax theorem on `HardySum d`.
- `Papers.arxiv_2411_01933.matrixRow`, `Papers.arxiv_2411_01933.rowSpanClosure`,
  `Papers.arxiv_2411_01933.IsBeurlingLaxMatrix`: Beurling–Lax matrix (Definition 5.4).
- `Papers.arxiv_2411_01933.exists_isBeurlingLaxMatrix`,
  `Papers.arxiv_2411_01933.exists_beurlingLax_matrix`: Proposition 5.1.
- `Papers.arxiv_2411_01933.le_iff_inf_hInftySubmodule_le`: Corollary 5.2.
- `Papers.arxiv_2411_01933.mul_hInfty_mem_of_isShiftInvariant`,
  `Papers.arxiv_2411_01933.map_mulOp_le_of_isShiftInvariant`,
  `Papers.arxiv_2411_01933.topologicalClosure_map_mulOp_outer`: Proposition 5.3.
-/

public section
noncomputable section

namespace Papers.arxiv_2411_01933

open Complex DeBrangesRovnyak Filter MeasureTheory Metric Set Submodule TauCeti Topology
open scoped ENNReal InnerProductSpace NNReal

/-! ### 1. $S$-inner operators -/

/-- A bounded linear operator $Q : \mathbb{H} \to \mathbb{H}$ is an *$S$-inner operator* with
range $M$ if $Q$ commutes with the shift $S$, has range $M$, both $\ker Q$ and $(\ker Q)^\perp$
are closed and $S$-invariant, and $Q$ is an isometry on $(\ker Q)^\perp$. -/
def IsSInnerOp {d : ℕ} (Q : HardySum d →L[ℂ] HardySum d)
    (M : Submodule ℂ (HardySum d)) : Prop :=
  Q ∘L shiftOp d = shiftOp d ∘L Q ∧
    LinearMap.range Q.toLinearMap = M ∧
    IsShiftInvariant (LinearMap.ker Q.toLinearMap) ∧
    IsShiftInvariant (LinearMap.ker Q.toLinearMap)ᗮ ∧
    ∀ x ∈ (LinearMap.ker Q.toLinearMap)ᗮ, ‖Q x‖ = ‖x‖

/-- Explicit propositional formula for `IsSInnerOp`. -/
theorem isSInnerOp_def {d : ℕ} (Q : HardySum d →L[ℂ] HardySum d)
    (M : Submodule ℂ (HardySum d)) :
    IsSInnerOp Q M =
      (Q ∘L shiftOp d = shiftOp d ∘L Q ∧
        LinearMap.range Q.toLinearMap = M ∧
        IsShiftInvariant (LinearMap.ker Q.toLinearMap) ∧
        IsShiftInvariant (LinearMap.ker Q.toLinearMap)ᗮ ∧
        ∀ x ∈ (LinearMap.ker Q.toLinearMap)ᗮ, ‖Q x‖ = ‖x‖) := by rfl

@[simp] theorem isSInnerOp_iff {d : ℕ} {Q : HardySum d →L[ℂ] HardySum d}
    {M : Submodule ℂ (HardySum d)} :
    IsSInnerOp Q M ↔
      Q ∘L shiftOp d = shiftOp d ∘L Q ∧
        LinearMap.range Q.toLinearMap = M ∧
        IsShiftInvariant (LinearMap.ker Q.toLinearMap) ∧
        IsShiftInvariant (LinearMap.ker Q.toLinearMap)ᗮ ∧
        ∀ x ∈ (LinearMap.ker Q.toLinearMap)ᗮ, ‖Q x‖ = ‖x‖ := by rfl

/-- Every $S$-inner operator is a contraction: $\|Q F\| \le \|F\|$ for all $F \in \mathbb{H}$. -/
theorem IsSInnerOp.norm_le {d : ℕ} {Q : HardySum d →L[ℂ] HardySum d}
    {M : Submodule ℂ (HardySum d)} (hQ : IsSInnerOp Q M) (F : HardySum d) :
    ‖Q F‖ ≤ ‖F‖ := by
  have hcl : IsClosed ((LinearMap.ker Q.toLinearMap : Submodule ℂ (HardySum d)) :
      Set (HardySum d)) := (isShiftInvariant_iff.mp hQ.2.2.1).1
  have : CompleteSpace ↥(LinearMap.ker Q.toLinearMap) := hcl.completeSpace_coe
  set K := LinearMap.ker Q.toLinearMap
  have hsplit : K.starProjection F + Kᗮ.starProjection F = F :=
    Submodule.starProjection_add_starProjection_orthogonal (K := K) F
  have hQker : Q (K.starProjection F) = 0 :=
    LinearMap.mem_ker.mp (Submodule.starProjection_apply_mem K F)
  have hQF : Q F = Q (Kᗮ.starProjection F) := by
    calc Q F = Q (K.starProjection F + Kᗮ.starProjection F) := by rw [hsplit]
      _ = Q (K.starProjection F) + Q (Kᗮ.starProjection F) := map_add Q _ _
      _ = Q (Kᗮ.starProjection F) := by rw [hQker, zero_add]
  rw [hQF, hQ.2.2.2.2 _ (Submodule.starProjection_apply_mem Kᗮ F)]
  exact Submodule.norm_starProjection_apply_le Kᗮ F

/-! ### 2. Beurling–Lax Theorem on `HardySum d` -/

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)
private abbrev L2T := Lp ℂ 2 μT
private abbrev LinfT := Lp ℂ ∞ μT

private lemma isShiftInvariant_pow {d : ℕ} {M : Submodule ℂ (HardySum d)}
    (hM : IsShiftInvariant M) (n : ℕ) {F : HardySum d} (hF : F ∈ M) :
    (shiftOp d ^ n) F ∈ M := by
  induction n with
  | zero => simpa using hF
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact (isShiftInvariant_iff.mp hM).2 _ ih

private def projHardy (d : ℕ) (k : Fin d) : HardySum d →L[ℂ] TauCeti.HardySpace :=
  PiLp.proj 2 (fun _ : Fin d ↦ TauCeti.HardySpace) k

private lemma analyticToeplitz_comp_hardyShift_pow (g : HInfty) (n : ℕ) :
    DeBrangesRovnyak.analyticToeplitz g ∘L (TauCeti.hardyShift ^ n) =
      (TauCeti.hardyShift ^ n) ∘L DeBrangesRovnyak.analyticToeplitz g := by
  induction n with
  | zero =>
    refine ContinuousLinearMap.ext fun f ↦ ?_
    simp
  | succ n ih =>
    refine ContinuousLinearMap.ext fun f ↦ ?_
    calc DeBrangesRovnyak.analyticToeplitz g ((TauCeti.hardyShift ^ (n + 1)) f)
        = DeBrangesRovnyak.analyticToeplitz g (TauCeti.hardyShift ((TauCeti.hardyShift ^ n) f)) :=
          by rw [pow_succ', mul_apply_eq_comp]
      _ = TauCeti.hardyShift (DeBrangesRovnyak.analyticToeplitz g ((TauCeti.hardyShift ^ n) f)) :=
          congrArg (fun T : HardySpace →L[ℂ] HardySpace ↦ T _)
            (analyticToeplitz_comm_hardyShift g)
      _ = TauCeti.hardyShift ((TauCeti.hardyShift ^ n) (DeBrangesRovnyak.analyticToeplitz g f)) :=
          congrArg TauCeti.hardyShift (congrArg (fun T : HardySpace →L[ℂ] HardySpace ↦ T f) ih)
      _ = (TauCeti.hardyShift ^ (n + 1)) (DeBrangesRovnyak.analyticToeplitz g f) := by
          rw [pow_succ', mul_apply_eq_comp]

private lemma shiftOp_pow_comm {d : ℕ} {Q : HardySum d →L[ℂ] HardySum d}
    (hcomm : Q ∘L shiftOp d = shiftOp d ∘L Q) (n : ℕ) :
    Q ∘L (shiftOp d ^ n) = (shiftOp d ^ n) ∘L Q := by
  induction n with
  | zero =>
    refine ContinuousLinearMap.ext fun F ↦ ?_
    simp
  | succ n ih =>
    refine ContinuousLinearMap.ext fun F ↦ ?_
    calc Q ((shiftOp d ^ (n + 1)) F)
        = Q (shiftOp d ((shiftOp d ^ n) F)) := by
          rw [pow_succ', mul_apply_eq_comp]
      _ = shiftOp d (Q ((shiftOp d ^ n) F)) :=
          congrArg (fun T : HardySum d →L[ℂ] HardySum d ↦ T _) hcomm
      _ = shiftOp d ((shiftOp d ^ n) (Q F)) :=
          congrArg (shiftOp d) (congrArg (fun T : HardySum d →L[ℂ] HardySum d ↦ T F) ih)
      _ = (shiftOp d ^ (n + 1)) (Q F) := by
          rw [pow_succ', mul_apply_eq_comp]

private lemma integrable_finset_sum' {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have h2 : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact (h1.add h2).congr (Eventually.of_forall fun x ↦ by simp [Finset.sum_insert ha])

private lemma integral_finset_sum' {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have h2 : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
      integrable_finset_sum' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [integral_add h1 h2, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma inner_hardyShift_pow_eq (x y : TauCeti.HardySpace) (n : ℕ) :
    ⟪x, (TauCeti.hardyShift ^ n) y⟫_ℂ =
      ∫ t : UnitAddCircle, fourier (T := 1) (n : ℤ) t •
        (star ((x : L2T) t) * (y : L2T) t) ∂μT := by
  change ⟪(x : L2T), (((TauCeti.hardyShift ^ n) y : TauCeti.HardySpace) : L2T)⟫_ℂ = _
  rw [L2.inner_def, TauCeti.hardyShift_pow, coe_toeplitz_fourierLp_natCast_apply]
  refine integral_congr_ae <| (coeFn_fourierLp_smul (n : ℤ) (y : L2T)).mono fun t ht ↦ ?_
  dsimp only
  rw [ht, RCLike.inner_apply, smul_eq_mul, RCLike.star_def]
  ring

private lemma inner_shiftOp_pow_eq {d : ℕ} (x y : HardySum d) (n : ℕ) :
    ⟪x, (shiftOp d ^ n) y⟫_ℂ =
      ∫ t : UnitAddCircle, fourier (T := 1) (n : ℤ) t •
        (∑ m : Fin d, star (((x.ofLp m : TauCeti.HardySpace) : L2T) t) *
          (((y.ofLp m : TauCeti.HardySpace) : L2T) t)) ∂μT := by
  rw [PiLp.inner_apply]
  have hterm (m : Fin d) : ⟪x.ofLp m, ((shiftOp d ^ n) y).ofLp m⟫_ℂ =
      ∫ t : UnitAddCircle, fourier (T := 1) (n : ℤ) t •
        (star (((x.ofLp m : TauCeti.HardySpace) : L2T) t) *
          (((y.ofLp m : TauCeti.HardySpace) : L2T) t)) ∂μT := by
    rw [shiftOp_pow_apply, inner_hardyShift_pow_eq]
  simp_rw [hterm]
  rw [← integral_finset_sum']
  · refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [Finset.smul_sum]
  · intro m _
    have hint : Integrable (fun t : UnitAddCircle ↦
        star (((x.ofLp m : TauCeti.HardySpace) : L2T) t) *
          (((y.ofLp m : TauCeti.HardySpace) : L2T) t)) μT :=
      ((Lp.memLp ((x.ofLp m : TauCeti.HardySpace) : L2T)).star.integrable_mul
        (Lp.memLp ((y.ofLp m : TauCeti.HardySpace) : L2T))).congr
          (Eventually.of_forall fun _ ↦ rfl)
    exact hint.fourier_smul _

private lemma ae_sum_star_mul_eq_inner_of_mem_wandering {d : ℕ}
    {M : Submodule ℂ (HardySum d)} (hM : IsShiftInvariant M)
    {x y : HardySum d}
    (hx : x ∈ M ⊓ (M.map (shiftOp d).toLinearMap)ᗮ)
    (hy : y ∈ M ⊓ (M.map (shiftOp d).toLinearMap)ᗮ) :
    (fun t : UnitAddCircle ↦
      ∑ m : Fin d, star (((x.ofLp m : TauCeti.HardySpace) : L2T) t) *
        (((y.ofLp m : TauCeti.HardySpace) : L2T) t)) =ᵐ[μT]
    fun _ ↦ ⟪x, y⟫_ℂ := by
  let g : UnitAddCircle → ℂ := fun t ↦
    ∑ m : Fin d, star (((x.ofLp m : TauCeti.HardySpace) : L2T) t) *
      (((y.ofLp m : TauCeti.HardySpace) : L2T) t)
  have hg_int : Integrable g μT := by
    refine integrable_finset_sum' _ fun m _ ↦ ?_
    exact ((Lp.memLp ((x.ofLp m : TauCeti.HardySpace) : L2T)).star.integrable_mul
      (Lp.memLp ((y.ofLp m : TauCeti.HardySpace) : L2T))).congr
        (Eventually.of_forall fun _ ↦ rfl)
  have horth (u v : HardySum d)
      (hu : u ∈ M ⊓ (M.map (shiftOp d).toLinearMap)ᗮ)
      (hv : v ∈ M ⊓ (M.map (shiftOp d).toLinearMap)ᗮ) (n : ℕ) (hn : 0 < n) :
      ⟪u, (shiftOp d ^ n) v⟫_ℂ = 0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [pow_succ', mul_apply_eq_comp]
    exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ u).mp hu.2 _
      ⟨(shiftOp d ^ k) v, isShiftInvariant_pow hM k hv.1, rfl⟩)
  have hfc_const (k : ℤ) :
      fourierCoeff (fun _ : UnitAddCircle ↦ ⟪x, y⟫_ℂ) k = if k = 0 then ⟪x, y⟫_ℂ else 0 := by
    rw [fourierCoeff]
    by_cases hk : k = 0
    · subst hk
      simp [integral_const, probReal_univ]
    · have h0 : fourierCoeff (fun _ : UnitAddCircle ↦ (1 : ℂ)) k = 0 := by
        rw [show (fun _ : UnitAddCircle ↦ (1 : ℂ)) = ⇑(fourier (T := 1) 0) from
            funext fun _ ↦ by simp,
          congrFun (fourierCoeff_fourier (T := 1) 0) k, Pi.single_apply,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]
      have hmul : fourierCoeff (fun _ : UnitAddCircle ↦ ⟪x, y⟫_ℂ) k =
          ⟪x, y⟫_ℂ * fourierCoeff (fun _ : UnitAddCircle ↦ (1 : ℂ)) k := by
        rw [fourierCoeff, fourierCoeff, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        simp only [smul_eq_mul]; ring
      rw [← fourierCoeff, hmul, h0, mul_zero, ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]
  refine hg_int.ae_eq_of_forall_fourierCoeff_eq (integrable_const _) fun k ↦ ?_
  rw [hfc_const]
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -k)
    have hkn : k = -(n : ℤ) := by omega
    have hn0 : 0 < n := by omega
    rw [ite_eq_right_iff.mpr (by omega), hkn, fourierCoeff, neg_neg]
    have h1 := inner_shiftOp_pow_eq x y n
    rw [← h1]
    exact horth x y hx hy n hn0
  · simp only [↓reduceIte, fourierCoeff, neg_zero, fourier_zero, one_smul]
    have h1 := inner_shiftOp_pow_eq x y 0
    simp only [pow_zero, one_apply_eq_self, Nat.cast_zero, fourier_zero, one_smul] at h1
    exact h1.symm
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk.le
    have hn0 : 0 < n := by omega
    rw [ite_eq_right_iff.mpr (by omega)]
    have hconj : starRingEnd ℂ (fourierCoeff g (n : ℤ)) = ⟪y, (shiftOp d ^ n) x⟫_ℂ := by
      rw [fourierCoeff, ← integral_conj, inner_shiftOp_pow_eq y x n]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      simp only [g, smul_eq_mul, map_mul, map_sum, fourier_neg, RCLike.star_def,
        RingHomCompTriple.comp_apply, RingHom.id_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    rw [horth y x hy hx n hn0, map_eq_zero] at hconj
    exact hconj

private lemma card_le_of_orthonormal_wandering {d : ℕ}
    {M : Submodule ℂ (HardySum d)} (hM : IsShiftInvariant M)
    {ι : Type*} [Fintype ι] (v : ι → HardySum d)
    (hvM : ∀ i, v i ∈ M ⊓ (M.map (shiftOp d).toLinearMap)ᗮ)
    (hv_orth : Orthonormal ℂ v) :
    Fintype.card ι ≤ d := by
  classical
  have hae : ∀ᵐ t ∂μT, ∀ i j : ι,
      ∑ m : Fin d, star ((((v i).ofLp m : TauCeti.HardySpace) : L2T) t) *
        ((((v j).ofLp m : TauCeti.HardySpace) : L2T) t) = if i = j then 1 else 0 := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    filter_upwards [ae_sum_star_mul_eq_inner_of_mem_wandering hM (hvM i) (hvM j)] with t ht
    rw [ht, orthonormal_iff_ite.mp hv_orth i j]
  obtain ⟨t, ht⟩ := hae.exists
  let u : ι → (Fin d → ℂ) := fun i m ↦ (((v i).ofLp m : TauCeti.HardySpace) : L2T) t
  have hli : LinearIndependent ℂ u := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have h0 : ∑ m : Fin d, star (u j m) * (∑ i : ι, c i * u i m) = 0 := by
      have hfm (m : Fin d) : ∑ i : ι, c i * u i m = 0 := by
        have := congrFun hc m
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
      simp [hfm]
    have hcalc : ∑ m : Fin d, star (u j m) * (∑ i : ι, c i * u i m) = c j := by
      calc ∑ m : Fin d, star (u j m) * (∑ i : ι, c i * u i m)
          = ∑ m : Fin d, ∑ i : ι, c i * (star (u j m) * u i m) := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = ∑ i : ι, c i * (∑ m : Fin d, star (u j m) * u i m) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum]
        _ = ∑ i : ι, c i * (if j = i then (1 : ℂ) else 0) := by
            refine Finset.sum_congr rfl fun i _ ↦ by rw [ht j i]
        _ = c j := by simp
    rw [← hcalc, h0]
  have hle := hli.fintype_card_le_finrank
  simpa [Module.finrank_fin_fun] using hle

private lemma lift_wandering_coord {d : ℕ} {M : Submodule ℂ (HardySum d)}
    (hM : IsShiftInvariant M) {v : HardySum d}
    (hvM : v ∈ M ⊓ (M.map (shiftOp d).toLinearMap)ᗮ) (hv_norm : ‖v‖ = 1) (k : Fin d) :
    ∃ a : HInfty, ‖a‖ ≤ 1 ∧
      ((Complex.hInftyBoundaryEquiv a : LinfT) : UnitAddCircle → ℂ) =ᵐ[μT]
        ((v.ofLp k : TauCeti.HardySpace) : L2T) ∧
      hInftyToHardy a = v.ofLp k := by
  have hae_sum : ∀ᵐ t ∂μT, ∑ m : Fin d, ‖((v.ofLp m : TauCeti.HardySpace) : L2T) t‖ ^ 2 = 1 := by
    filter_upwards [ae_sum_star_mul_eq_inner_of_mem_wandering hM hvM hvM] with t ht
    have h1 : ⟪v, v⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hv_norm]; simp
    rw [h1] at ht
    have h2 : ∑ m : Fin d, ((‖((v.ofLp m : TauCeti.HardySpace) : L2T) t‖ ^ 2 : ℝ) : ℂ) = 1 := by
      refine (Finset.sum_congr rfl fun m _ ↦ ?_).symm.trans ht
      rw [RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
    exact_mod_cast (by simpa [Complex.ofReal_sum] using h2 :
      ((∑ m : Fin d, ‖((v.ofLp m : TauCeti.HardySpace) : L2T) t‖ ^ 2 : ℝ) : ℂ) = (1 : ℝ))
  have hae_le : ∀ᵐ t ∂μT, ‖((v.ofLp k : TauCeti.HardySpace) : L2T) t‖ ≤ 1 := by
    filter_upwards [hae_sum] with t ht
    have hsq : ‖((v.ofLp k : TauCeti.HardySpace) : L2T) t‖ ^ 2 ≤ 1 :=
      (Finset.single_le_sum (f := fun m : Fin d ↦
        ‖((v.ofLp m : TauCeti.HardySpace) : L2T) t‖ ^ 2)
        (fun m _ ↦ sq_nonneg _) (Finset.mem_univ k)).trans_eq ht
    nlinarith [norm_nonneg (((v.ofLp k : TauCeti.HardySpace) : L2T) t)]
  have hmemLp : MemLp (((v.ofLp k : TauCeti.HardySpace) : L2T) : UnitAddCircle → ℂ) ∞ μT :=
    memLp_top_of_bound (Lp.aestronglyMeasurable _) 1 hae_le
  let aLinf : LinfT := hmemLp.toLp _
  have ha_ae : (aLinf : UnitAddCircle → ℂ) =ᵐ[μT] ((v.ofLp k : TauCeti.HardySpace) : L2T) :=
    hmemLp.coeFn_toLp
  have ha_alg : aLinf ∈ TauCeti.hardyMultiplierAlgebra := by
    rw [mem_hardyMultiplierAlgebra_iff]
    intro n hn
    rw [congrFun (fourierCoeff_congr_ae ha_ae) n]
    exact HardySpace.fourierCoeff_eq_zero (v.ofLp k) hn
  let a : HInfty := Complex.hInftyBoundaryEquiv.symm ⟨aLinf, ha_alg⟩
  have ha_eq : (Complex.hInftyBoundaryEquiv a : LinfT) = aLinf := by simp [a]
  have ha_norm : ‖a‖ ≤ 1 := by
    rw [← Complex.norm_hInftyBoundaryEquiv a, ha_eq]
    have ha_bd : ∀ᵐ t ∂μT, ‖(aLinf : UnitAddCircle → ℂ) t‖ ≤ 1 := by
      filter_upwards [ha_ae, hae_le] with t ht hle
      rwa [ht]
    simpa using Lp.norm_le_of_ae_bound zero_le_one ha_bd
  have ha_hardy : hInftyToHardy a = v.ofLp k := by
    apply Subtype.ext
    apply Lp.ext
    rw [hInftyToHardy_def, analyticToeplitz_def,
      coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra (Complex.hInftyBoundaryEquiv a).2]
    filter_upwards [Lp.multiplicationOperator_ae (Complex.hInftyBoundaryEquiv a : LinfT)
        ((TauCeti.hardyBasis 0 : TauCeti.HardySpace) : L2T),
      coeFn_fourierLp (T := 1) 2 0, ha_ae] with t ht h0 h2
    rw [ht, coe_hardyBasis, coe_fourierBasis, Nat.cast_zero, h0, fourier_zero,
      smul_eq_mul, mul_one, ha_eq, h2]
  exact ⟨a, ha_norm, ha_eq ▸ ha_ae, ha_hardy⟩

private lemma dense_span_shiftOp_eBasis (d : ℕ) :
    (Submodule.span ℂ {F : HardySum d | ∃ (n : ℕ) (j : Fin d),
      F = (shiftOp d ^ n) (eBasis d j)}).topologicalClosure = ⊤ := by
  let S₀ := (Submodule.span ℂ {F : HardySum d | ∃ (n : ℕ) (j : Fin d),
    F = (shiftOp d ^ n) (eBasis d j)}).topologicalClosure
  rw [eq_top_iff]
  intro F _
  rw [← sum_singleHardy F]
  refine Submodule.sum_mem S₀ fun j _ ↦ ?_
  have hle : (Submodule.span ℂ (Set.range TauCeti.hardyBasis)).topologicalClosure ≤
      S₀.comap (singleHardy d j).toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      ((Submodule.isClosed_topologicalClosure _).preimage (singleHardy d j).continuous)
    rintro _ ⟨n, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    change singleHardy d j (TauCeti.hardyBasis n) ∈ S₀
    have hshift : singleHardy d j (TauCeti.hardyBasis n) = (shiftOp d ^ n) (eBasis d j) := by
      ext k
      rw [shiftOp_pow_apply, eBasis_apply, singleHardy_apply]
      by_cases hk : k = j
      · subst hk; simp
      · simp [hk]
    rw [hshift]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, j, rfl⟩)
  have hmem : F.ofLp j ∈ (Submodule.span ℂ (Set.range TauCeti.hardyBasis)).topologicalClosure := by
    rw [TauCeti.hardyBasis.dense_span]; exact Submodule.mem_top
  exact hle hmem

private lemma lp_coeFn_finset_sum {ι : Type*} (s : Finset ι) (f : ι → L2T) :
    ((∑ i ∈ s, f i : L2T) : UnitAddCircle → ℂ) =ᵐ[μT]
      fun t ↦ ∑ i ∈ s, (f i : UnitAddCircle → ℂ) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero ℂ 2 μT] with t ht
    rw [Finset.sum_empty]
    exact ht
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with t hadd hsum
    simp only [Pi.add_apply] at hadd
    rw [hadd, hsum, Finset.sum_insert ha]

private lemma exists_max_orthonormal_wandering {d : ℕ} {M : Submodule ℂ (HardySum d)}
    (hM : IsShiftInvariant M) :
    ∃ (r : ℕ) (v : Fin r → HardySum d),
      r ≤ d ∧ (∀ i, v i ∈ M ⊓ (M.map (shiftOp d).toLinearMap)ᗮ) ∧ Orthonormal ℂ v ∧
        ∀ w ∈ M ⊓ (M.map (shiftOp d).toLinearMap)ᗮ, w = ∑ i : Fin r, ⟪v i, w⟫_ℂ • v i := by
  classical
  let W : Submodule ℂ (HardySum d) := M ⊓ (M.map (shiftOp d).toLinearMap)ᗮ
  let P : ℕ → Prop := fun k ↦ ∃ v : Fin k → HardySum d, (∀ i, v i ∈ W) ∧ Orthonormal ℂ v
  have hP_le (k : ℕ) (hk : P k) : k ≤ d := by
    rcases hk with ⟨u, huW, hu_orth⟩
    simpa using card_le_of_orthonormal_wandering hM u huW hu_orth
  have hP0 : P 0 :=
    ⟨Fin.elim0, fun i ↦ i.elim0, by rw [orthonormal_iff_ite]; intro i; exact i.elim0⟩
  have hnotP : ∃ m : ℕ, ¬ P m := ⟨d + 1, fun h ↦ by have := hP_le (d + 1) h; omega⟩
  let m : ℕ := Nat.find hnotP
  have hm_not : ¬ P m := Nat.find_spec hnotP
  have hm_ne : m ≠ 0 := fun h0 ↦ hm_not (h0 ▸ hP0)
  let r : ℕ := m - 1
  have hm_eq : r + 1 = m := Nat.sub_add_cancel (Nat.pos_of_ne_zero hm_ne)
  have hPr : P r := by
    by_contra hnr
    exact Nat.find_min hnotP (show r < m by omega) hnr
  have hnotPr1 : ¬ P (r + 1) := hm_eq.symm ▸ hm_not
  rcases hPr with ⟨v, hvW, hv_orth⟩
  refine ⟨r, v, hP_le r ⟨v, hvW, hv_orth⟩, hvW, hv_orth, fun w hw ↦ ?_⟩
  let w' : HardySum d := w - ∑ i : Fin r, ⟪v i, w⟫_ℂ • v i
  have hw'W : w' ∈ W := W.sub_mem hw (Submodule.sum_mem W fun i _ ↦ W.smul_mem _ (hvW i))
  have hw'_orth (j : Fin r) : ⟪v j, w'⟫_ℂ = 0 := by
    dsimp only [w']
    rw [inner_sub_right, inner_sum]
    have hsum : ∑ i : Fin r, ⟪v j, ⟪v i, w⟫_ℂ • v i⟫_ℂ = ⟪v j, w⟫_ℂ := by
      rw [Finset.sum_eq_single j]
      · have hsm : ⟪v j, ⟪v j, w⟫_ℂ • v j⟫_ℂ = ⟪v j, w⟫_ℂ * ⟪v j, v j⟫_ℂ :=
          inner_smul_right (v j) (v j) ⟪v j, w⟫_ℂ
        rw [hsm, orthonormal_iff_ite.mp hv_orth j j]
        simp
      · intro i _ hij
        have hsm : ⟪v j, ⟪v i, w⟫_ℂ • v i⟫_ℂ = ⟪v i, w⟫_ℂ * ⟪v j, v i⟫_ℂ :=
          inner_smul_right (v j) (v i) ⟪v i, w⟫_ℂ
        rw [hsm, orthonormal_iff_ite.mp hv_orth j i,
          ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hij), mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hsum, sub_self]
  have hw'_zero : w' = 0 := by
    by_contra hne
    let u : HardySum d := ((‖w'‖⁻¹ : ℝ) : ℂ) • w'
    have huW : u ∈ W := W.smul_mem _ hw'W
    have hu_norm : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_smul, Complex.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
    have hu_orth (j : Fin r) : ⟪v j, u⟫_ℂ = 0 := by
      have hsm : ⟪v j, u⟫_ℂ = ((‖w'‖⁻¹ : ℝ) : ℂ) * ⟪v j, w'⟫_ℂ :=
        inner_smul_right (v j) w' ((‖w'‖⁻¹ : ℝ) : ℂ)
      rw [hsm, hw'_orth j, mul_zero]
    apply hnotPr1
    refine ⟨Fin.snoc v u, fun i ↦ ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa [Fin.snoc_last] using huW
      · simpa [Fin.snoc_castSucc] using hvW j
    · rw [orthonormal_iff_ite]
      intro i j
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · simp [Fin.snoc_last, inner_self_eq_norm_sq_to_K, hu_norm]
        · have hne' : Fin.last r ≠ j'.castSucc := (Fin.castSucc_ne_last j').symm
          simp [Fin.snoc_last, Fin.snoc_castSucc, hne', inner_eq_zero_symm.mpr (hu_orth j')]
      · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · simp [Fin.snoc_last, Fin.snoc_castSucc, Fin.castSucc_ne_last i', hu_orth i']
        · simp only [Fin.snoc_castSucc, Fin.castSucc_inj]
          exact orthonormal_iff_ite.mp hv_orth i' j'
  exact sub_eq_zero.mp hw'_zero

private lemma range_eq_of_wandering_le {d : ℕ} {M R : Submodule ℂ (HardySum d)}
    (hM : IsShiftInvariant M) (hR : IsShiftInvariant R) (hR_le : R ≤ M)
    (hW_le : M ⊓ (M.map (shiftOp d).toLinearMap)ᗮ ≤ R) :
    R = M := by
  have hM_closed : IsClosed (M : Set (HardySum d)) := (isShiftInvariant_iff.mp hM).1
  have hM_shift : ∀ F ∈ M, shiftOp d F ∈ M := (isShiftInvariant_iff.mp hM).2
  have hR_closed : IsClosed (R : Set (HardySum d)) := (isShiftInvariant_iff.mp hR).1
  let SM : Submodule ℂ (HardySum d) := M.map (shiftOp d).toLinearMap
  have hSM_le : SM ≤ M := by rintro _ ⟨F, hF, rfl⟩; exact hM_shift F hF
  have hSM_closed : IsClosed (SM : Set (HardySum d)) :=
    (isometry_shiftOp d).isClosedEmbedding.isClosedMap _ hM_closed
  have : CompleteSpace ↥SM := hSM_closed.completeSpace_coe
  have : CompleteSpace ↥R := hR_closed.completeSpace_coe
  have hiso_pow (k : ℕ) (u : HardySum d) : ‖(shiftOp d ^ k) u‖ = ‖u‖ := by
    induction k with
    | zero => simp
    | succ k ihk => rw [pow_succ', mul_apply_eq_comp, norm_shiftOp_apply, ihk]
  have hdiv : ∀ (n : ℕ) {x : HardySum d}, x ∈ M ⊓ Rᗮ → ∃ y ∈ M, (shiftOp d ^ n) y = x := by
    intro n
    induction n with
    | zero => intro x hx; exact ⟨x, hx.1, by simp⟩
    | succ n ih =>
      intro x hx
      obtain ⟨y, hyM, hyx⟩ := ih hx
      have hy_split := Submodule.starProjection_add_starProjection_orthogonal (K := SM) y
      set y₁ := SM.starProjection y
      set y₂ := SMᗮ.starProjection y
      have hy₁_SM : y₁ ∈ SM := Submodule.starProjection_apply_mem SM y
      have hy₂_W : y₂ ∈ M ⊓ SMᗮ := by
        refine ⟨?_, Submodule.starProjection_apply_mem SMᗮ y⟩
        have hy₂_eq : y₂ = y - y₁ := by rw [eq_sub_iff_add_eq, add_comm]; exact hy_split
        rw [hy₂_eq]
        exact M.sub_mem hyM (hSM_le hy₁_SM)
      have hSny₂_R : (shiftOp d ^ n) y₂ ∈ R := isShiftInvariant_pow hR n (hW_le hy₂_W)
      have hinner0 : ⟪(shiftOp d ^ n) y₂, x⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal R x).mp hx.2 _ hSny₂_R
      have hinner_orth : ⟪(shiftOp d ^ n) y₂, (shiftOp d ^ n) y₁⟫_ℂ = 0 := by
        have hinner_eq : ⟪(shiftOp d ^ n) y₂, (shiftOp d ^ n) y₁⟫_ℂ = ⟪y₂, y₁⟫_ℂ := by
          rw [inner_eq_sum_norm_sq_div_four, inner_eq_sum_norm_sq_div_four]
          simp only [← map_add, ← map_sub, ← map_smul, hiso_pow]
        rw [hinner_eq]
        exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal SM y₂).mp hy₂_W.2 y₁ hy₁_SM)
      have hnorm_y₂ : ⟪(shiftOp d ^ n) y₂, (shiftOp d ^ n) y₂⟫_ℂ = 0 := by
        have hx_eq : x = (shiftOp d ^ n) y₁ + (shiftOp d ^ n) y₂ := by
          rw [← map_add, hy_split, hyx]
        rw [hx_eq, inner_add_right, hinner_orth, zero_add] at hinner0
        exact hinner0
      have hy₂_zero : y₂ = 0 := by
        have hSn0 : (shiftOp d ^ n) y₂ = 0 := inner_self_eq_zero.mp hnorm_y₂
        have hn := hiso_pow n y₂
        rw [hSn0, norm_zero] at hn
        exact norm_eq_zero.mp hn.symm
      have hy_SM : y ∈ SM := by
        rw [← hy_split, hy₂_zero, add_zero]
        exact hy₁_SM
      rcases hy_SM with ⟨z, hzM, rfl⟩
      exact ⟨z, hzM, by rw [← hyx, pow_succ, mul_apply_eq_comp]; rfl⟩
  have hMR_bot : M ⊓ Rᗮ = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    refine WithLp.ofLp_injective 2 (funext fun m ↦ ?_)
    change x.ofLp m = 0
    apply TauCeti.hardyBasis.repr.injective
    ext k
    rw [map_zero, lp.coeFn_zero, Pi.zero_apply]
    obtain ⟨y, _, hyx⟩ := hdiv (k + 1) hx
    have hxm : x.ofLp m = (TauCeti.hardyShift ^ (k + 1)) (y.ofLp m) := by
      rw [← hyx, shiftOp_pow_apply]
    rw [hxm, TauCeti.hardyShift_pow, hardyBasis_repr_toeplitz_apply, fourierCoeff_fourierLp_smul]
    exact HardySpace.fourierCoeff_eq_zero (y.ofLp m) (by omega)
  refine le_antisymm hR_le fun g hg ↦ ?_
  have hg_split := Submodule.starProjection_add_starProjection_orthogonal (K := R) g
  have hq : Rᗮ.starProjection g ∈ M ⊓ Rᗮ := by
    refine ⟨?_, Submodule.starProjection_apply_mem Rᗮ g⟩
    have hq_eq : Rᗮ.starProjection g = g - R.starProjection g := by
      rw [eq_sub_iff_add_eq, add_comm]; exact hg_split
    rw [hq_eq]
    exact M.sub_mem hg (hR_le (Submodule.starProjection_apply_mem R g))
  rw [hMR_bot, Submodule.mem_bot] at hq
  rw [hq, add_zero] at hg_split
  exact hg_split ▸ Submodule.starProjection_apply_mem R g

private lemma norm_sq_beurlingLaxOp {d r : ℕ} (A : Matrix (Fin d) (Fin d) HInfty)
    (Q : HardySum d →L[ℂ] HardySum d)
    (hQ_apply : ∀ (h : HardySum d) (k : Fin d),
      (Q h).ofLp k = ∑ j : Fin d, DeBrangesRovnyak.analyticToeplitz (A j k) (h.ofLp j))
    (hA_orth_ae : ∀ i j : Fin d,
      (fun t : UnitAddCircle ↦
        ∑ k : Fin d, star ((Complex.hInftyBoundaryEquiv (A i k) : LinfT) t) *
          ((Complex.hInftyBoundaryEquiv (A j k) : LinfT) t)) =ᵐ[μT]
      fun _ ↦ if (i : ℕ) < r ∧ i = j then (1 : ℂ) else 0)
    (h : HardySum d) :
    ‖Q h‖ ^ 2 = ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ (j : ℕ) < r), ‖h.ofLp j‖ ^ 2 := by
  have hcoe_k (k : Fin d) :
      (((Q h).ofLp k : TauCeti.HardySpace) : L2T) =ᵐ[μT]
        fun t ↦ ∑ j : Fin d, (Complex.hInftyBoundaryEquiv (A j k) : LinfT) t *
          (((h.ofLp j : TauCeti.HardySpace) : L2T) t) := by
    have hsum_coe : (((Q h).ofLp k : TauCeti.HardySpace) : L2T) =
        ∑ j : Fin d, ((DeBrangesRovnyak.analyticToeplitz (A j k) (h.ofLp j) :
          TauCeti.HardySpace) : L2T) := by
      rw [hQ_apply]; simp
    rw [hsum_coe]
    have hterm (j : Fin d) :
        ((DeBrangesRovnyak.analyticToeplitz (A j k) (h.ofLp j) :
          TauCeti.HardySpace) : L2T) =ᵐ[μT]
          fun t ↦ (Complex.hInftyBoundaryEquiv (A j k) : LinfT) t *
            (((h.ofLp j : TauCeti.HardySpace) : L2T) t) := by
      rw [analyticToeplitz_def,
        coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra (Complex.hInftyBoundaryEquiv (A j k)).2]
      exact (Lp.multiplicationOperator_ae _ _).mono fun t ht ↦ ht.trans (smul_eq_mul _ _)
    have hfin : ∀ᵐ t ∂μT, ∀ j : Fin d,
        ((DeBrangesRovnyak.analyticToeplitz (A j k) (h.ofLp j) :
          TauCeti.HardySpace) : L2T) t =
        (Complex.hInftyBoundaryEquiv (A j k) : LinfT) t *
          (((h.ofLp j : TauCeti.HardySpace) : L2T) t) := by
      rw [ae_all_iff]; exact hterm
    filter_upwards [lp_coeFn_finset_sum Finset.univ
        (fun j : Fin d ↦ ((DeBrangesRovnyak.analyticToeplitz (A j k) (h.ofLp j) :
          TauCeti.HardySpace) : L2T)), hfin] with t hs ht
    rw [hs]
    exact Finset.sum_congr rfl fun j _ ↦ ht j
  have hae_k : ∀ᵐ t ∂μT, ∀ k : Fin d,
      (((Q h).ofLp k : TauCeti.HardySpace) : L2T) t =
        ∑ j : Fin d, (Complex.hInftyBoundaryEquiv (A j k) : LinfT) t *
          (((h.ofLp j : TauCeti.HardySpace) : L2T) t) := by
    rw [ae_all_iff]; exact hcoe_k
  have hae_ij : ∀ᵐ t ∂μT, ∀ i j : Fin d,
      ∑ k : Fin d, star ((Complex.hInftyBoundaryEquiv (A i k) : LinfT) t) *
        ((Complex.hInftyBoundaryEquiv (A j k) : LinfT) t) =
        if (i : ℕ) < r ∧ i = j then (1 : ℂ) else 0 := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; exact hA_orth_ae i
  have hpt : (fun t : UnitAddCircle ↦
      ∑ k : Fin d, ((‖(((Q h).ofLp k : TauCeti.HardySpace) : L2T) t‖ ^ 2 : ℝ) : ℂ)) =ᵐ[μT]
      fun t ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ (j : ℕ) < r),
        ((‖(((h.ofLp j : TauCeti.HardySpace) : L2T) t)‖ ^ 2 : ℝ) : ℂ) := by
    filter_upwards [hae_k, hae_ij] with t hkt hijt
    have hL : ∑ k : Fin d, ((‖(((Q h).ofLp k : TauCeti.HardySpace) : L2T) t‖ ^ 2 : ℝ) : ℂ) =
        ∑ k : Fin d, star ((((Q h).ofLp k : TauCeti.HardySpace) : L2T) t) *
          ((((Q h).ofLp k : TauCeti.HardySpace) : L2T) t) :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [hL]
    calc ∑ k : Fin d, star ((((Q h).ofLp k : TauCeti.HardySpace) : L2T) t) *
            ((((Q h).ofLp k : TauCeti.HardySpace) : L2T) t)
        = ∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d,
            (star (((h.ofLp i : TauCeti.HardySpace) : L2T) t) *
              (((h.ofLp j : TauCeti.HardySpace) : L2T) t)) *
            (star ((Complex.hInftyBoundaryEquiv (A i k) : LinfT) t) *
              ((Complex.hInftyBoundaryEquiv (A j k) : LinfT) t)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hkt k, star_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [star_mul']; ring
      _ = ∑ i : Fin d, ∑ j : Fin d,
            (star (((h.ofLp i : TauCeti.HardySpace) : L2T) t) *
              (((h.ofLp j : TauCeti.HardySpace) : L2T) t)) *
            (∑ k : Fin d, star ((Complex.hInftyBoundaryEquiv (A i k) : LinfT) t) *
              ((Complex.hInftyBoundaryEquiv (A j k) : LinfT) t)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
      _ = ∑ i : Fin d, ∑ j : Fin d,
            (star (((h.ofLp i : TauCeti.HardySpace) : L2T) t) *
              (((h.ofLp j : TauCeti.HardySpace) : L2T) t)) *
            (if (i : ℕ) < r ∧ i = j then (1 : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [hijt i j]
      _ = ∑ i : Fin d, if (i : ℕ) < r then
            star (((h.ofLp i : TauCeti.HardySpace) : L2T) t) *
              (((h.ofLp i : TauCeti.HardySpace) : L2T) t)
          else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hi : (i : ℕ) < r <;> simp [hi]
      _ = ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ (j : ℕ) < r),
            ((‖(((h.ofLp j : TauCeti.HardySpace) : L2T) t)‖ ^ 2 : ℝ) : ℂ) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs
          · rw [RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
          · rfl
  have hpt_real : (fun t : UnitAddCircle ↦
      ∑ k : Fin d, ‖(((Q h).ofLp k : TauCeti.HardySpace) : L2T) t‖ ^ 2) =ᵐ[μT]
      fun t ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ (j : ℕ) < r),
        ‖(((h.ofLp j : TauCeti.HardySpace) : L2T) t)‖ ^ 2 := by
    filter_upwards [hpt] with t ht
    exact_mod_cast (by simpa [Complex.ofReal_sum] using ht :
      ((∑ k : Fin d, ‖(((Q h).ofLp k : TauCeti.HardySpace) : L2T) t‖ ^ 2 : ℝ) : ℂ) =
        ((∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ (j : ℕ) < r),
          ‖(((h.ofLp j : TauCeti.HardySpace) : L2T) t)‖ ^ 2 : ℝ) : ℂ))
  have hint_norm (f : TauCeti.HardySpace) :
      Integrable (fun t : UnitAddCircle ↦ ‖((f : TauCeti.HardySpace) : L2T) t‖ ^ 2) μT :=
    (Lp.memLp ((f : TauCeti.HardySpace) : L2T)).integrable_norm_pow (by norm_num)
  rw [PiLp.norm_sq_eq_of_L2]
  have hLHS : ∑ k : Fin d, ‖(Q h).ofLp k‖ ^ 2 =
      ∫ t : UnitAddCircle,
        ∑ k : Fin d, ‖(((Q h).ofLp k : TauCeti.HardySpace) : L2T) t‖ ^ 2 ∂μT := by
    rw [integral_finset_sum' _ (fun k _ ↦ hint_norm _)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Submodule.norm_coe ((Q h).ofLp k), Lp.integral_norm_sq_eq_norm_sq]
  have hRHS : ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ (j : ℕ) < r), ‖h.ofLp j‖ ^ 2 =
      ∫ t : UnitAddCircle, ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ (j : ℕ) < r),
        ‖(((h.ofLp j : TauCeti.HardySpace) : L2T) t)‖ ^ 2 ∂μT := by
    rw [integral_finset_sum' _ (fun j _ ↦ hint_norm _)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Submodule.norm_coe (h.ofLp j), Lp.integral_norm_sq_eq_norm_sq]
  rw [hLHS, integral_congr_ae hpt_real, ← hRHS]

/-- **Beurling–Lax Theorem** (`arXiv:2411.01933`, Section 5): for every closed $S$-invariant
subspace $M \subseteq \mathbb{H}$, there exists an $S$-inner operator
$Q : \mathbb{H} \to \mathbb{H}$ with range $M$. -/
theorem exists_isSInnerOp {d : ℕ} {M : Submodule ℂ (HardySum d)} (hM : IsShiftInvariant M) :
    ∃ Q : HardySum d →L[ℂ] HardySum d, IsSInnerOp Q M := by
  classical
  have hM_closed : IsClosed (M : Set (HardySum d)) := (isShiftInvariant_iff.mp hM).1
  obtain ⟨r, v, hr_le, hvW, hv_orth, hv_span⟩ := exists_max_orthonormal_wandering hM
  have hv_lift : ∀ i : Fin r, ∀ k : Fin d, ∃ a : HInfty, ‖a‖ ≤ 1 ∧
      ((Complex.hInftyBoundaryEquiv a : LinfT) : UnitAddCircle → ℂ) =ᵐ[μT]
        (((v i).ofLp k : TauCeti.HardySpace) : L2T) ∧
      hInftyToHardy a = (v i).ofLp k := fun i k ↦
    lift_wandering_coord hM (hvW i) (hv_orth.1 i) k
  choose a_raw ha_norm ha_ae ha_hardy using hv_lift
  let A : Matrix (Fin d) (Fin d) HInfty := fun j k ↦
    if hj : (j : ℕ) < r then a_raw ⟨j, hj⟩ k else 0
  let Q : HardySum d →L[ℂ] HardySum d :=
    ∑ j : Fin d, ∑ k : Fin d,
      (singleHardy d k).comp ((DeBrangesRovnyak.analyticToeplitz (A j k)).comp (projHardy d j))
  have hQ_apply (h : HardySum d) (k : Fin d) :
      (Q h).ofLp k = ∑ j : Fin d, DeBrangesRovnyak.analyticToeplitz (A j k) (h.ofLp j) := by
    dsimp only [Q]
    simp only [sum_apply, ContinuousLinearMap.comp_apply, WithLp.ofLp_sum, Finset.sum_apply,
      singleHardy_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [projHardy]
  have hQ_comm : Q ∘L shiftOp d = shiftOp d ∘L Q := by
    refine ContinuousLinearMap.ext fun h ↦ WithLp.ofLp_injective 2 (funext fun k ↦ ?_)
    simp only [ContinuousLinearMap.comp_apply, shiftOp_apply, hQ_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact congrArg (fun T : HardySpace →L[ℂ] HardySpace ↦ T (h.ofLp j))
      (analyticToeplitz_comm_hardyShift (A j k))
  have hA_orth_ae (i j : Fin d) :
      (fun t : UnitAddCircle ↦
        ∑ k : Fin d, star ((Complex.hInftyBoundaryEquiv (A i k) : LinfT) t) *
          ((Complex.hInftyBoundaryEquiv (A j k) : LinfT) t)) =ᵐ[μT]
      fun _ ↦ if (i : ℕ) < r ∧ i = j then (1 : ℂ) else 0 := by
    by_cases hi : (i : ℕ) < r
    · by_cases hj : (j : ℕ) < r
      · have h1 : ∀ k : Fin d,
            ((Complex.hInftyBoundaryEquiv (A i k) : LinfT) : UnitAddCircle → ℂ) =ᵐ[μT]
              (((v ⟨i, hi⟩).ofLp k : TauCeti.HardySpace) : L2T) := fun k ↦ by
          have hAi : A i k = a_raw ⟨i, hi⟩ k := by dsimp only [A]; simp [hi]
          rw [hAi]; exact ha_ae ⟨i, hi⟩ k
        have h2 : ∀ k : Fin d,
            ((Complex.hInftyBoundaryEquiv (A j k) : LinfT) : UnitAddCircle → ℂ) =ᵐ[μT]
              (((v ⟨j, hj⟩).ofLp k : TauCeti.HardySpace) : L2T) := fun k ↦ by
          have hAj : A j k = a_raw ⟨j, hj⟩ k := by dsimp only [A]; simp [hj]
          rw [hAj]; exact ha_ae ⟨j, hj⟩ k
        have hall : ∀ᵐ t ∂μT, ∀ k : Fin d,
            (Complex.hInftyBoundaryEquiv (A i k) : LinfT) t =
              (((v ⟨i, hi⟩).ofLp k : TauCeti.HardySpace) : L2T) t ∧
            (Complex.hInftyBoundaryEquiv (A j k) : LinfT) t =
              (((v ⟨j, hj⟩).ofLp k : TauCeti.HardySpace) : L2T) t := by
          rw [ae_all_iff]
          intro k
          filter_upwards [h1 k, h2 k] with t ht1 ht2 using ⟨ht1, ht2⟩
        filter_upwards [hall,
          ae_sum_star_mul_eq_inner_of_mem_wandering hM (hvW ⟨i, hi⟩) (hvW ⟨j, hj⟩)] with
            t htk hinner
        have hsum : ∑ k : Fin d, star ((Complex.hInftyBoundaryEquiv (A i k) : LinfT) t) *
            ((Complex.hInftyBoundaryEquiv (A j k) : LinfT) t) =
            ∑ k : Fin d, star ((((v ⟨i, hi⟩).ofLp k : TauCeti.HardySpace) : L2T) t) *
              ((((v ⟨j, hj⟩).ofLp k : TauCeti.HardySpace) : L2T) t) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [(htk k).1, (htk k).2]
        rw [hsum, hinner, orthonormal_iff_ite.mp hv_orth ⟨i, hi⟩ ⟨j, hj⟩]
        by_cases hij : i = j
        · subst hij; simp [hi]
        · have hne : (⟨(i : ℕ), hi⟩ : Fin r) ≠ ⟨(j : ℕ), hj⟩ := by
            intro h; exact hij (Fin.ext (by simpa using congrArg Fin.val h))
          simp [hij, hne]
      · have h2 : ∀ k : Fin d,
            ((Complex.hInftyBoundaryEquiv (A j k) : LinfT) : UnitAddCircle → ℂ) =ᵐ[μT] 0 := by
          intro k
          have hAj : A j k = 0 := by dsimp only [A]; simp [hj]
          rw [hAj, map_zero]
          exact Lp.coeFn_zero ℂ ∞ μT
        have hall : ∀ᵐ t ∂μT, ∀ k : Fin d,
            (Complex.hInftyBoundaryEquiv (A j k) : LinfT) t = 0 := by
          rw [ae_all_iff]; exact h2
        filter_upwards [hall] with t htk
        have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
        simp [htk, hij]
    · have h1 : ∀ k : Fin d,
          ((Complex.hInftyBoundaryEquiv (A i k) : LinfT) : UnitAddCircle → ℂ) =ᵐ[μT] 0 := by
        intro k
        have hAi : A i k = 0 := by dsimp only [A]; simp [hi]
        rw [hAi, map_zero]
        exact Lp.coeFn_zero ℂ ∞ μT
      have hall : ∀ᵐ t ∂μT, ∀ k : Fin d,
          (Complex.hInftyBoundaryEquiv (A i k) : LinfT) t = 0 := by
        rw [ae_all_iff]; exact h1
      filter_upwards [hall] with t htk
      simp [htk, hi]
  have hQ_norm_sq (h : HardySum d) :
      ‖Q h‖ ^ 2 = ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ (j : ℕ) < r), ‖h.ofLp j‖ ^ 2 :=
    norm_sq_beurlingLaxOp A Q hQ_apply hA_orth_ae h
  have hker_iff (h : HardySum d) :
      h ∈ LinearMap.ker Q.toLinearMap ↔ ∀ j : Fin d, (j : ℕ) < r → h.ofLp j = 0 := by
    rw [LinearMap.mem_ker]
    change Q h = 0 ↔ _
    rw [← norm_eq_zero, ← sq_eq_zero_iff, hQ_norm_sq,
      Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sq_eq_zero_iff, norm_eq_zero]
  have horth_iff (h : HardySum d) :
      h ∈ (LinearMap.ker Q.toLinearMap)ᗮ ↔ ∀ j : Fin d, r ≤ (j : ℕ) → h.ofLp j = 0 := by
    rw [Submodule.mem_orthogonal]
    constructor
    · intro horth j hj
      have hmem : singleHardy d j (h.ofLp j) ∈ LinearMap.ker Q.toLinearMap := by
        rw [hker_iff]
        intro i hi
        have hij : i ≠ j := fun heq ↦ by omega
        simp [hij]
      have h0 := horth (singleHardy d j (h.ofLp j)) hmem
      rw [PiLp.inner_apply] at h0
      have hsum : ∑ k : Fin d, ⟪(singleHardy d j (h.ofLp j)).ofLp k, h.ofLp k⟫_ℂ =
          ⟪h.ofLp j, h.ofLp j⟫_ℂ := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; simp [hkj]
        · intro hj'; exact absurd (Finset.mem_univ j) hj'
      rw [hsum, inner_self_eq_zero] at h0
      exact h0
    · intro hzero x hx
      rw [hker_iff] at hx
      rw [PiLp.inner_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj : (j : ℕ) < r
      · rw [hx j hj, inner_zero_left]
      · rw [hzero j (by omega), inner_zero_right]
  have hker_inv : IsShiftInvariant (LinearMap.ker Q.toLinearMap) := by
    refine isShiftInvariant_iff.mpr ⟨Q.isClosed_ker, fun h hh ↦ ?_⟩
    rw [hker_iff] at hh ⊢
    intro j hj
    rw [shiftOp_apply, hh j hj, map_zero]
  have horth_inv : IsShiftInvariant (LinearMap.ker Q.toLinearMap)ᗮ := by
    refine isShiftInvariant_iff.mpr ⟨Submodule.isClosed_orthogonal _, fun h hh ↦ ?_⟩
    rw [horth_iff] at hh ⊢
    intro j hj
    rw [shiftOp_apply, hh j hj, map_zero]
  have hiso_orth : ∀ h ∈ (LinearMap.ker Q.toLinearMap)ᗮ, ‖Q h‖ = ‖h‖ := by
    intro h hh
    rw [horth_iff] at hh
    have hsq : ‖Q h‖ ^ 2 = ‖h‖ ^ 2 := by
      rw [hQ_norm_sq, PiLp.norm_sq_eq_of_L2, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hj
      · rfl
      · rw [hh j (by omega), norm_zero, zero_pow two_ne_zero]
    nlinarith [norm_nonneg (Q h), norm_nonneg h]
  have hQ_eBasis (j : Fin d) :
      Q (eBasis d j) = if hj : (j : ℕ) < r then v ⟨j, hj⟩ else 0 := by
    refine WithLp.ofLp_injective 2 (funext fun k ↦ ?_)
    rw [hQ_apply]
    have hsum : ∑ i : Fin d, DeBrangesRovnyak.analyticToeplitz (A i k) ((eBasis d j).ofLp i) =
        hInftyToHardy (A j k) := by
      rw [Finset.sum_eq_single j]
      · simp [hInftyToHardy_def]
      · intro i _ hij; simp [hij]
      · intro hj'; exact absurd (Finset.mem_univ j) hj'
    rw [hsum]
    dsimp only [A]
    split_ifs with hj
    · exact ha_hardy ⟨j, hj⟩ k
    · simp
  let R : Submodule ℂ (HardySum d) := LinearMap.range Q.toLinearMap
  have hR_closed : IsClosed (R : Set (HardySum d)) := by
    have : CompleteSpace ↥(LinearMap.ker Q.toLinearMap) :=
      (isShiftInvariant_iff.mp hker_inv).1.completeSpace_coe
    have hset : (R : Set (HardySum d)) =
        Set.range (Q.comp (LinearMap.ker Q.toLinearMap)ᗮ.subtypeL) := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        set K := LinearMap.ker Q.toLinearMap
        have hsplit := Submodule.starProjection_add_starProjection_orthogonal (K := K) x
        have hQker : Q (K.starProjection x) = 0 :=
          LinearMap.mem_ker.mp (Submodule.starProjection_apply_mem K x)
        refine ⟨⟨Kᗮ.starProjection x, Submodule.starProjection_apply_mem Kᗮ x⟩, ?_⟩
        change Q (Kᗮ.starProjection x) = Q x
        calc Q (Kᗮ.starProjection x)
            = Q (K.starProjection x) + Q (Kᗮ.starProjection x) := by rw [hQker, zero_add]
          _ = Q (K.starProjection x + Kᗮ.starProjection x) := (map_add Q _ _).symm
          _ = Q x := by rw [hsplit]
      · rintro ⟨⟨x, _⟩, rfl⟩
        exact ⟨x, rfl⟩
    rw [hset]
    have : CompleteSpace ↥(LinearMap.ker Q.toLinearMap)ᗮ :=
      (isShiftInvariant_iff.mp horth_inv).1.completeSpace_coe
    have hiso : Isometry (Q.comp (LinearMap.ker Q.toLinearMap)ᗮ.subtypeL) :=
      AddMonoidHomClass.isometry_of_norm _ fun x ↦ hiso_orth x.1 x.2
    exact hiso.isClosedEmbedding.isClosed_range
  have hR_inv : IsShiftInvariant R := by
    refine isShiftInvariant_iff.mpr ⟨hR_closed, ?_⟩
    rintro _ ⟨h, rfl⟩
    exact ⟨shiftOp d h, congrArg (fun T : HardySum d →L[ℂ] HardySum d ↦ T h) hQ_comm⟩
  have hR_le_M : R ≤ M := by
    rintro _ ⟨h, rfl⟩
    have hle : (Submodule.span ℂ {F : HardySum d | ∃ (n : ℕ) (j : Fin d),
        F = (shiftOp d ^ n) (eBasis d j)}).topologicalClosure ≤ M.comap Q.toLinearMap := by
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
        (hM_closed.preimage Q.continuous)
      rintro _ ⟨n, j, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap]
      change Q ((shiftOp d ^ n) (eBasis d j)) ∈ M
      have hcomm_n : Q ((shiftOp d ^ n) (eBasis d j)) = (shiftOp d ^ n) (Q (eBasis d j)) :=
        congrArg (fun T : HardySum d →L[ℂ] HardySum d ↦ T (eBasis d j))
          (shiftOp_pow_comm hQ_comm n)
      rw [hcomm_n, hQ_eBasis j]
      split_ifs with hj
      · exact isShiftInvariant_pow hM n (hvW ⟨j, hj⟩).1
      · rw [map_zero]; exact M.zero_mem
    have hmem : h ∈ (Submodule.span ℂ {F : HardySum d | ∃ (n : ℕ) (j : Fin d),
        F = (shiftOp d ^ n) (eBasis d j)}).topologicalClosure := by
      rw [dense_span_shiftOp_eBasis d]; exact Submodule.mem_top
    exact hle hmem
  have hW_le_R : M ⊓ (M.map (shiftOp d).toLinearMap)ᗮ ≤ R := by
    intro w hw
    rw [hv_span w hw]
    refine Submodule.sum_mem R fun i _ ↦ Submodule.smul_mem R _ ?_
    have hi_lt : (i : ℕ) < d := lt_of_lt_of_le i.2 hr_le
    refine ⟨eBasis d ⟨i, hi_lt⟩, ?_⟩
    change Q (eBasis d ⟨i, hi_lt⟩) = v i
    rw [hQ_eBasis ⟨i, hi_lt⟩]
    simp [i.2]
  exact ⟨Q, hQ_comm, range_eq_of_wandering_le hM hR_inv hR_le_M hW_le_R,
    hker_inv, horth_inv, hiso_orth⟩

/-! ### 3. Beurling–Lax matrix representation (Proposition 5.1, Definition 5.4) -/

/-- The $j$-th row of a matrix $A \in M_d(H^\infty(\mathbb{D}))$ viewed as a vector in
$\mathbb{H} = \bigoplus_{k=1}^d H^2(\mathbb{D})$. -/
def matrixRow {d : ℕ} (A : Matrix (Fin d) (Fin d) HInfty) (j : Fin d) : HardySum d :=
  WithLp.toLp 2 (fun k ↦ hInftyToHardy (A j k))

/-- Explicit formula for `matrixRow`. -/
theorem matrixRow_def {d : ℕ} (A : Matrix (Fin d) (Fin d) HInfty) (j : Fin d) :
    matrixRow A j = WithLp.toLp 2 (fun k ↦ hInftyToHardy (A j k)) := by rfl

@[simp] theorem matrixRow_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) HInfty) (j k : Fin d) :
    (matrixRow A j).ofLp k = hInftyToHardy (A j k) := by rfl

/-- The closed $S$-invariant subspace generated by the rows of a matrix
$A \in M_d(H^\infty(\mathbb{D}))$. -/
def rowSpanClosure {d : ℕ} (A : Matrix (Fin d) (Fin d) HInfty) : Submodule ℂ (HardySum d) :=
  (Submodule.span ℂ {F | ∃ (n : ℕ) (j : Fin d),
    F = (shiftOp d ^ n) (matrixRow A j)}).topologicalClosure

/-- Explicit formula for `rowSpanClosure`. -/
theorem rowSpanClosure_def {d : ℕ} (A : Matrix (Fin d) (Fin d) HInfty) :
    rowSpanClosure A =
      (Submodule.span ℂ {F | ∃ (n : ℕ) (j : Fin d),
        F = (shiftOp d ^ n) (matrixRow A j)}).topologicalClosure := by rfl

/-- **Definition 5.4** (`Def:BL-matrix`, `arXiv:2411.01933`): a matrix
$A \in M_d(H^\infty(\mathbb{D}))$ is a *Beurling–Lax matrix* of $M \subseteq \mathbb{H}$ if its
entries satisfy $\|A_{jk}\|_\infty \le 1$, its $H^2$-row combinations exhaust $M$, and $M$ is
the closed linear span of the shift orbits of its rows. -/
def IsBeurlingLaxMatrix {d : ℕ} (M : Submodule ℂ (HardySum d))
    (A : Matrix (Fin d) (Fin d) HInfty) : Prop :=
  (∀ j k, ‖A j k‖ ≤ 1) ∧
    (∀ F : HardySum d, F ∈ M ↔ ∃ h : Fin d → TauCeti.HardySpace,
      F = ∑ j : Fin d,
        WithLp.toLp 2 (fun k ↦ DeBrangesRovnyak.analyticToeplitz (A j k) (h j))) ∧
    M = rowSpanClosure A

/-- Explicit propositional formula for `IsBeurlingLaxMatrix`. -/
theorem isBeurlingLaxMatrix_def {d : ℕ} (M : Submodule ℂ (HardySum d))
    (A : Matrix (Fin d) (Fin d) HInfty) :
    IsBeurlingLaxMatrix M A =
      ((∀ j k, ‖A j k‖ ≤ 1) ∧
        (∀ F : HardySum d, F ∈ M ↔ ∃ h : Fin d → TauCeti.HardySpace,
          F = ∑ j : Fin d,
            WithLp.toLp 2 (fun k ↦ DeBrangesRovnyak.analyticToeplitz (A j k) (h j))) ∧
        M = rowSpanClosure A) := by rfl

@[simp] theorem isBeurlingLaxMatrix_iff {d : ℕ} {M : Submodule ℂ (HardySum d)}
    {A : Matrix (Fin d) (Fin d) HInfty} :
    IsBeurlingLaxMatrix M A ↔
      (∀ j k, ‖A j k‖ ≤ 1) ∧
        (∀ F : HardySum d, F ∈ M ↔ ∃ h : Fin d → TauCeti.HardySpace,
          F = ∑ j : Fin d,
            WithLp.toLp 2 (fun k ↦ DeBrangesRovnyak.analyticToeplitz (A j k) (h j))) ∧
        M = rowSpanClosure A := by rfl

private lemma exists_analyticToeplitz_of_comm_hardyShift
    (T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)
    (hcomm : T ∘L TauCeti.hardyShift = TauCeti.hardyShift ∘L T)
    (hnorm : ∀ f : TauCeti.HardySpace, ‖T f‖ ≤ ‖f‖) :
    ∃ a : HInfty, ‖a‖ ≤ 1 ∧ T = DeBrangesRovnyak.analyticToeplitz a := by
  let f₀ : TauCeti.HardySpace := T (TauCeti.hardyBasis 0)
  have hT_pow (n : ℕ) : T (TauCeti.hardyBasis n) = (TauCeti.hardyShift ^ n) f₀ := by
    induction n with
    | zero => simp [f₀]
    | succ n ih =>
      have hc : T (TauCeti.hardyShift (TauCeti.hardyBasis n)) =
          TauCeti.hardyShift (T (TauCeti.hardyBasis n)) :=
        congrArg (fun L : HardySpace →L[ℂ] HardySpace ↦ L (TauCeti.hardyBasis n)) hcomm
      rw [← TauCeti.hardyShift_hardyBasis n, hc, ih, pow_succ', mul_apply_eq_comp]
  have hdisk (f : TauCeti.HardySpace) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
      (T f).diskFunction w = f₀.diskFunction w * f.diskFunction w := by
    have hw' : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    let L₁ : TauCeti.HardySpace →L[ℂ] ℂ := (HardySpace.diskEvaluation ⟨w, hw⟩).comp T
    let L₂ : TauCeti.HardySpace →L[ℂ] ℂ :=
      f₀.diskFunction w • HardySpace.diskEvaluation ⟨w, hw⟩
    have hL : L₁ = L₂ := by
      have hker : (Submodule.span ℂ (Set.range TauCeti.hardyBasis)).topologicalClosure ≤
          LinearMap.ker (L₁ - L₂).toLinearMap := by
        refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
          (L₁ - L₂).isClosed_ker
        rintro _ ⟨n, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker]
        change L₁ (TauCeti.hardyBasis n) - L₂ (TauCeti.hardyBasis n) = 0
        simp only [L₁, L₂, ContinuousLinearMap.comp_apply, smul_apply,
          HardySpace.diskEvaluation_apply, smul_eq_mul, hT_pow n,
          diskFunction_hardyShift_pow n f₀ hw', HardySpace.diskFunction_hardyBasis]
        ring
      refine ContinuousLinearMap.ext fun g ↦ ?_
      have hg : g ∈ (Submodule.span ℂ (Set.range TauCeti.hardyBasis)).topologicalClosure := by
        rw [TauCeti.hardyBasis.dense_span]; exact Submodule.mem_top
      exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hker hg))
    simpa [L₁, L₂, HardySpace.diskEvaluation_apply, smul_eq_mul] using
      congrArg (fun L : HardySpace →L[ℂ] ℂ ↦ L f) hL
  have hT_opNorm : ‖T‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound T zero_le_one fun f ↦ by simpa using hnorm f
  have hf₀_bdd : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖f₀.diskFunction w‖ ≤ 1 := by
    intro w hw
    have hadj : ContinuousLinearMap.adjoint T (HardySpace.reproducingKernel ⟨w, hw⟩) =
        starRingEnd ℂ (f₀.diskFunction w) • HardySpace.reproducingKernel ⟨w, hw⟩ := by
      refine ext_inner_right ℂ fun g ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_left, HardySpace.inner_reproducingKernel,
        hdisk g hw, ← HardySpace.inner_reproducingKernel ⟨w, hw⟩ g]
      symm
      simpa using inner_smul_left (𝕜 := ℂ) (HardySpace.reproducingKernel ⟨w, hw⟩) g
        (starRingEnd ℂ (f₀.diskFunction w))
    have hmul : ‖f₀.diskFunction w‖ * ‖HardySpace.reproducingKernel ⟨w, hw⟩‖ ≤
        1 * ‖HardySpace.reproducingKernel ⟨w, hw⟩‖ := by
      calc ‖f₀.diskFunction w‖ * ‖HardySpace.reproducingKernel ⟨w, hw⟩‖
          = ‖ContinuousLinearMap.adjoint T (HardySpace.reproducingKernel ⟨w, hw⟩)‖ := by
            rw [hadj, norm_smul, Complex.norm_conj]
        _ ≤ ‖ContinuousLinearMap.adjoint T‖ * ‖HardySpace.reproducingKernel ⟨w, hw⟩‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖T‖ * ‖HardySpace.reproducingKernel ⟨w, hw⟩‖ := by rw [LinearIsometryEquiv.norm_map]
        _ ≤ 1 * ‖HardySpace.reproducingKernel ⟨w, hw⟩‖ :=
            mul_le_mul_of_nonneg_right hT_opNorm (norm_nonneg _)
    have hpos : 0 < ‖HardySpace.reproducingKernel ⟨w, hw⟩‖ :=
      norm_pos_iff.mpr (HardySpace.reproducingKernel_ne_zero _)
    exact le_of_mul_le_mul_right (by simpa using hmul) hpos
  let a : HInfty :=
    Complex.toHInftyBanachAlg ⟨f₀.differentiableOn_diskFunction, 1, zero_le_one, hf₀_bdd⟩
  have ha_eval : ∀ w ∈ Metric.ball (0 : ℂ) 1, Complex.evalHInftyDisc a w = f₀.diskFunction w := by
    intro w hw
    rw [Complex.evalHInftyDisc_def, Complex.bcfZeroExtend_of_mem _ hw]
    rfl
  have ha_norm : ‖a‖ ≤ 1 :=
    (BoundedContinuousFunction.norm_le zero_le_one).mpr fun w ↦ hf₀_bdd w.1 w.2
  refine ⟨a, ha_norm, ContinuousLinearMap.ext fun f ↦ ?_⟩
  apply sub_eq_zero.mp
  rw [← HardySpace.eqOn_diskFunction_zero_iff]
  intro w hw
  have hw' : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  rw [HardySpace.diskFunction_sub _ _ hw', hdisk f hw,
    diskFunction_analyticToeplitz a f hw', ha_eval w hw, sub_self]
  rfl

/-- **Proposition 5.1** (`Prop:structure-invariant-shif-space`, `arXiv:2411.01933`): every closed
$S$-invariant subspace $M \subseteq \mathbb{H}$ admits a Beurling–Lax matrix
$A \in M_d(H^\infty(\mathbb{D}))$. -/
theorem exists_isBeurlingLaxMatrix {d : ℕ} {M : Submodule ℂ (HardySum d)}
    (hM : IsShiftInvariant M) :
    ∃ A : Matrix (Fin d) (Fin d) HInfty, IsBeurlingLaxMatrix M A := by
  obtain ⟨Q, hQ⟩ := exists_isSInnerOp hM
  have hQ_comm : Q ∘L shiftOp d = shiftOp d ∘L Q := hQ.1
  have hQ_range : LinearMap.range Q.toLinearMap = M := hQ.2.1
  have hT_ex (j k : Fin d) :
      ∃ a : HInfty, ‖a‖ ≤ 1 ∧
        (projHardy d k).comp (Q.comp (singleHardy d j)) = DeBrangesRovnyak.analyticToeplitz a := by
    refine exists_analyticToeplitz_of_comm_hardyShift
      ((projHardy d k).comp (Q.comp (singleHardy d j))) ?_ ?_
    · refine ContinuousLinearMap.ext fun f ↦ ?_
      have hc : Q (shiftOp d (singleHardy d j f)) = shiftOp d (Q (singleHardy d j f)) :=
        congrArg (fun L : HardySum d →L[ℂ] HardySum d ↦ L (singleHardy d j f)) hQ_comm
      change (Q (singleHardy d j (TauCeti.hardyShift f))).ofLp k =
        TauCeti.hardyShift ((Q (singleHardy d j f)).ofLp k)
      rw [← shiftOp_singleHardy d j f, hc, shiftOp_apply]
    · intro f
      change ‖(Q (singleHardy d j f)).ofLp k‖ ≤ ‖f‖
      calc ‖(Q (singleHardy d j f)).ofLp k‖
          ≤ ‖Q (singleHardy d j f)‖ := PiLp.norm_apply_le _ k
        _ ≤ ‖singleHardy d j f‖ := hQ.norm_le _
        _ = ‖f‖ := by
            simpa using (isometry_singleHardy d j).norm_map_of_map_zero (map_zero _) f
  choose A_fn hA_norm hA_eq using hT_ex
  let A : Matrix (Fin d) (Fin d) HInfty := Matrix.of A_fn
  have hQ_single (j : Fin d) (f : TauCeti.HardySpace) :
      Q (singleHardy d j f) =
        WithLp.toLp 2 (fun k ↦ DeBrangesRovnyak.analyticToeplitz (A j k) f) := by
    refine WithLp.ofLp_injective 2 (funext fun k ↦ ?_)
    exact congrArg (fun L : HardySpace →L[ℂ] HardySpace ↦ L f) (hA_eq j k)
  have hQ_formula (h : HardySum d) :
      Q h = ∑ j : Fin d,
        WithLp.toLp 2 (fun k ↦ DeBrangesRovnyak.analyticToeplitz (A j k) (h.ofLp j)) := by
    calc Q h = Q (∑ j : Fin d, singleHardy d j (h.ofLp j)) := by rw [sum_singleHardy]
      _ = ∑ j : Fin d, Q (singleHardy d j (h.ofLp j)) := map_sum Q _ _
      _ = ∑ j : Fin d,
            WithLp.toLp 2 (fun k ↦ DeBrangesRovnyak.analyticToeplitz (A j k) (h.ofLp j)) :=
          Finset.sum_congr rfl fun j _ ↦ hQ_single j (h.ofLp j)
  have hQ_eBasis (j : Fin d) : Q (eBasis d j) = matrixRow A j := by
    rw [eBasis_def, hQ_single j (TauCeti.hardyBasis 0), matrixRow_def]
    refine WithLp.ofLp_injective 2 (funext fun k ↦ ?_)
    exact (hInftyToHardy_def (A j k)).symm
  refine ⟨A, hA_norm, ?_, ?_⟩
  · intro F
    rw [← hQ_range, LinearMap.mem_range]
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨fun j ↦ h.ofLp j, hQ_formula h⟩
    · rintro ⟨h, rfl⟩
      exact ⟨WithLp.toLp 2 h, hQ_formula (WithLp.toLp 2 h)⟩
  · apply le_antisymm
    · rw [← hQ_range]
      rintro _ ⟨h, rfl⟩
      have hle : (Submodule.span ℂ {F : HardySum d | ∃ (n : ℕ) (j : Fin d),
          F = (shiftOp d ^ n) (eBasis d j)}).topologicalClosure ≤
          (rowSpanClosure A).comap Q.toLinearMap := by
        refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
          ((Submodule.isClosed_topologicalClosure _).preimage Q.continuous)
        rintro _ ⟨n, j, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_comap]
        change Q ((shiftOp d ^ n) (eBasis d j)) ∈ rowSpanClosure A
        have hc : Q ((shiftOp d ^ n) (eBasis d j)) = (shiftOp d ^ n) (Q (eBasis d j)) :=
          congrArg (fun L : HardySum d →L[ℂ] HardySum d ↦ L (eBasis d j))
            (shiftOp_pow_comm hQ_comm n)
        rw [hc, hQ_eBasis j]
        exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, j, rfl⟩)
      have hmem : h ∈ (Submodule.span ℂ {F : HardySum d | ∃ (n : ℕ) (j : Fin d),
          F = (shiftOp d ^ n) (eBasis d j)}).topologicalClosure := by
        rw [dense_span_shiftOp_eBasis d]; exact Submodule.mem_top
      exact hle hmem
    · refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
        (isShiftInvariant_iff.mp hM).1
      rintro _ ⟨n, j, rfl⟩
      refine isShiftInvariant_pow hM n ?_
      rw [← hQ_eBasis j, ← hQ_range]
      exact ⟨eBasis d j, rfl⟩

/-- Set-level formulation of **Proposition 5.1** (`Prop:structure-invariant-shif-space`,
`arXiv:2411.01933`). -/
theorem exists_beurlingLax_matrix {d : ℕ} {M : Submodule ℂ (HardySum d)}
    (hM : IsShiftInvariant M) :
    ∃ A : Matrix (Fin d) (Fin d) HInfty,
      (∀ j k, ‖A j k‖ ≤ 1) ∧
      (M : Set (HardySum d)) = {F | ∃ h : Fin d → TauCeti.HardySpace,
        F = ∑ j : Fin d,
          WithLp.toLp 2 (fun k ↦ DeBrangesRovnyak.analyticToeplitz (A j k) (h j))} ∧
      M = rowSpanClosure A := by
  obtain ⟨A, hA⟩ := exists_isBeurlingLaxMatrix hM
  refine ⟨A, hA.1, ?_, hA.2.2⟩
  ext F
  exact hA.2.1 F

/-! ### 4. Corollary 5.2 and Proposition 5.3 -/

/-- **Corollary 5.2** (`Cor:conten-chiuso-S`, `arXiv:2411.01933`): for closed $S$-invariant
subspaces $M, N \subseteq \mathbb{H}$, $M \subseteq N$ iff $M \cap \mathbb{H}_\infty \subseteq N$.
-/
theorem le_iff_inf_hInftySubmodule_le {d : ℕ} {M N : Submodule ℂ (HardySum d)}
    (hM : IsShiftInvariant M) (hN : IsShiftInvariant N) :
    M ≤ N ↔ M ⊓ hInftySubmodule d ≤ N := by
  constructor
  · exact fun hMN ↦ inf_le_left.trans hMN
  · intro hinf
    obtain ⟨A, hA⟩ := exists_isBeurlingLaxMatrix hM
    rw [hA.2.2]
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (isShiftInvariant_iff.mp hN).1
    rintro _ ⟨n, j, rfl⟩
    refine isShiftInvariant_pow hN n (hinf ⟨?_, ?_⟩)
    · rw [SetLike.mem_coe, hA.2.1]
      classical
      refine ⟨fun i ↦ if i = j then TauCeti.hardyBasis 0 else 0, ?_⟩
      refine WithLp.ofLp_injective 2 (funext fun k ↦ ?_)
      rw [matrixRow_apply, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single j]
      · simp [hInftyToHardy_def]
      · intro i _ hij; simp [hij]
      · intro hj'; exact absurd (Finset.mem_univ j) hj'
    · rw [SetLike.mem_coe, mem_hInftySubmodule_iff]
      exact fun k ↦ ⟨A j k, rfl⟩

/-- If $F = (a_1, \dots, a_d) \in M \cap \mathbb{H}_\infty$ for a closed $S$-invariant subspace
$M$, then $(a_1 h, \dots, a_d h) \in M$ for every $h \in H^2(\mathbb{D})$. -/
theorem mul_hInfty_mem_of_isShiftInvariant {d : ℕ} {M : Submodule ℂ (HardySum d)}
    (hM : IsShiftInvariant M) {a : Fin d → HInfty}
    (ha : WithLp.toLp 2 (fun k ↦ hInftyToHardy (a k)) ∈ M) (h : TauCeti.HardySpace) :
    WithLp.toLp 2 (fun k ↦ DeBrangesRovnyak.analyticToeplitz (a k) h) ∈ M := by
  let L : TauCeti.HardySpace →L[ℂ] HardySum d :=
    ∑ k : Fin d, (singleHardy d k).comp (DeBrangesRovnyak.analyticToeplitz (a k))
  have hL_apply (g : TauCeti.HardySpace) :
      L g = WithLp.toLp 2 (fun k ↦ DeBrangesRovnyak.analyticToeplitz (a k) g) := by
    refine WithLp.ofLp_injective 2 (funext fun k ↦ ?_)
    dsimp only [L]
    simp [WithLp.ofLp_sum]
  rw [← hL_apply h]
  have hle : (Submodule.span ℂ (Set.range TauCeti.hardyBasis)).topologicalClosure ≤
      M.comap L.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      ((isShiftInvariant_iff.mp hM).1.preimage L.continuous)
    rintro _ ⟨n, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    change L (TauCeti.hardyBasis n) ∈ M
    have heq : L (TauCeti.hardyBasis n) =
        (shiftOp d ^ n) (WithLp.toLp 2 (fun k ↦ hInftyToHardy (a k))) := by
      rw [hL_apply]
      refine WithLp.ofLp_injective 2 (funext fun k ↦ ?_)
      change DeBrangesRovnyak.analyticToeplitz (a k) (TauCeti.hardyBasis n) =
        ((shiftOp d ^ n) (WithLp.toLp 2 (fun k ↦ hInftyToHardy (a k)))).ofLp k
      rw [shiftOp_pow_apply]
      have hbn : TauCeti.hardyBasis n = (TauCeti.hardyShift ^ n) (TauCeti.hardyBasis 0) := by
        rw [TauCeti.hardyShift_pow_hardyBasis, add_zero]
      have hc : DeBrangesRovnyak.analyticToeplitz (a k)
          ((TauCeti.hardyShift ^ n) (TauCeti.hardyBasis 0)) =
          (TauCeti.hardyShift ^ n) (DeBrangesRovnyak.analyticToeplitz (a k)
            (TauCeti.hardyBasis 0)) :=
        congrArg (fun T : HardySpace →L[ℂ] HardySpace ↦ T (TauCeti.hardyBasis 0))
          (analyticToeplitz_comp_hardyShift_pow (a k) n)
      rw [hbn, hc, ← hInftyToHardy_def]
    rw [heq]
    exact isShiftInvariant_pow hM n ha
  have hmem : h ∈ (Submodule.span ℂ (Set.range TauCeti.hardyBasis)).topologicalClosure := by
    rw [TauCeti.hardyBasis.dense_span]; exact Submodule.mem_top
  exact hle hmem

/-- Every closed $S$-invariant subspace $M \subseteq \mathbb{H}$ is invariant under multiplication
by any $g \in H^\infty(\mathbb{D})$. -/
theorem map_mulOp_le_of_isShiftInvariant {d : ℕ} {M : Submodule ℂ (HardySum d)}
    (hM : IsShiftInvariant M) (g : HInfty) :
    M.map (mulOp d g).toLinearMap ≤ M := by
  obtain ⟨A, hA⟩ := exists_isBeurlingLaxMatrix hM
  rw [Submodule.map_le_iff_le_comap]
  refine hA.2.2.le.trans ?_
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
    ((isShiftInvariant_iff.mp hM).1.preimage (mulOp d g).continuous)
  rintro _ ⟨n, j, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap]
  change mulOp d g ((shiftOp d ^ n) (matrixRow A j)) ∈ M
  have hc : mulOp d g ((shiftOp d ^ n) (matrixRow A j)) =
      (shiftOp d ^ n) (mulOp d g (matrixRow A j)) :=
    congrArg (fun L : HardySum d →L[ℂ] HardySum d ↦ L (matrixRow A j))
      (shiftOp_pow_comm (mulOp_comp_shiftOp d g) n)
  rw [hc]
  refine isShiftInvariant_pow hM n ?_
  have hrow_M : matrixRow A j ∈ M := by
    rw [hA.2.2]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨0, j, by simp⟩)
  have hmul_eq : mulOp d g (matrixRow A j) =
      WithLp.toLp 2 (fun k ↦ DeBrangesRovnyak.analyticToeplitz (A j k) (hInftyToHardy g)) := by
    refine WithLp.ofLp_injective 2 (funext fun k ↦ ?_)
    rw [mulOp_apply, matrixRow_apply, ← hInftyToHardy_mul, mul_comm g (A j k), hInftyToHardy_mul]
  rw [hmul_eq]
  exact mul_hInfty_mem_of_isShiftInvariant hM hrow_M (hInftyToHardy g)

/-- **Proposition 5.3** (`Prop:O-closed-S`, `arXiv:2411.01933`): if $M \subseteq \mathbb{H}$ is a
closed $S$-invariant subspace and $O \in H^\infty(\mathbb{D})$ is outer, then
$\overline{O M}^{\mathbb{H}} = M$. -/
theorem topologicalClosure_map_mulOp_outer {d : ℕ} {M : Submodule ℂ (HardySum d)}
    (hM : IsShiftInvariant M) {O : HInfty} (hO : TauCeti.IsOuterHardy (hInftyToHardy O)) :
    (M.map (mulOp d O).toLinearMap).topologicalClosure = M := by
  let N : Submodule ℂ (HardySum d) := (M.map (mulOp d O).toLinearMap).topologicalClosure
  apply le_antisymm
  · exact Submodule.topologicalClosure_minimal _ (map_mulOp_le_of_isShiftInvariant hM O)
      (isShiftInvariant_iff.mp hM).1
  · have hN : IsShiftInvariant N := by
      refine isShiftInvariant_iff.mpr ⟨Submodule.isClosed_topologicalClosure _, ?_⟩
      have hle : N ≤ N.comap (shiftOp d).toLinearMap := by
        refine Submodule.topologicalClosure_minimal _ ?_
          ((Submodule.isClosed_topologicalClosure _).preimage (shiftOp d).continuous)
        rintro _ ⟨F, hFM, rfl⟩
        rw [Submodule.mem_comap]
        change shiftOp d (mulOp d O F) ∈ N
        have hc : mulOp d O (shiftOp d F) = shiftOp d (mulOp d O F) :=
          congrArg (fun L : HardySum d →L[ℂ] HardySum d ↦ L F) (mulOp_comp_shiftOp d O)
        rw [← hc]
        exact Submodule.le_topologicalClosure _
          ⟨shiftOp d F, (isShiftInvariant_iff.mp hM).2 F hFM, rfl⟩
      exact fun F hF ↦ hle hF
    rw [le_iff_inf_hInftySubmodule_le hM hN]
    rintro F ⟨hFM, hFinf⟩
    rw [SetLike.mem_coe, mem_hInftySubmodule_iff] at hFinf
    choose f hf using hFinf
    let LF : TauCeti.HardySpace →L[ℂ] HardySum d :=
      ∑ k : Fin d, (singleHardy d k).comp (DeBrangesRovnyak.analyticToeplitz (f k))
    have hLF_apply (g : TauCeti.HardySpace) :
        LF g = WithLp.toLp 2 (fun k ↦ DeBrangesRovnyak.analyticToeplitz (f k) g) := by
      refine WithLp.ofLp_injective 2 (funext fun k ↦ ?_)
      dsimp only [LF]
      simp [WithLp.ofLp_sum]
    have hLF_0 : LF (TauCeti.hardyBasis 0) = F := by
      rw [hLF_apply]
      refine WithLp.ofLp_injective 2 (funext fun k ↦ ?_)
      change DeBrangesRovnyak.analyticToeplitz (f k) (TauCeti.hardyBasis 0) = F.ofLp k
      rw [← hInftyToHardy_def, ← hf k]
    have hle : (Submodule.span ℂ (Set.range fun n : ℕ ↦
        (TauCeti.hardyShift ^ n) (hInftyToHardy O))).topologicalClosure ≤
        N.comap LF.toLinearMap := by
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
        ((isShiftInvariant_iff.mp hN).1.preimage LF.continuous)
      rintro _ ⟨n, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap]
      change LF ((TauCeti.hardyShift ^ n) (hInftyToHardy O)) ∈ N
      have heq : LF ((TauCeti.hardyShift ^ n) (hInftyToHardy O)) =
          mulOp d O ((shiftOp d ^ n) F) := by
        rw [hLF_apply]
        refine WithLp.ofLp_injective 2 (funext fun k ↦ ?_)
        change DeBrangesRovnyak.analyticToeplitz (f k) ((TauCeti.hardyShift ^ n) (hInftyToHardy O))
          = (mulOp d O ((shiftOp d ^ n) F)).ofLp k
        have hc1 : DeBrangesRovnyak.analyticToeplitz (f k)
            ((TauCeti.hardyShift ^ n) (hInftyToHardy O)) =
            (TauCeti.hardyShift ^ n) (DeBrangesRovnyak.analyticToeplitz (f k) (hInftyToHardy O)) :=
          congrArg (fun T : HardySpace →L[ℂ] HardySpace ↦ T (hInftyToHardy O))
            (analyticToeplitz_comp_hardyShift_pow (f k) n)
        have hc2 : DeBrangesRovnyak.analyticToeplitz O ((TauCeti.hardyShift ^ n) (F.ofLp k)) =
            (TauCeti.hardyShift ^ n) (DeBrangesRovnyak.analyticToeplitz O (F.ofLp k)) :=
          congrArg (fun T : HardySpace →L[ℂ] HardySpace ↦ T (F.ofLp k))
            (analyticToeplitz_comp_hardyShift_pow O n)
        rw [mulOp_apply, shiftOp_pow_apply, hc1, hc2, hf k, ← hInftyToHardy_mul,
          ← hInftyToHardy_mul, mul_comm (f k) O]
      rw [heq]
      exact Submodule.le_topologicalClosure _
        ⟨(shiftOp d ^ n) F, isShiftInvariant_pow hM n hFM, rfl⟩
    have hmem : TauCeti.hardyBasis 0 ∈ (Submodule.span ℂ (Set.range fun n : ℕ ↦
        (TauCeti.hardyShift ^ n) (hInftyToHardy O))).topologicalClosure := by
      rw [(TauCeti.isOuterHardy_iff.mp hO).2]
      exact Submodule.mem_top
    rw [← hLF_0]
    exact hle hmem

end Papers.arxiv_2411_01933

end
end
