module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jelena Diakonikolas, "A Block Coordinate
   and Variance-Reduced Method for Generalized Variational Inequalities of Minty Type",
   arXiv:2411.00979v2, https://arxiv.org/abs/2411.00979. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import PaperLib.Optimization.Convex.NormedConvexDuality
public import Papers.arxiv_2411_00979.Basic

import PaperLib.Optimization.FirstOrder.BregmanMartingale
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Randomized Extrapolated Method (REM; Algorithm 1) Deterministic Core (`arXiv:2411.00979`)

Formalizes the deterministic structure of the Randomized Extrapolated Method (`Algorithm 1`): its
proximal minimization objective `remProxObj` and selector `remProx`, minimizer existence on both
compact and closed strongly convex domains, the pathwise trajectory recursion (`remXDet`,
`remZDet`, `remFhatDet`, `remFtildeEntryDet`, `remFtildeDet`, `remAvgXDet`), the dual-averaging
sum equivalence `\eqref{eq:alg-iteration}`, and block-separable equivalences `\eqref{eq:F-hat-def}`
and `\eqref{xk-equiv-block-def}` together with the block lazy-update identity.

## Main declarations

- `remProxObj`, `remProx`, `exists_isMinOn_remProxObj_of_isCompact`,
  `exists_isMinOn_remProxObj_of_closed`: Algorithm 1 proximal subproblem and minimizer existence.
- `remA`, `remXDet`, `remZDet`, `remFhatDet`, `remFtildeEntryDet`, `remFtildeDet`, `remAvgXDet`:
  pathwise Algorithm 1 sequences and recursive identities.
- `remZDet_eq_sum`, `remProxObj_remZDet_eq_sum`, `remXDet_mem_and_isMinOn`: dual-averaging sum
  equivalence and optimality of pathwise iterates.
- `remFhatDet_block_eq`, `blockProj_remZDet_eq_of_not_selected`, `isMinOn_remProxObj_iff_block`,
  `exists_isBlockSeparable_remProx_witness`: block-coordinate specialization, lazy dual-sum
  identity, and non-degenerate block-separable witness.

## Source correspondence

Read against `main.tex` (`sec:algo`, `arXiv:2411.00979v2`):

- `Algorithm 1`: `remProxObj`, `remProx`, `remA`, `remXDet`, `remZDet`,
  `remFhatDet`, `remFtildeEntryDet`, `remFtildeDet`, `remAvgXDet`.
- `\eqref{eq:alg-iteration}`: `remZDet_eq_sum`, `remProxObj_remZDet_eq_sum`,
  `remXDet_mem_and_isMinOn`.
- `\eqref{eq:F-hat-def}` and `\eqref{xk-equiv-block-def}`: `remFhatDet_block_eq`,
  `isMinOn_remProxObj_iff_block`.
- Equation at `main.tex:220`: `blockProj_remZDet_eq_of_not_selected` (preserving the prior
  cumulative dual vector `blockProj blocks j (remZDet ... s)` and stopping before `s`; see
  `README.md` `## Formalization Notes`).

## Formalization notes

None in the core proximal recursion of `Algorithm 1`; `main.tex:220` omits the prior dual sum
`z_s^{(j)}` and shifts the index to `t_{k,j} - 1` (`blockProj_remZDet_eq_of_not_selected`).
-/

public section

open Filter Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2411_00979

section ProxSubproblem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Objective of the Algorithm 1 proximal subproblem:
`u ↦ ⟪z, u⟫_ℝ + A * g u + bregmanDivergence ψ u x₀`. -/
noncomputable def remProxObj (g ψ : E → ℝ) (x₀ z : E) (A : ℝ) (u : E) : ℝ :=
  ⟪z, u⟫_ℝ + A * g u + bregmanDivergence ψ u x₀

@[grind =]
theorem remProxObj_apply (g ψ : E → ℝ) (x₀ z : E) (A : ℝ) (u : E) :
    remProxObj g ψ x₀ z A u = ⟪z, u⟫_ℝ + A * g u + bregmanDivergence ψ u x₀ := by
  rfl

/-- Proximal step selector returning a minimizer of `remProxObj g ψ x₀ z A` on `domG` when one
exists (and falling back to `x₀` otherwise). -/
noncomputable def remProx (domG : Set E) (g ψ : E → ℝ) (x₀ z : E) (A : ℝ) : E := by
  classical
  exact if h : ∃ x ∈ domG, IsMinOn (remProxObj g ψ x₀ z A) domG x then
    Classical.choose h
  else x₀

/-- Whenever a minimizer of `remProxObj g ψ x₀ z A` on `domG` exists, `remProx` lies in `domG`
and minimizes `remProxObj` on `domG`. -/
theorem remProx_mem_and_isMinOn {domG : Set E} {g ψ : E → ℝ} {x₀ z : E} {A : ℝ}
    (hex : ∃ x ∈ domG, IsMinOn (remProxObj g ψ x₀ z A) domG x) :
    remProx domG g ψ x₀ z A ∈ domG ∧
      IsMinOn (remProxObj g ψ x₀ z A) domG (remProx domG g ψ x₀ z A) := by
  classical
  rw [remProx, dite_eq_left_of_eq_true (eq_true hex)]
  exact Classical.choose_spec hex

private lemma lowerSemicontinuousOn_bregmanDivergence_left {domG : Set E} {ψ : E → ℝ}
    (hψ : ContinuousOn ψ domG) (x₀ : E) :
    LowerSemicontinuousOn (fun u ↦ bregmanDivergence ψ u x₀) domG := by
  have hcont : ContinuousOn (fun u ↦ ψ u - ψ x₀ - fderiv ℝ ψ x₀ (u - x₀)) domG := by
    refine (hψ.sub continuousOn_const).sub ?_
    exact ((fderiv ℝ ψ x₀).continuous.comp (continuous_id.sub continuous_const)).continuousOn
  exact (hcont.congr fun u _ ↦ bregmanDivergence_def ψ u x₀).lowerSemicontinuousOn

/-- On a nonempty compact domain `domG`, if `g` is lower semicontinuous on `domG`, `ψ` is
continuous on `domG`, and `0 ≤ A`, then `remProxObj g ψ x₀ z A` attains a minimum on `domG`. -/
theorem exists_isMinOn_remProxObj_of_isCompact {domG : Set E} {g ψ : E → ℝ} {x₀ z : E} {A : ℝ}
    (hne : domG.Nonempty) (hcomp : IsCompact domG)
    (hg : LowerSemicontinuousOn g domG) (hψ : ContinuousOn ψ domG) (hA : 0 ≤ A) :
    ∃ x ∈ domG, IsMinOn (remProxObj g ψ x₀ z A) domG x := by
  have hlsc : LowerSemicontinuousOn (remProxObj g ψ x₀ z A) domG := by
    have h1 : LowerSemicontinuousOn (fun u ↦ ⟪z, u⟫_ℝ) domG :=
      (continuous_const.inner continuous_id).continuousOn.lowerSemicontinuousOn
    have h2 : LowerSemicontinuousOn (fun u ↦ A * g u) domG :=
      (continuous_const.mul continuous_id).comp_lowerSemicontinuousOn hg fun _ _ h ↦
        mul_le_mul_of_nonneg_left h hA
    have h3 : LowerSemicontinuousOn (fun u ↦ bregmanDivergence ψ u x₀) domG :=
      lowerSemicontinuousOn_bregmanDivergence_left hψ x₀
    exact (h1.add h2).add h3
  exact hlsc.exists_isMinOn hne hcomp

/-- On a nonempty closed convex domain `domG` in a finite-dimensional real inner product space, if
`ψ` is `1`-strongly convex wrt `pNorm` (`TauCeti.IsDualNormPair pNorm qNorm`) and continuous on
`domG`, and `g` is convex and lower semicontinuous on `domG`, then `remProxObj g ψ x₀ z A` attains
a minimum on `domG` for every `A ≥ 0`. -/
theorem exists_isMinOn_remProxObj_of_closed [FiniteDimensional ℝ E]
    {domG : Set E} {pNorm qNorm g ψ : E → ℝ} {x₀ z : E} {A : ℝ}
    (hne : domG.Nonempty) (hclosed : IsClosed domG)
    (hd : TauCeti.IsDualNormPair pNorm qNorm)
    (hψ_sc : TauCeti.IsStronglyConvexWrt domG pNorm 1 ψ) (hψ_cont : ContinuousOn ψ domG)
    (hg_conv : ConvexOn ℝ domG g) (hg_lsc : LowerSemicontinuousOn g domG) (hA : 0 ≤ A) :
    ∃ x ∈ domG, IsMinOn (remProxObj g ψ x₀ z A) domG x := by
  obtain ⟨y₀, hy₀⟩ := hne
  let f : E → ℝ := remProxObj g ψ x₀ z A
  have hf_lsc : LowerSemicontinuousOn f domG := by
    have h1 : LowerSemicontinuousOn (fun u ↦ ⟪z, u⟫_ℝ) domG :=
      (continuous_const.inner continuous_id).continuousOn.lowerSemicontinuousOn
    have h2 : LowerSemicontinuousOn (fun u ↦ A * g u) domG :=
      (continuous_const.mul continuous_id).comp_lowerSemicontinuousOn hg_lsc fun _ _ h ↦
        mul_le_mul_of_nonneg_left h hA
    have h3 : LowerSemicontinuousOn (fun u ↦ bregmanDivergence ψ u x₀) domG :=
      lowerSemicontinuousOn_bregmanDivergence_left hψ_cont x₀
    exact (h1.add h2).add h3
  have hf_sc_wrt : TauCeti.IsStronglyConvexWrt domG pNorm 1 f := by
    have hconv_lin :
        ConvexOn ℝ domG (fun u ↦ ⟪z, u⟫_ℝ - ψ x₀ - fderiv ℝ ψ x₀ (u - x₀)) := by
      let L : E →ₗ[ℝ] ℝ := (innerSL ℝ z).toLinearMap - (fderiv ℝ ψ x₀).toLinearMap
      have hL : ConvexOn ℝ domG (fun u ↦ L u + (fderiv ℝ ψ x₀ x₀ - ψ x₀)) :=
        (L.convexOn hψ_sc.1).add_const _
      refine hL.congr fun u _ ↦ ?_
      simp only [L, LinearMap.sub_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
        map_sub]
      ring
    have hlin0 : TauCeti.IsStronglyConvexWrt domG pNorm 0
        (fun u ↦ ⟪z, u⟫_ℝ - ψ x₀ - fderiv ℝ ψ x₀ (u - x₀)) :=
      TauCeti.isStronglyConvexWrt_zero_iff.mpr hconv_lin
    have hg0 : TauCeti.IsStronglyConvexWrt domG pNorm 0 (fun u ↦ A * g u) :=
      TauCeti.isStronglyConvexWrt_zero_iff.mpr (hg_conv.smul hA)
    have htot := (hlin0.add hg0).add hψ_sc
    rw [zero_add, zero_add] at htot
    refine ⟨htot.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have h2 := htot.2 hx hy ha hb hab
    have hfeq : ∀ u, (⟪z, u⟫_ℝ - ψ x₀ - fderiv ℝ ψ x₀ (u - x₀)) + A * g u + ψ u = f u := by
      intro u
      dsimp only [f]
      rw [remProxObj_apply, bregmanDivergence_def]
      ring
    simpa only [hfeq] using h2
  obtain ⟨m, hm_pos, hf_strong⟩ :=
    Optimization.strongConvexOn_of_isStronglyConvexWrt_isDualNormPair hd hf_sc_wrt one_pos
  let K₁ : Set E := domG ∩ Metric.closedBall y₀ 1
  have hK₁_comp : IsCompact K₁ :=
    (isCompact_closedBall y₀ 1).of_isClosed_subset
      (hclosed.inter Metric.isClosed_closedBall) Set.inter_subset_right
  have hK₁_ne : K₁.Nonempty := ⟨y₀, hy₀, Metric.mem_closedBall_self zero_le_one⟩
  obtain ⟨w₀, _, hw₀_min⟩ := (hf_lsc.mono Set.inter_subset_left).exists_isMinOn hK₁_ne hK₁_comp
  let M₀ : ℝ := f w₀
  let R₀ : ℝ := max 1 (1 + 2 * (1 + |f y₀ - M₀|) / m)
  have hR₀_ge : 1 ≤ R₀ := le_max_left _ _
  have hcoer : ∀ u ∈ domG, R₀ < ‖u - y₀‖ → f y₀ < f u := by
    intro u hu hR
    have hR1 : 1 < ‖u - y₀‖ := lt_of_le_of_lt hR₀_ge hR
    have hnorm_pos : 0 < ‖u - y₀‖ := lt_trans zero_lt_one hR1
    let t : ℝ := ‖u - y₀‖⁻¹
    have ht_pos : 0 < t := inv_pos.mpr hnorm_pos
    have ht_lt : t < 1 := inv_lt_one_of_one_lt₀ hR1
    let w : E := (1 - t) • y₀ + t • u
    have hw_dom : w ∈ domG :=
      hψ_sc.1 hy₀ hu (sub_nonneg.mpr ht_lt.le) ht_pos.le (sub_add_cancel 1 t)
    have hw_ball : w ∈ Metric.closedBall y₀ 1 := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hsub : w - y₀ = t • (u - y₀) := by dsimp only [w]; module
      rw [hsub, norm_smul, Real.norm_of_nonneg ht_pos.le]
      simp only [t, inv_mul_cancel₀ hnorm_pos.ne', le_refl]
    have hM₀_le : M₀ ≤ f w := hw₀_min ⟨hw_dom, hw_ball⟩
    have hsc := hf_strong.2 hy₀ hu (sub_nonneg.mpr ht_lt.le) ht_pos.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at hsc
    rw [norm_sub_rev] at hsc
    have hcomb : t * (f u - f y₀) ≥
        (M₀ - f y₀) + (1 - t) * t * (m / 2 * ‖u - y₀‖ ^ 2) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hcomb hnorm_pos.le
    have hleft : ‖u - y₀‖ * (t * (f u - f y₀)) = f u - f y₀ := by
      dsimp only [t]
      field_simp [hnorm_pos.ne']
    have hright : ‖u - y₀‖ * ((M₀ - f y₀) + (1 - t) * t * (m / 2 * ‖u - y₀‖ ^ 2)) =
        ‖u - y₀‖ * ((M₀ - f y₀) + (m / 2) * (‖u - y₀‖ - 1)) := by
      dsimp only [t]
      field_simp [hnorm_pos.ne']
    rw [hleft, hright] at hmul
    have hR2 : 1 + 2 * (1 + |f y₀ - M₀|) / m < ‖u - y₀‖ :=
      lt_of_le_of_lt (le_max_right _ _) hR
    have hquad : 1 < (M₀ - f y₀) + (m / 2) * (‖u - y₀‖ - 1) := by
      have hm_mul : (m / 2) * (2 * (1 + |f y₀ - M₀|) / m) < (m / 2) * (‖u - y₀‖ - 1) :=
        mul_lt_mul_of_pos_left (by linarith) (half_pos hm_pos)
      have hsimp : (m / 2) * (2 * (1 + |f y₀ - M₀|) / m) = 1 + |f y₀ - M₀| := by
        field_simp [hm_pos.ne']
      rw [hsimp] at hm_mul
      linarith [le_abs_self (f y₀ - M₀)]
    have hpos_rhs : 0 < ‖u - y₀‖ * ((M₀ - f y₀) + (m / 2) * (‖u - y₀‖ - 1)) :=
      mul_pos hnorm_pos (lt_trans zero_lt_one hquad)
    linarith
  let K : Set E := domG ∩ Metric.closedBall y₀ R₀
  have hK_comp : IsCompact K :=
    (isCompact_closedBall y₀ R₀).of_isClosed_subset
      (hclosed.inter Metric.isClosed_closedBall) Set.inter_subset_right
  have hK_ne : K.Nonempty := ⟨y₀, hy₀, Metric.mem_closedBall_self (le_trans zero_le_one hR₀_ge)⟩
  obtain ⟨xStar, hxStar_mem, hxStar_min⟩ :=
    (hf_lsc.mono Set.inter_subset_left).exists_isMinOn hK_ne hK_comp
  refine ⟨xStar, hxStar_mem.1, fun u hu ↦ ?_⟩
  by_cases hball : ‖u - y₀‖ ≤ R₀
  · exact hxStar_min ⟨hu, Metric.mem_closedBall.mpr (by rwa [dist_eq_norm])⟩
  · have hlt : f xStar ≤ f y₀ := hxStar_min ⟨hy₀, Metric.mem_closedBall_self (by linarith)⟩
    exact hlt.trans (hcoer u hu (lt_of_not_ge hball)).le

end ProxSubproblem

section DeterministicAlgorithm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Cumulative step-size weights `A_k = ∑ i ∈ Finset.Icc 1 k, a i` (`A_0 = 0`). -/
def remA (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 k, a i

@[simp, grind =]
theorem remA_zero (a : ℕ → ℝ) : remA a 0 = 0 := by
  simp [remA]

@[simp, grind =]
theorem remA_succ (a : ℕ → ℝ) (k : ℕ) : remA a (k + 1) = remA a k + a (k + 1) := by
  have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : k + 1 ∉ Finset.Icc 1 k := by
    simp only [Finset.mem_Icc]
    omega
  rw [remA, hsplit, Finset.sum_insert hnot, add_comm]
  rfl

/-- Nonnegativity of cumulative weights `remA a k` when step sizes `a i ≥ 0`. -/
theorem remA_nonneg {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (k : ℕ) : 0 ≤ remA a k :=
  Finset.sum_nonneg fun i _ ↦ ha i

/-- Monotonicity of cumulative weights `remA a k` when step sizes `a i ≥ 0`. -/
theorem remA_mono {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) {m n : ℕ} (hmn : m ≤ n) :
    remA a m ≤ remA a n :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hmn) fun i _ _ ↦ ha i

private structure RemState (E : Type*) (m : ℕ) where
  x : E
  z : E
  ftildeCurr : Fin m → E
  ftildePrev : Fin m → E

private noncomputable def remStateDet (domG : Set E) {m : ℕ} (Fcomp : Fin m → E → E)
    (g ψ : E → ℝ) (x₀ : E) (p : Fin m → ℝ) (a : ℕ → ℝ)
    (jSeq j'Seq : ℕ → Fin m) : ℕ → RemState E m
  | 0 =>
    { x := x₀
      z := 0
      ftildeCurr := fun j ↦ Fcomp j x₀
      ftildePrev := fun j ↦ Fcomp j x₀ }
  | k + 1 =>
    let st := remStateDet domG Fcomp g ψ x₀ p a jSeq j'Seq k
    let ftilde := ∑ j : Fin m, st.ftildeCurr j
    let jk := jSeq (k + 1)
    let fhat := ftilde + (a k / (a (k + 1) * p jk)) • (Fcomp jk st.x - st.ftildePrev jk)
    let zNext := st.z + a (k + 1) • fhat
    let xNext := remProx domG g ψ x₀ zNext (remA a (k + 1))
    let ftildeNext := fun j ↦ if j'Seq (k + 1) = j then Fcomp j xNext else st.ftildeCurr j
    { x := xNext
      z := zNext
      ftildeCurr := ftildeNext
      ftildePrev := st.ftildeCurr }

/-- Pathwise iterate `x_k` of Algorithm 1. -/
noncomputable def remXDet (domG : Set E) {m : ℕ} (Fcomp : Fin m → E → E)
    (g ψ : E → ℝ) (x₀ : E) (p : Fin m → ℝ) (a : ℕ → ℝ)
    (jSeq j'Seq : ℕ → Fin m) (k : ℕ) : E :=
  (remStateDet domG Fcomp g ψ x₀ p a jSeq j'Seq k).x

/-- Pathwise cumulative dual vector `z_k` of Algorithm 1. -/
noncomputable def remZDet (domG : Set E) {m : ℕ} (Fcomp : Fin m → E → E)
    (g ψ : E → ℝ) (x₀ : E) (p : Fin m → ℝ) (a : ℕ → ℝ)
    (jSeq j'Seq : ℕ → Fin m) (k : ℕ) : E :=
  (remStateDet domG Fcomp g ψ x₀ p a jSeq j'Seq k).z

/-- Pathwise estimator table entry `\widetilde{F}_{k, j}` of Algorithm 1. -/
noncomputable def remFtildeEntryDet (domG : Set E) {m : ℕ} (Fcomp : Fin m → E → E)
    (g ψ : E → ℝ) (x₀ : E) (p : Fin m → ℝ) (a : ℕ → ℝ)
    (jSeq j'Seq : ℕ → Fin m) (k : ℕ) (j : Fin m) : E :=
  (remStateDet domG Fcomp g ψ x₀ p a jSeq j'Seq k).ftildeCurr j

/-- Pathwise full estimator `\widetilde{F}_k = ∑ j, \widetilde{F}_{k, j}` of Algorithm 1. -/
noncomputable def remFtildeDet (domG : Set E) {m : ℕ} (Fcomp : Fin m → E → E)
    (g ψ : E → ℝ) (x₀ : E) (p : Fin m → ℝ) (a : ℕ → ℝ)
    (jSeq j'Seq : ℕ → Fin m) (k : ℕ) : E :=
  ∑ j : Fin m, remFtildeEntryDet domG Fcomp g ψ x₀ p a jSeq j'Seq k j

/-- Pathwise extrapolated operator `\widehat{F}_k` (`k ≥ 1`) of Algorithm 1 (`0` at `k = 0`). -/
noncomputable def remFhatDet (domG : Set E) {m : ℕ} (Fcomp : Fin m → E → E)
    (g ψ : E → ℝ) (x₀ : E) (p : Fin m → ℝ) (a : ℕ → ℝ)
    (jSeq j'Seq : ℕ → Fin m) : ℕ → E
  | 0 => 0
  | k + 1 =>
    let jk := jSeq (k + 1)
    remFtildeDet domG Fcomp g ψ x₀ p a jSeq j'Seq k +
      (a k / (a (k + 1) * p jk)) •
        (Fcomp jk (remXDet domG Fcomp g ψ x₀ p a jSeq j'Seq k) -
          (remStateDet domG Fcomp g ψ x₀ p a jSeq j'Seq k).ftildePrev jk)

/-- Pathwise weighted ergodic average `\bar{x}_k = A_k^{-1} ∑ i ∈ Icc 1 k, a_i x_i`. -/
noncomputable def remAvgXDet (domG : Set E) {m : ℕ} (Fcomp : Fin m → E → E)
    (g ψ : E → ℝ) (x₀ : E) (p : Fin m → ℝ) (a : ℕ → ℝ)
    (jSeq j'Seq : ℕ → Fin m) (k : ℕ) : E :=
  (remA a k)⁻¹ • ∑ i ∈ Finset.Icc 1 k, a i • remXDet domG Fcomp g ψ x₀ p a jSeq j'Seq i

/-- Expansion of `remFtildeDet` as a finite sum over `remFtildeEntryDet`. -/
theorem remFtildeDet_apply (domG : Set E) {m : ℕ} (Fcomp : Fin m → E → E)
    (g ψ : E → ℝ) (x₀ : E) (p : Fin m → ℝ) (a : ℕ → ℝ)
    (jSeq j'Seq : ℕ → Fin m) (k : ℕ) :
    remFtildeDet domG Fcomp g ψ x₀ p a jSeq j'Seq k =
      ∑ j : Fin m, remFtildeEntryDet domG Fcomp g ψ x₀ p a jSeq j'Seq k j := by
  rfl

/-- Expansion of `remAvgXDet` as the `remA a k`-weighted average of `remXDet`. -/
theorem remAvgXDet_apply (domG : Set E) {m : ℕ} (Fcomp : Fin m → E → E)
    (g ψ : E → ℝ) (x₀ : E) (p : Fin m → ℝ) (a : ℕ → ℝ)
    (jSeq j'Seq : ℕ → Fin m) (k : ℕ) :
    remAvgXDet domG Fcomp g ψ x₀ p a jSeq j'Seq k =
      (remA a k)⁻¹ •
        ∑ i ∈ Finset.Icc 1 k, a i • remXDet domG Fcomp g ψ x₀ p a jSeq j'Seq i := by
  rfl

@[simp, grind =]
theorem remXDet_zero (domG : Set E) {m : ℕ} (Fcomp : Fin m → E → E)
    (g ψ : E → ℝ) (x₀ : E) (p : Fin m → ℝ) (a : ℕ → ℝ) (jSeq j'Seq : ℕ → Fin m) :
    remXDet domG Fcomp g ψ x₀ p a jSeq j'Seq 0 = x₀ := by
  rfl

@[simp, grind =]
theorem remZDet_zero (domG : Set E) {m : ℕ} (Fcomp : Fin m → E → E)
    (g ψ : E → ℝ) (x₀ : E) (p : Fin m → ℝ) (a : ℕ → ℝ) (jSeq j'Seq : ℕ → Fin m) :
    remZDet domG Fcomp g ψ x₀ p a jSeq j'Seq 0 = 0 := by
  rfl

@[simp, grind =]
theorem remFhatDet_zero (domG : Set E) {m : ℕ} (Fcomp : Fin m → E → E)
    (g ψ : E → ℝ) (x₀ : E) (p : Fin m → ℝ) (a : ℕ → ℝ) (jSeq j'Seq : ℕ → Fin m) :
    remFhatDet domG Fcomp g ψ x₀ p a jSeq j'Seq 0 = 0 := by
  rfl

@[simp, grind =]
theorem remFtildeEntryDet_zero (domG : Set E) {m : ℕ} (Fcomp : Fin m → E → E)
    (g ψ : E → ℝ) (x₀ : E) (p : Fin m → ℝ) (a : ℕ → ℝ) (jSeq j'Seq : ℕ → Fin m) (j : Fin m) :
    remFtildeEntryDet domG Fcomp g ψ x₀ p a jSeq j'Seq 0 j = Fcomp j x₀ := by
  rfl

/-- At `k = 0`, the full estimator table sum `remFtildeDet` equals `F x₀`. -/
theorem remFtildeDet_zero_eq {domG : Set E} {F : E → E} {m : ℕ} {Fcomp : Fin m → E → E}
    (hsum : IsFiniteSumDecomp domG F Fcomp) {g ψ : E → ℝ} {x₀ : E} (hx₀ : x₀ ∈ domG)
    (p : Fin m → ℝ) (a : ℕ → ℝ) (jSeq j'Seq : ℕ → Fin m) :
    remFtildeDet domG Fcomp g ψ x₀ p a jSeq j'Seq 0 = F x₀ := by
  rw [remFtildeDet]
  simp only [remFtildeEntryDet_zero]
  exact (isFiniteSumDecomp_iff.mp hsum x₀ hx₀).symm

private lemma remStateDet_ftildePrev_eq (domG : Set E) {m : ℕ} (Fcomp : Fin m → E → E)
    (g ψ : E → ℝ) (x₀ : E) (p : Fin m → ℝ) (a : ℕ → ℝ) (jSeq j'Seq : ℕ → Fin m) (k : ℕ) :
    (remStateDet domG Fcomp g ψ x₀ p a jSeq j'Seq k).ftildePrev =
      remFtildeEntryDet domG Fcomp g ψ x₀ p a jSeq j'Seq (k - 1) := by
  cases k with
  | zero => rfl
  | succ n => rfl

@[simp, grind =]
theorem remFhatDet_succ (domG : Set E) {m : ℕ} (Fcomp : Fin m → E → E)
    (g ψ : E → ℝ) (x₀ : E) (p : Fin m → ℝ) (a : ℕ → ℝ) (jSeq j'Seq : ℕ → Fin m) (k : ℕ) :
    remFhatDet domG Fcomp g ψ x₀ p a jSeq j'Seq (k + 1) =
      remFtildeDet domG Fcomp g ψ x₀ p a jSeq j'Seq k +
        (a k / (a (k + 1) * p (jSeq (k + 1)))) •
          (Fcomp (jSeq (k + 1)) (remXDet domG Fcomp g ψ x₀ p a jSeq j'Seq k) -
            remFtildeEntryDet domG Fcomp g ψ x₀ p a jSeq j'Seq (k - 1) (jSeq (k + 1))) := by
  rw [remFhatDet, remStateDet_ftildePrev_eq]

/-- When `a 0 = 0`, the initial extrapolated operator satisfies `\widehat{F}_1 = \widetilde{F}_0`.
-/
theorem remFhatDet_one (domG : Set E) {m : ℕ} (Fcomp : Fin m → E → E)
    (g ψ : E → ℝ) (x₀ : E) (p : Fin m → ℝ) {a : ℕ → ℝ} (ha0 : a 0 = 0)
    (jSeq j'Seq : ℕ → Fin m) :
    remFhatDet domG Fcomp g ψ x₀ p a jSeq j'Seq 1 =
      remFtildeDet domG Fcomp g ψ x₀ p a jSeq j'Seq 0 := by
  rw [remFhatDet_succ, ha0, zero_div, zero_smul, add_zero]

@[simp, grind =]
theorem remZDet_succ (domG : Set E) {m : ℕ} (Fcomp : Fin m → E → E)
    (g ψ : E → ℝ) (x₀ : E) (p : Fin m → ℝ) (a : ℕ → ℝ) (jSeq j'Seq : ℕ → Fin m) (k : ℕ) :
    remZDet domG Fcomp g ψ x₀ p a jSeq j'Seq (k + 1) =
      remZDet domG Fcomp g ψ x₀ p a jSeq j'Seq k +
        a (k + 1) • remFhatDet domG Fcomp g ψ x₀ p a jSeq j'Seq (k + 1) := by
  rw [remZDet, remStateDet, remFhatDet, remFtildeDet]
  rfl

@[simp, grind =]
theorem remXDet_succ (domG : Set E) {m : ℕ} (Fcomp : Fin m → E → E)
    (g ψ : E → ℝ) (x₀ : E) (p : Fin m → ℝ) (a : ℕ → ℝ) (jSeq j'Seq : ℕ → Fin m) (k : ℕ) :
    remXDet domG Fcomp g ψ x₀ p a jSeq j'Seq (k + 1) =
      remProx domG g ψ x₀
        (remZDet domG Fcomp g ψ x₀ p a jSeq j'Seq (k + 1)) (remA a (k + 1)) := by
  rfl

@[simp, grind =]
theorem remFtildeEntryDet_succ (domG : Set E) {m : ℕ} (Fcomp : Fin m → E → E)
    (g ψ : E → ℝ) (x₀ : E) (p : Fin m → ℝ) (a : ℕ → ℝ)
    (jSeq j'Seq : ℕ → Fin m) (k : ℕ) (j : Fin m) :
    remFtildeEntryDet domG Fcomp g ψ x₀ p a jSeq j'Seq (k + 1) j =
      if j'Seq (k + 1) = j then
        Fcomp j (remXDet domG Fcomp g ψ x₀ p a jSeq j'Seq (k + 1))
      else
        remFtildeEntryDet domG Fcomp g ψ x₀ p a jSeq j'Seq k j := by
  rfl

/-- Cumulative representation `z_k = ∑ i ∈ Icc 1 k, a_i \widehat{F}_i`. -/
theorem remZDet_eq_sum (domG : Set E) {m : ℕ} (Fcomp : Fin m → E → E)
    (g ψ : E → ℝ) (x₀ : E) (p : Fin m → ℝ) (a : ℕ → ℝ) (jSeq j'Seq : ℕ → Fin m) (k : ℕ) :
    remZDet domG Fcomp g ψ x₀ p a jSeq j'Seq k =
      ∑ i ∈ Finset.Icc 1 k, a i • remFhatDet domG Fcomp g ψ x₀ p a jSeq j'Seq i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by
      simp only [Finset.mem_Icc]
      omega
    rw [remZDet_succ, ih, hsplit, Finset.sum_insert hnot, add_comm]

/-- Exact equivalence `\eqref{eq:alg-iteration}` between Algorithm 1's `z_k`-subproblem
(`remProxObj`) and the weighted cumulative dual-averaging objective over `i ∈ Icc 1 k`. -/
theorem remProxObj_remZDet_eq_sum (domG : Set E) {m : ℕ} (Fcomp : Fin m → E → E)
    (g ψ : E → ℝ) (x₀ : E) (p : Fin m → ℝ) (a : ℕ → ℝ) (jSeq j'Seq : ℕ → Fin m)
    (k : ℕ) (u : E) :
    remProxObj g ψ x₀ (remZDet domG Fcomp g ψ x₀ p a jSeq j'Seq k) (remA a k) u =
      (∑ i ∈ Finset.Icc 1 k,
        a i * (⟪remFhatDet domG Fcomp g ψ x₀ p a jSeq j'Seq i, u⟫_ℝ + g u)) +
        bregmanDivergence ψ u x₀ := by
  rw [remProxObj_apply, remZDet_eq_sum, remA, sum_inner, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine congrArg (· + bregmanDivergence ψ u x₀) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [real_inner_smul_left]
  ring

/-- Pathwise iterates `remXDet` remain in `domG` for all `k` and minimize `remProxObj` on `domG`
for all `k ≥ 1` whenever the proximal subproblem admits a minimizer. -/
theorem remXDet_mem_and_isMinOn {domG : Set E} {m : ℕ} {Fcomp : Fin m → E → E}
    {g ψ : E → ℝ} {x₀ : E} (hx₀ : x₀ ∈ domG) {p : Fin m → ℝ} {a : ℕ → ℝ}
    (jSeq j'Seq : ℕ → Fin m)
    (hex : ∀ zPt A, 0 ≤ A → ∃ x ∈ domG, IsMinOn (remProxObj g ψ x₀ zPt A) domG x)
    (ha_nn : ∀ i, 0 ≤ a i) (k : ℕ) :
    remXDet domG Fcomp g ψ x₀ p a jSeq j'Seq k ∈ domG ∧
      (1 ≤ k →
        IsMinOn (remProxObj g ψ x₀ (remZDet domG Fcomp g ψ x₀ p a jSeq j'Seq k) (remA a k))
          domG (remXDet domG Fcomp g ψ x₀ p a jSeq j'Seq k)) := by
  cases k with
  | zero =>
    exact ⟨hx₀, fun h ↦ by omega⟩
  | succ k =>
    have hmin := remProx_mem_and_isMinOn
      (hex (remZDet domG Fcomp g ψ x₀ p a jSeq j'Seq (k + 1))
        (remA a (k + 1)) (remA_nonneg ha_nn _))
    rw [remXDet_succ]
    exact ⟨hmin.1, fun _ ↦ hmin.2⟩

end DeterministicAlgorithm

section BlockSeparableEquivalence

private lemma blockProj_remFtildeEntryDet_eq {d m : ℕ} {blocks : Fin m → Finset (Fin d)}
    (hb : IsBlockPartition blocks)
    (domG : Set (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g ψ : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (p : Fin m → ℝ) (a : ℕ → ℝ) (jSeq j'Seq : ℕ → Fin m) (n : ℕ) (j : Fin m) :
    let Fcomp := fun j' x ↦ blockProj blocks j' (F x)
    blockProj blocks j (remFtildeEntryDet domG Fcomp g ψ x₀ p a jSeq j'Seq n j) =
        remFtildeEntryDet domG Fcomp g ψ x₀ p a jSeq j'Seq n j ∧
      ∀ j₀, j₀ ≠ j →
        blockProj blocks j (remFtildeEntryDet domG Fcomp g ψ x₀ p a jSeq j'Seq n j₀) = 0 := by
  intro Fcomp
  induction n with
  | zero =>
    refine ⟨blockProj_idem blocks j _, fun j₀ hne ↦ ?_⟩
    exact blockProj_comp_eq_zero hb hne.symm _
  | succ n ih =>
    refine ⟨?_, fun j₀ hne ↦ ?_⟩
    · simp only [remFtildeEntryDet_succ]
      split_ifs
      · exact blockProj_idem blocks j _
      · exact ih.1
    · simp only [remFtildeEntryDet_succ]
      split_ifs
      · exact blockProj_comp_eq_zero hb hne.symm _
      · exact ih.2 j₀ hne

private lemma blockProj_remFtildeDet_eq {d m : ℕ} {blocks : Fin m → Finset (Fin d)}
    (hb : IsBlockPartition blocks)
    (domG : Set (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g ψ : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (p : Fin m → ℝ) (a : ℕ → ℝ) (jSeq j'Seq : ℕ → Fin m) (n : ℕ) (j : Fin m) :
    let Fcomp := fun j' x ↦ blockProj blocks j' (F x)
    blockProj blocks j (remFtildeDet domG Fcomp g ψ x₀ p a jSeq j'Seq n) =
      remFtildeEntryDet domG Fcomp g ψ x₀ p a jSeq j'Seq n j := by
  intro Fcomp
  have hmem := blockProj_remFtildeEntryDet_eq hb domG F g ψ x₀ p a jSeq j'Seq n j
  rw [remFtildeDet, map_sum, Finset.sum_eq_single j]
  · exact hmem.1
  · intro j₀ _ hne
    exact hmem.2 j₀ hne
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- In the block-coordinate setting (`Fcomp j x = blockProj blocks j (F x)`), `\widehat{F}_{k+1}`
equals `\widetilde{F}_k + (a_k / (a_{k+1} p_{j_{k+1}})) U^{j_{k+1}} (F(x_k) - \widetilde{F}_{k-1})`
(`\eqref{eq:F-hat-def}`). -/
theorem remFhatDet_block_eq {d m : ℕ} {blocks : Fin m → Finset (Fin d)}
    (hb : IsBlockPartition blocks)
    (domG : Set (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g ψ : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (p : Fin m → ℝ) (a : ℕ → ℝ) (jSeq j'Seq : ℕ → Fin m) (k : ℕ) :
    let Fcomp := fun j x ↦ blockProj blocks j (F x)
    remFhatDet domG Fcomp g ψ x₀ p a jSeq j'Seq (k + 1) =
      remFtildeDet domG Fcomp g ψ x₀ p a jSeq j'Seq k +
        (a k / (a (k + 1) * p (jSeq (k + 1)))) •
          blockProj blocks (jSeq (k + 1))
            (F (remXDet domG Fcomp g ψ x₀ p a jSeq j'Seq k) -
              remFtildeDet domG Fcomp g ψ x₀ p a jSeq j'Seq (k - 1)) := by
  intro Fcomp
  rw [remFhatDet_succ, map_sub,
    blockProj_remFtildeDet_eq hb domG F g ψ x₀ p a jSeq j'Seq (k - 1) (jSeq (k + 1))]

private lemma remFtildeEntryDet_eq_of_not_selected {d m : ℕ} {blocks : Fin m → Finset (Fin d)}
    (domG : Set (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g ψ : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (p : Fin m → ℝ) (a : ℕ → ℝ) (jSeq j'Seq : ℕ → Fin m)
    {s n : ℕ} (hsn : s ≤ n) (j : Fin m)
    (hmiss : ∀ r, s + 1 ≤ r → r ≤ n → j'Seq r ≠ j) :
    let Fcomp := fun j' x ↦ blockProj blocks j' (F x)
    remFtildeEntryDet domG Fcomp g ψ x₀ p a jSeq j'Seq n j =
      remFtildeEntryDet domG Fcomp g ψ x₀ p a jSeq j'Seq s j := by
  intro Fcomp
  induction n with
  | zero =>
    have : s = 0 := by omega
    subst this
    rfl
  | succ n ih =>
    rcases eq_or_lt_of_le hsn with rfl | hlt
    · rfl
    · have hne' := hmiss (n + 1) (by omega) le_rfl
      rw [remFtildeEntryDet_succ, ite_eq_right_iff.mpr fun heq ↦ absurd heq hne']
      exact ih (by omega) fun r hr1 hr2 ↦ hmiss r hr1 (by omega)

/-- Lazy block dual-vector identity: if `jSeq i ≠ j` for all `i ∈ Icc (s + 1) k` and
`j'Seq (i - 1) ≠ j` whenever `i ∈ Icc (s + 1) k` with `s + 1 < i` (i.e. `j'Seq r ≠ j` for
`r ∈ Icc (s + 1) (k - 1)`), then `U^j z_k = U^j z_s + (A_k - A_s) \widetilde{F}_{s, j}`.
(See `README.md` on `main.tex:220`.) -/
theorem blockProj_remZDet_eq_of_not_selected {d m : ℕ} {blocks : Fin m → Finset (Fin d)}
    (hb : IsBlockPartition blocks)
    (domG : Set (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g ψ : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (p : Fin m → ℝ) (a : ℕ → ℝ) (jSeq j'Seq : ℕ → Fin m)
    {s k : ℕ} (hsk : s ≤ k) (j : Fin m)
    (hmiss : ∀ i ∈ Finset.Icc (s + 1) k, jSeq i ≠ j ∧ (s + 1 < i → j'Seq (i - 1) ≠ j)) :
    let Fcomp := fun j' x ↦ blockProj blocks j' (F x)
    blockProj blocks j (remZDet domG Fcomp g ψ x₀ p a jSeq j'Seq k) =
      blockProj blocks j (remZDet domG Fcomp g ψ x₀ p a jSeq j'Seq s) +
        (remA a k - remA a s) • remFtildeEntryDet domG Fcomp g ψ x₀ p a jSeq j'Seq s j := by
  intro Fcomp
  induction k with
  | zero =>
    have : s = 0 := by omega
    subst this
    simp
  | succ k ih =>
    rcases eq_or_lt_of_le hsk with rfl | hlt
    · simp
    · have ih' := ih (by omega) fun i hi ↦ by
        have hi_le : i ≤ k := (Finset.mem_Icc.mp hi).2
        exact hmiss i (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, by omega⟩)
      have hmem : k + 1 ∈ Finset.Icc (s + 1) (k + 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
      have hne1 : jSeq (k + 1) ≠ j := (hmiss (k + 1) hmem).1
      have hftilde_const :
          remFtildeEntryDet domG Fcomp g ψ x₀ p a jSeq j'Seq k j =
            remFtildeEntryDet domG Fcomp g ψ x₀ p a jSeq j'Seq s j := by
        refine remFtildeEntryDet_eq_of_not_selected domG F g ψ x₀ p a jSeq j'Seq
          (by omega) j fun r hr1 hr2 ↦ ?_
        have hmem_r : r + 1 ∈ Finset.Icc (s + 1) (k + 1) :=
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        simpa only [Nat.add_sub_cancel] using (hmiss (r + 1) hmem_r).2 (by omega)
      have hproj_hat :
          blockProj blocks j (remFhatDet domG Fcomp g ψ x₀ p a jSeq j'Seq (k + 1)) =
            remFtildeEntryDet domG Fcomp g ψ x₀ p a jSeq j'Seq s j := by
        rw [remFhatDet_succ, map_add, map_smul,
          blockProj_remFtildeDet_eq hb domG F g ψ x₀ p a jSeq j'Seq k j, hftilde_const]
        have hzero : blockProj blocks j
            (Fcomp (jSeq (k + 1)) (remXDet domG Fcomp g ψ x₀ p a jSeq j'Seq k) -
              remFtildeEntryDet domG Fcomp g ψ x₀ p a jSeq j'Seq (k - 1) (jSeq (k + 1))) = 0 := by
          rw [map_sub]
          have h1 : blockProj blocks j (Fcomp (jSeq (k + 1))
              (remXDet domG Fcomp g ψ x₀ p a jSeq j'Seq k)) = 0 :=
            blockProj_comp_eq_zero hb hne1.symm _
          have h2 : blockProj blocks j
              (remFtildeEntryDet domG Fcomp g ψ x₀ p a jSeq j'Seq (k - 1) (jSeq (k + 1))) = 0 :=
            (blockProj_remFtildeEntryDet_eq hb domG F g ψ x₀ p a jSeq j'Seq (k - 1) j).2
              (jSeq (k + 1)) hne1
          rw [h1, h2, sub_zero]
        rw [hzero, smul_zero, add_zero]
      rw [remZDet_succ, map_add, map_smul, ih', hproj_hat, remA_succ]
      module

/-- Block-separable proximal equivalence (`\eqref{xk-equiv-block-def}`): when `domG`, `g`, and
`D_ψ(·, x₀)` decompose as block sums over `blocks`, `x` minimizes `remProxObj` on `domG` iff each
block `blockProj blocks j x` minimizes the `j`-th block subproblem. -/
theorem isMinOn_remProxObj_iff_block {d m : ℕ} {blocks : Fin m → Finset (Fin d)}
    (hb : IsBlockPartition blocks)
    {domG : Set (EuclideanSpace ℝ (Fin d))} {domBlock : Fin m → Set (EuclideanSpace ℝ (Fin d))}
    (hdom : ∀ u, u ∈ domG ↔ ∀ j, blockProj blocks j u ∈ domBlock j)
    (hdom_proj : ∀ j (v : EuclideanSpace ℝ (Fin d)), v ∈ domBlock j → blockProj blocks j v = v)
    {g ψ : EuclideanSpace ℝ (Fin d) → ℝ} {gBlock dBlock : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : IsBlockSeparable blocks g gBlock)
    {x₀ z : EuclideanSpace ℝ (Fin d)} {A : ℝ}
    (hD : ∀ u, bregmanDivergence ψ u x₀ = ∑ j : Fin m, dBlock j (blockProj blocks j u))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ domG) :
    IsMinOn (remProxObj g ψ x₀ z A) domG x ↔
      ∀ j, IsMinOn (fun uⱼ ↦ ⟪blockProj blocks j z, uⱼ⟫_ℝ + A * gBlock j uⱼ + dBlock j uⱼ)
        (domBlock j) (blockProj blocks j x) := by
  have hg_eq : ∀ u, g u = ∑ j : Fin m, gBlock j (blockProj blocks j u) :=
    isBlockSeparable_iff.mp hg
  have hobj : ∀ u, remProxObj g ψ x₀ z A u =
      ∑ j : Fin m, (⟪blockProj blocks j z, blockProj blocks j u⟫_ℝ +
        A * gBlock j (blockProj blocks j u) + dBlock j (blockProj blocks j u)) := by
    intro u
    rw [remProxObj_apply, hg_eq u, hD u, Finset.mul_sum]
    have hzin : ⟪z, u⟫_ℝ = ∑ j : Fin m, ⟪blockProj blocks j z, blockProj blocks j u⟫_ℝ := by
      calc
        ⟪z, u⟫_ℝ = ⟪∑ j : Fin m, blockProj blocks j z, u⟫_ℝ := by rw [sum_blockProj hb z]
        _ = ∑ j : Fin m, ⟪blockProj blocks j z, u⟫_ℝ := sum_inner _ _ _
        _ = ∑ j : Fin m, ⟪blockProj blocks j (blockProj blocks j z), u⟫_ℝ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [blockProj_idem]
        _ = ∑ j : Fin m, ⟪blockProj blocks j z, blockProj blocks j u⟫_ℝ := by
          refine Finset.sum_congr rfl fun j _ ↦ inner_blockProj_left blocks j _ _
    rw [hzin, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine ⟨fun hmin j v hv ↦ ?_, fun hmin u hu ↦ ?_⟩
  · let u : EuclideanSpace ℝ (Fin d) :=
      ∑ j' : Fin m, if j' = j then v else blockProj blocks j' x
    have hu_proj : ∀ j', blockProj blocks j' u = if j' = j then v else blockProj blocks j' x := by
      intro j'
      rw [map_sum, Finset.sum_eq_single j']
      · split_ifs with hj
        · subst hj
          exact hdom_proj j' v hv
        · exact blockProj_idem blocks j' _
      · intro j₀ _ hne
        split_ifs with hj₀
        · subst hj₀
          rw [← hdom_proj j₀ v hv]
          exact blockProj_comp_eq_zero hb hne.symm _
        · exact blockProj_comp_eq_zero hb hne.symm _
      · intro hj'
        exact absurd (Finset.mem_univ j') hj'
    have hu_mem : u ∈ domG := (hdom u).mpr fun j' ↦ by
      rw [hu_proj j']
      split_ifs with hj'
      · subst hj'
        exact hv
      · exact (hdom x).mp hx j'
    have hle := hmin hu_mem
    change remProxObj g ψ x₀ z A x ≤ remProxObj g ψ x₀ z A u at hle
    rw [hobj x, hobj u] at hle
    have hdiff : ∀ j', j' ≠ j →
        ⟪blockProj blocks j' z, blockProj blocks j' x⟫_ℝ +
          A * gBlock j' (blockProj blocks j' x) + dBlock j' (blockProj blocks j' x) =
        ⟪blockProj blocks j' z, blockProj blocks j' u⟫_ℝ +
          A * gBlock j' (blockProj blocks j' u) + dBlock j' (blockProj blocks j' u) := by
      intro j' hne
      rw [hu_proj j', ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    have hj_u : blockProj blocks j u = v := by simp [hu_proj j]
    have hsplit_x := Finset.add_sum_erase Finset.univ (fun j' ↦
      ⟪blockProj blocks j' z, blockProj blocks j' x⟫_ℝ +
        A * gBlock j' (blockProj blocks j' x) + dBlock j' (blockProj blocks j' x))
      (Finset.mem_univ j)
    have hsplit_u := Finset.add_sum_erase Finset.univ (fun j' ↦
      ⟪blockProj blocks j' z, blockProj blocks j' u⟫_ℝ +
        A * gBlock j' (blockProj blocks j' u) + dBlock j' (blockProj blocks j' u))
      (Finset.mem_univ j)
    have htail : ∑ j' ∈ Finset.univ.erase j,
        (⟪blockProj blocks j' z, blockProj blocks j' x⟫_ℝ +
          A * gBlock j' (blockProj blocks j' x) + dBlock j' (blockProj blocks j' x)) =
        ∑ j' ∈ Finset.univ.erase j,
        (⟪blockProj blocks j' z, blockProj blocks j' u⟫_ℝ +
          A * gBlock j' (blockProj blocks j' u) + dBlock j' (blockProj blocks j' u)) :=
      Finset.sum_congr rfl fun j' hj' ↦ hdiff j' (Finset.ne_of_mem_erase hj')
    change (fun uⱼ ↦ ⟪blockProj blocks j z, uⱼ⟫_ℝ + A * gBlock j uⱼ + dBlock j uⱼ)
        (blockProj blocks j x) ≤
      (fun uⱼ ↦ ⟪blockProj blocks j z, uⱼ⟫_ℝ + A * gBlock j uⱼ + dBlock j uⱼ) v
    rw [← hj_u]
    rw [← hsplit_x, ← hsplit_u, htail] at hle
    exact le_of_add_le_add_right hle
  · change remProxObj g ψ x₀ z A x ≤ remProxObj g ψ x₀ z A u
    rw [hobj x, hobj u]
    exact Finset.sum_le_sum fun j _ ↦ hmin j ((hdom u).mp hu j)

/-- Non-degenerate joint witness for `isMinOn_remProxObj_iff_block` on `ℝ²` with coordinate
blocks `{0}`, `{1}`, `g u = ‖u‖ ^ 2 ≠ 0`, `ψ u = (1 / 2) * ‖u‖ ^ 2`, and `(x₀, z, A) = (0, 0, 1)`.
-/
theorem exists_isBlockSeparable_remProx_witness :
    ∃ (blocks : Fin 2 → Finset (Fin 2))
      (domBlock : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)))
      (g ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
      (gBlock dBlock : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ),
      IsBlockPartition blocks ∧ g ≠ 0 ∧ IsBlockSeparable blocks g gBlock ∧
      (∀ u, u ∈ Set.univ ↔ ∀ j, blockProj blocks j u ∈ domBlock j) ∧
      (∀ j v, v ∈ domBlock j → blockProj blocks j v = v) ∧
      (∀ u, bregmanDivergence ψ u 0 = ∑ j : Fin 2, dBlock j (blockProj blocks j u)) ∧
      IsMinOn (remProxObj g ψ 0 0 1) Set.univ 0 := by
  let blocks : Fin 2 → Finset (Fin 2) := ![{0}, {1}]
  let domBlock : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) := fun j ↦ {v | blockProj blocks j v = v}
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ ‖u‖ ^ 2
  let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2
  let gBlock : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ u ↦ ‖u‖ ^ 2
  let dBlock : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2
  have hb : IsBlockPartition blocks := isBlockPartition_iff.mpr ⟨fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [blocks], fun i ↦ by
    fin_cases i <;> [exact ⟨0, by simp [blocks]⟩; exact ⟨1, by simp [blocks]⟩]⟩
  have hsq : IsBlockSeparable blocks g gBlock := isBlockSeparable_iff.mpr fun u ↦ by
    simp only [g, gBlock, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two,
      blockProj_apply, blocks]
    simp [Fin.isValue]
  have hdom : ∀ u, u ∈ Set.univ ↔ ∀ j, blockProj blocks j u ∈ domBlock j := fun u ↦
    ⟨fun _ j ↦ blockProj_idem blocks j u, fun _ ↦ Set.mem_univ u⟩
  have hD : ∀ u, bregmanDivergence ψ u 0 = ∑ j : Fin 2, dBlock j (blockProj blocks j u) :=
    fun u ↦ by
      have hgu : ‖u‖ ^ 2 = ∑ j : Fin 2, ‖blockProj blocks j u‖ ^ 2 := isBlockSeparable_iff.mp hsq u
      rw [bregmanDivergence_half_norm_sq, sub_zero, hgu, Finset.mul_sum]
  refine ⟨blocks, domBlock, g, ψ, gBlock, dBlock, hb, fun h0 ↦ ?_, hsq, hdom, fun _ _ hv ↦ hv,
    hD, (isMinOn_remProxObj_iff_block hb hdom (fun _ _ hv ↦ hv) hsq hD (Set.mem_univ 0)).mpr
      fun j v _ ↦ ?_⟩
  · have h1 := congrFun h0 !₂[1, 0]
    simp [g, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
  · simp only [Set.mem_ofPred_eq, map_zero, inner_zero_left, zero_add, one_mul, gBlock, dBlock,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
    positivity

end BlockSeparableEquivalence

end Papers.arxiv_2411_00979
