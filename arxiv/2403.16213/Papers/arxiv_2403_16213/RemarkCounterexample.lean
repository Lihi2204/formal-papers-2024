module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Daher, "Caracterisation of Frechet
   differentiability norm for dual complex Banach spaces", arXiv:2403.16213,
   https://arxiv.org/abs/2403.16213v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_16213.Defs
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Module.WeakDual
import TauCeti.Analysis.Normed.Lp.Reflexive
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic

/-!
# Analysis and Counterexample for `Remark \ref{GT}` (`arXiv:2403.16213v1`)

This module analyzes `Remark \ref{GT}` from Mohammad Daher, *"Caracterisation of Fréchet
differentiability norm for dual complex Banach spaces"*, `arXiv:2403.16213v1` (`arXiv:2403.16213`,
lines 332–341), which asserts that a complex Banach space `X` is pointwise strongly smooth if
and only if for all sequences `(f_n^*), (g_n^*)` in `S_{X^*}` and every `x ∈ S_X`
with `⟨x, f_n^*⟩ → 1` and `⟨x, g_n^*⟩ → 1`, one has `f_n^* - g_n^* → 0` in the weak topology.
All results are verified under standard Lean axioms.

We establish:
1. The forward implication `remarkGT_forward`: pointwise strong smoothness implies the sequential
   weak-convergence condition `RemarkGTWeakCond`.
2. The sharp norm-topology repair `remarkGT_repaired`, replacing weak convergence of `f_n - g_n`
   with norm convergence `‖f_n - g_n‖ → 0`.
3. A general sufficiency theorem `remarkGTWeakCond_of_reflexive_of_isSmoothNorm`: every reflexive
   complex Banach space whose norm is Gâteaux smooth satisfies `RemarkGTWeakCond`.
4. An explicit counterexample `CounterexampleSpace := StrongDual ℂ RenormL2`, constructed by
   equipping `ℓ²(ℕ; ℂ)` with the equivalent strictly convex norm
   `N(f) = max ‖f 0‖ ‖f - lp.single 2 0 (f 0)‖ + ‖T f‖`, where `(T f) k = 2^{-(k + 1)} f k`.
   Because `RenormL2` is reflexive, complete, and strictly convex over `ℝ`, its strong dual
   `CounterexampleSpace` is a reflexive Gâteaux-smooth complex Banach space satisfying
   `RemarkGTWeakCond`, yet failing `IsPointwiseStronglySmooth ℂ` and `IsFrechetDiffBanach`.

## Main declarations

* `Papers.arxiv_2403_16213.RemarkGTWeakCond`: the sequential weak-convergence condition from
  `Remark \ref{GT}`.
* `Papers.arxiv_2403_16213.remarkGT_forward`: forward direction of `Remark \ref{GT}`.
* `Papers.arxiv_2403_16213.remarkGT_repaired`: sharp norm-topology characterization.
* `Papers.arxiv_2403_16213.remarkGTWeakCond_of_reflexive_of_isSmoothNorm`: reflexive smooth
  Banach spaces satisfy `RemarkGTWeakCond`.
* `Papers.arxiv_2403_16213.RenormL2`: renormed `ℓ²(ℕ; ℂ)` space, reflexive, complete, and
  strictly convex over `ℝ`.
* `Papers.arxiv_2403_16213.CounterexampleSpace`: `StrongDual ℂ RenormL2`.
* `Papers.arxiv_2403_16213.not_remarkGT_converse`: refutation of the converse of
  `Remark \ref{GT}` on a genuine complex Banach space.

## Source correspondence

- Source preprint: `main.tex` (`arXiv:2403.16213v1`, submitted
  2024-03-24).
- `\label{GT}` (`main.tex` lines 332–341): `RemarkGTWeakCond`, `remarkGTWeakCond_def`,
  `remarkGT_forward`, `remarkGT_repaired`, `remarkGTWeakCond_of_reflexive_of_isSmoothNorm`,
  `RenormL2`, `CounterexampleSpace`, `remarkGT_counterexample_weakCond`,
  `remarkGT_counterexample_not_pointwiseStronglySmooth`,
  `remarkGT_counterexample_not_frechetDiffBanach`, `not_remarkGT_converse`.

## Formalization Notes

`Remark \ref{GT}` (`main.tex` lines 332–341) states that a complex Banach space `X` is pointwise
strongly smooth (`\label{UL}`, termed *"uniformly smooth"* in the paper) if and only if for all
sequences `(f_n^*), (g_n^*)` in `S_{X^*}` and every `x ∈ S_X` with `⟨x, f_n^*⟩ → 1` and
`⟨x, g_n^*⟩ → 1`, the difference `f_n^* - g_n^*` converges to `0` in the weak topology. While the
forward implication holds (`remarkGT_forward`), the converse does not hold in general under weak
convergence (`not_remarkGT_converse`, witnessed on the reflexive Gâteaux-smooth complex Banach
space `CounterexampleSpace`). Replacing weak convergence with norm convergence `‖f_n^* - g_n^*‖ → 0`
recovers the equivalence (`remarkGT_repaired`). See `README.md#formalization-notes`.
-/

public noncomputable section

open Filter NormedSpace
open scoped ENNReal Topology

namespace Papers.arxiv_2403_16213

section RemarkGT

/-- Sequential weak-topology condition on dual unit-sphere sequences: for every unit vector `x : X`
and sequences `f, g : ℕ → StrongDual ℂ X` on the dual unit sphere with `f n x → 1` and
`g n x → 1`, the differences `f n - g n` converge weakly to `0`. -/
def RemarkGTWeakCond (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] : Prop :=
  ∀ (x : X) (f g : ℕ → StrongDual ℂ X), ‖x‖ = 1 →
    (∀ n, ‖f n‖ = 1) → (∀ n, ‖g n‖ = 1) →
    Tendsto (fun n ↦ f n x) atTop (𝓝 1) →
    Tendsto (fun n ↦ g n x) atTop (𝓝 1) →
    Tendsto (fun n ↦ toWeakSpace ℂ (StrongDual ℂ X) (f n - g n)) atTop (𝓝 0)

/-- Defining characterization of `RemarkGTWeakCond`. -/
theorem remarkGTWeakCond_def (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] :
    RemarkGTWeakCond X ↔
      ∀ (x : X) (f g : ℕ → StrongDual ℂ X), ‖x‖ = 1 →
        (∀ n, ‖f n‖ = 1) → (∀ n, ‖g n‖ = 1) →
        Tendsto (fun n ↦ f n x) atTop (𝓝 1) →
        Tendsto (fun n ↦ g n x) atTop (𝓝 1) →
        Tendsto (fun n ↦ toWeakSpace ℂ (StrongDual ℂ X) (f n - g n)) atTop (𝓝 0) :=
  Iff.rfl

/-- Pointwise strong smoothness of `X` implies the sequential weak-convergence condition
`RemarkGTWeakCond`. -/
theorem remarkGT_forward (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hX : IsPointwiseStronglySmooth ℂ X) :
    RemarkGTWeakCond X := by
  intro x f g hx hf hg hfx hgx
  have hSm : IsSmulyanSmooth X :=
    (isPointwiseStronglySmooth_iff_isSmulyanSmooth ℂ X).mp hX
  have hnorm : Tendsto (fun n ↦ ‖f n - g n‖) atTop (𝓝 0) :=
    (isSmulyanSmooth_iff_seq_dual (𝕜 := ℂ) (E := X)).mp hSm x f g hx hf hg hfx hgx
  have hstrong : Tendsto (fun n ↦ f n - g n) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  have hweak := (toWeakSpaceCLM ℂ (StrongDual ℂ X)).continuous.tendsto 0 |>.comp hstrong
  simpa [Function.comp_def, toWeakSpaceCLM_eq_toWeakSpace] using hweak

/-- Norm-topology characterization of pointwise strong smoothness: `IsPointwiseStronglySmooth ℂ X`
holds if and only if almost-norming sequences on the dual unit sphere satisfy `‖f n - g n‖ → 0`. -/
theorem remarkGT_repaired (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] :
    IsPointwiseStronglySmooth ℂ X ↔
      ∀ (x : X) (f g : ℕ → StrongDual ℂ X), ‖x‖ = 1 →
        (∀ n, ‖f n‖ = 1) → (∀ n, ‖g n‖ = 1) →
        Tendsto (fun n ↦ f n x) atTop (𝓝 1) →
        Tendsto (fun n ↦ g n x) atTop (𝓝 1) →
        Tendsto (fun n ↦ ‖f n - g n‖) atTop (𝓝 0) := by
  rw [isPointwiseStronglySmooth_iff_isSmulyanSmooth,
    isSmulyanSmooth_iff_seq_dual (𝕜 := ℂ)]

private lemma tendsto_toWeakDual_of_isSmoothNorm {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [IsSmoothNorm E]
    {x : E} (hx : ‖x‖ = 1) {f₀ : StrongDual ℂ E} (hf₀_norm : ‖f₀‖ = 1) (hf₀_x : f₀ x = 1)
    {u : ℕ → StrongDual ℂ E} (hu_norm : ∀ n, ‖u n‖ ≤ 1)
    (hux : Tendsto (fun n ↦ u n x) atTop (𝓝 1)) :
    Tendsto (fun n ↦ StrongDual.toWeakDual (u n)) atTop (𝓝 (StrongDual.toWeakDual f₀)) := by
  let K : Set (WeakDual ℂ E) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ E) 1
  have hK : IsCompact K := WeakDual.isCompact_closedBall 0 1
  have hmem : K ∈ Filter.map (fun n ↦ StrongDual.toWeakDual (u n)) atTop := by
    rw [Filter.mem_map]
    refine Filter.Eventually.of_forall fun n ↦ ?_
    rw [Set.mem_preimage, StrongDual.toStrongDual_toWeakDual, Metric.mem_closedBall,
      dist_zero_right]
    exact hu_norm n
  have hle : Filter.map (fun n ↦ StrongDual.toWeakDual (u n)) atTop ≤
      𝓝ˢ ({StrongDual.toWeakDual f₀} : Set (WeakDual ℂ E)) := by
    refine hK.le_nhdsSet_of_clusterPt hmem fun L hLK hLcl ↦ ?_
    have hcl_eval : ClusterPt (L x) (Filter.map (fun n ↦ u n x) atTop) := by
      have hmap := hLcl.map (WeakDual.eval_continuous (𝕜 := ℂ) x).continuousAt tendsto_map
      simpa [Filter.map_map, Function.comp_def, StrongDual.toWeakDual_apply] using hmap
    have hLx : L x = 1 := eq_of_nhds_neBot (hcl_eval.mono hux)
    have hL_norm_le : ‖WeakDual.toStrongDual L‖ ≤ 1 := by simpa [K] using hLK
    have hL_x' : (WeakDual.toStrongDual L) x = 1 := by
      simpa [WeakDual.toStrongDual_apply] using hLx
    have hL_norm : ‖WeakDual.toStrongDual L‖ = 1 := by
      refine le_antisymm hL_norm_le ?_
      calc (1 : ℝ) = ‖(WeakDual.toStrongDual L) x‖ := by simp [hL_x']
        _ ≤ ‖WeakDual.toStrongDual L‖ * ‖x‖ := (WeakDual.toStrongDual L).le_opNorm x
        _ = ‖WeakDual.toStrongDual L‖ := by rw [hx, mul_one]
    have hx_ne : x ≠ 0 := by intro h0; rw [h0, norm_zero] at hx; norm_num at hx
    obtain ⟨z, _, hz_uniq⟩ := (isSmoothNorm_iff_rclike_sphere ℂ).mp inferInstance x hx_ne
    have hLf₀ : WeakDual.toStrongDual L = f₀ :=
      (hz_uniq _ ⟨hL_norm, by simp [hL_x', hx]⟩).trans
        (hz_uniq _ ⟨hf₀_norm, by simp [hf₀_x, hx]⟩).symm
    have hL_eq : L = StrongDual.toWeakDual f₀ := by
      rw [← hLf₀, WeakDual.toWeakDual_toStrongDual]
    simp [hL_eq]
  rw [nhdsSet_singleton] at hle
  exact hle

/-- Every reflexive complex normed (or Banach) space with a Gâteaux smooth norm satisfies
`RemarkGTWeakCond`, via weak$^*$-compactness of the dual unit ball, uniqueness of supporting
functionals, and identification of weak and weak$^*$ convergence under reflexivity. -/
theorem remarkGTWeakCond_of_reflexive_of_isSmoothNorm (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (h_refl : Function.Surjective (inclusionInDoubleDual ℂ E))
    [IsSmoothNorm E] :
    RemarkGTWeakCond E := by
  intro x f g hx hf hg hfx hgx
  have hx_ne : x ≠ 0 := by intro h0; rw [h0, norm_zero] at hx; norm_num at hx
  obtain ⟨f₀, ⟨hf₀_norm, hf₀_x⟩, _⟩ :=
    (isSmoothNorm_iff_rclike_sphere ℂ).mp inferInstance x hx_ne
  rw [hx] at hf₀_x
  have hfw := tendsto_toWeakDual_of_isSmoothNorm hx hf₀_norm hf₀_x (fun n ↦ (hf n).le) hfx
  have hgw := tendsto_toWeakDual_of_isSmoothNorm hx hf₀_norm hf₀_x (fun n ↦ (hg n).le) hgx
  have hdiff_w : Tendsto (fun n ↦ StrongDual.toWeakDual (f n - g n)) atTop (𝓝 0) := by
    simpa [map_sub, sub_self] using hfw.sub hgw
  have heval : ∀ y : E, Tendsto (fun n ↦ (f n - g n) y) atTop (𝓝 0) := by
    intro y
    have ht := (tendsto_iff_forall_eval_tendsto_topDualPairing).mp hdiff_w y
    convert ht using 2 <;> rfl
  have hB_inj : Function.Injective (topDualPairing ℂ (StrongDual ℂ E)).flip := by
    intro u v huv
    exact SeparatingDual.eq_iff_forall_dual_eq.mpr fun Φ ↦ LinearMap.congr_fun huv Φ
  refine (WeakBilin.tendsto_iff_forall_eval_tendsto
      (B := (topDualPairing ℂ (StrongDual ℂ E)).flip) hB_inj).mpr fun Φ ↦ ?_
  obtain ⟨y, hy⟩ := h_refl Φ
  have hΦ : ∀ n, ((topDualPairing ℂ (StrongDual ℂ E)).flip
      (toWeakSpace ℂ (StrongDual ℂ E) (f n - g n)) Φ) = (f n - g n) y := by
    intro n; change Φ (f n - g n) = (f n - g n) y; rw [← hy, dual_def]
  have hΦ0 : ((topDualPairing ℂ (StrongDual ℂ E)).flip
      (0 : WeakSpace ℂ (StrongDual ℂ E)) Φ) = 0 := by
    change Φ 0 = 0; exact map_zero Φ
  simpa only [hΦ, hΦ0] using heval y

end RemarkGT

section RenormedL2

private abbrev L2Seq := lp (fun _ : ℕ ↦ ℂ) 2

private def basisVec (k : ℕ) (c : ℂ) : L2Seq := lp.single 2 k c

private lemma basisVec_apply_self (k : ℕ) (c : ℂ) : basisVec k c k = c := by
  simp [basisVec, lp.single_apply, Pi.single_eq_same]

private lemma basisVec_apply_ne (k : ℕ) (c : ℂ) {j : ℕ} (hjk : j ≠ k) :
    basisVec k c j = 0 := by
  simp [basisVec, lp.single_apply, Pi.single_eq_of_ne hjk]

private lemma norm_basisVec (k : ℕ) (c : ℂ) : ‖basisVec k c‖ = ‖c‖ := by
  rw [basisVec]
  exact lp.norm_single (E := fun _ : ℕ ↦ ℂ) (by norm_num) k c

private lemma half_pow_succ_le (k : ℕ) : (2 : ℝ)⁻¹ ^ (k + 1) ≤ (2 : ℝ)⁻¹ := by
  calc (2 : ℝ)⁻¹ ^ (k + 1) = (2 : ℝ)⁻¹ ^ k * (2 : ℝ)⁻¹ := by rw [pow_succ]
    _ ≤ 1 * (2 : ℝ)⁻¹ := mul_le_mul_of_nonneg_right
        (pow_le_one₀ (by positivity) (by norm_num)) (by positivity)
    _ = (2 : ℝ)⁻¹ := one_mul _

private lemma norm_sub_single_zero_le (f : L2Seq) :
    ‖f - basisVec 0 (f 0)‖ ≤ ‖f‖ := by
  refine lp.norm_mono (by norm_num) fun k ↦ ?_
  rw [lp.coeFn_sub, Pi.sub_apply]
  by_cases hk : k = 0
  · subst hk; rw [basisVec_apply_self, sub_self, norm_zero]; exact norm_nonneg _
  · rw [basisVec_apply_ne 0 (f 0) hk, sub_zero]

/-- Tail projection onto coordinates `≥ 1` on `lp (fun _ : ℕ ↦ ℂ) 2`. -/
def renormTailProj :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 where
  toFun f := f - basisVec 0 (f 0)
  map_add' f g := by
    have h0 : (f + g) 0 = f 0 + g 0 := by rw [lp.coeFn_add, Pi.add_apply]
    rw [basisVec, basisVec, basisVec, h0, lp.single_add (E := fun _ : ℕ ↦ ℂ) 2 0 (f 0) (g 0)]
    abel
  map_smul' c f := by
    have h0 : (c • f) 0 = c • f 0 := by rw [lp.coeFn_smul, Pi.smul_apply]
    rw [RingHom.id_apply, basisVec, basisVec, h0,
      lp.single_smul (E := fun _ : ℕ ↦ ℂ) 2 0 c (f 0)]
    exact (smul_sub c f (lp.single 2 0 (f 0))).symm
  cont := continuous_id.sub
    ((lp.singleContinuousLinearMap ℂ (fun _ : ℕ ↦ ℂ) 2 0).continuous.comp
      (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 0).continuous)

/-- Formula for `renormTailProj`. -/
@[simp]
theorem renormTailProj_apply (f : lp (fun _ : ℕ ↦ ℂ) 2) :
    renormTailProj f = f - lp.single 2 0 (f 0) := by
  ext k; rfl

private lemma renormDiag_memℓp (f : L2Seq) :
    Memℓp (fun k : ℕ ↦ ((2 : ℂ)⁻¹ ^ (k + 1)) * f k) 2 := by
  refine Memℓp.mono' ((lp.memℓp f).const_smul (1 / 2 : ℝ)) fun k ↦ ?_
  rw [norm_mul, norm_pow, norm_inv, Complex.norm_ofNat, Pi.smul_apply, norm_smul,
    Real.norm_of_nonneg (by positivity), one_div]
  exact mul_le_mul_of_nonneg_right (half_pow_succ_le k) (norm_nonneg _)

private lemma renormDiag_seq_norm_le (f : L2Seq) :
    ‖(⟨fun k ↦ ((2 : ℂ)⁻¹ ^ (k + 1)) * f k, renormDiag_memℓp f⟩ : L2Seq)‖ ≤
      (1 / 2 : ℝ) * ‖f‖ := by
  have hbound :
      ‖(⟨fun k ↦ ((2 : ℂ)⁻¹ ^ (k + 1)) * f k, renormDiag_memℓp f⟩ : L2Seq)‖ ≤
        ‖(1 / 2 : ℂ) • f‖ := by
    refine lp.norm_mono (by norm_num) fun k ↦ ?_
    change ‖((2 : ℂ)⁻¹ ^ (k + 1)) * f k‖ ≤ ‖(1 / 2 : ℂ) * f k‖
    rw [norm_mul, norm_mul, norm_pow, norm_inv, Complex.norm_ofNat, one_div,
      norm_inv, Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_right (half_pow_succ_le k) (norm_nonneg _)
  calc ‖(⟨fun k ↦ ((2 : ℂ)⁻¹ ^ (k + 1)) * f k, renormDiag_memℓp f⟩ : L2Seq)‖ ≤
        ‖(1 / 2 : ℂ) • f‖ := hbound
    _ = (1 / 2 : ℝ) * ‖f‖ := by
      rw [norm_smul, norm_div, norm_one, Complex.norm_ofNat]

/-- Injective Hilbert–Schmidt diagonal operator `(T f) k = 2^{-(k + 1)} f k` on
`lp (fun _ : ℕ ↦ ℂ) 2`. -/
def renormDiagOp :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun k ↦ ((2 : ℂ)⁻¹ ^ (k + 1)) * f k, renormDiag_memℓp f⟩
      map_add' := fun f g ↦ by
        ext k
        change ((2 : ℂ)⁻¹ ^ (k + 1)) * (f + g) k =
          ((2 : ℂ)⁻¹ ^ (k + 1)) * f k + ((2 : ℂ)⁻¹ ^ (k + 1)) * g k
        rw [lp.coeFn_add, Pi.add_apply, mul_add]
      map_smul' := fun c f ↦ by
        ext k
        change ((2 : ℂ)⁻¹ ^ (k + 1)) * (c • f) k = c * (((2 : ℂ)⁻¹ ^ (k + 1)) * f k)
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm] }
    (1 / 2 : ℝ)
    fun f ↦ renormDiag_seq_norm_le f

/-- Coordinate evaluation of `renormDiagOp`. -/
@[simp]
theorem renormDiagOp_apply (f : lp (fun _ : ℕ ↦ ℂ) 2) (k : ℕ) :
    renormDiagOp f k = ((2 : ℂ)⁻¹ ^ (k + 1)) * f k := by
  rfl

/-- `renormDiagOp` is injective. -/
theorem renormDiagOp_injective : Function.Injective renormDiagOp := by
  intro f g hfg
  ext k
  have hk : renormDiagOp f k = renormDiagOp g k := congrArg (fun h ↦ h k) hfg
  simp only [renormDiagOp_apply] at hk
  exact mul_left_cancel₀ (pow_ne_zero _ (inv_ne_zero two_ne_zero)) hk

/-- Operator bound `‖renormDiagOp f‖ ≤ (1 / 2) * ‖f‖`. -/
theorem norm_renormDiagOp_le (f : lp (fun _ : ℕ ↦ ℂ) 2) :
    ‖renormDiagOp f‖ ≤ (1 / 2 : ℝ) * ‖f‖ :=
  renormDiag_seq_norm_le f

/-- Renormed copy of `ℓ²(ℕ; ℂ)` with the equivalent strictly convex norm
`N(f) = max ‖f 0‖ ‖f - lp.single 2 0 (f 0)‖ + ‖renormDiagOp f‖`. -/
structure RenormL2 where
  /-- Underlying `ℓ²(ℕ; ℂ)` sequence. -/
  toLp : lp (fun _ : ℕ ↦ ℂ) 2

/-- Extensionality for `RenormL2`. -/
@[ext]
theorem RenormL2.ext {x y : RenormL2} (h : x.toLp = y.toLp) : x = y := by
  cases x; cases y; simp_all

/-- Zero element of `RenormL2`. -/
instance instZeroRenormL2 : Zero RenormL2 := ⟨⟨0⟩⟩

/-- Addition on `RenormL2`. -/
instance instAddRenormL2 : Add RenormL2 := ⟨fun x y ↦ ⟨x.toLp + y.toLp⟩⟩

/-- Negation on `RenormL2`. -/
instance instNegRenormL2 : Neg RenormL2 := ⟨fun x ↦ ⟨-x.toLp⟩⟩

/-- Subtraction on `RenormL2`. -/
instance instSubRenormL2 : Sub RenormL2 := ⟨fun x y ↦ ⟨x.toLp - y.toLp⟩⟩

/-- Complex scalar multiplication on `RenormL2`. -/
instance instSMulComplexRenormL2 : SMul ℂ RenormL2 := ⟨fun c x ↦ ⟨c • x.toLp⟩⟩

/-- Projection `toLp` sends `0` to `0`. -/
@[simp] theorem RenormL2.toLp_zero : (0 : RenormL2).toLp = 0 := rfl

/-- Projection `toLp` preserves addition. -/
@[simp] theorem RenormL2.toLp_add (x y : RenormL2) : (x + y).toLp = x.toLp + y.toLp := rfl

/-- Projection `toLp` preserves negation. -/
@[simp] theorem RenormL2.toLp_neg (x : RenormL2) : (-x).toLp = -x.toLp := rfl

/-- Projection `toLp` preserves subtraction. -/
@[simp] theorem RenormL2.toLp_sub (x y : RenormL2) : (x - y).toLp = x.toLp - y.toLp := rfl

/-- Projection `toLp` preserves complex scalar multiplication. -/
@[simp] theorem RenormL2.toLp_smul (c : ℂ) (x : RenormL2) : (c • x).toLp = c • x.toLp := rfl

/-- Additive commutative group structure on `RenormL2`. -/
instance instAddCommGroupRenormL2 : AddCommGroup RenormL2 where
  add_assoc a b c := RenormL2.ext (add_assoc _ _ _)
  zero_add a := RenormL2.ext (zero_add _)
  add_zero a := RenormL2.ext (add_zero _)
  nsmul n x := ⟨n • x.toLp⟩
  nsmul_zero x := RenormL2.ext (zero_nsmul x.toLp)
  nsmul_succ n x := RenormL2.ext (succ_nsmul x.toLp n)
  zsmul z x := ⟨z • x.toLp⟩
  zsmul_zero' x := RenormL2.ext (zero_zsmul x.toLp)
  zsmul_succ' n x := RenormL2.ext (by
    change (↑(n + 1) : ℤ) • x.toLp = (n : ℤ) • x.toLp + x.toLp
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' n x := RenormL2.ext (by
    change Int.negSucc n • x.toLp = -((↑(n + 1) : ℤ) • x.toLp)
    rw [negSucc_zsmul, natCast_zsmul])
  neg_add_cancel a := RenormL2.ext (neg_add_cancel _)
  add_comm a b := RenormL2.ext (add_comm _ _)
  sub_eq_add_neg a b := RenormL2.ext (sub_eq_add_neg _ _)

/-- Complex vector space structure on `RenormL2`. -/
instance instModuleComplexRenormL2 : Module ℂ RenormL2 where
  one_smul _ := RenormL2.ext (one_smul ℂ _)
  mul_smul _ _ _ := RenormL2.ext (mul_smul _ _ _)
  smul_zero _ := RenormL2.ext (smul_zero _)
  smul_add _ _ _ := RenormL2.ext (smul_add _ _ _)
  add_smul _ _ _ := RenormL2.ext (add_smul _ _ _)
  zero_smul _ := RenormL2.ext (zero_smul ℂ _)

/-- Equivalent strictly convex norm `max ‖f 0‖ ‖renormTailProj f‖ + ‖renormDiagOp f‖` on
`RenormL2`. -/
instance instNormRenormL2 : Norm RenormL2 where
  norm x := max ‖x.toLp 0‖ ‖renormTailProj x.toLp‖ + ‖renormDiagOp x.toLp‖

/-- Explicit formula for the norm on `RenormL2`. -/
theorem norm_renormL2_eq (x : RenormL2) :
    ‖x‖ =
      max ‖x.toLp 0‖ ‖x.toLp - lp.single 2 0 (x.toLp 0)‖ + ‖renormDiagOp x.toLp‖ := by
  change max ‖x.toLp 0‖ ‖renormTailProj x.toLp‖ + ‖renormDiagOp x.toLp‖ = _
  rw [renormTailProj_apply]

private lemma renorm_lower_bound (f : L2Seq) :
    (1 / 2 : ℝ) * ‖f‖ ≤ max ‖f 0‖ ‖renormTailProj f‖ + ‖renormDiagOp f‖ := by
  have hdecomp : f = basisVec 0 (f 0) + renormTailProj f := by
    rw [renormTailProj_apply, basisVec, add_sub_cancel]
  have htri : ‖f‖ ≤ ‖f 0‖ + ‖renormTailProj f‖ := by
    calc ‖f‖ = ‖basisVec 0 (f 0) + renormTailProj f‖ := by rw [← hdecomp]
      _ ≤ ‖basisVec 0 (f 0)‖ + ‖renormTailProj f‖ := norm_add_le _ _
      _ = ‖f 0‖ + ‖renormTailProj f‖ := by rw [norm_basisVec]
  linarith [le_max_left ‖f 0‖ ‖renormTailProj f‖, le_max_right ‖f 0‖ ‖renormTailProj f‖,
    norm_nonneg (renormDiagOp f)]

private lemma renorm_upper_bound (f : L2Seq) :
    max ‖f 0‖ ‖renormTailProj f‖ + ‖renormDiagOp f‖ ≤ (3 / 2 : ℝ) * ‖f‖ := by
  have h0 : ‖f 0‖ ≤ ‖f‖ := lp.norm_apply_le_norm (by norm_num) f 0
  have htail : ‖renormTailProj f‖ ≤ ‖f‖ := by
    rw [renormTailProj_apply]; exact norm_sub_single_zero_le f
  linarith [max_le h0 htail, norm_renormDiagOp_le f]

/-- `NormedSpace.Core` data witnessing that `RenormL2` is a complex normed space. -/
theorem renormCore : NormedSpace.Core ℂ RenormL2 where
  norm_nonneg x := add_nonneg (le_max_of_le_left (norm_nonneg _)) (norm_nonneg _)
  norm_smul c x := by
    change max ‖(c • x.toLp) 0‖ ‖renormTailProj (c • x.toLp)‖ +
        ‖renormDiagOp (c • x.toLp)‖ =
      ‖c‖ * (max ‖x.toLp 0‖ ‖renormTailProj x.toLp‖ + ‖renormDiagOp x.toLp‖)
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, map_smul, norm_smul,
      map_smul, norm_smul, ← mul_max_of_nonneg _ _ (norm_nonneg c), mul_add]
  norm_triangle x y := by
    change max ‖(x.toLp + y.toLp) 0‖ ‖renormTailProj (x.toLp + y.toLp)‖ +
        ‖renormDiagOp (x.toLp + y.toLp)‖ ≤
      (max ‖x.toLp 0‖ ‖renormTailProj x.toLp‖ + ‖renormDiagOp x.toLp‖) +
      (max ‖y.toLp 0‖ ‖renormTailProj y.toLp‖ + ‖renormDiagOp y.toLp‖)
    have h0 : ‖(x.toLp + y.toLp) 0‖ ≤
        max ‖x.toLp 0‖ ‖renormTailProj x.toLp‖ + max ‖y.toLp 0‖ ‖renormTailProj y.toLp‖ :=
      (norm_add_le (x.toLp 0) (y.toLp 0)).trans
        (add_le_add (le_max_left _ _) (le_max_left _ _))
    have htail : ‖renormTailProj (x.toLp + y.toLp)‖ ≤
        max ‖x.toLp 0‖ ‖renormTailProj x.toLp‖ + max ‖y.toLp 0‖ ‖renormTailProj y.toLp‖ := by
      rw [map_add]
      exact (norm_add_le _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _))
    have hdiag : ‖renormDiagOp (x.toLp + y.toLp)‖ ≤
        ‖renormDiagOp x.toLp‖ + ‖renormDiagOp y.toLp‖ := by
      rw [map_add]; exact norm_add_le _ _
    linarith [max_le h0 htail]
  norm_eq_zero_iff x := by
    refine ⟨fun hx ↦ ?_, fun hx ↦ by subst hx; change max ‖(0 : L2Seq) 0‖ _ + _ = 0; simp⟩
    have hlow := renorm_lower_bound x.toLp
    change (1 / 2 : ℝ) * ‖x.toLp‖ ≤ ‖x‖ at hlow
    rw [hx] at hlow
    exact RenormL2.ext (norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _)))

/-- Normed additive commutative group structure on `RenormL2`. -/
instance instNormedAddCommGroupRenormL2 : NormedAddCommGroup RenormL2 :=
  NormedAddCommGroup.ofCore renormCore

/-- Complex normed space structure on `RenormL2`. -/
instance instNormedSpaceComplexRenormL2 : NormedSpace ℂ RenormL2 :=
  NormedSpace.ofCore renormCore

/-- Continuous `ℂ`-linear equivalence between `lp (fun _ : ℕ ↦ ℂ) 2` and `RenormL2`. -/
def renormCLE : lp (fun _ : ℕ ↦ ℂ) 2 ≃L[ℂ] RenormL2 where
  toFun f := ⟨f⟩
  invFun x := x.toLp
  left_inv _ := rfl
  right_inv x := by ext; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun :=
    (LinearMap.mkContinuous
      ({ toFun := fun f : L2Seq ↦ (⟨f⟩ : RenormL2),
         map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } : L2Seq →ₗ[ℂ] RenormL2)
      (3 / 2 : ℝ) fun f ↦ renorm_upper_bound f).continuous
  continuous_invFun :=
    (LinearMap.mkContinuous
      ({ toFun := fun x : RenormL2 ↦ x.toLp,
         map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } : RenormL2 →ₗ[ℂ] L2Seq)
      2 fun x ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        have h := renorm_lower_bound x.toLp
        change (1 / 2 : ℝ) * ‖x.toLp‖ ≤ ‖x‖ at h
        linarith).continuous

/-- Projection of `renormCLE f`. -/
@[simp]
theorem renormCLE_apply_toLp (f : lp (fun _ : ℕ ↦ ℂ) 2) :
    (renormCLE f).toLp = f := by
  simp [renormCLE]; rfl

/-- Inverse of `renormCLE`. -/
@[simp]
theorem renormCLE_symm_apply (x : RenormL2) :
    renormCLE.symm x = x.toLp := by
  simp [renormCLE]; rfl

/-- Two-sided norm equivalence between `lp (fun _ : ℕ ↦ ℂ) 2` and `RenormL2`. -/
theorem renormL2_norm_bounds (f : lp (fun _ : ℕ ↦ ℂ) 2) :
    (1 / 2 : ℝ) * ‖f‖ ≤ ‖renormCLE f‖ ∧ ‖renormCLE f‖ ≤ (3 / 2 : ℝ) * ‖f‖ := by
  change (1 / 2 : ℝ) * ‖f‖ ≤
      max ‖(renormCLE f).toLp 0‖ ‖renormTailProj (renormCLE f).toLp‖ +
        ‖renormDiagOp (renormCLE f).toLp‖ ∧
    max ‖(renormCLE f).toLp 0‖ ‖renormTailProj (renormCLE f).toLp‖ +
        ‖renormDiagOp (renormCLE f).toLp‖ ≤
      (3 / 2 : ℝ) * ‖f‖
  rw [renormCLE_apply_toLp]
  exact ⟨renorm_lower_bound f, renorm_upper_bound f⟩

/-- `RenormL2` is reflexive. -/
theorem surjective_inclusionInDoubleDual_renormL2 :
    Function.Surjective (inclusionInDoubleDual ℂ RenormL2) := by
  rw [← renormCLE.surjective_inclusionInDoubleDual_iff]
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  exact lp.surjective_inclusionInDoubleDual (𝕜 := ℂ) (ι := ℕ) (by norm_num) (by simp)

/-- Completeness of `RenormL2`, deduced from reflexivity. -/
instance instCompleteSpaceRenormL2 : CompleteSpace RenormL2 :=
  TauCeti.completeSpace_of_surjective_inclusionInDoubleDual
    surjective_inclusionInDoubleDual_renormL2

/-- Strict convexity of `RenormL2` over `ℝ`. -/
instance instStrictConvexSpaceRealRenormL2 : StrictConvexSpace ℝ RenormL2 := by
  refine StrictConvexSpace.of_norm_add_ne_two fun {x y} hx hy hne hxy ↦ hne ?_
  have hx_ne : x ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hx; norm_num at hx
  have hy_ne : y ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hy; norm_num at hy
  let N1 : L2Seq → ℝ := fun f ↦ max ‖f 0‖ ‖renormTailProj f‖
  have hN1_add : N1 (x.toLp + y.toLp) ≤ N1 x.toLp + N1 y.toLp := by
    have h0 : ‖(x.toLp + y.toLp) 0‖ ≤ N1 x.toLp + N1 y.toLp :=
      (norm_add_le (x.toLp 0) (y.toLp 0)).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
    have htail : ‖renormTailProj (x.toLp + y.toLp)‖ ≤ N1 x.toLp + N1 y.toLp := by
      rw [map_add]
      exact (norm_add_le _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _))
    exact max_le h0 htail
  have hx_eq : N1 x.toLp + ‖renormDiagOp x.toLp‖ = 1 := hx
  have hy_eq : N1 y.toLp + ‖renormDiagOp y.toLp‖ = 1 := hy
  have hxy_eq : N1 (x.toLp + y.toLp) + ‖renormDiagOp x.toLp + renormDiagOp y.toLp‖ = 2 := by
    have hxy' : N1 (x.toLp + y.toLp) + ‖renormDiagOp (x.toLp + y.toLp)‖ = 2 := hxy
    rwa [map_add] at hxy'
  have hT_eq : ‖renormDiagOp x.toLp + renormDiagOp y.toLp‖ =
      ‖renormDiagOp x.toLp‖ + ‖renormDiagOp y.toLp‖ := by
    linarith [norm_add_le (renormDiagOp x.toLp) (renormDiagOp y.toLp)]
  have hray : SameRay ℝ (renormDiagOp x.toLp) (renormDiagOp y.toLp) := by
    let _ : InnerProductSpace ℝ L2Seq := InnerProductSpace.rclikeToReal ℂ L2Seq
    exact (sameRay_iff_norm_add).mpr hT_eq
  have hTx_ne : renormDiagOp x.toLp ≠ 0 := fun h0 ↦
    hx_ne (RenormL2.ext (renormDiagOp_injective (h0.trans (map_zero renormDiagOp).symm)))
  have hTy_ne : renormDiagOp y.toLp ≠ 0 := fun h0 ↦
    hy_ne (RenormL2.ext (renormDiagOp_injective (h0.trans (map_zero renormDiagOp).symm)))
  rcases hray with h0 | h0 | ⟨r₁, r₂, hr₁, hr₂, heq⟩
  · exact absurd h0 hTx_ne
  · exact absurd h0 hTy_ne
  · have hlin : renormDiagOp ((r₁ : ℂ) • x.toLp) = renormDiagOp ((r₂ : ℂ) • y.toLp) := by
      simpa [map_smul, Complex.real_smul] using heq
    have hxy_ren : (r₁ : ℂ) • x = (r₂ : ℂ) • y := RenormL2.ext (renormDiagOp_injective hlin)
    have hr_eq : r₁ = r₂ := by
      have hnorm : ‖(r₁ : ℂ) • x‖ = ‖(r₂ : ℂ) • y‖ := congrArg norm hxy_ren
      rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hr₁.le, Real.norm_of_nonneg hr₂.le,
        hx, hy, mul_one, mul_one] at hnorm
      exact hnorm
    rw [hr_eq] at hxy_ren
    exact smul_right_injective RenormL2 (Complex.ofReal_ne_zero.mpr hr₂.ne') hxy_ren

end RenormedL2

section Counterexample

/-- Dual complex Banach space `StrongDual ℂ RenormL2`, which is reflexive and Gâteaux smooth yet
not pointwise strongly smooth. -/
abbrev CounterexampleSpace : Type := StrongDual ℂ RenormL2

/-- `CounterexampleSpace` is reflexive. -/
theorem counterexampleSpace_reflexive :
    Function.Surjective (inclusionInDoubleDual ℂ CounterexampleSpace) :=
  TauCeti.surjective_inclusionInDoubleDual_strongDual
    surjective_inclusionInDoubleDual_renormL2

/-- Smoothness of the norm on `CounterexampleSpace`, obtained from reflexivity and strict
convexity of `RenormL2`. -/
instance instIsSmoothNormCounterexampleSpace : IsSmoothNorm CounterexampleSpace :=
  (strictConvexSpace_iff_isSmoothNorm_strongDual
    surjective_inclusionInDoubleDual_renormL2).mp inferInstance

/-- `CounterexampleSpace` satisfies the weak-topology sequential condition
`RemarkGTWeakCond`. -/
theorem remarkGT_counterexample_weakCond : RemarkGTWeakCond CounterexampleSpace :=
  remarkGTWeakCond_of_reflexive_of_isSmoothNorm CounterexampleSpace
    counterexampleSpace_reflexive

private lemma evalZero_bound (x : RenormL2) :
    ‖(3 / 2 : ℂ) * x.toLp 0‖ ≤ 1 * ‖x‖ := by
  have hdiag0 : (1 / 2 : ℝ) * ‖x.toLp 0‖ ≤ ‖renormDiagOp x.toLp‖ := by
    have hle := lp.norm_apply_le_norm (by norm_num) (renormDiagOp x.toLp) 0
    simpa [renormDiagOp_apply, norm_mul, norm_inv, Complex.norm_ofNat] using hle
  have hsum : (3 / 2 : ℝ) * ‖x.toLp 0‖ ≤ ‖x‖ := by
    change (3 / 2 : ℝ) * ‖x.toLp 0‖ ≤
      max ‖x.toLp 0‖ ‖renormTailProj x.toLp‖ + ‖renormDiagOp x.toLp‖
    linarith [le_max_left ‖x.toLp 0‖ ‖renormTailProj x.toLp‖]
  simpa [norm_mul, Complex.norm_ofNat] using hsum

private def evalZeroCLM : CounterexampleSpace :=
  LinearMap.mkContinuous
    { toFun := fun x : RenormL2 ↦ (3 / 2 : ℂ) * x.toLp 0
      map_add' := fun x y ↦ by simp [mul_add]
      map_smul' := fun c x ↦ by simp [mul_left_comm] }
    1
    evalZero_bound

private def e0 : RenormL2 := ⟨basisVec 0 1⟩

private lemma e0_toLp : e0.toLp = basisVec 0 1 := rfl

private lemma norm_e0 : ‖e0‖ = 3 / 2 := by
  have h0 : e0.toLp 0 = 1 := by rw [e0_toLp, basisVec_apply_self]
  have htail : renormTailProj e0.toLp = 0 := by rw [renormTailProj_apply, h0]; exact sub_self _
  have hdiag_eq : renormDiagOp e0.toLp = basisVec 0 (2 : ℂ)⁻¹ := by
    ext k
    by_cases hk : k = 0
    · subst hk; rw [renormDiagOp_apply, h0, basisVec_apply_self]; norm_num
    · rw [renormDiagOp_apply, e0_toLp, basisVec_apply_ne 0 1 hk,
        basisVec_apply_ne 0 (2 : ℂ)⁻¹ hk, mul_zero]
  have hdiag : ‖renormDiagOp e0.toLp‖ = 1 / 2 := by
    rw [hdiag_eq, norm_basisVec, norm_inv, Complex.norm_ofNat, one_div]
  change max ‖e0.toLp 0‖ ‖renormTailProj e0.toLp‖ + ‖renormDiagOp e0.toLp‖ = 3 / 2
  rw [h0, htail, norm_one, norm_zero, hdiag]; norm_num

private lemma norm_evalZeroCLM : ‖evalZeroCLM‖ = 1 := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one evalZero_bound) ?_
  have heval : ‖evalZeroCLM e0‖ = 3 / 2 := by
    change ‖(3 / 2 : ℂ) * e0.toLp 0‖ = 3 / 2
    rw [e0_toLp, basisVec_apply_self 0 1, mul_one, norm_div,
      Complex.norm_ofNat, Complex.norm_ofNat]
  have hop := evalZeroCLM.le_opNorm e0
  rw [heval, norm_e0] at hop
  linarith

private def wSeq (n : ℕ) : RenormL2 := ⟨basisVec 0 1 + basisVec (n + 1) 1⟩

private lemma wSeq_toLp (n : ℕ) : (wSeq n).toLp = basisVec 0 1 + basisVec (n + 1) 1 := rfl

private lemma norm_wSeq_bounds (n : ℕ) :
    3 / 2 ≤ ‖wSeq n‖ ∧ ‖wSeq n‖ ≤ 3 / 2 + (1 / 2 : ℝ) ^ (n + 2) := by
  have h0 : (wSeq n).toLp 0 = 1 := by
    rw [wSeq_toLp, lp.coeFn_add, Pi.add_apply, basisVec_apply_self,
      basisVec_apply_ne (n + 1) 1 (Nat.succ_ne_zero n).symm, add_zero]
  have htail : renormTailProj (wSeq n).toLp = basisVec (n + 1) 1 := by
    rw [renormTailProj_apply, h0, wSeq_toLp]; exact add_sub_cancel_left _ _
  have hmax : max ‖(wSeq n).toLp 0‖ ‖renormTailProj (wSeq n).toLp‖ = 1 := by
    rw [h0, norm_one, htail, norm_basisVec, norm_one, max_self]
  have hdiag_low : 1 / 2 ≤ ‖renormDiagOp (wSeq n).toLp‖ := by
    have h := lp.norm_apply_le_norm (by norm_num) (renormDiagOp (wSeq n).toLp) 0
    simpa [renormDiagOp_apply, h0, norm_inv, Complex.norm_ofNat] using h
  have hsingle_diag : ∀ k : ℕ,
      renormDiagOp (basisVec k 1) = basisVec k ((2 : ℂ)⁻¹ ^ (k + 1)) := by
    intro k; ext j
    by_cases hj : j = k
    · subst hj; rw [renormDiagOp_apply, basisVec_apply_self, basisVec_apply_self, mul_one]
    · rw [renormDiagOp_apply, basisVec_apply_ne k 1 hj,
        basisVec_apply_ne k ((2 : ℂ)⁻¹ ^ (k + 1)) hj, mul_zero]
  have hdiag_up : ‖renormDiagOp (wSeq n).toLp‖ ≤ 1 / 2 + (1 / 2 : ℝ) ^ (n + 2) := by
    rw [show renormDiagOp (wSeq n).toLp =
        renormDiagOp (basisVec 0 1) + renormDiagOp (basisVec (n + 1) 1) by
      rw [wSeq_toLp, map_add], hsingle_diag 0, hsingle_diag (n + 1)]
    calc ‖basisVec 0 ((2 : ℂ)⁻¹ ^ 1) + basisVec (n + 1) ((2 : ℂ)⁻¹ ^ (n + 2))‖
        ≤ ‖basisVec 0 ((2 : ℂ)⁻¹ ^ 1)‖ + ‖basisVec (n + 1) ((2 : ℂ)⁻¹ ^ (n + 2))‖ :=
          norm_add_le _ _
      _ = 1 / 2 + (1 / 2 : ℝ) ^ (n + 2) := by
          rw [norm_basisVec, norm_basisVec]; simp [norm_pow, norm_inv, one_div]
  change (3 / 2 ≤ max _ _ + _) ∧ (max _ _ + _ ≤ 3 / 2 + _)
  rw [hmax]; exact ⟨by linarith, by linarith⟩

/-- `CounterexampleSpace` fails pointwise strong smoothness (`IsPointwiseStronglySmooth ℂ`). -/
theorem remarkGT_counterexample_not_pointwiseStronglySmooth :
    ¬ IsPointwiseStronglySmooth ℂ CounterexampleSpace := by
  rw [isPointwiseStronglySmooth_iff_isSmulyanSmooth,
    isSmulyanSmooth_iff_seq_dual (𝕜 := ℂ) (E := CounterexampleSpace)]
  intro hseq
  let J : RenormL2 →ₗᵢ[ℂ] StrongDual ℂ CounterexampleSpace :=
    inclusionInDoubleDualLi (𝕜 := ℂ) (E := RenormL2)
  let u : RenormL2 := (2 / 3 : ℂ) • e0
  let v : ℕ → RenormL2 := fun n ↦ ((‖wSeq n‖ : ℂ)⁻¹) • wSeq n
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, norm_e0, Complex.norm_div, Complex.norm_ofNat, Complex.norm_ofNat]
    norm_num
  have hv_norm : ∀ n, ‖v n‖ = 1 := fun n ↦ by
    have hw_pos : 0 < ‖wSeq n‖ := by linarith [(norm_wSeq_bounds n).1]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hw_pos.le,
      inv_mul_cancel₀ hw_pos.ne']
  have hJ_eval : ∀ w : RenormL2, J w evalZeroCLM = (3 / 2 : ℂ) * w.toLp 0 := fun w ↦ by
    change (inclusionInDoubleDual ℂ RenormL2 w) evalZeroCLM = evalZeroCLM w
    exact dual_def ℂ RenormL2 w evalZeroCLM
  have hJu_x0 : J u evalZeroCLM = 1 := by
    rw [hJ_eval]
    change (3 / 2 : ℂ) * (((2 / 3 : ℂ) • e0.toLp) 0) = 1
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, e0_toLp, basisVec_apply_self 0 1]; norm_num
  have hw_tendsto : Tendsto (fun n ↦ ‖wSeq n‖) atTop (𝓝 (3 / 2)) := by
    have hpow : Tendsto (fun n : ℕ ↦ 3 / 2 + (1 / 2 : ℝ) ^ (n + 2)) atTop (𝓝 (3 / 2 + 0)) :=
      tendsto_const_nhds.add
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
          (tendsto_add_atTop_nat 2))
    rw [add_zero] at hpow
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
      (fun n ↦ (norm_wSeq_bounds n).1) (fun n ↦ (norm_wSeq_bounds n).2)
  have hJv_x0 : Tendsto (fun n ↦ J (v n) evalZeroCLM) atTop (𝓝 1) := by
    have heq : (fun n ↦ J (v n) evalZeroCLM) = fun n ↦ ((‖wSeq n‖ : ℂ)⁻¹) * (3 / 2 : ℂ) := by
      ext n
      rw [hJ_eval]
      change (3 / 2 : ℂ) * (((‖wSeq n‖ : ℂ)⁻¹ • (wSeq n).toLp) 0) = _
      have h0 : (wSeq n).toLp 0 = 1 := by
        rw [wSeq_toLp, lp.coeFn_add, Pi.add_apply, basisVec_apply_self,
          basisVec_apply_ne (n + 1) 1 (Nat.succ_ne_zero n).symm, add_zero]
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, h0, mul_one, mul_comm]
    rw [heq]
    have hinv : Tendsto (fun n ↦ (‖wSeq n‖ : ℂ)⁻¹) atTop (𝓝 ((3 / 2 : ℂ)⁻¹)) := by
      have hc : Tendsto (fun n ↦ (‖wSeq n‖ : ℂ)) atTop (𝓝 (3 / 2 : ℂ)) := by
        simpa [Function.comp_def, Complex.ofReal_div, Complex.ofReal_ofNat] using
          (Complex.continuous_ofReal.continuousAt.tendsto.comp hw_tendsto)
      exact hc.inv₀ (by norm_num)
    simpa using hinv.mul (tendsto_const_nhds (x := (3 / 2 : ℂ)))
  have hlim := hseq evalZeroCLM (fun _ ↦ J u) (fun n ↦ J (v n)) norm_evalZeroCLM
    (fun _ ↦ (J.norm_map u).trans hu_norm) (fun n ↦ (J.norm_map (v n)).trans (hv_norm n))
    (by simp [hJu_x0]) hJv_x0
  have hge : ∀ n : ℕ, 1 / 2 ≤ ‖J u - J (v n)‖ := fun n ↦ by
    have hJsub : ‖J u - J (v n)‖ = ‖v n - u‖ := by
      rw [← LinearIsometry.map_sub J u (v n), J.norm_map, norm_sub_rev]
    rw [hJsub]
    have htail_ge : ‖renormTailProj (v n - u).toLp‖ ≥
        ‖(renormTailProj (v n - u).toLp) (n + 1)‖ :=
      lp.norm_apply_le_norm (p := 2) (by norm_num) (renormTailProj (v n - u).toLp) (n + 1)
    have hcoord : (renormTailProj (v n - u).toLp) (n + 1) = (‖wSeq n‖ : ℂ)⁻¹ := by
      have hu0 : u.toLp (n + 1) = 0 := by
        change (((2 / 3 : ℂ) • e0.toLp) (n + 1)) = 0
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, e0_toLp,
          basisVec_apply_ne 0 1 (Nat.succ_ne_zero n), mul_zero]
      have hw1 : (wSeq n).toLp (n + 1) = 1 := by
        rw [wSeq_toLp, lp.coeFn_add, Pi.add_apply,
          basisVec_apply_ne 0 1 (Nat.succ_ne_zero n), basisVec_apply_self, zero_add]
      rw [renormTailProj_apply, lp.coeFn_sub, Pi.sub_apply]
      have hsingle0 : basisVec 0 ((v n - u).toLp 0) (n + 1) = 0 :=
        basisVec_apply_ne 0 ((v n - u).toLp 0) (Nat.succ_ne_zero n)
      change (v n - u).toLp (n + 1) - basisVec 0 ((v n - u).toLp 0) (n + 1) = _
      rw [hsingle0, sub_zero, RenormL2.toLp_sub, lp.coeFn_sub, Pi.sub_apply, hu0, sub_zero]
      change (((‖wSeq n‖ : ℂ)⁻¹ • (wSeq n).toLp) (n + 1)) = _
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hw1, mul_one]
    have hw_le2 : ‖wSeq n‖ ≤ 2 := by
      linarith [(norm_wSeq_bounds n).2, half_pow_succ_le (n + 1)]
    have hw_pos : 0 < ‖wSeq n‖ := by linarith [(norm_wSeq_bounds n).1]
    have hinv_ge : (1 / 2 : ℝ) ≤ (‖wSeq n‖)⁻¹ := by
      rw [one_div, inv_le_inv₀ zero_lt_two hw_pos]; exact hw_le2
    have hnorm_ge : ‖renormTailProj (v n - u).toLp‖ ≤ ‖v n - u‖ := by
      change ‖renormTailProj (v n - u).toLp‖ ≤
        max ‖(v n - u).toLp 0‖ ‖renormTailProj (v n - u).toLp‖ +
          ‖renormDiagOp (v n - u).toLp‖
      linarith [le_max_right ‖(v n - u).toLp 0‖ ‖renormTailProj (v n - u).toLp‖,
        norm_nonneg (renormDiagOp (v n - u).toLp)]
    have hcoord_norm : ‖(renormTailProj (v n - u).toLp) (n + 1)‖ = (‖wSeq n‖)⁻¹ := by
      rw [hcoord, norm_inv, Complex.norm_real, Real.norm_of_nonneg hw_pos.le]
    linarith
  have hle0 : (1 / 2 : ℝ) ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall hge)
  norm_num at hle0

/-- `CounterexampleSpace` fails Fréchet differentiability of the norm
(`IsFrechetDiffBanach`). -/
theorem remarkGT_counterexample_not_frechetDiffBanach :
    ¬ IsFrechetDiffBanach CounterexampleSpace := by
  rw [← isPointwiseStronglySmooth_iff_isFrechetDiffBanach ℂ CounterexampleSpace]
  exact remarkGT_counterexample_not_pointwiseStronglySmooth

/-- There exists a complex Banach space satisfying `RemarkGTWeakCond` that is not pointwise
strongly smooth. -/
theorem not_remarkGT_converse :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℂ X) (_ : CompleteSpace X),
      RemarkGTWeakCond X ∧ ¬ IsPointwiseStronglySmooth ℂ X :=
  ⟨CounterexampleSpace, inferInstance, inferInstance, inferInstance,
    remarkGT_counterexample_weakCond, remarkGT_counterexample_not_pointwiseStronglySmooth⟩

end Counterexample

end Papers.arxiv_2403_16213

end
