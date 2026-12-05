module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zsolt Páles and Amr Zakaria, "On the equality of generalized Bajraktarević means under first-order
differentiability assumptions", arXiv:2410.16074 (v1), https://arxiv.org/abs/2410.16074v1. Original
paper copyright (c) 2024 Zsolt Páles and Amr Zakaria, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2410_16074.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Real.Cardinality

/-!
# Auxiliary Results on Generalized Bajraktarević Means

Diagonal first-order partial derivatives, weight regularity transfer under local equality,
subinterval-to-global extension of `IsCanonicalRelOn`, and descendant and coalesced variable
reductions for generalized Bajraktarević means (`arXiv:2410.16074v1`, Section 2).

## Main declarations

* `Papers.arxiv_2410_16074.hasPartialDerivAt_bajraktarevicMean_diagVec`,
  `Papers.arxiv_2410_16074.diagOf_partialDeriv_bajraktarevicMean`.
* `Papers.arxiv_2410_16074.continuousOn_weight_iff_of_locallyEqualOn`,
  `Papers.arxiv_2410_16074.differentiableOn_weight_iff_of_locallyEqualOn`,
  `Papers.arxiv_2410_16074.contDiffOn_one_weight_iff_of_locallyEqualOn`.
* `Papers.arxiv_2410_16074.isCanonicalRelOn_of_subinterval`.
* `Papers.arxiv_2410_16074.locallyEqualOn_descendant_of_injective`,
  `Papers.arxiv_2410_16074.globallyEqualOn_descendant_of_injective`,
  `Papers.arxiv_2410_16074.locallyEqualOn_descendant`,
  `Papers.arxiv_2410_16074.globallyEqualOn_descendant`.
* `Papers.arxiv_2410_16074.locallyEqualOn_pair_of_lt`,
  `Papers.arxiv_2410_16074.globallyEqualOn_pair_of_lt`,
  `Papers.arxiv_2410_16074.locallyEqualOn_pair_of_ne`,
  `Papers.arxiv_2410_16074.globallyEqualOn_pair_of_ne`.
* `Papers.arxiv_2410_16074.bajraktarevicMean_coalesce_three_to_two`,
  `Papers.arxiv_2410_16074.locallyEqualOn_coalesce_three_to_two`,
  `Papers.arxiv_2410_16074.globallyEqualOn_coalesce_three_to_two`.

## Source correspondence

* `\label{TDB}`: `hasPartialDerivAt_bajraktarevicMean_diagVec`,
  `diagOf_partialDeriv_bajraktarevicMean`.
* `\label{Lreg}`: `continuousOn_weight_iff_of_locallyEqualOn`,
  `differentiableOn_weight_iff_of_locallyEqualOn`, `contDiffOn_one_weight_iff_of_locallyEqualOn`.
* `\label{TBM4}`: `isCanonicalRelOn_of_subinterval`.
* `\label{TRV}`: `locallyEqualOn_descendant_of_injective`,
  `globallyEqualOn_descendant_of_injective`, `locallyEqualOn_descendant`,
  `globallyEqualOn_descendant`.
* `\label{CRV}`: `locallyEqualOn_pair_of_lt`, `globallyEqualOn_pair_of_lt`,
  `locallyEqualOn_pair_of_ne`, `globallyEqualOn_pair_of_ne`.
* Coalesced $3$-to-$2$ step in `\label{TMain+}`: `bajraktarevicMean_coalesce_three_to_two`,
  `locallyEqualOn_coalesce_three_to_two`, `globallyEqualOn_coalesce_three_to_two`.

## Formalization Notes

None.
-/

@[expose] public section
open Filter Set
open scoped Topology ContDiff
namespace Papers.arxiv_2410_16074

/-! ### 1. Calculus of Generalized Inverses and Diagonal Partial Derivatives -/

private lemma hasDerivAt_genInv_of_mem_image {I : Set ℝ} {f : ℝ → ℝ} (hI : Real.IsOpenInterval I)
    (hf : DifferentiableOn ℝ f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0) {y : ℝ} (hy : y ∈ f '' I) :
    HasDerivAt (genInv I f) (deriv f (genInv I f y))⁻¹ y := by
  have hfm : IsStrictMonoOn I f := isStrictMonoOn_of_differentiableOn_deriv_ne_zero hI hf hf'
  have hy_nhds : f '' I ∈ 𝓝 y :=
    (isOpenInterval_image_of_continuousOn_isStrictMonoOn hI hf.continuousOn hfm).isOpen.mem_nhds hy
  have hgy : genInv I f y ∈ I := genInv_mem hI hfm (subset_convexHull ℝ (f '' I) hy)
  have hg_cont : ContinuousAt (genInv I f) y := (convexHull_image_eq_of_continuousOn hI
    hf.continuousOn ▸ continuousOn_genInv hI hfm).continuousAt hy_nhds
  exact HasDerivAt.of_local_left_inverse hg_cont
    (((hf _ hgy).differentiableAt (hI.isOpen.mem_nhds hgy)).hasDerivAt) (hf' _ hgy)
    (Filter.eventually_of_mem hy_nhds fun _ hz ↦ apply_genInv_of_mem_image hI hfm hz)
private lemma differentiableOn_genInv {I : Set ℝ} {f : ℝ → ℝ} (hI : Real.IsOpenInterval I)
    (hf : DifferentiableOn ℝ f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0) :
    DifferentiableOn ℝ (genInv I f) (f '' I) :=
  fun _ hy ↦ (hasDerivAt_genInv_of_mem_image hI hf hf' hy).differentiableAt.differentiableWithinAt
private lemma contDiffOn_one_genInv {I : Set ℝ} {f : ℝ → ℝ} (hI : Real.IsOpenInterval I)
    (hfc1 : ContDiffOn ℝ 1 f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0) :
    ContDiffOn ℝ 1 (genInv I f) (f '' I) := by
  have hf : DifferentiableOn ℝ f I := hfc1.differentiableOn one_ne_zero
  have hfm : IsStrictMonoOn I f := isStrictMonoOn_of_differentiableOn_deriv_ne_zero hI hf hf'
  have hg_cont : ContinuousOn (genInv I f) (f '' I) :=
    convexHull_image_eq_of_continuousOn hI hf.continuousOn ▸ continuousOn_genInv hI hfm
  have hmaps : Set.MapsTo (genInv I f) (f '' I) I :=
    fun _ hy ↦ genInv_mem hI hfm (subset_convexHull ℝ (f '' I) hy)
  have hdf_cont : ContinuousOn (deriv f) I := contDiffOn_zero.mp
    (((contDiffOn_succ_iff_deriv_of_isOpen hI.isOpen).mp
      ((show (1 : ℕ∞ω) = 0 + 1 from rfl) ▸ hfc1)).2.2)
  have hdg_cont : ContinuousOn (deriv (genInv I f)) (f '' I) :=
    ((hdf_cont.comp hg_cont hmaps).inv₀ fun _ hy ↦ hf' _ (hmaps hy)).congr fun _ hy ↦
      (hasDerivAt_genInv_of_mem_image hI hf hf' hy).deriv
  rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen
    (isOpenInterval_image_of_continuousOn_isStrictMonoOn hI hf.continuousOn hfm).isOpen]
  exact ⟨differentiableOn_genInv hI hf hf', by simp, contDiffOn_zero.mpr hdg_cont⟩
private lemma update_diagVec_mem_boxSet {n : ℕ} {J : Set ℝ} {y t : ℝ} (hy : y ∈ J) (ht : t ∈ J)
    (i : Fin n) : Function.update (diagVec n y) i t ∈ boxSet n J :=
  mem_boxSet.mpr fun j ↦ (eq_or_ne j i).elim (fun h ↦ by simpa [h] using ht)
    (fun h ↦ by simpa [Function.update_of_ne h] using hy)
private lemma sum_update_diagVec {n : ℕ} (h : Fin n → ℝ → ℝ) (y t : ℝ) (i : Fin n) :
    ∑ j, h j (Function.update (diagVec n y) i t j) =
      (∑ j ∈ Finset.univ.erase i, h j y) + h i t := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), add_comm, Function.update_self]
  exact congrArg (· + h i t) (Finset.sum_congr rfl fun j hj ↦ by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj), diagVec_apply])
private lemma sum_erase_pos {n : ℕ} (hn : 2 ≤ n) {I : Set ℝ} {p : Fin n → ℝ → ℝ}
    (hp : IsPosWeightOn I p) {y : ℝ} (hy : y ∈ I) (i : Fin n) :
    0 < ∑ j ∈ Finset.univ.erase i, p j y :=
  Finset.sum_pos (fun j _ ↦ hp j y hy) (Finset.card_pos.mp <| by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]; omega)
private lemma weightedRatio_update_diagVec {n : ℕ} (f : ℝ → ℝ) (p : Fin n → ℝ → ℝ)
    (y t : ℝ) (i : Fin n) : weightedRatio f p (Function.update (diagVec n y) i t) =
      ((∑ j ∈ Finset.univ.erase i, p j y) * f y + p i t * f t) /
        ((∑ j ∈ Finset.univ.erase i, p j y) + p i t) := by
  rw [weightedRatio_def, sum_update_diagVec (fun j z ↦ p j z * f z) y t i,
    sum_update_diagVec p y t i, Finset.sum_mul]
private lemma hasDerivAt_mul_sub_self {c f : ℝ → ℝ} {f' u : ℝ}
    (hc : ContinuousAt c u) (hf : HasDerivAt f f' u) :
    HasDerivAt (fun t ↦ c t * (f t - f u)) (c u * f') u := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hc0 : ContinuousAt c (u + 0) := by rwa [add_zero]
  have ht : Tendsto (fun t : ℝ ↦ c (u + t)) (𝓝[≠] 0) (𝓝 (c (u + 0))) :=
    (hc0.comp (continuous_const.add continuous_id).continuousAt).tendsto.mono_left
      nhdsWithin_le_nhds
  rw [add_zero] at ht
  refine (ht.mul (hasDerivAt_iff_tendsto_slope_zero.mp hf)).congr fun t ↦ ?_
  simp only [smul_eq_mul, sub_self, mul_zero, sub_zero]; ring
/-- Existence and formula for the `i`th first-order partial derivative of `bajraktarevicMean I f p`
at a diagonal point `diagVec n u` (`u ∈ I`): when `f` is differentiable on `I` with nonvanishing
derivative and `p i` is continuous on `I`, the `i`th partial derivative equals
`p i u / weightSum p u`. -/
theorem hasPartialDerivAt_bajraktarevicMean_diagVec {n : ℕ} {I : Set ℝ} {f : ℝ → ℝ}
    {p : Fin n → ℝ → ℝ} (hI : Real.IsOpenInterval I) (hf : DifferentiableOn ℝ f I)
    (hf' : ∀ x ∈ I, deriv f x ≠ 0) (hp : IsPosWeightOn I p) (i : Fin n)
    (hpi : ContinuousOn (p i) I) {u : ℝ} (hu : u ∈ I) :
    HasPartialDerivAt i (bajraktarevicMean I f p) (p i u / weightSum p u) (diagVec n u) := by
  have hn : 1 ≤ n := Nat.succ_le_of_lt i.pos; rw [hasPartialDerivAt_iff, diagVec_apply]
  have hfm : IsStrictMonoOn I f := isStrictMonoOn_of_differentiableOn_deriv_ne_zero hI hf hf'
  let S : ℝ := ∑ j ∈ Finset.univ.erase i, p j u
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ (hp j u hu).le
  have hS_eq : S + p i u = weightSum p u := by
    rw [weightSum_def, ← Finset.add_sum_erase Finset.univ (fun j ↦ p j u) (Finset.mem_univ i),
      add_comm]
  let g₁ : ℝ → ℝ := fun t ↦ p i t / (S + p i t)
  have hpi_at : ContinuousAt (p i) u := hpi.continuousAt (hI.isOpen.mem_nhds hu)
  have hg₁_cont : ContinuousAt g₁ u :=
    hpi_at.div (continuousAt_const.add hpi_at) (hS_eq.symm ▸ (weightSum_pos hn hp hu).ne')
  have hR_eq : (fun t ↦ weightedRatio f p (Function.update (diagVec n u) i t)) =ᶠ[𝓝 u]
      fun t ↦ f u + g₁ t * (f t - f u) := by
    filter_upwards [hI.isOpen.mem_nhds hu] with t ht
    have hden : S + p i t ≠ 0 := (add_pos_of_nonneg_of_pos hS_nn (hp i t ht)).ne'
    rw [weightedRatio_update_diagVec]
    change (S * f u + p i t * f t) / (S + p i t) = f u + p i t / (S + p i t) * (f t - f u)
    field_simp [hden]; ring
  have hR_d : HasDerivAt (fun t ↦ weightedRatio f p (Function.update (diagVec n u) i t))
      ((p i u / weightSum p u) * deriv f u) u :=
    ((show g₁ u = p i u / weightSum p u from congrArg (p i u / ·) hS_eq) ▸
      (hasDerivAt_mul_sub_self hg₁_cont
        (((hf u hu).differentiableAt (hI.isOpen.mem_nhds hu)).hasDerivAt)).const_add
        (f u)).congr_of_eventuallyEq hR_eq
  have hRu : weightedRatio f p (Function.update (diagVec n u) i u) = f u := by
    rw [Function.update_eq_self_iff.mpr (diagVec_apply n u i).symm, weightedRatio_def]
    simp only [diagVec_apply, ← Finset.sum_mul, ← weightSum_def]
    exact mul_div_cancel_left₀ (f u) (weightSum_pos hn hp hu).ne'
  have hginv_d : HasDerivAt (genInv I f) (deriv f u)⁻¹
      (weightedRatio f p (Function.update (diagVec n u) i u)) := by
    rw [hRu]; have hd := hasDerivAt_genInv_of_mem_image hI hf hf' ⟨u, hu, rfl⟩
    rwa [genInv_apply_self hI hfm hu] at hd
  have hval : (deriv f u)⁻¹ * ((p i u / weightSum p u) * deriv f u) = p i u / weightSum p u := by
    have hne : deriv f u ≠ 0 := hf' u hu; field_simp [hne]
  exact (hval ▸ hginv_d.comp u hR_d).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ bajraktarevicMean_apply I f p _)
/-- On `I`, the diagonalization of the `i`th partial derivative of `bajraktarevicMean I f p` equals
`u ↦ p i u / weightSum p u`. -/
theorem diagOf_partialDeriv_bajraktarevicMean {n : ℕ} {I : Set ℝ} {f : ℝ → ℝ}
    {p : Fin n → ℝ → ℝ} (hI : Real.IsOpenInterval I) (hf : DifferentiableOn ℝ f I)
    (hf' : ∀ x ∈ I, deriv f x ≠ 0) (hp : IsPosWeightOn I p) (i : Fin n)
    (hpi : ContinuousOn (p i) I) :
    Set.EqOn (diagOf (partialDeriv i (bajraktarevicMean I f p)))
      (fun u ↦ p i u / weightSum p u) I := fun _ hu ↦
  (diagOf_apply _ _).trans (hasPartialDerivAt_bajraktarevicMean_diagVec hI hf hf' hp i hpi hu).deriv

/-! ### 2. Regularity Transfer for Weight Functions under Local Equality -/

private lemma exists_ball_boxSet_subset {n : ℕ} (hn : 1 ≤ n) {I : Set ℝ} {U : Set (Fin n → ℝ)}
    (hUo : IsOpen U) (hUb : U ⊆ boxSet n I) (hd : diagSet n I ⊆ U) {x₀ : ℝ} (hx₀ : x₀ ∈ I) :
    ∃ δ > 0, Set.Ioo (x₀ - δ) (x₀ + δ) ⊆ I ∧ boxSet n (Set.Ioo (x₀ - δ) (x₀ + δ)) ⊆ U := by
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.isOpen_iff.mp hUo (diagVec n x₀) (hd (mem_diagSet.mpr ⟨x₀, hx₀, rfl⟩))
  have hbox : boxSet n (Set.Ioo (x₀ - δ) (x₀ + δ)) ⊆ U := fun v hv ↦ hball <| by
    rw [Metric.mem_ball, dist_pi_lt_iff hδ]
    intro j; rw [diagVec_apply, ← Metric.mem_ball, Real.ball_eq_Ioo]; exact mem_boxSet.mp hv j
  exact ⟨δ, hδ, fun _ ht ↦ by
    simpa only [diagVec_apply] using mem_boxSet.mp (hUb (hbox (diagVec_mem_boxSet ht))) ⟨0, hn⟩,
    hbox⟩
private lemma sum_mul_sub_update_diagVec {n : ℕ} (f : ℝ → ℝ) (p : Fin n → ℝ → ℝ)
    (y x z : ℝ) (i : Fin n) : ∑ j, p j (Function.update (diagVec n y) i x j) *
        (f z - f (Function.update (diagVec n y) i x j)) =
      (∑ j ∈ Finset.univ.erase i, p j y) * (f z - f y) + p i x * (f z - f x) := by
  rw [sum_update_diagVec (fun j t ↦ p j t * (f z - f t)) y x i, Finset.sum_mul]
private lemma exists_local_weight_formula {n : ℕ} (hn : 2 ≤ n) {I : Set ℝ} {f g : ℝ → ℝ}
    {p q : Fin n → ℝ → ℝ} (hI : Real.IsOpenInterval I) (hfc : ContinuousOn f I)
    (hfm : IsStrictMonoOn I f) (hgc : ContinuousOn g I) (hgm : IsStrictMonoOn I g)
    (hp : IsPosWeightOn I p) (hq : IsPosWeightOn I q)
    (hloc : LocallyEqualOn I (bajraktarevicMean I f p) (bajraktarevicMean I g q))
    (i : Fin n) {x₀ : ℝ} (hx₀ : x₀ ∈ I) :
    ∃ W : Set ℝ, ∃ y ∈ I, ∃ Sp > 0, ∃ Sq > 0, IsOpen W ∧ x₀ ∈ W ∧ W ⊆ I ∧
      ∀ x ∈ W, let R := (Sp * f y + p i x * f x) / (Sp + p i x)
        R ∈ f '' I ∧ genInv I f R ∈ I ∧ g (genInv I f R) - g x ≠ 0 ∧
        q i x = Sq * (g y - g (genInv I f R)) / (g (genInv I f R) - g x) := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨U, hUo, hUb, hd, heq⟩ := locallyEqualOn_iff.mp hloc
  obtain ⟨δ, hδ, hIoo_sub, hbox_sub⟩ := exists_ball_boxSet_subset hn1 hUo hUb hd hx₀
  let y : ℝ := x₀ + δ / 2; let W : Set ℝ := Set.Ioo (x₀ - δ) (x₀ + δ / 4)
  have hy_Ioo : y ∈ Set.Ioo (x₀ - δ) (x₀ + δ) := ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩
  have hyI : y ∈ I := hIoo_sub hy_Ioo
  have hW_sub_Ioo : W ⊆ Set.Ioo (x₀ - δ) (x₀ + δ) := fun _ hx ↦ ⟨hx.1, by linarith [hx.2]⟩
  have hW_sub_I : W ⊆ I := hW_sub_Ioo.trans hIoo_sub
  let Sp : ℝ := ∑ j ∈ Finset.univ.erase i, p j y; let Sq : ℝ := ∑ j ∈ Finset.univ.erase i, q j y
  refine ⟨W, y, hyI, Sp, sum_erase_pos hn hp hyI i, Sq, sum_erase_pos hn hq hyI i,
    isOpen_Ioo, ⟨by linarith, by linarith⟩, hW_sub_I, fun x hxW ↦ ?_⟩
  have hxI : x ∈ I := hW_sub_I hxW; have hxy : x < y := by dsimp [W, y] at hxW ⊢; linarith [hxW.2]
  let v : Fin n → ℝ := Function.update (diagVec n y) i x
  have hvU : v ∈ U := hbox_sub (update_diagVec_mem_boxSet hy_Ioo (hW_sub_Ioo hxW) i)
  have hvI : v ∈ boxSet n I := hUb hvU
  have hR_eq : weightedRatio f p v = (Sp * f y + p i x * f x) / (Sp + p i x) :=
    weightedRatio_update_diagVec f p y x i
  have hR_mem : (Sp * f y + p i x * f x) / (Sp + p i x) ∈ f '' I := by
    rw [← hR_eq, ← convexHull_image_eq_of_continuousOn hI hfc]
    exact weightedRatio_mem_convexHull hn1 hp hvI
  let z : ℝ := genInv I f ((Sp * f y + p i x * f x) / (Sp + p i x))
  have hz_eq_f : z = bajraktarevicMean I f p v := by rw [bajraktarevicMean_apply, hR_eq]
  have hzI : z ∈ I := hz_eq_f ▸ bajraktarevicMean_mem hn1 hI hfm hp hvI
  have hz_ne_x : z ≠ x := fun hzx ↦ by
    have hsum_p := sum_mul_sub_bajraktarevicMean_eq_zero hn1 hI hfc hfm hp hvI
    rw [← hz_eq_f, sum_mul_sub_update_diagVec f p y x z i, hzx, sub_self, mul_zero,
      add_zero] at hsum_p
    exact hxy.ne (hfm.injOn hxI hyI (sub_eq_zero.mp
      ((mul_eq_zero.mp hsum_p).resolve_left (sum_erase_pos hn hp hyI i).ne')))
  have hgz_ne : g z - g x ≠ 0 := sub_ne_zero.mpr fun hge ↦ hz_ne_x (hgm.injOn hzI hxI hge)
  have hsum_q := sum_mul_sub_bajraktarevicMean_eq_zero hn1 hI hgc hgm hq hvI
  rw [← hz_eq_f.trans (heq hvU), sum_mul_sub_update_diagVec g q y x z i] at hsum_q
  exact ⟨hR_mem, hzI, hgz_ne, (eq_div_iff hgz_ne).mpr (by dsimp [Sq] at hsum_q ⊢; linarith)⟩
private lemma continuousOn_weight_of_locallyEqualOn {n : ℕ} (hn : 2 ≤ n) {I : Set ℝ}
    {f g : ℝ → ℝ} {p q : Fin n → ℝ → ℝ} (hI : Real.IsOpenInterval I) (hfc : ContinuousOn f I)
    (hfm : IsStrictMonoOn I f) (hgc : ContinuousOn g I) (hgm : IsStrictMonoOn I g)
    (hp : IsPosWeightOn I p) (hq : IsPosWeightOn I q)
    (hloc : LocallyEqualOn I (bajraktarevicMean I f p) (bajraktarevicMean I g q))
    (i : Fin n) (hpi : ContinuousOn (p i) I) : ContinuousOn (q i) I := fun x₀ hx₀ ↦ by
  obtain ⟨W, y, _, Sp, hSp, _, _, hWo, hx₀W, hWI, hform⟩ :=
    exists_local_weight_formula hn hI hfc hfm hgc hgm hp hq hloc i hx₀
  have hR_cont : ContinuousOn (fun x ↦ (Sp * f y + p i x * f x) / (Sp + p i x)) W :=
    (continuousOn_const.add ((hpi.mono hWI).mul (hfc.mono hWI))).div
      (continuousOn_const.add (hpi.mono hWI)) fun x hx ↦ (add_pos hSp (hp i x (hWI hx))).ne'
  have hginv : ContinuousOn (genInv I f) (f '' I) :=
    convexHull_image_eq_of_continuousOn hI hfc ▸ continuousOn_genInv hI hfm
  have hgz := hgc.comp (hginv.comp hR_cont fun x hx ↦ (hform x hx).1) fun x hx ↦ (hform x hx).2.1
  have hqW : ContinuousOn (q i) W := ((continuousOn_const.mul (continuousOn_const.sub hgz)).div
    (hgz.sub (hgc.mono hWI)) fun x hx ↦ (hform x hx).2.2.1).congr fun x hx ↦ (hform x hx).2.2.2
  exact ((hqW x₀ hx₀W).continuousAt (hWo.mem_nhds hx₀W)).continuousWithinAt
/-- Regularity transfer (continuity): under local equality of `bajraktarevicMean I f p` and
`bajraktarevicMean I g q` on `I^n` (`2 ≤ n`) with continuous strictly monotone generators `f` and
`g`, the `i`th weight `p i` is continuous on `I` if and only if `q i` is continuous on `I`. -/
theorem continuousOn_weight_iff_of_locallyEqualOn {n : ℕ} (hn : 2 ≤ n) {I : Set ℝ} {f g : ℝ → ℝ}
    {p q : Fin n → ℝ → ℝ} (hI : Real.IsOpenInterval I) (hfc : ContinuousOn f I)
    (hfm : IsStrictMonoOn I f) (hgc : ContinuousOn g I) (hgm : IsStrictMonoOn I g)
    (hp : IsPosWeightOn I p) (hq : IsPosWeightOn I q)
    (hloc : LocallyEqualOn I (bajraktarevicMean I f p) (bajraktarevicMean I g q)) (i : Fin n) :
    ContinuousOn (p i) I ↔ ContinuousOn (q i) I :=
  ⟨continuousOn_weight_of_locallyEqualOn hn hI hfc hfm hgc hgm hp hq hloc i,
    continuousOn_weight_of_locallyEqualOn hn hI hgc hgm hfc hfm hq hp hloc.symm i⟩
private lemma differentiableOn_weight_of_locallyEqualOn {n : ℕ} (hn : 2 ≤ n) {I : Set ℝ}
    {f g : ℝ → ℝ} {p q : Fin n → ℝ → ℝ} (hI : Real.IsOpenInterval I)
    (hfd : DifferentiableOn ℝ f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0)
    (hgd : DifferentiableOn ℝ g I) (hg' : ∀ x ∈ I, deriv g x ≠ 0)
    (hp : IsPosWeightOn I p) (hq : IsPosWeightOn I q)
    (hloc : LocallyEqualOn I (bajraktarevicMean I f p) (bajraktarevicMean I g q))
    (i : Fin n) (hpi : DifferentiableOn ℝ (p i) I) : DifferentiableOn ℝ (q i) I := fun x₀ hx₀ ↦ by
  have hfm : IsStrictMonoOn I f := isStrictMonoOn_of_differentiableOn_deriv_ne_zero hI hfd hf'
  have hgm : IsStrictMonoOn I g := isStrictMonoOn_of_differentiableOn_deriv_ne_zero hI hgd hg'
  obtain ⟨W, y, _, Sp, hSp, _, _, hWo, hx₀W, hWI, hform⟩ :=
    exists_local_weight_formula hn hI hfd.continuousOn hfm hgd.continuousOn hgm hp hq hloc i hx₀
  have hR_d : DifferentiableOn ℝ (fun x ↦ (Sp * f y + p i x * f x) / (Sp + p i x)) W :=
    ((differentiableOn_const _).add ((hpi.mono hWI).mul (hfd.mono hWI))).fun_div
      ((differentiableOn_const _).add (hpi.mono hWI)) fun x hx ↦ (add_pos hSp (hp i x (hWI hx))).ne'
  have hgz := hgd.comp ((differentiableOn_genInv hI hfd hf').comp hR_d fun x hx ↦ (hform x hx).1)
    fun x hx ↦ (hform x hx).2.1
  have hqW : DifferentiableOn ℝ (q i) W :=
    (((differentiableOn_const _).mul ((differentiableOn_const _).sub hgz)).fun_div
      (hgz.sub (hgd.mono hWI)) fun x hx ↦ (hform x hx).2.2.1).congr fun x hx ↦ (hform x hx).2.2.2
  exact ((hqW x₀ hx₀W).differentiableAt (hWo.mem_nhds hx₀W)).differentiableWithinAt
/-- Regularity transfer (differentiability): when `f` and `g` are differentiable on `I` with
nonvanishing first derivatives and `bajraktarevicMean I f p` and `bajraktarevicMean I g q` are
locally equal on `I^n` (`2 ≤ n`), `p i` is differentiable on `I` if and only if `q i` is
differentiable on `I`. -/
theorem differentiableOn_weight_iff_of_locallyEqualOn {n : ℕ} (hn : 2 ≤ n) {I : Set ℝ}
    {f g : ℝ → ℝ} {p q : Fin n → ℝ → ℝ} (hI : Real.IsOpenInterval I)
    (hfd : DifferentiableOn ℝ f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0)
    (hgd : DifferentiableOn ℝ g I) (hg' : ∀ x ∈ I, deriv g x ≠ 0)
    (hp : IsPosWeightOn I p) (hq : IsPosWeightOn I q)
    (hloc : LocallyEqualOn I (bajraktarevicMean I f p) (bajraktarevicMean I g q)) (i : Fin n) :
    DifferentiableOn ℝ (p i) I ↔ DifferentiableOn ℝ (q i) I :=
  ⟨differentiableOn_weight_of_locallyEqualOn hn hI hfd hf' hgd hg' hp hq hloc i,
    differentiableOn_weight_of_locallyEqualOn hn hI hgd hg' hfd hf' hq hp hloc.symm i⟩
private lemma contDiffOn_one_weight_of_locallyEqualOn {n : ℕ} (hn : 2 ≤ n) {I : Set ℝ}
    {f g : ℝ → ℝ} {p q : Fin n → ℝ → ℝ} (hI : Real.IsOpenInterval I)
    (hfc1 : ContDiffOn ℝ 1 f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0)
    (hgc1 : ContDiffOn ℝ 1 g I) (hg' : ∀ x ∈ I, deriv g x ≠ 0)
    (hp : IsPosWeightOn I p) (hq : IsPosWeightOn I q)
    (hloc : LocallyEqualOn I (bajraktarevicMean I f p) (bajraktarevicMean I g q))
    (i : Fin n) (hpi : ContDiffOn ℝ 1 (p i) I) : ContDiffOn ℝ 1 (q i) I := fun x₀ hx₀ ↦ by
  have hfd : DifferentiableOn ℝ f I := hfc1.differentiableOn one_ne_zero
  have hgd : DifferentiableOn ℝ g I := hgc1.differentiableOn one_ne_zero
  have hfm : IsStrictMonoOn I f := isStrictMonoOn_of_differentiableOn_deriv_ne_zero hI hfd hf'
  have hgm : IsStrictMonoOn I g := isStrictMonoOn_of_differentiableOn_deriv_ne_zero hI hgd hg'
  obtain ⟨W, y, _, Sp, hSp, _, _, hWo, hx₀W, hWI, hform⟩ :=
    exists_local_weight_formula hn hI hfd.continuousOn hfm hgd.continuousOn hgm hp hq hloc i hx₀
  have hR_c1 : ContDiffOn ℝ 1 (fun x ↦ (Sp * f y + p i x * f x) / (Sp + p i x)) W :=
    (contDiffOn_const.add ((hpi.mono hWI).mul (hfc1.mono hWI))).fun_div
      (contDiffOn_const.add (hpi.mono hWI)) fun x hx ↦ (add_pos hSp (hp i x (hWI hx))).ne'
  have hgz := hgc1.comp ((contDiffOn_one_genInv hI hfc1 hf').comp hR_c1 fun x hx ↦ (hform x hx).1)
    fun x hx ↦ (hform x hx).2.1
  have hqW : ContDiffOn ℝ 1 (q i) W :=
    ((contDiffOn_const.mul (contDiffOn_const.sub hgz)).fun_div (hgz.sub (hgc1.mono hWI))
      fun x hx ↦ (hform x hx).2.2.1).congr fun x hx ↦ (hform x hx).2.2.2
  exact ((hqW x₀ hx₀W).contDiffAt (hWo.mem_nhds hx₀W)).contDiffWithinAt
/-- Regularity transfer ($C^1$): when `f` and `g` are continuously differentiable on `I` with
nonvanishing first derivatives and `bajraktarevicMean I f p` and `bajraktarevicMean I g q` are
locally equal on `I^n` (`2 ≤ n`), `p i` is continuously differentiable on `I` if and only if `q i`
is continuously differentiable on `I`. -/
theorem contDiffOn_one_weight_iff_of_locallyEqualOn {n : ℕ} (hn : 2 ≤ n) {I : Set ℝ}
    {f g : ℝ → ℝ} {p q : Fin n → ℝ → ℝ} (hI : Real.IsOpenInterval I)
    (hfc1 : ContDiffOn ℝ 1 f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0)
    (hgc1 : ContDiffOn ℝ 1 g I) (hg' : ∀ x ∈ I, deriv g x ≠ 0)
    (hp : IsPosWeightOn I p) (hq : IsPosWeightOn I q)
    (hloc : LocallyEqualOn I (bajraktarevicMean I f p) (bajraktarevicMean I g q)) (i : Fin n) :
    ContDiffOn ℝ 1 (p i) I ↔ ContDiffOn ℝ 1 (q i) I :=
  ⟨contDiffOn_one_weight_of_locallyEqualOn hn hI hfc1 hf' hgc1 hg' hp hq hloc i,
    contDiffOn_one_weight_of_locallyEqualOn hn hI hgc1 hg' hfc1 hf' hq hp hloc.symm i⟩

/-! ### 3. Extension of the Canonical Relation from a Subinterval -/

private lemma ordConnected_union_of_nonempty_inter {A B : Set ℝ}
    (hA : A.OrdConnected) (hB : B.OrdConnected) (hne : (A ∩ B).Nonempty) :
    (A ∪ B).OrdConnected := by
  obtain ⟨w, hwA, hwB⟩ := hne; refine ⟨fun x hx y hy z hz ↦ ?_⟩
  rcases hx with hxA | hxB <;> rcases hy with hyA | hyB
  · exact Or.inl (hA.out hxA hyA hz)
  · exact (le_total z w).elim (fun h ↦ Or.inl (hA.out hxA hwA ⟨hz.1, h⟩))
      (fun h ↦ Or.inr (hB.out hwB hyB ⟨h, hz.2⟩))
  · exact (le_total z w).elim (fun h ↦ Or.inr (hB.out hxB hwB ⟨hz.1, h⟩))
      (fun h ↦ Or.inl (hA.out hwA hyA ⟨h, hz.2⟩))
  · exact Or.inr (hB.out hxB hyB hz)
private lemma mem_closure_Ioo_min_max {a b : ℝ} (hab : a ≠ b) :
    b ∈ closure (Set.Ioo (min a b) (max a b)) := by
  rw [closure_Ioo (min_lt_max.mpr hab).ne]; exact ⟨min_le_right _ _, le_max_right _ _⟩
private lemma strict_internal_update_diagVec {n : ℕ} (hn : 2 ≤ n) {I : Set ℝ} {f : ℝ → ℝ}
    {p : Fin n → ℝ → ℝ} (hI : Real.IsOpenInterval I) (hfc : ContinuousOn f I)
    (hfm : IsStrictMonoOn I f) (hp : IsPosWeightOn I p) {u x : ℝ} (hu : u ∈ I) (hx : x ∈ I)
    (hux : u ≠ x) (i : Fin n) : bajraktarevicMean I f p (Function.update (diagVec n u) i x) ∈
      Set.Ioo (min u x) (max u x) := by
  have hn1 : 1 ≤ n := by omega
  let v : Fin n → ℝ := Function.update (diagVec n u) i x
  have hvI : v ∈ boxSet n I := update_diagVec_mem_boxSet hu hx i
  let z : ℝ := bajraktarevicMean I f p v
  have hne_fin : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn1⟩, Finset.mem_univ _⟩
  obtain ⟨hle_z, hz_le⟩ := inf_le_bajraktarevicMean_and_le_sup hn1 hI hfm hp hvI
  have hmin_le : min u x ≤ z := (Finset.le_inf' hne_fin _ fun j _ ↦ by
    rcases eq_or_ne j i with rfl | hne <;> simp [v, Function.update_of_ne, *]).trans hle_z
  have hz_max : z ≤ max u x := hz_le.trans (Finset.sup'_le hne_fin _ fun j _ ↦ by
    rcases eq_or_ne j i with rfl | hne <;> simp [v, Function.update_of_ne, *])
  have hsum := sum_mul_sub_bajraktarevicMean_eq_zero hn1 hI hfc hfm hp hvI
  rw [show bajraktarevicMean I f p v = z from rfl, sum_mul_sub_update_diagVec f p u x z i] at hsum
  have hz_ne_u : z ≠ u := fun hzu ↦ by
    rw [hzu, sub_self, mul_zero, zero_add] at hsum
    exact hux (hfm.injOn hu hx (sub_eq_zero.mp
      ((mul_eq_zero.mp hsum).resolve_left (hp i x hx).ne')))
  have hz_ne_x : z ≠ x := fun hzx ↦ by
    rw [hzx, sub_self, mul_zero, add_zero] at hsum
    exact hux (hfm.injOn hx hu (sub_eq_zero.mp
      ((mul_eq_zero.mp hsum).resolve_left (sum_erase_pos hn hp hu i).ne'))).symm
  change z ∈ Set.Ioo (min u x) (max u x)
  rcases lt_or_gt_of_ne hux with hlt | hgt
  · rw [min_eq_left hlt.le] at hmin_le ⊢; rw [max_eq_right hlt.le] at hz_max ⊢
    exact ⟨hmin_le.lt_of_ne' hz_ne_u, hz_max.lt_of_ne hz_ne_x⟩
  · rw [min_eq_right hgt.le] at hmin_le ⊢; rw [max_eq_left hgt.le] at hz_max ⊢
    exact ⟨hmin_le.lt_of_ne' hz_ne_x, hz_max.lt_of_ne hz_ne_u⟩
private lemma Ioo_min_max_props {a b : ℝ} (hab : a ≠ b) :
    (a + b) / 2 ∈ Set.Ioo (min a b) (max a b) ∧ ∀ u ∈ Set.Ioo (min a b) (max a b), u ≠ b ∧
      Set.Ioo (min u b) (max u b) ⊆ Set.Ioo (min a b) (max a b) ∧ |u - b| < |a - b| := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · rw [min_eq_left hlt.le, max_eq_right hlt.le]
    refine ⟨⟨by linarith, by linarith⟩, fun u hu ↦ ⟨hu.2.ne, fun w hw ↦ ?_, ?_⟩⟩
    · rw [min_eq_left hu.2.le, max_eq_right hu.2.le] at hw; exact ⟨hu.1.trans hw.1, hw.2⟩
    · rw [abs_of_neg (by linarith [hu.2]), abs_of_neg (by linarith)]; linarith [hu.1]
  · rw [min_eq_right hgt.le, max_eq_left hgt.le]
    refine ⟨⟨by linarith, by linarith⟩, fun u hu ↦ ⟨hu.1.ne', fun w hw ↦ ?_, ?_⟩⟩
    · rw [min_eq_right hu.1.le, max_eq_left hu.1.le] at hw; exact ⟨hw.1, hw.2.trans hu.2⟩
    · rw [abs_of_pos (by linarith [hu.1]), abs_of_pos (by linarith)]; linarith [hu.2]
private lemma continuousOn_bajraktarevicMean_update_diagVec {n : ℕ} (hn : 2 ≤ n) {I : Set ℝ}
    {f : ℝ → ℝ} {p : Fin n → ℝ → ℝ} (hI : Real.IsOpenInterval I) (hfc : ContinuousOn f I)
    (hfm : IsStrictMonoOn I f) (hp : IsPosWeightOn I p) (i : Fin n) (hpi : ContinuousOn (p i) I)
    {u : ℝ} (hu : u ∈ I) :
    ContinuousOn (fun x ↦ bajraktarevicMean I f p (Function.update (diagVec n u) i x)) I := by
  have hn1 : 1 ≤ n := by omega
  let Sp : ℝ := ∑ j ∈ Finset.univ.erase i, p j u
  have hR_cont : ContinuousOn (fun x ↦ (Sp * f u + p i x * f x) / (Sp + p i x)) I :=
    (continuousOn_const.add (hpi.mul hfc)).div (continuousOn_const.add hpi)
      fun x hx ↦ (add_pos (sum_erase_pos hn hp hu i) (hp i x hx)).ne'
  have hginv : ContinuousOn (genInv I f) (f '' I) :=
    convexHull_image_eq_of_continuousOn hI hfc ▸ continuousOn_genInv hI hfm
  refine (hginv.comp hR_cont fun x hx ↦ ?_).congr fun x _ ↦ ?_
  · have hch := weightedRatio_mem_convexHull (f := f) hn1 hp (update_diagVec_mem_boxSet hu hx i)
    rwa [convexHull_image_eq_of_continuousOn hI hfc, weightedRatio_update_diagVec] at hch
  · rw [bajraktarevicMean_apply, weightedRatio_update_diagVec]; rfl
private lemma eventually_eq_tilde_coord {n : ℕ} (hn : 2 ≤ n) {I₁ M J : Set ℝ}
    {f g gTilde : ℝ → ℝ} {p q qTilde : Fin n → ℝ → ℝ} {a b c d xStar : ℝ}
    (hI₁ : Real.IsOpenInterval I₁) (hxStar_I₁ : xStar ∈ I₁) (hfc : ContinuousOn f I₁)
    (hfm : IsStrictMonoOn I₁ f) (hp : IsPosWeightOn I₁ p) (hpc : ∀ i, ContinuousOn (p i) I₁)
    (hgc : ContinuousOn g I₁) (hgm : IsStrictMonoOn I₁ g) (hq : IsPosWeightOn I₁ q)
    (hgT_c : ContinuousOn gTilde I₁) (hgT_m : IsStrictMonoOn I₁ gTilde)
    (hqT_p : IsPosWeightOn I₁ qTilde) (hrelM : IsCanonicalRelOn M f g p q a b c d)
    (hgT_def : ∀ x ∈ M, gTilde x = (a * f x + b) / (c * f x + d))
    (hqT_def : ∀ j, ∀ x ∈ M, qTilde j x = (c * f x + d) * p j x)
    (hmean_eq : ∀ v ∈ boxSet n I₁, bajraktarevicMean I₁ g q v = bajraktarevicMean I₁ f p v ∧
      bajraktarevicMean I₁ gTilde qTilde v = bajraktarevicMean I₁ f p v)
    (hJo : IsOpen J) (hJ_ne : J.Nonempty) (hJM : J ⊆ M) (hJI₁ : J ⊆ I₁)
    (hJ_seg : ∀ u ∈ J, u ≠ xStar ∧ Set.Ioo (min u xStar) (max u xStar) ⊆ J) (i : Fin n) :
    ∀ᶠ x in 𝓝 xStar, g x = gTilde x ∧ q i x = qTilde i x := by
  have hn1 : 1 ≤ n := by omega
  let zOf : ℝ → ℝ → ℝ := fun u x ↦ bajraktarevicMean I₁ f p (Function.update (diagVec n u) i x)
  have hzOf_cont : ∀ u ∈ I₁, ContinuousAt (zOf u) xStar := fun u huI₁ ↦
    (continuousOn_bajraktarevicMean_update_diagVec hn hI₁ hfc hfm hp i (hpc i) huI₁).continuousAt
      (hI₁.isOpen.mem_nhds hxStar_I₁)
  obtain ⟨u₁, hu₁J⟩ := hJ_ne; obtain ⟨hu₁_ne, hu₁_seg⟩ := hJ_seg u₁ hu₁J
  have hz₁J : zOf u₁ xStar ∈ J := hu₁_seg
    (strict_internal_update_diagVec hn hI₁ hfc hfm hp (hJI₁ hu₁J) hxStar_I₁ hu₁_ne i)
  obtain ⟨hz₁_ne, hz₁_seg⟩ := hJ_seg (zOf u₁ xStar) hz₁J
  let u₂ : ℝ := (zOf u₁ xStar + xStar) / 2
  have hu₂_Ioo := (Ioo_min_max_props hz₁_ne).1
  have hu₂J : u₂ ∈ J := hz₁_seg hu₂_Ioo
  obtain ⟨hu₂_ne, hu₂_seg⟩ := hJ_seg u₂ hu₂J
  have hz₂_Ioo := strict_internal_update_diagVec hn hI₁ hfc hfm hp (hJI₁ hu₂J) hxStar_I₁ hu₂_ne i
  have hz₂J : zOf u₂ xStar ∈ J := hu₂_seg hz₂_Ioo
  have hz₁₂_ne : zOf u₁ xStar ≠ zOf u₂ xStar := fun heq_z ↦ by
    have h1 := ((Ioo_min_max_props hz₁_ne).2 u₂ hu₂_Ioo).2.2
    have h2 := ((Ioo_min_max_props hu₂_ne).2 (zOf u₂ xStar) hz₂_Ioo).2.2
    rw [← heq_z] at h2; linarith
  have hev_ne : ∀ᶠ x in 𝓝 xStar, zOf u₁ x ≠ zOf u₂ x :=
    (((hzOf_cont u₁ (hJI₁ hu₁J)).sub (hzOf_cont u₂ (hJI₁ hu₂J))).eventually_ne
      (sub_ne_zero.mpr hz₁₂_ne)).mono fun _ h ↦ sub_ne_zero.mp h
  filter_upwards [hI₁.isOpen.mem_nhds hxStar_I₁,
    (hzOf_cont u₁ (hJI₁ hu₁J)).eventually (hJo.mem_nhds hz₁J),
    (hzOf_cont u₂ (hJI₁ hu₂J)).eventually (hJo.mem_nhds hz₂J), hev_ne]
    with x hxI₁ hxz₁J hxz₂J hxz_ne
  have hrel_eq : ∀ u ∈ J, zOf u x ∈ J →
      q i x * (gTilde (zOf u x) - g x) = qTilde i x * (gTilde (zOf u x) - gTilde x) := by
    intro u huJ hzuJ
    let v : Fin n → ℝ := Function.update (diagVec n u) i x
    have hvI₁ : v ∈ boxSet n I₁ := update_diagVec_mem_boxSet (hJI₁ huJ) hxI₁ i
    obtain ⟨hmean_gq, hmean_tilde⟩ := hmean_eq v hvI₁
    have hsum_gq := sum_mul_sub_bajraktarevicMean_eq_zero hn1 hI₁ hgc hgm hq hvI₁
    have hsum_t := sum_mul_sub_bajraktarevicMean_eq_zero hn1 hI₁ hgT_c hgT_m hqT_p hvI₁
    rw [hmean_gq, show bajraktarevicMean I₁ f p v = zOf u x from rfl,
      sum_mul_sub_update_diagVec g q u x (zOf u x) i] at hsum_gq
    rw [hmean_tilde, show bajraktarevicMean I₁ f p v = zOf u x from rfl,
      sum_mul_sub_update_diagVec gTilde qTilde u x (zOf u x) i] at hsum_t
    have hgu : g u = gTilde u :=
      ((isCanonicalRelOn_iff.mp hrelM).2.1 u (hJM huJ)).trans (hgT_def u (hJM huJ)).symm
    have hgz : g (zOf u x) = gTilde (zOf u x) :=
      ((isCanonicalRelOn_iff.mp hrelM).2.1 _ (hJM hzuJ)).trans (hgT_def _ (hJM hzuJ)).symm
    have hS_eq : (∑ j ∈ Finset.univ.erase i, q j u) = ∑ j ∈ Finset.univ.erase i, qTilde j u :=
      Finset.sum_congr rfl fun j _ ↦ ((isCanonicalRelOn_iff.mp hrelM).2.2 j u (hJM huJ)).trans
        (hqT_def j u (hJM huJ)).symm
    rw [hgu, hgz, hS_eq] at hsum_gq; linarith
  have heq₁ := hrel_eq u₁ hu₁J hxz₁J; have heq₂ := hrel_eq u₂ hu₂J hxz₂J
  have hg_diff_ne : gTilde (zOf u₂ x) - gTilde (zOf u₁ x) ≠ 0 :=
    sub_ne_zero.mpr fun hge ↦ hxz_ne (hgT_m.injOn (hJI₁ hxz₂J) (hJI₁ hxz₁J) hge).symm
  have hqi_eq : q i x = qTilde i x := mul_right_cancel₀ hg_diff_ne (by linarith)
  rw [hqi_eq] at heq₁
  exact ⟨by linarith [mul_left_cancel₀ (hqT_p i x hxI₁).ne' heq₁], hqi_eq⟩
private lemma extend_canonicalRelOn_at_boundary {n : ℕ} (hn : 2 ≤ n) {I M : Set ℝ}
    {f g : ℝ → ℝ} {p q : Fin n → ℝ → ℝ} {a b c d : ℝ}
    (hI : Real.IsOpenInterval I) (hfc : ContinuousOn f I) (hfm : IsStrictMonoOn I f)
    (hgc : ContinuousOn g I) (hgm : IsStrictMonoOn I g) (hp : IsPosWeightOn I p)
    (hpc : ∀ i, ContinuousOn (p i) I) (hq : IsPosWeightOn I q) (hqc : ∀ i, ContinuousOn (q i) I)
    (hloc : LocallyEqualOn I (bajraktarevicMean I f p) (bajraktarevicMean I g q))
    (habcd : a * d ≠ b * c) (hMI : M ⊆ I) (hrelM : IsCanonicalRelOn M f g p q a b c d)
    {m₀ xStar : ℝ} (hxStar : xStar ∈ I) (hm₀_ne : m₀ ≠ xStar)
    (hseg : Set.Ioo (min m₀ xStar) (max m₀ xStar) ⊆ M) :
    ∃ η > 0, Set.Ioo (xStar - η) (xStar + η) ⊆ I ∧
      IsCanonicalRelOn (Set.Ioo (xStar - η) (xStar + η)) f g p q a b c d := by
  have hn1 : 1 ≤ n := by omega
  let i₀ : Fin n := ⟨0, hn1⟩; have hxStar_cl_seg := mem_closure_Ioo_min_max hm₀_ne
  have hne_bot : (𝓝[M] xStar).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (closure_mono hseg hxStar_cl_seg)
  have hcfp_lim : Tendsto (fun x ↦ (c * f x + d) * p i₀ x) (𝓝[M] xStar)
      (𝓝 ((c * f xStar + d) * p i₀ xStar)) :=
    (((continuousWithinAt_const.mul ((hfc xStar hxStar).mono hMI)).add
      continuousWithinAt_const).mul ((hpc i₀ xStar hxStar).mono hMI)).tendsto
  have hq0_xStar : q i₀ xStar = (c * f xStar + d) * p i₀ xStar :=
    tendsto_nhds_unique (((hqc i₀ xStar hxStar).mono hMI).tendsto.congr'
      (eventuallyEq_nhdsWithin_iff.mpr
        (Filter.Eventually.of_forall fun x hxM ↦ (isCanonicalRelOn_iff.mp hrelM).2.2 i₀ x hxM)))
      hcfp_lim
  have hden_pos_xStar : 0 < c * f xStar + d :=
    pos_of_mul_pos_left (hq0_xStar ▸ hq i₀ xStar hxStar) (hp i₀ xStar hxStar).le
  obtain ⟨U, hUo, hUb, hd, heq⟩ := locallyEqualOn_iff.mp hloc
  obtain ⟨δ₁, hδ₁, hIoo₁_sub, hbox₁_sub⟩ := exists_ball_boxSet_subset hn1 hUo hUb hd hxStar
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.mem_nhds_iff.mp
    (((continuousAt_const.mul ((hfc xStar hxStar).continuousAt (hI.isOpen.mem_nhds hxStar))).add
      continuousAt_const).eventually (Ioi_mem_nhds hden_pos_xStar))
  let δ : ℝ := min δ₁ δ₂; have hδ : 0 < δ := lt_min hδ₁ hδ₂
  let I₁ : Set ℝ := Set.Ioo (xStar - δ) (xStar + δ)
  have hI₁ : Real.IsOpenInterval I₁ := Real.isOpenInterval_Ioo (by linarith)
  have hxStar_I₁ : xStar ∈ I₁ := ⟨by linarith, by linarith⟩
  have hI₁_sub_δ₁ : I₁ ⊆ Set.Ioo (xStar - δ₁) (xStar + δ₁) := fun _ hx ↦
    ⟨by linarith [hx.1, min_le_left δ₁ δ₂], by linarith [hx.2, min_le_left δ₁ δ₂]⟩
  have hI₁_sub_I : I₁ ⊆ I := hI₁_sub_δ₁.trans hIoo₁_sub
  have hbox_I₁_U : boxSet n I₁ ⊆ U :=
    fun _ hv ↦ hbox₁_sub (mem_boxSet.mpr fun j ↦ hI₁_sub_δ₁ (mem_boxSet.mp hv j))
  have hden_I₁ : ∀ x ∈ I₁, 0 < c * f x + d := fun _ hx ↦
    hball₂ (Metric.ball_subset_ball (min_le_right δ₁ δ₂) ((Real.ball_eq_Ioo xStar δ).symm ▸ hx))
  let gTilde : ℝ → ℝ := fun x ↦ (a * f x + b) / (c * f x + d)
  let qTilde : Fin n → ℝ → ℝ := fun j x ↦ (c * f x + d) * p j x
  have hrel_tilde : IsCanonicalRelOn I₁ f gTilde p qTilde a b c d :=
    isCanonicalRelOn_iff.mpr ⟨hden_I₁, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  have hgTilde_cont : ContinuousOn gTilde I₁ :=
    ((continuousOn_const.mul (hfc.mono hI₁_sub_I)).add continuousOn_const).div
      ((continuousOn_const.mul (hfc.mono hI₁_sub_I)).add continuousOn_const)
      fun x hx ↦ (hden_I₁ x hx).ne'
  have hglob_tilde := globallyEqualOn_of_isCanonicalRelOn hn1 hI₁ (hfm.mono hI₁_sub_I)
    (hp.mono hI₁_sub_I) habcd hrel_tilde
  have hmean_eq_I₁ : ∀ v ∈ boxSet n I₁,
      bajraktarevicMean I₁ g q v = bajraktarevicMean I₁ f p v ∧
      bajraktarevicMean I₁ gTilde qTilde v = bajraktarevicMean I₁ f p v := fun v hv ↦
    ⟨(bajraktarevicMean_subinterval_eq hn1 hI hI₁ hI₁_sub_I hgm hq hv).trans
        ((heq (hbox_I₁_U hv)).symm.trans
          (bajraktarevicMean_subinterval_eq hn1 hI hI₁ hI₁_sub_I hfm hp hv).symm),
      (globallyEqualOn_iff.mp hglob_tilde hv).symm⟩
  let J : Set ℝ := Set.Ioo (min m₀ xStar) (max m₀ xStar) ∩ I₁
  have hJ_ne : J.Nonempty :=
    (mem_closure_iff.mp hxStar_cl_seg I₁ isOpen_Ioo hxStar_I₁).imp fun _ hx ↦ ⟨hx.2, hx.1⟩
  have hJ_seg : ∀ u ∈ J, u ≠ xStar ∧ Set.Ioo (min u xStar) (max u xStar) ⊆ J := fun u ⟨hus, hu1⟩ ↦
    ⟨((Ioo_min_max_props hm₀_ne).2 u hus).1, fun _ hw ↦
      ⟨((Ioo_min_max_props hm₀_ne).2 u hus).2.1 hw, hI₁.ordConnected.out
        (by rcases min_choice u xStar with h | h <;> simp [h, hu1, hxStar_I₁])
        (by rcases max_choice u xStar with h | h <;> simp [h, hu1, hxStar_I₁]) ⟨hw.1.le, hw.2.le⟩⟩⟩
  have hper_coord : ∀ i : Fin n, ∀ᶠ x in 𝓝 xStar, g x = gTilde x ∧ q i x = qTilde i x :=
    eventually_eq_tilde_coord hn hI₁ hxStar_I₁ (hfc.mono hI₁_sub_I) (hfm.mono hI₁_sub_I)
      (hp.mono hI₁_sub_I) (fun i ↦ (hpc i).mono hI₁_sub_I) (hgc.mono hI₁_sub_I)
      (hgm.mono hI₁_sub_I) (hq.mono hI₁_sub_I) hgTilde_cont
      (hrel_tilde.isStrictMonoOn (hfm.mono hI₁_sub_I) habcd)
      (hrel_tilde.isPosWeightOn (hp.mono hI₁_sub_I)) hrelM
      (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) hmean_eq_I₁ (isOpen_Ioo.inter isOpen_Ioo) hJ_ne
      (Set.inter_subset_left.trans hseg) Set.inter_subset_right hJ_seg
  have hev_all : ∀ᶠ x in 𝓝 xStar, x ∈ I₁ ∧ g x = gTilde x ∧ ∀ i : Fin n, q i x = qTilde i x := by
    filter_upwards [isOpen_Ioo.mem_nhds hxStar_I₁, hper_coord i₀,
      Filter.eventually_all.mpr fun i ↦ (hper_coord i).mono fun _ h ↦ h.2] with x hxI₁ hg₀ hq_all
    exact ⟨hxI₁, hg₀.1, hq_all⟩
  obtain ⟨η, hη, hη_ball⟩ := Metric.mem_nhds_iff.mp hev_all
  have hη_Ioo : ∀ x ∈ Set.Ioo (xStar - η) (xStar + η),
      x ∈ I₁ ∧ g x = gTilde x ∧ ∀ i : Fin n, q i x = qTilde i x :=
    fun _ hx ↦ hη_ball ((Real.ball_eq_Ioo xStar η).symm ▸ hx)
  exact ⟨η, hη, fun x hx ↦ hI₁_sub_I (hη_Ioo x hx).1, isCanonicalRelOn_iff.mpr
    ⟨fun x hx ↦ hden_I₁ x (hη_Ioo x hx).1, fun x hx ↦ (hη_Ioo x hx).2.1,
      fun i x hx ↦ (hη_Ioo x hx).2.2 i⟩⟩
/-- Local-to-global subinterval extension for the canonical relation: if `bajraktarevicMean I f p`
and `bajraktarevicMean I g q` are locally equal on `I^n` (`2 ≤ n`), `f`, `g`, and every `p i` are
continuous on `I` with `f` and `g` strictly monotone on `I`, and `IsCanonicalRelOn` holds with
`a * d ≠ b * c` on a nonempty open subinterval `I₀ ⊆ I`, then `IsCanonicalRelOn` holds on all of
`I`. -/
theorem isCanonicalRelOn_of_subinterval {n : ℕ} (hn : 2 ≤ n) {I I₀ : Set ℝ} {f g : ℝ → ℝ}
    {p q : Fin n → ℝ → ℝ} {a b c d : ℝ} (hI : Real.IsOpenInterval I) (hfc : ContinuousOn f I)
    (hfm : IsStrictMonoOn I f) (hgc : ContinuousOn g I) (hgm : IsStrictMonoOn I g)
    (hp : IsPosWeightOn I p) (hpc : ∀ i, ContinuousOn (p i) I) (hq : IsPosWeightOn I q)
    (hloc : LocallyEqualOn I (bajraktarevicMean I f p) (bajraktarevicMean I g q))
    (habcd : a * d ≠ b * c) (hI₀ : Real.IsOpenInterval I₀) (hsub : I₀ ⊆ I)
    (hrel₀ : IsCanonicalRelOn I₀ f g p q a b c d) : IsCanonicalRelOn I f g p q a b c d := by
  have hqc : ∀ i, ContinuousOn (q i) I := fun i ↦
    (continuousOn_weight_iff_of_locallyEqualOn hn hI hfc hfm hgc hgm hp hq hloc i).mp (hpc i)
  let 𝒮 : Set (Set ℝ) :=
    {K : Set ℝ | Real.IsOpenInterval K ∧ I₀ ⊆ K ∧ K ⊆ I ∧ IsCanonicalRelOn K f g p q a b c d}
  let M : Set ℝ := ⋃₀ 𝒮
  have hI₀_sub_M : I₀ ⊆ M := Set.subset_sUnion_of_mem ⟨hI₀, Subset.rfl, hsub, hrel₀⟩
  have hM_sub_I : M ⊆ I := Set.sUnion_subset fun _ hK ↦ hK.2.2.1; obtain ⟨w₀, hw₀⟩ := hI₀.nonempty
  have hM_ord : M.OrdConnected := ⟨fun _ ⟨K₁, hK₁, hxK₁⟩ _ ⟨K₂, hK₂, hyK₂⟩ z hz ↦
    (le_total z w₀).elim
      (fun hzw ↦ ⟨K₁, hK₁, hK₁.1.ordConnected.out hxK₁ (hK₁.2.1 hw₀) ⟨hz.1, hzw⟩⟩)
      (fun hwz ↦ ⟨K₂, hK₂, hK₂.1.ordConnected.out (hK₂.2.1 hw₀) hyK₂ ⟨hwz, hz.2⟩⟩)⟩
  have hM : Real.IsOpenInterval M := Real.isOpenInterval_iff.mpr
    ⟨⟨w₀, hI₀_sub_M hw₀⟩, isOpen_sUnion fun _ hK ↦ hK.1.isOpen, hM_ord⟩
  have hrelM : IsCanonicalRelOn M f g p q a b c d := isCanonicalRelOn_iff.mpr
    ⟨fun x ⟨_, hK, hxK⟩ ↦ (isCanonicalRelOn_iff.mp hK.2.2.2).1 x hxK,
      fun x ⟨_, hK, hxK⟩ ↦ (isCanonicalRelOn_iff.mp hK.2.2.2).2.1 x hxK,
      fun i x ⟨_, hK, hxK⟩ ↦ (isCanonicalRelOn_iff.mp hK.2.2.2).2.2 i x hxK⟩
  suffices hM_eq : M = I by rwa [← hM_eq]
  by_contra hne
  obtain ⟨w, hwI, hwM⟩ := Set.not_subset.mp fun hIM ↦ hne (Subset.antisymm hM_sub_I hIM)
  have hm₀M : w₀ ∈ M := hI₀_sub_M hw₀
  have hpush : ∀ xStar ∈ I, xStar ∉ M → w₀ ≠ xStar →
      Set.Ioo (min w₀ xStar) (max w₀ xStar) ⊆ M → False := by
    intro xStar hxStarI hxStarM hm₀_ne hseg
    obtain ⟨η, hη, hIη_sub, hrel_η⟩ := extend_canonicalRelOn_at_boundary hn hI hfc hfm hgc hgm
      hp hpc hq hqc hloc habcd hM_sub_I hrelM hxStarI hm₀_ne hseg
    let Iη : Set ℝ := Set.Ioo (xStar - η) (xStar + η)
    have hIη : Real.IsOpenInterval Iη := Real.isOpenInterval_Ioo (by linarith)
    have hxStar_Iη : xStar ∈ Iη := ⟨by linarith, by linarith⟩
    have hinter_ne : (M ∩ Iη).Nonempty := (mem_closure_iff.mp
      (closure_mono hseg (mem_closure_Ioo_min_max hm₀_ne)) Iη isOpen_Ioo hxStar_Iη).imp
      fun _ hx ↦ ⟨hx.2, hx.1⟩
    have hK_open : Real.IsOpenInterval (M ∪ Iη) := Real.isOpenInterval_iff.mpr
      ⟨⟨w₀, Or.inl hm₀M⟩, hM.isOpen.union hIη.isOpen,
        ordConnected_union_of_nonempty_inter hM.ordConnected hIη.ordConnected hinter_ne⟩
    have hrelK : IsCanonicalRelOn (M ∪ Iη) f g p q a b c d := isCanonicalRelOn_iff.mpr
      ⟨fun x hx ↦ hx.elim ((isCanonicalRelOn_iff.mp hrelM).1 x)
          ((isCanonicalRelOn_iff.mp hrel_η).1 x),
        fun x hx ↦ hx.elim ((isCanonicalRelOn_iff.mp hrelM).2.1 x)
          ((isCanonicalRelOn_iff.mp hrel_η).2.1 x),
        fun i x hx ↦ hx.elim ((isCanonicalRelOn_iff.mp hrelM).2.2 i x)
          ((isCanonicalRelOn_iff.mp hrel_η).2.2 i x)⟩
    exact hxStarM (Set.subset_sUnion_of_mem (S := 𝒮) ⟨hK_open,
      hI₀_sub_M.trans Set.subset_union_left, Set.union_subset hM_sub_I hIη_sub, hrelK⟩
      (Or.inr hxStar_Iη))
  rcases lt_or_gt_of_ne (fun h : w₀ = w ↦ hwM (h ▸ hm₀M)) with hlt | hgt
  · have hup : ∀ m ∈ M, m ≤ w := fun m hm ↦ by
      by_contra! hwm; exact hwM (hM.ordConnected.out hm₀M hm ⟨hlt.le, hwm.le⟩)
    have hbdd : BddAbove M := ⟨w, hup⟩; let xStar : ℝ := sSup M
    have hm₀_le : w₀ ≤ xStar := le_csSup hbdd hm₀M
    have hxStarM : xStar ∉ M := fun hxM ↦ by
      obtain ⟨_, b, hxb, hbM⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hM.isOpen.mem_nhds hxM)
      linarith [le_csSup hbdd (hbM (show (xStar + b) / 2 ∈ _ from
        ⟨by linarith [hxb.1, hxb.2], by linarith [hxb.2]⟩)), hxb.2]
    have hm₀_ne : w₀ ≠ xStar := fun heq ↦ hxStarM (heq ▸ hm₀M)
    refine hpush xStar (hI.ordConnected.out (hM_sub_I hm₀M) hwI ⟨hm₀_le, csSup_le ⟨w₀, hm₀M⟩ hup⟩)
      hxStarM hm₀_ne ?_
    rw [min_eq_left (hm₀_le.lt_of_ne hm₀_ne).le, max_eq_right (hm₀_le.lt_of_ne hm₀_ne).le]
    intro u ⟨hu1, hu2⟩; obtain ⟨m, hmM, hum⟩ := (lt_csSup_iff hbdd ⟨w₀, hm₀M⟩).mp hu2
    exact hM.ordConnected.out hm₀M hmM ⟨hu1.le, hum.le⟩
  · have hlow : ∀ m ∈ M, w ≤ m := fun m hm ↦ by
      by_contra! hmw; exact hwM (hM.ordConnected.out hm hm₀M ⟨hmw.le, hgt.le⟩)
    have hbdd : BddBelow M := ⟨w, hlow⟩; let xStar : ℝ := sInf M
    have hxStar_le : xStar ≤ w₀ := csInf_le hbdd hm₀M
    have hxStarM : xStar ∉ M := fun hxM ↦ by
      obtain ⟨a, _, hax, haM⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hM.isOpen.mem_nhds hxM)
      linarith [csInf_le hbdd (haM (show (a + xStar) / 2 ∈ _ from
        ⟨by linarith [hax.1], by linarith [hax.1, hax.2]⟩)), hax.1]
    have hm₀_ne : w₀ ≠ xStar := fun heq ↦ hxStarM (heq ▸ hm₀M)
    refine hpush xStar (hI.ordConnected.out hwI (hM_sub_I hm₀M) ⟨le_csInf ⟨w₀, hm₀M⟩ hlow,
      hxStar_le⟩) hxStarM hm₀_ne ?_
    rw [min_eq_right (hxStar_le.lt_of_ne hm₀_ne.symm).le,
      max_eq_left (hxStar_le.lt_of_ne hm₀_ne.symm).le]
    intro u ⟨hu1, hu2⟩; obtain ⟨m, hmM, hmu⟩ := (csInf_lt_iff hbdd ⟨w₀, hm₀M⟩).mp hu1
    exact hM.ordConnected.out hmM hm₀M ⟨hmu.le, hu2.le⟩

/-! ### 4. Variable Reduction for Descendant and Coalesced Bajraktarević Means -/

private noncomputable def embedVec {n k : ℕ} (ι : Fin k → Fin n) (y : Fin k → ℝ) (t : ℝ)
    (j : Fin n) : ℝ := by classical exact if h : ∃ α, ι α = j then y h.choose else t
private lemma embedVec_apply_of_injective {n k : ℕ} {ι : Fin k → Fin n}
    (hι : Function.Injective ι) (y : Fin k → ℝ) (t : ℝ) (α : Fin k) :
    embedVec ι y t (ι α) = y α := by
  classical
  have hex : ∃ β, ι β = ι α := ⟨α, rfl⟩
  simp only [embedVec, hex, ↓reduceDIte]; exact congrArg y (hι hex.choose_spec)
private lemma embedVec_apply_of_forall_ne {n k : ℕ} {ι : Fin k → Fin n}
    (y : Fin k → ℝ) (t : ℝ) {j : Fin n} (hj : ∀ α, ι α ≠ j) : embedVec ι y t j = t := by
  classical
  have hnot : ¬ ∃ α, ι α = j := fun ⟨α, hα⟩ ↦ hj α hα; simp only [embedVec, hnot, ↓reduceDIte]
private lemma embedVec_mem_boxSet {n k : ℕ} {J : Set ℝ} (ι : Fin k → Fin n) {y : Fin k → ℝ}
    (hy : y ∈ boxSet k J) {t : ℝ} (ht : t ∈ J) : embedVec ι y t ∈ boxSet n J := by
  classical
  refine mem_boxSet.mpr fun j ↦ ?_
  by_cases h : ∃ α, ι α = j <;> simp only [embedVec, h, ↓reduceDIte]
  exacts [mem_boxSet.mp hy h.choose, ht]
private lemma embedVec_mem_boxSet_of_mem_Icc {n k : ℕ} (hk : 1 ≤ k) {J : Set ℝ}
    (hJ : Real.IsOpenInterval J) (ι : Fin k → Fin n) {y : Fin k → ℝ} (hy : y ∈ boxSet k J)
    {t : ℝ} (ht : t ∈ Set.Icc (Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ y)
      (Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ y)) :
    embedVec ι y t ∈ boxSet n J := by
  let hne_k : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  obtain ⟨α₁, _, hmin⟩ := Finset.exists_mem_eq_inf' hne_k y
  obtain ⟨α₂, _, hmax⟩ := Finset.exists_mem_eq_sup' hne_k y
  exact embedVec_mem_boxSet ι hy
    (hJ.ordConnected.out (hmin ▸ mem_boxSet.mp hy α₁) (hmax ▸ mem_boxSet.mp hy α₂) ht)
private lemma sum_embedVec_mul_sub {n k : ℕ} {ι : Fin k → Fin n} (hι : Function.Injective ι)
    (f : ℝ → ℝ) (p : Fin n → ℝ → ℝ) (y : Fin k → ℝ) (t : ℝ) :
    ∑ j, p j (embedVec ι y t j) * (f t - f (embedVec ι y t j)) =
      ∑ α, p (ι α) (y α) * (f t - f (y α)) := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image ι))]
  · rw [Finset.sum_image fun _ _ _ _ hab ↦ hι hab]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [embedVec_apply_of_injective hι]
  · intro j _ hjs
    have hj : ∀ α, ι α ≠ j := fun α hα ↦ hjs (Finset.mem_image.mpr ⟨α, Finset.mem_univ α, hα⟩)
    rw [embedVec_apply_of_forall_ne y t hj, sub_self, mul_zero]
private lemma continuousAt_sum_mul_sub {n : ℕ} {f : ℝ → ℝ} (p : Fin n → ℝ → ℝ) (x : Fin n → ℝ)
    {t : ℝ} (htf : ContinuousAt f t) :
    ContinuousAt (fun z ↦ ∑ j, p j (x j) * (f z - f (x j))) t := by
  have heq : (fun z ↦ ∑ j, p j (x j) * (f z - f (x j))) =
      fun z ↦ (∑ j, p j (x j)) * f z - ∑ j, p j (x j) * f (x j) := by
    ext z; simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [heq]; exact (continuousAt_const.mul htf).sub continuousAt_const
private lemma bajraktarevicMean_lt_of_sum_pos_continuousAt {n : ℕ} (hn : 1 ≤ n) {I : Set ℝ}
    {f : ℝ → ℝ} {p : Fin n → ℝ → ℝ} (hI : Real.IsOpenInterval I) (hfm : StrictMonoOn f I)
    (hp : IsPosWeightOn I p) {x : Fin n → ℝ} (hxI : x ∈ boxSet n I) {t : ℝ} (htI : t ∈ I)
    (htf : ContinuousAt f t) (hpos : 0 < ∑ j, p j (x j) * (f t - f (x j))) :
    bajraktarevicMean I f p x < t := by
  by_contra! ht_le
  obtain ⟨a, _, hat, ha⟩ := mem_nhds_iff_exists_Ioo_subset.mp (Filter.eventually_and.mpr
    ⟨hI.isOpen.mem_nhds htI, (continuousAt_sum_mul_sub p x htf).eventually (Ioi_mem_nhds hpos)⟩)
  obtain ⟨hzI, hz_pos⟩ := ha (show (a + t) / 2 ∈ Set.Ioo a _ from
    ⟨by linarith [hat.1], by linarith [hat.1, hat.2]⟩)
  exact lt_asymm hz_pos (((eq_bajraktarevicMean_iff_of_strictMonoOn hn hI hfm hp hxI).mp rfl).1
    ((a + t) / 2) hzI ((show (a + t) / 2 < t by linarith [hat.1]).trans_le ht_le))
private lemma lt_bajraktarevicMean_of_sum_neg_continuousAt {n : ℕ} (hn : 1 ≤ n) {I : Set ℝ}
    {g : ℝ → ℝ} {q : Fin n → ℝ → ℝ} (hI : Real.IsOpenInterval I) (hgm : StrictMonoOn g I)
    (hq : IsPosWeightOn I q) {x : Fin n → ℝ} (hxI : x ∈ boxSet n I) {t : ℝ} (htI : t ∈ I)
    (htg : ContinuousAt g t) (hneg : ∑ j, q j (x j) * (g t - g (x j)) < 0) :
    t < bajraktarevicMean I g q x := by
  by_contra! hAg_le
  obtain ⟨_, b, htb, hb⟩ := mem_nhds_iff_exists_Ioo_subset.mp (Filter.eventually_and.mpr
    ⟨hI.isOpen.mem_nhds htI, (continuousAt_sum_mul_sub q x htg).eventually (Iio_mem_nhds hneg)⟩)
  obtain ⟨hzI, hz_neg⟩ := hb (show (t + b) / 2 ∈ Set.Ioo _ b from
    ⟨by linarith [htb.1, htb.2], by linarith [htb.2]⟩)
  exact lt_asymm (((eq_bajraktarevicMean_iff_of_strictMonoOn hn hI hgm hq hxI).mp rfl).2
    ((t + b) / 2) hzI (hAg_le.trans_lt (show t < (t + b) / 2 by linarith [htb.2]))) hz_neg
private lemma lt_descendant_contradiction {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) {I : Set ℝ}
    {f g : ℝ → ℝ} {p q : Fin n → ℝ → ℝ} (hI : Real.IsOpenInterval I)
    (hfm : StrictMonoOn f I) (hgm : StrictMonoOn g I)
    (hp : IsPosWeightOn I p) (hq : IsPosWeightOn I q)
    {ι : Fin k → Fin n} (hι : Function.Injective ι) {y : Fin k → ℝ} (hy : y ∈ boxSet k I)
    (h_eq_embed : ∀ t ∈ Set.Icc (Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ y)
        (Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ y),
      bajraktarevicMean I f p (embedVec ι y t) = bajraktarevicMean I g q (embedVec ι y t))
    (hlt : bajraktarevicMean I f (p ∘ ι) y < bajraktarevicMean I g (q ∘ ι) y) : False := by
  have hp_d : IsPosWeightOn I (p ∘ ι) := isPosWeightOn_iff.mpr fun α z hz ↦ hp (ι α) z hz
  have hq_d : IsPosWeightOn I (q ∘ ι) := isPosWeightOn_iff.mpr fun α z hz ↦ hq (ι α) z hz
  let a : ℝ := bajraktarevicMean I f (p ∘ ι) y; let b : ℝ := bajraktarevicMean I g (q ∘ ι) y
  have haI : a ∈ I := bajraktarevicMean_mem hk hI (Or.inl hfm) hp_d hy
  have hbI : b ∈ I := bajraktarevicMean_mem hk hI (Or.inl hgm) hq_d hy
  obtain ⟨hinf_a, _⟩ := inf_le_bajraktarevicMean_and_le_sup hk hI (Or.inl hfm) hp_d hy
  obtain ⟨_, hb_sup⟩ := inf_le_bajraktarevicMean_and_le_sup hk hI (Or.inl hgm) hq_d hy
  have hD_count := hfm.monotoneOn.countable_not_continuousWithinAt.union
    hgm.monotoneOn.countable_not_continuousWithinAt
  have hIoo_uncount : ¬ (Set.Ioo a b).Countable := by
    rw [Cardinal.Real.Ioo_countable_iff, not_le]; exact hlt
  obtain ⟨t, ht_ab, ht_cont⟩ := Set.not_subset.mp fun hsub ↦ hIoo_uncount (hD_count.mono hsub)
  have htI : t ∈ I := hI.ordConnected.out haI hbI ⟨ht_ab.1.le, ht_ab.2.le⟩
  have htf_cont : ContinuousAt f t :=
    (show ContinuousWithinAt f I t by by_contra hnc; exact ht_cont (Or.inl ⟨htI, hnc⟩)).continuousAt
      (hI.isOpen.mem_nhds htI)
  have htg_cont : ContinuousAt g t :=
    (show ContinuousWithinAt g I t by by_contra hnc; exact ht_cont (Or.inr ⟨htI, hnc⟩)).continuousAt
      (hI.isOpen.mem_nhds htI)
  have hxI : embedVec ι y t ∈ boxSet n I := embedVec_mem_boxSet ι hy htI
  have hAf_lt_t : bajraktarevicMean I f p (embedVec ι y t) < t :=
    bajraktarevicMean_lt_of_sum_pos_continuousAt hn hI hfm hp hxI htI htf_cont <| by
      rw [sum_embedVec_mul_sub hι]
      exact ((eq_bajraktarevicMean_iff_of_strictMonoOn hk hI hfm hp_d hy).mp rfl).2 t htI ht_ab.1
  have ht_lt_Ag : t < bajraktarevicMean I g q (embedVec ι y t) :=
    lt_bajraktarevicMean_of_sum_neg_continuousAt hn hI hgm hq hxI htI htg_cont <| by
      rw [sum_embedVec_mul_sub hι]
      exact ((eq_bajraktarevicMean_iff_of_strictMonoOn hk hI hgm hq_d hy).mp rfl).1 t htI ht_ab.2
  exact (hAf_lt_t.trans ht_lt_Ag).ne
    (h_eq_embed t ⟨hinf_a.trans ht_ab.1.le, ht_ab.2.le.trans hb_sup⟩)
private lemma exists_strictMonoOn_eqOn_bajraktarevicMean {I : Set ℝ} {f : ℝ → ℝ}
    (hI : Real.IsOpenInterval I) (hf : IsStrictMonoOn I f) :
    ∃ f₁ : ℝ → ℝ, StrictMonoOn f₁ I ∧ ∀ {m : ℕ} (r : Fin m → ℝ → ℝ) {z : Fin m → ℝ},
      z ∈ boxSet m I → bajraktarevicMean I f₁ r z = bajraktarevicMean I f r z :=
  hf.elim (fun hm ↦ ⟨f, hm, fun _ _ _ ↦ rfl⟩)
    (fun ha ↦ ⟨-f, ha.neg, fun _ _ hz ↦ bajraktarevicMean_neg_gen hI hf hz⟩)
private lemma eq_descendant_of_forall_t_mem {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) {I : Set ℝ}
    {f g : ℝ → ℝ} {p q : Fin n → ℝ → ℝ} (hI : Real.IsOpenInterval I) (hf : IsStrictMonoOn I f)
    (hg : IsStrictMonoOn I g) (hp : IsPosWeightOn I p) (hq : IsPosWeightOn I q)
    {ι : Fin k → Fin n} (hι : Function.Injective ι) {y : Fin k → ℝ} (hy : y ∈ boxSet k I)
    (h_eq_embed : ∀ t ∈ Set.Icc (Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ y)
        (Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ y),
      bajraktarevicMean I f p (embedVec ι y t) = bajraktarevicMean I g q (embedVec ι y t)) :
    bajraktarevicMean I f (p ∘ ι) y = bajraktarevicMean I g (q ∘ ι) y := by
  obtain ⟨f₁, hfm₁, hAf₁⟩ := exists_strictMonoOn_eqOn_bajraktarevicMean hI hf
  obtain ⟨g₁, hgm₁, hAg₁⟩ := exists_strictMonoOn_eqOn_bajraktarevicMean hI hg
  have hemb₁ : ∀ t ∈ Set.Icc (Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ y)
        (Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ y),
      bajraktarevicMean I f₁ p (embedVec ι y t) = bajraktarevicMean I g₁ q (embedVec ι y t) := by
    intro t ht; have hxI := embedVec_mem_boxSet_of_mem_Icc hk hI ι hy ht
    rw [hAf₁ p hxI, hAg₁ q hxI]; exact h_eq_embed t ht
  rw [← hAf₁ (p ∘ ι) hy, ← hAg₁ (q ∘ ι) hy]; by_contra hne
  exact (lt_or_gt_of_ne hne).elim
    (lt_descendant_contradiction hn hk hI hfm₁ hgm₁ hp hq hι hy hemb₁)
    (lt_descendant_contradiction hn hk hI hgm₁ hfm₁ hq hp hι hy fun t ht ↦ (hemb₁ t ht).symm)
/-- Variable reduction along any injective index map `ι : Fin k → Fin n` (`1 ≤ n`, `1 ≤ k`):
local equality of `bajraktarevicMean I f p` and `bajraktarevicMean I g q` on `I^n` implies local
equality of the `k`-variable descendant means `bajraktarevicMean I f (p ∘ ι)` and
`bajraktarevicMean I g (q ∘ ι)` on `I^k`. -/
theorem locallyEqualOn_descendant_of_injective {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) {I : Set ℝ}
    {f g : ℝ → ℝ} {p q : Fin n → ℝ → ℝ} (hI : Real.IsOpenInterval I) (hf : IsStrictMonoOn I f)
    (hg : IsStrictMonoOn I g) (hp : IsPosWeightOn I p) (hq : IsPosWeightOn I q)
    (hloc : LocallyEqualOn I (bajraktarevicMean I f p) (bajraktarevicMean I g q))
    {ι : Fin k → Fin n} (hι : Function.Injective ι) :
    LocallyEqualOn I (bajraktarevicMean I f (p ∘ ι)) (bajraktarevicMean I g (q ∘ ι)) := by
  obtain ⟨U, hUo, hUb, hd, heq⟩ := locallyEqualOn_iff.mp hloc
  let W : Set (Fin k → ℝ) :=
    ⋃ (J : Set ℝ) (_ : Real.IsOpenInterval J ∧ boxSet n J ⊆ U), boxSet k J
  have hJI : ∀ J : Set ℝ, boxSet n J ⊆ U → J ⊆ I := fun J hJU z hz ↦ by
    simpa only [diagVec_apply] using mem_boxSet.mp (hUb (hJU (diagVec_mem_boxSet hz))) ⟨0, hn⟩
  have hWo : IsOpen W := isOpen_iUnion fun J ↦
    isOpen_iUnion fun (hJ : Real.IsOpenInterval J ∧ boxSet n J ⊆ U) ↦ isOpen_boxSet hJ.1.isOpen
  refine locallyEqualOn_iff.mpr ⟨W, hWo, ?_, ?_, ?_⟩
  · rintro y hyW; obtain ⟨J, ⟨_, hJU⟩, hyJ⟩ := Set.mem_iUnion₂.mp hyW
    exact mem_boxSet.mpr fun α ↦ hJI J hJU (mem_boxSet.mp hyJ α)
  · rintro _ ⟨u, huI, rfl⟩
    obtain ⟨r, hr, _, hbox_r⟩ := exists_ball_boxSet_subset hn hUo hUb hd huI
    exact Set.mem_iUnion₂.mpr ⟨Set.Ioo (u - r) (u + r),
      ⟨Real.isOpenInterval_Ioo (by linarith), hbox_r⟩,
      diagVec_mem_boxSet ⟨by linarith, by linarith⟩⟩
  · intro y hyW; obtain ⟨J, ⟨hJ, hJU⟩, hyJ⟩ := Set.mem_iUnion₂.mp hyW
    exact eq_descendant_of_forall_t_mem hn hk hI hf hg hp hq hι
      (mem_boxSet.mpr fun α ↦ hJI J hJU (mem_boxSet.mp hyJ α))
      fun t ht ↦ heq (hJU (embedVec_mem_boxSet_of_mem_Icc hk hJ ι hyJ ht))
/-- Global variable reduction along any injective index map `ι : Fin k → Fin n` (`1 ≤ n`, `1 ≤ k`):
global equality of `bajraktarevicMean I f p` and `bajraktarevicMean I g q` on `I^n` implies global
equality of `bajraktarevicMean I f (p ∘ ι)` and `bajraktarevicMean I g (q ∘ ι)` on `I^k`. -/
theorem globallyEqualOn_descendant_of_injective {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) {I : Set ℝ}
    {f g : ℝ → ℝ} {p q : Fin n → ℝ → ℝ} (hI : Real.IsOpenInterval I) (hf : IsStrictMonoOn I f)
    (hg : IsStrictMonoOn I g) (hp : IsPosWeightOn I p) (hq : IsPosWeightOn I q)
    (hglob : GloballyEqualOn I (bajraktarevicMean I f p) (bajraktarevicMean I g q))
    {ι : Fin k → Fin n} (hι : Function.Injective ι) :
    GloballyEqualOn I (bajraktarevicMean I f (p ∘ ι)) (bajraktarevicMean I g (q ∘ ι)) :=
  globallyEqualOn_iff.mpr fun _ hy ↦ eq_descendant_of_forall_t_mem hn hk hI hf hg hp hq hι hy
    fun _ ht ↦ globallyEqualOn_iff.mp hglob (embedVec_mem_boxSet_of_mem_Icc hk hI ι hy ht)
/-- Local equality of $n$-variable generalized Bajraktarević means implies local equality of their
$k$-variable descendant means along any strictly increasing index map `ι : Fin k → Fin n`. -/
theorem locallyEqualOn_descendant {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) {I : Set ℝ}
    {f g : ℝ → ℝ} {p q : Fin n → ℝ → ℝ} (hI : Real.IsOpenInterval I) (hf : IsStrictMonoOn I f)
    (hg : IsStrictMonoOn I g) (hp : IsPosWeightOn I p) (hq : IsPosWeightOn I q)
    (hloc : LocallyEqualOn I (bajraktarevicMean I f p) (bajraktarevicMean I g q))
    {ι : Fin k → Fin n} (hι : StrictMono ι) :
    LocallyEqualOn I (bajraktarevicMean I f (p ∘ ι)) (bajraktarevicMean I g (q ∘ ι)) :=
  locallyEqualOn_descendant_of_injective hn hk hI hf hg hp hq hloc hι.injective
/-- Global equality of $n$-variable generalized Bajraktarević means implies global equality of
their $k$-variable descendant means along any strictly increasing index map `ι : Fin k → Fin n`. -/
theorem globallyEqualOn_descendant {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) {I : Set ℝ}
    {f g : ℝ → ℝ} {p q : Fin n → ℝ → ℝ} (hI : Real.IsOpenInterval I) (hf : IsStrictMonoOn I f)
    (hg : IsStrictMonoOn I g) (hp : IsPosWeightOn I p) (hq : IsPosWeightOn I q)
    (hglob : GloballyEqualOn I (bajraktarevicMean I f p) (bajraktarevicMean I g q))
    {ι : Fin k → Fin n} (hι : StrictMono ι) :
    GloballyEqualOn I (bajraktarevicMean I f (p ∘ ι)) (bajraktarevicMean I g (q ∘ ι)) :=
  globallyEqualOn_descendant_of_injective hn hk hI hf hg hp hq hglob hι.injective
private lemma comp_pair_eq {n : ℕ} (p : Fin n → ℝ → ℝ) (i j : Fin n) :
    p ∘ ![i, j] = ![p i, p j] := by ext α _; fin_cases α <;> rfl
/-- Two-variable descendant reduction (`i < j`, local form): local equality on `I^n` (`2 ≤ n`)
implies local equality of the two-variable means with weights `![p i, p j]` and `![q i, q j]`. -/
theorem locallyEqualOn_pair_of_lt {n : ℕ} (hn : 2 ≤ n) {I : Set ℝ} {f g : ℝ → ℝ}
    {p q : Fin n → ℝ → ℝ} (hI : Real.IsOpenInterval I) (hf : IsStrictMonoOn I f)
    (hg : IsStrictMonoOn I g) (hp : IsPosWeightOn I p) (hq : IsPosWeightOn I q)
    (hloc : LocallyEqualOn I (bajraktarevicMean I f p) (bajraktarevicMean I g q))
    {i j : Fin n} (hij : i < j) :
    LocallyEqualOn I (bajraktarevicMean I f ![p i, p j]) (bajraktarevicMean I g ![q i, q j]) := by
  rw [← comp_pair_eq p i j, ← comp_pair_eq q i j]
  exact locallyEqualOn_descendant (Nat.one_le_of_lt hn) (by decide) hI hf hg hp hq hloc
    fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all
/-- Two-variable descendant reduction (`i < j`, global form): global equality on `I^n` (`2 ≤ n`)
implies global equality of the two-variable means with weights `![p i, p j]` and `![q i, q j]`. -/
theorem globallyEqualOn_pair_of_lt {n : ℕ} (hn : 2 ≤ n) {I : Set ℝ} {f g : ℝ → ℝ}
    {p q : Fin n → ℝ → ℝ} (hI : Real.IsOpenInterval I) (hf : IsStrictMonoOn I f)
    (hg : IsStrictMonoOn I g) (hp : IsPosWeightOn I p) (hq : IsPosWeightOn I q)
    (hglob : GloballyEqualOn I (bajraktarevicMean I f p) (bajraktarevicMean I g q))
    {i j : Fin n} (hij : i < j) :
    GloballyEqualOn I (bajraktarevicMean I f ![p i, p j]) (bajraktarevicMean I g ![q i, q j]) := by
  rw [← comp_pair_eq p i j, ← comp_pair_eq q i j]
  exact globallyEqualOn_descendant (Nat.one_le_of_lt hn) (by decide) hI hf hg hp hq hglob
    fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all
/-- Two-variable descendant reduction for distinct indices `i ≠ j` (local form). -/
theorem locallyEqualOn_pair_of_ne {n : ℕ} {I : Set ℝ} {f g : ℝ → ℝ} {p q : Fin n → ℝ → ℝ}
    (hI : Real.IsOpenInterval I) (hf : IsStrictMonoOn I f) (hg : IsStrictMonoOn I g)
    (hp : IsPosWeightOn I p) (hq : IsPosWeightOn I q)
    (hloc : LocallyEqualOn I (bajraktarevicMean I f p) (bajraktarevicMean I g q))
    {i j : Fin n} (hij : i ≠ j) :
    LocallyEqualOn I (bajraktarevicMean I f ![p i, p j]) (bajraktarevicMean I g ![q i, q j]) := by
  rw [← comp_pair_eq p i j, ← comp_pair_eq q i j]
  exact locallyEqualOn_descendant_of_injective (Nat.succ_le_of_lt i.pos) (by decide)
    hI hf hg hp hq hloc fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all
/-- Two-variable descendant reduction for distinct indices `i ≠ j` (global form). -/
theorem globallyEqualOn_pair_of_ne {n : ℕ} {I : Set ℝ} {f g : ℝ → ℝ} {p q : Fin n → ℝ → ℝ}
    (hI : Real.IsOpenInterval I) (hf : IsStrictMonoOn I f) (hg : IsStrictMonoOn I g)
    (hp : IsPosWeightOn I p) (hq : IsPosWeightOn I q)
    (hglob : GloballyEqualOn I (bajraktarevicMean I f p) (bajraktarevicMean I g q))
    {i j : Fin n} (hij : i ≠ j) :
    GloballyEqualOn I (bajraktarevicMean I f ![p i, p j]) (bajraktarevicMean I g ![q i, q j]) := by
  rw [← comp_pair_eq p i j, ← comp_pair_eq q i j]
  exact globallyEqualOn_descendant_of_injective (Nat.succ_le_of_lt i.pos) (by decide)
    hI hf hg hp hq hglob fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all
/-- Coalescing identity: evaluating `bajraktarevicMean I f ![p 0, p 1 + p 2]` at `u` equals
evaluating `bajraktarevicMean I f p` at `![u 0, u 1, u 1]`. -/
theorem bajraktarevicMean_coalesce_three_to_two (I : Set ℝ) (f : ℝ → ℝ) (p : Fin 3 → ℝ → ℝ)
    (u : Fin 2 → ℝ) :
    bajraktarevicMean I f ![p 0, p 1 + p 2] u = bajraktarevicMean I f p ![u 0, u 1, u 1] := by
  rw [bajraktarevicMean_apply, bajraktarevicMean_apply]; congr 1
  rw [weightedRatio_apply, weightedRatio_apply, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_three, Fin.sum_univ_three]
  change (p 0 (u 0) * f (u 0) + (p 1 (u 1) + p 2 (u 1)) * f (u 1)) /
      (p 0 (u 0) + (p 1 (u 1) + p 2 (u 1))) =
    (p 0 (u 0) * f (u 0) + p 1 (u 1) * f (u 1) + p 2 (u 1) * f (u 1)) /
      (p 0 (u 0) + p 1 (u 1) + p 2 (u 1))
  congr 1 <;> ring
/-- Local equality of `bajraktarevicMean I f p` and `bajraktarevicMean I g q` on `I^3` implies
local equality of the coalesced $2$-variable means with weights `![p 0, p 1 + p 2]` and
`![q 0, q 1 + q 2]` on `I^2`. -/
theorem locallyEqualOn_coalesce_three_to_two {I : Set ℝ} {f g : ℝ → ℝ} {p q : Fin 3 → ℝ → ℝ}
    (hloc : LocallyEqualOn I (bajraktarevicMean I f p) (bajraktarevicMean I g q)) :
    LocallyEqualOn I (bajraktarevicMean I f ![p 0, p 1 + p 2])
      (bajraktarevicMean I g ![q 0, q 1 + q 2]) := by
  obtain ⟨U, hUo, hUb, hd, heq⟩ := locallyEqualOn_iff.mp hloc
  let φ : (Fin 2 → ℝ) → (Fin 3 → ℝ) := fun u ↦ ![u 0, u 1, u 1]
  have hφ_cont : Continuous φ := continuous_pi fun j ↦ by fin_cases j <;> exact continuous_apply _
  refine locallyEqualOn_iff.mpr ⟨φ ⁻¹' U, hUo.preimage hφ_cont, ?_, ?_, ?_⟩
  · intro u hu; have hφu : φ u ∈ boxSet 3 I := hUb hu
    exact mem_boxSet.mpr fun k ↦ by fin_cases k; exacts [mem_boxSet.mp hφu 0, mem_boxSet.mp hφu 1]
  · rintro _ ⟨x, hxI, rfl⟩
    have hdiag : φ (diagVec 2 x) = diagVec 3 x := by ext j; fin_cases j <;> rfl
    change φ (diagVec 2 x) ∈ U; rw [hdiag]; exact hd (mem_diagSet.mpr ⟨x, hxI, rfl⟩)
  · intro u hu
    rw [bajraktarevicMean_coalesce_three_to_two, bajraktarevicMean_coalesce_three_to_two]
    exact heq hu
/-- Global equality of `bajraktarevicMean I f p` and `bajraktarevicMean I g q` on `I^3` implies
global equality of the coalesced $2$-variable means with weights `![p 0, p 1 + p 2]` and
`![q 0, q 1 + q 2]` on `I^2`. -/
theorem globallyEqualOn_coalesce_three_to_two {I : Set ℝ} {f g : ℝ → ℝ} {p q : Fin 3 → ℝ → ℝ}
    (hglob : GloballyEqualOn I (bajraktarevicMean I f p) (bajraktarevicMean I g q)) :
    GloballyEqualOn I (bajraktarevicMean I f ![p 0, p 1 + p 2])
      (bajraktarevicMean I g ![q 0, q 1 + q 2]) :=
  globallyEqualOn_iff.mpr fun u hu ↦ by
    rw [bajraktarevicMean_coalesce_three_to_two, bajraktarevicMean_coalesce_three_to_two]
    exact globallyEqualOn_iff.mp hglob (mem_boxSet.mpr fun j ↦ by
      fin_cases j; exacts [mem_boxSet.mp hu 0, mem_boxSet.mp hu 1, mem_boxSet.mp hu 1])

end Papers.arxiv_2410_16074
